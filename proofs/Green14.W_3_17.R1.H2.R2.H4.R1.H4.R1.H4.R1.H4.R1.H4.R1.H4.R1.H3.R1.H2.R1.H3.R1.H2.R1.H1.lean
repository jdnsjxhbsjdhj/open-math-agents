import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1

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

private def cellTable : Nat := 0x109834120501803fdfcfd7e3edf4f97c3ddecf57a3cde4f1783bddced763add4e97439dcce57238dc4e17037dbcdd6e36db4d96c35dacd56a34da4d16833d9ccd6632d94c96431d8cc56230d84c1602fd7cbd5e2ed74b95c2dd6cb55a2cd64b1582bd5cad562ad50a75329548a351285409f4f275389b4d26530974a24d249047235128843211067e3e9ecf4793c1dcec753a1cce471381bcdc6c351a4d06733194c86331184c05f2f174b85b2d164b0572b154a85329144a04f27134984b25124904723114884321104803f1f0f4783b1d0e470371b0d46833190c4602f170b4582b150a4502713094482311084401f0f074381b0d06430170b050240d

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
private theorem worker0 : ((((ClosedState 279 (0x420000302000000000000000000000000000000, 0x40000000000000000000000000000008c29ca010080080000000000000000000000000) ∧
ClosedState 279 (0x20000310004000000000000000000000000000, 0x40000000000000000000080000802108429ca020080000000000000000000000000000)) ∧
(ClosedState 279 (0x420000300080000000000000000000000000000, 0x4000000000000000000000000000000046dee010000000000000000000000000000000) ∧
ClosedState 279 (0x1020010300000000000000000000000000000000, 0x40000000000000000000000000000004429ce010044000000000000000000000000000))) ∧
((ClosedState 279 (0x1000020010300004000000000000000000000000000, 0x40000000000000000000000004000014429ca010040000000000000000000000000000) ∧
ClosedState 279 (0x20000330000000000000000000000000000000, 0x40000000000000000000000000800108429ca000080000000000000000000000000000)) ∧
(ClosedState 279 (0x10420000300000080000000000000000000000000, 0x40000000000000000000000000802000429ca010080000000000000000000000000000) ∧
ClosedState 279 (0x80000420000300000000000000000000000000000000, 0x40000000000000000000000000000820c29ca012080082080000000000000000000000)))) ∧
(((ClosedState 279 (0x80000020000b10000000000000000000000000000000, 0x40000000000000000000000000000008429ca000080000000000000000000000000000) ∧
ClosedState 279 (0x824000310000000000000000000000000000000, 0x40000000000000000000000000000000429ca000080000000000000000000000000000)) ∧
(ClosedState 279 (0x420000300000000000000000000000000000000, 0x40000000000000000000000000800820c29ca012080082080000000000000000000000) ∧
ClosedState 279 (0x1000000020000310000200000000000000000000000000, 0x40000000000000000000000000802108429ca020084000000000000000000000000000))) ∧
((ClosedState 279 (0x10028000310000000000000000000000000000000, 0x40000000000000000000000000800008429ca800080000000000000000000000000000) ∧
ClosedState 279 (0x1010020010300000000000000000000000000000000, 0x40000000000000000000000000000014429ca0100c4010000000000000000000000000)) ∧
(ClosedState 279 (0x40024000310080000000000000000000000000000, 0x4000000000000000000000000000000042dca000000000000000000000000000000000) ∧
(ClosedState 279 (0x40420020300080000000000000000000000000000, 0x40000000000000000000000000000010429ca010000000000000000000000000000000) ∧
ClosedState 279 (0x8000000000020000310004000000000000000000000000000, 0x40000000000000000000000000802108429ca020080000000000000000000000000000)))))) :=
⟨⟨⟨⟨(b 147
(b 175
(b 116
(k 0x11ec10d538857942d5478ce0cee325d8f3b28cb306b2358e06922a4a9d4ad1e51a164193609d478da4893eaa9a471568b208a8720c1a52e4fb1d1328c9b092beca6568a192daa979e64da3d42d3)
(b 158
(k 0x356821aa4dd6d0b4ad4f3d88f2b4d23ece346cec4d96e5795a59d95570ee4794a1dc4e8eea7b1d2b44c9b12b49a3d5e6083ca75660909dd424795c3d914aa88724c979292b479a55ad3)
(k 0xd31a68f2bc7128cc72249b112b32c426cd3569664698297cac4798e9c96660aae142ad31c9b28c592cca798e599365192260ce418eaf2996e4d8ac9a55a59c95a70f)))
(b 160
(b 167
(k 0x292a12b422682758f25f99ab3)
(b 183
(b 110
(k 0x15a3c9ec8d1f4d1594bf3344acf6519a23799a31d7e8791a89)
(b 131
(b 105
(k 0x10fbb9aca14ad4323c90a57414bcff28e43a1648a0687a2ebf)
(k 0x42c855105bc4c975f90a3b99660986a10613da94c70fa9c8de8788ba3d7e6a99aa30f646aca4298a0de491a5652fd425299a5949caa2a0aca494a512af))
(k 0x47adc479423098e348fa12512af28c42dee94aae5fa7ab2842a5d9ab12ca7b90250a1e5fb04ad)))
(k 0xb2a25290f2759664498a5685f9124ad1e7f95a9eb14355426396647a565195b55335a680a7721)))
(b 120
(b 167
(k 0x4d942af2b4cd282b343cc12fceb)
(b 172
(k 0x272af90d4cbf09d698ae348fe6091a5fc94eb28a9a8a497f45908d27a8599ec2949d3d8d250b4c793049f929d75109ca9b539097e0c2a52349d28479929d729)
(b 171
(k 0xa8a8e95cd42a29d6991a9495a0a3acc93514a58d40c94c4a9a928fa1a67b234d57b93e7585364ed5484f72ccad4a57e79)
(k 0x125405210d33ac15f333dda675cd6422fd3594a562927d2849b4ec2fdfe9eb4c94aa29e97ec192c2d23))))
(b 110
(b 185
(k 0x274922cc94a283bd44ff40d450930f23501929ee8110fa6a722169d43e4a5fa26791217fa7a89a0289)
(k 0x3caea7ac2c28a819597f0d59503066d4e168997e7f8ed81c9501085a093e759025fc2445d127aa020774099b0b4051323cb1344793d64a5949f3ad412fe133d))
(b 105
(k 0x1ee90a1a5f847b36129b11b485aaeb12533616aa91e79a568da2e7ba062932586b4c30902699129aaaa22ac23c92b06187aba22aaaa2b4d013de4b29)
(k 0x2252b164c559495942c12fc12b24c350f44e4a07d50a8b252fe1644b4ceb))))))
(b 131
(b 175
(b 132
(b 95
(k 0xef414bc13b2516586a51a49f0f2428dabf0a093a875f93e978351a5414bd2ead25e7d84e477434d56785a5688a0a47a621de1a2aa3b5064aaf)
(b 116
(k 0x3dcaf479069d0499ac4719cd2388b24887993a692451ead25c9b304305254cc4bc3a824ea168987da1c971867ba3eb621e5ea1)
(k 0x14751c4d3b3cd1b40d3713e25c9d444b72455a6194a4d98e142854352557c3c1a53a4294a6384bb2d31141899f6b3a4681a9e87c952b42d5a60bdc42823eaa851c4af049d5682479a55a3c98305)))
(b 120
k0
(b 168
(k 0x414cb0a14ec3cbf4dcb73d44e96e27c9d2dc9b2448321d5a5296609f24d5b412948d8298210f4fab41ae9e86a0697926af30532df)
(k 0x20687b7c1536ca3cc338e0a87cdc24a82a6dbf2b2fc282b73060a7a9ee08f53d6f052655f3ed26132c1518b7264f53065e182a15f85355e71a4a7726e1f13056d060a879325f966f3))))
(b 165
(b 183
(b 132
(k 0x1513b91aa31a49326c852fc266eaaa82edd48d27c654050b44abc608f7309323da94124395f55526425baaba42a023fd2f28d5544847c8d37544f737cc2ad)
(k 0x9fb1e46a32cd550c771cdccb2bcb743c2657d2261647a6e07385dd46156982df404ff))
(b 191
(b 87
(k 0x29ad55aced48d2f4450f087abd4124ce5810c72bd416a9be75a6e7f86fab4a32fc3fdaaaf2ce27751132b4a358d232ddab01)
(k 0xbf4c95ad52ba629323cd540d566ab499ae85096e499c9da15a93a8523114d50d589a64c51947d236eb41))
(b 207
(k 0x794d844abcad575371e5aa79c8cff099b1a9a5ba6e09bb7d5b75304bf4e4d26285756ea1354f22260313079509aa5698a80c350f)
(b 195
(b 87
(k 0x273655458d1234be9e98a4e94a2275889a46d56383b64688cfd5359d373ae6644d1b2bd2949d071e68375)
(k 0x141134b1afa9b9d62eaad1ac7f5468235453143370f4671fc931a582990a1a090a578f2c5))
(k 0x6aaca993153304cd46d52bcff4ca9b75015f312dcadbab5513014e55d)))))
(b 160
(b 183
(b 132
(b 106
(k 0x10a6123424d5a46a1e509a41bccd2fc768903acccd2a091a1e8610e50b4ce4299)
(k 0x234e68711c5b18c8324c5730c6f0ba4286a9721ea51dccb13252a8c10a8725dee379114794687adc32d2e1969723cf60ea977e9460cb89bdd0fa083523c7b19c7320c6f24d7ead))
(k 0x579465f96e65a1f1310f2855e5b9820f750abcc12de825997f0b48c57bfcc7))
(k 0x14b554fd49cf348d1b45d2b3b4356060c55f844afeaa66b56260df1aeea9985c8408957d55aa76a164a5ff01))
(b 120
(b 110
k0
(b 106
(b 132
(b 95
(k 0x4443b5291da4b0b48c51cf23b851cee452fc7f27eef0d40d0f07785a26888f27aa1a388ed1e471444f5222869d48b35)
(k 0x8d09d309432543c44d0b5fa1e6904453abf86a06879ea7914319e1617e9f89a1e4b8ee89))
(k 0x26646f543e1a98a52959da0cabf51c99335214a489a25fee7))
(b 105
(k 0x33a8a51912d517e9d24a348ce7b9124c93a971dce3)
(k 0xa2c35ee85b54928a630c3cff10d7ba16879d6919fe991ee4c823cc3251644461a9292e719da9951b044952e2b8de73946224a121479265294f8febf))))
(b 110
(k 0x44d467737d2b20c47a0641bfcbf3cc306266f95e8790a44890c3d2b20dfe7997f291123e9da86a263c9e606b306164527cf54c97f3d)
(b 105
(b 185
(k 0x92a7555164893ac24a8f579843ba8aaaa6a0c2aad464b0f125a0830a3c874e885a1ce727d1344afc28a89186224089d5d4613561a11230b7c3091233abaa2b54811757fa8a47a764a99)
(b 183
(k 0x43536899fa97b7c299263b8ce41bfd2332c4c9ee3399a5f83aa7c393dcbf2244351e61be88f1ec612652f0ff43afc9f4e8596a30d406aad5)
(k 0xcd9ac2c17effa2a269ec45074c4f75548985148f6aafd557fc04f33f423d8a2c8186429b3fd230afa28c2d525d330d)))
(k 0x21e7789830461a8a029d95c34265830b060c94611f61615e92a64c51f61ad5)))))))
(b 123
(b 142
(b 110
(b 167
(k 0x93a0d0f4fcb156c5a98e47a7e309632b10a27e9b25c736b8ae578f64cd3e439625288dcf53375c2c4cd3eff)
(k 0x2c5113b4ff0b591c151743c23d1227f5b5e44f4814c96a7d4c48d3ecb185890c0dff2509726c8f5691a27b0b07376902c73fc3b48a8f235321372b2bcff4156b0d))
(b 165
(k 0x132ad514b50af88936569621c757a0c942c49b264afa0851622af2dceb44cd44455e5295a264b1294b54d850ac49b31dd709)
(b 120
(k 0x1a44ddaa88a2687a160cf3384a6c71109435329d82173d22a64894d8e206984a94790773aa8a891554fcd286a4a87a6622af234468fe8491e7d9d6b1)
(k 0x34a1cb73ac9f1258890b1861216530c846bad5455554142535868ee9b1c4234972bc992b64afb))))
(b 132
(b 160
(k 0x556926bc94508a12647b294ad28c8d2c64a5a84c95b2184c44eb)
(b 165
(k 0x9f5a95e890795a9414c95e8894b0d14133aca9d9ee88c9414a59aea7280aea0671e55aeba096a2d4b728c4ce22af26d753ad133509bb1842a6e7e8da221124cc455f09)
(b 120
(b 106
(k 0x43ca14ec07d90c353244a06266127ea029b1c484880924715451256834a5c84a7f331c55548c4d50923c4d3311)
(k 0xaa52a3c28b3f8891a9712e9f1fc670794b9d651825e1a7940d0f44501265094d8e2ad))
(k 0x2caf55c509213452d4a31844266aeb06748612818f29a86739d1b2be1a88a6c71))))
(b 112
k0
(b 134
(b 167
(k 0x3da6d5e5197e75c144d9d67dab442cf34c81fd330b9ea568291e639fe7d81af1b0b0f357a7f3d28cc73ec9ac148f3fd12b3)
(k 0x23d2531c42d25225662052556946f53ec2260a7d96a4f93223ca33ed6656bfc09986ace7a216b3264ad28cff5a9f6eb))
(k 0xf5099d160a04cc8d8eaf2d4fe83c24ad)))))
(b 119
(b 165
(b 132
(k 0x28240a4a30a234d3ac27693848e24293a75a8273cf440a6676a36a0a4a88856c447f23d3b0d09f1843fd1e73a75238890a48cad435d701)
(k 0x88c2541285011a284a02eb23d2527a509129293a83b8cff))
(b 175
(k 0x3d443532229da809ee0cf25abb54cb2bd0f12b6fa164d84cc2cbf26c43cf65fc35ab3b21f07027aaf4cc2dbe2167109d92a12aaabaa1405ab11)
(k 0x494614e50f264d90275ab1186a02308bf424611aa80bacd91c413d1e3392e4f9b29b99a1e83ab4212a13ccff5554d1ff012447188bece3)))
(b 111
(b 175
(b 95
(k 0x2ccf524d090f548942e321209a4d8b2914f4712858287b5c4a559929da9ca5e11792abe81c3513b28ed4acd19d926df08699d360876ba44a11a5823895e15d349c622d5)
(b 165
(k 0x499e49d37d0723429a8d60c34275ab012141a6220d557a24126316b9c66a90a9da6a0222aba7104510f6ba34cb5953a6f9361ec7f84895b5c9b1a4fb28d82a1)
(k 0x137424e337cd50c1869e66c9227d8f6519c6126c1445ab2b3d41af4d3b4d5114e21ae8f234c135542869bf0f0d588936b28fe8391a608c14ad134ed1147966f7)))
(b 163
(b 165
(k 0x24ceb2dd231d6859266896e60823e5e9d09d3b912a37fb5ccb07b4d8fe4993e13e7d1a41edce6b8e2a6a748d88849bec7b214ad27c53666988d293a8a0fa7b28e6a86a75d613e7d3ed82d5)
(k 0x1469293a8b90a9995e7f9eeb3021ad5a3a16a33e84d9464eb5cad222579ae8d95ad523e567bca44a5fe859ee24af7305112b4a33adaafb))
(b 171
(b 165
(b 132
(k 0x4ebac1d7756184dccec199a647f1c4af07da69d60fa9f1c62292902a3091a4e7e24a61a8a664f9250c5111c53a7b)
(k 0x84c44c1594b70e768942eb09ba885d536eb43cc249d1b43cb33ae123cd2b28424e6e9b60b5c24a509028f27d829d8fe56823d4375194af35c9fa0649ccd36758534dcb126d66df))
(b 110
(k 0x137555ae759fe5793a6fa644d9466c93a849fe092d3ce7334fd3d534b16fcac92c3cf7)
(k 0xce7d274afa3b544fdae2bb3f07d88a4a4c9d640d45ab2b24b0f24a889021d49d4ca1e2431126d25204c23dc4e830bdc99928df409ce88a6d3b41e66ad)))
(b 165
(b 211
(k 0xf63c95a4cc4422269579325688a759840bac1478f67588f2a8fa3f90aa11265193e236d74d9be35d660ce5991ed76086fcf5d681)
(k 0x14526c8528c51936888d2759841888526ceb23745409824ce22266512cc99214699ccf52501853660b5e72a1))
(k 0x166811f485aba56a653910237c9f9e688a4ad744d673d43ca106bacca19c9d615b1110b40a652b3aebafb)))))
(b 99
(b 167
(b 165
(b 136
(k 0x5f82c915468a8f2c12c49b)
(b 146
(k 0x10f1234ae2a9982a8d2931ac6132c7faec451b0a349a8298b023cb0537)
(k 0x4f62aa6aaac0897cd6ea1fd7baec443ccfe5fa6e49a6c3c93a5bb045d55aeb0f60e44f03fc9d628795a7b4cd368593f4e51531c4795a1147d2dca52b4f75d8890b44d0f15a9ea73274add6df)))
(b 175
(k 0x574f326d651553b1fced41cc10c147a16569364294683a26bf0ed88aaeb2a0eaaa261e58299)
(b 160
(k 0x9ccf4f317431ab45fa645fbad2b0995f94668a02c1)
(k 0x23630b54df061265be5fa6d074040ff395798212e792bd7e3ad3f23caf30c4c9d6df18493274c11fca338d07a38bf2565fb02b4a733f1fc3fabc4c8c2df9eb1cd9))))
(k 0x27647052dc8f1d6fb45482882a74aabecc17fa168ab5c24b2b948af4e45792e89afc7d3dd8e17e46a24f7305254ac71534eb7d897afc9b3dd574462ad5))
k0)))))),
(b 185
(b 151
(b 162
(b 111
(k 0x1d44129a7ecac14d1899e628914d8e8ea9c952dd3bc409124691f475063a8a9c5dde2331d7e956df)
(b 181
(k 0x4ad4b4d264cd0815292a5485350aa52a5129f29a6f9a6b73bcfd)
(b 118
(k 0x6da646104fc3db6a93e4dd1dc75)
(k 0x95083528ea5b9325b43ca72a4b0a06ef13e709fc2a50677932112df2a53e5b852a66292647f43c204cd4f8fe43e9a5b9de549741d59a77a5a3c21ea97e92a5b9ba6d8ea6691291932ab))))
(k 0x103095b7cb7071fcd943cf73bc1bb0d6f9968c9fa879e670a028f1966f94e8f96e7eaac23edf819f2809fa7b9df2106eb7e56c308998a46659fa77820d9b073dcf9256fd4050d3bdbeb5))
(b 163
(b 162
(k 0xa51c48f204cd4845f87793e792b4b769a74c9077395214e921649565299a89234089579869d23cab091904fa44c85b672992a91391d461a9a3a4e883225311d4af274449924eab5c2b5)
(k 0x8fa1695b64df38442d2b6fad415adf309b67285dd3d1f1030b3853a95c9444899c2ce54e91a7c99248d6a669dc42d528f8b532ce52752d36dc2af))
(b 103
(b 162
(b 142
(k 0x52a8cef12b99ab21fa495650d2e9ba8f43c69592a29ca8ea743f4e5434c28b82574da2985a635b0c43c3f86a8a9ca3ab508799da68696e479ca51986ab)
(k 0x4fa3b210671ecef1ac8f578e6e53e444a1a40b7423b212acc36da5a5b92136dde7e94508dd4d557299683c84f3274c3019ee71d3f5caab87b4cb5))
(b 141
(k 0x40cf38db9485a0672a22106c340c8f515f286a5adf086a05be9099a5b9b707)
(k 0x11ed32467ca4a6d9d62071b72b6441cd98e9fa96841d4ed9699de07d85c6cf71e70f4b5173bc10f48e370b3bdb32172a1442dca0d70706b8d8ae5591e6db94f92d5e6af)))
(b 121
(b 111
(k 0x8dc95be75a1ecd20e50448682989de7ebfc9d6f95f0d2167595a4e9966ca1e14f0b6f9fb1d)
(b 147
(k 0x205fe9d2491a66c9440cff5651e1fedf42d1b4e90b4e456bfcaf1dccd909f279139515252751d7f9e6819f289)
(k 0x12d07fbad028791e41c226428ebfcf742d256f9f255b349d364217214ccaf83a4a7e9e67782762292b7d1d3e52d2251b43c15adf4c91266c85fed3)))
(b 97
(b 131
(b 162
(k 0x8907796932839135508172a5b356156549413f07c2a9a98a4e858e63890230a4604942a2499194711855a5b82261eed4942de1e8172d14b5)
(k 0x3bbccdf045d0f3bbb5e69282674572bb5175050d49616ef38442e2e2b523709e60794fcb42b5c285d14b54d50d2dcef07))
(k 0x8eab46c8f34d4bf3650d0f33666a28903213c857a8aff3dd0b385126f818622d92fd2543532e5))
(b 85
(b 183
k0
(b 187
(k 0x4494a4cb4c3b4ff43e42479d6cd20ef940cfd)
(k 0x1be072df2b4f320cfd8ea6ab5070c751f554ed8385ac1c95204ed535fe81828339859fe4ab7cb77cb4c44a8a87a3a7c84fa250b475be5bb341fa792255a272df3dd0f3e532e5)))
(k 0x14d385fe7cc34798ca3e8fe4494e5b9becd0726d89a4a9f2669125ab4c36d5e4099a15f113fd32e5)))))))
(b 190
(b 151
(b 162
(b 141
(b 168
(k 0x66c64b50892159b2130c669524c9d665c24648e690a9a48509565359590d486a681)
(k 0xa5484a94348fa124ca1a8e9869f0818e99a8fa024698655acaa6a1a90840c75014256a2147110b0954819d1284c750d4ccc410237576ce1125357a5a4767213f094869a80a0f23))
(b 137
(k 0x2d8e2398c2858f2a509f8e88d2248f80847a949f3890aa91251c5a6469d699)
(k 0x4852747d1943d0159c8fcac157534872e84a5680c2ca9a9a4a8fe21efd47a460f4a941d86475233f486a3a80d356a2471d3f50b4042263a85aa642e1)))
(b 144
(k 0x10f05ac3e568ca42fd47c5ac1d0d48cf303fad52152dbe5395e21c832249094ab51dca7215970b)
(b 168
(k 0x20596eb29d090d39095686986db0814c94a549865a8fe9199607f42a96a5196a93241ccfe9935840b749f2ac3356a55a154edf)
(k 0x1074654f3dd25434bb3bc08fa6a0cef849ee81a0e4f9fb2b01ba9f81a1e8f20cf76fc7c919ba75847647092650d485b6f3))))
(b 163
(b 111
(b 144
(k 0x8f224af1fca7275373ac5850bad8892bc9d95906b994e479bacb14d4452198a6a8e93a14d4ec4535474c941c555524ec855aff)
(k 0x4751f2a68e94f23274226564e94e4697ead17e46c2c42dba5391a8fa3a0e735475fedf3dceb))
(b 103
(b 141
(k 0x185034794e70b7c384f609d23e6b1f41d1b44481ac91a4d4ad556422567b27e12ff)
(k 0x65b8415590c1d2b6d92164a1a5648f29c83225a672bfd0937c11ea570ab28395639a12b902b63e35a124691eff6d843d3a7b04e91eff569cb213f5c2af))
(b 123
(k 0xff648922c95a55d648d1e40e6ad3c8b2528595557fa4a4944c8413eff3bdb672bb4594c92b5ff09)
(k 0xe657bfc7d21cfd204c9374b904e5fe81b753a3b82fe1270bfd92769728902cb6c811e45d1c489528928da909928f2ad5a1e47723d2b3b4dd29ce10b79091e579c28594e388e13ba253ad3))))
(b 103
(b 167
(k 0x27ceb3cd5d5350d5051d3f50b46ce543c02f44bcdde204b2b950d4b51d5d9d61d71b3cd1e7e875c6d4ed90859ac8f215d67ea2e869728f84fb250d4752b3f5fedf)
(b 171
(b 181
(k 0xff85c1cf73bccb1fee5474b7)
(b 97
(k 0x1fe4795e532acb52ec951ba7111ac793e13a6e55a647091e3c8d637916409be3987fb7dbaad)
(k 0x23ca741cd90c323e1e77b94b72acdd16ac08c956a5a4caca1785abf457388a9da5410fd51536aa4acab40dbadf)))
(b 147
(k 0x7ea3a8bb7d0f08eab2ff6f9b28d9d677a3c81a22879d67ba328ea74f307d365fa8ea2215ef33fcd387b0c0d6d94961721)
(b 131
(k 0x14f0342cf743cbb384f3053ab5c2859065d9e7073bc2550f0894e9bb11232fda28a99fadf9292b3850f968852745b46d0f8e90b3be42ff)
(k 0x3850f48ccb464fd37c3f5be56a42ff08eb24ab7f9ba10b254756a07383a4a96a3adb909facd)))))
(b 121
(b 147
(k 0x15a4940cd415169a75212491b25085c848d6fa36879da21adf42ca743ce11dd3a79116669ba4ec24216420ed8ea74eb5952d7fa2e8184fa145d3ad0f2b61289)
(b 131
(k 0x1371bce14acf746cef2dccb09d7b91e81b7c242993f535474a5225be1330d386aa3883ea64ad204712251d4e9daff)
(b 123
(k 0x3fa42ff3750929cb73dd1b3bc92a3e87a1a8ba2296a3a7689f29d2b47c8f849214ac2652d3b5251bd4d1d4242661a88a5a8494a8e9cdfedf)
(k 0x9940b7c918ad29d0b2d277a1646a627ebfdbe65c347f9c26f9fa879b31d))))
(b 97
(b 131
(b 162
(k 0x2a71f4ad0b49c8e9cc72c3c85056d863a86a33073bc14ce5449de3c9332d0e5aaa3a5aaca929df21)
(k 0x95c0d1f02253f076ca9c2326f1ec7583b841df53908ae4f88cc1ceda297f0b03bc760e3fa5647a3677a32f3))
(k 0xa6a72710e183c74ef4946fa460c27777830915211cc5156c3410af342c7d29d396c8435de84b64ff42ce137cf21ff0f1f4df2fcdd1e642c852d4484260679a5a86b64ff37532e5))
(b 85
(b 187
(k 0x265beff41cf340ced42479a128791e729d677a06cd)
(k 0x14edf385350c5250ff6f9b6099165b70708985b7cb73766a3bcdd84b34d911f839be819fa4d4b54955d15d8ed54797fb4c1fed33f5554255a2830b3cd32e5))
(k 0xdf0ad6d96e96a6a77a4a53b34893648394a4a9125ab4d0911a4c87a5ba129c92e4492ae5)))))))
(b 162
(b 131
(b 181
(b 85
(k 0x1ec8ba565a95f4110b3596e33a1e459063dd4c6fa3687a7cbf3f507)
(k 0xb2a9444aa4225ca4f91e9d2544a952449741bd3a369f22c8ce5a9534051b41d52ad17742d3a3ca62419ca5483cb7d0706e6d1126723caf4f97e99))
(b 163
(k 0x1521253a7a9929ba0e52a9a7c957592044593aa68c27aad4ed)
(k 0xb4a5adf0ab2d8da3946d4e96af50da47956e90c9565be45c8f2adea42a365aa0e15a6d4d519535314b51b445254e9db450153758eb95560a5c76a6e54d53a7496b0f)))
(b 147
(k 0x549be4cc84bf4b49089d17b3daa690aa48d2fdba9ac04fd3d426a9d4b4f9475be80a12040a7c795691adf2a64276956c9)
(b 142
(b 111
(k 0x141042a66162b91a3a84d50b213d55acd20d09074d4e8246d342b66a85a9b0121674906a6a024e9eb1d)
(k 0x4ae12dd41d1d2647d3244b4551f47990a1254a2e424a96e9ea27c8f494491fd4b3e483c251d3b592cd11d5291e36a9a09f40b35019084a953312dd012570b2574d84932e9))
(b 141
(b 163
(k 0x49849568923471294ad274810ad10e42479568ba0e95883af67b84aa41067b2fd124791a4e898a72713a8474c28b2fd5ab5)
(k 0x12d03fade3aa59f247a9a5493229b1d5a945535314b5235a50752e120855b892cd204b526642e92751b))
(k 0x57cd642a591e7697ecd4244854a5788494a891f5174acab23d53010216131d52890c2c8f48d3154932e9)))))
(b 142
(b 141
(b 163
(k 0x1249f334a5204ad25d3941c4e95b211c42a53e8ec24ad91a8e8c2b5)
(k 0x52d2127d8b4ac2d64a90a1a11f0d74c0c54a16909a65aa3af94b44353a8e9f25a8cd909d3070a1a7e0e728f68e852e171d5947b1fc8f12a549329f4edd309))
(b 176
(k 0x40d09054a0c5323a5b9caa72b4de1458ec2ce52b4bf4b08ea134b74cad0105b41c9da5a0641ce9908cd294952161276a029f0436b2f54252124701bd888bd4e90e94fc251da5a568f)
(b 113
(k 0x10183c2c0be90a0616e92b4ed23c3a4998591a8e9524795a24b5380ad4e5)
(b 183
(k 0x91a068f047b959274866a648f5ad6cd31eb1b0b57cd2c395b29f9ee1f2873660684854cfeb54254b066d6e82a5c861685)
(k 0x2d4e94652d4844fc24d346cf704cb259a7c85f4848f7487ba0e7c8bf2123da60cd56c8519184715347ba0f1d34c29d2b2a616a695a47be56b41)))))
(b 158
(k 0x34e0e9d054a1f416dc84b5066c96426d917699728e857c356a55bd42bcf527517494a736ce570c04e9)
(b 166
(b 141
(k 0x516325aa74cd434f93a501044ab4a1a7ed2a59965ba3a919fb09)
(b 176
(k 0x5db4d1d4b50109f52da68ea1280a9c9b93e8495e23b5b424fd42e9691b84b7)
(k 0xb5204a94b4475b290aaa7cb4d093a43b509669d236c9d09d336425ad051d12db0a029f9fb0970abc5a9b24c880ab4cd4852d3a48344890b34e9405b66596eb9)))
(k 0x2be1e6ec05213cc2e5e696a2e85a0674a02102e9213012650d4b4d36cc8c2a49d72a121fae5274db2d45493253c25418582750d57b64cd3e4d3375e71b)))))))⟩,
⟨(b 123
k0
(b 136
(b 147
(b 116
(k 0x11c2b4af2b878d2d11599928aa0248a3c5f15b599f6a1ac41333594361438ce5884aabca159c2c22a99accd6759260eb86d75172ccb7404c94551f13)
(b 95
(b 175
(k 0x54c25114f4ed12345ddb0d484435461da9b2bde64192624cf347d1d0b1464d886298c69791e419272b)
(b 181
(k 0x93d54fb44d1b3ad2f08fa3c2451d33578d28ba7b110a9aea22959db0b)
(k 0x96c5ced1519991e34aaaa39e276c4489a4e54a92137a3a1695d053d3048dd240f67aaac46bb092ca78a524e952223333b56f49ca9959691244ae228f1769d29693bb68f0d)))
(b 186
(b 67
(b 110
(k 0x21a9544489594285e6a91e7152063da1a7594309)
(b 126
(k 0x76d152d40d1931515485110a13f93a4ccb9515214553709)
(k 0x3d8ef231a47f24c499e6819f6570834693615cf63baec1dde681a12868b2dfd114bceb89888a4c7b5252d5cc8d09386886cb606419e6573ae668f)))
(b 88
(k 0x2cca31423ba46899f65993c2ccae849368091e8514649a267d96647815cd36527de644cd197c544986e89847bcc6920cae23d66a9)
(k 0x28c9b44d0b1fc9793a4f824d37335490a75a3c9795e4250149a227da06d102b88c5381936a7946b3)))
(b 200
(k 0x1112cc284f33eced45eba22f694861a6109b84a2e854043cd0e2b966478f34bca389a8649aa4235134dd465d91e41a8649849c4d234bde715)
(k 0x2669f52ca33ecb316984a5a7da52888fb4cd4b9098490a2680a14485e689889c352f1a51740e66a91237997686a26236422a49b23ca124cd315)))))
(b 167
(b 165
(b 190
(b 152
(k 0x4db454f4acb31ac8327d37)
(b 117
(k 0x284cf1d481264bb2cd5d020eba87549424c9a415d367994763d1b1372f4455f5cd834791560d2f3f5a293)
(k 0x42d6e47a264c90b4fabb112ec9597643a224ea5a257575bd275749f0dac92748549a6c459125791e4f89f2ec8f5b82ba6c6b20c9f4ac15ee68f42d26a9089644f62259e9f844bcdfa4f97e23ebab3)))
(b 110
(b 211
(k 0x851925c8b91dc4fa84da11e4b429fc3d2dc5790a509d4c1)
(k 0xfeaf284eb2e4b71dc23d413a83a9b5427887f2dd726485fd5d0b910f354a169ba265b99211ea15ac773c4205363bd064e2f1e657a7e2b8f65f92b78885c9cc92151544e8263))
(b 182
(k 0xa9574bb1625d9820f6fd27d2f2e5375709fae973110509eebaa3ad628c9f07b4f9dcbb2e69f2d)
(b 174
(k 0x2af41282b99d69eda455d83152e51126a2c32fa0a9ab8cb45498212dbaa223dddcb951d575ad0b4997e24c8f28dd75d)
(k 0x29e3ba332f12f58a6f1b4ad7312746eba98a56979414351b2dd2f45449d264c96eb92765a5752f888b90a0a86c327445d6d1)))))
(b 186
(b 110
(b 152
(k 0x5ca8cb12148f4f533)
(b 116
(k 0x3f8bc9d2c50b)
(k 0x274a32bcf32e42168e9b0ed818eea7d0445abe22c61178af9dca14ea463a8af3cca13f9ecb12164e9e63a91251a7c309164e89f98ca322cee2bd0314d1e2147f274a17981730d3f9bd62cf)))
(b 126
(b 92
(k 0x2935d01b6ca7b3084e349d623917833243b48f30897e0e2a64cec47888ad4f63053b679477581156ac89378351e5e6f0a3969828896a4e9d657)
(k 0x753b8c63da8d3b2bc504f1519824e95c6f2c44ec3f1dd461367b1a46f508832c5721474f4bd6f4550b49cb1579fc3f91647a66eb))
(b 78
(k 0xc15186f49a3cb11fcaf41c4555f23083a74de9f)
(b 166
(k 0x41977331bc7f28cb1)
(b 174
(k 0x1da44a6cbb22c632fcb128c0de372fd269b89ea4d337591151ca9304eb14679cccae8f)
(k 0x2bc2be6f49a7cbf304bb1464f9527995eab976608799268f2ec9f4d95c08b678f6f311597a6d5e22a8b4fc8ceb))))))
(b 151
(b 168
(k 0x1633d2a477305731363393a5d8a9608ef3308a9fd3628c932dd823d88aa6ca12dc4553d3f8e2a327676d10a5a753b4cd731793d4ccbf454d64f85dd049f1dca13f8224926b27485204a11dd6eb3)
(k 0x2de82d140d314851748cab97668ccc4cd363b9274dd731dd2358891a671b45d761829dc6c9eaca9d9d699cbda31914f27e4613ab33049b99a629b89ec8d152928cccc7797ac2f3))
(b 116
(k 0x7f21c4450e15e95274b1214a159c2d0704b50f174cd774bceb358be49a2aa383ae9e534cd192252d2c280a5a88cf51547c4c83)
(b 95
(b 168
(k 0x192c14848d9fc9f2a4b3)
(b 174
(k 0x2932d0aecbec688cf43065f150933ad365195e5d9e7332cc172a32ed0e479e6578b526ca92bc774996747)
(k 0x1414d976abd1cb11764e982589263f96628ea0c9d17193154b5a2ed043d1c7797857cbcbb91a0e4f849a6cc199966f3)))
(b 200
(k 0x127175193ad148ca7a9683c348f02b8869b97832d75152a4eb51a2244527130a94493a49854a24752147f57942f3)
(k 0x24699acf034bc99cdd0727676a0e99a1ad11153ee469ba7683890aa5075751599bcc5765ea79669faca4bc933acb34fe6713)))))))
(b 152
(b 171
(b 148
(k 0x4150e9b1bc8b2fcb728c832d49f09d44e0e11613e0c5726e568d93ebb127829ee0b549b455f0b59fa96a2aa2f72465630727505372a294cae268f)
(b 114
k0
(b 113
(k 0x186429b2cc4da0a6796ed1)
(b 99
(k 0x753fa26b326d4727c83093a567f588f6439062563dad4cf0ad26459365bb4489a8296a0680a360c2c4d74a944e568f)
(k 0x53e569bc8cf71371351caba6e93a324d93a15e56d124ea0a26959a22eb13344b713c8727e9e8f)))))
(k 0x23e4e97cf44f66f330a4a9e8558bed2d2e51140d0739c2568f73a5a1439ec9d2f047a7e87332e52d4d6326984fa869b0e9a09665cac4bb91c1424c15d9ea5b053dd268f2eda6509625c9cf13))
(b 117
(b 151
(b 177
(k 0xa091a4ea5e771faa12a4152fd47a4c23d525ba2e4d94269)
(k 0x8b92f52c7d9274145e2a99c2c50a661529349cc7c56822ccbb91c1429b4b4f4d25aa4627a9d13b4b4688f45d9e12a6d284b752ca9152a592a5ba76830d))
(b 175
(b 165
(k 0x2648d1a4a913751932e72c448ddaa0a7a89a5e7d96a3f48d115414bc991a51ea12ba7ea825a8ae7d9135052f283430a6d3e6e8ca5688cccf747a1693)
(k 0x43a8cb312f79a1a5492aa0a2299046926d151936a19e610d67a8cf324d325dd1d0b0b5378aea9a5e4d91326c932651e5d962142a33cd672b077599ce226a12d50b4982bf6549a3cb342d62f7))
(b 171
(b 95
(k 0x99bb5112a5232a2ba96a4792a22e73d45da8d07724da2cf20e23d5273992a88a5a74c960428d9273a976910b5549a1a8ba32d45db41)
(k 0x39c9326c812dc46acc76a84137555096240a8a176612dc9339d3a6933c284ea499ee1ee99a4cd209347bdd0522c14d42b326d1a40ad40af339589b4cdee5d9163f889a4ca133d0ea9))
(k 0x1331342d1109959c5c6939c932d445844a5691cf52d899522d49339e0a85c0519))))
(b 112
(b 165
(b 187
(k 0x1e59eb12b4a12241dc794694244a4669976ed2a44cd76589a29d23693a6e789cea39e6043d3e2b4354cd197836c54d3444a9274c599a3c225ce2354221ae753c898897229f351556313)
(b 182
(k 0x1474f4dc830d39996629e99a7d2f14e2a74bcc408a795e9794d1a4493abb)
(b 173
k0
(b 177
(k 0x226499e2749424f93b5722ab326707)
(k 0xabc351529eb34bc28e2a50a6678c1c4be9e5192613d99abe933cd2f3c51ed31378d91b22b13176a927cb3aba165151308d97953158388f4541de5e126ad2fc852a51e59977133b5a741)))))
(b 151
(k 0x819ebf51b45c68aae7ba86282d13dc5dc8d1a4e88751cf754923345670d40434de290a2a26254b3c9d27a59c86821e3492ce330b)
(k 0x285674f51e1a44a5b4141d014642556699a262fc2c830282ad4f4772c61a8f9b9073c481a6e9da8f0d405113b5a21ce8f21c63344a92fcb1446265983c56259c64834cc5161a8a9534185bdcf3)))
(b 177
(b 92
(b 151
(k 0x814ec7123c9d3ec7d91e40a344f51e908ae9992a5ca165a93a9b09b4f9f67b895c55053ecf347a16a9)
(k 0x256fb047937339591643a466891126ca97bc35052ae4d811f1146936b53ed35316ba96bc426d2d4ee565f9fa8585ac8cfd4d426b4397cb60a226ababd3b3ec2a5274da3def15))
(k 0x1331ce5fa56a095245d5539c693dcbf99c34fb4145aa0a96a6a5fa22ba8c2f108bacc9b3c4c22830b26c8f9384a902b34ec9b4285060a851a4b128552e9))
(k 0x39d039ea0e96bcc3de03130999994659853dee874d854c5d075d9630d29e74a825065a809764b49b2ee6705)))))))
(b 162
(b 200
(k 0x7786a2c6f46c9905fc356a222b54b52b2646714d014e95240a1ced043c457e8f041c350724d325fb0d0f08723c7788838a1a499d46b61845a570d13249c456aaf)
(b 185
(k 0x112b1a64af584a92b453d3a2c8f226647c44af44932bf041d3e8976a9e89932499525693a61c3c2970d4f91e76a5f2b)
(k 0x23cad12b88a1a91a7c16b0d4453e6885aa3688a0e76a7e568983dad44050d569324a8768715c4d6268696a9f044cd622aa96a9592b86a3d7f33)))
(b 174
(b 172
(b 175
(k 0x1411759aa825bc354d3052b16ea8885276527a8aea6c77a0d5497a829a8a0bd5529584ea6c311dc59a6de44bf2e56a5731)
(k 0x9aaeaa4912a1982bca82f13d53115daaa6a13f554365a5489b274ad226eb29))
(b 158
(k 0x892dd5198a0288a6af10aba7f317aa22609d73d0b798a6a499822830d91a5715)
(b 116
(k 0xf11e535479e686cb41b6a25692aeb25a4bd410b3a251e4a9372d0a6d9513317896a868aacb50d26cb54466611f2f5049524c9b8a92f31c9528c892d45aa5f1126e7af5)
(k 0x1d70d4542a32386a5ab1a569b912499517592d45419e4688cf488a5e99a628ad54a97aa6a99404b7))))
(b 171
(b 186
(k 0x4f9232a4f72d51eeb13e4c98e499a24b9367bb044b90e3b8caaf93e27cf6998499d6b54d4a94551e9d)
(b 172
(k 0x2467779a6e9f2bc9712e2a6f34dc54d0c54d6d8676a6d73)
(b 158
(k 0x1ea9d31d4326cc124d4b3ad331ea22eb724ceb5451e6398737)
(k 0x4f9a256ad49b13379a868f31c27d6a34936478f663a746383ba74a353cad689d679d1c1dde63cd82b99267586724d366887731cd124ceba3a6446dea09ead53af53acad6898ebf))))
(k 0x2648084aeaac196c5c95a071143c4b6aa7aa3613e8b3f4bf8a89d52c4f89ea7c5553f154ea8a5bc8cbf054e2b5551e5e8dbd62206744bb52b4d54b4c4970a7c552b4f92e3bb0d4787bccf7)))))),
(b 126
(b 115
(b 106
(k 0x5b3dc455ef1348c47cec112932549947e4608930ba52d4767689c2424e228288e74844cec8a9d28fc8d2d3f91b4ec9d9d28fc8d331f282cb51ab70f989a228fa768d93e2352d3ed214cd1b27d32e5)
(b 98
(k 0x1074cc358a13c4833f93a9939c1fe9e97a3e8da0e1d73b235053966647a2c426668ca3e789cee9)
(b 90
(k 0xeb1054456e84a3e75a5a9d3c50325446cf74ee324cdd681ab42133b499334ec8944d828f9ca0f71d4ecf75ba06225132b51940dd6a1)
(b 82
(k 0x20e469946d26b51ee7889dbdd26b10b78392d4554b41cfb5ad0391a3e44a16232c12dce54b51d40d0b2251f8d85aadd2d4251f51e76a1)
(k 0x1267b932729827496e284b123a909d2a39ce939d97c0e6c35092a56912729324587bc643e60a7bd6c8a85f33395271b)))))
(b 155
(b 112
(k 0x11ab58da22a2a441fd6a3ca227ca1296b2419e368fa671508cc163e7ba1607b85a12a12e4cf9da5ae9)
(k 0x5aba5154b45c8fe9ca5b093242e4ab488f24298a64962e520e7484693f1b0af9d89e39ba4795a92e5690adb))
(b 151
(b 125
(k 0x7aa7c4cd8248aac8f1fce73ac8530c9d2c44e9125a922b709c9fcb79d91a0ff237aa164e9f2af)
(k 0x40d09304f90a16095e628459725aa063791e4bb0533151d61727f9191e5b982142b7306370507f5c962284b18d91e09996c8d5efb))
(b 175
(b 147
(k 0x246af5c94a4299258bec2e4da8fa22469567c96260a64b7)
(k 0x3dd6e9103fa65726491e5796ea13d42858249a464ca0a7bb1408da0bdc50a3257c1446e8257c756e8488ea3f231bd557a93207f8e942990cf49a44553d461294b71e582b5))
(b 147
(k 0x12107cac45fa5a36478c54251946d5e3f982fb)
(b 159
(k 0x96a3f1d3dcdb26447dea4cb3c246828dbed05)
(b 119
(k 0x4ed2d3ad551f475a64c102b6669d96c14f7)
(k 0x47c9d4e50708f9e5169c9924ca0a11a4ec842b60ac933c9113b56bd61a15edb485075142bdf64291e8f95a9d08da09d68f92656b2447d5e3f98275aae8893e83bd63ab5))))))))
(b 118
(b 90
(b 174
(b 152
(k 0xa986b3d334b414ba39cd4207350c3c8b26666bd)
(b 112
(k 0x5463aa90f75088dc756b3dd5315)
(k 0x1f3151d52d4249d304394de2d6fb3d49d3063aa59ee6b25a7ca2a4cce73e5830f1f212bb58dee5548e543cfd3dd1d5e96a132af474f72941b4eaa11bc9794243a5a394a14b4de7baa62a93)))
(b 178
(b 152
(k 0x74c0ccf)
(b 112
(k 0x8eaa41f33937942298a17bc540ca8ea5aa949902475430505aa76227ca2a7b9d2f1)
(b 147
(k 0x97aa64fa82b5a667d8df2b0de4ca227c93f393f41ad5a3f92678c74949e30f)
(k 0xc534c57942529fa4f906378e93dca7a82a6c1552930f9c1aa64f9052d4df0f40c9ba1e47482a5aa926c752952648824d06489fa5322b1926d42c1))))
(b 186
(b 172
(k 0xad54c9f222678f1a9a824693e4715ac1a5c27d26729826f)
(b 92
(k 0x27e96e2e0a7dc647d8dec193e96a2309037c65524f85ee0d6b27eee7294a57a5a142c14b49f26e9f15)
(k 0x12f153ed031bc9f082cdc9f96a742854b8aa22afb040eac15094a5493a7b92222b5340dca7f)))
(k 0x4569e1d2c18ca06829364ea428eccc0c15eb9e1a8ea23373ac1426f6099e7893a4b95a5e9d70f))))
(b 160
(b 186
(b 92
(b 182
(k 0xb19fcc14552d1567725c4c8a12a4b5264fe83)
(k 0xa9418ee7f2324bd1923a268791941e6c083306ee4f4b44f8307772a1e628ae0c18ec250657dac4e95250a163ba5a179322a5194550f4b4a63071953d066f))
(b 82
(k 0xf12e4c11bc728ae4550b84a3237e6d0f2128793a489828ea0f6b1228aa1e20d1514dcb530a15595e5c8762981857a54a848541d151325e9d25aae50723)
(k 0x15284a5a509bc8d8868cb0e34ca991a1ee52464592ec1)))
(b 178
(b 147
(k 0x152fd1f26093a57942133414bd5339050c54e24295a22a7117cad07f42a85531d)
(k 0x2852d4c5435044e54298837a855242c6448da68c9e23c51d96a7429ebd42e3a42d19475d27c91923aa0a4cb948e2ac1))
(b 106
(k 0x1caf951d154b42a61296a2a4b5d24b509455112a5564751589c8c47)
(k 0x1adca474d35048d3e52696c4c4556ba3a8629309414aac551d4f41525096a532d8ee214e917d560a65cc747d3a4b5a829941d6e467f))))
(b 190
(b 98
(k 0x15282d3c830bdc59068b50d2b3a47d21e95916418fa471bc9921e72a563e9d23a9ea4c9d69b)
(b 106
(k 0x1329d454f5969c41caad358de49aa423a997293a7899e5e8878cd0521e869da238fa54aac1fc4d269b)
(b 74
(k 0x8aa14712a5074b5093d4e53acc10324d2c1274a63b9ea729d69906b5496e3b906cf)
(b 178
(b 50
(k 0x11d42bd264e52b4142535e90eeb17a1d6bd396ba4c872af50a608ad64840d2272af6722bf1948ce58aa6cb7)
(k 0x43ce52dc395065596ea910d4e88e35845af49972a6c89bac152cf41956274a910554ab289a4d7ac1))
(k 0x50a123aa0c5725d0f21eb5a0a7b9193dd1d5ea5a93)))))
(b 200
(b 186
(k 0x23b2d3c4e9395210aba0e42a2a7e96a0a78c25130549427897a5cc24fe1331172850972178de96aa2990febd60c54ad)
(b 106
(k 0x45424d496797a849ca4362b232428ac4c47)
(k 0x41aa48b17a60aac97053879063ba0a24ca1899bc2b71533e1e1071583a86829e29794f2e50752d3d4a4e7214106e954b3c0a6832aebabc88ac3e9e76af6467f)))
(b 210
(b 60
(b 178
(k 0x3949352d2d48cad43cb71a620d8305274eb043956c15092f1a4fd2a5267597257af415293829f27588aa1ac143ceb5096ecf22a5b9ca968a187a0ef1)
(b 186
(k 0x4250f09d41ac6379fc4259e2862a829da8ea5a9311d418b62f8bba4d7ab195637853e2abd3a59ec1)
(b 182
(k 0x2a59e8aabcc134d073ad0514f414b9474a12bd293ad324150f11d96c55075e85eb054910da0a0a8aba51d41d9e7f)
(k 0x1214545e8de78c3ceb0cf37a1e559e25ea3b072bd2f096a4d328e977879ee7596f13))))
(b 70
(k 0x1e30f44c6f4149f50c2157a5299e26d3e568995249b57c8c2160a21e7b932935e9ca394c18a9d23e49b4b496c3de31b)
(b 50
(b 178
(k 0x182ab07baf5265a94a5791cad27c24c9f5e95a6b0c18288e3eac64ca263acc17b9453c4f93a61e9b)
(k 0x8e5e9fc23a8299ea49dcfe27dd6569821327f07f559330f1f4f73a56325d372309943d5e608fa379d67bc4c4ea2a7895a1fc475ea2707))
(k 0x284af27460891aac7724c1ddcaaf8a9d64ea644155e959eead21e5a9ee8396e5695e2449d264ad2de36f10614d8b6358ee48d5e54d1b1563ba9e4dc8cf1136f741cfebd))))
(b 70
(k 0x10f3dc3062a5e8cf264e94153e545115bd050998acb55f233c410a6793260d7539325265b95a6e8afaf4b73962a0afba5271943d43395e31b)
(b 60
(b 174
k0
(b 186
(k 0x22b2354c78a74cf1155c99e5eb043062a4e85c95d7a10709679fc45932569423793a6782fa6c8b1bd82296e939c1f46c6f060d2c9f154b52783)
(k 0xf141ee6c18bf4b2bc2f467a524b62b4b2fa0a12dc5a236f1dd5f230b77887e579053050f2dc8e759233acb72f9cb1b)))
(k 0x5f3dc50cbd3f95e11156b94eb304bf233c447))))))))
(b 158
(b 90
(b 175
(b 117
(k 0x2f696ab43cd315209e99aad0f5e9a68ea82932441530d1c556266ab5ea564892e69b9c24536a596e9587f4ad4b2de32a1)
(k 0xa9a7d94a5a5699af55f27e88824e42f95eb026798b0f324d32329989fc4d3d2854b15f5de3719555a6a18fe87a2211d89d054d5153d4e55557d1946df2b7))
(b 115
(b 172
(k 0x2acc14753358d1353c4ce3aeb266749e286a9e5695e76cec9aa7688a8aa8a7290a3af9)
(k 0x11b5589dc841e2ab7ca771b044aade3115bcdd2b40d131139da221a71b26ce786b6c2bae99b8a7cf4fd33c4da22baa6a7ca76f18d85ba770d99a43192268da66eb))
(k 0x73aa423ab794a8ab5314c905b992f98da1a629a705020a615baa5f2869829c93acf0b78ea5281a1a60ba4325193a56a5595a6d9111293fa729aa3b0f34cf940d3302adf2c99b9b6a0a3274c6d6ef1)))
(b 106
(b 112
(k 0x54a6721089aa55a50c54c53a41223ba356a21a5a9ed529998acf0f987a369da66f10a9a587b55cee7ca7699962bd)
(k 0x3144555a22a6b274b14156a2ac9b4cc5f44cb15e9431933c0f715275475aa666287b3b56f51d331d57a67c3c7493b40d0f44d115ea0a549f2db))
(k 0x105032b05331519cb7274e91d26493a6282c4df5b5ba56f1)))
(b 106
(b 115
(b 137
(k 0x9ec35473ec4461aa3a769ad95092372f2723390f5688fa264650a5a15246d5d6f1d)
(b 172
(k 0x253b351d1f63cb9aee1f85796e0c455f2549fa5b9ca08d4495e3f6b14784a2a1ed1d96844c75738fc8c3ed2623895a4d0d3b59e44885224612de3b3b)
(k 0x3e4456628b2c44d926968eb090f648c6b3ed1523d32498ae22a6914721d3ba58d649a2c358eeb992699b29fae511f91a5ab7)))
(b 175
(k 0x4341f71d2348547d0f061438ee46a65cab92844351f7aa1296a461fb1f0af2d33d7787b14245094991d47e1e9190f08b54c74757aad447ed6bba469c8b5aaea947d2d8e942b7)
(b 125
(k 0xa896f0d87a32a94e4912750929a8e85061e99a5ea92d61a1530d4754d7cbd4a1)
(b 160
(k 0x4ca44850ad96a728caa436d224e952b5028373ae9f2a99084ee1e91a967a9ee5ac5)
(k 0x12d0f587a46c542491ad52f4e48d47423b1f879ca0db86ad4576825bb94b9908545f31f5353d16b1d7a82a5f2db474b90a987b165aad)))))
(b 115
(b 190
(k 0x8b25613a371cc8919cee1d91641aac6b084d6d2d6da57033ac2b64719d0b6da1f3b)
(k 0x56d33092badb22c2dd569d8f64c9065dc9aa3eab4edb6e722a8f96e0ada248eb5ced532ad4b50d1f8790f2ac47284891dc831ed2b40c9cc7db6f1))
(b 112
(k 0x42ddd1f2752d4ccab46c2a63acf23e8299e8ea5a08591d3a7d1bd1d339b64886493b5b10f4bcaa772669da1e4717cf6f1)
(k 0xa2a74890f14eb147928491294b13d4db2a4358f68f912648f2909d615adb549ea414770239ed0947d339cbc53ab5)))))))⟩⟩,
⟨⟨(b 186
(b 142
(b 108
(k 0xe725234a10cca726cb928c205729704caf49d3992ed7)
(b 96
(k 0x17c6f47c974941ccde4ba8411cc6518ae4babc308de9f85798e3ed7)
(k 0x3ed466f16c14223878b642932198fe9f92e0e55ca5ca12d47f3194e1434105ead5322da7a1133d4b89a425014f5435f39854d8ca119e8b8aeb39426f4fc330fa67a5d465f)))
(b 172
(b 134
(k 0xb580e0c2c6a744e027892e72986550c95a9e28495211584d34cf44cc3809e480abd211865a982849ca4a91257af41de1283a8a9286f515e2579ca9d)
(b 174
(k 0x1a741404e5274bd4cc34e4a5ea02729f27715d80a120f2a7304bd8aa4aa0a8417e7717a534493aaf)
(k 0x16b5114b80a428a9e4938e64d982bd1457894280a74255b64b95e509771ecbf1fc730ccee16a5eb6cc127536c3)))
(b 147
(k 0x59ced13d3ca3e9f97b0129cf113f61a26c38fe53c55330bf539869fa3efb)
(b 167
(b 82
(k 0x771cca114c2f4e69f866454339d8b5c7ca35bc39d7e4e17a9ec9d1f3c4c948606d1)
(b 102
(k 0x1011e4404dea5a669d454a93ece9)
(b 97
(k 0x736b95d3348d4b02b9de0631abc16a772b9629b9bc972fc1d33d4cda29f10344d5e6ba666192e2f)
(k 0xe92f53f07b5e986399924bb04fb2bc57266b195ea5a460631cc9ebd1e2a5a8cfb4cc28caea5abda289))))
(b 137
(k 0x44d0130c42a2a78bec14d38ad62a28602869a6790792fd39509a644932909529d0b13993e178f64dd3651878943272c4febd0fe9f81fd6aa31cd4b1e41bc5b9e90a3ba669d688736192ee9)
(b 117
(k 0x3bc95a69d204891e50d3e469933152844e90752c9730d429f9f6699726bc0444d463f8a68fa6639a0658a2e4ddaebd07f28c73508a314b9ec0cee5894e4d92ee9)
(k 0x10328d6b0132421546e93ec28e02a5a8a838a63183fc0521819f628b073a53952e3e9d)))))))
(b 194
(b 174
(b 172
(k 0x6499e94aeaae93a3e6a31d4cc99c24f54d42269291a6267a6aadc0442ab2579da98ad6544d74fd332e54f534af2b2a8a83532ee7db1e9fb0e5e95f5d2e8a129c9b2f58315)
(b 175
(k 0x13f53d7f449b65f4dd8730417a6f729827b827d3db610a57d2d7e6b089378a67b9b62857eb70fb5a9a6509522fcf2a7)
(k 0xbf053aa63a60a46fb4cc17efb7296af54243d67e539f66da9614f4b36e7b01)))
(b 126
(b 151
(k 0x22a7f14c03384a84fe5787f4e99e539364fc7c9e94e13b3d7aa2a1153f9eccf27e1260c0c29e125b93e5783312750cf5150f13d93f093fa66a304f4366fa58d627aa12349927c9d3fa6673)
(k 0x1eab7109474cf304db1cc7980a8499324f9080abe125390a146a727cdb7a89ec051f3d5334ead49c96e4ea1222b09505194dd231424eade3abd))
(b 134
(b 172
(b 66
(k 0x8097acf4541525ea251d4563e35a86589e250a1a94ad40bb3f525638fc242d4fe23a7f5c50125c73455127894efb)
(k 0x2f6525c5e24c9f28a880c7d15848789fc4f2bd435a85a9fcf12651550cf97d9ac13a6b2fcfe299f6a7))
(b 102
(k 0x275273d5153ecb1)
(k 0x1e30948ce513f1ae1272a469927e399825e9364e9622cefb91a329b8a61cc535b9cb1d0bd2dc6b454fe1152f467af93a6b2dce6298a92f49d58b6c1fd7a5b9ea15ee541c9d3d53335962bf)))
(b 166
(k 0x50adc9b2746b30415f5ab6cbe2d49d3c4cf19cfb53a8c20323cfabe8ca3a5e982b10b55397a2029d45542bf1152f5722f5010c15ec549d50876a2b5b0be53dc4b150de30f)
(b 158
(b 172
(k 0x5156b1d15f0d0a1544c12755b8ea668cba5353e42dd42428af284a72c50d26ced2e8a160c5421ab5a091216a9d2dc79224cfb891aa19daf1)
(k 0x78ac4bf4fcc92a53309eadcdb929039197e27abf8cba43994e5b9831513d4560669a7e4099e58a1a1ad3f26c3314c4c93a4dc0ca713ab178952f5))
(k 0xe906b198f62993699c3cdb4755f))))))
(b 202
(b 174
(b 106
(k 0x1ca2f51ce453454b73dc3e4d63e9327bc0c849ea405153d49d72afc0eee57d8bd5e4cf5453356cd70f)
(b 66
(k 0x2dcf51a69f9ca809433d09ac3cbf3ca069fc5420f1587a12919cabd17a43d31574e53754fbbad649646fb)
(k 0x2073340429e021a7074053b3d11da9a02fb1533e67eb58a741cf942499394db40cf3150b9588a6688e5344b150a2e60a6623b1536c8aa72e54245ae2b0f04150adceebd)))
(b 126
(k 0x5ec7cf73f90e358f65793e39d3c58a464f8be57a668fc9c08591ad562318e68aa127c9e257813b1f91a12399e27f27d15508849ee4e9fc9f5e96c5ea9e9fa3e5884f4e6198a6f747d3a5794e6f)
(b 142
(b 66
(b 180
(k 0x4297b41594a12dc9744425e3a679024693e3d9622d94f5f07496ec6a7c8c16f39a7a82204b527dd303074a5cc62d8a653880ce4db4754717)
(b 195
(k 0x992f5251124c8faaf2c42c57a4c96ab90991e8e64f8b52660607a6b5895a8505b4f8a631a7e4850181946a1)
(k 0xa720f1d10d818e64bacae90a18ea62c1aee91bec1bcdb398509bd46539d2199ee29851d3c5b25d620b79cd95214c60715)))
(k 0xc6b99bd4f0cc9f1cc284732653e1ec9f33cfd1bcf72655f030b674ac45b93e13d5b9bc5b04cb521c538183ecf4a11647b090c0cfa2c8cc2a4aa5351962a7))
(b 158
(b 66
(k 0x3a4bd4552725c2fcb1429f6a70a961846a657a4bb6c6993211a75254891f5e2869624b952f5)
(b 102
(k 0x5ac54bf274fb029ba73e5a874c85158189d589f66f)
(b 78
(k 0x265826d96ebd23a1994131a06699629d081a756a5f85ec3c9d5babc730bd229629f9fa1990f2fc274e631a7e5fbc4b193878c3cb1234fd2fe9e17f3d276067f)
(k 0x1993b5b14c6311d4e8b260860d3c5e40d6e7f1037a97e87abc33d3a6d8b5284592a4feb1))))
(b 166
(b 74
(k 0x78bd4a72dca0a1e3597e243633b9621e363539e427b414cda6808591ad3d56d8b1dde29d05f878a65197e6085bc3ca33049d3b962bd)
(k 0xf315879f627ab12a453c04f93c50fb196c8796211f879e4be5fa5cbd))
(k 0x29ba5514cd0f))))))
(b 106
(b 182
(b 172
(k 0x47e02a1b5c5b26c471dc3d4ee2f8fe5b8961017db5c94c4c9735a3e0d71317d1f1dca76b047f3e1f298c635a275b)
(k 0x16380b5d5b6f862dd2809eadf299a31f074c9d3a6f97a729ea89a8cf717a908e52f4d39ca0204ea6ef3814151f4ccc0a02849ea93a678b09b5ad6dd303))
(b 142
(b 96
(k 0x4fc9fa1e8f831c77175308e2bad6b9ccc5aa1e10ab531d0c1e47b13e066b85ac0cd73192e239875b)
(k 0x4c98cf714ca316357e3ea7a7e5184fad6067e9875b047c5ab629adebba868b9eeb5a9e9986bd0c471bd9f4fcf75dd634cd5b25e1e2a539275014853f265333de066b))
(b 174
(k 0x2fc3960627ab57a9ac037d6f0eb1ce6068e9ee298f91e4f528509404d35fadca322abb9caa191222a8918c94a66a1a2a989dc1de6aa09a6ada4a94a9245666989aed70f)
(k 0x5eafe42999ea23a729e28a88f43879a24db5c40cee8c8b52fdeaa7a660ef9f50d2766d3353e1ef7))))
(b 98
(b 142
(b 210
(k 0x5ba850f2149735c2854e4c8fa2f93612e2d9ac6b8b6a78f8c316c851ec9726e1e331ae3e9422da065b8fe4e82dc3cd67328c03ea15e9ba0e950af4a72d92e20abd1f4db29daeb1)
(k 0x2da9c2316a3e9d273093af60a3e9b6879d253ac4a30d699a7ea98a1a666b26c858188a8d64c93674d0ce608519af45eb5ce9589478b))
(b 166
(k 0x2f51f28c24ebf53bd47315f9385e8ce3e91b6c24ef15392948d273ba664c51d45521a1c3c1dd6e8f9ea1dd461e3271ad7e918b1a9c992f56222a774cd0d22a8ea8501127bb83cbb6528ebc61f5b)
(k 0x1b6a30db8fac60ee331ac73879ea05b5397b1f2dd6f53d3f08c7399b5cbf3a4c30855186649cd717a6bd8c6756c9758a668f85396c2356c9b2c4851de1f23)))
(b 210
(b 82
(b 134
(k 0x9d359b6728ce5ea7e17d090bd21274c71f142a19cc3c97a4eafc7685397ab5404a94863e618e653)
(b 142
(k 0xa3019c7d7239d3c7b0a6508e64692e4a96c6302d50a331148da78858192e318730bc33509ac2d50a299ba5088f8cd46a71724297a4a94a4b91a548b51d542b1)
(k 0x14c4568639a067497e485159fa9e2b32547427e335aca5234861ef749c87a3a69a2a454bd4f4b15c89d6e8bd62c5b58c97a08b1c7d3715393a828a9870f474b178c1d09)))
(b 174
(k 0x1034ccf51ca9730d072fc83ac61a6f54550999a9c58e4299a2a0cc779fa0eb719da09f22ba9fd4e3a5064a72a0284909456670f)
(k 0x2fc2c517af93f9ba329996e53937535334a422a90c367e7497a99d04fd0c39fc761ef747c182b1af91f1ac775b94e0bd60ac4a30bc6b35cbf2dca758e6e1f34145545475534ce1f07)))
(b 134
(b 60
(k 0xeeb55ec3cf537d15)
(k 0xa704e9de8613ab52f4993595250c3d07344b720e68ac69f83ed3f6da8497255052f8ee12abd2d49911f909f65f13a78a2a7d9de1e63282a9890c3c993443b17cf5a19cc4c97a4ea0ebf))
(b 158
(k 0x1257d9e28e96e50449ddaf154521299fb0f1273b9fa0c1199de7e6898c4761e0f187c9d4f3b9fa689cc1e29d5e9421996a2d4a12a4c18e8a12f4a97e8b53451ab114e13af13d4bd9392ebf)
(b 166
(k 0x23a5b43cf1454a1a6a9e99fa0c7c476c723131a9a8a8e85abc5453e521a08bd48c9d2fcf53c67b27)
(k 0x23a878cc97284530a6a749c1722fd1ae6538b5475213ed15a191ab128c93ade1d327a7abe87a3b2347cbf)))))))))),
(b 147
(b 163
(k 0x17ec34e96e7929cb911747d2b28d72569667f96e09b45ab4c13cb7ceb3bc22eb925c6129c45d4e7b9feb743dbe91)
(b 157
(b 146
(b 95
(k 0xc12c42c551929e68ca8e8fc3cf7096c5d3a5795d18572248bb077589764992c348ea5a91851aae770fa3bb0cdfada3eff)
(k 0x43cc112e45cff24a7725d3ab109294d211a492ad3e4435364b95a09287a6ca39a9f2b905692f0f3fc77589e44d57289))
(k 0x2367bae4a72fcb313ea8890a748ea4a96a42991e57e7ebfc85a2e4d95a908f244932819fedf3bcaf))
(b 181
(b 91
(k 0xc337cf721aef12d4d6ea4c976ff0f73fd1751d0f6f976709d725)
(k 0x22902ff0e4591a4992ecaf3bc5ba1e799de7f859c750f3dd0b4483dcff718fa5fa5b0f4ca129d10b569de0ad7fb0cb123d4342ceb384973bcf737cb72ce1e7ca1279))
(b 187
(k 0x38c1323cb0dc67c912539665fbfd03095a44e11e5fa08ba7d229ac75254349938dfedf3ac275c6ef)
(k 0x17681225c684c3c45d0f71bbc47cff6e8ba93230a8b1d0f771c948ba3a53a52799da709d685a067ba461e849df39)))))
(b 151
(b 142
(b 111
(b 162
(b 100
(k 0x614c50d474fd037aa5079ba429108141952488ba268ea09144c3d0b4d2569c9569ba66606430b)
(k 0x2463e33a4c3bc9144a3c991dd211fc266734ad173b9664895347aac54a9a3ba5686a166e90f1fd022360224b5b3742a63a86a0e8b8eb2947c5a56e98c0522a7))
(b 168
(k 0xbc77558d92454e14592a9d1f45cb3484bf4b05f26d522a485185461849320c42a6c7d4342f304534382fa8d6655886a7242a8c9b3b89328ca94944d0fa853754f2b0778ba42ef)
(b 180
(k 0x106a31fc910de2128539cfe9b2dc20e9142a2ea70e791a12818adc0d0f435227a96e8f)
(b 144
(k 0x14682c5c8bc249129c6f1fd213d50d14d82a570f21e5192307)
(k 0xeb0538c6f2450721a8ba0648a0ea709b374a78184062e7729c6f4ee0a7a9fa71a0f373bc11f2382a1e539368e9227b828dd6779de1a839fb2b)))))
(b 113
(b 91
(k 0x4760ee104db9d1e879ee5bc7c8eab690a4a44a665ba3e3bbfc12e772549b519563590e07d95a8cbe5b9df0b)
(k 0x10150d37164fd4ac04d47a050743dfa8293244a12e13bc0beb75492a409464cbfc95a7a2a425d667fa263a3b9de8086f2546b1dc9b4041f546ff3bd030b))
(b 112
(b 91
(b 162
(k 0x94c7cab096a0e80c7c772f83ba0f3725b1f03bcb7071749c7529a7c4a61a96a3a90a4a2d853cdf014963ea712f86894d4e3e93880a7cab50e2e8f)
(k 0x13702fc0d1e7ba0f1f3bc21ca91bc53a5829a24773053ea39df0b))
(k 0x1fe534aa7ca7184ef090c2d033f4ef41cbe8691e53a050121617ca70ff47cca8f21e02a9))
(b 110
(k 0x1850b214476167fb7498851c626d6ea4a1184c48a3097d0a8943447906448e6085d35129597cef23d0a48d0d4049f40d07041c7e9a8bbfc21a812154e3592a44c2dbaa9)
(b 117
(b 103
(k 0x2fa44311c4952249911d4487e3d9069f2ac4ac9b3fd078fa2ee721c24b0ba684c5237b19c9b0ce8f3be1a69)
(k 0x10b2246123a4cbfc3ba4a4d9fe062ff42cf5495128090b50456e0eff4cd2548a8c16d3e05b85a074b25d0747d0122e83a02ff48a9ce7))
(k 0x1fe30a9c9b28c1ff41539364f94610b56e1a8ba9cc273a44791369588ba6d2673895c0523384e73adba2672b56c9f13e933be1612285a04951cc7b1c44ad3186a3a94a5a84a0c39a2e95a3dfea9))))))
(b 146
(b 162
(b 91
(k 0x7923c27d8247d6d3120f1f4cc1dcb55197e1d55e23ec15d96c29abb99aa2b0a725a815d1ec1549c44496a14c7757a565497729)
(b 98
(k 0x4757e2a8fe33a24c32bcb1434792040ca8f22582a9)
(k 0xaf03fc353258ad4792fc9530d4d2ec812e4fd22411e33c8d6a2f97e5895e838fd29a5c98258c8cee61a8c4991e7e8de519725a8be3596257912a9)))
(b 172
(k 0xbb184b11365da5658c344cc8f5a986489124fa0e58b84535fa7ba0e5895f1f)
(b 157
(k 0x305232ecb92d40c18fa869f8b973073dc28cb13049f11ea92be470d534fd)
(k 0x27d3d474a318427e3e9b97698c1cef1067393e83a2e98a7a77a4a272512d54d18424e9aa949647053dc28d064f87ba0cef54a6222eef41d230d))))
(b 144
(b 162
(b 110
(k 0x751841c50a30a66890852254e3f8ea4691eb52e4102a76ea164293e4a833c3d3328d12a9)
(b 102
(k 0x85a3a5fa5a2090299184c108ba0d316eac28591260aa498a168688eb750b408eab50dd67eb69495b4cd073acdd435299886ec5d1e91)
(k 0xd6a9264752fc8102460ebf518474cea91dcc3264b1415829f1fcb5)))
(k 0x14e4ca3c952e4913047f22e84cac609529593643d23424f51d5664749145c4351da0c2cfd48d4e0daa725453a24a930c91044aa4914f62ec14f9cf07))
(b 141
(b 162
(b 91
(b 187
(k 0x14ebb1079895294845cc6a7ad9cea6b0c256523bab6449520625d144612548d1d54eb7)
(k 0x3929cb7b6aea44a9b210a7908c23ac04a685bd6d0b5368293a0e99a630d216ada6694a9a9c85ba72af2b637a9ca31b6824f847a9d131d))
(b 103
(k 0x11e8d24cc31653142cb520c9f2244692a5b90a388829b52144a02b311a0c301105064fa124291210733a148d184839691742d3127c894b502a7)
(k 0x58976185669508e97e9f0858ea664ccda83acca34aa24af040c2d315191e07580a3c8d4755e5d8206171d2dd012354eb5036c2d4e5da12989122c9060773fafd3eb48ea99)))
(k 0x21e82986859b24f95f2339cf32dd092cc11d2ecaf79a5a80a1a8594e912a56e25685a9d2313248aedd707))
(k 0x50d327f0c0abd0153c2cc10a960a1e48a2e49cac878913acf525657952a6a6248a9e1a305e62d5734c42966f9297299b04890ada9e9657bd616f712b999725895e94a428b8c185bbd1f)))))
(b 111
(b 163
(b 142
(b 162
(k 0x2a49105f548ee931fc0c241a447d204de3f85460f2b1d5173d5053ba8c21f2f6ea2e244a9186568f07aa047585841985524791a988fe5b885a9a9497cad495214c559131839d522a7)
(b 186
(k 0x20cad12641837a0cee26902a3234731fc8b2ac21cf248885ae44d24cde9b2cc1270b1f48b244c215530a4d09494dd548fe83a9c2463c93eba73922424c1548b7c353947c4d574773748fb9cc28f)
(b 168
(k 0x21e0a4da3a0d2a9494913754f1b08bce546ef)
(k 0x1313dd1746c9108b538fe339665192235ab6779063b887c34b90b4c6e0a77c5ce747cdc093549bc8b15c4f21d365b966ad8adccd1753848aa4e7184b70938791648ab51f1f))))
(k 0x41423cea48ce4bf4851d030c2d023a96e5691a1d52298a9d0908393d0f4dd092bcf5539d67791e49b64e7))
(b 157
(b 171
(k 0x3fcb33dcd91fcaf3bc8f2ec549de609263f87f28cb1504312e4af11e7caa646e30e15d50b2b4b22b4a71550b47d1740885a8c9926cad9288f9a552df)
(k 0x2ba4ca0ee3046cc2e16f9c73d3dcff0a7839fe4795e5d8a909254c8c7f41cba8c254bf5c65b89ebf42a6b6ff6fc74ef))
(b 103
(b 179
(k 0x670544deff879b2919ee8ca9c61424c12dc8724ce71fe43b8c17271b492224caa46885c1d0da8a721c307428a72252b2cc8f08951ce55d7fb7caf)
(b 171
(k 0x12b21ca7029e578126e6615b8142c553bd26df2cd0714e252ff55429d02a090b2b4c2696fd44af0693854f21)
(k 0x1c74d0a0c1423e5670a3e6121739215be7f811f0595936df2bca73febb095452548491)))
(k 0x3fcdd3654e8484490375125bf1d23e909c27b9c6799da1beb4a054d2e4891c68390273ce5fe7e87d165195d54d3861a77a4479))))
(b 103
(b 163
(b 141
(b 162
(k 0x2cd0f23d392c4b727c20d3a15a47a766a868c20db3548d4d1c65b0513e0569d0e4691851a499224bd0b45d232c4b309f61d6d3340a9d09)
(k 0x186a74ad2d424e713e2e53635822ef7232451e2b70f45d1b2370b53841c34b355487a4659a3d1f2e656df))
(k 0x6b85926c32bcb12cd1f23c42e4695a0e4995ea7023e2f2b2ccb73061a5c86cae4698f89124c9b3042566f4dae6160a787b048f2b43061b2b3ddfedf))
(b 171
(b 142
(b 141
(k 0x30c6ceb42cb741d1f15a1290550531369565b87b2d155385fa03940a9c617f8615552b0ca2895aa75986122d6f51)
(k 0x11e968e2910c4a720cab2dcf509d619365696e0fd95b049b99a3e29d1f7a9fe1ea7fa0c9b2747ea4695a3c53adc3dd0620c875391630a0e5b91e7fb06a26912b479365b9ea53a5a56a4cb3))
(b 146
(k 0x4391eb92bc43cc39b9c28f9fe93043cf6af30d5a419ba9d0933d61e41a2e7c9e67f9ee83820e574524ddec1)
(b 136
(k 0x21660a56839267ab0ceb13a60926ef083609ea5896657bdc99a361822dc94af7ba5a599ea46c9f4ce0ea7)
(k 0x47adc14681a8ab64891ea73ac9748c879d616743040d06a30b53a130702e5eef535a367f89b2c4b34e93e2429693e99a46dd2cd4e49b84ef))))
(b 91
k0
(b 159
(k 0x13ea8c3d2b23cb35bd2947d2396932a6bfc59a567ba4296896a9e0e4995ed93d4e725a7a9863089f4b5053f507474ff60962e3)
(k 0x12b375395751d4852d384f51726e9b24f95e79c1c11f0542ce2ef3fc42e9a96a0e216715555d495fa7f90b256a69c5554c54347c23e568288dc15c27f818656b38fcb5badf)))))
(k 0x41e3a40c844f83aabb174347fa2e8eab496a8e86c8dc685bd501)))))⟩,
⟨(b 147
(b 181
(b 95
(k 0x1532c42be2647962859fec50d34a8d5479d6568fac30afa191e8b90a75a6258897d254144d17359febb2cca9a8285a4a969d6c7)
(b 105
(b 71
(k 0x1490f7b8b1aa488a8799b25404db13b66a86a99d6a0a9221ccb25cc36dd743de4a5899a6d9fe95ae215f234ed2fa1d14a1a26a0a4a84a2e80a5f55)
(b 131
(k 0x12545c2ee86354bbaa91e51927134bcc707ba15433598e4985750c2c4691e5d99659a829790eff)
(k 0x3642c5c6489021e6db4ad0e853242c50e47a4ca1b1c45a5687aaa6c9226da84ff2822b9965998a4981cb6d09314f650d2b43cf722d1aaf)))
(b 85
(b 225
(k 0x139224f7147a2a823ea1297c2d5522c43ca645a8232d413e9d6d5029c3d4169a92849d697aec51d76579965998a84a5ecd)
(b 185
(k 0x1aacb3154531cbb23d2b0af6dbfc1f61743037c4da679a2f55)
(b 245
(k 0x5db4d55149b5abaa7a667b8aed9d4351555a386691c7b236777715da1858d250ba2a627f8d5aad4c5d9869dcbc21daaeb)
(k 0x1a67bbbd3509234695b5550d34aeba7fa8299c8c2867bbb865b6c7da0a5ef30a0b6f0aae99abea4445c1b4ad3331c588fb41b9a769792b7586f44ccd43da771))))
(b 185
(k 0xff89d3cd52ecc70d3a99b63dcdba0a5f0b06b85d0c36dfe80cac32db687a2f55)
(k 0x23cb30af35a02929fe7b0d52ecf6639a4be9a68d0999a4b13d8659667b30d424adfe8b8bb16d2f24d41285173fd1e2832b3dceb638bb3547d42cb331c2167bbbaa663a8275bdef25d)))))
(b 163
(k 0x4bd614946395e8dca5234b53944d310b2c9529959ee9899ac912985a5689a468db649ca5a639764e48d594c71a52f24e5606939abca336d2f7f96317)
(b 177
(b 193
(k 0x2e3093ad2f45c71ae2a1a12a69b29888bd154d28aa69a52f3af42851e697aa692a828b922990b95d95e48aa6a4a2e5885c58e8f1ee4c922b171889ac5674256b5754d54d2f45de765)
(k 0x2c6462c5431a57348dee87b8cdb25266a1ef336461852b1d233acbba18bb989e65352345d29252a4d4c52bad4129ab08d248a2e79d951f2b10f718a9a5edb335e66c96550d595347b3ae572d))
(b 167
(b 193
(k 0x2af2b0c195891cad766f966d90b192a5612585a5657b293242d2746d1723cb148c20d7663cacd2e310b5949295b24b9a463da1e98a5ef3)
(k 0x24aad2832b5d4cd4c40dbb0bce464be2e9382bd5a42ddcff45d9b4bd312e34107d58732acae298a93653ae5745))
(b 193
(b 176
(k 0x1a52b2ed7944c9498ebcd04b10a3638d6419625dd94ff)
(k 0x12a64cac6914658a369597681a46d90b2d054728cc74a4c1264bb8591ee30853561e0855d9aca10a3bfa3c7d8998e09fd053b24de5292822b9776526616d3))
(b 121
(k 0x14144ccd4bd0346ca6a9225f0b336f2c4834c3d5a1843d91b0f1bcf794889caccd356cb5d)
(k 0x2f2f7a08854a656a499b0b0ff2147d1ad3f31da606b3daecb1719d70f12f6fa467b8f74ae8259c5c5250a8da26a0aca6c9714bd415962f2d)))))))
(b 163
(b 168
(k 0x2527f828e8730ca656495d2a599ad509cb4e8e99a620faa3ddd534be566cb7c0ba57c86ca6ba62929b2979be12f4721cd937e5660c243a6120b33eb4e529f87fb0cad2cca12c6426c9aedb)
(b 174
(b 132
(k 0xaa9a44ae72a4a22aea627b12b5550f5316590a4aaaa6266b249f8fa4952b1f533aaaa67fb4ccf2726da6695a4a67a6296aca133aac84db535254c68eaf)
(k 0x1ac51d46a799a3365a9f9474b5319588ba3c9353e72df2c453e5a9ca565e67e2ee8f4985c8d67fc86ca45d62db))
(b 162
(b 176
(k 0x525254a52f2a684a4a96a5f2b153a7aca67a5f39059a24c34198e45a5e668a60a67d3a4cd51b5c479466195a5999a94b6cb1)
(b 181
(k 0x95b0c32c8784aa733244a6aab23109a7aaa9c99ad712ba6a76a7b0a9495a19661d952f35cb32c692db)
(k 0x36d2d12faaa9296a531149cc94c5254e5090d74c64e9684a64b47425534bc196d5a9a9f3136c2365284a5e6d967498dba4293652d4a32ce124699e949d69daa6979bf2b)))
(k 0x133aac852328e9f9922ca6195c2529))))
(b 151
(b 177
(b 187
(k 0x18ed74bc978a240a1497a64979ae8ba426dd94d515352d3f6aae63cc8f554bb2c69e292d754dfe12b4954d3f36e8729)
(b 211
(b 75
(b 215
(k 0x43b0463dc69335cff3ac2b25999a4ea1a56d50d593a6694a5e959fc94a5ea1a66a0a562e90adb)
(k 0xf52f1b5391536a9326d8f66ba5e8b81a5d6d52649536cc1a0ed4fd0557ea5ec084cd832f50ceb28660962c0d05171ee34205b6499aa75aae4c98a07a813150b29))
(k 0xb52852f504cd0aa66d946a823d265531ca1408fe2c94a468ca4aca5391b420a643559a6b9b615c8f2ec87364e32ccd72dc58b6c07a6b23c5f1976a949fd0285))
(b 123
(k 0x1fce32e9ab8d07b316aa929c64bcd7b6a144cd1e579c67ea2e6ba5f65)
(b 219
(k 0x979c40d255388ba5ca8290d94195aa990cb7b90e850db658e2e092b0932e90ab0ccd574e435ce22ecbecaa1)
(k 0x90d05290db1a47127682978aa94d541a455114e25c91a197212ed945b932478ba23e52196854e517b29556344ceaaa0ca4fd4850913385a52aba8695a429cd95437d)))))
(b 168
(b 183
(k 0x1aa892eddc216fa59d7969ada59982a6d052f)
(k 0x38d94cf4ad612562b99f4943d5911b38ca138abac68c240d04b2cc52f0a9bdc48932c6af34133eda126cf214ff34e9a1f4a159cb7184a4c24b1335310b732d4258a62a69a6db276cb21))
(b 161
k0
(b 162
(b 167
(k 0x4c521584575865a9672b22443867d3642a09862934150d3333e3619f494b5214c646d511b50a4e91a6290817e9f1b48e9a2cd9a10f492e4c323c712ccc73365ad7)
(b 181
(k 0x5b46196642d3555083029cb636b724c8f2ccb5a798ed72ec2a74da0865d0442a534d35ca1153a7cb4cf8d90e9db54cd)
(k 0x8ba8c9911ba0a9a506463da76999ae43b552f14fa68a9cb52f0915b8c779d35ae95a4a698585b66bd74911aea09965790e599412252b6dd3411aaf32cc36ab4c5acd754e9299cb6360a6b736e2f29)))
(b 156
(k 0x4a45b686a699e18e9736d232cc1c555a6a5ad794c3c96896a9ad79899e4b62e99a723554d5e4d7335314b64628565335412652f33e4309)
(k 0x505a16347b264c331c536832908d428ae579323493a96979265296b82864294d24d31433de928512299a0c3cc1))))))
(b 167
(b 187
(k 0x5c5614c54aaea92a099ed545cd736cd938c5061e90a9299a4612ecd3665e43ccd584ad6bbccfd)
(b 123
(b 181
(k 0x52b54b335c49666a19b6719ae59dc4a19aebca9298a572307b91a5e2ab3325eca569fa264b36b99ef3)
(k 0x26693250af6f8af42cff2d52345c85959ae15f651ecd77181ed5f2345cb309991b5d3379d145a94a648d52bcdb1f523324b52ce562c4c735dc60f7334ac6bc8d114bd1779ce4fd))
(b 211
(b 75
(k 0x4bcd542d0f48d3f38d4d4454135cdb364fd025781bcd85395351191a828ba66f312346d4d584c1959ae3cce30ff8b9e6718f4d93acc59c9fb19)
(b 99
(k 0x15590bfc9195aa0a9e99a2e97bcc4855a6daca9ca830b5849cc6415eca34916a0a5e4299e759823f9b72b)
(k 0x10e5d6752512185ac28caaa928db3fd0b4950a242f3324a54947d4653236cff3252b4955538d5a81)))
(b 99
(k 0x24a2576535ccfa484adaa5daa850de70f204a0caccb5942b65e59a8642b6ccfb685d22d474ad7b3f42b9b6459ae7ea14cfa6c8410b195a8d23e9fe8b871214cf7999339)
(b 203
(k 0x8b51446483394958d1f4db12185aaa8ca4a5b43cdb695a3321324ba1e7554acff67984878a0c64ff1f5714c452ae25a9fb799585e5c70b31cd54ad313fc4fe3295a6691bce7271)
(k 0x4ae3242ad4a4a468ba5ef3504c9494a1856d0de658a62929ff21))))))
(b 183
(b 131
(b 132
(b 197
(k 0x56d1cb746c8b139948d6bc8d22ecaf22d0b0f085234655d99263a648f)
(k 0x7f9ed391ff2123c3fe429c99a88a4694a1e8921ea2a427fa46b2a7410a7b87992899299c9d6b281ee1f473ad0353495d964355306bba0646933b29d689a472d))
(k 0x139518d687926df018d5edfa08b387a964996f0b20c45d2b978619ee1e59906ff31cbb))
(b 123
(k 0x58b2cd722e9ca7e9696225ab17186122592df2dc6396a4892e6b82352f556486bc855ed53acfd)
(k 0x37ca0a32a6a227fa1e8bd1446523393f4a13543adb2489fe4eaab2108f554ff309392b4998c9835d11935485959c6a3a72878d938d214c8fb2d)))
(b 187
(b 123
(k 0x3da2eff07b579aef34c4165aabcdb66ba562bdfea4a6267c84e33f437d22b8a9295a423cd175289936c7b4bcd535d5e14f97b7cc7719fb19)
(k 0x2ab1107b5556588a266cbcce33f471aaa909fa3cd213f61e45cfd53657190ada785569edb4e4991f48931e265da5628e0afa4d4e1e95b55fe7eb4d31))
(k 0xb6d05430db8da1695af266bfc8f45d550f3638f697861b6d895552107b6a9666693234d4c619bf2f7fc44fd))))))),
(b 85
(b 131
(b 112
(b 168
(k 0xdf0db6fa7a5aab4792ccaf089c14fb2c96aa53949f3144e4ea356d25f8df3ed05a0a1e02a6fb2b8e6579bc923cce5caa1)
(b 183
(k 0x345051942861e6d9a25a91e99c4c0d2e55696abb034a5cb50b2a53149f50c89a84f647843a2c9727c8f28666d5)
(b 174
(k 0xa10aa9a482a5eafa1e7da66595694a6296a7be2428d6a1eed550a66479766d8cb4d07dd3d425a9a24797739)
(k 0x6aa84a513d2ee6e68a722b533294b52bdab05097c155a629f65296a142d52d69a0fba7a8672f3))))
(b 106
(b 147
(k 0x50cd51b52b44d0b23c90885a42899250f9c8daa10ee43d764d942688638d49b1ac81a1e6aaeca19c82988ebb31cd10044542e4a9929432df64c9a2819668793e95)
(b 132
(k 0x4ccf443e8697a9b5536cb54c5391765aa9b0504ad0d32388490e475508c25ac2c2fefaa092a5296a50a5a176652d6ab25)
(k 0x9b09932b6d2d57ccb38d0f12f43d9616b05494994e52f6f9ce0aa9b576992b4952fc8f6dc4c4c61e1d4629a25a9437d4c41d5425692a6893369049315424cd05bf0b)))
(b 118
(b 111
(k 0x42c1ed3251942858990594cd5531294a146d0b92b54a784f49b398590b5564adf)
(k 0x21e6292659a7ca337c3ec725999635a1e71a8450a7a35471414db184a19c9ca4ad89264db1c685c15312c89943c8b32d0510b2cb6e4aa5))
(k 0x859962c9ce0c222c2d134bd5539d6a6d9ca6397ea32ccbb085ab5b64c9426f842e729b44d6a7998ad9))))
(b 147
(b 95
(k 0x6acd4fe2c51a90abca528cd930c3485ccd4aa98e5d9626944d5e969a25194a1daaf1daa54b58690a6c1adbe799b25890e6894ab3)
(k 0x12a692422c92d2bcb70836dacddaa52c4cf4e41664d8d3355ca420db57bb5252dcf752a24256ed4e55e5b9b22167ba1eaf38cd9344959a90f3dc9b42e421167ba56ed4954aa1))
(b 111
(b 99
(k 0x9b1fc163051fdaeb718657b54b30ae4689e438b11370b23d0f599c613675465434dcd135676df)
(b 155
(k 0x2bc1c6933555e51a4a6596f3b21221eb2abd578ca6c85c1cb3)
(b 75
(k 0x1571be30aaa1be9b8c882b029db7c933cd5743dda6ad7415e93465371fd234da1e095c1461b2a6ca524dbe659aa257091c64d9aa99c14959c6a1c641aad743d5f0b9dd3507)
(k 0x425254ecdf2cc28cb39d91eab8256ed22d5f0930ccb085bb4692e6cadf43d374d))))
(b 119
(k 0x36509285254f5555053748c1857250946d543c2bca14d9465b9b26f882a329ea56e3364e33b27a6c94307071c64559a82260ae3354f34953d5296e37cf34ace32fc38c144f5596ac95fb2d)
(k 0x9b1a4bf28cb72cc35461a7696c650b4955e519666ca6455061b54b78cb0a04538b549b1fccf0e24db0d072ccb7082cb55e3fa426795a484fd4ad665bb7c3f4bf59b6612a1)))))
(b 79
(b 131
(b 112
(k 0xdb2ccee3da941dd0e4994a7d9a25783bc4d0d4f49f479e6b51054783ba3de628c1ee5d1b539298ee8f8981e6bfaaa727ba3ca36a86f43cf72fe16a1)
(b 106
(b 132
(k 0x7108a478d285a5e4a93e17927dcaa0914694d58e1ca8f5fa6431e264c8f10ae4bb1c8f48c7732ca372a8442d0d518e2b5)
(b 147
(k 0x95087c2cd123c936197e359031b47f44461c3d0b63a64cb0fb42e9e26cc787a568194642d7ea1)
(k 0x345330508f6fcaccb1364148f265be5997e658d12d52b1dc6b194a5255b71321e0c2a52d4755047b2cc24d86996fc2cc7)))
(b 118
(b 99
(k 0x2ce168993247b7c85a0a479327b9cec12fc42d7e42d466391ed504ace52b4848a52a5e51847d7d7526c7513251c2d7ee5)
(k 0xb30536091e6d9466f9aa994bce721c5724cfd1a47b234bf3149f0d5789b64798224c7536cc151966b51464ac9b344858d6609a35d434f345d26265ce1aa49a1e7b22c8d27d8ea5))
(k 0x12e5997ed901de0a9583aa86168bb7c4acdf86a0ad5216db5a895c343bc4cc726cd521a39c9b899aa3920a1ced989a5e88a7272ac26accc45cb56f821ceedf2b91a5fc2d82a3))))
(b 147
(b 117
(k 0x236bab31a4c328c1da9959a825b92a5f8d30d0bf35d6625d320ae775198e12b79932d734586a5)
(b 173
(b 101
(k 0x10f2cd2b28ccb0c37bb1cb12425998e51962bf050d75865790e5996299)
(k 0xcb31c692c4b32dc4795e2a96e51afc5196609b90d55351c48d2aabf2cd5e58a64d90a8d54b12dcd20d24c9b7519a89b25cb73ccb323cc72c4a305fc2e869da8ea7aaa95a66af909b2ad))
(b 187
(k 0x950b14c91a169422a9c75d12a286bf38e1e76cd45692a9a9da468bf2bc3692ac3355330d0ed2ab329484c9ec59a8a6a6d82fdf69543cc7164dbb4ac2a5)
(b 194
(k 0xad090acc90a5685ab4d14d9252cc7152b0cd92c4529b268adc1f75b58a0623cc72b68687868a64c73ee9e4d50f0e256c34a5484fb6a89cb0cc71ed253eced958b4a95a54e50f5750d21e774ae16af)
(k 0x14af315a3d98e509669b344d9166b7154b11868695a509964a9133cd662a97e678ed5a4e333c6d4e51aaf)))))
(b 111
(b 100
(b 117
(k 0x95954fd4f5514e41272f6c95d5ca0e7ea2e739c410b95d94fd6f9aa84a84628ed35505b2a1e5cc34bf)
(k 0x42cdf29a86a1212b7eccd0b4e5be9b3c41ab0d4acf12850b3f86fc352343d366d83f9bf2b42c5a60a9cb5442d4d76b6ce33b10b6da13070db42ce287a4a98aaa58a7a5092b184a16a9e311))
(b 106
(k 0x155071a68ea50a7686c3d072ccb7364a68fe4f6220934db5c8b2e50f4e4e2839663654278c2440d2b479a258a2685b7c1d536508aa498fe67b541ee56689aadb)
(b 112
(k 0x10d27c7f2951124cc12841dd828f)
(k 0x59a6c9f2b4a13cc933441f6a5284e278a0e1b6ad4691e0db38c150d37c38a3c84a1ef12853642d2b4eccb0b93897e41b6cf359829a3488ad7084e73f51e859aaa129582c3))))
(b 119
(b 171
(k 0x4d946c310f96b7cd905cc4ced35546c141cb7)
(k 0x9337cb938cf3354222b96fbb43054a4d82bcaa89304185865797ea538d34294e2ab9b232e0e5b9be4855f4d5234255d556221b2a560cf471bc49aaaa9e9aa528fd928a538cd52de0b2d))
(b 155
(k 0x84abcb78593269212899b6989b25bac26aa5b35061555415797e599726c96f0d)
(b 136
(k 0x51ae4b32c4af42c49afcb72baab982cc85b9fa6d5a4a56665a4dc1521)
(b 142
(k 0xe34acb345d2102c686a5de56185a0a98aaa9ec45133f4879fa584e33f60a9e828ddb69445395865698a2f2d)
(k 0x85add214acf30c76197e51962e344c5f84ad4a714845fa6d3b30586719fa5189597e4c8ed574ed215799ed5))))))))
(b 131
(b 99
(b 112
(k 0x395167ba0a2498a8f484c33ec4357e13372a2d0f3dcf662946d520a43d39414f65f96613d5fa72313ed1f130f77d9468797e598ff0b)
(k 0x3148a4695a65a8cd111e73afc9931cb30e28794608fafa16bf729c6659be59b0c42c9b50cd1659665f98a4c98e86a5647889945aa2644aebe859c6c728c7b1336aa2647afdcaaf))
(b 95
(b 106
(b 147
(k 0x11303dbed76c48ee43d8e8d95f43d0342c7323d0c50e1e7da166b2821869535551a3a370d12b7da0689b4450e067ba1a91a26959030a57e8f)
(k 0x35a1ed53448f4f4df0d6c2c2c4789b1135565ebb6d9c6858e2266bb6aa1f0502fd41a1d1d1b39dab0d))
(k 0x17ead2cca337c93354c7))
(b 105
(k 0x256a3394bf32c6fa0a8691e0d26131c309164392abf32daa21e691ec8f22c45b1d0b116498d647afccb72abc3b90645824e0a292fcf31151e1270522cbf42cb22ec44e825fa3cf320d0b344d2b7)
(k 0x859c45914c77355464598a5d9363496ec1))))
(b 99
(b 106
(b 147
(k 0x639d4bf2b50d1ed2107f639121d51e26cf638914719965ba1a909128d1c65f95a5b996468be619a431d1a388fe4d9a22171161a5a99)
(k 0x44e1ecb3550d1196f8e288a0ec50f64c9111c49b3f52d28a0e59843d62e342d2bb0859addb232cc523cc32fcb32666b09))
(b 118
(k 0xc50485cabf6aa1711434df4ecd111135de6689c48d30423c995ca1609979ae4bf485ca78a6d07026ead28d3638a2c83728d6216bf498ea65a0e46b8cb3)
(b 112
(k 0x414df3ccfd14682966d943d21434f741c2164517d4f50cd56b91ebf)
(k 0x732b49b2c4c12cc6091e4995a4c8b12cdbe26c8f2b49345b64d539c4d4e5154c5434fd2ccd16f9820859fe1249ae422b05b20c16ca3d7ea3))))
(b 119
(k 0x30546bf1bcc322c478c278a24b910d6a9be83ab415edf86a4288a0e99)
(b 117
k0
(b 95
(b 147
(b 106
(b 171
(k 0x55c693448d255210d53b91a3892a68cec5a52a689daaca832d)
(k 0x58cec6b1fd0f4b4162bf71c44cf0d52350b2c6763b4c34cc47962b942d362b29ea3ce342c79bb4d14c42ba4d719aab10b9959e6989db55889a450dee1e7433b4d10bf79d54b154e2321))
(k 0x88a5cbf136a3484438d24f8d75549f2e4933b48f4d9a251a42c3))
(k 0x8c9b66aa26af28cd92cc9d9270d))
(k 0x4c46972abc0af34c45ca5bab4c733cb3254a3))))))))⟩⟩⟩,
⟨⟨⟨(b 90
(b 154
(b 156
(k 0x2649d04eace2e42a82e52fc2fd3ab7)
(k 0x6d818646a9245caa7aecdf24a4c9b697899494e7869fa809d216a852b4a938c932de0b3710a5493a10534ad4fd3252f2cdbe1dc5695257a2e598fefb4cd11729cf2b))
(b 142
(b 164
(k 0x1524c94e9cb75050779998673a2e4896216269235534bdbb4316b56dceb3aa642a0aa5a2e4f5053956199cdc5955392a36a585aa6d5321d056e8b0a362f1f)
(b 176
(k 0x2c24dce1549929e9224abf54347ce9056b8d9261941165251e5615a8b53646128cc354c151111b4366e4352f2b4b395a3f01)
(k 0x1012427e9f255cace33d4b73840ea851e49d5e5255a992589d2869ea13f56a5690c04913a4e33d5cf1f16a7ea1a272e72d273cad4f464a7474db7c83cad4c90b59b9c285829eb1b)))
(b 146
(k 0x4cbe51d4ac611ac7f24d1902d5254cc8d3a286bb48d2b72bece1435333a50511f37a22918e74951f7da1a459c29992315a42ccc7f28e0a74b2c0b31d5a952748b12bc7f24cbb2a532f5)
(b 178
(k 0x3942d96214354b9576659432cccb95bed3729c465fa7a9f25bb9c54a02e1059addba0c354b7533729ce06195b746950485414e1659eaf3)
(b 182
(k 0x167375171535791a5da3a7ea5e65cacb147c4fd6a202ad3ee56ada867c8a7be50d22f3725e8ca1a7ca3a2a5fb2b61b9ce11ca0c2e7374913a5967a93a9985493acb264f52349f39586f3)
(k 0x4fc14adb1465496a52a4d537d9e6a5a6e538fd1fa16f7eb9d863fbcd0d49c93495050a973a5e4b966a9bed3365cad03))))))
(b 105
(b 97
(b 144
(b 158
(k 0x14129c771ecb10deb32fc989b6a38ee72a3653abc23a61244de3892612b1b92e2b8ef3316d21244f33d84ae02a7d554b48c26365aa92e539368dccc2d8a64a8ee24d04d2cb)
(k 0x7791b2cb30124751edbadf12e3da563bccd9659c040d26f2154e3b837b747759837a447515d0f21e7b1a55e05b3a89a991a53f07))
(b 108
(k 0xee79a3aa189143e0e95b8c3b93edf2cc077658de6992a2e1ec911c47557966f7)
(b 72
(k 0xd2a737a16df3bce33cc7b9e677accbf23e859deaf)
(b 54
(k 0x1ee9bb7caf38ca741c405ce3d8d2879c677cac1a46f539c6034a15ee9b39ca7659664f95f1f3ec0d27765a368397e539664f95f0b)
(k 0x34c2c95a1707196f340ce32cc32c6f7b86e2b92e7983db2c9f2fc57419661d4611a49140c8b53c7c0f6af20c977ba06839de859e64f96620d4e216f743c991a50341ca73ccef0d)))))
(b 85
(b 63
(k 0x1bf0b27c932dcf725c7baecf338c35877858559850f798e370b2c0d98db7d562f9767b8828beaab7cf75a996a7)
(b 103
(k 0x6b72aecb337c9f24c85a3e3dc7370aaa5d9e6cb0455aa0e2ba36a7)
(b 183
(k 0x26ca71ad0cbb0695d96a988f73bce34cd213ee864742c43d965b8aabdd056f955539b71f07d8e4ab3088fb2c9712e7baec7ba9cd232cdf3bd6a6b)
(b 93
(k 0xc2b30ab309b6328d65f8e43cdc65daaa9897e69384a7)
(k 0x3955538c55596539a4e104c5ee82a6d965996e11b2db7cd943c87bdd4eb51ce819ee2366b859f65d9c6798cb3e46937c91554a7196538cb29c6234ad63f4d)))))
(b 121
(k 0x1d4d29722c913bcb327cb70115c6973b8b65995252956539464f95e4d906cb2642c93209158c94a73484caac911ec9f1d4eedf0e53edee24a34c8473264712a5be2aae13e5c693)
(b 91
(b 122
(k 0xf34ac834dd0b495431dd0f11f71a86798ee3ee566f2c42c473908b17d9ce30838c7cb11dd31464f371bdca70a1bdcae47df639b6c07149b8e662b9e6809fae1)
(k 0x7292e1ee7771a563396eb12fcef1bd0724c1eee358a3e959c2df06f4697e70a9c286fb8c96e3dcfb21e81925485ee7c9ac242f746ac4953cdcabb))
(b 103
(k 0x41a64932bc2bdca499ec9f32c1c6bb2dd0665826c9771b2cdb24cb737cf6690b732df6b4a963584a498ca6f94e14f195a857b94df24dc61b6bb1ac930af589c2cb057addee65a9e428d)
(k 0xbb2dd0f32cab37ca73841d51665895bdd0b4dd0f46cef2ed26b5))))))
(b 95
(b 114
(b 146
(k 0xc2af0a195242becf7359e67a850df6a93d52b43cf94dcf330b942694a238b28e8d293)
(k 0x23f233bc42cd69186dc94a924dee83c84555b27aad47ca5a77a1e72a463f9267aa1a21698b6d0f435eec33cc12135a14a18d642aa4b32c5cafb))
(b 102
(b 118
(k 0x85c1d434350313ead9f24ce067aa5646d2b11d0d85b7c1678ccae0e81b9c338fe2c88a4e8b622f0d8590a1b70d48ce546656f7)
(b 111
(k 0xee751fdbe739067aa743863687a16819ea09f1b1bc7f09e95a37252163f965be85)
(k 0x41cb34ec6f4acf72fc3cabd1b0e19ea328fa1648a66869ea819ce0fe70afcb11bc7703a96c7f72abce77ba743786f059434ee2eb053e50ac96f962489ceab)))
(b 108
(b 142
(k 0x38d410773aa441de4a9d3d4a91e42c9f23c8e65853a598ce81952dd)
(k 0x1f6598465f6db5796af70773a88d0777a9ee7572b8d0715e5994b1ac5b14c53cee85c3d2b48cb325dee1ef1923e799f6dd1a52b494246dd7da0e8c92343dee7a9ddc69d))
(b 78
(k 0x4ccff0b07f79a5685a1ac3071bcd3a3f90b134f5275be7b926b52fc868d64ea56af3844c5ea779b695877b0de6839c2115233bd3ab3)
(b 96
(k 0x719150adf0ceaf444951bca927c4ae62729f2a7a1606549aa47f1361a7982ac8edf2a4af0ce778f693a1b0cbf)
(k 0x23b0cb309d6f92ae12bc2167f255be5f9ee439de1eed93855e4b9c66b1261cedb0697da4e56429e624649b0c61b7d6a4b8428cadf3dcf32d4fb5994a6497e83))))))
(b 110
(b 97
(k 0x11c953947796a799ad0d03fabc857b8af2d60e4f9e6e11bab110b42a566e9964f8fea710b1e5ca3596a309ee5384f9c5613cc09679a0a3af71fd017096277)
(b 103
(k 0x41b7c611e4af030b75f63295657a545d0379acdb859766ea560badf539c285)
(k 0xdf3ca2cf51fc870618595605d338ea7eb7d2332c22a82aa9654e7aa141d62e438fe3d93e3c85aa9a8316aa71ad25106538c26d9765942a94af25c95)))
(b 100
(b 111
(k 0x42c1cf530cef1c22a9ea13409b37914596e9d4a51fa933c83b8fc6f3bc7f24d3a5484da173106f859371f3f40ff0b82b850adf)
(k 0x71b244190b4d93a1bd4e3b9f671b0c10f70c1d1b48ca732d3a649522327da74e53d4df2a5c6b1))
(b 85
(b 160
(k 0x506866b43d865b9970b5540d6a92d5865f96ef31071f02ca4d4a06b43b95524b92abb)
(b 111
(k 0xb3aab236ca9c9ba4a0459ba6caf2954d3a8b21d6aa54843d1f719ee9b42e82cb19621ccb3bc0eecb17c8a752a47f4d94a23a613f50f0be379478dd054edf)
(k 0x29c38d7616555374bb26c7161a94bf2dc5d8aaa6c859ac654ac5924c555b26fa9cf36196ea9)))
(b 102
k0
(b 80
(k 0x37d86a5324b12dc32d6a619766e8ca5b9bea9152244375caa941d766592a4e8ee7994300bc7772a755ead976f74acdd41d62fb)
(k 0x294f31dcb520cbf1225aaec2bdca48857b953a6d9764394a3f92ab1))))))))),
(b 175
(b 111
(b 122
(b 97
(k 0x10f34aec08f34a667787a73374742c55b58c8f87986a1bcc48a669ca1e2c4bb22c831fdef1f23699838a6dee4ccc33d9264391ee1)
(k 0xea9b324932b499926075879867b2b4ef4d9167910f9b84dbddc25d96243c0eb0f4dbdce122c8741e3e850ea0af19505ee45a6e7496270a3a91))
(b 157
(k 0x1412ee4a9b4650f2c45da333724a86a869ba1ee110fb0976ab81feaf55474e12ae860b94d9fdef1f)
(b 167
(k 0xcf5559e66f309cbce67372c4e146d0715987aaa83c7d6110a5f9d24ca72648709ec994e43f98647afd3b43)
(b 172
(k 0x8fa1a8caaa3cccc77047a6e6e7088f555e67b91153561045a451eac8f333176f78fa0e89086aec8fad8aaa97291554dccd3558de60a7771773b977333bd5b58d079b8bb4cd0723e3e9d)
(k 0x2671f46c8f3ed371338f9f69c9e613979a868fccd4d2c4fb49dee9d)))))
(b 95
(b 114
(k 0xaf24c914dc7d9e69ba1e45c931ad333dcf306f92c3c06735d4e1e79cdd22e50b98ca22928abba50d8fbd445dca92a1a79a3e87892c351141e6e4bcf343c4ce1f3739d0d47cd29d)
(b 108
(k 0x47d374341232547e1e9b88fa5d3750c870f64b89bc3cee9135b950908cbdebe838adb74bca6e8c9dd1f41e1e9d)
(k 0x2349f0f58893a92a1279986728c248ab4a31ea798ee4e87f1dcad274c970912af0897993a0ff533cc9d50d1e49872a44c9274c33cc8956946bf09bba5366e92279847dd248a6c3fbcd7eb9)))
(b 91
(b 147
(b 158
(k 0x23e714d8eea1ae42e5e670ab479a629da1ea1aec8f91f56e1e8d996b1)
(k 0x3e48b4dd1f2acad15b1d05cd0c978f9769bafc8db84b10e18c834d4cb14649b3cce1ad8ad08f56963530adb0a72aecce6e11eb919e3f0f))
(b 122
(k 0x7110f3b9eebb30cab28cc908f0ee3e30a1ab18348b2b4c7cf97b89b8d25970a32ad11f4d9e69b962b9)
(k 0x136f73cc1ee9d5dc7d3723ce12c4569c28c91223c89798fe498bb58d0725c9f2acb19b87b926bb41c2ee6613f5b19d79586a64ba7e83a263f0f)))
(b 87
(k 0x384bf3cc8f0e23484ac29de21f8547892bb28c47d3a6e9e670ab4e903d4d826ccf1f4ddd27995a6eae4ab)
(k 0x5842c61a9ba526ea227083a90b0f395a6ad33c25d6256a6e61a863b83b9ba7b2147128cab025e3e69878e272ab51930da62c9769d3a4b9)))))
(b 157
(b 162
(b 105
(k 0x132c91029d1c48b24a88a3e7909366a6a13a694749f4c9b4b5224a312f19d3747c9d4d6a6113614d60e0d6af19c9315f1f56c8b7bc3c3484ec951d4ca328ba62c3)
(b 98
(k 0x5190234b04c3324d31e4cd21ea197658ac6146c123e298da51cc60e2ed8699)
(b 147
(k 0x3dcaf2fcc32ecb128c790abac4ee618f2699129d33455d623f94655982339725f8696197699)
(k 0x2745c83fc64a330d575a90660857c1cbb20ca31fcf70898ba32619763d824ad4af8e99d3212f8b9d4592253b31))))
(b 180
(b 105
(k 0x47c3cb5434cb3249f8ae6c8893368aabd0c0d2cd878649a48b45d0d4ca122c9129721e4c96a449265d996f70693a93a4096a6591307)
(b 147
(k 0x2bcb106988a1a21eb12acb9224cdb9a5c445722655e4e93f530cd88a3244d0c07f87a6d195899a5f91226556f7)
(k 0x58a648f23519224a29468312e7d9ee33aa628c972c4af274a2a6ebb32cab83cc41769920c894b90f28cafa983fac4bba1856d37589766093a9905b5da260e9f)))
(b 144
(k 0x56b94849467b986264b523e1aa1c6c729ee51ae6b1986b4a7f170b1ac52e339466098619aaf4f88ea5d195696b0f)
(b 171
(k 0x264675349f1fcef0875a9328392e5f9561dc8f5693f370132c1b961f5b4b94551d3b46dee4be0e4dcf73bd1b1fe86b104ca7ce53bccd55e2e8388f0994b93a5ad6e1ebb)
(k 0x16753d43264a1897a64cd8ba4e7bc443b9764f93647a9e11ead58c58a4a3392560d53478f6979bc3c45e968d85acc4ad46df69fa4e9b8224992d5775b304749325aac61f1942507)))))
(b 151
(b 162
(b 98
(k 0x7758a64cd1225f95e66a245724cc3089518e63682636158c1d2264a4e92a9ac1)
(k 0x224608932aca30ab1e90a5199cc341d6a4188510a6195e5da72672c45a95e929d46d4ccc4b929a679564c9720ee75535625d9461631741cc114d1928cab2266291))
(b 172
(k 0x44a1b5b4fd4d0c14f9224d96283cdc28caf4893e58b845594d56c8548a9664a0e122c155d253354d3253f1f)
(k 0x4344c4832c49b2e46d28e0e4949893e83c7e0a1698fa454b86b04ef1328f912939de177312c5f7190938ba4e4cd074fc0c94799d6b4d50c2ed129f2e63f09)))
(b 121
(b 162
(k 0x123434cc1dd1d4c99a94a82ad0f72ac9124c8f72a660475a533334f94627d251acf732c25292d4ca609da2c7525349569b9dd5b0f21e4885a59a9942414cee9d1e4b128c91132c14f99707)
(b 172
(b 108
(k 0xa3769dcef2b49f0f6609964f8ae83a6a9125ccd0f294a3a7b8473de6a029a449d53ca3a99dcad14f3dbdd6392a12e5)
(k 0x1dd6a669324f95d395454955a09155a5c9d28c9f54c992bcb58fa3c1dd327291e1dd6a5f91f23d3356982f315e08f9b93a45ccc47d26975694672982e1))
(k 0x10741c7cfb09fc1e3e82b04ef07ca4ab12b5f6e51339b847ab63e79c24e1)))
(b 97
(b 187
(b 87
(k 0x7fb957eaf384833bc1053e778fa1ce6f48aecab)
(k 0x92c3cd31fe87a6a91415071c41ff4f519764090a4796421e7726d5e2aa9ba4b0f4450758a0a7942430dfe5584de1e83a86779dd625f843dca41244e7107739fe0a67d87a7d7699))
(b 193
(b 111
(k 0x119415314451b424ff1e5070a1bee329b9fe83a12831177f9b2839da56d194961e73a4415b23aee3284a86ef)
(b 114
(k 0x14cef729a43893e42906739de43cef21d4527d1e891177fa226c9221339bb955b3bd4f4161e8c9ce99)
(k 0x5fb9489089878ee2250f375fe8c91e7793670abc43d11414d277a0e0ea92c3d113bd0541cf28ca1210f72a0e7725c47e0e72b7477c6532b1)))
(b 172
(k 0x23e69cfc812254d1123ba6e92a9e4d91e91173929e69ba3e6ea9e6097e44b94ef0d267912388ea779323b50748aec102995661aa0a52449a682834a24d3a68cb8884baec534dd1f23cb126e4aad)
(k 0x11d5d986ff47cb1304cb1258ea12e53650d414435ca9bbbc9b9ba659da1da914245dcdcab8fa0a0ee5d8a69f17e2657665903311114c97e82ab5ff07))))
(b 105
k0
(b 91
(b 193
(k 0x9ba327cb2ccf26517044ae5f6e50b14d5322e63e709daa2844c7ced505195a844aa6b92d4ef3dc72ac4c392c3ca19325f97655986588b92ecb1224b4a32b587931375612eccb3e60eff)
(k 0x8e982fb11d7c9db074449332c163b4b060e5798655972ff384b08b28fa32a78f22e52741d12ad84bb954f1614fbfd1f0b14b987194c861c9c385725da5cff2c64b0f))
(k 0x25c329b87b94832ac813e509164790894f93641a7e778fa5881061e7fabc8734c7d3e5ca99))))))))⟩,
⟨(b 85
(b 187
(b 119
(b 142
(k 0x4961efb0b1345f65952931ccf4f5337ec65090d395a126698e8794a9ea531301ecc6a3529a621f5b51ccd594b94cc8ba1e8cbed5eff)
(b 146
(k 0xe528c52505878fea19e68c866bccf14942e4faa194266c15961e30f72abcd5)
(b 132
(k 0xfd1057e889bc4a307b1dc8f4f9470569adc9b10f5095a7e946494d3254fd17e3d973217d85354a7997e569fa9be2c0e32b52ae4e726e0ac3)
(k 0x27af181abcafa1e5b9cea49469e95a99a0f1307dbc55e73bfcc73cd05))))
(b 131
(b 95
(k 0x29bed765997e639c6494bf4ccc7334e3415aa414b32fc828f681a0e71aec1ee1ec776abc1ab55495037d89b2ec0e5da50a4ad531e1e79a2e2bd8b3c4932cdfe71a0e1da879ec814e52538e0ac3)
(b 183
(k 0x1217fab4c745d1343c524ad2ece330e1ef12568799a2cc5550f72add2b31c61afccd50890c3cd537ccd2fc953455a71bec2496e509be5199a2c95a5791305)
(b 87
(k 0x13965aaa5692a226ff5f9a2599763ed0566abc568b23c505a6a723ed057699ab7)
(b 79
(k 0xa3059d3cc776a264d9aa95a7a29a5982a95552543eced36c75414e5578f1395393b50561844c77a799b553b5494f4d51ed850a4d369e9c9aa66cd56ea1)
(k 0x18e82bb481089bc4cd5095a354df0a18995a99adcb338e0a4a96545)))))
(b 123
(b 106
(b 167
(k 0x4c9667d51d651134871a9a9aa4cccc6ba867fa6292976fb1aa4a9724c9ae90b3c295762a9412243f87a9936e6b05)
(k 0x5561e7944d0341d05294465217da0a8920a449aa679c6638e28ccd42273376a7a9098e1ac7f7d831bfd9e21e829fc9b6a91943cf341dc699))
(k 0x1052428292e1d72b25e1244a9458b8ce741cf32fc212b341535355e61663ea6adb5f99eb7))
(b 147
(k 0x45c346aa8b9b67991236d4a71bec3464a9ac0c4a54a4d97271a4a789121f67899e791ece3224b957c3c0773acc64db0d4a58976253190c338de267c3d2107d5c98e469c63d97659bed5e99)
(b 155
(k 0x26a7138c473448f5cabc71838e4aaf2cc82a599e084a557e71b54aa1495355f13494fa3fc425aa82a32af2b4b321e8ca26b79aa840fee307d5f8411f572d53455e0d520abca1344ff6196699)
(k 0x1051051097e2fc7b27d8e3a8adc4c393ed474ccd737d9eaf2b4292cf4f5056f9494f5476a9c6c3079c15b6a39ae7d9aab7))))))
(b 131
(b 160
(b 183
(k 0x364df43ca19be7e99617e61355d77d3fc146616f8af40d0f3dd33575aa7fa8b550f75096e629c66cd04bb9130bb8791a8da16519a37716eeba3a2e1770f97a76554c5514a126682e5)
(b 199
(k 0xafa1b9419b5f57bfcb545d3d28c5b8a9b94ed504ff5794668c2cd9)
(k 0xf2d50af6aa82354df2dccdaa9b71307957a825f96e629b70b10b57a724a8af50ca128e9a15f0b344a39e899abd17064812cca30e4a11640ed89984453355e990b7508a9c4d173b55e979e6aae5)))
(b 120
(k 0x3966a92a94e7216879fe1559ac0c4d532668723491292a8a30c2cfd6a98a28e949fe76c2cf7555caaf)
(b 110
(k 0x21eff0db50c2c9910f7fd15411ff553f4bf594b5033547351bf25859fa5f9fe5accc15ee509b4ad42df85a265a97e839fb3d)
(k 0x10b4f4993954513972b15552fcb519a949ca62acaaaa261b7434a4e544e7a1ca6dc2c576065bbfd553f64aad))))
(b 147
(b 110
(k 0x216559ca8459514cd04920666528b266c941e6b78b8a6a955587a4a1e7732dcaf859b27921e929b275a8a890fa5699e6694b090fb3fd5e6c826d86c09346b18616849d699)
(k 0x28cb710b62a124a54742532a2abc24a995796e4094266a3418e99316164ce129b02649b63c24b1314f7234ff4a55e15f0f5b9b261cec187252c4b77d98eeb))
(b 123
(k 0xdf232879133b36c6dc1c3c93f5cd193fc8f3b5372c5be87a26b306f8feaf859f65ba767f9b616544a830b3fcdb59c948383cdae67d24c751c3558e9b41c79acd5e1654db1cfb085abe6667acdbf09)
(k 0x15ec71b217d6c984812dd417d98eeb0b328ceb1668141c9b5a98e28867d35393ad2507f579d615d85b7cdb534ff3cd673315e5b8d942cff4ad6624ad54acd975bed4309)))))
(b 147
(b 112
(k 0xa1077aa98a36ca352a76fb334954448d0ee7f9a2899e69e97e17f0b1dcf33ec53e16aa8ba79ca54266acc4b55ecf0d544d0b3351a0ef0b3cd6642dd6849fe2bca52fd3d2ce22ad)
(b 106
(b 125
(k 0x2844ac3c8d3dd1b3fd1744d0b334ad15d879ff2d)
(b 105
(k 0x2775d0ef275bc6d254cd24a3992eb309ec2ce694a1e79887b1d334b886ca64f11)
(b 95
(k 0x88c2c4f57e399a23bacc9717e5991a8588f554a11dccd1ada6fb22226a127fa16878451b42b3f92e19497358699950d4b41d4e4c2c7)
(k 0x2167d8f6a52849523c1a6a24fa52628971848922c9f2fd4ac73349492e308e60e66b25cf3344775299ab3))))
(b 118
(k 0x32984952fc217291dd666a91e63936a10535aeb34449b2865292893495f626d531ed29111459324db5c8790288bac9f63a94c5092b1c95529c65f886c953d4d84c936c73ccff2fe22ad)
(k 0x4a4b1314509665698ad91366c98a5284cb456669a8ccf))))
(b 131
(b 120
(k 0x10d30b54bf066c34ff7381da843361a9ca222173d5545564e73c3476992948913d85a273519daa7babcb3)
(k 0xaac4c2fe269596b0d14a5a9430b1465a8ed3fcd523d2d0d54cd5433532449973d578d53b4ff42d6efb25689a7a0cd9ea524cb7c7785857b6c992ddfeb3))
(b 123
(b 112
(k 0x23d2d10e1aa8723cfb468c6ad1fc3fd5eb308d7fb3d07)
(b 106
(k 0x1350e449114b32d4b92552551c8919c7b23ca34b4db0b35765a4a912fb085acdbe919aa969133d0d51fd8e7d9fe969ce6da0e991366584f6230d18daa879f67f9b61370b3fccb599ce83ab485a5acf)
(k 0xd50b328d369996adf41d0f1fc893fcdb3eccf)))
(b 119
(k 0xeb205092b475b72a0cf5290af63c34cf1f6a49e616efb2e4adaa95d41cf39e82b5aa9ed74b792857b1e1b2d)
(b 111
(k 0x284fafba6d945355ecf204ad1d630a221aaaf4a4b73ad5a84895a7adf3fd0932d670d)
(k 0x2ca691147b5046fbacbf41c1aabcacac75796e839d6222af56ccc4455e4b84c9ff652b52d3cd2b6196624d792b56e42db2fb0b36f9b2cf))))))),
(b 163
(b 142
(b 111
(k 0xa934a6cb70548c29b22ea67fa5617ca322cb7979bc671f22282fb9c1852640bfd3b102489be5e1e51aa71ce0c32b3647532d23978ae5b91a7aa2e11aa91bc811a44d274751514a5023a986a68f)
(b 90
(k 0x1362faa517484cd4341a46d5b8564d2b7309171a49b17d52d32944bdce2ba4a7f96e2a4e72dcd28ba44d9)
(k 0xcb061699522d2d31bd2b2c49f40cbccd1f23350739c97489ea44c842a5ba6593e66a4252c24658499366920cb729cff2c5a66ca2e9d)))
(b 158
(k 0x1554b94e699fe0af72cd4aa902a9495b721026cd249b4d960896d9ec9124c751e55e5d92e9d13a7089339ca71e49148cf520d965ba1e5dad4ab)
(b 162
(b 102
(k 0x23552af2fc1a49122481739595496a252ab4bcc2224811d5252d53ad3)
(b 166
(k 0x449bda6ab1ec8308b5aaecbf13a274b54497e46abc1129d2ada684a7ccd)
(k 0x8f43d1d3348b2ac9f08b5a9964f847d4c9f6999227e565f8485b6a949cb757ccc1ba8b34c961b93ebda2e3749f9599a09d54b6cb53352b5799323)))
(b 166
(k 0x5a94e6eaed6b43c973844e9ea539b646922af32c6582ad960d2cb4e96ad35393670976e7)
(k 0xa946c06d498aeaf8d8af15c8f19c9791e974ae6614a96a5c23d1d4bda7332bcb54ecbd9b657a3a64a7f2373a06cb)))))
(b 157
(b 147
(k 0x2be2e9ebdcd91b228a8124cf92a42059a479172564972df3cc25d1b9292686a226fa861172317cf737d435c891a86f93de2e43d1154d1b0792245ef7121889b2a2d0d5e2ae7bc750f37dfee3)
(b 123
(b 146
(k 0x4fc9f28aa993e673dd0713248d1e4a93e145918dcf749abc494af3a8da2690a7397249a5c1b6422128f27cb13fd925aa1adf)
(k 0x3a9b67b9feaf29c8f047c8572127090698ba3c4790249a7c7b64849a9c8f45c714fd6adf))
(b 111
(k 0x2d9bd02df32cff43cf73642469343c4928dc66c94e8389922c8d1e445ce7aa8b6816fc347b861224692bc851c40c33f3d91a38aa4817194f1d)
(k 0x64b7c1b63a3c902a28c25fb8c718e14b6127ea4a6c95e6481b592168827eb8e3a06d6f9eec91a4d903da755e7397249b8e1aa9))))
(b 181
(b 142
(b 91
(b 159
(k 0xf66f05cd4e36889ce8f32ca7119479ca4b99637cbc32cb737962ad9fe39d0f4794f41)
(k 0x5068a6940cff1642d92642a0f350ff87a1681c940b737d4e4a8b8b77f932e52d42826f868ae8191e8ba160dee745e0e092b251e5b2c5fecd))
(b 123
(k 0x2946926c23462478d237ad4e30aaa9c8f5a9c67927c26516348f2408f606922926ff2947b4251e0d2851e4338ca348f24d24d3ec9)
(b 131
(k 0x125224b516ea1a1681a0e249a51722c409965d64aa6a6a188b211a40a9ccb1bd6a854b43d8b2328da04d88a068f275321557fa7d2540cf74087bd04f95d44d0a74291e9d224d2c9)
(k 0x32442a121eee71a61a46ad4894b47f9965b90f3dcff10f4fa5e7ba0592e5))))
(b 166
(b 123
(k 0x328f2af3fcb704899254b4dcea725ce3)
(b 131
(k 0x55499053b9d17a297686a6a811652d0a7658894ea541cf2d53811512a7658da879ba102a7275ff75176869968da625b8ff36ccb4651742c29e365bab685d068a19653b9e5aa9)
(k 0x196f9037aa5970d3fcb74f4b529cdb)))
(b 158
(k 0x14165c350f3fcdb494b5085929c64b8929c6a92155e5399215eff36c9710d549127c8d224b2ce373b4c2a4493254317c895794ee5)
(k 0x12b0973cdcae358cbb3654342d034cc6696e5aaaa7ca9a48a5a73a6610b8343ca94a42da449d36d4eff))))
(b 187
(b 166
(k 0x19adf2746f94e97844b2c9f55a7a13e6d0e7539fe6f204751ac1bdc2af4eb4c2ed2253956f90af37dba709ff09)
(k 0xb640a9dfed348d17274f34350f36ce139503424d912292a068b9ba4299287a1a37487ace869ce95a829fa3cd97c86e992f945e12df))
(b 121
(b 142
(b 167
(k 0x19aff0839253566a929e9f286a9b6943c22e6611e45bfd9a6ea7a86a9b45)
(k 0xff4d4cd0359c6f76994556d53244b542c99a1e71b952f7fc953d41c5a932408f68193e47c3441cb597873c45c687ad201a5a74588ad2e711b88bfd0324a5ac3d1ef9))
(b 166
(k 0xd30ab7f8692a47b1bd454e8cb5a90266c7453c341feab69912f91c709)
(k 0x99a3688a8a929457cb2c047a9e23454cda624aaa99a5accc555c6919ba4099b4552cf98ebfc929e6849ee444fd48d092127ea5c2bd627fbddc67cc3cd9)))
(b 199
(b 97
(k 0xe35a86e4bbcc2c5a64b9765abdca70de8696e5392e72834a3c9f395fe8ba126eb7cd90455a834b8cb586a2e7fada9e90248865b74853fd1945ca723aaf205a707)
(b 166
(k 0x46ad429ccb5ac756d3e4cd13339d966f96f0d36c8e99a869bb09)
(k 0x17d967fa6e79b8cdd424f907bb8e1a23ccd12b4795e7193e45b4cf33e4dd7fb9c126b586a224a4b538dfe6ea162d4691ec86b8c9f4bdf22e4ff2d6128bb7cd9)))
(k 0x34e3aff1970d3ccdb3e434dfe7b899bfd735552349421b59659caf7719f30f3642370343e4a6c9ba8ba161a50386941374e3434d927d2f7cb7c0decb699fa7c8999a4e72dca7869be669b707)))))))⟩⟩,
⟨⟨(b 146
(b 103
(b 162
(k 0x2bc4ce3a8f24ccb2c68488f2ecb11bc938e9465743c54d9a8ba82918326ab2343d2158c23d93338e99c264f6475063e9562f946c3)
(b 114
(k 0x2464c9ec61594fd5046f474265634bd1e58a9e7ba5610f2b08d66a14af24299a1c645885e9192e7b8a19bccd2bc5c4b8d6123abc94f33da330f)
(b 108
(k 0xa7bdd0f23d1733435a2e57a5c504f72663234a2e265ba87)
(k 0xb91824c9ee238be3784cc252361cac2feaf669825c9965352557d6b54e1e0cb5ca1d0f19697486568f11943d8643d2e8ea2e65895224992668da321147b26646a19ad5e1bb0f464994752b32d1ef3))))
(b 108
(b 95
(k 0x8e9d4751910f3b8914ba8643cb4238ee92892d6d4f50cd6399ff212628ca428da3a274d91f4732bc878b9fef5)
(b 91
(k 0x11d3992e7b9734522ea3a829cbe44e4eea192e428737b90f25)
(k 0x1ee7325c6d10f3de4a854243d4698ba728487b9644295a691f68a96a742495a0494e9dc8592aea96b241a48f1b55a4091a90b343d5391f4cd8ba1225cad3dccd3fd4f15a4e9de1e79)))
(b 114
(k 0x8912d42a64692341a6721acff929f2a1a441a49142890a25eaad424494911a50f678e28495a479251c4ff2b45fa3c854481de128e923393d519272a1a1233d2f92c85329d)
(b 162
(k 0x182778e97284a4217e7742586a31ea08151c74cd2fd2943d926185fa3c9943c6732ccd90ab40ef1d40912489328781a53b1d61aac13abf99a2e4c894d4e1e91848a64ad3d4c90e29493a91a263aaf)
(b 156
(k 0x3bc24cb30cb913a649222151266932ab06b668fa7c88e84a864781ad9aa19c47b2b42730999a3d120c31de1e35ce51b45c8f50d32af)
(k 0x15ac92e4305925c90a4e85261290a3a7cb255a4ca3c24ac1519265f8cd244c9304bf27429b0949575649eaad26450d3348d9aa083269abf334b926487a473944abd1f1f))))))
(b 141
(b 162
(b 167
(k 0x8099ac920456aa479254852754d5742b49d5f99a428db2cc6f29d5345264404955fa564296629d0214e812cd526682a5765992c774bd3321)
(b 181
(b 95
(k 0x919775d1dc2beba3c97e4eaea48a9cae93ab3)
(k 0x1a54ead125453345904054ebf2055a6799266962792cc5f9925999aa693a67a2417d023d8de5d91a067a6b6d2b11595205661ac6723cad18c6f24c6904296753118be4689612c5f56a054ea9))
(k 0x22f7133d4e5fcb52b48d4151430e5e949320c340aa4998da3f392b2c6aa2b299e8fa9a9188daa50f226622a6a922f6533e7301)))
(b 118
(b 186
(k 0x556027933c1a6aa47a8a96aca2ca74712e429d9ea18d2988f22c9f29108348c8f308fa07ba1a5a6187848c7641a3c7b42d2623d4317c6328d4ea9)
(k 0xa943c57aec8323c1e4a9a1a9cdb056a054e3e906479e66da7221ea09acbb025d0d0a49a9c8f3cd531b))
(b 114
(b 182
(k 0x14e9d334928a653a7266a450915e4e821eba854e642a88c2990a63d92e4193a3582ba567b668429ad314ac835381ee4b393e50954532a9)
(k 0x43d394ec94cd51424aa73490e588b229df29124a90aba84a5ea0a642b91a4288523483538e20b8cc54e85438428e4812356614192ce45063297c8532a9))
(k 0x66a149d08d28d924e8429bca31fc8f53a247593a992a624353505393f61636de610adb1f499275625c5433cd1e20ceb1f4992748d9583e91e438e43f4de2fa15090ad6ca049925242a354ea9))))
(b 136
(b 154
(k 0x24caf035aa632928fa8ba9e4c8a09ae16b312f85a76a99738ba32a1a46b12fc1cc614e90a54854a172148d174b532bb)
(b 118
(b 186
(k 0x53a3c5f90a8eaca848f69d4e4c124cb9097a15099092285a3a96a6425d723790a57869478831bc815381ee328342d26a9)
(k 0xf335abc5395ea18ef0b20c2461e4e94e424f548532bb04caee7253a023c82653b214288ec2c43aed4343c1a4d68f24c2068647a9d531b))
(b 114
(b 182
(k 0x8914c9113a56aaa849840d68540a9c21de630a1e4ba565983f481429ac8353aa4273033d64a84a5a8b8b39ad312c64299)
(k 0x29c18532388e69d2e4b32e29091221d3248a150111743a860d69943d6695821caf4345ca1a9e2dacc834b54ea9))
(k 0x1e54e85040c868a84aba23a2da9e4a9d0a71e50ac9404b90c5abcd6b9853cd68558a8695857ddc5b47d1e21c8f10b53cd6379460fd4f1145b2f94f505314ad4325a154ea9))))
(b 156
(k 0x1458ea1ea926479059c6c91abd3b16d523b97296b2c8ca8a968ad28299426422168491e852e442672a0aca94a5aaf54bbc4251d4e8599f5091a491575522464cabc8e95a4793a46932b32fe42ff)
(b 116
(k 0x2bcb320d1f42ca7272217294252f47d3380a3a0ada2a74692349133642ff)
(b 106
(b 181
(k 0xffa9a74cd1a4911015699a892c484a82baaa646a6421e8f95a3ea7891c64f758a3a2cc8f19c8e88a33a146923499112499324891b3485746ab5fea9)
(k 0x202ff4252d29c991518ea02849328f80d2a956b2c9953844923014b4995048d4748ca3a3ea02488a8c8cd246aa51f2b))
(k 0x14eff21c972652d474f9))))))),
(b 106
(b 116
(k 0xd30d3899123b9f23f93b0f1af0912e2454b4ee264eb943e626f511f728da4e9ea6b90a809d2394f9488e947d42a7)
(b 108
(k 0x48b943dd224c9ca2849921dbe0b691284fe1f30f3dd3b26526c529c9d01324996ce34f6fa467ba76538fe428ce0eaa724d093d4d13791d48c91a74a9464f589ad4405f254a322a53a849eacf)
(b 92
(b 72
(k 0x2c2a1a26a9042b9471548ea48b0c44df269932549d2829eec535c37cb63aa762fa46a189dbd48e8eab5a870f415238987ca4521405aeb5)
(k 0x1be7d1be898de7687a33a462d842cc4ed484a96bad447152619324883e626ed4447d0f4a95aa9cd3))
(b 68
(k 0x37d133444ec2a6df50a870f414f73d4d647da2c51dc43e262266b9ad3a6890f17c6b35d4308ed6daf1f345beb5)
(b 60
(b 180
(k 0x749a2a748cc503fad4e321cc5a7b7c1be91425232a42160248952a75ab5cf5)
(b 172
(k 0x2a676b94147533c48a2223af20de4917d523b9f48d2128e9d2628aec551d4243f913019dcc4d31ca8a9f25c94f4ec9d15d8ea2b135abb45498680a2a6293930c772d5a60fea730c3daa453c5676a1)
(k 0x16a7f2a49d3d4425527c9325098adf34d3b)))
(k 0x7703d3b1bd1f14f8f9a67c9866b835d124292e509534d18695226f99d9ac47))))))
(b 102
(b 103
(b 108
(k 0xcf4755d244f94545d404c126509394c9)
(b 92
(k 0x38cad0be5699e378f619e8350ad4e503dd0cf248a0298a3a84942c308e9ca7b71a3680922c1)
(b 84
(k 0x866f204285c67b2b4c92cea7a76a18cf50b0c5c636839c6958e3424e540646b90cf8e94240850b8cf6c1)
(k 0x1ee719ac284de6b9c67b060b8cb637a76989426fa126bcbc2d8b96ba0e999931f06f8d85aa8676a5a561ed8264860cad4b53d074ec9db5e5e1bcd746cc148cc941e3e53))))
(b 111
(b 82
(k 0x20cbf0f116d222fd1d4ea644e9ed01284b112f2d8509bca63a8d240a0204e37a353b5897e4ed1f56d2f15b80a2a53202bf6b90948d1f53cd74053b3d50685)
(b 85
(k 0xd7a6b8d1b4253348d2b4ec48e3b0744c474d7505be9da127abe46b81e4550148d1d3c4a5a766bd05193d4be8d8ce4190137cf93d4f14642861e26c74de8d)
(k 0x55235073d43050646860a4c8d3c4cec91256091a78a0e9d1016ba0e2826ba64bf7c813dae2da648119d820ea5320c7719c4059e6f0ee589266b97d1a91)))
(b 117
(k 0xe33a491122848f23f9d2a1069729229c88eb8d09649ea4e86193b3d285d299)
(b 116
(k 0x1c644b94853a41fde27ca129941d0111a718aa838de3fa4474a3e84a0ea1)
(k 0x264394892c5f24cb24a11fc748205d272a14fe82a2250ae5070f14ed3248942149509d2489fcf9298396767f5bc50686f944507418395c743234a144526c3)))))
(b 108
(b 142
(k 0x4bb1469bdcdb0d31f9a24b98a809522f8af2b0c95090a53c91264853b9722847d264b94bb8c6713a6098a22a535c92e1495063a829eeb53e4e52a50a7f)
(k 0x10f9dbc4c10f746d224b8de95a124eb45071264890a6483069e9114b38a74853ba0e1e29d1c491314a10c98fa2a7c98254b952e3a4b53c4bf314a12e44b9269193a72a14fee3))
(b 94
(b 116
(k 0x394749dc47404c52741b73b2f982a1)
(b 113
(k 0xc6d11ac9320d3b0c67494a3b8e65490a256c321506499fc54a122a5ca239e2e3)
(b 105
(k 0x2fcec152e587a0a7bb24cf0f72f8d61e31f87a0a49b14d1)
(k 0x931dd2b344498499c4d73f849532e93e4e535dc668b040a13db8cf73592637cf7419321ec932469d8fe8317d86126e30994987e678e250a0d82a9))))
(b 126
k0
(b 118
(b 84
(b 103
(k 0xf748c6f29e609ca34e468e9ae84b8d31109a78de8a9ea72a473b4cc72a1260ae61bce936c9917ebe91c6c4258298b1621381918de9fa76b9aff2b)
(k 0x1b6a0a46848a0a44c948d827a824e766f042cee72839fd3ab50912f9ca6f88ead05fb96766088aae4853fa0ea1))
(k 0x1bea9ad94a4e9323b95b2f2fc2eea98d9eea1a465289e047699c49d2844beb684a36a1a46a9718e32d413d8237aa4672e443ccf37a85439d891b5c6f13a529d28a942e344cee93))
(k 0x7f8c9ca50a0c4e85a93c7717d1b49845582b5294fed7)))))))⟩,
⟨(b 98
(b 166
(b 87
(b 189
(k 0x26e9d88d152f49c9ac3c91a4e87a8d2122287ac2aaade73a4f330ce459453b5534e56b1168794648d84a61d2914e45ce5e94aa745484bf1f)
(k 0x267091222e71d3a5099994670c8d0f4858509c8565719ca3334be19ca33b88fce4949e26165a7c9351148443d21244ce9ab34a75b))
(b 97
(k 0x6f2ec1771d348b0c766ac2a5a8691f8494ce121e82899c150f9a95b4cc7b4850f28d3270a1277)
(b 117
(k 0xb31db09328494c348e640a1e4a8f64caecadbe4414d28790d1cca34c9c214648cc533255d27ca1277)
(k 0xa6f142471254a2a12bb1454e63ef92667492291a227ca1296b341d35b4c61e10f7894c7b1b68a8489ac3d2926555426667c9293c5093e54677))))
(b 172
(b 190
(k 0x26b273a53925a4152d474f13969a4ea5e9ca1555082a3c8e45a5aa90932a4e53a51e9a83a91253194cd2b48e25361475394d52f444eec9)
(k 0x25a29653948f6ad89c99f5b54417d127a8fea5c7c3350a748fe549832933d4c204ad2f8f64a8675d87a8c4851a4a6c3))
(b 151
(b 190
(k 0x39c25f9744c74755550548d2149d091455d982298fe3a91218f8ed0d051d4ef371122397632509aa99b1f)
(k 0xef2f54c56e869798695a4f1d41415bb1aae67a189561c5d09122ad8aace652978a330c671fe0a73c8c4488ece444d5cb139e4690a4e3fa971f))
(b 167
k0
(b 148
(k 0x44c8d1151477414c34342755509d34926a0aaaa6c14bf22e1a02de6d3277254712b493514a91712982995555a29229782adc469244298b6c93ba263b33)
(k 0x43424289299331d2fc50e3a61a22187438bbc4098d5d233394e3b1f))))))
(b 90
(b 182
(k 0x23f1d14150e2ea7a5e828bd8cf398f854d3666e94b464d7b2763a6782256a56c75113a666ada52e70e982a126993212bbbc24e934895c24e93946e48882a4c9d2aaad28c894b4c909d1ba463afb)
(b 190
(k 0xce34aad5528d0f2744e94655a44a9073aa61a8ea121d5612a4e74bdd2fd272549927db9427612192898e9ca16a852a55509a91c89b0b261e86869274d3047448ce94c75cead)
(k 0x2c62efb117475f69ca42193293ed2d6bd7756e1e939dce71273d6868fa420f52a4be3496a9c92353879ce67)))
(b 78
(b 100
(b 166
(k 0x474b09f68b88997a4f313b493bf4adace246c323)
(k 0x2667e8ea4e4c949e46e9394911338ea123aa4e728b5326468bbec52dca93a72568ea7a9fa0899cb94fd3d55ba99921850d4d4e94b5390adc777ea9b26670f))
(b 104
(b 160
(k 0xa0a24ea3f894852748d14b44a1e3990a46ab4274d287b9493)
(k 0x12e530f414fd48c8387bc5ce94a5074142d6530fc199c5160e9ca5a73a4e9083aca4e53f61f5b26ea79413aaa64488eb9d379193a13b0f2246722c735685ac3d1d42481215fb33))
(b 108
(k 0x1b4e52b50f0ea3d9ea0d2ad3950f7da7456d53878ada6e9194e0e908839d51d48df672a447f)
(k 0x2fc9321e459766756c3a65273c8cf5039e673148d261228b48d0712d769d2e495097c1c8949d2139cf5459224e85563a939fa98a464493a88ccd293e416a8b999930f425210430de86fb3d526ad))))
(b 114
(b 92
(k 0x7a96430e1e7ba3e91a129d3f44cdee878ae7aa46ad)
(k 0x40a7495264911ac7a848e0e7a9d55a3492a549fa489ca0699bcc52f3d4e743ce54ea2c20e753d4912c5324a90f224fd54834c3c913dd053d55a7b))
(k 0x9d21e239f635a8699aac9514cbf266298ae2fa8c0e52463f0f7b9467dac42acfe1d4653942f94cf9518d628c16af14ce1e8b484e73ec7356926c3))))),
⟨(b 151
(b 185
(b 103
(k 0x11b41cacbb22410e71959764f8b51c50216b4d2048f24d125515b90a5e8510e9790228c935a9865d)
(k 0x1137524c8f204408c250a76599a64cd75212c290a2f4b4042d50e5993a8b95e69a432705256321a69a659897d24b380a328512f5193a5d9125096b07))
(b 181
(k 0x75c0c24cbaa934cb32bd2f2fc2bd0a598b3939232ccaf23cb1548eefb)
(b 177
(k 0xbab050f4fd2c3f9672721297ccc21d625195e2c4b32bec210943d84af23cb10aea0d868154bed07)
(k 0x93ad54b45d0729697c052308993a6a54ad21e26d45e6291a66095b0d532f4cd0142cbf52d07a4c250f))))
(b 131
(b 191
(b 90
(k 0x97c0427d2f73c45054851748ca9)
(b 111
(k 0x87926f14848339c274832fe0e7a926545cf1108da395a4e9cea9)
(k 0x99a7d124c95a9090673a96599941ae0e5d92624cbf4fa1e7390e4c95290967131324f9065992641552488e2c310b4195a202f151d129d)))
(b 199
(k 0x429528382255e4fbb54d2d4a987ca443dda56a9a54aaa1530f2b5f7211534861e9da4698ac29993e2ce9f48d297397627cbb2a4af4cc2a4b64ed865f11)
(k 0x29ab544d55020f854fad56d4093a44aaab0ca416d97c4549094bb61689d95854489d486aa485292428339d5301)))
(b 111
(b 155
(k 0x4c5195257545c5753598a9294a12bac9c9abd489a1e09f206175194a1307)
(b 185
k0
(b 157
k0
(k 0x73c6411ae78ca2289a5e93c1425f0739e0b515a52111754a4e1672745c41a5ea4a2ea925f072c68a25e99aa5074464208151e574d41d213b49aa5683a4256c44416228ca922ea6690a0658aa6bb09))))
(b 116
(b 167
(k 0x9aabb1149d2108993aba42acc284a329a664f90707)
(k 0x94d95452a2a28a4d965289aaa8b894926a5d955590c0483a52a2a0a80a32f1048c44eb47a0e59839e228da0f014e827dce9393b0117cb10b19390ab31168f8984ae028f10120e0e75a22ad61a4335))
(b 106
(b 191
(k 0x10744ce7444b123ca92ef0959cf51113291e84829d1d52668c1aa65303d90c27c1aa7474ce0e58cbd21)
(k 0x246a94edf693c844c62695a2e479f6f14651112b73883c465e89a6693883ca4a92c64301093548fb45e9259828e8a99cbe0e58899aa4b341e4309))
(k 0x2762301575214d50914942521809e2859da73a8c9a99a729e2014d12f14ce5e9f20c9d03cb0d2f5149d80902669da4ca8e0e91)))))),
(b 151
(b 142
(b 113
(k 0x20ee104c9cccb52c6f2acd6958a6204995892a2048525489102971fca32fc2c8f)
(b 85
(k 0x11940d0745c23e0683c7c33612e102c6b67f27c4729d2b17d4a1de6b2c49f20d320eaa32646b3bccd2ac16e562f8dea5a9d6b0b)
(k 0xa09f5324ac2d013341028323d4a5392a4c8812948f15ccd484ef2d4fd4ac9b171d6102838f4711854a106a523d6a64881a7d0738532dd)))
(b 144
(k 0x7e8970814292e57a947729cc985b2c9947cf345c809d63090a35a5a8c9727aa4653851baca75a98707)
(k 0x5cc2cef404d301d72577a570b399864fa129905a9d679aec294ae6191a7e8894f95f0b918234fe2154e4b95e52a330b36ceb7b84cc24eb77b650710332d025aa3280a3e8b8133439893eeb8396edd)))
(b 163
(k 0x29db24e97e79374b91f4c9090b853a6497289052b7c795c992469bacd10b919d66e857c1d3342c9d4dd2b424dd45dc27788f3f428dc247984a7275beb5)
(b 157
(b 113
(k 0x1c3213e4df394d906b839d6819fa85996162a32b48f6fa36b5)
(b 106
(k 0x13a79a1aa1b651f1113360e859cae146c8f)
(k 0x132f769c2d030f342da68e92170a4f071ca10e4ec2da68ea068484861656a056a7ea14132df6c99a42dde84a36759ee5f9c214ba090a56a7e919de7ea3adf3dd6b25)))
(b 121
(b 142
(k 0x95bbc409a644a3a86a124c885a7ce123d9a3f56b173e4335078f9ca7e866cd499474b53acfd85824b34892d4612661214e99495f2850a7849f2569cadd)
(k 0x1f2eb0f94250ae5141919c26696a19b1d7584cb36125796e7cc1ccb085a04cd485caef))
(b 97
(b 131
(k 0x24aa2c2d2147d114b4e1434ed3cc495454854185a1aef23e588ee95a32869da359e60fa9f6e95e2431707dae9123ca8224a7d332bdc307)
(k 0x3bd39384df3752509942d213adb28b9be57539264df376067ba12e5))
(b 85
(k 0x41dbb0934ce53e4204df5a892968f22880d6f32c4ad85b65ca40c13ea76f9fa7696e6597e6d9df0b38414e81255bf0769811e57819eedf04cd049f2251f4acb16fc1ce53cd9b21)
(k 0xd93ac839f292a1a69b7cef32cb7029c774cc2db2e5)))))))⟩⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker1 : ((((ClosedState 279 (0x20400310080000000000000000000000000000, 0x40000000000000000000000000000400439ca000000000000000000000000000000000) ∧
ClosedState 279 (0x20000310080000000000000000000000000000, 0x4000000000000000000000000000000046dca000000000000000000000000000000000)) ∧
(ClosedState 279 (0x424000300080000000000000000000000000000, 0x4000000000000000000000000000000042dee010000000000000000000000000000000) ∧
ClosedState 279 (0x420020300080000000000000000000000000000, 0x40000000000000000000000000000410429ca010000000000000000000000000000000))) ∧
((ClosedState 279 (0x10020000310000000000000000000000000000000, 0x400000000000000000000000008000084a9ca800080000000000000000000000000000) ∧
ClosedState 279 (0x820000310000000000000000000000000000000, 0x40000000000000000000000000000000469ca000080000000000000000000000000000)) ∧
(ClosedState 279 (0x80420000300000000000000000000000000000000, 0x40000000000000000000000000000000c29ca012080082080000000000000000000000) ∧
ClosedState 279 (0x420400300080000000000000000000000000000, 0x40000000000000000000000000002000429ea010000000000000000000000000000000)))) ∧
(((ClosedState 279 (0x20000310000200000000000000000000000000, 0x40000000000000000000000010802108429ca020084000000000000000000000000000) ∧
ClosedState 279 (0x80000020000310000080000000000000000000000000, 0x40000000000000000000000000000008429ca800088000000000000000000000000000)) ∧
(ClosedState 279 (0x20000310000000000000000000000000000000, 0x40000000000000000000000000802108429ca020084200000000000000000000000000) ∧
ClosedState 279 (0x1020014300000000000000000000000000000000, 0x40000000000000000000000000000004429ca010044000000000000000000000000000))) ∧
((ClosedState 279 (0x2420000300000000000000000000000000000000, 0x40000000000000000000000000000800c29ca012080082080000000000000000000000) ∧
ClosedState 279 (0x420000300000080000000000000000000000000, 0x40000000000000000000004200802100429ca010080000000000000000000000000000)) ∧
(ClosedState 279 (0x820010300040000000000000000000000000000, 0x40000000000000000000000000000114429ca010080000000000000000000000000000) ∧
ClosedState 279 (0x21400310080000000000000000000000000000, 0x40000000000000000000000000000400429ca000000000000000000000000000000000))))) :=
⟨⟨⟨⟨(b 168
(b 78
(b 190
(b 98
(k 0x164ed4342d637b65dabda6b0f0ed8aa1a84a6adb0c984a2e9a9754f5a6809827ec145ae4e4a893d9d21325152c839a964d3247f8684c91465564cf4fc229cd82e9)
(b 154
(k 0x8aa34932746f264cf4bc87087a58cf21e2aa30697b96ab7)
(k 0x296a3264ab274690e616b3f0972b55a5e7e98651812c1e19dac0e76b07bf4274d9fcb708ae3e2e67a8e469fa4285bbdd2b3f4e9132519fa5ba1e966f)))
(b 210
(b 197
(b 98
(k 0x5160f050598ab6c41c9aaea6a908d2439366490743e1a39a644365e9190267a3a87a42e9)
(k 0x22adb47522b128c588b13b4be242b13b4d924d0d043d9e0e9ca8d0f1fcac26c4b2c4ce03ca651812d572b16251b654716255932731f9fc6c9a6749464d874a2ab12ddee22b6126d472dd0eef))
(k 0x2c9fcef27c6b09f879ee6dbb421dde3491a679fa36c9914d3ea3a474f0ed95851c551d26db21da7f415fa1224cac4a32add2b9))
(b 200
(k 0x1cc20f1548682244ed8b9fa7492e1daa3041ca69128c87a0ac4bf4b50d231460b1748fc915749b5c8615ed4b8b8a5c75213b43e47e90c1e832b1a6569265a9324388745cb551843a8d36ef)
(b 100
(k 0x25e8baf70753c7f12f45e2aef0914c9b66996a8687697d0d5463b4b097ae62a7ea4637b15545398b85ae53074e43e53922c16832b)
(k 0x86a0f173bc121cfa1f414fa6f6b3dc4753e17dee9cd2c50556919fa588a61f8244a6b11bd172ad3926696435235052753d0736c506870f52ca0a0e24341a5a1e534fe0d2b)))))
(b 113
(b 96
(k 0x11576a3635a3e8750d5b25c7312ba99dead91f3bd5b46c6b439265f0ab54922399de768c25187694c1251230c7e566f12150c994c682769478ea3e9595b05c7799cd22574756d33415fa7f)
(k 0xb343a366f2ac4a9567f074a5461438fe6c8e6468b321cd95495a48874a55465f1d2358ce5982052ee93f4b346c8d28cbe778ab364731a425d22329465591ae9424feb1))
(b 92
(b 66
(k 0x9f84ab67699ea392b5a8fc136cd3a50f33d174f90e7b96a6709b4f90e7b874d2d1b4ac2a4deb5a0874d0c978bc7c4384ad5a7121c7f5a93ea3)
(b 96
(k 0x33d1d5b46c0ed223388e7f2568fa8e23ad6778ce6f084bb42e1d27305e861be3e15ab622e171831cc431a8468cd0d2347d5b3389e9f)
(k 0x7ea90435493a339bcc325c0dd9269ab66c87e9f2b6619de141c1a8f1b364de2792e339ac7f)))
(b 176
(b 66
(k 0xa925c8d89a9b09e96d2ab30de9592e8da965990e44a8c50e0a8fa964a93166a1a1125912aa0c7dd29f)
(b 96
(k 0xa38d851a3e8123656a19bc7781861b333051f2a4de769864b89e339a485053179124289c9d38b47c3a68286a3a66d0c9a9f)
(k 0x21c34952599466f13c970c35184d598d28fcac1a4de4ca86283154260a1359a8691f05c2f434c109a2dd0dd29f)))
(b 85
(b 190
(k 0x10f1b56c671ccc3364ef099598a19bc993353e83105348667e9de19d0910d19224e956d3e9b)
(b 197
(b 96
(k 0x77a1c4f47c9719c14d0225822aacce7f2b621a86328be0ba229326710290c7c9a9f)
(b 108
(k 0x244b31cc2d4d68719c25d025a91a598ea3997cef040ba56e3a9fa6ca1e0e6e93249a4ea7c334d22c9222fa567e818d02873644f9cc5f235d2052198be3aa456a7f)
(k 0x39acc9706996496349fa9f244438de619564b8096871ceb67e9a6b3244d93f887779ac08a74a55662dc4d324fd3b53e4896a5f)))
(b 66
(k 0x122812d50eb11cc8330c235de9b1bcad044bb535ad91a8ca5e9f)
(k 0x2472758cef52c6f46c1fcd64f8b14389f47d36a3dcc08cde4d9de5891f2c45b0ec831bd3f430ed4f8264feb326cab35890a7c06ce64d87e5a9fd635b))))
(k 0x8eb754a1c7f1028284d305d27ea7c9d19c77a5661881064fe398b7cac4750d15184ef4e405e364eaa4de1da671bc531fcc11091a982732a53e9b))))))
(b 180
(b 90
(b 176
(k 0x12344419b3376ac271874ccd2151515a1a47094e443523a196e989ca88a2b034ac718e34cdd295a128e8a1cfe8a317612cf2b58e2b0508d8a8cd11b2b3952f4fe1b01)
(b 148
(b 163
(k 0xe90b591a5e69dec5f26c6d9a67496a9fd6c2d6472b)
(k 0x264929f08156c99b48c28ca2a9796a09966c8d111d4ad455474ae8a141475030d4ad22f94cced08da1d5b86a8e6489b2d5d295856c546d0c122469a2ad20da530dc5b1ee669f1d5c705))
(b 190
(k 0x8a992e34ad1b4bd2321a8aa6a64a56192428a64da7260a7c7515264ab43259a30a229c90b2313e56a571571c1426d53010b50dd9a5ec530bd0e5693d2b4856c8ad2a44f91a854d97303)
(b 113
(k 0x296e943d3f4ac51a120699199e0a48b8d01)
(b 197
(k 0x9b4545b4247f484f524464aa63a5214d82ba7c536cc0c22ab53a60a15ba1ad5f30f2b691a5622af94acad43c669364555a51c15c693)
(k 0x7693ea6a4648c3ce94e52f46cf513e91a5621291d0d1b43c48e5aa2a369cc15c693))))))
(b 96
(b 98
(b 148
(k 0x414ed404814f50d3d4f923a1350721b5b46e0a7a922e3)
(k 0x10938ca9087a04232649a1d281244692b8fe2130f3d4eda79154250f3b666850c9848be1d30906da2ab7052350f719ea80a4c20612449822130549a02212c94e50141d153b49b17))
(b 146
(k 0x37a8d3148ce52b4811ec7f2442671543a2e85046ab49137a4c28a694555a4b90ee7262489f23e5ca56843c847f11ae91c53546c3dcde918a8514d31548cad39612b9)
(b 74
(k 0x24276a568d12b568cea1a0e729a4910260f69d1b55a488ce9308daa53ae715a848ce4899e72884c5d2133c76a4656b9)
(k 0x2e42e4e745d0e1ca879595a4f0b941d0e22ab9214938b9157397c24487264815a850e2b214252b395727f))))
(b 108
(k 0x1225f2d50f4ac41d3e2f9f295e8c87a06849f25a96c234fe15b82b8cd94fd3c244fe0812b922071227f2645b53dc6b9)
(k 0x8746c255664b9464997d330e783a2e439469582bab4cf27526599bc275074048733cf941409b0d40a0ae93b5ce6c88ec1d0142450d3b0505b7a90ecd20a2d2a2d0d574ce1291a6283a02e98ba7c7f))))
(b 108
(b 113
(b 165
(k 0x1a5364cb6422b374ae828da5ae311e4c91ae90792162a84a56748d2fd)
(k 0x849eefd38c3f5f274a7e728ed6c9c70f25671c1c244fe8d9f24c91e719ca95cf41fb4f879ca9ea8615b90bdc99425078c823e876b38df22327f41cef4b50936e5715))
(b 85
(b 204
(k 0x11511b4ae2a7f19ce33acef11577c2446a567e9d67191e4f8f7425de74c1412d1a4c95620a534f9660452db649b1024f9c6533f85526c8d27ce33a4911a51f0f)
(k 0x7cc0c879de8dc14ed3950710f7ca068388f364c92d4e341e0a72d0c8d9fa72a0676871c3c9c953154752d82d6c3f63284896c24e9264f92a60b2b))
(b 172
(k 0x4149f23ce34dcef41c455b2a3af677a0f4311e94cac2d61a969329c8e3115394662b5b)
(k 0xbfa573710593a5686bdd2f4244db2e242a5c35154e4e5adc0c20b6151e6e81a9693a7e51a5e769ee51d2f13e5707))))
(b 186
(b 90
(b 176
(b 161
(k 0x153054a5656053d5443047582c54e54b50112986a3a9eaa296a0224e8a144932550d8a9526f2ce82ad684a7a80a5ee921a20b455463694ad697a7a303194f551456c22d5da61)
(k 0x3b4d216a8d46ccd1a4992a61a87ac2ef4e5114bce911a2a7294f48acbe1a9199f01475190694351198a4659c2a6d2cf3b49d4462a80a3b05))
(b 148
(k 0xacc54b514530c351d4051112215b1b2a5fa24e2a80be48aa3a4cd0d474f97e94d3f4ad75c14ed)
(b 172
(k 0x16a3ba72b5952ae99305454690e382a2a91ad61de37d756b4d838e5a91c15294569e930fd7499e2f2fd1a4e98a9cab922a394c92d296c55fa8088a952fd2b61333)
(b 152
(k 0xb5364872a469445014341fb05549324e9f248cea02f89e1baa60b714f52341884a0ab54346948d5a932442a60ab9)
(b 154
(k 0x54b370d4541be0b47445012cd5313d48d19849d296a42889da809775045a90e4d9d24c8de9386cfc14d99a6a91c560a80a5290a32a09295061b37021cef1584a032f)
(k 0x7cbf50d424152fd9b884d3d455067e5197305))))))
(b 96
(b 153
(k 0x5655d1c4562e3fade20f3f43cef184f6b924ce7043bbcee29896418e62d4fd3bcfe3d83f62e878a6b52e445d26559731539cdf330b94b8ee40a0e778f6a3)
(b 171
(k 0x7630c873bc309526f34ccca31ec2aef78b8f68785651a2280a0e7705606e3dcccde39986438fe278be9306f298ad30c7721e664980de4d7bcf4f6e7)
(b 117
(k 0x115134034c556b33829ca7714c7b266378f6e7)
(k 0x13f51e2af743d0142487bbc2e4f606f7bcccef5bd4782a0f4345c4cdd283a128a85cbdd0943dca2b4792a4b5274891ce429727b07f998a63d8e736c9d50509239a60b31))))
(k 0x10d25d26298dea92b40e77bb0d524b9ec5488bad49d379da1bd863fccc979de84a0a9981f9dc3087e984ee8722a6f2a4978b9d6a307f4287e2692e549dab3)))
(b 96
(b 198
(b 165
(b 98
(b 85
(k 0xd4ed56c43c8a7699c134ce2f8692b9128f2647b)
(k 0x73455390798a8e62b860a34a98b912691fd0707699d1a1924d368ca2a8ae3889910cf23f9dc03584aa48d878548f24499c1b512288d23ca3e2e93))
(b 154
(k 0xf70353c9faee931d2b906d3d97221e932155341)
(b 105
(k 0x99a2a61b8c9991a6f0931ee1e8b826c351a5c88dc34e349d1748cd28f)
(k 0xb5ccc831bce323c8784d5574133c7b3f93b37952042aacb98adac1b8ae98c5c8bc8d1e22eb5022a362e83c557756d4d48dc667))))
(b 171
(k 0x115adc0d0f14f77a3693a4c4f91e7aa1e8dc5c1324891a671edc62451e8db9c4f8ad56c34aea9e99a6da129f81926739c614198a2ae37b9da4fd0377a3733)
(k 0xb54ec6f46ce93d439e7707425174cc84a0e87a069f11590bbc06f71bdd0f8a93e27d070999bd3e67a7eaea8f1720e1277bb4264b924c57338de3d85cc0c0e98a99c8a48a7f0f47823e830f40d3ef9)))
(b 90
(b 176
(k 0x1dafd202879fa4cb943a6662676138d4158e2a9aa0291c14919ce769c677887a0a7393ea9136370d)
(b 148
(k 0x21a8ad6c152fd82a3a48c6d0110186a06649fb23)
(k 0x43552ef0a0c35c687a469e9da9ca0288a3b0507ec566674a8e8095b819f272a4620323779dc779f20d246c3cef0ae288d244a7e0a72a141fb0f829f28d9ca20ae3485deb9)))
(b 78
(k 0x671bc10e2e87ab63d90545d0f0f2ed99a7ca351c22a4fa723d9fb0f8287b56e0e72a46e322a71a8e909ca76a1a8ba02ef)
(b 113
(k 0xe31c61c70f48d1b829ad193bc56d198a9ca80cc422ae3879deed)
(b 148
(k 0xd671a1c671bd3b56c8da62b985e1875b1361a415da9f)
(k 0x37bb444a7d732648108dbf49f40d274451d48e0a1c6a9395013b52177899ae70d09f33bb62e839a4818a6c3d1b0e3879de47829f2838b576a2e85))))))
(b 176
(b 165
(k 0x2370d4042aaaea361a0b556a362b895153513d8aa1aaaa6a80b3c4fee68da8b1d0e945666a2bf41c6a9999dab0a7e918b4c35154f63741)
(k 0x14b73ba50339515404ef09ec55faed504f5236669de6da02134e74bdd24cd4346e1f0d))
(b 148
(k 0x3ac699924f86e5a9d693835b063d8dd3391cfc245330de4fc360613ef93f636809cc2973386814e1a9f2d4fd9181fb05a2aa49f24636870914c899c54f92d60a9799a749ea76a4ee3)
(b 113
(k 0x10f075c8e0a8cba51b1cc22b0f829f2e3)
(b 85
(k 0x2825ab8e3675a4f0513f82a330307cad4c9118f950469245336c88ac15c70f)
(k 0x40d9a7ec35013b413b0d9ea0274a3a7e99a1c7235cd521faa0c55555153d4450156c1445606829c60b571c14f92461e9389fc54fd3951d3a4ef21c734042d60a7490e72c0e6677)))))))))),
(b 162
(b 144
(b 110
(b 111
(k 0xeb2b2a4852348f19428e468795290a028927424675518d63f93b0b)
(k 0x24283a247930d0123c992664a49d90b243c61e41e4247a02d34244f91e4a84c92a751fd8690887a7cbf1fca36795284827cbe8115c41d294f885254a32a66284b3c8f48d12e9))
(b 98
(b 166
(k 0x9d09d9089a608ea0ef212fc914d51230dd32904a6ea89489054752925251a25d286b3d09)
(b 118
(k 0xc19a932913f469202418e24a8febf07194a1691a1e3f88bbc45f4152b608aee9)
(k 0xe942d0943d21051d85d317117b181d652e90a70f2752d39d211ce9651827317a5a1690ba4c191e90c3d2d39d0133a3753414339090892459e938e622642671fdd25fa374324323)))
(k 0x3d93285922479720e6f32d47b548ee4a820f014896a8b274a942469086c057e909fa8b9e695a3d5a1d442e0e8ba44ad48cfd1164193240ad41d2773a91ebf39546c3)))
(b 137
(b 151
(b 98
(b 180
(k 0x894ccab52d092fc374bc4ae5f2311284acc2634b4490680a1307)
(b 190
(k 0xf355a128930c8121e869a690840cc509484e6bb1431d50232a4242956771221e8d2428ce959521b89593521434e68f)
(k 0x50d1943cab4244261727044c1cbe47887a0ea5d4cee58cbc23e024c952534a9428532ed07055268fe499dc33a0e651d50214b2f9dc673cc97c1cb348d1329)))
(k 0x23e571cd095daa49124ca32ac0989de0e9151932919062468f3bc5f28c9342d525db0c0fb518e7314247b34cbf44855c2cbf1cd1a4591e34d32b3))
(b 131
(b 98
(b 166
(k 0x692a4f310a4095653086bb2647913409ac394a5e909218fa0c5561a8089d3c5294be8a13aab4be6a770ab8ea422424d4ed2f4d6020aaed2ac692b66d0a634a74854868a89)
(b 190
(k 0x5143d3bca914c8f1cd2746d210e647ac21e8ee9389a3cc04a289795c371cd1e95844a8b11434eee7)
(k 0x26a97c041de6a10b0f1192a8cae749e8a0f2a922603293d421b2f7a92f4a61e8cbc47aa96b1a471f)))
(k 0x11290a02ad4d5053c499216123958828319c5f42d52488e2c33dcb107e3da961128b9091e5882bc84c312380a3d52bb0276627713512588f24191e23cfb42c9d548ce2166d4c8eab3))
(b 116
(b 98
(k 0x21a9d10778a66869a49148423de290847d2d21869ca8f9e430ca68f966999333b9ce0d29d1e4911247547cd42760e97aaa41e02ba80cde34b9a9ca4051f3953390a2420e0e9991e428ef09)
(k 0x4d53311c478998f68b2748d1a4484d248a1a9a8ea8f56926c31fc1092f9553548512484ef23c5942d3a42906b3))
(b 91
(k 0x2029a89a94701274ab8393247a4220e8b24c6b20c5f2ac8f86b0cb11fc4e4e752c77798e69598693a028d9de9086f474f119cc11c406780a6b2944a1a3897c435e2808ce8e815a766a769de0e9f)
(k 0x2b48ea6a90a7ce51fc8f2ccfb424f53dc76a1290872bbd33478fe2130750d114352346ce7414ef3d53e69)))))
(b 98
(k 0x12b474b72fc4cb0c5719ce924d23055a63074493a9191f1f12f8c96e298ae498bf3b95a959da08baaaa4691dcbf1064750d3b882994e8a5c652f4052b3b414c77b39560eebf478ce54d2b76c751333)
(k 0x1069d2d49911a4c9de12677aa477959d25fa3d1f2dcab))))
(b 154
(b 137
(b 156
(k 0x13b3345cbf2e41232bc249d3b51743a6c992b4b12124e8ee769625f91a4cacce7026cef094657217f09999a626a69c450946ced8b9ce8f13d88a0a4251939d0750d293b6669f)
(b 168
(b 86
(k 0x1cb213c5292a50141d1706b618f150c594e963351f68b8b73ed474c53390a02e91d29089d26d7e8bc244d9464f85a28c9f76952498a926cc127c6b6181a68e772ec54a6d3b15)
(b 98
(k 0xcd9ec84ce49d04a31dd4f2cc4c58697a0e9493a59bc43f90a499765ba0e29876cdc7f24cb7275093b98333)
(k 0x2a48d26c9d1fc930a3468ee4c93a5697e262b93c485304789aca38ce934db0c2a932549d25197eb3)))
(b 186
(b 90
(k 0x2228accc2a6025fc5c21d097485ca6e2a8ba6696c64e715588a128789126c938abb41de665f90a0a949c552369a825c9cf05)
(k 0x30e0b0724ca09ce9f3ed171dab3084a153e5493a8b9ce49aec8a90e8bac4267094f90e4093a10f013dd0941d0f768499eca351d4139cc145d869b))
(b 114
(k 0x1094841533784a2280b64f743c4cd0a78a2e4550f74c64d3091c24d2839ce78826e468f2a51541da70513a6c9a687a12ed)
(b 108
(k 0x1151238aa1297b64879eee910e76a5e8ca467b96717)
(b 96
(k 0x1dab92049d13376a329f4bc4c4ed8aa328bb0c8aa0281a2e87a128f22a4fa1227c8f0c38391e54a7b152750982899c252f1218ab0c45612819528f39e3343)
(k 0x13d43c6ced395194d5210a94563680b64e9)))))))
(b 136
(b 90
(b 190
(k 0x49cac52c6f15c933261a10534a56a928e2ac101534127e0b378da5e7691579859a749f076e0c8e1ba4e57090874ca6e1dc9326c69586562b97ee5232eb)
(k 0x13f2b20a49a5675a1b4f20a8da1a599f6436574113784a06f109bb94ed1d566a99823390e2b92717))
(b 114
(k 0x212851dc1da891ae123f98210e691dcf12153a8b3ac57515428ee609e30509527ca984ba407734a0e9d8688741d232cc7b27d2f848654241a552428ee9d729d699)
(b 110
(k 0x6b464e50952390a4e9092649f3bbcceb123749ca264853c53ab1)
(k 0x6794693394bf274f30a94e9820b982cdcf341d4f3c48517c77849da9b109758ee7b9cab103dc8e5617ee58584ec14e9589e61e649a0c1da894ae129b50c26612499d2773ae669f))))
(k 0x47c8c2651e4d9ee9d2dced01dd3f232fd3a187177aa56f3)))
(b 158
(b 114
(k 0x20290a16619da05947cae053a39ce592dcd275a74b186886a1e9d485e60d225a34931ec834d93321649a2e0aea924e3f213c4ed6988125d3324d3d26c9930dd2db)
(b 110
(b 144
(k 0xbf72c550720eeb4051948cdb16a279a65f9d691a742fc774acf32562a5aa027f)
(k 0x8a87f8588e868eb0f4aceb0e68699a80a2a8f9b2699e22644507f8593a76a347b3bb6ce507f8582add28d2747b6d9d65c9cab1))
(b 94
(b 144
(k 0x1264dab4b108bab62a2f9eb4b3ad2313c1d71d4360e919ca93a42484eb8083db6c9348e2b2b1ea72a32999268fa562f93375c6c7f)
(b 137
(b 156
(k 0x21eb90fd3346ce719c7b)
(k 0x4561e6f22e0e93fbee328d88b8fd4386a0ab13b42461a69a2e4354317d0545d372b08ac1d2226d4b908fe99a564d41725f488ff154ad33869f604d19563211ccab30c2567f588befb4cdd30b))
(k 0x47cad2dcf3)))
(k 0xde69a4c82b6cb917cad1fce52322b45f1fd4745db660a6672a6c36c931fd060bf3b4ace54cd370b06087f332e5b2f30247334c8bd6a1225a9bc4f48c7f4192a5f8be2e69593ce546c7a9fd36e1))))
(b 166
(b 114
(b 136
(b 155
(k 0x22c992164fa7461244ad0853b4812253e989325985161a8fa7c4e66b0b4ea12db)
(b 176
(k 0x22d5adb43c425523bb049f09fada169d)
(k 0x4550543d193ad3d3b4f9424409b6449664a95a42d234c52d3b5054253a77212348ee425825688b2649b11a26932408ea44a120e6d34250a9f6d93143d2d2b50908b79a128fa1b2342d3b33)))
(k 0x81349664c9525693639ac24ea1626676a7d0f2b50b789d661a2e08ea02b720d3a872649b266a5a8a80869768e6ad93674a2a9784cdd319435869f2b5cedb))
(b 98
(b 144
(b 148
(k 0x22aed067a6e911cd3d3b4678a8da8f91f80a96c107748a029d)
(k 0xc8be349da8934c7530c9d0694e97e848ea749367730473091a2b092b674c3cd3245124f57350c671235b47d0128c3394677609232fc911cc519dd014253b17))
(b 136
(b 137
(k 0x8e2b9da84a6c2bb434d9e6850b5c7d0687a6e22a4d2245722aed42536f122a1db0f52d154bde295856e3a91bcd374ac76a1a4ea6b0b99a1277)
(k 0x1333cc11c69998f326de23ccef0f465173ac2650678843cf6f30dc859bc436462ca64ee9d))
(b 108
k0
(b 176
k0
(b 137
(b 156
(k 0x11f52c9d3b498a3e246529c9da96a3a8481da8929ca51d4261ef148419d120d28939d0b2152b29876568a1c85090699fbb5364651d425434850b4d4a5a170d10dadbb4ef33)
(k 0xc30c39ba1a9b1dced19d4b123979064e9daa5c7ceb))
(k 0x11d1f20cc340429adced17ceb))))))
(b 110
(k 0x14b438d70b47cbf1125ca663bbcc2f96236c87a746b464953ccb13b9d6d913b4492e4c93a21e12a246d0fc4f1214b97cc32750a2257221e5f2549905937a74eee1)
(k 0x9d6c9365ca6e87a463acad1b34c0a9a09ac775cd234ad4b6da1e7ac2ceb3cc3795a13ab52e4a946d062f85cab52e2b52b2e4775ad172471b4cd3656c5f26c4ac2f0fd17488be7705f48ae546e1))))
(b 118
(b 186
(b 144
(k 0x22e749ce54bf42fcc11fe2b0936ce546d0d08a936db1d49f8b8ff01034c062e948ee7ea821bcfd4b47f999730f)
(b 148
(k 0x1f68f499e63ac650d26c47a0676a0a13b4b2ee1adb)
(b 136
(b 92
(k 0x11e0593791e17aa49d234bf41956fb)
(k 0x7b2ec531dc7f04fccc5e0774da5b33878fe8f09d48d062747f4796655972fb1093f88ab049f9987f5ca46f313741a1e918ea60a2e1b7334f84a96a4e93e4dd04ff0b))
(k 0x7f698d25f922568be22abf1fd2324d1edb))))
(b 178
(b 144
(k 0x21e86ab49f42ceb28a7aa2af342423e2a848d63f90a5197275afca921e3593a3c49f72a6c2a6128087aa8c9b23e2e43d4b03fcd616f523de2b5)
(k 0x10378a749f72a0a9b92641982869f2d926c1072326cc143c4e906599ac275f6599fc0fd548fcd64f906936cc2c06b23e1e4ca1a8accc87ae50513987a6286a2a82a3a8cbc5b2f3))
(k 0x23cdb464f973cdc074a7d269b1dcb33ed336cc2c5051740d0d43cb52b49b27ceb6caec4e93e21a4fcccb93ad431adb260bcc11587a3d0d2447f799d21ce8ba3c7f5a87aa3ce7274b91fd36e1)))
(b 144
k0
(b 114
(b 182
(b 92
k0
(b 136
(b 85
(k 0x819ec2d15274e53acfd41415d4f798d658aba8bc240eeb54490e3f9624753afb)
(k 0x43a749f22c4e9363d90645aa442df682a2a13b0b3cc952b49f45666a79dc13a5b18c6720e161d3417da1e45c5ceb))
(k 0x42dd210f9c8f7094752153d174352d34d1b3d5e6db)))
(b 136
(k 0x10f10f798d609d41bec9b27cdb2bccd0b3acb984e9caf1424fb348fe275375cc571fd0a75a1c85827e129d43c6178a2a548b647505464b53e51510f2aa427ca122bb94fd429d6b3)
(k 0x39a66f33d501424b342d033acd3)))
(b 136
(k 0x254fe5c9526b28c9f0b23590a2393e9996a4abcceb06b2749f3ac7f3e50a132e55c89927c1bc7f85a75e2b10396128c954d32d4fd3e50a21ef311f7db95e28f)
(k 0x23e089b293254bed0f4d5e6869d6db)))))))))⟩,
⟨(b 147
(b 172
(b 155
(b 174
(k 0x1474bc8d22aaa8aa22b61478b0cbd754a57157559534aed55372d30509)
(k 0x2ec47a5a4546727c7f2c6a6609297bac737444a8a524369284929608aecbe230b1114b5460ee3d90a9b305863044698288a3c42a6d2f2b))
(b 175
(k 0x4dd2b44c959773112979962a91fc89a564d66e9795b4ad134be629b0a9a6eba76a2e97ad6b0a272d42c4da5630c972bc576a67785a2e98cec4d454e5e9dd761608f26d2950aab5d45e5711)
(b 185
(k 0x29b0d2a4548a98597689a4eaf32410b4576a2296a9614d86d4d5264d3cc499f1728a4c99ea6a6a54921154794d49f234c92140bb5390aa5435d)
(k 0x4ba86770d4d52d0aed86569889da5af34ae42fb26d13176246f342d13579461214b6ba6149cf52e5310a6c854298a15174dd1d11))))
(b 173
(b 116
(k 0x1eb354a526b2d752715d89abc28e4ec72e43d6aa85a56f142450d2693861bce5678a760ff434bd274aca385c544ae1aa1a266ca7e35a5f33)
(b 158
(k 0x22b3545d4f2eaaaa6a21cfc5749c22b3549d4f2a51a85899a62a1c9d1b3d49a8d2a8cfeca93)
(b 123
(k 0x4d55e8bcf4f14252f4cca9)
(b 186
(k 0x14f86aab51485093c42984bd1729798864f90d49d0b1ed3f4bd4613f09264a913254d952f49d740fe49d761663a2e4d587184308f697ab75d79a6715)
(k 0x2a28abccf53c479cbd2710b8aaa663a9e78a2e2bcbb31d1a999464f89328c8f4ce5e24f0d4f5231179098e8abcc9ecbeaa99)))))
(b 171
(b 116
(k 0x1294b53b364968689fd36a1a264795b273dc4a67626e4e90a8eb9a970b)
(b 158
(k 0x1529b2bc4a47bab952998b7cad3353c4ccd254cdd1bb2a4c4da168aabeb7a9e8b952b1)
(b 186
(k 0x1869b063d5d1a8da86a6a1660884afe61265362669b23d5293147c484cb05da5c9522a69a26e16a3)
(k 0x25b174a5434ed3748d2728c8b8f399a6a9da269b952a1a4e12d579852728ca9a792349d3324d3699216938bb454a923c99a6cb2936267658aa9650d528b798de0eed142d4747))))
(b 167
(b 116
(k 0x18f27485491a28aa6689a169da429b)
(b 123
(k 0xa931c9726c531333593eb2bcc3a952b1)
(b 186
(k 0x8f549366303d95d5222b654d9164553ef3304524a9bba2a5247b0a98aa9a76ac269326ca609492a4c132521a084dc5c8b4fa4c595366093e638f6859a2a3)
(k 0x49d154849b51ca344c549151fca9484b13493e76a64c1))))
(b 175
(k 0x12f26d2d4dd2351ca925e98a5a9e8a3cb6869d849d852d28cbf4ee56fb095d45474dd354d83b5372b2c5479dc2c50d314d51a9da162aeafcad0b56d13b2895a6c8f3ed0b5f842c863fced62f7)
(k 0x935551b31484a94a4157aebd6aaba95d949529085ca6489334912a65b134d4315da7b92264a6a4c952574cd5d54753495aa4f74d6430b))))))
(b 117
(b 151
(b 171
(k 0x12b4dc7745ca141d4b2a4c749d3324685a968b92e505522469b42cd193a4c509262569b2ecb1505e30f)
(k 0x14149d4b049c6e829ea628b91b49d3e54c252f14d4f52658849a6ca3344b1a08a6a5cc941ca9878505429b2ed3328cb19198f05))
(b 171
(b 95
(b 98
(k 0x45cb131c42e2ea318e5da664da5252e5682b9c2d32929a2e508ee479470f)
(b 125
(k 0x28c25d625190ea2aba54c5c694cc2a4d23aa4cf5)
(k 0x50a6c26cee3fa8cbb2c4a4a4e98893274b1769ea0e7aad44f588a1e12733549a439ca30c4bbba9621627394663d44f588851a66638d250d45da8d)))
(b 172
(k 0x33a7c8f285752c47928c4ad054fa8f09136618fe47946256f14a53eb52469599e5365251a8ea9)
(b 158
(k 0x8f0f2932c4f504cd02e74d962b525c266934da1663962a9)
(k 0x13cb557d6f2c49726651aa4d909b49a5aa5b9c5a9521528751984246f31374f8f258a4c61ae8794b94628428a9b9ba5a40a4ca32ed5283826d2b40aa4792d44d93a46840aa53e4bcddcf05))))
(b 167
(k 0xa913e5195224ca9a0d74fd5149ba567da8e7ec3c79952768f128d333cd3e9903687b11ae84ae8aa9204c94f5fa98896c6d2b44d2325699838aa49996a7b5d4f86d0b19ba5687b268305)
(b 155
(k 0xb54452d28d2f51d2909f5aa5b0f5052b054e1e95d74f7948d2a5a8aa691298acaa0c2c2d66285a8a44a222229996896a643491295d1494ad61f05)
(k 0x13d7ac4cf33ec4fc3d2b42cf713224c994b53e4d96b05)))))
(b 157
(b 171
(b 172
(k 0x2eca4a7691bcd413c423d2e619153dd3658a0f371418a9414deaeb9a0f13)
(b 123
(k 0x1e71109b91a6e99810f8199bcd526b41c13f3346de678aaea3a4e7f)
(b 158
(k 0x157a7cd4b1505234cc41d625a8fe5c95299cdc69a6649a6e5493748d1546d36e72fd47)
(b 116
(k 0x15723666f353d110a7c465a444f399a631351c15ad1468c63f87f4dc9d07)
(k 0x25b1309b8bccd434ec49c9c7f09b4092a5c953371769394622296c4d4373855e2e9da9b3379a2d0717351863aa4af4d4b9798fe0c6af2a4a326d3347)))))
(b 174
(b 175
(k 0x12f4c52d4f455e5e9b9a649a8296d5422de651d1c555314b6be31936bf08faf869d053173962a3bdc98a824c5a62c91e5c952a3a9b0f)
(b 187
(k 0x4faea8884452ad3aa97299047b146b264b178a129eafca91654493254962cd)
(k 0x2d4991ac93554a351c4ce929789355d3f1ad43aa82256b653341a4b526eae4be0e255a7555366287bc4c52a4fd26ea484dc3ca32a54d2fe8e88824d3757535119993326d3741d279ec2521)))
(k 0x2473d04fb1d4791a769bab68b85fa872199c251b133a1a7a0b1556c6a1c453751d324cd7e98861cc5554461f15)))
(b 167
(b 92
(b 165
(b 187
(k 0x27e79a6e972d2a6a82b8962b0aa4bf09be05437eac2a0c543a902389521432b3ccbb2c47750cd1184993689b284b11d4772a8bb2c50b5d)
(b 173
(k 0x1314cd4546d2b1439aa5699c5450d4f918710f4c92b4554cc155425a9929986d5687a69bb83ba6b3f0a19fcad4546d434cd3e136c3345134cd7f5d)
(b 194
(k 0x25d1b26b234ccd113787a1679a9e9fa667b09b619a299afc1633d346369595341)
(k 0x177aecad3150513015543377eaeec1a26a0a871509fcd62626e56639e653646142c73cc1798acddfa99a829b2c6aea9))))
(b 116
(k 0x339b4979ec2cf30b0cf6268696276cb442d2a5a8a6479da589fca19a2038a8da31525e1699895a7b5d89c4419e1699a1e2269f3447f42cc33b53b55e4e9b)
(b 186
(b 98
(k 0x8bc449b05ad762296aaf153a444616f1113889522393733)
(b 161
(k 0x2a55744ced5cc3ce672d524fb)
(b 80
(k 0x96c449b31c3953c61154a918f99a77413c4586761870f184854d8b0c555213d79a2668d754f4ce23771da1e33f53e22534ed4d96279847ccd5365)
(b 71
(k 0x14978a6cfb3b5331f6a90479850d31eba99c44428fe389534108abb4455426d2b4854d82b67b5d3c5218888f549f765)
(k 0x276714b5130f185a669b2a42a626222a32b47f1c4a93ccb7a2eaba9e79a6eca57)))))
(k 0x345134dc99bccbb3ec4f55588a62869da3f87f26cf696952990a1c9d36919528b8184a3a09a2788ee3dcec1b5424c90a389536585ba4fd1234555b4c5e6277154c49f858a0c554989a1b0f))))
(b 82
(b 156
(k 0xb1c453b4b537027d4315a1cad0f105638bbb1d2b53cf65ca8e28f2d584ed7e8a79ec4ae2ac74fc8c2e74d55cf695886aa48f284974adfa555054354322cabcad3e1372155d7f33)
(b 168
(k 0x16251c6d212a5154150f1624b9a2639366912b51962a192e879ec4aec6a1a7c8a9625ca865790a4b9e2bf)
(k 0x26e86bf3653743ca7a8e9b9a2879378aa66ed07b27d6350d62b98b143e6e68c144d941344769dcf11ecc7518973457e4f89fc8d1155d374f5152aec2becc73c5632b)))
(b 97
(b 116
(k 0x31d1518c973c41a31519d8e789864bc4463c1c4b90a256c378a0e63a669b)
(k 0x10d20a3895243a66b28c6839a4216a325c8f78a66689e658882ac48b639ec20b153c622878f1839234553343d529f20e76a0a2ecb154a163a4b10899eeae96c3d3741))
(b 156
(k 0x15f1510f3ba7d174ec27d8e8ba43112d4516de45aae96a1e287871ad1744d0f48e2a9b06b579363392e4f8b91ed16a9)
(k 0x2265d98e68cfc93a6c5310b4b9765495e8381fb154dd5d352832d526270f10f96a0a88a166885527cfd324d176952a30718593687a668389aabe93cb4c944626bf)))))
(b 172
(b 97
(b 171
(b 166
(k 0x9ac2c3131585aae509db410c4c2e5289bc4283154d66eb9a8ee7)
(b 103
(k 0x9735bcc338f69b2c4a69ce8f)
(k 0x1131854b2c48f5ccbb4b44acfe8591e2269b42d2b48cf73b9771504dcee825d91eb99a61029b2ec8f78a5c2b6674da264b87744c89a6d7369a564791526cbb23d472665ae7)))
(b 155
(k 0x1dcbb4b48f44488cac4553648894a6b153a54583945889a70b0b1ba897dd5578a91e2ab3526cb12651534e5b13)
(b 175
(k 0x988bb30d632c5539ba5647a4705097c1dcea38c2d5d2d34e82a691f130ee26b614dd6d3b5312160e4695249a2269c2d170ee263351dd5b23d2351c4fa6b2d7384db0c8f1de2ef3)
(k 0x1db2901de0f4153d2b2ec8f82ba51309b5091e909a72d))))
(b 87
(b 174
(k 0xd305534e0a2939d15e4f91f5525c8578a432d4c45568ea0a622c3350aad1cd741485593b408b9da0cc60e47847cdd414c65b15)
(b 156
(k 0x12912e73cb48f4c45552e918ada855596a6315)
(k 0x78c1c96a46a7a3c152e99491523e6ea7a5691883abce798aec41cbb8a9a6ed0ee9aa6266883cc5d278a220a11ad2e3bcec2c3295b521509daac8a5a8f6b98c1e2b0b)))
(b 174
(k 0x5752914d506aea4aa269c34aa8aed56525566a47bc486aaa9589b4c89b549632d14daaa6e988bb4dd2b135afabaada83615ae5a234570dc2b1dc5d9363b9e67b1363b99eaf15)
(b 168
(k 0x5153534ce9505214c425ca994c344c4d3505867b8f72c5411367b9de7715)
(b 156
(k 0x9f15d9199e55535264b594c34fb256b18ada6c1422badcacbb618a5c464715)
(k 0x10d2c4ed123829da588ef4f056e1aa2a6d8678a5a5892e47cdc4ee46989a6b99524b8c334ddaaa89dac49b1dd2d0f6238ee5db0e1b2b))))))
(b 171
(k 0x15763a7647ae69341c94aaeb9a671751d2728e4c98e82a22f305d91e4ddbcc274a0a23cc73ccb154d3c3cceea3ae644cc77b9294552d51e56e7)
(k 0x1e71124e79a2e97a8e9b9f7154c53541ce90b1548a996aaabaaa29992e64a0e1579bd04f34b62b05))))))),
(b 168
(b 151
(b 175
(b 108
(k 0x992148d3ec9d2a4b3)
(k 0x41cb325c4faf24d9529ba5e83a666b24cb912f4ed3e699765c85c994b527536174fb2d49d54d0c789263b8a95a9f6504a9675173c53b3104f964b5ba93624e9a0c334a4d52c1))
(b 181
(k 0x14125c772cc2a6925c931a7a86616834745c35ada3b96598977331673ae824d96699837365ba9154298a2f3d)
(b 177
(k 0x149424b34ec6526d2f0c14cb0c58a76811021494facaaec25365d97f3316598a922a4c3978a921c812ce8299bec2c46d429824da2e999433d)
(k 0x4ec9c975748141d2f52cc31339ea2e97c050f2c249cb3305179e9520f14cecb279882857f1b4be9309))))
(b 175
(b 111
(b 134
(k 0x9d2a4839523891a88cc41a552c1182338e24e9664c89321d52b1)
(k 0x28e9b2fcd336426c23a190e2229f5889da3565155da09b61cad835d0bb9789aa569b365268197f331825889da5f515652976a6317027e0f43305312ca9af1))
(b 131
(k 0x9b0ee90a7a99a7cfb2a4a324d3114b2153e51a2e548aea6d3128d26c309ba1b0a148e21dcd69d)
(b 166
(k 0x4fcbe825cd0d67304a304dcbe6eaf97e2454626cb935e1ec31e24d8ee489ae2446943e629d1365faba34a66ed)
(b 136
(k 0x9f28c9b0b44fa7659982276694d4914456251a426524c0eea3574b1888934cd2f4d982112a323566ed)
(k 0x5bc44b128d411daa9a82979261634f605114ccb2a8e88aa697bb54150e4287a6c24d0e6189b574b109d4d9ae58cd676136b945c50d0e61a4cb113a5892e98b5e2213ab126d66bf)))))
(b 167
(b 116
(k 0x575499e9c4ed4c4a14cd21043ab4a125ebb1124e7a92e878b1284edaea429b06b4490a7685a9d48550a42b3)
(b 111
(k 0x1274f54d2673516e54d24ed266f5305110a1a4a226b9672145c2c4c14ad264c860962694d96651811536872cd42768b1304a118276ccd213c53f5d)
(k 0x15d12f50a66a1c850f4ad3513593a9297936999da8c952889829893390854ac4bb2669f28cb31ae4f8ee43966a1486bad9)))
(b 191
(b 111
(k 0x1522ca4c24f056ba66a1b34a104cd75664dad2a596e5460e699612c5eaf1)
(b 118
(k 0xf14f8eed326ca91a53d21c9109126de28b9a6499526b)
(k 0x27cbf34cbb2cc59ac4a9043a44975694344d214f897c05434d9213c562519942449b908b345c9b41c43a0e598ee08a894da860241c28566b3963013d53178880bc5172149326da69d)))
(b 163
(k 0x1490d3999526c9625f922ba94329133b2828e874ea2542ca93309b4cca1429724992e5bd95177696321)
(k 0xba933214cd5d444574f598ad51726694a3226c992a55d244bf90b9420f294c907264d9524d398a32204b304fa06ba13ec12854334eeb29594f520e7aa4ea6ad211a40e3d075954d1ed27aecc56af1))))))
(b 174
(b 108
(b 111
(k 0x2af153d4a145c669ea8a9825bbc4fb)
(b 106
(k 0x25a9a91e6342515127454ca499224792e7aa6c4f4a64790a938f67d93255e2a7aa928d10a368d235a2aa9)
(k 0x80a2e78a129b042bc66a7a84bbc48724c8f8490f8a9d67dafca91013493254a9248a825c869244932e62ad9)))
(b 96
(b 148
(k 0x4d53d445294cc4fd555a6629489996866973519abc49eaaa3c9521ad3334c9f0d24493e8f9aa470112f83879699221ae6a999da9596a6093543d373b5339889bcd46b24d0f48d1f15)
(b 172
(k 0x12d83a6441e93092a4e50a8c1d4282a4ebca5254a8f3548415e969b686ab972a6a4217597c1e6295979485da6091f15)
(b 188
(k 0x10701ed0a308d236abf0e5730c47cdc257154b53557c8ceb15e4b8ee2b848d4235abcbb3d9022867b20e75ccd294f90cbf1378089f93a862ab2b8aa5213ed345dea93)
(b 116
(k 0x42422cd65090a33dcc49d3e7a91e93454eb)
(k 0xd91a52134c8d5049127cf53ad1724295a6a7591549d2110947a8e23cf646a82d927cf53ad268bd3d07091abeeeb2a825dde2849092a49f0f64fc9d4110988bd5273f)))))
(b 90
(b 116
(k 0x12b88c04809ea4b90a73d54e51a680a7a909ca891e2b50d35b92e73a2216f2f25d3f52c34e6648a7ae7809d735049cb46b9f9b25ba1f091f673a5a8796715)
(b 131
(b 148
(k 0x1654d52d2a53d4449f024a7ca99aa5a5691288c0529)
(k 0xaf5bc153327a96bd41d55e4fa664c9531504555efba7a2e7a9d67898c4f4d2449325a95e308fb415852255229ed93ee2a4bd174fd3d445ea93))
(k 0x26b010a65d9cea9264a12cc91049c452d808c64ca127aa2a1159ac3d660b2cb6568a9544be028acd54127e87c84406568a9a552af13384aa2909ea9e9ce182938a9d6b5)))
(b 72
(b 116
(k 0x78ab42b6668b90a4984d68f07509d6870b75090ab30e778a2a599425b850c1cb739e669f142488f28a90a1a6f513f80a2a84a5e98c1d12af)
(b 106
(b 188
(k 0x4cd53353d4f145424dea809524b8991e4a925d312dcf64fb4c2649f51ca61094490e661533be5d6755496d84bb2a4f707)
(k 0x90c552da7bec3d526bba473f45c9f54c2bf019aa2294a468b89ac052d2848aaa4b52653d446a6e72cc28f078a9caa69e28492d34c28f4336c1c8aaa66b0f))
(b 111
(k 0x13f34c5860e7abc5212cc60d3e45a9e9990e5992715)
(k 0x809414550f4f9314fd4743c1c1ce9d2a47b2657650b64b324c25d5a59842a1cb3a7a7e4f92f10797a7cc32ec9921de28b88925d35264a94f55b30dce10ead27d26d3))))
(b 116
k0
(b 114
(k 0x4e94c7b264632cc9727c9303dcbd2e1e2434f90e6093522499499dad307b78883c55ce87943499dab511631926264a925e8aa1e8d9884be2a8d2650934ddaaf)
(b 92
(k 0x2344392e4fb4ca1)
(b 148
(k 0x973db4c17729ccd352d60e2f90e95a7d5b45cd930c1314694eb60aea1454ed0ed0f53cf6af)
(k 0x49d1a4cabc9d078a7e0e95a2e6c827d6f330a12b9ed2357841e6648a7c13580a356e849be7aa2a26b0734d2d244f5454ae91abcc329cbcb30978396e59883c554d424f116683a868acd55f0f)))))))))
(b 186
(b 153
(b 175
(b 96
(k 0x468f6af24ce72e45560eb29ca0caaf2e50f39f0aa39a441d73214cc20e694be125c91a7bd74a8a0e879ee910c349a1e3ba2e738bbaca9399922b5)
(k 0x933649f4cc8739cb92ed071315751a4c8f221f2d1a55f4bce747abc57aae5765a4f9ee60a2283a445749e578f611a4d2447b49a662669341dceb5))
(k 0x72c454541d0504dcce0688a1e82cb42ab3390c04b528a5aa929ea02969055151110a57cf549ae8af45c7740cbb27e6709))
(b 165
(b 111
(k 0x54c2551535694f4d33c439e6a13cf1478ca509825881ed52552b4451d561071479625dc446584d7423eba3d9622c8aecd53d35cb14ce2224cc11d4b10b13da668d1949d08f468ea328f64eb9e9b15)
(b 131
(k 0x8a936c34f4fb15e8da2230b4f1c53d8aa3cc1)
(b 191
(k 0x1670941c4b6129ea5e61afcaf12f848ca99a6c2c4bf87a8a809369990e969d627a96c55b28f)
(k 0x25b011013c4aa404d283d155d4f4564d2d6aa288a6296a7a11ea94453daea9b151455fb0a8a8286c220cb4589429b14311154a9306bb09))))
(b 177
(b 175
(k 0x12f84a6d2d165072d45aa0e41aae90a1e7da129796296aa41e29b5aa42aea5b4d1f684b0a97a429b96238a0eb9)
(b 160
(k 0xaf5497f09234c13acaeb0b4548430d52509662a48125c852e44d478c1091a0bacb32e47b23562e91532d)
(k 0x2c48f788b329a9b050ddd373384d742c6ba4da0e99825f3f4dac259982b2bc4a9849eee94b521)))
(b 96
(k 0x4bd0308f80aba97c44f130d3112f8b9ef1543cc12ba509e298a7a25e8f8a982909574457766d034de6709)
(k 0xf70924c809222849727cd72cc7f5f986833045191140509454912cdb28790e2133f14ca321288c0c94a2b0f5790f4850113d8492f1120288c557e8f)))))
(b 114
(b 165
(b 131
(k 0x4b55d27a5aa5f1b4dd3509aa14a9a7a661534f9796b2341c30d525a9db0f1232153381a1e54caf50d079792715)
(k 0x1090898891a5491f2f0af6193a76a670725e809da99a5a549024e9e213381d753584b649fa6a73a0e43cd94cc99c1d378a9e2b5))
(b 153
(k 0x44a230325a88a031728a80c1cb543c526668bc2427a8d8ba4239d434ce0f15)
(k 0x1158bc050f40c445318babd0950c11b1780a664e8a4a161278b6409b36d761287a0e2a68f425213dd0f3a450d5f078a9352d5154b5e24552f24ce999c64d3)))
(b 108
(b 165
(k 0x4241a5372f234a90b38489749d4f2cc8f9aafd3712d84a2a4252311f153c543349574bc8f4466ad91ae09e752746584859cfde21d48d10f88a6f351962ab5)
(b 177
(b 160
(k 0x25caf364bf4b4f13dc149d79a4eb4b6369fa1c46a823baa67bc5c8b8fe4895e6fa5a485274fd1743d3d230a98a97e78854d24eb2e55715315081428dab09734174a5b43)
(k 0x16af1054ad5ef154b4814f4536428bc0d1106d74a8a5f9ae8b8a1c9d3778a4225f2128697ba5352d62b09))
(k 0x13d2440d3018ba1e81a3c366869890e80a925fbec8aa6e45c855267a7dc2440e5a889274bd234fd4984a1e9ba525a81ee918bcf5370a9a44f748c8d6c92f8b97f4f8abb4e9)))
(b 96
(b 198
(b 165
(k 0x4462b5d4b42baed8ac1caea2a99a0e739e2b50659185add46d4bd332a62a429e2d325e918aec24b53ac652761e13b0f39d2f1953344438ae48f4f62b35)
(k 0x4b42be5e49a1f1539d3f48d294f4d340c2d50f788f741d034bd218aa662672f5bd4f55d374fd2340d494d52141e1319))
(b 153
(k 0x2cb0780c850543c52647092d41733b90aba5a8bbaa6e743d2f8392715)
(k 0xa19091f014bcc343cf740c98a5278ab299a5e9e8853c53384a43190d984a2a97897a83153c4a14ce0e2672324c856997305)))
(k 0xa984c652141415333456127b88aaa60a75ad5013b422b4f4fd5d46cf124e0ad328297a1272a2e809da599eed9)))))))⟩⟩,
⟨⟨(b 151
(b 146
(b 162
(b 182
(b 108
(k 0xee9923caf1fccd2a52b08f1dc7f9c90a91)
(b 106
(k 0x139535139b0dd1914c3db3407b66a3d6a4a8a64c9d41c63a8ca5291)
(k 0x48a3c24d865291d47ad4c932ccd049be52b22506a90a92458223c771fd1d5a992a311e238fe618ee29aacb9049a154a1127b5051d24552948eebb)))
(b 91
(k 0x2bc770bd07061cbe3207751b063a7120eb10774bd398ea2e2ac952bc6d3899a928814965220e7758cc45cd3396a1e2f8ee3aa8658a3f4d)
(k 0x2670930c2c6a988a94a64838e962a6823aab4c99c47532af20cbb11d9c8eab52c4e21568ca5644ad4a52ecb1408ab0a5254853a8f649abcbb2c59b31)))
(b 180
(b 182
(k 0x43ae4931fcb507f5ca2e8ca56b12bccd0c1aaab68eaa6a8a1ea6a3c43cce359172e58284a9a10f428c24ba9526bb)
(k 0x92a0e8ca1e43d1ec109352a1e5891e3ad34f509723e1e5595e0bb99d34af41e125884cac489334bb7a848c5cbb494e725d83312124ccf74991ea9a0e1cf2d4753d49582fd))
(b 108
(k 0x7191a2e66c143ddde4caa683a8632d026689ead4812654191852e2e919dc4cae421656cb43d2319)
(b 114
(k 0x28323089a6a4a0d6a92bc9924e4641a2f050898e9064c90219649ccd2b505de11d65aa4817e8cd474994f4af50d4191859e668f43c4a66291a4c1c4992db052319)
(k 0xa549c643896a528fe8e88bae6f91fd46c11260ef8ca4cfd474915a992122ab2a5964b8779231920a54c8d0f25d828f)))))
(b 141
(b 162
(b 91
(k 0x2dd2324d4d45c87a320af214b51f536a694894c7e0e067193e4cd4054d4b646af262264852de4219b6526632949514651715d414a5072052396a9aa724245d19549ce8389c9536d4b64694a9ac3)
(b 182
(b 106
(k 0xea93054d060a67d34415132d082a347b44926678eb01014cce57448429d65e19ca93d92acd)
(k 0x20c8f29433926bb4b4cd1dcb72acb10894690242879a567f2dcc352890a52cd5352a1fc814c836a246b19cc34048f2dd52b31054491a4a495c151e234a92d4692047f42846902a9224b567932a7))
(b 168
(k 0x4650919d4130d2112f66a42a9902a0a76a726420519a0a3e9599a90a02b3)
(b 112
(k 0x8798425b0f44d4cbb2a412abf2359a6790f80a9c2771f80a4249d1766a528cacd07)
(k 0x294a9484bb29cc30969c5523a9324a54d30cb312154cb50216b094850f2a6022ef093ad532344655e42a1e8ba0e3b97e589262538d5954e469d59b31)))))
(b 166
(k 0x2466b3ccb147d0b11f2ed191bd0b1dc9733d2266966b7040c652d98858cbd5b2ee4646616a7)
(b 182
(k 0x244a914e07129d06a9294912e51e67a163bcacf30bb9fe124692267a824c469504b310248a86cf4154e14f5b415035ed0f2b2a1a0aa6a0696cadd621e80aa4a52068ca8296a2e915baec89)
(k 0x8ccc5092d54d122a6a16a7))))
(b 137
(b 162
(b 91
(k 0x22eb130cf91dea287111e5794e99b6c64a6ca44e586659623b94f010589ed969490a10ab145d4e2e8e211e38aa5394a4e7125871d)
(b 95
(k 0xa56196671)
(k 0x94a94af0214beb35294e57c7428c853e4891c54a810294e2b3419964092642ab65791e53861caca72bc80a3af946646106c308d8082fa148920c738eacc818587123d19304892149332cb12bddea9)))
(b 168
(k 0x30d3328c7709361a64b3065ac4b729d529e9328508ca5dee2c51d28d9680858c85deb9)
(b 180
(k 0x15eb72cc9e94e59a9a80bdc8f)
(b 156
(k 0x9121e73c8d534ec48d230750d3345c1332d84a829985fca62e0915cac4af4ccb31334796691aa632ef)
(k 0x98a462b691bdc21d5b8ba8691bbd63191238e90665a0e09338aa48503bbbce2992e48908f4c8ee5794e4296d2152d4756294a46332b)))))
(b 154
(k 0xb14ad673ce0b2328284c2d1703fcaca3409124a9824988521c8f2bd22214932bd5319)
(b 158
(k 0x4c56a59a9caf08553926579fa98a4225cc124ca72c4fd4861e24b234ed317a83fa9c38abe330b)
(b 182
(k 0x50c3f94e9da030b14e418f6389e72b092a9d4a2149525caf29d1211aa72bd6a6083890aa529d220c3052cc5d1a42054e851c55250d0b4251749485d045056f85c74913ad32bb)
(k 0x10942c1c61647c3d19)))))))
(b 123
(b 146
(b 157
(k 0xeabb98ad4475fe7eaac7fa4692a327ca9a7982ec7dfaaf0929d5327eac49091e8f9e68e9064b891a652f47562ad)
(b 162
(b 91
(k 0x14591c6416311a1a472508991a671d41c0f6bb52853666571293a9dc9941d235784c9dd632d)
(k 0x11d48424d6a1dc8f1c48524d5ec92c45d956548a5484ab92690b24a9579632328a909254251d4cd92ad))
(k 0x2bce522bb1dc612ac6d23cb52b4a90894ae5a8e9e6057c765a89484c93f4ad8fc3c28a98a0cef52a465a95a246933cc976482bdde893f4832b49754c24b1)))
(b 141
(b 162
(b 163
(k 0x19cb708988a17532ec4791a48952a713b4c50944a16b30515227b1fd5e55926538a2db52b5552d424694151f23)
(k 0x264b329d552465bd154d13229cb74296721042c253b54eca3a890a123faccbb2be4612164a25091241b5664292646aa56e25297a0e892ec23e5e3c952a748d232d))
(k 0x29e9a92aa5213250142c9911f859fa549d70912d539fa5ba02216124c896952af12d42cad1724a95a1254c04f391aec5b94e919023c9fa57895a9cbb48cb73f61307))
(b 106
(k 0x84a1489245e6479da82bbcf929d1f07924489264a953842ab491265e707404f704cc84f9245527a81264283a45172ccf58e82b6423aa3d3924c94a429ca4602ff)
(k 0x12b80a94244ff2950a3c9ea80a9ca93cc970a98e83eae4ff79a2e77a0208990a56a945cb92167f9de3cd2b41e5a8552853cb50123c775faccf7))))
(b 163
(b 111
(b 122
k0
(b 141
(b 162
(k 0x109598ee61cac5f55f0f2726196612395ce69b050ad61a165bafc478ba3396648e0a1d55311461205092fd5a484914c59ea7)
(k 0x7e95b094c656c32cd1f42cb71063f92627411e0a612a57635a16598416a223a632b5396323))
(k 0x21629c8f2ce5658a3e5dc3cef3dc275760c2c385a3e8b99323)))
(b 103
(b 141
(b 162
(k 0xa69b69cabd1758d5343d2b0be17c8f5349395a2ec302fcad120f72314d90a35b667acc15c8da896648e0a1128d2cd5a2351748c932459ea7)
(k 0x1070942c4ed53879b684a9c56cdb53a1e8596e14efd84a631b02b5514151e678e32b6183496e8f29c6b1c47b5d91323))
(k 0x2371f0c2ab48f48d5e14e9148e2eff42c2cd068b8ef24517479625395a0ef47a46ff29d052c55f2b0a7879d66d83da0a57aee468b92642dde7b830d072323ceb08f61a4c30d2657a9e56d9))
(k 0x2468f29d2d24cbb2dceb304cb0546569cb0ca76da5a90bfcc9)))
(b 159
(b 91
(b 146
(k 0x9c8b2a18d648e3e58c64283518ea561a52d1ed692c5325fb045067290a22077adc657e8b896d35531dd070999cc8e3aff)
(b 137
(k 0x139879524194f2b3750b12396a7253a16cb15e216c347ca79c81ade6af4acc332e5b071178ea8294a9a2472b2bd532fc48d8653c1e72ff)
(k 0x43c538ae4395f1b42c96a8307096c3d698d8a7096d0e1ebb3ccb191a3e8582c646a783895912aec854d04cc8523a0aa6a6ce415aa797a2ea9a9a91a572d7fb74cb)))
(b 103
(b 182
(k 0x12b3fd17196f3042ab65aaf08fa0a72309b65d859b6ca7a687f9c4bb29eba0bb829b52136cc343c4ad6643a9e5add03da649396a567a996a69121072d53424d06c328cc2282f54e5214b4b14163ae3)
(b 168
(k 0x4268660b0d0752caf2eccb04854e812cc892bdbaff21e7fa831d)
(k 0xa70c3849b66ca332b47cc954d433cc30d26e30dd538bb0eb6cacc9712d6e8d25a99257a9c938d99636d5b2bccb4760e040cb54e379326db75fe08f65c749924dc6ad08388228a9add36a42b7)))
(k 0x2563ca16919fe81051c74ad71bd4b7534849668395e659fe38b241219eb8dea11d7fb8ca7648c93d61625a719fe579768ea145781856a678d35d4751f71bd48e857c75fe9e9e66eb264699)))
(b 167
(b 103
(b 141
(b 187
(k 0x8959a0d774c50f48cfd2dc46cfda6a4655c1461b6c959fa98a46105fea7)
(k 0xff85883a9cb338d5a75c844e882a0c20ce32b48cc2429b64ac85909934d2dcfd061a9aad408e23fe16838ad1847133e465b9fb5d))
(b 146
(k 0x309a4c9204f548447e66a19fe15b2b47cff1c4c34d0e21a4c2968ff414b1465798ec8c2ee9a37849c1656879624cbbc829e6a7a32928969bc6195962fd)
(b 137
(k 0x48425739484f74d45d071de85a9a42ce25795b5d02bebaf33dcb441de65894e82a1628b494e5314ad0b575ff1d)
(k 0x47d2b29d07096c7d055d92658967232bc133235d94e4092e0718da766b61c2c5757679a46958f34ac9959926ef))))
(b 146
(k 0x1d6825fa3b4d115113bc256ef2c4ffa6ce429b2b4e4c25193215a618eb24fd23a91abaf5)
(k 0x26218646579231d67290a0e9d216f532448cb34eabaef24620b1b2b4a748e9a83a220a7aea164264a7add)))
(b 146
(b 157
(k 0x48d3145d412c52512550646989fa83a2f1f0854090730d5a28b6f61646ff)
(b 121
(k 0x12315a3396241c7c7707765982f31123ba5611e49ccca32456956906ff)
(k 0x618eeff304b1494f348c9283bbfd1f23d5a30aff47d2b91923246729d0f3658b7c7d0591847b2c613049d4e4b18c9072454d30c24c8dfea9)))
(k 0x53c2d2b244f54cc47dea609d685c1caf09d94eadce52185a56419827abdc1dcf35994e8c9227a99282a3e1fca71063ba75052457723))))))),
(b 162
(b 141
(b 151
(b 91
(k 0x9f2ec2263a5d827d6e3f905852ac712265aa6a1acf047a24612dd0757996b914d989015063a2cb392e632b5)
(b 95
(k 0x852c4752d45920c1dcfe44864aacb52054e234ab47439aa68e9fc7559c2cbb11f849564789a0c9479b481539129f)
(b 111
(k 0x2154e2151947d392731741d01474ce0feabb3497ce54d404eb3114611a89578f235902419626592661867475190818ca3a855054f0b29a4795608d669fd0153926b7)
(k 0x2167daccb123c2165e9f2ed1acd00928f4bd5eb74494649906b9))))
(b 163
(b 111
(k 0xa4a5eaec45331334ed35515a50b2162d289274739389d1d59213aa719ccb5bcd44496e4ea9a8fa3a48ce42348957a0e45922444635397e8e870c44a74750747c53afd3b31)
(b 87
(b 110
(k 0x17eb78fa2e8da629d09d5ba4e9cbecab0f65fa3e85a624fc251d)
(k 0x8fc1d3a47b2c9119ccd28cbf2e416f0f474ee29b274c41566d4793ab742d099988fa752f83abc1b461424af41d5a3e99a488cea7))
(k 0xaa8d29d053cbd1acd32441ce14e51d1868a6d94e9120509)))
(b 121
(b 166
(k 0x3c93a45946b515e0cf692b49d1d54e849069905baad4e9120409aa2a74a7425323c99a9f)
(k 0x99334910cd49d328da72246228ba9d2d0815696a4e922658af2dcad3944c93a409229f3b8244f28f3ec9d2b411f1156a167d922992223a95a48ad54f0f))
(b 97
(b 166
(k 0x11159a2459aea262bb244892c9a61a6b74c4912b4bb88d14b50b33e97648896a8ab728c9144853c2cb75a98739)
(k 0x11b47d171315faab110cea22bf555132d4644c96614f195a986969cb3920444aea409a648b0a8893329cbb30ccb4b68a5a95b244b52aa5aadc4d6870b30c9693244b96730f))
(k 0xda8934c8e8b70a0dd50754d5af927e1e7099e0897dabcc333ca71a4564bb5395e5ca642830bba9f63d99eb2a3a9891d1d48b2660ea6ad67291)))))
(b 137
(b 151
(k 0xab2bcfb424cb42cf719cbf13e5c95e91234792c4d3204bb2cca716223cb330ca7246625d9064e5254650f41dde1b48d29c692ecc3858399dca72bcbb2cc39b0d3e99)
(b 157
(k 0x5fa3c2b427d3a97cd54957846d39495074066a97aa69d3ecb95f99a8926211b1712f77a3eb095b3513a98c355e99204217015366a9891a10b86accaf30d2f3bd32d3)
(b 163
(k 0x1cd8691274cd03d5694e4e93e05956b0c9f29d22bf0ef42cad4e9825c85266ac32249f29d2266c1c09f44acc7b9aa4a4799a2246126a9d1a55ad3)
(k 0xf345d0729a8b879a24cb30d0d2c5172fcbb244869e65f92240ab61e45d254d5de098b131f449329f20448ab4ef8389a8ca5da0eaf2fc4d61e5d917216838f272cd57e65a248120e8ea628ba46729d))))
(b 166
k0
(b 144
(b 151
(k 0x2bd665397e5888ea2e895a99e669833116a57a6265a323b98639a9a9116a61884a648d4bc91579824999607f93a2e8ead4c34bd333254f0b053994c31fc89204734c9829f)
(b 157
(k 0x33966893344353a978989b49d27d869908f334f211e59c5d1b4bd126188f2cc7f25e8ba16c34cafc579ca9299a97b246688ec3d2746d414355730d31569463f84054e672649d1fca32ce16b5)
(b 163
(k 0xbf0a730e2e9142481334226b29793e59b4c1a49147b244c5123299a14e6728c7f1cc938589a9d5092243d2449d4c55ab5)
(k 0xd3086d155e24ab369a74b51864f9625396a54d179ca441328f2d55e488ee6594672892a74992d566c9))))
(b 157
(k 0x9aacc8d29d2d23c8522531444cd0aac5e5a87a1a8da3e93a829882ce368fa1f751b66a99)
(k 0x10a9929c6d1e4858ad2cc492248baa7254d61e3bc1dc49225665794e4c95a92c3d1b30e5a9d3347d89aa4a9d234bf2bcfb4bcf98791ec9))))))
(b 154
(b 168
(b 137
(k 0x69a4a989229d11b4e932978992c4bb45cbf2e4ad3364af507d5999a489728496260c042749983a2e6caba6085ccc4c148859a749930da658c5426d225993e1317dacd252ecc33052f2e532e9)
(b 117
k0
(b 122
k0
(b 136
(k 0x16a48a2b393a44e4992d53a8a97286963093240a29f56739434b14e9728a992e50b9c95313e81fd669d24c9f28d7e58a86092a253ab37b835a6258a1d07435433dc59c9f2fe4a8ba1a58acd32f5)
(k 0x57bec814bcc317e1533e9dcbf59986a1a74cd)))))
(b 114
(k 0x1330f414047a26729d8c9326d9d2d9404cd244d307da65a67a9b25f88bbed0f48a128680d30945e727aa22d93dd0f4353ae5)
(k 0x74a2a6c96b1934d0d172414ad2dcdb304b91328696a64acd1e83cdc2869ba65ca829ee08f749ca4ea6445df681a02439ee91335056da0eb1)))
(b 158
(b 144
(b 175
(b 111
(k 0x29c45d356195eaba029fbd4934cc26755868ada6e7e48a6a7981fd0a99a6cad0999ed368595a2ca7682cb)
(k 0x10d579e65fa6436e1a4c9ca609da67a44d317e379623f83fa1cbf3cd662ce48ab4b3224f36590d1dc710ee8c8e256a02d33cc1ed6265a4479a255e9d))
(k 0x9b9fc7d6b01434db45d0b46c915054b464e51328b8f2669924099e20415b454e88ba9d86aba64cf2e4cd86a022368f966a494e92a3b01434c345c92a72a5a2e9fc2d6af5))
(b 137
(b 97
(k 0x10d069c5596ad3ccab23e79adc22a71245968b9e64c9b2b10699fe16588f67991ab322a79a1a4494e132b13b47d1e44da263eaf086c55171f5324d9e6bb)
(b 91
(k 0x358b2c33ed438ac2caf47d013b4b7304618ce839d29c8ba42932a714d8a9729c902809dab1)
(k 0xab7aae4ad364f334ce91314961658a3e5797614ec38a82ade68f977311197d977150399fd66618d25dc2dd299)))
(b 136
(b 157
(k 0x15b8ba9d3b07f2c56a44c6424a5ad2d1733cb93795a0ceb52e4ad0a79291a67ace760894e902b330cb92c44c54e5f986389264d962b53f898becc333c1ad668696298a8616235dbd3133ad55f0b)
(b 172
(b 168
(k 0x132b30fb499daaf30cc926cb118615dadc54992cc1439d99e2a855a95a0fe42ad59267a9c192769e6b33f986499365892e2cd5e9d)
(k 0x8a962af09dc362a0339fd475a93315a1ae68d842c64cf264c92b49d46cedada9c4556a4e95af3))
(k 0x57a74a5972e94ed2746c568851622c44542916a73cc895a97315)))
(k 0xad79adc65ad4fb52cbf2665aa0248a9cc313a8c82731f5794ea58fe5997e9d3ecc387a365d82867b5894e59a748130cbb3edea216a72c4ad3251f043d32b126d5e5fa965b98659a762ae5))))
(b 166
(b 136
(b 102
(b 91
(k 0x50e1a76ccd4726e86837ad5da55d6cb1147378f94fc7c56b6d3126e27aab224ad2ee3e6e9b62b4bb27cb13b5f32d)
(b 111
(k 0x2342766776aaa8522d438ac3d312743cab64d5414c5398590af5)
(k 0x85a74593e515037acccf4f9462990617e9d2147956a2a892760bb7ac2cad4b53a42992214c33262a09a6d2c5094bd15204c30b140986792b685a1a9b9065883496c6f8fa753e99)))
(b 114
(k 0x2456a6da24994244c5325a95a86bd427e3e85a62769395a89f4884c636594b48fce4f54442629f7aa8a6da8240c2d329d)
(k 0x17d5b0b09d7987ad2d3709d37b6d1b85acc0b13abd5320b3879dc28b0f4c8d22bae651a5ab1424894e9229f)))
(b 137
(k 0x10d29d0513abb2b42bd224f9964e880a75771f22a12256ab65799aa717e3e658246cb311414c89ca9d2297c552985bec132c12ecaf7482cab4e94e49f489da4d52d2445f96e569324e4895dd153af3)
(b 157
k0
(b 117
k0
(b 141
(b 156
(k 0x22a84abc8885dc55114b61e85a628ea751b027e7288a1e894e96a5d9d26699212d3dabccf21c0b31567a7c9748adc214895a887c55051f51d4453a5c88fd047d19c7b1844ea831d2825cba522cb)
(k 0x47c2467266adc8aa167ca5aa7))
(k 0x13a9f7992eb7096a02ad334998fa1a5aa9cbf2bcc3))))))
(b 178
(b 144
(b 118
(k 0x26c4354ea284dc5c7f1cd530e5308ff0d7a90e969e6993743ce5a80a2e8688ca16594e5614947f3951132d013052d8aa4452cc14262a8790a4c410e859a93a51c2c8f2b5eab5)
(k 0x244c90e258a74814249f057578e6799ca13b0f405a61538095c8148ab4c108a95a48d0c8b23cae42c7123c9143a02274852448f4054eb5))
(b 156
(b 110
(k 0x2650ae532425a6da65456c9965a84cac4ad14c5923cbb272892d61e5b8449328eb762a9d)
(k 0x1397d96e91224c136c113452d49999a2a1331136c452050e9d04ece50e87a3a4f84ec3d154bb2c5a84895a2ca1b0f4e843d7691122ad1439ca64ab72982c3))
(b 148
(k 0xa75ab4cbb2fc9b324af)
(b 160
(b 141
(k 0xdb1ca5f9065888aa74996d99ab343c8a896c554123d2215a85a24c9334b559a9c2662a12f0f2648ca5aa08faa748a1205967a44b5454bf1638aa653abb)
(k 0xb1275ca5bd4cbf5998624576d313a0c972ac51505ace50f4e9322fc2d66489060c348b9501232489321224cce5ca9d5d8112e542a5a1a499226729d25a61a441a50a3c96b1540472b254ed9))
(b 168
(k 0x43a668fa747342501454266db8a96a84a1e808ad214b52653ac328cc9192729b680835c24db0e21ca19ce5322c9450cca7405125a90f4249b71084a66723c96b3d13935a6e53a3284a053ab3)
(k 0xe51436491280ab661a2a5a922a726c14e919ca5a5c96a286ad94e99ce51f4ea02bb))))))
(k 0x9d27eb3ad54b3b45aba55340407957b4d3a5c81a6b2915694126d5d5ed3f23c911015691685d4d1d5ac3c568c934d6a8ab9c69bed03))))))⟩,
⟨(b 106
(b 111
(b 132
(b 131
(k 0x46c4d0b3fd2b22cfb03aa7c4d3d66286a8c61116ad177aaa167f91a21c692360a85)
(k 0x2b5334d50d042a2d3989a6a7f8fa86a34215f63799a3ea52518c28481c66b1342c7d78d24257553fde28a895c84f55687527d352b4b91a48d1860b11))
(b 142
(b 85
(k 0x8bbfd051774bda64dc4cb311a4d9670b)
(k 0x34d21424b7398d38a90534cb342d499c859ab5ea7910b59a0a4a56943555424335fecf414e633dea89868ced0b8a9543fd9e1271369a0a85885ab53642d6661))
(k 0x959ae24cb326e1689c250539cd3173435136ca2af532cff)))
(b 99
(b 132
(b 201
(k 0x14469235354a410b251ca123491288bec10a7f446124d4bf2346989bc44ad091fd3e5f8bf348c21c8309a51ac7)
(k 0xab87923418e8d1e66a44a135f9683cb1c8942622231117d9e238830a358e6782fc972d428e51521a9a846b1c754da1213eb8a14971565a49d39574ad434638f3352de228accd0b))
(b 137
(k 0x97c149a9da84cac5f878c2521838bf7d9090f65fbed66ff0d20f6795366a225f626b0723c8d089838c63e936857883cc1c9b14a85484492355a1373f114572349f14f7f89fc1cd65bafd6713)
(b 142
(b 175
(k 0x11757d3b345132c5034bd11)
(b 85
(k 0x29a7a99c5d3f414b122e4da9246c4d2f40c2426b59a0b0b)
(b 67
(k 0x3ed5d41424b4f7d8c599a5e4be7a82e04cf0c58ba7e92a1a81a5e85d44a7a16217093154642e5e9fa072115f31e2e92a268289ec2475415553167e424d11d5253154697a0739)
(k 0x1467d047becc651a665540d2f0d28498a0694691284b1cb3276cf2a86928c751dcf2979cc89abe8596297a5c56966b7))))
(k 0x44c7d9667682fd6eb33edb267c252339cb10bf4ad665199e5895a4da267db94c732cff))))
(b 119
(k 0x1fe564996e96a0a91a1ad92147db94cb3fc1a68f42cb128df625d8e8a834d9a3cd75153d55a679171fd0b08f89b4d0adf)
(b 123
(b 87
(k 0x1214dacc71214d51a5350d3050d54dbc4fd1056fb02938fb5453d31d0530a0e3fd052ed1342cc7429cea5)
(b 105
(k 0x6d2141b733698c684936388da49047a6cff11ca530a0e4f90e1ea9b2c46b3fc8f429a4242514449b1a4e651962978e220eff4849b6d9ce27af518c19d3e7ea6d231c52d33daa79)
(k 0x3fa0e388c3094d49b1a40db3e8847f354929a83fa3cd25ba146a99e4b9663547f3d4b7479e2791256d9ca4acdb4cd3d31e12a5)))
(b 131
(b 105
(b 87
(k 0x1b7134152b0bb229ce5fbfd0b1056aa26859b417f3389a427d8f663a16117331ac9723d5548daa85)
(k 0x1aa8f1c46a8b4c341fe85998caa8c950b30924308ea2347b196aa49444e2a2b2659291ea4a15b669))
(k 0xdb414bb0ff659668942cc7))
(b 87
(k 0x16685125154d42fcdb1e62a3e845566211c4c21672b36d0aa51664791a95a6a348617fab47a9fe429b21117fafdaa82a162129b4153123cff08d7fa6a9891e44cfad55c8aaf1)
(k 0x31cfb4a50b454b12fc2aa8d4ad16c7ac63484cd1ad523d7e7b888c4cb326db6ad)))))))
(b 100
(b 111
(b 142
(b 67
(k 0x1fe7f26d1541426e1a33e1619f1742dfe7eacc4a6167f9474565e0fb817ea0a0b99cc4d0b3fd0d4145465662a721ca859ec128e495294565666a7282b4c2bed74de1a2672b41616eb)
(b 85
(k 0x59a53494ed0507582a5e7eb4ccf0faeb)
(b 61
(k 0x5452908959a0a6999eaa88bb3d0b4a50560a13393ac284ba6090266875c24c14a4fa448c14eceb829cc45d2b459a6829669d93685c5442d0d6799a8a8e2f5)
(k 0x4f9f4750229d60a66867b04eb34d291f45358269c14cd1ea921a74b4564222e828dec11349b34d0b1f5095267222a9ca8e8b335ea79))))
(b 132
(b 118
(k 0x94a2a69a2c852527d12688916a4936508fa126791f5832b3ac1867e21a611f5a64d8f227e931f58305)
(k 0x45a924ad82759a63bac691b9c75b5c6f2146107d3d4618883e9e4e74950b4ad0d698797598287))
(k 0x4cdeb132ce9183e8c28b9dd4f0c32b2fccd7f9624db5d0908a9fd252151384a0a0892bacc20b3768cbc6f047984ea3c8fa85b3cbf6088f2c40c28323dae5997292cac857583c5670b51d152fdead9)))
(b 119
(b 116
(k 0x609b2509368496f133fce5)
(b 123
(k 0x30a22ad4347918c553acfd41c9b)
(b 165
(k 0x10ad311e11ea56090a5888f759a2d9)
(k 0x2861660b641bec189850a6cd36a98e7f86994ac1354ff9ca2c182fd6f9a6429fe4d9d67285cb7cd526c7f224272a53c8da50b05160d123d82d930c08789b44890ee63a94b960a226995a75b7cc32b))))
(b 99
(b 79
(k 0x959f5befd36c5f10d4550533c854e5be83a1c3f51535c7b6fa6c4d4df8599e45a0a3e9ca6bb4442d6e3d99e5890536d6656936758829d667954fd60b6414dfe6da16729b2bf)
(b 61
(k 0x30dfad5092ae5094d9f6305a2678b9434379829b3462a82b7c212df3957212b8a9bd0542582d90ff499ca859a2bf)
(b 85
(k 0x1251be5f99e619ab3509b0c8726da1236d7e44c846f9165fbf42256e92a126a9be7d)
(b 73
(k 0x82b7c591d4bf166db3943ed6ea49fa3e902569e289095c85be6ba0e689fa5fc54d516e4d8ae759ae7e97f09)
(k 0x849cdfa4d8fb25524bf5a515043b7e1aa48fa7e97e6da0f511b2292b32fd71576120c9128ace424a5d7d9729e95a63a9a948b21732b2fe2a3ecad31d158499f21)))))
(b 123
(k 0x12421e6a84ab4b12ccbf1be8d18e1fefb31e121c9cea5043c34db2fd5a698fa589661ab0d2fd72729e43c5a65297e89)
(b 131
(b 117
(k 0x12438a1aa2895a7252924771647d42e4aaa9846d1daa29aa7da268290b4362aaa9e499a26498938298e131594ce95b9de207b393c5050497d9e2829564a89)
(k 0x85c5cc273824a4b0b6db0c3e90536cee41adcc720a1aa8523cd136d6e45a565f98ead))
(k 0xd902ccad4a569d622a772dcad4499e6097e364bf3047d18e3e8c130cfb31e56569625ba2a0eeb33fcc1455b63457ea533cf2e5))))))
(b 112
(b 105
(b 131
(b 67
(k 0x48ebad52f288a42a4a5b1342cd1034b7e66459270d0896f8d25fbfc3563690b0e292f19681cd1e68ccd053dc976f823e466f9eed544cff346a21232fb54ff45cbf345f725)
(k 0x6966a3c8b2243551f0542c2aabb2349723cff6a9a20e7332fcaa89accd5537cb27db6cf72262622a92b6e1613323db6266876aa167d9646daaa929a47da2498aaa479a244ad60a85))
(b 111
(k 0x266871dc5323cf26c92955d0a8d41ceb)
(k 0xd90db469ee4594a79224f1083599be82889acdb2414df03cc4e6a9296634b6da27e9aa08f23586d5344859b2b31b57ea108d9991144d0b3fcb35f92e7ea0ecd)))
(b 99
(b 85
(k 0x227074b51b45426adb4548b4b60e5aa366fc141aab5469a23f9d6fb06cb6e1689a0e0e74f689fa3450b5fa06b3)
(b 110
(k 0x29f173f507364495a2858da6f8db1f4474dc8f3fd133c9cc7fa1642d1336828e4785a0d1323cd13cafd03)
(k 0x226db113689b25a8c297c14d537d15089c44eb689aa5a9fafb0fb5f96a3f9a217f152d4fd609d68f)))
(b 101
(k 0x5a9e4fb3fcc539442da67f885c1c37e165d96a44b4cfb4b4c5829ca85042bb5b67b81dc836da15a64497e409feb3)
(k 0x1b26292e728f6789f666ac4095aa7898a18a6d0c5829e51e13b3cad59e1332260a85a52d3454cf429669f))))
(b 118
(b 99
(b 132
(k 0x83455729ea523891e611e4f1214873ec459f6b51f442a2a25a5523c85789d60a4c9dff1b4fd1542d13445f6bf)
(b 142
(k 0x20a45b1ccf0fb689664d95a638b3398b326cb5485118a9e4116cf6895a8292626c933ad3f3f48d2b47d639152d51e4189b10b41cac8f414ff5998421683599fa319a275a5e818a6106c74153685)
(k 0x10d11e63926849672b2fd05214eb0e65fa1249c2c5a8fa499f61cc855f916ff)))
(b 111
(k 0x105429cc479ae931ece72fc5302357e676a96603cc46aad537c53304b323e0a9f0b3959164281ef3f22e26d57883aa14d7184e73060a9b0b345a0a2993675810afb45bac7127c9b445aa739eaad)
(b 119
(k 0x429f50526cf133c3c53675a1a6fab4e5)
(k 0x1212fc81304b9061639f64acfb45427f2b6bb1cad3dcbf344f2a533c042d3e4b051c4df5149339cfb31c37c711850a4999660c541dc717d8f659a2e8a9827398e7952b4cf1))))
(b 136
(b 85
(k 0x81976d134d05454bf125829d66f9ca44ab4f1044a95f6b933cb1059c4d2b23c895f9ca759bea10b175a167a9bec529224abb759da6891e7aa26162b342c85a6ccf2b513345beb5)
(b 94
(k 0x2edf659a94b92b43ba2e5f962499ce5cb14f110533d13224ad42d724d8aa47830c55825888f3ad1342d7e030afe568f2c566a1)
(k 0x3eca524d0518a82a6cf127cbb0d16296a4f97e0815a9ca469a6615dab4295825c9a614cbb44c9b5a9e2b3)))
(b 108
(k 0x314cd414db)
(k 0x314fb23c3358e478d1414cf3ec7723cfd509120d2cd41536b934cd509b32d423ad8a449b60694db1d1721d9a44da6ad0cd4d83c99aa509b95a6eafa84893981ca944de1a1861665abea1419a6b3))))))),
(b 151
(b 168
(b 175
(b 131
(k 0x15e774849b4c4c10934a8ee9ea6254982c3051d04ee3490a49a629d)
(b 215
(k 0xa136a5e115595053a5ab04b1534b90da137a0ac5c611a451b586284695054d4e96a9b09d4d94258a6224cc3184b5234cf1365098e34a7716464a1504ba1a582a9)
(k 0x50a6c276829ea5eacac2a698ec12c493)))
(b 195
(b 152
(k 0x4d946589262fc252b31c4fe669aaa64b96ea0c6416f414292e9998e51c852f)
(k 0x50411542a7a5657a2eb324c6933c95a42428e23fa1293a3212122a8493464b51c49126466a15014dd952f0b5a6d4790a3297824e831b4ad2f8499f490f64fa82d3))
(b 190
(k 0x16752e2ea6902a4c3414767b796a40a965765f19292599d721141499664194667833aa42630393a32a7a7eaea6ca3b282a67f4127c9f9265a94621a6ccf1de9227e9b3452b484a375a5f09)
(k 0xb32bc6b25c77256a0a6252e424da9287a4e97a6b510499471b4c52f8489b24d4b146a4a5e46a629734cb314269a9259ade4260d1d19))))
(b 162
(b 185
(k 0x12790d352f4ad0d405614644653e57a02b09473b03dc3e5e49829ac32f4f986d322e87a568cac2b3202939034bc9d8d9274be322d45328cb123e1ea9)
(k 0x25f0943c579672112b45e1a638406768d909a751464212934350393a420a94f927194865f330af87a0212745d26a92ce1347))
(b 171
(b 96
(b 190
(k 0x22f6f53c5aa130308d3095234cfc596626ca7e7ba5291a76a0a2e93)
(k 0x15b28d171a436aca8ba8266a1280952a114f93a46958a9879ee8babc1033daea828baae87867022ca47a8fa7a4c4a5522a53f3da2e2a502c7))
(b 120
(k 0x132eb274c1254af13a8aa3299aa4a3)
(b 108
(k 0x30411e8da78ee065a4a355e091a7a56eb2a5af290ce0759ba5693b5c6914f29a4dd6599833d)
(k 0x2a4b31eceb0a96ba2ea34cc80a8250a92999ae4f5d612930b5d52166833ac5343c20552a395a3caf24c3655e8da7e938a1a76b5c9d3f46d2628e66d1))))
(b 167
(k 0x5fe87274bc29f1b48d62688d197cf51731c638abcad275fd262994668a5f33)
(k 0x16ab1b298e9dc9c63a2b0f45d374f42a6965aaea639a29792730d2f8a97224d4b28d3f4be66908266f775a928f093bddd69fa5e59a067afd)))))
(b 123
(b 171
(b 190
(k 0x13e478ee578c92d4574853703085b5d6663861484b51fced4da0c2a6563b95e7fa16639225dcf52a536a3)
(b 195
(k 0xc725a5b946244994d4cf5798cb50c7579465a891285627f11e1ea91285625b99263bac4c9425895eb304ca849f1ecc7bb9021ea797b850502c99a83d1846d25cf5348ce9b)
(k 0x85a8cff38cb5244b721e7fa16af0a3409424891a18e6326c832c4a34c88328d6b51)))
(b 167
(b 121
(k 0x26cc73ec4bcd67d98e98c2c832c4ed3fc29303444eb4be16959fe89ccc162eb859ca88a26089284ba4c9028bda5373d)
(b 111
(k 0x95a6cb135d17404f54844c55275966519630b166ff)
(k 0x4f53342cf527c85c842a5fea49366385250a54da5014b4434bd0f28e5656d274cc89a66a910b9fa6696a14b19a92742c9726e427aabca29362996296a424fa1ee3)))
(b 191
(k 0x1230b22e729fe67936859135ac04c93dd0343c26e0220733245fe0b559cf49185c8490a66858ad9630b3fca35aa1f19)
(b 163
(k 0x23c91899367fc5d313b50b047d94972146957844bd53646c844be267fa2eb5)
(k 0x1531711399aa3115142bc9b4c89ec46aa0d30f2368b2104bbec9b8b88bbb47dc4ccf2a443e2e97bfd5e25e58c4dc681cb4b5)))))
(b 158
(b 171
(b 120
(k 0x2ae932748f21eaf3ac18757878c6b29d621a6c83)
(b 108
(k 0x216a7a9693216a7abd370b5a5a42d71112652e9d8c14fdea5b82d6de8123dd659cf44d9828790f19c7b9d96715)
(b 96
(k 0x15f3f2a50f0a92d67e9312baea6e8ba073d10f24d4fa1a568bc5415d0b40db2aba6e2d4a91da5a91e54a4e7f33)
(k 0x14cb34cc2d4630ac4b14ede498b518caf24e7e6c9d608754b5d332cc4192e5ba866e8f43c770f65792634ca94cc9325d06759670b))))
(b 168
(b 175
(k 0xb50ee4da2e95b04af38d350b75a95e718fe9096608ab5274b13b4e34ad37650c72bcf66c99295a668b87743c9b40c832c4d254d4d4a5455451751d334c51a43cb16bc4426e8626d820b522a6e62d3)
(k 0x9ec8511514242af26ce32c6225496660992e5))
(b 131
k0
(b 147
(k 0xaf9fc444ace3445268ca42c740d372448a95e71a228cac48314f8b96243d219b893a4e569b)
(k 0x10f31cb112758d3d3345c29f334da225796629f3b5949d305632b11e878939b34f3ed215882a69e7d973654ee5663c6501)))))
(b 172
(b 175
(b 168
(k 0x4ac26aafbca6226d852430d44c594c68260b4c97aa65e56d90ab62bac33249b95a622c295d44a9cd52951531719a711)
(b 174
(k 0x9b0a0a6e86d34d4e34ac436824d9c6a692269cb52f)
(b 186
(k 0xf69b50ce535ccf4bcc1584a92cca7ac2a68ed589094d98f2d07b4dc44d3)
(k 0x3b47eaa6a6a6a63a2f4f34d2f445614c4639ca76a32479a60f62767b49a6b0d4da234338c4a4917696aa6ac29aa3267a5e90992699c737))))
(b 171
(b 185
(k 0x14dae926b5554858a4c2d4d579ae8b9fe63c9c9a9329705342d6a62932c4b241ed368593247a2671a5a26d5742ce3ae80d773579ff69276eaa9)
(k 0x8f28d2b2cc9742c194c28598e4d84c9854d2d64e2659351))
(b 167
(k 0x23c95890d0d2b85a9efb1dcc726c4b58e4bc9b3ace349d3189a424bc9b4fce34c6168b9cb47)
(k 0x28eaf94a6aff4c52b26d131f6153293ec9108590b4d2b7f98e7193689cb4ed2524895d4b5194453509dbed0b446bb212a55e28a88c2dc63ed92e5))))
(b 95
(b 171
(b 186
(k 0xeb46c30a2a8da545952dc299e99a82948576530b9b8499626d3ad1b28ea38910b8a841d0d3f55d452c4a31e93355e6ea92ca93aa246a16a9a2e75c4441a9e45d4b504975183da6d4f44526ed)
(b 153
(k 0xb1939dd3d4dc5462eaba5a8aa669d8fe59d3c24e4e8ba7e639469b)
(k 0x1190c793a268b90399daca0a53373d4c4a66b99fe8ba2751103bfa6e41a9e899fe999268c98e54881abcc74cc931278aaa5374306d9e8cb11)))
(b 167
(b 153
(k 0x1654da8a889a4969374909b8aad44ae828893e59a5ec9)
(b 218
(k 0x68ac64dc64a951c1374749a5e58c4c68bfc3ad366496a599530b)
(k 0x32502eb147939ea8c90b8aa6d2d3fc465a296a468ba5e446167f84da6a9ec4c4dc2cc728c51bfcb5a389ec456950d152cca93fd454b6563d)))
(b 175
(k 0xed58ce54ec2332d68c0c9b445473d44bda6609371311776a5e8ccac519c658a5e549665a9826494b2a5a6565294dd214f535544ed17da8c46562a49b18cc12ccb50be4d922609da5aa8e8f0b)
(k 0x15545cfb40d374ac90a8a28f210f67a9bb0a95c2c889a6aa8d37f9368da2e7da8e95cb4ed2569aa169489b346322bb3d3d4e3525554aced0f64d52b554d24fd46221feed1db0b4bd3b14785c4642e5))))
(b 108
k0
(b 67
(b 175
(b 100
(k 0xb50c0cb5da8ca36a8bf52f4853b34c2befd3b66ea7a768dc3511097a975d51d538896169a1a1db21436ca6796b0b)
(k 0x11f0d26cb92ccfb34c3448f34ca64bcbc29ea1439363da664b8b534d6663a0caeb029da5a908a6c9dfa698a7d352d46e1a11ea97d8ed485652d4a934e1693))
(b 167
(b 153
(k 0xa32fe93a7e9b28f453f4cf4bd3b0939f90627b5d3f5472d)
(b 75
(k 0xc0d250d18186a92bcac2fd27a86ac32d4449e822aa47533cb9c0815d46a12548f26c5a9a24da5a88aaa86a329320caa0cfa4d350b5d)
(k 0x1494f54f27f2d4bc99a5a889b2759215152d4cd4655d4951d1128d81b79474852d3aebe0a3906a9a2d95571777dd2486cb4eba784468e54d765e57)))
(k 0x59616a2d755132b213255534c1fac58c9da88cb424276cceba223513b4a3536aa96840ab4206baa353e8a544103373ae9aa32b4af274ed26c4d9d676a4d6a227654b45054d99d15530d)))
(b 100
(b 175
(k 0x77364fb20c9b4eca39369dd3cd731d11326c4afe72ac21fa9b76a23170c147cbc468451ed2f88871a349d4bcb5b299f0b)
(k 0x88b95093f48738cd32d4c107769a2235dd70d31c3ba2e858772e536439a6499ae63a5c3ca16389fe638fe4d815626869368f20cc73fcae43582a9))
(b 92
(b 160
(k 0x3b50b17c7723cc7)
(k 0x4bc26e2e9794d1913f4bca1455a2419367b3fc5093654a3c234eb6893671ccc426de11aa12a62ea78e39f9d6c709b31e027f88f26c571ecfd4bccf3acc73fe12212d12d49b2a61747))
(k 0xa68aabc9d2a49723d3f10b26e8e2134147a1a6b88d26d8e59831cfe3babcb3274a915e9ba798c599364893a1174ddbd2f3ecc72762a26d2931d153ed5283))))))))))⟩⟩⟩,
⟨⟨⟨(b 157
k0
(b 190
(b 163
(b 144
(b 122
(b 111
(k 0x3fc0f2bc9b5549d0738d9064994e4daab6f04a908479a53a40a6aaad64888e6939ce75034d4d4e49aaa9aa3a40936c9)
(k 0x1ce43351b461204fd2244f4d247b242763a2ca6a08f37a563da7442dba95aab2144b4c4b5fa4e9924990247896c365e4c51142eb2256af5cca723c9b43444c2e42a9))
(b 162
(k 0x4e845984791d444b249d5a9caa712f6f97e8f0c9478923c93a41cc944824a5b21275520a9348c2932448d1ed6aaf10d3c861274754d56a838811ec732bd52c3)
(k 0x49972549467392e6f19d0706141d6aa71dc3095272a5614ea91cceb274e52fcdec313a72839ad50f3f4d326d11434e70615ac5dbe64a3c6d9868381a56b0787a3664a5aaf)))
(b 162
(b 131
(b 111
(k 0xa711e53926612bc7519653a74bb)
(k 0x1dd12cb23c4491d59551434695555d51511b3a629a90f4d4a9556b29d14f8ea92928772a54521725435b6546ab2f0f74e8b211ecb24c8d1ec832bd525dd494c5255551321))
(b 141
(k 0x2b3273c99335445550bfbba5e93c256511d48d4d4257733a565f88e9857622c9d2fe6ab509f5384fc2656116bb2bc9f23db613b354be1ea9)
(k 0x87a42a90c323cf28493abf37c26a69729be5491283a44a52a697a5687ad4c9)))
(k 0x86b6c8f4c4dd0bb4360e7780fd5ad561a8f56c9f32cef6f9d73712d36dce77a1222e9ec350921e8b8e68f39d216f9d72b1de152a704d984ef35a56989bccb27dbe579770b)))
(b 103
(b 171
(b 181
(k 0x65b850316548d4e8c9970742cf32dc70839b2c9f2ecb716a648d2a773bfce54242ed3a5b996ef)
(b 187
(k 0x81b25bf4b41c81a0e799c2c30957f9fa819c32f1bb091968188f29ccb27dfe799de5d87fb7d86e7)
(b 205
(k 0x95ca5be8f3650f0d27399687a16819b27995e5dad507030b7e2e729fe65b0c3fd3e6197647996579261c2f73ccff3d8f33dcff41cd29d037b9d3a879be2751649a2ee3)
(b 121
(k 0x27c4ad036f9de8f07eb7d2653ad416973b7dfe81a0f2f1c281a0e77840a7caf24c8f7f9e69d1bb09)
(b 97
(k 0x839de7b3fc9927c81143839be5d9e6478f77794e69)
(b 217
(k 0x1a5beb530d074bc102455aa1e57a0eff0695abbcf30f795aaa11edf7f9c25da0e799bae31bf09)
(k 0x71b9c994bd653954d424dd1195047224834b7ccb308e330dca16adf39c9912e046f8ae359fe849265396e6d)))))))
(b 167
(k 0x1ed5e34bbd0f0f33fe0edd0939599a87979799ba839fee3095d15ca38aeab499a968fd3752b38dfedf)
(b 147
(k 0x7ec3d433acef0df7ea8690c2cf307eb0e1ee12567989bc3cf3385fa90a3c25f2d87871a5f0f46e4a7784eb4cdd889e63f63a15d85b4e42ff)
(b 131
(b 162
(k 0x485965322c830816daecb724cdf034a7d3a20c8b1bd6a0cf254b4531bd022ba9c6fa3295895b7e36579c6779553be420cee31ce3a919e68f)
(k 0x40a9c83374bb0a76f9770b176f3075b2cf38ca3c29e0e3f5967191ee1))
(k 0xc28f73bfc10753b9dfe799d67bb84d9047b25be579de79a0e4f8c937dc6cd)))))
(b 121
(b 147
(k 0x2c2e39aa5b0f45d3d46c113617f9b31d12f40a6b0d3bc534f24484d6167eb7d0266c848590d77996879c625edf40c5c65e94a6b0f4751b7fc94102ef95866c9dfe4da1653912819d679a1f09)
(b 131
(b 162
(b 183
(k 0xe7114752252f43c488ea44e0430ca4225ce87d541bd3230a5e878d28e9ee2b93747567484df3bd2f42cee9d)
(k 0x58414ecd275331d1c45914e4ec3449a4211ecd275078e9fa2c9de87913551268e8d24e91298a5a0694cd850d889fa94d14242591c5beaa91335))
(k 0x53bdc991376fbbd070275ee4c9dc66a7dbf0b08f4351b43d116f95e65a16e13cce3))
(b 123
(k 0x879dc75718b629946398ce3796e7793e53bfc1df2b40d0986a1621a934ad5338c57049cbd5386a4a2b9c634a128f25e23ce6849c69f7fb7ceb3cd07)
(k 0x8f40b7c8386ea05117fa4a849e66cc747f8ab1141665e990774d926554451851e45a05be579b30d))))
(b 181
(b 147
(k 0x5fbbcf72127f99a42d09349128524a1a8d67e91e719d6799c2869329110b7b91e8684bd165bb7dfe799c279)
(b 131
(b 91
(k 0x4abfc5923c1fe596fcd409d53b9dfe859df25264bb)
(k 0x1073841c2b56fa4b0b4b4fd2aa448929688936d5592bfc19677b9d038690d3860e1330d3861612aa6932694d45565a9aa2423dceb50a74adce7bc95fe9d))
(b 123
(k 0x10d3cc1d5e5391e84b6c0ee47bfd0b5a82dcdef702dc356aff4894a84b7ce3)
(k 0x8ebfd5d4f4314947f86f9cc6f1dc7b5361a9ea2284a7408145b7ccb3bc9d869ba6ca6a9e9e429dfe83837dc28b5049d869de9aa4a91))))
(b 187
(k 0x7fb7ce121430d0d819c2264bb799d610d5da45de21adf3ccaf2fdfee526247a06799c20bf739328f43d072adfe17544a4aff3cd0342865b9ce140c13ee7449322fd4e70a1e57bfcf34eb4d09)
(k 0x1e67fc751102ccdd32164d23d834b7e9a88c35250ff87a1a84871bfd093cd1d364e134b9414ef742e1a709e615ee18390f494cb46d19444bf4749f1618ea229ac1c8f3bdfed3))))))
(b 163
(b 162
(b 111
(k 0x20e64a247508ba4d4e57986612741865eb491a9093adf)
(b 131
(k 0x4d41855697be52127425edb40922468ca90aa41bc775796f5397691956338c91855319d23479be89)
(k 0x10d6195e66a427919290a24df294810299a8f26682568b9cd869789ab0e0edb485f292a44275214bd5e6f9028b992a9)))
(b 144
(k 0x112f772abc932564991e4e9ee65ad4e7)
(k 0x11ed937ce71deb49ce10795aa53a7b830ad4a9335be9688bbe5b70d1b621a613352b13b1736cb16fa0e7795f0b1523b9fa48a2e4d97e152c357a4249992e5)))
(b 103
(b 181
(b 162
(k 0x107081aa9c67ba3abea5a4ec34892d487a4632c9f2de0e6681ba0f552dccd46d0f2454ed30409baa727c40b0e1ea19eee5)
(k 0x409a6dd474cd3cc799de47a56aaa867c9eee503dcf6af6c9de83895c1ce37382054f0738dbb0d))
(b 187
(k 0x1fa7cb7d0f186f32868ca6e79c1cef06ea9e0e4c99a8ba0679a1e77c3429c7397848a9cc943cdd3cd234751e21adf6193aff)
(b 205
(k 0x7fc2d0d47434dfe6ca161b6dd3fcf7264cd7c9e68ec6c475a6618c386b9c57525729ba3dcdf4ace34de1a1c7250d32f9cb4d475373745336dff0f1ce8e9f2a099a57a6aae9ba39c61b755d2be1b07)
(b 199
(k 0x73c650b3f4f737cef1be799ee77b94739be85a0ef90669cac96f9b6429ba5aa3a4e864a36df2152708153c3c475c605b97a9d2347b9da6ff)
(k 0x8da3da6ff3cc7fad2f937432cef375ce87895a44ef08f7fc3dbf0d10f7f9de7b9c6e5)))))
(b 121
(b 123
(k 0x614795ee727dfed31257292673a0ee3090c35ee73a4a8191e08f86b9df229d534bc8b15cb38a69f0f230a5a2ead21e481908308728148a3dfedf)
(b 147
(k 0xaa846d1e77a06859eedf32c9f409e489584029d46a6e329d03879ee25e39224792fcf777c94f9)
(b 131
(k 0x23686a1687a0725048b9cc2f941c2570d2048f6f9c6799c257847b7c9319ca724423c8a811c5fe99073856229289090345244ef43dfe89)
(k 0x1e70f3fc6c8450937b91e8791670a05be57c3422291495be719fe83be52d))))
(b 181
(b 79
(k 0x50448824682df4b5025ba22f95349d224db10faa90b37517091938e6c096eff40817ec37fc3d0d3de9a7c8ef574dd1be1e8e65bbfe22e507fc34e5579ee5396e0ae911cc7b27c9b2d5becd)
(b 91
(k 0x504445c26eb4d1d534950f7868ef3fe2218912a292ae50135beff29c8f395329ab3420f418e9a6669c67ba22728a73dc8594e479fe95a0409a81a08f6cd445bef9)
(k 0x112af2042eaff22a6a72a9a4aa1ad306570ad4255f23e416eff254bb23c8a70a254d69850dfe85a9ad308f29da68e9967ba056a0a2f91259a85)))
(k 0x3fcb5117839de928df205075ecaf23ccb3bdfed33dc1df0d3fd322649d214f24488f24409583afccb3bd129d20535435a61fe992159a053b760e81a2e9199a474df7fa45f32d))))))),
(b 147
(b 141
(b 146
(k 0x22c99184286872c532ada3e8786121cc395bec47a5611a8f1ec6730d33879162470f1ad434cd32f3)
(k 0x40c2751b4ad764ad86f329c4792653857cac1a54e3d91e79a720f6611ac8f4caecb147e4611ab12ed3930d2b08da79764c8d295986a78dbec23cf94be1e8b95659a364c8a72c443e4655a3e06df))
(b 71
(b 90
(k 0xd9959c2c340c26e1a959f2df1769ba4286a869189d30656b0bbc5697684a563085853295aed1f7d9960d62bd9d2b21c6116745c8df270b8c1ac5743d530ae30c8ccb71986193614e666f3)
(b 105
(b 146
(k 0x47e3684a6d43083a39f27da12bb0a0c35437b93287a56f3099578de4bac432d4324dee87a12e1)
(k 0xe1619de9b45c3de3ea1a128184ad86f770abc29dbec91235d8fb42d868f962d9061cac677093e4b976f3))
(k 0x1e6c323a959eebb36ca719c439726f9823393e4b94e06f20db2a73cce30e1539c6959e677a6d8614e246fb46d8635a6677b649d21a7d9ee8787ba674735b8d7699)))
(b 106
(b 95
(k 0x4a882611949329c6b11d358ca3c9264694f2106b3d86a468ca91)
(k 0x8e9bca715c8d1c4589ec112e3378f7498f2318e14f83dde6e319661b85093d87b9c3214351aad04853af770a16b312b30861bed036d94e3cdc28f))
(b 113
(k 0x3ce1e8f7190e6d9ee4cd741e6c32edb24790f3dcf9265c63da4413337719e6959ef0d)
(b 85
(k 0x213193cc9b0bb4cb8d3108f599c643936799541670b30db24d9967b8bb2652b3ccc347ce171c847d9ee6d86f23cbb29c72708a72ed3291)
(k 0x42d8647891aedde4fb64c907b5d91e58b8c8d04cbbca723db2265c664c5ccb2166f89b779c2659ee8b8175bead6484da648f385c693))))))
(b 171
(b 142
(b 148
(k 0x12b07b959c24f94ec347d1b2dccb080cbe567495a25670a7ebfc8d867196e8f)
(b 141
(k 0x14d59a3495274c926d2f2c5232442354e8d8613f5c24a9f2282e98593ac32ac95b8c48e0a48956959f230a5a3852b46dfa8f)
(k 0x33a547b2c49d11b4d8a726d9e4f8e23db04b732c0c31a9e536489ea5b962ad10f56a2e53a86588ca709432c4c145d36097bf58317274cb959f28f069478e63892212347cac3d91e9b245865596e93)))
(b 112
k0
(b 146
(b 122
(k 0x28c2670f5da363f6568f3dc953cce12c40614d9ec951148d5791e1c5724cd260c222a6c8f384b13d423cc27ad54710f74d9c27991e82a74d2ad)
(k 0x9939c3e51e5d95ab930c4ae1e419728f887c8d1e7b9c293048cd2bb4c99e4d857962799ecbb56877d1c9b62cf339d1e9d))
(b 144
(k 0x46c578af414cf2641a4e791a3d861eeaf59a744e846b746927c792bd864391e59a9c931664cc1ed5e798e69d234910911ec8d579e6c35692b4cd1b3cd1ecb)
(k 0xaf7abdc8f09b1ec1a5e685a56991c586266ef47b042169961845e3657bdd9e5d94659a0e47a9c25683b0ccf43d0b40d4edd274cb)))))
(b 163
(b 144
(k 0x1a6429d6594ead41cdf424a30959bb07849967bacc6e946539662564693e8db74fd26ccb1073d91aaf56982c301bb0f6f9849d32d86589925995e8f)
(b 141
(k 0x29e1e8dbece709d958479772b2bca77d963234cd3740c26ebb4ad1f6da1307136b3a1658842616db8d89b29cb1ad885b0ca72c656048c3d872b56cb140d1b2ad1edf)
(b 142
(k 0x85ae49341c4da168f9231707b61897a951e8496658cacfd)
(k 0x4855a73c7cfb4dcef4948bc2cf908f7795a349ee5992255a129092329ccb245f72b25634a3e83a167790b2ed1f2cd72256db48ca757885b0d26d9))))
(b 91
(b 159
(b 90
(k 0xe918541474692dcc136d0f29c4dc8592a3ea7a564bd413f5035c88fc0d2b6ea3a3a4e347ca28f67ead28ecadcedf)
(k 0x930931ed86c1374b732c14e59619968f962db15a60a3e58956df0b14d92626cfb474a32c596e3))
(k 0x256c32c49f38ca70c36e9c6a3214af2dcf3060b0dc229c23e6f5b9830b385be7995e779c6cf32cbb0db619965b9828f860b657636cb7539e6fb11f3f50f6f9de71871a47197d9e68f))
(b 179
(b 159
(k 0x1070f7619f629c858391ed948ccb39c1ce8f2158651972a599283b7cf34841a682449be498c339ca323d96e3)
(b 144
(k 0x60b0c8932ce308bb7d2b429c6839261c44ad670746c8f29d5f09)
(k 0x26cdb3644ce6ee3324bb48c1618bb7cbb32e122860d2bb99ac28bc2493225c71f3dc52d096c8c34c51f2c4c16f95e83c2c1a5820c2bb1ac897196e65bcce7)))
(b 187
(b 75
(k 0x3ed0707ea15be719725d95e73c148b9fa74852aecb93f5c6649cf1f196519b239dbe879b683be41fab932e12f30cb749fa7193a49992e1143849b68d91e498c34251f385be71976dd)
(b 67
(k 0x15ed9424f338c1ee3e7c9e6a518684bf44adbe798fb5d94e51a3e6783daeca3718265cec338dc21036fb9cd93bcaf38d1ee902ccad8637d1e8f976709c6799073cce10cf44cacbb38e12dd)
(b 51
(k 0x4ace1494e32ec30d36539c2930c3709c67cb9c448ba4a99e4e91aaf070a74f6679266f94e0b383c251230d1add0bb799b6619de20b096f899aed0f30dc6187054c52b3a5c285)
(b 141
(k 0xa72ccbb55d3339ce112b84b7c44b8c23e1e53a12839e67093ac3)
(k 0x52a24852e52510f6fa12fd04db7d724995e5894e41cfb216327390f4ad0745ce77c84dae4b32bcbb41e3e1eac34248941dc279ba4c9)))))
(b 75
(b 211
(b 167
(k 0x48d96e39b84d976e337687051ba71a0e7d9be58c64479b64d9764e996589824fcac3a52b6f96260c2c4293a999b26ebcc20eaf2cd3a6d9434ad9660926e1)
(k 0x2327cb0c23df24d96270b2c0d69b619560f930b0cb93751e589c2df0b1859964d8fb479de5d9c2db0694c95647a5e7db049d))
(b 141
(k 0x3ecbb38c9d384b322446d2b27e16479c67e9c2df)
(k 0x851a5b271973353e41de7b95a6a4f9f25792b719ce799ee70a9426e95b2cf9719b2799ee609c2fd3244d9767c9629595e266df8f861b6541859e670861b7dcee9)))
(b 141
(k 0x42dbf092dd232bcbb39ce13cce306b8594e709fa739c623de6c3)
(k 0x56b8c1e85a2aa122c98270d7423cf93da16799c6519c2a508f9ba569294e609c2fd09b518b6718d2499ce7095e172bb2bd661070b3cce129d9e1bf0f40c653bcfb1f6879df2b3cd1ee9)))))))))⟩,
⟨(b 180
(b 95
(b 142
(b 111
(b 91
(k 0xdf2119c6b3fcb11f28f06f3fd4e3f90347cbc4954e8d10b3794e479fe4e8a723d931d)
(k 0x23d0928c751fc8503a9fd364193a07c96deb0d40d334e50f47c8c0c50a519ea309d24e8e93244f4388e9269d0ff97a8c4926cde0d2cd4349d1851d05953b24ff0b))
(b 108
(b 162
(k 0x2429127428a9d3a60e9f4b5093948f1223d4793a52d244854f94635b8d2b)
(k 0x21c9b3e54f4fa050938c3a4914391e72ae49d10b429ea8493a9da3647886bd4f971c944853e819f254a124782dd0d2b4248f749cadd))
(k 0x73a3c9142c245923fc8f5052554946f927416dea3d4ff54b944d8ca4f90347a7a539fe85ba441d463587ab94e919c65245367f87caa45939481a45213fd1eb9)))
(b 146
(b 147
(k 0x3dca94e52522d2d3650914f91a86439fe7b97e10d4d9a5175c52d4d48d2fd7227c85274891b4a913f171ff2d1855ef5)
(b 182
(b 157
(b 98
(k 0x10f434851577499a7cc5c7499aff1fc14d624dabce7)
(k 0x27ae921255c7b929129eaa696a5ecd2345c85dd5e4a9685a99dce57a2f0d0875a96227a692350f57b4c21cce519565d90a2d5ce588672ecb17f847b255f1d))
(k 0x11954b049d023d6ac98e9f24fa5aff27264a5b0f4242a52d6083761b454b53a6691264a130736427a8ca92a8c351d495823f85dd3d4345e124647cce509525330e32d545254a5fee9))
(b 98
(b 162
(k 0x225771d05dc75d284ccd5b0a65d854d771d1d4af2c5d2549393055b7c88eb249166a1307)
(k 0xd343c45d0e1d273be4a94360e79a1ec13347f2a687a1a438afa1ae621a872c4d32bccd8b82eda666a631783bd4a78ce4ba4a8da1e2be0e988e9999bb09))
(b 189
(k 0x19c9143c15ec94b5fe3dd077ab34192ff5796a5d87bc3d0745dead30f787a2e9685dbdc5d80c55e89584c14663a6999cb11d5fee920e2671d205d24ea4309)
(k 0x4ba0e739e6879eec111d45d2544582799ee2d51741d3d09388b4ce94b5ea1d2f73cd078785fa5d330f5348fe9993383a428384cfcff)))))
(b 162
(k 0x27d227ab3414f4b58902e94245aa1208499d9248abc9d8eb752d11e13a752455e55819d76db2752323cab4f857b9ca9244812d49d53b4c15ef54b4ab69a726e91ee5)
(b 158
(k 0x10b7aa46e109d69a1a66922559f2db087c855ee5)
(b 147
k0
(b 166
(k 0xfc8b9c248a6255a12979bd2346ce713a1317aad50d3e5096c9d2275ba73aec0ce3aad5c29193a36d22af08baedea749926e95258886b64d34e9567382dbd52d43509384e7539829f)
(k 0x6da12e946d214b49d43c505ea969d28dbcce7)))))))
(b 142
(b 111
(b 179
(k 0x40bd449aa49d184850ff4090a8308752e56ad8853fc2c1bcc25c90e7186f83a9691)
(b 62
(k 0x3d5375b52c4738c4066254d4152e165f45c54a1e90a727a95380a2e8f101379311f285d35d223d9aff)
(b 188
(k 0x43a0493538fe3f03c244ea090d065622c2d0e458fe4197c4748ce30759886691a3c106ffa699a868ff2568ba02a708c2032b3097d0d8588e6f)
(k 0x7ac94ff214b91d4439723a9ff011fe5390a3faa69d9c647837a447f40a4627af508123c7f429ea9cba4ea0a717e164193a871ea90a049c9d48b41))))
(b 113
(k 0xe312c9b07184a02a903fc852b3a6167f91ecd0548c2dd809c6429ea66b94408be589fe729c60de81749520aeff25d210f51d52d032151e91)
(k 0x4255210748d059a72a14272e952848a3d5296a427193add048a7c7d669c6548be7293aff0714bdfe3c87fa3c4bdf30725d221c69f5493ac1)))
(b 146
(b 166
(k 0x14b8e972913d4852a427d8242a24dd2bc9d434cb0f558b4c2c2c14f9528496aff)
(b 151
(k 0xb525a7ea1ec11fc89047c3646418ea989faf5042a3e664b97210b4f2e53d91c244b533324af2e4b53388ece57b55c7f4ce46ff)
(k 0xb9364c9484ed3e48934cb53fc5a9fe57854b950e849a622e5cb952e53d0d4b53d474f945cd32bce13fd0922423e1a7ca7a10249a3caf8ead646f5)))
(b 162
(k 0x3360e9104fbb4cd489ca539528bc04f5084b053e53ba4668e90cd2b9d28496b3357996224cb27ccd83952dd)
(k 0x3e4e106f5ac5d1b17e9f374212671bc876682f4e9ea648ea5381d4f68929d6aaf2e4cb)))))
(b 162
(b 151
(b 111
(k 0x23b4d080a9a8953b84fd048c3e6661a0e91b8cef15d978fd2449320d5207eaa69aaec3d1d41d0a90a72df)
(k 0x2a562a5152334a96f8ee5f95f2f10a52932409532132448aac0ea775f833a250748d924a9be54b8c0fa614083bc1d322790623c5f27c8304f94cfa4a8f641b6c9309197a9add38d52c3))
(b 163
(k 0xbf3ca74cd2942729d7299a13f0d45ced4864e1f5614d60e64a448104fc1d860a66fb0d4a64aa4409123a8ca578fe4798695841aa7074e493535352a483a2f1d6fa46b5)
(b 147
(k 0xdd4cc841f4af2fe1e9d135939be3092527ca73bc893e67242a4410f61bf52b435176f8c345d2771a4277aa4224ee539dec9)
(b 154
k0
(b 123
(k 0x29c45d0f42d5e915348f4b5312a40af0790956968896496254a7c09f83a44a59095210b215aa62df48cfd)
(k 0x30dbf510df90899a44833f4672a49ca42a5a0e988ce7eb7e3a9aad52d071b04a7549924496a204a94bc85ce4ed488272c385a5a7193ea90c396a56a2a45bef9))))))
(b 168
(b 142
(k 0xcd42ac4589a69d2ac4e94a669130105f1de4e8eb5d8088ec5e0e2b701475419c8476bb5b4e50ab50935a86e9f5868b93e7799655982a9)
(k 0x1cb1b1ba549193acc3699b666a02202894655e7cc1ccb060b65ca5f95e8696aef))
(b 144
(k 0x2156adf16a1177ead4c16f9130138c09f8bac53a449b680887abd9a749be6098645cdd4ac6730ce32bc7548d6b07)
(b 186
(k 0x2a4eb08d9d2a9485fa07745d6a7298649984b12a602df40c07e3aad5be0a774ad5ba99982619964f95f070c1809124c9525a9d21be61324a986a0eef)
(k 0x11b043d5274a1adf406b67ca2e579013a4a97784ec64ed4360eb1042a4b03394f92a5231ca74a024fc5dbe1d2df1bca74ed0d4cccb83860c04b53a4a941ddf37)))))),
(b 115
(b 98
(b 137
(b 166
(k 0xad8cf1d435211ed4b4bd2b424167359ec73adae695ccc4ae8a96a731f)
(k 0x12d1263f090e740aeaa6a870d2a52112d919ce8fc453942c225528fa0a46835c7e1a75a173314d3a4b52a6521121dd2c5f2c46b19c7f4e63e232e94252d11d2daa50d236670f))
(b 172
(b 190
(k 0x3ad6a7b22c47c452d8a1a751633a241c63e4688eb9a9296a1275a0e6b05b114e52763e4c916498e6096891ec931cd5247519425d68f)
(b 180
(k 0x6747a74433945f08f228be33a240aa2d916964c83e33a0e6b09d9d24744a327f)
(k 0x789148e892c423a46838be82a2a671dc9d8e2a5a0e50cfe95942549d61fc1f60d0707141c89228b6219172b239ec8aa2238abec7a9246ad6549d6224a9444eba5919544f1234a95be768f)))
(b 151
(k 0x13d82a3e94a5690a3a7cbac2b6eb436667cc6495a76979d6081aec64892a666454a91263f09)
(k 0x2d60f234dc890894ce5a8fc244b66695a72eb1ca08ed6c7b83a4309434fe82a565488ea1b2d12b2263b0775a644551295848c8e893454b1fcf641c485d709395152350d2a66652d332a51e8b))))
(b 106
(b 147
(b 172
(k 0x299d51e45d2c9ca5ab7a429993922575265098fa52610f19d8a2ce63e94a1495892329865586124cab24229a3463222692651e84aa423f2b9a9f2a5a12918186568f88a6715)
(k 0x28e89cacfd434aba468fa664c847c4657211f21171147e5699c550b))
(b 137
(k 0x8d0a1849e296a1a32912889d487a1a912a4236225490a47912ad)
(b 167
(k 0x1237da56999d50b345150a18aa16178ceab9fca908fc8d2db7847e1e75a5a223f5523ecf91fca99c87144461475393a49922c7f2a62a89)
(b 172
(b 87
(k 0x27689a971f1fcb52ac3ec8b1e91c67276a1a5a91aaa47e26999ac52ca64c9163088a3f5520453dc7c30c447f264a92362a8f)
(k 0x9c91cad2a52b50c52df6999acb10f92a55a239fa95a3ca59f2a1a568c854a3e5b15))
(k 0x23ae74b44762695be4e9075a5a5aa6aea9fabe85ab691a671508f56916a9)))))
(b 90
(b 104
(b 172
(k 0x1154cd09444f151d2903fa262a56a92c2a9e5483de2a7f19df36b119608448bc5b2b63e48844954917ca934b11f4469654896d7cc20988e11315526672b)
(k 0x15b4251910d99a2684a4c7f394265435ad13609ee72c5444906849fa7280bdee44b04e93962a569234b212449b67288ac24c19b815906c139491a59114553318288a124f16d272b))
(b 108
(k 0x109264f94e4f746475ba5051f2b688e5495a29675958229d4e70f033a4e1e26a12728ae829d28ca5b15)
(k 0x454a6a12b53706d50ccc2972f868a5a86328895a899ca2b4b52a4465427311e1e04dd4333299f2c13950f4448d2b62a07550927152a4e5275112b656c3)))
(b 82
(b 104
(k 0x83448ee33c8c45512419ca84c7d0d3dc30a860b2fb3ba1e7bd2c470448ce46a191541c8e7b9234251541cee2651f23edb12c3f3dd075b)
(k 0x29a84671ec9d049aa4a6508ee23a864e84b60a83a849527422ab541ca62f8ee993a6b6c3))
(k 0x83d6eaa5096227820d4293234912b4631cc77395868f8f72b10941cf709933c3c935891245884b6cc322c930ae22cdb918534991587a3eab1ee565f)))))
(b 111
(b 175
(b 117
(k 0x1d5267f48a64a92ac7b4ac790e2508c2488a126c913c9f68f)
(k 0x13685184a901fd2223c7d5e549560c49f2a4444ea54abc671fd1e2871d4dd2b09f38a5623ac947c453319d270f09f47cf242842d33498d691abcc94d847a85528391f48d5b41cff09))
(b 151
(k 0x2971f3ec9d4dd2b4a521475233ac4ce7254a467d89b2bca12a63f093e419c9f3c5339da522449f274a94acb18f9d67cc3c23c9f9995e9c939918ff05)
(b 181
(k 0x47c47526a932485264fb1f6578f28f99299c242bc9f56a129d)
(b 121
(k 0x13b05434e73e4f13ec47e22869867c9567da3b0f08fa7e1f09)
(k 0x23ef94a4990fb8595e95a2688a3a47b6d23304cf1f69c9322b4fb23c222af7dce4e78e90b4251913e88a1683c3de29d1e415b116d9d660a723ee128c856abc2b5f68f4ac6f2749f8eaa50d)))))
(b 117
(b 103
(b 90
(k 0x3ec8347d2d244e509b45a3a9690f89a327b896c74f7ad845c250f4b6560917ccacf743c530574192e8ba59f715)
(k 0x3e4e506f5886f1fc794ad8645957150ab4b4533f8f6fb11d3fa56379624d92217c6f22e1acf))
(k 0x122fb284e51e47c956649f63c97258c54f5274cf))
(b 113
(k 0xcf3ac56cfe23e4c9fc5595efb54c2441875a45092250f2bd9e68868a650f7da3220e0a137093d48495e4d9fe2ae92b41eaaf5692b43c8b52c4d848d36611fc8d57a662ae5)
(b 118
(b 103
(k 0x8f0fe56896a647f3a5090f57494214b74cbd2b43e5a57a4d1f153ac9d09f8493a7a9d621b5b0acfe22b434cd1d4252b44d192751ecf09384a1e2f95e0fb094b4a123cfefb)
(b 99
(k 0xe907dc1cfe57c248f2b415e6d55e2a908fea4b94eb)
(k 0x8b4acf2ad3a42b61e8a9f221ea5275333d539729d6911f247857ba4f98493e4544d9f2af7a9094e9d6568f5057be51e558eeab8fe52c54eb275ca99)))
(k 0x1152743d4eb4cba423d32379d24eaa4f1087927153c5f21e2992a6124e852dea75be49f3c4a12755a52b24e5))))))⟩⟩,
⟨⟨(b 155
(b 106
(b 111
(b 79
(k 0x8b43c07d50ea7274cdaa58c34db23d3124a88bfcf72cd0734427d9a2996287ac668c2c36e4a10f23b8d36388aeb350d69a128a9668384bdc65339e2313)
(b 85
(k 0x4e5493fc6ac951326cb333442cd5819fe89d748ca4b1541cd3)
(k 0x11527c7f0d5389368b334456268ca3c43d15479464f9aa770ff4fa1638a26839667d1464f966668f688a244d892dd531455118987d859fe0ef4733daa8d)))
(b 95
(b 132
(b 131
(k 0xff455334d5394b53d4c41b4cd93a670d1472fe4e9799a336625da6713)
(k 0x2127d18593a5e99a4b114ec44e4a8ca7296a8e989768490b43d190fa99c457f4912587a768ca5a8acd493851cfe5d92893b3676151a3c945faa64fa8b27889cf0d))
(k 0x14343c50e226bc65314f52f4248796238d8e5dc3435a5e1858649c2c1b6616191eff13183887a6cbf4bc8d1a49341c112bf31e7e8b8aaa4e5f117196627e8f434e74bd3105fb9e5a979acff43da713))
(b 119
(k 0x21e9b364b906b899a2859fe890494d29b899a67fa1685)
(b 87
(k 0x11a61023cc313a49febf31c42d13a48ff69b34d11f44452d89a6a859feb9)
(b 123
(b 79
(k 0x89a556513f41d6589a8b312224a91e89aca5cc344d8ea1c8d28991e2b8c65252a428fa2a8fe5997325)
(k 0x6d03550930d247283a555d34c19514b91c485044d0ae34da224391e1132a8c485424222d52ad1575494889aa6991e929852a69))
(k 0x4962296a7a67a26ad))))))
(b 112
(k 0x56a0e870234f2d5569666098abf205170b162b64d11464090a46b4c6988615369c4cff42d072a847c4ccf41d0b3c846b455a58a364291b2141aa7744d3e68a36551b644c87445a6839e546b5)
(b 118
(b 111
(k 0x13928c45a6d251aa8d304b323c22a59495b6889822a30d4444d575316aa6411a676a9768988791a674d966102d53fd4647954ad046cd5aa85)
(k 0x12abb3048d1115fab4b309b2e61a9a9c65d946608d28d9668ba0e42cb32ec46d470d23d313fda699))
(b 136
(k 0x25f1945d768b28d372c4344b345972589765fc3462a12408b12e4b32ec814c99e0d1598fea32c49b24d6b0b)
(k 0x2d5190b5698314b593d4d332e5aa66c344d95a21e9f5a91e6397268825a67aa9c63ca3687a24935f99b13)))))
(b 175
(b 131
(b 95
(b 106
(k 0x8f0d58791f434c47ba1e51daa5dc34358c22b34710d4d91f412ec5dcbcda9884f58ef74bcd52ec24d86359aa5dd052b130c372a8e9e836aecd651e1a5aa630b)
(k 0x10ab512f2cd3e22630b9d172156a4ab0c970595aa16869665f98ea3))
(k 0x17e8798a42a8cb32bc0794d8b27527c93236eab09e659a16388628890ab5))
(b 111
(b 171
(k 0x5982a8c29b928b2752e4c1060a8e4a59972569e4711255695e879728d024b476195ec098536087a3892c3609663891a99)
(k 0x6cc4d0f3dc991b31136c2433b929823c91a388af364d51250b1e4a38890b3d))
(b 119
(k 0x1c4c1255574ed0f2fcad444798a19e65fd5430c95377e8aa89a6b2d2640e28b569aa3fa1e5f98214736cb49b305330d)
(b 95
(k 0x38c1e663569661559ba1f0d37c93215214d982c30975c94659a4247976d91868988697e7f2c6764a91a28f4396a4238c615546068658aab2188966af)
(k 0xaf1a44597e30863bdd0f0b157afcf2ad33cc1)))))
(b 125
(b 147
(k 0x3dd6e71c35173ccd12fcb30712b58a468451b4868da9ca433b3344364e8ba072d4c966af)
(b 123
(k 0x21aa325ce713e349320d54cbcd0b44e12628f20996a98b134347f46cfd2b50341d094665aaf)
(k 0x4e5b33d0b95796e6f93251c343ac272714293240a432d899fe9a9e6858a3a2cdf30cb728caf5361ac5)))
(b 120
(b 131
(k 0x4c82fd8b2d8999ae742cbb2cc42a167f98a72a1a46828ed51ae7a98c4d0b4d421f47a1a7a81a6296a2ee5089dd5aa3592a3086a9eee72ee9ad1d3336c3532af)
(b 123
(b 106
(b 95
(k 0x4462e969cc1e72388a1227b23899ee8ca0e8bb8c28e9b86a1227e5a389274cc86c4e22d5)
(k 0x38c35536849161c98a11186a6cb341d2d3cab48f1f41fd114f52d92a8a075969851184a0e59a54174d6628e289))
(k 0x226b9434d5264b338ce7))
(k 0xc25f932a3222868266272d435c6af025b474dc34f3618f262843daa9e98a44ab421ed5484185ab25a4a7a4365a59896b55331a40fe779f9be479474cdaa7988a655ee5)))
(b 110
(b 195
(k 0x226792243b95e9921485982d3435092161a66b1234a9b6f31dd1323d5e5bb344cd25205116c9b661a3279a1ab5)
(k 0x15ad90bf899e44450b494a340db299042aed32d34245955e448af4c857a1adf92a8a07d79abd0d2dc8f495372ed1384b3424b13459be7f90a799b619adf34d5eb5))
(b 123
(k 0xbf0459e5aa89932af1b70725a71226226df35ce3394f32264fa1a19d0d15cd238b555e73a6ceb)
(k 0x2bc15e8d1c4614597e4c9470d04dd5471425167b97e0499c5165fb64df86b14176d945899235553dd5e0c589a2d362342267923abcc53fca326d7ee5))))))),
(b 125
(b 200
(b 171
(b 132
(b 106
(k 0x555494c49d40429b2745a1ea2ae6f507f5c90e46cb4438d621d6a0d2cd4798e5087331cb52851b21)
(k 0xe63f96e489465ab5c7b9d2339ae2f9e696a46519225ba3c489ae49830c845f4aca363a5c4acb944d413fcd75196e87))
(b 134
(k 0x638730a3909fe4798ea0caccd2b4c285bac18eeb30a8296a4c20dd2b71fe8596e7998ef512d7f98e257454b4c7419e6c1)
(k 0x121304f32bc53d4249a3cb7090abc9d46dea74a5a5190b4aca7cb4f560b8cff)))
(b 163
(k 0x37d09049947396f90e95c5d234c50716e49828516af6a9827f8d663c4c3a5139ca565e64260a630b)
(k 0x57b552d25e8d866c2e429ca4e91a5698a2e83ba4f527e5a8af45ca185aba7ea56968b54b4ae99a96a5e51ba5fe045c8e9af36c843bfc7f3cc1ff395a8ff66a5698a424854247a5aaf25dab09)))
(b 171
(b 142
(k 0x60b5c878913a5014b6568f1ac4ad070b14187a4e81a6a4caaa8ca16809eaff039c9d5e989d69fa269b9c67b84ecc4fd2bce395a16c7)
(k 0x93c1a0e59cad1321c3d62ef70f78ca2e9a95e939d295a5a66b8c639327b9821271b484af9596e11b5bd3ccd31cf34add2d7))
(b 151
(k 0x1090a60a7092c63679a0e25ab78b88333642066ce64e96c250f28d3740d016f849d0f0943daaff4ac58602a4a7210ed5909830b)
(b 158
k0
(b 163
(k 0x226af1bcd91266acacfd41d17)
(b 167
(k 0x2de5f1346cf342cd741d210d9aea425795516a90a84c296cac57c3c3cd2d364e29916a6a94335d5e89a369687f91e35abdbecd)
(k 0x1c70f2b4533552b0b9b56161aaaf1e657bfc71c1e328ba067e844bf4e346d1743d0744e5acd)))))))
(b 171
(b 132
(b 95
(b 106
(k 0xd24b91e792267314c711f48b05330a347f)
(b 94
(k 0x6e529845d1a46d3ccc91f4909927994a349ac2747230a5a369cc3ac725f02c9ccc23588e2f946e9)
(k 0x37246399168f3a47f242969d21b92722d3f4b4fed744ca3039acf3f188da0f69b23c8303d4d9465f3c9254b5217487b20c7d2353ac3)))
(b 105
(k 0x61879ed869b28c8d11a0da672744fe42348e6614b4f6970c2af24c2352e79936719ae8b)
(b 75
(k 0x45c9d2b575232bd4114d505795a657452cae90c39592b6ba8287a472d)
(b 65
(b 215
(k 0xcf273a48b07ab2e4e95d0c4ae7e968fe459d2d712e4591a658cef712e9f8ce5d95f13)
(b 225
(k 0xdd7511e4699c7f35c25cc23388d534fb3f07d65abca995390abab4a46a09ae5191abaa2c2437d30a12e9)
(k 0xc57a9d29da7f494ad411eabaa7e74cc43a47a7394229cb4aa98aa09ee758c58988b1847f23ce928c8da98a11f5af21)))
(b 55
(k 0x1a4fb3f28575184a50309167b348fa9d2bc458faba8c28d0e33d5162c8c23e8da4fd2d274f713a3ea2cf6055339f4728c24e9ea8b46d9481)
(k 0x615152b2bc8b034a2e4e9291a9b95ef540498ba450cae619ae9bcb4186563e91a45895ba48b7b8f722c7d899e721))))))
(b 146
(k 0x10712bb2a5a3fa461334f3cca390b949b8fe5e54f2b64683a26f53a428e5a2085d4da164cb0415a7326c8d579071cd167485751b2ca7a5a959d290861d155a15f2330c7f4ca0e9d)
(b 174
k0
(b 167
k0
(b 134
(k 0x930399849353dd624c7f4d9828f2b49f9ca75a5a878ae51896cac9b499ea74b0c256a1a1656bacc27984ca6d0b3f8f326d0b4ad2721)
(k 0x7b3d54b204cb03dacd23505cab29d61a48d1748165c849313fb29cec307b619ce4c87b25ccb2cd5a7a91e9d))))))
(b 147
(b 181
(k 0xa1c8cd7234f5504f7404eb45d5308f5752d5d54579aa64d95e75c3c6b8c32cd3f50842d3686519330b)
(k 0x11713971abaa58619f67e6a9fe2b269d4d494fd1787c952d2966ba170109fcad1e6a811b2b6acb5e64b5a7111276186ab8d3f91823e2e324a528e56df3ccb350eca24a93b7d2ba09d709))
(b 167
(b 132
(k 0x24745494f522d0114392a472125a48d259f8e3459ece910190a867f9274853f50e560cd4bb253989d9479a426f86725caf37d9a38857b36274110b90a26eb)
(k 0x65cfd0b20d4348c50a264fe46b2a2e96986f328c4ae8a929464d5314449343ca328a9fcae16ab92743c9b32ce34aca3101334d2a6cfe2696a46df))
(b 163
(k 0x146d78ba0e6abfc9c9aa98898b5e4260c2c57a6a8b89fc95fa9c811b9b30cfb3f12e658ae9b37cbb22c3e9169aabdab13)
(b 151
(k 0xa683da148137c613acd72649d928e30f0a0bfdaa718c24e859542d5224eb2750f909830b3f507)
(b 131
(k 0x91a6a7aa26d517138e26a2c841fed588cb406b4ec4cff0a1a99fe57c3d2d6a8a093ad585c94fd)
(k 0x87a1721165485e72d45d073f4f513f85a220f690c44ff96a628b9d66f9ea1eb1321e4da26959fe52a1626aff57b5437e26e34b64a839facd))))))))⟩,
⟨(b 97
(b 166
(b 119
(k 0x1112dc454052d3ec15674ad3125e7a92b0d03ec250fa287d969314b53d808b53d6731f)
(b 95
(k 0x26f0f4b50d1c4166eead4ac435ea96a3625b1f24672245db5b097bd63e8da1286a233116a9a8b6dd463a2922aeaa2869b613f114c5eb0b)
(b 111
(k 0x47d110ce8fad23888d124ed5b91f0c55d989220fa673b5311c4b34f49185ce4ad0aacdd0b879ea849371537acc5294757543e3f01)
(k 0x4361f454c4ad4b4ed2b65b95a98a864c5da48a563d54543d2f858f54c4915a458d6943e6a9ea7285c04504d29c8c22a8ed2b6b63e8b8c3e1648833b6c452dd4198d144895a4088a3ecb63e89))))
(b 146
(b 172
(k 0x21b2f4e4ed0cf0b12299a5685c444784cbb48f7298a25c99125479da6730eb72d0b9a7c915392d62c914950b3d6a6067a691eb4a7cad3166616b4d2b49142daf1f)
(k 0x8988a62f54250b1934cd4b425315352529d3774844d35093149196850d5729eb70d4c5eb1f))
(b 178
(b 168
(b 110
(k 0xfebf40c9b2c41150a2336752d0f42551405454489ca147f4c839c3d092c503712723fa8253858e1e12728b19b88147e973d)
(k 0x40d36670ac631c4b12fd0f2b4991fc51612aca0250e9610ab5265671c54b43e731f))
(k 0x2869dce5574cc08d1e618a653a665bcb43595a9884093339575cab30b796a0242a662d3434b6731f08f8290244932629224da763a5192451f3165ae7))
(k 0x11711f0f435014450b25a82a3288852d4d4fc7cb72b61e7a850d66089a2d663e33c3c1667d50d122c8e24cbd616d7))))
(b 91
(b 172
(b 166
(k 0x1daa1a028fdd4cea70ed2691739514b73d4405da7a9127c96e86d4456dda6eb0aa4a6e9596f2d)
(k 0x23cac94b11f9cad45315cad539871b4bc539325698658a5a47b5ced2328691a76895c56223b5a61625cb965a19c8951c4d35c26a5a6ba9e3ee3))
(b 157
(k 0x20699c7c3a63e88a2ae335c3a4d79da668fc2c33827d6a4c98a4096f638fa1b07)
(k 0x8fad6371511739d037c95a20447d020bfa3d6dda98a64951548983cb485853c0d2d8da2e5052d4760eb712b46e16035ce5328a91f1b81a1a5897ee5)))
(b 85
(b 151
(k 0x99a065bc7ce745d1922a62c3c29ce3165312c5374c97268a327a9b65b98b0b)
(b 157
(k 0x43c5d61e81ac71f42c81264e534c4c43155640853c056b6311d5a98b758fc1cd7)
(b 175
(k 0x156db2dcb921ec5424e51867688faac6730e0e579ce30ce33b4b334dca1db1f4ad0338cdd84847cceab2bd0930c95bb61e99083c25194490f5b88fc3d090a8bb476d554187a130740d4eb5)
(k 0x14eb59baaaa5c1d0318a9595e6bc2420ea72b5555a91f6293f0f))))
(b 151
(k 0x14f1b04bc263e8c94ee3344b73141614cc7c54c998fa7dc66296f0f2364484cb44c36da968794e47d6e7ac0c11ac35a98a4a87f43ca736cf54c9670b)
(b 157
(k 0x11f45ad50b35c4ce1a5793752511434d387814eb52262a62a2c628aaa194eaf4c52d8fb8c1565e988ce9689f5d497264812b4613147f03aaad6a4c98a4a95a3090284a2e3f07)
(k 0x47d6ed383ab45513eb531509)))))),
(b 176
(b 98
(b 96
(k 0x3995ce721484909487064d0b09db059daa683a029489fc151541cf54a6862b99c50c9a9d926c59da488ae80c7c449fa769ea84a028f)
(b 91
(k 0xe947a2a76bf50d334892550f47c3b4a65183bb04899ea324ea868fc1c448ee14c679ea3e8691f01)
(b 131
(k 0x1033d10b9093aa1a3f0723c1d5028abf50f4350513a478ef01)
(k 0x4f515424178ee479fa82a868a847d2d8b54d433990b20ac5a3e85d0d014bc84a7a8fa5ea1a033b23c859412555584a0e6691e86d2cbee9))))
(b 90
(b 161
(k 0x4555b4b2cc9b2a5234046252f37874ca515b0a4659952586032b084a049a368ee2d8e6318d27281a62aad499665492a22aad404953a895c544ae2b45545494752d1dc3a5033d394c36b)
(k 0x12339d614bd6b43c9191aa095a2d4d3435098da3b05394913b44ad1a979228e82355b693961b01))
(b 74
(b 96
(k 0x27f613b5434049ca0276c54e517399aa69fa8e72a871b3f56b1339e9da84946202693f4ed42429a8ecf2b)
(k 0x11f12b569524aade1f85aab506a38ce930bc5f14c7730c7496ab309d699fa13b1541d2276a1209a8124d6aa3))
(k 0xeea313cb32d47326d3b30ca39871b08d339524b92604e8d1dcb915c9351842d1246a8c852a5665f))))
(b 148
(k 0x9756cad1b17cc32d44558637a668c8ce93a3e9186f8da6c569ea80a569188acad3d4752d5edfa8f13d455fa13b36a02e9244d38fa3647c448e7453b44f5028fa2a76a449d13b76c060e9f)
(b 113
(k 0x1131b1dc6f1098d89111f56a426f19e0e72a1e82a6cb323c10930a6e56a596243d1e82966fd04f5632b43dfa91a0a1dd4b2cc51d36a59be16e9)
(b 92
(b 186
(k 0xb5519fcad4049b08ead5017b9d684a1e4cd0f7e93351ca31d56b859bc74a022b50f7e93664a468f)
(b 96
(k 0x10bc1a8f1b1dc7f5ad5b246b5a2a40636939ca8f14385a1293a768091e53d1f8dad69f)
(k 0x21aad42d6b1b27c1015aa3e36939ee998fe3b9cc326364b842d6b1b56d0f4ed1f51874c2d1b244fd4f9ee5f)))
(b 190
(k 0x13ab32a47728c21673454a93790a9b056c6cd28793686915324a93adfa8f)
(b 85
(k 0x27c87a163fa0a39ba51541c4553d4153e47b4c15a254b91ec90834c91e56ad423f21278fe20ae941cfd4fa6c59885a44b3264fe27a363791b4ac734798615b39bf53e0bec323c7ea7d374f)
(k 0x26c812c47f1d4952349960c4561ecb9834846d83a7c4da167ead6a5a8c8f)))))))⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker2 : ((((ClosedState 279 (0x420000300000002000000000000000000000000, 0x40000000000000000000000000000000c29ca812080080000000000000000000000000) ∧
ClosedState 279 (0x200103000c0000000000000000000000000000, 0x40000000000000000000000000000014429ca010000000000000000000000000000000)) ∧
(ClosedState 279 (0x80000020000310008000000000000000000000000000, 0x40000000000000000000000000000008429ca800080000000000000000000000000000) ∧
ClosedState 279 (0x200020000310000000000000000000000000000000, 0x40000000000000000000000000800108429ca020080000000000000000000000000000))) ∧
((ClosedState 279 (0x1000020010300000000000000000000000000000000, 0x40000000000000000000000000000114429ca0300c4010000000000000000000000000) ∧
ClosedState 279 (0x24000310080000000000000000000000000000, 0x4000000000000000000000000000040042dca000000000000000000000000000000000)) ∧
(ClosedState 279 (0x20010300040000000000000000000000000000, 0x4000000000000000000000000000011c429ca010080000000000000000000000000000) ∧
ClosedState 279 (0x10020010300040000000000000000000000000000, 0x40000000000000000000000000000014429ca010080000000000000000000000000000)))) ∧
(((ClosedState 279 (0x80000020000310000000000000000000000000000000, 0x40000000000000000000000000000008429ca800088080000000000000000000000000) ∧
ClosedState 279 (0x2004a0000300000000000000000000000000000000, 0x40000000000000000000000000000000429ca010080080000000000000000000000000)) ∧
(ClosedState 279 (0x1020010300040000000000000000000000000000, 0x40000000000000000000000000000004429ca010004000000000000000000000000000) ∧
ClosedState 279 (0x40020400310080000000000000000000000000000, 0x40000000000000000000000000000000429ca000000000000000000000000000000000))) ∧
((ClosedState 279 (0x200420400300080000000000000000000000000000, 0x40000000000000000000000000000000429ea010000000000000000000000000000000) ∧
ClosedState 279 (0x20000000420000300000080000000000000000000000000, 0x40000000000000000000000000802100429ca010080000000000000000000000000000)) ∧
(ClosedState 279 (0x1000020010300000010000000000000000000000000, 0x40000000000000000000000000000014429ca0100c4000000000000000000000000000) ∧
ClosedState 279 (0x1420020300080000000000000000000000000000, 0x40000000000000000000000000000000429ca010000000000000000000000000000000))))) :=
⟨⟨⟨⟨(b 147
(b 175
(b 95
(b 106
(b 173
(k 0x14385b8c5e616a79e73545d2b0c65f88e46c84d118e0eec72ecf34ac879e695a3cc638cbb2fcc30f4e21c679d0c3bc2d314cd3d4ac8e469a269)
(k 0x11e1667858b8d211143bbb52563986959a33b2ec1b5227691a688fe52a1b2d18e79a16b3))
(k 0xa551b04ad2cc294d22952d2fcc686888a94bf389a260966c3))
(b 91
(k 0xf118d5e5195a15a47aca6924ca34db0c551fcd1234cf2c415aaf3194647adc5b84ad1f1151d3b14cfb19cc667946594693c4e24b4b13f8a3468ad3c536bf0a5435bec1)
(b 79
(b 116
(k 0xececb31c4a53c4a3234b70bad0d395866b2d1e685962a7a8695a5e4d8e24698e519e252c44c1)
(k 0xf746abcd1295beabb1d2d11e3894a9690e869a21ed57184db4b4a310f7ba9536c312d579e668adc87a42798f75290e8b9a286acc349aec1))
(b 87
(k 0x21e5d9aaaf14a57accdb3ccd128cad33c799a2b71216a83588e47c443591e7f18e47a3479acd5e68946bf)
(b 71
(k 0x6f9873b55d112c446adccf03dab48f8891a4dafcc1)
(k 0x17eaf0bf236fa59b2b210599148d2fefa78895a6d794dc87164bf51c7f346cb0d02cc8d22abc9b24859abcb12dc522c9a21366d1c4752357f35))))))
(b 110
(b 95
(b 157
(k 0x26c2d135f962d93ccc7)
(k 0x4450d99b641e50a398738889e2ca5a30902605330f4851cc4f92885cf6eb211a23648f2c4733466a0ee6123479224415d44f1630b18e689951190818eb60914c4b28cfb39))
(b 79
(b 181
(k 0xaa9f6db124c743cbf06128ab4222db99d442dca246a663ba8a8586dc2cf743d553fc8d2fe6a40ca44ad0b57b3c222733e946589e644d0b5f9ef3d)
(b 191
(k 0x216ed45d0f4345fa965ba666399e7bc04959b687cb445d7e87bd443ccf1f55e4952b44cff5f9a339)
(k 0x1feaf26cf3344849b6969e24b5955148a213394c54d3d5755446ca72a8c95293c43d5b32d289f42127d2fe8a9686dca5514b64a7ba1ebaa22a50f15f9bf0d)))
(b 87
(b 181
(k 0x3d88a855442be0279a668598e8b9d73d2b52943c3cd3d57afccf)
(b 191
(k 0x257013d53f40cf314c6f0b7a3a5abf1e30f10aa2b6cf7047afdb263851429e6226af948e2216d97899f39)
(k 0x272db364f34b4b73d40e72b5795112561442859ea42cf485bc5456c99e799f44947310838b64c2279094296ea5)))
(b 83
(k 0x11735c51a069a91658b64f743cf321c24b293c50b6c96407d24cf4f16ca4309)
(k 0x4e6ca2aaa286925293c425d7e25c851f57128d191dcf1234cf08d4cd6e5f93651a327899f39248e73507d484a2678b29f4611c6723a8b309)))))
(b 120
(b 106
(b 95
(k 0x4252118d199c8da38ceced1850d544f50594d23d51c71485359c8bad1c794f533134717a91a4bc4448cfb71a06878f72d)
(k 0x21a9b4b426d8a908e20f2628d33988a5a7d3d4236224498a81936f711a44a42a883c8f75327ccf1c672629ea96c3c22246b543c6224699c23a5cf73c88595c8d4498abf))
(k 0x136473040fb9ca65c6b10f24ca950f043502ad4d8fa799a24352d15186a224861e794243ae2296a650152b0cbf))
(b 155
(b 187
(k 0x122c32227d9861e4992261e7fa06bf304c545c5da068d98a8893658b64b7091579c6819b25b9ea8b9ff35)
(k 0x87b0d252fcd91574d9830d45cb71865b97e60a268b8089cccfd7eaf17e5db64b745e22f510f578af2de7625661976af2c4bf4d9092dcb12ec91112d6ae2b2aaaba98a48afe2339))
(b 125
(k 0x7748adcbf2ec3cd6e2c47f3149943509404265ea809c55f3b04cc4d0343d0d3155f2d0c5808d284b04eb)
(b 160
(b 187
(k 0x851e5552fc4945d650af6ca242ca49488f671c942edb25790a56b144cd176c98671a3299)
(k 0x491fc8d1c4eb4643ad769da12629860b8aedb2993147128583392dc3887d2949123485afd8275c048996e579866297721))
(b 105
(k 0x1e6025f91262cd499494eb061809330d079316224093275c842bcbb034dc5ea434b7909febf1c622489354d9d733)
(k 0x62a6c3c98a4c94a2456e58a4a6bc447f234eb2667f9a24dafc9294a256a56297e4e532c1))))))))
(b 155
(b 136
(b 168
(b 157
(k 0xb526cbb2fc9a96a4d4b59398a86c1c19d6a7b98a21b335f947110b28ee7d4d4db44a1a58827e77929f4b149d190b2ce4ef314356ab3)
(k 0x166b71714ecb34ad0d84a824d963452d519099889429d96211250c256683844acd071a5093156e3dd3b4242c61250a9698a6eb3444b741d6b39))
(b 177
(k 0x5dc45372c40febb62a1238a6a51a6e5096e589661ee9b092b323ce30e347963114ecaba23435ace42457e0bf92a4505204c55da6e5b9632d)
(k 0x22216ab10b32d4fb2b4d673094041393ecae1258a6b2d41c7ba6e5d936a1a0e95a830d)))
(b 146
(b 106
(b 168
(k 0x43d1143491355251114ee1e8c932a3a126a97f15126314b52344c63287a12719d8bf264912d6221f60f39)
(b 174
(k 0x4353747abc3c0895fcfd2f88a8298bd4354895f98a9a888a9b3f4be0a30a6d2c4951632518a4cd561f2d)
(k 0x4ccb5075dc3c45d27adc3543097aecc788a2a878914150f96c6408fadaaa5ad4d6335e1e15b96a4a5ac3d3382a862fd0f86a62d5)))
(b 108
k0
(b 118
(k 0x25b1910f9aa8649a6c6b0994ae2e8289b4652b3061ebb028e77153888e2a91a5d850c3ca3515394d89960c2cc7)
(b 114
(k 0xa8b050f09960a1f0d09999c442d491416233941c8691a4da324ca231521e122bf43d2b4d5718998a8aa0e0baa661eb8a22989f5351c60b2d)
(k 0x21ec524a96a3282a56c14e441542091969828f89a0ebf0aacbcf743d4792a762a2bf556221196ac152550e7283850dee9b43d3b41e2ab5)))))
(b 132
(b 171
(k 0x16a4c9365fd5c929226297e4cb0443d86a6a4a7bcec2a313a38a8a64bf93a9a8ca7a9d9ee2a2b599c449283491a9db0d226297e4cd278893745087dd4c52fc6d5353638823d7eb72d4452658315)
(b 111
(k 0x13ee742d0f29b194a412faab9e0a85a4a44d55465eb110ffab88ca4b0f0e30b595039c90b8aa2680cd41c58687a1601f546e788983138092526d014462b2b)
(b 117
k0
(b 116
(k 0x43d1942c0fb052852518534a6247a255f1101a603112455e232af4553340d1151c7b57e5a4dcacb72324d82447319414b996f1396a1735)
(k 0x34a84bb1f4cf06f18c5361a4414e1e21e8d45501509b682a4a10f63a34871bd122328d4950b1c53335)))))
(b 171
k0
(b 137
(b 111
(k 0x16485937254253f4f44be0e5d61698a4b1510798883cacaf45cbb495fe5891e4dce505)
(k 0x9112d45cb3899325d8479769995abc26c8f2ce267f87fcd48f55c9b4489acb522bf42c4e61261a0a1869b39cb3025f0144abcd64dafc77142b7112bb8985ba2a51a44b32ee1707))
(k 0x4ad0b155879868282c4f687adcb3859370708ac649b959fe41a7e48a0e588879067fc1c992c53f4acc126e16bf12b4d895a6e325996e83a6e43d112cdfe20eff80826dce85a1f194dd078aad4c7))))))
(b 119
(b 136
(b 165
(b 187
(k 0xbf2bd6b25d072dcf32ecd116e30a1b4124e95a869b97671a465bc945b9d62a8c24d91183ccc99932568f6e7)
(k 0x1d73d182509d640c95114d48ca12889253ad118695e42d150707b91a0e1ced1495d6afa1701))
(b 125
(k 0x4b427a9160a0e14739285553ed2b96c4c9cc2c256a34795a2b5a285a0e57c34f3)
(k 0xa14b50d404d111341cb2a6d414ad292661a508c644c9b4a65a75a02ad22227a8ca3d815452142e4a42e02798246328f264ad3ce5afb)))
(b 142
(k 0x264d11dc5195a5098e27247bec146a14f6171511550b1d5e1eec786c44b5095ab5a286bac0879294252cad4609f33e02a38ba7e638454de45a8c7d3dcb7264f5869c6c1)
(b 132
(b 171
(k 0x56a6d113aca30494d31560a5a1dd9e2a8c651adcc70ad318fe6093675875aed8e0eec121c9b3ad46e7)
(b 187
(k 0x1767d71b9d212dc9126c14a99828f66395af308ca84ff6199e92a0a9998ebf)
(k 0x9175c849b39cb73d4e33041ed6a3197e0a14796a338f6c328d362a8fe4898315020b357f95a89ad4a123cc78890539d363f98301)))
(b 187
(k 0x44c8f4a457b3cf320e17e5db9e1a95a12c73ec26d0a51d0744c3ea6ca131cf31fd5e40a1a1dcd131c9b4344c98286aedcf05)
(k 0x7700ead60a63a1221eab97eb2c5542488f541443eae51c561a40a6c85ada48856b9d0b31e1a84c1cc1)))))
(b 111
(b 163
(b 165
(b 142
(k 0x26d0b23304d72cd0b2dc4d64a86a4695bad15)
(k 0x7d73bac4d60e95bfcc142c1ecb3ab9825ba22838b12ecd123c7b08f435ce92cadd685b6457936338fe3887fa1cc32bd2b4fc3493e4d5334fd2b3d91ae735e220999ee2295b9c8575982d5))
(b 110
(k 0x48d2516caf2848527b09142eb3d4285367f962df454859627f97ed7)
(k 0x354eb4dd0b22c8ba1739061609d683cacbf12b26daa365d6838d25fab442cdf9da0e6ac54226df46846b7d82849aa2dcd94c622859d6fb)))
(b 175
(b 171
(k 0xe72652b155654ec715348f28c7f04cb9ca3bac1c609ce2c8aaa6a76518fe38b54b321695a1e2a72545d82494ad28cb39d84dbdd2b085ca62eed0696096642dee828a248c96cadf)
(b 99
(b 110
(k 0xe6b123c3d8e64d94658b5cbf)
(k 0x35c4d88a14cfb46a0e8524c511a439e1e929f61352b8a28d11c711fcfb6b9ecd50d7228fe0452ba6d111fcea609aa4997ea31197b895b9e767687bb7d82899e6246879c72b4f6228f))
(b 195
(b 173
(k 0x1170698296268982a59b6d73d5332dd79494e707b798fe132f338982d5)
(k 0xbbc150b6bacc7139c4936cd550c95936798fe389668b98292d5c46aa61a30556519a6a42c489bcacd192a2f3b26e79ac295a1707))
(b 203
(b 75
(k 0xed4da6adf344d538c71a5e2b93e3d91a30abcf30b135537828b32bd11799ee6d9a220b3b42cf343c87c44c155e56d7035676e382823db66ac1656445e668982e7)
(k 0xfe8f28cc112b154bb53d1e51a166a8718f651bb46b484f30f795aa688a4279a3d3635d82186f336cdf599848d))
(k 0x6dc4507076a8ca29b1fcc121676aae839ae078d560a6435e2244507769820e7469aa6ba649a4441c5ae3da22990c32bcbb14d328d18847a6cc1235574464b7d)))))
(b 171
(k 0x37ceb17590a0e2c8e2948bf354e34ad29889d6ad1ea594f51cc9f999d65fa2e94823c9b399eb336facc92899adcaf6aa567683fd66759cd274edbe839c705)
(b 195
(k 0x30c94ad038a0ad936e2345535691b2305113ce0a6fa0e1e6d72fc144d72649f37c627d59a8739)
(k 0x1c617452841b27fa568c9c521a6a4afb07164e3688a325b9332bc85095c45ae97a66613fc0c32b6b9b2a19cc14992b4f5)))))
(b 95
k0
(b 163
(b 116
(k 0x216b341421709599d65195a82b65151a47d9fe76a7a92a1616e7da67133b5294acff59955035abc8f8996268cd51b42d294960adb31c187217da2a86a6a6399ed5)
(b 110
(k 0x68adc2dc873194639895a8d031cd3658b7c53e267fa1658936db11357c462350533c72849133d882adcdf0cf9ec2616d9)
(b 112
(k 0x1353ecaf2147d2448f28d0d365151532be2242cd70e4698398246a1a23ceb1ed0742db305)
(k 0x4360a0f6c742d474cd36df36c913641bdbe6ca0ac141c6cac40df15519f6828854e50539d07454f7658d56786132c7b3558eaf))))
(b 175
(k 0x272f34ad4d1055796e2226941cb326d7f351542cde64dc8448535579a28290e8bb7c9a962579573cd7ee3)
(b 187
(k 0x12b51cfb2b44347d59cf426697899aecf0af9a9e64da7e215c6868599ccc11e6b72c5b305)
(k 0x5f924c73ec4cc926fa9a34aea3c9aecf1b216ed937caf9ac14349b66c868b7ceb3649f830b45b2798f2b341cfb3d2ca639f624aa6acd0a1bf33568b34e54741d9f21))))))))),
(b 148
(b 152
(b 174
(k 0xc521d1f2a49956c62a6cb709196a3a8da728f)
(b 166
(k 0x167a3c74ed1476296a13aad4ac993b50635894d6d3e4d90f0d)
(b 178
(k 0x47c13d86a05ae4391ef927503)
(k 0x4f93a10f012a499056be6968f14d4ed5b80a1e7ea0a9f6bc7cc340c23d5a80a0a4150d56d4b4f82763e8326ca5b068b18c6f51c435162d86e8ea320e932ded1d82a0627a3da32b))))
(b 112
(b 174
(b 165
(k 0x812ac26b5b14d1d4ccee8d47ca913a549154750d8f9f28710e408de228a0aa63a22a550a42abe4890623bad46f4688fc3511474d28f)
(k 0x11f2ac8f2349d25a809f26ba0f0f081a362adb1528091a3b90248a1a7691e2342ac8d308de8f245f31d))
(b 166
(b 104
(k 0x9f4746f3e407e83a1c14ed43c10e834688a8793e2f9122244320c87379231f)
(k 0xd6a920c9111d3389ba1b054b4c5474ee8ca3e2631f3b50d43a749521a828a5c3c674345f1beb68e90f36c4312c8717c159be3e9f))
(b 153
k0
(b 178
(k 0x869d31f4b5154453947450d524fa3e68956f936d030b54f8875495a96a7a7c95e10d329131f20d566098347c47e66b9a1cf93451f05)
(k 0x11f4ec8795682a2254a5e8093a13b013f5051bc78a76a59d27e9f237a7caf04550e0aa59d287aae3ed7)))))
(b 137
(b 166
(k 0x4352d404ed43d1920a11b4586a5a44ab427d6aaea8a9aa5a28f2d86cc44dd134388d5aa1a76861ccced4ad2f19d1f4f92b50d0f47d5715)
(k 0x56a3c9926c47a7c8314d02daac6b43d3e9fa2b014ce3e25b0f15999a5f1f82a32d714d868aca230d4b4c12a51d82a071b0469ae2a4551d1332d3051126ca9829152ac9d26ca9809db13))
(b 117
(k 0xf97ea0513132035a651647b44832a4e986a1e0ce8d80a747509995e3681a268fa0e41cfda588f99c8b2248f266fd26e1eab)
(b 97
(k 0x23f3346d0d23a96a6b0740c2671126e0a9da2613171c1513245013b65a2a7054b52b4351d3b5134041e26b4c54d4f922d78f8264d69f12f86a3e4fb151d0de86a5a4fa66aaa6a13f1f8ecc60f0f)
(k 0x1551318391e41d2d23dc70508fa5a5ef915b4fa2aed0adc1e2a7cc4c0b68f54c7eab7074c5c6a3a76a1a36a588aa351d41e26078b8cb633a7c990b647aac6f2bdaf1f))))))
(b 172
(b 134
(b 180
(b 98
(k 0x67054ad4860f8ea7b2c49d23c38d4b2a53a0bea94e5123aa2a5b040ba6962469d838f6478ce8a9ac0b281224b65888d35956378beb7)
(k 0x16e8d254af08d8092271aac299524495e16a6714d154c92220e671d4914e86516489245567f06156a72989fa54a2a8f0af3092a5990a488594e4af42d320b2891fcdb184ad10711add527b))
(b 168
(k 0x12341d154ec0e7074f8ff6f2868695f3313b4ebec41d3e54a667ca764c8f9456862dd07868fb265827b0d65a93e449624a9f6548839dcb14e875274892a4e6b3)
(b 160
(k 0x9fa250503acfdf282d0c91274449f23aa72808a63993b13)
(k 0x13a95c448d4ed493f4c144ca943407b11be68680a52958ad27d394ae0aeb1564492a4c9164f90d999c64e9220eac1434b1959314cd0d414b13f4ad4a52f07b4c96e5890a4595a48c562707))))
(b 190
(b 166
(b 78
(k 0xb725444d12ad42c91a2a85a64c52442dc8976a1aaa8e262a7c1ade298a168e84fd6d0b4be1a9d)
(b 85
(k 0x50d5d44d1f4c51d545555d44be0a85a622aa89275db45)
(k 0x22b4318a6da160d6338e69f5b8218d69f26c9114c8b4ebc416e6f19d563d9366292256843224b71ad3e2bb754d4bac346f4244d8e61b8d645a6284d153a69)))
(b 112
(k 0x899ad0b19c549ec531cc77)
(b 76
(k 0x18272a568cc6c599870b434ed09d3060a4f84ea349b2a5cae3109609a6969668a95313)
(b 85
(k 0x414b33b4426273b50d0b0fd3b61274a3278d24829b6d30a0c15c65591ea9a3a3c51d4253a6d9fb1f)
(b 103
(k 0xae7b1bcdb45c086c111cf64693a4091669)
(b 175
(k 0x2abc6b29fc7d314edc6892b4c32ccd336cc1)
(k 0x21b034249f2ccfd2bcf112f78a6a26311304b384ce481a9672a3288a3a84a169682355ee53044ae2286a5a60a74d33b6ba3950948d0b34d1d2d67261)))))))
(b 155
(b 166
(k 0x2029f2b4852647f22a8598a4553927e3e8914cb112b7695a62a3e2cc6718c4347c9185a744368e7683b4d69f42d0d2c4abada3eb7)
(k 0x2224da5ae525a9d2349f09cbed86428cea9a968f82274b0b275671b0adcb48f09d96a0a8584fc563e67a9888a750d61b8cb7))
(b 106
(k 0x12b72b0c671dd7358d5320a3b986e32dc0f72d3b606a3a1622c531fcb142df60453d866848ce892de3f2313b8a9fa6da0aa3a3e1f73951d1f52c469f2549369dc55120ce85a348f47d6f13)
(b 176
(k 0x2ce36fb38d474555b1dc67019eb6ab2993e1674f35963232dc51df22871582a62769214042262a80a5aed466b707)
(b 85
(b 197
(b 166
(k 0x16f134a5552171d3142a289a1a168fbe4adc24899627ca329b91f85abaa3a629785d5139fa1adf15)
(k 0x2131f85acd0530ce33b5150e985a0a4151d8fa2b233e42d5d684a6a8291259aaa2de2a11e44d0cb72c4ed2cc7542df313))
(k 0x7eacdf68fc6c8fb8ceb1dc80a3a9da2a8fa127294d47535273092448f75c4c4065298a16848fd1752bc05098fa2b23))
(k 0x123305492ccb7454f92129ca2a5b8fb7c885d2d5d2747359c4c0998ac4d664faa25b98a5893a6254358495245210bbc4e2b394249dad96156ced4353107743115a9a927193a48cde8f07)))))))
(b 152
(b 134
(b 180
(k 0x52d1b2d429b1b95a430936d051692a63a82a72fb3f42cdfa589324f8a952e124eade9c93982ba406343adc854ad3a296833f552598db64d2b46c1d5062d8d63dd2d3f01)
(k 0x12b14c3ecd615a811fc7521c912996f2f27c82854c050910157df34b95a32276364360e237197da0c84a568ca5e3e6267ea462271d4ae0e48d2f44c2663b074260ab1))
(k 0x24303414475f682c8d3b2429c9628ec4d090fb3a6329e9a69a858d1d1f84a3b1b11d58a0a76c1c29a066182c60a94c0521466464e52189a134f))
(b 166
(b 137
(b 180
(b 134
(k 0x22ab52b50b2cc246493d8d65b9029f0ada1c7f219063185ac764686831aa5394062aab1019aa3a98a165a8b541a429d)
(k 0x55c551d0698a96e43a1698a133304fc053942d31dea66969393b62af11024c9524e834a351d4396606346add5717))
(b 188
(k 0x234a92644549929b5c9d26c9f1158696e4f89f85936f145c43646a1a0a8990d4561733)
(k 0x234851a4a92747b27c9ba1a859524eb5c8ca1a789ae8b9da21a9d27ca945e160993499c7b25256952d72749f41d7c86a2e7888ac4ced4b50926d234ae6703)))
(b 112
(b 165
(b 180
(k 0x157454cc9f21c9d04ea7caba0bc43793a419121a50e4fc5c5d4895593eaca5e8a962224b118c832d53ad7)
(k 0x274409563793e549cced13e137299a53a54ac43b9566b8d24494154962137299dc874e93f2f))
(k 0x832ac9f13389a172f1174693eb122e4e91527c9d6b92255a671f1563793a15b8bace5357d624ce5e1bcab3c4852741bd564e90f1727e3f1d))
(b 117
(b 134
(k 0x9d07f559f68593a8314c299324ecbcb30a94190e14cab20d324a841c253a7e9231f06f4e92219c91204874249d4c92ab1)
(k 0x2069d1cd5f20c13b0b4c5234c8deb110359a5e2471f10d5f3f52f0878a906a912284a3a9d34ccc46a4654a3a48852e171d4e92a2acb120d1d24420e3a589a53317))
(b 97
(k 0xa5abe6b8858fc748b314af9e2a39f68e8694bcc556d31999ae26671a3b31314d18fc2451e1a23b1f43666828c641962117018b818d5641c7c8b2c5af23)
(k 0x4cddb2f20d174dc4ce268ba5678c0c25e995077a22e66a3a468e84fad4a92ae2e7e86d2a4616bc7c4bde28f9628e898c7dae7f)))))
(b 164
(b 182
(b 106
(k 0x3fa64852a49522c7522a9687dced2d9cb941ddd23f90e35adc21536458d20db0d4c8ea22a7b26d3327a8aa2653468504c7154b4e94263edb)
(b 85
(k 0xd3092742833b525cb391fc80cac47e2b052dc9e869c7d1944e2aa4b6c53d3a69b0285a929589d52c7f36d334263ee9)
(k 0x14c9f1ac2ce828b0ab2b84c98ca94389e274a94593e275092dc2135bab9a7054f4e54e49dc2ced098ba7231f999a44595a4c93a5b93e7d8adc3482cb42ceaf15a0905425315ccb742e6677)))
(b 174
(b 112
(k 0x2668f1ec891dc0d2a98aa5a11fa0c552d5793b050692755206557c54a946846952af214549a51edb)
(b 137
(k 0x56a24ab2349909922696af26cb52a4358ee4366623d872346b5793715)
(k 0x829323593654916505334ec242662a359224d93a54b041a62a4ca5a52d1b4065622d332bc999a47b24457029abdf6598f6ada9e99d2e72e5)))
(b 178
(b 137
(k 0x55d0d5b14caf30c5727c3c6ce95835abc85a1a3c42a871f22aad9caa18b74563e95a1733)
(k 0x85a7450cfe0f14cacc69358aee53053347cb711f84a7a98a967c982e90612b8fe262a1bc5172bc6934533729832b11f78a2a699f29ea5a0d28f1fd1f344c12de1305))
(k 0x3955f152dd214648545c27315729824260a2356e8fae674ccc478e53c41cb5f61ccc866091930cc152cdb0ed849cb332b8394a6af20c8542c4e95e42b44ff2b))))
(b 160
(b 147
(k 0x1529da1cb33453310b58c4c418fe598f6918869fcac558e26088d4e913548fe5995e8b246548a61231345cd11a4e32832358854a1d231fe5e99)
(b 117
(k 0x8ea46b120d151cc42e5e55abe9f9328f906918e920d1d54967330a6418e654a2a08b41962ab274a991c5c08a8982a261a5094e9f220c534e5524a909454834c922d7)
(b 167
(k 0xa920c22e4621a964190e689331f1325791e559529d90a13253918f942c2a5fa41c7d056b9fc2ce3298a4695a7e1a273859622a63e9d)
(k 0x22d2d14534aba4896b1d0578d8ee78947998a791a732a5ae8bba4132836b8ee2996262a0220c3fa8299a2f1f1dd0b2c5d323))))
(b 168
(b 137
(k 0x91ba411589d6d628f8e9456828507359906919863ba2717059c7cb18dbc448dd297ccc47e2a8491a5893a5695290827e3f3522491aa4c14354945602d7)
(b 151
(k 0x52e3f232cc2c55e599fc20b193c5334de360a5d050b1f20d33918ee9d04e9cd1f439623b966c1033ac4af27e3611f40ac49d20c7b27e46b7)
(b 165
(k 0xa9274608b1305414f5334fd1f8dc25234042a6261826747e3680a46b7)
(k 0x14189c54d72cc9d464c147c2cd628fc6d330e53d9668f93a3f8b31851f84a672b23660a6e4eade59a3e1531584a331d48c484ed3c51b7288abc53d56d1f4861299a4699))))
(k 0x162a1a5686b949d22a99afea78a658c2416315729828ba8e99a5f1313f4cd2d306467e8a952d2d48427d0a9d1d40873f22e662a5ae4c9e315306131f))))))))⟩,
⟨(b 142
(b 90
(b 180
(b 163
(k 0x4d51b4bd2159d230dda3d4d1d45c169a6cbd355f5ce87aa64bd6354d7d8baef2b)
(k 0x3a46f4ace73848b0959a4dd5060a818375476743d2b7c9842074d349eaa9a125ccf5171f273a1e84a2e7ac742b60a8ba567c88d4152b3e5ce76c344c815e9ab921df23a99e87a3a869da91))
(b 186
(b 159
(k 0x3f49baca244617e88ae754c5765f0f4051d)
(b 163
(k 0x1091d48d0c4891091a62e3aa462e48d24c75879e43aa44a68423a94a2285562efd5dd2354d473bcd261)
(b 161
(k 0x21e8ba4a253c9930d1ce76ac21270f214dd39d65a6a7a710b98c982604ed3aa3a54a441c6a2a6a669294d429ce23692aa485114edb2854c3525076cce1e6ed370261)
(k 0x3131724d4d33c575da8b8ed8ea7b0939c43d8f236ee91a2e0eb3d63d0d679175346133eca0c3178ec1491))))
(b 144
(k 0x1fa91a1a9b39c2834d9f9ea84a7a8e8dd80c6c9113d7e99ec7aca8e89ebf696474f54363717)
(b 192
(b 159
(k 0x71984b95050f0e97394d879c4536064c95387a442e61f1d43501)
(b 165
(k 0x3aa82771a5652828d9c6778d21817eccce33bd1b39cc291d34a0a4677cf4184ee8da7aa791b73c349ac051d11b86ac29ea0231f1d4f581596d717)
(k 0x14f42a3281a4b0f46d173bc8ba668eab7014f4f5206779d27394e5051787a330d)))
(b 198
(k 0x4cd051948aaa9ca621de73a6e1b033b4206a0a6ce291a2e4fccf5067a06956a6e1a45e3b053d404cd0522e91a53981a3a54c912d71d4353f4be1e8d9c6f9)
(k 0x505230343c714750d10545d013e50d8d962244a714d476a691be50d3be1f4f))))))
(b 110
(b 85
(k 0xfd17d3d20c6b38446906708ae9e9fa711f258887d3cf98f9da9b80fef7a7a7a4170870bdca72c65646ccb1bc830d6614ac591c6171d)
(b 141
(k 0x1566b384e30b2c4a73f4226166491a1653b1d1175391d8591d8f87ec5d074edc301)
(k 0x872168d22c83384234be18f41bf48d95a3e4c93a2970d1169d8fd95b851b269df17035c7c73549563f94658932b9)))
(b 100
(b 78
(b 168
(k 0x19b091538c29ca2e4cd2d3310eb28c28bbbd0d20297ad68e96229a61475da98a1b2b)
(k 0xeb0f40d4f45cef0ef3fa2e9d96291a0f370ea8e92291a0a7ca1a71a1e77860c04e92143b4ea914344754d76a1a60985fb2b))
(b 102
(k 0x45c990611e47e2f8a24990a871fc46e02488a29d84ae9a6112b3f64a91114be3f9d42c8a24c8aa1883aa4c45264c28e95242859374851d5226f)
(b 144
(k 0x12b02f6e8b6959fa42a1d4b4ec9319c425414ad0e3aac609b1730e76a597c42dba49a567e9fc42c5e7ea7687a66b588e20ecf45d1d8d85962efd476566f)
(b 108
(k 0x871d491144a511499)
(k 0x2147f23ab3a6276a1a77a82a5a1c2568730a3a0b26148a1aa09bc061ad8ff1f6e90a1ba8733c312147f95a0c8fa568e871c7dba3f88715c7f42860a451f1445d2646511c8511d529fd729b)))))
(b 95
(b 91
(k 0x46d4e14f1f4adee1843f1347f5051b859de59141a39ee10af74659e7784dbbcaea42b0a82f746c9451d1f14c7719d366190e3bd62b9)
(b 171
(k 0x7739c42d2b8baea8da9e3f9ce59504459c6778fe95a36282f724d1f4e99325)
(k 0x183611ac8326ce1031978ee42972a099e29d2f33d6106cb06828f9c68da56779c3250694dae4c33d2c45ca6e82a56609625852b7086f46c7f50c670852c9735b8586f19c8b12b5c9fe3f1d)))
(b 125
(b 102
(k 0x9dbb51f808a28b04d80a34312b4890de2028722cd21f912a91da9e93b1fd2b8ea36aea141dd1b24c7e2168747c0fc530f64a809d4be46c310fc773f91b1dc934ad1f1da18a15071c2a1b74de91)
(k 0x6920d52439c223a4c6722c770eeab1fc1fe3a37a1a548959e48722c751dd5b1fc678088b1dc7547c53024a251f5c8ea3b9bd229b))
(b 105
(b 102
(k 0x4acc2693f4591bca91148d14a0c51a3788a4ec340be37a348b0fcf2449265493b0104d468a291)
(b 144
(k 0x8322c6f234a939c8524459c8e236372450107eccc2f2b378ae93)
(b 96
(k 0x71c3d0b1a42360b4306923cac3c9521150a489430d2228af1f4353330b2c435ee87a0a228453f45730a567729a06928cce1a5c895d4e02172614894d4048d2463e6f)
(k 0xde32cee87a56398ce2f86f1417ba56184913797c5710da0a1e95a0a989dd2661c2c499968591a488ee61837cccc395a0c8b))))
(b 179
(k 0x14d367f1dce12c4a7067308a63ba562c90653b0c26e7e8baba9ea5733)
(k 0xb911f15e820ce7f29c833484dcddfb4d1141373576b1234a1226cc31fe82127419e9fa47cfd2c428225299a44d9628d2969a71))))))))
(b 146
(b 122
(b 90
(b 190
(k 0x14d87a7a95a1aaa992fd3a45051b9ba468f93aa1ace9584eaee1a2cf238ea7b05)
(k 0x2476350c670620dc6722ce738833b9c5b075b1aa63730d148f8ce3b8a69850d476467f06786ac62574d47e466ea3b0f0ae748b93a5f28e892c8d411d5fa91))
(b 105
(b 91
(k 0x1dc9b1ad1d1368f8d6799ce55906f715ee1)
(b 67
(k 0x1c27b22470a663ba4ca52ac999de799433ba568387b214772e5869b)
(k 0x4d9e42154d7ba562caaa5488a14322a149d47e0a1274d709c4469524983c9ec831dd3b0d133709363b906468c3124595350b1d)))
(b 85
(k 0x79a6e9b47cbb294fb16279a3e1873756d2b5f50f4ccbb47c505e6959338f96226cbb2c51f34d360a709c42ee3e29b2322499c2454d060b1d23e91)
(k 0x438d63babcab4acbb24c47d5e234185364491aa930c751fc8b0537085e238e7419e62c50d184f33ba760a7b))))
(b 157
(b 171
(k 0xb945ab487a868f11e9321c7f28c2b6467b9469d03fae4c224a2e247516064a99)
(k 0x8ccdd3150cf938423ee73862223e9946ce93dc79384a32c48d9290a3888f0f47109979936611e4a32c5733d143549c29ea624dd0f45c8bd0de6161a0c8d43246a1b9c7f45e3f1d))
(b 167
(b 179
(k 0x11f3395aa411f3396d529ca24991fc4cdda3888a54899c7c832ecdd385261db33164dd4e4fe8511fa6a8270b129ba6211f99c15da9c8bcc1539a1861c5d0f48d1f41ec29d)
(b 75
(k 0x214feb93a561256b088b9f705a19da70867165613b4fe415414acbf38499bb53b5d3f449a6e8f895becf304299cff1fa183b61f2b2ed3d5554304eafd1ea09faf307ed651e1fd2b8293b1f99a474d)
(k 0x6eddcfd58539013b5579a3e66b0a3270ace266f32b4fba183dbb4ad28c1ee665f9fa8f386561367eccd6b504a32b49d48e3e11f498741fd0ab93841c28534ce5610a36ec467a61)))
(b 172
(b 97
(b 90
(k 0x584fb105a6c8d0d3b49ba460ae911a4510b31d2a5e686cccef)
(k 0x4ad333dc48a668fa467b823c8cf779abc14dc23fa560f6ad4d92651b0c29a3e579223ed264daec4169a86899c14ef9ba3a15e991ed4d2c553435e677))
(k 0x8f99a4648cac6b01c69b0599976c1ac7370ad82a56e13dc4acbb19d23a69222edef1f02fb339ca3de67b9da7083de7f1f38448d5e54d5599bcd2ba682b71f63e66b1aa6f33ed5541e3a89))
(b 177
(k 0xf73ec3debe5d9f697d0c54a9a48a1a4d848d527147caca69de869233729aa1a6686a0a0dd1b4cdef1f0f72c84c9648f494b13bcf3488c2828a1c6cfb47cf311f3abdc91a68c4914a95361a9d)
(k 0x20af34ac959ee23ef33852b4ca447991e709574bd2b5860b4d05dc1ec2958a2b756930d3379a6e0b29326aaaa9b335060b1d125829ee79a9a414995d9053be570d))))))
(b 144
(b 122
(b 110
(k 0x59e3af712b4e8fe85b750d43d014945b03dbdc75114574e8ba2f8ce0f6ad17c711d47f4690a3590eaf)
(b 90
(k 0x79c6c79a1e48a4a429ce9db0c5719ca70694d9ce9fa37331696ea1e849ea7ea5606182b7491564c9215e723)
(b 105
(k 0xd2428f69b39ca52248d2443d8de3588e42912488ce034cad3a7b1e45d0928d1d48550c917babc4ae460f69d1cc4713c8519c917ba4c10a9b99912469264889b24c61214911d55ea7)
(k 0x13356d4339d233ccdd4ec91a6648d338ea1e8529d01))))
(b 158
(k 0x851ecb310a278fea724414e9d4cb04932bc46d4e4290e3f9662233d4349dc051b5799ef5)
(b 118
(b 182
(k 0x1330fc8513c6728c7b4acb30b379936959fc034e2dbaf345d3a539fa8690d45dea8f)
(k 0x4e90a57a2e809830942c0d3014e9fb0f39c1ed5e9ba9656c584f64dabd2b878a34248553917609cf073d42567f479464ca6e54982a590a09953c5c75215eb1b))
(k 0x20244b76128783aa8c9b21499054c75124d946429330f21d5e489820d29eab6809220d33d406371706f4761e9ea02dd39c4ca1243abd4f07))))
(b 136
(b 102
(b 158
(k 0x22c305323a91a3788d24499a5a664665677101678ce4c9a446636a1a1695a4c2361aa19264490d4c96295abc42e3a58aaa92a46246327aa5685)
(k 0x10b0942c912b5171055da568f9667aa1287a028ea1b23091a7aafa82fb82a327c922808b33061686c6c2826f488d2147012450b8b95206291404a91e5ba23b3942d5d50ced4f50b07))
(b 117
(k 0x26e95ccd5345c4d8f3106278df2b4ed1b3d53224d1ec3)
(b 157
(k 0x5dbccaf3bd0d4ed0b21a588469fc57a4ca920cb126e16f7)
(k 0xd6f730c8f11d5780ff5b8eacde68693658a0e23ef341c915da566191f0f4dc7da66162af0939595e5dccdde8082be9aef1d50148d1d5981268f7dcad8647e0f09))))
(b 166
(k 0xaf0a61229942d1f57916519064d9620919fa64b32b5769d054bcd2215a91274a95d962b740450d229ba5698a3a80a9c1019ba86a75681ee56ad1664e9231d79962cb)
(b 122
(k 0xa1c8d0547c8ea4613547e032395a8674a068f2829c89d8e92230c5690e48a3a8f09d2890a30986b39584e984e94850f2442746161a4222a3e48c7646f3)
(b 118
(k 0x10195a9d19024e86af45d5391a1627a87a3c8355519534a924441a4623c8384a1e48a169301a67a848f51e42922a795bed37047a3b0915a5988ec146147c8d3af3)
(k 0x8fc25233cd0314d4e9228194e276128ea020ad29a3ca70d69090e8bd0c74c7c4894e80d9c3094e3f8f72b09157952848614751f43c914ebce46bb)))))))),
(b 151
(b 146
(b 182
(b 103
(b 90
(k 0x8b9b54d4bc29b2d8fa8c66a9aa7a4a97ccca6a669c99a96bbc6099a21b41a6a5f0f)
(k 0x6937c93212659125d9a62c4bb96a14a69627f936a306986a5a5890a5782ee1f252bc933869a66883cdd2d55dfe7b))
(b 95
(k 0x92c34bb16a929867f976589ecaf2e436992a190a0c33d9ca345d9627f8ea3f95e9f08f9fe5b2f)
(b 111
(k 0x4f4f73924b0d424b9099ce4c947846a837d42b347f93923c859781867264c7e834d)
(k 0x930ee7f956c126cc32ec4785dd341d494d3448f22ca94b12e42c4b91ed1a0c999a1e8f2ed4a0894dae49f08f46ac50acd))))
(b 172
(b 203
(k 0x64ad46125c890a0a3cbb999864b89323ca34f9dea92e4324ff2ee665c952588b12d5be85)
(k 0x1faa91fe979125ca4a6483fd825da7cef54cb4b52564fa5f0d0995daae64a5e58b4c11efd999be3a9314946faae9f4bc9742a0ecd))
(b 180
(b 142
(k 0x5348903ad3682b53249f26410b25669524cac4b9)
(k 0x99cfca18a6d0c979faae2a4224a9479365c9774d99c2507030d048927ca3a687399c970935493292ccd072e65ac113e338a6bf4e269aaa27298a260eff))
(k 0x25b3728686a82928cd435256fa5f2b2864cd3f39e3270c1c4b49f99a72928992a46727d073361aff1266f866ad499306620e2c12a50d176cd34d3f17))))
(b 142
(b 111
(b 161
(k 0x85c1ca44950a478a2188e33d)
(b 152
(k 0x133294932a42154e709625c95277acd014349ea46869de99051ddf2585a469da0e083549276741e56a324e4650d49ce795a6e29a6110aa949d019196e8f)
(b 89
(k 0x504595d4a91c48516542952778a0c7d2343d1747b34a2a6294a7254aeb011fe5491f4ad0f23f231d51e2830f47d0b4d)
(k 0x2b70b41d173fcef10a23c5193685a68fa5488a4c892a3d4d2661a4ac4990a54c2d3143428cc21e8ba109534d4f4e20ea9b2a4a3194b307f3a94e49859519627f9528566d0501))))
(b 118
(k 0x8f3fc27e85ac23dae9253bd0b308da5c838a6c8329cff9ca64e70ff4190e4fa1649824dde739ec9f4d94e0617e93f0f434eb09f86c5ca69726ec8d1ea9)
(b 167
(k 0x1669f09593e85325171a59a5ba941de9b2c4a347cff6696e7e8f2b92ac479568687158972991ba588c22151f4acdd23eff96827e6651accef43d9a4b53350e1aa9)
(b 104
(k 0x479128d1a4b90ce21f373fd1e8590aa90c18593e96a1a7f96299)
(k 0x106b326c3bd32b145cfd27cb7077c64d3428c23c93260877c347793f0f49c534d2669a680c8d52494a5334c922449646c1132b92de7a8f)))))
(b 144
(k 0xb5a694e8f1fc974e47ea1629ab523c894f52f4ce46cb27caf04cb05864495f0734c246a94bd1e4c95e399272652d226122468f27c7b46491a1a30a6586089a6c8d011d4fd4356aff)
(b 136
(k 0x1830b0c0c2ceb4c8a7216428c30934c29cceb55dc8c60a329793346612152bb27c9b2bcb124cc191a16ef)
(b 131
k0
(b 162
(k 0x335124c95661a9a29d0954a7cb512f80a125a82154eb52349f2a5071ecb32ad9aa6adc99a0255d594055623ca92ac99978a6cbd27849572cc8f1fd2f555094056a07b75aa5012e58723)
(k 0x1416598723021d525c9665aa3e466596e85bace70b55b848eba9ead49f30dd707)))))))
(b 163
(b 111
(b 142
(b 179
(k 0x8913fbaa46612dd6916e91946858ee389669d)
(k 0x49a748f93f919ce8f0b72b44a0d3692cd552b5523a8750c4ed07fe0e6277a468ba3caa608ef48cb341cb739c774ea34a310b498ef27e8f4ecb39297207791d75333b53d2e4739596e839ceeb))
(b 162
(b 141
(k 0x4bd5eb711fa6a2e97a3c7128cb313a13aa6cbc93224bf45c8da28bb93b518e84eaa4c99aab44dd1d4bc8faaab2a692f9caba0c944a352f1371ba766b23)
(k 0x19d66a7a9a0a9a8c45290d31d11d83cc42ee949861b4d03d325123acd55ae1))
(k 0x4fe1e8ea5ee199a16cb2625396e65c1cc11338f9cef74acef05dc1caf4acf71ec7f3bdb323030ab576539c2998d251926479ceeb)))
(b 103
(b 188
(k 0x1ba46b6d0d34c6524cc91a4324a234a7437586a3123779ce8fa1e659c208373b0cbb32cd348dfe7b196759ce246db2bcc37f81a5a723779b28f)
(b 118
(b 141
(k 0x27d1b365231174f91b85a5a3da4695b7ce711a9191e07da6c452345d3eff)
(k 0x29ccb4d517304eb12b52a16df07fa355e4f9c28584fbfc833bcbb42cad83b6c48d065691e85b643bceb479065393632a16d3))
(b 209
(k 0x99a1e8d9de9184fbfce13bd127590f3fd233ad176da3c2be0e15eb323c8a868b328857acd4a1657facc22eff385669f6e845d1eb72bcbb1c4d29d)
(k 0x7b26cdf1ac831c4b129cab095a2edf4e9237f95e77a3ca3))))
(b 97
k0
(b 117
k0
(b 123
(k 0x5bae49f294e7095a3ced41dde7382cd23529546d1e43cab5fe7bb6c295663c9126e96edf)
(k 0x14ec32c95e1feb34481de8f91c950b2dcc2136c33fcf264a943fcd27789275a4613365a24491a5567c99213544bfd6348c9746cef1ff0729e5ead))))))
(b 103
(b 187
(b 167
(b 154
(k 0x15f2379a566c9040616d9ee562b9e6579d697a9447a4a42bf46fb1e9bc34ff)
(k 0x1b26ec8ce108f8d89295e9f5750d3754108f4990afd87b8d033acff1257e936529726ca1a7184fa770f15a879628fa472b1fb1b38dba1baa2c9d1f38dfedf))
(b 146
(k 0x4dd4d274933fc375627c94143cce8e90723042aed124e84cb9cf924d829f2364ad337386f9471b41c8548df266bf49292661962579727399aef)
(b 118
(k 0x91a56df3cd070fd6ea46a0aca13e7fb74932e66e4c95604eb755aff73c34ef47446d374adbe75a0610abb23d374acdf3fc8377a0e6c9e6d3)
(k 0x594d939c0dd59bce0e2568f6f82256edd23dfeab3bc4ccff29dba659a691923779b20ad86b760f2f))))
(b 131
(b 193
(k 0xb56faaa6ca0e77a245ac64072855a8da1ed046fa1e30a465596e758216393e88a468c2df46c61bbcb7a0a3325)
(b 205
(b 172
(k 0xab3fd0d1414d50a3d9662b512b524a539767fb0c4955a5d9623593ee3)
(k 0xeb1fe5a8a73fd2b618c3184dd11e619461c33f42d04898d8853fc8303ed547230ad4891a5592ac18506e31b6aaa3aa0a564495a283356e9fa75a3e66df1869792f2d4c32be3a718ff869bb07))
(k 0x15647ad2df3bd0f)))
(b 171
(b 199
(b 142
(b 71
(k 0x4993e4b90646ab4c11c4992ac53d6e958c7c3cff39d17568668c2b52b4ba1072b609568f)
(b 148
(k 0x15a4c936c32d4c115a38a56669820e3a0c6d2745d1d4acc28f)
(k 0x275663dcdd092651d14cab27c295664f91b5351e46bf40e2ada68826696e26d56931411c829a7cb75954d4e8fd55c535361271956dd)))
(b 148
(k 0x616591e53da4b73ac0e51d7f96e75d5423d96439ee839d6539874104fccd2b47936c1)
(k 0x38c4cd966e9fa799b214d65a5c9f30c670c395a82abbf5c70f2dceb0ff4ea82579722dcff30ce36e957073dc0bb34c26669284ce566597337719feef)))
(b 205
(b 142
(b 71
(k 0x41ad4c12ac19a56ad4613061e9386695a95ad6666ca3cb7)
(k 0x14afd1ec9f2742d5fa4f9065b99a282b538d5a930715aaae369c653c9b4fc3dcad8666b9c08d9bd54616188f20c28ab49b39cb74e956dd))
(k 0x1337fa1e8da0e6c9d6b5374196ad709d6839b249b0cab034c1d5a61827dceff6e887945076ca74c104fa75fea09824ccc183a366c8a6ccc9d27cc11c24e8c265982504c12769b2341e1ee3))
(k 0x1cedf3650f11b59e9ac2aca3fe5e55da4ef0cb375ce23b33374ab6fdd41438bccd0f534cb3bdbf09)))
(b 123
(b 142
(k 0xb745c5450f9aaaeb2a72a69467ca324d4693fc89a2ad211f3f8e9deb523aa2a1e42892a3c9726d5a589de4fb8cba8d2939fe878c92d672519de022b255a9329427ec956a56589a44ae164fb768b09)
(k 0x87cd479a5e479ba77895bbe12db325391fe77892c8c892ecb13fc9787a0ee3))
(b 179
(b 199
(k 0x23ce12248329d07274c13acd911edf42cb712b7183fe5699bf53f50d4d47d0b6fc24db)
(k 0xdf08f739b28d8e36fad41a4ff6fc2430dbe83a827393332d1b304eb11b91b6451972389ce7f8d242b7d6b51))
(b 167
(b 203
(k 0x47c11f2b4990a5cc3caf3741a48e57a5e4fa826e9c31b12b48dde14b1b6c90b6f9c3393fc0e38fc3d0b3acf3a29b29287ec3d0b364b3375033863691a7212b47a4caf3f541494b9779fe61)
(k 0x85ad4fd93b7cd9256ef0df7e8d24fa827f9c31b12377a16799fea09d64f9c339))
(k 0x246dfa0ce51939d1b36c8f9ba8da1e273195050b43d1b0ad498d21cf45375414e51e616f9b74d)))))))
(b 121
(b 131
(k 0x26469574895694a96962df41c8d8692ea34ab4491c4f91f4a513e8ba7e9193d85a65be79aaced43c0df4cbfd3e3394652962419de2250f24c46d1e589fe0e469a0b7d5ae3)
(b 123
(b 142
(b 111
(k 0x5d2cd1aa7046c9682851c509061424d23896645ab417545449de47612568830b30b3fc8f0ba34ab68299)
(k 0x23ca7234849fea526c931e4711ec9908516499849453b4ff23d12308f246acc2ea9a9a6827cad2968ba9dd3324c851844fcc32d2821272b2c4ff47cd23dd1612ad))
(k 0x8997a9d6eff0891dc9192656a3e1e20e33abca52acfd0eead48dfe58b8ceb))
(b 111
(b 179
(k 0x1412b4f74ac24ae35695e53a62ff2dceb365230a2c454e579c66596f071095458d0e88a4268ab4811f3f4c90a45ba8e20c2852750b515dadf)
(k 0x11b6fa1e1fb0f364ef4452548d1f8491b4d13977939145be889ce838e33d0ad46d96838f76c9de2743c8c23893a16c7746a3c5d48a99071a08f24cab5bf0d))
(k 0x13f0b46e7adf4b4e72bcf741c2b5bee3))))
(b 97
(b 148
k0
(k 0x12b06cc3d0a6f90f47cef3096f4d4453d1be85a4621ee340d41256df48cf33fe9a70841b64ef3cce19ece4479b283834d35075696e1bf332bcff495df0d1275350b6f90a568595d579444698396f1d))
(k 0x3bc79165351c6890ff83a7a97ab4494933fdc60fb0f164a73fd86993e4b942439c2961276bbdb6075c254b2b6f9fe425ba21e5dcd420ae48934c91912739fe839be77a95c6cd))))))⟩⟩,
⟨⟨(b 155
(b 118
(b 80
(b 102
(k 0x10f7199e2a8541cb19a64cb246d0b6e9256838ada772916d434acc98a9ba74a0279276359ca409321db0f49ce94cda61fc691e60e9d)
(b 112
(k 0x13b41a745f1fc9f)
(k 0x959fc6d90d4561e8ca027aab4e903aa7274a7db67a932469924295a1929b4e455215194249dba4d1404f54984da0c7f1c6839ad3ab50e272a123f8d17a93a35d092770f404e9464f540d36af)))
(b 70
(k 0x10f07f87a675b3e57b26cd127d432b654e1e64ac68ca1274b8c569363f96ea0ae616adb2dda684a1f1b03fa0e7eaf89f5b9ea1d26db1e7aad4b757d2611b8357d4e56c76a9c474745f35c9f50e1f3b)
(b 190
(k 0x4e932a744483284b72b443d4e359065bc1c20cd6728868495e27c7787895a76b52bd26710d6729ea35d2b46c9f49841a64dd2754e14e5793c9f46e1e9b)
(b 60
(b 210
(k 0x76a9c87a36d34ed013a4f52dc8ea569797e6ba367f27406f4cc3d4e5bc1c4ed2635a9e8d8434f33b4ace92bc4746e1e9b)
(k 0x58c5393a50d2ce91d2878e25696e839af3b2128a9d22a33b49cd73a56387cac8793649a825fc6c20e9d1e4d1a5887b2515719d26b85793b2715376c3d073a6576f))
(b 210
(k 0x2fc93142579ea749acb72b49d0ed4c9429d95a83a9c5788639a36274e94249f46e1e9b0bf2dcbe3f9262b49d27c9335849b4ce34ed072b52f5383c9cc9346c13b0d71a0ea1a370f4d8fc83)
(k 0xff4b50d07))))))
(b 146
(b 121
(k 0x2fd0f284b54247f04e9dc3ca5c9f87a36b119c8fa2a8d9329c9629ba0e1fcbf274b147cad46e1ea7)
(b 97
(k 0x47c29e3e19c775bd5b41c48a86839af1f9cad4ad20e3a42668a48a9e3e418a6bf)
(k 0x539da5897e5cc3c14eaf214978f9f2838fe14248c3c15f0fa997e53b95095c84dc24911e433a323c84a4ceed35d094650a41962a75ac54c523e2331f26d095c942212af08fdad0a2a936a75a98ae9)))
(b 126
(b 112
(k 0x1d3093da8411f42ba542569ea998ce813b4af07f1ecaf428579ec6f4883d9fd2646d3b1ecf51ea9da6648abd1ab5)
(b 111
(k 0x13b41d3edb19d3746d19324851338aa3227dea95a12809928da4c3f88fa33153d5222c50a80a0ea707a9ca324288d0f68f8e33b27deaaf)
(k 0xe94c9630929622a9141d1f09b42ba5b65784da2b3b405634ce1213b48cf5ea8dae4c9)))
(b 134
(b 111
(b 97
(k 0x9f1fc1fc8587a0e4c9362764dc6d0f2447733ce40cf1f87a5701)
(b 121
(k 0x10f7ca7c7f2649b03f9ee1e8f884c7e36a7)
(k 0x504a19628fc3c8919c468aa23e9f2c4cedb27657a3ea1a569b8299d47f224a707cd346226e83d453f76a3edb48a328493b504af24d194249b42c542bc671fca746e1eada564da0f01)))
(k 0x2742c4a714e9ca747f8f9f2839ea6495abf2043b4c94550946d422253b235072b411d12671dd3ab7))
(b 158
(b 106
(k 0x2771513b7493b193b47697262a962673b21450e77152756b0f0d3339034ec9b50c632c47f127a1a627b5abd4bf)
(k 0x1dab9142b7314ad0e95c9920b142c54c9282c390aa59925acb11fdea7910a4692258936e95a842ad47b4cd0303dcee1e5894b5fa627f4ad3aa7))
(b 102
(b 111
(b 97
(k 0x56c3f4ec7b4ac19c869d9226f46c19e1e9987e5ba5e0872f3d95a589069f)
(k 0x2356ec91eab1858ced274dcce8da14db1398d9ea13f0f2fc831bd1b33a441699dc54277778a93e75225418797e6d90f2c51f7a90679))
(k 0x5fa5cb7204f524476b251b014d12429bc4bc869f5b8671bc9116447e021bc673b68a8928420d3e95a968da657e9d))
(k 0x1e4123755aa8a5698a9d08fa1b0f4c56a274b55fbd41754e61e7a97e915ab6c25e773d8ce8f8ad99d055897eb7)))))))
(b 105
(b 180
(b 146
(k 0x11569c149d474e52e4bf1155a87ca151735c876493aa7)
(b 106
(k 0x14f21314f5345012e4455ae91905264a727dbe7aad4bf)
(k 0x152b539440a364392edf27421cbed11526f9a66493a83854c05726897e1be6bcad3b19c215f2549224ea8280c6d6aa70d76d94e3c98a102df224f5395925892e5f853ad4c52fcd73453a9f)))
(b 190
(b 131
(k 0x64a7cf724cbf21cc546cb716e4d94e8797eaf)
(k 0x50aa4f51ea29caf1dc9f0af7b9be9b5a9a250c550713a6f89f2449d24cc913a7a9929b5a8f713ea735c932dd1b4ad530d01a54e35b0d3e6b889bd49b285154855ee5))
(b 175
(b 106
(k 0x3950f0f9879ea68a333b46c1b4ea98a560c39dc35132f9a28289dc3d5f40cbf0b4be61e8e94e8197faba19427b1be95986718b52dc6334d193d5ef6f072be57e8c882c4e1e14d056f9eb5b)
(b 142
(k 0x54adcf729cc344429e0610ed382a0f1b43c539074b8ae469264d84db5c973452f2e4c53d9632b1624b94e1868324c972c5ee126d382b8cad96a61826b260a2d5b69f)
(b 178
(k 0x29cbf24d193949f033a45f2729524db0ce3)
(b 70
(k 0x16af7344b705f9ad0f2dcbec327c539cae3)
(k 0x6bcad5b27cf53954b2dc2b6db9da5672b0c72b8c4b9a24f85f27d86225c73f1076d97e6889703f6db0cbf21c7b9ae83a9cd19d8bf30d0f25ce595854b6cf53953e395c679)))))
(b 157
k0
(b 165
(k 0x30d1d5149d314a134c14f3d495a65a9125498a8e96e4eb2450a566895e1865aaa4f934dbf01)
(k 0xd318a5a93a09d87c34e53e430df2dba8aa486a3672a4e5f9ee8e886c1e1ec91072a4b736e1a09fa0c1da64acb77c85f95295992f972c84396564693e18b0f36dbe8e97e839a301))))))
(b 165
(b 80
(b 106
(k 0x23eb521269a8a939428eaa5510f744d6e30d1338e1e1f2c36f95b47d3384c5469a3e99a5638e46e91394ad6a619a289a5f01)
(b 146
(k 0x2861e83b24c51be24a50c24d387aa45496a849425f98b1524a5aa1e6297e504a912ea160a46e9)
(b 186
(b 142
(k 0xb929ce9274c91265c94a53b0d1f)
(k 0x405a2c10d14e8f24d90ab52e4e92a45cd2754932629a683a2a74897c06460a93c9829b2029d35ce987b0c2a90154932509a68a84bd53013e4d3504f28488fc250f41d3a3e4d1425d2a7))
(k 0x1155049325cd74649d43d093a483853b04c991a32879524ea1274849b0d012849d325be7b9fc54a0e6b98a2b691a0cb7294a7264d741d8668858e028ab5c375526493b073a56a9f))))
(b 85
(b 180
(b 146
(k 0x84abc9b274bf20cb111b84902919f28e9a6a7026e9b153a5392bd6adf)
(k 0x10f27cdb0af40646d146d194248088ac251d274655759196f015ab5c212a93b4d35b972033ad9fc834acb71bc14d424ae028ea9c359362ba3a9395337abd6adf))
(b 131
(k 0xa6a124ca5ada6695b0cbf2d4f738c2eab58396319d156184061e81b0e36a72825ba0254912af15e14e8d14c8327cb72bcad99229a841f602a961898a6c9329ca108a89d04a92b7015ab7ce9)
(b 159
(k 0xa68ed6d86a0aa4993a4c919d0921ea09a2848a94951514d64c7494c05beb5)
(b 166
(k 0x15b5b850562a1474b76fc5545274c50b7ad8c354a36339be10fada9c4f6b6df3456a62c0533)
(k 0x15f15849d225650c55274953d475beb531438d6a205652dcb95398a0a15aa3b65405335793e50c3593653d6c832e64056595a36534cd86a9)))))
(b 151
(k 0x3042828d4bd0f609527c9a6236c15049f91b0c57582849524eb8c5aa7a5c96554c8d34c9f61952df)
(b 121
(k 0x126c303fb0d0f4551369a9c9d27c1fd378ea460ce8dc754e4f87ccf4539f28fa0f1d6fa1eb52fca93145a840c6ce36093e88a3e15d8db054309)
(k 0x34d42c3304c52d4ae8e237d078e93e62a7437e125395e699b64e98a4f962a9)))))
(b 180
(b 106
(k 0x11d849c6e906fcf51584a7287a424e912729eac53b4d707199dca74a127aafc29e2a9193a4549127509071358fe4d849c6f26e263a4746f31a12e96f89cb4c9118deab5)
(b 102
(k 0x11da5c5d33749da8a99268a361e539324a9275ae849ea83942c10d250a366bafc38ca9749ca7aae437cb641d0923a849a674b7d23429ea24a5b41d311f2d73d51b48883c5d334347f1eb2535d3ab5)
(b 142
(k 0x2a43a542b9274c93443d4855a90e6489e379c6609529b0be0d7244fe6b17cf53a48306641a756a68a7c1c6b94ba9e3c9524e89e3393e122b52a5aeb1)
(k 0x13ab52c43f90e5f96220c6b2c52ee303fb05ca54a121b71532509184855a93ad71095c982d1))))
(b 106
(b 157
(k 0xbf3dc2673b34deeb535d0921a9da86c3)
(k 0x3e4c338c122b57b986509c6a7224ed0f93b817cf6f934ca121aae9ae53619625c8ed26c854ccd35ab7cad84db0ddab7a668694258b944cdd20fee92855b44e7654a2309))
(b 118
(b 102
(k 0x20f4b10a3c94249cec9f38c3055d489522da3a0f313729435115b939262d8de45c4f1bc9f1fd0689a06df0dfa598195a8671a669dba499abe4997f1b)
(b 142
(k 0xa6f921c5f1823f9daa18f6999428327c9582e5827fad9429fa6689a368193e9b)
(b 117
(k 0x8374a7e16a9320e764f27e749423c9526f029a6eb6958ce1732b2854b749fc20eb69fa071b)
(k 0x8daa47509b5486ba456aa58ee52a36db424a1067545b67a9d28da1268853509fc1cb2ba8952136f73467e719422769b50c7774a3693))))
(b 111
(k 0x11b43c3e4fe8393edf42453a120a750c1c7f14233a6c6f6f9a28536cf50930fe4d93ed73a51b6d8344667f20cb11bd82304e936d5135d1b539c67a8ed234928ee58b05331c46324c7697299a6dbe91)
(k 0x1be912a419dca6fa0e548a12a4e94b854b94e953ae49f324719f27aa1283afc549be3b8fe5f90e649ee68807ea56f9ccd1425134cc674b8df25ca9076a46568d8767919ce93247f4254ec1)))))))),
(b 147
(b 172
(b 190
(b 156
(k 0xa9454d26497e8f30c1a55a469725fa5c7f0a9c54854e4975c8f67e9529b1618a884b25154d4d28b9314b5154d52942876c25534b4fd434ee9f)
(k 0x2128a9fa4b9324e86695af13f63e8695213e54bf6568f2128a8e24ea1a2bb094b5357ea7294aaa7ba6c5165686aaa769124c9528ab844993e4892e56932548aabc4ed3f4a94348b348fd3c536bb))
(b 155
(b 180
(k 0x5fa9a6ccd23cad11c2b61a8aa2266a529ca5a589594d5392a72d22d3697)
(b 192
(k 0x9b4a47f2ec1ea9f4e5324a5479a84f94c9b2c62a7758c0d28daa79b5351e678f60b148cb50d53539445554a6b697)
(k 0x12e5da5b5b30d1558cad8a9d253546d3b86a129ca528ab84f704f94e528da2a09fa7d4c972265af3)))
(b 176
(k 0x11530a3c7779a1b231833ecf38aa52974245d962cd99ef7)
(b 113
(k 0x1375b076b0e6e2629b1fc8f7991347162fb4ac4d5ee555352256b4b52ea2a131f1de58a3e7b83fbdd5b23c989dd2d48de61dc9b30e5715)
(k 0x13733d2b4a4fb1357e8fd94a5a84861a6d267d8b12ac9f24cef4f)))))
(b 175
(b 158
(k 0xeead2751f24ca930c4ce462b95a26765498f6bb1fc4cd275ca2e91933709261e27f484932463e77a6c0af4b48e2e9da7e8da428f88fae4feb1)
(b 144
(k 0x46cf348cc34cc77)
(b 186
(k 0x2cefb1f63b93623c7f79a1ab908f7da46849361f7833b9da86c5c3b5e686a2e8fad68da72b0a2333)
(b 116
(k 0x11e99c7cc356c7750cad24cef4bcfb)
(k 0x14b58bed3747ca1847c85333bc3be86919ea61977474e66e1e3434ce3e11f6348c7746cb2ccde68b0a1c5d3d7d9f28693651cf53be6e26cf98f88ba44ef48cc321b33485e699)))))
(b 176
(k 0x10e3bbe426f3348cf38482ee8e47cce1a58bbd392865d9629c99a11f434e5238fbd4126994e5768f895a4d2347866a5c8748d62fb1233ec935d8ee242fb589e68fbdce1)
(b 167
(k 0xa789b44523484f32fe6678bbc171a09fb332c4f19bc6d1f49c8fa4699a427ea825fa4e123b3a4d1f3ccbb95bece1)
(k 0x8fbdd2b0f19c824d371f574f34d5ea96a4299c441269b53e3607f4dbc4ad8f9e65d8ee6ca664cc2a4d24cd1c9353c5c84dcde672b3c4bf3dddf0d)))))
(b 157
(b 180
(b 82
(k 0x4da7c67164fd0f787d3d2311527e464a8ea7b8b22fa4c07be8c971553d362c9622469b2c4f77eae4137434fa22868b20b99aa250d8aa62f1)
(b 172
(k 0x9cc74754550905f4b9767ba9e339369308aa6cad4bae44553f479ee1619fcd4cd5655b435111365d913155252e83a72f1)
(b 100
(k 0x9b4bc5c2348c8f16c872e493)
(k 0xadc5d234fd114c4b93f5533dc56e2e91972989fa9705723d538a9fa7b962109a5a377357c6724d534f91555c45d76e94e4f7386465b41c52c878b92e7ba0ea79fa5689719cad5c8479c29f25d2721))))
(b 156
(k 0x24709086c861e7da228d844c3c7f2fe2ab908ab0c8f91b9c56e3a618ea7d9de918abc3d4b4d456d873748c30d328ed0e2b17)
(b 144
(k 0x11d46d2345d0703ba8e0e78cc5430b941e133d0594e8ce4987f45d3e7ec34618ab987832b7634ee1e436467ba86584f750cc38ba7b15)
(b 171
(k 0x2a70f48ce745c0cef187926919ce8b90f51dde3bc6724d172748f1fcf7a1a6c53e1e9b887cdde21ef153062eb108aa74ef4dd4319d238ba0e0a6a4e2a40d6d4f23e1ebb)
(k 0x30d378bd0d070aba7cc38ba4283aed1b1173aa2a3fa0eb1)))))
(b 117
(b 155
(b 98
(k 0x5dc1d0d3bd1b08941e3e8d886ccca291307154c93be6f0542421ae752c22663078fa3a93ba4e10b1769075d91225c777093611297798a9a24e93253341e3f0f)
(k 0x83a646d2043249787a0e828ee1d31f386625d9f2752743a682889da162ed3cc978790f264e9869f29109b4e91e51a62ef))
(b 148
(k 0x2e71f4dd2f41d3e7ec141dc8f91922132bb46cf348c7723d3ef9099bf4992451e26479234ef2046d274914d877aa5760a941cd3053e4067aacdd3647a969948c4de0a91ba53f0d)
(b 176
(b 98
(k 0x7999e663b92f0f23a708d282c1c4f561848774fd237ca7211f4322477264506d291ce60ae9)
(k 0x21e83c74f93cc7c8ee5d9c287cfc12f0f8ea0e47d054e5d331046ce50d7489aba5f288a5a84c8c1768723ca324cb11de1aef))
(b 92
(k 0x1bc43d1e4c9d2a18ef0d4451d13e10eef1de5633a86095c247977aa4674dc14f73ecf91054faec4382473982a127eba51e5d92e7bc7c4b8ee94a5a93a3a7ba36e1)
(b 78
(k 0x4fe3a9b9c3074ad0949cfb20a9ba56949c30f064937092ece141e1e93a467b9de52c989df071cc973dd27869f733)
(k 0x95c3c47d2b829e67d9fa0fd959161a88a3a8f082c8c9d4750e0f7073f51d14c733ccef4faec2a50948e0a8e9da779e614383a7cfd1e44ae6eef2449d86a6ce1))))))
(b 167
(b 92
(b 180
(k 0x14d5a5d29f23d3f1d4ad09f2f97656a5c873f423e9f2313e42a4e548c24385aab49f5d842ba43d0694f95a438cec92a52328a5a8ce91aaa9ec551f33)
(b 144
(k 0x139aea2f234ad2d4852746c2b6c6a1a4715)
(b 114
(k 0x6145d373a4273373b6668692f0f32ea79f2fb)
(b 159
k0
(b 96
(k 0x1151173be6611b4fccc4c4fd456670f48c23e3630932ef82cdd270779198621a9f3f46149c77455172b6672b)
(k 0x43d3eed11546e468ba1e4551b0ad64aba8ac3cef48e67051de8695a4fa2a9e9daa19f60a97ec150e0c3230ed649de8aa2f331fc7313d273ecef2b))))))
(b 97
(b 78
(k 0x43d07384f323afb09bc1dc2a19e695c552308f9588ac3c9f5da3a13ebb798bb455da1debb43e1b33)
(b 155
(k 0x44bccb14153153cef434e120a7992e589c2ad0ad87a0e77a2abb)
(b 176
(k 0x11f5944bac4f323d1d38447d76589464551e9f)
(k 0x95a6c9f2b412e758293e3be1a79aec56a463a93e8f027d1dbcccde6839f670899c3d1b48d2b3b44f9de87a468f2c4e1828970c9a28c2b896b3341e3e85))))
(b 82
(b 98
(k 0x799da89034a248e286f343d4f1338ac7d3614d6247dc28521e50cb18fa9e79bc41558aa5691a3a77a4286ccde6589c277)
(k 0x999fa3ba6c23e8955887ccd430115733343d238ac7d1b53d274d9464b38411f1f55899c54ef50c8a956f33c52705ccccf18ac7d36519c2672c40fd5aa3d56428775892a7094675))
(b 98
(b 190
(k 0x22e87a9e8f5554303bcae1e83a2a64bb44f4ed8aa625cd494e56b87bcc23869214674d94683842c3d1512d075d82aa14c928d1f1f)
(k 0x41d0f3b50546d2b53d233cc8f08a9dd23415c25da867994341d3f48e3f1723e5da1e70a4e478ee8b9e6f1))
(b 105
(k 0x25c2d50a39a4264a3d072fce121e8a92e90a96939de70a0e77)
(k 0x12b99a6c872ec7738445825e663ba3d565f9c217e77519d441dc299883a6d3f8fa8679887bcce141d43172549471f8a9331a51d9199c21cb941d3654946ef))))))
(b 159
k0
(b 172
(b 92
(b 180
(k 0xb0a3cbb3ec970be56bc4ed3f4b95ad4f023bc55a4d93e1783091d9352c1ac4734a5d7610d82aa49f9fa919e31549c19afd3c48ec947ccc263151d47b3f5395d8cef7)
(b 144
(k 0x2532326295a9286a5b33137568ee4351599bc4ad9123b8a7e0d615cd5b22a8f918aeab531324fd1613bab7154e66705)
(b 186
(k 0x13699c3430d363b8ea9192e568b22f8e9455454d52d53d6347c14fb)
(k 0x4cc3a899a762a4b95b05133309ee4bc34098c56b623c14ed6191515d8aa629cc16660694b8c242a73053bd761928692d4342ef9db0c553982ccd1f37))))
(b 97
(b 155
(b 180
(k 0xa2ab48f064a3e6683a7c56a664d9ee8393341d7715)
(k 0xeee12c4bb047ccd079b847a7d7670c15150ad7097648a0e778e126cbb8ac343b88e9a5112255a96a72aa886ccc8f4e4c34f9372ec775451d5652d4d5114e62af3))
(b 78
(k 0x4741da98aab338ebccfb4ad052829b9da0c9a0a57610693aaee0a9a9de7d9ee2342a79db09ee8eccd355dde7150f7a393e20b4d3b66677897c5d415362b0d)
(b 85
(k 0x2b6f333799db1d4b42a6821eef398899c15073b66e29af348cf741e3e3ce5715)
(k 0xc97991e709db1d09f799ee839db0d08b5d9da2b4e126e0a1169b2ec4d51e458fe4b987614ade71520a799864d84592e6927d762668ea1a5716d1f17))))
(b 180
(b 155
(k 0x672b404aada29d296a729741c96a6674a969c85f3ccbb4ba0e9f1619a8bb264ad3dc9728c9ba98ccd84ed6253f4b5414453999a0f15)
(k 0xf70ad27d764b9c247d048e93e83a722b2f3384bb2b62a27ee93b476c75073dd354e42d576cb91e9aa571542ccc23e2a4895ab9))
(b 144
(k 0x99a3c9f2b69b91d25e6642c1c5190aa785860f158b8691de67052e409cd54cf534f9468a95af1)
(b 156
(k 0x27c8f2e515554554be478ee7bc5c13f2d7691eaa99282a7223d99244c94b62a9accc2aa974e53552d3e58419d6b558a95af1)
(k 0x98a7c4fa7278a2a5692e54aec5912e9baaa78a722573348e2a96a3c13947bc52b4f88aa7d072ed2b4d946ed))))))
(b 171
(k 0x176ef47c8f3cce10455ee875d9c24d91f17095a6dde931178aa0e97a9e939c2799dca39367b84fae733455e68fa0ee7)
(b 165
(k 0xaeccd07544d94b51b0772b450cef6147e825da561625b23cc38b95559d1f16a5d8b5799929a8b2ad8593ce3e11e691ddc36199c554f)
(k 0x1418ba3e7b9767da56a1c553139d294851123a4ac0b333b0bdd85385118aa6aa7bccef)))))))))⟩,
⟨(b 165
(b 103
(b 166
(b 187
(k 0x182c530c1ed2f6193a898e28fb74ab38c1f582989068a853a049d1848d1c48920c7356b9cb3)
(b 97
(k 0x3adcea2c34b32141a5ce32856e2eb748cc54c50a8e8e28596701)
(k 0x1cf010db47489429ba8698212f6ea1e75a47011cf1d4cd410b699b4cc11ce53a465bc34875112f91a324485344dd623ab5405136d8811ed828b0a68f982afa32919671b)))
(b 146
(k 0x10f23ce71c4ad214879325691e23e1a23e5a8ea7415e5a74869879724b64689a2e85b0439e5a8795e8481bc7d0a4b54742d2f20cf6a7)
(b 174
(k 0x1d71d0a0addcf0d34c4269a8dce41b6ad2dc8f29cc1a68e78e88cabda611eb786c5442a1687a470103dadcdd4795a1f9128e94e2d8e24c81ed8aeb304895c93314d1517471040a9e1aad739672d)
(b 178
(k 0x13950d414c56d16610a8f849f292d344790ad3133479732d3040e6b329d6a99842acd1f8498261c2c87a6660a6e43a324be5a6da3a14586cbd4ee7)
(b 182
(k 0x15f2f4963f0130d094cc9291f34d0d8a93a84a7211f849ec9d2acb330cd3748b94252f47c9d4ccab96c0c3a58640a7e4ea3a9c85cb06b516e5ccbcc380850dba56b0c992cd752765aeb)
(k 0x10d96c0d0925e5693f0f))))))
(b 151
(b 146
(k 0x23c85294d325c34d0a43d1f4b5325c9cea712342d3244b04c518a60a468ba16314991b445494710e2814363e9d)
(b 182
(b 152
(k 0x1fd3925cb12dc9f9669ca5a8098a38a751f0553d81fd6f01574813450ab518a5b92e0c33f4c93a9c8e2c3)
(k 0x102b32131f404d30b5599125598622d822056e0dd9cacd1f4b4b74e9a60f4d1424ab0b5a6d5c84c7c5bb4d0b03))
(k 0x47d6e99b5d1740d0b0b934582264b535dd6273032050f3150b4e91242cac9e88fa1612619a64c5414b427d6660a3e96c260611eb730424ac14ca75cf1b)))
(b 163
(b 111
(b 152
(k 0x246ad23e0a7b1936554fcad15da6a2e46850a38fe8fa16465992b8391e9d)
(k 0x54eeae783a148f46c97a6e859511636ba74af2b47b22e3e89a9e9fc8c569125b88fc8d131538a91291a624dd5b5bc1d0a1da5993e29c1d2b1c4ad4453a47a370f))
(k 0x3ae4a83a1483ab5132bcc104c5cf0f8395a13b0b91a563d80ca8991a147b2e5d68da5a6091ec5))
(b 97
(k 0x59c0d1f3ad3d08a8dc755111183c34e749443e8a84a1a839251449943507204ad07d408c256b9e5ac5)
(k 0x91abd0744cad69847e134d1f20754da9d3f43c46d6e87c7e9a47ce2839098ead4db1035a9322eab538d2f4961e8da6e226ad41caaa46a0ad56e36907495b6d34298315)))))
(b 110
(b 103
(b 166
(k 0x40d294554742c1af1589a1686c3cb10a769a2e6da5a1eb014b572405ae6ea3655d1b4b53335e12217014353b1f)
(b 164
(k 0x43d0a53c552d2740e980d2d394b63e1aca71fe2b23252a09724a5ba87a2f1b1d28491296a1e7a853626b9255cb33)
(b 168
(k 0x16c58e0210b094c49d74c7d212c52944d154fc7305c9fe3e588e64e829c671f13ab12667342c6c47e128996a43ce658887c7d3ad7)
(k 0x3e50f0fd46e4a429ba4fa029582e56b0143646202b5435091d290a0247bf5af1f))))
(b 97
(b 111
(k 0x48cc30b13d8d93e83a826bc24eb43c919d643cbac7cdd3460e76c74207333ba2f0d033c8d29819ae83887c1d253d517123819362d872218c6853763f01)
(b 166
k0
(b 95
(k 0xdd81ce52d3d40616ec8e0603bac64631cf51d2fd0d859aee9)
(k 0x4cd013d5090ee85a1e42a0275a2480a0627a91a6685859091294f6470343d193d424a8591a66125c0c8c13eb140c6391a14739ec2d02e9))))
(b 85
(b 111
(b 152
(k 0x21917238fc0513425073d4e9)
(k 0x10140d074ccd3047536892fcce404ea2cc248397e8091f405074a53387894ba4246d333a371508d43ccea5a628da130181a9c202674fd33899d26890126280c7cf983869a64a740616f5))
(b 95
(k 0x42e1f0748d0308185a1ef946ced424eb206879d68db9414f0b40956e9)
(k 0x15d232e4eb23cab1cc9540c27b2343e3e23f098593e68a0414b0380a1e22aa51cd3344b950723674a0672a0e1138a9651b224e5569ead3)))
(k 0x1154042263e75ba4dd03ad72611d4dd394d38089939525405093e51510389a1a68a2e4751740d253ac7527d3f4ce3e8aad4d77a85aae4eb46c8fa64d734495305d28b))))
(b 105
(b 175
(b 166
(k 0x2028b3152d2640698799c8b46c8942833c3d2d22d220ca8b1ed1b4b552a72828796a5481d56a851b4a91ed2d53adc44ea28d8c227c871cc5aa2c7b5493286a5adb)
(b 157
(b 103
(k 0xe721c4ce30a7738a1a3e9dc4e1e919b6af10f899ae999126d94e91a2d2d)
(k 0x43c1af217ca650147c7111343d164c97ec51f268880a3a8b23cf91164295e8d89a4688ad52d09987830c4cbf4b4b722df2538899f26b3953147cb735d1a91))
(b 164
(k 0x11ebf48cb70af91a86a5a7636a66969864597ea727614fab23c8b08d5391e45cec2372e998ef2d89c3cd146c22692a6691a148f698b523c1ad5e53a624591f1354a5adb)
(k 0xa95bc4ce342cc534d1b4b4e511b5ba568988ecfca747cbf4adc66d82826d8ea56e511354b6d1f85848c2cc314356e1647a8e8fc4e1ef9))))
(b 180
(b 163
(b 166
(k 0x11d7aad4db3749d1535393ec1a5e6db9c4b54e1b76948d474596e25aa948d3b17)
(k 0x30a05cf2b45ad442d0e52ceb4b54e68c6c9723a5ba5a8197e4bce76da1f1324a819ba57a2e8991248a1662a1e13aa747411d0a81a2c3dabcdd45d6b23))
(b 157
(b 159
(k 0x9aa1448a3b174352d0a786a7614186a2c914b53f8996ee70a744e1a47a3a2b9a2af)
(k 0xe30a9225164e95eabc4c22d728b93b070e3459225b9020a0c4d16e72bc9d23d232dd5283c352d0458ea4ed561ab1a6a8397ec5))
(b 187
(k 0x2b71352c572dc892ad07033aad13738aea734c9d14e06140b5c4752253c4df291a066d93a08b539b6812760ea9)
(k 0x7108dad4fd879c685a066993a14f0d0b56d96e4ec760e21ed71518ea1a8dc1c9da2aa42369ea05f214e7c9d6a940c99869b6236879b681a151725c8b2bda721))))
(b 190
(b 157
(k 0x2a5cf1343cc542d2d12f83a1e859ce1655547389b9d0b43d530d15285a064eca98797ee5)
(k 0x7294ea91253952154869c4c436264e96e6daa4d196c0c1cf0d36d5227c13eb5a29cf0d4d4914f53a073a054e62aa4d32265b07))
(b 163
(k 0x39523122eb36ce741c6d9ca8515285a0e9d)
(k 0x10b5bb4d0343cdb1078e97ea3a068b9a672a44c525a5aa74859fa73a3687a5a1f31b4b50f759b64e88f43d0d39c89c8489cb6060a796be4852744ea5a878f65b9af0d34e0ea9)))))
(b 95
(b 175
(b 166
(k 0x2446bb05231b475224db02156b753b50d87912609b66742423ea96094e919b71b23a869a6489520d786a12a960a2c6983b54773a9cd734d225c98a0b660b0d1f44cdb54a132d)
(b 164
(b 174
(b 103
(k 0x10d0edb43d314343db051f23c1250e4591e4891a6b212a7)
(k 0x8b5cad4539161acdb3d55d2770f22523424a7579b429c9b72a3e43d2336d1b3d5a685304359825f9ea234bf53823dcb3b4b447b050d4c61e91))
(k 0x30c6b3a46d9fc85244c123e96847986692352f4ccdd728af424ab1ca46b0d2f2d5b71b3d50f0ce978b7d0d2f43d39619ba0c372d74a98696a0ceb58fa1323))
(b 168
(k 0x43d867b3b4f547c30ced2190a35ced8790f7aa3e84cfd331da21e9fbe4c134e26849c69999c61c6c2c50f7297eb7a668f93135deaaf099a6d3b61a3e5a9c6e9)
(b 157
(k 0x434a1aaa8ea7e72a5e58a6234e1e92a460ce6b54c35b069743c6261e84ccc87c8c15ef94371284a9e3ee314e5fa3e92a66918af8790f1c41b5f2548aabe51f2a65f0d4f52d0a748c75cf13)
(k 0x29ced0a3a2f1f39dc6559869584bdce9189a360d69ba44e9609124bd1722caf72a8212fada9d2b4ee1e6dbe523)))))
(b 157
(b 182
(k 0x5d4c52bd454d53d1259ea6227b25859d6e945c4d55e8ba5aa09d28eb4c152b945cc657c342e61a57a5b09)
(b 166
(k 0x1313e533474b94249d4b469ab69893196a1717)
(k 0x434674450943cb9214af09f8698a84a7a969a73354c25f0db9a128ea2227e1e98a5c4292298a9c13f96be4b54353148a1208b73c3497cb50962c4d0b)))
(b 151
(k 0x2968b98287a451b36cc5344346729683aecf2552e4654c0c6d93a60a2e29cb54342df4192a76470b10b4b8c245c972bc8b216968d84762ee335d5309)
(b 187
(k 0x14e35c41dc689a7292902a71fceb43eb6629a29fbe4d31696b9828ba7e6da1e8489f315234260e98a06a9212839ce9d)
(k 0x7588db5d82a091657be50348cb51234250d839d6819ce9298a9d13a91a3a8588db04a77c9b610d4ec1e1269a06a908d93b094f50213e9d3ae1a0a983b6da721)))))
(b 164
(k 0x2bc84982729165f854b94d347c9557d33304b56dc6d0f0bfa59525b872aa4893052d22cb56d84da24a54b4c11435e5f260a448d2765791696aa61f13)
(k 0x8bc752b4251f1138ea3e5797e74bd43a9f2609d27ea022868fbd51b3052b36d52e70897ca560b77cad448aa62699854a3e5aa22f54b4d7395c70f)))))),
(b 103
(b 147
(b 174
(b 172
(k 0x2627b23c531bceb10380a2a90a525c63a758d4fd28e58a3a94a63190f6608d2a19ba5dceb4751e6122abcaaa9895e5891e94929535394c50a8d)
(k 0x6b4fc22c6baaa5a30814d5d439ac7b15c0d299358ae8f48e7227285554c150c5767295ab73153c0c0852995e872ccd62b91eb1))
(b 182
(b 108
(k 0x57a1d6335a647f)
(b 84
(k 0x1333f4c50355422f5553a8e45d0c538c24ca7e60cad0b)
(k 0x29d312648b62d7350d3f14392a6226531426722730995c0d0b187a18b6cb83dab73122cc129a16216b921481264692355524a8aa4257d0cd70f)))
(b 178
(k 0xe74323c830a63591e378b64295ec32c450cb19ca5e2c63a8713297a762b8de5684cd0cad21d0687a9c28273958d68e94e858b60d74342c5b8788bc3d62b3)
(k 0x85aa94c29cf6428de4ca0d0323c29f3b4bcf637c3c2665e1bc574191e4592e25c6f588a1c2d17539254ad732c48f87b8cb3))))
(b 102
(b 84
(k 0x234693e448972850fd0921c48a423486935df299098c2d1f4ccd70e8f9a192350d334251f4c60a424dd0aad73e65a7b)
(b 60
(k 0x9193242c5442bf442a4435891a3481809ae439f2ad096c6d5a849fa20373425334b51791842bf4992b5af1f)
(b 52
(k 0x912148ea16429228493296cbcb3046acc99244d66b90142d1d4b4f70f12380a5a4280f76352cb6428d32346e4a4884b4f72399880a5a7b2b485245af1f)
(k 0x2cc48d6648a2a4ca126b35c44c61404b298a5a48cd7569ec568911f2ad264d6968ad454fd3da1303))))
(b 117
(b 134
(k 0x9fbe50f07f8fa12459c45d0fa418a6849162166122c533f519879ec20c14cfa30a445d1a5f299)
(b 113
(k 0x96a2b134244250214c8380a5b2307f96a3a990d20fb0544e5a4151330e02232872648b41e1271)
(k 0x12d122f921c573a483c750144c2b90e11fa5a1ee3052e6d638fc8cf62992330c8744d332512545522414814949145461266ba30d1741d134ce3a69)))
(b 97
(k 0x11918448eba98a5292ba4f510b3893259a6262c246291e579ba6b9663895b2d03a64685264b210b094191e56c74226c5879ae10a7f22c872c47120e4701)
(b 87
(b 172
(k 0x7b42c8c2b55e4053344caf50cf64795c5ca5c8ea628a9fa2cacc2b48f7ca9e1013e4f67d858046b5488b256a2a7b23cab3f63ed7)
(k 0x9148d1542d1323cd302164b1f91a265692e83829a71748fa9cc7dae47bac2cd7297a4642a7e1ae711bc7d4148511d4964642a0e1edae438fa0611f38ae48522d0709))
(b 82
(b 167
(k 0x7d9591e85b0c8747c96c1caf2628591d3f50f0cc4b8fb5c4bca69296221f25859ae1ba7b214fd495054b49935e3f23)
(k 0x858ca3e59c6c878a6959628fa3a809072353ca19193e51d20e3e80b5d070917cbd50b))
(b 152
(k 0x16656a2c970c58990391a7e4fdae1ae913163e7b047df25389a869fa568f04bcfe468d91e83a0c21e86ad98625b054651d404d35051b91a9e9da0e273254b4122f9a09a70f24b032c6266b)
(k 0x11ee313191a5a6991f1f5342bee683be50b10f4890f8e9a713))))))))
(b 97
(b 119
(k 0x690e53491375a3caf1fc60a2e5797e75a650711f83a3229a565691ef120287a128c9ca15d3d4c272a032575a0e85)
(b 151
(b 91
(k 0x264710a0c651e0e31945c9942cf115ce411a718ca4a2c31d4a52346525116478e3398f9848c9cc0f133b8cd18fa16f5)
(b 168
(k 0x81234f111d8f90299276919c41022dd06369991a5f840d050f788eeb3)
(b 126
(k 0x4b4c299216470549428858acceb40c64267031c67a8ea0210b1d3d5031f)
(k 0x1e31f43d254054310f5ac6ceb075a250a4088135ce247d3f4ca0c2b66b82ace2ca5658a3225a992050614d40a147111242842a354135d026720c9ea828ea663f23))))
(b 111
(b 163
(k 0x47cead70d68f93b598a639a230f23ea5bac1c4c21d6752cc19ca641a350b23)
(k 0x598e26152c2fce29ece4eb41d213d49191f42d233448520e7239a1275aa212268c7ca096639c4dea1af1f234eb344b313259c8cf50ad8fa1707a2c74889668484e60f1f7aa1ef1))
(b 147
(b 95
(k 0x474468d24941233b82a611fe4a69609ba0d2dc4d189c95d659ce4185d646c844be2e75a423f95e469e32d)
(k 0xc2a5429e28104750aeb305032516675c24bf11d55521468fe84a4ab285391e56c95d6609a40d28b3890a5f9d643c73484f12fd6689))
(k 0x2fc69b8a0e3e859a377150d3b38d2b41e1624a84a830b4b5073d5321eb1f12b879eb4512d9cc9522f1)))))
(b 91
(b 157
(b 134
(k 0x4942870f22ca756be5392fcab2e531304e9)
(b 174
(k 0x8ec5da68aa64ad29cc122525022d5a6b29cab23e3ab51325fa1e69a9a8ab14ae8a09ac7515cbf29d5e40ceb4753b29c8e97e878e4553064a23f1d2fe2ef9)
(k 0x11f12f8ca1e88a4a107177c87c90f7315c8e90e7492e2bccc4ca9e3ee342c1659ca5b1f78a3a8c94e23f1d7cc1c22d6a8a9a62728aa3a4d4c5325393f42c9287b264b92684cc951798c7dd323)))
(b 147
(b 175
(b 194
(k 0x1ee56c325c43e8695c8cbf21ea7a82469628e97f1308d87a3a9797ea7)
(k 0x14346cd129d1d1a2979f239a7f2b2fd0f14f8ea0687a82a390f2fd41475f20bf40caf4babc4c9c846a652b4765a4bd474e4b1476af23))
(b 193
(k 0x2c4c104d8981ad63133b63a989e20d6851fc2264d3bb048f344659288dac48f304d17ca6489)
(k 0x24b232fc252612fd4a56caca70895295e56aba4b869ab4f12fe4a538a7474975bd5d3c5f245c185510f47f92d74813b46d47492a368ed2c4ae1e8ba5d332d)))
(b 117
(b 95
(k 0x11545c0d31345e728ab4c8eba4a735c0eeeb5052d89a368384550ea72c50f8b8a5c54a73ad0f505aef9)
(k 0x1ed0f404d3474125f2628e28bce44064a8798a530d787a2e628e2bf038c5e325ca2a1248f19d1592ba44ba4a898ee91a0e5cac4a7))
(b 152
(k 0x1392c51903b94a42ce4ad92b4ca7474099a0d762615b92c4d1b35e72a2be5072d447dae769a295a3701092c8e1e35c9950d1b4e4972c4a78f847cb142c8e32e9)
(b 102
(k 0x80ad43a6524cc7d1d2b525525111159d9d24c9e207542ad63e8895a2831319ca1a64ad47df30f41c2356a7caba9ca0f191077882da2635d132feb69923e6bab5f22aa032d)
(k 0x8550d1548c7f03097eaf9ca2a5699c4e54a7717e9707f2d4713c63e2e31f2d4ad50df2d7))))))
(b 85
(b 147
(b 95
(k 0x293310eb588d32347f4beea4189ca352b34eba17576c3c8359cd12ccc321029a9cb1345654694a1c92f4e541255f22ad136996715)
(k 0x29cf5454538d64691e24aaaa3aa2985a63890f1ad12ad2c4aa880c3cf922483539a68ea2a0f929cac891433b61f2121f15308e2a51569594a3f9d658869294af2acb148e1ec5))
(b 157
(k 0x103193c4839f289a4a8aa647129a7493278b14ad1f238857682f93a50940a2a0a729a32e37882054f2344c8f344732249920d158ead447d8a9192a15d7ca65158991ed3)
(b 152
(k 0x5755af953499089c94c2c5092ab626d323e8da9a958996898a43c50e7aa6c15192c51d24a8ec7e4669ba414a62c96469d9ae8d9f247c476561ed1f1dc8391a951b11b92a9d6b01)
(b 102
(k 0x23f03226467ea3241a94f1041ba4fe469f2992b44755a9190605b3d91a41c8d0b74852acd3d3e491a271d41c8d21e8cbc62a46d0b4ad1308d8188d494d745e3e97c8e02b5)
(k 0x5cc5525314f908fc8dd27cc746b9667486bc7cbf524f95298a4bc04f128e52a3aa29d271a36d311f5594a23f233c501599f21235a91241a0ea525c950f18aa1640a644051b8f9f283b14ff09)))))
(b 151
(b 95
(k 0x30448d1268891aad828b29d0b21e7aa4669abc43ca7719632c64668a5c2cda260a169d9ae75862cae1e7a8609a2a1a17051ba57c7cd79197e7f)
(k 0x29c8b25c831fc732acb114ac52bc08d59a9d16b534c55a4662b042cd035ca1e5f98211a7b23c71579063992e89))
(b 157
(b 95
(k 0xe589acc18317589729730c919fcf135c7295ea486b0506272135abc7f69a0e999726b8fa6d117496868595e6091e5a85ac0d1d394bf30423d5ed38988bbe4d311e71a46af2e5093c63e61)
(k 0x11f08925d66389f25791a4ab951542455b4c116715597e588712fd5ac502cc718f91aab44c598e2248ea469e2ad458a723d5eb5))
(b 163
(k 0x1ca2a95a8f29c1d6a75a9824698a12144acc751c48d1b4d356a2c539ca22a36c3cbf0e589a466898512af0c51ccb12fe268494e7586b2b51f20ca72c64697)
(k 0x89982e50d2891fcb9234a714e0af909163fa34710dd89be4c34b40d71348cb157b4dca6ba1299))))))))⟩⟩⟩,
⟨⟨⟨(b 95
(b 147
(b 91
(b 113
(k 0x1bb235dbec733e4f33dc26db286b0c3b9de4d91e5888f9acbf7c88f9849fa3e6b24cbf1fdee2bc771fc6107abf4641dd5a3fb3c3b8c23fa35e6e3)
(b 63
(k 0x14e6cb04ab07cb8e4a8bac4e123cdd3ccbf0468d21a51724dee9d214f9719b24f94ebb)
(b 173
(k 0x23ee31176fc0ce112b619bab1aa6a1a9e8da2ef32468ba0685bbc5d834b8d6255850d76e330c6547d5ef7)
(k 0x3ecbb3cc1d576e30bb57bbc57bdc206b16f9c60ed1b30c23d768fb8ca77d83bac4c130caf2fdde70861a9c770d6bb134ab035abc7771ac5ef25))))
(b 85
(b 141
(k 0x3ec9742487286df0d6b34aca711b798af164918d3254bdf6bb)
(b 71
(k 0x35b8d729b12b7da9cef42c8338426dc66f92e3394eb110930c596c85c9acb12545919dc6bb)
(b 181
(k 0x589866fb64e33dc495622c92a599be6194e870df58a6c176e30eaea229c23852aaf)
(k 0x1310afa19c258a5451c9b4ddc6959c3252da22aea1c2c33dcef2ed2a47cb15c81dcb1579777529cef2cca19e68fce48335))))
(b 97
(b 141
(k 0x14313991887d8c7f485765f96653bed1122259a662c7114e52350d3371bcd0b)
(b 106
(k 0xc3104799c27ba67613bd210f73ccd29aa3e81a16bcce41f6413851f4850d3bdc6242b14351f29dee95a07250aea6695bddc287a6a5d9de8490f4ad1b3bd2379a0711)
(k 0xe304de66869ddc65994e60a1c93176929c2bf0c3708929dc973dcbf30c2b71798a56a1a6e84a1a7d83bcc348eb6fb43d3323d0d4de4abb719be69)))
(b 79
(b 141
(k 0x1dcbf3e511424a337c9f46ca7)
(b 106
(k 0x3ccb10c37bb841eaf20cac222aea88aa27acd539048cd687ac51f385c623ce11853929d86691ee719ea77c341c2f73ee4a778269a445236229c8a1b8c9329d2b21)
(k 0x1868bc34b12fcf326ce314e5995a589ee7992571871bdd7e7724c256d92fd86137254448f45d615683bb8cf346c6f27c8729d6269)))
(k 0x977197717484bf434719768b936136df2fcbb8687b8e6b134c94225c612e268fee334976b90b9718d92bcbf137719c2539a6ba0af61b84e32ec9b9766cae61a61)))))
(b 97
k0
(b 151
(b 142
(b 113
(k 0x23c0e3a1cb536589de2ca16510339fd368f9c6778b2610269fd36588b235a3e2b290ad2a0be51e91)
(b 108
(k 0xe2792448508f48a7a9cb74e30506169f38cef8690a0eee327c4d14181a3d2325)
(b 110
(k 0x10709254ab10aa71c4439ba8f)
(k 0x12b42c7f1193e49b42ce15290b16492a530d23c95a529153b0d1f03bbbce1519364f89110b349228bb0d1d2bacf27d4e29c1fe1695a4a7739ca55590f40d1f27d2b3bd1ec1))))
(b 146
(k 0x2fc7daece123c4d9055d97270c3c5da322d33d5863e5c9c3092c450e2e4f63248e4a9883fa6cbb8691770892aecb107f86ae63ef5)
(b 154
(k 0x1833d24d2521e97aba2ccc32c47185a5adb3cd0d)
(b 158
(k 0x1acc1434b13e52b085b0cde57a8695a3aa73cc2e67257aba505432c52b47c61aeca79e8b12aca72eca091a578692948d5db0e1adb)
(k 0x24a48a8296aba8ebec4bd269182ee1b033ed3753c49582879f286a2e79cad336c860c3ca7709cec30b0a9cb302da554ec34f5c212b61b9caf2edb707)))))
(b 91
(k 0x53cad073dc2e45943586db39cdd0a1ae57ee3282b08dd8898225ec12c46927d419284654aa0a3c772c4c338d72df)
(k 0xd9176908d258972e30d9609c657962528e212a529065a6e8839eed937ce7374e31c6b9869e40d2f5719b66c8e32e54a37dba850e37a86eaadbe92a1a57982c9)))))
(b 91
(b 147
(b 158
(b 125
(k 0x771a4ad5d936e32dc24a69609c25fa42a7214ab0d64da3e6fae44cd433bace328a64da3eaf)
(k 0x535cac51f36c4cd434ad2571a161187b494ab36d215d5012e61a0cb4d8a6418bee3274ab29e3e21a6d95c0d229a347b9292a15c6914d72e3274ab58824377475965fccd170c334a424aabdc2ad))
(b 154
(k 0x26cad092c355a60851b8d7243cad3927cb72bcb10bba99864da6e58858c35bea1c3c3ee8679a1695afc4d9625693d4acc34cd432fd1edb)
(b 146
(b 160
(k 0x22e6f0b947cacbf0b99595e87a3b1f08f4ea622b6868eaec43ceeb1)
(k 0x1732b15a11e8b5ca3b1f45c772bcbb2c43b95e4ea3a559924f8bb19c57b0d4348c871dd9e1335f996950e157a2f1125687a3e99a1ab956962f3))
(b 142
(k 0xd26e9728f12b5c9f253c2d1b33ce14341732b29e1654cdd4ad3b4fd5936535878cf23d2b2e4ad8bc044fa6e85a3e5c96303)
(k 0x88c8cd90dd539398ba4279847c8e568e97efb4cd0b21614367a9d0b36cbf4849894e2c8b91fca747a3a769832b7da6623a8da66b94ac9d2ac9f2fce179a06c3088ab4e1799f6cb)))))
(b 159
(b 90
(b 142
(b 186
(k 0xfd4bce35351b31ae7474c104d73a1e96a3a1ed2f47512609b6b9)
(k 0x2e5d2e71635895356c505725393eb4d0dd3034749297291890ae45f162b58b6b0d4c55b653fa186c9733729cddadc3c529827396e1d2e31a49b21d631bd3f43d1d485731f))
(k 0x12d36ca73650f45ce712d659825d96e9ba3273c6d03061bccdb6595e879772311f3a57256a3ae3))
(b 105
(b 137
(k 0x1870d29cf72e4fb47cb12bc15d0f6ea3e81a567da0ecb)
(k 0x83b64892dc93095a3f0737b2cf71768f84ae466114347de65da4a58a56f765a6ee30be14190ab70b38c71c7dee8d9161bd4e0b2691ed1f2c656df))
(k 0xbf49996a536cab1b6b120ea7304a5986658adb0cb10775ccad1b2aca76f93e57820e3eb971a8cf7)))
(b 125
(k 0x21edd61a9cb90bb798ee53a46b720e7b9dec1092a8c6939c9727d826ea3e4d91e0dea71ac831dc8f5b8165470b3754323d72df)
(b 90
(k 0x10d32c4adc26eb0cbf2bcbb38cf33bc494fd6f9f6799cec1091c65f679a0625eef40d1f6fa1ab9)
(k 0x48d0f4b48932cc15da947742cab0b2a71b6839de658e271ac442cb16fa0e539c2077859c2c1619562c5c6a3)))))
(b 147
(b 79
(b 105
(b 71
(b 163
(k 0x10f95a1670b0cf73bccb0f76591e919deaf)
(b 173
(k 0xef1ee8b9ba9aaba99b8cb729cdf0799af02aeaa24eaaa70a66c3)
(b 93
(k 0x61bdd3d4d48f40d613ec71a15850c371a74ef14171bd44acf3619ee6f94e061bdc1a2f659636906b6195e4f91e6f817bdd965b94f21)
(k 0x38cf529c8f08f8794efb40c8591e58bbc1458fac52b7198653bdd61))))
(b 141
(k 0x12b79a3d0b0b187a1695b7c8d32c5f88fafde686aaa7d962e3)
(b 106
(k 0x5fa548d0e4410b475424cf03dc44bf1c9b68093e1ee8d54c9f2fc9536ca28499f211791cac2808523a846bddb667cd4c9)
(k 0x14ed938cbf038ca2734693e678f75f9dcc921486857234bf1c99e3a83ddc70d104bf07bac5c66c97f2136ca325))))
(b 97
(k 0x23c23dbe1bb0f3ddc64f94eb130c3bd46bf034a3cf3959c27791f1396ebcce126dc67babc11b25385923b8e67997e07b7bb855eb3)
(k 0x38e1e8f29cb3384f70d251887b8d2b3dd5e9a9c2779be5b966950a76f946c1)))
(b 121
(k 0x17f1f579c2e32dca73dc0e4a77c9f6779eeb08e180a3aad2167d9b2819e67b84748d4e8eef7709deb3)
(k 0x71a3d7335184692bccf0a29a8d2478cb6e9c267a72768d9136579a4f73cd72851541e6691dc712b48536d7653966079a3dc6bf12b70a6ab328d5e3edba5b9be9d)))
(b 179
(k 0x84b8438d7e090a1616df41cf33dcfb59a94b70e318b243862ec1030b7d6655936579f65da0eb9)
(b 187
(k 0x2950732ce13042960aef324479825b9565cb7c23eb92ee0a7d8f6959927092a4f9565199ee3)
(k 0xb3324e32acbb254c11662bc8f164bf529565b877a3d821deb337ce333d726111e0e8e230845dbeb338ccb189c238d9228c1d49582678848a2cf1c4c14a86fa3caf2cc6c9be71985733d)))))),
(b 136
(b 117
(b 99
(k 0x12e731fc710e39590e2129b85a5e0db411ccb54249d3f5a2a32824e93684acc4deeaa188cd0454e6e75cce72719373f4eb504e392a028f)
(k 0x13a9c984d31394e94a4b92b42d47330d151aea09d999c4d39c8da93404528308ea529a677345460c28f2253a4b8d22828f275232d4e34bd0b4cc940fb30a665a28e1a36a02b9))
(b 152
(b 182
(k 0xa32d53727d4f274cf314b30b997a9e4eac4b713f5a9325892e10a654e96ebb)
(k 0x5753dadac4519672b0b34e972d1050adda2819769b8aead4b12cd572752595c353312f2d67a5c89bad4bb31533282b940828e4eb52c4bf2dcb33ed4319))
(b 112
(k 0x1194bd3748c1ed3a5c884b449d23d432d42c9791e51a46d30a1859e69199e52972b3)
(b 131
k0
(b 187
(k 0x97ae42c58a5994a44976998a109b50a1a7f2257309123424cf5cb7c15f68c9d66629e2718f15da4a5fa669d)
(b 110
(k 0x4e56af1504a10f31ea4f2325c4e56a5c92e42a4e5085790a85ad45fa64184fab92c468a84fe1e32753481285334351925d234ec24215654ad6aabae64799edf)
(k 0x91aec9337c9933cbf2e44292f48cbb2053a4497227565314bb224a5204a12c442acab9926b9346121845c932479464fad481345be9b)))))))
(b 142
(b 111
(b 152
(k 0x99a8c5de469b43c9320c49e1e9196e9ba3251ac44ca06d11724e96264a9eafa4e99cac29aa3274852de4b0b)
(b 110
(k 0x95a74a12bc6b20d3326cb919a92a3295bfc2863693a4a99a570b)
(b 117
(k 0x10d1464f933251c5010b7a6a1aff2e423c9bbb8a64f9faa1)
(k 0x9d21467085339ae114932bc85534cd35c30ae6ca9b33c24cd727daa9ba566883fd46d724c9f4ccc9274a1214e22bcff20cd546851b5d373b))))
(b 113
(b 99
(k 0x4b61ea325a4ba824d9169a96e2dca39cc24479d6308ee68a1623d664686d184c743cb328d36c3)
(k 0x7184d9846d6189b38d125899f2d4043fceb51a166891a5992d214b758851cb4730f41a32561985272153644a045892e5299e1d6a32dc89479c610aa187b094d91acd))
(b 117
(k 0x51c9413928c94a6bfd466794d294a363a246913d519864e99e2c9a32ccb11464e9f64a99166266a342d8d9ea4a2168cddd2548d2b6188da8dc6a1)
(b 110
(b 168
(k 0x14b092648118ec32c431cb1408fa9d0a0cc5254ad862747f4ad639e84e6c36584a84cf)
(k 0x9d56d0f49cc923c0e78bb5840dce1e9db1d330891ce1214d369e9861873f41946274a15889d264cd4f4a14cd1f2b33c1325093b278498667a322761eff))
(b 112
(k 0x2840eed54091250a348f42c49d628594647a46eb02167b0b5094a24a8d6a9fed3)
(b 108
(k 0x11b51a4e95a8448c854d99b5723cc7046a8d9a24e7b31c9750cb49919a4b99224ec98491e21687a4e8124ea14047148d3aeb)
(b 106
(k 0x35438a1a4ad2755d0f50a9a809121a48966a6c38a7a584cd224991c61261838cccc76a9c667cec21e7b509332d21e14287a4b3585a7699a4693a567f91e09f42b25aad3)
(k 0x23c9912d40b5c62e5aff10f4db1c23e6ea1))))))))
(b 132
(b 106
(b 131
(k 0x30a3e464c4771b53318eff0ee8f44b24113312b93e3891a11a611251ea524671a6232a161ac8f38d334b64a99)
(b 187
(k 0x5f976272715296e6399a8911b4bdc699)
(k 0x75274f14352546489125868da9ca6419d6ab290d35d654c91a34a6d0b0315191a448c2868c64d892ccd0d4ca1610e8966884932999e3394f44566687d350b099bfd4acd434e33b)))
(b 100
(b 117
(b 190
(k 0xeb27c4b4a278a24710614eb147884fc346192a7238a649c9268d844ce48d3264a95a5aa092e93a2ad303eb250127431145126296a235153c867a24c34d)
(b 182
(k 0x13267bac954d061a6a1aaea5aff07534c7d1c4aa4e932368f234dc693)
(k 0x141224c70c32510b4f8614950e80a3671d8c4994a3e93a46897dd5323c838a4c771f616c324a132c73fcc20ee892647d698e280842cfa992d4894c50d465e353)))
(b 111
(k 0x2374d1ae27299bc427eaa7f9dc4f8e643a2ad7214e23fd3321c2be731788e25a664353671b5cff3b030c8eba3993e64a4e08e93202a6a4a87184cd99892c35233252f214ada569bc9daeeb)
(k 0x3e94c994945526d4d234793143098e3eb4c4494a9698a10e892948f1f5a64eadc21ccd26c551b48126aa51f4cf274999683b91a9190acd27499315d6b1)))
(b 112
(k 0x8760a744babe4e93e698ca85a14224a54698a4b93e1fea56999a3f9625a9ec0ee89698872248d4e9025892e8f)
(b 118
(b 111
(k 0xd727c6726c24b7586a723c616991193993a1929d46a2a27536308ff48c9d325d67b)
(k 0x40a5a9d234c1030bad2d4c87fce4e223cc71ed3942c1551e3d99296c95a64948f434bb1f45d8e247bfc92a1a8cb1d02a5))
(k 0x716bafc8f31421a40ccd323d9963890a123499ec851233d9321eb5cc14dad4c703da6d0e478ce4b982b1)))))
(b 146
(b 117
(k 0x24aa10a131e6e8793e49a6413e995a91e63b24b109fc951b43cc325c9b2a66190e2b92f4d95850c652f24da28398e1a650d044c4ef0f41c4f677194e4789a687c9616a3)
(b 97
(k 0x43c46d429baae87a6c810465e2af85a565361e68a6e9197e869033b04d61f0b50a6e91a1b071612fd4261892c3d7663a6f2d)
(b 122
(k 0x11a18b2f4d96a448d649abca50fb41d5eb14dcd131c20562141bc9a30b4b54f509a644a8cbb)
(k 0xa38d9f67f4fd2301430b83ae647a9eaf449630f4dcc318e57a1668a6e91a1e4b884c2c26eb53d9429798e9b176639a32d34d862770b4259293))))
(b 112
(b 126
(k 0x1ee3259a7422b375193ab52e44089b9fc97c1d46759195989bcf567424fb3d972a1)
(k 0x7d5ca8c1ecee9d33c9313a8391a4fa32b50fb5293e9699e59859a05014b53a5ca243da1e51a0e97a6ea10eb808a1a1e93bac4de7a97c1d0207b9b9dc534b5094bd42b1))
(b 97
(b 111
(k 0x1d7252329ca124d8b22cc9b92acaa12329ba0e87bc4710f391a6e7f9d611e612c61f4d051bfe4701)
(k 0x48cc33fccf344a331c1fe7f43d12136d150afceb20e57942b11a21423b936a353cc793a8e919d64acff8794d455194cd2379962b3))
(b 152
(k 0x2843b9364798e127b0a56ff25e9b30ae48910658830a3c9b215079b93d4954d43d072152f95ad44087328c833fd6a52b241dd2f24ca17f82869f0f41d8e26f234db0cd1)
(b 162
(k 0x1075a926c32fca1224cd31c8b2e4b11075a8a6969324991a669072cd125c838afc87344c72cccf32507087c1ceea79069bad4fea3)
(b 167
(k 0x1371c64ed15aa8c3cd6aaf27c97334c730d2d2e44c849d02934bd6a4b99a5198f2bd2f5c98e5f9869b2fe79a9e91a368798e2622f31d2b28d1261accb1)
(k 0xaf4d946b52fc08da6a5689579864c942639470f2c4b9))))))))))⟩,
⟨(b 115
(b 134
(b 137
(b 103
(k 0x8fa7c831477293e8fc3c0f7212b68f11112969caadc250b)
(b 98
(k 0x84cb51107194c3c0f70fa58cf1f0718791a219129ca1285cccb39099889cbc63e4461b07)
(k 0x3aa348522423662918b2429ca43d0744aad0b2c42726384a0e85836cbe1a99222879e282a1647d2d48533849d29d10d87a6609d78d160e90a5aad)))
(b 97
(b 151
(k 0x2470523f092a423ea94fa630f)
(b 167
(k 0x45bed1d43d054b5212563aa3a82c7c20d3239a0a41ca94851733)
(k 0x4d40ea78c45294cdca82a3f0f3ed0b41c9904fc3d35554b217583a724544841a049f5489f414371844ccb247a2cd25a860c3d2d0c687a5b072a5331d)))
(b 117
(k 0x4551e9910584843cdb15395394b44946a3a43923454fd11461448339a4614347f4caac4b63a1337e9161e0d315424652048f435320b25f12c99115728b26920c8720516a9)
(b 147
(k 0x44448d3344e8e7ca72848318ff4b4cd238aa2c8aa4284a650b0a5dbc9faaa6258889a34ad21491224992c68e426661e294cad47075888fe9d8e6549d74b12d54ccd1f0f)
(b 152
(k 0x3d96a4c9848907f8e91644aa5093a47514b8fa0e20f053aa7cb1)
(k 0xa92650748cd125413e8b2a48e13ee98f915479a241c7f4c85aa7c3ec8e8396b3152d1304719c7f2bcb614b4f914fb44c613dc7c730a5a7cb64c8ce16d1630856ad4c639a3e1e89))))))
(b 190
(b 172
(b 98
(k 0x5b564b722c448e23ba5a469524d9172330c7308e9156e3aa121151245857ce66722d3b07)
(k 0xef234ec19e469d884a25073de244ee26116339371f4b47791c7422e2622646398eefd034c1d563986e3b986a58ae5651e3d9294752d454b71eddb53))
(b 112
(k 0x12d41d6f0204b52aa7c858391e2155221ab52a52d46b6c2048f4695e4482ba3c8707791a2a76a355607797c1c5163a8d3053a0b53390244a5e76c1d3e08f3490aab60c96cbc7b54a1305)
(b 137
(k 0x5ce0a5744d3f3950942caf95a98aa69790d85a3b070854d8b64250d41d1627ca9214f613f0943507438d309d869324fc1cef23)
(b 117
(k 0x1330d1159b94b918ae9c843a2d23124e55491d43449565094153a69)
(k 0x9f83a2ce9264a91078e9e2979d24749f8488eced1f4b41de3a4688e4d9064f90b0791a742349d27c7545843aa49f26c7b1dd327e8aee5)))))
(b 148
(k 0x10541c41e1a8ab040cb3783a5e8ea7674a26b709f8691f4d52f51d1d83a7695a26db23e18a8ad4d1d4ec2769d33a7e0e4788ec7d5b4ee270f)
(b 155
(b 166
(k 0x2649d27c54d3a4fc3d1d09da993e3da3e8ea5eb708d559321752cadd0b4e4ed4e90d4a53121a7b4e55547d3edb)
(k 0x3fc550f4b51d2349f3448936cb7139878fe969ca1b77361c7f4b5374bd1d43887a3d311fd8668847c144150fa9a3a6714d6f1b))
(b 166
k0
(b 106
(b 182
(k 0x22a99254a91364c9168923434869309fa228ed1ed160f67f455473ed32e5122115051dc8ea2a5321d1a4aadc1ed3244a3e54830c350547d1adb)
(k 0x992348b30d2b1dc8736d0f015cf64ec8715eca7ed2dca8482baa5154ee1e10f1f4b56f13))
(k 0x43d1b4553b2528a91e84c4cd13a5050a2bb61e84a3682a2b23)))))))
(b 155
(b 97
(b 166
(k 0x2631f474b744495a3abaa230f0ed879221da8f99d315a90b36d3284ce44893298a668e8a6568e32d)
(k 0x4c9232d0e98ca227d8bac7c91395112b61ed74350b20a878a6a351f7498688898ccd1130c999c888a3d0543cfb47c7396e72a9a98cce5b1b))
(k 0xaaa56892dd1b34c1fd32e5464479da10f4ccb4f95140ff2b619ae68a1f1572883c750f1f56e9136c47d128788dc35032150942db6629224ed6ee9))
(b 160
(b 147
(b 182
(k 0x2449d30515053878239c485458c28aaa4d32b41fe428e9a62e65a84a2a99)
(k 0x2a736379fd0f3444bd0ea093287854b0d338ec6d3b0a9a08ae96b0e1f3412528ad1d3b3d6967ea3a3e52d15d4b91b3b3f61f13))
(b 97
(k 0xff0708591a35112a46f31418b234291d35d215052d4c903091418da1e8ea764751943d4b6ba1620b1f2652d23e8ea5a7142e46e9)
(b 117
(k 0x299d2a535c1fa3dcb4913a448dd31d5c9094b4a3c547d08baf93287a471d6baa4d3)
(b 157
(k 0x48cf94b4d734c11db5be6269d9726891d99822c7719d6b1d5352d34e4621245a1e3eaa5ae8910941e76a59a28a9d203dae63ab51724cba4b1919a67f)
(k 0x8fd05f296c4ce90af74a2a54a5a3bc8c276917ca6296923455d2d703fa64812d5d2454491748ea147d23c35d0696a761c52d214b6a2a96b5caf919fd52628eb09)))))
(b 165
(b 151
(k 0x9d84b5cd11fcc12dc11f415ba1e99982969871b3ac3061247d2d3ad325b82e6615aab34d4f455b4d0b23)
(k 0x48e1269ad440a1a5aa129ca3a9d1b4f9115848b7086a3d6e9bccd0f16ec336e364b82de3ab530cc12752d0f68ea1a8acbe0e4353911260c549d06e9ee1256cb646a9))
(b 105
(b 175
(k 0xa996c4d235b9328d9171d1d52b25a95a669185aa24a98f88b839a70f)
(k 0x10745bd5213ac172db7ac341d61ac50b748a4242a52f910f489eae534c434c28da564752d485b64353a11372a3c892dd3528e7a96e96c34d399845c74d346d0d4849d06bc4df24ecb63ea9))
(b 175
(b 95
(b 117
(k 0x3fae48b3d4479063d936769629125c4244919572227514e4d225ac32ac8f19423c7a32a2daea9)
(k 0xd12150725cf50a935d07849fc754349134c21e91abc9730cd3368479b4ed4889b429521730d3b48f19d1b3444b62695a1e91abcc222276c8d1b35c8f54cfee5))
(k 0x8daa416f13549831d212111a59846f1fdcb2b14b294b56b8f9224a91532d394c189c3c7a982182d71a47f549a68b11f6ba36e9))
(k 0x4b4851513ae1a848913153148e5aa92d4d310d3aa627585ccc60e15eb543646f50db8da4684ba4839d29e9ea62a5a25aa93a4dd8486739c9741e1a9d))))))),
(b 180
(b 98
(b 146
(b 60
(b 210
(k 0x3a56123d113e466cceb9c7447512879ea96a42838aecd)
(k 0x3250f22f3954d2d2642562e9a8336e37319b531a48f8e86490a76dc54584da5070cda54698ea8a335619a8516aecd41e12113574cd4b54c8d4e5d3311d282a5a1a4e7a29474d))
(k 0x26a3fb34e9424f926507033a4c651d46f648ad99a890dc6f3e4aa24c7b304d20cd6496c7b48a3ca785d662a288b1d4e50544a127c8a6934f910f94a0aa4a429aa1252d535cd5b28e62897495a5f))
(b 166
(k 0x91091909a65345d774bc7b1a51d3a41a68a83424202db90a3a8489aa254b10185cbca2c25d25f)
(b 176
(k 0x12134d2d2450117c9515597929b092998a022974151616e9)
(k 0x10923c5f1f225a1e1da5f8e9064cd4d49047b6c53a9a428786ed308f348962172116f0925ef925f292f86490658cbd210898ea528c9f242e428797ea6e9))))
(b 90
(k 0x2625497d2b048452db5696ed345c1ca6f4e8a9b355a4cb2456aa698a5641932598ea8bad4256a33246972834b350f5696a3ab8c45d9a3a9d2349723da5622ead37932132c939dc691)
(k 0x6995a48a0c2f96a699928b9c610a3d97cc9569224ea4c9910720d221c6ad3a483244be23a8c23a8164a4e4e8e35192a4c9267f11d205214a952699924e841a8c995a9cab3)))
(b 190
(b 146
(b 90
(k 0x3352d4a50548449ca966a0a95a5a19ca927c992749173c340cf3755844b256f39d27067298b6398ef4f4f94654c742a90a96a4e9c8a9a7ce52b5930f)
(k 0x12743c6b27413798a34ee48912ab264a90eea34249399b4dd2d8ea0a56a222c2c94e61e19b0929e66a4f0d21ad3b1ebba4e053d3b9e9e325779bc743264e9cc3cee9f))
(b 76
(b 98
(k 0x3345323a0ea8f4259a72a16c908ed851e3ba0a85b4c84bf407141cbe3281a6e4259740616e9)
(b 90
(k 0x16e7ea5674992419ca60aa49107e3d91a08b0d3f52f37a12ad1d472acc99)
(k 0xf71bc9d4749530c991fc212ad30664c2d2f10cb73ba4c4498616ebde6c3f2652b10b40c8af73b8feab1374c9564e906b3)))
(b 186
(k 0x2a5ee51a0c532acc90ab8599e76a42a5a1261946770a9418fe64acc9bb6677992cd9661ec3716eee2233743ea68f)
(b 206
(k 0x224831eca31fc1ac835a992b323a74a324495a66a1e9f10d5a9a68ea1eb0a32568549d2cd5850f3f49112f86a1ead4646e8f)
(b 216
(k 0x5b91a4a9224c9dcc320c7b216b328c414e929aee7ea1241a5e9f0612dc8d264675a92273821aadc1ad51e5993e0ad5a8ce9312f569ca7ea3c3365e8593a9f2cd9237)
(k 0x6785aad4f384c31fc831ec5aacca3))))))
(b 185
(b 111
(b 90
(k 0x484e6a9cdc19b4b868a9adcfd8ea332f38c0c3468ea599cce3c7c9c2355a46dfa3a9df2b1de869fa8e9227699a56a6a9ca030f112419226695a8089977874cbdfb17)
(k 0x1ac831fc24526559ee878fe709075b30c41e1e1b90a5696e3f83de16939dd267091241986379526705f499023f88ec1ce9335014e4eea308920d46398fe4295610f339acef4c93ab3))
(b 151
(b 90
(k 0x5f7781ea928c0c5126489a428b61b8e69f20cb71d445d2152d2743d3e519dc27cb7224aa3aaac17d0a3d8ea55a2e204b71448925e8c9d53e4c94691)
(b 98
(k 0x7508bd2e32954dc4d21e90a0620ecd97a3293ac44be327ca0e67a4283090934e68395b978ea8792143d2f28dc61d519554a38b9dc21ee345cee41887b8ccf484a64752143c3dcbcbe89)
(k 0x242531ec952cccf1bc8930cb7166a924c2b67e8ea8d3b922ab048c1ea2a2ad2aea429ca8c99)))
(b 131
(b 90
(k 0x30cad14540552909de7c93229090cdd3e569dcb70a98baac1353244a6a91)
(k 0x3b952930f2b1264b7056a1f5b3b9867e96e488feab077aaa0aa2841cf6e100d05115121944d4ca1e549f219d35274134ceb3a6a89112a929a7c30d2a42912548894e956b3))
(b 121
(k 0xcd3cac4ad24c6f19cab264a903bc859a8793244906132f9474a943c336428ea2eb3a24a69f0894f93a55acc13e772659a0e49943ca9868754ac997c84c9025494e3a8f)
(b 91
(k 0x83c0413f174360211b0d4d475669ca794745594641d1d484db4d53e8924e95a3a5193e126ad2dc8f28d9a3abe460a3a7ca2247ac20a69f28c8f669ca99)
(k 0x254a93850d0a5a7ca97cc75050a38ea1e9882a61ea32acb17299a21e4797cc35155a4c9172650d08929c75050338a74f56d2f2fc3d3ee3))))))
(b 165
(b 146
(k 0xada7d458ecdd074ec9ba631728cad145959a62af319a8fd96a730f)
(b 111
(k 0x669d29ba029ca352b5351b465092129aa1acf19a95a4e8c887a4d0956d04a2a1256a32a8a6afd28aa6a0298a0f1d)
(k 0x96c25510b0c5e1246d144d499b399a8e81b64e9f2a4ab2cc8926612c9404449529a849aa49961b4c4ae1e28b0993a6e504fd28cb4a624798680a7e2ee9)))
(b 210
(k 0xb5879c30d3f471829a248323d22598beaa95228c772656b1d40429e85cbe1a1129f28cb390a0e0e69f2acb7073a1a3cb313e859064a96e4797e3ae9)
(b 151
(k 0x772a4992028ea4e9791290880c752149cee9f11d44acc4362e8ea6244a4248a8c1532b8792b4bc5f8e9434c5394062e8f)
(k 0x9911251a1a4793a435325596e91554693f4a90aacad0b86a7290851c2c772663ab5)))))))⟩⟩,
⟨⟨(b 175
(b 131
(k 0xeaa3569327727ca909ba78ee89a6640d1e68a144d61e5aa06688a198d1eaf11e29efb95a1ea08a6d754f4cd554b42b64ea793741899c61c7432d61693)
(b 173
(k 0x2b36754d451da848536570f4f54371aaa1a5a260d742575350cc771a76999b2a3a4e9eace81ab668cd4426bab39ae999314d533858aec248d27656c9)
(b 194
(k 0x5acd4c714f5a98f0d046ab562e33a430e869b93776a1250d355c96a9990f71a6cc48274f70fa68a7ddc7b7699e80cac3b5269ba06d1)
(b 187
(b 161
(k 0x2bf3d51d2b21e95a674d5042be0658a562e4b140d334d9c7430fba1849a1c9b235db4f)
(k 0xd915f95936235a2429da5c84dc3cb1719335d087d0ccf2a64653e830d2ea899a271889c3c89d3d67346c335))
(k 0x91a16b126d5b0b150a165ccdcaf4cc1638ba7946af9072b09bdd55f50a162570d57ce93650ba79593f66681885d05430d950a16679af371af2b1033c87ea0eb2a0ccf1ec1)))))
(b 151
(b 184
(b 167
(k 0x9327cb32c4b90d13fec33b5d423e5656d624182eb71a0a6d3d4ae86eb1069598e10ea94f52b588ee274b15acb321c9f4dd5d0b)
(k 0x266eb2e5612aaa0a74119c49d49b306baaa945b084c903571d4b33ac9dbaad53542c3b9fe579a285b3c4c53a3a8baa3cda66ac26990a1d7434ed2b53cd32ccc740a173d))
(b 172
(b 103
(k 0xff24caf4ac4ee12c713a75ac4e30573d93a4996a858a0a85c65ca6cb0a46536568da629b972719828f)
(k 0x9ba2cad2323cb34a4af54484936ae91e5c8adac53b71a16850779dae64e99e71a5cd313684a56718ee7f98e8591ec9))
(b 178
(k 0x263030a97fa8c97182999669da0c9320641966519270b0a1419722993181848e873f4994627f3342ce328cb9a0a6c95850ad53d24eae479c685982b1)
(b 162
k0
(b 182
(k 0x1675713f47b6ebf8f641a8f431dd331629f91e51a6669a873730280aa2aea862c47b2beaf2b)
(k 0x186a175cd5451265494659aa733304575d6a1a6630d092c6ae2ae812a4bfa9e2a4932d67f4d86a0285cad03))))))
(b 167
(b 187
(b 161
(k 0x14314f5898f0f4cd1b152c9b0276cacd13fc26e86afab627ab131ed67f8adac49b10ab957e9f27)
(b 171
(k 0x29eb760427ed6afc9c136934099e56d7457542a0a9e5881ed754153d5e7f98ea9)
(k 0x36443dc66ca4e56dc4154b126dc6b09521d5b2568752645568d7424f6b5754fe083bd3d674af02a08abcad13153433ff3250d0b35)))
(b 211
(b 173
(k 0x13ce2750af9e8e25c8f44ae9a9aa16688ea8c9541a4459e8aa76932c9)
(b 103
(k 0x232854ac654343d05ac66168d91e6396216a7195e2c3256193a3629aeb6065771226435612c54f9386cc9d3f8c90d1c6575708cb1d13aba5723)
(k 0x71a664521444d2624e669598e8107a38ae41372758a669fa4660656b318ea19da1eda25c9c67f8ed504c08e27b2e4d733e573b27e87858a04b523cb92164e8682c5029b2b49925ca32e656eb)))
(b 199
(b 184
(k 0x256b11d6d127c2c50e57c3420cb154912478ae599da88b242a4eb349ae59ad431cb1549d64fbf45ad8e999d65a95e4fa1606dcebf5729b)
(k 0x63aa51146464cccd14ec85c6cff10f9d9d63ac7138d5951d3b505532b))
(b 217
(k 0x13d49c3267b334c44cdfa86d044fd2b58a1a4da16b3095d070a5aa7b3b2562c4d126cd94fe4e85a9a87a1aeb1fa9590f98a768d971a6a46aa8814c5413ad2748e1aa9)
(k 0x89cd45362286aab3353d435042c54126eaeaa8abaa66259c9d1b)))))
(b 171
(b 103
(b 120
(k 0x2641c9323488f4e8553049d40a6cc9234e3)
(b 162
(k 0x4ad6a8323ca32c49344c2be26679864e91f0f)
(k 0x136830b9a3e2666834ab46d27536a14aca7889d052d4d91a44d62af053eeaafab6264e9c6999061335ad0ce3096d3d2756d57ba89acfe67134d84dd046120c9d4ce5693)))
(b 111
(k 0x9326c3ad32b4966aa9024d84da04991d4c35d051b066e81adc2753b46932408baa4dd627c9b60966c90b4cf6aaa299a9a834cf48d34cad093b4982810f240a6ccd4d6eb27)
(b 95
(k 0x26c44da2329c69711a3a98230a22444c126c7b5d1b49d2feccabaa299a888b126cb32beea9a84db647f1d4c14f93b27222899da4993ac9)
(b 191
(k 0x93aab515154116ea8b0293cb4c90da40a8a80863d14a31dcb23ac9b25cd29d)
(k 0x234d33254d09b638ee6ba828108f5ba66222ed938c2692668da56938639272b3fd334b5274094149ceb444c116e93a74d345)))))
(b 163
(k 0x48d6285a26d9226aa9fed33444fe529d96e256b14fe4689ad43ad6295a16579a27fa6696a22266a9444d325e2735)
(b 131
(b 187
(k 0x9f49c4caf3fc2169e7fa245792642a6424c858980b35d53d27134dd1e7f906a9)
(k 0x4fccd13755055d15e9928c85127a895e24d0ab54449f9132bd4f506a20ff4fad47728d552a48d1341673242d06bb35))
(k 0x1c65511289a5a8c90e8194658844e5a88cfc4455758a270f42dc64acff42c42e671944d6b35))))))),
(b 151
(b 171
(b 132
(b 120
(b 65
(k 0x143ac9c49953541484810e4bea9a54ceb35ed21ec811e8ce61)
(k 0xb4a648128c205d6b2a9ac88728ca5aa516552aaa1c8b4985028c9e690954464cb408b24c8a69ec81294cf0f4c29d0576289d3cd9d4cd2d258c52049727ca5658a69ed5535d65309467d))
(k 0x8f2c4af2d40b592df569594c2a096916c934843e8ca6494a38b5e9aa326557))
(b 114
k0
(b 120
(k 0xafc85d72b4647f26e13ac193d494ce9ea584ab0c9d8c95711e40d2c9b4ce56df09b93a3283a56e3)
(k 0x16b4d485fea30ca0a375986565ba5a8f26495a6ce32c49d464f31fe0dfa6a824ebfcb1a78be9d67f926615547f274af2c656cf))))
(b 162
(b 132
(k 0x7b87adc5ba7c9316aaf21c30c245be61cbd4f0a0b0cb53269275d1e3643a4e2d6734ec5f4b403cfe478be2bd4e1ea31e62a74d1ed474ed75494a134e1ea1a02c7)
(b 137
(k 0x14d3898438a9a2e9222fad519404a12c4cb0e27983cd533d93e6bd357587a4e83a028b9428cacc99)
(b 114
k0
(b 134
(k 0xa69848f4b4a1224a691e8cad4b112d4a922418fe5a821f4d298f6b744b3c9d32487a568ca0e8b962535e6b308980a0e1855d2852d8792d8ca42c7)
(k 0xa6ad4a4cbd5351d274aca5abaaaaca6992296a5f17161a09222ccb5089b9a9e95b3c9d4be9a18ecf4be5a69c3c30e5a6396719)))))
(k 0x15340c96a0e1862ab4da9a62c72c211c7d23d49a6a6258922d72861ef33f4519666d9e64e9aa2c46fb1cf335438d8e799aaa1ae92241cc750cf396c6501)))
(b 163
(b 186
(b 132
(k 0x5aa2c275864b95e6137c57b3c7d36cc1050b0cdf30982305166da8c35c9d48e7eb193e4351622d5e7b9bec7)
(k 0x1690c24593a858f2b1a36eb21ac122433ec68d946979ce31d3a57916ff0c78599e86823dae61224c131e9615e60bfe5e58b7c6b9662ca6ba42a56395ae511e20e51a5eff61897bfd8250962db))
(b 137
(k 0x26f1720e43865c6da648a2e30d664794660bfc2cdfe8b9212b4a34bcb13550a499426b9830b)
(b 158
(k 0x9d639370d099a74df5a4cf31e1a8db54bb)
(k 0x125043a84af35daa63c3409d56c35aa8ba0e97bfc37e166a9ca869766084eb5d0d3052d37d8e7d051a6edf494c78ba0e909aa16ba513a729f4cf24467b061739))))
(b 171
(b 181
(b 207
(b 223
(k 0x9b05d9ba864dd4391a66ad3cc328ba5191a3ea9a22e869982eb1ceb28d32d5)
(k 0x39e46a18ce3c916ad33d3335cf30d54ad8e879ee11e6a93633ab4595aa3c9d66bb1cba6796533de7871aa569464c94f889e60ad50a2e872d))
(b 158
(k 0x1429d04ee15653555a0fad53958f870b2b555b3f075ab4c7644c24dc2948d3b75)
(b 172
(k 0x12d6150b5253f30a5793b4d0b4a5b536a9c67593a6789fc2daf75)
(k 0x22daa4c99ec527e96a8271e150b1ce6b863a2ceb33cd71f52d6add4b49167f87f15e610e47d155aa2173f28caf728c750d0b5353b2b))))
(b 187
(b 172
(k 0xaf33c2a7696a98650a326793ac72cce314f4e9c62af235aca30f62eb8b5257f6396f536ab9cd7)
(k 0x5d5cec70816aaae59946354e3574c14cda4cf0f60c2d32648d639425999e9d15a6c9c638d764d9ae6783d133468f66bb1c9d1467d03d6386a469469933dab47))
(b 223
(k 0x266e74dc8d28cf341c7588d2649d2bdaa3799660d1c6f98e126cb23c8713747b1daa59982f7)
(b 211
(k 0x3554b594c2ac9ca7bcfd552bc2bf4b959337bab25a82058e89e0cb5564d55361edf)
(k 0x15e639666137c1be53ab96642c616391f0f032a4dbe309025985561edf63bdca318629f8b4e9fe4da1660a2603f92f0ec7184672bdaa99)))))
(b 147
(b 181
(b 168
(k 0x32b870f2c28ce48d8c62c6c2cd85175b60f7a1e1d8f4d05d2b61ea18fa5196350d3f2c58f45)
(k 0x1773dcad2cccb56d2f44c15563e1d2d46d5b79c3ca35151710fa4859d15854b56d4ae36bf835cc75295f0f3ce9aa1a5e9c82ce1e56a9e97b4eaaff))
(b 193
(k 0x18f855951744ce32443552f859c6aaa275d3fc28e1615ec7ac8c131dc616687c2e26a59ab25)
(k 0xff51c4fa5f0f234f71498b986759ee71a5e8c9e625659947252b5914bcd585a3745444554db265037989d7fa9218e61a26f3879c72d)))
(b 131
(b 183
(k 0x15d7fa650f0d55685798f532ce1e18e4cbfd2f4ac7d859fb450db59a0739)
(b 187
(k 0x4fc3d392b4b379c445d54990a8e4c854e1f2151d8e61966ff)
(k 0x7faee4cab69ba86b6c8485ce52b574f3594eb5a4db0aaa16d536e22a1a5643c8937c9d08b90d545aa425db6c21e9d88b1c2ecdf87acdff45)))
(k 0x56985413045098f39274fd113889557fa0e718579fb1915379b54a11f4e387a732d))))))⟩,
⟨(b 142
(b 111
(b 74
(b 78
(k 0x69cace34cd4b1138aa027aa66c127c4754258e5e8ba0b07)
(b 102
(k 0x9498515256a590d2151522d048a9f260880d2e3e3fcbc408a147d0a609d24e9231d202122a1215523a8fa4d982cf)
(k 0x23a8f9526998299e2c82943731428eaa68bcac15d226e846268915788a9d5429b2e695ac64fa968ea2e22b1b52da697885435f20a1afd060e0c2b920c7526c991f44d25662a82852be3e5f)))
(b 98
(k 0x273632fc7c9334c3e505a79dd072a48f9a63f95283)
(b 82
(k 0x2a48da3e9587729506572852f2d6a0a3ea9a7e29ce348cb5b360ea8acbd4e91d6e9e33)
(k 0x9594e41898dfc3320cee8f8ce3f10634cf953cee83952b1b8c819392646315d1d24e9622b9b20e5691882c4ce97197c1d477818ae448fa3c82fc7c69c4c7d31926af))))
(b 119
(b 151
(k 0x2b63f8b169895cbdf3154cc2e4fe379c64f95e4bd415092b8ba671f)
(k 0x58c84689823f94205f50d2d535ed132bd1b11cde4fce417d2e3f8ee1432112f83c5509077609a28fc04c2142fb1dc4bcef01484df2b))
(b 117
(b 99
(k 0x4953595ad6a594e43a3612ba8a72cf2752f44d3d37c049587e8e94e8d90e4d52b57473434d3379331538c1ce7a91a568fa5e99a2ae9)
(k 0x74c6c6f38c22a7b48912227154e53213a993f90e12f48cacd33784cce5c6772a4245ca8e8f20de9146c7f2a5d2b9))
(b 113
(k 0x36d0911d5394212553c7ca1809c6a93d49111f4e55295a3a4c9222571f8a9eae511550901184e34f49b0de9110271a863ee9)
(k 0x8fd2cbe689424b8ee34c23a963eaa42063e2fa8477378548ee7d2c53eb7)))))
(b 126
(b 111
(b 194
(k 0x8ba8267126399b69f214388c6298ce53abca11323a9ea749423090a918e92156e24499539151c5265f0f64295e4f9ea4991d214a18a853b24f51153ca3227deae9215e27f)
(k 0x48c29df231a0e24c776083bb049f2b09333a3e278bea49f283c6c84a227a926319f2af13a8f9f283a7cb19e2429428385ad828fc9c47e13039588fc04e927280c151d3ee467f))
(b 119
(k 0x4049d95a4682abc4e880a847f24c5795b05193d42b9ea23e58a47093d4fe7c926123958e699a76a133d82e9)
(b 106
k0
(b 98
k0
(b 117
(k 0x9124d0124620b1b499f699ba41ec996493752c4f4253b08a848928a9fe02213153ec4f091a5df639a2b2b0874e8e68ac6dd2a1)
(k 0x50c241d25f3e507488e946cc94e5214a50548d3344d1541c9d50adc99))))))
(b 146
(b 102
(b 117
(k 0x8ba8a910fb4992542542c91e43ed723d8f2a905d5485a98491a08624b9a6e9)
(k 0x4eb94a133ca9152162812844094309455d2789cab941cf934c1fdd283a1ab19e24d8214fe54ba5390ff15849a67cad42356250a465a9320feb5224a184952c9))
(b 117
(k 0x4e41fd0d74a1272ae49d3243a4fe4da849304bbee728287cbed923c89cc8d4553d3f49dd277)
(k 0x1364fad47708fad4d33c53a54c64bf4540ee5f9fcc92a4b14b8bf2c6c65a91f91a2709152648ee2993257a3a3247744d7ee5)))
(b 151
k0
(b 166
(b 102
(b 111
(k 0xccfe95c9c1ee571304ea6481a0a361d4ae3da0c4083c4ea5f20c7e4bc665f87f3dcec1e34b9ba36277158ca56b58f12a49d6d9ea20485244f51846714240a1a789e478a76826f)
(k 0x4a5654542857233ca1869ba7daa4892642c552609baf904ed056e8ba0a8a99299b4c1129d5b9ea589f28a9325c992f1))
(k 0xf10b5589e29d027672f1375335ab6c7c8de82ab6239ba8e97e6d85d5e286a3a5534c47122629a63cd8ceeb7))
(k 0x8cad50945490b94f9272f5)))))),
(b 167
(b 190
(b 188
(k 0x14534aec2a65aaf2fc8ca264865a60a7c27af534a5a9714341f0e918bcc8c93ae85748ced55d2e9b)
(b 134
(k 0xc1555234c4974b5212852b23d43)
(k 0x4b54946455ee28caba5a84dd550b909db65216a68aaa05213b6ba57523304a926d2b4b712a189099d1350d2d3b6ca9f13e8392e3f850acc7124c9d2394d47825d425723c6b24d36bf)))
(b 160
(b 134
(k 0x10aa123c2148e47abc5091e59aa49da5e85a86b0a1e96a4697)
(k 0x4ac9783daa499224854b646af594bf1479085bc4549626468ba5a8718390a46bc8a9444714f5574b4152a12b98238caeba0bea98ba5c9597e98a5ab2a42b3))
(b 200
(b 188
(k 0x15c7723d2150c60521c1af29715d5c92d41d3f579ff235ad13)
(k 0x161a2c8c41e23214dd3d4d49343c0ffaecae22285613fd433b6467b44c1672b4862289d95172228796685825e6a894aced4b62e5552d4c60e7fa26bf))
(k 0x27f2b50d8955d3712b8894260aaf192fcd75a412f7795a5f451239aa9e50cd748c9f1debb2d0ed91a7689a2e7a85090b49968c0a64f5224ad2752d286221435d5a46d4b49d29a853b4f559cf521))))
(b 151
(b 181
(k 0x10f42cff10f3fe9a8d1338192e9b0ffa6972b352c3fe665991e8ca2e6ba1e4bd65464d7555f6a9)
(k 0x59a2eff40c9f204d748c2d5663bac24b854d85496bc3cabc1d2f2ae9788f2050799a7a585573048d25297a6691aa5f719))
(b 147
(b 181
(k 0x12d265555d5133fd0b4d410a89a6945265da6bacc9aa523c9124caa2aeaeaa3c44535295257556e227fa2611b4d4bdf685a66a9)
(k 0x1655155d4b51715d45d234bd757da27194d4948156569e8d28fae9da3b57555435e7b352dea311))
(b 131
(b 173
(k 0xe7554f557407547b9ea246deab515554a2f2d3fc7aaba155a8cf5ce13b514bc9f7fa2f352a6a790e5993e3b53d2d55b51dce2a4449665dca5612b5513edff45)
(k 0x9acbc2bf1345e672d42d0f3ed4504493b072154f24e8a99a168babb290aa9dcb52a54f9192694a167fa1f05))
(k 0x1db553ec81164912c4a11213b4762663b48a640d67b7daa441c654f50b4ccff90a32828ff5440aaaf4f91943dfe6b9cf055a4a3a667fc856b35)))))⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker3 : ((((ClosedState 279 (0x420004300080000000000000000000000000000, 0x4000000000000000000000000000000042dea010000000000000000000000000000000) ∧
ClosedState 279 (0x200420000300000080000000000000000000000000, 0x40000000000000000000000000800800429ca010080000000000000000000000000000)) ∧
(ClosedState 279 (0x1020010300004000000000000000000000000000, 0x40000000000000000000000000000004429ca010000000000000000000000000000000) ∧
ClosedState 279 (0x420000300000000080000000000000000000000, 0x40000000000000000000000000000000c29ca012080082000000000000000000000000))) ∧
((ClosedState 279 (0x400000000420000300000080000000000000000000000000, 0x40000000000000000000000200802100429ca010080000000000000000000000000000) ∧
ClosedState 279 (0x1000020010300080000000000000000000000000000, 0x40000000000000000000000000000014429ca010044000000000000000000000000000)) ∧
(ClosedState 279 (0x4a0000300000000000000000000000000000000, 0x40000000000000000000000000012000429ca010080080000000000000000000000000) ∧
ClosedState 279 (0x420000b00000002000000000000000000000000, 0x40000000000000000000000000000000c29ca012080080000000000000000000000000)))) ∧
(((ClosedState 279 (0x80000420000300000080000000000000000000000000, 0x40000000000000000000000000000000429cb010080000000000000000000000000000) ∧
ClosedState 279 (0x80000420001300000080000000000000000000000000, 0x40000000000000000000000000000000429ca010080000000000000000000000000000)) ∧
(ClosedState 279 (0x10004a0000300000000000000000000000000000000, 0x40000000000000000000000000002000429ca010080080000000000000000000000000) ∧
ClosedState 279 (0xc20000302000000000000000000000000000000, 0x40000000000000000000000000000000c29ca010080080000000000000000000000000))) ∧
((ClosedState 279 (0x401000020010300004000000000000000000000000000, 0x40000000000000000000000000000014429ca010040000000000000000000000000000) ∧
ClosedState 279 (0x10020000b10000000000000000000000000000000, 0x40000000000000000000000000800008429ca000080000000000000000000000000000)) ∧
(ClosedState 279 (0x1000020010320000000000000000000000000000000, 0x40000000000000000000000000000114429ca0100c4010000000000000000000000000) ∧
ClosedState 279 (0x280420000300000080000000000000000000000000, 0x40000000000000000000000000800000429ca010080000000000000000000000000000))))) :=
⟨⟨⟨⟨(b 162
(b 151
(b 103
(k 0x2928ba4f094344c61a9aa8347485191618da4e8085b994cd90897a1d4145d5748cf38cbec4bd263296a29e534352b30842ad4c31963207b5acad194e89ac3d014bc5ad351329)
(b 166
(k 0x1052c535424f320c4ec644264e8bc0493a5261a6e95a3284d844d4509465893b0f8284ad84892765280a132f)
(b 110
(k 0xee44afe29c9cb13cc4ed0698a5658a923d94629aa31ee4eb50fb5193a7991ec9035cee1e526365848b1fc8f93a42bf)
(b 152
(k 0x934d44ad627d946ada9ea6c24112a3b0926959631b48495926939468d99b0d162a2a5297ab65b94625ea324df719)
(b 89
(k 0x4be0a94c3c28e9b0d46453e1e7da5e958fb8ca034910f82a3297986a39f757)
(k 0x8ca75092d449e0a97a7cb0aba4988ccbd0993a8cb0a1e94aba9baa2a6a1a80a6a988fb53e42918585472752e323ec99232236d12fe4e639929ba1ea327cf3a49fcb1))))))
(b 116
(b 167
(k 0x20a968e263adeadacb27445494ec5265e909219da362254996bed07)
(b 187
(k 0x97a8d271fcb3484ad2caa2a6a59b0cb126426af51ed128cae248a56909329d14944a3256932fb)
(b 191
(k 0x224571fd2141cb310735b0c83a9a88a02b512985a3690a32b08a5d1e229d)
(k 0x2aa894ae5f1148422ea34494d5aa43290b3a5932908fe1850752cb71fd6b0d282868fe8c887d2d668d92f8393a20e95c3d312aaa299248abb2f3d622f112961a2e978aacbd295d6222235554642e5))))
(b 172
(k 0x12172d44146cf30e6a4ca8a4790d9493a58a429104fa065e4792690a1ac92a45d60a1534d29b3b5250786a220c193c35192cd1115159a232b2229496e3dc1de290ad4fb)
(b 123
(k 0x7f839e6539796a339663d91e63a7c67907264eb5a95247922b13ec4250d75a0e9792f64a2e7da42488838fe889dc615a9caa3)
(b 165
(k 0x75a0e24f4f41d6f2b61a435e67da5e8723246c1467f2048b276c32744612809f6d1044c44f197893a4d2f44612799f6c914da2a6a5762278aa2ba8a6d452786a0e26aa353c93107519072b2c602b5)
(b 186
(k 0x518c263c34126c323c8b868b514d30973446970d41d46979e7472422a290bad0b86a0ea2a6a13ab124ca316fcaacb2f53c97a2e03294242d50785a4e51a0296a220a383c451b185453265ef1)
(k 0x4be0e871424bcfb225467995a4993ad1083a4546a7926349fa79851a461a54d1c216d141de2324d133cf141e122530b2c4a33ce1a99)))))))
(b 168
(b 172
(b 175
(b 166
(k 0x16a9f2bc9928428f612a56ab7122b125cc3047589865993e378fe153b09ec6751cee9d)
(k 0x256c72d409d2296335a9a429880ef7b84cd4acadb213ed2f51e8660d53183a1d342754260d46571113a0be3b9663fad66a60aba57860ad4911de1a2fcb52be5614235a5cc31fcaf2c5c73b))
(b 167
(k 0x95b05494452f4d44466a4aebaa0aeab49d705484326922d3493266216b3fd2642fb)
(b 171
(k 0x33b056a71bc5314ad4130d210b554a929da0e599929aaa32915ea29523b8b4a4cc11dd6a71d1cc7)
(k 0x2eb053ac5755215188c866aa2a32e53ec83949576528ca226481dd3ec1275694656a1754ec1d493d5432ce6af1))))
(b 167
(b 165
(k 0x257155cc9a8bdd352b8a96eb49e73b3251b159465e695b0429ab5958ccdbd336066aba82b71538cd53b38e8b113ac8a8fe5980559aa85267188893a0499609d75d)
(b 186
(k 0x58a7566608875f16222b6160a9290cdd1109fc367aeb15dc1ade0b5309c4c18a88a9c4c1ad9e2444eb304a9638a92066693)
(k 0xc649b44af2d4a927c9e96a90ac42bc633598e9f8a2c351b4850646511485e615ef558b3405f42cf4974544e9fcb79d84eccd634fc714855d4f41a29db1943158889d1acb71fc9726566bf)))
(b 147
(k 0x242e3244af15257a42639674736436506799665782a58ee32bccf274c12652675cac30c918695ef70af679c654b3421a931ae765896e13b35187359625bc562220c6b598febf)
(b 152
(k 0x41c13ab5324c12260b014fd1b445211328da4254858bdd2b678994acb13349f5a9870d)
(b 157
(k 0x11140451d529e9864097f0d08930d7f351827ba7668a221a29d30d7f15)
(b 163
k0
(b 123
k0
(b 177
(k 0x126bf4f4c141d212a5354144ee0a49854ad4d141dee979e61354eced7f15)
(k 0x83ac4f74852f090c1d3a9e9f66795286903412829885d592a8913375165215158a8a41a7f2b162549c7415d61a274993250528e548a69be569e849ad4d930e0b378aa22c1)))))))))
(b 156
(b 167
(b 175
(b 186
(b 173
(k 0x28461554c121c7513dbdac2c0aaa890f65f91eaa91630a742b647dddc608eb556cf645a5e93)
(k 0xc1030d95529ad5d2f41d59554274a155cb382aaa54af34d13a83962969265684539493275312c55222d8361))
(b 172
(k 0x8f5152d88d3cb0a9e8babeb5cc4abad7370b0a755588abe58ad63ba5b43)
(k 0x97d75074dc54c84b34cc60a0e54a649aa5a126714b65e3f96699a0ebf15749a6a7d858d271157d4d2e53397896d84c129aa7c4647052669b89bd5e0e59a9a9ea86e9)))
(b 190
(k 0x55d3d43423d734f95e56b324c98f2350c17f4da795b21041d02e9414972a4992feaf1912e8394254a1aa1823d54a146557434fecd0b331cae8c88ea6a872b)
(b 165
(k 0x27697d144d6ba64864accc1446630f14387a9e4f646adaae9ba5f2d)
(b 160
(k 0x93296908893362260cbd3d4b42846bab854a5b614451260c5c66a7698a7a4c966b098288a5b232ba112a925cc9a48a1a7642aba9e9685794c8f1dc971524b95e64a26630f)
(k 0x2432f41ccd3d44d60e95a5a28ab352cf5113074b49991a1a48d0722d2d5752b88cf50f)))))
(b 147
(b 172
(k 0x121444bf33c2a61a9a8a950c8f908ee96d1d4546453642aeac229b2154a3244932a2ca438c8d276ae479526099e909662b34351d2d5853108fa5ab32b5562315)
(k 0x2a499454ad2fc24315a3a7e9da969ea5e5691256c23d5b4b22aa5aaa47cbd3b5cd7e4852f66921594974f52d097a5cd41a68ea910e9097e4e926488a69a897c8d8723c2991e3dd2d171595c4519))
(b 172
(b 175
(b 173
(k 0x4d48b4b50c616a50555454e6a91a52a584d4d29da1d8498a5244aaa9a829abc7f5aa421fc8b2fc614ed3caa982479169696d58555448c29083722c912d4b31853b2b)
(b 187
(k 0x18691274fb2e45866aa3a9ae3)
(k 0x29b2b4c543185caa2e9b8c5c653153c4717c779485ad13312c54305eb08eea1a766a16263aa4b3306575719e60ac20bad2e6357565554ac32ae9948d24c66b614ea4307)))
(k 0x524f554aa29a94750e7659a0e9682d6e74d23d1960c34893ec2a49d90a322c3070fb57e628ccee0a2ea9d224b5089aaaa427552aea9283a6b611314aeae226928696247d3652e9))
(b 157
(k 0x11128e8ba4648d3288a6a5fa0f0d12f88a7a9aa6e998aaa7a8bc44b35f93315)
(b 123
k0
(b 117
(k 0x2968baad3c349194ca8636a9a88853e9b234b45365f1982ac20b59bd352f52ca90b530923112665715)
(k 0x1070a26488a34c453522c61264e95cd3b4b44ce0a13b2d979fa126a95365691854cbc9d2cd054ec9aa669fab68a859ac25994a469ec1dd286a2319)))))))
(b 186
(b 147
(b 126
(k 0x9d5fc44a695e59a967594688c352f17e67926979464d469454934ea4301049c462a75a425c95e0c2a12247551932444954dc9d535013ad6709)
(b 90
(k 0xbf45457ca35262e57a469fa5e49a42549d7013c51917e25f4b2bb3f485278895260a6e75c244b4839f821cc3114054627eaf13ce3498a3d2d2724d7f0d0c14b561445e2445618a9530f)
(k 0x15293434a302aa853b8493abf08ac457e5191a75966549827b85366ec33acd915cbf2450986a0caf)))
(b 171
(b 117
(k 0x5aa4c9750b449f14b87a22459b2a19ee80829a7dce27cb506f2647aa949a3c23c49ad497454cf265095093e25cc319552459b283034d7d1e4090e09e932656a1eeb54892e21e972a5c6b1)
(b 92
(k 0x11f7b87d352d254f746ce7605195944a57147a1263a4687aa5011339fa42b7a3311048ad4a60b537b44f609e81639460b59fa4e7393c7b16d1eeb)
(k 0x37a8cc7344b309e488a59bd4633d2eb139c4892e9f916122cf51a1e28dce8f14d0b5a5a36a350cf753cd931d06739164b42d4875192e31d345ab9d4f43cf750d1e61)))
(b 177
(b 175
(k 0x41ca943c39e0ea69529d3f52d07ecb69ab08fd31c8f54a4ca69b27e93a1fa87548dac1)
(k 0x2249f9fa90a9649a1e09d93d856d5760a7ba5ee9042ad51a4493af13042c552ae9a215758bad4d444c18298e305e28384c6aea1a0cd123e6709))
(b 152
(k 0x4ead48948cc9514cd0b587a5e9eba52d13d43d1e888276c2abc9d62419a309)
(b 117
(k 0xafa0e131b38d234442766e88a1e589b236c5501)
(k 0x4542233524ce29683bc553a445574ed072ccaf5898f0f161879624e9066894d43d668daae14d49cdc2be2b0f0afb4489b09732796a5e0aea3e4e9305ac551f0f4be2309))))))
(b 177
(b 126
(b 151
(k 0xfb4a902b725c6d2142c32782a2a99a9e869ee9fcecb9157829ee9f9f697a342764e9fa829ea968aa7699aaeb31375aa7aa5a7e84c1c3ed3f419262c30758841bee5eeb)
(b 165
(k 0x5fd755f93a5f094b450e4e2ae9397a7683896cbcc141e6f15)
(k 0x99cbd1504e9a52184bece73d507075cbe1286a0e991278496a8393a949e28aa5e16e3fc25154b5f6bf127a79ce88a0e75a2e789f6f7)))
(b 120
(k 0x126fb43c9ec1d170a9499d68397c3ed5a4492123d0950932589ea839074452d3a53abf)
(b 108
(b 210
(k 0x45636d941c4dcb724e1af74fd1709bc350e9fa2e57a647a96acd0675aa36979ea47a2e83afc429464c92e54883acc8d3aca94e91ee9)
(k 0x1ee78c3509274f52dc42a1a4c99a7a9ef3d1d2a2aba9aa5b0506ca4e0a869fa7b97f15087ca5155a8b541c8723e0a668b093b0724ceb1d68f74cdc15f1587a6e7585f2bd1e439b343))
(k 0x8292cfd4351545c41546d93dc74a2e979ee87))))
(b 171
(b 120
(k 0x10f10f8497e61849c9dc647d3c446127a94675cf42fe7e7a9d6cd10949a2ea1a4683a1e759eead)
(b 126
(b 204
(k 0x14649d1c72a646f1cabf4244264ee926ef7)
(k 0x60c9d073d5090e5425465a9d6589326085bc1d2724cf5424ef731217aa5a84a0a49dd68aab45050284a4e9685fc9cf77aa2228e934fcf760817f74e0d27274fd37505d73d))
(b 108
(b 204
(k 0x2466752c6b365152a50f3942bd09204a63c4b533a863bab643cf513d1e71a4c11f0f264ce22b052a4656c9ea71922c128c13eb5298de525d2b7)
(k 0x11141d1b3ad3b27a749325fc9c24c3f9386e9f8de7b8772b61e5f99b431d2c2a7aaaa0a5688f4f5212d5ee0878dbad9b37))
(k 0xa6b53a4a33254338cd92b4873343053e499d6e70eb30586f7))))
(b 165
(b 126
(k 0x27a5060eaa96a2a8c63f9f7154a42759e8dcb4b32828db05734444ebac50cc197a6e59ae69d9d611138ab543614bfcf4141409fd4688a5e589d65753b3ad1149d864f09)
(b 120
(k 0x13b23424bf4b41271184982e33a417f1184a0f0f)
(b 108
(b 192
(k 0x1456c9c70941cab9d64996ee94b43656e7193a74883a74933056a56c54cd)
(k 0x1152dd5b50c4456e5f98274cbd3b26a7593a60a8622b2d05349d3d4148d6750db210eeb7497f2738c568bf3f4e9a799a71c3d07))
(k 0x4ed4691c9d0f304e34b4649b2439c715))))
(k 0x69365150e388a2e24f3d334e384a6e17f4338e1eb119a8888bc050950c84c3d7e9bb1c5f9ea13b58a9f1546dee97a6e4c8774f49946d494844562293afe12d1)))))))),
(b 187
(b 131
(b 146
(k 0x264c532c9b284891256591e2daeca324c91a260479fc8d2b4cd0d4ddaa83b1cc3)
(b 132
(b 190
(b 120
(k 0x65c450d14d91d0555494236463fa6f533ac5347f9fa6e9f)
(k 0x22407357bfd0d56b2c7f25c8326c7d09f428fa4db142150e2b8fe5784088c4b1ec733cc874dd1eb725e0f7475052f17f478f7537f8468da8f2255e15398c6d554950abb))
(b 80
(k 0x44d4f5352f24c8f10b2559d0d1135d96e9791343d2f61bfc4dd861553fc3d37a9ac6534eb4dc9743d4f27e26c7)
(b 212
(k 0x24667a7a144be46af25c13f4d5dd3159e460d69f2ec972be2686b1cdf)
(b 223
(k 0xa9c8d2f12547a1a62a4d4113e439264c8a6c8d53478feff06d43891b0d3f4bccd4793eaf09fd3626b1a6e4b9d62268d0e4574dea6a393f14d670e4b3d354f51d53918fec7)
(k 0x9f98a930e4bb0c323e825d8439465bd04931fccb1ca1444d231c92e44d3e658fe46b1caf)))))
(k 0x8f91bcc2868f6daec142b74adb6fb3fc0e68f27ca7a14b321c8916d6e4d98a5d82dce68f09b2ed556d9ed5e16e8f499ff1324a0f6bb23c93c59fe26caf2ed2524cffbab0cc7)))
(b 171
(b 148
(b 132
(b 206
(k 0xb927c812340c4724f9365c98657a64ae8624fa825ca8c358be3e936579c65c8791f4812746d4fb1c3fd0f798c321e5631c9721e267b)
(k 0x60a3d6b28cc71ec871655069eb5a7e25765a3a6e75b0ca7aca9494f9a94f57e8313043d1d5f3daee31682b5a6b33))
(k 0xa0977131965d8fe4988f2049f264411414793e4ca6d82e3))
(b 132
(b 192
(k 0x15d495334a55318689a4a99b1d47)
(b 82
(k 0x9d92ec751c8724a7f97257d4cab91a3693e9f99e55d3fbb8b6d5d5d2e525a98abbce8333)
(k 0xc744c932e46393e4999ea09973309996dfe5ca1caf92346e8eb5a6611aaf1f4a521eae92827d4ac344c89a1c7993e43ccf1e53)))
(b 146
(k 0x126f313379962af98e3ccb131e9e7f099a4d1e658826692b63cdcbb)
(k 0x4cca69d3047f1232cc53959e6ada6e2ed2b99c2411eb7a7b1e9bc4c11f096396731d2b33d1318e67a26afd3d3329847abc4db1d3324ca13f89b33c7b4cd5f44e6edf))))
(b 151
(b 146
(b 192
(k 0x3151ea153c43d1e41ae4d511e99a4c7ea4ac7)
(k 0x60b54c72c54310fa793643d2b58a5e49823d76854bc9327c9791eaf6aa8663d8c0a395cfd5f91858cae1e97848e5e87a1493304cf6a98f4d0cb3069e10a9ba1972b998e0a349b04c52e49b31e567f))
(b 132
(b 190
(k 0x3ea141f53ec125c8733ccd49451d5348d4121dfe29aff4c5551f50abb2a666a8265a5e67abc9da4ac7)
(b 80
(k 0xb1d555721519157534c387bfc934dd394bc30db787c942ba93a6a5e58e4aabace087b4aaf4d29eabd8d6d5ddff23)
(k 0x246bb314b757460986b5a82931234389e4f8fe6f986ff28293b1caf15e4ba82a9a9e6f98e8cd7d25)))
(k 0x8f26cc133cb12ecb349447936679665dccc91a5e7d99e5dae41ee566385f26e8f1429b535395c847ae4932bc6b20d2367abe999622b6b14ad4f57c21ecbc59fe95b1c285364491eb94ce12df)))
(b 167
(b 146
(k 0x13744c44e9e5d9aa49a1e9b8a557589176a1a6f7192832e2692a673f3cd8e7b126668f661976123a6dc58e51a7c1767b31c82317395c5993e9e741176a1853f172546d5750e56ad9e624b2b4ce6efd)
(b 136
(k 0x12b08729a5620a4c4783e984891c5764d962af07b4d96e7999e3cd6658a84519e644a264c4a14d9fa5982ccfe7d4c576b9)
(b 161
(k 0x24d37432c4ff127639fe8da474f17192a827fa66af9632b)
(b 156
(k 0x95b0c6269a7fc8d2f4cc625813eb0eccae228414391b2f06ad9ed65aea66db)
(k 0x1ec9f37d4123cc73fcb12e4a08b38fb332e65ed5030d74f6999729a95f4cdaa05c9c716d51269295e639726f9fe7b4ccaf8f663a669f2266f98e92bad4b2b)))))
(b 123
(b 146
(k 0x294af9f96287b7c4392e4da265d9ce22c733cce7638872347f3ed62cb15e638b218ea547885588fe9b9ced5)
(k 0x7b10436a266da5e4284cccdaa44cd415d13184184854795e58b5656baa5ea508731c43abc7b13343a46ff6aa8658942f341cfd))
(b 146
(k 0x7d4598ebb10a9b39ca10e74d98e47850c3cfa2ca7420632529763e9ce204c728536c108531d352a84795c7127c7b52827c22852046131cfad5)
(k 0x23ceb2c4fb44c551f4bb33c47adc5094a3ea262a99ec113689932678fe4f9761f51e9d0b2308fa3d8ff2e53339ce29285521c8f1c43891e4f8f6a509f42972408c2639f5e6d5)))))))
(b 151
(b 132
(b 171
(b 190
(k 0x17546d415cd6d495552aab6af2c8aeaaeb3ab48bb27c8d1a49b21cafab8b89a48d33ee74d)
(k 0x2133146d3b4fc24d474dca38d98f415542e7416064627f238da8e4ad1b48dfeab8c1a5d0f4c5296395f4d07babaaa75a8e93a7648d4d6084ecfe8325))
(b 203
(b 182
(b 85
(k 0xcb2749cab2b8b22bcb12c0d544be730957431591698e2bc9025896f41)
(k 0x8fa09826928c1973b3d99e468d25d981102a3ace52ce533478b7ce55743bfc3fd6a18555325256751e67a6258982930c22e68d4bd814ed1eaf))
(k 0x5047f8555a6c72bc85948c92249d5064a9d864b7c9d216630f4bd3330539139505fe3498298a4a0afb9ca525424195a6a99c69dd04c14786291333274df4250b1b))
(b 131
(k 0x12364457a729488f59d319298e890a99ec8592857a5e9ba3c692eccb91d541f576618f63683159236c6d394951e5190b6388f32ccd097a3e4643b1455e469290ebb31d0b41)
(b 123
(k 0xb2c241a53384a473124609fb9c9d0f4ce133557457a364b90e9995d91d04246b14298e31d33478429fccb23c5766687235ff1935a9aa32349d6588211a68325)
(k 0x4d5fe3051b0c1b49326787a932be72428d21ff1b49cc148d3921682196ff24cc3174af2646913349a82c18c8a0dcd233ac692e695a3691c243498e3596231cc31acb175c65035d)))))
(b 142
(b 168
(k 0x4e6ca9fc25475b4eb2ca9fc6553494286324093a95a6693cd4d30c338ada2ca451748115cc35d58d38c9d5085964e75c259a285a74130498a8284ad260a7299884a8285306374d)
(b 120
(k 0x2828c9c6849473f4e4ff13a1968ca841a67ecd4361267c9c3ac9da6902a0a3210325435354c47b4ad19618958c34d3359e3ad5749d355856b5ce130f)
(b 162
(k 0x10ea3a0860ce531504cd81a1258c6c21281ae8b0c24cf66929869a7270895995ea0a32ab9824e83dabd2b619630f)
(b 108
(k 0x24d0f48d2546d374acaf13657c342168292b345993a4da567199aa1)
(b 96
(k 0x57b0e1e7b1a5332d4a12141d68f1ed02b938c6194d5c982998879ec8f2d4a348d33848b971cac1829f28c7b5090a23d7337)
(k 0x50accc10eb49e9eb78a9a837f53e1e172851a4939f85ac64c11845cd356534d0d3366e8f))))))
(b 162
k0
(b 146
(b 172
(k 0x282a1494c10c39ba1a60a6c48cc195a3c2151247982bb0a0c660eb1)
(b 182
(k 0x5e67292cfd2f55d37049a3c7b4be6e9b3344e982bb07f1eeaeb1)
(k 0x2729bc2d2f43410baea1b41494b18db05550a6d9428d424796260a1a66d0637094a50709fcacb142d075093f2c59a9b8c70a19ee0e7d946cb14395a1658a4ca0b06bb19)))
(b 182
(k 0x5ccad3721ca32dcaf53cb30b35a96e60bcc75ac4d307b849667594d7d9a6bb)
(k 0x23e671b24eeb2d4fb4bd0b2cc49813f47dce83334e4b18d92e183332cd8d4364e9aa6297c24183332cd423ec93a569b8c199c26bb19))))))
(b 171
(b 199
(b 132
(b 190
(k 0x9fd34cf4ed532eea993e84c44b4ae6a6a7741)
(b 186
(k 0xb9b9cc1274df306a3c6d09153d5aca1873f1ef065ce8e75d34b48b2cdd8e9297213ac739d3f2e682f713aa3a1238c61424f757)
(k 0x50677255cd533fd354fcdf444594eb61a7655c9f2bee615f576f8c5b9ea7273369da8e27cf71a4dfb299e57cff5a6a615f98e0d3751e831b)))
(b 142
(k 0x87a4caf0a7c9d265799ab14cc47a6737057b0cf63acaf4794659906999832b0b5c264e9da66af87ead61e60bfc4c61e13aad53d43939c659d59504abc24cf4cc58b8e56c7)
(k 0x49ade6e8f09349d1e5dbacf308f95976439627996709073cad8209b99c6d2531ccb9b8934dd2587b8cff)))
(b 132
(b 223
(k 0x13111321e8e9baaa4d537a9c9d235340f7254a52657a8ea68c31edce29a8d594eb27d8f3f169554c142712bb846b1cafa6a6a157b6aab291834d4d6a733)
(k 0x4eacb294251b0c79f9be91a3657d349591a3da1eaba674129ac8aaa4089f4cd82594992068227e9f26448d267b3ae135d))
(b 148
k0
(b 142
(k 0x2d56542444eaeb2d04849266390999d344deaa5a98221f4130533898c4acb254ac07a7b4d8ca52d36135d2068d8a7cd55550c9a9ff37938b129a9295e9b3342269bc3b1e7f75)
(k 0x23c9d4948491eaea8293)))))
(b 131
(b 217
k0
(b 137
k0
(b 193
(k 0xfa9f3ac3546b4690a3ec956d5954d2841f5aabca1687844de5630f62610b0b59c46a3c610f487a167d50ca192a9b41053899365d8550e445234af6a823cc74dc8591b549b1f64b55)
(k 0x89cfec227f1348cff24eeb41089a7ceb6395e7fa250f0ca12a6e2aa91a6698b55371239fa367fd06eb25))))
(b 167
(b 211
(b 99
(k 0x2e4b7324c12cc63a56478cb56b8c2156a919b25c830ab4c709432e822b9265d1fc551f48f64b7cdb)
(b 75
(b 137
k0
(b 193
(k 0x4f9732b4fc9fabc9b19e61ac699bcc4fa5619eabcd5655ab7c609728d9666f95e47962d904fad4d65c97624d621266950582e3)
(k 0x1833346d2b2cc24e5699a2208e93304b150636e343cff25693a168792e88a362224fad4af3ce66d51435a9c65885ca3c692be567e9fedf)))
(b 83
(b 183
(k 0x5cdc6c0aae60ddcdb37cd9192aba76c09829f1816fbf4eb)
(k 0xc13f4e3324d53ccc7a329aa1e91db4db1e664a26a0a6e87a4e38e326dd544ed1e58848dab394ccf67f8479a46091e1eb12934f933325d6b5))
(k 0x46c14a8f4995e8c972b531d2308f34c94ff))))
(b 193
(b 203
(k 0x266899365799260cad6748c9fae6b1a66f32ea9f95f351358ca4616b57296567fb7c2d55e5c9823091e0ab132d54242889a47674ad414ccfad90dfa7a266092b9992ba0a46e3)
(k 0x21dfea59595e31c859a891abde60eb52cacaf48c15f8bd0a47356f848cf66b0fec74cc8f5044fcd665a46479a5c6cd))
(b 199
(b 123
(k 0xc72d5332147fa4e31ccf5052f5790b3512f579aa14ac76fa1699cac3fd338cbcc31d338c9338da1ee3)
(b 184
k0
(b 203
(k 0x12b31cff5053317199a82609626a9ff1b4bc11ed93f63616a8f59d433fe56639851127699871cdd3f304b150d678da627fa1e9785969ee3465412bd0f3fcd91815c95e7fb7e5671)
(k 0x4ac7b27c9dd04db3ad2f))))
(k 0x504a192a1e9aa2295db40fe34cfcfd22662c0a227192349e6a44c8738c5d67e32b7c6122682cd07ec6e8291a624fd2fb4b0287a4b4d))))
(b 217
k0
(b 123
(b 191
(k 0x227756a8fec90697190a1098a36873390d5515927f90a1796399525214af506727394289023caa696a9c6468d52d4ff50c8f428da4486a954851a4c19c69f9aabab7e7319057c65aa11a349556adb)
(k 0x119514af0692267e8c90a9cad541059cd658d04873fd2b574616ab24349126f99291a1ec08692248f43e72aeb8cfd))
(k 0x8f38ca5354c92324e4c15351971a6a505927ea04512eaa1))))))))⟩,
⟨(b 178
(b 155
(b 112
(k 0x748fa812f4ad0ab5ea7a0d687088d9c8e6f2ac734e9a28911d8a93a3c93e27a8d4741fd8640d052d74a8423ae927479509927c87cc651d5e8bd2750343d128f)
(b 147
(k 0x27436ea68793ebd0fb5e91a4fa7b3913295c551d2529ca3ac9)
(b 175
k0
(b 137
(k 0x2d61a8b2140b5ae9d6620bb458d6b54faf4ad0b5604855ea0e16b0b9ca5a9d)
(k 0x13e8505751a4fad672959ee3089f0b9ce4d65dc2dd296864a7f414754d5d5390b5ae9764d67264c2c11d925d8bb39a7e1e9d)))))
(b 99
(b 175
(k 0x7f30c471bc8f26c6b34495a3ae544c81a0a7b8e68e8429bc7f559ba47626b7)
(b 151
(k 0x274379121cd3d165b70b304416723990a751193fb4487a7c94a7aeb10f9490342d1d36d2d4667ab7)
(b 103
(k 0x9d86c3d05224db21e3791e29a269b9fa96847d3d6e9593e56c74eb30a7ea2613e46d34fd90a1a4e5213ee3ae5)
(k 0x1395d51d34d3d13ab559499434ba9fab28db4150f4d5072de1a1a25ba6a7ea24b527c9b2663abd))))
(b 106
(b 147
(k 0x10f3cc852d47471454b91122644f214b7468d64fa2abd0de5591631844adc871fca621eb718d1e13f0f59444e525691e44a2b1d264d6a9)
(k 0x28254a469d4346daf5194b44150f435194ea3a21ab56da5ae93e51513d4e9053e51d45423e263790e4ec355219444a328f33c9f36d7ab7))
(b 113
(k 0x10e2f9a24d96a8aa24eb264c102ae32894557a23ab29cd1f454ab06f35bec7f17cc354b946d9128797a5482ae82892346f1aca55b9d6e9)
(b 141
(k 0x10a4e9b69cad4a92dd2d4545353d918814f5d68a9129688f2256e8e9b6e91f24ca2a03fcae9b294cc9945552e5)
(b 147
(k 0x12147489324d3205351e5152641f71d359a298a327e83eaa4993452b43e524e62b4f1358c9fab28f24c88906f5ba3c7d11e6b54a2b33)
(k 0x1b691a1e75899c3d6a8ac742f56ef920a8796e6d847a36328a89d43d19225054f50b454db476664755d4f4689d65ba0515a0ba40a9a0add0f3a4592d48f8e9f220a9ec74f96da2ad3)))))))
(b 186
(b 147
(b 175
(k 0xed078cb4571bea62a63a22d3ec314f87a7ea3a3ab5acaaba6713121549723a982448ab1dca11ecaf27c2aa2290a3d7ad7)
(b 181
(k 0x13389d55194754509f99c24f942d110bd84a1e28ebd47d5276a16d7)
(k 0x252c34655144484aa494b2411f5d273092a5ae5da8a76a26bd15691a1e5d854c651d89bec7d9e230e224b9da9ca7a64a3e919f28ea0623a91bee272d)))
(b 175
(k 0x11e50b0cbb1ec9f0edafad691a265095f47c594c48f3b4972844592f376b96b53d332bca108fad5432869a26b072bd7ad71615a942a19daf187a242d4995e97221e7323c3dd567f44c97509a6c1)
(b 151
(k 0x4e63298a0ad725d0309e39a3e90a3a8ca725792e61a7c1096bc3d454b51d484fb40e9a13f099cc8cf706094d86449b70b)
(b 167
(k 0x6bd143267e50a5a0a187b3c9fa7283a66d73ad7a754840b11cd3a99b5ca987c2c2428b4486da148b15c735e95e17a39af65ab5d071dcaf30c974e8fe9f)
(k 0x20e91c847f464c920e90a16bd3046da1e96a3250982d305363f0f6b9b660be442e0e272bd1399fa22968b256a6a1db4585a761ef1)))))
(b 194
(b 134
(b 172
(b 147
(k 0x1092728995284af4855155113578a12a2a744a91e5dc84f5)
(b 155
(k 0x13eb523ce9085ce56a5da329d4252d2b4c9)
(k 0x1ee729d1cc851fd2132442d524ca3e9094309434f54b4102a98f93285be42f9769f85f19d0d919334750d8591e7c884a3e891cd514a53ebd16a0fb5dc8ccf1cc75a691ea18b0ccd1f1ad3ee9)))
(b 151
(k 0x133464688d6b99f68f93f3f844ccd395151956d3d25e4709)
(b 137
(k 0x2a5f63cad4f14b4f93950d0d6458ce2f885c1cfb3f95e1cd1e0e68b1fc892c48f4faf4f5)
(k 0x509e309394556127c9f678a1a7aa2c3ed315552d44e127ca528f9e286a641ae12969ca2749693b09484a9396be2f435a749b324a925c9f22ce591a6e2a5eb1d))))
(b 166
(k 0x2d5ea54c74f94850923a359a269ccc4355a5e96e84ae44eb752d0b736d7a699390b52243ebd3ee3a9685bce612a109d8ea12968275764fca52d224ad2de1ef1)
(b 174
(b 172
(k 0x4e952a7c7509394bd15d5a9caba97b331094b50d5497ab9072a5b334e827add0b23cad17c97548b75ea844e63a7c8a0be55d425529694211eb71d57a475833b5caaf)
(k 0x1214cdcafb46509133729ea85dcc2bdf65ea5a86810b41babedca69a132307caa5ea86a12969023c9b6699425e9eeb7))
(b 126
(k 0xbd08493b213091d424e57a96eaf10d42642a1214f1242219ea8c83d5128cabca11cc85af884c0cfe09d30abc8542e460feb92bc9d20685a856ee9)
(k 0x54c24b53d4bd0b58e9da90a321451093f1d84a1499a1a819b61434136d199098288899af45d50a50c744ce3a94a42e94d4f934c4757a679d2f187bdd2d)))))
(b 174
(b 106
(b 147
(k 0x11d4b5213d4fd1395e9eb730bd96a422a5ea274a92f67259d5b51d1d8ac8c2667d1bd525292a4e9426d97a3cadc2b623aa5094d7064c91f4cd5156d474489fddd4351d394d62b0f)
(k 0x22ab709d879b621ab94453914191c75eab54b413b0d36d2356a1229af58aa5a06156c3509285334e4db15bbb9123e46f21ed71d5baa423a8aa723ac3d2d36d12247153068aaeead96b44c3d6ebd))
(b 114
(b 115
(k 0x2730f41d1548ceb115919d64e9b699a0e3981ce733341c45c561ed7)
(k 0x2e51535d331b422a7a9a6b5448a522a99729b6854b426a8590aea83a5a7aa1a84a748793a6e8c27a9b67590f184573ad0d5c887be4db4b49d030c561e91b950d3adaea9))
(b 90
(b 172
(k 0x47529096a25aea19431547c5350d4b509c1ccc509ca5e86bb0d4f2862ab1a3e0e52596e39e5d15436676b0b5ccd0a8a884adce5464a7c54ad509f35b)
(k 0x8ec556b1cab59b67a95bb18c3dae664b9ac35d7a99a42eb139215523ba9eb5ac65e88ecb54215339284bd999eeb7))
(k 0x3941e5324b942504b94cd5242ce54b53a6b1ea96bac4e819e3b414283cc55729689cb952d1cb15485430f133449723b91a96a2a6e92e1299caa5090a71548542b7))))
(b 182
(b 114
(b 85
(b 151
(k 0x4257a671c49ec2c611651d05944a167d902759a24f9ea20a394ccf54750b3449f4ed34d3)
(k 0x11d272848feb542ced20447e1e8a96b6449f18d5d849d6bd07dc3d126db4c4ca122f52187a067ea327aa2ae5))
(b 103
(k 0xe521216a898e902969ca86ae49d0fb45a425a93e4e95611309454e5434fed7)
(b 115
(k 0x2649d4751527c27499b6912089838c2ab254fe42495434e9265163d84ea2d3e2ae2ad7)
(k 0x618e9cab9264d725c6d0895c932609024bba40c2996b81f5324f8e3397492e83a1a08ed74c27727c9b434f51fd6a9d))))
(b 106
(b 151
(k 0x46ad44504e9856a5ece5431b495044ad49b6ba7c2156a228da4a882b5e728a9ea969d43badd0b06b4f91a4a96e4c855c250342d1207b30ce50b1c54d2553ad1)
(b 147
(k 0x3094284c84893ec55bd422642849f66daf48498635aa453da22361e8fa3b15)
(k 0x6ba7254c24f5474892644448527a8ece53a475522231d7a8215af094462ab505e689424f9150c2459a28e93f093b4ab448224ead76d844b456ebd)))
(b 98
(k 0x1330343c8b3a41f10f50a0e9711c07f4ea1307434a94556a13a8b72842672829ac1de0edb0be3bc3cc34543722a8b5e85ece50d36c893d51943d150ee5a9524cd3d4fd679cc25d2d7)
(b 218
(k 0x21e198530ce2a7ea1684a0b4f1126e962395153a50d424b533ceeab10f8599e8fa7a829f61397da24c9484a9849ea0899cc14a1474f5434a974829ad4c32aca52a443ce9c0a862ad7)
(b 134
(k 0xe9c3a0e8a98c4b344425424c86daad7a7497c41e12729ea2662a58dd26b15274850c262a90a16769ea53)
(k 0x172c335a5c429ee298ee6ec0c0c342c3d2d3a4661d254a2ac3274a74f1425890f2f5394b51541ceeab))))))
(b 166
(b 114
(k 0x1a31d484f94b5153c421f338ea6e6e89f42de296a746b9b63fa16759ba4eaa443eb685a2a10b4ec3d5f1fd09788c11fc8493e8acdd0b51c84a170f6b9d6bd)
(b 98
(k 0x1153bcdc22af19ba3e6ea3b5b044a74d6bda5d33078c7e73032f41ae3abda3e87a6e23b1f4642f63aeb1331e4d6db3d6b6d7)
(b 210
(k 0x879ad630455b8ea3393a58aac5334478a2a8ea126d829c568ed740c2d4ce5082856f1596842543154b5212d4f2142b74ccdd35d5223ed14b50d2a425aa15ba32d337423a895bbc53a6f)
(k 0x87aac752dd1f21a7ca12a1b4443daea9a865bc550b))))
(b 158
(b 172
(k 0x2dcee379294569eb18a7c54bd22af13acfd47a676b1520b750ca5d264a727ea425e9a67c8bd2a4e98e84cd4f60a84b98a8a0a329d4551d78d6c2de5278a665de2aaf)
(k 0x216b766d435ed6b53d47274db46456e2a6dccc142b786cdceb))
(b 190
(b 134
(b 114
(k 0x1ea851b4811ccb5084a25d27296a9d0675593e13b2145516424e6bd06f22c8f1cc7d84a1aa90425528927d593d93a0ceab3ed162f4a9274e70f)
(b 90
(b 172
(k 0x3951553ce9424b508b4f9fa23f618a9ca891155a95286ab519)
(k 0x1150b5d36124b5194540bedea79ba4ec27367a9ac82a1a8a89b4b53915ced22e127ad7c0a71584a1a8c9b64e9eb371d28fa428ca0aeb))
(b 98
(k 0x87a746f1f4db084af5128b0734e916449ea8a85ed11d644a6c4856a7289936d0f5e822a2fb5c250f749ea6b)
(k 0x425a29d2544ea6c9914ca9045c24e514c8608bb991cae2e6478790f3a51505e8bcd144943094b4f515b5093244b94d6af))))
(k 0x2dceb39a84771ac952ac5585e3596e758429acb781a328f072a14de0e677819429f09d0bcab22ebe1cb213d52d4651d3588aa84bd5babc22477275167284eba50a7883ba549d2157abb))
(b 172
(b 106
(k 0x47b94ad36cf51fc9d030b3663478fe448bd0b27c9ca424e9d2969ea6b)
(k 0x4498ca11cc90a2a7722a85a427d9ac2b4c639a2a4588a8bc6b11d8a92c8b1cd313f82257b15474b52b6f68f2f6829e28fa429f))
(k 0xff1536d633a49720a909b70b3d4fb)))))))))),
(b 175
(b 137
(b 111
(b 153
(k 0x4da3c1c6169ba9e60936a3234859823a8d710b6b95f7d268579351a99)
(k 0x2073b154710b15ca6cc13ed071654e5367da0f134444c8e251878a7e0e133396093626c98ab278a9a9ca32c12b47b1fd72344ad265332e4d73ee230b))
(b 147
(k 0xfb8b84c93546c135c9f26d130c17d9368995ab91825c8ae9dd2d34d4a9095ac332c0eec123d4642a2656a426aadc2e4ee4d9aa4ad3b2fcd3479da8091a8887dcb48d26d1335562af)
(k 0x38b04ad19d866c9366a9f6588c2cb42838156c1cc18989dae45928cd92c4b71a2c18cbc40711dd824aa62c337d462c9366593e56880ab4c15b97e1f657a940fba8e15015b95e47ab49b89b4ced)))
(b 95
(b 142
(b 111
(k 0x17d2e426dae46a325c9a27aceca89da8ba1a54467364f7929eac1)
(k 0x21a9b3b511344cf2224795a1c56268887ac4ed4dae41dd466893658b0423d5e21725295824d95ad3034e1677579466a892cb5628684ae5ea327d82c5))
(b 147
(b 106
(k 0x12d479d44d9765f86a359a3252c43897e589764d91a17e47d0cd1699b448d1a8790f968feed0bf42dc6908ca469da1c5863f9a3111624789a308ee07a8f4d91a1c6771c49b3f9a2b9)
(k 0x7dac672c135c7f23ca51624d8febb27cad2165d86744cd6959263fafc1c55a3b946689265da2206a964f6a5698b93b4a310c7524cd14d90f28cd13cd82c3))
(b 132
(k 0x60c3416a9b1b52d8691e2c8c624aa523da627d0d2d52b2e4f34e582c309b5aa5a588e236810fa99ae4abb4c5a686abced)
(k 0x226739870f0755aa5a468fe5c84dae5254b5116c8af69bd4d70839b9e673885cbccf1a29b8ce3f91eafa467aad4d36c9e2c1))))
(b 116
(b 132
(k 0x1f6d33047f10e7ba669d8fe8f142629e225a7d9e2a13893e5a8b92852d314b54ed361f6368eaa169b0c568713ec958fe38a26f13b50d968859ac2b5ca3a90aa119c92a3d3169a02af)
(b 147
(k 0x25e96bccd342d13344a30a187a6c2c5f635a563f9ae898286262bd2cd71ac7f47946d91f6859e6b70fb3886ae16969acb14ed5a5199e3fa5643c7f4ecd31ad132dd1eaf)
(k 0x44d5f0f35cd91fc3f91a88936f534c12b5096a8f2c50b2edb2c103568f69b652d8990b68a32419e6b7)))
(b 158
(b 106
(k 0x32c989ae86a270f3b4cf23c142d385b7c2c6ca889a689bd49d96281a9e87aae679f66fa0f1910d56a8610f50b4e2615a931ed764ed6247a566899ee5)
(b 142
(k 0x2c53b34c2c6225a9aa86a022430b32c9b69ab4869425295a5aa222e4b14da3ccf)
(k 0x60ac4b9284a557d412b52325c15b3b729ea659a66091e276ad2d463304fb34daac3044df6d3729da869623ecd3364cf85a3215a47a82d3434c13f5aab7)))
(b 172
(b 131
(k 0x56c4d434c41dd4a51936c31137294a24ae556946989e6b714356aecc5027e4ad526d46c1)
(b 142
(k 0x4db0cc144ccf4ecb11aa8684961a8ba3d8285a7688b141466f60936b5)
(b 147
(k 0x23e5a46a224d9da89ae4b110d6aadcc11aa2bcad3c50d27ce22b47b27d363cd82c3)
(k 0x5193660b0c44d266b8aa8c9ea3f9aaaf2dd070af26d13508b538c9b44e1aa19764796260838e5aaf30413ec16195f0d6abc4ab9466189f2dc9718c7f26c4961a719e72d55daa88a0ec5))))
(b 186
(b 67
(b 142
(k 0x23dcaa52b4b29f680ae4cf11e01dcc657b2b940e5ca4699f01519fa349aec10af4784798c3541ec14ed4667b141722b8eac151a765695e498feb5)
(k 0x9b5aa5a47a024392e3f9a65db54d907dabc9b5c91e68946222ad3eca30af50a6c92b4d8667b94364b54782bb64fb3f4cf2348751976c1))
(b 88
(k 0x1194b586d5364891465aa0288b7cd32ec56946479761469b3ed1134d86e5034b7d863899e15c8f1dc873946287a92b1adf3c49f34d46c1)
(k 0x4b5192d44656a96b7cd31aa1ab0d28d113ec7f345727991ee51be4d8d952ce54b442e5e67a1a7e87adf5193ec1)))
(b 193
(k 0x146e5083c4d46c132cd511365a325c936799a26798a5aabc6a9e26796a83982216c1285460e536b4c5547adc0e5799aaaf7d8ce1aaaf6798215ee507557b553744d1e0c560b449b355468b)
(k 0x8f62a8cb72bcad26cbb0c15196e579768693688a02e507ea8c9b3450d24d82aba0f13047976e55798669982f30af8694a5696a101b295c6931536125c7a1aa33cd821fa56c95a6d5))))))))
(b 155
(b 193
(b 177
(k 0x8f33ca1344b108d579b271c9436572891a417e46b54655794638a647d91e719366a9fe68b146a840da27f962af23cfe0ce57b6cd54d8db2dcaf14268962d9469c638c53344b7534e75d622b5)
(b 168
(b 106
(k 0x2d42364a87912d53fc0fe9f1ec8d5a99e6b9a6f532c186a12c64a94a22e5)
(k 0x88ad4c54945cb95411315ab6d7546cfb20e699365d87fb6cd53d56ac32523f91ab1a4a889a627ccf28cd33c8d37da36b7))
(k 0x2dc4ad5e5bc5cc326cd505866aaf2dcb19682d68658942478a9cae5a2fc6b50da6d592c3d374050744426b494ed5e5b9b66ba2e30cd7839ca8da22ff)))
(b 157
(b 106
(k 0x2866ac652d345310d59da0e88c34879a64498a6796aff10f3c98a4c96b0b0c5969a6889ee879b6405115ac4c4bdb208f9fa5f1145d4771a1e07f4c97e3193686d253b4b5ab25)
(b 112
(k 0x41e6b0f61d6310b6cbdd1b22d2d34c434ad6aa4a8996a68afc56a26db)
(k 0xe344a1f134954736c51851c353587a3696ac67b97e6d883ac7354352546c4ccb51126d5a08da3a4f0d58ce322edb4451b5ab0cb105a962f78697e80a0683824b634ccbc19d32b533e16d9)))
(b 187
(b 174
(b 137
(k 0x83a8412f68add5a579aa5c91f3527c9b2c45ca64c1)
(k 0x16298abdab2b13e14ce75b92a619764d8af14d2555efb58d3f6aafce3021547355796e4f94d525355d4e52642dea6a6aa32569a0e4948f1accb2e4bb2c5c70f))
(b 162
(k 0xa16aafc9a9a26991e679aab7314b126443e6a5f9a6ae96e83abd17)
(k 0x12b24a5898b1951d1b344b736c61a2e24aaf364db8c9ce5bc0d1126a15d6aabe8651936a798258861a3cbb2c4898c98a5ba6e38cb99c69fa5615faf306a6214c3a1b564b0f40507)))
(k 0x256182c38995e94a6ad52566b98269bfccb4dcd90c342cd54f5374ad1b0a15791a69c4e6adb))))
(b 160
(b 163
(b 183
(k 0x3fc755f5574ec2b5bea59765199652a46d33ac2350aaba7675b94b0a8eacae25faa233497908fe9c9a32d0618b97e2a261354d15c5391f4bf519eec1)
(b 111
(k 0x55c7f37d1748c44d467fa16c14853b444eb)
(k 0x14657b6cd54f52d0b76f8b757962ff222bc95e9ea521fed35683fda672a16af1397fa26b72ecc1b2a242bd3d46cff729aa1a72985a62919da88d1490a729e9da37e16277214acd57f9d6c5)))
(b 187
(b 119
(k 0x354f3444bb344b11beb6a22b0bfc25713265be5d82fd42d33f5ab250e3879b21bea68e3659596e25658b7d9a12667b667319)
(b 123
(k 0xa7ac5173fc5962679962b72fcbb112b29fe58a261627b10abf4bcfd9299e0df3ae3cdb484356727f4cabcd7)
(b 131
(k 0x16e87a2642a569ca2410f5dabcc176a227f97e56a6565089cacd9529132fd46224a12fd5e17f1321d6e344af07b57aed2f3acbf4c847afcbb254994accb3455b25)
(k 0x90d1451173654e42fcaa42a7a9caa2909a2172a32b5024aceb3048d2fc7fb2c9430eea9c9412fcb12edda22e8ce15655c9134bc7b234eb2fcc34864a99))))
(b 147
(b 181
(k 0xcd264bf0695ba4a8d33c3361f3b30c92bac1ad3d5783fe1ead294ed3448f2fd1730ca3a2887a5ea50216fb13a38614e6829dabcdf0b99d713a3a2ea08bf4bd413ad5a9dade4ad3)
(k 0x2bd452252916e429726196207246a148f2fd5e6080e682c12fc953347b204b923546282b107723da6af3453325))
(b 183
(k 0x1112baeb3fd0f4ecb72354116e2cadf3acbfbe9fe12757b543ddaab7a0b4c2e6c147a168c9aa9d9c6668295da5b8a0b0d424a9125191ed50776c9425296ec1699af39)
(k 0x11319a3ca826d9da177414c94144ced62c846a90b504893452b0893355e61bfe429ea2e799fb45)))))
(b 125
(b 163
(b 111
(k 0x11adf354216df51bad0709cb64142612e5be49cad465f93ec1)
(k 0x12d3350b2dc2be1676a1a56d157508d5b8ea669d67a9512fc7951cb74e489b365a83cd404f6267795a16c1518fe7f9aa5b93e5d9d6c5))
(b 147
(k 0x4c95b2d27d39484bf2ec3d55a908c63f98275adc465ea90842deb3548676aba1a40d650cd819fe43dda68a72995165aaf)
(k 0x5da0f1321eff2fcb73547f847c5cfd038a64c55796e7e9aeff40e5aa29d683b3412d6aa65355789da0eaf304b73558a15e7f15e6f9d6f51c5073056b0d)))
(b 105
(b 190
(b 163
(k 0xff0d219ab746866a1c8923da675b54f70d55ba56479967b9a634c69234e523d9a689d6df06aa356e3c912758e24da8adb)
(b 131
(k 0x89c44d53f43953dba85bc2d13334593466a25acd2ecbf0bf7fb964b21)
(k 0x15e4dbd46141c711355ba0e7a8d50f75061a9aa32a2b7ce736d363885bc350726caf23c712665acd3ac96a1a1ee88932f520437e4a4c903213351a7f91e226b932cbf4d9d6e5)))
(k 0x17f3532d3d514bb264227358884c92aaf204c390b9485494b51ca449be5a9ee25644b54b53083cb95b701))
(b 163
(k 0x23d0d26d0b394c511268a16bf0b57f9ca859aa62ce4184bf759ca5298a6a9622c68d862985bf8112f6f9865a9ab5124b3960cac4d4a524982db)
(k 0xc2d707fc3dbe929aa95a1a5fb14db5143b65a9aa4295a1ea29aa9281ddaac136d212bcdf2fe16d31fe5f912a2aca429b621e5fcd54590a4a305370992bd865f96f0b3fe72e5)))))))⟩⟩,
⟨⟨(b 125
(b 171
(b 132
(b 151
(k 0x15e251a4554c52d5c49d5e46094663d04154c519d1e41a5a5796b21)
(b 123
(k 0x479558ee32448728cb52dc3f81fcce6b23d0eaf)
(k 0x12108f6392e338d20e74757a64b51137aa4247a5a10f2d9595e0af96895b115411e9a3496abcbd49d0ba348c22c9065a8d721a3a2c51d45479222dd0e3f96af7)))
(k 0x8303369ae3799067bbd4419b279a750328c4b4739593e819e651b042b6aa4248331d1955e5685a4cff2dc1832b4fd0324d1e8587b99a7fa3c59cac934184651ee318195a3266a5a7328d0b63a26df))
(b 151
(k 0x2bcc75752b40c41a4e9580e2935a90f09484c531daaff41d17041c85aa359d64e9126c9830b)
(b 163
(k 0x11742cd7090bfd9a257134d56a7bb54c741cfd)
(b 167
(k 0x45bccff3f43ce2608b79ce444cf39cc66ba7aada710d59592b3cc8b21caf51e72a12572d1be2166b4c4c723d2b44d5e7f8d7087359166b942af2cde696a2e839facd)
(k 0x57c8616d540d0744cfd19a7e9fe81a0f2d)))))
(b 105
(b 171
(b 123
(b 132
(b 71
(k 0x614248ca136909b6590e4793e1cc8f57c85010afa3a7688a828d857a1c9b2447b20c9f23ecaf5)
(k 0x39a5c991145723cd70ff3595e41a7c26f3f4b83e6b84db1c5728ccb339be4593e7b067469ae509be5785055f21368484ae390449f35c25234f287))
(k 0x34c6deae335d093fcb70399a56a519060c29b1a4cb4b612718c728e26df))
(b 158
(b 132
(b 181
(k 0x17d92aeb495554105ca3c975fd366388b5d99765)
(k 0x1655d5cab4d2535555410a7c9535a4ad298aaa21c9b32c4b90e3c9a4df2eecaa0bd410f65a3a7e489362e66e22c8d35c79504a0c6dce237195a5711e5413d421c1e9d37cd345))
(k 0xb70b3b7cf55aa6c297459b9ca7aa3cbb31c2eebea79ce1269b2edea65b8c5948f9ba166396e5d99721))
(b 186
(k 0x1211851338d094fc8998a5a992df40c425ae96830b24b552dbe719169339c8d99290a4a88a02aba5a73a745d95e639ae4f89f21c911744398e5a95d57459921215cabc47906458f6bb324c2d5)
(b 95
(k 0x49b95232ed093fc6b0736391e6290e25c872748b5d8438e635d142ecd246c855ed519272889bd4c7359fe55c6939d3a62541499ae0dcc91cc9f1a4bb05b1a5765ca1c90abdab55)
(k 0x89a424eb95093fc6b2dc9307b4c5716c65a4ea0230843b9ed223c877a97708e2b88a3dd94c754cd750642d50b57384e4a87ed15694b4b7275414266e34d6542541909af55)))))
(b 163
(b 137
(k 0x11784d2491041554695792249a1612fa4ac2af7fcd525047cd51189839cd5454448f7fb4c72a4a2cb13aa8af555ff21)
(b 132
(b 186
(k 0x1ff255552d28f310617fc440afbcd968eaf9d6a99ee4fa2321)
(k 0x88d2525555134fd374c405d57d1e4a989ff210978d9caf70d34f92e479362f28717426b09439a55e034a1c1fa527d232448d55642cd))
(k 0x47c5e26226af4dcff6698edf01be269b26e8f2cc836fcacf7)))
(b 167
(b 123
(b 181
(k 0x11e4db6c4381a64ac938d23339960a234a1c9f22c9957a5ad5143578b250a5a309b65b9fef3)
(k 0x26cf30456a9e6308baaf0b4214e2b504aabdaa4d91e419e669039b8e2657a1679a8a98bd49a9e68ba0f2d3f40ce692649f23d1b6a9063089b20c8f3fd13265bec9))
(b 137
(k 0x2ba96bcd3f4ad1711e509969b39425f2144d319688f729feaf2ba908e2b5)
(k 0x1e74555425ef3a39ae7fc84fd2d41936d4086aabe5a34863b55ca9916d325428d95e6f88dd143ce8675c84ff728df46cc91e53f2bc3483791edf6496a75986ba06157b565b2b)))
(b 147
(k 0x16510b95a266c9c67ba072550485c64292e34b5ea69aba7faeb111436d9ee95a328ba267a91e969e619ad37faab21)
(b 187
(k 0x4ebcd551e6d53fc111a3a42ff5c64aaaa2e839fa899e6d31fe1e6db89a062430324224288a1d5eff6a9facd)
(b 183
(k 0x61284d50ff4eaaa6d8db445033ad550bb6daaaff3f51390b4cf52160c265c0d1152d372de428ca26719fa6490b2d5130bee9692b8aab2112f88b8cff3f5eacd)
(k 0x8910b9080e4ceb6c2d134441a52185a0e799ae6f91e71c659a95cd5313f4f5)))))))
(b 120
(b 95
(b 171
(b 132
(b 82
(k 0x4acf34b4df26c9f157799020d36b4dd367385789ce35048da391c3ce86d7)
(k 0x1ecb213a831f4b63c8f3359161ac69045418d6184b21d83c348e22e8b29b8bce69712135abc4b26c51c6e348d6739e64d8a089d5335cf7234e62d2472752d37c968f06b4b86e459369f))
(k 0x12352c42cfe968c926d26d739c6b44c609266b93e109a1a6d4f4acfe5d95ee30718e67f4d92d26d1e59a2657946df033959ce4f8a6859769d))
(b 147
(k 0xb2a5b1142c37d361a55f0906ba6e12859ff21)
(k 0x1fe711e68c9ae89837cfe9b2956d4847d3a503091213a5aa1e692b56132d06fa6e123582be32ff42c26cfe4793f096aa26cd09d7f888c0d1327c976a926d3)))
(b 215
(b 132
(b 171
(b 65
(k 0x2d27913fa3a5a7d14cdf2bc0f27d4f91a3d52d315014fd1ecd08f5d4f2f708f3ddeab4a12baa0211ea118430d1cf732e428b157b4992a6aea2ff555acc527e42e9)
(b 75
(k 0x3d8d28b2bd2d274a50c596ad264cac4ebdc09da6caed2a088ca74d2e9)
(b 45
(b 151
(k 0x114465211c8aa7b14490a94b494f5a64298a8269)
(k 0x25b6908f3c9bef72bc53022a6ca127cf652839a3c6746b34358b2308f222936294f53cd57304d28b21296a8234a021472b91a6712cf727dea27f4d3cd55316427d))
(k 0x7d04db34da37c9d22cfa7b055274f613a8f458fe419823d531484fa690677b94a579313e9e68d))))
(b 151
(k 0x4242ab03a68669f41752e65a8617211c41c5e606942b3445176129b865a8616969ef19)
(b 123
(k 0x296572542c0aec94b9165784d9e6574fc4c13f1364a5a71c4422d4a5788a3691a2e8d319116579013488a46a7e1481552e7b1fc6d0a545889a6c8b3d8d48f1f48d10b44cae85b890922caf4b5e721)
(k 0x25b2540d0b44d012bc0afa3c4e0272921404af4e4e54b6127d4640ae7fc0cf3909ca8c84f9372b2bc1a4e2509cae324296bce128b047c0e42f7))))
(b 146
(b 171
(k 0x73a7d1ce732cdf3a4a324c26e8f24def1907f749ce458714e9ca4dc6f24c7f6fcac4ddbe79996cd)
(k 0x44c0dedf9589353ca3336260d69f1ed2b24c7f79c24c534ce93dd070e9b88ba4998251a5a728cd799cf19))
(b 142
(k 0x45d1924c8ca1a9d53d3f42c1273f28cde6595f1307352a8e51a7245926578930ff1923ca34fcff7483fa0c3174d599cc9b14caf28c5bce645aae519be5709)
(k 0x11f0d0e67290b4e926799d210d9fa4c531f41e67f33b35554e43ceaa34a56399268b1e6a7a2e9fa6e959d632ba49d84b5d13))))
(b 85
(b 151
(k 0x9093aa0c2d2b3dcf349cd737ce314193a9279a9a96a63093f50745c0733fb7e12ae90271ada2fb09509fe968eb42d3b055cae9f1ed9a50c24f74b5ab19)
(b 167
(b 123
(k 0x3fbcc27e7e6fa5ae341c1753e398de658d6af057c85aa799be69015cd2d5bb9d6a5)
(k 0xdf4e4484af6a9ae8ba0e8c94a102398d3992bca537e727e81a51e1a8b25724cdf95a2c4b5aa9c9bec49d6809fa6b89cbcd7751ceb505ca7d))
(k 0x11342e6b216a9c6a2b34859ea89b4c5351985b9413eaf26d9a3fd0b699be71c94fd1131f49b6aa0e6f9fa8b9d66b9cb01)))
(b 75
(b 167
(k 0x1c6f514186a7e8ba0e7990d7e9d74729a85a029f8a0c365b2b069404df57a0e719e63cdea7ea5acd027cf3ccb8d16528d24e8e36f9d73912b6a9e68ba163341bf6935eae85e349d4e632e9)
(k 0x8ca5a7ab3488b94d73f444e6a6ba0e8b9fb0109aa16ae9eed538e328bba42272b26d0b6f9473dd4f2eca3cb55d4aca0ba5c622353504505ea96a2d2b18438c9bc3bdc53692a0ba5ab0d))
(b 65
(b 225
(b 167
(k 0x434f307b6a9be7ed1d0108b909be8095f2b0df64916519facd121859e6cd9fa6bba4eb)
(k 0x13f44ba64b0b444f5555130e944e4a88c05451ca699be02ba6d16f537c934ace97183d58abad247ba469dd547d039ba9eb4d1d341445ab0d))
(b 151
(k 0x40d261a84ad2d5564e341d171c6849fa7587a42c1ed04d7564f76ac6471896c0d0910918c354d34dab21)
(b 123
(k 0x9fb7c8ca1a73b8c4464a9692d4c5115061a8cb5427cc92bdaa4b4c9a088f6b9d67e839c34f3324ff09)
(b 158
(k 0x10b90a2e71b947197554d55505aa6fc34af)
(b 186
(k 0x243013152555513504fd465451c66aa4288a830d037cfdae1466f1fdbe578485aa8f4592d6645504f95dab21324fb09)
(k 0x2630934c8498a3fc34298fe908aee518a89a028ba0e7e9a67f86ac3509405190d56b9fa69c86aa8b))))))
(b 171
(k 0x10951cf73d55528ce73cd3f4ac0f7093e91ab493e7aaaa528c2d52629aa8aaa9e69d)
(k 0x1d688c95454d419cf35c49d45cc972a566f84f9c6d53cd173f59b0941d1327e579a622657d1c1f62692a573548dab01)))))))
(b 156
(k 0x11396a1af5464d70ff669b26ba1b213f4595725093e5b94d14243a2696d94995e47123c7f94289a5a9f6d838a24610bc832aa91a32869fc8f4b49d6b9fb09)
(b 84
(k 0x16a84c2c8f34cbb3fc993a44285a95d571fe560fd84ad5fe4ca46df)
(b 114
(k 0x21244cb94951957d176d95f34dca51dfe7340d0d)
(k 0x2133f46cd94451746521394db101afc4d0d0e94360690abe121669be38942869a6729327321303274a6ff1094347f44cff1fa80a1286cdce619b0d395374ae068f))))))),
(b 106
(b 142
(b 180
(b 96
(k 0x184c6b1d4d0348d3353c20b15a99c66f)
(b 74
(k 0x58ca623a678b13352ca77318c14e9e99a0a9cb452b25ecd846a8ce911a633e6965f)
(k 0x3dc0d4b05b81a7d2b03aba45327cfe54d0e6b932b1021a7cb64749f43d2b6ba4e5197c91aa6c589f16e9e33cb5265058182d53f05244611397ca65ae6b)))
(b 96
(k 0x93d4d2313281849c9d4f40c2729d6c5bc3e37a7e2275b50e067b1238993f37a9ea3082e060693a7eb5830d8d0337a2733)
(b 108
(k 0x715aa4c6b21c2a61f939ae3590e7194c25e65125132d42360a9794da6a49da84d6c89a8c11a992d849c750f3de9e2568edae26fb)
(b 60
(k 0xfb4e5275bc80a3a74a35331427ba46133b99bd5b40c81a5e87c4cd6a9146b791597aa635d2f5851399a1b1110f8688e29efb075416f281d6cd6d311da5a4e87aa695843eb695d054b4265ef9)
(b 100
(k 0x90be43d4543b5f288ce5053a4d3)
(b 92
(k 0xed7d8f65f4cc4d2b44725456e0a379d287a6629f0547489ab6a1c3df66b)
(k 0x7c9adab1bd332843b11c5f1523b86f08d11359a6468fe23c3cd107b3b84623874994b54cc89c14cf359ef030ee1f942099ad9dcf64a98b15335a870f2a4d7285f663)))))))
(b 147
(b 172
(k 0x47d234ed6313b4d88e54ae688a66378ee7cb0c179a9abb159dc4c524e344986a194299a4289962d7)
(k 0x1093b43b9628d8b16ba662064c9f66b2c48d3b6268fa47391da8f8a63bcac286f971a567da7624c8d446268fa66bf))
(b 112
(b 174
(k 0x34c9da32d5a1e509ed234244e5f282a3258a468489dc561f5b22b33)
(k 0x58c146f48c9d850ced6a23876a1a6690a5f0f2fc286763592a5fa668293b58c241d3979dade8282356b3b48e3e99b44ed1dc0a72758a7667a42a5a663b5113e4eef7))
(b 167
(b 92
(k 0x113998beed4343ee46438ceb1a360e33b6ba664d905456266b22633ac49da3a4c9f274a0ad1)
(b 82
(k 0x11f4ac4719c82a3e61c8c509325f88e4fb5c7708adad2374a3a3d9ae4f8de48d3b9ca0a28d394ed1549c8aa7e56d1)
(k 0x4550e878be4d8f63b9471348d1f0531ac998fa722397e50b5c4ae4e3ee3a37a2a28dd23e53b1be72d1)))
(b 172
(b 87
(k 0x47ea6675cc8aa6250bdd3346c4c63a8a8ce99c4c1ee3e23f154e5f697ade454f91c50144cd6d7)
(k 0xed2627ba1aa1a464550d6bad4247274ed436187b898de7ba6c0eae3618cea1a663e47d9f315476262d5116b9ac339da679c69195253d132a4f950df6b1))
(k 0x1130f74db0cd733d3b2242a5ee68a3a82a22b5))))))
(b 98
(b 134
(b 137
(k 0x33cec95c45332a4868cead8d621b2b41a6697c1c2565b8788ac3d012728ac1cd609d9ac04b558a424e50745521425071f)
(b 172
(k 0x1071073b8462389dbc5974156f358713e46f265626716e49a227c88aced073584ec1cee7b22283ccc236892d9be13344c549d1bca1adcb5c1cd602b5b93a452646f41d631f)
(b 165
(k 0x424f94dc9d11c8d1fd735052315b48d6241c1d1916a44a328a8fe13535b8c9d0b13a9124193a3fad5be2831b49e131f)
(k 0x2130141cdf19d1b4cc2de3e849f2999a2588cf391093f91a8384e63e58be50d424836fa464e95299))))
(b 142
(b 190
(k 0x74d25034440e269818671f08574932d134c4251134d3d82869934891c4754249d56dd2831098191a87883699d277043878359dc8956c37818de4190934c732686f36c9fba5269b)
(b 176
(k 0xd35bd070773790668a8ca90de3166f40d633594609b4b4e499419a31f)
(b 99
(k 0x9b414831bcdb43c41d3f4da1e54a5e7b0c0935363f8b60aa5b26c7f162879b66b20a831be9f1f)
(b 92
(k 0x1bc772a483524b1ab6f9236ada6c2878328d6f545d287ab6287271bc8348e0b5d033b4d5b8283f1ac5f5bdb6518df4f)
(k 0x20a8799c17cb1ad8968ca5e8187666d06379a31f056cb67f589a61fcfd4195224e39a064d1fcb120d3621e3de0d4b41c83a96a3083839d24a4e943df21630558ca30b28369d6cef41)))))
(b 166
(b 137
(k 0x267274751f20cd34d43b90715404454bfad8be97a3e2030f4d9461274a6b699a970f28c58c8e93cbcee28d6f47d06f1)
(k 0xf119c5f0f6999dc8ba3a20e46789734cc06e471bde2772153187a74162f193a76999468f9195057e1b8a10bc5f11c0ad46774ccdeb7))
(b 112
k0
(b 126
(k 0x2673b275d31926489039a573d414f148cf63a4935194b275238f84dba4994166709)
(b 146
(k 0x49ae63ba468fc2424e675f8de8fa2a95a468db941ae2226d262f8b6429113b96250a3f0f)
(k 0x3f847505263a93a729eca117c4995b22aad95237a76931ccd62f9071b0499ae1e218b6818be41c8c5f811e56934d94243d2336cd733)))))))
(b 146
(b 108
(b 82
(k 0x21f771f8b76f0cd3b1635ad263b83491d63476825c9e21ef1d9d97e83beca347c3aa0e6f03ac142f1ddbea190e10b1f1dcfb0dc87748de2e70f7b97f4f)
(b 78
(k 0x41d4b48c4562283c3d2b20e91882b4d076f87e7291d43ce960a135b1416f982a321e7ba4616cf7265be83a12fb)
(k 0x1157c8e6ada3e3582733772a0e532743f56cded715b3edca3ed4f1d483c4d1f11f82b5dbe24cd746cfb60a1ca3)))
(b 96
(b 172
(k 0x14235d6c670bc24e527891c5f049c9c3f11ede33823a84f13d94f8f9fc37d42339bd130c133942434a1306b677)
(k 0x4999ca193a3683b051f25639ae6b1a2682a468fc2461ac69cb9449cee378ad91d132562f8ee3dab7271bd1b498c646d2b51884a9e3890eb949e3edf))
(b 100
(k 0x509fce5095ac6932d4de23e83a3a6f5091226866df3c41d34f4e5be91a4e839ca226df41d4b127276097e77)
(k 0x1be60cbcbf47c5f1ec2b6a13046090f425393a51d7daa58689872ab4be3f90f1bc9935d272fcad44cb912760a84ee93))))
(b 118
(b 82
(b 99
(k 0x66c54d9ae258b6218d63788e2f9075b1263046f3dcdf48d0683a1efb0f748d06b7a5e3aa0607a568790e12b97a4c8a0f749d6dfa1398da0d2f43dae53)
(k 0x3a9dcbf2826b9e2348ce4690a83093198d2418456133b4c51b5bc4261b5b415729b05f94cd7418d23d9369d0419ad431650a0d2fb49a1a60860a0daea9))
(b 92
(b 74
(k 0x20c77264829328ab04f9234b90c119a0a1795b4ad3b46d06a90ba41a9646a5622a5352d0f5bcf709f331cd821525343e76a1)
(k 0x123305523b8b794d4289933414a14d8548668b8ea831ac298d64da66a19d93cc78ce6b88e0a0b048aa906123a6cd33e47133d3b14cbf1f9a31b))
(b 96
(k 0x2fd6c6b394c11062f8df3da1f2b27421c3f306b607f4f40e671b)
(b 84
(k 0xa6a93e5071825691a998c154848df6c15093c91a3683a964ac996f92a849ca5097c1822f2a48d214b913475395324a80be9e95a52c1508d6086a941c7b35cc119d3a6f)
(k 0x276a1979bd1b06b56afd03)))))
(b 126
(b 112
(k 0x123417c97c8713d1f0a34392705017d26a38dba4f70a6489d24a93b08fad4f6e946d074bd2150a0a05a9751b78a7ae941d231dd05519fc4ed2622ac1ced214e5295bc52cf683c7d4282a666f)
(b 92
(b 74
(k 0x2666088aad49b276132b0a18aa329993b3b0c1508feb78c67cd2cb1)
(k 0x3e413217b04829470937ccf1b48d4b1836fa2291a328297cf709b9d9025889dba4f74e9ae7689d99c7b284296c11991a8c9be6ba36535a96b4ac3a64e82c8c49d1584a4660ced467f))
(b 100
(k 0x1432b17d1d1dc9d226398ee1fa3643a768bb0453ca6a5a2e3ba56df04aba6763b9824e9be13d8db7c1cdd2308c68a8ea5a9393ed32c116b22a9640e5622a39ba51d4e6767ec25427f)
(k 0x2123b8df2b1ac13e3e37ad6df08a348e6257274553984a4247c8aa56b7a3e91a0b095ca367f23e37a96919093a53a7b932083dbe3b6b2654b47d1b6fa76b1))))
(b 134
(b 108
(b 74
(k 0x21e9924d826d94c9d0fc2d5262988e4e87e54a0e43d390474eadd158fa571b16ea4833c5539404a94dd82b9882ade3e2a4c14649d4760f5b)
(k 0x264534ec930bd6f47c1ceb68f96e36c82b06ada651f2549d58d0f2fccf1b039a2a91265b684883a6491234536f95243d1b5b831dbd1b03787ab73b040c6df28899d265f))
(b 112
(k 0x26eaf93a8fc1cc14049313341d06a93e408ac4e0e80a7e7b36d1f21cbf2fcec3192613a6714ca9474609428fa7e498c1549bd0687c6c8f8ada77094842fa72828c28e9ee6dad5427f)
(k 0x4e8fc41cde8313c5f3950f1ec770b5568e6889f24ea4c50d3a7f)))
(b 74
(b 96
(k 0x28c9ca0a339462692609d74a8d1f50a3b1b1dc2df6b99839bb4a32457200f9ef168fa0d6350a272b)
(k 0x838f8be3bd2c930f69ea3e8da66a123e52d7311c8e8e72b50897a36931348ea36c1a5e83aba8998b4bd1795a84be2528acbd1757cb98c64cd156091d4be0e7cd2ceea3))
(b 82
(b 108
(b 204
(k 0x1ee6743c90a3afb3a4a30e71b47c13a697481fa44836d8f2849fa066852848d21c933dc8a1fa7524c8d48c8eaa691a72829ee3321ca75b)
(k 0x21c750fb4beb6930e693a2a8fa0eb91f68db163dcdb16c530cc83ada4f412c6066672855b0c64390253234b9939064752b58d157d9476b))
(k 0x14f4994c7b19c849da8fae42474f3b93641a0602f0f88f5b05f46a0d2b26d42a3))
(k 0x12fada9eb10666da8d1712f7d9424e91a299363da6615dbb88eb1ad6839063f48d472b04762699519d21430320c932dcdb474414a1ad9268fac44745e5c926a38d9ee87)))))))))⟩,
⟨(b 171
(b 132
(b 120
(k 0x28c9732424a7b136252f775a054d61a94cd314bf03accd2d50849cee4549450d3e9b4b532528e2af)
(b 155
(b 117
(k 0x12709f6485465699a82a34c5234d284235465a8a23093a09746a8c9f48854e6ea34c8d325)
(b 194
(k 0x9330c938fe928aa4da8cf733c8d0715a9323699e66abc1ed42488a128d1ab7)
(b 96
(k 0x13e3daeea0d0cf735cc32fc5364eaba5666abca31491fd4d2bd6a669466297f33)
(k 0x1430f4dca34fc9115e51a8e5f96f270aa993255361e32666b4a629b828eab4d93a3206792b0c5ce4e61a8698a56af334b12deae8d))))
(b 125
(k 0x478eea39aeb7049e9a49a36c1489025448152521244a6b04555aa8c990993f89d9fc6d4893a16e912d51aaf)
(k 0xb7324995349393624b2329b2b75a76b531406960c94d75949b48892a6cc15093b51c714b4c507130676b29374d518af1fc57aae9d9b541164c12b29693aa08a34dd4160c953315))))
(b 142
(b 120
(k 0x4993675946c33140e69d43c276bf2b28dd660a7e93ac426e9e4a4cf1c61eaf0cd87abe75ace99a7e8b893d6d4b4fc993dd3b4ce9e7f8a69cd0f2664cd144b21e9f93a759335b46656b3)
(b 125
(k 0x1856ad723e568aa8cb72bc4ad46095a1c0d2b57b444ecc14cd2d2cd464ecb34b5575792945d033356eff)
(k 0x24b2b75a767fad4cb3149badc9716a419a26094a968c15885aa5b253050f45d4620696abcb113781a467ba2ec147c54a0a9e9288316c295064d9324ab5c7b151afa84af11751a7f339592b335feb3)))
(b 136
(b 110
(k 0xb52849b23495264bb26650b04f3084c6d4279adc4f68291a8e57a4e6792b49de28ba4a0e6bb49c973ce669d)
(k 0x11ab724c9912b48dd65b9a262a2a50582a32fcb92ec2449d4256a5f9725d846a3d6ef105a9fc9d8489b9227f08158a349d5b849cacb91234ba7aa7a564eac5d612ba6a2ea32e44bac582cf))
(b 146
(k 0x30576f14dc49b3cd112660b1d0732c13b4f63a2e8796267abc0cf87b052d959a263996a3)
(b 112
(k 0xb57f9e29ba2aa30fe4a9d62a9724697334522cf095678f2b3)
(b 152
(k 0xa143d8ec33448f334912e4b12d4cf0a69932b949622048d24423e5639ad495264c32c59e2e58ea3)
(k 0x2bca30771fccd22d664ad3b17e87a6e7f2352d5192283bfc9b46428d7e579361a2a32349b465155a96293)))))))
(b 177
(b 155
(b 162
(b 132
(k 0x14b272588aecbd82a32fc3fa5e439867da4eb70b54bca13f897cb53b49ce2272c32dcb54699aaf)
(k 0x26668cbd1743d271617da4eb30fb4bc8da4a76272b559abc52d32489724aa7238902c31422d53951a4e4299a4a98e4f9164e962292ab966a12756ed7))
(b 172
(b 132
(k 0xb726c2a7433343fa855e5a892d4c3dd428d5bd245b95e5892fa184aabcb70c32dec2a1a9cb4b099a4798e6287b23c915bcec23d86ae92e122773dd6ec1)
(k 0x304a498251a3c6b2cca14dcb70b55187a3690a57ac415eb595b5c9d0c15197658b8cc7))
(b 160
(b 117
(k 0xa795cc311b57497454b751b454331cbb2c49d0a9cad46d5)
(k 0xb52c4cd354cb31cbf2ec52da2b715e5f976589265c9465ba3429e8dadcd5509729598e6183fabcd52dc8d275625dcb45d9621125bd3cd92bc53d473352c6dcad3f6898eb3))
(b 167
(b 117
(k 0x36a24e33553330c9949c3d2dc9d)
(k 0xa32bc1a2a14acb197a6e16ed12be76a1aae7f30c9d0b56b9a2b980f5ab271b55b3456f5cd1b45d5e0995cb6d864dca1315576c899b653a9b06dcfe562149d20489345b2b3))
(k 0x2d69ed9)))))
(b 160
(b 187
(b 188
(k 0x79d4cff18d51b5c57d0d33010a5135cfeb7304af509726c98a4cb44c3)
(k 0x49c6cd750cc18afa1a4ad51734ba66619662e4f331daf173ac345424c94f55d43408a4a9f1b4cd7f554ff0b7a9a93434a84ea8cc52dcaf0aa4a9a22a6d53453f4ea86c329))
(b 152
(b 136
(k 0x2e52e519672b4f44b92238848d045c8e250d750ab1)
(k 0x1b54261972589229e90aa33449706365ea0a85a25aadc284c35c9665a8a3214815b8e29eb5cbb0c24e92248d6a242974e53f508734ad3f4cd2325c2c2a124583395190ad5))
(b 117
(k 0x28c990c75193a3496b3d2dc4e4b95057db2a4a28d3225f2545d419ea4434561635462ba25f3d595616892e63a8dc64e8a9a3d650b2a4682a9a46a3265aa10ed12cdb2a1)
(b 110
(k 0xaf2dc9d129b09029ea669fb447123cc705ab455e3881149e42a8cf31cc9c90ab725d42db05a9029d9e92b27542d9)
(k 0x913349e90266922b51ae48946991292156e6696a3898e5c9326ca844f55e5c902196d5215295f48116b9eb1a94adcd950830d333d0b16da44cb2e436ccb3455e61a8481ab99a8d)))))
(b 175
(b 99
(k 0x1b251b04b331d3d1b52121487a361b5352e65e92cb5571654d9666a84dcee1eafaaef73cc4beba2eb2f9da72389e663ac210e6ca66a360aae2c32759c2451a1e799c707)
(k 0x2bc95305612d415e36ced3260a722bed153dee799fa83cf44a912718e2609866a9e6839332d0acd3d1eb28979dcb928d82595ee4ca7687aae79a0e91))
(b 185
(k 0xaa4093238976c314287abc9d41c574eb509229eaca25ea13465a0feb507f5aa4e6d986a1274912a69790a5b9d68ba4f2d7f895ad4e383a8c9e9323896a30c9d4f54b36d4243cff409b2b3)
(k 0x18238a5a4099a7fa8c284ff6aa0eaf146509b67faba96932389024b93a28dbe285b2b3058a046d284cd14299a2e6bce6127e957424b34ecf74dc6fc5d3f304eb3cc6bc1d8f3d)))))
(b 162
(b 155
(b 132
(k 0xaf097d4cfe619a630caf16e648b52dcc94692a4896349099274c92455ed31224ca92a18cec1928a9a8caf49c1229f286a62f97e57986b796c3d33)
(b 134
(k 0x59cae7298a8cb74b525048cb56e649865896b1b107b0a92b9a9ea6a5664859adcc32fcb12764a1617d99e4493ab72fe5b0f)
(k 0x226631b42549095c9e1294a4a87acc84c1c4ea2e87a1245d0f49d6617e97c5e0eaf098b0636123312e4bf8ba525985aca61ec3)))
(b 185
(b 131
(k 0x11b31cc908d54cbf6aa2e8798eaf37cb7186879be64a428bacd07)
(b 132
(k 0x57b3e9a29ab523481244a15193207d534935aa8c8f33cbb7594f3eccf15e51d25332665b1b051ad69a508a1246762928da8cc3574284e65b923615552f49e5b0f)
(b 142
(k 0x16a46d35172050110a6796e4493263cb421eb544a0229aba4ca5ab3)
(b 137
(k 0x2454a8395e1853b3ad074e56a65962a30fa5194a458e220251a253a4a9864caccbb)
(k 0xb33248927c912c4b520e50992639669596241c7f534eb5a89d324b541d1733cc744a8c83827e02cf3ed223da5a59846a8cb341c7b508775654b2d4518b0cb61e8bbec2749196b3d12b7)))))
(b 160
(b 167
(k 0x60a84614ecaf2149d30c3da0261acc4393346d5e6096e4b58664857b3e46d50b32856e5a9265f99a3f8e26492d1612256675a5a669ab275254f2c29699a389671b48d46d7)
(b 181
(k 0x7730c11b50cb4b3a7adc653ac215425a93ab293248986db3341fd49879d6d52366196ed3)
(k 0xa79ab2d58545524db0b3b0aaa3899eb28a39695f1734c51d464b4eb35d4d31a4cd05aa1ae5f95f4755cd32154b4acb387859ade2e9da5f25)))
(b 125
(b 142
(k 0xb751cb4609670f5053906695eb9969825996a7ea631727459896a549945d5e4f9865b93b090915aa026696e11acd2bd3396887d6d6721)
(k 0x41e0290a5a4c91241cb52cc8d2c48966922a31015193a28d1287896c5cfd48522b70eb3052d48d2151a1e2427f2344cd3290a1e46cb55ed5))
(k 0x40547273352d34d0748d2546cc9096abcc36a9664e9aea5a1220259b7d6556d0934e2e9984eaa2d590a0ec7)))))
(b 156
(b 175
(b 132
(k 0x142af11e38b04912556153431d4a29499a64952847d93291579825bcb42eb434bd425293e99976d3)
(k 0x41c59a5ab0a0f0f2e42857e61939534c35a962649730916613359a24a14dd2f24cb78488f3ec71244cf60b64d3))
(b 167
(b 125
(k 0x4eacd210714992aa49665c98a4c93aaf3050730cb7)
(k 0x5352127517324449b2429b650a2eabcf5615950f51c4855e8bb1c2855e14238abe76ab8a160a7a8b89ece50f484cd5852b5984cd0d575353d4e5615965afb))
(k 0xcf3553331ccb45cdb4b44b55e4b9ae618d74ed9e6393659c3c2cd6e6d9f6969266b93d839966a98e28427ca161a464296ed533c2cd4213144ace9a48b5e1f29)))
(b 175
(b 131
(k 0x3f432a1e81992af26cb727c1ee06a55544b55ea0aaa0aa3aa3ca32156e16e51dd49160a844bcf15ba1e339326394611eb72fca1305237d82828f7daddee9d)
(k 0xb5324c70a1aa8b57bcec2647b8194a7e9c61f6bf2dc23cfb579627f26cfd48cb4282997893b4bd53505427ea5a0d2bb0775894a5d862269422da3c6721ea348a66c1))
(b 172
(b 155
(b 117
(k 0x61ad44bd476189751c7723cc9a9a8c146774f91a5f9eeb7)
(k 0x1425893a8d324b71739396e51ac67ba964b8a164850686af324f74d85b9548528c912ec5ab251b490a15f96e619772d1434c90a5b98664946244bf30d42d3))
(k 0x1533dc2842528f5090aa09328da48a1afc7b244c39685068650a46af6984ca34972fd82fb))
(k 0x3ac59e465793a96846c8d0afb264489325b90a28343579826498e3daa299c0cf1))))))),
(b 175
(b 168
(b 112
(k 0x35beca1043ea66b3b8af50a1a79a0e5f9ecc134408edb3b942a3087239a21846950d416d95e878a19a4af5fab42a70f36cee6897eb3)
(b 106
(b 172
(k 0xb32fc485cabcd0d2b53525272a0b0a1e539536f2a1153a0a56a1aea2eb2550e8e9dc349dac6a3ad6afa9f31)
(k 0x99689ee51936598c6df04e5423bd7c7f6393635b9495863914b54c99621a711aca13ed7ed5))
(b 118
(k 0x106c12954f3ec495316a9b65fbc51731c9b01dcd63dd4e1e5facd4107795ac6a38de54c9b879a21a317495b6a097ea3)
(k 0x7b879469b314264ee46b04831fca527c43d3e7d9255190a50ad4c5ab623a56b3))))
(b 156
(k 0x12b2954f28517504bf09ca3d1629ac6598285aa8f5f95a2b61eb721e5a8a0a9e9ba870f4ad5a5baaa09ac3d2b4f926479a2b52b4c74c889a8296a3cad43d7ee7)
(b 174
(b 116
(k 0x28e5bab49b28cd13ec5856e6da7a97a9e8f31c23d6e08fa0a7af53052b2b4dbaf9361eca331e1ee706b439425b92e7d98e4f8879aca14355ed5)
(b 172
(b 96
(k 0x1255ab0cad07b1b4cb4976a153a0bc7129796a3950da3a626255363abc1edcab3)
(b 78
(k 0x1470737ce32b4cb31c972cc504cea1a6aa38c298eaad4d3541cb3359351ed422832551c954d54d868a0d1d2f98abc0d2e5a99f64295a1ed6683946b7)
(k 0x4358aad27cb330c57b1cc14ac5183c48eb5304c74f9960ab9aea6c72852f2d55ed5)))
(b 158
(k 0x2be93abcc31dc9b07b5ba9ed531c18f5398a4a93a9a47a569ca6a609392364612748d8eababd5b30682e7)
(k 0x1aafb146869aa63982688a3b0cc1379672b29e4994615e92983474e5aa9b8f51b5254e5ce97a643455a0e7479323dabc9b6187359847bd56a1acfb214405a292ab4b30fb23a3d6edb))))
(b 171
(b 186
(k 0xc31b4d52d4b32550f2fcc7078b0daa87d346faca45d0f51ea238d0f1ed47ac97f2518663a9a4a9063b9a2479235350f5a89f6097ee7)
(b 132
(k 0xa9adca327cc70e731d5e2bd6a62982991ec6f09bb9eea9195331e9a1593baf3539287b15e92d4d41536870f1475b88a659862cf332d4f64c98ea0bdc11f534ce4e87878dd53323e868d9eebf)
(k 0x56c3c8b306869b51cb72cc992fc39d824c95e5b8a0b9dee4b4f53957e59b4451d4657a2e8187aa06afa2eaf7b8e75f89f286a692a2a74fbaabcb30a7abc31ba8daa692ac352e1ec7)))
(b 147
(b 120
(k 0x8b43d2b28c6a9254e6062670350d7ea3a562bf0307b35d3d2b7b81947ba9d0d314ae1eaf)
(b 126
(k 0x3d986af4bca53d4f709ebdd1e59a9e51a5eb7092a3d6ebf)
(k 0x59c3c83048afcb3306568f1acad2dc3ec8fa994a95a5ea794209ec9d1ea3a1e95abd7e4f814277789ec1a4f6ad1333d90351cd24f9e297a6e8f5b946d5)))
(b 186
(k 0x16b553dcfb2fd0f)
(k 0x31c99a5e87a8e7ba76a58fba1c84c112faaa725f8bf2642897e8f31e06a5850ddd433054b87887d6d4323cc17bd4c97a069c97ea5a224c8a5ced4351d237d9335f54b2fd4148def67)))))))
(b 155
(b 168
(b 193
(k 0x27ab32d47731492a6250b0cc70add1d1b5cd433598e5a92550a62af32c1edaa5083da1c9f2bcc35cd0735953285374a5074452f45c24b3715ea683a2e7d4c4eeb7)
(k 0x222c54c41f4895b98e61967352d498a526c8fa17992addb695983010995197e6c95a24ebf3943fede93a870f3dc93a62f541d5e3e844a1c35bdcb343c4361e773042fd66a39f56f45))
(b 174
(b 163
(k 0x14d0c195a5ea3d55594cc15944afc39aa98b2d1ce112dbaa94739c2257e5bb6ef33505b9a5b61b647b9ea3250a9addee978b739d2d3d57f31)
(b 187
(k 0xc5aa9126083dd4d6e6395a39cb7929670f0e53c96692b6c739826395a59a6412ad526eaa5d532c28e723ca12553d628555eaa69b4c2aab114c495448ff254db39e4abf)
(k 0x39c28eaa4cc9d372d45fa66a6a7e978b8b9e7a51d2f1f4b74f6aa7bc442558daa96b31)))
(b 162
(k 0x95c6d0d45d0724e80a5a7aa0e3b82258e3bd14db879254b4f51251dcc3a2c3d016aabc043cce23476a98659844ace1e56a368ba0eb7)
(b 163
k0
(b 166
k0
(b 171
(k 0x21e95b1d5ee52dc08f5f933275787d3dd0f5bb549aa2227ac715e88a9a4797e5bb564e98a36f5)
(k 0x15ea2cacf73d49ca867aa529bc3c95b4a969eabac442aaf76aa064b49b4e454d55579822ab533065a7ba860d6b750ca124672d587a3725)))))))
(b 120
(b 106
(b 95
(b 147
(k 0x111399e5251b485022c36aa611214d68e99a62f504d889f6a394385ce43d61a8ba1f2d)
(k 0x12589a16d501dce7216ac34899fe243133fc3bc2c51cee3fc35aa3b10d91bdc6a8ff48e42a2a1a0f6e796836c35eb35))
(b 116
(k 0x2a296a1f1341d2b07939a723090a7a833c352e4488d25c8989b5424f0da292e8ba1607b30c3d0d1e444a5d3d42e4243d1142e7242deae5)
(k 0x495cb0d08699e8a9698a2891292886d448d4a44a4c576aaa7aa7296a22ba89cd1e4b5372885c84f54e5414966b0f088a1b5f72a4681895a272173886c85255161ef7)))
(b 148
(k 0x92a24c51253ea644d6727ba1e4493290aca0fa30a1e42d4447a652992a94a1242689467aa020ae894f8fe7fafc13298a5c9f2061a7f868a2c9f264779684fc3602ad)
(k 0x4e55130a6a889ea80946494a53d284969219aa1aba8396430f2a30d45d074468a80aca791210476a8a6388fa479ed4a599ea4fa6469)))
(b 160
(b 183
(b 193
(k 0x68c5c298d65796a5f96628e8bb954b37d2d4ad295052353d1e28cc32d4b32dcef131675b9325a97e5791e99b54e328e3e982599a29d83ea8cd12cc99a097f0b)
(b 181
(k 0x23ca332c970856a94a3bb0cd10bbd55aab29d6b52cc99a567fa264890668a16bf1fe0439ec8f5fdddaa359063b9a285850d0ed523d0b345eeb7)
(k 0x5dcff0f6959ff0f45c8346cd138c6196a60a96569663457e2fd6f0b10b6faa256a5242d234a5aa68c04344d55f9feaa8bf30e56879c72d)))
(b 163
(k 0x11702ddb7559097e5565a1bf653554f07b57a67559cc4d290af94c2c2cede5fa4eaaa9605fcce2290b556eff)
(b 187
(k 0x45ce50afd3d33aac4c315216a90a56932ff4ac36c854aeaa6aa1ea2a7a17eb743d1222477344c12cd32ed)
(b 181
(b 195
(k 0xaf6aa228bbb447892c6932272b52fc8f2deaab28aace4f7264d13c923135145ba8a5f98a4c9b6659665a9a30b)
(k 0x1842bc69314992fcad89a5f5542c28676c3cf7264bf3461695842a1eaf264b32fcad21eb749dff45))
(k 0xc55796ee50f35b8599865fb954185a47452d44cd1789a164bcaf27aa9ccd172fc5ba52b7a368ba7691a5ea5bfe8b11)))))
(b 110
(b 195
(k 0x1332d495cb030779bc344fdee24eaf4cdeb1341ca58b2b4a492fe4aaf8f22fc9b2d4db1dcd1266424d4af504992fd757a8f53952537e8b0b)
(b 185
(b 116
(k 0xf228cd52d5550d48501514991caa2a4a4cbfcb5)
(b 80
(k 0x87bcd010774066aa2a1ea0c2caaa1eff434b509ca8e1681a1f25)
(k 0x3b9b70b435133fc8784954572ce52185a1a809a27f85bbfc9b087b94ee60a1a809febaa4b0b3441456dadddaf322d4c42e4a79a5a86d0410f5b9de16479fe0db3cadde69f)))
(k 0x53cff4050d26d3f07786892a6b393452185a024ca8c42dca7fa57031357abcc5b9a2859217fa5679936bf)))
(b 105
(b 190
(b 163
(k 0x34b54cb3450b44cc54ac3fd1637e5668ad4869ce6da56858a2abd212d50d4d55541dfebf)
(b 181
(k 0x2fe6a989a30b5545556e659325aacaff2226297e4a8da30aaa409965bc3436cc57fa1aa39ee3559611ef75b824a3cd150c5ddce57bfd7f25)
(k 0x125b3a36ff0b7a398a4d9fe68aaa95a8215ed55fc34cb3cd070e7869fe5b824ae788bfc309330d45cf341d7e6d9972d)))
(k 0x5f9ff11bcaab350db2fcb785cf44c92a309030d03fdce30afe228699621a4c8c279b9d8b2d4942de4a688b7c94df2dcbf254817f9e683d1495a4a86a1620eff3457f01))
(b 168
(k 0x21ec52dc3b4eeb52566dc05253040ee85619828396e68d1421eaf76a665aa4a2bd4265a822d525265416889ec5c398c22b9d72524ca160ce4bf)
(k 0x16540e2e4d97e92a46889174ae0eed43cd5073afc7768860a65aa92a02184c339cc1494bf316570d02dddb2d739a20f2bf1dc990bf3c9332d86a4b13))))))))⟩⟩⟩,
⟨⟨⟨(b 156
(b 131
(k 0xca8f2b50f3ecbb30cb331c2665e5dac6a3a1ef50b0c8dc661887a7ce34ac7f6396e659669d08f61a1e56a565d83ee82932ed324584e6475551d434cd0b1870f1297dcad8ee5)
(b 134
(b 172
(k 0x29ad4b909933b045a942b3286aea5a24343729823a49d22c734b54250e1ac710963982b112b63e9a728ca0cb09224e588a1a56a32304ad4ac8d4665a8f)
(b 151
(k 0xaaccd43a6a6e95a3298a5a4493a464894b49b5096309)
(b 186
(k 0x509632bc8b49a5a59963090a6a852d84a7408b274dea12652d84b0430e22599634858e9b845c4582e5)
(k 0x12d509cb09305370c7728c267a6e8c9ea4e92659a1a181aec25828b12d49a169c8e5435827d93a99))))
(b 146
(b 187
(k 0x4798a9b132c3224cb2c41851e4caec91a2665a1aad93246a32c7)
(b 147
(k 0x272fb2b50f1ed1123c2b97663a4697a2c31e5290834d967299)
(k 0x1334ae136533c44899d94fb84a6e91a827aa1e09ac45267ea82b0a330932eba4e9c48ca1e9111e2ab330fb22d263fa8e9b93b2b4d5418483dcbd969192b4461ea126e67916b2a324ca0b0d)))
(b 151
(k 0x26c972cd2d4652310e59adc509f63899ec1)
(b 165
(k 0x10d3052d2bcfb16629f2d91ad61435712ba6cb66709)
(k 0x18a8f1ca60a64b3224930bb6095e3f893394b315c7f48d2d176c141d1747047a2e1222cb92cdcb392460feb315d2d133b2a5a9384849a3d822bcb372cacb7))))))
(b 168
(b 117
(k 0x16a4da8c3ed2648a9ae916a4ca1a7d99e1cc831a46f33c7f3258edf41c15d06499626f874d85132650e34976d90838698e4ad01679b6879624ea125a9f6d7)
(b 91
(b 137
(k 0x2e45f2d416506c327ccb0cb30d5a6b26cd710ab1)
(k 0x51d4b2dc86a82699130f1d26596e87c65372644cbd42430f19d1b5686910e57996d32ed654adf6588832ec6b2c532e5161508a187a62868d658831906298d64d963657b8c333dd226c6b2c532df))
(b 65
(b 108
(k 0xa182b2cd910d7bb7cb73d4e52645ab6cd7)
(b 72
(k 0x69b7ce540c994bc37d6a849a7050df38890d9542869a6e9061a15a65aa2e74966db41c718a9a149369a1a434d357a0f0f)
(k 0x730715696e36ce55d91236c611c5374328c530b5574bb41d6d6da03310cb2d52156932679770d014ecadf2b8e96592e2156e324cb2dd2605751b7d0f2148924d36a1)))
(b 234
(b 131
(k 0x2854187b8c4346930942b4861c1499276825996adf31cf51f6a3a56499069790aa0a7259820c9330b0c6b4c946e510e3d90a4c936659f651966db)
(b 166
(k 0x3da861e51b8cb7202db)
(b 215
(b 137
(k 0xb55349b2c4d721435c04e5)
(b 151
(k 0x1974d212a128cd92dd0d0935758e5896a0e2c71a61a212572748493a45235371a542df)
(k 0x25743024e6f0932c9d719ea10a84c14996f9ae7120b01095c260a9a8aea13051669d1a56aa10184ab5d4e5c6528aed0c6b4cb94308639064db7ce532c937ba8e5ba6e518ff0d)))
(k 0x15e749acb136cd739495c34256e327c994bcd784996262b56d9ea364e34e5cb11))))
(b 131
(k 0x6b4cabc872cca30f25b93aa107b4e9f63f9c6c70e3638d62dcb530cc73d90e93)
(k 0x879acb10a36593a6dc1c5096e24d0d8c9ae4493a7a8a1d34b109d9c83fad63298a9aa0a843dd8e95c35be163016dd95110a1b8cd988a1a435474ad374e4dbb2992e5))))))
(b 174
(b 148
(k 0x60a6caf2ec7b95e43976b721a49a32968a12ecc723d3a44b8c6184dc3c8f264ad4e96a3dc997a96ed3069ab4d614f7bb4c914797660a5adb)
(b 172
(b 131
(k 0x5a96ead2cd0707aa655e969667daed2b2846195a4294249485284bca8e98846af574f69b28cc7)
(k 0x29a9b86886cd5412e49196b7d5741ce51960f69d19cbb25e9ca4a9b9ac1ed96b1ab94647865ac48f4365ae3))
(b 188
(k 0x2e46147cac3f5be35aae719268b41d2d34c395b2499be990c15d4af38e9a8390996a0223da705058abca580a5a489ca5a841cd6ad4cc9924da616e39976d324cb9304e52451edb)
(b 204
(b 136
(k 0x177652452d55cb93049b37c609362b966a32bc5b9b6609beb101ae86b557962679822ba80d950d34d2d3dd1e93)
(k 0x176fb063cdd8286a5a9a84db4d352670d82a7218f2452347a1e56df11e58a429a82bece6b1552ea3da6db))
(b 108
(k 0xe536cd6d91267b96e6d9324e9972738d5f4ac2860a6d98f37)
(b 212
(k 0x4ce56df0e3938d62ec99a0a6da3c992ce6e13795a0a96a8edf3dccb55cd3639cc31c8b9b9325793395a8e7b9b693)
(k 0x6dc9d5a4ca6c959ee16ed9a3982918db38e6e8f1236fb1e4d86fb64b730450a6d07a398e28edf1bf8f48d532e48b14763dbe91aa61f90a65a6c52b1e6ea3)))))))
(b 186
(b 147
(b 120
(k 0x697ba138f55d231fd6316184cdd21093c5946608fe91bec48d1aa99af0f)
(b 114
(k 0x1171cd6f53cfb07f7dcbc7dc3caf)
(k 0x2b4fb4bae4df24c7b0d37d946c327cc90d78495a6f95e1473743d869093a64a6cb30de24d2f3ec9d43ca361a66146e343d2f1a451a1e97a9425f652ba457245cb935c295732f4cc9343d828f)))
(b 171
(b 142
(b 120
(k 0x1849b8c5cdcc3654ed2346445eca9d43c15934a951e67b052d)
(k 0xb552c28d2260b0ce32746bac4af24d0f1c621e7b28d8660a6c498c24e8a31fc9313751966af9849db2a1e45cfd28c9b6092545e5a8f))
(k 0x7b20c8da7687a5a8f55cb131c638b791ee357e46a399e59a3299a746399e6c873cb5593651e749465a93ac1))
(b 177
(b 187
(k 0x87bf54f39cfb)
(b 99
(k 0x589362bc24e72249d304f743d073f4163372752f8498287b5c9aa7684a5ea68535fafb49c9b4decadf)
(k 0xa19ee73d943edb7574bca9aaeb2a5ec141c5756a529b69daae739ae449fa172b56093a11e9335cb931cfd39d3b55cc130d340b193a3dbe739260852c5be49d95f687a0e91)))
(b 117
(k 0x93ae9ce714b4cf31ca1047ae6ce7d8d2df)
(b 137
(k 0x29ab53ec9d404af2ccbb0604bb4d5aa0224b2f6997296a3cb1)
(k 0x9d08f185c64484dd356d225429793b0910f3647f8493b2d404d310920d425a91298a024e884a85016389d5a52d43d0905c9c612698b996a025d14d87c8d1e142b558b7ce7))))))
(b 114
(b 147
(k 0x48686fb4cd174dd0d38c434fb41962608fe3ecd98193a206d338e5e9920671bdc246af47a122752f8ba42db15e46937a996691a864fa5f0f)
(k 0x41db6a69c4914b50f05053747c6d234bd2d3edb28393750d5d4252371896cbc15f035a90a29e8f5550750e5edb69c1473996a3907879b25ba9e609a70d))
(b 120
(b 177
(k 0x24dd3271fa83c3d230fd93a6e96a767da46df3943dd23939cee3)
(b 147
(k 0x37b2469294d710f3ddbf0d48481a86919ee26e1e7d832accfb48420cc23593e49b0e9ed3127a188b9b93651962e3)
(k 0x1632d26ee341cc1404d30e74ea1e6089dc3ce345dbe6589ba1edf32c7ba1e6fa0a9d56811aaf87a74c133c8f32c11ef78ba0a33c8f87b7e9f0d)))
(b 108
(b 177
(b 147
k0
(b 134
(k 0x21f0d274b7)
(b 204
(k 0x304db32c6748cb30e95092216aa14b5fa23e1adf)
(k 0x3da852536cb323c9312e6d9c696a1a3396624f654b4fb43d2f4ecc16fa0f5b047b64e321d263f64a2ba712654d4b4e336d5e1f6e30dce91bd4343))))
(b 204
(k 0x1fa8724c8d23cad36c2d5be59a4656b649b1ec650b56b96e304b56f93a599970d1f686a42e5)
(k 0x4349945d393a4db35d610a994d0f4edbe979b70510d3a4994bdbe329c66d9ae7dd0c43e1a304df1963295ae3829b737)))
(b 96
(b 198
(k 0x132712842bab593a5e73982488d981a1e96a3c4e881ba5be7aa8e608a3bd4df30532284d3879970d032e1e7b685754ccb53042d542b96fa5e738d96d869324c332c85315a648c834bccb39dc705)
(b 90
(k 0x5360a5d48cd7324285be6bb0c2469343dc66d9beb9314285be6b9ca4997280922c1)
(b 210
(k 0x30cdb1827294286a8c435ae498fe6fa640d3756fa5e09d61c3dc705)
(k 0x2d46b2b4c34c4e526487874b0ccb274b58698284e2c39c85719721cb0f36ccb46469a1a50c155a60824d870d305214252f4c8b94bd093945cb0ccb4854647))))
(k 0x40cdb43c36561a6a5a7195a809231a48524da673c14aa9b2569ae8b97249a1e739c70d050b0d05749ae4252d4e5b26da4272a1a3a5c719))))))))),
(b 171
(b 95
(b 134
(k 0x14508f8c890d1d374b52328e47cecc2c31fca333c18471a3a568d857a6c8f21e762aa9b23e5ab928e9d936968fe79b1cb109b208f229487464e23292221cf56053b4dc3d4a4c2c1)
(b 71
(k 0x19c873fa6c39d365792647a8223d3ac304a8d95e8c9d2338abd5559484e760525309334eaeccf1be8c8832ecaf23cc23f84b9c4bb2bc7f48c8f4eb1cb1276c0a8ab4a46a392748d3b496b25a682c1)
(b 148
(k 0x7f2bc8713a4798a5c98243d04398fe4798a5c851cc32d275867b2ec44cd69193a57a369f)
(b 106
(k 0xfe9da8e4587a90915570fe9f2eccf)
(k 0x47b14c30879991ea392b324f667946932ec115364382465abb23c9b3d99eb927c25d3a5d8be478731e48b26c5f1ee8f12e7f2287f67830a5b8b48cf703d4b8ff573d87f2753ec7)))))
(b 151
(b 120
(k 0x2867bd948a6ba769332c9d33c388daaba9a9f147368aa7b8a9c3d33aba767b0a9b0c313d859653375e4e27b9ae9da9451d3a79a8216930d1eae8ca7612645b2c832caa6ab2a0a3d8269)
(k 0xb29853b1c5693052d50519282b29822d96550a5a579266b89db0caf2dccf308a0b04f74b6328f32c4ae8e47a46a08be2d87b50861ced8b175aea3))
(b 165
(b 197
(k 0x8dd94c14b43921caf34c438e26995e6d2e44ec4a60aae6911bb2a76ab8e29d)
(b 187
(k 0x30a778940dad48d35)
(k 0x4cd3748ccf565255153b0e4ab83db4d875e59999b026f95ea2aca1172555caf9dd5414ac7b293e99830a3d653497267b0414ac74f818d5cf6678acd1d354ed2524b234ccd29d)))
(b 158
(b 90
(k 0x14f45a6cdf46c6714f4e860e3d6548487c3a36a0d1c2369121eca69a1ea0a46e7)
(k 0x5c9276528e73a1c489266f93a233752750e690794d90e4592269865b9c694e9be7b12e43b3c2ae9b4e996157a38dc13787ab9e52e6b9761eccb26ce32ecd7459bec7))
(b 172
(b 80
(k 0x2ae970c74d9a63ca76508aa47dd46392e9da4689a2c65830a5d8ea791e61a7692a74d737c2a6c7b49ae98a52a0a4aac94f55d4716950717534adcf2d)
(k 0x31c9b244cf1c425c8a6f9ae7f19e5c9ae3487a9a4b9294d763a2c34a46a09ae15ed727676309ce0b9b4a83435665a8f))
(b 186
(k 0x4ec5c98e47a673735d2d153c3a6a91b9c608ae3d99e96860a1cd751a425a93b4707b37c9321caf948c72bcdf9da369689d0e79693b5933da15359130eb2c84c3a5a304b92bcc335c87b2da68e61)
(b 200
(k 0x18e6324c8f0b2ccd135c92652a8243a46ab95c51976479ec2bd424998ecf153338aea196a65865d5ccf89a76c190e919a4147555c9265b90ed7)
(k 0xa9c9d8340c8f4eca318f57d8354e5255e826b8d29dccc63a76ab99651a5b23))))))))
(b 131
(b 90
(b 156
(k 0x4458e73a644ccc2979424f9ce8b5041ed8e50a5e7da82e90c72ca6625e850639b422c890a32cceab05)
(b 165
(k 0x18e595044464e24e5f551a418a6936d2d9295eb492630974a98aee7547aaa5a21682a78a0965250a7eaea64dd565f23)
(k 0x43adcc94acc34dc9ba46c727d414bc3dd4772a6e3ecf74ed0306181d4eaa9685b917554065e518a0bed034a4c54b52f405222ab2f404f73ec9f5064725)))
(b 99
(k 0x65bdc116696588b4fb1cb54bca30976593e459f6439465a96e7b)
(b 120
(b 98
(k 0xe9414274f63f8f33122d231ac4c93a74916f3)
(b 80
(k 0x339763fd0c44ce695a1e4b9178b1ee828d665d5c99a262ab0f4ad2ef3)
(k 0x2148e458be0c28b0cd2e5da64619ee4ba4c7f294798c635a622872d1854a5713755d233ce86828b2b2e6295a4a495134dd313dc8290645c8d2b09791a6645bceaa69)))
(b 85
(b 111
(k 0x116870d29d15cf5)
(b 114
(k 0xe511c2bd2d209cb310474393e3d9e7554944c83f86a993d9964fa5e5922c87a5e2be1691833a66261329148c3dcbe4a6b)
(k 0x4722c9b28c951ac7f27caf06b44cf74c50f3cd4356b2c8310e3d9261f67b2649d41892a6536c3)))
(b 80
(k 0x5da4533b39649511c32d5a5a96e4585d9f645d55432449d5064a6907bb2d5a1e7555a897a6d4361a4c2dccb56986e7)
(k 0x4c4e7036d2a69659164f9062bca089899cb73edb672a56691b4e743ab421cc55693e10649d0c4761824a5d359a57699))))))
(b 151
(b 187
(k 0x13e3dc0d1943d5b4bd3331d094dd2b048a3e9e3d93e498c5998fb6b9960a1d4cf70f4cd8ef307b4969e71a8238abe314c3498b15784f8f7534ad8e2cec74c4534e2c15566705)
(b 99
(k 0x8f08f84a4c8528d2542d2f32cb29f6a09ae42822a6d1e871192e8da428e285a7c4658e5a9962e9572dcb52281749d85d958a7b2822870951d214dd250cb4ed05354ed8e4c5412cab0a829dc651e69)
(b 91
(k 0x2cb19534af5e42c616a698234a634118126582518f642c94d7)
(b 75
(k 0xaacccfb30413ec15058e99c2c55666b28ab9a68260c14d713363aca85a769b82be7642d346150555829b642d433dc2c5327dd5d2f8c8294ae4f9e6c71e6b0a867ba5e50d2b27e1643a4d835d)
(k 0x95a66abd55613043058f0b4dc95a669da5e9190e57c14c0aaf25)))))
(b 156
(b 95
(k 0x5760a7123d43111849226493a90a736d615794c5551aeaea820fe855da72aaa420da32d74a56388f1a572e5)
(b 88
(k 0x63a9434834b1cc14beba7125e529732d18e17271aea729090ea1069309220d247d74913884fc648f1a49121d2150b1415d724393e6b852d0d3348d8ee507b5c926428ce34942b5)
(k 0x26c931fc7b21caf2ed55304424d2a9a5e3d98e6ba3ccf2d47288a25c8f14caf27d426b922284c723cd72bcc218b5d294d727caf2454196c3c4dd2b5052f48d333891e60830a95359688b05)))
(b 186
(b 111
(k 0x8760a8c18546554c127caf2c6ba73ada6b9c42c5f660a44499820d357438f66b93e88c0424c186128735c7b5195e3f93ea1)
(b 106
(k 0x990d272976ad224c928e7d86a71244cf31cb128420230974e5b2a4648a5a8f)
(b 121
(k 0x1cb251c53311e87a849f08f7b93ec735c99)
(b 101
(k 0x62a3cc10c7a198a5952f1a49f609624e9c4305f69111e84972639824fcb4d718649a8698a9e998a310e38a3d435c9ae0e343274d70d28f27d8ee5)
(k 0x202c51721655c9a557485ca67a9a62862d94c74455750922e32c4c34b4c1)))))
(b 146
(k 0x51e275d485674e4f546525085b1d4772a269292296a64576ae85a4b0f089d0e8e8c858c94c7859cef728e9ba32a085a9aca5324c7a69624781c51ea51065b05)
(b 181
(k 0x21e26a10db42e021ef0189a6e88a8698a325d4ed232222e8d24d992e51ee858f789a6e479323dcfb2be7691)
(k 0x4941a4a15691ef74e4a335d052bcc726443d0b5a9327ba5a89a024042948d570e32d4c60b35))))))))⟩,
⟨(b 155
(b 132
(b 117
(b 100
(b 86
(k 0xff274ad1558d250614b93a36abab18fa4728284a628ca2b3b)
(k 0x2eeb386499ea648a7e39a7ce322a99898a4e8c9a6928e244a7c99a9a8eb99dc9f8a99de76a3ae60e6932649520e56c30554f98a508c24693223298d4d73495151cc404fa388af2b4899297))
(k 0x10d4953e0e72b4c52f6199e5fad4972ec2252eb7))
(b 131
(k 0x504c307fa1d154e942b750d334ad0f49cbb0799ab0ab0a0230c6743c428ce99a4eff9284ec55734cd395a662af)
(b 194
(k 0x30c4550d38a8c852449d2353107b438be7b9863badccb31c115426696a31932638a6ded39464cd51d613899eaf)
(k 0x1868725cbf2ec5064a98912b4a32af087518ee4b95eb70439f4b1519424292a629326598e4892e5f97649d534957351d634c52b4bc5763293ccd5e21ca325ca114c7b3dd6e7f))))
(b 137
(b 118
(k 0x506328aa44b7274b31e4bf27cbb204b908326d665ca644693e3d966122c141d4625e6b4fd4343d36263154953ab5)
(b 112
(k 0x10aa12048724c8d2449525c9f2c4c12d4304ee2349134c8168a0e4e962a31094c51749d2527542b3)
(b 100
(k 0x84a84cb1494f5411cd3149535508fa4f4bf4eacd07236929154965e8c898a84992253d405f62925528612c10fe1552721d829c92515489274589ff392629dc55664da0eb5)
(k 0x9b5cd244e53d4953a4c92eb34ecd3))))
(b 162
k0
(b 136
(k 0x1a6a309d92a4e9799f412d42156a629a2509465f88d28d6e598c50735a9125d8e24a902b34ec6432eb1ced835ccfe9993b4cd364e844ad4a12e4cf1d450adc44aca509029da756709)
(b 117
(k 0x4f9365c94239b0cb125c2831b43d861dd0d4651b4ad31a98929847714195a4a8ca5ee6b184ba4a30d044ece69fabb1968a0ea3)
(k 0x83abc0ee5fd05428384ecee1a5d9630f2861427f30e924b828d3aaf24cb99dc65371464d8b2a6d864f92e5f99309))))))
(b 175
(b 131
(b 97
(k 0x3894ac7019daaaf3b9965f9665bcc46f9665b9ac1c49b25546d10282716f9dd465998ec10cb304c5344b75197e63966a1)
(b 117
(k 0x50a0d6649b0cc7364912dc37e2ea09a263926508a1505174ad3131d25619f64bd2527cc72cea9d05aaa3)
(k 0x27a3586db0c6b38a4a2dcc34c4c72ca94c5049b0d4a0456ad0c7143c614c47524d253455e59a642c2df4c4ea90a6e8787930cb31b47f43cc71d4932d6b72fed219659a8cb7354bf32682a1)))
(b 166
(k 0x51ccb50a8d0d4f4c752d37122db304b7)
(b 194
(b 132
(k 0x10eaf274a52fcb73149110e618932855d185465bb0418ececf6d22d2a3a6a32a0a7271)
(k 0x7184b0c4c61e65abd192e468abe658a11de1ea30bf24ca126cb92de129b84ba8c872849b2cd82d90c151860a44fb26526928d242972db))
(b 117
(b 215
(k 0x5cd34990b25c8b55350d355467d8e291022a1d4628d752654b354c74bdbe1472f425b2a1)
(b 229
(k 0x24a890b36f88ba82df355465bcf48ba830d09bce62eaea9a639c4124c34c8a0a12d95193a63a84504cf9ea72a69474bd41364cf3554691)
(k 0x4b9c49d05064adf4cc34b70506fa776f9aa389f691097a5cc34c966a1)))
(k 0x28d0931ccb2da2725a962a31214247f4dd46b950a1aa6b7c29a89595b2435814f4892c5be27a9cad28ca4a61a1208a9d56e82242a3114c30459aa729db2b7cb750accd5)))))
(b 125
(b 166
k0
(b 171
(k 0x3fcea5b9334ed81a093a8d4242052a4e9b2b313aeb061265464e98614d4b92aa32dd0151c4bae522c1)
(k 0xc19ea66d9354eb12a6a9d65bb3426e9ca8d827f91a9aa3698a4e9da12759ab0114148a7a0a35a90244a7adf5993a274b32d4d575c84e3)))
(b 160
(b 131
(k 0xb76dd1d0f3fc5098e6598a6196e5dd050128ea59aa30caf7f85bde4994f4bb344b3a0a5f25)
(b 110
(k 0x282a11219fa67094ad3b0999e8e28080ef6551d050116e2b97f094ed42db)
(b 117
(k 0x50a8d4112751a7299cf52f4c44c84e52fb2a8cc3509224e96e06da0a8d3331e7b190286fb415185fa844bd052f4cc945fa3698a5697a4b01)
(b 194
(k 0x50d5e142c328c7f8da5697a630913aa08fe71c94d9)
(k 0x10ea32c4cd32cc72ecbf13239899c254154d0a465539ca5e93abc142856da822eadc57912499474853d5953140553464f76aa9a146a16d9b28d)))))
(b 120
(b 142
(b 152
(k 0x9fa5658a633d4cd0f0a1619622a73d56d334ec9452cb34e9124298a61972518971854b274854cd4321)
(b 117
(k 0x92a8c991c4694c445e7b0d53501)
(k 0x42c24d54854251d324aabcb925c2654661886abccd10957a4280a7ea1b2a6c9d13f9e992578286429726c9920519224e658841a84b91eca52558648439a7f3d43d3315d3ab3)))
(b 132
(k 0x60a5c4c84fb048682852f4792bad4ac32147f21a0e7251262b9872b464e30992964a98a335360a8c496d6389128099a4a8ce2324f9fcc325e76266ff4043b92a5094a4fc85a6af)
(k 0x50946cb324c32744949b27d8624aa8d05465893ac1)))
(b 195
(b 142
(k 0x2649d204a99a6b293f1721a35abc0ed318493a3996a1cd794053148517464d6274b558a142768281a5628c831fc41cad5f2b96240d3f4ad5f3d826ce64385e3ea8cc325cb77593ea1)
(b 137
(k 0xa09867745cd321490a4aa08e299a2e9d25cb702bc252132d41494853ad46585094e5211156e13910c85094953aa1)
(k 0x286832543521050525c0a25654e941344b74ed031907fa7a8299a2e5b982b28b72fd4309)))
(k 0x9d34c5961275a84991fe38ad422e6b84a329091269902d9324324af4354b1fd218186b3fca1274c14fce62d5094183ec25314349d304ff48546df))))))),
(b 132
(b 173
(b 95
(b 106
(k 0x495554cd2b147c28ea8d07542706aa885d0d134ad33bba7c11e6693a86958febf28e29a66479ce3fa132f24ac887f23461144714e8d23a9ce44d0d5253d7a893c35134952f4aeab53)
(k 0xaecbce71fc674248d0e7ba90b44d3f4cd2b3da5e1c49d19c8723cd211d3ead0694bc7b235863f84e8fe30475134cf514f936b508f285862123d1a49d439c62753e4b8febf))
(b 111
(b 97
(k 0x2a30f44cff435392729989999c7da8c14498de3d93e3f90f2b)
(k 0x12b3a81c48a873ea8c691e41ee793d8ce37a6c2bd463d8d23f8ce1ec714acf2930536693344d2b1547f3e95a5081d4fecd43c7d3ca7c4e4ce7a9ee828fe958ba608f68d))
(b 99
(k 0x691857d2567faea628f3553053929a80a7295c24555f60d230d453a2a95ebea123cc942575592982848ff15)
(k 0x3cac4628e25799a25d333152b18c7106724c9f21eaad33490d25c8f27cf2ad3045464a1fead23d2b348fa1dd0d2ce4f91e86ab47f26ca34ad8a9d))))
(b 117
(b 95
(k 0x84a8c4a5469e9422ba22ca53d89a06848678a833ad49d86dd44a4ce4d98648a0420ea24680a74ba8b5c4d4253e7d9365f92e19c751dc17e7e418de3f90e33934b1c254725)
(k 0x434256a14357e51a6f1520451834bdcb727c46a8ea34890b45469184f743d4325415091862269b1f444d3e4da4b054251533a1e0fa8710d4250f3e9229f45546b5))
(b 131
(b 106
(k 0x4acbf3361a79414851a4ad2852915a428ea4691e42d432509d5fa4a95a1a1e46f43d4247c54185354548a8799a9ca0a153baa8a9a914bf235418689d43cbad55150851d6174123e4a99)
(b 105
(k 0x1754150b4d5015150f093dd49d4cc348684bbdcff274669ef0b1849493b0dba8ac9a60247a0a87c94226f7a39434ad2549d3b7da1a9b81a4d7254348f4053b15)
(k 0x129baa1c9743c9f1e4536a2b4c348f0e5439864ba8214122a72e53c83c9153b1521a4f92247913434790793d9f715508771ee41942899eca310d3d9f48f4eadd05)))
(b 96
(b 171
(b 106
(k 0x8ab52345264a369ce990a4a654d93a0689a56cd)
(b 111
(k 0x5d66e452052b5341e5030f0929e6eaa692533bdc0ea49338aa26e9f35cf53ca56cd)
(k 0x11ea12049f334a319cc33149919a338ba99c614ca2a4893a6281eb25a4ad2a08f52b0de4caea828c20f6f719d7566cdcf2ad)))
(k 0x1154244d61e95c150152419aafbaa7295a2a5f9ee8294309957a8a4893f2bcc33cd249d87c9439e4a84a6a8a8b54aca14dcb10f5929ce82a6f3fab866bd50f5a4266eaa695f095469313))
(b 89
(b 171
(k 0x1c4b7204cd11e79264a494228f754ed32958e2af0ce7ba1e95a4a4c99ab5)
(k 0xf79a933290b17b933253349487bac4a32bc992d64b4915582a8a524f541557334e54ae6a2bcb10af5a8479dd634928ca192c3c54d055aa82544f59292526424b555793eb53369313))
(b 174
k0
(b 82
(b 201
(k 0x4cdd5394fc9498a3ca12264b5099578aaa192c2c9495e9583cadcb103b4cabe4b0f0f227cb54ca9aa397e9498a488cd0ea5aa64bf2864b0d)
(k 0x28c42d154e8959ecf262a128299ab12644953a8690e489424c83ca1d3f4cc774fad47fa0a86a569299a28eff4152b42d32af))
(k 0x27329504c54bc9493a163054b9424891f0f29aa895f0d14d87a7315))))))))
(b 147
(b 131
(b 175
(k 0x15e229366392e2a32589a8659c3c8f0af879361615093649abe1695a9e59bdc14b7da3e564da5e2749f2ccaf1fe1614d0b1ac911e49d26e26bf)
(b 183
(b 223
(k 0x9fa1a7d947133fd2f4dd0346d39334409424898a2c824a349d1f47f5f99b0b)
(k 0x40d0f03eadcbf248c259c2c44cc121e3ea84ff214921a55998a34a74c20535bc4d2266d44ad0acc3d3a61a369e9c6979222ccaf2b2628fa34a74cd46e1745))
(k 0x11743c5f9fe8da0607d62ce481166161553cce459204aac4cff87ca453575508aa88a5faea793153b0d2b469)))
(k 0x59a6d172fcad50d031254acbf3ec2cd14541627f858a9cee1e8ba568997e42cbf115525ee053abca51587ac4a346a1210f3a96250c950960b8ccd))
(b 134
(b 162
(k 0x87adcbf3349f13a5ba36ba95a7d982292bf4e612a113a5f9824950941d0d4a51b0734ea370b3ed669913a9784ad82994191e888fe5b83f91eb32de1e265294053943d114ad2643d254351b44546b5)
(b 168
(b 117
(k 0x4150f25692c25154a4c33eca122a84a5613eb387ad4b7)
(k 0x1eea12fc234a15a92e4f9224c95a22b11515354953a5998f0f092cf5328793a8aa225bbd44c8fe8299a8797e5b93a07d4993a7b2b4cd8883f8d641a1e992d56709))
(k 0x4ecae4e9da5e60c25072dd110266a29d31e570f0994dd368784dcdca32bc917a93f0265366727c919b94b95a1eb56096f0d)))
(b 162
k0
(b 146
(b 168
(k 0x9f14249abcc328cbf1454d5254ea823aac42761e09d949ed3758946494af41d15a0b2c28cad8896250a83090752864a5892b5a92e408d24fa122eb2543d294dd094c97ec1)
(k 0x11113b5a83051f3f84c6d2941d2f15b4b91e60c3cc71a63ba6a47a928384c93b1184824d5ad36583ca13490979ac932fd326696208eaf27d6b11455ea14725424479223390951ad58313))
(b 122
k0
(b 136
(k 0x12547cdca0a0a5f9665ac2c3dd1e5897e092acd3af71259eafe1697a2af54ac4450d3456a5f94216b392641ad32b32fe1709)
(k 0x60a84af31cf513a7a91e46a825189960a6e5083babd4f4f49f28ccd5bc4cad))))))))⟩⟩,
⟨⟨(b 102
(b 100
(b 74
(k 0x13d74a04c1214991023e87d42a0260ad45cae22c8fa2e83312d0aa913a2274f159521f4668a99e2748533c96a1)
(b 66
(k 0x49c3950981d9d5b50472ddd2305d3e8da3a8ae3cd7c112cfafa969dc5c93a128faeeb186689dac225923c9521f4795ca46468652249907ab534d0a4750933d434f)
(k 0x4c9025c8da649a6672147914c448f20fa0623a1c18499439a64096a5493c5055f61e765ad0957cb593881274b5819214f467015092d45a92c3c4ca3310a5096a3b3ee9e7f)))
(b 116
(k 0x3248093269837a245918499112308b23c932677881f8a60fab741c566f50a741bd3a3f8f14c962358f20fa9ea746569812e026f454e921d420b1338566f0ec5932a898de278ce809ad6a85)
(b 108
(k 0x3fad416d6a3c91a6e9ae5090209f78ad4333fa748c94284a3a8a9f2788ca4e93223a6713c4b1d4810d7098ce5f0a0c3cb6339bc7f5a9ca850a12143d5a82d9bc96409caa9)
(b 164
(k 0xd68d2748719c1bd6a509325b324fd33c4c936649a644942548e52a4789d28134c1fc5f40a856e13aa1142a93c4cf264b6330dd4e9927894253)
(b 212
k0
(b 172
(k 0x64c4ccf3a45b1fd210469bc5f5b896278fea909f358de609363fa742260222592678d72846b1fd2916d524143fbc53348d3a53)
(k 0x99324a933c810f15b8fe998b6324a96b86baddf25083cadcc92a65253)))))))
(b 108
(b 97
(b 82
(k 0x3a4b65aa4a19a14a916add394468eaa134c0cf715a8f22d8669e9ca84902f1)
(b 74
(k 0x5a9f4810b53e902a5a1e4c9cc1651a6baa40530f0d8d6238ce72a1507)
(k 0xe9359468119c2661278a966f9d22ba1e548a9264e9409cc6b81bb7d0f1ac5739887bc55b339d22382050ae934cb5264f11e4b69f)))
(b 82
(k 0x81429be7291a6daf4c1294d30c94f91ab510aa9212469a23a83aad53e229fa199caa1)
(k 0x398ea37af4c9474a90b5264a14289f265271d41cd3ea120a5091a4ab5d7a2b952df05aa7c7521ca32a57a3a499132bd2a50a2bb6c06b39b5d7ac1)))
(b 96
(b 172
(k 0xbd37c893246191284a76898ea851e2578de91a74c1)
(b 142
(k 0x8ad7f166f143828fa74946378a68fd3c1aca1a7a666e8a6308fa379720be852e4a174c0c32485404e6298de9f93ad7)
(k 0xa7af4c94fc7d1931f28c3c5d25e9a6204631f4af1be121d30391a74399424089e37972c119242a2a4c881af49d4dd2315cc147e72e5)))
(b 72
(b 116
(b 97
(k 0x78add125a9bc03378a24bd2d4a137a777335d03304671ae438d73f93e788b533d6c1fde27493e57a0660d0c404bd34c7f13)
(k 0x2fa26735092a5694ab72d444d425ab6cc11320e2895ea2664a0210a5f27c875098309))
(b 172
(b 174
(k 0x152e5495093e50110544a424ea02af)
(b 134
(k 0xe62393bbb0bd7c9e34342501)
(k 0xa99bd1d3f463186a1aee10aa92f48129499284b7a78cc0bf7754d43a787f2742703c4f17d432d8a1a14a1239cc15d6e619fa84a3a7dabc3c577b98dec1a46b1a7699a865788e9f)))
(b 164
(k 0x27c4e9f25a9a67888a9155315c8d27cde22adf424f130533390a6ad62a7883ea7d3f849a70509f9e840cf52115d6e1cd82282732d54b27dbe1e24fd04572d612e9)
(b 180
(k 0x1f2a5a326fabf394242768245612af96f050a6848664fabe609bee90a9bec9d2d48d3f93edb)
(b 196
(k 0x4773e19aa66f44cfd)
(b 68
k0
(b 212
(k 0xa12742a5f6789422fd8c8d09d0daee4c8be4f8a1b9509306c66d96c2127d1fd3a4f82fa8489295b63047f36c5f39532d7)
(b 174
(k 0x4249d52d370c92a63ab1b94b746442501c0a728a91adb)
(k 0x4cd0cad294a95aca10e5a19a27f1424c9b6c7ad65f54c3ea7c37d63ad8f9264c1a19a2183432dd19425d26d96c405425ea1244878a250927c7f4e85ec249d504f139532d7)))))))))
(b 66
(b 112
(b 99
(k 0xa30755f8fe8e8df0927d2117e3fb0c7493e82a3a37a04b5ab681a96b3878a3a84a148944c813a43a6c687dae9e102f14a6be73)
(k 0x2129f21cb9019b3d3e29a5eb3d1f54a7a8995e892043c57a0fe1b14cbf748fa6da54ad))
(b 82
(b 99
(k 0x634250f3f5030cc5b29e3a9868194c810d7426be6f8b68c9ca81a1e73)
(k 0x1e2892bc212b94490a39866a916c10ab56f97e19a462d846ad5b60d129b5d1d2fd0d16e1272a6435e12878b6819095188faf4a64257e95))
(k 0x2ba8c73284bf27c4c93e8e8c92ba4651b94215421cd3e4c8b5918852a4aedb10a509524c854cc4a127d124ac3c30e06026a056a9f214891293aa642f4ea44a7aa139a3e2147d284bd254894ad46df)))
(b 82
(k 0x10905ec252a5a94a4240b5098d4f2742653a5e884b5d0350912730b5c25d249d5e133092d5e21fa0b0cd42a30a0a750935c84d8e3e48d09819234a54b454f14645063e8ac269e53)
(k 0x13f232dc15cf1449424f90ea316a5189e1d2b728d03275425693e4c9ccaf))))))),
(b 162
(b 110
(b 147
(b 179
(k 0x1deea66a369996a8a8532404542d1449185129d095274899690a27499a884e92c899082e8c29508a8919a2f91e2f72116c493790633a168aa9)
(k 0x12d494a9334c92fcf5264f90892748a3d97e64a8206f87a5666d147b5055210a54d4d3321))
(b 137
(k 0x2144750642a94f533495216991613bd12859329d0808f68921541569d211ba2ca52b77833a82749ac834064685820912830a2925014492aad1f441c2e3aa9)
(k 0x155464bf44419aa94493b2d044b35525f94a4ec04f9)))
(b 118
(b 103
(k 0x6b1ecaf264930c1b6cf627532799d23392682a0c0959eca6e58ea3282a2e7784ac931d46517416468f)
(k 0x1ddca1d48eb94ef42c91579065aa641dd321a472a468f1c44764647a655e4184cc8d6a9d1d2298d64297623a308f642a3cbb4893a77a16a5))
(b 106
(b 182
(b 95
(k 0x11b213d4e53a4f94a52d044d16428c9f274d4c2c68a96cbd0549474a8a96a4b411124e8e23f9631d)
(k 0x1d32941414a6b4492a5491aad176243553a529414d62acee850751f23aa5e5895c631146924d9a959d2a091a4b52f828c91c4ad275012dc912c63a8f))
(b 166
(k 0x4744852daa96ac28909ec6d25485a2ab4753e41527b969f206f8eab4bfa2932913a50b)
(b 190
(k 0x90a3ae5404728548f6ad0adc0992891fcae5b86e2b4cd264c93394c1cc5756a9a179927786495dca3a96e23aa94851955505324ce8f0b788a0a8ca3a64a4a9082dea71d729de859dce9)
(b 198
(k 0x4a59a913bd0b43c2fe4254a5aad4142433b87a5293a2e92a0a6725e649ea92887b95414bd772fc91909dce9)
(b 70
(k 0x879d2a0a172115a879012a4912c4c92667685c75173e51928a90a028790a46aaa4c9d277a2e64ca4294991dc8f254858e94d2261e8ca2f2d)
(k 0x2770a88a5e87ab54b4ac75465172430b0915699a74adcef12976a16274f53263ae5))))))
(b 114
(k 0x123404b7294b53a40ee6f9094a74932853d50704c99d06398e511d728d7233bcb74787288f3341cf6a9)
(b 116
k0
(b 90
(k 0x56c745588e8ee95b2d5a5b9df53091649df432d40a96db2c49434d559282c752d569df33047602e7324a95696e5a9d28281855b1d13a54ad5054b4e909d1b9223f952b1719df23)
(k 0x4ce4a55a3a5aab47b1fc52d074e9ea749923fac4a52a4184c92d4ee0693b8be358e6468ce49c756e52841cd6b71c4912029099296a1e1dd2d28a96c1d338ea0aad558489dc671ec9558b2cef)))))))
(b 114
(b 103
(b 147
(k 0x2640de55479664c92b2523a9082e3217bab5512664a6912b43e4a9193246d658cb74236864491e43835d046923532af043a34b2239126584cd966f3351e1215bbdd1b40ccd43cd685)
(k 0x7b048e566141dbaeb3f4f510542b2cef42c21e5a0da8f91a4287a32838f6b7))
(b 157
(k 0xf957a1622e91a86a0abdca99)
(b 151
(k 0xa524ceb4649532cb7)
(b 163
(k 0x46a36b715aeb32c89)
(k 0x15b0f0f7114d2668a1c2d32e532ca5044ab64a2c99a4a9254c9db2d126127391edca495627596e464890f72d484f752816eb17bb952d184f92fd1d2255a464932421acb19c902428b2e51fd3291)))))
(b 108
(b 106
(k 0x246998c9ea7c8fe1a448e32a1a64a91ec8772a0ae315a4ea163aa0a929fa2a56e958fe7a854a44ad234971c48725479242489529972bdc08d54ab52b7b8ce43a4651a0ecb)
(b 122
(k 0x4640a956bddca91a572521d07)
(k 0x39552dd1fcfd41c3962e2963bc5d2e91a567590e3fbdc91841a5b232b51d077ada86a6a5b254e83aa5c993dc6f43c334f78b93296a428e825d3aa7c961e7721c7f72b8cb7)))
(b 156
(b 110
(k 0x282ef4753a7a9dc43dde91a0a8fa0e99a2e29ecec75413d4f98da14282a98d8fedd)
(k 0x152db1ea55992e31fd0725c274b52a68208eab63f070b72b63b233a52b3f5cecb08ea756a72a5a489d23951d4ac9954b0cbf))
(b 168
(b 106
(k 0x2a566e53bcc332ced21ea19ee659dd0748c4e5ca5b9eaa5a1e7ea5e9da3a6585164a9cb951950c5068721265ee28345494571a4b3c752f3f4cb91a0e6b)
(b 122
(k 0x2cc5f72aa4932b4569dd33)
(k 0x72a1d52519329196a3f94a1dcb52a48349b0cb705f728ef1fc23721a0a4a8e9ad0f12a7a9b65ba1e5f4288d96e6daa49d6e84e6828ea429d36c79404e9324f52dceeb3)))
(b 180
(k 0x38c5b9ca7ea4a5f872abc464f55a9932371839e46ad21cb70c9829565a96f332cd5365a3d07)
(k 0x5ac6523394247176dacceb0938c9de5988eb0d177295a71854c645493a72a068ea0ac3919d609173c64a52acb323292aaa7ca3aad2d501415968f)))))))⟩,
⟨(b 103
(b 102
(b 180
(k 0x11b215334951728531424af0af749728e9825a9420878dae4a145d2b15329abe02df0af46e1e7e83dc8d512751b20c95ac6a9b7e02d7)
(b 80
(k 0x4353b312d4a1304b9101b79430909d37cde83adc16f60c06564fb5c2de1a98a3a82a8650abce3)
(b 190
(k 0xb54c4c124ca14244f8de409ae57a36439270d)
(b 60
(k 0x21f016ba97513a4df10f80a1b1b041ade962e7014c65684a4683dbc2ddd280a1a95a466f857b7c6f8487ac05093e4c137dae838a143d0d2c51740e375b)
(k 0x182a5a467b9c683837ac4df2bc5b31e49a1e58c6c6b021a44de4490e41adc21d62359266198286c26b63f)))))
(b 106
(k 0x43461262931c5093d423e912b86fc35264288e3ca6c9528405380a4eb68fac45ba666189d3d4406728296e8ed6c84cce268f9c621a531eca140480a1f5b14286ccd1d20a74a0684a1a8ec7dbe6b)
(b 98
(k 0xfdd26290a50b7cd72664da327a8ae5081d32349914d62fb0c448d6b7)
(b 118
(k 0x3796e438a66b37d0338c2771337a4d2b46c730538d89e508d61091e93ce305799c6d262fa6c0b737bdcdf38d0521237d8291a824ecacf6127512dc95b7c9d0c117c6ca683)
(b 94
(k 0xb17ba7445cbe37847e125f5cb7cd710d719422571f20dae99926c1)
(k 0x931825b85ac6cc12851941c9305a97dd28da0ab737b7cf72c42bf2b24d4122539464de7b9ea4e82ac3d5b46d6e17c4253a9b829cad0160a326f3d562d7))))))
(b 151
(b 117
(k 0x43d224b9bd3b26c87023f1b348eea72dd224bb7c1bc932d47713c8725d224e89d5bb441062da64934054e5bb0c27424b411ea454e588a72e52ee3)
(b 180
(k 0x4b94e9d2e4892d4912bc27cf5918c2849125c9232bd4e0c62fced1b5bb4429d224492a4c93e3c93a6284fc94b9235172546325d6e3883eb148d26c0c66f488754d94e4fad49d2555edf)
(b 159
(k 0xb75abdcf5)
(k 0xaf10d30922a727c752c447522b73c44ce1af5224375865c95e5a82bdeea75b84cd26af388c73b1ba236df344e33d5728493e2e4855a93a628914bc3d5870f18c935bd09103ada66df579629b))))
(b 163
(b 99
(k 0x4ed071ed6a3498630a376924c2155e839724b98a618c2df0d748d62629be9d09b4e8959d55e629725f987090534886f1d49d1854e3d8f24397e1631faa32b56c9d4ed2ec1)
(b 111
(k 0x136d73442356e9f03a954df0df6bb04f526c6748843eb6959be8dc1c8d8de919ea84c7d0aa711535c87a9c61346765b9ea6f83da9d230299ac634891a1d46f4db7e3eaf)
(k 0x2749b424f557a0ec52dc8d3e4b12e4c1)))
(b 157
(k 0x1bf0d0c248abc13948abd368fb14d741c5a95e6bbe416e99ce63e6ba1e13b0f4e60e12e53cec4551aaf275077b97ef1)
(b 175
(b 91
(k 0x29e1e5bcec35cdf5ac7cc5029a9c9b5a95a6197262c1c41e567b9a28d98ac1)
(k 0x3153eb7264a7424df04fadde21f268a4cdf41c41e1e30a3e849be9e936a742ad4c10ea43d0726d0a9d8e63092e4492661982a1))
(k 0x43c6f46d6e6296257bc509043e0eb7284c578a123893260853c1cc146caf31446e3247d075bbc5226fce4f901bd1b53c1c795a84ea6d8a21e811e5f321)))))),
(b 132
(b 171
(b 190
(k 0xb9cd6f2b8a754505d15e9ac10b8d9e8ea2cb433ee6a9b12aba5b55)
(b 187
(k 0x147054b95952957d3549523)
(k 0x18b9fb2291aaeaca268d8f7a297293a4a6117955d99576465653548e4ec0ad2a2d54a6abe6798a1c9021b57273a4ac1031d3f5fbc86531cd2929370c7abcad45494ff48cf69d)))
(b 131
(b 187
(k 0x62caf123af8f6c714d91a8ea9bfc24795b6ac2c0aaa48d674c55542ccd25)
(b 207
(k 0x4bc4fd8e2c60f42a72aeae3353ec54e4e97c452511e499feaf8ce5195e2d4654288d63857ad4c726cbb08f428d2649775332e6723)
(k 0x3fd114e5250e42bcff085c5ad291aaf31c28abcc5395a5793fd33a6aca08d63de4554e4246cb4fa15579a82374b2342d653fe4a8924610aff24c7d9a899c8e4adb)))
(b 151
(b 120
k0
(b 182
(k 0xaaa4d574e423ee6af1ec54d57988a3aaf8555672979559a89cd5d2b57581225693069aff2aaaea6a75983331334e8f62ae6958d374ceaa60c9462dfe9995e2a6ff4ad672be9b2d)
(k 0x2e74d94894cce5aaea4b1b4d469)))
(b 121
(b 106
(k 0xca9f2348f4bc47a6aaaccd0b)
(b 97
(k 0x8727c691ce929ec7f1c497071498d28f1394d58634a62a2a4a3f92ec7)
(k 0xaaa47354a52554c8f09f6391e99982929ce3489f4446393f131a52508f27d8e34c8ccf3f133a9aaaa68d292bec4cd25575271b)))
(b 111
(b 191
(k 0x9f44c394448504f954f65787b429be8906948eae468e73fd231334f9a485494f69d)
(k 0x1573d8ba10a3946972679d7952d2aaa04c127c57511aaa8ab49a4173392164689a374d2621c91292a8a60aba1f49d0e5691843cb069b2b))
(k 0x1654e9b69695423d72469f46d93a69113b99fe42d111a47d4e8b96d824f65afc4c654ceaa2e2854ce5aab865dcd2f23e4735))))))
(b 137
(b 131
(k 0x3ec2d0ac34cc932bd5501eef34f9aa671301ee5eaf89a463492f929268f057cd65e479864192659a4aff)
(k 0x2c423e5e93896cbd273da671314d899fe97a46af96211ec3304ff2c491cbd1352cac859765c92d2ec8f2ccb1899827db6425eff88a5a9ba164b41aebe73cd5373fe2707))
(b 142
(b 174
(k 0x98d1d2d43412dcaaaa7b1a6233f10ba7abe2748931d8f26ca32c52d9fa4735)
(k 0xb3ac53346cff13f2c5ee96a52069869a68f2c4c791cdcfb0c730e1a8da227582958e9d4b4892c4c12e4af1425c912a3b393f4955d535f72b1594e9828d8c324cc72d4b1306530b))
(k 0x29f135b936859629592e5da0e59857c4c97a9e499629d57cb9306461634f56cfb23c4b976599727dcadd6d9))))⟩⟩⟩⟩

private theorem closed0 : ClosedState 279 (0x20000310000000000000000000000000000000, 0x40000000000000000000000000000000429ca000000000000000000000000000000000) :=
(b 115
(b 142
(b 162
worker2.2.1.2.2
(b 144
worker1.2.2.2.2
worker1.1.1.1.1))
(b 146
(b 162
worker0.2.2.2.1
worker2.1.2.1.2)
worker1.1.1.1.2))
(b 155
(b 146
worker0.2.1.1.2
worker1.1.2.1.2)
(b 175
(b 131
worker0.2.1.1.1
(b 111
worker2.1.1.2.1
(b 103
worker1.2.1.1.2
worker2.2.1.1.1)))
(b 160
(b 131
worker3.2.2.1.2
(b 147
worker0.2.2.1.1
worker1.1.2.1.1))
(b 125
worker0.1.2.1.2
(b 165
worker2.1.1.2.2
(b 110
(b 195
worker0.2.2.2.2.2
worker0.1.1.1.2)
(b 105
(b 180
worker0.2.1.2.2
worker1.2.1.1.1)
worker1.2.1.2.1))))))))

private theorem closed1 : ClosedState 279 (0x420000300000000000000000000000000000000, 0x40000000000000000000000000000000429ca010000000000000000000000000000000) :=
(b 115
(b 137
(b 156
worker2.2.2.2.2
(b 162
worker0.2.2.2.2.1
worker1.1.1.2.2))
(b 142
(b 165
worker2.2.2.1.1
worker1.1.2.2.2)
(b 134
worker3.1.1.1.1
(b 146
worker1.1.1.2.1
worker0.1.1.2.1))))
(b 103
(b 175
(b 132
worker3.2.1.1.2
worker3.2.1.1.1)
(b 165
(b 163
worker3.2.2.2.2
worker3.1.1.1.2)
(b 160
worker0.1.2.2.1
(b 185
worker2.2.2.1.2
(b 190
worker3.1.2.1.1
worker1.2.2.1.2)))))
(b 151
(b 165
worker2.2.1.1.2
(b 168
worker3.2.1.2.1
worker3.1.2.2.1))
(b 121
(b 155
worker3.2.1.2.2
worker0.1.1.1.1)
(b 97
(b 131
worker3.1.2.2.2
worker2.1.1.1.1)
(b 91
worker3.1.1.2.2
(b 163
worker1.1.2.2.1
(b 157
worker1.2.2.1.1
(b 175
worker0.1.2.2.2
worker0.2.1.2.1)))))))))

private theorem closed2 : ClosedState 279 (0x1020010300000000000000000000000000000000, 0x40000000000000000000000000000004429ca010000000000000000000000000000000) :=
(b 110
worker3.1.1.2.1
(b 114
worker2.2.1.2.1
(b 134
worker1.2.1.2.2
worker0.1.1.2.2)))

private theorem closed3 : ClosedState 279 (0x20010300040000000000000000000000000000, 0x40000000000000000000000000000014429ca010000000000000000000000000000000) :=
(b 115
worker2.1.1.1.2
(b 160
worker2.1.2.2.2
(b 155
worker1.2.2.2.1
worker2.1.2.2.1)))

private theorem closed4 : ClosedState 279 (0x1000020010300000000000000000000000000000000, 0x40000000000000000000000000000014429ca010040000000000000000000000000000) :=
(b 110
(b 178
worker3.2.2.1.1
worker0.1.2.1.1)
(b 115
worker3.1.2.1.2
(b 100
worker2.2.2.2.1
(b 160
worker0.2.2.1.2
(b 125
worker3.2.2.2.1
worker2.1.2.1.1)))))

theorem result : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  · exact close_prescribed hq (not_goal ha) closed0
  · exact close_prescribed hq (not_goal ha) closed1
  · exact close_prescribed hq (not_goal ha) closed2
  · exact close_prescribed hq (not_goal ha) closed3
  · exact close_prescribed hq (not_goal ha) closed4

end OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1.H1 :=
  OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1.result

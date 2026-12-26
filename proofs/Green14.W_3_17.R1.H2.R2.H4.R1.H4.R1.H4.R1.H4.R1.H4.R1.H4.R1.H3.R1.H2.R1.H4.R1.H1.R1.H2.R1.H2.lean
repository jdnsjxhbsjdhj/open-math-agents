import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2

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

private def cellTable : Nat := 0x41e0d0580bfdfcfd7e3edf4f97c3ddecf57a3cde4f1783bddced763add4e97439dcce57238dc4e17037dbcdd6e36db4d96c35dacd56a34da4d16833d9ccd6632d94c96431d8cc56230d84c1602fd7cbd5e2ed74b95c2dd6cb55a2cd64b1582bd5cad55aa952a853a9548a351285409f4f275389b4d26530954a24d248441204fc7d3e1ecf0773a9d0e672389c0de6e369b0d6693419ccc653218cc4613017cbc5d2e16cb4592c15cac552a14ca4512813c9c4d2612c94492411c8c452210c8441200fc7c3d1e0ec74391c0dc6c351a0cc6431180bc5c2d160ac54291409c4c251208c44211007c3a1c0d86830170b0481e0c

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
private theorem worker0 : ((((ClosedState 279 (0x204000410a000000000000000000000000000000, 0x20800aa3ffa080000000000000000000000000000000) ∧
ClosedState 279 (0x50004300000000000000000000000000000000, 0x2008bffa082000000000000000000000000000000)) ∧
(ClosedState 279 (0x80840004102000000000000000000000000000000, 0x2002493ffa080000000000000000000000000000000) ∧
ClosedState 279 (0x48004500200000000000000000000000000000, 0x2002000083ffa282080000000000000000000000000000))) ∧
((ClosedState 279 (0x2040004102000000000000000000000000000000, 0xaa3ffa088000000000000000000000000000000) ∧
ClosedState 279 (0x24000410a000000000000000000000000000000, 0x808a3ffa080000000000000000000000000000000)) ∧
(ClosedState 279 (0x80048004100080000000000000000000000000000, 0x2493ffa282000000000000000000000000000000) ∧
ClosedState 279 (0x58004100080000000000000000000000000000, 0x2483ffa282000000000000000000000000000000)))) ∧
(((ClosedState 279 (0x10040004300000000000000000000000000000000, 0x2493ffa082080000000000000000000000000000) ∧
ClosedState 279 (0x48004500000000000000000000000000000000, 0x83ffa2a2280000000000000000000000000000)) ∧
(ClosedState 279 (0x8240004102000000000000000000000000000000, 0x808a3ffa088800000000000000000000000000000) ∧
ClosedState 279 (0x80060004102008000000000000000000000000000, 0x883ffa080000000000000000000000000000000))) ∧
((ClosedState 279 (0x40004300000000000000000000000000000000, 0x12493ffa082010000000000000000000000000000) ∧
ClosedState 279 (0x8060004102000000000000000000000000000000, 0x80883ffa088000000000000000000000000000000)) ∧
(ClosedState 279 (0x2040004300010000000000000000000000000000, 0x493ffa082000000000000000000000000000000) ∧
ClosedState 279 (0x22048004100080000000000000000000000000000, 0x83ffa282000000000000000000000000000000))))) :=
⟨⟨⟨⟨(b 161
(b 175
(b 100
(k 0x2143367ac2a92524cd49ca3aa9f6a5344991f43ed327f9dec70a5348da428939a2fb2153f524fb1d25a8ba4edb)
(b 78
(k 0x276eb2669786f9f64e5e946819d6bf27e1f67b1d4cdb58688fb17a399e1a27d1c4e357c744d09b8bb6c49d4e5895e51a065f88b3bd32c7)
(b 210
(b 83
(k 0x284a92f44d2dc9913d39d43490935f90e5898eaf)
(b 215
(k 0xa54da0d192bd0739c8c98e3d9264ca224d132b72c4979d699a22339de2a4ef4c9a2712d21353bae94a10a33da55e2fe92a1)
(k 0x2a4db28ca50a531e8eaf335492fc31d7a4d8f64c92d52926524590d57e58e142bdb636cb1294ff3897e5b8e351d17475433d)))
(b 221
(k 0x1625286c390253d0715491a4294a5fabd2d524fb12331ca5a2a5a779343696229c996382be4f5d4b57e7d)
(k 0x1c4832141355253a648d24cb7057c2e3a8ba5e679be4991945d274bd7e13251a1c8324d8e1f71d40c88cbd2d25aaea07171f697a166dc9ccdc691ca5)))))
(b 183
(b 103
(k 0x2c30b4ecef31ca322c444e26695e7da5a53a32b08309c4ff22e7a5d08b2ca2296a069f)
(b 124
(k 0x284ce459fe5193e4c8fa61091589323994636822a653f210fa1a8ca0fb69515613be8e0fb2f0d5271953efb0ef53916589467514e519065093eaf)
(k 0xaf368c77d1d48ba173b1111b552538f650836a7d5ee70ca5d942549430d4eb44d3efb10749e228b951759de96a0627ad740ceb9d827cf6a740d613ad194bdf6b1)))
(b 103
(b 171
(k 0x81cf445d3d96d241c5d6be9cf2108b9365ab89f645a061a81224d3ee2e452a67a5d0af91a5a909f6a2a3a9f)
(k 0x1030a33e70a8193e66a4688cb50b2072115e2931134c3aed2af264889551646583a7b21a599a7d814f273ad4bc2a66888eb44549aada432aeab2aaa578e266cb47e95e8599b452e8eb29c8b2153f1d))
(b 207
(k 0xaac44ff1858587d29ca373a7a2a5f62bd0a4f94239ca91d4f942d110b09b676af08d7e93e57beccb1d)
(k 0x13f173c4bf44d074c41b642999f27fa5b1d46424f17099b367677c2d134b4f14452141c17a9f429de88b9d7d8ea06163172fd1d0b1b393f2113154a3aa58e24d863a9c71579625b9d5ff55)))))
(b 185
(b 95
(b 159
(b 132
(k 0x3ad2f41cd707b538de3196e5e8fe51897add3f0b)
(b 160
(k 0x206b097e469361f8c43d4e31899cef2aca311381a0a6d8fb41cce1f846c8546559de7314582a2248c7c9f)
(k 0x4fe0e71b3c11abf819f645b5d5324e828bf22e068f9dec7069bf507499469d93e789f72f12f5597a58a7647d4e4fa060bf97d85a70b)))
(b 199
(b 124
(k 0x20a7c9bc8b40c8528c990a722df289a0a889de69915819c47ca068e8d22ca0aa9)
(k 0x2fc9345c9f35c2731782a068709cc15e27c9b6a3aa667a646bbec529e2294bf4cd2182a5a7dcbc889fa97a26839de25ea50decf39cbd7c8e34bdf71d))
(b 189
(k 0x4fbad3b48d2f25e8aa1652bc4fb1d669a9a6391740d1f3ae8652d559794b344bd53c539329f31e7305)
(b 169
(k 0x4ccbc9f51471ad2b093f0512f39c552d)
(k 0x31deb133e4889f27a92f40d4b3e4ef3d70a2065748c7b3be2a0bf73ce54b47e0a7527c4b5fa81a8a246a5445f24f9393e5e2ba828dce528c7690ce4587299a8b3927e0b49)))))
(b 107
(b 159
(b 90
(k 0xd71ed2f3f5033c51f063308862c883bad2f2e9ea9f)
(k 0x1114bceb06f8f9ae758839e52132d3e7f1d454942378ea4ec2940c631bcd2368f64f8f220f0b27c5b55cd710ce353a1c55e1653a0e41d1f38e22139829a5d693))
(b 175
(b 201
(k 0xc2bf40c871174998ea7039abd0a3f90e88bac1ec7f918c299123b0a6a3aa2c186423d8fe4c852985169f)
(b 189
(k 0x63a3f7d3accb0eb47d4b072572f)
(b 225
(k 0x3d97e551c4a51fc8b033a4cf6458fe2a88b93e7b1fd4a6d9844cdd6979168525e8fa3a71a9652d472c451afc97c74c7a993f31dce75)
(k 0x27cc28b147759624bd819598e6d9528ea063eceb0e343c0d7f5d))))
(b 183
(k 0x7d9f297cad1f40ceb2069da160794dabdd6b12427c8f285a0677b1c1755e3da6a4f9f699897bed074591f50d071c6424d49f659dea5)
(k 0x16f39c7e9f2819ea7390b594f978a1418a22388d20e28724d5e4f8554f242a42519163fda41172f7ce15e2a53ec4c98e899fa04b390993da0e52839429de7a83dbe4f53ada50310e4594a4cbee3b35))))
(b 113
(b 159
(k 0x3d4a708b75926438f6a127c2427b3454e7913e12f4fcec631e5a28d045388ea77829ce3554f51a91)
(k 0xcb3d4f909f2286a1172f27d624bd033ecef63c5455135428aa38a92578ea214b127c8d26450dd6db0d37598eb5a0e97d564305))
(b 159
(k 0x1f681afd0708b819ae3d93e34c9b2448d27aa3a2c9f75d0cfd42c3190e1269d9a62e8f545d1c45c449ea35d67e9e24f843a9c9b28c7f083d167a8d3c49f8595468a3e4f98eef)
(b 175
(b 189
(k 0x1353f53d6b34cbd31d1f41d2f3bc28e9f47e869c842b1cd141c4fcbdcf852868b91750cefbea5f55)
(b 201
(k 0xc73ad4927c8b5743793e658f663846e157f17030e157e5286d5793e55)
(b 117
(k 0x14bc2a8a24eef39d3dae9842a8e6fb)
(k 0x2a4fb3bc55615492bc778673bc1df852be8688a5e71b1c45a9455b49b64ccb14f5553bc459dec736eba31ca51ecef1b4db1a26393e6d9f6718d43195f551568a61))))
(k 0x1850e44849a579f2f10389f7492bcf14870aaaa7aa551430a42779f63d82299c7148445a42853bd8e9c84fbbc5d32c8b3ed4b15))))))
(b 113
(b 159
(b 203
(k 0x5f5d697a6b073fc44e4e8aa42fb0aa55a6a3a9226fbd44560e759b67e871a9d2f266eb27d03898a28c76922c22d5646d463f05)
(b 209
(k 0x93a5e959a6779571147c27d1f859515f54783c84fb097c4d1f1b6aa1b49f22d5634d2b18d1322d2b05)
(k 0x5a63f0544c3ad2f89a3e1e4df4be0e68a07152268fa167f868cbdfa0ff4735c9f544a393e7983c8485855bd4f13fd2f89a063c84f9557d0758292a48d444f9e60f11)))
(b 175
(b 152
(k 0x4bc4bdd6217213da8cc71fe8599e9f38ccb)
(b 124
(k 0x1b4fd444e334d1f44c889fe898ce4587a9d5a68f881e34fd47e43310998ba3e7189529c9322c9969a5e41d547e8ce7a892a29ff3d)
(k 0x933f4e33ad210fd1edfe45c7c9f20e4f8f913c4590ed11a6839fc1fd32349163ea7cf641cd311f83a5f213bd3d32cdb2b)))
(b 183
(k 0x20e9f21c631137a8ef1e60e7c9ec47dbe4f9d60df8bc7c9f42d2f40e0eb13ec40e5e8f8ff485a55c52f584979167fcf626c7)
(b 171
(k 0x26b1347d07035a2949214959acac44d3d47e6aa292a73b1c9a92a4f9d6db08b63881ac4db28c63a2d0a68846ac4eb36cd14a94e31ca72bc88a2681a2e38ac4e716251b6ceb55)
(k 0x8b2c50a95c4cdb3d43d55f3144431da6a29b6b6b0abaa6b21)))))
(b 107
(b 203
(b 175
(b 152
(k 0x5fa6c9527c13f498b87b27c873d63e85bfccb)
(b 196
(k 0xbdc7ca306f57a469a9166988fc4d3b34cf612b89bfd070be8b32d3f6f27230aba9a83097c7b27d96579d20befd5fd8451a229ca06e7)
(k 0x71c4cf923a95bacbf0eb83839a9ce347c8b37ceb116bfad673a7e660e6fb5f8838be932847b07d8b9d69f659b48590e4593e75c0c22d4f4fd11839ce759a6639c62fe3ecf)))
(b 183
(k 0x7b18e75a163adf67f8e227cff22e07131113797a3d863aa65e65b9c3fe5e2569f759be88890dacd733e0707)
(b 159
(k 0x22dfb1d484476067fc7c22d2a7ea16909ea7589540cf53adf7130eb33e421ed038e9367a9be97889d24eb23a9ac0df707)
(b 171
(b 103
(k 0x97d052d00c4b48b898eb6d9cf693ec0df13a48e295)
(k 0x31d791c4db2bc4ed0389a2e839b6908486d24fa3e96916ca73a14486caa49112fc7b3a9b64fa54fb18e7a849ac4c736cea5f88fa82453d50a17e8b40c81b1c7136d2b35))
(k 0x152fb484715a4f9222f5062b49f6445ea6506d499ea45aaa389ce751039a881c84f53192173a76850daa52221795fcd47b524724f8a48e481bec752884394e5519cf91bcd24d549445395a4e295)))))
(b 197
(b 175
(b 124
(k 0x88b9ce30ea5e926d33fc9f4bd1f)
(k 0x13f2741d2f47c2bd26918be133174bd3e8fc744bc7fb49ea96a424bce741d3e0fb89a64d333ce747e3a20e6f38c45cbca70cb73a4e216a783a7e727b276959f681a0eb1))
(b 183
(k 0x8fbfd0b4bd2b594d340c7c89f9797a65b9c1b63a58a0707)
(b 199
(k 0x31dfeb0c4d17444e741c4ae267c9ea3fcf940ce7132f541c40ea27a8bec1e426d2a8f54ece742883d452f3e55752cf522e97c852b1d)
(k 0xff40cf541ce7139475fa9691f39dfe69a0e8512f9c8753f51f7f9ce8399a7d881a2c524f69da4678a22bec4ce73ecf91073da964bd3e45c863a95))))
(b 175
(b 176
(k 0x4bd694746d5f44ce26fb48c0c36f97a463f8da27a9499)
(k 0xa536d2f27c8b98ea3a562c26997bf4e30e353a564cceb51d2b36f16a7899a7c7f4fce32c32f34a471317e0c72b2555129d332fcd21d2d33fc9f1f))
(b 159
(k 0x12f8ebf4db3ed03444909f69aaaa88afa2fb1d368ab9fa85c74fb25e8fa6aff4ac4c9aa5e7dafaa08da0db134be3a12b511b64307)
(b 171
(k 0xf63cc4cdb1c50714e459fa6d88a499d407b7e98c7995a0e8511353a3e4bcdb47e560d32f83a9483a5e6f8518fe4d8b621986a722c3d9f62c8ea888f21ed1f27c72349be2695)
(b 187
(b 95
(k 0x22cf6f9544d317b9c877cd4fba8845a8ce321cc31a47327c7f216d31309f83a16789f321)
(k 0x97a2683d544e4fdbe9de81a0e0cafda8a7644d2d7dcd52106d3f45f9c9a6979694e5213884dc0c8b264f91fe0ea5))
(k 0x2949ca22aabf53526aaa96290a5688c4cdb)))))))
(b 101
(b 203
(b 159
(k 0x6f89afd1f07a9b50540d2f8994737e0f4342c28dd64998e3f507169a2a929cc1483bee8e06f529267dc2cd718d1a0fb89a9d216f9549f)
(b 175
(b 169
(k 0x7b19c93a2e3da5a18ebf344aa471be2aa2e73030a953968a5a93a269f)
(k 0x2563dc4ce71cebf294294bf07b8bb1dce69a275d01c54a51cacc23d8da25ee7574ff4b57e0e44939c738c2559ca3b49067378f61b5a23181edfe65a14731553e226ff19d8eaf))
(b 183
(k 0x1fe63898ff52a2e839844f96236c84639ea36a2e96abc7b22efb)
(k 0xf5524344eb8b873d0d07296067c9eb210552968a13e734aa26549eafb13b42d6213e8f9358e7389f2ec7b2c4fb2352a1241be2657a424539cfb089a6cc2bb254184afb7c7d4aff))))
(b 175
(b 169
(k 0xa93d5333fd1d28683c846393e0d53332e2e1f49f2ace52d)
(k 0x1ece71fec73bcb1256589b6738928e8e71546d214639cd24739b6978db438851ecc60834fa146763abc45d0b6d92b8fa5e53a0e27c97b1d2b2f4db345cf21))
(k 0x1c4ff18c8341ce707fb9cf13f50747d2d9084b4e71d7da5473a0e63a3e5881a9a6631ec31e229cb9cff47cb141cc21c4e73d51f41d5f15)))
(b 110
(k 0xef58444dfe88a060db1d83cd47919cdb01b898f66f8de8b9f64760e6d9cc6f9469f09dcd5fe12f3887e4266845ce23728d3b458ff42cce3fcf31f)
(b 104
(k 0x11338d0722622c93839c66d0fd9ca3e9a9fe47dc6139829b5153fd351e60e7b1139a8e68f83e7e9c6c7)
(k 0x18c990be398f628922378d63c8379ecfe469be4d8e2bb19c8b0fe458be4fa8c6d068a4cd71f5034451f8e9b61113992699034af66a7e8ea7da2d8ea9)))))))),
(b 159
(b 112
(b 126
(b 103
(k 0x107222758369ee26828fa8743cf303b2ec6c858f69db9c59a124f9133ad0b3da370d)
(b 107
(k 0x37d1a7318c6fa1631a3c398c683883c343e89a38a0f1b464969f0bd85878b247f446369308d869ce7b)
(k 0x4049f1ba5e9ce4381763b0d75a84b709f80aece13242351286846deae14c51341d3e6487b4450d05b1ed031d37c46e268690673bc542b3)))
(b 116
(k 0x107abbad1119cb32fc5b3c50304692d6608d839e24b205ba2268d8897681c6c3953e5fa22468cf0b1ba59a26df)
(b 111
(b 186
(k 0x17444e0241a1b0f37c7326c10539a849f234ba1423b51936dd39c1a536519025391ebf1317d902529e25da166f9113c4fb2ee2679)
(k 0x4a4f13ecf33d47da16e744c39e0685a1e2d9e6899462627943d0711226444f14cc433761a70a160b6dd43c792a5463ed312fca373cbc52a229890b26dea42dce4151186a3a42d4707))
(b 101
(b 181
(k 0x73bc51b0bb0d08d974f1294f58c825b247b73a1aab05f96d0e738a2a8d3139d0223b1b0ba438cf315493e8d)
(k 0x10b8ea5e6ea9a8d51c51a8e4fbed4137c156fb6f93e6ea528282eafc7543cdd78880a3a5d28c872fd1b1b))
(k 0x4c498b9cd1394bf3749b05b5393655a22790895c8b64d97e6ea1c1f552a3)))))
(b 115
(b 126
(k 0x2cdc2648d4325e30d39c9524a9c830c9424de24d93e47a5e51848f246827ce28b3ac8f3249b89aac4a94a4391e5988399d4f44c954dafc4061695a623e91e529366096e64a4a49547234df27e0ee5)
(b 111
(k 0x27d0f2550d3c4d1079ca4f51a46f4d91ebf)
(b 116
(k 0x71022e02899c53e33a1a92b9495073468839ad3e49a266f89cc4cf14bd051137292f40d1b98a352512583a0246a623cb7d16ab)
(k 0x585017daac2563e2548740d565388b689ce62cc50d033d152a9b8f262833c7d573461ae508d4148b55926689526fa2640505234e52a54e1075fc252710d46a026fa4ae544d36e3))))
(b 103
(b 117
(b 91
(k 0x24a7da5b0703183c44a14144b62693a7a92a368fc04739424386f21c63559464d46f344615645d06289a3b114ac64b3)
(b 126
(k 0x1f4e784a0b4f111559e2438fa739842552e439ceb7226e5)
(k 0xfa9b226df28c236df559463ec44e7064b7c9b8d83ba6d052dc95888f673a84446268e98278a0a7d844cc64da1d418091113689a3b374146f9371b8c9cee3136b3)))
(b 157
(k 0x21a792e48992f2e505314c92a4c126e1a92b8c3f91611b0d5ca264d952235826498a6fc1c2170d5ba0ecb)
(b 107
(k 0x22d8a48a029a9bea0993071055b9f64898a64b8c3f93e719723c87f18d0d2e52e165052551a4d9471111986a2683a023c9cecb)
(k 0x14165bc61a7390151accb7304249423c9063d91a42883a5cfb405825198a2227926d66d1))))
(b 111
(k 0x1c28143c9503e96f1b41d163da16a320e8ea369a9ea107b89d51d88849d173d46cdf4050f32cc12c25182ea2e363c92b137d84b62313504df3d5e2ab089a6cf282a969da663d9bed1)
(b 116
(b 157
(k 0x28d014ad13055dae2682a3e86a4a8b32c1baab89a029591edf0ab3caaf0b)
(k 0x3eed685c4d0911b45844df6a11e41e497112e8d637c28a95c462638a2cea85881bed1b3c4df42c464e31d02fc4d16859be8ec451aab))
(k 0x9ec1c44c9588822e0a55a226fc1d131c51b4694641942b732c234d67da3a8d8f5395963d946c1))))))
(b 163
(b 111
(b 182
(b 173
(k 0xaf12db0a6e57c450d4250f00ee4b5e9372b4c94a0993d8972b5796ee313f4f4afa8ebbcacb72582ee7b474ad5f22d2db593f4f4712ddbe282a34f4751cca72de771b)
(b 194
(k 0x16b0d3ee1e13b0d3248b849372f03255e8f84b8cdd087d04bf94c945a88f3ecdd22c9f43c966fc6c5f9564ca5a5b99311)
(k 0x849473d22a5292e84996325252de37470712867a6494a469764c95ebf0bf9494286992539c614f0d4f4c988c74a18a326c579464dcf48b9794e5b9c692961505293eca72de370f)))
(b 177
(b 179
(k 0x15743d6a289171b38c15b87a0d2b2756b2f14f91a768f88f8d847a94812bc7b39c998781f54a4f8f64ca3d3b2d656cb)
(b 173
(k 0x4ed7adf047bd63e73a1e5a8af95b2c23d969589de5c8f4adbe9b828a3c1c51ebb2967b1b)
(k 0x206365d95f3d3244ad6a5b9568db9c1bf1d8d97e9785f9c6f52f5763d897a8cbd4c90f28cdf2d44f47d3897abf32d5ee1)))
(b 187
(b 112
(k 0x204f34450125688bd4cb1574be06799fa2c32f87c3405f9d8c7577e9bebd055e56fd25a463d4a517e1a6f855dfa2da979b0e23b906df32e031b)
(k 0x4344793ef51c4a717cc52f422d7a7a9964d8f64047121a929faf54faac388609c53e4d8b24094aa3))
(b 132
(k 0x21a7da9488a8a738e257ce4f52747396a8d8f64794e4dafc0a35a8c647cbdfa2d5054f53b8d9370f1be8d94686a1e2aefd40d1743d292826f9f65d83ca0ca35a93f1ba29d701)
(k 0x3f4dd2369ea4a5096e64becdf0899296e64c44274631eca35a92e529765391701)))))
(b 126
(b 182
(b 186
(k 0xbb2bc26d4a60afc3ead4b70934b93e278fe9d8a62f8176769f45aac8f)
(k 0x27695ad49f2649b304ab0a59d9824c84dcad3b5d8879ed6f0d02574d4faad16bd067264bf4d94a9d84d325192dc4456aa50eb5a85bcca3ab252e0e3434faacf6af))
(b 157
(k 0xa54744ca025da4a47a76608265eaab2953b86c5ce1)
(b 177
(b 103
(k 0x95c051905a91f558096e49c6c7d1178896a9d8878d9d647b9c91a1e8ba3e53e363d92f2d656214bb2dcb52be770d)
(k 0x192992fcb7444e117e8689ca14998096ebb2842031b435765a8f67384b8f6654c8850ca4b89e4f90a7b57a22ab))
(k 0x294e143c1171b52976559825e95f010c12ee02528235930143d195a9c20abc6dbf013cd4f4e51545d0f11b7aa4a46a2242c35571d))))
(b 116
(b 117
(k 0x2d5051193a9be46932236b58291605b89ad48d92a74498daab14689a361fa631dd1b1ad1337d32c1)
(b 187
(k 0x89394a3234c51c4a105f9292f37dc295a32508e2990e2117251c4bb466260ea9924c80a7a7aa9e8c94238a2dbe1577e9cc9d5aaac133013953919ca1ab92e132a32d4a190892a64a12353ac1)
(b 182
(k 0x27efd16c446324fa2c7e93e11b4f8e2ab4595e2da5c49896398a12d91b13a415255591a86a64852ed172b055c6e224c90527cb72141c636bb4598301)
(k 0x10125dbeab08b6fa42854146f8851c44cad63682a2297a7447dc225b11485fa1fa709be992bd2e12d88aad0548d03206b4b0602e5))))
(b 156
(b 117
(k 0x136c129c9d20a4d93a7091aaf2428991a4d84ad0e8d46d1329e02829cebb1421a31b8c94e3c96e6095e284b746424dbe4d91b1b2be260ba8d425cea5)
(b 115
(k 0x1bf0143cca2894a73a0b094948d1e443536918f292a4260a0ae51012950937e3691a0a81b44404932249b4388746a4a8798a46d2b24c8f43cf313)
(k 0x46ae63a64a2682aad091135585b29c8b6892612e4db44e56098a1ca3d90b0d4ec79314e75ca9482a124d9be9d80f71f5ba3686a5cc568828a8d649ec2966a9b24e26af)))
(b 115
k0
(b 101
(k 0x89aad090a589a32869fa73a0287ad4829560b7899ce87529eabf022c9389b14975580b71349936a55f946174752653b1f68e9326d424305264291a438fa4cafc10e33898fe41a956b1b)
(k 0x41405d73a3657b44a35ba125c8631f44163631adc9b5fa3aa526475046afc7f18d0f528ea7a93a3949d82831c04b92bc234df52adc99a2a2aab)))))))
(b 155
(b 111
(b 109
(k 0x38a0b0f40cfd454f51293c99701256978f671a02132fb1ed018794665c241be7d84a068b9ce878504f25dc6e027e84f64e51cbd1b05cd367d9797a65cc5017d81c4d30904d9a49597cc4dd4060abf)
(b 115
(k 0x37e02f52f499254236f54c539234be2129d4c51208da3a466fc6d3980936b513211a5b539be4fb4453823d2727bd536bf)
(b 97
(k 0x8298c244adbef516b010955fa523896a549be6297a1bf1b80bec5192aa0873d957e958e78098b052366f9164f97246c8325c7b519251c4812fd2a3f4609bef54057b1d)
(k 0x3440e2a340c750111b4591e0bf2740471559451e5a287bec80832d3e519ba4ea1e53a05018e897bf4206625fb9d1b4060a0e29f28c1e5365e9a45193e8d9be8111b5199673a4a5e9925fa35f6b5))))
(b 156
(b 109
(k 0x405051368287a28997091369792a1f695469964060abf)
(k 0x2e412b215c9a254a123dbed414bd2308d30572539531d17234a023da5262c1428a8d4d6027a92b51d0f40523849013f505235a20875392b2111b53c14cb3d47aa364aa6d7ebb))
(b 126
(k 0x5dbd43ccfb5d91a809ce8292b3ed0f4055eab15e8d9e68f9ce80a1e49a0abf025ceb0b4550557a464fb947a84055f0b095b7ce75595efb3cd92829bab5)
(b 117
(k 0x5aabd0528cab304fb24c9508b4696a319be1fa7760846a8c6337d2a99)
(b 187
(k 0x40c8f1219d9be215252ad1b45a169f0abce5fa6f91ab53743cca2a6a16809fa13b2fb94df3f672204913ece53d64a99)
(k 0x82bccfd3d42652f819fae542c37d27495394c91e51882a729940d2f72a5c20ce77296a06fa0d32b54163701))))))
(b 157
(b 119
(b 126
(k 0x20e7aa16994751304960e82af53301294959324b8f609b9ab2499528eb41d3f0d)
(b 116
(k 0x80a0cb528c9723425d1a62a4a4ae1a5f82a4d25142d253f539272df1468d8ea644ad0b839fa4b9be8688925d454864a9f)
(k 0x28c99434869fa9f2e51537c7584363b031465cbac6f0a35292e4db446d9084aaec972d4a3338955f851a7dba8d02fd1aa54a9ea2566d25c7e9724da961ae3)))
(b 123
(k 0xce52a3a6d11d44caf2a50586b8d39226869523891abd)
(b 115
(b 126
(k 0x82bace725a5e9ce45ce741caf37e2a92c04b713b75a565791a265234950927e030d)
(k 0x43643054940f2eb44c5408b8ac1d565ba4a12b75a966fa7692c552d55d0d80af4a52fc23f458092a929ea136a52270156c46cacfd2be1ae3))
(k 0x3acdd2fc3d60e979ce5fa5c5f94a45a064c9eae30634ca062570149d1f40d2f4582253325445392bc8d083a2d3281a5dba5faf44460e8984e4db01578d69284ca252b7a9014ae1a216eb4adcecb))))
(b 111
(b 187
(k 0x1ec2365d1c5f646aac512043ee0e0f68108d7db248dbd5114061a6fad441e26828f5808ab09f368f6a14061a99)
(k 0x4c98b134040972ae26fb4f8af0af8994283a02fb3d5115a8284957d9fa80c4cf52d5330d2fc435328095e3d9be51d394bc993ad2b41d2537c2d4af9e8af4061a62bee2705))
(b 119
(k 0x50bf443475509964b9465f8f6fb1fa8281b542b528c977d9d65fa347ea4a869557da824a9ea5fa0249d012fc4bdfa4b99683c4e0a99)
(k 0x41cb7041cdafb57b2d253f5113acb92fc2031b52e0e6f9fa08d45a652b1a4af37cbf44626bd01a2fb44e0a8e9b47b28d425c91d082bf5121e713234df8ea657ac5)))))))⟩,
⟨(b 117
(b 196
(b 94
(b 95
(b 177
(k 0x5b1b438cb639abcc31542a8b6618da5aa74a3068a04712d8a24594615182a74aa1c4db5d)
(k 0x43d393e49ca5a87aa268c64fd11b4e60a2776f28cfd87a62dd18696946879c6416720aaf741489564714c6bb11))
(b 103
(k 0x1fb2d3653912d7c9a287996197397bc64579c6879869c87136d3b4e4a3566bb1129aa8a5a2a31b4e97a14671ae82d8f26328cb09b55f09)
(b 167
(k 0x10f46d3b61234af3653115d4ea7246c641563662a73112ec43931578aaae8f25e94709)
(k 0x11942cfd0dd8ea328594b88a63254e50913988a8aa797a9898a73887c6d4b39da21468939d1b514bb2648d1f55d07d46abc44509544fa2c9ce98a329d3667705))))
(b 112
(b 95
(k 0x6d8d8e4af1ec3da755d13a3dc64a313a5ea0651c2481a7e2cca34e816cfa5ed6c87aec4418c7b59a06103988e4b6d9)
(k 0x1469b2bc251b407d37a6c812355e4caccd92ece72f43791216d7a738f60e6af21cfa6c88ccfca34c51139c4454698a32bd4242db64ee9d))
(b 124
(k 0x52a2cfd42c254b3579164e9ec2b36c3de223d9193691a1c51684888a352aa3)
(b 88
(k 0xfd4d50b4246d9a2929ce5191b425399dc1433556628fa39d0b4653a5d9b2f727284a766897a6e9b2951ee28cf74ee22aca069c9b28e8579f612a5)
(k 0x2c4bd46c8da6d3f052d763695a066ca76a2a5c12eb33dcc3579b245962a9825dba84c5d2a6290f424dd519ce7b)))))
(b 124
(b 112
(k 0x89234a30e78886e9ea6d929a67ba741ed3a3c9ce6c9064693220c7b1b546b30f67e97a419a681a1695)
(b 175
(k 0x10f4fe5698c45351517ca1e81c954505b28cbd849df431314651191b8c24ce23e92a1571140c9facd1339)
(b 168
(k 0x4d49d2f4a529cb33bc4659e7a9fa81a169712a22e7b5994a8b07ec94da16479234710f683599167b85920d4a58c7b3f52aa3)
(k 0x88cb459ce49538d4540c9ca2277a8a6ed2c1470940e2e719fa87887a0ca725c8b1f566ed))))
(b 112
(b 95
(k 0x236db444bd16c8da76f33f44d9de8d8b29051d9d91d2d9fb0f0639f9063e8ae2f8ee368dd3d92651a36425a6438f57e92543d094449c872bb272872dc5c15d88a130f2d9b27a9fb0b)
(b 111
(k 0xc6d11bc4f082448fa9d03eb44c642d5e6c9e68d9769b06ccfdea9910b4fcd9879e6a3)
(k 0x7ba8c873346d0ee36a641e4934448d26caa8da0a7b9cebb2365ea1e7a8a33d41dd467aa64bd1fa8717b0b2ee4a1e6872f50f2ee0a04151c94878fb1b39dee9d)))
(b 178
(k 0xed3e425dda469967c91d3bd3b16e7e929bc49af4873f49b9ea4153d8d97aa2880a3298c6cd320a4a14b1b565454948cc14f5087a9926cb2d9fb1f051acdda929960a72dc6ced44476a36a34997b0f)
(b 130
(b 168
(k 0x47d170637b94a8c96682a2f534d424e12bb4944a9769a9565784fd124edf48cc95665e9ee2f5393b54b1d)
(b 175
(k 0x7ba228771c8c4ecc325dc64d9465ea9f1b4ac519e65dc5c40519aea6218cbd554bb84a066e9b31f)
(k 0x23b113dd170e34bc0cbd0db425638b8de36cf740c4f6368fa87097991f0b3a3c248ea369190f1171a6c52a1271a022ee06ed)))
(b 184
(b 88
(k 0x12afd40ca31a24a94a849e69b2769f9a2ed2728f93928cdb4c51f9f92ea284e66a4eb1488a1280a731b365a305)
(b 94
(k 0x3f63af93b51b43cd1084d2ddaaea727ca947c9062dad6699fa8da549da1287a8a0dec539ca33467227b094e5014463705)
(k 0x1bafd09988a3a8492a9b2ec51a1eed05f475464252d36531a9909a29254fdeaf909543c63a99ce79a3ea28a3255326897705)))
(b 88
(k 0x52bcc8d1ec8b32c14adb28e2281a3e1c681d2da29b1a28f9e611152b6d3151440e8f09055558828ccedc705)
(k 0x82b8cf926c4e5ee98868a949584834e12e343cc75309da98f63e94e4a9369909571a364da96465f276c74799113dd05718e3424f53e4debb))))))))
(b 112
(b 99
(b 124
(k 0x254b31ee5d92b1528c84c0545374212873dcb60ca772cc7d3d946af0953d8b691a06859a6f5)
(b 187
(k 0x2229512f7ca167aa2279d44d945c5451236a622367328d021cd5e6c869c5d2f3ccf73b1ba8887cc5dea6cc943ce3697b9c9b9ce8d888bbc9b1ec5b375022cc731ed5e0f72d375b30f)
(b 178
(k 0x4be12af2244454657a8a66b6cd939cbd4047b95e6ca228a88d96d2f2f4af84c3cf5)
(k 0x22280b444167e7b9a6db0f56d946879b22370f3f51734e02990f66d8894262243db228b1b21cbd80917405eabb1b2848498fe1e7b8a895f093751913f59c45b72f))))
(b 111
(b 149
(k 0x12f12f1e66277a168922f013dc1de7b42df2c725612531d94c7778999d8f785a5f0f)
(b 109
(k 0x3ec3c4246320c5b87c2c893cc27edb3c87b87cbc36a5e3bd3e4488c8fa9fe052987c74256a3418c613d2a3b8fac7)
(b 89
(k 0x27311404f53bc1a298cdcf2514ef1e54618f592651d26d4542deb3f079539f4689de3f886278a31ec6326cf329)
(k 0x405367939c4a212714a443375310f6c74a8da4cd2420dea4693e4d86ea347b3d50151877a1e5f1ecdd4ab048791a368f65593e3e9361071728c9b42deacd))))
(b 129
(k 0xa30f2b09ea991ec25eaf398f2132794750b21e0248d1742deaab0a34090e85a024c95e8d086ab8ce7799680a1e0ab013d4f2bb)
(b 102
(k 0x3e5172abd422662113093652a579ee42cc7608da79031c4b354757118ec113b45caad94683d66b1d1e46d3652add)
(k 0x23add13944a1e80a0604ace513177a932790979e62a0db6ecbd0b1b4af4a90e5d9eacb)))))
(b 132
(b 184
(b 88
(k 0x10509d8ea0a9c92a46a9cdd09738a0a80aac308f2848e2649b280a94f5)
(b 94
(k 0x4e43c98a5190f28cdd97cec9b212a29bb4b0a784b4cf525e6094a9e851c3c8b1e54e1e4c53d5771b)
(b 100
(k 0x4c5113648b40479374ef26d290b388a02fd0e2a9a526ea8a4ab4cf5176b3a7a2766b22d826c8879ae5e2cd371b)
(k 0x8e92e4aacc2a6953190562a0276a3a7aa9c4eaa64c98a3c9ea97853a652f36846ce4c16ea8cbb))))
(b 190
(b 88
(k 0x22a84cbccb1b6259a6458f705404415b65394a9b)
(k 0xc529ca51e50f274bd28c80a9628cc5334dd82a2a7aa642f53a7a946a5c744553a669eabb2123ca1e6c99a6ecbc20adb365018d8739468b1ecd909b40a02979b31b879ea9f))
(b 196
(k 0x1ed6650d5b26d1ba8c3d033f481cc4e71765991b3f53994c442768da8b0f59b6407928d5d1b5b71b84a5a9c99a629ba738bd28cab16c55a224e9931b1ec9b3661e93)
(k 0x10194a371f1827698a07b4aacd5d6585dca60a6e8bb2ce370f))))
(b 152
(b 111
(b 100
(k 0x1015450b0713cc241ae5e3d9824dc3c1e4e298a8a073879c5454c55e4a9f4f5)
(b 124
(k 0x1de95046a7451c09de60a2e9783dc2cef3e6d63f882bbcf99fa8c7d)
(k 0x11b1fcc325caf1f44ba7e12e994be1ea29ea5d897abc9530d1f17ca31fe167b11b4d982828fe0f679a6cc1234831fc3e4a2a345e3a1471f85976cf)))
(b 99
(b 102
(k 0x1265f38c4f04f28b3c7f069c14a26e9329f0e34d9563fa1c8083ce126eb05927aa22c7)
(k 0x111174993244c853264f78492a6491f445177aaec378ce4b9861870b254f612b84a1e8b9ed0b498ed4f89f38d0e63abc30e161fd3e669ba1966d1fd26415014450e638c13e5eaab))
(b 123
(k 0x2c44159e85a5e8ba1e9b31c4150e67a1652a5e87932a3099829da9f)
(k 0x12f14a36a0a448aa60932a332cbb254182a384a3688a2ef512f498325832f11146b1c9921ccf51b7425f097b976809323e9ea147013d582cd))))
(b 162
(b 184
(b 168
(k 0x61ac33928d0f0b34a94685b64c92724a98a1bad925d464eb1caf)
(k 0x1473f25d0b04ae22f53da1625e1e9b0c7848f69f99a4ea1ec10c7579492067292a1e8da7e6282ce7262cad19555254c44c58b3f8899b05))
(b 124
(k 0xa39cb051109782851a72c1a998a5ea8f0f051a1f432acaf1fcbd29c9da9a4a8fbe50b)
(k 0x212af4a4c146d1114382946579b2ac82bcf63ea526cd4d1d2ed9688c3c54df29fa36cf19aa2a12889f2166cb03da92b365a0a9f454a3879eb0b)))
(b 167
(b 102
(b 196
(k 0x21f090f287b22161aac3dbaaf060d85ba31c9384b2413b3d849036e9fb31087d855d4e95ea4a9652612aba7311)
(k 0x21f054743763a7c8f62653e4d8e343c8c8ea96829827cb3c297018d93d4961e3da230b1ba719e68f9821172354df27ea16c7))
(b 82
(b 196
(k 0xaaa12af51494849aa6af4a6126ca750f39d3915384a726ca52a2acc87a629c89cc3db2a2b145790e94b3415f3b879fadd)
(k 0x145829e66599b23071a761296a2a9cc7cdd3f50b12b48d9e6c8c5859ba66be418b232be56316766682ce22cb859bb0f))
(b 107
(k 0x88a5c25d3a424dd3365e934042373b87887c2539314dd3365e9f18aa2a2a13b1f43e124387966c2c3149d7194a79b3c53e0a979bac7)
(k 0x14a37af49b29cb10c55381fe226ca02bd4e9ba58a4c2f92e60a228098a58a7c314a6339f2609bac7))))
(b 177
(b 102
(b 196
(k 0xa5129a89a698a22458c15ea7c4f65688b1c071bad8566166af9490e859ec0da6515556889114a89d5280be9d32b258293)
(b 124
(k 0x166ed09d8a94a0e287945666ebe44495e257114ec1459a2e878f26e9173da16c1)
(b 178
(k 0x28a8daaf1f3b4673e4bd09d769670f)
(k 0xeda9c3d1f3044161e8ec8cf921c3e63a2564aa3a51274c121dc64f81456660c75e6cf14a8287e7c9266093b1ec6eb3cc17985991cc155d3e2769927c9346e1f17))))
(b 107
(b 196
(k 0x1e4952bc870af21e56599f422b11465313253a9314f4ed3abd)
(k 0x13a7b27cf343c2628bd24a23e8ce57a165e926f94eccd149a8902888c257863cc51121d0b4ec14859268b8ce6792e3c8f663966c103dd4d0f85a46a79ce499f2719e6cb))
(k 0x8aaeca530430d4a3294e1771129ca58283d5769327c971ed829d1ea8da761ce4acc4f52886394c7b4ee52b3)))
(b 102
(b 153
(k 0x97aad0e679664ac0c2565e8b98f0f16692a5e8792af9)
(b 99
(k 0x4045854aac92aa49827ca528c90280cb5310a59db11189f228a6294c5412b8ac465e7cd44d91b280b3410ecf8f98e3f9c6f5)
(k 0x4f92a348da40932551828194e40932cd294306a2669eaa29173047b3349f4595e2bc7b45c94b1e1eb3)))
(k 0x6d30cdd060c8dea57b34608f67a93e66a8a65a1e6eacc12a4dcbe228c83dc559666a027a89584fe2e499564a71bd4af325f2192f5335829d))))))))),
(b 163
(b 161
(b 103
(k 0x40d4c7140c394646d36459103809fe90a2685a32485ee6cd2c25a8cb4cea308fa6c974859fe8da269da5a5a60640d0b7bcd48c9023082333538a5c831ecb52b48b284eab3)
(b 111
(k 0x1f41c58e1ca3a8ca344d63a468c681284226891f4408b2833dc20c81278ee2f9c5465084f61e818ecff4a4f744c3ea044a481bac652e75)
(b 79
(k 0x1f335234f703e8e2814bcf4b505a66a47c5ce369a1e071b4a248121e0626a8146d4b7ba8c8ca5a80a2e92a06a1)
(k 0x9aa04aaa32b45107d85a0610b4769e6ca8cad92a34a131485a1e6286390ea32b51af701bd26a12e8a263902c1))))
(b 185
(b 111
(b 79
(k 0x25c59069459462c902236f76147b1652e749c40b3534b8d240b040debd4593a4945938c13c82693d5134b8f67faac07b139a52ea127e899f28fa1e718f943d7a494e954e5289)
(b 124
(k 0x9d254a51563c92a8d252a98b6ac8f689071dd5461de893a52e5284ba247b11238a2d3a69)
(k 0x87c6c6f2b4632f43d9464d9565094a468c210f3d944811653b4110f8da7e5a95b0b087a7e8d928a252992508e29e92b1d)))
(b 146
(k 0xeb1b11f8ea468dbfce93d463c4c953dc8ea56a0a2e26ead45c1d5120fd831fa9be4a98c12967e4a93a638a5126c12544f8f9d30b)
(b 156
(k 0x7ca1ec948c53cf991a1ef74749ca7e7f9011059fa42295ff772550e143053dcc11e4814f48da08f93fe3b1f)
(k 0x8d2794a3a92a60c7d0f09d4e63e4a94aaba26878f947d1b7ba4abd0c1648ea09543d5505304690bbc5d2e9e9ae758fa82ff))))
(b 193
(k 0x2763f013fcc904f4eb0347e02235ee3e94a4ab8c3d9125690246a025a9361d52a74901529eed30c18983ab8d1709592c4cff64a1e18ee902d6390289164f70714b93d494e7448b2529ee4e9d602b3)
(b 201
(b 173
(k 0x38d0f4b41d5c64694a6c97b1f05952912d308faac75718f295a4685a1e46bdc0c6694488baac712843d4d240a24eab3)
(k 0xa10c139e160d32530566f53dc494ea5281654b1f495fe4697a7b8255ff1f3de1ed9))
(b 89
(k 0x8fa3b0110b90896ace028eb4c40d0f47d178085ec0cd3205ea4a90b6cc94284b3809b29699212a8d3e503404b36988fb8c42c758fb64f943cb33964b59)
(k 0x1038fb4ce50d37ab24e70b387850d043f21cc735e3685a2e07b509d4c18fc0495))))))
(b 157
(b 176
(b 97
(b 199
(k 0x494fa7695a629b25e9547697a44a4a7a9d50512964aa2bca1a6c84a55a7d769944bc832f8ca8f9a65a87b3786b19ca920cb51bd7ac1)
(b 175
(k 0x464195129292a0d2751ec7d50d248d)
(b 191
(k 0x5cb24de8d1ecae9a6aba3ea4c8c3e942379a63251a7197a1ec5f2f46f6092b47)
(b 119
(k 0x7b1194b8ca80a423494212ea13dd1c1bd4294b7c17ab54193651833a8c831ad2e3d9420ceb51ecdf23)
(k 0xed8e9b2508ed8696d49c7b80929474ed524d937d23434f532d144a632a2a46a6b0aba9bea4a1a3da7290aca95)))))
(b 188
(b 91
(k 0x232baa52952028ea5290a1b4521a8ccd43be529c95325099c660305)
(b 79
(k 0x9725424a691e52e7f92a44aacbba4e4998691a8e1351f9a4df51d2ea924669a8e4183ecd54713d2ea303e9a546939de415be414f6a1)
(k 0x4143ea8cc12546fc9c25d824a9be1831d9aa04495564a952828451948915d4751a1c9785950528a5d568e86ba5c4f508de7b)))
(b 125
(b 199
(k 0x20421d46499527d07fa1cd2ab2244e52549d131eced4b926750ed46529169368d)
(b 91
(k 0x495194754513d2938c9b35c2d)
(k 0x1df25022c968e4aa9a2e8f75312a74a1c225023c8ba4190f0b0695195a4096a3d8ff2b4b537cbc1426f6092e748894a9531d037a4d5a15c7321c7b24d424586bc8d2f07b05dae2f95b471bd2e75)))
(b 146
(k 0x1125551d1d3524a859428ea322328ea6d6a949bc24e8e94a3a23b2b518f650a464db8c2335951a0637cbc74a6a328814a88cba5014688d27a92a03235951d4bc0df254492b4723255cd4eaad)
(k 0x4ba4cab2543292a22a1c12e9556912419da349d44a50d978ae0eb1912e2b9431d4bd21a384aa1c4b9825192a379427526e464a4874bce91d2949131d468c12ac7523451cea46bb66b03)))))
(b 156
(b 174
(k 0x11f62c60a324a8a6c64ff4a4953aa0b492341b275a29d29aa424a923414e94d6328721a94a9260a029e83a68f5748cc14f6331d)
(k 0x759aa46aca522a65f1f4750503650f0554d1d4686926582558a13054747565495050de5495a51b64eb013a4ed0305324ad2497a469ab245de464a8f697aaa4686f9ac7e327fa0af9))
(b 146
(k 0x12547d1d434e93b52f404384d291a5e4695a9b8951d4c1182f58fc2d350c7a3a6a4a9424693623b234d48d152569464dd1e3e4a5214349505ad1d3294c765f03)
(b 161
(k 0xabc951aa39830b13d9ac0cef23a92881cfd25524ea2923da65036091940e6af9)
(b 171
(k 0x1133e51d42d29034d262691ab29489ad252981cbcaca72565520d9329f4619d5052acd29483ace5594a51b1f)
(k 0x11913246a4a969de55c047d4352f0c191a6a46a3a4aa0a23e4893293c665e11391d251f92be43648a469c282832a64a12ac794d69303))))))
(b 175
(b 185
(b 111
(b 73
(k 0x1df0711f8d93c9fba47b3fd2708b25d1fa9ad2a3a823dc7593af449d2e3d893c05327489d3a47ba0b8c275533895644ad2939515550d2add32f)
(k 0x12e38905012ac0929518c0994a24290b45514446a5241a0212f94bdcb250871ca4ab449d42827b3883a8f641a5c8b2c91aa517412f7ca24a1256a6106df2347309d7ba02779387522495274f699))
(b 97
(k 0x3bea68f9ee11af9939aebd08d8092a12af76b83e6928fa0c8d3db8c1be0e938f66b88f9edc6a1)
(b 91
(k 0x1a636e33fc236a5a1cf9475294bdc62adff1f0a7c7547504c771a4e92c0c49e72979525c5411452917738a5e692a5c6f7)
(b 73
(k 0x8b038a2d034b9c2378f74bd56e322410e8b4e88a2a8ba47d4a81811e513a90ef755912bd03ac048b719ce77a06a1)
(k 0x15244a02e34e4ff0ab2c92a44af446e02a1314145ee0298f9eee304ed1dee81a0e510f6ff4b8ff1c4f75e83d8c25940d42a5)))))
(b 173
(b 97
(b 156
(k 0x5643853a8d4e5492cc419664e9644ee4a94a72a4a24234df41a84a0a4e99a3a86a4a4945160e1168d37c7b28db2b0c7eb247e529c84ec6d0f0df41c7e9265)
(k 0x658691220e369c9eeb337cd923439e4a709426c9ee1df2739c48e92f911f1f32af4106bd6c8526aab32347b37d12166692347b5084e57a7518489274b34a55916b348836f8bd5dd1f91d24cb07))
(b 73
(b 111
(k 0x448ca55c1d41494f74349d24a24a9719425e4ef720e72aca3e71897274a1224e31134baac83a4a1a20e9723489494a34365275)
(k 0x1cce3384894941953a7c8d9284ab1d483194711bd7371c7c234ea8795a37a3e418839948d049c6e653aa42a4a1f395e8d9139494ea8fd4d5d48432d25c6f7))
(b 91
(k 0x3dcb30df8fb429cab2948c21c6aaca4ab3856689504106e3459417b912a9)
(k 0x47c196528fb8c275069c8e23dacca123e44822ccaa9225255e832aa489494ac9131f718a94b5420f74b9c422c9d093c1d1bb6a5e528696483a24ab2856675))))
(b 149
(b 193
(k 0x1538f9ea73a5c41dce11a6937d03255257b9eabd13a4c8ea529ce819d241ce72951f40cca296f71248947d1ae3)
(b 97
(k 0x15139cf52845460e8f8d27a834cbd59235ce709bebd039a491a3d890da52548c69235eee3)
(k 0x1590ca12e6512371bfd4a2947d14af73a51aa9144a1098d946a3e8f732942748e33fc7fc7d07ac91f0a57b8cabd38c6f20c195fe3fc65718de749f4195167aa4a52a869269)))
(b 97
(k 0x5ac972f48334a6a3ea1b2520ec68b2082b0af4faf73144354934a72aca8e6f8f6a1)
(k 0x20e55942892525e966f73fd0d08f9f5ee5596507d9ca9255bdd7a20e62d254221a2864a8fd95290bd3abdcab599fe69)))))
(b 187
(b 97
(b 161
(k 0x91a5d5741c831bc41a0e0c7418ccd31be9f350be378b31d522478aad5ce132a3437a0255c8d2cc53e9323839ead7)
(k 0x8cc1c2cd22839c650a16f934d2535cc9484e740c1665e95a8fbe50b35e0e0b32368e9d041c7d493291a50b7dc669c049a9f293a366f9ae9297af5))
(b 91
(k 0x699bed91be1cf551b481324d344892b255301384389664a952819fe509a6167013a51264c64649fe8ba2687a020fb1b25d0f1bc1130f519365a942529d2d341c1c55a519360beef4bace16ed)
(b 103
(k 0x1497fb7cef434e73e4e938423f0740d2e2856669c6441d1629f353e50f698f6059aab5ce94f5193850d59a5aed)
(k 0x202971d2d3016d3a8980a721be97244a32b52f8cacc06534cfb353a4c1859132d4ad244831ec8b59952ed))))
(b 193
(b 91
(b 178
(b 161
(k 0x16a5197c9b13c4db5c8f097bdce24496683c64929d29a8a7b6d2f7b8299f566812a66b9ee0be7d20ccaa912e3796627936879aec9)
(k 0x92acd0d3fcf92552f46cd308940da6e911f4bd666da4e6b86bb252f2b60ef7))
(k 0x599c6b2c04c93fc809fe86a4e4c60e89a36f73a42cce72a4df10371ba499809fe20e40acca9324ff7689d41ca92cd1326deed7))
(b 103
(k 0x1b2d347d0d3fc31cad4fe6a91a0e22a1eed4bc7f88fa5cb34351346cff7b820e76e341c31ce24caccff809d2df)
(b 154
(k 0x10d20e46d6671c047d324d94d4950bd8390171a7225f1919566f7)
(b 95
k0
(b 148
(k 0x28ebd13ae3202224b31eca383a32f50a383a1620e8b1ec9b59a4aed028c8a9783901718653047d5e90126d66f7)
(k 0xc183cd519032d3e6af74950d4041d6bea29ee1988a195071166aed10780a6a448f5115dab3))))))
(b 199
(b 97
(k 0x11b073d5393e41c70d7c9ee83c651744d21046d45ee7781bcfb1f3dcb30655690659a7f07465ea06f99d3cf72955341c7d0ad359064395583952229ea6511a4192e6390e29f2f41cde47a45db0b)
(k 0x8bd250b0a947e0e89a36097549a4795048d85bdce91f229a6938c71b5dee77a0f190b33ddfe226f74b4815cd5983a3213cb34644662e97b4d0720e97897c4d028ca36f785a06ed))
(k 0x71bdca12cce91597f893bde02166e98ca430b)))))))⟩⟩,
⟨⟨(b 129
(b 119
(b 102
(b 163
(k 0x8fbdc7aa64d11eb214152f3bc4c93e528f68b)
(b 187
(k 0x9522d23294b5a7677a3e9195c0be8b468aa91a4c2a4aa4a91ad711745a1633a0a4c9de6b9ecb50eda28224b24a8f7614844292a4c8bb4509926bd4aa3ac5f1cc6b1edde234e929489154851ed169f)
(k 0x8b27cf52247b19c3135c918d247c8b3d88a9f68b3bd053d50b4f9aeab1254583ac5a9527c14aeb839f2819f6598a877a949f25c7b3a53d40427d4a3da2e0a8d)))
(b 116
(b 100
(k 0x112ab89e21a14215d2219cc9125c08685448e721085c1d0a39bbc1ae0e37869174809123eaecf142844c1c7d20e5f5584bcbeeb4ec2710145576829e289127809e23ea5ce28b)
(k 0x4335c9742c6322c22cf780b7c398fe4b849a34453c418e12809078a8dedf49d166b9deab031a145f2447724d32b5))
(b 158
(k 0x1570b3c49922ca907baae5e7583c5173b3dceb37895a2ca968a4c1cc631bd32b5)
(b 165
(k 0x91a3a9337c7b3c4859161d30738ceb17c92a2a9ebdcf1499aeab23a27adb225313dc74c1c224f6428aa369d26dc957634d3d17cf70898a9d22a8e636c1d569f044a7e0ea1883a2532b5)
(k 0x2647b2444ba3a4daa48b0f607b249fc5b2a5262e8d11ed2ea50f62247b36ca55d91a4b8da9f)))))
(b 107
(b 167
(b 100
(k 0xbe3d9163cd5c7f12f3da5a4b85292e3ccbceb36e6642c1ec9a388fb2f3ad96af4841be979090a21a5e0e2b137c6b484f20ab0110444e02789c47d45af43a4822a8fa9ea3a104554cab6819b6f5)
(b 196
(b 158
(k 0x1055f97a379168aa4c1525f49a5cb5)
(b 214
(k 0x3d9bc5f1fceb2f4a324e518d23d81c9ec5f1a4634a823a14711547b57a4c57ad42be0e2d8f2459e23da2a87)
(k 0xf66f30cb132d2d1e5150935f87e9396212643c4d16bd2d4a31361bd2e2290a17d4617e7325ca34a976549163f8df1e26fa2ca9154499be4590ebf5e96b61)))
(b 116
(k 0x25d0b20e40e16579c678a1c6f3e424d7e4593291bac49ad4264de0794c98d2e104991331f3c46f4596adf)
(b 156
(k 0xf72337c26d0e6f9624b9d6af0eb4f62282a260993ec45bef5)
(k 0x15eeb2d4df36d0320e519d642d4f3e5073adea789b67f39c10b7abacb52f8f6919be579ce10a39a4c7939c8736c7aad47b22cdf3f20ea983cce61692a76ab9be12edf41d0b55deb1f)))))
(b 175
(b 158
(k 0x3dc5d4e83a0651cfc8b25cb512175af422c979d9463d96b2f)
(b 165
(k 0x95a2aeb4b5254451f55475a0f3d40cf1)
(b 116
(k 0x3c45519c3f4ab213a5254043ae0e939e2ef13d979d683a02bf)
(k 0x12f09ecbd0b37dfa7581b4d3494553d8390b45cdf21ceb19e3e953c5011138ba3e718a4bf65e8184e60e6d2c4bf758eb4bc24cda8f8ce4b97eaa9e29e847de33f809bea6af))))
(b 159
(b 173
(k 0xa954c459365a88fc2c8b4394623f0b35cf153cdc4ae3e75a065496a77a4e0828b40e0ebd)
(b 203
(k 0xfb41d03113789f67910b96a8c22e0e7ea16929f66fa5a78af4699fa4f94e459be75875cbc8b83845bae0695081b5e0e7ea26858f6789bef5)
(k 0xfd04ac4dfa81c7444e071102d5d8da0ab2f4ac244ae8e26f6d5f55588a828585462238da49f5f63b07022d2b2f7e9f62966f85a227784bea6952eca94dcf51b60f25)))
(b 163
(b 191
(k 0x1cefd42cbd44d113e5210653c90e80832bf57b2d45444e460de991962e738da42a2af5)
(k 0x155065cb4ca8bc05693f4453d4e70e2959b68f84de266dcb51d4867a4f52b1c637cb602739ea85444aa8be538174f257cb46d9e8ef55d3937ccb8091173a9515))
(k 0x92af47ab4d2f40c2c62275a7a6f8a22fa5e8194b0722252b9c2268b37d7a539ce10745af47f39d3265a0701)))))
(b 115
(b 167
(b 95
(k 0xfeb12940de7f8897f0b12f44562eb087295365391631c8c454e2438fa319ec3e8339f47f1ec57589221327f52b7c071a29f562209b6529229f)
(b 116
(k 0x8b808faa9038a2c52ce2794990e0ae7148ac44c4f220e79276809d28b42ce29f)
(k 0x42a94a929c2fd322fd4a3d99478a16918f67106da6e46858e25a8f621638a147f4f9527d10a0f6a748cdf071afe466fa6d312423ca7cfa54bd42d5a245a5ee7)))
(b 95
(k 0x27d1d04f9e62ab11ece736c528f65f9ce4490a1370b44cdf7497a3bcb1214673462a0f649104911e53f25)
(b 161
(k 0x1152947b41cb1116809e28284f5231558af429d4a8a9a25a97ae7)
(b 173
(b 116
(k 0x1e56a9913e45a7a3c91a33a2447527a281e4ef8fa4e9f74a4637c459de9da7a9f24cb58a9e271)
(k 0x8fac4b50b5329d2a729678a5a92a7a65a3a26ca77488d4153d1364c91a53888bad17829944693e42932499c4a9a2a1c3462a789aee7))
(k 0xa721d1544cf94141bd6a6f9261fab553962689ae22a452147d4fbd422a854f96248af416b1778a2ae7)))))
(b 159
(b 95
(k 0x2270b12f4594e6d2a429e0e7ea265e9524fa3416152cb6168fa6aa6a0688a2a1d7134bca527e3af7)
(k 0x28d071b4a505d28e5a36843a8aa72d4a907f2d4ca4f9aea3077bad0b3896a54a4abd46c0451bdcf5))
(b 103
(b 167
(b 83
(k 0x9f93a22a91ecf14b426d7e3c95295152e704f97e29164619692a14521a7d52af)
(k 0x1452a591525015a4ed04bafc852447f2687b2fd611748b4a8f251cb45495e0935fac23d4b515174eb27d2b1d13e194792155e0b2e32df2f12f32c2d53439cef1))
(k 0x1472d0899ea26829c6739be65c052f1f44be5a538da24dce5191642d0328c7b22ca744d0eed))
k0)))))
(b 159
(b 102
(b 107
(k 0x9b9fe7b13d3f17c43a7ecf24c0feef38d1f34926eb07f8592610b7f9fc5f3d9d72f087898ce499823f90a215fe49d1347ddec7)
(b 103
(k 0xfe36a3b451168eb1c7b4b4f121c931b6639d6959c683a263c5373acc74465eff)
(k 0x1fcf74726c638da7fa1649a2aa906d2a9de7898e28af11ecff97ad447e4a84a2a45844d163d974451342d19e7a0ef8a9b457083c2dde694be3a2168edadfe1fe953bde2c1)))
(b 105
(b 107
(k 0x3f67a5cb524c438ea0aa3aa562ab28f280c445d116df02da1cdf31e6e5a92e4993942c52f1b110cf1d32d357a89b1cc8c9de85a26972159e69)
(k 0x1967119cb533c9e8fe429365d1e4ff04d9763aaca6a2a90a5a8690695a90a6192e6d1147194e15d36618fe5d9e8694f51f7f9be95))
(b 130
k0
(b 95
(b 120
(k 0xf13f9364981b5fea52dcab0da55a5e2266d529ea5b954f70b0a5a2bac0db0753a5edf)
(k 0xda9301e68f3d85a9cb721ca12ec853ac0553dc1cda5d9fe0ab0b475150553d8d29ac1d0a7883dc2c15577074647ebc4f2b5))
(k 0x1eca72dc832d48b24c8525c75962499a21864d8f67f25d1321407b859fe26a29d6689fa78b2c8b528ff55a1cc10d129c9326d7610b8387b4adae6f9c6cb21d564590af5)))))
(b 171
(b 103
(b 158
(k 0x11d75a8cc348c7b1bc8b25ccb1353445731c6b0fd46296934b8de659172f)
(b 200
(b 102
(k 0x4f46b26d110718f8fe91a1c1fe7a930da3f88f8fe5e7d9c6919ec1ac7f26906c7)
(k 0x1ed866d0f63694e688369bc7b2545561906549360d6851a29aa968f9ece34babc25e5e44c3f9ed86719364589a9fd5242ca932c9b68a1cc7))
(b 207
(b 102
(k 0x25e6d5047f3ec1c5a27e8fe91a4ce309785a0e919c61c46d1ec49154612be5e871233fa3e2572342d6b9e8af88bac1ad52608fec7)
(k 0x3d952c3097a140628d428ba248e22ab0cde54845cf69730ca91dceb37ca726da271abc4eca930e5e8f83fc2cf6719b642c7ecbceb48c9b68a1cc7))
(k 0x43996689266d12625e30c5cf6971071f9d649a8c1bdd6439c66883db0cd128cfd979be8531c7598e4b926a9))))
(b 119
(b 102
(b 82
(k 0x4de1684a86afa6a9fa76d106d8ea2f1f0308db398a892348852a9e32f04136912738d24192a1a5174050ac7)
(k 0x27a6d17c188c28d04693c7f0fcdacf25c5110b36841da24b3f5126d812cda2fcae5eb510125e7a20e2f8e5011fd1f3f4da9311207ea15cf1d44d3d3c51747cd24f47322436a0c6725d5ec7))
(k 0x95a02cb36abc7f01ed12854a8e680ad48b26c01b65f17689ec112d1378f68fc2ce357a5cc733c2bd2e26a6d5446947515404c7499d66f936a9))
(b 107
(b 87
(k 0x69134455248d01fe5e879b9376396a31ca967cd4cb37c28c9e379260df2f21ce34b98eaf)
(b 105
(k 0x458ac8c8d1f69537c12e3f678405c6cf43a2e5a9263f83c9a46d24c7f1f58f35)
(k 0x12f42c9ba1c7f3acdf32c4bbd4e733c8b1843d9ee438e2368fe7598e26c9331d2a234eb135368a22f9b687085a6c7e3f9f6719b67b03cabe264ab1caaa3)))
(k 0x25d5e6d23e9798e9aa3aa30a73c9268a90a1372565962bb2a4f7))))
(b 163
(b 165
(k 0x613443c8c2928639e46d9aaac890fe2a96a618a3ad4a722c9b25cc34495e95092b1d0b1854645996c1)
(k 0x18eb51ecc312f31d5eab2ec4be6a6597615ea322d4a618fa0f6a336cc72d4a4a6aa2916619b4af4ac24c1))
(b 167
(b 105
(k 0x246fb4041ec754d4540aa8761946308fe8d3d428c669e80871b3527a8d2a8754d485574d20673a90a69085a5cea4c92a429547932c8b7a88d18425ecf4b9ce63a3e753062aab)
(k 0x156e7182a30ab52962499468eabc9507ba99ce619465d9e4cf176060d5caa3fa8d3318e85a5cb74548b093a5e169aa46719d66db2d568e9a2f5))
(b 195
k0
(b 81
k0
(b 183
(b 115
(k 0x7b2650ab529c24c89264557ab2ccf)
(k 0x8ea549923420e7b42926af2948b15e42d2e3f90644932469164d94acb08b2350a0c73dbbc932948b0b48d36a8c0ce91a5c66518ae4d824cee419466d57916a9))
(k 0x49a5c1ed1657a8cb52141567d4996a4592e2bca342bd42947f31c7d199164d94631c9333d5d3d47d1b4ae10a45b1c9334838a5c9b28d5ea9))))))))),
(b 167
(b 154
(b 124
(k 0x59bbd393ccfb3b4fd49d2f3fc2cde63f94e17e8b3ecab939631b)
(b 196
(k 0x27d392bcab47c2adca90a3ee946c0fb93aad264e8f641936bf)
(b 169
(k 0x74c4c939e73955c55a4e5fc6c24e6139501a29534c9060ab2568a4c9fcb316f95a46419329f3d97f07)
(b 97
(k 0x92c1cd747cbf46cbd23e9f9e68d81fd4e4d4860f01)
(k 0x11b41c1ed2a3e9024293e6893b0517ea998c8289ca963f4163e909fa899ae769fe272929ec2ae8a92ba424c8523525a2ac420c9d3d90a512fe0f41)))))
(b 148
(b 180
(k 0x28ca711cb12429aa3a833eca09fb0702ba2ccf2349d9ecaf4d5472f)
(b 176
(k 0x4752b2c45f9f6fd0fbb593e5fa3a8b48cbe9ca1d2959fe824694b97a3a27a7f28ccb4bdf67b)
(k 0x25ebf31e3eff07f98e3e9d8c72fe4a91845af42a57e63a8c832747f2dcab2be5f031ec538b11bc5b29c993fed67683da7d968e881ac4a34749916d7a22c2fcd23d902a32be5f13)))
(b 169
(b 196
(b 100
(k 0x7f17ca9474b33442a53667a0adb3a4292a941459288be4c95e4aa8c3a5ca90902579b6ab12b838a0cacfd4c61e8e9ce2bc81506267b)
(k 0x18e4ca2c5fa6c9518e5495e4aa8cab07f879521147297e408fe955193668840a55472fd235587b43c512a55e93))
(b 176
(k 0x930fe878be659369f05be57054f4cb4f9ecbf)
(b 186
(k 0x9da0aa38fec733d1348c405215493689996a9bcc9090563a26272a4c1513475354c53f0f)
(k 0x79a56db1214147b6390120a548fa46ced5f54d47474cb44d3f270c7818c736e0a4d996899137990548ccf13b8997a82a7e1f39))))
(b 157
(b 196
(k 0x17d5257b3c8e90544caf5fa0e7491d5496e930992ad465b91657b1c90a5689a3a679ce1059cc4d3548d21474e73d9b69f)
(k 0x82c9c93a3e8193ecf54c9341c40d06aba26659a627c7983c8c1fa7cc1672b5952ab9fe3fe3ec7))
(b 124
(b 196
(k 0x5493a55d04389563dafc4e957212cc0f67328d3eaf)
(k 0x77c9d0f12b7c84faf64e2f61f3947c0d6994f91a3790691c9429dde16e932cca787a06579b6d3051abd354861e147470ff534fd236d89f2048d48c4f90e418eeaf4064f1b))
(k 0x11d09f8d946db40492c7c712fc1473b69a72bf97ea9851c851d8dc3c1ec7ea0a1e0bea35fa432f))))))
(b 175
(b 173
(b 107
(b 100
(k 0x7db949d31caa9908a398b2358de599b68129285045df739b5a4645d27659ce5b97a45e36256eb48d1d07b99a7ee5036ef49e0e6d)
(k 0x264fb2bd4536c514ea2295e87a3e8e9326da76eb102222932bca721c7fa287b6da4624d32c717a3f9a2226932f4d147cda27f133451fa298e25ae53451f31d32df))
(b 77
(b 203
(k 0x49d8ebf2f49fa4e91a2e5eb9421ceb72a8ad12cc26d9e5490e7591adb)
(b 215
(k 0xa9c3c72b7d1d21c3be4e87b1ce714b13e3e8ea66eb21e73a0f23)
(b 59
(k 0x36d0f28d1749d1f2461d74550551535858fb9449a466f911758f6d10db438ef46c8351926c7)
(k 0x146c745d132f4eb41c69c7c18d272be86b59da838e52be72888af45d210c72b2f51312b31c7d07a296747d2b39d0fa6875b45274851d31c69c7f0a35))))
(b 113
(k 0x5186a75234c70848113d408eb450a375a1428cea4291a4997a6393ee5093268c73452744c4e9aa4a0fb41884311ac7b2340d4626d12481214539463f93e4dbe9277e8ea48d35544fb615ca99)
(b 101
(k 0x7b778d4d10d17598f451b647cc75193e48da31d0fb3d84e5a2fb47d1d36b943798e7d8b22f42536afc073538d5f641aaa1b49a990ae6689a13eeb31cdb18d5e4193a85)
(k 0x2fc44eba93a64d12bc8d2151d)))))
(b 161
(b 117
(k 0x14e9920c9b27485093b1d264391a5894e57936429c5251041b5914450f49d493086fc9dd2398c724c871ec734ea84498459d54e5e9621d69b24d5e11ceb37d3a7d)
(b 152
(k 0x1ecc304f566cf3ac87389eaa32148d2c467a92a127431d467590e1468321ce242abc428c27a9425b9d29f)
(k 0x13f0f26422f413d5471d5152711b08d538f64393a16e8b29d324fc9d1d638aea64831ed1d27d178790a83bbc27d1d9d9bed1)))
(b 191
(b 107
(k 0x1b65b3bd114847547cfb1de91b1cb306d3eec2a59666da3e7b05f2c64e77a9e5e9a28f98edf18e9ca8eaa9d687a5e3d63a204a139cf50a17d9d713474da1f47b2cc85255b69f)
(k 0x10a4cbbcdb3d4209031d04175ac2bf14612163bbd4f585513d55921f134c962b70c77784e5f67b43cc74c9626d89f274cd8e87394e8898e6124d5d11175a747b0da1abed7ea1))
(b 203
(b 107
(b 152
(k 0x15e348f6a307b51a46870de2bc9ca4ee539e5e7aa369f)
(b 182
(k 0x2ee7539445d6150cdafb4748740d0f06d4fa869d9be88bac1f761729d647472ba50f26c2767db96de7b4fa372f)
(k 0x4bdca4ad1d49cdf7da1f0712f45d39729be6884fc5ce90fb3f93edf06b4f97a8db1e4efd07b8b9d64758e879a21431d1ed3ee7)))
(b 101
(b 157
(k 0x1ecc706f5f962439d63f58e6147427cc622ee7639d6af16b9793e6fa0ee911397a4e8b98e4f83dc5c9f49cdf48e0efb)
(k 0x4be26eb31d1743d1f49c22dd6749be438f6d13f49798e3d9be8993a4399ebf))
(k 0xe2d12bcf502bce2cf51b6cc727d11107369624a92623e93235d245c956d98e1451320e7d36caf2353ee5)))
(b 209
(b 107
(k 0x9f8ba56439a44f31d8b729a2a29defd12fa89de6fa8a8e84fc744f53df70711d3a4814fb163a5be5f95ea384fcbd072729dbacd28793a91c4c4396291875cad1b4f98edb)
(k 0x6daaa778fa710c7779b68527c9508fbad131d52f48eaa31c9f36cfa13ea34bd472c52ae5))
(k 0x13ec74ad1f111759571339c1ed8e4f9d6ef09f1fd1f6790e63b6c09f36c860e979b618f2b4bc9f36d1393874b7cc71ec838fa46e5))))))
(b 191
(b 154
(b 107
(k 0xf509f958ea4a9ea59becf33e4ff0b788a827e942689fee931c7997a4f8a763875d642ebec4994e75535a301)
(k 0x12b2dc282857a9f6838652641b6fa408ea42adca980bbc284fd95a221f6a90b7c4a65411d49d21602d1))
(b 160
(b 162
(k 0x954fa56a796e7ca1f130a35e9625393665852d56e93d53f0707554854a2c81888ab4f96e2a5072852b2dd1b01)
(b 152
(k 0x33c77284ab21c909da809424aa7cb109195d2b26876468bf4a9ea9b)
(b 132
(k 0x11a549572b2649d254b714b2b91aa31ea49946918ae8b037c8d7e9b0899172b404da219368792a9f)
(b 182
(k 0x9350d84cf17d4b174ed2dc9f0be991ea444fb58a4228b11485d287a96ab14b46a2253a56bf)
(k 0x81aa48097e538fa429324aa9e839da2a4ed3d48110395a5ea59f2ab26c88a967c9f6a49ea9511a4e9d2a5a85471d)))))
(b 148
(k 0x50c74ed2960f6fb11b8e8f67f93297a562643dda7ea8c1d2fb5b92a76b44f503ec67351d23a9f68d18ccb4a9ea3d51176afc3ce3a658409e71d3f4a0a2259ac2fb899eaab)
(b 169
(b 100
(k 0xa3549948d2647d117688f66da852f024cc54605f8e8db134c9429504062f2732d5249d1736e7a06da6cecdb51d7d9086d1427ac74e9898db3a51d2565eab)
(k 0x344db44c2dda24c97e558b34bcb7344a13dc5cb0855c74d12fe5e91a4c444b7286265fa02779b6cf08e91a6551850a35355f9323e9b63e4a91fc732cd56c7))
(k 0x3dc4c76a024a952ef3a42a4a1329da3e897a8d2abf)))))
(b 159
(b 173
(k 0x1e6ef44c49dde8997efb34444d9e8fb94514d18985051aef2dc36a8241a72e544e3edf1474ae2629b4537e3e1b6519a34d2ae42256e52ac46a5651bbcb734622eb)
(b 161
(k 0x10737d292aa83a3a689df11)
(b 113
(k 0x1354ac4ceb08d728f64f9fb2140d1b43c03aa6a9589a06e52067afb0729d60e559df11)
(b 181
k0
(b 107
(k 0x504fd3fd3935d1f46d0f40c8986fc1c2853f131d67a8da42fb226729fe879f612f4ac4c81484a14f883b948143c27d42fb3ce7b1d)
(k 0x2fc37e26fb48411aeb5197e3d98f1d083c9d033f5f67fa3e90b949f))))))
(b 187
(b 95
(b 197
(k 0x7fc4ccf3ccf941c4451318de683b5d0f0db596fa888be9ed1159a4625ebf44c7b36e6a25ee52ccdb3bc41d2f3fa8d3efb)
(k 0x839f67cb948148440dae509ea7c881c851141dd68799e39c312ac9f36df73d))
(b 161
(k 0x80d74af758a318ce72beaa879d42357a5799e8527c879ea8895e77932b3)
(b 173
(k 0x3e49a95e368af4291a5593e0a988cd54539d2345d0732942e52cc9e8ca738e7214af11f57a22654ec9fa2831d464c9c4ab59bac206225791a3a827d568120c9b2349916566beaea9aa5afb)
(k 0xe740a8d55344f52fd311f683a226b9de7c83ad5f033ccf53e51143ce73ecea13f0341cd7071bea76879ceeb3e4f5428a4a7afb3ad1159aad35))))
(b 95
(k 0x58aaae536cbf1113ee265b9429a9b622e5b9d4fb48d1f2346dcd5cb3d11137d7e729628790e6d93a0e6bf2ad0f36df731)
(b 111
(k 0x3ec13f2b6f9b6ab31ced)
(b 87
(k 0x283132dc3b5b680a467a96eeb4d44bd567696edf0b758a622ab7140d4936d569a98e0eb91d5602e5)
(k 0x38d55014f5310e53ad521d6bf769b60b2a322cf536c9d24d6e17f3d4c4df4042bdae91923445d62272f445bf55559d4a1)))))))))⟩,
⟨(b 161
(b 130
(b 101
(k 0x30cb91ec8b29c30e428791639a3cb51c43aafc1e4e2409065f887ad4a71c4bf3a912b3)
(k 0x8ba9cad20433966639363d9024392621e93569b647972c91024491e5983dc8a249668d0817b9c459225361e4832cc8b26c8f3654abf))
(b 184
(b 123
(b 111
(k 0x80a647121ed94c4c9)
(k 0x1b3551214b70a116d9448ca4fa94139a59136d90aa298a2264c545b9424c828499c6c84d9398ea2dc99345491d450b669607b90a84d94f86ca6c3d8ca4790aa72b4d12651325))
(b 158
(k 0x4067f212cd6922c4793ecb31c46d3e90a06aba5e11e874ec7b29c939f89963a745994a96aaabf1320d699859b245972ad13a6596611ec727c8b24e370f)
(b 186
(b 88
(k 0x11ecb08947a76639b652a229d22c929324d9423894abf1014c93ad1)
(k 0x22c1c4b74e9669f32cc326c275324f94a4496e9309929d8e16ca72756a619a2458508e2994f853afca5274a7b1cdb27d0f29ed12dd2679))
(b 193
(k 0x13abf3d95a6896e6ca9f4b0bf4993ed30834e8b6659a6429b25ca1c9e94e5b83e54e7b2de96a7824c8a52afc9f485a679)
(k 0x6c9bd67344c32848b112d31066191e458831bd5a0b66f31c63b4c8b1a26998e879ed4e79)))))
(b 112
(b 158
(k 0x6dc6d0348c242994e9fe5687340c795f9a32f0fd24e8e31a463d893859b30f)
(k 0x85cbc3f676699f291901859e410f2f819f287ca4274b6338e63f90a659a209d858acd113250966126414e9016892c499a25993a5b3cc6c1fb014c9a66c942bd))
(b 124
(b 103
(k 0x3147107f42d0656887accd669851459b2990835694e4790e458f2bf)
(k 0x53c6cbd2c4ad3148b047c6d3a4597e6295a9910f5393e4c9822069946d1343d6623c992ccf722c7b4eca42b6166991643885c94f72651534d8a5e8a79e48f44cdb22cbf2263693))
(b 178
(b 123
(k 0x8787235a7ca70bf98a7217ed992a2a809bc8ea228aa952125e2aa42132553de1e809a293)
(k 0x12f1bc2965e872b50143c345623446f2953e539361bcd11a26d97e7927d2618668cbd0f1b25e15b3b294816d97e878409329d3dd3f29c6f30c3cb4526e7))
(b 190
(b 94
(k 0xd70f22c6f21ce334c808d669af426df279a0245a1e4fb1484a0287b9c7ba5e79a020f7a7d848927e1e13a6b2fc792249f4248b4d5b71b)
(k 0x36c51cf3459b6508f673cec315b23896e3ca94274711ed32699b3291724d9b64f942202b9284d93dcde0cab926cf7408275c65e8fe45996992247928450afd4a87))
(b 196
(b 94
(k 0x43d130b79da26bd21c3f61eaaa4a8a9e689b14d107b87b9c22d4a618f2589b61b6f74453a7fa1e26af72957e265a31b)
(k 0x116a18d9a63da948d97a6287b22d422cb0f2f4e76ccec1c662888f66990f44db329))
(k 0xff08da75323154256bccd9202389b25081c516992846b5ec3ce7))))))))
(b 149
(b 111
(b 97
(k 0x10b45d0143d3712987a1680887d1549888db5252f18e4f96b0f92b9c31e3612920c5c9f929a685bd443cef6396a80af48ba22a2a0aa4a522268bca50b43c45c158e05541864bf3d5495a8f695)
(b 89
(b 112
(k 0x8a6f17c7f1ec9d12585888bbe1e9493a3fd0343e5ee721ebd12b5ac7b8b9a6f5)
(k 0x98afe6e9525ee7314f50c53d457390f58f8619bcd317e2e91a1e979ecbd01bd1e5b18cd322d4e08b899de6f2c5054a8272ef4f4b68f20cad2c48b528f6c7))
(k 0x45c8150a62954051b3dc6b2f443c5945d6a164c96393f290c53d8d66393e07b40ad46f1c49f31c46c19378f6bf4a97afb)))
(b 146
(b 184
(k 0x36a1c9f067a851e3d8286428f44c7b112ff3bd0ec320223c994451b4bd0e9b843a252a4952b5a51f5259e9d31c52a4a948ff3ec50a731d1c49d4aafc47d365389b1ec9322c87284a54496ec5)
(b 168
(k 0x56cb5127ac2d114a50544d1f)
(b 188
(k 0x4049d31d4716580a8e9785252aad6387aa259f1302b53645a259ea496e4ca5e4fc0c4d9325290a4e96e4f89abd52d4dcb725433d1e9da6f392655b0b)
(k 0x11eb92b48b2fd131ecc724cc51396293a43c2cbd))))
(b 126
(b 184
(k 0x13ea122c932d48f1bc9d324b72b423dea87a364f839a3c9f4395a0f71f27d2a99)
(k 0x11b1024ca3689926889fe82a46a496e94c7cb5132858bd4f9ce5ba52254bd5ac3c1ccdb44cff52d264f9ce5a89346ce727e172f))
(b 116
(k 0x9f08da7ca643adcef31ccf2d47119e87a5e639267c96a8910f4f9266195a99)
(b 101
(k 0x2074539cc32e48b14e37a542763e7db3c4492a33ce72558687844994954e9160a29253932a250f272fb62c44186896793a5f88922d264c893315393ec8bb0ce9274de25e8b30c731fd3f1b)
(k 0x9f4e92ab717e4e9697386f42c9327cb531d237a830e3e6f22cc94aa24cf137439ceb48b94a845c956e649f69c99e8d))))))
(b 125
(b 193
(b 111
(k 0x27602b934c47d0f5395a699c65f844d12bf43d36cf4bc20d12538f68095a47936b504f4482d2348f22d1b3c95a22cbf2d47b23c614a8479e47b254cf22d3ac7)
(b 146
(k 0x2fcb52648b1e4cb404d12dc7c98e499325a8c724d0140cf2ad)
(k 0x452541ed2a11ec71ec89329829d2fc275258092a6897e3ca6a8d03ccac7b2fc952b58e09b80a749536d9ee309d26cad8b82132f4eb6d012fd26879623fd01234f71847543d6acb)))
(b 177
(k 0x4454263a5e9d2b4116ab2248321c8f2849b67b8cd125e25f1b5aa467a85c95adb43d018bb2c9d8e74452f46e2e7f8950ed6a47d4343c4aa6aff46d9eb3)
(b 181
(b 89
(b 111
(k 0x1ce6f45d5952457ce745cdec70ff4a9ea569368dad44a94e5a936569cecf)
(k 0x37bfd3a6796a49994a10cab6af20d3a29ce65a4a631509d1d506719425386b250cf24da6e911a126bf2742184ded2a4e3cb537ab4872e5a695))
(b 97
(k 0x5854909585a4a7b96a8b98f21125a29ee9d)
(k 0x1d2a133c3d9d26396695063dad5a3d962438ce5a88098e6f21c4eb3cf70758d9d2b59f88ab4d25484c7194f73a5261ec4aad4b13a4a122c8708f4e9d2cf4ec34cca4a98e74a4e9279)))
(b 165
(k 0x526268da165aacc202938b96a85b2c5c5120c792d24c1255352de2eff056c4d8e2b30b36d1d494ff404fd46d267c889a24f936d59678f92656ad3)
(b 173
(k 0x67a844188bb152b6994e738e77f867da4c72d5668902764b174398a739c6990cb4396a71adc33dc659a2e27ab37f867a2e49d6537264b79293b45d715041be166796a0eaa149d663679)
(k 0xbf046e1e9321ce797a168990f8bb2c67b8c8923e5a84ac5ce92ddfa3153f344ad03cd652656c7e16d30c7a496e8d99eff))))))
(b 113
(b 173
(b 116
(k 0x4e9173b344d35242649d1c4799da7c498ce77b1c43da24c9a6b5)
(b 126
(k 0x1170ae85a2e43a4ce3344b12b421d4a6d9e673a1eb5)
(b 146
(k 0x10e4fc4d1b24c24d8ae307fced291cd3e629166395a0874ee15271f2d41fe8d995054e48543a520a530e8a874a4853c81eda2a724d8b17)
(k 0x5abcc9f11625263a0d0b10e4fc5c932d53a61852ad49f68bfc45a363c95ae3))))
(b 165
(k 0x236bd45ccb2d4126ad27e269ba1624d0342d2b3a45255ac78f9f2d3)
(k 0x8db2e828704f996a5a09c67f9e48d254bd0c14e46169cc4c5087b2deeb0868cbda689a2e7fc8421cbd6598aa101e65e937181ef2997a4ce71ceb545d9625f2131c99344b55e8e732c8b2f54309)))
(b 117
(b 173
(b 89
(k 0x9c9fe469d4e908b3a881ba47524ca167b8c3a9d295a2e53b4c2d636738c72d5397f88b9ee528986f14ca12b59eb3)
(k 0x71a74794e431dc67d99649aacff09d5991a3c8e39c99638d1b32c8d21df67f9c424cf2309664e5453aa0a5289a7493a21ce92cdf6a1))
(b 167
(k 0x1664298a3e6299f3927471a7e908b277ca5850734a9b67984d5571b71a1e072954a566fb)
(b 191
(k 0xf24c84cb34c6229ca54291a4264c23a8d27aa72a111763af233c4a4ea7a96a678cf2d52945c9326d2ad339c4a6269f96ab388a72509fe89)
(k 0x22430a953c967114d5210f244824da72f44cf533d429abed2908d1e4ea82888a2f453cc5559555414e950a52166f344ca740cf547d290614a4b32c8f274889d15f625eb320d1f44c452b31))))
(b 167
k0
(b 101
(b 169
(b 111
(k 0x1132f444cde5a9e68b99e5ecc445e2680a1e44d9e4f9eb3d)
(k 0x67c440ce95379327a880c450e67867a3c732f49f2546769b0c8b052cf51ba2a1e79836a4cb55e8b0a4cd32d49f4a9eacb14e98ac2a49d24fa2ac5))
(k 0x12b1314ad2567869d2646db4dd0b0c19c9267493284a0a91a92273015252b4f47b67a4b1f236a4a724fcff1ff3980a22112b32652b53e4b17))
(k 0x91b4c22693525a6c12cc4aa928b8522c31360844cf7172525ab4c93246bd44c949183ca4b1765a1663865495a6149c299437a2e894ad6701)))))))),
(b 161
(b 167
(b 180
(k 0x9f4bc8b48c282fb4897e64a425049f48c295653145b149b14154992cf)
(b 178
(k 0xc54c4c91e4f5264748de9c90a5c91e4d9325494a6387da357e6b03cba6524ea465f85faa49b274a52c66a81)
(k 0x40a468ab9cff3f4a9a5ea38909ac90a056f4b66aac92f1729aa8ebf17ccf94c1c51d62438de2d88b5e9364d4813252d4859f13)))
(b 111
(b 130
(k 0xff41c7f2368ba0e8b42d132840debf3a69e1fa6d0f11699a3622e0e7f9398791a6388b2848132626a7)
(b 116
(k 0x4ec4b26489418e650c6c318e6fd089b1d22449520a69941c8f44cf1809428b)
(b 158
(k 0x39a24e93f50b18d3517ca716c4051a919e27ea3c749fa9f085b2cff8e847c8e02469d2b9053258c691a768b)
(b 165
(k 0x13d91a6a849faf304dafd6b9496274c1c4c9364794e9a88f6397e4fc5c9ca469e98e5897e475d2136c92049120e6b0b)
(b 123
(k 0x83ac4994750f224a91f674a1e45912a1)
(b 81
(k 0xf153bf429e62379630b21e8ba4e47a268b09dc3d173fd07458a7224bf3a4c72c49f85ca44799618e46a3c7f2d8760a95ac8f8098e4b16c3b418c720ca1224a714d171b)
(k 0x9923cb51fc2fce2269d29b14a1aa1e2f9d28329c0d2714594ec7)))))))
(b 132
(b 186
(b 173
(k 0xa129c690a11152747090c946b4cbc41c4a1258f23586a4896e9f)
(k 0xf2a724c097074f92747234a111a488154ae9320c8b5082890248a4c992f849a84451a49114248a7cf144c745094e4586095c8d498d624a8b12c831ad3f0f))
(b 178
(k 0xe9073a8526478d253d646b02bac4f3350a7628d620e6b1e5625a90e8d117629ce809ea589071e4d69f)
(k 0x20e9f2c53b43c5b02bac49f878fb4dd273fd1545cf5b5a0218b0f4250145ce79da2c73846c74f15391e809ea3d50f4fa6a18b073d562fd)))
(b 125
(b 99
(k 0xce93a2b35063a3eae3fa4e91c2d0f44d473f53b13d8da52809ce3c98e5b91b0c78dc2d133f4f54a66a4511baaa464961e60a267ebc41ae4a5c451564794bcf12653b8a8e72fcfd41e6a8d)
(b 117
(k 0xf153c949126c8d07ea16795393646cd499)
(k 0x21e428ea859d2a710742d1aac9e2b11354291a459224d9421bd093f56229ca174845d1634d64f11ce50c8c90a3602b90da4996a8796e2f92242c99589d24783a60e6723d1353d36cb)))
(b 97
(b 119
(k 0x23eaf2327c20c792588f3597a9d26c0969f2963647835c1d36cb20235a72529eab9)
(b 191
(k 0x6539cb70b9808e15f98e4d11a73a9e5e94e3d5015ba741ea9d1160250a426297e89)
(b 183
(k 0x17165a849d584911f608daac7676acaca96873d2647011498ba0ea1a02a3a4721)
(k 0x839096259202893d4b7194123a4d54f1849f644923224fb4e565091c26aa9c97f498e9232265a0d211307584e19184ea25e38518a20ec533ce7918ca5ed5642a5))))
(b 104
(b 117
(k 0xf3250f24583cc2ca53ed17ac95c858ba438ca2370744c55cb70b3c9fb352363c94a7e98a73a1ef1)
(k 0x6722c428e2c5204f508b9b5727494a4584fbed0b564f12351562a8480aaa11d87c6d1342c41a1689ca5d22370745d0b44d1d2366aa9))
(b 90
(b 202
(k 0xc72c4712fc44a941ae6a348ae46906a90f1849d2a10532696e10194aa46d389ce9f)
(k 0x194a91e49103a57a4519517548aa710ae9391e3493e528a633a262a4a58b9e2246a9296028922e23c53529e2929d21a48339c8f2a8e2a10ba5f8e2588f24094a32cb4b7))
(k 0x4da449319c8523c792048d2c49f))))))))
(b 165
(b 126
(b 178
(k 0x10747c25307ac9c2c927d2d2dc991359c9625b9d2f7034b26b22ccf79193e2ccc13dd2b079c2abb394c96f01)
(b 176
(k 0x82c04c13dc5f9325592a649ee691369f2dc0ce9982a2e929826496e5e84aafc89306534712695a7258cd44d85aac699424792de02203272d4d14ad121274f0fc872d57f23)
(k 0x1335ca3e4d93eb5a6a24f0122cc92dcff47cb547646f311d3a49679a725fa5618329564b73c4e94160270a3f1b0899c97e9588da0ce70414d28f9c9a32b27e024a96f17)))
(b 116
(b 105
(k 0x4d50f0723d2327c99103919662d99f1b09f449ee5588fa7c6751e028b)
(k 0x3c4c504b47acc9f48c1a566929f64fa2c35848e4f01459064998ab7025a0d66488ce2026b19d074e8b33dc292b38dc04f11e2a3a02918ce93c951699))
(b 111
(b 176
(k 0x14279264a91362fa0a2a49d9496274c049514e4d92a91afc594a28ba8e7d9529a8b526c6f4d42d64a9e9a45a9364595e5289)
(b 186
(k 0x112b523ca722cfd14e799fac909ba3b849f099478a6449064f9360f139906b523d2327d422748f22ca90a945a7e4f01)
(k 0x404fd45c26e46789fa9a93f3f04c9134981a029c9fa113012fe2f6b202798abc054381a3e4ad038bca42470154885a2f591164dc8d129a9f6ff)))
(b 101
(b 176
(k 0xd119cb5105a4a7afb149829125f92b590e97d855d260a4aa7a929a474a0a85a7c5246d829654484cd357f23)
(k 0x10342d1f45d2315960a4a8ec04fb0e744a0a9c9e2293254157e524f37480f35949916d13c42fd4e68c1478ba6031b))
(k 0x11f10347d1b3456545d527891301474c7)))))
(b 169
(b 101
(b 173
(k 0x459a4b332d472f45ea349f3c413e8b32d397491a789323a4a74e48d5f87497479599a31b)
(k 0x4f4f12f428ecb98966167317894e9ec4c90a3a939a24685cd164d9728dcc413ec52a9825b9574942dd30701958a4ad251b458bd46d66f3))
(b 117
(k 0xbb4532a8f0109b8da1ee10f294bdc329c27b956cb3c4ff2544060e9d9328190370865cc50b24539314e37b9fe8d09b809125891a5a91e26d134ed2722c8f2d52ab3)
(b 113
(k 0x4d501043a0ed1539eee327c22c6744c892349154af4ff2164ca36359a2264932c49529516cb)
(k 0x40b8c4891a989663cb8438a0e438f294843956359c48b5ebdc4eeb281a72469eea293e0f31b41c3293e8991a8b5e9a20e267a2c9ca36792356701))))
(b 173
(b 113
(b 116
(k 0x33a1d0332c99244850d6819e27ba769d3f40628d4ea8e7493b4f91f2360a276f79191f07119626928ce7fa74794e5e28b)
(k 0x9f68b9c22e0a3c9e7074a4f73c43463645a16252f7469422528d9829d215e2ff043a754e1d8967ea7611378a0a9da1d1658b8c0fe4b7390e2d9623586b21cf7498f11ac7939d16cb))
(b 105
(b 156
(k 0x2f426cce25689305051d27b96729aca26572365e8459c4a723c839490e3c9a40ca8b29e3a3dca72248f2e6528d)
(b 116
(k 0x1ff1d48ce147ce92362d93eb30609ce70c6d06990ff91a5682bdc18f1b4e4d22772944d3e067949951a0ce93bdce139e468b)
(k 0x24ce927c8b3cc6709f389ceb33849c9ce8ea52919e67b894c0ce929c67a52f746c1c276838d842d067946dc26084fd3b41ca5ee67841c74b3234a28ca609ef2909368a767bc8dceff)))
(b 116
k0
(b 117
(b 193
(k 0x12544a1c9908b4c93a479948d9627909d7b8e23c912739d278b2c3dcca358e23c8ea749ce8d078a254e468d24c99e49d36b3)
(b 97
(k 0x1ce8d3dcf12cc0e6a1739e259c6ccf1ce234f13dd0e9d926678f2e3)
(k 0x142f12cc2cd238d9c67f84da34a129cb39c9a40e77fd656532e4a1c74939e0a33d5959a24aca46469c6748aca9cab32cb13fca5789ee79)))
(b 126
(k 0x8d3c537212799d31b11a7896660891a752141dee44ca411aa15a916e7)
(k 0x449428d93a3cb9cf7494f14e43c99e6897210aa71948d23cb126e52e31120a71b539425896a4d91e9c838e5253504912849d2d48f029c6d4ef148cf2b3))))))
(b 125
(b 177
(k 0x358ae67d1ce746cfd3dce3253231963c8ca929fa799134a4f715ccf59cd4274a12ce363c9ee738b346cf733ce72e5c6f1)
(b 193
(k 0x256e34bcb09ce97a4b0f45d153cc4550b4e5628198e1631351d2347c9b455c61166292643ac4b926ccf83bdce1)
(k 0x4d56274936679e70743d1342d0346cfd39ce11594d5ee839fae328417e997ba8697a36509faf1)))
(k 0x116a13ccf13a4f70e7499e258b8c27cc24c89f2a51649af4295ce799d239cbd2c5ee3dcbd46cf339d16cb))))))⟩⟩⟩,
⟨⟨⟨(b 109
(b 163
(b 161
(b 82
(b 202
(k 0x49bdc8f27ca3172106b95f94613ef73c8589bce343d96a501dc9eb5379464793e41a1e04f919bc4fc3d9671a742794a4193a0fc4f16546719a21064f1652f1553e2e50f1e49d344734794eb3)
(b 178
(k 0x57cf74245f9064f8c34e4bf14a61c74df4f11e3c8ce6589e4f93a90a8b3f0a7ce6126da8a29f454fe3b0f13923a428a8b6d1)
(k 0x38871478fa4290646acc38dee418de2a70f4be12a523a7983dd09214df7111d5f9961947913a6f13ecb7b946a591abe8284d5eea527c8f899a208f5fc745297e65c2428ce25bb462f4b)))
(b 114
(k 0xe28f5990edb1b4b12fc5f9063789e5890e518831950f13d6aa5)
(b 178
(k 0x49b448f474f711e0b6a2c3cd14986b4f835b448f2d54f15735b6cde9d02dad50651836cd65918d0f47acc14d7e4f9462d89f9bc5b21d6a899b610c8311d2fe9e8796d1ea5)
(k 0x97c5509214a31e4cb5282953e51c8db682a066882cdb652a7c932c4bd32e766b))))
(b 126
(b 107
(b 82
(k 0x5b93c424732149d37ac4a108d7989e4ead4e306f36a4c4050a013c5e8577ce49d1e632888e20e7395d557584794bdee9f)
(k 0x13b30d0a5a93b2750b589bc630534281b4c6851ccb177a7ca58359b676899b693))
(b 103
(k 0x63508b77ba02899b68508698cc324cfabf06f4f90e3bc8716d06b50fa5093e79a02059159430d404c94182793ea18c8852d4ef4248738c9d5b9ce2972f09d5bc44b327c3e8b236ce5ee7b)
(k 0x4ed266b2d41bd624393eef06f5890e2786f13d6a324511e4657b93e7b17e2d8bd27c6f45d1347dde359726d827a84b91f4833dc1c5422ca029f324f6b3)))
(b 156
(b 82
(k 0xab8694280c747cc25052422332b445f259a768794b82bdcd10716294a24ca523cb12744994a94cad0f3287ba3d66232ab4694313)
(k 0x14b1d31a0aab2fc958e2829f25396223d72f723414a875c92653c4cd1))
(b 181
(b 111
(k 0x475425fa56899b70d39c20ddf0108e9ed6a8793a51933191b687887c663a4ea1268b240f6817c8959660a10f47b249ca5ea29649d1f56af7)
(k 0x20a46bbd09474db0b1a28aa8c9ce8aaac5a8f68ea124f91ea5079589264ad053e53a5c91abd))
(b 116
(k 0xb1345132d4bf043d1ef7829420b6ef5a90518c6b23c5b2d47305b858e6935591b39)
(k 0x1473b041a854a518711451eb9064c767ab68fa36d094761a2e50928cbf4a479275ee1431d274205725193e718c9a27b))))))
(b 161
(b 123
(b 167
(k 0x49c3c652cc9f099c2e3a9d9a65c9bc7913b878de4ec3893a6f2963a21e59c4e0a7b)
(k 0x13e7b13b24d0a8a8ba2034b2c50f82b44a506f42a2a2eb6c5894607b50a150523ca58c8d1838a323cb31bc933894f1d))
(b 167
(b 99
(k 0x48d1e51a953b05d88a2682a3a87b4cb52c44cdb682a1a1b75d9a93d8ec2c528a2a5aa536d199a962aca1e1a68f4ed0f8e88ec2d3d4be0a7b)
(b 103
(k 0x223450db2145410f7dce54597a1691a2290c3443cf64350744e6a15b59c3e0b2d0bf2448537896d85334850621a3e91f39598b0ce47d27d971d)
(k 0x7d29e1e7b11d858369c40db1d9d9f4f69f2fc43e7a21a7b42d113e8859f53d4e5158ea0a8f)))
(b 175
(k 0x41a8c43e1620c5b23d4a4693ab53441070d85afc434b24f48523c832e843d0632ad4da1dc654e91a2751328d1910b5a94689a8669c749a7b)
(k 0x2128ea8c36a1689a76b5344478d627d3b41996858de39b6c0fa8f8ea763b8e651afc27db620d6a68a3236cd14649d9d8bf4245b528a32d49f23c3b09f3e94a408b2830bf15a9c52c663a7b))))
(b 111
(k 0x1c51977cf4c50464f6a182a031d2fcdb324475465f9b60c6a723d0f28c9f17a83ad5de08f27dde6da3b112d45aa0a8c92b2f324f70d)
(k 0x1cc9327e72bd235111ec2729f77827ce4f68891acb01cd1177c14b94bd42c5))))
(b 163
(b 161
(b 178
(k 0xb6b3aba429d97e23a2dd3e8aa31bcab890c74db4e69e5fc5993a2ec767e68c3409d6d9bd0fa7abe68b9c8e8db37a1268cdc43d4660816d7e591b4b104f9dc3d3abd)
(b 116
k0
(b 114
(k 0x36c349e53a048d06987982a321cbf077799ce368c64389e17e871e4dea5)
(k 0x11508e9748f29d66102851e46f2fd4a21e810e441485012fc694153b0d25ee70be23497acc9f1980de86b9c3cbf19d06a321c5b))))
(b 126
(b 178
(k 0x14f20291a9e89962bd4fc14aef4767eaf97a4769e89c34a7a1ee7)
(b 162
(k 0x296bf4327d5745d3b4fd193e450e327ba2609f3b55d130858ea4282d0e1b0f)
(k 0x9d7a9e6978294ff130a54f9e7234e443cbe1a10f2f027c8e9e5347955d612361e9c8ab2949d21e5f0d9d9ce7b0795091a26556438106a12ec348739d4a7aae4bd)))
(b 116
(k 0x21e5fa4255d134850f3de229c887ba4f711d3dd3b11515392dcac80a3286a569b859a24bf3de22609d30b2569da1e2af134ae22ef)
(b 111
(b 196
(k 0x1723dc4d3736cf702db6cf25fa3a9d8e92946d5c93e4e8a14749d2fcd10815093e6893a649e4f70d11543e560dd0f1fcf668b9c20e223f8b60fd722fc9f3dd0d3247f344f6a3)
(k 0x792e49fa470d3d53739d0f0d189a7eef26e02c9be1b1d9f9a2879cf0b0f557eae3f84e97f0d3dc1bc7b869eaef9f82cb9e1f2b))
(k 0x11f0d0e99fa8a73aad0f09f9d4fe47a1a97a1e73a749f3cc3bcde8697228a6f3ca1e799cea5)))))
(b 159
(b 181
(b 91
(k 0x9fa66ef56d4b094cc4ef5ecad371ecf342caba0e85a0627d054c656979e70d)
(k 0x23d2d28d1d3244d1e4692244c502519e66c9f44651d438fa15b4dcdf0b1dea5a0b2b3cd134be1aa51319b9ea1265b3ec4b5e96e34a1aab))
(b 176
(k 0x28e0a7dacc1dea58697a7d9ea3ca7c465de1465ebbcb943c77c360a7d9192e4872f5374ac93051cfd378cc2e3a8d)
(k 0x27c376763cc34b94dc4ae1e86886a05ba7b97ea305d59841656ef4bd1abd04fc35027d9562028c9ec9f12fbead70d5284bd0f1343c89a7282a5e4fc35193cd1acb)))
(b 167
(k 0x196994146f4bc5b204651e47b29494932828f60fb454a49cc34992f622b3088a8c9f21a7ac74bf59843e6291a3b0b4e839cde87ae437a1e7b27c4fd0d9aa3b0b52bb4ab)
(b 175
(b 161
(k 0x34a76a33d4436767a9ece7087b9d1252a7621f3d474f5436165f8a2c3c9d21ee7040afe770d4ccf6b3)
(k 0x27c222bd235de3d9ceab1195ea0e7a8509ed012fe1a73acc235118793a4fa029da165f895c450d294f6d9))
(b 119
(k 0x21b071ed35264bd1ce294bf36c9f4050b8697a1ec0593db251aa3104814dc9113cbd8ebb4f5)
(b 161
(k 0x7b8ea053542cbf11d8797e8d27491a6a9d93e7da22142cb2fc793cd0f4bcf6a5)
(k 0x2865e46a0efb2643251a55942246a117c3510459325024cc74142db40a024cc44175de2043bdb7114689abbcdb4c97e13eef48c8d1ec3be8a4cc454ad9)))))))),
(b 119
(b 157
(b 97
(b 96
(b 176
(k 0x54af43f1229485eddd2f0fd299a9ae8086b99d213be8e451bc554b254b7ca1033aad1f6b87e7b0860593ea8caa35a0289839c9d16296831ad47244731edde9f)
(k 0x3e52f51d2339c7cb7d01106778d69f103a393e85b4c48e0680b8c7b12f229c66ba8e3d93eed))
(b 116
(k 0x77aa48b2142326951d7242a241a4ef37d1647b1c4588a22d3e919bf01)
(k 0x3dc04405f205f97be49f8ea060deb927ca94060ea3bb4c70f9419123498e1a56b809be50b8c28e8951844a8d3e91883b0cf6d3)))
(b 101
(k 0x3fe028c8f6752023d9bc89097379fe21a030309f4b9462e8d2408865a8f6d3097408de4f8d2368838b4f68b)
(b 105
(b 146
(k 0x24c2151c513fce931c51c934b90274845c0c9363914459da839fe690c797a0e999d29f)
(k 0x17a7d404ef3b48338c13e7d38d2e36a5e63877a5c7ca0283a2d7a28848e027512ec7475ff1f01a516c708625e3749d169f5e8a2409070a3c1cce4592f47dfe751163988635a7d2f03))
(k 0xd241a8c7f8e327c512ae068f97277a5c4faf4b5083a7ce31a4e951b4c13ea31bc8b38d2e41810a8b40d3e975e8a322cb52e5da27cc30ea71a268584647a28a4a554860ea32f5a689))))
(b 169
(b 101
(b 111
(b 82
(k 0x20f134fa2c7935c89a5e7ca0eff119769e30f3bd01)
(k 0x21eb52045d0996d8a2244973aa03230ff4b97a5ab7c36cfe3b92a44902418de459a48ea026da1e5abc441e0222c734bd0f41c4344d2e1c5b69f))
(b 146
(k 0x43c6930c4f21e7b2d46f2f4a525c38c6f4bbc41ed2e9f)
(k 0x206893c50f36c9737ca51ec9f01c5529f1bcba3d84faa50724d134083da5ce33fc83a7c9352a2c518f2458fe2551941cd223671a0e976f9073d8733153e99)))
(b 105
(b 111
(b 100
(k 0xd283083808be751ac7304597d3239a0e911f420f31359063284343d1b30d1325d0141cef2fa04408750fc813e9221ef0f44d1b3fcef41cd216b45c6e0271)
(k 0x259fce28b089519164882fa8c8b244df8087137c9143c514052e7503f9a49738821b1c97489864d8e30d73f9162f9226980a640867115c97a468d8ae5f11d166184348cdf3bd2e81))
(b 146
(k 0x13d114f509724ce24c9ea19c8b10cc326d0252c8c1e5c6458ce26293879312458e5e9a489a2e1c5176d898a32911c53d26c831961e9f)
(b 97
(k 0x8792e9c907329413c88dd847943e02e327cf5067489ea77a9a9ca1e3c9ee0833493f1b41e02bd141409ae20d2325c87a7d22ed)
(b 167
(k 0x2049f1278da1e8394a069879171b80af43a8d24084543ca210269175615053548ca51c4f2e326a9893eed)
(k 0x41bb4768ca3c92e7f8ed404df7181958e691e4ed016a5ce2489d4a5a4a2c11723719363f91e6397a7aa022027926d0f3fcd23b50f3fd3f03)))))
(b 97
(b 161
(k 0x27c4135c7b41c1ed723c90759a04878f60629f838d30123a5053511b8eaaa26a8dd5d2343c8aa0d84be0a326e46454d50612f8ea1f61544c78c89aaa3554052d4860e91)
(k 0x10d93c6c4fb4cf945d190c34f8bd4e46f35d2f07))
(k 0x43d193a8a241a8c47841a8d16838f66993ea51bc087a04a65f41d3e1a5073e4f6b3))))
(b 161
(b 163
(k 0x3da0c43e5a81b9d0b1441671d87912528a2859af19)
(b 97
(b 148
(k 0x85bd51744c5ca024fc1d3320e4f9070f2942af073d84bc2ca1405214f812ea385d5d3b5251544d0f406471d)
(k 0x27d3509aa5c8a348de838b325d3f5311d27d0280a0e7a8549ea81544c75066a6510f5992ea093325d079a8de25cc719c8f1fc9aa0d071be3a91))
(k 0x83abc2d074f92eb3097206828ea0209f51b4d2250916a5)))
(b 165
(b 97
(k 0x10146c91c1c7b45d3942cd3107aa84ba2f2546dbe93880c95553dcdf27d396bacc12f1f86a2e29e37a369723e4b93e49d8ed3859b73517353d1947d574e5660658f9226bb7d275e92327da71d)
(k 0x1528daccd3040ace3a9c8c66d925464d33bd132b2a0bfcea0ff8fc648cb4d0328bc4914d529))
(k 0x974fc1dbe13eef35d667fca51708fb8ca16f840a36ef38d66819ff1d)))))
(b 161
(b 111
(b 97
(k 0x3fa3a4194244c2c7b28280a5a83907509ee8e912fb3d414522c050f2694a384e28e8968944d4fce1449ef11)
(k 0x3e97501294712251d22c8d136519de458c6638d2112c746c4427d4a7798e21aa7234c7888f60fa9f114692e49b04d4d9edf6913c41198ea1e7b7d8d24485061b0b4b51128296a32fb1c54aa1))
(b 105
(k 0xe93951d294990e9569ee52becd711d448ef748a28798e7d9ca7b932071b6a7a8926c8f20d4b11)
(b 108
(k 0x74c44a51553c51a8194a23622969ea892140d385c7511468fb22d1152a84e51078e9f6729193d4f72962299)
(k 0x11b1736a8485a228ba64fb3a43ed113c9321f68f4454277a9446845a454a428de3a9e272822de288a3497a94e550859224a129441cfb35cf68b94a48a16468a588a0c1ed0a809bd32b9))))
(b 101
(b 169
(b 111
(k 0x13d144408a24f9530143411999a7e5e37b6c43452539069e8a21da9497a326da1e80851b8e0e20e9f43e267b)
(k 0x8956a047b1c71543d651729536c4b60e80a5697a1e6dc14435c68d93e11ec32ac71c650743622a5))
(b 157
(k 0x9cb4d0d52441556779ec23552a28ad222569c699828f301)
(b 165
(k 0x13325016acb2544a7232c445d5042ce4a6995af102ce628936cd280872568ba1ed012cc839563da56809b7494c95305)
(k 0x7794aad42c2955af137c5145523622828ba78844c44e31e4d352967013e499))))
(b 111
(b 163
k0
(b 105
(b 169
(k 0x2549b30c8329c3f9de404814d5231ee80c461ea3081194a5165ee106311353350d17809b68c8750e6812028b36d569f)
(k 0x2049f264409324f9ae8b1066f8fe8798e46871246388fe419d45d2360a7189f2945126c7931c8b18c5d0e3b8906992362301))
(k 0xf6594644140418f117ba028e95a8c9c435c9f3ecc73d9b6ab0a32f8de3f88898e6bc95014651644cd341d5a89)))
(b 146
(b 105
(k 0x6956bd4a305234d911a618512948921c8d0655691ae9808e97ac4422e064bd1342c1d4515690f07235d2038ab487a391431dd31115a8d80b9517)
(k 0x1058f94e6f08982a6a428ea7bab48090278844a6b073dc809ee34828e0e893dc7940c44f5096a72b4a630b4492af156b649120e3c9327aa0a86a0261848e023da64e94e556e5))
(b 165
k0
(b 156
(b 105
(k 0x2355a41936498ce639565190f112641d303569118098e4cb94558fa3a94a4a9060ca81295ee4cbed05)
(k 0x86a549120248a228698e74aac46cdf11f7ba0e99c450f5291a72a061034691283c446f37c2560e52bed5ad9))
(k 0x1125310b3783bd4e6fc744494629a5e54c455ad9414990445d2d9568ad808f6e5))))))))⟩,
⟨(b 107
(b 154
(b 116
(k 0x222ef0a2c450975aca82a3f133fd1b3f4f70eb58926459131b5f644ca91b4c3226972fcc7070c683a9e8f88fd3cd14551b7b8972345b1bc9f07f668da9327acaafab2a2a46a2e272f)
(b 186
(k 0xa78ea1df1f809ff41445133dc16a5d4260e127afc1d3e37a6e2931349d456b98efb1268993e4bcbd05)
(k 0x25f1347d1109b5a94e4b8de97c1cc7018e0b451b5713260e7b9fa44c92a8a90c1cff27d117d83952e49c1c7dac31347c9f4465e95)))
(b 160
(b 181
(k 0x499c48b14b83a56a9a6e1b753585453bd460a43bc9616c4d46904692dce52fd2b25226459b644d254b50f18d5377a0640e5701)
(b 91
(k 0x89d851d1f7210bd89a2a8f9fee517eb09077290740d45a0c9440dca77a760a754a1c90a3ea32f68b01)
(b 100
(k 0x12f41ec2a30d189a03453fc18e129da4a72a3a6b113ab97a40479494634760e65bbc1c52b4053b5192b1b52f5ea2c9b)
(k 0x20e9b02d8d6d68724c6b1594863a72a0a9523a21e5b92a3e44d2b979fe5ac9b4bc54d455850525cae0ea3))))
(b 148
(b 181
(k 0x16114b51aab0756d3b4dd2b46cf309b5cd612de4e8fa5a516762c3138da5701)
(b 187
(k 0x1f7253fe8b133cc5165651aa64f97a0f73d524c9a5c1ca9a4a5092564a771b)
(k 0x14ba0c1d13046de73d3feb27b92a20e72c94ff2c2f746d1a1ca849eea343cf33dcbc4b47b83a1e9da2a84a364953d1498da4a95a7c9b27697ac2929ee26fb)))
(b 169
(b 100
(b 196
(k 0x89a7a711050e888c240d14a4913b0aaa7f889a822e9ca169c4819ea8c49d16879862d72728c8b7e92ebd0a1a4c6c49dfa95a36e7)
(k 0x8dc9d3d44c0db1b34c7b5ad1d2b5ad0336c2a64a8d9ce89854a27456d9ff3b))
(k 0x2a88ea35846b39c27b073f513398a3256c28d46d110599ed2a439265497a6881857a3faa4d12cc9546ad443d115197a73a3627a97a8ce725c8085d4be4a6daa51ac7))
(b 157
(k 0x1fac74dcb541cbd54cdb043aa47925d3e0fd6191692a7c4698e455092269ec153ea3b0a22020b513fa8e0e5ea4ea614b92c1d1d4551f4450940e6f2f)
(k 0x10126cf636db093a7e5efd11b4f8f67fa225ec7d0f080a3636e7))))))
(b 95
(b 187
(b 167
(k 0xb333d351355a8ba46cbc5aa7c4be92b8ab287a0e4bd9290b5c9796a348f68f93ee5)
(b 191
(k 0x12f604bf0b5509e64890751d3520e7b020d64fbc8a357ed711a5fab284851aa4b56493e20ebf2d4a33bea2eb1076468a9b9a673aa60f3519059f111137fa122d428d6a46d2ca944e0ee5)
(k 0x83bacd747cf339d1b34c4bd66083d155257759ae41cfb34cdb394ef39cf33ad6ac927d11)))
(b 160
(b 191
(k 0x64a237dac90a9d2fc751b4e50e5aca52ff0b5ac9a26d9de142a97297e0a383cb6225d06dbecd1a283460e40906b21467fc1dca565114b4ff394a13ed7e8d)
(k 0x28d493bcdb2d485394c912f84a0a20b2f41c9f235ca9496b3d))
(b 169
(b 203
(k 0x5d27c584ba939fab528adb04bd355a975925093e90c24df02ccf6c928cbaf7084cbdfa6d84fb3d3709f235462ecbcdf8984bcdadf27cd73360ee5044dbe5d23542929669a99ebf)
(k 0xbb612fcf7135235ee4f8e22e9cb2d2564945265f354449f37e2673a1eff))
(b 196
(b 157
(k 0x51af50589cb409746bdd354de263de061614693ea4c960e8487ea7d1382cf45651a8fa6a82a1281851adca92d49f89a22ff)
(k 0x2fc4f6128891a345112360e222b71665e96b25326260f69d1745862684a1f35484b0a35eed727c3fd6e16e7b345212a47113a46afdee88b7d05))
(k 0x222df46d29414cf1ee296f73fe6a8387bddd0341dca88a0a871be16b0772a5a9499e878cf8889eb7e0b53)))))
(b 91
(b 167
(b 157
(k 0x14707454ff44d1d5f52d0df549625196a5baf497a06cf)
(b 169
(k 0x25abd2fc236c751aa4df32cd129c4bd4690964b52dc40a0241e429ca5eb08256bd97a8ce74a68271)
(k 0xb0c4d014b50f1615fa432f12151c742c32d4e52589a062cca417b2f89a2a83a0211f26af682df)))
(b 161
(k 0x38afd034742d55229eef36d2f3f54643c655f92f27abf514854fd1d67c14d123683888a0ef35f9a246c41d0ea3495292f4cf89b5c97a0e9396a779a2df)
(b 173
(b 157
(k 0x3ec28e2654b5d055055337c2a52583a3ebd089a1ccacf054c960e9699e28c7f35d3f27e56051afe974d8f96eeb)
(b 117
(k 0x41bad054f4df1be759f6a29023acfb96a6a21f0535e7a711ae05b40a8dd66f93a534c733cdf54875a8d2721ecf0a363c6d0739e0a65)
(k 0x95bad3551d3b3ec7da265b9d6b533cdf0829c59e2d5f62e90a505be214a120c104a147d474511f51a429ba5a712dccf75bbc11b51b1d0f39e0a31df60a338d853d4ecb733dd6db)))
(b 113
(k 0xeb3ed051d63cb951b36ccf1456f9ae7599f25)
(k 0x4a4eb4150b13226fb37c49df66fafc7d8da6895279a0a7397f1d145839fa2e8b7a5b2f37ceb5eb9488a3a1465ec1d29344f34ecdb3fdd6739212a51d2fd91585f66f82f60ea93fdcb25)))))
(b 99
(b 154
(k 0x498cabd1ac424ef8da2668bb47916ab733cc912f5e98e3c99e2c96e648eaf7)
(b 160
(k 0x2f4a14949b29ca927c6891144d4642adcb54a4c9)
(b 148
(k 0x14741d110b597a12b72226896b010b526a1e42a3a9d9a23d88dc24ff4051d23b072f4830ff97a52a993f0f51bb4c904dafe5244d2f2a59e4f96a8397af7)
(k 0x44c17e519948527e025a820612a339d1d0e7228f6bf7686db3d09444855bc1525324f7))))
(b 187
(k 0x276f351d050513e5fa22cf2442059ef739cfb0c72d5466ba3673b24eb)
(b 171
(k 0x14135d3537c89c05293ed11089bece2b73ac12f137db244bcdf67992f7)
(k 0x1092d4d737cb7067bac5d7796a7d9af011056788135cfb414938a27d9d671519be040a8c9b809da5f9be652443b5468091b6f93e10f97a2683bddf6759c426e6a518519ecb57d9bec92ecf511))))))),
(b 112
(b 95
(b 196
(k 0x1123b82e7398c2fe06879baa5ab69d843043accdd5b17cf785a0c0de890ba6c36cfe5f9362f96c0dcde3f9a2879ce7b)
(b 180
(k 0x7597d96ef276659ec7742c9b048c860fb6e56859591ed5f3ad0b4ed4377a0c1de3f5f8fe2f8f61371cd66165b)
(k 0x37be4dd27e95a9e89a2ea38eb42d1768a241592dc2e6e81a7695ba428dde22e9b3bd0b09ccc5d65d9f65b3791742d131dda23dafc45d362f8fe0feeb2da763da16db11377946216f741a2e3bcf6c7)))
(b 102
(k 0x17e1e591dc3462e7c83dcad5726c5b87bec4f8fe2d816d1a5934c9f2f8ee4dbac36cd32f8f62d8e91eda25f82ca0c7739d3787c2c20e16778e62d9ee328fe0f2ef20c45cb67b43c653dcb2c7)
(b 109
(k 0x7b03f69a24713247343c810bf3e8f69d21483316879922ca023b9b63d891a1e8bb447b36c9e9b032a0c8521885c3c851c42aa1673cbcf69f)
(b 158
(k 0x21edb21e4ec2ca7031c953950e1e63bbc8ba1e4291a4e89e7b)
(b 165
(k 0x2630b37cd313c75a745d21410b01758f685a7c13d7e3d93e42827c5d1342da29b0df3bd2ba184498c9f17c7792a166998e99)
(k 0x28a4cc5c4ad0f2f97e4484f43d36eb10f4da763dcbcc931c34da24c8ee3f8e6378f64ea5e468b737))))))
(b 124
(b 162
(b 168
(k 0x9514347c5d2d92aa72144acde5294e8b0da06f9cd4c7b4aa4a94a5c991fc3d91a6490a4585ad167b324a1a5a92a34b63f83d9b52ea3)
(k 0x11e168fa8c9f1fc97232405112ec8b4b519255153263edf43c18d4e3d91a3f88d9cc4314c7f1ed3e4c8318deeb4fd4346d161ec9543d1b4b9431ed0f1fc3f8e29746d4713))
(b 152
(k 0x46c6d0b26450e0a978fe8984bcfe4b13e369f3e42362e91a26ad88b9ed6b445571fd139589bbfcf911a2d8d7571fe16234551c45727cdd2548544c791fe36a3)
(b 167
(k 0x8da64975dd633e48b04aa2c9742c4c45a5685a1e6e9a67b08b7ca168d89ec6e1ea3)
(k 0x3dbe4ff4bc12a8d51c2d1b1623da1e3f81bcaa953d47b4592e06f4aa2d1b1dc7b018c468b4a8ee975f81e6967b55c8b46d4713))))
(b 100
(b 152
(b 196
(k 0x4155f2b31456d5362a6d4b42c4ee2e2547b42d45879ac1ce1ea292ea5b9c414a539c2b1e50643c97294791fc43d2e3f9c4d61a30b43d371b)
(b 178
(k 0x9cb148343ce710fb0a5c44d8a51d5ced10f9ea72968769ac7f26d0543c831b)
(k 0x77d0d1f20c6b52c2660a7793717105a5a1e4daae76c8c39cf621eed414d6ab9df3b27632a2e889234ed760dda5a66a71b)))
(b 132
(b 180
(k 0x369515c8344c19677859062166d8d92ca320a97a366b08cb2d059d8951dc9785a462be5ea29ec2152f42d8a2e8e24c92f948254f6cb4bea6a2a369b)
(k 0x37c4b5393d6c28dc2c858f6b1832cf70b3ee724c842c2c991ee031710b80a4689a068a892c2dd2eb0a58d9a6368f6b19fe1ceff295453dc979c8c540d1f44dd32f))
(b 162
(k 0x3ed0b405394ed3f0bb3ae027494a4b8a4d86171f1624ba567d83ed861b9ec8565a622df2b4fd5758e271712a8d863272eb26cbb42c9911b2e95e739c44e55e738fa4a9ed96899470f)
(k 0x2032912ba8bd51b2364a8f70f25c0fb879ee86858809d2eb69a36a31396f939455d68183cac4cb1ed2d275573765e136c546c9da646b10b7693275aa645a8c62aa64ee5e3c946a29ee1ef7))))
(b 160
(b 102
(k 0x7697d3b4acf922c689fcef44c9b08b3f9a6778be688a1bbced44c9b16e1e57)
(b 132
(k 0x2544688ba028793ce94bc77318fe314e9254f55148ba2691b6d0109cabe1689a4697afcde9b)
(b 152
(k 0x25e6f1fc43c4b278fe09f1748d1144d0b47cde9b)
(b 162
(k 0x16e1e630e28fa6c8530c8b2c4991960f92d9c47344c5d5393a4293261906459574fcf9265534d9bc4a9327f)
(k 0xdeb11fc1bd2a87932f729c29e1602dd6d2a6f4dac67b91f2c48b9da1e0f958d3cc317d0f1de26bf)))))
(b 154
(b 132
(k 0x2725f98e3e89842e728098e2e8da9c18d7ea38632fc998b8f651cf744d6397a6c44cfb2d8d644d194551148cc63d842dde6354d458f84e52a631ed454f4998b896bdc953fe5e97)
(k 0x4ca3e979f6859f26f1fc2fcbb25e3e4c8255626f25a4aa5ca597bdc217174da6e588feaf92e216951c4851fc9d2949917e3d9329722e3eef))
(b 178
(b 76
(b 96
(k 0x7b57afcaf855e367396d49a791b1ac953a4b126c7b97b6d133d4256a629e6b5fc958d8ff739ea15e712547d0aaa6a7a749ad139bb44272f99ba36739eaef)
(k 0xf2db0db7c91a659ee898fe950cba7a640f9a796dde09d2dcfd7e3fa9cd10f553d7e7b98a979328d8952bd532ae3ca3f1b6d86dabc4b4b28ba5ec5092a55b68ca0252c6cc93d5a29b))
(k 0x5b5fc5c139579ea3f4ba7f1f1374b9ea7f32c39d2e4da6e4e5de5f9535d5eea3a7665c3c1de87a34b621e5b34d466588fb2d362330f584f539c2bd1b372552ed106d97e87b44f71fd2f2f))
(k 0x7a9bc43e7a92a629c84e2d92a106c397936bf27e4da3e87a5e296ff43c4f4b9462fb6c5daa6959ea7f9f612ef987bbc80a76699f6978a334d3677996d1)))))))⟩⟩,
⟨⟨(b 100
(b 116
(b 202
(b 180
(k 0x3b49d1c5eecb132478d67911eb33041445714c5f1589e8511e4c90a558d9354992aeca6092f4e4ed304e28b)
(k 0x6abbcb11c4578259c6026ca2245b2cc12420e2d5214998091288982f3065cadfa858d60c12fcad172f))
(k 0x32dde49a0b0b23647a568e9ee1ef0585a8e899df0f3cc424f74750b47845cae272f))
(b 126
(b 167
(k 0x11b02ca95013661644529434bfc6c8aa3688abe771f07113e3624c418f65585258ced5e88c3c3893b23c7b1c4f20968516185a1e7b579b32f)
(k 0x6cc5c22c9f091e4af1094eca2888f222c61444af46c7189aac0e30143a52d50e2869b28590d23657838c6e0292a221edb260cecf58f892c444961ad92ccc11c62eef))
(b 111
(k 0x11b2bdee419c2591ea579c2769ee358f27d1138da5e11b4793c7f6d9327ab6411d87bb4e14a5394055e404f73b4d922cef45c36d0125a26798d9ea71)
(b 81
(k 0x3540e2d1288fa89a1475454a515e388713447b2961ef7)
(k 0x314d136c851c44edb697a1635442db2851ec9d10a49a06d1628f7578e221ef753d17424af1c40e31745a2249b6c0a3019d8e2d18da0c0d11c6369d22cd68b842c5cf7116db628f72155e6f)))))
(b 94
(b 156
(b 190
(b 82
(k 0x89bd429dda70abcc513b45b9cd10909947973859194471c55ef70db57a12a59ce3c8a5dd509297217b9a30d)
(k 0x478e2f71f4c12dca79a21d97e7084ebb53d4bdb71b2254b0f7c5a6e89a3606765afc6523c712250e62a6c39cbf15a26438ce4497a0caa5225a2112e721c712ddb68b))
(k 0x1ef0d8fd2c8b1098f9173b39c7ba1a3ca1e6290e9d91673a2610f32bdcb72ace788cac1e4bf7b82fe564ebdd0f478f79da264583cbb422d0f112bdb60caf70ed0d1e45fa0da31b))
(b 116
(k 0x3f8af0f22484a3e3b53b47c8f7b9f289c2c13a87bdd0a479213dd0950414517112bd5613b36bdc8f4745f224b107145c4d332f2260af0f48e360717bac4ab4845f0e2588be9d22616d1)
(b 126
(b 196
(k 0x6dc3c3ddfa84a3f0d03893af7435b71b0c97b96e178e23797e792760b68f17e2626db65ba1c4250a1f23f1f27b21dee09b7b9bc850bc876da26af)
(k 0x1eeabd84df1b0db7ac7c2be764ec7947a56238fe45c3c4ed4f378fe8d9ea87c2c9d94f4ed09354db37a2624a439047947c5c5f))
(b 196
(k 0x37ced0911b3c91673a1adb2bd1310a434e72bd3a3988523cf245bdc2bd1e468f22766dc6c790f97b8e2af37afc04b6da750d8da2e43a2687885a127144ce743d5ed1)
(b 184
(k 0x29c0f68353a228794a4d93a8f3245f22c4fe36a7a126d86dc6d3b1e57e6f14b3c8de45a764182251ac505b2254e389e636d1)
(k 0x1fe36db53c46d070f22c4182fd5f4f4dcde90a363c8be3f8db1e53b3dcc50be47c6e1e1e50f4849d21c1c66e84a2a9caae909bda30b))))))
(b 88
(b 184
(k 0xf6a730c8b4244eb6c16d4e46936172a72949b37afc1d9063d91a6195ed10779b66f9f888a94c9404710bf7793ad98f8648de9b13a991e41f61aa54796ecb)
(b 178
(k 0xbd2262648f26ce92c47b0fa8996ea5659a31f4143de0a3d865a962607b2591ecb3b67668cbcdb)
(b 156
(k 0x4ed2b44d0926c5c9368925247b6d05037a3c7120d721bd4e4e8115ee6f4148d20d36bf11e4e9564d94e7b0ab4d9160597ba6c8f6584eb0c8b2acc93287bae4f2a5)
(k 0x14a9b4153b29c13b559130179a2695af43655b52c712dd3b8f9165ea36cb))))
(b 156
k0
(b 82
(b 126
(b 184
(k 0x4daae372e55eb78f26f22d0f30ce72223c9165590a46a527a9863b4c93652909c9f63e8896679a1f0d4d9ce4f0f2419b29490d20d4f365ea3884cc3cb32fca5425ce8f)
(k 0x2c48f26d054ed2f11f4bc9d37abd0f1eeafa9e9fb9cf5))
(b 161
(k 0x137479ce86a044fd0f2da949b10f478fe9d9a32f14f579b6274793165e688f9355093466e739bc1a2a73c8d5739624d8435a287a9c9d62836a6ca70b64193a3c8e28f2155f17)
(k 0x14e7f23c8326c26cf988a9e6f3450509b649b22268926cd913cbf1f64a7395e38c5c26dee8b9b28993a8e9a28497f2f)))
(b 116
(k 0xef344711623f9a29919caf234ab1ee659a2979f28f)
(k 0x7f4e8e2b117ea7234979f28f07147827c952f5f9329b29e4444d9ee9dabd4f364f58f9ce7ca5e16ce747b2c0b74f53a5e4d82fe369b1fcc36d89bdeda22fd174bc794ec97b6d093451eed))))))),
(b 160
(b 91
(b 102
(b 187
(k 0x4854b43544f73bd1112577c2cdd1166ec0d371ba92890c554a85890964dd5bea267c1c53e5a9fa4a9da5285a7b0f)
(b 167
(k 0xa3a57254e53d4b52144d3b4a4a5a5a9ea2a94c2c52d06a6aa694a771f28295a7690a5b0f)
(b 175
(k 0x25b074a53d14394a7b13545212fd1f12d5fa42e5045afcd1a19a73b)
(b 174
(k 0xb0a5289cad4b111b0c2c71a3292ceccf)
(k 0x1195343962a9497b255442fe16aca1e52d39494855ad1123287d65de9e8ef4653747dca27b434a53738e2701121496b254d7d46427383bea5b597799e4552544559465217295d5362707)))))
(b 130
(k 0x2067194a2dafcdb08abdd3d2fd7a339b6a92dca7)
(b 116
(k 0x20285334bf43d0342c4293a878da4597eef11552e0e509de5a94a1266d85a06d1)
(b 193
(k 0x196b5334b30858593a87bbc42966249b63f8ce4593a5abdc8590e359164993652b4418d3650926588b544d0f42cef3dd2abf)
(k 0xb6b519ca6a0abf22c2cd6a49916d11075a8e24297e979b6888db2d4bf809a24ece53460737)))))
(b 99
(b 100
(k 0x1a6f7474db174d112aef22c6b2f48e88e898fe2245f2f56aa3)
(b 181
(k 0xc320a4db45373dd134749312943877ca5454a8735ead4cf12d89a8a909de7ba3a1a5363756aa3)
(b 73
(k 0x26cf710ebf34cd12dcef29c719363fa8c44d3616d6a779a24599e4147f2d54624af5414954dcef3dd0742e3b6b0bf2a536619165b94e254f55a9a217f0526d252d54759)
(k 0x967f1bc83344bd0952fdee6d9a25ea4ca7))))
(b 115
(b 181
(k 0x136ef334494ce52b0cb50936796a0ef529c5252d50ea922cb3)
(b 100
(k 0x1013bc95a2a52712d4cb2cc8b1015e92a1df0f9494a85)
(b 73
(k 0x26ca930c1fd36db152b509b449164bd2543a3abf)
(k 0x1665fa545eaa48b21441d7e949de7ba029b0cf5386f1fce50fd365e890a02cf3d5294991f26d033dd072cd2132c4dbbd0f0b6419ea678e34da1ebf2bd1cb5))))
(b 187
(b 103
(k 0xb6bf214cd344ef107a29de90a8c20a552a47f519a40baa320c8b5499a68c440da42b0e8a14b83d150f519169f)
(k 0xcd2a4a89babf20a87a0ea31ca6d90a5a836d454747cdd519a4d110b51af28a96a6899a515bb1110a6596a6882a8bab5519869f))
(b 75
(k 0xa3152529a25e966090a569a879de5751d1c82a5a689669ed642273d514e5519ea2cda2174954b5de9f)
(k 0x2d4c306e95e0a3aa8ccd32cf72fc17f2928d365a8f209b249e4854facc2153e539465a9023883be529f51cbf154e5444dd4a87aa7c8b26d290e5406328aa1e858a0c55297ba967a5d))))))
(b 157
(b 91
(b 130
(k 0x38ca322a4193e1019399d3d3bd7aa92dca7)
(k 0x83cdcbd1534a97a2073797ad49f16a548fe4b853bbd3d2fd0534546658954646d36c6fa98a734cbd4bc779ff1f0ff5b94e5196ad1142529625392e659be6f0b))
(b 115
(k 0x1032d55331d0b20e1172f5fa169501c6228720d5261916bd080c449b24d525f90a4a8f6cf)
(k 0x9bc2c6d41485946639df1d1034de5e8994644616ff21682a428191340d159698e2e9ee19f0322aa893e5a8d3070bfa98d28fa6e4fc2e3a41ccf3bd1127d032d43799e4fc2dfe95)))
(b 132
k0
(b 175
(b 152
(k 0x7159c6d0b2fca52544bd3a51827d1aa913e97a75ba37b3d03)
(k 0x2368b469fec72750b276859c693a0e8f93f1d21eb54bc22c7a1ec8b5d84aacd1311b45a3e41a5f3b374bd39d1a206bb28c255468197a4d8de8d0bd818f637a759ebf))
(b 181
(k 0x43cc301fd76a92764e87bbc3f986528ba4692e2ec712549d23552db1fe2171d5290e7187f4e98e23a9f29c53a3b0f44cdd10b43d4ec738d1aa3)
(k 0x25ebd4293ef7025cbaa527442a3410d0a9f7baa426d764e8de818972f50321cd31bc9b46afca704aaa4bf9a8da46c2365d53a6a7fc3cdb41d1a4293a21e5bbdd3ea3))))))⟩,
⟨(b 116
(b 178
(b 115
(k 0xc1414f749446a22339e23c8658ad3e5f0ae468854f926e90444c6cb159de338992a479259a2890ae388962f8c2559023a8ce3790e4490a4c9e21bd3eb1)
(k 0x1255f9629924e8ebdd013b5030a35497e78a34113213185f165467497e2d92240b041fd12749262d893c047f3a596778ce0768724c5b1fd62ab))
(b 162
(k 0xbf07264e1374c14dd2b34440656a1a6e6083c93ebb08d51b060eeb)
(b 170
(b 196
(k 0x8d559cc9128c7f0374e6931fd564f952518f270a245b0f712d3e5191a2adba3f9a2e9182518ea5791abf10a4c8ea24c735d839a7d56688feb1)
(k 0x12b344449ee55983073a4958893a64a948819ccc11fe3a103398c6672fccb3764f47))
(k 0x7bc4d0d1a4af24cd13c5373e42460688926519a260c1c2035755bac899ee60a460bb91a652f7c9a213ebb3042c5565d982992248d83882c848d0aa10d1ba7cf282aecc12fdd64b))))
(b 126
(b 196
(b 109
(k 0x10e4fa223cbdc14a7b24dee829321faac8d13ee1)
(k 0x4dce93c42949f5dbdce107b4793252874bf52b4f9c30d05dbdd728b852c35294de16709d6870fd6aa1a789ee549c20fe89085a3e72959ed0755885bdcab3252b3f43f1fa759127f23d4ae7))
(b 100
(k 0x3adeebb0eb5d91a1d65945d4a4088541c5d94b173a442d76eb3cc341e5473e8e21c27bdc4990f785a4a8b9d66d3c4e955bd40f3273e9e21d6851b47941c99559c2af)
(b 92
(k 0x1ea3dbe5114dd01434a536d134fcfd1c239c8d21c7394a7b93c2c7790e5c8f63c88739c7b5d9ea20af51347797299b9d5717)
(b 84
(k 0xe72ed12869ee992c4f13a4e124c096897aa1a27882a25ce3d9b6ab10d839d69f85cc1c7b3bc44616eb439533ad0551dcea5)
(k 0x7594b0d224a924c14b458386ac1d053de16709e289a1c1c27bcadf210d3daecf18b89cabcf5434e7858a50869cd56529e42961691a5677a1c246a57b9c277a568b9fa6dabe7e6f)))))
(b 161
(b 81
(k 0x42c42d92868fa8aa15251b4650455f91a2c50a4f936d51d4f71a242c42dc23da14e727f15539ee202854f972bb02c9f4be27e6f4b47f25e3d9725dbc5124d83eabcd512f858f677a0f0d3ad3ea5)
(b 91
(k 0x3bcd5094a52fcf13842e462708ce3d94a222d577a1cc11de60a5e789a2189c23397ea30ce5f94aaf)
(b 76
(k 0x1f53648aec5f9dea5078aed4e1075fae4ef2254a87304157859f23f9de4352b9c2fd1e11d369e28586c9f528ea778ceaf)
(k 0x86a53bc21ac12f9de3a90a70a8cd14dc294be3d852cbe16779a2e713eaf))))
(b 109
k0
(b 102
(k 0x1f4994352f3450302f95512c92fc11d7797cb2228ce5f898a1a3fbbd926eb043bd5281a5e6e9a2e9)
(k 0xb91fc9b1cc9f374bf03ad72333f9a2e70895c84062264b54eb414a5106e926d039f956156b942c9b97a1c20239cfc7f3449f24daa5c855aec6d225d279)))))),
(b 119
(k 0x10b2947b475013bcf940c346170731c1128b4f94a5a98e50af41f2835c8895498e4996a4db3c4254a78a06a69fe92a2a48d27153294552525292b460210a45a64a9294912b43f50b4f9e2d18e98ee7)
(b 103
(b 89
(b 158
(k 0x1498ee144b549ba9944fa2281a8e53986092ad2e485244cb22cdf3d2120dead32c8b2f50a2d9a94848b2f4cb2488b48837916ad3c95355)
(k 0x1fe713796a79244a922c41d0b3793e4598e54a060de912a50e13e3ddcd7522e83a075551d3d3cca44bda6379debd))
(b 149
(k 0x88b9f0b1d3fc3790e4f8ba40c911c5116297b3d081d2e529c9fe909ce5e881b153e48e1355)
(b 169
(k 0x22a9918596a2a48cc54a47b9eac29b8a11c4914a47baa974244bdaab8454a523896eb097a9f)
(k 0x6d07b2e8f2a1214e1123819154f622788f6614a92847b594ba2a4a14f8819c5c27507b83a064397a96a221474cd56121474cd5511708314daa11e53f21))))
(b 183
(b 89
(b 55
(k 0x54db4ff56561129b6ac2cb40c08552790f27f9de8ba5265a13550c0cdeaa9eab294bec739fe7791617aff4dccf4cd52147819a692a2277a2ea93cdc45ea7ab2a2e94adb21)
(b 87
(k 0xa756523117b2bc49934429e7e979a27b40caa9ce2ea0eb097a9f)
(k 0x29d0740d5321cbd34422f739ca0683aca8eca44455268a5aacb9c88a066797b3d1863c95a0f2d344652819a2216d1444a940c8b73856cb51140d9e65)))
(b 169
(k 0x5553d5647b1475b9329497a5091aac9cd8d33d2312f69d8454a5289a5e5ea069f)
(k 0x424f246aa4c9154426c23ca4a6398a9ca64a103da9d8a568589c5224f8cb5098e222c7171a3a464facaa9873c5d5388c055275065588e23c8f61554263853e171d31d1140d3321)))
(b 191
(b 158
(k 0x284d93fca931cb71f2bf2ba2aa7e688ca1c84faa4eb011018ea5a7fa128587cc7493c2cff4254e49d013fda20def949cd115d54a026897e6522e7ca5e5f9162289)
(b 130
(k 0x14f4bd3738cef44c1133d88a2685844c2d494fd4e91992f9)
(k 0x75134fd4243fcca89216d9484ef11790a0222eff4050b4498e790892ddfabd44cf92462027514b7f9de898b9b289853b5c26479ab95b174be1729)))
(b 87
(b 215
(b 89
(k 0x9bd1c9f48cf154c6b09195e022b5e2908f612383a4f012453ee70f18ea4248b3c8593e9d9ae67a5e7ca26a3a467883ca7c574860729)
(k 0x106c590a025e962991c485872b71e4a932485922819fe848e25496ed9))
(k 0xf64493f1d1e24d9624f952352526ca3a5b8d1485034bd2d1cea3c5d133d))
k0)))))⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker1 : ((((ClosedState 279 (0x2040004300000000000000000000000000000000, 0x493ffa082010000000000000000000000000000) ∧
ClosedState 279 (0x80204000410a000000000000000000000000000000, 0xaa3ffa080000000000000000000000000000000)) ∧
(ClosedState 279 (0x40004300010000000000000000000000000000, 0x12493ffa082000000000000000000000000000000) ∧
ClosedState 279 (0x2048004100080000000000000000000000000000, 0x20083ffa282000000000000000000000000000000))) ∧
((ClosedState 279 (0x448004100080000000000000000000000000000, 0x2083ffa282000000000000000000000000000000) ∧
ClosedState 279 (0x80060004102000000000000000000000000000000, 0x883ffa080008008000000000000000000000000)) ∧
(ClosedState 279 (0x840004102000000000000000000000000000000, 0x2082493ffa080000000000000000000000000000000) ∧
ClosedState 279 (0x2000000048004500200000000000000000000000000000, 0x83ffa282080080000000000000000000000000)))) ∧
(((ClosedState 279 (0x48004100000000000000000000000000000000, 0x93ffa692090000000000000000000000000000) ∧
ClosedState 279 (0x40004102000000000000000000000000000000, 0x2aa3ffa280000000000000000000000000000000)) ∧
(ClosedState 279 (0x2000048004500200000000000000000000000000000, 0x2000000083ffa282080000000000000000000000000000) ∧
ClosedState 279 (0x20050004300000000000000000000000000000000, 0x83ffa082000000000000000000000000000000))) ∧
((ClosedState 279 (0x880040004302000000000000000000000000000000, 0x2aa3ffa080000000000000000000000000000000) ∧
ClosedState 279 (0x2000204000410a000000000000000000000000000000, 0x800aa3ffa080000000000000000000000000000000)) ∧
(ClosedState 279 (0x850004102010000000000000000000000000000, 0x483ffa080000000000000000000000000000000) ∧
ClosedState 279 (0x48004100080000000000000000000000000000, 0x82493ffa682000000000000000000000000000000))))) :=
⟨⟨⟨⟨(b 115
(b 100
(b 126
(b 160
(b 82
(k 0x7aaaced16f9c91394a8a7abdcc136423a7d898475ef8b9f9628b88ed369e4565f0d)
(b 162
(k 0x38c04c10ab83c34d9)
(k 0x10e5ececf513f53539a7a7676a262b113809ee2145f869ea82a0e8b105449d280a1a09e831f48917c872f4739d8a7a7f0b405074cca61b45e956e91ea891575ea1a5f29626d3)))
(b 184
(k 0x26aad011c5291f4c13b4d9085419626c8214a27d364ed8e8f2366024ec794b48d446570d)
(b 176
(k 0x1a62b22d2b16f69916a7a4f2314cef1110b9de29a1aa780ae4f3f4cd4b55c2f50a368fe5794def0b)
(b 196
(k 0x1f55e5ebdc8b3c50526c1edee1ee568e9624dc34385f6214e91f4a91fc911b4a57b9b20f2f74acabba61b0b0e94f52b86822d565f0858ebdc2731d7b9c57afd)
(k 0x1ec4f61a8a9f6828305167baf50d7ececf510d3e9faa4a5a809da436227a82f6023e8f2528acb10da428fa3f8f24b26c95a9ebf9ea164713c9edef0b)))))
(b 116
(b 90
(k 0x44d2310a289de389254151291c9ce941c454e22ae7140d074acbe2188ebb50544889ce51f305d2eb0e2428569f87e9c64e11db5c0c38a3afd115074ad1210a3891f570fdabc9dd32f)
(b 162
(k 0x1d235c7cb108349e033b34c5310c7320e8087395a8621a7689962eb)
(k 0xfd24eab8d61ad1f514eb1c5078090323e93c2d1144dd2552c434d0a44886488e610a7158c8444dd69d8e90ad0751dfa0e27318c5f6982b3a5132c61679)))
(b 146
(b 81
(k 0x7ac553d494a54044bd6e92a02e9036e5f2948ce290bdc4a874adce11c49594b54ed22a428be468da3b6024a8857494b0d)
(b 90
(k 0xb71d643957979a28bca430452469563e9da2462ea146b26ca30d0e951ca2f5)
(b 162
(k 0x20d0f4b254af13c41e2a809d223e831ee1a89bac21d0628828c34873d94b17)
(k 0x46906298f6c310d37a4444e768b8f6730a2428f61db0d36c841b30111a95214afa2855c14c1385257a827a146f054ed245111cc1134293eae9994413cbe749b64aa361a55))))
(b 161
(b 179
(k 0x6da3c55d4a8ba0245a06588aba447d215b6779bd0705142883c84ef4cd2f8e9a245e0210b0b45db68314a42885c9c7b4552f4ed2d22db6839de79)
(k 0x1ee8accc550eb5be2a368ea429e50522a0faf741475154a52148ebbc8b3788b41c289363da971707b2a8866dc2c52bbd061e259594a50b226906838fb151b681a2683a4252bdcf2c5))
(k 0x9521c7313d211b4551e48b19d82a564a9b280b1442cab74a3a428f30d)))))
(b 160
(b 116
(b 110
(k 0x4ad269096c4b4ec6b20eef3b4cb1269d8de8b)
(k 0x9da1c57254932651112322d45234ef54845cec7f21c8f1e4ef55838a1c9957c042025754a3a484cb22c990b677916ab8aa243e8aea39164691322c7902b459de80a3556e9))
(b 126
(b 94
(k 0x10b7babca51e47f0f72bc831c4871e4de2fcfd1341c17da6a5a772f15e246a544caf4dd47404e94152f6987babe76e3)
(b 110
(k 0x42d2f21c4352205d528f3133d9fcaf0869ee26e3)
(k 0x57a440a6a55b906448d6859de872ac44ca513c8b03dbde2687224ab7187b1111edee82a2a993b4e92348939c1ceed3da22558f243a94de07b7ba1a992ad013a4db39cfeb9)))
(b 146
(b 92
(k 0x7b9528a94b233a5014141560a0e986a1cc5548f24a9eb1111338d3f5394a97a3e7b1017ba0a869525fabc14ec50a76292b0d1890e2795e1d2b94163e448e68d)
(b 104
(k 0x57c15153dc86a02749ee49cfca944c0ce8d838f7414871e4e920a7aa1a7b23626e3)
(k 0x82abc4c92a549128717ca511f4c916234af2ac4f36d2f2950e15705304712bcdeb909199c7e88a7e3d91a5784bc6f2122ca5378f22bc7b4ad2314c874ec7ba1a82a26671e5c693)))
(b 156
(b 82
(k 0x101121959f28084855e711fe268e9daf7234fb4249d9f2899db051239ea869fa5e2223fd2d132363e9b82368a909fe570d)
(k 0x444445ee8991a1fc8d5161a60a4d3b28ead8f2b5a76828963dd05434ae46a2c4789da0c8b3a4a52b886a34ed41c48dee74c4d054384860e88bdce9364c13b45297e74a029595e58c34deb9))
(b 161
(b 109
(k 0x24c1ed151c5264554e828d6589726f0b96d9ee2d84be6715414f68f)
(k 0x1bc266a78286daa420cf647a5ea58ab9d1d2c41e4f6589221ed4a6891e4695282b142fc7922d0b5392122c7909f8acde978f23f9ed4a5491b0d))
(k 0x8302d9be16a74ac7312c1587e3fa4c8b132278ae20a893a4de97ae4d1))))))
(b 94
(b 196
(b 126
(k 0x47bf4793c537111859e291a0e871ec74847a6d0e3d874c44652e8f20fa5ba1c4f5fa859d27da0a5d1e30941d4b0d105449e2859f2839ee4caf43e83d8ecdb0f2369b6f737a0e5b8e24397aaf)
(b 116
(k 0xaa08e2f9131339d16ab03896d21859fa8990a22313459f2b1)
(b 146
(k 0x11ea2bf47d9fb213dd0734442cfd1ccde3f4af3dd132da0e2f9a2bf10d7191e689e47182ea94be9188e254de3c91a8b)
(b 156
(k 0x11f3da56f7424fb3b48b1297bc4c7b9b69ba9e688f289916b58515d31f424d195c34223534352a1ed5e4698a1ef13434f2fd)
(k 0xde8f8fcd110d379a258857a1a6f909ce1ecaa10b869fa839f26f344e75f87b2351617ef70f71c4de3fa1a32ac525224a52dcf2ed)))))
(b 184
(b 146
(k 0x7eb151f0c5bf4f69da3e299b66f0af39a425f96f3c9968f21c1e4a580a0a5491a4a95e5fa42d1)
(k 0x344053a367e5b479163e55722c0acc985a967e9ce9d9173f37883abca720d3b68bb43b69e9bade1e51e83a2243b2d1f))
(b 178
(b 116
(k 0x1473c4ab154cb48c8d444b7264af)
(b 126
(k 0x53d5e6f1fc87)
(k 0x1d2d119c5f1fc41915474672fd0d484de2f8a51bc891ecbf17e7e454b141ca929d2768bb4027bbcfd3717cce6d837a0a6707cf555caf484798f832aa48d1e4ed2251f2bcbf485a2d3)))
(b 156
(b 146
(k 0x36d1f2fdeb0d3b428b0d429365786741e8ef714a29489a3a3f05)
(k 0x14a7f21c84a0a4a8ed1fccb1bdee7a8295863fd2e1a7b0ce7b8dea58f76285fc34f72948952c8d4a8329b437afc892950e9b029438f286a0a238105ea4aaac893797a8b))
(k 0x14b9fbe54f1fc8355d1134c44af4d147c53cce5e9163f94a0ce2ba4237b4da307)))))
(b 88
(b 190
(b 116
(k 0x89559ad2b2648b3dc952bd1d)
(b 126
(k 0x9b839b67f113164715c82fcfa428f70d07d5f8f65283d86cdba5886f74d96e44b8c3dca95c866859121f4f619cd34d8d68f)
(b 156
(b 98
(b 54
(k 0x8a6749cdb07c3f)
(b 210
(k 0x7bd15b6674ad2140c3de42a508f8de55214819961a1b4308ce652e4477bafc89)
(k 0x1b6672667b424a5484471bc8b0950883dcce1122cca37afc891b6a2a561fcf68288b5291223e82c34ed44c368fa42bdd7e29)))
(k 0x4294a8b30c891ee418869e5214154e7691a7b04347912898a720d4a45846c35053dced2557e0717bc4ced23505364953dae4db))
(k 0x97ae479478fe1b633a6ca737bb51f34425e6d1278090d2b2946736d1e2670126c22536899b63d99c8b8f87b404db295a2d3))))
(b 156
k0
(b 178
(b 116
(k 0x444ab0234993599c7932e4e9797c2ad1a479224ca249515cf109933ac4af)
(b 126
(k 0x2650714c49d4a8f2a44f17c2e6224c9373f1bc7b8fa699524c8de1f46f0de9b47cbcaf)
(b 146
(k 0x3db0c10d872736c1bc7b61cbc6708d5a4ceab8862d83e378f290c7c319864a93252952908ced1)
(k 0xfea71253a5de3f8a71f4bc5f05b53826efe6f1ed279f8ce6da0e3f9376884da3c7f2a4c936cb13465eed))))
(b 146
(k 0xef368f71f294db08d6d912828be3694a2b8731e4cb414f68f16e52831c04a5224831cc430c61292b0948e38822468fa949ed4ed1)
(k 0x23eef0fc5f041a3d724d9167789da9d2f2c4c322cde415a2ed1369792b2649b3bd3b2a4d947916cb)))))
(b 156
k0
(b 82
(b 126
(b 184
(k 0x9f8448faa54acaf738e214b0d58853c6d27c3536619bc60886a4a82cad3d24a8aa0a9db9d56418445223eb9c6d528e26c9368f)
(k 0xe720c1ea73aaebe8f3e46f2bcb126c4794a4c91248a8a94962579869b9372f))
(b 146
(b 184
(k 0xaf09557a0a768e23ca3c7e8de80a1aa7a0a0e6631c41958a4a9548d0562a9e51e1c2fd40421a7942bb476a1a5792b0568a9c4351e80a3e5f92a9b)
(k 0xaa2d8f28f13c4717cd101a22b3c89e4ea719c3d4ce90a66938869b))
(k 0x5541a3c911fca526c26ea753df26f21a589372f0272d1429e48323d05539225894a4d8e72bcc31f2a7adeab81558b711e41e4e65fbc50d20e7ea73448b2c4df17)))
(b 116
(k 0x790671c4ae4cac483244af)
(b 126
(k 0xa7a6c914bc8d294e710d9794a4da3c7f)
(b 161
(k 0x4beaa80a3ca52248d1fc1153ccdcafa78ef23c2b19cbf434af9fa9cb10bf5798a18adb338fe9b)
(k 0x3bdd25792a15a6cc30c936879448bea7016e0f4f53a5e529b627ebf36c4f14f8f9126d99d36d3344b1))))))))))
(b 155
(b 161
(k 0x1ecbf3148b90b235b653a3a4b97e8f1b662cbc41a7cbd047a1e2e4f97a7c85fc5d039781c62e6f4bcb127cbd09f6d97e4b97a8311e4fa9e1685)
(b 146
(k 0x9724c9f3bc26cca5483ed7e7b40d014693e82c5c0cb459092f1e536829524f97a6583c97f4532c954151b0b)
(k 0xb104abe52646afc430f79fa469393e12b9dbf42c4de4b91b0b0f74b93e7b979b6cb45d43)))
(b 123
(b 161
(b 100
(k 0x759350345ca741cef08681a0e77a0c1756222a5a2a8ea4294a79)
(b 76
(k 0xf7173e4b1294db40d0719c1ed265294e699b658bacef0591b63a21a7297847bdd15234876d8595283ca6d630b)
(k 0x266f73d8ce0f69329cb175b8c46936979d607923a5f0b52d3b38d033bceb438175627947526d10f7188f7414418c4f6529268f)))
(b 100
k0
(b 156
(k 0xf31312b36a268ea0a52a6ca923425ea51f5ee389565ba4cb14044060a338caa28f2202529946f2c44e47b899e505515eeeb)
(k 0x434a50ef468e255a5e908fa0db3e90a55256369948991a7595268a5ea58681be7249aac83234b78281e53688ac29cc2c9311347a229f8f227badeed3))))
(b 107
(b 175
(b 91
(k 0x852fd01085af4e343a5c32e5e4c89e7b)
(b 181
(k 0xa50935fa02e3126cb2c49f01551eeb5faf40c68727e461ec8739e5e97)
(b 201
(k 0x11e4f972d31d6e339c8b926a789e0268bcf627c4c631bd3e71b2c3bce208f979d7495fa024c8873752ebd)
(k 0xf751d07294d312f4852e5fd54699c7011a6978bf24dc64f824cdebf10cdd404b127cef5e89727d974d))))
(b 167
(b 126
(k 0x12e7b97a7e4d9bc37a16065859be5e88a4c3d853ce4b9264db2c52f3789e5ebac0f6794e6161e4a525c6d06d0a6267b9785be727b1b5d69f)
(k 0x23f0b24c3790f2f27c42e4e908de4d83cc4c9b11d111965ed30e24b8d60da7925d36485267c889a1c7c91f4ce267b2c49375b8c25e3298c794ba167c9d60e6950854991e633d57ebd))
(k 0x8f2f5352149309ac3646e327d1504be2f0d3e4e7404db37935454854053ecb)))
(b 103
(b 167
(b 126
(k 0x48c216859fa667cbad1136c8e889bc47b438ba10f134cd3b75b8c1b4fa4186543986429624bcbc42cfa2ca223ca0e9f)
(k 0x42c93216888ca3cb4ceb2a43e8aa0a46319526549111547975b8c9f0f14b479175c64b89e8583c64745154eb1d7211d72d2165d454de05d3cadd3eed))
(k 0x49c35494f4c909371b2d0127c29dc61969f23e2e24c8f40c9f979922129ca429f9bc9f45616ed))
k0))))),
(b 100
(b 176
(b 103
(k 0x91a2c7b0ff0b4d422d46571acdf0d14da566b87b859be8313645c0c1fccb85a9645849ed733456de90cbc1fc7b2eca32a4ca1ed2a4283da6c8d32cdf49ca922cb345)
(b 169
(k 0x10191a9ea3a5f390b4aad6f3d9d2808e94068b2713d8083fce55d514c3244f73315f55a8e9996321)
(k 0xcf45a431d3a4df2c4eb0a29085542cbb3d83db5d0151ccf26523be9345150a9c8be445394d54149dd2909320fe5907f5596f41254990d6bb2bcf679)))
(b 196
(b 158
(k 0x14a6b4acfd31c3742cd136ccf32c1b8aa559467b)
(b 207
(k 0x4862a75c7d2b2de8f93988a5ab8a5690bf4e936c7e94a359364599e3c9d3030f6519f65799a4e4cd42852a6cb11f4bd308519dc831f552152db3a4b11fe7b2dcf30b)
(b 189
k0
(b 228
(k 0x7dbf50325a8189ccf5474ace946627574544651d7e8df26c8b33cfb03c9fc8e529167b89a473307d8e9d610aa522cfd4ed2b2728aa567b899becb0a4ce5713a53589a0691a3a0f6598aa82ff)
(b 221
(k 0x40d2d49c8981ed2b139ca06748328fb393a5522268198ca54581b8f70b4451940cf357454156e9574fe6199a8ea2a136790f27f44ca922d4a27b0b44d1526a8eb35f7330a58a8a51ee72549d2cb)
(k 0x42d1549c8b1e4e9))))))
(b 171
(k 0x44d0ea524689c74bb3a45254a74c2cdb4ac25a95d16168ea426dbac3a6264695244e6a578f616f7d909371f)
(b 201
(b 126
(k 0x2acd707bbfa9e68c2d2b39cdf3f455a467e9be20a529767b2c61727)
(b 216
(k 0xb2319572142c134d632845c744355906a91ec24e7b859a280b7c428f6378ee908f2399d6156eb4588713)
(k 0x99b6d134fca2a1655a6690c9c44cdb3c91390a664594f485135bdd62147b44c8b8f9bc2a6166ba7e4cd03484e7939a23450b1ed218fa0c82a266f893bf4df9082faad16bd)))
(b 161
(k 0x11d48c909d71331d0b40c2074591a42db0bda2a5a8e835d1e4231d1699842ac59727)
(k 0x74c2d2b51d13133858a322e564d996a2bac1bf57749573a6661d333a28a531c7b90c7c29556749be2f9628e98f27))))))
(b 188
(b 103
(b 90
(k 0x18f3913c7f21c898f66f1276fa47070572c90e7486e66865104ff2f)
(b 171
(k 0x1ecab2bd3515e9ca6a749652107b4382bd27399784dd15d6445695661671)
(b 189
(k 0x6fc1c4a979978a47b4e410ea997aa65928e75a8263a76a986b28d531fc8726c7b979c519)
(b 81
(k 0x6f9bc571fcbd1ac830af85a1c41c76619ec3352a3195e4e4a38dee9454af4b47f30d3538a4c2be0e41813d0f23718749bc7b0fe5e9b)
(k 0xc31c49b20cab9d20c3889bf57b482ca8ca920c954ce723f885a5e3797ac30929508741926a9a2954498f6419462c830a1c7b214309bd36bf)))))
(b 81
(b 110
(k 0x12f21c7b14419e56eb26c74aa70b07b2b926858de1bc7b44e5edf)
(k 0xa71d651d0b17688a72df53a5ee930cb72bc2166357986db2f44a916439261c68733c7f95e6f4bc934d97a90afc097b7dc6ab42cbf4d92642d571bd1320c85bfc679bf0706f6fb8d4e7b))
(b 202
(k 0x31cbf4848aaf4505be186bd5495657a27392269095241bfc5bd1661e4299858c84e91ecfe7f9872f156749866d99e5e8fe518a7164632bc8730cb72ecf6e3)
(b 70
(b 117
(k 0xab31c2273910ae349d563595293234912647b20c38dbe2da16578ca45922a71be4194b97922b7a06939a256d2321ccf51d2f3adc69b)
(k 0x4d4539524a90e5e9161a48b5596e48ba4af32661b6c2bd3620d5738d4e45a5e7b0ce5e926979fe57916c7))
(b 59
(b 235
(k 0xbb35c9921d233accf36cbf404c7162759052bd8e4c84a9bcaf5fc442c622ff)
(b 246
(k 0x3ac33057a8d8e4d97f0b4d44da1678a429a95e9304a9565e0cf472be16909ec0fabf2aca94d885955014b5215395e5e88524c9112a49922671fd62df)
(k 0x10ea340451a5e41b1ce32f49b1364195e51afc3397e9794655897a1d5e7b)))
(k 0xd71ec6f1c6eb22cc704dafe6a9098ecf1268898e379328095edf0a7439be8087326c8333d2f2f4a35f83ea4c8328caf63871a9d2f2bc8735cc70fa97a16639ae578dcf767))))))
(b 199
(b 124
(b 182
(k 0xf937a7f3944527266d30458dd275fa663f9ff2f0bf499529996251834a5491266d2e3)
(k 0x27ae30909a5472f0a94865e8cc0cdb37c498f69f946458a324c7f1ec8b97a0655d1d4be56f92427ca028887c9c77f4452f34e0b27))
(b 148
(b 110
(k 0x4b53b2ac9dc0d2b37d271271fa3a43a570724e8ea8e10ea55865e9d9f713)
(k 0x8198c950bf45aa4df234911c683a466fa221646f51d6b41e26a724281a769f9c67fa2293a4614b4b474fb83883c74fb4be26a3))
(b 196
(b 94
(k 0xcaab2f4854acaf0625192a7b1e4b71f6b10d22891620932488f215201b0a55484911e4e244c911fca322d2d32a9401342aacc67d8822687c8dc5b4a8f248946bf)
(k 0x26ca336c7b44c2c62641916a097a96a4690b7c2adc6549463fb3ce7))
(b 154
(k 0x24680a2293be493a0a89a8280962e33ed47147909f651e2695a4f07)
(k 0x1bd271337d9330717d8ea823c8c6bb9a69d9f6e30bd8385fc151d36d2b41d1371a1c8e8fe89a4e6d82fdf2ab21c8e9529195e7da069b0bf26a8dc6cf)))))
(b 210
(b 94
(b 196
(b 103
(k 0x9ca8a909feb7a5a712acbf14668a66908be37824a557e6586d1508a9dc876886e2f946298de03f8aaba969848ea2a8cba4a31fa73c84e231)
(k 0x1cf1d2bcc332cbd2dcbb2a47903f8ac7b3cac43455e4a9520855e8dce355946bf))
(b 156
(k 0x21e0e98a4f111f31d4ed1944c0dd7e9da7a9ca8e958f20de3b9847f15c6b2bc873354b23)
(k 0xf941d2144ce94ad2710e758a9be507379473f06fc1d3f51d3b29a265190b48d134acab264bf7591193af45ea0e91a4e0f2a52fca9859bed1)))
(b 102
(k 0x344bd4ed2305b75a469da1ccf0575e8ee55cf63f90e14a852548d21e0ed7)
(b 98
(k 0x10705713d4a218f633b8c2790e14b4f4fc3ccbcdf0b0db97a4e8383dc4523474e940dc6cf1c6809d2a79b6979a24441fcde43c8d4a0df4f404a536c42d7e31b455eeb)
(b 110
(k 0x12f429c54a6f19c19d7a8724415c8749e768985154a5349e1624e6b41d132acf6d709595d760f6570fe5e9da16df)
(k 0xcf071748f65b95e0e335c8c7b41d4a8737c0c6df3ac6b528fa5b91a5592a6b89924274aa41fcd62b91aa543af4cb)))))
(b 78
(b 196
(b 158
(k 0x17efd35c8b33cdb31c7b)
(b 182
(k 0x2675922d3f162638f66fd5c9ca5abf32c3f68e588de439367895e958692bd8e12d9dac4936f8c724c8b26cbb4144e5be63a768ecb4f76f)
(k 0x28c37e4e959470759cdb38d3b046ba59e95c0d5b05156f9dac47b6b899cec4768f27515212bd26fd)))
(b 176
(k 0x1414cd014e5311ed134551d49c4ad2728dc6cf24293a2649e56df)
(b 192
(k 0x14753a06d335d3b33c8d444e33f4282e389b7ce7)
(k 0x25ac726cb13a51d21d0351cfd4ac95a328ea4218e58ced2b8185ed3ce34cd1d4accb89b5c2f68e34e669ea5aad8bd31c8b584e355d399d913634ff38c19eee68a7f1195bacdb))))
(b 67
(b 196
(b 105
(k 0x1a267a6c8d28cc71360c6e938a623e9568b22a108d28e8e98891a87)
(k 0x419c57a558b23da948b07f22cdf528fa5790a10e7f1eccd48ac48e9d20de795895e6883c9846f22c18556389fd4a9b07fb0eaa67a828c8b215638ac516a3))
(b 124
(k 0x2268b1f2818349be8b42caf93bb53309d99e26a2a068ab8c37e5a8ea26ff)
(b 148
(k 0xa71f65e94645a94a911399a565197ae92bccb21695a5a7fa068c871ccd2d89883a2e4eb1)
(b 160
(k 0x13f46513455113e5070b14391615d112bcd13ed373309b99a0e89a8a96a2a7f9f32b07da2d2b2f93629c6b26ca322ccb529b723)
(b 154
(k 0x88a95014fc49e2a58a0295b8ce951c95a4e989f707)
(k 0xd381c9c2acf65489e9da61334fb52b8c49d365182f5a688c9d0e659627c87b4f4db2c513256f932cdf0b0f93f84acf254a6c992147f235c6cf))))))
(b 221
(b 45
(b 196
(b 102
(k 0xa93352d02fa94c7aea2d1510593a234504d4c8caa2a5a4a91abf)
(k 0x950bf5e9564c95e3da1c21d4a468f62dac4618749e4652554a2ba7119552215569305297f131ec854752736dc607b21e8a37a5aa568a6c529561b84a73855ba62a7d8589c47b669a28b))
(b 192
(k 0x6371b4c9b1ec12a7b295a23495e88c2c24df254b3c8d093265c6df0ed44d4657b5c8990a828f9418f944cf66f911458af294eec7)
(b 190
(k 0x6d9bc6db44ab2fca314ad714652af4cb0992157e4a9b67d8f21be43984a92143450e7589e7d8de9b28d4ae3)
(k 0x1034743c62681a172d3e5074f51518e61a2a689ae7a99a1a31183852956549324ac453b4551d3edc733))))
(b 34
(b 196
(b 117
(k 0x2730549aac1948a2ca948d264b10e955a5424c8bae95e4daa4438f60aad7194ee7391aa3)
(k 0x30d33214294c25785955c7b31c955184f50e49a94e94cd1d26d52552c442d3658b2c3a55252837e4e5f1ec8755815e76d7519a28b))
(b 192
(k 0x959e9525568c2ce34ec57b3c8b11671b7c22d46579be3db5c889465790642a666f857c2cdf33852bb516c7)
(b 190
(k 0x1a2a52fcf928c7b36d5f14683b5c19d3b1ee72899a6809b73f23a10ea92ac855f81850ed310e7b37d4a7d9b6e3)
(k 0x25aeb27271a073b57d5309dc65c681a2a888295197c997394c6173f41c3e58e689136b9b69d9be1be9b214b124dc733))))
(b 107
(k 0x10325a8ec2d1527696a7f1341c2a50e4593649a3b331324999e439af270a94390a4d89b3c8fe12757115172f)
(b 105
(k 0x835396245936639644bd263498e4c916710939857e7d0bba395e468d265)
(k 0x8b1e47d23437d760cf0b469c663a9c7d90aa317e0aa5928c711fc611e54e5ea64328c233946428866d897a6c935f98eaf)))))
(b 56
(b 232
(b 110
(k 0xe331d034cd074ed0b21c21d2246916d703c9c526558de4d90f2f)
(k 0x12b88bad0b24cbd49c0714698c8b538fe4993622c9355ba485a5e61b6c0de9321d5624c8722d4e358ee4188ea4ee34bd36bf0c651d2f3e5263b9064295ec7))
(b 192
(k 0x136af51ccf022976829ecbf4999e8895f2f216d70b185a0a4c9aedf)
(b 196
(k 0x26922b10bf3ea6cbd22cb70f69916f49936ab11995a0e85a22a91564c8b231d0b39ce21529321c85348712ac55164f6a3)
(k 0x7598f337ca8e9dc45054b51d0a363c0c7c9ae3fd0503e8e4cf11758f66fcac1af4790879484fb95a3b0730e99ace7ca762a5195153d4752dab851b1e8e18ea33444b556579467b4667f0b))))
(b 124
(k 0x16dfa8721483113339fa7ca4c44e06889d67c8d34464e8b)
(b 110
(k 0x10749caba4e83b5d4f1334db8c498de43a172f)
(b 103
(k 0x3ace2419e4bd1dc951a237a6c8522c4bda237a0e2797a6b9168712f254e341cdf6896f30cff4852d5744bdd2b4a5aaeb8ce25591693)
(k 0x10e53b8cbd2a4719864992a5b84d91a792448b21d4e5e8439271155ba40d143c8d0b4db6c21d56418871bd4e3b91a345030de43b8d36bf))))))))))))⟩,
⟨(b 116
(b 178
(b 180
(b 167
(k 0x4cafc598e2429b2808a35f95e390fe5183fac53a5791e4f94c16d1e1764cc04812fcaf499066d)
(k 0x2ec3b5094e9f4a12acc1234ef40c406128ca5e88a4a223198ea644edde0714792cc61c46d4747f4187697c9f2054611eaf274a32dacc0ea59204be4c9622d8c6558ced1))
(b 196
(k 0x7f28c6d196e9274f709d2592613a712aca13f9467cac42d91e4190e378c67c9622cca32c46e24da2bf)
(k 0x1d9fd629d2fc87224a3036ce51114f9ca4a5f2be3a10651acc9d24d7e0f788a3b3f1ef4f58be4e9)))
(b 202
(b 180
(b 58
(k 0x17e7d224e10993faacd1099368fa889a2bb032a649365946469125d875264fe478ce9d09e5193e27c994185197c713f91eb3)
(k 0x264be2b8fe49976278ce2b0fe42a5e0d98cb304f2c42b3b8ce2f82f954851fc770cc2b19c6d41976ef14c2148d20546418fb1d4fd1fd2631819636429dc6d2c5323b))
(b 196
(k 0x2fc28d7e1bd62658bf1b34503031c8656243571fe3a6884e9cc7728c7f5888f28c773444fc8f258de1f962158762f9cd7efd)
(k 0xef0ec2ed3a4489f9cd7e1380ea7f4e8ec370ad62475394fd1128c51ce6bf04ec6496b17ebcd2b)))
(b 162
k0
(b 170
(b 196
(b 117
(k 0x2646f16c8f2848d0ec3717c264eea311a0363f11c6f17d3f4e946479cc16d1e630c16ea3a888c12746d16dee93)
(b 110
(k 0x2651d43c9d44d030858cb447f1264095e06f2dcfd0f4e8fef7)
(k 0x13aa31fc852cc811324e95651c7423b2950a32a0ba443d3a468fe4c8a12647d2349f2588f27cc61331d0e257bdd266d3441b8e64e92651863688a2a427328e3a89)))
(k 0x13f3551d1fc3f8b6518be4f836222509dcc658888bdcdd265270f))
(b 186
(b 196
(b 58
(k 0xf713d87a3a95a4260a327107355966af3a4375d258932a1074dae26879ee58c441de1e4c8da16673274591b6ae3789d68962bf)
(k 0x132771fe1e935ac431cce92c45f82eeaef737511345265991e509d25b))
(k 0x298fa6ea22688f75d84eb367728c0d8b65da4c8d1fc970f03deae772cc7f8785fbdcd10da5993a3a9463f91f0f25a6f23))
(k 0x15ef7445471ee8995e6c9d25f9ce8889f20c932c4a32761e0bf74c4d213646f43511424167135094608159cf4bb4ec0cb72f))))))
(b 126
(b 196
(b 158
(k 0x1424e932d52941fe36336b91ee1e7db6c6d91e15e22a0c8f21d4a43c7f1cd294ad3af7)
(b 109
(k 0x1dc14a832745b878e63f1ec2f0b17b9c25594a1667bc3d7b52d0b3da7c8704d4e9928c9c211b1d1ed562169f20c872641f4f2388ca2ca75ee6f)
(b 88
(k 0x9dc343f8965cc4d23061529424c8df0b0869f54a4c844cbea524c997b8e2709431b)
(b 81
(k 0x7b3e6e72b21f1345d4b3cc43e26fd0b388a766e93264827e42bb264b1275ef0d050c34bf324710e936eea58c64e10b14f8e2499114ebdc971b)
(k 0x17e889f4f70b34e932d91325991ac913e47a56879b24ea84222932f91e418de3f9620fc5f24c389ee50a7c559325b8e24e9fc971b)))))
(b 180
(b 109
(k 0x2642767d1f962198a61d8b69d2e46305b42d1d529e683038acc85509560f7859f4b34ad3a799ec1f53a55a4c388561b4c62cc7d4192610b76a727d18511113388fa85accf69f)
(b 158
(k 0x634ccad43274fd46c1dc8329dde8d93a3dd1c23e56b3abeada8ea78a76c93d5252b57cf714984d3cfb0b)
(b 186
(k 0x10b3e92c3e84e9f438a64967702653a771f45f234a5284967f0eca70c9529424c8ea3884c9c4a53ca0c3f85657d1d1c49d2ea4c8f)
(k 0x12b48d5b3f4f3027ee64b778f7474ec55e5611d53ae49d266467b9fa1031d164fb2ec991764cc147d1768e9ee53932859dc350b))))
(b 164
(k 0x14b03dd06af5cc8c0fe3792e471b3f4e7)
(b 184
(b 100
(k 0xf5959da7ea0210d3ea0249c76366d1563c976b10a1418ed3ea32558f2a516f89a023c9197a9b208159c750b2ee1a7b)
(b 92
(k 0x8ebd64a8d9ce9ca026d02b9da568db6c275ce7a8b32d90e5cafc0b63193e1a73a94aba7ea7ade295926e8f55950b434fb2ed1d4fd667b)
(k 0x4e9ec4761b1b364f909d29c9e73c2c46501578cbc04fd8d9b217e7d364c92ac76a326cc761b3f)))
(k 0x21d119f817cf70d4a626a795e919cf3b28291a2a848760cc3784e8de871d4990774c9763a9fe764b0ac3b9f91f1b13947521494f5a782bd398ea2277a2695c367e91ade94be49f)))))
(b 111
(b 196
(b 102
(b 68
(k 0x504ea4f9327103e9650644933111123b8763dafc46912858f67d8e23c8fec9)
(k 0x1a30f1e42c9e6179024fb6c328813b93e3f85916c813e83b8ca3fc3d92a50fe418ee890574d8b6bf14b2d8470dc691e49d184c14f9ce648760e2814649b1dc8339d0d688fe7b))
(b 109
(b 82
(k 0x1bdbaa12349b2750f113648e2138370b4434088596cb231a3c388fa2a8b2158869f13a38936d1)
(k 0xfac0a333d4ac653f43dd3641c3c05b8cc3d1e378f26893a4f83cbdd194d83dcb70f41a9412d1e218e64f8de06e714db6c2d8e6389061f48318c165ee89a56869c28c96d1e0b2ed3dc7746536bf))
(b 158
(k 0x23cdb264a10996c9ef0f0734cafc0fa1e3fa74528763d8fa5593a6ca16d1)
(b 81
(b 186
(k 0x8f0ac0dda23b8e69b1bc5f1fc85a1a275ee689f68ca5211f57346265b)
(k 0x7bc44c92fca126c504812fc4c528c64d97e408f64cb641c4fa0fe7b26e2688843d427b2e4996ccdc878be95a767b90668834626634d8373dc81344bf324f729))
(k 0xa2cacdb474e90e950b743da741edb2409925093b0f07720d4a4cafc8e8864e97e41a1e688fe1928f20c71274bf204b71b)))))
(b 186
(b 180
(b 66
(k 0x40cf63b9b1a28e8669f9f7472ec272ed3e93d7ba4a80a32475013851908f9c946f79f8ff0b)
(k 0x13b7797c3aa46199328b9f625a163b13b3ea1613e21946711471d146d12589ec7471344a7264768306e518ae1f6164789e9b))
(b 164
(k 0x17e8345c418fe2f86e68cec17e7768a2e9b3f45b)
(b 184
(b 132
(k 0x106bf29f0d0b992d064dc04fd)
(k 0x9dbbc27c5f3e9df5f0ed29404db21a9484363a7d36d3b4a51e1ddbc1b6373e8be1d85f9f45f4acdb0ec9e94d3c4187ac35012fd738e9b620299101869927ac74fd42cbf3f))
(k 0x6f3f4dc2d3b1477b88ec343b4fb0b3d69e2d91e8980ed473fdac6f26c4f23c132f73997627cee7edb))))
(b 181
(b 180
(k 0x42d3b03b76a027ba32af13d5867e92a568c9ee23aed3dcfa9b82dc2d37515b2a34a41ded9b2841ca5764ae16e7)
(b 204
(k 0x113170ef8ba269d956753dc365de9597e449567ba644362e89a566c9de7baec79a8e9dc742761a9c97e689470b)
(k 0x55c48c9f44c4e5de4fc5eae9b89bc2d137c8ff5f10b4d8f67e906273014ecbf3bcab4362ed10834da8e8b8d19da26f3)))
(b 161
(b 178
(k 0x22adb3ca8b5f26e0f2db474de73906a283cce51dab9474f0deab946d108ece57e7b93aa2cfc2bd3f1e53739eae6c9572bd3f1e5371393eb9d070f)
(k 0x57a6d135ac23ab94de86147577ec5ce707991c6f4dca34d82be870f1e4f75c9cf231061064ea3a6e9ee2e818f37e88eabc5f28c3661a51d0c3b08ea8cf63ca0e1f3b))
(b 165
(k 0x57e264d9dedb344a2aca4088f26c9f225760d15fbbd2b06f9fb6d014c80fa8119d5d4b4fd4f0818c90651dae3b17)
(b 102
(k 0x504bf419d44da64fb1329f42c21e831f9f685b2420de64f8fe68ad68583dc3cb681)
(k 0x296a7c5d2b4ed0b1576d9a287b6480a262654143db25d96b4fc43dde5c8f6d99b86ca6489d04c94ecf717e80992bb949e442d176ca522647b42e1e7d9e6e7)))))))
(b 161
(b 186
(b 81
(b 66
(k 0xbf3454753ca55151336cf713a5fa265d94a5887bb6cbf44ca50dd39b59a21b67bc3cbf49cbc3561e6d93aa797e529c30b)
(b 58
(k 0x111594d1068bceee8743c14b3b79aaea7abe87a8f411e687bec4ecfa689113dcd187c2c222f74ea1e68837a74f7345629c9125f9821112c9f4451bd4b2f038bdd3e5f94abb)
(k 0x112d149abe4ec2c732c442c9e218deb58e6688d149a6d13)))
(b 99
(k 0x5fc0c5b28c4f4750f1fc17d26d129c21de6278fe818af3e94ea108ed3e2e68a8e2774f6d839afcdb26cb13447f9785d0bf2d8e62fa1cb10e68cabe7e6f)
(b 117
(k 0x3044f23c7994a4f5112ee7e53852a8e1e831351754a5793610aa726c9e6f3442285d21d0b2d82fc753b278ea82a225d9a28d)
(k 0xa5050a8daa5d9628e864a8d4a579ee14a6f3dca7344b12bc4bc764324d0b2137414a832e83de3aa530416d4a2f8e23aa35463682bcfa68a0ca137493429770f))))
(b 178
(b 196
(k 0xb66f20cb91fcd102d9bd7e3dd3a284fe68a1c1fd4a4eb9c43d4a5091a6897e4ea8c8aa767384453a4b16daa8689bc3d39688529cea3435ee89868a741754a7d2053f44ce13268a79)
(b 76
(k 0x2ae9f1b686a2e9ca8a73d3d4721c175f33f34423b154e8f2aba7284a8b37)
(k 0x235470f3456b05d7c95e87a8a2aea2c3cd12056b5190e475111fcd1515034266e5b0792bd3f479464f88eabc4754a9f91da28c99ba8c1fd5f52b9cbb8790e83)))
(b 202
(b 76
(k 0xa295ef310e2725cafc9d869cf170ababe5e79a7efd)
(k 0x28c10e79529823ecaf344f3469763339c1cd5e438891ec5f5189f1fce707d422fcb143c0de2e8987f27e1e739e67b2e4f32f0d15197257a060f652a8caf798af0c12963aa31c479344bb879ce83))
(b 170
(k 0x8bc7453a8f3739c2351d57942499ee1f48d5ac931ed1d285461470f4e4bf345cf2f)
(b 114
(k 0x4261a9bd0ce721a579ce9ba8a3caae514e72be1f230a360837afce743ca31e54b2f)
(k 0x4dd0689af6b58de43a2e8687955ca3146834dd6b21c6d8ce6f918514b6ada1d371cc850af6da1e68913a296b44e6e79106799a23da8e5e9b))))))
(b 186
(b 180
(k 0x91a0d3b23d0b27cb124c12d46498ea1d9fc97ac28583649a125b)
(b 196
(k 0x3a627871ba9d9928ccfc6497e369ba4ea3c3a4f27ea7c2570d3e9067e9ce8c84ee7e730dc766f079484964e9ba162871d8b67f)
(k 0xb12fc8ea770157d2b39cfd06d24d1d3994a2189e8f21a7e8f29f06fa7ade4c91e888e913c398ff1116e7edb13d918770dc3aa223293a730ea3c90e7f9d9367e8b6f3)))
(b 103
(k 0x4fcde27a1c8308ca04b686ae4e71e673a1e27a5277a1a7f075379f64c90e20de68987f1bd192045944e5e2522298d3e79)
(k 0xe726c4fd0e4786e7c8ce27946878fe4f9d4a2a1a2e9ce4bce93cd0e57a344f88c9cc794ae7e5150d1fe5e79a1e21dceab08187a3a22837cbcf31ec654388796c1ccfb2f079589b2739bcea9d))))))),
(b 146
(b 100
(b 165
(k 0x4e6168911390952c7524e90a3ca51285a7b07)
(b 193
(k 0x227030c77f9d26ca263a495404d981c7c47cfb4498e5b9e277a3a48a064e5452dd33809966cc5c5ba3a3d9254757d57d2358c8aa4b470f2489164389e68d551227f0b51d234ce0307)
(k 0x284d108d5b9423646141d12c308ba0d86a911f449429516e4a9c27fa4a98818d863dc5e027909ebf48b3c5059798e809debd)))
(b 82
(b 188
(k 0x338dea14a4890d980932113252550b3a57e9b2dc2dda247827a2536419174cb0cc7)
(b 132
(k 0x4494a4a9c2b5285010fb50810ee953adca1256c24b5071ad31405130b38c3ec4753880a9cb7398fb708529e44e5fe954ad012851317)
(b 156
(k 0x4150751d3b4ac112c383a2a78a0a89c8d274bcfd)
(b 196
(k 0x16a9517ccb21cc50c5859fa8f156c322cc7)
(b 124
(k 0x4cc4c1013ca9d7f172dc91)
(k 0x895fc2d6f1c2202e162912101629cc89b7c5ccf016abfa3aa6cf37a5293880afc5f32d4706f949ea27c1d3785a463fc28afd3c52abf404cb23c266723c9425bb162f3f))))))
(b 124
(b 163
(k 0x47aaca5264c52dc44a265b93285926778931accf06f898ce9520e3ead)
(b 181
(k 0x2642264a559d24cafc87244a522c256268f9ea85ab42260638a4a4fc414e25e90e2e671a2c9d1f808a2c04bd6c9eaa9)
(k 0x3bd0b12542e4e7da2a8b9de07943916a9264852fc912b6021134a94e7307954a1c91043add524a9128b81840c738f8d6ad29caf47)))
(b 130
(b 176
(b 108
(k 0xbf2ac9523488ba4b5091dbe261f8ae5ac044969e052229bc3311d01202650f479a389cc950551646053229bc6519e220b529c051a89)
(k 0x5dd526747c4f17ca7067449064db0cb51564a916509862352948c2477751ccee347d36bf))
(b 156
(k 0x4ed2314756c0cc13a5154450509326c99a295274a0a92c04fb)
(k 0xafc042b5f688a9f0b51cf53fd3728a6297e2fcbd08d98a264aa7a95ab65f033c414781ab53944512365133d4a2c0d115f882a4ad94ae031f)))
(b 112
(b 116
(k 0x93c0d2f23c93)
(b 165
(k 0x13185b44fd2b42557e609425b8a8ab4d142c495a217c6f56d1d1307)
(b 95
(k 0x831074190e33922d113c8f1bc195fa3c8de6880de9b19d122fdd4b983ab41bd033ee5e09e2d9bc8f4a4fb8b84a5126f20d2f4f60ebf)
(k 0x31a0c20c936895a891bc8f3a441d06708ce37cdc1865e368ce3c90a489963f525284c93850120270845444f14491a50c5da287))))
(b 94
(b 184
(k 0x6f23c2557e2fa2693ca41e51e378be83a0a5bb14919f6788c529ca12a602d1)
(b 196
(k 0x16f3ec3cc2d1d444e354d290568fd1349cd174a530716189a7247a225fa422dc892a4bfa2a4efd)
(b 178
(k 0x19c8f2a45f214911e43732c28e2b99c53a7ab48719618aa14060e4aa4ad1033a6cc5244de54880aa5a253c954ed13033d1d39449d2f53455b1f)
(k 0x13f3d4ff0895eb8cd1414fb0ce71880ca45be8ef556895bd50168a4f07))))
(b 88
(b 190
(k 0x36a024da6438aa4b7254ab28426cda3397a5592a688f2455254055248a2417a793fca9319361bd723850165916a5)
(k 0x47ca705bba63e2fb0c9132c97a8e2266e95a3ed122611227b0c3f8fa4e1528915d1d1b4a507980912f14785751d1d0ff5b8319e54e54c048d4ada31738cbd))
(k 0x74a2e8f0674aa2e62a9c9112947c993ed7e3691e9b4bccb3442226b489366487d9ad3246853e52a39acf54fd3b19d1f44d12ad))))))))
(b 116
(b 97
(b 173
(b 154
(k 0x47525b0b8ca2a4a8a982a3a0a88cacd915a30912929256c9831f15d91884d54c18e91fa2861a735792a2b07)
(k 0x16b2b3bd071ac2ba8b47d3e6b9c73b0655488a9291260b3cab95a218f241c5110d16449826899723))
(b 191
(k 0x37d5ab1304d90229ad5a618c211516829de2dc4527cf142a24c7)
(k 0x2b495414551e50730c91065a94fe338d63290a63adc358fe4193e4598ec123e81a227389cc7511485fa77b842260e359de126ad529165898ed9)))
(b 90
(b 89
(k 0x35a46ad51c444ba12522c4c8f3bd5a50b3c89b5cc723eba9961c8be788826896e4892a5892651c5d4bc9317cf941c6b5686750b7c1ad2280996839de5ad3b3f4b73be4e9f)
(b 105
(k 0x4bd6e92982e93644388d0ca74c451f6789db8d0712b218ea438a31f6f8e94453b40d3f0111f4f9b277837e3f3b49d0327e02c7)
(k 0x20271569566092a4fa441746321dbe919e23791a4f8a2a120e8091a12f89ba5266b90e4fadcc7)))
(b 132
(k 0x732d8892d5264191a91c1ce721c44aa63790e4692239a02fd1ad3b05acdcfe5482266e5496d0e568d691889384615455495b0124e3edf)
(b 174
(k 0x1091e4a12dc8928e7ea5e6393e7fa469d84ec8aff445473595a4551d31ce912244a8a41d0e479ff013059ea9)
(b 113
k0
(b 181
(b 105
(k 0x39bbc631ac35a7c5aa0c7f9de9294205b2b99e354f5252d60270a1c749de508194c2cf4ed1f48c262ef83b7e0253)
(k 0x74a125906f848b2910838c2df24c6f27d427092a790a56f8b67790524c9f2265aa94ef1bd9667824a4d5a89))
(k 0x2272f4052339cef364404202df629e473424915095a44c6127cef37c914487913e8333c913fc732943fdb2708a2ce4ef3fd2580a1d531f)))))))
(b 126
(b 158
(b 100
(k 0x22c79049e929fced0b80a0e9924e10185a649668a5e2652f3d84ee032745d1689)
(k 0x4fc874bcad047cbcde6895f344a54bc6f3dc2c4c91e46b5c25e82a26228496e1ec910791fe162ba848521c8d20da2202b723cc92acd924a88a0a42a2532b5))
(b 165
(k 0x4fbf4a481ed1f139293e68a63173a4d70c956a223d849c2c7b2c5053a5a21175095d2517e44c8cb16b830522893a53f07)
(b 123
(k 0xe93cc1d05142b71f6d9294993843da4e919be049a8616d137d1183841672a132515444ad8b9c701)
(b 193
(k 0xfb1f69f8aa9e4654962e6c9de899c674c04c11491e532459363596e405a226d9260c1ce1)
(b 200
(b 88
(k 0x44b25072c4889fe7e9a2113453a602779f645a84b711180a0e7096ea5065295fa6c83890626ce50738cd9065ae9126cc960299)
(k 0xf6a1689166fc1cb294a16b119e96efd3bc1be1647a2291a2e5681fd424cb44832b48f1bd6b01))
(k 0x939c9ff1749cd94fd234bce33bc97a2e7d93e22f01448d15bbf419c53509b25b842d3e6bc04b74c8892649b64c1ce1))))))
(b 156
(b 130
(b 173
(k 0x88ccc8b4acc915f939265ca92bb98664c1c8f2b53b2521373f50e3a0de45cec8f95a0f03132a48ea3c9565695220a92afca91c52b23c83ab512116a96089b414a91d4ad0ad44c95b31f)
(k 0x9591aad26511284ff2a505494fb23a9e9829c9d295a2a94a4a12aad64a3e888bf24cab2e64e132b926d1f324f707))
(b 123
(k 0x6bc0d053f4fb0fb49b64c707b8991544c8aa64b7324d115258828b59439648d2154e569364cc7dbf01)
(b 95
(k 0xf6fd17e5ca563da4a45a272308d26e0e5cb5c22de2c723e2dcd14f4a52fc917e861d147b49e0e898bf41cf93fc8b3ec913466edf)
(b 88
(k 0x2273d2dd25092b44c36fbf422d427e96f454a4136893ed054a57e2957248952d90a2cae3e83a6e93a76899fa63a8e1331d065449a25bc7d2511352aaa429d28aa4a2e6a990aa78fcddbf01)
(k 0x2770363c04fd1ec0c6591ec8531d4e58b7d2319229cc74ee02918f729)))))
(b 101
(b 176
(b 132
(b 82
(k 0xf52443162e8b12b5aa02137b9c0531858591bd318b87dd14a555480ba68e79)
(k 0x42cf26f0de1e4e646ad5232169f0f53c8963391a9186299d011543a4aa809e6169320c4ad4e3d5174bc95499013f4f54f9ce8b))
(b 100
(k 0x52b0ce71013c9de08b74955013bca622cf688932c5)
(b 148
(k 0x14c6724abf2242af8b459625a8e64d99e3fd1d1f44c40692226065aa3f23101a2a2a7492a92a3414f316299e4c992df)
(b 76
(k 0x5aae42fd4755e169196a6795cc322c18b014967290ad2ac9228aa067da34778ce3c89924b012951f5fa124592262c4433dde33867994952957e3a4993ed8a7b)
(k 0x629ec8d15d5348cdf0df938f6cf054a4e2218a3d9330b4be3e53a92818258f2895a847d166494e4cb15be7f)))))
(b 181
(b 196
(k 0xa4afd39295092a48944cd927ac533c1e4bf3d8bf4151529512e7)
(b 188
(k 0x7b0df5390ba2aa69ea1d2b364514b637a5437e9274bd42a5d26cb14a49b24ad4936602cf)
(b 132
(k 0x27b5945e6efd40ca2a4e21745455252a66e48d0b73c04e9)
(k 0x44c2ccf4dca920c730c580a56739b317101239cea3a6e399fc39d52202c38baae7ea269f0419ccf22e95222ea7448b51cc4721cfe203174f8254797ec5d0b1fccf244b9314df3f))))
(b 158
(k 0x35d234ad4f4fcf90a95acbc9f)
(k 0x3d9e4bf0bf8b9ae979a2459de958f6919b2870d7538de52832c04f61e4c34a9364581bde2ab906bf3452f2c47b43cdc5262e89a566fa466bbd412354c05095263e3da5ecf))))
(b 171
(b 86
(b 173
(k 0x892a49f35c7930cd12dc0df8ba9ca93c91a478d642916489366195b3730447d7e548f2689ae13f22a56aea264a428a91849160ca46ba0e9da16e706cc7d52cf)
(b 158
(k 0xaca932f1c495304c94242a54ab705cad49f97a76639ae859de89)
(b 176
(k 0x5fa94c91e4a90f6b7085a9eb2c7a9245ad697a066496a6b9a226f034a48b324d1919be89)
(k 0x1654b3724529324a912985a5e454f512b9ca9eb19a32940e2e6f9ae7c88ba9c9b2548b24485ab4c331e6e8933c8f92a528a52566e6799248b64b7))))
(k 0x8fa4a68a5e5ba24202439d5125f8ca358e25bcdcc904ae0e35c95123890a5b8cb29364bcab294a4ae71526cb3c2b4249865c8c22c5a3310f2308df2536555324b74489c917253257e95))
(b 125
(k 0x14545529494589e49292a8aa24b7)
(b 173
(k 0x929e4c513e42a64d71478a844ad68a74c0c24b794c87f2b49f54a521255fa8b3f27c1bc731e59e5cab5131102fe1689a296e4c9b21b2ef1ed9f1f)
(b 149
(k 0x4c9f695484c54e4e944447cf9949525bc9505)
(b 191
(k 0x7b6893230a54872a4ab444cf244e74a426652548674a4a92b63e5f84a68eef3a4e72fe221e5a289)
(k 0x95455a2e9074b173b2139d293ec12162ba73a8a888a24b7559750242b6728fa0668c5474a06b7154c522d2b31)))))))))))⟩⟩,
⟨⟨(b 149
(b 116
(b 188
(b 173
(k 0x917bd34991121694ce0af722d5284882b8d3318f1b425234ca3c46d5288a3a4590aef09d19cc2598c613e892a516569262ccf75950555549495320a91ba0ca39fc8b24ca73b)
(k 0x1dea50a54454d7bc25072251d3c4f513b528ce47859a4b5163a3b05))
(b 176
(k 0xa53fd3958d2b3bc30e56f70a57b967474442d54a5891649be44b4ce5a9de51525416220a599d33054acfb445ef01)
(b 168
(k 0x106829172308b9196a4c8a5979270904cd4ab34783f96d6a569164996311)
(k 0x7bc4505029a95ee96a7688845ddc31d16338fe439273b80859cf4f108b9bbed2d264479e299a7a1f8a6a3a56f797c6cef))))
(b 111
(b 165
(k 0x8b63c6cf91ecbf224b5404aca4a44a129cc7c1329f4260211f395650147d1317)
(b 123
(k 0x78a25133bd070a2a228952a9a8b902a0c048094a4490263852a44813d95afb)
(b 95
(k 0x425113bcf707b48a0eaaa1282a8afb494ff225391117ca0a8ba36a49f6f1)
(k 0xf75fa028f2c41c54a9f048dd5277b9e277a027fb1cac9de7f8a0a3e02063a45ef518484d58e910fe4794241a9463c05f65d))))
(b 126
(k 0x2268a62c44f525422542368ea4690a3897e409224992a4e96e589c68b1e27f9ea84b2425e915893e8095a71a3ef713e478479b4bf38c7b2c50e3ecf12c5094a92511f1f51d372b5ea99)
(b 156
(b 173
(k 0x106bf5352522cf744458e3a92a8e9da669584c93b458f89b2848329c5b22c8d8da1c8893b514a55395a89893234b77bb1461936276932848b26e365689924d3b2b4505ee82a3e3ecf)
(k 0x13589bfd1f46d2d49521475094140659ad463629253d452d83a0a88a7afb0655f96e4a9022e9524689ca6cad204991a48d31d9e2950744cbf62962f7))
(b 101
(k 0x25f1b27c46c9f8b8fe27e0e7ca9c47a647c86798a7f52a0b11082bd4bf294f124c9f8d98a4aa0f1f)
(k 0x13f1b14e9f8f556a6e5bc5c5495b2f31cf912a2a5392fcad7ba3a09f49b15f61ef2f4dccf29cad255fe8d))))))
(b 165
(b 126
(b 113
(k 0x82a253264bccd13a46b9e65e91613282ad5a3010536470179bdc3d97b1f)
(b 97
(k 0x1093f4c91c4ab4ac5897e6bbdcc11412cd43a2a3a91aca292a1a0d396089ccad1f5860a47d179288fc15ef01)
(k 0x79a2d1f24a80a0a07f5a93e47c04fd494bd3ed663f42256622e7960c04e9414fb6883c5d292c05174163ea1444f706bc05173fd1e589e622ea13cc79a556a56539404a14444051756a2526c9)))
(b 116
(b 97
(k 0x23ae144d054444163e369ae58bdc8292a708be558da609425b913414b73c51144c94306b2a49498296e7b83dd3379c14c13c6723dd854acab304a117c892de4b01)
(k 0x24c610cf3faccfb444950727d8f2448d28b080acdae95a2616b0168892c05058fa2208f8fa0ac735c3e6728fa37013a5eea908b8989cc7d2346d137b96a21cb5689f6b7))
(b 111
(b 186
(k 0x11f92c4d490fb5f9528e93258b841c5325fa92589d2f711f539327b8e20c226aa49d4f4e129e826482d5a28326c41a7c2d506a499e4c9fc564f2449024ca3d4301)
(k 0x22f1f4ad4d3f51318e8f952f74f4a117e7ea267991d1425493944c5d3d44e027bbfc3d8f24a9069c9493a4835090222680994954c84599483549174144d35d4f44d3d0a9a19fea725454a0d1325))
(k 0x236d154993012fcf7236f3095c5da26492a8288fc94fd4f622419473ccbf34423e929baae278fe4fa7e798a92dd39265593063e0f228b04434848968c0636a1))))
(b 169
(b 101
(b 173
(b 186
(k 0x2929f4b46709f4c8a6439263396af351c8f22247a765396ee30a7309169d847ded665bb5c958499075f4adc610e837981e56a8322e6ed1)
(k 0x455c67941cd744c96996719a27496688b1471b3c99a3a3464696966889f228ee33e6568989699d134860ebd))
(b 176
(k 0x3a555264749829e8c1294e945a0a55d2521060b2d172d08b52c4433e265ea5a4f96a3d9feb3)
(k 0x25f3d23c4558aaab8cd7096a2d1d7188ea3e5e88af452636938295171b68a225989ec455717a5b93e8b2365e9164fb465f1313d459a243868a948b2c57a116c14c636f3)))
(b 113
(b 116
(k 0x454953a43555cef14c388c290a2a48a6422e6e7e9c691a628d9e6116655347908da1e6e0b59b8af1b41a960248b4446d39389d2529391e49322c8d90874a3522455230da71a0f1b4ae02f7)
(k 0x11653cc5013fc346361a28ac052b49d2153879459324895a4ab8c24d01a4a76569e62ab1b68890a5493127589271b7b9fecb))
(b 117
(b 111
(k 0x8f709e71b41d1322446d064d94e47a2644c04445139e92295)
(k 0x4c5167eaacff3cd130cb4ca221f31d4ac4ee8aa494a82aab1b485c70111b65a22e10c598a361e6b146c8f6599e4192748d112ad01139bba6a3cc6dc6f7))
(b 173
(b 111
(k 0x7cc44e30836893707f63aae71a0a567bc6d07)
(k 0x3dc328f214ec720cd116c3dd26539e63646b8d4504341a0e95a3a8a855c8317ec31b4ad074582d5375350638c6da212b8ab8d45888b0a0f232c271a72aba8e8393f1b44d2b35deebd))
(k 0x22298af42f516489a240b04b3059c757a8894e38a56e10f25281ad4b1b3bc2cb147959a6246848c6d0907163c550729499c457af7)))))
(b 173
(b 113
(b 116
(b 132
(k 0x11fa392c632248dad4ad24413b418d8a591a0a958a6975052be2ba963e8323e46d134ad2325a6e8b20a7ea664ed2351d1b295e695a262273b48e6e08b71ced39041a74c2489434d3a63e87)
(b 97
(k 0x2d41968a8a942284f7114851948992cec485ee4e90a92bc48a9ee4564a84a73410ad7e83fb2c852b48b46e924e9ef05)
(k 0x4ec14a5195252ac8524c236424990a489d25353aa08b8a8271214ab2d4c21271327c4ed3b1f5052329bdc38cd73c62647c8531c8727d3735c47d3a63aae9b94e768b)))
(b 186
(k 0x4ecb50ba5390ea08b9c5d3ed122acca829ca343152641916689865889320c5b22cbba6e61b450ee30879d82e9fc4dda2871cd6a6191649b2c24d162e9320a71f4f9ae2796a0795aa0da2a1)
(b 123
(k 0x45d348d049ab63e68a2ecb125828414baa789a0e0f2a7514992b63ee3)
(k 0x11f3448b10a68a0ea730c2748d4ddfe8f942274c3294934148323422b4d564f1539873771890b8c68c5d1f145265a28fcdd9687))))
(b 105
(b 116
(b 167
(b 181
(k 0x274f941d2b4c4e913a8d8c2559d31f)
(k 0x83494584ca71a371f4541d6728da4b234ac46de608b29b063e116411849d146474d1514ea9289a56a2a3e274e270957050c191a4a71a26305395349d3a63f41))
(b 176
(k 0x4751f0538ea3e44a2cef2d4116717485d448ca2f9065296a1d24ecfd37514a711)
(b 194
(k 0x11f2b9fc630b6872b45f0ef4ca223396a68a0c1746331e9a9da8e679f2828714391346dae8b)
(b 86
(k 0x4e6468ebcc79966a491ab2a468893b38d1d5954955cd74dc8b2cd11b0c6c132e39d88da96229291a8280c2c128d04a547511225053a6c291c7cf9)
(k 0x11d23a289329c860a2a8b18e71a731f415232ce820c265889c525)))))
(b 156
(b 130
(k 0x12b4753b2220a67131c7f20e7659c6c418a656916a39371f)
(b 123
(k 0x389427ba4c9b2cc7f067448f24690ea72641778da766749a0c4ed4ead)
(k 0x29cb641a1cc722c9b0674991e5053b2cd65458a114e83264d122d0e10688a4d095c537524d731d470e2a6a2ab2a56928be41d04f31b)))
(b 111
(k 0xff23d2531c20d3e5398e68b1420e3e5aa0ecf08f3c84dd06b527ca6679363591606b1f35cc73ce831b)
(k 0x444875bc331053b584f71ac3c937504b2a1d7b1ada24594f1b11ecf0cf539067b89cbdd712251d1d29b99f1183a344966e419d213ec58398209f74c7d1123c3a53e2d8ce46a72a710e79b4636a1))))
(b 116
k0
(b 125
(b 186
(k 0x60a84b31425a92647a46639e41854244896659269198e1d263a9cab3054524cf349234439364691247926166793a54339087508f247996689ee33d6709159929eec491e84a7288982a494299)
(b 130
(k 0x1068facd0915b0726423e3ee3)
(k 0x29d7e4cb8c2653acb0a73290688a4a838a1071a865692ac4ab2648f08f59a0c22eff5990a74aaa92a0ea73c93635cdc1c6a74e4f2569364989338c599d311448f74cb1509)))
(b 97
(k 0xa4a0ce12247923443833a1d1b47cf729421e929cc15c66530a799ae47a844199eb3)
(b 81
(k 0x4edc6509968b41d2d024e373b595c689a167fa2e83a9c11255d15c65091e6395b1103ace62278a82f70a77196a5651e8998629c8323e365699eb3)
(k 0x610a7718c2a50539854aa12cca2830a853932c8d3dcb31ae3623ee33dc28483a4acc8d679a4414ca0e353c1542469fe658a12720cb1fa2a6e74a568ea7ae331cad8890746d6689)))))))
(b 177
(b 125
(k 0x20ee94451d3c4545ee8ba3a799ae13b89a2e9d78c6c56a0e7c9128e9d278942cf)
(k 0xcb6055541cb8a26839e6a89fe6b8589d31350c6c32e0a4ec5114cc74594a484a14ca825a89794afd414f36884e984914842469ae9295eebd))
(b 116
k0
(b 181
(b 125
(k 0xfd3e441df2b89d27ba568d9e523234c711a0f740b8d7e8e98e990fd9b91a779f23e59e639d23e4fd3a58a8da245a9fe2cc22662954d5fa779c27485f9666926440b14931d5ef39)
(k 0x285133f420e794a9573109bc5dfe7eb840b2e3408d63892a0f271254718f24a965313167218e6ba4956f7))
(k 0x1564a9c650c1cf145cef44cf318a8da264a99ef73848da6a7bac24a99eff)))))))),
(b 123
(b 102
(b 168
(k 0x10b43cfb48c8797e89bac1ee267b92a0da8d255de2628d43ca520d16c7)
(b 182
(k 0x16da31705f878fe85b3c296ae9f0d3688fe4f9b691a1c0becfa1aae0f93e2d9a6eb03dc3ceba1849a9c87ab8a78d90a3f916c7)
(b 161
(k 0x29dfe68c5c4962e9ba7e52c2d1140cf7085a15451eda20cb554963a5297e0eb46cb5ef0f)
(k 0x7b17c8fa226eb1cd10a58fa1e47dd691a6cbd27c7f1a29199e24a52c5d0348d0e3f93e2350f1fcd32f49f8588fa1eef474f736c7f638a549492c2c95215154450f40ca1a2287c744465687bddd721))))
(b 132
(b 100
(k 0x1de6d035459368937c7b019672f73c83529cda4484492c7b42abc45cdf3191a85a36879da1d26b37c8b22e85a1e7b97adc3c9be3d9164183c974614d90a12361a6e5ea5)
(b 104
(k 0x10f0e63d8da468f252aa67d845994a51b42da269543c5c1e5172d85b36a1e298909e46d3d8fe1971f255134dd0f0b051cc70b2d9063d88da72969eb0b8f818cf23dc2e2edf)
(k 0x6d0d436a2a891013698687a2a7a9943c9022da069a9128a83c964f52047b32a6c0c70b3f9062325b1fc44b0c4e57e950713ca1e6d49875b0cdf1fc951ec1d6bf2d9bc25f1948d864aa1d36a522cb7)))
(b 117
(b 104
(k 0x3acbb31cf70792c8da4945b31d125d9544508b3c9063790e3d955494daa512665936459be438f60f239a3e81904de089bae9e6f8ce6f0fc871ecb695)
(b 98
(k 0xbb202858b6529be4a9ee4f1ef0f40d2f21621725124f7a59f297853e327b976559c889aee067a87319d2f08fce6167d9fe8d9be9796c2dc0d2a6f)
(b 110
(k 0x42d3b37a14dd43c7b21c8d40ce93dc24cbe3d89e438fb37d1b42cf74ed03074c0c6a7ccbcde95)
(k 0xf51b43e5de898e90f589a4a6f4ecf91b52641a1e21e8521c933a57aa13dc14b2dc7d171b50f3e5265746d45a9503))))
(b 152
(k 0x10b13c7f2166ea36759eec743cc303fbad0f1ed76579ba3dcb11e47f28423e4533aeca537a6c4d94a3f96e468859bd0f50cc33d8f743c26e1e859fe77aecaf3750a9f)
(b 157
(b 196
(k 0x1bc7f4aac4c72343f90643a94af08b639ee9da3a8187baed4a8526c0f2b1499164d8fe3dcff1fc8b5288fdbcf742d3e7b)
(b 188
(k 0x6faf4af0635da7c8d3a44a8da9d8f274a9c9b136429865b9164a8df3e5214e54e699ec3c8fe4d9213fd0a7786d1fcff30cf669916a5)
(k 0x1bd630b24c0de95589264594a7bb1c42cf245942439361035895e6f31d0a22c4fcfd6f13cc32727f94a9d916889bccb34cf717)))
(b 162
(b 87
(k 0x1536394a8b0a5758f685a368790eb10f652a1e9b2bc2ee3e75996a18cb87a369f)
(b 77
(k 0xeb2f50f2eca521d1f20caf0f6578de5894a87a6c11b0142e3e8b915879a67c88fc54d350d1b1b50f6399aa7)
(k 0x26c8d3e62e6f11742d435389f1f14f0f1f211a5b45c45cb6f953a1ec70c341a1689a1e43d9645a7cd3)))
(k 0x101041cecbd87a7c87abcf917d132dc9d9f29589f87a068d8cb1a52154e5eb108abb48a97881c850f4e576a522a20288a2adf8f89cc2d234ad1347c4ab1df225e3722c9b29cdd20e1e7b)))))))
(b 95
(b 117
(b 196
(b 112
(k 0x2163908374936439770332c49037ba62685834cbae981a2e26f1742e965b)
(b 82
(k 0x68c5d0f44c22edd1b8da61a0c125a2618bf23)
(b 115
(k 0x1063f11749a26619bcc7)
(k 0x588fc53c7e9da4cc726c8725c8592e438d6419be4db444e61e82d4c1bd032a90a96da513226a5a068590e5e92e63986e91261f83b0dc5b2c4c31ac8321c8b25c9b37a1e2f942cb))))
(b 66
(b 188
(k 0x474bb54c52c9321dfe8299ea9c5cb2b7c4969689a2e69a9a9cbac4964281890bfdea1357fd6531ae9461366f21c972f4a728e5a25d4f3449304f318dea720cbd19c8736c7b28e730b)
(b 180
(k 0x14682b3d3926ccb0639ca26a1912eb26a85a56b5)
(b 184
(k 0x928c6ff54d1d3acfb42cd316b030a73d8595ff6b2cb0b54d1b37cde69cfc1ed0b5a92e4d90e52aa654c7b21c92a6f0b34d4ed1)
(k 0x29aa1c4d4b4dd193ecef2f53f379a2eb13f988a5ce5de899b62d4db15d2e9be89a973768c2d1b))))
(b 157
(k 0xb568c2d131398c84b5ef3985a06f92727f896ce4de1ff3768a0669c5c45d0b44e5a21725909d22349b7f9be45d0b1549b37cf740e731f)
(b 53
(b 75
(k 0x24c829314d5269cabc3accb3790e3dac4c722ca310b4998e438f63bd0544c7b29e77be4dea7)
(b 102
(k 0xf70552c5713cbd09375a2e2bbe51317a419a63dad43d94e398e24591ac7)
(b 174
(k 0x2f4d109ba7a7668a266f05d9bcceb5)
(b 165
(k 0x2c62e6f31d0b41437e2e91a0a3d98e1edf21366f18cd322cd137c871ee26a706f19e2685a2eb5)
(k 0x14f1f31c972d42d61e7da3e8581be328fa4aef2d47b37535515f27b91f43cf742cbb494b524ce444df27f936438733ae0ac3)))))
(b 222
(k 0x11345cd125ccb2f5032864d96a65c3c49906279964d88b4392e116a126cc6358f71f)
(k 0x46d1340c1a29b819de8ca46eb24689a06a99bef90f952cc337a0a51851be4d352d8e8186d40da3172b68d99e2573940c6d4151b32ec30f0ef7c8925392e1bd864386f20cbd22c8736a061c5471f))))))
(b 132
(b 153
(k 0x115a9a371f097579bf132d4ef0977f94629e3a5ac5ceb11b49936758a31ed6b0f)
(b 159
(k 0x10da7035a9272f43c8b1ecef54c44d36459deeb0e74dcbd4b93753887a4d464d92f0796982e9fcb6498f651cdd6b0b)
(b 165
(k 0x5bc5c34d6a859be37d0b4b8f692d1ceb10b6f96a248f636ce489b6c21693659364f97a519375aa431d)
(k 0x875ba1644a3a1970b4be7225f5b44d058785a8e51d1ec4bd6b0f36e428510b4b97a3d93e03d8e5133916d6a51885ce437d6f2f3c9b64751348d051970b37c1ecdf4b926529865ecbcdaff))))
(b 102
(b 153
(k 0x4d6270f67c74fb36cf92642773787ad434d6a9f2f45396a8f93e4757aeb)
(b 159
(k 0x28f1387a9cb510f64a430b4150334c52e1687a0a0fed343e26eb)
(b 171
(k 0x649e41b4f6498ae0f679234f96396aa727c85)
(k 0x16aef52cf70895a93163a4649be463932699d68dc4c89a0a3ac9931df21a49f1448b1ecc718e5a93e2f8da3da66428503d98ea7899b64f88eb4cef31d0b16c7b2156af5))))
(b 126
(b 112
(k 0x9f87c54f542c7b14b43cb67f93e858f742d0f3e4998aa143a52f1ecdb8989dba47b87a167f)
(b 152
(k 0x9793658a1f170979bd5e3fa4c4d96297a1eeb)
(k 0x22ab143c13f0f09f42d6243a3f154284bc7dbaf73a437842ac49721cf543e2e539be2f8fe1628543dd623e749b47911f7f9d67b9a685264dd3d53eef)))
(k 0x136eb4bce51f23c9ba3f9ee2ec878f8793765e7b0b13c8fe36892ac52f6e9b699069c15037292f7b9d64bc9f3adb637c7f27c9b46dde85)))))
(b 103
(b 117
(b 188
(b 225
(k 0x8521cc328c8b1ec8d0619289a428f220b553dcb29b0b2268ba4c91a3ca0c85a7213d4642a5e43a067b9767121e82986819f27d)
(k 0x279264594e4197a3c946130c78d9d28182daec6da2894a37053e50390e15390b22171b4e4f92aaff8ca063e8a7c8559584e95160a273554841c5ff3d515251f4db4d))
(b 67
(k 0x2069722c9b16480a1697a6a92a1f5528d1d0719ea3a929b43463687a5e7ca4a4edfe42dd319)
(b 199
(k 0x29e2f3f43cbd4bc7cb4cc711397a1687bdc1dd5e438f23e8e244d0537cdad1)
(b 210
(k 0x5b0a7c0d4d85a5cc33ac832764bd1768a267c8da9314ec733ca3)
(k 0x68a1c8313681a5c6d22ca310390845e43694bcb224c8726d7646897bdd3b10f03345258289fc15033e50f3681d32930e148290a9291b691b46361)))))
(b 129
(k 0x87a7cc30a73c9b67b9ecbb1b48b097bdcbb8d9d620b2f47d0e73a148fa5e45a364da1e236c33f9ce4ba644fa162e897a2e9b1ec8b3bd0b439d66f9ced10998b962859d6a3)
(b 102
(b 159
(k 0x23e64c2cc71052a8da458f28f9de2ea96eb)
(k 0x1646d4145b4b2929ee50dd76931c1f2ef44d05b69da2264a47d557b8eb44c7151499394653dd553cc54c91173eda26499e30864cdd1f33c9f85830b251163a3aff))
(b 132
(b 81
(k 0x14b8598769059b49be7da3230d1911a388b23d9875526e5eff)
(k 0x1ce74986612f49797a1c4df26e3fc2d393941c67a39cf63e90645cbd1d7f9b485836a4cc31ec7f7f9164f9be4d88dc14b739c498c685af49f90838a7c5d1bebd45ce713ceb12f7fa2690a1e2a85))
(k 0x47cdb7f9ee909d27b06a9908fda5ee7ca32829d2415133bc5da5e2cbde420ef37c7dfe85)))))
(b 115
(b 117
(b 101
(k 0x37a4ce721d0330d2f43c638b68fa1e97c1408d929bd0ee9)
(k 0x7a926b12251f43cc70553d9264951245816cfb1f43a3673a1ea733c24a449146b33ce94bc873787d13c851acdf1ec2147e61b3c1f485278b6878fa1e9b))
(b 129
(k 0x45a1c1ec854396a9b43ce72f43dcfa5a8f73bd2543d293d51b42a7c24b1336dea428fe97a1e73861c5d2f3dc65214db4382d5628522d7a99)
(k 0x13e7f748da8724c9916a22e9f47d32749b6f539c36c5512589a64e97a8f52648724c1f50e5ea7d0ac3)))
(k 0xa70f2b52dcbd22c973943594e4993e5a93675b444d96a6697a4bafc2cb13879b64f96a9d90e68aa682a0611d53c3ce514d1b36cbf34e160c75397f0b44d0334cbd3449fa8695aa69da269ec3dd6a3)))))⟩,
⟨(b 132
k0
(b 175
(b 130
(b 117
(b 196
(b 102
(k 0x17e7eb347caf2652707b59bb5033dc294ff3dc24234bedd2368f9c69fa4e093955e687426a311)
(b 96
(k 0x1ba39578599de22559d29a8fa3f0de4f6223e91a6e9d2db0af7ba3274a226cc9c3747d1bd668fa4e14b2339dc67b)
(b 98
(k 0xf707721c6f30b6d1f27473375031117993a39c9c8b)
(b 94
(k 0x6e6f18473041154695e8d63ea75172ec9904ed75ee4c91676879c9d3b22d0988a941b91624f094e5ee3ea761e7274ed3939e22ab)
(k 0x18c8d2649d13a2767b2652743b0caf04ea0cab2984ec44af264ab22c8d93a9ebd)))))
(b 156
(b 192
(k 0x3198e43933190d980aa6a3c7c51de7111f4276120e23d8fa3ba953baeace6c93527602f7)
(b 188
(k 0x1270953c40553bba9e7b0fa43884d4d26db038d4cd95292a44a8c498f64595d438c63792e7f901256933b)
(k 0x14928e51c14ac74590f3b8c88d4ecaf8ec0c84a0288aa216780a329ea4c80a8e771b11959a06889ee24c9773a9e425115289fc64d9444974f42ad164b947492ee7723)))
(b 116
(k 0x247393cd112bd472771f16d4f0234c319558fa4c93b444c716c31c872a91b254e82090e552354b27)
(b 164
(k 0x4ed1749c26d5f4310661926459471920691bb48ba8e9fa068f89fa0d464654154d1f51e4f11)
(b 188
(k 0x2331b3e41b3499d8af274712ae125da6288bfd01)
(k 0x236b33e4519164c96613288b6cdf3f40d270a4c8ca34950b40d534fdf22a6a313b51a0d4340cf91064493a5592a3e91a1f42a8fab33da5e2e1073950c2cca5389064e9124a8faa1a5e4ec7))))))
(b 102
(b 149
k0
(b 109
(k 0x4263aef1195552b59a068894e63bfd01063c6501295063ba740da974fa3a36cea4e91a20d1729d8edd)
(b 173
(k 0x1434fca777c9cf91ef1f4ad2342d17)
(b 181
(k 0x272f338d3f36c45dde819c691a7e8fb1c3fe124493238a627b9bb2f)
(b 197
(k 0xff0e2348ff3a91a44acc0d37d849fe8aa74c5)
(k 0x23ab33b431ce9459fe52c24ef11d59b746294a1de9f1d52f31c575991a12f3e49a8fa2eb36e9195acab27449d3a77a7cdd074bbe328d119779167ba94c341))))))
(b 107
(b 99
(k 0x544af39c1a551309cf09085251274b9d2779516d83d954612247d63c4429e4e739ef01)
(k 0x3bcff0ff849dee94042664e45a3230a627795e18e7b8e69322cef88b143fc8b186a27788b464ff9884b9f49b2648d22c898883ab1c8d26c9f27e4fa2e02b3))
(b 152
(b 111
(k 0x1114053a9b27cc7374ef07ccbd5e3aa023ea5c779364ba640deff4fc4f45cf338d3615e2694b2f38d674ece942cef45d2e2024b9df1b2954515551097c6e7a8fa16ff4f98e71)
(k 0x97b74bb294e926484a0252825e132f1d4671f45331d5e4f9329d))
(b 162
(k 0x29d869f2f48b0bfa9cf65ea9e7c9e657a744258e7990120cf3938970c29f4c89ccfc88b1d6753cf914a63c5c4fbcce2b3)
(k 0x13a6ebe51f12e56497097b3c05f2b33cc80899c449d629016e894a8288acc20a823cc8988a76128e9b299))))))
(b 117
(b 109
(b 96
(k 0x18c712741fa93904c63da34810f69ea54425fa859dea5)
(k 0x16c87234651ec3da54712246f20c24f0b4ecef4392a16d06bd38c629c64194a4aa9c315125280fc7b2094a8321cab224a7368c5404dd40952a3))
(b 102
(b 91
(k 0x419ca6b194049d2a288a02890823892ae91c67fb641057a6c8e27393add)
(b 82
(k 0x22602593148310465102ab22c6d04136a74544aa95)
(k 0x4ed2b10b8c89980a3ea889d6ecd48b126408ae528574593a43c8c042874e9122252a5491618a6120c8b2548938951404ab374154c22da74114e24ab150311)))
(b 116
(k 0x14a126fd4e91245264ef15c9522c27516a5a1723049d3a8b548b6a59fa5a88cc9ddf11093a5cd67787494c9d1b5168d)
(b 123
(k 0x12f9dc447319c7b09d9c6223db8c7d1b40ae5b54a2c8305b38cfd3da16459dea7)
(b 158
(k 0x8899c7b3744fc5b20cf69da9d4f0b33d90685ad4ef1c697a4612f9d9ac5b8887494cef4e5034684bc2ab32ad192648d104f697)
(k 0x24efd38c53952719564bcec1ed564698c3d9c6369664394e15d112347b3bd16275494655d4d5513a5392caa8b668a95))))))
(b 102
(b 153
(b 196
(k 0x276822a2b338a7c1c6828d4d52309d84c441c53e40956af)
(k 0x14391be53b256a9a128e91d1c676419ee91c3c304e22da2281a6a5790691aa6235014457a1829dbbd23a19b3272564bac28890680911a19b317))
(b 181
(k 0x18a95ab70f52cfd274e922cff074a54a5b48adcad43878959048b2553aa5c24db09daf61e2f42f62a8caa353939158b9b6ef)
(b 177
(k 0x4fa469d13a08360a74554f91654984309524a845a7c7b3bd66529c44a5661547b4ea0421c83369024493aaf)
(k 0x45d45414c4af143408c29d3fc9ca86ef062a2e6240aa28195e1c53145494a2aaf544ff59bb42ce867fb64779da87a86719d23dd8a454e34e877c9d0f48c49dde9dd0ce359a3f01))))
(b 123
(b 152
(k 0x2549f3bc9d37501)
(k 0x69a9c9d4456927d0f0717e94edd09d889023095e4f84ed050138d3108baea73114c90f49d012ccaf21ee33dbdc0c6895fcab5395229d164e97a4f91127cbd4c89f08753c9d3f3e4f6ef))
(b 111
(b 109
(k 0x25dbb8b425173cc6f36c134751b52e4a8fa4693a6d9067b03e8f65b4e8e6548c63891253906b5)
(b 152
k0
(b 158
(k 0x10935a5c43e224c94eef20c3be126ea023cd0f45c45e6288bbd2f4b9ecd9117278e6878ee978c653906b5)
(k 0x9912779bbd2342d1f38d0f1de8caa2028d4cf6919570998927264ab889b23bc3e4de979eca71dcd320d6a95))))
(b 99
(b 109
(k 0x10926a1e2ad3b398ca4aad416c812546d5a9ec83)
(k 0x3dcdb097c44b63dad4a52ac0f6b52ae122ad2919e229504fa66127b83dcc5014449f4bd56445434bd6ae70849051545849ddf11404dd27d5624e811272dc452340d6abd))
(b 109
(k 0x871ba4a8ce39ad49f25ca5)
(k 0x27dde713dc8d0f37796a04d46c0461a2a1cd92621154cd4cb53a6224ba8a6ca54719114c5015588ba7697779435ab9c35a02778da40901374155ee8cc44955583ea1c8d5a9b2bd))))))))
(b 181
(b 196
(b 167
(b 117
(k 0x2969cbcc97234e767c6191a9c92e73cec2d9863cc6f4e536438aec6d094e52edb2364da162aa9646a72a314a719e6b29ce4697b27)
(b 99
(k 0x1c6db49cbb2cd1510ea30a37fa668a92e4ca341ad4a6d8f67f9467f)
(k 0x1fcf6ab916c528c2952e4fa1236c7b4d8fe46946b309f2ad664b820d4a3daccab6d846acc7131495061468ee3c90e3fa9546ff)))
(b 152
(b 171
(k 0x545d2ab2bc911fc28d7e489863fa940de5928d363d8fe988fa558529dd3942c8d2ece2b3)
(k 0xae9c6bf1ba0e29b28c4c8e2dd59a121ba7f28d514253a08346b0c5b31c6f21c4391aa3091599863ba4e43a6d7ef3))
(b 117
(b 192
(k 0x8b4d90651829546870fc37374e25e9cef3)
(k 0xa584bcc40dfe0a538a4cc30fc1bcf684a6cbd79a2f63126989fe166ff84a8ce7146738379c4e339dfe28c952cc8722c749860bf5151a35e627af340c971f4bd2bddb3b))
(k 0x27413eb37993a848717f9ceab05993af38ea1202d3faccab255fe6e9daa3))))
(b 161
(k 0x3cd4709061947174ede69fbbce90915286ebcd1742c5193e9fbbd66db04ba7eb38b94a13b80c6d3171a3a7797a1469eacd353a4af0db8da8e77a3aa579a16bf)
(b 98
(b 152
(k 0x2763ef345d013fd0b27e85accdd0f58f8b32ed013fdc61840fe3eb31e4671fcc328de68bcf4e9)
(k 0x799ec99080c75c627b1d0fd9f45d1b62de6bf0e34ad1f3da668da16f71fe71abe9fa2e3dc872bf1d79a8c17f5d314e97ba16aca028ba062ac51d0e5dafca354d1d7993f27))
(b 91
(k 0xff4051d454236f37fbdd0b40c58ca3799ee134a5255fe9cafc51893b8d03127519764cbccbd5f879afcb33fd1f2751528d0b7b814d7a9f94f0151d171fe8bc7c21d7e2af1751bcddf4b)
(k 0x47dfef713e5d946db)))))
(b 117
(k 0xff23e9ec04e94643fdb69b3d42f69e8498ef90a32bd8e379365ebb47b8b348cf717a7f936af51d033a6128ca6a46825d66db4eca34d5db2f)
(b 102
(k 0x2035f04bc252b36dfe8dc7d3f3e45f3b44c5f20af84a0c9529dfe2aeb320c41abddac71ea7f9de468ef768f29f0ed6d8919e4ff03facdfe4ea7c245feaf84a6b2f)
(b 152
(k 0x26d5e4998e3fa749f0af7b9fe809dac304bdda7f9c52e1db2f3fd3663846dfe713b47d4653eb3)
(k 0x59bb49f03cc064e97897a749b3e6127684fbb4bd77a6425e9f5992f26d86498ce24c9b4e893cbcff3bd013d52eab))))))),
(b 91
(b 167
(b 105
(k 0x98aac6b5444d106558d68590e64c04c52544d58e017b1dd2aed1ec230b0a4ca1a4386b46dda1ac5f15c6315d228c6e91250d21aae986627d)
(b 97
(k 0x4d2ab85054e5193b5290e12684a359f44348f484aa950b9718d64e92ec9)
(b 161
(k 0x131519152f0c738a8eaf95a83a66478b528e5e8112f51936c9)
(b 185
(k 0xbd879f35349ce30d28735c3495a6bc2c3c5564e89d28cc91348f166ab34b1c435354e55d3484da892a13a499498b2f)
(k 0x1c269016d0270cd44a3c9c53143414625434d2c9404951353a4d2228f2274639664e87297a04451e4e232874acd1f3bc791ad2a0c751cd4d74bd0d2759329)))))
(b 95
(b 185
(k 0x1de43a24f924a74de50d099869de43863be50b21d0344897c15d329089719de7490ec518e8e90ef1)
(b 89
(k 0x1cf033bcf94150710b78af2b298b310f997952132e716ce9949ca0de5b21de325)
(k 0x829d36110d3a5661895a8f8e7310b3989e4a10a4c92d29498a6481f4e6e907d829851f1743998aa4e112577af2037da6c247bbce3394e7869c299)))
(b 175
(b 185
(k 0x97acc2a81292a5e1aa84c7069749e2ab083cfd1754d0eadacea3a3e27f2511532184351f293a8e4545d8e2a3252ad5d3165e89)
(b 89
(k 0x2ac0df0711453438599c52b39d8f012652f0e58398e97a5654c874bd3b51c9973c94809ce92a568fa5ee1)
(k 0x101073d05430d20e988e3291ceb0873c354241873b1ca180aa40c283c2a1a1070d49542958be3e9c299)))
(b 159
(b 185
(k 0x1da4b54c18e6942e028390e8e9c4a94bc23b7983aa24fe02949e212f0f4fd2f85a2424eef21e0278a0e859ae25a5eab)
(b 161
(k 0x434e1859de44a076110f968fa70a5e7125e87b9c8ea5e5696a15d169f55307)
(k 0x15983cc56120e15183da4f139d29216a992a24710f221e83afb0b4490ea08b4aac44c2c8731c8354c041f501449dee1)))
(b 111
(b 89
(k 0x495c7013c404a5f92a047d5f41de27809ce3e8b6ca50744d2576cb417dde519065a936c90b2cfe02e11451552f545f2768b6be50739d2f9495d4753f42c39ebac745c5b8080d70a928b6c742de319)
(k 0x136023eb85291c426e1a268f2c90ff404c92689a9a49d389362023c9342b5de4d94669559e319030a5cfa649364c8722b4970e24c9c26f16ca307151a331b10f13a6c9aed))
(b 191
(k 0x1e2833e507394ef3844dbb4e70c9379da709569784c91ea98c73f43cd72f52f44c6441a0e7388954936708c37699441d928c956152e71bce53b4f13244d4ac9b0b0cfd4780a5319449c245)
(k 0x224ae99273a820b50754ac30121a83a7e22aba948478b48341d5264bb4ab1f2718e2709de55855be4ef8ca6240d0d2a51319254a53071068c936b98ad28e0e55769ff35)))))))
(b 97
(b 95
(b 83
(k 0x21ad316479385493ec18d5a5caf4c90ad2189aa1)
(b 123
(k 0x3dd5ad31847ca847947c733bcfb224e1)
(b 63
(k 0x12f8cc1492a92f9324e53bcfb20a59bdc39c4540d4d929f609a8f115ef790e144ac22d259868597b9f6166e109451074291e4f7a49921f66f1cd4365)
(k 0x24a4506159c1482a4a869deaea9a6490d525ee19))))
(b 111
(b 89
(k 0x4baf53f44ce10b41f3358caca828e7709a44d6da4650508b25cd2318d6399164b2905a4b5074648aa49255863a20ee339d25829c301)
(b 101
(k 0x41c34731e47b1dc378ee4198418cd23c9064d)
(b 71
(k 0x86a44fb0974a4d2b0af240bdc41a52168aaed0833ecee2828e9de1a3ec4d1150d1069d1384ed351d114814b6c61c34d474450093b8348950686c169301)
(k 0x26e3286a45651c69fc0408a913b8f2169ea2a8f6475634bd06ed1079aa3a409eaa48ef3d469275051c65eb5a27f1d86c05c21dc9aa932944d2f155ee59))))
(b 83
(b 167
(b 96
(k 0x164813d4e104a5c83a2d274096924e8ab050109948e2f8148ecaa3481291c432a49d2ccd425ea39093a54810c224d04e6a7d8639ac7b17c43384771ce9245)
(k 0x21b333d4a90b9378f25493a276ad3589aab4831bd02e3022a055a549ea35a0e4eb4c11552248ce2a841bbc2b48a6b05255a49dabd))
(b 175
(k 0xe728507394e33849d20c4bdce83ac20e74bdfe9211f4b895430d)
(b 191
(k 0x1dec9384a4942f539ced11db09ce83881175124e907394f938ced9a99412e8951dce619a6112978393645)
(k 0x112e744c9d20e739eb0d47cfb1c67a8f5709de7d97a12f0734c1657a8338cfb12b41cb2719f6a48be6586883154f5114718df072f5db35))))
(b 99
(k 0x1c2bd0bd44993254048085e894e144c143bcf53264a106a90c971d157d38420c8b5e91e3ba5705809940aa8f4b9a63b97a12e69545054a4a914db4a9254871d252982c04caf7)
(k 0x1122505f449723791e568f223c6f414830ed455095445)))))
(b 85
(b 111
(b 102
(b 196
(k 0xb9ae5b1cc2f2d44a8fa5a8fc532b4262e17d9da0fb317ba0e4711277)
(b 66
(k 0x4f057389564ac3c890ee44876c750b38b5c3dcfa559128b823c3ce2c7)
(k 0x10f46c110bcad0eee325c8304b9c4f6418aec702d419ee4a8e2224831c47d13a389a6620ae7325c470f7879ae718fc778ddf40b23b0bc473d8ee2b8154b23e85ac74750763)))
(b 96
(b 89
(k 0x27c9c5b36c5f1f4318bf13083b18b6788fa3f)
(b 83
(k 0x3c4c2591357ba1b290e963a5e30bb4218e23bddafb)
(k 0x2722527096d066493a769644a469419017d83976992309941563278a721139ecc4553c5f6950d2948727487b9a5f6768749f6f74f5013b49d0e58e71)))
(k 0x950734482d96479224fb43d2ab5069388de8b2ac358ef458e63ba5e0e435becb54a912ad)))
(b 95
(k 0x6f4647913d919122ebec2252974929465f2639c20b3297b90b475e215171b8473225f6d303f7187b1cc7d1dc6723c110452aa52398ce3e8fd46164631cc79224fb26d5a97)
(b 71
(b 107
(k 0x3dcfb1791a5ee7dcd431dee86a021c3797d9d2e3)
(k 0x3ddf669a6a94a8c9b1e47193686912a915a7097d165eea2a5274a4ab09920a512135585ee448a5524741761a44d147dbdc54906839467badae913620d46478be12e3b20d5244cd5da7d))
(b 167
(b 107
(k 0x1c2fb3147d1a4452a418e4f0a91e348de3c857e36e343df6d3)
(k 0xe297314d33b4a921e94a725496a63897a8c9b0fcb517c9331d064e8de184692b42ca6a86ca49b2e413514d4d46ed0a98a66a70bec9d02696c5f9a8134b6c7274fb228c2a94b9f479))
(b 159
(k 0x9308969a8d0d1129d2a4973b428cfb44a525484b9cf2f38d0f0a34b95307769f4808a91c535585a6739128c9e2ab)
(k 0x3848905b20d46ed1e51927425d126283bd2e2aa2409aa94b8de73bb4833ec94ab))))))
(b 73
(b 111
(b 124
(k 0x274711f4832ac22ce2558fa0e3193d506a301fbc5127b90629ae12f52944cf7388fa97)
(k 0x38d2e631bc8b17c3f28c1be3e4b9c74135c384e73dd2e44cbc0fc6f4d9194b922449427abec226a6142917da1697906b5))
(b 107
(b 175
(k 0x52e5e70a328fa5ca117a4b88a524de8b9ae3e4e3284e74641ef49b2a5e5e9306f4d5c6399c28f9128c86f4bc891cd2e062651cc4510d80a72449557a87)
(k 0x41c2e6fba4a1a9e883d24e1434cb3539cf14642263270a6a32c9424e0e7190e32a32788b2c1d352a4f14652e73ba4087399142d97a931eca326c797d82024554a3298a820cb0b70bed2ef7))
(b 99
(k 0x1193dc3d8e23e87e1f4a1194e10fe5e4487b9946f10d329c20a5eebd073c0692436323ea850f05)
(k 0x21a5550c14912a4f72b4284fb28ca932883d24fb749e225687184e93847120c41d427397a8fc360a17a8726ca30c75483a7a9c256a3e2ca5dee7d))))
(b 67
(b 169
(k 0x41ddac2a929ea62869f4a113638a323c83d924791f48350acca9165a48b2d25854ae1aa1a2683848dc66ba5f518c9e217a7d3e46f42cd73c6624dd1741d2f0973db8cdb43e7a95)
(k 0x284142873b512549d23d9f5191129504ec65423881150f25448874c45b0e4e55950b4f4594a8faf1))
(b 61
(k 0xb556929e5050b2c7cf294a1a54a0a953b40b2a37b81e632e93ed56829420e9559653a6280e4e24d9ec9d598794e4f721cfb0874e8f28e9667dc652af1)
(k 0x6f5e92e89194524f20b6871bcd338d121f335769f417a3cba6321d319a49c2908791bc6525d1295)))))))⟩⟩⟩,
⟨⟨⟨(b 117
(b 116
(b 88
(b 62
(k 0x445de899c682c7c47d1177c1d2f3fcf305b7b8fa71aa463080c7d1b48d2f2ca26549f6709ee79a5c809ee979f66ca1a708fb799de3bd2d3dd352660ec3)
(k 0x12e1b0f7328de2c8fa5b02d9c7737b8fa37a6e8986b101309ee5b8fa3c4cdf630c4fe225b83a2615788a9a8e90c9720ea6886966228e96e3e9bbbd3b))
(b 92
(b 188
(k 0xdd064c89e4b16c6b08ebbe1a808ea5702dc44950b66d1b8866f0f788a42949b289a1a37888d951d54d5f1be0238d192660a63)
(k 0x3ed13444fd0d67b932319c259be51b04b16c634a9664187e8c63114ce93c4b3384ff8c9b230ca9434f948d134852906db88c6418e234c65ef2f))
(b 94
(k 0xddee11da5c7c993ed1b378fa037c465efd3dd0d3fcfb46e762b0a1889ee8f92a5b87d17d327dc4c3edee31a3a379f2232f72665e1d2598f90d2ad0147cf73862253)
(k 0x2446300dd668f92b133a91f299f29712c4144b4bc4bdf2729f69d9bd1b1587dc8cf913d013cd1b16c97298444b227099548b62795c330949d4b27d9bdde83))))
(b 156
(b 169
(b 111
(k 0x25c794dc8b49d1b23c811428296e1f5030d)
(k 0xf74451946c2b91e438f688a5444506539430d12a82a7aaaa028c845c653d4067626ea2c650188974554fa328e255a328d982315294643667288c345464eaa96747c6def35))
(b 185
(b 88
(k 0xa71859b8e227e7b44d2a55880cdd0dbba4f114d45868a88a5ea68f394a2625ea39666af712e298a5a5cf69d926017a5ab6bb8525b13d1f1f)
(k 0x254831eca123cb3053c9e230d06f9487b868919bc834aa64145421325d10da791f1f4a9b2389671d12e7c92a789e67e9fe14b7cc448b2cc2ca2294bde1b2f))
(b 173
(k 0xb1a7689ca4a921a23e5254a267513b329531d2dc17e8e14e791ac832b85d1acc13791e9912983a36297078889b9e6534ae7620ab7445298982dc227b4a4932a499a7f1315294a3e3e87)
(b 181
(k 0x1ad051f254932954f4548fa358a9204e24e4314a886de49511f8d91f5e61ab2a5f391e4596f2b0a1ab6a5697ca4b2f7564ab)
(k 0x1fec1414475fb0d2b2b2a5e0d6b4c1c992caaaa1a8992b294bdee7f8b2ca499254a944e0a72a3ad9)))))
(b 181
(b 196
(k 0x1263d916cb0408b2f7438f22e92a70a5c12aa1499167c9ee709061431943443542708f6359648111f89a552e6f21a89ab44363270956388f73fd0e5088cbfcfd26441bdd3d3ec85a7ae14a9668f)
(b 188
(b 105
k0
(b 185
(k 0x14b37aef0d54d3746c508f28da7e9493c1bd964ba5249a541ed1e508ef4ba769392687)
(k 0x103291e53d1c408740a5e52f70993eb84ab28415d80ac2b6da50594a363ea9221dc2559421ef391f49344d298696412f397b95a50a92063569bc573c93295)))
(k 0x12a8bc34f73846587924c87254833787fc65013dcb3479c33f06b86a3211e418debf8d70d4a62e6281749586a26631ae0ead)))
(b 111
(k 0x3dd29414ad4bcf13fc8f2369f9e64b8994795b010839ee7136652097299bc8f8d91f4752f4a61a5bc642b5ee6c96e9b84f23e3614f4f050cbd16538d6ad1ec9b23e1afb)
(b 126
(b 92
(k 0x5263686a6efb4a443a2e06b8dbdc8b979ff19404439d294843c6dee979fa23a949ae031f)
(k 0x937b8fa3dcbc3fe2e7e9bd011194b93237a0261bcc53cef3790e839fa79894bbd7722d1d2653f24e031f))
(b 171
(k 0x2b4974e52922e9ba368ea5243889a5e5e25c4652ef31ac4f4a4834de768b0ba4a8f28c9377da5243a9c97a3694a32f7)
(b 176
(b 96
(k 0x4346f465293dc951279aa32a5a02b0bcc31a26ad23237837c661a23286bbcf794a0256a371f)
(k 0x86bbd2d24cfb21cf717cc3126ad1162787da9c9322cde1bd53314834b55a11d27b949511d77c349346e3ea1))
(k 0x29c977891686c7cf304ba2c6f7991efb))))))))
(b 113
(b 169
(b 132
(k 0x1137fa5c2ab0d4652f2f4a4f30794b83cb0c6d29c7f32ca922d0ee31162425b25c8332c434393e25c6c3188d9c7014ad3741956a3a5e2425b1b4cb4bca9438634847932d2ebd)
(b 111
(k 0x8b278bab11c69729c2ea36102b13c8d6549fc20b072061a14c5d8da029f080cece20fea1299b24c9debd)
(b 126
(k 0x2332f13b5e8f6458952f45d3fa6471a9c3686230a02f7)
(k 0xa7284f316cff0879d8f6e30f7908b614cf27f9debd0bd38c8b7b8fa779fea91323d92f2f66a719071217bb8c40cbe121c67955cbd3bcff2e84a45349def074ecff2853e97))))
(b 157
(b 132
(k 0x21a8faf54309dc050e82a1a91b8c4dc798ba164aa5212fb4861cbc87aaa571748ce38697aff)
(k 0x21d3e1de87434998f94e972a421a97a2ca74b986ff054dd29da1d2e6194ee310e61952bd0a73f90e9f89e7197a21cbd25d32cb))
(b 173
(b 88
(k 0x46ca49925277af4a732c8d9e29ca5283c7c41626aca8e2cb139488f94c7b32ca711b82a2e76e311f5e9068d8b6828f146d376594223ebd3c5473cd0d44d2b107294ddc6d1)
(k 0xa69f22c5993e8f99668a0a1a2cb54d7a789fe6311b78a530b38c65a36598974e52930c6d1dc1fd863191f4bc157a99))
(b 149
(b 171
(k 0x2369f3c426a9743b45052f4e31664b97a788973c4bd6892b2f)
(k 0x23e8a90e4ca430710d97a2af938c8f9c70534425e365152111b2997aa9a8a3dcd44f91a5e9672983882a122ea1dc60a6bd49cd11ec1e53e7193a688ba4a97b2997932f71395ea16f1))
(k 0x97af50738ccb21c32de2a89ee81434ff05ec7d13789e694a0e4a5fe7ba1b21078c7d2f344f38d863264f15ea1aa1)))))
(b 123
(b 149
(b 169
(k 0x9f93a2a794cce146ca12f424e9f5994e70986549075e8bd2c4a72cdc653091b8cf24f942999167b0e3ac8aa80902d13bcad)
(b 181
(k 0x7c92a779c2891c6289024a9c279101299de219166895aa9)
(k 0x10b7b9e4ef3c5012843453743a5e25f4f7c9debd4743e539404f28ea2a5495a89b8c4763e459665251f2ce022528742d2f1a5592a5ef07)))
(b 157
(k 0x99445070fb558f25495ae34e43c952809a27d88098c9520c88b84c14caf48d11141e928088fc1cd14452d416720deab2f52d4e4c14c88aa73614f4d14b5f6a1)
(b 169
(k 0x1ac8132bdc89304999669b87bb45c67c85383c0495096a26c13f692798fd41c8397a79cb67a8292a2b4955a45453268a928a8c5054b493a0e9f1163c906408f6b38685ecace329c4e52d29c1e02a1)
(k 0x68a6c8310ea9a3a4c8c64faf41273318b8c8d))))
(b 157
(k 0x9920e489522651f718a97fc34869fe54a0e4ca54379424c9860ef8f90cff54922bd)
(k 0x32b8c20d32a6af4ff08c9e50780815d070123c9f5e9027f81bc974c9e46d27ccb027e365d4b91e9b9c625d2a8b244ad09371a6e11927a6c9325e367f83ca4d7a4fb4542fb))))),
(b 163
(b 107
(b 102
(b 196
(k 0x7f859ec4b2749b0fceb2041245f11c6138836bfcfe46c593053a9322c1cdfe0972122cda2426d17c5d1653a4d83fc2c7b4849b3c8b62173d44438c65214ac5f39caa87)
(k 0x7f9269734c7907f9b83fc4cff8fa7e8746c475138788dc75e6cf1023f88fa6c51ed671c4d0e60926eb0a19fe8e7183fcf4938d9e623f1b49511464953fcf338e26c7))
(b 99
(b 88
(k 0x10b31c859a606d84a4e5e6387b31d373d51b22c5b12e267f2166984b1fc7b898ce9b)
(k 0x3f99e9b0fe4b9161093cbad1d33d1b1133cc2d366f31c0da953d6167399e12a5529d8e7b0da1345f2045b19c6f1452a738c71fd1b42dea93))
(b 111
(k 0x1de8499e1f8f63ad2f899e49707b18e266592e3f844cde791ec4b3bcd3175360634d9e46d31c2da367f5aa5433e26408f67a9de8b)
(b 120
(k 0x2546f25c4b9ec631213f93623e75c4caa87)
(k 0x21d369729cb524c4de266fa2c42d0e5aa5e4b90b21cd712cdf4bcd354d36790df3ae12859f61bd5336a220dab526c8b03f3fa9635a4cdf8d86ba5dce7188f936eb2d4df38cfd4acd746deacb)))))
(b 102
(b 119
(b 177
(k 0x87c2d4750c49c7d2b38cf304dcdd3b5854aeb2763da16a9a364593a07e79275272f)
(k 0x2547b3d4790798c84ec2c899094a7ad643be4a968b53bd1b8c9ea5d097ad4eb31e329690b0b4c7909c443d2a458e2a89fe1ed66449ea1645d3d53b1d))
(b 99
(k 0xa285849424a74385d5151d424f3759fc3ad4e67a6cc7)
(b 111
(k 0xf70f3fcef08ec3cef67913424ef639fc7f9de8ea5e9b2228488e9f684cbd118791b7fa0213b8dc3ddeb5)
(b 103
(k 0x24cbceb31d133bc484e22492f3fc8b848ba779fc9b10b438fe3d99e55)
(k 0xe2c733c932dc4bd26539fc9b1de2d9a6899f6638c742e36798258ae6d16c5f1a47b174811192e9f69083f8f713849565eb5)))))
(b 132
(b 95
(k 0x34cb736d253cce747c25e778594a6990f39d6a5bc645396e5aa8a71c845161675a067ebd444e428fa321a70b3ae6e8ea864dc9b34c932d65f09)
(k 0x85a12793041ec42d2f54e3280a229b3c9ce40acc29cfe3c9764bdce8c9669d12f8591f4bc5156e389369099673c2d0e6f9d6a5))
(b 112
(k 0x39c2331b48545368b6339ea4bd213f5113ccfb464f53fa54a701c626794d89b9f6db44c0fe719b98e8ec6489bd4378c63d9967590277c252ab3)
(k 0x19f1332c714fd373ac6788cbaccf31ce2b330c0f54e9867f49833ce2b34b90edb)))))
(b 154
(b 107
(k 0xfea7113599c693a229b14e44cef49d361bd1617d265a98f1b119859ee8d86bcd4a58498e7f83fb0cb32a5f6126b7154a588a5444d66939c663926cf0d189ab29aa3e8da1608b24deeb71a622f5)
(b 132
(k 0x4d94f014444f6129ca425d9fe516229514e4d982429425b85092ab547d76f5)
(b 112
(k 0x26e367a952b319677a1248a269395295)
(k 0xf29b1ae839c69d2dd2f3fc932c4a532cc3053529265da724aa4225eb331c9367a024d4c32c4a97aa82851012566e6190a1370b49e366791b63941275372563eef))))
(b 160
(b 181
(b 107
(k 0x13a54a4cef2046b2c4cf09c9e47f34a6cc309b338fe3c8b2caccf26cd35494a5ba1c0f29b24cd238a2a528aa2a4791fcff26c9d04d97656858be529550ea3)
(k 0x28d4acf3bccb344b5051935524d8fe659860b093552a3529a20a334a54ef2049159c7468926489665894e4daec4d81650e2e9fd4524d46659529d))
(b 208
(b 102
(k 0x84c95133ed394550f2d7213d43ee8a90871cee12304792070f19cbb3d0a29e632929de879ea41c25a7269a5e71d94a590aac127093dcf540582409369d21e7785860e87c84d29793b1d)
(k 0x1eaa9474ef29cbb0672755261b6c9b9765290e5bb44909a27a8fe5387f619666583d63a6599cc312a43b44ef1fd36ab))
(b 99
k0
(b 217
(k 0x80a8d2515cf73d459c244252a3050f4552151a326d1362cd465894e3bc2a68a909ea9ca54b334c745a93668aec42e427b92651a0687a4a42ca33453b32cc32cd2b3d63212643aa49b1452ea8e02ab)
(k 0xa2c4e034d504ff0f783a26a6c84a2a827b8679474142d5719077a8e0e819fe136ab42deb1d)))))
(b 148
(b 107
(b 181
(k 0x9b22c9d19cb50d14b8e77ba768ea36cb31c2750e4a99626c8b8d89b67c4c1e4c63f8d24a8ba2596a1a46b19c8b43936a9)
(k 0x11b39ad4404ea43a36658cf898fe9707f4d883c750b3dd5213685c1c85c75ea4e442936599973546e026922c14ecf9aa3a9791673860a5c424f59aa3a9b4e873c1d013ec8ebd5967b))
(b 132
(k 0x7b085c1cf689a229513a599827aa5c6b22c1ce8b9aa3a4a9ea9d87b2548785a9c304f23d4694452a4394a9b)
(k 0x6793a5d90e9b25c8e84dc3c97679ea3c996454b75148739cc12947a936a74e9627b12f0d31d3ed1123a7aa123f9f688b2d2a6093639ca910b419f6888b689a540af5387a6d66b5)))
(b 169
(b 82
(b 107
(k 0x12e369b683a4e879c61ea54f533cc722c61063a5ccf41ce32a9824d8c209c856165597a8c44d2e5a9164da5eb3)
(k 0x2446da3a8c18e6d30c9b5192f43c5d5aa54cf1d43bcd1244425fe2ea2677a8e166599ea50955aaec216ff48a8e5ba2a1478783c8b518b531dce7a8513fcef097978de87c4d9eb3))
(b 181
(k 0x48ad4b71741ff2f5199e2ea94d10b58e8ba96acc75068954915a9266798ebb2168a9164d9965aa022d5666783461697a1c5d1cc7522caa0e797c545d38d52ab)
(b 199
(k 0xe768a949517459867bfc8747493093388aa2b916439b54aa30a98d8ae489760bb0f59ad44858e689865a9660fe93254e307163a1d5265902ab)
(k 0xa58788aa31740ef529b51d2cd46c70912cd461fd0f4a936b521cab))))
(b 181
(b 107
(k 0xf69b2748729c930ce899163c8e625e693cd1d1747b2951338902a30ca3c8e20e6a326ca718e9334a3a2e89aa02b295428dc626a398872744d8e694550ea9)
(k 0x25c3fdb6539c49b2a4671742ecb73d98e54a7425e69598e2448f21696e488aa1528e8e24d0f49122c5531d4a4381e7095b9ee8e98e2e9fd3aa3))
(k 0x36c28d8e8c92e7aaacef484bb097558fe6d89eb1c2fc3d2d2744245d528d27f51a3b471fe559264ea262e90a4d90f274ff1a4ab41c0fea9528d255cbc874fd4735)))))))⟩,
⟨(b 111
(b 82
(b 196
(k 0x38cb541d0f31c8b44c205292d58e22f8d145595cd292f8ee17370cadf2a3256b9a62769ae89a0e5291941d233b4e1a88ed3dd19134959492741d534e52345d0f4667a97)
(b 156
(k 0x21b3308ce3d3661a632b49d05093a5ca3a189b99c1d3b2569da0294a66a9c3c09528cc54626307434f74652e13c10ca21d8fa94d24f715d3723)
(k 0x8ca5ced0ed4b92b172652714376893b7ca35ad3383b5c8386b2247d2aca12d6621ff59145364aa0b0f)))
(b 73
(b 185
(k 0x122d345d570e9a7c1cdb46d2715638912c70a9bc6370f08b4c942379864ec714b8416a24f4f5464db8c225464c98255942264b525d232f)
(b 155
(k 0x10d95a16f90974c4a31be0653e0a80937230d71f946279862f96a4d95b1712e91a5e5e9be4d96b1b)
(b 167
(k 0x2649b01f8ee94a5e750a47d4b9364cc1410d2e46c4a486bea5ea0a5ce26095681)
(k 0x146751554cb04812850513d2ad137aaaa829033115622c2fa5c9b3e92216a37bd48350c3449ee669a7a5e88da8d274f5c617b592052948e0f01))))
(b 163
(k 0x25632b51c48d936508f24589ebb4faa52243b5194b88d9c5465592a89a042b4e2419823e912508459c49ea24c128483518306a72b3b47d20c7f9563e98250a273d23687bdc87c652e75)
(b 154
(k 0x12f48d5a7ba5641d3d3b404ef49c465c69726c4a5c607f274b9ae809371b06f254813dd1997a3693937132d42b48b26e9e12f052648126e26292979385ea0d6b07)
(b 190
(b 79
(k 0x912d45ea0c49c211947e37a5c4512e568de2ba2c8d9164ba5e56860a64891f4bea3)
(k 0x9176ad49722c791c5010834b96a20c7715d4661a0435906168f70caed948ed41e0206fa7c6d229908b20cee3e92e8c9365088da8c6b26ce2a5))
(b 199
(k 0x76a247d1c4f72acc70faa53d4b5097b047d4b96a226891947d51a047b9da8c9ea99131409223797a5a8ba458fa20c711f54a4d95c4f5074b8757695a529365583052e269d4811c4a52ae3245)
(k 0x80c3d06489949b0ad52a84bd22495)))))))
(b 146
(b 199
(b 103
(k 0xa51946c2ab1b435c6899f270ce50f038cf5c670bfc4da0689a168dbb44be3685a266d9b283a1e4d9e40870344d1b9782babb235cc3852320ea31b7182ba6d3d879f265)
(b 107
(k 0x799e92678a62479d43ea7a3ca048904c552754b9022632f47838a93394991269)
(b 83
(k 0x46dc6839a5ee3ace4793a4990525a9465491215b0743db26523685a6e6d9f2ed)
(k 0x4bb1c4ba4cc30654c8d2a31ec9b2d46f0654491e7f8f25a88da24714c54660838a5c8b1ac83182388ca692255275))))
(b 163
(k 0x14f098aae369e94a4aa3290b8d130a9c665612aad89be4478ea3e9564a98317)
(b 190
(b 103
(k 0x26c832b8f6e310d7fa321535d26cdb9ea928084530c9b1edda5d11999a5e85a368b92e6da72e1)
(b 79
(k 0x2d47d2b4953dc41dee5496a8ba1f291ec910935095a4b84bb8c41cd623886ad2f6ee87cf501)
(k 0xed264ab152189c222932f70692ad16419225096a27ae343d363db0428a7a22aca1c2ad284ba948f695)))
(b 82
(k 0x4cd191bc95a5f072d48f15797a66b7c5d1331c4cf470f)
(k 0xb54a974811224a91e5ea1e75065459c2479224092a878f2a511b3a93d42d19225827ca2e7092f4649b41d0d46ca152860c652f40c1be5e7cc4d3148495a26a78de97c1c3851f17b5a1e69)))))
(b 161
(b 199
(b 103
(k 0x10c9b0da3c9b2114ca2ab072a52d36d0b44d1938bdc2f8ca6ca0e41a2c2f8ca8397a41a644da5e819f2898b49146d204571ed2d838b9b8e367d)
(b 83
(k 0x4c51b519525d05e90d7354a36379d44bdee81ae612ef783a0420caa9188aa98839bd1b48c94914ca41cf699)
(k 0x54a04329228c8aa418f6993c420f03448ca7b84522d465a8973dc8b5485e9151b1bd3275)))
(b 163
(k 0x6f60cb4451f487bdc4f606a5)
(b 190
(k 0x27a5d114c505af71b4554756507d1bcba40822c6c6f1ec83464914c9eec110f969528ca7a1c6f713c8f2b44b95a6fbb883cb498a5a8da3345449d445832a8c8322e363d9ee61936a5)
(k 0x1826f2445111496a94814ec44c753eaaa2ae9920d07609d244dee3854a7b))))
(b 156
(b 167
(b 199
(k 0x54c1d1b464e12044c61ea893294a0a81a334d1058795553d734ae0e0349f6e638a94752648128e3739)
(k 0x405be98c6c9ca52ad9e252a7b2340d190978d88d9e5464c8f66f9e22073d093c1e727d3c6461264dc6d071ec0caa93ea7a20b39559e323bb91c12f3928c6540d23464d24c8f6e1))
(b 174
(k 0x80994d9384284baa529e959129e9b2708a546d2909ed258274c6505b59a495bc52f232c49c27fa573527a4f54f8cafe988ff51453f1b3d4d60f23)
(b 97
(k 0x1a4df48ca530495142ab92a9c8f70d14550a9a4a91282c644e6468db847090d55d39384ca3ca9a9da3335)
(k 0x3d9742447b4f4ba95404e9304414c12e9129a9c2228da69095a79461f47140457224955483fea2414055675123709fe82a4e879b605f6fdce0237a7a06f4addc892ad353050f8ca573b))))
(b 116
(b 176
(b 199
(k 0x1a49301a4d68b549122a4f70ca7d4b90649922751741274192f397ba94b50d9329123e8f299)
(k 0x2adeeac9322e94a690c14c92a40cba529260df033d5132d513230874593252926236509ff4929f2d4f4ba4b4992d512df))
(b 196
(k 0x3aaac993dc44dee4ca94939ee89a66a8c8c829826c825e4e99c4d1b7ba1a9da1e6921a14d3b25e36918752ac993de26df)
(k 0x809130828de2735405237b942449b26092a70c9c49d3291a5689be49ac3c7cbfd030df8ca6eab810ea97ba6a7a9c26948e4e5aa1f1b)))
(b 171
(k 0x1c31736d0f12f4ba1e0d9329f4a13049520c97a2e70a3683a950fa4a2c41d2e7a838cbdc24aa32879e303)
(b 176
(k 0x558ba44b5cad56437a067a9ef2329435d525693296b7c2ad033a8d24093236539264fa528752042a4d240d34990693e90252ce4797bcd437d3296a5e2469937c952955a3d86fa2c971eca36ba1ea1)
(k 0x8c91e37a02df48c4f43cf1)))))))),
(b 115
(b 117
(b 104
(k 0x3c867711b48583cd3e3687a269c90e570ca3cc8ce73941944182abc2155e4954f395234d5393f4f2f1)
(k 0x13d7894a73a3cb3224910f1649a29b8415a271579ea73a4c3251b3c50e0fae97a95e0fa369e24f1bd669b))
(b 132
(b 104
(k 0xf31b0ec732ccf120c85a3a8983cc051d1b6360f13cc6caf879d25b09dc6d0744e020f31b87a0a8e9d28b)
(k 0x1ce830878ab1d8d91a32a02458511bc8d37c714e8f21e55e933a4b3062c3d6e0d6b73a4f22370142ce9379664048d1b4e91e50d2ce0e21f3b23a1444351e022b64b4ee1f1b3a5069f))
(b 112
(b 111
(k 0x44af4a929c7918ca502f9f49680a7c07953c6cb66f972738968f23a1eadf23c896594e529ce295313c898b9d1b87a0c9b)
(k 0xdf2943897a8692252cece73d4e510754a7621aa509f6591b1d859e287bac9b0419759673936468f2c9087b9c9b1ea33a1f0b4ec548fe87c6d062268596cb93950d4ecf2a7))
(b 147
(b 104
(k 0x44d0b05b89a2e87a0e16e167907142a169291274b143f5018ba2a859d287b9c086851fcde4e9164e54f41a1e1f6e943c78c04f23a46d495352251b1b)
(k 0xd69f2e49b1061018dc74f13951213f151d335504653c4e5388369125b9069f037a4d12a596817a5f4fa244113e808f23791a879d271194e72de768b043cd69326e363c98a739d2c9))
(b 157
(k 0x53bc51541d0b08b5e93b434eb3153e649721070b2354f1d26caf15e4fa5a11538952bd39d166493607986a14672bd054954f010a7415ce48ca78698a4d9be4f89f16c6f1ac873151ea5)
(k 0x2b70d1238a939749c4af2f678859c3e1a9b9ea57cf432cba2d8ca378d648d0b3ad7a57d3c2966e8795e1d35b2951b2bec20e29f2cc86a94afa7a0c8d90e57a9c43d2342a0a52a6a8a9d2e7))))))
(b 103
(b 147
(b 181
(k 0x2d8f6592169b10c7f16d2c8fe32840c2e7e1470f3ec6c3e96a51ae48b07d2cac29a9020a72eac32d5f4cabf2a4c5)
(b 104
(k 0x10f3d98c8744d0d0870b10245c6c2d8f2438f64d9fa73ad4c5216439fa83ae43c89ac6d1341d0e8e9cebf)
(k 0xfb2e4e72fcfd41c5aa82509027282ca8d7e435725045061e81474790865ab950711b839ca73afe5a7d08796907174fb464e75f9524bd4114d5346cfb28c27df631a5e2124fa5d0f3b5ba2cc5)))
(b 117
(b 163
(k 0xa9bf425f217e90e75a462be1e1f6a322d2f43e373b05d53ca78d9471d4143ae4296a0a0f243db68a05d5bc44b3324a74b6371322e8da5e8e9468984ed2f174f5234bc7d16f134dd0e0de7b2e5d709)
(k 0x16108dcd4fa4687da270754d2f39cf343e5a0dfa7c6ca342d072363ae92bc2ca3a4391a6095e369cf05))
(b 112
(b 111
(k 0x1cf0f44d09127579ce2bd3a46c1475a268dbc41075585864e05f682842ed65b4bccb898af16c9b46e130d042b2c43405112061a5193b1d)
(k 0xe728c792162e81f4361e4387d106438f6c91852d659460bb113cba49d087919fa09f3b10c9d3f4a326ca7899ce4ed09474b939e1e0839dc745b1e52d32636f1))
(b 157
(k 0x21ca32bc438fa53a2251adcc90759ec5d86b0427caa538ba3c916c5)
(k 0x1354761a829e213b05579d6b30b7425e28e8b944d09759164448125b07274af10da09e24ea164091709075a0c82408faa0c7566a3)))))
(b 109
(b 111
(b 117
(k 0x29e627d0714b94e429364791b0507d9c6768994e84936f1)
(b 96
(k 0x5d276128f071434699e89d8a85a808829691378b44dd)
(k 0x24e8334442e4e849e289a3c24e831e48d0789f53621684c14f141c3d6a6d28c97893c150d3c56a99843dd689bc4e14cd0542e1245d0149d2f3c44ede286c3da27b)))
(k 0x514974050523c80a1f09214a305550597b44eb388fa26afc395924ea121cb55504f14d4dd4284be5a53a157e82b8482a1ea29e251a2a20b0b3f5ca93a26c5))
(b 112
(b 111
(b 163
(k 0x11d5ea6e9fbf5234250d17e5e94f13025f412ecee1a4d87ec755b1434bcf73b44d4673c3c1e5a213b3ab461e7d8a33eca726d7e17a6d204890e25f3263b1b)
(b 187
(k 0xa11f427cba8883dbed4675434282711053182992690625fa342f8ba38a0e4194e11edf1ecb93acfd7a874b7d7a0fae90c49d2fd4681)
(k 0x2347539c6342d0d2753d21687a262fe360469c61ea370a2a277012061afb2163a8d26e912468f6a293a0939a48745275132360205b2ec6d3126c7b4361e102a31ece723ca726d7f05)))
(b 119
(k 0x8d9ba8d2050d4b4f53acbd1d27597e11aa32441a536792fda2fb2260a3b0cec9b879fa406365e9ce1e4bd5fbc451b942e9424187d284488fa4fa349d2fd462fceb5e9eb1d)
(b 147
(b 181
(k 0xbf06540ba5150ca9d10b9fa8a9aa4a5f82daa5d28d0749e6168797a41ca9284e943e8a2170f3a4b951d35738e751d1d43c80ba63675)
(k 0x21483142438a13ea428690d64a025fa34bd11d859fa5f8eae50e9345154b51a234754d48da16e9454fafb097bf53b87a027da128a9e69187d404a1324752fe36f1))
(b 159
(k 0x28ad15094e2629dc6c792fdf696854a8d0d21cbd8e95b4ecdf42c5fa5a86a3a54c6e228d)
(k 0xeb89c04979d70f1113a9a284a1e409d6bf2768697a7e85f1c4a78dc744753a72a0a3a853a8cdd324bf21c7909d2fe3a7da0b1b2f51ae1)))))
(b 111
(k 0x1d71d0fb748f6848204f68341c5f07b0d92e2f9c63aa31ea3ca1e7498a5192e20cf51e50d10d9dbacf6d1)
(b 119
(k 0x2f497214cb23c7b4b4f541c1071d518f6eb1846f3743ec81434e51bcd646942394a92858a2364b96e6b10f3ee7683519ead1)
(k 0x1132f9c22367ec75273958a8588b7492ea30457e9f67490a3a8475e73b445071d23abece545b541e2752341170546ba49768a1272846a36e9395aab7)))))))⟩⟩,
⟨⟨(b 173
(b 115
(k 0x46c4edc681a7e87a1612d4f5456f94cb58d92c4ee368487ac693a7386fb8e8b6510e84a4323032d150e5e8a22c8d25994a62885d846548d5313d2946c6b314594283ced72343d0b47d03304f339)
(b 107
(b 190
(k 0x13d5ea9b2d10f4f996829d65a90f39cf63ad16116f34850f391364f8fe379be5a9271b)
(k 0x82af54554c71cec106771b1e68fa1e132df2769f4fc93276878d9d64b043c6e3e49a1e3d9d6a313f8296aa3a5a79a068fa360b2a9a372d23f1925687c161739))
(b 119
(k 0x16ae705d969265ac6c4b53a4baf44151b4f8f6459d6a3)
(b 99
(k 0x21cb53ac21dc691a3657a165ac1446e3e9196a8e9d6879c659)
(k 0x9c8f242abc9327c9913251b221465112d5a936a4a8a792c8465e675a5673a528fce44f96b1b38ce2b314e5f8f62e87596d0a5189920c9b096c8cf2871052aa8ccaa5)))))
(b 117
(b 107
(b 88
(k 0x9cc2d1321238e429c8d68d8beb8d1b4dc8c22ce24d8aa2c855888829762cb44559ca323d9472f)
(k 0x5e916759ce358e63e98c9b12c9d294a70d63c9363e97a215166f28c48d2e4e9ce519ec379a24642163263444310718c8e6593ed5e518e307390cbdce0e46913d829f68c9c511274731f57a93))
(b 83
(k 0x768b29337c87030abe5e859be3ccb4222bd4a4b52284457a97a1243d8421d7a4d96aed408499548739d694d4b29d1362c9024592eb30949e5320d63cc6cb5499664d8cb24ca72d49926d0ebb)
(b 99
(k 0x1cd6a37a047b10f8e91343e5a7390f54d2d06f859be49c6c4bd0e499bf618c855636af5a410f2f8da1e7c9bf610aaa1e5e7596a6fd16220579de5e931ceb52464ae5e8fa1cdf9096529)
(k 0xb116454ca38c9d63d9da4292e10b42abc3da8cbb29ceb38916b321c4d0c20ee428f2931bc53bacdf04d9847a872ca9499))))
(b 181
(b 107
(b 185
(k 0x12352a3b3f43d2527e7c9233e4f3751ce4ca365794b39)
(b 65
(k 0xafaace51521f6148424e1e5292ee712fc8a2ab4a46908799c94b1b052cfe3e90858d4ae343cdb9188710e3c946528f630d565f45)
(k 0x92cfd475252146ca483fa94a354c6137c5d65697a72246e3a2d24635508b264820c67f21cb1349392947b3093b0508745852d85493c8c2bb)))
(b 103
(k 0x184688f64394657849b44831ec7f22cdf8287f26d76651767d46426d0b48c6325c8b20cdf6881868a87154f67584da1c8b1e47b24d4659)
(k 0x8103ea4d626d9164d8b11f532bb25ca30995a94e4593627c812c47b2c92e0f69f3eacc3da5e5e9d6439762d4312bd551553bb6cca0af6d96a813e85aa8c971d64f90e599465153b4fd6a5db6cb29d)))
(b 189
(b 85
(k 0x4bc9b24c992f487a3a2c90e9d1263ca3a878f6bb0f64f96ac1)
(b 77
(b 115
(k 0x8729cb507987a7c9b05e8dd0a4589f38d2f3c9f2b1)
(k 0x5e9624d95e852647b25ca72d4651f45247b919be13f232d4878d9f251862d258d4751b39c36d0f8ca3b615165e23b1b0e78ac64c5514eb03dcbceba2c1672ab))
(b 109
(k 0xa514a141499410a2955c142153915556528a3191394398a968d23e8559e47b25d4a236d137ceb2d53a59)
(b 115
(k 0x9939c24d62851ec3453e3d932c50ab4fa1e26982314b279)
(k 0x9d2c962a32f4a7194792647d0d6688f2628629650a13ec151a941bf1b4e549586d246d2f0131650ac52760a17a8521c99031a1e46759e632ab)))))
(b 109
(b 185
(k 0x26c791c4a713e0d49b38acc930e28525c3c9daa532c25a774290221c9720cb29d097a5c8738897cb4554549c93e4394abad849d3c8972c47b30c4f3acb521c5127229ac21488e38a7d0aab)
(b 161
(k 0x4bacc851f409a8528e5aa50b240a0a528474f7611665a9d)
(k 0x8ad542ab2f5594b2d4f4a29663e93a52ca57129296ae238896a947197a36196878632d206c30912e9698a828fa12f2cbec8721442c15561972d28c854154b39)))
(k 0x3acbd10f76a74650b15194e2d4ca209164c93a4b8fa6f83da1ea3264e729c9722d29314e2b30714c936879da4593abb10f8d97a4b9164d8f6c1)))))),
(b 159
(b 188
(b 154
(k 0x1bc8d26ca1244bd1fc9f2dc4553938a0ea296e55a2c5066683849b8e8a9c8914e6aea71555062aa5aae85a8a63a7283)
(k 0x222eb27c31c9f20e8e14a6f3aca327d1a0f137c2d374b05bc46e313133515d68590705))
(b 192
(k 0x1111fc7b20ad1136cf22c40e86152a74d5051ecab698aac4d732ad4b41622c709b539a24582eaad5246a0a9f)
(b 185
(k 0x7f83a225ec2ce31477e9b6c727c091be94a711768e4d899a729f9c6224f45d2f4b7469562ad3eeb)
(k 0x10588bae666fa17073f5031d61c64fbad0733cdb9986fb8e6b1315733e0e0d13dc1d1134ca385a069d91326c570e282c4489a7a3f9c68d2ac1e46d55a7dd72b))))
(b 175
(b 107
(k 0x3d916ba8fe1ec8b1fea29695418d1609b3331caa712fca527e969c6699d65fa3e0a7a89a65f9550e7793f1077da4e9f47d166d06d4589a579a68fa1441e7e265c621dde1b4855fa3e2226f2f51675)
(b 77
(b 162
(k 0x9fa56eb334f949c1179993b1c83)
(b 207
(k 0x1334ed2b4e52722c15247aea3e23e351544557885a9d1f66d55350d18b9f29f9c6958af3464e968490c63e4d057d65529ca922a48d66a4f3d)
(k 0x3ad44a90859ace48ba3ecd0a5aea7234cd146511265595352d5451f2682be733b2951f544e7aa829672d14ed3f38cc733ce724e67d467b33)))
(b 101
(k 0x1544912a7a36d2419c5532e72af0d12497ea4a5a13e6d2352d9cbec585329692d06427d3339444732a6ba579351f)
(k 0x3bc7394f3348c9dac3274b41329f93a2296a465790a4d0872354e428624593e4c828a2c932bc24a349f09ad543518a66a2b7))))
(b 183
(b 71
(b 126
(k 0x152fb8b92375976d11bcdf4fcd34b4e3)
(b 162
(k 0x7ca3ec71418f98e4fb7c234ea579f6eb)
(k 0x26ae347c8327d0748c7ca0e13b6fa2666d0d078f9f68b0eb3f9be7195237cebc391737d066390738d1f67ccc1895e668da7d8b20313aa36821c4cd4f4fb5d8d137cbd47ccf0e2c727d5345)))
(b 107
(k 0xd4592a4cb28433516529c43ed16438fe579b42bcba265712bcfb529e44666a819d6851137587f38d367c9de4b51f6f888a4c8b21d5275)
(b 77
(k 0x3e452e3e9d89326c7b22cff68c5c54a3ea090a1a89b23ea72f4b13a94a57b7c54aba0a37fd2c673bc8b3a91a26c872c4931b55eeb27a3bd1f37ca54f5353a872578f2c7)
(k 0x2a4e729d61294af13242a0e9f13227afb489266595e3c871bec6720c8b1e4931a8af4280fe8d3da9c8b264a30795394645cf4eab7104428daae865cf4e350d615154d4e5f6a1))))
(b 199
(b 71
(k 0x227550ab246a25fa822caeaa292b3e65a207074454554c74df)
(k 0xaf28c75234852c4c72444990e6388aa91557f806c298ea50757fadc3c825b13439e51d1b48ea64fb2a88a45d1d24c9b37cea21c8b4750aab))
(b 207
(k 0x5489a789c52d4753d3342bc4d284b7aaa7a853ec1531f859be958a92de2ea0842ce77686b558e9d445e7296a227198e1527dbb51147d6127d3d5241265a5493e9eabe3a65)
(b 215
(b 171
(k 0x2968f9c423e7938942af27c85ae257a3e899be91a14b723a88a468ba3e23f0b475170a581c8cdf444e7389234451747d6e75)
(k 0x23e91a172d09f294d18b8af8fce4ef38c3b50665afa1512a8e3493b4cd529ce0cb5d29513465072aca5d44e73ac753d))
(k 0x14b83e156127eba55a7aa0a9266c753910b47d4e19665476c2759f68c847e26d33c4e3c2a7b2d2228ea82a4956ff)))))))⟩,
⟨(b 186
(b 117
(b 95
(k 0x7712ccb13c0d06ca710c87084d24ce93a5e439a227a6cfd0a733a169790242cfb3b90e5b)
(k 0xa726c99224910b62a7094ece64945f3a50e04593c0cdd4ecd1264ee9d0495324b398b6225466883b935368d10b5791a0b67117c8d5193228c7913d36b3))
(b 187
(b 190
(k 0xa343c9d32c4053a6e9968792c275129b)
(k 0x66d5c9d28c8d19cd1324cb3750f0897a9663e9ba4a992f110f9a91a80a8e2988797ce92d93753444445e67899a808f343d03144c9404973b0f59aa0646a030b))
(b 159
(k 0x59d5cab514dd041c04912056612e230929cc9)
(b 173
(k 0x2a49d0f14e91a76d15752ac28ad1669fe4e9bac1454cb1f69da462a61d896469cc7f16c16ce273a8c3ee1e4c8f29f9763aa0c9b98887c2d414a4f1848196e725a0c771cc5b26e4eb3)
(b 180
(k 0x8166d14914449da1612a97b74ff344cb3041b55e9d93eb3335f691cc44e89128d6f4a99a0af9ecbd0b4ad530775793e78bed6709)
(k 0x1eb3513134496a9beccb04d9467919ccb274960e69ca8e6592e127fa250b))))))
(b 178
(b 126
(k 0x29e3ca7c7f20c8d11a4e888c9d3ee713a871311f5fe0f6bf43d112c4e91fc917ba5443dfe29812e767727c4a8ea469ed666485327c8720c21e5a489edeeaf)
(b 196
(k 0x2224695ea902dc252a4c91a4dacc0ef092d9369d04aa1cb69b86e5e9cebf10346a1e7da6a5798274887a44790774eafc7b7b898c448d1ecaf074c45063d8be57c3c3490246afd66a3)
(b 116
(k 0x7babd3a5b27c833347491a4c97e4493a81982a3)
(b 86
(k 0x1d29527ea7a6eff264469d2a933418e80c46aea2895b9d253b4accdd454c53f878accdcf74fd3153dfeb3)
(b 66
(k 0x98c454f54d0f4ac43eb296a23371fea2a9e819ee3dc3de5a94bfced2767e2071193dac16695244f688952468952cc8d5183c9147d07d5fa353613b112cc94bdd5f57)
(k 0x1667b19c10cf666952182a291a7b26d6757))))))
(b 170
(b 196
(k 0x4c4689526e93a12aa3394d14c4f74e57f115143d9462cd5ea397a07f638f7114ad474ac2417c37519a2438fe4453b1d057acce7398fe4a89d254f60af25d4d3b1ed470f)
(k 0x9ca4a889633f078cdec27ba5613598c54146c74693b11b596c3ed354c61e84a8e958b29cc5f2c4689667b0eaa388895bd49510fa98b6a32763b5710347547ab931494f7455299fa6ebd))
(b 180
(b 98
(k 0x1f75b48d531664893a54cfb5fa4688a543daa62745b97abcab85148d06a98b6a3)
(k 0x252a1becff3dd2f5fc06e8359922166fb4a8fa6391a659564e94f3756c4065211159bed2a819ee28697cc49d27caba5e7b32dce1f67b1dc6720c5b32c398f648cbd5f2b))
(b 174
(k 0xb79f43d53a4693ee739899438fe4a83ca7c6d2bc951fd0610e4ad14a72449d0774e85fc452a53bd4b72b095c8c5b256ae57946a184967ea3a4f3524f1117f23b596b5152318cd197a6cbd)
(k 0x549cc84a22b32fc6727414739274f5ab83ac44fb475153d509212809f633cae4e7b0a3979967fa1249d368eab60bf1b8ff1142676f3)))))),
(b 125
k0
(b 169
(b 111
(b 149
(b 186
(k 0xd639a448d2a4892045b29c6f1328312a4c8ca249123595240929404e28b1314bc5babadead8fe05b7bc2d2387a022ae6b20c5b5152393a6e8f)
(k 0x85bb51748c22d0b479625393e468f616c531ed1271b14f514a7ca463bc8b27c8d05d459de9187af442e6e9497e8ba622c91262894bdd113bd2295))
(b 161
(b 93
(k 0x7fcf45cd3d3890613d85c3d2f3ccf945d2335ca4f70176768b16c731bc833891225e6b16c831e5174796b1b12947a7ac52068da4637a265a838a2c879ac6f20e76bd)
(k 0x5553d4052d017516a91ec8323ce2469024488f224715fca4266024482e9a501154358a097516a938845a9c8f5fc6c2028b1fc1e54a80a648938af4c5))
(k 0x1e7290d2629ea4c8891c4f528a955f97ae108147849d1e45c6c4a5de48af4e20e2955fbdc43da68d91e3dca71ac8111e8902ea2c9f1ae366986b27c3493e8b5e9c55301)))
(b 146
(b 105
(k 0x34a2c7324c9f10f4688f3dc8d22d0145e364f95a9b9ac89bd438cb633a1c2dd014d515329da98894adc87c050b445152add227d4a26271609e41171327a80a0a94a3d3b8796a3390e9b9c6bd)
(k 0x4d502488e2449327921e48a6e9507949932f50295c2653a531224ab3c838a9535224ab8d9ee13da2a22e11cd1b245291ec8d4a9eabf21cbd))
(b 116
(k 0x2066cbb4b70f73b56e994444c9de2d8a611e43c6c5b2228da76469e6ef7ba06237013b513364ef4148d8404e31bb5a4646a5ef74443bdb21acef114e246a221ef1b3b523455112350580ced16a9)
(b 161
(b 123
(k 0xd92fca716e4194ee91225b91232a768d8df1509f5b94a5497ef7)
(k 0x45a94a90a3ced311bd164d51585982790a7328d6569de0bb55294914d46526515304f3290a5538ca459ee3589894a8a9e44d4f253994c13dd531b))
(k 0xa9052cddc246afc910c551c6f958c53d9012a4b74a495364874589da9c934acf308b1e4a72e90ea924636e3)))))
(b 149
(b 111
(k 0xa723c9f294bd2fd1b1c501524398d6043a8c6c5b478a8af516a9088b9caa8d9ea2f456a66e70558dbd6a252a64749f287a360f6957192f43cad739eb29)
(k 0x43d1f4ab4cbf39d1b2f411ab7404e93fce78d93b34ce33e438e027ca2ce75e9eaa9))
(b 113
(k 0x2368d3fc2753e2d8d67791a8184cbd48d1ea808e29f45af4ad0e92751a7b9c65683a4ce549ee8d48d8a1234eb6ca9495ead3)
(b 117
(k 0x2b6f739c1962245c048d3fc08988b9e5252844ab51b22ca7809c2b3)
(b 105
(k 0x46e52f7252a495698a3ed33fc39c8b16c77c6cf538d664388dbdd2b47c778fe479124ec449948c133117ba2d7a02dd4ddf2743c8da7d1f45d231ee6294e35a34f569c0509)
(k 0x15159a244d1948d9a64e97a62bdc49512a4a9a9cc04ab)))))))⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker2 : ((((ClosedState 279 (0x240004102000000000000000000000000000000, 0x888a3ffa088800000000000000000000000000000) ∧
ClosedState 279 (0x80240004102000000000000000000000000000000, 0x8a3ffa080000000000000000000000000000000)) ∧
(ClosedState 279 (0x48004500080000000000000000000000000000, 0x82493ffa282000000000000000000000000000000) ∧
ClosedState 279 (0x48004110200000000000000000000000000000, 0x2000000083ffa682080000000000000000000000000000))) ∧
((ClosedState 279 (0x440004300000000000000000000000000000000, 0x93ffa082012000000000000000000000000000) ∧
ClosedState 279 (0x850004102000000000000000000000000000000, 0x483ffa080010000000000000000000000000000)) ∧
(ClosedState 279 (0x240004102800000000000000000000000000000, 0x808a3ffa088000000000000000000000000000000) ∧
ClosedState 279 (0x2840004102000000000000000000000000000000, 0x493ffa080000000000000000000000000000000)))) ∧
(((ClosedState 279 (0x48004110000000000000000000000000000000, 0x83ffa6822a0000000000000000000000000000) ∧
ClosedState 279 (0x2000000048004110200000000000000000000000000000, 0x83ffa682080000000000000000000000000000)) ∧
(ClosedState 279 (0x48004520000000000000000000000000000000, 0x83ffa282280000000000000000000000000000) ∧
ClosedState 279 (0x58004100200002000000000000000000000000, 0x83ffa692080000000000000000000000000000))) ∧
((ClosedState 279 (0x2000000048004500200080000000000000000000000000, 0x83ffa282080000000000000000000000000000) ∧
ClosedState 279 (0x440004300010000000000000000000000000000, 0x93ffa082000000000000000000000000000000)) ∧
(ClosedState 279 (0xc40005102000000000000000000000000000000, 0x83ffa080000000000000000000000000000000) ∧
ClosedState 279 (0x2000840005102000000000000000000000000000000, 0x2493ffa080010000000000000000000000000000))))) :=
⟨⟨⟨⟨(b 167
(b 107
(b 154
(b 196
(k 0x186af54c54d1b1ae62113728c26316c935e8fb18d475052d12783a268f8c35557a5c3595ec71097d92612a61a5d5e989134257abf)
(b 186
(k 0x40427d715892e3797a689e6fb2fc2a64e5f90a4eb1c4c5624b9668a98e939ea99)
(k 0x9327c9745491bd431e3e5892a95863c15417a8a9c7cf548d413ed4580c9492a5618ef391bfc17f4151c953ec8222b475052d1ec974c84060a6304d588c63d92e3cd044ad7a938f62f57e80bee8b07)))
(b 148
(b 196
(k 0x6b0bf1a5234a8635ea5d1d43cb531cb590e8ea1e9198ea30fb25546409927b043a6d2e3d946af)
(k 0xa34ad1f3f42f68303265530752fc6f4d8d66594687851a1c6332c993d82753689a1c81a26752652f2331c207254cd2d455399e895a4a9cd14af89a1efb08b5e94626cf37a8f71d))
(b 169
(b 196
(b 100
(k 0xe78e97cd33f51b071518d669966c707e86ce2468b22e8fa3c9664aa5c1555e1e8c23c88e9c56b44d46599ce7b)
(k 0xa307f519a24b9ce8da4c6f1ce4d9464597f2317e146bf11d613447f498ba5a9660e63faa4585faa3639b68d12a4b99a5190e6d96a63abc32d26618f221e7315509045131754659895c55ce7b))
(b 190
(k 0xf3040abc8e20b5524d134fce4cb34c54d2a13e972fe8b0724243a0a379268796a24ea96397f1b)
(k 0x17a3d9968d87ec15214f52f272370f152db44c23a59a34be3d95e13f8f2be76236732cc7b36cd1a3ad42f6068295e6d9ce79a1e20b2751cb548636c7)))
(b 157
(b 196
(k 0xd293031a2d2e9f04ad250a27d3b4b946618f26498eaf17e51a0a5a90e919b63d98e8a92a0639ec152d4555f61025ec6931be0e20ea33d9b68a96a63d4c4ad268193e939fae7)
(k 0xfd44d033e4db41c12ea33fa7e499f26d9ce5a87ac1ce736d3f231033497e4b88fd7d474ed46c7))
(k 0x7ad1c9f39cb31ed232464f967390bd54b4c5f97a4fa421029f2354691cbca49ea90851a4e464851a59815a7451c852f4fc6c4e52e4e89f519a6af)))))
(b 157
k0
(b 99
(b 154
(b 124
(k 0x5392f252bd2f16e7fa0282b3cb521297a3e7a89a82af482a3e53a5e2d87aa151622b3b12d4cc9d2f419931b)
(b 117
(k 0x27b1b534ff282505655365e8fa464c8b0cbd414a4cf2566a46934751264b9062132f47d7b3b)
(k 0x11f3d55341d2935c30e5e3aabc3d4ea19f25136822552150481214bd33e5e23e76bd56133c794c532971413d5065ea366784557a5496f254cc04b5)))
(b 148
(b 196
(k 0x136b52f4cf0bd90a5c117472357a12e7d6782dad52abf3242d52a649165b9ec1cc9b5a90e5e83da6c7720c6b14ca94b946af)
(k 0x1032bd6120c3d536959174120f53264c72025f98e4bb3c25e0e3f91a5496a7fa0644cff41ced5f8ed63ca43d52b81a26a09418788196af58085fb3d1347d2931dfe76cd43d495929da83889b3d931d))
(b 124
(b 196
(k 0x5f902bd39ccf27cb31ecb728c40d6a418f64b946af)
(k 0x3b4bd28ccf4041dd5e8fa4687d852154d293d4e71272d8fe51a0643a5224e9916ca340d7a28f2747deb25020a8d27809022772748d7e126db54d237a83b9cca320d5f1b))
(k 0x3fa653f1b09f7aa023d4bf4064a69c9c93a9ef923a80a371f39ca9a42a097e57848636512fd61a3c3c25cc225ca312b89a1e7b2f55e2f45be0693c945907f0f39d7f2f))))
(b 154
(b 171
(k 0x4bc8d1379a0e58a574146c27c9779b1c5792e4a992638972557f2f)
(b 91
(k 0x1c4b12823ed395799e3a9ed1b2642be0ac70fb83a26bf0fb8da8301)
(k 0x2555e5b9ea80cac850af4aa528da027a9f25ba5cb50af97a36c7085a096a409ea097aed04415394f9364aabc92bd4f612f2f1d541414c720a679eb4d5f9f499)))
(b 148
(b 187
(k 0x22c9b3d47b44d030ed4be1e898899ec4d2549f235033252e7aa02cf)
(b 171
(k 0x7eb1c83a6a19f0143c57a5e4689d049501ed2abf4e48bb789d8f689b3d291364a952af4b98f2f)
(b 91
(k 0x14d04babeb32f4043d9464aa2735097978ea63ca45f95e51a529ca9afb)
(k 0x2bc4bcf625e5151c3d290e2c73d43d833cf72f3896e7aa5c1f6a38399f010ea40aba0f6957d8812bd093cd1f3f5033d66a1eabf1ecaf2a69a7d))))
(b 171
k0
(b 169
(b 91
(k 0x1019d9c4db2543263a4095e278fe8093e40db6254a346e1eb521e8da0a6d9ce12ee72bc4ecd640a8e5ec7)
(b 187
(b 100
(k 0x81026e44f62365198a54a90829ed5e409f41355246e024892a1e92f41d0f1f66271)
(k 0x2025d24687a5e954d4e70978a52a389025195248abc2d6369487157b1c87a466da0a939520e29722cc91d4a32047f2a4994c65ecf))
(b 83
(k 0x12f5f9b69b22c97a5c8125ec7244a9055578829353128298cf4e248a7c25ebf43c814aa36638f34bc1c67297c3cdb31d5eb5)
(k 0x1131470f324a90af87ad422c9797b1c4096e262514aa5254812f4197d552910f9894483c04e29f))))
(k 0xf72f87abc9522cf529cef25c43c9e4a916bf2023892f1d57e8d0faa087d27c8528c972548d579ea80c7448dea25e8525d5e1e82bd7e9f9c5012a4b7469494d46b39c8107b10c734fabcfac7))))))))
(b 111
(b 175
(b 107
(b 165
(k 0x89bad01034c95d64ca3a1fd8e3da7480b344f5022c98efb)
(k 0x1014fbec5a93e40a223ad7e9507fa98f627a40bed114f97e27a8127c7b1524f8f640c04ff63a8c0719dbed119ea4ab084bb1d7e08d518f64f92ec74fe02e7))
(b 173
(b 187
(k 0x27e8363a0e4d0bf4e932519f61329d1ec854f99445d8e9f8fb8d9f28fa0e11b26b1dce71)
(k 0x7795e5a9c4bf264b70cf28ce27590a5fcf4134b7aea7a36d3f31d2744c27ec777a276d1d689cf4e28d0c728cdb0ea63afd1332841b3d131ace74c96a9d))
(b 161
(b 117
(k 0x53d9e4e9bc9928c8d028e7a711f59e4e96b0f0714b95e0fae72bd3a4c91ac7)
(k 0xeb264ef2d4b10af5a89215ea3234e27f9ea4cb1c2362239c3aa833d5848d444e24d5ea21f3d1d4388fac73ad5edb11763a8238809f8bcf54f4fc8d67b6c3d98ea32d55f1d))
(k 0x133114744bdf64693abf0eb3bce24c9ce639ea09ea7df64c91a4b9ce713d49d6dadcaf))))
(b 107
(k 0x8893afd3d51d09e9368a3ca224a8a322c8d2d5ce13a6948deaeb5240eb3780a5e8492a5f98e7ab7c4a8da4684fa37494440f6db9b9cf3d1ae39d3e46cc4e21ecc737d922a51337deafb)
(b 152
(k 0xaaa5445cf64d825e1e7b27c1fd2e488de3b8fa4dc4d174959efb1d4c709f35ad65784b2350127caf4da2247d2f4acb730c9511776a5e95a6d9eeb)
(b 117
(k 0x15eeb0eb37eab412346d4d44d523aa86d57a52679ea4bcc74a5be22c9b28c8d75bb4fb26a9296a31889b227b2341ee261ed6a46a47317d88d759be95)
(b 112
(k 0x712bc9509d8f71d988879ed1b6498efb3f5173acdf23a6f9d611b2be82d73ad1d389ea7399301)
(k 0x10f649ec3892a9f2352589a2efb1da8083dadd253b4a0c0626d7091abe02eb31c1c41c4ead727c9d234af76a227d86b93e3d99f314a87f02f92ccf46bad931d))))))
(b 175
(b 173
(b 207
(k 0x15e28c9346c970a38daa53e27c5cb51fcbd20e8f9f27db7c1471b498fe7c8ce4297a9fa3e235211d4d337d1154b1c52e2eb0a7629e3e7388ea3f439586322c9b4ac36a9695a7cdf47e0eeb)
(b 152
(k 0x286eb31c87ade4fa3e23eeb27c9d214c7b0abc5bbd44e9471b2768da7ee7)
(b 97
(k 0x3ec6193a3f96e388da5aaf5230c74e8ea3da4666bd427df64e8f69d9a2e7)
(b 75
(k 0x11f1267d90f172d4bd083c755e22e93abd3b43c93c6ce77d9de7a97a9f089c7d5e6897a7db7c5e9462f4a34ecd244cd16f851a3b07344e54ece732d3e3444393e31bbcdf4ed5eeb)
(k 0x2bb275cd1b47c47dca8d88db1e4e68a9c28d273958e6fa26919a29dcac4f9ca89a4668a4f070eb72a76e7)))))
(b 191
(b 165
(k 0x3dc5cbd4fca3b1cd128edf2223d9265a891b9c7b6396e6fd2c1b62e6f93a689d62a58e5f83fbac871ec46cdac76dd8431cf6759bf1f095c5df66faaa7581b5d6fb3349d8e98e0fb20a8ca9275b69f)
(b 158
(k 0xe512f72904b52dc75a8424c6b7596a3d851cbcdb63d2c2357e619163d90a4e87b394eb2d4871a4db61147879d67cc247d92e639163d90a04572d75390e5512054110fbea5f213693a9f)
(b 116
(k 0xbfb093a36a96eb4ecb53ec49e8e6993ac7065728aa4292a75875d04a136a7c51e268f98edf)
(k 0x9d88bad213f4a5a5eb0a128fb94425fa4f8979cd0727dd68f824cda43bf4209b697a0690bac235ca24e9cb952121ca136bec9db0a8c2be9f54d8eb5a76919bf1b))))
(b 203
(b 152
(k 0x27df745584e512b758f60e27b54d4723523205452fdf6a346c1472b4990e4f93a5a92e3db9c2d72b75827d3b1b34d8e13f2349df6f506b4f90e4992e4bccb25cc33d8bf3ad3602ab0e26fb69a36af)
(b 158
(k 0x8ba56689b53b2d47b2fd0f23a8ba764ee36c707172942889a21880daa3aeb96c25a89db94358f6af2753f2f)
(b 170
(k 0x1390899a2fb9cc5cbf031a7c6f3455e5ea8edf24eaa8584fb3da7c932d4d15167213f091ee563ed175fcbc9797e4be4e9ca22728a3c252715e84a7693cbd46c7)
(b 124
k0
(b 182
(k 0x12afb0eb06d97a7250becbfb0a8cff37c9cac26f8b0b442a96f4e497369628ea1e9f2fdf675abc0ca9f7d9be0da8b16cdf7597ebd13e6f9d68ebd51b)
(k 0x36a4e2e87bec52d2b47cdf4fd15475ca68a4e23a69a56e549e5e8d88eac2fba2a1f07))))))
(b 209
(b 109
(b 176
(k 0x18cfb4745bca3729a32f43c27e5e7589327c7b2d497319a28784f28d132d5f66d)
(k 0x3ac1b5f613ea324c85274cb30db72b29c9525e818da6f9de6da1e2c2d143c25caa9f255f62c4bf1b52f75c4c1f7398b8c78fa364ed092dcb544c95979a2fd))
(b 95
(k 0x4fd4495a2e89a3ae547d0f12f3da46bf)
(k 0x515f65f9cab0a3e870fe43a464bd234998e1f72f48d0f3d84adcb61484811f70712f63a0e879613f5077d9c53ea337c4acd25a98e12f4bbf4eb43c1b5d7074f85fc1dbebd)))
(k 0x979c4eb0a34fc8511036a7d46e537c9d31c7598e6fbd41eca33453e4e98e4984f98e979ec874b90aaf)))))
(b 154
(b 207
(k 0x25e58c4d2507b3f65e3aa0f2b0ea1f7134a9eabf036abd0a237413ad173ac04c7)
(k 0x5565f13404456268490a2aa955f8594da8580962af2aa8a892a2ae58384bcea7dd556345626282bd1d44180cdcc711580a565897e202899b4ea22b2b9798f1b0fb89a4672ab275a9a88a2ef5))
(b 169
(b 191
(k 0x8bcace7469ccf511d09097b9d452ec8d1b0e52848a7a92a9f)
(k 0x12b83cf4e736d49097c4d2b8888711e4687a37550aac765e6b9135951a2ab112d48d2bcdb2e857d96122271d4f48d5953e9513739e7a75a2e879e68ea9315))
(b 160
(k 0x2f4a324ccb44417ee788a4a4fa2caf12a58a3a79a1e5146f32d2f27caf6da6c4068a5ea5e5799611b0145cec5151a7c93d91a5e8fa964f52f4f89b578a9256232b)
(b 148
(k 0x11d4dcf52bd2f5142bd417e9ca638c6919ea8ea14595fa8ea62729ea9503db9545b58659b55e44c98d16228ea4626323445ea75)
(k 0x4f90f2326eba90a9293e8ac5cbd2d4e707ecdd5273b1c42842c4cfd4555e9281b4fe931bc5252a8a9ecb531d259b888a2a929d49f2bdcf2f)))))))),
(b 167
(b 196
(b 117
(b 95
(k 0x16101eedeb509a6231cd489a06bca1e8487125c510523e8822896c10f9ca4c870995415526438f649b0abc94842526378f64d4153516b0fb0a629d09ac3d1bbca7284887acd1b40ca33890946e62fb)
(k 0x8d82abc4d1647d20a12d5e9f4a321d253b91628cb240a629d08298e72408b2848336a72d41503b0a62ab))
(b 109
(b 96
(k 0x156aaa148d274711395591a4e9870516681126609ae31d66c913e2890a2e8b637c5b1f889b7cc60bab330c374ecfd43cf695)
(k 0x105254416365190e1470f4f986db0b54e946438c6c711f95a7291a2a79a3a4fe263f4b316d2b03f6093a0fd0255a8e1e7b))
(b 125
(k 0x2752661aacb511b5a92eb331c288d2388f64a9823c9024696a5981ad1a4b93ab30693f91a3daad8ea3)
(b 157
(k 0x1fb2d5eaac81a26c55144e60a89a0695)
(b 189
(k 0x4096e9d314db21c711ecb50b20854bc1582408caa314540ac23cafa1028e92e7ea4d465eaac1ee726d86a4f92e5e8314f6ab28cb525d022fa9736c3f53e6b8f6a3584a295)
(k 0x11b5598abe89d3ed093f50336d2a25d1b4750331))))))
(b 186
(b 124
(k 0x40c9d11a988b24c93aa32d4b30715193a3b92eaf16651afc3044f5668d194ed51860a8d3a6f96ac9)
(k 0x2657e58b7c7da765190e8e99e5a8872d4df32d535fbcc4e55e909929da3a4c96adb1f6335531fd3e5f9661f851abcfb3049d67932126fb4fd3d4ed6b0f))
(b 180
(k 0x4ee3a9d35ccf31cc12cc146c96397a192a32fcbda9a3b250819089d98e60abede6b81c58a4aabd9e595234853b3eec212e60abc952f4bf346a739)
(b 188
(k 0x4862b4712abf32481b1ccb5552b36d1d2ee63a3b39)
(k 0x4ad2536d3b27f153ecf3424196959c98e76aae699ae84c8d1d063bce46a3a7e5a89b25cb12d52b484c76bc0c51d328e9f212b214ac9fafcf9474e5929a713)))))
(b 95
(b 152
(b 196
(b 82
(k 0xb5c4c28b6f30d574fe2692a467cb4d313cd0f13e3f9d2a9a429f9269c9e661cec4962f4b03fa74c34992e91a3e0bf6f8b851a7c3f1fe1f2b)
(b 112
(k 0x59cc4a3096a136f4fe267ca6ed352d3b2624ea224c4c959a1e4c53d5197f1b)
(k 0x5192c2aeb3378fe9b4ec630975596e8708d9fcd15595e2deab4eaba4e57e2fd860c92d97cf31fc991dcd106d46930a355a3660a629d9860b39d9473d494d631884cf4fb2ccc3495a630d369f)))
(b 160
(k 0x1df1152cff33d3b43d1350c88a5635926679476309d8898265889becff43e4a829043451fa9a1e6191f43d46499625a888bbd6b50e2620c9b24d1f1fe565b)
(b 184
(k 0x182a32d4b30a34ca726490e7dd85110f37da367acc425e725f93a599467da1e1465121c87becb73d04f5f98a909a24b9965985b474b54e8b36084ba7df725)
(b 130
(k 0xa38dc152126d093e53108d6495f1d4444f61e37a564fa421462fd5c9727cd31be26fb18c87)
(k 0x11192904fb39434d1b499e6849f27da1e599462af134e4d346d3f2316c21e7e879327d9f27982ce7f1343c4cc6e46b5)))))
(b 182
(b 196
(b 117
(k 0x7326a4c8b1ecab25cb328caf21d353ec9e93ab2aba1473d9acc408781ba4a3b08a39a9f725)
(b 159
(b 221
(k 0xfea165966b50719d89628871145264b83f25cf6a3096b969228b0928c974559292a22ab)
(k 0x24cb5010d57490a50260862599a228851aacb52cce3511a29b93a599868d83d9fceb5192ec916a5e98662b9511))
(b 180
(k 0xa19e8f7512bc1ed46c925c126a11ed465a95e4b93f61)
(k 0xc6df46c7b15e4393e729475503ec712be7aab369ae888862f86a28a12429ca4c8af425152653f3941fe12a33dcacb508b6ba626587dc44e52f95e1f6ab27d2e16f55bfcf71d))))
(b 187
(b 191
(b 209
(k 0x2cca128c511033113a5996ac9146e5)
(k 0xfb604c91f65f9ea50a97634c535262b4a967aa7ea2aa252d4528551325d2545319a904606b2a8a629fad222f91a5951284c9445d25154f51d577d9319a96ce5))
(k 0x2bd4334d5743c81484484af1c4e9be9f6236a33a4fb30d4b509ea72a933d0cfa496a659a614ed11ec1fca767a8c3dad6861af6d33e36c917a889f6659aeb59373cd3f45e8613b6bbce3731))
(b 160
(k 0x17f3101cafd6398a92aa92d4861e1212da8cd1444bf4b5d34312b588b6aaa92242bd8794b5f84ad465b3bc28a4188aacd121440ec2a5afdd325)
(b 169
(k 0x546bf2b2c451d468dbcd373e4e91476596a5898a4c8a11c4ff444b11fc51cf64f99e3fa5d46d719e7fa6aab9358da470f0a1b5d1b2f662236a2b5e4a7aa1ebf)
(k 0x7aaaad143c4d66292afcd31ae24b1748cf335d2e729255896a1cad7749314ed551359f9d2a3a2f255fa1c50e621fabf395214ad0f9298299)))))
(b 170
(b 132
(k 0x2a7392fc242632bcc12d4bf266731735c18e725ac3ce913e12e98c5d054446d2fe725a8b774a3627d392d61f2f)
(k 0x11712f3ee4a8f84e96b2f54c2d6068dbee62bf0de8f87e9d92e5e93e6b96a51861aacb722c7f2f455cf674992a32d65ee543c12f0f18cb52726f34c3d92e2894669a7e2e8d97aef))
(b 164
(b 177
(k 0x27b3b45c1f7315f96f11087a2c9b75a2e2fdbe43d9f430dfaa97e8e82dc767b1b23a1436174a369887dcc57f2f)
(b 187
(k 0x5563651b250311b65c950f444f933d2109f32df64eab29a891b3df290cc4a9ab640e760fb98afd9e1677d43e373d)
(k 0x495113ec8d8f613592c0d174449ea369abed7f314550f161609fe88a4a9aa3e8aa966fa62d1)))
(k 0xbe689ca5fc5d033a48e8b79f2279ec599469f8ba368197e9199f2b12f819de0a4c151d84c5cf624d7e689d31f)))))
(b 119
(b 102
(b 124
(k 0xa99ca9ea6222e8fbbce2fd20ced12d6799220dda95c2448d2f4ae128294f4f4714ae2e1fe7f2147123636db)
(b 152
(k 0x11747d2310538a430f1e4f92463d846e0a4d43d3e99324246899c59e4c84f9c4771e62e46bec17cb53d9924ac34cbe959653d1ac7b09d28b2526544fb4ad0f4fcbc4bcfe358ee4d87f17d9e4993eeb)
(b 82
(k 0x87b4443dda9ca56699ae993241eb398ba1e43c5927cf589bec4ee1e27ae57ea9e79a629592b4242c9930f4b6272f)
(k 0x26521324ed097a4cd7266267e93e7794414284c4cb516172a7e5e6b9e66782c2a197c4dd6e913227b2f4ad2667838bf4cf2153e97))))
(b 96
(k 0x414d12dd3139445cf23d48d1e4715797a6b99e5998c0baab8993e3d9de59a120e2cf3d4796dbec0e3131e5566d8f644cab394db57cbc3f57a359665b8f237c89c5cd77aa64c7)
(b 152
(k 0x46d3a4dad4cf2bca132c46dea6595e688e26499a9308daadea5782664af52bd0f5996e9f)
(k 0xbd2d4ef12b4d9424c8cb2cd0f4f9164e99e7b11b55822d42429a3132757a67966e91324f8992d47b2acc94e95e499cac7))))
(b 107
(b 191
(b 113
(k 0x3ac9f35e26879b539097b14f589a72879ec1ec8a2e8fa468f25990a43a5c4eb1c10ec989897c4d024291a189cae9)
(b 104
(k 0x17e63c5c13eef3d9ae43d6a519266f83e4f631bbce563bf4eb4744762e51e36879d617e6d6288ec5cbf4fd1f555eb13)
(b 194
(k 0xf91469d9264393e40a8a64bf4f50a382a468ba1e0fe874983d8fea3638abbad0f46d3edb014ade97a7d8a2ab512fe8a16531a5e7d9d66d0874e9d62f9f755b09928d96b51cdf3acbd4fdeb13)
(b 68
(k 0x21d1b185112fce5524bd12162a6264aa65991d36d1b7a97b4f0a9bbe2e91a1e88a76979f67c827ddf17394bd0bf88cbcd143dfa3d4b13ad2f554bf25ee943e2761)
(b 59
(k 0x1f6f569c814852f3945452162a8a2e97a8d9ea9c9f6a12425f8db474c727dea72827d7a8ea362ec4d433d0bf7ea067da0a90a227285197aa139487369133ad5331deb61)
(k 0x11f5fa1d2152489a84b31e409389a8e8a59b24e52f40da873ad463ca1e5fa365e98f6109d639f689881a763af5))))))
(b 203
(b 111
(k 0xc78db24bf4c444df6758fe4f98ea344418e9d6da3af5)
(b 159
(b 186
(k 0x439930943cfd4142057e1269d6493f2f)
(k 0x2570f40cfd18ea98bd4150397a3b1f1920649b6de819872f50d0e8e96b2a26b8ba3d93e1929327ec32f3fd4608b75d0c30c810a5425f9161becd28c8127ce25bcbd7b13))
(b 175
(k 0x95c4cdb1ac21e926d87163a1e75a8c4be265faf431db6f50d12fe2e8f84e5fb170978b8da51b6d0e8784fa5c18d2e6197f134e44e50e3194661b6e5e1b6a3639d6af)
(k 0x126a369c5d1b40c45db675a5e3ecf58ec4cfd25a5f861284bf36844ec29ccb51d4255e3c890a8c792f451abcfd408db2fd1d4246d9fb214c4cd226f5a2843afcf53fd092267fa3a7a96eaf4c6aa85))))
(b 197
(k 0x3f481cac4ae266397f4511b7ea1289d54f52269096a6f92b979d663c54fb0f6639ea648c610289d45452fcc93d4ff7d9d6b3)
(b 209
(b 194
(k 0xa8a4365063849ff4543c1d309979f659a048aa13550e96da268acb40e984cbd46579668ab2421206a7e5e8f9d64861e5e8899b64fb1425e9f36abd0f25cbd3198f05)
(b 182
(k 0x22b23a1a426d4b45bd54242eba1ba443cff539a6c28bf1d2128e89ba3a82a5a71315d2aa857c1443946e92cd6f2f)
(k 0x22f2f484f90eb27675c15b67ca0687a3b1f4545f1d28a8be5ba42f329c18f39828c78a9f6878416c3393a642414d14865efd)))
(b 215
(k 0x87a12e94744bec2439a679c5421e9f25c9332cb56d888b45fa3a43a702b89ca7ac5421dd24b8f27dc4626b7)
(k 0x89a8c90838a4d1351ba4c33d44bde690a6e959fb152cc90a267d9fa63828e5f1323689c85037496612b979d7133f62b61))))))
(b 111
(b 125
(k 0x45c4c1f6716793adb2c4c726c4d906b510f8e9f68988107f408ee4bc4ced2359e05f8ec3c7f5a838a347720c5f08eba6869793a7f7590f424f30ed7f9f2db3f4ef2d58ea3)
(k 0x1f446db6812141b50653abcc72641f49d2c95e53afc43d5ea8a623192e147096389acc63a4c9c44c828efafb4d4e24ea220db7d9d6a325ce92149940a0a1d713215eab7))
(b 99
(b 113
(b 152
(k 0x126c912d50a6a9095e8508764ba51113d88ab242a427a93305)
(k 0x1113bd3b4d4b5414e92142b30f5192e5a851deb254cc4c7aaaa0f57ead58e64a5731089c14972398e74882c3d555a8fe98851ba59309))
(b 125
(k 0x43b4424ca73290e74a8cc7)
(b 161
(k 0x4961e814c485284c70445b70982a3a8aabc4c9b66390e8e95eb511d8798e98a9c08184934859aa1e26a4d20d3d92850cf45f29d2544e0abf)
(k 0x28d097497e0bf97c4e0a7acf40db1d5193d5a9b618f2d24c9b226f521c09edb95c14b529d7f25))))
(b 83
k0
(b 125
k0
(b 123
(b 113
(k 0xe57e9f674d1535036b9545aa83966a453b5324091b054c40f6c7589264c8b136caac3d46851424c863a150f77a2274a621d29f265a325)
(k 0x10a5ed3c9a20b855f8ef264bf3a51d53c9436d451955e539424c8c2a85255fa3a0879c546af495312fd0aed))
(k 0x10ebf276a30a8a06266d9ca5f851b6cef2f4e596c942f5a2b7))))))))))⟩,
⟨(b 181
(b 161
(b 111
(b 89
(k 0xb557ce3083278fe53cfc5f31cad0f64ca767796a488e71c5075694f290ad8394f130735a9de56af42f8c62b87e4d94e4689201f8797c24b012061e779fd0729d6aa9)
(b 159
(k 0x3bc8117516a926c2b4e24693691)
(b 169
(k 0x13d63a2cbf071b09ee87a0e7ca64a725eba97a87a841a98e2a4c73e67a83a2691)
(k 0xf6f950cf4f726431c9b29506389225e94e54cd48d05fa84799e88326c8d29e4a7b81c516a903dcce025fa848ea4a83a6421ef95a95a6397a91ae86da64a908b2f4834c94ec70e34dafe6a4d))))
(b 103
(k 0x106a9384086a92fd06408bf3c95a590219ad52498a22d97e2fca9418e9614e14f4a73dcf271079365525f95aa59c2849942fdf684a841fe1e48865569de538a120c5b41d16084712849129cf289)
(b 159
(b 105
(k 0x1e408a791a49a489022e840a0c891ad94a71c411e53934593cb1c4be069985851ea3a764d0d45b6c27b9c453a261e89b4c7b887c05133bcf726a0e21e892fd333bcad22c6a8d)
(k 0x87a34d929cc91e43c91e449365e871364811e525384f746ab44690f0d4c723446c1d5a7390691))
(b 167
(k 0x20646db3e5212b547234ef3247b1e44c93d5254713553145529091a64c3c266f941e6a7da421028f97a1ebf)
(b 183
(k 0x4945918e808a26532455101268aa7394e63a1e839923ecad31d0f32a647c9b68798e9110f919f62aa8443d524595a6994e638496028ba665b5254f61e29ddea92293289)
(b 191
(b 71
(k 0x2fd429a90f474db2fd3531d523c93418f3d549424c95a2a48b264932b5ce0b57caa54e89062c3e16d9)
(k 0x101418f2879b2a92fc21e77b9c16cf5335a4d95497e48a2429d323c9227384d50887c2db255))
(k 0x2344795abf2f47931ca709924c8b29d8e339de5a91e4d9865c8f68e9b641c9b4f427ac716a0ea944d7e65)))))))
(b 149
(b 156
(b 173
(b 105
(k 0x10e5920eda4489a2e91ae91948fa9a99a93053fd1d4f42674187abe7f8baa5a0e5264ef7065116d246a66348bb25)
(k 0x2ca94ad274911395c9364e9a40ce8d5694a5c91624b815a4a54153a48a24b4a4a7b922065c2a74a53dcc24698e99))
(k 0x2a4e904de2c53a3a4e73c1c23dcea3a0e9294b0347d3d019552a5acb0aff13d91a56839226dbec99932b285693a52a64348459946152a8e7498e46aa6b24a847ab4992e48b0de9d2364daa502f7))
(b 101
(k 0x12f12580834c3e0a5298637b9c14b392563e5e95287a4aef)
(b 116
(b 105
(k 0x20b5940452c9d071478091e83bdc6b083939223391e15f87c9d254dd0346e02e93ec99a4e80a728d98e9f9018787bb1e3eef)
(k 0x11ead1fc8b1ce80926458d64a507414a538487bbd129d1de49c89749fe4c9f691))
(b 146
(k 0x40a5209d37c1d2f14783a1680ab51242d0709da0e02a3c3d52e90a985a5e56a0e102458e635a8ea92549b87bdd1f)
(k 0x32887bdd4a2f8c2a90b5879fe17256c1dde029a255a35255d26d84051ea9274c54a5ee8d384fb)))))
(b 125
(b 111
(b 89
(k 0xa4ad41fd425693651244a70ad1bdea7c9de5382d507635245b1ee033f0b52b5ce7a9c218ddf291165395a4da0e74a5f13)
(k 0x1226b20c4929ca12547b234e94e448a924aa6a9c863a55d26909a5692a749164e90f2347a9ce77b1d393e54e79))
(b 159
(k 0x819e443d364792a349164896a55844c1c951c45920683a267956b4d09)
(b 167
(k 0x2657f352b47917e4c8f3210c7266523ca129d)
(b 95
(k 0x893bc793fd4942503)
(b 183
(k 0x13912b8e0299124ef3fc0e17f9153a7942415ae38088a839de89)
(k 0x9913439c7980a74ad315614f43485cb8e027798a890797a9fe8491a3d4e30794e8d2ff41ccb3520e7c9c694a12778569f2e33d51325))))))
(b 117
(b 167
(b 156
(k 0x106a9097a0cb27d91e5484e965353ed3d4e4e281524276924791a3c9f63e51b4acfb4e51f38c04528d2468f2ab)
(k 0x2528d1e4952ac08f54b1cab9391341d4756841a948f11ead5242b54aab2765e524651c452926592561ed31324a95a43d36b3))
(b 155
(k 0x1a4790958b9d27a9127db4cad2648d079265064491f4d9f645d5ab308981a3e95a7a4c84da7b034cdf69388941499294fb4e602e3)
(b 173
(b 159
(k 0x14b33a4c8f5493656b4c6f2cc8d0b63caac71aca04592b8cab468534ac835cda689)
(b 156
(k 0x27a612744d13a18e834c95a52a4a47841c15523c994ab026c7665a2bec2d6252cc8b19cad23c93a28b4d45291294cccb498288a52d2b40d532ce4a89)
(k 0x106f93ec893bd650a177c142b5cf2509941856bbd124e98e459f6b3)))
(b 191
(k 0x292b32ac692641f29d348f2a12a41a60e73966b2a266d9077798e23ed34a4c77a91309b59ca4672a5f289)
(k 0x34c1dd2d33fca1294950f2a28e24a94a44847dea65509df3d414b307da5522828d246956749a731)))))
(b 105
(b 173
(b 159
(b 77
(k 0x127184834e493a7263acc5052b87a3681a2643a0e21e5b2f47922c9d1764ed3)
(k 0x2be8387b4c8d41c20f8f49da6598b32b92738c834dc8a0a67323c79184671651a890ad8397a3c87917c511ac67164691851aab))
(b 167
(k 0x5ede52b47ce320e93a8e87a9617a71234d31648719c7311479a9a74419561fc8b20d2323cca1e47110f23da671994834e85ebe493b8d070832ca4e55c3cc34924e7191b4c61efb)
(b 156
(k 0x13b4f51d23d27594ff08d55a7a52889184ff51c5d11b51ca6478ba9d3eccb1510693a1e999ce83c1422cca4d91e4181ad4d334ed125096725)
(k 0x20d667cc3cc747c113075e91a5094e13a714f50729c5e966899f849d8e87acd157dbbc2256663820d6ab32848f4161e8395a4ad3348d473e5071453294a92c9d7ae7))))
(k 0x74bd445a4aacb314220ed336d1f3e4ef45d124ec94a54c40ef5eb1e4e6da3e31c2ca268dcbd3141c4f646e314a98a168da2a106a52cc3df6f7))
(k 0xbd349071cc7f59957251c4112832f471599a6e108faf58ef7272a48b2a3e839f2899290f5253d0b37197a87c05f6a1))))))
(b 169
(b 190
(b 111
(b 101
(k 0x1ed36e34bcb507b769bd01087cf471769fcbd)
(k 0x873938d552d474f710f41a0e8ea629e835ab46f26c831ece2910d60fea543cc736ce2137417b887bb50726e02a93d4951c24492a25516618f610f3895c719bc6b1ed36bf))
(b 101
(k 0xf6e336c839da8a98a80a644dc0c1ecd971a5e8791e5e9ea6da2c53c8f61926459525ea1ed3)
(b 161
(k 0x22c7952912bf03a9bd5a41a4445aaa9a89a9948320517404c16989cc2c4f6630f46d297ba2aa90c352a5a2372f15790922a8c1cdb9a92153e2a252bf5052d4850f455ee99)
(b 146
(k 0x1ee4192a14ae1254f244845ab4b546c3ddc687a029b32afc3654a7f95660912808294e280bdcf238cf726c89404caa9)
(k 0x7b8f20294dbdcff1e4db2257e4887baa4994a46f2453d3fdb2e3099139809c683bdcff22552bd)))))
(b 199
(b 161
(k 0xa5a89c483c851547431e3685a2a83a628eaa4db23a89a16d922a8ea2683a36910e38da167ca3a89826c91a79bce31ee0ebf)
(b 149
(k 0x43c4e50743dee545329692237b8cff29c2a2a971a5e8ea262a4e3879fed3)
(k 0x26260865032b1ea2116879a4ef598f2717b9227faa427b13698d346cff70a6259897c2c291e52944cdb0658d956878f2e30e34dacdeebf)))
(b 82
(k 0x29d0712f8ba1e83a269dbb4f7080a660e96a1e9db8cc7070a3d7e71a0e45a1ed321e8ba266394e7a876c3cc73dd135f90743cff45d2f44d42b3)
(b 73
(b 226
(b 111
(k 0x246aa7b9c4e93849536c8911776a84f509b70afc8da0e5698e6da2f01)
(k 0x1ef1b485031e4830404caf741d52bd14f839f223e2e90b4c1eee38da267c8a58b9b6ed0bf839f2979b68b90738cbd34d12a1))
(k 0xa926c996ca02651bc7909ea026554af421ef740552148f29898656a4244922d31176cbfc52a1e8dbb422dc67f9da112c36997aa10e32fe027692244821f01aabb5072fcdb5092ab3))
(k 0x8956b8c5986a69a7a6ca44a7254819fe3c92a23c8924495698ff25566bf08b2e97a9c8f27f94e448893dd66a910723dda3f869a771b40dc65e8b329d0734e1ea1)))))
(b 175
(b 149
(b 156
(b 97
(k 0x10f05554693230bf6166a9191a0cb0f51c8daca5af70ca34a4aa394249d1f41c20a751b01)
(k 0x4054269234ad424a51037383091aa3c7d2d4ee02891ee8fa92168accd54150d4a22cf7494d246c1168dacc956b5354947602a9))
(b 146
(k 0xa3c3d0149c294d2809011a61ea913146ba51747ca14a441cd227469284a98f98ef53fce1)
(k 0x25a7bab4e92a51f17eff46ca4a3e479b6548fe879fe97a840d2f583a1e43d0721e21f2580aa5297b9c27f9d2bd)))
(b 117
(k 0x113074c4f71c4ab10750a3e107491648393656a256623e89106992a4f711f43912224a14591e419a420e898fa76739668d71c04ff)
(b 155
k0
(b 165
(b 101
(k 0x28f3f83a3e890a4c1cd32b034dae4adb47483932479525e82f60f4934c83c7cd301)
(k 0x5142d24650c75997af72ac4e90747da6929491a4651ed67011014c93a819164492522d662b51f31c8969aa4ff))
(k 0xb3041c7dc65e87f20c8b5995cd30e20ba8b2648f3295647d4220d0f2aa8b3bce9599a441da659a3e7c9ce19ce771829af4992d48f2adee8d)))))
(b 161
(b 199
(b 196
(k 0x1eea51fd6a8324cc31bc5fa6652a3c1ef4f3891ead)
(k 0x8920c9b36c9119baba3c931fc14a835a8ce49a269d8a7b4c8355d1e278fe14eb92cc9137cfc16cf9549663fb1c17e9b6982357f4f3794e63a2e264b3324749125f9ee6f8391ead))
(b 217
(b 108
(k 0x10247b4c791bca71948d264839a647b6415c9314da6539ea2ce0e89)
(k 0x8793664b6479264a120250b0cb52944c91a5286f4bd42b9033b4d365ca44366967494a3aafc4fd422f8d6379122854e7486d9bd36b3))
(b 190
(k 0x9947429e57699b637a0e979ad2924a8199215b0f69883598a0aa5297ba0469a0f01)
(k 0x167254bcf73a4494b35f98e6da1e428bf7b92f74ca51522a112b33dc709eee994a0e554e98ea0290df45090f314c730d4e5993623ab34bcfe1370723ad32652f2244d94e929ee44a355b47))))
(b 146
(b 165
(k 0x932241bd4e7c9373f57c7b8e9225014ac6b4a60ead31c8f0799194e419665a84c58f35214e94051e4dc9c1bca61b3354ad1f1f)
(k 0x15901bd0f56a5f5944a524795243c14b859a8236c30facaa49d4b5297b9fed928e8397e939c249d7d51d39054a36c257e4aa69669cd65d28fc04f9))
(b 111
(k 0x44c24f73a4bf01bd1307649c250bd4992a441a4a63b1ea38de5ca464d82a56b5913c5f31c6f26e365682b68e8917c8348e0f01)
(k 0x11f364f502b6b2a774a52509923bc1eed93a55a9f9ce8d809eb074243794e7ba06202a17aa429aa121a406987d65ee47c20bdd1a81942a92b46f245b226a34a3509284792b592ff))))))),
(b 163
(b 111
(b 95
(k 0x11e631292c97421074926325ba629ca5e7d91e6ba3439a647b05a532f5929eea6a5a9eab2a8a7298959099acc950f3fc8bce47ca2e87ca5b213146bdd653d5376151d4f5f639)
(b 165
(k 0x1c47923cab092a751680992559a4236a32c827c6d1669a4a34880ca4ab4b93a75139b6a329e95a53956117294664a6993d3fc8d8df2534cab34a242ca326c8b7304753664a99)
(b 185
(b 99
(k 0x77174831ec8b05f4591264932a31443b89e1c52916505459d2bd)
(b 154
(k 0x45a52f93cd1f38c4ba7a5389f1b)
(b 187
(k 0x4a4a3164b529c4a4755197a37a244965299234a5)
(b 231
(k 0x16b42d1743d130698b94a82932a30754b9124694a4cb9c22e5677af421ec13a94a5b8ba3491a448f944ca343ce24c9df29051a2c8934887d4ca742cab3a84f4687720c8f1c54a5a9331b)
(k 0xfb4a54b3bd0542c295f634a0a2a71b94d6c2bae98dd047b)))))
(b 125
(k 0x6cd651b04bb9cea51bb54105d4595a0ef469ac751ed2e11a79224306029e8fa389ee695183db9d3b29)
(b 161
(k 0x11d1c8a343c8a4697b6922e81a1e5655b075878e4fb266372d)
(b 149
(k 0x11b1e54a5391e51d0499224458f2228a346d1a4ccb4226b294a364cc141f479a0a0a2370f404f79493259)
(k 0x87a27414b51b1165e9a60eb3946cfb9689d22499164ab828266365d1a4348d6518f22e9c446df64eadcab2524e932749668301)))))))
(b 146
(b 184
(k 0x1d4b7045c6652a523c8d2d4992ac9d54c05d2dd557d4b5da7da0264c6c4054a4c96e55b1490a4aaf9fe94a3a8c8e29c93a95)
(b 188
(k 0x3c8fa9725449a74ff07924dea4a97a8091aab0751c92674885bd4e9464ff4aaa6ad04ac66168187123c8322e02a5)
(k 0x24cff3bc528fa4496e469564c93a47c4cb5095569270b11b5293a5694e4a9fe8c8f617a8b46ca73147b25626e30ad8982dad4ad256168e93a17a9d2b4e9256072f)))
(b 161
(b 186
(k 0x45d1a3e96a6ba8c3251a45a7451a2e5a8c16ba642286d42cea3e9167ba9c1b54e2ca6a8c89a9b4597b85922d3525c4f43e5aa5)
(k 0x7d2649d2346f2945b40d5b11352a02798ea106a740c871be2e7b828ca587cb4f744d03ada2c0b2a51bc8925eae9a946a2836c95354f606609194d5ee1d4990a3a5a5c6f235930b))
(b 116
(b 90
(k 0x1c60a8d314e51b44b18c6924c7d05d11512268da3883acb52a7b83899d1a3ea8c4a64a414f725525304ef8c9fe9d)
(k 0xdf899f277a066f1f49325ca312f8c88ccac95416729287d914958dbdc126518ec6b8d86b779be99))
(b 156
(k 0x4056589a9d0f3ed0546c28e8b80c0c7da3698a4294ac22532b46cdf8c92af7028cf31b809ee7fa267289546ca38c84aab49d28c7923652c9)
(k 0x15a952748b23ea514a8ba3e82a9c256f58ba6e8da1e85a0a16d0525606252c1648891e48b2dc9ea949d1f4c90f585a568da52958fa5c16ec94a91682a068d))))))
(b 169
(b 111
(b 95
(b 91
(k 0xe6194c4ad3648d8d63d9465512f829c286a724a5b2aa824a2d0b3bc6b989f4174e63597a568358ae070e516b7)
(b 85
(k 0x28e36571ac8f1069791edf01b8565e7196e2a8e6279467b)
(k 0x48833232d4df2a20c96ad9464b7079d761a1e6df4adc6435a621adf0e4b522ca3979ec15d1622cf656906398831cc7b1bcaa0513b8ae3da2d6e99)))
(b 85
(b 102
(k 0x41bb427b29768d2809c4f70eda2a1a7d2ac1f5da7ba1a8c94f1b)
(k 0x2176b4651308cb8cd6768e27b8f64196a4794f2925c3b52e4c94e2dcf222ce334ca7279564792f2b48f35c34f505393e4e399de258f25a80cb6b1f4ba972d8d622d1f1b))
(b 90
(b 73
(k 0x7ba8d1b2dc2dd4a6fc34202a3389123e96e2de1b551465ba361558dd26024511b5289e5e91251845245822e88da8cbd38c643fe2e45d46919be1ae995e8e2e12368ba62869c2f5)
(b 91
(k 0x24435294e120c489c40c5da709b298a0a7d09a4149e2f8ae8d88a2d8f2b7)
(k 0x91112114df0e4f51bc9a3d96e3d4b7405514a45ea36df1ecca9918c711f42d9be278ba434fa5b88a0775b914e14347d3c946a5)))
(k 0x454789e3ca945d23425e479951b358ba7a97a991ec0ef2d976365e90611b0b3bd234ec299a46f3582e9acf53da5c1c46f488d23e96a3d91a1df194152e4491e0719da5cdf44c892ad7a7a98ca3))))
(b 146
(b 95
(b 91
(k 0xa2a1ae146cf74a4e94647b)
(k 0x4a4e14362e7b43d1b09ea95c2384a5086dd4ca3d976ba4489ea95512acb55952922517378f78dc8c43c8b5696a5392e498e615b2d4653d1cd1b2f43ca4ca72284325cf747))
(b 103
(k 0x2333d4d50f42c81a1687b841dc8b234bb29246468f235a6b0d1474b91e77a0697a26bd09322d232e847cbe6a4894f1b)
(b 91
(k 0x95c34e92dd313dc3a61ebd08cba5525ac6d17)
(k 0x1c2693a51b17af74347b0819497a86846cca695496b350f2488de409123d9267aaac0965e9a49745922418de5590f38d0b45d1b498f65a8652d532c1))))
(b 161
(b 103
(k 0xca8b24c6b0ccef42d3b1329da5b2320c96a328d0c5a3a46419464697a86b84206454a4a32d70d1ad1649dde26e6d2048d116164b4f7554991c4d9114545ee6caa4a74663735)
(b 91
(k 0xa3264a909dc35e689a168c887818df351039d93b8da3270a1637ba446513a3a16252a92d6366b8def7)
(k 0x152653a428d025388b28c8a29dd2b29522a87b1151b7b87094e5d28ca914686a368112e8d902498de5e9166a7d09740a9296a06114b74c8de419eec1)))
(b 156
(b 186
(b 102
(k 0x6ca6461046a46324ee028b1f4a74341948d2053b9aa46f7)
(k 0x3590e23526f720c6f40c1ee651499ac9d0154835cd54a8b14f41866b5a4e49a9c076994b9061594e13146aa46ca0238a92989747bcd4a7225173b))
(b 202
(b 180
(k 0x2344597a5198a49a8a3d94ee14a47b97a95a6e3d916a2a5335)
(k 0x28b1946c9c79314a31ed354bd393fd211463845190e5292b1945c0c4a5ee3dd1d1294a982b7c65163d894c64f74e57f555315260b23))
(b 154
(k 0x9512386a869ba5693a2c4161aa7086a2e465ea5e23a56f7)
(k 0x3cd19a39039a9034684aca4c11144a5ef0508aa59188cbe5271ef2340423546949b703b5a2c08d51d36064c94e3da464a94a22d233791d48e8f2b))))
(b 171
(k 0x8315c4512edf1ec434ca1c24f4aa3412e46a0a7d3288a152bd6082dea28d37d491ed2a20cb7276d930486b854a8b1239e9b64697a94a268c9ea8dc0c1752a3490626a7952a36a7)
(b 186
(k 0x45a5418247c9cd728c87549124892e6924cab1bc194fa05d45aa5826c9122252a9926a4c89a9a5ee6f906818dea50b7799b28ca0a529d281839c9cf3294b524ca343dee8d)
(k 0x1274ac4c8d27ba0695a762dcf73842b28d1a8b2ae7cb7c00f676c145aa4ab24c973484abcce14b422cef79a266fbdc6f468328dab72a489404e116e954c9133bc43676276f343dee6ccd47bb854b39)))))))
(b 157
(b 146
(b 208
(k 0x25d6e8fa2e265a95a55bd51714a539224c92e449565ec045e83292aa52d4ad29e922f63a24e8b29deb03)
(k 0x1032550b10d80a167a9fe0f3172f4ef42cc53d6d66916b899568f84aa9cef3b62e5a9c69781d5daa7225372acc12652f47e167b029e7f177fae645cbd8198aae9eb35))
(b 161
(k 0x4bd0b12181a2616ca329c6f15e165ed1c45df2899de86a4e08b3b81cd48596e77a4e899f24596a10b41a1a7d538de7b)
(b 156
(k 0x4b9ec8b1bc60c04c52f5293a44ee03050c18e834a2cdf29c7b8ca4a82be405399ed65b21c8318e5621b6b4d45868e9ac651703)
(b 116
(k 0x51d0d414e7404a4882cbe6af91167fc0c0a580c7e72df)
(k 0x5194e859a47b1d41c2698ba168f8daa54149537c529de92a768f8d61f4d74bcf940d1347c759a9824a8304b27d1d49496e953da0a4ddbe97)))))
(b 146
k0
(b 175
(b 156
(b 185
(k 0x2ddef231ae91c6ca752c7b14e24f2346d13255eeb9b7c12e4f9188dacdd2939325382f4ea8b2b487264a76f8265e66b46ce91294a96e8b46822de729404c50b391b9cf73b)
(b 173
(k 0x2354b1ed490ae799063da2659a4e2dc832ccf7384ab1c4e72251b3b13b45906799f2df)
(k 0x8b2a4df2541adee89ab254a9489035add165e9265694644a34277233167b235ce6f894c8d5b2a294c6c89b7dee99)))
(b 116
(b 97
(k 0x2031b24d3b07ba4b3b799ea8d9ac46bbc116021de8d3d5355b912709b28b07cc05164b9068da3edf)
(b 91
(k 0x1173911b7badd59224ef4840828b4a9126f9ee558e21667314d1f077288be318ce8f8da8b40d6f19)
(k 0x405eab31f495274ab1ee80aa41132345844c05667bc640b2df9c9523ddb297a6a9088dbdcb348cdf8c9fea5)))
(b 111
(b 185
(k 0x2dd2954cff1df432941169528ce746a6a9180ba8d5ba5ca30b4f72f37c1473f7489e22c831cc5b48cef9394f1b)
(k 0x4cb9c812dc519ce919ef1b37c16e8d7384abdce90f646a52e797946404f72644b91ae78d9bed93fc25e522056e4a840ca4b7077938d6518e69915d358d9fef5))
(k 0x1bf19494652ac7d294b716e8d))))
(b 154
(b 171
(k 0x16e48ca4653dcd74d40d6f797a3a80a321ee53c6652a5)
(b 156
(k 0x12a7cca4a53a494992252b32f54d2048d506328dbdd1d06096699525198e87ba34b3133131eca72965301)
(k 0xf394a3a56c34e144ce9022e52f54c91a52825ddf292d48f80c6c3e48d264f58c87ca37194e44cc75411f3293d61a0d74e51641a651d23e8d9068ea9602bd)))
(b 161
(k 0x216a7524f32cd2d3dd190c17a90e5993a7b88dd149943c549670b3fd1909785bdd1b29073d1e369191b235fe89a1e0a7529bca313246a5e171d)
(k 0x8ca6a5ea4af7384b345d1b43d0b4748d97af5045a66363d94652919264e73dca55e83da74649667ba349593b2ce3653a263dc75c701045a5e468e88b3dd1a3da427aa6aff))))))))⟩⟩,
⟨⟨(b 115
(b 116
(b 110
(b 157
(k 0x3bc91053438d67913c1c5264a90e7f0f72563e1321d8a7070f7aba4a0ed2a9ec7d0e7c84e1f99c44d074c92a97889cbc5347d2677814e2677a13070794eca67792a1223b12c2707ccf1f4bd0e8b)
(b 147
(k 0xf73fa444b225052744150e99272308339d49d8ce994bc2769980a5e989c4966c9228b0f73c8fe4ea26888c2084b8e9f1b47c0bf017190ea3a5f13459f293)
(k 0x9f05f11d163fa4c9119c4a93eef10e7092a4f9d2488fe2147f113a79f69da2d26ab1ee158a6898ce3dcd932c6720444d17054387e2128b2449d44c794993e99)))
(b 159
(b 107
(k 0x101abc44968b2549123c47e0e47d0788c14838fe4391e8f9de223134952f4550927c44e2260a8e97c7d16e5030c44913acaa658da23651444d110146a227d8da38c4d1693)
(b 132
k0
(b 100
(k 0x47c8083892c9347bdd074142465e8881c5168f44e3ed50535ef073891108b3548f1f49635d363eef10b44e5e8887d14c41bbd4f44e3ee5)
(k 0x23c7590a2028b20cf76aa2208b7bc1c15cce43a261fc7dca0e53ec7d01444eb0e52b902318daf747aa493))))
(b 173
(b 94
(k 0x42bdd131e48f0a208b9d94d1f6a91e9d3ac1b4857b89d9445f459d6ab0714590a3f865368f244a64185c61c51f194e13b53748d3a75912d1)
(b 157
(k 0x21c4560e43a6e60a2c479ee2250e23e673bd3b0518fb450641d1f5148745aa4778ce2f91e3f9560bf0747d1644821aad0e3ca64458a6a49ee1e46b0ea358a68b1c63e9f)
(b 175
(b 97
(k 0xe2428fef7083bdcd6d92252b17c28e5127c877b8be31a0e8b0f7328e29d86a31a3a339122f9a283)
(k 0x3bcd91397b9a247d1692912d538412c5d1fda23391a1a25144c5f3dcef459124287b92c6948c8d3e51e164b71948f2250e9d08b8f87147c853cdee599d69f088a1d524f91a494e34450723516ab))
(b 202
(b 58
(k 0x305c641b54e13dc8f1aa0be388bad54596638c87384ed689d69d0f714daa479d69f08dc7d163f9d6ab0ca47de27d9d67985453a6a945ee46d256c9c299)
(k 0x4593a4c93e8fa129cbc4265062f8fe31843aac9f45b54e10ab439224291e4e89cbcd1b4fbdc13f410f34fd35aa59a22709da5d))
(k 0x1ef1127cfb364e13b423e4f906d523ce15491a0651c4c1459eed54e846de68b2348f38556598d11ee329821a24b3dd3a4451f3cd3ed5384b32acbb4d)))))
(b 89
(k 0x22ced7e87178906779c26ccec275c278a041ea8b5591e8e9a293028a72d53bd168889cb84d94c9d70513b8aa228e90a96915689154ca0a1058e89c899fa83d1c222438fa5e82a7d16e5)
(b 187
(k 0x5d7bbb499354e109db65ee849ea389aa70a74950455ef07729d67a9c27caac3f5139789faaee53560e9f07113e759668f10248b45da2642760a495329cbddb26a9566d)
(k 0x22e76fd3c4d93bcd13d420aa9438ba409224e84b2ad05264b3459074f8653648f27d26f7))))))
(b 126
(b 165
(k 0x23e7b26487254f330c111749fe3e20aab71a4c3de3e4c9de8b9ca0e58ea0af74451f2664e79a7c3b4bf4c5253864e9ba56729fa8083ddc63f15d5f7c8d94062e7491b034bddb3052051145e3e8f)
(b 186
(b 92
(k 0x1d309364f14ad1110e8ba7e49a6f014bcfb09fbf90e9589ccec17ee61ba4c4322d2b53e5e809112fca54048710e49ce63ef7)
(b 100
(k 0x9dc04f3264d93c4ed0e9053809631f17e768386c9752fa79e60562590e29ac64ef70fa4396201a5d1f495264e629eb121c71404a513ca623f01444b31f4a526506ef)
(k 0x1ef279797c730fc2e92a2b9fcc31ee979270fcbf3bd6254a1c9920c1565f7b87dcbce94047e7685693)))
(b 95
(k 0x445534242456252a1227ea588bdcc94dc4463e499fa4f91ee90f3458fa2634d4e5ee59b84829ee8e93ed9)
(b 88
(b 207
(k 0x10b70bbceb414f13ec1c53e7191664a16779d60e29f264653644ca3c8d2de3f0124e14d3894b073ad3e295c64991e1cb0742d3b23e5e0419ec9682a7c932fc298f647a963ef7)
(k 0x20ee93bd1f3ecd93b4e1))
(k 0x2c4e938493)))))
(b 111
(b 100
(k 0x166028544499254749c205d38c7d178081b45d479624cbdcf16c92b1b11d76a2e8088f2c4f7344e98d92af5)
(k 0x9913c7b38ca512a7f0fe3d49914a7b255ee8b8a50fdde0c64ab8ca545d7e9b03660abf404e91ec277aa5e52a3cd1))
(b 156
(b 81
(k 0x68a4ce580880a4ce589bc4405112ad62e923c1f311589e27d887294c311b5896e932ac8f80b541f54a4780a67d5291f1b314b7255267a91b24c7f07f899ec271cc4f03f94d4a488ce49a1d62f7)
(b 86
(k 0x404f712382bd42760a33b148888f295ee1597e10e76c04f16886f1b01fa1e4e629323d493254c508fbde8a809eae53383958b012661b89ef7424f69b)
(b 91
(k 0x145414f13ccfb3a4b73b4d91b274a54729524c93ac5)
(b 88
(b 167
(k 0x4ea4d1117481414274e4e5099339ec23f454dafc23d3629916a984453a30b0c0ea2c7fa298aa5093d4d1b4597e28ee54154d3c4ceb1)
(k 0x7d8572949911f41e22a089b7296f4580b545584ca94e52dc9d80bc4ed08b5b9b211b459a24cb54e5809db05))
(k 0x8ba0c05113ecbf058bf5aa7d9b22c4515163d97ea57ba54ed3c45fa0278a22588bf405133460af509b24daa0cee52c49d0b126cce937b9a2c5)))))
(b 161
(b 81
(k 0x930937289e79ac4d123c4e4e968897ba51b295ee75a0e9f)
(k 0x1de9f24d3713ec5047c6dee5fa6e728474be80c6cf56887f4d9de7983a64e8f404851d67b9d2f51ece50d1809164494a779d2c54fa0cb1))
(k 0x98aacbf0ab88aa29ca427d9325b9923249f2651f80b54d901fb14bf4bd36224953153ee5))))))
(b 123
(b 161
(k 0x4147b0f2428de60906f709f1ece37b8de41916e5)
(b 111
(k 0xf142b64b14151d3ece907742897b65293ed114d91640bdc99)
(b 156
(k 0x7b475054a4fb4441a2fb26602559ca4aa4ca9364899a2032cbdee7728495499070d58da268e9cb014141de220b8a68ea0a3d878a52729962683bdd0ec3088994aa0f7010534389e3f8def73c93ab1)
(k 0x4460e8ea42ab3641be024fa3e0a73d889a26cb548d))))
(b 186
(b 147
(b 126
(k 0x3bc42de27da4e799de23ebf88c641e2b18f9e647c0440562a7ac27da2247847c465e79a4e10e8f41d273cd7ef7)
(b 101
(k 0x10104fa2cbafb3bc116f13450e2eadcab4444ce020b68514c95908aa93efb3ccf2445dec31864b89e25c4f458fa23cef3ecdebf)
(b 156
(b 117
(k 0x10e978fc05113ec25d2614cde0b729a5d7726c37a3d0ef7)
(k 0x1772db450e9dc050541cfb11e0ba7723c954993625ea3a22d114d3b43bdc1e5f640a72a892284b04405f6117053c57749cfb05345b450eb7))
(k 0x13f07485ee809563dc6f5f98297))))
(b 163
(b 132
(k 0x1e50136414d164fadc136c33c97e279566496e13fbfbdd19047e7297965eebf22cab02e45836199863c906b743b8c20cf2b3)
(b 117
(k 0x719ee898be4ba3e9326c8895660992809da599b28f03ea3e9732e7625c5f236267786138ca12351e87)
(k 0xb3484d93bca144c466761c6532cdee3f858b8cb3899de991164b9423c8fe0f3114f889adcc9284ef43aac979560aae332cc17b916899de8f8f732cef365668f)))
(b 159
(k 0xb13dd0944c599166599261a3cb70fb50a3a48a0213eb732c8d1be22ab12f25c7d47d264d88fa32649eee34bd0e071c24569326c9721cde0a2ab2548d0c246a1d1ebf)
(b 107
k0
(b 167
(k 0x1748511e1a26f214991e444e5e4c8a68771a4e83b0c272829b5290df1d718f2bf2c427d1e429a24cacc43a3a3793e9793f30ce321cc14789b1bc9713d7191e871e57eed)
(k 0x37a2c8f27647c151321d11454d9))))))
(b 193
(b 147
(b 126
(k 0x2fd2b192dd4911f589825bc047d444288c23e88247922608e35b84ab8d2f0df1f3cd7ef7)
(k 0x25ef72fd194040a7137b97e6091a254b7304bf47c8d93a9e77c1cb104ca26024a84ea5c951b2188f62e9e5ee11e651f412e878fa557e1f6f72268290944c79175ee8ca1d6ee3))
(b 163
(b 126
(k 0x8f9df013e4fd4bd4f424f339475a5e79a3e42955464f24f92f47d0ef7)
(k 0xf661a1c992844650e3eafceb23cef324b11327793e47a125f9a2b33049096692a0272884b0d9250a321a287395095b8a10be358f22e89eb711a35b257ee3))
(k 0x1073644e9ca12a61cf51d21461a75c660a5a2172d6594d59bdc16efd9ea02589825989732d117b847b2cfd0958fc65134041eefd9ea021f6952dcf78cb8d7ee9)))
(b 95
(b 147
(k 0x4ba2cf72648ea0a8c88ccecf7425f66cb8c265e6909ee20e79a2cf77db2c1fe7e41c1c6877b9de7ed14d920e7e9b33761821e3ea9bdca109321e7e0df3f8fc657f11)
(k 0x13282b8cab17e445532fd61718f255bdca132c23df6409c66894283871c6507565613dd494254d5f84963a839ee89b8dca1454b98665aac8f4dcb10a2c2e327bafe22e9))
(b 88
(b 207
(b 161
(k 0xe503db8c7949d076185d4bd6ef70f391a7a75a1674a0e9391e44d0711378a4e83a7ae37bafcef)
(b 126
(k 0x22e8f9de759330146418562429aa72932478fa209524bc8f4241f51f1f3ad7ef7)
(b 156
(b 167
(k 0x111919594449789a3295a4a37a0e728d11f4ab26ce51ecf2c30971f4b236882649561371f3c8166227db54e532afc3e9063547b329ca2e88b1fcf2b7)
(k 0x80a0e7d9cae91f62dcf341d1344602d5089adde6223132de02f1))
(k 0x404f747cf31f4d917e559e602e98cb240bc4e968adc3556e5591a1ef2f2357e419df07324b1))))
(k 0x44627013b4ef12771c1c899c622289a76e323cd1809ded5068adca13b6168f861c4cfb719def1))
(k 0x13d395114b5150c38396e8f9b28c8b11ec9b20cd988b54b31a216e37b0ca12ce227681d6b78fc05c6f1))))))),
(b 132
(b 98
(b 186
(k 0x5fc0d2b0b31fc045fd4ca52349f03c65e795991a5592c51d5b81a1f23)
(b 174
(k 0x4b072aa52e51a02246951a48d5f93f4524a93b1ea5a8ea1af6958962cd17b5837afcff91bd4a5)
(b 180
(k 0x9bbed53ada56791667b9fe95222258f6a3)
(k 0x3a622f54a543074bd6229a9e35b4ac4adea789928c8f212abf7fa2a52c8cfb17e809da788837a92a0f588c24e53b451a8a7ac069607b59bd52f425532565717))))
(b 102
(b 186
(k 0x23b3d04b3fa1f2f3d50123a08788a9497978bea59ea29602a910f598da3aad69a92e4ebb49d9e27aad6918960d69f48e02c1)
(b 170
(k 0x3da34c111ab58f66e9396090e5b2228ea3e9a94ae323e3047f1ae76a5a5c60a3a52a1e4b81566297254f72f)
(k 0x2031740d8203fa1a5e838792f3b12f17ca55ad01548fe76a2c3b61e7f9bab5a961caff4c50152d827b)))
(b 104
(b 161
(k 0x11d45cc543c3f6a69dc6ce5)
(k 0xf67ea36e33941ff1b25d161e4dd46c873a4ff2d90610efd3ece73fcf68d23a8892e5ac18d2e8e97e879bafd087b5c6cb6919062364faec950f24a92e4698a6322e71a36871d516a9))
(b 100
(k 0x1cea907fd0d525d9d2ab9aced32c3ee1e8b94a7b5ac49cbb7387bb9cff3d55276a2c76952878358e2a92552e73bf42ee2a9e8fe5980ad523f9ad825594a17645c0459916fb14ced3fcf50ad971b)
(b 105
(k 0x9509abd5fa4391a0ce365b20d3b48c5592a8b046348a2c7c26a55438406528dcd4fb444eb3b1984e4c89db9c9552c3a92a690751a9f64aa34c66b)
(k 0x609ed1b12a8d89546d2b1c4b608d12b9cf6b321ccb2648b1ac9d111235ce4a90e0d9ea1984bcde4690f3b1553f50f3fdce7a98cd6ab))))))
(b 102
(b 119
(b 167
(k 0x13e6e9370323efd0fb48c3c21f199da3e91b8d0b26a38d019188fc047b294e985a1eff12231dfe59a8a7493a2770f25c7b3f5bb2f)
(k 0xf53ecdd07159c044e5154be067ea16046cf60697225012949539dfee511b4eaae0fb4fa2a5543d2d1ea9d4c84f8f6f5404f111b4fa7494c3d671d))
(b 161
(b 111
(b 187
(k 0xbf4fd292a48ba0d0f0752746d4191a44e048113f889eae911b7a9fa85a2e6ea1e0f6115f97c22d099d9f65fa8a859d26e878afc5926cdd4c61e71)
(k 0x40676713fc87a3693bec4b91a40c2c9909bc458e23691d55327f8a920c719783887cbf26455274892061678c2475))
(b 103
(k 0x55061438d63dafce543c4b4c287a2a4ea64ff05f3b9062c9368b)
(k 0x24abf264929d21d281404f53763a14e811dc9b21d7e57a7485a2a4b499444e911b74a2a7eaaea721edd8e8fd444e949d0145cff43d0b2657e8d)))
(b 105
(b 167
(b 196
(k 0x11f43d1942d0921c40dca849ba8e9d22b7238795c3ee628d2767e893ab6f348d6b3f5164da1622c812ac95234875f84da7674d84e73f61f110a52b90e3a91aaf)
(k 0x10f26d1f54d7b5ad4b0c79faa68ebf429536b3a97230c2459fe7e91f3cd2743e222bb114d523234af71cec98a3e9aa528091a15bbfc3d4b3fd1f1062caba4dd5e230b))
(b 187
(k 0x6d514cd1d4fb0e37e88d8d936a711b889f6989ea85936b30fb97af6c19032353d9da2ea9a467a9c68091148d3d3d5018d9fa8b2228183a67626bccfb8dab280a96dd)
(b 177
(k 0x4bdd26927d232bd151111c49a409d21070b4f9f63747931d5eb30714b90e4da3220c9b46d669183ecaf114c95948d16a5)
(b 157
(k 0x9dc5cfb47c12aa77fc2c1fe758b92aa2a5efd1fe8097e8a92e18e8b2fd2a22d194f5154d54b03)
(k 0x3a5bb1142cc743c39d67010a57fa026ea4e989ea06b45a35f610246ba4952949907da94c24c92b274c622bf)))))
(b 98
(b 167
(k 0x67c0d4b1c652ad641aaf233ed5305bab92549c794bc2c48eb6a9c3c5f9624b9c68f81cd2ecf48d4b818f621c1ed7e3ca5e162b79754e1f2f)
(b 104
(k 0x8bc250f15c8316c4bb94e31ea8da06809d27d9c71d)
(b 111
(k 0xf6951e4691ea389f72720c3b8764195e258ae4c8f6144bf4a8fb07b229e22b944e3090411a506289122c87a944fb4452a2024d3ed0f0a27d95ce31d)
(k 0x17e61030b96066ea3a21d168d03d9c4c245aac9920c5f9033fd2721cc24e9068e93245a9419c575f87d91a3da3abf1d5ba2fd1615c672c53295))))
(b 91
(b 196
(b 167
(k 0x167393a5452bc5895e3a4f32be22ff2744e622579fe4b5398ca162174598afc5ae067ea1edd)
(b 157
(k 0x1e4bf514af222458b139e06ff)
(k 0x5f59c44dd1115997a4e9bb1d2bcff07fc951d43dba3a6329ca164fcdd3a52713f2f92e43bccaf12b318881164bb9cc46b49c7b28a93c2c438ae4588ddacbe1175535cedf6bf)))
(b 210
(k 0x45d271234bbdce54740b6bf6797a919cb032720f69788a526ebf40dd9dc749981a4e7e9ff1b0e95fa4a7b830b95114a5fe3fe370b)
(k 0xb3375314049d2f4262fb5995e3fdba4e9d2f70873ec617f91666b94256627e9ee8d9ba0b338917033dd013f63a729014451939616262fd45d0b49df6bf)))
(b 84
(b 196
(k 0xa51fe7b9ba4588b374f6ab2049927458612a09fe7b9f61a47b3ee621ee3b1164b0ff84b3c811ee22b3)
(k 0x19f1b2127aa226ea54c529491a228593e408f622c7b42cfd2171b8488d9944d1e68d9c4890f18da86518eacce5))
(b 111
(k 0x15e5b046089ba1ba527b14c1a62206edd16cf30bc8b3d9dc4b0fb3d8d23a9ba5f1fa258b641884cecf657)
(k 0x444ee43afcdd4c4e50ae58a54971b47506e86e7b14d2e33cdd4389645aac7487bbec0ee45678ae3dc457e8a9ca8484b915090f62b90ef77f932a5))))))))
(b 117
(b 98
(b 192
(b 95
(k 0x63219dc5b01f218b6870f64f40c12e7b2887ad94e542d1d17397becfa3f04548e067da32879ee8593267)
(k 0xa508d1f4a5819ba246cf2bc8d1e5664c9348707d9f54a749ba458889f6cf599c452dea85aa63c90f42c43cbd035784ba1c7722c7313c7b19d9ef7))
(b 82
(k 0xa5d8c31a22c59ff230f791bccfb059a5e127da7e7fc5c9bc3c255664b9ee488e57a90f0b)
(b 72
(k 0x1f6bb2ac714650f2c653c944757646ba481a7abb9968fa1687bdc54e1ea596b12d3d51e06444f73d48d8586ec74f53fd09919ca95)
(k 0x4dccf3cc3d6564b9ff172b70f02be5e771bd9e8ba1e158ae2d89703))))
(b 104
(k 0xb69525c32a2caf21c4ece33da1e45d3b3951d7e8a7bd4c54ec978582be9e5b4ee36ed)
(b 96
(b 91
(b 82
(k 0x2cc72268c2e733c6f3749d0fb529ee43abc99)
(k 0x33cfa5b18cbd2c4739ee4a8e24c9ac374c657a360de952247d46cb63f0cf31c8735887459323199c7b90e3589789b033cc3b5e888bf48b45d2315f0b7386b22e3653))
(b 105
(k 0x34bdce922caf0359f46322e4ea5077578c695)
(b 126
(k 0xf6f72bd1b274374f645a540fa7b73916a5)
(k 0x3d85cb10f72999e939161cee34e4cd3daac1fe7b16d0349dce1ee7fc459e8da12a504092b1173a3614c7b579164ecf70f6fb4759eb3061529325790b3d45f46caf225663e962ed))))
(b 110
(k 0xaec51ecab24ea92640fd43856739d92f51516858b63da3411a6b9390b379162cd2738cfd52ce53d4f695)
(k 0xa523467254630e62167d2d9faa90f7468fa5d8c64c9664a9561dc951d20693e9573b7b9114aaf45754a2c7b1c4cb)))))
(b 107
(b 126
(b 98
(k 0xf58599c579ea79a1e7b0f579a568588b4ac9d1b)
(b 90
(k 0x8dc24f743c7b254e3088a7c7b939e297a1ee7)
(k 0x3dc2c6b1fc893cc938de05f9d9ee4b0da5339e16398fe958859cef73fcf53351f3ccfb3da7c53dea57a3635a7614f7ac2c3d64e95a7642d3b36b9cdd254cd47cf697)))
(b 105
(b 192
(k 0x12c4397a4fa361ca88a033b42d2e6b4ac25dea4aa364fa6c2f93e8b)
(k 0x4753f4f2c47f21c1ce977e9622589721d1b12c9f0bd7e8ace625e970ac3f2f48d3587398d173b26c2966b4b94e8d8f5254870453667))
(b 119
(k 0x7b1ea9d3946d31cdd3fc7f334672f41ea7b5999a5e8ce2027b26d0b9387ace5ee7f9ca97)
(b 196
(k 0x88a1d193fcfb62ac41ecfe9b2f433e76a78a61accf939ca5784e5f6e733d093fcf697)
(k 0x729fe971ca9392a42d1d4050f465272553a18d270cf7192a85a4e7b598a5c8c6342c33e12919e687a167b394318f667c9d2e8da6cc5)))))
(b 157
(b 105
(k 0x25e174f0e64f9060d6e70fd2e65cec9b22c2949f358964d9172710e4f97a4b89727c433593645a640d7034b98e4acc7406166093667)
(k 0xe78aabc1daa740d1a5d93ecd2f4c13d442c7f5383f8f2489167132d625e8cec5))
(b 167
(b 82
(b 111
(k 0x22c97272889fe6e9116795e8d27c1e64649e1680a1e9b097739fe85936c11234d9ce879113d5012c616cb01842e46a5d5e1391291b1122dce1ce97678f25898b2f)
(k 0x4dca44acf343d0b4dabce73d4c52c49130442d2a62a1e529821e50f27ca5314878f285ac42749185a1e7aa5d5ecb))
(k 0x9492ea59366093eb33d4bd3141372791a3a469f622c9b235c64ed232365e8593b4a50b39d393150f3d42f5164b93f2726e22a9))
(k 0x832f4a529c9b4bc26a5e3c92a1ecf51047aa553673acc528425992a9785ea951525c7d274b339c678888da753ea9)))))))⟩,
⟨(b 175
(b 124
(b 102
(b 91
(k 0xeb809daef080b3c9a2f92f46dce7da4adb272808823095ef7)
(b 75
(k 0x8da4c979ec9f2bc0969f1ee561cb2f9e95efd12e2fbb483097498974bcf657a468d906e7)
(k 0x590e24295e809fe549424d0b412e7548c8a114974e46504b8da14bd4f95e214f6ab08322828a14834f94225e5f20cf69d)))
(b 99
(k 0x1ee80adca109977956405eebd077a5cf649906429ee80b9c264ab939ce09939c6c7b6d86fdb53d34ced495eef5)
(k 0x1f8d68b9de7d234993d4ab4048b0f73e9ea57a5c27db67792e1de710995e95e4bb94db3e9fe073499147f2f45e926398389cc7d35a7cdf55aa4b5)))
(b 100
(b 173
(b 107
(k 0x13941c9946d5309728c7149952226a38d9ce5ebec116ef44e0e73a56eb)
(k 0x85146508972cd1b389523bd2d4f50a45d4d39ceb494cf729b4394e217c7146c9720c6b1a485519ee4c9b68d0acc1dd68d9ee9d))
(b 152
(b 96
(k 0x1b546729ecef1520da169c48d5193a358fa428f6cf)
(k 0x3f90acf1ace5369ce7a9fea92ac4f1d690a741ccaf979ea071579f4953d5f65593275acc1134ada7177d88d8da46758226d336dbd2b0fe358f6ab2751b4b65ea3))
(b 159
(k 0x13d7ecbd21284df3ac3bd9a4a9a23bcfb54d468dc1ccf47c13d4abf419e3ddbd4713979d62544bcda55a8cdf18e0ee53b4e7)
(b 180
(k 0x97a82f73bc41d46345070a33dc4cef38a420faaf7b93250bece7017d475344dde84a76eb)
(b 96
(b 208
(k 0x10441cfd4edf66b083a266d7d8fa7b3bc51a26388f6cf)
(b 201
(k 0x73b9451c4c7b9ca928ab4f5faa999f2753c45e566fc1ca2a7ab09327b851cacfd7299f2f)
(k 0x8dc9d253954f33d1f2926fa82a99df070369eccf7d8a29ce7b22ccf17c6372cbc44dbe8f99e1ed133f52733e5e7793b55)))
(b 194
(k 0x1de7144c24ecb318fe45aac1d7077a92a73b440ff133450713d277d9ea7e9de73877c1dd6a30b3579ca458fe66813e2efb5193a679ce072bfedea32be5e7b)
(k 0x89b4cd149cf739c8ba26558ab7399f2f0fb344b3579ea458ab5193307)))))))
(b 112
(k 0x8d39c41c8d749ced13d4af36d0f087abd2a7aa0255932b32029d12f74a1e968e546a0207b72c1c236fb80b454f36c235d23dcbc494fb778f70f3693aa3)
(b 94
(b 132
(k 0x235d2a11ad013d4235d68d9be7aa46ab12a1b6e546a024b8ee5595205f8ba0e8da46fb3a4ed39cf514495bacdaa30714b92a3b95225689a0e8d9ce80beceb37ced36abc9d)
(b 102
(k 0x236759fd3b45c46d133dc9d4ad9f0f0db3fcab1ec424db7d85a6d388919fcbd4254212e6d57842a5cab3a4124be8d1072ac973f92b25cbe7e9ce6d2f5cb2f)
(k 0x10f7ba74af2a5090679fc85368ce809963d9425b99a5eb9415e6d25cde1cee52fa4e3f8748dacd5ea1eab036abe5e8f90a25e69a466d19e979fcab46d52db)))
(b 130
(b 102
(k 0x5de36db3ac46db680a8e75c7d17069234898767b3dc9d3f87fb952d264971ca89a34be57cbc17d323a889cbd097f8d21683d89ea12548317c71404da7b83d9fc994e92f3dd13264ed4042fbad1b0f)
(k 0xaf2a4bd2648b2743e83a8f91f4f69191adb3bd665e9424e81ad7a9d2cd3297))
(b 154
(k 0x4047a9ca4c9272544ad018ba3eaf54d2946da2973a44f045bac858091f4ba0ebd)
(b 160
(k 0x459428d2a4af2749912a57a6c256573684acda80a4a8f92d0f349321df0f39487c051f0bedb0ef74a766d81fec26d406564b4695ea3)
(k 0x84bed5e669667a89e97036d853d3b5471450168a3e8995687a8c9d))))))))
(b 171
(b 169
(b 152
(k 0x7b95cbd3b15e9d895a5c9a93ea32a59e5a9d70f09328c9f25e5e2d657a8c6f2a44bce29f67c4c5199e2728d5357d3d8cf1ed3f17)
(b 182
(k 0xaf43c9527cf5136559967b3a4cf2f424c67a7d174e4b535cda5791a749350ff2f55d0745cab27cf5234f6a309c9cd5e4f97a8499e4a9660774fa6acf26c0dcfe4f9ae7b2354697)
(k 0x11b41c5789ac3c7b41d2b39d2351c243ae2a097a7d472b83a2ee525687a368b848d263d53e84cad1b839bed1)))
(b 160
(b 152
(k 0x43d1facd0d46cf5acaf1acb51039ea3e57ad695a6c979369f)
(k 0xdf24674a1e23f3b43c47eb291b1ce951c252b0cf2bd2380873cac95a2e918e94ae3f0151996e51ce839d2bba2e8483d5372343d4d45d2b07acad3b3695e3fa7e02d1))
(b 157
(b 124
(k 0x2f503454e745c47e5e7c9b69b92b8ba068a9cea3)
(b 196
(b 102
(k 0xe9838fd4b97a2f9b673a4c7e8a29f02fa6f3d899d2cf35c1f95e03f959fd1f36d399b92b3f44545d35a29ce7b)
(k 0x6f27e564dabccf3a4e72f411ab7a2a6e05b95dbc1b63f3932515579157389ac4d1f67a5cb5))
(k 0x4d51f48d2b3d50736c4ba031739c33cd754a2e4d96e5a97a07b83b5d174ac9f33d4741)))
(b 152
k0
(b 154
(k 0x4e52e5ed04e907aa5d66c713e9783ce0283d0459255667b1ea3aa9a5eaac3dc9fa093ab51398b92b26e8b96e4ec051b07ac062e79a528da5cbda0844e728aa3697979d2d1)
(b 167
(k 0x28e3e91a1e57b1c26aaf87a732f1674fe029d9fa89a0e1234d546cf879d341)
(k 0xea9743c9517ce9404106c743c43e5f135192a4ead4ab015e979cbf4e997a020fd578f69741d1b10a388c69f27682d1)))))))
(b 167
(b 169
(b 107
(k 0x27ce2468f32d11b96964af07b4b92646b244bd233897a3e8c63c8ea6b9bea9)
(b 91
(k 0x6b9a2972dcb527c0e6c94b4b54892a2c9ae0319c9c45d254591ad3ea304d648622ca62be922a0a02b3)
(k 0x12eaf324262513254657996951164f87299e714ba023caa4cd1714a84f92e7143c9154a829c99a7d1394b97a2e96a5b81ed22452bccf164c9254752365b8e2579924a975472d)))
(b 154
(b 124
(k 0x3d48a956a94b491234a0a022cb157a9929d)
(b 96
(k 0x27765535354a45113a3a95e7aa021571f49d0731d4c51e364d5ea94a7296a6444e727e9394054d8f9567ca122ad292f60f410b32a4fa4e9568da5a2548d4e4ab4b55f2f)
(k 0x166af27d2d2648b24cb7274ab51cb53d44e99e4aa5289ba51b1664e9525ea5a23ecb3e49d2f50744e8301)))
(b 148
(b 96
(k 0x4bd3543c7e288c69b4ec9f0af2e9323791a3593e31bf41d5463ea3e4ea2a1f8ce4ca020ba46a8c6389b3c3d52928e0e7981f566cf8784be5aa325e95326267b)
(k 0x1667b06395a1e9c9d29f32c44e728a9d25493a55a06067dae832354d13808cf1ee1e9b31c24ae9818f64be2607bb5cbd234952954e0e7e897a554154ca92ad2d41e1ea3))
(k 0x4559f2f2f4b748caf152c740418e97549f4932d44b83d92f4132501264db51a3454e5e7a8f673a0240d8e5796aab))))
(b 159
(b 169
(b 91
(k 0x8b5e93e6592e1b42109f249c4791644151d149112a50492a2a899b45951b9413f0196aacb3)
(b 107
(k 0x22d7adf284b526c9308225e16a36a32f4e7388ca508f69f)
(k 0xa15b44f825e9339546452d4b30e2a29424aa7e7a2a4b512f7e8e65a847424f659ad6a32f439552344ef36ce5389429fa69b44f966026be992a32cc25ea34faa4799e9be96896a8ea32a5425d)))
(b 160
(b 176
(k 0x55a6c950a0aad167793e89a125496a6faf4a3855a9b210a3bbcda55c94d2968a3bbc8b0a6b94db2b4b53e5f5015051528aaca8214bbe9b5ca89c951aa3)
(k 0x6da524f9568ac0cd1394ef12f9e9b679a429ba3ea0a5225ea343d3747e9b0917d3964a8fa5a2d4bd33c46a1e9593e81ad6a3a6a2701))
(k 0x7b51a068da1e4b97a55cbc4260e7ea5e77a2694b7ccf20633c515fb2f37e1246893c551347e024a8df08d5a90a489534111a4a812f25a69b4ab036e464a8d51cbe0ee5)))
(b 157
(b 173
(k 0x25c9f22d533d32439e0e919be3d8ea4695e64aac29aaf4f9a25a99e20e75cf4ab45c41a0ed747c27dd66bd35466d)
(k 0x36a8dce46cbcef47ceb3d425e6d958c7344eb027d4668cac7b9ea9b2f49dce2728d027d472b979ea5ea733d89bec0f71709392bae566fa7307))
(b 169
(b 107
(k 0x405133d44f5ea2bc7b44c8d1dcac46e025f0f3a6ac2958ea468a94ad614f602710a14fa727596a4698ee7)
(k 0x15271515134241c5463445b5a22bca327dde509c69a96827d474d849b409779d854136a5a34561425412d67a4c89ed16025d0484daef4f50124b135199659961324286da6d39da28d))
(b 160
(k 0x15927cab44d3140c129a9bbe0e67a7697c3cf542473b1c4689dab2d13bc8d92a7a65851d04ab0a34fa5b651de8d8381b53ea32acdf2343251a4fbbe9b01)
(b 154
(k 0x97424ed4bd4131c505558495646d8e9cbcc14d57b4513254ab4b98e5abf416f414ae2663bd4424ef79a768ba261ea9914d578ea6d2a49d68a0f01)
(k 0x2d50744ced3452b31d0f40c27ca341c1d55e4f8f631a5da2fd))))))))),
(b 184
(b 117
(b 95
(b 76
(k 0xa998d4522c9725aa59fe82a8a819039ea3424c560f27dce52f2bca5515253dbe43d696979221ea7b9fa0668a6c3c46e8187b0ac63368632bc7b3ed222d70342cf52456f15e129b2f13ecb6b5)
(b 124
(k 0x634bbe52f12ea920cd32bc0dcc63d906b5)
(k 0x4ec93829fa699f2318f11ed6a85878ad48d18c7b222438f69396b0530e5e5f00fa4c8325c7e69c7c88a0a3d94a468a51ed360c7033bc7b3fcfd4156ad1)))
(b 103
(k 0x8330c9718ca712f3e94e419a693030dda9321d5e628aa419166f3440ad06579f225c8322cc622d52c70373d95e4398681a4e1bc87689469b)
(b 175
(k 0x9b2a4a70f69798ea31bc1851a328da3eabc0f7396391ae714e4c9364195214997a4c9b10681a4ea2a9cfac5)
(k 0x62a6c8d28caf2a43f46f469f2578fa7a89326c653e46f1158a7fcd4265ea43887549224d83d9bc874bc9b5583c5472d3bd393e4ff39d1b25))))
(b 123
(b 103
(k 0x152c327c29cb64d89c954f668923330994994e549a26991f27cd14d9e44b5daef156549367c855a4c7b979da63a2c22e0a539061655221c6f1ec834d92f42c871eca720d0328ce2ff)
(b 124
(k 0x4a9e47321c6d1d4834bced27c4fabc5d0ed53a644a9624f926ab1054c92aa30b6398ee3e9325182da9c994ecd34385191d3e0e3114595ea9)
(b 82
(k 0x146ff22206e6f7fa5e7d9de69a6c0dea726e725895e51845aacb197be4ed3444f9764e54e5895e519de12b457f837aac9f2651705)
(k 0x26cb11466d962379de038cd48b1ad524dc05a2870de80a4e518bb1b5a293082a2c793b6026da1658853a64ab254b14d9de9f))))
(b 105
(b 100
(k 0x22ca542c794543eabd333bc1de0dce6761154b94b3b3bd16e7048ce5823ea4af506b8291a979a63298e4b8da12e8b20c6d34d8345)
(b 124
(k 0xff81bf4d312e518e655cef43926459157a9ff1109aa1d563e91625d03424f53fd2a690f23e90eaf)
(k 0x4ba8c9534cf50af7fa8a7794a8708b51a8a1cf3b4450905546d165e779fea79ea5f12a518d64d9163192e52a021072b25c2da3aa38866d85168e694cd3d455252352e952ed01097a2e6e41a950ed1)))
(b 129
(b 100
(k 0x2ac950a31ed2a219de4391a458fa3c9365ad1492bd4af)
(b 132
(k 0x874149b2d5013049705546a8cf5)
(k 0x4147921e7e5896a22c7b2ac5721cb5519ea5f1565387b13c87519627a95f1f0714a90e4b91a1ed3721cf5539ce25e7b579821e47b0f6972c4930f682a2d5628b3f2bc9139d6a6f)))
(b 102
(b 171
(k 0x13d184ab1c47913d4be6e4ad790dbacae29ccf501a2a34f514e369a295244184d19b9264f98ea5)
(k 0x8d22c40d6a5295e80923152acc13bc294a249aaa82a8a08b4fd549160c2455d2a4d91677863a651f50d82f5))
(k 0x2542171597936779f27913997adea292a55bfcf51de1f26f17cf225e6f7f93e26dea7b021dfe48a94bb2d66e16b091365abfd054a83d9e49b7a982d1))))))
(b 178
(b 196
(b 117
(b 207
(k 0x9b28ca925c3360a95892de47d7da34a49f68187b66a4e40c6f1f55e95)
(b 158
(k 0x127574b54153f20b03)
(k 0x96bdd250a35591a2bcc52a497335ee21cc50f94990e46a5abd0ee6390ea326c7b5284b57a3725cc30b59ec0ccd28d2b611117faea8ca12222a4bfd2d3e5194254a3354b28cc33e64b37)))
(b 207
(k 0x1ecb50da0959867a8d1ecf7255fea32ec4f9764a8da4c946c50e24d95e0f2955892e4c8795a9465eb342c5465793e2568d4b89f28c9763846b24f74adb6a9)
(b 171
(k 0x28c548f65198e4a956222c328db65a9030fc6f2d6573712e5483dd5cc72bd055196ae7)
(k 0x33533454cf4dc88a5a0f7889f68ad8666c5244e712b51a5a5d52d335559b99e25afd3ecf940d8a7393f3e495ac20c79dcdd612d6d3033de2a7904d9fd8a8499a5487b9b96a4adcecb))))
(b 188
(b 171
(k 0x9fc14b293d366aa80a92928a360cdc98a7a95bd42a4bf9eaae5ea02ac98211abf36d012bd2b5184f606a32fca71ed2f45)
(k 0xbf9edd4c117ef5414609528c9e280a0b452124acbf7ac44ef0a3424a955d27a99df25))
(b 192
(b 124
(k 0x132ed339de3cb14f51093492e928aeb14f52bc9525e22a90a57695e1ecbb5a9f2bf)
(b 100
(k 0x795198b6133ce717a549da62d14f515e3dd8a4adea1071173982cb)
(k 0x2d434d6aa2a8c8732ce72222d906a7a7e0629ed4e549465ad7da61eaab2c4b529d967f1520aaa9334ef8e8f25298a44602162a933493314a525e8e13241a94f725416e8e3ead4cf4157ebd)))
(k 0x2123f99a629ff4f146629fe9f0b65f98a26eff4b546c70ff3fabe2ff2d4747f1254a95e8a92b62a3a679eb4f378496468cafd1d5e857bfca925c4954e959ee96aae57a8d8ef9))))
(b 196
(b 174
(b 130
(k 0x9eb04c3424c522c912f411af721d1126d565d946bf)
(b 112
(k 0x8a9e5472b34c0967f958862da3a58aa49b2442f51a1bc9b4dc8712b4397a9b96d2a73946bf)
(b 100
(k 0x14666a12489ce629549b34c295464a8d65e9ce4d98a790d128cfd958d64dbfc39d5252844cace71c4c7519768b)
(k 0x25d529b22cd3034a5d525ea4e5784ba2caf2ac835f821c7f25cac2590efd0fe2ba2d46c7))))
(b 170
(b 177
(k 0x16a518e2a2d84af13e57863a8d472f54b3d0af51a8aa39832b17e5a952a398e939466893e1bc9f4142d6a7472be9295)
(b 187
(k 0x1272d4a31f69ad14af4b4a297a5195e2f4771bc7b21d4a4e5274b43dad5452bd2abf09f5196a9ba8a57893a2d4551caf28a9f3452acd)
(k 0x14627d356295e66854d853f4d68b273fc28b3b09f95a6aa32f4d17f99a9baa71f2d52d057d849196ad20e74bd2d574fcc37f84ce77531461baae4b9a2e74d67311)))
(b 168
(b 130
(k 0x3fcc522c910938dd264b9864d84ac7d27579224cafc132bf3fcbe7b87e8f8fea3)
(b 82
(k 0x1fd6b22ca339c052c657f53499fea28bf7387bafd453fd474b0f74991f3dc8b519ce6696b2b)
(k 0xbf4acab2bcb11fca925c519fe629965f8c549cdb2fcaf4da5a25452956b5b14792f52b1564494a638fe1417b97e56a345a4c518b64d95eb5)))
(k 0x4e54aa91171547545334fb13945a663457f0517e2af115be56a5bfccf))))
(b 190
(b 168
(k 0x2d6bf916bba968fab6b79bc5faf4048a5536bf28ccb2f67eb525c9c97e5591647d46ab92e5e95ecf)
(k 0x80b0517274ad5752ccf1bd054fc51845afd1f36ca355cd3034aa536d14396b1455fb4d5728cbd5a834db74555d2725cff17a51a2ccf4fc0ccb))
(b 124
(b 168
(k 0x4d58292bd4af2948fa56ff1ee8294a4c9064595e3c4fd1538ead67b47ccf2bd0322d2abf1822b845d750547e6a57aa43d8ef1eccf1565394654dae3254d438a9534d5058f95ec5)
(b 158
k0
(b 188
(k 0x3fd3d0a37fa0705098bd4af9a83fd7aef34cf7455114267681877c44116d331c0d154268e82aa6a9)
(k 0x4aad4a30a3a2a3a7aa123dd3b2bd6b34d7e28f05424f50b6849ea69845b04d3a298aa904aad5a645b069d88b8299ebf81a2a2327eaa44d5112bd525fc0450d7e8aa76a28da2a6d32f58a4bc15df27))))
(b 130
(k 0x27cef304e736c055b0cc52ecdf392be9e22ca7474af9f9272bd7a51be4629f27f8f64592e778c13bcff3e55f54d4612ef928c8321c7d24c992ec1be7281a6d7f1f)
(b 112
(k 0x2fc17aa9809cf27334cb53cdb09537a2a65a4e5ebe44aa228a9b69f95e5e9ce7e85fa06699362db44bd32c2fd7a658fefd1ea3fbbe4f47)
(k 0x105a1a564f4f220aa351516062ce5f705334c149503424792bdfa405152ba95a729ac152546511778c12128aa4a88aa4c5111549f6849facb3bdcf273fc1fea33be8a578f28a98b1f))))))))⟩⟩⟩,
⟨⟨⟨(b 125
(b 163
(b 111
(b 193
(b 73
(k 0x116792247b2b43d95a5a9062247b3051630a5454cd6778c21fe878e4f6972563c9fe3d85b3d5168796b25d0f7783122cf51e636a3)
(b 91
(k 0x185de9724a9d0c48b01864a9d1c8d676916188fa1def71f4ff0c4b2a325416d126c88796d4e3652a05f518a639c953a79)
(b 79
(k 0x8cc452ef543c5d061769ea9d08f1ed3a3296a5691279)
(k 0x459c49d2c422e8b4a8f28f0b5a25464792e3ea1e22eff44cef43ce325d3a7b02dad4f21166f4252a11f1b16cef1e422d0f14a2e779ed3a5d))))
(b 73
(k 0x236448f6a7092c5dea35a369726211789bd531a4ab61bc8b3d48329c7b25d1b3bc41ad55b8ca542927a9e471a6876c2d193bcf51db1b5a83bea719404ed22c5264af546e2ea3)
(b 91
(k 0x9528d012225a851bfd1b43c3122cb51cc6443e1609d30976366991635bb414f01ac88da9d117692a29cab534ff4945d2d4444df1b2563279)
(b 79
(k 0x8f1ac4b912e722c4652e4ebd4538f65591346431479b2449e4b5)
(b 67
(k 0x1b25b1c48b04b1ecf2a307f8d8f21178ca1239504f69d08c95aa49ea7f9b277a626f2d47295)
(k 0x28c95424212a31c84bc45ea73c5c7ab5c2128da5ce24e8388f656a74f222c8908f22c7b1c9ea7fc651b07b22c7256c252a6f))))))
(b 108
(b 146
(k 0x2ac9d4a424e2688ad6a9a4681a16f506921a523c844dcaf54ca125a92624ce30737a927133bcde95)
(k 0x998ba3eef1ad0b0694a92e3e93a2e9de45bfc0ea831adce9494660916ed37c6fa6e3594614945933134654b1ad09252df4a9cee3))
(b 102
(k 0x1a49925ced0189a51208099496997192e4980f69d3c9069976b04438d249a3671aac237013b4ba889fe5592612f449ed0b46c0d2308ee363dbb56a8d)
(b 112
k0
(b 107
(k 0x264d324c34dea3583ac451b1b48d1a4ef8c8b20e735c447b24af546532444276224aa367f94612227173bc7322e6b35d0b113699c679a327388bc65fe7b46cf297)
(k 0x15337b8c0ba4cb8e36959fe85895b8cf6499de793d4c1))))))
(b 157
(b 96
(k 0x4512a35ab276a6a7f9c60ef4c9ad0b204893d4458d633a5622ad28c7b093c2d137a9de71a020f234cd4f5255fe738349328aa1a553a4950e9779ea2d9fe43aa4358d23188cbbcff3d9e622ab)
(b 105
(k 0x51c7d0cc690df2645b1ac8706980a2cf251b8cef0ad21e6a4992a24c951f48f889161170d3d4872067fa54d2d3)
(k 0x8e9a49513b55b8cef264ed0ea6092a6f842be46fa0695434c1719de5581ae3e9a90a99088bd5de819c697a55a6ad)))
(b 146
k0
(b 181
(b 111
(b 102
k0
(b 85
(k 0xf69729c8f46c8b2543bcad4a93a45a0221aef404754d42d10ce946cf2df)
(k 0xd6912027c96a8d9e49396af5038d45539070140cf27b93b22491275ce0f6971e48f3b51b4fc897a952d707cc64ef379ee358779f2791ae521ec7922cdf40d1b255ae8d)))
(k 0x3a9da469e4f500eb457ba364e499425ce07b2a9d5ea4ea5dae409feab22cb50f5359c65896a6f8ed37d1aa922641ab4a3))
(b 154
(k 0x4bd6329080c4cf90faad255093fe5260956e320c46e121e73314338c9d3be1a06b86a2cef7b853a2cef2d48f3dc83808f93ccb542cef46dfe8d949eab3)
(k 0x89a3442d622168d5491640bb41025d768ed029cf2e3809c2274a722dda12a8b7ba36527aaccab))))))
(b 119
(b 157
(b 146
(k 0x7127c91294c522c09135c2cef8fab4b50a6a6b1949509434ff22877af4932b4953490b43481af53ea9)
(b 116
(b 105
(k 0x1f251a650944cff40c465473a91f4bc636f91349cef0e31f4f9033fc6b3bd251f293a3f013b4d28b)
(k 0x28d031e244d3b47cd2a393e93a2c6f13b0f944d1f3493e8b5194a379be911be629463e5de8189dc0c20245b5be4ef27681a7cf537d1699))
(k 0xc2459ea3da8c6b2541155a4fa5c86a0645a4447e6aa9045c0c97519035495a378832a4117172ca8d32ed0975492b4353b25c83465463598ae3)))
(b 169
(b 105
(b 146
(k 0x934c4910d68da0424d023c97a4892a693d41c61e5e9de8b9b63292248dea9f)
(b 111
(k 0x80a5e710e248838a7ce62370124439458fe519ae9918c0ff014f92217413f018d8d697a2e71458f26905b8d93e4b8e67a98a3c8349be5b38c17c650ec5b23c572e92235c6d1681)
(k 0x8a81244236794c89dc6cdf2b52e2d83892f0109dc6e02792550d24516e33fc3e834a3c5d27c533bc7d7b8194e2489fe7b9da6945838c040ce919d9de6b14c544ca3c872489da8b3d532bd)))
(k 0x13545a8cb306b56a0404541a2c9f51a944b9220b29152426a96a42912ca0245519027a9a65596a0c481119116c29aa5a915441e75523d498da268cbd56699))
(b 161
(k 0x912042031d1a46b8d81be3b231a49d858a33da641948b22862a89ae3da320a54b98a45d052d46642f1)
(k 0x46d469911b8e94a0f994a2ca55eb7d1742cff04650222c9794a4e5a9aedf0b4c4e2e8cbc44a527399ae78893ca4f145a2e359471b0ca11f89ca4f92d5be1bf0d6ba4ebd11345b4d32f5))))
(b 161
(b 105
(b 157
(k 0x89a0685d1c81a7c3a9b2868fa268cb11)
(k 0x116b3474a544410f4fa465d4045140c994457a32822636bd1954a4eca544565454d909897562f7468431e4690fa8d264488d21458596d3b46932ef05b5288e9ad012e8d28b59becd3))
(b 97
(k 0x46c753dcef16472a7c3c8b236a948e8e2ad096a92917da228e91212dc2bc51d444e27aacca7)
(b 93
(k 0x3dd3e7491afb0f277a9475216194f72360d4b2748ca8aa3477916a57d8ea16c8b3bc7b72ac4458459647b25a878f60af0f49d197784b5ee5911519135165d7d8eab3)
(k 0x29d6245d2925a8ca365391afb1bd11599ca1197dacce54454a11959a22f943d1b34c29e3296966fb3d512d9))))
(b 149
(b 111
(b 169
(b 85
(k 0x8b28d474dd1749ce3047d5e163f93e8790616d172f02dbdd1e5890651c6cad)
(k 0x4bca9535174f5434653e719740b31b2e9123092a12a6f45c5d46cf20f78d975528d0318d6308b28f27c53235523790616235cbce33bc3f46cf251897c2c8b3bcdf46d12a5))
(k 0x1de7ba3729504a907b809ee97a4e1027b2a5f3113d48595a87a224bc654f8c2c65115287b4a8a30e4631ec512540e52a6f2ea2ca9512f1))
(k 0x1bc7b7c9e4f70912e9024a94afb0f76f9f695ab4a309378b4c3dd4a4f87ca943aa1aa927c85255ca449ea4447978a1e0a346a229122445a5410f46bdcba8892a72aa43bc43548f2a51bdf6bd))
(b 157
(b 146
(k 0x256331f2f4414ef3c5014ca0640aac0cb014d48a7a8d28688fc150345c7489a32c0622a9)
(k 0x80aac3c5571340c3e50188a064f8f90ef829f23ea1b1138d2f40c3bd2a709be7ca028b54840dc28b4046b2acef116359de559f280c4532bd))
(b 105
(b 169
(b 111
(k 0x11b2da3cbd2c4a71cca304b204e631a163dd1b28d012023090248cecd70f1c2809028ca624492a79232939f2217271cd4729d178dbbc22ee1889ee8ca024090d4647d05d48902f70bb018d9128b)
(k 0x3395a49a0253994499324a94e79065459123ea322224b294994a9562633b052996c298c6d39046a771b32c041dd4a6bc45eebd))
(k 0x4351621c6cd70df82aae8e8d277af4ad116779b6d3038a948d8f9e614e8d265c64081ce77c44dfa180d69f40aac898d94e71acc445124c9ee46af42894a4c9029196646b4e0b01))
(b 104
k0
(b 111
(k 0x3d90c46c866997b3328c28d2a478de6997aef111b5aae69ab4225e25ea1a419c27da9a2d70344c37ad7173be2248cf169894c9d113c4fb35e368b)
(k 0x10528a22ad02560b25519be48a4e7d84aa8e22bd))))))))),
(b 95
(b 91
(b 175
(k 0x435291c4049549f4ea86873313841edce2a9c289049598c277812788615298b19)
(k 0x8cbdd610b37d9924c912548f10617d8f2a58cc6ce149442cc9789ee8684dd4ae17d83ca947321c89316326f1ee6f844b7c493a461948aa05518accc5224e17d8fb21c751e42cd127d8e5e331))
(b 103
(k 0x5751f548b29ca5cbd264ab4f4fb0594b97a37932699f63cc3425cc27c9fe748419d461204711884b98c6b20e963c85e98c8b1bc7920cd38fc641ad2e6f9de39ce32f60a25c6f434e31c4c52f5f6e1)
(b 79
(b 89
(k 0x37d2f292f44ba44c534cb6a7a2966f25e4a1bcff1e662f1)
(b 78
(k 0x464e5194831e2948ad1c9292c8fa0b22489a1fca55297152a4a3269916bd)
(k 0x21ad33fcf7194a9146459de7baf425e628997a64a7a69820dbf2926479868833c42b50635824918cd2c569061df1937cab5e9ee2b4191ec7d0d6a918c911e52f1f)))
(b 97
(k 0x1131944d0d3dce10f2548ef3c55a459067bb4cb5055418fa4790e458ee37926bd1be3d9ee35a52929128c88ec65e2b3)
(b 105
k0
(b 85
(k 0x8920c790fb70a32869eed34a411f56b7cc67d93a518fa4183929cf644a5c7c9ee6ba0a0b23093b050e489949374353146c21a628d8d6911f5f6b3)
(k 0xff49692793c4e95a43a52319414434e13ca3292a0a1667921cfb059bd71e43c65e251)))))))
(b 103
(b 65
(b 179
(k 0x1034bce74acef464386028cc5c8cc7ce3116278f27190e4657a2d2f73fd06df1168da321dc6b05b9fa0c7537c519f56648d3b57d1747cdf3bcf94b893a0cf94ad1f4657b05)
(b 155
(k 0x216712f422e0285cdd533dcef10b4ba1e5e9c677b9cdf)
(b 167
(k 0xa90836f86fc7d2f2924c25f05599c6e70b60b67d1ad2e189067f9da870ff5992e9aa3ea3)
(b 161
(k 0x185274b6ba52152441a3335)
(k 0x146184755ec64790e7a293aa49d205b7192e3c9c471a565399696c284b9c48293273952651e6c220c791ac37e3277906bd29cff34e3e1191293a1d094b9e0a7494e6559c047d)))))
(b 77
(b 105
(k 0xc25b1ad1ebd34c3dd1918d7a4394608a12c64fb1d4d697)
(k 0x20d1924d053843dcd2439ce9e9563c92b1a42ef1f1a57adf3bcd33ec798c9da1ce97315c26328c46df69488dbecc51bc878c9a628dda81))
(b 83
(k 0x415536101bc6229bc82634a0b0d1e420df6b097a7b9ce86b84ab00a66aa90c5ee418f25995612efb2f4ef37dc349043cd4a3408f28d82fcd4e75490b435c2ed)
(b 107
(k 0x1d48711a7914681)
(b 161
(k 0x3c90e8dcf4f723c1e516a71c28328ce7)
(b 173
(k 0x1411e4b35f52920c4a4932d264434d27d946810ee4197b0507d8eeea7b9d29fa0ae108f5e91a56946458f2a9)
(k 0x2f4eea94e5293ec12f353b96641d243fdf67ba3e7787baa6c286a0a21afb3a4ef3dd0539e92e1)))))))
(b 111
(b 85
(b 102
(k 0x5b80c0c1c4aeed12998bdc1c60276a1a7b912b288dbb4f7434fafb202328e244d12558fb05)
(k 0x4bd1e3da5ca72b41f5f62ca321a489384ab7a9da0f69735dce4f0635391e419162d9e44895a419166b))
(b 97
(k 0x6b22c074777b9c23c88a519ce769944189a359c2890bd1aca3809eac29338689a1cf05709da37c7322c7728dee59)
(b 91
(k 0x2b4828d644a5cb52f48328c1f54686a325ea5282a2c0b551a25e2768f2c9)
(b 79
(b 90
(k 0x21a592251907ba32df4b9aced0b6569e43893a7b8fa76922bd0ed4f525789ee3289a168fa0b3011f60aa3)
(b 102
(k 0x22eed11319252f70562d8f6d74344a602869317b852e036d3c63305)
(k 0x830b60b27aa0a5b4493a41844b7c9ea71dcad1ac3c8b21b97a3b8c68f073415de418829ea6313dbe8586fbd445de2ef2d91943421a8c9660a64b9ced3d86f0f76f8723dca44648339d0d2cc14d697)))
(k 0x1f49d192558fa4c53d494f50f58ba524e9565ec6512112f52f4a304d8c9c27aa1a3ea2df669)))))
(b 79
(b 89
(b 175
(k 0xe32acdb44c29e36459de6f98a9597a46c043fd46468de2526b21d2e22d7b19)
(k 0x45cf9729df191ea72bb4ab4c4ff131325e238d73325854f481394a9216e7808a329ce746d0b769ea1cee53fd1742e33450ed3c66e5197a77843a04c92a6526284b85dce28f193b4bd34deb25))
(b 161
(k 0x18c6cd30a7a2a767bab6699ccef42c42dae81a4e464a920ce729e4a14f0174d2c94a1a7c84bc2d2745daf35)
(b 125
(k 0x789aca713d1b3d48321ce72341ee5946d0d39d569486b29d3214ef122c931ad352b4e720cf21cc5b21c339ad133bd5297)
(b 107
(k 0x1cc932346b91e4991a690e4539e4810611f4872757a3c83ca1aa739c9a9ea34bdc349e28f8c237a6b194b9a65907796c7328d7a329023c95a5392606fc04767318c3e9ce5196c116026b4b9a6a9)
(b 167
(k 0x5e94671114f5414392043b97a26a649a9fe26a239c44a4d6519f52e12f0112e459c4731344b9de7d5e9a6a9073a9ca37183db9d3521c6b3d41ed471f4b9a659)
(k 0x1c7055e4739c67f9f2779651908b4e95a518598290521ca324cd354853a648107953ba525079539465ea4aa90992c97a1acbd54c14cb01))))))
(b 91
(b 175
(k 0x22d2905e8d701329313dd0d3eaa4831c519101959c21526b16d1b1ed2b115ce4185e86b013c4093163289)
(b 167
(k 0x2ac4535d29384b528d1b0ed46d46738d662a044a546c900d6e96b96a30cc4fa648ca80851a04b524e36a9)
(k 0xd73250d3b44ddc28699298ac3350e16b8df2546420df6548fb76a4a1beab384b52a4ed8ca1ae9)))
(b 107
(k 0x2760b1906f25c59448f2e52a4fb072bd4c51e5a6439467b931164a95e8de27a654951912772a3e38ba4e714554bdd2e6904d5f6a3328f769a4a8ca0a81)
(b 99
(k 0x4a505051b8cb2458de69825a0c20b01328b270a2d7a9909da8dc66b9be288de699da81)
(b 83
(b 97
(k 0xfb0ef8695222ac2a49da7c9933539c11487253c428dc69295222c1408aa33297a08aa321c6b4b9a6f7)
(k 0x14eed9a9d282b94fb2a412e749cae1328a925cf1164e17ba4a69087539053dc833ed46499a63dce729c149522ca0a77a8c892b52e236a325cad39dda81))
(k 0x264ed1c4890a97d95a5399505)))))))))⟩,
⟨(b 163
(b 111
(b 79
(k 0x44c4c26d492d5253c853da51289c0446e02819a67c9c64961f291f23e51326d47181a3c3d0b92887a5ca72d63621f0171c6425289dc52e469363d81b8869b2b424a5e1eed)
(b 124
(b 73
(k 0x1292b4e23d96a41a54448de3d943459da8d906a710146512232833d48b169da112193d4b20b729524f59882ddd4f58da8c225ea5184aaea6a248c2559d297)
(k 0x44d16711de973fc4a8a18e4e3518b604ac6692391652e7b072458e22127f9bd2a3e974ed13a8885393a793fc518ca0214e61768988b6a329d128d))
(b 61
(k 0x43d011e5410db3895621ee9519ef091538d972568ba299561d2711e5471902fa8d1224a89576328d5248b8f5424ff464d38f88fc25c64051926c88a8230a5e1e7b)
(k 0xef2752e748f256a049b1f4b517425dc6849fe4062677a067c95a5a9d26311247d3f8ca12769fe7496a0fab53b4973fc9b8795b0b0b4a251a7689284844be5014a50f46ced425031d))))
(b 108
(k 0x8913a3386324d564491e973a447cde50bfc7521eed08949863c2d2a07f033a9422135342d550754a90250c74b57c9d2d3101a99192ac9d638c650894a7495224bbc64a13b4eae3)
(b 114
(k 0x8cc949508f44a3284a5ce911f8c84ad24d2ff07550bb48c9192848d8f9f2818ea769120849450f1f22503234753e53ae3)
(k 0x511e46938c8c93a499fe5091a0439e5c6c734d4614e292691d4591bd3146c8d3cb1c182791a461638e33a91b191263d9d28da927f9cb094b916ab224ed063c5d0f4751a4091269942b5))))
(b 157
(b 108
(b 96
(b 79
(k 0x13551d2371c0c76be50b44cef3d45ac44e7295cd4ef48c7e1de3799e8f07)
(k 0xc71148c8507286942814d41f249cd4e941d56206733fd2a50912690722285c8724510c6b3e94e3684d4731148c69328929950a99))
(b 101
(k 0x1071d4137073ac05114740ae379d465838fa89)
(b 146
(k 0x1127fa031f08a12a79225353aa3a5a82fa568e994514053303099a4a023a855a4c7915d3507334a6a7574a3a14503404e9444791bd1307)
(k 0x11d1e4a9089254ea40a224c8839d6028490147d294554148d2f444c732880a649537b8cff))))
(b 114
(b 156
(k 0x3e44caae7684cd1e02553a440ce2438f62a72748d475de0e8b08f9ed2e9ca02ff)
(b 96
(k 0x20297954e9109979aeed077a35353a51f3790e49c555dd4f10a3aa6a6092a46912676b8be97c1c47d1a55a124a9f2ff)
(k 0x3da5425e7b4ca0251bb4ab2251106bbb4da1af014748900ab559fa9cda3d9566f4be0e8d1fe9784f07b459de468ea2a9be0e88a84e9)))
(b 112
(k 0x92a253542d1a6092b0711a2a8ff2f284c70219fe06509f27682dc0ced978ff077a251d468d29acfd4f3a60ea9)
(b 91
k0
(b 107
(k 0x34c794db14c722c3498ea304c914ce699c67fa12459de0d2e34d4ef034c0e6a7488613327778779ec873cc444d54934bfd8e97)
(k 0x7e9338c4c80eb47229c70733916779fe9728447e0e769422b8ba3498e7187199cc71a4ef1ed32a3))))))
(b 181
(b 91
(b 111
(b 124
(k 0x5318c8349d132a47b07b538f7274e28b05977877bb4f62a8d24493a971fc2ace613737a9cb6b50a93bce63e8e276876a0ca73dc712c880bbc7d3b4f23bc7c9de8da1e5b1e4d2a3)
(k 0x9fc74a34bc9796a3fb6c6304d319ec9d0a9168e277a1a4e8c63da5c1ad521a4a9868723c9361e53a5105f51a06809be719c24951d07c6f47dde89))
(b 114
(k 0x659c93241dda38d017b92a7b08757d2f7fa7e7c8513dd272a6f971b6c156599ca32489da1c445274238d6479547f245329707f779ce338405478aa6a592a92a89)
(k 0x7bce41ef359c8722684a4d4f2970519cc9a358b23e8d2328f2a9097bfcbe7c9ee8088abb4f7878f73e58e44839bbc674bc8f202449fcf7132478fe289130f0f77f8cac754ad48b274c5)))
(b 97
(b 95
(k 0xdeab7b91251b8cef)
(b 107
(k 0x379eead22c8f26c15ac77ab4c32a844053a1de9d3d521929c2738a4c04f98aa1a1550341ce138e6a04a32d45010b515242549a4790c74e8727ca4286a7244d719a955ee97)
(b 123
(k 0x87a0253c94f7)
(k 0x87bb43382f99d2e778deb91e4a131c3e4e73bd2e7694237826a977cb9cf54952b364ed32ab4196021ef2323ce34b9de7c87c9ee9a994329f2d308f928ca2c9720ccd6498de1c4451dc557ba5d5a9d))))
(b 111
(b 124
(k 0x28c51bb479424ab1f49139c390914e4d2228920fa97245db0d097389565392a3e897ad522e90ef73a02890a73c9122a922898f7848a696479948fa9d)
(b 196
(k 0x44be4e9028bdcfea33b4790a3838be9da26769eead26a7493a7c94697)
(b 187
(k 0x9174cfd391f501101b4a7217cfa16a2443d5a9fbb509)
(k 0x16ce90895395a4b8e90e44908a891e4a35309d1f95a87a7e404f75750d288fb41037ba54e3f9725687f519b615a879049d4b851c3d1f35cb70b))))
(k 0xee9d3e52e808ba748ca3e98a488f91954276ae4194e3285124892e7b884ba46f13b398921fa5cef2853a10932ba4318ce39a5c6f2852aad0a2638ca8484260ee969942ab))))
(b 187
(b 91
(k 0xfeed41c8931c76a0e87aa4670484cf0742dae89a3e86a5e92a067c9fe77ae4405524ea62449b6739ae9c9c23bc4f1fc972bb0f09783b5ddab3)
(k 0x225d26fa130706fca6023a4ef8ca720a2e94a612b3075569826b84d52e53a7f0b22ca159bb44d5a66f9de246859f28bae40ca339aab4a90a920dae5a946198ca9a8de508f6c176a64ff))
(b 193
(b 91
(b 111
(k 0x37be51b41cff38d2f087bb4f681844d16c7405eed706396d6a0ef6397d465c9364e91210d2d8e2ef3dd072752f0b)
(k 0xc741a5e69a8d0725e23eff41d2f4b8973dd1545d030cb014ad0b6b912b9314df))
(k 0xf691ae4a742cad3bc215ead346cdf1474ba026294654b8cb50856b95a1354bab4d73a92342c912d4b94d47b6098aed))
(k 0x272d38fa3295a9af536ce73dc8d1225198e5aa7e18886428da539523d50731d5aed43c3dd5adf)))))),
(b 181
(b 167
(b 96
(k 0x909f48d4e4c90d691bd4771ea0f6771f69243b9c29323134c6498ee45af4166160b2773d8d6a3)
(b 116
(k 0x1d46505ca56928c926519548b0a4c1e969d9334ed3952d3f7e9ac4a6729fa4701)
(k 0x1928d4398aed254a312a51acce703eae4792350e2466b1e495948b962893ae5ce59852437611e43bacc8d51b8c3e9ce3c9234aa52628ee23eb94cd234ecd6cb)))
(b 95
(k 0x1c6e5594e73c405551b8d797eaca948b2d24e73f5ea086bd38ccb1bca178c94fb1f65985523c7724c8b5e8de46b8428dea2a9c6729fa7d892af4a1234525cf051bd8a292e528cfb5290543de319)
(b 191
(k 0xa0c051928d07384c5414574fd8cb940bd7ea24be2694243e32f1146a298aed1194499232996599422858b2d47b49ca3839daf511e3296a938fa17a891f4ed485074068e508598cb591f60ae7)
(b 155
(k 0x39e029d07721ca34b8de1dc651f57a3c9f6a53d43f57a3caccc5)
(b 161
(k 0x5243a593254b31441e52b6b0ab8934a5946739f441e46518ba168aa28e02a891a6512d164362e896d14a3329428ca943ee5a7a9ceb3)
(b 173
(k 0x458723084668abd059a28cee71e4eaa11ce44accfb2343c9349d149a29be7d895af4a7414a341cc9718a4d14b312b48e93054b5ce65)
(k 0x40dce752745d1348d314f1039d4a1d3c5426489a7a9f66293a46c64b3)))))))
(b 161
(b 163
(b 180
(k 0x166590979794659bf428d8259cec7ba6c39ac2a9a765993b1b)
(k 0x22ec139d25464f71217ba5aaaa4a8ea33131578e88eb0555514f7494b396a6e277255151d3de42fd125476ae8ca720eb25554c12ce0211555465f71b))
(b 91
(k 0x2687321ca33ec5d32a322a9c34511b859e7250969dc9a70acc28f07465f691a16f7)
(b 82
(b 187
(k 0x146a73145198a7ac64b30a12ce8a628d69490f0722e50a0271a7e8799685966e7)
(k 0xa3c6521405230e76592f0b0aad5e430718252becb33dcf50839f5ee10762ae46b28d8239cf521d0728cf7328f228ccb1e4ea20e2ca8d6729))
(b 190
(k 0xaac1c22545228ea2171b2e49b06b8d937071bd823d50742c9b59859a6d1342def2911ba7a8e4da4a719e689a1e2c3214b41970aaaacb4983a331d)
(b 64
(k 0x1368dc1ca50de59c2d2f4ecf313b8ba168792d55636fb0e35195b41d134ed1641ca362cf545d4f44d3b3169d9665abee3747)
(k 0x11341c1176b83a2e92a1e9da272959446e02839362f319195612cd497ec74f70a73c8d69d97a83896a8cbd4cdfa1829346636fb))))))
(b 169
(b 111
(k 0x116691ed553047913451a8282a5a8986f9957aaac043cb8422e263c94640bdc1dd6e2aa3a709e295)
(b 155
(k 0x8cc6cfd49d390c5879824a94551e3617af72551ae3)
(b 167
(k 0xc5256ee8d12a62b2c4ad7783b8ca3272899be71a9abd)
(b 185
(k 0x3cb8c9732cb72547322424e33ddccb38c734aa341dc752ea0a6289a2f51b609ea236573c47b1cd2aa1)
(k 0x38eea8da730553412a46dde0e7e91355226143554e60e969e279b044148d2954217b2b414236aa4a60b073288db8c792858301)))))
(b 173
(b 111
(k 0x5a8ba7725c8b23cf70f7949423a89a792dc1d8f6458829ed2ee711b17d163d92e1133db8c1f25ceea305f518de3191e1c69d3c4df18c6f069329d516bd)
(b 116
(b 119
(k 0x3a8866323c46c7677224b924c6f)
(b 71
(k 0x46b9473a0eaaa4a1d5ef29036d1561718e583a4628f3b5252373c744e646899fa8da5610e45ade3e28f1b3f52b15d1f44cdf18783c8e9305)
(k 0x78a344951b0537c52d1af73845903d284ee7b9c23ca944e43a83912206a122d3b47e4a6f9ee75)))
(b 156
(k 0x47d474537c2854a4689da264a3c87760bc4328ea5094a90a927087760c744e91a2c3494e4ca50c145764a2691229a9d13af708b4e91b05328f329)
(b 126
(k 0x1ce65574c9134f1252f708d9285ad6f49077738d643ca4ca9d0b2739422e8f24793635a9439cc6498de4d91e3b8f2c1)
(k 0x91d263ae737c3c8ea3b916468da52bc42dd1635ab251a3a7282cb9cf51acf64a5be3c8292f582a9a8e9d5553ccdf305421ca6546cdf26d053dd1b07)))))
(b 165
(b 176
(b 193
(k 0x29295274754648930435916bd3dc6f1e416e9d4ac8e398ba8c87b1152560912971364596e3d946b3)
(k 0x14d51539136b5860a5d5362452d6f65a3c945ae4a9c98a34890bdca12cc12f475c92635967495bc1559))
(k 0xa3475034144ae068b9fa5192941636b31168d8225471b3cd0349d1f139a5a3e95bde0a788bbc6541394b7565fa6faf50b2727b814f91bcd6e95d242933379bdd1f829e2cb))
(b 157
(b 176
(k 0xc690c0d394a413695919fa348a1608f66fc6412b1973c1407b8cd5dfab5a4725)
(k 0x535610c18ed152971c0ccb494f144c3c65a909be0f16094b199c93b51d4947e4a14a60860d1cdfa2c652104ac768f2571bf50b))
(b 185
(b 163
(k 0x13b0f28495a0a899828db8cfd11f908bac6d254ed470899dce5fabd)
(b 167
(k 0xb7314a514781ca4df03da54e782afa4689527475236526fb2c1dd3a2a94a949c21b5294a9823a89abd)
(k 0x3cc0a51d67297a53495848d79889254971773492a3da84e14950373a3e142a33f52547c9571c14c1)))
(k 0x839d4cb4846b3044850f44dc6f142d1b284fd3851d))))))))⟩⟩,
⟨⟨(b 155
(b 169
(k 0x2771b0d74b97b2734cdb20cad0f74ad1985a7a5ecbc9784be15654cd8e25d3d595ae56c5c4de469da5e9392f59d3756d3b8da66e3)
(b 161
(k 0x38c6c5465ea3a2eb2c0d193bc97a7e9ea6b0b)
(b 185
(b 65
(k 0x41b1cd34bc9ca368f886c7dde81a5c2760627f013debaa6aea8ea5e9aa1ae313a439068684ba750d97bfc2a6ef93a7e8da469ba3e7fa5ebd)
(k 0x8d0bd74a6a790973591a41932216e93ca54749c66986149a7e7789d7f8978946342cc7348e93dcff4d4f271))
(b 97
(k 0x17a4b91f030bd41bbc2f5ce32a7e958c2aec040fabdbca024e80c2bd93a4299b9d1b36e92f7)
(b 81
(k 0x206e911f1849acbdee80ce44ba024be069995a8da7e63a2e8f9de26b1747c20c958bd94e73ddff49)
(k 0x4be1ae71c4e34ac9512f4abfd351494bbdc4ae1a38a6a309ee34cb3144832f51f3dd531ceaca4e7bcbc418e22c8fac7a4a1669))))))
(b 161
(b 65
(b 199
(k 0x20e7d5b585434f7097a3b617ca16b99de8b8a3a8cf983da4b68b1de5615a61b19)
(k 0x10d1f48d9f287a42a48fa8316d5487bcbd0774863a0ce323c814bc7b86d2cb4845da4a94be1a5d08cdb5657488ec1d2f868c2b3))
(b 105
(k 0x26a1b20e9ea1a12a3a7b92f47529749f61ee3d1e4455845d1df079a9f421c122c21b7484a8e9f609443194831e66a71)
(b 185
(k 0x1e4026da9e8ba2cd3d515f61df3d1e56d9a9c50d)
(b 85
(k 0x26b2f4fcb3184fb05b0dc550966a789c46b26c71a5e0c2a316d13b0a0e25ae9599f6226f71953d17d079a9f48f)
(k 0x5e8a4790d45d2cc1c9d24d9f6479941612486dd29a9f67d05edceda4d5073ecca20ee93ea7a297074f47920e748e286acc3b2d)))))
(b 185
(b 101
(k 0x872645d3e4511a42e8978f6e720c8f2c8aa1df1f2cd8534c3428a2d0d6da55a9a9e92a86877504f154cb09e2873e52fc29840aee34bf1a2795a6b8e32f566fb)
(b 95
(k 0x47c07a8b358aa408ba4c97b0d23414b41925a65e91a45841924bae91e4234e221cc70fc814b8625e8ba3b8f2611c6fb)
(b 107
(k 0xb2389848b12634a3487205353ec79)
(b 77
(k 0x2f4d35251f1851a91a3ca7a6124e0eba4fb0ff879c64da3e9f97a41acc2929751d2f248620b53a1c6439855342cf9a588dcbcf943e6a7d92f2b4c72f56601fa752e7197a6120d2f4d63ef7)
(k 0x1ac7b12fa49dc8121c7916b86a92878b64393a83)))))
(b 167
(b 65
(b 111
(k 0x71aead21cce49d10d8f9c697ca425e5eb49ae568f943e8349)
(b 96
(k 0x93a5295a72e31329cb5d0b03f2d9261b8863dcbca4ad200871da6523c80fcfa5b1e4371ac3d54cd42dad2b1af29796918eb2c84612f30d94835a74390bc3b0dc431063f18d531f)
(k 0x6b2523d91e418b60fb414a451b096920d2916ca99a8f20fb4154d2f26421d06a98fb8c97952a491e6395a8793a0b7394a4792a66ad3)))
(b 77
(k 0x14b41420652829d24e9a49525279089d068afb1354b91e419460fd3a4383187e22a5c3119479309f6a9)
(b 95
(k 0x86a5ec24cca421a97b09d2a94e40fa494b933491e4fb)
(b 83
(k 0x274494143150447e1a4d50d0659aba55d0f4c2986c2a94e4691e4fb10534892062ef548f27f821a654101f984690d88aa94b96749)
(k 0xf34900ef3509a1b694c8f29c862205f61f34b54d2f144c717a25f514d54743e0a994a4fb1e6922c2812344c9072747e2b8a4a5d79979f6831e55265)))))
(b 173
(b 77
(k 0xb0ba56d4f5390c72c966076829ea3b490a2a5cc24e9a609763d2c5d74aa44f6d62ea5a5497afb)
(b 71
(k 0x20e993ed3d2a45e9c638d322164ca0c81548f3610837c92b41dc617a9d38d5d25261738e720d0774d2c5490677a0ea29fe82c7c18ee71e4fb3b8f64d82661a431ac571e45ebed06b3)
(k 0x1a46182a64fb1e43caac450394c8994ae1a438c2558f259204a9)))
(b 179
(b 65
(k 0xef41a567d13977a0a74c1cff252749de9c9322e9fe95082a66c20f6e3149cfcbd27a593928566e7)
(k 0x12f5057920499584149fe7d9f2719cea9161b2a0a2926b097a49f552292f94c9f6952ac2f60a778e32cdf68f91ea1))
(k 0x3bce93ec4a9f659a521888a968d2409533d))))))),
(b 116
(b 110
(b 115
(k 0x7b9227999c430a675a7c8924cf92742c926329c2388c23e91207d15bdceb489567f)
(k 0x3e42a4893a9224f90a214f30339bd0b0746d32d524ceb0997c892c4501364ed46de27090b46c791954d4444cc1ceb3b5ee9d010d3af941ce53790710d0e489263c4fb3944453a7521cfeab))
(b 94
(b 176
(k 0xbb7bc04ab224bf1b4fb036b2d56e9132aba5a22a224f8fa2cb54c1)
(k 0x1c25dc05133a43c47674c2c7b880bc4894ad765f95655d2b74982eb3f491a669b9129597eab9aa224811b4dd1de4a202bb2fe22f9))
(b 86
(b 97
(k 0x32bc4f7234214ca8e912d51f4bf0f99bb84214d944a0e0bef90cf0732c7946cf316b8d92b7c92346e6ea390e02bb)
(k 0xbb808432143b50136acc8d305d60e95987c7983a7c36844a0aed022c55da92a3b01202f71b5763e87cc75c21075d8eb01475aa10b92c1d373ed1d51d1b74aa4bf))
(b 66
(k 0x91369d4fb17ce91448105dc055250966429021e25d8bf0120451384d54e9fcbf06d2acd5549e6709427895e5f87bc1cf1474774ea1c598865d87bc74da53d2b2ed0b3e5d68f)
(k 0x1337bbccbf216f94ed474dce90da7493e43c1c3ce467c81dece79c8d3f3e6022fa8e5f9d21ee4eaecd52cc67264445aa599ee749fe0e4b)))))
(b 126
(b 164
(k 0xc93b427ab38ebc4e11f678a228ebdcdd09988a82769ba709f609958bdce1949e5050bb829c24e9eef5106529ee13ab12953914a55a327c9ef1d425e223a7d2449d2fc8d20dc2af)
(b 204
(b 109
(k 0xf182c5cf92ac42de2f73f4dd394e10a53c4ab82a027081f49e7b2c5070a6258e6831ddee9f)
(k 0x8e9768a9d2ed3c4d51da98a2280bdce11ca749ba379011e2f737525454e9949c20a585bdce9404dd384f18d9e441cbb779d67684454b07749733ade27084ea0e5497c993ac4d4eb2f8de94a95ee87))
(b 100
(b 192
(k 0x444dd354e14ac162f78da0e7e9e4395ee599ba4cbd4106b37091b1ccab24c15637859ec774adeeaf)
(k 0x406def13654f2af0b414e94cc8c976809b246d01365e2929566ac5cfd07dba479354388f2f78d87bacd5f07))
(b 92
(k 0xbb4155f53d19354166e17a8f24388dbd4877b94b273f41caf73c5430f7a6acc99445eaf9)
(k 0xa545ddaaf0f18c9ea8e94af94dd1b11d57dee829e2749c2808e13dd4f3ac445aa52a52a7933073c4f213af757c997a9fc87)))))
(b 161
(b 109
(b 155
(k 0x53d0a7d021a7c8f8ea32b3)
(b 163
(k 0x101455052c4f711d4e8f213f2ca3cd15facc475e64793e11ebf2747944dd6a5)
(k 0x10755275070a54688c9ec8f20e3a4d1945293e4d906329023882749b1d294653697f3d049cdb1d59821a0c8f16c4f22a75a4696a66a39bd4af7)))
(b 165
(k 0x2cc3723cdd4448e93a7b982288d274c148d9260e29f23d662d9a260829e8f8eaa49f1e4e92fd06bb)
(b 186
(b 81
(k 0x13d52bdce11159381fd624fc1d1153dee4797e809a2bb3cc80a269da2ea79eef1)
(k 0x8097e68c142fde6f1384f706ea7e4e52976e90fe234a123c5f325073dce6499a21e6ef2fcc923cd13749141c74b10d1385068283fbccd1214a178a0e749ee87))
(k 0x234bb384e5304a522e85bc45d8d1789c24185b2748d23cf33868a87))))
(b 111
(b 186
(k 0x1f6f72fc1512e9b5ef1d2244f4af7a9f644847bd4f35fa5245e02e1294406de278809a4992948d274896893e3f9ee08380d14dd1cc891324dafc7f79bc43763283a0207d9cd3f271fcf25f9eae9)
(k 0x252e9444216d9689eef12ec1b5ee0b2f74ad194dde2af3841f319789ee176e11ecf11b5013dc45dc226632449ee27edd419e71d3a64af5))
(b 167
k0
(b 155
k0
(b 101
(k 0x4e9bc7f9f93e7994a5fbc47c94a43b5444dd693ba40e91fe22d53766f07304608345f64c8f2f313d0b3bd07415116a9ea13db78fe9fbcd2b4951913de20ea9f1bc8723dd31b)
(k 0x74bbc1566f27daa609e4f31013ce8a8aa0a1fdd26ea1caf))))))))⟩,
⟨(b 186
(b 173
(b 115
(k 0x27c84a8a8fa4cbd0a2cdd263fa9ca2a3e8ba769183ca7cb32fc911179d9923ca768252a0cf7)
(k 0x9d194539364b93eb3414c10a0db47141a627b85596741274a9a29d496a72a2a528881caa49d2cc6d2ac7529ca5b2a0a0ea9d2acc12ce8299145b9849933452d4ab29cbf295319b9eefb))
(b 117
(b 169
(k 0x20c9b2d49729c4d94e6553c51d56629e2f74144d92eb312e4994e2b97a1bc5725d06a5)
(k 0x13d254a53c479a22a0a9a78a7aa8a5e2328b20c9355549529daa2c244254a5da8226c97599ea9abfc3c622a986f20c7922c9b01f936129797bdc3b53252a329ca82a8a4f05))
(b 103
(k 0x7fb64265e612e3acbcbb7b9e31132449e22a8992a384ba465f090ab7f98a7ba72554d751d2f848a3b15394264efb)
(b 96
(k 0x7aaa4a7079a092a7a97a558fcd71bc9f2cd472628484e622598fcbd2adee76cbc167094e4d65e9163ca64244f52345d1f55219aa8985473d55651cf55997afb)
(k 0xb2c24f50ab4996a539664891a3148b24ecafb454176f54ad414bc3c6a2176f1505ea5ed1e1253d657f9e61769ca7c9b14f7a98aab13253acdf689414f7)))))
(b 116
(b 188
(k 0x224a515c222f52757e748809fc394f25f9225752a0c4bcbf5591280a2c28ea58487944602799ea82a4c0fd3a4c94a464a93d5112344257e74a94c697)
(k 0x9cc44ef049513472fd39998bf3ecf725d153d646f33a501))
(b 165
(b 184
(b 115
(k 0x1313e88ea727c9350c18259c0672889fe8aa4a83)
(b 97
(k 0x6f59ce48b0b32fe728329c2fca79ca562ce03570809e5665497e61917434943bc5530506558f23e94e97)
(k 0x4e54ea3a549f304849064f8abc252e28a9ca32895facc4b94e599d4ab08329d66929224996a4f98229d5741)))
(k 0xab4b96b272fc4b911959d25fbf5013bc5961212f232cc9f29cf14d4fd09380aee721569713e4d9570122cbf454bba18893a4ab07e3a956970c52ccc6bf2ee231f))
(b 123
(b 173
(k 0xe5a188324c9b07544966488da52932a72fccb3de731f020d4e4da83337281e53e831329b22c41a8236932a79cc5cfb)
(b 181
(k 0x14eff414f33dc9b264a93a4ab161799fa93a5e7b882c7cbb4dd272654ea53ec8fa4e4593220b395753749d4e7da5ebf)
(k 0xa508aa952b224bf8bbfce93cd293b4fb11752a62798265daa1c5d7e74a3f05)))
(b 95
(k 0x3ce33051fae5365294bce90e5514bf4f5198ba52ff0bf319ae9492747ea61d2fd2fcf1394ff24e5f09098ce52f4a5fa8aa0a849ee919de8f9e6939d24fd1f4bd273a6a711)
(b 193
(b 81
(k 0x3aa74e92a4fb4bc9921280b047d095bfe2e799fa7d84dc7dd23f49ca2f413ed2380acc4bd2e8b9327d917809b2a5)
(k 0x25cfd49c9d2348b8de979063bd014f87798c7ecbcfb08d3a9f671202489fa994b996b3))
(k 0x1390a537a2f11305252cd45334d94c52748d1f3a4ef3c5190b2d0c52d0665a864bce5578fa5a958ff182528de4bce53f3362e91c04fb))))))),
(b 100
(b 196
(b 158
(k 0x3fc7b24e8b1ac81a7293bf44e5525992e489bb1b)
(b 186
(k 0x1ee60aa4b30e2608d63e906629b21070f599226d0914ecd697224bb12d7ba127e9fea5)
(b 123
(k 0x256814c519444d909b549ee559b23d93905ca395c3c9ca1efd)
(b 102
(k 0x13b3748b0c19ecac9ec0d5156d233fc2637356ca59d9567ba8aa993d4a48d2944b2ae570f0a93b9125583dcace90963daa70f294e2fd)
(k 0x1768b9c4a9204d909b45d6613159ced5b45cd62e90e07d84bdc59a1e529c5fb29)))))
(b 184
(k 0x69a6d1b4949729462a8a28b29599773d18aed087a72dd4048b20d46202714ae367f91b7ab04549453750151a6609b3962820e76a2c052b504d98d9ff05)
(b 180
(k 0x272c528d0534c7bacead9b2a798282c6c34d824f68a8293d304e9374cd2447994aa665898c14a72ad7f0ab458f6cb62835aa531262cb466373b)
(k 0x53c1057ece525445039d825b2d23374974ad6b54d478dc9d57))))
(b 184
(b 82
(k 0x1092fcc52ec18a4f1ad36b30a55167a17f0562a9cf5076c3c8d26c793fd666e94a13998b75293d4f140582a3)
(b 94
(k 0xc549cff5152328cf50de359473b09ea8d112d911979eb2b0c151a7228e1e28ca9a297ed30a5514ed548a597853d8a35d1e0a78848a5d4f51d011465f4ad831b)
(k 0x237475497655c94474a3469569193675236919565185faa4cd3fd1b0517e388835486dc4536a5)))
(b 170
k0
(b 190
(b 94
(b 196
(k 0x1fea2cdd0f3147fa8a938f6e72f414af7375ce5186e879971b)
(k 0x39c798de156c543d9643a2ca315687a6cbd4acd326e69a567fb228ea322a4bf3fe7a39ca32a4c526cd382b8c1eecb53de687a8e93a6e14a1115ccb14a4b8ae87a8ea9b391943d0149e0b1b))
(k 0x1172f294bd34c8d92e5194e69c14cb04b978f325ce34bca5459b6659a6a90db5485f952f71947529d56236bf2a54a9b))
(k 0x54b14bd07795a76a326cab39c39d1a289126297a5f9761e246a5c871fd111b55644539222c5544f11e309234ff4b54b1b)))))⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker3 : (((ClosedState 279 (0x48004100010000000000000000000000000000, 0x93ffa692080000000000000000000000000000) ∧
(ClosedState 279 (0x6000410a000000000000000000000000000000, 0x80883ffa080000000000000000000000000000000) ∧
ClosedState 279 (0x2000840004102000000000000000000000000000000, 0x2493ffb080010000000000000000000000000000))) ∧
((ClosedState 279 (0x58004100000000000000000000000000000000, 0x83ffa692080002000000000000000000000000) ∧
ClosedState 279 (0x60004102000000000000000000000000000000, 0x88883ffa088000000000000000000000000000000)) ∧
(ClosedState 279 (0xc40004102000000000000000000000000000000, 0x83ffb080000000000000000000000000000000) ∧
ClosedState 279 (0x80040004302000000000000000000000000000000, 0x802aa3ffa080000000000000000000000000000000)))) ∧
(((ClosedState 279 (0x48004110020000000000000000000000000000, 0x83ffa682280000000000000000000000000000) ∧
ClosedState 279 (0x58004100000002000000000000000000000000, 0x83ffa692280000000000000000000000000000)) ∧
(ClosedState 279 (0x10040004300080000000000000000000000000000, 0x2493ffa082000000000000000000000000000000) ∧
ClosedState 279 (0x40004302000000000000000000000000000000, 0x82aa3ffa080000000000000000000000000000000))) ∧
((ClosedState 279 (0x58004300000000000000000000000000000000, 0x20083ffa082000000000000000000000000000000) ∧
ClosedState 279 (0x440004300002000000000000000000000000000, 0x93ffa082010000000000000000000000000000)) ∧
(ClosedState 279 (0x2000840004102010000000000000000000000000000, 0x2493ffa080000000000000000000000000000000) ∧
ClosedState 279 (0x80060004102000008000000000000000000000000, 0x883ffa080008000000000000000000000000000))))) :=
⟨⟨⟨(b 157
(b 117
(b 116
(b 146
(k 0x28cbe318de3ba4e86cbc063a49de5f034053748cef)
(b 174
(k 0x66d6b0e611e4a96e5e4693258bf523)
(k 0x2948d97bf4df135779f282a5a76a4a86a8e97a4e0561b9e32f19cdf49dfa9904aa0c8783a56978a3c1c4b4ea4491a1846f51cf94acbd017ea4e49d0737d432552b57ddf11)))
(b 196
(b 146
(k 0x2b4a5216498ee3f50b1651d217030fb07434bea323c3b9061474720d233c489234be3d8819651e21a81cfd0b3ed07206ad5bcde95)
(b 76
(k 0x99294838b916e160b7451cdfa872b441e163d8b695)
(k 0x28d73030ea3c9463dbb4951da8892a64a3452b2c2950e4c92b0ad0b2e47b235ce1c2ff4aa3c8880754494d72e728c7350883c151a216ed41cf2ad)))
(b 108
(b 176
(k 0x4c9946f123418c64d8e64a82c92a7526ca588a84df09b888de418e629a3409e9b1d49320dea26cf25291a26a5f2048315c8d51837a6c5724c8306f26d063397249adf230de3397249d1d2ad3)
(k 0x22e832544192a7cbfc0e7b59f46f8bbb4d3))
(b 92
(b 184
(k 0x3a9cc950a54392a3c91aff39c3c8ea419ce4d54a60bb42ca0a4694209f0d21ce71ecea4d54acb24a0e121d150d4aa6ad3)
(k 0x216ed2849526c8d48cdf3d4fb3f5031c281a3276a027eb4d050ed3a9ea7392af9))
(b 76
(b 204
(k 0x20e9148c8d42c1127d83bd4990f1319024c91a434f941d4a790ed2d8e6418ed5c9be4d85ca948328469234df83a1c112ff3f553435a6509327c827a6c5b1ec20a260e95)
(k 0x1373ca1aff3ed033d4f907d4d9224ca1a26cf26f94a4680ae4f69a6c7cb7d2b07))
(k 0x7ebb48d49cf90a588911324931ed0342d1a6fc1c0b7533f54e278f2cb1ea7e851cd4952344a92607d4c8cd8324c7b42d474720e0e81854c6e9516d0d13c306a1a64663a8752247ba991a85a8e2ed3))))))
(b 125
(b 126
(b 158
(k 0x28a0f70b68a5ea111d7ea4e83a8e80a64a7)
(k 0x11784a84232753496e4484d60e6d4cbd52f234809fa0df42c04751ee2e979d20d2a12352f2660e07f58a03371c30d36446a249bba616791174687b214e91f542589264047d1946fa153287))
(b 146
(b 102
(k 0xee3d9d30b11d9f91d3a46d56a0212b591ee16468146a68e97c3f126368a62bab487a3c1c80a3a2249c8f646bfd01689df17145449d2224e917c8d1fcf24741456e34ba49902d749e285a255b2f)
(b 108
(k 0x4ac2c1271d40d2b2f404ef049bd5d20ea79449328e81e536e920d2311141926894aa0307)
(k 0x21c9b2852f06942a8e9505f1148d3c92f1d5172350e4aa8ea909b27937235172850e1ec89069749fe8ba06852a52a080aa5067526c51dd23da2e78878a2475859fa95234f2d1)))
(b 161
(k 0x284214a18ea02548b942d5ae70b9468f6872c420e80b44ad3a87b42ca92b50a791151f4c12ca8e3c81455b011ed2f2c50aa3)
(b 171
(k 0x1165e3ea8c25e3d9a51d5188a8521c2ca89958511a5111ee3a950e7428b2849524a84e45ac1254d278a841a2878b88baa5298e90753c83b46162542566e869cea90aa3292a42a8e5e8d)
(b 176
(b 91
(k 0x1127f079188cea913cef2548528a778994747f42d459f8fd97a8c28c7995a3ad1)
(k 0x1de3a9fc4f28d2f0aa7a92a5188095ce91ecf2d10e73492a7aa12888f286854c4479425d20cd231d51151c79449bead))
(k 0x549fd2f28c79021745809fa793ab443d512ad))))))
(b 113
(b 146
(b 102
(k 0xf62dc2c779d285a7e4fa0215a8927d01204a5a3c1c213533f4f13ed454850574874a5633818b49e5371d252d147b55d094a52185cbc112a52fa562793e97a0317)
(b 108
(k 0x1ea8351c790f24a91ae927d01)
(b 132
(k 0x14b47319e418d2a5e91a4fa46809fc22e7952a027aa0c52a8e95a4e9189bba4448db4785a0212b3ca95018ba1c25244a1279529ea489424f8414851e6c30b425173f52a7b)
(k 0x4bd4a3ca6a7aa0a849fcbd4054745c41a52538294f27f1148d19d0e499ea25e5b5eaa49f))))
(b 132
(b 176
(k 0x1072f23451d424697a4b2542a72b3f962409464fa2efd48c1e6562aa0291a2ea39961463ccadf6319ec1ec9e4092a4f9462947b27cf20f24a9ecb127d1b0b)
(k 0x3dc8dce85cbd0137c20c7b1e65680c5c11ab185bb40777ea94891ce5e6faf43d81ee1b2b52e2e4c917294b118dfa20285434e92948094a748f6873d616cb))
(k 0x8797b2cbd083a257a5686d2b5012948708580af59658a64ff10b94a1a7aa6e739be8b9527f9464fa9c27cff859425684bcfefd48c8352c9f8387496d7b03)))
(b 146
(b 102
(k 0xa9c1d3740cef11d4fc5c27e0e8b9df470a2a10658b94a9909581a3295895bfc9f8b9de194571ec4751c858f6a98ca5f19e0e89)
(k 0x41a244f2f408a9463a9544a1a5ea142560e9794286ae40da6f4a90309ba9a6e9489f07194ef3f512ad051d12f583a4e979fa8587eb4448d064da8e3d93f074a9de8b97a91))
(k 0x23a97a8ce7244264de4bd4627bb451836ae4ad25606489ea0f67fb9d0d45cf5254136a33493e0aea327e16528474ce853fca33dc1cdf68a8420eef2ca5e81828dfa8926491689bebd)))))
(b 163
(b 117
(b 116
(b 196
(k 0x2327ba7616719222f78dc3cf33e50309d81b4c475da7ba6292a421f8aa25b3d615054c4593de2216c6f4b4371ccf71598eacc1dd9651a6632fd)
(k 0x4053d37cfb48d3f8d9f28cbcd3708ca66767cbf45b4acef40c223474c9667da3a2d9ee1671d20249a65fa959de1cc772743aa4c8318c951da65926888a631906999dc3cd3))
(b 196
(b 95
(k 0x11b112246f1e42345d26622a11b28ca528794b464e743e227d90f264bacb06fafa526ca321bd3a5691740cfd46e3ad31b20de8936499236fb286be8c83b974811bc7b8e93ab3)
(b 102
(k 0xfd4642c8ee21683234932f8f640b4c32512408b21dc831ec818cacc276360be5b274724c9624388c964c92c48188839c745b1664697c877e8f6ed)
(b 158
(k 0x4694a4ebb43eb2c2651ea10ee319063d94256992b3)
(k 0xed16c9d24cb709d399fe49c640c75f568b61a6ad16e524996217c8f26493142b18d9e40ee9d085bdd032da95da2331b6583abfc3b1f4d93cd4287))))
(b 180
(b 186
(k 0x1fe6c9309317c96cb284166ed407361d5113ec9549c5c28dda419367dc8c1cddaa08f27d94241839acc8332c95284eb3b08923d423e85d13c5b769ee9a89d20ca320276a325b26d670b)
(b 126
(k 0x4abbd3b3f50b07377a2e9585f1ec8323e16e7)
(k 0x9b93c952029ca227da528c9ceff10b4d9ce7ea760b6fb42cf2ed05f2563a31936256a339cefa1a160b31111985c749b4189513788a32929f70b50d474a4b6b3)))
(b 164
(k 0x91c9428e46ed2551945ccb39c819427f9666592a649ee749fb1b)
(b 184
(b 108
(k 0x1e4a13b51d3d499075448ee3191e37936072634a85192b3d3d506b3)
(b 92
(k 0x952349c9fe889f64ca32a10792294aed03abd5423ea52132314652a73b2c2668a3cb4c365ce8d93294892a24793647d205ea7d8408e52ab3)
(b 204
(k 0x11a94bb5111fa8d8b685acc4a880a651d51a323d9fa31b4c1d4f2809b28c9329489d28519265117a853a84cb14a8dbb50e133254c43fe6ed90b37a90e2dc652a6f)
(k 0x859f64c9e4465fe65bd426db2949f695))))
(k 0x4fc2831124c8f13d9b0cb43ced779fc6cfb57cad39c3fd2aaf825475418a63189e37d7d5b0b23211d8ccfe22769a61ee8cc44ff3b4256f51e49557d5a47a8a365191663a98240a62f59fb4e16f9))))))
(b 125
(b 111
(b 89
(k 0x1658bc44d33c9d52543cff0a3948fa6988cbd495235fe3ac74519a67aa4a28e364a9ff0b232878fa8d95a3c834c7ea31e652849b32f)
(b 79
(k 0x1eaa11424d84a538be6ca523d9e4e7)
(b 187
(k 0x478e474a547f4a4465294a9424d9ea3f9a41f61294a048d)
(k 0x1465f4dc3d62e63254db016d465f8787fc65b66c83cc450974cbc16d4273840bb46951884c3cdb1a52a7a89bba45f1ecdb1f4d93d4f30b))))
(b 126
(k 0x1d22e90f3d4ea79a84b70b13c8baa290e8d4a43c9ce468fa1e6735890e10f7390f21464750eaf5174da990e98da2e4ca8e2e8f679a5225eff48d176d9214a61e25ee9184812661295)
(b 102
(b 91
(k 0x1190d14bd123d9b680b4c21cf22531742c4662e2acbd12ff1214c86a4bcf3328f27b88d8fc32c2c7b26e1eed)
(k 0x1f982890ca60bb45b205110d228e5f1e4c120d323d902748891a4790be368f2991ed2ad3182408d2439da25532a1))
(k 0xd33cd2f14e4d9fe5592a449d2225a6809e415532559ce34d2f23d0916cf34a9ea1ff2f3d542b90224d295418f2949ea174951e4ff3b542224a12642328385a5ea3a55a6ad))))
(b 113
(b 126
(k 0xd18dc0646f34acef3f50b021d4a42c05a2739b7171234ee827d92a121404971b4ecef254d94c8b63d901424f74d545256170f0a59092a989020b1309031b2f6127387b42db32f)
(b 146
(k 0xe985a433746d171b47494a809fa8d843a947b27c958b9e4909b25ea027a9329d10b4a926ad12b3448136d0185a76202fb0f65291b80b462e1172046321284ad2765ea3)
(b 116
(k 0x7ea652f20281a747d37c1f71b3f4415292a4e9ea6cb44ef)
(k 0x7d9f43e9064695a7a88b9ed0b1850146cf568bfc9908d6893a2d84853b2f205fa5692f39c830b64094221506a385843a02409424ca8c8d03f4bcf250a7636ed))))
(k 0xfd8b9b6b32f473946909727e97aed097b9d123d8b31a45d254ad294811bc992e51b7da024fd2d40cd3265eaa1))))
(b 117
(b 116
(b 176
(k 0x8ea547d224888a63e8da4ca1c2da4cb30754a86f5291a59891254f919ca93dd3283)
(k 0x830fb419261012ca0c9319d33391eeff0f7588993eca9418b649c6c7da0a8e9628c91a265267f88ccdc26e434aa027ba0e22f9))
(b 164
(k 0x12b3345cc90fa3c9294aa328e94b391237d9ea8ebfc87086acdf66490e7ba021f64c9e4a99329521e53071928e859ca4a521e027f896a84f72544aacdf71b)
(b 176
(k 0x295eecb087889068d92639a349904ac65f2749ee0e64aa84b37d8254f31121c99404f74151b1114a90e4cca67e6f0574a9023687d398862f8ce07dc34de951d47941926ad)
(b 126
(k 0x11949cfd3ec3d61a7fa22809fa09986bd4fb20a7da22f73f64e8f)
(k 0x80cfcef49cf73ed1923449cf9598831064abe48d56a3606f4abe4fd3850107abe632a117e7f1102551e833aa168284ac451942cde8e82cd4a46a3c59a22649bc88ab62eff)))))
(b 125
(b 181
(k 0xa9a4e7f3e420e7c9fcf2279d49905f32d1a509228d9064c89e478de1d5293d4954751b3a5673f0f2409d24cab412a6f45dfa7aa4e7b9d2d1)
(k 0x9bc04f710d77b2cd10b18690e4492aff044bd41f5e67bca4872559650a641073cd52ff4351a40909405667a883ba4f3404252957fa028d3d458a024aa65971d))
(b 181
k0
(b 113
(b 169
(k 0x14abd28410650c06367f91a3d8e6a3a4ed12640fef7afa4e202f779a76aba6e080c6cda79a94992ac732452768b2cad)
(k 0xf74042f4d9839420daf765902142f53fcbd6895b0513a8d8875e8d142d9650a948d8f53cd391446d03faf60a3b90f012c59699))
(k 0x438e8f25eacc9d17c4c92b7d90a48a1a4e95a84a0e7f92a5297aa1))))))),
⟨(b 157
(b 167
(b 103
(b 100
(k 0x81ce51345521514eb22cff07ba5a426fa17071fe41d2b37e8a859172f)
(b 188
(k 0x15971a6c8b44c1ec6b97a8eada5645a7693051b8d2f4da569d91145bac45b1c2aa7ab4aa70b0de53936418fe3d9169383faa4bb22e72df)
(b 178
(k 0x17f3d4cc7927eff4bc04a95436bfb0ce515)
(b 154
(k 0x24f1113d71a7313345211354bca6938f707)
(k 0x37071867c8f60a6551ac7b719464583f9a32f2f53f13d81ab695a26e336d0f23226c712f899f22029b1ac8b28e469da5690837a6c6b1dcbd1fca348696eb)))))
(b 105
(b 124
(k 0x2263f9a4931947d1f297a2c9f)
(k 0x4d98c8d11f45a564d95c47c8b2357edf36c4bcbe71b3c2557e718be2fc5f3465e9312f4ad3b75a4e81a3e6d81adc68fafc5d36e4636cd1234bd85a1c195468586a9f))
(b 95
(k 0x1ec6e6f334431fce311aa34d4c70f963a0e3f9a2718bf42c51474e931e3ea72dc44dd683a160de931ac570de7b21c3f1fe5eb1097c4d0b3d8ff484bd429469f)
(b 91
(k 0xb63daaa9b27c1ee162f93ea72f46f9d69d93eb128c07f859eceb3ed4e4f88593e7958946591f609e719957e538be5e9163f9622c53ebb)
(b 87
(k 0x83a2685ac497897c7d1347471acf235da169b031348f6858b2a31136397a8e8b226cdf42d6225f1340d0742d769f)
(k 0x20d2f4f9267b2c4439261454e4b28aa6c935f4588979ecbf4d9064fcb4f234abcbb162206589c6bf0678f86f38d7e6daec7f4d9164b51d33d0b2c54e6396e20e7b1fc8b1e53e7d))))))
(b 171
(b 95
(b 188
(k 0x91a6d2f4ece936c9f17f0b33c29cce51b1c9d99e91a0e29c9b1bcc38b9c6858294debb30e5e7b)
(k 0x40cc328c3d82d8feb126cde6198e33a065e9474b115978379ecc74549b37e2e7399e819cc10f1737d62549176894683863c4d1741d4f350979cc7f3da0e819469f))
(b 103
(b 215
(k 0x21dc72342c88a16458f72f36cef0719aa2a8182cc553ea5c5c21d3610e9b1ec8322ca78ba3a0d63da4c9f22e5e28c7f8598f1f)
(k 0x852c8a3116223da06a093422ec3689c63f916a5a2b6d2ec508e245d0327e820fe715d9161368742cc727d533d))
(b 87
(k 0x45ac440d6245a2a8f88d1ecb261831cbadf1ec8aa122e63a8c45cfa81a1683a3e5e8b29f0fa1f51f164e74fa46bb)
(b 159
(k 0x11f27ccf26cc73bd030539bca99b93f0b)
(k 0x97a4c9f579ecdb31ca318ea90b14688d5493e2bd012347b27c8b152ec1ecd14d84e5be8b9ed1d31ccf5397e1ed2342c9333cc75189dac4d12fccf40d1f36c38d0e51b1d5275)))))
(b 183
(b 100
(k 0x344a1a2e97a3275beca32151347d111458b9d677a3e6fa270109b429a245c0c7799e6f868a34a91f6a225e65c75ce1df2142d2f37c8b5290b4bc853acf307)
(b 103
(k 0x652548b28c850445267120c7b189474b068aa53d809f24a9f7350da3f9521d67129d0b31cdf3c868c1ced445de2a52f459741edf207b1a9c483554954f4df3c9a25191737dde819171f)
(b 105
(k 0x1013993645bad1737d1f0e347dd6839be7d9f25897a6742cef1de4592643a8c3acdf809de83a0685b4411526459f67ca166f95ec7)
(b 109
(k 0x9b09699cca3e9ec452140de9b3c90ab114ec728c3bccb20c87538e33ad074bd1f1e526639466d)
(b 104
(k 0x1167b0b2459d41b5263f916114ef3d90e1d2612ea8442dd2719626883d9a265b08a0c04fb9a8809ee3e8d12183a166f863cd5f295)
(k 0xe311639debd1d25e91aa31e4cb30c9b0f65b90a6f8f29d9461d6fb4ed0b1f51140d1a18ef93ed3b40c88bad2ab1))))))
(b 168
k0
(b 159
(b 173
(k 0x18f1141c4458e9dc4d1f09ea34a12949f8c9458f85163299aa48d55622eb08d69a724fa328f846aeca6aaaa932e230b)
(b 176
(k 0xf71f34cbf17ad11a29f23aa3a5689a3e4cd4b47d2f8893e10e3fd1d512347927e42eb09b71aa25193ecf13e8ea3254a5e8f8f214a7f3446728e230b)
(k 0x93c7ccb13d2a97e8893b09b7593f474450b8ca3f034d521)))
(b 103
(k 0x614ef0a5cbdd676827dd7454bd0b90c1c44dde99a7a4f68b0123e97a2e85a42459454847f25e9ea429b22dd60caa91fc8522d3f030a9a2a7a99a724a9defb)
(b 95
(k 0x15139e4289a5f0713b58826e47515f9cf032269a93efb)
(b 87
(k 0x42e42ed3bc4eeaa9ec045e9624d97f03)
(k 0x11b071f41528d808fa3eca71c48b28c9f1018ba0e768b24b5f6a109f418fe4592680a2263aa68a6542c5894e3e93628c8d21d5e2a3074d47d19f03444c742d5275)))))))))
(b 154
(b 167
(b 82
(b 196
(k 0xa507f529a2378e64e95e5fa6cb722c2df3d89a2a939f285ac4c72728fa0eaa98e5897652a169f)
(b 176
(k 0x29c2de025391a4ed04bf2ccb1294273154fc2c26ca5719014f8febb29ea395f51d4f9caa65164efb)
(k 0x1be730b44523344c70a72ee028594a42d159c99618cc72549b32c4daee231f44c5d889d052748ca5455362266353962639f6e3)))
(b 117
(k 0xb68b2c46f29422d8e37906a738caf2149d1078fa5e0faf54bcde15c6344c6f03f8f9e5c69b2268397a6882554f394bcbb8f82fbed1f9387da830744c5dc05c693)
(b 132
(k 0x12b4fbacbd20c9329c1e47f4d90a5e92a1e44bceea916c7f214954992f41916a5)
(k 0x2949b2c42cd16c709f2197a57844e5e93a169f6393a5b9131d7074ecc746c0fd2783a362532d2ee2690cbd0b5890738d2f2427fa4e8a831af4c7b49146198e5905f498594f9163faed4a85))))
(b 117
(k 0x4be2609553c5da3392f429d173abd4c709553a46e3)
(b 132
(b 171
(k 0x85c944be2692a8a892a4979865e9262fcac8ba4628b370759ca8b17a0a170111b9ba2671a16223135155949422cf4951ee5ea5)
(k 0x14e85bd4a54444ae3652a169c895bbd1309f3694a54d15271262a98bec5068a5ba46779457d9453ed2b4fd2345d0b09d5e952529dea2bae4b01))
(k 0x5da7cf53e50b53cfb08b2db1c2f6026393e76a2e85a144ad3f378b345d3e5e98eff2024d9623d907282505d69da152742cfb4f8b8c7cb149d473acbd27c8f9f293a158f15))))
(b 160
(b 167
(b 102
(b 91
(k 0x4e492a42919f29ea5a9c9f69da3e5f92b3bcd38795d1d216db10fb0a3e71a96cf)
(b 109
(k 0x87bb4872a463a049b)
(k 0x2042559e439371121429711476569d8e38f88faa47f474ed83842902153b51d48e1e5714792a5291a3e51d21505294f62628f2587843d52155f45d2962244e3a6910f859de459529f)))
(b 132
(k 0x2a50e52af45494a45a5e39a4cb72cc95a1659a1e809b65795252a7c0f25d4f9522297e126bf21c80a5a792055e468a59bc7f1dc9f4853921c48ede88cbd4a9b)
(b 87
(k 0x186a51fc8b08d9591685ac43893a348ae4696e27647235622fcb143d5e93045404db2357608a71164bb529629b226859da4da1e3b57a2c59626cef83889a6c8b54ccb36e5e9f)
(k 0x11f41d0f22cc72c4bd21c43d3e4381fe1e5d47d234db6c152f5a3916469c6a593a5782da94a72a4a59c687abd2609f1f10b57a8e919398fa5e6f14189a528eb8d36bf))))
(b 187
(b 102
(b 203
(k 0x80c95174551148d0b3b4a2a2afb43c13f3f238b68789f5e84d955c703)
(b 161
(k 0x4dd14fb48d0f4ec8aa430b494f5)
(b 182
(k 0xabce50343ca741c7f34ce313e859ea879a671ba449616819f711)
(k 0x3a52543c40e4a8892a85a1e42dd2a93d431cca4a92617b034451a3f9361365733e0e69d2c2968687a222543739d11214e90e28193e36a950f33e0f21))))
(b 132
(k 0x1133d3f9d23192a4947f2555252af4af0a5a58623997e4499614b8a9aca557a4c09d378c6651555e0eeaf2354a4a90a74a6c07fa2995155493a4489b5292a74996429169f)
(b 117
(k 0x6521ce932c25516778d285ac49d2943a92a879c65290a7a9d2932bc498b68593a3e90e5ad167792aa72067d9ea47d0f234ce57838cde8d899de9b)
(k 0x23602a72f50f22c9b294899964da1442cde3f90e19c7f4bd0f4d9573bc8542c9b4bd3edb))))
(b 117
(b 109
k0
(b 191
(k 0x8fa1eef4ecfb3e5031161bd363c8ee428ea5290e5e947231477aa067c9a45497a458b616cef58868c0c09edb379a25b4d817b0177b748926d468d)
(k 0x51d2942cf5226839de85c6424c9b2b94b534db46a2701)))
(b 132
(b 159
(k 0x90af51126c9f07927c8d4d946b32dc4696e4f92a779164d8234e29b28d6759)
(b 183
(k 0x274a522cef32c83a02529de7110b52a1e9da5677a028520e7d8da3ee1e9ca221973b808519365d4448b2154b6d04b2253649a7645a56136a5224cb4fa4745)
(k 0x1dabd22c28cba46aa495274b326ca50a34494a1a881a94b328e8a24c449784d974350ca6d5491a4a96e289121de5d5290a9f)))
(b 152
(k 0x14d46c4cf540d0f42c77a160de8d1fd0f4d98605d54b1d1f43d4609b81a265d45d2b43d0b4bd3f25)
(b 162
(b 191
(k 0x931117a2f9164393ea916d2b93e6399e2250f3a443dd26d33eb28ca349b06d46a02ac9ba58a327a8d285)
(k 0x2ca8cc1ca0a5290a3e4fc04a2a5295a6687c4483a8a11b0720e95a3f112bce24f813d4a8d34d0b15))
(k 0x2150f51d2327c27d125888563a3e87c9451e0e71a028fa16639ea22d3ee9)))))))
(b 169
(b 167
(b 196
(k 0x5750b1b626c9336d5240b44cf22cc72c4bb2552d08d87a0e8d9c681a1658afc95a662728189a228a899d852d859c612ab1294b307f9da5685a7e1e7b)
(b 100
(k 0x44cd142cef095659ec3d9db071673da0e8da2676841a340b28352aa49551c3c85a72768ed879dedb)
(k 0x43c874d51318c5d36c6f13d71a1e7b2cc295b68792a4995251a0e5ec2c26dc6839b615e5f9529b1024aa8ca787b3c4091a5fa26458f6419c60a935a3495204bf44c7b879b6c7)))
(b 117
(k 0xa323429d12952bc3b4a92968a468732252b1d0a387a168992f8ecd424e7b769967c9362f4c728d1a0f93da9c9b4bd0328d120a993b1cd14be6b25)
(b 132
(b 187
(k 0xa319689a5e874d4a50a29b4ca5e94e1b5524f54a931529aa5e8a89daa5134ac9b36cca3d8a9529de9f)
(k 0x46c3d251547503da9c9b294a98a8a72a4a5929669a836d5297b02529df251da97a1f154f9741ee4a96a6a549273109ec5d3624d52899da0fab31947b43c76a4a6d404891da928d420d524da953f45))
(b 152
(k 0x89a5e7b4d42ce630b33c5282ecbd193bd0345d664aa169f03db1d625181ee173159a0612f599ba7b40c44d666ea464ee06859753f251032a53e7693665a5e63a5b1d)
(k 0x22ac744d4312753a9ef920c9b474cb143769968ec3c11b2763829cbac72db0f4c5da16b92b1df24d90f08e93a0e87a2a9f4d44c5de889168db1e26116ed27d1341c4f5db0f2f63a71a8d2f)))))
(b 181
(b 102
(k 0x43e0f1d404ff052aa53e3891d8792a1a471204892558eef38c31e821f8f643a0e2f8fe4f9c643c8b1cc8741c7f17ce354902f7)
(k 0x40a4e8fc4c246bb4db8c28e9b71a5e8aa4f0f02364ec743d4e4f986ef))
(k 0x295ee749c4c727c13e7f234af2945b4e4877bb6c279268f8ee6390ebf0ed879ea77a3e4f81c50ec727c7f34c20d1a4d92a429264093f0f41deea3)))))),
(b 152
(b 178
(b 196
(b 207
(k 0x156c53fc4f92a4091a5792ecd12e3797643afcc91319392664aa40f29b25cde3f98e6783eabcab1c4cf4facc69952629feaba925fa5a5ac9f204af3c56611a4395592a3)
(b 193
(k 0xa3244cd2a487a12969ee7fa7c28e12af)
(k 0x126af3fc3fd669f054d5e12a89d27c9092bca933454b166613ec524c66a12a889613db9c2526a35561f612a25f9f21f263afe5a30d5128d7b575fe424ff20c9b334c7ab82bd2e932ce1f37)))
(b 180
(k 0xaf4b9a62d8beb315f27aaea31fcb10a91f9469309d92eedc9afe24e94bb6ae03b8bf6195a8c4f1e5a69f)
(k 0x7f93330d57057bfe6e3fe8a94a5cde6995251d3c3b58aa28a2b4ca94c511314aa2cd45495113c8af33d2924531445fe9f0ed1fd3e549262d97e2fc2fdda469d29698254dad1111a548e260d5d46c7)))
(b 130
(b 168
(k 0x166e38c98f3328c63a328e83daccff54dc682cad2757c2a3193fd666ea6a12f09474c357cbc25d05425451f58159992969ba49a0323)
(b 184
(k 0x1273141ff054bd3eb3304b7a0a238562a89ca5ea2b74f54b4ff609da4da8c1fec12bc7d2953e5597e97)
(k 0x4f567330bf99a727a98a96a6d4512f05424c12728ca22849fe13e51d5c88bfc2733d88a12bf3152909b8893e8eb765ef3)))
(b 184
(b 146
(k 0xc70b35bd5e9f025f09a9ad681a7c87b7a8c1667b57a5207bb9cf56f40d435197f0f)
(k 0x59ccd2f1275983e9f0b7a7c379789e13eaf4b83153e4f0dd2f0b3a2a5cf73b28c28cc126cc73d82aaccdd26d3e3787b09c967739ea530f5be5f2b))
(b 124
(k 0x3fa7ca948cf900f719b5a0a49a46f944656a3)
(b 190
(b 100
(k 0x5157f3cc7955ca325d2f1463053b314f649a5235ab654897d5d362cda70f)
(k 0x13340c54881afcab4b4995ed3669b8c32de63f8d34be1e4b869aa4cd2eca54b47f2ac9709eb4d2a8294a9dafdc651a4cb3))
(b 196
(b 100
(k 0x6eca4c528c1eec5ad857acd093c5291296e8967ba22a39592915e3998a3f9ae760aa39b047f2acb3255a70f)
(k 0x10995b752d0f18497ed30dd56d3ba98f651bcc1115fa6d2a3d9a69d8a91b49133497579560bedd56c8895ed33c5470f))
(k 0xdd3cc793fc27a7f20d8a669a66092e1332934d530f)))))))
(b 117
(b 124
(b 168
(k 0x24f0b0af2cd2e27ab32552751b3c8d29c28c952ce46b599e52828d6723294954d52b33e4e8b0dd519261472342d4e4592f02aa559e3ea4eb5a169715791a5eb5a8d667b)
(b 196
(b 102
(k 0x1b506ed2ac9514a55aa412e816ea7a4a9e221d4a459c41273d7e9161c45f1edbaa88a2ced5b3cce745d2349cd624e4bd16168d)
(k 0x22c4397a499fa8590342d2e53039d2ea95bcb329838acd5f3b12a4984ace4254aa6e8fab34b98a439ec5aede1176ba2a163f50b2357a07d2952e7118d9f27))
(b 175
(b 192
(k 0x2357afd48ca32bc7b4ad4308d22cc55e8f62033950e8b3b166a18c69a95e81b3d0b)
(k 0x73ab73333cfd0cf99ade12e7b28e76819fb1742c2f516858f628c970a357d0c51af6770f13b87a8e81a32055a7b3c24dceb799ea2cee46e3))
(b 161
(k 0x38d1d2630f42c466067992d8ba16146a52cc972f61f3b03ea9d8a5e9325191a5796727)
(k 0x38e7693a94b3514458d69d9e692a16a310f919fa9584bcee2e858859ac5b2469da2ca73f64e11657294872bc6d0ca8d25c295164b9f422d2e5394649a567aa9)))))
(b 130
(b 196
(b 109
(k 0x1dce2769f223a4c52a8c4f47e3d9569711d599ee25e4e819469b)
(k 0x9b28c4d82fb8d465e8de4bc8d3b09b7992e2984ba967626e4e0bea52549b5197b11166a8926939ba4da463784dc8ca528dc64ba6673905515092126192eb349df27b))
(b 168
(k 0x12e859e66f26d272955f28c1ed1995a6682a6a0eeb393a0607159a8c8b26c6f24e46e314a9195ebd)
(k 0x50e4e71aaef31bd0313949d31524f7425e646d3340c25c9315eee3790e4dc8dc7054dc8da767f8de14b194451d7197aed)))
(b 178
(b 196
(b 76
(k 0x235ee9713725cf74521cc52f4499625ea061231b1ed2f4f12e15e97254b39b8c33c6366297b3b)
(k 0x53c1c622a291aa3334c311b5192e669873b05f39d1a9198a57c9c2354628a8d3a57f93a0687049ed6a32fa6e4b90e629ce7b))
(k 0x76a367cc5c0b6a924cf93b51193af4a78da668cd9d92226ad35198a4464e1dac50a3769973716c972ae659da9392f453d97b0f))
(b 184
(b 82
(k 0x1ea69ad6f93b439e764d9eaf357c4ee8662906699051ae8a4ba6f0f12543e6e049cec6e6f43c5f21c8b49c213752fa4ea3a988eccd277387d0b39e9ce789a67c97c38a66789367c9be8b2f)
(k 0x4bceca326d1b24e8d9e2222973c4a39d95e959372f11b8293b34d1b5149dc161e7c8975acfd2545b1db1b3e49b79898bc5115157758c4f51b2753c3c52a5598aaa95e11b5346d3339d4a82cee5e93))
(b 190
(b 94
(b 156
(k 0x95a550546c93a571112a33b4c1169565a6a76873d2531545194f54582cec8daba5499662a8ac1aea0aa95204711167d8291a4d851a54a53167af7)
(k 0x49d0f97a2ccb3e52b1ec3e516bd1bc37897aad6b2f4f5458f620b6f9d9464bc97234cb19c9b1bced8dbccd3))
(k 0x12a97af4a313c6f12e518f6254f74153d4664ef332d3713d3dd36298f65392f414a74f47b93a56136a52ad4622ced4f4a31eca732e76e3))
(b 186
(k 0x294d32329c9e298a8af75252d3743b9564452a3698a262dd06c534b4d346a8c4691125c9130d4a2bb112ec917ba8a829d265cec635e62a2f34688b27)
(b 180
(k 0x7b54caf3dd453142bdfb272f404697ee73d545fa446b6788953dd4595a8c788a2a5553314a54dd5f3b)
(k 0x16388ced7d39d5b272928955153d39ca34e63a2a7115156f51e12fd15e928af414dd8ea3296be41cf114ede63d9367c8b7a354539dfb27))))))))
(b 107
(b 196
(b 192
(b 153
(k 0xa30a93892a7b9ce9f1ee8d9ce7490f31ce92bdfa9326c3dd61b58faa79ce7b)
(k 0x1568a99a1e45a6a968af1ed9a7d1619d8a2aa495819d296a32738e9888511f47b5995f51091aa502a892a55d033de62152953de22579cec5))
(b 167
(k 0x1e478a72b322d0f32ca32955d222e94b44fb345153943d025795d88a82c511a63a1e4093e57851c3ce73d9d2dd)
(b 123
k0
(b 177
(k 0x2a331444c9374f110e6795e3fcdd2a4f151cac294818895e950937895e1ac534ec87254932bd3e3fccd2ccf6678829d259a7ca5444f10789b5262e88a8eb754671)
(k 0x151ab9c404fd54512a9c495a8902b3324116712cea2a92bc0d3499663ea36a79c6a2cd053ce738a7ea28898e1554f92671204e95192b2554539cf6dd)))))
(b 168
(k 0x49c95a1e6992679c5d5f21f0b07930e121458eb8d665e9fe62b3c0f709599ea7f9ba6295285867accaf3d4c542cbd2a64ec7)
(b 175
(b 192
(k 0x273312cc2a6869c9d21ed67510a929cf72ce8b0132caf08cd44cb40881d466229d5e2ccf780b142866b638b0c054d505514fa4add)
(k 0x3de72a8a127fc8cfd11d31e66f34ad0342c4068a9c8ff5846eabd394c6131707ba1a5680857c8dee2c28e98f43404c54ad179d80f723a8a8f09316630f))
(b 126
(k 0x36a54f33d51b59c49e1f0b2365787b39d1959d1b48c6465687a030b939e69f)
(b 119
(k 0x91a8c0f70f51b1c4e52e4d9171742c45d3e9194a7888598f0f7b851b1ccf0f62185497b013d5168789cdadba9f42e4f67)
(k 0x11a49c9cf338d171fa85a76131266230b3f52393b1c5962e91a8e79a7613536cad51216c711185ba445e8a8c966a1aa29ac064e9f))))))
(b 102
(b 167
(b 196
(b 153
(k 0xe933c25d2298a562fa3a9f21c8e9ecaf0a984a0a7398a8eb1c6091a26ac12bcc52552609a57b048116660cc53f0f)
(b 180
(k 0xadc244080a397b0ced3e9198aa997a19ac1254c50c53babd273d0e9ba827d2327314cd15e294c54f9223dd76c2968b9cc4f11ee8b0b)
(k 0x48a7d0b31c98953453a5110b3959e248aaac694a969d2793143053e468ae9aa46ada227899e4382ace5093a4c52058e8b)))
(b 180
(k 0x306171b4f47b1829e8b0b4d053650155d394467646cc12448d316169f0f691840a02e39da16c7)
(k 0x27b4f59cfd46c59e36f342c79a1614a6e9169eaa49c9170511b80922abb053e1fa81a133d42ce915260b758f27)))
(b 177
(b 119
(b 100
(k 0x48d172709ea451631dbb1706e923519daa6858d3579330f05522d22a8a6208a9115503264ff2cc1b55e98aa274b74a53c4e32f)
(k 0x33c933244bd22878da6390f4bcf62e94b23032c3cda679221bb2f3d906448792258eaf))
(b 103
(k 0x1ff3d3c4553e5232449f4142230f498f285826c453e63aa427a9f548af38c5f4447f3ccc73e4f227a934a4c73c5231ecf987a0a13eb309eb3d672f46dfe71)
(b 111
(k 0x4bcc722d0f3fd0526c552a4990a1c161e799c64d895b3cff42df22526edf51d42d053c65e7b040a54fe548a9c3d1b48d0b4a52745cf111d549e21144d3fce90dc4b6ecbce29f)
(k 0xf685be52f4450527c31df25893e7125e63aa49b))))
(b 153
(k 0x4bc9f11797a462047f2a417e5e7c9c58e45c13d4ad4f1189b51388fe88cbd3eb310f63a367c89db1c9f8b8912bc714c5253265e8d)
(b 180
(k 0x3348d888aa4cd97a2e932cc4a9d2529823689dca4a948d66c7182669a64a932144af1341ecee26896528aa549c5669f)
(b 90
(k 0x48cf91f2f309cbd63d27048b054f55e769f4dc872ae79817676a9939ea9b87ac8df2c70abcf67296a8a7a9f31704fb052240a6264a2231d1127c8d5483db1d233c45744404b948a35138a7d672f)
(k 0x7771accc745c3cd82040eeb5138ace5e76a7c8701c59f515556612f4fd45528b9267488b9c6c17a9b3451f271aae469e667))))))
(b 167
(b 82
(b 196
(k 0x9757c25452523c95e43b34cf374e710b3f986579c67e9cec509f9498e71a5679a1e2bd0fa9884ca50f09f57c2cc554d233ccd326cd64e4e36787eccd4522dceb3)
(k 0x1c6b391c14fd4ad0b07eace0a4d98273a1613f0b65c9c48827e8aaf54d66749ba6689db2d8b0f))
(b 196
(k 0x126a5334972c415d2352a12949baa2a16468c5154931fc9763888b149125d294faa422cf13598a67822e522a9ba879ac289ba951bacf39c28b153eb3)
(k 0x974fcecf32370f38c49de687a8ac701567287a7cf338d529684fc9d0f59b0448cf39ca12a2a36098cee8f39424dd334b38784393e46aa425d3eb3080aa67271b164f05)))
(k 0x1224acbc0e2bb979f253a0acd08b6389521ca50bb98b1e460e763a5ea543cdd196221ea48b053ea912363838a44dd4bc33e5e7ca1e6eca4f654a220e329144a94f9e2b3))))))⟩⟩,
⟨⟨(b 103
(b 117
(b 161
(b 181
(b 71
(k 0x85a36a34b4e713d8d92d739ef2f3149a9f60e8b20550225d5345)
(k 0x4d6329708aa30a35485ca12c210e1ab0b453847bcd70e591f454892738a23ca361dce1204a32a4e23854951485aca519c2e910b8da0ea29ef352c9436d06f31942c5))
(b 199
(b 186
(k 0x2fced467d2d46f23c9b24c1b4b6a720e919269d94e8b)
(k 0x1f685a6c7b246899fa8592d44d3b42d190fb2060e5c48189a32f7a2a1c44d66459ee71a460b2f72045ae8b2d838f785a328ba8c5ca4679a2613f969bc7d25dfabd))
(b 169
(k 0x2366f22ca94ec7d232538e2e11462291a2e8f65eaccf7)
(k 0x45cf6fd48c9dc2d0711b539fe97a1e7ba261193aa42fd43cb344e5af112e5c8d696a0ea98de39d6154ce14ed394597a628a131465538ac964e1205671d))))
(b 169
(b 155
(k 0xb30969be6e45a4e79b2ca30f75192a62a06e325c1498ea55fa93af44697aa3996598b322dbe539374ac9594671404a72ea51a7693c66231b)
(b 111
(k 0x11340a8e7aaaadc4b4813ca7aaa8b75ec0489adea98f2f7)
(b 199
(k 0x14913d7ea0ec122c25e92898f649946658f2b707955c64a74444448d28ce332c79a28936289749d2b46454c457af7)
(b 67
(k 0x44cc141c38dfa12aa7839e696cf5110a14de0e5e9c65396e20f7729cb78dc044448d2dce221c9726c931ec18aa662a2d421431b2f45de3711415534a98319)
(k 0x7fa55012dc8ca228da02e31167bb2c1ed162798a3b8dea104ac44b65c8ee8d946bd)))))
(b 185
(b 181
(b 95
(k 0x24b0a378e53c4ff3dd0ea29847942d1d0b916cc2378623b9423c879519d4414925a8ee4750542dca06d46e9)
(b 101
(k 0x10ee51dc10e5b25cb2750b2a290e9e8ee6116d728eee9)
(b 107
(k 0xbd21c8b2046b17a6928c739451ace74b84b9d4875e9641652e5394679)
(k 0x206e70bd43c15353a4793fc749ce3b946f70e3439ce4f57a518f27491a39ca340d1d42cff7083ad14c512fa4b9ca090e3baf5ee71))))
(b 116
(k 0xe50876f9d2469e67f81ba3cdf1f20a7f9ca2471f8e91b030751e48d9c8349d69a0d3055854d3c65e2673953523a09fef7)
(b 126
(k 0x1e287204953fc691ec794b447d428384a8a4e78283dddd3b7fa2c97a0a34a9a9a8e70a6827f8a2f7)
(b 156
(k 0x22cf155cfd3fd051bc2891a78946878f210f4528dfa505475651d8091d7fc7c276e543891a1e8239cc528e3b0326abba5e628f223e871bc51a09bef7)
(k 0x9720a8b4ed0b40c4d4a1235d27e9ce24e8b4e48d40c49d032ea960f6878fa85cb07384f723a2371f78a066f9c27b873bdc8b46c6f3c682ff)))))
(b 173
(b 113
(k 0xbd31a4c8109da08c660a06972348b282a2ab28d94e72a063fccb38d394b52147de287)
(b 105
(k 0x1171b2348fa228d916973041d46e1c50e46a3abd)
(b 81
(k 0x1c339059a4c446d4b5213c4c114b3a9667091f608e211b74c44c13fe9341)
(k 0x6d11185b0a2ba926f8a2b7c574450e613c425e965e8a0d163e1eea3599d521082c6cea319fe23677394c13863a1666312e8f966751b4e13067269))))
(b 181
(b 167
(k 0x28d2f2f087a5dcea29e4c50718287162dc24085066aaea9345384b3392540d68f5e8f24682db9c03661b0843d2e93451ad2ea9)
(k 0x4a9e557491ce9788fa1c87a372f45dfe858469c65e90e38a375b09cb9d2e5a9520b3394f5611c5464acbdfa2c243a562c9ce38aa47f946438972557a91d2606e1))
(k 0x1050fd5bc0c82b8ccb42c2931f4d56e9ca3a54c1c09781b05525394213543c0ca722d6e2269745c9517b1f47692ff))))))
(b 113
(b 169
(b 186
(k 0x5b0e381a76a30fcb527c93524cb2a4a704052e83205be51cf151952d11012e9962d9022028305b87a1a813fc9f51acc25d134ed0e498565580da76419da5724d468b)
(b 116
(k 0x3f5132024ba42658875c946f7097959727fc0c1c52e51906b3)
(b 179
(k 0x45a34ed1e5094b50f10996a56939bee30975062e4a9529aa32ff0ba6fa129ab2c415423c81e682a12e8a21f94621ea314c794bd02b3)
(k 0x459ee0e6580627b46ae40d8e2308ff2ea5cd1226cb43967450e32a4f238d725a843964d1658a120c8b44d6737121859fe4189d9e5da9b85adfa9d9db212069dc64f771843d032f45d2d40566a3))))
(b 157
(b 171
(k 0x23f3548d174bc1352ca1c3f146d29d89dc5d2f48e830d29291c050517a44982919ce23ebd39e6a12f819a285b9cbd9081f572311b4a90535c8f66894e4bd164399654964459a23e95218a161b55)
(b 161
(k 0x9a9170944d1729d012770d41d0b)
(b 176
(k 0x145525054d41494bcbe8eaaa6b090e9515a28494e81c642e6069995240cd13c831c0d054cd1665c3447d2e81a32aa91a5384ba548b39ca3555a321)
(k 0x2e4fd81a3e8999645cbc4862682897bc4fd5063228e0212d97bf50310f2337c2368aa0a5f0586b8d0b))))
(b 173
(b 205
(k 0x49dce7996686b2c574bd436469ba2eff10d59a4e96bb423e3f78a3287a4e60a1ae30e785a8eb590e49916116e74f84ba2cf32cced9184e9448b344cb2cde31b)
(k 0x147533ccdf39cfd1968d9670b38c23e9749d4b8392d49dc6689421ef5134596872367b91631895d153754d1b09d8d9da5e9976f47d0ef1))
(b 161
(b 205
(k 0x79a373b2e4fd3fc7b4d44350e061c2c249f275219da2d0b2168690e3ca36a725e919fe39e1e9384385a2610a6186bdc31a6a408f6519fe4593ab3)
(k 0x54d2f144a12cc20f2d5450942d027b8a2312f74b44122d651a50b08b43a16811464335))
(b 205
(k 0xb95eac24b93a78a6f2f284435ee78b2c27713789fa79c6c39e36869e690a167e887984e742dee8bbfc7f878cf425de3550879197af73087e9ee3f3fc418fe43926459453a15b7fcbd2b46e1ae3)
(k 0xe93dc1972f78a054d3fc97a0a14507554bd38e9a7fc84a997aaa8512cde285a1aa1))))))
(b 177
k0
(b 119
(b 157
(k 0x486072f272119689554299913070a15c9464892e54b8c85a1a9db2c8f823f612c92aa3245124b816d471f041965464f92f0304dcd4e320d46d154bfced)
(k 0x7b98646ff03ca5d017b89b25da23e9fe09325e36df1ec9f40cbd25542fb0ba1f6531139aa1e85bdd2244942ed))
(b 161
(k 0x889848b22443dee7291659886d85218e91251d0d4754127d1b4847b16649cb5f61197da926b50d2d4846f4351b45e229110b2d972889160837dd0566a1)
(k 0x219c265164952247922c89a924f9e6479724194e4984facca74461a5e92a222e92e4e346c88af632a12064a9c6658e255827df69cc1ce332d1117a53a22659a21570745c6542e5))))))
(b 112
(b 117
(b 91
(b 125
(k 0x137077b9e729094bdce583a1cfd3c43f6229519688b9c445424d92b1b)
(b 111
(k 0x2dbee62448f6951cd39404ed)
(k 0x89194829e292a5446542708ca5311941d12202a9509f62628726d2a7097b032dc4a4e18896e16f077d9e6146814b5da7d20a549da25e81406524a813c674aa6a51c1c7332df6f7)))
(b 111
(k 0x20289080a25ea0e780a84a70faa33de22489d45d0f5448ba3e93a14689284eaf12541127b16d3a1ed2a1da77254895191e81083a6cc61f5465ea364788db850737cf13dd2afb)
(b 116
(k 0x1073f5435092a75224158753c469244b67dc0c4153a4abdc3f5ca789da3f4df7d895b9c4abf4ed3de227d)
(b 126
(k 0x829231121c93034bd60a1d481224f788a742327541cf788a54fb)
(b 85
k0
(b 101
(k 0x80a06750a78d9fe3dab2fb3b4c90f55147d40cff3a9827692ae52067687dc0c326027da06758da5ef108cbed2a808a1c14f53247d4f4ed07ea1d0b41e8a95a6e39c7316c398b7198da4b01254eb11)
(k 0x96a03111f4f13dcc1)))))))
(b 125
(b 126
(k 0x9583ba485244b340412b077480d2434a94248bd4ed3a9ef11095ca53943d017ba340851d4f707434df50843a147523c9323616e503dc3dce7b9e68090ef1)
(b 111
(k 0x3cc04ed1da46c75093a4f50ee9ca1a76a528e873944894751a7a87accd0d43c878863db9c548862f8a294834ba50f4d8f6793ac443f62280a3676a121e5292561ef1)
(b 91
(k 0x39d1b02a5fb114a51b42dce6f82c4f3297b939224d1214792068a92aa972c1cf110e10e7e99e3a85885b9e1e58885c1ca93f49146cf2ed)
(k 0x8d9caa92447483d8fe5c9224483cba4fd3d55275888214d13392a5490f073b41ccdf1ec893a9e5ca39de2a1))))
(b 181
k0
(b 113
(b 91
(k 0x2daa441d3a769f6f71012d8f2339ca3da9c0e93c9fcb61077d9e4953d906659ce43a36d1)
(k 0x274812f41ef014e9423e902cb3fc8d97a90a5e7a9025090f65bc4508690baa120546559224a8a35e86965bec20c7b689fe3f5da216a16597ae5))
(k 0x39cfb1e4511d4bd080bb4f14085d1ed4727cdf08dd54a2b32f5033c5f630a845087e87a9b49f83a85a2229724a8fa4097ae5)))))
(b 113
(b 169
(b 186
(k 0xd6e912e53404fd24d130ed43cd680b441ad2e8782f92d66a3046a5d0132a0a2a54974853404a33a5668b)
(b 176
(k 0x62b4424ec57494d472267b28c9c87ba3a6a8c8d199bf449d2e9687b3a4975994e0f26b25c7b4b42a8f274d5cff06b58ccda30b2262c68b93a327fa42df)
(k 0x4cd271133da2e1e4a31acd18795710c8343ca92529728e16314977e97aed2628b9e608b4bc34bd89a32ff)))
(b 157
(k 0x182ff0d14ba82632c4e90345fe45a77554ba0274a1c629fe3fc484ed496aa749fed14ed2d40d2f0b)
(b 163
(k 0x1eab33b4c5234236027a8c250a1c810a9a2cfd9284ba8cfd7f843dfa977695303e3651)
(k 0x59bb50341cf33dcff07ba49be799ee7490208b2350e5e952519a30728451616b380825e170746c81034c1e16b32f5eb05))))
(b 119
(k 0x1012ccf1465292445e83e92e6b2f50311b2e946b3549ea658c540c44dd211362a1acb3da02b32f542fb083a8d2e2253b40d7a044a5e06a3344a12163e85e92e458184b9ada2a97f996e5)
(k 0x2ac3a4d28e9528ca849111674870ba50d3dd664688da0ee9454832a49529c8b131749fa3da1ab350bec2a4795e8fb2acbd22d42e50e95e81651a3a9ad62538f644858954b35088b3a552ed))))),
(b 167
(b 99
(b 154
(b 103
(k 0x11b3342bc9988c547b2fc23e992990a3d8f321054b45053a9d66793e5d8f60fecf1bd33450612fccd486aa1d499b499329)
(b 117
(k 0x94c152d344bd3fd2f2022bc832f6821f4831ec8d9493429dc65e9d689a027fa5f3b)
(b 173
(k 0xaf2f492a525797a414ed1b12d4951fa0aa624ab5759768da7745083d05de68a365da76830978fb3c7199e47ce37a9763c821976654457a99)
(k 0x3d5bab7504794a4b51fe7a9c696a22828eaaf0208a27933e8249c41346161047b33cea11b4ac7e85a8ed158d13079579663599e7b978cf2cca72dcbd1e53297))))
(b 160
(b 117
(k 0xbd21c4997b47294a317a51a528d20e94854c96028ea1f23082d242966687d04f54c6ba0fb4196a52af)
(b 103
(k 0x9eaf4af4bced4449923b293341fe52a0a3e43c845e90e8f8a9579463496628c8b1ad3f45)
(b 152
(k 0xa333cf54a4af48c94a8a67c450b)
(k 0xef4f8a2a7d463ea224a96a8e95e67c3d293d44b64699a76a9a529095e48c9f2f51f38c9193e77a3f252bdea28d9e8884fcad1352caf43ccf14b8389f44d11b5a1e5f47e8b01))))
(b 175
(b 180
(k 0x9738ea78f4ec25c67499064d94653d1c49d2f2f0fe3da42818dd518d69f)
(k 0x12f5eafd2d13c7f27c979c6db1ec27d524b97a8ea02518f64d071a4c9f6d811d26e3234a35fcec41d7a4fa5a8ea026d8a3afc7b36e3f25043b0d7a2784da42bf2647b718fe4f946a5))
(k 0x25e91afd473d55944ca30bd5f86b16d154b9468d0ff5292e6d9fc548fe51a7c528e34f4a344ca952dfe4bc7f1ed3d234a38a88a9b69911a5da3a7b28c718fe51a964311))))
(b 115
(b 117
(b 130
(k 0x3722c6b1d4851a47321c8310a3e8d66190e41a947b234992548da0e97a0693903879861f71b4852747c7b43cff48dc69b)
(b 95
(k 0x3354511f728b37d8e64e52d3d5457589cc7cc738dbe7d1452da941672f38df62274748dd729)
(k 0x166c72c49b4a426c8b24c751a485758415c67d1a475215bef520e82a1623f2575871d15f6123729d7455291a87)))
(b 111
(k 0x4bd62eb31c77a7c5290a35932216ef2153e278de6dc6cb512d249be5a99a1eceb3ee720f6fb3bcb55a4cd949fe95085265d63da468581953242c047d6f92af5)
(b 105
(b 103
(k 0x20c9b24c3d3fc9f0864c8ba1e9fe8722c0527f0fd9e6393e15c3521c9f5e8ba85)
(b 173
(k 0x20dd6bd49c8711b428e3391741e81ca7d0a228ea2e89af51ca42bfc0e2cf8893e18f2743d1b7d8d242892c1d0f4ad1f75822d7b0747dbf45)
(k 0x34af47d3fcf501a4fecf27d368596a499eadb28a9e88b214d27f877a2c9f3fcfac7)))
(k 0xdf32cff129759fe1be9b3ac33ce24386237dfe379363d93e77a94db61a140fea591858cbd2a8096a5ea1607f9dac50f2141c6524a85eced0f42a7c42a95d62c49b1629919c9322c7b25442a95becd))))
(b 111
(b 154
(b 171
(k 0x28288a2a1156e94a7b4f65eaf266f542c27d0a6898f1b)
(b 91
(k 0x97b6c552d3745f98e31d6a15539295154babc554623c83dd2d6d25e7265863db5ba5f83cac50125c4aafcc71744196ca40de995881fcbd2e25d7e106852652f2fd8f1b)
(b 83
(k 0x29d7f2d25d7d205052e282952528b240c6c13e9a4f9025490a6394aaf1457da228a86ed15959c8794e4fb20e97afe5a2e2978727b2d44e61683a0abfa6a545052e5fa169c8899ed0b2d69af5)
(k 0x3cafc9f31cb10e22bcbf154413aa5c948ee990f69785a5898e20a5446e5280a82b4a2a202832c4a722c9b7a89710baa8b8c4d8ea38f329154589f663a9aa0c5441083a7cf27198e8d91b4cc065a5d))))
(b 171
k0
(b 160
(b 91
(k 0x3bcdb2fc12d3bafd3653abc4f6c2a997eb4887d4cbf4f65a889533ed115b53d5362aa30cb3bcd1b6a029e97e28cb12fc994be5b29)
(b 83
(k 0x4ac8d110cc6b174b12a48522c445394a52a7aa7ca506b4f94e77923144a525a82afd36af)
(k 0x2bd37230af5fa8cc72c41e4a32548516a0a9f111a2a82459029491542dea147292549b5ac31d465a94e4dc8c2c54694a5e6da1663a7c63abe5a5d)))
(b 169
(b 195
(k 0x2372f10f82a5e8588d43d2f8db1c97a0e8098e5189ca5eaf879b6b512f8d8f24f529405072e8fa41d0142cdb3bc9a9f)
(b 91
(k 0x25f0b2d51340c97c54102b557a2a94cf487887ad4c742d4699a5e0aabf4050b21e77a16c757849d7ec7406375d)
(k 0x24e9f1025196b0f4550b083abd6a63a168da2a21f0544d1542d1b04aad49f9aa722c90254abeba0a94fa1640abe7a7d)))
(k 0x3749513d2fe368d2023ea5217e95264a38dcb4f5)))))
(b 171
(k 0x2f49743c9f1fc27ed26d9698fa9683a8c1c447cfe8793ea331d2f54c44c31ec04dd15c651a1c7b506467c8a2cf4952f65e85b947c8c68399e8d93d1ed112a65e63a16df)
(b 129
(k 0x24e75aa694a549f42d1b3953d28d0510b5190ebea0a94a371d)
(b 117
(b 91
(k 0x3ad0540ca30a92aa824aa9b3919e0d68b2f452cd66f8a63da5dc6236fb37ceb0a0a5e0a85b3cb6105b08442952d475d)
(k 0x4abeceb28c7b21521032a2cae348f64d6424281564695214591a47b9c8f42a51d1e92eb4a7a414c74bc87394fb3ae8a0df35d849502db3e0a859be18f2754cd412ecf82a7285c7eba7d))
(b 105
(b 207
(k 0x222eb25c4450e4bbec8522d1b56488aba6f90a68a7a3bd27438ef25d8e1063c8fc971ad3e7d)
(b 183
(k 0xa5a8c75214679f4af37c9f11f5190a5e93e8d99e8d13e729d66797b43d1352cef5063a1d67933c8b25e7a5d)
(k 0x3ecef33c8d8aa57a347d2c257ab24f5ca9a867c2e3a6fa140d6eb5b4df33d1a9e832baccf444e58ec845d)))
(k 0x5192e469749f1f4469ca8e99e3e9be1ec7d234e537e4285))))))))
(b 171
(b 111
(b 154
(b 132
(k 0x4bc4e5e9f92b4053d26d2f8ba16af2462564a9367b29cbf8bbd495a028586f20c9f97c6c17e3da248346d4e4aa5e1bc7714cf520c6b2b27b254174ea25f0b4553d45d5e4a98d2f37)
(k 0x7f45c97a4626c9731c8b254bb8989ebf46c3ee8a63a1624b0b8d90b57cb525d3f9b9eaef))
(b 169
(b 112
(k 0x234e70f6859dea33d41edb6859de9f16f979ea27a1651a6c63a1e3daa216d8f3bc390b67b56cfa22f3b6ea2a95)
(b 117
(k 0x3da5ca728c1f5164b8a3468f64ab1c9b)
(b 152
(k 0x1c439d2b979ecef2c48930c7f4ec8326ca3085cc546c709785a1e89a2e5189dc5d0f39d5b3bc9ba29ea9f)
(k 0x13377b1c9f4ed0b46d234dd0738d0f4bc07197b9cf529e16519364ad170d63d9db2f43d3ed1))))
(k 0x14e3e92abf3d48544c8ba7685a360f9a5d7d46db)))
(b 103
(b 157
(b 102
(k 0x4d92745718be3f97a4fc8c1ee7a4599288a6f17043c7e6f0b23e7cad689a16c7)
(b 117
(k 0x53974df26c4bcf69e863cdd4f352f54b40c2ec7b4394e5e86363a171f)
(b 132
(k 0xf6af4ec4593681a0e4f87b73c8cef036a35053d9de4dc5cbd09727e5e12f3d1ee6e539370b20214f653bc44c2d359b9c6df)
(k 0x1ed4e9527ce721c6f8ba1bea74bcf64d9e44ed2664a466fa068519240c5d9e9163e92a7397a09f38a1d7647cbd27cdb39e22a9))))
(b 117
(k 0x40cc70fa9e9b663c7d0b3bcd129c48dc653a062347b0e39dc8cba38d0b3452f9abec44d4e67a369797a22e5d2f497c6d132550b68a96df)
(b 132
(k 0x25f1d44d1b42d1707b91a168b889b6d3e713bc27dceb78a38b9de5d2ca7189f46c39444951ecbd97a160e311085b2a167da2495071369524acd43f92e53a2e858de61858cc697979766edf)
(k 0x47c7b2750b21427e2e3f97adf31c30d3e47c0c2a92ec44c96798edb071514ef4ed1d7d8ef23e6d8c3114ed0322ce34159ea3))))
(b 117
(k 0x9b72b3c0faa17291653a366f9ea4e9d437d9e5893a851657a841a8a8a11f1ad14e729cf59e867b8cc724cb139cb529cdf1c68fbd4fb05091a9c7b2c4df274821f66f38d1f2d4c718e71b7cfa95)
(k 0x7aaa427cbd255be7dbbc23f054e84fbed526592a42b6c27d3739d964048b40c8547ca70e74f99e7d5492ae5))))
(b 175
(b 115
(b 117
(b 165
(k 0x92bad1749c7b3e475b8cdf2ce92a463dc7c0ca8b50889b8d1b5392ac7)
(b 158
(k 0x43b0ceb31ca72d4b313b71a5e59a1e7b)
(b 130
(k 0x2848b294831bc8d2549d2647b0df759da8da3e61a4e117013ad237193a9340c81a5e8790747cdb49dc69b)
(k 0x1234a4db39449d8e75a3e81875d153b4051f1edc6873e4df02dc95d672a0e9794a7d9c647cb531c4dbac3e6ca52b7e8a08796c6722d1aeb94a3695))))
(b 152
(k 0x8d93e7aaa4cb19e619265a8f64f9329d07c954e7a2a1e3587b7aa36b3)
(b 157
(k 0x8932c18f3b73863cad0747c8f93e359cea527693c04b5a2aa4954b42153e9194a3d9512952a5a84053e8b4857a16a891edcecd)
(k 0x10e9499eeb14775a566f9525898e25adf32ca948c6380bd50f039a7485254a927cdf2cdd621f0b475ce9381f5672b404c72a44ec75eab5))))
(b 117
(b 83
(k 0x2d46b3d495226719f6df3e46f837a6ca715c6330c8357916eb39c4b92a5a916c7)
(k 0xdf9e92aa72c4990af41916758f6a30f5255be9d2d41055e27a363d8af4d9d6419165a8b57396217c3f24ac738d274f4b51ed461cf5d0106a7314edd671d44575d696ca475b752a8d))
(b 152
(k 0x28cfb96c3c3893e4281ee56a3256979d69f32c9746cda5a895beca92949726d1132cf546cfb4503da9ac751823683359b4854f96a4b9364a875a8cfb2551b46b7427e1e969ea4ca229d)
(b 132
(k 0x9707b4b5f675aaa5287b0eb95a7c99254a736d1473a74cb036bd4a3a2a665153a73c0496a8a0b52dcad0b75a370f)
(k 0x9d104951452752b13b988970f758f643d8ea3095bd51280946739315158e6e85b1ec42ced98a8c9b39e1eb5)))))
k0)))⟩,
⟨(b 117
(b 188
(b 116
(k 0x52a0d113a48b13a468c652bdd050955492e4695648962670838589c8dc2786e33a0c1bd2a8b84d3c7b81bd9a05a544f19e124b8a5444f13f6733b07d4b8de4892a4c96231d16ef)
(b 96
(k 0x1094bc50d2a97d150b405110a5809de85cdc425de938ef07d77b1c932662297b3c3dd414bc673785d2cc7d1e4951fc6c0fb116543664e3d8fb653c5669a9d20a931d952af5)
(b 104
(k 0x24c6f424629f24a9ee848792546f7a9fb39296a9a4e63a723f66e1df414d53918f27465eb112128589e88a027aaee939ae20c49906a499c3c9264a96c7f1b)
(b 94
(k 0x33c6d2f0958d8da0f8c23e8e62d9963f11c20b1ba7a5e30f2f46c679d9f26f)
(k 0x20c671bc3391a0f5289ec9922c574aa5e54922b10849bcf6989ee8d94346c7aa728ba1607d41aee364f0b2c45ea9ba3616d11859bdde0a9bdcf51fc6c7b18c506121767aa0e2246e164f93a5e9b)))))
(b 192
(b 124
(k 0x16c7b50c731dea1a2c6b0674c91652a32834bc8ca8a9ca124259e76a6e7a859bd4cf294951f62297)
(b 104
k0
(b 148
(k 0x7a92b0929535395193a4888abcacb522e3685bec2be22f7)
(k 0xc582a16888f74463607dd1d171b30c7b9792e5f1177c84f4fab312a9ca3646ccf97d9612294b34bcf74651b7da6a2bccf3160a46622f3))))
(b 184
(b 196
(k 0x7f9fb2d44467a3646d6653cf1a2adf091398889ec6cf1516120a69720c8b2c5ff3b)
(b 148
(k 0xdf092553b22c1ba8a598b37a95e4aa9c33d3b5992a97)
(k 0x93254b142c8b18ca52829da163bcb52cd3218aa098d3746d453d4f12127aa6455dff0ba79bc46d661173b2cd767a84e52b09415114ca32f3)))
(b 196
(b 181
(k 0x12f1b7baf4c74dc84a72a9ac363394186cf5454b4fde64ba167b0952ceeaaa9ee9c8c74e5e62aaf14cd3d8d9d33b)
(b 177
(k 0x3e9ed3b14f515535bd3b3798eaf0379eca553df2cf06f58849b0c37a5e76bbc6c9d8ca29e99529167485b2ac9d22c910c329a95eebd)
(k 0x13b3b4a7a6212f2d525319dbec4c88dd3dee59c2c4e50b729fe9a9d259848ac6bd0fca9a374f19e7b4edef19)))
(b 164
(k 0x266f79cbec414ff999f67b9f31950cf53f4316729f92d4e676a89ea849dea1c441164992f3b1164d92f41849774ed53505518893153c499164b89759a6aaacec9ca9e99a6aa4bddf71b)
(b 148
(k 0x1337ba6e9a96711058a549b3d8a78f7571bd4e4b52b4b97b0b0674a92b5dc6722c39d3c978494a2cca725e771b)
(k 0x9553d5325aa6a630b4d5393d537404bd2024042ccf7093d58e0f782ce46f58d7b23085cb4f7153579ea99a6e85d3cde0977facca73d58e0df393dd7b19)))))))
(b 112
(b 111
(b 124
(k 0x9396c83083939e6f54dc16d3a41abc2be128890695)
(b 81
(k 0x3ec5b1274f8fe7c828a549b1d6727b0738d9069f8de79a241372946dae77a6ee91237ba369ba2f01)
(k 0x2af1b3dc9f48d374fd451966b93e74c9d1713e939ae7b8d74249f80912af3bcf30b61fc6d3a5064d892c2d393bd293fd112ecf695)))
(b 99
(k 0x9563be484a5a639f4532f51b1f23c926993a43d612989da80829e736bc2636a70f393a0274c44809f2639faa3a76918c79397a8d9e6f7)
(b 105
(k 0x1e53274aec7531c6d24cc91f429cf7454e93c9963e839b1d5e4c90620d7a8d11b1b4fe7498e95)
(k 0x95a7c7d8fe95424bb2343e86f1ed2a369124991a53853c9d114e4f98aa02790f75895e2227b29c6f4aa44e913e3ea76499764897a0f279a7c917b884d5c911fcbd079c6cbd58982369e532cd))))
(b 162
(b 97
(b 116
(k 0x1fa5cc7232f92c50153d0b4fd370809fd064591222d8e1ac834b9631f)
(b 96
(k 0x2a418f11245661e6b38da8a9b9ac455529ba1279080a227bc7d175994ecf0b345e22222b37996253a6e02098566832249d1f4a72ae3ef5)
(b 186
(k 0xb33f83fc054e36c7cf317cc311f3792261952b10951e4915881f1fc37809e69f)
(k 0x9f3cc538be7991747d0b4fa03571fc2031f4f96219d0c538fe2253e2f94a831ea66a6e4894a24aab6289527d1722d11294c71eab130d666f))))
(b 107
(b 124
(k 0x7aa24a92f4f33e4889ea4aacc398de5e93e9d099bd622b0a8ea1a7685a56a295e7c97a97)
(b 100
(k 0x669eb1f49d5322e8fa02a998c1ae36a7a2f0b0fe7a8f24a97a45952bb)
(k 0x4bbcc18d2e9b92a7f12ccf46c45af48ca0a80a221017ca9ccd25cc622f2b3cc972364d9164e9626697a4bc7e8207f2c6367a92f1f3e4bd85aa66f)))
(b 82
(b 188
(k 0x1f49e831bc8b1067aa52578de4a5412ecf542d969f1ea669225792a232f3315451bd96b119eab98a4193a378ce458fe9ba9c444af4e94a609091d4848d6a295e7ad044459e579eac742d6697)
(k 0x14eaf9bc42cbe4dcfc9705dc56feb9a8667a52a9a7ea7a169f12959a2a62a16445154650550cc593a7ec71177aa4e8c9f288865ac431e1288a328bace52f3))
(b 77
(b 124
(k 0x4492ac527c24e5b53927458fe4facc9395e213393e446653273cd6697)
(b 100
(k 0x97678c657acd53304a505994b1b8fa2f0b25422b270a0c26fa8ac7e36bb)
(k 0x10162aee3e0ae7f5295e318224c6a994ab337a6c1666f4d86f4a91a6595248916b1059c5d0b3785799e88acc951b51522c910de8db14a98fa9caf8af2a44059ebba16b32963e97)))
(k 0x1eac74dd3f2f45d94e4b885a03453d511315531f)))))
(b 157
(b 123
(b 188
(k 0x4041fd4a63cccb155d271397b9f227739809e4528e2558da5890593a9e8b09f29e6622af942c9cc04f214e5b1bd167b063bd6229c915445395160267)
(k 0xbd4152731d2f052d8e5e4c94f153f42772d97a669fc444fcf6a78995dd4f978f731ca751d2b93a030b0de45a4e36a02404a749d321f8aba651150cff0de53916ab92a52a7c9c9f27fcbcf717))
(b 105
(k 0x14b393fc528634dd2e073539169763a544b98e8f93eaf0c12649f4b853a549922d8ef508abe65e338a2c04972ad4f27280a8a3f9065899ca58f9febd)
(b 129
(k 0xf71f07ac5e4a8fa0a979eeab03d4cf1f4a9f28bac419d2a859157ba0aaf404162674063e859f2bd)
(k 0x55955151b5451f22f50b8a9ea8884cbd5098ba027903dc5cde7c9ee53bfc6714a22af91848a9b4915794e09f85aadeacb47c8b))))
(b 167
(b 82
(b 196
(b 130
(k 0x52be47f4e44265288a3e3ea2a93992b33a4c5)
(k 0x58b2d275143fd864a93a49c9da96859fa8f9ad635999b290c33c8e648861ca4a54e98e66915425453fc58e127fa2b293651f4babc5864e88a2a7ca727faa6c5))
(b 192
(k 0xc70bfa762266a7233a0d4519e7a87aa53395994a57a5c33e2285a52579866698b5714d54e56b19620b37abce72cb)
(b 188
(k 0x66abcb3494cf314f522aa9aee2bd5d4fdea4bc444a5667a92e66996469224a94b39)
(k 0x31509454971ea9f93a62862c969f0b48c1419295f2b1fe9e808494a26f9f83fd672b0ff4bc8d0b4fd8ef9139a7a327c8cb3d42bec69733646f3))))
(b 107
(b 192
(k 0x2631b455112229abd497b14308f2a508dc2e2264a827aba45552f51e36a2a82679ea7ca5c316224e93e3f962c7)
(b 196
(k 0xcd22b3131ca5324e9504ff029c6cbd588532bcd74b9d252c2415574c6d63454a615d30c24e94567711)
(k 0x4ad254651548c3d52e262f18dbcd0110119e464fe5685a9ef913b2bd9a8c94a74825d9b6532d778098ea09ea424c52cc6392e33bd515276231f)))
(b 96
(k 0x12f0bd84a028aa22a299e2231f8dcecf51663ca3ea283d53af342cf935c915e888cbd4729cf324636531e68fa728d99c848f29ca224e89c9ac930fe3647d9e09a9d49539305eb27)
(b 110
(k 0x54a54b33d4598ba4aa2cc3244bd0bd46e764f8de1531b42cf947cbd29835a7c5f939e467)
(k 0x4ec7cbb244d72cc1eabd4e8e697a723f83d515458fa80af4a71cd27548831bc771fd66c730c444a99d9864588fa9e7f30d3a5987924cc329d2d08ac44fe9d22cb32985998f113152d93a94cd)))))
(b 107
(b 192
(k 0x4649547d17414af444c546ce942cfd151a28712bd9a638a3c6c955991b7494a09f95c6d0b254639d31162bec2a32b8da128f88fc6d4e8a98e8c863a5535455553a622f5)
(b 196
(k 0x14aaf0fa678f68dcacb331ce91863f92e45af43787e3d8e24095e95)
(b 188
(k 0x1eb4325cf91198d9ea4a97a46ca7254cd33ddd252a6097309c4a78da8e9599e6397b3b143789d34f)
(k 0x8da7cff4056f13b7ea5691a2e2770151c674ac33a5c9b8db5c7f31c9598e91a4a3f97a85a2ef914f8ba324ee36f3))))
(b 99
(k 0x60a4af54a4cf31c4192e35acc4b99ea512e3d98e5299ea7063c950644a2a8c8c1808ca4454abd)
(b 111
(k 0xf3083799aea7a8af533d1b11b3599ea292a55106358e20e3296786f4aa2c28a525298e7aa0279)
(k 0x1f648a94bd2c46d092bd5765ea0233b34a70c712993a0248a5d8207d88ac46d1c52a3ccbd25471325014a54aa9))))))))),
(b 107
(b 185
(b 160
(b 90
(k 0x3d626e34bc4258290a2665a5e854e51510f60a42a9a5e7aa5643d2189a2a73d1c979cef309caf57e77a2705)
(k 0x97c850510f74afaa99ea738bf4854f36d0f2dcaccb25a9fa9a584db53d1d4de728ac2c38d264f8bf1e57a65b7c9f8589bc9f214a32bd05a1996438b2a15152f4a34de72ef))
(b 196
(b 132
(k 0x9722c5543c9f1b50523644c9736cf29c93a87c4418c553c93a10f3c98c6d428e6af1b652b1a448e2a9ac6879fb2104bc2cc645846af46b498da11671164471ad0ebf)
(b 90
(k 0x717da22a310f5e97e3d8de43ced4f46c24d7a288ba378c6438f70905e90e71a897e126bd28c87b093e88828d45111e4d717488a1e3713)
(k 0x9344d2e5a93e3fc450907b4b55e5ea368891d031a5cb12f47ebf9d96a216af0e985c6cc56d9ce6f0da3c9964e839db65190a645193e4b96a738c61bd7eb3)))
(b 178
(b 186
(k 0xb6b504396eeea7a771f0933793ea7b6c1b7529b90f4ff2ea793f53cc31b50f2da2ad1)
(k 0x9fa1e6290f391a287b9d1f2f40df4b68a3e87a4aab97b372428793e65a3e5e847d5e6f28c931fd0f2d48727d3f2f42bed2d11b673613d42aee94e53f47e6e6d93a779967c97a1ecb527e1f11))
(b 187
(k 0x234458e6338fe38a8cf91ad2309f89b14b51395097e92a2274af49c8d14296a88abc52d253e62e919c6f5)
(b 169
(k 0x2af2346cef37ca19ea88a6e222d78dc4c4de5a599d277a4271a2a26a7490521456373b)
(b 214
(k 0xa722d1f3d9a31706f8fb7c45b5c116df45e1277a1e9f1a279a2e9ba467ca1e6d9266ba6427d3b8b9de6f9ae0bf4d9171743da2631054262e8d9ae87)
(b 97
(k 0x44d3b48ce31bc931fa88af4d70719ee0288cdc91a2e6bb9c51e268488b43cd745676779b71b28e8b9de899a28a9aef5)
(k 0x25da33bb7ac2af44c9da2687af449a2ee721e899df3727684a6a53a220e373cee0a749114eca7899de45cd136c38ec28dc4d1f2125aa260828b82a2b3b3beca87))))))))
(b 173
(b 158
(k 0x829c68b9ae60cec3ae42db32c8ba47093bc46ce6498f6b5)
(b 104
(k 0x1269b1c49f1fcd718c8b06d439ea51c24fd08dd94aa51a471d3ac90a3645845c6e0a7e91a65cec1371f8590f47dd63d946ef10e8894682996718e34b46d9b9237a89db5e3713)
(b 194
(k 0x116bd24c8728cb323e7197a879470909960a467594a9292148d167d9671d116297394151128d1d75a8eef0d771846b8e5a829eb13)
(b 203
(b 132
(k 0xeb28d173d4859771b11b499363f92e5e857a4c9b349462e85db7c873ad2328cf23b09f4b96a4d8c610b2d1b50e829125d93410b1748e7289849aee3671)
(k 0x27d114b5132269d93e51bac236db969d68ba0a8e9ea6f22e7997a9b9fa75a1e9184297d3728c43c6d05899ea8b09f519ea8ea0ab3))
(b 221
(k 0x75c2c4fd7a7a91a51c4c519eb1713968a2296946484b53067646c6c4c88bce5134253baaa3a91afa1219ca1cbd48cc147576598df46d0b28d3910f8da7246946beac67ecec8daaa9ac8e5a71)
(k 0x4f90ea32d4df17d90a5a60a0aa98bb555058bce4cb38c3468a84a3a74966828c1514b3416731b))))))
(b 191
(b 165
(k 0x12b91c4cdf22668a9e8ea7e438de6da3e73c5cd7)
(k 0x554bf2ed2d2c2b494662afa829ce237133690e1ce7b4bc4bd2643c2d055f8738de6d1150550c846d97689ad2aa88a4ad7a8298a28c44cbe45314870bf43aeec242cbf3ccef43cd736dcf11))
(b 203
(b 165
(k 0x11b42d1f3f46fa168e9f637c8b75a3713)
(b 181
(k 0x1ecbb146578f2309132d39c065969b7612851f3f4bb1891273d1565274b308987a264bcfd4e50f47e8b05)
(b 189
(k 0x1c410f8dc4e6a60a5abe94a08789a168abb284af145899b67386a226bd21cbf092af42873a854a6d)
(k 0xaf389b4bb28497977134748da8a8291b3cd7d4b505236e750849af4a3082cbe268739d7e12d87a15450c455302a4c155f09))))
(b 209
(k 0x17aa2ac27112b89abc719b6be9e67e8be5d8bd28c214da5dd15153cce282c84978554e9899654e82ae66d86dd5505959e711)
(k 0x1fabd424a339c899cef522a739b650a12176e747c5144cbd14ca190889a5b4339d3547deb61))))))
(b 119
(b 102
(b 165
(k 0x9f12b4fbad1f35c17c4d4f9267d8f31b39c22e3a4741dc838ba7d3325)
(b 173
(k 0x3451d16a6ba26993ac2845f3b5d63da2c4191b4644d20d32528d24690a25b1b4ecef414e29f)
(k 0x21f051661671d8c92e6d9de3c8a29c9648908ca661e778f62247b15d166da841329f8c8b2498f675a3a2322d3ed0322c13e891ee32994151d3ace222c935f54321)))
(b 112
(k 0x44d368120c931c4399323c93649c6c485320fe9927c85809d21fc7350af4404734c926e7202778f64d84cc4c4d9fa7790b1d9284ca74d1484ef1e636f5)
(b 116
(k 0x90a250f127013bc1128b38a7cf5284878a21134fa2c8324cd119c7f44831a2c9335d2e0ef0944ca118d1d3bc25e129f35e0299)
(k 0x7ab6ce726c7a92e4ca123d9166dacc2652e11b68a129926d1d808c2a53bc38966778689b635a05018d90a11989a3ea7a64853448bb6dea52a7ca1))))
(b 161
(b 117
(b 111
(k 0xde972d429cfa576329aa5a9eabc1ed4ee73ac102b58e88b7587ea3)
(b 103
(k 0x31a5c8322c9b24ceb28c91a3a9da5a51843a9d114b4a3a592d9a8a722ca320cba59276a78ba0daa720d5e2171d44d0943891c2521495ce7d)
(k 0x29caa870a73e837af4bb3acaf4d50a4390b54c874ed034b4bb928888d53d5152d3ad0f4960a9d)))
(b 152
(k 0x42ceb4968a9aa74c509f629a285085976229690e2bca375a945150f859d6216a326c8332d6a1027d44d3eb3)
(b 132
(k 0x112a74049b4748527c3893e42aec972047d10f8aa4a90a3a20b0f40843ad4bb476021263dc3d1d4655e9d13a205464f9365792e3e8e228c9b1ec9f25ceb1f61eb3)
(k 0x194a553c9d1348793a52a431910f62a9c2253a42875abc511848b529030910a5295e508e24094e0e27b3ad8117d671d0854390f2ec87404eb4753a4049d22444cbe419123d8fa4dc3d66b5))))
(b 173
(b 77
(b 111
(k 0x2a7753ec4b6367da16779d785475452ed05132829de8e9776d16a4c8da828b5519946da12369a289a3a828795d9d613e96dd5473d)
(k 0x89a2c75a3e4fbbcdb06d29c9926ca368851badde6d9628eb144f90546d32539c63c821d36e9264652151a0d116a7ca7414990a73c9624d90a8299672bb))
(b 71
(b 177
(k 0xdf2d4af4b43128ca711416a997a946b33a46f8fe9699651a945153a21c134c9662894a539cebb)
(b 162
(k 0x6f539a26d90a5ea1f0b132132bb2355f4ee1eb54ac9ca528889ca151128cf595a26eb)
(b 152
(k 0x1d685a4283162519373d39c46cde859d64c9ceb5)
(b 182
(k 0x10ea5584b52347b2ec345367ea16458f68799671a9d2b1a28505db8d45416567a83caed4e99)
(k 0x4ea14a5105419ce90a6416a9926d6616b0b414eb4849b2bd3a1370b37d4a1be5aa0ce720a5a82620a9d7745)))))
(b 101
(k 0x36ad4859d643afd1ae906a9291a6d88a848ba3da74990eb779d273a7a0def522c454150b1447b4ea140dec34294e4b8ee4588718c6f1757ea5)
(b 99
(k 0x84cd5054755148471d142eca352a0a4d053c4d4a5aa0a214a739c875fd540f313145667594a8290f3d06d9d8b5a290e429364f4f54663a829bf25)
(k 0x11d2cd452ec528b52ee8a82a3a211763c8821e8ba2a8da75afc84a724e5755963290842aeca5aa8bf92a3a146b3214a51445d9e84c28dd2428a7215254f49b5d84cc646f25c5f39ca33ad662d)))))
(b 185
(b 101
(k 0x29d810d443916519cebf051c94e91ee264ed173adde6db1408b055f9b63da2a2ea7422d7e5197a4f8c65a839ad4e928cef315d64ca143bd0a2e9d645837b0c8b1fd320c2468ba8724c6d1ed7ea5)
(b 117
(k 0x4ca8caa539f24dc9443c14df1bce93ac85085bd4639f9461eab589897c5d1d949ce2d47939dd6b3)
(b 111
(k 0xa32d41fd461550f1b48b38d444756a628f273c4444d6a859d68f9c6f5)
(k 0x8ea9d112f40d192955211c54e24a4c954ef41435345466db1485089c95326890e0813da64a31eb1d539b60992ac95052156a9d1325191d36c61274155869988a12a5))))
(b 191
(b 101
(k 0xf64ec4cbd3a4b106d3a62642ad4a539c39d6adb082a347d438a24c8c6369f6bf)
(b 165
(k 0x167138b98a6fa64133133462e45db65f9f2bb35d530ef8ba229ea064d9f31d)
(b 181
(k 0xb536c28dce5a9de8985ab9d135dd1428cb340c741157a5d902538c2328fa46966055b0c4d8a2d5ce990b4b9d2d415660b5409542d5ce5e9149b4e88739d76bf)
(k 0x2c3130d5454745aa3a31a0a264a726d7643afc17cef899465a9ce0e752aeca7689b608aa324c7d2f4872157f21))))
(k 0x2d626438f7053a43d57e74a147d47444d0ea5)))))))⟩⟩⟩,
⟨⟨⟨(b 157
(b 146
(b 123
(k 0x29a85bd5173bc29c871ee4e8fc04ed4d45390e2d6a9265170308b24c95484a305)
(b 96
(b 184
(k 0x29a946b3fc7b3bc1ed0a52a6ea2852965fe77a0a871137f88a819de92a0a95)
(k 0x7b05ec4d03a3a2a80a161eb133bd0b34a1228ef542cf72727c3c5133a53b94a82a6a129aaa6828415d27b3c61681844c42af53731c0d0b08b484c189a1695a6a77a0af554e8f1f))
(k 0x1fd6aa5116499034152545cef404fb12781a2f3538d0e4512a214674596a53840e6a852550e690bd899de7aa2e9f081cbcf285877c7d134a9471950b3fd0554d3520deaad)))
(b 156
(k 0x11949c7b315154141152e2593b254f662a1a82822dfe972b4c5414bd6fc4c17a43a14952950d458b703)
(b 116
(k 0x132ef3e5132a50323e4a8a2498449527fa149d8ce953498a1c4c54f925314551954d3b5328b)
(b 161
(k 0x9f2b44f91609322c8a4fc558a22d4a649e43c4ca3d851e8b0b40d353bc8a86903265821326b16d0322d4a97)
(k 0x9f1a4df22610a6935d1673a167c87ac5cf95388b8184d50b173c4953e5924a50d2541b50a4a9827b4d5053d63e97)))))
(b 169
(b 111
(b 82
(b 196
(k 0x2ec2c6b4ec990c585a76879a635a7caba52a2a5c8b0194b92240a8a6fa665887f27c9722db295)
(b 66
(k 0x11ab122c97)
(k 0x4dc1e53e4aca4244ba4692a40a0b0d3142e8e26c92a05d4f8c4452566222d3125d02829577adf421ab13d48e419a64584ad7c71204f54bd8c1ea9727cd225d321ea9f254245fe9729cbb49)))
(b 67
(b 100
(k 0x1271ac43e7689a2ea3a16ef089b7de68ba16ff05602a7624ec54349145d0f3597b2f09dbbc9187a1282a6691a166da2e7ab4c43cd61589e3f90625a260e73b978545be35d144ed5225bbe4f1b)
(b 96
(k 0xd321e389acff18c1026921aae7f96cad3d40fe362a9fe48a027aa768c95adf069ca527549227a849e8ea9204778d8c6ef)
(k 0x46ce26c932832a491254488939cc4f11b35866278b67f46932b1048b8d02468f2389eaad11b418c6a7)))
(b 97
(k 0x21c6cb1025c6d3e732b49720a8ba1a0ee61204ca2b4ef489ea2369f25cef1debd939ac488fe408d2388ca25e8d81c8109197a32df3bc453d4d649c7f1dc4b1ea48994690722289a348ef259c57a8b)
(b 77
(k 0x12797a7c974ec41a949113b939de8d13b4f91a4089f2948d9387f1b05566227948a22367720d4a791e669bd424e54ca50f404ab35cd249cab25cd7244ef468404f28325d0f3bd4abd)
(b 62
(k 0x7d948f27a906448726b9a4106bd22e022f416516796ca941c98a6b8f21c68b3bcdf34c5b80886aa50529db28d0f248c7f17c5b4598a5589e34d3e4194e4b9ea81)
(k 0x3f92d3e449a4488c6398b68d06b4f8c62d94e81))))))
(b 146
(b 105
(b 91
(k 0xcb1b455052552951443e0299a268da5e9bba443d152e9d2499569b96a91)
(k 0x33c6d02450ca5292a488fe4394e9a974bd2d438902294ba439b65e9ea9f079528ca9b849994a722e361f57a5150e7a92a69))
(b 96
(k 0x6738c8c8714d035ad2b1ed5f08d9492a8d849af4951e5633be8e1745385889d151b4a5639182948d3890329115372f4959d8953dc3ca29da5292a8d86094a4aca5de82c5cf5)
(k 0x244692648d1742066e48a55050f2f5)))
(b 116
(b 90
(k 0x1c4c52544ba0a339220a7053a4d75492a49a344692a229227692e99)
(k 0x35a44532ac1b44535a6503036cecd64ed234acdf05d39bbd134bc917b83bcda6b37d3281a5c1c4d6818ef27c339de871cc9125419c8a6fa35eea9))
(b 156
(b 90
(k 0x8740a5cc11e47b2549907954a9446cd62766b4351b254e68d)
(k 0x24ca74ec6b37c0cf1b1ed624c8234ce49c6c7b53b141330f9d9064694e818f295ab40ba4c8fc3599e360d646c6c951a4879d8a62771b484ad3fc796f830d150f1e4f697))
(b 161
(b 123
(k 0x454ba79224913dc7b22c45a6429dd296a064c893974935052135dee8d)
(b 96
(k 0x549ac8b16d371ec42dee799330d06785a062d9e63da2e28a52c9dde8709346845ceca53dc5b2a469204e214a874c854a4cef0fa229ac2af278596cbb1b)
(k 0x116a52b49129c45822de73b3dc1227d40cba45c6d528d26483)))
(k 0x951168194e8d3d4a514179851364674586f9e54e7aa0697))))))
(b 163
(b 111
(b 165
(k 0x25c95147415a66da2e9f46c8d8ba8f825e4b13949f246dae4643d91625dde2dc953146e2e69045a0b1f69a721ed133e4ef929ae99)
(b 149
(k 0x25c5312a12aff3bd3e8d9748b8ba3c9165692a17b6946e0a8d07d21672236ff44d1f42e822288d9860aa50ee4a962418f6458b69260a99)
(b 173
(k 0x232ba9eca522499415410c56d97a2746c25e52298459e4f65e9b65b09d294f27398a09945c4d7b49)
(k 0x46d132f48d94a82a520b71b308f709314274c28b89d1a4211144588da7d3a449461331254468ba4a858a34970397fa26879ee52c9))))
(b 96
(b 165
(k 0x20a9ca650346c0f6858f810aef459931742d1b40cd2ff14108592a8260a4c9292b2989a061ee0aa9a16d3)
(b 125
(k 0xf2ed34d1b2acd73a46d121329a43b4ca358da9907b4a50e49815114f26b9ee8d11a1ca5295)
(b 149
(k 0x10b3dca523e26453878f2bd2541754e5288d9647b1b63eff0a5afa164a87b82843bfd0546e2ed3)
(b 173
(k 0x125d28d29416c874588a2e8b285059468ba92a74468ba2c9e4819169c8bd414e345da68d932769c43a51a3c88b5dcef52a0a0674157a8b46c7b4e9447fa5235a3677885294593bd0e61)
(b 189
(k 0x52b8cd33fc498d382a6a529fe7b9444c8c2528da14b0334d192886b22cd3388f6ed)
(k 0x4e9db093dd1934c8b1ecc12527fa3619d131ed29769843c8ba3884e94c3f19c5d1e4951ecff288d31b4611ecc176cc4ef))))))
(b 99
(b 146
(k 0x1e4ed2f5191c50545c95095288f28b9db210878b9262eb248fa4a9585b1e49317636127135ec0424cba5aa0a4ca6ef5)
(k 0x49b24f51eca51a4511f48b094a351b265927384dd171340c45afb1b8092ae30b581916202453de363d885a1ce703399526439171b64bb43ea564c9ea6f83499c71234533b4f5459debd))
(k 0x44d4ee346cd93d43d92645b4c4687ba354e4c9a660bb411b0b41a5e359be11a8b37dc677838a0329364c9212909b2950ca2e9de4ca0685906f569ab4a5))))
(b 175
(b 91
(b 149
(k 0x8db4c8d916e33e4df4bcff21e8daa274a023e94e8f9be7c9fe73aa4ad1a699a36589be3d8b62f4853a4f92651b1ec494595a7f93b1edceb3)
(b 146
(k 0x90c3ca38a2a5cc502da9c8b8cd4e4e5ebbd1f12987a366d8a91acbd54e4ee908b8da264397a90b8d17)
(k 0x6b0ef2da370d224e92744f3141e73b35952299be8f877c6ca90314c8a638ced16bd0f66f84ebdcb38d8398ecdf14ce71ec6b314ad2ce76e3)))
(b 111
(b 85
(k 0x56ca51b22c24e6b1755301095589ce1ed454b86b56916d93bc1a723458b62b95a4f8f6f5)
(b 97
(k 0x45a82bd39c7b045af44e10f30b8d1b27c9d48e93010df8089f25c7b0d68b1dcad7b86b1edced917a939de1177d524ef8d8f61cd271ac831eda6f5)
(k 0x17b410fe4b93a4f89f37d070122c5e92e318b6449163fce74a48b4350ad9)))
(b 146
(k 0x87952749164ab6531465212b49d314ef04b9454a4c916568e3514bd4e845a658b0124e8f85292a7226a9736d1f40bd4ff)
(k 0x11909922c87809063d93b22c22d33230cc485ee49d134cb7c73902849ed2ee3314f509730a024285b4e9de9c8df314f51fc6f9269d2546d27c7190a62a124f8df4e5ea6ca2cef4c9febd))))
(b 146
k0
(b 154
(b 103
(k 0x814d4ff1664e51b44ca9535ee90a168a8a97fb65190ae94dc6779f27f96b01)
(b 97
(k 0x1028da327aacc0ba977b8ca0f54ba157a8a9824a8505ef0924a4ba16f5434e33e5194056729)
(k 0x459f277acc1228b59bdd0b2b4bd09129cba3d96aff25d21454e910a539d238d1b47dee1c43f16d8b14c47e32ef2b47b5996b01)))
(k 0x428853d53a488ba629824a83d4d22ba2c7b5988b3cc1d29722dc67f9ee92886a2c5b46d670123679a1610d488f701599fe7bbb51b2907bbfcf32ce8240859c8e020b7412cca9274f722ddaa5))))))),
(b 113
(b 175
(b 173
(b 111
(k 0x2e60ee732d1b13989af45165a94a4a91a1ea3)
(b 126
(k 0x1a2e73c47b37cf739452e3e9fa72939ca8714b83a3e6faf4f50653d8d655a365e8bb49)
(b 116
(k 0x484a31b48506393ae4df1134ba4e8b06583a3e89aca46a4e7ba4a9d)
(k 0x8b06b4a51b39ca337ca49ea949467b4b9394849d46c1d25045a4cdf1ed2e5c906468949ac9fa4e8739d254e88d9fa6528546e3))))
(b 165
(b 96
(k 0xa1c354d3dcb308ba388b4f96623ea4d54a4ce4a12ccf7071217288233ad20f7494e8531ed273951725)
(k 0x22c3398a51af4b10bd839620a4896ab073da36b328e958a4ce4933da1a7ba4e68a3e5982bccd62cb))
(b 157
(k 0x22d7b474acd12c439d2783a4a71a5cc512b73a1acb)
(b 169
(k 0x267490bd46e8f41554234b3555622f5071fae332cdf46e8f51079a26a1a4aaa32cb37bce4257077bc850f)
(k 0x4a44b88bd250f65b9cfd37cf707ed252b97a369c9396faf4293412868e9ca26929498784954973d1e42e3)))))
(b 163
(b 126
(k 0x89bec24e36358f659c3d1f45c3dd2e5896646d212f49d52c24e53d42e5c69c8b347dea1099da5dce79822c859dc7cf32cd7a8788b25c9321e3701)
(b 111
(k 0x43e7341283094949d236f504ea5e4a2ea3646c46c628b3d5460694e9128b28d7b01)
(b 116
(k 0x494f542539254f72943dca5a3a3642a4a9cc84214674b94625c65458860daf7194853d53b01)
(b 156
(k 0x90c0d13064a75ee5092a90c2525090bb497519ce4a9426498b0f1454b9462369d2e4a33284590c6d1fcb92754a4298301)
(k 0x10a97084c5cfd44d1622f013f4f344e42a298a146833f4345163da5e1e1824294a8313a429262752152a4a60a5e36ed)))))
(b 169
(b 111
(k 0x10146c46d06bd43cc53d4952c443cfe4f92e3ba8c38d46869ea4a9e64b8867b07b7a880c1c711dcf5519131c45f2257a8b)
(b 126
(k 0x236df4b98a3bb048b2c4891b4225ea6fa544a845b7d0e5e8daa523480a5a95a6687a7290a12f7)
(b 96
(k 0x451f43d4f68d8ba6fb046d1be868f67697aa52342534da8a129ca42545217690927d7af7)
(k 0x1217b942b9304a546c6094a5098a7b91aed1454847b4a50d5ca3668846d4a650f7564ca3dc3d0151b8c3694a2191662922bd))))
(b 157
(b 126
(k 0x10b2950951c09760d1d4d83a1285bd4125a3c9dce2957a8590e2f52942496a130d429bf01)
(b 161
(k 0x8ca14c14cd4529451c245050a96a8a99c3451d2e52a5a91a1a8591b21)
(b 176
(k 0xa5534c148440e524a5ea116bd84a66147a6a14a590d5422d4a718909952ea697a9491a49e034501163dd1dea97ab897a2a4e468a99fa9790a6725)
(k 0x215472952b44c22c04a384352e84a4b2b12551633477ea2610b65514c180a46e3))))
(b 193
(b 173
(k 0x3b8f67bd8e4a46a745169a2e922be91a650309ad2e5c93a48946c102fa2d7a5885f5f54d1752e25d1a8513a4f916659620d2259128b18c615e82e8c4613d546b3)
(b 165
(k 0x41c49512589eecb534588f6518fe4facc2574d839da85a360f725609be9c89cc1d0a18c431ec9d37d6697)
(k 0x25e4b0940cbd4851938c6585d3246b58883c25214e52e5ebdc27285868b19667b2251b51cb15ae0e2ccb125d2146c8585955495072ce1eed)))
(k 0x166e332cbd08dbcd9671c0432ae2554f7908ba60884985213dc5d4e9661750908b8496699c8e1aed))))))
(b 125
(b 110
(b 126
(k 0x1c6874343d90eed1acdf21ef13cc4460e799e22abd489a8a10a6b13a5d1447115c650d675949eaf7)
(k 0xf794a02889427ac1c4dcf337a4e7ea2687a0e50892b443ac44f13cbb40de9d1ae1a3d8689bc8b1ecf207b5c8e68d3c50ee32223c945214453c50e127113c4d697))
(b 114
(b 96
(k 0x25311a293a751f4c1114f12142347b8ea220f68527652789ac0fe9e7884e93a16088d2468d61449d15452e0e9199c97a4e919acf6e709a868da079934cb231553a08c3b0fd1a11a6b1ed0a87)
(b 126
(k 0x451b4f33b4f73c445c87839ee4a9e6359c62531927272c1cf73cdea78850e1b1d3950b444f13dd2b739ec359ee83832d3485438859ec8d2252b45cf1445cf01)
(b 156
(k 0x3f4893c4439e27bcad0d032c450e1952741e5301)
(k 0x12a7b2467aa22404c53d92a1ce7b224f3469ef07041a147594862a1a8d12373a2e378ca5f031379fa3390b41a8621a8521e0e7b8e841a1ca5a8a3a98284b9e02ed))))
(k 0x499062f91e4dbb4658272f765942c53d8be36873b952e8791aab0da21e8310f4da16797688591aed4acfd37c6d5491212d1b37d0f0259ddce4392a6d0957aa2596b5)))
(b 110
k0
(b 119
(b 161
(b 82
(k 0x59949ac0b3074044547572e71dc9f20e8e96650a8e8794a49b1404e1f9652e43c87a42339650650a8c79)
(b 100
(k 0x136832f46b0d65e9964d94443c6b10c4b4186e3997cfd0419550f5199689021aa4d697)
(b 163
(k 0x29e8cc84f713a90a72fd16a739725e94701028c85465aa022cd02508c70f)
(b 190
(k 0x12f5583a727aca41348a73a0e7a9cb013dc4360e52435a7682a52768080be90d869e9bd5e1689a1e29f574b549059abc860f1d)
(b 73
(k 0x394484fbaaa8eaca9aa54a4555463bab2319531d0bd838c6739ca9da3a3bc04f7)
(k 0x4daa4b52f45291280a8ce511b1d87e319ca970a25a912499425e9365c8bd2e4a3146918e8b91e54a0fb55e367ea8cb505151a6e8e57))))))
(b 157
(k 0x6734ae4a317228af53d9024f9526fa5c1befb52a024b9e2e30d66f90a90922628a54048f3c5720ce35a466327c33b7d2ebd0359ecbd839ce172e72f4df8093e78a26cb)
(b 165
(b 187
(k 0x51a4aaba8a99a72b32466fa529c86fd5c9724e36bd464868b355d1b80a16cb)
(k 0x12b86a5c895942aa7b15e0f3901be7792acc9f25cb980a163d827dcf013dd19658a348c9f42d2b0b9a3a5c9b0cb1e566519ee0f2914792a427da0648cbd11773a57254851919659c6e02f1))
(k 0xe746c46cdf948678e93abd1be52b8c146917194a17adf4b8f21671b0868daf446dc67992e21b1b455be79808628634127c5e912529647b1e441d8a810a37192e658f26f93e3dc643da5542fb))))
(b 161
(k 0x852843f50a88a2a893dc428aa459123a9ea70886a147512142a263ab92a42aa70a0cb24494220e6b3f49318c48cb2b95e952a543c7d88ea45115294209a50d05112828e9c4f67a845c44f547512b3)
(b 165
(b 111
(k 0x133494268b23882cc34f7659467b25282a3aaa882d1d1d3f4df3c64a89)
(k 0x10583ae43f91e25705254f73d87bc14495ce83a72509ee7b5cb2ca912b86a32889c220aab14782a22445038e9bf25449eebd))
(k 0x70acca50a5598da8a92a7985ca94951ee32a107b5292a718e3444cb86850a9505444295f6cb555567084fc74e14e44d4ac7d1c4a12ad7ae5)))))))⟩,
⟨(b 161
(b 167
(b 180
(b 100
(k 0x4347922c6b116bd56c2d57b0b091868f25e916d3)
(k 0xe753a14af2f44b1666997a25a3cb121647a76b51095293a0a791a1505868a723d5e7b0f1ad838b4d8a858f15ea22738cb1ec1b57a658cf0b11c23b4d5e93))
(b 178
(k 0x49a9e40a9a5a94b2344d0d344bd18a889ea5eccc8898a17e57c36728aa662fc2b7359fa96ab9668f1fccb27cd17a97b1d)
(b 190
(k 0x10d23c4861aa51c4d32d53902be128f29572bf51c8a916869965aa76db0f58aa5e52a127193e29c9f13d6f4fcb92052f23d5e2769ec855536d6f39c6dc561a7b)
(k 0x2fcb94cc6729e999ecb12d45297f074ec273354be1a589eaa395e5e85ec74bf51caf9d89d5847962c8f27ccb0f953e6a9da5f0d3d4f713))))
(b 187
(b 179
(b 87
(k 0x16a9ec84f52fcaf2425fa1ea741c2fd4e5893a57b2442e429ca12d9)
(k 0x2d317479729da0a552349d1143c53a48a0ec121e5a97e409160faaf174a92348147acc23c8184ad29ca4210b439647d32cb323d7ea5))
(b 165
(k 0x2d44d22cd32e42cd72ada260c13d8b77f2f4830bfbf982ab97b4f859a68f)
(k 0x5390715294e341ccb34c216768588f598ea5c820e16db0936d9eca72c62aaf414c110fb09b21164b24c81244af68853e2aaba669bc2d6a829a6bd05497d07688e2479b2c5)))
(b 152
(b 183
(k 0x126713156d5649f4450901450b4d4ee02acc3531098c2d234453a99a1e65a5ee70a7c8d3e8995249bd423c9f8b8ba588d66590b23d3b37837c2d26af)
(k 0x22eaf13b91c3d374bd3544d1142c1ed3a4991643973090bf9ca5a52acaa6a222af2d52ccb43cd32fd099189cacd2d424bf9789fc8d3940d134bc1ee97099aa170d))
(b 117
(k 0xf2a7276269065cabca525a9db9c39d3b8ba2297a26b7c14f50f18b95e68a5a9785f24cb14d410b35719e287a9d2f8982fac54f2bce70f65793a8303c47bbf9be7e87a9e770d)
(b 132
(k 0x1394b40e780ced099a983214442bcbd9dc3c44e0285a1f052764e93e10f5e9ac8b4495e15f394ecb7588469bc833dc54246769ca420bd4e8f2909073b80841a7cb356e1f0d)
(k 0x17b01454a5101359163da730d41457a0a9689dd6e1b0f0a545531414f13d57221ebd4d5053d50d859150cb3da421761f0d4c50539e76b5))))))
(b 163
(b 156
(b 167
(k 0xb1258869e4af44d2659a2243cac2bd0a0e299438bf21d1eb90f286a0a0e33b5e9a260a2c86a0a89926222c513c873f810d4e49abcc53888730c9d0ca3ca4c8b2c5967b)
(k 0xcb29665ced3d3050f4142ad26a583db2d2f8498282c34d10a75c8b94eca54398225660a64d1258b29832b3454b4996e29d2912c812953d414b712929756b2a0a2949323d05a5c34f713))
(b 126
(b 201
(b 179
(k 0x27677a7cdb2d4d92dc8122c8d2fc2d4bf20509214fa32a94126af21c792c4fa991117b96eb0a025f8f72148d45d5eab)
(k 0x15626a9924ce25bc04d94744ee3e0f27d0e29f24e5287aa68595613eef47c8b5e8589bcbd27d0b41419cd685a4d5ef7))
(b 181
(k 0x8352c346b2c499404bd212b739c918a5c855b54e3e5ea168785fa94932d4a5ca67e14b4b56cb597bdc4c91a5e926459ea4bdceab)
(b 196
(k 0xbf5ad4b0439c4fe37906b91ee43ad61ad6b2be1a6c9ce7b0b0bee266c8d66d884abc8b365211b6849ac5f869cf3b)
(k 0x1135eaacdb16c27d0e21eb527d6b52e1a7a9ce7b1ac27e1a26ab589a527c86f2f4ab234a521e3eef))))
(b 116
(b 181
(k 0x2269911689aac89b449ea567b956ef09d95a12a29ee4addeb5)
(k 0x2434f23dee242f75acacd11517b81ce56f79095e6ccec10138b44b59d89d9e4b50fe3cc2cd110c9da2dee0da86c8481224b7082cee5694a3f01365df39))
(k 0x539ec99224832349f0b9469f23fa3c256f77383ca3c8316c9d869eab5062b64c96da1236cb1294b52749f2bdee6897f2f))))
(b 159
(b 181
(b 112
(k 0x80d14b34a4f520e77a1e85b2c097574cd0f95a9616f134c52b43ddebd)
(b 126
(k 0x4aa7ca50594f926253394352af72dc7b825ac44bd1f5c9ed2a879064695249b6c5852f2ccb186a628091a44afc56d162c50d1a49f4152a4696e22695435374c50736d26ab)
(k 0xa55593ed324c55af416ebd435570520cb309f5991e559a277a0a4184892b1324c8f5e9fc0895ebbc0b6bd20cfa348b2f747845a0abd24d56a9086a3dde689128096e5f90124c952dd568d)))
(b 91
(k 0x4363a83a066da0ad9304fb2acbf16e829b28e92a79a3e59a2a1df5186a06474bf24cd11598697ab583cc45e894cc4a929d4d515de6da1a6097e277134155701)
(b 111
(b 100
(k 0x5352934d394344bc955ea1a948f67acc42d5053d52938c0489a6a5aab297843ce2cb94a0ad9)
(k 0x1b225a3cb51ee86a943f9528296aa712f2b8d6398de4587b9632f3d8f736c8b3bcfe04f5c9ecbf1a59695))
(b 126
(k 0x202791569321cb51a41ef298095664a1aa506f5884a5623d1e50d3d926951ea277011013c9ea869edee6c8794356a253012550d3651d0f7434f294cc5de9f)
(b 146
(k 0x13e98b05074049a9de98a2a83a1e86aa498c14bf07a9c54e5c9224392a529825497a07125af4933647b4c53f13)
(k 0x21b050f79ac4d092acc12a4778f72a4ab144b722c7920e22ad66aa3845cac7942c4bcf285ad40e7135a98282bbd3ebd))))))
(b 167
(b 116
(k 0x54cd49f1669ca3a588a927d0f24cb19da151109d85a5687916162cb43e7606d9aa76cb77a64272a936a0288a3c21e5f85a0e43d394465691a5eb5)
(b 126
(b 95
(k 0x43ae46f24c58a7c69139899f2918b386a1682a3a44d1f88a1e7b)
(k 0x13265444b102c4de3fae5324993a4fca50f0888ca7b4e90a548fa5988fb6cb143d3225eb143d3f0d1015c926549621634d4f9b6f5))
(b 146
(k 0x87a9c226a724d0f9aab288be4226e35396614d80a3aa72cd1e97894ce53e879c443888a4d1e2953ea9)
(k 0x44c9f2d43157213f3d86a0a5a84cd727b94cbc1749923cfe5ac442229395ab691a969d8369c47f244952c4a52a572256f5414629c49521c6292a3289e439fcf6e3))))
(b 175
(k 0x8099529234405c70d12b479c6f510f23d6643e229eaaaa694a8ec2458a5e2d972474b983887cc622b50f6838872548b234936591e294954a4f54351d235c6bf)
(b 179
(b 111
(k 0x2c4588f7092946f1598794a4c9969c9621174a562cb234f923cf6ef2229793e9cb6c4a94e47afc406223e91a6593a4f8e613b113d97ab5)
(b 91
(k 0x87cc465254bf09f2f5de2f8f65fa14db)
(k 0x4d532b92b24297f134451d047be4ca1ecb91bca743dde4fb4cdb2d5070b5288ca8893a4aaf41bc29145114c93e36d39194bf4a8849ed015849f4744a53e4ace50acb)))
(k 0x46c04db))))))),
(b 159
(b 154
(b 107
(b 165
(k 0x1a31944ceb3dd1108abde227d9fa85a82611f68f9ef4f)
(b 173
(k 0xde352d43dc7e4583deca3cc7d3e2771f3dcde5ac6c25b14595264f8de1debdc7c44e229ea8ea1a7e9bd95074591f44d1abd)
(b 181
(k 0x18a5f30a4b131155e88fa5f1bb292af708dbecbdb2aa319)
(k 0x9ec4d073dd1b49427abf8d89ec4d1f594f75ea4b0911a38d2f5fa0ab2942a08ef14a45a7abf3de3627b0747c6f282eb3ed2d0fd3791a85a0ad13dd7b19))))
(b 167
(k 0x9f80acca504bbd56652974a92f4548589c522a29024d97e49a22529ea2fcf54452abb0952c4f61e471598914054a5e952c5)
(b 132
(k 0x3f65296a2a8fb05053d5112127ac942cca162bb42ce5a4a94a17e952f51b190b34f94a4d9425e98b01)
(k 0xc14fa92bd2cc953b4c54951944413e712349b316028cc7c3891a76a229ea4a8c98293942b514a22c4d4aa0224c9b255765e84dc04ed284952f51abf))))
(b 160
(b 181
(b 107
(b 173
(k 0x77cad334e52d36d37028cff13859a67781fe17132d5054383cc4d161df1929d1b45)
(k 0x89c250b4dc34cd2828a2c4d4b073ccdb0a4aa6569c869a1c8b25666585154cd5b97bdc8d2261454ccbb134158a778add152b54d371aca2c2c8fbbecb19))
(k 0x2f4a34698b132d428e3a5f94ab6a842a31d8998a6d952a29de65a0a951462482858aa32ecb5a2828d428d5fc0425ec544d4b519665d9965f96af7))
(b 91
(b 173
(k 0x4fa1cbfa296a62a9a948a3d150f51c4c27e761071f43da6db13989a1ebea820e25f9834d5963e505053163213e712fca130652ef)
(k 0x2d434d466d9de5aa82c14e4bf2ac30546779566d92a1df152ad61314a714691388459569db44b542cd33bc1235731702529f6b48fb316a214695214abb0c754230ca513b97a8c912d57f19))
(b 100
(b 107
(k 0x8ca2c871c4d313d84895b450b3be328ed044ae7a44d1d305a67bbd49da0a89a2a9eaae99a5a2334550495c14fb9c99614589cad2d36da701)
(b 167
(k 0x1224d2cc28e3a409ea95404252bd454e2979eabb294c5)
(k 0x27a7d946a088b34cef2ee5220f3d4748b7ab0496916859a6778252ef38b04a11de6094282a5e65a54f58e83fa8d8b190a36089a598e2369de4e4c11395e9a2715d98b01)))
(b 208
(k 0x42bdcc5304202d149a94b32025fa9c7a90eab1820a14a9833d2e85097e95304698e8a2bdca12768ea268b3bd8a1530147556a3)
(k 0x873d51d16a51956799ea958bb1a4f54251541d0f474ab7b858946952a477b163359)))))
(b 148
(b 107
(b 181
(k 0x2167f51a7307155469ce79a26629eb251039382cd2d132a68b01046a6da225e6125e8b1ed4b938a5d14bd3d4c58e880cdd1b294c53ce2719)
(b 173
(k 0x79a2a7c8d08d4597e2769f899a2fb07b4d9524699605951d853d4ad192f62735)
(k 0x8eafd3504fa863b033cc4d49f3897e85917091ec2848d39e7a41c8d2fd358ca363d88b234bf4d51b1ee26fb1f62333d9a8f64963af5)))
(b 117
(k 0x28c5d29d1d11396a02a52840af3d8982b87b1d4d9969508995d011a5365296abb0951128ea17112ecfb92896c1d113cd0f42dda2068908b5ea84b5344718c84ed468b1bcb32ee028d)
(b 132
(k 0x1ea4aa2650c9423536899f63d8e25ac647d94683a3a4f90b7a976c10c589a0e73a127a823a892358aa726c85304bb85bb48594a53835a7d764593701)
(k 0x14276a028cd14794b4c12cc7dc3c445da4692a80a2d091074a8a625f19459664451329d0742dda60c748d88ec65012ec4f936c1819da46c892854e3b4a3214a7234653048926d66b5))))
(b 112
(k 0x2ea7ca31e40ba714facc754d41ee9f3b47b21ce24da4a60aed11087888f6979361fc794faac0e2a72ce0288a5e68a4a5f9368e8b3608539a25fa3a551bd42202a91c5568d)
(b 178
(b 100
(k 0x1116dd153d182d10d15d91a4aa7a344a3609c42452a0e2911e57660a5af71073f8a2c04f54451b2a9618789ec4cf2779961aca31e4bd46e5eab)
(b 82
(k 0x28a6d9fc5194e5094a6297682b44cb0a3a8da665aaf0f1825d966284955fa1221e37cdce75598a146e70915d9465592e43d85ef2f)
(k 0x5faecc50769157662889a1cbd43d573515289868a5e871bd56659db11087519de14e608e3456882e984871c5565989521c972f4a32cd7e8d)))
(b 100
(b 196
(k 0x4ab6c59424d1304105a8b054671122519822c894aecb338a36f728444d8ac69ee2862a3887e9a289c66a217b41314792567aab)
(k 0x515033bc415de8d94668c9d4f12a55a0a509ee2ac95464f72867a8882c8e2a346ddb0f))
(k 0x711118ea8c295425dafd0905fa354252b44294f65197ef71a6117412fd1a849ee9a88abdc8d39e22ab)))))))
(b 167
(b 160
(k 0x8560af4c50b55e95e6290b4ed470f27642976b110f4f898c3d333151d85b6c12d5ea3a7d4eafc4e90e2e9ce4598a22c9f42c7f43d46a5)
(k 0x28e3a9108146d3e51a5ab32fc4f8fa9697ea517e7397a4f94abb07b4f94a329261ec9f2945d47522c504eabd665e98210b2f38d628385da6c93244bd5f92d07b7193e9eabc9390ac52ed4adf))
(b 175
(b 123
(k 0x12f4c52743c3d93eef09f98a3a4f4a128ca727c9d20e02d1)
(k 0xd13d4eb2d4e709a8e826a7d6a8490a7788d5f94a4eabc28a4d4697e294551a70f2c4bf22dd6a3080af5a287828a748d519de3d94a73b04389be202a92757a8897e53888badce1a2eb2fdeabb))
(b 117
k0
(b 123
(b 187
(k 0x92b44a32cc0daa792838acd465e94ad7214214fa5994a508e2089a5a953b28442e1e715194eeb)
(k 0x28eeb48d0b0fb4fbbd3144411144d1dd61f73b116eb879bed107d6d8f65994a28dae91ab24289ec05bf25))
(b 119
(k 0x2169d51b44f52ec3d50168a0edf08d5196a879ce52bacfb0ba0f6a1245465984fc6c9b2d44053a4891a59a8cbd6b8692d4f527c28952508ea429165291a48a8dd71d)
(k 0x37c1c4518e838c8c85236023e56214ed73ace744ad4a51ec475ae87a16889f66f9a6468f6d1)))))))⟩⟩,
⟨⟨(b 116
(b 97
(b 173
(b 154
(k 0xaba3f1b3cc46cbe4553b47d2332a2623d3b19c9744c5f60d8451e269ba4628f13494f348e7647505444c18fc6455cc6478de438ee1d89649842ced134151b45cac72a4a60a3e88a5a1574947e0b07)
(b 90
(k 0x13a452eca28920aa11d408b2b4ecbe3a88d1d50573aac234ea28ee323539829c44968e9390638b0a236e395a0a1578da7637a747121dce234e3244e539e0e65)
(k 0x939c679c1d191c73b08633cad6b0f221996083798eecb0dca32592e718328e2f3384e335c6c1ad2e47911498739dd46fd0864ed0349ce311d79c1ce131a0a10e8d23cdab9)))
(b 117
(k 0x3c4415ce799ca508225cf054a983253ec234a18293a3c58245851c152b191197da0ae1)
(b 96
(k 0x6333bf40e29f799e2838677e9ac232f13ed113950d384c6b9092aadfa7994270860bec50982f124632df06fa850a388ca1e275494f3424e73955686841395c28b)
(k 0x7db04fd495193c4496121e22aa84fb24632709b511045bcc71045d1dcf218290511939d03929828ea2721425e270a5214690bf5037284ade273c1423361255fa1fb4773c962289))))
(b 115
(b 90
(b 173
(k 0x9198c69234454a22534532a0a4ee4a9d2368389da273949c83a8eaba4f1b389c29f0fb4691591a4a8288da0f7155cb70b7a0d15be0cab7277254e4891c5e2ab)
(k 0x7daac4e50a829213964a32a249508d98a4a7092a414e540cf13ed56e9))
(k 0x3f49f41c798de7e89327c54a0c8f2de031f08f4493e3585b74878a749f23d4748e0303))
(b 100
(b 90
(k 0x394f10a178a0e889ca7e9f63aa5c3c542708e31d042945e23c4832dd1a839f61c4ab3ac0483a8e999e66fa3ea9828aaca1156508e28d2de36e9)
(k 0x1073c43ce967da229d83ee033b474e9819ac3aa76202754e51d8f9ca4ba262031b44e22df2068fa361ca7d8e9f61475597c9588a0efd))
(k 0x1f6fd435070966fa0e3e9e2224612fdfb110f139878a74b643a3a7d91b03))))
(b 156
(b 115
(b 173
(k 0x29c1a31b5391e9d9fa259be7913cb926c9c889a972954d1d46d3b468a5a7695c7c4ed4e4dc4c44c3b22d3b539371b7894147d2b4dd1d54d3b6fa1d472569491e5ca4e82a76e7)
(k 0x40d133f52143c949ce8da3ef1090b85ce72957050e994a6e8d8ba2dd254d52373c243c96e4690346dc2fb))
(b 103
(b 113
(k 0x414933c4b92828b40ca708fcf5e286822e26f137e0283a1c96a32538d186926fb)
(b 119
(k 0x26e070d206f11618384db44998c8d186bec435f68e9e301)
(k 0xfb2ac22e5e3c882ba4f13ec77508bb9f7114751f4ac6453829cfcdf1ec8b438d64991122dcf013150d107508e740d0753d238c873c46023e83dbf50347d234848e9f6a14044fcf693c461ab9)))
(k 0x25cab3c4c529c20ae74990e4d9165393abf08cd151d494e181846a551d7e8255fa60c761a12544b9cab434e13160a10b294147b06d3290a8730602b9)))
(b 126
(b 112
(k 0x132fb08772a1e10699324e98dc050d099729f6869728dc1ce1080a66363dbcc5295646902229224e8fa788789ec9164844c152b42c95a3685a0aa3a7688c0532e7)
(b 115
(k 0x105989f694ba499324e53c41bcb92652a4f8f264bcc8393e9b8235ca78a6c9d27ca54381751545932a4a7c1ade28f8dc041274cc050542d72e7)
(b 103
(k 0x73a1e02839e67da8422ce735aac39e227da547d01f4f6f3869ca788f14150742c7d053b5c45ceb923e7890d7da0e4a8fa72b04788f649844e0ae91cef10a6fb3cd16b7)
(k 0x20ae73ecf301ee1b1d2fc97405e672a1621a82bcd113c44291636a0b0173ae49f))))
(b 176
(b 91
(b 159
(k 0x254b94351f2247d3149f08b8292d344a57da5eb71314fa6a8ea4a869ca80a0a205a2262a94350b49622b51ca92873aaca72251b26c3897e459a2959888739d1f40e02bb)
(b 157
(k 0x8b3e9325ac34c52ecbf0a75292e5fa3e92adc36a4a8a92e5fb245da4e81946528bb8aa0a324a7134591c4b92de8b01)
(k 0xb58096efb3245f87da53012de5a8694348d4b51d2f818a2ad592f30bb49652869214b5314060a202b92950b0fd97a02a5a1692ad622e7)))
(b 115
k0
(b 101
(k 0xdf4cbcc9f02ba65ce4f9bf051325c94a8592e459be0a33aad4bf24dd24fc444456a799be609a2fb)
(k 0x42dcab7094c8ce539d724fa64df444bf1213e888a54a339c7d5f8f217ee54d49f37c796084fa6ae939c4157e45a1290b956ea5))))
(b 115
k0
(b 181
(b 101
(b 112
(k 0x46c8da325290ef143486a1695a1e9b8a3c652b43d3143636e910e788f11452cc0480ba4ea40a4a1654a4c88ddac7b0fe1b9a23dcbe0ae7)
(k 0xa51ce4c9163d8ceb946c9b25c8728ca7254a903ac05ce0938dc654947ca74f4fd12e2d91e2792a828eee752afc9f))
(k 0x64b9d194343ea94953a446d0128ce7529123e992bf2a49f))
(k 0xf391a948d37ce92025f91a5b9d26fa3e6293e7ec142d51a7998a608b72d4bf6fbec22d0e4f98a6093213649a948f5f9460da991f4fb24d190a0afd4580a4287b256af1))))))),
(b 167
(b 161
(b 103
(k 0x12e4389751d3349c873db8c3acf6778ba29a0e6f1d61bc83475334bd2d44c973da0e9f026cbcde938e32e9064f91b3ac1663b2f3c53f38d668f)
(b 99
(k 0x1274bcf151cb710b4bcf29dac4eb0bd4090eb892637a22828919bd11414bb47afc3ad7a9793ea799253d2f1bceb47a0f1d)
(k 0x1e44752f3da7ca9214bd1c697a3c8e91d3c65e83a5c24d1d3d90a439067186f4bc9f58b144393e489361069f26d1d32cf60cb38a5e9f2f4675883e922e323c652cd7ebb)))
(b 111
(b 96
(k 0x49c8f0a6afe128aa3a8ccbc4a65e2332346d3a7caae88a724bc8111937a26591ed7ef111d79878c4d1d2a29da9a4ac665e82a0edd)
(b 100
(k 0x25ef15340e2856ec74d106d3888675a2283c044bd1ea52ae4fd4d4ad0b445573ad9668a4e1b495164a53865e7b)
(k 0x9902192cda27932bf174850d1258ee978e33d9321ba7b38d07444ef264de9b0bf71a3e9f94a7c9c2939ba3d84d8c6bf1ee5e8f)))
(b 116
(b 155
(k 0x2025fc7d19475233cc5567648519415290b2aae0294a628cd363e8ec6c10a1b8fc79588854b83e944b120c9721d7e07d49b0c6325d1f2f)
(b 107
(k 0x13e792149124c8293e37865499b40c6312551e18d26488f236afc1ca99254de0ce994392648ac43c9ba4f90e888e33760a10a631b52641d2f1e53b23c6b14dca97)
(k 0x24c264937890e5bc051d038a1cf2b1097996528ca0a2327106d3ea327911b58a0a4152d80a52650cb1178a7495)))
(b 126
(b 100
(k 0x404738d9449a85164a514d708da5290b4bd4d444f67d29a1b561535760f2f14e92e7108ccbce111f8ca034d3d4fb288309ece51f4a5888971cc6f12c1869a729eca53caac95)
(b 96
(k 0x4ec399263790e338f652c7c9541c06f33aaec69394af3)
(b 94
(k 0x2ec0fabf405764ea3ae3384951dca510a3d8fa17e5923e6d4455602b28d3ce55292a6f)
(k 0x95b8c264ee33838d1f78a74953d94a25e794442132f3bcf91ece3445e29d294953784292b1f38d0e48ac483))))
(b 155
k0
(b 156
(b 163
(b 96
(k 0x1216896488a0a90a3236a5aab19c84a5696a8a94a769d)
(b 81
(k 0x12113b8fa9aa9a2694c04fb13b1903da950e41932499764793b11)
(k 0x289ec49936958f6629631154c10a4ea3d2652a0c1b5261b4992148f0daa5a2901214a5908a6ac44ad931141482a4296a52a6c053a65)))
(k 0x4046f30c8f2c49708fafc975598b1105fc452155849954672c58a14558a426730c8f11f4dafd76652429694a405394b4992958a0ce9323d7679))
(k 0x25f554149d254a50bf03c23f2b2ca744d1747578828b1f2c9f28cbc4f55592b11)))))))
(b 155
(b 111
(k 0x12f04ecbd2e80a3c852f4cb13b4ad014f91e5ebbc0fe3e4d8f69781fcbd2e1098fc6c6f025af47d84a4e7ecbd1ebf)
(k 0x80a9a9d91e4ba0b1f47442a3a12d7ca557e7ea2a4bcbc499921edca9d94f2f4f31953b5fa4e7782149577ac4bd20c8724d1d2350525c1bd4d4291d4a94d82afe3ecb0a29f50a64a023aa2a829deed))
(b 163
(b 161
(k 0xa7a741f53e3791ee519c97038d553a3e89326ceb528971bcbd1d63ea269fa2e9ea3d66bf2168b88da8a712de028ea3206f38acc8521c935f889accb71950545d2ed1)
(b 173
(b 111
(k 0x1de9f344970ef41a3cbf2268d9965e9de3bd3e2f4eb44d054fd3d475173bd1e71)
(b 156
(k 0x2dda284c6c339ca4784badc93688439ac731ec8323c4f06549aecc9296771f05dcae8a5b88752a0b13)
(k 0x25d56a2c451f4e41564e9948da284ec7e0a47d0abd0379963e4fa7e8e97e8b842c75092fd4a829cacb)))
(b 185
(k 0x10977a94971c49944d1d0a577992b32fc49a0a5089dc1513425c68a8498523c91a6f2f48ea129710a8ea7d9647505096a5d7ea53be22ab)
(k 0x2224251b32ca541482aaa5f94b119e9c6ab014e2297558295138890a4e9e6976899677adcb30a294ae389996c9))))
(b 175
(b 161
(k 0x4392677b14e52c497274bf23ca508ca153e23a7b13a9753cbd6887b25d1e0e29b2f49ea3d7eb3)
(k 0x23a9f7791e4bc64c517a4f91e62c04d12dc13e8fd35961f29749ceb888ef4747521c6f2360eab041a0ee3808889324bb8c4b91a42af48f27d56e5))
(k 0x1dab3324d130c932c4a52ac23f015e8979ec72a22479d6599a2bb7692e529bb15)))))⟩,
⟨(b 111
(b 109
(b 180
(k 0x8d399063b1434a9120e69f42c8946c954191a4b01f96506398ee4894650c9e9b06d1b886488e62449526ccb279ec42d06548fa538771f47b0dca74a90b488add4d4745d1b4bd365b)
(k 0x12b46e2e06ebf36c892342d8ee91979bc4746e2da36f3404202791ee4e979ba7f9e64ad0b4ed234bdb69f041cad0b5191a7e9a63e83e9ed2ac7))
(b 102
(b 82
(k 0x87cad0b12b8ba164f9ba4c4ff4a4dd87937573cc49de6145013761e789f2949374312b68b4c289fe0c8516e838e3e5240a16889e32f)
(b 163
(k 0x46902948ec79224bf22ed9)
(b 190
(k 0x87d0d2f025cbd063ac2c773753b21e11a3b2fc6c144ee9b)
(k 0xfd87e6d8309bab9a68dd4c69ced0b12a41a026c8a192cdd46d0b389029f03a865518797e7f9534ed0b4bcff46d1d2fcaa25f1b4edbb11))))
(b 95
(b 82
(k 0xc749d0b16cdb026a6e8e93cde698b7173f49dbcc1b33ba2aa654cb67ea530f0a99f4e71b8866ca521bcd342df28781d8466ecdd533fa4f2f)
(b 66
(k 0x43c1f57e409b28d1fc4de5e11b5342c8187a4f1112f5fa16369b6f1)
(k 0x28c3d1d3c4db2fc37897b2cf1858ae1983fcbd0f55dfa4bc9f6998c39e567ca768ba1e0df234449f204f185a0c27d063788795c4327e5e9b)))
(b 81
(k 0x31b4c91054c8d06399e29916c1ee775494e8d129aba1e559ec858879c4d9144964bcbb134f63e9a66da7c12d1a3d4f6858a217e87a5e211ecc625ee91ed4536d3e9b)
(k 0x28efd46ca913d0b1ec6da2e85a7c23668c9d2f224961cd2f7ea1609e7d29c8d244f6e716c9b)))))
(b 117
(b 95
(b 196
(k 0x1bc1a73d369224324c9b1ed27037abe162b9fa4d8d3244e749cf6371a6498ee374f6a32163f51b42cf15bc85c0cfa3d88dc3c375bd031edba0f7576987ed5d6f46d0b234de5b)
(k 0xa9c5c81c2cf548c4f47b8ba1651b1d273f51b10b259f2bd24e7ea2e272675451748d3b8dbcc1ee5641936858a76597a14f2b375472230b2d8baa8c6742c9694e8ba8e5b32e370f))
(b 91
(k 0x9b68a1c5b13c2d9362661e4989b1e4936889f1b1a2e716285af40b6653e9ba4889e378da69abc1c6362f93646cfd2070b36ca61946d4c9a6a3)
(k 0x1f4891ec810a73c8fa739ea699129325e9b03992d0b1e4d326caa829ee80a6434c9b1c4aa91)))
(b 105
(b 95
(k 0x14543c553dd294f55102896c6718c7f87a9c9106720c7e2a8be15caf4450b2d9f44ede68b826251b7c6e1e749b6dd07f6da2ed3)
(b 91
(k 0x46caa5f2621ee797e9e65e88ecd4f74063682ce4d30c781a1e3dc6d40636dd05598bfc539ee209a2699ba1470f37485a1e5545d922370f374d331cbd80d14445026ea0220327539a6e9)
(k 0x3f51b20287a373542cd309669c8ce910f9e9226da0274c441e465418fe488fa9f0663f81fda7230ea74c450e1ea6324c7f4faacaf)))
(b 129
(b 91
(k 0x10f46c312f43c8aa6ea047d0dd27cd151996369c428e1e8e9b6748b64d8f69121eaf)
(k 0x1ec1ec9f51a447102aa7e023c9366d9ea40a641ee9f3447d3c846e024b42d322373527c7b48936bb1b4af07f7a95e3d90e33a1e659361f43de1e68a6c3dca29f2f4f2ab))
(b 102
(b 95
(k 0x1571e5093dca734c6d3a4ff12d7b9a69122274a4eb1a6e7ca0691a2e25f1b1ed178e869a7db650d2f16cfd2f4476a69da4688c6e1edd)
(k 0xd3369fe892641b5ea793c44f932dd404e91232885a368ea578551b4f65e83db74ff4fa44608aa205d2338d1245fe6985ebf4d345d0307b8ba4e81a1f3b48c1b63a7b93e3ddd280c6dba8d))
(b 126
(k 0x1e4499fe578b12bd0f3fd228d3d43d5264689f3caac1ec7916d6f979f233a4e87891c6cfd42d3b34cda4b4f71ecdd3e497b4d2295)
(k 0xe93d51b3fc3d936559324f91a8092743dd279117ab9ba4d8f6131469e61e91))))))),
(b 112
(b 180
(k 0xb6eb264bb033519963fbbcbd1ec17e863dcec1fc5b958f72f02dc94f74552fb09ce3d9970b)
(b 196
(k 0x1d2431ce06872bc9327c5f2f47f42c5ae562f97aa58fe2fe167c96ce715e3f9a27c9ce7b)
(b 160
(k 0x795149521c12abf3a50b2d9122027ca068596d49454899f9ce6f0d38e8862da56399b614c73449fc818de6f9de85b4424aef80a165f9f291a0674af45be2682a2281a2e919266fa169f)
(k 0x27e77a467cb6cd140c3d8f516cde8194643a2a1ecef34d3e146892fc7b68c5cbd0d32f9f27a90e6d9ce08951b444fcb68a9bd579b97b0b))))
(b 117
(b 196
(k 0x35a5e16459bcbd1b4c329620aaf3692e7ca1e5e8bd6683eabcbd61a4c9d9fe899ee85a06749a287068abdfe859ce7ca1e2f90e7b)
(b 160
(k 0x11f08996cc33d4ded328cd143cbd55c4ee3e819f28984aa8e1e68d0c3797a5192643bb44157a8f90e26c08af54d9bc5f28cd12f50fbe852d36469966f093a59467a916a2c7cbd43cb725)
(b 88
(k 0x76c5d1340d0b4dc8d32c4ec8d82a2652892c5d0b16d362771765c7cbd)
(k 0x264bb26c28d325dc1485136950cb68852cb66f17cd18b9f29305da6ca52363e1766787b3cbd11b8fa2e5db7c4b99e5e8da3b94e51851c3cd13d8271b4cd1258fa7e53a6e4b96cf52f4df0b))))
(b 132
(b 160
(k 0x749ad3e459be65adc1b53e519268a94aaf10f76a76459de6fa5ebd)
(b 178
(k 0xda35d2ca512c6f21c932f421d7a539fc9b0e99792e4d8de5294f0306d3594ecd023a9d0e8d91a4d9265ea8c5554b27e62c094a9da264de3a7b9d21967b4be1f15)
(b 196
(k 0x498f69b0df4b81b4d68d11c7b37c7f4fadc25cd64d86d36d1d49a1e10f4f9b49752cc33dabce91bebd)
(k 0x32e1e89c751b21c9911aa99364c852a6d034dd1b36d0e378f72308b1ac994f93611d76cecd332d4b3d92122cff46d153b48db2cef0a353892428f69b43c5c2f602df))))
(b 152
(b 100
(k 0x25f1b42c13b73c14c328cf63599e470972ecf6529465511b5b8f667a5e859fc8d)
(k 0x7aa14835da16eb2bd1725c378da669ea878fe619467b06f4d92e61837aecfecf07f28e3e4d8de65a1c4b576238e64bca52ecfe578339bc8d2949b2dc979768d99e528f27f28e3e93))
(b 167
(b 180
(k 0x5e8e64ca4cef19d1b47c5d1469292e88b3c459323b51b42d46679de65a7c4fa166ea5e7b)
(k 0x5ea7ea2b4d2580a2a147154849952bac971ec37e3685843a171b5297675a3a1be85bbd155352d374f71f1215284b67a972ed0a4550b3e4f72f))
(b 162
(b 180
(k 0xf975a8d1725ccb10a899963da7c9b)
(k 0x4fc4d25465154444f97b0b14e9f8d32648d4f93651c5c1971d45d3e89a8e0bb899ed9e4c81fd46929970175936404851ed15445be26e7b46c468fea33d6171f17a3d9464ba16f9))
(k 0x7b4badc0df1f3da9c3d94e9f43c14a873f8a54fa562f9d287850cfe4f91c3a4fed316dd614a4f17cbd27c8197a859fced11a2599e3da1649a423fc3e3aa3)))))))⟩⟩⟩⟩

private theorem closed0 : ClosedState 279 (0x40004102000000000000000000000000000000, 0x83ffa080000000000000000000000000000000) :=
(b 155
(b 154
(b 132
worker2.2.2.2.1
worker3.1.2.2.1)
(b 148
(b 112
worker1.2.2.2.1
worker2.1.2.1.2)
(b 157
worker2.1.2.2.2
(b 169
(b 112
worker3.2.2.2.1
(b 132
worker2.2.2.2.2
worker3.1.1.2.2))
(b 163
worker0.1.1.2.1
worker1.1.2.2.1)))))
(b 149
(b 163
(b 111
worker0.2.1.2.2
(b 99
worker3.2.2.2.2
worker1.1.2.1.2))
(b 123
worker3.1.1.2.1
(b 159
worker0.2.2.1.2
worker3.1.2.1.2)))
(b 153
(b 163
worker2.1.1.1.2
(b 123
worker0.1.2.1.2
(b 119
worker2.1.2.2.1
(b 159
worker0.2.1.2.1
worker2.1.1.1.1))))
(b 157
(b 123
(b 167
worker1.1.1.1.2
(b 173
worker1.2.2.1.2
worker0.1.1.1.1))
worker0.1.2.1.1)
(b 129
(b 163
(b 167
worker1.2.2.1.1
worker3.1.2.2.2)
worker3.2.1.2.2)
worker1.2.1.1.2)))))

private theorem closed1 : ClosedState 279 (0x40004300000000000000000000000000000000, 0x83ffa082000000000000000000000000000000) :=
(b 148
(b 161
worker1.2.1.2.2
(b 147
worker3.2.2.1.1
worker0.1.1.1.2))
(b 154
(b 112
worker2.2.2.1.2
(b 109
worker3.2.2.1.2
worker2.1.2.1.1))
(b 157
(b 112
worker0.2.2.2.1
worker1.1.1.1.1)
(b 160
(b 115
worker3.2.1.2.1
worker0.2.1.1.1)
(b 112
worker1.1.1.2.1
worker0.2.2.1.1)))))

private theorem closed2 : ClosedState 279 (0x48004100000000000000000000000000000000, 0x83ffa282000000000000000000000000000000) :=
(b 115
(b 157
(b 161
worker0.2.2.2.2
worker1.1.1.2.2)
(b 154
worker1.1.2.1.1
(b 148
worker0.1.2.2.2
(b 163
worker0.1.2.2.1
(b 130
worker2.1.1.2.1
worker1.2.2.2.2)))))
(b 130
(b 117
(b 181
(b 103
worker2.2.2.1.1
worker1.1.2.2.2)
(b 169
worker1.2.1.2.1
worker0.1.1.2.2))
(b 125
worker2.2.1.2.1
worker0.2.1.1.2))
(b 124
(b 117
(b 181
worker2.2.1.1.2
worker2.1.1.2.2)
(b 113
worker3.2.1.1.1
worker2.2.1.1.1))
(b 148
(b 97
(b 117
worker2.2.1.2.2
worker3.2.1.1.2)
worker3.1.2.1.1)
(b 112
worker3.1.1.1
worker1.2.1.1.1)))))

theorem result : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1.H2 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact close_prescribed hq (not_goal ha) closed0
  · exact close_prescribed hq (not_goal ha) closed1
  · exact close_prescribed hq (not_goal ha) closed2

end OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1.H2 :=
  OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2.result

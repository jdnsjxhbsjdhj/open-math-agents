import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2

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

private def cellTable : Nat := 0x10e854220d0481401fcfc7dbe9f0f67a3cde4f1783bddced763add4e97439dcce57238dc4e17037dbcdd6e36db4d96c35dacd56a34da4d16833d9ccd65b2992c863b198ac461b0982bf5f2f578bb5d2e570b75aad166b258ac15eae56aad54a95429d4aa451a89429f4ea71369a4ba5528924823d1c8d44a210e854220d027f3f1f4f87b3c9e0ee763a9cce270379b8da6c359a4d06733194c86330980be5e2e970b6592c15cac552a14ca250279389a4c259289248239188a442190882401f8f87a3c1d8e872381b8d86a34198c86230178b85a2c158a85228138984a241188842200f878381b0d06430160a8502410070301404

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
private theorem worker0 : ((((ClosedState 279 (0x400000000400040100100004000000400000000000000000000, 0x40000000000000000000040000040000040c0004000004000000000000000000000000) ∧
ClosedState 279 (0x4400040100100000000000400000000000000000000, 0x40000000000000000004141000000000040c0004000004000000000000000000000000)) ∧
(ClosedState 279 (0x400040100100000000000005000000000000000000, 0x40000000000000000004000000000400004c1004000044100400000000000000000000) ∧
ClosedState 279 (0x40000000000400040100100000000000400000000000000000000, 0x40000000000000000004040505040000040c0004000004000000000000000000000000))) ∧
((ClosedState 279 (0x400040100100000000000004000000000000000000, 0x40000000000000001004000000000400004c1004000044100401000000000000000000) ∧
ClosedState 279 (0x440040100100000040000000000000000000000000, 0x40000000000000000000040000000000040c0004004004004404000000000000000000)) ∧
(ClosedState 279 (0x40000010000400040100100000000000400000000000000000000, 0x40000000000000000004040404040000040c0004000004000000000000000000000000) ∧
ClosedState 279 (0x40000400040100100004000000400000000000000000000, 0x40000000000000000004040000040000040c0004000004000000000000000000000000)))) ∧
(((ClosedState 279 (0x400040100100400000100004000000000000000000, 0x40000000000000000000000000000400004c1004000044000400000000000000000000) ∧
ClosedState 279 (0x40000000100400040100100000000000400000000000000000000, 0x40000000000000000004040504040000040c0004000004000000000000000000000000)) ∧
(ClosedState 279 (0x400000000400040100100400040000004000000000000000000, 0x40000000000000000000040000000000000c0004000004000400000000000000000000) ∧
ClosedState 279 (0x400040500100004000000004000000000000000000, 0x40000000000000000000000000000000000c0004000144000400000000000000000000))) ∧
((ClosedState 279 (0x4000000000000040000400040100100000000000400004000000000000000, 0x40000000000000000004040000040000040c0004004004004004000000000000000000) ∧
ClosedState 279 (0x4000000000400000000400040100100000000000404000000000000000000, 0x40000000000040000040040000040000040c0004004004004000000000000000000000)) ∧
(ClosedState 279 (0x400400040100100004000000400000000000000000000, 0x40000000000000000004040400040000040c0004000004000004000000000000000000) ∧
(ClosedState 279 (0x400044100100010040000000000000000000000000, 0x40000000000000000000000000000000000c0004000004000404000000000000000000) ∧
ClosedState 279 (0x400044100100000100000400000000000000000000, 0x40000000000000000000040100000000010c0004000004000000000000000000000000)))))) :=
⟨⟨⟨⟨(b 144
(b 120
(k 0x70b050131cd537cd93e4ed59c1219dace0a8083bd0aaf121709be69a2f05244ed0e160c6f0e1ff173e5314b521b7ce422ebf779fe7c9aa45cd52a4ed324df34e3741)
(b 162
(k 0x5757afb3b4d9414213316384269e69cc44252e69c157a46db270d5d5f098b1df689a524f9b227e37070165b682d3e4e24cd91054b9a643af4a736e2e7b9fe8384fafeb389255af63741)
(b 141
(k 0x226d94ed014251f484ff3dcef1ca609de2154fb79ee15e85394c9aba03250ab2149f305b31b14349d5d4ed172a5de1214b9c54f1857f5dc4ed874baef1d0a17291a4392e12e7157a435760a0305)
(b 183
(k 0x57b64d331c49e12df072a8583250c16f9ee69c6c6c88abf9bea79ae3097b31cbd8e8853dc0a538e656f5eb5cdf29c619cbec12f09225573dc28672d35e9250719cb946134cf733cdf3556705)
(b 169
(b 64
(k 0x3ed1b779dabf37ca939442952c934c2fddec7)
(b 50
(k 0x50956209ae770c764a1c20abd39506d3125608ee829ae2089ca94e531ce243a5ca7)
(k 0x2af059cc9c1dea193c951f46c2fe7296d1d6d15798c1c968974ed1f4b60aa382bf0f275954398882d064b4f14d8fa6e8d882c5d1b9c860c6e0f7f)))
(k 0x1374a4df4c4ed49c60c945e9b2779b68d9fe838c269c5c3bcd93ed7e57a0a7f9a61cb174b54334d1d41cff53d7a415920bd8bafcc93542962e7da267f9f2d93b4df34d433b))))))
(b 164
(b 180
(k 0xa798e59079afcd3284b231ce26897220827df6598d2d123cb95390e450bb6089db3699bbd7e54aee69879afcb945d293fc872c58e12250d94872c5a261)
(b 186
(b 120
(k 0x21e6cafcd531cd33b4e110f779a70545cf914e99a3e8bada8da8ed1)
(b 64
(k 0x20ac736cb934c425ae63a72b3962bbafc2c62e4386dc7ca1bba12d1)
(k 0x20ac4791648f35c87105698d3284d136c972c94e5c846d7f5336c4e57e97385431a2a72e4e20a768becd31e6849a2e5212ef355ae2850e45)))
(k 0x46c6154ca73bc2cd25969434b636a991b8ba52c502fe86539a729898cba5a53a0b333ae364cd47414d33154d068b970282c6e2f5f)))
(b 154
(b 120
(k 0x26309494d93b50f2443be2e909ee7682bda72145cbf82850b44bf3dcbb324d58dce447e0a928d5414f7879f2324d54dcef0ef26c85345b276afe3741)
(b 108
(k 0x484326124fb9482bbcdb36413e610774f90aef25e2e20abd346361a2fb2ecd93de4339121639de5f83ed9321689ef2b)
(b 84
(k 0x1f70555cd326e236df4159217b05699ee0f31b6dd041fb4d5ea4e9697607de0cd141c851317d1b47c1ae764bcb59224efb4b4bb34d432b)
(b 72
(k 0xee5ea8455e3693afcc934c64c8457e1e7e9b62844ed7e6d9927dc6cf7a987d8b641c6d2543d2e495a68fd043ecd931e427c8eea18346878f5f9ee3dd21684bf4eca150da72b)
(b 60
(b 99
(k 0x7da1e76d047da82259dd2b0ed8293e970bd93b4c37cd6a790b21)
(k 0x1be7d9da59b249f10695a424d8c24f9e6d3127a08a0af4c957dfa75a5c4b8e511b729b6929f282d042f6372b7e95779877689d6bf))
(k 0xeb11a4f946d310993a566aa72909b63acfd34d21468a35055f5dceb4e506c915f69a56bb9d624ec957dfa212b96da5c13f537ea1275a3e1e7433449795a728b8ab47d39af94609f8dbf4eb45eeebf))))))
(b 104
(b 129
(b 72
(k 0xd57b9fe72a0e1224964b1c7909b28656d947464a8228225a0c5f324f28eaf42f5066494eb9)
(b 84
(k 0x6f82b1c8d26ca13644cc4541822a0d4f7e9da83a3abd)
(b 48
(k 0x62cdd2d1aa3098aaf972fd49c117835bd7a62894a6cb328ca917ed91fa24af71e6ecac2f5ee2f8d52f57e7ec1c1525ea0dba2a48d5c9666c94f1d)
(k 0x64a9ebd474c53dd0731c0e449639b2509466e88335cbb2851d5e994b9))))
(b 120
(b 188
(k 0x5f966f9305433dce127ca931cc90df75826deed56c98e64850b64b3264a931cc9215df2d)
(k 0x1df2d4645f92d46cff354c921ece3cc1cf957ceb03de5aef989fe76a0a3bdf210f45dde82b04b33fcf9038afdde092bf7c9fed93b4a93263741))
(b 102
(k 0x1beb9020a369f6eb54f91dec93b4e53841fac92fcdf385d623ac93848341dde768e2b30bb7c8799c29b19ce52147f5f92644d413e51d2e5214254f3ad073b542d9)
(b 84
(k 0xa13bc52906779b26b962bd3acc12ccc73841dadf63946949de5e9aec9)
(b 108
(k 0x76b1c77909639ee6a9425d9dcf9364e1077ced7a64977431fa709ee6c9df21)
(b 72
(k 0x2f4d935c46e82276a141cf3a9a3a5c92b23695bbceda1afd210655e8fd54d4363952909ae08b4350572c9)
(b 48
(k 0x2f43aebe12646d05fa242778ea0e6b8bd46cb93e4ef1670935ced41b248ea36aba56709d67b883af4f33bd2d3e4eba9895bccb344c4752b96bbce509daf60e95c6e86bf)
(k 0x1211dcbf24277a842860e8e88dc757e96906a19c290864c25ae65))))))))
(b 94
(b 120
(b 179
(k 0xc1acd3745d7729a96a0e438936f2c5930d93465a7c9aa649767b9a72b57c45d3e9b9f282992364ed37d1718d09689a741)
(k 0x2cc3d232909da8bce4ef3e55f2bab7a77074144a5da879aa7b9fe69a0a7cd041beef3ccd359a0a1bf217c9932b))
(b 108
(k 0x2ec27ce56891f415929dbb497484ef064b96aea0afea7c241b25ddfd7a11a909c37f20c41a1da31b)
(b 84
(k 0x212df34cc9276bfaae8daee116df071a222c744161225afb11b76a4a84a5adb475a28ba761f7052bd0945cdf50d046886cc6d425298e5d9ee4b8c73dcbb2bca137da72b0c1cb52118656d7)
(b 72
(k 0x24339415172e5071b62572145d4150a0a0ed5e9e592050b66731b324f9425ae1f6d72e50569dfd1d0b9699a213eed394d5294e125cbb34d424e5051ac792e59261)
(k 0x212c94b4236fb56cf22375b30892a153d2b106689925c94635474184a13b4345431d57c68b5f2e65)))))
(b 84
(b 149
(k 0x11946d5737cf753d2d3f5050d1a7a0b1d4a436d821fa795e98e6493747d253e51d4b5a3411b62771d829928da9783119688ba599b25e830b44e1315836f)
(b 169
(b 200
(k 0x344ef284d30938f9664b8972bcd160b6cf90f79ba5a99ab2ad9a305)
(k 0x12136cef193c1aded132425e0aa893141424e0a989e75dc3905ab83ed926fb5d1734ce1b7c9ceb32ec7b0eaba7655d8f65d7b56cfb4ed8782a371d12e8f9469d97f36cc93858f55cf307))
(b 159
(k 0xbdc15570bd7b9f6929de759b28ea2f4135c2ecfd3ed7a779be608c5284f729cd76c85d94a7b9fcef65c3cb65a32b)
(b 129
(k 0x1742960a7b9367995ec735c791e6d928c1e5ee7987ed34a1829ae236fd28dfebd)
(b 179
(k 0x122c170b44a935cbd2ec5052b3cb643bd37324dba0aae2849750d2d95a3a26ed13dd05476b66b882c74415c268a86969932b61cd7c186b9be68cad1741edeb3)
(k 0x4ed7f59d8752c8cb2e92a76a5d3c60a0b4120e8f9af6f1428294e6b92e648529acef35cd92f5a32b))))))
(b 74
(b 224
(b 129
(k 0x1c6565194e6b0c7799aa729fe23679af4e538a7c424f35f846d1a45185ee2ccd90f7a08e2c77ea145ea724f946599aad7)
(b 159
(k 0x17edd429d68f9645e9b268904c1068ce52142a3e609c4609b23552e499a253946d7)
(b 169
(k 0x27cd71aeafa0e8b86bc9d0733eca970f35f9b670a2e6ba9caf9af430a7429422cdaf21)
(k 0x10735c1df2b3cf2e485d66b9648f28c3bdf69d9fe879e67112e6784bafcb264a42538d6479466b80de5d3945d213044bb5ce229cd71a29592e8b9826b9be758df909645fa56429826b8d9909c5431b))))
(b 214
(b 129
(k 0x11d09720cc23c904a32843cca15f98e909c25929cd70f34f952359425391b5052b829ae71)
(b 159
(k 0x35ddeb32f4d9344b129c8494e68a3e5dd045f9b25d9be1ba41a9da32b)
(b 149
(k 0x284b258a866394d1d33ce12824e52d4753e770bf5e9c2971416e9c2aba3aa7)
(k 0xefd0cad6757d1d4e52550404168a7d7e6b8bb3cce14b87128d4e0715fbbca7384dd4844949f3ed4e6b962d137d431b0415fa42489ae165425884760a4faccdf35d2e3446f20d4f09))))
(b 234
(b 188
(k 0xa7324f359479a5d0535c4b52e64a425383cdb2bf394df324d11bf2150c6c1b2bf31de68299209f2c8e2f33ecf74157ad30fb375a66f9de7b845a5ca7485b21c4a12c4bf50da2f9)
(b 179
(k 0x1bf2d21296a76bf48450b44309c29da431d29cd73ac3fd6676a1229dd6909fb8714e30a3a5092e8c9a69094357cb135efe7e8bd424d93bcc93851748450b44df839d757)
(b 149
(k 0x7e963274e47113b4c632969f70720a2491e229bb1d)
(b 159
(k 0x3462e90ceceb0c19da8e9094e92aaf1d)
(b 129
(k 0xe543cf34c44cc9f7999272cec2c952518e253bec7d81c566c73763b05)
(k 0x3fd7b64c51d2e53a42fb414389e6828a768a4283cec23a591c5426487dafe86839620ef5fcecdb214c94c50514f8ea4ebdb0efb12764a6292a2ee54b875c754e0d148a14df4164309))))))
(b 129
(k 0x1ca64b1cdd119424f763aa51b07eb958e9f28ca129cd71550858dbcd095f9aed9083208d22367dbf4974ac4ad1b4f8f2a12c94613ef3424fd244ed284fb35ce2bd)
(b 149
(k 0x46e6eb153c6661246da2829ca2629bc652503cb44bda992f1b4b5fb4127e8fa6e489e672a1e96a260bf5ed4ca727cc125cd98dc1c4157a709e6c3a36a194f1d)
(b 169
(k 0x14359afccf38483324b115747542839632116642a0a6ba9c1ef47505228283bd670753c829b7417d890acdca0932caccef384cf20e3697)
(k 0x9749451e0e92a82fb43c1e6594b94e68cac3f6828394e339c2909462cb0e6b859184832eceb384a34b87ea0e68963531b28297e6fa5cd71be6c9c2839dea70d76ca0a87c85431b)))))))
(b 64
(b 224
(b 99
(k 0x3bd7e6893e45ea6909c577077afd827e854d0a65484b34ada21a3534f9be59087afdde37ced68992c51217c8fb37cd18d8929829c9a32784b5cd3)
(b 129
(k 0x192529526b084bf517639fe479ba54a141c5367f9ba59a7cd7)
(b 149
(k 0x6533c26e863baa6839261ca8dd4d3ebf0c141db6970e16898e64952c5)
(b 109
(k 0x36dae831aec911b4f9ae849f2bb926bf0e14f9e6419266f9927cb143ed21849aa6d9e68b84fc9d213f50745c858d877b5483214c93ec8b31e5a97)
(k 0x1aec92fc36d8264a5c54d7e549766798a10abf314d74bbe49f)))))
(b 214
(b 129
(k 0x4bb6cdd1e609772c760ac728450ae4d7)
(b 99
(k 0x1c672b915938a4262a56b341cff17edd0775997e6289cd4dda6f9c2d1)
(b 109
(k 0x1dcd70a53b9642fea65295264a4248936410d7528a9b453e9593671256419f264b1418e41828e23593e62884bbdae97)
(k 0x68b24b131497041a95a25c92e6ebe49f18e5293e4d98a4b9525c84dafc770e529ac44fb15a2ed))))
(b 129
(k 0x2a49b3fca127c2863add072a5cbf4289391f1d3160a24ef33fd3ec7)
(b 159
(k 0x344c52ae689c4412c4eb0c99087bb6cdf3bd2e58c7437d666e952649ee1bea1295a32b)
(b 169
(k 0x7146d6536d21182970d73268690870aa58a32447526ab99242bbc20e36db08382b952eb32c44752e5898a18290c75a141d7f12172d5d1b314b2a1)
(k 0x9f3b92efb3150f494285de79d2c4192e509ae3bcc93ccd162cac54cc54fa5636ce1354d7214e54b9921de715dc4bafe83aae59344345bec550c6cb1))))))
(b 99
(k 0x79594ef4133c594ad1d2c57735c1c6829c962709be83a5c364d7689625d972828b26fc846c838cad0935d1d3b50768972a7)
(k 0x242832c49712e58a4214ad12fd4e1be5f904a71c42954ed148be45f976709a25888ed054eed08d1059e6ba3a2c835c853ba6d7e27241384d728cb94b8bf17e8536cd74754eb3)))))))))),
(b 184
(b 132
(b 216
(b 163
(k 0x25b4d1929ba9ac5254a150d5507bcdd031ef4331506d10d17b9924a93e6399b3b)
(k 0xd13ed090aea77036a9f6287096d8bd72884d0d3f4954d0d3b9cecc57c83ddaac550e1b5914372a1a6a9b70f1291dd257d85994af9334e58498e8da3e87a1a3e4cd36cc34343e6124b93653b45ef47))
(b 210
(b 127
(k 0x99afc39e3259afe4f9c694c0cdb129285625194efb26681966166b18c94ef7)
(k 0x99d35314a4df1214cd296a992fb46c90a068a942e536c4cdbe718a6ccd1551d215998a5ebe46da1e106bd6993e7da061a7216399aff083316e25f9626d8f9565198a92af7))
(b 214
(b 127
(k 0x3ebe52128420dee7d9426d9ca106b381ae4ff0977ca366d9ca909fe5353b0a57c9aba181ac4c5053742a520d7f1c8ea10952be4fba387da96422edfea7)
(k 0x484485336394e629bf03262909c69293e59bed1b17aa19f681972e51aa5e94a499525cbe4db18626f3b315aa425b651ce32e4a94cc952f4c57cbdc1a7215e99a1219da9ad563a86ff))
(b 206
(b 183
(k 0x3ec25a58c0daa729f24a5f7a137c157036a8b33fdf66d9ca869bf6b)
(k 0x129354c91a68ea86ff37d1b39450d66549c629da25e9fe1a3435fcd35553b99be42f5be689ee4ccf962c346aa1a729a2948835fcd565c5f9aaa6a1b6b0c52edaa6899286e866703))
(k 0x1aafb286e536d0d3444269aa4af694a7721)))))
(b 216
(b 197
(b 127
(k 0x53cdcf9058a966e4f9de64c0d1f03e54a973dd9a8f9c3473ec325065394266827ca166ac4b9304a72ce06ff)
(b 163
(k 0x103324a115ec50ef94972a7)
(b 151
(k 0x206a129ce11092da1ebf07d905728498e4c98ac91e4649625f82af274329ee64b85ce4b4740d0f4cb3440ee664989315433269ec093223b8917e64942c519303666b29f)
(k 0x384bd30c564f796a3687894aae0670b542ac9969982172c92ccbd66962f9))))
(b 187
(k 0x3849b9a296a96508a8e2d4b70bfc96c3c69a12aaa2a1cb09386861ab3737d4b50c59a86ef3e58b590b3264a5285c27c85fb142fe8653b84a1558db4b47c9b65f9c3430c977b14779c2a72859b47)
(b 157
(b 195
(k 0x2a28da8f090b3779b67fb8442414e8584c969e0a754c24efa3b4468aba6aad21df51aca3629b2d3be8ec5)
(k 0xb8c34f936cd32e5153447fa8e8a9a32d424434bf7789f6d9be69877a8ecd689c2385ff43))
(b 142
(k 0x27d4330cdf3451f425472fcd33552d055d0dde6fc34f90acaedaa18f25334fb125a6aea7d99b5951cbf779a6345cb37)
(k 0x3865a64942ff494f915ba7a8677c0c29ebaa19813bd43a39f26da5b0921a779a28fa5a0c586a9e9f3bc4353f0f2e67edf)))))
(b 210
(b 157
(k 0x68982539646d9c24fa3e9b9a6870d15993e8f861966d166ac49ba3e3c99a699827c94ec5)
(b 187
(b 125
(k 0x4a94e59992419a65916653b9c2fdde96899bbe1a509f2c510d3bda2819728dace538599c277b44e546cdb29f2eb1)
(k 0x4b50d36ca7103929f6908f26986398aaf2fca72ccef70cdc192e14397e538fb3858aab053b84d550882142599bea73e4e53ec9f31d0e0a755b84df3e58ac1))
(k 0x1dee130413eb129f42a8c0c40d6d5897abf98b1f18a778d3264c529d9a1cf0d3863e18af943582df064c7d0e4dcfb344e52fcc346d0d43cc92429bbbd62668ab3ecd137cb334d1f3e58ae3)))
(b 208
(b 197
(b 180
(k 0x68be521384f70cd5894e5f942ef)
(b 222
(k 0xb1143629ce53b34ff535510ab7b9de18ae7164a768af737)
(k 0x3fd4d1bf210adac5a25f9720c368c0ee66999253cdc1fecd3bd4dac8d13bcab535472f4c13fe861f2779fecd908c5684e3284d32fca72e4e703bf42cd589466094ed13266f83)))
(b 157
(k 0x4b94e69a2ab90c16d9768aa1a870ef4b9095ae86137cbe847d81a2a53ac421acda18c9e5e6e0c7869deab165191a4f91e4c1d083be4b373e54db5b1484829e1325384d32ee6e8fa7e86a631d)
(b 142
(k 0x8eb244f9a20b372c8419384b1e6eef3e4c930ac4bf334a71f60c3bacdc4dd8ea1a1a93aadde8f9f2c5)
(k 0x1030b92c60653a3b3750c70a3b1f5ac6866290831706c14c4e727d1d2e56da6890b34a7316d6df))))
(b 206
(b 180
(k 0x4a4b14ecab3dcbf50cd31094a582a7090bbd9a8fa1a729fe7bae4e3)
(b 252
(b 183
(k 0x314164a7948e129dbe9db04b125260942629562da53ca562cd0a76f9f6869fe70a771f)
(k 0x84b045390e629628f8c5534a12e4c92c51facc0c305a28f86f9ef5947d8b0d18ac4a06538ff4ccc529d9a55862bdcd13fe3f2d))
(k 0x19b3b5fc87534e32ac9da5a10d77b35c6c52c42c4c5ac8c54a4f72c5567f841b152d29d21284ff068966869dac50d66dad1f)))
(b 214
(b 195
(b 157
(k 0x1a6592aca70bb4ca1c34285779aa9d8b368ac43853215959ceca93fd5d4cd4734742c5)
(b 127
(k 0x495dec550d3329ce54851b47cf918a99a8e7c9b6a194e90c243348327caf2858a5c94620863a9a84ac299e84e35894f03)
(k 0x1de990c56397e5897253a4e385098e870cecc529f43290b16a862b1d21334fb2fd33779f2e3)))
(b 181
(k 0xb140cdf0ffa1bdc3fe433b0d158a3a539c6bfa4e5c84860684cc547384e54ef434d)
(b 125
(k 0x3e65b49070b1743473dc6da52539be719ce8e98ab0d0c29cb2739a6709fe508e7685712fca14b58a206909f2b9384ff121778a1d1df25094ed13dd633b)
(k 0x63ced67949c6870c79db141ab037b9c6b14743fe762c4ffa1a6693a3a538f72c4c54755751))))
(k 0x1430c9c86872947cdf30487a12719a34d0c9439627c9a33b)))))))
(b 208
(b 186
(b 167
(b 169
(k 0xc1974c2b12aca34c41431d30ae4e12fce736c22ab63a90ec1a9c509f264853e54b1999a67097ea69ce6d84bac38328c752ae6e162ab1d48739e8793)
(k 0x315c6d3066d6da25e9565f98a69be4e10c5a197a9fa3e51a42e7))
(b 177
(k 0xc9b0666be4d30187276f60b4666a3f0957c55479c9abe62b9caa8a8aed93485f269972758ef5a55d395334c612ab)
(k 0xf92be4dc3266e8f99a5397f75849f217e7298669c245f96262be50d55b8cb939c3edf27393e60860d3e55c95695bcc14c6134d)))
(b 180
(b 197
(b 104
(k 0x2fdf2d9105a1a7e7c85ce12bf2ccd93254e90bbcf70c2d3)
(k 0x1f3334fca70a71435894e29d8266c25de3bdf2a89be69e0c29cc1485be7c82fd4f5f0a7afb35215b4b9306c177c04828778bb934e94ee7))
(b 195
(b 167
(k 0x7dbe4e134c30992b59424d8ea4794e4e9825c9560975893a53e0c53aacbf77a9a21c9d2ac7d0c730ac412eef30ae42cceaa7ad9cf09)
(k 0xa70176b142c25de7fa3ee32e4e118672a9a86830956c339dde69c5cfb0d1b89a62a2b129c9d16253a64d321cab84a62f7))
(b 193
(k 0x39602adc7ce74244b9a6121b5c24c34e8ef53962869cecd212ab3e443942425514054ec1)
(k 0x202b9059c5dde689ca8f9fe0936dc25ee28509324c734d553ae0a14ecd47e433f0bb30ce7aaa02698f9344e3908f730cef8a9d731))))
(b 178
(b 144
(k 0x82a4a9f9bea6a0686dad935fc82870b35623c93a5190555cec1cac72f4ef3162e0b37097eef34e0a31419a5d30af6b15fca3275a337)
(b 169
(k 0x4ec16250bbcdb536d6d0cc4a69bea182759b6b684b198c843dd3bad942649b643b2e19782d6d4d2ac10ab1274c5ad8c5559b6efb586da74d32fcc953503059e5c8340cc2b108726726adb170737)
(k 0x8bc95034ec416fe5c95698a7e485314dd5b3dd8ad3)))
(b 154
(k 0x22e62b342c62e5ca4217e58e0d4d4842fe8658dae67050b34eddea69b65f83be67830bf2c6676b3355382cdd5f)
(b 159
(k 0x2c4c14fc29cb1276b621d8325535051055c93260cc440d3b485a337)
(k 0x206ef45d050d1af85ea1c9929d3f314b157d474ee2e8f8c9ad6a3ad2bdc1460e0aadcc55f4ed1fa18829b63ae5cd157d4d10e4e9626294e5f9b621cb1314a73860b839bc2521))))))
(b 180
(b 214
(b 112
(b 104
(k 0x10935c2fddf05266f7)
(k 0x66b248f9f2b1212d328484a42648a3b4542485a70514a3e4b34b9925098e1f2a5908f769b5c14eef66a3ea69f619ab17b858b34a73ecf731e0a69a64999ca9b9f21f72129d4334daf01))
(b 136
(k 0x424bb284df344f9105439c63893a3ea643de367c90982a4e71ac428f05708c37b9f6ab)
(b 88
(k 0x4250531cf738c7ba9cd9254e11ca829eeab)
(b 96
k0
(b 64
(k 0xd138cc70e3269ee1dea3e5e0ab318e7baac35ce37faee3360a1672d3e5ee1436bc24ef31ce108331d66779c70506dace668dbdf2eb1)
(b 52
(k 0x29cdf3dc61906589dee31c6589ee84956bd0b1324974c97e20a72a667be5cff484e7539c2d107d4cb4ac7)
(k 0x36cef39547484e10c37b9624244545495949c26fb6441562849ee8aaf4579565f9be6b9eec7)))))))
(b 144
k0
(b 94
k0
(b 193
k0
(b 206
(b 104
(k 0x8da2e5f9ee3d534143778f57e69ae4d70655fad66ba428f1b2759de9d9eea7)
(k 0x2748f1425c986648e335d62bb9a66129c47d4e0ef29e539760a1a3091e8701b2e3d298562479be4e8a72fca114e6f9de23d42619f4d31857301))
(k 0x14eeb51d6f40475acaa39a6ab))))))
(b 186
(b 216
(k 0x84cdd471e4d159ca3056726bf779867c9a33b09da9d554fa7e6090d4b5373453f3043be76d1a9e02a39720efb9cdd1751c29e7ea3a3729086b0d7e649aa8da0669ced56eb)
(b 220
(k 0x304f94255b2c4a717a82a126b9b29486ac0cf99daac738bd3ece536cf94e8bf3855621d821bec13454e286fb43d551834ec250d4edaf01)
(k 0x35d2929cc1584304c28297214d849be7c9a6b9ad851da26fc7c5caa6d7334c1809c76f4ece7)))
(b 164
k0
(b 176
(b 210
(b 144
(k 0x8da429fa8698a5ad147cdf3ec13af96697e5393e8fca4355467c9b66f94e6cb5c3ed665f8cd057d0e5296b85a26f896b7c9ba5afb4ed7b05)
(b 154
(k 0x66ae4ef3ed435351f4843bdca7cc5cdf2368fab296bdc36cf937e528ba6e324df5b4275b67dd1cc7968c737cdb30cc52c64305)
(b 159
(k 0x60a76a131445d7a7b9b277e0c5f9326294e1f6cd37e0a1725eca53f34531495af5b)
(b 179
(k 0x364ef414e13dc4de3296a8e9fa42b3276818d130deeac9be729b250a4277d6c40da28b9ee1c3433dcdf8298299)
(k 0x40cf70f7ada4264834642a3a6e5ebecf736d590a3b45c26ab067bab26d9be75c15672d)))))
(b 154
(k 0x4b53353419ab5ca573433bcc53e5210bbafd094ccef9484cd7ee53ecb38ba7737)
(b 84
(k 0x1f2c14fd5147d0912984a37374ec63d82adb06b38d729cc1cbcb440cf7969173de360db60e5ce363e1333)
(k 0x2c4c33e5214b45368e0b37ca9ad7949039987cb5e428f8cbd1c1aed14ee3c35d66269f261ab35f1865b5b))))
(k 0x96ca45bdee94afe9dc6cef4dd3f)))))))⟩,
⟨(b 118
(b 117
(b 80
k0
(b 104
(b 87
(k 0x1ea67889385061b19427d0670942799525d802cee1792e08a7cde491417d9ca6799a13e772b4894c4cd379528e88dc44a950d0310327bbd0661)
(k 0x4243545a891dd033bc394c2548829241258e28b94d54297a77875b54bd0f1444e124a5ee541a7c778ca3790a1fd6711b466ae9a9849f0fe490feeb475aa97))
(k 0x284218de4197a6e9aa50a7c1fc5b6a8a263906970b7afe6e9aab52492659a3a17666a4ce531d1d568f93bcd54c4dd474e53350550a3ca9)))
(b 99
(b 127
(k 0x20c0c6ed499525a93e56a06779c26aa6409e83548ce44a1cc7)
(b 167
(k 0x2acb321cc723c55846daafb31ccd4b8ab42ccd7a849d056349cf523ceb4551d4bd391da709aa7d99b578887da0cd54b50f04955b1cab93247b36a69f)
(k 0x5dad4b33b4bd33455d53439325ab6cc710e559f688b54282cd3b9c229a066a9eae5)))
(b 105
(b 127
(b 94
(k 0x11b9ab8497097498d663a0641a364acfb495413cce70cb1bab98c37ccd3e4fbab9ce8198e8d282249d63ba562731532c610a6d624d1b31c7720c6bbf832c952146d1120d19083319dc8dbd6af3b)
(k 0x1538a82da7c9120c27623488de829be72976932486f46cfb20caba4ea0a4d9687))
(b 137
(k 0x15c7f4c8e147b6c249060c63d20d325aaa4ab0774caf455a0a549c2385b69c91e1675321c8abc5272fe9faae94a731123de62ecab21d1523df293)
(b 157
(k 0x31c82a1a79aa51b364f923c479b23eaae3795643af426ae1484f554d1d4ad2f4c841dfd0e24d1edb)
(k 0x8890edb10a5e9093b91ae50ed5483bcec47acf272cdca256a0e4d273352f6d859b94fb31cff3cc88a4e969567399ae14fcf92f51b05))))
(b 93
(b 127
(k 0x124c69321c5b1bcbb)
(b 137
(k 0x13edb4caec27dc2ab31ce73e4415aa46a2e90a5a3f9ba8ea122129923c936d9f2b323684879aacd5204b61c2993784cb8526a9)
(k 0x3548d2f423666b85565a9b66389391a88a12e15997a76c141565da7dc2639e66c97a6d84d5266abbd3f31d212f40de311853247b6cf959893354425669f9cee12f552f7)))
(b 126
(k 0x1356d9dcf92f4d506daecd54393281a7c4f97a4486fb348d3d5034ca4ea90cd49877bdd6684976638384613bbbcd53953eab)
(k 0x3d5eeb31be1129120d0e5aaa48f0e13d4835a8415ba72976b3354a920d0e9f))))))
(b 94
(b 127
(b 108
(b 125
(b 196
(k 0x20c9746d1103bd0d064851b40d3a3331145d0d486ae70cd49ba527f97a2ce4286894dfc613952f48622778bfa748b8dd4d0b)
(k 0x4442033340d5746efe24cd4f142d671ba859e2b389a9dc924ecac5fe2e888c29484ec6d5b4d5110bfc44ee491a47d12941986a741))
(b 97
(k 0x37d5d06b51113952b639aa419249d22aaba56dd01071bbfad4bd3ec863bad6ad8bb4b857d1b45efeb537a1739)
(b 69
(k 0x46e8319424bd59c6cb752b0c73563e88a5641924a997a4b82f3d4975ad8358c4192f19958639245d0f42588a1739)
(k 0x76d4cb3424e131c46cc74195a59a062767f2f461424dd5dc450b14188ace9597f445995ae721763ddfc612020841765edfd6a1b2b62259a0c97a9a165d))))
(b 105
(b 212
(b 125
(k 0x8d9945350c774850331c97)
(b 146
(k 0x286bb13b97c452b484c9)
(k 0x7dc6440d6b1b0638d9e32b45d211395a97a65a12175098ca57050fb5ea066c87daf46ca76819d739a9886b7ce140e6a84849306188bd3ed1b2ec3624dfc37976613ae3311)))
(b 232
(b 125
(k 0x236650aa25acd0328e94b1c97)
(k 0x10908cc14ba84b1cc92ecd9124bd32c8c97a659ea12d034654d14c8b3d63e2f4b340cf932e56354d9124415be84af6226b106509f6729aa3b8799bd8e8692e6497a65a7c9da367d93663a0a6a992e9))
(b 222
(k 0x4645e96705184490bda98c224c444646f63a7ccb1639c9e259a1695b349789db9d1146e72659aae9)
(b 188
(k 0xbb3ed0331ccd41440acc971ea3b92e8899b3b)
(k 0x2029f47d2f59d1122257d3e6599b351055e872b1d3e2ea13153a51923672a767a92e1ad1b4ee3e4651f4b60a2cd9a18e49749154b41b4652f1862341)))))
(b 109
(k 0xf54645043618a752b3ac4fa5d390fb2f4333945d8898e4b822c9e3717c4b25e0a106374f84f98e4b08c44503485f62723f3e451418dd9aa116a3d9123b82a7394193c253bcbd4260a4893ec9)
(b 110
(k 0x1daa1414c9424fb3dc7b47cbb31d2b2220df50a3f7f186320d950a3f7fa99740c7958dd0932d924e8485f670dfd2b509ac5fd3a3b90654c46e06958ab8a22912622df395429f)
(k 0xf6df14c6345c893ec9727c0ddf684831a4e2e7ca1a55d394ae42126ed4bb347a92e1d28d27d39444db08d90a066d93e3d93c814e992bb)))))
(b 137
(b 109
(b 125
(k 0x37aa40f66adb2f49c97a0c79cd4d114ae0a6d926a1)
(k 0x25d513d49aaad215ed15464679c269c7c7997a1de6b6d9ba549f32b054b1de65693a4692e69a12899c27c9b71127a8598e67b42c1b26aba5e4b91131e32455392a4dd3aea705))
(b 115
(b 154
(k 0xab0ee469929ea2f534ac79a0a89a2e46d0cdb27695a7a75aae9c8d666b4c9c8ba558b1e4ca163c774e6572113b4befe758a4c153b4be56b7897ab6aeb58909e68da577f9c9b711)
(b 181
(k 0x485115693f150932b101a9a6a6d8908745356854d53154d5096993b7f)
(k 0x335214ac45b4c9f0d527a569cc446999a82a56569192acbb274db88a4c485562428364d5724e222bea11749f04b24aac20c4f569520929f24c6f50c46a72f)))
(k 0x2ac8492e35922449ce4f91ac726ce1274db34ccf24cf73bcad364eb374a1064b1ca98f863a8450b646b376227791946d2b55888a06a136cc94faeccd)))
(b 157
(b 212
(b 109
(k 0x9ca0a90d4d2b0de4f890af4ef184db66a1335272958c319)
(k 0x3c4b53cce1414e9354ab0ab4d92138440cc6f33348d549aac71a64d9269d8b19d3414651a6e9aabb24274a568ca3623735788d3485354e56354d1b3c65ebd))
(b 232
(b 109
(k 0x26acd17aa993f153d4ab079c15a66a936669f2549de709b741069c157a909f26d9df2b0829acf3699f2549de2f5054859a709ab39)
(k 0xdd2d4d3354126ad7996a5891a34daa739dec70d346952779aa8d99a7caec55855925534e456a42e9978a9a569ab4c972c50739c53505699aa7c9b6589d3418f847da7414e52b46cb1484ab335e2bd))
(k 0x3796230aa48d36cdd354ab32c909e28aa56037b4d5ae93c4ab97af42f6cda9956126d33fcef3e50325dd26aaec4649f336722e8bd95abe85956b3)))
(b 167
(b 97
(b 109
(k 0x20c54d9a6a9dc5306f5eb4cf538497)
(k 0xcd0ad7f91a4b8ad26de669869cedaa2b5424ecf525d92c73ac36df6668509ec669da7f94ea615b1714297bb48d3ccd536e221e2fb354ed3352e234f30ed46a766f26ccd355a6bd))
(k 0x32446d5a66a2e879929090620c371bc6b25ccd1f48969af4dd3bc279c27497a50952568f12a4ba3bd9ac71de5e9a6479d61d690b361618ec93b4db34cbd0651b9a63bb36a631cd3474613ae32b3))
(b 115
(k 0x3b47714cd3424bb33497037b1ceeef0ff5093978a1275853444a197a3e3c52ee5)
(k 0x2cd76ef26cad3b4d33346789b0ad3792e770dd8e75942e50a15d8ee659a65696adb03fe227d2ed8e65966759bad5))))))
(b 110
(b 212
(b 64
(b 97
(k 0x8dbbcb34acdb3742adde6dc5c356a66da56549def70789bd8e6d9a68cc14df049208fa46d42298ee6d841bb52b28562d1)
(k 0x4ed4237b45173dcdf1749125c1528950837b44c72cd363dc854b8bb0501bdb2895f95a699166f99625d5264942ab))
(b 136
(k 0x2764f054d43b64e9a85092636599e269996828629f069a247f4d93a5990537d425488da84d33c53f2b)
(k 0x2ae762ab1cad04bc152b2ac92bd2842228924492d10bd5f9622fced3ccd3354df364db2842fcde8da2295a06d124a7cb32a40b342cada656859a5ce12a60a48854b6da20f33eb4c8336c973453ecb)))
(b 232
(b 210
(b 136
(k 0x4857b1124c559757d35)
(b 127
(k 0x13e57154cb20ca90c422562569521428b0b12ca3e831bd3e489849d)
(k 0x13e9dafd052a4197174fbfcdf069b54db2a53e1ef15404bf478f765c7c26c616391e0c724a6c8f5e94255846e7224cec4161f154a53e3dd5265bc4214555f996153052fc9f47956b3)))
(b 194
(k 0xa13740dd47b7e568b95f1b65e9532b7b8cb689ac5e9ba95952469665ec6396654cacd57ba142fcc265aac184bd3be2e7b884a3d66548afbdcdf40d1778850985a21ef4334d1145dba9f)
(b 178
(k 0x1069f6c9debf0a1889623f91284922d114163806e578321d414f5668f13b88ab68d9bedd)
(k 0x4258f4551b47c7fa4a8fa371119990a22b1ce55f13e30892479ba166d327cad32472b1ca93be0a041d6da6bd22adb2a5ee124dd2cc8f2a53927dbe1ef3750d4113e4e9433b4e5a32b))))
(b 127
(k 0x1129b2868d9b695a229f13e58c911f68193ef14d4b33e656b3aa6dd10522d524fb2cb388b11254c453b1751f24444516418de9fa0850a2c9108b88a7ccb2ce5661)
(b 167
(k 0x4fd052b1fca113e80a5661474a912b77a3aa09c21c2a94ad0963a3c4455b95abe6da42a19ea8dacea9b7425763708fa7984adc29734d1d4f53ecb)
(b 137
(k 0x9f47cd4614f5270c9639b25093e5e8bd285bb2b)
(k 0x5e9e26591d309bb270e5809bab7cd4639661aae165d0424f414ae7609daad3689276b322c912841ca2945d2936d076c8834a65680a3a9f308c74748eaf52b25680accef3c51e12b47cd527475babf))))))
(b 108
(k 0x2fc97256c99b664a2a6cafe639ee8918e11254a2d7e1e2a91fcb34d5ee8b9421110962b530a124ad6abcada21b7153a5574ad3edd15419a9159a0a639d25f855a22c718e599eecf4f9a261)
(b 104
(b 124
(k 0xbd45d167095a9f0bd22d1d69bdc46c3da08234fa9f38509334771ca8912e1be5e95aa68190346de6729a670aa516bf)
(b 64
(b 117
(k 0x1e67290a449aa8b1ca504ef1bd2b394cd3dc9788a319ee44a12f145aa4469523799e9aaa6959ca9daccbf916ab8779e66aa2c212a145cece5a09ea4152795a3a4db1ceb)
(k 0x237577ba2e6f916b30445ab4149d168b99e55ccf6fa6a8ea5625deec7))
(k 0x2f6ae8cac666827daa6f91a56926f1394cd324a90c975a0a4f8a12257e7b9a6bd249668b)))
(b 109
(k 0x9e3d0bd4f92e66952cb0bd4f8366f99a8f12b6ea0a085bdd9a82ad73949d414551ecf)
(k 0x2a4cf11e196cd33c45a3d113a5522aafc9313e749ee68aec458621e87ba2d966f99e2a888a84cf3dc4f174cd0d35088a67a7cbb3a51ebd))))))),
(b 200
(b 181
(b 197
(b 159
(k 0x4942ed7bbf9b25cd3d2956c5cafe5991e0c36f2adc617eab6c8e722d7b330bb334bd316e2a6a1a4e9ceff)
(k 0xdf43c9941cff0adb45174b8ff3961a13758d6c719665ca64870bd82aaca764bb4434eb535924ba6621b0f5f93af10c96f9a2829ee7fb9c4159283855b1cb924cb37295ed3))
(b 155
(k 0xd14ca0ae337d291ee94b6c326c282aac326c26f9ee458ea43a1a5597e2fe526dc6c4dd625e905649666c98e6f8f7868f7415b694bb4969ee948f74a57ef125217eab2649d71972f9)
(b 148
(k 0x1170829a659b55f6689b686a532d0db5c9be2d52d8298af10494febf82a2e6c8c9264b529cc594862a64a72fdc6f9)
(b 127
(b 144
(k 0xbdac4b32f52929c8da5282e4c4a537769f272872afd1b434f982a077f)
(b 149
(k 0x29c1c6714c97a94b255b2749745c10f7f295924b8875393b2d12946e5a252838b82ba64752a48725592b111b5896a1bc653eccd4c94e9485ebed4b2d51b4a50edb)
(k 0x649b70517f96a06439929b9b6326b7e65034a460726cc98a45e5c36e0a81dfd331b01657f5b314c24e8ea53862accc92eca733532f9)))
(b 120
(b 232
(k 0xc94a494b7cd52a4bf45c324d337cd53365aa89e2578b58dc14a596a579665499af9)
(k 0x8db8cf73fd174142adc6599da66be4e73c4434f94a742829928d94e045b2532ed364f73ecab0d34c956f9335c771))
(b 113
(k 0xc97c926769365ea7ee336d0d2e446df25ea1af75341dadb34e2e1f2bd354f17b8ff3542666255be5c75506dc5e5a2354d8d8ff1c5177c9e37f)
(k 0xe573acd3f0e364872accc12e5b686bb46fa067390e4b99e50d035fa1b1b08b99a526c9c6f9)))))))
(b 179
(b 104
(b 193
(b 162
(k 0x324b93746997e61b8c2da7ce3c832490e5b6fe62b12cd88b1e4c92cc76be4833172ebd)
(k 0x3e517414cd38d0d324d31de7ca2e71aaabb0e350a52f31b2719665497a4f8779f6bf34ced335433265257e2e0bd7699a69e4e0ac5077d7cbf5fe2e0d92f57f5f545f26485ed7d7f4161b3b))
(b 187
(k 0xf36ca2ebf34d3b40c50ddaafaa26ca2e81bfc45d9a286ed37cd962a063b5fb470c5b89beb0a9a8ba069d9e60c577afd1734ea30f065dfabd879f23ecf33b4f95f9b23ecfd96871b64c9356076d)
(k 0x13b37cf35b4ff414fd25a66a629d9da0a95f966c53cd3b335de0df96b15370bf9bbcc2fe6f3b6cd8438d17629e616725189acaf5032e4dd7e9599dcfc6262eb697ebaa06b096d92abea6a0a59a7755)))
(b 118
(b 144
(k 0x974ecc50bac9a84bf06cbbd8ab5)
(b 94
(k 0x21cb51847d254451d5290b568a0a9da52228eaa105d8bb93cb86a984495ab153933ca7)
(k 0x8ba842bcf25d98a5d29c1b2a130ad45f96a4394e40c8729d427524a9fada9da5a1b7172fd3b0ef8ba86676f)))
(b 125
(b 86
(k 0x754ece7184f10b1bf93a5f9722fcc253b441857258bf40e2e35bc4113566c5)
(k 0x6168932b1419263c9e24e861a0cef2bca9628b33145d9629923cb9d79743bd723bcc57894253962129ca7fd2ccca76308b12a4b34a94e10358dfc79184a76889993b9729dfa75))
(b 167
(b 110
(k 0x999a73b2fd2545cfb3dc6ab14df0b32a5e2999cefd1336f89cd0cfb2cc9f76a2e7b876e5c4fbc57ed1)
(k 0x13253972aaa153b2529dabc2644a533c9b14fd2e50a2fcd33dd3b579749b0d129d7e5885893ad1599d4950fd94966aaa7618b61ac859dbc752fd3b3c4fd39e668b))
(b 195
(b 97
(k 0x31b337bb15611df3b45c5b4e73a90e78830cc52d5b25ee5e667bab6fd058bbcc52d5b22d5da16141b9606d1)
(k 0x7b9fb5b2f5173157f3bd3908b6c97a599a2345ee779c68bccc1665fb456a549fa6998657972266ed3dcd34ed7a2f4b90244a6a168ad4284872656a4a9165eb15b279))
(b 216
(k 0x6ea84bb3ccf7266fd4ed390c53ca765a8456e9169ca64628f29cb9c4cdfa96a764c87bcccfd62a72f1)
(k 0x1df295853f4cd391c66f97e7bbccac9fe72a673b1e2167293c53f3772eadbf47f9b281adaac87dcb666d1)))))))
(b 177
(b 104
(k 0x3fcc37197a4c5de59a533f3643966624e520a182ccd7aed25299aaa9f92659a4a7f9def917a999fe6c8a7b14ff585337787fb5475b657f5389fb54ff5da532d)
(b 224
(k 0x50bbe0a9899b2d3e5250bd415da92d555f0a198898af59a59877accb929d2582cfc5e982afa5a4c4e5769f211e71accbf2e4ef0edaa9f26998abd82ccd51)
(b 244
(b 74
(k 0xe52f4b35443bcd37da0a66cb43657659a524fd3754505394c16886694272ccd7aed)
(k 0x2ccba3cbb4fb394ef34c7696677c141de5d59b04f90b3829f67295ebd8bb36d0721c950b320da2b13ac50986779f2c534cba2ccb15544dd0559b14d32e51699))
(k 0x252cd4dd3b34d4f1be4f9c6929de60abe9ba533f3ad51066c1561aca66a385ec1537a7a532d))))
(b 185
(b 167
(k 0x7eb4e1eb54ec3aa5a789f2cd2bcfb)
(b 125
(k 0x1dee33fcdf0fd22dce78876d2ce73e65296c34f7)
(b 118
(k 0x1f7072d52d52d3b)
(k 0x10706acfede57a5218e5abf4d172d44cba1a94916a58ef41caf3c9ee87a76296f139c20dfa9f9e2e53ed3b56d3f3706aafdfa7d9426f95e619e6649f277872b1d3b37cef3643b6969dca61aab))))
(b 187
(b 173
(b 125
(k 0x78afc3f552e72cca10a92a9432d126629eed329cdb)
(b 104
(k 0x18ac72f493324ef364df55ca7206699273b41c2fdaa64a5afb049bf5a65fa1a7394ee5)
(k 0x7baa5933ecb32fcb94ec395da69932167374b4a72d6b63f4b129cb5738bf314b5284c978a7c18ac7769666d99225ab39d9ce1e2fd39cd372c1439d8a969f672a76c1)))
(k 0xc5334a7324bd50dfe6caaaed0e73c59b3341ceb))
(k 0x55bbd61334b0961354ff55a6ee32e431cffb699a6c9e67d9aafd13f6a9fe6caa22c26b50d4f545de9bcec284b3629d679850b1c99af4ef2cceb3ceba286b095650bbcd39d9b6192ef3fcbd31d9b05))))))
(b 196
(b 179
(b 206
(k 0xa8b8c952a4b918ac10f745eee1668f2d4b199b5c4cd51c791f01137bf862e0c4e97a598a63f9464a993a565c5492a62a2e58dddaef1)
(b 212
(b 74
(b 183
(k 0xcbb34bb29cdf324b50df5096a589c305304509665a9925d92ad7)
(k 0xf557ccd32440cfe649e273b5c3462e70c14c1068cdc9d966d73d505334c1228cb932711aeb1334c13082fdaf9b4a882af420d6a4e92e6694ed1304166d14199a4ab5eff33))
(k 0x5b52f22cd7114b5266f13fc9babe66932a70bf414cd5895e3dccd2fc9f415166498220b213056ae7))
(b 236
(k 0x12f20666a2e6084cad4753dced34c8b3360a14218ba545d3278e0d0339daeff0b19b9ce5a9820e769af549344e10b5628ea58ace0a1ee6c966753c46f9b2e72eccd56daf21)
(k 0xa94dd213fc699526f9c20eb8f2ff5ecdc141054ecd))))
(b 183
(b 167
(b 144
(k 0x494a75fd3b3842f6fefb40410699dfeba6f9ef7b0c1669ee4596a6f8fb18445494b537c8b599a757)
(k 0xbdae41d5a6c1ab61d59734c5c9664a93b5bbdcb5570ea2cd5b34c75bd9bef916a31c9d9eebd30cb52c462afe4aacef6f114e13ad331c63ac4cd5998a17baeb4ce5336661c49d315bf01))
(b 132
(b 144
(k 0xeb3122c0b163984df34d2d98ded7f0f7b29aa59864ac4a3304a57da7757)
(k 0x262f75ec534f73ec3ecc2c292a66cecb3bdd6d3f52c0eab1274a32a4a598916336c55dc2f51e5894a649465992ba5a5bc557))
(k 0x1f3312aee74a50145d4b0e2c3af696a96c14ec1d5f255d329d93bad81a29d29cb1496ca59a529dd5dce29d1717a62b7cb956ce34ece780b34f1)))
(b 177
(b 164
(k 0x3fca737d854dce54c47fd340eb3b8299a98a9733)
(b 154
(k 0x3ed57334e53b430696c16f73b0ef58976629165acc5774941ff254c5ae62a6e72a674b)
(k 0x1db7b55c61a964c54b7caae69898b0e929ca7db5cc0a67573ae0c34daecb881d656d4ceae277334fd2d546f699)))
(k 0x4cd513b57b151acced4b137789f2829be2767537e022529d98b871055896a60d5dcf25))))
(b 206
(k 0x8bbb45dd5f78b063bd6757d571b3ad1f5bc2adfa1fa872addb071de86832ed799d5d5190a6ea6835d626291e6f95653dfe3f01)
(b 242
(b 164
(b 183
(k 0xa91dcd1133abb5c754dd4d47c525666f8835256937d8e68813a6f99b4d0f37d7b05)
(b 179
(k 0x77c3cb933447e9a9ba66d1266df0ff969ca6fb5c779c26f9a705)
(k 0x12d0bd6997eb798e7099b05345374345be1a7f99a79a6f3b0a8bbce59daae8fa6e1beb92c4a70db47a5ab328699a5a6fa1abd0b7bfe5a1625ea749929e1a59bbe0b0f)))
(b 179
(k 0xbd304546d63f9f664cdc1df1799a9a949ee2ad174ccdf3dde20e1bfb44b33fcf74a6cef5)
(b 173
(k 0x77cecdf1337fada2cddf0526e8bade25abd0bd96dbd0d82a52ed19a2ccd33250d2fcb13360a5c896accbb2e4ef2fcb16bbc53f545570b3948f74dcdf484efa797e16737434b1294bf326aee7)
(k 0x4dc47da27f9e73b34d3f39d574a5512de949a696a2e9f9da78bec536aea3a66969d62f5835348ba66a3a768697e58bc4c35942cc64abb6f34e3eb4a761fe835b4cd8bcb69f05))))
(b 86
(b 164
(b 167
(k 0x18eb1274a72fc276ef4870ebbaae166c77285eb4ce18da0c46c59bfaee5c93a53aa53117a0dec746d33969c26da3e5c8b9274a73161a17a9d314b929e436f)
(k 0x1cb1f2e48fa9a6c9da7da4a90aaed1077c850d2f5560f35fdfcbd8fadedf18e6c9fe8f8db37cd38d97e13b96bbe1ed7))
(b 212
(k 0x46d7e8bbc49934cbd053779fa6487fb1cd90d97e9ae7bcdcef878afb0cc74dd1b3261a0d124b355135e42e7)
(k 0x83a9f9760c539ea83aad1b1721ae8f1655fa7882f105d2acd33c53a0c3052f4ab62972539ce4c52539c559a6165ce6dc3d1f6b88fb64bd2acef83a376f)))
(b 164
(k 0x3cc851f29d0d2c43364287a4ab7a3edf02f642cd3beae1dea7b79621628daaeff05)
(k 0x47d51768ba1cec10efb5a2f51b7c1c0ef4cceb1b7aade24a5d3ec3666e669563ed335457a60c6c9b9b27ba52598df609de6bc3dcf57)))))))⟩⟩,
⟨⟨(b 62
(b 186
k0
(b 222
(b 94
(b 108
(b 127
(b 170
(k 0x4ac31c8327e469e9ea4b6566a9845127425d0a0f7638a41b3ba3715)
(b 178
(k 0x64d2114cf5444971da91a9e829050f73b25c9da62cd9cdec1dd0b150774e98e2677f889ea1de8dbdd2f2b)
(k 0x1230e13dced25d0b3717a4ba828a8ee24c1420c920b9b24e8525ec441250614141924ee5493acd)))
(b 157
(k 0x5d98411a2959a424b946309eb190bd669e6709b66a95261d4c79a8661884af4f33b9526a884b1cc34b9f270a42e9)
(k 0x1de50b1c396a6bd36c599de25d8e709ba1fe97af4ef184c9334e12cd0b3753f05)))
(b 96
(b 127
(k 0x272510b32797a390bba9a168ca568aa5e638db20ca125d66311535d85094c373c5113a5662ec772157a29)
(k 0x77aecc314297852bd36c27d8650853234f35ea2b0504bbccab1bd860526f2357a8a8a930c9f1ce6587214a3576f717a88a0a2cca91218aa0a80af4ef36ea685a56df))
(k 0x284bd222689823ca0aad1dca3070a345145d5a4b9925d942479468a8c123ca32ec0a632ab6f8a328413f1d9e45114ab5a265)))
(b 118
(b 146
(k 0x16ef727c39e2a5fa729592ea3104591412b53e499765094694952958236e13b56e9f08dcad4170ab4a3355ee0a373a13150b78dcaccb1e459d3e65d05a287)
(b 178
(b 84
(b 127
(k 0x95952b759d1553c8aa56a7a8c415ce84a368aa56ad0635b9069da9e4998ea1)
(k 0x1cb3b36d0938446e568ea9e63a13050f3b7a2a768ada7aa6708a6c8ced4b656f70a9708a7c353d4ece15b8bb36dce16f3d4ad1d4b56655a12df))
(k 0x1bf394748ea84f527c9ca0e2b43509ab7285ce95a8c411645e9e64b9055084152ea1224f30ad468a4411857eab))
(b 234
k0
(b 210
(b 84
(k 0x27e1f93332c4868c6d6dc9a6e94a621bf7f4c4d1bdc8d053d5870709253e3cd992a5ee5d9230b41132da3411b68288345d054f9524a52d48d312a5be2b29f246a320c792a5a315)
(k 0x299425b93ee71425b898c55072a5392849a32a8d410df9192f509ce41d233854f39c293d4655f99eab))
(k 0x509475f14c8c5f91f393d52153c87344610509655643d0416f5f4785220850e4c25ad1c99434137d0f15)))))
(k 0x5ecf4a931cdd23d1557c9697e6fcad2304553e82accab404a1588f24e9152ad1f53)))
(b 210
(b 127
(b 94
(b 108
(k 0x6112425ca22493b5903b9241b0a58ea914f4e8ee92a0a80a3628b340d5aa3b93a09e9d2d4619dc42808c6282c30fd2346c922d42a8927747cf51fc5283)
(k 0x8dab4c90dc5130c97334c72ecb339c8129e288f24141cf059cdec9cc2c0dc765490741454420155a9762f2b42f46e568f25494c5998e7714827e0a88856b52f4972cc770795697659a0c629d))
(b 125
k0
(b 110
(k 0xa4612248d2445127c492a4418fa548237414f52541d3bb886e791446b5096449846b6d525990630448d11b886e791454287142b122a504cfa2aae95c44682833cade9d)
(k 0x84835b8f5465054b51b5047929e8aa46a084283568bdc8c373d52d4546b31d0506e3cd0552c1))))
(b 137
(b 118
(k 0x738ca3ea3c59029918b2679ceab2324fa0a7c966b7a5a55856b6cbd27cb7918799c3234555287)
(k 0x31cab0838aa72759522728aaf4eb142b31262f9061499ea93cade5bcad13343aa51eb50bd55966509062898e20aa93e4ef36c4169e90890c45058aaf53a99))
(b 117
(b 110
(k 0xf93bcf70ed7c9f66d9e6729939489124e7624cc12ccef2c60b5922e94a4a182972742c93a9322636b795c2f53a13eb1309120d926126eb09d759c2b3184c1224f283)
(k 0x19aad18e4cd1b2a4f93b4f339cef4141daa13ccb34160aac8114f3ca2a8f8fa49a74b1))
(b 157
(b 94
(k 0x1455a599946197a599b666854bccef2f4c35da740bd90b34c7469aa54986b1)
(k 0x1b673ab42b08d27cbb2b9665052d2252f3b5212ed1546d528733424c2b479064888f246a0a2a8746d520b27d39d3eb504fa3d7a5995a6196e65a742a5666199ab1))
(b 167
(b 97
(k 0x13b41454e90ae154790c506549c275ad4285868a9c27382a4c214b1cb3334e1589d6990521425ad04b26d99e5b850bbced39ce12cd1b4550ec1)
(k 0x15a872f49923c9d2c4eb3bc2d532569424eb1c0a5326090e588c2b791eb30996395a6999a1deb52ccc170a36265daa9))
(k 0xef06db05fe6390a5ea1a619aa2bdbce52dcb10e5a0a365ba0616323304b73c5df590a1439966399e05950852c1558a136d6a5b89958a0c15ae56097a6d962cd))))))
(b 146
(b 108
(k 0x30697a7c88a2e97a9e94ab62f52f2568da5f39137adaef417ba653d)
(b 96
(k 0x23261bdcb32f42f683052dd3d14165afc53d32aaa0a8ca7a17659ab61763188a6682d1)
(k 0x11ae701253e6895250d07320ccc5d5a5995250a0b4197b060b7aca7c8d284a90ad4493e5d87bc6d523cb467a872fc99)))
(b 178
(b 94
(b 108
(b 127
(b 200
(k 0x13d274594dead9dc31cee4dd3a970cdada364baa28f89753d3b031e60ef3b45d066653b11)
(k 0x88ced513351b081cde2aa899a3bcf4f5137a3a0a09bc0dda84e4e774f13d82b0e0f38899b3b51d8fbdce4235523b9de12f834e8974b456e468dc0cf52769cc45072b))
(k 0x16663c14d90ef2f732709b6619aa22a54acccd9e8c73569ef7))
(b 96
(k 0x1429f2acad2a4bb30c2cc8d5e9de549866dbdc5e97656a567598659ace10314a869e5ece746d2b4dd0520a59b3b3d19a82a2a9ba1695e0c4ed55576f6cea9a95b068dc4672d1)
(k 0x829a2ad0d17a99507)))
(b 110
(b 198
(k 0x14283c8c9d21d050bd4eb4cd10595f91e6f90e54887609a31b2c421d7a479829d8c2589a2ed)
(k 0x6fa1d8f0795f8ca58ce4d1276c98ed4b52b4249d344b1c1d3c4168622f23d0850a74b113ad121e227bd042ff4244505439ee68b1e7a83ca76bf53c31154eb23cf74ea0e1dadd345635b))
(b 84
(b 198
(k 0x4faa4bb30ce72ac20dbe829ca6191a54ab4a116f4f92e3ed427686dbb552d1)
(k 0x1bf434ed2d344a11be84850cddce1a2ad96d3c2845553f1763d29536f6a19ee212490848d1096d906a69ce8bbdc284e74243d4f95204b473341))
(k 0xad134650e75091a91a5656aad073d481))))
(b 108
k0
(b 170
(b 198
(k 0x5ecb48f2ace71ea4ed050a5568b9be06dbdeb29f2a45495adf43b04d10792ccab328bd27cf732cc730c599425498f053d40855a5d8624b45340c9759b453a99)
(k 0x206c1264c1d3d5b1bebda0a2775f559964b53a68ab637c6f96682986699ee9d0d5332b17e7a93229aafa5a9908dab5865de0cbd2fd3a5bb3339))
(b 110
(k 0x345413d45937d2339c875bc48c374522ccad47af90eb7ace2138f39e7213b68c45234a51f3de837b04b622c7c14f7a0a4294847d7c873442fcd112906288629d166575b)
(k 0x2b4cb5f0bf958b2ab2044ae9ed0a1c6f86f894a120d0e5fcf427b2b414ca7b9a27a941222a784e45218b7d0530cf795dec416564152bc9a22afcbc2422995a1e8fa2e30e0b3d4ea655b)))))))))
(b 127
(b 108
(b 94
(k 0x639dc25d8e319ab0513b639f66aa369f0bb8c98f2b0419bdda849b27d9166ac4446cc6469e285a56178631bc51dcec742c968c697a32a0a5688a0ceecd)
(k 0x9c9bb1148c82a3642a2266851c9799bb53f48d0d4b54d9594319))
(b 94
(k 0xe160ab4bb1f651860bd5194155f58d0b3a4506becd3255a65)
(b 170
k0
(b 100
(k 0x2b43b57b7388abb55343adcbd13b8aa720a48aa9e4ed2e56b9d2b14f4ba8e8aa3673b0eb3ade83a1e32c157c39d6e5692e27b154bd0e6aa9ee9)
(k 0x1b663ac8ae41adc76a067092e1335bbdd033863284aa4bd091a992e5485925e3263a841e68221acb4253d455073e5d225296c554f29e98a66928cb94d06a64cc82a2a8db9ccb4250328632ad)))))
(b 117
(b 118
(k 0x3e4a13c41327cbd2dd1d13b9c89a838832dc97395ce95a8ca911b77a7a2cb1d11b4d91a9d9ab41385d2669ca95ac623aa125d03104e741e32888f313b2c89a32d052f446a6ab)
(k 0x2cb2c6ca468ca9e839d265a3a61194bd0b2748832f095c64b28eb74779baa9b3c63870aa4896eac49320e0cb1939d56af962272958a4e74bdd24fa8cf1))
(b 157
(b 108
(k 0x1cec70c37495642841ba57a1fe5366a649b2dc3a4c730d1b2a5328d3c40eebd3bcdb3d4974c9aa5b9e29f)
(b 118
(k 0x1b68723cf10bd7dab4992accf16e2084ed76b736ca92acbd3550e2c99e9f0b773842a1ab7070b6dce7c9e28dab50e14146ccaad4c870ba5568d)
(k 0x8711d5b97a37a3261ac69599a3759e78aac5d97a4f852739460bd559d2669955a99)))
(b 167
(b 97
(k 0x1844121ccf55b1c21d16bd3c4b732c54dda6a9ce569c24c99e4091e5196e31c16f537698ea13a4506a6e13550ec1014ea64baf4849e650b1ce14c9bab1)
(k 0x1c247ab4bd3346097a149529922c6097a699de44aac1daad5e876b258eb1))
(k 0x3bce555946c72ecdd33428516bd36ccb2dc5095a5e99e779aa5d9c26d96e394bb36c24dca2d9de8d922a1156e13550ec101bde2a0b94d546d32078cecee4bb1ccf779b65b9d2b1)))))),
(b 206
(b 124
(b 188
(b 109
(k 0x355563d90a1e8aa711da7d8aa799fe7c8ab1bca3234970b9b48f1ee799c2769f2578bf8fe87338f93dced619743e65aa6a0e7f98624af93ecf33fe3abb83ec7e66e3d7790833aac851763665)
(b 119
(k 0x4b4f33fc92a1a94bb4485468dbdd33)
(k 0xf971b44db3cc275a31b23c928fa478cb0d23e7f9ee66a5a869b27988fb54e328df6af1da8fa1a6c821c2f551fc8f8da66529921db1b4fd0d4a4f9364f74cccab7)))
(b 180
(b 66
(k 0x6688295068acdf6578ee7f986186ff42452a8a96be4f392da5310d5599a2619b2768f93563e23f515b9ff4d1a65790a619b25f9722bc9366876d1cff55d6f1b)
(b 58
(k 0x11e85325133cd3b2523e5313fcf33ee3e338733fd9a9dabc36e4a6693e326763390ab31257f9297d9da9883fc954d46cfb3b4c9b68b9d3676b7)
(b 26
(k 0x2cd06469862b50e4f8e65d1445915e35956669724d8ab4f92e509c45f9866a95611a8366816c9e41174395b9f42346b3ed935783e64ab3559da5c97e6182da54ed21d6e6d)
(k 0x112ab25c93125499666196e850c955972711567d21c8f27ccd1aa4897e0e2d55599a42a622768f274875b843a7caaa4cc91cd865d))))
(k 0x1333fe375f39c5353faf9ce90bed093cced04fa1c93224592acba3883fd6e669db254c447daafb3cc2e0c959c851f334d930d13384ed0b7769423295e61a127dc6e8b07)))
(b 104
(b 112
(k 0x6d11b728ff30ce51c4313e88db24c3394da47884b946982eff32d054f1da388ff394da4a4ca47a131d)
(k 0x3fd764930c3123c6191e6a9d6b3141498fe4f97e5d98a449d68392a438e247b8c7d11bafa3a2c90e1934121cff3e4b10d55f99249c74da3547ca1211ec924e37411f64793e7f92666a131d12b7465))
(b 144
(b 127
(k 0x59e368fa4b2f0e52164a94a625b82a53e4959cb741e374105b9a72e0d5cbaecbf3155f30c924852d65d5fb3c54af82eade2a98a12a28caa3)
(k 0x252a33fcf923623ebb39492a36b7979860e58b9ff971f2979ff1b53e82334b32dc40daa7cc7e2a0f95dc7c12ab32aadc9f4bd1ed9))
(b 66
k0
(b 125
k0
(b 84
(b 111
(b 58
(k 0x14a5b2ccc336437dba75895badb254be46928ced10a6183fb74b33646956da6688a3364b37688f53c4a5b299a4a8bd052b28df25d)
(b 34
(k 0x46cdb4100c7252db4c2e1666d365f2dd3b4e31523f902619da4923c6e94f0ffa0b75a6688fe126dd23df2619da5d)
(k 0x44974408818db74ed0209fc3d2e8faa31f26e9a26194676924690dd699b268856e3ed12cc958928ab65f2176492cdda6d)))
(b 119
(k 0xa0bac3aeda1244cdf2eb6c9ee949472b38c40d09758926a87a719469f)
(k 0x3643cd66dd124eb28c3e42f2b23c7c9aa1aa7f2bceb0db6e91eb328c1b5b270aa4249ba51b463e5d1aa6e8dd59a120636ca3ca32ccaa852367f9e6869c2285aa9f)))
(b 111
(k 0x81598fa348ab1b28c8f0589fcb32063a5191ef9059a3e2a9ba621666d8e972ed)
(k 0xbb154ed30c7f97e2a9874506d23e3a2aacca32e5150112bb68c748f28df222abb7682044add59d4f38c5d1549d28c8f599731f))))))))
(b 218
(b 124
(b 188
(b 181
(b 50
(k 0xf9b2a14933cc294937ca7e949fe798f94fd0ab307b4e8fa4fc7b4794a43adca1a9a24f49535437ca0610e6b23d27276a22b67eaf)
(k 0x156932747d036acd5644849abcb34299487093244e25f9365690e137511953f28d6e17))
(k 0x1e6ab1a279a4a828b3414d1157297684cd6eed3adfe1294956693d2537514d10ca499fe68ccdf31d0f96999a6c9ee1f2712ac335f24b8d3559156721))
(b 210
k0
(b 180
(b 50
(k 0x76c14969e6989ee84a4eaf15b4aaca3e64e98849a54895254582b343266e5ba2668a3e82a5a94a62579aa23eb72ccd3324d54a53712976d7caf938b3214afa2bec3b6ae8fabe82861da4952be8b3b)
(b 26
(k 0x3b4245564a94a6193eb787cacc7d2dc933fd9b2503e59a7d2beb7310932cdf28f99a6ca127bcec1f53e4a849a556e57a8afb0ed4a91a579a266852acc7f388b32bd0e3b4fb2bcfb05)
(k 0xa524ccd1f49d21c849da7da448295e4a9da61922515050bf49eda4b966699aafb42848b4d56113053e5331f6829f3274c4ff5dd9a65)))
(k 0x2dcd14c4f344ce1424ed0346a2fbafa7698c9d05))))
(b 104
(b 112
(k 0xe2768e54348f3347d9287fb350509371b962f410f9649ee3fdda61a124782de82ff425cb1d)
(k 0x24a959b4354da6186fa1c2ddda849b526e30b22574f23c31474da209d638acc651f28290543529a09e6a2892be4f31ee499125993e32b4ccd4263add))
(b 144
(k 0x22ad1)
(b 84
(b 111
(b 50
(k 0x95bacb35044c63a8aa82dd30c3dd1e719521771f6893b3ac8f3956611f1d08f2d8db2b454dd6cbe48f892549fe599a2ed)
(k 0x374eb30c36a8259a2af93b44add61e71d50515415ba618d1124599b2248daeb24c6fa827ba2a6cb75f2092d928dda17))
(k 0x374b33aca33b4125a2599472b23d090fe374b32828f10d47cac8a51a146aa1276a7c0d995d3c2e229154ac4571892a7d2b40d0575946c3))
(k 0x28e98894ed514b730c3e4db15068c165a49a7e989ba9996e0dab308522ae4dd2de4a47d040a79ff2e6d68a1207f5fbe5ba6698608112a0a2cb743750a829b4555991f1d)))))
(b 62
(b 124
(b 188
(b 202
(k 0x29a671265595f6509347b551f05c769f20da0a3393ab306f43aeec3)
(b 234
(k 0x90cfd0d09fc3d333fa0a7ca3a64d5c61a7e5591ab2a1a9d9aaa8a8f5f030cdeed878ed3dcd9869f367)
(k 0xa8e64166fb3b63682a1a87e4c47dda879869dd9c46d3b5f0ed9fa86094c9d19c223eed46ca1c37276f)))
(b 180
(b 212
(k 0x3649f8de4cfb0cd7f9e62cdf63da629dd54928bf2cd3b7d9fe768ca7f1a6849dac917e9da427f8a3cbd593fd3b1956705)
(k 0x1052dd3bbc882e4d1b4f9053b5876f0b74867e2dafb1335b98696c6d1f0c394c172698d6d45))
(k 0x7bcc4fb44cb32367d84a5443ee7e89a3e86dbd77424ff4c53b3b56766c27cc3879e6b39ff9383889becdb43521365251b2599c238c6c428f61f71343cde1fe8ee7abcbd5b)))
(b 144
(k 0x1b72f23c8d9fec9897504b760d6f0b3219be4be4e5e8fab68a91ed9154a368c19b1b9796ebbadea3a3e98a0aafa0ec1ab651a2a2aa9ed1)
(b 104
(k 0x3551ebb30ce52562bf275bd2b53d5347a8ab3057b854f5bd2fc98a7ab79355c46cf9c9b24cd8ea8a06d2d8fe44abc931fe0946d266891fc8f8da4a86a1eb7129498fa4a95f47b2682dd)
(b 84
(b 111
(b 136
(k 0x10b4149d8351456e3aa7a2aa288dc3d053fe82d31578e869c94d9a0a8af9)
(k 0x204927c966d11da7ba8c8f07f59d4f769f2ad88daecf953d5b47b6459a9e7ca8ab3aa69383fe1ed32cc16727d1a8a9f9feadc6d0d34682eb))
(k 0xd375aa4f9424f72249f055958da4293e2a64547acca79d62ab44a325eaba9e8aa8aa0b742564fb449251881a7d2b385454250528dd6c3))
(k 0x6ea1393284ed30ceb0a0b74fed1986d108db763aa09d6a28aa93acca3)))))
(b 202
k0
(b 242
(b 124
(b 188
(k 0x23b3f43d1f5443ad6e8f843c9d4a8d99a3888fc9cb34287cc9d5f670a24150d1951b4e87f9f282c74af434e2294af43d5c3b61a7f9660af8dd250d34533047addda819f657cfe4f5f)
(b 180
(k 0x46d474142cc8282aba50d3f63ccd5be36a3d6c2dea29d956a39fe6693b51cff82d5c49e8e999ee84947829867fa7e12776d1d434ce3630e775f)
(k 0x76add512acc32bd574151b02ddc31b43ebe4fa127cc9ccd)))
(b 104
(k 0x62b54c3394959d693abeabacc479265bb8c939d63e53b2aead97f1b3363a15b79c75092665d93e6497e2666d5991f1ba0b7472a9e09f5b53cf95be3aa983ec750d11a5b9fe368e31b23e82b9)
(b 144
(k 0x59c3d1511b97d055b55d5f4148f)
(b 84
(k 0x8eaa541344a78d659cac6e9426aa7c27dd6c329e95966ada5ea087cd052b49c9f30dd64ecf92bc8ea5e0b342896831b6e846db34160d3b4551d54d5b53d1eb7)
(k 0x5b9865c967413352147c0bf6e976d1364fe6698675840b746d59c748f)))))
(b 188
(k 0x16d5ba4e49a1a4f9a28738caf862e66b3a36b7acd033885bd6633438ca1a2579c48fa3647d3f829a270a0686d7c8793b2c81)
(b 200
(k 0x1546182aacc9327d5b1245b64e8f5ba1cb911e354bf2dcc96e9ca24c8f5caace7)
(b 190
(k 0x8dbad6711b758fb1c51b57c6949d976f082a371d25596249022a9cf57)
(k 0x4cc46ee666a0acb124e307dccc19a9520c9529659d6349028ad6c8f2e451cab6581a2fba3b2ebe6e82ddf6a893e66b2d052aeaf2739d67)))))))))⟩,
⟨(b 132
(b 206
(b 193
(k 0x6aaecff395312fccd36cdf3bcf740c142b14b52936e42fb4942862e6d9067b97e156bb28ca71f521254c536df31b0a16f9067b9a663a06f3)
(b 183
(k 0x25afb50cdb47d173dc71a527f9033ecff4a5662c52d638db7bd7445d62a4a06949b6a69ee1df4d4a453bde5a851de8198e7b9b62c4a12cdf6d1)
(b 163
(k 0x46ccd0a6c7d0696aeca11064aa5e969427daccc73bc5a9424f917589464a8bb2cd4ed1)
(k 0x1a3173e4db284d304be2aef4a62e81a8680a3e98877d0cfb3dd038dd643dd1b94a3e18977a5315968d146cdf3962f47))))
(b 242
(b 179
(k 0xf70cd8b9be7ba9a819a664cfcbf3e4830bd7da065fa3f3708b2ce1ea39c690859bfda2242b32fddf431767d99a699be779ee3e4ef50d5545d7e3dd4334cdb1667bbe468aaa77c5d0733)
(b 173
(k 0x72a8ea69b6995741df5d8b9e66da4231c969b66498e8195c63aa477b34954ccfc325fe799865fa427387fa0c996d848b1ccd30cdb3ccbf77d0c285de6d9926a9ca1070336de733)
(b 161
(k 0x17a779a3213fc8ba06ab9fe96cfd490bd2ce42a79fe64cdc25b214ddee509f28b8ef6897e64d1c2c6af33)
(k 0x4cce508399bfd2d3ccdf3bd473dd03081d754317a72c5e9e668a6af53f3bd37526421de90bdd1f45e8f15))))
(b 230
(b 161
(b 127
(k 0x1632140c20d325aacc485424f94675)
(k 0x63c0de6989b70f050c5dde64b140ef96cfe2e9ca867ba53151665a9ce5589cb1c6f9eebd56ce34a6ba18f613dd572ce6617ae728466accc53048b2aca52d53321))
(b 173
(k 0x57643310286bb17779ce3bcf3396073f1fe799b65e9be1b6f333555485df430db7999a77aaa819cb33)
(k 0xdf45ebb013dd03335510bd3fd33584db346ba31cdf2f5613e4ff66cc4e51f2aca42576066d95d4c4ef355297b9e645dcb15)))
(b 110
(b 224
(k 0x6ac5c1f31740daa649b61d4c97faec2fddec53942f557a19c67bbcc8ba668fa06699f67bc84928f98d9ca98a067991b7b8a1c5df6d1)
(b 176
(k 0xef1037788339cf97ba4264a1f5d3ccdf07bbe68e81c6c1bf175e8acaf5de45d4353da290992fb)
(k 0xf92f4ff36ce53cc45d667282ccb2e37db445fbbc87890c3cf3aea6243dca166bb37d033dcef17e99bcc599325094e4fb463757)))
(b 86
(k 0x18abd2fc5fa5eb12e4a70a15e8b27394e5f8e72541fd7e6498e66965625cd5c284ea51a5e6897e2ad8a5c8c5538b36f17e51877ac4f7689f66f93e0fb68ac58e0f7589d57a6297315)
(b 74
(k 0x25cf2992ec8a97e5da8d0114d20d7a1432163aac639e67b93e8da027299a518e546da2b10b155576779ca2ff5768899404264a71b574954b50f908fb564f73bce543e2ab3)
(b 176
(k 0x6fd6c4897eef40cc70f758b9cbb0f93f9de879ca2656b54642b3)
(k 0x1fe8f87a4279859aecd148637431ee1772131e9a71cc46d99e519265592f345067994d45d43330952c8d1484bd58946559767997357))))))))
(b 125
(b 120
(b 142
(k 0x121599dad13250f3dc242b34c92d43556ef)
(k 0x59b44ef0d190a66a0a1e8d94e29cd146ced3e50d3ff272911b2cca711b7da7c5b689824998f1708abe5665d95e5488fa594e31d152cc7f3b420d671b3ef261530d3bcf952c8b29e82f7))
(b 108
(b 157
(k 0xef86cbc40e3686b44db1de8b9b715073b1d3253906529155992321)
(k 0xef92c3492c0d473b5433ec2f5f6779ce59c848d94e50a82a5af621f2d8a859bee432909f8da0653972639664a51b12976a3650a0d0119c7d97a4facca717fa08106cf938da4a809d5a317))
(b 144
(k 0xd55e68e4c8a3aa6425dbe7bb048b252549a245966a7)
(b 60
(k 0xf7284a52bce323cb310d948769c34b5fae48b0bf6895e619527b972599c677a2a2cd16a7)
(k 0x12a12955b852f3dcd10df5591ea126a2a11770aac990ab8da1e5ca2b933e8236c13bdc28a9148b52d4e1c2b9304f72ece32ccd112970a9d2f454835f)))))
(b 118
(b 187
(b 120
(k 0x37c8f504bf354e139d1b1c27695650d2ca71266aa1e7b98e20dda106af2a53343dc393)
(b 99
(k 0x3b4689c2af9b653a0f5d39c495c281abc819e676d2c709da819ab1b1078da0699a1e73a42fb)
(k 0x104e70e1549155792a3cd1543ce546caf59a1c7d166bd95ea094acf16655a0e41de67c9a28a9cebf1c26d906738e11bcfb10e833a9ba0e696a7)))
(b 157
(k 0x39cd2af2d4a51c25998e5f9765c94a53a3c3cd8e6a9c2598a5b272f455b69f073c54fb27db62557e21d9e2bcb36294abd)
(b 137
(k 0x3cd266aaccaf294c712da5a8e16adb434f99985fb553331c20d4ed12a6da4b4f9486927f0c57c8f33e5668f166afa43391da96a1e818af64c8d344db52e1a9f1b67690f4c61a909e6bd)
(b 177
(k 0x3e4db384e54e47c9c27f98e729b68f30cd13b4344ff6a9da46d413eca76d820afc8772a7c43d6617f1b7d9ca12ab346cd1315dabd)
(k 0x14ee12fce73b5392f476a0692a3e998bf3b4a531eda316721daff43450c0ce74f97b4d)))))
(b 181
(b 142
(b 120
(k 0x46d0d324f30f3a3a627c9937b0ed5e9e67cd2c3269a798bf7c956579be8b9ef41)
(k 0x21cb334cbb25d0d3ccab0875aa9c405a255afccf1765e9928da1a7b9da206c7166c92fde614f011ca79acc395928bbb5a2b1))
(b 157
(b 115
(k 0x504b953515121a5a9e87a8e79a369ba67a1073cbdf651e2a8d91b589e793)
(k 0x314b9172314b129c5397e709b79317e6d962b93fdb45ecfe53b4222ad13cce146cff1e68d8b6b1c998b5b17e7fa1a6d8c7315e69f))
(b 177
(k 0x9f455410a780b44b90ed6d9ca5f9a66f8629626dd05f6bd)
(k 0xc9d0c51f26122bf2948331eda5051b49547bf9fc4397e76af418aed96a1a729925f96681a7c4b5e68d97e266a0db4dd2e61a20edb43d03236a097268a9680c369adf))))
(b 104
(b 142
(k 0x43d42209ca69d7c13542769ca86883070ed31d42870b340d76769ca0bb81c3cb32fd1b798484fec7206bb294bf7794eb1121799a67c85e9668b434c776896bed0f5047f2ed2546ddec5)
(b 137
(b 120
(k 0x12d0a0db61a909f664c7f505dec719383a5a9099386a2ebd)
(k 0x531f41dddebf2cc8d34cc9194a76843bd42648f3484fb638f31dd7a59a1c8da1e70877b852f3cc655f8778a6839346540d42698c92e54f5f))
(k 0x3b4a134d210c9c1d7e53972f30bf63a3646d72e111bc9a96a094ec5070a7dba5f94e5c91e5998a43ced315553e5215e8bb28499afca70fb96a36c52e5df17)))
(b 97
(b 195
(b 157
(k 0x574fb2665d98aa0c6d25)
(k 0x40d073fd33099b863646e067f9df5724a8aca4106ed8d9337992aaa976628ef7daf6e30997da828d8c346cef3ecff2bc5e96ae54183b682d1455ba46ce52f4b341cfb3fd2b17))
(b 216
(b 193
(k 0x37e030d3dce5117779ee7fa52729c30f2ae94bec3161a58a52f30e1aba52a1966628b7e05932562f1b)
(k 0x40d173ec25b938ad3d1b11750e3679a4aa5c1c3863694a06969ee79a4aa5a02ff02658aef434f346e8612b7b55c192e3549ee8ba5b9304171aae5f9ee8bdbe7f0f))
(b 120
(k 0x14d4a4779fe7bd0d4121f2d0d16a9c219f1b3ecaf52d932fdde76c5c77a966f9ce8d94e8091b43d29c98f337cef346830d)
(b 108
(k 0x1e6f73bcaf46d0338ce50bbac9cb1722e1df174b5314fd29ac90345d2d2cca57f8e546e66d1)
(k 0x282a168a5ab5395332548ab9d0f1a2bd976c992a72a6643d7b1865d974e74ca9664d4e870b32ed0e2ed7f5a92a2ccbb539c707)))))
(b 76
(k 0x3ed1503aa557a5c9df170fb5097ee3041ad4a52e5da236ef7085964d0739cc55f95e22e92ab2ef4a566d111b4857a7097246cef689e62f6a92cd8af7)
(b 157
(k 0x34cf32fcbb344e13b52550424cef689c2699cf1b)
(k 0x9cc0ced56cbd3bcc72d2aeaae92a832913181a3669899c6dda0b363c85f6e30e32f5da5998a639de5c8bd394ff18ec2bbce12b8c7344bd6e859a2ce15ed2b17))))))))),
(b 188
(b 154
(b 162
(k 0x47c485e6599ca8d9f3493445fa7c8f11f69a1e6f90ea79caa194953df6bd08750a424b962d9)
(k 0xef4cd1f090b1d921c57e1c51b55cf31653350b7c59aaa12ec72fd4379a7290c1481b268da9a82aae8997ed1))
(b 104
(b 162
(k 0x64a5ac72a50d46cf908db4ebeb7a9ebd)
(k 0xd34348da1a77896bccef3e50da68f957d6756e762dac1ab686c6eaedf2ceaf98a708c534e9eabab7050715f882509a643879d9d8a90b8c2cc45366ce3098a1b2c5354bd9683cd7b6753cc5185a6d7))
(b 84
(k 0xf33454329cbb3f4e11be709a26c86bb64df1c2d138ece35ca12f4ef1e6b6a0c6c6caaed1833b45054eeb660a82f90795e91e6390538ca1364b6284d73f666d3)
(b 74
(b 129
(k 0x6137ca138c5eb5ca70bd2c853cb2bd394f932706fd)
(k 0x35f073b25d13414a73f43894e3f5ae6799208a710c1344e2611e66ba0a709de9c9674e4fb68e0c38a0a709ae1bf053ecd768d6d431b0fd29d575f976374c16fa0a1b2a12ecb32fca32c5a2f9))
(b 64
(b 129
(k 0x9f9f259a36fd1f2e3374a937d0535c8e98a509af5b)
(k 0x1beef3744b6de6fa82d90df819f6d10c5c192e6b976a18a10c550b5cdf414e1157779fa82a5cc98dacc315c67eb06648b3305be18a81a84b168a0af9))
(k 0x35cd1414e13426bacd3b14d6854e13b5da9dc6f9))))))
(b 167
(b 212
(b 143
(b 169
(k 0x4ba2f413e4db4cc10f4163b4ca73852105eb25564b9e273889b24b326cdb30d0c484b1c7abe6b84baf5ce539a739)
(k 0x3fcec87284e746c2033b3f61e63accf90873f58e5cb4c3f57a6095263820d42f156d01689ceed0878d9564fa529c8b0a72d12a4b9808b2b05cee1))
(b 107
(k 0x4ba03092b284a4269b9cd131c305097098e529a687)
(b 179
(k 0x59c94f93bcd534c90ab284b7c56676849069ca32ed0b377a52ada728c9bae1)
(b 197
(k 0x10684bbc24dde649a67c9ec2f5ced5109509464f92eaa98e3d666ed0a1809e68b8b2a66ac942ef8495b709aa7c855af49f31da66f)
(k 0x10931c79a1250b4c77a1273b84f9099b4506549a65e9664f8c94b9ceed083999c234d01384e787ab217ad329cb121d6d35e126f)))))
(b 200
(b 144
(k 0x6097b670bd3069f0916db3bf539)
(k 0x2cd9331c8f3bd4f069b276d32676474872e6127196208243dcdfa1097da37936294eab276848c531cdf3ecd336c18b59b392d2fcdba7abf09c9824e1f7b7ea72f1))
(b 164
(k 0x5c870ae6b64798b774253b1c2999ae6998e51863db55935e76a394f5f13faca126ba4287a9a18f21394e1a181c53e20b9559424a735ce19da63672125c96690a2e7698e6998b39)
(b 208
(b 242
(k 0x1092129b96243870b9d5e62a665386da6f09484e17dd452d1e2aa9c273a4279d1c18612143834b46392e70c24d329d0e35cb134ca725a84b15561426d99cc524d2d4356d788e1424bd485cf5d)
(k 0x10eaec24d531cbf384db394d33b44b4d3ae9caab2bc729f684bc484a427898277b9ca7))
(k 0x16d559094ed6d7890e96e4d5b08db26b9ae5571d5ec6139c1caadc252d34cc2109aca4399739da8d9e339)))))
(b 132
(b 164
(b 151
(k 0x345092cd574ed0f3542632150a5aa1abe62b643ede646d0f316763ed1b43e12bf)
(k 0x21e6f2442f5aa6ca12598adc855f4ed2959da25cbed0d0d17d9a629a4dd654351d210a1a0cc3576cbcc21e462fc9f2cc2854a4b93ed9229a60febf2ccbba86a9a42adb649734cc2e5))
(b 144
(k 0xbf37ca7a3672849bf5214e4db7daf41f6db46e129094f4ed0948449a84aba95cad917e509b229efb4950f48e420abc956698b2424df6bf46e12ef)
(b 184
(b 161
(k 0xb3354f332410e459da42bd4a484a76afa9e6290948566ef36c20d1d5997e4f8acced3146cdb48542d1)
(k 0x4edbf0940ce5344db34c2e73b2855d315de868a1485ca5d9a70f090c5d03598db344ef2fe12166ef6f9a71b055afdde21cd34b4972fd7a609a2f3))
(b 104
(k 0x1573d56734d5f0ef3ce5a2f5f6c9aae7286ccc5251defb0875eb96134f)
(b 84
(k 0x16717a59a4a9f872c3d3156cf36a4c0a63570e5999e65e9a21bca5324e598dbe134f)
(b 64
(k 0x276c1a3ab9ace1ca879e698d5cfba7c253f0f356db2d346c285de0b390ce4fb37c9f8d9e62fc973241273977a36b31214fc72a43313ccc5a78486ae6dc951b31672a18486cb95a76f)
(k 0x9ca369de645bc452cd5f2ee36a79fa4887d9faadd3c4e54251dbe122de8ebf5a675)))))))
(b 104
(b 162
(k 0x16d5cd1d2e469a368690d76a122e6bd31dca5c9f34116f6f8ed2c5e670a820c7abac487728bd2c4c5324a7505f74f)
(b 197
(b 212
(k 0x832342941a5ea12709b2639664f9c45e9c687037ae5de6ca9c26ca12e4c9388bf58882909a661086af5be374a31e4451c4315f94e17f1d4a4c7364bd104d3425727d)
(b 200
(k 0xc72f50d3b4e32e4d90bf3099262bbc2fce23e90e589c653b94f9)
(k 0x2c74262e1c0e2b92fd5147eb76f63d935ec376424f97a1cb015f94e17a87719b36747408ab92fe46809ce508e258822ae54e719934058b5f)))
(b 142
(k 0x1057643a9e451841cac735646a09b2b10836397e869a676a367ca82c5)
(b 137
(k 0x20edaa1234933141c57e87a129098aa0a44a7093629c2909e653bec48edeafb0e868e2b9ab6539728e90921c611f4c5a08bd332a8a8ea12a46134cc157cc9386af1b)
(k 0x2fd430fd413ec1f5a62e75754d87504c54257f1b24c2beb9779baa70bf7c98e6997a769c2141b7a626f3ecaba831b778b931d09485cb17)))))
(b 118
(b 120
(k 0x612ccf93b5830d1849aa769c323282e7252b3a2f01)
(b 99
(b 127
(k 0x81e855791964b91c42951db791b53c48dcb572ca02610838db0670a9eb690138523426ae87)
(k 0x55e366154d2340c3be3ab9484af404f50bf2c9cf2921c2de59918e243a020e5a0abe809647121f260a53e8ea8096487ab97246cbb3b4e527ca9b6cd521cc317))
(k 0x1ce1b70911b709f35745cbb4ecf36fa025ca5d2934455c25d6668dbca53e4c247427da29d9f27096491918611dd4325cb9809ea25cdb24caf394a522452b85cebf)))
(b 181
(b 162
(k 0x21f4f)
(b 142
(k 0x4250f4f0e5411d55f314324c5b7962c3abf23)
(b 112
(k 0xa0a466156c9da467abc4a753c29eb66d9a701)
(k 0x2b723808eaa7b442fe023850d36d213cdbe53872c24e13b4fb8b821e8276d352345c99c05292c5a20d343e02909636721e68d051d0e580a4673a127c9a35f29e7793))))
(b 97
(b 216
(k 0x14f96acd0f11b3ec8a879cb09504fd0fd2cb4c3cd7e1cabfa0941629b669a9e9cbc43f61e7da126f9b6779427090f46d8ae722e4b98a84a52699b67994e22f530a5849f68ba9d2d0fbc9b15a301)
(b 209
(b 164
(k 0x59c384949a2e53ccdbb3e4d774cd5b11743676aaa1279830ac4f536c4129da357)
(b 102
k0
(b 144
(k 0xa7c5c3957e70d5cdb37c44d8efd)
(k 0xd1aba9e591c4a7bf4e32c446ce334cdb286de1ca86a37410eda0acf2360f262849134c142d1769a6e50b16888269c6eae612829da460e53cafcb1ab9e6a78a0b15faf1))))
(k 0x2371d0eda79f68d9d4d34ed410a1689e6162619d98a949f7231093f441316820f550962d13f6ae91bc4082a76881eb0968d66ae87aef0117e62a9ea99a6e7)))
(b 76
(k 0x69cecaf2f4d90779de76819a63298abf21c3b646e329efd11b6c850c6dc2799f22851376859b14932fc3b5925fa44a512557a369da8612d1)
(k 0x3b51b4950109362c24919da3b6026c9e21d461244bf29e135724630aae699423ab8c849f6a0ca4e72aea090953dcefd)))))))))⟩⟩⟩,
⟨⟨⟨(b 111
(b 137
(b 109
(k 0x2be5f2471d36c2321e96e46871356da3a2325b13579b6ced17e465915f93a6a15fc991f23c182bef32c97a43a3b234e41b31934a3a669ea6aab9355dd3320a0e07f8d9e723185192ca3abf)
(b 180
k0
(b 149
(k 0x245230ee9a88cc35473cd35919229cd75152f44453e4d646b3a728acec2af2721f42b384f64e9f40c8faf84d6be9f5560e1714fcd5198aa731b)
(k 0x57c9a83fb44f74cc93af9de6c90ef9464591e690a2ea39a28aaee9cbc507))))
(b 127
(b 149
(b 179
(k 0x9765aa489244831265e92e6d83195c0c7179eaf50313cbe41a7c1e506123939653e488491fc8ba66bd4e4c6a1)
(k 0x17632409e698c0c6f244fb0a126826a852227abd20ea1134873d6762af074e55f47d13455f73315f4e676ab9f67a82cc64f345c9151e8327))
(b 179
(k 0xfe6590ebb07dd7d464b8b248afcf1384d903b318d64b8bd3c4492448113cfa418fb2c91f18c592f49743a7c27c917086327df6a1)
(k 0x2ed393cd071bd413c50542d111065f9524b9ee6cbe479a44a108791a0e8192210e2ca4e9f78893d7df20f6593c48727693a83233e542fb)))
(b 157
(b 149
(k 0x4548f48c9b0f391a6a8ba764d62a7dccd1904f922dbaea1a8b9f67f9199dd0445d7a17f3545c2449f5ed4e828c9eb1b)
(b 109
(k 0x25c4b36cc309a619c26d8b35d21cbd1374f89a5fa3a8c9c247986196812f49142db733)
(k 0x9ac0c1233d6a9b68ecccafa3b1b3bc4d47d4f89b410b21e69f166827abc44ed296cbe45057646d3b43446e1aa09b64bb55030dd3ec3)))
(b 177
(b 149
(b 115
(k 0x72c55274ec839ca8accc8aa6a83a72abc6c4347bae9225552722b358d84fea693a7dcb41)
(k 0xe523ccb99a4c1264165a3250acc4ce6e898ce12313508ee505377289fd061a24d6d554b325e369f0de40a1aa09275067657d394ed23455ca7d83d50636d9))
(b 109
(k 0x4d3ece1106d52847788a2697a25c836a9426d9c35d21c26db6379c248891204631bcbd4d40997a87123408de596a96c6d9c218c811ed0f244bd6aa0b33)
(b 133
(k 0xa0c6d5125c46e664fbc50d085cd53e9192e8db0c4d66694be48a9f2a8abab7a769aa827d897164bd1be461648727e36a1)
(k 0x51b0c970a1779aa0b2a17292e86a7c932f489065cccf1729f2414f12853b4d5413e4fb245debf072c7c97658933bc8724e88a669aa469f44d42e1))))
(b 167
(k 0x99d0424ab346cb686a1e4451b3e666bf3bc166593bcdbae95799bec49cb69f8abacc9f8d986e109ecce2a7aaae8da4e0b29f0838fa66a1b9488a3293bed2f46e82ed)
(b 149
(k 0x838b31b495133d5270a127c778d9e61579ac1cf5899ca8681650dc0a7cfb2367cccd7b3b)
(b 193
(k 0x72b2d1b3e41670f729c2509f2385f648ca4729f689a06394fb3856686922365234e5353bdf33b)
(k 0x217293e53b4fd3543c1adca7d926448fe219065dc6c4a606799c22768dbce4a5d96c3953e779b30d))))))))
(b 99
(b 177
(b 84
(k 0xbd0b227a4c36d073acb2349ea8e852abace16435464e54d44d9196c2c83f0a418c1f3ad66352d85a090b66c8ee13576b757a4d8f426db27d9ca7682da7cd920c975e8db16ce1354ef26d7649)
(b 156
(k 0x27cbf23c8493ecd1e40c682308f2d910b6c8e27799e26aec135de669aab3)
(b 93
(k 0x2f51ecf17a6a96cb319c6f184790bb779663b57a689345e9c44f9663797a59)
(b 75
(k 0xed5e9bcbb36449d3e5e9de6a9b25b0315e8d2248528288a0632f87e2788abd38824eed5e8c4b293)
(k 0x7141b64631ec91026ccdda709aa93a821a893334e1354e217a9f2cc44ef1555049f1c5560cec33557668c0cb30ed5e9fe619de6a93e728ab6c8b20b2cd0ded52f50b3bd6653)))))
(b 167
(b 109
(k 0x3141d4ce311164228612c8f29709a2c9aa7092e37bd454dba87)
(k 0x1aa939de97394d107da5d1121d7a41bb4444ab93a36e11ca8da167da3a0e25b1651d4b85e9c62227d097aafc27e3a1f75320d25424f5a08444b3413d666cd))
(b 127
(k 0x7db849f334830b721364245da709067720f031572d906971c2f51b2549f66a90687)
(b 197
(k 0xef5eaa6388b67741c3b59e2d9b21f789778e23ca5c273136a9da3c93f0307c8a6be798bd38a3a72c4406194965560b2d559a22498f2f5)
(k 0x1dabd1dc29475533d41bea64b8e53ed1b2d92659444036773788e1e926236d53ece58891343d09495ea712063bd333b4f940d098d922299894cdf729)))))
(b 117
(b 109
(b 72
(b 91
(k 0x2048d93964d02829f71101893cdef5)
(k 0x1b6469bc5b374a907f8d95277813cfe837292e5708d7abcc3b622729f67792ebd07e2f92e2b8496228db94813ed0325cfe46d5313e30a5c4d62aa29ca8c97f55e529cc44ded5))
(k 0x879fcbd4145f40cf93bc6b26c0fe5b6a9526d9de418f2972343e4a64997a3591a81824af96a97a5b11d2e591f65e88e419aa7282f61edb25c57c978797ad5384a926c6b24e6606e4b9bcbd24dda41))
(b 104
(b 131
(k 0x13ef51dc13e973d65a91a227c9bd031ea3ba066fa4a1dd3e5d9c2506231b09f4ba221129754cbd99bec48ea638a3a8d84fc451b7aa06e5)
(k 0x2830d3cc23677105de6ca6ced1c43bd9a379f2769f6799be3bc7737ced8daa41075340d1baf84dd0d11a0a3a57d417a8a912741a66379de9f44ceee514310506109779bcdf3b4ee276e5888f2bd))
(b 103
(b 149
(k 0xf533471204e53ecbd0fb8d8e22ca5d0328e219025d93e4b97a7280d64e9f18d43379be77)
(k 0x41998527714c973ece509396d653b8a6a992e499c50308d9ea413c9414e4e2f133c59057df67a904f26e99e2c9263753924ce2f9))
(k 0xef38a4cd50d18a89aa22d5394773b4445224ba06d1af876a364d97a833bcd5838310de09926658521262904c8376d7c54e7674c1cfaa3))))
(b 126
(b 103
(k 0x4b9f2cd0f96690e6a9b630d2e46bdc8da1270a0643889236819ddf2df)
(k 0x96a2edb30cf724cd504ba7cdf23d0540d296a9da7293626c779dd0325c8d3e59a1db173bd031124f92ef711a418ee4fca586ab))
(b 135
(b 109
(b 84
(k 0x7aeb3dcdf4142a9ee54926278ce6c93e6fa0b3304891dba499be82bb454e462f46f3028121e2c9375d0cea9a4674c6d0b8b9ea154e9829ca5b)
(k 0x45c8a411bc593d49337c25283889c49912540a36379c23c9ee76a6e849ea4193e1063c9346f0de711660a97))
(k 0xf143aec045299da41234f26893e3b926949093dc9f504ef46ced3450ea941483))
(k 0x1bcbb08cbecde4fe0a419ee469deb3334a31ee518f241b0cd1059bcd253edee1e65f1c4ed425be27aa8c9cdf4260aa9)))))),
(b 144
(b 110
(b 167
(k 0xbd6fc6ce12bcf725a20952708bd3bd1fac8b32a642fb)
(k 0x4a44b5aa8da7cdf3dc4f82a49f6abecdb3e5fa539ef1f276578c536dbe31529485eec12767b9b6909aa13bacaf4b37da1e819924a53b43d21495ded7))
(b 86
(b 109
(k 0x1f687a7d213e472c7cdf3dc041a3a8d5994a929c88390c14142794e58a539624e91e2c8c2cd)
(k 0x5198aa7036492715398e4a86bdcc82a8ed13b4795198abf17e548d7639327684a5864c9da496c90546cef365391255f98ee52864b53750c416ff2124a8e34b35a2b1))
(b 230
(b 183
(k 0x3bdfc52942b13248f28c9509d9d9f6bd0d96b8f73ed055e9d4af3041ee85638fb3dd052857a6f98a60896b5cdf0c948ced3925af70bd9da929cc1566585053dd3f4e55e5d)
(k 0x1bf6d7c9de6d8db3ecaf829052bdee3be1f2d41ce5058cecaf4197a2f5be1fb1f3bcf763cc539))
(b 242
(b 62
(b 108
(k 0x96b1cbd364bf4a49f12d5ebdced13b81a527b89dc0d2966b440fb51cb5435e94320da305)
(k 0x1a24b53747d0527d7a70a8cc5364cd274c10a6cb5ae4b66e4f86cb5cf72f49f37e3e3042557f1f13acd948acca4852864190b2151e0ab3043b065297a769ba06908c13349928c2665a90bee0aaf))
(b 74
(k 0x35c9f20a949e2779b2bf31c4fa3e769b27b9f63bd374a58eb11f27d9be7688fafced37e0abd068a1ece5e868a1c611e5526397ec1)
(b 118
(k 0xd4b32848323c41abc9309a47a94418833351e34986a7)
(k 0x7dafc852f4c70df5e97f1f29c96862a649d29e522849d484a79db347d9865f95e1de7929c8f5984ca86ac9e4cf1048f3157b0513214b2d5991a4b9528d9429f92a5f9869794ed7))))
(b 62
(b 107
(k 0x4c5a28720692a52cd4b43f529acd4481cdc38521969f705)
(k 0xacbed7a77a8cd931cc529a7ea3e4fa0a7b88fbecf73b5515e91b3bced12d4fc15513dda2b130490a6e68a5276a0a415214dd0743eba26ed747ca1c1541274c1729214dd295452d4fd0f5059ab3))
(k 0x414ef3647947c5660a7ba3e20af4c70d931efe519314e57a9494ed72fe508b3a52494e54e6b97ec1))))))
(b 154
(b 167
(b 110
(k 0x11731c41bb4bf3dcdf1216fa3e7b9db1b14f96a42948dd324a936c20d92871deb1bfa72fb)
(b 86
(k 0xc957c4136cbf192b92545904159820cbab337d7a4f98663a743b686969ee8b98e90a9a146411656631d17105deb1)
(b 230
(k 0x5cb94a12fc95166c53ec4194a3ed211a46f3359214f35cb5de4aac41cabf4e9323ed2145d432fced3dcdb589d4af0b33453a5c98e6f90e649321dea9242a7a72b331d8a5d)
(k 0x2be972649f20c872bc8f1045e95e6198e6f88babc4130d2159a7430cbd4e8833bc9d46c6f589d4549725f841acc8523caf629b613ebf2f4774853a5d))))
(b 125
(k 0x1f24dafc973b4ef13b7c9de94b24990fb689dec51041ca8b3f4c98daf66d90f779eeb1)
(b 181
(k 0x7bb54f92c43e6b26fa7e9da2ea69ee8788dca5cabf0bd3f4820fb5ea2caf27cbb4e8bf21d6a25d7258b6ced12d6f9f276823d524fbccf93b5fac9)
(k 0x1b6ef3dceb43cf325a87a767ba2e8dd7c8d8599f2fd4a53b18a5fbbcb12bce56c98e3961e2365997afd4ed297685097a649da6dbf476a52bf31cef7d82f636e52cc314e54f9725fbbe2f37))))
(b 164
(b 167
(k 0x11f57b84e53344ddc23992d4f91b4e62ed137c50d175992d6f9da98af4a88a899ae143cbf96a36989beef1c29ba5a32657cb4a12fdde8b9bec7)
(b 177
(k 0x4e435d064794f4d3346da426ca729facc6d9f2df2c26897a9fa729b93f1b)
(b 132
(k 0x8dcb52547cc743c4b5a25ebec9dab637d3b237316c97af905ccee429b97e978979e42c6b25aa8e2e54f7f193a6a7653d3e5aef)
(k 0x12547cfb0f98f9de90a36236d152d2129d9b3b0db8f98a07ca86aab36697e5e972df))))
(b 214
(b 159
(b 132
(b 110
(k 0x59984993eca91f6bd129a3a729db449ca6220e76d9)
(k 0xb32edb27b9de7d95239166a3314952e46164c2e5425493a4c98a25a9d47d292e4951852559974176a7689b2499927b92a28d7a4c84ac852929f3b46d474956675))
(k 0x4b4b32fc2f65a94bec94b7d31276bfa9a7e98a539723097e5ac7d2513a415214a4c357d1fc9a4a3093253cb918499bda72cd))
(b 149
(k 0x237434b4162f3a7a7672a531f05ee86e536e52a7a369c8bd2c4a72d4b931d0f96c1503)
(b 179
(b 110
(k 0x2ce5a7d97f0527d033dcb924277a0650877c848340d32d7)
(k 0x82cb4e509caccbb6ba0b2141c23f4796a420bd4e9332d82905082d1cd157d8996a5283acca3a0aa1a0641642992ee4c5897e77976549b28f9ee6e850b7cf747d7a40d1f3dd5f132acc155141d6675))
(b 189
(b 109
(k 0x4a415f477bab22baf73ee431f0d59fa062ba92d3cfb083a68c347779b6d7064b5dde949b6cd0a3bed4f4ca7687ab25655d4858151ca3beccd4185393a3921d7b242438aa7b9b65d2d55f05)
(k 0x13b7b9ded70c7a7c150f0a777af6cd))
(k 0x1af7b)))))
(b 234
(b 179
(k 0x57c22f6d689de564794bdb25ca73373dc4a88b13f8bac26f9ef9329cb94e532a5b3417ee53eda2a39ee2ab3b45d3f4e5de4dd2d4ec8bcbd396cb5cbfaaab0ada9f82656ad13967305)
(b 149
(k 0x98b3407581b453e22eb35e859c5db25ca733737cf70b3a197296a7653a6305)
(b 159
(k 0x5a4df68c14d93bd513dd254c44e9163894e30b3498a724a96a2a5935dcbd2cd32538ac9ef2d4c45db647baf4ead7)
(b 189
(b 109
(k 0x68c0e9e87cdd473dc53c574fab2a390aa899a5344190f4f0a7dee77591ee5aa9b4752ccd6bbbd211477ba7e6fafe13b9cd65473ecaf3ac3253751d5d4195e62d3ddf05)
(k 0x29ef316d68c0d17484cd3250513b6ba9e8295ea396166a96ef))
(k 0x12140cc94142fe62ef)))))
(b 189
(b 242
(k 0x10516677a6e1eeef47d6da0d65690d79da3e82c840eaa0ace0aaf9ae8f850d670545eff4724245cdf7c9e6505ee2f56937e0b4f)
(k 0x5ed66b11c4c53acd76556d53c3ccf9416b2a38fbb69de94d04828e2167051c6767b9220fb68accdf31cc36b9d4a7))
(k 0x494e13dd0505ecc5298ba0e649174157740ca79bbb42637757c751c5aea098a53877ced314956d4a492a2e6fa4cbb29d425ecd73059ef9)))))))⟩,
⟨(b 242
(b 174
(b 200
(k 0x2dce56c97e4a9aa79a123b4fb5fd0968a0a310e182a1e8f9fedd03969ad941542415c28f92a849e6384f32550949d7e49)
(b 164
(k 0x94b45475f4bc799aa728e53ccff249a37f21e689be25b5f21daaeb)
(k 0x79cb5271293ae761d7292fd0937cf387872c5e375f3ece75dc485f6769fe7a9d61fe4e46d0537cf33d6535701fe2696b86362ff1b3fdda8488bb551b4b5097d93b46cbfcb4fb425e707)))
(b 189
(b 131
(b 94
(k 0xcbafd05010a4d763d4f)
(k 0x3dc92a90de5090a3b90e5188325c81549365b0b3949ee4897e5da24afa0e89a02859ea0815fdbc7132e1e7f004a1cb6408d2202a3288e2208ab41c621d65b1bc42b2c97c047da3687a84929f))
(b 81
(k 0x76a36d9414e12a4df152709be66bbc1eb29265c27f99a7c9dac327680a3e90a360518d2371a8833b144ff405363aca332e4ed1)
(b 141
(k 0x1071948d196892cc7f3aca32a4992ce12244b6ca904f54a148d1fc99a86de125326f0fe5090a68952619414ae4e83932284951fe765b)
(k 0x2542865639932749949f1443cd7e599766689f425a26f9960b6b327ccd264a90814fafdde6f))))
(b 186
(k 0x90a134f55ca3c1abe2946d412376f30c17eebafc043b68232d5753d0e809017a8e32f)
(b 183
(k 0x524a15c53f0fe75c6d07105a7a9a6db06abc24aba0e8da0ae7)
(b 177
(k 0x6cd1d1f42d074fd09405053d45de9e83832dca6dbb436f0283c6cffa0b07330afbae028daae1db555c56327e76a1ee1187093ae8329105bba125dd8341dda1cb414edce6a836dd6acd06372f)
(b 179
(k 0xaabe468aae1b27be5d3b1ee4aa7679b2c24c6309a0cdceb15394a9a1a2ed3ecf34ed09a08e139d372844ddde899daa6afcff07)
(k 0x7aaeeab97783c4c3b50f838cba18d97ccac63e16a087da1301506be4260ea99cf291f20d176a0f374ad053e5967a89bb6d2f8089bd05cf1f)))))))
(b 146
(b 144
(k 0x98a771766d874a52557d6753d1d1214eca68ea4a688ff574141871b22a1268a762366dc5d29bfa9f41)
(b 224
(k 0xf990b451741541038676bf83a429cabe82c6c3be0e2c8524aa732d)
(k 0x22f414744a53f8ba3a283174750b3565a90894d7d1d4ad7f48419b292fc8a76aff078d8839866dc5d2d53c6c9df1d44d2184e5cf907fa0a7cce736aba42a78bfdac3ce3b2d95acf83)))
(b 218
(b 66
(b 174
(k 0x1f33b4b531484c3284282e14992444dbe769fe5fdf68f9fce51ca9d922769016696670ca4125c2599d6063974ece5474eb49947092aecbafe8e9bad9)
(k 0x8499717256969972140420b0930f2e17ef33346f3ed963bd4f80c744b6268fa521a26912434577395ceafce4ef3554f4062e958e71c5a14b54f90849956cd3cca12ec669a63a99))
(b 174
(k 0x1016fa05174256f384d93b5412fe6aa82799be75a3b3b11d829da7f9f280b348eafea08b7354a12491d6ebeccbafebbabe80a128ea52475d6e5)
(b 180
(k 0x424e55446a9de55986394833bc6f84e5d571de829aa799f6848f972b2c499be72a76929765bb9c7285fb94df44cf936e9e9485fb959701)
(b 183
(k 0x13999dc57736d4d342c7cb495b2c394cd4ee72e7)
(b 177
(k 0x394f67ace541099419267ae64d5404d70ef859f66596e7fa023ed3f3bccb6a8ed27d09405cb5f141499426aa5a949338f142739f2769aa2dce5354c365a0377)
(k 0xf944d094c52f4a41f32b8fa4a769de7f9e6849ce42d9b5ad8f94d0c17e66c06162529320d4d3bd41849da73cdc95a3e4099a7da5284a4a57c5116d8f264df1be172d))))))
(b 66
k0
(b 170
(b 210
(k 0x24af94b5395451b)
(b 50
(b 246
(k 0x8dce5774ad672fe0db0eb39969caef01)
(k 0x1214b6df8f53c9961c9cb2e8099777109bbc742869e2139b2ac4a5de7f9ca9ca5b0130ebe65a5623680e5d391452bbb8a1ddd6543d5f46c09399c251b32eef17105bba37211066aabe8dcb6dfb1))
(k 0x272cb2fef540445f2f5f2bf1d028b2eee01cbaf2f9bafa0a105bba5a29104d71c6de7a8bbb2cf51c55fbfec496a568eabe7a9174b5a15dd1d3d60399)))
(b 210
(b 200
(k 0x769971749d250f3bfc44e74b4eb1293cd96509712557f3ce22739d6fb0d94e622659cee50e7bf90e65a2ebba0f1b)
(k 0x98d44ef39c5fc6d1f06bbee2273ce4eb59c485ce929f239cdf3e4f34be368b9da444e782a1f57))
(b 50
(b 224
(b 131
(k 0x99a4b111719ca0f174bcf51ca7da372121e83a36379032d)
(b 91
(k 0x1cf1b334db2fc6da427b20a7d9b279a56929f2a12caa1a9a87839d9b658b9f2e5)
(k 0x1214ad2508372a428ba0e105709beca854b50f04491a6f708bf5b9ae4b94d5ad7741c6c2fcde5b902619f24ba426bbcc3857e8ba1e9099a2ad067282fc92591c4dea1)))
(b 212
(k 0x1db17205254851d10573a02849ea83a1ecd121b2a268ea02d0aee83bed2b121739aebb83bd56e783a868ec6ccb9beaea829c890dfd414e5f60ff7f4e63675aef11)
(b 188
(k 0x2ef1b4b441e9abb9b696a3acb)
(b 200
(k 0x3cd0f3b445d964e5875fe2284a5273a3afb16783afe88b0e32eee8ec6c1f68fafe2292a1e94a3a8496732d2f5fceb4262ee5)
(k 0x49496c6d051f6928d69fa3675c75673d42d6e7bfb0ed0a3ab3aef0143d07)))))
(b 164
(k 0xbfb9cf55dd1d)
(b 224
(k 0x263074bc4cd429ca5f113ac5560e99a0a92a827ac5c4be0e9ca0a759eb2101252e71206fe979d72d)
(k 0x475513ad774c50f46c83aee20e535dd1b4152d65a3b2b3d59b088d949265906445aa24d5675a3abbd0445d21c7a0e5554146d07415cebb9ea8e90f3eca146ceb414cd4be2357)))))))))),
(b 202
(b 129
(b 99
(k 0x1135bbb50f26276a1eff35509113309fe51966e510559a4efb16e7da0a769056f92e1daa32cd3f5e8ed4852d43dff1b)
(b 162
(k 0x8f0923c836c38ce3891ea935d1f0e23c8c2478e659a6c31cc25e90e47a5c2de368297a7f8e29f0b7a78b783abea3)
(b 113
(k 0x1063296e42a8c3546b4c9c4411fe23ef9235215ea269d)
(b 169
(k 0x3e426c99389ae3c91e549464fb94bf274fb)
(k 0x83a0d2d2fd1d15a4116e4da1c324d66393e5e9ba711f67b8c941d1d53e3e8d8b72f5ba46cfb3e4a7a73055984eaf5fe1462929e87272959ba8d9fe7144859a5c8f2647935cb728cc321)))))
(b 111
(b 149
(k 0x8f21c970f389a2e8f9fe915047eb948ca828f976fb23a43ab699a4ea0cec28ca13f60ec38a15351d3f6831b)
(k 0xacafd174ecd93fce52ec7e9e67b98e779cacb0fb5088fa5de68299277c0447cd17d9ee2ba9328cd16f91d4ed213753347c4993ad12edb211333092d053a50b451d23d7ef9))
(b 93
(b 132
(k 0x3e4bf2ccef325092eca19b28fa2e7da12e5)
(k 0x1c4166c9388ca6b164412843cd8e0e3094aced46cdf109599da30a365d64c14bf0bf31c59308324e548436613886a4c90e51a149d12d799aa3f9da569429f))
(b 183
(k 0x8d0e5639f2272959c4a3244a924d66c9364639a2849ca9a9fe7b9b24acc97c9ae6fab411b82bed665e88db44fb6c9928797612d68c15bea1)
(b 201
(k 0xd14cb64ef27c93394277056387facd0968ab43bce5599e676afc1c532438829597e1da932a49928cb335844bb4bf3c8bb2cdaec9)
(b 84
(k 0x12b3c966a124ca937cc7166799aa6c9f26fab44ed5a6a9de6f9f22765d46ddac9)
(b 75
(k 0x146bf324df2751d2b4f71da7dbe48d942769f282c5c4f97a649be489f24698e0e2c9345173e4a15689f5f88daf4f9425af65)
(k 0x1c4d7212968e2659f28eab4fd146214a37c89d28e0276afc3ca0a7690aa1))))))))
(b 194
(b 132
(b 143
(k 0x206834c9f2d92b450946bf13e44b4c20e76a19fa90acc286836892709)
(k 0xb7484d9345093245e97664a1213b1b68be4206ad3e5a24b97e509925d96ef306f5193e8093246df2509e6d5041a65664f9424b9268d96e5e9eeef))
(b 111
(b 96
(k 0x50c6c6f0ed689fa4f9041db158da72a7adf311f2a7a1add)
(k 0x37cd33b452a3394852b4492349125c434935491217cfd20d0d4f9043503b53f2379a7627c93245425923c37a02a7a569da2a44837e57557e92328c2a5be491e54287))
(b 97
(k 0x354a123c591047795a5094340dca9d1fa84942899fed3)
(b 188
(k 0x50b64bd2ecb31f2bf31c97063acd0f358f27f9be7c882c9051be5067f97650b4cef)
(k 0x39431dca9d164711048d84292d7e379e47f890a0c9d4892e5f843ab4bf34c9d9d841b25ca8d848b24afb944146cbf4284da0c4ea76ad39448afcf31f)))))
(b 186
(b 188
(k 0x870bfb796e649a31b13bad887285b2599922dd7e5dbe447df2d1a0aad8fb50976d3082a150e729a25d9decb)
(b 132
(k 0x43cfb4b4345f691a3672acc245926c88748d57285a3092625ea2687a0a8da12d3)
(b 216
(k 0x6564c149f2fc1751e51a5ca0a4664997030fd2c9125093a5db4c47ca179996829faa085927491395413f5dab7)
(k 0x768a8aaeed34c61c1a3e84d3d5b11f4e90e509a65b9f230dbd230cb4e60a8f93ea0a461854148d6e410d127c4115a8791a0ab19a60b323a0a3e79))))
(b 214
k0
(b 178
(b 198
(b 132
(k 0xf764ce53ed394756761d57)
(k 0x346369d34c41193a7afec39961437f8d8e569cdc53da6969968ea2a76c7c272ed64821d065d1049d2853f69c14919a67d93a20869c1c59274418d8a0a36932464e93ed14fd1f185dab7))
(b 234
(k 0x236a8a6e712dc5ed6e34636a69deb7a74489f68db5d2324604976add0943a5a8e93e2cd3a1df0934d0321daf4f1a64e84ed0eed4951b2756e21276cee0a20723475af57)
(b 218
(k 0x13176e5d515bccb4b443cacd71214b69e9b8d395aae65adfa111f20a0aaba9e6ba5a25b4332e578f)
(b 230
(k 0x11d4e4779e72b256cb2dd410fda0a722daa7bf4bb4553955e7e0ff7ed3e5ad309dce4fd8ea6eb3a0e8a8b74dd3b25d1fa0bb41cb07a0a3ab3a9eb7c242de3a08afe8a90e839af23)
(b 242
(k 0xa1a832b41d0961d7f475231294756e69a869088ecee0a6b88dd0d0d48d1d95d5c26f23d09a690a124152b4ed234863ac78fd42523475af4f)
(k 0x1093ce5d2b32d0d4e57f3f523474277073f56ea190d959ae1dab74ae3b57))))))
(b 198
(k 0xe59fb4cc950492a2a82a528fbb434d413c946ae843caece43d033dcedabc6c47e367c91eaf9af6f11b95992689aacb)
(k 0xbdbee5a10eed3ef061678339460cbaed8ea134f20a72ade7cd04cb05ebfcfb699e66faa2689ca0b3b1996875bcc97ccad1b)))))))⟩⟩,
⟨⟨(b 104
(b 167
(b 120
(k 0xb6d042f6829098e95d9d734bd3318e7196618ea120c8d5e8ef45d434cd3e1ae134f)
(b 190
(k 0xe1425ea90d5d672c51d5bc143096ba5a58a3a166ef34ced384c130d0f4f)
(b 141
(k 0x2533b51d0957d53049b1d0ea1abe8e9634f)
(b 169
(k 0x17af50878c959509da5f9634148413ec9284d3aca428cd5d3317e509a632861914a1439634f)
(k 0x11b3353313e5893a9983bafd124985ebb4ef31d42464a32e49f38cdd2cda73b1925f98e31cc92fdda44cc720cb369bcc13acd34cc7b3a662cce7a796321)))))
(b 197
(b 220
(k 0x8dd64ed1b23f99258b0246a7e61bcd2b09fb7cc9356b2959864652b6cc345dbe4142bd2c62e6998e71966648436b2835b5195fb94a69921e6c7364f550923589ce4061b21)
(b 216
(k 0x2f61abf234c917e7d9c25998e648c9849dcb10c975d4c275d691c0c13a45565d6aea6695b4c4250d75a5699a46c5)
(b 212
(b 151
(k 0x59c0cd945cb92ece11aec93341eb1b2da1286a6681afd2b)
(k 0x57b1c9f1c6699724693a2c49d5f99c3969a58a427cacc2e5e6869f25799a7692938c9f10ed9424d7484b96185fb64c748d09304b37291d48517435095ea0ce71095e98e86a427ca524993ec9))
(k 0x5cc74b9869dcd432ed1b8c97b5552f584e5ac90d5be563bd7b0c98e98a5096296a9b7340d5db6d0501))))
(b 179
(b 212
(k 0xa1ab25b5fd455f40ced29a5897e4393ae3155a3a4297947b6c5c599f666a0626ea1d9db2d7)
(b 200
(k 0x5fbbca93e43b5095e9b2629d74d08362b8cb9173a39b272a321f6d32fd03b69db290af39493aca8f17)
(k 0x117a3e856f064d0cd738ce5366c276875d0e528687ad0e2e3ece53652b1215652bc4a1adf3b69b67474aca5a959ae9ba2e18b2945e8f5f)))
(b 188
(k 0x79cb51f43434d425f97662b8d03385210d544e5a819da7c98a9092d4fe1adf)
(b 200
(k 0x1d6f925a84a6e94a8e64bbc21dd6e50b1315197190940e5296a3ef34344262e71ab28c9ca28f554be52ed)
(b 164
(k 0x14d50d2f3b50d5cd6d29aa9abe50d33485538b9735d242a1a2e2e4d72fd2f999d757)
(k 0x12d2fd03364ed4a476d5ce10c571a5ea1a9a57c3ae9a8bd3d1d4bce1a3a521096497ad74a4486467c99270d1ced2428497276cdc485427c9925f9c3334beaefb)))))))
(b 108
(b 144
(k 0x425466299ab310566a1222f2f484cd425f68694f76af4e1155506ce869da80abea7b64879f68fa12669c2869dac71418c967384ed425198da4280a9e0e151d5c76d9ccd0e14f92e4e92676d3e0ad1)
(b 164
(k 0x15199a1e90c8d774bc27d465c887bbc48647093ee5e6c863cdc1de835caaa68b5c599de4fc14c357)
(b 184
(k 0x1e71f2851b30c212f3639ca8d9f64ab5c346829da36879ca9f12250906cd0ef47cde4f99a7098e236d727ccd4198ab304fcddc629f0320d1f6897aed)
(k 0x11b68aaf2b21e61a5a8b9f209384accf927c8382d3c1a32b30b066e8c331ced2ce0a51a3e87))))
(b 100
(b 144
(k 0x416aea7afcc70d777a02769a2286ef82acc485f680a9e4854f4260abd)
(b 84
(k 0xb36bd34e127cdf4143bdae68a0a76b0c639c2212c9689be69a56af14f6b9a2aba56bb)
(k 0x20a9d30c951a6142c71ddae6193f230956b93e95a0a2fceb4e9daf121275882a5c82909422f49f1335f9a663c153b01)))
(b 96
(b 109
(b 167
(k 0x202ef2f45798a8f39c2f48a6298697d9c97ade439ce619034f)
(k 0xa7b448f30c3cd5e778d7619ca7c9a27692a871556ba767593e4aa520d1b3c6e82f108fd05da7db9c59da27998a7591f43d17aa8eb43e5b01))
(b 113
(k 0x2f4a130c3e5be479ba68a1ceb0f3a693e9da82689def1)
(k 0x9f5090e639da8299a5e9a61e34f3452927ced1a676c14eb619bea90c72f4eb6986cb4cd13ae0205b69af4c73bcd934440d8a9f7887da0abd7388baf4c73bcd1256d93ad86af)))
(b 112
(b 99
(k 0x1df3b4dc60ade78964df1951d0abc047d5bdea2aef12ca82af8cb050799194d8087dc8cb2534bb1bcc3268c75bc8334cd90df7798e6c874c2d7)
(k 0x1652664848cbc6141aa47d11b6ba0223680b5ce12beae186592bd1d1867623b01104593d55f5060a97))
(b 92
(k 0x50582bb48cc53c45090e6b98a78aa4e7068a850e619e67c9e273abc438d721c41b14bf91aee75a3aaf9ceb3)
(b 118
(k 0xe74ba76949be6baccc30e75f98a45d055cc20d8ad10e173c350eaf0c76b9c276a526faa4212e12c9665d88baed8a5e99a3b47b30c212e18d9f644abcc72cc3baed0ea1)
(k 0x1c65997e8295e66a84bd0bb2bccd8b90671880accf139e0a9f12b71a5270829e8130b1c8333e0aa9)))))))),
(b 108
(b 127
(b 179
(k 0x83dfc094ac3560ea3254486565390edd40425cb606323a5d21418de61)
(k 0xe78ca7c2b7378fa528ca5a93d0466c05212ce213274651f4b69ebbabe1cf1749d2da0a030515396a427c9e280bec47e5a1f278dfe4283a4f2b))
(b 167
(b 64
(k 0x9f2859add2fc971327b93e50acc3bcff4f8854b840bbd42649aa1932d28642c7)
(k 0x1dadd22521424a3384092994851231e124dd174b521509c37f17a77912509b67b9aa285667084b91250d3c6f354e1639472f))
(b 157
(k 0x36c5065a909fe6d9e276becc323e97a430f11d485865ecac6a844b64b348586548a09257b1b)
(b 117
(k 0x8ba1ee5354e14b4c34248ea024ce1e94a328ba56ef0a77dbe46397aed12ab396670952049bfa0c9f6c93a5193b385bb1b)
(k 0x836cb342243d956a125db205b8d9257a4298e3542f63680b6d09384c713b96a1e8dbbc7da028db953f170ef3e65684a3619a639866493e50bbcc26a92ad7)))))
(b 102
(b 118
(b 190
(k 0x25a76a1d5746d2b384414047113ba7aeea0a56f521276c1c46e82a9aee70a4283a02e7)
(k 0x65ce712d5febe9b9babbaceb7c6c3657e41a128f8d1969d67aa1e838c336ce53544a526d13ac65ddb098bd050105fc1e364c841b64997c8bfa0cf330aef44c9996cad27))
(b 119
(k 0x599bc834249924ce10834f9aa16c835d9268481653e930d28353d2b50895c1dc2d928ca0a0a8988bdfcbf3852f4b63693a422fc8395b4465e5227e1e429c23860a68a42eb)
(b 117
(k 0x6f1642153a4994289a126680c63676a14cd415096892c2060a6e9dca32ac1a30740436249de9595259901759466eb841c5de394d339ca16c9466e9da27471144a339d0168884c7d1734d0f405d69f)
(k 0x2cbac310771bd3a2c8e250896a74933bc62cd28c3b4996e9666d9520ff50a0ca93747cb54e136db210a4fb7d177783e6569d4044e9f2a6c6ced4241eb6766a122089e6ba0da2bb))))
(b 104
(b 84
(k 0x96af4c339c0bef741586209d659841cccfb414a6915211057a38b4c2f5da6f9f6708df3b4455d84ce0b174852d3b58ea105ec6d2b3edbe7796694859ccced2f60ac9)
(b 96
(k 0xd96b9e677aec2860a6b9767bb1ce512146cd72f9ce5088db5d0569b0c284f212141b4ce74745f188e228882bd0f95e85f1049b216861e72d3e5ea1b2c3284f32f5a6bf)
(b 72
(k 0x3ac669924f966759aa469c21361b69c14bb090b1cb32ec45958c20eb5c638a21e81b0f49254cd3355d62ccc720c7ab04c2bf)
(k 0x12b2fc3147417cc9469ae73a5a70863c148d2f5173b4d74188904fcccde289dc5f3b4dd1864d9aa809665ea0c0746f22a357e41))))
(b 100
(k 0x832fc36c9f5da0a1ee82cbcd15e8111e45106c395fa741b69f34576648a14bcf739d055ea1cd7)
(b 96
(b 113
(b 179
(k 0x3e4ff2a49f3dcf12ccd1404eb077485be4fa2e7592168a827b97e3d04286db237cd92fd1e1ee39105ba758f96894c34d7e7ba4319)
(k 0x35e567dcb41fed79595261a829da2e5f9be6db4cef12149dae5fa26689de6da2ea0bc47d82437f6c97ad7344bf3ae56f9077cee3a879ff01))
(b 109
(b 127
(k 0x27de72d404cd3e51737ce5242fb061a5d7e66a42439d71b)
(k 0x69c14c336c30dae82c84e509f5fa54f90bf779ca8d9f60ff969f2d737d9a484d327c7782a841869f5f90599aba38932f310561b841e69f5f88da5b9b4ce0aeb))
(k 0x384f734c75a1e79a3668885284d33cd3e13ef32153334586405c2bf097bdda65f9e612cc71e6d31acdf029d9e2e7c8fb45d0537e42548fb69b34bf5092ebd)))
(b 94
(k 0x30aa4504c27aacc952f47939c34cf2afa3a5d9ea6b83912b8ca3a9091a6157c51255663513e549763084846195a12d727d054bd6671)
(b 118
(b 99
(k 0x12b0d4cf2550765c3b92e419ea59404e720217aed354c7364b3384d10b8972ccbb384724ad17414d117aed3846a87)
(k 0x76b3c5f1dc8d1c4bf1ea4b91e6b827c42cf0ed3c91edb4391a808e2b339c2fdda678425f687a36db4150e7ca02468e2a9))
(k 0xbf3acdd3b40590c5da9f509523caf4d7))))))))⟩,
⟨(b 104
(b 120
(k 0x7be0c25b830592d63f274f3acf546c7bb1e1469eb783bdbe7b88a20e0eb67e87b2b41c3f5fe84a1a6a9de918a1bbd375350d3f63741)
(b 108
(k 0xd9505771b48d092a4c70bb2fefeef3b43b58ec9)
(b 84
(k 0x21a909b2bd394ed31c548790e222a0d7a72b4ceb1e622841b1ca96f94275a52c9)
(b 72
(k 0x5bd5359c17f5dd6f06c7adf2b3f507081e0d438da129084aeb78369aa68e9fb572ca449761faed31cb964877afcbd365422fca12ecbd0795e98e5cbf5a741)
(k 0x17f413d4c92850735d533ac0f34ed06bd3f4d526da681a1aa98ab914613ad2b54d410eda0a0e95bf59220ed52f42ae9b77c242e49f22bccabbac3951ba0a0e95bf57e41)))))
(b 84
(b 132
(b 184
(k 0x1034ed215cd154dda35fd6762d7b0f7689b65d9ca5e9be69d6c1a32b64d6684ace50d03ab9a60fb59bbcf71f6819eed137cd3ade0c1df1559aaf53)
(k 0x344d936c10368acf1bad9a67eb16c7af6249472b3d5090a19589184a767ed5c1a2ef37cdb3ecd35999331e9da06a1d6d374944ef0eab9f636f2672e0e134f))
(b 118
(k 0x15f1b0af849de86acea9a3621b09a0b14ed06f9857f3b69e3b51b4a4af4153f4c6ae8a830c24bb45682db326a0a2e0ed30a4670a0c7b245a2a1)
(b 167
(k 0x56d412a5573dc0e19ba8793485873f4dba78485934fab859b6ca1326828ac2420da26f966639c264bb495aae1934ca0cdb474fda7aa6314bd3f682d3)
(k 0x6dbdced34cd94552338c1a3158d9da7ea3a4ed7f4b4f734d172e6fda78ed37d7f4a50334d173de8271c7d5720660cf796a868e9fa6792e50837d92709ac792863660caf0f35ebdcdf38da72b))))
(b 94
(b 108
(k 0x9f0ef4fb42c99c6ab993829af0905d418e34ed92ed4ac54d5b8f9033de5605d68a0d3e56e0a365af1b)
(b 72
(k 0x20c05d926b0cc9727c79304d7050b4435eb72d306d395a12a9a0e237a134cdb426837f2b6a9b061a596d4dae70a13151839c8c950505698d759d534e4126a7418da12c5)
(b 120
(k 0x193934b49729ea0ab6a10d395a3e829829ca468335c652f6c9ab6a98caa08b7c6e1a364df5092434c0b2ccbe86846db2a932431418ca1b2df324d3509e451)
(k 0x14106184a2a68856e9e22aa6790b3ad92e69aa66112469508cad760d07))))
(b 184
(b 132
(b 129
(k 0x2f4a13fd09484c5)
(k 0x615fbbca9394d1314312ef5f9b6a99a29098a5d8a92f5bea1041b44b29caa626f1b54c345065f92e41474651378aaf66db2672a3a4acd13deb6206a1e0d21ab91b3ece5a9964c2b3))
(b 188
(k 0x1a303206c5ab6a10f381b4d7b05096726adb14b10535572ce06d13dcabb4d432c84f9be616296383)
(b 118
(k 0x47470a12688fe468d155d212deabd4d4259142c5)
(k 0xabd6c2c5a28394162a2a20d4d930b330c742134141d5320942276c99a7a15ec64dee2fcd19dd6c0db30c251534743410d1a096669d4cb234491206ed588bf244f734d8b37))))
(b 64
(b 214
(b 129
(k 0x7b9669b37cdd414a935c4163ab9)
(b 149
(k 0x5890a8fb449755cb91a28ea6f05)
(k 0x68afcc532440e56589ae62a0e12eef40cc536612a126e838bf1ac8523b052c89755d2b2e4c9314821426725d2d54d3b38884c553b46c5f92e50cad6755c7dc75aeb3)))
(b 234
(k 0x40e575720610877b5c9f4ed05304b2182e5246ae47acf094e49b99eab9ae9ca5646d3923ce2a98d7276928a135cc525e5b4f46c4ae366ba0a90d5cb2b310535d314ee9e9c882964d7ab8c537656d3)
(k 0x4bc74c505983d4c8e871b24bf36cc5a0c7c3b60e90a3a96aa6c1193968c9cb5a6869fb2b)))
(k 0x4de8282a3aed35c3d5052c92b38a0e8e840eff2b6bacc4de366f91d829722572d6b9daa1)))))),
⟨(b 184
(b 132
(b 135
(k 0x7fb64a1264ad294cd1175da12b3)
(b 127
(k 0x32a8d2d20c5128613b24a0c5f10522358fe7da2ca11641234b56cfb4274227646b0ca1af87c92239434fb264a1a7aa669)
(k 0x11559a2e86bbc892dd21324ff284bb3cc3fed28da9a5496e779663fd42d9)))
(b 216
(b 197
(k 0x4251b9ba52ed3850f324fb1c2a69da6499a61bfca6a1e99bcc295a2649226c99a16e294197630c815f94f56542ef)
(b 177
(k 0x236c33fcef0e16194277d9446dfe7b9da6c9de8d147384f76896e6c9f6879fe2366f51d0f1edb646cff43ddeb3)
(b 157
(k 0x28f0b68cdcf34548a9e72d10961a1634636879da0cac3245e70d)
(k 0xf33b55728e3cd3720525a6a168dc24ff3ec3fdc2848f3345094345592250986e1318575c2ff3eccd468db46cfb43cef3fc28f09a6b8443d4796bcd6729))))
(k 0xad8bea7a7664a82186f7869b6ab95b53c8154c655f9294ed42424435c28aa42126392451534bdc8f05225a294869622a82a9a2b2955c16d22a68fe4b926448f63291e425425fcef4259)))
(b 174
(b 176
(k 0x1da66922d11e6949c2829b66698c345228d0db2893232916589412c91eb328276992709b33b)
(b 196
(k 0x3449d8c1a76992ec851c5fe99a121c2c32ecfb22ccd06d42916b32767d9e691688a446c90becf368848b84a11c4f930dff7f)
(k 0x1b36b45d774fd4947d094155b08f9c5feacaef7f14282896db4d92850947cb3688285daff424e147cf9065208e24592250b467763)))
(b 194
(b 176
(b 197
(k 0x2e7a12c55b1a539091388da618cd34e1c30e3689861cb517779935f)
(b 179
(k 0x709b266a64ed2ccb987ba2f833b6beadaa6266fd0a2328d317bba140e3332648f164690d4c61b5668991a91)
(k 0x1866d0965297676a648f1c4325da186291a4d72c48f164ed1c6ba911ee8ba528488d26469618328e566cd)))
(b 208
(k 0x36606709a27693b879ee66cb428aabb43374b4f740e1286864c4cf906d619567cc36772512d68a12868915dd093e4b12adfa9dc7c0f49942465668fe5d832b45033853b165865095721)
(b 196
(b 179
(k 0xadaef2157d2d10ac799a6b91e1b6992843868f5f2fd02389141b5066b91e4897e509621b6b30e4913e4a116668a650257ce37f)
(k 0x89cb5294ed473fca38ef3fd4736d664a4d13bc37bfd8651d092ec68ceca17cc5c3353b325f2102991057735cb11a58721))
(k 0x344ed4a4c31298fa128ba4421a392cd093688d265093491e38b3463c41368b255831bfce2bb8a1114fd3491f1b))))
(b 104
(k 0xe1194c32651f4243f592709b4d923c47d925f986329b25908fced926c9c50b)
(b 94
(b 176
(k 0x1f2291945d28437906509db4d11777a0a20b4f46da2949935f12d77865174690caa7cb5a250992d70c9599866cac42ca9da44a5689925da2671)
(b 200
(k 0x1091146905f174de418b6248b347cca344d2291e6709425d8d2b11b6253093e52d46da25099271)
(b 196
(b 179
(k 0x690c37099a59a1247534a13cca1a4279a9a35d4dc1a06a9dfc36d66509b26b99a45)
(k 0x11748492abab7a623fe7634616669f679cb44ed9a61a2e20da26da9a8994279be45ae42d1822c94db486b679afe0d199c5c96a072520b21c1892a4258e0c92a535f19a90a2e89ddec709))
k0)))
(b 176
(k 0x9130c8d20c7f24c2161241a5a949e68d9da272f346d226d23c59682508a19da2671)
(k 0x125485a28d96f285a958df20da291148d28c931746958d862de45042adf5f149b4511748f58d67391f21daf78fa6282a52618d9344a130e3741))))))),
(b 200
(b 129
(b 115
(k 0xf9415290ed98a529988238b331d1074ed165792d829864fa9a25f2d4ccc5465ee09a492847d194b5afaafccc8f7ea3b1b)
(k 0x3cd19355291427995e6487ec5c94c747d53d1961b74236c312983a3aa7a5e92afcb379a2ed90fd9888cbdd034bcfd4cd25798b5c753382a2ec7))
(b 120
(k 0x152086a7d198da06f72edaa84966c130c8b8379671706146a664f8f7549671b5fbbcc904893e77bdcfb324b38da3e0f31b1044976af43cd7e829f67f992325dac7)
(b 102
(k 0x10d6097e64bb41299dcb5828f9f2d5096ca4bf798bf8da2e10650cec125e71b1f586d9)
(b 165
(k 0x5da12f71b28b9aaa13f4799fac908dbcdb28b9da999194ce763e9fabf)
(b 201
(k 0x364c7061cede66384ee36bd304c72cc8d30dda0658ea369dc25debf3e42fde677a52c9)
(k 0xc931ca118e25ac730cd5365427c87ebb5924e80df1b5e98eed3547da2e99899a327110612ef13a8e9aa63830d653377992653657f65))))))
(b 180
(b 208
(k 0xc931cbf194d9192778ca4e9fa6bd0c1dec93665a84c844ede62ba9de4c8fa685ebde66414d7284af27cb337592d313b5f9a66c9f676992a7)
(b 88
(k 0x29cbb31cbd38431c9aafa96d32d6a590e3e94ec9)
(k 0x7bcccef326de1e7333e505484a732451cc253a42ef0d95f982709925ea431ba29093b4b3384c929c77c84d3a5e5c3b57e5387e97f33414af2ed4b29da66387ca5282b4d92dd)))
(b 208
(k 0x62d0d21082b84d32fe127ea1a21f6b3155f4954b4ee5a76cbd031217786bc0d213256269881914d74853a3287bd6c136b61ea42ef3550d3258b19)
(k 0x1092bc3ecc19697a6ca1234d294b4bf7991776862afd0946529485de186d94a425af3b398a94942bf3f63745))))⟩⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker1 : ((((ClosedState 279 (0x400440100100000000000400000000000000000000, 0x40000000000000000404041404040000040c0004000004000000000000000000000000) ∧
ClosedState 279 (0x400040500100000000000004000000000000000000, 0x40000000000000000000000000000000000c0004004144000400000000000000000000)) ∧
(ClosedState 279 (0x440040100100004000000000000000000000000000, 0x40000000000000000000000000000000040c0014000004000404000000000000000000) ∧
ClosedState 279 (0x400000000400040100100000000000400000000000000000000, 0x40000000040040000040040000040000040c0004004004004000000000000000000000))) ∧
((ClosedState 279 (0x400400040100100000000000400004000000000000000, 0x40000000000000000004040400040000040c0004004004004004000000000000000000) ∧
ClosedState 279 (0x40000400040100100000000000400000000000000000000, 0x40000000000000000004040000040000040c0004004004004004004000000000000000)) ∧
(ClosedState 279 (0x400040100100000000100004000000000000000000, 0x40000000000000000000000000000400004c1004400044000400000000000000000000) ∧
ClosedState 279 (0x40000400040100100000000000400004000000000000000, 0x40000000040000000004040000040000040c0004004004004004000000000000000000)))) ∧
(((ClosedState 279 (0x440040100100000100004000000000000000000000, 0x40000000000000000000000000000000040c0004004004000404000000000000000000) ∧
ClosedState 279 (0x400000000400040100100000000004400000000000000000000, 0x40000000000000000000040000040000040c0004004004000000000000000000000000)) ∧
(ClosedState 279 (0x400000004400040100100000000000400000000000000000000, 0x40000000000000000000040000000000040c0004000004000000000000000000000000) ∧
ClosedState 279 (0x440040100100000000000000000000000000000000, 0x40000000000000000000000000000000040c0004004044004404000000000000000000))) ∧
((ClosedState 279 (0x400045100100000000000400000000000000000000, 0x40000000000000000000040000000000000c0004000004000000000000000000000000) ∧
ClosedState 279 (0x400040101100400000000004000000000000000000, 0x40000000000000000000000000000000004c0004000044000400000000000000000000)) ∧
(ClosedState 279 (0x10000400044100100000000000400000000000000000000, 0x40000000000000000000040000000000010c0004000004000000000000000000000000) ∧
(ClosedState 279 (0x440040100110004000000000000000000000000000, 0x40000000000000000000000000000000040c0004000004000404000000000000000000) ∧
ClosedState 279 (0x400400040100100000000004400000000000000000000, 0x40000000000000000004040400040000040c0004004004000004000000000000000000)))))) :=
⟨⟨⟨⟨(b 190
(b 206
(b 216
(k 0x8fb15374b54348c59c5c2e63e6b96269bcc2c53725d724f9464e98b150b97ea6e96a2e37cf72c5ea1eed73ed8b1b)
(b 228
(k 0x10d314b123662c5c46cb93b62e89aae84a1a7bcdc34d72869be7ba2e7ec7c45e7286a02a1a268f9bed7)
(k 0x6ba6f4f0df96951a6972868a7aad393d4b98b9ee909fa53d3b46d4d3dcfd4e66e11b80dfc7ba2f2324a8b9bf4f6be0d1f)))
(b 86
(b 216
(b 129
(k 0xd71045060a6da269d9ca47ae4f31649d)
(k 0x86c3ccd4b4df26687c248da0b170535b7058ba1e7da6f7720a8b93a589fa2e4b186a6e97105588b15c9ee73ade1055fae49da09af431ca668df3dd878da82f5))
(b 228
(k 0x22ec9c55572e43d5bf1f3f421b412091555d62cd16645425e0243682b9209422c890e4cc7236b7afcc34e8189f74f55d63050b980a2ec9ade29eff5be1e152df2fccd2c60a2c4a32e636d7)
(b 234
(k 0x5893659a0a6f93a2c51573e4c135ae738b22ba9d869af4bf82957934e99a1928ba2a90aa255e4ce758d3d3909a3893a4ba42208b2739576f)
(k 0x1054e858ae49da7a468aa720e24ee4cf72ccbf45c7bac4fdb3e9d6f))))
(b 242
(b 62
(b 228
(k 0x21ac512143501a7aaed75344e9ea8697e90a2f1f28c22ee559e2aa79eea387bae49528eaf370a1214c3434af6297a5f94d1432150c415c915518b33bcdf2f4db30d3b05)
(b 222
(b 96
(k 0x96a2a9f46cab4850d5bc53e768db5c5fa82b397a7fade9098616717285375350d4869f05)
(k 0x21a649ceab34c97284590a32861e8da1a37d474151b909ead7041612c935d3248976176d731d564aa1c3de367f9234566e909ae45d3735d0f335de152872349f23caf2fc9711ea0a2a90a860ac5))
(b 212
k0
(b 234
(k 0x13b05a1c04629564396664a424a9be518a6af4df454f54e93b455cf6720a7a8b21571343dae73841aa4bb2bcab62896ced3721f17454f54846faca9ba9a3bcbd8ba1a90c153b4f)
(k 0x17b1b5049f3fd8722f4f2e501)))))
(b 74
(k 0x21c9908527c415e85be0a4b3ed7e5da74cd23653e0a6ca1e7ba3e66863b3323405155dc396467aa0b6727482b10c97a8fb45e9eb7a460f58297f1b087a79eb1713a58c86d6ab)
(b 104
(k 0x17eef45c7139cc927420ad7a7a834329e4ec8435d8e6c9665d8a7c1592870c91ee6fa8ebd366ce17a5fa2e50c6eae41682f5)
(b 96
(k 0x79545675bd410dba0b331f09f5f986418f265c831e4a95bd6620c142436f808619bcbb2069ed7)
(k 0x14d82acd9704f9667964a1cc30875e99a8d9061e50f4051b1de8725566d72ec53cf22947955c53e12f534d411c56f82aa266a3e126a920882b7d0f3253b3cd6f46daeb9)))))
(b 74
(b 222
(k 0x545171749d28c7908bd5d624ecdd2116287a664ca423c9470512da09ea5fa868ba4690adeab)
(k 0x1668da6e9d3f4b1082a74c92fcee7a92e699461178aa7c83415635f6bcb782c60b4f09d2c62b5f3356f162b7aad3bbf9fa15f8691b43e6eb11ea5891743aaeaf99))
(b 62
(b 254
(b 96
(k 0x90ce6ded722b5f0d16297aaf95e69987053f4f51678294dbba9eb7abe6195741)
(k 0x12e932eea339cab097598416ee972346f519061934139d56410b3afa82a78f2122a92850663964992cebfaeeab9767e92a51a1c107832550d82a2eaf9ee1de8daa420edeb3404ab6b8ab57dfac5))
(b 222
(k 0x22e9ca0ac506da74c59099a91a1e99aa36f59c8739d9b059a1e0a7398aa6a6666c54f502ae6ee725f4a699ea2cd5c9684eafea26992d669ea86896c3d0d4ccd33d54d2be0b41)
(k 0x43c559fe87dfd871236baa27ea2e2c9cec3e0d9b454b96b557)))
(k 0x355990e73b5caf2ec34ebe4782850ab32a414a4b849e4952c99a126a9208a1295aeb92de209ce1eb4139ce23254143aac2cd0146cafbb8f750c46daf1734d01436de7eabe2877f57e829d))))))
(b 200
(b 222
(b 104
(b 120
(k 0x77c152920b254ccf94c52306cafcf72cd0317726758fd3de971b)
(k 0x87639ea5d87eb1cbb81a844161e4384137cfd194f521d038da46c91294ed33878fd3dd4352e4a5d89dd0cd540c652763675a46bf))
(b 167
(b 120
(k 0xb34a450e66578579666697a6b31d433de5b150cd54c94166fb3dced2284b5a2952bcbb1b)
(k 0xb33d425ab38aa5292a368757c751c43c8413d57e69899a5296a4abf34cc33a82366ba1aa44ee3696af4d308dd0d7e6d98669accba9d))
(b 125
(k 0x3247740c46d36168cabf1743f69691a4a868ba9714ad3264344f94a97e7bb1475)
(b 195
(k 0x57a1d3ed13dc61a36949ee0d13cc952940c9c8f23ac6cd35fa741a31b4948543d2359a527b879bf4f70d93c9a27bc6d235491546d5ec51422292e388827b82fddf0940cf73c9a6b9)
(k 0x21c4365296a2a7ea752340cd311b8197e7797a6a97657b1418b0f948a1a753b434f540cfd3ae375f)))))
(b 230
(b 181
(k 0xa3cb5774342360a9d92e7b90e4ed0d030af949769db4c396869ba764aa1a79a06bf0bf13e1699af73e45dd0a0ac5)
(b 184
(k 0x1070d7bb153b39c87)
(b 176
(k 0x1b6266bf94a1e9ca76799f3434c54d1656f9fa949ee595433158f82cb4688a1ae49d28487316522675f82887bb4d9252649b6fb3e5fb37)
(k 0x4f956fd37ccd414968c54cce5334f7264ed9b84fafcbd0cd87b150950d052be1b29))))
(b 206
(b 181
(k 0x1bec95fda15dc8193ad092a55afc156d57bb144ecbf36e8686a064a4e53fda6b9)
(b 104
(k 0x2db0d314bfd0b1e7bc952313b3f4a1276b27fa664382feb3a157d4d3ad8b1b)
(b 125
(k 0x3f43f636afa1ac940c3dcef8a83cd649b8dafc6891ec534ca1)
(k 0x8da750d10d46d6a4ebf4316528683de1b333d54340e375f48c9505b6529de854d3de4a4a5333bd098a89dd65335dd7f2e427712c8b0a84af29fafeb3bf63737))))
(b 110
(k 0x9f4165b3b3146dc94d10d0db65aa1828676d12fe6e27d29344df414b94e6bf1b20a5da7662c7d15)
(b 104
(k 0x46cfd0bf7da367ea4a8fa773715f5f90e4e9ce629fb431e66fa1294a1e5ca0a5b5fabfa772d)
(b 112
(k 0x3c8ba8fe8450c8a969fa41096e3d1f40d43229c412e4596a6e819a634e3f5f)
(b 96
(k 0x8fbdd7f414167054b98a81bf482a1e9b861a769f8d976176db8fe4c619667e97a2fea934e0a8f9769d9d446d374fa4a8a85db6e3e2fd438292d4cd290a98dcddfa5d)
(k 0x79d0abe8f9143f5525095e68a3e5d))))))))
(b 196
(b 132
(b 206
(b 183
(k 0x25636d940cc334cdf31cef3243ecb33274ab128c40cb34ea2e7b9a66f98e4594a51881bcd17495638f1425198a5884eaccdb18e64ac4f77da1b77)
(k 0x54c0f1f252ed3b5dc5891e1f2c5344ef3ff1e0b3689df25bbc5c106bb3d5fe4b6665342a49dc7cccbd62868bfd334dd0d21aa6b16ef1b))
(b 230
(k 0x81c8c4ed625d98a598ef51d83665777dc5cf30599bf5d2060a489625d858b1cd329440d3a99992bb37e6218ab30ea6497ab128df617695314b3142589924c94a59e667721)
(b 222
(k 0x3160a06dacebb054c4bbb79632155c2cd3a3ab0e51aae588b32649d294bb434bf1d4a32c747250599763aa764299b0eab9620bb20a749905db653a4527c2d1d46288a4e86da7642b32c74651c6d3b)
(k 0x167214ea6292dbc7528cb10b7b14c32fcbb28e4a9181671722a9a9d0b3a1b150361ca38da76ab82f6364c9476f4596383))))
(b 167
(b 222
(b 230
(k 0x131a7b14db594162c999d0d0d069afe665797a166ef62c5c2cd3a07ad10b58a18e3aacd6321)
(k 0x1e53257b14236c5549865791e7386d99c9f1e49757c4159a7445546236bf454c750d2122e5fa2a7394296acd3a11554beced334208f24788bdbd3ab331d8a5d2c41478dafcc734d3a18f574556275))
(k 0x63c858b7f17a8a98e5f9524aa74baab848495bba75574588dd5cb13156b830b5cc962afaee94a2a031e9ac79c56a2d2bd4e9637f316437b))
(b 125
(k 0x2cc6508bbd9c47d5dc5ae2a8da76bd8419f2b38ba1ac5236a594b94a768aaf62d6757b84b904a522d5f0ff59a06739cabbdee2eb1)
(b 97
(k 0xa1a02b7dfd3b55d5b22ebba521f7299baaf4b57c98896a63518ba2b7b05f914c58da76236abb44394ef8ba527dc54f71438a98aaedec2cda238917628827bd2e6f6b)
(k 0x14b4ac5d7b6648bb06ada36a5d5c62868b14bf404ba519627baae162d13a8bd2cc752c4bf3ecf7bd881a74b12ccf728e9622ec52bc236d14eafcfb34cc9294a33dcf36b)))))
(b 184
(b 206
(b 216
(k 0x8ba5cd1534f34cd0d5fc2377f5d8b168a1a6491f799ee1e6b13e4f78ad0c2c63699c0cd31de8da1a7b9e681877c54f335e66c5)
(b 132
(b 222
(k 0x62a07590b979afe4ac343bd8e818c77d9668d9b6869ef21)
(k 0x4b53b344f334cc5079e2e9b33133a6a2e94a5abf877c5e77590a947863cb4a15587d5fd4d185935c8276ef30b1cdb46cb32ed63211435da7650d032e5a27998a9987bb15492f4ef554d15fe1b83))
(k 0x11b8ba06629eecd4352112d50d6281a1a10e62c5d2132556479465c88ad0d2d22ec534cff40d0d66dad1f0b13162e909ee10358c5d0d4cc8ba1ac534d9a45cdf2c5654ec5898b4d4363fa1)))
(b 222
(b 132
(k 0x50d0d15d9da52a6a9299a1a5ecc52650da1c3c24286c3ede928bd43df66683098a7f9e6c7114b9346774f0c786863bcc952fd33346064b9a60f322c3d33254192f32fe1eef345295668757)
(b 216
(k 0x13f3b5250d4cc36d725f9561cb153bcf33dd634321e799a25fc0cd309f7b95e68962558ef43d033fcf73e4f3346f6c5)
(k 0x1438ba1ab140cd331443ada50a069098aab0976d9ce13b3ad0c9746cef589a645d8acd068cecef8b9ee92a623fd550b9929dad13dd333ceaf37)))
(b 230
(b 216
(k 0x43e8668a02a3c5d333dd29040eba99b5e1ef30c9574a1879ba6682c61f7f4ca6668cec4ed374b8e53dd29a1c5421eef8ba6668a2aa39e64550f7b887bbcc93353334676c5)
(k 0x2c4b93dc8bb14df2ace721c43f328b9a27798a0f35c8ea68e66765eb5c6b92a869a20ef9dc5c9dcdf42bf9e60eb3b02c532d78785b432d5373473357))
(b 216
(k 0x6fc5c50e3687aecf7045a5e3680b448686bc3e86a3a5a9bbcc3270f3ddae689f6c51938b9ee62c5440eaeb792e69a2a6290f4b477c5c8bcdd33077b5ccd87c0f273b)
(k 0xb2cd31445e2a80a6243a06739ef3718a14d62c3c3be5a9bcef2698b5c2c843c5d33564d30b9a6ab3030bb3463679a1a4c9622c8a373d0dae27677c5cf33dc3be4a76a6681b466f57)))))
(b 206
(b 195
(b 162
(k 0x72966689b3693b45997e669b276c6d4f09727de66d97e689867299a315db33)
(k 0x3b666c52265c9a277a1290cec99b4262899d0ebebfa420ed6dc24fb334d9344f93beef290db4266617f337298a7da420bf72ddcc5485df17))
(b 181
(k 0x89cccf945c193a1629b699cb53b0b96d9ca5f9e66f8df64d0c31f3356cdf79a9a9da528b9ef21)
(k 0x30c30e86a8ccd6525d13325254fd3b0f399a76a19b6b2cb499ab2629f29d8bd99329494c53dd3ba18ed3e4ef1dec596b3521)))
(b 195
(b 230
(k 0x534b52fcb26dae45aa1c5357a5fa7412f3382a2e66a8690ac42cc8582a2e5f95e1696a192b523dfac5)
(k 0x77963a3534fd4ec873143458a82962778ef9dad42765a5f97258a42163338be4d3113ac99de6d992af90e4c93b68ca92fcaf629636b))
(b 167
(k 0x50c56dfac1ad64b86dded83a1cccf91ee7d9bf2104bd7d7b324b245b264c85ab250eb595e2f53a2f6fb3256b116cd2bd623bcbd2a4cd2bcb12d58b2d)
(k 0x31543544899deb6ab6b5cb525125a19629d9329898a7eb3521)))))))),
(b 100
(b 111
(b 162
(b 188
(k 0x2ed1b1f2df434ff324e53dc46dee7f8ff4163e237352153357df2d330ca1b1e47ccbafa6e1676b1f60e9394722a86a3755143d6a4e8dc1450c214dc49d6c6492a366f9f286dad0eed)
(k 0x8dbb633573dd5f4f4e556c76a7a939f272a760df17484df49e6b4f0fb46da66f986af8afccd977688dbb4df3de6b15))
(b 194
(b 216
(k 0x86cac86a2692a3eb786f37cd7958a172d8d0b044dda7bcacd142cae1c9ca9d8d10ed47e5694a4a85a235545c7f14cc9419f493a168ba543b63e7ba528b9cb15)
(b 132
(k 0x4cd769ebe515083699869e9def70839db94f3434a1)
(b 84
(k 0x344a7886bb42995d5476c64c9142a69929e9ef15)
(k 0xc31bced46c20d7650cace512b769be8ba367ca068a9ca3e4f737ced0a176a3e7b9fd0311576a06c9396ee9e8a49c9cabb86fa7aae60d11394694f62a9d))))
(b 178
(k 0x1074acc31217da0a72a1653d3d8aa56d328a9590ec3907184d1256aeb3c6c959ca839aa819e71108ace53a1432b5152743a22307315160eed)
(b 186
(k 0x4441f7a34a876beec685d7d1b63c54a74599a6d72be6990e59a8a6b98676d3c0bf689f5f26fa362ed6356dda868d36b850bb4df1950f2b)
(b 202
(k 0xff5da42d330c95a3664ab6f94440f6b32fd4217efb2cda27b9e69d3b43cd0646d42871766fa365f94288a0227b3b44501255213ce662fd1146d016888dc1d5f23711405da65)
(k 0x57c45ef65bd9934ca15ed1558dae1a7033e434637173dd0dbb8f94a4d3afce52121c21543485a637cbf57df32b))))))
(b 117
(b 132
(b 127
(k 0x9746ce512ec32847dc24f34ac939e69a9ca81a8b1120685a8a88a56f9)
(k 0x20c46d2e88a06869e656966d52228aa363eac6799fa61b950909742586509f281bbc7da367c91f40cf944cf72f4c399a12d3))
(b 96
(k 0x9a896939e5191ad4522d39079d7cef8192e4997a69a7c3adf28da327da1a4051555d3958d27465a24048a87aaacd51b5ad0756d39465cb11)
(b 168
(k 0x3b52b47d5f56d154f47d27d45)
(b 216
(k 0x8b3bcad1f0d51e66a35c44971a68f83b52735176227e8292046f1752b3ec2142d3e7d041cd4f3958baa29a27ea128aa6e24d2b3c89e0e58fcd50f3cd2d45d134350940cfb3b476a7275c9e2265)
(k 0x1a68b3bcd72b08395ac6a2a6a8ac45031e49aaae4f876a6a7d3f65685a9e8fa8a0ba9f27311116298ba3c93e126ed88cac5377)))))
(b 113
(b 132
(k 0x445f620d4f5152b7cb44a130c23f2b7c9fe5081931f95be49b41a2ad30f96987fb4d5a4b43b34cc33e52e3fcb34451b23685a9ef94184456689bed42d5)
(b 96
(k 0x530508d6ff174f9889213e47b19d0ad33cc849f2d13bc9f)
(b 99
(k 0x10327d2b484d341c651da7f9f2649e628a5d27dab11)
(k 0x12d1ac5d214ed37d2b222498fa6e8354527d428d609a851ad06d327c22b1f20c525358f88a8a47c4d8393e0d71f05d7c9da35c449740c206d514a14ef27ebec9))))
(b 115
(b 129
(k 0x41bdcfb1354f64296aaa10685b5d0527ced176767d2228da56af92b7d9beeb02ed3e3e4f91582883455ae174fb10596a368335c8b95bf4246366fa1e989260f32b2445d7687b13c5d415f6a1)
(b 105
(k 0x2868b11729870f12da2896b5483255667e814be4a121ccb93bec256931e51193a8a64a2aed3dc8296680a6a4fa56df)
(k 0xd141ce62eb322af73f4f339420c876f9666b92e4fb244593e3d9224b888c1d051746b27421e661493a9f76890c15451e507275bea1)))
(b 137
k0
(b 109
(k 0x77a5c43986ad40c9d3ccfd3b4e51aad320ca11114590a6a906839a657c20de6729de6b174913293e1429f1ac69a14ed4381be1e92bbcd33e51b355aec9)
(k 0x2da84ed10f99a1276884bce4e3fcd36aab47d3dc9724cef)))))))
(b 96
(b 111
(b 162
(b 149
(k 0x11b46446cf31532c8da66cbc756749c19b978ba628fa4ead8a1c15314ed978ea334f12568a0a8b9f27f8f953d978e8ab9e56732e9f9a27fd6d6b8da4f41)
(k 0x72c543fdb27d9a2818d937c1b345671b0ffabb2ca79b2939f6a2a0a9a9ca92a7a13749d3d8db652547682f9))
(b 194
(b 176
(k 0x1deb30f268c6d1123e81b948f9ca8b827cf33d53636ed)
(b 92
(k 0x4f6367fbb4f73bcf9117769be6c99a236ed364b35086fb453f1be76a4e1b39)
(b 78
(k 0x93339a23f93f3953c3123c5067247a9f3108f3d8a63fa4218942cd)
(b 218
(k 0x1f3313b43b5a2819fe77a42869be50a444e5da245e6869ba3b4de50cec22ea176a1a6f97e77b34b6a42799269da3ee5)
(k 0x8daed014e5214348bd7d3b092afcc74850d47cdf7981ca4c8f374ff0c576335175043393eabc6c3150876a8a6ea450b17f1b125779da7fb35a37f)))))
(b 178
(b 149
(k 0xbdccd2753d154f50759d1b20699a4f574744a9e66889ba3665b44e55f8b0cdc81a0a8da2f1123d4341)
(k 0x151504a0bcd573dc455635bd41545ca7f976d3099dfdf679a0e1caa12fcd1364ffa0a1a8ec44ef0a145726b7ad693888dbc5c6228aafd0d4f6720f359afc5be0699a84cba089334434566bf18eaf1b))
(b 186
(b 200
(k 0x1554ecd158c256be8d9ca3eb2cf3082b76ee7c9e672a7311)
(k 0xff47afbb726b7ced5b3ccb79426592a3e4a13b49532d2612b6f3cd662fd1b3b479334b32deaf9f6cb445a33920a58d051f5f22aaa1345db4f))
(b 149
k0
(b 202
(b 99
(k 0x1e729414fb1f6999a32144c5066299a1637d3380c5c5d9f6669be2af212fe66394df346771b)
(k 0xd382c74236f7659be7c9b299a54bf08dc75a62fd1d32ca97caec2024bc7521445be8f9ca658f95fbcc80a3624adf46cbe28279c6cef12959a222aebd8da26fb3357ed1))
(k 0x4ecd33e69e59a3665c74d158c5da366592a8a88ac74a169895599033e4fb415a339)))))))
(b 109
(b 125
(b 99
(k 0x3ed032f44b63294a768ea36ff12743d1b69a767f95546e06e52229bab2998a696887c252d4cd1b4eda70512d3fd39445f680a7687a0649d355150343d3b4e5ca6f84cd3d2d4451d23d0124e0b21)
(k 0x12da65dc84534ec952a4eb0bb3ada64dbfcfd424ed40c234d79097684bbc27690a1e92a529314d033fd5a13b49bac6f3fda6e510346a9e7f8ee808485f6774a5093955ad1))
(b 132
(k 0x1f28daed0f4553540d0926c2427faf45b4ccf926d76d32fc50bbc494a15f92ae5414c7096bee9e7ca3672a06ab91b3942f66596a22818eefb9ca0ad1)
(b 167
(k 0x50c242813b97a96a86df4442869556b94973bc4851122d42469364b9cac732cb29429ba427c8ee4bb447da12379ca5ea2ad3)
(b 97
(k 0x12ebf36423ef33ed7e7f942d137cd31265e9423ccbd25ca11e6509a24bc6d7ee5)
(b 174
(k 0xa2a367faf4a940c9b2fc3ed421415dc6da6928bb76be4c737c7697a5684f638c09bef93b53f5fbcc7d83ed166b2457ed110f4a9426384f2829cbcd5520687a4aeb4557ee5)
(k 0xbf2f48d26ce524c7f87fb4cfd3cd155ea4a17b4f689ca5d))))))
(b 113
(b 127
(k 0x7db34971396bbe49f3b432e36849f24cc0c771fe7c9e66ba3681a4e09eed40d7f11)
(b 163
(k 0x46c3e622484505264c91e8ec4542d9090c6d4281952cd1268da324ca6a66a16505170fca694c9cb5c9aa3e429ae8d5e876a5a81c4429b350b54b4cef)
(b 151
(k 0x9fc0c9325d21)
(b 159
(k 0x17ea9121a7b64ed02ed3d7b1f37c46d27c09da5351b49d1f3b6aa11f1125d3ba09be93)
(k 0x11b453dda650c6d3544d0132d2d37c6989ab4c4d5bb118d92eed13e3b92e6ba42093b093e27a84ed47e22f3)))))
(b 115
(b 99
(b 174
(k 0x2668dce4728ff46dda7d9e7411177298e699f66f9ba66836682794e4dd9dd143ca7e759266ec9c46dda699b21db395059a6f9bb35)
(k 0x93105769b26f8ed4352d37d9a771e44f8f287055ca680becdf669265698f210485ff1b66a766f87db34ff829aed3))
(k 0x4849ed32fcdd3fcf33f4951117c8f93cc80b44cb3fc9a9f2e5999da0fb88a450547d4f222e543c3ce72a794f8fbb64e21ad14fd214150134dbead))
(b 117
(b 103
(k 0x1a2928f934d0a45cdc3cd026989e0f340b2da26ea7c848a0c6d292850d68a02759de69b34555ca46d3f505e6206e53cc9375a2a3e46d689bb11)
(k 0x4f9e7113e4534f950de69347ccb0fb3fa06399f249a86d1))
(k 0x1430524c9f90a425267eb94a68e65352690a06f347c284e53ce6681936d1))))))
(b 117
k0
(b 94
(b 105
(b 202
(b 72
(k 0x1a2a0af4cf1849332cd33346a9e6273116897a50926c710576a12689fe7ca4222da666b2420a77354e5b29f21cb09344f9a1905285a67987fb34e53ce2265d070c31d61cd723d671ae9ace642b3)
(k 0x2129f415074749748420566649764ab34790b38e91d144ba8391e0a495358732ec5123d9a3c99459a9e1887db1ccd394c2248f24a91e5e880c3cd342592d7))
(b 194
(b 132
(k 0x1093ccc747cd3334d540cb3364932f4f7)
(k 0x619848123c59aee8f8f20ee819841e68264a1b77668a41be2228902679ca4787fa54e54359a3cd7c2bed53263e6388313cbd37c933962223e72b1d3e192e53fd9a71))
(b 178
(k 0x17b88a3f071662e862248a31d4f48f1e420d6663a06106e564b5c9faa26ba5a63d7f5acc788a7a13f514248e9a7052f6bfb26b1c453da0896b24d10f3bf9a311434cb2ee5671)
(k 0xca9563d1f5dc712127b9fe8f9aa7c8bdce55b82c74790c33099e3c8b33e4e32b))))
(b 109
(b 72
(b 123
(k 0x311ad051dd3758d351223ba121d97ad727c395a69097635e067693c9583bccb4334c72c868a8184861e84a06ef34e6acd)
(b 99
(k 0x4e52b2361bda64ba422431146ca67c818af4cd968a0a3b114860b451ca888d64f9af350bd0949e0c79cc44ba6b8723093f19)
(k 0x834d47746497046bbd9a8292ecf1117c8ee445aa8293e6b99a4d9cad3)))
(b 132
(k 0x68986970a4cf0c79c862a10379dd926a8d550a3c06c29419925086295090a5dde509fe699ca24a87bbd9206a973948d34cd5286327c82364281bbcd510977a5ca13943e586649aa72a0e6a61)
(k 0x83a550696abec923c0fd050ccc22e8d61891d4790aa11449714230a9e47a461decd5453747d2b9a829a849723c5093e4b91a8290a0eecd194d325c9f8e9868acf)))
(b 113
(k 0x1fe6492e669c4669060c95ecc2974fb3c650c2408d64f8e208e99d1769bfd9a1ba6923a6123c8104f498c26399a6e9c622a1)
(k 0x791a637cd353c545b27693e1067169bfc19a65459064f92ed119a1dc716fa424b8fb37c5b6998e9350a3ebd))))
(b 174
k0
(b 111
(b 124
(b 180
(k 0x47e8af7324ef394779eea29facd26627c20a65a2a32b347e767f976266c9ced1b515faed)
(k 0x9a966b1a16cd9046548c599cab78babda167b9f6875041da413ed41938276ed86904299ad7cfd13b4c4f746e8a86a4a91a8307))
(k 0x3343d184ff24c4fb0cdd0a4a4dbe7bbe51f03d3fcdd5e88db950d1851f14cdd4148ebfd3e3f8496b6acc75234d46d45464a3672d0526ed))
(k 0x4859a4b9f654a8509354c90ef3b53ebb37cf932c0eeed5e99a13f3f2f58620a7d906bd28a82b54cd65ab43fe3e20a974850327daa61841b943b4ba7cabe819414755f72c7c57e828e90f056499ab3)))))))⟩,
⟨(b 154
(b 188
(b 88
(k 0xbd11a6993e6d92e25c9f24c4fccc8540d7e592dcad05d2f52e8196e9d030b656e5684a5e86f95246adc8a59a1c6988a54966569b271)
(b 76
(k 0x2297eb32dcad3dc90a065fa52d11055f9be819a29f11b509b62cf2138852107212fd3a6996e1613384a22a2ad14384fadc9b27482d9)
(b 100
(k 0x12421d6e5d13e5eaee42820af64e7d)
(b 64
(k 0x1c4649263ccc922cfec74a48190e7b94a94b4438819d524db44c72950e5f962d91a64b9560d34db1cfa6fa068d9629f)
(k 0x3445d2dc510df5b966819b68709f26cb2359264895a589a25b942558a12ad0334cd90b281a7d1637c9325cd32244db1cad40d0e49)))))
(b 200
(b 179
(b 76
(k 0x1bec92e4bf4245fa52568bf849be81b45491093ba064398a9bacc6a97e769be68a7c208ee43886a7cf962a062a49f26ca1274a990e3f94262d156ed9)
(b 111
(k 0x1b29f24ca90bd6f87a54a1cc52acaf952629d65ea3c9d)
(k 0x2b5725f9668b21cc50ad689660bab34795212eb9344ad37ca945c14206c94591e499aa59aac9d08f2c8c26287a5c9561b6bf234a12b5034593a9f)))
(b 176
(k 0x4fd2943cf7252f94c49986397b2d4dd297d9b657a6305)
(b 173
(k 0xba6a9ee6faac3ed296aa4a93a625ea7c3665298adc63a529dc14173273e91e649a65b85bc9d431c4f24e90ee5)
(k 0x3b42f4c7769b212eb90c937d8782a1a6dd64ab0dba2a6e1a6b6b0e4bbece582d3e13274cc2fdca68a5211ee56c857cdc9f395270fbac9ca93ae7052ae1325))))
(b 176
(b 210
(b 167
(k 0x12d2bd2913f5265a94bec325f73b0dfa3c6d31)
(k 0x5655f0d9a699273a3737485310c9948f28da4a9ba62237354952943d3147adc13f47b55526d86f9b6bd3551b7b9726c8599528f1246146cb927de62cd213646128cb97c9db1f))
(b 206
(k 0x13f46cf31e66d9525e9aa649a263868964bd76cdc366428da2e4d5ee768d93b4f799adc2f6426c9da242f34dd293251b3b50626696a6efb37c9bbcced549f23ccd536cc95fc12edb799f37737eb31f)
(k 0x1314cc12f337d9da98cdd3b06fdb53b96a6299c143dc9f246ba6f85bbdd5e9ba1e76a761ee9bd6427eb35f5fe3735)))
(b 181
k0
(b 186
(b 208
(b 167
(k 0x18f6d55cd10fb2491ebd06999eba57a6309)
(k 0x10d09fafada899573548545424b6a1a729da1b672a7cab84cc43661a648c7364672fc8d2e5e66a84ea7c792e5cb0f26e8ba428995684845d14ab276de09f989e70efb))
(k 0x30a7d0520aa3514ab))
(k 0x23e2ee50796ca131b1a4f90a39b96e43a8a1e956082b73c8e35704fbfd0d9688f3946924cc72ccd12e4729e4ab8b83cd14bd2dc5b9666f9728f366434f))))))
(b 144
(b 100
(b 115
(b 66
(k 0x29f311578da3f4535d050ed7d876c6d0d4cd3b34eae7cc9c6f9ee729da8fcd437e0a7ba6a7c899adddb15)
(k 0x2dc3d27aa5af6a9ace47a8aab975352948310520a964face83a4ea787220cd727d051a9f49d))
(k 0x36c1f64e8a90e226b7215094a476a26869ff1f1a8c912529424cac7))
(b 88
(b 176
(k 0x9ba26fb324ed3dc6a9f21856e1529aa76bdaa6358fb650527e4f9662633d829530a2bdaa62e8d55f1163ebd)
(k 0x11f175450ed98a1e82a124f96613f0f6cc9c6c9ca7b952598af3651f2ac8a1ca852ccd921a72a7c1863e5eadc6b35))
(k 0x23e6a9524a4875b9fe72a123947d3fcb74fa8ac70a924ce546ca55b86ac549353d413e835e1f57236a7c9d7b47c7ca97150a90bd0516d9)))
(b 104
(b 66
(b 112
(k 0x116d35e98e709db4f0a745a4e4dc741fe83284ed5e87097b1b46509648639c5cb41)
(b 100
(k 0x12910617a6abd465574250d3b4798d337cfb5ea1a849f2709db27)
(k 0x8c8fe849e43249b2cc5b9364ba3a7f4249330b1c23e8d3dca528adf2ccbf49c6f8234b28369a5b2b034ce6fb8d9f208d2785dda849ca7b84559846d068d7fd04f2bd)))
(b 50
(b 112
(k 0x7935c7d29ceb12e3e94e8dc74d31c427f1b2ccff699c253856c6d0931d920fa8f24ca70976394e7146dcb41)
(b 88
(k 0x4754f2f541046a82bd69872b1d1b0e6bd5f9265396424dc65e9fe70a3a5994e87)
(b 76
(k 0x17ea0b8c8296e75aa47baccc90499651f839274b5094d69e1bf1f43ca53ec9f3dcbf2ce56142591c43ece65990e7bb4cb727682bd)
(k 0x43aa4a78e24498e5045929d16e327c310c56387e649be83a3a248ce1aae31fc932a4b26b8152d3a09cac7324e261))))
(b 34
(b 88
(k 0x1f431cfa592b4b733c2825ed154f2ea1c31cbf27ceb2e4fa599a667828ae54f1d)
(k 0x549165e9924d9124927c9329c591f4326822c94e498a2a7ae4b3027d3664a127d63a3659926549c661037cfa735e952499d61648b5997213abd2cc8b27c7d2e68279))
(b 86
(k 0x9127966595e9e4112d31f482b924cc73aca30d35ea06639aa0e2e331dbe75820a4eb928ceb64849af4b2192b9539242c96624ed52a48eb24b7639d65c883284932dcb32a4b90b98495259b268261)
(k 0x193412cca32f4eb38c6296628271284872dcbf5e9d67929c17e7f1369f4258e46d3d0e67fd04c953d2727d7a21cc73ad5f1050751863c743258e4f8915ed05727d)))))
(b 84
(b 76
(b 109
(b 50
(k 0x13572b5d1f5153b3aca9a769a95ea795315054da31b9b850b460a199b672a77411b25ea772b)
(k 0xf55a50a06c18b63fa12d12f4410ce4297a2d9da6b95a0d91ed144135c52a522e8b6a9283096889483a2aa0a569a868becd337ced4150f3852512c41db25ecd68a34473418346374155d4f49e1265))
(b 127
(k 0x1032240e7031e95a299227d9bed90246c31b6c886b64e3455bef909bd5d4b4d63692a9e2ee9aa96a9c6cdf8aa06939054951716d5097b1ba0bb4107054d64e83a366fafea588da1a52cde8309)
(b 115
(k 0x11f6cbe41bf4f8ca6aa0c253f4b4ff0914da3620a776f9feed076d3e9a8da6a2788aa088f7f8e60672d85c830f546d3)
(k 0x1da69adceb5048f11b69952a8a3e10d49adcff394db76a5a049c6e82b747d2b7ca12d9))))
(b 88
(b 34
(k 0x8553876c75354556e57a12d90cf2dcf62e9fe57af42dd1576a5684b1c6d8d64295a4b94eb3)
(b 50
(k 0x46d4f2bedf4545449d41b7a2a8eadd05049ddb1f41515a7a3a16f273acc72ccbda0974365765b8ff2a4c72f5a63945d3e5054ec9713d672b)
(k 0x53ced474b329f054dc4f425275040bd98a14ed36e9e8ea0b450a9b7a0a8e9b670a825d0414d6d3639f32b0e328cbd69a825482ec9d1528c61505dab7)))
(b 100
(b 66
(k 0x52d454d5570d799d3c1a6bd344ed8a94f23652adcd72ce6b7749c6d8bd699f2aea1a729c29398f2b)
(b 42
(k 0x69a6b772cceb02eb4d7a848bdc7cb335e6b4f0a9bb5a27b98e1bf1b20d7b1511f699ee709be639672b)
(k 0x309ac4929d830ed30b0669adc1eb5c59a7aa5aee8dace83aa6a2aae2ccd395853da2b72cf065d)))
(b 64
(b 109
(k 0x12b68a6c5d24ca5284354f67c93746c676892e8539434682a7aae728c795a7705040e56a52449b2a50968926d7)
(k 0x3b4095be5be6b9ca9aa4c9b1ed6ed9424d32948d9ae8f9d6a92122153649a066fb1c3ecdf6c916488244858db64ad509c26394a4d89b2c42ea8446d426f92252addda2c4912b50d35ca129612d1))
(b 52
(k 0xb0a9db25d936f940ce137cbd424c705ba9da24b93634c9b3b4df5e846e0a95a2c3b6367ca669386a81add5234c9b424ad25d8e3b4b72849125d092b42ddda7ca56df31d26e3)
(k 0x59cac54966b7a6a4492650893c35053953576a134f3446c8d12825ee569da7a9ab65f2819c2639bea78c753d6f4d61228aa747c0cf1b42683054ec7c8b6999b6415a22090a56cad66eb))))))
(b 194
(b 34
(b 76
(b 109
(k 0x548a40de77499364896426d7e4135c5e9424d95e7294340c4568a742b47f2b90a689423d95e2751f26c5dd7e57cacd7ac8485b2579cb4f15f07237411265294377a28f946caf3961265)
(b 129
(k 0x3fd6ed908db3c7a7faf4b9)
(b 99
(k 0x365091bed12e4a940c9f17e4493e759525c97a37c9d4950938503689af1b)
(k 0x15ad92951f49531424515b264868afcc9849c25ba44a927c2b5264f93a1c8bf13e719a2b7324a98d84fd04d17293727cd947d092a522ed))))
(b 88
(k 0x2ddb2489525cbe49f09d4f94e6288bd3d6eed31c6399e282a7a7cb25398ad305393f33394af1fced1ec53a14b2b3)
(k 0x3f8d2e32445924c9f29c0b74f926ed3e4eb47d2b424d7308a524cc9284d75c9f4b3)))
(b 66
(b 64
(k 0x3656f7b4acb935c528b9345094d884a94d94889138cdf3acb95086ca4c91394105b284a6cd7599e42ddc66b86bb8d664ba1283942a3)
(b 76
(k 0x1a2b72f4bf3e4af364a50bf6c9927696e192ed37c9b68a4407a9b5e972d31a28da5638876b460ea105ed066e75acea78f757e3e236bf1c48d959aeb3)
(k 0x14f4f3ac1fd0ab94acd7064bb509a7a2a266e35750d3dcc795895c6cd30bd699c63f942759a27c8e4415b816ef71cb4c7baccdf43509345aea3)))
(b 50
(k 0x931c4492747d0e25b9452154157cb70e5a6849668f068bb53a0d1234969d35d6669849b7d25324ff3850334d0953cb92cd42790772dd3e529123895a09f49b14cf1c4d7508b32dd1e61)
(k 0xa7ac420d3e24841a1434d7a7ca12768e5464aceb2e448b1cd91229f309f4b305996656af98a54a12768ed244a2a56d32cc59a5661428959c4612cd3e0e4691856e8f))))
(b 224
(b 88
(k 0xedbb8d4b30c527e8a2e876b156f411c45990a6988a2e96f1d07159826ca97bb54e53e4c936d1b6996f2b)
(b 86
(b 188
(k 0x3fd033eca911f6cbe4f731c3fdb227ed5639f264b4c8fa5a8da06082bf7ca426d9a2b3)
(b 132
(k 0x3650946cf9)
(k 0x121425251277dbb4f9071d4c97a0c6c215a648871b2485769f293a371f0ff599313fd0d768ff4c5a6354d15b42555d0749d1d47e369f06c9f54213e456992224ee331cc51045061a7fa369f2a5dab7)))
(k 0x1da7f8fb1c3b56ed135c2f6935b9224d9aed91a26ca1210d6f936b725d0346dda959274ada69f)))
(b 188
(k 0x4ba7c8924c7d3fca928ceb08f639a28c9b21c49735e36b313f395053fcc96394f46db26fb4c22db2388fa5191ef9)
(b 180
(k 0x1664f904d7344ad28471082a29ae452dc2502e5431ba5a9e7d28a9f8e296a127ca36a596e8f)
(k 0x116d3bbd152d4242cd2735c45458ba129625191e1a8fb4f3acf91378d9a698a761aed33e696414d335e9f15))))))))),
(b 74
(b 224
(b 102
(b 117
(k 0x1173ad4149d0f4bc20b179cafe75a5e287398dccc1671b44ca196a86bb9ea3664f2b12f87a128fa5679859bccef284e53563707)
(b 118
(k 0x24270d34710d19ca0ee73ac30e36799de4292f6a8f66b9d72d08ba1e82db0d990a5a70a0e89a1e41d214bd535dceb8ba4ea1)
(b 119
(k 0x9c9d6b30be419423e52544d0f485fa16649c6e2ed91177ca42849ee82884a765a50873a1525335c2d1)
(k 0x8dcb4db05975b24a10f76a9a27c9de355426d8d5344a13bcde6b81b28d79cb54d45d2134ce13bcdb4e91b26ca936cef1dca135506bb))))
(b 104
(b 96
(k 0x16bbf8da6186197ed931ce53bca1228821b02feca1b95bacbd3748daae959d631)
(b 84
(k 0x18ee73f50535c410df419aec91c40f62e389273f4df41495c8492a1)
(k 0xc718463dfa6ba5a739212cd27234d7418c71bc830979bcef335f9046b850b1cb3354bb334e134cf7304c231ca12ecd93844bceea9afc499b263b4c9271)))
(b 96
(b 109
(b 125
(k 0xdb14cf95dd43212f51055eb4c1caa195884a36a19c98721)
(k 0x8dafcff3dcd144cf9484496a693a5aa1a420e4312e9ea6985e8c48305050ce5022089697a49a5c77284f5189a69f0a1909ca7daee1761b344ef95a027a882d7))
(b 113
(k 0x1210f36fa4a87a2e77a35194247a9f296a4269c4ccd25b010f999a56879de43d214ade72720293a4237cfd35cd129aa1afcf72994d486321fed727cbf344f754e5b1b)
(k 0x44db2829ee698c649d0f44d2b55492a26851eaa1882f30d1214a64f8831b5faa42fde64e4a38488f7e9a28b88bb34d937c82b4cbf41d42424d337ca918e42bd)))
(k 0x282bd49c809527c97e1065921c8f33c71599ce242d72550545c598926ba1cd150b04185666b97a09f599ea6b94261254e71a88ba84485ae4f9eeb334d054bce299043c1cbf979aea3))))
(b 188
(b 214
(b 232
(k 0x2fd6534c2ed075390e6985fc3d1f7ad3435df2778d7799c27fa0a186a72c4d721cf568cb46b8b337cbd414c33452d4e838a5ad755859bbcc3538c7494d74156321)
(b 246
(k 0x79afcc93e45d97e50aab2d595275342fe0e61a0ae108dcb60e93a9ad10b383a0a539bf21)
(k 0x1071ee9692d534d159521838a7485652ad718ee5d6749da914db8a0eaa8c217ea72c4c37084c94e452c64377)))
(b 244
(b 228
(k 0x1a6fd2a321344e117e6ca428286ce05c26f9ef1b0bf44e0e588b17ea3aed)
(b 180
k0
(b 232
(k 0x11b5355d3bd0544cf53c4a895d8d9df43082d75e2a89df212aa44d55416d290cb4609326797e414ab2f434e32bf4e89d4851353883c4cef4844ec6d6365)
(k 0x34dfb1b44d7d5c41debf4171f4303f5b37d8dc8446e5a227914a450a5a76b64f78390f3ccdf4850544c3665a70a8668a9a90c6f1f67))))
(b 154
(b 228
(k 0x485425fa740d141c6efeb1)
(k 0x242a6a867e97e518d937cfd4e9324856277e3c2aca13d4bb6b9fa419214392e698b25f94d50cd30bb2f5ae68cb4365765e9a277c853a3bc3be867ca9b1b3d5130b363c85637f))
(k 0x3edf32123ab2a0e7c90e7aafe6855190dad27))))
(b 164
(b 232
(k 0x58c95515b50f133978bf344e729c878dd4cd768577)
(k 0x6056b65d2f474084b353a5e9466094f679392d2c52747d2555d2f43ceba9ad61a68f8ee6c14f1d43cff22a5e75e1c19ab3344bb4e962309d777))
(b 200
(b 179
(b 102
(k 0x59c4e99a3f4832849d619626a8835db6435509cba5ec102cd3a313572e17e9d5651f356ce106e54b672d119768956799fadd11d5df2eeb)
(b 108
(k 0x2ed053dc45ecb2f1ca5e9bafd096dfd77a8ace5090ed1)
(k 0xed2a4bb2cc25ce299324d33dcfd23cbf0853457e7e85f94c9734d7a084b6d879759868b6cbf34d769d020afcee3653a11776af50e13ebf374fd284710313c8e23dcfd17c45438fd2091ebd3ada6ab)))
(b 161
(b 228
(k 0x4dc8fa4a94bb4d311d84b9cf1)
(b 244
(k 0x21f5325d651657ec64a75351d2a696a3b3313745f1226fa16996245d2d4dea68e917476cb59)
(k 0x8ed6d65191ac92e465173f6ce5894fa149d5320e2cee747eb28ce642cae7acada8cdfc2fe3e8794e8ba328e96387)))
(b 143
(k 0x31ca136c3b66e973e4f510f61a12a71055595259b4c4fe1e7c9da97a4e2c4a7929e2bf0936197a5f861b44bd5898e25e63d94a73ad5717)
(b 125
(k 0x1dda139c9747455b4d773d477a0a7ba2e7f9a67ca741378cb45da77a5a45d3f424e74b60a495f27fac464ab2829f2879fea7)
(b 177
(k 0xd943cb32ec50956589a25d8cf39cab2c57aed)
(k 0xab79bdc9ba5282bb4266ab79c75270edb2a7e99a62a6905939f294c24b89b682a9a2edf2415a6acc7c166f756db66199255894aad052cda678a4f0f))))))
(b 212
(b 179
(b 144
(k 0xe153942d90a166ac505264a30a1215b27b962252a7689ae519e2bf0933854e438c2c1324849a29c946bf84ba7cff45d6d4ce5eaa8fb364df3de42bd)
(k 0x32b2114394a6f07058dddbb1d17f466a62c4d7909d67eab213d314855137d332fc37eca2ca9f5d6669f97e364bf3466ea119eacaca656a72983e5cf1))
(b 161
(k 0xb3909a676a7f07055c860e5de3b5b49cf93c489a0e9999a64897aad212658e518cbcbc615fd82bb889d653313a58956bcc851d5dd7ae7)
(b 125
(k 0x3ddcf2145cf95dced13784ab6769e27c9cf253fc69c3c276127c97a6094e559e24c8b2c85cf05)
(k 0xed30cb156cf1212739f25fab6484f13e53f56d23251866994e4c9e273983052ac1b6ed83a867ba4245d09739215e53f92a3a78a4e7cab624294ab7073c61e13255b1ce7304bd4760b5d))))
(k 0x12710958aa28ca2628ca72c5099884b53253b5c4865a78ac428562e7928d329d77153bfac4539627397a60c8637393ac29dce1575d56ce78284aacce7928a756c699d638aac87304e723d778dc750f))))))
(b 144
(b 200
(b 120
(k 0x11746cf73b51f33cc7)
(b 108
(k 0x45d9ad94244b73224e934cdfa4aa3ebd0fd8ba5e7f942c71da93a3e92a2e638bbc5d1f7284ba1636d1)
(k 0x142b3345826498e4aa1c12e4a9a6bd284d131d5e0ff57c14e5334c359a743b91a1a6792fcc32ccc74e817aed509e4af2ccc73250eab)))
(b 212
(b 167
(k 0x333594dd531667b97b21090d9ca35e96724cc3284bd2bca368c9cc15dd1d)
(b 179
(k 0x852bc5e88243982ab3243657e7b84ba14a159da2b1)
(k 0x76a87132ba72c5ccd0b1669566398321113aca2e7fa5299aee8385897afd254f730642fb4740f53a518d133d211649921c612556649d1750c4e5a27b9b3215898325)))
(k 0x3844b6269b8d18d925416427ba2eb14c48ba0a579fe989ee50868ac636c5046d2ec147c745084bb44e128461acd7f4e97e4f98220860abcbf31cb3839476f)))
(b 154
(b 96
(k 0x82a86938a1b6e3679a62a686dc1643390db4b9f672a661cb37878c32fc2feb2c58dd0437c5e977215dd427b9a22851346c853457f2b)
(k 0x5dcfd2e54120cf5254256fd64a8641a42ab08fa5ca1a0964558bb17663aae82599462ecc91216fa84d12cc973f4a395a1cb79175bca14867275857c7c4164e9ba5b0f0fd2fd4d41c6e82c5))
(b 104
(b 108
(k 0xcbd5d6741c63d5bcb863c16fe6ecac3dd0676882b1d927c8596127711b41b1533779bb41)
(b 96
(k 0x1e72741c8297a59a361cb333bd1b5f9fb574749094270890a36834752d699f256d7e236e12fd872b018a85be5488db14316c98e6e9660c333afd1d11b979e62098a830316fa85a741)
(b 84
(b 99
(k 0x15741ced23d1d129709f687a5a828df76cac16da6759827798e37db20f2bd31ddb41)
(k 0x4b5075752b3f4ed08f8e9666298e618bd2cc2149cc37e8b330caf23c47a66208b6bd3b506d320a2368291533419dac9))
(b 120
(k 0x285210d90598e59c1c313ad870bf778ef1058e4b4ed4251f45cff2bceb3343bc363bcd95b55928492769fe75c6d074115b1e72e12d0de5d067e8c750a4f2b)
(k 0x186672825997a6f8bd8e9ea4757282a0d070bd4183bd05fa5c8838ea0ec9077c1d8f4762612a83599415cc5b3d4ed469aabf)))))
(b 94
(b 108
(k 0x4851b59ca99da8ca0e7c88d98507686b697aef57077a5e5a6285ddfdf2769932b09559a12b2841bb50745cf94b44e90f1b689ea97876a2e8331d8b41)
(b 96
(k 0x344c72f437db650abc5049f4adbe7b9a2bb1b645d212432db7a0e072790843134cc5a092d284d320e56b3)
(k 0x3caa424976598f283204778f24087a2ec92a10af6497677966256df0ecb30b369d065a1927b2ed06236af2ccf5119579865dd05b60fb82d050746d2b1b263966af2ed4287)))
(b 84
(b 224
(k 0x829241bedb49d825e92b414d162aa4a309f4792a4e8df30542519a2bb20e182a1484c33e4f7ae847a748a236a130d0968abc36e824e9274b53318b2b4851e61a0e1b72f5192ab3)
(b 214
(k 0x8ea6e82a4f5711b7ba661059ba74b1ae8c52c5a34105097a792ed3a30c49589472b)
(k 0x2bca32c60f5716783b1e1871b4b4bb304b1bf8a1324f93bd21bbcac6285ec24d317ab331ca12ed3a76859a5caf041aceba5d9f6db0db5998e6c976a160859b44c91a263bbcdb3656341)))
(b 64
(k 0x9f041ab6971dd724134c8d23ca116625e77aa44b65687a42a1b7b1490a4e8ca66243094764a98a1e424d13852128636166f71668db44c5284c7a08ef2fc2ccf94b9da4f8c750b4656b1)
(k 0x97504a333ca10e15f9764847b504bb598af3dcbf5049097ed12ed869d068accef39507474f94baa6509ea242f711b6eb449128656b1))))))))⟩⟩,
⟨⟨(b 242
(b 200
(b 201
(b 144
(k 0x36d82871de8aac49d2551d0b18f93a9b982d1)
(k 0x474951b69d1a2828d14a50576ac4416126192a649828734c4258f589a66d89a8e8ca4ea6442487418caa6a1a13b8d9d6413b4655f93a12aed414c958aac7ba3a5f8b21ef2b3351d36d6323))
(b 129
(k 0x4dcb92a4a127c8f2ec4c94282a7673afe9d3ac43b1e8b9ce46cf383824de67290505134652763aab)
(b 165
(k 0x12a608b25ce84412fce741cb8882a68ca73aac152ed5f95e599a22cdce7ba743dcd9798f731d866489dcdd2b335de1dac730d1b39c4ddda43a4661a1283275a2b1)
(b 219
(k 0x3b4fb20b093dd071618daa2639fe99a1e1df1d39cdb21ccf1de499927b9b6b184cdc3de36739a246d3b84c342f5ce619a23b5055995f17)
(k 0x109142609624258e142df5dc34305da82c5c2eda27ba2e4149f344bb76cdc425994761a5f9b6838ed8ba46164870bb2cd1b30ac49d2643b499414b3588ca2c882ac4f72ed174393b999b9ce97)))))
(b 188
(b 104
(k 0x30cbf1033b57e7a90e649be29ac72f52d2fda6f350c418ca819928e8ee3250e46d3a0837bc0d4358aec21e5a8e93aeb0df969f68e97e1be87475da37e06a1)
(b 94
(k 0xa135d1d15e618af50a3a419824b876b45768717f619769d0c3418a1c8c61598c755dde1a2ed4b5922a43b4870e43163aae8d93ad181ac465)
(b 108
(k 0x2cc8324c912843dd056194220ab3325da87068afcc27090e041cb606d16187aa06d13dd2d76d6c7796670a9a1ee7db44eda188331cb32860723)
(k 0x1426197657a1cf51ae0d196accd32bcc343a8c20626accbd25ac3176d3ad857b4cd146ced2f468aed0e9d))))
(b 212
(b 193
(k 0x2074d5951d077906613d5622c93a8eb3436d666797e212f521d42c1072accb1919865acf528458c863669b5d050e53ccc94867650d21325f6868a1434b12fd078da0aab)
(b 197
(k 0x82c74d311b90a1c32521c19da8da650317e50881a0ca16ba0e8e88bacd0346d2158c8c34de65f962306d3284bf8d99286a0a76830c25233b63aab)
(k 0x40c829da8d884b5c1a2b3589ca7f9a66dbece13b458868afccd2edae699c283c6e4743090c8df6709e616287c8e06849da1ae86a9b238d9928ea0b3f)))
(b 208
(b 197
(b 144
(k 0x34d56ed0bd769a681a426b0ef829a24b9223455e51d0c6897a57a42f7)
(b 104
(k 0xd70bbc4a1a769a6871949d2fc6490e66606b1)
(b 94
(k 0x12d47437cc95797a41884abc832ed1d59a1c653d496a7450d2159986668ed31e06b1)
(k 0x59ac4c15bc9d0b32e49a30876a0677cdd2158d6ca30d14e98626ed128e1260a1a26f83769a6870975c877cdcff284f345d4d4856251a3b23))))
(b 195
(k 0x12d535033b48b9ee709ce84c3c0b177e0e12a69da648ed385093dcd373c142074d91877d7612829db15)
(k 0x1156ba9a81abb235451f39d1d0df3ccbb344e347ccd45ceda38aed3517384f38785ad8359d1d5d8acb505)))
(b 156
k0
(b 180
(k 0x266a1a9afb28e908e151d5d3b66ec7adf05)
(k 0x14d1ae83866ac4d33ee4270ced471566b8509630325cd34847fb5e772d11b5897e5590e2cd1b394ff455af43079ac68eb0a9a949da1a287285072fc5939c1a303769de499aa70ac67737)))))))
(b 230
(b 144
(b 200
(k 0x284c12fcaf37cab2c4f709dbf9573b13a5792a105bfa06cd2bd62d106cb0cbf9b98e9987bb35620c786cc4ff2cd56fd)
(b 196
(k 0x12ec131cc32fc9f284af090ace0a7b98e61a8e98a769d0c7989da8b820e6ed1484e182a06b1)
(b 208
(k 0x306a399a769ef374b43f4b1639a2608fd5997e5197a578fd359057bcec55942609324e946578b1142519625799a72b1c9707fb1ce55590a5195e6faf5fb31)
(k 0x58e8435cfd98a1e82821d32b3284cd2fc952741df03bfa0a98a46b113b81a0aaf8ad4d1d))))
(b 184
(b 108
(b 165
(k 0x20d66ef38ce13749f115779aa2ade657986c704edfecd76abaa89297d9e62afa166656d1)
(k 0xa166a66d1434c3484345f67b8a1bedfe3ee421c337799b6b30c37ba2e43d179d9c24b4f795850b5cab7d895484d125d9aef))
(b 132
(k 0x12f092642fcc3779ca7f97690a1aab0bd778ee619ca7f8b2a10779dd7e4392e176fb3bd428e872ce4ff2ec95344c3419b6b3)
(k 0x15b0a1608ca559df1d0832fcf3255564b946410bf608384ed60ae5426993e591665e98e61976559a60bd55a8486b04d16f9c687)))
(b 104
(b 200
(k 0x21c5f93a439cb09474b10c983861bf50e30ca14e84ed8e832ccbd32562ed13a81a9a8ba6e83a3a2f417b1d419043b58e5ea1dfad3)
(b 188
(k 0x3bc8190e7e9ee4ecb46f9922fe06adbb45da068e9ee5ade67584123dfad3)
(k 0x2f4b93b66283d6c1fa872c61e90879aed51043bf706698caa193b0f3de5a1befd2c4ed42465276621033bc7796ac4d347431e5a649a68742465276774f13f908bd3be62275a556cd72c66757)))
(b 94
(b 66
k0
(b 108
(k 0x1c3052560d7adc55390f49c9ef2b255672d5043b8a1b45061087a7090e638c70c4871dc836484a59a95b4606ed)
(b 96
(k 0xd13acbd2bc699debb07aa094f4e5054aefe2ee2a085d6b3)
(k 0x50434e0a5092b1d0419856650b5c284f6698e140cdf192d3579da4acaf4ecd15d895b4ca113439094210773da0cdb474509b682a3b412556687))))
(b 84
(k 0x1632b274d7304951c2779666096251b0c63976d31575055e27d760bd6fbf4c955d4612f4135d824ac246faae2cd0337e564a992a98b32ec9508395ac682ed)
(b 214
(k 0x8ab5c3906899ad74569e2a44b9424d1663ab90fd509da25682dfcef61882bb5154b52141d574752b255669d081cac95a767b99a87ace5a82825676b33344dda2c4a8664a0d2b04ed073768c0ddab1)
(k 0x1652b0930ced34c4141c699860b2a0c15667791e9d28c5084bb071d285723bc834fd6261)))))))
(b 254
(b 200
(b 246
(b 195
(k 0x20a9d0c382ac4a122e7bc8cd301dddb05535627b9b68e8ca99076bf5628e9a620aac799a28b9ca779b2699ee87)
(k 0x20b89565034ac872cb0d34d2347c92972b09c67b9052ad2b7ea134306ddfea27297239d3982a3e55c5c4ca3e739829c96286956142874fc4cb4e562c4c14aca134e474d))
(k 0xed4f92a55a1cb10d191a7ea6a12252edb284a5faab69c74990d1415337e8b2bf55721c4a5565cb4d1f8e9030934b9064a89740d3a55bf4b934e6e162d142515162849da6d90e559a673bf6875b))
(b 214
(b 188
(k 0x2c4d10d14e942919a6519ea55d34162f7b5942d087bdadc21039192e4997f76942b128c9d68cdc0c3bfac49d68ac2b59465589d35def2d0ed58942558f3699c31d)
(k 0x4dcdf3dd29534fd414a69e61faab5bcf72e64a1cf3782c751b50c19b235451b41687153d424b3f34e3a8da0691859cfd1b416420d191dac8eb5c2ce3b053f68757))
(b 212
(k 0x91a7e6995199c74018de439da619427e9726992a6093a414f350d212433f3f5576b4ac4a9665c9621ae4ae0c4ab049f4ae4659)
(b 208
(k 0xb1274d75cd1d070935150593b830c28aa869bdac0b322934959e65097a57a0a87c1a2a8f142b7966a19da699624396409db7c9672a1a6ee7)
(b 226
k0
(b 196
(k 0x68bd50563d337f35d1d23d230b7acca130cedc18b123e4629b15085336b092c5d154e982589ae5189d2c416705a1a0715306d6e7)
(k 0x9ba3d491a27ed0cd30d37ea86688d721c8f2ad23ccd342c4b2176ed2bc590ff7ea0a778b260accd130cb1438c228505134bb559336b)))))))
(b 214
(b 212
(k 0x105bfd353f5044c60a90a526ba571d41c8283edaf23545214170655a0f43)
(k 0x2a3035893b2b096caf42df41d4126ec3a56679465593a8aca41dad1424255a343a0c151d3dc26e82ac682a6ade5bca92c44a942a0934ab8e9eab9068d0e46c3a6eb39995fc40efed0b328ad3656d7))
(b 210
(b 144
(k 0x1a28ddfd074c5230992c495275a2559be7b866b0caf2f4b310dcbaac957ed04769ee5f94231cf74148d9ee82b4562608aebbced41492a1e81a3ee509bb5ec282a52cd5983459b034155f15)
(b 200
(b 184
(k 0xc194dfcd1254592e4cd2ac410f78d956a8a2e3dd9ab1)
(k 0x3b43458220d6f7693a8734cb90ef2cc8320a9ba850e176312cd3a5c82071b689c69f92b9758a648d871c0d0d79aaa31c63ac476a74877e9d6ab))
(k 0x2fe2cc1c237392af2e2cd5d2d23d9b29a509329fa0a76a62d6c542adea2c93a4391e96dbc21d822cc3459ab13cca1254ab1046090e59966ae9b8b316450b5e2b23)))
(b 226
(k 0x1233d503082a378943d34ab15691b066b8c24ca0b4334c475437e9729192a4b8a1bf562819424c83957f432653a678b250d4d4dc3b4ab9ba0a61adefd48d0f41)
(b 234
(k 0x29ad737d49414f73442c65647ade22f6f738833916426687609669f897254875254d4fcb14ae4757)
(b 200
(b 224
(k 0x3f5a6ab25ccf16466a0a59a5655a750d1fa82956608db2ecb38b9ee87)
(k 0x1639711b68517cba1ca6c8c7eb9c26ee32ad6269a122c91f059bb6c28f9df374350e4151b5351f73845db68733d3714d71ac6477f))
(k 0x162ab35c8f3f49d5fc485628aa4639d05106de95ce459))))))))),
(b 50
(b 242
(b 104
(b 167
(b 115
(k 0xc52aaacada8fa128c89a20d05014852f26679a126ba42438fb3b44b42521509cf5705fcbdca7998a84909314a139eb2212934ecfb909876709d6b9ce50876a850943863abced3ed8b4f)
(b 121
(k 0x1094793ec92744793ad325e99a7695a8e69a3233642a1084d3c9d3587e499c2c5)
(k 0x212ef324e11048734cc3126e31c26195e66abe3e8824eb7437d425398646884bbdc2475a6b91093b98a2fd3b3245059253c24f314f5398ae1779a6909c6b3)))
(b 197
(b 216
(k 0x1f33318e4f9c65997a84aa6772ec27e3677a12509c7030c97598e4997a9998679b4c435091fc9d235d65ea5691b143cd3e599ca5c9867082ccfe64bac8f48ddea7)
(b 220
(k 0x64cfd4d159a6a570d09fd46b29594db6bcc3ce32c31ba95be417eeb4f9666395e6488bb5cbf5ea5671b943c542599066ea3e73a1a45cdf5ea52499c721)
(b 212
(b 115
(k 0x10751104714acbf1a69d1e67da425cb5ce7)
(b 151
(k 0x6197e64e24b9a433717e6395e669665d91a61a43510a15c98e6485ca9cc95fa0673db52b)
(k 0x1f676a12c9063a85724f97ef30d95c99259be499a42869c2669da9b9aec31d61e4b96c9262fd66648932758ee5)))
(k 0x799b277c7434d7321cc58caa64feb26490d95831cfba6e247288db957e639ce50a5b7337edb41))))
(b 188
(k 0x90b1cd9237570899deeb3750d2f6be324f33e50db3a4225b133e56143521a7889c6cf94ccf150c8dc86aedf11b50a427cabe868d729d7e4355f59d8ae3)
(b 179
(b 212
(k 0x51dae97a128c9c6a0e243be8ea4d7c3668650d7e6199a81a924be42708bf364c32cd0333477b868f5110671cdc525be6c9867197a8b9297090934c9d29ce140d7f6d)
(k 0x8bd1f4323292949d6b69c69b9593c4dd38ceb4669b674744a5d68ba6e1d670ca517a3d7c77a9aa3a321d6c529c41718b92f4b32fcc5466521df5930e2f41))
(b 161
(b 212
(k 0x31dcb17325433cc0ef475f9426999270a5f130a7b6abe84a8670ca434ca784cdc535aea8a5eb6a6f21)
(k 0x5ec5d5314dafa2e94adea1a5e8e84b58a9f1dce12e69e5ed44a6889a434d45e9e94a3a979c34715f47dc61df0934cc9a6877bacbb364bd3962e9b8afbad47315194be5341))
(k 0x7285352984a1a96abce547e826bbcd1733422ee52f6ce5d84fd9b1754ebab9877a1acd3e4f325217ad729e669bb96af01))))))
(b 102
(k 0x68b151d2e45c9864f904b309f509869dd7c3bd72d704fb65766e89e918826b86bc8d868706d98a5fbad3e6b99a6186bd5d7226697aa64135c493ac30e4659d7c426366199a72d9da301)
(b 112
(b 99
(k 0x1412150104aa0abe29ef53ede2698f280c14969016fa465d9ca8d8b7d3d3b48d5f3951b849a62df57535014755f34df6d7)
(k 0x49afcd72bc95101909b613b35bc5055f9c24ed011e30535da6a5057accf22767f30d9a429234051b4edae18e61294f92123ca9e7a8826bbc43bd0952c060a97))
(b 96
(b 144
(k 0x35cbf414af03ca9642a0890c169ebd0d7a19a263a0a699dac3)
(b 164
(k 0xbf5bcbd30cbb475733ac10561aa45ea3694a6e41accf3570b377976639a2618b32ecc375d7c31cd13657e3ad76908f93cd05395660df3edaea527c852ed7b67)
(b 154
(k 0x20a72d9c3eeee57a3e699be20d04eb087d9d3e8f89f75d7cd703bcde79c3dae9b84fafcaf31cc382d3c529215d8699774d27d7f2b)
(k 0x35ccd0a55e98e76c143d57e639766b85ec14d769a434d29ec30c52f5a65d9ae15e7935d667c8504f29f4158687))))
(k 0x63a04cd25caf38d2b08182a5257a8271a56a9077aecbd3554224ce120d66578af43a7c4f98a668af33cf246ebe46dae95)))))
(b 104
(b 212
(b 102
(k 0xc324c30e9e5fb643be9e669cab33243cd76dd0be8697e508e2b9)
(b 96
(k 0xdf364e5334ef30cb31215095e6c9665d9865fa074f252eb105699f2dd)
(b 84
(k 0x57b1cc917a64d3ce5384c317a7938cd72cc639f657c8cdd)
(k 0x142ef2542f4d74a85ebd4d74851a6387ab1c375eabd38ca9485424d0379ca8d24da66f9c21525ea349f2cc48d7a59a0d9263904e705ca357e2f42d075034854275876af4613ad092e59271))))
(b 200
(b 102
(k 0xbf4a4b92ccaf97e629ca61b8c7d9cad9)
(k 0x43abcfb34d29394bf27439573173142087cbac4162a8681a5272b8c3950e4e98a16d63cfcbd426dec78f14fcf942529afbf45c97a638876997e4e863b8d8b05))
(b 208
(b 167
(k 0x143109639667193ec524d214bcb910977a9ce1)
(k 0xa1314bf4ac18ec571abe5c9922697e4952b3edae73d849d06290efba39ca4e94e31487274a73964a1ae87274a7316574d070d1df66698a76877abccd5bcf93964b17))
(k 0x51e3b874ace33f42860aa3a565f9fa97a2e6bdbc4ad925fa5e4ae064e882a1ea89352b1c65c90475a75a61c7233ad8a0d59699272bad2315edd30cb94254f5f))))
(b 102
(b 164
(k 0x75ca505314d70426730577ae4bb2b6af942949ae24a84cdd47ab8cd4a49f28672d1)
(k 0x11f3e4a130c2cd72619c66ec14fd068a869a8d99ab0a0a11ee3415672b050aecc32e44a59852ae5af235043f65653d868f95e829ba87))
(b 112
(b 99
(k 0x8db44fd0a53083c9855f2c86a809a614b093ecdf46c6f31cd326c1414f7dc95e272a3691ae669abe9c89cc25253652d46cd343eded7)
(k 0x3b8e259afc4135cd30f21b74340c7ea0ad3384ef52a3411b2c882d1ab91d7ea2e0b24aacca5334af052b94fe599360a53d575bd23405ae97))
(b 96
(b 212
(b 144
(k 0x4bd091523ed4f5e87dd3c5ec1566d7)
(k 0xf92ecc72bc345526e98ec334c1bd425d9a65799a61af4958bd394f34ad5b3e4ed9c85ec15373c9d669acc619ba87072b0d527587b294eb5998e5d9371be59b34529ca63c167301))
(k 0x94b4ce7afab6a7ade3c657a141410e8fa09d68eab6fd4e4628f29590e73ae69c897c046d9ca5e887d35257785ea94c3829e74f1217d9ca1b2c345cbb5363679a5617ea530ca934cc782ce6ded7))
(k 0x15f4138ca12ed173341bd661de815090e41b5c54942598c27390e17b2321ce7ab8bd3147957e8295))))))
(b 26
k0
(b 212
(b 104
(b 107
(k 0x81c85733ed170ca69abe8e8495896c2fc8784a2ea4a4281c343654214277759c271)
(b 143
(k 0xfd30cd92349d284b1324b314259a2e7e9dabd3043ce8650a06699fa75869c3d0d45d032b832d951740d2a1d6919dd5b464d95251334cd6bf)
(b 161
(k 0x2958ea12ccb1234f92a4c11f246a26548a19dd0377afc4ed995f9fabd0a33e8c20c3236ba527c9d609ec72f5fac9)
(k 0x10d3e513484f11f27ea1a6b861c0cd94244ae1aed0d995a125ebe417f23879f28499290ae686bbe764b))))
(b 118
(k 0x1354323084abd2e5d92a254b33ec9b2ec425c25998e8b976af50a1cbf)
(b 108
(b 167
(k 0x3943bc9f7097ae721d333ec4b97e529667dbc4f91a263a724f8b35e902ed)
(k 0x50984f1076c5e46c1ab65988180a5645d3b3f5e2276bf345ce9f06396650c8cd93081bd8ef3344d97890f104811fa50bed0d255ced7))
(b 100
(k 0x15f092fc206027d95e208bd439e295a7c76986599e257a12ada025f868afcc31049f2cc50cde7da42bd73c144ade2438df3bc84c3c99bedced7)
(k 0xb3b7ce417a7950966870d12cd3e82c046ba72272849ad330e53ee429cb5c9f5e98ee7)))))
(b 162
(k 0x1bb053ec156c943dd75f59c599e261abe7ccace704d5e879a0a8f1e46139d8a668b3335625d9093e4f137479a324ae1a84a522926b5b5cac710fb29f6a1a2e699f284af55741)
(b 132
(b 196
(k 0x52b9d51314f30b3849f6639a66698a96c142ccc32b1424a9e2519826285be42fb42495599773b)
(b 188
(k 0x10d629e6a1cb428556f1063c84c530d6d5f)
(b 184
(k 0x10d39477abe94acf0f3cc28da262a663155658a52fb06ab14f326cc3639ca1f6c539517425335e8b318b5f2c5de1f6a32c5a33b)
(k 0x1842f4de5d9821cb67309a2084aa4b347d7d5b21e66d9d8a58c053b))))
(b 197
(b 104
(k 0x17a87d055f0b149a2eaf3240cabd6988692caf334bb485422554931d5b4a5095b5212ed92df06a99b7b3b50d34d0fa0a4699ab6c1ada95a3abf)
(k 0x4dc578f295a1d5f154bb256ad97e3451d7397675a74364d5344cf336f690a828fabe7890f4cd9940d2191ac48e8e2738a0c5ce139d0ec1))
(b 177
(k 0xc72cca3304bd142ab2c5494cc0e591d4e670f2cf3111f7d982af9d68ea03471473ee3e2559a10eed39d823955741)
(b 187
(k 0x474ab0af4a9428eabe6d8fb58c8c759465898255c042564624d566d9a741)
(k 0x17b21d1d23e4ed052121aada432b30466a02a0a62a3a562bd82282fb51d314ad2134d56202afa7d413ecc12027d9a6ab4846995690cae9adf)))))))))⟩,
⟨(b 94
(b 108
(b 127
(k 0xb326a2a8962ccde728c224c450b3840d449649ac355063b9741dd7a9f0a1418dd22c8d4e622234832860607a9f22c490a4fb3bc5d0bd1bc920edbdc1cc2258522ea0ceecd)
(b 157
(k 0x549aaab3a49f1dc8d9566aa0a789668f93ebd36c50543868b36d9de374b33fc48d06bd90854ab48d20e0607b6518490bfc8d4fcf116554e8290b74eecd)
(b 167
(k 0x4a4a6cda9d04f13bc1da9f7fa1e849e28f95366af42f6a61e8b6909eab3)
(k 0x9f66b6c282e536cee46a066e97619a8b61b64d53bc16dba50906709de3d5aab3024aacee0ff249dd9a2e9668f8fb3b4e533622bd))))
(b 105
(b 109
(k 0xab335033250514c17d7a2d99a648a147994f5)
(b 115
(b 66
(k 0x117414c93dced052418366a9742475746da276992e9029838c6469aa108e28eaac12e0e6f91e2fa8264aae79)
(k 0x8f9e4e90f713ce321174ab027d4e0a6f8ba20aed3edd2559dc7d81ec9ed541ce924ce73ea3a1a2313ad393b48f22aaba6a9cb7ce311))
(k 0x7c9bed93a4f72a41f2e9444cd32a067ab440f266995a27b9524fb0ccf)))
(b 109
(k 0x2ec7106e388ef3548d0499063f279c4312a51d8293ec940c54c5316d9a0c505344df8888335403f7c8dd9a2e9aa74c5c7911e2d8485f2cd3246e6a8be39c141b37cca4f9eaa1)
(k 0x2a466992419464f8fa6d88308388a7c5d3a45b364414fb318b62993e0c66523c531f424dda418764f8ff298de2e1e4936fb3542bd065649ee4fa2e16cd92f49f126df3d542bb))))
(b 126
(b 115
(b 167
(k 0x2b4ca619db4539c39cf32715a619ce23f41375da75a3753)
(b 157
(k 0x3b4a92ec9124c971750b048addda66a3d5314536d5a79)
(k 0xed1e41bb3376a1e94add1f2b49da120938d9bab77699a6aa3e9f0ed3c96203d9f926ed3e51f2c4dd5b9867f87da84c30e54b83d49c13e7eaad056eed3fcd54f8a14e4f92c4c33749f3fd9b17)))
(b 136
(b 111
(k 0x2a4db282619b6489f247bdd03324f30f954a528aa0e3691e4fb7c46dbe8ba267b91e26b1b41d234ed1549d3e449feed)
(k 0x3dcc9043c8d264fa0a588f754b0cdf13e20ae13ed4540d528991249a127b9dabf0df549da61a1230cc936d3ebb))
(k 0xc2a124c236fb4d4c287a5239a16498cd2ec9aadc7948dbe24e0a10570b0dd624cbb1ccc31ce61cbdeea947cff)))
(b 86
(b 125
(b 108
(k 0x17aa98abd4c556896654c8cf558c0ab7ba9ce53d51458cfb68ace9c8505a2ed60cc33e511036b3a2a46789b454dea8c88daae2ad4e4617b1711b88c64444b2112ed2a5293dc9259d4e82dd)
(b 109
(k 0x14101426a0a14c7507658b2b72b4712843d462758367f97a36a7441)
(b 105
k0
(b 111
(k 0x48de24791d1246d5e8f2ab23a31a4a4e9f6a2849c9d3339cf18288eaf48924c6541c9d8bb2c1fd3ad1)
(k 0xa14f9de44afc274a18289493a38b2d453dc1c6aa3bbc4a10869668291b740d47165b44c95faa4d924c849562c8fa389064f8823292e4e8a0b74f127c8f1e542bd)))))
(b 143
(b 117
(b 202
(k 0x2671d5bacc59444712c4f541c4110765946af9eaab16f8d946619da0c49d65a7c79)
(k 0x13d4e4658196b328e76ab9ea231957c17ab7415960eecb184f559d5668a223cc9c888cb196b33648f1856e8a82694707184f53c48f559a2111518a449184591053f53))
(b 167
(k 0xa293ecb2b4ef2c4789d68ea2a8fa1e2c53d57d27475dabd0cb5163a9ea320b7af91a4eb2ca12c672a99ea54e2ab3)
(k 0x5153e449de28aafb2c933c5b28aadca12c416e69768a2c6d27569126c9624b8f2bd0c95997a508823c962d1)))
(b 161
(b 111
(b 127
(k 0x14551dbd535dd630bd5fa74412c458c5455d6264d533253d284b115479afad7230bf4e9e236a2258892308f341)
(b 149
(k 0x1418d96689a8f173c48dbdcc93fc28b419da5e9eaa6749e22f62b05)
(b 105
(k 0x23aab6faf49f)
(b 193
(k 0x2f4709566c9b69f9ce78bdc2cdc27797a17aef9d9e28aafcb7aa6afa4e788599b2ab39cf93c6ae8aac6df)
(k 0x152ab3c4bd154e71e48f24c9f026acdc24f9b66c897bbcb324d7ecb0f932c456c92e08327b644541566519e228acb3c4db3bce77b847566ab28dbf5d)))))
(b 117
(b 104
(b 212
(k 0xb38930aa4778e2b31e4dd28cd5146ad1926a97aa99f23fa0733)
(k 0x28e83d4d4547491a3e9f9b26ed7d7f25e93a8a3895aa9dbc1f2d99ea22af865cecf34be4eb58595de65a5cc9c468a0d97cd54f332cc915576af6a741))
(k 0x344cb5f35a0ea2a8ca9104b1103659e250a225e8829f145838a9a8e4697832a8ca940cad286de26691bbcc9346aee9))
(k 0x71a2a4ea9a66769a27493ec945cdf2349d2b4b1025b7cb145d562093a4b8f2748b30a98290e9f364971e5424449d1049f0925191e64aace91e55abd)))
(b 179
(b 117
(b 202
(k 0x2ef0732c6550d5308f8e99632aa6bfe4d6723b873c5111c29c8cabba86a9a236f0b711ade65942558f294a22788cb5712e12e592747155aee35a22588821e26d45c6123c9f5b8f341)
(b 146
(k 0x8adac5ad973960d2341d1914665ade88a5e83a7353063658c2518598da1b1247918493344a3259aa4ec6d184d11e4a33dc57e76b7a0b331a3172b4df3d)
(b 210
(k 0x598fecb2f4d91469f414dd1ac8f0aa4122a788aa309ba47c447399679031aa5da709127993e6a83c682ed37d7a152f33e4892f47f2ddb2ab)
(k 0x193a0c4450daba08833d1e51548d3908910c3d1556e47939888d6134f211f5f59c0b75ebb4d9af9df410f132f275728d57275ac48d5693a72888ab4468260d112dca332d97414411e6af19))))
(b 111
(b 137
(k 0x48cab3c4b3514af93a6f166938a92cd1d57d2f54d56208f28893a4768a4b)
(b 127
(k 0x41acc9f3cc4b10356a2e6c9bc70a0a4f95a799626312e24ea3418d648d394f527505454f95f64d41514b1454c6ed)
(k 0x1411432b682bd385253bc25dc24f9120c6b31bcd536c895e9d2789de57c934bc4bddae93fcf11e4589267f9e3456cc5c9e832dc26c9db3d7495aab8519673d8c865c74b1a289f3b465acc792b6a6f7)))
(b 115
(k 0x514ad3bcd113e4543c55a4f92f4150e0aed43cd90872c48d284ef599b2142b327c64c7937ab5da4bc5c55962f71453251954c87235564e9b6378f2df)
(k 0x4b813e7165c159246a2e4e96250accf7364ad0b358946819967b92e6c952208f22cc65967170976cbdcad55859c5cad4fb0cdf))))
(b 71
(b 197
(b 111
(k 0x15b0545cdf769eebd30ce73e47c9da869ce569bed905ea7dda7b9066cb2c37d464f996246cb20d152c5dad1)
(b 137
k0
(b 117
(k 0x7928da2779ac5197a9f1043553e51864bb5053bd6656912222a1a3a91a0eed3bd0f354d95eaac32ca3779da68864bb5035995ae9)
(k 0x4b9a258b0c0718490705649625693a7b942b3084b260a6c93e147051e55abd))))
(b 215
(b 137
(k 0x15f5b9349d)
(k 0xf30b38493e5bbb43c88caad8674845666ed43cc32b56e6abdc2f61e2ccb72c41e55a4faf5da749ab17025bb5091cc835e952659c24b96212ce13253342496c3c2b4a15e99664bb56705))
(k 0x16ed926c5bb7cc92b42adde186d92f477ace2e0b755b64bd2cdee1e2b76fc3c5e9be2a50d27c51b445195650cccad37d7e4f4659950f23cf12b4e954ca137d6705)))
(b 111
(k 0x709e6cb444ad27cc93e4bd3642f662599e6df09ca8da24793e499fe2733337d4547527505235e899bcc7724d17434c93fd96ed)
(k 0x143a0a3acb82b24142b3829f27991abf364ad37cb1082bbcf95f93e2623cafc9f1118aac693a66119b6c4543a0c15da6c84c61a89a42ab6f9eebd)))))))
(b 100
(k 0xd1091ab5a21bc9776af4d53bce11da7091b3b50768a06779b6b713b8da0a73aee83aae709aa6d91b4ed1541ce74e4fb7783edde88a0a1083298c974ee375f11191a7ae71db07355a2bf)
(k 0x2f4dd2fc3d0c45524cd109f5f97a1058eaf5173dc4fb448d3555a2465e8fe291049321c9d22e829de9489e7bc756ecb))))),
(b 230
(b 212
(b 104
(b 149
(k 0x142950955e95250afcf33245ea32fd)
(b 193
(k 0x41ca4a121cc9041419924ab5c9d0eb729e67cbf4595de89a1a7c8ef819a60ee9528465275cabf)
(b 171
(k 0x5fc3cf320273a4284b64c917e64b8435de303)
(k 0xefaac3d090ef8ba0684993311436bc4c919ce7ec84f91093e686282fd4a5a77310f73a1294887bccd93bd036b9c2394fb4c62e0ef6b9c32334cf939c73b26775d))))
(b 108
(k 0x18308cb474a439bac1bb44f9665c82cd06616b8ed3eccd689f32320a1b2d720c41c15553099b011216a9da4a9de70a1e25c952f4bf2bc9327db239521284e14ed8e283174847097e669da99c15a2e7)
(b 112
(k 0xd749aa44752a3081d665ae9728c7d12347582828c21de77665aea1)
(b 100
(k 0x34d6f48cc9246b317e339d7010f36b9faf10c3959de649766b83f60b2b59a1c3edae7e986709a27695e2ccbd345093852134e0ae7)
(k 0x70abca90fb57976a110f54a127693e3b56657a0a789ce9503b4b382dbe72759ba6985ec14dd438c380868a0aaf1a29cacdce9d)))))
(b 162
(b 200
(k 0x27ede849cec50d92f6de2cc8f21de2688f26e9ce9d10d6397a689bab103958ed32da5a8ba06465da0bb76b1c9339509869f2ab)
(k 0x62a1e8ed7d6f254a32c57759c14261a76dea4946af88fa93677896255cace7))
(b 112
(k 0x6ba4c590eb499ae4aa0c651f4af28c419b62ca463130548d174063a21254882616ba5c1360a919a632860c8cb278a025596f48cfb18f3920d1d665aea10c39c882ddc7d809174ee46afa82b1)
(b 132
(b 196
(k 0x17f3b0973093a51bec2c4c32b0f14a98a58890b9cc50f14a98b094b56705)
(k 0x30c610b347986c51e6afaad1d254a32c53b07754872c3d663ed46142c72f556394ef405313cd86167293ed6217a61a8cc517a619deab07db46ce77ac677230ab308ab7889daaeb662abf2b))
(b 252
(b 197
(k 0xaf049a1d425f976a9abec10e7afa8d2b15f75a8243ab673a74ad88fe252191ac445d425897e4e9ce95abe75a3aab)
(b 177
(k 0x1dee1406475359d4902c55668d4e46b7a33472129895e55a1e7d9ca305a341)
(k 0x43d052b48495a824aa8e505825052b4cd474855625655b4d535049530521a6b7c10ec12ae4613aadd754757e0210f232ae8329)))
(k 0x87ac32310343e52a69da72d053913359d2134646435313e4e5344eda0aa69ccec848f14eccd37e82c1aa68eabf05))))))
(b 254
(b 212
(b 104
(b 123
(k 0x84d7d373b904af2e4bf39cb114377a0669a1292b5c871fa709da9793e12641194ed2c61305)
(b 108
(k 0x1035fb8ce133440dbad91fa106773d50530b1c3ed2a7ea2e8c9ea829dabd)
(b 117
(k 0x73a866990681884b74ef7a93439dfa4a99469a068c9de7aa0a9d)
(b 99
(k 0x76af4bb40c31d0e4ea0a6b9724b03b57687048c218a067a9720d99a672425ea0a5c861a1d52398361844906d7683)
(k 0x20e828c97282904f5474e710597a422f5fa73976871e67791a669ca6c972d71868498e6e8f2759769d)))))
(b 108
(b 144
(k 0x31c4258e5997f373655f10f599b23bdf6d70d77798e25c95275a264b3414f84e64955e9c2272e12cd092fc9cb35a305)
(b 164
(k 0x1375549f4bc779668d95e66c14f5)
(k 0x1669531cd74ac6b94241a0a1b27760d664893e142fb27cc9394c31670584882b952b325da61334818e3344ed554b99babe2cd0f40c41becc76b99b2323695859bb4e131e0a87)))
(b 112
(k 0x2852933483324d3104134951852e5f84abc4e134d4232c1417e614b9e269884bbcf5164832ecc734cd950946d7)
(b 96
(k 0x5da84bd1bad3082b457e5e9a663b0c8cade242adce49734e0aa0acc4a9766895e8715220ad7599466397e579ea75c049c97a19b99a08cd109599f6bd34e0ae7)
(k 0xd73e487414ed39c2093e134bf46cfb3e4ed30cc734cf14060a286bf25d030196df093edde81accbb34dae959194dcc92067db5c3858e879f676c150ea3)))))
(b 200
(b 104
(k 0x79a1ce341434dd6d2976819fa9798b5f3b438d2a8298a1da79e95fa97dbc0cafd69a525097e82a86394ed2550e7a8e36293b73)
(k 0x414e31425e95e629e259a54e711f686ee43ade8b9ce087b7a3cc339dfa71a740fdb9a7d0eb108354882bc52e578ca3ed1d50962b9))
(b 224
(b 167
(k 0x6b92ac52bc4e5427197a619fa9d18e3d97e619c64aa8c62a564ac3151a4e94249d3d2f30dae999faab03b935425f9a624c832c88324cab208cab9)
(b 207
(k 0x21b4f27d5f09da79727aa4262c7cfd4e43ed43364efa7a029c83f972fb31d0d45d1f4b68e156f32755f87b5c4ea427991e30886b5d21559c2184e3629fb2b)
(b 162
(k 0x2752b)
(b 177
(k 0x12ad70d12ecbd30dae4fa74af47c24ad73ed19a7aac1dea16b8828d8cab9)
(k 0x147041af90eab50c9d4e4a303168f4f71946579a24a97297a724ad4353c4852f779f6495a3471211770d2e64a1f681d1e3695ce5af61)))))
(b 188
(k 0xeb55a1cb1344f129a3154d3c5aecc84ecb60a70a43835dc1c6eb5592ebba065898b5f1be0ab69a0b99585ae284ab3b4d116577315c75b)
(b 216
(k 0x27f5949492bad0f07d9c6c54bd5678862aae0a73d3c3ad56315e258a3673a4747166558ab43d47629a25796251c04fd)
(b 208
(k 0xa6a2eaba3a7e96a6efb0a3d35ae8f99a4f946589c70f0ef2e4a92c5ae6fa2e629c63141887dd358e49b5ce738cb155c942e5e2062cb6ba66926d7559cf05)
(k 0x414c51255c8b946e46629ea2124d39c92c8503316725dc20b5dbb88aa3ae539484c5809fb5b60d2f)))))))
(b 212
(b 104
(b 193
(k 0x3cce71065f8fa43942d0d6c9d2c52f1c682923415e6709fb83)
(b 149
(k 0x4ad171c284c152f3f529)
(b 171
(k 0x5048da46a8acb0f425210d7ccc0d2b)
(b 215
(k 0xd74ac212e7b3a46add0d03385295b52f50443cd938509adb3337)
(k 0x1caaf30c8da19f351484adc156d22ea987db5d1740e6282b0695ab620cd33649330c8d3e4e13cc84b268617a4696654934285ea7d0d36b93e499ce411065d99259a1c45c794bd7a759ba77a748b89)))))
(b 144
(b 100
(k 0x18f093b4e15b50f2b6ccc152f)
(b 108
(k 0x90b651718e212c97da368793143d1b3edb2d727c4e57b05066c8672989b2869f2a8a2e708973863676a8224339424615b476cce0ad1)
(k 0xd157a4299a84950688c57a50842462b3b44d93b5413ed0f5998e9d)))
(b 154
(k 0x212f51aea327c874ac59)
(b 84
(k 0x68cad86639ba9d2ec4cd429b8fb384bb31cef95a8c46e46a0a56b1117387060c3830d13fc8cbb50542c1)
(b 184
(k 0x549828e9344128c5984b985213cd0f5c946819a6d727c3ee422133740cfb68a6687a2e2131b394cd0c2fb40daeb1)
(b 64
(k 0x2841dd665f9f22de8dbd466eb68db5cd93e542b927ced11b90a66989c295868d45da79a1e7c863e55a53b4dd6660a11bcdce4dd068a429be6d1b9c9bb09c1ac4d3)
(k 0x9d04aaccc331e0a77a565c9833928c3d4b18299a48a564ad466b87daf4c73b4e3334bf2ec20dda59a0666b453a090ace0a66c2499bb5033ed0f4ad6d53)))))))
(b 224
(b 167
(k 0x54b149c92ab330cfd38c9f2bc1427b23ece0c56faccc3334e39c95e189ba9d1ce43a8c56e56a0aac4cc4d50d219c9a63ea822c84cd42559a66dd6deab9)
(b 207
(k 0x262a0e253356c59e829fa42ada675110e91a3a7aa4262c7d392128d9233cd67879668ea4a7da72d70a1308b3b14a3439e221cfd35d572b)
(k 0x10e62c8d39256a09c6a8ace97a7221b594ad33545af61172b39555450f4bd3391a4a8e83bdae7dd651b9c8acaa39947d0fa0c5c12b43d053fb3956fd)))
(b 200
(k 0x684eb39d2302c74323082d65fa60a3ee7ccd9cf14ad77)
(k 0x21dc723082b84ab5cace2373791d6cf139d2f54c166b98289578aba2c5cea9a473906369a4fd4d50c3b50f497ee0ece1a26b9c7a559d99416b72b))))))⟩⟩⟩,
⟨⟨⟨(b 200
(b 115
(b 129
(b 179
(b 66
(k 0x1d64992419c9314ae4b31b48f)
(b 50
(k 0x46bb52d43cf72cc311245c8f2499673d3742c90659a7e76a8a9384699cb312c8387ca418892a12be8f)
(k 0x249bc7d3746d0c93c9bb3d2e41ba593e8823898a14ca4279ba18a846490e19cfa62879508948f)))
(k 0x4141c572368c921c4a1bcb9329424c51f1d41c4ee7e7da52b29ee7fa1319042acdf698a666f9ff1713164a0a6e9e64bd297f9662a6ff2ccfb19cdf9f91f0f))
(b 149
(k 0x166588b2313148719417ef1284b78da4e11b32bc5924904119592b9014adc9e508b25f95aa18ad4382c92c73134c902c25629e41244d5b8b25f88a8f)
(b 137
(k 0x21b2d0c596c15432dcf30415b98a1bb6d2de7a1ba772dc255085f942dd329274b55954d437891f1b)
(k 0x2fcb73fcb343505314236c98790f96a86f3334125aa339723c91e59986f74248b9aa599eea1a6664a12f9))))
(b 121
(b 155
(k 0x47adc8184fb248f49da686cfc93a329da4a8e9724796d65d1d46462a4a251952923d2217e591b4e320cc995bb42932740cc94961ef1)
(b 131
(k 0x7bcad0d4151743cdf1e3032ba82856c3d253167efb)
(b 163
(k 0xc90a996986988b39298ad339cf133434cda649725b81356f1d4798aed)
(k 0xd3049bb4df8788c9ecdf34d377db25173dd0324a5498618b7f3c54f1495b99262984b923ddb0d21296952429428699a5b986499e2126b720d3723d290614191ea1093329a662b25db05))))
(b 109
(b 50
(b 179
(k 0x7ca4cbf3b4df1f2d5384c50e1a69aa769f24b8b9235056998a81b247fa9275a32135c647adc25dee70972c3)
(k 0x7fcbc1e225b561e84884b24d382a333b078bce1f2b0b743daa79a32849da708a6bc5094a592fb))
(b 66
(k 0x186310416491d188fe5b92a1fcc9424d33cd1914ae415b1b326327c99a7fafe2c98a16ef72fcf9314c9948c3849843e57e0c5865ba32389726d0ed57d6e2c9928f)
(b 34
(k 0x236f949b4c368ba30b0c269624b94e236b938b24232f7269c62c49d21cda38c6123d292e94eb7)
(b 64
(k 0x2344f41c324b7279da5f9044b992591da799a67f992c51926a95271)
(k 0xd53ccf938c2783bb4cb7324828e83a168525694e18ae4f104b174e2232f32dca94249a18846d92f1384d3314b2790f238836188bf324829f29721cd3314b26d)))))
(b 112
(b 123
(k 0x1297db8446df6879e6819daa91c2819a69f11b668832b49129d037693e5251d27c6d23c65465a6ff1296994e479e276a0709)
(k 0x16ee1236c3414ad3fd1d3e4418f90ff7c8ca39a0d035b8493e54ecd1c494952829867b844a9c4d1948d4249f4141488241aa4718d89fc750f79824c748323ca94641056e5493e419c647c6dfed3))
(b 136
(k 0x3343ddaa7ca6299a528699227f053e55232afc932b434de670a068499a7b8891c646912d3424ad38636c3)
(k 0x11b6f8f23698666b1404f7fb4cbf308620b2c33352681b8cb73c48f10f6f986668e22dc8398658942818455f924797191e104c311b84a1a308dabf23de2a9))))))
(b 188
(b 109
(b 88
(k 0x3dca713415264a0a452f4f95f94e59)
(b 102
k0
(b 186
(k 0x72d245157a4f9e4c73c42f4ca20a8d6f090e3d4f5bcc2e3)
(b 60
(k 0x12ebf0b86485e9e819b4414e546d7e629f2649848198a6992e79)
(k 0x82bd1744506ceb38c4d1c438c972fd0720992568c93898412e9f234293090e3c962106410c41c57a790b741c4d71a3a3893e628b73163264984618e28d89d314c92c497769b41793)))))
(b 115
(b 88
(k 0x146654747b1f4591f608398914ad4cc851eda678b5c9f)
(k 0x3ccf9078d3c9234d463c87950d6f76a5b27127249a649d461f64f0ad2f1cc7d816a33c4ce17e699249f02d93da65f9e4b31b12179a7e969f2146bf7698a1da22a34a33cc653acf9095a6c9))
(b 121
(k 0x252799feed0f33fa7e8c9d651a1b274b43c5e65b9276182a4dad76ac0c27c6d6aa7e729d640d0f485e2519e6165dac908a1152d6b840c7f2d4bc932c8f33dcd324cca8f)
(k 0xa1914b281a4ebf30d2135469992819c26294e47bacf70d34198a6a98666a9a1dac35391e0c36997f9746463da66684b4b2a5271264f9476b23e36e3))))
(b 180
(b 88
(k 0x1a6bd5699253cf74bcb35b9351b12f638ba4f9ba5c9f42e492a704eddb83a7a36059729f6c746cf729ede0ed63d3c63b94d3b1a8a451721e672c9d8e6f94e7ba366e8a79db275ea8a65)
(b 112
(k 0x4d20c6d144174f041b7c6d5f0c97ca3670a86798c7d8d875bcd7025afade4d1664997a6569c9ca7ac6618f966adea597e05b24b4ced64857e52d3425caa7)
(b 136
(k 0x69cfd09212c94cc4697eafc6c651be6388a2ccc7115923283fda74b57d33114658d9640fe649e6b32246249892a7)
(k 0x5953cc90a79659276b1cf72a452d4f18acc8d8df15f7da37275bc9218966eb16e30ceb2dcc955d664b50555d2f4ccf31be69869a7c4564964212fb3ce9f2763984a7))))
(b 208
(b 186
(b 161
(k 0x5e55120cf90bd78e0ce74f54566c4248f63863c14d57186b9257b6f3acb963c5ba0a63ade5e876af4e3a385ec4cd317a64c24e7466af93)
(b 167
(k 0x1bed4b0e84af437ede51b06c755c2debd76a127c9e26f1175e98ea1a66698b3324b984b942f4f263853bb5c6cd)
(k 0x3b4e51e6a89ce66a1209fae9cac71e4cd1e2bd464b338cb9c3868492c72e4e3b7c3cf903c509c3b7cf930c6f3b6ba2f4f92e59a0948f3c479184eb2e5030c96397a5cc25cb31)))
(b 178
(k 0x1842909237cc7438166489a2f4b362e4c6527417a6d0b90e818fb65c651e4b1648925f8c218a7685d665913128dbe59b9c8f)
(b 190
(k 0x326a927c175e23c8c226accc51bebd03ee26f130ce7334e5c99da98a1e84863b9edeab91417b0520dae064c25be789bac71f60eedf36af4c3192b32c9722e54e1ae519da7db1dce17)
(k 0x52d316fb2673a67131316f96673a9247c5c3f84b461b6b7d8e49946235664786fbc5332cc8f5e9732101e69f41726c7374649bebd0b91f1f))))
(b 168
(k 0xbdabb8cc73243b4df65ce3a2a7a54a5e2436f64d1b59984e701a7876496432f452cc6d7a2ae59599ce790176397aa3)
(b 212
(k 0x2ce671b02ce3641058e24ec654b5152f1925e9661a6bd2cebe5b8bd25c37e365ea327cadca2abe849a67cb248221230b24493893b2729c084aff2f18a42c72a4da090b7d9272b1cf74f546e7)
(k 0x47c8f2660ba3e47c6cf10729a6495c91f2f09dc251372a7e8fa2e869aa819bea39134253f5edf6212b32f4491ca5ea52848ca81ae4314f25e8ca4789240cfb020dce7ad3424715ce4e3727))))))),
(b 104
(b 120
(b 115
(k 0x93a82648a20908a1e9e46507a8da4e808c471)
(b 121
(k 0x3bc1df09308a2a134d0124cb301d9ac829c46530909244ed208a2c9)
(k 0x53bfcdf13b6fb24ef0c3949f27599230ce11947120ac937c2d91abf405deb3079cb51a8d9223f99a7c92629c2ccde8dafcd71948d9fe79a02849da83618671c4eb0c4791741445d1d9dadf19542d9)))
(b 102
(k 0x8f3ac1f272a851258822a85863f91a75b649304e914f51891e192bf2896238882b30318e8ca34cb3364e2618bf24c4f32482b9)
(b 108
(k 0x2d979427e92a2e86c4857a14c6d255667e99231374638fd1d489284ef254f720cee709b20a18db34d931e4249077599b23f58e256a0925675e9ba41)
(b 96
(k 0xdaa485284cd01b548ee7e9e64483bcee1b50b1cdd18e6e8d32fc676c9ee1ddde1056675b0c08ad337412254a13f4654842588ad3188e2bd)
(b 72
(b 123
(k 0xbfbbceb3f4d727c8283613ba0925fa4f97e1de635046d41cc2425d6c7141829212fc451da69bf492bd121939218e8ca27694b4d5319682b9)
(k 0x2f48d037af4eb394d54199a3a8b959b4cef384a99a6909de106d33b4795e9b2a10bd3e6666a9e61cb2f2f64e152d909297942bd186361e6729e461598a0d952f1046103092d525e972f5195debf))
(b 48
(b 117
(k 0xbec3202a928c7f19441946c92148d0b99791aa99ea06f413293b1149554cf541af4385666e98e6a9ca1fb4125489283095e8492e5de77)
(k 0xa32e4c331c5e893b1cd91dcb9234b304f35c8a44af506d30769157a5985eb7cd3294b30d63d9c2529667684ec9eb7c9d8efd3b8b350c4ee3a95cb4d73d4939ea8ec242cd725e9bf1b18eed41d06c9))
(k 0x1fa8eb24ee4914c6d1d43d1ac9518423d7a638ea309de7aa8412abd30d06598d70345141c950c4616486fc1cc31443123d421ae8e86259bf49508fbfbd57e65)))))))
(b 164
(b 120
(k 0x1674e54ebf31c639da58a2e8daf4df3acd90f31764e17f1345c2fc4f1b3fd0a2fd293ccff1de8da85174f8aece54745d0f25aafced771a670a2e7ca9a21f274b5436f0e1779a650c6e0ab3)
(b 112
(k 0x12f1d097d2a3a36c830bda1a3abfbb9057f17ecdafe711864892646820a45363293246d095dc8f4bb5c6882eacd2710483979deb117e07159a15a26d9be709a66ba9ceb)
(b 117
(k 0x5bdde6dc24d93943d64ed121466e4ef313a72acea79de47a9c0c5637f384a30db3ccbd344ef0f3a5a0a779f74f105699dea1dbd3a0c5053bcd7214a35884293ed153cbc61)
(k 0x1429d3444152dbfac4df45d2713a236d135d626993e93a2e518ff4250545cd73bd4ec312f38850c9cf337cd1084c14ee4b86f699f72f4e868cbd62bd))))
(b 154
(b 108
(b 188
(k 0x2f4d98d992fd3452f236bf9de7c99297d0cf50ef6399206b7db1da2619ef21)
(k 0x64e0a31ccd36cbd2ccff364d73dc72b0e6d99a7ba66abc143ed05429ae66bbe9e8dcbc7787abb9925de36186668f41064eb31d52b39))
(b 112
(k 0x12ef3978c232b5cf50b334ebe2ccdf20c2ee9759aa6bf1092f552d3a09ae7a90448a5e2fd5336c84a4e87a5d2547c3e63ed3a0a4271)
(b 117
(k 0x5bc3ee4e8794279a4aa5d3d5f46c92a36729e73921e7d90a3ee3e20a411ac858dd04395fa7994246da32b0829593aa3)
(k 0x10f6ba849720c1aea0a852f388ca208b24a88494a4522495344fd1d46b1065298e959a64fa853abd0c92089f4bce2479ea4a8b21ac90a9e63abe36e820da570530c425b661a7d3ab3))))
(b 94
(b 108
(k 0x484b3424b93b47da364b98e6c98672846d063176a12d13844169ecba56a083be3a6ce5e372f0b329892a09ea3ba54bb876a3695e5ce24a8bac5)
(b 120
(k 0x37c271bc4b174514ac3bd1a6497a0c468a0a610f465174951450625ad13d48287b3957c8bb2e3c8c3413888dbb4ef4ad3b43cf31de8db7c4b6dea780e986829599a699eaafc1542b3)
(b 109
(k 0x8a688aacd0d8ba2893e334a14ac9f0ec834752f30c629d184951e43507a6693e3c9721e65e08d1bb34c271)
(k 0x1ddde41b5c324e24b9a63293a46c68a0a6693e27e5e711744537c511a4951954251af4184e24b8714251b6b9a6b9))))
(b 74
(b 108
(b 234
(k 0x5901b5997a209f261c1410997d3cb22f4c724882851ee509f28498ed7068a54d203b2b474032540b0d4b25fc951643630cbd2a4dd324ef31c92cd)
(k 0xb353105f69598670cb4e52446c9ee6e9c2519524882086d671b068a859a6498e779ca19a711652f2544159c2429ca1a0a36848921b3412f4b34a9c2958a0b44e546c25e36bd325faed))
(b 102
(b 119
(k 0x5986c41364a30eb8d9a4490f75492b27cef425a246c53244eb114cd6c96446c8aa7a3a7589d06c41124eb28e578307786d9a208d26c8925092b284a927cb313eeb0e57e942d12c9476f)
(b 117
(k 0x3641b27468a56699ca77a1210ab3425b25928c64d428290a66a36d4b369c88db44d9ab877acced3e496b4657830669152f3941b388821b2fd424d11b2689dea12c9476f)
(k 0x31688e2949ca50b3427d4277a5206cfd0c57f66964a3)))
(k 0x19af95f93e6998e5181dcd64193ea104b50b4c5125c415e815c62bf2568d97a50872b0cd12f70620ae51ecfb1bc1b30ede6b0f3394bd5f9429f20a7a890be4db3d5428d8f769b35669d)))
(b 112
(k 0x109bbaae08359c148d35e3a7a90427327599367106bafcca469061934134c8d2fc23683829175fddc90a12d73d4820b3939da69ce4e36f)
(k 0x25b0979a269f19384a5b054951b212bda968d99aa109f23e3612eef26e5a7c8c750cac2157e38992418d66687120c8d4f92d344ed3e5133fc4fbbcc934d436f)))))))⟩,
⟨(b 144
(b 180
(k 0x147157213fce11565f853b349d599c2649324848f6391447a54610212bf2bd3a4cd3c8acc92ad1)
(b 208
(b 183
(k 0x17a8529c5997adf2acef4ed530db5ea126f9c266c14166c5275325794e34863a14a558946d1)
(k 0x26ed184c64424bf9bc7cdf3ecf918a6c98e14653d4d4368c943353b5098e1b64eaf4bf29e12266d9264a370962308cd93261274bf2bc5fa9ca368853b846a9f2d931c4fa6e99a0a98bbd8b17))
(k 0x1b69d5553b384a7117265427094f7f3fc6113a538b129e2e969467fb44559a25793e549665e98e2fdde345fec5)))
(b 164
(b 180
(k 0xb129ca123cf5194d321c0a749b6cf94ed8228429e9f9dafce14a5de7f8598b330d4e60d3da23274f5c91436c385de7c9f67fa36b1689ae609be61)
(b 189
(b 216
(k 0x7cd65473fc176d57d9c2a712936df67c9fe7084254f4768d342edfe688d1709d71b0bd879f2df)
(k 0x11b69e6d653d4871f67ca367fdbc699ea6d9be4ccdf43a3670846d36ab37d8a2c868bfceb385134254f7f0fbbf9f2629c2848f96f86b9a2ff8ddac345f26d9be709d60e168c6cb94cdff53))
(b 177
(b 228
(k 0xdb59e24853ac849d6a70db84a64b1314e11b26f9ca709d65eccc2f4bb314eb4e9254c5673ad4e0e59998562d1)
(k 0xc5594bf2e6676f1f28da6e7282cb947120d4d386677f2c4db0d9709a27c97a266f9394a736efe9cd4c37e5214e92dfd4fa68e53856f8ddac304e553a12599c27c887ca5be1cb09386375f))
(b 195
(b 216
(k 0x1254a51346c29e52e53fcf9314ef3842cce192a36899ca949f2d1)
(k 0x3bd5321e849c27d90e4953346cefa9894bfcf944cd1424e13bc6d9fe689f277c945fa12629a670c6f437f4e4304c56b95e588a72ecc53844e98a77cccb15f93228f093fd131c284c7d293e5a377))
(k 0x98a4abf284bb37cd534cd13946c9f69da620bf336a6d137d592e53b92be4e11735bd9766e4ab3a7299a3e9482cdb6df2fd314253347c5a61329bb83bdbf25077afdd69d98a7cca6bf43)))))
(b 154
(b 188
(k 0x3d576f90bf759629dd0c5fdfe829ee6f9d6689632d1925193a6f932bb9de68863abcbd2acbb5085db256321)
(b 208
(k 0x62c26d66da9a177a3c24e53be666fc5c7a85ddfd093bceb4e95643866ed6ef5dd6214382bbcf92fd8b2517a2c9de4798a1670537d3a558ef324b3589b321)
(b 196
(b 177
(k 0x15f05db6d665e947689de72a745ecbb99a129d966b11b27b98677a0ac5)
(k 0xa11b66197a7b9be9d324a326664966b10f76997e6a99a649dec517e66d7f1335f962629df779b87cab78f3be866f87fda4df96c946da9a20b8d0bbafe8f093ad7f9b8cd2fe8664862bfe5b1b))
(k 0x9da6f2945d1b36c68a0a8d9b67fcb4c50b337e5a176a12acb1908a6c3c2feca5d8ef629aa64ccc13adf509926b98b21b79292ad2d43cd126443e528fb14a12c6bef5))))
(b 104
(b 180
(b 214
(k 0xc99c35f5eda10ef396125d882db5c21a6ff3be438f)
(b 244
(k 0x1a6e50d953be4e14b52120a7cb24829f27ba431b05faed8645cbf8499270a42ef)
(k 0x1173dd5113372a9e9096513732676a751d25384f5485df0913b649de34dee266d9325761666cd3cb953be42febe648b9ceda670a431b)))
(b 188
(k 0xa6b5e427bb4c90be4e12fcc79f65f8e1829f2539b20c5b7b55ef2d)
(b 208
(k 0x17eef8ba433f09d8ba425f82fddf174858a6481dec78be5d2158abf09262629629da2611e77aed099286ca8642f9)
(k 0x829ee90d6c0a17ccce2e4264a8f909909c220ae13de5b6f129415c27c992729de213371059b9a6a1a531b053b24d582a367fcb5d75f))))
(b 214
(b 180
(b 109
(k 0x1aca721475144d765c592c5a50c440a64b92542e4e225a7cb44e10dba19c24b6427ce3d626998487)
(k 0x7130b34a10d98d9ee70b0c871b25c9ba5e899ce45c985a2f908d6e93253b4c65cb9b2868a9cb12e4c709))
(b 188
(k 0x24a3b9eed1314f517a7c9666298613ba52eca7509632109d3e505bf8df384ff276f70f2518c2d1d086894eb328cb1184c521f332d)
(b 196
(b 189
(k 0xc7be5134cd053451b6642cd3ac79c26998e345431dcc929d62209ae4a4f71858aff)
(k 0x2eec78a7185a661899b45434255f4edf329068d7e12a198a266d12e4c57cc94688e13dc99c266e6998aa6899a74712c55f664ff316871b))
(k 0xd33dd054849694e6d9621b689ccd31316de9b84cca4d144ebf09252afa26bba62b7a66628c2a6962f9))))
(b 224
(b 189
(k 0x59c151b3fc598ea4e9be5383ac6e6646d6dafce4870d17f9be7ba0a7c8628c287264493acbfc7cac365f268a0a5797a6a8f92f4d5315be267134146fc84bd43d66f5)
(b 183
(k 0x6fa7ed31063bcdf36542f914d828c927487d09255c462a0aa11054e982dbbb8315bea12f4d93845e982db2e5eac7c251b)
(b 177
(k 0x77be4f50ef7c8bbaca5e9065fd3d4784cc42fcc57c8b2a8ea120cbf36e12709d73357d1b099c255f3a98a309f213a3ac2461554d33ac4e92a758c262c6eef39)
(k 0xf510e988c5959a61f32b4cd3f063d3cb93264a87a628fc25ea75a734d46d5f0d17ca2698a1e99a3e8485fb95af3ae3743))))
(b 94
(b 179
(k 0x96a335316377554db57c589de5da426c9ee6994f1d21d67)
(k 0x17b214fcc51f6699054766623afb64895b14876fcb4ef0bb3d6aa43a56389623bd334ac7123aa76886ca9cef1c4b1908d957d2d2c450d179cbbd8af9))
(b 84
(k 0x29d670f928582229466296230cf73852137cd399d3d1b10946d3e82857966db284a76092b1d)
(k 0x166d714f46d425d9a61b2933bd86418f50eb4e52b1c9c4929c25935d66a728c13361ce5a26ea7e5e98e778c74e58f57cf509f77d3e12b1))))))))),
(b 206
k0
(b 126
(b 194
(b 66
(b 100
(k 0x2b4bd2bc2eebf718d33b57a47cac4ad7a6f9ca5695e439e4a79ee63b5c46c9b6998e818fe1fdbe5e91e64899a94812b5664acb331c8f46c692049576adc1230723d8eab)
(k 0xa52ccdf46cbb24ca11a4368c23c9d647a122dcf930ca15ea548108f8da9e2cc23e3684d04cd325576e9ca83a567f8c90324c2912c92e4d8e2439b479a3d8eab))
(b 70
(b 104
(b 121
(k 0xc359cacc955cff3955f15e1fde66996e7f9ca64d3c43d17729be7b9e741)
(k 0x2434f3fc72a9e7fa7c8947c46e82669ca9312179a367fa060a938b54ff30cf9485eeb33248f28c37de6668f66485bc6cf3434c9a091edd))
(b 109
(k 0x3905c26d6e1aa8a10902af882a33347909471114a0842a2a6e8fa9e3ca5619b1521d2b229029d)
(b 100
(k 0x35af4c34acc734c9f15f7689a6192a30a0eb70ed589865f89b324c331c873dd0337d6e17)
(k 0x2a5f24f96e0b709b349f619da43a54d331c3b57a5488a6e98e13f032f5869d1920874dbb57a6a9c28195240d8e7b9bab1))))
(b 115
(k 0x76d3c9d1e471a544fa3cd30395f94a6b93e379863d95e4292aa3)
(k 0x17e5b93ea32748f0c2589264a8923c8729fe81b4c953dc419be4d956bf2c4c318676a12c95193a47b8ca7a1261861985565793a758924786196d092ac391248f27d46c7))))
(b 104
(b 62
(b 136
(k 0x938ad9b56620b933e51b6f99216ed31951f1d18664857c24d337e0a5b9ee24cc34a4c74b48f79849c5d2723d297c82dc9ed7ccda75bd5f4652723d995163741)
(b 121
(k 0x3cd27024ed6ed3254536a4e3268719546bd91f2b41c610498639736820cda64c3c9349d253093a4391f41)
(k 0xada3d4f55d071e44a51923de67cd04c328c51d3b4dd3348507c983cd5d4f2cca395aa6ad8732a529424f7224df53c19b2930a4c129a2e5cdab3a091ee3)))
(b 50
(b 136
(k 0xf9057a1c7dada9e93c746568d535bd2f105379f67c84a5c2699b55e2669327d192a63741)
(k 0x4243ce9e6d46c58d2f11d76d3d7f57d5741c435bf2b20a799caa78c3324af424e5b190f4136b1c0d53b493c99f28dcad0718a8cae6838e2b5d04dae3))
(b 66
(k 0x109b1d048f0da6e9193742d5ee8247acd2b28c4751e1da18a0ea7a3a8485c6103b5224990e389b42f4123ec6c7)
(b 70
(k 0x1be799da59a0f1955c4ce631d415250b37692d0495b9928190eed639f32b06127a524f9ca5491d3cc1b43507314871c4325da799ca6163879c750d6ed042d)
(k 0xc34126cdf0b464912c9946dd1e48f08f376829580ed48d052753cc2959464dd8c2ec7)))))
(b 84
(b 50
(k 0x36abceb1e411ba0c15ba95882d052b1ecf26b9dab30eb5b9765ea54c5)
(b 62
(b 109
(k 0x9f12ba7a2aa32bd6f504c50913091ea2adebda56244ed30d2b4e95e2516795a2a15e9da08ed49d41414c3214af0a376896968fe90cacd5bd95465)
(k 0xbb254b71d657a8cc523cb10e1129be69aa42ddda969a68491e50b1c4f95746c9f47cdd53d41339fe418bd9554147962bd))
(k 0xbd1942f5da61926579522ccaf2ec9f384c34e9549523a59a564f92b5dd5b51a823292b631b593057a8a959b44552b4f95ea3104c535c953aec617)))
(b 64
(k 0x2cd0a16d044f827dda7c8da32b8d6e30cdd54a547d0639f4b3b181dae364a4c9f60c81334abacca92eac449d152cc2e2c5195156741d573acbaa3)
(b 214
(k 0x2f42cce31e4a141d1531cbab1a74eb2042f53a8f1b48a82ea30a911563076894babd127128da82a822a9aeb34e8eb4754123d2a20e8a85d464d)
(k 0x36acca1224c31fca93ac3d154124dd1b57a54a542cc5d9596e7fa3ea9a32a7a4e97a3a6bac68f))))))
(b 194
(b 104
(k 0x41a8c8f72d7cc7354df0c7799fe7c8f734d7f3fe362bea331dbf2b1ca8d8d346dfe8491f41063965aa37c9f31cda309725191f4f)
(b 100
(k 0x15f3e4df08dbdda616ee546ddb150ed4f9a642876c7d1545d6f4f0394d9026f864a1aed47cf737d4a29a8dbb447da60825376857e1aed3e5bf855b847d0d76add212843e4ff5b95e5eb4d072b)
(b 112
(k 0x92bfd3ed33e45b9ca81a3e27cb776c54192254f95a509f2104ed2c51524d6f410b7618ff6999a45d1f335db4f)
(k 0x3b4a131c3ce9ebb21c6f9f2bd1b22831b1228fa634f3fc8f7692a66adc8d93e489863ccf90915b93eed40e9e0c949bb50f3dcc331e56b134ccb))))
(b 218
(k 0x2dc18682b94f52b32c326566fa1261a9e93a8c951e676a7a2dd3328c671db274845914f5e946df9586397b172e4dd3fe8281aaca088f53c414ed3e63e7fa1b2b2e4dd5592a83a2a45)
(b 230
(k 0xada825c86a9598487030a6e82a7aac8f2549d32c6545423cb1096b68aabeabaa60cacb95a0655881ac6825d)
(b 242
(b 50
(k 0x25c93972cb094a50e48f21c46ceb9e9727fa9e6e91e3b50917a5f94241d6e4bc6cc723e822be7923d4f3fe56ab)
(k 0x1da6ec9c24d0e16e93a829327cc730ac47916ea34ac6523c9515b4f56e95b2c09d18c9d2d40e9eaf9468da0e0c36f0947928e5618f274a430d0620cdd0957a4ec6e826591eab))
(k 0xcb8ed5c46d2b1672e65ade47cf43fd1b1153d02f506178ddcd2723d5741)))))))⟩⟩,
⟨⟨(b 127
(b 102
(b 117
(k 0x1570620dec52449282a77411448128c409ee216494943d146b6a0aaf2323a98a2a928f94267659d453553b62e37392164ee3a24a4b4f)
(b 119
(k 0x4e5254852d56c9dd3df299b34ff1413bd398ba4289a1ad94148da2aa1915908c1ce5418ba1af7094d062ea7a2692a2aed2ae94a9e8a84868b3b4551b5ae72e1)
(b 120
(k 0x84924411a6bee13dced53c245730b8e234d05450f766a125092e489fe90890c152546dc339)
(k 0x205294dd170e4411444254f34834bb5053fcf7a090214b3b46d050cd38a76529036b9c81cce481474351944121c511a56753e8ac1))))
(b 120
(k 0x21279a0bb5054ec335424d92e288833910b57d4791a5457d2a97a9e9caa4bd51470857dee7fa9a4fa2e95918c7a0a8aa7a72af)
(b 100
(k 0x36a5caf22e4391a7c8826d845c82c34bacc4193313b8aa3686a62f72cd1f12d4c5214e497094b91a5093ebd29ea2a7220b3b42cee83877ced054550b2731ba18829f33b4949142c4b65e9cc6d2ebf)
(b 96
(k 0x5151d5054f143429528d942bf0f74193e242a51dca120cbf3654d27e1276af4bbaaea2a3a26f17424971e4bf4946d9f2cda0822c743dc951f4be9eb3)
(k 0xd2979da94ed27c272f74b98e3b9b650a2e6c99aaf2a4514ca3b8c9594973092a4ecaf43902b315e08a792a48121c268ca43a828cabced4b83cabcd9244c7495212954246b04bf)))))
(b 115
(b 157
(b 129
(k 0x9bc26330512f5598b1b28cfd13b91a5ea299a7da0a8dab628e7321)
(b 183
(k 0x8cade97b26a39f74f4151b163390fb5893aa3a7652a4682d5d15)
(k 0x1dabf137848cd4cc9f5de1a7ea2a7c9dc4ee3a589065fa0a7ca2b4326622ac34c4fb46cd93b4f9969fa2369dbb61a970798da9e77a7291a2a6198ec5)))
(b 167
(k 0x579de3dafe86a6a6f093f4a14eca5315213e4c911d4867296a8277a767e98a64bec25a9f3ed09a0a328e84bc6c47d2f3b3ee86ed3549b9429da66909469c8fa7e98ad3)
(b 162
(k 0x1471b55d3b3fc485477d9da9da372f4548a82e6ed24ac42b39776aae3741)
(b 132
(k 0xd93be433b3e50b4353347d1b052cedde90a366c9b70934caba8a15709284958e9a62b7234e642fb)
(k 0x11ad934c4ce82284c5a29de46d4f5051d4bd3948d1555cc5334d94a4d384a3e4ecc57c88ea9f4555d2312377ced39315f6bf)))))
(b 121
(b 107
(k 0x25eef424ef17109a1afc77b2413bacc5dde7fa848bb8489b4c96a62a7c0c4a5aa0a1acce52353dde70992283177fb144e5eea38bdce5075bd1d53e7613958bbcc97da2b21)
(b 151
(b 117
(k 0x62bec913550b45440daa509569ba86629933b)
(k 0x776a90ab1294971462428d4dc4864a8aa156226d8af7324234de5084568e87984814c992548abc8519558a14bd25050c26ae3ea5f3943d5f13b81a4297c5562d7))
(k 0x8a9aeb10a790b2158bdca13b448507505566bb2422ea1589da7099262952ff2fc7e9393f642628147159cb5d293f606d5)))
(b 118
(b 117
(k 0x416729d98aa0a46a7a9c4ed4262a72978c51dca78da1e1c62aef)
(b 135
(k 0x8145ca14a44e51766966829175068aaba9ea74bc1b2874862e96a3223a8ba43394b51582abca9)
(b 141
(k 0x514a145cab294d927cf708dd154e86a3261a2a117b7a3a90ababdce55782abccd)
(k 0x4fa84970f962884a72f93bd15505215392ecd1865287d57936559664f9fe514af40c14b3b539574e54140d0957c5d42d9))))
(b 133
(b 117
(k 0x8aa06c343ce1424fb0a74e9225051d4bdf687b6cab14e8e94329d179da1e1ee978aa06ef)
(b 119
(k 0x29f2f5051513b4fa62af11b7ba2e4188750a0670aac45d2e9095e709da86a064554340d172ae8ac85ee434ff40d5744d2141d4f455fab10ef8e93b1f6727e840e3686bf682858b5ce55f56e2aa7)
(k 0x142a73bc4be1a94a2a96a6e7ea2e8d9422ae8a9f6d745ced435b6b1)))
(b 109
(b 151
(k 0x22b171297ca6e4560697a86cd25c953542568657b25052844ee128789dc3cfb96a0629e9d474fb22a2e20b1751d3b40cb6bf2128ba467d91966a1e42992c5)
(k 0x25315494bf414d3385193fc45652a7a0a8c9fec3))
(k 0x21a81b0c4bd1530dae628b14dd4340deea2b350545cd51378ca7294a2a81a1e50e5e236c54752f4566691850e1f234bc48e128aa5e5b45c46e2aab95797a12a7ccd46bf))))))),
(b 100
(b 117
(b 127
(k 0x49e126514c971dc51df6a140c4e6a64ba16a6a22819de1224bc6d033be6af916f82a76488932de36445cae7)
(b 193
(k 0x897c96e5ececdb394ef39d6307f7c9be6daec73c542457a7c8ef0917a779f685a267ca124998ea1)
(k 0x1b7092128dbbd292dcf7142e53ccd540ca7a7ac49de81be511046e12916d9caad26a7894284a9e91a230d)))
(b 105
(k 0x13446dee48a0a7fa06236917d92ed128440d065bb9439d4f5ba128d88cc8d153c9261f7234152b93b6c3cce75b926df)
(b 111
(k 0xbd3dcc339d033bcd10fb6a9a29f0fe8f9ee4f9428c8ff47db640da2bb394256f14d5e673b1caa89a3fa7241841bddf28aa1a2369da430d3e48dc55053edcedf)
(b 93
(k 0x8ba5af75ea1282a06d131cf337c1765f7c98688a429398e6fa063e4d140cef41846e26fb50b542aea2bed7a28afb5d9a2939bedb)
(k 0x245f2bd31cdf3bce727c245aa4f9be49b6d030df255153452d444f95e887a3edb3e4ff40cf71037b85ed55091fc537cb457672a0c20d3e63a1ea1)))))
(b 110
(b 94
(k 0x142d50b36a9b229a063295a4d84d94c6568a0cdf1a449072accd1419be3d55a0bd298c28aa0c68886729bead329e41951a21250b94db3bd1b37d152aed141888becb3474f540daa71)
(b 99
(k 0x36cbb3e4f3344e50ef879e67cafcad14f1e566689df091115f8b23e92e0674bb6d2743bec3496e4ba5a232933ecef1a4534b48343880adc4e5f641c4414cfb5b9641e8720ba1cf2d9)
(k 0x212418826c9e4df10d438de6d9e66fa4c4cd7e48814a441ca895f95a6517c591a2833c976126bb1e4892ccad3448343a6c20dce5baa69f16ea997a7990e56a1217a87424616d9764e5016a96697)))
(b 105
(b 88
(k 0x2ddce7faed05224a131c17a3fadc936f98e50bcd0911284a46439421430967a565d8572ec91224b35b926db0535e96e3096650a365fa066c926e5)
(b 84
(b 76
(k 0x1365b0df379ca425a27fa1a799b24194291)
(b 184
(k 0x449f20ca142426a93aa651088b349c7a1688293)
(k 0xde6727c93212b3afe26a6fd8d4536d3d808c30df3ccdb285e261dfe562329aa4ed1484f31b2a11b709a788dcf472a9e84cd50b11141a5aa7d4e2a49)))
(k 0x2125367b0cd9135679a4a137cd12e2639b24d837c25b619483689426f984849e66897a36c4510d48b44ca05368a4279a44c337cbd40c52509e41bcdf48831a4da2469665084561e837298e71)))
(b 109
(b 92
(b 131
(k 0x1454751b4643c4f992a3609796d8d574456f7dce4818486a793466ba08dd56a68ce4e6692933230b5bee72149bfa4694c4539266a6af90f150978aa668890e899de9090226f5d1c53381a1f35)
(b 111
(k 0x72934df26c3c5b28da0a2fdbe1f7394552372915351174edb292a0a22aef485be2470f4ed2540dca5b093365f25e9fe7b9b6829862a72358d39455cb33)
(b 81
(k 0x30d1b3fd0f40cfb093929f68da6aef3dd0510b8aa4a879ea379158291521cf58db6c46e7293a128e893d551942646e5)
(k 0xe5285052f55d30cdf234fb2640df779151a2f52e1a872bd5427921c1eabf3894216d0e93))))
(b 94
(k 0x1096d9847100a5de61908e28d08530dde5e8378e3216a8916da5c02922a06124487731cd93e4e5224c2830d53b8f26c9b6478e2a1)
(k 0x99c8c854244f936bb22420db26a83950a792d9dea11c43549b1bc8d224452147124e420de7c93ed51f2db5d82ed2edb84837936db1ea92b54b724cc746d053bce53ed428f)))
(b 111
(b 92
(b 99
(k 0x5eb94db494d10d18da4e0976dc8d0b58d1599bec1cb27536467c89da0cbb3ed278da6ad9)
(k 0x42d1b30cbb09accdf2919e26d8ded93941b68dbdce549c9dc0d867d9be689173cc5f9b69ea1b233d5e29f))
(b 88
(k 0x245be7d31c893946f0916f98ef30f77c9b679a3648aec3cc575da628ea7c2edf6729de3ed8e1f2bb475b2a1)
(k 0x919267d3cc16ccebb1b23ca2463824a0c731ecfb2edb2a11e21eabb0dd192067db447d2485bcd22515c3cdbe93a163d20e469f)))
(b 99
(k 0x3bc1edb668bed0f10625c934a93648848a4c244f2834391ed9135849f6939066c9267989f6a9093ec6f3649331c7db551e33c9331cf33550ebb)
(k 0x12e4ab548d1e6498b6678938ec8d6a8a7ccd1b3d5b687)))))))⟩,
⟨(b 102
(b 127
(b 214
(b 120
(k 0xa108481)
(b 168
(k 0x4b4a13841cafebf)
(k 0x28521186229665fd37425343ed099da84b354557cca2aa19644dd06969b6508594b566d707dacd7e7f9ee277093dce13fe6e3dca3a6f093ce5b5f04565abb7c9b6649427d9c287)))
(b 234
(b 169
(k 0x2af65565152aeafced67314ababe50ace439760598a9435f55d67598a162d1c35c597baae50a2a6289bced2542d313169b4f)
(k 0x30e9af73eced5fd6729a96afe8ba669f55c0e4a36b9428e98b3925a7d97eaba662fcb38b9e6a691516452b5cbb474c521deeef))
(b 196
k0
(b 206
(k 0xc74dd0a0e50964779f67b9da59850c1d21848e4244c327cef0ba12519421a842424c12ecef3489228860987a12949daed0e7d14d70ab25997240a2ea1dfcc5)
(k 0x125a6abe50a82bf90eab847732f74ec4352d50def5f2855777a0e384fb55d1d59ced5065229b154ec2fd0d619434741c2cd0f570a3d0a3a5d98a98aaf4f0c5ccd061373)))))
(b 157
(k 0x833350d2bc87474d307ca1f320876aace5a90a1a8eaecc5099bcd09868ef434bb34d17474be62a42c3077d3c891f4e13cd4b2c877cb4f34dd0d1f6be53e3a0958abf)
(b 151
(k 0x276c3324fb6bacc4b5295ca3a62b34bb14b5dc5c5ce1294a1e99a2e8698abf)
(k 0x3b676bf070a84d7334ed7f97eb9354c3314a91e62ccc3354f9424ed5062e0c33e90f4b41c52e120411669b730c33ed2dc27dd7cc547652c1))))
(b 120
(b 109
(b 177
(k 0x84d7d2ad12349b46c2be9568bbcc3)
(k 0x1def33e421e5a508f35f9db291f68797e669a6d7059af8c2418326bf43083ada7243cdc2fdf6849c292cb4286124190e79d352ad105f57df25f854b854d3445f504bf9b879b449b2bcc34ce5af7))
(b 104
(k 0x28276bdc141d0ca4c96992d5055b25aa0a0deebd38415ef34da6656d2964a2ec7119534a95f843a84c960cf7266bf57d8eef)
(k 0x1a66897e949357aa13dd1704d6998277820d2b0968992af106579ae77a1a119689a683254ef7b97ea9)))
(b 132
(b 112
(b 183
(k 0x5351b5b52d99098b1d0977976a1)
(k 0x17e7745d4d4b456dde6d9e68b830e76ef4cd1b3eccd36cc99ba5d0d0db3bd0d46851bbc9b2cd7e072990efad904170f43523c65165061deb33251b3cc9936d2f43))
(b 104
(k 0x64841904c923da632af42864224287b24bf79b1c599aa619434b44ee3aada9721639ee03d56e86415f8caef)
(k 0xd226d6d42bd31c284ee0bac7439b6698ca4aacc5d98e1f32d2650d48490a857a0ea97066676394bbbc7d1957e6987cb4c849fe2fc837cb444257adb2842861dcc90e9792a32bbd66a3)))
(b 84
(k 0x1f6ef384db04cbbd8e0b34fa36c16d9a71705597651bcca92bda661bdc504c9579368d90611750bbc3727d095992f285464a85db6d82d1)
(b 129
(k 0x79b1c1f69daf55676afd17079aad1b082b320c8faf82f50661a36ab8ebdc59)
(b 117
(b 201
(k 0x3452ef73bd57254c10ef5c826c9ab936c59599e6608eb5f1de3e983074749d9e6299ee7088ebbcf3328a0aae83bb4e130c55d124893646a96a096697bbc82ab)
(k 0x156998ab45cd14250d20d7c509825907d77c7455d4b57c413e5a257d568698251a3a65157137599867cac286aaeac8ef8bae4b226641304591e69ba1a8b8b3284c32cae6be1f4c183a3a97))
(b 99
(k 0xb30ef2cb1ccd27d1d068accc7304b283a3a65018696bbcf32cae50746e7686883bbd1b354f98ba3a970fb5c82b73b779658e5d99b21)
(k 0x194594a4415942cde611b7ba0da286898a83096da5c1dd665795609da5d665921e7d9064bd7d0d48572c9)))))))),
⟨(b 188
(b 84
(b 102
(k 0xd5689266b06fb1adc7d1263f87a51974b3054acdc26d9a6528935a4d32cd1b40c41295aa25049becb3294f76a9a247c8324ca53e5b22dc5b2247f2a4733fda63fd1f344932cdc245)
(b 186
(k 0x569a2fb0b77db644155e33a7e9091a87a06d313f82a1ae1)
(b 88
(k 0x932e8a233ab40faad234d615e46ab4ba174615b8d44ed5a5b92654a1a6c9c26d92e45)
(b 46
(k 0x7db44d336cf907956a667ca1a5090a5ba6c2aed93c9a66a9c31b0bdb455a2b5aa9d98e69c0c35542578af6d926709a215a7934ca13390ab3)
(k 0x9b248d43c9a2450e12cd3333a0641974519428292e4994a0d44529417418309f4514d85095ed336c8d0293286a6720a973856777)))))
(b 72
(b 102
(k 0x364d32ccf336c07ab3699ee6c8caa513e6da0a649fe9d90546d66e10fe2cc3106c49206709f60d64956c7d124187a7f93647893a3668a1a451743d284ff25d3ed5)
(k 0x25cab19c41a7cd126cb31424f92240d064d9e4325f66ca061f5032cdc327064a442e6d90a4f89b40d423d07c9ad2e6994557c97229fe8f))
(b 78
(b 123
(k 0x53a7b1f5bd4b11a539a241434639fe99a1a6892723ca343497234798fddc69a7e6886395ad53856f20e3f5f0f98f9c31d)
(b 102
(k 0xb736ce14b47f414af3fc9334427c5123e3e948ce7b9fe498923f9a2d5)
(k 0x81b4cd12849749cdb31ce14cc34dee99a066d9a223a9f345c29b0b734c3128c61477260828d1446107f4f9a27925eee13efb3864e830d327cf72ecbd24cc7384db0992e2b4b72bcf78e91a8f)))
(k 0x12ed336c0bd258e68d699924b97663d742dda66dccd0d0516a8d5364d304cb322a3c3851a57891294a10f4709f6c9838c90a54187a4d922b719464a348279))))
(b 180
(b 88
(k 0x7d0a3c151b4b94753a7669d7cb70b2192ab2dd4e8d90f4b0648ba2cd854e3ed6544d3b354b32dc8a43af63ecf30c9cdc145d1aa3745)
(b 84
(k 0x2dc2eead5b5973846525e3e0f54d5bd2c46e0f45414096da04aa723645184655b9661751b3860b57)
(k 0x28a4509f1e95f55d4b5154a6487cb4c9f163a2becf73fdaaa72de1f32546d3b12f05af9565b81fe6e591853b236b72ac5bb2446dc276c16ae13e9726cb73451f1a26d9b25ba9c4982e5bb26967d)))
(b 168
(b 202
(b 102
(k 0x131b7974511a48d8769f68da4c833491f43914499aa7094628c935b95665)
(k 0x76b256e2ddce599949f214ab1641675152d3546cca166650e13b4ca7db24b24d8e2791cebf9e687a629da969aa36262e746ede1f6db4a4f344d0f16e9ac6eee87))
(b 194
(k 0xaf46c7909726c833e8255396651a7c0ed468e4ca0fa8d29cd161caf348c229d1b2bd7b4cd0e1dac926cf2b714e228f246cc929ccaab)
(k 0x1e6378709fc956694a669da5a98826265769e5922de98a1edb7381f50632956ed28c8fade6896e51b84878dcf4a7)))
(k 0x3847086896ee13e8cb1b08d992689f5c3353eca7070a06a11067a9a827e6b1b49459414fa538188828d29c46db66aa6e648e1829f424b4542a4e708db82a1dcf57)))),
(b 104
(b 200
(b 120
(k 0x4250338d171977dc1cf71a6bdb46fd08a0df5e9b397269fa1c71b3098e3288353)
(b 129
(k 0x45d532847994238c1ceb1e6619923cdd65ec74e708ea0cc92cc82a987ddece2738cafd)
(k 0x3f5172cc650ed7eb240826b46ceebf21273882af41de12ef5f884bbd9246d0c4257e7e9423f53a738fd58c0c5089a3088264afe4a93a58a467383b562411c49d39dfb53)))
(b 212
(k 0x192759fb6b5cd531235f84760b096493a58a5620c712850750cb12763613b8ea1241194eb41ca10c2759c49d69e4c5f8825889a4ea3a3d)
(k 0x13b5fe0c2cda67aa861ee8317eef3250562a0647dacfd0e34eca1484e73f6dec391f53326268b34ea3a6988a308ca091a5b474ef26c7a56a99fa7382c650f58b4f)))
(b 144
(b 109
(k 0x1dec514f4f93ba09ee9ccdc9da826a9b672c7c09d8bbb509285a272a426f9de51d37485eecd16262a2a54e8251ade08adada33745d219ca3b05)
(b 108
(k 0x6ac7c2825d53e3e9c89cafca525ce153d213160a91b44d9081b0dfa8aa9e7797e8ba0a91a720a1aa49728493151fb4f31593049bd9fa188824e440d524b94249a9d05a2cd)
(k 0x2f6a7846da29cc55466ca824aafcc5)))
(b 94
(b 200
(k 0xb941c54d7a5c9c42cc369d0f21a2cd1c51f4ad0559a1ac52462375348da24dc5d8a9032cd2a8498ab1)
(b 46
(k 0x10538af4c320c5eeaea7ae6b5a74959a10f238dad66b9b1420b4395aae7b98a81966b9a9eb1)
(b 242
(k 0x7bcdd0559b14b910318ac46527423b0584a7e6196291d5d1b18a06168934f51c49d4756654859c92d11c5632b)
(k 0x377f4e882b14c21aacc312e44ad155e98a5c9c469054e0aed46efe6299a348bab1))))
(b 184
(k 0x834166c7495868a6e50a7c4d0ef41b34136d65f841a7ca168cad66c528c8a881aff832fcf7314e39592a1032849726a82d1434bd324ef3159ab1)
(b 108
k0
(b 100
k0
(b 64
(k 0x4b543974e4414f7b5ace40c97285a32b54c25aff2851f4f92d2859a4e60a236d13f4d33dd0595dbc1a7053d471c9a728a83b7271d3d51f4e4651c553b781df658ea1a9754d03a0ae495)
(k 0x18650afc4854261af51f0fd4860a8d8828f92a7583443682a859ab320a0fb5090b2b5048da42cd1219ca570559b141a68f8e884d04824a9eab9))))))))⟩⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker2 : ((((ClosedState 279 (0x400044100100000000000400000000000000000000, 0x40000000000000000000040100000000010c0004000104000000000000000000000000) ∧
ClosedState 279 (0x400040101100000000000004000000000000000000, 0x40000000000000000000000000000000004c0004400044000400000000000000000000)) ∧
(ClosedState 279 (0x100000000000400040100100000000000004000000000000000000, 0x40000000000000000004000000000400004c1004000044100401000000000000000000) ∧
ClosedState 279 (0x4000000000400000000400040100100000000000400000000000000000000, 0x40000000000040000040040000040000040c0004004004004004000000000000000000))) ∧
((ClosedState 279 (0x440040100100000000000004000000000000000000, 0x40000000000000000000000000000000004c1004000044000400000000000000000000) ∧
ClosedState 279 (0x400044100100000000000000000000000000000000, 0x40000000000000000000000000000000000c0004400044400404000000000000000000)) ∧
(ClosedState 279 (0x400044100100000040000000000000000000000000, 0x40000000000000000000000000000000000c0004410004000404000000000000000000) ∧
ClosedState 279 (0x400400040100100000000000404000000000000000000, 0x40000000000000000004040400040000040c0004000004000000000000000000000000)))) ∧
(((ClosedState 279 (0x4000000400040100100400040000004000000000000000000, 0x40000000000000000000000000000000000c0004000004000400000000000000000000) ∧
ClosedState 279 (0x400040100100000050000004000000000000000000, 0x40000000000000000000000000000000000c0014400004000400000000000000000000)) ∧
(ClosedState 279 (0x40000400040100100000000000404000000000000000000, 0x40000000000000000004040000040000040c0004004004004000000000000000000000) ∧
ClosedState 279 (0x400044100100400040000000000000000000000000, 0x40000000000000000000000000000000000c0004010004000404000000000000000000))) ∧
((ClosedState 279 (0x400044100100400000000000000000000000000000, 0x40000000000000000000000000000000000c0004000044400404000000000000000000) ∧
ClosedState 279 (0x100004400040100100000000000400000000000000000000, 0x40000000000000000004040000000000040c0004000004000000000000000000000000)) ∧
(ClosedState 279 (0x4400000000400040100100000000000400000000000000000000, 0x40000000000000000000040000040000040c0004004004004000000000000000000000) ∧
(ClosedState 279 (0x400044101100000000400000000000000000000000, 0x40000000000000000000000000000000000c0004000044000404000000000000000000) ∧
ClosedState 279 (0x400040100100000040400004000000000000000000, 0x40000000000000000000000000000000000d0014400014000400000000000000000000)))))) :=
⟨⟨⟨⟨(b 94
(b 102
(b 202
(b 50
(k 0x3463ac135c9d0c449144831a4a11098e8d250a9e90a0e106d1484db4e9c2c321c7c8762f9066d90e6a95e50aecc9068c5cd9384cd2ed213e672b9)
(k 0x1b249194050e5e52c36c9766e88dc5cf9608242d98da13395c881144871949c9da5ca367168dfd1d))
(b 196
(b 234
(k 0x1098ba36712c4d7052b0451389f46947422e3958868be4e2598a31525a8292d30e2e7ba06698b31b21c99ab9125ae19ac3364f734cbb8e90645)
(k 0x389631b099dbebe9086224a3a288d2450712c6361a2712c5f251d4f84c54346128d99a31e718aa426bd6c7d))
(b 200
(k 0x3042e491a243892452e4344921ca52b79175bcb922aff6b1a4236d1bf89d2e48a21c712c62b5b)
(b 188
(k 0x1eec33044b5da8d976599f2d132418715cb966a788a6bafe50860b34d5364d394992176390f427cd90b9443b62a6c99a491024568dac599b2509a6355766488a1671530ca10f4451c5a35b)
(k 0x849f2d11b2b108a30d0d35c4f9b258612d1414c9a7c7507)))))
(b 129
(k 0x4ebdc31e82959929ca5e8eabccd2428baec2331d829aa5d9f26d99a649b24eacc2828da75217b93e8e88cd05394760a83846ed6c1ce52d56d5f5155707d518e32b475aebd)
(b 108
(b 165
(b 200
(k 0x1096396666976b945c9f354d90af84a365d9aa56d1546586f7)
(k 0x4ec30dee6a95e7cc550b55c30dee8c863b0c1845357d86f7324afadaeeb3afeaba532b45c2e5155deb68ba32d3afeaf8ef0b38a9e6d72549f2bc639b26ac5c8495e4a952419aa8dbdf0739))
(b 183
(k 0xa7b64cd3e45cb244ed099ca56ef3061b28ace52f476d6c991d60d074ae8a1b27bce6b71b)
(b 93
(k 0x30d4184bcd13414d536cf9031b0db26a9c2669731b11b7b9aa5e9f26dacc3ed427ca2e8a92f31c31d866cc54cd9686bacc4e5ae82a5e2162ec72bcdb33612ef)
(b 84
(k 0x16663bdcdd27c77abc95)
(b 75
(k 0x46c212dd8d99222ab9425decd212435171d63676b642be2e64b1c1741b51860e7295dfc4b5092ecbc620c38b99a53284851436ba5a7b897b0e2e6f1c87da2e63a126f24c7c9926dd0cc2b3)
(k 0x8964a2e86bb4db3bc385865ec241af5b9ca56a0a2b1b))))))
(b 132
(b 109
(k 0x4266ea150d2d1028e9b650a5d03109465060c2831e62a4092a50a3a979352b1f28ea5a509b681a748aa8a650c287)
(k 0x81a748748497474c92847792b4751547df29f877a5d4f475218487ba5ccd27e36bd0838a90920d031947109750c6ccd9c992b9))
(b 96
(k 0x2ecaf3bccd27d05083509764f95ebd3dc979c2969de6c99a5d9f28b94245d1d3e4db4b48aa9e32d0c4b55e9768a06b3)
(b 84
(k 0x31c136d93bd5e18f4155d454752b59a84bb0835d9865986f2bc37aeca9294fba0b6c464ef5998ec9)
(b 72
(k 0x1debb4152e5cb6d030fb52a0a6095e14177d95215c9761b2b92ee06a10792857a1da9b2ed725493e8198ec9)
(k 0x778eb24166d141cc29757d032e4505723c92a908958e8c2a1097509920c2a5254af8e9f414183a5cb96d841e8ab32bd92474bd25cc130cbb2bcb94843492a5ca0b7740d4265))))))))
(b 84
(b 200
(b 118
(k 0x106c32ec8d2cca925d0d0bb5be128da5282899c14af59b6c4b62e6c9a236cd93461229ddaa1)
(b 108
(k 0x7ec35030fd81985b2c30c381a2e509dac73e4db32411b7eb6586649dadd)
(k 0x1babb2a4b3176d1414ef3dc4f9a2509760efb7a3c424bad118566c53243753b3e48d3fc9f2a4d55d824b64ed4253327cff24ca96191e1875b23d66a7)))
(b 188
(b 127
(k 0x16670a8ca1304599dac50637b92276843522f738483619425295e59a9cc9)
(k 0x1b31b34c186a3779b2d7434ed0a130dda12d40c92c3274b36c9f269bf41a6c5799aa779b26098e1fa51a9c96966a1a1ab1484c73049d314ed34d86f7))
(b 180
(k 0xa1609676b068a9d7637586709a66399259a5e4a8c34b1ee76892308d92ccc12bcc913a53b74d1cb91f451095d9da5998e779927cadf57)
(k 0x68c24b34a4af0d379a2e778f384a1e7d8b7b64c18d9da23e8cbb42ceb39d9f72d4a48b9c26dc25210e16198a599471b68d1446da2cb933109a3a36accb6d715))))
(b 74
(b 102
(b 214
(b 109
(k 0x96e6c2c94618c552911557068a772f411042fe0e17ed128c314e94253cb2209632b08dafebf39)
(b 119
(k 0x207154ac32f1b83a2a5fe561167245521a7b64769fa708e15089d1657e2848390895a8d3953c2c93b1520e5ad1)
(k 0x7cb74c908acb5090a2209414ebe5a26c942bb34c8a9b20b18d93b41257156e9091418dbb4d553d3922a125155054f92946408829cbe5a2bf)))
(b 234
(b 196
(k 0x304cd324d917f115b260b0cd320a58a2a51a3a20acc7cafe42542599ae186d78aa42d1)
(b 188
(k 0x12d6caecc10b377a9299a1a6cafc25af777829c6d2d59cbb2854f6c982c33243ddf21b2f33dd3f3bcf9619f65d9922d715768b39faa7b0cf9324a13bcc10f36cace5ad1)
(k 0x1f2d10ef2caccd90f785a766ca5ac3514998599fb9b13e6cb768a8a87eb646197e50a2a6c976ef34ced3269f1d)))
(b 202
(b 224
(k 0xa138b44db3f4d3050c6e5a8b9a683afcc909d8d9524e521165a28998251b0c0630753d3a9c946208b2b3)
(b 169
(k 0x83b0cbb34ccd5954f2c4bf08ea74b10d5070d8625192d0c4b2b3)
(k 0x696cb4cef022b649f304ef6193f30cdb44d053bc5959cb41658213379942d920ee148586103072eebf8c5674e4a359c6c8eaee58afe226a183a9eed)))
(k 0x212a798659a16ab8ed0f78a9c276b0cc9018acd3a25ac32ccb2248e2d134e560ef3669f1d1b222afe53d7f77cac34472af882969ae8ece6df6b))))
(b 108
(b 214
(b 149
(k 0x152bf08dbf53ba0a8a94a7295af4d931ca132503)
(b 159
(k 0x12af7374c92eca30a7cb52ea1a42bd)
(k 0x9ba8681877a5c95284e13f4f30ef6ac0e5ab304152e857799a6c97e709056dc2425b15285de909e6212ef3cd7e7f9c2142c73860a1e7417e8a9077b1e5a909ba97235eec3)))
(b 234
(b 196
(k 0xf761b6446d054b93e509ee90af4a30a7942ef849928ba42c7064a5686309da20ac74cce13cced4b8d757e06b3)
(b 188
(k 0x79cb586d73e4ed0a7a5e5a599da309f2f732446cc72cde67c8f946d7a90992fd)
(k 0x11b0b331cc2bda771d61c25d45486668cd5d035dd6757d15166bf84161297284c90ed99bf63a8587bcb53b3f505324bf36533105595de81c2499a7681bb62b4f)))
(b 149
(k 0xa309f5fa2e4a942869dc3f57a8ba0a6d9429732503)
(b 169
(k 0x17b3964c4169eabcbc7ba36508b36d8415478ea5d2145d5741ddf45077549424b4fd3dd174ba0741)
(k 0x4bc799b69740c435ee70a42266f3385054850396b0c097a5deed93bca16192f3ccfd50d6670a071b)))))
(b 96
(b 109
(b 127
(k 0x51446d7ea7a5a534bd4136c959b650a5a771095ea0a7692536de618692a6ea1afe3697)
(k 0x334d9384db2ec5fc0c3cd7e5ea5c79a0ad3061a5cd36c9de8b9f281a0a5b08eb0ca12edae82850976bd699c35d025d8620c25b6709ee799f22ecf369a07330a13b8a622abd4ad414ba06ed))
(b 115
(k 0x42542d927c9709795be4bf1154b8a63bbb41f296a772b5da3684a525f942a093e4654f4760ad3)
(k 0x1a253414f703be3697619da5088d94c46cf9505a27ba5d03374a1549a6bf04cc5ad936ce13bd862829740dda04b656f72fdb2f3699f2bb)))
(k 0x4b9057e4745950a5453e2a95a8a2328aa9f835157e6983c98e619769715b8aa3295afcd30ea8c71))))
(b 64
(b 108
(b 214
(b 109
(k 0xa54252d4cc9f092bbd2b31e6e10aef31e5a970c77bb1464a525f93e22a95bbdae2a485294c37b9fb0311ba0a16a5a8ab3aae83a2a455474cd1b3fe7343)
(b 149
(k 0xa0ae4c924c9f414f746cd9)
(k 0x122b940ca5414f72ece1334db2fcd532411577a459a5f9b66a976f905fc255208acb5de97141455df035c9c2908245de97425210834bc0db2354ef3dc854cd373fd0550cf33858ec3)))
(k 0x4ec91779f34f52d5746d2b4e4d90c714f5cbbca946d2e4691d4ad4b515572cb0c53d434ad0281a2ab398a10346a9431a5c9510810aef52c3aabc75154acb2b3))
(b 112
(b 132
(k 0x12e1421d50eb690850b44db4b4c930e32a2a5f4f0c7874f94b841a6c8da5c71a188dafc831c6061431b3e4a53264339)
(b 60
(k 0x26c8d3275a1058aa77ad4b896c6477c848150d3c5fade5290a49922648ed0eda1a5a61d6d1b4b822e5c0d05c912b2b7c0d4341)
(k 0x3248cab66d92f41064a471e8a826c8d32686ed08da6dda48a5c4da065d922a1a09c54f)))
(k 0x3f50934cef2ec96b26077e5cb294dae567eafeb3a0e97a7217e6525c833f4a1a08f74e51b41519514fd09a7e94229eef96dbd1eadacc1456da5c4db15665284a9647141d4140cc550952c1)))
(b 54
(b 214
(b 112
(k 0x2ba9da6698a42619db1555c58d054b04bcde4aa6a8613b38e0d778a899a5d4d285038da5246cd73e64339)
(b 108
(k 0xa5849baa91debd284ed08aa74976194276b64285de7b99276b1c2069dbf92e1ee8925c592762a5098a1036bce52ab3)
(b 96
(k 0x17ef7334dd2ec212af3dd15294fd61b6408395aa4af2ed8650b4430e427692e14f7bcad41415a67eaf411562cb5254dd0ba7861b65053dcd3a085fbbcd93fd333b4e103c9ff2d3b4f962b4656b3)
(k 0x31da6af25431dee7e92aa930cbf04b61294a4ad123e72a0a56b3))))
(b 112
(k 0x2ee9740cd70a12287a9792a2092f4844256650c6eef3923e8d99221b2f45d2e4c52f50a3341)
(b 96
(k 0x15ed36caeca93b4d13bcc5084ddda221b3346cef40db28cb0c7692e9097699a861fad93dd862372b105a6d051d69af499a32314fda08d33f4bf464d19588ea3d7753e5eb3)
(k 0x1c28ba3c25e2e96a424e52a81a84f72fca092a6888b9768f1194bd2b505161dafd47af5422424ace5414652b5484652e40d3c46eee96903395043f65622f6b35e727ca3d66c5))))
(b 102
(b 109
(k 0x8dafd2915992a5a8f9627fa0f4142d4f08dae44144ebf390f35f976769f25085fd0248afc8368cac4ee0683a667ea529c87cc95294e51ba199753d2b35d392c65b15)
(b 119
(k 0x50cb4a94e69e51bbd45485075052b2fea097290a9e9c8a0cb5434a54d485398ab643860e45542a69f290a72959334e54f41c9da8683c557e27506d1)
(b 99
(k 0x9dc24fb689de6cafcb11095069e212d19c9c2b9)
(k 0xb2a42d12c4bb2bce136c3747f5f88ace54f5c8a52ec71334fd324a68e235a72bf2bda2f904ed7e4bcad412a481294cd68992589b20aca464a58d0572ed))))
(b 108
(b 109
(k 0x25b4141d774e44ecfda09469c852ce4db8ad0d2b07eaf4ba3184dd265d42902971154addea5a52a0a72085a7bbd397b94253dfb03)
(b 119
(k 0x4cc4161211553f3279bbe5a7ea0e973b4e11418da2aa7a734332413999b663664c8422aa35fca93cd396b95e505155c9ba085cccac1bb2bc9973154e5ee0d98ad05fb03)
(k 0x3bcbf40d133852136c176b97797a7bbe4fd04bb1d726b9fa909f2a10d94198e6497aed)))
(b 96
(k 0xbd2ecef3451b2bc424a1779ba5e9a25d8db3e52140ce13b506c30db7ea5670a5a5f8345874f3f4af2ece15168622a7eb0e06b3)
(b 112
(k 0x59ce442672a1166237395f9226b9fa6490483106579250c396a83153f51b484ed3852e4b44ed37a7a369730c50677033854d5dd21509644889ca952e6495e4e5034551950a4271)
(k 0x2fd42ef0a19caccbb0b35e91a6398646c61bbc20d223dacd7e41)))))))))),
(b 94
(b 109
(b 127
(b 81
(b 93
(k 0x12561bbcf73e48a9f2d5206e510230c1411d871b)
(b 75
(k 0x710d9548528c81184494aa7da0a6482e9850a290ef8cb1ca9a8682992819194166ea68dc54e4692a561f743425118ca6ab1)
(k 0xdeb8c6d0547c1cc3766a8e5ea0a5a922274912c636729925307d9e46131cbe428286617d8729a9cab53346e65)))
(b 96
(k 0x11b4247b41440d1a4b8ee3bd154ad053fcad485032f98e58b0c40cbe50b94909f29ea2e50a2281bec1f25340d1a3595a1ed426d83e67b2145c58c64eecd)
(b 76
(k 0x17a1da346b3245f2427a8a6a140c3536c0fd866a92297)
(k 0x38af4b125c45cee96a068f9aa56817cdad511d2ec712d468d617cee6d8a61025f40d0928cdb4b8f51dcc94ac5325ce20fb3ba1497589bc648be6d88d36cc24d44d51b77ce5014549738994a1))))
(b 176
(b 194
(k 0xc36cbe50331cdf3242072b2b92a3293a10f48a375341a12ef0a1c257a588e2e5)
(b 210
(k 0x1aafb324e53641a6f95e9de309cb590bd7b9b21f6c94b4c343d0346dde252bd72a0c242fb3957a95)
(k 0x20a6aaf5033240df4761ab264a1eef3649683be0723ad9429bac669a4225aa6bbcf734d6337ce512d5e9de28eef81e0e72206d539521a783dda672af4ef4867b19)))
(b 169
(b 194
(k 0x833dcbd324908536770f64a6e8ba3650bbcd33e45e848d3d863d837c859a889bedb0974457a77a06e5)
(b 202
(k 0x485de7b9b2699be42943251930f2f46f048627395e992fb0df3be731b4042376f9ca9e80a22e5)
(k 0xc7509f261ce42f4ef9ca467c9b688ba4e5324284b177a3a17afb1925ec14df46e726d89da0a90af4f731e9e0a166c851b3244759290942ef11b5eb6eaf19)))
(b 183
(b 194
(k 0x619265ebdcd33645eb9495324d531c4b8cf3268a6d93a5086f92c6f394ae14cdb274c96692aef)
(b 202
(k 0xa177b1cf73e50f39424db277c6c55f4a34cf946d2d9c9cab396f3c4d9a7bec7d9ee669b2509be335f272864bc446992508a72d46ddf2b)
(b 178
(k 0x92bfcef48ce50a166896d3e3a3092a4f4b15eca111d77d5e46fb2ae779ef1b)
(k 0x1bc1debd3798f2b11bb5943392544e8ae44864becefb79424acf41f277c059a1de82c06debf92a11b7794d2d354e5324951de66a5afb91a220a182b353b46c95394ef9cd4d1d))))
(b 99
(k 0x43d02ef364d34ace509734d7afb1117c9b672a0a69b3431e0a959de7ca3a728d53fd3f4a4f9394ef7dd8c0a6bd1ddb26f9de639aa829920fd2e3fdea2f5a73b)
(k 0x28e7fbbc9339434ce258af4418e24bb541eb0f779cac9072af55a1f6c939431469ea364cd354e540cdb325061cabd2c43299a5ea0c14d0366a34819ea5eb267695))))))
(b 115
(b 129
(b 99
(k 0x8b0a3959e299874a8cf19d85b8dbccd924c749e29f8c949a524fe36fb12d1fa668da1eff)
(b 176
(k 0x74cfc9d0fba995a489364fc7c79a4c3e506798be64a124b89dcc4833ecfaa3)
(k 0x414f91f4a345d1343d1b09156838ab4389ce9d45ccd379464d52b334fb2107d51882c6535a7abe8ea3e78c244b68a9a92128d131c49ec6e7241896a747d1248f1fe789c451a0e56236ff3a63af3)))
(b 93
(k 0x72a24f35151b07d9c47931d42933dc7d0a158c92799921c8a6188d2228fa4793af1045586ef299422a6fb3ea8c1631b3cdb28f89d2859a277054ac4e962419ab1b245eed1)
(b 183
(b 105
(k 0x244e50f68298648a76799aa809b3331ca0a6911eca11ddf6c9049bcdb2245ee7d9ab1b080c7ca3a9a369a827afb91a72358e2a2a2de2df)
(k 0x3bc6d8a63b91a0f6fb3949b46d42d93243ed1a1337f9dcc947c8d1fe53589a21a29d1ca9316d3f3fd42cd07da3453334f7364f35884db65426ab1c4693a2f9b65188da2cc71bd42df))
(b 174
(b 137
(k 0x79d4c3d4d43cea684a3291a56930f395a46f122b1f)
(b 133
(k 0x849f6a13cd3b1e69aa8b1f11b4269af109b509ce8dbfc72891286364d9ce7d846ca68348d62d1)
(k 0x96b2533262879e68da0a8f9fe689aa3fd333455743d1f46df6ad087a3e3f649aac72667c99287a1a829f6cd)))
(b 75
(b 169
(k 0x45d233546ccd08dbc6728aa46394fb8ca1f651466893e639b2669e343)
(k 0x66c5c3352a44a7e8793e569ee51d5491912ac9b27b9f315066bdd627d9224f95a64b4414cc7869f6569926f94528cd13fcf14762e1df1746cdf414f93dcffa9828e1eef3dce536477a36ff346873b))
(b 66
(k 0x2d4c92342453a3e94606ed928cc73349141d0c246ab419ee455176f98e669b75305f475e64a9a28ba12348f364864bc51ba988d9a4df324879be7d9b26492e86ad)
(k 0x4dd1f46c47db2f937cff09ac6e729191f3462b2d0db6f9a27f841b453b8d9cb1708d79a0a6d9ca849f21be832b5464ecc927509788c7365fe364ad27cb1335a343)))))))
(b 121
(b 104
(k 0x1aa893247725c934150d1fe649de7d85d135819f6829bc7d6ac843b9923790a7d92709153918819936929a98a3e8edbc40d5a4ba3a0fead64cecde1ecd525c8524df6206f12147893ec926e56f3)
(b 137
k0
(b 108
(b 151
(k 0x6f27c9128c892847f9e268903424f148d1737942679dc464ee669e639824d4d1951878a14f3354e9284c297)
(k 0x8d909a29da66c3324a1121469a23b92e235194d491819ee50b55050a1b0cd14b91148d352452b8183fa449f42592f3))
(k 0x192d130d0d284258de7d8b64b93e8291e8a942d5090a5d0d9991ea682fd34cf81884c7c7f1bd92f3))))
(b 110
(b 129
k0
(b 137
k0
(b 127
(b 133
(k 0x8d9370336c851dd0122509244930e599a060be8b20cb126d194d4938dab472a84f9)
(k 0x111041c6c719a9f68fac658a323bc0cdb3dcad9f6242819fc9f1ad1f4ed29207198da8a808258def351519206e53ee12ad284f9))
(k 0x161))))
(b 126
k0
(b 108
(b 127
(k 0x6d275ee972248306322c7e3793ad9324fb147459f21f92e284973e44920686a2e7c9dd06349392849f25d3acd)
(k 0x13b09b4ed2a1be424ba124e8ff508ef1dc9708da56491a5e28b2729d1222573b46de2468e6122f37fa0d86d9354c9))
(k 0x49c6c76972350d0a4475e684a1e4da368328c0df1b7ba06419aa4bab4a1)))))))
(b 110
(b 100
(b 127
(b 109
(k 0x2f942ef22a870f9488fb849ca508ae9d0bb8aa564290948835194878d88aa1d114e52340d1b7d9ca83)
(k 0x1112ec106fb28622bf47cf70c95d832d95432857e90c25031061539cbed2b494514a69101bd4cca5ba0d095fa06193393552b3f449089419fd76f9))
(b 115
(b 129
(k 0x22cb71fc97244bb66c274fa4391605b4592ef3509220be3994ca112c7d27d075d0bb3ccae509fa488f32868a26c7b25ca198a1222a8dbccff3e5073311b7b88da0de65da122434f3f5157d9aa85)
(b 137
(k 0xe6fd484bb66c415ce50a424861259a475d0bf73a1264a425b8ef3ec932dd1b50ccc4adfa20c879a9228cac6486130d)
(k 0x4b5ce1b6a13f4851f51b4b9eefb10e418a64b90ab31fa798a1869228aa124ec7d3dd1536cd53f666bf0f745d2e4388725c836d9427fa1a79992bb)))
(k 0x214236a13e5be0a19da125992241bed0f40d924551b2370937d35030a5d429a8fab192784a2b333cc79a130d5fbbcd3)))
(b 76
(b 127
(b 99
(k 0x7797f174249f244e52b47785321dca7c8f648b64418a643a129084ce237f53e8afb)
(b 97
(k 0x93bec834352d3fc05093d5031032b91a429b6b3)
(k 0x1669121d03106799ca7b96e222910fe489eb1b414e54957e819360535ea447b26c570ae5ea0d669d1223f9b291891252fb4850d39517414ff8086f21c48a4c8b32612ad)))
(b 115
(k 0x9134cd93f46f37cb31ca1cc8324cf96c9fe6f829c24833f5662bb1520c851069fbccff69a7469a12419fe7d9ca9f0b3729b68b922424fb2448314db2445394352153cb36f93b3ecaec6da6a1)
(k 0x12709354a1214ff34ce52367c90e489664e95a79a1206fc65263fadc5321cb350b64c9)))
(b 127
(k 0x1277da1a96a7cad4243f936418a64f8ee5ba12913e43e57e2368324cf96ca1256a84b3)
(k 0x2849b3cc852ecad3fc24ea147dca778e53cd061ca8da84ff34d1f5b9769f1112edf23b92e568999bea139c50a024d8c71b2369d9faf95ba4c474ef6a992b3))))
(b 100
(b 109
k0
(b 86
(b 115
(b 129
(k 0xad1fcad15244bf01f8f696bce568d97e48a76a111b959f64e52b248b67d)
(b 117
(k 0xdf2358d2b0dd531f4fd3443c52a3eac67e9a277454257337ca46939e2b712a8a87cc8ea6a2ac711)
(k 0xc9889ee9f0f31492a324d158d153f5f68b8913951b36e127bab41bc52849aa21f2b48de67ea2a7bb1c849428da7a1e650c9d531f6467ea2adf)))
(b 121
(b 188
(k 0xc97da3ed3105789a688ad6818789bcab64bcc325e2ef)
(k 0x354a13ccef414d334421f233beba7b9aa6fa2a078ce5e63f14c2b6721496e68a2a499d9bc2fd929117e24e91aad428a9a2325212850558d153455a34cf1444a139d6efb))
(b 129
k0
(b 117
(k 0x1bd534552b40c8da76b1a1278c344ee4ea9a9e9e87dc9d0954e46b193b95a2b3311b7b9421ca9188a068f88dbdd2540ce547dce24503446123ed45444651f699a4b5332503424fd245f2d1)
(k 0x46c9f037bdd86d136cd5244f1)))))
(b 121
(k 0x34d032fc699e67797e5b9a2530bd779a64d94268cb434e6705)
(b 115
(k 0x24b9c9f12e6daecd543c4b5f6829aa79936bf0fb73a26879f282a129d895be50546d570afcadfa9cbce66d3)
(k 0x4557b55e66a7a1e9592b86aa6bf2723f96e1fd1b39c9b25c8ba46ef2849f1331ba9f095fb44d3)))))
(b 108
(b 64
(k 0x5b077569de5089b9de81a0ad536d2e4491ab3077a14c94f98646884a84f714284a0291bbd9ec73c4d1)
(b 70
(k 0x9cacc9b3bc8931cab27d0148c952663c4975e9de9c84ade67ebc46f63a2a12f2b3e4b193ac9bc4e7405116892a91a2d19)
(k 0x30c550cd9c8fe8d8aa7db44c90f34b9427b8aac709593922246c94f4db49d1b14377a3656a4e889b72b3dc92bd)))
(b 104
(b 88
(b 121
(k 0xa26f050bfe46fb1850b0bd6f9aa49c1b48c613793d3f5535149349df62dd9a3dc770fe568b0fb64859c84a1779767b9fe49de6cf)
(k 0x12a3e912b7284bb0d58ea4677a125f99a64acc5d9a61141248a65224951f4a1089568d63b8fa509d24d4590ebd))
(b 64
(b 121
(k 0x3243cd9261a6e8290a970ef449d242a846f9e63ba4d2b3543553e50a0a414c91274bbbd033784bb545be22a1484b77d8c925ca14847f2dcf724e5666a2c9b)
(k 0x16e50a562da2c832b424ee53bd2b0b77d9ca8945afccd2ec49a9e9191a1270923489215deb3))
(b 78
k0
(b 70
(k 0x274bf2dca791222a464aaf4cf08978a228ea4667a16849d21937da3b4f33d2b7eb1cbb09586e8ab3)
(k 0x44afcb703f5f727a78325f73b9185fbce563cd0148d538d9eebd1933ede6849fab1a8a7b83fa8649bccf79599ac7)))))
(b 96
(b 109
(k 0xa6f937c849ee8a8f2db284c70454d4de29942ef)
(b 115
(k 0x6d2b3bd1b0260d92a5d862859fa8c9b4a11865099a793a47d14f1884213b7c9e67baec9f2b59e809e22fc9f2b50915a6399a3397e4f9a6a11f5168f)
(k 0x6d1ee2a93ed15b9868b33c93095bc4a12450139ccd5b99e61b1c79)))
(k 0x48c48dfe84a729aa3e7ca3c48d5a7f99a4ba3e79)))))))⟩,
⟨(b 62
(b 127
(b 110
(b 178
(k 0x10ec14ad0532ceb2064f9822c9d650e0a5b8c31b0b75185ba7487bf8b230bb420d3232a8e7a9d620875c0d3a2c90f11)
(b 186
(k 0x27c9121cc1cc9ea51a84c92b4849ba9d10eb113a13b113d503494e12b46521cf29c96220a9d21d462904fa84bf21cad2c492189ba2a849bb47f22487519f4122ad284fa27d6261)
(b 210
(b 179
(k 0x7d33e94adb7f32d674140639732cfa4c93a565295b533bfd04284653c946588c22090e1437f2dc412c683230a3149ea32e88dfca34e952208c339)
(k 0x105485314a5411d629992aeade8393ba0c9481a8311266799da98a062667d40c81ac4fe21e8323))
(k 0x10395c6d7b15a43c4499))))
(b 94
(b 154
k0
(b 108
(b 178
(k 0x12f094441431b40e7299a76514ac4192e19a6f3b9aa8d92409f3b924ad3793a5197a290cd35506469c261)
(k 0x13120e6e852428dc1420dda63a767d9b25ec4420cfe1246f31cee549c2237214bc510a53acd))
(k 0x568a4a3464eb25cbb05330c42638267a86282866cdd6675905485115e892a577f44414d765e9424bcbdd212e810c4bd3ac13077a397a75a2229086329d)))
(b 108
k0
(b 96
(k 0x1094b884dd32d41)
(b 100
(k 0x3ed1b3b50512f43b9c3e4ed426be12e7d3b4bb284c72ddce142ed3ece14250f271095696e5f8c319133196be8385b8a4ef43a2210ead2f4a12dcbf73966e9)
(b 99
(k 0x14148c11bbfd04929787d94e475342448dc25ea127dc9c46efe8495245ddb19)
(k 0xa99967890691a32b7119769c211b8cbb509385b6a927a384f33ed053e6a684b0613b73c8d3d74a56127098c886c24f93664ead)))))))
(b 117
(b 110
(b 178
(k 0x112ab28d2b44413e499e4b22ccbd4e9df7f0895598427622eb)
(b 210
(k 0x91b856f055b04a3709e71b4c4eb1da7984cdb2837ca529f8ed3acc13666221f275053145dde15978ca53f1df333ae0b3b)
(k 0x2f72356d4146d390dd4f9424e92660849cec89518424925937455014ccdde708427989776a8cfa03fb663a639ce609467d18e51ac4c327)))
(b 100
(k 0x488a52f1f44b90525c533e86a0efc08a4ca6a96f2741c14c6421f3b45d2b43503444fae9)
(k 0x35666a144b04a90f92a4ef0fa2c95327465829708dc9cf12b5433d51960a34b10ad189ba67a4e75a329d)))
(b 157
(b 178
(k 0x48ced4250e55b0459a6484ac40b3619765ea74237835983624a9eb14c90e109569da8da1c992ad3d60dfc2ed3261)
(b 146
(k 0x3cd6e9f3bcd5264778c32ddce6a966a31464c95a549665ea3a9d0e75185da12ef3b4f32cc4861246b0cd53e532b1)
(b 210
(k 0x9f2649d32c612c4b328c4e96273858c6d212b53267ce49da2e9285acecb12742cefe998dd04709e61b6f32ed6a67a42385464c83357699384a358c8c17acd7396604fcde4687608fe829eb2f)
(k 0x79c8d6b5dd5b10e4ccf52f))))
(b 167
(b 97
(b 146
(k 0x39d467d285092c4e1264b3)
(b 178
(k 0xa7a6484b04dd184eb)
(k 0x2767d1c2276c7285093bcd536c6eb84b35aa5e0a13e9eaab164b705ebb4d51cee1c9a1d83273ac9918217b593fdda649a624f0f7984f636c12cd17444c770911758bd2ccc13ae5f53)))
(k 0xef2f4932a4cb0e12b582ab27434dba6095a639e20fb3b76996b50978a57a3c982248c218eb14bdd2758c73ad1d8c9e299))
(b 178
(k 0xed6093230a84779da4eaec609dae10db98c24eb)
(b 146
(k 0xb728c9d2ec991b6779aab1)
(k 0x4f4b52aa3085557aed1c2ef3556a84a5e0b75ea267abb47098678a12ef36d8275c9c990e13be5e9d870ca44cbfcb7246ef2988dbbcff365ea3bcff4a5334ed3f3ae8353)))))))
(b 52
(b 127
(b 108
(b 125
(k 0x12e91a2295a36f14648caa4418c62068b5491a1bcf111c633eca9a32c74d43b62e4ba1a909f23dd3331a0cee99)
(b 161
(k 0xee856397a99284b749cf9)
(b 188
(k 0xb722cc325c9f24a459ee4bbc4ed06f769764f9de458819bc973bcf7639b299)
(k 0x11163bcc973b4bb0774c92e0deb54f8a15b831d32f32fcd93b6233b0bf45844ad4bf25d2782a6a10337ad53e15f76a24bf22c97364bb5b844adc83354972b6231b))))
(b 110
(b 84
(k 0xf90df325460829312c732a50956c342b4de8d8a0d4d234452b3c51948b6c6f870b7cd93b5098d8f630496428e1424d93bcdf4ac852dd22a1)
(b 60
(k 0x48b24459b649add2b11b82a5624f1b424f51bd3d4ad3ebf464769be0c23cc9c1da9f13d4d198d8849e4a92dd22a1)
(k 0x444f2af851b066a428a488a6af54640b7259853e60a0a3788dafced1bcc9424cbaf9ea7d21a30824df30d1848b0f7424d9868c2915691b26c8d18448a369f4657e41)))
(b 94
(k 0x3244b976653d429020e0f356092e7aac68ca0a74895abe2904d073d4fa73ab4a9)
(b 100
(b 84
(k 0x5b8b6819c2749867ba2cbb25e276e746d013ee4e88a1212e56d5517384779c25320d092866a1430758e32c1)
(b 78
(k 0x835b97f5f1112fd0920c97af85b906a9bb60e12e88afcad31d63385cec10bf95a127da0e5684bcedcee9)
(k 0xe714adc20d5a508295b863b9d074bb041bee70dd6e1195baec9b0e75fa44a12be20b274d5ce8ca5d8265)))
(b 99
(k 0x419c25698f2b424d908376a1270a4424ee12c95a5e9b2fb)
(b 105
(k 0xf73ecf94244a5f6829fe7ca0c90a3288b6c4d52548a4e444f99586192284ccd414450526e770d13549d029d9d288b9c435b27b9068c849a45c27d9b71b)
(k 0x205e2739c22b28176922b708cbb4973856e26aed3dce121276a37196daa4bd)))))))
(b 137
(b 118
(b 84
(k 0x5dcf49d9c23cd0d3e6aa90873b860a8892e29a132709f5d89f70a122dcdb425212ec6faa870aa4bd2b4a73554c2dcdb2a5434ed1176a42708db8495719)
(b 104
(k 0xf356a4c9f2a4bf0fb13a365d8a68ca4266a349b08d904fe2989a82a322a4b28e9ce97)
(k 0x932fc36d269727c8d474e70e1329ce67a64a917e2dc972b4834245ba02849f52f386be8c83cd533ebb60e1264bafcad07f5da5e70addcea3)))
(b 110
(b 188
(k 0xa49de5e9b31b44431e22919a643c64993e42dd466397a4c9ea209d62adbb351315b97e6e882f1)
(b 179
(k 0x135065af99e209ce9ea3a75aad191ba49aa65e89f78a321f48751adc3c4dd93a33050b76c9e311)
(k 0xa15e9123faac9f264a33cc7907ca4dba639ce5ea6a88adc78851b9cd33756e849f231cd92f50d88870a13274660a4c9bc639524f8549e56e6ea3a91)))
(b 94
(k 0x49aac7d33cad2a4cd0f156946739421a8fabd)
(k 0x21ac92dcbf0f15e8c2759ba8cc6c4cd7e20aa12fcc96393e5685f942f13ad7afb16e5f825af4a95095a86b34374bf384bb54aa67b9124f850bb53563b3c5f97a8293e4390a143191852f1f56ea3))))
(b 117
(b 100
(b 78
(k 0x4143789e57d6f334448d89e5ba570d1ac813ecad3b40ff351491183aa64b87d9db272f5cec12561f2619ab3339e7639ced7da22e9)
(k 0x122c12b4bd119434529783b6c69b285823595a4b9342ae569a9ba5ea22788f148d351225da1363226be4b848b04e94145b46c58d82ed739942453e459d295a22b1))
(b 80
k0
(b 108
(k 0x46cdd9998e8924426c97788fa48af4489d2849093cde297a7ca9)
(b 104
(b 118
(k 0x153328eea1354ef106a9a229b0e1328a1bbc9f3cd253dcd98695a8d1f282a127b91b799095644ccee4fc6d2b3eccd3adde97)
(k 0x1ba971948d1646a8b28da7c31e4e549e6979eecf3a415ad94fc1fd960de9763a321e7195490a593089a1b26113441978ca232416e8bd0c75093e4348579a125933479a5e5e905e28b))
(k 0x12e3e8412152b415261de91608c7a56489ce8e9f46f4f8970c131d2e931cc9111b9a8c2959227590948d274ade29f2c821522650f14f8de590d98895a374eb4f904f2b5)))))
(b 157
(b 97
(b 108
(k 0x19aef20c97234ad2ecd9384db2dc3fd7a6d96eed35454d326aa331b16ef1)
(k 0x799c2ad12f474fab733c4352e70aec4b836d827d569e26997a9922c419ce1b6c12ed0ea30c121d5a698b2186ef67aac769c2568849f5b67a9a66793b46cb773a3ab5))
(b 87
(k 0x26ca936c18265309529933c8b0e76096e8c9e2958f26d932b5186259e25da567da3666ac6186972b4d33347f9a8b78caac63952106bd31cd530d1b2a532b1)
(k 0x25d7ab12ac93041a8d2e4592655adc559525e95a63976618c730d626dcac2f52e5d9a66d8db56851b04ab5bbec0bd4cac5d26096a6995a1623cad4e93548b5ba440835e9b67ca06992a5625696ecd)))
(b 97
(b 167
(b 108
(k 0xfb74af4e112b799da70b1c3c5decd)
(b 110
(k 0x3b56f1b17ad333cd531c34dc26da2e8498e6f)
(k 0x15a7d264cb36ce133ccd2a42b4a1639a67093249d9e73aac299c24c99ea1902518fa6d8669c26a99eab4b9ea5b850ccc232a19da5e95a4eed46cef35449df695b850ec1)))
(b 108
(k 0x6db74cd31c142fb2458eef0ef4caf488a36d5)
(k 0x236489f6b70816797abb424ad1aa5d99e6d97a9922c30cef355821dac16d9a670a8c3bc8b5087692ec14399a568823559eab0739be1e769b61dab74899e36ca12b4d3364d53fcf53c636b5)))
(k 0x2649709daf56a56b4ca92c4474cb4c9ba54bb4ef094c9d9615ab52aca960962e1182589326596e568992c55244b345a9321bcf1589d6c7))))))
(b 117
(b 80
k0
(b 100
(k 0xbd3bc526fa2c97079d1c4b4592e6f9db2b1e4c109b5a8c125c5ea7d094d4fa70a5e3c8a9cbc794649f45c6c142b7998f24b9824fbec39cd60849fcbd464526560a0e4f96291)
(k 0xa127d2b244c722c0db2f2091b30a5674922b132c79)))
(b 137
(b 100
(k 0x4faf4bb25c852b47908cac6fb4bd163c55f3e9ce40adc2568ca1db60878cbb4e73c56ec1)
(k 0x6f4d8fab7384465b670aa448e325e93e3eab425c7d2dc8d27d826e8b2b533c8109f205765483ca34a1599926396a5ea648b))
(b 97
(b 167
(k 0x4bb0cad2f4e10888a4fa43a5e70a369592ea33ac6f33439cc29909793a56378b2b5204cf066abf534c8221284bad4cd33cc236946b1)
(b 157
(k 0x3d5bbcce7424bb0feb50c46d33c612048b0815699e991e420cfa8495a709760db299f51b4ba8c3cde25ea365999e6a8da17a513bcdb35532b1)
(k 0x2f4a125ce1166619b65d9425ea648b0b72f4fa509c25d9d64ba8c65946259222c8deb50996396e678ed5e8a9a65aab1)))
(b 157
(k 0x60a5d0eb52b4fb122b12cc8b0b74ac97384bb25843b04977d8e930522a33345e92e5699a4accd5898267a6411b709de73a1d8245962308910b1669765488cab582612d43132c599e5328d)
(k 0x384ad60a1c8b2a4b10bda98c254a3299))))))),
(b 62
(b 108
(b 144
(k 0x22f053dc3362e5fb644865e828a6509da4ed2a62af4a3117485f6c7232109abc9d294b51f8298e72a0e8084f9063150c87484c528e36d1)
(b 164
(k 0x99a6f0f3454d4a43453341a7617f094b5333eddf1d45c0d141973575dcc251c9c17f53979c25fd536890ea198b1b)
(b 104
(k 0x1f2f70a17799284a422fdf2fb394285096399a7b9c26e9f2424c5484f959c14639665e9929398aed0c5335de6e8c33dca12bccd485b218a18d051d59cdd5e9931b)
(b 94
(k 0x2ecc33e505315094843b5767099a63b244760a95bbc8ba3e7ca3290a7684a1e11d3b9ec9721cc58292153c3118ca331656b31425d9a20c3374b52e20d8a2ed2131656243973746e99a599863b1b)
(b 84
(k 0x11b8ba7cf92bc63c14c930c579f23e5f630cbb8db44344c341b066497aed)
(b 64
(k 0x61c152b31d0f1de7c9225c9424fc6c49e1283a3a20e367c8f795acc7b9f284861a0d096893e5098e0c98fa37414acc5475da41d0f48468cacf94148da5682c75675b)
(k 0x82a577f25a83a5690a3b1b105bfa5690a3ab3)))))))
(b 96
(b 109
(b 167
(k 0x50d4cf33fc7736c9934c6706f5e98a75aac9718a5f9c2639d67299a6d9323ed1768abc17f2f809ce811c263a2e68a66c3)
(b 127
(k 0x38439264fb334e53cc4fbc4e71f68ea2f01)
(b 94
(k 0x142af2ece13142ed7a77a32f7)
(b 193
(k 0x17a7cbdca1394db30c46dca5e9b6bf)
(b 61
(k 0x5097a7cafcdb1de7c9b6df15678a428b955809c27394d44cff384f936d2196abcc3)
(k 0x8ec048e9f687a428c85ebee2f5d4ac8e97e2f8f73bcf94ecc3394ff45d0f484a1299014aeaa27d1f2ad1d45e827386fc0413ef3a7a367fa42142df3dcbb95e265a1ee8739e3245))))))
(b 119
(k 0x3cd0545d0f1015797e1b2bf36ce13450533c6c26705699176ca1e709a25da0c2858e4193e5d85ec6e2e13eab404d15fbbc1a67bc6d7a285b25f9c263946e7)
(b 113
(k 0x41bfd7a899b6d31ee6fbe437e427f9b677a268bbc4d10bf789a67b9a2142314753217adf3e4ff384eb3bd571b)
(b 115
(k 0x39c415ce8097e7c86fbcd1b404fb4ecc569abc20ae73ece54498a509e60ef4fc14e53cd7e234f347517236a1033a6c85beab)
(k 0x11b41427d42549a6ab36ca33441def12ace163a0266932af39c57a0250a36779461c93e739c209657b64c7072a9559a2bf)))))
(b 84
(b 104
(b 99
(k 0x364fb2ecf34cced0c1709a663c146298e449da27d7adf)
(k 0xbedf20c548be73b84c73b420a83228b676a3a738e720c5f1ce2fa7d215e8e720d86d31f61f290a0ce7475be04996e9a76a0d2d4752139e0ac9))
(b 107
(k 0x41d2747d1d0c18b9ee8fa4245cc74260a9dd74829152b0a1849f273a020e17db25464ab4418ec92ccbe3bcb331cbb508df2ccc92ed216d8c127ce131dce99)
(b 113
(k 0x54942619f26db04a31b6d11426da5a7b8e136ced8b9a29f)
(k 0x3b49928cf723cc537c950244f2c16d9c267a0a6498e096b1e0a7b46d8a384ed3dd86a90f93048f324d31926d8be50a64f636c97324d1315221852ab3))))
(b 120
(b 104
(b 179
(k 0x385df2d534c91ac6512b468ca76afc06599afddea139c126820a927cbd24d052b05a02189d622eef3fcf7414c93b45faa4bd0e82a682494052b3ac8283)
(k 0x282f344d071bf21203173dc4cd065f8be49d1a94a4222f414bd424cc142fd2196942939072b))
(k 0x8d2ec9539c7392aaf0ed639054199e4aaa45983bd7f414ad05b79057895ead9ce2370543d178092aa125a59976408923288118449194bb17717509ce99))
(b 66
(k 0x166794c91e41546e72ec392e5010bd5fd067588339c953acb964847c74e73d41dc82955f85d97ed91dced3349309ec70ed8297ebd28ceb2e542ab)
(b 94
k0
(b 48
(b 104
(k 0xbd0f72e5214991a82a0c37c8d3ba0e8e92a519cec90ef30cc94ae8612abd225067a819f122da24ed46837a7c5b224a331c83254eebf)
(k 0x4192a030a0d67413d51d4052eb933c8d39c9f0db2fdd68390541dce67a02a3))
(k 0x142a923ca30bd51b9c5092a106a90f582a85210e5195c964ab))))))))
(b 102
(b 144
(k 0x1574dd2d51d414ed7e6695e62b64334bf8da0a5798ad10ef4ecc33463aa0a3e80acc137a7bed0197a5a8387da846f344b3b84ef4248f8d870d3e42c1)
(b 164
(k 0x18675aa4bb3144dd2743dde6d9f272a268fa2e94a667facc990bf4765e59a26949869398a8bb44a68826ba5a38825b447f5463ab91093d5aea1aeec1)
(b 104
(b 179
(k 0x11755c1d717af862a0cdd5086cb54ff2e4eb96824b54dd2757f4148459a86389425f857942d93065a6ba4e6ecac61ace799ca57992499df070bb6e99a619d624cd35c9931d)
(b 188
(k 0x1e74d414ff3b4c1384c91216c98277a3e7fbe42cdee4f8f93cdb22ccbf779fe649af2d)
(b 161
(k 0x21d5f064cb4f98fa4f4155d134846997e648e5325213fd661f2ef284d93fd731d30507)
(k 0x20d873b394ff10972a3e96a4244d210c337c7676f312720d666194223f4153d7e909a666abe166ff2fc9f30e3b05))))
(b 94
(k 0x4b5ea4ea9b4f11b5d972248d243d05211023e54348576579926085da7487124c196cac1669d53f2e769ba69a12249923bcfb364d32ed731d)
(k 0x284bf375053344759a42acc8eb0cb90b35289593ed93acd1375762ccd727d8687)))))
(b 94
(b 96
(k 0x18663aacef334a51deaf37ce7025b4d56779ce4295e508db284833caf4286562f9066b9ce8e83592c6336c6297c971886caa4f22dacc778be236ab4194233890a82f33bcf92adbebb)
(b 84
(k 0x30c1bcf2958a9419ce8daf4308963198606e6130cde8d92ab30db4fa3a41942bb0c9a0a56a7966738242bd1b8e6db3c9baaf)
(b 42
(k 0x1065ea941a6615092e9092a40acca93240d66f59a3654837d054266902c51425e9ae6391a6992a4155e4098ae7)
(k 0x8eaccbd2e48d2ac8da1e7da56a11527392e59837c64492ed21254be1525d9843dd178da56ab255214190222e3cd052b484bd33542c5))))
(b 104
(b 96
(b 179
(k 0x186eb2fc186831eb742858a35d86729c26695e1e6778ece530d7ed905fb7d8a699d6709ca61a3ab3072208c5188a12fcf26e81086283104714b4e723225846429e5a6bd)
(b 109
(k 0x4ad2d4ecfb384449d65d9e670c7c2fe5696c64699d71d0ef5797a61c5c82a568e9cf21)
(b 144
(k 0x3ecbf30d0503b96df6bd)
(k 0x1cabf34c5485fbcce530db28ba42828e53cd8e1a72b465213ed4145d015ea0c7ca428b85fbccbd334fb0fb0db1e5a80bbc2a57e6293e66890a84f363863cb55e2fcd320d212857adf))))
(b 84
(b 123
(k 0xa795efb3cc385e6898eb2f6367cb7ced070bed66619ba4f9a65e9be7688492d213858f05)
(b 99
(k 0x9f30caf2eca9384f123cdd1b2768de7daf42edde7391e768259fc734860ac7)
(k 0x9f37cd92a4c331c27dde498e2639ce0bd8dc5d2b3b4f32a506c50b32a5ee8293e20ac72ec71579ce2bd8606f95a834d39cc327d7ad3)))
(b 72
(b 117
(k 0x17a898a63b98a1dcf5465074acfb2edde69a84106d90e9a65e97260a34505ca799928988492d013ed2b778772cc3d0a90e97a83326369f)
(k 0x3caf4d72cc93304bb384a0a5622f414ad3e6bb14b90ed5e9b2629a60970545c67484e76397624ef534d72a11f613f093843ad26b33b4d321290a3a75b1e0a1f6c76b89098ca123572c9))
(b 48
(b 81
(k 0x13ec730cc12f4952346fa0282a56799867692ac517a1bce53cc62c6d3e97a563ccc52f51a44afcd7)
(k 0x6993e6497c952951d39c25ad546cc92cd3e05eef254a53b90abf06f62a3a698599bcbe17ad3739821df1d47d414a5174650739cb2a8662c6d7e8d))
(b 120
(k 0x1e45f0de3c99259a349539c9306fa092a30a42958ef37cf2a120a90a560ef3de827f9da490ef2b9e450582599863683)
(k 0x1bd5252afc5f214951aa549665c9b28d14a69a268b9658ea5a7a889b4e561acbb1dccd90a36a1))))))
(b 96
(b 144
(k 0x34cbf37ccd3eca531c34586af29e7da421c2c34860a7facc45caf379013ed4a4292abd)
(b 164
(k 0x25ad711b619a63f89f4dca152afc344a152af4c50d98e9a28b9be475de17ac0a3c313acd155636bb21e6da364ed6f46e5aa696745ceb46cc31ca779b675c3e4e5dc8f4ee3ab3)
(b 154
(k 0xb7c14fb4bc5e8b32fd2f4860a9d9865d861c9cbf2ee1f4f46c13ebf30e1e5d8c52bc4faecc38dd042f5425785494290b5cef3dcd15d9132ecd150cf346d7f2b)
(k 0xbf05dcadea8da3ab311d2ee36c31525d942529de7093e6898e0af5e9d69f0fbb7b5d051e566236f3384f73bd8687))))
(b 112
(b 99
(k 0x10f939ea8e863a052780a361d0f1528f28daa2909268e87a47602609c4119a7874c23952f5051b78a3a59)
(k 0x3c4104d64a8f14054abf10a6e9261e2d3404d7474ef4854a8d157504a549d1b0b32943b1d30849e1277d052f44d1b485e223ed746d2d0a520c760297))
(b 118
(k 0x2945f86da552e3891a52accc3314a909dc251b478a09769594a8f3d6de83b2ea11064b83a3f8b2528bb0752d165430114252a428ca363898ae7)
(k 0x2fc7120d015990e6aa7c1bd0a0ef8ba7cd75da56a139c49e0aa08b7cb55b3e6568d895b5d0e2fd41788ef364ed354cd3860273aa427e1269a565090a73abc57845d0e3d1e4e78d9ea8390695))))))))⟩⟩,
⟨⟨(b 110
(b 124
(b 188
(b 123
(k 0xcae1024d564170a34b32b4fb3e420b444b95671)
(b 129
(k 0xbd799f27b36cff2a43cd7a5ba364ba0a9f071559fe236ff47d0a81a0a1feb73ccf95692e8d)
(k 0x13e46a1a8da0ae104355279438e2d13e410a8d415c27d8819f68727da27cadcbd25c1ee9f5b91a46d272355a13e82c9d2e1ee8725d66db)))
(b 180
(k 0x55e3c2de367da0b5f26e98a0a1e7332cd05156c99da3757069bcc76adc69b26764884fe3df627e3745)
(b 168
(b 202
(k 0x34e4296bcd1747d093b531166b19a2b7992fb2eecb9c2bf8e121edeb3aa71b)
(k 0xd355a3637875ed6f4fd3311f48ade3793e988b7e2e7611f4696eed5bc5bd562ded52dd3e51b86373d0495928d55856c6cbd36d3e689221bc9134427dda70c6d6f35))
(k 0x12e9f8db850351446db69b99298a420829f324792ae6a5b89f4164f573ed19))))
(b 100
(b 188
(k 0x1f278afcc934cf716e4fa3264a5ac70b7484ab6f992599ca439ee7c87d0a485029429be8727da658af45b93e9497a439668c962d1)
(b 176
(k 0xb31da54992c707dd7e669aabaa7aa6428acc6cfb4eddabd13a9a9f25096e5882b35f4ecd5192c53d21e36d1)
(b 208
(k 0x69cb56547d3f43d57544d11052e9e66d9a66892264d054b4c7324d1545a958df7271da329628296e699560bdc19ecf73450f191e61c8de09d5ebb4c94895631dcb35)
(k 0x5593ea2c6cf142417b1baf8ed4ed1b2ccd1a288dadc0ca7927e3659d7cab9ac1d270bd7384fcd52748a3227d3d49cb7415199d85bafd053c4eb3dc275ce9f0874296e4fb463757))))
(b 76
(b 127
(b 84
(k 0x82c6d154ac5baf44d60e8aa5a5550d9596e45c5b9431b434ada0b6428b1ba0a3e8295aa7a4f09)
(b 96
(k 0xe136414d224f8feb322a2de56a0be40aeb78da4a2f49f3662a94a4e8fbb42debe16f6d95a0693a9ea284127d03a0bc48da6aa7a4f09)
(k 0x26ea10a4ad3e420d922431553d4549c214ca819e34125b2b27d42590f95b91a5ea1246c6b2348dadd094ad3e41)))
(b 115
(k 0x1bea926ca10df50a4c9d0ed46acc0ab699644124cb34687696629afc8d4e92c5497e5b94201d6f93cb31cd0e8b1a63d9da5093a6cbfc14149904535b9668490611a4190441964ed699429f)
(k 0x8d27d0656bc4a13dc8723c9d2249304d95665148428cabf234b21953a1b694a12bf3248d4648243acc282f14f9f2439424e869a7cf92dd0708da0d3e4990440dca5ba757ed9)))
(b 88
(b 188
(k 0x2a63ef90263890e11aff414f73cd8e6cb4ceb1b63e93a5f93e38bc427497998362286a4295a31c1b21ce2b3)
(b 180
(k 0x15f4256f46cf947cd317bb78875ed574105d5b9664fa122dec72cd574f059c170745)
(b 200
(k 0x15f1e284aee67a7ca92cc8d0ff3c49271414ab2745ea6e8298e17af13656e2f55687)
(b 176
(k 0x152e72744f92227ee77d9669dded3d17753d0e0e2bd31cb32a6a65d0bd27e6a2dccf1c4f154a9e4e9675f)
(k 0x1b69f4f42f4fa27cad2a44d63e90add0509f5e9f5ce599094f4694e9563ec8d5153b4c50537d635ec5bd8f1916e4890a559cb3543d3c71)))))
(b 64
(b 97
(b 111
(k 0x22aa0a6a9da4e8ea36ed28411b41ac5b2e70b195a2aa2a0a25e82f1)
(b 129
(k 0x1e74f3fd2b63b949d952d546cdb2cca1)
(k 0xd141926bf33c2158e6891b2c4a133cad36ce72cea653073b957e569d6849c276a366d9426f99e599dc5f8286568b2c51f2b46f6899f03079c9ce74352d4258e6ca36599b697)))
(k 0x1be4d92eb7244d32c4ad0df759b2a90412ad7eb3042b54c93952e4893637ce72c52934d6e394a907f2c8e28ea12970fe84a4d56c705fc14b14d9522a71b4ac5d509221b2a12c56ed1))
(b 148
(k 0xbd26c932b4690df5e8fe638f15bd3b46d35395669d09ac24b26884f916d0965e2284d12b50e17a54b7cbf27d5649)
(b 97
(k 0x72aad0593a625ba8b4f0dfa9c551b079b4d0325d8e4996f2b0db4b9a256a06509a61b2976a96f41)
(k 0x2dca090a9596ed125cab156449a66a88b2dd2e4887da5c8749af42567d104852dd365885bd3d45505053941c5925b9cb2b4252ec7))))))))
(b 86
(b 104
(b 115
(b 129
(b 179
(k 0x147074bd530f29e9d693a3a97d5c8f02c89a8d3c94647cac7109e4f9d6329425f8e23691f41)
(k 0x795bc8f13e3d9be7ba127ccec829da7cb34b78df4f52f49e9e1bf1932527aba0e2528d4650f4fc8fa08e2fb27e799f67f9d6909667b9f20527b5190f4751f2b))
(b 111
(k 0xb33e4bf45cc7334f74cc6697e479be51c6c23e824487dacd7e9598e256c73ed17474f6469beed)
(b 183
(k 0x425424ab94c73348d07dc765a2851d8d9e24eb7cf7)
(k 0xed1cc92ad2ccdf0a137cee358e246898bb4f93ccdf3951d5f93a4393f651be64a3e99a0e8d8f93b6835311d4a90e4f9be468e25899a0a0a5705236beed334b11668db95075f93b43))))
(b 121
(b 188
(k 0x30a9294a32d30c930cb46d1e64f9ee90bc48f0415496e72830aa4a349cc923cf63890d34d3eed)
(b 200
(k 0x8f5bbb4d50ed8290f799fe6f131414ff3db344159254825d3f2d6a9e6fb)
(b 180
(k 0x1f6d34b4ed1ca648ce4f9be6d17ba2a4eb784fb4cbf1f465a79843b5f6379ca8f)
(k 0x24ee5109518da75a0b575fd19334242c97d9aa768de7999a7292d45d0d4f878afc8f3b52d4247d9ca3f91e7b0612c90e9f978326aefb3956f23e4e09f2fcb2439b413676a323e334f))))
(b 109
(k 0x56b0cd3234829527991a46d867c9cabf23c464c23c946478959b48f78adc27cb227c653084a188971dd03134cd194b16e9da5191ec9)
(k 0x4252e439e4c30a09657e6128c10ed340d3e7093a46bacb123c7088db4d3340d09465866f899cbd1b354c9129619926a9f247d057edd))))
(b 108
(b 100
(k 0xb712776af4913a4e130c5e82f63693bb50d5b9927c9ce818a2bf1dabd8c30b7b6bb45bace56849ced1)
(b 136
(k 0x2ce36853c4285f67098f052442f5b26498ee901ee42f98e95342682979e2cd)
(b 70
(b 127
(k 0x4bc6c36849ceb5d05150fb5068a72a2a4bd3c25d0e25c234c325d52ed3c4927c93a206c325cf1484fb47d0d3e69f2b)
(k 0x4f54578b06a9254768f6256f15f92abd17a4ac8d1bce5335521ce7b4bb1c515670d84cd6e9d25c87a792ab3))
(k 0xd11532b364cd4bd5749c4552b6889763a8a0fb8d95b2b3257a49))))
(b 100
(b 188
(b 117
(k 0xed5bb44c734cf90e55985ba744d769f2bd40c87a66b6a528f8f24f854add3af1)
(k 0x2de3ec730c2b50e99942052272443169af42dd8e6187690eb71f4a10523eb4c315ea7cc90b776986598b32f49f14d034e863adc9f2cc56af50ed1))
(b 111
(k 0xbd23283a1e92a76ed30d5727aa2c6cf913bbdaae7d9a2e73c40294eaf5da7c89d46c871cae7a985ee5e7b15)
(k 0x284c34fab4509864f992b30fa4194274a0e166d14e93e414790f242b7c72a369f4390527da6bd02957d3d8aa3297a4ea2aae3ca0e0fb152753ebf)))
(b 109
(b 88
(k 0x11b5fadcf15bc4f16e9f3a471)
(b 70
(b 111
(k 0x7299c2d66718acf1b30d3f3e446ccea7b442ff3dcbabe11a1b95a3a2576b4554158d3b4f49714e9eed)
(k 0x4bafc8a7098f8912b6d9ca0e55eb6f0678ccc27d7a74bb40975fcf72ea2abeaba9e082bf95b44cd))
(k 0x14c6b104106824fabe97a4e2cebf2354f27e56256d12349f40dd655068afdf648a762a741153a0aaf45466360eedb3e59add)))
(b 115
(k 0x9f8db06a79f2689beb73aca14246693e54b743b56e6f8e28f04167b4f6fa4e2353d26d2723e5627c17e1b8dadcdd23e82f1)
(k 0x63bac8f36412ee530d5a668da6e84140c590418db748f5faa41b28d548e64f81b37c78836bf876c369ed90c47311f99a826f9cec701b0c6367386e898ed39e9ed13681ec36a931d1eb7))))))
(b 126
(b 104
(b 136
(k 0x37cf93ccfb0f7699c26f894be4ff66a122a4c97d84171293a5f938dc741bd054ecfb17e6191b1b708f92fd052349f69894c3d093dcb740cd33ec54be59b41)
(b 121
(b 88
(k 0x4ad3513e54ade8742479a0a929fe849929683ccff3db4edf1d)
(k 0xed20cac9f2c52f57c95a827dc748727697a8296864a1aed958f3394b121e6b4f13e5881dc527b24e9ba1a64a7e823954f3ecf3414c937e3a61))
(k 0x28397282794bd4f5fc9f15ba0a528e9b50911b3eced3563a8f)))
(b 108
(k 0x549843b51a2448d1ca9f30b1c3e51a4f8468fc9d2554110d4fd3ddabd09f709862a4a0a9ef927d9add)
(b 96
(b 109
(k 0x23de65ec7c6f9e4c31c26f9db0517a46cc3414973b5b67da066fa7c4fa0a8d9867f83dbe4719097a46a06cd)
(k 0x6dc24eb07c9eec3669b65d9c2a937ced06d6195a7297ec70772359a4f92e6397e7b94325c551e5dabd))
(k 0x384ad1c25da125faa45058624f095da2a3356edd3b43ee128295a8f8f26696e23ead335f221c9b15f506b68f33414335839e5dabd))))
(b 100
(k 0x2f6ae68acee74555346c2f5ce8d9a27c9973d14f5e9a23b50734636b3aae409973514f689860edc1cccf946d7a4ed675dd972b)
(k 0xdd2f4d11426ea125e9f273ac4ad14f324ff638de8d864a7cc72f48f6ea6aab2545b85b957334bc9bab9ce9e84fadcbd3456595aa6cb))))),
(b 86
(b 112
(b 184
(b 200
k0
(b 132
(k 0x18647a449b3e430f267999b1b05697f9379b244b6a6a1a429d91b9e93d1e91eef)
(k 0x7997e689c29d812e4dc9a0c8f1da9d9e6b79984a882bf25ce13fc6504d689e620add6627ab31dc97194e1234345f67993b0f48f7699a70ade3611b7099b293ccfb04aa3c9a20ced935f)))
(b 174
(b 200
(k 0x268d3630ca20ab7344bf4d93e548a412ed131ec69783860a6f4da360f3b19956681856967632a4ab4bd9241032dc2976897a7c95609b768cad131d032ad7e711058a9e61669732676b1)
(b 196
(b 228
(k 0x54636d1424346f70535cf31da8da0b15)
(k 0x276c940d1b0e3151158da9a64b443cdae610515888230accb788d9c4b3c5a7681a2a6b8c94553346d0335ed6276b151c1a33bafccd21454d7bd8f43b52a389ae8f))
(k 0x3b491324cd385054ed1b076b2503c99663ccb33b6ee47d4cf9)))
(b 108
k0
(b 124
(k 0x2071b059d36ee22e8d936beb74b45de4a04dcddde36c7a7679a528cafc1a2970f5033cd7e714843248d11b5ba6d771945246c7c90677868a6cef4b8a981a3e32afc7692e9d98e7d93e81b24e341)
(b 104
(k 0xa47689a152b7324651483096677abebf232afadcafa36c920846de6bf0a9bfdda819f2c938d04d7)
(b 64
(k 0x12d4f56f4269ed72423892ec1841b064bb0cb787af9325af392cc17f1746cc92dc97c782fd3664aa6ed40ce341)
(k 0x97ddc2ccff8b8c390a06648d12552f14dbbcf5094850335e37394643263e96a1a7e86dc5e127c87e8e29b1faa923e3741)))))))
(b 124
(b 92
(b 117
(k 0xb31f428c52269663d40c46d527119404e368199a88ddc9d0b33687a4da7664c74166fb1433b3b51b8e9333b4f911b1a8cad132646e7)
(b 111
(b 180
(k 0x1577093e6aa3677c14cd0cd46d669fbdc9d93e7ba2e3b4b38d8f93b4ef668832cca1074292747d195f6d1)
(k 0x4bc19b17479a241459c5d113352140eef394644ce2e6481eb451723e363289e9663d43827e3692aaed13edcf23))
(k 0x3ec25ce72363a91897082bb63a8723503195929c84bb84a390e4b8cad1334439a26684b214ca4bc5d0350accab)))
(b 117
(b 72
(k 0x344a91b47303182cc21e877b24bd2a4f941477992fb27e509528fa5f1ba0aad39)
(k 0x3ec97897d5d1b6854547cb2236593bcc98e946919252b2741a2e7224595b82954a061871b414f9284bd0a09548af3112ab88a40a822c97a32b44ed5984aeee290fab5b9d465d))
(b 127
(k 0x2822af111947770a5a3ed429d3e4bab3106599ce2aee719c4be3a95a32b33b53a2cadc9732471)
(k 0x16e9d05dab8e2a2876adcbd2850931cfba0a73050b32a4f946c9b699864b8439568e9ce490a39991a5993e549756ef7))))
(b 104
(b 132
(b 121
(k 0x64bbd0508f79a0a739234750928517485de6f11d4852f7781b646c979a440abc8dde618eaa61e9468891ea2a7a73bed03)
(k 0xca54afc9f03be46bf079b2646d33684ee4699b4cef46d1ebd0ef27b1b244fb2f646276a7add1e819ced9))
(b 162
(b 200
(k 0x948ca36afc3683891a629e44923e3686af43263a34ced324c24751e84b1c5f87cc6cf33eda681a12dd)
(k 0x649842f4b33d3dcdd40c8f39d1b4bc184832cd8e8d97a2485163664b4cd53edba2dcc70c776b251b1951f1d))
(b 92
(k 0x9db64fb9197ab7414ef314c9246549ce195231e566519babf)
(b 72
(k 0xa917abf952bf31403d5f9debda0992ab9e446d526a9928e98a3bd571426a9a664d058e61)
(k 0xde4fb4ce12b44195ac70f36391ab72c4c90b232a0673891bbd3340ce7325f60cab5d0636374c73246506f6eaf4e728e76bf)))))
(b 100
(b 144
(b 121
(k 0x1a2351da619fe6a9749093e43d7e4eda252d5c55e5e7da2afd06f77a067ba2a50a124894a7d9a6d7)
(k 0x1ae59bdc455234bd4f4e5571579da467da128da2b3377afcad3b4d33f42b5ee7e89cc149f1392e9faed3e4a55ba126b8b7cc51549428e7782a127ccec14e469cad61af399ea3297a227ec6d7ed1))
(b 84
(k 0x1ee56b5c959de63adcb1014b44fd95a2aaba46b3)
(b 162
k0
(b 174
(k 0x25e5d59a069caee999babf12445465275661a892d127c2fc7f689425e9669512b4198e819a64e49b48d7a47aaed7)
(k 0x153599747d0415bcb740d7e639a6d7194af859d7c955f91a5e95a509a6284bd34cc730c109c987ac31fca15f94aef23daf23)))))
(b 108
(k 0xfe49378fa38912bf21cf73f495)
(b 120
(b 109
(b 162
(k 0x46ce73cd052b53c4d08db468213e7bc6e567ca0e6123cbd)
(k 0x4388d21273a5ccd1de4ba84f2a288d2fc3bd7e689ce97244c91f65fa8a7ca528291a4fa84c2479744f62a268aa4784db84bd3bc9e87a73b44c99190e95))
(b 115
(k 0x11f69b5c950d16492b4151e5fc446d109164a69428f1b5af23)
(k 0x1feed2ea7ca51c4d725c9b0d36ba0a7eab4256ef504c2244cd739f61da9f4443bd427c8973f5ce615b81faf7849f27f92ae7285113255ad1)))
(k 0x39ca5097c35ce4495222ab3a9e6bb9c5921da2b72f4506fe27aa7dfcc373ace2829e8c5fa4392a0da8ab316610f417ea8a4fa223892add0e76c99a11b69b5cf73f57a8f)))))))
(b 92
(b 124
(b 180
(k 0x192932ac325055693ebd23cf73bcd9334d50a14787cb44ef355ce4d8bf64aec3bce64d926689064785ebbcf925dce8f992af07f24e364d9920bd64bb4cd364e13bcf71e84fb84934bd1eb7)
(b 184
(k 0xa35b97e4d851976d12bcef2849d9361f2d145cf78d87f77adc7a22e134789da523d64d7c192ad2ec7a870d15e95e669421a2ef3e57e649c2e7)
(k 0x3e67a9092ebb1213792eaf414c944476af4509765f8bd284c907cc5eae8dafd7b44c3e62e3fe36bdadc94a2e829928faf87badcaf2fc8da43054445545282c5eef39)))
(b 115
(k 0x13323cc91929191e913bc3bd463c91ea103bd7e649b46ba3c799187a51aac76a76a5892948fd3dcef3e53f2527bcbd050ed3c9473d8a92948449ab8a514d2ba8c9f2852991a3ae7)
(k 0x1761db2303d5589196d1525dce9cbbd7e569c2a307fc8d56d92c4cd314c903fbb477afca52b4af2ec9b5189a4883855f2308dc8c6b1dca11fd7e4b95ea3475ce6490ed1)))
(b 100
(b 132
(b 151
(k 0x212e7036a7dee25e12c335443843abcbd25dce5b8c25083d2955682b1c22a8ba12c33084dbdc7f2864614b174152d3ed4f40d0f455ce26686c8d56bf)
(b 127
(k 0x2fd36c321253cf94253945d0d354ff5d93e8295e6d87bce505445095fb9ca1)
(k 0x61ccc23e46889232ad3b8da0a7db4c295f611b3ee4282a12852acaf1ec9b44da67fa1a6ab9c819569190e40e5a5094a30c4851581a2e87b54a544caf424fb73a0ac7)))
(b 162
(k 0x25797184ab1e66195e3b53346cc326cab5e883a0d0926da33511a4da66869a211f57b4cd12fcc38db2c619963eced4551b4841f74f90a3684a2682b4d7a2ec2f4bb9aa134b204af46da2e7)
(b 104
k0
(b 144
(k 0x7daf4c712f5e976f713b7797a7dafc4457ed117a0b85a7c85fbbcc7249a2af10a5786197af73544eddeaf097554bd98b44a6176d12bcfe2f5af64e0a5d)
(k 0x1ec49065cad337ba2e829a29b3ec6f2bc5d0cb7b97e6ea2f03057b0c499a810afca1918bb2fcaf12596ef)))))
(b 104
(b 132
(b 88
(k 0x53506a7b4c578835e9de4d94a2d88d9fe86c8d6ed93549f061a7a0a849f6799fe1613ed92f32bcbd8b6ef3de46c7)
(k 0x275869f1234f8624287db248346cef489124eaf453d1d1892e4dace13c3d484ff09da5de6909fe4db264681b1c48dde4f84b5de4dd3d0b324fb007e91a4bcd921f697244a1215df2363a3661))
(b 162
(k 0x17e73d3d413fc489924fa6a819f6614243b63a7fa3c274e7a793155d354bc31f31399ee86a13413ca3a2dcc934d1ebd13e09f69c6cc940cc723e82dd0c9769c25ba42cb)
(k 0x1de4fafc3bc9ba0a3ac73244d83dda68d9fe6ca12abd057a779927913664a224b9333bc76b26ae1b250abcf71ee8b94246b4ce132464a0a77894bccf9414efc98185229785d3fabafe82cb)))
(b 108
(k 0x5b97e9b284242e761a225b9da38a12931da73a7c7e9224fa1261888c14d7508244a177b5cfd24ced2fcf773b1c3f97e8493e7687ca0664afd4141622dd)
(b 96
(b 124
(b 162
(k 0x23695e4c6ca568f40c30e6ae7)
(k 0xd15542dd3e5f9065095f4139d3d1de958bf2bcbda093e8284155a3124c41462af505cf570a0b45175d868aec9b284bd5fa0a0d93449734eaee70aa279a6499b2399fe81a3f415791e71))
(b 136
(k 0xa0c44a0bf49b23c71)
(b 88
(k 0x9f2bc7135d111ce2e8f73b5fa94a222ec911ee57b9d05295aebd)
(k 0x499ce311ce389aed106261922769a688af4ef0e7578739faa530c5d35cef6893e628835dc213bd571371117420b414a45d53c9f3defe1a2a52bc9f7e8a54bd676bb9d7a79))))
(k 0xe7081b5da673abced082abce26b94a4faf4b7)))))))⟩,
⟨(b 136
(b 117
(b 104
(k 0xf9040d67417e8fa5d8ca4592ad5285093b4c9)
(b 174
(k 0x50ca451b44093998dca9768fe6dd94d908f9fdf2d50f9848255daa33eda240942579926a94182acc4a894be4d33552644a3e8493e5799a0feed07f7ca127da44bb29505505a2649b33b)
(b 184
(k 0x4ac2652b34ecc934cd50d58abdc254db598adc6c2833b9bc24a1a3b2968bb50d0893dc7f4a43b67684acc52e4a94aa6adb44b2f9)
(k 0x2126d0285031b68a772b0f938c548aa3684a4a649b29494287a1a213292843690294a2e8a92ad1434a97692b274a32521ca128114f92a2aa69b4952c5f335))))
(b 113
(b 127
(k 0x364913ed131ac7f21c969f6b3434f726e3b9e65b9fe8a81b53a8d968a3b662eed13748891acd2a8693a8ea82388851b45d254511c5321b6b34553b4350f09)
(k 0x79966874fc9ac24ab3fc2bdb247cb31bd136d8ab40dab170ab799527f91d48cb307f96a3e9ba1e91b4d0d45daa90a12f7))
(b 111
(b 104
(k 0x11d44bdd1743cc91123f4892cc4b4446f368909e71d479423eb4c3fd2a3ea82d9)
(b 84
(k 0x22e94a668ea46b31eed127cad324db27659b6494a2e87a0611b2cc74fd7b8fd475237cb4c509ee8a9b62366327ca168a0aed)
(b 174
(k 0x59a2ecd40cd944d0f434ed36cff283050b892a5917449194a37693ad1)
(k 0xda409db1b454252f759a1a7f8fe509b679a1e4a4f90598aa42f744d17699b220e8123c59254a176cd51d0b89fc9f7687caccd994a1e1a29dbb62e079dce3a592550d28def23))))
(b 123
(k 0x334fd3ed053449f2ac276fd6999a6da0a87847a0a5590ed37992a6888d9a687414953ccfd7daccad)
(k 0x22a50a129d9c47d0de3e8a22e9eea7a764692a9926e1a28145495133506528dc25b6699f696a1e9d9fa579527b91553c8f4752311150a3b094ac142594768e54847c5523ac963297ca06b3)))))
(b 127
(b 94
(b 113
(b 66
(b 196
(k 0x244f722e88bfcc944cfb3cc1c69a9695373a3a799f6f9)
(k 0xf99aa3a88a821f31d28ce71c4ff6d137769e67fa1a85a222a66991b6422f358aa3a54e46ef1374b9f2ab9ce6da1a91a3a12e852b4db26b0d20e9f09))
(b 176
(k 0x1066ac5c20e4296bdcad25af332425aa3379063f9390a4e73489da9a5f20c6b39d39144da2c7395055356d091fce2f9)
(b 55
(k 0x222fb48425dde7f9ab170a27d9e72d1374b9b679c240366d4ea468ea7229e852347f48cd21fd3920ce2f9)
(k 0x4709d358e2528d2ff144489ee8b9ded52bc898e73fcdb27e3e36e12779074e5411a4db8bd9c4292e468fa1bd3a52836a5cdb0de8d21c7f348a23546338836dc4871145d1450639))))
(b 119
(b 100
(k 0xef092b4849227c92ef7434425228692ee13b4a1)
(b 68
(k 0x10d3fab45f14c631cc4b3b4968be869da84a5c9f294a10491452e5093621b6446a7650a36e113b4c4ee569c258542252f94351acd)
(k 0x1dc2b4fe4890a469945f20c083a786cde3e922469b415a490c9f21bcad2948391a1c12ed57b9b270942246e14742366f8ea5c31a8459a0ec212e9d20e6281)))
(k 0x368ca6491a2887ca0c6b2850243946b3)))
(b 100
(b 117
(b 144
(k 0x2726f53c9220a2c771154a894ccd1b48936a79b48da76508ae6aa9e82a167d0bb22e764d89b1fe3626b174451f4151537a16303374a51b489944ce2e838ed4ed293564681)
(b 174
(k 0x22a248fe8b0949fe569c92a6d2844a586508727d2be8ab26b5a96b1aae65)
(k 0x96c1d226d03560e1485c8a9949d489123e9364a859c1d5153ca11950335021a54391450b25c6f212509f4435179aa4a799f685996be1447d3b4a13560f23)))
(b 113
(b 84
(k 0x42523544d7024be6da77cac7ba129d9da77a2f15)
(b 144
(k 0x9d9a4891dc6f27447d223ba763f9478aa166d1de9da123f9aa7d048ce5ee77a1a6d9fe44a3e6a9da65)
(k 0x4ee1276a44891acc32cc455da15109a447f3693a0e4fa4a9661fced11304e1277a44cb351863f92259841acc7f3b52d32c8c348ee4189ca14da448fa3f848c24b31fd5f55ccb11)))
(b 119
(k 0x42897408fe4395a46916b343484877be5227ea428682bf0977c8c8ba4a488bae74b843c255af704fcb52e94bb4a11214892e06da3ce5294cc7f739525694286842acc873f49728612e1)
(k 0x4fc15cee102164b1346dc27c9de7987f48df67bacc8d966428d64493eed))))
(b 144
(b 113
(k 0xff65d0747515090d5e6ab9a0eb7a96afa3a4908bcee824d62a86d9ca3a2e849ff3942c4de3e86a5a3dcf94250d8ea434f)
(b 119
(k 0x1470634156d5f485151733fd47a0aae4911ba093a48d9c45e2690a0a77890a05ee7fce44963a899da66a174f)
(k 0x48b84ed1fe46c91495397099a869f224a85276917b8b3c6d13267154754f76add174242067220485354ae52a761bc952953b205073fa9e3e51b41cef3554f48afc24b594d4ff41d02b390e4aa9eb3)))
(b 84
(k 0x1fa86a134125b1536c2a5da1b270a4d864f9924d4ed5055b47d4b41d57474c34257649)
(b 174
(b 196
(k 0x17f0930ccd3ecd708d194526ba5a8e8a2b3)
(k 0x58d4d52d1d4ad292535735c9517e3f84eddab750557334283154752bb0aaebf4894d08376d04bf55d1d6192429a912fe0e0a518a74d70a4489c4391224995845d8a490c6837f))
(b 194
(b 109
(k 0xde7f4e90a25065a7896c5d1b9ca0e7ea0495)
(b 119
(k 0x5f8a45107fa7a7465454498a224c833490213e7f244f920d3a29f0d45d154e48355d2e13)
(k 0xe2bb494b70bf3898a4a902ed2bca79769d92e578b3add4f3fd1331529768252bc1c9aaa7aecc907124a728bafdf291)))
(k 0xa53e4af096ce502b32ec315064991a7ea5ac30131c507a0913455434dd41484fda7acea295f1c67291)))))))
(b 133
(b 94
(b 119
(k 0x434f73cd1b44d1753c6da52779da70a1a0ef0d234d3535ee1aa978ba4c20e066ba2a204872c507709762ec87204e18bacc1151a3e92990a1a6d9768b8811a542ff)
(k 0xef0b84accef454ff4ed2108d799aa0dba0c7cef35423556969b650bfc9b8baec93))
(b 88
(b 111
(k 0x731de46a2694926e73551146ced176769427e81ad1b2373bfc0838bc8ce74a9171cc771ad4221ce7205fab3)
(k 0x7784942db04266f4f18db68695e8b91f899ee9d9de6a891b9cab354913b5fe3cd1335d170778b9fa579e6db3bd66bb))
(b 109
(b 184
(k 0x36d76ff3bd1b454bf385093cc4b5e6709527796e214a917ce12352b29)
(k 0x253414ad1d2ec94c542cbf49511506cab4e92a838a240a561c90f7f0f355894a1d1fa092a1fa872ac959aa576706193b357e9574f))
(b 119
(k 0x10da79e69f2748721a8b97655a2279bfc4951718dfa849e690a2a958fd385aa39c4946843924ab47676484f3534e145d653545fcecff9184d61a7e9649d39d1d2ae9e93)
(k 0xff4251114f6d9aa8ba7677b9cd32aca7a1a6a9e6778e6bf1a649a463fc3f90d4f14b49a9ea2c2d47738276e77fa24851f4bb1fd56b7)))))
(b 151
(b 100
(b 117
(k 0x454849427ca2f352cc13b96dcd0d22a84a2e32b0ebe45e0f23109919294551b2da2e4ec952449dc548142e66e7)
(k 0x12542d06f909a9bc851a47d5453f21daa09d93e7291b55f285c5d092dc8b879c340de974ce5a73c55177b840cbeb31239696286a5e125088aa652339cb70b325dcf1728576c3))
(b 109
(b 94
(k 0x12a8d1dc8340d09206c33cc97284d536c8ea2a2469547487c5652c941517095c0daa28ad548d358b992bb)
(k 0x11565d574752b02fe12ab8ea6a8ad3c42535409cf3921c236765f896c3d43496525d82ee9af94b5ee6255d2162f2308eb353b4b50f53dce64a564550f45e6a23b294b543424f72ed4d45e468f))
(k 0x4b93281b0cd536c8f2dcc90c573afcbb)))
(b 88
(k 0xff2eca94145f39ced08ab9df2549fecd17691a7e7ea5a10f2284d1d174870d451418bed5)
(b 70
(k 0x3cc469fe54a0ae13b4cd0cd5797ef90ed5fa2a4a9e610b1b70adc2bee194a5a829f279915959fea7a3ac3059a09468a932255179c90e8e85dbe55f2fd173842eeb694cb646d5)
(k 0x27c5d4e4e7194415c3090e161976328c38493e99))))))),
(b 108
(b 188
(b 149
(k 0x8aafd0d384a13250314f5e93340d0d3258efd12e3d4c720c41a5d339b87faaf3b4cd41585294e60614f7eaaf854e455ed281a37830c9829fe948978ddae86d1)
(b 179
(k 0x1377bbbc3f4f761942d9374537322073730c990fb59d0ca121ece43503081bece1c1d0eae207373d4a1ad88b30ccd38499284873d6d6d1)
(b 184
(k 0x40d873b6bbbc385665497af705fd0c97599c2869424394155d4f1597786f20e6e9fe0c3dd6650e6606d1)
(k 0x12eef1fb0350c2073b7797e7e9c279877c0cff3cc536febd9836b5a3a79833ceb63ed4325ed6b36887fb44ab14f81ab655b0def2d))))
(b 200
(b 125
(b 162
(k 0x8da0684b657b0b2a748b6898e509928689f31cbd2a49d22ea6ed)
(k 0x434db3bc3b5ba8498f0540c0ef0d4aa06f711725ecab8ab28688bca50d46ca1a9831ecb7f48d51426862529bbb46146d0d66606d1))
(b 167
(k 0xc92f4e725c1a343374c776a133b0c97ea3a84bec12b43769f66a9ef1b)
(k 0x18ef33f4ed1e67798e509aa8b9b62ecd13f4d508376a12779aa73cec2fcdf1b9ba7c8b9ee2869bbb45372eccc6da31f1da077779e681ced7e17a95185ee079a8676c7355faab)))
(b 212
(b 179
(k 0x2069d689567bd4490840e737f185a26ea7694b34143c1b46ff05081b65066aa1a90840daad130b5cfd)
(k 0x41503334e1077b35a27b9fa53dae16661133bfc84fd82c246d96681a52ad9924ce0aed1f630877afcf755859c5cef242a1a7ea3a7698a1ad16686aacc1050666afe1f6b3308b2ef31daf23))
(b 208
(b 230
(k 0x1030ef879a27d9e67b8fd3cd3b2ad0f335672d030bbdaeb089da6eb37ba2f2319a879fe77a06e74149d89bb34bd284db73882b1d920fd9bcee06ed)
(b 162
k0
(b 242
(k 0x9b9af4d43c79aa287a2af73b5174fc4ba8690c1468a0a34551334b33bcc930cd547ce73dc39d2f052e86121d569084ba42b332448d6661bbca139daf3b)
(k 0x20b99096b5d3bc1b32829daa9ab71539cab))))
(b 196
(k 0x8da2e2431b829da81dfc02f52f1b2ec16fe48d1b414f711b90a876b6bc553b1f69d9ee40d3106128646fb365ae266ed4fe0b7b)
(b 210
(k 0x46dfa9dc1c1ef2143c68b42ccafe55becf391b0e7eded05076d751b7e9f677894a768da7c46dcf1f689ee17a70cecdd3bcf731cfb828c748cbb2f4d946cc336d053ddaf15)
(k 0xc9984c38b35edeebf93704199aa192f3748726bdced31495a28a83dd068ae4d7b6bc8cf5)))))))
(b 104
(b 96
(b 117
(k 0x17a20bb4f73bd0910977bd4bb3acf311b4acfdcb9ca838ef3ceae6e9d70320a6186f799ca55dd6d3)
(b 115
(k 0x3f54f484d756d574ad5315345dda849f66c8fb90a56a10f795a0e8ea9e1058bd05574aefed3)
(k 0x254a1374f33bca92cc186d36c9ba779c6bb3f4eb079b4e123b4f34147ecac81bec9b14f7eb3542729d6c7)))
(b 84
(b 123
(k 0x212b334cf32eced1262ed8e4a9d6df)
(k 0x41af4c32ccd92ec20dbe619de72841b0db237cd95d86f9db3b3ec3b5fa89a76bb38d8ea11fe499664d96a7287eb7424dda50b1cd93dceb6191b0a237ccca0bb4213ec95914711057ad3))
(b 72
(b 148
(k 0x193094ad1b60c326375747553)
(k 0x40c5e98ed32fe56adaa60d395e0cfd54d21abdfc22cef304d55f9ae699c67e9921fa649f67297f410fd69a5a5fcad8e490e335d762def7594d350d5b3d55341d1d11b6c9826ad5d7e61))
(b 48
(b 117
(k 0x2aec12f4b33b9bcfd374eb31c3d157114ee4aa2c468abc250d54cc2919dacc83b686a9e5cdd7e8d5304bd48cb34a9d683)
(k 0x30e47570dd6192b334c72ccbd0fd8ea9b41419d6d354ce7084b1cb37e99a969ce768fd3ad1a4a84a9a6bd13b22b1c48daeb33b506c9))
(b 99
(k 0x90d3c63862b29a628c751b40d530bd6f9de819da6c9830716b609ba6caa6f5)
(k 0x18e5e9768306ba3abd4693675b4cf518e739064691b3bcc76ba0e7ab243bd2a249fa40dce69b1e95a82a98a9bf40bd3ba0c3610a560e1e5537a9d6bf))))))
(b 110
(b 84
(k 0x41612768f29ba56c930482a12768f2384a92ecd145582db24641a12d70bd7ea0a4d9ae3c88ad3034dfebd365ae82a4a7089609dd5c2e1ca8212dfd82a1)
(b 72
(b 129
(k 0x11d505570d59d922729fa9f17f9c9fb050c1dfe72d717f5e916309e68e98e7085e98f837e9bb2b)
(b 99
(k 0x54d4155c27ea68eaaf7b2362770918445ab88dafea6c108dc56a6abb5c5d841c0cdf38cfd35e372b)
(k 0x2b71565c4eea6b7a573947435d3e35410436831452e5486ba0c9f304e14cc6c4f9ae4c899649523846b27c8535ce54bc240f3cba7d7e5493270aae6087eb6d3955ce156d2eed)))
(b 60
(b 99
(b 210
(k 0x41c4563669a468bcdd572af055bc7697e9da2e59a0ac11f68d9a6d7)
(k 0x8ba6fa13f4d341412f23485033b4d3c9877a5cdf3d4ed13b68c0cd3c1d3c40e567ea0e90a3a22ec14152b13b84bd44ad7ad340d21c1d5c684bf819ea8ea0a106bd6ba0f5b))
(b 93
(k 0x25af33f4366d8c92149330957759c21e6bf38646b31925e8f3609ba70bb4115e6308c7505532f5fad3)
(k 0x11a9f384415664db244183b96c853942a6fb689caabbb4914fafc26d8e5e9222564514f41bf541185093853ed3)))
(k 0x2845f9426893e4c9a6611bca30bd509a6849e4469227682ccf284a7d7e282fd1851d6986eafc2a50642926b31a52e41))))
(b 100
(b 132
(b 176
(k 0x1df2d4ba423bcf740cbfb5ce55b12d5da8690a0609a7912d4ba06a69426da423959d3c106f737cfb5ea065d8510e56753)
(k 0x46c3c9424197620c97015672354ce71314ecfb5e98659aae0d37be0e56fd))
(k 0x11f416f683ade91a72e7072b9cb355d077e873c1440d7e61d3cbb2f7538a87eaa4a1097599de86942bf2f65669a742ead683a460e782af4b31056498715a7adeab8c9284c33ac2cd8e5ebf65687))
(b 96
(b 109
(b 188
(k 0x3f43f60650877d0cf540d7e7b99b1b4744dd7e50a3a7ba06ed0c33cdb2779ee1fed721c7725d033ada32d0ff5d9c2729d6d3)
(b 132
(k 0x5eea61b4756722a9d8ef4565a72a7e92d3c212d1828c1d0d218da7672846ed7971de72e0e2b39)
(b 125
(k 0x414728506071b45d2d689a6424d382a843f64a68a3675a0adb)
(k 0x1e6812ec5dc6cfb17ae51b6c31538d90261a76ad85fd05154e4f3370dba7a2ab391ba08f272c7c13940a36aba2ebf4b85066eeda991b344bd3948db6e864e51b908a12f5a705))))
(b 113
(k 0xc33b436e1296903769f6284d138e369f34ca09b6a9c7c282db769a665d398d9decd0ed639ee6997e9d89cbb5a277cac8489cbdd2b53cdb6185ebfda6d7)
(k 0x19a82b84d91e46320c9f34c2ca1212f1b14d090414fc0d8611b40d9ad138d057690354dce3ada6bf1414e5ce6d84569a5622ee50874fbb52b3ec46d3e2988db9642cd22e719aed32fd42bd)))
(b 118
(b 99
(k 0x166ccce54f54c59a729191e8eaa64d505030d75d9327123659aa65939c6c9ca4f9da4a9de9489bbb60a639c2092832f5a287)
(k 0x2c92e37ced3850e619ce4c8e246aa4d71b6478aba2e7ba2a82b6d0e7a8822c92a12a972349948c4b52a6da0dae0d54b8b22673948c8276a557eb3))
(k 0x484f23b92e6991d0d439035509064a9e44986a4198566d712e2368aa7d76309d6699ae5489586cc9106d71856671)))))))⟩⟩⟩,
⟨⟨⟨(b 189
(b 131
(b 137
(k 0x9cbe49928d01236a91224aa72b31229ca0ea79569f)
(b 157
(k 0x59c5d515b5252ec9f4cd630f98aa774f125afadf07)
(k 0xb3514ef3657527ce109521db25fa06d10d97c966419de4f9c27fcec57dc281aa21c34740d0b3fd22106ac952e13653f2907cc54bb28566689c25197e142b33850d3fd3f17)))
(b 81
(b 127
(k 0x22f373bd552850d136379112fc9727ca14a459e2a95a9e9b1bcec4e5f234a9e65a341bf298ba1a8599a849de7fc049c9429ba3694a82a3a9f27)
(k 0x8bb6425284aa5be509665fbe4e10d71cd3b45db23f9527f93e76b0c1bcbf54966409b25089db652945ce16184cb7cb327d9aef))
(b 141
(b 71
(k 0xa6c33dcd14ecb39469cba4df5142a5e668a26779436f113afafeb7a822537f5160e46ace6d94299)
(k 0x166db11a489074ca569c9462cca144994a9142549a2619174a64e122d19d96c429225084fa14a137da2265092cd8651))
(b 136
(k 0x12954b7ccd3fcbf12948abea790266a56db)
(b 151
(k 0x9de84b30a16c97e5991a264b32fca1488996699406348966f76187727ca96fa1e243294ed9a13e7d1fc955f9426f)
(k 0x252768dec3334f92fc256cea2a9edb15f1cc7f34946252a34254f4e4de4ecb6d1))))))
(b 79
(b 137
(b 171
(k 0x5fc4cef344d912a689c26aca51b4244a922388b212471166575727220acea79295554f4e6b26eafe4aa133b)
(k 0x206958d90a989a294a42b7424485065fbbc2a5c281a42f31262b277445291c5063791b164712157e73be48d9f2a4a6689a4a8f9c28797f4ae22385092ce42db0bf838ab819b613b99afc831c5f2d5))
(b 187
(b 141
(k 0x7148d845946ca0a1e939cf1f4cd090896a9665f95aab15f91a4e9caef0b16d6190a54856bceb217f2cc953b998b74ed0b4ac86b0e1e5950d5055349dcb71)
(k 0x59a1e92a3edb30cd13544a94268c0cef07c8de41accad425b6819a250bb41bcd587a4a8d9a27c92b24c8351dda25f0f495cabf))
(b 127
(b 197
(k 0xbb40ce12fc5b9f26a92e096951a50670841bb4de38d640df074a8d2254834254711)
(k 0x424223419baca709f2838b8b64e190d150d49d031c246cf976a1692a074d2366c90237892b0cd570840994a13e5db57))
(k 0x70c3d0924af947cef41c28e7cc6ca1769b28684dccd092edde40cef435aa1bc8372cec40daa779ca56879a4c952442a89283205b2d7))))
(b 200
(b 177
(b 143
(k 0x14244adc1653e509125b9b2e142447cab4f9428493244a0c47da25b95a4a565344a12354f669aa03150965b204e1293)
(b 125
(k 0xa176a4c0df6576a9e86b44b3234ff2527fa8ea79264264e46966db)
(k 0x1dac32ecd55bc30e8e43d4927ccb425b64b9fe8f8db434951c5aa913642dcff70a127b9da3fcb3425b60e13798cb720c9349da212255b84d125cbb156d9164385562ca7dab1b)))
(b 187
(k 0xe13b44361e83a8e9140c70a8e83aca43d4781c6c4de1270a0e818c3b848d58d7749e1acd1fe76884b2d63938499224f90684b861ae5)
(k 0xe588c6d1f3550928692865a9a93c6dda1477098c9353e1281a3ed123eb7886bcd2f455094dd1f48a4a25f0d3459a1ab032fd775947093e46c3636f7)))
(b 68
(b 91
(b 125
(k 0xa7c367690b44db0dba7bdca1246272acc35114debebbca457dca80a46cb9b650aee1756dc24e72869f17)
(b 137
(k 0xdb2562a86adca915948bcc5bb85092362bf23125674e51353c94c3522d1)
(k 0x4255adb11727dda56b44c3284919ee4f9520acc6c4131a44ed6895ae117718abe509ce93893a778142d9724646344f9424db2869ed9)))
(b 81
(k 0x4da44e53bc4a522469ca22aa4cd3643350a72986a389b234d18d942214c333652731ca6199a6f9c219a85434df42d1b689429f)
(k 0x12299234a110916d226d9424f90d4e52345d2966ba4df10a0e7a3b0d2210ad14f831b45175095246b8446dc239dbe769ca234956c86da1d0b39ca14f837d524f53cef4e4868ee709e650a7d22b7)))
(b 211
(b 57
(b 187
(b 216
(k 0x19d30c76a67112b4a1424d1ac6a6cdc43f26cec9c152e12ba1227ce1618c3769430d10303)
(k 0x29b2b0f95c656999be66a4e3850990d5d5924e166df90a06a3a576713753742998425cb21c7a0693d8c566169d99aa3ac687a0f53))
(k 0x21f4d3e5093bc899de7c9ca3bc9f4dcec3be4a44ddaa69f28fa06d1040a0c776ca1281b5c4ed213b9aa47d214969e65877be4b332d0719661d7e56f716e849b6869aa6c843656f92cddedf))
(b 35
(b 137
(k 0x14d48506f93850316ee72cc4a5f281a26769debf2528da42db0f34f9de949c24a9a30d)
(b 97
(k 0x435cad93341bb116da1aed26e869b6f71de869e6688d14a515395da50afc1cb0d949fe89a3e879eee117e288b703)
(b 105
(k 0xcb3a4832246f2dc9335c729863e9f2449e6379a329)
(k 0x61a5cdb1c2599da5f86da5ca1224a912abf2de666307bc95b686a0621b295156139cf7708853ccf9394ef5f9cc6ca06709da7784cdb2c3334893b4bf2a476a067c862b394877acced335ee83))))
(b 187
(b 216
(k 0x19aa12fcb7133398b7318bf6fa4c285c25ba247097e40a065b9429f061b861ead1323892a20946126cd2dca9284c3248aa83)
(k 0x12bd0d8c4e6169db0e7299ad0d4d2715a389424dd214197e4fa1a48e4f67))
(b 157
(k 0x2373b30cdb3547ca1261a42689ab4f)
(b 137
(k 0x68a0cdb3bc391124190ea93343e6727793e8499a8513b7c9e68693e6da1293)
(k 0x106c3535b25db5ced384cd2fc44ee26ba3e8799a284f93b57e56a13450f36c8739073927ca1688892849520c935fa133b))))))
(b 233
(b 131
(k 0x7bb0ccb224bf36444dc27b8e13dd29869de9f027ccd3e4a87fa7c912d92944accf9)
(b 171
(k 0x2dbbce14244d92261b441ee91619363b841a45a24695a991ee6595a5b9a22157e730cd779b6689b25b9767085f9bd4f729ae9f14f7ba5284aaea9)
(b 163
(k 0x838195a5bd7ce1089bb5a34d048a8da2e72a468a2edb)
(k 0x89b849f364f70e1899f2779ee1cb093b5033dcf915259bbcef471b2779b66b95228c9f2a4ef0e165a066c9de7768cdc5f9d232986548b617eed3bcbbbe51740d210b33bb0d066e89dbbcc33956f29))))
(b 187
(k 0x1371b75337d034345a511a3a0e86a075f12272d3430dee81891425be20dda9b0ef329173dd6e84a062d901334e52cd062fd033dcb36adc46fa2e37dda92a1357)
(b 177
(k 0x484c336cd939442506729b7471de729b2a116672bfc53eba729da66a030d1666c9962b2b3285de7f9cad5)
(k 0x1253b6266bd1444dc286a9a535da669434853743612d140c44d666ca124ae1adf2624266ea19b67f86193e84c8e1a21b0932e42f7))))))))),
(b 111
(b 151
(b 137
(k 0x24edb2fcf920cd7048c6b27afa0e6b9f29581a4922bd7c531cc319a966a1)
(k 0x1f72346cbf2ecc30d121566739865d90644d1c3dcba5989dba57ef9123274ba43b2e809ce9aa4e17ec32cca1958e12fcbb45cf70955fa2e70b0c20d0a4aacebf0b))
(b 142
(b 202
(k 0x176ed2ccd33069a9da83a2280a3669a0c768fe5dafc22ef95997e5d9a67f9e672895c4d2746ddaa113b9aa0eada36fd)
(b 194
(k 0xf940cd33dcdf3b4e532441841924c94397e58cc95bcdf56c20dda8f9f27bddc532b0261ee81b54df39433a36d54653265672bb45204e37bb4c334c41b94920ff2b404d3224c93fca12cce51cd7c69)
(k 0x3e4d358d5f53cfd14dad84351f76e5dfa8dadf2b4443eda68888753dda7cc9d01)))
(b 127
(b 97
(k 0x6fc0d424b4143717cc93fc6f3cc872ec2edbe82b9c0a49645862b305f499e637902508b559d2f49d154ae362b241924811bdfeed)
(b 79
(k 0x266f9535f69da1a829c28fa061b8bebf206df3dc850898097e819eebb0c60624b17c3741976819be0ee89274a117c24a0eb6ed018a7502459065890ab3)
(b 187
(k 0x38503404a13e42b2f37cafc31a0a5f8b6b3)
(k 0x768520c931ac20ab32ed0a4a97e498df2150113b5d9bef92842cd278d88324e76a288395902ed2dd6c40d764495a70903285be7d9ee1b441a14fb37d6739))))
(b 136
(b 149
(k 0x257054ec6d5b454a0a958a6449ef4904b8d9be7b9e64ae0a7fa7c4193e5d88dafd0d6f9ee7f)
(k 0x13edf414db2ed17354bf0f76a89aca5e68288dbf5beb30df8aa567b9fa64be44d676a79d22ea2293a3654d3b8a84316d1f215053e656d3))
(k 0x854a5154bd4f4d49f2b4ed)))))
(b 117
(b 146
(b 127
(b 168
(k 0x3b4fb07f7d9da9b9deb31ded5123c9a8ab5a2a26eed3bcff3b)
(b 188
(k 0x8fa7d3956d291398aab64f8ed94a1a508a4ef07d99d668686e799de9d)
(b 208
(k 0x4b613234c5051229dc550d)
(k 0x13eafc6d0556c913ed6b5dd6f55d450f3599f273a2b3911b9aaae1298d9f69dd7e468aa164eccc4a4efa9aae54c2ce524ee123dced3ecff5f91a8a23737444fb3e4e74567347))))
(k 0x236919f6aba8a83a9e9da56dd30d0d3cd0514fc4a068b94f4ae1a87881ced4f09dd7d871541d2b54e66ef))
(b 97
(b 127
(b 202
(k 0x64a448125d66619da50a025894420e0e4b8ee508be859d6310eda79f68da5685a1279a3e509d629)
(b 188
(k 0x8898676907931dafd1da779266e90735)
(b 216
(k 0xaba4a9d9d6b7a372706f24c921a902108a215c55144492050753109a7c2c2449320caa1a9022044b2450b324e5288298fa6f24c833949335)
(k 0x972c5070d48104c5529e2032f09dacc56a610577d3d0193a4683975350490a54d41c350c472c7ea61cb774e56f55e6a4b9d711))))
(k 0x37b6caf9da9b942869e64993ae3414c90fb6a895a2aed434bb3ecd56db7427462af86a222b330cd314bac277274b51b4d6be9593749d2b4d44985547f3554cde1a9d641d7e660e6c32847d20e1aef))
(b 62
(b 151
(k 0x80c9c9d39d2b)
(k 0xd507228ad542d272445224d3aeb3f495a0a1055996ceda2a12c19fadd00fed559a0273c94352c63e9c9570a52748d2f60d094e44aa524492e48a724ed4d2b88829254a12248125ce71269d2c60ad1))
(b 69
(b 167
(k 0x9dad96d093dc092fbad8fb3e437126727393942c9b4551184b444064ecba56ef)
(k 0x79b449b2a4f9394515da709f27287c9e6911e664cec456b69cc6c4e68a849c6fb192e568c44f73bc1f62d9f224d6c4d427393f5a275a9220d5f41c9371861c2d2d3e5df2b))
(k 0x153068c064e739d6979fb5f079a053a449266e96273d1456d3a7ccac4ace399a1ab19caa295aa9807345c9d7c314add61bc9b1941c8de891449d13b4a9ca4da0c435c27d9e672a45a311)))))
(b 119
(b 151
(b 141
(k 0x82cad2945d53)
(b 113
(k 0x25e2e8513f0d3e421b5f535ee41e2ee9284c9)
(k 0x12b51d5342c0526f2f9ee9f08a90b3548c53d538aa1ae94bd050be79ad658cadee973243a612a6a0a2d9176893e42884a2e6f589171478ab5d514152b14f84a56e996acca1)))
(b 127
(b 141
(k 0x3f94c3a4b19c9fa50a1a82a5c631d23fab4a1a528b9ee86a444b90a59a228aa1693a0b09)
(k 0x3a4bb45c853fc1af2d215f2b34149f3946b07f2cc536a8d635d5a94a1225d3f0307f4b9225684b5aaa9b5d4509773abee99c9214351b5150521612f724c25dd23590a4592650874a5d3eed))
(k 0x8b9c339414db4ac9f0af93c8527da62af0f215c281a564ac9f4255b7e85164a56b850982bac3b65669885499ee6b842b4d1725cad27d0d285aae3)))
(b 113
(b 127
(b 146
(k 0x36c7c9ee739da534ecfb4247d9221ce7720e76690db9b95a47d234ad217c89dc261a7f2764f96753d6b516126aaa61ff179c8ed3ecf3356b72d)
(b 132
(k 0x7c9224b93e36cb41fe06739391fc537c95a86b5422f397c8da73a121f3033ed1b434f73cc9ac2527968f946cfb43511425273fa0cc9)
(b 97
(k 0x24edb325033ed0d3543b92e86a066f08197d0d29897214574344f968d29d)
(b 83
(b 81
(k 0x124ef1b44ba06779ee7694d090af925227da228d9a453cdaa29039cb220a5114ad07719ee28af3446132d)
(k 0x1fcef324e74b5451032fa3ea2858d15f2223033e65ad53f43f5c60b6f925c5f969ce6d9de9d))
(k 0x1be06d53ec7da129da5a54e068305f3f6b684840cfed51b50988974798a63e50d12bada1a9c9c72d4e95f4443fdf67ca8e9b9e69ca1286cb506649acef)))))
(b 151
(k 0x11703496d426da7cc91ac0a142cd5bf2b07ca6a538b9b6e9)
(b 142
(k 0x215528332441e8a24a8fa275f0fba2c450a7c84fe17394d51b26af9445aed527c9d)
(k 0x22e8527ca906dc5c6d326923f4fe4eab65161222637b849d4fbac34cf37e94284a1a6da2e889fe6a9ee748379fadb2847f3253edd))))
(b 146
k0
(b 123
(b 109
(k 0x11f2eb44ef38cfd4ac3f5166b04f439122e92b0508745a7c6e9c64fa8a0b6e13e4f3394ed2446f3bda205b43a84b11dc5f82842636dd22d2b7ea14455de509a28492ad7)
(k 0x44421242b84df48a723fb449725676b8cd335cef077a450527dc276ac4ad))
(b 97
(k 0x12cb3021bb506428ee37c0c91404429063792658b84245661dc5f24c8376a56db4344d6b628906149d62e862a1)
(k 0xa107593cdf50850c24e3768fe8317470936444ed214df50a241aca1968ba42a44d70fb41a0a6d94243a567e9532247f2e843cb4a1224d61f28336ca16b92d17c16c721888683424fd1fd0ab3))))))))⟩,
⟨(b 108
(b 162
(k 0x5ec18e49424b32f746c19e2b394668d5d871daab8c21054bd650fb3aee6ed054f)
(b 127
(b 92
(k 0x4ec1748741d9d5357cb3af6d704182ce5773d476a362731b4ee0a7d87dc8cb339dae3e46f2750338497374f566d5cd187a1ce8368c59d06cd2ea0a1caed416f6bbabf41)
(b 190
(k 0x2cea799b235dc5653e829c27d825e465d2759b5729d5f)
(k 0x51d5d0106d3953c95a72a7a04871649189f06c21166aea090e24357bd884ce47148dae55c715054f28e57990816390646831d025d1054258e41b5d414b8de14fc9aae95b1c3b9bc4120d3e61)))
(b 132
(k 0x20e46a7985393c4a31aa3c567143879f6909b679c8c694aa9ebd0839ca0295abeb3a9e5da42849394eb641094b94650d5c84d3d2b54d5f779766c84ee46a79841fe4678d5d2b415e6c7)
(b 167
(k 0x212ef30cc9354e128c4a897d3d39284957794e51acc709866692add1f684853d579325ccd97a42307395ed5f3752abd1e2ad94159c206ba7da7690d5cc214f43aad414065ec7)
(b 177
(k 0x2f4225861ca832fd7aab31c8512f639ba8492a8d96676850d44956a8aa92aef424ed12f50726e55ea7cb39ba4f9660f9769ca955e98ecd)
(k 0x20cc25d4f92f55abe668773350304929aacf54a8d912abdaf4ef31ca34ac3bdaa7991a819da3c5233b5014e5ca9f9d94ebf))))))
(b 102
(b 118
(k 0x15f1c556eb6bd412ceab886c05675bc3b50f4f3848bc8f272f)
(b 119
(k 0x10f2a457dde66906829aee3384425aeb3a72d94aca311b20abe9690676a8e79a6291a7653e0aa096f56e56d13f427cb22093a43841a7c3124cb34ad56eb)
(b 117
(b 104
(k 0x364dd3ac7106c20cd94f9ba49)
(k 0xf553d773ac41672b39d671105a79d69ca743759a8f9fa7591b555230ef87a372d325414053e2ccdd82d7c272d13be3609d9cb44d97c9a6719d67e9da3e4f34140ed6ec6c8ad14eeb72b))
(b 113
(k 0x14d374eb335574ece33f43546f4f9235063e4184eb44fd669046aa6ec999a50a02778208a2b32853f5f0ed6e9fa7c9de20dc6106f925d03325213f50d68cac6c9e6509de64aac38daa419b6d7)
(k 0x82a14ab1097791241895906a7a75a2509facd)))))
(b 104
(b 96
(b 115
(k 0xaba82791be6ba2e9d9769792a080c14966191643671be90a5e1ad2f8297e719fb4f)
(k 0xeedf2cc2853e2af0313cf534d5272936bf1e612c0906ccd1c5425d9fa4d9cac70dd769a6779667584535db2c3))
(b 84
(b 123
(k 0x1f6c72f42ccc722b5d2f4a4849c24f9421de63e4e5e3752b05)
(k 0xbd31c9f3648d24ce50a7bf4eb6183ba7c9b24d8e2b2fd4857ad33041db17619c2829be45cdf34cfb1ec833657a096fd1bd3b11471638bd0c78c97afd35d76a1))
(b 72
(k 0x5e9dc4bc931dd7a6a9c277829a84bf639c660924136498b58e719666084da0cbb1bc639768d8df574bd7e610aba56c75091a3275326d4340c8d5f926eb)
(b 48
(k 0x59c14c7126639bafd39c5e9fa75976599524493613ec70ab915be7eaf4ef3acb36486397b232ed2b12b67435ae831b23f57a5493e5987eaf4b3649ce2cebd2ccd96b9828d)
(k 0x2f49331c509fa638c4d90a163966610c77e9364a83ba54f534d0635c9540cf50bd4a91e23d8e2548f7386228863bf5ae255ea775f86cbd4bd38ceb3f51d106d74686998ed712a63bd5424d)))))
(b 100
(b 132
(k 0x79b1c8492a818ee6d9e67eafc8734c3bd42649a661906494fb68a566d9fab31099190e7da72b797e1075753dfa1f67904d29a0d2abd)
(b 96
(k 0xef30cbd214e317e5ec7c142ef3cd7e599b66f9a6638fd1bd3b3ed7a9f18e5e9fa25f6f55d7eafc145d97e688b32f5fb2b)
(k 0x31cbf1dc6f34c3f506269863267957cd31dc5d5f92ee74ac649be29e9ba84c94f9c61e60a7e8bd3ac6197afd38e5687)))
(b 96
(b 113
(b 132
(k 0xdb6ca3cdf31cd3434c33440bd78a12450dd3c3ed7a61a1a365997992b39)
(k 0x3f446e9a9da4a71c7d3914268a766997a524d9465fb2b45c17b0d76a366c8afc5dde9589bbb5a220875b7d173f5b69f10a7ca2e3ba1a50a765e9a6779c6cd))
(b 109
(b 125
(k 0x2424537ceb4ed17414bd34cf938c6da427cbf5290777c9f669a06769b6729c6242c71dcd382a84207678d97a45d21424fb40c9f256f55080da85393aceed1)
(b 132
(k 0x4257adf40cfb34c29e4584a3695a7690bbc30e3684b94619b281a4a1ddf6419b6d1)
(k 0x17e7ecacd11044953730d41255395fa3e7910f394ed5f83cdcabf3b58607995d0261afda29f1e6b397a509fa9298630ca12f69e3b91e1095f9424ad5e7305)))
(b 115
(k 0x952424aa13053cce3087a0a9e95bf420ac76197e6f9a61da874f88dd651707dce6ae95a0321084c84361888d86cfd169c67723690b4d9aa1)
(k 0x12b39c3660676bf50534c68a9a4a9e6979fa7592b345094152f254eb9283f65653424d3618212d13bd9ab79f6afaf695d5e720453881479254530dd42a9e9792a79901759653ebf))))
(b 118
(b 99
(k 0x4933c1f6974ab5c3b9c55340cf5404e70d1a080b96c83919267a96417b0535f325d80b96567124dd0d52a1f676c5ce51670538529979d687)
(k 0x6ba1cdb2fc3850e4d8d721d054b9331ac35daa3c9c2973d4ed21d2ab302cb3cf5104874aaa4e7))
(k 0xeb2841cae3415867397643aa4d7066a5ced1652121d425d8e53eced4fa3ebd))))))),
(b 144
(b 127
(b 80
(k 0x1f31d124a315f9483d64d83a58caa9c8d131095f4ca77a0a21243a8a261bccd2fd093665339)
(b 68
(k 0x3786341244f95151d52d3b47c4263e90866c953b8ed3c9d93b4d51f5054f3b5b27c8a157d1550612a9876be4e127cd994c8c276ff6c837c6cc3494cd485c212246b35f339)
(b 84
(k 0x3b5352ecf7424d941d4b031d1d094ec4dc7c93415151d1532e8a2212af245419d91b23)
(b 72
(k 0x18a249724c852440ca9111682b7a3aab8a24911725cd95790a5da4a8d89922676899173bcff44d2339)
(k 0x4542ecde1c8ba579394553548994c50fe9c84eee6abc25354a49f41c1bdc25fce546529227d11451)))))
(b 141
(k 0x2470d2dca945420ca136dfe86a26515396193e66a13172fc429865784ece648b0caf054abdfefb424cd43cde046c6dff4155a3f2914196a42aba8aa791b4b52145ca99ca3f05)
(b 135
(k 0xed4254546d1f43cfb2bd212ec43cd946837a3c8159a3e84a2690c5c45d1d3e51f456129094305)
(b 133
(k 0xbb455de5b9fe53d454d51590bdca10a1899860faef30d2e49877d154130d568fc5c0b632a85568aa125ba3f29)
(b 125
(k 0x4550927c8f3b41428f5992323d357ba3e1bc732a4811f483142548e641d641a5532194be40ef214951d4dd1b515ee2347d2728aa6a6f9492eef)
(k 0x21abb02867297244e24d94640afcb72cc5097e549665b976ed))))))
(b 184
(b 187
(b 210
(k 0x12d264c321ced45c3b4d21321a84ae13b50e629bc709e6439da6196432aac769666d9ee9694a7dbe47b886da4f746d0f709f70b)
(b 226
(k 0xa6a1ab2d2d711a155dc3074dd430fb99c7470a3a2bb3551d4349470c2e9a30cdb1fced244992ad0d99d7d41)
(k 0x45d32558b22ae1a5751bd38d29bd7cf95056762c2670d4b521159c5c24fbd0886b85093cda761c3862e968ff470faab42ebf4b)))
(b 157
(b 200
(k 0x5f32a493e874248f3151d)
(k 0x61c351d3e53127cff354a697e2972b4d461a124798a4394e1a8d94f8ee0413e43c374262a3a4c861c6cff2a4f32dcd5af9a47fa423650923e1a5f8afc34c54769aa5109618f323cd1a69672d))
(b 177
(k 0x206fe8494a34d7c506aeb7a379959c365fe849f6769b6d3d2cf947436dfe7ca72768ff46cb33eced6cd4c284952c9023491e166db424c3434d506f408b23491effaf850b64db3548f4252d1a50f83)
(b 127
(b 207
(k 0xb6bb52d4cce127cc32847f9da8fb65390afe85464093e06970d7d322c870d953b4398a4ecc50a59dd1d21050a94d240d3cff09)
(k 0x6ca1c4514495195411b283a86969f6909e68e9f23e54746ca14de133b))
(k 0x9f5bbb4d5)))))
(b 194
(b 177
(b 200
(k 0x384b730d0d314a1334d136c46d3e47bb4599b66c99a619a2ff08db0cc709)
(b 196
(k 0x3451b2441a6e212b1ec3012b8502b3109098d23fd1b40cd51b2efaf8db38a64345425d9866a9b65f966f9)
(k 0x8754c3bd0f674ed1b069cb932bf91f5f01321f2ebf91f770ef3b5460ab24b84ed0918995f090bf24bbf2e6e824a1ca52ccbf284713b6ff07)))
(b 187
(k 0x17f95b2eb3a368193e99a1251e8447dfe99a8f414e5570f98aa56a0a0655e3cb9b1ec3859a047121efe55c1c96a12768b330cb2488ed4ecf716676a1b330db969c309378e141d575f)
(b 157
(k 0x10d4b51f13e8f91e92a13410928d9da329f25991e2ccb2264e22ff0323d0f2b0bf81884d1e9abbaa60c3a4b54d118fb9abeb3bbd4f96a4315)
(k 0x32bb4b3354a12acef254212ef50877be4ed3f902599573b24a7f870a85678d9e61df3b2fdf28f92547d1312e8fb65da2bf331f34d41d1b5048708792d5c4b55e79a6e50a3686cee12d1))))
(b 104
(k 0x4a4bf59d4f29e6188f0f9a7bdca14a51b485aa7d9e63cd091e71b30db31d3b445d09087b391f1b579da16312a1c716c85b2647d6180de8f7b86f1c53e3fa532d17f388fa47c6dab41)
(b 94
(b 180
(k 0xd93dd3f344f336d053ec3de8a9cade82ae679a831b1863ed4f689e629f054a54555db70905dbdd396a98694aae4e54555d4f6888f5dd453bd3946d1755d9af9)
(b 196
(k 0x4b4693e529090b6ca1495a27c846e1237b6cd53bc833068aac6f98bddc3bcff8ba7e45d2984a0622eef1177fb853b425038dd7c799f670a06668485a38358d134ee121778f335f271)
(b 200
(k 0xd317bba5a2e84cbf8fa1b6ad20cbb248d28741c344629fa5296a7647965849aa71)
(k 0xa694296dbd2953cafaa6438e294c547ca8a22af946ed6b3a0eaf84565ac30b5c55aa86be52146dee1da870877bbbc9f3643e4623e492529c5a32b))))
(b 200
(k 0x6f9692437ace6ec6c8f06898c929491e59a76ed0c33772e9d91f09)
(k 0x346123e5096ec757f28c8f42d6754d150292e872288b5ca4ef1a8ed479660184a096bbd86f74a4ad36d1b38436e52ed364932b)))))))⟩⟩,
⟨⟨(b 92
(b 184
(b 179
(b 117
(k 0x559db26308ba7f4645b9063b8f4b9059bb47f2ae7a0855baccab9483ecfe429347d1cd4259)
(k 0x27c972342bdc26a9a241b143b5a2949f607a6daccd5344f98b8cb27ced244837badc70a76768ed424cd494fb688b30f4731a41b25b2cae62ea1))
(b 193
(k 0x769c2870b37bb148f052b45963f9f2439220e19e906f73e4ed364db59adc1f2b7165a24d8ee629aa3e566bf)
(k 0x8b9c2c525cd521c51cff43ca64bb6c3cdb27b8c57697604dafa84ed474c547850c5ce12fc2f4f37b9fe76adc76b15674d)))
(b 124
(k 0x5fa063d23ce125c4ee3647850bfd1b3e4ef8bd7c09b1b34441515055b90545d421de7d4942ce7b1b40d7f770f98b9a27d9c2829ee468599df4325d7e2cd3f5349b23c6867aa5a8aaf89ab5c6d6f1d)
(b 104
(k 0x17e3e8f51d16440c3db7ace3c8978e96647aae45)
(b 84
(k 0x384bb284ed13d2851d8d9f2b72a416e6a8bfc54356dc5ce155cc20489ac54aab3)
(b 194
(k 0xc51845913938a84b30b255081ce4b71e91e7d07f5f96e8d88ba2a5ba6ddaaba0e40d3911b3cddd571648f509392e45ba2aafa0e4b98b1755cf74a48f165664d)
(k 0x11b4251740c8f41d1d025d1f1b1c4c54867283a06a108f8e882a3c1ed1f179cacc2c91a1665940cf95f809b833e5671d0b2ed4556e4759323c4e6067105ba5a453e5098ea06ab9654261))))))
(b 112
(b 104
(k 0x9a5047922e91b655757ced5090611b79d05235f96441082a5ced5091a569c425dc231d42388ef26d7e65)
(b 184
(k 0x2cc4fa664d85bb84f342465599642861a798ca6d8a69c2799da6da84973dccd2c9f28f28c41)
(b 194
(k 0xe2a12cc2930c611e4148bf5354fbb8e22c8b7284af3e4912cccd47934a314a2cd364692e768768e4c3518e2212b34541353d1ea099441)
(k 0xb30a49b485031c54f164614084bacc9b2bc91038c5d1b9c8b2a13e51f6f))))
(b 84
(b 127
(b 144
(b 62
(k 0x1197693e8da0a50922b70a3708dea39ee3849f4b9f2af13b91a2a9ea0aa287cced05ab91f2bd471bc7b30cbb41450bfe82ad)
(k 0x15a109e46128c3d4755722a2455215f154d9020dead194a91ee909c294a26afab9241952e3c91a309264f94271))
(b 151
(k 0x12e5bb64bb424f7)
(k 0xc527ca312249a8ead0652494215e50cec7930ca93142bcf262c24bb411c2548a327d6e1b2af1c5421c45d1344b0923383d505192ea448130d5b1b0f730c09341abc251f48d1b569da629429b)))
(b 157
(b 72
(k 0x2a58ec50ab25c8f70abcd914139c8f57952ad)
(b 62
(k 0x435c2af314a924cbb3b4d528c46d3e5992e28c9f4cd0d739f276adc415ce9191e8484c5ce47abdb25498e46d867c9daad)
(k 0x55a34ad08d28c9f5156e11b73b84f31f55a628d4619521ce86b84d531d5e5193e26ccb46c9113eed20c708de4bb9cf95b86723c46c9b414548355ca0a8aabb9d5a49)))
(b 107
(b 72
(k 0x4249aad31cd540c1123d5095a47b6421241d052b515573c9523384a2a93f39d1ee1)
(b 62
(k 0x70bfd0940d050e163a0a848e12cc50b65234fd5731e2f5d08ba85b263a127997681873ca50936d034b5c28522eaba06849770d08938612639b2ad)
(k 0x7da1248cb3709f24b89f2ccbb31e8a352b455e127d9aa819864b84bb9cad6c81360b0914182a528695ae740dc249)))
(k 0x2b4b7a29541da7b5b976778b31650b6d88db85aa5d02168ab32a5c27d98e779aa1c3451092ddb65998e6a9753f05))))
(b 104
(b 72
(b 117
(k 0xc345134115df570955f1f43d194235de1087a73c743cd42869b25e85fce17bc6d036a8628ca5da347d28484a3623649185354b48a3ea5c32a45df41)
(k 0x11b6a8fa65a7c248a10838ba3e8195284b868265a3aaf0e17391b2f4d53bd0323421a9f3863663a12769de5eb1682f7))
(k 0x1c215e5fa5cb21e95a14a0e08d77afc4d26c913b4ad2f58a4923c23cad708f61ee569251a6283cd36709ce4928d7e509947d))
(b 88
(b 107
(b 144
(k 0x4d0d45092e5698e15a532dcc720d1d16497b5974509b68a9b27b92e8e9c45098a058509154f474b71a92e2128ba8497314cb45)
(k 0xf9b5a3aa13dc45d433516650c8c1b25d7b86cdad453cd093ed055096ecb))
(k 0x1247398a5d0ef5d9c415ae7709da5e936529426a8e263c1432c7b5692e4f8fa2cd236282e93ea2adc9328ca53bc9b25dce2b4f932ce2f7))
(k 0x18536659f54512b2ea8a9a8c291994578924b83faecbf0d4ca168244495f91a65a2902b585bb849f284db1c23eabc3e8ca77afc4291a2094f2b4a12368a3e92e12e929f53b1fd05abb44bae7)))))),
(b 159
(b 127
(b 102
(b 214
(k 0x24aec9d20451114c5041ac4f7619f610a8118cc320ccd2457e6f87bac4851c53b274cd5d8e410a9d5f976389626680d9150675)
(k 0x20cef5fe9e1ef47265514ed239c9b3830b1204d642ade6697f20ccd3a98b6b))
(b 108
(k 0x750a591a86108eb5f4cd395dc819ee99a9a24681d7d4d4e54f7ddec29e7f8197a14b039c9b299e0d270a1bbe4699932bb8833a9b36b276a899a10352b352d32493928f713b96c0c75324f55da0b5b)
(k 0x17a5998aa12bcbb041c0cc91d5aea31035f97a7d862bed25335662ded75d9be17f033dcc52f4af18adf14d59aeeb69d)))
(b 197
(b 214
(k 0x335666ea742f5ae43a8cd91c65f99a519b2a70937b9b26697a6eac42cda65d8b3669626c9ba99)
(b 222
(k 0xe359c8cbd334dd36429d666297a5da644cd66629865f9ba66992166f72fdde4cdb2ab)
(b 234
(k 0x5f9de6ca0a7b8a4a72b36bd7c3dd666f992898df6c9ff674cc59a66779922ccc16fa0a1d4d92ad4f4f)
(k 0x14f918ab624cd1c4c1274c5afa3b8b43533264869e2d0a3a93a4650cbb48cdf34cc51de649be62a66be99a737b))))
(b 157
(k 0x9bb5493435394b53f11d99a6e96a9b55094acd9a6a9b25f84b5aa855d9be6097b1521ab8a72bbaf61df234e48faf849ca523354bdb58599c4a92fcb14b6b6c5)
(b 137
(k 0x1b260a9cc9274a3053b0492bbe9a4993a6caec57877a522b284cd5993ac5)
(k 0x1032f4166af7da06628a1ab6a74e56757db2698adb157f290c36c82ce4a93629922b6d94fd33052ccda74d3bd76e30c948555354a72fcc57da4a999a705)))))
(b 154
(b 108
(k 0x4856677c15a140cf735c99a5a252fb3dcefa19ea192fb9099357d995ed3929e9dd6d7759e06d1)
(b 96
(k 0x2ee42d114f77b7cf7394c3082c857a61b4c3be86729a296a065d9eebf)
(k 0x1055e9c417a87c9a06bb97668e0cf70c96850eaf92d284836ba8c8f2fc5f94290a5a5da067b881b5435606831c4bf285aeab)))
(b 129
(b 94
(k 0x26e9193b96a9a8eded7f4850515f37f26bfa4275e0c3ad0f3ecc571a766fa06252c57b8a6b160b6b1c6534f740cc39d9ea8e864bfcdf277059082428371bfcd537d8b5b)
(b 104
(k 0x4ed27485033dd294147ba0a93d3c40e52898a6cb4c97f9ca4fe0b5f25a72a427d8c7819924fe0b6b24263a066c95e538ff484a1395c65f894a5ac5385ee828c73dcb338cbd366775b)
(k 0x415eeb32fcc3374bb1fe82872242ff3a90ebd3ac1765e9f49acc9d63aa8c3557638cf76195e5fa0a62a46a7)))
(b 184
(b 222
(b 120
(k 0x539aad137ce32f50f38468986f70e150d628184c90ab32ae9aaf84edbf215097eef)
(k 0xf759a1cbf07bc0dae5faacd111581a5a649c250a427fa1a20650964b335da2a71214cdf686859985ee72890b8d3b3dd0d455deb1))
(b 216
(b 165
(k 0x156d729ca1264356767095e9fa6e96a1af737c64d624197ed09aebfa52162391644d265666299214b374fd2920542d1)
(k 0x132fb3fcd118af70fb6892938dde6f9ef4307da9da21a2b37b9c66fcb4779ee6fb26bd9570d))
(b 234
(b 157
(k 0xb1314b36aab2a195e9fc0c559de689ae9c94e5fcdc2c5a29d97a6297e6f9c32d0c5a79570d)
(k 0x70859a42b129d2d81aca9cace7da862c4284b32949f589325dc0e9a86b440a32acb3adc0daa64a1a72b5c18ac7344ef50a86df))
(b 246
(k 0x18b4d1437b942439c66f94f673bc3bdc67b9fe25a590f7598a1485654b606b1315a35b)
(k 0x4ed0d0c54de06b8acb8b29d211de162a53149929ca1a69923bce12fc1633b6894e5dc0c5398af79b9373dce19686baaca72067d9bea1384779a25dac6435b)))))
(b 189
(b 104
(k 0x7fa0d0d2f4e3284af2fc18ac729df7052b681b64cd149a6ad6ad97ee1081cece16a98a6c97a86a66f7)
(b 109
(b 214
(k 0x485c6fb09d9fa266fa06d1364908a7485032c5a2649c2ff1aa6f9c24ed4f05115265aa12e613149929da2f7)
(k 0xa6e0ccc8ff24253c150335f0693d9cf7105709fe327053fd32819ef5f1ee6aa266fa4209d9fb44d5484e182dbc29cd5485f670a063fdee6f93f4ce0b6b))
(k 0x1b2a7058a95a25f9b30343468c14e30d158a664d8346b6d5539c262bdcc9)))
(k 0x43cff0cd86a4aef06898aef86bdc162d131497284bf325df03))))))⟩,
⟨(b 104
(b 183
(b 83
k0
(b 72
(k 0x3dcebc7c756f59c639f67e99a699c29495e7b94f2b)
(k 0xadcacdf3dc59be445dfe7bc6d091de92a9aada7625ad737d0756d4d7d84b5ded73dca73e4969f241b7e561ee832c4eb1bf072846c97a599731d8d96c3ed427e96333)))
(b 180
(b 83
k0
(b 149
(k 0x7e91a70963893241faff6397a6e9b2d33d45c9baa7)
(b 72
(k 0x84afcd33dcd73853b4bca71ca7f9de14ebf7c869ae636eb)
(b 61
(k 0x66e52898b98d95e7f91b64d0ca13e43e64af50f96c99a64a267fa9c94a56928c92cdca5e98680820b74b32dab92f636d3)
(k 0xff929f2d33dcef384c31ee70c6d0114129df6649be709863be024b4f7364bf3854341e3773)))))
(b 177
(k 0x77e0cf505e9df31b792d8dc1c77962aca66729ea7f97e1869f3650953863b94c3184f93fc7ca66949ca7fbf5a629eef3dd07564ed62d0501)
(b 179
(k 0x62abf833f5570c934cf73fcbd536b217f335666e0f761ccd3b96d05430bd7c9ee1ee92be4ed3ee9a70862b5d5537cfb3bced3ace15965a17f6baeceb384b5bf6872b1da6f9c21dec55f9465399307)
(k 0xaca6f4115f6994e62883abe96b4dfe709437292d314fb5653750d5f39592342c550ca73f55f7cc7cef047c04a75bd5fc182edeaf92aa6f9c32d5965625b2b839fb13)))))
(b 164
(b 180
(k 0x43d3d473fd772c43be127c9fe729c28d982479be344d7384a134d726129c1feb3589a6439824793a53877e94a755c899de53e4c8fa1289dde9f2f)
(k 0xa776cdcbf3845cd335fd0cdf4e45fd8acb94ed4b0eb79be2c333a7b4f2d6842fcdb9ba9a709ff1f3e43be66699c27c84cefea3a7262ab38396a871b046eff893d5624e96b62c5d5f))
(b 154
(b 108
(k 0x12145c13f1748706ef59c9b91b2ccf53143d4c54fbbe2e1f659b448d9de64b5c8390ce55757c1a2f91a32d8d99277a260a52cda2fb0bb59b651f396432b)
(b 120
(k 0x15298b65252cc549a2599865ebdc11759a5672a097eef0f7909425f8acc6e82b3a26afa3ea7bcced)
(b 96
(k 0x6d9424aaf414542699b6bb0a24a9d6bf2364f83e5777f95a12729e675a9ea0acc429860f350b7c83345766394137d332851b30d7e186db2fc46d7ed145d665d)
(k 0x651047eb1e50cac8355ceb57c46d655dcd347e82aba9e89a867aa2e909aeb9))))
(b 84
(b 149
(k 0x7eaf4c93144fac468a9c504bb6d8a7b6c83538a0c5d1b41d42c1)
(b 179
(k 0x364c52cc9d28cb12bcc91fa4e9424a98abd06f9ae5613b5123c70a853e6baec1b71da09c220f41b786db7ca135f06c10b12ce3e539465089e3c8ef424fb2ece14f8db284e1609aed1)
(b 169
(k 0x68d04db41c5e9467929c6397a619e6649d609798c1c989e74f30da29f1064b94215f3116cd12ecc36d9c2c1)
(k 0x5ccef1c4d14ad3311f27d2e8e8e2f335c7b9c2484f75cc285fe7b9c279b465ac31765986bbfd213dd17998e2d30a7bfa821f71f4952130c599b2539be609ee99caf2e6badef9))))
(b 64
(b 108
(b 214
(k 0x68c95df2d1865f99b1b47c495a298c2492846d06cd68a6684be4315066e98e64a867a972ed)
(k 0x384f92849f8db450931c7c8fe8d9c272a924f91b84acc8b842b44c335d179687dc75177c892b46121a2e135cbf27e36ef))
(b 112
(k 0x474c33b44da866b8e27a9da32afc166d7779be729c20e564acce130e121c51d76a5c3fd525298679ab6d300ea3b1b34dae2436f2c8caa1)
(k 0xeb0ef0eacced0b3419c20b2b3424ed5f95246c71165423298ac1)))
(k 0x41121508fd2fd096195e709ee6f98e090b5e577f3f5669d3b48e84b5af2bbf91f7eac4b9035d777f959faa7)))))),
⟨(b 115
(b 129
(b 155
(k 0x2855b06f43d3b9fb253346c8311e9691a419423c82db249b23446a3e9a4ecbc9313396a3633942a3)
(k 0x9489dc25154bd3382915565554ed4d1f5374263641491334c326e42f70fa64a668496690912f928429f053e53184992325429589cb9d1d28642fb))
(b 161
(b 183
(k 0x46c50a468ebbcb153c53df29c850cee468db245153949a7e7f9468fa22e7)
(k 0x4bc8c25dce649671d46d53064acc97b2a56798a6a9cb40eeb3689b67c9ce4bd0c25ad191a6673a0a8e89dbfcb339eaf11))
(b 169
(k 0xb34b90666b442b60a4887766986f723cc718ef31269092e59b6439cb357a1e4891d484978db6c3b9b650a4247491a7298b452f1151c8923ea8d2eef)
(b 157
(k 0x2368d266b2a1a46d5a63994739f28d95a9b9dc569f2619de66d0c2451b68986599e69711b9989739d224686f6395b21)
(k 0x7d7fa34a1325134151f3cc0ad88b25e66d94331ddf0f46cf9166485430c92cd233b4c5f24f98e99a1ecd136999266884ae2248d3495acc88b9c2773956c6dfed9)))))
(b 121
(b 155
(k 0x8791e50a8e5197255d353313784a9a88a0cb121250a42ef09155a9a9a9365793e549425c96221eb12e4fb4748eaaca92bd1f88b2406958b0e2a2c2b12bd3f4551f2e6226995703)
(b 151
(b 93
(k 0x9daac50b9c8aa5e50cb4d1137085469dc2414d025890e32956489194b52b48cbab3)
(b 99
(k 0x2b33bb29dd7754d0f4b52b4740df994d55f21)
(k 0x25eb34540deb341a1257c5c1472d2a51b212ac0fa84986b12cc839c857b9d35425374fd710af73a6a84d1e2a55c0c4b53b1bd667da1e81890c8d56c9)))
(b 165
(k 0x618fa5895659b544b65673962548a7b566a9fc8406161ac4b30deaf6ac5509)
(k 0x1214142acfac92b425b2959b44d91a625ad1415662b5ce47bdc3247d9689c9b3111dcf79793b5082365a50acd3320c9b25ae768850b9c9b3251f2ae42ff))))
(b 112
(b 127
(k 0x6c9bcfb1f6a11dc25af33dd36ad272c90770b8da2049a248ba3888d85339174245664d99a4d888528dd5346c9b08db64f99cc457732a0c2ccca146651dc911c5de3499297)
(b 133
(k 0x1032bcff46c972cc83083599fe909f6db3bc214c377a3657c548195e3293e6d8ee4b897c6d1547d4f4255af3136528b69092e45d092cd3b3ecdea1)
(k 0x206424b34bce5232844e566db3cc2ce46c92b54f059a1303485de7f9210b34191a64a9f1547cff48d097c92e869b6cd)))
(b 109
(b 129
k0
(b 127
(k 0x20d43234db2b4a1324185067ca12518f24ec442759a37883425f2829927708ca0e2e6da12139a3a9ecd425f248d9265081194834b58697106649234acc9969426d9ce87)
(k 0xa3a5dee3b906ef45cff06f45e2ad936c8d92e7b89dc0d1d4b5df0911b43db67b884b6c4b62b0377851dee94c55553fd09285f2cd13948d2a50832cb62a97a3ac9)))
(k 0x121a7a1ae726c48486819f237a5a8492eef20c0f2ad889de58b24a3354d32ac069299529b7b855a0c9b0778d8833fe064bac4a52bdb210d3ba2ed9424cd1376ca2e849a266a5c425530377992c3))))),
(b 109
(b 123
(k 0xfb42672558628ea6a91bbc4889135cd54d4d1414657786f24dc675a541bd9a26aef0c5c6759564f9a271)
(b 125
(b 96
(k 0x1b67724c47642969866d9bc6daec1ac9ba9e8d1ce5a5688d6d8378ae5d8e6ff2344f1dc3e4ee2ba228d8dd06d1)
(b 81
(k 0x82a84db1cc553e4bb214b130c25a95468de3b90a5da0aef02784d0a24253415071b8a111d2a2a83b86c31284e23e5212841c9dd234d562d1)
(k 0x9508ebe4de0ee8d19485968b39bdb6ef284394e2909b6778a293)))
(b 119
(b 108
(k 0x28a145b0a4530d5489dc8d2541b50a74956289171449e3192a83)
(b 96
(k 0x9f46b44ef06d46a72292731d3ac77a1288818c24ad45c1b6b89e5593e829d65f21275b6c14cef848de709761e66d1e64f1dd05689d683)
(k 0x228628317cad234771062914ce13ac6a8b63563a6b835cded52f9b60a41913c2b8a2828b68189e8527c45d099cb5ceb41a0441a0a2f8526da221025f234ad36dae95)))
(b 131
(k 0x38906a084d35514ab1459c9d24f8b6a49566c817ebe811c5c72d10b4293e80a5a8da22f5)
(k 0x7baa4d937c852846f942ef123504ba6fb6c2068111cff3cc5719d3a5890a103409e66b1755342c7fba418a1506d1)))))
(b 119
(b 127
(b 81
(k 0x20ecd35c9b0cd298c68287ab65aa813a4769b209e210c47f24c779d82f9b51a9d1764b9da28477669c2b1)
(b 108
(k 0x5db54e1)
(b 96
(k 0x2354d27cad07f56a126c8be5d8d7214cd4b8798cc6f4fcb41d3094895a12f034fa160b38dc973ba44364a64ba34a924cad669770d)
(k 0x117534951444b95a708de4f99a3848d25c5f28cb493091748d73a5024a9260ef349c3350634ba4d0b1459b0d024d9a6327cd2a1))))
(b 142
(k 0x514bb27cd93bca11cc434ab46cf34a495398a135ccd2544f0bb24862ab3adfe83041a1a50b352a4b9a633545474d21c8a293)
(b 133
(k 0x22e8527c4a506ab3342350670942978d2a79cc4a5e68ba7611a9d5d92a50879a6c4514c9f2eca125506ff0638699a20cab0a49536c6994870a74958b9421f49523463285ae93)
(k 0x275fe9f385053bcf7))))
(b 91
k0
(b 113
(b 127
(b 146
(k 0x48b553922a505234d5111cf39329a46f0f9bfa561f33b9c9da84a2671062365094369e95a229d)
(b 96
(k 0x47c9e409ac23e4f359b64bd155342c06e2bbfd064892e21a968dc3146b343cd1a4b8be6da1a9f1030c4db25d9a106374085f20cdb4b49e85)
(b 81
(k 0x55cb114509071ab9625d2052b42c9688e2b8a2be5117f91179a1a6a9ac26f5f1c962a9a8a8506e4890a188aecd)
(k 0x2be692146f47d2b27d110817c8b1234ad13c4b5b26b8f886a353e09e6b2b48925c99c0e22d5))))
(k 0x3cd173bea69dbac10a46c5d4526ca98fa767b89b3bcdb2854f3988d45c853bc9b4eca17fb6413d062ac9f445aa66992027d04e28eb563e23a852ad113bc3599a42827b555683275fee3))
(k 0x7c9433b3a5fe46b64c90a2a7dc2849ee7d9da3188e6c9424492e13f4f284f925c630374d942369dd0654b44d5)))))⟩⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker3 : ((((ClosedState 279 (0x400000000400040100100000000000004000000000000000000, 0x40000000000000000000000000000400004c1084000044100400000000000000000000) ∧
ClosedState 279 (0x400040100110000040000004000000000000000000, 0x40000000000000000000000000000000000c0004400004000400000000000000000000)) ∧
(ClosedState 279 (0x400040100100000000000400000000000000000000, 0x40000000000000000404040404040004040c0004000004000000000000000000000000) ∧
ClosedState 279 (0x400040100100000040000004000000000000000000, 0x40000000000000000000000000000000000d0014400014400400000000000000000000))) ∧
((ClosedState 279 (0x400044100100000000400000000000000000000000, 0x40000000000000000000000000000000000c1004000044000404000000000000000000) ∧
ClosedState 279 (0x400040500100000100000004000000000000000000, 0x40000000000000000000000000000000000c0004000044000400000000000000000000)) ∧
(ClosedState 279 (0x4000000400000000400040100100000000000400000000000000000000, 0x40000000000000000040040000040000040c0004004004004000000000000000000000) ∧
ClosedState 279 (0x440040100100000000004000000000000000000000, 0x40000000000000000000000000000000040c0004004104000404000000000000000000)))) ∧
(((ClosedState 279 (0x400040110100000040000004000000000000000000, 0x40000000000000000000000000000000000c0014400014000400000000000000000000) ∧
ClosedState 279 (0x400040100100400040000004000000000000000000, 0x40000000000000000004040000000000000c0004000004000400000000000000000000)) ∧
(ClosedState 279 (0x400400040100100000000000400000000000000000000, 0x40000000000000000004040400040000040c0004004004004004004000000000000000) ∧
ClosedState 279 (0x4000000440040100100000040000000000000000000000000, 0x40000000000000000000000000000000040c0004004004004404000000000000000000))) ∧
((ClosedState 279 (0x400000000400040100180000000000004000000000000000000, 0x40000000000000000000000000000400004c1004000044100400000000000000000000) ∧
ClosedState 279 (0x10000004400040100100000000000400000000000000000000, 0x40000000000000000004041000000000040c0004000004000000000000000000000000)) ∧
(ClosedState 279 (0x40000400040100100000000004400000000000000000000, 0x40000000000000000004040000040000040c0004004004000000000000000000000000) ∧
ClosedState 279 (0x100000400440100100000000000400000000000000000000, 0x40000000000000000404040404040000040c0004000004000000000000000000000000))))) :=
⟨⟨⟨⟨(b 117
(b 72
(b 118
(b 80
k0
(b 104
(b 93
(k 0x3cc3ecc2249e675b54cd2a4ed06f468b633942ef)
(k 0x652a41e83bc9d1b3549211175b94d5419de7aa7c1caa1308365497a890208de050b48d9de3ba56328a4c20291041137a7c7f15720816652a4921068933cd51fc368d))
(k 0x1b6599bc3bcf3354925ea7c47194933d41eadb1dc8d7098e7c97aad2167c8de5e9de6392ea1)))
(b 110
(b 136
(k 0x166e12f4d51daa1)
(b 88
(k 0x36cf135447dc27992ec713c37a124e89e9f88abd084a6c9f386724b84fced1125e3ab3)
(k 0x2ac971547f085458aa18af4798bd12d95bcd0924a7cb303f4b8fe1deab26c7f215665895a11170b94d52cd3e4894261)))
(b 104
(k 0x89105a0a7d2f1e63cc49385525e872a14ef3ccbd44b2c3d33c3cd0a7799e448970a14ba567288a669124adea889a68b549aa3f84bbbc324852ca2cd5225664d984eb)
(k 0x1a6b30974f8508c4454787a8b2ec449e2b1184e9))))
(b 42
(b 100
(k 0xe54252b4ccbb53ceb09b1491e3faaaaba9e8497675ddc1e6911491e0886e4b845af50931d425d8bd75d7c84ac5071221b69120ce139582e7)
(k 0x7a96e9b2ec5e976678bd73a84285ce639367a9f26d97aad0bd1ad3e468e1569e6759a64b96e45942b52a4166789b51630ac481))
(b 52
(b 108
(k 0xed224c7384a3424bd05eaae5e51899a5c9b444913e4a32b5128b)
(b 110
(b 60
(k 0x7f50aac9731c3b4f24ba3a933ac3b9a65ba124b879799d69f)
(k 0x27c1325ce71821b8963087331cbd11d60a343bcc73fa5c8b5583b526488a4306c6e72254665075a7e82126891948d1b2adaf9164b842a7cdd26cbd234c1559ce41))
(b 100
(k 0x24c8b53d35445575bd39212149175f163769c2e7)
(b 80
k0
(b 104
(b 126
(k 0x1cc61136449e642942c719282a9e7ca56dd41c8e93626ca142a0e20906468779952ec1)
(b 66
(k 0x42942bd1428ea3c610139cd4223aa1214ad478f64185ec44ad1fcef468d5624f93cc853b52ec1)
(k 0xc92a4a1214509dc285526c98ed30f347d2f5497ab718e1cb2f28512649e60a199cbcf354a5c2850a0a177cccf32152e7091ac1072c44a9355063552e3d86f4691f3c52f364dd11d63912569851641)))
(k 0x1265b90939c853b51b444ad3d542709949f))))))
(b 110
(b 148
(k 0x25c5e9269d214591044eb42afa7a0bd7dcb6a6bba3a24a977c83953b015be2333)
(k 0x9f2ac1e50a5d9266e9c29d2b4e72c43ce720be9f2b49344459982a13c9621119ca4c7f2252b2c49d518a409f2ca84ad2ad113c91e166f3284e13bcc72128f3753a58dfc20d564891e519265694261))
(k 0x127093849733c0f2a19983b91a9f25ced208b647850a3d251dcca1ea4fb0477982973748d0ca8f67aace914f4ad5f14a8c599ba3bcb37595a5ea74b1)))))
(b 137
(b 118
(b 111
(k 0x11b4fb9c65474931e4276bb3edce78a027ca8c41164811524b95a464f14d4f940511475e60db8c93eed405113e4695d895bb511475c287)
(b 105
(k 0x70a1c49be5211943de425d842a1c9946c7f2cc8f709d6db10e449265daf44989336cca888de8e86a12946526db4750e41c8f4759ef3)
(b 93
(k 0x1571d2a4873cc0d51e4f9520ef2d46d5676b3cf9046e430554b9c5180b6d57992687265524799a3bccf194811847924c4116566db)
(k 0x1aa64759465a97a49911424eb20cbb224ed094a452b83a7ee154a1c20e9959846984f3385095484ad2687484148ca8d3349b08dbbdc2908a6799dd56cf))))
(b 110
(b 62
(b 188
(k 0x992cca108eb756e6d9925e9331b1ee20c7923c41164875e9c230b4cad143419b65baee508db57499284ad90bc45fd52599baf9)
(b 224
(k 0x13913a4ca0e6ea722923c2769f7f4448398411b50ccebeeb)
(b 242
(k 0x1435d4b493a3e84a767385760a7751d0f4ee434f0d93c9bb0708d9ba9d925561e8eb4784bbbc8f374c31d)
(k 0x24e90a8e83a1e98a9f5d26683a3a30ace5693275a9efb05bb763ab3a0ebfa72759f33b0fba79d610993d3c6d942ebae8d95693387))))
(b 52
(b 84
(k 0x5ba3cd90a15591ebd1e473a7e3989e36dd676aa49594273a8cad)
(k 0x12134ced424eb0b74991a3c93f2b17a678838f4e4193117596e6d8825699f5f11175861ca18d9f6dd3ad565691f1d0849f6c9639b2142932dd7ae7))
(b 42
(k 0x4cb24a323443a84ad08f63841a8ca15e9ba6c9ac411ce4798e789ba30adc28dce9f)
(k 0x13ad331cb325ca32645b992324b727de6912ad050eb3b8c2c391e519324f88f28c9d27ceb266c6449c256bec4493e479664b93a5193216e79274b32646128eaf1b))))
(b 94
(b 115
(k 0x20ca123c6f2ec20ead799766d9ce848a31a5426515a359063b9b64683b9bcbb3cc0a69a9c94321444ba9d)
(b 113
(k 0x6f2046a14a14ab27c5d050cade67c92689888bd5aa779b6650de1e6a124cef2151336cba9d)
(k 0x709249d0cd175422f9b61de79a349d1073093a7736cd50a63c92e2897741c973091e09742c85097a8d59eb3)))
(b 126
(k 0x3c8b620a932eacc8527ca12b43088da4ca1126bb335ba569124f8f323442bbc9b1f27789325de68d91e5d355663748f2dca11843265a79a12829258eab)
(k 0xa15ea1c7d90eb71bd1b0c97d9c24192e0ca8d164870b243a857a142a928cc75baac9d)))))
(b 157
(b 72
(b 109
(b 94
(b 196
(k 0x2c5f256b343ccbb4857a4db4c97354e1)
(k 0x414db4851b3e4f334cd51de1bd973cccd6d97612b6992f7f5e9aa31252dd23c36e0e6999acd83bd2f9754cd33d68236e56242db3bce134cd53e51bab8f925cd32b6db3563a61))
(b 118
(k 0xef030bbd2e4391ee1334f92f42448f1bd0edb)
(k 0x3d49755c1fcef4993e54aad392428f0c4dd0cb4b8548ce14b2d3a569628b21c6a8415969721dc24e843b2db65e88ec144760a90ced350976aa4254bec4857a79cac0c28b6595f47c6da6b5)))
(b 118
(k 0x639526a93e6d91e5eb3c1debba099e6d952499ce6c98e5ea5c13247af48d6c9c26399a0938491e633cd213d5b6ad)
(b 110
(k 0x6e7c91a2b49f6d92e5db2c25c9f46cdd69b54ef09b799aac72566da127c9fe799de8d976385aaa9099224ff69890b4de26d9e6bd)
(k 0x26d2127412ea94caac8d11e11279a4247ab44895637952d325d32bd3542f4a92b4ab25c47d7a7fb4cd527cf54caec225ba8493e5d8909fe78a72995e9c2639aab1))))
(b 87
(b 94
(b 108
(k 0xc30f14b4c346cdf2f3d47f9eabb2528d9fe6ab8446cd95e9863098e2cddf21)
(b 96
(k 0x619bcb50bd429de4f986bb16634cbd3fcf93bd76549b6639865d)
(b 42
(k 0x46ca91c21de32c74f53093e2891e5eacce70d33d59e73aecb5)
(k 0x2ecab12930abebb83bf2e618eacc20e615998e5e8a4485ce493d48d96a559c26398641d1d3845d599ea7380925ec755683b4d773d4cf39d7665))))
(b 110
(k 0x59b6c5e91b2cccf2748f25de656952d331cef3542adaa76847aac9d6995a58aec23da6608fb7382ad66f339cef355960b795b74c112b79ace36e1)
(k 0x2eaec5b9de459862145d3b48b599b25eaac1c285599da4f97a24916b10655685ba6ce12cc6d9ce6198e8dab50e0f38da42829fe54b84f92f4ef35556c1)))
(b 97
(b 111
(k 0x9da1cb1112b532ca322c9d08db9d6a5d9226a966e110ea1a9a839464ea362763af3)
(b 135
(k 0x70ab4b3274b12d4126cf5990a5895261896a66fb2450b5ec24d50b34393af3)
(k 0x18eb10bd2edde0bb96a36cf6aa5c9d3cc3cdb244952849865999aad08da15de0b38db3daa56936e103bb5532639e6659460f14ea64f32cc8928d7a0de44af4a926d6ad3)))
(b 108
(k 0x1529125c8926cbd28cd50db599b25e98e4b9766a8c3708c33bcdb364e12ec29af64299)
(b 96
(k 0x67b0c933fcdb2d4b71865b966f30e1549866996ebb)
(b 111
(k 0x47a249325c9b14123d0e569264d9ce23c973b4939dad408512778f25985d799c273aac9d8e173a1695966a3)
(b 105
(k 0x73b8582db26cd333428c99949fec32ecf91b661bcc23d9e55946bd)
(k 0x184ab2a4bd2ecc12d4558bd33ca936d3245a0c9b06da8ccf3856a6098e6a936619768701dd86e1559e6699b65e976182bd31c614ecbb3cd6a6a94697))))))))
(b 167
(b 97
(b 141
(b 118
(k 0x46d32e56696aad2a4b3088a8682958828e9ea3bd2739d1b4baaca32dc2dd5d3d8e2568569752b46d0a87)
(k 0x2368299127419325693aab21ccb32411e9b67acc3759e76a027396643ac4a32dc9398e9da3ea09fe6e9de599d616ecb7d9293fc93404eb0e2468ee5b92694b2cef7293f9582cce220b2cef37636b5))
(b 148
(k 0xe2a163aac6a85a8d49d1c5b6b330ccd064a2d563890e6193a6799a18309335b6ad)
(b 155
(k 0xa3264b5274a12dc609865b97aed095c3d1f4ed5a29a872756e12d92c7050af53265876a2c6f559465b93343c43e4e99cec975a902d3)
(b 169
(k 0x5dd1150af4ad534b131c2caa12f4c96398666bbc305424a51746d5928511534b35684baacb32c592e50c963b4c659164c99e649865193a22c22a7577444c128c875e962db)
(b 99
(b 129
(k 0x6e9241bce25596a4eaf4a30ed97a76c7)
(b 149
(k 0xab96b1cc32dcb301c66ecd559666d96ec12d44de26a9a9a8da760979dd553346e2e8ea5a2aaab28c992c622bd)
(k 0x1ed7a6aa1eb30266772d2dddec73247898263a5a64825d56c12dcb52c5aa1113daf5336dbec4999e4c9b66e98e459624e9f6cd)))
(k 0x1aac712e56af4c130c72adc58b242dd825599239562698bd33cb30e538966669aaad2746097a58b6c2cd3a5598ed32dcdf2f))))))
(b 94
(b 109
(k 0x1380a28a749705c1b1dc31194197679863a0c7448fd621bd3a213d47099e479ea485625e9e63c8d4449a66da325e9de0ca833ecc7484f534d42106bd7981cac71b91eb51ddc271)
(k 0x1127165ad4c3054b859a6a98650b041945376a869092e2427f9c4e713c9d1131f69af45a9423246f484bd284a9184e27a93a1c2533bc9748562c7))
(b 118
(k 0x36ccd25cb731c59952639863347155b84599b6669f6619e66388d9fccb2d4439ce8f2a4c77097aad)
(b 110
(b 121
(k 0x47a24cb072acd1e2a8926e9fe49a2280b842b59688a5aeb)
(k 0x1db5d5bb7434d120ad5ba4cc91caa926dc2cb3ec1ec893892e0b744cedda4190a75af4ef0276bd37b4de672912509d60de3c8ca49b2c8f3bdc2b3))
(k 0x8f38916b31e63896e679de7599670834d96713b4ad59986ab0ef309525e95a384ed63912b1)))))
(b 143
(b 148
(k 0x23aab16471274cf)
(b 141
(k 0x8f96ecb0ff5a8eea09964996ec7284a33bc50556c1)
(k 0x162c72dc1dd624b96ebd34c2acc75692e1bc83354cf589a6619965196f2f09d364ad30d325a8930bc533d4cf2dd8251a842b5291dcb1639b6619428d82658e772b5430a19fa628da5d7b09)))
(b 151
(k 0xe75898675b1c18ec15597a61a8509384284e12159e6d97a61acc3891a4e8826d9ce142c1274eb4389ab3cb1424e72f4f14baec09150a1d82b7)
(b 163
(k 0xb12dc0dec130d1b5096ed93accd13540566999cea085db9df6618a0cbceb2d5432de36db2366799a6391b6196e5ab4c29b0f509aa5b966404e77d86daecd526cb12de36e1)
(b 135
(k 0xa12f446d825e932bb32c2dd82282c146c39af5422c4873a4cf2dd76ed0c1245da7da16669aae13ac17a5db050e889a606799accb52ed598d96309)
(k 0xaaa2670bb4bb3ecc74a41cf3b4c4fb2ec1bd5a67843e8331508a15bc6cb176af4252ab50b0c2c67ea69d68993f305132cd422856e2228d91ac132dc2d5))))))))),
(b 111
(b 162
(b 188
(b 104
(k 0x39a344f26c85274ff07f415c269a4c23689208da4e8223256f27462b3)
(k 0x8d9fcfb325053fc870aa208521c83626a2941d46439bcaf8cd384d13650d3fd034e89243d1cafa5ebfaeeb7886d7e6a29b6d414c9b1a8b1f167aaac62999a3f992f9))
(b 180
(k 0x46d273255d4ed054bd7707dc9e8e9fa776f66d451b290a662cdda51e0a7999245ced7fd5c7d9f298a76699e62ccff768fb8299363)
(k 0x1f7474d5254854518759cf3c988fb9ede5589fbed1b384eda2abe1dac3c6d0f33597113c0a766684cefa87b84ed8da435b0126bf1b7099a699ee6f07fe5e3666aae6b0741527)))
(b 202
(b 127
(b 117
(k 0x1f648a748ba369d9ce2091b83a2693a548524e0ae328e71749e8246e0e59)
(k 0xf71074893e669b2fb3cc8ba3693a26ed07dd052b10487b8a4e90a3683a0ce12be0b3275968299a569090edb0ed89a0a7b9f285a3ee7))
(b 141
(k 0x1671747c9d21ce74e5014ad213dd0721e89a668fa522671b47d0b9b876a67418b95f9384fe373b267133ecb345e0ebf)
(b 155
(k 0x3e5a68311b41bdcad3b51f07bced33699da499f68fc7459a4a94a1e89a0a39a3ebf)
(b 92
(k 0x3dd173948d92654b341f2938b9eed91265f952106b324ccdae912fb2447ca2e979de909b6829ef33047566d57d9eead0935de2e439ce23ee5839920f9c9acd2f47e3aed)
(k 0x94bec72bb420ab3699225699b210db2c9da82894a0aab8e90e6a9ce3ec833950536ce7909921648341c773548739d053247ca36779aa8299256882a4cc976c767689)))))
(b 194
(b 127
(k 0x20ddb3b0870964683aae224b520c85afc6d0b4acbf07fb9dc27b9e646d1747cff41d2b2d5da64a1a9104146926188921da93434f747d1734912cd)
(b 177
(k 0x2be1052aa3e050b3851f65d212ac89126cb8fa8f9125592b41)
(k 0x92a324ced2cc7311b99a1a7f095bb4ff40e7634e423b4bf79b8c4cdde7f9077995a20ce78193336caf8de85a3ee749dc2126d91bc9586ca41b7554a88dafdc2868a0c3d0d46cab799074ae42f7)))
(b 186
(b 127
(k 0x91a3d5d0d5dc9d105abcad3928c9520c875041472fa55f6769171ca3e518923ec9d414821db414ed0d4bd631da708b1d05f66ca768699b474ccb35f)
(b 141
(k 0x48cb3174a4950a8c1495afafd3b4ac87)
(b 197
(k 0x37441254b321c8920c26793aba0a9ca56a090547d33365293bec71d0434b29f0bf76a4ca33e96677906104a3164ed44899bb4d93bc7f0830ed332b436b328d2b5f)
(k 0x1572ad6359d3950482a2e76d7c48ce320a0b2111d29a828f957506520836f2ad412835f82cbd2b))))
(b 210
(b 200
(b 127
(k 0x5966abf174a507063769e66a86acfdf64ccff9dc7c1f7260524e8b39321cba8196a04994a3e34e4d032d6bf1b)
(k 0x3cd1b3e425567174353148c7c9ca39d25334fb41dc2b1859a0cbf79a1b29086d465292a2e46d2941ebe21e7f8a46921ce74363f3b))
(b 184
(k 0xafc6d6f384155a3e4dc32940557484f3133c9bdcc905f964e721cba11ab3a171b494d5545572cd015bc87208b7ccc3b69b4749557af992d1)
(k 0xa8c5d29594e75bd0f55d0d46c436af012168da1ac7885afd174e88dd5dce46ebf39)))
(k 0x95474f741501384d158c2fc9520a1a8ece4335a2709468e90f2b))))))
(b 109
(b 167
(b 186
(b 188
(k 0xfb3b4d336c46ce26da5ae121c9d4844ea7eb09a299a8afd)
(b 162
k0
(b 216
(k 0x36e1270a1ee54ec84a366999a1a6c935677590e1569f74715537a8e7d91d1b664c24ed72d8d33)
(k 0x20d5d934bd5b61d7751425ec9ac62538dbc3e4e24ea5b390aad1ce142559a2d043b6ae1cb39b7ab6a0872ced394bec71d))))
(b 202
(b 180
(k 0xf70927c97212439bc732344ece2891216a91f495ca6199a7b9e6779ac27741ac9d6a38f33b58f95a173f19a76a5669a42325f6212f9379ab57)
(b 216
(k 0x99c5d0f4a487a7292cb51f4bcfd)
(k 0x24ca0a5675a427130c1c2858b895a2c8924c85a1892a37414e66ebf10f45e823865680a42db24a4e963684d35956b6649da08279c4853465680899e8583214959164ea366ae3edf2d31e4ea5efd)))
(k 0xeb4e459e5a9fa3a49cac24c9dab86adbd6313b6a926769f7578e9633857759d6f3ec6f194769f29395bf541)))
(b 202
(b 123
(b 83
(k 0x46d3ee134c225ca799db090e1be9da126e3729aa949df250bf709fa799d6728a3c9d434b52141da2fb)
(k 0x499c4bf54cd11093e4f3459aa779c27d9aced0e54ba523d9fa04f38ca51d4991aab027a2de67d80c4e22ca2dca9f))
(b 79
(k 0x384932fcd3234831da728e536d2d799c29f12d2c872a4da6252d1394715f8be56a141e6fd709de5f9da7c9b2137708de41912bf485caab)
(b 57
(k 0x22cef08920c9566916db38426e9d2248b6692233a56d10f966916419dec3067459123791a4186db349f19c8994b9454e8295899b6c833948d4fa4220c771bd56f31e68f9ee7c9ca3587722556d5)
(b 189
(k 0x66be4ef36c3459a6d9867713e468ab618ee54bcc4f8a24a837a5c4113c5f5590e38b544a4f368a42899f23ed174acd9335de4b828d7d0721daa17ee11bc834258685)
(b 35
(b 200
(k 0x34cd52a4c3384d13b44a5a692a3687b9476a1e8bb6c9293a4aa66438eb8b894bccbbbac953363af9)
(k 0x94cad1741c58e527ba2e9792b1d12a499f2469a2728e13cc771bcd53448d4f895b654741ced17ee5558953f4d166889b84d11fa8fa2e68be4ef1068ea3e92b950b55))
(k 0x384f346ccd1177da6e7b9aa79b44d31a670a3687a12e5109a6a2e214935f9aa66892a4c9d1bcd5254c33363af9))))))
(b 188
(b 162
(k 0x6f36cd1214c30e23f90e51a0c7c8ed0a5921da7cb24db3890e930db499527c9a243cff485033e51b4b5869d)
(b 194
(k 0x9db94ef0c37b9da72b840ff2141aaa42a3e4ee5a64bccdb0c94b50a4e99a0f742cb506d1)
(k 0x1214ecf74a49d042bbea296b849693a9b9ca81a9abbb44276e575992909c217ea6a14c33352d1933b68c9cf3)))
(b 125
(k 0x40d2145cf91f2779cb1d11a54cb4449ee84897d052142652db0db6e92a389161354e94d1b42d0646d273ed0b13ba9bfe5ad11357f9f26da5afd)
(b 181
(b 200
(k 0x41d7d292fd434b4db45c29ad57d9da6d875b8cab4a577729f32717436dc21ca83254729b6bbbcc89948bf21e7675a2e2748521c6b2544192a4e975a353)
(k 0x2375f56d6342d2320211b68bdd17919ca949fa85d4cb38b1c74346036f59c822cf0158d561a31b4052543ced4ecdb16371a52e5afc9c64a427ba528b9b67ea5b35))
(b 195
(b 83
(k 0xe18d906d13ad2f3cce53ed294843463684a83270c984aba41e3690a2e72cd51d0e191a3a9cc2c3ee3a97a6afd)
(k 0x9348b6d3b20cfb42cc90832a92ed51296d9866f2528eb9438522619ca859aad104b9fc933f45f6a837d74fd42d864681d9fa932348b64893c0507475caab))
(b 104
(k 0x8da4ec325eabaa691a82d558d3542ca0a4e8eb944d5c2699da1fae13b4f31b5867d896c6d174bc7d9c3274744ee3afd6a849e367dca493a5e9abf4ef648a0c9d2f38dcb5f)
(b 216
(k 0x1534d53a5520c4d58641324106551482220872954de4b9c484aa697ac6384e5324f39aa3a511ba7ea3a6da46649ca1bce124cd53ee4e2451b30d0932494b966a59)
(k 0x798ccfb3945b1ca429e68322c1b8ba4292e209cad5)))))))))
(b 117
(b 91
(b 167
(k 0x11d3f52f24a9da172b505011c289a4a80a66769f22374345d1d594ed3e677451416884a9ca1eb3ac699884d651f27d1749533af81c67ee13465727)
(b 125
(k 0x10d3b4a907dc6d0da0a7699a3ed1129a0b6c99bbd09)
(k 0x1093ed1b0f9859da494e18d889b6cd14a5f7453cc36df6505e68798676a7c1fda2799f246d2544cdb3e4fb64c7c435c271992779e61e69f34e267d8779acf33e4ed9d8555fa8510a3889e4fb264f2b)))
(b 127
(b 188
(k 0x41924c32448b24e20b1e858de7792e4590611242c9c83af9138394422c9210ae120c8b4488b13b2891641924970ed3e710574fa8a858e6436760769f2a43361a7328c6793a269d)
(b 202
(k 0x105224911ac8b0289cd123ba0e4d9224e906cd11b709064584595cc972a7c459273ece53ad012c87220880a249f374a238c9f1cc1cc4f0123e7da4b2744d3a41a0e85)
(b 167
(k 0x16313a8083ee3f4139539495374ed33afc9d5b4bcfd)
(b 125
(k 0x39ced272169aa4e72ac6534056b41c4d6bea9ac683a732d11b9d9528f93a9a9c622ee53ee4f41)
(k 0x732448308dd4e5e9aa169ca8245841144e116cdd22ea246d414ed634e43961a89a12818857dc9c89a12819e68692f35afa7c1fd273260210a93d7d0b918ba83872a369a9c679d7e831f)))))
(b 136
(k 0xe1829f27eaa422f4531aa6415458ea468991b141afb364e51656db4ec84848c4c9f4250570a067d9f2c9)
(b 100
(k 0x9b35b848b25e9ca4e45c14832567988b64a0a4e88322c9d729869f)
(b 73
(k 0x4ab6d1b244f322cf919cef024c9d2a2caa41ca9f4192212955b3516c309f225c2c9072945c23248b394832a4f98fa7e20a37b6cf93cd1b33493b953a85)
(b 181
(k 0x4148b42b6d29494f31059292245b24831e66d86d94d053cd0a2b88564a7c3949d4f9f232a0a6c9a664892a149b10d4d90ae5245c2459fc7590620a85709e67e92a28a5933516a9)
(k 0x1892b512e1244850ef3fa74252db4f9123f9f6869927792707f8990a41a03454351772807f379253e10a6f334e544922e1072bad3e549de831b654a749f2f)))))))
(b 119
(b 125
(b 91
(k 0x21b295550f484ff3f4db3b44cce5869da05994b847d2562e719ff414241c36549e52a287398d3b49e2e719457e9a449e1a6da3b05)
(k 0x12f4e93ce13bc20e5e71a0a7b88b848ef709fa7304fa6a7d9d92a718837ea42ff12e41c3290a469cc6d16dc25493e0a9a9d7d454589923527135489524fa1693c34fd4e839a349f1a53b1b506d1))
(b 97
(k 0x3941be5eed355093dc1bddaa340c26a8394a06b1a2e95895a0dfa8ea1675bfc435176ca129322e8685922e0684906569aad1)
(b 167
(k 0x4ed2742ca08fd95a72b1a16e1)
(b 104
(k 0xd91fcad16c671b44f136469b24292e459de731f27688bcd48bd052748d2b70a1293)
(k 0x86a4473364ad20c930de4b9ee8484adfb2f0934b91ad16c95a24cfd4ac733bd5114149c5d09089b95254ddce95906d13ddc285)))))
(b 97
(b 127
(b 202
(k 0x20ddb171066da5afb44d0542472a3e828e54ee3684a26e1)
(k 0x38440e36929da7da3e4343112471a0d4c76a063b48340cd521872c052b8f838b84df351058080de80914aa71104384de4928c64e82b1a6672966be1cb0d3ee5727))
(b 131
(k 0x93c5d352244b66a8e9f6f328aeb1fe9fa5a8f88345e6a82882c7ca39388bb9c714b438a0f1fa2b848fa4e9a9fefd)
(k 0x3944fd1f214a33fdca7e846a0c6f375e6d34349323e70a0a49a2e20c937e9d6db)))
(b 127
(k 0x2148b1b241a4ca31fc8d07ecadc228a95b84e241a2412542b252d70828ca964b848d8f9069110e44a5624e935060aad)
(b 123
(k 0x931169492670c7d2b2ac49a4e23f07474eda2824d2254b8656fd0fb5493676871449fe7e95a1096dc9d1d2252705)
(k 0x3855642a2422e0a429cc7f0fb4153b3ccdb20c9b16e3e6c8ce7f83555627020bedab051a5263fab41b66ad15414d5278f87db55273952b36ce31c293a56fd4288e9c3454e52b3f60aa9))))))))⟩,
⟨(b 188
(b 104
(b 115
(b 129
(b 200
(k 0xa6bcd294bcb7a536b0f73e5293fef6b5c745672eb7b331b)
(k 0x474ed1eea4a7e999fe8f8ffa5cb45ae66a7a5e6fc14aca3a96a7697a96aa9f6a4a520cb4b57e3e3e642c927ec1a5e99a920cac95556b65e971b))
(b 149
(k 0x23c8da1a469623ecc764d949d08fb79634314b3c842c5)
(k 0x2627786a437b6f9aa13e7bc34ffa5850e1a82a42df242f7b5cb4266a1ab850dbe75b5a825a916628a198a909eedf3fce5a5c6ca4a3e64976a6a827ba66f9)))
(b 121
(b 149
(k 0xa69fe829264d8a1619cb0f047a1da65897f1d47c41cce9d98ac916152d7f4a606a1ade6297f2de9fa537b4be827191f0d)
(k 0x394f3414c98e941545335350587a3e90b4d03434459311bea0c352138cf7526f610d50a9edf384fb3dc192dfb6cfd33b5847c359138cf7526972d))
(b 142
(k 0x62d061eed3e4186ed87b4c7fa426f9da4b59750430e5b8f316363b61b4b03960f435f96262830d0645aa49f24cb3315a76b)
(k 0xc323cf911ba5abf294840e2c92fd0d21cc523d5212d69bfcc9435053953e355053e4e54fc46cf9649cb4930d66eb))))
(b 84
(b 110
(k 0x8f38a66d33450d1b2599be99be503384285a2969aa8691f364837c97a5298e2f53368da670d2c828bd345667b94a639c20ff96af4c7295a783)
(b 206
(k 0xbb284d12c4d31ae509be69af434d7a1f2c537e66709aa72841b14d7688e2b331c509225e94613ec52c4f9345764d94a53bb45994e7098a8194a5193a1daa73dd034f9aec3)
(b 230
(k 0xb334ce140c1b2c399a82819be17af362471484c30f34eb44d559cb4689b28f98a699bef90b13d936478bd2ec31d3eb13a8a90bd5d9523c91e9d3442ed42a31947f1866397a81ac4baed)
(b 254
(b 222
(k 0x9d2bca1294579865191b23d334fd761fe8f28cdf5e862a3d6728d665d13e478bd31cb3518f275)
(k 0xa6e957f5bd4113abb91e22a82168505b2c32f4eb1b236ab8ea4fcc34345358e86a068abb417a8f344ba5985a2cd053ac6ecf83))
(k 0x11b5357f11b4fd4dccd5cd311b4e8ea53dbc3b51e3adac27d7658a0a13fb5a84d35e96b50ced5bd574fd4959854a3c61ac4a334caf1da47a66419be69af46c91ea19da5e876af67e1db67a4accbb83)))))
(b 74
(b 234
(b 109
(b 205
(k 0x90bfd0f395051e6649ca3860b1b1b290be4ed)
(k 0x46da234dfe50a7d053248d88db4666a1a427fa9e47dfcf913fc49a67c9da25cd33e666bd0b0d5d59545475352f8d82af339ba9b1b3e4fe3ccff4ce5ad9))
(b 115
(k 0x13350b64df4fcc91924ba86ed09d50e669facea7a42f91679f91da78835191ed3)
(k 0x13ec328cb50c353820cfec33e56254942649765a861a9cbb2d4b14353ed10ed819465a9a647a9264b1c14d7618631c6d2d53d4e4798e4b4f95a8ed3e4618c71b3fd2140d62d9)))
(b 222
(k 0x96af4364bb27f2ec31e690a7e09718e5e3627ddab317a6198e0e86aa30c387a1a6c942908e13b4b327c50ddad928cf78dac4f9)
(b 230
(k 0x69b1ca12cca31416ca8669903484f7474d3a7cb417a97365034e91f50d2943468c0d62ed079af5a67f9ca23e857ca1a689034fcf9090be4b6b337d3b6f)
(k 0x5dc9ba86a8a7e94a4269d9c1b2619db37537335753c2f4bf8d8599871b4fd055398e6491f6f))))
(b 64
(b 110
(k 0x31c639924fb4d0d284d1364143336c93e3248f3e425db31b4fd666383ccff2c99282b1d1b285a783)
(k 0x1151b3b57b52cf905d639054852f0d37fa427ba076b3e446da26998664a929fa0a7ce0d16b308331c59619f213e969742d3e4a54fd4959992b1))
(k 0x1765d07db44973e566619224da2caf18a619f2459da1dabb5ec8b37d7a315211416c975031ca5e9da66a2d669d)))))
(b 200
(b 104
(b 179
(b 206
(k 0x2b79b0bd2a7124bd49afa1aa8d653741c629a6a1869d6d97afaa333176669f65f9ee0edacaf58a374a981840d86eb11d61b7432f31ac9febd0ff8ea9a72ae5a76d)
(b 214
k0
(b 226
(k 0x4ea8643d942f50e838fad31d6c50c9b294e5f98a266bd2e5a6b5065649425fa8608abf3354e3acbd6282499464952124a1094455e9c4311c6619ba5c96d224c55e905a68b)
(k 0x5ee5cc56bd575fc3ac82439624e98a2b2d35949d50cc55e9721c6a927c3e50569acc23ca169a86208ca62af5176b374b5))))
(b 180
(b 129
(k 0x252f94c4bd252729e6a7a636b3fd056641872d7fa669da9e2f60a29c7c9fe94d2c652d44191a8bb6dcc2536d79a96989f63fe0b5b07fb26da999ca7da2e7ca121e67ddb4f741e537b)
(k 0x76a8417e9b2cdda7c9be424ed64d9417aed5fd0c395d66eab61daff3e696a7))
(b 185
(b 206
(k 0x536daeb4cd3741cd545c34e0eff0192c5b6bb58e7c9730d)
(k 0x72c5d6d4150d4248b10e819a6649663948a62872b1cea2a4f330c99be505435176b2d472863b14d32e90e18b0d30cf950cd3458e53fd05354f934d6a83dcc40dca7f9e66a9935b))
(b 177
(k 0x6aa0a7fb1cb94a509332afa0a4398abd27e9485eb94c33b4f92e9053e4e50e599af4ea18ad530d330fb82af5176b2d47697a969a66a9f27fd2c2f529669aa2f5f269a7e21333729ff7b)
(b 173
(b 189
(k 0x5b4639e66a99259a5f6b425293fd4f0a1639be5399266837c14ff335a7730ffb79e6649aa7d99b5b031ddb6fb69e66499b7b)
(k 0x4dcc55ed5b26e8697f651db030b9bed7b56ebed316f86a86afa12648e53ccff1fe45d7d29415a72f))
(k 0x639caed42503))))))
(b 125
(b 144
(k 0x1a2af2544fa5e5997aad96b4e886b95af63a9eb1046ac4bdd184b926d6a78f2755cc9ba2e98a1e868ea1038accd0f5898b7b13a0f986b6499ae6a7b457b5898a2536b4bcdb415668b)
(b 74
(k 0x46f3284e5d771293ed054c52d4350fcbdecf934d6b17a0ef1d25d030b361c6d3a6989d09db39bb1b0931d5387f9f31d08d6893a2dc6d635b)
(k 0x69c754b46d2510350a74c514254966628c25d0715493a52942565174b51d3084a8b0ed588a104d59af69d1843b62a8e859a0e367cac4ba5c82e4a51d2b22693b1b3fe9669d6ca7)))
(b 167
(b 214
(k 0xdd0755e87514c871dc9759a742cdda6a9926390eb10595fa9cc334cb9)
(b 144
(k 0x72afcc55ec7da2eb9a12629be16b4f4cd2dbdaf4d3)
(b 224
(k 0x3232d5857f424494ba458eb4953c51e368edcd991172e5da7c986699663a8bd2e4d331cb38ea1b7b29c5dd721669d2eabe57c6145884accc734ceb2f)
(k 0x1d6a713325dda69dec2373343d6a97b3225ac712f3edda1f6a134e36bd099af5f60f2bd8d9a6b330f461335eb942f63a94a2efb4eef687))))
(b 195
(b 214
(k 0x3ed2d0ed849b648a76739ca3a9f261c95310ea4f966729861f6e552ddb1d0796c97a27cb12f4f72e9a25c83cccd0734485a58a92ecb32f4792c4eb1b)
(b 144
(k 0x87068d0cbab122c27cbac553c46d1694a1e3cdcc3661e5e9f698a137b)
(k 0x9f39427dca639b2ed08da85b24e8d92f5664b94a11b629865d18a8d899bb50f30f477329c565da61875a9cbd31495cbd2c3b5ca62a7657a127dded3e87)))
(b 144
(k 0x16262af65ab645896a62af6c71038d9da84a1ad116a99a5e53a4b5f)
(k 0xd92c4ed31cd30d37f9b672ad4c325446d3ad1830c92a7af9a6bb962b5872ca52d5bef62071b474db50d2934c92861a76369d9a75fad9d446cd16295e729b6538f336d666983aa96a7174c52558687))))))
(b 190
(b 206
(k 0x2371d47cc5274d723c46d625bd4f5c9da6111d59a663c83b567978fa366ba1c7fa9ebfade65d4f08de0c9a7690e8f8e98aaba0e09493e59c6ebeeb3dd4f3b55741d4eab)
(b 224
(b 86
(k 0x324b946c0d78dc757247577334ed46c8547d664d29c208eb539d45f9ee6898e62b9c47abe839ae4e9ce388b35398aab)
(k 0x3251b8eae49d29c6bb9c2cd76579868297a628b339d565d0bd27eb330d3a2cd1f414cd344c3538c7474eb46ca72cd07559d54f))
(b 212
(k 0x9d5dc6c87166909925e84253aac236d74fc7543f32668879766e15f63c955151c57e930f2f5371626c9ae57946146d75e9931bd18fb46cd95cd7716255dad16e7)
(k 0x14f15f7592a58a9e519d44d029e36ebafa9eab))))
(b 144
k0
(b 180
(b 214
(b 206
(k 0x37cb321d1b3745992546ce131ced324c243ac46890ea734c7089a69879cb51b135ae538d642ae41ba72cc5a67b9867085cb4ce1324e52ce361a6c72f5daab)
(b 230
(b 74
(k 0x2a42857a6191551d669d1da7299a82ac4d31ca7b9daa392d324d3375f6ab)
(k 0xa12748727c95334b1026a6d72c312e5c8d64fbb4d31ca34cc77d9ee6eaac20a26acc8730d3a4b50532562698419bb312cd565d))
(k 0x59a7e99e5c610af6eaad372548f0b34e8c24382ce0a6ea2a61588dd5591e5d1b26197e5589fdbc9d639624b5372c5332ad7a2372d11b909cb3f313473b4cbccd3759951415156e9d4b9)))
(b 206
(b 104
(k 0x1a68f2cce53b49b0c998b7c5b5a610a8690c6d4d0929f672ae4b3699ee3ddda6f9f2a7)
(k 0x13ad72851f3245d2548511b5f8d34dd92508d16b88fddcd75c9864a820d9b1b30d093257758984a716a2e97a5888f29d3e87))
(b 208
(b 230
(k 0xa1b0cd35dcdf4242685a4e8ba1f6989656b6f0b51ad664fa668707da76596990e84843c15da152c30f3c4acced4e879b2f33589d42a3337d9da3b421de6bd4267634c9f0f93b4eabd5b662ab)
(k 0x4ed6a619f21053a956b5274a7abe0c51d3f82869c4c8b5ad839d8b92ac6b956b529e636f))
(k 0x2c53346ceb835cc4d5bc1d7065a9842369fe0d730a162ceab9ccdbaab))))
(b 206
(b 84
(k 0x32f1b30c366367c8bd769627098e6194f370db5997a58aee7085eb6ddb1f0b56c9762ee30ad4a353d6663986d7)
(b 214
(k 0xf727c4cdf64cd434853b1f681b5d661ee81b5d871b052ace869fa768f86cb5ccd9094ef928699a52ed09d2c5664b8c21f29d184ed6693e0c57dacc20de67bb1ec30b362a425ebe5af2d)
(k 0x6ab5cb261cb4345ae5093e5ac6c6c96af9)))
(k 0x1374b5da61a62909ae62aee7cdec3a9f29b8bdc1531545030e44d335da2ba9d9d43b69a99c149dabad73365b832867c8b19098a13abd3ccc50b35895e629745e9ae6490e619d65b5b))))))),
(b 142
(b 109
(b 40
(b 202
(b 96
(k 0x395fab7079c6cf9416de25ba19a85fdfceb55e22d1)
(k 0x192c188dddceb29f832c97eb78c1c74e230d568b204510bf23b2d285026491d38a0a55b5472986829a26b86b99ac34a8fe508d11fce235d56831a25c4a141d6f4d52aa7b065f9e67e956b7))
(b 194
(k 0x102508e24ab54689427eadc20aee3f95630cd13bce56ba0c4e427505a25b8fe9d)
(b 186
(k 0x4ea047108eadd2a7e99ab19d64e9051f0b2ab13abbb0eadac691a8311072a0d2a5090b53da264b5c22d7e61992509de3296f2b)
(k 0x12aada4650ace64ad68eb5c91ab68ea72a7aceb7aeeb1cacad8828a875906828f8ab95bf511))))
(b 58
(b 162
(k 0x4acb3454d413b97a08e295d9c87115afa6a43a565b872395353e5054ed3c236e54f9f6396568fa0aeb)
(b 194
(k 0x489aa49a546f2343452272a745121c6892a148b2618822890f2d1e6bf1920d92671061b34821483fe9ed14e8e506ce22890e83)
(b 202
(k 0x8b2747102c39474831045121c951e64ea423e5114ace4449224692a459064393aeb)
(k 0x13923a4aa729ba5a288e2b18164ed7c1648b2b17e0deeb388a23353a4396e458eb2556f444419267135c5159c870f38ea22256be41c8c8b27))))
(b 162
(k 0x2565927472a2a9590e82956a0a3b4f59c41)
(b 194
(k 0xd52dc0a53ad1324ed0523453a43cb4931da42912409a2bf10a209564e90e83)
(k 0x326ba95c8c1163a8ab074f4cd633452d0d74193b390b24eace21292c2d2d4ad212031da792a236bf274513e511484954767345)))))
(b 91
(b 52
(b 117
(k 0x24a8d9227dadd1f0fb139a648a1249d355164a851da509de68b341da273e50a3bcd1668d671)
(b 111
(k 0x1da953cca0c74d3111769beae8b690a843b50d1f676909e66888bd54fb1a50550c9c256aa90a2a449a2728d248a82698699beed45d43350a0be5b27b8839a5a6256df49c7f1a4c932e55d05dafd)
(k 0xad3450d364a11567b8aac34a13f50b2128ba86b5c6c55a22b19fb416c99210ae53dca13b48da5655a76fd69a0a2124542c8343535117769fe90a1aa13443488bbb4ff46cf7a0a0a95bf59ac3)))
(b 58
(k 0x4d4c904ab64df3ccd13f5f23f5a657c871a495515dab73ac27db27b9da8ba124889a9a506a29a60cd2c86d2b3ac9f7eb0c1493938a56669921c834d0a7f4d5412be12c8cb228a22bf)
(k 0x68b7ced114ab34c9548c893062127bcd61a7683acd2454184d4b28e8534f3adfac308209e6f3cc89344eb2ca22bf)))
(b 127
(b 111
(k 0x43488862a12fc9d2248713548893010a13f52b6ca763692256a1a13b252a4895fbe446e6a88a8aa79273f483284bf3fa5611b2b8c5231b53e3f512ed)
(b 117
(k 0x49889526b09d7d9222d8fb22d12379523990636a1424912cd10da78e2918da408a2a2c83274629f)
(k 0x1f2893b4a12440b2a11884a80a469f0f925d033f9de4f9da7e818952ed3e53a0928547cd70f9349fccd41aec3546254a122d9da3f8ca3788b9a4a922eed3e5094147f419dec3)))
(b 97
(b 163
(k 0x8d08b69a2e77a1a508de46d2d434a115506c32b4b5202619da6990eb7)
(b 73
(k 0x106c32dcc90595f95a6696a5d96e64954a103eafdca799422856e6696a5d99231)
(k 0x62bf091b557e5b85f9bcbb0f39ac8ca13f45091655a2a849e67e93a319f830e6ee51dca1117619f65b9cad5325052767ea1264c369e4f)))
(b 181
k0
(b 103
(k 0xf72d4c32eca13349d2fc1eec342881b4cf95b99282d3c4e986888d65d9de5aa0a6487eb0d9a3ccfd284893356e7320a2146b3dd864446f2752b5d8284b28b6688e9fa50b4c2831b4adfa9abb56eff)
(k 0x7c8e6b72ec55941475353f56e9c96aff)))))))
(b 70
(b 109
(b 127
(b 196
(b 108
(k 0x6f4493e51104392345b92e4191a4fcd495)
(k 0xd50a46f0824b90a2fafc1ab1746e8a2142935cf5859e62ae291066a83014a456e2391a35a5484a4288a3614888ca57e7289b9fcf54147fcb616222c320441b34e52de6a9d))
(b 208
(k 0xb1c552d415414bd0956c09d95cb509cb90e4b70680d1426e5956e2aa0a3ea2902e909bc252bc18291649d2c68aadc2c16e5320c5216e6aa0451588b7438621fe8112cdf1bc910837fb34b73953b35)
(b 220
(k 0x96a7507cba43454bc8760d0158d154ad0b00da3509394bf3d53a20d62908a335)
(b 232
(k 0x74a74fd58c39144595042fe0e2d906288522ca026b9ea1e6bf394f54ed1420c8d1fd3a4492b350b72ca6a6b9ea289061ca3fd152d4bd5740cd73d51542c0be279bcd53a31)
(k 0x912544705fd16369aadc4d5ea833f44aec61cb4141e8a2c72d424f53966a9d)))))
(b 151
(b 83
(k 0x8abdc8ea5691a5290a2f0b4bc14a2e43aaf3537cd708eb0e1297912799c29c97745)
(b 61
(k 0x475294552b3e50345d211075351791a3aa7a0a9cba52f0f594cd4949ea90a5a8ba3a8299219309a79ae2fd2d4851d2c67345)
(k 0x424930a4bb10b91a729aa5416ea94a902288934188ea2ec32ec83334db4b53a1af234e51d055d3e3a95a4643c2d2f2be4a882236bf4b53a439ae0d797394bb8ed171245)))
(b 157
(b 196
(k 0xe12549d3341bcb74092a499075d2c42fcb16a89aa056e4e99a49ccc379ae5ba3a216d558b0685)
(b 184
(k 0xd54b4db4dc3fdc26aa6f6b3e40b1959fccd5045241cd43865a4197ea0a3ae9)
(k 0x15b3b52d1454ed055f3d50742d154bc2ca2aa090696a0e0dabf350ed3d43683a2aa0d9d1d042b4df23f5864d55b4250b6d9154d43e5767ea3b5b4bdab4f)))
(b 184
(k 0x8da06c33fcdb354df0c3708955b90a49a823fcd436e527f9c2799aae9)
(b 208
(k 0x30cbb3a4b724cd508540926438815b9213fce524d3afd)
(b 220
(k 0x873a52f04541e369d90a76d156304b68a9d0dcad1542c1867286d3a4396335)
(b 232
(k 0x46d9783d15574d5150d7419260fd618a53a7a96f2b0937e92a1ca3b2347f4e9ea55d045b9ea49861a74e12dcbb9592a11761a74952c4b712b4ebf6821b)
(k 0x256fd45d86418dcb70f34e9265b9ae7e91436d3abb11d4e96e7aa6a8a9ae95))))))))
(b 127
(b 119
(b 194
(k 0x16c8340c933dced234bb1fc97242969da7c84ba754770a2e5d90e5fba42453a31906cd0d214a064688211b0325cbf20c934e90e9f)
(b 202
(k 0x76a7c77122f915135e5a90a2e4991b48517739629722e76a127ca425d99a8329e49a26409aa4a962bf22285a0a3963689a4225a5995962e1)
(k 0x27d2f093b193a6aa0a97d0458d3a70906b789f38493c1cac2be96d6d775343ddaf839cad6206969079395c2d112669684b6b6af9256795a2e9089ba5b15434f950521a78bf1a672e9)))
(b 111
(b 149
(k 0x9ac947ea9ea0c7d1345c21449889fa9ba9e8bd4456d0750d4d8fa621ce1cd153550d2b8d89f8bd9c2bf5b24a9e7ec0c56dd23a69e978bfc6d4f4ac4dcff3b45e6b15)
(b 159
(k 0x929ee66a8335444d922a10e49164b195992223454d682809eb7f129a08f740d1f45e6a2c657671258590d2c4fd95a3e484cd37d17494b19ad3c236e77b9628b9f61179aa250d6692545cb140d7f39)
(k 0x1396fcecbf384485be5da1a8b99a449f7012c4fd1d285846cfed937c48a72e133446f26f7a2a061c27ba075524446dee81d04df29e489a43fd766f9c2928afdfd4f819fe6ae7)))
(b 117
(b 144
(k 0x12f3a42c6829da0a88a268fa4a20672a7d151542c1d26f3551f444924f83fcee7289a9f35)
(k 0x2751108439104491654f2045144c8315b7489359e8a1249327e6a20c9d24e9eed3543a62a20c9d24e56aba822245b3548327493a284eba4b19a84e9fc933a622f9))
(k 0x27c1bc831dd3e54b34d504b9a4ef2d88e28828a4481a166f92e8b9dee7058a5c891bcfef96a94f27c77244669da349ce8d25d3a08d4286974a02a933511514d70d27f41aec93))))
(b 133
(b 91
(b 119
(k 0x9db84246ca79a767597e373554f11731a163ad0d9da9e5f99a450ab9aa8a951152c88a964293f9d62379759d5f3acd24a8759a44916445e8a66abe5ba563725682fd)
(k 0x4edf270aac1ed1a092e73b4c6950adc7dda6f9a65053546d2b7cbf43552a9dafceb))
(b 111
(k 0xa2c7cf94d51b21d1134ced48c0a64f3b5fa09ee75da7c2391d4bd234a52b3f5414d4a7a76ed7fa6689)
(k 0x11a448ee4293611f4e9aafd548febb0839990a09e9d5491239afc4e89d3fc13d2f0a6768a9d642a0cbb4f9c2c3)))
(k 0x6a92285afcdb324fd34c931456aa765d849c257e81b0c44d8658a725b9f280a4630c853269e385fe414b7244df4984fb0d1f4a511414c90812d90a49afdd6a9))))
(b 52
(b 97
(k 0x3fd5650a1268aecc91aa425614bcd344449e0288a131f1272cb44de0fe799de6aa5aab1e6d3424d141854cff0134d26bf106849e677a066aa0a0fd6ac3d037f89da0da22fcd942526c3)
(k 0x1112acd311194b0d1f2d4bb10e7e842a3f5349d2b1224ac457e24b053651161976d11be829a223edf4acd15d9113443650afd1c3056184da0ca125c950f9414b288a4d7ea9))
(b 109
(b 202
(k 0x5f9ac126bf829045f9de32516469092fd2659105619a264a1c2157e4187b49922202bf24dca71082b0c7f3bc4620ac31fc9327879a36d15a833afdca9d)
(k 0x4ac1c67295c14d145c8b8829ba3e2e9839593b37d173952b88c9c22ed14f88ba7e3e6f93b45c833956f37e2222a9d4e4871c60b530b214161c6d1d4ed0f3ed3e4be3e30d1d82881b0e56fd))
(b 97
(k 0x27602bb0939be0210a7f24d054b5094e906bf2b4395063548b16cd143a12188824997e1fed324cbf354b212b6cb449334d2f3fd3ac3)
(k 0x3f50ac32b4b52241c57664842c0491164955f90e17f05214912ecad40d86d1))))))⟩⟩,
⟨⟨(b 112
(b 108
(b 200
(b 68
(k 0xbd324db424ef1e67ca127725c84861d6d1764d735ed3b3095b8ab330309b8b99311)
(b 64
(k 0x3b8de4490a6382c3b841b0d225987a448c6378e441926649766d942429744d91a419de499b65098e64a221c29b0c73b90670b0c3bb252217)
(b 72
(k 0x9b4251b594849dc0e506971e69fa3e7fc0c2f5066d99b11)
(k 0x124a6f34246f4bd15384062839d9660c65f13b61a0e0608327b0cef1fc4189a3136ca64ec49134b30852e186849bc972f4f914d2f284ee5d))))
(b 176
(k 0x3cced3e4909f266853df2cd7ba0a8b9c29b0c279a0a7cacc7c91b08566b0caf7ba77031119da0ac9090d6ed6103486b73b4250545d77c194730d1b45ea6ef)
(b 196
(b 165
(k 0x63d0b66d775fc9522c3d0cd94a2e9daf6619a471186bd98e66a226491146d0ba99350c310cecfb42d1bc1861bdd3b3ccc946eb661)
(k 0x1ff1b42c949b6649de1ff9b8dd0c6c9f6799ee7c91736d5b3e61277084c5dde89aee978b38da5c0f6f9668a9e6e3663c848d99a829f646e2e8497b5fd333e51b56e7711))
(k 0x61bdcf912d79a0a6d9f2b3242c9084ced2561942579927ca1703))))
(b 72
(b 200
(b 123
(k 0x384cd25c4a6a6688a64bbb4f940c246367c83d9566540c977699b3b)
(k 0x654db6c46d7a20a8dabdc25d99a335f206547af50326de63fdb646c531dc0929b0b862128bb1125da2ad3bc7faba38503579a21a3117d92e26e3606f88bfc973ccd146cf940e76a1))
(b 196
(k 0x26c3ed7a12157c24f33e53617b4d479fe11f7f456363fe06ad3bc48511a686ca6d218d92d31c9754cbb778c13fcbb81a844b5a24ba42819f21a31b7686f3b4971fef924e76c9)
(k 0x11b79a0a7ca06ad0ed4da3677a06a106576a06c9)))
(b 66
(b 216
(b 99
(k 0x11b0ee3d90a819923906c9523ca09de919368d9b2819a42377753d151c94691881b651b455234a86da551e1327610b63a1446e7291a768353c7fa695943d3b53cf615f471bcad31cbb1f277cee6a29)
(k 0xd125d1b20c276bd7f9f2425b68aa0a26717435154948ac6d4168ab5030ad48d2a8a891bfd76639f620cc73b5a2c9))
(b 184
k0
(b 228
(k 0x47d674d2428882953c8ba365ea227cce69aa0a1aad25c46d214448d82641c5e72abb6c263390af9c82677cd4ed8ba4a0ed8ba133950636a1)
(k 0x13b2421e8b33e51b44503648b59ec692148351542a7ce59301dd573b5651934592a7876b24e11a5173455a0f73b56519344b32b30953d4341))))
(b 216
(b 123
(k 0x1dc4194211a3bbfdc3292ec972829192a8a876b1cad254fb3e4cd8889cc4535456073b1064b922568ee5d897c45f6d1)
(k 0x68c6d0511b6c846e0ae1579da3f91a46d7a7c8b346d1120da2ad3bc0eed98ba3687a1a688ff76a0a849f670868bbd054b9f21b28123cb3346220d97fc5d413b54f454f93be06a1))
(b 228
(k 0x31c45e720b368bdcf9444eda6a1aa0992ad25c0df17424979caaea0b6c0a62a237052de6d9f2828d98d9db1749672aba82a1)
(k 0x4ed5b48481a421ecd44452164a368187a226909a3594a43d50ce49695a7ba2e41a526d8848c26f1754341))))))
(b 92
(b 108
(k 0x13690a06d93bc4a5036c9667c9bacd414c90aa13956bb49f43d0920e0a2732d2b4f92cdeebd)
(b 123
(k 0x9dcc55aed294835ec14e127cdd2ec2f49f15791a728cab4e17d9da08ebed3388a8648934ad1f691906569de4fa1d6611f4193c873b491a3e76995155db4503)
(b 105
(k 0x40ccd3744d5fe59b6481a36709f254966f704ed5ecb7fa12799ee669f68d84d59b450523a8d8ed1dc657b9f67ca426d9aa578196ae8d9f68311bafa3a88acc7739da2bd)
(b 157
k0
(b 99
(k 0x40d3e658779ce81b2c9b6c89b40d9aaf13677a0689aeca90fb68af4139bb90e4d8ba46889a28e9ce8285e9f6d12ecef05c5b354af414cab3)
(k 0x17691a1d118bacca327ca52a4cd2f415e46995765eb4505))))))
(b 72
(b 127
(b 113
(k 0x23490a827c9aa7fab6434ff3cd5b88ab4506129b25cef14150c8ec85114553a3fd1156a721f27baf53924c24c35473b4d51852ee70a521df2a1a82a992e8a98e9fa6a739dac9)
(b 107
(k 0xa1a227fa427cab4e125cdb11b6c98eef274849b26d9ee7098e23a8acb52f46d191fe84cc4424a688ce55a32c491443dd9757090d5cf7394bb9c0d72d5698ec9)
(k 0x9b799cf113dcfb052b9d2e106912951b19c8156942c13bcc904b4b9b6649f61f641a94ed46d424693e3dc8b1ed05294245eee732490a5a4859233a36fb56936bd)))
(b 157
(b 115
(k 0x8da0c8d194ef3e4779ce9723c50dda8d8979ddce4191b909f2ad1154851d8f9ce1598dc7505272abc865ed3)
(k 0x7cc0c799b2669fe58abc97294ab384d511b25c8d354cd3bd5e54b043ccd5a08485e696ab5364b84dab606779cec70f3569367c8425b2ad39cf9819aa2acd52bd213e5a67792ebb))
(b 107
(b 177
(k 0x1fee7424cd0a3b9db67f92e1ddde6a9f281b04d3176668ef4bd2126c8d274ad6c9033e5a6cb2067f8849bdde82a8e70b1cdd)
(k 0x27eb30911d3997a8f9bad323a8db84d53bc26e42a0a2296a8e7f9de23ad364b1c509b61cd09274c12c48d2f5b26a873c852d10cb16382265ac76488f364c9708f93ccc7324e13640964f3eaf5a729))
(k 0xa16d9aabb2b4b126ccb03cd36c756962649de5287b31d0915a4f92eed4849fa5ed32957b05))))
(b 62
(b 127
(b 84
(b 109
(k 0x5355350d074a52f4cd6f09dc46b69bcac56942739766dd042ee12a9a664fa3a6ca32276c936c973e6576b12d64a3a6d94273947450e78ba26888c9959b64cd098e8db286462234d50cdb4763357)
(k 0x56b0ca131cef39cc90cb5692e77870a5c7f8964bab5ce4f98e0ad3dbed92af2766d88d1125795b3b354db7383dab592bb))
(b 96
(k 0xe103bbddceaf28c9703cabdce41942bd1de0f98fd4c3e69ebfaaf2114697445cebb1f2a1a5a569422ff4147515464ca465575dc67205533b8bfaa6958c479888772f4af2ed2eb3)
(b 66
(k 0x7950b9cc911a5192eb31a4bb20c46cf212d5e8a47959a823487964a3aad)
(k 0xef1d20d66c90e757855d9263aa6615997a970835e99225c611e566a10a24647959a3a2499234aae1154e4f2248ee40dacc755dcead))))
(b 107
(b 108
(k 0x4259ad92ed03354e1324142ff385ce64a0a79b1c1dc53424a130c876392e5dbbcdd)
(b 96
(k 0x1418e9ce66b2c1bdee799b6bd0933fdce79a36d930c2ed96ef38445db6699ee70a0ab3)
(b 84
(b 212
(k 0x34e53030ef50a0a7c9a6b31f2c90c791a8a5196665a228e8a3ca65ee7)
(k 0xdb54d2f415171b68290563a1b413dc63a5e8e9ee83863a84f795a2e39d3f30cef34cbb32cc91478ba52c7a0dac1de3bc5d2d32ce1324f9a0a420d3a0b2cc1374c92ce3b45))
(b 66
(k 0xa0dfca091e73a2b534741ef2b53c5247a2a83a828edac38636a0966779b6648638f2a1324291245128dcf45)
(k 0x166513bc8f4ad41325070794b8d663b9c5999615ae74fcd3284b3324513ca3a23a4531ca125d1f6b14141cf357)))))
(b 157
(b 108
(k 0x2428d63bbcf93ccb306f455ce599e6bd35411b21739da59a067c9aabb38425dde569f270a4246a36c3)
(k 0x2f48769acca330c9f0bd20c8f40d1a779521196197a8d599469d079aed1a1ceed23d7a4e92621c4d27586ad))
(k 0x39c872b47793a61acccb31c425de6dac41daad5e9863258e77837b1cbd0e163a147698e7b30d661a6bd0db6098e61a1ce70c9639de59ac53f05))))
(b 52
(b 127
(b 105
(k 0x50c1dc2e40a3ae746d21444833248b18ea9a5e7388a1bc452ec631ec8ba0a3a64a1c212872f4cba0a72652bea093664884abc834ecc33e52b3ecc94382be3a8745d11495cf57)
(k 0x2ec8d2f45d87babca0a4ab5aeccd454c773a5c18eaba1d5ec9))
(b 107
(b 108
(k 0xeeef2ecd5384c31de4bd11145ce9a9867c9f4c9)
(b 84
(k 0x7ba6ce7699b2cb30cef1b6135c247a06619de4f9766ab04c91e670ab647a06739dec7)
(k 0xe77b92e81234d332412ec10ba0e7955c475a61371d40c8f569de6486caae9732cc7325ce650d328dce779927d)))
(b 157
(k 0x17a4baac1ce26aeda68d1f48730c9f09a6197a8d8fa1e69b46e3a1e6c740d1b23c834383daf4c131dcead0ef669764d91649906709aa53d41454739f48b20d7a0eeef2f4f3354c340d8eb1)
(k 0x46ce756af4c33242f5dac72a4ef04158ead438c732517365629f))))
(b 127
(b 84
(k 0xa0b2432d5a7ca368325c1155a59c741957659b6c59d7656a3a659828d8212cba09144252e65384c741d5ee7)
(k 0xbb2340c628abdce5997697196ad1a4598da578a25d8aa348bb2147b2bdce0bb5e99a92a16e707c9edceb33ece146cc32b4ca9d))
(b 107
(k 0x1b6bd3cc390db479b4533bcbb144553843c93a08f5db4ce18ea12385356d82cda69d23489384c7325ce651414d822a3e3a425b6649de1eed336cc9384c773a1cb1)
(k 0x11d11465274e72f4779aa5e9f2b111d9d9c273a42638ed38562176ab2cd5f166619c29d0bd4eb9c3ba426190eb17ba34619624b9b68b8c25d9c2648c12ccc32ed2b42d0e9f)))))))),
(b 178
(b 111
(b 168
(k 0x4ec3f63676cf4bb495630fb3b542105fa65a7b41485231f67f9de819da869463fd3b535553b53d434bf2ec6f9dafd28e3757)
(b 184
(k 0x23703142fb2fd0d3dd3d1f67b9de76a1a166e537cef434bd2a52a236df3eced508df49503394fb79a1cbb)
(b 200
(k 0x152ff4fcb3374cb1fa93a2ea1a7a412ec5f888d8c6150a7a590ed2ee7a2fde63b4a924cbb0c4c75081ff9736bb5fa9d)
(b 208
(k 0x1277da427ba067fb4c3cd0ec79de5f9429e9bf354344c4f34ef5a49c3694659bf489439274e976ed)
(k 0x21dbea14ed65055cb35950c9c3b5433750c9d90e79b1f4d043c45be99a36a8a8620a3e7b9af0d08dbeda6799ee6f9da47cf72cc49f5ab5bb50efd)))))
(b 117
(b 96
(k 0x166ef4354f1f68da22f311b25cd344682509d6e5)
(b 72
(k 0x1e6612ccc73bd071d6798926a97a7788d9e69f26cef1fd3f30d0567)
(b 60
(k 0x4fed6a1eb5234f449d3d79943413743be5a869da729fa84d3c55cf230a1250a4707)
(k 0x11a44d051f26cb328c395067994277cac5482951a3e59c1c8f1f672a9e639de84b5c1d6e53bcf34182cdfae530cef2a4f34b9ba504f346844984354f3c7d056748d1641))))
(b 99
(b 121
(k 0xd7274591c48713a6b89d1e836398398a50f4f216a09f691a56dd23c0928716471939be93)
(b 113
(k 0xe2ff355133350937ced3cd031217f84a18a74ef)
(k 0x41dda4d36424dca55d337695a873bcb510748e427687689b4135c6c9be5928c71888ff3b49f4cc24cbadf2b50e20e4995afb1466ea9eed4cc7169af503)))
(b 129
(b 162
(k 0x3feaeb5c6d333ad2707db54836b87daf50f4f1c421cf2619266596a5d966639277294d7fcac09372a0ec3209aa2c8e341)
(k 0x26cc3534638e2e544d2d29a96a0eaba7a61c841074172c24282717297a439869e93aeb0714e818a35133fd215e9ae11a714b4d76a986bb))
(b 105
(k 0x2424d8e2c7091c85be37976879fe8298e14f82c9ddabd08263b0c83a069e9e686888d04e27eb54cd14f93a22126872f4412d4d92ccc3a69099085ed056753d234250d3fe8681a0ee5)
(k 0x24c970b39da125da0c2ce4241a067e9f65dd3d2b))))))
(b 194
(b 200
(b 143
(k 0x26711111569b24ba065bbcd1f11723ed310493286beeb11749a868d966799f27fa06fd143568c32cc9369a0709)
(k 0x69aec819ff0f0ad18e1229a81a86ad8796ef316e819b24e9427f89d1c5033fca11fefd699de75a1279c6c7e9fe9ba5aa1a226ca1281884b3ddecd))
(b 189
(k 0x1aaff879de6f0d57f8cd779e70103bdae9dc3cde90aba5d8ff3bcc3669ef4f46c549867b9b22c31179a42869f22a4bd285be6698e31cbf485df2b)
(b 79
(b 165
(k 0xcb2ed5711fadaae1e6c7334e56b90b334f3396bf230b25f90b6a93a6c9be669cb4f)
(b 183
(k 0x2567793a72b1c5096e4ea36d92367f9ca778e2cd142389763e92e20b1e5693adf)
(k 0x72afcb33dccd11b9b9ee46df27789dafd8937e1a970ad5e9be5da3613a93b06e546d7e66c44236d97c81e6590b8532b6f9fe6689eb5d0d53cfd0df86a4b5f275eeb7)))
(b 211
(b 143
(k 0x66a4c532f49f25d0940c20d096bacc126bd30e1e84a06ad32c425968d9425696a5ba9ed31668fa8628cb347e5640d2527d4391892c0e9ebf)
(b 125
(k 0x1ee8dadcbb2fcb3285032a44cd6e5098686bfd090895f9066b93a4692eef)
(b 129
(k 0xff12143d764da4a899bf2b13a096619fe12e4e562c9431b35501)
(k 0x29ebf0bf79a4a8d9ee3070b46e06d54ac126c36b90e4b843b74ff5093a81881a226f4ed0b46d7e0619393659be50317691c6d6ed9021a937cade565d97e59812d7f2b0bf2cc1725e56b78da06df))))
(b 57
(b 244
(k 0xa1b94f713769a863ccff90acd17084c85ca7bd350d21a66b7c354e5a7a4679aaf0321e4f5ee86a2ea1a068fa127f9d71b)
(k 0x12112b90a36f745d0f44d0940c5d9b26196e1532b6fbe40debb46cc3699b2ff0a7aee16758d78db5417a9d75a8691a422fd9684a36e5))
(k 0x20690a0c6b1c50d2749f18e7c97a7f986ad049b94bd3fcf60bb7f9ca93389aa4fb4c126296b8fa2090e10fa157d2a4eadc3950a6aa365b97a38a1abf))))))
(b 186
(b 200
(b 72
(k 0x7cab48f97a1dc974995249072ab58e758e52cceb5f99661)
(b 96
(k 0x3943d3751b1e442596a7d5d67)
(b 60
(k 0x4242859384a23573f5ad0927e8f265a778762c5b94269a126597f63093374ed2a4cd24849adcc33c9665faae425975f)
(k 0xad63814cb06ca9254b33747933c7d19e2994f81a220fb633ad2b4f54f46da61babf62ccb1dd1110947cb3269bad324ebe291265b92e969fa34d577599e6e824d8e7597a49092dd33ebe91ace41))))
(b 208
(b 167
(k 0x3b50ebd30cd725ccd2749697a6199a90a84599da63a3e66adc17b1f2ccc790933555434fd1f7ea12d3)
(b 189
(k 0x87a4a7da865ddbd6316d86a872b34ccd)
(b 211
(k 0x5bd474c52534c87a12a1b94f93b59315776879c7df277cac1773faf86cb0d0e2c93b0b)
(k 0x12f0940ced3e4b70a16392e4996e591da9d0f98b9d67da1e729fa76a1a1cb654dcef2ee1243497234b71da8494c47d0929afde781))))
(b 188
(b 216
(k 0x2cc9337430cd65d9465992665a5c37df255d3b2ae49d5447de7053f5dab71059da1a0527f3e53f4b54228d3f79c4424d768fb0247d3b7c9fa7d876af4a182a5ad3)
(b 224
(k 0x176d937cfb3950d1f286a1e7da5a77cec31f1ba2bf42ddbe6c97e8898ef3)
(b 220
(k 0x5ea1c8a3e882ce9afad1433e526968fb4b4cd3b67e51e3cdd)
(b 212
(k 0x7690f9356c4135c0b35b984d32c90e519afa511b24e9251a8a998b7434efb0e3cdd)
(k 0x3cd554dc5362623f557c9de29b3f82e3d0d0f388a1a1673b1fdf250cf982879c4d0d3e4ef96e9496a0a9094d4b5054844171679a5b3bd2d6d45)))))
(b 167
k0
(b 184
(b 216
(k 0x2ab0f55d4723e87a5af30feb7aae8584d2fc83206a14b4d722259a5c47dda79adf273b)
(k 0x40dca6a9ded083d4b53d43dbc5961c2164564cb3438ccb264524daf6726e7d8498f4b34399e6697e1aafb3cdaf57))
(k 0xf92b5033eccd25c7f284bf0e259859d547d1c52e2093a21296afe064ed2530cdf354cd43e2221ee542cf969d7c87))))))
(b 202
(b 200
(b 174
(k 0xbf3fd570ed4a9a630d2d46cc7509665903fd4284924bbd2afe711fe3caae9d)
(b 129
(k 0x3ec4ad07565fa354ff96abf0f17683a5b1f0fb6a9fe5b99e4e9424d98647cff41c9372c5c4defe8499e96a765560eb5892d659945d2d5356b126309c5fb1b)
(k 0x7698ea12cd0904793e1e8d9babf3e49d09fc6d1f3e57e0615f9c4418b99e4e87db54cf16446d7e59bbc9d3e65a9710776a4a29afd275593e6360fd35976f92767ec6c4997aed32e2eb7)))
(b 188
(b 183
(k 0x3fda6b3049b94f73fda6619e650d6cef3e46790ec7b7c9e942669ae5d99e2f4b330cb73fd3d33ca14b5a71b)
(b 189
(k 0x37cc711a569e7430a15e98e870df799f2284b377a5c1af1b5e986d3)
(b 201
(k 0x4fd293bd053ccf90b7c1dfa799ae5d99f1b)
(k 0x35d073f63759037e36fd2ed6e5f9af4d1859eb12cca9af91ca1058d9f249bf6b2b8a267f85b90e5e986fd2eca135da1a68df4150f3952918f5adfa5dafe75c6e7ad3))))
(b 168
(k 0x5bc4d093bd2139455dee509da72c3cb39debd877cb6de98a664a6aefb1213fa5a3fcbf4253b0d37fcb53f4f533b78ed2fd550d92cdf721426af1b)
(b 208
(k 0x406666fc5c99a9b253272d3bc25b05c9a1721)
(b 164
(k 0x96b5c9d1ae4ed5c8765d871268f8b2237374cc59cb4ef6b8b74b50f7f0eb94a769fa16a1a269ea6e1fd0b2de3e1770b3ce4a1ab0b37d3b3be5b5f)
(k 0x12144499a229d3f4bf12e969a64949d47d2d3fd0f88d7c87))))))
(b 174
k0
(b 170
(k 0x60c3560690b423565b5b29aa7942968e53bd4f909f28697f6b1ca7c8b750cbf77a1a166ef434f9396075f059c85ca868d97ca5a1f272acd334147fcb4a169848646c72fccb3e5df2b)
(b 200
(b 179
(k 0x15516e599266997b6b374ff6653f65d570e55f9335ba5a5d9fe61841af4b3394c32dd3d24da75b)
(k 0x27eb5a52d350d5b40c4fdf6669da79cb53d0d37f937126599fed340cb7729e66aa7b253e43567e61a121aab324df27f849ca5333fdcb17))
(b 188
(b 179
(k 0x1a6933deab970bd8fdbc2dcedc9a937f0d328d7a32f4334d661db8f949a15fe66166e53ccdf3dcbb30ec22dcb337cf7394c327c97284bb2fe7f6b)
(k 0x105394f9086adca1768ed3fd2169a5b4d0bf2ddda2c6ed395a6869f33305ecb4b7829e608351926b74b4bf8685bacdf2df))
(k 0x12511f8db0e3cabe65946b1c1c167558da2692d5d7f0adc1551909da86a6216f938fa1f4f)))))))))⟩,
⟨(b 62
(b 120
(b 188
(k 0x284b12a4f9082cb5667c9be1528f76a1c909f210677acca92c65a990fd879fe7b9de7c8df4b642ab)
(b 173
(k 0x5edbcd5252779bf07324eb53c76a528292d2fde66f8ab20d92066c15332d49ddf41)
(b 183
(k 0x6fc24b309d98878aa4e7212789ceb32be0b393ad4f)
(k 0x2df054ed313ac37e621db375345495e5599b2da08ed3ce02739f31f0d13e4176a12bede789ceef3b662282e73c4991339cace0a1da7cc9e0317))))
(b 108
(b 144
(k 0xc72fcef414bd3dc31e627da0a89a3e7b9b2fd020e0aed8ca4e505013363e0bf8299a7714c8731c4c50a6692a57a5e2ed11fa0e168c14c79ca9e839b321)
(b 164
(k 0x346729493e779857f)
(b 149
(k 0x1a24749ccf31ce10774c9fa5590e689c263acc46712aa9f24c90ec90c34a9c2549763f5922e542059a994cad932309dc31a1da283)
(b 159
(k 0xfb594d950c5d9b2871a28b8b33be3a93a5c56e567b9de1df4f7d95721)
(k 0x18f053dca0c5d210d1829fe70a1e3bd329090e306fb075829f63092e43a0c0eefb689ee4a9c29936566256d53dca7a56ef505572d)))))
(b 96
(b 119
(b 167
(k 0x2672b2f4a339c699c2385a2759ee4ca42af03bb852d68a1eb9a4299932b3)
(k 0x799a28ba84f734cdb0e187a127cafc3ce56878f3849568bc9d0125a8ba1e70a0227cd184a0c4b5e67ba1236e1e68a428bacc3f57a6ca02e70d17085dcccb33457e1b287a862eef))
(b 109
(b 127
(k 0x1dd2b0739959a5e906204bd3b93e7092f052ece53cd01)
(k 0x78aec7b5cc9517aab39d012043ed7a7799a508bf72a02879b612d4fa3e90e25e60eb6dabc93284772060a5b0d37997e3f5ca909c2669b62f48336cf982ccc2857a73862142cd3ccbbbf9c299))
(b 115
(k 0xf321cf125d212642ad7e5dbe50119a55a5a7c9e2242df5da02a1072d0556579a24aa0212e68abd2182b9c12caf07926242f75d942d3)
(k 0xa10ab34d42439ce80abc2a5e2809b24f9de689ce20465508a13bd3355afc439563cda6688f336cd145de21dc832a4ef37ca3345f2bb))))
(b 84
(b 104
(k 0x1265e91e5d9067c9aa59952fd37c34cc720dfa7d9aa779c26ca0e17abb6fa84af0bd419422795ec9)
(b 118
(k 0x41db6df2ecc34049939c30d3e4aa0a73932b3083a83096d899739f280abc2ee6276a029485eb0d093ece131e0a838e13ed093b5a2a1)
(k 0x17b411868b98e6f896a7d767386f9de64dfc466fedb20ae74755e9923c192915992b284df3457a212c9264e7578fd28576a3)))
(b 60
(k 0xa13aa542852ab934d01)
(b 48
(k 0x6154a3ab91d49f204bd404e71fa1c859c1cbd73a02a317a1865ca4cbd2350651887a3a4f9dc912548d3b4e741ca3649432343ccb64aaf4ed23a73ae699a82959da419dd7eab)
(k 0x1d552950a15e92ae715e3f47905ebf5a71d3849555aee78a0251905254285824aabcfd12a5e98ea330c5097e648933ec8f28d072cdfabf92aab7397265)))))))
(b 120
k0
(b 74
(b 108
(b 183
(k 0x66ce54f3950f0c76b906709ef2b0d12af2e4e4ef2ad4f7899a18f3973bec325e2739c2619f305)
(b 127
(k 0x1053ec505074b6a64b87da1686ed20a959f71349cf13e4738a0d4c97769f67cc7d012829f841d05397690e7c93349de255d074e5ce5fe0317)
(b 162
(k 0x4acfb4153f3c4e532447df682b9c8ea56f90a16697a599465499270850bfcc94158eed)
(b 141
(k 0x10f4052b4a4f7139779bb05)
(k 0x20d32cd2cced11793966879de96a84c950cbf0d93b877cb4f95e9da3b59216717324f93b4dd4a896c3d1d1aa7299a76c5d073e5427bcec6a9da5f9ee7786cb5cf77ca02bb)))))
(b 104
(b 84
(k 0xdf0ed7e9be649de6a92c4a9fa769bc5e9925d9aa389c2699dafb)
(b 96
(k 0xeb77b1cf913ebf0e52799a298823b932c305092c77254fd17c6228882bd)
(k 0x1929306c6114c4ad1d498fd46a0e359ce1cad33b5061bc9f3ac892546b234855f904036c77e864bccd96b9ee759c227d4318e773857e192448b4bf2ec6f092599847ebada671)))
(b 100
(k 0x1f6bd254639f695906d718e1b6853449f5da0a72850b4cd15f85d8453b30c6f3957a9d07ea7d763ca0a13f0709f83a56fd5e9ae87)
(b 96
(b 113
(k 0xef0db4861278a5a698d97ccc4f324244d2179a3e879c27786cc84d13dd1f7ccad011b64089e7c9a6799c235cdb3e4d13bbec6d890cad417ca1e809decd)
(b 109
(k 0x61cacf30e5259e6619f679121959f668b5d0112b619a2809f69f0e19d9caae84bafcd3998e212ebf1dda22f5330503bb7e1212129a85f27b9de879ca619b6242bd69a02cd)
(k 0x429429694d01424f92041f6eb42b4c1cabf98a0a2fce134cf7958709dd213e4d366b0c3ba129c93e619e64a81ad86d937cd327c0bf173e4ee394fb37e4269b3542bd)))
(b 94
(k 0x27d1d41566612f40c33959b5c690617388392aa15e98e255761e4212776ba0e70992205074b91a6134c512556635152308a15d9ae6999227230a42d73dc9f4156671)
(k 0x176ef0769dd2121d4220af421dda1be87549f235c713b46da0a6ba1cf9599ce8088e9ae4aa0e3565c4b964e71da54a12598921e40941d17004051a8a21da7daf4c73845a5da1d0150b04d3))))))
(b 104
(b 72
(b 95
(k 0x17acd384d90c976a4270a2e72a86c727cb33dc50de6849c2759eebf07295e496383c92d7a668f9395d6d3)
(k 0x2fca10a93199a9086cd05f20eec712dca1a6f93cd09284e54857a830fb2b8c69d9f2668960b931b4d5e7297ab30bd6997e34cbd33521509c2e71d64f96624caf639720cd49bf425a84a52ed7ac9))
(b 149
(k 0x20ebd1848d2fc950a163926469b25cc7431c617e9125d92a709ce0619da6c955f90450d06648c920ceeb1012d8ea17e9be649f687)
(b 193
(b 84
(k 0x1e6fd3e4df384c90bb6b992fb)
(b 66
(k 0x1c2fd474d734c474e5699ce4aa0c7ba129d9ca5d92abf12bb29218e97637e0e5caa6a1)
(k 0xa14ad434844752b3850734cd73b84b3acb92f5433255348506739041fac7729b2779f27090790ac43b986669f27297a3c9a69d)))
(b 61
(b 66
(k 0x41d2d1ce70a02958e7649f3432843952da0a4e808612eca139e621666128656d313a6494293851c1dcf21)
(k 0x358c2c92cc9326c8d23c63aa6a1966b139c1dca6908f269a7477872a1a42186d3324e12fe5624c771767ea42bd0ee4f91ac939df635cc934cb33844c51fa1a2ebf2e5ca41))
(b 215
(k 0x3249d39d072c41b317509f27e8c3708d7474e7274e12c4f741eca384c9a1aa6166f931ca13dce12ee4218477324e707417afb8ea56839943ca75a62f)
(k 0x1074a52704169a0f1f44c3e53b39df696a031d))))))
(b 144
(b 108
(k 0x7db5ce14ec3960e7dc7ccd13b639b2ae9da4cc955e840984c32f43bb34af68c5c7d917312fb574e1364af3de72a7a0f21)
(b 118
(k 0x709a2af23cd72fc4ba42a526293a3a13bcca1ca58b85290f3190a0ea1)
(b 96
(k 0x1052a41212859ad182acc084b459ab328ca9829b24f98eaf10550936242fb379124f98657842496bfa949f30c516888bd050755c9b30dfa4c52abd)
(k 0x3dc794ec9f394bf2045e93e5fbecc32bc21da210e6f2857a5fc144ed7a27e0e95))))
(b 84
(b 107
(k 0x53d7398a0b093846d9c4c92c52b3c41e566789f2609411e49d28e12d134d01)
(b 161
(k 0xa168af49731c5eac48f3249d0db5e99276a9423cc94f9aebb)
(k 0x20abd27482ac437d0557566c12ecc335c4eaaea092a20ea160a3a2830558cec30cd1969f2142bd324c351850b0d821dac327cf13e5632b)))
(b 164
(k 0x6b942208e2611865997619542579a230d3975a743bcbb334b330ac57f)
(b 154
(k 0x23e7128d774acdb2849535c8f16699a6218e59a0afb909ee76a9e324a10ef639932125e56b1)
(b 64
(b 108
(k 0xd182cb5de59b0cfb1217d9eead877c859a5dbe49f1063593e66a86ed)
(k 0x25c351c4ed24e47a84f9194107059c91763ce520c52b4e8209bb7d04f934ce25087da84df2cc8d3248326cd353dae0fb6bbe4c334e3ab9))
(k 0x2fc5097f6189cbed2b599769d3b4b90823b92e7ca42339414ad66b1)))))))))),
(b 144
(b 121
(b 100
(k 0x3b64ab71255bb94fb35c21eff455214a5133ed6e6b9bc2770d3ed6edf131bda5e83a96afa4a7da4e9e9a21dac952e2b1f)
(k 0x1410929fe989f72f4f56e549ca8a9b4232555b9fe8aa3c0c29f2b61e9894a5981256fc356e61a0a2ac5124b3a2a12631344491a315464498624bd04d714b54a32a092e6bd3cdab1))
(b 127
(b 100
(k 0x37d0551d4b13d4257e6f98659d5c72823643c3c65da7b9f230eb6c6c9f2c4c32ce7a0df5bdb5592a69715)
(b 102
k0
(b 108
(k 0x12f53d15054dfd5724b2eb3a0a8c831aa4930c50d45d0925e8247d055069e6d)
(k 0x6fadc37ced4951b2456e1378aa7a3153d66529b45053e529310b392a0a5b83353ead4dcbf8dd04c23b4426365996e949da52a63411da7c866be55a7b94b153cb1449))))
(b 133
(b 111
(k 0xaba7aa58c449464f11848f089cbd2751df68c96f21a478c2abcbd374cd7b4661f4f1e4728da8d9269491f24d3d3c9e2248c3151fe94a4a7d9f22de9f4961a1e495185372c4498d94f41)
(k 0x2cd524e9b410aa747962bf2b4598aa18892c318479052d667949df26183cbfcf933682c5))
(k 0x2367f36c46d46bf354e52c52934cc94249f30ccd50428e61ca59a7f88aa8d196d91e25e9f53d274147923c21ea37289bb951fa599b15505e2b3))))
(b 154
(b 112
(b 200
(b 72
(k 0x59a12db2a4c734412f0584aa64fb24bd40c4f97a98a12929f2d3)
(b 48
(k 0x1da9b94c34d30d35b97a669861a72f64c3c5993e2cabba6c84acd7e81884cccb32a49f6489b4a4b35256f1b)
(k 0x49da62366b27d5a6909f2dcfe979244a59a8492a3292249857d92b721509152648fa818cacd5697a16f033253e29)))
(b 176
(k 0x9f485374b53132e26ee547c1356e388ca4bccebe5891f4fc5b93e669ca94ccd25bbd2c3e96223659ca6ee3c8e353)
(k 0x4ccfb47d0f34c84a1e6985b9adf72740c23e4281adebb8bbabec92cc8f2c421ef36b9639366d6f97872cc5513cd2d51d03262bba8e81a1f6f0d3ae9f6a3a926695f34cf335e1e81e4e4f4f)))
(b 108
(b 188
(b 100
(k 0x1047698e64ddd27)
(k 0x9724cbd26c1a3935dc9d18acca90b2818c92ce429987b4f17e669492fd66186312ddb2234b72b5215e91b59d2753c9b40da255081a6c9768a4e284c940d8e24e972b49b3257a49))
(k 0x14b4c42fe8a79917689ae7b9b266cbd030c9895575e98e4154555cd72a9b32719aa196e90a6e154410951b59c72a8ea6414b34ce9f15))
(b 100
(b 188
(k 0x324c32a48f1663d8ed4fa067b9ae47adc2aab34cd1537a8e3b5494ce3636e3e7cafc325da6b95a5990e2cc8f1db1b4b52124276c9cf72a8a1accc935c8f20a76a3eaf9ae7cc9ccabd)
(k 0x43e5ec7852b74dd4511b6f846e0adf43c8f9785bbee4f5f17a57d6e61966266b72f45f96f29bb91e1db1b242df2cc8f1f6829da64ddea715))
(b 111
(b 88
(k 0x989adbf4f4ad271be50aa4eb14109836228cab309a5496632a8a2a8dad9)
(k 0x8dd2d2f49d2b0df4f55f4ac7a4da068d88db64c73454f1378da5e99a52b3a09b4958339d6a7cad6f40e4e4d9be8a8364c71b31c9b53c1b3378da5e94a66b349e8255))
(b 115
(k 0x10506fe4e5e47890c159393d3ca791ea993f1507a4da3621d4f939d62b4974851f2b042c6d0d43caa3691e2a6ad0ad2ad0c9723e0b41)
(k 0xa931ceb374db37c6d2848f294819ba4f81b53cdd23d52bf11547d055fa4e11b54afcf33e4dba09d60aa4792e81afcc748656b3))))))
(b 84
(b 109
(b 100
(b 188
(k 0x134035a2148264f876ddcdb34d7a53954204c3689a6639d635177d6818ced26adcc36894e17)
(k 0x1972365e9db454653d3ac4f8a5cf4bac1a4e3c84bd7afb2458349d451e46a1f61360d272ad3c651772f40753c2954caa5441557a048f23089a20e5c2f15))
(b 76
(k 0x8d11f5e9fe82b4ca12dc416828d94293a2adf0f3a292b7ca365ba12d911ba293e36a1252a0a23697959f6d1)
(b 64
(k 0xed050b7e0a79a766196ea5d3cf946c4f84fb46369f9f294a120978db460b410c3235212dcf96ca0a7b83cdb3193b44f92e48c6cf76898f2b)
(b 58
(k 0x20b412ef2b49ca716e61a5669a5ab7a127c8e530c09538d12563697aed34cf94258b4f10561b7429e3a0d95b98b1b4168218633a748d1ec9f18314afe12a9e56eb)
(b 70
(k 0x9425ddac52c419e56d10ba16eed06b1a8522eb45624f9734cc2de568fbb43cd2e4fb458a3288a42d3c952824e92add)
(k 0x414b129c06762962538969e1f68546d6f27dba0b835134591147120a0d6d1628824a94e0ba455bdbc85758f465))))))
(b 115
(b 100
(k 0x959224f9eeabc6cc74244269e93a364fa0c24e8d76a6c34e9e8aa0a35d0755e36df)
(k 0x1ea4f4f1b54120a5b93eeb10934ced5095a529e44f88d99cdd27c4a2c8ca0dfb7d3d1b504dd2aa74490833687a769bab1))
(b 111
(b 149
(k 0x53d3c49184930618693a5494e24926d911f4f93ac71e44b8c26f8aa718923ca4e1e8ce19ce34e94f53b4429f338aa0e97a8a9382371968a0cc727e56a3)
(k 0x31c2293e71926206eb37d467bb4cd934434d4e519c618ce125da28f853a56eb1b4611e5b27bc6c34dd66f92ea094a12749d045391b2b454611e5b2f9))
(k 0x49cad274a134c6884d9a29f1cc933ac793e55ac529c54868c14d931cdd589264a9ae4f98a3085899d462c869a144527c6c9a24987fb4cd94fa1282bac4fa8d4ec3))))
(b 64
(b 224
(b 112
(b 180
(k 0xff49c1db31a0a6cd3296a08ff58d4f82a4eb335c7ca1276831e6297bb56e4f9ae13e4135ce569b245cd4ba899a7283948a41978ca939af1b)
(k 0xd36bc9cb3195030d0d14ca489524f83e59a25514e23e4ff4b519434db49d030b787a4a6693ec91b6429523253e5f936818a8acd0326d6e66c6c8341))
(b 109
(k 0x1133fc8ca5e93c15253e51b1da2dd453fcc33e4cd8d9922132743d194bcc9494933fe0b411da3b4c3344d37f85fadcc925aa6a7a81a7ea2a86d130e363654946ca123df32b)
(k 0x71cac9f31c5f9be719d661847c9df27b9226392b1fc8934449d4186a068da7ddab70ff3ac8f699ee11b4fadca1355b21da8f27d2124d3f1fca14258e10982a854f30c7ccada2ad)))
(b 120
(k 0x2cd2f063b4d5a26ef34152759a974f3e51b2dceb08f63a367c96e5f9860fb40d431b68851db2ff13e69a7ef30fb689e67f9eea6a7ea4a8b1b4146cbe5672b)
(b 60
k0
(b 88
k0
(k 0x5fcac7d284d32b4618aad741c4fdbe2aee3156364adf2b70d78283eddd4f20c97324b33e62a75a3297a8a20884a6cc9484b70c9a7be4bb89a8d96e7ca4eb32968d814d3d456490653e4ed38eae471)))))
(b 112
(b 200
(k 0xed569acb31925e9fed30ad095fe9792e328821927159b3411ead6996625ed38d98686824bfd1d4bda70b392a5e415eddab7)
(k 0x23d672f0d769a7a4796697d3d190fb3b57a4d9fe11e54b4cc314f5699aed6492f2a49b4fd0525cd149e362931b15aa7a5f053fced0ed47a5e8cadd671d))
(b 52
k0
(b 88
(k 0xa12f51b2a46f8ba3d9ca48966b74ac8f96e5f83b67f4153cd747d7a2372b17b0544d213e566c5)
(k 0x17b2b1543ae562aaccb70c42dceb3f9b22858e6e85ba84c35488d87a2a9be96b8cdd30d7a4145052782a36e31ec71114654ac314d66688281a825b9da93955669d))))))))⟩⟩⟩,
⟨⟨⟨(b 109
(b 127
(b 194
(k 0x46d1337c8d8fe42a12f7092a057e6ca2e849bef917e4fa3612ebf429f25087aa54391048521cb12856eed08fa5e6e6d91f37d6e13e95e5d3b96bcc1eb1b1479ba53177684ed04f57ca42969eecd)
(b 202
(b 174
(k 0xa3c1c49dda99a3e6d8bf7d9c282d0529)
(k 0x7da7d0538ccd365290df90a4ea0a0a8ba5292be495a2e1419be5e3e9292b94bb445d332fd2d5646cab299aef37a08b7ccd294dd2d83b0653527275072c5434b6571b))
(b 186
(k 0x88d045be9e66c944ed418fbcc44682af9d71b16f8f9c6aface94ab7052364fa22768f971885206b72b)
(b 210
(k 0x4dd174a426e8fe5db24fa531b3e52f41c4f9da7c9f6828aa949331510710462afc8c495038aa2e12583cdd3348d474a5da0ff1b56c9f7da0b11)
(k 0x4dd0755d4f60d5f4549d88713b4393a88d6d6ba0a5291a0eab87dd6cf7102f95acf395ba563)))))
(b 123
(b 167
(k 0x12d7d9a64b96d250e1929a674a4e7eaa72924ee323e949a688a7e9f23a93a7709)
(b 187
(k 0xa2a071b4ad1f3350936c4950966be4d343c56e8aa9ac68aaae95a46fb)
(k 0x1f6f938509162388852ad1b2c4951c6b666892a14b14cc7daac951c4cda4899bccfb4f89dc6e12fd10979a2287a5666b8c99)))
(b 111
(b 149
(k 0x284db1b4d91556fc4c9f38c71bcc14eb6719427a93e1155f942df3dc8327cff1b1e671a7697a2a3693f05)
(b 83
(k 0x5099af94a51334cd93846fa067b87f164b1709eb1b09a96652718aa36a46f30313f8b6718db05)
(b 193
(k 0x48ca4e327d0344cd937c26a6d6a9fa509b2f93844f9fa48c812451b949f27187cc75bef30f9a0a5e95a2b05)
(b 61
(k 0x44676d5384df12a6aa4249942f943c6f92a499f2699aa50c144a5c26fa768fa1ef3)
(k 0x96f3155053343faa4733640c46d4a4e34ac96a395237db24f8e71b083799be709421aa811ed0f3343e63adf364e1229235d)))))
(b 135
(k 0x236d52449f3028da562e92aed13784aecf30816aa121ba5249a57051427c9fa849097ba4295a1e505634bd0943d213f6522425b3f4509fb2929ea0c260acd)
(b 131
(k 0x4fdfa88a42fb37c0367f4bbdd1328291a23031338d888d15f69d9be8b8be87a06898505f789454e90a1929d3330fd92a3e75a2e99a15f216d492146d4cd2927e0abf)
(b 155
(k 0x4ca348528412b22cb51adf3b4d3)
(k 0x21529154cd34c27dda96a4a949a695a66484ed16d9aa11be429254ad11424d9499da3ec37e8a88a0a854946b3a5421fb290418dcd94ca12252fb20cf5424b644a848d66be4bb)))))))
(b 111
(b 97
(b 149
(b 52
(k 0x79e04a145436e2e79a1a2060b5d3fc2c9be82cac55e4ea0a6aa29ef1b04b8d962829e6499766ca1b3b)
(k 0x25902871bc932447f2c446d2610d2237aa2408a111dacced41454f33f9643a5225d902589b48ea36959028f82849693125258be1ba44b231))
(k 0x86b7c1490e2070d3fcd9355052c96227693c6cd9444d541492a107f408a0bdd053ccff2d87ebdc87bcce1ae8db3fc413cc6d0c5052744ecf3a2a4e9aa9e95a0a8a96666d3))
(b 85
(b 149
(k 0x36c9d8dab69b6236b13f942d15244ecb6958fe36c15170ffa6a866da4e87a4a89824ac4a144cdb8bb647f8ab509458ea56e3)
(b 159
(k 0x48a3695a0a41b4c999472164a95afcb11423f53b2da0a6892b36b344ed363f51d49cb114d2b1fe36d9)
(k 0x105709b281c44f33dc0597092542718da3f90e3fcf733533214e31fe42b64f355c6c7f9ee79a0a3fd1b1ff05324f32d8f73fd054947ba0a5f9650a9d8559b47fa6292a3679a775b1fee336666d3)))
(b 91
(b 149
(k 0x929657e419fd3313b48a668e906509ff5b2767ba0a09589afc836fd245f8bf245a2419ee7fb8c20d42255be698c620da2d9)
(k 0x16522e12fcd906cc6e1a4a922df3cc9d21cf71b23cd23445056f9fe7e99218dc2ab125489ee3dcbf1432b2667ba22359933b6f82865688b7c636cbe47f91b70a2a5083fa77293dde6d3))
(b 104
k0
(b 103
(b 52
(k 0xfd2eccd11b8a9f26fa5424ae1429b2415da18d9a12c812548720c636fa8437e06709a246dee37ca176a1a91)
(k 0xdf8d99a590df7c9a63fa747b2c46f97669a1c2d8f3384f7454b2589fa91034cb2854e90e46d2a12914964b121d2255))
(k 0x2fd0af920cbb0953197e5090a4093aed0f75f88d97cff769c291))))))
(b 117
(b 103
(b 159
(k 0x494711ec24f2b3ed0a2a9641cd0a4ba046326ccd2248b2c4951054950222b5b4d5235bd5749d458d88ebf5113a5f6127509628522e5624e5b22d9a49)
(k 0x496fa370544cd940c949f64e8e289b4d3548c55434aaa1a71a2636cfe74895902a138515829292555349ce32a80c72927da31b3ec94c351312b509c2a092a8ac1492ed))
(b 91
(b 159
(k 0x1414151b48d3b4d4a0a2aa7a128eba499a8a939be829f69acaca0a1275a468ea2a49e567d9c6515634d5155ad535067711)
(k 0x434445f66fa46a144cdb3dc36e6e64a2250a0a7d9d3092527da3689b4c9390949c9f4a5b674a3671a7608ad4eb691ced2b4d48db8c4260a94a3692a572768a26ed))
(b 97
(b 131
(k 0xdf3f4dcdb4c48dc15173453b48d112844469a6d9a291bed0d)
(k 0x133769930501be9f052450a949f686909385151bc772671b0dd0d06799ca5dadb2226da068287da153f10637cdd0527693b0f29276a2a4e9ac6ddad1))
(b 85
(b 159
(k 0x1a26c8ce3fc6c1c48b6c99aa1156998a2c74f55062282b544963e84b248da469aa4e95899cad5b54d455062223ed50fe36b45494264a85)
(k 0x226e1414ab34cfb3dcd903fbde367d90a4460ad508569b6c1b224c6d42d1))
(k 0x7d8ba91284435224da36a39aa82976285f6e90f9204919297624e8146e12245f685)))))
(b 113
(b 97
(k 0x285c276bfc1db2d46942f31fc12dbe71b2446e2e7f9e626527274fd818b640e1a64b443cd1b76a127e9427fa1a0de538bb6c092ab469923de1a4fd42799b6d5)
(b 103
(k 0x7f8f99ad323edf264e9444d122276a5a6f9fa7bb6425b458894266902e3)
(b 94
(k 0x364469c650bcc215b284b6cc91c688a2e40c8d6c9d215f9aa3aab7bb548d866a74859aaa6919d23f897234c936cd54350388886a0c9732612d1)
(k 0x162ed13ce903fa6289a42d320c8d6a93645c916883fa2eed6da121fad364a24a1))))
(b 129
k0
(b 110
(k 0xdb1c5227091258906a91fc4489e35888a2491215b2a14247da121247da3681a4ea2965355082cd4c255153505f6d91a2834537d423120dda9f)
(b 125
(k 0x25676ff3dc914244d506d13243e4b66d85b13b7ca0a49165423691a48992891091bc5b6da0a0ee4928535265a27e9ee9f07c98cb6508a13e5b24893e11a4abb416dda7d8dea1063238de4abe652a9)
(k 0x997da7cd12a491)))))))),
(b 186
(b 242
(b 167
(b 208
(k 0x345df2d3b42852e4082ca5ede6b90e6195709)
(b 220
(k 0x386db1b3e4ed4a4ef1ca949a2669df010709f541389129d882cb)
(k 0x3741c36da6b1e9ba872b3bd294059b61d2f5dc4df4aaa996b6a6632e5e94d5d5316384ada8fa52126ed434fb13e7121cd517776a5a8684255293224e243b859741)))
(b 187
(b 200
(k 0x1c30f388b2819aa344a9334b72b5f686836cfa93254870928376b2cf30ab964411a61f23)
(b 156
k0
(b 184
(k 0x3861e90aaba112b6761c99a1ea395d5c537aad5c709553cd013ed3b998e14b5173ee8f5f)
(k 0x75ac78f61c222df384fb425d651acf574b439596509e684ac61075146cc34fc6fa0670c441fd7e568b64493e54cb50975d7cdd))))
(b 177
(b 200
(k 0x32e8edb3550f424384d13ad2f65a4688a9284c6c1092cddd962495675a22e5)
(k 0x3553b51c27d0653ceb4252670942693bc2a2f9a78afd1d7759e36212db80d54236ef59dd6b1adea7cb42134f85a3688a02f5))
(b 197
(b 127
(k 0xeb48ccb157acadeb392a91a1230d2b4056f48ced24709af9fc59d96b6aa684a02b7a472d07ccad0959f4af51e684ade434713b4fb4245965a4741)
(k 0xd516eaa9066aa5a21b014b5dedf424f550495aaaa9a46b7ace9683f9df0d3551b4b4f3426be13e6c92509a0884bccdd59deabf))
(b 137
(b 212
(k 0x3bd4925687a035544509076c4e8e2932b1663686a123e509406667f)
(k 0x1df014351b51d4f4ac8d9de899f290895cfd4f869fd090a4c05aa8dcb446d474af42b7a22c3b1e8092146d23b3a5e75a125246910d3ce668da8e7f257551de79cb6be3b4f94269f4d))
(k 0xa3bb51343533123a0a66fb137a09eb0911b3b52d4f9f27084ae26e120ce5434ad3e5961072b3cca0bedb277841927414052d3d6134d0ef878a7a467f7da1a8fa069695753e12d7))))))
(b 218
(b 167
(k 0x11f3ecdf1da88ada72ace9f40480ca48ea02ef27e96a033916e3957e969668e9de6185fa4d9a6a8ed4e5c2cb282a7a3a12e509bc9b224d2ade12e5f9669e6ea7293129416955753dab4e4cb09)
(b 187
(k 0x1ca6dbb52da0aa29db2d3142d110e55f83fafd2d63df632dda15241baca36f849b2d9b01)
(b 177
(k 0xf9077a8c9f3b4cd226aa6c9dcfb3944e5ea419de20cef42eaa851de80c344c65a72a167d9da88a02a0a843b5b2808f5849de9ca167d9961cacba0a4c59a5a4fa9280a72244fb27ce565a22d5)
(b 197
(k 0x499e68fa4259a5a3e5aa21ab74b5dedf30ca142424de6524d932d674e5f20ff1f364cb72849c250d404f577afc212717a9f64268241865519117592b505962135f9caced1)
(k 0x1b2f942541404ed256a0b2d671c2768f58483fd4465285f757212b7a0288b5c4b64a7da62a39da84a5653d2b868f960ced425111af01a6a7212bc1be509446aedf)))))
(k 0x2ae889774456d43e8255aceb79235be175362d83)))
(b 210
(b 200
(b 187
(b 184
(k 0x22f93a3a1c384fbc99e65939cab)
(k 0x3b5ad0c386966968a6d1d0712ae109570bce3675e5c86a3e68a7679a0e2fd174341657ee19f89120cfb9685fb448336d3b3cc1657e41b8636cb0a94388a4499ab1a2ae7))
(b 177
(k 0x3fc93114b4355bb3f48c20c49438e37f3ac38ce44c51f88aa296a7221e46266e12ecd125d154ed398db64396766a9d66d8832dcdb7084fb549339438a0da2cb)
(b 157
(k 0x124871646f079cce368a843d1c5991b6421b338da462cca9344cd2263ecb)
(k 0x46d06e53b4d53cca38e13b4d98da1a819d61da913ed4f3963e9c892c443666676ada9cc6eae0bfc7e22929251b0ff8fa5ab1b2ceb4e676d11da70a3e1335b4931147ceb454e746d3e39e7305))))
(b 184
(b 242
(b 187
(k 0xb8b855542d151698aaaf2111bb4aa257eaf330d56fa5aaac3c385973eccd349e65f9663eced3f90f3ecf33b6aa2ccf33eccd2a43cd227db565b47)
(b 133
(k 0x7bd1d17034b6e8e869fe79a37431fc8a86ac6cfb34aaaab8ff371557da168d84198cd5348ff3306abce8e8799b2d)
(k 0x1bef946cf3384c328e99a2e879f6d5076d35a2243491b73351d0d6f9fc599fe14785a36e17b81a637474cd2d40ccd3b50b68b2c0a999d45f696a2e868d53ce1e21f3f26e8bccd438da2a9f)))
(k 0x8bd5d6f4546ca2a96adef73ec92a1e7da368aca429a7f0ff41b649f6b9c22daf96f97e26234e05971fea3cb5ee5fd9b10f974555f94c2d6b))
(b 176
(b 144
(k 0x3965283604fb46c3be36489ca6f91b396529c9f7650d28d2522feb39244a53650a8d069ca633b)
(k 0x3b4a31c4389ab2d1371c6fe51aaa9fa0a5989db44a94153f375314f92d45d1b35d051d73ba48df3ece546e721073b0c4dd4e52d4c5b23cced574b33553b187acc6c5f9da70966e594c44ef))
(b 196
(k 0x11709dbbe2e61a0a90cb50d31e90a0a6bbe4c7a421d7513e5574ee2e79a1acb197cd92d5fdae9da42afc6c418e2c7a067099a72a66bbc4438521b2824e4a7dd96aea7a761be68c94829be9dc86c6e7)
(k 0x29a889ce6f9da1ab513b44a5ceb7c3c8b9ce768f33fd2988cef26af868a5a92a631747d6f43c37e1eb1b9e9e8d879b7d0530ccb3bcfb0e187a366f9da344ff3be767db9eaf2f)))))
(b 190
k0
(b 174
k0
(b 170
(b 218
(b 196
(k 0x474142ef384e58ba87094dd0d1837aa0a8e9be94be4356be8ecb501)
(k 0x9d9de9ba668084ed26454de131d2529da0a6186fd3cf73d5054a41beef379423073b5350694924cb7c8d1364f736cdf32e5b2b))
(b 196
(k 0x11b37d2d48d2b0e137e3691d344b65691a373b3a4969af054741a34738ab272a5a6b9d24a9d62144c9863b9668319c5b1024aadc34a847c8d293166499424cb548b17)
(k 0x1555354937d3f11b6c9ab3b24282a1a6b84b5ef23afcad17475093d5772769586f9df1d495217c93b344a1486467586dbdcd145d0584aff4f)))
(b 222
(b 196
(k 0x4b43662e94a0a5f9668ea771b11b416de909e68aa53090d92fdde414ff70a0666b9c535578b9f692a56b3a5281a2af9)
(k 0x14f77c15173dcd94a5150e792a3a8a83462e494565a0e7bf92636276ab9487ba7668a524953e134110d6199a709f25f846dda634ed4f14f7bbe5a25994351cb365d715453f166532b))
(k 0x27682a4a7c9f74f1f27bac214a9a2371750d2d4944dd2dc99e73baf9331b29da66530b27fabc8c29b233b5a27c8a7965677bcac2770968a367da062138107c96ede3799a4ad552d1a62e5be0b39)))))))⟩,
⟨(b 50
(b 242
(b 200
(b 104
(b 120
(k 0xa8c1d0d4152b10d7ba0a83cdd17)
(b 129
(k 0x10643d0c9d45ca121282a068ba9a7139c2f636799ee73c1c425ca9b9fe2767bb1c933ede71d)
(k 0xee64c1ca10c9a18285db8f234e7819c4a68a1c6d094dd7e86a3a739041df035fa744edbe5ea2e6c9ee81966619ce87)))
(b 118
(k 0x40ce7041a7ca14cb14cf63cdb104712fd07)
(b 188
(k 0x87314a1076b24bd438a921c7962a651d)
(k 0x8ea6507043d0d324b93a5fa061cb3b69c7c5f9a68693257a9a8b98b0511d599424a98a4153a4f8f791830cf29d4383ca75ce0ded0b151d18e5789e5e8f73c976872753337))))
(b 188
(b 104
(b 120
(k 0x6650d56d976b58f5bc53606a19de50a0b6b53c79889d9cef53dbe7f887274d57b9af2d)
(k 0x4353b038aedbe26b251d1049d0f396879cb4e28e9ae40d3abf1ea192ed4b50e4e863b7e06a12067f9e689aae7b9ca829578e8bf2843dd8e5fbcc8e8e26b90e4eaee9ad3))
(b 94
(k 0x2bda65da1c831769d304d70adb7d760d942c6d52a7b151d050b5cc2204792a4613348362896b44d73dd3a25a6b2ecaf284d74750eb3)
(k 0x97599840f33bf0661598855095e86b155b21c3863681854b14bb3442fcd1416b6b32683c8f6c52ed0e9d)))
(b 212
(b 104
(k 0x43c8cf31ae90a531b3b50509a4393a6b99269a0b3308d6986197a83324931dc82829423248d284e26b8ef37cbb18ec92cd0535d0e29a82b4d3b3b)
(k 0x3b42963a3c9ea3894214a4bc8daeb921c9090e6ba0a9d11b41e66166a150e46c109d935ea4ea0a8e91b48cc34fdae99))
(b 208
(b 197
(k 0x97314ed1826ba84c321c21d669d10e6b90615e8735d9235c1d0d4f54743c9ae875993a991ae5e8a193b055297e628f757b9c3263a31cd7324a130ced39cbb4397eab)
(b 195
(k 0x76b944269a8b8166dbc1c260b5d0305c2e7829da79d44424b331532479ae60a464e956182e1424ab43dcf47)
(k 0x2d6a6836e2ad747551a1c8ce747c45e1e8a835e9b5d2bc265ae6290e135566d93afb0db6fb3481a3cb505)))
(k 0x90acd8acd534b909a25af33250e25af762aac4c9a2a69726d9ce9494337059957517d94710955cdd8f5be0b1d)))))
(b 200
(b 104
(k 0x5f9dc4d39c285da711fa509769d117cc9fa8708d134838ea2ea1a6e50894bec6f18ee54dc93389ce1faff3dcc930ce54393ad3091c5ce3cc9737ea1ac5)
(b 118
(k 0x17f5cc9906fc6d32c518ae7)
(b 188
(k 0x69a1d23284ed030b14874373299474fd)
(b 167
(k 0x8717e5e9a66387ed6c8759a748f069cdefe991666989a469424cae423699cc9cec5)
(k 0x30dfa9d11743a3a9923a40d29a6ab286a2f1f13a2655b7298a7395b38d7f10afd2e6362b69d1651b1c4c522e819ee8f8f28739d5f37)))))
(b 188
(b 104
(k 0x315572349d26e86a0b6b53c18f6b6f9fac93bc0bbb5937068f08d314ef276d75b)
(b 94
(k 0x2ccd32ec20d665db251d1345da74439064ea1ac50689ee87d08a14e8bb62ad68ed6cd7)
(k 0x25ca13089f246b7a854f0a1379269190e26acd8aada3c46c9a438bf2f4bb69896a1d1b09a94a0b5b35d669d)))
(b 212
(k 0xb35490450eb7051c4d733ca121c23b5b66a742cb1d3d5434a5212cb042ccf28e92e8d94343a06ada647a8e24393f335924cd3a325431a682c8503ad9aeab)
(b 196
(k 0x4d8298a66a3669dbc9927441499c193a6b8bd26e9d23cb7a2ac1316d6e7)
(k 0x4b53727e9b9f6a39722e60b1d46d4359cf545420717534ab23b059f9ae7387ba4a4fdbcf3304e743cd733421e3e669af1596887454ef5355b39e6f4f))))))
(b 26
k0
(b 144
(b 197
(k 0x82abd154e45998e20a9b1bcd33b4f73f49f2bc955e97e9d0f76b92aa31a259a72528a550a82c107ea1cc5a7a82ab)
(b 167
(k 0x4e4a32fcc50a7a72cd689464a98ab30de5192a1ca76a12a52bcf72541ae8690b34d34eaf45090ea998a90a2a8ea82c1)
(k 0x2f62ee530435cfda79eeb78ab396830f4e41af39a69fa4e4fd669be7bc54812bc29e8aa957a4092a394795198a2fd8218efd254c555884b7cd13bc7e98a60bdcff4e55f31)))
(b 104
(b 200
(k 0x47426c824393a62857bcd92325cb091364aa1a3f52b335429d9e61fac73fd92ed1fa64a62849ee81a6e76862becfd335fe2349b798e32fcb908963972fd45dcad3)
(b 188
(k 0x48ced4b476bf4f71fa5f93a6bc0d433ac476ae27f577e9d6adb4c3dd23324d73f706c5)
(b 212
(k 0x2875b534ef3254721e849a68ba0676b942bce569992919ae5087aadcec2672150877d0d035f830c8d9237cc91dd0323b4d3fda6fb)
(k 0xc9544b951cd754cc53ad7f5ad670a143a0e1f75362a1a8ec8c285ae3f50e5f9da206fd4e8ef56c77ab67fa06799673b0fdad8b6fb628cb4f))))
(b 84
(b 118
(k 0xdba6d055735c8f3b437e5a6ba82389dab30d15bd23a0899c15da819c296a84c3)
(k 0x68aecc735cd33b44157a6ba566895eb303cb953e828af0f55b95b0c3b51eadaa675aaea3095aa4d34ea124a89b4acfb1bcd1255662a298a8282a7d1f4ac7934d5ec5))
(b 184
(k 0xd3304c31d06123d724da2a869a26195b5192ad741c3bc83254cd5995e1aebb254cd2bd4268986c5)
(b 214
(k 0x12b0d320a8250a9e35c6494261a42415a71d2684a1ca2ab941c5992ac51425e8fe578fd54d414ad663f5534ad1d6185ebb4e12bd4d40cd13bca0aae6ba56b31ae95a2a578a1bb4d382b0c9a9d)
(k 0x19a95b0cd32e4c1082ce58a4e99aa9a3c5098a699fa4e8b93f5da86d04304d312b24ccd629064aacca5474ed478d74fcd308434e3a26cb32868232dbd7261)))))))),
(b 104
(b 124
(k 0x24a669b41c566d52fcc332444d6e59a7e949fe1867d2cc594a41b14449114951c6bee1036add0d7081ccfae13248f1b5e6236b72bcc3435ee19ab734caf23cc930dff2b)
(b 112
(k 0x5b8ca29164af9b4490ad4999a709927106d699ca32d3c8f)
(k 0x8a8f0d5a783969e6d59912248451c43dd865b9b52657d1ee3194115762499a289922c8ca08f1bd6e579145922e879fe2be178d9b45999682dd)))
(b 125
(b 124
(k 0x3444361e769ee59838acd3b26dff0736c2beca598fa236b72bcca3fcaf3898624cacb9)
(b 112
(b 208
(k 0x5901cddc59489b4b32c469026450ff698ff59986650f642962186933e8921fec33e4ed2cd0225)
(k 0x2a2911fe599941fe594891212293084fa1a2913fcf938a4e250c34987cddcb157cda36c913e4e234c5481))
(b 136
(k 0x1c4a12046d0b2d30717b848c55f24a902b3)
(b 142
(k 0x34a0c892a4b70697f94276834d3c7d2542561a4c2053a0b882228aa4a8b2b3)
(k 0x76adc2546949a5e54b0cff3e411b1b244d61628d1ac9153dce34a1262834a4c9f2c42520586d134c498812dca51020da7493bf8618847125439b387ca74ff2050f0814ec869eb3)))))
(b 111
(b 124
(b 188
(k 0x24eed3fd254850f017b88da22a867fa663de1a21c651148f87a426f1275dd0e4e81151f0dafb1f1f)
(k 0x4951b4848724a8d85083fd22170e445afa1f2509b70a1e76c6eb632825469245c31b3ce8e0ad8da66e13dced37c1d1f))
(b 34
(b 80
(k 0x87b657f0f759a9edd1248f16243cedbb892b9)
(b 88
(k 0xa0b74b93647d124870873b8da1b5ba5c8e443a2aa79ce4ed66af97245)
(k 0x1736f124652ccb13741ec893f93e499364292220859922209363930d726d12159a2eb393e0ed36a634f71952282932849f2941b50a0b88a3dacdba87)))
(b 58
(b 84
(k 0x59ced775fd412456f41c59a774f39446dba4f947971411c812249464107283a366c89b91f1ba08d271d140e4ed47d1b34cf9478920b9472b)
(k 0x9d14f4982469eed689a4dd0d2a3256228d248a3c1a49323c89275da6e94641cd969837ac48f598e49507f4a9ee68a9e348af9a5462091ee7))
(b 66
(k 0x254dd0d3285b26ea3cc31c6a31da729868aae4275ba2bf4f3e4b31057224857da63fb8cd128507112b3518e42cca33691ee7)
(b 50
(k 0x125ba87344b320453d0e0fe9d53d2b104492043915249ace876c84e9027f08195a1caf688d36e852a1c9d599b41b4820994261a2a3eae469a8aafa564e8b30f6598de4ed4b2b1a541374af439ce8f)
(b 70
(k 0x2248125449b0c68972910bb5882466e7f24dda51848ae5a66ea0e16281598e42349b254816c88168946e709b24926599ba0f4692bc91295a287)
(k 0x11251a1cb91a4e32543e43d1a441518415c9b27d2cce7)))))))
(b 97
(b 34
(b 80
(k 0x18613ac3354873698a188b34f1aadd1248f0a5729bab9)
(k 0x24572719aa189ba590935c9ba71124cb1ba6598687061cece52e4f62cd2b16c9d30ce53550a10ee523c71528b92fc6d23cbb314c3379145f9865c90a389ba508e74799630d0e51))
(b 50
(k 0x92c3204d30c4a123c186a5a7ae4dd1ba689aa61a1c958f63494acb)
(k 0xb128c5939c8732c30d7251976439ce659f42e5221a4814ac59619764ad0e5984bb0cbb2cc28ebea7b45ce6e9b42edda20c5928d8613648b44697391e598d130d0e20e709aa529928f944b31a59655)))
(b 83
(b 188
(k 0xe1689fcc32448723c62986598f90f98fa1a3faed1ed90d34988f5999286838acc931294a43b8ca306f5f9c26192e90a4a364e13de1a3cd0d2be3ecb)
(b 202
(b 66
(k 0x1a34f3748f284e730c409c66e91eb31caa0a36b911b59aaecb)
(b 58
(k 0x16717425134948f4a41c367a09966e91f1b3943665251996768f672b0d1f)
(k 0x18a68902728e5599c6579b4dd21c8da9e59a3c72ae457aaecb0c32288db8ccb388a2a793a2625912451478c50c4c32a4d91c2cb1cab923cda0e398d3d0225)))
(b 181
(k 0x2baf93cd1b2c4e13b41bdda489665790e1f276d8cff384b1129034f39ccb)
(b 34
(k 0x212dd2a4f732c1b5da7099653dee53e1281b444798a53d766197265b641c2dd369965c90e53d027291eb3)
(k 0x549b48f394afae4af1024391eb332c598af658924797272a4e6528c629c6519864391e6e8af55d9620ecb21ca323d6655)))))
(b 188
(k 0x7bbe48fbb4e137cdad1040be5764992d2cc7f24d861772d47b64c925a449465f98a378e25990e3291e648c905cc3144454985106c8f52b8c87a42819fe0da99b0e1a0ff819a6af2fe3ecb)
(k 0x3449124caf28cc90c9799f2dd23ce32e43fdf26a9662e4b364a1a1225cbb4b32bc8168d3ccb)))))))⟩⟩,
⟨⟨(b 110
(b 72
(b 94
(b 174
(k 0xe13b4fb37563050cceff01105396fe284c27c97a84d045053346ce1bf8c23b4612ecc73656339)
(k 0x8ba7c654051b41d2b47c2b53e5899295d0c15b3b3ed259ca82838b34046518636325018fd4c4e6fe18ec9364b33be5721))
(k 0x59cadba9d2a4a127c4db2d014e43f9521668b508ba56822c86bf1dcdb284e147d3e48984c1))
(b 62
(b 108
(k 0xb751a149d2848d08db647b889c21db113852d3bd2b40418d06379c31b29876a0cad3ba6487)
(b 64
k0
(b 96
(b 148
(k 0x237013c4f947d19082ccd1bafaaf11)
(b 232
(k 0x153236889f2dd0531481bce439084ee329072855788a6484a827ca56153a0e5d934ae360e592a374141e2279)
(k 0x484dd24cb73c48d21c28622299225690e59a12790b72cd116e83b8dd113754f0c532264a137cf949c48acd4616e7b2b49114c832148708329a5a439e288d4cf229)))
(b 48
k0
(b 84
(k 0x12a4cf24b0469e4c1a9a9e808ce7587a12aa4448d905e98d665f0e1488dc853ca84196768a5994260e96a9e809d6a3)
(k 0xcb568a4912dcbf09ca8283c4452a114409188afc992dc41e22a132c52a30498be1badd3e649223b453494652cd2d424e113b768f648a0e6f9f7114854259))))))
(b 42
(k 0x3085f8dc4f304e136c83982a14148dadd01518d24291a568b26527c411434f8fe5b916236ed40546468e11ac54d0a4f97a3794d32b10a175808aa596a78a153cb136d014ac65add4687)
(b 108
(k 0x7cc44b708d375da4296e708ed4f95a43c6c7098e5691229e9ca83174fb949c9ba788c24682ec865327cbd4c90efb)
(b 96
(k 0x3850a4693e569071b1b68d9f288a025b966fb0d67091ae503ca34771b90a23753404fb6d8ce5696e91)
(k 0x13626ce12a4593ed1a791dc9f02fbed3eb7020a44832349b3945f3c8c2ad11b32536608fb20d5a5ba1ca3))))))
(b 94
(b 108
(b 62
(b 75
(k 0x1051c41b31d2f1bca304c2cc83669da3da12638416669791c834b8e50b03dce4833759a518a427ced25d066a8973dcfb3b58e61)
(k 0x46a74a93544e9aa3d98e9dc44e10394188520d525e80e4768d284e11b4a32b53a530bb779da368c656992f508dce5aa639ba51810ce4a31b471144134e83bd768db54c297))
(b 72
(k 0x31e43393d5112ecdd02e1a87a7a84a0da3e889ba6b184355764b8c29f09d3bf2e3b888ca60284ace253976e8d21dd2125c3e497419c31b3bc3ba42ccd8e720ef419dcc2cd)
(b 42
(k 0x85084511842f1ac419425693e5e9163787db1d52530bb1449e4fa1631c9f30bd428d0a77a363095297)
(b 75
(k 0x15506198d67b1bc7b84bb958e298c97d9da85266778aa14d061063d13cef3e49712b4d4f9bf9553a13f173bc973e519424c2cd)
(b 93
(k 0x832750a5319c6b18c08d0a728ce6a97a51)
(k 0x5da74c70fc2783a42a0cd513a1a49d468e50bccd0e4fb3550630c4459a2e6e8de6498e56890b1d52085ce4a2e13487ba146b384ad11a5e9867091b56b353a53))))))
(b 72
(b 105
(b 124
(k 0x2ed2125d053850914c770654990663404d5)
(b 196
(k 0x15312d59c64f50976397659c5c1953d536fe968c31b1f28d96721236829e67d8c311)
(k 0x47cd93044458e4ecfe7ca02305b24652546d210a50184dfc424c1bf99a739660e7abdfd7a648c44458e60a3261)))
(k 0x3edb24b890dfc9703d8a46e3492f3966952a132c19b2125cdb3d5112053abb26cc73243b89d1947727c53374d531d427a9c20f53d8ca4f1dd922ed0527d2eb3))
(b 96
(k 0xf64b986ad083669523992eb3214888f946d3b4450b73890c649727db6bb11b5698e1483bab48325d7a0a68d2b4db03173a5d113d5761e48303766a84db0eea792e84a4288cbc508ee408a5665d)
(k 0x6d9843c9065dabe0f5633492e41c792eab4f528ca139c358db28c515982f54683acd421ea610bd149e55a2ec638a23cab4657390235))))
(b 118
(b 100
(b 84
(k 0x15a510284531b39d094b52f839d6a7a025d101569b68d9ce2df1b4ee0e1429f32e5635)
(k 0x8dc1cb736cbf28497050cc4974951bccb9ceb40417f3925ca1405224da0e5b84051b48afc42adcad738d421))
(b 99
(k 0x5b54824bd46c3d19c5697a838ad6ca564b9e41132f048d92f4974cd273bcf27597471)
(k 0x3c9964f926db2ec5059620ea78be41824550f53e49adc710dba7a028d8ba738e22dce120c9349c1cc6a0885a2ad059604e9b06a94a12282415ea44f2ad)))
(k 0x6b2856353cdb3244f16f7dac6a7adcad404eb1425e9b65ba36549226195a8704195a36668549042921d010b234882973685996efb4ece546d0151ac413ecb334a925d6609562568c271)))),
(b 132
(b 154
(k 0x2368b9f6819fe5eb44d337c6fa52a3a367f88bccd1b3fd2d68accc73323ea8c2f73325506599b63ed9222e94a36d132606b117a1ef0d2549d5483e53ad13648f14296bfd5959992c5)
(b 184
(b 127
(k 0x142fb3fcf709754e6652be418562518ca4b92ab31095bd3352d7f57cff1ca9cc50c75894a4cc186664aac4c55994f03)
(k 0x137b0b550d40cc31b6b0a9b094ecd3059a3d8251ada7194e5ca8ef913b5dbfc266b15997a69a121f31534c614ed724a98af7))
(b 214
(b 169
(k 0x2f54d1297ca0a729b692d647c9432bf1d46c7bd35a281d1c536decd946184b128c95314c7cb8bda0a7bd0cc7d35034dd274eda333)
(b 159
(k 0x1038dd552d494c54a45e9fe6ca8f3b094b6736c49caa3abb152aa9d92a62ccc3dd06a399b2cd77929b27da3a0c294a0d6f3151d25666d1)
(k 0xff161819ee7f9b650a76628f7415593fcc596a7eb312d6c853cb5ee899ca13b1b4ed2981b0c3fc9ad3)))
(b 74
(b 234
(b 109
(k 0x69af4c129c425ca96a269fa9a538a17f96c53a14b10d34e9c484ade609465894e9da2abd92b330777c9629692a0c2b13952d4b9ea8187c914810d4314b54ed1)
(k 0x3e5a27faece537c9f142c1364c717e619f24aa8c25a9d68982a70c32f5061f315285a26498eb1))
(k 0x3dca34259934cc129c7c88bacca14757b49d3a5194f6f))
(b 64
(k 0x16695284c52a4c73441430934cd193ae4365766a94a729be6898a5498e6998626cd32a6a13241686a7facc36c5db7c9d721b268a4e84a0cbbc0cc907ca5e662133314c9740eee93acd6383)
(k 0x849a620ddc40cbb689be5098e9d23cc10bf6186881a9d5999250a557f0a94e92a25566c5))))))
(b 167
(b 154
(k 0x2a67112560cbd45cc3bfaf66998e9d12d46c95a9859c9706ccb14a356cb1)
(b 94
(b 234
(k 0x7adfc7d384db0c9bf942711665e952639c69d0835c92e639c2b1084af6fed310650a2a63962c502948b5f5c98a2cd82709a6a7)
(k 0x7ca1269c7577084ae53b46d2d38495af87b94eb94b4c734ce18ed6cc55fd192eeaa9c253840a9d7f4b58a4951b3852dada2b53))
(b 214
(k 0x274424f75984266ea1a5b5f104f968a2a71a9cd31849514e8d986968f9104831c4f5848ac9c4b150841c246fa84c931d2d309a6b9)
(k 0x306a12ee9d304a334d2706294ac147837ce2a130cb35c825d7262a2ab3384c74256269984a70508a134c4b8ee7c9a6b34e8e383bf8821876f57cc153b2e5196275))))
(b 118
(b 102
(k 0x38e5cf54757757c391d56f48da366421a99535be84a4646d5f1d5239da3a17f7ca12712e47aa5a7ca3a34a64c38be0d27)
(k 0x2bedfbfa5c410f5bf8fa38afc2681d62e952e5297a86a2125c9331738a3aa1037e02af45c95152bba66fec5))
(b 125
(b 102
(k 0x8096671314690e360ce254d8abba644ed015c89db0d231d5a2629b2719a6410e380b325fd3b1ee8ea768ba5a8da6501c1a52277094b5291257ba7631652991d50146eb75f)
(b 112
(k 0x192991f4413d4970418098691afc4a5d69db4c12952d6c72106950f952a775b25cc24ee0220c40d062ed6c9757d32b1)
(k 0x54d7721ac54ed2d3d5274749d094e3d8338846da2b32a58a7a97e236753e4ff40cef4a53b7f18a12d69bfcfb435327b9ca779868097ee3)))
(b 97
(b 216
(k 0x15b37d3b54d990b6d352d4ef0678a4694af6c5dfcf70b31d65a91a0672877c9602e3)
(k 0x274c55dd274741de992f5133fd8a3e845ceb83424d312d2ebc53b7f0b180942819a634d231858ae30689060261a464ca9c18b5352d173d58b5ed9929efe20669b94c33fcfb16301719ef37))
(b 76
(k 0x45f069918a69986e33dcadabeb9)
(b 142
(k 0x50966a730ca33249522e81b327b92ab118ec513a6297e38a3ad3)
(k 0x1235dc0d2d2be53c24424b9689b25f9a6ad95f53ca4276367898a69a02099779a783405731704c97e53b44db5c93a789a64a9c2f7))))))))⟩,
⟨(b 104
(b 120
(b 115
(k 0x38ebea0c8d0535d014ac4ef260832b48c7109fc8c8238b7daf673f47e81a6b8634f)
(b 133
(k 0xa130cf975d7d7b3d5535bc074f20a17cb8cdf435d7414040c2a129c93719de3266f8b9ab4f)
(k 0x53dde619a611f64b7ce13ccef334c375a7c619d66494f505055bd1b3ad014addeb30184bef312d42106f340d056a853df69da5697a85de0c34164d055bd2b48c799f6af8e295b5d92c7)))
(b 115
(b 162
(k 0x117424f929efb29edf0eda7a56ab994bdadf4329f210498e87dd3dae22841cac82d3)
(b 190
(k 0x34c0a2135759dea909624d0cda7a74ab97264a42710f541a5a2fa1a38a428b91a4e9624114fc3aa691ae6af842726b948d675ceae1be82a1e7734eded7)
(k 0xa10a17aa1295aa6a0a9eaf93434de62f90932521419043d542909726b9c49d9e694a2e6f8df90a124169e9d064d0d06134f51957e3d5429083b4ef235893a95)))
(b 121
(b 99
(k 0x64874c23bb5c24a3a650229dc3675a7412489b3926978363b87d93dd6669c4b1)
(k 0x54c0d063bb5c40cdeb109d619aa7eb4ce110a3ba5e3f952bf24c18849504b14ad5f7e9d6228c21bc4f1096f872c25fa77a52774acb14148259d5706c55e12eb2e4e2c9))
(b 112
(k 0x20a0cb33345f1ac77194710cd3adde699e697841619faa70a9184e24a8ca7ea5e53afcaf94e6b8ca09dc2529afbacef0837796669d5c9154d235bc821f2cd384df20cbf244e2c9)
(b 117
(k 0x979c49d1949f28c124a36b966389578194f538ca7abbc61141389624e94ee30a97992a21297a84ef30ca92547918512d9)
(k 0x12f32434dca778773c4a70af905d638bf4b164acc069a7c824ebacb37ea0a6b8e135c9f29dde8b82befd699664135c4d285c620d1739ca106180a9ed72c5b2c3))))))
(b 112
(b 164
(k 0x35c8d54c599ae974e4105666ba9c2ae715f9a63cd535bd096b984b1173415293650966eae34c72a12d729ede9ccbceb)
(b 154
(k 0x8119482ade25e79ab8caf50a0a5da64d882d5d6f23e669374148ca3649042ceaeb7992549c4135533d52aa7ac40ef4d986aeaf909114a94bcfd26cf32c69ed7)
(k 0x2cc48986599a6cd1f20a368b2477599a7050df97b5c09738c156655dae7c9a6166d1064a5d670526c2949b61b5ede610bf34e3a25cd3208955894e10977b0daf23)))
(b 108
(b 184
(k 0x62a36d1084cbd6d6898e71c7c2f57e55c4eecebda821f2fbaba54a16898e5398acd077c3f26334bf2f4974aa06d7)
(k 0x1a35faba54125a21fad935d050e5b3a0ad1ab98a031abbf4d7a7a72e7273014ac0c52f256ce066b5d17cda0a7d97e959c88bb0f2f66e9e51abef1))
(b 120
(k 0x1aefb46cf3194ed29c4116f91ace53c04eb3646139c082bed0f4af274f48d7b4e541095c6d134f9fa8f864a7cbf20c9305da09c695a72a182dbcc23bd058099a147a7e4dceb3)
(b 102
(k 0xbf066be52f689fa779c651a460822cabe188a297b44fd38c6928c57cb234bad86256cd272713ac3ae565919ab79052328d667504e6be97afda215f9cafd6651a3e6b9d701)
(b 100
(k 0x1aea1041649423f5ce91acd01050b5c9d34c9a142d757d2b3f49d78a02bd0fd4e832a5e99bc4753454f3f52b34dae1aeef3451f34c654147973a02bf)
(b 109
(b 125
(k 0x34d7a7191ea115736da2829a65ea527192a7e9d4286424e4ee329a6e7)
(k 0x47a02bf0bd22a9e6b4e4410035e2455f94214357809ce9f25404e37836db5e986639c6698a127d2b5ec413a8a78d6bd3bc9f1050925539788c1c252f59e0273c14eb))
(b 148
k0
(b 115
(k 0x20ad330c35e12668ca69a8437c1d6698e7695235da64f92e209d41f6a123e567a845d43930df379f6d727c51a78821892a0df829f76f9cbc42cea147a7301)
(k 0x4e5e28106c4134c3344d1acf16891e7193e808f930c3e5a2753b44bb9cd314f2ca56f140552bf)))))))))),
(b 108
(b 165
(k 0x10a649126c93331cc9798fa5f976d70c36cbdca12bccd052e423693ef3639862a4c33fd1b6c99afd18e4f8645073750d3913a4194245a864bd2e362d44e58e41dec2ecea5ad6c6397652d2e42d1)
(b 183
(k 0xa5b5c639fa5d9e67bacc1336163bbc879f69495e7e90a5db2446d76639927784594ac946cef192a79df7b0ef639674b20df6d1)
(b 201
(k 0x414973e4d10d17ca1e769fe7bacc3454b6c97a94a0a9cc6c17f578dbbc3cd3982905689de4f879c3d396ba96c9)
(b 189
(k 0x346ff932d4fd1f69983452f4f2fdde5ddecf73d446da26bd2c18eef829ee7987546cf549513689935b)
(k 0xb33e53320cc94ed4f1ca7e9f26890e769ee50d342767ebed923f66692a36689b220b1543eee09694b24d1439ee0ef7d9da99c14d73653b14b4cced8da269db44f74b876c6deb37)))))
(b 117
(b 96
(b 206
(k 0x79d0d13344f740c3650a799da729863d5032eda31b)
(b 86
(k 0xcb1525cd3154f7115bb9fa69e0cf52367a879c14efa1cbd03)
(b 74
(k 0x7ea5c54986689df43332bfa7622a6e8ad6c8793e50d3744d4d4a4bd40c963fa737b)
(k 0x12f34c97684d73f5030b3a19a6818d3214ab2bd03a6e4c21f43d1b264b5053d4a1c6d153f7068189dd352d554f741537456b64154d214c313e6197aed3bd39346f65d))))
(b 110
(b 72
(k 0x22b1b50d571e6508d699cecf709f81a86d1)
(k 0xd3508b6a1877a7d2e81892c14f740cdd4287eb94a13e4ef40e6627d0326d43295a27a9642ad1a2292e7e9261cb1b414c942864dd75f63d155dc72bf66650d03689ea41))
(b 127
k0
(b 100
(k 0x46aac8b0a19d75fc99fa4bcfdbbab681ccc459fa116fd1f4bbbbab6ed15b3eb32979fad7)
(k 0x1fa4135c714bc87a0a778e2329ee76d0c08a75e258f4cc821e65de25ae7688dbcce3031766ba5e25ea1388caf5)))))
(b 99
(b 183
(b 137
(k 0x1de9d264c914b92a76a49f6819e682b1cd114979a1e7da76a5af421d765b459689325b46b4e4e2b5)
(k 0x29491584b34956a4e98ed11666397b052aca49b27d97a929a6fd2ec3ed7a13b55902ef24d2f6394d3653b52d76d7))
(b 165
(k 0x106df5aa264e98ed12ed3b43c6396aa59464ea52fd)
(k 0x21cd31be7e992b2a0a1bf0f7ad343ed7a619565793346c8725dfa5a84faf4b310e4bb1cf52d52518e5eb4e0b3705ebccf93bdbe1768734dae14b5da1c9734dfa89887ad4fb46ccd31cd32060b2d)))
(b 123
(b 162
(k 0x18e59ddc4854b5eb5c27c82468c747d1b389063e8714bd4f90aac12f494a4820d6d331c9b24c4858e5497a972c9a22972155d1b10faba5ce2b5)
(b 110
(k 0x2428343c96a42c750c2b68390b4d29096a954d7db44bb05f968b27aa86908a6af47f3e52941a72121828fc7955c9c9ace2df)
(b 104
(k 0x25a8750c1c58f214a42f48243843c84f94b55f41829a3f90b1ce2df143879be81a5a29a835d85bd67639c642d7)
(k 0x835992d5793e5da1c6157c22d2f5e93ec195e71022d677b82976438bb5352f20c8b6b95ea3))))
(b 129
(b 110
(k 0x79c14df082d0cf75ec84bb10547d2d5ea4242a06a0a66fd)
(k 0x1668757c710bd439ae458e383166579777b0875d837cfb2d20cfd1d48b5e95ea3186167434b44157ba6ab6a5917215e81ee855e934af44d3b1215e9e6619f289b5d769d))
(b 113
(k 0x2345f1dc46e068312d4ba8cd10d17c9fa798fd9085ea349b2a4853fc598baad8ead19688a9d)
(k 0x20de66ab1d564fc0cf93449737ccd294a30a1bcc973f65a365f26882b6ab6f98e8d25e42bd11a7e9464e88a9792e0c346a749720da2b3)))))))⟩⟩⟩⟩

private theorem closed0 : ClosedState 279 (0x400040100100000000000400000000000000000000, 0x40000000000000000000040000000000000c0004000004000000000000000000000000) :=
(b 146
(b 144
worker1.2.2.1.1
(b 184
worker1.2.2.2.1
(b 104
worker0.2.2.2.2.2
worker2.1.1.1.1)))
(b 170
(b 202
worker1.2.1.2.1
(b 188
worker2.2.2.1.2
(b 196
worker3.2.2.1.2
worker0.1.1.1.2)))
(b 202
(b 110
worker0.1.1.1.1
(b 86
worker1.2.1.1.2
(b 206
worker2.2.2.2.1
(b 230
worker3.1.2.2.1
(b 242
(b 74
worker0.2.2.1.2
worker2.1.1.2.2)
worker1.1.1.2.2)))))
(b 186
(b 110
worker0.1.2.2.2
(b 86
worker3.2.2.2.1
(b 74
worker2.2.1.2.1
(b 62
(b 242
worker0.2.2.1.1
worker1.1.2.2.2)
worker1.1.2.1.2))))
(b 178
(b 74
worker2.1.2.2.2
(b 110
worker0.2.2.2.1
(b 86
worker1.2.2.2.2.2
(b 62
worker1.1.2.1.1
worker3.2.1.2.1))))
(b 210
(b 184
worker0.1.2.2.1
(b 176
worker0.2.1.1.2
worker0.1.1.2.2))
(b 154
(b 188
worker3.2.2.2.2
worker1.1.1.1.1)
worker3.1.1.2.1)))))))

private theorem closed1 : ClosedState 279 (0x400040100100000000000004000000000000000000, 0x40000000000000000000000000000000000c0004000004000400000000000000000000) :=
(b 102
(b 118
(b 194
worker2.2.1.1.1
(b 202
worker0.2.1.2.1
worker3.2.1.1.2))
(b 124
worker3.1.1.1.2
(b 100
worker2.2.1.1.2
(b 136
worker3.2.1.1.1
(b 94
worker2.2.2.2.2.2
worker3.1.1.2.2)))))
(b 142
(b 104
worker3.1.2.1.2
(b 110
worker0.2.1.2.2
worker1.1.1.1.2))
(b 132
(b 118
worker1.2.2.1.2
worker2.1.1.1.2)
(b 162
worker2.1.2.1.1
(b 92
(b 118
worker0.2.1.1.1
worker1.1.2.2.1)
(b 202
(b 127
worker3.2.2.1.1
worker3.1.1.1.1)
(b 72
worker0.1.1.2.1
(b 212
worker2.1.1.2.1
worker0.1.2.1.1))))))))

private theorem closed2 : ClosedState 279 (0x400044100100000000000000000000000000000000, 0x40000000000000000000000000000000000c0004000004000404000000000000000000) :=
(b 102
(b 112
worker0.2.2.2.2.1
(b 118
worker2.2.1.2.2
worker2.1.2.2.1))
(b 94
(b 132
worker2.2.2.2.2.1
worker3.1.2.1.1)
(b 118
worker2.2.2.1.1
worker2.1.2.1.2)))

private theorem closed3 : ClosedState 279 (0x440040100100000000000000000000000000000000, 0x40000000000000000000000000000000040c0004000004000404000000000000000000) :=
(b 110
(b 124
worker1.2.2.2.2.1
worker1.1.1.2.1)
(b 86
(b 104
worker1.2.1.1.1
worker3.1.2.2.2)
(b 102
(b 194
worker3.2.1.2.2
worker0.1.2.1.2)
worker1.2.1.2.2)))

theorem result : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1.H2 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · exact close_prescribed hq (not_goal ha) closed0
  · exact close_prescribed hq (not_goal ha) closed1
  · exact close_prescribed hq (not_goal ha) closed2
  · exact close_prescribed hq (not_goal ha) closed3

end OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1.H2 :=
  OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2.result

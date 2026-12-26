import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2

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

private def cellTable : Nat := 0x10b84c05fefd7e3edf4f97bbd5e8f3793c5e0ef773b5d8eb753a5d0e773395c8e371385c0df6f375b8db6d365b0d76b355a8d369345a0cf6733598cb6532590c76331588c36130580bf5f2f578bb5d2e570b75b2d568b3592c560af572b558ab5429d4ca55228d44a15027d3c9d4e26d34994c25d2893492411c8d462190a84419f8fa7c3d9e8f2783b9d8ea74399c8e06f371b0d4693419ccc653218cc4613017cbc5d2e16cb4592c15cac552a14ca4512813c9c4d2612c94492411c8c452210c8441200fc7c3d1e0ec74391c0dc6c351a0cc6431180bc5c2d160ac54291409c4c251208c44210f8783a1b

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
private theorem worker0 : ((((ClosedState 279 (0x400022800300000000000000000000000000000000, 0x40000000000000000000000000000000400cc000000400000000000000000000000000) ∧
ClosedState 279 (0x20900302000000000000000000000000000000, 0x40000000000000000000000000000100420ca000000000000000000000000000000000)) ∧
(ClosedState 279 (0x20800300000000000000000000000000000000, 0x40000000000000000000000000800800c20ca002000082080000000000000000000000) ∧
ClosedState 279 (0x80020800300010000000000000000000000000000, 0x40000000000000000000000000000000c24ca002400000000000000000000000000000))) ∧
((ClosedState 279 (0x2000a0800300000000000000000000000000000000, 0x40000000000000000000000000000500420ca002000000000000000000000000000000) ∧
ClosedState 279 (0x20802300004000000000000000000000000000, 0x40000000000000000000000000000100421c8001000000000000000000000000000000)) ∧
(ClosedState 279 (0x500a0800300000000000000000000000000000000, 0x40000000000000000000000000000000420ca002000000000000000000000000000000) ∧
ClosedState 279 (0x80020800300000000000000000000000000000000, 0x40000000000000000000000000000000c24ca002410000000000000000000000000000)))) ∧
(((ClosedState 279 (0x40000022800300000000000000000000000000000000, 0x40000000000000000000000000004004404cc000000000000000000000000000000000) ∧
ClosedState 279 (0x20800302004000000000000000000000000000, 0x40000000000000000000004000800100421ca001000000000000000000000000000000)) ∧
(ClosedState 279 (0x400000000020800302004000000000000000000000000000, 0x40000000000000000000000000800100421ca001000000000000000000000000000000) ∧
ClosedState 279 (0x20800300000000080000000000000000000000, 0x40000000000000000000000800800800c20ca002000082000000000000000000000000))) ∧
((ClosedState 279 (0x1000022c00300000000000000000000000000000000, 0x40000000000000000000000000004004400c8000000000000000000000000000000000) ∧
ClosedState 279 (0x1000022400308000400000000000000000000000000, 0x40000000000000000000000000000000408c8000000000000000000000000000000000)) ∧
(ClosedState 279 (0x400022800300000400000000000000000000000000, 0x40000000000000000000000000000000400c8000000000000000000000000000000000) ∧
(ClosedState 279 (0x400022804300000000000000000000000000000000, 0x40000000000000000000000000000000400c8000000400000000000000000000000000) ∧
ClosedState 279 (0x22804300000000000000000000000000000000, 0x40000000000000000000000000004004404c8000000000000000000000000000000000)))))) :=
⟨⟨⟨⟨(b 148
(b 102
(b 174
(k 0x45af512ad1498b9f63e9daaf48d072dc3e5053ea94485da8ba0a8a98e469f24a6021126d23516ab)
(b 180
(b 104
(k 0x57946fb1f414d465596b052cc2bcfa5f8e25590a5b9672d)
(k 0x3acf4af2d4a530c4b61a4c95626e5b519b407d84cb56a9b956e71f294a5a84a6e438d286a4225290bb50d578fa16d054dd295192d1f5054dd4a89))
(b 177
(k 0x2dc9b96a5592a869b451a5ca52b43e55a909634861a25b015048ba9816d7a52c24529165e93287be66e14b36d865289)
(b 171
(k 0xab435234dcc341c5aa5ca50ef87a6691932ad25254a8e5195a43aa62438b58cef41d37919214dc77ab62e2463f2154a89)
(k 0x11784a42894050341ce72941faed4048d44c8c4a61e5283e9470d455292acad979ce838739a4ab4dcad294ef3ee2e1566d2b646e5)))))
(b 114
(b 112
(k 0x1cc3b5223abc52502a94d1242d054a923090eab7077225233b537859be5ea5e739ca7c96e7d)
(b 123
k0
(b 152
(k 0x2b6125d26485254e71123ea1a84bfc4251256c144ad2a418a63b8fa3c5094ad6f51c1174b4868f170ee308a63783f14cfa4cccd12f9)
(b 122
(k 0x1d497141348ba0e6e717e127688493477414fa950ba8b8fa8082a9746978a0a14b94a6ebd2547d0ee34ccc737c8a0b7c4ccba29be4154ba3ea0a9bc2e1289)
(k 0x1215a529266a5a42aeaa2b0a52f94b405ee1ec34b8fa5e8593799a4e94c2412ead22c777c9da41894bc5051222aa0245be512ab)))))
(b 122
(b 126
(k 0x4a6169bc24ea55a248122c0899ba2c7e8da2e2f8b622506991f4af)
(k 0x58d7ea32cd0f20cf11a47722d172b4ab05b2051222e8b3e4a30eb094a8de3e96e4145691273a5f093ed174c8848d27115c9912cb7212789f64acd25b94d2edf))
(b 126
(b 112
(k 0x49c8f1dc99234f12b4bb2a4890949de0a7ca66db019c3a6d468fa41820b1f93b7cf93c54742d125b)
(k 0x4a5371ad530522d2d2bc1fe8b21d5a598ee8ba0a22ef948d154342251b0554b5c7508bbe4ff41445ab537488e53c5050db91a369bbe51eab))
(b 118
(k 0x8ba0b7d23235291b63790e3e62e45c14225fed715284a8c3c501235be1b66321dfe878339bc9122e2eab)
(k 0xf9559fe82a0c549f65ba8c8f1f631828e5b505533a9f225d1a10d1fbed2b31a8c996f8de43890ab272a92df45c87234ed4a46304abe4d25991e2ea5224e573b90a46bfd568b))))))
(b 176
(b 142
(b 180
(k 0x5b5192c4a72e9fa024c956399292acaf564ed4047d2d9665b876930558fd26b382596d46379325ba2c87)
(k 0x12983af4a3063c9e5e24cab28d7a5b92e43c14094c364e47a0a45a4d5e11eed42476a9294a2d564396eff11e4b92608f94aac934360e4dd293fc952bcb72cca331d16f7))
(k 0x23c9927442c8d4a4e5558ea78a0a3c5465ba2cfb39c829124e9564581f5de8b16d460f543e6f0b49cf13fdce91a0e9304a5aa7320c9d2f5568a9fa868aca3440a465eca47d2de0a879f6db))
(b 99
(b 197
(b 177
(b 151
(k 0x51a6e8591f2912baca16f511e51a5c24d5e549b65193a045ac8653e89055d6d471ad1f6fa66a6a5e8b926ad)
(k 0x21361094af5610e9094a49a4c830ca40e168494acd48915a8399651986213614495465ac24e94656a824a861b5ca3bc96f0d0ad4043a4aa6ebf0a34ba12449767d))
(b 165
(k 0x255410b4ad4a422e9f1aec64585a2a9461369a1552b4903bb7ce751926bf20e46c9728ec64595a8b889a68ab2bd2a39e16d500d4f95e7d99669)
(b 180
(k 0x5197b0917af54350105b5195ecb0ab28e12869ea8b)
(b 168
(k 0x5ba2e44dc413abd9996e27526225524dd47293ecd51336590d5954d7d90a534a927d716ac055907d6591224c831ac894f92e4c92a12a44dc5292ed561ac4b9ce36cdd272254709)
(k 0x126af2b48f282fb0fb55c04b7095559ae569cf09089a48db348aa49996f5146224751532945cb7869fe83894a8e025584c91235ab4fb09545a2eab1634fa8e94a8e12df)))))
(b 190
(b 102
(k 0x152891dcef2b48b28cc30f585952e7044bdd0b35946c7)
(b 126
(k 0xdf2a4832b60a87a2407f1716cbe5693257844a0c7722d52d70db2f8b63b8c6379163595aab25c2a4df829ee78a16a3)
(k 0xae8337ca301f8be4bb7d46549767a9fe8b06f5594631854bdc6345d121f9864aa7c20aa34048b265172adbead)))
(b 218
(b 177
(b 118
(k 0x1fb5c36e1e4266683b7cff3bc8f45c93)
(b 110
(k 0x3dcd532c1bd0235a0c9330c6f8da869ea49a6ea325417a9bca5aa8ba1a4c97e89)
(k 0x85a8c7730cc71cc8323c8908f4395e1ad3a4c946cb0852255641836e5289548fa0b74742c7736c8f2a546bd2f24a91e94a6e5da160ee44d7c7d12d8e93)))
(b 167
(k 0x11b6ba0e89af50d24d1708f27c9d6b98e65926ff1270b)
(b 142
(k 0x1294244790e4f93af92bd0d1265591e4393a84bfca311e57a667893e8693a13541a564aa52ab84946f7)
(b 152
(k 0x47c3c7fa3656bc4df4d48d86aab49f23c9d2a49394a828bbe408999af42f9129f23e528d9fe37c870fcff27c8f569cf090df4493a27dfe498898b8ea5189f28ca94d5ef0d)
(k 0x859ef013e5091468b84253255ab4354da4596e3ba8dbe8585d9ad270f22a439fea0a4a849e28581fa8c8718dbe8b93a22526fb)))))
(b 186
(k 0x7757a4c6b1845555e4f89acb3d4ad18e4393a54906389325680ffa597d7ad731cdf06c934fa242b66e659ce1f87a5d8ee0fc3190e5ea7c5544845926491bc6595a458fd2aab)
(b 168
(k 0x9f24ccb184a90da269b68d92e26e6d309cea30d719684cdcb635a1e8924e80a528a88325516739b6ab)
(b 174
(k 0x1332736d5a4e916d724e4e9164cb2c202878da2a49a12ab)
(k 0x49d0f48c35ccb4e95a4489336e465586d89c246db51996448f46b91265aec2a5ae4ca37375ebe41094cab49f6b9f60db272b443e528b254455aa5ba1b372254622d56df)))))))
(b 190
(b 78
(b 156
(k 0x212993ec4fa1e6d9065792e459093e422e12505f2268ef0f48d4a7da245ea825fa023e9f64150d5b9414854714cbb4be124148b2947d36d373edf2a3)
(k 0x13ec728ca93c46bc5cef48c4bddea524ce746cfb126579324b895966ab3ed3e5694aff09f2a5ae6d9f24b863a7cb325c8b3ec832a556528a93ed46f7))
(b 85
(b 102
(k 0x7d98eff48c2a5aef72f43ee123ec1425c5b5196b0b)
(k 0x4a4ea4c96e8b1461acff4f92e2656a56a1657051b7d3e4495a2260a7aa165a9bc0ea9f2a5be1530941417d123aa7c836b844a7d6a4b9094146b2d4db2a4f742d46bd))
(b 114
(b 156
(k 0x16190ca5315352d4cc1dc7e358ba418fa0773ed85f30f089968ba161298de951ac777caac3c902489323e912224ad4351b39e12a3)
(k 0x957aa665abe4ff46c833dca32163c425b8587a6f0b4a55584a2e869ee7e9eae7))
(b 102
(k 0x1093fcef5043dd53292dced0ca3b95e769463e96e4cb1c425e294a1a7b9fa7ab9cad)
(k 0x3fd5654a168b20ca32b4113094c9564b8d6112992a4b71d42dcaea31278287f8ce12a2aad16df08b569ae419ea859465a9bc1ea8b549068282a512d74c8de3a96a05f44aad2e212df36ca93c546bd)))))
(b 85
(b 91
(k 0x1ef012dd0b37cd545d59025c5acb5996e549766f96a26f5985822d3a5aacdff0905bc850965b942dd4657a1a13736adc8524c974e95305)
(b 123
(k 0x9923c1669965a74a905f4e93272a12a313293)
(b 131
(k 0x32d6685097849ee54a4634a2e7fa1649a24f1016a976f9d546952160ff4a56adf848ee8b952498a332ce778a8299)
(b 179
(k 0x42c9f022af48b4e8ea2f4aa498e64395a2e95234a243696a2e812e8920dbeb52b4872a4aa49a640decb5995a47816bdcff1d4e52f5054f8894ea168506fab53242d263790e05ab54e8d295)
(k 0x869e21688a7a9262f5ca112f1574e5526b2599b4154da28d0542daaa4a42788d2598bcbc49342c5d2a4b34c845a74871056aa025d22416adf4b9355f29)))))
(b 91
(k 0x1be890bb22bdce52a4b33fcaf1a4405054251249a944250d7b82de12cb7f9ca8287fb950139cc2215129d)
(b 97
(k 0x20aa4a1a434d23548b2eca41e2f7b8ab28286a8d29d20a86b7d1b949b44283dc8a52a14d225caa27ca526834bdd054bcff45cfb0694fb7cda17aab274bb0917a20284a8cad6f9267fa2e3493abf)
(k 0x25c9321c4795e5b97a4194a4b926752fc424b36b946498cb4156e147093fcfb32d0124d7e9912655ab22e9662687fa0cf74148f2b4935f86baccbd2b4df2949d32c479ce598d63b98e56aae1285)))))))),
(b 142
(b 162
(b 179
(b 104
(b 95
(k 0x46d1f4ccf727d3b2aa9ba626ca369ec5c298ae198de358f73f)
(k 0xdb37284891e41f8f67d5940d6f336a3e34a327d8951e5193ec541f5e61fa32319c41f95f45e3e9a93346de64ed3f3cca19f75f47e4a2f3375953541e6207d1fde6325d))
(b 106
(k 0x508b47b0892ea767a8f63f2743d53b428f2633dc9bac2799ea69842b64f58c9f675)
(b 108
(k 0x474492a7f8fcb7071369e6458e67d)
(k 0x23a627d9e62086a3ea2c3fcb2458e695071318f60eaf3284791f5165b8fea31ac0f23f9b9b27a83511c5f284495194c4759fb646b2869da3ea5a66f54283a8fcfb1ac471ed129f))))
(b 123
(k 0x7b3c9e6359328b2c4911177e9f27fa1622de69d05f458f67ea6e6c86b3cdea9f)
(b 187
(k 0x1f33b265311ac25eaabca7a4c92a8a8bb353ec5050a998fd3e5327a87e9f6973d62f1f02e96c3b14c991cc7b1ad2e459467d)
(b 171
(k 0x17532288c71f0b1c6d43aa8638f9b6153bba5cdb4ed279ec5c25cc64c93e3d8fa429fe22a952acf727e9212a7b224631fc79215271f67afb)
(k 0x45d1513145a2e4e9ee3ac44f5584951318b9117d8d2429f44d07d98cf745d5642932939ea4a8449e4953ed242628dc5e0e88a821fe793d64a46ce9454ff365f6d1)))))
(b 168
(b 172
(k 0x25a6b22c9128495265072d44b27c4fac51112d4bde66c8d29b)
(k 0x26e530d0f340652889eaa49f28541c3f692989d2839e64b5493a4f386a031712d98aaaa489d27cfd8695621a3e9c50310a348ea9b7992a7ac244393a3f8d64893221b2d4453e41962b7))
(b 166
(k 0x10945d7a7da6c5e8a2a5d4354d194349b8ba8e5b9f6d32748b90e4c88b819174250d28da70b09d84842c5c9d22cc64a81f5428b20e0621cfb43484a528b2dda6ff)
(b 164
(k 0x8742c17487245fe4f92a50c94f91fe48cf625a8e3593efb26c9d04461a7b85850bfc9f4381c61a6dc453ab7)
(b 161
(k 0x26eff4cd070a134cb610ea1254994660686a020978faad0d7fc5c3e51d345474384a9ec9b21cf9264d95887ca549926cf527ca113e4db650d8b87ca92ab265fefb)
(b 148
k0
(b 167
(k 0x11708525ca14393e58a8efb44cbd42cff2740e339439623693a043a6d0ab13fc9510da89727e84d4ac5df2db)
(k 0x43a84950ff889624cadc86a467fbec9b1364892a4c8f24e842a6c91264c610d3fa1c9f10e9b47c9d2554317))))))))
(b 154
(b 162
(b 123
(k 0x7d7ea748f0a11d5fa35a2cf51113a9ea9f)
(k 0xb0bd53d454185697e9f44d12531a2e7da0e3e92a4cd249b09f4487e9d4634d9ea3f89d26cf503f798c68aa244d92932ed23e1373b4f4993ce66838ff5253d7d827d13455554954d1f3d62ef9))
(b 172
(k 0x7b18c9f444b124eafa1e978fe1728b8669b48c632ac9f4390613eab26d62f93cc3e556afa4a86a22808fa7996eff)
(b 167
(b 123
(k 0x11396d850d1c4ea5ca0e88a7ca3)
(b 186
(k 0x2153928494a7c7322d4924499274ab129558fe359b4b92543993e06b4fa14c612b552ac89509e6f9)
(k 0x1291b49504d5090e3a92a768e269264879b27f8df27cab40c9b1ad11364b19489f1fcab1ac877c97285)))
(k 0xfd34ca4429fe6f8de43be49d404ed0df968f692a8c3cc26d0ef934a3a919b288a02749da4ead44a5fe4281fe43d064685254214699192a0a139c8cff177ca4aab))))
(b 166
(b 162
(b 106
(b 179
(k 0xee3ca8485069428c6389322a65b2ea242a65b1ac7e2984e8d8c60fd5366876c543b88f5504d2391f3d4d5422ab2d3b5ea75)
(k 0x1fac28925d35044a14c6224d24e8ba12e6345d42f90892e9320ee3498cf7335420d250c551946d353d4eaed))
(b 98
(b 179
(b 174
(k 0xc75f264b52ac2aaa1238a6c7d374654f3b91e75)
(k 0x1d51f0eaa307a891dc42d1f6f9325ba5c264ee4792e55a320ee47d7d135308a9d5461d571558755093207f4f11d1210aab28cb72652f3723e85a3242ec6f5))
(k 0x7d3f4a2a2a939fa81a6a22a892864a83bb4f50ff7da8693ac283be410af944a6a11f4c9dd173ecda3e88bc2cfb4bc647ea2a35a321197e9e4411dc6b4b8ea23f0b494ff465eab7))
(b 110
(b 104
(k 0x23ea1a2450d130941d1928c4d2dc225194292a2696e83cb4238d6a19f65ba0f17)
(b 97
(k 0x5b334ea4c9eea1a6292bb41dd2d9999aa19f61dc478bbe43187711c8f6697a8b82ecb4754c8d709)
(k 0x214d64cc24fb45d07047c25073a88ea13e43b88b9ad1942a4a5b92247bd41614cc248f3a88eff)))
(k 0xb717368d2890a1769f247e128c9328f24422e6d448fa2172550d09298319a51e266f93b4431347d424ee9708dc253a174a3254ee7f837c6cf53fd1eb5))))
(b 122
(b 141
(k 0x16e56bd2ea246f20c23c8984a828b9d4404ba113173dced3a9f29b1f4af02f4ea891b6129928c45cb62327d2252934a7442cee7d8873dd1727489849fea1)
(k 0x1747d1fe5ea2e7bc7d194a4f9043c25124c8d24e83493519174f903491d422e8eb096f9174a41a513093b5ee9b0859dcded3))
(b 106
(k 0x50a8c09a675e90e4ea2e117439a5f213d1f8c6f71a40d3457cb35f651a24112c95e93a34901464f943411269428e2509464cc25bef5)
(b 98
(b 172
(k 0x3b63e8942c873d490a127a9f296956264ab1d6325bbfca3)
(k 0x2de1a94a82df3e4771177c8aa31a069288595537464df84aac8c8ff5b8aa949f221294b7c94c2cf92f46fc5c998f884a52ff81909464f91da949461ad6e8cc2c1ad3e4a9424b93a5cc5d92f5))
(b 126
(k 0x324ee31a7c872740d68523c9d6485b4ca0648942f520c9712d4f9a65092eab)
(k 0x1171ac3e62e948ba6f9ee35a24b71ee7fa2e8c9c4a303dd123b3186f9ee8b98cd651c7c335be7b90e4ea167c90745c10b17378ae3193a6b4ddea37d46c9))))))
(b 162
(b 172
(b 110
(b 106
(k 0x4dc3e5091fa243a852a11192eb6422ed12e90a97)
(k 0x1ad679092c65464891dc08950dec970fc2dedaff48cf790a3241d454653d7c97c3661285a3e888ca8a88fc4509224f99e85f15d0b3dc6b83847d0ad98ccfca5a6e8f9126ca322967b36519224d717))
(k 0x24ea33fc951fc28cc6990968f08faac6b318225566342c959fa069b89faac5f2651f7fa2c2ea1212e952c43663275264a18fa4e3d84fe131b3f497514d905d4bc64c69b))
(b 148
(b 123
k0
(b 179
(k 0xe68917a8d9fe9908fa150b3f8f23d92a478332151651a8418d1297098bf542768d64aa322d92e1e45b1ac7325e369b)
(k 0x42c4597afd26c5d3fc2151f45dfa859ff19045c2cee05da09ddfa8abb48d90a2d49b3b519998a9c7c9b50d198b9fef9)))
(b 106
(k 0x81a128c93e93a6666cdc81a1e0ba89286124b99b433dc42676a792e7b88da86733dd9b0711218489264ba58866a653b1a4f7509ea2134d4751546cf54d4eb1f)
(b 178
(k 0x5f1dcb50ff22c894f92a4ba320ee9f174954cc244d532cd)
(k 0x49cff48cf74cd153344ec4d4f8b64fd9a7b9321fe7a9423aa7c8b53cb1154971ac4493e3a87550532489eabd3bc7c4f8449d4f546ca1849f281a1ea3)))))
(b 156
k0
(b 122
(b 163
(k 0x21cbd50a0f0b03aa6d1f57c9542ca148c7b8393ecd2745e9f69389b912cd8fa1ef70954c883285133ec8f1098c9f647a659203a9917c2f5127718cfb22c8f8f93aff)
(k 0x11f36405d8ba6dee369563d8ea7f88c98d0742c66c7c3fbfdd2fb))
(k 0x8484ae12c911e95b452343dfe58936778d6669721ee9b1ec23e5a6891223874c7c8f444c60b62f9d51758bfdf651a7c7ca1e7484fbfd07494cd09f7fa82094c9e0e9b66b45dabd)))))))⟩,
⟨(b 85
(b 187
(b 124
(k 0x11651bccdb32c37cf53347b1e53e499964eadc0df56a6ca92fdf67a84eb7db66588b24cad2749b184c736de6853a4518cb3d4df10d37926f33953e568ad42cdf28c839e66ca1693275ce91)
(b 142
(b 101
(b 123
(k 0x11772ac4af3cceb47c93274435f6819ea779e67f8e5474db1098ba06d1265ce9b)
(b 120
(k 0x757da128bc3486bd50509a6ca0a499b6e907b26dfe282e949d4745d0b7db94414ee42a064988fc14f54262eeb)
(k 0x11731d1f42c9927c305268489a7391e6d97aa32149d0e93ae3e25e49a52a08f70d3ac1edf63f98249c5dcead)))
(b 105
(k 0x5d82a6d493cc15a930b57a4d96e43c8441875ac4ad1b4c11ec1b60a2eaf4ee4385ea3c87194d11d5260eb2ea6d23474e521df6e910b3a4e73cd467f9f6bf)
(b 119
(k 0x728d279a5c8b28c209e690a06779d6828345f6b139dd23fce9394ef3acf32ecd29b)
(b 161
k0
(b 95
(k 0x2b4871ce5ea069b2749f3cc5e9628196e4e9e64f9a43955a4e8b13fc9d394db22cc72f5370d0425d69b27dce479265ea16bf)
(k 0x7393ebf1cc932ec692c43ad3e0eb1aadc5d5d926588f29b2f497274ad))))))
(b 118
(b 160
(b 105
(k 0x36a4dcac93a4a9049b9517649be799d3634243ec91729d2d1)
(b 101
(k 0x3ed82359270f3a4db28caf0eb28cc6359ca588729b4c94994c228ae2e8f67f1b6578ae0baaf608d6499d269075b7cc625e7fa76fb86a52649d21ac6918d0d19c3fc2435a4e2ed1)
(k 0x117689ec5725c5d1bc832a4a323cc1061344934d8de09b7f9d6d136c611bd7e43c8b97ed124cf336cd285)))
(k 0xeb22e489d6829f66f9d272ac47d9d6bb1098a85a489de23e6d74a6406fcccfe68a0ab148a2a244e94c95e5db6c17a932bca35d8de4f922228d22e824dd290c544157a2e8e6549364895e32c7d32f3))
(b 148
(b 112
(k 0x3daf5d2991caa3a529197a244c52d48b2f616f336cbb12e5b8e925c2fd26799b4b74c8917395e6084da0576eb)
(k 0x24dd2b50f37dabd034850d1a4852ec912dc3fdf64981d576bd1ec93759cea91d2579ca639224296e3a4ff3bc848f6609feeb5884c96eeb2c4c1434b52bce97380ba7f5790aeb305769b))
(b 154
(b 112
(k 0x39d3263b7cbb274eb1324e96e5f9765e99c4c827d02df5b8f67495e5f9231f)
(k 0x1d4911a44d1ceaf2fc505f64a5fe3ee0a5d9b216f0d68d2c588d63f9a25e96a1a30d39d5e5d87db7ceb414ff5b99c3d5627f96a828549ecff39cbb3646fa4279addd71f))
(k 0x2fd826f8f6499925ac1c42c993ab14435096f92620491324b785bcc2a5324d8ea1265db94b7648fb2dd7e324bf26c653146d0da934895eeb))))))
(b 142
(b 123
(b 106
(b 160
(k 0x11e06a7cea1b9ca7abdd273cd1d0fea303d935caaf16d7b8f693a2a5793a7f9411497b9f684ccd3f49cf5455ca066f7504ff1ed7ed1)
(k 0xaf3d4bb3bc9f36d1547c4cc8f799623ecc13bc4b454b523c95a2a874f93af7))
(b 111
(k 0x2ba15263f90e4e8d6f71bcdb1ec438f607526a49b6c728cbb39c1160aa4824d8e3792c4336caf13c51115490e87bc14d93fd0b1ec5b3946a0b63db1c6f2bcdb3dc2d95e3946f3dc2c9a8f)
(k 0xc739c9124c0ae857b9ce0b1729b27abecdb11a2b89a5c91ef747cef4890b36c8f41d053d4ef4391742c1a65a8ba169791ef72e49379a7c3cce75fa062a8be259eaa3)))
(b 99
(b 160
(k 0x36cf72fce926c3d2ec79abca3093519ee8bc2c3dd173ed3e5f9468595ed1)
(k 0x28d1f36cc13a4d9345173ec1360d4fa86359ae578f293ac43cd424f81e61d47a85ee8b9625690e68aec2f4f7509063cd5e4584b519a30b))
(b 111
(b 67
(k 0x11eff42cbd3dca30fe729ee799de4f97749414f518d5e53d455ca22a830911e51a16216ef3cc42d1ef70690b3cce5578a0a3dd3290e77fa0a4bdee6c97a0de7ba3e1739)
(k 0x5cbdce504251f7912872739ca7a87b9eab923e926d0d424dee47a8225ec145d411edce8e97a24c8f28e16bf))
(b 119
(k 0x1eea4bcc1ce9b23c9a3683de667da6c8f3a49d2f5a2e535d0b)
(b 95
(k 0x395a29b3dc859629d2fc0d2d15897e85a0a439de79a7c126e543cbf739166d8de7797aad)
(k 0x68a7c751b458849bd4e53fd0b3dc756889f5f872ab4a3274da1cae728cf742cc72f43955a8b9b64dac49a91))))))
(b 124
(b 166
(k 0x25a8ba4c35dee1e8ea45947293d4b5087bdd173d5265a946214a128d793ac250b0cd4fa16bf097a163aa849120c8b63936739526d8499cc8326c8b5193ab7)
(k 0x16edf4fc1c1d5f67a8572146f24c791eda26b87ac5cd156843def095ab9cd30f72fd427aa0a1be3abd4c75b81cc9b2b97e8b8ea851e47f2b47b22c8723ca32eda2db))
(b 118
(b 160
(b 147
(k 0x6b7d98c692bc7b04db04f54ed073ecc945d094f816d8284bfd7e6ba34930c17a9be72a4e3da12498d715c8d1ec63364bf7f84d50d272fce524e2e91)
(k 0x7f42c24d7304a3194912bc4894249835e82a19c9b211750c3e1215e9124c6f4b4b528cd9216524d0c148a2e42afc1feb531962359ea519928b8de22ed94980461e7d9eb6315e6928d828d))
(k 0x3fd152ecfb37ce908d2d4a34f9ae5fb6d1f2460949951adf21ccd4f9365790a11a6ba4caf28d76f3))
(b 112
(b 160
(k 0x234df474933952954c2128d68bdcbe9a25fa5b0b0a0c25296f8937b92d85bcc4a541859ca84b141415bbcdbe3cdee8fad42353e5b93a7b97edb)
(k 0x1232ecbd40ce93ecc73bc234bb3ed1531dbe74826d7646b7de66b97e25ab711a7da665497a9f35deedb))
(b 148
(k 0x17b0b25ca92bcdb2d47f9e61bef35a839d42ff60a0a9b)
(b 147
(k 0xf34b37cf50ae0c6f56f8f658818c5e2fac4677d97a9f21c4287da1cd923c5f1475b95c6345d3e4ebdcaf)
(k 0x139504a0afd211fc8749cf341437c4d234f735bd411a9f6f846b9c872fd293cdfe82a3e7a82dd3e5f90c35285eeb5))))))))
(b 112
(b 125
(k 0x5bb6d3645982858f665a04c9274bd)
(b 160
(k 0x1fc9304da7d6e6fa168104db049a7ba16839a26d93a910da48a523f885b7cf63dcfb24cb74f8d110b3ce5aa91be8e9ee85bec928d)
(k 0x16ef3394d73bcf73ecdb16e799f66598a1f67b96edb24d0b46a7c126913cd965aa0e7d9366d9bec7)))
(b 118
(b 95
(k 0xfb7cb6cf52346b1bc8b2f411a4d6d89b729de7ab2c1370f73b0439cbd8799a659ae379167a9e6930269beb13d5b6048a0e5e8ed25111826fa3a15248cbe2ef52fc489364697e3d8d749bfdced1)
(k 0x1a2304693449f15c7f14cdf739ea43893114bd0926bb6c8b07ccf5296db4562911ae24cd721cc1479ea488689ea915887db6c8745ccb3047d9ce7f9f27a9ae65b44cd4f86bb9cf321c7f32d768d))
(b 124
(k 0x6893a851d49132c1be573cd0a658ea48a7cb5)
(b 106
(b 142
(b 125
(k 0x16e9f45cff73b441c90e7990a3cbdcaf)
(k 0x9348b9c48b1c9d1e48d1ec086f72356e438f69f1ee1eed13e4fb489ea1ee249f6db46a2a57ac47ba2a0ff3dcd2d1739de7997a1f234b6ce54dc14997bedce7e9f27ab456285))
(b 154
(k 0x23404d58a14d6f52bcb709f1a87fb9cfb3ccf73d51a638f257ad41ee814f8ce3d8f25792222f1520c872dcaf1d4795889289ab13dc39029589ac7f4287d9ee9f1e48546576d1)
(k 0x23272ac4f30ff49b9cbb)))
(k 0x1f23abcd5e932c43a98e739620db5e91e853ccb539c812bc914e8268f242ac52d2051123c1ce498b91e1090a8d4f976cb)))))),
(b 162
(b 165
(b 97
(b 166
(b 87
(k 0x145bb9272547d614546151fa0a2a9ec24615658da7aa690fa2a8e50d3d51d45536c321)
(k 0x6d5e8662f91b4d2841d22c1a6a127ede7c8a62faa65dab22369a63294234c2075424a89099c24e627eac28491a33074aa36a6421f4546d0b5664a91a7a1430b3f50326465116627c88dd7e12c9))
(b 141
(k 0xeac5141a1a4e9e847ceb5d5964232a72aa9e49089a9f21e128a24f84d0945517e3e21e4f3ed269512746d45a1a0ea492148cbd98873e850f928596c721565315163efd)
(b 171
(k 0xa2c4d2746d070bd8da469393e09e9949d0c55a72b2a7a2bb214f5fb1f)
(b 191
(k 0x933149f40d430c232a86369562f8aabd12a3ed2747dfa89a1e4fa6c14d6785a4681a4e2f626878993147326cbd2940ccaaa2ac253a183318c9950429cecc12963ea1)
(k 0xaaa4bf4ab44c9f029a84e6488c65de1e2872548d1b4550b1cca9245266297b03)))))
(b 160
(k 0x1272942564a85a628aa4cc510b2566211afd42c9592a72c92ac133495353346e12272992562a1d509505154e63ebf)
(b 178
(k 0x192752669da3e8ea5c4c92abb4c442e621fb0f3ce468f9568ea84999f250992989528198ac109ebcd424897e4a93d474ea7c849afd031ac52bccc9314bdaa9571b)
(b 106
(k 0x997997ea10e2248aa95079328e402d93c85422c8ca5d9841f27b3252a3892207b529847150934496068fa2a43e266994347c25612f324d158d87b13b49a3ea13049727df675)
(b 205
(k 0xb19de167d8a6973e50f08fa557e64b05030c94c92a3287119522558752d4a52f51f1ecab5fc6c0aa251468242cfb43d1d5551f42424ca675388799fb1b43cf94945297f1f26956a1)
(k 0xbf21699a42878f27ea84f92acbd1643d9825d9948d244950754c91a3d92a488505e6991d43249a95244ab8d8956082953b4993499212b98f24aa16712ad4277))))))
(b 125
(b 102
(b 91
(k 0xf312581a3624f437da6d1513b3cc1cd742c93b9c114f2279f2a2932891f2ac97aa69e60c2fb13c493e44d6493319)
(k 0x24236a24991e47105a0ab2109a44be536379194851d4943cbed0722d92950e64583a4c8f21f66b3dc954ecd741d0b00ec56aa26b94e2a1))
(k 0x7d28416e421e6252244f2544d3e8799c47d50c24f91420f635a3e531329f29a4cbcd363ebec0f6993284f1acfa4f956a9))
(b 160
(b 131
(b 179
(k 0xa51332742d1944c448e28a8923d88a9c47b16ca61a72746cb539cfc226caa4a728a8e2a0c7c448e6a98e2b3a7f0f0754a9222695609a75449529f)
(k 0x4dcee3e87bf42661e8591238a268fd055d40c4c9ee8da2683a0685aa446536565412d63e18d195253efb))
(b 141
(k 0x13f0723a8ca82fd40d0b1123ba1e81c943f522469364ca3e42cfd2653ea913224f25464978f9ca475274fd0342cfd62bec5ed257da062a29526427e997da1e75126321123aa82995451d495fa93)
(b 176
(k 0x939e43325cdb43ca505b29612879cca907d7d89584a6a3b952c5055a6a2a85aca3884aa847d1d44f9d92e5289ac6d1542d194c84d532753156f43c99c55ca93)
(k 0x124a11f47b0497e98a4fa2a8d1073f50b3292699))))
(b 140
(b 102
(b 111
(k 0x3e92453091b492a4c8fa3ca8230cf44edca85829a5de6712167e9e689)
(k 0x1cb3d3693613d130308cc6cfa265124dbe4f511546e4e0fa752647324512199ea1c47d0fa9914d2ef30a226c5b4ecf61f4714b8fb13c9f3e4793f512c9))
(b 172
(k 0x27f1f031c7d923d9427ca6cb511248a7d030892851628ea125c596368aa8e4552e8f8fd36f3)
(b 179
(k 0x1e51f1f40ea739089aa118d0f27c27ce23c83aa7c711e53243c9f1e512c9071468893e8e664889454491c5420448fd365b1e4731b4631dc9f25d32f3)
(k 0x47c31a16f31c51927c09f99b263e9fa1e0c71f1ec732649f7c86d9ce0603aa6e3681d050b0638f8a23eccde677))))
(b 105
(b 190
(b 172
(k 0x284f904fcee4227df250a6ca903344a32a0bcc4553db2a828e9f224e2da851b25d26bf)
(b 179
(k 0x27a3946d852843891b54d635854d9e9d459642a4952505423e8b1bf5922934127a50a836545405516d7b533a8a29b9834d5fa24f5)
(k 0x17e3ea949f3d460a6cd10f328616a491b7cd042867e8d93617f0ba092e930895e9ae3d936858751c4f5164494f844bf53d535194751541cf95057ea9)))
(b 180
(b 102
(k 0x5e9f4914fd352a4484ea8da6a9b9eaf308ca5ce23a93d50531455373ed123dafc4f4ea20f150eaa0cf4e23e8bf3f5150cd12a1)
(k 0x44cfc2fe125a9cc7b40c1d4fb1f85f9423e9dc5b529eaf32a42a592112971ecc12a57e48a7c224ce9a8a250819cea89548fa1d47d4642a8f34dcb629a24f51b612bd))
(k 0x1e63ba8479926bf3e45f27c1f2653d9825085fa4c733cc9f3e512a909b909f24f89f464935f8fafb03aa84072a13892e608a6bf1b549aa8a6aca509d4512346d1149f1f5128ca6b09)))
(b 110
(b 185
(k 0xe29b2acbf0755f98295242548ea60818df6f91653cdf6549d57e89)
(k 0x1fa84c8cf33e47a92344aa422612c13dc449e62ca894757e548f6469f2fb0895e91a3883cd2f37484f54898212a38a5cc106aaca82895f826a448d053612908d4713cd253aa25930b))
(b 185
(k 0x44a4d098181f9268925de67d112bd1123a8faa913d49952309567da4a0f33aa4c8b2f512a1)
(k 0x26a8c92551165250e65497a50aa2890c99297a499427109740e1209a972257a7d9523d9821e689235921ca3aaf5253ec9d9ca932a5433d))))))))
(b 166
(b 180
(k 0x3e96c8d20c972e49d08c9125b43d26788e6378066a144932f143d37464fb15d6a5d916464236f191844c26329952b4c2d9e23949d144754794ac5)
(k 0x20272c8c4cd32809f64e93e5dbe4c70894d94a14b1b2268fa1e8db5d7a7d89391252af49322e46f102a51f154698a1128d3149746d2378a026d976f7))
(b 154
(k 0x11aa980af440e46a097a103478fc9954be462a3e3d4754f8ab5ebdc9d)
(b 134
(b 160
(k 0xb2389f6729e2c92ac83a1254a4e12a46c9c9f2adf6f7052c25035092214a83a4dd278895beca564a1a0eaab0e28d23c7d225530b)
(k 0x1270b3c428616449561524dc7d0f51d2b2f47d9265e88954c1d3ef7))
(b 126
(b 178
k0
(b 148
(k 0x5fc7c1ae834ed633d82fe12992d8d652844c8cc2bc4ab4f52511247a565dd064f0b3bc0f649c2e8247a4a5d9cb0f)
(k 0x2928d2763d93e5d9270f1ee212548ee5aa64bb85a4a1ec8d2acf70a1859ee89245e31f)))
(b 178
(k 0x46aa4fb0754d91a99a1278b044da122248d549567896af711f548e6235927c97e9348c424f1474d13dd0b7398ea5)
(k 0x4c84c9cc836994a0f1504f6bf3a5ce639f70b1f6f71d2648de4e8bf7b9f29184da65251dcbb35cf10c9a0a4a4da5674a1a5fa124ad1f0734ab246d1d47f2445de9a85a8e93c0de2e73dd4b0f)))))))⟩⟩,
⟨⟨(b 142
(b 168
(b 106
(k 0x1172545d285293b4bb2dc4c626879da8ea3e8ba7c4aa3e60afc2853a7d97647a06f3)
(b 97
(k 0x47a849f222519424f818d1e8faac9f949349c9423fa06ac93e5d13a9493e6d08b818e2ed07999d3a518ba1acab2d4a342c972751e25aa128d3e8d)
(b 103
(k 0xeaed4b44d414ab564bf0f551a0a559628d)
(b 112
(k 0x16e8b08f5aa349107f98896c2cbf2ad1f07)
(k 0xbf4ba14913d4b711f5250a0915b9ad3916ce25a9daa10ed5891a1748d55a0c1ac9d469825d92e589291294298cb10be8d2d55641c22349358962d9347f10ba39294b60e8fa3a5e9c5428f)))))
(b 180
(b 111
(k 0x22e895e4870d68e9ea9887b51916b714695aa28aa8293a2e5ebe451a2a92a063897a34e3aed18a24e8f22c8921da68b91f3eced06f4796e76c1c69c5ce339)
(k 0x2727a9bc9d244930b1608f65da7cbd2e48910e76869a548f5d851df67cc048b3b5036097e46aac3b52a368f27a8ea559225f91a8296e3b47b4c50749d82a3))
(b 172
(b 132
(k 0x509364ad0cb12dc11ef9509265b90e4a963272fc51ca68088fa6d168b9d29f12d0eeee5f893b4d1133ac27688b25c7b23ced2fe3eab)
(b 120
(k 0x11b2727c7525cbb2dc8515a80a4e5daac9ca027cabe82a2e95)
(b 108
(k 0xf73f48cf30715096e23ad73da0b2f26c469067992a10535a84b73d4e20c2a14dd1c3a53e338f717)
(b 102
(k 0x8780ab49f2851d2cea3a0e284ad939373b10a508f65c9e638977232dc4055aa293f17)
(k 0xb92b4116f93b48d91aacb726c9f35c51cc6698e246835ab49f14426d434b12a50956468e24fd840a67150ae65e127568dc5c8ce6127e2e87)))))
(b 176
(b 120
(k 0x11eab24c9b1f2959da95)
(b 132
(k 0x1ec9b24c3da5453093a3d0e3c8ed4aa84b724e5f8769ed274aa8c1073d8948bbba2e41c57d2b4495a8b45e3eab)
(b 186
(k 0x49c7c972b53326c47d56262e9405727697e4da1e7b)
(k 0x24e8f0f65f95627a8cb93a415a85498ad34ca321cf64dcbc22d722b4a11c4a32ed260955fab5770a4ca63e51aac5091674a3a98a0251ae4f723))))
(b 166
(k 0x22426d3189a669d25cbb2e48f02253a8d8b92e04e99d128d284852ed7a97cac43d1e4a92e518274c68913a509f28396e8f96847a858a5cc8c5584151e4daf51744893a468f24cf945d424b976d3)
(b 164
(b 178
(k 0x8908d448ad1a646a3e769347c47d1256b0410a43aad1e57d5a38946bd)
(b 182
(k 0x92a84ad28c9f47c47a5a6091a8fa2c2468f88a762ced78f97a7b15a60a3e5f96e9d93a9b)
(k 0x93af428e872f6868fc4c7b00f68fa3aaeab91a264d8872ac6351c9b28c9f2765e254bf26cb927e3e1a6ad2f4bb47d3b3049f28e4f01)))
(k 0x9d358f68fa4e04fcad437ca268f9bc7a95641af62e08f91aacad2f42771f3da2ea10d676a74a387b5c4a83e65a951293051e43c9d425a841b048d2f4a321c930a5974f9609055e90e49a3d5707)))))))
(b 166
(b 152
(b 118
(k 0x48d1522cbd2951f1a623d1a5fc140d6c922d9a5e94b0f)
(b 97
(k 0x43d5910f4794a64ca42951b69a1ef90a35a8e25e8768f8d61acb5478ba28d3e8d)
(k 0x4b51544cb934d1f43c28dee4797b1b45ca521e5191608b96a34ed4a92743c9f22ccd4797a52a841ae1e4f97a8b94abb)))
(b 97
(b 148
(k 0x49e52908525572980a168a9da455f3230ab175031b65222c672d56323ca342df32d12d8b9be4599a51a161c5693e52d52602fb0e2ac91e9095a3681363d93a42bd22c9328caaa94cd2b65305)
(b 134
(k 0x46a7d7a8f2b4fb0bd4f95a368baac93a76a2e85c3c42dda46a8ca5)
(b 144
(k 0x13e568b72740d29414bd1570720a99847c7d2987a2a15b0f565615a529969ac948ba7c9da8b0fb4051a7ca529b)
(k 0x4b45545d4b44d2d536518db293ec0a58fc3cfb4dbe43ed0f28d365e8e22e81ad5b0128d3e8d))))
(b 112
(k 0x19d1a5dc550141c4a5370f42d212b51b0955093e0d68d2dd293895b2d0479b54210747af51a3a94ac508d9488dc1d264b95a5d824f0547a84792acbb5e92d2ec8b8594ad3)
(b 134
k0
(b 122
(k 0xd68d0674554299a028da1e56a6c2f53656b4c8f)
(k 0x46a851e5c846bed0f569362527da844790aad25da69337c2528f818d64192a6f88f21e6fa3e7da468bab51b4a51a2a87ca528b1055e9268f46c428ba94926479da46a8219df682ab5a6ab))))))
(b 178
(b 148
(k 0x5bb043e4b55295e82a54bd3eca31f61825ea3ca5254fb26eee2468f306960c152a24b58fc9c25aa39c9f68296f0b05d4180ba8b8f95e41a254a519264692d2ec8528c4a4b29189a969f22ea3d7aab)
(b 144
(b 118
(k 0x20a60d0c5d48cfb3d4b51ac1452246936134c92352727093469762eaac3d49b9c8144897c8bac99696a55a3a8291a95)
(k 0x46abcbb952498892850504a44f2d46a3e88a46ab43d7a5f8e24aa3c5097a5a9267a9ee5fa6cbb))
(b 134
k0
(b 100
k0
(b 156
(b 118
(k 0x9cb2427d1a5f84a4493664d8441503a897e5109550cbf60a0a17e7f235571f)
(k 0x23e44956a52d48d06b2353e5e8fe6494a5da06a308fc3d124392a7da8614b45a3a87b05052d4bd28c3de4e96a3a51bed3e9b))
(k 0x8f9ec475461751d1ed369f2ac4aa0688a5a9c8ba4fab50b))))))
(b 134
(k 0xad044c9d058fa0223e87a7d5a41b7c09b87a2edf4f856a2d01234df1d4832dca92c49393bed1342ca30c18f82b60680936c12f4b72a64e4990e51891c9d1f3ec9745cb729616d3)
(b 182
(b 152
(b 118
(k 0x10e6724c8f0632359a4990e6b2f47f12b27cdf6490e3fa2c12ac92364a10f474bd3f4e5f64fccd48c91d4c77af48312abb9de41b7d3b8f9ec648fe5c9daa7a86428c61425199d3325656a5)
(k 0xa197a35a8c831647144ced3ed1f2548f))
(b 156
(b 118
(k 0x6b468ec9b2140d6c99584aa2e3e3f94a4d8a35f091254a33d93e5581ad3e3b46afc26cd6b9)
(k 0x46cb5014ad5535a8c9b0c926c9f92a02b909b5093e7a8955c9565f982fb0915c912238fe5597a0c12254b274d97f1f))
(k 0x4dc7c1a5363184756cfb254f633ab47144c46a3e5fa16a1810e8d4abed1f5a8236024ac9cb950c21e0212ac9a4835a1d1a9cbed5acd)))
(b 186
(b 118
(k 0xfb0f68f926829de07b236ae2e9daab046aad6233d0cbba0246a3b272bdf6d33d48e9565fa5a469122428d4ae0a5a8692ac8d27cb91edf6df)
(k 0x4f942bdbed0103dd62831631f27c7153d132e52ad72f43edae4d97235c6ba4efb3b52a1137c94ad75eb4cef))
(k 0x525ea77a3c46a8d232d4ad24d0b0ed4492656b5c11aa32ae165a93656b4c1be8d448d337d0b414f7558a12b5ae7a84aa3aa392658c9cbf2e52b1f65f972f757c2adee5c8498f6fb4a95a5eb5d6b1f))))))),
(b 162
(b 185
(b 111
(b 97
(b 59
(k 0x26f1115584b55133cc0d65184d24359966a9b61de263d8ac9ad614e5f6f9)
(k 0x470769acb638a124514c35144296468b832149179c934850ed424f92d8ce13d35a82f91176ace5254c4320d6d5428be5d))
(k 0x849aee271174388e4c126418d1a1c42523c9536d0485049368d61291a1c88b8ba251b4993dcc1524e32d0849c63e9ba0e98a72155849f2469adf689c14358f61ed2a0a50a071378be6b469da4d))
(b 97
(b 151
(k 0x44d0b3ec424ba8c9f2368e65e91b2d10926cbd2e8da8b2944ddf660a17171f29393f4dd3b7d9e68391a8b94a5f)
(k 0x2a43684cc24513dced9faa60fbb8ab3097993b36d532b4fb1b5458bacc2a55a5e8e64d8be659b6136cd17ca989879aa4a317c950ca0fd2d17d179bacdf6f9))
(b 121
(k 0x7d8bad15052d4644d065174f6498e6378d6951c40d67b84a1412a013d8be3787c95c7728c254c91e6d)
(k 0x136368cb3507356946f9152035ab61249925aa6897a853a4710fb4ddf236982102c11b4a5175aa68a2e951e6748791346b1c4814d88f17d7a4141055a6b0e4712052d2f5aa8d))))
(b 190
(b 111
(b 82
(k 0x24a4677a94631ea76a222a4fb23df2f703e858f93ed0b3d48e1b87abcc714dd520baf53e4ed37c5c379f62c30985c147d95221725124414f52ea5488a0a716a83be4a472562ec1)
(b 97
(k 0x494bb39414ed1058591e60a7291c24144ef39923338b69c8f61dc954b5792e8d2f9)
(k 0x3ccee6595d0b3bcfb26c8f08e2992a368711b4ee5485ebdd1e9312a478e2c102455ac139926338da27311424e23d8ed425113e4a53ba0a4d)))
(b 132
(k 0x1ac911cc7ead035a45352eaa4a325448a2651952358da3489b4abe42244490a35a6e4d568a640a4a8992a234398d62b88e851e513255363891ed5)
(b 97
(b 171
(k 0x548db3d23c8d25403d9baa4ca4692a4d97a99117598461ba267997a19c7b1dc6b5491e5d)
(b 151
(k 0x1111c48d5e5511b5653b4a6aa67aa8a9caca92a820d6a9829da5d)
(k 0x2125d54a32a48269747110b495e8ed52519799a43cdda84a2282823aa44d18c6d1de2e910a2cfda2268da319172661276879c24bab3)))
(b 167
(k 0xad0389ad526a9e65d23ca32cc2ccde549463893699166379023ccef1bc8f3486b2d4ba4c8e24da540de6b32c2f24e2e2bacea9936152d7798176b26b24d65135aa85)
(b 174
(k 0x1e69b42cbd1f28f1c4853bc3289a498e2a9)
(k 0x1face170907377be50504dbecef59835a14a3548e6167113a5051cc9b28c2ccbaa9a29ec0c6a90fc6d4886f1cc9126c68aa532478a9134d53cc2f1bd0a1de733cd170a37c8fb79a0a748fd1aad))))))
(b 166
(k 0x2b29bc1496bd5353fc89137829ea44835a84591bc69174772048d3fc8996c24ed0e57a8b2769124ca6a7f9f719)
(b 151
(k 0xa6fb11d070e28f096a0e989c5435096620afb45c779ba4a6b060a052a448ca1c51aa3)
(k 0x76c1c5090722284a32fb28e7e7aaa689acc999da848ee92a32a1a26bd0fb3d8de212893b446566cb3b84d6f35b495394c4b350ccb25afb35c5c9c9f629946898ee4791ae9)))))
(b 99
(b 166
(b 177
(k 0x1aaa1ca50b434cd3ed012b4db1b6519f68695ac512b6b9471f)
(b 180
(k 0xd649a850d25cb510d4399a8f98a89)
(k 0x95a02cb086a128a9ad4235d233e52944a0249b3410d456965f6b96a959de80926ff28c86a028f9f61bc5f24ccb2d4a33eeaa179849ad1f455014aca3202fb969153b49d36d0d47d011218abed12f7)))
(b 164
(k 0xcb0c126c8f1acfb66996429ab0145cdb28c225ee569f64da2e5e85e9fecd68809a6b1ee2e37ab411c631ad5a9b2547140507609471f)
(b 168
(k 0x87af4a117cd12d4c123e22e4792d4ccbea121c4b60a448be84b560e5eb5c22ed747d0d50936253173edd284a02cb12d47dae8290a8a9f665821b2d5ab54f945d1f449a2db)
(k 0x80ab4fb32c8ba161377fa02218ae35ab59a8385097b0b6bbb4768bd12b949a3177c9ae06750a25f6db))))
(b 134
(b 168
(k 0x2567d9da6d9e6808be87a0a6b252429ea10b35a141350a499c49550b2c4092654a8c0daa34890e4db4415282b6d0f28ccb949f685a3e80a926892942c5f344cb28c2861634bedda89)
(b 166
(b 97
(k 0x2f51345d233ec4ac9d949f68fbfc3ee1227a3235a4687a0a4eb342e85d2849d21c69436527d899294959ac873ee12144a521ddb0b)
(k 0x12b669472932d1721245a52598e24b9064a902425967686d51a2f0b2949d3fcfb))
(k 0xa17aa028904562eb3449d2fb43c1eced509365993acb04ae53177c8d6448215eabd68b6ca3)))
(b 106
(b 144
(k 0xbaef8f97b170898089922501769ea74bfc1a44ddf27a974a144bcc95)
(k 0x10a2ebdc9582ebecbd7ca2242a0a414f92a5173b4fb7ba241a5fe4aad43dcbd2ea2e4a8f6d10a136e2e17c17cd28525450bec8f7b9decb2667d8851178c9f24a823c5cd51ec572ec7ddec1))
(b 85
(b 190
(b 166
(k 0xaf293dcdb1ae93a2e9192945cd6cd1bc0d691285ae5ea1705)
(k 0x285492ccff3547fb6c1825ea2ed7859a26d9feed3a40c18b8ae49bd505334bd48652748d52a5172f44d7691768bdc7aa16889a27f837bd4d18b8a35e9d2ef))
(b 183
(k 0x135b672ca4ef10736d52599de6aa14e90749ef293ec9aa1)
(b 197
(b 166
(k 0xfb7fa0a6ac25014643d4cbaca0b0b3941eea9275421524d429b6328da5c8a11a42ea24b94846d6697950e1729)
(k 0x2862e6aa0a5ec2cff01a4d69bca5aef745501334e90f583a0268bbc1ab057b9fe74a2adb))
(k 0xfb076cacf550a523b5ee8aa02749decb354bd1057aa2a6596a68b6ccd))))
(b 78
(b 190
(b 154
(k 0x3dc215425e8d26b1dc8f0fd42922d13fcb508bca5ee166b94ad137c9fe89)
(k 0x122ff17a7b9dad7354a13042a5fe869aa7a982519425ebbce90d606b59becb9448a3c15373fc8b3bc598ee44973176b946f3))
(k 0xff33442bbcfb035aa652509664c8ff069949f6cd274ef44946f308bbd44ddf679be505449a210d44bdd1542b6c8699a779f6224851121e9a28abdcef3edb711))
(k 0x129448f2409347a99a609967dbe422f1f6d9f683a02d11296b8d724cfb34a5a829822893236d290db7b8f67a9350944a840f783ca50b355ae66917779a2345b685)))))))⟩,
⟨(b 112
(b 185
(b 131
(k 0x7114a3d8e21f69f1cc411f4f33aa55550633d93e8d084ab47d3d84fbed093186d9ec3ecce9f3ccea89)
(b 87
(b 179
(k 0x217614fd3d2f3353cc39912478812253e629e74d272a6889e652596a6b71023de689a6a3b55)
(k 0x6264efb09fa7df642cfa47aaa5ba6b3915f4aaa6a6a16b0aaa9abb5033cc24e823e89f93efb40e9a1066b19))
(b 197
(k 0x6b269124aa846520579525190d6579024492abca326d12a049508961279a6a8c9f417949a3cdb2b47e358e28d)
(b 230
(k 0x142ed388fa46df45b8f25089f46a06798fb552542550f3cd03a4838bcc795ba73411422f92a1e8da468fa891355052a36912228fa528389ac9f1e56f19)
(k 0x11908d4f8f2509e7551c4951274658a978892353e81884d55e69f97d41)))))
(b 179
(b 85
(k 0x25a92a3b5f15f4a9ae8c8a65f8c64fcec42e5ab2a3af713e358fa7d82567b595c56576a3275)
(b 125
(k 0x6d2048f224ad0a524c9228882449f42aa6b189125292675)
(b 205
(k 0x444ce912ac351e45548f1a9564a9d48d039a3cea6b8f68c97e4f8f2369564b4ab0d6479f6769d52a1f51a49)
(k 0x1253aa444b5ae4f9115f8f28930a3ea5a4683ea848daa896c1d2752531664488ea3c95640d56ca49))))
(b 183
(k 0xb72344661e55a169a9394665b072fd1b07139a1e9e9561c52d4cc354f50f4f976f725e6293e9b825a7d5f26cab99a16a7bec8ca16529f65f95a6d95703)
(b 165
(k 0x226728dc2d0341d1310f42d492697e08f1fa4c6b1c51b2d14941c9a89a0685a6241d0f42d6e21687c9d3346c6b35d3f2acad27ddb251ae127274fd1b44d070759ca1f0b768f51d56f1d)
(b 167
(k 0x194a124496a4a8d11d5b8d40cf4d8ca3a46b1a9aaaa2dced41eca492241d67215533a6b1940912112937695abb076dc4b792a0685876a7d0343e3a2a25bc763271)
(k 0x2b2bb49d415454d073a3c2c9f43d1301d53e38977277da1e6b9394fd1b43e171d4d42558a85a1e1da0e8190b40c632b50f3e8a3c0d0f1d429b4793a76fb49a6b19))))))
(b 118
(b 182
(b 148
(k 0x938de1be2e5d91309)
(b 103
(k 0xc92827aa32849e2df23c53cf66295e3e8ce4780f65324e247952b04428ba289da8ca2a4b51517592424f14b5154658213950bc5093cd1b4662e6f)
(k 0x14b11455094644f6128cc5c529be4d9224691e2448f60a36213351252d2eced464f545460a2a93a2e96bc49b492865da066f860c0c9b37d4a9a8f149d198bc941ad4a11285234de8d91ef3)))
(b 179
(k 0x2252a5d4f4492ec117b2d548969a7a8ca2a928125432d4a8894ec5118c4ba4ef33044b67a92a568e7d0ab428de5091a3e88545da62ca37bd51927a378d2208b2ab4552b1d)
(b 176
(k 0x47a2293a5a7aa2adb47436e2a7aa5a3ea3a95464f3)
(k 0x6da322acdb134af46692b6836d128b8fa8ec552afb0889f6b69da2eb68aca32db9295e2bde68e8269751905d96abc4b62a92a32db2331d1f52b07))))
(b 106
(b 182
(b 114
(k 0x953cc9a8fa799ac4a9123ca74bf0539297e0f2534ab040f3439297e7f)
(k 0x534a93e79850b04b7464f316ed31995f6307e4e5194247d6f838ad49f2ed825792a5050950ced69c9c475eeb5a6aa989e3ccbf4e9a617eb527d194d5831323a0c6a12dd197aa22db))
(b 168
(b 179
(k 0x11346c712549312d4a97e4dd49534b593cfc4febe9aa769994b0890dcd6c114d3b14d44beced23e4e9f044aa69a9b8a996a6a4ea2ef3)
(k 0x2365a83bd53525a5f91f2a5375b48f52e4e8d8f29aa7b114fcf3))
(b 154
(k 0xafce54944488896a54ed4d48d276bf525198a96f070fa39c0c4ed2a4fa9629b252551d466268da06f5)
(b 119
(k 0x25527151764efb4954344d0709fd8e2a83a071922ef3)
(b 91
(k 0x49d5b2548aa327692b074951323b0309e153272949746d13af84764b27135131c489afc47542a6a563e24f3750d251d47106354c641cd42952fe7f0907518d52f3)
(k 0x2dd073ec7dbb5595251140c0e29f5094a9a83ac7c9f4fd2d4ac2423e9584a0e8196f19119889da5b9ea61))))))
(b 103
(b 179
(b 168
(k 0x29e7323cb110c6b3cc96a6a939624e8e2449e69308f8e88e968be4d5655351d359129f)
(b 91
(k 0xe29357c7345cc11ec26a3a8aa4a8c9261761e79a949d)
(k 0x27aa151cc16257d5c46094b35071b2a3229556968b54548f12725a7c5d2ec732acafa94eb1d09723d0f629764e89cb050f06b18a1e9c9d54d1353e4e40b43c47529566f)))
(b 185
(k 0x232768fb0723e3ea949d2c4b53ec1c46f1f541584eaa4c74216754b4b59ca92a097e8c8ed525195054b0f09344a3e7d91e3e849d0632af0754f94a5fa92578504ea9f7da321d606db)
(b 167
(b 154
(k 0xb543d1d4651340c9d45c8fa1e8ea32a52c4c506f3aa0e529ee9f)
(k 0x83a2e9f1ccc524ced44c232a53b61659ced4cd2f49d1f37d0329c744e5355093542d4a4ea3226aa127493092d94baa523cdf0f26ab29daa6a8a93a3687876a4e3a89a92f7))
(k 0xaf4f50f10f859b65293e58a8e89c94fb4d4f70a5a09f67b863542715945d3a875175571d23e3b5395796a4fa2614b3922e5a93eed139a091eaccb61e7d83ace54903a8df67879f68395e8bbb63af1))))
(b 100
(b 110
(k 0xe29c89a799bc389825b913205e70f0dedb09ccb62617d274e62287a7e798851c454aa7134cc35bce12f7)
(b 102
(k 0x549f5491acaf0a97b95e206af43e4a4d10b508f27109f92e1687a12d31357b8ea7896e7aa328a95ef3)
(k 0x47d3f43c2ae067ba26731c443cf31f92e0beed4248d3ccaf3dd56b50c2859123592e37a1e798299830b26a79a166b1fd42c5)))
(k 0x109444af244ab25ca9018d7709454fa579e6a5)))))),
(b 124
(b 154
(k 0x20291a24a12549f26c872741ecfe4592a0fad14d9225093a4fc5c1fd4a4d9ce26d3e47bdcd3)
(b 166
(k 0xbb69aac93274d72848331c24c8947cf763ad43a8c68b9425aa7c0c750bed9a438ae4e9265aa6ca5)
(b 122
(k 0x9b3ed07136839423f8f6789f6cd42c2861e49a16e735c285f66b874a548926dce649560957da84f118cab1ed9b1f0c96391742c9510f85a4c7d5092e66936d3)
(k 0x24e2e7ba1e63b24126d10a9419224a926f535dce45c40cd2778953dc9b1f5263fb1d010b3bc592a983d956f124ce5819d25f87b0691348344b24950c4bf05d449fc6703f448ce9b8bb9e1ea5334d3))))
(b 148
(b 97
(b 114
(b 162
(b 105
(k 0x2368ba33411420bd8597592aa9ae8ca924a8fa14d8fa676379c2515039a4c7d8a8a4c55414e63ef9)
(k 0x3c45d073496163fd257ea668c87ea16c95249b49e127c9268ab1cf302ec2e428c9528b81345d63b24bd3cd4984a2abb))
(k 0x4cde63dbe4349ce6093249a8e91a023dbfcc70638e5275a884a64ab7f9ae9981f57a992ee2e49884ad5e662c2c5e9fe819e6aa81cdf2f33fd0345e46246f94250b49daef1))
(b 122
(b 180
(k 0xfa55a4cbf3249525c3cd171f5f20e63f20d92998f60e63f2f47b117a0a569fb347ca7e7997a3ea4d7e990775e86637a666686f13c533352614cf6a1)
(b 186
(k 0x3acf91ed0950936389f673bc4285e2136eb1ecb6136f318c731fc6f1ec7e4559a04750d3cbf3e49b20d2699)
(b 162
(k 0xf91093ed363e49350b1c7b39c649f679a820c90cd4c7d28454e3e73a3289a8287a3691afe12267157ca6444d1f7c9928487ed4d1b44d7a212752f4c90a9c9e128aa65e6f1)
(k 0x9323e47a02638f65ebe412b84a4680a2a93af5e6f139ccd))))
(b 117
(k 0x9136c45a1675828a4469335014a51524ca95e9b68f3142527fa4ef3338f60c679a2ca97587b35ceb069488f6a9a527fc5d7af1078a3d7a75aece7)
(b 116
(k 0x8ba4df6f31ec45cf96baf4db0bd1d51e389928b8bd5da663d9ce22c4f35c47d15849f2bf17a3f9fe49bf44f6128c8f95362a99976f34cbacc5)
(b 111
(b 165
(k 0x19d494d926ff48d1f42c731ac7db147b35ca48f6949e693af44855e93a2e242ff46d0b13957c5d26117af99c995e8a4c25171ecf91390698e478ba3dc8516eb)
(k 0x10975cf54553529084a2f0f4a4eb4d98ae712143dfe212bd3fcfb24cf926417a772e93249bf5d6c70991a5d622eeb49a5235879c3ce7628288d63da3c2892263bacd745d29077459263da657b0b))
(k 0x4850f46422e9b7d887335234a4ff45c26df29949bccc136c8a9e23e92207d47a4d17265e622ebb1e63aa2f1507fd3e427ca2692bc4e74dbac3ae2e63a16478f9264eb23d0f3fd2666922bd))))))
(b 106
(b 162
(b 125
(k 0x186428cbfd1545c358f2509ca7992b09)
(b 160
(k 0x27f1709fad612991845324c54a4eff44c2857f0f31caf)
(k 0x3cc712a47b2944261e4997ab151ca10fb8d8f6878499f71b13b8da4f0912684c3d42c73fc4cd427da3a60a261e68ea843292a992c450af4af8d89546d1d44d253cc90c9dfef1)))
(b 132
(k 0x11a8bac50139cc53c4bb294184997391e458fa52830a82a15d91a80846a2c8ca8284a644d1a562ff)
(k 0x2523dc3c80892a85cea08af4a632ff3cccd3c4c51e6033a2e423f9264cbc449d62308ff01465fefb29450a2e789267399ab5)))
(b 103
(b 117
(k 0x17667799b6873a4b111e809629139c22e79bc5167398aa1)
(b 122
(k 0xa508ba66323ac2c4cbacc1334b10931d62e7c8a6669d66d91710b2999a753ccfb044f94cafcf1053265268f89a3d99a3b890bade28b88b9270b3adcea1)
(k 0x7293526f336c1f675458d642c4f682f1554c70773a88b31c999e90f325ce93759b6a12ec12717459b6b13143a83ba64e731582638f6424c73e4f32128b9f2992c5d6a5)))
(b 117
(k 0x8a9d43a9b67596a4994c7f84f522751a4612ed7a4996a7708d3b9643cd427f8d2608ff6da1e469062fd6a051508ea66c2c69404a945450bc57a410ff6d96a0a93abfc5f144bb3c57a60994e7)
(b 111
(k 0xf345c2d271ecff2f4db1e23e8e20e29e9d46b3c4251857a6d8f645823a75789768b0e25d9e2309cabd209ceeb)
(k 0x1f6598c8ca0db193cd26739e246ad46b8ff3c5151f4e72edd6a90144faf34983aa4c412a5d60ff758da35a32935e90e489b6af))))))
(b 106
(b 162
(b 116
(k 0xe739c0c993dcb144c2fdee7c9fe8c9fb1f0e73a834c4d124ca7c112f74c8d6389ea4f87bc547b8e23eccd1f1ad76f3)
(k 0x99284e70ff27cbe4798e7a8e28d850b1de6226a12c49f07563a5471176f334ccc8fa364ed8e8a9ce21ea503ea24d2c7276a5aec7523cbd81963250f34f49f5da3e13f3b1fd1b7396317))
(b 147
(k 0x2649d8d247d0f4ad63333bc9d2f45ea3a4e94a40d2b7f8fa9ac94529325d97a1353e80847c9f2fd2d5f4ed0f1ea87bbd6317252528b139c89294bb1f62e4c8ae9d93a1ad13405ee39dfea9)
(k 0xe745cf92949d0b14951b23d01265feb52a4f70b1489323892a9294b47d1287a02254fe5a886a7c1ad3e93abe8ea6a3fc5deef5)))
(b 186
(k 0xf6a121c9d2940ab0343d4a468e23fb9cc51ae0e737a84bb0fc4d759a262a7c869ea17d3316cbb1c4698c8911d4ab328d611f7a9fe913e4eb3b8349063fa45ceb1)
(b 88
(k 0x58c0c4394a44be5250713a90e4c93e5594a10eb52447f58bfc18e9f495155096a5296207581a3c994eca546cc72d666eb)
(k 0x206a12ac7521cb134439d427f93e559629a9ae8ca3a919a21d63aa7c206c775a94c520caf2acd121c819fe7a9d67bac66669))))))⟩⟩⟩,
⟨⟨⟨(b 106
(b 160
(b 122
(k 0x7531acc0ca6915ced3a912af204bf2749522e8893a729fa788ae0eab32041f93abf52459a929b92a5584a6415d2a5b83fd4d1d4acd216ee518c931cd3a7d)
(b 132
(b 91
(k 0x8ba224e8a1a5a3ac749d849caa50d2bba5e4eaaa1c8ea30adc8d)
(k 0x5b9a4812547905256f0d4292b1d2245896e1c91aaa90996912f71115f9da1a4b146888c3d254551d5b984949e27ea820c2b788a5a45cb78c8571cc7911a4a8eb1d2761299))
(b 172
(k 0x25b191f5092ec6f93a8eadc3b5194452d475418ba120fb192bd4186a4c1ef0d57a248496e309323e9da8c8b0c355d4acdf4dd5e50509475112dcbf4356675)
(k 0x8f5994c691c517194792043a96e990eaaf1495ba6e929a61a49d8b9f486a228c83f84a52479e2435030fc8d1f51713c5964a8ea52a09175061a78bbca396eb3a6e8196b50d378bb4d270f))))
(b 156
(b 122
(k 0x4652507da4a66693e483a3295a92928aa254fa80c240fc651d4691f632254991f6122540feaaa2a32991a48b1f5f2fb12b3095e3883e5f65f1c4834c8a3bec674acfab7)
(b 132
(b 123
(k 0xc32f116309ee18d773e9a505264105a090465458c23ea344c906429a6f9)
(b 120
(k 0x1410773dc994aa03091954915d4c8d284be42d8525fa693ed011dc956181ddfb4140495c242561282a0296bed1624a8096cc28d)
(k 0x23b094a51910aa0be47509134a120bb4747d014291f215094cd1aad3ec468d23292a3a9329f)))
(b 172
(k 0x1749d2147d08297632af141349f282adc2934146a127ca249f2c446a0a8aa02a2a9a929668e8fa72a4212180abc96a3eb327cb71a6320d28b4bd1d264436828e932b31f61275)
(k 0x1294ac8522f192570940423f09428ee94a4a46c14b7))))
(b 122
k0
(b 148
(b 163
(k 0xeacc991f4474eaaf0c6848224ca46ab41e4eab31f4908a6d1e2e56912af49c3cf1093a42aeac4ea3fa929f97e7c8556428e9d4af5997644bec51d124681a6968b21e8da12995894a5d8fac1)
(b 165
(k 0x12b12b7ca0e92a925bb049316efb2f4af)
(b 164
(k 0xb7a0a0a72a0244bec404864750182a6e94a5a3e50d4847d415291f3018784294c990b4529f5012be3293)
(k 0x166754147d2dc16e3ec361e1f23ec3df6818a1886bd1ecc3264b72bc7d8ca4c1f25d588fa428a39f56ec1))))
(b 190
(k 0xed465292fc4650a3ac742e97f4128276a4a7e9ea80a340eb0d8e91aa0adc595322cb378eac63e9864ba1a3ee02f9)
(b 120
(k 0x21a8d40421b254688d49a327c8815ba03372925f9da8c9f25852a5948d3e602fb)
(k 0x9294ab7a82789f641d255ba6e5304ad0d4a80a9e839f6495493dc9914c7d4856f4716e429f2348c3524fb2651a7b8ea4aa029f)))))))
(b 118
(b 156
(b 179
(k 0x11773a0a8928ed70a529916ab41c11ae74c84192ab141d1f2251626b044cad501)
(k 0x16ae73e51f0c12d92a3fa328296a55c942932b435825a9ca80a0a55855a44998cc5c8c912a4956809ae8f9f2770c17e9ae82a02558c143df2080d2e769125c9f1f31f2663285))
(b 160
(k 0x21e93c348941d2b295192ac4258208d608c34934c892ac7f87c5c23e1e6b96a579324248795f192d526b3029582912548d2261ebf)
(b 152
(k 0x4d64a8da26bd3e50730c12b1d2bc8d30c8b2261a505f2ef0bda492246a7e899f2f1)
(b 122
k0
(b 148
(b 165
(k 0x4a57a82aad2b504256a57cb052d)
(k 0xab1f255a1e5fa0a93404233174955684845c87a3c640ab368e23c8d3478caf4954995e4cb942f62e87916848bf608b62f49ba8e8ba0292a530f0654595e11722a44892bc991c57a59c6526ed))
(k 0x45d228d2fd0308cc5d22b108bd55f28197f1f))))))
(b 122
(b 160
(b 121
(k 0x13e712ac8f254578fa8ba124aa743ea2e76a129fa1e931178c9ca769fa1ec8c8ea7f20c3691e3d9064a8fb2d47e1299)
(k 0x14912d26612952dc7d30cb1084c753234a528c94a5b93e831114e85249547e827ea52f116f111f4893b4149123e8e221e3f5252a14996d05535953541c2532bf))
(k 0x44ce518678bed3741d1f1f4b30838fa268391eed0f94c9e2d72120f6992748b25cc327c282f94aac5077d96e162232b14c9564abed06df))
(b 114
(b 148
(k 0x30522769263a9ce83117499be7d35c7c88eb7c26be582499da2455682a5420a86c5dde789da0baf15e84ad05a0bf5be0ed3ea4cdf424d708b60bc5f289)
(k 0x25682f96f9dd831f00d27bccd0960c7dbe8335c1fc5f8b98645d11419624a82ad2b0946420e12892dc7d6f845c8a3eb049d2557ee7))
(b 110
(b 160
(k 0x187094343050644956df1eebf12d4447b212b123cd73a88f3dc994984298c651b556b3)
(k 0x5ea351e618ee4a9063ecef59b1c3e50647a1a21af718cb1599865eb5c2fc5f2cd073a871254ee469560a39d48b2fd172dd6246a0efb084a02a3bed631f41912df))
(b 148
(k 0x59a1e2428790647abcb176a4693414f135c106911b4778ca520909ecea8f45c89234369129316dda6b91741482a3ce578aacdf)
(k 0x1268f3d489034cdd0747aac9d2cc20d56df1be5988b89a6e4993ad7))))))),
(b 180
(b 162
(b 172
(k 0xd13b4485a2a3a3a478d74b355193a4449b28e9325092e9b9fe0d99eaddd22328acfd1768a4c689468e9327fc24112f324c8e4b84fe6e4f47884cdce93cd21364d6f7)
(b 142
(k 0x36613194dd0744cf3137849ea68a33433dc1e763b2a2e93a263dcd60da8b1ec8928c6b62824de6b7424425e6f73448f31)
(b 166
(b 187
(k 0x3268e879d26d1793a90ad9132b191e35a240ee9912c531aec6a39d297)
(k 0xf52c2a0a627aadd252fc44943224f56aa4a05d44a65371ac8f1d67a7f898c5521075564524ca82b2a1f2d496c30922a9b932a29fe1326f4dcff3a890d153750525449eaed))
(k 0x23217b093d4e9899ac0d4ea5f96ea30bd50e122de0e8f097b393f4d44fcd53aa8c893dc999ba2e0d529af4f71093aa8d170755ea3a770f76aa328b9126b89828c9733474898ef172660eed))))
(b 134
(b 142
(k 0x3d61af720e06f45add194268e3dc998ba6ef32247b)
(k 0x106f535441d266f90651912669fe3da2efb4dc8f06f4297a11f2d46494bb4993ecff3a81748e47af4573dc9921cfb4481b507311642f66e87bb4fb1471f9224b9ee449ad560bd358967519546f3))
(b 163
k0
(b 141
(k 0x47bd44c656519128699af3344ff)
(k 0x5bc35df474dcf53347d88cbfd07354bd3bc8c9327a9d286a52f396a2221af73d4ef4e51d3449921a7a87ba8f0d779b26ac448c88b28cd73ec9ba0e5a926f786a2e6aced9671)))))
(b 195
(b 154
(b 106
(k 0x344bd44c4adea68bfcb90fd3e4b544a5a51a0e6885b8d23a90b0f7ab7ccb12b6584355257689fe8b8c65e96a17b073f51144deaf7)
(b 134
(k 0x11791a1e7abe4df224fd1237a8d62ba665b86f4ad1765bdca3)
(k 0x11744be4f544ce93549b832a161a8e9fe8abdc3fd3b12d659aef73461a525ea6a9d2769c406d68c95ea1344ccc6ab1d4a32d4354da42cb4b73d4868d231a9e8b952d17b9d311)))
(b 166
(b 134
(k 0x2f46b4ac8f21e7f848cea8f37d7a8b90ef53a4991bcf7095c5c6b3b509464de7faac3dd0d1acdecb0dea3)
(b 141
(k 0xef22d124cb7c9306b87844a143fcae6d4599a0db61465323d4851bc5d5eb5ca3)
(b 106
(k 0x69878ea29a964ca320d6892656a1b2752dd46df)
(k 0x855cbdcff1bc8f28cbd43c991377ba1ecd44c2257a459464cb7c35e1a7f844b7d7a519321aebd2659a33515051b7cb92b93a66c346923cd57b9d271))))
(k 0x22e839dedf44d11314cd21e83bdce900f51e77b45fe839aeed2e420e71729ae085aaa2f1308988cc4c541c428b72148b21c6f27412d724ea4cb545ce21358a10b3b1a4ef4dc35eecb)))
(b 162
(b 172
(b 202
(k 0xe926420f65689320cab7225276d4243454b7c8ea4fe1245e0e49845be52145d4951cdb448f926547474e94d8fc17cf24c8799d45f44936a31120eb092dd1624d464b9d2d5)
(b 174
(k 0x79d553683a923f445213a56d3e4a692719)
(b 179
k0
(b 209
(k 0x6a836b6c9913279a2e45a247e4bd2d2328c3b8ea348ca38889518d6930da3a9313b52106d9ebe417c6b9fa2e4dd2512f7)
(k 0x4c9448b02fcf596449daf73541323f99a2e0fe4e91a7606d6d8fd4d25ccd15d3b22c6ba5ab519)))))
(b 154
(k 0x224f943d3b4dcff0d59ea0e9da4a8b9fedf17e1533b7ca9b131177cc8c1174cc7ea928512f7)
(b 166
(b 100
(k 0x54d4b4cc75056d1dcaaaa5aa0a9a6483aa856f131da8c9465bc8c2259a84aa64ba0ef7)
(k 0x26ab635d54132533abb455ab51915a21276a64f71ad1237aa4970a13c92a3286b11c98bdd127fa748c81de66ad84a2eac9f25b8eadf))
(k 0x11e44c4c2b5f2cb4450f2122c6df2b48f4ec976a9a3073f4f70f928e46879ee1126abe54d4d475466268b89dc4c25dee9dccd1783bb4ff))))
(b 166
(b 141
(k 0x1330924c84a6e1be758695a7f8459326d8cb5ca3)
(b 134
(k 0x7fc248943c45cdecb2f4df12e394f725cff4650a328ea1ef0944aaca3)
(k 0x7bbe50913d192dca31176b8db1a54d1ad1717512df086c25be585feac85e61aa9c25ee91a32711653fdf68b97a6692d2d5094647528cb76fa6ce5)))
(b 141
k0
(b 154
(b 168
(k 0x1129690a38ccd1107568aa4c5196869af1706d88ade7f8892be96be4c51d61afb)
(k 0x25a05fa24751edab395241376568c34ff6f93a91a22fb24642a26549aa3fc226767f8f643a6d1148cc57d87da6c37b14d715627afb4ad12429aa638bbe4ed))
(b 156
(k 0x15a897f886c1d2d2da9cbfcb51ace21a30745c7549c266127ca320f29513539464991c47568bfca34d88949c993dc3ac5cb73e58afb)
(k 0x22e26c272754dbfd0f2e49374a4e88beccb35c26d2743d1735d077d8315cb0d4b5494c4fb65a22f7))))))))⟩,
⟨(b 162
(b 172
(b 60
(b 174
(k 0x426aa77464ad23c3e6aaa4a325f08c9d5320d3652642cb8f909d5a29b)
(b 153
(k 0x58cfd425411128cb4511475173dce9)
(b 202
(k 0xe90f99f8ea8ba833d1d27bb54ed1467ba222233f689daa3a240f2d1264f6133654490a7b92e9b)
(k 0x912243d8c66d1743cc5f36a64851164c90a3a868a2f113a4ed3d876933475258d22276bdc9fa32d15551345))))
(b 104
(k 0x4498c2dcda5092aa68e2e945c1ade647831a24bef70c624cee219962d8f699)
(b 82
(k 0x8e7b24c8f17c3722ca33dc3464e6c8a13656e779121b24487dee571a2238be89952479be4dd9a63)
(b 192
(k 0x752ba25372b479a3ccb0574586631a3a3e519748df45da27f93f2b537524ff4c9dc1fe3322cae1321d134512dcf67b8a2c65374f5133fcc65f)
(k 0x22b113a52d55476a32a4c75593dc04d3d86e653b886498d2238471dca3318772847b3fcad2b88ec9c473fcbe3b51122a76cdd2d36509107a4bfc5365)))))
(b 163
(b 180
(k 0xb1bcc44a8c5d1c46941c11361b28ba83a3238a3c48517688a1516c677)
(b 116
(k 0x4c9a25d3dc8aa0e848f61c5ea48dfe75)
(b 100
(k 0x3462a6d1e4ab24c5111471049348e2358daa10ff5596a3586317d125d1aa848e23d4d27f99a1ab0f3f5073fccd1a847543334de2a75)
(k 0x45d2310791c74d11634c9b66892e28cdb41cd11f8388ba8922d7b3b3dc7b95a8ca0e0ea932b497136c2355074668a20f651c4991ddea6f))))
(b 151
(b 167
(k 0xac9d4ab544952aaa89223a8751b4953e491196ca490e9474f742c6f359c484ab215b098e9129a9ee64835c75194d5f285)
(k 0x8ec1d1906d7b912bca7aa0a33113cc8c9e71510f3de7a8ea5a5687e8a88ad56c21ee3fa987ba3aef454bd9bbe442e1e9b842aac754de3a0de2fa840bedfa98ba8923d7b09))
(b 142
(k 0x51c2475264f721291a2e839fa7b9bc27ed984a32a9a2e7ac2ca49f2929eaef)
(b 154
(k 0x8f344df5249b1497ac9444541369552ac6b1bdf292a14ef1f27a8de83844be54935d153f5312f9bf171fe0f6f91a4751746b449eaa90f52a4ae444f93f4ff2f88e48d1e0eae926485364f93f47eb7)
(b 187
(k 0x15b23d3343c5561287a9a51b7c5361287c2ce9)
(k 0x246f54551e85adcbf08abdc6faa9fa9a866a3ca99ea5a6fbe487b0a4caf2224a6b7d73aa8de264ad1bc979e87fb7ca323d0f42c0c69abd1bcb281deaadf58c7e14cde4ba66c309)))))))
(b 154
(b 156
(k 0x31be4a33cd2545d29475073bcff2ace907ca1475344b2a249528e1a1429b1bc750d2632647b8786718c5720c854ad731c5fef5)
(b 168
(k 0x4d9a4216566a9de1eb1141d5f4dd234b4f93f4d75b8751c55257314aa9a25196a919ae96956509b226295adc4d4cca9355ea6f12b2e47945c8b34894b5cab15c6b4b48f4dd0a3d5aa63)
(k 0x689c448df265843656f93bcde6b9db173cc7a82264695a14d52d5f2769de22eef689466baf43d45250a38c8cb72d4d72f8f54cc43344bd2d4d747952ff)))
(b 142
(k 0x11724c3662efb3f52307b1ce167c936ef0359ab073891617cef4d96a116b71341b2d4de04d1b9c41bce3173bd26f7)
(b 166
(b 156
(b 106
(k 0x15d5535bd4bd4ac990755e8c67d8ef0f3dc232f53a9f2a3)
(k 0xc6a3a397a6b96cfb45cf743c14cc62b85718d125e917559f20b93a8ca6351a2c16e6f2f4897a9f67b8464de8b3dca364837c65093d4e228c6f25c89334c66b))
(b 144
(k 0x18c76a128c9b2919d49728e931bc1be2eab2f445e567bb5d0f17a6b9f6114ab35d297b831a528f4acef3ee1e232fb4a5d26b)
(k 0x91a4cc92f52b2645704651e634597aff11776ab27e96ef70fb2b9ee87a2e9194606b91a3c1d5ea55a3251c2cf745d7ac5)))
(b 172
(b 156
(k 0x116751eceeff15c971ac15c997f9ee748f60670dbfc0ba671d4997f8fc4e5fe57688d651a6c22e12b7a8a359121ee891d4951ed0b265eac502fb4489147689ee45a6cad7fa1e518d663)
(k 0x26dfee924c5c926858ae7fb5cf91ecef27e959de6c9ee3587b98cef0ee318f635ba62e1ee3b47b3fdd2779d4892b4971acd9076c8509465271c5157fb4536cd))
(k 0x858aaa3b09116448eb0f45cd76f9265aa0ef53bccd3a44e5ae879d288bdcab117379de24cc545cbd7b9363d8c67f8712f4ef07514b23cea448ae95a6c951b4836896aff3159aed)))))),
(b 105
k0
(b 181
(b 160
(b 147
(k 0xe25a9729d2a412f2badca55fa6a2667fa2a3daddca3c97616a835ca6c4bdf64996a13ab73950b65a8c25ec93047b235f60f66b89e8523425105154241ed0ae52edfead)
(b 197
(b 159
(k 0xd965cf551274b929414734e6e5e4ea14a32fc03f894e2ff65852565a3a2aff5693a5c9e65a94709)
(k 0xcb88a84b504dbdd170959642c25518ea52bcc7b9b212aa2888852ee6a1c4cb34e166b03da2eff3cd96012a847b9cbfd5a6d94652b5c28de66f96a4e9b285a22b90a33890abf))
(b 87
(k 0x172b536cc13ec5fa1e5c9ca799829b0715b92e3d9265d869b950b3cd4224f0b4e50939546cb)
(b 217
(b 159
(k 0x142c134cb72e415b2f879ae609b29321ea32d49d09b5ba2ea885720c931ecb52b49728c72cb)
(k 0x4d4d93dc8bb2cb53ec234493bd1737cd9569467b90f3ccb53fc24b1d234f37f9b2ad1e67b90acb1cd2426acb7b9826c9ae1e656b2ca926cbb1fcb7294c12d5ff09))
(b 227
(b 67
(k 0x49bfca33dc24f1756bed110469e55ac142c325355948d2d4db7fa168bb5c26a5bd25fe6082de6a5da6ca17b8a18585092493a167121622cb)
(k 0xff0ff476929ea7242c3c1ff49569b65198a85bed5101c54242bfd5a85a2ed7))
(k 0x1fead08bd255a5096e529469cc3c1fe8bab6929c97efb42c1e5b27b97e519421b29b3fd17285531fe7b72a16cb))))))
(b 125
(b 166
(b 142
(k 0xaaf9524972d20928d1c46321e5a3a846da4f982a8440dee85a8ca4899acaaa89535135ee8b8ff21df24c4b73e60a9b)
(k 0x15a8295e779168b9525296e931d4db34c9b09b9789b7ba465297a2960a2de164982a8c72d325f2a3))
(k 0x136699dead05b4792651828d1149da496be549038c2d421c53657addde68b2ca515a77851b2cd126dee28c8f0a335a6c8d7c9fedb))
(b 140
(b 142
(b 111
(b 159
(k 0x4b47f24c99a2a9e8129fc8534c1a5365a8b7331ee5b0928d111053c89a072851465ab708b9fc9304469554920797f9ee7cd54691c88349)
(k 0x96b921cdb1e488a86e9214ae83c9c4855ba927dbbc526aaa8a42a2a6a25e9b2754745d537b92d859338280e50a12cb53d49df2f3))
(k 0x1ca3fa9288a5a41871799b6b71ee8584dbe4752dde6829fa1172de5a82be47172abcb912f799de819b23d9b674a12a3))
(k 0x4b5256fa8d05049abca54d8db3cd467fb4c25a829f24da847522d26528fe096c5526f336d6ab9304d1))
(b 180
(k 0x25ab53eca1304d7414852e44dcef1ed267296a0b6a341caf20cd336428e0ef32d56e3dcb9262b4a221ee69cb5057ca84d142b2ca5)
(k 0xff10926d0f34d07729aecb314b93a4cd3ec5559a09aa16596a6b8d305b895fe41d477baa69197ecb2e65a247213abcc28d1a3a94268952db)))))
(b 160
(b 147
(k 0x216eb51c0cbf3fca902e50a7fb6e223ae129b2d4e50235fe9b889d6839920697da6dca6f87fafd3514493304a539612ad)
(b 197
(k 0xff0f35ca762cac134dfe14d56bcdd70945d4954440e1e85aa27f9d66bc448b9d6858a3a4cb57984991eff37d0b28e7245cff43cf3a487fa56a1274a58497ee5)
(b 217
(k 0x175fe79849d36df50c4554656bccd7759725fc2441cc57da2e09387ab5fe4e96a7983cd4284a8cad45c850af43e0e7fa2a8b9f684a6dd6e5)
(b 227
(k 0x4dbacdf2d50b28c879fe859e6529ae1470f474ad75c2517087afdfe8b96a5ca16519d61d6ad294db4dcfb2e60711)
(k 0x3ed5b1723a7fbf50b049bce1e859fe7db94629fe5f96a8b9b640ce52dcd72e50b07b5693a52afe1f111d65aa225c94a6da722fc7b54471454fd2ec3cc6a38a2b094e54675)))))
(b 154
(k 0xd90308f688da5d612f75a860a5c9fec7344525f63ccbd3fc0b7a3a6d079095aeb3ee0abb)
(b 148
(b 125
(k 0x10b095c2d4a4d8c64ad7b0548d1579a8cff304d70ad4e442d47094569e888a63292d4444e5353ccba64c1536eb)
(k 0xa149c2cff2d5e66ba3e1055e882a12d43ce5a84a92908c315759de8f02e526a128de6779f6529fe06124d4251a3c8d24497294578fd1c4411e469445095087e9b75b1cdf))
(k 0x8baec20a572ee5e6f905294b58593a669b23ac0bb2d759095654747c49a128d1760abb3f4d93955af3))))))⟩⟩,
⟨⟨(b 106
(b 123
(b 160
(k 0x11b094451720cff454b31a51d43495a6a949e27ea2a1a4671fc5716e1a75)
(k 0x20ad53c4fb4c5172aa236829f68d4cd3d47daa7ea128aa2ea49e298a56c108188aece512b78bfc1c4e53fc872165a2a2713bcff2160a11b291a4eb0d))
(b 151
(b 202
(k 0x34bd49727486a368e9da82abc24c8d158ea11a9716c751f91b3bcce08d2db047f27666a305d4095e398ea0be6120c9746ac417cea2b9029f)
(b 190
(k 0x2fa34953b4730a2bee0282abc1752eb327cef)
(b 186
(k 0x2fc04fb4348930410d34c6cbe1789e6093a3f93e83)
(k 0x8f21288a0a59e1b333ec17b55998952048d1d5631b069869f613aa32c4f92ec8f8dd1c99a123e42c69e418b633ac65dc05094f5318d93e52c5f4ecfb2761b2f2528693e599830f))))
(b 165
(k 0x4a895d74694692276ac440d2a3f97aa3)
(b 186
(k 0xeb0d08595bd444a365d89b8ea8d304953d4912ed624fbb42bcd24693a13ab11fc93305064253343dfee7)
(k 0x949ca4297e76ccc8f9767f9ea28e1a73966930a4abce53e61a76bec5a4f5555662aa8d769125d813fc7c74ea42acc8d275cf09)))))
(b 186
(b 110
(k 0x59a5a5f9c4893e49121c1b5223c986244ab3ec1a522c1275061aaf5134753e52ab105f5992a43b14182d52549a449868d)
(b 108
(k 0xc2b3444b92ac8d1263c9864a87cd54bd1a446bd4ab41ac4234854190e5e86d5997e3d52a2170d394e73ecb489162c5)
(b 102
(k 0xd295419feb10fead95b4498e7d9fe73abcc52e42ed2a328d656cfb2e537449667f9ceab)
(k 0x871457ca528490a02b2f9351a8307abb4b63885ba0c735995e44a647d046a1d563f83d5f2872cc9108da7f0b6a92212d36b54d2134f57c91a8358a54b9))))
(b 178
(b 110
(k 0xab17e86a3e8892225f2d4a51d6a9c4f921255b14869aa348e64897e8d)
(k 0x1093bc4b612888ba7cb54992dcfb1034995910538927294e4ed6a96eaf02abc6529c9667c898c0cb33e6127d88b444832228f21cb32540e6894792a41a35aaab))
(b 98
(b 151
(b 190
(k 0x82a54b327cb70957ca5280a225991aab3d4bd)
(b 176
(k 0x95cfd6725d5743428e172f0b95587ead8097052d97241a8c951e61737)
(b 197
(k 0x2df134ac6343d3123c10e9f97a568791e31d5c2adf697a021c6164a885224ab2349595d1c2354724c1688a625e8ab2349d2f60a09db7cad532f4c737)
(k 0x44c4265697a524192a2aca327eae8d135a3a0a989129c860cde1f11))))
(k 0xb71f509094bc556438fa5796f03214fb11f51a127d81c9f56ef9060a56f124d465c912bf2164191e4eaf41de933e8da7c83935d2d1d4ab8483ac34ff2756eb3))
(b 202
(b 74
(b 126
(k 0x11ad52c4ab10b1fd124986a8fc7f124fd24d1aa321499)
(k 0x2072b434fa8482361aef424635fa8c692bcab2c4112af498fe2f82f4ac7d17d2e5c87317c4b4f87125c831d50b2ac951fc958961f8aa2fa3546d5))
(b 151
(k 0xfe950833ea22238be3191a4a9de5ca76255629d036cb4fa3a83ac2d3b4892a107470fc6717d1aa3082c44e241a5a0be36a8d1a9f)
(k 0x10d27c85264a3046af546399624190a4a83a93ab33e48d4fa07091067c8fe4697e47a1a81adc4256681881bbcf54b61a93)))
(b 82
(b 210
(k 0x55a124fbe47d2fcb709d2dce6259124890e4992a5c91f1cc8723556113112353e21aaf27c970874ba551358b544453a42922439261f2d5445094ba1ab3)
(k 0xfb55be4bf27c20c8f559724a92d11d2f4e8fe4382ac970dd1f3f05f4ba2697a548758b54126f54f93a8d9223f88eb549d3e52f4bacc23d5686a2659a568f8febd))
k0)))))),
(b 174
(b 159
(k 0x2132f4b5173cc8f46c46cce86a12479169d)
(k 0x26eef21d451b19ce1045c0e4a8d8af8ea1eed2152d034cb6e278858bcce74a94b2071d46d474ad2f28ecd4eceb09069334ea20630d4509b497682a3623d3351d0d968cd2cca8c0cbb43d1b275c311))
(b 125
(k 0xd3514751511d1f52a9791a34873094e529435310b495dce10b2bb86060e13eccc872048d86a2f1121a43aaa1da439e67d309021cb542b8aa8892a829261c91a4090eb487f1f4873548d204c2f9)
(b 132
(b 200
(b 179
(k 0x3a8cdce29)
(k 0xe5222733b4185aa4a90a2146136c5b33622768c47f0db399023a8fa309da989ca20c731d48f2547d1fdaa4325aae9aa94a3a768199cc831fe362648536d2d25469988989ce0a1ab5b17d9a55))
(b 57
(k 0x35889cc25a616aa36929fa86a0a8d1fc693944a4c288a5a828cd20caa8a9f50921686845b551b54652959fa92a2a3b612979d42568b46d1f7ca4a9688dcf545525254b47d888e74de1285)
(b 226
(k 0x23e859cc6120c5b1fc47e0694a2e86a22878fe5523c07e75398d6218fe4780cc7e731fc5b2c48f70c6c4468e9ba5e81872b851185a2a87a3e8b)
(b 239
(b 31
(k 0xdb0c45188a1272cb44a9aa468824c8ba3e8e3051a4446063e4858da5ae111b4fe2278aaa70a2a75)
(k 0x148eb09264690fa41984411c4650f94250a6a8d23a8c41f4ae348ca0a2f91a50a07e992344b1a4c22bea3c45093aa2c264fe399063284a38839a64711f5c23487d1fc8d1a4c20fa98c4529424ea55))
(k 0x81cdd2f58d0f10a8891ea49034453e58cfc36d1f1b)))))
(b 146
(b 108
(k 0xbe1c8e2328cf5505d41916328e23f90e33cb41f50a458ce578bb051e682a3a989f220ad58d93351c8b28f1b19e2261)
(b 96
(k 0x3ed3b16c8b2c47f19c9d9070b)
(b 102
(k 0xaa7f4fd2f4cc670f34ce5a58d3b84a7f0b)
(k 0x11a5f6a984af2546707f959f68d90627f0546dcecb91112bbbb16b1817d1d3f4dd0781858ce13f19a5ee72563f9168d90747085356aa0fae596c2c720a3e2c5f0b17c6abec3cc5e9f9b697c6e6657))))
(b 160
(k 0xea72abd510c4ed444851fc1fd1199a1e859da5511723a2282a1eb39066708bc44eaaa84be1ae570a0b1b0e240ad28292a474574ad3b0ff0b3a91b09)
(b 181
(b 62
(k 0x11a1289d3ea0a408259f481195294c5c33307a8707d708aa348e2468e44a5deb0ad2b8aa29da369995e989335453b23d0b21e225861275)
(b 76
(k 0x204850149a451428e240a5232b848d1ca4283143a5232cb4468ca39424339aa19d1b8889f99e520a61275)
(k 0xaf22c6721446e22949d5091119f8b4b947d5248f4a65a8488dcc509334eb3322296a52388ea6aa1239)))
(b 188
(b 76
(k 0x88d1d574cd1f085415f28e84a968723a9fa76a1272d74c9ace0daae8f8335c2f944505a38814c5093965e79a2e49030995323491a5784151a396a8669cc611fc693a9e729)
(k 0x1093b4f9444392626a885255f355394447028acb426a7540d498897e728b2b951111f668ce47ad7317ca5ee1))
(k 0xc31141481094a74c4991054691696abc4dd55309c2968712648d829550922ea8a060af11474334bd171a67eb1a2a3ce1275))))))))⟩,
⟨(b 177
(b 99
(b 102
(k 0x224ff32cc703a65aec95)
(k 0x7fadcf52ec252b77f8f75d9ea4b93e8b97acb2a44cdee3de1a95a3e9788fb7d2e7aa8cad15a254a327484aec8b8ae7b93b37534b647d2d355174a4185bead2fc7e25a94b7d5289))
(b 171
(k 0x12e4c8ba550b41d2fc3d2ec79244b0a14930812a9962b8d649a54256a35da6e869a67d05d438fa319ee5ea2e5490a4981752a5490adf8f9374ac7d5850f4bd0d5442966f214a5a689)
(b 126
(k 0x891d41211fa243a0ab6142902989ab0903a8d51265afc1dd7644a2ebc9265f93725cbb2949d3fe127290a7d)
(b 108
(k 0x1212551240c24af434911e4852fc1c596b703f7f95249a067d)
(b 72
(k 0x1d52adf16a54974853dc529f4102a36fadc932fc3e89328c732d5273fda64fa3f2f)
(k 0x8494a4c8c6892b4f54348745cff24c5195e1d4817f8c24ca2e5292642adcbf063ad50e529260ea5fb4c8712643adc5d3dd1f31c672f))))))
(b 167
(k 0x10352434a5e4ac5d5e863a54714ec240ba46c5c85197091dc57958752d4ed5248d8d859612cb7d92677bfc10ec79794a8f899b1d474bcd55e9f632dfe499291ad4b225094dd3347c7798f0d24e2ef9)
(b 142
(b 174
(b 108
(k 0x19caf4241f48d3b55e693c4932142168e3ea6673915484c2b7)
(k 0x4068ea0bed293bc554cef92f4999f64c8694cc8f15e5673ad48d2ec1fa5e24aed1f4d27da8249892bb5414050d24cfb46abc22e8e479ce8d8e524d5e39c879588f4ad1b455eeb7))
(b 168
(b 197
(k 0x4552943d17094a345724e664e90e42c34f10e23e90a3492a4483eadd7709)
(k 0x2365b84a4af093e5151c93b550f93f6361a4b78a9850d09ab9e127ea024061a16e5f23d1b25e52751332f8ed4a486a528d57884a353a7c93e89))
(k 0x17a8927425f1b849f687b94212b55e9f6a9a8e49be446e1a18e4ead51273c5cbb)))
(b 122
(b 156
(b 123
(k 0x95f28121c691c50d42407eaf869d4275fe869f27d)
(k 0x788f214b80974292fd1e9a49d449024cca4265f6349024aa82f91162f4994498e7382521d2a0955198f414bd0107e96966bd264eb0913715cb64dd2d224d27d))
(k 0xf924cb715c9d04a4d378a24ba3295e3e9ca3aa1a4baf4db39c44a1a698d34345f5ea6ea995a73884b9d3b171334acb63491e5b9268f87ea5a36ff))
(b 172
(b 174
(k 0x4ea25411092b91a80a5a4f8d297ad23e97e117415b9d4f9)
(b 168
(k 0x4bd0d14d4d515372ec9d0ed8da124261a9b9d49308d4b6028a8ba769e28697e4b6121773d515f289)
(k 0x8ba1cf92748491a978fa5d93a4c84be830d4251f534ea8b88ba2a86a350927c51be4a927512df)))
(b 174
k0
(b 182
(b 97
(k 0x1f90ec7282788ba07f1721a78ca51a428519d45d234294eb2945e123eb7c9301eca4d26aa12528ba3ea625f9daf70bbab5be0d542533b2a3e3eb7d4a499eef9)
(k 0x3a96e5d8fa0fd1a7cb7cbd22e739ee5da4cad))
(k 0x25f092f44a5154696e2247d2351f49cb784b7c4696e8a9266a9e212ae71d48d4de12f7)))))))),
⟨(b 117
(b 168
(k 0x14d0a9745cfb2a421697849f2469527d93a1bd0b274a994a0c369227d91a54a8c32c973fce7849da7c9f69506952646b0ad29894980a1676a3642a1e8a9f6828aeb2d291a4b0cb4fb12db8d261289)
(b 180
(k 0x116852a41ad0e8783e54b2b41d17378848da2f1bd16951014b8e65488a4ea1e14a694582ea948725c8b5ea241be2e8092ea390f25d7a469164ea0c358b65292e44916a3)
(b 174
(k 0xa595a467dc042569f2faf4425124a8ee7d93a8b)
(b 186
(k 0x2cc872348b08b95a54a50ca4a94a399064f91a3b8c60f94a91b2b37ab49d21e82a1289)
(k 0x8595c141f295a38ee8da52449e2a52a4fb20e808952254a6d947231ca41a523ba4678a0a13f2b244e525cf15182eca5493b52b4245f46d12bd)))))
(b 112
(b 180
(k 0x224ce8d2657a21246cb50527537a396c4a9224080fcdabd1f51a6b21246a2c1124d1f612949224b9da7c9e2a5)
(k 0x8d25c1523095b547d7c9324e91278a944c8f51f4997c88d789b6529122126d22491a56938448f68e2065b9ba34a582af42fa6626a568d8b652912225522348b15d27275f6f7))
(b 142
(k 0x12e85244952651b3ecff1170b)
(b 97
(b 114
(k 0x356530b46d230697882f085349bc4f21e163bc3c356a64e9ee5e92b54d33274f70ea95a6e35c2e1305)
(k 0xff1292345f82a2ebd1179ba469d15c991bcfb3dd0b2927aa12949e29189d02ad7d7a85a3517214f7828faa9))
(k 0x1164b83aa26bd48d174f8c2568506127ca554a4e952f5))))),
(b 160
(b 121
(k 0x49ac4f51fcab28c3fa4e259563ecab3da0e43c84d1d074e451e32879f5270b12b2adf63f8425331923d29134ed2acfb49bfc0c69fa7c937d9ea2ae0e4ba8e3fa1a878499f67517536f7)
(b 116
(k 0x3ea4c3e8991372da4e8d41c2268e7d8888578b04499323e9224694a28e7d609562648d51c2c86955234ab2250d109468bb2d60851c9d0d41df62148924e4da35eaf7)
(b 151
(k 0x9ba34112ad879f6f1464f52c41d50f3052a3e91e0734a9232755d4706d2364e4b16c4aa95470b)
(k 0x87bfcfb11d3e9460faa53edee9b42c21e4cb055a859627d8fa4982d9f4e52451d109a39230b3c54703))))
(b 151
k0
(b 168
(b 112
(k 0x24e869db0924c2449b7ca1a59bec4d97af1)
(b 172
(k 0x182f94347d26c3062e8da1a61841c5d12a920e769167a8f5434d61a536b3)
(b 106
(k 0x76aa51f43c45d525e93a4f966ad859c24a995bd505)
(k 0x8f88ba3e49aa4b17a9f2869824e93e82a1e832cc534ac05d2355283294951f52d60a46879661522fc5ca54d4f92550d30c1d61254926b37aa0b07))))
(b 165
(k 0x1032b4246067ca0ec13ec930f6609164b91a568a92448b4e48744aac2f4daa3)
(b 159
(k 0x8508560a0aa5265033ecbd07b49aa40f7194da0e4b84ba648b7dacc42d0f49d2f30606768c14bd0b7da8c40d2a0a6ff22d6620d7a5494622f2b24d074cca93ecbd28df2ab)
(k 0x21e499831728cfb03ac65461233722487304fb55c2c2f526569824a94a12144c5c3ed2249acd563ebfca9))))))⟩⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker1 : ((((ClosedState 279 (0x26000308000000000000000000000000000000, 0x4000000000000000000000000000000040cc8004000000000000000000000000000000) ∧
ClosedState 279 (0x10020800302000000000000000000000000000000, 0x40000000000000000000000000000404420ca004000000000000000000000000000000)) ∧
(ClosedState 279 (0xa0800300004000000000000000000000000000, 0x40000000000000000000000000002100420ca023000000000000000000000000000000) ∧
ClosedState 279 (0x10020802300000000000000000000000000000000, 0x40000000000000000000000000000000420c8000000000000000000000000000000000))) ∧
((ClosedState 279 (0xa0800300000000000000000000000000000000, 0x40000000000000000000000000002100420ca023004000000000000000000000000000) ∧
ClosedState 279 (0x20800302000200000000000000000000000000, 0x40000000000000000000000000800100421ca001004000000000000000000000000000)) ∧
(ClosedState 279 (0x20802301000000000000000000000000000000, 0x40000000000000000000000000000100421c8000000000000000000000000000000000) ∧
ClosedState 279 (0x2400a0800300000000000000000000000000000000, 0x40000000000000000000000000000100420ca002000000000000000000000000000000)))) ∧
(((ClosedState 279 (0x20800303000000000000000000000000000000, 0x40000000000000000000000000000100421ca000000000000000000000000000000000) ∧
ClosedState 279 (0x422800300000000000000000000000000000000, 0x40000000000000000000000000084000400c8000000000000000000000000000000000)) ∧
(ClosedState 279 (0x80000000020800300000000080000000000000000000000, 0x40000000000000000000000000800800c20ca002000082000000000000000000000000) ∧
ClosedState 279 (0x280020c00300000000000000000000000000000000, 0x40000000000000000000000000000000c20ca002000000000000000000000000000000))) ∧
((ClosedState 279 (0x30800300000002000000000000000000000000, 0x40000000000000000000000000800800c20ca002000080000000000000000000000000) ∧
ClosedState 279 (0x400022000308000000000000000000000000000000, 0x4000000000000000000000000000004444cc8004000000000000000000000000000000)) ∧
(ClosedState 279 (0x80000020800302000000000000000000000000000000, 0x40000000000000000000000000000100421ca001000000000000000000000000000000) ∧
ClosedState 279 (0x10020800306000000000000000000000000000000, 0x40000000000000000000000000000400420ca000000000000000000000000000000000))))) :=
⟨⟨⟨⟨(b 157
(b 171
(b 103
(k 0x10334c6b1a68f9fc9d3049329434a1e699e6228de9c86b1ddb64cac412ed39789c95511074fa23edf43d033edb607a7f05f3f8f65524c672c53201ae3e2124a1c99216510493486228a767d95d169b)
(b 115
(k 0x106ff21cb12166daa21fd4142d16652746d1368d9a61cc611b5324e962e50314384bdb687a6c46d0b4d9ba9da2d1f2b87d3f887a3a9b2751b5043763687a068b47cc285)
(b 106
(b 95
(b 98
(k 0x8747c3f0858cd0e319ac9d10f6f9f6196165710baa9f6839b6c1)
(k 0x8dbfdf69fa5e8f9e681c740ce5e074c20512a97d8249a644c4bf188ce7f89284a3639c3c7d87fccd0f3ecaa43cce549768fa06db))
(k 0xae8b2a874590a4db09442d163d9b6650c28887b07f2f8c6338748b20c071ccaa42c7324c2521e79a3e839f66132a644991688882168060382a0684a0e8c21399392519729767d))
(k 0x1110a93e9168547c41d0a993949734c552e481))))
(b 174
(b 106
(b 87
(b 179
(k 0x2567dc746911d8f9626fa764ad5d556168b1ec476a27d)
(k 0x8ea57415456121a8ea0e435b68789ac6d2547d0b1473da3a85cb5f610a692c50b0ce2a8fe7b95c4411da8cb467699160668b19c7b958349847d2be362bb2d43e1719))
(b 77
(b 183
(k 0x55066217291c4aaa4a6406735524aa812746906633a16155768ea362486945a147d93a85a36b483d93b732163d93b4746e5a7d)
(k 0x15682b8a5a949fa53b746503fc6c8b42a1e8ea5b1912b8ca0a79a7a83a0699a16e5))
(b 92
(k 0x29d0471254850953d9ca42881a56332aa52991a442dcaa8a3a5f8aa4a90a7d)
(k 0xbc811a5165539428f0b888d24e9f421d16859ca4e8d29508db6d09198d23e93a5d86942c28c6c4940c42e3288a3e3945a1403342d3255699f6444fa4e83bbecdd394854655e93))))
(b 103
(k 0x21b690b14589949a1e4ad0b51d1f3fc24af36c1668b95a1e0ccb14c8555793b11)
(b 115
(k 0x21242d0437c7f0fd291ed0b2c49ab751675274959a6e5)
(k 0x11106131a147f274db194b103f94e122f9163ea0e948ee328772147f1f45f0a67b27622991d4445268c9664591f4447f34d4a6088e984194663dc44e51fd3215f1121509394db4653a83))))
(b 159
(b 166
(k 0x96c2ca54152512f5292d24d0f40c6185a6c0d70b45a363795e3093ab1)
(k 0x26e5f1b24c58a1697c3c12b46c9daf9a69b41cb93992b18c9d10c8b51ce72e65e216af22c2bd3653917474189b42cb10b142d365ca2e1e34c9b42c9d39d2703))
(b 183
(b 172
(k 0x7552d1c3e8e26d9321a8da4aa744992a5488347c9703aa2c3a3292a4cd040ae83a3a3f1d4d851d0a834eb0447cb36ea1e4983da6495294931351f4c2459668fa1287a6e8f0b)
(k 0x38c9309357a1e5c9065492e4c897c6d3b0512b1ed364a9324acb92cc7d2565e34a821ce7d4e85cacc20d322647d4dd1c39ece5ca870f0993b97208559cc5363ecae16fd))
(b 177
(k 0x9d1ba263034e8aa4b932830fb184f336e822367d2655e23761424bf0c3314347d15e3e9fb194285755f1942541435614a4dd3aa6c2c925585514c612a0a6a86a0695)
(b 180
(b 179
(k 0x26d0f0d2288ab2b264494fb591ba12ab1264dd79d852910a3893281a53310de26c0d6955890af32e483204fb458799553341)
(k 0x25624cfd215034d9a65c9cf310a7c28107634cacdfa13642cad033ce62b095edd12719))
(k 0x8fa1e3193afb09558897a332b39d273ed074da06fd)))))))
(b 132
(b 106
(b 168
(b 87
(k 0x8da52d54c4a3abe85a1e7fc4442e570908388a4a959fedd)
(b 177
(k 0x8d0552366e41820e6737409f6d53fc994c44d5256ea225fa1415e7e979267f8ba95)
(k 0x95c24f94291a6a8e44751b7ca1e7e9e28a9fe27efb14cdb4ad073fd0f889849509b9ce221aa2ac44e2359ca3f8d214c4de8f114bd1d454ff424fa14c8b1cd0d36cff3952b2d)))
(b 165
(b 105
(k 0x414351843e4c26510590a1298a1442e42aa9311951130895a17214460a55)
(k 0x10b39a2c3a828c2c49415169518427f21474c2aaa128c8445f67ccfd1b255196d92b4951d0fbb4c84f94c442d67194151685))
(b 159
(k 0x90bfc4668e2566941dfe8b3e49508b4088cc0cf946d054250a83c3d3920a8c839906a7d1d5541cd307b39cae0624a21119a3a370b414f9275fe7d)
(b 156
(k 0x9946c252108fbfd174143c4ae5e09514d172b36dfe0eb2b87bf41a8ca107213fd320c70f22c9947d0a36c8b2652af9)
(b 155
(k 0x32a65071f4dcdb1b608bb0a148d0d60a329aa3a81edb6b5cfd4f47c3091a388f6429324ed1e2200f8aa5710d168324d274ae16121889f28a984971952d1d44850a968ca3aa2dfefb)
(k 0xaa42ccc5f254309f67fa3283b4d05))))))
(b 103
(k 0x22d6282b6c8334d033f5073fcfb1167d9fa82a4239b7c15d0b11cd39683bc3cff1acd324d621c53af110326a0a41a0ee5)
(b 94
(k 0x23e53119789ee72a147d10b6ea0e1baf937d073551a72aa436cdd328ee839be99042c44f26e825a7941d050ace2d57b87dd1d3f49d0748cff46cc76d9ca9d)
(k 0x275fe49c447d84ec45b683bdc195163b8f249a626a90aaa89a8c8eaf137ce5097a3e859acff6ea0e698d3264770d38ca0e8578814d0b1341c839f5ca97))))
(b 102
(b 106
(b 172
(b 168
(k 0x42505355111f26aa1e92a2a61109859d40e2dd888751f4531c5ab2d)
(k 0x7d274af1ce8e95e6a89d4751978a1e7ccecdd266909e28e9f279a8e8481fc9d474cdbaff12171a5a0c2d5464f9a392139cf18281956638a65ba1638ea1f21374f9425e70b))
(b 182
(k 0x96bdc4f147495ca71a0a988819fd1173890d8d311ccbb4a4f9425e70b1ce0c33f19d054252d1f5ca5783e61763425e6d3)
(b 177
(b 168
(k 0x7514b5471255115250d4c456e6e83a7e97b9c3e93a54932408e2428eaf3)
(k 0x216e541cf10c242a0657851daa7d4c48d254752144b4fa3b8d62c8eaaf85bcc066992a91a4a8ea42c9d3e8f320c951d55ee7))
(k 0x3ec2d07216e73f4f9))))
(b 94
(b 172
(b 168
(k 0xfed5424753e40eb452ce164ea0a7ca3a8bc448d)
(k 0xf33e42432d7897e719aa7cc8ce70a92649d78c5c2751d889e2699e646888abdba7cbfc10f78c8509969f28c91a579ce21e7939c1d4f1b09ce8ca5b4788832abdbb0b))
(b 187
(k 0x10b1fe57bc49d3f53743d1340c8ba1610a9d819a6e7)
(k 0x10b1c4f118c8d1fd413e4d33fc42c5344e5a1526ec2d332bd1144e0e3b98e53ca969a06222f742c42d076ea0663a1e331d4d31113e8dd5793287c5dcf05)))
(b 103
(k 0xb1859f2f3222a0b9d3b41c162f34b5ca7cb4c355e2849fe299ee7384c95e7b9c72d39c75889f2fb1074e8ee1dcb114de60ee996982a9fc7d2341fd624ec450334dcf05)
(k 0x10b1dcf340cff1ad1341d3b10b3fe12839ce8aa6288b4c299a672a26818fb1908b78a128c9ce6e9ee42ce33c4e70794e9cef751e22fb))))
(b 172
(b 87
(b 106
(b 180
(k 0x3dc444d5789be1f6134748490a129f8d571c143de224189ac455e6ab74309ba15f6343d2b9083ea1e12f3)
(k 0x10551d112bd1d23e8894a43a8e8c9b612d69c4509485ba788f147541424db374f6ff1094686122d1942682df11d789ba1e76551cb323a8d56d358490f20c1fa34ff47622f7))
(b 114
(k 0x5f1216e88e3e9aa888763b83ecb4554254105395c82258d2dd465068b047859a695)
(k 0x37c871ac7b374632168c9be84a826d9aa799ee1fe85c25ba8b2bc464ba3dc8b1be833fc6f98c42cc27b53a5d11)))
(b 103
(k 0x1e49d5044a8314c7b22d1b06f9e44a90a226a9211e49d78cb44193437cff22d367b8a705)
(b 151
(k 0xf246916a720c1170b41a749b14e3e5114750523506f7)
(b 183
(k 0x1fe3d95245acca503ddce85418c67fa74429ce789c68293a274fa9b)
(b 191
(k 0x42c9d48c1f5370513a7c82aa2cb326c9d7f94add02acb46d25d4e4e9362372d41532f107ca2d0b5054e4e9051947d21536df)
(k 0x132e33e422e129ca5a929fa82b740837ca35ba4d994465e2828a0bfcdf416125da3642461137050849653230d05ba85))))))
(b 106
(k 0xff14c73ab640bdca51ec43da64c5210b51d3dcbf3e519429aa610879fee51e8ba1e2590cc5d4a8f13fce33dce708385b7caa990a5396167c8f9394e747ce31aaf72b82ea0ce74e9fe7d)
(k 0xe306ad6c854e81488a5f8fa9d154d51d49773a265ca0cd317c531dc0ba83739628f9a6298ee95)))))),
(b 106
(b 147
(b 174
(b 89
(k 0x7e8e98c4b19c771347f004210211c63a93094c350950551465be499a48f14b2f91e3f8ab90d3f52d3349c7e1952612572d95151d511465017d9ec07e67255f62d8d2848aa3ec6916cba9d)
(b 103
(k 0x1340ca93808ea084d2670ed4e8ae269741f637574ae4ea640fe122f8ee7792624cfe4e8b2c95014550d475f67b)
(b 159
(k 0x3f9343bc767b23c434f62ea45091949307b454ca5789d15cba308aa9915584a4a979523491e49884b7c86aa5172229cbecf675)
(b 102
k0
(b 131
(k 0x389342693a22a4d174c6890e9405092a8ba990c6238fe2c86a5b952479192a43f9530d154f675)
(k 0x22491494d911794bb448913010b76ca12ae9f60c28923c7e4892d22f1f0573a8e3094549932672212914bc64265125b92e3b91e348fb2a47b2dc773b48f1a409afb4887a2d91e34c34ea9f))))))
(b 142
(k 0xef13c7d8396eefb44c971fc3f3da571754d3b2068b83a97e124996e2568ba3a9116c6125c2e8d23d9e5f6b121a28f2b49d3f0f23fcedf69d0b21d4b745e1a8f92a4981d53f0d42501455f6f7)
(k 0xeeb118c7b37c24ce2448fe0fb20d1cef1277d8fe4d18cf717132348f21f64d6f8ee8b95a4987dc5cdf0fc371e4f647c1c9d)))
(b 142
(b 168
(k 0x931178a872b66128ea03551341fd6e49c7c691093f8d2279fa798f25f93a214755bc345256e2e92a9c8a4c35114e5ca07fb295c9d5fa3afb)
(b 174
(k 0x17501425194750f0ba5fa2e7da924e85d2c47b0fc7f24c9d8c892b94fd455554756e6107b8c8e24e88cb95393ecbaaf0fb889fa72aaa7992a2e87d98c8524c7b2747f3ce3299)
(k 0x1631924cf34253b0269ee33170b17ea1e1329d445474e4af24df6869e651a12e5)))
(b 102
(b 174
(b 187
(k 0xa08f42d134b74350f7e8cc2be5234a2a4281d47a334c8cae54043a90a8093a269e4394754c8f25789a95)
(k 0x86ca434e12949e49d0d376a54b749cef0851c58f9293aa08768951e848fee51014aa1221ab7425cafb4b4f3))
(k 0x998bb951d1e4d90ef72c3c8c90f3ed3b729da3ecfd1e4957b91e6cb14b912f729ea5b93a8484a5724ec3deef3))
(b 112
(k 0x18a752dc3f18c21a8c9d4b7265e67db7c5ba747b)
(b 172
(b 174
(k 0x2de4ae5424bf4b42661e8fa131913a3d8c64c82aa64f75f9392fced13319495412ea242fdd272932bc9ee5ba228084fc7501434e55061225b1d5051536457532e5179309328fa13394363275)
(k 0x2122e93e0cc9c9d32f4051d1ed0962b7c7691224f1d1a4449fa728fe5762bdc632c49d))
(k 0x8495cd23fa668b9de4ebfc86a2e9c9aa075a094e12df099c34ae6a93af713a057298d25b9323db144358e87932f36f85727d2f47d1718c9d7b962f5))))))
(b 142
(b 186
(b 90
(k 0xd93d4e54453b11b68c04c7274d347d0d07d4e98e5592a56a3e55da6ff13d72a068fa724451f40e3296a76fb03ea4e06869f6879a70b)
(b 102
(b 74
(k 0x46e02d13fc255a26c8fafb1197da030b34cf3)
(k 0x40636819f61313c3ecee3789f2734c274e2589327309e9f236589067f89e3fa160172711c9f9d9a64b0598da7669a1642e3e464b7134af3461a4647127df635cfa2b))
(b 108
(k 0x1fa24912541c4da2e87f5ba0c7315538834cb45d444c67d)
(k 0x99399060bac72145b1c4994ed2e632549f42c4a87d424f747d0d404f34b89641a164883a89a2d9c53e6f0e617c6f20d3e0d2834b8fe2d95a10b809749f4c88312cad16d2ab1))))
(b 90
(b 180
(k 0x27e81c7d01119498fb47e7e4caa65bd1c8fa06809f640503444aa425a672894a4cfb3953b1a251ade1b67)
(b 174
(k 0x11f0849f4e64c95b3509d51ce70d3a41f5ca8f8932761b533ec21a7d6993b4ea3eb598e778be7dd9cb3a3e92aaa84a1b03)
(k 0x232fb42497bf449c0c779f6afa06a9a6e11958becef4065ed125e9faa69d9dee5)))
(b 74
(k 0xe54dc3952a4ca6e81a22b13642c52a4f94625942958164aa932647d254833ec2663e86ac4d3939e70b05bac5320faa118d2e569034dcf33ecd31fd26ff)
(b 66
(k 0x2fa7c771fca307d4187e34a741f5ee9f9fe799de9303ecb4793ed3a629a616e42a7c77274950e542d063bbed62274ff0689c61b0b3bc1f53a279df3b3cd2727)
(k 0x264254ee568e642cfb1dd32b128c2763ecacc6399e69d10b3fe1a3e91f4ee7e4ecff8195a7d9e693)))))
(b 134
(b 90
(b 172
(k 0xfb1d64a4c265ca4f92a74956ff1d280a12269323eb7c23dd21f4e9405be87a1a2328fa1275203274de7f0b)
(k 0x11e9947d3b4bd2709ac2532ff404426164a90a7492626f09809caab10b4763e6496e88a5e49a024c9caf5096b4dfe978de2848f4fc85424992dc7d85875284852447d265bf0f))
(b 178
(k 0x54a8c7f2acff3ece504caa5ea8796e4fc4b1fdf6f71ea8ea32888fea9a524a8d213f63255374b5fe1f679255ee5589cba5294b47d264b727e94952a996e72c661693)
(b 194
(b 66
(k 0x76a54318ee0f29f41beca11f44890a7daac61106a30a92ca163e87bb24ff42df693)
(k 0x1327b8be85a7c951bca123c0f76fa16574f8de4795289202858de27dbe042c25f69f2a5eeab0663193e47a76a311d648fb7f956548f53ecab7b9b21f63f13c6f3b50f10fa6a3e1693))
(k 0x42ca323c951fe320fedf39428cde49c2dea10b46532b13fc8928c729ea7d946132478fb193ee166ca4e6e5b))))
(b 118
(b 186
(b 102
(k 0x3eb95412ad2d1fea1a4e06f699a47f555ca79c3c1be1e364fa74a0257932798699ec472c47f4ac64055339ec491a52a728fa3196238956d1)
(b 92
(k 0x7d2e9a255b7c4a8b6b13d4809ea559426f43c579423ec5b43c76a36d14ed2a7b)
(k 0xc70f27c3f26443cba508f24f97e7b0976f897379123d92aab0ba389320ee91255620fb58a44993180e3117da4495264f6d1)))
(b 174
(b 90
(k 0x394fa9318541134570ab6f8fe499ca939df0f057ce49a848fa76bec192956f9de479524993272a4ed1)
(b 178
(k 0x7184b44a135cab25a64a767da7e548fe93)
(k 0xf31e4958ca4d330895f92a49b4411f3f34e328eb5c3ec215563ea3c5b27cd1264c6063449332b34cae54818d0a8f4ecef2a43e9de6ba767d92a6896d2727)))
(k 0x207270fe64827c64792ac954fcd11fe7654c1c23d56498d12547f40cfb324f64cac4f31a244942429464f932418b19ec99254691caab10938b4440556388de42a1e3ecd143cf67f839e6df)))
(b 110
(b 178
(b 141
(k 0x3b95ca31a2893d499214d723c1397ac2cea4a88ba548f6890a6f0a385a2e879ec14d0a3a8d24a82c9d4791a632465da478714bc771bc571eda293)
(b 102
(k 0xfb3944edea96bdc478f745e3e096759da5ad1065444b759529869da1398cc34e93b63e4e4d1969e70b)
(k 0x12d0833ab449943cf535c22ed73a8f745c4d689bc89096c35ee8f9f60eb0d25dbe0fb419d49935dfe57089858244eb1f6892e9d9ca7b)))
(b 174
(b 90
(k 0x93869db0f2ac5947c465099683724d0f134ab58a22fb03bbbdda2fa5a888c67d88bbbcdf4350b2a4838f8c742c9d24d173ec8ed1)
(b 186
(k 0x1124c8ecc6fb2744735c4b20c3ecbe238ce3b9064e896ab096097388ec771942f1d49931906d100f3b8b633a76549533ec4b4ec9910aa92748e93)
(b 194
(k 0x2d82fa445b318ce0c6714493a4789641bec1dc5225aacc90a98c9f63dc533251e930938f88924e1a7284192c9364844c7ced24cc6d1)
(k 0x533ed2b31c324ae4792b23cc6d1075479f638a760c68f50c93889da6b824c573a8f2d135d924b))))
(k 0x7bc5cdf42c87a167bc7ce510f6f9267ba16c9)))
(k 0xf523e6cc65254cd2935ce53248c9b211f8c8fa6996e16649cb373dd0f08ca65017f9097bc9c1472f72a5ab28ff649ee84a070710d8784b9c6327aa024c96e8490f4347d425a717))))))⟩,
⟨(b 162
(b 185
(b 97
(b 126
(k 0x2131f36ca303fa6846a3e0a4e9f229ab7a3e771335c1d51f0b)
(b 112
(k 0x1352a7b17e631145f8be8d42cb29b62722525c2fe5b377da8aa991e75)
(k 0x8bbcd072fd130ea29afb43d053e50b44c2aa2942c24672e8da49d0541c52542a3a9afb42d0f44c56a27392947a8b03f479053e5be8b90589a6e5153719d6115a9bac339465f6db)))
(b 103
(b 132
(k 0x8f20a3a8e31d2040e33383a3a899f287a0a659bc0bdbe7da26478d68b1f2388248fd1a235020d70941c811047923ceaa3)
(k 0x1043ed45519ec691c48110d5310907584bec6b519da74a3e97035c5cde3a9f684a0a1da75458769d5413e5056d9d2a102091afb28c7e648dead))
(b 118
(k 0x22c0a6aa8289a8528c8f25c4110535a12518ca26ef94249a8d)
(k 0xe27d89a811a48d1ec971e43e5093c89a0d3091483a94cbd38a844e4e24690a1a43a92e9c97a3490442d393792e5e9c5428f0357d92e3a8c1388ca3c8a91b45f5141d6129754c1061235b051aa3))))
(b 180
(b 112
(b 85
(k 0x11b370d47b10596a241b48d25bd4b70675b9da4891ac1)
(k 0x469046506d7a91a16e489ac8d23c5b66696bed82494942052e7a8ca48a123d8da3c8d41ad53488923c91a3287686a751ec6d255825bcf44b4ea89))
(b 100
(k 0x3ac24f74e409a353a8da2ea5c952dc4151a3cc9758539849da5ba844e63e8ca622252d415473a6269a8b744d194251f4d50f79a3a12c6f38bd456ce625a1e8e91606e6b38a4ac1)
(k 0x1312ebdca104e5dacb11d4211d65bb4fb294a6829d226e4750c3d66a829d20ba711253d8ea4aa135a54bd)))
(b 97
(b 75
(k 0x3dc1df079cab28cbd54d3ec5568e8797a0fb9ba2e9b09139b2aa27bab2aea122faf289be41276f8a51345a8a545214c5ee2a4df515b705)
(k 0xf5424a1564bf445511658797a7b89cbde220f46d829c4f910f889ea0608f68e8b2f54d136127b806aa23f5d55d2f505595f285))
(b 103
(b 167
(k 0x1a41cd4a508d23a8f7b29248d2046f0de8505f6d8a6148292443f1bc4123c3623aef4e565979021414d551c2ce4ed3e559465793497437ca6149823796a71)
(k 0xe90e9348de64ab4753dc475eea0a6a92a5a1be1221271829d2a1109349023a89cbe507215051c4de7d882b7d133ed1625aaaaa2f93b5eec1))
(b 118
(k 0x14a2cab0ef2f8ca8789a74a448f25c6f079a2c4d1ac7e8792e8d05597ca635a1e268de85)
(b 100
(b 132
(k 0x43d3909b2986ea6934174748b048ce4de12755d25ee5f069485ee87a3a71)
(k 0xbaab52485494f31c43a8de1a8ba0f46d134820ba41348229ace2a9a84779e6283054b51d89a4a1bce23dd133e53b4d4f3494d2f5))
(k 0x1a9d47b24407582b7d132356e3285d42bd42f8d26f8852685d148533a505424ed38a841e542284530a4911e4753b5ee4947144d16c1)))))))
(b 168
(b 190
(b 97
(k 0xd48490aa30d3d5394c52d3e555535051b44da22a48da5fa1425a9b7cb12a291a5f9da90a9a00d46d6531829742691a389e6418da2f8a62e8c614cb53d50f4dca44a5b65f982658b536ccb45d1b01)
(b 106
(k 0x2f66b4ccb5255b6f53ed3743c2fb2c1e45d1a4715087322d1a0ba2914cea408c6c1)
(b 103
(k 0x6b4354296a0a7121a828e23a9512d5ea9ea028d)
(k 0x15d05204f343cfb24c1ac5725c8122c8538b2cb520c6d9966096a7a8db32c5f0dcbd3043d4deb50d25e9422f9ad1a32cd71ea9333463304b52f4e28f))))
(b 195
(b 106
(b 97
(k 0x105334c144cf528d3745c5b5273cd07968f341d3f82a2edb142468d2cb)
(k 0x16a8d2842f51d4151744db6f54dd0f047c351a3a922429024b85092cbecb1135092240aee2670d165319ba2e0d6ef55e0e7696ac1))
(b 99
(k 0x3f43a246f1345917c21ebd3599695a1a25a330dc93224bd83821d970d17cab0d2f5096c350e0332d5ea25b68f01124922358869245f0846b2682317c4d44812d1f074352f2d4bd05f27b6ce2a3)
(b 85
(k 0x8951b6c2b89649a5ea396acb1055c84ecdc4dcaedb41c8f6599a85a4e8b97a87c4441ca1479069b9125184496ecb8696a5e8409b4892f5b72d)
(k 0xf56d942b928c6d91e898ba890a36da7a47896ae4a38681ce8e9bb2c1a6dadb45d0f18d1311))))
(b 175
(b 99
(k 0xa332c3eccb96a5e9ba2f0d2ac4b60e4da6e5aa4e8bb0496a4e8ea1a8bbd4839968b97a93a1a49d374cd112f559534f545db689)
(k 0xf54b45d18c7a96a65a6d11324ab09b8391ec1139268c67ca9212d659353749e220aedb174bd2fccd4d99289))
(k 0x899b942cb0bca8e0e9ba7a899da7d8d64a9e644a3428e0ec91394b61a829e687846a6e8bc351d10747a2e9b8b2ade1b2d6597a71))))
(b 156
(b 172
(b 190
(k 0x60a6c6329c3c18a95afa8e8b8f62f9e6318e25ca2c18d123a98301)
(b 175
(k 0x3052a7103acedb697a6d1720a9d9b6a3a6643e5e8ea16156ad8ba128d0d6c5)
(k 0x46a8c0754d95b0f2988ba6c49d2ac518c712e51612a75234504f94d8c63891a896d83aa6cc118cb715a839b684a354715)))
(b 166
(b 112
(k 0x31a240355b95e529b25c7a8eac92b482a5280a5a93a5e449ea6da168d)
(b 97
(k 0x15d17053e41b7054d91f2b61e8ba568cca40eabd22cb54d831ab4f9234bd879af1504dcbc8d7a9f255835ab5194cd2982846ab49b87c050b)
(k 0x12b2d443d368fa84974044d9b64692a8596a0bd939b687a6680a6c8d20d0b359aef52ac2126b9ad165a9298795607a9acb28d21495809b6ad)))
(b 167
(b 180
k0
(b 190
(k 0x911160ea532247b1a48d6d81e8ba891ac8d4057a60a6c0bea14589a92906809014492255ab4a5116528a64d81acde2089244ab4a51d58a3888d1d5b695)
(k 0x2ca34912ac8956973013bc2255a9291a389461b6b92b5254ac8d80a1b0f)))
(k 0xd4bd36d46569ae5cca4305366bc7c1829b8391a6d9570103161aad11280a3295a7a62b6cb987a161125552d4da332952cd742c958386da6c4293641837ab52a8094a44b04b92ae3ef9))))
(b 166
(b 180
(k 0xa132cb747d2900d2bd7a8b7574792a8fa3452c8947b24a303aaf41b254d61ea8f65a527da6e25cf551a2e5286b2950128d12c5)
(b 144
(b 195
(k 0x8d10f348b2389ac574dcb9244879729306b2e65656b5c20265569ea41aac2132f4cdea89a562f61e8ba0a89)
(k 0x35c8903ed1255c055a8f9af174d42f51256856ba63e7a82ea6696a24f51d4f92fe0305))
(k 0x12d26d7a64ca4b721cc52944be524bd924d9b68098a8f862aa68fa3c949472b405434ccd74bd7b051ea87916629b6659124d97a8095b17)))
(b 164
(b 180
(k 0x23c4458264a8c8d47ca514644888add1f1ed2d112c13883da8c8b4051a43b2cbd)
(k 0x9b9b9129da56f92f4a332c7144cc941c035a4d470760c4411acd32d5aa394a6d97a83993010bd6d83d916ad26d17254c96086b2f49b6694b1f))
(b 154
(k 0x1290af93b2989bd52743ca5454fb11280a52628c611f7a93647d15449ae9bc4d7a528378f650b2cf52ac444ce8fa262ef9)
(k 0x47e327c9ea97a3a22ced2350185849d431d45c1129b56a3a85bd409b8fa858a5aa1e8591e5cba59a88bec256168b8c619307028e8e6f83a5e89a6e8ec2cfb20a45992608a71f7a97ad7))))))),
(b 162
(b 179
(b 166
(b 118
(k 0x990734c9263e8fd35093429322eaa48d050a14d64c91744a366f)
(b 114
(k 0x92952240e691224d63c8ee40974504e63b844cb4b53e94699)
(k 0x449748d1aca9284851dc9928c3687d0e53684a189c5425a9665c4a9534e513535504952750a254a10a9969ca5a9127d4ca4c24dca8f9464aa86026a16f285a84812548d359129f)))
(b 151
(b 110
(k 0x122ad254a329a8aa2e88a241743d44922134894a8f339234214957b912224955291a0ba912347926e9292a852258210ac14de2e6b07aa548f28e9a8e8e29aaaa44a2281)
(k 0x93174a5142528f25191a14a892148d23cb52ec9c28ca5628a928517295270b08fcec630e31743d2611b48d3449522c1234a30ff3b56b5c8a8e25890a5a8ba9ea6a02e9ce5b79475354f54a95))
(b 176
(k 0x112ad2942455a4ca6a59946791466287d4dd251e4a34994b0b1620e6991f526099689f54a9504d429323b9664e91e4a946628268fa85284951c4b490a59a824acf40e73d50cb526e5)
(b 186
(b 111
(k 0x1327f2249532c71214268d638982ad069a64fa4a912358269acd32250a25a698d6d749c4d5542ab399eb94e29313950c8e2faaa3b95a24dca9884b44b5b2550b4dcd69f)
(b 121
(k 0xba9d2b4911343da54a92143d9ca42a7c268b225a99554853e8e2569da93)
(k 0x1ac9a2f9749527cb11c4772149924c2931b72a4e60a264fab40d6914f8fe3989924c713e86b0d69f35d3734d1342aa4b5)))
(b 121
(k 0x914f4951346d285154b42b4a13949a8525a68896ad4fa76a641753a508c6549461db2723d1f4753e06d969a2291f45517532093aac9c994d5411a325215cb3f)
(k 0xfe7d244931346b1a481093ab49a96a262fa14a3))))))
(b 163
(b 151
(k 0x5340eb651b45d508f23e95e2833d4891b1d40d351558e912a6a6a284752949f85a0715)
(b 186
(k 0x264a109124cb3234e2504f542d394cc753d07d4ca061719ba25554e549135355090b27d6715)
(k 0x2169327ca7c7455504e503ac55273511542cea4f83ac548fa3a9127c146933aa64ff9aaa4f5050a1f417ea6a24d0b8aa2703)))
(b 183
(b 151
(k 0x22aa1564fb244853dd6952425aa142a7a8a896bdc814fa3503)
(k 0x4cb44215a23aa2aa94b4a1495414e48d09f448a8aa4f72cd07689f6284fb46854b94a135cb5294fb3ec5c2452646824e92fd274a9294a4b94fb03))
(b 173
(k 0x24a91254a11f5312cca910a6fa2a4c849a244d3955d1a5251125089a85264fb49)
(b 167
(k 0x22f0f40e9222f0b525033565a59ad23948592a3a6d12a858e51794944d509be4c5225d5262e1e8b2a8444a164e91e87af23f90222f2559d794a95a5d6ace45695281a5a59a9242a3a92892c3dbed1)
(k 0x50d54ff0854995abc92af3244fb4e4049dc62e9ad253b4c4a56245d83a82818fa7da163a849a84a527c1353e3ea255510b9fa3aa0ae28bbee7315))))))
(b 147
(b 116
(k 0xd64fa1499174890429353e728aa09f8698ca588bfcb140c7a8f67b848c34995894a6f93a7fa06db)
(b 121
(b 102
(k 0x4351f43cff41c750e24f9623f8eb1725503)
(k 0x1e4952449907b4ba1644906489460ba3d9a53acb41c42d324a8444fa694e8ee51a3eb5088a65caad08ba24c6488d20fb8884c5d3946d3892a1f67b49c0f6fb268ee4185e1cc5d629f))
(b 156
(k 0xd31741bd52ab11177aab5073fcb9087ac52a48a94a3)
(k 0x2229925493827e8af5424934351d42e2e1fe7b18d134a5011ac5883985a4d18c711ad3e498b11ec7f72a3b1756a6a818ff0809fcba1f8fa4a93f1724d4a4ea44b928cb5))))
(b 180
(b 122
(k 0x3ec9b391176fa52849092350d799a4993b496a2e6f9f425cf64249d27c971f5113b4e23a90947cfe699291f5093b526b3)
(b 142
(b 111
(k 0xed389669aa1a819e69323c24e067aa7e7683e8e2938b9e68696c8f8e28898a799a66b09f8ba7e469a68898a7b)
(k 0x1270327e4e3d87aa7c832bc9d8b8d6913cc1c5269b9062129f28c991b47d2d858a7c9d2123ea4e2e22f1f3ec6d434f6b3))
(b 134
(b 167
(k 0x37cb11fc8323c8527c93264a33a50d40cf312d84a523a926869dab3095bed3996a6223c8524d31948478d6d54ad318489340d2b76a1aa10d52e852a2652428894acf384a0e0f652a25daa9)
(k 0x126a1434e9212a9294529461d24b4fd270f03aa844b52651ace7e12c6b95a1a26e976f8769ad091f41ac8f14672729327b41d52fb))
(b 114
(k 0x47c9f24c0baa9419264a8eeff45ca30912e9e65092af509158a22104f3849113e9da174771f6070f)
(k 0x6b38cb50f45d071f48388bcecf50b326a128b9d20db07425432d388ed58806b44b060ea13cd1a9f)))))
(b 174
(b 122
(k 0x691f51f09f499e6578234e7154aba4275124194a4b8e24cb7c4793e2e8ea0ae3d96c934c9091f5114e92ab3)
(b 142
(b 111
(k 0x26a92468fa9cc344b4da9c8fae5474e94545d2543cd264792a4b82164f2d2253a12b173dc24ed)
(k 0x7d79a4c9d3a47b1174e9d24aac49908b93cc140c7140522479d2ad2523d90622f094a47d4b93945d2949844c247d4453ab3))
(b 152
(k 0x21aa12c4b308bc25a693026c45529f891224932c4573061a4c91a79ab4162a99a854e124d3049d2362e06d96a12631b6b110a8d2561a9f)
(b 166
k0
(b 132
(k 0x126e541c8d45c18d2247926468fa4c8e280c9c04b8bab522234ad225171d28b9c54209a71225529f2542125d488ee40c9f4493a25ae5264fa21b391f52aa5)
(k 0x8b9669f245033149537c81a944354a5993a39a7e749a68ba4c8492a6d82ce4f09245173b4a94f9ca0958aba527394a913993c344695a76c5d26fb))))))
(b 156
(b 122
(k 0x691ec970fe9d1ea992c443dea839fa809e67da5422e9d798d2839fa4b9f6569328d)
(b 134
(k 0xa50d6449625095a429524b9fa4cbd47d23402e9fc7b9ca5499588e556952fb)
(k 0xfd073549064c836ac49d1cd2af52068f9467985d1fd291f4991032e8fe8928e1ea52341fdfa80a5a799468fa2e394fd235f60913fc3c389cb172651f3cdeaad)))
(b 168
(b 122
(k 0x1ad3e8d1094347d46bccfb07f4e92e4792a4c8631fc7149acc175123a95e3e91d4050d4aa227984ebcc8f2c47149ca312d86a6e879f680a7d1ad5)
(b 142
(k 0x1ae664aa6a1cb3784a847dacce924c8495e2da6ef31e64a8fe579664c8a14b4951ad3a41874a55621d23689ab14441a4895092286a353f17)
(b 134
(k 0x14254a1ea3029512a92ce564a9d2f51074f8a3939b6fb)
(k 0x21246cb51f11f8791a252f53eced424c144406b44a8582799d287a360e58a7c608fe519e6424e91263fc5c1fcbad53ce1ea513e54a22869f6db))))
(b 159
(b 186
(k 0xe23941df679a4c142ad3d93e549324a96679826c45414b503499624ebd4d702232992a84b34252d7a9e63e9da434b33ed6269b2c889e6b5)
(k 0x10360c9c2530d489323ea949d129426063da225993f070a17a94621afb0d297c0c7d3b526c510f3ed82236b144d0f3d566283092cca14a52f1f61acb2d425b0943d4a8693af3))
(k 0x2842d8912864e748f6ad0f2a52a4fd35cb5044c5d426a8ca869d22849141d1a9f))))))))⟩⟩,
⟨⟨(b 100
(b 180
(b 162
(b 111
(b 126
(k 0x15f22a9dc2541564e93d41f62224b594d51d84838cf5257690944e2a7527a849e6389d27683a9c63af71513889236a2a22af34d51f4961305)
(b 102
(k 0x25412402698c288849454719d9d4428e3051ac82a6a9ea3a79bdc114d63e89eb7)
(b 134
(k 0x1441aebe9da0a6f3a4b712a89a0a359ec298d6399f62ea26879d2c1)
(k 0x1b49553d0f1cd2529e87b4d13069a98e71f20a849ea8a96ef309292e8e518b67b88e9c4b73cc38bdcd612d11425a69187d184751747308315224358e67149672cb))))
(b 112
(k 0x197152f412d1a3998a38a5cb712625892399e6a897a1ccbd25c7b0d67a24c73314bd41cf38ac6c328ea46895234e25bbd42d916359228788a9d47b1c4e6c1)
(b 117
(k 0x7a9d4798a63d92e44974851cc4958282a128eb2d112347aa4c448ea1a8868991a3cc5d4b811a44c4e9a5d215eabd)
(k 0x1c43cc5d22d2e233052f4933ce365b91932c733b4b72048d60abcf502ea2c9346d1214d41d12bd22c9347c7111245bcdeaa9))))
(b 166
(b 98
(k 0x12ed3314c903ac3d29415a60516587f472f58aa10449a542519562597af5)
(b 178
(k 0x930b1c15426695255a364bcb4464af8da5a8295625af95092ed3324829475092e8c8828ad29105508d63aaf45b5196ec5)
(k 0x448a21fa8c93055ca51a1b4bd51da6659922f407e617a81bdeb6f0fd094568e43aee74a85016292e6b)))
(b 142
(b 167
(k 0x4ae5a86a3e711fcbd22c9d10796a0620a8cc5)
(b 168
(k 0x1172d11c4b4ed031fc8d16d1f133509568282f5424320d012545d2ae5b07)
(k 0x10f314a31ec7103daf55328da643d1c1a6ab44a1a116948d6298e619b4c9321cc550c9c9d41c51d4694a06236ab2dc87274a14692a40c9d2bcbd21c4951d9d91d4e62296a84e2ef)))
(k 0x93c14499de1572d285eb0743c82a3e8c95e8784a5233daac9351c8b2bc89465dad3021943077a9d21432930451bb4871ed272dd03404f93eda64eb14d7))))
(b 175
(b 168
(b 166
(k 0x24665a0e93a8a829365f3ecb511a81936973340b594c851b26d9681a3e14d468a6ab2bca928e5a89)
(k 0x7f83a24f517e4d9524392a5c93a1128d4b51f254531fc526367aa5293af556db3044690e09d44a6c2d51aa3a0ea33057e1c57236c81a3e632d50702db04db2f8671cd124ba3556cb))
(b 166
(k 0x5348b25c9d26cad234af4850f1a6669f64b9928daa6f92529593a29a894a5771270711256c9d9b05051a257a5593a56856b4c637c883ca54d25c828c6ad66849ab4a32d59323)
(b 154
(k 0x465293d446a528c8fe7dc8c3da8e86aa61fc9528c87434b91bcbd27646f9)
(k 0x1ee764688d305293151f2b5a70540c87b342b4ab4160e7d996f53e42ad27254872e596157070c65ec3c753d4fb66992ef))))
(b 162
(b 103
(b 111
(k 0x929452d3250522c491c438a12bc9359ca0ab0a8275)
(b 118
(k 0xbe411343f1244b09a24a341cc7f126de659165d4b40bb2d60a82649a4930dea088282a4a51)
(k 0x233058d8a22082ea2c511cc4160abc5f1d4134f64e91a49992408f92884b22c736083d926711cceaa3)))
(b 166
(b 111
(k 0x368ea411447d1c4e9030de482448ea5b8f52313a668eaad9120826b1d4897da062de465306348ee29aa825b9f269)
(k 0x51a34af55451d34db1a42bcfa5b8f2428e2348ea972caaf9f231a0a109a9a36a4a8ca9a6a24a695e1476f03e976de6146916288f218c331450522d12ad))
(b 152
(k 0xf753549b687a24b72741129383a3e89a4638a84b52a68fa0e999b69ca368792769a46ad)
(b 187
(k 0x15a611c47928c8125c6b104104812e85d28b05389f2af0a32fa5a3e896ab4a92e8a6aa4ea89)
(k 0xf94f42860a838ea414242a4a12b4c128e128e9b657a1e20a44c4cc132cad7c88946cdb2bcc108e97c7114d42549ac790a1499823ca8df727)))))
(b 166
(k 0x69912bd1120e2a126662abe8924d5332cb55ec14d7062af4bf2dc9d4660a1a6932d4db47cc9315f3231292b5263a93615b0551cd71ad0743ca115e87ca512cd)
(k 0x4659683c14cd2f4819a687a8e5aa4e66a3a83bb4d72321f689a7489142468ad4397b237ca22db)))))
(b 175
(b 90
(b 164
(b 142
(k 0x7aa3091ab4958c9375ca8e5552d254d323556f90b1c7d264e9720fa89235470b)
(k 0x1370710f4dc7cd30a34daf4fb24c0d71928e1e254df44426c1c12b896fc7d82499a65e860a1cfb545192552366ab4246b955a4e7d92a8fa6e11f5cbd4ad14a3a8c646a8dbedb))
(b 156
(b 172
(k 0xb52e423556db4dc9b45d1f3142e5b65a83fa44591f22ea3e64a542e82ea463e7ca128956c650b)
(b 167
(k 0x4661e11b518bab42555a46e3287b6c09556d551d8c9571f14a8fa2e55a5e5aae50b)
(k 0x47c9a95414bd36ca311f41d826d94719096a3ead8397aab42cb92d4082a555a52db556276ad28cdb4a4a513baac7cb98ca170f)))
(b 154
(k 0x51637192352912794bd48cbec9d9564e84dd571728e0607f56aad1949c9d07f55a4e4ea8c0ba9125556b9919232aca327517465f6f9)
(k 0x4ee3232cfb47d2f14546c3d296998b0542c5696acd11740d074a48d24d0f2e55a65bd4f9))))
(b 118
(b 156
(k 0x14747ca518c50e0a5ea3e5297e469fc839f28f8de3197e46b040f982a95e63e46314a454a6320f552936f31f296c654d254ba5fa2447c8a848feac88940c52b4c7f2e82254b2d1fd1d515f245d1aab)
(b 166
(k 0x22eab2349308d2adea9196d55d2687913291473350f499f61334aa5ad355be4126398f91a7a92a6d88a8e52714b332450f6998b05)
(k 0x23653071197dc5d0f4354d475050cb7d891a455630a664497a7ab6cd30a5878632f4893ed0f2acdb4dd1f2948f8c6c17c91a8e89b11929a4c2360eab2559aef)))
(b 114
(k 0x2ebcc1acf74d9064abd50d24c232df4d9ea7b9a6c1069b7df27a9ee0f98fb7c515f211f8cd2d2d1aca29f60a49b4de689)
(k 0xf517c9301ee757ab6d3601ad9a7524e525cbd40ea894dc15233e5e685aa4c125c952f40aa93255a65c97a12685a245f25cc10d68f91f0c688afd09135124abdc8d658f932c953d5b6ab))))
(b 116
k0
(b 114
(k 0x464bd23e9b9e7094ad1511979be5114a50d20a7b889799de1a689305f21e72d4651d7aa1a951e6b9)
(b 111
(k 0x1f60af30faeb1ecc54450d3ecb9035a4ce22222ea2c3acf545c247b24c4d0d345be51215982a6a8aa22eb1054e90e7ca2af343456509969f29aa1a88bdcfacb)
(k 0x444f3084bad164188b3ac25a937b93acb20d191d6bd449ea5caacc5)))))),
(b 180
(b 142
(k 0x22ae51a696bcd1f1e6759123be3e0d183bacef3e4f33ecf404a2cb94f60da592ddea5a9e7190b7799a624d69344b745cf3174a13d5191b5d681cc41f4f9285ca799fe5e5eafb)
(b 166
(b 122
(k 0xed0f5298b68cc24df45cfb0b09be122246f25c5b19526d3)
(b 102
(k 0x711f6989da43d12b0a0e51c1f68ec4a0e9743c274a51b4de32d33d44c5ea5f8fa12f2d1dc7512a3ea62893d6125040eb4d90a25351dcf5768428fa974dd1b3d632eb)
(k 0x62a2416d8aa33ec112f5629a6308ee5b9da8b41c0b6a38490a5496e0ea8f0da4b8c22d9dc9d45c855e87ac64bf0233097f8ccda1a97e7515f9089baca754c4a103919d06127aa2516eb)))
(b 148
(b 162
(k 0x11923eb0aa70945d313ec58612b5050c745b76853224a323c3691250ac2989dc8b84af4b72629e8a6838ea329123e84754244cfd1776839aa6bf45ce53a63293)
(k 0x194f683a6244a4c8c88ba846ba247b4642262e9ba3293335da7fa0ebd37c839f698a3e6b91f45c25e32933edd24487b14d0f0e68ba1e894addab5))
(b 172
(k 0xdf3fd9a3da0ca29fe4fc894dce945c3ea8427a5cff49bac6f91e51912c5)
(k 0x20ec90459de3e5ab5c8f40cf7137298b65483ac1c891cc71185260894993c3344d1f41ca951a2e26250c7d3741c13cea7a9124b9429304f36827d3d41509120e71341cbabd3bbacef)))))
(b 190
(b 166
(b 187
(b 162
(k 0x1a67dbfd16519b445a5a8ba7a649f6555153ee8201ec24ead31145d4b69a8908f318e69197a3b88dbfcfb3a434e9b631f85bc66d337ab454d26298de4799a919be535f697)
(k 0x4a9129bac6931b4977cb4c505ae0f9a3ac6d348c8f49906629365abfc4d9f25eb7c1a6932f4972d936cd))
(b 171
(b 97
(k 0x6d7584a4a97e76c556d4b4334da328ba7d8584daeb486823ea5212a6d1d65d84d54212d3c799a7d92a6f8ca254851f465b0a533d)
(k 0x26c8f03f459dc75936a3212b516175a7a3ea5a4d9ea0c2ad3d4ca93))
(b 163
(k 0xa0bfd1720d9afb43ca32d4bd3d41d6427a94d4d4ee7da2a585414c54528b153d5513f512eb)
(b 179
(k 0x4aac2a09ea95bfc22dae879f651b7cb529aa0b0a2828da9a9b0fba0b1298a3689aa8b2a82891dc505371b14e7a1337fd558909b3a8fa4a96f4d01d14c4a5f8de0df334ad06c2eb)
(k 0x504bf4a417f3144bf46fa52f5)))))
(b 152
(b 163
(k 0x20d6acd0a623e0e7aa2e4d51d3d4ee1134d84a82eb3ecdb)
(k 0x8b03ad845d28592a0a3a8baaa5051922692eb3346d9de8c8a48bf192b5174d4db7596e669f6fd129839f649ac28c97a3fd171b519659bef5))
(b 131
(b 162
(b 142
(k 0xd1475414647b9f607fa2a62f7086ff1f8ee3d8df1129211349466224bac29aa3afd09b8d8c64991b7da2ef9)
(b 172
(k 0x2f98c3182ac451b07fa4bfc7e9b1dc1465b184774492e93)
(k 0x1126f17c7f8be8d88d9ee893fc7e3ba6c3da0e458ff0cd365a8c629b6c9707f9fc1d6128ba827ca251616c4492e29b35175a94625d193fc471112a8c22d9f28914d26d3)))
(k 0x504fe7dbfd6aed34c7b3dcef119888933fcfb3ddd2cb07b7cb6cdf))
(b 103
(b 162
(b 102
(k 0x1371b32c6f1dcef15426cb63f8aafb0593d9122a8b6298a2d3)
(k 0x4db34891dc112cd4d8ee7f1bc1d5093e457458e611b7ca122fb345b5ab4cdb1f28bb2c1f8219fd36658be5a91e56844be5093b4750b2328b536c64f6fb))
(k 0x464f741c93344224931fcb51d4c5668a11ec8b0f6ad20dbefb1263ed6a839fe629bed30f6db1268b9de1a2e93e5fe3789b7b9b6cb))
(b 75
(b 187
(k 0xa2bfd354acd35ab34e932c26d9aef07f4db7c3b9365491e46c8f3fc9706f448e6ad698f9658bda6c9702b3b91e2fab5f6eb)
(k 0x7fd55d7091f61129b1ddd641bb5073bcdb32c16afb669967789ab34d3424db3eccb4c5d6fd))
(k 0x3bc3f9daf552d0728c779eecb43cfb0611d5a62242269a9a9d5da7a9965b9f648c2247a3f8ead328afb2de32eb))))))
(b 166
(b 97
(b 162
(b 179
(k 0x3d3aa5a2e8e28bd553108f9ea321d45d0223d0c6ab4116106d4accc3146eaa25663650fa2e9da9ea334d)
(k 0x6102e9c46d5342a228eaed2147d133368e6267613ec2555a99936458e75514d0a479755551913336d8682f9))
(k 0x38b5e5b0934d233ed173b5411da91a5a6b98a87b348b9f618a12a088b36d173b47d194466826694c3fdf68b9269509332a666fcdda6f9))
(b 187
(k 0xd7a3a3d2346cdf3ec185d66593a5196a6f99a6d08a6598a478da5182e8e23691c228ba7d23dd69725a6996a2147d195267294605d30a3c771f48524dd6ad)
(b 87
(k 0x23d36eb0554faeb84d856d039bacb53ee12135bcbaddaa106fa2e125a9466d)
(b 77
(k 0x19694b94eb25cdb3ec8f2b46d1374b6f2298ca0ee4d94665de465936419463524c5e55a36996aa1946d0cab736c8f216c2f922e14233175d6ed)
(k 0x20d6a5d2dc3acb66696e659f42d612519966d16e428ba9894611e6d1c48324c9b12d0458682002289f4711746d84937254531dc9b19412a6f3d7ccb4ed)))))
(b 154
(k 0x1daeb1aef93fc6b87f32c6ba8e89285f22c29bbe5d66f8ea850897c9464c48f1ed1b41cff75aa4196eb3fd7e504d1a487590ead18c7b284a1a92a097eff4ddf2fb)
(b 163
(b 162
(k 0x8bab49b4cca924c4a8da2e936d13ed090a153d36519374ce0e698da7d9d43aac2848611b4ad1766a7d8faa6c6441c2a2289e8c8da848fa22ead3ed092f4ba2b47324d2a1167516a5d3e46d0c57e89)
(k 0x5aa262ed304dab5077d9266b97a81b34f7))
(b 172
(b 162
(k 0x2b406d56d7d417c87549e120caff1b56da4a5531292fd08b448633fd1b65a62518fa3b838c6cff1d526bf09b7f8f9568ad3e8f684a9a0892da544f5f54d25d2719)
(k 0x3e450dfe66a2e69a32629eee904252aa4a6c831ed074e5197fa2e225196281ed2aff3f51735d5adf))
(b 148
(k 0xda44c3ccb35cff131a0aaa7f823cf69332d072d632e5047d05337ca1249e622c2bf1d535185492260e7e884a369891c0f6937c9f54d4d42267e3e8ba36a6a87a3c24ca9175f21761266ab632eb)
(k 0x18b1935ce945c5bbdc4c51399a2e56a9ea08999f4ad155a0c6e32eb))))))))⟩,
⟨(b 154
(b 195
(b 167
(k 0x2e9dc871d4b31a23ba4a3687535d252a49a6a881a2e8c9a513494389065eaa4d52ea446b09b5e9524e82ba6c9d27c6b348ad3f51935c9f4884fbdd6644daa85)
(k 0x10ad13a4d547d2345d0332c869fe9196aed11a1fa43a4e8c9331765952f935c26f11434d20969a4be9b20c6f1fc8f2649d659aa09a5e97c6aa748f2641a506a96b96af7))
(b 167
(b 190
(k 0x26c9f1746d2cc04347936a9354ba428689bca94fa44a50bd3b9660e25d1d552991be8e9aab2ab28284d2cc9b494852ca82a1adf6888296ad505d378ff17265f295)
(b 103
(k 0x2324e51987b7c9f32cf70a4a1adf87a2e959ee65a2681b44ff08787a2e4fa567f9eea8932f9)
(k 0xd4d28523d19174651fc832046d29406312995a27b8da8c9f21c53144d3946467135253dc832ea443f606549be5ea3a8c88c975f299)))
(b 174
(k 0x3f4d7464b50b5869ae7e8ba3f5da087a1a55f3330a4bacee8c96a928469f22f966951f31927df6549af15)
(b 181
(k 0x8ca7a36bed0509997d1a5a9f68292a3abdc0da955a846cf59682be47c89ebe4f747d2222ef93dd1a5041fadf999243edf27bc552a266f74651547d0ad1)
(b 118
(k 0x504ee8ba649165be50508c9fcba598774ca2a27a3fc5d154687f42bac132df214bd44dfa2aa3b9f691087368ca2d8aa991a5f282b44d7)
(k 0x22b053b422ad54cd174a9229e91a45d32f9042a449544da27691a344d5445f67487db552147ce98288ba54a949d3327ccb3edf27b))))))
(b 162
(b 190
(b 103
(k 0x3d445d9652916478a6911f29f835cde2eb30da20af9455093d853425192451527d82415177ab5422da685a1e7f9f6df1453fcf97d8ef37dea1dcdf05d358ee3891a34b544c8d6f91d5829b)
(b 106
(k 0x8d0d4754641f685234df82a2677859becfd3a94a7b0f6348e23c93220ad545d1a6fab4294852e8ea59932f508c934991c4811e4ba0d62eb55134281ae0a84b54f91e4ed3f51ac1)
(b 118
(k 0xe646b548d932bd104550774c92647acc711e4e937c27daa3fa2e779f65e9be20ad51fcdf3ec8f2f4ba91)
(k 0xe6b314ca524ca91822f4f91e549244df2cd323d926244992f4812153e771aa409265794a4591a6b0da4980865d3aa2c6b144d1549828f))))
(b 172
(b 185
(k 0x8d035c9d36f940c4aba413e7b93abe62a1649c9b17d1b1452a56b54368f63aa8a8c9197f89f1e55ab3)
(b 205
(k 0x49c5cd53a48b8da599f20d71717d3f370c5598f635926255aa74c6c1752a4ca2e48a066f95274b043e5361325d599da6f8939caf9445193f509354df489d2ad)
(k 0xf9354b31ee27c6b464ad6a9fe4e9197497c99127030954658adf18a7faa4234852558288a268d83e64e5d568b0be4e97fa6c27daaa29d2355824c9be37dff0b)))
(b 184
(b 118
(k 0x553cb051a309669b03fc5cba4f8ce0c184a328190a5d1eccd1de7a91133344ee6690a99)
(b 100
(k 0x999170f2a4b505d6096a3aaa2729cc818e654b150b043999ea3a9fe858dabd)
(k 0x3da7cbd1ccd3264593b44286d174f9344c11d5320ba6888cf940d2a469dc214777a823a548d214be76a7a8a8414b276cccf64253d3e4265f242d0d674542467b313b5829b)))
(b 148
(k 0x11584a4a7e9826b23d0f3e54342c1274dc5cd52f61230cc4ff105429224a8992948f244da20a9521517294f6254911f28490a9b42d8211eb342dff19)
(b 142
(k 0x3e42ce127cc6cc13fd4345c4292a49c0c4de068b91b5e884c6d673322e81c2c466067c89146d331c62e8aa16ed093af6368ba1611e9b24d1542e0725)
(k 0x932a4c504ac65824c442582779ad433d66e24d3d1fe9ea2a8dcddda9b066a65f25ea063e53d4250348836c64d704d26c931ac9f84a0685082cde6681a35aaad))))))
(b 142
(b 161
(k 0x12b030ed4a536888ee72a0b330d68d92a69a06932d48995e4692a26aed44c957ba0269c5c8c9ee8ba0aa18282919e93b193e5ca7f80e345394f7192343dbfcf51154b9eaf93dd2afb)
(b 163
(b 101
(k 0x7dab5262fc9d0911b7c9ae859ecf70ff469ee728ba9b02eca5fe7b8fe6ba167da023a84f5f285c0cee29a9abfcd73dcfb42c9b17)
(k 0x1c41297ca6e060e32947d017fa1a202d11c5ee6ba168d126438368ed012345f3d4751c62e2aa667d82ebfcf71f2fb24d3699))
(b 176
k0
(b 159
(b 172
(k 0x237174fd2751d2b4850d4cc3e62e86a669b0ff2ba7a3da1a1a341a3a2e3d50d859f2b3)
(k 0x1173d4f90f94ac2d130912749b86bdc7ca1a26d494e6668b81650d4da14871c50b1946d3e48f0b33e63299274812bc435364e8f647a4652ff))
(k 0x4661643c5cbd43445d228f9f64397af7)))))
(b 148
(k 0xbd11f7da1e72841bf50f136fb3e5be5ead4d71fa3a9ca529ae85a028fbfcef)
(b 156
(b 172
(b 118
(k 0x872148ba868ca3e3c9fe9125c6b394d7)
(b 134
(k 0x7f274970539b849cf65f1a44b3a93a4b83d94c4b17cfe951194285111f3aa02f517c8291a169667c8d3374a9526b)
(k 0x13357cc149cf9101a6a4ea3a2b1939421a23c3d2a4b8be4c87b40471033be52a939ca8ca6c8b25d0b7fad4d1)))
(b 118
(k 0xbad58ba44791b41a30d7e88cc05ea729ae7fa1445dfa68a1e22e60bf602829aa8f9ae8d)
(b 106
(k 0x957abfc6b4dd0f2f47ba1e5297a4288d0fd4551ac140505465ff0d3543e5013d5fe359a31f)
(k 0x4dc6b80b15273fca543c21ea54040d4552a4293a4891a5ec340aaa51ec8b4a97a1a29543cc13fcbd1e5060f52aa54a5359af1f))))
(b 152
(k 0x47ced1825ebdd273f4e543cff3ecb323c26ee53bc8d869aaad)
(b 122
k0
(b 164
(k 0xfb2f4122ed4662e809eaad03e5018fa3276a6dfe132f9076a3e8d8b90d428d29b3a4d503bbe62e809fe429aa0d27318c6722c778fa455ac1)
(k 0x4051f24d130a935beca508c9ec6b26c9f7d95a45cff09f688ea35bedda2168b90a74becbd26cad13649bfd0f7ab34c1))))))))),
(b 112
(b 80
(b 172
(k 0x8da4c5bd2656d0d132de99a5e89a7cc516f4fc2c4d93ebfa5e2a55a89a9e62a1653637270a18a95aa697690824d7e755654d8da16f3)
(b 184
(k 0x1134d11e8d1ec9dbe4bb46c3c8d64fadc4ed7650a8a8dbb4bf)
(k 0xf5035b7a9ead95aa99826fc3d1546c48d3b46e1eed4c4126a15b99636839aa74346dda5fc2c56a1e5d876c961697a629090b3e636f3)))
(b 102
(b 85
(k 0x2428d11b798f2b7236bf06bac8308f2a15b97f0b2541e4959d8eaed09394d424491a4fe161b52a4f97efb)
(k 0x359d4613ec791da36a24225de85aa69f2b42b49a3596e85a7a2de625f90f40d2746d0b768511ad0b1e4612349f2adf67b073268c22ecf20a2a1368651d48d1b5128f))
(b 69
(k 0x790611e5428b11695042d2ea1255da5f96e712b41dad74497e1f2ad075258beed1552a7b244094ea0e882388f2579420de951ac651c4892bc751e49a24a4d3d5054b4752f471368732856e8f)
(b 223
(k 0x42c9a104da79a8423d565b9d49f2fc5508f5b86a269e4134557c8ea5f87c9eca10b4a54147536a54919f685a340fea13b49a308aa7c831854753688f46a2413542304da4f92a3ed7e828a15b91a71)
(b 58
(k 0x6d1acada1687a3689bb4ad3ec1d5560a52a5b97e46846ab4fb20925184554c48d449ec2adda4a8f21851a5b8892444148cda14c733145091aad1ac632f6ee8f)
(k 0x2246d048a8553305da3f92a712fcb706b4a8ea44a7c3c942448c6388ea1e663274753696e8f))))))
(b 118
(b 103
(b 84
(k 0x40cf34942bf2519cf3ad867a191f0f474f54142893b46d337c85aac9da82a3a928ba46c1c4550f269da5f91a3ce0a11da4cb5414ed1b4f46f8e68bce5f31f)
(b 98
(k 0x47c7788e7991f0f096945be92a4647c1c288f647927031278aa3a1b4514e48d2fc4996bec3ee8296a4a938bb05)
(k 0x40c306b666a0647a6640e769184ed7e7b295bf0f414fb07b28a2e23f054694ae905d3d9da44ab24b4897ca0a3691aaf)))
(b 166
(k 0x1131541d0511f034848d08f46ba51b3e483a2e8d91a4788582af41f317449222e91aaf12da4a829ea4a8da424151f0f)
(b 148
(k 0x11f1b450a3aa190a468469d31749cdf5595efb08bbed1b55a228a9aef9)
(b 193
(k 0x116838f248a2e8a9da5d2bca15244f8f2509da6d21417d566b92620aab50d3b1d89aa693e8d)
(b 211
(k 0x50956fb45511234446867d9ae5fc7d032224ed230c16ba466f97f1f878b7c9c235565fc74e97da063b0bd83a228193314352a2b1f45d2d879f64d)
(k 0xce8b2344753950852c74294881fc7d1d4684561f1f055c7df288ce5053ed3d4c49b5b))))))
(b 100
(b 126
(k 0x2695f0b079c3d1b24b0b50952a6944ab10f79a222849f5c4a4ae2ab134ed536266310b4f9f28aa365d95ec9099a8483c6cf51ea8fc4d1b05)
(b 119
(k 0x55b4c951c4b52164a9cc9b0c14a8e2449ae5a9571f08d2249a3292a9316a44a0a49849a856ef3)
(b 182
(k 0x3a96e9f2148d2d49508b4aa9204d9c9a4f92363e1ae26415e6ab0f376a9283a263892a0ea950ec7126e722369c9d48d3e54950c29add0b414d6a1)
(b 161
(k 0xab838a1859ea88ce49da367a88fa5cf546e0a8d1134f94269a3e46de6b7)
(b 189
(k 0x7691aab0f95090a3693e4698c14df63691a859767a9d42ad0a308ca27e75194611e47126dda28495524dac12163c8e2b7)
(k 0x142cb3e41d473509266296b074444b4ba112a12adda7a8a4a4aa13683aa84715b841e7f252072711576c8cf90b783c7eaa495230ea2e92a5bc2d119ca2c8d))))))
(b 106
(b 190
(b 131
(k 0x3aa369522c7b43c38a3a87b04bd)
(k 0x1c4a51ea6f9f660a360e2a13c857add393e4bb27089458e21489a4145f3bd7a74a7c43dde899f6092a14593974a0a1127b3e4bb57a54525424b8be5da26548f98d96ef3))
(b 80
(k 0xa3de4d676c4cfb1d28ea2282a2e8d84ec4d1b8796e52d0c2f5f2989da8d9a6284af2251b7da1f272fc829165d97a8d91b879d2f3)
(b 102
(k 0x5dbcc7925457aa27b2c4bf)
(b 58
(k 0xf23f3b44f1ec14dda7d9d29532cbd2c41ee0e7d962bf4c45090a1132d49576a9a36f3)
(k 0x27ced3ccaf1f6bf2dc0e2895790a3c97a4a8af43cbd2dc2bd12bb2147e5f8bb49c50a542eddaf32dcbf29829a556214244a2c792148d08d899be42af4754fd2c7b)))))
(b 103
(b 119
(k 0x11f34cfb14c6b24cf31f6a19a6899e644be46d20e699f68fa4a79a42ed)
(b 98
(b 190
(k 0x1f289414b12d5533ccbb0ba7ca8e79a0aab0491b6924552d7c9073ecf934cc1584f59ca0aa1)
(k 0x27cd3aabcc34c9faac1d1321e8394a69a2682d0c42de66099669bb4b1055b35764b9123ca0a5a9e6475152245141542fb))
(b 161
(k 0x11f11f4694a9746ca13d427d42a2a168d9eb39)
(b 84
(k 0xed4f8f696976558e70713ef344cb11da5593e4e962cb087d24859f339509565886fc3cf934d0b3ccf552a0b1f)
(k 0x8fa7c7b3b4f3275132d4c1049a76ed5087e4b9ea1daa1274ab1ed820a2c7cf7073d54b1d)))))
(k 0x285da7ca264ea2c4d10b50af46d234296165a850be4a5050c2d079c9746d4583e50aa519cb52a493235055e879be4bb1b48d14c7157b4d0f))))))⟩⟩⟩,
⟨⟨⟨(b 142
(b 162
(b 105
(k 0xfb729ead104ac7d0a49a2ef93f50b03fc4dca4fadc46df256a2e999ea819263fc971fc937da1719)
(b 103
(k 0x1eb093e5191f28c8ea7a9fe2eba43e62adb08dc26267a9b67dbdc1eb1789a068584fc7e89a3f1b2b5173d61211b8ca2a98ba5274253f40df6d1)
(b 95
(k 0x8fc6e4e7fa6cab1bc911fc8fa3272a5cdb27cfb42c13e752f8de1ad2e3f926f7)
(k 0x11921974d11d4f29b27cab1fc6d026c5cfb144e53dcf2970da1d49aa8a7a499f213d84b44f93dcba27c7b2749314c6d08e731e4771fd6e91))))
(b 168
(b 154
(k 0xfd3ec9121cab134b7042bf4951e4be7da6c2dcf24892a9d095c74d947d6e6a93a0d30d7d8f53ec9d8b81356e912146b434751e4be9f)
(b 106
(k 0x2564f27515355334051f1177296e6a92a5f0f9729b2fb)
(k 0x2fa449d2649524c9b88e8984ba151398a0212f2b8f8d53d4d73fdf610637b5c972761b1706f434f51b50a3c86d4e8d9498fe438fb3550117d2a0a2951751d1a4791c52e6b)))
(b 159
(k 0x10f12987be4d13a4f502155b1394a2a2b52951d1b8c848c5d0916d3395a1609742af61aff0f67fa562374125cf9434d91ee7a8784cc9c7b8581c53e4d8f2d11847f25c1ee7a74a54852167ca668efb)
(b 161
(k 0x7ca54972649336c12b558b926ff34c2ad398a9570753dcbc8e8eb470959e9571768a024c81ee2a6d24480a2e4ca363ca55f26cbecd5)
(b 167
(k 0x245f23a8fe9da6645d2a4c93a6bb6c26da2429264b9330346c429a2889f28bbec0fe9521db66b93a8d9f680bfc4f92a3590a869330b)
(k 0x3549f244952647f2744393e4e8f2b709f428fe4d93a15685134d7434fd488a29ff154a88524495274f317043a553d244994055a10f437f927869b2fb))))))
(b 154
(b 147
(b 106
(k 0x7976ca408679349530d2dceb36412a959d46a38932f50ad4a8f63a8f29ea227b87bc54754053d869b2fb)
(b 79
(k 0x1253d45692243426a7af94f91717265010f548aa4b707b4a916489321748719c6d1c47b20c8b2655a2b47bc35254c539444f53653efb)
(k 0x25603372b4203254a9527b93a4896e5326406d48932fb7ca02548ea8696f3d1564e856c5d2a5b9524c87ca549121cb71d4ef0833a9324abd53f2b)))
(b 117
(b 151
(k 0x42be4f7444fb1d4953b445c6340d297ca22ad02f51e857c9daf5)
(b 95
(k 0x3652945cf7036c45ee7a91723c8722c831ac957ccac1f2871bd5a41a3e3d9ee252fd3d448d2b5847af94053e65)
(k 0x299e436a0c4d1eca90a6269f63c8a93ec6932a1c14d169d0ba12b76aa4ea7c9f626a3c0f64d9b8fe80a4a2983b4eaff364f554a441b5013e4b60cb157d8d295)))
(b 152
(k 0x1eafd0d24289b0d3ac3d4ca869f68abfcad3542b5612a49945cca1b422f3326a8e9f2a47dab65622a954a49d23d236a817d0a9f26461043cedf626ab67af9)
(b 162
(k 0x5bbf46f2748b23c991e4354a248a2e5493a4c9fc9f0f64591e4e9366c9ac27dfe3d5368a9324a826dff33354f545dda75)
(b 167
(k 0x9a4aab4ed1c48b2a48f2746d2643b6663696e0ffb0a1ab71b495bb4d54f9320a5a6d3eff35652809d44ac654291e4a41a5ee269b243a15361f249215014a93a6b)
(k 0x10e268a2318f2ad1ecd92a48b23c9d3f4f726413eb786a7a6aa0275))))))
(b 162
(b 172
(b 118
(k 0x93103289154c62e8b26c4f4a27ca32e91163f92e478ee4993638b443b8ae45926428c299)
(b 106
(k 0x514668d92e459ef1f0ef3a4f69f236932648f8c2459d2ff)
(k 0xd921c7c8aa3eff08f3a63a1ad1622d327bb1422cf62f9d27b9b24b88e2548b35a7c6a8ca9b8a210a6b4b9197f9326c91722cd9264ee93)))
(b 148
(k 0x479163d9fa7ccdc5117c9b07523c991446d2457a218f649a1f1b042c6526399329711e8592a4b8e63d936499da119a39328b2f63eff09b428a2879f2498857284992e2e92af91bd098b82e98532ad)
(b 163
(k 0x22c8fa165e91f4c9527746c9d25c931323a8754d51524d333de6e2f45d254991b4f78fa3c17b09a6a2a99a0612a6f8ba36729261b532ad0f76884ca3eff3dd471ed153a93a9b)
(k 0x7bcdc2f4754787ba7c47af48b454d7130b77a89b22c5145e128a9f211f137bc7c8b9f25ea2a819d2889ea168a2ad))))
(b 148
(b 126
(k 0x858cbfc0797fc655aef4250b3a4ed07fa649172b5c245da4292677832a4ced1b4f937dfeab)
(k 0xef4541fe8b779f6769d222ef93b43d9f2e53a61e3bcff6b9be116f9394ed3a41a493215f272c3c22dda9490a8abfd56ad))
(b 172
(b 134
(k 0x869fc758ba1635ba43d856a6eab488d60c3171ad2e1d47b0dd2a1fd3215636a543915c611d5390f4f92dc1b4ea4b9ad16df24c4f91b3d4611d527195062ad162549735926f7)
(b 118
(k 0x156ed264958ba4e7f9266bb34d93d4e50834593e3590a4c93b4d8fe0ae8b1fc7b2444d4dc612649b7f88b1d280916ab0e99ea2ad12662edf)
(k 0x10122ccd11f3b909405194550b6f9d446516d73dc930a0a02ed3a8c2213012f3192ddbe729ee9b)))
(k 0x6b2f43a97a3fc7cab3bccd3dcd725609f2dbfc9326c4d9ded166a1e1f2ad45daeed)))))),
(b 168
(b 167
(b 99
(b 151
(k 0x133414ac946a695644acb2d1364192a51a933503fa0d1f17d524d8e21ad374ad3e44d0540d4729)
(k 0x5e9f69f2744353e4a895405494dc5c852aca30735e9461ae65404e758549419362226540c41404106879cc3512a9))
(b 195
(k 0x1310a5155124c9562692280c5cb3117448832649ba568922e81a44ba80966a95242247a26e0e8993a55a0a8189b5bd4f2050347cb132cbd13a5ca3e47aacba1129f2ccdad5)
(k 0xd52a40d289245355492a404294fe4da247123e4e94a956a974b35242f53e40cfb599464cd17274a344cd53ec216e30d0ab5991e51c46926d)))
(b 177
(b 151
(b 195
(k 0x1c4511d43514c4fd564d93a4fa5e5ea3e968ab28c7f4dc9f47d1a5f05ea35463f91e4893e6d14a14b791fcba4f89f368a927ca34dc7f2751a89)
(k 0x9d54e5a892dd310851791c9128d2546d2de5a8ea630d0ab96a225456e0514e9f49520c9b2deb236a3f1b))
(k 0x26ef32d86a3a48a56fb565034a414a8926826caa48a03292e841c1c9b2722aa9a26a251a42841a3d4714d1f1374457a97a3e893eaa426b29518da4b5294c539869feb7))
(b 172
(b 183
(k 0x1fe8dcfc9b2a42253e8d936a49567fcac25a9d8d93e7ea7e7fa92a29569cc5c968da4495665a7e9c865cb4ab8db5423a46da66644a7a07f3ea74579525193e8d1b4bf4e65b0d)
(k 0x6145497aca6b8fe8e851ad32f47672448eb0d2ac22f1b9c91a5d9fe8e88d3fe924bd1d5f823552b297e4f93b2d525394761b01))
(b 142
(b 151
(b 181
(k 0x2355f7f1d50108d479129f2e42dc8d2265a9d2444447a9b88996a063f84cd13654bd1aa3)
(k 0xa32ed1d09b9cab28e91b1b25a09a912044fd1e8da34be5d88d2bc9b27c9d44ca44e82028f96a348194a72a2818d474d2749f4493611aa32dd492cc7f20d3726e3711))
(b 123
(k 0x40d1747cb491e4f93a4d81b53ab326e5b112ec09a969c53e4595e0fa394e96203497e672d23c9d2ed370d)
(k 0xb32744b55e4c90e4891e4ac854f92a8095651ccc1fd7a1fd4b46d3655894acc9b2fc3f4f972167112153b17)))
(b 152
(b 181
(k 0x94af4854f92247ccc9d0899493a5292aa49731728c27e224e9622536946a3e4a84fa344d1d4852bca51f4bf4e49596b54268e29491e0e87a2a9625f92d0dca323c5e93e895251aa9)
(k 0x23ea92931735427b2d4acbe51a9213e4eb54a945e6e146d58d89baa48d907172fcada6211aa9274a59ba3ed5449ff11))
(b 173
k0
(b 117
(k 0x11aa948d2d25a47d0323c7f516528d92a8ea921295ecb52346b548545423d1a448aa349663680f5aa59ca485918999b48d0bd46aa42f9129cb566f11)
(k 0x7304351a8f4dcbb2757a81b55150fa37886a24e7164611c51a5d91126c8d5b87d2342351e388fa1b48d2f513112ec9507d448da2297a3a92f1251a4ac35ab2d))))))))
(b 156
(b 172
(b 181
(k 0x451d6e28ea0a7d23b190755965eb712f9da4aa4a3a25b2f9ca342c52a3a816b4b40a6c871a4795b93a429254b52f4cc27cea319868296f6109f3a95e4e95251a0a5bd2d1b41)
(b 177
(k 0x9c98cbb2dd1911990a2aff)
(k 0x29b2d48539276468c64da9341464476d226821ea346b9e828b912147491ed3b34c898ca42fd3fc1d4fa46890cbd2345d128ca3a1467d5d93e235492fc4d8fa8ec65ff01)))
(b 173
(k 0x1d4b7264911f51d4bc2de823a89a8c834ca53146434e525fd051258c3c4a84a5129b49495349622328128c751f56eb5152134d32155d28e32a09629291a05aa94844d9496f05)
(b 177
(k 0x10146ab4968ee11a71548fa42a02892dc5b95a4fa1ea3)
(k 0x10f10f948fa9c91a83a320a526ca48d254595aa4688d5b88fa24812928d25682a377c34ab2525283ecb54f46418cce46894c0d2d234f64fb554624a8d5590b01))))
(b 174
(b 167
(b 121
(k 0x1333506d1362f2923c9d254fb)
(b 126
(k 0x1134ad6d40d35065349572540422281a464a0fea527c9d4d49b8bc644c90a268aa4dd241a5690764a4d49ab0a0207f268eead23e928d)
(k 0x2acad0db4924a94a349d09d4ae528ca6c9504d25692949324da325d93a1069291e912555703)))
(b 181
(k 0x9b7dccd2d0fbafa768b94a5b96b49224296cb3a91296ca416e578ae4eb2c5bad47f4d89a4a91252d0416f49659f64f94a4e92319)
(k 0x2c44c895c95364a93acb224d711e449965b9f63e94a6b96a4e87dadcab59865a6cb52b49f2247b2957f11)))
(b 167
(b 151
(k 0x4489a52844a74ad4bca526cba0bd51a24db29147a0a0691a1e8f81fd375ec6d2353503ac89aa1c9d2c6528d)
(k 0x2f4136068690b255053909d2c656134874d54d4051a42aa49a922bc848974224912692a8d2ae7317))
(k 0x156ad4bc71234b116e4a93e48891589a65194b0d09d3ea5258c0c519f681851a748d54e1a4362e56a6c2b65e55869a94ad4349f4a49d4494681962a9)))))⟩,
⟨(b 160
(b 112
(b 162
(b 105
(k 0x24d334550f42cfd35c79444bf09372bec40e2279adc1359e93e2a3c97e0f3728332d17c491e468afce64e9af09)
(k 0x40d96b724cfb16555425250f384a06499ca549be64cf4535e63391e3d95e408831513a799226f97e7d926649c41370924e06031d66134d126752dde67d992bb))
(k 0xf7070294af03a993a7e9f711093889325496e8493b1d3cc32d6e9d98a79b643f4f35b9f63bcfb3cd272f0f35ba127d96a56879c24fb275323db7c295e6818ee9298a0d34cbccc5499527d9930b))
(b 118
(b 105
(k 0x9337d17394889ca659a25a9ae7b0ae499e669cbc3fd82499ae2ec7422efb729a66f9fe889fa22e9379a06eb)
(b 102
(k 0x3267a4d20c9123c3461a3944f1643f1cb2508ec5c9ed3344f37fa1445d528181250711649e6bb07e3c9ae25ce52ec6964a2a71)
(b 101
(k 0x3ec7d936ff1acdf36c6cc5c929a638a2e819e63cbac325ae1ada2659827b04d758fe06b8bd24d734d251848b974f3428aea5)
(k 0xc6eb0eb8489607168b64bb0611f8d672bacc62b8e5304d13d888bac2d8d6328b28694a851e41e5d652aecd29b20c3ac7e1be8bbacde08584bad4a97))))
(b 106
(b 162
(k 0x2a51345cb71f6889c41e57b819fa9cc945d81762f093fcfd1491fafc811ad6ecb0854ebcce505d579525ba2687a2e0e679a64c74750f84a220baaf01f9d532a92148aadcbb43dfed3)
(b 174
(k 0xf6a92ecc132caf274fb2d4043279a59605d349fd823a96a5292619c9318475344f601fc0c9e2e9e6cb6c8868e21f8ba79b2d3ab7)
(k 0x1973b7da752f3cca9092b6e0649a94b5324869ca8897669b042dda27da5e79b7c106fb1fdb6498366064eadd965a81a596e5365e717)))
(k 0xaf49bcc0bb87c0ca91c5264e9b64792e5aae4c50319d63ac6b17c834357e0d74779add3a45ce51ca75a4d1157976cb))))
(b 125
(b 166
(b 112
(k 0x5b95c34e1254af49314ad948c0c7334997af903a8ae972f5a70b10916a664980252a167d9320b2937c82cb2c4122c6b3a85b2643f0828b25c42c4a932944d9ad6eeb)
(k 0x4cdf254ae4db03f5b8c62b85bd1da6529269b2642367da6c8f265d61d6998b5173644ce8e8797a4dbe526ad1057592e22ef90b5bedd697a6643a2eb74da16cb))
(b 162
(b 142
(k 0x1344cd7a57a2e9722c7923cb726413d261374993c3189eb7266062d95d1e5f2a320a84a068b9f220711424f945c9e3e5174cd092e81fc0c6b134a31c4d345c82a2e7dab6699756e9b)
(k 0xc6819525ea8ca509a89a0a8d96e77a663f94635a2e7d854c4c6b28cb77ca6c4591e2128f22d7a428d690a2e2b7092a5172dd3343cfb3fc99c442dc3a849929a95a4162e87a7e5e9f65d4db4c93))
(k 0x27b1104dd7526f94150b2e48f89928c8b9965e8fe359469b7cb6cd3)))
(b 140
(b 142
(b 119
(k 0x5bbbcfb17445df282bcc12e5d2dea22498238879adc69104718abac3ce1a859fe7c8fb9e83ae66f33fe2ae5)
(k 0x7c9e6ff1b4c13648ba6eeb1fd3a69add033a4b925c9b0574da992e44f498499e4f93bd0d3949909ba4cdaf35ba8cbd))
(k 0x3ac7d9323ac9d2647b5ba8d173fc42de6b92145a82e9f69709293579225b8f65c825e6f0b3e463294db1ec3cd263d83cd32934b936eb5190ad3))
(b 180
(k 0x12526f35789375a1e3d98a5e85b8dcf3093759f27d98a12e932d4a51dde6a34c9fe5c90ad31e63cceb23caf1ed114e97a0f3839d63dadd465a8eb05b728f60f6bf75a8cff2d532cb)
(b 185
(b 105
(b 142
(k 0x3ccadbca4c75bec9d2d48504ebfde626cf975a7a3d8e2b7)
(b 148
(k 0x5e505394853358953425d46608da42882b04ff12642ab4236d4247295a5196a6b85a83aad26ccd79899a954d4fd49085b7a5af9324bf75d543edbe7f9d65483ad47097296e71)
(k 0x1d70916c852a4933ecb503e4eeeb3fef21f2148e3795490adb334b7)))
(b 162
(k 0x309b67d8d2ad1d49d2d4b728c3e55a18c931d525534c157836a4c6925c711e56ed30c22090a3893a5184d93ca3174795ba12cb)
(k 0xb77c8f65e9d2d31fedb2e4d73345b9ae3a96a15a668dad332cd949946f3)))
(k 0x2da4c3f295172d45d0f375952db1261d69305b79a5cd70d4549ecdf518ba7f9821d62d96a6bbccfd0a62b99a7590a791825d56b4c26ceb4990a5b80e6fd51bace92f57e2ea2e5a9aecb)))))),
(b 111
(b 97
(b 191
(b 174
(k 0x8b148b646b1cab08763a8aa6c9c7909534d8e3da3e29ac74ecc19297a4cc2ca6a8e4587e5e9ee4ca8af3)
(b 180
(k 0x3dd1c8b45c458f7033cc3dce251b14b50de638554c839a8c8b6097a8bbac3aec61fa4ea28759d90e60a2ed3)
(k 0x9d93662a12f73ad2718275a468bbec8d022a34fb3de920f6d79da3e5c98b0f0c7759828797a799ee8b8f703)))
(b 185
(k 0x10747c9b2f4f93ac256aaa697285c0cc510b75a9a92a4695a52a290b62bcc0f712974f3426aa35d0b1e672b0a8a710020c86a308fe3c8388f6790e92a184eb1ecab27c9b49)
(b 179
(k 0x17193c0d3f04e4f66f73c5d1f3ccaaa7a38ac246a629c80d4cc4f41ca33ceca2aa41254551e47f1a6932b)
(b 193
(k 0x93c5d0b34ceb47d3f4cc798957590e8b97a54e4e558f65ca16216c726d171eed303)
(k 0x5152b47d171176ba168fce4ff1338b849cc63dc8d1f45e07310f37f8a2bcd2b1fe1e698a6bccb92ac7b1fe0729)))))
(b 85
(b 77
(k 0x43cf313b81a1e60ae294c951713f5f93695a2f1d1ee8ba0679a171533eb4a16ce9eeb0a3a8a895bfd0b3acf340d17586ca1ef0f40c7b3ad470339e91f0b45efb21)
(b 87
(k 0x2d9bc871ec993dcc1096358f68f24c7b8fe9b103759ee0969116e16a3)
(k 0x42d464cbacff0ec6b1d6879fe5ea129b23a253033fd1d3ed0b19895dd68e23aeb6090f424ff12919c0c84c5cf7aa894b4a2a94895c250742d159ca2e4d)))
(b 67
(b 193
(k 0x34e4f0b09b7f9e662a3e85c3ceb085c3cf64d94624e8f254b963a5703)
(b 205
(k 0x8f95c2c858f67bc0c8191a3fa2e4d92a9cc3c255ce7b97a7984ab9e2f09)
(k 0x19f0e7a086d2ad414ae92b0afa9cc243aca4206bd14a9a8ba72becc54545421d31939ee998838f70326c8d9487ba72ab0a62b6d)))
(b 103
(k 0xf7032128d3ac1a46628a8e9d9d631d8208b348f2c7124379165d27c2ea646b144234106d175a60de6d3dca346aac242c7b2a3a9ca2e242ff4e51d45da627315495214acfe23a08924411ed3675)
(k 0x1a6819ec3d916438fe5eab4f30c13c8ea7b83b2ec5d47cf7308f69b03a6984a468eb368a22e8d6489211bc246428b43d2b3dd1d3a92b47521494b93dd150da92a3e699e6469727bd24c28f)))))
(b 97
(b 126
(k 0x339eef348d1f34cd72ec34e4e11f27818d687a0e75ab66bab50b04851a81bcd0b198da2d5276ba8c24606858da0ce8f0fd0b1051a23c9145da6ab)
(b 106
(k 0x10e5698493304eb1ec9d2ec9f1828b05d0c9f2819a6992425dbdcc7049bac7b819ee87953275e6a3)
(b 101
(k 0x3dc0cf32e49342cf7274eb03abae06839eea327c1bcce229720bb015693f17)
(k 0xc6ab45cbb264b542cb911f75a46948a231a8c9f02ac2d27759ee5591a5c93e7c88f27cd28b96af327455a06318fe5a8f92ec9d2b503468e2628aa87))))
(b 117
(b 103
(k 0x234234de248d2299ee79a1c8b9d65890e379ee91)
(b 101
(k 0x23c6d162739d60a634d255a652342523a8f629ccb0a07b8194cbd3dd1742e7a1febd4a50b45e4a4d)
(k 0x134de8d28c1951a348daf304d7c8ea0b2208de8f46a1c3e52611e87047bfd037ca432945d1a34af4478479ee0625dd6bf)))
(b 103
(b 87
(k 0x799096a9b3cca304d58a442067b20685bad2351972bf)
(k 0x3e55a58d4c8d2ec9ca7a4e4bf2ca2a988a22c52234934518759ec551c49926d7e4887dc3c2c61e8fbfceb7c9e622cc7264145d63da8e0741))
(b 101
(k 0x2b527551d4b1043984eb45c7756904691ce588ee3497a13b3190ebf1948d35ce51755a8593a4f9c43ad4694a2e9297222e7b3e52b07cc5ed30f504a320693a5683a1e6baf4eb56a164d)
(b 99
(k 0xad194f31647140ca315a4b8d73cd0b5193a20af45e96a0d261569464f9e60c2415d830a5c5f1ec412b4bb196429b)
(k 0x5ed5569a49e6651d4518b23a872a082b6fa61154e32115a30ad2368baf923e2c93e0fd75c7d030eb3a94741d82739c52751906bf)))))))⟩⟩,
⟨⟨(b 187
(b 160
(b 162
(k 0x8f8fa4c854a659210aad5fbf5171464c83ea8cad295e62947d2b62e071264eab52b57f09)
(k 0x24cc945c1e6b53168252a0683a2edf4bc28e1a52c2c26d5e21e691ec9945d091755a629765588b9f51f175094354aff))
(b 162
(b 125
(k 0x3ea94484ba9b5254117c90879c14fa56932a4aa469444214a93ea921d4ad174a914d348aed64faa4a949984af41754a5484d1f4a52b4151b541063d354a4ba4a82ab25497612c9)
(b 140
(b 171
(k 0x1a4972bc9928c42932931172e827a4d2d07d4dccd0a9ea2aa5)
(k 0x1742e92249c5caf264a32ad494fc1d47d51a0a8b9223495e55bcc2e9222125d1a5154154a4995e4caf484926368fa099849d5467f92e0fa5d2654ac9))
(b 105
(b 190
(k 0x2ba82bcd490799d47d45e9a36a82c937c399fa8b90a0cd522f8fa266a5163458b6aa95aa92ebe43e8591d45b0f552318a619a2d8dc5f1f56abf)
(k 0x51d04b53aafc5d5241750a5e8e62f80ccc285175525bd2d3e97ef9039ad612799270b))
(k 0xf35240baa982a9b2107d569565794649be4c102e9f4a324d7b0b))))
(b 166
(b 125
(k 0x10b4342942a09aa536ca922c0d21cc93a99a4c90a2e93605b99a94a318ccd3ec1469)
(b 140
(k 0x4152f2bd474a4485f317042a2c8755bfca30b545c6b1f5270b)
(b 105
(k 0xbd5fc14ff525294bc4d9b6579463e9f65a83eccd4af91fe84a5e6f89ba5ebf82a520faad66a8222cb545c1f44a42a94bf7cc7c8f96a4795e439f70b)
(k 0xac9f4ab03ec157a1568718c937f8ea34834ca4f94159a147052d4af21e168f32517))))
(k 0x87549469990b15295170a58b9fe43932c714a0b55fa92fd47d0b05698db65e96a8f94a85be53238b7cbb05eca57649a2e4d9b652817b174354b0524c9b0855e9b6879f64c936f928d8eef))))
(b 105
k0
(b 181
(b 160
(k 0x525298798a8394a8bb7d114bc2fcad879ae6387eb2d5e5d8d752952ff1639497e3ea730b)
(b 166
(k 0x3ea941feaf4a4b542e2a50952829468f42442e0a32a42a4a8284845d26af042a4e2ea121ca37cb1c99a167d8da1fe8d294a3a48ff84836dbe573fc8d052c949a8ba12368d246af50b9499abb)
(k 0x8bae456a167cb7c8f2fcd712982a828b849b2ca57c89b325050d75ea828b91b295d99aef)))
(b 165
(b 99
(b 211
(k 0xdf23cc94e52b0eb338f25d9ae438d60ff30904792ad1ebd06724d422855635946c7)
(k 0x2f4d3414e46f31ca30eb548c72bd36798d73ad4d21c1c40f055ec8529056b5d52758de6389cbacf351b24ab96a79a4e8b830a3c671ee522e865c2cab1e45d28290986f20f3053ecab0fb8bc2e72a1))
(b 195
(k 0x45ca940c65134df3cc1b556a89ae7ed2420a5d35d4a54946c910521c6a7ea923d90345c7b558b5414cb41cba32cb92ad172d441541c0ac2b4bf49aa1)
(b 203
(k 0x3248ba0e7da1647a8445d42569be8f9525284d47ccb839172b4a926dfe2ac55c2c652b4c935d7a5d)
(k 0x12148992294c72bca3bc88da0af32f507b081a482a524c8717179a061fe88a94c745c8519d7aab23e926d))))
(b 160
(k 0x5fa92ff3ac7d5653b294c95450b0af7fa1e8fca416587a6c7b2a4a57f90f4ae1628ca52b43ebccc72a5d70945c07b87afca9294ab2bdfe15aff4acaf28cab42ca5819d711)
(b 125
(k 0x2b45e992153594a60a66bbd1542432423ed75495636c851742e0a8aa921d485a4ea52348f25c9b2b4c92a612eb054a34a53e95652d61948a50eb51a164b9527521ccd3fc5554a5d2352984a92f3)
(b 140
(k 0x12908d4d94a5e9561b6a194c154910b5083ea52a18295e51a92f3454508ba7985a94b49174a17e81757a9b05d7ea950b1fa8588518de63faf2a184956eb)
(k 0xfa1d5e62e956eb4a4212a175a527d92904d58543092d4ab4847d7995e9ca2a88c2cef)))))))),
(b 102
(b 160
(k 0x85962e535d292a4a31f4dd10b4d93a5492f4950b425cae11521f45543d360d34a9f4e545d3150612948a3c0c791b50f155ab05)
(b 125
(k 0x25aa33ed0535c532a5073549b)
(b 104
(k 0xa66b31c7d1dca522c8341cd5)
(b 174
(k 0x72cb50509fa1a8aabd368e8f284a0a3685310b57a6c6d1cca551b4ce109d848c62a91a7c829a55628f852a8da6d7)
(k 0x908fad70a64798f3720c218fa2a96248c6d3e49f8b64dc2d0745d050a3298deb198e8795e43295a70d)))))
(b 112
(b 114
(b 148
(k 0x30a04309f47539c42dfe8693673a5425a732a8c21a8d20731de132d1bc814a95e06984c2cf13ec2b37d053a82166996c2485b94ed3e4fa97)
(k 0x551f55edf1d414dfe9520c9705f2a8ea2827c9552e7395e1547739d2a41c7c42d2e969064ea3673b74154fa308be0a6811d47d4b8611dc7d1c57610f84a5c611be82955ce9b))
(b 106
(b 156
(b 87
(k 0x2371537422d0da0a168dc84e70317f8922aa16398be28e8f95c8b42cff5452f09)
(b 197
(k 0x27c4b1dc512bc9d1649920c610d28d12185a1a319fe5d8964693a7d)
(b 177
(k 0xee9502ab9682a8a626aa4285a04af0ee30a427d2a2848aa8d)
(k 0x22a93d051f2ec611324a8e23ea6e86c841cdca778c20a2951847d235170f1494084be1a8142c1fc6cbb72a3e46cf947cff3f4299fe45a8f094a95ee1))))
(k 0x28e1fb4cef3ed0b10b4acae8d952f70fa9d))
(b 98
(b 156
(b 190
(k 0x14721290bfc0d6a72aa1a2982994e55234777f976330957ca429595c4c4f21a95e468fa2430f3854e63)
(k 0xe9e47d212959ca4e91b6a9c420a6d6a9fa8da167f83fd2b4742e1286a340eb358a8ff4b47584a36dd))
(k 0xa391a9d15d0b0e214c90a0a7283eb94759693ac7384c6ff))
(k 0x4dc957ba351f40cdd15d230f24192a259021156a9acff4351adf))))
(b 152
(k 0x25ab32552939cff053ca4be73a344aac40611ae8f293dd4e3193e238e23b92a478a73dc3dcd636ac45f234f98d8a71214a8c2b123c471dc5f2349d3e5fe8b34c14cea3594ea5)
(b 157
(b 106
(b 87
(k 0x2c50b294ff545090a0cbd16df3b42a3257f9ee85a3a12b4bd2e28a1a94a2e12cd)
(b 77
(k 0x1f2811c4a71517fa3673994251f43eabcbb083d85494c5413fccd7ca1493a1e9696f4950b4b63607d83a1e85c95cee5)
(b 174
k0
(b 72
(k 0x9908b2fe1a651c49739c7d07d128aa99a4e1f5cee52ec22df286a62669ce5f8df17cbb42d1b39e1276a5414783a2d1b1f53709dbe117373351d4bd0b4b834a128b5d8e5425ce85)
(k 0x42bdc7d27410a97298248a234a548384e868be8545884924852ecfa94b7d1d053849ee9b8fa57a52cd)))))
(k 0xa74b471264f719b032c4588c2379ce7b9acdd41c739064294e3ea92969baa51090c6a71dcaf255318f8e27281ae562b8ca95264811847106b849f2a71dd62206a707525612b118471669ba8b))
(b 106
(k 0x45c15092c4af42cf7022e0b2166a5a4752f4acdf08766bdd3334d0f849e36111d57a127ba830d030d8d1d2ae6fa2d2b909ba2e2f717166a7a97a168fa2cd384bfd1b)
(k 0x9309349aa59a54216871547d849aa19a553746390a9caf1416f92e212b137c8d375fe6a97608b8692f2105312dfe4bc24d52ed9a9f212859aa6e9a6a5))))))⟩,
⟨(b 154
(b 95
(k 0x44a6e4e799fa4cbd50f1e88f365567fca4265f67d09b3fd966f8f60894fbdd56bf1722e4614b59609b27df66332c7f1bcbd4488b9fd292f42d0aef74b48f21c0be9f0e93b3ec8f2e9721698d56f9)
(b 151
(k 0x4a42ae5238a6ef74bd1d2b4f545d111ec23eab194953da5a5781fd5a94a8a5d2bc950f512f9)
(b 116
(k 0x48974f6ab2647d13e7f9f25591e4e90efb09f3b652f51129393e2e5031fcf64391ed1)
(b 172
(k 0x951744b5fef93f443a360ae5544916bf1f43fdf2689563cc317b8ea8f0754d82e932671e4751c50e5593a0f92da24912ac3d1a27531a7c1565d255f22068bae511689fe3e9fa7b)
(k 0x17edf3d451dde4aa5e5e91e7fb447d0b95593a32d32388344e3234f93717)))))
(b 142
(b 168
(k 0xbf3ec3563e889368498a9f1f47a8be489325592a498bf22c9f41c6b0fb79a6c7d4485f8bb4d0635fcdc55a0e9994cfd2547f26d2e85)
(b 166
(k 0x62c5c4ce361f242cb43f535f6ff274d927d030894288e2aa070b)
(k 0x7f8b446df217e7b7f8a2a765c956f92fdf6e927cd13550b093949f64c8ee4f83dced4727d232f5f224c3d90e8549c991dc26e36428f655bedfe51cd527c852652d40e16ef)))
(b 156
(b 110
(b 172
(k 0x3a8f45d3444edfe7996a710d18c90a4a868bfcd92e85359aff364ea3da6c1ecea4487fc64ba859f2c5)
(k 0xd631a2e4dbcc0c6853591f12f848d685a2e64bccb93abd41d6128baac4d825ef584bccea7c97ea30e24d9321925b4ed2d3a97e4a99ab5136d1))
(b 90
(k 0xab4245d2d4b921e45c3468e3ec655a459f28585d1f4955a8ff424fd42cf91f58a5cbecbf)
(b 95
(k 0x25c89354bd08b44853224632f52e54bccb941c1747f7d9ea3790e23f1721c7f55ab412935a32f37a8ba7c8c23f87abccad364f9185f69b)
(k 0x77054cba1fcb56a51a3e87c24c52a4cd01f90e9c9e6ff4d84aa6c8b3d58a4b8f545d0f25c849e65f955536329ca16ff5a87fa3f193f48c9f2f32555afb))))
(b 144
(b 166
(b 117
(k 0xc6a389635a148f49c9145d0703f4b8a6c649b9fe91a167b9753e4392ac5)
(b 102
(k 0x3e5292b50341cd942c42a3e4c99247a062248f4dbec2249b1c9f238a5a2b496a0627a6685a14af1d49f23e5212e56c8cff4a59319)
(k 0x489da479068cbfc17517858de5c91e839f24e847cb6990b631a2e35a7c3293a2b90e424ea0ca993149123d2f2ea6df689)))
(b 163
(k 0x1fc1ee0e12a4fa6d0b47e6eb5314448f64f83f513175692624e7b2250b62847b14b55247b0754c8c24a97e9b7fbec8b893bfcf73bd074d826e52a6bfd172d5078fa06d1)
(k 0x9f2d4fb3641328b936b525a4dbfc45e168cb15f6e9344256d14e4f924cbf4d97a87a0e113192ac9f254711f499256d11ad5aef)))
(k 0x45df24faacf523cfb0136993a95df65e90e47bfca30969d53e4a9328789727c6b21ced5588497a75519f70b212519da216752adf6f71ec93))))),
(b 102
(b 186
(k 0x2240fc7913d36888e92bcfe9da1669a121fc791d50b6899c7d1ca688fa8fa161f5a67b0663d89e698ed20e1699216228ea68847274fa6993271)
(b 174
(k 0x714e92d3f1f47312a38a6cf347c990674ed2d444473a8fa8f09533932398792547d266a60929523c794d8e27f)
(k 0x10774a02d1274869a6969f634e1e939da0e73b07139ae49720c5c9a73f8f874b4d0f4047d79c2c5c8fe43536769f654cb94449aa4e5ca6e1e10926cb5e627c8f4747f42cfb2acf33663ef7)))
(b 108
(b 106
(k 0x2e96ce632a548f1a4710255fefb16cce34884bfc7f184d51a4ba890f7194ce389f68b9ca5f91e2a88b8fcd51a4ba79)
(b 92
(k 0x1cafb54c8e3194639c3c11c3fa381f5cafb8b8e66db2c5316c1d88e3e90d36c3b3486f99c711f49945df6ff)
(k 0x1aa84a1a6da247d109368a67b8d2169a21092ebfd0b3449f1cc531a4db9d9aa3e9c402d9b656fb434db448ff478e60f75f91c5343c713e9ab11)))
(b 156
(b 106
(k 0x134331fc0fcba792545720c9910f199fe1f9e620c3f134ae1fc3f6c9d42247994a2e7a9f61d4af3fe320f2ff6881aa0ca11d5291c612354fd424ba69)
(b 92
(k 0x45c5d25c8328ca136c632641f63314d2a519330f0fd25d123d9065581755b15404c71247d4a82bcb532ff)
(k 0x109389ec13efb2b4f60da9f2845d264c669a247907b18d326a8d2831e63d9293ccf742c630d27da16ff07b9b8d2688fb1738a5c95)))
(b 168
(k 0x4ccd29b3aa3ca11f49525c196a14d92a7f1cc4352e41821e954dc347d8484ac3d09445aa572641ba2e3f9464185d1a4830ea794d83c974691fd2e3e93263)
(b 174
(b 78
(k 0x10d63a7c7b4047119c3f0be1fa5c7d20c7f07b7da76958be9908c9751d7d8d2689329b)
(k 0x4bc2cc71dc264a1848ee7f12a1092e9fcea729329b1327d88f265173ee2213e892648f388a125c990239d88e56c5cfe7b))
(k 0x4ee7e69a0e1dd0920c69264fb8f838a5ca11f4d11fc2b50b3f9a672a5469a168fa027da662e7b))))))⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker2 : ((((ClosedState 279 (0x2200030c000000000000000000000000000000, 0x4000000000000000000000000000000040cc8000000000000000000000000000000000) ∧
ClosedState 279 (0x80020800300400000000000000000000000000000, 0x40000000000000000000000000000000c24ca002000000000000000000000000000000)) ∧
(ClosedState 279 (0x20802300000000000000000000000000000000, 0x40000000000000000000000000000100421c8001004000000000000000000000000000) ∧
ClosedState 279 (0x80020c00300000000000000000000000000000000, 0x40000000000000000000000400002000c20ca002000000000000000000000000000000))) ∧
((ClosedState 279 (0x22c00300000000000000000000000000000000, 0x40000000000000000000000000014004400c8000000000000000000000000000000000) ∧
ClosedState 279 (0x400a0800320000000000000000000000000000000, 0x40000000000000000000000000002100420ca002000000000000000000000000000000)) ∧
(ClosedState 279 (0x20800300000080000000000000000000000000, 0x40000000000000000000000000800804d24ca002000000000000000000000000000000) ∧
ClosedState 279 (0x100a0800300000000000000000000000000000000, 0x40000000000000000000000000000400420ca002000000000000000000000000000000)))) ∧
(((ClosedState 279 (0x20902300000000000000000000000000000000, 0x40000000000000000000000000000100420c8000000000000000000000000000000000) ∧
ClosedState 279 (0x20c00300000080000000000000000000000000, 0x40000000000000000000000000800804c20ca002000000000000000000000000000000)) ∧
(ClosedState 279 (0x4022000308000000000000000000000000000000, 0x4000000000000000000000000000000444cc8004000000000000000000000000000000) ∧
ClosedState 279 (0x30800300000080000000000000000000000000, 0x40000000000000000000000000800804c24ca002000000000000000000000000000000))) ∧
((ClosedState 279 (0xa0800301000000000000000000000000000000, 0x40000000000000000000000000002100420ca022000000000000000000000000000000) ∧
ClosedState 279 (0x20c00300000002000000000000000000000000, 0x40000000000000000000000000800800d20ca002000080000000000000000000000000)) ∧
(ClosedState 279 (0x420800300000080000000000000000000000000, 0x40000000000000000000000000800800c20ca002000000000000000000000000000000) ∧
ClosedState 279 (0x22800340000000000000000000000000000000, 0x40000000000000000000000000404004404cc000000000000000000000000000000000))))) :=
⟨⟨⟨⟨(b 106
(b 91
(b 132
(b 71
(k 0xff334f915ce53bc1c31f7fa0a7c85c3b5de699f67c9cb0b216779f26f9b6531052b9fee7)
(k 0x394ef2428583e3fc9247c6ce70e73aa22709cb091f6699ca6f9b67387cc7d1b42d172552d7787542d21254e57f90c3fdda21e531251f3fdde479be8b))
(b 174
(b 108
(k 0xca674248b111339c27c916848a4e71193852d338e6849170d073abccea8833abe5a77a3684916e5)
(k 0x6f90e8d9e69da568faa63f9de2139c1bf21394ce43892690c6248cef923c25ae54250e7c9da779e6738ee8cc2c242fb25dda6fa0a718af445c2cd))
(b 160
(k 0x4251d45c8cc2c671a46311742dc6499e69d)
(b 146
(k 0x3ecf339410d264e9fa4b493275e70b36c4164226f2f43df2df)
(k 0xf3729f2df3ecdb042579267ca164e99a1c6fb36cef10e2b93a779f22be168b8cedf15e6f9c6cd21c3485897bed073e429a5e85a12f36f91e8f88fbb4ef20ae346d9a97)))))
(b 103
(b 87
(k 0xb1304df42c6704b9ce313551b42d216fa8c485be609fe39e2234b6ccd1f66d9fe868d2798504d26a8ce988c5be8b)
(b 157
(b 171
(k 0x1e9029911d18946459a4bf0fe1e8624597e510676d9168d92443dbe67982182589bf336d8b13044bcff109b60497c5119d3255)
(k 0x415e67fa16550cf43caa519166688b34c241b6ff9aae234c451d3b439e6297a3a7fafc7f94645a1e3290234815532388d38f25c8b2be22a8a620697ecbce512d4cbfd1d8497f0d))
(b 177
(b 85
(k 0x2c288a123112467836c868712c81176424e8f36aa22738f43504990ccf1086db3c5f304ae2586a42cff304df1999a55)
(k 0xc43bd82338be438ba1495404229438fe39926354ba4906da1cce0f384a64e62e96414cd62c807c332fa643f0d4a31dcaa2e89281))
(b 197
(k 0x26400a428ea128599afb0e208bbc85a127fa2a8ebcc1a5be0a30f2bc1115caa24b940c4015f95e1a8ba2486aabc490c4a219edb25cc13fc3f8e27f92601424aaf1)
(k 0x6fa128799a6da3a8a9de6a9da0df3fcce7c9445917c490932a9cc6b0fd6da2284946579a46d90d28d1b265f271a227386984a068225)))))
(b 105
(b 71
(b 144
(k 0x1db1f41ce137c4363eef38c8ea82a49f2121418fe6176a125c5c2ff)
(b 180
(k 0x2ba04431c47f0cc8710e2886aff0399c467498ae03349874fe3fcf316d0e3ccff3e4e53c47995ce137d06cf0714996203e5719c7f37d06e70e17c9a6768fe389e29088f9c5de0e2611fdcec1)
(b 171
(k 0x1850e41bfc931cc79b4c7f3bc0a2e10d50233921418fe39a0adf029a0cca3f852c1)
(b 72
(k 0x739e30f0b17987124dcf0541c20de277b0490a1a21ee74860adf)
(k 0x444e5424485f6799be84982ff3bc486f28889487561425111ba70995ff1d3b41e6959cf0546cef3ed623ecf141ce13b4ef60895ac42f8ca418e2fb106c11fcef1023fb9dfe33)))))
(b 79
(k 0x41abc252043d1c4708c27c8e21264f3340b4c2574193a3991e4310e0c30b3e457418e2670e1869f67985f384df1e87cb34df3ccff4d4c28b)
(k 0x2ca1a3d44420add2c87a2421d4c5192ea1a29305444ed4345d38abc17e61434f94182328385afce20c2f940a1235)))
(b 93
(b 71
(b 157
(k 0x1b6f94240e411c511125459053e51f43437d4709a087fb6d0d22d0f426221d25e73a366099a719b7311fe88a1a729e619e5343cff22df265)
(b 177
(k 0x9894c42401038f99899a4119e989c4610f35265266a224a4df38cef39d09a086fbce62728db17d1d4248b28ec21d1baaaac2a89ca98a1235)
(k 0xf9444e73bcdd39525475095541fe29b7c66459de6d99a750ca2930f72a0e94a621a8ff0d62210c1d17c51155288d5f261)))
(b 98
(k 0x708f4f317dbee501eb7ccd70994849fa6e890c34dd778858fcdb7997e75)
(k 0x79a12750c47f81fe333ac25be24a8c7c8351d51b7f9bedb0f917cca3a8908a6a8994351a4867283d0861fa4265164e507a35124691763661)))
(b 87
(b 144
(k 0x25cfb4349bb8c1553776a1a6e9be71bfcd3)
(k 0x39e0a573cc9345c331a47d9b6739c677bfc4b61a98a3221e97434e72b8062718cc353134b7c25dc6262974351919dbe499da05541a36b124dce2228cbec389a688a62f103f498ee4bbcd9f0b))
(k 0x10f071da6d9be79c6c505be829c27194179c3415506e71be1e70b36ce337d0e738eecf02590c7a288ba0ca871445d0d47e34845887194b61a0a32112c1a50b6786a873b4aaff))))))
(b 103
(b 120
(b 151
(k 0x60a2e2e669ce71becf31e611f739c4593cd5e3a917053e425edf86871829e6db)
(b 131
(b 160
(k 0x10b3f4e145d0d3c443cdb26c442bcaa408eb05)
(k 0xfb2bd0f1a4f322c879b645a3e17c6b0bde63a8f64fcac459fa7083c902db7c994145e22295e8299a769de459dc106df3b61e778fb719ae78870be511435b61c2f967834c3d0d4141de16cf1d5e653))
(b 146
(k 0x7787b95114251f4ac96bc4fd37c3fcf13b90e6f93adb38c858be438d6154c73fd0b2bcee4bbcc0ab0f1ec9d829e6858d2e7)
(b 156
(k 0xff4850f171394ef3fe1a929c28a86dbfdf27e9950907cbecf38783e61e6917c1e455b191684bce1a530978793e7f879a5cff2a879bfc532f90f2b05f4c9b6258d2e7)
(k 0x10d1352d42475384971f677a1a7182abe5b6179ae0eeff79a1ce7)))))
(b 148
(b 171
(k 0x5306bcbd614ac773e99e6d814c9b0d1ece6a5334933046f833a4d9e3e814d82832f8299f50f3d8790533d98255194e699)
(b 156
(k 0x2660a5520a7d1a47314678a0b212fc21ee73590639a0e5292f09)
(k 0x739f50731c84bc4e543cdb2bd2110b67842d2e534850d21a51b94db3c54af33b43b982828661fa1a258ae6d9c2839267d99a779e6bf)))
(b 92
(k 0x10731cf107fa8cf643b8cd51c660a3e878ae8593a6a926e71ce10b71becf939449b9cff4cb3c14cff7d9e241a0e60884bfdcedf)
(b 85
(b 183
(k 0x7fb8cf130471b546d9c60af3b93aff70926358a63ab3c3d97e7fa82348aa499c2e7)
(b 197
(k 0x28dc4556fa1657867bccc138c7782a3a5f8fb3ccff1dde3210fb709c6299e23b8774349d79c247da2a828cf78a3a288f66099ad5)
(k 0x414cf4c4719fe518ee839e3090475c6e736cf182a1a77b54709fe90a2e8699e6a9e20bee7484f3435314260a669831f)))
(b 156
k0
(b 71
(b 183
(k 0x33ced1fee7354c11077f9ca20e95b3cd578cb4132f16787f99e7b15dce6a99b051b6868959326dbfcc114c9367946669cee1)
(k 0x1fef339d3148470bb4d5067c865a6abc4719aa6b877739b666a6260c1420dc27994a183074aca56d9aa788ee77946f9))
(k 0x39cdb38cff1a49599a6b9b6788c13fc9d73afc7d98e7f8f2092a56d8a6cf)))))))
(b 112
(b 156
(k 0x1e6d5969fe3aa2c34ca6458e26a9ce4193e4e9e4dd073b75ca3ccff434f939caa8111b228f21286a25b2142c7ca165339caa9913a2bce531dfe7e9e67ca16739a67d)
(b 166
(k 0x3ebe52ea548c154a52fd2e4c8fa3893b0b1baff)
(k 0x3fc0ff6dc64d7889ca7d021255739f2709ba7b3bcd7858055959ee169920dc66d87198d2b1547f1d4dd3bc222554c95e3a83d9549d95a7ee77fafc20ae33bce74ea1ed5)))
(b 100
(k 0x83b9434c7243962654c92e3493e40be4af1fe779a68781ed5e992747d7393e3e4ff27db6bf09f3cb54274dd7f9a61fe9934cdb58a167392ef3)
(b 105
(b 71
(b 160
(k 0x82c2c4c60a889e22b898c14ed4251185afc7d212829badf)
(b 178
(k 0x24269a0a3fbe4df424e1065515f28e9c282b74ed07fb3cc23d98282c443fdba378ae3d9c28b9096f982669e32d)
(b 79
(k 0x10b21df71137ce53b41bea0c36428ebcc70a16309fe1628fd86aa50c1c9628f84b551e7413b642f9)
(k 0xf12fc33dc26dbe4e54347cb7d2121658bcc42cfb5f90b374db384e538d9e33de621ef9434cd42dbe53))))
(b 79
(k 0x58bcc242dd7f9cacf34c7d08c97d62699badf0be12962438c60e6b13c916f9)
(k 0x3e44518b7c2e99eaf445211e434dbe7c8e2589cc0d47117a1c8d839e167893505464d31ed5e9086fc64e71ec7f33cc134c8a1ce969a6af06185c44f94246abf25a8886a73845c4ad31fdca7d)))
(b 110
(k 0x1e66fb743edb6639e6398de60ac4e70f37c8329a5be2288e389e4d5)
(k 0x67904e7858f6750fa1f47943ce719c42cf27f9c59e3ec2c63283b7cd545a9414cbf3ce1e3a90e1e6b133c8705d208fadf579aa97))))))),
(b 162
(b 165
(b 97
(b 186
(k 0x22b274950f39d5146c2aaaf8accc17d37d6e1eaaa373d0957d8fb799564faa25ecc407e37d7d2a524d353e4e92aa339)
(b 98
(k 0x2930941d0f44c28cd391a26f93ec3fd1f58da654a1e26ca92f54d146267dc8454dfa5587da4e4f03121899f6818ff4250344e4e8794558d2149d6f21e93ac6c929646f3)
(b 54
(k 0x4caa56f09954be4910a949d46a3a72c90fd518a393a130326628946648de91a9a5289099ca14cbcc49d1e8f9a66b9fa1faa315351bcc1f267c2d7e3683a46bd)
(k 0x12754be4fd28c28dfb031277c9fabd0c64d8d25e9a63585199cde52bcc5197a81a9217a69295e759))))
(b 117
(k 0x11f2fc8d1311ef34848b40c06531cf5f20ba4a89a411962e9102f9064226837916418ba0679a844ee3a49916378fe6092ebf11e8b8ca6994abd)
(b 67
(k 0x20e9508da45e6495091e4954e5927c884a44791c57ea30f3509f28aa724a9621093fa443e4f6954557e27b494ed398ba4b0f12747976368e211ef33f4bf2c522bd262819faaf)
(b 77
(k 0x1f279244d73f4af494c90d68d2fc1fa5f34cf3339274795e0fc3194a6723d225d92e23e63554f3469044762e87a2a46d3b3fc8eafa79a825fbee4283a0671)
(b 207
(k 0x22c791925ea346d3cc114c64c8908451a8190f17c992fd42710694d8a24c9ce379460a2a31a4711044a95)
(k 0x1763a928da913f479091209f2b09266497e22ea1324bf1746d1e438946498fe91192819f28ba544b55))))))
(b 160
(b 186
(b 179
(k 0x7117e12b1d225426f4ec9e91293a6a8ca3a7d0aac9d123896a99)
(k 0x2852a6f2a52746d3b47c934d43051b4aa7aaaa328ea270714f6d9eaaa81fd2a55b6e4a8cc0cd30bf8a8d14f53907d3592624d2b1d07d4d8c257a7249c964efb))
(b 176
(k 0x126a344c09b3da39fb27155aca371543c07d9ea76e549c64a0aca87a9e7284aa4c69a390f4669b311464aa4e898954ca33350a56daaa3e95e8796325)
(k 0x824898c7d304a1395150c29923a83a6a549fe93a4a0549ae3b27465f611a494750f112997eb24b10a343dfa9a9fe7d839a1e911f45d1a479464ab25c7126c28c6f0d41a28e2a284e22ea2612bf)))
(b 125
(b 116
(k 0x8b1362093e6ba0e8d4643cc9a468ba68816984711045d8c9ae4c9f41f93e459321f2af1325d1a6320998fcce9922de66ba24e5)
(b 172
(k 0x1e51924e458fab8abaa493e819278ba6cab3940fa9326d2145e3214730a6ca31173ea4c1fa2e4ec91551f5325783ec5445933194268ef3)
(b 102
(k 0xde8da548d3cc6911744af41e68957a6c53e064a8a3c0cf945e326b88bc6de67d)
(b 81
(k 0x22e9995e52c643095e24b1945cf33e9ca9b27cab22a1f2f33254d9994aa0879a2cff40e4a13e79c562e89)
(k 0x292adbe4f53cd074651334c1ae323693e728e25591a4a91546d47798f3595035044491ac93949b09)))))
(b 120
(b 101
(k 0x84d34fb29468a647103fc5db66893615d33332068499a34d264a80fe3f68c5c932fd037d88da1f093e4d13ec9b3d)
(k 0x931e41a29b8b892389828d40c3ecc14d9269908b349f69e9261c4691e4c14d93295))
(b 185
(b 105
(k 0x4d519345495548ba3268b22f906141c5350a32689c4951f445cca05db7de5f2368e64a80e9446117495508fa89)
(b 100
(b 171
(k 0x613453d1e4ab255190cd5c4333197a4991609b99a321d9d95260a24e5)
(k 0x4d4469425e952234a12a5f687c850903ebf676af92aa6a6a8c982464ab72c0c06931a26e29a845a247d2569a8c8a3c25caf3))
(k 0x1a269284ab0f968956389233ee2e8d0f94d916909428797e6d946399e689)))
(b 105
(b 97
(k 0x119084b2521c2936509f2333f442541799367c8a1524f93cd528b2727eac717)
(k 0x6564c64f950453632908309ea652566aa0a12111353d4ca291a283919345f2309e687a821a32145cf37da133d282a4aca8b9178e9a271))
(k 0x1e6772fcf9424cd2668499ac10d137c5c0cad1469160ca8b44942a914d909e651a3a7c866c5da2fb)))))))
(b 144
(b 120
(k 0x958cbfc3ec950fb4f92a918b97a4cb45031033fd7a0777da447322cbd8baacd7)
(b 165
(k 0x324ff504ab12581a3699a468f8ab2560ec13cc47de6d70a18f81ae4ef9485366998a1c4c58189940525255216488aa6d1348c91a3e80a4b4712ba6a460fc87a39fe8fc9de6fb)
(b 175
(b 147
(k 0x5248d9398a9da3f171328b8e30712143844c9c714f92a86956ff)
(b 172
(k 0x2652791bcd1d1476492549de674956ff4ec3396a7e9827a8fa8f849d364a89e43972892d4f6558892349147cc51c53f17)
(k 0x83a64d311a9b9222e92aab11748dfa7f9554f844c5cff41d2a55b043cd262e9220bb0348cff0bcc9e527ea9ac9435121177e9ec9f24eff094a652344bcd1a5590d3a5593242d174914752af5)))
(b 110
(k 0x26e9b8bc54899567dbcd234ccc90b5269a24c886b44c944956ff35c269822d495892bbe2e86b44717fa265588ba44a116f8ba3a74a6df6799af1f)
(k 0x81b04ab48c93344609a28ec1cd70897ca2e5a9823e9ae6887dc9cd73cc950798383ebbd26325173e4d35a8c26bc642e8fa0e6f94a8e26bb4491a327c96a939a2143170554d9faf93cd2a6ba263e99)))))
(b 160
(b 186
(b 132
(k 0x1741a5120d6711941ada23793489469069f1f41747d449a68e95f192fc50aac1cda20cf3343cfb13daf935927897e2723eb24d1474af3495695)
(b 147
(b 99
(k 0x1514950d1f4935ecab0fa4992254a1b2708d9ee0f35)
(b 117
(k 0x1015899495134e9)
(k 0x34855174f6a0a251d1b47125c9f2bc72a64b11197d8fe5292635844bec931fc49df6778fe4d3da440cd261c4d23e94a4881f9729b1c4135f649b245b2c410572489fcb546cf695)))
(b 117
(k 0x379fe1e729a6a12c42c61e3d8d6699ca91)
(b 167
(k 0x2e512469323f92a7b1514491a3fa324ca6a6f2c42564e9aa325c91a93)
(k 0xa9bfc95504e52d41fe690a1789bc2e4bf6487e3fb3a4f8bbb264e8c9ed12728285e2b92556b46cef34c64c64a0b95270f0b2d7cf64696a3fa3a5885cb2492b948d0729eeeea085a4fac98ec9d26fb)))))
(b 174
(b 132
(k 0x3a4b5254732941a52a55afc46aa50304ad0542448f23ea321f4958ea020619a9e5013f51a9b)
(k 0x2063e9925aa4cbf495012c4ab0d31a57e7885acacfe7794a5896b40cef49d270f0c947a0254a4e9d9ded1093c765680a12589d2fb))
(k 0xe5435031a21e2a9b24bf879a662a5681a94499ca94a5681aa61fcc97898ab1095648255fa86c74a13a5032fc282fd649ca5581a64a955fbc61e254e54a51d264892ad353448d83b04db)))
(b 152
(k 0x2f424c7f295764c9a67dbe49f394c1034d267dbe61eb147c91893b4cf948cfd7994a60a76589f64ac58a767d97289be4c10713d92a528534ad62bf15b1ec8b3fa569394abd3ce1ef1)
(b 154
(b 147
(k 0x9b21d623eccca549480af47faa44ca924892a3898a10f2b4f88d2541367aa8a5238a02912656317)
(k 0x5dc5d41087ac4a5998bb27d4b04ee7a4d488d2b12e62eab264a32d4a9044c5c8f2649f405ea27c8ba022069145e66b134cbb5596aff))
(b 148
(b 165
(k 0xab508954dbfcc92d452a2e1428b17a45a2e9fa56ab7f9469388b2951749de6899725ac8c15693c85fe08b90bfde60c28d2bd1d06720aac99093c04f69c9f255a262efb)
(b 174
(k 0x8b826e1f17a395284aec995442f5564c9260fa932ee3295c7c09a93c261e224c1499e62d95224af349d1d7da5701)
(b 186
(k 0x12a7cc3cfb49cb504ac7d262331f2d51287a64e503f3ed1944aecab2324c9f622d2a08cb252b0f6091a0914a8d232be556b1)
(k 0x7dac443cf34c96323049c3e2ae509dac4f347cef40d260b160a8f0f404f37d952f9))))
(k 0x47c8f0fb9e89b2c4997f826c82b126489255031c62e8387da6c7724c7b2a507046a7da24c8fa448e250c5e3eef4cd152ecf1)))))))⟩,
⟨(b 105
(b 190
(b 166
(b 122
(k 0x1bc0faa52f5a685c249b0cefb023c6c7d1bdd60da4b9f475195494a5a693)
(b 112
(k 0x4150b3dcdf1be9b216498ee919de7b9bea503aaa5417691a14236a4cad5acdf3eca97c88d9b49ea5aa12b612eb)
(b 102
(k 0x1f217a12a096685942eb2ca7c8fa9192e4dbec1f289284ad759bc2b5d6388ca7c9363e4d73eaa425b193e8ea3e5529483e66632a256648875a0b0945c5552a3ebe542d3)
(b 97
(b 116
(k 0x76bad051952909429251758caf902dc65d66b9f47590a378ce3e47d29453465360eb3bbe5165d)
(k 0x212eb0daf937c34e127c8ba379bea10677d81e599de142fb2f47e9b25c83033a6df60ee5d6f8eb3782dbed2335cbd0fa3391639bad211fab41cc5b84836bac5d1f4eea5))
(k 0x152eb414286128295a6fa2ccd20c369424d87752a52668ed0b38cbd471195013ed051f5524192e75)))))
(b 152
(b 126
(k 0xa9069c25494482261249b4cdb28d423695aeb196f7232a490651bd4df22e7aa12a099a05b3f952771d684a8c832d616ed)
(k 0xa303bbad1634d214995a6fa84832d40eeed425d6569fe779ee659f66d9beb30ba4783ea4da63882b8f619bacff3ddb6299461beff3b55aa9))
(b 103
(b 111
(k 0xf97db7c7b304d33dcef294cb3349342484a0a1fcfb03d2e8da771bc26df65b08a8a4da3e8e644a4df2eb)
(k 0x2d47345c5528dd66fbe41245d154c129517759be9b07dbd5be659ee6696a498d12830923c0fd6a3b8ae218a6379960ca8b1cd264dbe5d6b3))
(b 89
(k 0x8c8f932dde5a97aad03ba949b7c8d35e8e248bac75344f736cdf0bd369da779bea3)
(b 75
(b 121
(k 0x33536ef3dced2f4db32c7f2d47ea12224fd7c844a6c6f1dc7f32e32eb)
(b 111
(k 0x45becc11fcdb32c769b675c4c75a163f9c47e9f2d3)
(k 0xfb07ca25a6819be80936a523c832443bce63ea069a9ea4897a155172f5d6405bead1be3f94a5e9a67d95a0d36d97af92b4c544838bfd076081f6331734c56cd41fda67ea4e89be5d6a9)))
(k 0x1dead0ed3e5ea68b6cfb32ca334c1499ebe512469a25693676a320eaed46566eb))))))
(b 180
(b 166
(b 163
(k 0x2262a26a599b6327abac8d)
(b 91
(k 0x9369a132d3ace548422eb54b913051d405b59b4d263a8e28193a549066598b19)
(k 0x146d340ceb0cb94946498a37c96a75851a84b511b9ea9a9abacf584d0c8d16a11737464a32d5a6285d6116896291afb)))
(b 142
(k 0x93244127053e5ca7a82da0671769d6a12149d2d4222d11f519728da7c9deb3)
(b 162
(k 0x2a42f68219952a345c4d4ef1317a2f4a35490a6fa2f070938481434198913093fd395e9bed30a29428ba4d66fb)
(k 0x10f2949335ced3fc1de568ca0289a0e7f9be669ee7aaf4988a137c532a5f66891295a0289a0e479467b9ea41b14ef))))
(b 175
(b 166
(k 0x1ea3d6fca4fb424f73b48c9122e8ea76b3505082ad5f68ba12668ea8d19a16a8928df654926f9)
(k 0xff2067fb34751e4f70cd4d8ea3b98281a0e42946529525ebbcc534c286a945d0f4c5366996a0758c9f287a6c7cad48d7d946117398ee42bf4b51ecf9068be4ba2a8ca5a90a871e55adf))
(b 166
(b 171
(b 97
(k 0x4dbec7724ca942549039a84624a8a6338fa7d899a3755586120db55584ada0bac16cba2cca536cda3295211712d54fad3)
(k 0x236fb1d67da8c2f4eb8482fa6c7d21df6b5334a90951943ecda7d7583e9b5a693))
(b 91
(k 0x2328932cb51d40a93ac163379054d6b05699ae469ee628b8c5d194d5051665a95a50cb5d709)
(k 0xbca342c2a12360b29174b3524152db3ee0a59c643ac505d67da32895992651a0aa48eb5249550c2481a2e0a69aa85192b41b4a1b8a25d6ed)))
(b 163
(k 0x3e62ed132cd70a96bbdd093ecc10d18b97acd0f9448f215aa92f4a1142751e4b31f5fa45ca12f4a32b4d16b82a4bb350faf91e632eb)
(b 162
(b 187
(k 0xad0c9747921475255490a96f8a99a9a2a49f4fb29a9a9fab31b6479f64492ab086dd04cd3692634c25254faf9)
(k 0x4143e552b69be5096607cb466e59bf67aaaac2152a0bf69298b6c4aa229894245e925988f4d4d784c1c40d1682884a55f31309ea241b56650a55f2819523c9fafb))
(b 179
k0
(k 0x1070d7509a2a49f65a9660ef374647f4cc9ba32a92d412ab52a5fe50a6e3fbedf2db3340fb79214a93360e989ee7c854a0afd464b56d89cbfcb30255f29b7fad47c966c528c7ea327c8f26bab5f6df))))))))
(b 175
(b 95
(b 118
(k 0x253071822e91a276fd21ca968bbd1702ea253609ba6ca5054998a46bcc06b3da6c7f306520ba7b2cc97035c7cba912e5490b6324391a21c7b25c8d5445d1451f4644edfa8fa45a2df)
(k 0x126f30f76587a9d45d1edbe9b2741758a778979fe9b41dbe6983fcea9b09b7a9a69379982a9))
(b 166
k0
(b 90
(b 156
(b 190
(k 0x10b06aab4833ecb92ea44792ccaf011cd6911e4811dcba1e95e5ca6c9702abd54a9528c8d)
(k 0x2558a359a69b28c52a9698c1c5aae45c9192e4af489a23f51a51ab4136ad2d4958c9fa469a685889244fd2b48d2558afb))
(k 0x10b0c5939fe5ea16cd2e4d5105578a3255a6889726098a669fee907db350f4d8912355a5188fb457a1f2599fafb42d96ef))
(k 0x439d24e97a859eacb0c55493a4d9f2599d24a91a57b34f7017536ff41d9a878af658d6519aaef))))
(b 114
k0
(b 180
(b 95
(b 111
(b 179
(k 0x92b94c53dc5e91e09396b547f1eda60fa5d23d967d88bb4cfb35bac49a828289a126eb22d127a882bacf5224d6f3)
(b 195
(k 0xc53f4e53dc45deecb08b4492665882b544d1c4d324c47234d6f3)
(k 0xcb079c149a0e9ac771a60d67d1c5372cc77049c14fad3759ea41cdf394f734cf562898c14ef3d59607d759963aa3e4498b053d5e759)))
(k 0x3148921a7d99a62a4c831ec7f2f49d23e79a0e6f8f67f81ade68924c8f628890f6839e66b44c24daa458d68f1ddd660aa4cb))
(b 162
(b 116
(k 0x579127b07b21bfca11131d5374d46b3db14898e23490228a0e0eaed44d091aca350af4071509127576a126882493c713e8ca93)
(b 111
(k 0xb681882cfd0f1446b6aa2c6a8a2829ca81b1430a72848da049599d4e57691a93131368ee84935505da89a4a3b4513d4f7235090fa36c15aabd)
(k 0x930c15793ad532d033146aaf4b51a43e8289f5266297a36876b54af3a8bab3)))
(k 0x105394b53e53749d1f3eccd3d4ff3b441ce5509667c9f612b50bb507254b33ec976693ac5304d73bc48846c14f5424f924a9698a3fda686b9428d2623f2140ce235916ed5096acb)))
(b 162
(b 111
(k 0x20a611d418df2829823a87cc148d3b47dbdcc11d46d35c9c9a9f2a4bf420b35839da6da269ba7ed707c9ad3982982354ea95)
(b 121
(k 0x7f9e4932146f1ec9507d49bdc224ba4a9446d08ca155a05d9b87512359a23698c8c8465f73f7692a7ea06288fa369fe75)
(k 0x2544652a2353669be45f28c232955795ae915a5190abd08c9f4f64d9124e97a3a825a54892f54628c5f56b54214818c8d61f4ea6b9a20d6f90a27d09e750bd459f27f95a6297512a9)))
(k 0xfb34c579f2cb28cb5305070d14760e7ca4689a068f996ed1f6284d548c9d0894e9fefb2a5f2768eadb35c35e3a4d9f25a91a5e99af7)))))),
(b 102
(b 162
(b 105
(k 0x5097ae540c28c89908b232bccf91f4455e67d962a09f27927c47489859f61493e3eafc3e4554d86f5f9621683a9242d14455508fa95)
(b 125
(k 0x246f3056c0cfa34d34f9036af556464793e4fa388a3284513e52a4fcec859f20fa90ccd374f5e64da3af7)
(b 85
(k 0x81b1c9f03dde64ac55274951d27d1e8f83aa54486e2f31e448dfe8aa8a8da4ae54758e5f9cea12b4b1)
(b 185
(k 0x1551ed5e7d2b4f92f4ab0eaaa8523093e929ce09a492ac61478f6a12fc5c5e65e9f21e67d1a51e7393e1ccc742c7539c7b27d423dd7e89)
(k 0xfa7b0c71f495509123d90b2253e7395b3d2c44d97e799427c8b2212c7aa88db1d0b39d6d1666a49cbd3f4bf464f99ea3a49)))))
(b 180
(b 176
(b 194
(k 0x17abc4f4fa419124a9624cb1c8f1c4588e25d932d11259da5301)
(k 0x63a0286cfca1095509468b1c4f32c416cfa7391e5d8f65e9565f9f27b9320b64d1f471454993e54215d3e8964f2ecab2548b0faaea4a519064a9ec995796337))
(b 166
(k 0x9996c8b)
(b 126
(k 0xbf1fc8d2bd07274ab0d65d93255c7c9bac414790aac993d8d69f916d3)
(b 131
(k 0x9ba648941d2747c254fe2cb2145525434a334ce2a14049d2e4ab)
(k 0x59e8e7122d071fcc534c639725788934c4923a9ba4e0f59dd957d5068e715097643c34b12823f9f62ed413ee3e2858a4c90e255620f7474dda6f9)))))
(b 174
(b 120
(k 0x2550f2711a4892a7b0793291a264af16d2a9b)
(b 125
(k 0xe6892b4950f3279f4871c41c5e6558a0c84f33e51d4aa1aa108f448fa3ca324383ec84f33e52a9b)
(k 0x12b212b55340cf92bcbd0893d92a26d5e4387b5593b0109550a529aa062bd0393a329b956e710339844c0de672843ca4234b6698aa953942d9caa38f68e9c542c7)))
(b 168
(b 178
(k 0x1c62a46a3c1f295509565e9e6bb0a146a7cc5)
(b 202
(k 0x3cc729764f9630d47cf911b799325196255c0c0e2a163a025d95709)
(k 0x7dc7c2563e38846a7cd64cd5cb114f455e6809f6b3a7605b50a563e739629b23e12ab1404f3314713588aa84bb3cd013ed1f3e53747)))
(b 171
(k 0x5dc7c8f9629ba770334d4741cd73cc27c998f82563ec72c459819ae79d043d976639361829dc563e8ea365884ccf51557cc747e4e79a0e0bb8ec9d3f4e5071331b0bb9d9624cc568efb)
(k 0x4ed1f484bd41d0d0af7e97255c0c28ee7869f683b94f3))))))
(b 172
(b 162
(b 166
(k 0x99bdd424cc5415d429f3fd1b1154b899a4e25a3c9522425e368aa6c7750a328593ec709f2849b8a93357c99536428ca4abb)
(b 176
(k 0x136af3453d2c44655ea0b9c93a9a3ea46c7)
(b 171
(k 0x26c978da4ec72333d47c27d275093669844a6d554652b15)
(k 0x13f3b4747b47c99a464fabea1a7e93b1c4aa7a8eace69a4b0b0ff0ec714c8fa6895e4fd1d24e4fcee2a7b8344bf4d504f78f88fd351b4fd2763a6c27c8b0898aa651d5095abf))))
(b 180
(k 0x714ed2510ed3316420969f3151f95a8490a2a938a16292169a3ef918af3)
(b 174
(k 0xa1ac42c5278f9d23d9ca55c848f42519494bf3e4f30b143879aca8d34d1f509d2c724e74a72729565fa32e709b48527509627ca32558a3a85e6bb0439edd213ba2be64e132b55f8a6ad5e701)
(b 168
(k 0x2347112c63315470ab8f9324fafcb12448f84aaaca18a9728eba4a398e80a2a588b927c5f8fbe44056a62bcc98a368f96547e425fa024853351d2b2ed0f79a3a9b)
(k 0x1375f4ed622c646e940cc11f4e52fca388d34c2032751d1a8718c9d9189e9772747c9746c7b080c9d0e5d9064ba364cd1d6220e81aed0126c4d95f1f67e91c5427d3650a8255c7cb160be4f3)))))
(b 179
(b 180
(b 111
(b 85
(k 0x1ed411411343f9e96992d7d2121d3904d3ea2a92cec4e6fae53dca3a571d)
(b 97
(k 0x63a2c7ba6974e74ac9f0eb398f23f828a2d1e40cf67393e22c9f39cbb3d1658198a958ff15)
(k 0x494ea7991a698819ec6b0488db3d5ebad2b16c9a8f07f1449a348f220a2a1c9767d095cd4bbc28ab92a2a1a62d9d4ab2345504940c913aefa55a823d9367a95)))
(k 0x2347b3ccfa4884fdd681b9cc110303cf637a24915f84687e8f5ea8cb121c9d075bcd1e3692a4690e07fa449a3d97634a3d7a1357eab))
(b 162
(b 125
(k 0x2c543464ab08d558fabd1563497a81a849f0a3a6a8ef3)
(b 140
(k 0x206469f43e8c6469623d8ba4fa6c69274bd02ea24555ca4f9c4699089a039d96be958182da547d1366a09b350ff99c95273dc46dcaafcf47bc55e6a1)
(k 0x3cd032b54928c951f535044c8d1f5fa7c4d4715eac43dd123e84fcde4bc6d193dc5b13b38c9d46276bf4d52781a3ae7)))
(b 168
(k 0x27ea3a8501234ab09b508e246a7c4f9424e91a55b9c1132140cf350aca5cb1c3cd42518a155972bb17a4d922b1)
(k 0x79b1cb10a186a3a4aa065897a13555489bc85549295226ca11f27594f338a858e5588c9f47989a559415344d2ac7b4752aa12c576276bd2ac90afcf34ae02ff))))
(b 193
(b 180
(b 111
(k 0x11644d947b4a4bb1c47f1acb90f61d6513957a949828e830905168f0fe4593e3da3e5e90e0f737272eb4754147d1e5c96c3892722c7b699ca9d8fe4690e09b3722e06608486be51305d677)
(k 0x252753490e9a92aab27c9d28d0d034cea8f5596a4a93a4fafc07528b4d1e3492a0753d9dd622e8e24e9725193e91))
(b 174
(b 88
(k 0x973cc8725423e5263a02910af58a3e2e92a5a97a255769b11f478f69aa1a909e65e899bcce50ed1f4d58ea1)
(k 0xb15ea5c2ed1a1c49558a6a9b2fcc706dc0dce8f875945274d4e563a846d95e4d81b68f81ddd274d54209538a6aa14a58e0db48c0c43956bd31d62234af2ac5593638a857669))
(k 0x1df010bd55963034d4e70c77996273b9446e429a9e6028646ab47c54b12b49b28c519224d9a257812d1ea124555344af9db9cc126a518514d4953054258b1e06eb)))
(b 200
(b 81
(b 168
(k 0x23dd71539cbb0954b894934891c4608e25b47a845592ab1044c55d662a1e8696246a7c0af3ae3cd18aa527aa367fa3a0e2752851519c8f2c4bb27e1a9b)
(k 0x25563030f341d8e5f856962db2bcc113557b1e06eb4747ea1a38a3a4192a06347a849d638ad2ac1d6429526d62136f321cab5dbfc0f7035593a4f84b16c6b10f479ed430b))
(b 162
(k 0x1470b3fc4c9fe9b27c29b1f51a0e85a3abf04ba8d8e85bcc4c91e3e9a24d946858226caa32c58f03)
(k 0x10e58c0cc139426e50c0cf643c2cf3058aadd24384a522b14dd1f4347d819e65a8869c45f292872530316af350890c0ce72ec3cc34f340536ff)))
(b 180
(k 0x40c122d32351e4a9a28eaac713cc9f3ac1ed7ea304fdd69ba3ebf4d5033cd4658922991a68f89a38a3a519e61f30f28cc7474993066e5a89e982a7c85d6a1)
(k 0x94c0d0d3941632987a6e939de60a362f4c134e3ef93cc4a9ce50962938b146ca12f6065693e8ea468fbac26491589424dcb5638e94d4a149dce2c4a11c4e92acbd34c36ce9909f28ea563eff)))))))⟩⟩,
⟨⟨(b 160
(b 186
(b 106
(k 0x1638792607d93abd3a58becc131ced40c40d3263a1ef14243d941058a3692a0c9d3b455f60bf274cd0995899475820b599abd1d4ac338fa5792658cc3274253aff)
(k 0xfa4cbfcad40c9308349956849e20feff40d5a7a93e1fe87bb50d07641bd49ca1ef115a4ac2562910b14c93a4893e49a221ec5780fe5b09184e53e9329d2b4ab2c4957fa06b3))
(b 176
(b 180
(k 0x24ca3424424c15195e4c96e30d2727119499468e9567b)
(b 174
(k 0x2dcb388abc3b91e5884756e48abcb349c9c31d269491e9d93278a125b9ec49519309e2445191f63a869daaa81a5da8cd7488a1ab757a129b)
(k 0x26e6103ecdd6e49a8c732c4ad2ac28cf64996e2656255a5ef1)))
(b 131
(k 0x26d3751c2a651c3cfd26513444b760a5ef13ed0d0b54e89596c78a123fa5a8891a7b51c2c0695a9f53a878f641912469224795a4a82565af14644d50f4ad6e7dc44ed4c92eff)
(b 165
k0
(b 121
(k 0x58a3686becf528f09455134450f0fb5894627efb2dd3a16f0d425194dd270b0fa4ca32729364a49d50509214b71d49b868424fa9d21491254b105d8c96e84a6e56ff)
(k 0x9357bfcb127c9d28c51c2c6b07d728a4c74a4a52928389d5495babd2b7f98e9b))))))
(b 164
(b 106
(b 174
(b 123
(k 0x3098c8d4b43f1323e8ea8f24cc10e24c90f3ed37308fa7b03ea2c7124c8586a57471321fb8f205f28695e959671f)
(k 0x2643063e8d0c18f9f2852544853246a4c9d2828c83ac854115cee4ea56293010fdf607ba48ed2525526af2323ecf6a3a3e49949515f2b3))
(b 132
(k 0x16ea0c3d1b3b4f5464fd3ed014bd1d0935190a2ea323e90d1f5215bc146aa4e8ca068da5e5d96e1464fb54935be6e7d85b90b375249f404952ec1f56e78a8e3ef9)
(k 0x1aa92ab5192ccfb1f42347b819e21772747df272880be5052ecfb464e597a4c414f695a4e474b73c68e1057dc6d29224fd3d5013c65e9d)))
(b 176
(b 180
(k 0x479ba4c2551647aac5b2cc992dc0f2d52dd1637857e7aada9aa7c9c4960337498a6c051f3c53d3b525434f6a3)
(b 174
(k 0x939f52522cb325c5b214993c424ca69b843d232547cf13dab4b7)
(k 0x8cbe4fb53c7b41c7c8a663a0a4392e55c87414f72f1f29b849ab4b92dd054dc1ab377c9e2a32ccaf3dc8c458f914c48de2499ed5a6198e3e9765b849be425ed57c9e28f9ed46c1)))
(b 99
(k 0xad21d0b09380a1e8f9fe5b93e16d0b3f50d51afc8095a9190e5b93e51880a4c872dca38593a7ab5422cfa10e9547d561cc8710160b5480a4d5a0935f9ec5b12747d829797c1b53a4b4ad46f9)
(b 190
(k 0x132a33d92abf2ac25d664995e55bfc354b34993f2ccb72454655c2d2b07b4b8c6498a0bfc43daac1276935696e0735b9ec7d07b4ca4d465993ef9)
(k 0xab07d8685196f0b48d29475aa72849a44972645f27c871a4b72bc9d4ac7d03da8e16d51657f9ea495211270d72a3ab39d9c4f9)))))
(b 165
(b 176
(b 118
(b 126
(k 0x26d1711f45eb6959fe7f49c18e4e7f93646a3c99)
(k 0x13b54cb12ac7b3fd2f45c47d07609fe2c62e0c29b21e80a56912ac5251d9421f179d9fe43916959729783da449528c992ad1d60d3c14e0e7fa5c17d32479265c860a448723c439225c9ee0251a5723))
(b 112
(k 0x1318592aa7a3ec1039cfd8294a3e7b4bc12e9560a6cbd04ee52933692a2f842d226d26cb72fd8327)
(k 0x8fa6422e8749cff4a9325e8f92448d3d47925c6925536b1224b91824597a5c9262029320c971062fa2d121aa7541c8b2151e4688b039916f92ab04932352aab)))
(b 174
(b 126
(k 0x23ea48e21753a891947707b3f91e91ab4830913da2eb10e24c90aa485f46a0a9b)
(b 131
(k 0x23a42a6c8087da572d47c1fa6c8f4cad48d2764a91aa3a3e8e88b18e56ad)
(k 0x7f95a1e3dab49531c992745ba66254b79091616a58c84b721469236569b10e62a3e5a9322468f1fcc14ad5a5b893c04fb47d134ac23ab543a5562202b12b4b750d36f9)))
(b 172
(k 0x44c448d0953da2eb12e445d82369124b9ea9591a4e972911a44a96223e4ab05564696ed5182bf0f9235624e96e0f9909da2e97e4aa65829b)
(k 0x1531bc872c53b47c3da5e4e9ea9583da8c9d2351f2ad7b131f24e9ea243454ac913e54658c2c292ab51512113499484ca55eb17))))
(b 159
(b 172
(b 106
(b 186
(k 0x232f51f4933fc1f50662aee9d9ea7f9da7b)
(k 0x23284bfd3f030add828da5e1dab107d5b966a49276f157aaada92a93337fc8428f094595e25e833ea4b0d095d256e1feb741882ac52a24eff4bd2146d66f9))
(k 0x93435624f9569116a255214ac4aa2e49a4562f9444908fa4b88bac6368488ca923ec84b14450951d177f8aaa2f194e5ea51caf24d0f86acd2d))
(b 106
(k 0xb35ba131945c10b358c9da5bc94c10ba8492a24a5d3b509349f217cad428fa214991f56f2b)
(b 121
(k 0xf73b2f49d4ccfe88963131478c93a4ca0e8bc6c92a327ca1b0b07f9da2262a165896e1fd3b2b)
(k 0x95ab49a2931b2652b31cab2762e911f426e9d3f91e4192a5589ba4c954ad092dd62f91228d9328996a07d9b906929fc4cd2e71579561330b25d134ac9d23d62bd))))
(b 163
(b 174
(b 106
(b 126
(k 0x9ba3d171632b17cb51558b92284a8244a764cc6c9d)
(b 60
(k 0x99030cd6ca80a527ca831b4ec92a02292992bd014953b9097efb09345d3757a1f03)
(k 0x609a424e4234ac4b52064ca769596a7d9761253dc0cfb5787dabd41304485f699589541a55e4790e1f6af589823da5c9d)))
(b 126
(k 0xfe9111724cfe38932af2d49d2ac46d5a47926859324ea34559214a66e11f3708d47aae4a84a2e4cc0c46856ced0b46cf64ea4e5a9321331b4ae2eb1)
(k 0x7b91ab417e4695ac49d0569de824e96a15558a64912562e3ebe421cfe499324eafc10656a662e4aa4a459764b885a4c7b4d55546449c955e84892a2d0f45d5703)))
(b 180
(b 176
(k 0x3d4914dc1d5068ba02989863b91e4c92aaf02362ebd4183dac48b4a834cdd1eab2e40fd168f8892f4f59383db54bd1093ea6a7c97e6aa4e6ea3)
(k 0x24c17a7b9ba4e49a8c7721c8b45cfb10924d465a9567dc7c1bd2a489327d9863b91e93ac4c5))
(k 0x276a308da0d623fc5d0713b9ba0e8fa32246a3051a358293cf5192c5aa27a7b1324991a4a956b147cb98bc0c5592643a7625c99255622549b264891f582fb)))
(b 152
(k 0xfe9a93a829aa95af4fb41d0d09ba1a8d2cd46619224596a439330b061a549958836a65665cc5c28d1a85a22939fe839f68b93e167173ec9125562f9)
(k 0x8d4ab04b12767da5e58be54727495a6e4a9f70b2f517))))))),
(b 103
(b 171
(b 205
(k 0x28c6d044518922e8b236a1f2d10f3e9424fa2e4d89f7b9621047915a49a1e51519351d22e3ec640a50a28c5323cf645ce6358feab)
(b 185
(k 0x1192059907d8c89a4104d8b8be208ba89)
(b 190
(k 0xab579648d9829ca2ecc9ee175123691f2d159c2a9296acb1d)
(k 0x46d352268e846f0b074de5a1363ee16333b5c483a26f71128c828a8c37ab49d126fb3cc8f96b2443cfe6d946359e6104592253e4ed1945d354755b33))))
(b 179
(b 87
(k 0x3ccba8b0de3e86b14d260f4491045d23d16a108b29ac405125bed163d8360b6459f4fb1ac288fa938a9121884d1f46b39a8c595469ea9a2c9168f8de0745f1cd1e0de4b1ccd69f)
(b 111
(k 0x7f24c71146af9165594434cde4d8e3170ab4592e338de3c93e36b04aaa7a8e8e2f7)
(k 0xa2a3034558894f5714d5468791696a3a151bc7d0e64092627c6b15c9da4c512b5464587dbdd6214c9b4e83996481558b4588de1165f559123f93a3e83f9bc53516ab2255a5d)))
(b 163
(b 185
(k 0x3d85b711744d1f4a114519)
(k 0x2aa373ceca5d093aa8ba7d8a341206a2a7a38a2e28c7b1749d4e47d648fb42c7d24d1fa6c64879e61ed3d506061179cb2c9f1ccf343e1725216088baaaa3200a1e839ee14229165564cd1743deb1d))
(b 187
(k 0x499834d4ed352bc7d09d16916578fa2e95ac9020d547d4d546589d4133aad647aa68859accb26c9ab6cad22caaa3b1f1691f11733c749b49436eda8eaab35534baf5)
(k 0xeb339ac1c4d99641d136d95a459754d42d4909a0f65093436d3e3e946752b493141224ba29b6d2bc7d26bee7315)))))
(b 112
(b 91
(b 187
(b 82
(k 0x935bc2d1d4675445b92f33057499a63189e04b7da4cad2f47e37983471112dd270b)
(k 0x931d46319ca50fc07f0742d2652b5c0eb3d0a5263191e1d51228e9326c73408e24f0a398c3f169f29e8de79057458963785a22cc609e31af47307e8b1ecea41))
(b 180
(k 0x112ed4b5214741ac9a389122089a94471224535e6929047f3a8f3090bd208a2928e23088a89e93969ae29a41448f311)
(b 166
(k 0x13d48447896d8cf73ee8e81a2669a360634dd94a51ae670903fa3a9a07545a5b470754b6c74d84a6a2c261225f315)
(k 0xeb3d3e4a395afb53d2544d435bd0f545074cc18c931fa6647a22449e4449ee2228da4e0e92a26d7))))
(b 97
(k 0x114ca0109435154f923244555119aaa1692a226762a99879d352542d43b2c24ea2a9f23d029a8fa3a2b0936cfb504ea769f24d10979a4292a3276a224f888c26161d4318eabd2b48b27c932762a6d)
(b 93
(k 0x8aadc4d3d48ca2a1e8ea36a121d4f54b5350eb0926d558515125af98aa2255a428e9ea535153ed550da9361632848a44b4f55b84a3685d4ea5bc763271)
(b 89
(k 0x3a9f28a83a368e20d75f76926a1134a1a3a9291eaaa321ac5f1962ab7)
(b 79
k0
(b 87
(k 0x22a9322cab13547c64971b42aa65a3c9f269161ad553ec2ae1d5588e648e68f45482498e309)
(k 0x111134d63f91e0351355693cf52d4cd153cdf24f50b13414c55da13d28a3c42d162906379916858f64136a844d885a12bd25c9b1ec8a896bed0942cd688a4d424593e8c9c455)))))))
(b 100
(b 166
(b 171
(k 0x115a3a326347d2323ef7324b70fb41e8e47dee879b72d0ab428822c8f23696e18cfb3d)
(b 179
(k 0x1d40eb21a3a3e93aa69aa168b4ccb8c3c0c68942992b88e23e88daa50b25c9f3aaf41d6429392799a36f7)
(k 0x18d1250a1664bb52d1d4f75153d193194d4112ed31a323a8fa2899207545d1d0f5556f15)))
(b 187
(k 0x1a53e89194ab1e40c33b7ca3e49a12850e27cabc13d5a7d11342c4f5e9166d92e044b4d167aa123d135564245f074714f9d4458fa4995eb7)
(b 179
(k 0x42c8226a6aa1214812249726cb1274792b43489a389ee408449b43d12431204591c41d3a8f29f07a5089cc94893a8899d52526aa6912aa9eebd268b2ab)
(b 171
(k 0x1ac792246d0ab348f2308da4497c7d12383a2a1572d8f8db40d1f9e9340a2a12146d358bd214732bd56448a14f8fb13)
(b 163
(k 0x10ba6a4aa0992319ee892167d08587503928da474f5389927b8faa1)
(k 0x5090b325359ca3b07485515e5715040ea8b93a0e858fab740c09e54c2cfa08b508e2751f56ea491311048edb0750a26134815b90a8ebd4ab))))))
(b 106
(b 166
(b 91
(k 0xf94cd354f5213ec51c896f89e7d9a618c8929667091177685a309423ecdf7c8f95bc5469a9a649f63ed6e52a2f19)
(k 0x24a149ea8a92638a85191346508b848ca309ee3e5154856e81084a84d63089a529b67b89e8b2bd3dcdb7ca142165a76a428c8ca8494d484f70f73ed4396be445ccf1921e266ad5ea3e7bc24ba89))
(b 110
(k 0x1ad1638a842de2642539475552e87b975194549a812221f3133b50743c18d17091f284bdcba89)
(b 89
(k 0x3b42aa892e89b09185414d44d50af93dc654441a6edaa9f288a2a449f44286a0e93a3889a13369c24f9444fa329f719)
(b 82
(k 0x44e2a9e8fa99be41f56e8e9dafb34c4dd0a44844cccdf3e9f689c247ca122ab093ecd47c8b28f8e28495e28e33a3e5d44851e123f304a542883aa48396f1b15984b4c51da6fb3bcfb19)
(k 0x24d0b1d11799ab69e81fc0d1334e8e7d2f43d4c24250a0b7093e9da0fcd3294a9448614d50917a309b68fa14a38ce8b9f68f9b6892bcada6684826ccd4781831aa6263894d7d9de14b09699f6325d)))))
(b 108
k0
(b 118
(b 97
(k 0x349f46328e8c9a6799749da2a31a3e799f68ba4c0c6db34a7c849f28192547d194549a1f3157993349cf3699dea5)
(k 0x2682fc744d1846b22c7989a7ca322c975154295e2133507e99a2e52a8f19266f33ea5c7b194a91b4156293cc4d4282693c7941c2935c51df6f33ea4c9f))
(k 0xf93cd0b0d63f896c2c531d441458e622b0b1e511475263da847d92e4cc933e556888fe6988fc2d111e4633ccafa16798aec2d554b51541cf35ea4f09529b61f6db0be969f288bdd3e89)))))))⟩,
⟨(b 160
(b 118
(b 186
(b 187
(k 0x1c4d24cab22d424e90f637a124cd0423a697a8fa5d0e215d38ba5f69d982378fe75875904711a61277b441bcfe3ac691eda22647b1bc2d1f46949956e5)
(b 181
(k 0x87d94235f65a9cb2d1bc892923798341474e927250a3a74bd4124f6349628e8f5504b942835bd4ff144349bcb11fc16cfe5a8d67b07f6485a1b896348fa37a4ce2d1)
(b 193
(k 0x348f6d13ac6f2d4ab1392be1e7d956f140d1d14246a722e8574e29b1a55168922f5)
(b 199
(k 0x1f8fa9c89a7895eeb40cfb2ad1d394e9206225428e8e2648509b48924d3274bd41a51d8a88aafc09848ba4caa20bab91c51d4d4997a9cad1)
(k 0xb534493304ab3ad715a551565493941ee1e55a820df391f51d75826b7d1b2d5a309)))))
(b 162
(b 187
(k 0x13b5ec7e81a924cc24fb24c1cb1b2961e57932f307d8fa3f7e82ece51d344245a23e90a8e84897485878e23f0ba9984b7c475253ecd21277d9e6e559d5340d26c9)
(b 193
(k 0x43d1af13ece51f6d10f1a4c0cf54241f8fa2131b2bd471f4def32c44e61e819ea7e8fa1571d28d0f1719da9a51cb4b184826b592a8d2a1c25a2df)
(b 199
(k 0x11d3448524cfd2fce5454fb0df564da64bc42267209abf3ccf15353540d4606fb2bcc1cd4a37ae2428e2df878398b47d285320e35313587a768db7da309)
(k 0xbf3f61e9cbc4fb454e54741bc969f5e64da3a6892250485345354749923e8d9e657d2d4d61e3f285be00d51d048923411b6fd353b1f8e2d12857f09))))
(b 174
(b 187
(k 0xfadf72c950d06968982a09568e87d4cc241a5363e9925f932fb07f3261a57a063e94a4c9e693)
(b 181
(k 0x1f6cb0f4acaf4e48921257a721a48d1ec1fce23da4cfb2d3a51d049a961e5a9828e9d3412123252d304493491e3f90a1f67123c49498df3d94ad1)
(k 0x890594d27d84a2a7895f2d4749c95f412ac968b29a4bf1fd3f1c52b84a3aa0aa2a49ded1)))
(b 156
(b 178
(k 0x1e292c3c8911297a1a92a3afb084d948d78a1a9aa5e74a3b2d1ca74b4440e121ed2f17499475f719)
(k 0x92bd515464abbecfd046a8e12f3344b50f53d8d65a83da247f2ac6b3450a26c4658a5c9edf609c9b2d4c12646f12572a6a4ca7a7b0d23d962a58482957f254249b12d26912558d349235e30f))
(b 165
(k 0x325f67a9224d97e74c1cf3034d964aac82c657259c956499ea72a5e07b26b051d1a52f3d4892ae9246a130f)
(k 0x4f52683c652d0589270d3a4ef2961e1830d4760ed13cd090f53ee4e182fb212929f6b58fb97c35531268cc0e1e13b68c353d13d64a13192ad2583824e8ea528de6e5))))))
(b 112
(b 162
(b 193
(k 0x2e29324473075399fa7d0758fa1e23ea51d4e62626f1d46b4fb7ce5085ce5e24563268b242948d789ca23e32284e5245355c61216c4d24d2d1c4faf3)
(b 187
(k 0xc95049a83ea6d416485a35a4cdf2fc4553f314fa05b4d9f49f5253f6f89ab948a9327d1c491295e60ea35454711f42ca657f090995fa923d9268198a25a933f4c5648fafb)
(b 199
(k 0x7ec7c931b4fb1431547427dbe9c992f11f49f80b699afa7e7314b0f47c38a7dbe14af10b51510b52a847d1c44b4da3ea65e61432d2241c4a24cd0414b534fce61c53e1fb457f09)
(b 179
(k 0x399ca9357c4cb141d4fa7da9e878a0d24a18fb7c142f7bc90b59d1b2ad4125a3e52839a5a7d15532f31414d83a8d4a6688b60fad156541054a11dc6b398269f6752653ebf)
(k 0xee3ebf4369fa41cfb3f57e49a06f13451d)))))
(b 134
(k 0x388b2931f46f29446466e54241268d869d2849e655bdc12df61bc1f54a988d6a12461274a1a10d9ea84a5425270b)
(b 166
(b 102
(k 0x96c349d3c44253d4350723d1b96a3e9bbdca50849c65a52a1a8c91b0b)
(k 0x3c48d5a992df1cc2748d8493ef751ce54bc50415dca4cc249d4bcf16f8596632d2349d3c5ee9b08493331494aa3ea1a72a323c592a5))
(b 122
(k 0xf711a78a4adf3ec3ddf6136333c44d235be3bc3ca5039bc6167b9371f)
(b 178
(k 0x2fc234bf7d9e2398ee26b7c913040eaf7868f64942b8f63a91afb6fa6c93131788464b33b499eec9109399093c63e09af116d0d4bd36498933c592a5)
(k 0xa4a06f14250d1258fa62869ee9b282499e2c9))))))
(b 122
(k 0xf13dc7b24c345d25093a0d249a7b2d0d1969270d7b8fa7108ba4d0b1f5427f1ca21e5d1f4f3345be0a66924d3d2751f10f84a3e7da2e49a3a4ec35ee9b)
(b 92
k0
(b 114
(k 0xc92acd712f8190a4d9068f8aed12064fa4c7bbcc4263e74a2e3ea1a089869b4282f542b445d464f16497e07b15d0ad110a931a4f119d370f)
(k 0x10b87a32930fb7b92d499e61bc933ce2e878f60aefb224751ecf34d88bcccf308b91da287a4d253c4d764a7cab))))))
(b 166
(b 118
(b 165
(b 162
(k 0x1175928c6711f6f94657cc4e92648f21e2886f43d928da128b94a7490906d91be5333d)
(k 0x1491c48d3fc43d2626a0a174f926c8d44956cd0de21e8496a829c487a6c7e28c8d45c9b2d53e08b44c3d313e5052ae3edf))
(b 125
(k 0x11a6b8d6df01da1d1235916cd02dae499648e24591a4da4cab28c2260a264f928c7d24ce59e845bec9b1cc5f17632eb)
(b 185
(k 0x349bcd6eb224a34140df3d24c6908dc95cb197598a43a3c7584dbe541325173967a828a31d6938c884a851921d1299)
(k 0x57a6a2c6f45ccd05070ab09ea96c25d67fa467481fa24937ca0a1cc7d17c0befb1cdd6668fe3299))))
(b 106
(k 0x8921aa33d4cd11f8499af11f41f546bb2149307dbe4693c4f75a8f945cf71f4694987ac5d9ac7)
(b 141
(k 0xcd35c898c9ee4e97e7c94a51a7c3e62a1eef91f576434f93d519639e293)
(k 0x45cf963a4cf1294155265194b0327c26225bdc6f47d1711f3ab349d4f886a172d48d173d5193c4e5415260a178b7d0531d0b47d6a71))))
(k 0x26cea97224bb284c711cd724c6b83da6c576f8fe439dead21e85a3e2fccd1547f47c7b565493e4d77891e21ea13e4e547d8eb5))),
(b 168
(b 122
(b 103
(b 197
(k 0x9c975091f484a1a9d4041c67284c74ab1e235ada9e85520c9727cb217ef1425593889ad45011c61a8d)
(k 0x1274e40eb0f9ec24e921f0d3c51f0ed4e61e9d962808234cf4955c749aa028392613e9b23443562838b886a6a9b87846aca2ecd4176731d5263ef5))
(b 106
(k 0x17443d1f2e9e607d8eae4793cce24fa84bf10f4e9824f9423a92631a2424f17398bf8f81c4d72744d0d879264188bb04fb23d3e0d73723ce93c51347de68d)
(k 0x444fab9224425e6879068d1fd1f2c4ab073608964e9620969f1ccab0fd0120c9325c2126b25bcd1a8f)))
(b 154
(b 167
(k 0x3592a4493a468c69a8fe9b28cab0a54d91e4e9463691a7308ea1a95589524ea6a529468315f0cc63388d223a8f95d174d93a5889528c89469569f)
(k 0x25f0d41c8d275134448308d9697e23e22ab4748d90693a2e4fa3a1569f88beced))
(b 166
(k 0x6b4784051a859ac7d46c1f4ae359564ea170951cb43a49b2951f948596aa9b1be8593b2d2ae130f)
(b 114
(k 0x6b7a8fe519269b2ac0ff494450a5652a3e87f519120fe5d1e46b28cdf19cbf275370f)
(k 0x1ea389d493234fb0c9235827da5a54a3c24d1e892ac4b4c98592a8ea5e5581ae6e4d04b85a3c7946a8c2a4ea6fa1e478df16d97abefb13cae102571d483224330d68d26a8ea1a969a5829b)))))
(b 180
(b 134
(b 112
(k 0x10912b76a6286c9c7d4644651e86a623ec1c1024b33a0e23507478a12129115c7920c7d2040de4e8d35b042543b2827a9da6b1f50193a1e1c66e44835b052923e0e932025092279902a5)
(b 100
(k 0x891f6378d6a1464b70ea93ac49f1fd0710f50952930959ac5b50962c1)
(k 0x404a106f24dea8798204b35bd47f24cc1588fa4549308937a1a768465d25d21439c04d6f51f44ad033b4a6174673eb054a952dca9)))
(b 114
(k 0x4e582c934c891351f4e6a324c405ea5c9a625b311ac67519d2f30c91fcd62c8fa2136737d2b3cc8cab22ac0c3d4ed609e26bb252a207310c980a063f9f45316581a563fbb5470f)
(k 0x28f03234a3a1e9bb4c4668e1c5291f54657a1e0e2958bcb4479464e43a9827491a8f20cab2243aa229685a949574b51a5b84d52b192dc8d64a8e0e5c9629f)))
(b 156
(b 167
(b 154
(k 0x4fc648d0b7878496530f4fa9280aa2a192f4a4912dc858ca6a46a6c2048d93956a303da6d0a5196e5593a0f64d464b748ae49a85061a4d43e728e816d65351d51a25f4d202a8c750d4d63295)
(b 182
(k 0x13ea331420d925190147c5d3c52a3fa94156a54488bb25225196542549505594652a2525d27d1aad24ab6a8e8e85ac7529939e6214819aa329782355ac52e4c21c4f3295469b)
(k 0x40e3a468c2928632548d8096aad084a54832247b8fa024d89593a6ec528c51897a6c8d46d3780a4e5296a62a3ef3)))
(b 172
(b 118
(k 0xf64dc3cb511d78a2a51c1c09d9fd2a3f8aa5e8e94655b6c50e2a968fa869728ea3317)
(b 134
(k 0x2851d1e49f0a0ce62a848fa97a54b7)
(k 0xe297a8d1545c524f145e1e9ca9aa3a0e8690f4e63a8ca129dad501097c763287897ce45cd051d283198683ac3d1726d1d4eca6825672469d682a4a3a9f8ab6d1f)))
(b 182
(b 165
(k 0x146b52949b2e412246a8c8935d54c514a4a9825f9724fc7cab0634f9364688d7994a5584a9ec8d5f972ad)
(k 0x12adb2e436e2b1916a4d94a3aa6a518b2d241ad6a4a95a52d044c53651ca62af32ac3055a6d93612aad09b5abccdb8b97211ab52b589174851e5192bcf3274a52e65301))
(b 122
(k 0x8e982f14249b8ad28c9b27ca583a560fa9526cad27c9d8bc050d)
(b 132
(k 0x294ad8ea0251c0cf11578f91d25a8cc05152bd3928d5a404a34fa4f07)
(k 0x2b42b60e46c05273c51f3cc9f094cbe029ba4e25b2746cad4dde68e94a7882355a7b4bcf31093aa7c3253e9494b194de0ea33150d))))))
(b 154
k0
(b 165
(b 182
(b 114
(k 0x2aaa19be2e6b10a1fcc148a5679ab49d0f2489daa31dc5902697522348f242a6c0bb39939da6ba86798da892ca238aa35ab20ce9b4ad1747e7209b60c95da95)
(b 132
(k 0xcc9549c8327ca33143491e558f64190a1fd394894649925475414b52aad17e4a834a7d4349e722a96e9b)
(k 0x5cce592ad274b70934a936172691fc135724aa4cbf50cf3177235125c87b1ad264f9bd5b17)))
(b 186
(k 0x1ea951014b58212b1d1398d91b017a95e11b1d2bc57a544697f017dab44e52aaa972137272e5f6b535cf3)
(b 178
(k 0xa327cab2aa7a846cb52a11aad55cecf315651892a54a37aa3aa5056c9eca49a62a3a3e49c6994a22146c52b495a9a5a1da9549cb74b63a15a69a0d1f27d56c1)
(k 0x60bec28ca5206808ba5bb04b193b1429606f3))))
(b 183
(b 132
(b 178
(k 0x56c3d013a51d28d2d4d40fa9b4292247946389771935c57d4674a028baa65691e9f15a9a96a8fa12ab)
(k 0x4042247d2364e818f2959f6c53a4b547d093bc296322797e5588f0851f57e8c91a4fab60217eb5464ab7da130f))
(k 0x15a4bcc58c9726ba4c21e7d49a0e6ba949f2c49d))
(b 186
(b 118
(k 0x8ea071950515435074b41f5014991a2e962fb3cc3ecb91fc953d96212a891ac932e49f3ccdef520612a6f7a95e8a91923602c1)
(k 0x6f2aa8ca5a7a8f54047f20cb58fe498fab9879aea51294061e26dea3ebccfb))
(k 0x3d428c957aa94d74649f04a51960c9e021ec12b4960c9df62340d671589265194a952dc857ab1443cfb4b5262b49f2552d12b19609af07))))))))⟩⟩⟩,
⟨⟨⟨(b 162
(b 166
(b 111
(b 102
(k 0x4242914fa0842cb53d84a2afb5241d45238bb41fed38484e85c3904993a4a4f72a2a7d)
(k 0x10922e149ca76a7c8d36c9d1f418c8565822f6f319f4c21f2635247d3b499415121f4ea9b1f696a4e3490aa799a0fa615262e414e5928473eced47c7d28e128b))
(b 112
(k 0x7dc6d1914493495091324e92631a9e0e69918c752da0a23a2447e822661292922f5)
(b 110
(k 0x3bad48b24c8526c912348103f3981dd32f93b4f709bb347f0959902893945f)
(b 122
(k 0x932648903c96c8e9d22c5f12a24c1761276a323488ba365b7c8fd1205d8ba5471204757a8fa9b)
(k 0x4252a8b1cc852443a8455da318fc9d3e48ca125d44a6c8a8d2318ea4e856473449fe4d8eb1549922af)))))
(b 111
(b 163
(k 0x3e5270cd7cbf4934250b3949a94143d277e91665a1653e2b03)
(b 172
(k 0x1033a49f41559475113f4e51ca39672b4a3aa092a889fb171274d8894f966499461268927c8b9ec6d4a8fef9)
(b 154
(k 0x4947c8fa1f49a3a91242bf47a9f2268d292a5409a3bc5e728f90a2ba469f)
(b 178
(k 0xfaf94250b28c8f0175f27f4d9963d9169288bde4a5455358491e9506f2262e849367c91e9f)
(k 0x2133123c849f293884a2ef93dcff4aa0a85c7ce503eb94ef4262e7e9f20512952a2ebe5114d52742d053a63ed3)))))
(b 121
(b 110
(k 0x1091fa8a7d9da7b3fcf90f94652a848e24cbd454e128c91f41d193edf289)
(k 0x32e2e7b47c8b0eaa32bc8f0fa769b69d0fb5a8fb36c7dad48f1dc754a8ba0f945a55969907b84a32319323a87b3e49d26463212769ee299965d1d5120d2f9215ea9b))
(b 171
(b 103
(k 0x5d4cc9345d3d0933fcda289127a9be60936136f53062f1f0848fd3622e6b1cd1b0e7095295e519ff0733426d2607b2f8d634a6d82265fefb)
(k 0xa4a94cb36cfb09f7d94a449da7f96a5f2bc1ce364d847cba893fd4ad31da8f98227df6839eaa3))
(b 161
(k 0x28c9f254b541ca51f4294da162fb41d2a7a98319)
(b 156
(k 0x26ca51fa5a95e829174e9321191352af51f54a42b6ca3)
(b 176
(k 0xed49a8cb123cfb1124c93a7d0fb849da8c90936ced24d4a4e895235467295e9b)
(k 0xbe8c9cd1f26912112fd69a94cb0d68ca3e9f24cfb11a1f51b4dc9ac1cfb27cf68485d255494549d2bc9f448232fd42596b160883ce452c65ea9b))))))))
(b 166
(b 122
(b 106
(k 0xe521c5f134fb12d050e586a4c4481752a3ebe4692350e3e53b171135787d8fc4d1a50d0fb468d29344bdc2e91a1f9194a50d1d48d348fadf)
(k 0x4a9264e9be829c42652f45d26d30ff4f93a37c1ac7e34a1c7d1cc6f448ee49a34a3))
(b 112
(k 0x82a84910a14dbe48d109a39ca9d03896d423593b0b08d1de4a26906df)
(b 102
(b 111
(k 0xb669a248d1177da06949da3191a7705c92e068b8494148b69a3e2d91a7d08492df62e5170ed153e9eaa49da710a6338c22d8e20b6f7414b94bcfa7699a9b)
(k 0x7d18c5b1ac3ea34911193587d7fa5e1dc5b1f46f8bb4c334f91f469448929b25cb9))
(b 142
(k 0x12e630958ba5297b4c86a6d0342c02f99a6cff244c63b92a859064eabc9f0f7389a63793e34c8d1f50e0fa854ea1618c424ae469f6ff1bc9d4589d3e446a124292f4b52912cd24ebdd36a1)
(b 97
(b 106
(k 0x90a5efb1a50510d21cd218c69235f69ba0af710d5091a7cb7c8290a7a9669d25282a6e8c8fa768afcdc913d5f6cd)
(k 0x573d4fb255426f99a5ca2c8319a3ecf745d193350f1ad493193a4385f46a7caf))
(k 0x42df68b99a20a8d284f52e4b337d3639906752749f))))))
(b 154
(b 171
(b 172
(k 0x8ca6d230d345d424fa1cb508ba55eab1232ff)
(k 0x4aac4a137c112a57a8ee7f87fa548d27c775accc47d2a0e6a12651f3f8c28283d8baa12548f8d2a52744da7c9944816e5687434af4651f04abd6968fac42056246a3e86a7d9717))
(k 0x10a7ac94e907b3a4f5509624e94a8cc5c5e65e58bec3ed2a7693e7ea3247cfd464465297ec0ce97abfc2524d4148d4648cad5497e810a9b285fb294e49547c6d11d4a9124e93242c65eadf))
(b 142
(b 159
(b 111
(k 0x10d12d8b8e21293490b0d4c5364a91e88bdc1f61a389daff21a3ea1689a0a879ded310b69a2e4a8e21474bdf2d31c5114fc49a23173da4e0c2f9174693dced42536fb)
(k 0x1a7177c9f6af07fbe5f639a1a04d3d9f2fb3b50d48ac4a307ca2eb17d87dabdee4990a4e9de9b))
(b 161
(k 0x9abfd2945511435014149f465133bd071422c49f305f25a84851a9f7b9fefb04abe4ff4d51958826df295235351ed420bef71c4954f93b17)
(k 0x24c24d5e519f70b26d1d43d071099a9424f9f2f72060ef0b1c5428096aff23e7fa164290e4e93e5796620aa12cd0d92812a4db04ff1edf2a1435112bdf67bbbd17)))
(b 122
(k 0x10f69be43fd62132f54dbec26df6849ca85a1aed226699fea0926058b962e8591a8fa55f6e927680a1e9390625e9b83946df)
(k 0x8bb7cb94246b3d50128cef1097b9d28b8d6519173dcf91fcd33b5095299a6fc1c389620e28f41cb120ced608714484d47cd32250752966ff)))))),
(b 193
(b 166
(k 0x465ca819c505117639fe9b1177d91e4f8de5195e73a0a8d3144261e5f91a63a324595e81c2c3fe16aa8235e285a3d464e8bb57893534513d5191428ca167fb958eeb)
(b 131
(k 0x39c0f6379fc82a355a0ff40cf7411c5555252d5093a40c40cf6c124c9d41d0551bc4d1)
(b 176
(k 0x4acd184b9d05028ceb1d5548b84847a84f52c58e689fa57a0aeb15646942518ab28c8d0a246a2e43982a126e92f1)
(b 111
(k 0x42ce707139cba9ea2ae516560a8eaaae272a2a82a728b9ea8ebac7d8ff2350543c7f9f685cac758de46c5e720f7171c47fa2e8d14692f1)
(k 0xdeeb2bc174de78ac4ad046e12c7415d6779e2879fe1d71b3d44e5ca63a1ee73fd1f4547abc4bb4162e9b)))))
(b 187
(b 162
(b 186
(k 0x4f5d28fa16b12bc828fabb0ad68a3a57b9c0ba919892624de64e8fa5d8f2c7)
(b 179
(k 0x1d4ad484b12ec7d0aa9f62a859628e95656c0c639760fac70fa8a8e2e71153eaed46f3)
(b 172
(k 0x4ca0721524e53ccbb27a132ad31caf4f5364985dabcfa34be44151b25d15265621269956ba4bf)
(k 0x42de6932fce92c446d364f8e248a7a799ce85a060f958a6d0a2bcd25f8f91642b5329b1c456afc6949d041329b8290a7a8d272851b9505798994ece53ccf5415d333))))
(b 159
(k 0x3ec71454c5244e939c3ccaf49a2e0ff43b1d3d455565a9d256b4c1ed5e8a87dabd097390a4fa6c0a3a1d8ef907ba38e24ca2e4e8bae97d9ae7fa1673a12b1)
(b 171
(k 0x1ec0b67d26d414ca76932746921487304b10594ca7a779e69d9fe5d9ea85982fb1a615b3d589ae7997717)
(k 0x40e2e4d9fa8eb9cf535d0509b7fa1662bcc09758c5e061632f0b173a3f174ec9d455f622e819ec571bc87147a09568ea5e81a2eb12760ae9))))
(b 199
(b 165
(b 179
(k 0x15651c0ceb39c0b546f320679916959ee4ac4d45cc70b4fe1d6c72a826df52d555a6a1)
(k 0x1157482a9d27bc5d154ad4215426a422a936758c73dd1f8ba843eeaa829ee73ba4bb390692c606156d37983ed332d10e79a2e7baac1fe2e75bd48910e60a5a7a9127bc0e926d))
(b 162
(b 179
(k 0x122b14d53d484691cc7d4540f6a3739364e90abf1ee5590a4793e82bcc2e29f7ba0ab2a72aa8f6505552ab152833d2258ea1)
(b 186
(k 0x2c499394e94f4c739c3a5628598ef511b748faac9e6a497f15)
(k 0xc734d1f3d47b2c4e72148a9e6819a27e9d3410691f6b29ca9268868c1cf5415d27e849a849f3f4e72157f3308a93ea140e0aa488aac499514c7285d2fb)))
(b 159
(k 0x7d50becb1594854f4e7454d10c79c8fa8a9ce68826a456317)
(b 168
(k 0x5d35cf34851d4544da2a83abaa7962174d18b8739fc9927cc5034bd5a2b17dba4853f41429d1fdce9795685a066296309)
(k 0x2068bc24819364ca929a9aef54851541406f50c24992fd0385936f300d2f558c5c9381845e7ab2c752f7da468393224c9f4548fac60ae9)))))
(b 171
(b 172
(b 132
(k 0x122b122c459364f8f6ef34ce5315073dc509ee2689763a4e8e8faeb)
(b 125
(k 0x8726cf7049bdc9950bacb1)
(b 118
(k 0x49dd69945c870934ca2e0f76f19d0ef111774ac4e5)
(k 0x43ac47b27451454eb1a2289561e28744926156f145ce926cf63ed1474a2a859ee2e83dcae62bac9b2347b4f81fbdd17049468fa871170d9ca7b63814a823d9b47d4b4111747707f3ba2532a1))))
(b 165
(b 132
(k 0x41e57033ad1d3bd2726cb143c3d946958fe5697e4c9364f82a8da991345d509631f)
(k 0x47cf64e9d658a5c41cb251a3e8926443896b4d1e35a2e1d69945d0b8fa8434d2343a2e49874d5d0334cef75962ad))
(b 186
(k 0x1ef1f39424c9f5095a699621d2b189bad0b4acd71361aceb26c9d24d8e8598af3)
(k 0x890e64d9d31f21677a067592625f034ecc143d0b8fd0463a3e3de26569a672962859ae2bebb42d2b27487555e709))))
(b 165
(b 131
(k 0x5544e44a2c91a368a135d2b274a226cb4518f649a168e93a2b50e0a2a115532475133ace74244d4acfb60d046091e7386a47d2123d425c96a75)
(k 0x208b24c9d32156414303559e6448a112455469fa269d3490509764241dd24889a11afb2b51f41c918bce41550373ac2a4a428f95a4386d234eb47cad3050345c2726b2b52b379ee7991e81b9d4309))
(b 179
(b 162
(b 111
(k 0x11f1547c26a2e25deebb30425a725182da3d177b95a5fb9c2b89a479260ba3e7d83ec5cfec7)
(k 0x58c8535244ad1f473039cea7d5195b0318eaf9564e93e1ce47a36a325bccb3a3e56a721d46f3453e4293abf))
(k 0x24e79c0cd34ac872fd1747cfd3ec1430b799363d93a55b94b135c11ae723d4290a0642c9d2ac5540cc50259f5ce8d79bdcd1))
(k 0x5fd05071d503050bee42f71dc4d087a0875a36fb39d518aa5ad11d6a497e7989a3e94168bf4285f6839e6748a13ccd18aa5ae5)))))))⟩,
⟨(b 112
(b 106
(b 174
(b 90
(k 0x10384b8497a4ee74fd214b4699cf370754fd2d90a9286a0afb088cb541277264f92d444dd4849d93a172b)
(k 0x858d2709f6a54148d0e7699f6468ea50cfb376169307d0787de0d3334ce78e9be0fb0d40c752cc9f3480d4ea6727caf4698c1cd2a4695e266fb4ad0b39cfa9d))
(b 180
(b 90
(k 0x3ec754c46134c1568288a624ab84959f72d1ce7da1b05)
(k 0x414510aa2892a3491a3a86b2d05b19d26469de408fe4183e99d4ae713f029be0da5e1e2f329c3f1847f2054a97105185025794e338d21c2ed415113e906bb))
(b 168
(k 0x52a5e94b85092349d09784a220aa991f48d1d61b2d14a25e812547d434ae498949ce574690d2ed3b05)
(k 0x4147d93a0ae73976a520553234699de7b1ce81a760b2f3c4079c252a3ea0697968a0a5a3abed033bd29869fa4dc9d2360adf))))
(b 90
(b 151
(k 0x10d91c0d13445530a3c35377d94b051473748d76846cfcdd7da0a53e070b)
(b 116
(k 0x7dc350347d134dd2b39c8d088b9e9a10d4a532551fca70b)
(b 131
(k 0x97a7523047e7e9594e8a12b2b40c8d73c2d3711334ca64345f4fcd373a4628e86cb49bc8e56ff)
(k 0x1234ad111377788273a56ff1ce95c2c2121d919e228f111d4e54c521435031cf0921b2d8581d61341544e540c70a5b11096c4d4e699f63ac844b5214c91a728ea25b11394759bcadfeb3))))
(b 114
(k 0xc607d84c2da66e87e972543e92a2f97647cfb43d2b48d2d0fd2edf39c0637fc44fa3a8fe41926bf077c3497968fe4360a7384b61a73bdd0b4be22d5)
(b 82
(k 0x1e697349665f8e654a7c1ccda9d18c0d54ba34812553e4ea169bb7c42cfb6a97e25c53434bb799ce0fabb2055293)
(k 0x1be83354a92547d42c6f1cc2a5ce368e69334c7f0be6f92e7f8e63193202b96a74571d5061376a9cce74fc859aa70a0a919fe73c0c29a1a859ce5dbcd265b)))))
(b 157
(b 106
(b 183
(k 0xf7096a14757f88ebfcf79fa92b31f4af07bd852e4a8ff3a8a273932548fb2b0af3dc7d4b92b4dd2d3dd0f7f83dbfcf71a5770307d24c7f4b5fe8584996c25e7ea89d4a53fd291f5ef0d)
(b 168
(k 0x10d42d1d20a8eb752d05f37663293fcbb)
(k 0x21294bb5354bd0315e8ec14fb43d0d084c752e87895b751d738611f6525da1a13f73afd5f0b2162a276afd491fd298ea5a87a1a10b1d4ad0b10d4ae3a754a612ff)))
(b 121
(k 0xa9c243dac26ea630b434959da2572d50439d2695a0f1d84bfcf70c24f9ee2f87b4a962439524e8ff274833e842b9c9f0b683a0c25b074adfe739ec6d4c8eb11)
(k 0x4fc1ca70833da0e53c0c6b2941f60a14b09859eef32e442932538f63e849c2c6127c1f53a6ebdd06a914a408ff2950527d062167b3fd071cc6b27ca53dd2abf)))
(b 152
(k 0x1b4bb39cff0d545ca92e5ce5d9e693035973112c47f4aca934cf373a94769aa04b829fe348be3eb9c874acd34a9f67b)
(b 102
(b 177
(b 106
(k 0x1f4e65793a468ce3ac34610fa1f48d2a92a3a95e08d3095475254af21b9c56dde1547d185ce277373fdf60c2149548d1d483a1a9b9f5a67b1498892a22f113ea62869cabb)
(k 0x155ced53cc7321cbf07b5487b3ed0b3ce0e69a0607d8890a57aa5ce1377d90c7b0b1548aae725daa83036c353a444d57392eb9))
(b 172
(b 106
(k 0x2767b17686a426ec2d3739c869e6308eaf711196a2a8ea92149848de1a57831ae33f47642ff)
(k 0x12d86bdc2bd7e3dcaf6aa061cef754932831ee9f86e819e643a54145527f93a259e65d91a818f67d097889ee217073de1a8e9aa445ce0ec831edfeb3))
(k 0x34ce7084b9c76798d6b32940f8fe8189e379a6831668b90e81ae50712d3b5fe5ca164253540d0d355ce798ed3bce5215769b)))
(b 172
(b 87
(b 106
(k 0x1098e9f616972bd454dce73751113531a0a9f9da4450590831c3e126ebfc86a22216973fce74dd05849baf7)
(k 0x14ef725caf07d539ec632cc505be37cd5375112cdee438f69f0d50a5117b8c2578faa5))
(k 0x54bdd0b2c425a4b9b92d2760edf40c255aa599527b0e741a947b890cb5fe0ff95cb5412bdba8e8f742c7b3fe0a9b))
(k 0x87b9c6b34ca512183a1a235aa529523542c52abf2943e90a46aa5ce832e417dee52a1621cdf294cd4b9fe4e881a650f3d91715d0b434d52a4ff475030952c8c238a75ce9b)))))),
(b 187
(b 162
(b 118
(k 0x669cc933a51717c648d274842926f937d353a5094c97f1508b2653622c791c4855f9220f26b1a5d2b122e4d9e63eaec3ce667284ca1edf06f87bcd1d45e12e7)
(b 102
(k 0x10af35297e5a896349924795e558e26d2c47c97e3e96a85a3e8b956589ec639369097e4299234a241cc7d2bca57983ea8d92e7)
(b 114
(k 0x4f4774cc853cc39e2e429f4ff085265f26f9d23a499224e78bc7c7392215516a64852c5be909e709)
(b 122
(k 0x531dc7b22d0f2369b23cf3236c71cc7d079a8e128bb9c47cfb17c731f83ec247b3a4f92d88b9cd9a99)
(k 0x1f67545cab1a48507fb7d224250545d7e74ac4cd084de5ce5d8677d95e21253264fb22c672bc7dbfd629b)))))
(b 166
(b 125
(k 0x412b55687)
(b 140
(k 0x3fc2bcd23e90e449925193693)
(k 0x1564294a4496a51c2cad17471093a09465a9be44893224fb3fdf215cc937c295265abe63e07d499126d3fe1666a6451d262ad096f82ba65fe2d49343ce92bcab8590f2bce92ae2ee7)))
(b 160
(k 0x10b52c0d1d0a562a0edf32426493568499f54a6395e55bfc2bca57f9d25596b17)
(b 161
(k 0x2654a9309383a1e3ecc7264f98bad41bf1587a2ead)
(k 0x3fdf285a3e52a641f68b2ad17568fb45d6a5794ab10b18b98e7e99a3da0e86a0a4dbbcbb1152d61e4da0652a0e1230b6281f526ad2ecaf12662c2cab31dfee5)))))
(b 181
(b 160
(k 0x6fd255d4e4525e6968ff6b983171177982872db2c3d1d7fc247fa2e0d6ad26cff3161e37cfd5a97f41)
(k 0xad0d28b95a7fac4a3214ef35ca541d1f42cc510b58a2ae931c8b831e2eb52b4c541d057c97621eb184b9428e1616a579fe85946936395a0ea8b5d99a5290af3))
(b 205
(b 171
(b 118
(k 0x3ac0225d968f34485aa12eb3ec759e6932145b17e3e992ac35cab879171bd0f265d6b104cd3313475d60cf55225394ad1d2143ed12992be2ef1)
(b 166
(k 0x8babc8f28c85075a2d424d9465ab1d3729449819e82932d473508be0aaa126c830e6a52d5370b5a9c7d1299)
(b 162
(k 0x4cd4a639632f4fd1511250a4d0f039b356a4b9629b84d57c992d54a558933c47b0e63b873225269923d431f)
(k 0x1558f946f12ad3735c3d8399ec5056f4b51750c7c9b7891e589ae729beb507b47c8f50956c5))))
(b 179
(b 162
(b 111
(k 0x116514b48f3c5552ecc70931cd325191e5d9ce638940a4ba2097e4899a0ee358a63d0a451498e2750671e8ba08b1ec7c35154ad1cd3289073638f69c9e2479764d)
(k 0x26526a3294ad0f65185d528ea58932df0994689a208ba0b3411766a3a88d1d45d90a6c2154a5889a910569ed4637851d04533345f08c7716c9b4c9164288b24cad13562bf))
(k 0x519cae71313ecbb2c49b8794a83b7d170a15a92249936a09ae56bc4147416fa2e979266399a22ca3315172940cd4252ad616f3))
(b 165
(k 0x48aba96cc51d3243ad1790a344d1035063a147072b4ab2865a7ed242865a5592622f1f0a12eab48324df611f509932d0e93265a919f6609564d0f48d24e0f39)
(k 0x1f6c7455071343ae0e85873c1d0b4999a28299454af2b446a2e3aac5f6e90759e7412aca139d1a16adf2627390a56962eb5f9cafd))))
(b 165
(b 179
(k 0x4b647072b5414144149b398baa09222685544a9922c6d4854113542eb1054c98ea089a42c0b542eb295462e9aef3)
(k 0x3a56a4d94a568759ccad82815ae98bbed0b14b2e51faa956419270726ce4528c12b4eb2bca31077da0ab56f926438a3414d73ac55656ab2bde6050a665b0740cad29e8185a9ee0eab506926d))
(b 177
(k 0x132e93950b315092ec09385a85325690a5d956f31e62fc47c933ba0ea1455324295a4d845d3c913a487a6d62eb)
(b 179
(k 0xb5045a84a585a2ef335cfd554cd09928dce5885fac682073976ca49cb53550815a9938cb473aaa8adc54d4d48a9334112843eca51b9d1514279b1c9aeb)
(k 0x11555bac45d8f0743ce73cd031e6e542c4c8fa2e956fd)))))))⟩⟩,
⟨⟨(b 103
(b 154
(b 167
(k 0x232fb45d2b48c1d61af744c8b8de4f8a61496a2165ef90f746a328ea26759514d555295194ecb57c85651b8d5447182c7caca9a269434662e5a89f4e49d2adee82a4701)
(k 0x1552ebe4555f2819db15266819be28f17295f20daa2be519829de7b05140dd60878aa32fb45df222af93ae0a77ab45a81d51ab51fc4d3edee91a32215153ec7bad5474650147df2545193e60b0d))
(b 162
(b 168
(k 0xcb9bc24f9197134148f09722d829b8be4d9268dbecf527a96a3a7485d26e0a3e5054d5eb1f)
(b 161
(k 0x1158988d91a5f2fcad584f544e3e85c14ef40d3d13d8ea0a4f55a8a91f4e5494f63628ac2fb)
(b 119
(k 0xcb23276bed1340c9b2940aac18fa5e36be4931441c6b28ca2b05)
(b 98
(k 0x34c82a8a8bbec9b1134d88acfcc5415f669b04f50c17d96a76a2e478b57ca1626c8f7a9273d56335d150292e89236d560b1f2328f82aa2eab47e12232691462a7a8df454fb40e0aad)
(k 0x1137a9d49723ca52b45aa168c8e27a9f289a061b51ec108f9c6127ca32a8c141c4774f8a64798a27b1b3d5050f70b40d964f4f9415193d48540d5a6f)))))
(b 142
(b 168
(k 0x216ed13d84a027682dc5cbe7c9371b11f404d68e9f23b66e0d2b53e68e26f093b4f98ba5c4dd0b76a027da3e4d947404f926cd647a0ac111d769f60d70b80a261750b1a535081a8be48d1be3ef5)
(k 0x2330b1bd1d35d093ec0e27545d053e63a49e02f50e246a0281ad2e9))
(k 0x19ae90df3bd563bd8249a2c7f1bc19b17749f27a9ae107153d5be2568323cdf405eeb508b3b47f24c6b05f1d62e35ba5f622c7f035a2c371a4758fbd447e029b8fe3d47f335191ea7545bedbec5))))
(b 118
(b 99
(k 0x3ece934c445565ebbc7d8f52ad054d5093be2e5eb7cd710e2528bbe50555a6a6bb6c4562e8fa6e92a22269ea81a122f4a09ae2ea4b1f4560aeb)
(b 95
(b 162
(k 0x3e5192fc5d1142ae128a9f282835c250569a2c4d0fb8ba0adb0135264bd35178485124e0abd)
(k 0xd7040cfe9135c8f295f2db3346b24cc12023098a949f26d880c64c536df65e9aedf34c6d89bbe5567a982ef))
(k 0x1b62024d4a48081fe96ab35db64592675a3ef92fcca0d76d8c274cf4659af29368f537cef20a3ed25105169c8ca26bac7a820e3afb4a5197ca0adb07f6d9ea829a66699677c04ba91)))
(b 106
(b 162
(b 131
(k 0x105309d23dc6c0e31f3aa5c38a3e309d2298812448d1c5eec1)
(b 110
(k 0x8d2147b1228990a46a2e7b9def5074ccd0242829234912047102939c7c473b5eec1)
(k 0xaf2142463e4291a6595e5e88fa44c13d485426325d08dc7caf5b85460a5d18430cf509454713d51a26ef7029459b63097b270c145c650a6b)))
(b 142
(k 0x819d27ab6cc134caf3b4216761a45921429174659a8ea57922af84697c852047513314b053ef7)
(k 0x1ad1b5eb7cd33b4c116af744d033bc05a9a51a43868f61c4245be4391a751843de2680855d0adf2a4ef8f9f66b7ab6c93)))
(b 100
(b 162
(b 117
(k 0x750ba3a8e69742c8502dbdcbe5a9d25790a0e71f17c655e9271b05d209b639889bdd058f926f50a68991a27a611cd0b6590ac1)
(k 0x57a4e429ac42522429eb1923ed70bd89a0a7b96e3da3649996699830b))
(k 0x1ee5eaac232e97d817d568f8e20e69d25e8e6b156b57ba0693b2cc515681a3e7d817e5246aad0d35c6d7c891a2282aac35cff0d2d44751343506808c62ad054357a658e2f51b5eedb))
(b 168
(k 0x9ba15ae38871204d66da74970d22d82fcad336da1611a5f9b821662f50e47508d60a16379f64d8b96a9f1172f8d6a39554a5225a9b64993a1f733204852452eab)
(k 0x1ae74a0276a06db3d497444c134d1b0f9559da8e9ea88bec489da4993b0b)))))),
(b 181
(b 160
(b 186
(k 0xfa5fab46b8f64fa163fcf7424e2a12ec13a9b7ba16f3)
(k 0x15ac11f4bf2849d093a8582688f64e96a6dc44f31360f6bf1f471569e64e96a10938b5cbf21529509825dbfc9c96a4897e3e9e64f9a30b16a5093e6d90a49815d3e46cccbf08db2c24934da16f7))
(b 125
(k 0xf74fb6c870f928d264d90e4fbbc25af94a50b4986351a064f824e523fdf2af4d90ef3)
(b 110
(k 0x48d0b3d4f926cd911a7c93a85bccd104d5082ba8475274871a4d13881ea1d3628d1af7)
(b 140
(k 0x9b5790e5c9b6d928cf50874e542368fa0c64dd05f2ef2522529b4247140dee51a824ea0a0f796c55292753d7ca16f3)
(k 0x9d3149b2f4db1f25a93a3897257946f715e1e68f12942bdc8b3e5173ecf51f5420e2ef3cd255196b0b)))))
(b 171
k0
(b 193
(b 165
(b 111
(b 99
(k 0x23ca31ec9f2721f92618c3f21c4d7db1c1ecf23f8aabd10b3890e7992618c870fc931ad1e1d8f661)
(k 0x4b6563ed8f45cbd4ac3a216eb988872f40f67f7d8e24fc5d1f2b49b392567f93e7988745cf31e8ad26d794ed1f2e8ff29))
(b 126
(k 0x24431ab2569269490e5253a3486f0fd2931d56859b49b4e4246524d93a5d08f5683be0b6142d033fd17076429489d154ab21c8f17647906928d)
(k 0xff4691663a6d291b4a30ab2b52226a924693703161ac8aa34ae22e92240e5210e94aaca3087638de51a3692f3)))
(b 166
(k 0x3ac8d5a4f51d7493f4bf040d42c77f845946bb0abac9422eb1d057593e59434942eb4c48d3148785c2481a16b3aaab08ca989366ca9329)
(b 160
(k 0x50a227fc5d093d4910ab424791754248c0cfd29284a16344285b64e9a23dbfd091bd0b28e22bf)
(b 162
(k 0x15e4f8ba84a6d0b085ce60aa4840d5682a16c784a84818ba0eaa308f3489a2e91a828aaab3d5764e9421497e8a14854984aac9b2758e0d250a3c9145c9d28e16bd)
(k 0x3ed053fd42c72f43463ea49fe1497faf49f2fc40ca147c2e227a82865290a7268b1c50c2c9f2fe0aef)))))
(b 165
(b 75
(k 0x40d29265390fb41cbe8b84b5ef174fd2140e2675a844251f26ceb89a1641af4286529693a629d6f3)
(k 0xf334aac40d222aa129c883cad171ecf31ae79af489831a3e56217135e86f215e64fc2442d1e3dce5424d06f40d5643848bacf7274694a4bb2d49f21c99798ab1d679a06a331c971fc9d2657a6d))
(b 166
(b 179
(k 0x31c96aca94a06629764fbdc1ad4281a5ab281e0e8562ac2c47a2a5193e29aa3175ce2caa14850b4f5415358eeb)
(k 0xeb42c1f666a9a8e97a17152ec9950445537292fd1710b3ea2a1432d26c9f5f98a5d90b26e5305))
(b 162
(b 131
(k 0x3ecbe9f28d1b44d174244fa264e93224c9f51c2c429f68b82eab4a327c8584932e7142429320bf33425174f89924d0951a2715)
(k 0x109085cde7202ecdd8ea13de124cc5c6d344525fa68a1285c0c3f51e05d84aad8e89932bd))
(k 0x8b97aa140c2926342d1e3153e5e93263845542d92662e81976f721628cfb1373ee221426b26e12f74bd7e4ec3dc2d2f819b27a8a1444f72fd030ab50a070942cf52462ee7)))))))⟩,
⟨(b 193
(b 177
(k 0x3cca11f49b1d7391e61bebb4689a42858b7da23ec7d19)
(b 167
(b 147
(k 0x23e773edbe81a2eb10b18b94a1178fc0d0f46c2953b42acb0d2d5bee7)
(k 0x4dc5c29317509e68cb1c8bc7c8c9392346d464b147e2eeb1ce0eb3554453d8e589ce7da765d9c8a8c754d1d5798c82eb1d1f22ee727c2687e4485abb1d51adf))
(b 173
(k 0x11b41464a487390e3aa3682428854753345632df0137151fd051a1cf3b475178cacaeb10d455bed1)
(k 0x1dea30e797873a36828ebec1396fd04f331d6a505ae22a8d1f4bf7dbfc9d857d62df40c9d2942d4e25290aff7390ed1))))
(b 181
(b 186
(b 147
(k 0xad3890a4f94ae725e7e9f2a3a324d9f67b8713ddce256f98aac4b9)
(k 0x12b7cac47c846a84f90697c91ab1275ea6b414234fb2fd626ba32829d45c95e5687cbd4f72757642a0a235193e4d72fcff415627f037dcf419c84daec857c97e89))
(b 172
(b 185
(k 0x13ed1234af82c4d35f2e5579d9e643a6ea3d05232c22324d2fc8d179a5a3275146823e9a2ff058c66965c8963d93a3e90eb0a4628be458a922b93a162ff4e52d468449629f7c98af7)
(k 0x46a32df04dcedbe43b4485165b0be45951a8e9f2f708d6fa323e85a3a82353f337b962bb162c70ea4ec752358946565475be4e817e759dd0549465fe1a32f4b539475eee7))
(b 95
(k 0x893d541052ccd625d8a544be50509b37c7327dce8a9f2568fe4e843a3e28ccce73dd62d1)
(b 200
(b 81
(k 0x23246bd41fe8d73858a35ee8c9e6b535c2c5ea1feb12949f3dc8f5a912f907f9be9b4f8be358ee3795e5690e3d91e137653f4f90434d8be47bdd62d1)
(k 0x1a24eca51d48d7ab7d230b13dabe52be4f30b59d8ea52962ff))
(k 0x162f910f73abe5d858d7d031d4f33bcf9414bb8fb7c87073ac56a52852d3b27abeb5344df8a976ff)))))
(b 187
(b 186
(b 160
(k 0x535565d1d5be9a8d626bd507344ff)
(k 0x26e3fbe4e914b2ea56f54d458a6675aecff1c40757fac5ea759d20b93d9fc9b40c44b4ceb7cb1d051f29b84fbe5ea82a8a7f8894c8e21f5761f3370aaa45f23a9bef52ed631f))
(b 172
(k 0x4ed3658a0af91f2132f9344eb58a465dccc81874c7541535be4e9a27fb9c535054ece9759fe414e74ec893fdbe5f9a2918eb2c44383ea6646afa76ad2763eaec21e461034b9dbfdf315)
(b 200
(k 0x2b5eb0343c99454f308540deaa0a0e07da8ced41474997ebad233441ed8e5885a21eb14388fac49b2250334d4a3d4894c976f9)
(k 0x3e4ff0b1829f27fc7c6fb9c6f858bfc997c97e748e273c54bb075a95ea8aa0aa0852c7c9921cbb7c9ce85))))
(b 177
(k 0x162f51f4852ecfb2723ac7d134b17d90aa09a315)
(b 167
(k 0x45c39d42266879327db7cf32aa38af24cc5eb26d1854d4fb6f92279869069135ce63a3f174ae725d15d1a4fb6f90e4793e959329a86f94a55b9c244ba4c8e234aa28fac62ed1)
(k 0x11d73962fb41d171078a89da83157dbac3dc132898a90aeb4bd1d47cb15fbf4d1)))))),
(b 156
(b 178
(b 122
(k 0x2241130996bc4b31f44d494e53e4d5)
(k 0x3c51aad2bc5f1c47d1dc42a6cd326480a9e4f8ee09aa52649f789a614af70fd69a3e96aa446a72f182a241a6f9448772b483465220ef234652d4b93e06b7ba251aab))
(b 190
(b 171
(k 0x48ab4a51f49b078c04835289a9b9a64f84caa4972822aa949b27e0a892cc11b1b4196652842cdc9122c6d2355aab141829e2368abd850f5048da8ea0a530584a32a3)
(k 0x6ac149b43ca335d15156419324b94a1b47b2ac8d25d464d90928ca53dd034a501083909369c91a2369251c3c564da4191b0544bc519))
(b 182
(k 0x830f134cf60fd169b8f14c8894b54aad2d456884b4c471fc5719c19e56f120cf744a6c9f0f67c895cec85b4cf956e1281a6e729ee01fbe51b376a83fa35e2a3)
(k 0x34e32fd13678906b540cf72acd70ee84acaaba764d9e296826e6f057ba32465253c606a3))))
(b 152
(b 168
(k 0x8d22f16a945c5f56c9946c4cd0b9593b4b4a9017ccf27468e23fb566e42ca955d371fe3ea3)
(b 165
(b 118
(k 0xfd1f2ae3d9164194a10aa595a4f0f4bcd3)
(b 112
(k 0x1ec099226231334e4e3d9b4216f54a51b93a34a5)
(k 0x8b8fc076a98ba3e25254c5d1f2bcd7132948f91f44cb52bc0d31b2ea962ed3044bb5298b844a751b1ed0b2662687844c5d290f52262ea946c2d51258a663e83)))
(b 167
(k 0x2360b1353cad4dd494ed1b2c412675519aa5993289c7c1224f8d64ea262613a85a5b1324c99295374196317)
(k 0x51b54295372a48369c5cb108d43d46419622a422552458ea4c96a832cc234f644a8e3e1331b1ec8d29493084d64939ea2a7ca8a94a24bb69c2cad))))
(b 151
k0
(b 148
(b 165
(k 0x8191aa32ac2965a8192182a5291c7c1129342d564c96a529371715641896ca4af26505235094493707)
(b 159
(k 0x4644661215a938ba5e4dc0c2cd26529363a96b07077559095190a2067b435371f42b62eed4950941507499770f)
(k 0x44c5c7726c9940ca944c1452ec7d1726512558a322646498935152946e3208993ad4932ac8f9b9762bc47926ab126a321249a8a892ee1f0b)))
(k 0x10fa4bc43f9ea76c1d3724d1f)))))⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker3 : ((((ClosedState 279 (0x50020800302000000000000000000000000000000, 0x40000000000000000000000000000000420ca000000000000000000000000000000000) ∧
ClosedState 279 (0x20800300000002000000000000000000000000, 0x40000000000000000000000000800800d24ca002000080000000000000000000000000)) ∧
(ClosedState 279 (0x22400308000000000000000000000000000000, 0x40000000000000000000000000000000408c8000010400000000000000000000000000) ∧
ClosedState 279 (0x22000308000000000000000000000000000000, 0x4000000000000000000000000000404444cc8004000000000000000000000000000000))) ∧
((ClosedState 279 (0x22800300000000000000000000000000000000, 0x40000000000000000000000000404004404cc040000000000000000000000000000000) ∧
ClosedState 279 (0x80000420800300000000000000000000000000000000, 0x40000000000000000000000000000800c24ca002000000000000000000000000000000)) ∧
(ClosedState 279 (0x22400308000400000000000000000000000000, 0x40000000000000000000000000010000408c8000000000000000000000000000000000) ∧
ClosedState 279 (0x80000020c00300000000000000000000000000000000, 0x40000000000000000000000000000800c20ca002000000000000000000000000000000)))) ∧
(((ClosedState 279 (0x80000020800300000000000000000000000000000000, 0x40000000000000000000000000000804d24ca002000000000000000000000000000000) ∧
ClosedState 279 (0x422000308000000000000000000000000000000, 0x4000000000000000000000000000000044cc8004000000000000000000000000000000)) ∧
(ClosedState 279 (0x8000422800300000000000000000000000000000000, 0x40000000000000000000000000004000400c8000000000000000000000000000000000) ∧
ClosedState 279 (0x20800302000000000000000000000000000000, 0x40000000000000000000000000800100421ca001004200000000000000000000000000))) ∧
((ClosedState 279 (0xa0800320000000000000000000000000000000, 0x40000000000000000000000000002500420ca002000000000000000000000000000000) ∧
ClosedState 279 (0x80000030800300000000000000000000000000000000, 0x40000000000000000000000000000804c24ca002000000000000000000000000000000)) ∧
(ClosedState 279 (0x40000080020c00300000000000000000000000000000000, 0x40000000000000000000000000002000c20ca002000000000000000000000000000000) ∧
(ClosedState 279 (0x22400308010000000000000000000000000000, 0x40000000000000000000000000000000408c8000000400000000000000000000000000) ∧
ClosedState 279 (0x10420800302000000000000000000000000000000, 0x40000000000000000000000000000400420ca004000000000000000000000000000000)))))) :=
⟨⟨⟨⟨(b 179
(b 105
(b 217
(b 75
(k 0x53478ee7522410a11448aead089b292e8ca7c448850a4350f45b3a9193f8ee9b011448e63e8feb5)
(b 131
(k 0x14144954350358f88e2d9da879e6750851dcea9f1f403d449d4552d8fe4b862b5)
(b 159
(k 0x24eb71fd15465350a3925265a9f449de68ca763fa6e4f8a10d62e142ed0766a75)
(k 0x7e752dc24d0a5b84a39896a4cb53e829a3c31aa4851dcb189e37a4ceaf33444796a49912378ee8b8fe5b90ad70353a8509a26d03a2c8a63ba6a752dc521a2449b52e9f))))
(b 187
(b 159
(k 0x12642d1cd1175150851d4922c84a189ea1ecd561)
(b 104
(k 0x629f2147d2dcbf13d68a8e8ea9a5d)
(b 148
(k 0x734d0eb3516c6d1da49a3e568db1d)
(k 0xbacf5493455d0b236cd424c734d13f45d419e89fc76bab0a2a96a920758ecfd579a9e60ff2f926568f63e9e63fd8c17472a0a6b471b4164714d8fa36b441ccba498fa2d8fe3698a56c76f63f))))
(b 211
(k 0x25439284bf1547d1b4b50951f4223697f2d39445d2a254da96bd4a097e88af62793ea1a5a7e9ae89)
(b 205
(b 147
(k 0x63c75b2a22a0ac29a8b53687427d125a95a478d4248ba2c83d8e63f368b51ccaa951262b4934fd6172a1642d7e2e9be7d)
(b 87
(k 0x79a6c8e3d9f604f1c91c594987423c7e498e62ca549f063548f63987b26c731f92a594c7474b635063548a63f8279cc278b21e8aa471bd15498ee7d)
(k 0x1d17479ac25f86d4ad047d06d0e8fa4a8ba88cb4a3a3696b1250a9a2fe228b82da568289)))
(k 0x81a2e938aaa0d351d0daa08a7e3d3744c9f5354112701a9f793aad3350ea5947d11fb28729b9da751569a8a9438e82503a0eb4d3e90af3474d1079bfeca9da82a6a3a950b28f8fabf969cb61)))))
(b 91
(b 102
(k 0x8f859e672a2aaaa5a6b8a64a8342105b278f2555197282d88e4f3d9241fc7a1618aa4a9eb94d7128a13c8a2710794b942b0912968a145473142892792a85)
(b 118
(k 0x68a5c8f0ae4491e519ec7f0f24a90a509125191e6f09a1f8f63894605d14cb51e63)
(k 0xba3981f89f3f3da5c7712c631fc9122e258a60a4511e4e69d21403f2794275478571cc4b1ed2e4888f51b140a67b3cd2e5191e4653a3a8c6b5)))
(b 147
(b 205
(b 103
(k 0x7356cd49b1dc5b24ce50e53d8de49847a7ceb3f06f1455a3ab7c1be3e3d837c6d5a3b8ff17)
(k 0x288e63b934551c40fc553d89b27cba890978b922588f65a8fe4e91e6d24cb702e91c354d91e5a8a69befb23d3e75))
(b 187
(k 0x29a951d4e50568fce59a83adee9a5d2241d63a7103a92f559d96e728ad9aa9b15)
(b 223
(k 0xf247d2b3f37c729c497)
(b 193
(k 0x7172a067525cdf2ac89035ae827e3f54cf23a89a81e3eca27c8f25ef25d4d41bf2da694340c8f2b6ca72a6a95)
(k 0x4fd1f49cad45d35112488923ade413fb29e5364b8da0754fc55123505d4896a174751c4794d8975951f4f93493)))))
(b 112
(b 85
(k 0x4b89a63154e504d799ae72a85192dc4993e4891e3f89f4fdda75)
(k 0x1a9424d1542aa2a2686a790794f8f65093a3f8926d1649111213c73479364888f5953d3ec49aca4fbb49205b3da24913b41f93e8f1a91f09f1aa24490a69307a548f23687e8f1fe2a75))
(b 140
(b 110
(k 0xfb11c1a4953a8ee3d9651d45d4483aa3c471ec4d2250a2912a558ee4486945cda18d174296e97)
(k 0x4ac5cb60d46d11ce67da5c1da9d23d123a89d1ec8f1d4334aad44a91204d31b2c7b4293a38814b64a11e4712d4950c64b8b6892e8938ba8503991d2747c7e792547f01d174ed1f8662396cea9b))
(b 168
(b 100
(k 0x13f49dca299d47f079c9c7e4bad46f10a5a89aacb274dd61354eaa49129f53c1cd2a27f1511c6f3a81a67e39d3c6f428e293)
(k 0xea9b2ac38a4c3a8fe498731fc53274f31bc394f342a4c9d8de9f23d5409b3ac9c4725d3e5a98a6588935471498fefb15549e7ea4a26aeaca8da2e9b84ba7c9b8e826eca5d24e6aed))
(b 84
(k 0x45d124aab49d23c9f1d4175124f9260e2938b88f24ceb6508f24c95b284d26aad2543542b9415a85a69424a8569749f24e76286972b4932149f8b81aa448523ceb1d)
(b 189
(k 0x7f24c9d08f3c85d4552a489363890a498fc2e8da4291e819be3f98cb709fad52a4f9be1ff431fc9fbb41f91d360fd3b3154f59d032169d825a6c7ea7cfd1e75)
(k 0x39415d36499e6d3165969e692a6b0b0f3b28e239a7457d5a8f93edf)))))))))
(b 187
(b 159
(b 91
(k 0x24d4510356974a29c451df681cf4a343c25d263d8e665a1e850aac0d0f06702b0883cccf345d0f2de8a40c25064f341cff42c85aea644f6062aaf392a9a9a887cd66715)
(b 102
(k 0x596892232a7a4928c731bc691847943c4a8eaaac540c2a33a9a2ae9c41348e2c8e6851a28a85ae8e83cfcff42d0f524f310fb5c5e8a0ead19a8768b23d9d471184452dc853ceaa99)
(k 0xea5d1c53d0759ea643a8e29e90a0ea43314cb2d4852b47f4c9463b0713a92a3cd325bd843a92a4283fc0ced5fd473450f4c94735)))
(b 104
(b 105
(k 0x45dea6d0c22ca14d1094b724caf103889f47da828ba6a5d)
(k 0x6d1f4c7344af254554f6a68c66496f1506898cda3e9266495e7107eb1e3e81a6a8a96e07ead45cb73e9aa579746c96e23edf40d171f4932dd3f8e83f4bb1f1f58e85))
(b 148
(k 0x6aa3c99054d353b265faad32c8790f264a09db617ea0e9aa229b21e23e79a651d43c58d328e90a9dcfdfa83a225ba2e93)
(b 60
(b 236
(b 102
(k 0x13d1e7509e38aaab19f4954548aabc850855b8fa38a7b1d0ff47a7a8a8e2d10448f47d4ed1d7e9da889a299)
(b 106
(k 0x24aff5843fcea3fac2993cca331c2b60e7fcd4d11274c95e63aaa68a767fa2a27efd1e4851fc73445073fec71f)
(k 0x47cfccb28cff3cc7d08eaa51e429563d92ac50738e9524495e5183ec74af3451e0f639aa532ad)))
(b 147
(k 0x3eddb2741c22a38bb52703)
(k 0x3b47d2b4f345c5d214535417ea2e79a3e88a6445e3ec74d423ef2569f69e8ba42881aa4ad444fa5789ac45334705d4d93a4a9263e8939e85d24c7d4284ce7efd505112dd331d)))
(b 102
(k 0xa323d1d249d4891467d0fa852bc09e193e82d8bc8f3a8b2428fe99)
(k 0x47cba4f92a751cca92c4a32741524b3a8da7da3c0ba9b3a9224aa2a7b11e3d9f431e3e478fa8503fa6d52428f68b96e88854b14fa2a66a99))))))
(b 163
(b 185
(b 186
(k 0x9b0939bd449f47d7949d334954d0bdcd71e9da4eaa95599a4b5904d4a9569393f49)
(b 201
(k 0x8f9d45d033135274f2ac34abeb98ea26af2b087f1e46d40c9b2545d1347d2671f331653aa16d5)
(k 0x155b8b5424e66a8a9aaa9cb030895f92a3e93230a3a68d241568f27e92a98fb3dc9f2645da6826ced7e8e9654ed255451d3aa1609393d3c40cf7c7a0e3deaaafccc12e9f7b95e85beeb33f)))
(b 193
(k 0xad4ac0ce542c9f3d4324214a9ca8ba163c88b9ec9f3ad448b9fe7289340e167a9c41376581ae272ab24f9fa40cfd3fef285856c0cff44d1742ea25d)
(k 0x4fd2729e09954bf50b24e3e6a9ee818995945d54636216995462f3543d130a7c9d8d1270b5254527ce245d3f4d4f70933bc2cff3eeca7e82c2755a66aa4854174ee7d89a9d5264fd05331d)))
(b 183
(b 211
(b 91
(k 0x13518424da2429e4890f6449464c93abf)
(k 0x4e90a4b9eeab22e9f23c99030a4dfa4fadce50f224c893947127c9aa64ca4795ed107b488e23f8d22a8da23e38934f71b51236c9f25d0a4e88f9ec30a14771b43ed3636a2532bf))
(k 0x3c9f4c736d172ace55e535093a19568b93e72a6ad111d49a2e4f8da44a5a55a6a22e7d27d0b43cfb68887ab4db47cd12dd173ed7f3d09f3a8c236842c7c9f28c7b2b50f4f57ed5))
(b 167
(k 0xa0c4c4289943c9f40e92b4cd45c50b2542d1d20e8ba3aaaa822169343d412a5172456d5546d9a8e222f5192b44fd08f859fa0e2f327ce53464abc932b7)
(b 173
(k 0x28f3d49446c999ea1687842b6ca32656e49a3b4109131a2a14142985327b84cbecdb23c4d1e4265f6933dd1f5b835d0a614f525454214023488a89264fb49)
(k 0x7f96f5528caf49d17175133ed1b5e424d1b839fe89a2e87b450b1b65b9f685aa212a7d93e6d40d0fa48b0d54bf564506aa9e92a56b442dec268a2e92824def593fd5340d17aa9f5cb15))))))),
(b 154
(b 193
(b 160
(b 156
(k 0x5042355a4d8fafb40c4b5f64894a35c652908d7d9315ca4f0d10f9c845d729b28ca550cab1a5a245e528cbd49da62a0ae25faca21e9b40e52fd)
(b 186
(k 0xa111150a1e68a327a8de528f5465d6ad27440da24ea1a09f49cf6d9345f67a831c647927dd69b)
(k 0x3ed033452f2a4bf042a32635fa529ca2a9f9fa2b49f2d50f4a5513f4d786bfc1757b8c8f255942eb)))
(b 125
(k 0xfb3ccff3443289a3fd293ccbd464eb2ea1a252ff45ceb468ea0df5c95447e2e6923f0d1d5a2f5020a8dbe4681351b475488fa8d7a8c87d89a8d3447b121a3a3e5d2e5194d83da6c7547c56a34fb05)
(b 140
(k 0x4e542f5046bd536819f7053f4f31297e9e6868fa52a0a8c8fd4a4f341546df09b4694245e727a83e974a38cbacff)
(b 110
(b 195
(k 0x91c34fd43d0747d170698b97a0d30f47cff465bef501a5370f415be919fef3)
(k 0xd17abbd05434f32fc2830d4e5eadf10d1391a4a16c98a46ac2fb47d076f88d26d197fa221a2df2f4f328539465d715))
(k 0x505fa2b30336642eb2fd0d4a511)))))
(b 187
(b 112
(k 0xe73ccf91cc911f4a509fa08e23d976bd07d6391e4f9ce3d93a13673a7d3d4b5036f976fb04a61a756fa0a4c9f25d832a7d0511f4f976750ea5fa65d6a9)
(b 106
(b 166
(k 0x15f27dd7154a53345c5497e3ea643adf68bb1c274f52e9174ccaf3edf232aec1f5d65e94a5c93a85)
(b 184
(k 0x1eb1739c549f28b83fcfaa945d3343d611fbac7ca7494a8299af487)
(k 0xd2750fb349f25d264bf0df4fa1494a2e68a2245dfe47dd68286cc3511414eb7d9c48b8692a4fb6f93a5e90a17a5d215f25fa0c7d)))
(k 0x549ecdf1521e6632a4874f97a3e839a423ebac714c94b1507f5e8fa7983cd32a93ed17758e2bb0eb1f94a6f8fae713e529be22e52952f939cdf2766e02fd3f157db65053884cdbe38a7de6b9)))
(b 181
(b 125
(k 0x9c9144d0fb3fd368ba828d1b41e6a9829467b9ae8b9ff290f74f899bdcfb5c9fe8b9ae5eb44429463f9524793a4f91a11726a7c4b5527aa2ef328d36f9)
(b 110
(b 195
(k 0x12d7c9e67b8ee6b9a333026a6e1e8891b1728c3dda246a0a5097ea90df779e64e8577b9b25e9f285)
(b 171
(k 0x6a06326a6d0a5291a51c7c1472d3187d97c3d1ee8b8c64d28d3715)
(k 0x3fd110d97da2ebf1b43dd1f34a7a3fd413dd178aa3505214505be3ed173fcf7739461b2a0cec9d3f44cd46f741d1747d233fe2ad1)))
(k 0x1364ea46f92f4a3079bed3654bdc283297e9ee5183dd7e9b444b97d9ea8b9ae1fea93dc8545c9d295a2e704a4d2df414fb4d887529fe4e946c7)))
(b 177
(k 0x54bdcf3272c707d54a2f1f1a23e97ab5a9ea089a429428b8da79c540f350a169e2aa0729)
(b 183
(k 0x117026c55eebf1b47d215030d181a567b9173f451bdd073ed7ee7)
(b 173
(k 0x6c9ee22aa375d6439e067b84d9331546d1f75afc87a3e5fa0729)
(k 0x11713b28ceb5f942959e68b90efb1ce13f4fafc7d285f642a2ef74a4137172e9b223e6dacb12a085c975173dd131b4d99485db0a489749f265291a5a2f5)))))))
(b 160
(b 118
(b 181
(b 186
(k 0x4536a124251a94c3c8cabcbf0857d9e65d91a7d1417a97693a329497e8a84c5be9f464932fce2d1)
(b 174
(k 0x4246d464bf09b29234389fa8c9762894a79abc1e6925fa32899e67d049d2719a18c63d831a6c7b234c94f87d8669b15c8d1527b5f94ad1)
(k 0x5fc3d3b09cb060f113448c992304f56897e94cbcf308d4e65e8c9e60b996a330f2d6821fb0f949a2df)))
(b 187
(b 186
(k 0xadb1e84b44993d4af1730f1b2f30489861e444fa1ded96895e6b0d16c8fa499327595e970f62295e5d9323e848b655d4947d324bb39)
(b 141
(k 0x7b7fa7252c445d0ba7ebad41)
(k 0x83afc0636c8fcc168a527993295bfca540c28c7d3447e4b8de5350f2a5e681932eb0692e8e226ca5174d69484298ca51f52e4c88fc3d2d4ed0710a8f9fe21e851c4f328e124cbac7edf)))
(b 193
(b 186
(k 0x3ecf51821fa863c5e63d9391a5725fc3c0baa13cc8d2fe1e6f07b8891a2e9d67d01f4bf7db64eb8a9de8382a8d29b7a99255b44af)
(b 162
(k 0x10f0d150e12df3ec9126cf5444fd1f4a907d46a13031463e94a6c95ef3)
(k 0x819270f3453b1038885d4ad03789fa68b04f3078c1d469c949365092fd29879a2df222222bf424a54a539878fd579271117d982bf544d73ccfd3e8df0a4a6cc66fa5260afcc935cab295a2ff)))
(b 186
(k 0x1392922e4bf56df7114a513292388de4ca2681c24849567dbc44a61ea4932368a6974ab68bd40de4cb7e12949b28a9e2f3)
(b 162
(k 0x87a7cfd3247d54ca907da4c0d13344525117d97143c8551c5d7ea0e8997143c899bd3b226d10631a8de1f942284e2b8a8e12bf14d5061e78896d355528d5351e12f3)
(k 0x20ebf1f4c9345291828194a97a56f1364f30f5798f14b60e29efd3ecf5879a2df))))))
(b 112
(b 181
(k 0x3ab7e12b50f74da1652b1452a52979654a5be08d7d9269f7b8152751ece246a7cb52961707084a6dbe49976528b529616f3)
(b 187
(k 0x85c0c9b2fc47de63e94adf3441f50b629e6c91498495281827c6a7529522498756483893efb2a47b26427b1f0b341534eb095f831c24bf2647709956612f3324a911e7997664a4cfaeb)
(b 199
(b 131
(k 0x79c3d07444265fa4f816d36fb888631ec3526c7327c18d42711f40fd3f3cc732aa6612eb)
(k 0x1e2c916a858f66294b094a49aa13443ac93244a579831a7c5aa1255245be889b475a2a7ba161444517cd9849a2132c54aca9326227d))
(k 0x1e2df27c505077da3eb544493324a3926838de319b24d94ac50a578a16478faf30c946ab21f679bc4f540ca1a49a28887524479a85712ee1214d7997709444faeb))))
(b 166
(k 0xde94886a949b8ba170f1652e298a530d4561e8fa6e55bdcf1)
(b 122
(k 0x275eebf03f9ed8e06338a84bf1430d4f5ee8c8fb1713e3c61e8ca1a838fadf)
(k 0x3ecd142c9337c0c97a95cd126e62f7022d262e929566ba1a3ea3221a851f519424df68878c940fb1953e2278c0ca49fa84a323eb7c5252526a22326323ea13170da45cd13dd0a508fa94c361ea5)))))
(b 124
(b 166
(b 140
(k 0x878e22b8693dcc69f1bc832d48728c50a12268e22130b3e5193de3e3e88b28ca181850b348b2d51764a4c08549be52986894bd5193e47d24d9a9b)
(b 110
(k 0x23edf0cd84a3e6c9e28294a7c88b9e294b350f4da160d2848c64e9e2df24c434da989ea8cb35928b04a536751b4c96fa8c2e3098a9e2949364240d329319926d2fe1af7)
(b 125
(k 0x7b8f93e946778ea8ba4cdf06718cdf11c5f4e946549262e8fa8b069999f21f30d8fa168c86d4a4d71336b9f4a364a06a51312e8fa7c9469b)
(k 0x20ac93350d08b4e86324d1f1f47ba6cf96696a85a3c5287a4591e10af71561208b35e13312e9f2f1))))
(k 0x3dc14978b1e2e5f9f264ad4ad0f68b92e8f9e25a9068580aef71ee0e458c6710ea68a2e7b9169b4fb7cef))
(b 165
(b 171
k0
(b 199
(k 0x35d0540d4925a818911a5d638875c0e92949b422eeb50a5a08f75af52b21ca5264da0df75a2cb535c29b1b22cdf759568baf4bb09)
(k 0x1851b612143d175691944d10f6291b43d9246a072910a0de34a2d2b1be47af4da5088f0fc7143d1727d1b49)))
(b 125
(b 171
(k 0x35d0f3ecc93bd1722ca3054bad2da39465ea3687a2e77c652b)
(b 187
(k 0x105031c3652aca0a3eb349b11e2e9f6eb)
(k 0x1be5d2352d11ab4a521be3ed64cd4a663054f4eb192928fa4b47d43ca322c3ea2eb2a1e94cc5496f8691747d29463235d709052a2edf4148a22f4943d09469051be77af54745c8b28e530d)))
(b 110
(k 0x7da2c7e8794631bac15e5228a1e518c64a4f94cb7c868694a4c94353d459094653246b3487)
(k 0xd71362890ea690f22e5282b3426371849714c6928282147f4d8c9f2eb1fa82a2a1d67d0eb96a2e5e8fb1f51d298482a642eb1f52d10964a0aac99a4d9523344515cfaa0842a95f31f4a63299)))))))⟩,
⟨(b 108
(b 183
(b 91
(b 157
(k 0x12bfcfd1ece342ce71b5071473fe5a8dc34d74248d9ae8ea4697a1684a7293a0e6dbe450d3342c858f72b435fe839cecf)
(b 177
(k 0x434fd394ff4acd536c13730cb5aa1273720c7f2559ef735c4dcbe8990644c838b92a10995a3697d244262f374cd9ee7)
(b 187
(k 0x3b4ff3950d33d0b1fee7)
(b 197
(k 0x1473952b44d0735cdb06d6d91b0e43519c5323daa7f8a3ced074dc8f0961a1f76f42c950cf2b08e41a773741d9ef7)
(k 0x242729c6739ee19ee3394db9f8ff3dcf96b87cbfcf73f50b33ce32a2e7b4a3661)))))
(b 121
(k 0x10b14cc2128d422ce21c84a319947f1b6208d24c8e20daf145a3409465124fe4f8e6468d2950128cacf39de2a08253dd416d9c639cf7309ca79)
(b 103
(k 0x2f9e4bf124691ccf9384871b6144691265a16279829c20d6f739cf1384e2cf)
(k 0xca239e4691846d14c6b0fb6a9c43dc8d6a84a57932429c28f11a368d24284c8d57e0f27122c3546daa23479020abcda1e46122c313286a7108ba3a0a308c6184f28da159e83))))
(b 120
(b 121
(k 0x18642728da8333c6b1ecdb3dc691c48ca349307bb94c26d9e41eecf359264193e95)
(k 0x653dc83079185060968f2363595e833fce6f3079984da3d9b6498fe328614dd0d36d1a3491b4ab54194634c8738bf053c4f936d0b3fd2acf))
(b 99
(b 151
(k 0x42c06babbdccf19e0a78cccdb22c78a1aef028e5f33cd62590645c15ee77a828c9da79c6c216cf79a1a06a711b4b094e61114388f30d7ba327781ca2c45185e32d)
(k 0x1de9c8da30be4fd4352d0d2678be4397e853b40be6123d0d5f9067e9daaf0be7383e92467678ff414db7c9da95))
(b 92
(b 91
(k 0x76bfcf73e49548446d19484617fa0ae51377b9da7d8e122d2121cb57fa2e7186b395ce256ff3dce30e584b9d9f3b0cf8c84de1a41a1689a36d57ba2e25684a0acf45cfb72a432d)
(b 121
(k 0x36be41ed4e38b952d08b8c94e651ee3787a248ca2e8f295)
(k 0x2152d679f26a92c07330b54da428ca04a79214871947367a9c4dc876a8e612d789644925a7b85a515f885bc4e53fcfb3e4e139cc767a5469)))
(b 85
(b 197
(b 151
(k 0x51e0ae32bc0c28b85bbc4a4fa2f842cfb0567a36f310b678da4abc41f4f2789ca9ca1a12b05578829f4daf7)
(k 0x434fa4abcd1919539504af4a4b3022acdde0fa39194af036cbcfa42c14617992a6d833de69978c840da6b0da613e92a3490e0d2f7414ff10d7ba127fa3270a0a7d678f6e5))
(k 0x85394255f67f9ee1f4ff22cf7729e2cf045a727946dcaa0a12b30ed3e83ec150d464ed3c9e2d5))
(k 0xe30fa86a568b97e5999efb214e14244166e728d64159e8dbcc22d1942a82578651b5052147d4250d3be4219e99043678c27d23dcaff))))))
(b 110
(b 120
(k 0x4358ef340c1b6fb31e1a3d982872067db5445dee3d9e695034bed0639d0d395324987bb9d2ab3)
(b 99
(k 0xdf090be12a7b3ddf27324cc11068694e1a8ca799f242a1c0ea329bd1e669163d982444c14aafc0f46d378c245a1a1694b61a8f4dca725505185ee25a4a916f73bd82d5)
(b 85
(k 0x4b43c91e3a90a872541e29560a5273a1a8488507588a55eebf07b7299a11d7da54cd45d05609b679888a5a5da549321d451b52920a3aa5b0d7bb543bce586a12889ce7883aca46d4e4d5395eeb3)
(b 103
k0
(b 176
(k 0x45bdc99444731a41ef0d6a9f2539e482a223dc8b2ed9a75084c84da7ca143d9824ca5e499161172b66859c450d304bb4a44590647a2e5992634b55ee47)
(k 0x813dc73264851b641932bf1f215c797b99ab3))))))
(b 105
(b 121
(b 183
(b 98
(k 0x42cf718569504e54640d465308f717c531ec9541c1f8fe85bfcaae1)
(k 0x1f6db38ce73dcf1020caaff709ca789c75107ba0db6859f671926728e5384f678cfc20ce1a389a6d8c60e695b3c6d305e298cb4384ff418c67d9f2739cb1b))
(b 159
(k 0x909847b91b7c9e28c9fc799fe7c87316e36b1)
(b 171
(k 0x988c6818fa4991a3d914484255887a458da651fc708e645a542f8f6469823f9ae85)
(k 0x28ef33fe5b21058bce42fd35cdb39ce107b429de819f673c642570b1ed173ecff4bd29305699082350aff1963226bc4f7))))
(b 131
(k 0x4448f06d318f68891a222f71ece2af0d485154839ce819f67c8631fdfe0872ac45033cc2b11c8d1fe1666982830f91c56a819ce7f9261da7b38ccf3dcf93f98246a54b9)
(b 146
(b 171
(k 0x12aff1f50b47c17c7f7fa162b82ad0503439eea705b4a9e26d8ca798eeb1)
(b 159
(k 0x3fa1aff4150b3c454d0b7f9ef11078a0a553f94e398be388eeb1)
(k 0x86962f33f42c52a538858f6a74be5ab4bc419d0e3d87f9fc7924c651c45f1fe7b2a8de458e621a5f0b4859f6579ce7b9552141885b84fa3b97311)))
(b 91
(k 0x1e6072110f111fc3fcf931b9495079c16421c2f94447b3cd6a4995485)
(b 96
(k 0x2930581c85412153146511394c106d2c43d184ca3f83d4a8414be269c2a72d4613040cf0f7fa54aa42be40f4fe1a8392c4ca468e21e67ca9d111c4e5384b92a90b0d)
(k 0x2068f2348da1a85847bfc6d4347790ac4950250c21287097caa831b56202abdcc28b23c7f03f8ee2e2d9c2b15387b4a8eef9))))))
(b 115
(b 98
(b 176
(k 0x3cd1e3d87b4a5da97b34c736cf11f292a32789e69589b9edda70c2ca8a627692a1f2828ff5b0ae2fc7d2f0da23c2c8f6abdc3d83ebb4f9047778be7ba8a164783a9de7b3cc610e4cd3e4db3b642ff)
(b 99
(k 0x1e2b31ee7f8be76a5285bcc17d0e3c90a8c8f65da0a4a8c2f90ed669e2414cf435eed5)
(b 92
(k 0x153259f2f73fc18cca858eab30d517cbb7b8f616665254557fa1c2a9ca10b43966e5254757f9aa1ca79184f91d5eecf)
(k 0xcf789ec573e430bfd050ff7c8f6679e2870fb3bccd438729e4b3184851662f9c243c7dfe63))))
(b 99
(k 0x1053c41cd0e419ce228fe3d8799ceb3378413ec242c5e630bb4544e60b1399063fd04aa5d8c221c614287b1cc874abe42c43990686bdc872f9b61848321d9e10479184f6d5)
(b 100
(k 0x3ddaa7f21c12d0d3e4e60e6f76aac4db06d21472318fe1ee5f1f4b6354f921c5142ce60e6db1f4f703)
(k 0xe7031ec10b6796687299fc6f10e35906289023c9b66a8de14c4b09594e1e37acc5f21cf6b1))))
(b 103
(b 120
(b 146
(b 92
(k 0x16a550f9859fe5309cc15ce05585cade27c9bc2172b789f2c70a6468d6829f2f7)
(k 0x79b1c5b3c4e7384395fe82abc2d58e7b8de870558591a2b88a7c8b657a4c42d5e6d9c64b51b4ace772895a42793fc4b58e6d954d578889b6cff31df27b))
(k 0x25a0c55024b6cf63596a819e6872bc45db68da2671a16818f9144c11ac19d065f1a4877b9e6d503dbedb67ba6e1b6f9484e57f86f39c531ecff31cfe07b92d82833fc43db67f9c6739ca7b24cf2b3))
(k 0x72bfd0b1a4f71bd9f110e176a0abf484f335424ced248d28d0f7459fe828e65a87fad4ed394f6668ae711fe2227f9457e828e6908f76a9ca7f))
(k 0xbf20c88b3c653cc7321481a5e2b82ac75110ab0b394da7391a1e705444e7384e567842dda82a22709ca5522cf640d0b4750d4851538481a43053dc415ce70c45767d)))))),
(b 174
(b 106
(b 132
(b 98
(b 164
(k 0x8fc5d19125a3a3a8fa5e66a16a09ba755250d3e43866a3e85259a16435f28523a7ca5425edfa3a1a4e9f2588f943616e500ba4b730bc5f9ba1a8c8c1b75f68381de17631a4755063f21)
(b 156
(k 0x13ee597884851d50547d29375190858ca4203fa3a5e5327d1972861465093751fa09a4282fb849fa82a528ca343288fa36e14a9ca18d0af9)
(k 0x242218ca3abec81a423292a242819f4eaed0aa408ea1f2818e50a8392ae1)))
(b 91
(b 160
(k 0x3945544440e2270a0a76aec4e8d25d8129a44942d0a468ab09)
(b 164
(k 0x50e3a66a6e531ca90a6e5dd1cf91ca90c2c485da7c97642a5b1f)
(k 0x2431b40d094fc73254446067ca3a28ecd90a1246d0911987aab2185b4c51e22a88d27c83ac253f1844343485669eee1147348f94850985b94909ca04ae5484d24688fc6c637ca0adf)))
(b 105
(b 71
(k 0x7149866468f942d2141984859f230a0a12ae1669fc12b6ec2dc2385be7891a24261385de7ba0a04e95b85054859a73)
(k 0x1c4622c9c22893e4084a951840613b8fc81434866508c8c5de709be889ce7c834cfe590a4df2061285))
(b 112
(k 0xe6950d2888c290905384e72aa04830638d8e62128d4f8a63b4aa75)
(b 168
(k 0x88a04731fc69111424a6951116e9ca4b6128511d768aa34a5a23ae784a1a07f3f434534ad2939e2275)
(b 77
(k 0x2ad052109fbb4ef39d666e9d43527e779ba73a143e5217d9be42cdf69872d051173c3c1c2bf409be7ca42242dd4445b27cf139d0a1a52d15471729db2b)
(k 0x851193e50aef424813c4ed01a65a85729dad3034c250a3fb9c7083fb34731c48139d054a873a32d3445213e4f13747c8aaef4281ce59699db0910c3b59a55374eb1d)))))))
(b 112
(b 156
(b 87
(k 0x1ac15ba86d05291a41f91633a1696c6425417979ce3fa3e298ce12a8cd0551584d2155a08ce1709)
(k 0x2368491a6e94e828e24164296aa2550718c8d24350546abc128e2348aa05592b85092ec3546d054650210d470fc96c2d0539cfae512d84a367c8f94252d46d1f7081551b094860a95))
(b 160
(b 87
(k 0xdced0f75141503119869da2acfcdd12e6987e7d81f9ecfe5761709)
(k 0x17e67205092ec5d94e4c8fae54fc1ee7e0e31986a5681976af038c25c22c8ce093111660a34a5488aaa27e7b434ef4ae8207da8c45414a4dd424bf1a5c24bc81a1e9fa567b4760a55))
(b 90
(b 71
(k 0x2436f2fce53bc8da6a729ba7cbed0d3c4485de78c14075ca6e9df2d11b39a5e9da96a397e3a9de2233d4252951e1e3b529445095064ee1)
(k 0x2de7d48433a5a3f87a39a125db9420a594b9de25a51124ce95067709da848626e8e675))
(k 0xaa61408ea5324c7c9263b91a3a8fc3e9267c8d2468ea67093a3a7e3386e8d9bb0b))))
(b 102
(b 148
(b 182
(k 0x1f33f19c40e224aa124250a57b8410c6606142cb4f60874785a12e507d1450b9fbb4218ceb1a2219e12e7)
(k 0x851847b4b4fb4148d2541c35121a7e9680fc86611fce7a39f40a2e53765a0a285849f2206e111128cb5173e4aa99046c65de769ba739c21df19394dd96a06af))
(k 0x2167e3f39470a7e5520a88a828e8af8ca12154ef87c5c1fd193e8554c9ca1f53f5786187c0c999f6a0a123a927505514a50970a1e038aee3a850e19fabe330d))
(b 92
(b 157
(b 144
(k 0x25a533dc711a4814247502521a127d1094284a2828197d2d2a8869912d86a92819ba76abc4de1293a968da068b)
(k 0x166a590b51c6634a1c43d2a428969545f19d32328ea7b09d93a661f6128797681b9c8b04b64a2186a1e82a3642d2d5449d8ca522828b14d0f266120a74722c990fa4a90a4cc6df2df))
(b 177
(k 0xa49a6dd4641854e6693a4a8aa3eb7cf1084a64f6308991c4614e8fae7)
(k 0xa39ca875bc5323d0b3c4dd0dd339195047584976e722c22e827c84b64a7cb944a9663aa4b09a3830c85412bc756eb7c22e127c83e95f1b22d0912733a3645c85da15f1522cf9485092cdbacd)))
(b 87
(b 172
(b 191
(k 0x619ec3c4f63a9fa2295a3ecd116dd15e69a3aef25a6ea1287b7cf1)
(k 0x66a828ebb4df435695844967e599be458df96a371925a9fa366e98f3b4e14359a43dcf111ee6685068e34a2c7d42dbe8e9a709))
(b 144
(k 0x12b0bcf71f441e3a5790c8b05388a324fa1245881d2cb337c8737)
(k 0x2129b9ec3e95e430b0cfe330f07b958298bc7d14b5fa0685a36438e8433b4dd40d115787b464bf3b5294250d87b4c8b3dc46e1687ae2a88fa2828b84a0adf)))
(b 95
(k 0x21f49474335668797e73c64fb03dc3da67d9cf1112b8d88dbed37669768791b43da6f9)
(k 0x4cbe4a706994c86334f99ba5673976256f9a09f6879941959a0f6bb3e8d27d932389ee739671123287a22739955451b92a0a96b942fda6739063b99a3d932af)))))))
(b 114
(b 112
(k 0x1f4ef0921c29542ce6d33745f0709c69e2547f739da8f9de6eafc1a4aa3e8ea5794e0f27f0e53f9a4f90af1d6831f37423235389bb0b4581a9f4793753a0d53b1dd2147cf910934a427cb4d2adf)
(k 0x116439fc751ccd706fbec7734cea34d262fa5424df21413851675085bed16429fcd33e5be83))
(b 112
(k 0x18e9f3735cc703dc8532499ee779ae45accc108d3a92a14e8d20ce518c819385398c8147c8d25516df)
(b 121
(k 0x90ac5dac73dcef37c1ddbe739ca8891e4ab84879de4ea4c7d8e28f962d7)
(k 0x226839f63ba1ca735c9508f7b9c209bb75ee45a3c832645f3bd0760926bf1c21093a91afb384d739c774a8458c2fb41c1a5ce459f283b0506df)))))
(b 178
(b 110
(b 152
(k 0x12d0956f9f247a34b94840bef76a90e54c44b3)
(b 132
(b 106
(k 0x6110a408c21ca4a884d28b1c47521e4cb9cf13b478a0a72a3aef042b84612b9324151a96842b84d2424eaf7)
(k 0x8d2fb541847154a06639031a48d6f88e5fa0cef0576fa0a3481d61241b7ce73b51a8888e95))
(k 0x4bce19f95287a0af7085549ba6a92a8791a81a4c84a5e2130d514e74e471465294b5c25d9ba82b7cc7)))
(b 152
(k 0x111)
(b 157
(k 0x1f52a30be4ef42d112bc11b72c35366ea1288b9c1850f1d536458f94a95edf)
(k 0x10669be4057388c28343d36e73c410d36698c27b9be1aa6fa6e3e97a7e45a1e63becef1172e4d50af8c8ea429f69b43dce7c92a93))))
(b 160
(b 106
(k 0x10a9315c61154859de3e83ec6d7ea310b84a3276a2233a2e6a9d48d902308308cd0a538d22231b10c67424ea0ea434744b04c931a4fa7f)
(k 0xa31b92b1145c2c52a3b8fa3893e429063fafc28e12588fedf))
(b 156
(k 0x973f976fb09ba5dc21c2611f27d20c713fa6cd72e447df278877a6c388aa29a2c758684dbbcf95d834829be4f129c752aa331f1aa3a9fc7d075198d23187e29a6d2ea3)
(k 0x8741a4c3e57207f9592a7b2ed4643b5c9b)))))⟩⟩,
⟨⟨(b 122
(b 156
(b 182
(b 106
(k 0x112f14a51903f4c9120e71f8cc573ac2420dceb71f48ca125b8fa213415954905d44ca441adc7d7e8958ba95789a42dcfb2b5323490207efb21cd518d091f512f9)
(b 148
(k 0x504f922c20cad848299ec6728c6b1fc837d9ce39a54b71067e912809ce56966398fa99)
(b 120
(k 0x1ec3ecf6e73e53729a542993e4c84d264f12949f1cdce83)
(b 92
(k 0xf97da64af2ccab2b40aa7b5687caadf61e34907c3320dce950a4b9c4d789fa29e7b5053b7d9f23e96ea3)
(k 0x28cf6f12aa247d1a4b72ccad0e72b49f52473a92952dcb97888922c8307b4c9121130d9d96ea321df671)))))
(b 178
(b 106
(k 0x1a5e365415191f4465f678a522b6131d2be789f684be45b9fa2de298cc9f7d9f32f)
(k 0x458e2ad3eca52ad2f05327c7f7d84ac246d4a4b72fde280cb4f905344902458e63e966272f12fc7d3e42992f094a96e1f453424f92dc299ce3da0d32d3))
(k 0x12a254ad95a7a6aa4aa2a525c8952650b73bc44a489174ad21a95c24b91f53610689212952b495a65a6fd3942769e3193273a7e434992241a56e3ea6cab419722653efb)))
(b 160
(b 186
(k 0x4a9670b3ed112949f2750d41cd510b25532579564493e4ebc4f50951a5e23095e31962212734e8fa9b)
(k 0x44c3c7d04492b0f1146160962294b11e423c20ea68fa564db061e83a7652a64a35f93af14d50d394b30991ee3e9a8fe86a564e899084a254658c734ad331f0c14a841ac48f1ed326994b0f2757f0b))
(b 152
(k 0x41a6458be4fd44c873ecb3355072222cc9530c998bbd4355624c8d239a5608357becf92fc994acb98b9a6f1)
(b 151
k0
(b 148
(k 0xe69960c3c4cc5cab2cc7d295131321dd1724c449f61130f498b69925d7e5295e55a5621e8b9ec9759c2c304d259a2e4dc9996639c1d133ec9b22e4d8d28594658c3cab7cb9420e953edf2f1)
(k 0xe57ca6d0721a78c5d234450b47cb3))))))
(b 118
(b 156
(b 182
(b 171
(b 151
(k 0x3fa449b04d94c7f21e76418429fd4a5cc049f28c0f6958f91a14d364f946ef23e378fe2394a5c9368b)
(k 0x8d0fe69886bbc8b4163e852c44d842c7cb152ccd0720e4d94a588a25c85292ac11ac7f09b77a7234916892ae3ef1041a8ca58f8d3146558d20fd131f45895cec835893709))
(b 165
(b 99
(k 0x1ed46949fd0925482a52d51a40fd2a84a3e348ff49)
(k 0x44a6c26a44a313695264b108fb551209a7b1a523292ac246b68090a0f67f26c694ac24224992acda3f946529374903889a3f9ec8b2946b28d221623f8b495a3e38d052abf))
(b 164
(k 0x59c85a0c34e5414136856094a4a94725046d251986c5c23e34ca5494490aa09ae8c946225294692a8e956d5)
(k 0x1ee9f03085b88ba47632293174965209a69c64215a6bf2c6825244d215614cd011dd1a085a0b04a308ba0a52a4a244d0a3a0a0226a3612fd2acd5))))
(b 112
k0
(b 178
(b 117
(k 0xf904ac25e27c9fc1831d84a3272c0c7c9169c88a309058090e8d)
(k 0x45d1aef3e4404f67ca3e7f47420a8d77b5d0940c07b29a6d0a4f90e40d1f3e52b0712ea2c47d033dc0522202ef3c4f94253211709404bf4151d2064dbe52a4dd0d3f4f947c9539c555f280c251ac1))
(k 0x11d2248d3c50147c4d85d26d127393e232fd434f142497c050348901474ef39d2a232fd3c5054c8c3101448a4b0e82fd4d51d5552d47d0339d0546b0411a9cc150320309789deab))))
(b 160
(b 186
(k 0x8482ae52914e44a91a4dd24bf78c3d1950424cf12c4a548939394b3379364cbd4126f126e1e0bf4abc4de26c914c986c1)
(k 0x60b94f1474ab35d1909b4989b3958252a5e094a4485255824db54b112a1ec8528295295823593697946bf235e30f))
(b 164
(b 186
(b 132
(k 0x26f0356c265f24292a9b4b54944c1ab3730d3d434957ca4a8390d3b5134fa3426e4d48936559da498f23888b4a93209a9126626b1149255377c8abbe63a76a322688c9354926c9961ac71f)
(k 0x2161e7b21c3e52aab2c4f111d8c84ddda448c6f94161e57a4d1f))
(b 178
(k 0x3da4ca93952147d03354808e281bc4d7)
(k 0x4db04a78ee4d90b05294d509b429ae6995326d2626e8181cd2a554dd038f8631e4854d946c121daaf907b9192652839a071f0953d94abf21c8b0958084abe63ea1a6d82f1)))
(b 152
(k 0x8d4450d3b488a1e91a7652a5e93962f92565890e8981ce3e7b2948b6a91f07b8f94a588b195a451328c256b14594a9527695a357ef1)
(k 0xf69126d82f13951913b498912769baaa8ea4c998b82ae2f0304ee2f0d4dced4994660be5cb0f)))))
(b 114
(b 178
(b 148
(k 0x2a4734492672bbc24582f104763f09415e28c9ce20d565bb7c5563e829ca4990a8b9562ab1f26d23789aef9)
(b 106
(b 156
(k 0x1f31f078c050920d129296f0f0f9b78809f509053a5be63e8c83f9746107d3f9a4751de1ec1)
(k 0x47deed53950554d170a97ba2f2f60bbc7b869394f17aa228e8951ee3ea0cbf0fb2f02bbddaa86c3d828cb9cf9))
(b 92
(k 0x202f18f986df24c2247d39926e721a8887b974911247d7397e7c93263844bc4182f9415292e9ce55a331f125be83)
(k 0x10ad5419722fbdd192fcf131c1f273a0d5b2e45f43dee63845dce7ba525d2dd093b4bf3e4c70ab9c8fa5f96e8ea523aa0a10929be4bf4a47d30c3e51694a3a8360b7e3e55))))
(b 160
(b 106
(k 0x42bc4a4a220cc754bd1d7bb54e512f24c7f2ddeea0a3b0d4ac0fcd67783eae5264187b3dc7d3f8f11a58317252254a35045d84a323e96edf)
(b 156
(k 0x1091a4283491a63ef14750b2acfd12d449223e9fc1a52ab1)
(k 0x444f1174b13b47d2550d47c216953dc638f820dee733f896959461570922539524f12de22d5085608ea1bd1f4a9ee358fa2447f51972bf)))
(b 156
(b 106
(k 0x112f11dc854647d232449e2848fa691464a90a4dcba1aaef3e9ec26e852552b1dc6360976215371a47d424b944be4b7)
(k 0x3e4a64aa12892acaa3f87c96226a0a809ee318fe23b041f2472aa24b72ad071f02e9547d44ae478a5a959aa9b96e14978a549920c631f47f2dcf72463ea3))
(k 0x26f0d00af8dca631b54ef1f60893494f11eca304f6a81d4855fbc4f78f8791cc5d1d47d1de868bb04b74dbbc831e21ef493f9de88962d7))))
(b 106
(k 0x3b5ce449d47b3d42056e4490a214b7235de3c9ce1b92a3a82fa3481264750815b94d33255ee6198ec1)
(b 99
(k 0x1528f037896a9355ee82a0c6b041b54897bb9cc73bc95044aecbe738d72251f41b7cc3)
(k 0x112f73042ae2ea9a6a86b9cb72fcc707ac45529da5690a1a5990e6381a49a5baa44a5ae768da5bacc4265a739824a9da3696ed57b97e0d78e9d4c14650507a9489a3697e89255be71)))))),
(b 172
(b 106
(b 168
(b 166
(k 0x242f916590bfcb2a5e7ca670d364534bf5651aa4c6d17)
(k 0x2cb217fa8e8d112f953cd907127d4f86a42b94751b45c27e8d86a2e08d58c351746d2197bf41a2b15262e2ec9f18cc57cc9c1130d17ce79fa2e8da9e39d1b97a3a12db2a5eb534457475febf))
(b 174
(b 91
(k 0x8d3190ead2bca909a548ae3f93a578ea5ac64bb0bb2b8eaf3)
(b 80
(k 0x99a428d364f9046d256a68a2e1332d4cd397c8eb430ea97a66f310f484d34b5be7989da25f3190873e51d5a8aebf)
(k 0xf996d0cbf48459642a6a5b3f4cc25562469a23d890a7d193a879a3479a32f934418d3e4cafc4a42d84236423e517a1a924b52f525e60c6b515d7e1028bbe444d3505476334b)))
(b 156
(b 198
(k 0x5dc844a84aac499689129089a1d499344853ebf490bcc29333bba5ab7a9abda429c87b264e753697191123190a43976b9)
(b 186
(k 0x12550cd95253921e569b3193cca1a3a90a728d)
(k 0x1573e423a7d569e7474150f177a19727ea9603fa184499c871ed3f47486deb398a07b4fc84d91958c9faabc769e2b5653644b234465f23e91a2e8fe3a9ee1f3b)))
(b 186
(k 0x15af927c296f98c9a25d8fa2328918d2f43d72579fa7b14b49d1568ac47c8fe9d)
(k 0x255f2d11d41e7457ca226ca3a9d0f968886be67e0d186be61e3da9e224632e41ec637cc3d4f3153b3b0897c842be4f3828fa738954145d1ac99588ea3cc19cb51b8d642be50f2f)))))
(b 103
(b 156
(b 90
(k 0x82a3a92954f909a7ca0a68db4e729286bf481ae47d04da49f23e505488fb19)
(k 0x235129bad4f5434a32ec328a6ad2e43f96a5193ae70ab3e4bf298fd584476c27cd0cbf32845bfcc53b85aa34d12fdce27ee751c2469a5abfd058cac417f1d3e562628ff39d1a9f))
(b 96
(k 0x79ad4234f6ab274f5435031c4435a27a91920c7b234bf7fac4b91560b942be4fe819a6468e25a83fbe512ad)
(k 0xb1435032fc435055cd195893a3e9722893244be43e4ad0fcb92bc9f4893a3e97f173cc157393e51774a3290a1a3e87f5f9e6ff0e7589e64f98af7)))
(b 112
(k 0xfa7b244a92fd474bc235523184f98d7e1b244a35e6f70e22b4bf4c8d6459762768d1f4f913b3ec64f60bf449c4224be90a353edf)
(b 118
(b 96
(k 0x1a2912342145d4893e2b8c2288ce5a932122b11c50d26424686d5ec28d689944c9f40a6f9698aa818fe389a24f8328aa9923c79134611747146a24b9)
(k 0x27c27d7e8c9e63e98ca903e62e8940d224f9d27b1177c848be5175fa4286a0674932b120a2ac5d18c850ba890bf589c47d03ea26327b48972244850c689063689128d4f9192247d2d532df))
(k 0x1fef90f6468fa18a7f9ed525a97e890e21f50f2ac9114cf31ad3a5a891444634f8feb9)))))
(b 116
(b 112
(b 168
(k 0x4f99415cbd449d48f2bcbf12c6f1a23e8449557e992ac19499219369791662906389ce04d99a24654f8968d)
(k 0x8f44be47519d1127cbb1c4d9264f30f369a5ea9a37051324f8e2569767382257e5c9ee06232559ee367983aa248d1c4399e69997879aecbd234bf2ad191125c8fa5f932224998c9ee3edf))
(b 147
(b 97
(k 0x4dd1f4450323c21d1a5ca3e819fcc51ea5293a778ae7f87cc7d193f50311f358aeb96f84f85e572e4a52fdee9b)
(k 0x8d0ba0d6a51743315d0a589be17ef73fd1a9b21cab08bd2d1a4890e1fadf3dcff1ec819ee979fe571fd363587b2ed725599439d1a1173db7ca53fcbf4d97a7b90e47840a6d727d))
(b 167
(k 0x2bbcd0a8ca6cad10a4a5125e9b24d026ae522429561be79a6d39103b2a2e9ca3e91105125d0df26d126c9fe7b91e8d)
(k 0x11b2e48737c3dcba869be4697a1be9b34de68b95734d6b45d133bd273ddf2891f25c888c657104289a2ab4d4a1fd1e9b9764fbe4bf4491aab))))
(b 186
(b 97
(b 106
(k 0x1fcba8cbd4f91f4bf2345b1ac1ce4d3f93e7bb44688fa6c9f25f852b64f921c56dbe5f9f2699ec9b0f)
(b 118
(k 0x1549117519234871f4d32f4bf24662bcc1ea913fb9c20b233d8c6469764c8ce4150f6993ef9)
(k 0x1f28717485559324e976952f448d0569a947d2fc9f0737c93a318889ec7f1dc21e737c9be85529e6122714f97eb9)))
(b 117
(k 0x1555887e9121cb91ecbb34c590b1344851345d465be16226ce5d215542b441eeaa5d4885250e852ec5144d2090541d2f4e573aa9edf295)
(b 147
(k 0x2061ce7b4750d3e519589fe8d9729509f468fa0c63b8fa7f1c44f5f273935225c873d3d192e4f94aab43dd622ecfeb9a1e738d64f887b9d4327c4295afd6f85d9f481255729b)
(k 0xad3e54346cb910e11ab11fca54d9724e8a6aca7fce51d565492752af5))))
(b 193
(b 156
(b 95
(k 0x2323fab47d27c122f544a329b27495234bf082c6522ab0a54a8c6469625593a829293fd3b47c4d41536d1)
(b 88
(k 0x4aa0ab12947d2e4ad0f64897e4a91a8907d0d9a24f9225fa524191a8aa8c465226897e2e93eab)
(k 0x688e28295a3ea464ea34ab2fc16a9b4f93a2a8fa5697e5592f27d433f4ab464f34a44fafd468908d96aaa8c97e559ea11f58ced1b48cff68858bbe0a95)))
(k 0x1055190aa5a36a9a5288a467aaf439da26ca463ea227fa7294c3413632738952752328cb12f5a3030529ed0a5589f449464bdce2d4857fafc28e06978939debd27469a5b2331e0a48cd37f97ef3))
(b 200
(b 95
(b 117
(k 0x31ced2243ab4688a2a45f2950d16f97e2aa912f51f7c9ee89)
(k 0x294fa7b364295224d93ef9444ff04db7e528c91a86bd411295529624c90e5e91e4f49523d192e4893d4e717e3ea325ca468db7d5a10f73a94b13fc7ba1af92f48f9ee869fa8c8f93f52f87b7d36d1))
(b 174
(k 0xd1224b521c7d3cc7c9d24790e5e9e6ab)
(k 0x5e9b2f54449d9a658844a8c8f5e90e5abe4f30917a9e61223eab4992e49527e879e64fa25f32307b5293e174992448d7a87ec3d1f27c8946d232e5a20913da549f2e556df)))
(b 147
(k 0x7b21dde3fab49b3dc5f9365c93b0d07b5c95658c0c113035289f275723f84f522869347d22446d2291a5a7f2e55a1eb1f0b97ec3d033fd3b47536df)
(k 0x5cca5493cd0d414154f3879ea8c89493e4eb7cbd4887b274fa892fc37cd32e49548a92ab)))))))⟩,
⟨(b 174
(b 159
(b 98
(k 0x690fc17cd24398297a574723c1848f216de9d1c24ea2230a3621d2b184f34365b0b)
(b 119
(k 0x2422abbcfb5d5331a50b077a57494e8d28599c978f6a993a47a869da661847f2547d9587133c7d4acf385cb4484f6a2a5e958851f6331b)
(b 105
(k 0x3da4a226715790a1a88954bba86978a3c461677cb495a3270a162928ccd5f31b)
(k 0x42955214b4a742c710f60cf494b50a3990e38cac154f6538ce348c2a303d956c63bce1416a28584854719384c142e361ec9d4ecf942c85d561212b339a49d23c7da567b021a1e8e95c2e5a7d))))
(b 163
(b 71
(b 207
(k 0x7b29c8d0696091a8b0dc8ba36909c299)
(k 0xfa32be4251ec711294750b57a227ca365450b335634751b3e4699098492a6a8eac29491d889de858a2aaa7d10b3bf1e8d9ec69909d4950f67ea3a8da1294a2234a162371129df2e1))
(b 115
(k 0xe4fb5118495264236613a92b21)
(k 0x670433f8b67d0dd0f08719c4f3e9841950e3491a4ea2c13d762d91647cceaf070896224caaa8e9164690b4848d0a246a2cea3855547499069708ea90a2d2a24a7b2fc8b3cd1b474308ea8dc855e3f)))
(b 183
(b 157
(b 181
(k 0x1032ed3313732a52256671547f2ecfb5110b4c8b8cacfa669b72d)
(k 0x46c12d17d9e1629f194f50f47636cf5c4cd11b85be4e729292a5aa890f2ee7a9bc0c8da92a88fa848bb4b51b42475a792a22d1b2ed2d54471255092923d9f4aa05f1b22d032b))
(k 0xa8cac4e9693f527a89028aa068790545c554ad0d5d83ae3e12e746d2d))
(b 191
(b 166
(k 0xaa432151b4ac7528c2c50b97a36af1de95a368189d85a2c4b65e7787e8da1661)
(k 0x3aa128c8c2216854bd2b25e554765af1105a49f6968a4d452d8ca6e06182a14a3194691d64a232fd5563e194fd525611f61aef))
(b 171
(k 0x22c8d9de99435091a50f36c46de686a32408fa4ac53c6d034750f709e26d99422d519ba822f9668d84cd05e640db67888dc651f4f50943d0b435c2850aa12a3e959e26d846d2b2acbd1f475c295)
(b 179
(k 0x3acaca309d429fae74950d3ed4110b399462547545bcc8d83ec6d2f42d613a81cd047d4291d0fca3554a72052ae1)
(b 103
k0
(b 187
(k 0x95b84fa4c8c25f9e3510bf7085fa06e139d0d0c6a2789d42661a78a5a8d9b61b6cf40c8f916969772b42d0f435c28521a0fc08669a8c35de96a366d8958534f40cbb19e8da9246e063f435c2af)
(k 0xab051d41f6a27e8caef46d2d36c22cca3eb84f1)))))))))
(b 180
(b 119
(b 90
(k 0x837db8ce12768c9ca88aee33ac6e7334184e2418ea70a360774192a1f384aa33bb424a6176a5a829ca4b61a7084d4c27128c2943632ef)
(k 0x3ccef504e1075799de40c3aa5af33eca28cc34206932c5e6cf0799f5da86a32829de70a22bb162868622a9768881f632bb498cee7))
(b 98
(b 132
(k 0x445f747384f916cd506d2f0fba3a0a7cb94cd26ea392aed0cd0fc77bb91947ce197890bb4e528ce12cd0d1ce8eef)
(k 0x77d1ce53844b5de308ea70a525109c4bddea39f6bb1e2798419c223d1ce53cd3acf))
(b 77
(b 125
(k 0x1f2e13bcf33b411d79a8eed3ec84799028e8e28894ed5)
(b 188
(k 0x43dc276be44951f6092528d373d9c2ef2228c9624eb9c42962f3)
(b 197
(k 0x304e53bce138d373cc0caf190a224694e8ca7270b3d29)
(k 0x4ace71ed0f334ef0e5679ce3e4ef39c909ce94bb4ab6340cf30ed7d9c251a569b8f93c4d539490bcd9e155393b5ce28ce539c2a90651bb47cb85833f))))
(b 91
(b 125
(k 0x424e33bc8cbb4e73e511256e1)
(b 71
(k 0x3b4ef3cce5444e71ec3ce4272ac29cc14829ca79cb43e622e1)
(k 0x3347f2745b4b4739c27296a07ecf39c247b1ce8d811cf6ef3999a7996a2d90c3065a8c9c27ca2220ae73cc88b852d46612852227392d41475384f667)))
(b 105
(b 71
(k 0xe53e4f3554f1444729e279cb5311e2779ca739e7053b4282cf7c9da40e22e1)
(k 0x19e952d41752a728ca12a591745122272a4265219cc485de789ce729e62d8ba85086a14b27287a2e9ce888129ec4339c3d328e267))
(k 0x1cc7519c7f274692348105525475779c67b))))))
(b 144
(b 166
(k 0x2068697c8b4bcfb4ad093e517)
(b 164
(k 0x2bd154751b08fc86528cbf4e113740e3227efb4dd2b90c14475294c8fa93916a385f22e6e1335550495415191f636f90859b865909c6a3867214fa6a855214754588c9d4b551d5f0d)
(k 0x236f90c20aa9922e5607f1b1fc8b57bb51d147458fa57a2e55549494958dbed05434257033da0a86a12e3)))
(b 132
(b 164
(k 0x10347d1921e308faaaa728aa3251b952907d3d90a8ca1a4f92a236992146328c7d2563ef910a728fa4a88b254149f64305)
(b 160
(k 0x7f4a4f14650947428e0684846aecfa8e9326dc44e5)
(b 172
(k 0x484992551711630906388ea4abc422e56106613ea8e599024ab9410a833c6423aa326a92adb)
(k 0x25566869e2fd414f90889f49549df2234519324abe43f53dda43d2b47c484c27b4243ac74f978c0ce5))))
(b 186
(k 0x28a719ed0d2ed1b3cc3dac6339e26d9f25da0a769e61634eb95273ccdb8dbec21ef13d858a343318c8d97e0fb5143e228c9ee0a8481867e42a1233c14ed3ccf136d3ae7)
(b 120
(k 0x222e73ccd5484e538c30a56819e2719f67388dbccfb21c711cd033c4aa33a64869e67d9c60f6553cce7729fa76abc3edf282a0673a1adb)
(b 108
(k 0x12d46c4641868e8cc6df21ec851f4432560a2365f1ec6786bbc869dea38c28ea0a769c6799b67888b38d1d36cf93cd9efb21a888fb10a8892a979cb1b42467829e6e7)
(k 0x10d72bed1f3c503384f32ec3d9e28fa328287c9f576ef33c15e4f8191f4dc1f5f2bb3945139d0d778579ece72ed1d1fc869772f0e733e765dd1df679a4d1b)))))))),
(b 165
(b 131
(b 103
(k 0xf95548d07143932739823d93e269362acb49d08d56a3e4e8f705)
(b 85
(k 0x4786a4bbfc5f1ec9f0f61ec8a739223292b46a8c4d2e4850ff2148a43a22948ba3d89da4c2d21cfb2f430c5d1aad)
(k 0x4691e931746728c7b1e49d27c568ad4a47b46a2e608aaab0fe26c3f8f6a34c8ca4f8f255873a6c9f1ce7f8f641aac4b9cea307b7fa3e8bab51a59)))
(b 171
(b 97
(k 0xff28c45c9a47aacb52649f2769caaabe83dc0e7aa2a440ef9691a81ca5175593a4ca16bd1173052a3c93e79a6c2b4f60687a5c93e5a8d64792d2e4ba274ab2b49f0fb5a8f64fd2d1a87)
(b 103
(k 0x93cf5450ad9ec5c7fd549eaaa748e61a6555253b08b3d8ce8d4f50343aac3fc921557f95a871cc99304b22e8a32d)
(k 0x24e9b10a46ab446a7d0b08f43aacf328c27e4e859724e9463c8b4a5a8742d327988d215173050b0f6428f287053aaa455665)))
(b 99
(b 161
(k 0xad438e290a475108f908b2f347c559fe2c9ce8b9ea1275156a3e95)
(b 101
(k 0x30c846593ab4ab3cd0b)
(b 191
(k 0xb50234c9763ec8f1848b40c7b55a1cb128cad0ab25ca32c8ad3897628c9921c7925c6b0f247ab49d44af4208c2568612b4fb3cc753887f9850527cf73f4f34b4b20f7439849d2ecbd3cc9f28d129b)
(k 0x2acf32d49b2c4fb62503424a303ed8e81a24714d95610e9526c438822a9368979855194ab2ecad1c57b49))))
(b 75
(k 0x1364a955030ad4d8275373327c7b3145f2ac41155124aa07210554aa52e9062a06895588ba24951ec93a125ea524d2155a91)
(k 0xaaa6c7522485093a1665255220ea955b5d2224911c48727d171d49b3a6524d04aaac5a428168ea95215362563aa54f32ac1ed2a4d4897b09)))))
(b 186
(b 166
(k 0x2f48724cb510e9f2740d6c74493e4a819d2a877d81368aaf3ea1b4906f44b147c87ca24bb5592e3e96ad32662f886bdd8e73a561eec75a93e1f2c73fcd92ec9f7d8b54e98a69a6cb9)
(b 160
(b 131
(k 0x6898237ab4992750b27c8895a41aaaab)
(k 0x11908955a164a93a4f88c9568342d620e2d1135193047f2555a9108d7b93e3d93a4982551a4ebfc58926d1938328b47517459254413a6329b1364992a5a95e4e8498f631ab49d8ca167d))
(b 161
(b 187
(k 0x164555f69540c79264d94449d81d47db5d15f699a0e6998305)
(k 0x28af931c8d55a549f03d9352abf264711f427c997c97e2c815b7d7c935052fd2a3882c89a63a1a38bfcbf2ac9f34d034681a7054a9ecfb51))
(b 154
(k 0x8749c1225d68ac443a7c9d10e4d93e4ebdcb94647d2fc40d195683da54852349158839a55565c88a9ec872c53e4e837ab49f0be4aac4b92764ef9)
(k 0x10a81ab49f048aac9b448fa5c90a5d89126d3ef7)))))
(b 172
(b 106
(b 168
(k 0x27d212424ea5ebf15d1d3652b2ecaf254f91127fa664b9b28693e5da8ef3)
(b 174
(k 0x3e4af5252b2ecdb2d57b364f539d0d3a40c72b739f27484eb9d6a8eafc4bc8f5a976f3)
(b 198
(k 0x10d3cc1763279c14bf47511126589764eb4421ce9569826c97e6d93e434ef2ecc13664e21de6f9)
(k 0x41474a4e8293a5fbe4f539cd94443e5625f8305d2f9474d98c86c9f2b124c8722505304f593cecf3))))
(b 131
(k 0x6da1ce72249f0f344a74b9043cbd0aab9d210e956d9cead2767f8b27b9820ff4798c9d24d053048744a16ab)
(b 91
(k 0x1ec2edf2478f69342c9921cb90939d932319277f9036080398ca15f2468f6ef43ab44295e7996a9d)
(b 96
(b 171
(k 0x2147b24c9727c08d6da3c7b5597210a992ac911fc8d27d5a799944b5564fa4e799653dd4b2746b1ed1a8908d3bd5681a4e7996a6d8fe3fd4749d6295)
(k 0x44bdc851744d2552b3bc3fd5624eff2752342c9f469b2f3018a544d55a322e972e9))
(k 0x1f291a553b3648d11a32bfcc13cc85926099499947b2c5f23e5a22e91a345031279dbe5053dd0b3cd0a25f03415233fcf742cf31279da0a9ebe49a91)))))
(b 171
k0
(b 179
(b 166
(k 0x47cb49b2745366e9496a4ec2c9f236aba52112ab28eaa9ea56554a35351b436062158a1468d2f48f2753612938a348529a94a1a428aa9793a95a16892e25f8aa950bb519f65af7)
(k 0x93c0cbd1f50b3fc86a5224f3b6c93a536167b9fe0a346956f70d146956ff09da9b3f51c2d7ee7))
(b 193
(b 166
(k 0x40d272925ea9a4696a570508d4795e9496a4ebfc2fe5223d0d4b5054698b0b)
(b 160
(k 0x21ad1244ff42c3d98288a765a946558b58593abf)
(b 164
(k 0xf70540d0b24426e0a889ff0d4ac234893d95a2695e4d91e389221fead42af41268f28d1a1ed2a828a327c872745d24668a5e7fa164d93a4f9ed124891f0d17fa0a88a5ead2549f2e49d42d0abf)
(k 0x122ad3fcdb))))
(b 200
(b 166
(k 0x1a64daf4d921c852744a485559264e8fa4dbfc41e5a5aa0662c2c468d642a0608d3e9565fa4c9f2d886abd365a98af7)
(k 0x2455b0343440db65193e35a8e8396a43936f713617e9b2ac913654760a3a2ad0d7f9ee4eb9c26f0324ce76ca0ea3a5e41e0a1629524cad26c7d2fdfee9))
(b 95
(k 0x1491f8f64391ed13fd5aef40cd939c3dd3e439ea779fe85c345586b1ec652749f20a027a4536bd3fcc121c4f6927b68ab5de304ab42c9f275cebf09123d0b255564f936f3)
(b 166
(k 0x46c8c47936ff40c4de5a4d847a8c9b8dbdc5366f0b)
(k 0x4dcbd21cf525e7f8859f49b8192f5252742d7a4389b27c7126488a167fa0a7b5f882afd0b49c9f3fc8786bbc93893c2d1d44606a38d6e72068ca768d97e949a68f9ce156bf1f5fee9))))))))))⟩⟩⟩,
⟨⟨⟨(b 124
(b 166
(b 97
(b 106
(k 0x9d3dc93204331d45d18c57364a50752ba627da1a215f256856ca48b2e8853eb7c4a6625691e8692624c2e9f25f8eb375349582847a754d24c8115c871d5f6cd)
(b 141
(k 0x1f50a319f28c97e2e9268b1176f92610f23a2d274651f48d9a86a7c4990ead2d40fb0f39d0a5d95aa5)
(k 0x2e954bf13e93a6e3e83eb7d4a630df24cb618d163e8f918d4a5f96b1f01fa74ad18d9a09a3eb34f12fcf74990e42d4b03)))
(b 91
(k 0x9694a73b7cfb15a81936639ce10566aed9296a4c9d0e2b5)
(k 0x27c9315a852ec24526ab033536913a819af594a15194997e71294b5052c2556388ea5a83ed46df24c9d334f94d97e028a7d9a931d59295)))
(b 122
(k 0x7b974f144a6d0d2fce91f50709fbdd365fb9cc913e13e94b250d524ad154bf8b8fa9fa6e06351bed0d1f4ad2949b878ad43cfb4bd17084c353e7d95a9b4a956df)
(b 118
(b 156
(b 97
(k 0x9ba6d1921c713244f9b26695605d9ba46f54142e9a23ebecf717052ccdf22b99a26d3e192731f46307e2692a550fa228e223a4445da27ca0a3c8c62ea6cf70f)
(k 0x10723e06330a6d1f6894a850712ba547924406f87c0c5121d2aab))
(k 0x21e4992b073ecd93a4ab3447d04a8fac949868b261e7d9561fc1930f3ec7d2fcf68925426cf626ca51bc6344b44ab085688c93e9226c956938bb9cef))
(b 144
k0
(b 172
k0
(b 114
(b 160
(k 0x4da331737c9506b42a324ab24e92fc214e65188ea2e64b45267d117689223fa220ba86a15923c52a54c9312717424e9434df3e97f0f)
(k 0x4bd073c45587d4c50548c6b3d93e0aa95434bb04da29764f842d931f4349b1f4f942a261edf3a4f7))
(k 0x8b88b9bc7b12a93649365fb9c40a3e3d8571ec2b8f635b2512df)))))))
(b 118
(b 160
(b 186
(b 187
(k 0x4e41ad1279ddcc11c4b52aa38a93090913247f40d3b2a68e5a8f2799d29308aa4a5e35aae81a2226c631c45d6c8276931fd1cf67d)
(b 147
(k 0x11aa1a3a954251b3ed550951944d48aad0f13b388abbed3b0d62eb05365886b4748d1bcc123a9364c9c267553da36225565a9f64a83e98d0943c3ead51abf)
(b 167
(k 0x6b2ea1327122ab474f32a2799563ce12938f3499828d)
(k 0x4d9ec932648d2ac9f0dea196a498fe6093e3d844a4e7b2357e0fe9137d570f03ea35264a809e7949a3424dfe3d9f64e4f9562aa44a357efb))))
(b 174
(b 172
(k 0x572d40af574d96b431ec9c9929fa571908916e5e092d1da29b0c6b5469623fafcab026c7e8d4bcab5fa3a30463244891f4952c4931ee1a4c886c951d03db452b494659327)
(b 132
(k 0x25418d0a49cbc454644aa331d084c9e1a16d095f92a8d10aab)
(k 0x424e6df1ecab1fce9324851f49313f6497f190bfb59de749921368995855c25bf0f2a44a89f61d0f1fcb56f95654831a34912aca513b3f9564691e8511aa95f926152bf49c4aa4c9f43d92d1)))
(b 156
(k 0x7abccab344fb464a52d48aa4a8e90a9795278a522528d52cab3447d47417e7b9da8e8ec265a0fa92c74c94a6330714f42a124687b2165e79956528fd3cc9b2450912a46afca52ade30f)
(b 132
(k 0x11186c9cfb4fcf109b979b274a066489394abf27cab889272553f4ad033a4ab78c3cb50a9a24a9889e296a52224f14a6069fa3a113111747d474952359307)
(k 0x14b1141c8399281a4e959627d9534747423268b260f3b3cc325f66283fbc45b528de3f52741ce946526549e72f)))))
(b 144
(b 97
(b 100
(k 0x524bd22c46a0a319f49121c4683ecdcc60fafb2e90e9b)
(b 110
(k 0x1366321cc9117114d64c836439f64d9528d)
(k 0xfa39a64549764c8df33126319e2152931749b4283ecb6174c8df1f0c991a968fa1e9b871458d625282a65360c69b1dc871ac8b7d8fc02ea5532fb6490e549223e9494148724cf54653667)))
(b 117
(k 0x5a2e9944f53e4792a2ca3455)
(k 0x4a6122ea1438a128d03ec65f6339031f69b41c8d4283e4ca851e4771bc32646829f5324646f1947726c8d0ff43a0a64bece20ca8d2149520e8c9f48710a3ea6d1e93)))
(b 102
k0
(b 156
(b 110
(k 0x2ea642e90e892142eaac25a590be561472d414ab839292acb5329ea08a7318c0f56a87449368d)
(b 95
(k 0x8d26cbd087a94aa3e49b1f41f66e7cc7cbf318e23798a892927c91aab)
(b 105
(k 0x16d1a32d1c1c5e22d8ca3ead4f947c424452e97a212573e89b3c5f226c918ae5b1bc772d443d367d96a2d45b8b8fd1a89)
(k 0x90a3509254912fd1f03e98d12558710d62d99231a2e1f69b1ad171fa251abb))))
(k 0x1f657468c6ff45c6f2943fcca4a94aab1aca3)))))
(b 166
(k 0x469b32f4241365994a8e97a328694adf1f484846b2421a9346aa4bf11af1086a56a65591a94a9b0996bdc8c91a3e96a529922127d2fd29434c92965b0b)
(b 134
(k 0x9f4649564a1a3ea4c2564e7e846cbc7d889b2559e2c10bca364e4a92283a1af70e94355211aa93ed92126a93ecfa52a130b)
(k 0x235e2df4443a4c92fcb224cfa86a9416cf16f82d9646b1f509528819f5265491e3dc1651a9da62df244e942c8f24c46a164a9ee3c8c147a622348f49b253f07))))),
(b 132
(b 106
(b 171
(b 95
(k 0x8fc15330e418e228fb8495099bee228b870cc63e0ae8387d9447dee839f6319ad1911e8c87241d2f49d1f70a0a77c341861e7fa3a95a0e8ca2ed3)
(k 0xe1458c2650351ecc24590e550d3328b23481a44b41414aa8d2ec1564239952459c25d9f42486220a992a8f63497606b43924511a51695))
(b 174
(k 0x8eb75614347d5248507570896c351b42977192542144cdc34143c66408fa4aa3627ee146e3a4353a0aaf71848b46c44978d24a8ea3ea3b21)
(b 168
(k 0x4be630d262dd41420e7d96a367da2e8f9ba78b5458e664a8a658e3e828469cd1d2749593a7d94e7f11)
(b 165
(k 0x9fbeca28fc4418d1b87a0a21e73214f68e93b21464d5)
(b 177
(k 0x10b2149d494ad176e9c23ebec42831a141c50a7d908e670bbd1f042b74d554a1ee7)
(k 0x11f46d0725e709475bd5f48496a372f085a08ea275419a831d05c23ecfe2287bec2334197a1e9884350ae139d0f88a528e92afd))))))
(b 112
(b 86
(k 0x209d4ef414fd3dc7b97e90a1a7fc44952223e8ee4abe40e28f4cdee879ded5)
(k 0x23ef94450f39cfd3c49d21a222d5415f64ea3e47de2444633751f7c9ee166753e48cb7c957fa2c9f9f24fcf10eaff5f85554931485be4141a4e2f743ca937cf13e5aa83))
(b 108
(k 0x1f24c8f246acc9511a82a1a3e9c208d9facd171f5f2789de2352a7308d6a9f22347d3e4d54849521622738b34140a66589a4e91a2ef93fdba83)
(b 116
(k 0x1111ecf910a88a823da34870658f8be3c4f73e4a63ea2c415ce6fa36838abc45ee15465184d57ca0c6b)
(b 105
(b 94
(k 0x31298f2f924232b7ce74641e461155f278afc128c2429ce0f96ec8d0d32a0e0a678a0e73c44aab3)
(k 0x2fc0ca39398c2218aa2d9620bc1c9f2444f96e9949523c1f2ff88a1a6fa3a83a1e909de7894d16b31dc7d))
(k 0xa633be5113ecfd41487354329aa8b9be828ee1be651dcf2879ce831e2989c217ef1889fe828771952b7c88f415aa8b))))))
(b 112
(b 174
(b 183
(k 0x2a9ec8b0fd1ce322abe52139c70a5a4e9ceb309fbecc63da3669afc4edc27b9ce21b2d4848b13ea3a662893a45cfd0f7d9193ee369b)
(b 191
(k 0xf922a3c9f20c539f68c8fa8b0fb59a323e9eca52540faa731916389ba9d20669a3edf20a8d8f3274df96899bcd051ecf946cdd7da329b)
(k 0xea9b39c1faf3a095e82b749d37c0f68d26d7e435416f847936bf40c4e91a45b7d5f192544da3e69a32f9)))
(b 156
(k 0x12112f96a821ef6f3bd0f49d0346daa69c353147ce709d3693e3bcfb3ce4273a1e8fc14e13f43f4ef869e28fa064e887a6d1f40dcf1909f81a1e8f893a1e9b47e1a23f0543d76f9)
(b 168
(b 183
(k 0x46a7c9d47c818ea968bf1b3e4418e64d899a6dc22760a3548326c9f96c344b53e4593a719066d106e7)
(k 0x21a9b3746d2ed050954da06f939c46a467c9f6234419364a91a4793f2d869ae7881cc8f27cbe8de5d81236e7096399c64f9b60ad5))
(k 0x1aa734143bce669a7e87a06f938c2431b7d87d38c733cc1f4c6798f239b560a1ec831cd032ec953cdf29d04ac6d361c5aa798f204ee367b909e69b48d5339e0a136fb47d233cdf2a5))))
(b 152
(b 171
(k 0x1aa4fca4bb3fc9504d23c953d9ff1104aa9cf659952d309597a1e369667f93e2f976b1)
(k 0x4a9ecb33fc9f27461908469ec8f294b16aa628c952f13dc539528b83cd1f2939cb1295ab050f75290522c9f23c8d2c5aa1ec8f549ff11))
(b 157
(b 171
(b 103
(k 0x87a6d370df3ed3317d3643d6269817dbe958f69b10f33ac51134cd70d03592536bb40cff)
(b 95
(k 0x3fd3eb32742ee963d9f62fa6ca924605f6fa6c9d2950f86a0621e9b5d9a65725e5d91e4f9166b)
(k 0x194a90612987a3fc7b2aa6c35294a707fa76222a9f46d07b328da0be4d9947fa2ca9308328f69b29c7d2aa64bb)))
(b 183
(k 0x25f0d3f4598da8188326c9d47e3611b21a6c3ac747d54c155662c6534cd1b4d94a570fa42a746d86bdc25afb40d0f4d94a4c92a4e84d9ec9d20c9f11e4a80c24396dcd1b43c8f4d9d566ff)
(k 0x57aa5314a50d0af17d36df2ccbf3cd1d04ccae9b27e1a2a30d948da0cb29214511b5ba5dbdc2571d3a951184fd2cd2d4a5056e93a5784d55e9b37ca71be4784346d0f1a536758c92aff)))
(b 183
(k 0x41479529169521a4190e4d5663197246a7d1b1f4af23c04346bde1a0cf173de364848546c552bc9f13346d2d46a5e3499d1d22dfe9b)
(k 0x10d7bcb6b21374127d0d2960a6fb54ff04dcfdce7fa5a8d9771901ed4a58c165e10f1b8ba769193e26d376f97610e952cca71ec6334c8f23a78a0a19cf69b375ff21))))))⟩,
⟨(b 172
(b 174
(k 0x26a1c8b083599ea308ee479125b8449fc9523d6a3ea64911ec23e767a9238aa66ab166889ea9f91a3ea742d562469129f0b397aca8a89da25414bd3f909ea08ea647eb515c632dd49999a69b)
(b 181
(b 120
(k 0x48a7c9b1963f89a8d2cc25f397a84a5ae2e49e0a12f9cbd5ee95)
(k 0x468f66fa0c2672f5a8fe658f57ba6cc5063af8f69796ea3a4662a8c214952354715d36afa4643a22628226be31ccd174fd157ba7c18d06166652547d4d93e11e8327d1a3d58a9d))
(b 167
(k 0x1fd2a4693a44c5d194cd2b12f89a228ca5609526ce4638bd1523)
(b 125
(k 0x8346aa49523c7d28c3dd174490a3e96e9b08ea353620acb2ad2ab1)
(b 202
(k 0x55a2c833dca3a2e7ba7c8f3142cd3e4198a9d1454f622819a68927e6f8ab5898a818b3224c32e62e7b)
(k 0x1371928c7f1174a9464d0a24885145d2a5caac10eab27ca928c7f888a32747b21d1720d364a828e1edf21da689))))))
(b 186
(b 117
(b 103
(k 0x26f395247fa6f153d462a93455049bd744396269a3f05)
(k 0x4d2048b0c55994a4ea144dd552f8ca7a841974651dcb9a29fe828369ec652946956a441541a328da2e89a8293e46505455398f8134baa51a48769a249b9063f9aa5d8ee26e82aa46321d128d))
(b 97
(b 114
(k 0x853f9349b4049512a82a331f0efa8a7286a428fa2a0fa7b0fa26af4694bc831cdaed3)
(k 0x1050951f9a64c93607f4acecef26c43c9aa5b4cb93dab51f11f61936468a8c349126852d7ad320dae277372331f26c1ee6e97a3e43a42d34060aa902e5ae8fcdcc6137a8a733b4f5114692a9f))
(b 142
(b 108
(k 0x2cc186224dadc852547f)
(k 0xfe0919cbd4ff4a8d6b12147d2eca5a562567f1dc73488b140c7f4ad2aad2dc9da967b96e56a8630ea5a4e5f95a6c3782ce466f62a3e6393611a9b254b32444690e419024d58a7cb9))
(b 152
(k 0x1374f93b1107b549624f976832645493a4facc09f26886d558a0e95)
(k 0x48a7c9d2c49b234438aa283335893a46a544e656a088ca44b91f4959ba3e868174b15693659a922de39a9295ab49a4ea4413696418ee4ea3421506990c56a96610e59569fe399364ea55ea7f)))))
(b 123
(b 112
(k 0x22c6d4445534c9b0351b60a8c8f626a042747b9ba1a8f94a4d88ca6d767d1ee868da4e8f68d)
(k 0xa534cb13fc265be6991e102ff4d93ab508d47830c448323d323b9723e8184fb13234f748d3b2c53a818206568fa1a9397d36cb))
(b 151
(b 168
(k 0x9197681912ab1b50d04f9624a94b3386a0ed709eaad3781a8a9ca1acb09ba346d94c142528d83846a8ab189851a34418fe65ac61a4ac894a44ace44f91a4dcd63ea4a06f5)
(b 114
(k 0x9b2922e8fa215370f3bc950ab4a8fe4d96a2530f3d55d4151544c7cb1)
(b 177
(k 0x12347c13e8d9da4e8f962a9a1a2342c52b417aa7f1325e3d9354a5bea0a3f0f046a0652569462a49d9b92b03)
(b 96
(k 0x276f54553335c3f962998b17a98b1319703080ab4892e4b52cc7f91a5e4d93f0f)
(b 204
(k 0x11a559225992a7b27e8183fa55bead314a926c9f2d408d8aa8cab2d62693a468f96656936bd0915593e32cb54a9ae4dac43f9623d98a9f9de97a069d)
(k 0x919fcc50bd4be26879be11e9d2b48923499a8c7d9185ae8e4fc4cdf43d33af98d1f047d566bac522519be4d90347d120899189aa32c491aad1f3d51b29))))))
(b 116
(b 152
(k 0x4cc44d32669d90e8d27d7a4ec4ca525e43c1cb125e88a568ea2a82a0e4789ba0d62f7)
(b 167
(k 0x10b195ec0d0543444a5e2be82dbc99234875e841d1cab1ad631341ca513588aaa81a5682a921132b86835a3cc322626112831fcc34ad332e5492cc9b8f946f7)
(k 0x7d129899de81a3e5d91923c8d1949d89a8194a899baad0d2b44291a40cad41c7d3dc81c7cfe2354686846c9d134650707b97a5683b4c2f63294a7e93a4303083aea2a9794a7bc7d1305)))
(b 200
(b 95
(k 0x26c9f2643dcd6439320fe4d52bd40fe872955a5c96669b5c1455a4f9ee438ad3dca5319720c6bd21d1eab)
(b 81
(k 0x296329125450562b526c0b17eab5225a966f50832555a1349552a26699ee890b09951948a2a8e856cd52a4494aab)
(k 0x9155ac49f28c9b57c559126b9329189db5d0348d465aaf4df05f919bea503fab5224f92a5a94a3e936ff)))
(k 0x106569564d9745511f51a26269568d0a586a2628a0a90a4e1eaff2d63e952329599697a46559ea9381d2549922446a769f2762620a47ab443a7c6fa6c88a961e20aab26c37e1e7aa963e85))))))),
(b 100
(b 180
(b 162
(b 151
(k 0x43ea68ec24455424b9eaed46450adc41cf3378f65bb14284ea448a13b5eea688d9d56e930f5464ea0bb093b4ab4b9264e95e594f504d6a60d3ac24e94b51145542bd)
(b 163
(b 87
(k 0x14cb51dca9049349cc5d1c447542c503ba86121a8e2bd061579523c8fe1fce293)
(k 0x49d1d1d05d4b912bd314176ca8ed3422516579a2494775ea1e0a7af6ca68c9492c56be2822ed969a510a94588aa25262ebdc3e92e2e9212545d43cf61852550b94224ba4e946549422692ac9))
(b 166
(k 0x5ba2b614c5253d42b2895ea1e1168998af207d96d958d5052507d5ea5b151c6c22849692e559135312f3717b1b9ec2421ed93a9d25e871729920fae52dd2f19)
(k 0x425193fcb721244a329309a3e8ba36a32bd1d22596a285213fce949becc5))))
(b 134
(k 0x2f4891429321cfb33445816e6f2f5426b1d5ea54a3206b509bc755199a7dbcc7b)
(b 166
(k 0x24c19aab3585090aab458b6398226124b9bd6a439f60eaaf1ac5b4dcff0ed87a5283a84b749b4cf5)
(k 0x87926d3081aadda7b9d220eab43d193540ba77224933551955946282774251928c3db561eed699eabd))))
(b 162
(b 151
(b 87
(k 0x17150bcd21504d74d5895e50346c44c65112366ba329aa3b09)
(k 0x4ac6cad24d092243cd093690a2ed34286be4aa120dbafa54a1225137c9441adf244a321f245a9af3464da0c2f9225092e98c464ba4294226a12c9116b7))
(b 166
(b 87
(k 0x5e4b709ecde8ebc91b51d413fd37b089bd7c45a846d3feab0906694c6d508a2bdc34a477128b4d33512ed05ba2c897fa6e8d8db19)
(b 123
(k 0x50a4d19134a3)
(b 187
(k 0x449f4851b54d034be4fa57b2425ce24a9263490ae5)
(b 163
(k 0x18d7d28c930a1319ca7b9848b039d3d42ab0a13e6be2e8694cd31485ee53e9a89)
(k 0xa172984891b48d9ee1563091263504e5142f71ef2d09ac99e87d5046d0f24292a288d2369133322ec2f90b0d7d3da3a82a68a0d4cff284ab46d7a728711b47d142e5aa8969175341d2746def09)))))
(b 172
(k 0x2b4568c6429ee3aaac6b3149326c5353f76a425ba822dc7da4bf43dd497696e64a123dd491f4951b5f27fc9c7c8ea5b992a682255e9322c1f5f2ada389b2b54d2dc75689d319)
(b 163
(b 87
(k 0xf70bcd663e9291f84a6e3893b53ccd83cfc999267b9194de133526ab7a66acaa636a32a6a3703)
(k 0x9bc0c309a2559162545d1b6324d8ad17c8b2ad133b050aac779da9a449f284944185428c8e25587ecec333350917c8b4498c14283d3d261193ea4d0f9991984a4ae5133335424cc9357cab44916f7))
(k 0x2a448cf742be46d49475344888ba0fa2e8eb4739490a7eff4d50f3a6323696e156a0c4d1f33472a8264864ab51f99a1e66c64b77c81d67ea31123aa32bd47612d3)))))
(b 154
(k 0x1f63146935646429525ebe4e93cc157333edf283bfc2aca9348f93ccff7d97af7)
(b 166
(k 0x47d16ff3e422d3ac902b68f231d4894995641dfed331443d5a359ae0fac922451284750d387ca4f710f94c1d261d4fb3dd36cd)
(k 0x7568a3b075ebb50f3544d96a8397a7f8bd13b49a465aa0f0f03ac6536ff72b4c7fb5cf7)))))
(b 142
(b 111
(k 0x21d2b1ac7f24c438869c4eb23e7598a6b49bdc868d67c81add7093e4e54345b3f8f6bd1563c8c2448ee08e537c8da03f14c24f918a75adc8735a2c445ee75a2a728f73cc87396123dc87395f27d)
(k 0x1ee6d1ec026c7e52f73cc45448f693))
(b 166
(b 102
(k 0x8c9c41ca7d4b83aa861ed33d416f6154d1b3fc7ba26126c9ea1ca5bd1e32eb)
(k 0x43ca95586b224f54bb14112eb12d2e438d6bd07294dd63790e079b0c2496bd489435293e5423d52d0a184a32eb4a5031f225c89849f614e32c5559528b))
(k 0x77314116a13b98a3d926eb08b9f5268e850b7cf72a47b628ee7fbec10d6ba849772835c247f25cab464225428c9ca5b8fa9375b4cb9))))⟩⟩,
⟨⟨(b 166
(b 171
(b 106
(k 0x811f5be3ca8ca483ea868f9f6df96a328924c45df68d91ecb)
(k 0x28cad0308450a408da2ca3c28d96499f48d91e99a8e6d9ee22ead46cf795a24224c6499ee52c7c4a857bed1f1730f41d2607da394693112a527cf72f5aec9))
(b 180
(k 0x1261eeacc245191f292dc7d969c425af79b99a87a8e7ac0ca501d4fa5ba2d46479065eb245582d9d4331ac571cccb20d463b41d52e22d194b46b3e8da41a8d4ad3)
(b 168
(k 0x2ac40c7d519370145d1343cfb3247d9923a95666847aac8937c9b071a3a8d2996a6e157031c47da6cbd23d970935d1f)
(b 156
(k 0x1b65a4da2e2eb123a96f0f1f4fb12d1d4c95194a4e9f7010ad9481b5024a8fb2d3ed47090aaa029b284751c5174b51f9496e7d88b2e4a31c41ad7a42a1e808e22694251a6c9584bd4ab)
(k 0x44a94d72022d90145a0e5b844ab4d32ad1f8b823e069301d5a64b9360245aac712749f284af031c055a3591669a24d794b349b)))))
(b 154
(b 171
(b 97
(k 0x1e46323c43dbe8ba2652a6c594f3033dc52a2b1f07b4a8de5ea3e40d4a4e91e09a9535c9f7b880c3cf74651747cc72d)
(b 103
(k 0xad6f996399364e93f3b47c2b4fe5593a35d7351c6b4647f58c5c32d622aa064d85594c4d1b56d4365af7)
(k 0x7b9fc9f20ca5274ad07f509523693e3c9025796e4e826aad628f1f42da6b7a8f23e84650ab12847d1e4f765a6c0c28f1e5422a93609a9b0a4af1fc554083ca329b23cfaa3)))
(b 187
k0
(b 168
(k 0x48d570335c0bd4fcb54609b2ba7d9623c4b54647ca4ed254b16bc3425a8f225564a9f7010ba4aa268688eccddaac89b2856e8082f64f132acb940e52f5)
(k 0x9f43c27d498a95a5ba02fb2ac86a8e8fa02a485ca148928e528196ef5))))
(b 142
(b 168
(b 106
(k 0x1134d47d1e447df284a6a89a02951315550d409424384a4ca574491e3ca7cbd)
(b 98
(k 0x1464aa5b0b2e4631e4870e4712229f224af07551906449da2e92aab)
(b 178
(k 0x9507f498be5e8969c4951048747a842028f23aac1cd56388fe17a8f1cc9385a8c4b50d4451f389129f)
(k 0x1112552e2544f2f52641893224ab2547f5193e0be9524d620a339ae4830a33f96241a548510658a7c973702eac51f24d5626e388c67d47d421267f08ebb5064b8be438deb14a881254894fc5c8f))))
(b 171
(b 164
(k 0x60a551128c892848f27c8b21c276ad1f5264b92a4790f0309bab52621c8f508979ed46630a160a523da5e5b8c643893a1c794d53f50d1b44d1f5ea8e9b)
(k 0x11758a544da2e58bec8941c8c92b2bc7d9eaca44abb03040d1e5a4aa06f5))
(b 180
(b 163
(k 0x2ac49d475882d578e6878fa45a5412c7b9d85169a525597aa327c28e939d8f63f90e0f70f818d645822ca23da3c7d255a6a1)
(k 0x9ca54a305b9c51e4aa848b21489086a8cb72bca147ce211701818892847d2ac458fa2a97a44a52a388bbcd3))
(k 0x5ba8c7d))))
(b 126
(k 0x93a951284b4c1924d47bd51326d0111f4b9463e9360854dc8993a6d0128dea859a6df21e4d893cdcdf41d468fbdc0ab8c9eacd4782c52683b355a1ad36405073dcf94450b51a2eef)
(b 118
(k 0x891264ac0c632c4d335c46447cf24391e4f92a69c3c55c5d9aef0fe518892adf61748927c612adea778fa6b82e90af5224ef35cab40421d2a6b94645a024fbe61edf)
(b 144
k0
(b 178
(k 0x43d36f918251a0285bbd192ac833b4f504726d024492a649da08f37c2d1d3e4325461f236b24714a51ef73eced6b81f6f744a5a9b324751ac1372d4091264a8cd72adbe9f)
(k 0x444ef3b4c140c9b47cf50d64d81f66ef93d50142d3151a3edf)))))))),
(b 166
(b 97
(b 114
(k 0x2665b1360a7d4a5091743c5f22e8253ea640ab237c94b5152d2b51f2450d14ba2a2ef98281160a910a2a44a926e66f94a50b8ca1285)
(b 122
(k 0x42de30945d0548cf91e24788f20c8b4c8debd1dcfb09b1f65e1f6465f89b1ccbf1f62e264bf1f61693)
(b 118
(b 186
(k 0x235767cc15193ec3e8e6358de38a420d68d1cc7d5d8fc879569783d1759a12a997c99ce7)
(k 0x12943cab37c6b28cf128e1bf479791693893d9443a32a6d1dfefb13f498d63791e264933c4f94590f231f6a1a568791617b3347c933fc8faba460d68d2145d2fc953e68e0fb591768d255292fe4f05))
(b 112
(k 0x116319064cb7c26536918fa4584c9f616930f133a4e3ea0e47936bd)
(b 117
(k 0x850d64a52349d1e5daf4973ec5b11e3390a4886b5fa4c2e94923d7e6f8ea8b)
(k 0x4cbfd0f7ca6d292f41f6b2948fb45c7d83a991f5f29312966a2e0a6573c4c548cdf22df626c8d37cf920e8ba4ecd484bb2428ba4e4587d35af60aa9))))))
(b 117
(k 0x83be5495e97e8f0d6549225182b50e6b4996a8b994a508b439be2ea0a5282151687295337c92695)
(b 112
(k 0x12e9939c649e2a52342a60a78af42d5325d873cbcf9235364597a52b7c425764c8f137846532974a4e74997a2124c9f54b0b)
(b 122
(k 0x37d1a9b42c49a54a51174d9ce4992e22ef91f6df3c55a99)
(k 0x4bdfe66a6c1fe8f264e74a55e82895528e25c92e0652dd1d0f45c55dfe8ba1e9b2e4214fa5c92a46c14e70169941e45baa9f53210e52be5054a50a25f0545d2938c655a93)))))
(b 165
(b 122
(k 0x5d1c4166168d134af2b4b92ac555176f936099839748d45d553ecad6491f41c5d2ad4937d175ea2410782a3f3974a9208996c1df284a4e95)
(b 172
(k 0x96be5494842369b7c846a4cfd49cab0c9469f2898bab415a5d449be2455674a16519f2c5)
(b 177
(k 0x2b6a626bfc3fcad2ec5c64ca4e92f45185eaacc9449d21be895692a8d)
(k 0x7ca5447df27f83fca57ca257a3aaacc51275e95a047dfef95291a47926892e4950f97fa2e5292aad55c8c2165d3fcf926c7ca3e93a2e48a554a47946136a56284aa427cbfc3d9567cc5d5ac1))))
(b 160
(k 0xc53fd552fcb50bf2ad5b1742c9310b3160e26cbf7f9565acb46f89b2ac937fa165a83ead56f4bc999825a956ad8bc6411ac14a55a97a165a81ee5e84ab4b542dbe6488c956a1a4e4692aad42e2f0f)
(b 161
(b 186
(k 0x232b51f4b923252842d19a29ec975aa54256862557e5c9560593da54651f632ad)
(k 0xad06fd5cf649a8e8599a52842e7efb5ac7cc11054cd0b2acb93e5194982c52a6fab50b7d82b56a952e4b12ad9b0f2161f5331c49749855af55307))
(b 164
(b 174
(k 0xaf0fb2f50e4581ed53053343e5365497efb568176a72552a2419a8f5e94aab11e3d8e23e85f917575694a4a887544276ad7da0a3e8f6a5afc10b575695e54a43192953693)
(k 0x4dcbd051f2cd48d27294a928c8783ea4e35a9ea90979f48d4494687c960a7c8ad20a8788f559768926d9abd))
(b 172
(k 0x163434bd0f0532248555b1419a9987936b52eca32ae10af91944d559fa5a80bb4d87a7f774bc3e5fe6492297a3f478c97e01f5127b7ea35494e4bf47cb10b7d2cf6559628fc662ead)
(b 174
k0
(b 171
(k 0x1191dd2f15b0f05ec1d12a92d42b5128fa0e4d98acd)
(k 0x464b50835a88d147609ed1d334b156937172f44c98a5e93651d090091c2a27273b84a522465aa559a929ecab2c428e91a527b4495646a155b0f)))))))))⟩,
⟨(b 120
(b 103
(b 101
(k 0x6f1090c511d492852691741ecab14469a6a6aa4aba72a827c87bc04e92be7a4d)
(b 106
(k 0x7f99c5f1e46b1ed090791564e3daae93132468f62e9b63a9dc74a4a26a7b3e4b212e7b3e4791d4824d071455a2691f22e90e3a8432bd1a6d8d25b)
(k 0x202ff39cf53ed1b0ff90a329aa6269098c0da285976699ae6d9ee5a880ba5fe87)))
(b 106
(k 0x1ec363a97a4d1dcd324c16c723a8b20fcbd24c396aaf9274ca9903a9c44d728d235abc266aa3a9a210f551e45a8f2d127cb23483ca02a3b44b52bc8213e3ca64e227ce91ac791d44050ebd2bc9a8d)
(b 94
(k 0x2c836ba52e32aac711e49f2740de749353e5ea3432832af4872d9267aa64202949946d17556389261f6ab46cf94347f2f47fb4c0a2e79e9ea94a6a92a1b0b2693291)
(k 0x4ba1c931c4438ca558f22f48749d3526a3436880b447f24c71329a62e83dd353d5055f27d273ad351f280a1ad13949a91))))
(b 110
(b 106
(k 0x3d5f67ba1ceb1ec469327c9d6c1)
(k 0x42c6f304f7275490225ef295592a0bef72b542c517e4892a1157ba2439cde7b9822698a95509e6eb12234882244b5418f279976508b2388739bd2a4c81f8be34be4a144a34b9))
(b 125
(b 111
(k 0x1c4f3134b921c1d771535594c46912afa698c27d2ac21cb6135363b8d6859561b45513451265262164d2acf695)
(k 0xf326440cfa449e69307b8191a951724b90e579124c91a10ef94a9a6ad04d25d7a7992a04d4b9cc834690e69aac465d66990e7d8a3becd31a61fb9d332f64e2e27ca54bd18cf70f7339d649bcd5e9b))
(b 105
(b 118
(k 0xfa7d8ee379743e8e2794d4405f68709b338de1ecb6468be39a54e5)
(b 122
(k 0x73bfd1542d1f087468ff4d8f63ee3e1eda61ed1f858de5b)
(k 0x2263efd08d8e63f448be79a54e94d51942ce535c9122a8f8f616c1c4ea368f63b8a29321d2a42c485263fcf555030c2d263fc5512a11f49d)))
(b 160
(b 111
(k 0x1ca7d2acbf0db1bebe9535c891264a8d63bc2d29092bfc9a1f9823793a7b9253dd1209aeb504ab225253d52a85974255fe60a863793a4990924e4e1d6f71ec611bc9d729ae1473ea4e1671)
(b 117
(k 0x34d06e9126418de40d0b3948d3d93a91)
(k 0x1741ed123892e49834c672698c931a6729ed2260833a4c5d0d37f9a2608fe7b4a8dead42c9d13a7f91a80a1a69a160d29b274e27484ac0c9b3fd0d21ae535cf6af)))
(k 0x44a6c911a67fd44fd206af25c254ff34ea27e89134e165caacb53ec9d)))))),
⟨(b 176
(b 90
(b 174
(k 0x4248b154ed1f239a550b0aa45abc1d5e29baae7c825185da6dc841e69e11e859f5c2869db11)
(k 0x1574dc1552f3862277846bb4951e46d465f2155e2c113f55dda708da77a6ea6a328295f231da8fa56a7a6215ee7354f93c416c379fbb6ce3542bcfa398aa41bb4fd39c6d4266f0b38cdb))
(b 98
(b 132
(k 0x2565b384ff254553f4f907d909aaef063154f2f1071154fa4692aed)
(k 0x85bbc3bc3f17e6e2ed264aa6247836e3698d6c9f3cc40a3c96f73c4630aa478ea1a80a0ba3e7b9268583cd8e6342cf91f92aff))
(b 154
(k 0x1f26a9bc479cc469f2ff)
(b 194
(k 0x889e2c13b5531da3992641c2d2f01fa167d4981fc452142c8f254b62f8fe398c739c8f1cc96ff)
(k 0x1cec12767387eff2627f92660a230b01c97c6d378736081f95509499fef71097fa0a979e63e5094c5110814f91a8db55ee4b)))))
(b 166
(k 0x2744366ef72ed1b09d36c2cb548c22dca5a95e2a8b6ff25e25872a2d097f9e28d8b69198c0965b9b93a2ae637fa4649a168d)
(b 151
(b 168
(k 0x5f4692612a7109f36a349325cdc0970d468e67888d23c8327e227cb6c25882c4557556369c9de08d60c44155830b43c5304e8e4e23f8d22a8a22b9b65a8b)
(k 0xf935c499e20f72f46df2ef38c11b3b3d9c628e9dd9d274ddde78c2d05))
(b 131
(b 183
(k 0x3fe16ed36cc144c5f4ad0d414fd10b78b8c256ed85a1282896133318ab8f53d0f0c72b435fee70469bc4b2d84691e5b2551b6d93a49836cb4753fd1b41516f7)
(b 99
(k 0x1093dc151938c3da167fbbc424b6f736c3fe524abc40952af9)
(b 92
(k 0x12b3dc2cfd3e4709da738a98fced4ad0d3dbfc1d516f7)
(k 0x1cd324a485a12609ce7ea0a98a54f122cf63a83db8cf93dcff498c12649331c7c0553dbb616849097ba9296a1a0c68b2652d116931da84a5a869edfe71))))
(b 121
(k 0x1e31f77c84fd0a8cacea0758cbc642ff4c4f73e41fe7d1fce7424f93de76e51ce78a1e8d9c272a161d47b39c9d1a4712346d36d1b1e495b95213e5fe7189f12c394fa4351b3aa2def11)
(k 0x631fc415de95394e136c309ae919da7b9768d8436a29ea16ff3dcdb70c447b8aa0ff7ea82989563e24cf72047b274c1435230c1899fedb3c62273)))))),
(b 168
(b 172
(k 0x18c4e61a7a9fa8aa228ea6cab2748f2027ea229ca1a55a0c1568e8ccbe4e8ce257114748ea570d2b91155d3f4053745d27474c69f)
(b 142
(k 0x34a6d4f09b27e6b172741d53e4193a8d8f25fadd01)
(k 0xbf1374fa927e9da41aad154349b08999906057a5ccd364c91e4e9463f8e68089b27d52d13148b90a419565496e7e98a16f1d089219a485085869aa572753ef5)))
(b 174
(b 147
(k 0x94c0d1d45d1508aa6df696c041d5361f5323c956153774f93b110479f6632b4a95f93a0ae389d48f2dc3ed1247922632753f0d)
(b 117
(k 0x4448f1b5794045d11d34bb455042a7e9e54831a15654793b29)
(k 0x4a53901c4b786a7d439ca920eb0d24b114057efb3f43f9224c96e398282fb31afc5d4a4b74d9421fab74eb2c2529f20c7f2529d8696e54b5ced)))
(b 156
(b 167
(k 0x878f69b3f4911fc832ac3462e3a93262936950759d96e42a3a1ab294d4b72161e7ea021124d18e2e9f)
(k 0x41cab086ca4a3819570f07b406064c95a4fa0ed12828e9d2504448891fe824193a3da3b395647d3462a0b997b451d075254b9afd04fd8691d5248eb44ab27d392fc5fc5e02fb))
(b 186
(k 0x13efb2ac55a749b1fc4893213e5b134692a4631f69b265621de7da7c1deb176a55012a4779728690d7da029b264f6d1)
(k 0x3ec1b5ea5ba064bd3b4fd037d952d1085559364fa022549b27c27e22b720281932a90954761a40e228abeda2b1)))))⟩⟩⟩⟩⟩

private theorem closed0 : ClosedState 279 (0x20800300000000000000000000000000000000, 0x40000000000000000000000000000000400c8000000000000000000000000000000000) :=
(b 145
(b 166
(b 106
worker0.2.2.2.1
(b 134
worker0.2.2.2.2.1
worker0.1.1.1.1))
(b 154
(b 171
worker3.2.1.2.1
worker1.2.1.1.2)
(b 142
(b 168
worker0.2.2.1.1
worker2.1.2.1.1)
(b 134
worker0.2.2.2.2.2
(b 174
worker0.2.1.1.1
(b 126
worker2.2.2.2.2
worker3.1.2.1.1))))))
(b 133
(b 160
worker1.1.1.2.2
(b 140
worker2.2.1.1.1
(b 120
worker1.1.2.2.1
(b 110
worker0.1.2.1.2
worker2.1.1.2.1))))
(b 121
(b 160
(b 162
worker3.1.1.1.1
(b 122
worker1.2.2.2.2
(b 154
worker3.2.2.2.2.2
worker1.1.1.1.2)))
(b 140
worker0.1.1.1.2
(b 120
worker1.2.1.1.1
(b 175
worker1.2.2.2.1
(b 110
(b 190
worker0.2.1.2.1
worker0.2.1.1.2)
(b 105
worker1.1.2.1.2
worker3.2.1.2.2))))))
(b 151
(b 160
(b 162
worker0.1.2.2.1
worker2.1.2.2.2)
(b 165
(b 162
worker1.1.2.2.2
worker0.1.2.1.1)
(b 125
(b 162
worker2.1.2.1.2
worker3.2.2.1.1)
(b 120
worker2.2.2.1.1
(b 110
worker1.1.1.2.1
worker1.1.2.1.1)))))
(b 163
(b 142
(b 165
worker1.2.1.2.2
(b 186
worker3.2.2.2.1
worker2.1.1.2.2))
(b 118
worker2.1.1.1.2
(b 112
worker0.1.1.2.2
worker0.1.2.2.2)))
(b 175
(b 142
worker3.1.2.2.2
(b 154
worker3.1.2.1.2
(b 148
worker3.2.2.1.2
worker3.2.1.1.1)))
(b 103
(b 154
worker2.2.2.2.1
(b 142
worker2.2.1.1.2
(b 148
worker2.2.1.2.2
worker2.1.2.2.1)))
(b 97
(b 148
worker1.2.2.1.1
(b 142
worker2.2.2.1.2
worker3.1.1.1.2))
(b 91
(b 187
worker1.2.1.2.1
worker0.2.1.2.2)
worker0.1.1.2.1)))))))))

private theorem closed1 : ClosedState 279 (0x22000308000000000000000000000000000000, 0x40000000000000000000000000000000408c8000000000000000000000000000000000) :=
(b 142
(b 106
(b 168
worker0.2.2.1.2
worker3.1.2.2.1)
(b 112
worker3.2.2.2.2.1
worker3.1.1.2.1))
(b 122
worker2.1.1.1.1
(b 146
worker1.1.1.1.1
(b 154
worker3.2.1.1.2
(b 158
worker2.2.1.2.1
(b 166
worker1.2.2.1.2
worker3.1.1.2.2))))))

theorem result : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact close_prescribed hq (not_goal ha) closed0
  · exact close_prescribed hq (not_goal ha) closed1

end OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1.H2 :=
  OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2.result

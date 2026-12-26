import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2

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

private def cellTable : Nat := 0x21b0c85c2a130883c1a0b0481c0a03007fbf9fafc7dbe9f2f87bbd9eaf479bc9e2f077bb9daec75ba9d2e873b99cae471b89c2e06fb79badc6db69b2d86bb59aad469b49a2d067b399acc65b2992c863b198ac461b0982c05faf97abc5dae972b85bad96ab459ac962b057ab95aac552a14ea652a9146a250a813e9e4ea71369a4ca61269248a411a8c44a210e864220d047f3f1f4f87b3d1e4f0773b1d4e873391c4e06f371acd4693419ccc653218cc4613017cbc5d2e16cb4592c15cac552a14ca4512813c9c4d2612c94492411c8c452210c8441200fc7c3d1e0ec74391c0dc6c351a0cc6431180bc5c2d160ac54291409c4c251208c44211007c3c1d0e06c34190c05c2c150a04c24110803c1c0d058281208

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
private theorem worker0 : (((((ClosedState 279 (0x60008200400000000000000000000000000000, 0x40000000000000000000000000000010018d2110110100000000000000000000000000) ∧
ClosedState 279 (0x6000a200000000000000000000000000000000, 0x40000000000000000000000000000000008c0554450000000000000000000000000000)) ∧
(ClosedState 279 (0x100000860002200000000000000000000000000000000, 0x40000000000000000000000000000000008c8100000000000000000000000000000000) ∧
(ClosedState 279 (0x60008210000080000000000000000000000000, 0x40000000000000000000000000000000008c2100420000000000000000000000000000) ∧
ClosedState 279 (0x4060008200000000000000000000000000000000, 0x40000000000000000000000000000002028c2180420080000000000000000000000000)))) ∧
((ClosedState 279 (0x260008280000000000000000000000000000000, 0x40000000000000000000000000000000008c2100420080000000000000000000000000) ∧
ClosedState 279 (0x2060008200500000000000000000000000000000, 0x40000000000000000000000000000000008c2100000000000000000000000000000000)) ∧
(ClosedState 279 (0x2000000060800600000000000000000000000000000000, 0x40000000000000000000000000800800024c2182000080000000000000000000000000) ∧
(ClosedState 279 (0x460800200000000000000000000000000000000, 0x40000000000000000000000000000000024c2592010080000000000000000000000000) ∧
ClosedState 279 (0x6000a210000000000000000000000000000000, 0x40000000000000000000000000000000008c0104010000000000000000000000000000))))) ∧
(((ClosedState 279 (0x400060800200400000000000000000000000000000, 0x40000000000000000000000000800804024c2592000000000000000000000000000000) ∧
ClosedState 279 (0x20000060008200000000010000000000000000000000, 0x40000000000000000000000000010042008c2100420084000000000000000000000000)) ∧
(ClosedState 279 (0x80000060800210000000000000000000000000000000, 0x40000000000000000000000000000800024c2582000002000000000000000000000000) ∧
(ClosedState 279 (0x60800210000000000000000000000000000000, 0x40000000000000000000000820800800024c2582000000000000000000000000000000) ∧
ClosedState 279 (0x60008200000080000000000000000000000000, 0x40000000000000000000000000000000008c2114430000000000000000000000000000)))) ∧
((ClosedState 279 (0x860012200000000000000000000000000000000, 0x40000000000000000000000001100010008c8100000000000000000000000000000000) ∧
ClosedState 279 (0x2000000060008280020000000000000000000000000000, 0x40000000000000000000000000000000008c2100400000000000000000000000000000)) ∧
(ClosedState 279 (0x60800600000000000000000000000000000000, 0x40000000000000000000000820800800024c2182000000000000000000000000000000) ∧
(ClosedState 279 (0x60008200400100000000000000000000000000, 0x40000000000000000000000000000000018d2110110000000000000000000000000000) ∧
ClosedState 279 (0x1000060008200000000000000000000000000000000, 0x40000000000000000000000000000042008c21004a0084200800000000000000000000)))))) ∧
((((ClosedState 279 (0x60800200000000000000000000000000000000, 0x40000000000000000000000000000804024c2592400000000000000000000000000000) ∧
ClosedState 279 (0x60008200010080000000000000000000000000, 0x40000000000000000000000000000000008c2110420000000000000000000000000000)) ∧
(ClosedState 279 (0x20000060008200000000000000000000000000000000, 0x40000000000000000000000000010042008c2100420084010000000000000000000000) ∧
(ClosedState 279 (0x460800200000080000000000000000000000000, 0x40000000000000000000000000000000024c2592000000000000000000000000000000) ∧
ClosedState 279 (0x60008280500000000000000000000000000000, 0x40000000000000000000000000000020028c2100000000000000000000000000000000)))) ∧
((ClosedState 279 (0x80060800200100000000000000000000000000000, 0x40000000000000000000000000000004024c2592400000000000000000000000000000) ∧
ClosedState 279 (0x6000a200400000000000000000000000000000, 0x40000000000000000000000000000000008c0114010000000000000000000000000000)) ∧
(ClosedState 279 (0x4062008200000000000000000000000000000000, 0x40000000000000000000000000000002008c2180420080000000000000000000000000) ∧
(ClosedState 279 (0x1000060008200000004000000000000000000000000, 0x40000000000000000000000080200042008c2100420080000000000000000000000000) ∧
ClosedState 279 (0x80000060800200400000000000000000000000000000, 0x40000000000000000000000000004804024c2592000000000000000000000000000000))))) ∧
(((ClosedState 279 (0x80000060800600000000080000000000000000000000, 0x40000000000000000000000000000800024c2182000000000000000000000000000000) ∧
ClosedState 279 (0x1000060008200080000000000000000000000000000, 0x40000000000000000000000000000042008c2100420084200800000000000000000000)) ∧
(ClosedState 279 (0x2000400060800210000000000000000000000000000000, 0x40000000000000000000000000800800024c2582000000000000000000000000000000) ∧
(ClosedState 279 (0x60008204000080000000000000000000000000, 0x40000000000000000000000000000000008c2110430000000000000000000000000000) ∧
ClosedState 279 (0x80000060008280020000000000000000000000000000, 0x40000000000000000000000020000000008c2100400000000000000000000000000000)))) ∧
((ClosedState 279 (0x2000000060800600000080000000000000000000000000, 0x40000000000000000000000000800800024c2182000000000000000000000000000000) ∧
ClosedState 279 (0x80400060800200400000000000000000000000000000, 0x40000000000000000000000000000804024c2592000000000000000000000000000000)) ∧
(ClosedState 279 (0x6000a240000000000000000000000000000000, 0x40000000000000000000000000000000008c0114410000000000000000000000000000) ∧
(ClosedState 279 (0x62008200500000000000000000000000000000, 0x40000000000000000000000000000020008c2100000000000000000000000000000000) ∧
ClosedState 279 (0x80060800211000000000000000000000000000000, 0x40000000000000000000000000000000024c2582020000000000000000000000000000))))))) :=
⟨⟨⟨⟨⟨(b 160
(b 92
(b 146
(k 0x16748c7fccd3f09bac5864fd925a92929333253375e8cd324b508f7baf6ce9709fd1d5a5b8a925d862bd9a1aac35896a68d2ca38ed9d9472c4768af46af66630c58a64e92325aaf66e34647030bdb3854def3b9894717b6717a56cacd2567a3cfe525fcae84faccc4c1945a991da3d249d903a9d6c3957b679997f2be5a70a75dd475d2e56a52ce54ca9bfeb61ff67a48bd2faad4a44fd4e7e4a47f89f3dddb499d93b337539593b54e460dad13fc5b8ed44ac4b52f66f2527e92945918b59b9a2336764945a9dd7b1716a54c5ad9c5acfd2b64977036775e854b0c294a9a86b695b245091abd7b84cabd1312244ecf49284aac5d9a2a47bb4495aa6285a210d320c57b2b73f58b24b51315086d46af5db2f)
(b 106
(b 176
(k 0x7f2bc2eed244464b34c28cf88bb4bf2f17630a772782990cfe0a79d57c246885eccddb1702376947132f7ab9a2d910a23c20ed22311e5a4c652d07a90837b9dca696c9e2447b94c67a0d113f82598c2980b88d04c2c255ea529aba85071775b48b4dd454cbad271b8b2a62a7694263225ef7ae88f3a08c295da3b66e750a594a44a99533e8a501671a49599bbdf0a25f492c3091b266e5f5d35b4d08f7b957c58e252dd5063346cccccabde2297)
(k 0x504a092594d8481cdc48824e5b69c894149454c0ca3a96c33b12fc8884e4652918a9cec9dc96c230a479bd649bc5cb486f2782f59247338672d88302f99f225b2bf0a294a3d9ec3450d199a6e9790f2c73f4946c8cf529534bccd2b30a42423ca6ef2f4ddda21433bb484975ce92fc297cd28091197b88f3a5670a2f506971be429535885ec270aa59d96113eed25f378b84f96ccec2483a2d249b977195bfd0450d349f95997d2481cddda504527133334b2f2c2accb62e5a49b989ac881cfed32d282366eea4cce8b11))
(b 96
(k 0xdf2aad919a6acbca4923aac247485ed26662a755978df2266f59212296c24fc4259a958bb30b3797e26aa2f411eaa2ec689854cb36126797c979552aaf78499e75a5caa94584a969259c2fcbca29ec6fa948397d61693098ecec2ab255895f8788d1d65e25f2984909212976885293c97293095e89967bb46f937aa97928a76d243b57b119989d945a4b3487b7e4637c2edbe4dd9b5517b119789fcecbecbe3b1719225d761ec5db668a1b25e93d462eabb75947313532ea1c4d2102f7ced253f848a52c59e36436468cbe47550b53da8c1d65ecf1ee48e762c72368c259b31)
(k 0x2dc06f4975aecb528e51c328973ba85eebd142354acaf54b1719a4dc5db7c7bc74958aaa14bf819d8bd0ce25f0b4926f1116a0bd7adf27e3de4654ca4bde5e494a9c8e6f55ac8a50f75e9bf632466165e5266ed527e84bfc9f93b8e93b918a1167b4dbc9fc3c54ed3232ce4fe93519787b8f7b3cbe6f55a29092565ecec508bd848ae897a4d54abcae5ef72562477d7fb6662c92624dd3211b2f42488a5d564cc2d67d979371816fcbc63532770726e29309213bb0c9312a67d6c8bba3d12514a4cce5f3f589092cf4530a25f09a2d24a38a9d6e5e35497a8dee6061f5514a5261edf19e20db24a545978d184a2f315b8ff26eb10fa46cbd0f5a88f2aa971eea333a3ddbe3deaa45e22372aa524bf933a49339b9a60623b3f8b9552922316a559788b52d145193b8487128a55979378b88b1076152cc57aed))))
(b 100
(b 122
(k 0x28abd1372f889ac8351ef3726f538192b2ef37929858bc843051e2f5325084caf44fb3425676b53489baf49dc945ec5c5a8a1668b55ecbd230117a22ec14c8bb748912069925ee91822560625612bd668bd4ed6aaf24a4766695a5e17a8f9d92516b492332b908b52ee2ea508ea44419229913745ca541ad57aed0997b8996c9450b35b1233728b1714a29523494186ca6413c913aac4958b17ba951e1ec4be270112f6abdd42c3)
(k 0x17695162ed2d21fd863b43b6c7530bda3c1e1229632f716d9498d1863b2576d7b8c95db642464624468c5dd225e4dd22cd30aa57b84c9a44fe1ec907f618695da95b24a4a9c3ca993b84a5ef776a0c2f4d2514e3cbd4a132bd252b111f0311ed57691722e45e6e2c62d45c9d92ba3a970e450455293f818b22931914722ca51e256a550a2f7114a3a62e1ccd68c94994d144c5ee4ee064cc5ecde52ed5695b0ffadccc2ed5e2edff3f0c947c8c94847b0dee14a775dcbd176c92f1a22672fcd9646f3644292f5e89568bdcb395b928992465e2ee2ee904bcef4925e6b57c0cd566c0497901748a2d1c9da5617ae99fc055a34456c0c4c57af7355da4fc29576b5206996c92f12f4188374b245d8752eceeaf12f9484fd24a15dc059b1d))
(b 122
(k 0x6f17a4bd9b552ab092765567e27f411eebd99937909551372fb365e771794584acfc9f9f45eba45ead45eb36aa17b011c997de4de3533b3532f848e8b0583122cd2023b4f2c0402276cd319bcc693fba93f7698dadd043364645c9f99b2f4aeeb5504ac8e77093b8cd0995e8d966d546c8898b93b101bce344f9120be492fac9bc489039993b97c24cf49192608bd5a8bd2b661692b0cee1329052c056248c8bcfcff4ecab83ed245da867f2f6489928f4d222b52764ed773f6090906b3f3957a45c45e76bd0994ee928bcbd9b1d)
(b 164
(k 0xb117b3f0eab53a43a881c45626a9317b9d257162305a23dd7a679ac265a23b45ab665e15a8b5e9d32925e4a85e9ad5a2f5ca27ed947a4c8096f27f01568bd728ff28a6f6caec9792f819aa1cf017486aaf414ec23b96180ba4ae1d4d525f0328a59e02e9949310ee59f36514de6cc046cb3c68c257611c74a5e8897c4a95d3a92f42a3d26cd)
(k 0x554849095d8d92eb7d177092bd24358f75da5ce6afa2be978bda3bdca3b66123659f2921e33dda618f79893312aed206cd12ba928a9ad849792f5d945177318793381b6425e62f7a492f126f7ac89ba6467b0c76d643652f3194c442f8bd1d2cd358cd15a5f2c2474992f2eb315d866bdc4597c668ad334be9319a488e9569ac9f95b98aeef23342fb3c668d93dd567718da68cf378eb4598d7487baf44592f42ba59a5716a12ebd669335889d89112f8d97b35ee28a5165ecd749aa6b12f669624ddaa748c317a1226797b35ee7f1163dc19de6aa5f4de3359e14c66d0466aaca09bcee3644cb34ce4d47119b2f4baee923446ccbc56af46c96a4bd9aab28e30cbd2d947ad8d99788f32447af5da970fa23d867489766b3e5301)))))
(b 164
(b 96
(b 145
(k 0x4444c52f88a9c645662b54f2314e34566d52ce27d664955ae914e0b374a5ec94f95b88b7c6893b4a9da4be2251ca3cc656bb)
(b 166
(k 0x50c74c8c3459a345d33b1be34576635517b8df0ae1dda2cd94cbcb7941b192fa8d1c52e524cc93ca4ae3251a5897a13391ddda23343ab7c639496fca4c38bd334a5bb8cd68bde5e4cc5995ac2ba54d17b60c2e8f5d2862aecdac8c75897a48da255e763dc56a84c737ce52deb3a3c1c468abcbed61b27d12f7b8b349b35a22b46fad68f2b)
(k 0x44b2442b3459b1c64b7c6890314a4fccab3beaec1a93b326ce2a6ae2f54a166bda3859a05a2f72b24c4f656456cedee9394718f670c7a8cbc15b71c2d2e0251d03a293b52ca39679dcbca387364d65bf2926645e8294b064c453e34599314ceef5117adf0a284bc6a9eb34127e59e665de8698ca5d255c7bc9498ca4d1b594916f3f17727246e714e095765dcbd7b8a114e2ed42f731cdbace0f31a3815e7ead3344889914ac91a2cd2cebd7b8a2d9c66d2652a711e6385ebdd4eb128e34452af54e23c9fcc45e9524ca9dda17aa72929959859d9d9abb1325f6ee609415889f5a977668cd1633f5eb7e762c45ab7c668bd7693f2aacd9d8a72a33f98bdc9f82b5be2e556761eeed98aecae94b9f8c9a78a5bb67698ca65f09)))
(k 0x80a4448aec17b01b3bdc639814792f28f4ba094714b07989711014bb1d93291ee2f498d1c2b54a59cec1ce9e1433f488bd52cbe021ab4917b3b8b95173bac9796b14e21d8f3b2ab2f648bd4fc5398583941b38f717b4711eb19fceca8951b38739fcbdda4bc51def51505ce48c5e91e5f6fe738adbdd4b471ee4ecabbde5e2940eea15dbb68f3f98c24668cd16aabdae5e2d5a240c5d8a17bcc68e5ac27dbf3b30a42f46286fe216bb47967472fe2970147852ab5668bba60e3a569176636d3811be4bed2344a5a5c978df9dda7221be5a59abb21729c0a7c44d4b94d04978df9d8df5a9033259a63d4774d46932128a2453e12367a0a62526423648c96f4faccad6482ef4953ccddaff14a32464af44c57a2637d34429d7b3b76c25ef25))
(b 172
(k 0x30c95841b0c5b587097689f50c50de4a1943858c3a7db4618c3c8891bccdca78bbd3e5e76d2642df15e0be91909372b6345874f29e4bcada3e12ed08fa19659bc86f253c84abcb293f84b2487846c251685bb42c801c88a12f864a44c988d9dac51ec3b6b1cc88b4e451e4cc35cec85d0eda2c4a5d94a9da458d666e36461bb4bbcbe9217a8f08945d6c99b542da23e6e4563e34639912c92353d4250c2259258b1d1f71133636da859a32ef6da192fa492f9bc85d301)
(b 179
(k 0xc72b3550d630d065556618f8d80cd47b9015993598949da8b309163cd6f2554619d301b2843b1ca49551aa35bba6ab38c834af464d7b59202b12760d6ee52696c36fc84595d22033b2b4b28b19db1e46ff)
(b 137
(k 0x32464b1caa89164868b1c80d560f2f18e18f55a790b2db3f11653cbdda5b453d26767383b56255d4b530abd45db3b17a22d8e2054f2f98c24538d127f0b63a7622cbba9dda325ce5a4b8b3ca9c2463c6453507552b73598c3c4d57a59907588ad132df11964acd4a29331768c714ab3688a4cee063a466b7cacc046394d59d54748d166d2441868a0ea22d69aa0ef331978c92634b30e74d0e1721)
(k 0x22f7916231e77090b591bfc355da26643daaed216e941873c649089173ba42574f61885c3ce914a29eb14fc66434913e3b50936a6d63253e67215892f26a2b6434f42dd224487bb495a95ab315995b4bc2f2b37488f52606266b18cc8448bfe021da6b0d65a64242dda23d876d24227cb2a45d217e33010ed8190f1874f10b76c850643c90ac4a7ba523792d25a4d60fe8312354c26f2356a2123098ccc58e3b453d661870f76d240c2eda697d8c8c73fc6ae34ed84cc484a6217dda2cdcf551663fe5f015392318e20d8627e912b6c376c249d89f30ddb0f1525e5496186197c6ad253e25f7929e8f2763a65f4948c85bf53)))))),
(b 110
(b 144
(k 0x25b3f28a8091127e25b5bac89553c3cadca5ea1dc4bddd1990a4c595929285acb4628695ab261e4c6324b54118b2f8badc51891538a722e29eee7916a816285511ec924562c312122eb78c929242283375bc64d22dc878b744ad4a9929112b79bc648793b24ab7a088994a9d9240440ad4a75792925e25f338ba9dea4a49d850afe1e930e25490f50a9c8c853a4d46c561b44579414f937909192ca5967717484fe414f52222ef01998ab30e33410758cca54e5c44653e45d6f410eb291374fc8576cd)
(b 136
(b 127
(b 172
(k 0x2bc83945908c3b2a2c5d6427727d354449ec945a965288a324b01223274389bc457a3161e28c88c04a28eb8926e82a4ebd28a58e4f2143cde1628b19c259fc87abc2db21459dc28d7a9f125bca1d077d13e93a6a4ed0761897c4447c8602277132a3112c3215189f17b2128ac34d48e28c5186c8398c4960ec315f3511e4954e1729106ea34fd94b79113e2768f11388887bcd950644c89a2d865966a22c5d847285168714222d628f222a7809651379dc4c31c84978b28ce6f1151da4809652c2672cb6915e595468098193eb516414bac9cb296593a2c619df324c439d9453b0c2ba8eba58c53a8c618fe2c35b53829eb47343d94b1c05278899b14f90c042871ac392d04588ad61890cdd46644509139aa2cc29139aa8c51b0cfe2d489a8c2fe64c29dc519b180a2c4decb1129f25439634944dd7a5cc4cb3c3d3f2d)
(b 158
(k 0x12743c6360217b1351cbc1bd466765b3524e879134b66a634ad935c6cb65e7725a24cd4d965e49498a832fbca1c1a6666253126e636caaac949b937abc9e822d4a0925aac04bba1c6368212ed2c91650f98db4a8e5ea7)
(b 168
(k 0x21f3f45c4fe2f3b12a5c94210eb1216b9285062ee554ed5a25a21e133f48d4c4885adfe2e24c49de42cd964337)
(b 170
(k 0xc92cb371661befa07367a0a129114185a12ad0a382a0ca389aac6a69b8b12c73d5455a2a277584b0ab49acdd4533d642ac4399c9a867478b13b8a38b9b393d0f5327745243374893b1261dcfe1dc27e9d0e9156ce44595d19b535152245d3b56a6ea7)
(k 0xeec515a55449dc68a246a6b7056d5e7f3912a0f32d12a0e32d9ba457a2769526b3726b315893b20a10fa79bcb451cbd73132722ed3e564999599f8b5a7c249f8b2aeecf3b5065a41c2ee273b9894f2ec3bd866a3145a9d45c58a9f9793f2ab2f2b256422d2ab7b2cd4989519acee6f172a644d760b3b8aee66978a09cd5d9b8569855dd3ca98616deb35dcc49dd85451165170a69ebb37b49710bb4188b166bbc08ab4252d1b96510622f630514559aec9e30b6120b7133a1c9882cc8b41a9969c2931282646d3379a9fca2945b092fb8abdf224d4510e24c49a1d6aad2da55ec21666e9122e614c65b54b17343ae498a35669aaee7321)))))
(k 0x1292121860a2f45b88baccc2952a5762558b3125e5a5270cf172531182929166166873fc845bc5d76b52524a54681b0c4ce62147054c4b4cbe224144491198cce2e4164e4464a25482cec9dc1c9b92bc58ad887b4d969e2670564c452594a9c9f875998b153848cc4bbc4499c5c5ac860a131bbac49690b9c8a912ab1a9a0c8ba8e85ab429e2e85c461e49c5a95e539d4979573b931438d13fc95c3c64cbd4f11628a72b64b67e116bf53a169321e2058ac334e2d52a62d8aa39532b78b85ac652d912625e9bafe2226e5065e4de53119989badc2556e256728889590ccc979639ba164be43295d8b326f35256604c1b255f94c443f9454f89327d299bc860a2fc94c9d251262b92d3b96926f2d94c8606cd))
(b 127
(b 166
(k 0x157276bd0df092824de4a2829182aac37a4c80892c666e28e52c322e55e6e5c49bca4b89712faee8254caecdcd09ac4bca427966bb98819e9f3b16660439ceebb378296d1236121645e9ead29f291865860254e322ae9120a97b2cde4a872ae3b848cdd6621c43eb4122ada0acea621c8bc1496d870a4c4abd845597b58d23379a929157012ae4de5e9105e52f01a99b9b095712f4fb2a1e4a7f2524149bac4de244bc9ac48a9f292fa58506bb1464ee8b05438912af37558ad31586af)
(k 0x23a4de4b3b25e44e5a4745163a246333b2630f5bd64989018b85c6633b8c89bc5e4ac323a122b3d6917b8937928bd19559a1c5191da2ae499a1e8ea4ac92ca4de66929652bab2dbd7d14f458ec053e2c24966f175593116599c5c9bc9587411222be0a8794f126beab44195f452b29685bb260a2c67fb2cde2e2ac9bcec989535bb26333513f64821eb2c98c9652722cb67a2ccd314d62e244b2951b3a1c256ce9f96c24438b2c2d314ed7243c849195b8d14fdb468c14989622ed6e4653ec54dd924c487b248cced864ddcd6443497d2e341a38b1ab66f0b2e21fc50dc50e5ed674fc760329))
(k 0x18ab72120b556a24bb176c55b956c926a464246175b126c594c048292910b35a1d6249c84488b1ad8af24a7562b0c25632242bb1354acdc9b919458895a85ac8576878b88ed1c27e43198087f09e286b68b2d4a7578b51295b88cadd3e890955b9194faec5053e45e1294a9d922f454a9c1d457ca6762148ca053ec561b44618b99d8adca602042a7e2ec926319216326b64ee6f295384fca48bc244dc4accd3f215d9590758bcd45b8754fa27414a45153e25d260ea919bc860acd))))
(b 136
(b 119
(b 106
(k 0x2745ca8c4cb249f91399ac44ae1a17f2b28297cce22c52824ae5e315332da3258b2b8893f27f391460ea9d5fcac5f8b1a99012c749a0d1e1618c278a75194949c8b5fa745288fa3ac627290ad539474ea5a1f4949d420cb34ea943e89d52b1434ad57e25b4515d95ca458e532707995c454616a69256a712b5293f3cb15922cc949dc9cabd47075a3c4d630f)
(k 0x49d141cd5649c44bb9318893f9eac4938af8a897abd177e92f14f2b13129e575129b3388b1422e5a276624ae1a4ac9aa4cab8a9358b95345cc48a3a4ccc499572b88c14b288b2227325e5265a226574511727558ad1524b4eea5292b7088cb60a99518ab0aea5314b15985ce8b2b257392732d1672749c3c448a3c14ea1c45aa261e2d5a23fc3a87d44c4cb3a6643e7f054c905458b525e4f16a8b334538914592f8a88b1175d87d6c9a8c52d61f3f1639fa56a3c2d2729))
(b 115
(b 104
(k 0x51c44889466f11151dbc27e2a536229b15e5a5462f4509d489a6451a2495222436567db791106f3a9134ca8c5e9134cb0f0a4544a88b508faa326624f4b95a0e3232b86822f0a7189b0cb492fad8692567db78a12275b96a4d3b2925a998a08c394e2e564ae5e4a64e4ac97c444ed872986857cccada4c3aa8e2a4b49ba6e2ec516149a5e5c67649ca3cbc9486766cae1b032624aeca4466a4464e13f2d25711222446b72926e20d6a4459b3549d264ac41ad44481a4ea1d4aa64446d21dcb4c465256e4ea75192711786c4495a7d670513726b05948cd0a334a9e564d53912b2c845a566eff06222ce6af18a9310626f95a2897132879ac162a16443b043a9c4a7a24828a35388b34a549588926a8798a949a94f26a4d66e672c60ababa79365209a5599a66264d49ea4c4ccdeaf28313131ba897262879ac162ebb)
(k 0x4947c888c1d66e915e64946a740c8392986a2e147332e32f2532b88b14a08a098e261064ee029d26e9528ea510e12e4d136af40890ced52e9102c31024bc4ae2c41256a5889058ba9d8a26d2d09b13f05aba549d88397c044b820e67494d894cee0212b37d254e2674516b3582c544a857c56662be5e95c443a44dccd2a09b99a55871784ca4eb653c8288390d5d3a97c5d9a32464cbc43935256928389550438af6765de5e95c4c889355793d498999c57a28c43cc45ececa7cd60b1715e4c4334fe479c87f266af7c9052669920ab507ea4ba50e4cc4cc152b1325f1d29520a714bc8566bb))
(b 113
(b 106
(k 0x127192ad4dc5792b97c4480aec4293962976316125045ea9e233324e4de22176c52cf2d1e5378ba1285ba4978bf93a4b0311e4f57e59e4e61d2f2c737888a12c749142628754eafe1729)
(k 0x4d96149c544e89f27abd4d91113e286229d106af5592722a9f25f1149b1427c49d165e93927858a72024de6a9b202ab27a979639ba4e2b0325625cad93997c345aa6f1119b95c2d27291119a9371cd2755917133bac541d5233510db39659b8b59fca5264ad670527e27e564cc99cbc8592b9ba5f298891116794c044bafc88a9cad84eabc81af6664c43257b330c534cbc1a58b2b21e6c9f8a4abe664c66e5265e4c4a4c0672959bc9f9379790914e4ee92bd9989f959269b17e4dd6f2d2522dca7554c625c4fadd264a498a5c5aade6b058a89cceca0d5c4e526276932fb09b88a0d5cb7d9d3a2fd67332ee506af31266586725bcd53725a13d80b16de9bcbe2e3a5511410b7d5cfe4780ce418b2f80ca4a8a0a325661268b13a97a7c81ace029726e2549bcedd24053b99895166555275782be642bb))
(k 0x1271299cb14b315e29e1e88898cdcc50915eace42bb))))
(b 119
(k 0x2d451e03192423f495afe1e20ca3a3ca38b98988357a1ca7a8cb79219989350e170125f070adc3ca4c2e8a4ad13a7afe529d0979490ba38b524f474988f2ae51e164d129479de4224c1f64285ca55e294a994f94a3c949f626b124a25f1329f2526244eb7293e92912956d74a0c951e51498ca64ea707798907166b60fc899a494c8490852a5e627712e11d4a1c522afa49012434122731939271293b92989cc4246a628f29a4c851ebb2422033917f4725f21949191024a65f217e843a7490ae49092180a0576c5)
(k 0xe3190ee4bd0a579170e2a54dd7aa725229497a149f9c87990b144f8fd4984fc048c92b25f0194a7441aae3c82a6433780ba54221ea107d4e9533b2530115b277371f653070e24acfa42438ca532c9539371761775710245e924a6764db094153a1c4a54f070a99b8a95d96e4954e4a55e46490ca53f01629452a69496113f453f41f459c2985a2ca53b0f11741a6643ca194a9c8ba52c55fb444e521b085167621683175390118aa35d884cce7a5045c6df2f4d49dcdc8bc9c45e03252764de8213ea33cc4c3f54626e9126efd192bb4b89d24d5f217494f12168a748998b3b15d9b8c585a8c97a170128a27616bf3265245c4de42a31219bb24858c59fa430126a68868f3ece146a79bcee32cd))))⟩,
⟨(b 132
(b 172
(b 110
(k 0x35c43833656825f4b635d06b32bb271ae2d5674525e57446d8c6bd1c439978508d5a88f7a88f5b8bb43e55662dc43b5e8a23ca9cde322a72f16b3f2334793ae4a0b0a50483ba8a8a1e8aaf1692e251e0f7d749637a84bacc59ae56f0113f9b8d7122772e55a134112b3a9ab5c22ba5919619572b325c5ca85d258d8ac3)
(b 159
(k 0x2e4baa0c6e8996c99a24451d72e91222ed729d11929b64e165acc5d9962c45da0eea4fd47938b98cb5c598d96583e8b1598e150b757e2959aeb25e20cee2b5f236ccb15ae15984584d48b74b7b857e122ad12f48a759ac3)
(b 173
(k 0x14138e32e8da085056763c8daca4e6c808c3a4991b5e9cc88ad123c7145c8ae72632ea2274b1b0d7f531962455a173751239f6cd1cae95d34f63b896134e7b3d4a48c52329db1e46d65cd8ba3cfc5c993cb89112393b586e99348d14cfd76e63646be7c6b993b69a5a4951c8ae45c9736c8c32db955699162b76df2f27e534aea5f523ac61566cb086acd5a3858ac33e8eba89634f424587751c286e941eeeb810e161d757f5f)
(k 0x404a2d3c23dba2e5ae14b8d32d873f28a5b45fd4cafc342fdba335875d9795d1af45a78cd17eb5282196b3c898da4dbcb9d75079fabc6587b466be57cb7ba66e3a4a1a0232dd67f186915769e2fc80dbc7596f809fc3755a32d8b1918b079f846b74b589d0b8dbdd67fafd0ca795a32dd3370cb3d8c5758c2d14c2aea7fb78669eeba5160f3f57d8c5f8b90a1c6acc50afd8622c50aec7aa1a97acc9f84c96f2df63489dc93a155ac36e88f232f90eebf1d6c529e2d65e172a14e810d22b974acd962fc5fc04c6877628f565acc598a2a44eebb6c8a11423b0b942aa48cc9daf47))))
(b 175
(k 0x534d7272335875310aeb29a2fdd62fc5faac59b2c59b5ee20b355bd4a2b5d8e2dedd0cb6eaae731116a32d225accdd4d72aa93f0b9a5d4e8f2720235e8a54c2cd8745b89690b3b7d1413771d4d74b4d45d6374c98ddb7993bbd14122bf569735abae1e52ca98a9afeba33462de696eb18a35e8af5536232b1861bab319a3769ac3b78b92aa5994d2f77da4dbd761af4917bb7d36225366e5cc6eacc6590d48b6461b35d713)
(b 157
(k 0xcd364771d625b6f668c3658b36ba84bb8ad749592b2ab15ac38097f7ab1c758a4d645fdc6deaf15a4b6aa5348cd7e72bfcdc6589daf861c9c93b5cdd5685f78f2d18f276cd1c376e25aca5dc55e1674ba385ae2d8e2e3599c8c3163568cd52a8461b1e333f28e15ebfaf8b551caed7f2a2ba2d67edd15ecb16a6eb5ee2166cb2a7031ae2fdbaad28ad97a8b511a2477f6f1877f17f472bb5fa08ad36503a6cad4f)
(k 0xb514b748b56bd4c6bb7459a6ecb19635cdd5694913ab35d9072eeab32e6f1329651c5be7f456b9632ba31ee34b15f3f15a35e8b476194b14765dc4a3cfdd6244c8dbca9cfcafa8657e6e15a7b9fd8c42a7f551865f5ae1dd9747067c897148a6ec78c9072ff4b2f266470b5d1963cfc748e9ab94bb1a9235d1952e7f47938c31861d6a159d3cb086655ab3a78ccab66f0726e51ec7492d75d2be51f1651ed73f898ad0a2b0c59e4edf712aa10146dbf262cd7eb7326d716d166bfb7d7c818e1af88d29240d677715b5fb7c4e5741))))
(b 112
(b 118
(k 0xbf0b7afd42dd1ba0af59cfe5218e8d8c8bb0ea2e8b36ecbc59d3e8eb515e15f6f23c67db45c89957acc9fc9e522cc89ae63244c47bac23d72bba3b646c9190be7f2bc16677b4aed72e9)
(k 0x17125225606db3e47c888ca4bfa6cfa122c3322eb478c793b64759474882caec48a5606244199dc7a96d3ab30af75b1416721aa89161897a759e46461d2c5a6e246652330b39496c50894ae5b2cf6d9192532113a6cc4dd7812424859e2466a51e4e187632e2546532109d29d8713758c3223271359390f27327a985ab0c3bace522cd7654622f5059c4e52738a8a1ca896361ca642ebb9afc81911899131eb512273d9a9130eb4e91346c0cbb8b3a993743ba64249c93d8cd285fdfc9cb664f5327c59859bd64293aec90bae8f5716649c88a2735a8889d067a5c4b8d06323a45896a74a442ce26bb33e8ccde8e54c678dda8cbc3870737142899536381753af9b1cfcb79c7488f5187131a2e91f2c5b18c52c69d5c9bb4794c1c61911599f244dd65bc4dd66db0b9bdbae4225630e7e910cf2b2b3b78c39fb6e1f2d))
(b 136
(b 172
(k 0x2db0c59b3c1fdba4d522c718a3146c96eba2b459b652211ec75aafc5a8d948856b74d14585aa84d1256cd5d92b6193f34a910cd2c2c54f94d59dbd9e5449fe6c912ea364b4b167e68c2da344445ce154267a8985a2dbc25ed1a8ad58f010d16d96f1b6a11a3134857613ad91136c99c392773c9fc41b6d864fc5293f163133fe4cba8c3c688f11ec31669fd2833e657f6f24213ebfd18755c88fc6d759f4927e25cd128aadb78ad1838985b63a9c958a589ac6ba29d21177475ab5c4fdae678776e8c52146da86c635cb7a7467ba5432d32f908a5176d71761635dd1d6626ebb5fb444e9423756651d72cf898d115368aec6eac46eb1497963a3ba58f07)
(b 157
(k 0x14f242db2eed929ecf1ba4e5b24be22616422734b93afca585d8bba7c845473e5fe7eb7cad276683bab4112915696abf2429caedba15b276c87f12741d4c59aed3767c04599396186930c9094595afd9a2adba2cc3cb0db658c90d2c74a44a8a7d3718a27542bb67d241ad2e16b7944863ad4fe2857636463ab4a3ad54ed7)
(k 0x13513e5ad77210bfb7cbca58b556a6e3743bab6421b49117231d5a15b372cda30714925eb367ce4598ad4b8b3a48a51629d678b36d8b32970112f0727213a69b7d25a244c56a5daf215dd1c6392f27255d8f799292f040b1e97799394b296c3272cf2c773062f5ec7a9d5d49a390718a1fd66cf1792af5148b1c3468e616de4e6e61b667ab8b331e0e334cf8b7accd2d1a4aee424dc67d1ca4dcc31c63aee8f570cf5da5e63c1e26e924251cbcc858e5846ec4c35977215f8c52269a8a9a4642c713e5db3ccd27251626274ad90afeae5046898f472e72f26e5765f251a22ed7e5e49baa7396389bda59f2180893afc5f85bc9b215db444bc9aafe42cd147608b390b6c5f883a996f9b96f5db3e930326a97a4b3d)))
(b 140
(b 106
(k 0x51c748775d96331b5d1d23653a91948c511e25e344498a774d6321a32116a27573292425dda267c650f4917651ede4d49cc861e9e9472a7392e251d3a2eca9a5dd3218c8d92d46789d48d8c9b96fa98d9a385c59f8d28f7d9fc66530127a31c5dd1c4ec3cb6cf4a3921ae97389ca5222146ce7c48848b755a31dd2584fb6f0d990a74a3c4e321ba2537d488773eb656ab1226a39478c93718a5098f3f2bb2f19e315ba2c79f68d1c5c8d1a397397c4e5307)
(k 0xab2332121f0919a2bd772913e4068220f259a919848af16f122b3749fc68901282b310f0974aeca9909c08d912ee980c66423744194784e04315bb071c24dc9fa8aa8e44de5452e53cb8d8cbacfe830194b1c5d852c666a2ee122bc97c4ca7d757328e2c4de1ba9513aaf5b9631c457dc4a7a7e89a950f4913a5c913529bb07256b88a4cfca4aa37d27f75438d92fb3f5bc0652cf))
(b 120
(b 172
(k 0x93a3463b644889146acc6c9711b32b2a321173135981aa454f2d2a7ae58f8116221ec368d664864e57458b0ca19137583db3ca3baf46a11d658d87372be22e8f2716e2858624562b3c0afc3e8ad1c2b314f5ab1d863a4ae924538a7a7ad55e176bf176e12d5ba2b4c093f5aa9c42ac43faba28ea98c8afb7ba572d717e2ec48b3c5abad5e162d712fd1bac5a89f7091ab36e8b312f5bb3c41927a099e6054e2d57ed733629e822dc48ac57eeb5c87f1662fcce1229d17ed925e348990f5fb842ec89ba42dd1d0e16d62b961d24a9890a44dd2a6b9978dd2deb19f9139b86eb1c89ae68f07)
(k 0x1794f4b9c0ca4d64b988158a92eb0bb5c971bc9372ee8ed71722dc8e8b35bb0cbb9e8c30c359973ca8bfc1a04599135fd7c5f8bf293135994993ade0618e5bd796bae451e3a89b0dd22dd7314728ee961c1c5c94761d24638ad2271108556a9d722edbad78cd043658616eeb5f8bb16eb31d6af2561fd7ec3a4857dc46e8b3a3adc61ba65a176bf38459ad45098ec316ee70ebbc8b553abdaf0f31a2a6a5953bfd26325a41d6bfc1c0c968c35c6930f0b3a4c65022b45dc3c4b8ada4c65ae30c708ad6891d15a2be34a4c6586b32326bae456b1c49d0e136d9a4aedd32115e232c3598c5c8456d3cdd639191538ed2c5bcaf0253c53cfd4711e384ad5994f1923a303475cba5ae54463ba43baed2520631779a3c9eae4f46c94795887a58b79fc3cb496facba65b09))
(b 156
(k 0x17128e50ca885ca76a72b51edf2925e25f2ba38dd15e4054ed118acf818b70dd62dcc688d95b92b57c0652eb2e25f8c32dc62afe6ae728e4aeba2fede2fd6a514af9451a2b3b7cacb78b559d1d4e3345ca8456d1c94abdd2d7)
(b 104
(b 172
(b 130
(k 0x12f0709fe033f25e5ccc59fabc5bdba2c30fa783fc067e57d4f0b7d24ef3f1673757d8c6e9450da6cd8f02284d18c52dabc2b746dd2929109da4ae6de1af451aeaf5ad1c30b47b79a5a7aa24dc62cbebb212ba2c7a528a384a2b5f221dd663858b6f80857a3c57a546ead45a991478e159a46e658c9fad4afd74a2985cc921a88a71b29157dbe932b2de51c8889d3ee444e89d48acee65ac1a2a1d1d1c4e966617234fc08aea9c52b5e6f13)
(k 0xe10da50d3b6f28ed91c24ed3c1ef0283da497897a7f0221c13b8136a7edf511b2274439ff2613f911c2b3b78c718b4783cfc2187096ede27ec35a89fa945090c57dbc95b64fe405810d9899fc2e493b755a4fc9bc4d4b07127a2ad57616aa52c7430afa4b64298cf5c83edd5864bc579f6036f5386d15447ae43a9f49f94736853a2e0ead226574da44ca9cfe0ea525e0fa7b9f945a7ad562d7))
(k 0x14154497cf4a992197c0c9792f26a487030f739492422ed42cf1433549daf25))
(k 0x1071cf0118e23e320afa9b661ed731a574848b3a2a9c83ac65241dce19eb109e2d4a3c1d62515297493f12f4127f291d7478cb5d6f1d)))))))),
⟨(b 127
(b 107
(k 0x4945166b671734b26b4324a25e6b3724e2ef351370f8bcfc49486cbcda49488d145c89bc966b21436cab9ac4978b0b0e8a51497c762e2e66a45e4a2e425e9761bd40d287998a797c5e23150af4d8af14f15618a528f271524554b2f42461c95ea24b371732f90857d14529a467a84b92e69105dc267e9b8d225d4220d2224572871722bd3627d9e5d85148a54b98ad99911979e62f4911799a4e5bc4dae4949293193eaf22e3a1b427df227d4a690daa90b2790a6476ee5dc52a5497cf452c749610e832431d3ba444b93e11ec348ae69243c62c5936e91af89518e79246cf290f29fab4548874a91525f9348cde4a2b463a7b290918b89122e9b178c722d841b56231d22145874acdc7cd166b3b14a51c222a541cbdea1032914b132932f9089acfcbb96b48cbe2e1b436aa4b79e48b959a3a467707)
(b 110
(k 0x1252824961e26e9b3d5459ac5c5c90315348cde6b2112f8b92fb992728b171031f337909612c30308a143df3a92b378bd966aa3135a3890c948889d1866792e066e1233726f0d81ac4979bb2da510d30f12582a67774a92511f2f26b1721224b29337099fa2e95b3927494b5c5c4b9eb412221c64b290f9a2a4b2112532cbe6ec90b9948b3c34b0c84829ad272ee58545b3c5c9e89565975a8ac2324b3a460b379a95329ead2536729e1645cc1517bb882ca6ce9516145d23031162e52a242b94e8ad1144f4d6229171452b931b3af895b3c0d233792cec4462e32432d22151b0cd62f774a82a9368f07)
(k 0x4dcdca71762ed2a27e6e47484c9d2553b2461b2c58855255363e49b83294534a0d4b495193f1464dd9cd52ce115466b0aa1ec4d9ad2b37648fd6594924b3722aa532d86b914a4bc97a950715f259091122b378b8869159ba548acfc4ac1d9650c9d90928cfc5093f9d8a1979531321b5433fcba94998a34289f4252527f4314fa4ccc57492a7e533b4addc5389b0f6a72c8a738835266979b423e5e23d4265212889c54a132136d729149a7ccca491d4fa2b3b4ad9cc183b9795d25e592e44cac4aa3a9254acdd9229481c544dd924dd178acfc8b903508b12c3159bc941a917b39214268e4bcc4c5e6e2e4a3904244e2c907f389e54b4941d86df)))
(b 106
(b 110
(k 0xfd207110c0cdede436061973740cbb5f29e8b9bc40e5692cec888ed928ed60cde27f47409532ce2c58a9127ead3f6770f1779a89bc94de233414ac58433cdd632541ebe23c48b2c62858c666f253f67721086ac67a3e61e4ac5fc3c51c5e06f520e1fccb9a89fd864b0913a4fe4e23c92a5c274cecb6288524a9d03556a2c45a7f6d0ee495062a50a32d16c549c878c188a3ca1588a7cdc22ccb3b4fd355189d13a592320b30d9b91147943031139bbe44583a9c5224351ecb5f937182b1648b110aa90eaa128c1fe229772832eda7acdc4bbb47c9254b87965b160f29)
(b 158
(k 0x2fc6288bcf682f52be0838bcfe4a4f45acbaf5958ed2ef6720622e2718aa5d489e8dfa2e16ce3244ea957f5f99c5437d3a2c458d752b4ddda8389b89d52b7c29437a848f6f9375393358bb5032567a89fe1499b9499ac5dac5af85fcdd5d053c95be7b192970656fa9503a9ca49e9335399e59c45ede1bf0629e9a53e53371924a62a23d62ed40c50a95be4548ab54b15c91713b672de1ee53370fe1c53aa52ef035f88322f3d21c8b9455293312f3d7a88594c544f73e4f54a1744da968a4f5ea2725d8bafc52c1c258972073d2e4bab162cbc6f8c922a7b19297768730e6ed1ec9f8f597c5d8a3b4205bf152fe070f)
(b 122
(b 168
(k 0x10f05362cec528bf2cea122ae52ef4941d4c16487c5e2afd2ee524b20834cbb5ca06741916ed50895a2cafa42214b0d0e761461a8362ca4728b19d8539075f17e5872a586765d8a95f2573b40e5e57c5fd3c9de7c5796d21b8530506539cc14e2b5890d5fd765337)
(k 0x10f0a799953e7653190c997c5c3b929252ed9e95f8b9899bc54579298790f8c88f13741abe424a490d3c8ad9c4f63223e43370a78abb5824cc1fd72c51faed14d979219dcde2e2e45f8bf8cca4a293b948bbcee664ee8f150af94a8f21529212c249d5e8aaec13d1e0b28f29e8357ca6134924e32e424de2a51c7cd2465cde530725229462ca44f58b3b89865a3c5f8c5658fd75cee322944a70a64cbca385fcbd8a4be073b86865ca56150451df349908539373b0ea6589181afe1e4354b0c59dcf44de1a1dddac106528e759b92916f33ced8acb2924ece63acba27f3ba3a962b2b))
(b 104
(k 0x529d494925b38f9a39174a4f59b82ccae06d521a3b44a5163b21e0ee2f4908b1d83b94cd494853259e925129928d497929929442e9ec948d21d55248a95061373f07394c954e43c81c943b90f8690d9d9ec3a8835488328f0d48a9656c513d9d93d9792718a45e2b6113b9e93b97cdd2226b1526b177593749c5290740e6e1643ba458b3b1199bd3e52cb)
(k 0x494289159d92f89ccc25d8b4710962c3c6a8ad848ed27627729c59292bb152e31499b5444d8b29173190799dd1d4a1d582a72ee5167e213499796118b3f18b498b8c595961276455eb379289db14948aeb162b3f09762a1e899158c8ed8b92f84d2459c62ceebb255384bc57d162ac51d659e664265e09762c5653492764ed732b47cf42769709b3d0879dcad8a0fe41ccec5122cb5c8cf14ae5162b90ba526c258445ec349578977a90f929fac54182bb144245cb3d622c5aa879fc3f58abb32d3632ced25227697296922e60ec547884b947a894cfc3cd25259db154f2708d24a9b2528f6a89d50887cfc94c954e354a5162525aa65d1d724a55a45c94c947a9294d67692cf47e8ab2928f94ae49493b92a9d8af9)))))
(b 162
(b 166
(k 0x3249d9a220f6f67bb49b8a59d92528ea51773b418cb95b14678cb9b983a3ae44adaa2ad8a51d72f91924a59623c89a7c5b862dbd76172c54fcec4793f29117c2cde922949b93ba3be4b9951a4c0e5626e91292296a69ba7e4adf10945e763249bb2ca38c99bbe45760a76c0e5632c7cd142764ed978182cde6a5dca795fa1ca45cd4c57d62594819c45760a8b9dcde4ac7)
(k 0x51ca447c244b8a48d5374148f6790523c29dbf376586fca44b88f418b7488b77582a5bf294f914a762cec5c89f1be23b3f62a942458ab99d8c53073914b334d6121459dd9ca08b7d26764d69e26b679fa1e1f172522d73f0bb94cecdd85ddb472b2e9f0f2970e2de2554b3f09584ceeee2fc29e1f4f688a4ca4d154c3960c13f3b9484fca54e659095dcccafb56ce1cd450e24acb19dca66ec915637d6d146495be739b853b049fcf68a29c49d8aab24adf26a40ecac71256f88f63e54819115d892b15be4958f811be23b475d9b911f950ff656397f6d27e37c4eb1ca5b38c581d149389f6f8b2cfd8f59948b7d44a4d14a2ce4a1943838a711ecfa4ca53514f6fc9612129a8c0c9594f94d24a7c95352ce95935a7c461eed))
(b 92
(b 183
(k 0x4a96452881d9d0f172224462a51e524a6129dbb487894c151125f172ab25183277a892bd48bc25dac70d24545d9d73b09ba2c3c4ed4a3ccbe2e277170ef15157290f697a4a94c25da25cab136c706340aedea1d6a95cb145793725efd266eb8bb2c31cd24dc3b6be47482d9c8bbb6764d137349d6de454b38759b91576d7c2b2a176cbc4acee660eac124f375889dcae1ec9)
(k 0x21f2521f2b12768cbc88a533708564ae4529118a90f959119484ba129b92bb4629414f8bb84a0e31ca5889119390f92c5c5d92ba289f4192584887cad46f5276173297a9532932918a51e772b8a8a2cac84939a4cee3a27a3b6672f41e2e23495bd41be9f76ca437d924de8a31462ae62f2f888f51727322a84a6c64a2e3f676df92d34628c597876c7489cde52344758eb398a37a903a29091679dd1468bb6662e45c8bb7ab1477e8a315faed97c54978c51bec19d94f2672f64c747693b8e89bb541a53613ea575b165f17a4864d7ca9bd45c8bf2bec92583cb154a2fcb2ccdeb2f18e4cd922edeb298888accc18e2b55252173154da0c9da2edf25262c264b77))
(b 85
(k 0x3b443e92bb292415462c57ed109b26a4f5118789b28e0a7f222bb0ee9d769472529d14782ac572cf26a28d7e51c48a6d72cb0cb17347909379490f17315213271824dd9e4257610d3f21a48cf21b298888b1929f09f678b19ba6e4adf26626d62136bb162bf6891d136b922ef96789b13eb91d6bf659474dc649338b8a919f3b2773790d2453e7640e5f2526e2e65f116fd34528bb7688f578f50b2df0b3d1e76b9129425be49c8eaee8e444569294a9071525f1d81bb59e4744252b3343c269334aaec6092984a6eb16484daec2691e56487ced2adf22ebf1159dae5973f)
(b 78
(k 0x2ec6aa0c495216aa6cf91334d93341482ac592ed22ead242474d67c8a51571722aed43452abd063f43f949908738aaec84883d08f90d3035d9099eabc474e6cb4db149493713597c5daa27b2f106ab6293565afc4962a5be3a28c2fe522be2ac5769332ce9bca450cbd924942ef33a4cbe2edf02d418b08916fc546fc758a09bf2e671519607975b1666456073b0a14f58b2f18e276c78189f136c762c3e2e22a8f28c84aec8b93d13da2a0c1a56e9b276df8a93d13f110f71d949612771d22b3d84b148e9258485fc7652c77684de071728e4ee070f2c5ea1971d0e41c9961daa15dccc57e0a25e916f9d44262a31e4a9bac41ac3d933f)
(k 0x28497a8c21d431712951909212ed4aabc819330d7034d90347881c555a4948488326e2aed45dbe51ca38919db7c7aac572cf11dca9278486b2c57210f0f8b90f13b8bc0c6464ab112f8baedeac721212a913a884a56661d60a4cc755d91d1372549c8acdd6287b24878a3c74a3c9e7617eeb43e2ecb))))))),
(b 157
(b 136
(b 116
(k 0x45c98c9c988ed16934aee456c76717f4fa5ca42e2b5c28a5bb8c7ad6a62b27b1025d552a4c5eaf2d18a262a513ec52ce225dab5bb9731874fa69712faed13ec724ee385ccc948a2b0e5a5648a864ad4559ceca2a5d7290aac5546316d72d82861b1462ccc63ca5c73f16631451ad6aa2cc554fe53a8c9697444986d9156c9152c5768bb13ec51da628a352b0daa18b577182a56aab25ac363cbc98915618ed3a8b32cea31776909fb2a2b3f22a4b53ec34c54a28c52d5ca729aa2b0d8a186a318367496172b)
(b 124
(k 0xbbaa49793d14f2f4ad162573d29d2ac91622541629392a2eb65dc72c94c39d492d5e7e1dab16194f3952b24a56d832912b2785b1c20e5212e5645c94d2ca2ccca28832934b9289394cfcbb8d32f539332aea5c952724b2b8592f29279252bf2ee1cd7e752c44ad3f8aa0586c5)
(k 0x216bb2524a5262560b3f04fd55660eabf95b9c8a8a7162c5166c97396b1528ba6652445d9e5a2ac52a8c45a4e5293c14978eb94abc858eb498a78a7b3a554b2b5f93312d4a51657d8c3c94f588b1598b12932f40bb43c87d0eea3409672b61b643494149d6230caa955bba4eb111a49d62d9538ab95bb2cfc92c5c6ccb52707555cbeb230429d2a16b05588bf61b6652c72622969f14aed5395e2629f5f8b16388b92b52a8c92854cb62e5de661de57570855894952d3c42840a9450aa5da1ddb228c51aa4a59773ca058a314755fcbd86d5)))
(b 124
(b 172
(k 0x85b7c4f8c545a5e2fc5fa2c92ddc6fa54828a74657ed1a7b247296742ec634549216c9a7b4cb38a70a997b0e2a3143994fb2b1c548a9ae8a963b0d620d1a7c94166b72f649caed)
(b 73
(k 0xa70c79f9252eeb153b1442c29eaec543b4c728956088a91510f5f92a6b3f62c5c5893d4658aed22e2b4959338b8c79295b57438ed13dbbb147693f8bcd48bc9476cae2a18f3f72899b9c63bb562c3)
(k 0x2bac311597aa44653ec91ce37d7e3146291764a1d2a0a797b15527518222d928d17e22d8a315864f5924648cb1c9792754b0ddab11823248b8ed2aec997a2eb63b4bf22f038c9332334f4ae1656c4f93f4bcb0ccd2b45a16c50e762b04bd92f9fa5624a4ad8a8b4fb2445d8aa9af9745c5622c57e09568afc539338c9259fb1e2e2c485893ac64ac77694922a29f2fa4a2c9393f8a97ea9698ad25e31d635f1aaa9619bc2ef255897709558d5d156289eccc5fda468857b457e55d8b5b29f190c163882a2c4f89f34a9d8b3f8b85890ba0b1c28b1553b15da2a69fc94ada7f2f4ac8b885cccaccfe4a56cd3cfe5e416568b1059e85fd3e4a4cc4158b3f8b93faca5592314aba1c45d8b150bf9a85fcd65e7e92b0bf358a8c52fac729ebf92a2d8693)))
(b 130
(k 0x1812a46a8c5678d11e2cf5786f25695152d93457e296812aac1102c308b19ea76292f6fabc4fd2a37c97b4672bf8b898b64afafdcf1527229c2ef1552afcd51154c853963afc54812569f52b3cd19893f1824fd8a5357f3319e2bebf318bc14c091709f5acbca7cad7e2e3699692f19ea323295afc5af4e42d02b8cb66259452afc5369f5714f5fc5e0a2bf3f16b73262d92724e49cd665e2055f98a9c59cb3b16c72b8a8b4c149895f4926226281539b295c549ccb49585da7afe52d3)
(b 106
(k 0x13ea716a52aca4e69a2649cd344fa969edf0a59cb9c4ad6a528a5142d12a495cc5e3292729486fdc95927e77a08a51428ba048baa54e4bc29d3f175f854b54a49334bd4eed4c5e214aa925e206f237e72af73c548a85fd154e6894f2c621e9e58e8b3310e6acb453cbc46973ac91711a9327ea54f9455491740ce4abcadbe25c96917192b3538c94bd04c1a5b5963bf49a93925ea98a8d54e4acc94b193528b2f7692f9cc5426221d4f2dac8ab9c46aa9d2b8ae550227231663590d976a5715af92b13f3913f251ca396b3310e24c65659d4f155293511595c944953e978a79892524b1595f144f8814389f728a78a89f5fce69a152c114b978a5a7b5429ece5365ea5925a7bb4408a74fa9f390d1a7b1e27eca57e2b2b13f96b1e52d3)
(k 0x5045f8bb16982afe2e27ddaf11262be2ae725a9788cce4a8957829572fd762edc44669e4c656a59a9052724e65e41656ab26229e724ce0a20b4595a7e9a4e4a6917332ca52cbcabcae2a52c63cbd2b17e22e3213a9f51d3e52d3)))))
(b 115
(b 160
(b 175
(k 0x19b0bf5792969dc469d5469bb48b9da3b5321a7772d31753b8c6992998cac818d6256c3b28f549899c5cd33d54e5d8bf1daf5256d394a7c6185384bcf58ac37a8af738ed718a5177b89db2969aa46a862bdd5e4a453b5462abc98aedea4a59e2bdce4cde26149c8f176ca4aac0da681)
(k 0x315670c59a97198d7c38e7a414628d354e0e5a4f482c0c6a89582dde6357206368315db77b3945186eda99032626d1a614ef52bc62bb6ef670bf988d376d4d3e3b5031e36726233dda55e063b6cf5318a67cd22ec71b162e34c3c54ec376d7c1470569851976d36c8cf768c3262bb186af1c638d064ba9d8b77408a714ea2afc64bb4cf1467187185182ddcc55dbd462b9c8bbc52b33162266ce4cc58dec62d9d160a762d9d0234c8bb155238cf111782afd2a1db2527b7b263171da3b51638cb2b4cbb8c369bb5024145fb8d2b33af95b1637b27b670b1538b1bd86286d64a9ece9f14e14f77d18c518acf14ec37698545de20c576aeea769a0461869ca5daa9c18f120ad316229d86eda9cdc34cc976899bd499d9c99cdf16266f5b68d9988ed17634d174d1421158a615a6c314eb6bc430db2316eba58c59ecc6bf2b))
(b 136
(b 175
(k 0x4b4a4c0495afc29e025fb146c8932568b5f8bf638bf17f2b29e64b1ce33b54e2a489b4c95afca5b1d7652453aa52b62ca42654e2648a29ea666c66ce240a9cc5bb8b329238f1e6d15553d4c76a069b3314e0f2a1618a362853aa453cb445b258e4c42fb0c61a9c538593565131e694e95350a2d7ed5)
(k 0x4c49890596cdc628b58294b6ac5c4f6632b22e5e6b62d4a8973bc8bf718d514d71aee9317bbccc9892725a57d773d2ae256eed5166a7c162e1ab2520a4c6d649f0616325bbdec9ed4e6e4f49e90514d7c9eb0ca88b382d349ecc6562fd5310ec4862b0e9231c8bacc31e5a810b30da554e71ddc20459a562f4d173afcc667410c7bb843a9d5bb396513263a56be5343ab544f4bbb152a63c14408bb352c3b3aa6ed9b8baddd371b34f176116bf6cd4e2618662e9b652ca28e9a9885f945875f18627a955f92564d4e5729))
(k 0x52c5d895a493318f3758bb44cc34b38a9afe9e13eed14f7b117539b95f95b24818c51e69229c5d94eed126c758824ddaa7266302a77698e8b6490d22ea7083a6a52142c949a2d7f2f2324c62639e663542d62fea66ba7a965617ee32ea232bfa785fd3667058b92b262a714ed514e29a5759abc1ae7299b4c8b9a6e31c6bf978828cf53cc457b0c828b557b4c9592b98afe52eb)))
(b 136
(k 0x55a549391327b2527f33a098124a53d83651314aa16e594b1c9f93326a9f71b2482863a56524a616252953b666d910253894a557e36495a2630d4e38d772906cc56664ce5705698e3266bb64898d5cbbacec31690e3a68d398c56ae536cf2b14e25b2961c4daa22c89ca49495e4a626bf2664dc71cce823949bc9485b6652c727a38e524f966c9076c56ae30c5da96264f430e83259bb55635318618346bb5a627d8e34dc62945ccacc70c740b645a65663861b4db231dc6a7948a711338d161c76594b4d7638c61ca4b3069698e34f586a91866392b18f3369a058a1862154ec9186b919229d0a29c3bb0dda8b2ce55ddaa90bb538c91a7d50b39f572452cb2b61895869915b2c32625d869a7d86b9458b91460ee5d5cb0d52a51563145ac29d8b7bd4a5a7914a4ad8a2a5a6294a59054f1514aa3618c55d95763a05ab2f)
(b 130
(k 0x2fce320ad9102cf082b66533527241537679319493119f7799c54719056c9156a84a8bf94cc59e38c9992b6ab4c6a85d256b5698d35f99f291aa13ac31b269cc6660b14a9cecf2b6d39fc554b531396f8816a8c52724e58b0118ad527acf14ad95793911a29494ac586af36452931588b12cac34f94957b561a252a916a37e3a30e52a55f8a91aa59cca4e498ca606b92523ab049c977b88af94ad48a92b6f854c743548a54b7eb635425b8129f494f89f5fce43594f1505fd2e7295cc6065c429e9a59ce49cc566659d2b44c518b58a8bf1fd86a994a94aa8b594857d3c2867295880dc69eb5818af15e53e56b56f88aa949f14d80dc4bbd5432b3f80cad8a4b498a8cacc5452b3c45692c56aa05a6304628b918a79a48a91aa45c5e2a27d7ea515229ccf738c386ac5c72f)
(b 175
(k 0xb11622e45fa94475be31572b1a69f45c8c511762b2431592bf52852850b7d2656652c958a9c5c9332ae5d1bf2964a644c8bb528c32bcbb15e4a5762bd4e8d0c2448b3b7da6a5648c9186325a6a56a91508f64a9c23c6ac9434a7d921b62a4519245766456d64a7373f22b2b629372ef4f434b98a541937a7b0cbf27e24a8329e8f61849d4c2e925a68a749b7c9f95357cf427e5d2cca592ed206325da56ca9ca66ec72b230c6194d86cf51d252c70e6a7bd93d18f0d05d4b9646dc78c714e4a58f5916baed167ec558a2c3b5722e4a4b145c98a314f2c30830d27d62afd4a17532434528214fa4b106a561b7c29ec39b830e526f76b1ca68830a73d31d162fc29a0c3bb1d863b43b6064b53b1562a9)
(k 0x736fa2d2b2bb3f1ca395865f85fa7d93291ce4de4a4f46fcfc5f873b168a29c53b2473b0ddb33af8a92b2c922630e6f0d0c718b83346819ba665dc64db67eed09bb1e4a1454a64d9242c56e6ec78693f574c90be4de06c776d4e52b1))))))⟩⟩⟩,
⟨⟨(b 116
(b 175
(b 107
(k 0x16e9114a28c49e2f8528852a24f230c51adca3a95222a31750a0c9d88adac51155bbced2229542f71562dd22c715e5656b4ee5260d6b4ee4a14a83155d98739d9e4892d6a18aa2c899136cc72404c71464c5ee21602638e4b38c7bbced2245c8096b6494a3950a7ca58f5cd97728ea5c19652530117794a9e76a91163dc9a0a78adcca88c75a8c7539294555e551f6ee444a3c847a8c3908a39dc858adcc42955a3dad222bc7ba854a4e53f2736b0afbc9a79cdcca49718adbe2e81)
(b 99
(k 0x1171653891163ddc348a54497710a21388890c1d94e269e183917bbb8739b2caa7971220e3879d94b116910ef17cb934b58b9c874ea394312198953aa92993e7c66e86496d6a9b245ce7317cb994a888350951aa89dc958e444206ca3bc5e725168f670d1909479497b54e6245ca9d54bbd1d4e17da3ded4b809691799094f310be2259339b98a9a44a29a444a058f232e665ea626b55263477a97b19373113839c9911b1bcb2d51153b4837d266af52a226b732a77dbccc642484bea4665ea3398b8c7262555eb79889712ab653ae64ecb2112dbb979d3cd49c95190979aad664b4f)
(k 0x17738e1a6ee5de7659c2245b2311321a78dac94574a21b27c9293190a27770bf4761a14448389a438d1c4e5ee35cb92513951d8671226ce4c49cc049cbdcbb3e8c318338913211c725a7a941a834d441767738ceece1dcb33e86914eaf1798b9213eacd321e56710241202579315d8af5999426566349f43dd2e51d76715289d0d226475ecd667d08559a94bd891966ce0f6d7175094b5dc98acf3b29552d1156555162644cabee2388991321c68b44adc4faacb3b383eaac218a759a85a26ec7bb065ae87c70d22ecb3c48ab196b3ae88b2dcb3449532aa832ce62284579953f97156598b3ae8809dd12112b74fd9c88844a149aa84e392898bdc8b2b2b390d3d4ac9)))
(b 160
(k 0x2d6afc5c71c4fdfda229413596a914a2a36165b162661471ac3250c57b8c5b7cc45a8cb5494b4fc76ae2bc3b932d11965290aa923a153054389f14ea965b14949458eaaa29d5e21c389de72b5b3cec9885d877b3b249dab54a31e4e6d7595dc9a8b899d31cdc5c15f77bf89488b8ec16cf3b5a9170ef773164a6c62cf05bba04b384494b05bb92db296365dac4f8490ef6b1be816592d0eea10a196a062f9b20a414ea2ef05438a71476165ced8b3f16a8e8690bec5146252eb5a898d6d8697ac8a9113630695a85562ddcbfcee962641458ba313e4a5179715248496bdf8e4a4968f7989df2f751215a96562d64a291d297773ae52314b5d9453bae5b6752898a948723ab77392d1c630a7796d6c1de523166b610c30ee334852f311859dc759747)
(b 172
(b 168
(k 0x29456cecf1831e02b5cdaa630c55b2461aa4db96542b14829e12fad4428714e85f5ab1e776714a66d5a67d530b27262e9723)
(b 189
(k 0x13b28b6718b5a8295533bb3c9d2115a58ca9a9531cb96716745a94b3ddca2cee3b472ce2ce25d6a692cf63c78a2b441a5a256d8e8f23)
(k 0x44c2d53150cfc8988bcb85de361653d1ca998b9f963a185dd6a69a3a762648edec66d8a29eef6b2276354c58eee2a434ad431a7f3629ed6286a743202bb89fb1a8f3f2c257a0a4fced4b671420d244cfb0b548814fcb5d0c55d1c55ced8a31448aad92444a9c8c1d9713b9714f93b45d1d6a2d457cb1d9f3e1d53f9b1435305ac9ecf3b23a989055acfc4592151901116ad5b921618cdc2c55a1c45c858b47529772cf432c72315a2058a5ed6b4744d64549672c78f33666ec75116b53918690a9b1b448e97b91923ad8dfb3ad440863a056b4885111681b1b14988c5b0913b38c385a3aa5a397759c9caa46fb248ea948e92740ad6c59f8ab146a511622ed644b14b3921a3ad41239b28977059cdc2cd2a9a184d1a22d78e6515ba38913c8a3d8552c50ab3898e31e3216adf8ed9e76cb)))
(b 166
(b 187
(k 0x1792f269ec3054745a66b312721c49dab442aa5ea2765769eb58290516b6125b1d0e22c3352e6b35a93562ce5978326a08345da459cd60a2cea22ec9a84be64eea51a225c222948756ace63751518e98db091da4a6a314518c75d4eeb715ab398b9c8e9859c8ad988a99dd2c2ceda616c2968b70b7c2a8ccf0cb2f3853bb0c8c9630af4f186a556ace6359)
(k 0x1392fea918f56aee2175962939133776885ac1465cc42ce739b0c5658b39ce0eae5647a854dce0b35524619665659615ab773cc6a7231025276e526ee284c7a65a31711260d9264cc9cd4619a93d4d3c95519a8a8e1e73835a8b32b2abab4bbaa41a512c79574b42a77b39c1aa6b591d3cc194fcbaae69d8a58da22738f8b855ce440a6a49586ad131bb986a985d2cab83bb16ee22c4c6eea92ae53eeeb52161230bbbf2cd245cab963186a554944ab8a12b249586a9859a7363245694fcba16a52ae85a44216ee37685a7aa6a74316606954d3c98ddd4a153510c7e3d7da24d4ed894618d4a59645693526a2538871548a9348bea64b2b0cb3875a8a9628cb16153e0a772a21861e5c6c5b28710b2b5a7aa44894f52aceaf3b))
(b 178
(b 168
(k 0xadb4480ab4b2965bfa62596c231ce301dbfb2c5f56b05ad8cb416875715236f3b5293b2aa2458e4155777353a75a841e64a550eaf4f1775485594454d4e870b34ebb8c93070b11260f0eb5a794fab92d1c759416a723)
(k 0x17518b4727632e8e4fe232d2a24ec65e0c32e8627ec3599c97313facd845b8a5ba89f306ab598a90b355ad5974f8294f2ef3f1334728f53077a38c563b2e63192622660a5244c8b7a7c170642c8596362a5c2259217d8a4156b7718a5845aa26b620a97ab8a920ab5a7e0c619131a30559d4eb25446489b2af535bcc5ce2ccc90d2135a2a91662ce0a224baa458eb520a246162458ec565c8ca88a8d66722462ceaf5938e0a989612175314a48da260d8b632c2586733b34f3165c9c4495f13b9cd3d5a327052736b332264559ea32e7383a793991e1d6a27705089558b22a2637ad3c4c9052cc8eee5fc82d7c4c8b9e0ca1adc8da24e42b489c1d8ca1c4c9d9732977740cfd8b17))
(k 0x65b1443997312b25c4cb96875a445c523592e34b9c8bb97731dd459b2e632306a2dd524155a22c3dd2c9ca5cb3b2cbe887ac89f42acd6a166b5113a3ce65a152b34b4898595dc4cb4489b165b172be2d5511176563c95eb3b))))))
(b 112
(k 0x26c53b9c8b94e14b310bb98a54a75490b0eea716a2ed5e82a5592f11ce24492871ca676955798609526a3d170a794a42af126c35a890844966529530c4b93b4a8954f8895792327f158294f90ad592df0a75a921324ca4a93e3d5764ec4a94f5a90b64b7dee24654b7c91c142356a29e3352a2f1d75acc3d5761177aaed2a3dc28e8d90a447ba52c31862ee2ef10d24845baec909358bd852223c9ac1652f55ab1c549277188f0eecf22adf22c8aa6a53a4cce2d58e4d48b518af26245677614f8af12ea53244a93548cec458b5cbc4768e5112f98a3b3b4887b2aca728ea540820a0552e77b84fa44c3122c9054da5232114a2467664b8c53923828c363bd652c5)
(b 124
(k 0x2549492122a4ee4a8554b0c4eca7cbd164bece4a44fc94bb4aa16c90969a890abd9e49d4e4bc90c1497b7c9da5f2711624d5f1d11622e5e1d646a7a28f52c33514f2f4753e4bc5bc845ba9c9188190b7c84aa229e832722a45c45a96431d5d8ab25e13ecfac8bb9db245d94b8e8b714b40abdbe82c845294ef524a9388153b0e5214b2927ea08e79ad0ca1c5c7a8b112cac9dd4f2f88b140b2bb4a885c9484894db64af5216c313e2850a155a212309123214ab9d6251497a4af51764bd232108b9a92111683a292f88b9c9193f9a923908799d848a7e5f176282dd8a91224a7ac4508b116283429298588912597ac58a8b1359fa52316763444468ac597a7c909674b9218b9ce84a5592c7)
(b 136
(b 110
(k 0x12f2fa426a64be8b230a8c26632125e2b6832521227e4a49444a8d8a20c48d1492a7d115988b167115a85d6632114748c8c46c955b69226111a0c5e5a4b414399848a9cc5674791848ced11928b4d143456a2858b1197a9c9789eacc2d291a9cd44fcbe4639cc0898ac522b3908c50519aab62e4ec20d620b2b12af3548d4e4ab7097c8e8a2c64a59e2e227534bd3e24652e42b32c3092fa255a228450a058b175d8a1c2490c8c9dc944ed8b1756ce4918ab1626d9e95b0c3b3d0c9eaef0b2a723928d109150ad44fb165f29)
(k 0x50498d1429e5288b0c44cda26c9699443a0c97106a740aec9092324a52642e7a992525ec34f96722f132aa4bc97a1e9321097829639e89ea5e73237594915f1728262e631326250693215d84f8a3538a589cbe22b328e2c6424d4772c226ceead131b78ab82a7c20e622bc40a8692bb2ca48489a42839894748602162834f60b29628951214a84cc8cbcc85a2830fe9f12e28672a4aec54e8e5564a15cbc9dc9ac1642ad59b3c619119f89f91a5e5d8e712288c9497955a9c8c488e7a99495dc8566c9))
(k 0x50d0c59cbc7b8b163ca44892f484cf7b9355689506a4bd9262bdc9d97990ab58ee71862d6421233915f3b2172194b7c5892194856b1c7b8ad63c85ce25c4cc2452e724a6863167655e8f216f880b7c59898b1dce166c56fc8490bad6f1d0c3538bb25eaf262b739d9227c57ab49db244f9cec5678952422536f2e72f25f2157b145ccee2524a52283578a953b0c9c9679793b13d41cbd5ec96fc544ee2e242eb738bbcd59245456adc90bdcb315e455cec53259e484a2a5215f4590b144f8970af4ba7e52c96f8c92826fc8490ca58f05))))),
(b 99
(b 173
(b 91
(k 0x67152204ee7d14f1491544bb427cb629e0959cfea10813f8b3aaf8b38957449312325964a98d3d42524309f43f716712ce55cfa204e269292167999fc44d46522262a5b2764bc9dd9e524be2aed1abb3a627ea2aa1c290c16cd22638b389672ce2521b574495112ea7131d59fd42eb28e43486c96ae2771528e286a70db3cb41acee14f312a34fd59520bb4719fb88c9c3d3d6734898d1cc3d3ce39b30d625d3d9d12d9)
(b 115
(k 0x1476c9a41470325cd27d0832c9670ea599daa4ab8abebc27cb3679d87f2ae1fd838b5be9e710fa97834d3cfea1125ab9573e96f2d7852a32929b2506f0de59bd9c3b7cc69e89)
(b 67
(k 0x207532633f0a79292540cfa25b2514e4c52ed934e2c9f92373a0648e5e912624c65ec90e7ab85f4fa2b61b6f818b9ebe5f3b)
(b 55
(k 0xa78392df03d39a44b8a3a783fa5db227c4f9fdda5f44b9a94fd3d033ea04a38aa63cfa55dda27c4f8f432cb38f26347a79c4a986b204459c69e40c32f4f4f3eaa4308cb93596738a9c64a7e3c0e33165d1f3e48c0889f2c9027f28e31e9ecb9796f31f4f51e069124a3265ea1)
(k 0x97bb40e49780ce229c9a911228927635f67768ad2ce32efa592269e1f450d9d7d13e7b1db1530c55d973521a21b679ad3c5a12321206ed27e3b6ae0fb53b3cecb5ac25d49ad470a116d2207299fd3f1e55c516e6516de151ddad30dabbb49196f7695522b85b3cec9490d2624c61a7bbe93161945151abf8e6ab5d3e5e2a2fd1521deeb3123231751988b42adfa307165508bd58d98a8a91b2a798bb42c8ad262590c9db3b06a4bca8d3ced59cb256a468e810ed9d8b89da4dab925364bea269e2ce9714f4b96f28b6704f1cb79b3b3cec8aa4b571693b14f228a79648637e5b2539c53cb6388e3cec9ad3c5598d51854facb29e53c8138c0ca9949a78819fb671e454388711a91211990bf448f8a48cc73e436cecb14e1231544b9c19d2e29d522ad12d918f48c0e8e69)))))
(b 183
(k 0x125263350a78bc54989171313da0f0a25c4fc5ec25e6162ce6ce972916725a7dc48a91575844cd44cc55b253c5b652eb089386a50eb66e2af28a584c2a44aaddc3bcee2a7a89192d529dc91a4491cee63471799692d7a848c5ce5091a39759ac8c54cb4c894748b333b988e925a22ea7e6ecab89a465cd64a0ecb38c7d3ea2125b2a8b9bbe9a44b8816ccd44b8549ff36c394b1c92892c556d7a829eef15a289115a919b37714e979b2c99897714e59f0b150a7b0c9676ff)
(b 193
(k 0x14f166a10d2910a9688d90ea311a24d28a295be695790b18e85c8c94d3d43712624d64a297234955e24b4f50d54a489dd86ae26acb19718accd99194b859252d32924b314d43486968ccc94d169f2115225c9daa453d538f1694f2ce7dbb93b1359d8b4b994f6f8d953ddd0229e10767a58b4c7b653237f3b1159d90c29e672d3654a4d435d2cbaed2662df2752c5dcfa2643b33b396f102d991bfc8a8a7bf66a5145d92365e7c1773f4b988a70eda5cc64e297551497ae14a4d6c2aaed7ada4539732e797a5cc65b47)
(b 203
(b 53
(k 0x51497c5499929a794fc788be149ad3dd24565e20c94d3da37112f8a8dbddc85815bba64bb9a4269294d69ee9132d1b8abc748a12ef2524ae99a894d2c61ccc61cecd249492a25a2c712e4a53e012a12529f3489ac94a7ca5324cc4f9614ccec8a4ecd5cceee1520a92905f3f8b5334bc796937c8918fc9a665eed13b2ef2f30b338a93b0ee693b65a3d64f47)
(k 0x26689133b0915c29a4993163087a85f8ae14d94492925b4714b3b15134f15c2cccd222494951db90c97dbc0e8a3b7ce244cb497912d94cbb46c899e2c93cece2266ed448a3c9d2f48bfc21d465bd2e25fa751d124a4a3a766948b1c3e9773885f44aaa12ec30919a89734994cdb64bb935cda258e5e497e6ccf9335285d76f858b8a2df42f979d3cd69f7126a2962b555094d26b4f185d388af7eef3309f86a4a5aea229e8a29ca88dfaae162b2f1be494d653cedda1778accc8ca4a69e2b3b2e6496772f7f89797799c54c2c9cbb96d769432da3a04252817692d29f29349255448ad152706976cb476ca47a14e6149b3b0a7ab8ab9a4fa51d12ed0654097134b1c4b62e53cfa4a4d2a1d397b2af3b08a1ff2f29f352194796bb4329fe64cabcecd2c728522a9))
(b 93
(k 0xc72ee91d2c8b8769a790d2e4a4b64e4966b572e21c43289138a649a92d5145b62b57b9a05da4d492bb5fe5458f2f1da5ce5e31e4666c66ec3cb24b35abcec9894b9498f12961bb49894bc7c8692594bdb0c90b44aa8e9618c313ed1cd964d99292518f3f9d37124a52c92decd226c846c912495961fcdec71290b3c7de4feed9ad3c5992d6c8ed8192d979ab21b651db7b2b6b9a44a2d3e6b47)
(b 73
(k 0x5ac9ac8cab94a5ee2ebbd2c5469285885c958fabcccbb8c326b9f7f88bcd58e5bc9adac3f94953d5cab935a696da4dcddb2f2e61db03a4957076dbe0749c7cecb59212436ba48ed2e7752e6d99a93130c81df4cd8c39092563951509db35bd9232d3252433324b2f1519095176ca4c2955a892554445e3925bc95b35c7d3caa8bdde448dce62b09752637ba795149c96eb431723a8a4f7524e4567703246a7cbe9347)
(k 0x994a5232ae56ca4d3f3e1d6073b103a794fabccc909213492505b9f50894d3ddb4b29e638addb4a5975da60453d3d432f1617e94f1230329f2fa4d1c3b65e3b69e3b462ddb49a38a39dd8255c94d3c4d69f2126b472a2ed4489a92590d3c98d1cd245c495db4f18e3fd3576cbc2fb7598a9347489232475b24f5729a28448633312f3259a97d486534f18f81ccc4f99b65d422a3356387f76cbcbb955349224bdfa5ce2a0d2d929f2fa4d1cb37b)))))))
(b 115
(b 93
(k 0x30c6b1665458e284ca2eb13a78b30c14f94c31e626f8c8650ea2bce2c1129a7a3236662c7459322524d0b23f4a7c9495ca49e7113e20c9889f92b1c1e1162631e5265619fc378874c9314594d30c32a64368a532cc506bb2062dcb253d422cd4f38ba4645da2a335638fd18f292ef31165a7cacbbd1e3238c26832dcddab70eabb24a4d6b649662c7295165cc4bc9b4f2cdd2890929fd864a51227c2dcc6349fc34a2c4956e89166993292513143aec43906b73691717648cb231d13772472944ceaa7)
(k 0x1bca714e29e9e6d07d9792f53cac37821c8a19519671932b16697167045a7cae329f44b04448eb07a2fcf2ed2621c69313bd8a39e476985218c175deca3d9cda51c3e845cb43a69a985d2621fdee4c4d61ac127912e51d1651d4e4c4fa69131b085d90dee7107d5d8bb45a2656a50e90dea74b8a745859a5cfe4943facc620c2b724a8b32474931166e93fabcb2294528c11926f4484d538ea14e2fd168906ebc94a324be62539867d95a8476949a38f7293133174f17636693470a3618a75788acbc8ac5d7659c786c8d93fafc51b0c71aec358af53976b3a986d0ed94b0cc10e61bc5fca4a3d4444c55c6bb07d5dabece99))
(b 91
(b 119
(k 0x4d440d2c4ad874f0d24fe564fe5a12bb2a5d8614f8995f299a8a2bde2b890d24ce264cd021e481a98a714e32d321d9f8ed10630cfe5854e455967928a57dda57c44d1781c39a6562ec7688b0fe8334cd45dc55533113217e5dd5f3554834e1e565d0b63248cc570e53e422a49aaedda49d3f57a244c4fe29c989fd861dc3b92b7bb0d46184479677eadc34b2d164c498867348f43b6569f985764fc53cad5e2ec29c2c449965da2c3f86965a655347)
(k 0x51c5682b66b2151c8b7b0ee5093176a8e812262254772d9c94931b8a8f3f2a430957448c328e20586750c2f70ba1c492a160875262bb29c98a255b2b2fe296c1a483587d3f91565b06564aca9898bb1865dd1c61976ad216c93b931098cd5827b0a620d829f18315256c3508bb768a912928f31608e78acac9892b8a8fd61c842a642692622f74f9a89fa9a264548ae244ef0f3115a9f19289959193d4a495a4fdcb3115a2576d60c568e77129b1971988c12cf2954c3a4bc330ff3313f67958c11929f1931536902a11764f8c34c5caed21e14619ee859471ef67205531822cf29b1a8e51e633f50885e8e4254c619535db95da899130d2e954892d5cb1ad73f14229d5b4709f50d9e572d16e5691915e15f3f8ae243d9198a9748a8af3dcc4bd919b38839f88b95d1c4648cbdccb98a7d82eb))
(b 111
(k 0xa70af2ecfc2c87d4892f15f3f4ad122255a7529e57e561d4a797837cc4979b44bd66174d22dceb2b4486d5095a25a6d4cbb42add25246cd4c71cfd330b)
(b 105
(k 0x5ec40d8cad0f64adb22a42245aad1862b5c6579f5030315e4fdc66c89a8bb719f5030b2764a494b1e7e0fb3f0fb8b31f3b958ad0838b27e224836315230b319fa573ba38ad27e4ff667d1472aa222627d9f8b8cfcd3d16576315b9192da3dde1675)
(k 0x142c324248497b8cfb031c616344a4b575b92f1c703619d4578af348b716f633a832cd2af858af07f0ba6945a2ab711551b0dda2ecc7177988810fa9976cd515098addda356c713f639a4ca25f4f40c7a8c720c2cbb4754b644092553889337251864954e4b67f173a88b102c724a36586a70afca6961b2c398aedda31c92ba44b490cc696bb858812242a25dcc5dad909f955762ecb1cd49dcfcea40d2e8e15f151494f9198a919a3adcc3252266e38a92724f0b14795c657e42c54cad6e27c9f87995a2c9589290ddaa96189393b92a2c4fa5c4a516a9639d41c6a95b8e324b3f63ba606ad))))))⟩,
⟨(b 97
(b 112
(b 164
(k 0x1472fc1f5a6415725085d328c30995c863619d68e9d0b7538a74d8992a3d751c28d5d72951460f2a32568b079458611e54621ab845d1c36cfc45e4c308a3618a10c3d745d5cba2e43ca2de6c52ee3f5130f3331422a33fbbe4cba06dcbcfdca44c546629fddc9c8b953d1de6a50d75f8699c863828c550a56b5)
(b 166
(k 0x9913169d1c4c83bd1cbe753264c68e1f6bf4c4be0d573031315cbcc9b9377284e53ae534cbe1ccbb9f457652c322e9e40e56166f35ca945c9290ef31619577d8b340d16c52722cd16207052fd3256c79a1cb71e7291673998a541a8a59c9056284aca5396f83527357265a6b5)
(k 0xb50b6af0b54ba6618b6b9fc146284d5a93f52ce4358c545986e3097799371e69d166a531586265a60cb4f3cc64d37143a72e8d309abfb0a7a53a944395710867a9de6c5147a18789fd5e2735b73a5662294ab88426e29c992a5d95c4c3a93717e0ada7474e9472ea2feba5f2e4ada9d3d5288b21d8a1fadf2e52a5a8af2b634eaf051e634d3a3ce7f470bf34ec253c4ca3895d99472553aadce6625744ac1c89aee2d6df432a22560f57176571534ea386514236b17262e42ccca9d142b54c8a712a2d58a4c54eaf14726f133ab0c3e85d4aae5e61d5cb23)))
(b 118
(k 0x2ec89afca70bf81894afc5aadd4b2108ad1c90acc3b84cc8653035fbec539760b72914e3ecb594c0d7eaf1578e9212470520a48d6b1d5fb9c19491a9d0a2143ea957e2430525c53c24123057294d42c0c909051072172840e434f42a956ad3099818754245388b2dc0d5a47531246486074d4288ecfc829b4cf8d453a154ab9)
(b 114
(k 0x48ca8cf457a7aa7444a89239c891cac908598194b510a589a9e62d31a62954e4fe56193699cf31918d390c14a38c554559528d327331848d330c888d3a4bec34e0b311c66748aa7818970c322a9cbbb8e7b1528e1c6b99e8215a75118d10aa762afcac93fa4c15ce38c4c6675722a2de63478495115b132662eac59fe5c29ea37709fd249f53d1d4b1d)
(b 116
(k 0x4748a93ac31058a96f91ad45c9472d73f8a8a3b0e2665c83d1e3a2bcbb9f48a8ef838df28eef488474c7133fb0cf129c42a42b509b2d89b3f8f14b8b5539b6eaa52262dcca4851d24648eb24c45cd37074720a56663374287d2b224662c329d4ab320a9591310a2154ec510a5ac163a31442a6499852a0e0ab59094728e8510ac50a74f90ab591b9c2965251d6e51c94a46f10d24c49cc550a5155ea76291d2432948d6b090a79c8bf2e2af16b0514ee3948b714e2de732d10a214fa12b3ba15e23954f290fa286a5171b0a15065d45bdbe562dd4f318988329c7d8e3619055a88753ca4519432c285419575ccc62a2c3052744e974246562632b2d8a7828a771ab4414aebecaecc74e4c6be85918b91f43f93105998dc45c4ef6194b0c18eee5dcbe11e450daa5a789fb594f29ea542ad64303)
(k 0x38c7b27b590e31df75898b08779685b95dd442a9e2aa51fab3061c554a56e1239c88929adabc4588518442d8436dde3a1b64639d722b65f57a9c4f5e6116ad488b8842aa57e5167b29819230ff1d73b0dc6c5)))))
(b 91
(b 164
(b 107
(k 0x67cbfc4c28cf2184ea1c3b3a8f4f3f0da52d6729747db8c38982d83ca8d9671a2e7e4925656ca8dde7e28c619167569c7d9b49fa76fe5d28e24459d7719c35a3cd2cf04f6788f48b8d4e59c539299f9a45dda620ad39fb8c358999a4ca51c94977a3cfcadcccf2cb45bcc186614886196d9e0ee910eec3079539510f35b22f779fa2dc644c48ddd9aad)
(k 0x94cc4ba9c30d39fa88e3a5ddc6692b948e782cfc32d05c295127b6329652d6b05bb9592ceac9cf059f9d4a597f89921149a5c151330c7785fe970519b138a8ef17fc9d442ed734b71986ee4a4db905b19d6cf8320a30d3f7084ce4cba8cda895982cff2e60d3d4a48a83dacd9b05b3a741679fb0dc62ee7a2cf39226d32febb8ad07fb893f45b35c6c377875d46bb93f6bad4bb96bb3b360a4fc9c9a71752ee5e7e89b34c997f71b845de42b565d6c988a12b67e65d6a086cd1e62659a770cd71ca6cf3312222c45bbc61516a75c8770c33116e52d7e99172a75d8ad1162653a4fdde4a443a2d4eb9698bb17782ae45dd72989859e29c52cb18b38988b719634fcef6d70bbc70aed8605d9c9393bf4bb596bd394b2733f4c93112ea70ee9913f5a49e8b79ae4b18c3a586ff174b9fb959747))
(b 166
(k 0xe31c225dae71c0ca4b1413ac3709fa71ca48a8e32bac3948ade467240c02ea2e31693495d61ca4ae86b9a8e3c2ce6c2139a7afd66664a893311751cc9a43895dad9c1a8963a3da4ae969a3ca4a389f5f95b30b47d3ce662cb32e60e6ea39312622ff1a6b0619d56b29061ad6527f819512072962861d7430ebb69544a8a8e53c7e4cc61d774e28f4f6bcc42e6071516a51e622d4bfe9f0b3965b4cbe8b54f8fba38cd2d6b56987d986cb94813abf65b95c62d2c3145bbad62adf0d3a38d3a784c5721d56ad3172cd262c57394722a53e6a315c6a3d74458b966d8c5c69f33658e31ae5a596ada2cae9696ba64b199e2e45cf05a7312ba575372fa5f68b776996965ad60705)
(b 161
(k 0x15b2b65de2b030c9b353e4fe06c18850b766ce6b6ef2273d2063846289965d1cb09c7039c9611965254f031c73d8a9392b7110d3acd54bbd24538cb306cd5f95b27f4769d843354f3d77cd44fe7244d8377889b4c4e6b6cb819139e8d32d73914e7797f65cfc4c8b9bf870aeed74ba3cc4a393f525de4fcefa08c52cecd9c93f7e8c50b969d1e6333)
(b 158
(k 0x13d2fecb284519372e3772b397a599719e69ddeba6167f05103afce4628c5698acb35de3bd594e5971318a59d9617ed7186cb578b922acb334af96bc29b736f6bbbd2d33196ac95d092c5b5cfe0a15abf196c513f5fb0e26196fb206646db3f0cb81d3c9f8ade3da7679c8b920e9989da5b0c62aea31697771cf89a735b18a54c62dad3a30eb683cfdc72918637c9ca9e2a37c59e72a76985556a56e72d32969cb35df2d)
(b 160
(b 173
(k 0x1772ef3d151949299e8a88cbaeca4aecf4c39727ab890943b145a54e5fcaedac2ab8bd998bb5dd67f47)
(k 0x14ef115b08f617796153b4c116b56983f8ef3bb0c2d55e7a41ed3b0861d854edf326ac91353cf4538a7579055c8bf20aaf1615f9693173f82ae5962bcdf102e3628a727f05272fb668a107f9f8bfa48b8cfdbe025b8e367ae31c62fc3ba9dc26fd1c5c465e149ba9d7e32caea9e7b1361882d6c428a36186f578e5272b515b45b1507852962be7e2bee218d57cfe0a4fe8e27ec589d847295a2a28b629055a845b155ea715d11747b095da4ae5a72934e5762629c32ec7371396993965e5e0644cbbb14bb97765c0cc097fa5867ae6bb8316a22d7229d9e29d9a52dae2eeb965e5e0a2ecb0bbccbc1462a72cbad8d7196526966ed352b3859fc14ad8d2dd67e31465c0ebb13948870b9c294b9aa9c61b845c8a75db5ca5959828b9778b953b4c53a7e556965b672cba38cb2bb591639a913aea9e7b31))
(k 0x50462ce4d593f62c146695e584d2a453969cb456d96102385c62cd9abf09966b2c5fb7d8661466cdc5f95b0db6b62d8465cacc1d3da7291663bd7e2edae14ee117e9d669b7628b726aa76789d0e253ab4ac959c2a564d443d854ec569861d7ca740c9594fa7272b58a779d1ca3ab651ca1c0ca3ce56653b844e8c34cb359731))))))
(b 113
(k 0x73973391ce4846188b8f1865d4e8a11e7054445cc544e8df13b339cc5c2e597213ad5c829213a92909722c8d5a484909053aedc2ac4d3b371ce37e2e22eef2e933af85cc142fddf173a8b9133dd9330b74e3ac748e8e399c5c598bf8b9395c98723b39290b994a74598a761973239ba1459853c8c658b332e471323a59c858638c9cbbc0daa771c8d72e1)
(b 116
(k 0x20a274fa1166f3a8b308aca68ea72225a4eb0508e2ccb4a5dbb318b3a6bbd0ab915e4145c8a757d1cea1d66ead1de1648e96f8a8cb919a67213494c5432ceb2357959075418755cc8c4e4dcd54622cefa5341be3c854f843e3eb31d13123b7709b933a8ef23aacace754b85c9d59715828c7c1435ce215f5d23b514e4be2ee7b8ab2e42b5)
(b 112
(k 0x3eacc90a6c598a7619132631509a2cd2b21475caa902a484599174710e5f92117f15a3c0c3b8775f9d53a25287061a3c7491b8c474de286aa20769908949bd1da3a2c5ba5271abd2ab92725660a2cd5e1d4bb95f054c62a2bc2fceb71075948b357c1443ba22e4eb39918a13561d5715093f3235722b77828b39cae63a0d71d10e5ba529c8d78eafc4a5f6df2725ae522a2158eace42b5)
(k 0x6b1c68520620a7b14f03429b45da544de0a1f72971891166af14ee7a3ab48a836c560ab50918b9478193a22251e624c67b03569235a90313a850ef8195b1312e2b606e3485c2454e114290ad5bec3093488930f6a75792922b211cf055a890bec8b85f30aa73d882a9e2aaf5d85dacc778bf81abc9191d7788acb60755207212465de521d63a246b5598a77393f2bb1527e64ede574aead6ef232d32181c148e89322c49aec3d8a73a8a781abd5a1767b1b7034a91523ba523b4d42d1d72d7)))))),
⟨(b 118
(b 120
(k 0x6948eccc81a2493891428b756a9c538678e8b993aec9496618eab938910c6b52664ac22d1e4e4a4858eae4b1b354e253270b93ac75764a423d73271475ca9c47572aa947579293062d6de1b43ac1e8f1d76aed333b28e51c98ad54591846cc4cd115bcb1e52514a88a3ca51b79554a38236972b30b471475cbb653272a23b6a652d4f94c76063b44fad4a88c72f36d0b593c34a3cc6a64c4832ee2f2ad76b1e52246c7a2a35aa3b45f68e4a56b3122e2d6622d418683c2a35db1d5dcbc39e3a29ca2c7606585274545e6a648e8b1d6a8ed4ec4cd1446c55771b)
(b 116
(b 176
(k 0x4ac5cd1c46899d4d4a4a55e2f2b5465da2b4c314ab9a3a9c4ce562be5e08d76ca6762bc4c8ec2bd5b3ba3aec9093b9492b2bf2127f2fc392308595a435327f2f5a890b9cc992b242e7a98b997c8eae4849f93faf93f979079dca5da4648c8ec999531732147969bcb9c5be42f3cee8eb1)
(b 160
(k 0x1db3f12b7692b2073f27f23a9ac4b1a5a2931995c6c968bbbb8bb176566a6b125a99df89910794a96cf470b5b78aba3947918af132c716aa3897639612c35d11bb176831a3476a655f295385288ca39dd7658442c8c2956aa38b563ca606122a527eb12aa95ad4aaa65bf3b1da4ed6a919550b516a6baae342d6863b693298194915da4c0c15eb5aeca54e514a39dd765c4b6ca486d245ad55bf2f)
(k 0x257710a5a98b125eb5342a7a489fa293315f2f13e5856b3b90c0c1fc5aabe562be5a4bcad8b137d842356aaf90b7cb09325c65e207934ed4758c8c9da7e16b8d999652cb2f818c73229f276514a2cec97c0caea5f33c8abd4e3b44ca3c1334748abd764cd6114a9993fb0d1e331d07d528a55d98516b93589212562ed0d9da8ea51da242a59dac6c22ec30e42b125648476d4d62a38c72d3211fe77611762c4bed1e3381478b51822056b2f2644651e46606a39215aac429e1a1631d76919a393b16181b0d1990a94cd4f8b50855aac4a785ab7c53efb0318f5aac4fab3cbd4717229d5a3b5624fd4a5ac4c9344851b8f242a55a89f66ced5f29)))
(b 156
(k 0x12f28e5465f1d2a2b30b9578b52c3279d85785aabcd64a4ff2f4cb1c4a71a2bc28b0d5a16b235c885668cd23b8d1b25e573474c91518f514c431e46c89478a94798d4cbc8b598d14938ed98ca65e28f4b1478e8ad95c0c2972b98ca54aa722a59897b1d6a45463ad4a09478aca44cb856e11ab514a31d6b5314a296a630429d8eb522acd97a8f2957b7c508ed5a9314a4a48b50b6b9a894798a82a728a29e6271e3a63a7c618635aabd1ad522a56cb308363b7c5ac9cb4c76a62d461b7c5ac9e523545c8f3a3ca662252b525255c97c0d239b0b92d65ed507fc78bcc8e62a093197cac948a0dbea628b1515163ca65eed23a266c25262aa08b9186f398d1d4e31c8e94753903638c32b655e5f536fa44538c9256c329dbe25e54cc64bde6b5638a798ca55e3cc296631d2463ce6235467d1e3aa71e64c63ab314e7db1d3eb1)
(b 160
(k 0x4ec6a864ac652263232aa8f099569ad771d2a24ee3a4fcddac652c725a3352227723a493f5641dcb09958f3b94b7c9497620eed15ebb47861bb42bd5abb25ed527f038e91b15a2e67703103768a8db652b16392d0b563949958a58b8b5252cd57cec265624ec63cbd6aed6fadc6f96f8e89abb6c24ed79091a0b7c7da5e28f239dd251d25e27f4912ec79dca5864ecad1db2925a4a70adf0b9468102ad91ced223a26b5d92f1daaecee53492522b456d24bb2a3299dc755e27f490bed4e771d27645dbf2d18e5298d0b92beb1cdbb676276c323ab9a3ca6b251ca3c8c51ca3cfe4654e531d0762befe4a45ccbdda4eec749a29232ae4fdda4654b531aa296a594cbcb78c976a473b09956d1e62a7)
(k 0x149293c92b3692062b48cca562186ad5d92b2a733129a5cbc5dced3f8116249e8e8d929252a7242bb9d8adc843b55b7d0be2c6432997d446a94e5dca8cfe528cd04a393b09f29253b10a55cd454e1dc9797da3da414aada3d45762af53205aa2432916a76951abd4c94cbc5697da995194852d45774758cc458903359472a72f354639034893eb1a893f1db2f354a38c3768955c83acfd8eb19489931c25631e8b3b9195197a44b78a5a993ba395d97ab42b3075bdda1632ba99a531c98ae68e4ed3197ca54e2b48d9d437859a465e8da3429d5a6ca9441efa6184a5e62dd22ada3a643593147ac576af)))))
(b 163
(k 0x29ca492b1db535853e52576df177252471d176394dfa095927ac78a8c527715246e58eb6c918b19e93d8c919077918db8cd852237c90c653e37c486af472931912babcf576f9171909218c86f8a98ccae9215248d6627e929d9a1979fe3a4d431e462a5aaa728e515aabb12d6ab7c4f96da495d0c7b1d866b198a96114f29f5d0ef6190b945853f151aa58643492c33528621cabd865a64cc79dc0cb193b63c8e4ad3)
(b 97
(b 116
(b 187
(k 0x2a49d89dd24ee5f4339dee28f21a2fb19949538e9292df3b90d849a9353b93529e4854a4f1468f12228d4a28d1e48576772cefa1dcb78bb3bc867629c48de4264ff4d242bb2955331135ab8a755949d497925a2ee639927f3525e5151928ea45dcecee2145daac7694d42a64aecbd5315)
(k 0x12926b151332535494925157299fbb42791507554e6d0e252ed55cac8c929839319193199c841de92244909dc4ce1a7fb8881cac4a65677b095730e2fe2ee4677819230ef93abcaccb92d8199fabc8481bb66255cabcac95a062b5329a8e852aa65219c8687cc846fd26e277478d53ecadbb52153ca1921a4993122a50feed0fa31d52b5a7ca64a3b492e0492b5464e5616a77a9c8ca2ca6624fc9ad5d492535d5162b2f2a667c97cfd8a53d6a4a6de216464c4ab8b597c96064945bd028e95f928b597ca43fa2b03769152d2636da4a6c325638536066115d94894d7607610b78195d4bc5a4b0d76074f94c96433b))
(k 0x40c9291d5b9470a3d26c28115ab786b9c3b6b63b6be1dbcf39f219d92f5d8ed27f2908748d6497929a9891292bb1493bca676b728e24b299da9e2a51c90a8eaf096d855e27ab734eb512b7dd1d235324a1dd5e15eb55292b2865765eaf6295d1f6afa3ca61adf28e55c49d1e5651e762aed93022ed9f470a7328875a848a168ed59886fa44aeca6824848c8aba46562ce4353147486bb29282e52ae0ef339088b146770ee91a3b651e51c9191d9e96a55e8e242df41d4c6cd14c2845b7d47aea8b291576faed5ef9))
(b 91
(k 0xe114786b9c57886b856e4a45397627dc251e533b1639dd4c9e8a794cbe2adf094a3db22a6cf839332561768b99d4d92233711bf4772be4a7883cec52e2aa990716b774fe772b20e41ea62d44ec1e77219492b276a32ee37e9e4c52576b9429ebb15819212624c6a6e599a324348e93b17650e33499888cd253ea3242e52323845193a5d87762df462ceca998ae30713254c9e214bbced0231497cac4ca1552153774f89118b19027a0e624fe92bb232df3bc568ed3)
(b 175
(b 85
(k 0x3e491b1c94b645a89118e9391893a1e063b576db2524a4ba2ec8ab650edf16a13e9d9089d1be2e64629e2b792474d2ee8e37ddad3)
(b 73
(k 0x1330a7628d55dd1c8e95798c0c638e76792d6d88f20f3126252e4b790a398a9ca4b7da6181a3a3b492973110398c95777d24614ead33ed5869718e92d6d883b54abc8e622627d2073b8ad4c53848522d57c90d24731699176da2b4522a3559a48c27aaf91c349f8a786c55be354a2c8d077c90d15a8f0d5c091e4859a9f14b91a0f311451534bb8945a490329ebb15103ae92ba58fba4a9f256985d10f3b2564c5064f5be2458f1541db729)
(k 0x1292a7151aacd0a7a9b9c908af2e2872e3538693b16a4f61a495db298ab7c5c8abadd4128a31576af2a63149e13d4e9f6a8a366be45d92b2f32727af905cd2e47312071d17715a98639b19885da45f323a2892b7c988d57c9476f886de58e8b18e41d1e9f18a48cba83ace52db24a3558194949207290c7969fc3065618a516a93e4623a4b6537128e516462ee533111d4faf2355763554e53cb6cec6a92d76d26532543881aa4a996a31e96ae8cd306a96aca4525aadf14795aee2a2ecaec54cd18e31d1e3fa7d46d3)))
(k 0x16114f1d14ecd14e21dc2f124254ca3ca4e18689f0cd53d844fe572919b538ab7c51d8af916a1753a0c73fab4b98194722b4110687629230ea4ae82e124b2954dbe156a109e771be875db6c928bbc96522a6b52eec517743c0c2d50b23958549255aca5da29729172628915ddde8e13c2d69e9d146c532227e1a2b6622a64a2d53a21d8a7f0b50b6a916b2d92b7c92aee42d311e48e2a948a740cadb7e4a40c648b35aa3c48ececd14e2765227c6db85bf25cd8b50f192aec648b556e4adf1256dc0dda24adf2525d8adc95bed3908e71c24a62adf1b2f918e2443b923598def209f23126305be8715ae5479191272337e9a106ad5db6c5389d0fea90ef792684554e8ca169a29c9d479215db4e8e99)))))),
(b 107
(b 106
(b 104
(k 0xa715dbbcf4648a527af5888c2ab4a0c461b2b15a0fb0f54c9c8893773a77251d62b6662dfb90bb379ec5c979854e8838392709d5ecac4e9854193b9ecbe1a5061613b85879d729)
(k 0x4cd3f51c8892ba2f1c486578b2424465f772424d6e23f68a29c75cf65f17161459474e8afa290318f655052f2c321949d73b1162eca0c5c8bc95f2505253f64e5153522f4188919133c1a8e811370eb2f8b92f90ba48bc24ffa4890be4b8c9ca0c64418c756c96768726e43c29cfb2f8889710f88a6f2510f85ca5ea15f112ef19a290b1732f25f27869372530b15f4930b27172c79093d08592a0c31eca90ca44967a4950aad3ae76b1106445162ac888572ca9d0a4a4446675f1364f5561d54f2f2ee22c478567eafab44587541936a53c84d15a8550c23e333b2775724a4f63293cfc4ee3231e43371458788310aa727ac788cbd62c92425c64e2064a42c5cbe4a493bb8c9c4ed2e19d52c79485e54f2f2962e65e17aa7acca62307))
(b 155
(k 0x125222466ef3543cb0a2226cbeab511928c109d5fd851126b37938478bf4990713ebf5d86913eb963d9652f513d95935938bf94c344fa6a3e45dce4a4ca42ed5b27a3863ce4eb18f29a19572a293d265604521d8f655266f21)
(b 162
(k 0x83053a4907558a9638a1c1d155d94119f3724a5250e949474568a830a955a7c359154388f9e84ea3c53a7e3a13a8782bac20d4a27d2a49c1868f0514b4943aee764ec5dc142ee0b4790ae49f9450f3679da0e5054357ca0cfca0cdc57d2b351765049bd4442d26ee0bba2c166b3b4394313f3b26a2ee773f1261530510ea79dcdd731710e4ec43a4d4e112bb5b9334f89addd3b5590507b5da1c3c95934aad4a4d482929ac9152ce9fa2ccc2ae8a165761e55b3b4aebe2245d88723b7756cec948c77ed6431d5a0ea1dc72935587eee54e20b774fd167e50455949538ab9a89ad7e834510e28a61b2a8218eb116234e2ca2cf6ef3b157219bb245054e484bba9c21676c7b7883282c7282a7a28b710620d164567b0520aa724226ab7a0b1e6e5c447c742933b9bc141de761b139c149bd0692a77585293763d0622e7)
(b 92
(b 161
(k 0x5bca8ddca2d9c9fce457e2a57d2a2bd0a21c56cfc2b50f773c8eb2cf450ea595d2504abd26ee87408875cccca08ad9d82b463772ef61ab8cf0f2ad136fd9fc94b2a1e4fe82152ad9dc9ca29498a95115b3b92cdc8a8613c98d508f50ea935486d1f475a15732f)
(k 0x44494c1c59e6624e5f1521e938ad8e89ecbe2259427e5e93949112933f085386a5bbd9c49c74a0c9c87ca4a6cac93899d06224f442d262b2fa2b248492593882a1c39aac58cbe2a27d674be3a24b3714927839d262aeb24ebb1263ae3a9f5c8ad27a3af0a556ba0d2bb2b6eba4c5456c955f3b0a2aee9253449d16225545dd24c2d142f6aa31e8a56527119794120b11151aac565613f6531c446ca939489b2524deaa7310e55a0c4f62225e4dd0377aaa4d09928930c73bb244dcfa305929dd6d3f93bd487a564ec2b677451772ef6730210f77a4d1e76eb29a546772f8e9092cb614de4a5dc5dce7412ee12d622ef2549cbe22e7))
(b 127
(k 0x23b0526a5262a8ea6c8eb9c4183aa5f1d498bd27b3328a2f6662f66b172a32113f1d4dabc4dd927c89f2762266b375162e0a297e0b372c2ad2763266ea4a0e4219cfd2149bb264e4cc4d52f1719213ec95ccbe22ab13b47820e929b9b88ba0c8ba6d3e4f44db9c52c5e22cf212254a2a1e424f497c54a39f3214d843c5cc90a69b9389b0b997bd41371539c5e22bb08b8290541c5da76878b8a11358ba544f8a15d962cf7a84be225df162b676b1738932ae48676975c93712b292eca2aac499174f9330a3374aae49b93711f2f88863949114fac592c7)
(k 0x4ec9d91195d9c559518b90590cdc83857a4d62445564f888cf57f2f19227d36295ce4745f92f8ea4ceb25e39c3e4f66a9b5791523aeb4a44da7d9e45495cbc9e93d12f059ac5c26e2a4ee0b252772755cfc8e88ecce8a0a588ccca3c75ce32494c3e1a207152cf1d9d8d3d7c8acbca92862e4bc24aab8b93b0a651506ab90a1b0528a868bb1133d8bc449d90990be47595f1d23a2f48bd950622b334a68a06964aacbd9a855b2526bfa691d28a4ae1e5864a0f7778eb2428abf8a84ce8b778eb9c4f62a18e8eccc8ecf6ee454b2ced1d21f25b08b9c153d20ec79ac5e7e8b))))))
(b 110
(b 111
(k 0x56c8792f1ad7c2de524967666e2e4a54ead93b20b2520b21bb905267191121854e1c6b614594d3c494d33b74e1ebe952322ad2628cc30a0c753eb7122ab7485ec9c94ccc938898bcbd4e2ec95a5299a9c9a8ab1456f9d96f9589f282bb9994144c649492709fa2c76762228f1eb279992724f4117613f1da2cec37cd62ee94ad9c8b8bb22e4164a41456c5cde759f90527f0f24a5164e13484ab62e7514182a1e955390f15a23d62756188927620b3b90a55d3572764a6221be7e1d58624f0506188ca54e4a44acec538bd9965e27e53111124ed2b171862ed2a4d8875c838a555658c85d22a22cb79a2c14b39a910b67a2977162e973d045e84d4ab0657eb627dd21164d20e5558ceca097b290e99dc863337)
(b 101
(k 0x13726624ece4cc8ba77674a858adc49c1c5d893b785ecf5633b9b88708ab10935594543a149baf49fa3c64c5851569192a847a450a21526c329e10b8b949298c929252f55dc2c489271226b9d937119bd849c1456c9cbd945c5aaf372aa16915894126a23f032126b170a0dce4e12313829132424fd966e651419396594c2d4621cac9ce11643650832290556cecab88f24223316b1243579b9452de5167b3708b6724f579da441068f559294fa8c58927439174faed2ae9)
(b 161
(k 0x3a4a3087a79431d33b14e5953733bba548c98334e6bba66a1d30590892ba677371160eb3353987572b64651230cea35e1ea9266246764e5432333b1d3334a856ced3326a2ed6f9d838d7e66951d6ee4ec9da9c50838cd4389552a15bab9dba66ebd)
(b 106
(k 0x8b11e1df16912e20ee911a9428526ea90aac10ea1fe1e1653aa8dd228447a154e4843bc64751199bd1c65d3748964a158af45f82c32174a2e9e1262c66e50a2caa24cab92753a8c9286f7492753b5c5392581afc8593f9399d5ec1a8b35b9bac5224955b2c249633371258cc9e76ad)
(b 126
(k 0x19705508b8148a77372343fc9b93522752ee3a49ba252220e76850919da3a13745c949bc8493921bba2649c47c866e917493b13792a454e2777728250445c1677378ca543a937268a7277194aaa4a28a7c3e224653e469633ab044153f929090ff82c942360a24f572c66f212771d7484952649e12875393526f2140e162449b8c0cdd22b10a0dde8a8186b282b120a879bcee32ad)
(k 0x2ec4dd42545624dc4ed170556ba49586bac4b790558cee6e29f4714616677372ae20b479d95710f3b9bab453d2a15a55a398b5ec92cee6eb174925093a1e8e21e6eb185a445694758a5e43c4aac64a55d2521e6f9f8ad2232f0e656e1e24e2329157ad8919bc942455a9fc9d4e44d3724a9112221e6913738a46caa30329374aa8e433b24a21513a3c1c4aa2253c4aaeca3a44a294139cde4224537928aba464eb12422c6524de4e49d461476d49c48c1676ad748a31ae2d116552ca5186f5f849e570f43a449c8919b8a7a2ca9a464a154a396b9b90f22765ada46522a76d14741e2e4eb114f5693d889215d85594b0616f5))))))
(b 118
(k 0xaf22af50faa51eb0f14a2652a12a9357aec5789994886a0c9312588b0e0624c4cc343ab0d1787849a24a3cacaf14a87c5d76ad1ea4de8a1f65e44ca7a64a7135a7c2ca2abc3ea170d2ba42c97cdcfa42cea1d54ac39489dca443ec224622c3928e7122f52530d93a3ab1)
(b 111
(b 104
(k 0x24e950eb37044c566e514abd6c8eddd2a24f1113f1752ccc4c84ca4c94a8d4e2be994489515a1ccc2a713289528891119994d95d5cea4fcbb8695dd12951357a917a6945bb9d66f0525e4ce521d44de6614a24e6f33a2a24539ce2a41e4e2b499cdc4ca5426666a58baec8b9175692b2bf5b5dd2b0f)
(k 0xab29e4666eb114a89122116324851945932bb21e45d27af94f4ec416524264f9752892a96ee4cca08795e9948e93b8c89f8ba144acc227e6695b388bc3c5694a4ac9eae49497c5c2f4adc950a2f653199ba9c448a7267059f897a9c5ec644984994143c1546455364453ee92661bd762ee320b6991c4af136bb749566e2c49793726f33bba9c9da661c45e889bbcf66f194285dccc44845224a1aeecf1924227a6b34f17c394323a232ab93cec185064f89b5dccece5c423d564164f3bab92724e416435711228ebb3d9bba52ab9))
(k 0xa312a21586b121e4a5628ba844453bbb8875293724e49c8aa0ea64566e758c388cf56220ec30837ac2c295862234f85ac497a9e5249c49e768317a90ca48a9492e25f8ebac6049d9f54f374463219493c2c9da8e5449ea51328ca5576b9)))))⟩⟩⟩⟩,
⟨⟨⟨(b 181
(b 147
(b 116
(k 0x4141727545ab4b4993b9993ad8555e6590de32e2b5d21b69107510a8bce2b2d2a22b6bb05bb92905914705c7b9461a156ba7ad45d9154590520a1c51b8f5ac968a2e16ef155a8c88b9b09fca792db0ca46fc5586a50855c8a308d07e9f4188351b94529051f69a855a8b89fcb895db0ca586b1)
(k 0x9315ec728a6393514adf32cef692b61515ab7edab71519a87da4e8a2d5bf490934c99d58899a288528a1fd86a50938a8a561a641fe6eb1b089b8c3439a1a2afe4e32c4b8b52f4b15fd858e24d6620c20d86e117e5bc83a9a8a0ccb5961b7a666eb50a9e162a20d3258586bd6fc3416aa54f8992c4cb1555aa7cee2fd631635da493719d58afcb48b93ab2c31d622d5729f0b54fab61a2645c9174d3ec4b6a6b7ad56f052da17f5d9390d1654fc14083bba9562bf5a8cb0bdb587d137b5a1442b9562bf7d88515a5856a992ba12f5d9bac45c89110b5db685abb6c2a528a058ece6ebfb0c358729))
(b 112
(k 0x57c2d4ca7512a708df282650c34f0ad6a9f0e1a88b5555fa55cb7828d386cd49b991329cb1551c51ed2385422ec5d88b5c9d59a2cc6f89959983b4ddc7ea6a34cabae473652ae1c5973081ca64d69c6b655e674f5aa349488990520b3520b153addcb1cdf065942cda75d5472e5a4950d3bbd849ad3cb1c76b6999831c2fba3a948e90522b1d7e98316a8d94882dae6e4c4b4a64fba3af434d1a9b8d3a38f30b2b4d1b574dcea2bc67b9d2a0d445b94f3529372fc94b1c518774cb4d6ab1)
(k 0x5a943489cabf09761b4c69ccc163295f853e630728a28e9141ca5a6bb1fa2549ba14972d30d21a16c4ca5e62d326257652fd58852d1c37bf45f88d15e9969ca5764345ac7427e1a2d45aa947eaf4ff052ea51dfa16a8d28f698289f17598d1c7ea36522bcada8ea58eaecc8977b98d30a8a95a72915169c369edf0fa32461d1cca34d5717aa3cdd0a41498b4dda20c3ed3c42c754ab1c1accc49858e95b868e52a2fd16b0d28f1d16693918c9083b2a7c5fd1c2b8b19d5334f8b9a3a9455ccd1a6b53aa345f899868b92ab3115755ad5a6b182b9c236ae18757cc91515a2bd331d23afd1fabda38d329293918bb16fc2b4dbf17)))
(b 103
(b 187
(k 0x10d1bf154c41268f8e9f64a51598abc489669896f0b33fbec9bc656f05175588d55d517df85dbec82a96a231c8cd8443c1491c7526fd2320fe832944ce0d6646499bf442a45b23562e4a422a1424526ad2922b5358a8ad94c6443442e9e56fb07f4b88b8c9229981afc2ed4a2fc2ed4a99a69372ee62166fd08b290ce8ba1c33ae6322cc95ca46392b59bf5f6cb)
(b 205
(k 0x4a4a7d4c9886ccc6de2c465cc69e296bf1f45c414b7ca60f430725dd965bf2e304cb589296acac8c90d147056a9595892e4154a2ec4bac5824c482c645fad422845192b526dbc21c1e916525be0a7517e46566d519226572b165cdc5f8c3292a2dde5215e20e1a82caea62c45cb2c57867658c35fc345b94516a5257267292835fc54ae8bf8cc166f03)
(k 0x11921a32d5f59247152c4409176a935918af58ddc50e3e65cea3f456d643f6b226e1e66a52b24c486b0daa4a448afd625652e2b33352858bf58248d0519a59d6438c5459ac597371175fbb494929998bf17f15327059bc0c5889bca5fa29ebf8685aafc998b19bbf51dc18d50fe2d5aaaf24626e696a93758bf6b22fc2bd27832463f563594b90565cba8dfacccd4a1775a9d48fac45285cc7f0f336c85cc7ca6ccc2c63e91ddc4ca865bc4adde3eb50ea56666a52461be992ceb22cd628acdd962b44ba6491933b0b0ccb12b6f98715edfb08a2afd8f0d29220c126c2bf31e6f1526a5fe6621c5fbb66f0519a5145fcb64630e5699c760753)))
(b 187
(b 85
(k 0x99c1469b2ca78d313169b2e26d90e12157239d5a1971d2e54a6c8d91da568a5609b3bd3282ed5ab315d113336590aa5365ca30b6f1054c567072a2476825be631323263e9a5be6333a7e0c5b8bf5da2a2946cb9498bf65253c59a52b118229626a8aeda686859a4494a3caf17641d7e1226759b4c32907a7922b7828430d952d3c34db26515e15ea569b9597752665461a4a55e7e92928b5139da64563231c47abd2620e99ae48cb060a34c69b05be31c4c6271917293126df2cd2765d6422666226d318598c757634cb9262d9659bf171159a94d18161ca63a9391dad8c725a5ae32bf0bfd4969638aeafec30d172293195fc54232bfb48bfae83d30583b7c166e2fc9bac2a6c150d17f1d99a2f03)
(b 97
(k 0x41465b1cbaafc9685ca7cb7829755fd345d6de29f830b37edd6a21a7755f91d26ad373a4e2ec60bf4678e7d6929baafc52b2c8395520f75a88b9899550b3bcdd5ced33ccc24d465c4c8eb9d27106bf45cc4639030b99bd2436522294b5d2607295f827e62a5658bf1ce39d7f4956448ade0a17f877e8a520625cbb6b0a352d0c40d46e517239c9bc0d224bab444d4ac12062fd2226e2da7814e9ebf528b35ca15a71921a23e3a4758e30313434a98cf155b8d909147a94949ce5e486cde068511623b0348ab57e20c81efc8ed845d94f98c4c428d926f0348afda62ae910b333a95fac314a3f50a2cc819031aa54a9a16ae33c42eb48c8b7828c786c0ed63f452afccb728b32ba833f48d1764166e7ea54b0a9582fb)
(k 0x4cc8b907c196bbaaec999e6cb1722dc5cb4c3fb060a3f45bc1489b4d76262e534d968b02ee62b36598510395931aad44366631339da6524fd176cb196305cea8b4c99aa2b782903306c126220f83b08c1cde92852925d653431ca4cd0ad93522eb37b498708b37a4c157f191964ac34a157e2ff2b22ee10bfd3a15b217f2907165cddca434416d6b70e742afc5db2d7240c4366e8326ebb256fd60bec0ee6224456d8486c9c2b8af0aebf3a8bf49c744a57ed38188323a13cced35d894afc5fc55bec3)))
(b 97
(b 199
(b 147
(k 0x5255326b230c2bb57e252bf5144150a5fa7869d84b4c15062cc8abb58e4652b370c169985618bf20a5f31df733)
(k 0xd317e4c5a6e7192cb12b82a66d92623ec86d3495cc5664c467c15ce852b647c67ddc86d3dce1830d3e93118e5f96f7748a542b641369291b307a1931899059595314f0bfa7c66625248cd3e531f15b29f198fd0c8f883c28adc7ec239c94d4e9f33196544a6ccd1929b7b2795320b1f18329a78d92feca266bf67caf0e3ec5858634ca7ca6631f2b65358653e62395f733cba9469869a15821a73320b19739962fc8cb4c98894e4d4b4f10b2b0aca1586832629520a32dbe5a460c64a0ccc65d5d7e2c34f6998e45ce8df65c6f842a957e2947f69d84648c142d3c6f8cf2457e9531eb63f46fc3415b4e8a1f460494cc57e2dccf2334f82895a45fa8530a4669e32656a511948a1a9559cdc2dd22245a6119a7ca4a7c148290520a9169dd56618f0d19230d2ed3ac895c6469c15ceed))
(b 147
(k 0x12d14b4929a282c394c74a690d29b1d4145ab4e5a9ac8c8e894d3c94afd6a2cc53d6ad3a69f73308dbb87d5bc8ca1a8ee4c61dfcba51482beeae2ccab97f52afca696161a32d342882c648e96e2fda6c356cac2e9932d4a4beca0c6420df70529a5858645632d32d94912d61ca45ac145ab4c3ab1dda294b6c348c8a5b4c148cd056737)
(b 91
(k 0x1314ac98959adcccad993958bf4648eb9e67870b599bb48c8accc4546622e45aafe52698f8c8c1494e7e57772524cc53e8b292671dc388ea9f29bbc4c2f719ba828e0d33c398316b33769291f7331a694c656620cba92b851a6b599dc9d3c5a847afc9a17f7542d86b737)
(k 0x364489d4a7a349994f33e1fd66150ebb9e9e53d727d9752b87133c598b328c3428d32664c64689262c1b2c829458e91d98b9c9592ba683bb3e6232df7d73a8c3132b9166fb46882cd4b2cac8eccf1f5712b82807918c913191d64cb364ca196d50b3349cf1f1962ddcf2b26a36653134a8df26a95b4c44d644ada6e73656b7716a4cd2e1a65d57f294156621a69ccdceed0b5699330c32d974c9ddd124345fc14b28a382a32d3738950c93296c5a92b5b65832ab4869296994f63d322458653e626fe325d105568ad1311db24ca1ca7f1f6b74addd6737))))
(k 0x5dc948b0ca6ee4169f1f1c2385972b105b1cdc9886ccc5c25643b77761bb9611b35fa19291bf4f476260cdb1c148aa9e41573199be0cbb86cc644c6ee96c1423461d3db3298f90561c65a1c65ace6f972be32f312b25d5db772b2566634f8f86fd152d898acca4b0b2c56885cf959c9c166f5b1be56f1e4366a4a43f632c321b351962ce3359a791d8997510a658d36fd666f3325234e9e334a6ca63a37c69d84a68c2ad61a5660b4f185bfc76661dac32ccb08b0b0dbf0d1616194f1db6194b4c2dcbf7099a2555b05085b0866d8caccb4b6585db159b8c3186b70bfbfa14448bf1a77f428d379ad49a96d17ed361ab65703))))),
(b 145
(b 175
(k 0x3ac69ad43160255e774d2a22e74769cc471931a3931263516584c4aeb0d8ad394c345a8b5629be1695b996d337e5321276263812e6a32bf492735715fc3945c994dabced8a2fc5f8b39f4b3b1676d35a850a9448bb45554ec52d53164c3c468a118665ae48ed9cca34e8e37d0a2535d1a7452d2a70d3516ceabd34164b4dbda6f12720fb73186245d75769cc58a54442ca4629fca6a9c62b242195d2a31d2773975b2d6b23)
(b 189
(k 0x32e63471a74d1296992951d970d14a54d9e29ac4b15a66f997150d398aa231469ad60a949bf21)
(b 203
(k 0x624a39479dbac6fd0453862c059e4147ab15a6739bf150eb53c34808a59d96f29a38d4ac52273638c828c569a5c71b9d562039728b33a986acc162cedd7191c63455651dd63445c986315a73b1a6f51bf014b8d122b5319eeb73c8c788e362894b159e3158e224c114eb514a55e762968ac5699bf0f139918d9b4e2a31469c3c948d19cc8c69882b4e9a2d347948a6b1673192722d34d8cc76764a46893364c641f5a323052b26331da78eb30e1acb)
(k 0x34d1d0c569c8467a42315d7192763469f0f13b054b79758a21ed368c8c91895648d3252c315787c5462a2a61653230b9718c516a5358b8769c6462905abc767630c8c8d12bec5518b52bec521ea561b4c8e8c5878b9276c591bae6247423ac52d5462bb1561b4e424ec98d5c545a61b6775f0eb48a1a24677470f19dcdc2af317584564a540a4c598406dfe76232b9a78f128f31aba945be76176429b987918699ec53cc453c368eb5cfb2c4c45ada549828d30cb16ad351c1461b7e2a2d43ac161a2fc65b4c9db049da9e455adabb44538a1698d376b24df878d3193873b471a0ad115a34dda32422bb5a35f16a65e9a4c62b3f20a32e622b62a54465cc469d24b7867e1da715d6d1e321d469b1e31f4f4ae1c648755ad5c4d5a61f6a634e76d10d32a8a2b8cbecc461da715d6d1e46e7))))
(b 115
(b 157
(b 140
(k 0x4c4508b516aa1c59540c9495488a26d6a2dd2b4f1765f9f4ab8d3a497ea516e5f8bb2fce229c78a558205963b4c5ba9d533b29e0b6d3a69455396a1f444b4e32c913a0c727c8c52afde227413cb671698bf0932464f4e9c4229e4fa1e448e527d29494b2542c3)
(k 0xeb276f12764ee26276712269ed30bf989c64a498a95e22bc98dc461ca41e5525bd5738ceca787161a95a6cb0f2768a28c55ba945bb0e1a435d67189aad4a6d44b88c1a29699ac34536c60fba79dc546188cd3e6aa68c1a28b7d3e772969d9c7187d186cb094d157e17e3b61c35e213a5ad3ca6949949f4448e230d42a538629faf5498a274fa14b4f1f4e33b69c0c8693b989c60d67116b692ca52652c32765ee9e94d349d8c3b5945b993bb7cc5a62fc94c5465cc453d874529e54662d3145529459d8b3a94d8d3e530d78cbc8a9418690d76898aa486add8e3241c56aa513a0bac7549675acec8295e1f4a15a9934d14e326a944adda6e7))
(b 160
(k 0x84cdf2c99a046995f7b8ae9d478b16de34e473b2c664921a98c3246f113a55dee55ede27646d39db2c434a6c054a46499bc5da1a7ab1df7a954b7bb68e34c998797ba94cba98f118ad31d6535a634de2c10d3232eb7b969a3a945f90507761e144dc65a661de2cb9dd9c5b996768c1183050e23eb2da6e718a4a5e2205ee34e72deea52a8f734e69d03db397b362e8e1967d095408d550a96a74b1a64a494d249c894bd6923dc9dca5a7856189dafed232c64c8d4705fd75eb2998929081ef9b37baa6a50512de8162bb4659577b96f919515bcc162cede32f)
(b 166
(k 0xbb0bb9db14699925d897ced8b4d18a31480901d09fc25f918ed94cb0b3296985dbd4628c73fa52d30c769b2e628b00d698e3149b58c5146c19db4e06304c773869b149db1d9608b60b4c4a8539d84564b1df319027d2c286a658e770309d27880e1606615972930a25b852534bb0c35a631c1f53a16d96d31362bcea0409f6a723072c96a96949a85f2c32463e5361d4a7aa44ee06810b2f7105519f4a3860e44869712d3872d3930b76fa7c0e76710ba3aa85a6b5)
(k 0x14523a8b14d91a9c919533e8c9539ad147652075318ecb8cca491891b4e9e5254a186f78691d23a28ec586a9486840ad6474f9790d2629b21af1196164919f4a91ee05b19c3606715a8a92c6810ea351195a993819c582d30c169afc2288b2725be63231171d2cf194086191481c6552c59dbac949ce1bd297c8768c39dca65e192f918e30df258e972951c53d3a40ece2fca2a9df273cec59e5254c61b4ca91535fa869e4c4a9152c59d866d86a164cbe46514293237cb0e1af5))))
(b 157
(b 112
(b 91
(k 0x31498b4c6f8c32767d69862b7c6296c5b850d39c80b7510d36969cc4aac34699824bd8b399d8bf21aa73c4908f1a884fb692faab4e2aeb1524fc4e4d65b6090dab869b0467b162a1a44ab057e0c2c11e5929b2da57e6251f3a6346985b6299e1c5bfb52e21d6d32de1459ebb359d8c2ce434e9b35abc144e5d616c82b7c81a8c38b0da63ae1b2d)
(k 0x23490a54032959db045388d858f94ab24538af20ae7325be0df3bb9c37c22b0cb23e4fa695f88d146244ba1dd1a0ba7740964468353498fa783d1468d18f90947c59471a97676711021925934281978811473b4689ad5cd3d3c3511b0306945cbcba7d69ad4275a63246992e9a0c9afb4c138b49fc1652498b51527d32670d6b8f12b5f33f470869f6af2f9d897b4c0fb3b69c8c58da64b66267c6f8b5758b55f1bf2f9da1c2c6436ae69c385ab4e761bf3b979ac95408afaaf210b5cfe2c36957cfa0616d8c5a99f9792f818d3ab9f44e89b8c8af7894725f575a9731024bd53573ececc8b24bac5))
(b 124
(k 0xf5182d314197b24e71a634df259c3ab4d823d459ec33b6292909b9cd5cc564cfc5b92162921648c9609cf0b13b59c9db04c0be5a66493b325cf19)
(b 130
(k 0x2960abf2b44be2ac528a1d57e0779d93bc8ab4a397f28ead3a838bdcd62b5652cf2d3f94ea56094f0ba7f2ce3071624739a7d3434adc819033a88196cba2cf033667114f819f4d33b13ba7ace3dc6a2bc3f9a4fa07f4382542a55a8b1e1c9d886d5c86cec43c554b6731e2cf3b10e812293f4ecba4fc9cd5d4b0326a28e1a2d7495ce624e4a2dcc4c5875f9dcbd8ad310d968c50fa21d8ad38191522a292a598b165ed522a4ec62c565e2fe06df)
(k 0x11514a295fad522a4b92329efd4565e81b7c3888ab154a18b2913a970436293f8aa965e59c5085392d3f9c4f2a5609654343ccc45867651456aff0b2981b4c16d5a29443ad5ee1821d55a5b0e2694e9be0fa750fa21d4e1f57e9d11a2fceaa1295aa294a4b7d92f9192142c97c8bf16edf8ab9c858a1186c7186a7648a714ef928abf31c98931818bf0ea52a85f2c36a86325a9b18a832063150b63d143e8c753d54a689fc0cfa17330a5b03988c585a8c96851a94d5978bf262a3819297c83a9e582c3699051a628ec11830330cc46455a34d4b0b10362903146a569b0d9ef5))))
(b 175
(k 0x247679dad40d25bcfad35a9311bf3b62a04a8931a3aca0a77bacaa8b4f0aa514d16f0d819396f8d9ad59628491ae5aa34c3e94f50b544386b0d70d15198c8e0648c98bc59605991b4dbeb522a4c646263230a8b4f2a48d979f3e90d21b011c7abc54b396f16b57cdc8d2243498c8c53b3c8eb7c4e6aa546622a2b58eb2e76c5408c518ab68d39d99598c547e95728f1569c842af31628d329ecba3921262d37b8cbad5be4c5ab1d2a216b5127731818538c5a8d25aa29c9dcc5970d52bac6a8a53e881b4c546ae2e692d519ec5988bb262545a6c50ed98b562a52469d443a8ed22ac5409310df2952b5626292f98685104515572d30fa1f498b4c98b3d8a8191bd45c8c9458c953a7e4a45b6522af4f8e8c50c54da2e434d4fd4ae3)
(b 91
(k 0x10e4c60b5720b670c3698ea4758a20ab518b5f07169d9def3b01d5a8b93284fda73bb3869cc44391db3ced8b4722a242cb999677b8b58190d20721187156a9310cb98c34b48df1a731476ae39e9280c84b497b2db575a662105b8cc696196d37389fc06cf15a38609b465b9c65d9c739d4388c15a9be51c3e94f38ad596f7151898a7678afcc4a8c648e861e5d1c8c9578ee459629c45c745a4a28b7391471d69c66cec526228f31699391be2734f65c149c96930f39a7b4e324c40d787a798762b4e1b039dbac6986aae48cb265229ed51ab57216c9908cb1d73529237d49859498cc868e59c3ad9632e434727e645964fc2e632ebb3b1429f1960c0e76e310e868eb27e4fe96d38a8c118a2a5a7310c169c2e4229c81ab45c8bb3e94e2ed159891561b546ab26a6f5)
(k 0x3e45595a2e6430319259d2e6092981b8c5c9572ce0e3396fad62acb))))))⟩,
⟨(b 103
(b 141
(k 0xa330631ecf231ae2cecd4ec8fb5e66273450d7429d494d1e46a71ae568a336d4e22a7563aec5364628c51a754a0a77ec8cbfa3b2c9291d292a75693d15195c84aa8a8c253b9ec545462a2dd7f1da996d29283106f9212a714b5f94b51c74519b73d948bf4f42f675919554f62ac718e5255f91a9e8b03)
(b 113
(k 0x12336e3d0ea252b90a232ced3b3729e1bf3b91883d3c90ae5aa3543ac8c35572c31230d07b6ad3c3a8d58fc5c2e6533bb3a146f875c199f146859983aa6ccb1859b89094b3ab0f2f2922a1454628d22df0e3334ea94cf8790f6914e8690d39f0d3172769142b142fe2a17e1a58f370afa9c74a9929b5cf61a5dcb989becd73419298e9f428dbe38883cb8cfd4e3aa50bfc2953b9a464303)
(b 120
(k 0x53cdc2cb149e97e40d8e48c850a19187f88c0c52cd22fc88c0d22c59d8bfa7b0c6a92326e853167629c3d967e79d421b141fa9791a2285a2ae42e64640e2232e4e35e3a31461c9420e23035f929054b2d867f0a2afcd7cee069163c34919b7a399f62923354a2b150b172b233f4b5d87b7795928e912539f6290d21a8e8c788d748e86f88d2c8e8ab639455fa4606ed)
(b 106
(b 147
(k 0x49494c748ac441b39ba458e22b5d9e9538ec349b9479594d8ec842fe563e64257c7d918cbb7c52dbec7222a72f73d8ad143f9235f8aec84a9c5491c95be485f2434a2c567a29cc0a4443848b1d7f5d12941d2e233b)
(b 75
(k 0x14718f2326629f2963a9cef0ea1053a4cd23b3828a468e1a43a9c54adf07d5484a5f2835f85369f67538291333d9338bd9c90cdd72d512260d72246762441a68ab911f2ec5c2979fc2cec52c5)
(k 0x5fb2d3d24221dda52b7ca58b9bb8dfb38df769290a194bb435dbe37e425b5da55db85fa942fe1a2fddb294f5e67524e2eca4a1c48afcbbc56f645ca59576e22aa52a69129c7eb2c8aaede65144cddc515334fc3d1ca4855528f3768a70e2df17ecbc2ccc9b9479098f297939db9e2a437e1a54cdf0f231222fc289f420a443e9166e22a9b0fabf21a51f6eb93ab54515522fd4a2130d4885904e514576533bbba473e1945288a69c38590d2a517e75021b58d2a11072893d9da45e6c517248c91e0c918b9868bfa7ca46585772f9330b4b94a7a60ca9e4e473b9b8a29d4a5a442fe434fa38690d39f2129115234869e18f32c8a5ca5233b62891252b911e52d0677b7c77a9c54d1e41afd4a9d)))
(k 0x86d1c37e1b03187a39214e90d28e445be2fc6eed286486769181b1c639474d8bb52972cb1ae3545472ec51fb478b9111472891181b1c5d8a94db15da35c48dae5ccec4760628a88c0d8e1e43cbcd8aed136b48c58fc5eeea71365f89b14acb23ac58b8cb868df276c5768cb16765c8c2e70e4350ad522235dda6fc0cfa17edf1be5cb2d3235ca39674285dbcd8b17136146876bbb54f4d)))))
(b 91
(b 107
(k 0x9b1371113f8a88ab4e93852221e6929d89b8acf49d9159fcacaa88aaed064a61249c744d985348699da0e475de25cb90aa6914395a3a913b94720ebf3e44ee862fefa2fc9ec568a17315889ed52c3111a489117e6915a790ad4de05da41c61bbc83e1434a6ca887e9a67f438b9150ee8ad0c56a6e8a283110b74886d176b72b487850ada2a6c2dd2245ca2c45164fd0e762b4569e430e5307116efaca9caa959888ad1bf1516ebfc293b17f8516e9b5654e26cc2afcef8e9111878bbbccfcee7acd)
(b 113
(b 147
(k 0x2bc57c74418ad196c38ed94a7951909412b2af8892114eaf8eb5c8e986ef26e614c2d6d3d8689cb7c41e5ca8c76422531d4f5f7152da596b64a62234c90d6cd7d2511c2911538d71461fd06215232114b3d8b4c350b11a79652b74f18654643290fed32e2a78c330aa390d4e3abf)
(k 0x14517ecb15e2be2adf10a2d2858bbbc618af13ea36591d23aa323ac377871122c36f9844ed0a4a46d658cf8ba308ea856f89b2ba8510a7577e0c42812a444882542c544191f38a8c0ea4142abccf830a15aec36f88523a6fc349fc5c1873ec37786d65d6c888af6b89f276af519112ba3695d42b5c42afd4e2fd9629f1d197d0c451f45d3f77ccca095b09a29d0b29296df8a8a7839152531d77933297292423ee92a319620c0cc9e6f6fc54cbc1c86841a4e7642893acbbd5e4ec42c1c49e66a31461d536ef5c87505ca14fe558990ea854984751ca451883429114dbbc0ea99238a730ccd7e9d))
(k 0x30c9f88b8eaec4d484adcdaa7186122c3948a72222463ac38191d778fd29621e1481d0d76d70f214e6d8191535d76cf1461b54e30c3e85a54e1420c53d1cda6f5d86199c7daec499157da746993a4ed766d1769f27626e71619f6a9658bb0bb99911659b59e39ca38fd99883afc69d447ee6c862fdf6bb3bdaeb9)))
(b 85
(b 101
(k 0x10713f5313e911962e89f77891122bb6ba349c8bb69891296bb6bab4a38f33e94710f593ed3a51c4f8cb37ab27da7491b5cab371de34d761fcda1a6bb1ac1be2eef15e2454e2af1728efb28e6d5db5d1a48cab9c7a2e14519bc63d64c18c1c8e8efb4e9d46d9470dadb23a1546d94b5d7624444954245aead1ae752d218db61466f6b9b5deed0bf668db6b9370a399b344cd9a223af51daea79485f0c6c30a3669456ba9c1d59a93918af04193e8a30e536702fb1cc644448d175edb04bd5c9d97d8e25277619476bda4369116bd35de85)
(k 0x1da8b1062bc81c363a9313611703c285fb99153be7a12981afe3ac33368e8af91891538ef20639d4eaf206916197324e8314b57a9cc096d4ee971d5db5c948ed1398bd1c5368e7128f1d5d8a2d1c9aadc54b0d4ed324650e0648c438878a94b91c0df650db74892905f30bbc889111531517721c092516f154d835cc3538ec0dda28630e7650d22515f7030da60c4d9855b7797723b4b1375b81bb75e48ca1c0c778a1dde06912425162a56cda456ae4767eeda38ef1f7230da60eae5dc30cfcab4728e55eb651d76ed8bb1c468914e89fb0c9d1222dcad8bd5cea2b66e45c94d9cb3d6cd98ef8b9d46193b8b851c5eaf3317e0b2af3ea74498bf3e8d324b379d94514f1f1a38fd5e2f234295704326a445190da794f29eaf3e95348a148697748ab606cd))
(b 107
(b 113
(k 0x34c55ddc61a8a216522743ca9da61e48556cec26daa26f3e1e67e29cda142c30f248dcea742c5c9481cc5ca286dc9977a5911abcef9630cd291)
(k 0x9136655dda39136690796991d88cec108851c86d2b6766a8932aed98e42af77cdced235b0d25cc739a62e47488b9c3cb4c595a69b9dcfc4453651448a4c2fb1e1a5dc4755e910af88cedce5145dc44c28ad2453757136851366d768971229f16e47cc6e730abb1119d8750971f368a6d153e1b4c69b5cb6c48d2684824cd31f26ad3ac90711e42ae68a24d09212870934db02a2c545bbbdda10b352d32726a20c734d26a24506b72725268b09122244f21e50a938b975092b4eca2bc73d96228315e534ada53851cf4969c2488c9c93847ebe9248f0a4f45cbbe23459da9c19d762ed2e4a49d99b27b3b27c5425bbc874893b4288bc8c5091f5cabe5d09e2162a2e60e77ca44455e41c85509a70829d5c8ef1298a89d233b3180c8933b12627b1521e7691091508b7bb93b9f9a516c3))
(b 113
(k 0x3bc30e0c54a743ed473316e30eee06a6d11fa2a757247e2e1c4cd9210d345239453dae4a299bad99b1a647771232886bb57071719b28b83919befbab9d48688aa8da631d5224451ccd1f619232462128b0747c918d39dccd722a437df61838ab562e222df9d8a9b5522c315a3ee3e37c2eb55a635522b71ae4ccd0c5dde043830f75391838884696aae6ae85)
(b 101
(k 0x144db129d08924a692a72a622ad32aed7539532af456d9144568b3f1a62edaefb1aa8f83d091e0eeee7db8d5368db4e9339f8d709d22b6c4eb0c8a8bb6bbec8a9738bcfe8e5dc69a9c7386fe3b6cb8837aecee48c37a1cef54b0c515b66186f5654ed7246176a76b8632a596fbab9d4698d7a384bbbc3b8c36db54b38db51daea722a14369333ed764cc84c74565df11538d7619331d4bb30d8eed)
(k 0x75106458fa22a771068b29a7d698690fa251548ba154ea922e45c6fa1448d1c54dbf0361a844d9a651c578af76b5c5391d26aa73188ebec26cc6a78490351b4d7655ca39336ba9c6b917a38d776aec49d5e6dbbc496567c8d3888a91b651153831af538e8ef9ec0d8624445dde852ae29eee55e2f47048b6cbe5d87510a6123b472b73353bb43c854e0eee0f3771844454e6d987af9d9151458aa9c54cfec31458a8616ba76db48c0d8ead))))))),
⟨(b 103
(b 205
(k 0x2224e66a27b2528a444ea9cc0e9717117a8a4a303672cf4b9ec7caa98d9e89eb34b7bb49ed163f3718629c61a5ca576cac54e3e2bb939b9375dc899139bb0e9e2eec510a89ae454ceac9306226c94e90762a943e8bf95c0e8a52c65c4c9ecac2c53221586214b630ce21925fb0ca5b353a2fdb73726ecb937c18992a6cd4ea9430db6668cd63c0e1a47c8fb0c2de758f9074ed2c6b91fa28d79391129e53edf1f61a5c6b94362a94bb86dc466f03768ed7dca4a78c70a564c1452b7c388a54eb2e6e1dac718f53818c51365f9cc5f92b62a0ca30ea32d624a465cdede26ef96aa067d17665917197376fa0699a68cb05d7c92b24a275f337b2b7ca796f95907a182e626cb2def917f259bca42c458afe8a17f2ba98ed099a9afcc79bc0d8620ab78cb6a840b5492ca428e52a54e86b9455fa0e0737669f721)
(b 193
(b 166
(k 0x1f2546134d0cba6ddc58863b0c60e5264e4653666996594d415292c7237ccdc84bb49b91365cea53c4ccdd3a17f8720b4d334fb99a944c939b082b6ef298e8c318b61ca6463ecbfd95552bb1d317239995d2c23e5862734917f6166a0c951da2fd22668b161b1e6e3ec679497d85fb5d86ad3ce5703)
(k 0xa518f690a74b8df52b340fb1fb3a6ec319a275328f913889658e89730659e66a52673761d3c898c9bb889b244b98625d7285b39672671322777528bf08215ed756c4e0745103638a56f832d7f87a6937145998a5a8d3aa50c75fc0d9a2744cb2c37e662fd3aa51624aca1d857f03618bf15a156835f89163c0db70d18635c4eb6e9635c6bd14acc9c2763ec34b9335290d31c15b2b86b6cc381bb4a78bf2b65627aed8fbeca2923247671bf372deed9e9372ee50dda9bcf48fd9c9e8a7a2c8d2e18e275bf293ed9613da2d9c66cdd975290d15a31e1b1313d568df15b3d86c8e071528a3ec5896fa1bb4bbafe5961b039594f2930359c36e3b0d21a59df7279990d094e161a851937725626e7a4a54561c0e4709))
(b 166
(k 0x3268a5158e294df8fcdc4df07230c5398c5419054d9457c8cb5f9431434ae1c21dbf371beed40cfa206df0a32a29f2fdbec917e2069f6fb2d334d0d5192df7c8df256bf152c76586fbe50a2c44ce4adf76937197291bf33528a54cc588cb5fcac42c8d8a48cc98b0d150663cde06c310a48c91d858a4e53381905306d50e2cb2c7039bb343a8bf9990a415da28ac71062729f63c8e06fb)
(k 0x17b206ed26f430c786c7c1ee7a4f61a7dcac9b9374b88581863cdcc6cf61a215f7231aa58488c0e86514c9a6440e9240e7b4b9a9358f8a32073d91c5c4de2210c48df2852262c52ec526631626a524703a2865cccb126e29c1ab1e6a2964e5dc4ab2c99a95be29c29ceaa53533761d64349332e723428f94a8999d54b4564881b5c52b7c6a8cb5fd346589742840e1c58a5c47b2d8a306df17ec552923819032d2cb9bb0c30d7e26f8b81b6e1a5bca190d0eb25c18c3588c781cdc314f72b0c0d3623337683a91f99a94264a2a9e47037dca42c5da4d62e18f29253279990d18a50edeed3ee563e442cf45694b9493da2c343150b17145b3b264709))))
(b 97
(b 193
(b 154
(k 0x4a4948fbb791d2425c6dead819391ab6521a4e54d8ec0c86cf6af2b1f656ccbd7d4a39e616ff1d8194d151938738e7a89d48d8ebeeaf3313256933ab9298a92939c56951abbee4f3f27ecf89eb0d3f3e92b234939a461969429213ee2c26442b3ca73aae46189f15190f7c5393f73e44319175d3ab26af23)
(b 166
(k 0x17717e3258f37294ed19633c7cafc51b2c9e3cc6788382b9c9b945abbe467c0d3e48c52dd467c0dae1f2bb0f93fafccb45d34b48c9448c72af3373842d6df219f4eca55711695659132533732c63b5d4d81a64818cb18f03ab95f19eafc0c57d614398f8ed5e6632c95ddc4cc73caceb578f9031db932caad8bf81d74c9ce4e78cb31dcb330f9af8bf0eac781d5e6efb0916f8d31a729122df4488110275161b2a14ab881a695b5b8c994cddf259456cdc9195faba148ebb5ce22c40cdd96504215af6126ef91619b8ad95b4c3e4de17f3794b1c15f459598599c76060f36f92713740d65ae5dca4c4caecdcee45ca4a787ed7f0e57f2e3966f330f9429338e94595c0d4ac3)
(k 0x12b1578f84491f52b0e1a29452cadf6225db3d14a4de1acb27a4e63b030df659131970dbb9871965dc264eb13649930cb4cc4d875918630e7a0a3b4a6464b0d970d196fb9b88fa44812268b1be5c95b10afb25745bab5c23c56508fb0eac3568b726e85186ad53b243254e44cac94586d30fb6f83ba3d863ed46cb52853d148993310b13a792322b7114f6989156c4e8ac30ad1a6bf0ad8989d5fb1d870d1961af37868d38abee06186af17716b2424e67222df649112c31361a5c216be61861c4489b7d2f3d11653ab22eda622793116510ee45dd4aecf586a523a0b62b21a7f3cd7e156bf699354dcbba9c5bd773acfd8e22c4767e2b6267f222f361c0ddb29)))
(b 166
(k 0x31d2b8709163b1431e66ed0d7568c91b58f371761dac908355b160a2edf232c515ce835f844e9f292534317e4345fd16c22169e4acdc32d4a0d6af2b3ed3431d921d6ae34c20da6c92d2c71bf57428d72b6cb4a9131be53dcf37769451db8353606991434aeca998c718ec915a459b933317231bece8e743a8a3e448c96b737429430fd3488ccf21291629250c9cde4b29152496b224efd73ccdda2864dec247e9e61e57291da23f87c2ab733528a32671326b2310620c6bd85a653df2614769d58f3781b0c5de523b4b990363d54a28adc3939395da10ef9ab8bf1dac781d86662fc92b7c6fe147c867d64cb6f8cb5fd842f8857c885739965ae06c79b9334dcc197b9ba144cd8f039193710e56a9456bb656fb)
(b 154
(k 0x4943ed291f76592cfcb2b3234efa3ee524fe4f3321a3ec869d6ca21adf438fb65caca29573e8a714d86d5d9323)
(b 160
(k 0x129253031933d26a44e8632c30eb7259b9032ab25918c328b1324b379e8a530f3d95c34bb9779f863ddd3da192927a5dd8e4a53d61cdc4f59218e91b9863ca6873f9292914b7516e6298e28d873d95bb481903928a58f8851a646c0e4625c56a9656fb)
(k 0x6fcdc53b4c4d622ed26b0d23efb13f88a46899618fb0c89886cdc3ec8d5a0c388cdde613f46b0dca2ea41f0325a18c38f98c868c34490d186215a689928fb7c8fb13d92b0e06207231864954a31e06ed18640e47451460b6a561c34eb651929f8c54342f86d62b251621424cdaa2b14ed24ad3539770c9acb1447912ed21a7687da7c0d8610abf35c9eb25f6ab17708b9d0c9d6d6c3a9a7079b91327f5922666c9fb7cd3226c3aca5c48824f5ac99ba7f25768bb122bf21ac781a6489903a293f40c6fc95da3244f5174d22256e7ac3868d723ec97dd04528a714ec564845146d323ec3a78a35349e98ec38688d29495c7df6cb)))))
(b 166
(k 0x26f750f92fd9220f7569aecbb8a309f51afd1d19b27948a1ce44a8a326cdeb6cb19a2c3778f95d2bb292275b9b8fb95b7ca7a863ee5659456da473d8e6f051ae1964f30c8ba691f176ad139afb96b61cadf15a2fdcb377d91329f9766ccc619390a7afe728523a2fc1299668a4ca55a2fc5f8bf61b9489824dfd7e2b77f72b3666193b5924ad8bfb089db595b4cb34c78bf4192aad1763e5865746ba644eb34c28df1ae83b0bed7ee59b97f0bf61ab65703)
(b 154
(k 0x17127a65ecb271f715173070ad94929cb94981cac9494f193674fe3a3ee4f33)
(b 160
(k 0x13f1be14e44f02e16193d206616b63267b13a293d0c2e0627378689eb0df729113bb882a3ac2d9e8a3b66a33c64bec335bf0d1c244d93459ec7ca58a79e93a52c7dcf72f2b)
(k 0x29c4350cb6c14fb23e5154e2661a47df6bf13f76945539f6b926a14f1f7296e4fc86a657e106bb13aa35cb4c47442a9c42a75c21174b04a9123a5d83fc7d4ee12e5ae2fc8eab4b9518868bf3bb85de47c5fa9c60dc2b98385fa0c5d91d818ec636c247e9e8e9dc429039fa05cac317621abf70847e9ed31778fbedcacb1a628a28d86e529f338e8b91cb4f13b378699b3030d33634ccdb0d3b4f5163e28c4ea6451b4c5f83228c02532bf4ec34538995fd1626cd1e61e73fa78ab49e0e59c838ace5f373f8e94f28a3e6be13d659be9f9726666eb2a2d9c4489ee346f9d4d3778f853f371f2733313b2b8694f145bbc7c65945168bb37a645dab49e859d3b85a28a7122cda7a14428891064d4c9a62459a2b69156d6626c9)))))),
(b 114
(b 136
(b 127
(k 0x8ac0d2526f171078b89f14b1549c98843c5e929b14b054a87724e8722f2f0ce27e525850ea520e4bd3f2533598a5d254189b12f1a94b9f92983a4a8f0b0dc67e9705b8ba4a839de7a4f499a949c85193e4343c5c97a5c94c9602c522e09dcc53f179f88b9dc8bade6a9489f2b490cdc9bca64ac728e4c66a51c15d333510eb1a98a126a951462566b374893b24b59035adefb3507790ac55a4bc4de629ac5c9dc953e45c1ac84becd576b3)
(b 106
(k 0x9f93494bb448ae48b881949529fc253358a929838c5769335ca5e62831469f8ad2ec25d8b299890321e2b33f0cf498a95983b167a8f20620d8a19c22b3762a5c839de7a25e4e14a294cec50b19e9de929b18a44c89d24ae14795b149bc952e3b81259da5d8aa4c5653010b918ab1948c59392b8790792a2ef92725749ecd52e276922c60e31499a5c35692f9898c513a5a6067ccac52d261e41c4f607351064e9376ad262ebf)
(k 0xbb2c4878774f9499484da4494a7fba5b0ee21d8e415364dd662cd2e31d777512e20c957693d293035f92721f25639d45d97d29715167479590f137e2c1529296bba4a4a8f1299997522b333f8c12933d2fc4bc1cea2932918e19d724a55a27d667f13b8b9358aa4c2a69527625e02ad292bf8a9d6061a57617f15589872b261e52c70bb95ace1f3f2664a53a4cc9ecdd621f24956749818ed4961e1672124aa5c5c9a90190cdc5ccbc5fcf4a4a5b0524b2910590c3ed24d4b78b9494bacd60623e1e7f26e40c9a4d5da27d6640d729d09683a6abb2764ceee68895819072664d60b7516e6eb1988bb2524d20b330ad2775f8b8498835bbb456ae62b0315b0f166166554aac67e99)))
(b 140
(k 0x132c915e464a4ca6624a64a2caad15b3509d6892b2cf5d9dca57ec31479394743e7e56494c1c256632724f0f45d3231498ae4a78bb47b245dc5e322ec6f28e37a5c3b84756abc5d97194a3d8709)
(b 152
(k 0x22e9711774a7c32448c5dd2b729e302bf1733b325fe325d329167648c9ac8972665649e9d67eff768a596f9eba6621379aba62f151e23c51d2b3195c8b72073b207292060f13899d4a2fd73159893123a2e4c5a4cec3a52e4c57e3a56f358b8b9172991035cc6483ba642eb)
(k 0xf7292429914a525d25c89eb14d108eca4b621c94cbc21d2f4926f2562ba60229433d6492d248724a3b6668789ecc49b13e952b5d27591e9778c547b8d52522cdee73c4addc56bfe4a4de2ae98089513eff1224f44fc5c4c652a54a90150ba5e2b72224648ed348cc549e8b19289d94b0dfe30cb38f72073113aed12e2754b4f61ca49a8a532462cec53d4a8cbb50194bfc4e90f122c52c6764f6622ce25e6f25346028bc55e2232970c59e84bca45791961d262a2c63b3b23219e724f48a899579115cc0c8a88362a96528ecc4629338ac5dd6bf))))
(b 110
(b 127
(b 136
(k 0x4f276315f296c3c618c3569715d931159879619dcb53e9bc5c8189bd8c9e9b65216f372072f20a26c5d536599bbe44ecfeb3908b789a12244bb0da3e4ef6116e518b5879c1be65a4fcacc0cacd46025449ec3481da4c9d6677378bcd4a3873273091764d522b3908bb25ec5122b58bc1c9697720ec525b37978b593321a9c96d648693daccbc96c3c3b87736cd62e10f2715953cbc64cd567112862ef034888b61ca7ad45de5a256770312367a99671673f43c4fab32f888a11876d286c59490d1273521a32682566765dd637f2aa5966a4a563214e66f25)
(k 0x12225d3f350a2a2c56516b922ec99aadc218a74b9011873b4fc345d89f5b84fb162e4bc4fcb6124ee1e4144de329f232b91562769f8ec044f93b8cb0e520df411233128a4b46e4b61b051725858630ca093b82cde2e4dc4dec26f26f0590a529725a26f2d2eb3b908a0c8469809172a7215c917127214d9fc26eb3b26322ff0328261d9cb0ab4628c381d1426eca64a77378ba7e6a504648ab80ca45b9c158c84a9a624ec9dcde424c57224224d6e9121a9f808750d6b72ce9f64cd4c09674dd9248529808b322f03252c5243379db0e4af9))
(k 0xc32b216295378bb20b590fe4dd110db2958836ca5766f98877424276523ab0492acd6a494c54a5864a487c5d0721e94c954ef520a4ad17252ed256142975fb0e1e192a78493526ac913e4ec50ca57ec310e25c4da1c55c0425ca6c98c8c92527f5a9251269f61c84a3858b266b097c92f186ff13b8c864c644bb0e422fcc987c95fa28d0310ebb1174a576496068b25e2629f899032cd134c6564cc999299e899dde5e6d20a4c666b3888c540cbbca64a84a9c949170793fa74a36285fc3606c322e45e0a948bb4960658ad5ead1))
(b 130
(b 115
(k 0xb50e67e8c54daec4ee565243fc044ec40bc58225e136573b292f74bc554e525fac30fe5385aa7c971214c949988b153954c359bd44b9318a9078e881c5439ca6024a4214aa990da143114ba9ca4a22b57a889a8c9ac54455321d5429712e3153b1761afc828712930d22b05539130a78aa5cbba6a88c0c9989981c5d7e21b030bf81b0c978f6a7628c5266a71318b8b590c14fd20a53895a8e762632b80c3566af)
(k 0xc31674918a4850d5982ccff0d61a7c6292f27b172624349ec5e921333bcbc99c5e2280b1586f514a26c4aa96924bc62d2442862d24f2a561888cbd66a72564c6421d2798b8a4c16e645c7f92b94c36025893718a8b20a52602e9052d251ec31353d897b154af112fa492f52a9e2aaf16b8290522ea736f1d5c8a75991d20705069a4a6c8bb1413a9c53891b9acd462933122ea7969032570d4749bc5e02b7))
(b 136
(b 115
(k 0x45cb48994a9332528bc454eed1492eb33989032929908738ad6420afa4a762e29c95c14a489553cce22b3047292835491312f1140b148384b933508418ba9dda26c27ca28309b9e851419dc28c86a70758a93d106445364454f154089ec554210a833ca5d8a13ac559b0c4f8c34d65222c4ccbca590526f3d9a862b0e5697276a4c0e2a30e4e524458c561be462ace2624c4c862a154f2f0999354e28e0a62a5c2660ab38884326626a29ed69d9bc1442b14618b993342cbe2230e6ad540e2ebf)
(k 0x49476ca453c3c4993f5393f87afc4b8872668f266a78a93390894cfe1ebb14e1943ba44889c5662cd76e910125f3751cda40cc2a8c43e068b9889f10a20c97ddd564f48b954bba151645d266d40c4fbe54e294528f9a6889c047cd355a8b202e914a0da42502c52969229622a75d9251460fea33494f2e94f3c83f48397a950a44c52a3c84c9e8e45e064bc3cc5c92c0e6eb903bc465e23c88a9c578a53b89d4791153d24f24f497c449e909a486720a6c88a9e2a23c999dc889344dcac88a9d4645cafcac8ad1e02c514f89a124de2e45d4752b949e8b39399bcbc8651cc9c9c94c4c62c3ca4c5df21d4b1c3c86a2f3581afd86d5))
(b 134
(b 115
(k 0xa71dafd3e488836a9d9252453bf6031514684854cac7927749425f23545254245d4f0f7e8c512efd2be848a110f54a0c88a644cc9e8160841d74b18edac88562d3d9da1b493171126e1ce524de7b254ba9e2ac308aca65621e0243c4b92b34c55da2930d0f760a6aa4c5536027cc52b1564adc5064a4d94d2ca49e52878692525e24d2f29769251f24b92553d3453cec929177ea4c519034e949428a14bca58632445bb49a93b9293d868d56489d1333d4bdda6d1924adda126a10eaa761a5c9ba6a4ce23178a94b2ce972cc1635f76c95febf)
(k 0xbb10e3f4809499da9e2a25e974542ee2ef92bc1645659eee4947922aa11fa4ee2a715287b2c66ea7618b8be4254630520a9bcc45abfc5c4b97cca482c5c2d6ce263299f8b525f359bc556ee914a4d5fe84853c4489be453bf4539494f95318b497c8b32c5fb0f2530916553a1eff0a54f91728e97a954f156192f0a547122c522f0325e4de4a59bfd7ed5))
(k 0xa51770916215ce24649abdd361a487a2e45ece59e5eb525260e424a447c856b375090f53ba423e4227d72538b3d2453d4ae529cb788ba7c5253e8e4a606bf292c58791718a4a53e57d2612d523224daa13a9f7b8f74d8a5a7427e02f75084ee4b01628930a792929a4a1ca7b24a29254ae9a59c4e9a453a648c9e67654c3acd5264d4b3cec1aadb4f94afe1e314a3c1e12d1))))))⟩⟩⟩,
⟨⟨(b 168
(b 158
(k 0x14918f6556caa96526ec5a894b292c3177019e897aacc3155303639ba0ec774d04a794955c63dfc61d3e82364aad265e2c55735e570f)
(k 0x13927a316724e93da7c6c2c4adce480d05d246c63d7e7b4b13dafcac4e463ad6ae40e033f1c635ccdcfe062b7350f145d0dd218f5752c66cfe1e43c63ba47190f9cd2c638e30b111ab9abb1dd34315a4e61f2b18a58d8e80cfd777d162ad95b5d871d0c6392b4894b5dd067a61cbcd3c2eef2b927255e4e5e6da41e7a426934b27224ecdd989ce1e9e38ec75c867c069231e0f2f748d1080d3e5ecd27e2d456c065ec70cf588c768bc60633c4ad9ef127e4fd62c727ed727ecd1ae4f4a5d2506d987d4c9f8676293f1415695997b16a26a465907afd5453eaf410b1a7c6e7a35c5ab2c65dfc9eb8c65949669ae80d045a8bcb1d5b2118ea4a032f8188de1c8dd8c909554852b5719a6793961d2490963176ad2b2b920654572916399f0119e254a7e1d4b172255235763ac5d337))
(b 166
(b 112
(k 0xd73928e52e732726af924e5457e4b935b4985227272fab39c8b5146e97cd4cb098526a598675fa1ed2345f261673371164d53a4d4c2ce58e5b5660bf5aacdf2bb)
(b 102
(k 0x35cc71ae31456b5e0233c6bc057e55456cad854d58f691ae5471252c9ad46024d4c29139b9079ad857e971464d4aada55163b8cc28a31c78529f35bc98515ba9cd602614586ff355f85f11c3470a5beda5bea30159ce42fd9a4bcdb2724052a614a5acd7ed1a38c7146cc8abb1d673974be46089bb458a668d710e20da2ad2c65292f6792f6eb14a8b36022ded1226cf18a1fdae3159e24c6148e46abda2572064be8e1a6de67913227476ba1d6658c42672e936c9cb35f2718529b42cc59cd68ead18ae31668d8b294d36d116f26a6d81b5cb7a9e40e5ecd113a396f167394eb3d7f49)
(b 127
(k 0x12720e6dab4939c6c515673b3466851a6d8a1fc5bc3bac6929ba4566cf156273275c927589065a471969a9cd4bcc9c56e9e15bc5d1d2339568bc95f39a295d0489655a21d72594246f27358da493b6a575262e4b1bc821f0a91b2ce66ec7)
(b 157
(k 0xb0b8c5fd255b4715a52d9a51ca5a358e46d9e52cb7d14a5ab5b227c58ab456b045fb34a9b3c146dd56b1e9f390cd0cdb7dfd3a5247528b536c8a8e7c62945bbd8c6385fd273f571ba66828e92dd5f98f6f56cac66836b354a31c3fb356a1f6de28ccd24e31ef258526d707d60b6d5b37)
(k 0x4bc28b7f958bf97a7c5bc9cd0f1e2fe5ead2c2a286eafd4517337978e70974996f518a4afdcedd272c7149405565fb8d5a28db3472a2126bfb086bafc808cf5f98e87bc8b3126bf20228a9ba4d012a36d1af79639371af615fa1ed228c4bd9a4dd8b0126e2b66a2a72fa8b1dc6334939276694f68afc56cb6d3d5a3754fa98aede66ec79c89bc0480ab44bdae938e34db344bc97a6c80b8d3ec519a4ddae678d72a633edf2f343374f88736c49b5d5a48acc358ce57867b5c56acede24c5ab5ca2b74cf3785ab5ccf5889f1a35319f374dafe9303)))))
(b 170
(b 158
(k 0x5e4b1d64b18a76388dd5d8926e4dd635965d44a4a6a2e4acd8ca8cd66e051b1e83578da5ee918ea29810d9bcd8ca0d16565566e978c7a5836546c7ac8ab963a5d05c655563a4c3cb2a6ea292b4de1e67c71d2c71d265eef)
(b 179
(k 0x71c3c8983454aadcfd1c77d8c748e933f5f8795d296e92963bdb6ada38c519a910bf17ead48e7c60696206adbdae65e2bfa955c71c04bc878d956f819ad44568d719632d8e91d293f5a89ad7d1358f03410da2e5d243c122e9a5ea5c64d6aa56cae953978c1ae5d34ba393554ca9d762633f6557477d4d4146ec75927e58dd23142c75333d22e932e8e56d992ce822ccaed7c488ef66ab61f39)
(b 186
(k 0x13f256ef303511b257d55149afce6970f0a0b1db23bea24fc9cd7e7a5255f878ef19a5445c6837963d5dd31b2920c76bde495d04b88bfd0d260659d592ab4987a7a29c5fd26a220ca8dfcb594ba0cacac8d7cad55df2f17963841b1c63ac6e62cc1de721b2dd282e9bc94153b1eae1dc63ade025045be2424682315b37929c899036893d6cce57e50441ae4aea8c49858a458ed914163b6c24c56acd7edd7786ca0cbc97925ea7acc0c6c8dd34b2fac8ada0bbdaf47)
(b 193
(k 0x14b27f4713a40458b1db24bd9aef0b1c598b2b224ddeb91decd17eb14e8ef167590b354947cbd8db2cb28e62ebf0f18e2c2b9b6947ac8cd162c71b75cd1f1662ca8cbf2638c33c4ab1cd2b2f8f47ab8cf1415c98b9cb1c9c939acb2e262cea4d2c6595736cc2b2d72166a36cd1ec6e91ba2b357638d931f2b2af130d7bccfc66c242b2db638b56b9bb470e3accbdde18f8d2af3958cc7a9663cacf56c61639cb1d864e5a3472a32f749b319b8b1b263c9cd5d8f6387ab4a3861bbc27eb577947a5e2c296c377d8ec20b3638b5ba8e7b1d1c978d70c745ba68f4bac8dd316b118e14b2b6cc3e7283)
(k 0x15740c57e734b316506073f27e4d696b18cfd2dde2e35721f4b09d71d76b257480e7c5c8b36ee069224463b8c1cb64ac893628b377b7673472824d4afd0467ebf0f9595f4d435dc681d067e18a3718ae718a35d7e551c6305aea51b60b443bbdaeb91622fdde28d8adda38ef1268789377b74778b16cb0c2b58674941818bf2af1b3674b87b346cb3c4e53a2fe1e1dc43dc6825c4b8afc45b668e303799ab2d2361)))))
(b 163
(b 179
(k 0x10f172d733477865c3eaa1673d1659fb1c97b367220ecb139659b68eb53ce51edecf8cbb18852579f2724ac3ace5964f5c76f3e93d2f73927b8b58e7e2dee329638cfb9f10a4acdb772e65ec52c658cbf955cf9f58a32d552df2b9e99f58ca52cb4fa3b44639595c8b7ce445d8d2a2e468e1ca0d8e92194b7a4495316446c6c577859b3c4894bb2b1d62e9)
(b 178
(k 0x9fcf4a38c7748a11d34913ac53c6c227f614f431eca2ce8ee9c5aec639492b271d5e7a0c7bbd5c3a6ff4f2f32ba8c44958bcb1dd253c83d868f45)
(k 0x14b1762eed73d2e22ab49aec4483857d261e186bf18ac7778af31f36526fe35eab450c54f8cb29257ec62cea2bba08abb646c9575de2c659ba17677a7716bbdbe7a5944e9b36305fd96d277cf4b6963b2d46222a2cd1a224466b6c62b453b6f1de356dd62cbc4458a31e7a18aa387b668b2b1862c467b2df23a5e228cc2b2c6ec3d7e33c6ebe458d8a30e1ebf19a3445c8b958b1dd22cc2d566cd778cf19e7d2e4b2d8c58d7edd62dbd3e59451dbcb698fb292f25ec71a2f1b7e14668d17c9c1143855f8b934443b158e9f19a2c6c52facd7c8cf345e23025f69ecf5fd249e941748950bf6689365a745b6828db794721e62cdcb1d0ee9beacd761baef27a2facd87d24315baa38c58796f2cad914f66c3e9229f0f2de57d8add176d118a20d66d99eafc5dbc4588d9878b3a545f2e3797482faf22c4ef6d77b1e8b39)))
(b 173
(k 0x9ae045c9510b3b4d544dd96f12cb611a3499a8db2fe83031b2364b6b1c2eeaab3a0bbcbc89aa9e82374bf8b7c06be4071f41629410d1a0da425ec5a0b8e7a52c335274577c447c9b25bcbb92acd0a361b64cfa498f2bb015c4af89fd766e3668b691622fdceaed84c0965b0963a9957a2d267a4f46c8d9b7d14ab8d9a68142bfb7ab4d9a2da4294ef669966e851afdb351889952ce446ff9331638c91161a3ab73f5d0b0ab73f45193a4a022b7165768b3f31e31f11628518a359e3ddd5691131ead6cd8c32c5fb353a146c70b363e2c48d8c5d97d639915fb755a163116cdbe822945bd3ab11665157ed98b3c597f8195f52b349fb740b2bb9f8bbafa5ec514658d8a4fcc7d5c598b3077bedb58e514a289558e8d7f6f6e89166ab4b196fa28c3166bf56b66730f)
(k 0x2b46fd465f8f11f232eaa33e9381a98add666f3915a292e92aa3469381a9cd4b98d75ce063645cb1dd3450e36285259ae314ec70e3cfa9a30c5f8bf61b8e930f0bbb15c73d049b8e9263bbeba564b88c571a9a35c62ae2af18ae315f55a4c3cac97119a33527550ab62b8e92efa5851ba4ef17e5645fd261e7499117e55d24c777dc4638cd17f6f2d2c777dfcca959322334d2893b8d255f6f778acbbc6cb5c66d261e3be7b55a28688b963a8ccb1b217ed9a4bbe2711)))))),
(b 179
(b 198
(k 0xa70eb86af48baae0b656f5735bb8d11579aebc620542bdac919238b8df92a7f6e52c38a8b930b9b7ecc538cb579520cacb5ce1cd243427dbf250c79ac5d7b0522e9797d2631775905357239ad54ac8f59a8972b6cb948d3166eb15f292eec9895c3b2e4634e33631664345866a31da30512f61ca7266ccc89ec698fd7c8c565b0c97b46de5147c9a67b3ae51b0c4ab4717212426cf5e56c61edd5721a3e6424be536fc9894954b1ebeee3230d3e40dacb53b4f0e4647cc84e79d765ca71713)
(b 168
(k 0x5641be5d8aaf465915ac84fc557a25ca8be42b646f563dfc2b3856f8af17af1172cb12ecf16155b4e6b050cba7861ca7265b4c5d9696586af21)
(k 0x1630c77ac9c27a24566f5b1c8c5ec64989b529731619a3211f24a494851b0f2ce630ac3c4929639294fc4ca59052b3873490dbf8b0b4e2615f0d16620ba978adc1c58765be45561a4165273da9291e2485a715242fd22e90be41722562eb7788fd2bd961c459bdc22ae5a705c49291f29322e45df2bd2322ce4652c3ad862f05172686c3134f91329763332bd5ac5c92327756317677f22e415a95c9052f70aa7e1e622e4948b70918bd660af12d232eb28694b2ff598ba42f52a25460a5461a5463213acb90be58f3516e58dea485f24548babc4656f052c6c6c8482a2b13c495371cb1edc289172cd6e2cd7a2f47cc8587ab22e4870aa7e2e6254494d8c20e2a8baf4586468c861d72eb8bc14eb99397c4d3f49)))
(b 195
(b 107
(k 0x831d67930e6903232cfa0f6472028327cd25920a34c8eb2d363ad264b834c553e751567b898d75d65d9054fa542c921288612a4ea0b7bf944f2ad0410c95b31628d521deba9308e7b26913484659ecb38eb26adc2a8df3ea7c7244c909ec4be0eb70b241f1241ce629eba9325e9f229212e28eb2cc9cbcd264c1ce6cea91)
(k 0x4842a8d3579343d91d65966063075d9f47b94b2c8b7c869e34c2bdee15b38992ecc3072af3ea742c8bb032792fe417364f7a659f1669269211a64d2eaa4f3863a2d53039533e915b3a3492921559634e95214461aa4b5a449a1964164a4e46595597b4c9ed662a584b7c06428eabc4c62a41e42bb3e92706ab722abb24245457c866a49e0e0d328abe4a9d101579652c32534aa491bf8f52424f23a176f990c049293d98abb1515e2bcaa6b18e79569d49893d27aadcc5058a9058e8f5939150cf57c164a52c5dbe47c84392db4a59bb738cb28b5d377537c97d92c164295))
(b 203
(b 107
(k 0xa31967b152c321a53a4c4aaac7b8cb48af42c8614a89a9ec22a4d22042c323ab7428af5edcc1ecfa32c93348cb0f2930f2af16e659a52a37c8a9899c8571966957adc91b0c3199675a4d22282e71ec9a9d6b74286910a95186791618b925948cb8ea457a4716e16e913485196e911a6ab8285b9b72296334a45265793505a7b0d2c324d0a4045ba44659e57a7319e1473f349652f48a065050b27705aaf2ca659a4ca404fa0849c9843e8df649646f87b14e5f2792f519a50a2142da446f9852a2141e8332c9f436659278b6419a5529f)
(b 115
(k 0x7ac8c9192f5b8bb1eab749d548390a34d522142ca746980742846964d2a961842b4d6e4d48088aa75a677196399a577391a60f79ab4d6705196246cb348d3428cb0b206cab2692923b3923b4f3e89f32b4c4fb9d32039699e445d3e1e596594e8794aabc9a8bb7a929196f5468ab2ed2ac7)
(k 0x41446a4c9a9d613d329f11ac70df4881eda61ed9f153d53233c23a574cd6c6f92373aa494d053eaf1059a894a64948d39a91f12115a4b4ee6494b5ca48bbd4416ee67cd4e60b4166632286916a448d22e4b8837c966994f8d333b1713228cd22c64f4fa44a97592925e9163adc698399fd524056e2cc71167014f92304f48bad4e13e9724ec6164979a44e9455e14428a748ba458ec323a31c47a7e52202c79a91775880c5dea2dc4db3caf8a91709f7cc341652f1561af486a2a27c7aaec47646ebaa88eb2c29e2a1a5ea65aec7a8eb4fade723f486bacf542826e2eeb156c98290d196570cb10c545b82f47596691225048eb2cd29f57925202232b778a5c415bef917626ab775c5c398621453a2bcf213522cb5e8ab32c949537aa0c45deabb0da2ac8a3d49ab2cd2910d24149ac5df24b9ce65a7d8e95)))
(b 115
(b 219
(k 0x75063cd4829d24a4d0ea22e7542b148aa4a3ae2e952521b4856289aabc57935324e92b1323a0fad32cc3eaed32065521a4349d4738792e2696993975a158b2f1a65263a2544e9662f4f)
(b 211
(k 0x2caa30f2af3d4aea9c5596e1a5761a55e9512a484951ea31eca17675e3dfebe2ec63aac65adcb329c58d16f591a347a8fa2547d39c2c8ea07a7b3eb4d5e0fad30fa1f4aaaf5da648a92316685aa834b14c1a5e349d4855797f1f2954bc2ed3c2a6cb69c8e4232c91b4e26a9)
(k 0x1a7734a4658eb83a937f196486baa4dbc3a98b22e594e94924f73337012c6c739e164121e5173a8c7176753dd1a5cd537f1a8831ea28e0253a158a26c5dbd465abce74ad7c42913c789967ec618e7b8f74295335bfc8c839315256b2275bcf907316be5245d8854e9f45262667e42c5b7cbc8b86910b5d4c993548af2329d12db9aa4bfeac908af4ce4cb248421b21cfa75ee1972124349b7d3cae865a981ea6495b784d1969d2428dbf96f062790f2592a4698b32cb364978e8d15e10483f9d1a549347c925e3925268cb24a24a59f38d53a2a72154dfc9488bb4d0ac51535d953579ce95af8b309975854b8ecbc7d7419699cfd4d25919210e71a6cb196b390d742084abe73f5309590c944e8bb10c5e9e4841f456f23012aaa710b4f69abc3d692bb0ea56cb25ac486dfc73e859a7a74a7913ad94fa9aa65fb7)))
(b 107
(b 243
(k 0x15f0b32bef96191c8a87bbe587312469f12225291b78d32e6eb19634efa32d8721197152e329af869b0cc1a7c3ad4ecb91d749492127b29586bf2517f8ac1c8e9ea948eb4c6fa246d6465171d71d34875c8c3ad7b17618cb23b731ce4b62e471058bcc62a1541a522191f2350293a89134c5d3f3f)
(k 0xaf032151463ad4e3ad2634c7b83dabceb2f3ad6e12f8a9d420b0d7a2cc598a41d65e4be4a691c722b73979653e8503a9848bd7d0a57cf2ad1d63ad263ad3e1e5564748ebad9652c28cfc5562b2f1ce4a5ea30da629d97233aaa43a8b70eacb949355d9294f89f0f2a727eb7152cb759ee950d22932f15b8aabe5f6469f25e4364641e3a93aa86913e911222a4d2bf91d1237124b7fc292f0aa91cd96424c3da7caeb2e2a34e6a9b22f6f22a57430d3f719789f49461d743acd646855792528b1526a39cb0c5e2a122d38ecfc94a2a9ac8e0a2dc5765e7b25e575971515daf891a4b0c98ac2b98b391cd6420e48a8b3928c31863e53e6997a1434a542be524f4a7619e42562e4849fc5ebe1b65e8ea457b77))
(b 211
(k 0x104828b790a34518af22a032caf4469491f245ceb3517b531a725afdfc30d660f64fb4cb3242c3979f4699059a879929212b7358b8e72bb1717b258aab48e9531a6424942b6de99c858641ed63562b70f17267219ad3c39e4224af54f86954c97d7482c96fa43490d255325f2561857a44a71219793d61d25258a859bd494abc579012a34f59b4c05dbabd50559a4ab79ac8c6392541d9622f3f27e2de0e4a6ba92df4f6193052472112363bd51a1cf23474ad9eb251256392d22682df5d7174f9292ab4fb59251e27d1f34924b5b1ea2e2f5b089ecc5d71722e4a58e45dd645d9e244b8ae4af65c166a0975dbc45dac294b3c5dbacdf19ee70f62bd224fd7a53b2e2a95)
(k 0x45d642baac5b9ec3e57a17305a5a7c0a2df3d86957b2c2ee2e45e4a17313f5b10cfe46f52324155d1cf499184fa92b98e882cfc839059fc749fcc62eeb2e68b917ad91915b17af863c647cc5e9e149b2bd44bc14349173ab2e4689cd44f8bb2bce74c9d627a975e87eabd9715)))))))⟩,
⟨(b 103
(b 193
(k 0xdb17e6b9296dc8c951aea5232444196bf99c64bb96fb3c7cb79679986558c4e5227b291be4a5b2b53065c666a522b03a2b0c57909bb86cca432e3e32e46af5a877ccd4a4cc8ccd458d4b15253239b92314f1533c9591557b6cd981cc46596f0cbb7e1d7726b678f91f19a26596b7ad48cd9e6681bec5f8c7afd32afa5631f331b24cd976f05fd3e67975a91f16613a9b658af6ca54a51be4755f7296b33c38df19f659436ca54658916c91f5adbc3956b23bb9592b2970c3228e599a462946f8995fd3c4da54828fd5fae53acb1fa162bf948d7828b991ace6e5244cca459c14829055fb3c4a9930bb2b5fb2c8293914a4d6598695b7c4895589b660721)
(b 199
(k 0xd71971f0a765c8c3d9b62cd966cca42c582366ee32e6e122db62867c8e071518a29e2b091ae5acf6849130eb830ef8fb15039a8f3065cac8ac526f038aa94778cb232ef14f239892327b131b2898db146cb91cc44dc59f4ea599d3e524a46fc8c5c4c9d8e473d0db1b6cb122d9628a7818a79bcc62ac303b65a32196c51971995899a9465b163e38c81b2c9e85d628bf1b6a781c5465825bb8a5e34e381ca646fb1c65bcb8d2d3d14e3146fc0e7b238a90328a29e9640e7a29e47152064558ae39ac5c269639194f5bcb1c8d364c4959d438d96578d948ac6ee1d471905c3ccd4a1b322b2c30e46b326642a966e47c71c5c5facc8f93491a542fd972b1222c586d9628fb4c467871659c66fc8c678cb6fcde0721)
(k 0x44c5dcb7cc63f4b23235d72414caa0453945cb8a74ea9663371ae4654b2b23e47d8618b1330644e0a3345cb5cc1b2e3337989f659c6b977a1c0e2f3529e466563536723b2b2071326e2685fc7d3a4dd634f6194f18aa78d918ab9b7cacbbc4cba8b95762253ca589cde625ddf7291878999726b77a794f65cbb8df1bed75adbc22919bbb145360a17f19a4c0e56272cb16615d4cb2d7f292ba678b36b89d66c14598b529e9d2cc8ab072238caeb2eb2df1618a88cd057e232d75cc0e6f21)))
(b 193
(b 91
(b 166
(k 0x15b253772524c4ade170e45529cb8cb0b332e6269bb8a4c6467d7e63d962efbfacca69f1f2521c2cbcb94f0db772ee52632a8e1d632b2b62c5398c98725b61177a6c754f94c4c454c1cc539658e74e4bac55a64b46984ce7d97972322ce5b83949930cfb4c645c9819896166d8e0a5d4baa0d4f1622c5ae67c65db45fcc5ca32ccfac5a64d161949838ac4eb73715994975c78d72c2e529a8c929ce84eb945fce71e4c65b4fcb94f60467959a7b5c98ac24c4658a4e2974c7979989de9ee5c3857572bf2ea4b6b2850d758ab4948fd2b331a782fb2ec2e59bccc988b557ec24a4c7c1465b3a96cc69e1c72922a94976d717ecf1322fc509349c87398d3c59a55cacb1ca28f0a2fc456328576c72d8ec230cb527298b969ed39b84a5c26f8b169d86264a456b5c67858cc5a7494b65703)
(b 160
(k 0x1bf113830b99ba75032964fc82abc66c4e529c9391724e60a2c627299bd648293f5a943539298e98525b1d1c61c72989cf5864f459e7b1f5cd14949679e871ca45fc0e7e2c4cbdde56fb1964f4afd0955042f1db305af98b16240f167717d778bf94853b4e06af2c64f5850a0a9d962e5a667df85e571cb93503c98d92b6491b35f5fc148293de384177ecb588bf14ecb81a867e40c81c6472abc5386bd2efa4670b052062e59755103d3ce66e4a465e5ccbac4828e12d22d69661cb95d58dde5731)
(k 0x266ef2061dee59fa8a161588bfadcfc5fd9ca7cdda705159161d3d9da7391497e8b169cac4fcaca9ed3196a10d399ce633111c6505862c29c8a7d85df1969c4c7e9131a6e7ac8e37d8efa289ed56631f18632cd38f85ab2d451ae23f9d65cc54234c4cf36a29777d9451474f69c7ca7c45c63345c8bfa7967159c0d3e3e23f4520f3f8eb4c6b9815f9813435f5de3f31829450bfa7b4c59cb3d3da7119c8d91b2fd262cb103a7b4c6c931af98fbbc7c6bc76561bee31c259c3fb8702335463865a2cc5fb35de1372eb2d634f058b657e186d91decd196b1ac85d13abf0bad92068f90342ac69ed389ca49c93130298ce5a62628559d3f14969cae3b09)))
(b 99
(k 0x159177909762bc40c8586d91372078f908fb5db5c2fe4229cbb88d82c855e11dbbc85ce23f2929c27e42bf7db2c8c92b9185fb2e0a18c318e49a93e31adc5deae4163e8126e1fd7e0b5063e87dc787d46b5e425dc6f8538fa25c5a63bb890b2d1ad78a8ab25618d5f772068d64c47f1f5112bbbafe52454d391442a568d63e12d3)
(k 0xcb262c3196247599a92384b4c6c865dde624cc65c8d872112b65bec53cd21771e5692939c6f9ce4a4a7c857244d86173216781a60a89ca456596535cf2169a748a92b69ab48b372423ee2a44c98c84898d24ddf63ed1a284fa5f1e6a71f72b65873ab5ae17c90efd8f1f64869e5d29e48626253192af2195a340a4fa3eec24154e0b73ba4656ad6991915f98c55330bb2b1a71326264cbbd5e5655627216cc0c57915123215f8bba44579357392b7dafc2beb222d6eb96b89caec1f4feaf0978c8694588b3e95e2631f16f375cc8471a6217e2b90a12e765909029ebe678aabc8e8e39ab9c4ae2afb1c63645f9f662173058c9f72167a54a29664d5ce424abe1d375c94d0fb313ec90ab2485cf370bca463229d6f03699150830b35fca49bc5606d36190537e415ce2bf3181c849b93781c545392b69c259e85)))
(b 166
(k 0x1032f6c519e4595e951b264c9ac7c2cd0c48d3695ddc32e63574a8bf257874284ada68520acf2b6cb9b89512a69c8cc2985d9cce067d0d95f86ccc498c8eae2b6d950cbb951abcacabc8d8a81a4438d364ae0a197314a6ee34cc1cc4828a398cce06304cb1967d10569a166f4f1fa658bf71949699051c62cd974d4586c98462d446cca453c4acb1296bc4ca494994aa32b2bb3740c3963f33988a7b0482ab482b3c4169e4e6c24ad8acb0771e465933828955f8963ed9252323294e596df26e4cec209b1f08560cde9e47c33e3e256c850f1b8795b4e3225715256d32275b12b838a7e1e3e89ca46f98198ccca7c0d86a510a182cb6283ab2e6631467a0e3e65c6b8cb988a56fd866e55c6094165afc65acc84b7e56fb)
(b 160
(k 0x1392269ccfc9ccdcb88df7191f2ef234dda7450d93092b618d96992b19e0bb3fa55b2af1036c90ad33e8d31ded91b3770d38492b6cb15034893d2bb9f19618729555395785f8bf62dae0a50d4221cb0b4ccb89cfc578cb4a867c154e1478730eaf6cc7c678d3aa8cb9ccdc32f3e36416f0ed3272cb8c8bf15ed32f6cb948cb9ecad4b3119638e5218a838f9032f634eae852726793965b164611f65a944388765b1656fb)
(k 0x3f495c14b093f4dca2b160a4dd0ad313769c44273872ef4f69905958cf29e6054acb18a1df8752b4e631315e34dce38e8a18afd7d8d9113c0ab6cb12b698a56cbbc6bc66631f0d362898b3c9bb4cfa166d3488b73f46292b98b4c42b8df7231124adb2505962bc658c5146cb8fc148f8bf6bcaca7848afc2d8a75fe1daf13528cb1b32b29e53dbf13226e3618a514a3ec1417e22e30fa9ba1420e062c33352c4c5254b2b044a8c0d1c66d8f8c189a6e4dc2f6c372c4e0630787232267df89c0d0b4f69865cac99c446093742881ce58b230df9590a17ecb62c7df72926239c818a595b4e3309))))),
⟨(b 145
(k 0xa70f636662c317a15b33a587326e7d60891cc43eccdb30126e14ead6cbb45855a878ab12a672661d646b7a6e4ce229726eb758b9c33d4e25c879fc9ba9c9bac586167271224dd622ddaa1a38953b0e622dc889773396eb116a5dd9e4ee4e2fa88dde32a77395b26eb116e0eb612a687498b4cdca9d954f2314153b54999539f9539dc660229c488a756c3c9f93f4894914f5f56c65db2517609fb3ccc506cf152574d05ddbecf3b24e0d2b5b3d1c5a8b5a3cbe022ec5dd2c8c8ad99b65251772f76c74ad8a756e4a898bd1527d979250a75a8e748d4c61a6a9f059a3a4aad8791124f3725e24458cbed2a713758d6ca38bd9bb0dbf0d)
(b 157
(b 156
(k 0xbd9dc9c9dcb431e772528e292b561cac2cc54bb57a4ac34d1d6a0d2b5528d5262ed51d622c42576f5a94b6726a4af26abc94292b595c0d23531a230d6630f0a4ac96a5761b2a6a9f18e526462cb25968c3958759893114b49b0cadd1e4e5dc95d1d4f14f92d4e6aad1be14e585262f5bf6796923083da913b2d265e30cc1d4cd0df64e106a7525539891712f89cc66a34448893b786b33853df4dfc2ad46c87d818df59b0c44cc657450a5cd6b66452b18572d3c59e264bc92ac5db5b6f92b14fdaa8440e76e52c75bb094b0e66465745297359894d2578529e56ecea993195d144c8c2cad6adfb695b2be31f67b1d2cb3961b1cec3b697530fe63ed25a54e2cf3b61cae4f29)
(b 172
(b 131
(k 0x24e45264a8aa44652ad10e62d6da1e586bd0a2e7e9e0451bfdda7b945b69eb5428bb14f5d27699ad70a2d65aa534630e925164e6dc3ce8cafd4d67998b3a942bf9f529a49aaa6564c42c56a2d5876d18f9ad6c4c5a229c99678b16f85a99d8749a7b64858a749cc295361d867663cb7c2c9ad9e564cc8f11ec70c3b4db4299452a6b1858b116b6b8cd269f0329a42c5261777999490b1afd8676594c08c3bbd2458919688c6d94a4d7587612d22c499b0eef6d0b150cd69f252ee68d4f1a3bbd6cafc9eba53c2badf34745bbaa41de9ebda49ab29ea51274cb44c2af6ce2a43baf430ad6572f142614a7ac454b1eb653c6142871ac3b3e45a356ec23475f4d450d4e626a4688a758d6c3666a2bdbeb512ea79536c8a529e97c2b0c5ea9f31a495318f673026156a30b5d30b67618b198f164f4b)
(k 0x16d25e296cf5b16a1f5633f1622d5d62d4b69ecad94c85b3c91c9db24ec9ad3c67ddc2cb44b8ad69617ad1979131433f14f30cacbb8954fd5e26b9195b649f94f5ed2c5e94595cbd4b312066357a2ce81e6d8e8992f16b67958d517a2f71a494bd95ad492c2c1653221542d11630317a2f4a6cad0a2847fc296316b2b6c962a5a794f0b5959ec1a36324e7557b64578d995a9458e4f03a2852af44b899a9a7e95b645a8bd6892b52cbe62c3))
(b 168
(k 0xa096458db495d244f8bd9f94d958d59ad845e8a1b48a15385aaf693112fe29361958b714f616399b24ea71ef4957cec4398d3f90b12ed1538b711930cac53af54a29c53e5456b0cb8c9c4bcd55f312ae31d4e354ad0b55eaf2970d548a9d49b0861b1cbb8d5c4a9c61d26231716e2455e58656e726221e924c54e4d44fb7c56f1abbdb4689666558653e6b31263271c51bf8d42893ac55a48d26a629ca7de4bb9176d2ee265be4ee33491a25ee6b317b935116931862b74f9ade44fa5630e7698a5c939156f8c3b2d248c9be618df29b19187654fa9ec2ed)
(k 0x33d3514adf25ca2949c4a9cad895a5ec24be924bca4adc524cea7a2b0c538b56c92b1492679fa3b645168f4b1b25156b2f5293526a9728a52d9e4bdd6a757cc4b3945a49339a8b3db453d865a959530faa79896d4c47bdbc5a5bf4597bb4989319a8ebbc93526a30daa30d7b730c39ad8476b66925c4a2dbd6e444b0e54aeabc2959f312223b6934553c5c295824ad6a46458bdc5aa33611d76d4452e28ab15b56ee7))))
(b 160
(b 103
(k 0x40486b0c8ca4c8c9019d9da4ed86f71ee29cf6252a72564454e4edee7b61d2c588b1618c326f012a93726ec39d8970f6af2530106d6fc35224a49b9334bac44c90d3db7cbb83ba5e62f776cbc4b8b0b0c30e93772d24cd876d7692b27f6126a2d6a24eec337808b0ac44ed635186c9429c9b9c56a4744de33a913f8e891a4d149b93fa4abc389336d7693b2328f2322d67e2d448956d337808a995325e9916aedb48af66cde1a4ec2c65288a3c8c96d4ec5a68f01949538694753cdd87032324bf2e25c53c64418ed489d6dfa388314298a9e662769930ac32765268ea583597cc5ee1da6b81a94618695793f8093716b336f899d7c14f619fcee064ddab17)
(b 115
(k 0x12b2671313220d4f4720625c29bac3ae936114b1d538b14444bb3c358a6295d6a798abc293475396a276935289750b0c5a52640d3229c9dca429d5e40e7659ad8af0a757c8c94cbc48e772b3e8a9cad2f5094758c60da46aadc9596992a9e6f011aa2c4588e6f62c3292464acfa4966f015396d81c34538bbd8e4644606255ab171aa2846a8977b88ef645c258d93aabc1d5864c506975383a898d4d194ca9d9eed)
(b 91
(k 0xed2261d5db3318607d75cfc955793f0da4b6c3033dc7b854cfceab17685256375898ad95cec81ac63dc96c0dda2d46c943711cb6307558bb66658c588b19998581bb4b88c2ceddb5b1db319f8d91b2968d999d6e264ce57531499f8c354931509331496fd4c549336c8912b6a92635358ca454bddda13156c8ad98985ab7e572f206365be265ee2d54e3b453cc48697598d6c76a621b2914cdb4d64644ceeeed0eb57cec568cf6ccc50da48d9162c3133311496cc651e47456c04a714b588b5a9874b68b12b6630716b2b0995681d539b542096bb4abc2cfc586cf3b0a79f8d9a9cc5cb47)
(b 97
(k 0x1470af5ab64a3c0c6c9133ecbc4184cad5b212e91978a3ad46cdd44b84dcd377a3d2c2a52255caa29d0a4a56b2f57cc49fa6e44d371ab03a98b59792f12f48cfcad9779796497cdc9fa868f0116a4cca1b884d52a5b66f5389848a14bc933b68679ad1998a5c9786923291988833dcd9bbd24a29d71da3b9c5ce5e26f2f8993725f5d25f4926e97d4e8f0d0e7a98913052a5fc819f441ee2850b21d6feb520695579034fc73c1e8f3b26256ea64c68e12f53999372764666ef717b3a8831cb49a9ccdce52496d4c54e7f3313f94919a4ceca487bdb46d6d301a9cde06203372b621b611861d6b6636ef019b9299fd4c53880946b637e9254c53a66c33b928a4cdca296494853dd894d76daa916a14ea9a485ac342d71b6dad8d92bb2998d4cad88f98cfe5eed)
(k 0x13708530442b648bad55f71252514f62a78f8193113f94b7c54d0af76cbb4306022474b27f0310a526061be915adc55e3062637c29ec3031ee3134914f6181ab494a32293850dfbbd8606b576cec40d5a16aaf9d8b50b2ad15ac3206e72a8539cad9348e717640480cde064ddceb515e40dcead0a9c4eb6818df5a8ead94888c9499f86b0eae55493b203375ac0c9bcbca49492635b9fb65db47)))))
(k 0x15b2db3f1959fd454d14b31162e745c2f6ce1f58217767598b35281dd4aa773a2f3b28e2d56229da28994712a51d32255a2d9162c12472f2564be3a8589da5eb1899132931942e8ea5988bd3444794b50d1c29d7a689631116a51e762bc50d1d62256bb16a26ea596532af182a168c8c5a8a14c97158c2e0329)))),
(b 127
(b 111
(b 193
(k 0x853dc216910d4489956e42c850d556d316aaa885718b157b7c1a9aa4dc85967228a7619652216562c72664dcca30c1646d638be1621d4a34cdf5aa8439cbe498ffab9412864521e169ba5eb9)
(b 183
(k 0x1a94344d5cb58872a95b32cdc4183b965a637c59538932eeb3a348aa65721cf1522ad350ad4698af0835bb4cca3e4d350a94448a120289bd87525ea123a82dec97d0cd20ea1d4369a52233cb3b1cb0a4d122ac18a1d4359b58a51c66918e890c7aca861e37c94b8cf5588b11a6585c60dbb708b6763a4676c5)
(k 0x16a691f49794325eb53492f2866948b14ab834d0e16b916a4cc3ee7eae284cdd0e1634c44b1ca8889ab90fa7c8c42eef3310f4345c43abf3718e4e56a37c69b1d8a39e6f2fbd96461e762eec3b141d47fddc49e5d8b7b9795b0b22c4aaddd8b7b9192926a18f29bbccc0a8ab5071e556ef438595b4ccad82f9aa82112b730ab90aab197dee6e6d1a64bd72505421e61621c4597b1ea2455869299f58a126a15a88aa8450869cbcca266c528786212f61a47fb4e5e29ca0b144ca8667a711234bdd0a4cc9799497a14a51be05f65318b965850d1e693fe5e43956c5368651a64bdbe18e8b5b897be5868525e48ca0cccbbd0cd2405fe19e5f18e919db148095553842cbc69a64beb52c8d525e1a56a1f556d30d21f586df10ac71019793b27655e5ea5276b534b14349261a5c62358e34daa122c57fae48b67)))
(b 107
(k 0x8319ea72aa868af9dbc4df19e4d58e2e6aa2ae1a245ea34c67c3e6203bc1b4d152a256efa3e6c30f8b887859c78c79fa4677230b56983122434d5e691a6559f49b96187c5c9fae6461bed38aa765d1be31c5a614b21b6862aac7969ac9d88321b09638970beff32c698859db1d860c7ac8c79db4d9e87087ac93b4292957aca22c45d542db2991bfe5e28440a15561655926a5665ea093bb2a2c2cabcb29679d9675ee5e9124659e5e9da158e48c57a83152aa4566e94cbdbe3d420e472927e594c615e7d4395597c559f0112640440abc9163829e2b01679294edbeb1)
(b 117
(k 0x52c3c2c83c3b67adc7894a1f4a5698a51027d07d2fbc442e92f950b0c6194f1175ba74ad96a4658b1c8189125f370d3439173cd9c8a2161f66ed33692f1596999d2acdea6b9)
(b 110
(k 0x4047f90f2c885a9ddc2c8ab4083ce4ea62161f4f30660dea40e1f1727e55c40f0f5338e62e073f3ccec1ff3f3689d93b459b4564d29d2292d25a59e778d12f91d6491cfcca4d52926f2f11a564da4167f3b81891937accd450e032919b94aae4d6475385ae4a79724890517b9ac34f52a9374bc56cee062047a85540a74869ea6d8588154d0ab1)
(k 0x12f2e2a11422bc5cce4bab513240516618870ab4b9dc2cf29b88a5978a5a9a846fb8c16c5aaf1533286352bfd055c899086ff17db2a848ba5e20c419648ba8421ae646116a1968e726ef78a905105a7cfd539d9742d9153b955579650e2b2ca438cd60a2ceab39dfe6b2022ac10e76c39c91513b8ac049db0dfe4a60a875ab4caa9ee5549e4ecff8093b3c47f8799dc058611556c0429e2adf58b3c4788abfce223c479adbe21d4e0df5ac8c6f8c31bf3b16e14295a629c3cb4c94b7e46186d32aadf8a93943d65434b4498739a93b6fc1572cb)))))
(b 145
(b 112
(k 0xb0ac53b26c29c5ac65ce16586bf16a13f38ad6320e2b561b4c3ab1c414fa4bcb39f4b3a649d069915cf235a9332a73f277675293f24c91b0e6eb92422776171895b0de2988631222ad59b38a6a6e47191235c85d40b0da6c5)
(k 0x5fac2a72c30521a26b239bb1c5c8935f84cd0faabb54e2fc55526a7277196296120a4a4912aac9ada2cb095984a9c76c658ee31924c463b0dea434a4bd5c678b544a5da29d4a404af8a78097eed14ea5568c720a7515a20ae37694aa76496117ea51022fe7f375889492976a9c5fbc4559672fe5301484f5629aacf21e35410d570f15705648a753431d664626f518a845aac315c70f262d5136276b555c166a156c54143c8216b3856493b18279157c594ac921dc631556a767894adc2aeb61a5e2c58093b26630f2b9db1464bb4a98b7ac8aba1a5621eb71fc55b16776721e3a9da5acfcbb8c57190119182ced57238c8b50514390f0bb372032f0854bc8e52257152ef672b3238cb1410a5162b54c29823550f2024f52a9d86d3))
(b 136
(k 0xaaa9c8795514e43dcef9718e561b246282eb148aa94528a77cc3d86d52a24d9293b497b1602cf096b0daa4a51a30c9f8ad126c9858c961db45694f551fb3187923252246e34a6a64a4a7ccc648c9aacfe1f0b135a98d61af1a2025661353a8cc454e12a758b1c30e526a867d3480ad43060630cbba058a235ab1514e4a58629a31eeec5409332397899202a716a31c91d942e58ec346c0c90b167618c608a762a6c0b2b54da0c5a83149e634d98f55256304c985932cf2522cac59192b354f214a7129cd572b0e1ed3)
(b 124
(b 175
(k 0x30437d928d23aa51296490d76ac437ea637da64ad8a284b913b62a94368b9a9ac4fb4d1da18b0f9dcfc628a50b16f98b3b26f596490f769ce3145ca349da95a6a7053cdc2a6b16fbb5923b57299)
(k 0x67d2456b24868b2b1dda4fe1231d0b90885b7c8593f76b1ca893f768c786ca463a6619edf26ec785c86a6b1103849724a59234d8237c2e6a633c62b7d97291be57e33215292114a31dda4858b8f0856491963d4c2e6c2292c91498cbb6533f588df26e652ce4e95358bb46fa1456c0d333b17e34c7688143b1c4cafd5a21b7742c556a654eb6ed588752775b11a2ee29eb25862f3f4aceb572a629c53d4e9e46656ed2a656ca08504ee6d22e3d53a7822e3c872a6ed998b131e5d5b41276d639bf599f88d95c2d921a68d1d50b11ac9609174ec8b89308a596573b1a64150620ec31745cfc526764eee6192d3638cb95c649f89ac8da690c2cb0849d85da10e818b8812cb3b69a9d8b0f))
(b 112
(k 0x1611e2246e758d4c7b862c85be78cbc5c8df7385cce55e29f8f908b163cec5666648495b4c6fdb4a9d54f19788d1ee17f5bc2ce4b096169c844e8c5948b5918a58ccae760f79cb7d63151861a73b6096239c2c48adf26ad31be656488905396c489c5cac320a0b69b6987729dcac11ca1f5beb10df728df82a56bf528930f71c4ee1ac388c4fa2c54edf2420e2abaa8c98c9215345794f348719597434b25be4ad86d314a37cd2498df828d30d2df95afd6a1fa485a7590d3aabdcaaa9c2e8972bd0248d3a2049f9319793f9d9a522c70a6b0c48e63556995f232f12e2df9dcad8b0f)
(k 0xc721af116a2e4b0a9494cbe2adf1879c8b74c43a9291a83aafd3a257616292b52bc442cea1d5920d2bf4e8852058a52be5aa2fc48982c77382b5db292531539d9e2c256ea7393b42195352b547c94f2521c69f390e221532ed5fad45b852d857ec50a79a67231656178752ae8d10aa52737f31eb653c9dca65e133532c31576b25be0b763b143eb54768a16289d6ac543a89d09d67bb55a1f4a56a9e44688d948ed18ad54ac3ea9f2916a62cec722b4b50970b72b07fabce42dc84a61fd8ec5142d540a1c568756093b276ed5a94f1ab6754c76a043fcfd4ae513a1658a14adf15a9d76834a7414676c5958b70ea696aafda70f))))))⟩⟩⟩⟩⟩,
⟨⟨⟨⟨(b 181
(b 122
(k 0x5393f9cc8d294f4aa8f1ac8a74bcaacada615164df652257551a7892aa5f49fd5647592db294ff04538b0da53ea88fd9e9754f6565a451a7e422c37d5b4b0dd653ad2b2958af9496990a7a18f392d321187294ad3d4f8bf32b2945e645792b2475586ab25a64229cc6b0c31abd21338c31468729c90ce53e295c22bc14eb5a8cacaac85a6544a8a8e4f6265b10ec72b3050c659d93392724dea2af94e14d48b7272fd257290e2d3b68bf21aaccdc9cca457b4f0a30d590c3b4a9d29242d3b08b0a9d299ec94a093f15f5b9c95b2b2a734c5b76a81ce64a41414ed32fb672dce65311)
(b 114
(k 0xbd0b79b881978b716ebb27d4a4f4a39074bda42553f5926ab74e57af1)
(b 178
(k 0x629726b1720ea99579374f586c71264d8a75fa22fd2a25f57610dfa30c4cb247eabc988bfc96b6576464de7aa8a5f124c479937e4c8d5bb48c30715da84c531cb97787ed6d479c95d1879d0cfc4ec23ceba8728e7118f5b94bc44e8cd0e554a7453905b3b24ea31dc2554102a382e44918add9ceb395a8c1ad454863a8d8a29c82f256a8717269c335465d629232cf055aa74388519258a5849c9c4a714e55672c75ad6d1a1468d2a2a3855a76ae75057c1cf625d46c527e0d6ae31d32b5588b114f51161a189ca9f0b472aa4aeba3235db0c14147a7b0d6d4ad3)
(b 106
(k 0x1612431d6741b6778edb492a3a576c2c726228f29aebc481c440779baf58e779594a5e33d24a34d362df23788b3d2c778c7458ef690bd83e6469c96da4ac4ae536d24a2fc5ebc6536125731ae894af46658eef09fb7825d7652f19e8d35fd6388e546667a5a478921698ef8ed34a5cf53e4a40ada7614f64a8892928e31c5a92ebd3aa22f114efd2521de8e173318996164656097e485b4ed8642d3aeed4646564a57e44c58c8458afec24ac4d8db3be6416d214ada75d988d36663a36e7a5749ec95e375129638e51176d1c33d13e9b779252d29f4442f45396eba16e262ba9763ca5e22de25ebb2916f0f75d9496c16e8e21e9a14a5b948a38ec4c16eb698903b085cc0ebb21125125e6d7652acb1da785)
(b 90
(k 0xbf14dc8b4c539de534a8db5a7c118e4c5a7991fa544959998ed342c4f66b6736d31da69f19758961be87120aa731d2e4ad7e12ed377d740a76169846864c8c6e6069a4ae62d31fa6045867e651ed9118b5118f0369a2f822bcadb4c27f5157c7622273231c991d8497b1d2b12f4ada6efaed544d8af6385391d4592f157d395153c74d24bc1aa5e4d66b1497863c0ca1ce44e29d6eb5053a756a97a041c5920e2692224d116c75aa649782f9f446a9cb625ea74b8319f55618c18c9ac534b478eac43e9395a92b2c71d1c51a4146460a56e731d0af5a9c52b9fa95a785)
(k 0x1293f4bf1fb1d1259bbc478ac71117234d5623b4df28d30c969f9478b025d56a20b7d1a7531e22e5a623a591d16ad37ea2f821fcf1099799039cb4f0a2429b13963891ee4c2ce556d3ae8d31771d31c295a67891d7e88eaec5ccdc7996a2065e4ad4ad323a2d5a6fd45f04789c22942bd1a2ad4b3914ab569e1438947958e7ad58e7089b32ac718ed37ed744f58e1eea22bc2967f030ee16a8163d6c7ecf65f11318ef26ef118efd0f14d92f3f7829f1df5d19a2978397c452755))))))
(b 175
(b 91
(k 0x686731122255537310bd948a8cae3e51c8fcf66247e2ef128e51e7a27f1d172f1aa92b28f552aa94c745c91d4d89353cf5f655642fd30a8f85ae7385273118b89f90b7c6f9463b8631b2a32aadf578c34c656544c295b9c8cda8a8cdf147aeb0e42d3)
(b 172
(k 0x13907d6ab0cdf1b613e4e70aa36993917e8b495bf0d27e574aebbf2a34caecacbbd1d87310b1b28fd5e9979ca065768efb)
(b 100
(k 0x12124650ea2544ca3366e37e0640cc2d458ad321a28c1b335147515aa045188f639e2b1699311be555464c66ad334ddc4d9a6b9199519a72b785aa8a8df66a555762d4aad459908b51e15fa554ab9d44d5a6b58fc5c5457a2c6ae554aab4e8e5445f8af63bf4aa8c79a93951b4d6a2ee06fb)
(k 0xd90d362ac423ea340d1a31469905624c895d5db33ea2e7d9749c8b598937908d31a7591a73113169c84818d3ac9958689b95123b835ab4e427dcf9551b61b2d523b552bf2b69cc46f8df9b8a3cc463d45a70d2b6a388eb4ea29bc86ee31c4eb343ad9c638d9aa9112a223d8ed330f2ab52a231e7237c4dd55fa4fd39888c72ce9b8fb14628bd136c530d837ed1e2e3649c95163ad4beaec5444e6f35b5a9791a7551533da3bf49eab659ceb1f0a3698a89e2545a6b5638d9a3e0d5f7da0430dfa2e4aaa6c45f0461e648e89ce56ab5d1fabb17a366ae1fb5d628d95656b1f2aa5563e4f6ba556ae65673118b892b7e1a2f429e3ef12a22e6ae3c453cf463d568e56cacd54aac753d5abf5f693))))
(b 103
(k 0x13d4c431503bb931b7c5c8996f5d91788a53431b62945d95d94ddc94dbe6290cac8f8c2ce65247c9492930b3d3ab7e1a11978bbcacca66224a233253a9594fb7e433711f918f11bf0d246c90d24ad021a5aa4d47ecf64643563774a9231e72b253432ee37cd236e2e285f71f6292b21c89b2e755294b81891a54c2a9c30a876f8c76dc348ccc430a876fc866f5f0fb8f90d32495a62cb886a4daa58898dbe47774a89ebf54316243445adedf2b253235a96765d4a8186fce47792b6fc342539f78cc440caca7dbf219bd4c2e5e286a42173313394b2576f2c73716f78a6f4d22e7da4c2b33178a953e14a5be2ef15d8c727252e56fb12314f1d9cc5dfa186f143461bee5347)
(b 97
(k 0x177137699f43abec4ada64dd9213ed390889a9e1a4adf74d2564344e8775ab4cd234d723c453ad5924adf6b72262766e37c6fad5922562fd6ad3869372df2b988b57dca49088cade564aefe34cbf97d9ca0b319f8acce53f2729f895b7f265d2c343242e59b8c91bf0d26f2189a949b9436290d4a9311a634c8a34d0ec521a953490d242751a70321b373e92b256a755c44e7e584a78f851cc656c5648c30c3949399bb24416aa4de724f62647c5d632d395cc4898df95c342d92b5192b619fa34c8ca7dbf215286d1833f14e5465663c7c43d5c5392b1831f78a9491c0df75f157698fd1b2d3a68d35b90d949370c569cc460e47212630d29a868a3256d969ddcd230c4a93e19dde1b31926b7569cc44ac3bb0da645c8453c354a27cef0da30cba23532d35c98755caba3432a74a68f194a633f1829ecadf747)
(k 0x1211594c6aa4d6431f0a134e723f5f62bc57dfcaa97d8cce45cc16621e281cc6c73f26221b299ca0a40ec637cb990cdc789376993d8693537e43131927093a136d33ef2f2b26e2555234c30c63b4d3ac11a6e1c58e10a969e2cd234c9eca46395234dc3237d9850aa468fd4ab062e4e46992c4e5a7290e6b724d7226e9b26230576566523066ef109c9de42df14e8b91990bf4908c32c2486c7199b86f91361d66522ec53a2cc298c458d93bb0c364c6a39890d958c30619970b61156a72e52b27e4c626d99ab4d4b47))))),
(b 178
(b 130
(k 0x7712e21b3145921253153bae426f0d989154f461d2a4860e8ac15724c50d62a6c456622bd2a2bd360bd3112f155c8b722a9b26e4ed16566be2bc9ca6d6e958bbc47a8b79887716f319093127705267398b8b516b0528f3186acc8c8b09299ec55864643fca452ade6230dea2543ace44a89b5cade2ebf)
(b 136
(k 0x2d481964b92269390359a5445e0644cb393b81c5d8e27f175f87762d8462972116a35f895262255d261a745651661a8d8e30c8993d8bafc6188b2dd36b916a2dd729596916e2f9eacc9d917163215a92d0b73b748b30bf9ea2d86c74889522ec52562562ebf0aa1bc34ba493b0c92ad676594a9cb44a92738ced22367652ee416ff3b16b838bb1ceb3718a19d7222c4ac1c51c357e2744ea1c548bf5aa4c9395f86a8c2c626938bf82a2d8f291363a49cc845ba73176391318f694e566bb24efd)
(b 144
(k 0x2bc25566c92b22e45cc14255f2b39dc643c64a5858661d930f12a147959479bbc5364f4b9256b0b0d7f15077749055c818b377cba5364ed2b2b33726f051471927712ab774d549dc9d6721)
(k 0x9b9931918e4f8b30599db1e6f170a3cc49da464e3de522462f0922e45d224ac3256a91a993b49dee316530f21e51c49b453e4bca38b3b4ced2d7b92d1873b18e2ce762ccb0a6e5ae99bc84939250e7295c98612b13153488b74dc1e624dc7bacd072622ed664dd3719648951722ed2b610712ce762545bae593378b89daec2e6a73128e51dee7c9532f2f798c9cb093f9887bda6772518e4fe624ed932912a4e6c317848f924a5d5f2a7b0c2c8b75da527bcc4998bbbec5e1e26c4de569710e51d87691ef3916e2e5925a45cd858729129cd92b186f76289f8c99bc152a4a45d66f055c8f7116c4a5cb4add37312ce4cec21735127f0512f3d9bc5e2af1))))
(b 168
(b 136
(k 0xc35fcb3c9cb912ab30ce4d8675395914ed12c42c61ac36393d59cdc2556a43d4e27b3b59a4efd25a4f496907b6b0d8f29)
(b 144
(k 0x166ff2ab0f4bc74cdc528e94a8ff5de7e27ab31be61c3c3c6c315b3a5e3fc585ee26e7b159bcec5960a5d4acacc2d5be24566c90f15357ec387d3c2e58637eca1bf379e8a5282255619dd9c5293b5a8bf68d3c4f96a256ce5c58b3f87c5c5a8b1618c7828c30e964d545ac156721)
(b 134
(k 0x4eca79599dc3ca79399dc248b8879dc54638c72684db393b4a90f5293b81d4c12b0f12b099891715943b0cff2664ce771526309b0a7c678b94bdd24cc33843ba6ee1375112b33afc5caf95153951b4985accee2b3720e53d9253c68a5cc6da4aeac25f6cf399d909748df27f31879372c2564b4b7e6f3b8abdc22e32455be2cf618485aafc848afc3c9e9d70e4565eb8ced8625474d9d37232346134f09fc56c2a78719b95397d659329)
(k 0x65d930f277212b25661e5b61243e429f0b9339219c90fac93b5394f33f672ce951d2a52764352b0348d4c878a5a79590b3a355f0911f159d8b3c3e1a16652d3e42f70ee0b13b8b135d3d6a294748b135d3c9dcfd2a2779b456ce728a52b2b517715f679dba60a59c95b0d0d1872162ca431c5c89564d6642486764bc538b518753c68b595853ad6ab0d27abb907afc5c4656e256be57dd3212c261430e5b3d2d361c692d9596190cee2b37))))
(b 153
(k 0x30c4ab244c6266fcbc4fc9ebe461ca64e3e47c8b357d1e3a5c44fc64528b0a94b08915cc668ef99889f28f1da782eea2f98bc245a92f9b96d2d482d1c5792b61b14588b6ab2675c95e2b32930b6961cde762e62e4dc9e94795985187695666f3b0b931865d233f4de3226cac9dca9d744da7d8658cb79694dd1e13311314a93b9bc5de31528e31547b09392be4768f154f8598b384d1d152271d7b862d1c4aa8ee994c84788b3898bbdbc94829f6d2aa2e3b4728e117698acdd722fe6b49ee166f156193f2732f20b378b86b28f0528e4eca3d3e0ab920a5a8a7c152adf12a2d68e8293b29e9914ae9122b58eace42eb25e48875758b7cc66e4dc28f3782cb4458ea255222cd773108b9d8b90f93aa9e6e5365619161cec45cdc45d1e6329898b918a22d7624e52c70b15dace42f5)
(b 183
(b 136
(k 0x14754c818c50c5c3cec43b96525847e88b11eb52b29548b1cb8b94b8b165b0f2e684973af9672c22fdd7032e2c59d8fd1772d878c3186c597a6f17)
(b 161
(k 0x37cacccce3aee4cd8b3112a5f6ce0f36f2db3362c7465d6a5d9672625663ac575cbc7593d256665bc4aaec99cdc5f662eb25adf748b0dbd312ff339d8c537c758eb62cee3a0d475d9c474aed55d6c597c5437d6a2458a596c231c8a9334abc5764ec62c744cd4a5a58b1575c24539334a9333e6c245481be5761c496ad49998596d9c8c98596b15fb0f)
(b 160
(k 0x23a9f15394cdcfd1879e843a56ce0e32d9bbc4628b543c94b1494d1de259e0a18b412b3332d25650f2d10e18ac33ac4fb7f3b29b08b928f2b18b2faa90512a5fb24bfae4e51362bc48ba5bec58ecec528a72d7870a761cbc45c758a26c33aa4af2762554a8b5c8a514a13e7161afc51e569b12995b14c38eb528af0bb74a94e213ecf43a545f652ae8b74586b253334fae5e331)
(k 0x12d2cf3b13b6fca422d8a9693312e1cd169507945b1412db69aecf470799dcc572eb1275caca0e6b52e453e76df6490518a618955ccc45f89512ac55cc74ac98651e6329758952cea78b5acb2494b0c4a67675cc5ff1912a8e93310e6f8c2d1df2314589877d2c34794c9c6289b2e68e1668d18a9f6f8c50f34775c76762ccf10f158dcc75b5a3144fbc478ace324a64f3b4b6630912a37cacc1652207392bb2925a21c6fe7653612764a49dafd6b4f6190529f2b2523f72ea525a2969e37e76b56489514a2ce064658b3b394bea3229652729692c2a596bc6630f))))
(b 136
(k 0xb32523ac3e5466318e8b2ced2a71222cc59a2e421a33b89cc431652276a38750c73ae167b3711e22e4e2fd8f2986881afc3c8bf7eb161ec3)
(b 166
(k 0x31487acc5994711e23ba762852cb5668b75cc47e8fd20adfb4a524ecd17cc644d9157592d4a496c55be4dc59c3df2c314f8792a2458e294879c4969924aa4566b5)
(k 0x63cb78950d2a50a394b0d8a3144c606a3ae4ae8bf98b0e326bca3a963b3b23a2cd6a61845b14aad1e62256ca4c65b0d2623f55f14b4f8c8c5252a718aeb86bfc505e234461a9434ad5922547eabca69fa40e720b5aedf4c594b0e7630c52a8c34566c925201464cd2a517ec39d8a596bc6622d45a986f72aa9f18628eb57b8a7ad652df86c3ca69370a79bae632314689859bb24aea72af51de21dc62cf4a39292d2759b8a3da58adf2d24e4a3ca70a4b53e64c32d9c43b16baf16192f2df3712aaf2d21dc9b9c4b39657ec35a86b186bf0919795e44cb4cbd4ac525eb92d6256760a5c3a54aeb16be2d44db165e26c5da9462ae68ef19888f262a71859e8c35398530a635ab7e1b15)))))))⟩,
⟨(b 115
(b 99
(k 0x1d469850a1e470306cc0da747252eb28e32e46ff153948cb4dc4a5a640d1c34e5a4b68e34c175a79391d4e423e410f5725ea3348cb2eb4e1f4f31653c24e9d1234d3622444c3db2a519629de24bcb3d1cab871a7859b3c3c65c8c6bd67269311471906ba7871b3c35d60b262ce34f90c0da73b)
(b 134
(k 0x94b4c1973969c6429d8614af9263935b9961fd0d2a25470b291af9a8f94394f61cc49d94f989b194b2da70f0979490f12b295b8a7658cb5d8c1112cb2cf292a213e3257ecac527723157738b1cd6cf0f51da7150978a9764e44c536c36590f20664e1ec12062962ac521e14f3b8ab2da6eb)
(b 106
(k 0xa71d6cb12f228a288375e1676f5252ed0a9c8deac71159487ad9c97c3cc2a9c3ab152e51ca3c652308b0f609470e30f12fc992f3cb154a4ec4ed3b29098a6e432314a55e76a7c3d476584a5470d21a98c8464e770f276f581b4c508bb136cb69826cb1965499dc8dea284919639888765b4e1ef9)
(k 0xe31c71d3e4808f50cb4dcee462953b818cb87a8ed31056392924613e2a58c91d3e1f356994922ad37586596d7ab1c658b1d4c97cee4628e528193b227632774f87b4c9d93b15ecb21ec569bad173115e2be522a6d328f8b18f632ce1dea25368b3b2a648e764ee5f13435ea38c94b2c69c34525a7237f8555464ee9ad31464ee9a71b2e2a38c5562a18ae335eb7b488aaec659af5ba8e9ad3878bb2064ee1e1d596d326274cae961989149788babe4e76c575a9c2de922ac60addfe262c12ac82ade4217659d8aa527243d4ec18a921242f9638ff1f3210ab62c55ce4dc9a9233fe0a304a3b9e2ad329237ae229e2aed718e72461a44dd8e2a31cc9b14819c451a9e76d3658a722a64e7652459c8b3b62b4dd719))))
(b 145
(b 112
(k 0x28e750ea7d0df32a94229231ea48f56454a8bb2254a232254fc9da3ae4af9192e7519d8a5b7c61bd4abcc4bf83aa9c87b0eaf3bc98a717e53c3434d87210abb0c51d1da655dd7312292f21a6ae7767146618d34890d2a31d75d5c90cdcfac510f868b921a28da62fcea4ec90d5e1e34e4669be9370a387919cd8a382b4e2a1c43eafc43da6c51a723618d333e5297230ceb48cc4988657388ebad725fcf4d9d65116a769cec4b5721d6a7146d3b4c368eb5)
(k 0x3d48e9234d8ed4592353d342530d5f93d91b0ca3947a2c645b90f27ea721ec3129769cf1971b1c71b562ecb38a511ab5d5c14b3b2f194494921b0514a2963abb26238e928a8ab112a5ba8b9156b5b3c668e28e294a3aadce08152d96ce4d49dbacc397ad61e1d439d6eb59188caec3ea0478905ab94d97a8ea525e5a915789398caac909571f41f50e812765d4b8519a4b39f54ac362b4c528d35c919628d30975d50e4528a15f4d60a2c5ca9dc6294468ed8a9192283a8eba39154ec15b8652948c90d28f154ea46b915e08b0f04594c357e1ee2a7eb1586df))
(b 157
(b 124
(k 0x1d43abd43ab4c49bb4628afb16ba3168e0eb0313b609472935f2c72917ef508621a7b34ced8a4527640cc540903468abbd4ea7dc28abbd4abcec76a34b1963ab9d726c32ce1974f81947909471d6c56195f28ec17396776c64d99570d228b16c6254afa8e57c65cbcd222cbac59da9f3f)
(b 112
(b 91
(k 0x1310895ad1c8684d9a5a73530c3d68e34d8617eb54366b5716a2d51a2fd8659e6a3d4bfcc4b4c368f2d0812fcfa3ac1eb4d8234e7d0fac362cec6f94d3231925ac36989b21adf1cef13293f57c5ad5e722d497b152315)
(k 0x10e366167d2ae11435e9ec658c6b21d22134439f676c52ae53cfa14e879d86548ad457d2a4b6164c4488918aecc69ace25af5c78d3abe7cc399fab89529b570b74e34c53bd71e55ccfc56bf632be07aa725ec32628b6995f94869d5f2612fbabacfb3b628d32a7312ae247670d2ae2468f212e2635865ef024bc69d1e4626ad325f7babd3ca7887016e7e9eb38571e63c8a9b335d9e8e2ce5469ed397ced6a692162be36b3f632af3b62834f3b69d3c43517575a886a72eb3f45f8c59dca442db22fd6a20aeb62df4f62d45ae9d0309d975a7b4d6b5742e6a57cb1e1c13da75730e48448b4eaeb58a9572d4699195fd3c69a7f3b19f5f85910e7169a468e5d2ce40cab9f73e10e6b0fad54895725b0bb18d31673c64d3c65969ad6768d))
(k 0x14eb70a3529ced927e5bb1ca388d53881b655613f8a9f45ba2d4ad314a2bd8251c57b14bb2dc5584d6933152afdb21f498aec6faddaa4ec9a9f48cafc34ad4525124bcb3905abcd44588b22d1c8c9470d7319fc558a51ca387db3c558216c1fcfa695aa942254a2256a294364d2b5a3adc5290b2956e24444a956a8d69bac5158a09b52b04295831527625cb3ca4d2528b3ca475122a562afdbe2fc5fbd41f4ea2fcbc8687d5fc0cab931519635fbe48aa95aa4fc46ad4288a7ce45aca70a4c48693b144eac54bcbc46b049c887378c2dce6231498a8dea1f4abced7f031aa245573a8755abe44d871608f516997cc546114317124725f318a8a3cbc775f83f9f4bf5aa95a6c3)))
(b 175
(k 0x34c5adb461c8451d22205cf312464a58b3b0ea1f56a55daa2d5b22aecb33e693c67d0c32a31565ced8a4848a862c559628f4928f1569cc4989478acfc5f9b2454a7c0da6b521a2fc90d25be43498c846a88362c55a6c352853b5453b2c28e62899318e84d2ae7d909c78ab4ca3b651aeb1962e4a2364d22e6761aa34d4eb71b2cb3142164610ad362b0d022ec5fb2ca987da6b548ab1451ca4c4da6c352bd4d998245572768c51039d9f45c886b14f24a49cc357e5246ab4cd9b162ac34fd4ae3)
(k 0x61c0ca392181b8ca3895243035c91d14f475ab2c2d64234c34e4281f18911cf31d9869c346991462ca462a7f152161758a115b24a490b2cb3a16d3252d928e6c5f8bf21ac56589121645596b92962448a9fb15a65245ac55b269758d304590a2c69b0c21d722fdb20c59a606b9315a70b7a8d302162883618bf0a3b318a818c9148acfdc63dc61b546cd1c698d311ecb0883eb4c909318ab65ee0fad3819011498ccd42aed99887d61c8434eaf156abaca38cb6c95d1579aa2b3122ac36abd44668e1a67d255aae3a99671e34709169b14698b9088c13a90d0c3ae632cb21a434fad38190d2ce59e2a40d864fe8ed30fa22e6a435861867db88a3d9d0e4563acb62bac59da61168e30cd5d1c51e33036092122b3f17e34e6a2ed721a68b65c6426dd61162a20d7ec362b8e76a5))))),
⟨(b 140
(b 187
(k 0x45c978b1b78bb0f34a4de29d768710da69769f0c55dabdaac31328b95e869292425a5768f121b0a52af13b91a7d86df1864644fb0dbec7186354a9c645791ec32a6fb4894b1f71915e21d1ec35db3c91852c1e622bcc39d9f60ab871f61f679b48fba59231e73bb1d84a5ca44591721a6713b3b43895a2d3641d8657dbd3e2648ba6c4c632a51314dabca592b8cbec4588b5089b20ea13bb0d76cb1079894591923177075bd0e4b4a2c8ca2cec59885919be918698758cc0cb5072525dac630b7fa5a0f3b5792929a4eaf6c3ac7232362ee76e508f4f8675da5307618a728a22e5229085a5dfc53a64a2cbcad5c92d25abb4a5f6db)
(k 0x62cd48bc1c163874acaca28ea58c60dbc569362c55e26593874a86910b1762c8cbb98716231fa75adbca18c3b7dde56264b79214c8c94addc6a8db2c73d86885a2d9e47532464b452d45761216f90d6aa46b5a993d10a1d5b723a286d94b98c8ca28b5aec8465bee532f34e1bec92ff2f3a9212c637c65a7ede91a56ee2de54e4e94b7c396c60a56f1be685b76342c8ece1235113b232460918ec8efe9ca436f514336432962cec48d5e15edfac8b527b19618c3588b11624ed8a36e4761488959fc5ace464d943a939b087dce6df3d15365a972319a32d9261865d3c6fcae43194f8db15e8d16a6ce7a53e32486469f19653d923c6767dac4526329eb0d771b))
(b 120
(b 172
(b 181
(k 0x584b093db7a44c9ae49685d4796192b0c69d6a12447ad60613ec51265658eb0c0d2250d772c2166792d89f31eb348c0df65dcc9b14ac891a5c0d724546ba3cae8b56ba9cd0927af8b599acd5e2ec988bbd767a8f61e34cbaee5ccaed7cb08c3aedbd8a38b5324f5d81cac2c881c9cb6574fe49481e4d6a07bb72cf03a5a0e52c396971d0dfbbc56deed2d24ac4f61b5d79d1e2870d41d4b0c356d774a23ca589db7b94a8d0f1e2450752d7747)
(k 0x7504d76898d0c8ad958b2b0d54acccc1891a594b989a9a2c8c59cb3d3e665bc5c607310c761d164675d23091ab61b8f08586c5657531664f5724547d123c7296b90c5a192d9edde1a5f4a9c56622d69e52c6ba15f62972713118f4381c543acb5db2f1ae48d7624497cf4c58d747cc54f618aecbd4b39f6f0d38b38e31e5691a454f86933266ad264b494f61a8a10b2398cbc54d0b075c9432321270db7c552f15de79152eab0b94b0e9ede5bc5d8d6870776853ccc59c3453931296f195c5453b95f747))
(b 102
(k 0x912764650eed2bcc314e57d17466fa27c7892353de421e2e2b55eb75a68e48d873125e4c437ef287b48af15e2bd07315b93110f172bd4f1525e15b3ba394b29673206917d97d2769f083adf022de63477694b2768d1669f06f6ba0f4727a4f6964ee8a4f6a315578d70d7a3a3c419dd871d)
(b 186
(k 0x8cb1c24e7651c9dad44ed3b0308710a9163a4e462772b091a5c8d8a25499acdab0d2d221b3d91c540d5bd999bba7e1a246b3bca33312fe48e6648e566846b97b91cac72cce8e2e6362444296f5aa4cbf859a1522c59dc748e89dc76fa4ec9dc76b22b456959246751bd2ca6b5498c668e0ea95147e092443ad4474fad54653e4c4b1963aecf62aa7)
(b 193
(k 0x13b1e22bdbe29e062b32d769f71513a29d5e48d864cdf64bddb1d2064549d23ad532ca757848d0a4ed1d7248c9d106d532d8676cc49592b13a916f9776a92d1776f8adc38ada5cae8e13d2636f95cee0659c40d074b604a3b5495ad66627b1510a755dc4be9a29aad4bc3e8bce146fdbd23939e827a2d4fece630314e30c7d5dd0618e5767b0348ad45fc2475e85a5d1e470d)
(k 0x1511873d4ac9ecb44ae2b41133ac915a38a3c5e77312b24f5e2afa664f4afcee56969151cb5f16629f0b3b98c34396622cca712a5ab2cd3891bfb16771d18641c9ec8ebe24c61887a8b146293d9195992b7c4b9a108591b0e1a52d25acc0e76047a174f2750462cc44eeff1da39311862fb5192da44668ea0891cee4b5916f24ac59d8a5cf440e7a24d4f3b2c74791c3498857a14a3b2ca8b16771d4fd84959179192331e496ef039d91921b2b24e29e63232073ba391d23b312774710f3328f1925e22ed7a3b548aa8e2bb252ef159dc0efa3144aeef2309ec549eb0d8a4c43fb0c98c56073b0c52332b769151871d29c8ac0e7622ac5122d58bd1edead)))))
(b 134
(k 0x123186d52c2b794a76ab29cb7c288c925252d873b45dbea720640c4f6469f25229d5e4a457d0b234fb5586454a8859a0a4a4944e657858aca495899a9abdbf0d12f6283153f230df9dca44c57654e464bd8b1566adc21ec25bc7725e6221e4a4ec39c554e5444f656fb1a95bcec8b8954388f1e6954b88d0774ac544a937355bcc464a77250e26493b22b478b91511552d1e63395d8c31679c8a399d7252c388a92cd742c71ab561cec8a972545933113d14797cae2a23c4bd1f159dbee52cb)
(b 122
(k 0x4ec919615392909e54d062df695d94b94b0ca5ab2948a4b0d6a4f44a6c2356692953abc66ade7653497ad4948c35aabc4694728f591865dedf3b94a9dda14f2d2464ee5a2be5ebb8bc54928cd236c90ef210998dc5e724bcb792b61969a3cec529432d33bbe962162b56182bebac3a3c8652cb1851aeb50e2cd9d8b527acd2562cd864559aaf2d24559a21447ad491b355e5846b9232872fc2c554e83a9823c47a2ceac312624a6747ad4b088acbeee4ec52c84496437724b85618c2cbd9aaf185978af6b9694c89da459ab70c99c8a595852caeee2c4b7cadda4ec5767b77a3a9e530d)
(k 0x2ec53a3c8cd04279aa684a8d1d77311864c562544accc5450999ef0aad538c314f851550b3378968f315dabc3591e2ec2955a6acc4acb1d6e2771d1492933b949355db0c616762b42967729a4abc918a3c8e3a58d2935323a4d1495852d7d3b2a72f948b59194ba3cc54f1522a49cfe19a916a8b90d6245aab3579492479d31c51e625d42dcb73129315a9a0c528f310ed5378d58a87b57ab4648edb09512565868eaf9397716f8ad4d5f296ed0f3ced1e632953c3447947598a3acc8aa8f318e91d29ec90b558c84b497763c34fb2564bd6a4cd4a15ea72e4a5a3cc652cb))))),
(b 166
(b 99
(k 0x4dca3dcc0eb51aea9f3329615a7107134d3e66195332772329e192464ee9f4b15a99c0cb38f08522e30e9e09c18d144937488abc8d373493329f2f2662465f9b29e8b833a5e46692c93129f3545c2074fae95b3322e24646253590b2d130e9f2f1a33740decb2869488811a69e48c2850277f074f978a7dee6ea19032cc81892914436bbb7a79c481ab44b9150df4f73947658cb14f86d26064d9daa4a194bcb91532a4648ca1a7691ab8673be2a265cba946cea2911233ba394728e51e77312f250e6a26583acc969f0715e41c2850e5fb08a114b6524a32f2397a444952252994b0c0d0620440f7672e5e91638b309a73d1c9284193553350b21744893552c312316699328af09afd24a5f2467f50b469f53)
(b 93
(k 0x92c2c65cdc9b8b42ce16a512f9192f25f2342834c8da254c494d34352e161867d49468d4c2058665d766ea3844cbca19f44a686a3c2d4a4bc91b44aecde764f0929c4929f52e30689113255b9761a5976527620454d867d8588928f3b1a4cd166c3428135072f05d61c9442acc8968834a0c1fe62215661a57671262262c3279f440a254b4f17bd987d2b3230f798913373a856912b72cc44a5e61d1d0a51c1a5874f52a44a98a52e6a99f45ee4a134719f6a74f9798354e6e22b7329353574b0c967703)
(b 95
(k 0x23446a5c989bca88759aabc5284c98d5e14a9922516107a8d1c28a2522b713137907112815788d0d73592b1c8b94a496064542f93baec95164c546c31424c566102af5293b81a2ebb)
(k 0x17b2c625cd3071174b94f166c757852cd210e2e9761a0497966b18c30fab3a7d4c53cd22ccda4bc98cecd199bcbd1e0e12f311fc42accbb408a7acc619e45989761a86a644a941f90a578431658394fa9cbc328e3172cd7699216294918a597983216999be8cda1224bccaa52862965e2866e6d085a355e244a1a356659bd82ad22672be56492b8e9ea509997b445dd4b0b839371062ecfa15f2526a642ce162bda2a10af1673150a96a6c92762cc59add0a81854d461c567319b8a30598ce6e1a617352af1507f22a5f2263f9787f28a6b5783b90d66d14c83facc5b842c8d66d11562cda35716689931a5c2d1a2a7232a61f459e9e668bd3d2f12e58ceb57263370c959c2d42cd))))
(b 160
(b 112
(k 0x2aa710a9be92313153d6c5486353cbeaa5643367f558eabc5399b13)
(k 0x3249baa48b9259d8cd2aab48188d57ad44a4eea5226206a923b679d8a2b9e462d466ab6668526a45cc62959240d76137aca84a56191709bc5d024ee7eaf5a95527e5499b0119af712e25c37d16fe12f31aaa9c91840472ad9fc7491aaa851375488156b8d13bb9d459e0e25d4e28c7b64865073b3c5ca55d89b9d456a956e37c9193f8ba849fa6e9dd54529bd32838d9d23475aa269916e20542106e34c8752067d2942c86d488a70e353936762254ab712d89853cedc6c35489116e2152313176a123a0f65763b01b88a719bab9646fd648192225d4e85aaabd9a29c47512e3142bb14a27f01448a353abd924049f91db38d1107678ba84448a74096704b53c5d4265cbbd9d0b5524626b6735723d982664691bb88ed9d4b475acbcb39039d8590e229cb3670a79dc1ca9a38a928ea55084d224459554ba9d5eeb))
(b 175
(b 99
(k 0xaf1d135489642c90d409dc529019aa2491886e5ca9c8d924762e042a9252a597d06b539181697e1bad1fa26a978689aa5ca1e464b7917b9495386d169ea1146918a9c8c459890714e48e0241e9e8524648c54de69ea1929032cea18ed54a9a4e154cb8fdb9a44b98cdd16f628b31a9d3e46113ad29e2a6ba29fabb3a14cf94f1594f2fa863b4712e1c93f9d875013830c9b38e51230ca3b3655c44d9ed69d914619652254c19244c9263175092314e412442f911186acc96f24c68b4f15186c5d02c7)
(k 0x1470b2af1c62cc8e9f55ebb11da38718986557a94408810afb3aa98603116d4c81a78c32054a1868141e2ea10f62254a2443cc756e1c55629c4960e7114a24a8347512b72edc659c3a897429647914a14492c1d0a895789a9c4988b309e9f5b89f57a258e2ec4f89f57956851465c50a1f44295d5e20e5f55b448e8492a665838bb36a9542c907dab91d4283dd5c3a8753eb453253d5723a16609a78af8bb454240c475a29907d68a841fd222641d5331d578915ba16aa4ec4515e50b44345328589b343469e48c3ea7c52cd4d157852eb31d2848e8a55994f02d68c8c68c756e85aa8918995b90d61a168e0eaaf29e4a61a29c41d0b4f928df11e1ceab7d8eadc8682950b4f92b0dc632e851237726260e6f3b0cb3a9f4b38cb3ea9626a9))
(b 172
(k 0x9726f4b15aa516a476662d67e494b394bc794fa9ad6462872585dc424f59918cb19a978590141c6f86fad69e80c8ca292e335570b13fc2a4e52e031db8abc4b96709155c95924b4ab050e7f255c50e4ed56972ee48f36892661a4b5e6e7e9daa703246277192cec6a8cd248d1a25e6acb5a8af1594fa5ca9c0c28953a79539dc955ac70ea1d4fe14f255b976112b724ac756854d42b7688af176135562aeb2971124fa944d6c25b8df57c9592e31618ca162a43493b86a3ab51521fc38a7d6a5d91d57a96ce2b44b9194f84bc64fe3ad5eb512ec7142c3ac92716a4c712a996175c8ca2931c48adbb9d71da593b11e4eea2b0c6443c750b818772764c4b0d3cef1949d1d2a5974710a2a6c3ac8bb16738aa54a4dc3e84553aa59713)
(k 0xaf15e2a627311a2167072c2aad9d0b1d0fe3253e578b71927122e83156c7a895526e53c65d868e216a571c64aa8c1a65661dd97237e89122f6b056a058e89ddc89919a38af0e313bba6491856c8eb35310644d6648d6a5555eeb22e2be8e8989763b2e6210aa5227310e3a79512b77759463b2f0a2bdd7172272d8695329f0725aa9a8480955a99595583b65abc4b85ad6427ce3773a851122ada984650b5115a6b5592d65b1caa959116ad63b8e4b35)))))⟩⟩⟩,
⟨⟨(b 178
(b 110
(k 0x2c46093b48d723c5aa3c44cae459ced628d1462649722e33b48586d3631634f8c91530455ac5f61d43bac5e29d027632b94686d276f146502c512e438b9287172af4f18338ced1a3ec8722e55e76ef2463aa8d0221c519d477a741cc8d32134a89042cd3c4cced62b5)
(b 117
(k 0x29cb1a749b957a7ad47892b1928b9c56a45c32472714e8b527572751b21ed7216a19a7ac4146ef394b1a785ac5438bbe2e2c3152c5728d)
(b 96
(k 0xfd296586ae949577789da8ea21127139c0c6ab38a8caaaceeeb50a352855a8d3a1329d91b342c7577c9612aeb92c72baa99109b2be8d29d56a22e2ab948c51629da3becb0a464e68e1c4b9c8c62d1ce6f1)
(k 0x139146d0d44c32f20ecc31aec22a295bf6ab69614a794f9c9cda8c64ac859d642ad3b61778f12e7391e35994919232a3ce41eec62aeb2ef2723c6ba26eb1acca49b132a24e5ce4545a9ad5651d8628f290ab7dce566272b3352136fb95da44e85acad66fd28e59672ab7c8a3beca7c64c318613afd13238aaca7b51f66bb08fd46461c4e22335231665ce4655c5dd46564568efb0e3bf6724e65625e95bf6a23e68f69aa947094dae725f04eca6734f29e1ee46a395d94cade27714652c5dd5c9ca9627663ab934a78abae845706812c45da66ae4ee97775a9591462d44ea8ebb3b18a58e4648cc9a8d3b5713a59c9aacac74b66923116c926cc0accae9251fa261f32bab84ca76973b162ab8b70b14ee4d571fd3c51851a774291a8f63a694308b4728f61484cc8e4d7702606722eec34f29e1c55659d663305))))
(b 162
(b 173
(k 0x772a35509d7dce48995d1f29fb0aa22c45898c2da7e725749f162b382d340b3aec169a53c51ee691be467ee6fdb0991a8c84b6ae6304c2a7d7e648a97796d2d231edbad28ea1e14a7d74c88abc28bfb6acd63292964e422d3b4d67c60d2ec715)
(k 0x2c438d643ab548ab1c53d6231dcb212ca51ca39ddf623448d3f0528f65182a1aab15b199102eac5678122289dce9e18c589251938539b9c2d9953bb7cb294f928a74f8b188b0a9b24609e4dca89db2b1cb5858b644cb270e324e22c4b7132c94eaac2d8c9318c955aceb2324b79697cb0a2fcccac7234f17e31c63a8d3e50e4b6129a5868f2390ce4a798d31b4f6398152c63d32ac8c14696136ec7dac89953cadcc323b72d9677b58d3e723ec588b9ac582616d608a8d72d3e8e324d5162a38b16389d6ad3c587629294f9c8c8eb6a321a1ca45ac6aa7e7230cb0dae262768e635f63549cdac7d905a7ac4c335b47b28589aa2ce274fa687d1624d0825ac9b6114667d6226463ac78eafd94b0c8c1c49ae532631f4f58b26421c460961326713aa743ba962b37))
(b 106
(k 0x2c72b444a798e58c247632dd365658e771d05f93eba61546596d24dc26677237e94f1b515365a6cac91cee3b212c2586ca52c3a8759dc0d8e4843acdc58d0dab252962a4589811df5d2dd3e56235596a89bddc5a88d54d3d8e2d34728f5d5662651ca6c7c17f4f978a9a3d747288f5fc964329)
(b 98
(k 0xa5cec95d449dc94c98b10713ba35f631ed22648d2c547c2ce4a3911a893b26f23928889dc91b3491947b6da45a95f7dd5458e1673592d664d9a17eb5c283de3c4cac547b49850c9cada6b22c4d2a567711aaf7dca4469476c9574dc4fce43dceca517e9da469909cdcd469da356a28c3882da8d3a812942e6468d66c843e60651e3a13373099cae06522c458a74c917eb515d8ea8e0a28c48546b52061fd3ea3a949489dad606a38cac86468d0a72427d5188964ac4b629eb52c5ab4d)
(b 122
(k 0x1050ee16d9a2bde2a6ce478ca458e2a4dca6c94a3ca4ee8a92bcb50f6cdcaacb3926d845360a5368e22729889292e3059295517eace4c828b51f68d57e144a43def4eef11622fe0b4d9cd3c648c127225d259dad60a4e478c547dca55e712724a55ea71622c458afdf62fc2d96558bec3d94f9482dac6caf1536728acac608bf3e8970979c87b0b6a30f6bfae8ec2fcdb2515e9f0d64ad7e775a848d2e6b0714ba8d9b21)
(b 90
(k 0x12b277511f61fa8d2c4c63ec95ceeba18f854fce4ae8c7a893b8b8a8cbeee234c28389398ec16ab3b6692f30a4eeaab2ce5f7150fb2c653eba646a2899ab1d95852f0b1d2aa5a422f63858ecee0a44c1ece24ed1b05354468712c71d44c9a32305234b6325aa6323a53c6d7171dca8c8ced1325664b165b17ed5c2d749d83dc1606354589979dc170b1116a4447e335aa9f9cd34316962feba1f55e44c8887dc7a045b854edc66b571e8d0a52d98e235aa9f27225e6467385c992f54969a88a789ac47dd1e9f292064e5322528d66881ac46481daa6d299272b596b11d54ac44a52e2a63a8d1dad44684523a3565e8d1db36ba3f4aad443650207d40e14c2d571e7b1518e91d2d67ed465e2bab59d94394a3481d1d164ec1fda44eeaf1d4a432b4f54e5e5b6535123a537aa08b2929b03c2ce53f21)
(k 0x13725e52d5d95c74615aa5d94f63ca44ee464ecb4cde0b2533a192b5c2895d347df857e29c1df6aab2ecc77e8b8a6e3a0d5c2b9c4960a9b06613afb5891ac7b4ce48194d95858cde4a414cac8c639257d89fc2d9482a4a48cd54fd367231d47032b528e61672fb11616d3e92d362a4ad2f2562d70a2a32fae8645466f1118e4be562d6771d2a23565e5966f250c9828bb2ad6a11b15668af2569b136c77d9111376578ce4c755))))))),
(b 104
(b 147
(k 0x4d44c93f6099b66ca494c748590d8793794a3a294b0c3ca2c3458e4e86ca449e531d3bd1ca08918789bad4c31eb0f28a335ea58d4b0b949019283c8a748ab43eb043f87d49894a95122cc3f82ca2d2769191979b73be1522b50ea1d52a2ac59d043acbd22cd8693f0b666d04b7cbe3b2b1799a853e86824465e42dea1878512b61c344dec6a2c2e52164a2d252f4a62a44488c050d9292f1674127f298eabc9d88f26f0b8090b9292712794c3dea4be3ac7)
(b 157
(k 0x29cfd1222d6564adfa15ed914ad1142b594d3c2d65229f292269527e0bb29a78eb34ad49a84aca54ed15790b21619b9aca69f7124a19e990ebcbd8e52af197a7861afcac8ac4c3fd1d4b3114a8a915998bb978972162bd4aad14ac19589328b499689328f7928e1f61625d4a6656aa712b33d264e59c6c87795a26a515e2c6ad95c2c2869eb594bd45888924eb17a8af92b9c8a89ad3d63509774949fcc49fcd55e0c34bc958f172521fd4249d2649efe4a43464f534be264c4246fa14b63adc9e8e52456b0c53cc4b38fa3654a2df6731757489652938528b31a7ad6570d)
(b 102
(k 0x12ec10eaad98bd4a48a727731899138b9fa29452de445ef262602406629709914aa719e9557d262b332c62c70b508509276cd1e2642c42d272b127470a5132d1309319ac4dea4bc858cd0ef0b49d8c9b92f50937142b58896385cac9f827c9e8a58e0f4780866e249bcc44d663131331127e31b01b1949a2c2d5f29)
(k 0x752271115e524aa526764dcfa52c543ae5e1d68e0c31352c74a0a2e49c49d994bc45ea5d42d5ff01226a528a2b602525d6af8a83ead456abca08af8aa8ea58ea9c438fa1f4ad8af3eab61644c48b349d9373eab43eaa4ea10e45226754a88322650b0c89b3c50a2c2687d3a9134c875cc52aaf6894703aa85224dc3ab1c93d1cd225f6f3ec043486928f2795c344349b9a602af5a844d8c389ac578d749112226c656e267d15386893b190ba389789c9c809a2a1528b530c8394385a9453d6a61616af07e4a8c39b85185b1c9d87534f4f26b3b9b9370ba54cfb4f858c32630b52c4c869134352243461c2e9e4de7649c938fc515b22b5427522640616eb52d1d6329))))
(b 110
(k 0x29c98887965864659220e9f40e03531d24d6333731a4eeda25d4180ca44896f27c5055b4511f29808852831913e47ca592444ad91756a9c809014f90148490d1ca3ced5a4c48497731d468ae92430326256cc6518a0cc5218489fa44a1d3d030a15aac4ada9e032957c746196516b21948a92249d91e1956e7316216eb19ba2e2c642910ea2429749b0c2de824ec3bc85262d562c98c8489fc5964a30e4298e24578b56493161adc2635b5aca61efd056d9245d6b4188962514bcc860630485ab49287f93ad49792b8890b5864e5de4a1665b98a9e1e5a44f9275a88756c2c818a7ab61653c98a84a7d6d275ac3c4de260eb13618a795c50abc9b9dd6a5a44d4aa8b11f8b85ac4649160d32710b93e44b621cc88a1bab0c46c05450ce6c4fe07ea327a0a9e52f5)
(b 98
(k 0x1a29f224930fa49a8a56ba44be66a7266569310c94fd068a75adc294ee22e97242b19989328e3265f1d0932a22678598e24aba669bde52e4dcb4cc50e276d18ec85d22568ecec9da9449b0ca3a830145c959019bc86324ac8c987452931725630e8e21d5f3112e25c4bd3e632187bf4978b516b499092122623495126b54baec5d8428856896a52d0622a799895c443b8bbd5cc430e829890f7922243da49391230cfe2bd7749052cad92a787927176a8893b498509f97dbd454dcbba4c8606f50fe538a98af759fc95a9e62939270a76889f1113fd059b2b2926151d4fc84da949223350a766d0656346428eabe070d)
(b 119
(k 0x11115f153f467c7489adc2959242e4230e2623e8f292621631133c888ee24d1ec37a8a4bf488cc55e1fc8f5bc3c4c62230d1e4056f1915e484a3a3c8c92f90c0457c45fabb262141a28c994abe3a1f45d97f0fb3357cc499c5e2a49c97a56c92265dccd14ac32d623331112631314b4761ca5ea262c314793ca61aa7)
(b 113
(k 0x131111127794bbd44f90b445eb292425bc64508c37e8c90d642d43015b89513f2af334be2a25f1786897c36530124225f55c689795ea22e275948ad49c755ee92562ac9589f292bb90c05ea0939592f35c349492f25f49908ada5d3f2ef2f8a8a9dfc3ed0494d2c3e8711294c9267db8cbe1b0125e4bd7925639e7f5127f293a89fc542d6972f49c755e4749292f8aa3aaf5bc0c869375088513742c5499bd6aa284cb9d485dbd1922b330915ac0e5621494b0e264bc18e624de5f1528a4ed5b1d2221d49905bb1a54a2ad62a4463b3324a5563a476565565f0320247462ae9379891d8491d5aca55ea7)
(k 0xa2a3a772c443657291294996e4dcb753c645b852e53217e875818fd498b758925252af53b0c9b89727c485ea4fc9dad62a4fe3aaf818f558b04a094e1bc99cc55e45c95c6529253470714b93726f2943c85fa5245aa5c49c0c12e93858b529f0b90ca5eabb))))))⟩,
⟨(b 124
(b 83
(k 0xa5c3c515924a5db331a337266325be992566893722b331421273762c9462cac4dd8b277a882b05da55d6712e929cf7743c62cad92a726e3247ab165631460bb6674d0c0bb66620ac950c62caece4d46398f649cf3320b2ba78e789c64579724f4c108cddd62e712760bb458ae58e29495a4e7504d9a89f949676fd6c8a9155d8ed539bf330c163c3d933f)
(b 73
(k 0x29b2b344998ed266df15ac314d99b150f491ea4dc6fcfd822ce57e6ec1618514e76727ac32674b0c2ccd4f37157a69692ceabd35db2b62c542be456f6ed999772a66e31c61bb67eb1)
(b 93
(k 0x97b0429d8a26edf1868cb1692870d56985de5ed5429373a875182df5292f186a734c9489eb0e9b0d62afc30cabbb58a52e1e4a66e43e7f1514a434d55f83e857cbd82df76861cdd8e08376cbc53cdd8ab1)
(k 0xbf1924e63adf414a796764ca45c887a48ed25ee7588a2d9cb4cac6a959678a56f933a2cbd925fa9c60858a5287bb592990c1a497e1da2fd4aa764cfcc08b9266ed172e7a48e75f8c4949a9a836743ca2967a7cacb38ad52cfd93191a22ac52b4c4bcfa4bcea2c66e2c54adf60852b045292f76ac58641455a9c52aecaf8a7b3aa64ce1e2bb290a749c967e29e56136b10937aa4aa797bb4ada1e304a0a96662c4144b2b3abc4187d5894e9f9796795b7d9230c49ab456aae870bde048f7686d9bac58e4ac2c55a1833f3acdc5896764a141f582d15f94b14a1778ad9dda2ee2959367a2ccc58845b3cdcab8369db7b5889117b4b964ad9b45095952d9d9259d7f2f29a3242ae9b15768bf86cad8a8b))))
(b 136
(b 117
(k 0x282b12b444afc52b4c5c92f5f8bb12f428b952b4d174d14a53e1e54c68d044f8c56894b772af4d9986998c16aae6e1769f979d6a70eb5c92f1b2b16384054aa75d89f5fcc42f8b9173535292f3644fb4c4bda63645cb4c8aa54585f1530faa752b643cb4c2e93380b1502494968bf62cbd52c3)
(b 116
(k 0xeb28c4bb0c32516ab0ab5a94d608d11155aaad1616aab193554f9490d1a4d4c92d35673326230495a2e2a2d499b4416a975a6022ad7e8b25ea994aec559298a9971151936551ca4b2c9e7e1b3159987527eb3a94d195c1427d9257cea292c1176bf176c9528b3ab85fca453ccc98864a8e523264b3f0c9469864fcbd6b0f15652c59e9b2b8a8a8aac99cbe022d45366701192a71462ad4e25d872b4f814a7db3cac95cbd52c5)
(k 0x1412570520a4ac52a9d670f2c48782561f2558b1c4c8b164967262c57590f16ab12564fe5217782c5666292eb2529349e1e2632b628a6ccc82cfd629518a58acd7e2ef3315782cfc0b194c167eab63915266b116d25f27ac96d14f49408b114f4959c3c938c4a9e922d4b116a9d45ca44892f12f3340b1586d92a65dc94e8c31d651774194d9c618b3828815dd4e6e2fc948715f966a717629cb3a557e22c94a558f5b0a38a8b32eea73110e17f155dd34318bb102a7a9b0e6631431e6f291464f4ed266b32ae59d4ec55dd3464a9e20b53abcc428b0e56d1)))
(b 130
(k 0xb5cdc80b0c2c54e29d870d18a4a55e4fe0a2bc8cb9cb35fb644353e2bd724dc6fcbd86d533c979339890d25f1d2d255ee73111e22cb4aa60b29519392671d2a257ca453e3262cc69214b5115194ccc57b7c3f881579334fb14d58090518a11262a966a61aa4629be82a7d7ed3)
(b 106
(k 0xcf15227ece5287b9b93713ec513ea580b7c80c944b8af4f89990f67bb5e2738811b254a9cbf14e9f6fc54b092f2ef7110329578a518a8b0c53d86cb1517295f8bf2ef3d73c34466b253c27d4f330bf3394ed57893359495d349b939a2c54b48d9a486cd27021395fd3487881b2d269e55c43dc565a2cbc9b8c52e72d10e12f6f76ac4a7b265f596fbf44965229e1e4dc4f90f98a95aa4a5be4cc87ce53114f251b24cd29538c16f85114ed962d250e27c9995987a533114a5357662bf5464650d2e23153f2902b25d4bca58b25808d5085459aadf12f5483da2c54a96562adb2c55f92b256432b226f01b3ca4608c514b2784be76cf3316762c3d0243d52a72564065225e624c5b2bb14ad513352b7e2ad3)
(k 0x1052b70d14f1d0ed979138e88ecbe829f2ee3260a31443cdc9ba7d7e31f5b86ca4ab876b067e314538a776b066f1522a27d456288b648bf6abc46a90d10d9bca5bec718e9a89fafe2ae713f17f1d8093313726f3f80a7e2acf23a2062a6388113f050a799aeca7afde214f0573895b1495c64a7c3c8790f0bf9cc6453e570543cd48790228c92a2c5daa50e225014fca44a5da4144fb166e177052caa79992b2576787c55a6d127253c80ce4b3a9f059589f97a4a35453672c52ec55e8b052663667253e93199a9632caa329e4fb243469e4d53e29552bf16f5aa9e2f2b5998b516b6716b259b89f31ec59785ac667f019493526b6316a56e4a30b671175b9994d959772ee7f010f629d4a2d5b3458a9190a780ca4fd63929116a68c92fe5258e2a92b4de214ec518a9f2a2404a4a065227e6a3149f8ab4d9eab))))),
⟨(b 145
(b 179
(k 0xb7242b124682ba427c33adca7738bbc8dead11e2d5053d6646cf1d25f4a9868add4f59919591a32182b4cac9532ce1f5a6266d35cd664686882bf6422b2b921b5b17facc8ca0cf676cb)
(k 0xcf21f5f17e27c5ba9c5cba45bb64244ed5bb1c9c92353906d173853a02b76785ab0c49b24538a741b44498d153ccc29d930f7a8bed645c923095cfced22f165d4c9894111998b0c55e6721638a714e29db2c77a838c8c6493d91bd497c8491959b695732b231936782861da64e29e7a56cadd663b3b65bf45f8ed10123acbaca6b6723a62f1e43ece4c6a757999672af0f2325361ea70294f333abb2c2e56a21432d0fc7b3ba67635453cccac95732f434ce42e90a73654a0cb229a7bca1cc95ac3e5e36465b24a995629dea10c749fd863649cd6596b530e66c99d4c5e5d32fb38a6bd44766759bba1464933bb8c9a98c10caa99db4646d3))
(b 136
(b 116
(k 0x13b13190ccc1e65e2d45a90168c867703286a4868933bc868966a321808a10bd9c6672164887197391a228751c7953219dba4658cb688a714ee90d1a787f0592bba6e2a114f818b974ce45a8a7468c3689591a28574b1e5e32c5c8a768b1e77232f255f2a366fa48e162d49da1677908890c92c95c439fca7508ab16b3b276451929f30d8e21c5acec2956ae5325db0f)
(k 0x48491b1d5f0c7748c791cec9d89d9dd9f0f1da3b61e43c57ba452891a45d258b9d921721dd86418854f822a455ae92162dd2a428e92622566b2348843c2c91ba55a10ae74fac58e48c3fc3c4289f63891a45424ecbbc8d5ae927a43ebe31eae1073381881b1e4648449e1e43cd7a1243512733d85ac59e26a4beab23276556661779ab1d5591a0da24ec9d95991ba50f2943658eb165d4c97891a4490b9c5e642cf13bdbb2d624845fd62504add566a9d8734d642c727220e42cf15991992cb74933273232aa4ce428368cdc808934b94e14e30db229e77232c4588b76cc3d8e1d2b716a31c23adcc28c919b5339aa93b938e9bca7a772fe1270faaa9d96fd))
(b 154
(k 0x10b1730d27621b6d90b2c9f1922c64274bdc618b91634f2733b27c5cbdd96f1)
(b 157
(b 112
(k 0x19355192912624ed22f12b24ed5e42e4278bdc4392f0ca448895a95352852b552b4f64959159abd0468cf45a969abce62e077acabc2cf5957c16765546493382d3e42fd1571a34fc293bbe85a8b5bcd3e6a2d464c2eb24cca7ceca794faba1677908a50714e94f54b449d86def271ab8d99199b2f217e77cd9169eb5828d116b3b394c9578a9952d110e55c48cb4ba40e76b5638174faa9040d3dca96a95aad3)
(k 0x7c848ef6917b8937eb2464921828e75b9534fb1c5b85b6149dc149dcb53e59c91844b1d6aab0d5246a185adeb24ccabcb43dcee4255c859ac5ac8c2856a53e16c99ab4c9090d0b70f33ba793591b9d3e24267be5ee15790b25fa4ec74d4c999422bc578345f8f25b4fd342e8a9508896393b2a6a5192e94f8b51053f9750f351423b51654c50d354eb72762a549112c9a787f087a7ba6af2169b44295f231c14f41d8be464b7d3e18e5edbf4f14ad548953568df2773915919341a7a62d52764ec68adeb2c729e55df3217e8aca9cac9dc528dfa692dacbb45495952b549d8871a33b25ae9acb1c8c8d19d8abde50e2041fd3ea572c85a6c3))
(b 127
(b 166
(k 0xe72665f632324bc9799ba4463ab4126c9aabddce122c56fadc2e65e4cce728624eaac7418df28635562c30c926a91ba88761b1e6e54c2c587372a73b3555a53c2c66e3269ec77bbe4bca6e1ddeecb09bb56324dc68c1596fd26230e5e5666e31f33267792b305ab8688a9de69f2f29f3301c90b22e6ef64bd5231ea7432a6accde025dc4ce9e55f468122e16b4f99e3cc1aa4a790397843ad66f539695f157388cb2c85bc06eb7b22e57e678f2164def2afd4d9255c48c0c6d046b1cabae523531033e8919b88510ed1a7aa676d3)
(k 0x5649dbdcbe887a693b65b4c4894f7e9312f285698854746fbf4688bbdf50a08527a9c2b8d553de556354a7a84a9ae586d3ac953326d3a693b13b7eb24c317d5789163b4d9723156324738b9282216a6e720aaf4f89f1cd56c720248ea6c37c9532a626e6319242842a4d235363b9c4f732cf5b8933c5fa3244f8c9b49dca9ce4d4a0a1de9e272af9dbf5961b485974ac9bf29f8f658c704fa7a142069f05bb8d52f759978aa87bd549f5910a3560b4fa9c8c63905bb89caa59615d35c16a73b0b22767120b775589b9c439ce4af122d5659839797942ea6c9272156c7bb959a992d97c05a735))
(k 0x13313373a7c8c931819190ca4b553a7c0e762a679206cb9786d1124ecf2811b24ee9f5399b4c98898cce0a4ec9dd3e32fd19210ed302cad4bbc65a78f31b5319e5de07499d8cb29f4d97bdc6588cb1d264c4a4977a9c656e1537cc044cc1464ccebe2c4a9c148cbde7737)))))),
(b 91
(k 0x5153112e2bf5d589491636dd29311f623c4c6dabf27ed395ac4d588376931a3858cc656a7ba8ad09761b4c7685161afc5e92b2be972beaf61a9f0a1a62bb3153bb68b291a6aa985948a30d969d56b64c451b4e8ecb1864794741931699313b6224b4caa8e3a3643662f1d10a2bc6e2e516d323a56db331aabbca28cd888aab4c6366ea4a224a48569e15061db115c94528e2be6aa2d24adc454e4fd53146d38ec0c47e1a5b827d6aaf6993728f5b4455505f869470b62d562ed6994716abd5fe1506334c6af442845b4d6916f5b5abb45fd1d4e47c61d144a55f0d6c93f1535ac34b493fa8cee56df)
(b 103
(k 0x2e45ae6252ca4d76763b68b2910d5a9f7512764ae96a285c94b9dca5de2bc57b7ea397262514b9ceca4ddcc6cdc538f34bbb65205f9f56b0d3eea2b126232eee15ea75ab54c991fdb97b9b8b914efb12259d7337428df17e4ed4eaf26225d8ec32a259e8b1718e53bed6b231861be9186a2e76955252bf7d9291974b98d1c5391114f495c88328ac72bc215b6b99d8b91722e54f490af53b7c2a76d48b1e1a2a69107163ad42fe5ac311d4194563b6cac87d0fa810aa99a9a9dda20cc715ebca9df703)
(b 97
(b 131
(k 0x51c538bfa897c5a9515cda6434d32dd8e34ca9c44516a74953869a8d538ec0c30c28ae6624fe2228da64fc8b2d4bc8a9a66aa5f63bbc1236d5f8bf498f32b6223a5a9cb434d2e8e97f5d618afd4c63d0c53d268b2918664c53adc42b1d224acad8ada154e5f6a9460c68330cad8a9cdf0abc97988aaa5f1455f9ed6adf)
(k 0x1311b22fd6a31d1ac311a12e9babd6ad3246a38c318eb52aa5558f59698b528e3554f4916e16b795fb7c2d656d306cddd4ead95b257775ab1e1a2bc42cac56b543ad1e62912e23bc6cabe624d498d54abcada652498ea469dc45473f2b869f434ea218f513a92b9b8adb1cadd5d0a30ca7376d30c62bc26a466ec75a85196d61b1e073b11267cda28b3f0c7778bba39ab573a8c728b47354639aaad8194728a4ed4f692aea3cc50ab91515a85acad06244a3a157220c9192995a157e2d494abc69d1d4e1a77915e2aad391a158efb))
(b 85
(k 0x172bb17634ca2c45de3342f9c48bb65be47606af1b229e461236d32aa34d545779851f735658af182551b2614bbc34d95aa445ac5dbe2d4bbb0c948c348891579519b95b3b16eb93ee06c70f64ec5a9176cabeb6122c71f6d3918d315a75122445722bda6b5172857785f45cc2b4dbe37c516b2b981d548b875196fb18e37d7e916c8c71035f9269117717568d909356a446c88a2aa9c4dd4e8528b035cd1c36830a45de5244757f5d818aad6c3d99730883137cfb1c63986b634d12df2da8e8df619792a6df2a2b763c0d6a214246aa27e7588bbcaa945b596b9bc0d72ed)
(b 73
(k 0xf31be18ea7919aa8523a5cde70310a8d0fb958c3768bb15e31d2351257293a9550d353b1c94bb7065fc5cd5f551a694851abd9629c9b94b86a45bec736e5383de3c9bb1dbeedad91d0d3b9d5437eef2b2ee5de56a726e12691de98553b1e461bf7328a7ddfc3890a668af6fd54c18df418a2b4ee626e546b6d3538c38ebb60630c29e1a7d17e53bb5aab518e4ec63bee461f6b51235ae0d9a2d47d6aa84579238b8d931df656c95c8d372e63eeab033eb041b5da224aa8b576e0c2be3a45d8e4b5db5b778c729c8baee8e4dc53ad429e1a2166291185bbcec51d4f17919710be912e73b2225cf0a5254e2eec38ebb606ad)
(k 0xa136e9fae45086117723568a1276ad30629ea266cacd4e46b922ed53ad5c5c85cbbc61b56ae85172444519794445cdfd96d3122df08969a9d5e4c43aa46d3131cba9c48b7e5614e6962e712a6949be616469107224e46b96387d0431722224d4eb96aad48b917489425dd82544a8d155324d734714e3cc38abda634c9d90466f9691639452a70d07963ced5a5acfb6098528b1128b491b6698bba28af7dd55730323a1a6912bb29123031165bb555a54ca9953adb4c2a38f31e06711be5ade661a241c58ed55a94514e29ea2d52aa2d62214662ef1495395788c0d72ed))))))⟩⟩⟩⟩,
⟨⟨⟨(b 164
(b 187
(k 0x15315398d447391653e62215877b0a718b81197153be634b2b33311634eb22849cbbc5fc56624cc9ce6e2f3f)
(k 0x4ecaaa4c498778a85b9de77392772113b718e32d73b539494849f999cbced9a09fcabec27d6b2129e4ae625ae42284bbc871ed72a7652ce38eeeac8bbe54bbd6e431527e2a6b3c893962863f27212eae3bbced975113b6589d186cb6357a2cabf4ecd9276d7149a7b4e5653cc0d6c2edae2c5a64ec58b5d97519094f242116a769d4459c51db4bad6e773f29e9dd2dc72914e2dd9e668a9ce56517b3b6589fc5419e6d7dac53b71cf49d8d7297835c6623349fc5c5ecc45ab4eaa4fcb895b59cc42f9310f75b5fb34a785f98b2ca7b4e721ecad95b9fc5dc6ef2421299de5cc525367c28a730ecf2a6cb0ef677d93b19632d275515373b8e7e242bf4b43ce04518ad719719ccec56879c08cd31aad9dedc4858a2d673a712671d9eb733))
(b 166
(k 0x2b6b517edf2765270a196bf1973bad858d3cc79f69a4cd9ad315b668d315b66afea22ec61b7d51a4b8c588b30ef5d619c653d9a2bab541db22d3c5303476b85a458a5d6ad7276e31f62dd6a614c0d7586bf6f92d162d71861dda112f715f8b8afc71ced9656c56e9e4d12da79a4e3a894f06358d6d5f6d057e4dae256b3574d75fde40dcd79d8cbb889dee55e2ba646722ced38f322d75fe15a6544ad92db88b5ad6a2d309118fbbad562364aeb7d8666afe932915b658bfa485cad4ad95ba8b2da62d438e14d94adbf152a2fd29e34c5f858e5da7ab173814ec9db16a230acb18165d468e4549d88d4eea2d3818bb162575aebf15e5769257676d316247c84d4458afdae9db2e5331)
(b 161
(k 0x1b2af2ca5ae2a9dce4aa84559b979c8bd17ae307e8c58aa0f0a5adb339b2b7c6c84ff2ed9988aecc6e213f57b66aa2e45258b1f19b454fdc630f4929e59e7f7927f5b9cbbc6f9593f4aea9e2a41cccc559630dde56c575961d7bf6b2d6c561e722e465ddecd23e4567ec571cf47998177997a099718b3d7e96713bcbd6e7333021658fd5741174f39c38cb8387ed36663f44e5de5de939b1151cd6e7f47)
(b 158
(k 0x2fcbd1296f88b58b8c77ae2aa8b17195330a54ecf2956e725246fb8c2c57e54cb4dae064a66632cbfafeb739a7b4caa8a79e9a62bc9fd649fc55de186cb0d357dc6521fc618c38a903bb894b4eb6a6d7440eef4b1865b5733f718b3c1c2e6da37e9f03172196b5c2ccc678a753da75b9ccec17f035388b27ecb3368229c5fb8c4fe76cb9cb9c538d9778cb1975b1a65f5836cbbd5e1a634e9729276cb0bfae94b1975d57bbee22ccb48afbeb4c59b2d5b29e5a54e4553b65c0c658cb77cf67331)
(b 160
(k 0xf11495adfcc2d54ad8af9f955a5d1cad95bafce49c8ef37eaa2bca8b7c62862b8e5227ed36fa0f0a4dc9cb7c9cbc46f98594a0749539031c7291c7371a7555c9531e265daf69d749fa6e4fd8b51958cd14eaf0ee26c71a9d962759b5d1bf2d9ecec6c8df9b8af19a37ee32917303a486fad6aa15e245c6c39ed145794728f495f8a76789d668a8ac4b915e4e45a70a576db2995bc45cd559626c38d3958a9caea725751f28f535c857ea38506d58d754ecb13629e52cd9ebec538a79c8a7557061b2af32eb629cae8a79cb2c5798515ea79cb4e063642fdb2af16917f5d538c5106af2eaa76c89fac462d75a652c53d75972b949295c465d546798765ce67a2ec5fa9c5794e27229e96775fb645f94627e962fe72cb2e222d5252d7ed335e8f31)
(k 0x13d182df1bed730c9eb9c6f81b596b19eb8c58865cace35f9711bee3a282d6db2b1973d19b497dca4506aa4f42f5bf4f61bbc5394f2b22c69ee32ba2056a2d51230eb1a2cae52d332e29eb667458dc6521a6b115f29c09ab5c4d3b16922446b9e703bcbdfd716cabc4e8d962af5df31)))))),
(b 173
(k 0x3e49d10e3fe02b5202c5252bf0f7e1aa65ae0634c54e2b01b3862e9ebe59487b0cf7aba94539237a830e9246602d3186c79094d13a30d0f491656992961c8c698a50faa161afe1f4f18a14ecf1e69213618a8361b4c61bc62a30e0219f150abb55e30f5fbb45f871819ee1c461b1c40a9c618753e8f2bf4e90317e3dc8cc3da6715a92943c30e430313b231ab87bdd8264c4bece8184f23287c3901aba058b3b2a61f4f26092343c2bbdc63a4c61b55424bc90dac69c3d12c9)
(b 193
(k 0x33c5787d558815a832a0586d3132438ab648718c93ebe562a70e34c8e3a790f7b8cf1c68329cfa33dda80afc3c8f7206767691a2b70f193370c98797f9b9217b8d478bb562c7043b4ec22be024bc40d84f725f01cf88092481529051ab212433318f2f0c7169c634deb230f1a49630fa78311a62f2ae30c633309ae7cb323059adcdcad853be5872f648f71c73722b332ae17ef1a7c3ddaa1)
(b 73
(k 0x8191980c84abc5471921bf81d2fea51a67d22b17306edab9171a77f0a78abb6be3c44d5a64d62e45d86871e6ce135aba1cd3ac69f330fa1b58a6bce98a799bb41675ec5af882b4cf735ec5ab9294cc61c0cb11a6f7a78cf26c53e322072161b4c8c8ed58b1c6995f818a7abb171e414d3a7443861a1f4f3340c3fc61ca50ec53decf3b0d39a9319998f4cc7f933c1e7c9a8d399ddcfa4e4b0cd62e29729a78ff1a66396162ddc84d3ca8dfc26da66392962e3c538ff252c5438d365d9e772319648de2638f91daf11e2c79490118ee92ca3a60240d879929e0b34fb294980ca5a63c452b4def2f232202c519eb114227602c33e8f52f7211e3158b8ff22b7759c30e2a29f47830c3908c38adedda4bc91bfe7737)
(b 63
(k 0xed2cf172c21d6be282ed2ee34e2e2117e2944cb2443c33decf332fe57e062fc659c471a641e8b27bb047fb16cf3b0bf3e9a61627d949292661f71f3b31f0fe1884d6d1713a5b9630f2c8d317e2fda70f7bd3c7198e2fc5fc04c7948cb7b8f70ab41d9430593550858ac05a72f14e1f4f213226583879d899a259213a5117e9922ab1202ffd18ad97e22d82c924231d9214ee33eac6f737)
(b 203
(k 0x48c948d31a72987d3cc28c50cae969cbc8a8c38790f4bc38ddda643e53331333b29248ca0c5eae3b474c5c2662f779983ea66763d2ee4d62e284508cb0385aa84649e443830c994a6464bfe661d259732d32932997843ad43ea6677c30d3c18b9d3e962830f8b8c1cd529919612d4a79498bc64628796991763ba44c8a744dde6617e7d9de9c34e4626ad387860b4e76f72ee313a957c42dde2a202c9978c7a08991d29d9d8b57fcdc3fe023050e64841582e70e2ab0857fb0da624c69c3c44b8c80bfd7e2258e1848b93376a6e89629148a99b26a4a6b77726aff9195b10a4cddcff9b8f706aa9c737b202156ee3a59276d6e5e67c73ddcbd949a5bb44b5a717061cd6461a7351a7295fd3e1e2fc61b1c8d061c3d7e5a9c45a90f5fa648a93ac13167659)
(k 0xed0d30d350f4e6a4d6523f6e62d461a7450a1c94ac6974f2425061e43e9621efdabc5c5895b7698a11787d84cfd6eae8190117eb106163860b0da69d19238d4e5fa669f3b33e4d62e3a4cfc3e9e264869398bc3e96162a713a41532bf2fec51c67fb054b9dc8c90a1e2dca8ceca6df5a629ad33c5ee5b46ae9f772da616ef0f2d34b0d56191580d6e532f10a10ad35a8a21c5823dc97b4cc13c83129e405dac1448751da89112c519e22d8a4057e7d588ed16e155425a83ebe5634f135cd96116b4b1fb4f87c5c43e6a3fc989a78bc3c4066b77ad9652527da59292621a7719a8c394c3e9f2321e14491e6c61c3f3248ca7c3dfa2035b30a58d3e532f192486ee6165e314a23b43c87d189db772432f58cdcb37b))))))⟩,
⟨(b 85
(b 147
(k 0x41dbc5dc142b4d656cfe5d5352995d6fafc3f96f24a8312258492a0d52e56f9257cb0c2ed523e60a30d7e6fb2c2f72215b9bbb8bdaf856ddc5157b5fcb88528abd34eadd795191905435259b9610ff151c256d46aa2c27f2c2e10a93f8a92c89d4f97629e8d48ac41fd3e1fd764dc117025bc9bc348af4ab9452f9454890e21d36adb484e9fc2c458a74fe8328a2c53a9138427492db4fead6184aa6c5d88d48b945d9093f8be1fc92aeca2c15225958621cbb4dab6b6c7)
(b 112
(k 0xc1964a913eb924648d7a1725d51d3b3705d588a911ab1ab89d11ab1a387118e9d183e3d1d7a651be37e0e2ee3a28e872c6d237c5daa46fb26b69517223c51afcce29a37e6e9d24a30eba05d6cadccd476993917f3520b255da945858606591aa58ee1)
(k 0xa566ae456d8e99be49bc94a394718ee17c8d30e1ad937668aecdd86f928e0ff8563c24618c39bc96522fc295939f28e3349ab1c67d8f459bbe463883b2c960a9d18e30d0a105aeb1e6e22d2a19451847d95924dcaba1442a558f057396f1a7472a357848d326ec71a62aec79ac1469cce4ab10a1b4dae15b1d0cad312ac72b73348e2e34c56e7361353510d3a3d26125bc5fda47096fa3905a98b4c173241693451c3394cdf20e1adb4c84961b4b1d332b70592aecbb8c70bd1a6afb087f63d766e75e8e524bbb229f15d94a92af1959c8bbab87f162970beafaed842bd92638c75dd46122ec66a7cb7e3c8ae15498b95d2b641e9eed163771da5d8cd2d2b1b0d5c16d622bb934e8a53275dadcde4adf)))
(b 97
(k 0xdf1f2953b4575973724a4960a19597571a634d964959f031da2fdae5158a1fa7365842afc5693742891122e74a8e776b1c52b2c638ad48b16b68b1be3b4aed1d57b08c713adf2523f68e652521ddbe85252c57c96110a5158b2330b337393713748d6ca795b0bd4ee4e6ebbca4586af33928f313a56eae2368e65658d324adf1e63cc64eb7372bb4f28ca43e627472be6168e56e9f33528ad11e35d236135e0ec20e1ad72bb25b0b4c245a6f91963ce5227492d94cb25243819f268b4e9fec2c781b0c8187a40ede254c79b8cb18f030cb6f0df9b8c781e4c32edf7f2e87cb24818fd1aa56ae0daa513b370cf4ad5c415ae4dd8f03728528d7122c781d7c206c7b5d1c7e88da9d5caf953cb9ab207b3b5cdd0a55c8ea9493a0acf05166efd829450baed81b1d5afb)
(b 103
(k 0xdf26f2306ba1dbf031ae2ed8a3f5968b19291876c75762fc830fe911f2bb17f296292915d94d8517091478b0a1d5ef926e27653256f8fd0714e89d18efd2acdc5fa94c5658830b3613e49596b2c2f341822a450adf0a3348ad13a2b4ff6148b1e06c307cd1d7660ca5658b7a44b0dac4e97e8520a5bd8ead81bec6153a48c7cc1463b7c2ab2e6e28a852b58acd)
(k 0xab196c71a61a703207256f95b65b0c3e8a363942e111622dae2ec3580ca44ff03638c711d69aed86ad13ab911d708bba2883a6c5791d569454d9e427cb76387af027f56a46b6244919747390948a1c7084194c1d86c516e2b60a1fc5bb7d0a275c2106ab156ad62b3456d9658cc2ab606206ad32c5857630abba2b145d8b76b8bb649962b44315a9b2c34362d6d162e449cde28aada3a66bb13a3849db087f15d3fd85a67cc0c698a9a1b1449cce2b6e5699c2cb0e210aa941976494ad94522df6184ec0cb096141481aedcad720acf3245d95b32481afc3f81b48b0dcadf26e37c71475ca3e5c2cb7d8711473717226eb93fc14708c3c98e1b58af7289d38b2c3887107157a0c51a7c91cb81fe4b5b9bb7cb591d56b159aa5)))),
⟨(b 154
(k 0x16113ba683cb25d34941c8b949a388d1929f18ab19dcfc9f9632a72f7695116a51eee9fccd252da2ce8b2d4c2b0e93292922dec93167f1d9d8eb2933318b1d8b93f064ca67eed092b26c20c7291e2ed1339f933b3b2451e6694b0e933b27e59e931753c544f95e56437d444da7c4cabe923160e252c12e46088eb067eed293178a8b919e305ee29d3f94bb413f3b8cc864ab729e31af116754f1aa72de762c453d0c53d4e5e32454e5ef13a4a3921a99eec324a49dee455d6a70af23af760ade930d2328b849e8f2128e3154f1ee27ec347908f193cec868158f74793ec390cbcb9c5e9243c526334f1774a8c362961a3cec5a862a7cc35dc5e7ef9)
(b 130
(k 0x33c44444eea5232c514a244ee2969219e524aca4c5d8a27f2f293031062b2c325f3f3b820f4ac394a944189b2b84ff0e9ca0cee11db994b055e14b3f2e440d870107141a0228f2b0ea13d4b4961cec9792f9f93b14b2fa4a0f1753c549491522b455c9198b8a4b1457ad457ba6430518630c978b92670114f3b52933202a760d2480cae2a18b3913f0ce27e72c329e5f498bbf422e021173b8289122f193544db056e2cc50a2ec15397f1d25e47692282c195937948a514a295832b8a90316a295d2619e32f4448a9032d70a206c328f1578cad5e4ec628af5ad256f0d)
(b 145
(k 0x11314ec14844a712b716e4ccc4cdd82314c4d9d4b152424a57e59c41b062a4a4b3c3c60c55fac335e5863243e524a63a2764766767a792989852c765e464b7c75669f0565932f7e8af8e8fd12f7ed053e5dca6abc53d92bf948529cc5f929898bf9bc3453e5a524b8d142fd4b4f1625250f5997bf5862954b1db5f0f6186a760cde2b1122a59e3a30427d923262b695390f14a2eac176c55e221e2962b678c93729ea523259e1efd13760c54b38a5628c19bc35872b21e203113d92f13e87ca4c71110f30f52b0dfa13ec9253598294b192b3899abc949d5da3b4a2ed66ec12565161e5dc30d3f2974882dd559313672c2326ce9f99a962b3f)
(b 127
(b 160
(k 0x4fa9499a064a67a2533d97a6f0116e27d7214ea5648a761d1431462d8462e521c5236752cec314f62dcb514e9f5d92fa2a6f1714e4844f8915bb149bb265e5144768ac50a8e4d7b97cde2e4bc99d9c212769114f8925eb52964fe3a226699984e78f6b30eb3cee5e9f0b5b0e0223a566678b266f79dd1d4a4849f81d246188eb162f0704fb15fa45c978b3cce2ec953c44948c39b8c930dfa404af4f839a74ce9619f955979599bb254e3156f25)
(k 0x49453dfa9f24ab721a4b5fa3f64ac30fd3263a49511222495f23163a9fa087b27644c47d0441abc9fa493792be4a28a7a79398093987bf5864f53f43462c75255bcbc9299e3f4578915b98f3b5c87e9674f91d5bb160225482a949f92f5a905b3a6e4dcda20a8f52a7cbb9ed924961a3f427e0211e23dfb19a491992be5872920a2ccc317651d5e4dc2c50e6f6493713727a3c51ca511f3741abd86f920a2fb5962ade9230c5896143586af18a08ac79b8f73dade4b21))
(k 0x14d1662969f1158459e562d4c2bb64a244479226925a7915e4ed227129e8552ca4dc967608835289327703297290779c8772da957e11f2b524a4d6488d142a4f6ed28a2cea588c5d4f1510651e929292f0b33d8412ce7152cad2518a1ee4b295f8a0cacb08a5a48a595e4d5f0d25e4b65659e92526b24a4b3db5610a5b3d26762572f14b250bf95ca69e2fccba94a48855390f673162efd13bb092129f6713b90d1e9259cb3c0c59d24166064ee928714ac99593b16353276fd1873cca64af9))))),
(b 115
(k 0x3d426abc5388aa8d0ac5092a12aea91520eabb1373aaa4518855788553b14d37710a27c908a3243013da72d35788aabcbb84f7ac85761a434a158a41c57d54b9c84579159c97390ecd3a23ad3202c313eaf202618e7242d357ecd427d0a31570169885598af2e7215d851b0c2ada6af1464755e650af109873c882850f259879579f542164418c3698932c9e4b88a1ef9e32c9a4289b31a661cf3531682134a1552484638598e8d315f5390c0490a8d3b4f0af3a84b946d3428a314ee704f45946c31ea28da6b32dca293924301455a6af31d4253c2bf93e5ad6412d7074e841cca27d0ad310141da6af1ea83aed3317)
(b 107
(k 0x65c8e987b5c549092154d5cc38a1abc8cb58a7202af4086252c2bd868115f6b4287924633e2a850ea16f6b42d545b8cb54c844d95e09f6fa1602bd34ddc9c92126a263e47bb2cbba7cd22ac478169a492af408af1464a55ec30ba5ac429f429f49f8a2dcf961341d6afcbcd9cb09a5e889f1f977340957079b3c8cd24c4cb81a51f57e3885bb85772f55cfc54698bd7ac448a84b80c76d6912624fe2a2dc8acc420f6fb8bd469c370a4b4434f3492ab231a70719e1033faac554e2dc2bd6ed30ab698b775bd4698d32e8d3aec54ad88b2e97a0245bcba6942869e9d0248a7e0229d0d1223aede25e225566ef532e7a5745b85d4fd244fcb432da7158ec5c90839b58930a8b71f37b34841abc53a4c1446969adcb78d3093831088319f392d75534a7d0a1ec539944197453a4c41aac698df328a742a7d42c9)
(b 75
(k 0x3d456d3eaf11354b0cdb953104a2c8cb59237ac1f669110d948d9e14c1e1d339197383d3c474f226af9a28bd1ea29e2ac32ddd627c9a84c93d3eb71496a8a79cb0da71705a386590422d4f8b354c6397b619a52255456da6af4c8b713edf22e27dbe45d86f922af53c57ac917bd98d3208af3e89f0f969b0c619230234f69adcd21f4918c91d62bda6b3c8ef6b59a453d8681489351157ba521f43aa7c4894f1569abc2f94528b23aa9159091789add322bc1459227c35abcd39711380a1a5edea4ce2f670df8697b7c849c45eb4f5eddccf9532a79fcb9732e665ea79f328d2446ee34c22ad34fabc28921a9b0cfa30c8690d186d390d4ca4d146990161ca4598d386c469f03)
(b 147
(k 0x1212dc4d58e5c9256195990927485ea44443522d5186a11872169cb453e4a2dc57dbc57b4d298e9558883e8f5a7d4c61b4e4301222152566e69126257586d390a8c348990ba4472e9bdac4472f73489010df26692af292bb3e9491be7d091328b9a7cfad3157bd8df06b89b5cdd7315)
(k 0x56c89985bdeccb5c5c6a8915b89765ae490915d99212a713488bb1969712e7721a9306965c84659234fb55727d2424b58e292b96a917898a72ecb5ae62a9d1ea29ca4bd4a4d3c3d58665ae4f26cc96a2b6b25b5348af4485f22a713263211a6226d35b8a10cebd48513619e6925bca9f6c5cf1c90a974f183a4c5e5a5ac50dec8ba44bd993b5899a5ae62a1e45b8bd9a42a910a79c8f963a847a8a712ec73caf5926508ed7453c46d639daf354fa9182a706696bc188d35d922264579a5527dbb86917617d5e2ecc1abe469964857c548890d454c9c8f6691098c56aa5ee42306795eddc9692d14f4927b15c9915b583cd24a4c8ef7170725ef6e6a8a734829f07394c95327a3d58e795eb266e75)))))⟩⟩⟩,
⟨⟨(b 112
(b 164
(k 0xb92949c88b0f21e75e30eee49b58bba9de6c50c3389334c9e76713229c2aa662e0f345cc45a74e99528458a445bcc4ea657220f691153adbc22e9b4b61d1c9885f925f652d86b5)
(b 166
(k 0x167311510b351e66626912e544779889717233434a94ef5d82da45c8fb177a892b4c6ba691f6b1b596125731a385984bdaebabf2badf61ca483852a8ec2534cd2bac36f8a68cd4ed760ae317253c4de15be33440d4abfb08b913abf2ce6339)
(k 0xa925c8b1c698a943b8a3539312d777348a7589c6af103268b1a7bec14ebfc68bf17f8d206e3ae90399b0c3a93715eb5b796f62a8e27482959b68bf116f139ae44e871c44a38a771cf6bac30ea71ebe576964e62252dbe36e0aaf9493d14f4736e40ea64a66b4b2064a6ee29c5cc16df5d2de5b68f3998c54c593d2d85651633598a74e89520edb12b599394acc44a60e50662a75794714b2913298879ca4773d1314ea9c69d8a4a6072b61c4c4f68e8196a16a4dc5454eb5c99c46f895599031554e993955e534719df3d206206e3c98998989be4e97292ba2fdde1c6b253cc586297375fc7e89d2de49819c48292a2bca5a7606995cc8cae93d9a96114e1c5e333133239c9592b333312acd2d5d20652e8f690a38189916785a3ce66317)))
(b 120
(k 0x13316bb78b3888a714b9e9ee2ac514f472ce2167a10b674b8a3967aca15672331a5af1e29c5fcc62a52456961acca4b1cc49894953c56470322639f59918df1c6bf8a8a714f111325bcb61c56a4546fd6523231bf1313931849031114789141b145f8715aa9cf63c4889038aafc2065be97119489991a9d2e5ac81c4c29eb251c41d66532359abc479be48c9185d8eb169623c26646bf22adf1c711818ef0eb034b92d0389fddf132622fcaecc6532310a4e98b1d59b0c9b8b38284bcdc1ad2e247673da154e48c84d1c918b37ecdd3a1742e82942d2c4288591acc42c258a29c16f1b6b14e4149bafca794c544f98620c94afca4a9e2a2b4a7acc8e06b918a5ac5cedc96dde7a15ac5919a79985dcc453c768e515331772bb6f9ecc60717)
(b 114
(k 0x48c91aa33d444818c312ef15791114991cf5c7151f61fd865b93312f235fc74a48fa4859b05)
(b 118
(k 0x131147ba84bc5607210b782894a5e0622abb45d4e28eb323aa777a9440d2240dde1318ad2c8aa8d4eb91de516522ce0a44459bbc829035f94553c54818975f8ef598a2c554f775a83bce4a9cf67114e2b32377ace62af2222c6422c5fa2fc20e42516530329e2afb)
(k 0x11d22ea71061227745c94a94b89eec245e9219347c5442c8e7a14bb8ca62245ca5a963ac311352894a0c1de52af1475292d81a9e2a51d170a5afe52a522b03719611672914a29e07151030b58ae467b237792b247177e8799298a9292c494c55237193d45442c8ddec362b7c30dca4cc77ae43bbec94c545f96127a7b23ab3618b30fd4ba9df72324717429091235fbed6a4442743d957272316652e2a4f442a5c98ace46c3253219b8a73ec5dc53cf62a7dd2c488852fdf627586b342471c5d8a245b726e476ce852d44d252d3852e52c34866e2c6c3b3a748eabe29f4eb3ccc8e89156b154acd))))),
(b 144
(k 0x91ad4adabcb4ae44b8b95885f6ab0cac8bd658772dd62fb17628d9651c21463ad646b116a2d546cbbcb4cad8bcabd6a5645eb2c65ac5f632c5dd6cac8b7588875d8a365bec656d25e6b2b559899246b50a56c8990caa35ab2c5c8853e8a35aac5a7550a3d56a251c2c6ae99ad92d2ef57a6859cb46aa7ca8dac5952759454556ee55676b15a94729a2968eb1172d51a6bb61c749b97bab8a3cacb9a88b32d2c31722f57e6189bd756775949850b5abc8c5e494dd5663eeaa2b57f475d9350b546ae458afc58acdab31)
(b 176
(k 0xbf0ca4dd0a4ad6ad30d33f8978f969474b4852d7586bfc29512ba5449bd75221fd7abfba97b3645bae64f29026d5da641e8e1a75194aec5a91d5b8c30c358ca57ed514a14743d45769b85cc9e5216b518f9912a25469e531762d55eb314a2b74f5a87d589516ca8da6cb)
(b 160
(k 0x16f7923ecb093969352db53bc9572d2a8d4d1fa4891a4e8abf292526ae614adb1e5a2e32d02477f855b9515fda6a65542f797b6d463e614c2afe8adf2ba6d6a31d1515a95d2bb8d28b518192324657ddca3d6d76644aa91da8a8d9630c25a83ad903a2977a8ad4b998541b35bed3)
(b 164
(k 0xbb16acb2ca65451ac6a22bc6688d5a8b558a8d979928e2fd5a21b8123c13afeca574a6afd2623caf132bf5d903326cd31f4d2075ba8866b4c2cda6b565d4c5a9652d22c70269a7c61abc61ae2bf9695328f8117e8f2e2af1473ab2eba2b3932b37749ea329)
(b 156
(k 0x1292523303f418b55b9518f841d766e1cca694da8dd4baa4ca6b0ab394ac44a702596a29f3024a5965a44fe56a23272d26e94afccbbcb1ca884fad5aa6049ab0b531274581d24c894532351579510b758d4cabcdca8951b4a8e59587295f96918f3765c9c12fd52f951b89452d72913732753968b18f9772bbb319b59a2e448fd455e0674bad4c8cdcc8c7d964dcad80e506857d8adabc418914b8e4528592a7b348add6ab116aa284d949919b98152b0d7edf1854f8b530a9f528c8aa2b5468bf17f796192310b5b2e34d0fe28f222eb6da8ad49187f5fb0d6225c5a95b58d44234adac722af12e20d3264586bf6f8af29a25d69c2a8c2a2b54689958b7c668b4b1d6ac2cd596d3)
(k 0xc316256f1e516b32d5a42ce5a478b516996a930316adf4f92d146b10b59687d58b7d5f9110625769baa9205f5ad3dbf510df528ed1db5b10b4d106ae85c8b9d9a152220cdafb073429793386fe452e0d6df0669712e7312e931596d373652ea93247273f94d0eedf75d6eb5588830d359e1448d6adf4f8fb122173272eedf7de068e2942f4fe9731e910be29e992694f52ad4d51be53cfe22c639ffc253d5e998b5a287f1beb526ed5b4e445e9775a851d0a9116eb5588b96a94728f2781e0586bf2ca2ecb4a8da617e5752ea529e6463eae94f17f6da887312ea5b4ad5be2c4a8da64ecb))))))⟩,
⟨(b 110
(k 0x43c8b88521e9510f648b512a8f58a4442e3242dd2ada98ff233351792cb558cd052f9badc978b127a8f93823d964a44c88c9449d930f3b92118a790e94990f4fa545ab249384fa3cceb12fe7249c92937b090993ba50b222485d281da49f857242935a90f858ad0e73709190cbc15d6a26e915895b2715e445624255b2574de50e2c49dc945055a62c5c5ac3d6e18741147692eec5263132263161f2b2825a65e42663170de21eca4ec59d058622e132717dbcaaa5964e1930f4990f2ef4161a132553bd49592b59995182695623359632504a2cc424d4f2b1655391343c9dea3a4399419395d5abd4b08599666e58460cdd6a4fda41bdd35915a574aed666e3788368859da4b0cdd2624c8cda53e9790c145693b1bd5e21e822b6125049d8c535b47a0ab56f1d)
(b 113
(k 0x47488bd4958afc4488a4c569a31d57857c4459a2293256c31159e867a28c956aadea2844566eab5fb1427f0a27e622fe4e4847ad050b17e4ad3e5c6232f868938e88e84fcc4a993da2d249fc744c949bbc46664f4498aca4ee3119789927c939babc509564fafe2b031861873b17224e732f539252c68511e59ce4a113764c85ea8a89e89f13737a4c5c213494d97d80c54849458ac755ee94644ac7e29cea4adea4ac9b967acc648ca9b25137929eb27558ab16a4a9191671d4989555a9c8ba329f2fdd6146d113b688b54bacc8eafc8bbd45266e43656326322564eab2762cc9c8b353cce2e2ac5cace3229c81c36569fa09333d49f1560ea1d53e1d5321d55733a28ccd1526af26e5592b4fafe2a28c51cac8693b2452e4f93b1694fcad665655f5712a0eb493b8712bc27e56b34bcde4305)
(b 115
(k 0x504a093b90a7c4fc450f4749d92b5589728a6966265e32536569fa0953106af266436569d8939ba7e4222e8ed045aa63210c21956a45c4a8b5408b543c754f3b75c14416264c41fe92e92765266e5a68b0590882c4c4ae921f4b582c853e4c4a0829f2b5597ba4989ff0588bd43a9663a49891674c5445c755e4c51125f1d0952322563b3b75c154e4544155e5992553cdc5792b20f2f53c45ea3d480c556ec5)
(k 0x9311eab2564de424ac95c461eb31629f2ae4e66e475662249bac55a50444ab58ab715a8e90f18b393fd2b868599ff2f0a5222c587cadeaa71262d45a94153cdc1e54ead5587726e9727caba6e7f919a0a9d7256427e9b3b11195c3c539117a89ba9c9bc5c53cad3f412de516ae69d77126e99bc8567051fe29452a261e2ac619dc529872b6293116b1508326e758aa643a92ba68b3a092b8aa7c3e8a6cdcea49d4eab82afc43d862fd6e11e3157eeb8e931083a696eb90991fe7d15e4de27315887d62afe2a21c58a4498a7c26f1558afc8a88358ae48b8938a93190b15eacf)))),
⟨(b 112
(k 0x12f167471635b9d4538a9adceaa9115b088ad848a8b1c76ba95d1ceac122a1d4cac90892f2b3ac92f2b2f5939531536c9ec9f256122bf75d1c2cd559f927a9d666258450eab252766b448cae8e35b3faccc6320ef535ac98a7e4225f2724e2468f2b86881193672632308a75c22f1ecf3313329b6f40cec4861a48e765450d4ee8f2b8e92b13ba387d99e1439a7755133ac8aaa5e62257319dc662ab5)
(b 122
(k 0x4bc8ea144bc6522a453e8c4c54b19a79dd1ceac110a132594b9762b31d59982c9)
(b 127
(k 0x2042dcca215cf471225de2a52d022cc2ac96a7371665d96e24aa714244d5cbb3a92f08398acca79679d91d9297717791a465eb742aa40fa976194fa98692c859d3d130d33724a235673b54b444089fa9c4bd467111522a899f956ee10f67267232cf3724b3f34898d4c54967a9cdc449fa5de2a05b43d664b3f089b3977549032f48887104429a44752e92a44928acc96462ce998acfc53d4c569ce59c9b919b39c426ab5221d43a934a39c54ea99dad4ab91d16b2524b19b39571326881d5ad9e662446d059bb96b530ca1ceb72cd0a1156b679183a9fa1d62a4543ad664ab59f811522246ee8515922ad65ec9)
(b 102
(k 0x8acdc8ebb41f54664b44979678e9671025dd12d98aad49b8b7b05a24d49aacc8e88998cbd6a3448a9122aca73483a94d22b56cc8cb3807a7d51b05a24c4b3a5c9aace4567ed95ac6434414e695ab66628995126a54db3318c965122d916b2f1a210ebf1bd6b678e9772deb3a5c5def6c10915ab662b47)
(k 0x15b28f3516353e6b6728e24ad128fa3408a3b04b296522ad6cf332ce5168e2d5da3b48eb469f2b06cd8e8e515315644ce2b775acfc2054225e8d12f57c746cc559244c4bc549bc955a0d992d4c75931a3892d9eb297c74449454093f3a945a9892c0557155a8c318e61ab49786c9a4ea1a43492f4fd9d0ac922a9295398898acd9222432acd52d12922b3332a32f8e95525e4be8f2b28e5deb33f2eeac8aa9a5b255e5f53989592aa20e8ad98a840cec4be622ce762ceee85262d90b331897ddcbbcfe035992ad64630ca382d5b986ad2760daad76842aaecec90d2262b324b2b509314ac2ce473b54b44b397733e1a5b35336359989590abb3a5e2a2b3330919d8bbcceb3232765f6b33f92ad632a7))))),
(b 103
(k 0x97b150325e52e8e2ee468717632dca5142eeaa2468b0332d8e40d7e1cc5dc9c5dc2439440a16974553bec6b82ad2e75828a39cc24d14915d89118e977788722b9f23f6f6292519e974253aed083053059d8a724ed5559ae848c52b30532d9e22a9720a1edaaab35e8ab90a76b99e3145da9d5d248cf2d8b91064ed9ec5106bf488d76aabc2864e444818d4948c593a5d061fb23478b924687395f24a44f676c528b0313bc993b4e92954b2c508774bbbd8e354bca7494c0c97bbd7ec3)
(k 0x30c810bb638ed618bb7d9d4349270ab93a541a57ea7739450d24eafd86d52520f79f97849e8aa722295189a2895bbd24a8afc979fb2373852e529eddc94a7b4114b9494b17f7bf389ea448dcf94b42cbdda2af41494a2c8c8a923a28fd246ae0a77e9459ea47573acbe2e4942494b978872a34127b2f48d14578afa2a7c23aaf4d9ce61c44bb8870f32f46aee76c510a1854e55c29c3daae8a856a88727d3a18c4da7ca2a1d8a4dc93c153d1fa58e6f2311f9e9259492997bb45d91565bec51e825465f1725e49e8e829159e862cbe520a7a9a15572f6276972f91d14ea1ab2720a872ee515aa61d2458d8a2a61dc6a9b65f3da2c549787b94b5c514a2d458aa3cec939297d842d4e7669c69ea685306a9d5c67ea655e961d6f72fa2c8d1ab9))⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker1 : (((((ClosedState 279 (0x10000860012200000000000000000000000000000000, 0x40000000000000000000000001000010008c8100000000000000000000000000000000) ∧
ClosedState 279 (0x6000a204000000000000000000000000000000, 0x40000000000000000000000000000000008c0100010000000000000000000000000000)) ∧
(ClosedState 279 (0x260008200000000000000000000000000000000, 0x40000000000000000000000000000000008c2180420080000000000000000000000000) ∧
(ClosedState 279 (0x80060800200000000000000000000000000000000, 0x40000000000000000000000000000004024c2592500000000000000000000000000000) ∧
ClosedState 279 (0x2000000060800210000000000000000000000000000000, 0x40000000000000000000000000804800024c2582000000000000000000000000000000)))) ∧
((ClosedState 279 (0x6000a200010000000000000000000000000000, 0x40000000000000000000000000000000018c0500000000000000000000000000000000) ∧
ClosedState 279 (0x60018200400000000000000000000000000000, 0x40000000000000000000000000000000008c2100100000000000000000000000000000)) ∧
(ClosedState 279 (0x600082000a0000000000000000000000000000, 0x40000000000000000000000000000000008c2180400000000000000000000000000000) ∧
(ClosedState 279 (0x80000060800600000000000000000000000000000000, 0x40000000000000000000000000000800024c2182000000080000000000000000000000) ∧
ClosedState 279 (0x1860002200000000000000000000000000000000, 0x40000000000000000000000001000000008c8100000000000000000000000000000000))))) ∧
(((ClosedState 279 (0x60008200000000000000000000000000000000, 0x40000000000000000000000000210042008c2100420084000000000000000000000000) ∧
ClosedState 279 (0x80060800600000000000000000000000000000000, 0x40000000000000000000000000000000024c2182100000000000000000000000000000)) ∧
(ClosedState 279 (0x80000000060800600000000000000000000000000000000, 0x40000000000000000000000020800800024c2182000000000000000000000000000000) ∧
(ClosedState 279 (0x80060800210000000000000000000000000000000, 0x40000000000000000000000000000000026c2583020000000000000000000000000000) ∧
ClosedState 279 (0x1000060008200000000200000000000000000000000, 0x40000000000000000000000000000042008c2100420084000800000000000000000000)))) ∧
((ClosedState 279 (0x60008200020000000000000000000000000000, 0x40000000000000000000000000000000008c2180480000000000000000000000000000) ∧
ClosedState 279 (0x60008200500000000000000000000000000000, 0x40000000000000000000000000000020028c2180000000000000000000000000000000)) ∧
(ClosedState 279 (0x60008200000004000000000000000000000000, 0x40000000000000000000000080210042008c2100420080000000000000000000000000) ∧
(ClosedState 279 (0x60008280020000000000000000000000000000, 0x40000000000000000000000020800000008c2100400000000000000000000000000000) ∧
ClosedState 279 (0x80060800200400000000000000000000000000000, 0x40000000000000000000000000100004024c2592000000000000000000000000000000)))))) ∧
((((ClosedState 279 (0x60800200400000000000000000000000000000, 0x40000000000000000000000000804804024c2592000000000000000000000000000000) ∧
ClosedState 279 (0x460800200010000000000000000000000000000, 0x40000000000000000000000000000000024c2592000080000000000000000000000000)) ∧
(ClosedState 279 (0x1000060008200000000000800000000000000000000, 0x40000000000000000000000000000042008c2100420084000000000000000000000000) ∧
(ClosedState 279 (0x80000060800210000002000000000000000000000000, 0x40000000000000000000000000000800024c2582000000000000000000000000000000) ∧
ClosedState 279 (0x80060800600100000000000000000000000000000, 0x40000000000000000000000000000000024c2182000000000000000000000000000000)))) ∧
((ClosedState 279 (0x60008210400000000000000000000000000000, 0x40000000000000000000000000000000008d2100100000000000000000000000000000) ∧
ClosedState 279 (0x20000060008200000004000000000000000000000000, 0x40000000000000000000000000000042008c2100420080000000000000000000000000)) ∧
(ClosedState 279 (0x4060008280000000000000000000000000000000, 0x40000000000000000000000000000002008c2100420080000000000000000000000000) ∧
(ClosedState 279 (0x61008200400000000000000000000000000000, 0x40000000000000000000000000000000008d2110100000000000000000000000000000) ∧
ClosedState 279 (0x6000a200040000000000000000000000000000, 0x40000000000000000000000000000000008c0554410000000000000000000000000000))))) ∧
(((ClosedState 279 (0x1060008200400000000000000000000000000000, 0x40000000000000000000000000000000018d2110110100000000000000000000000000) ∧
ClosedState 279 (0x8000000060008200000004000000000000000000000000, 0x40000000000000000000000000200042008c2100420080000000000000000000000000)) ∧
(ClosedState 279 (0x80060800210020000000000000000000000000000, 0x40000000000000000000000000000000024c2582000000000000000000000000000000) ∧
(ClosedState 279 (0x10080060800200400000000000000000000000000000, 0x40000000000000000000000000000004024c2592000000000000000000000000000000) ∧
ClosedState 279 (0x60008200410000000000000000000000000000, 0x40000000000000000000000000000000018d2110100000000000000000000000000000)))) ∧
((ClosedState 279 (0x80000000060800210000000000000000000000000000000, 0x40000000000000000000000020800800024c2582000000000000000000000000000000) ∧
ClosedState 279 (0x6000a600010000000000000000000000000000, 0x40000000000000000000000000000000008c0100000000000000000000000000000000)) ∧
(ClosedState 279 (0x80060a00210000000000000000000000000000000, 0x40000000000000000000000000000000024c2583020000000000000000000000000000) ∧
(ClosedState 279 (0x6000a600000000000000000000000000000000, 0x40000000000000000000000000000000008c0154410000000000000000000000000000) ∧
ClosedState 279 (0x6100a200010000000000000000000000000000, 0x40000000000000000000000000000000008c0500000000000000000000000000000000))))))) :=
⟨⟨⟨⟨⟨(b 201
(b 153
(k 0x14718e2857e59c4c9f8cf5c8bb68a945c845db58e5f85cb1db624cb90b357a2652480b5c9eb1e8ebb6e86ed1ca768ab45093d598931479e96fa4cfd9e0a1b7afc5f8bb59b2c89d4c7cc6da29d19651da233e02143472b6ad63ba4448bf17f6f2ded1569494f5d23a6b619f3da1a6e2943aae4528c3a0b8c5991b5f8af63b7431f3259b2e7ec5)
(b 90
(k 0x1731329e8d087818dd7895b33d7e44c6bae566a512a18ebba78c72debf16fa4ace2620644e9eb346b44438bf6e88765843b3c43869659767e0af59cfcb7b4459b2d1ac52b6139a7b1c4086f2e8ea0eabf60bbc508b363aec2e8a55fb15ba24eb96b8dd68ab43c50e51d222cb3726fd915a264da0f4ea8b5c9370f38b628a0887b2b1da214778b1452506b367888b1596e91222bd96295861228133c52aa57e35d72214bf0879f904b917ea5628c52e441a9443a4566d905798d8629c59aeca4afda2534190891669fa4a9459a445967e2669e4068eb9678a1718d9122b32fd969d)
(b 180
(k 0x9d2ecb7b2cb796f569d2c709f4e8cf71887e1c318cf4fa75861dcdcab63d0b93193f8b638dd3446893c67a7d76364489854e9dc8d09d68bc5670117628277638b91324fe82cd126d937449e82cb59bbca2878d84b0b0c9e196f113a4048dc9d262bd8e78eb46c95a4ee14ee53c6297471ab462a753e2b44055a1b2914e9dc6cb2d66bf)
(b 198
(k 0x9ea6e3c69ec726ecf34a255c62e44fbc44facd9e6946dd84f161d2417341598a0e2d8eef14e22d8e59b5c346263449be1d452cd5a29db21a31311b68a74276c288b64b624c4599f991269709d67e04da2b44ca74ad84b4eb6522bf)
(b 81
(k 0xb9172cb1761729d678ad2dad961d249b8935d89eacd9633586444889475bc7b8b2826066e8b3273d63bbc5689d1673f6689d6cc049f8cb256cd4e98534f6f31d5a49c61d24a3d6c3bacdb2bf)
(b 207
(k 0x13d1e38518f111654996d6193d59bbc616a24df66286adc3862b0d3aad8d118e2d11a691b2b911add59c04469a26cb5cc6857a7457b3c2e6eab31e8a71b6bb13a36e8ec30c371ab6af13e3762630da249acf4a3bc6ed1e7b4915e44c67a757e0d29d255666e88d34467a7582292bf1662ce926ea65b2196b32222ce7f0113e1a53abf1a22759f49629471496ba3446b14a39493ab644b89545ba43bd964fd9e9d5c96c458ad7c8b93767a2e62219eb9788c7172cf13e615a2bb808419e2d127adb1a2275825cb3e920bb5cab5ae20c4495b5dc049330b4510e508c54fb3cad8951bac580aca970d180867d469219f49a3a757e6d)
(k 0x2bf3d09fcf566314498930cab58eef0ada18c509f67a767f01059cfe06d713a5c893788cf11abb19ac315a4eae4a1b175e29c52b3c71926bb22635d26b34a862a4c5cb5c2ccf2c333d5f4909bb458e2fc18ebb4ad95062fc5fb1ca3b5e4e31c78a7c5c88f5dd24d72b621ebe32e266c8afd2465d1d3abf678c72be452be5b14f5b0e3a3a76020e6172bb41b1c92b3c938c76195332d4159bbc418b35d859e3459bc4b96789e92c89bc4ef61d242957214b03599272cdb2d729e53c45ba463ab45e22cb6344a3ba52109f3bd4ca7b756628ee9ad8cf243474ec04ff81)))))))
(b 191
(b 180
(k 0xcb1f22b45a8f6dac70bb68bc4658cf7c8dd62d8e1f2cf1ba3e59eb31e230e7ac7c0ac44f89fc29661078519e9f197351e215a779eacf026142754632ef35b12a4d4ce614dd56bc6e6bf1860ad6eafd6632c59efd3d63bbc5997b13e1f566b52b57e2b45db74b4ba58e6142cd5abb206c72f656f0a276debf688b11e22a566e917e59cade15669d67941167b52f6c1db59b01)
(b 159
(k 0x3c42cb1c3275fa998233d729518634ab1162bf6796f28d969d2b65246d6d8bf17eb1166ef6e863d7463a8daead146608aed25ae574aeac59ea5176595466b95d0955d9f2598f92a654e82b3d2dbe922e75d0cbc0e14368a74a8a350867d253a56dbd7ed1)
(k 0x2de44b685fd0de207a56a8d67510b3478b3468b356cfc236036f12fda93f78d74ef93f2cade2352a2c49f934878cd4999632d625d0b6b5e8b2f28a166b64f51e5756678a356a28443d6b452e628eb73f2b76f17e78d755a2032528dd39b19e0c758c94a49439289d336ad9fe4cfe15ac70c7ad93b3f5198513a147a756cfede29c88ae461be44a9352daa356b1c568dd51afebae3165638d75a90120349a88c71ae5e57f49a28cf1624fafc979659bb1ebb2130240f5666ccaa8cad8ad599e2b5bd9532f76d1a7a9bc6de52465dec4d70650e0650cb9e16f781137bd903b9edc5ceda5cf0a5ce936fa89692f2ad292527a631f2f2423c65fd3166dd56dec478bf90e0c33abfbdd4ebb47)))
(b 221
(b 187
(k 0x49c489276ed7449e575115b035bcae8d1388939dce4d750e32c4fec2a5ad8cb598a2858b755b9f28b6f15a538d14e89d65c4c62966d9c0afc9f859cfd221b211e87638cf0ad48b1d676d11334c9cf1518d91b2b50b562b744ea457f7311e3153d0936ec9d7e1b2bf24ecb598871c75315db6d04b68b593b2d8eef1ba375b20ddbdab490ba4d9a88af95f6cdee721bb7b28b85b78498c7a9b6459b3c31c9a2cd5a28ca2a7cb362b767f0116ab78b08b993ab6ba5b4a28ad172a7aec9e26202d90b91726993ad67ed7)
(b 183
(k 0x16b272722c25b2eb27d9865ce56615d6cce462b8eb6bf2b69e98f598ad0bf65ce451b8e4e31449d6a6963bbc6699b639031bab15682c58f6d6c865afc19b275fa44694e9410b2cb1c6519a45a879588691e546dd62dccb68b5cd8a9a74276da1a4c7a9566cd10fb6ab6d92a62cdb231d5a2be9362b76720936eb1462a75c62e4afa94b9ab45359e9d95c04678b965a262e5c656c6eab58e66c6eb8d8b07)
(k 0xad173871b256e0cb6c0c599b251572e91522fd4a365235b35e516261b387a989d2dad9b38872bb4126a49d46536ba2546ca746c8c31bacf3eac6738715b13af9653375d226596ba59d04b28c2e3e73512ca8788dd9736346d745b7cac272cb62939689512a2486f78f0e31b6912e71f6f568b7b14b7ab46595db7cacd5885bd8ced96df39af95d163b7202406f61a6df392a6596bb21748a9ba45d95334b44c1ab62737)))
(b 121
(b 159
(k 0xb928e788af59859e04b15fa942ee9228f812936f5fb4493828d8f6d5d96f2c2a98c7b9d1d62ad1462cc93966bf7794928b2b2e73f1455f8a559d1d62d9)
(b 183
(k 0x5cad45db14819de67e937b24e35edb531462fe0f5b1b21358a5145ddb55b7316649dde405763659e49c51d6d7f391665b5b26cc5fdcd5a404a328abb62cac2b54628c62e557ee32025b445c0465a65b22b7455ccb4c045dc1d5a147455cc5dc1c3f89f5d86751c058ac7)
(b 175
(k 0x2e4598bb15b5db1d322fd42d11761668e509475c94517721177475fad49c8bf5ab6451982634935f939149a2afdde50ccfdcd0f20eb9a56a4dbcbdae7471475b5dab44e5765ce0e2ec598935d8274a51c56e0254692bb141323bf51b1ce32b93941e7a142bb1769f13ea30a3a2a4d7ec5)
(k 0x5764e2c4ba8bf628bf77d770608c2ff375d18f69add1c5446158a54d673937e31cb2afd45d3ab47197d30b839ca3686146bf2a266e8a8d1763eb44a29a78785b6cb45cd8b1a9ab65620ea3149a8c045d98578acc5cedb45a3dbca290326aad5bc56e1e728d95d0b156e0426aada8949aee7c4f6db6f958cfa94ae85fa1edec5176516f61635d2b707cf90112ab3516deada3d7cb7925638b30eac518b7b18b6f9c9398d81f6a35f17e23d623bd5b872a23168a43d676f95862bbd5f28a40480b1cb558e7c29287588c7628ad59dbe8ed9))))
(b 101
(b 173
(k 0x12f25f6928a33ed94891331e58cff2624ad90b1a8c4f0230f8127fc73039faedac6fd3a1972fc398f13bbf89d4c40f1e6053a227816cd9cae89eaccd73374913dcab8f65b6953185a4c4c67d470208d66d460231c5f8bfedb342db5e8b6f)
(k 0xb51a5d99dbb399b2d3b39e846c4e936f292214a4c4d2248436627a54f6df6b121679962ded75685fd7465e7db2574568b4bbda39790765db4574aee6ccbda65f3d3125665e57643491796cd9ef62a2aee7c35caed273f1319fa4dbed74727232c34ba4d4b8d2116f2bb9f97d1c35f0240d2a51d4a74c4ef651c576d2d9c4ed73720266dc65749d8999fa398d2b2e30cbb6ce5132b2527a747bdcfc7499b15ae313ab7c8461ede3a6cf399796d2c3399f8d925f07167cd86ba4edaa4dbc9389334baf65edb3fa389d2c25853744efc1d4baa971e52537bd8d9b3d1c63ace34ad9a4dbc6c8952daef2c58ee989d4c56507df94528ae92033fcd862cfd6f718bf5ecc3e4d072936f9092f0cbcf8a7b7d468e26acb1694f58ee917e2deb1edb667343))
(b 91
(k 0xa1d044a8a17c878a1c87cfd8a4e46087b30703134fd7e243474fc1f9d31359b3ca48bfc7939307139b8bf1762ec5d9bf1287176226bbe3d045fc868e57e564de36d10bb89851acd5a4d4a2d7caec4d3f5fb5c9b85fc3ca2cae7ecd16a3be72244aea1cad95d8da87211ae544afd757f2bcf96710e2fea7472da5b45fd6f8f399f859ac458863a3b0c5882cf032733f49a3afe26d9)
(b 81
(k 0x19ca3a2c74b8c61b6c5f9d2cf0b681b2c5f68e51c408a3c0d6c11f032f719476dab49f9b6b52a64feb64ff1a5eccf1461d562c31265bd62bf27ecba382fd3b2f0cbac83db6d4ccb88fa38b1c7d6e2617ec3145b7ac656d915adb959c69379c9490bfa2dbc1be5f0327ed995b3489889acc4aafc89b1d624e4b793fad81f11b7b97b8c46b6d5a4fc638b35fce459c8490b6d6a64c74dec9cdcc5ad4ca8cdc568ad81cac31d5a4ad3a5fcfd9a5ec32d7e33e924bc74e3c63a936fa9a7f134adb3b303e28c0e5475b15ab136ca894745ba58e2c59e2744aaa4908c7a3ad59656c02abf1a3a0d6d6256d974713a2fcc0d7c63e436f58cadb39f)
(k 0x32cbd98f29373979071969560e8ed1149a38cba1921b993a51e7eb50ae4fc63ba4a3b44cb51865d45de4dc71c6d430a7a8dbd7ec5286276de167435ab64568b7b0c46cbd8a2bc4be0256c0bcdd7ed113e74962624b6cbd8acf1f25992f5fb2e72544b7d6ca8951b7d251b18a56edf379093f17f03152e9206c12b42fd46548bf1dea34e96f58b662657c37c0cd918781abeb11a2ad27e2732fb9abec5958bf27e2768297b14ad8629515fd265e2fe872126f1319632d6235d5a24c9094997b3c19d7ecb62973146c52ba57edeb16ccaf3e7d)))))))),
(b 156
(b 172
(k 0x9db0457b34a58c39595b1b35f15b61c4c56f4e8892c23d86eb15b9d9d70ea51ae4ec9da949d8a752da5822e48f2022457ea561857c249789d958ada9cadabe768566d9cd389dcb8b9b7985879855c52b2c3059d8d7272bf27282cec359b55093b82cae9e2f44794f8088f48adc66a2a1f5ae53e764eeb6af29e1438595afe5eb52968792b64c57e167622eb64f434edd4b7497158c1e4a0c05872b17e2f70aad884af59a2dc5eabdd25aceece4ac809f495861caf0e2fcaedbecf3b15eb997b14629272c2c5de901143a31af6d17ec517f05b48d714e4ed5e3657ec30b3a9626c1316b7471722bc3ee4460d6e9e2b653d1eb116ad72ca58e821cc8e2bd6ac12b62e67256ec6bf1655b9395fb16863046bdb45fc9c58ede282bfafb16561c78125ac115ec515ed733e584d65751e1aed99394162afe8f0b)
(b 158
(k 0x12b22638c71d5c5f8d757c2e4a35e5a35c3157ec9b0c6bb345f852b158617e6b6bc2e574110e257013acd7a095b2fa5c6825050e18b7158b0c506de5dc5ad6d9ad7579030fa2d5276516ad75f8b92eeb129ed70c362afdc72f)
(b 130
(k 0x48adca0a9c5a94153ce435c3cb0d5e38e732130a616425b8c1ad88ab054e2f48eadd9a48490ac49cc05872f052a8582172c122a35e764b9155393b5be156a2e6165249c8c5a4dc4a4d8431726314f341619152cf410d753a5caba5e59cc5a0add9b2b2764ee3a5249ddc51e18713526832d)
(k 0x43c85d1c1434151d861af4166cac5a92d17b2507d57c8451dc7276182d16a752cebd66ceca488f95a5a1425de92af9093d2777f1c75b24349928e316abf6b9212772b15e5c56e2de2b2f6694714797ad4939254b61e40c81c84abc9e76242b551d03978a12e44bd415fad65685b0c90840d6f419585ad9c3ad5e7655ca7c0e5ecd48d4c18b2b6192b585ae1869d837ad692af909712e216b7d10f65a4cbe2a13226497b5d5e4ec5ecacb7a072f5bb34588a71625393e8253c90cbca4cad5ec325a15e5a656b56b9c68aafd2248495926293218a92f10395b35ae45c4ee932110f2b61abc49c95abd86e312f6b94161a9ca48b528f0f2572f6b92f7192d2172ba09498aafceb45))))
(b 140
(b 166
(k 0x85a9443af449b14cd14f899378594d5e89bca49bd34b526f0b629372024a64a9366abc84acc20aa371894c049bb5a7f498bd122b92c49bc64b8c2d0e1bcb889db150ee957b1ca49c62845acdd2e4a4bba4485acc948b121e2e68e4f48a5e824bc4894f9485a93b58e1e6e979289708358a44495d250677373723ba9729478508d4a48ee4eec224b612c49bd249bcecb32924a4a450d849e5e8633b9d4a1917a28a1b094d2c33b9b94710b372d4a5a4a0c9d93b2df8d1a83cdbca4ca4b7d14ee9157b0cb4969a08a2deec230f3210f6118f0a21c4650e8f10e20c62a1d86af416921ec875987b16ac318687b8aec4ee264de1612a1272f8092f5cad4b796f28b65a192da3a6f0b628753142befa13d062752e2ee83011e5862149525eb5306392264ec4adbeae9d0af1773bab93b4be6e7512a1f56b3312a1272f80b159a9f)
(k 0x19b291822559a5343ad143357b2962c742f60b2520e2bc4758a9f416522dc89a7e82414b3aaea3a4466ca48caec308ca2558e9f16f22e3a59c9799e5249d76c59dae4181899f49bd26522523cc3e4a16b291493230794abc93d068a5049ba562c33794c4c958b94fc649bc9676c31864de524dc2836d9c98e5b4b8a4c56d32af08dadb1e7e13f6558e6e294b8ac4b52e4c4b168e4de572985892b0cb88cf19f71478b6b0e4a4ac5cb0cc531cbd4fca6324e49db34a28a197adcad99327345629455bd04b19422be8e1612cabc2f6ce15f3fa3a7d8b298ec04668ea30d6a474968879ccbd8a3032d2732f0b296b17415d8c518abd14d9ccbd0f1469692d186912723165a67e769fb392dabd068a1c7192732f0c3978c380d066f17))
(b 124
(b 161
(k 0x7118f67266a51861352228d43370eaa919e2457a2a8cf3293730d0a52ae43a57a1169f23aa9438bb28a831d71d5288323a4b0a15da6ee91f55e2fc9ed2463d05256188514109fb3cee32871378ca5f0745572c5)
(b 166
(k 0x25452ac49788315f2912abb12337749372963226f7726e991574a94a1066ee946450cfa4966f0b5893726f1926f0b5cb3c1e9375e9375c848a6ca388f9b936b1137329574dd2ab97495724a9b08d35ae616c7113528b19b9374c94728eb98c9271af2915f3785b04578949612e66eaf0eea4aedd22ec9da7d47256a58c88710e4a60e9f1724dd5eb110ea585b14276526446b92b048bd53c6b495782c52e47841d755e3fd249ba52d7b088710e63163ad09f5d1624ed0f490b223d62d7a087d14b4907d58a4442d632913bc387d6bcde4ac3)
(k 0x2948e91d2c8e9379372ee2a964476ee7d58b3c56d2a2554e3acfac127e2f45ec751627b2f4949483eac53f1d74b148e8e9379418c85f93f8aa944ca55822ec4f9f45b93f19628a51827d10660a9c254a4a950e4188728ea57592914abb10f37679470973763c649b8abc152ae913e27e7e2a52515f157489715221d4abb1414b9529f8cb1676b92562e50f5f937256afa4852c4caf9492b0fa1dd731326e1375892e5e95c446066f19a089ccdc88caca08adc2c89cdf024de92585ae4445cc2c5ca957f2908890f94c2cfa282b19bc969e27b3728e30a7d10ab99bca45dc9c9b8ebb892714958cde83190c58486be1c5971b079bc9676c3)))
(b 152
(b 166
(k 0x3ac528874a58a3ad9aa31322d54a43aec27937378b549b1c9b9321d74f126c531c26af56a10eb10c620d475eb15d21273766abc9b93b0ca28d5e51c3ba8e9b97572b52de21e6f196297f32abfcaca48779dd5c4bcdd9a9f)
(k 0x334458b5628bd668c519b61948c595c544fd8a516b2244b7a7e9a0bda292367a08b09adb3b138594c745b653251264565226ec15042d63b295f919474ff27e4e66e4dc9fccd8b1511562ca53e4fc4dd9b150c18ac656e504498bd8aabc8e822d7b4d0668729a8e9378cd058a55c186269566a7c474929bd8e26ec58c9371229566adcbf13e28e1f58b3f8e89fb14a3ade32eb9dae43ad8a59c1d546c518a516cab723a66bae764e4eb28a295d73310e5bcb45ccde82334b7a733f19a2ecb3d167e336af2d0b99f8b56c8af66ccc418c596cde2b170ea4ac8cb1e8219a21d8b3314abf12a26f395ca7e2ae7))
(b 160
(b 92
(k 0x364a110b371823066e1f4668d74a852b04fb5b206335094a8d75a841b054b490e6818cd428bd4a85eb056b3757cec2d6524e43e96fb3c75259d8c10c12d676590a5578cd5e85eddc2f6cf3b2cd24295828f19e295827d99850b34d7182bd0b932949b3ce65e294abad45aa3cabd26561f44fa845bae4c4b5c1cc3ba6492a4cfa2dd6ac1146bd9bc042e59a3a90a2ed4a4bc88ce56a16acd9b9674dd7b17)
(b 104
(k 0x2de924e66ec11061f69a4588ea456a5ccec948b1252c514a4e66e99ad92b27337a68c10833ea944e4fb3715ec59f8772fea112624cee4fce4978a53a9d72b2f56b010de1bd623154a5b93ee719e14b49578a51729913e445b2b59c97b17)
(b 100
(k 0x4cd7a40d834925ec51824fcdc336924658a122bd11d3489f9cb144a9bc2688eaf58a54c2eaf52acd0becbe724dd7ab557cec0bddaa96522cf1d18aa9ca6762cb4954ca28a5ad9398ea7c7fca43ba7a2735ba4aee6633454d9b0312966ad4948a125285748aaced6ac5978bd17a6f18acd252b59585c9675eb3c51883578bd8cb145dd8a5ead66f01172488954fb9c4bd8a0bd5ab343bb168a1d2c50ee5ead5762f457b344e55ec514162ad66f17)
(k 0x103182a5106bd2ee5c9376293b4dd822943a8eb81b0484929498eb52841ac53ec59f9f414b9fad8b16b92922227e7f1d62a2c4bc1f6b70114b17267216789b8599c9cf5b60a641f499a544acdc0d5062684fced374aaf59e5554528b2913e14599a0d0e20e524a63abd0ce26ea8c044fd850e4be3a27c4fc0652cf2525d85c91c97c753f3962ba49c91713ba4c0c1f48ec5cbb394f87727f3b44562444484ba3acfa9f5c83923b031d62e66f3930b11608955ead426ebd48899d84adcdd3e4dca2cbcce4cd2f4dc9b94527b1709d419373a9dcde484aebd12a4c95b40cead724a2432f8193bad9032fa8499c5c69a5799a7e9253484a642f959a5842cecada0cee20d729f26e444aca7e96939c93f27e9f2669fd14bbc463a4fc5ccbc97d141d45acbd3e59d3710ac55ecee52cd))))
(b 164
(b 104
(k 0x15b43ca494949758eb2932924f41a2ae45a895122d927631d22b52c61de727f9f6b616a4a6833f0e3c1e534715b53d6b2f5094116e2853eb528217a9f2c29394a2d8b0116a31676a0c5ce7)
(k 0x4fd24c50de3153e24462a7e83450a15a9472722cf6fc8cec246b6316df2f25a31f224bc63d6c97b1703294f9a118b39303452e24af025252f29142336922d58aeba0a4b0116a27741a28cd75c5ce7141739a717b671af479d93f2b656e8e5058b3b19a2c6172129a3349cd346b8bbb34c5ae92bbe92fa6d06023141d65ecd42e4259c3369a950bab529a30f4d749215056a45b16776f4f8a39d4a6bfc53602314add9e765344feb56e4edaf411ae4ee9a35dd244d9a85c868a1ae29b2f19ad7a0c062252459e6617ab517ac59f94f33ec597862945adeb68f0114997949a398a85c84b39472d4b3b369216a29d8228d9b89ad8c2d2ca5cbca8d1c3e85ed84b33f62cee52af))
(b 168
(k 0x56e73112e22961e9dd9417b4f8790f4fd34b892b87a76d712e5b450a5ca722e56e9f3921642d23532b73761825c772873961c453f412b61f4d3a86225287d859399b8c2cdc2b7a73165e6152b9bc4418758cdcc2d3e7295c2e029dca420ea15a8b50958790985a45ce8096d2734914f58d6c429495adfe762ca30f1b0709d91633412ab2f9b90b0a9cae162452b9b93797a9f011378ccee52b7)
(k 0x45172a52660a1a5cbd6a2a497ad45ed066f110e22926931e7d5ac3c9b96a4dcb53b9375cc2c859672ce122c75a92b62c3c2e4b39f54b1324e2c4c53b9275cc2d874517a1d4a38759bb0e273b0a5b392b16dc2939adcbd6a52c5ad9ccfcbd8a61d4d1261d56262d6cc313231d4e31449ae586127b95ace45bed24bd6b2b17aadd8e6e4e458e86c8a3cb189cac6779f8d911e8f5b13e2c62254f0a958b9b18b5a3cdcb0961a38eb95b161701))))))))⟩,
⟨(b 115
(b 136
(b 167
(k 0xa9166991f469b25371335726e275162fc4facd336326b0915b3b88b3e54e14f5b698a7628cb63ca4508a1bf8a11a61dd8e6915957a0a7dcf8c7142c31a61556699b183e4fb0544c6988b0f92ca644ca857e63d8e5234cb390d4c6989be0c2872f53638bf2cc93262bb29c18b1461850cad7e5549bce56659d8bb33e9731572637b9ccde2e234538b5459a49ca64556a649a85932f1420eebf5a8d31a6b516aa90c68bb49570bf532eb7b988a960ec7470d6414a2c25472c9053e8b1176264bf731770125ea71d62bd762666e7120a4be427d5994733e56e2e94a5e45cb1cdd2f2c729388b33ea6445ac57e29c53859c14a74c8a754965a614e20576b56384cc5c4ca6e20e62b322ec7192a74a8b110a25e81a69f42068e1e58ec30bb2629740a9d8b77)
(b 187
(k 0x137a2a9c5f8c7619692775b53ca4295f227f1258e8226e5f0f2c765cc52f5dca58779e8bb9787152861ca5da20ca714b052eebb698bb13b2eea5419659eb0c4ba5e2054aa762c543b59e32d8e315664a4598a569aed4d458cb25e65b4c65acd6b21)
(k 0x243131772f1767d12ba09314967622ed31433797a9c9a917928d350463a8331898b31359894f3718e16c4eb1d66d33aea2cb22a4e462cec8acb66e57e5655c31707378b863c44cb0ee1f495a9e22c597cf432c2ee76a78985885de6fa156cc2dbe7713989411135395b98cec58d0218b2d9d8b716b35c1cde2e18a34e62afc5e425ac9d8fb4d1f33195c1449586496d630c63d6cad98a27a3ada6978ad9e766a4e32d3054ac4ad7e272c36988b539399ec54638c56194e3b6ef259b8a712f5914e257455d8a7498996789ba7586f92c222d2a3ad4e30da630d8a2baa70b1ada2d8ecb898a709dcad3a5a8b5243315db4c2862614b133b9134fafcb79212df3b4eb1c3e9132df2b61841aeca12eea953b165f29)))
(b 130
(k 0x9093b142af61c54cb15e4759682b64a391d9c95b0a78ecec5ac860ab312e8991509994ced863dc538c0a9cef29808711773d26b0523b1920b238bafc8a8264ef29ad93b2b7691058ea9d664a445e6a296535b5f93b8c91930acb1424de322043ba9597150611169d12ea78a8a71ee7765ca5865dd1512ba3c84b388b918cba3ca419729accbc22e5229d964147ba0b6720b478e947908a5256cb8cced6ad3)
(b 124
(k 0x82c5d02c5252bf2424a5da315f24a57e45d09038aac4ed52cb698c776ca6b68b176508af196bb6992315e495da2d28b69ca57e992764e68a34d2b197258a93b51c4f9398bc8e5e56c7cac463d1559276af1765652ea587592a12ed0e65588b51b4e52a717e26aab14765cada632d5f4ac4acdca0947528c792bb48a8bb7c9531574752977928ab116bb3162a516206c6c765b4e5251c5dcee1261492cac95c149194795b1e4319)
(b 154
(k 0x15ea71da9f2ee14f4d65a4e32ca3d5c5d977a3c8cbbcbc5da966248c63ced9232c98cec7ba5f2729658e8eac9772e32fa2c8d8632c658af63aec61d162ef9)
(b 160
(k 0x1364660aa2a22c5041b1502215522a48ba8c55ca429546f7116cb0ee3a93b7b96514aa7a3ddd6a14f45474116ab52ca496c4c58e533745c658ca099b3c1482b2f224d672146a953ceeb64dc4d8d95dcbc9ab2c0a7aba8e770516a1858a26d4e4bccba957619453a8d974712fa29131974728b2f51ca66229c1dd2ebb1164ed2e14a4be14d94e8d95d84ba054f29131257650eebb28e4ae969cca450a9d2e184ad90ca3aec27a9d4af70a7a393e2772b458c2cad0261427d1c4a70b393bb2d864a4b395f7b93153cecbba76929ce4e5973729259cafb2e772b18a4aece106c5116a75296173832d84a765d1e32d3)
(k 0x5983ea4ab34fb9c7b923658cb1972f19752905166cbc2997bbd1ca98abc16ef235a8b7d5cc5176365462750689ca49dc144a516f72f62ae5ceee81978cb16ad924f7114729106b7a9c8c5d94b0caa95199f34f4b9a8a5116b712ecbba85da94296eacb59d1e6248ca4949a58a54f9472772765ca4b795304b9eea771919a7106b733f3ba3827e8f7b14a4e9b15d93e533129325618cb125257059dd7ca9c8c56662262c733f6165d1e32d3))))))
(b 130
(b 119
(k 0x1211965a8bf85889c142275b69ca43dda72152d4c1d62e9493f0a5a2902c32d62a2ef29196197217ba95a72f)
(b 116
(k 0x4648ed5c9089d9b9172ef6742ae49491d23b674b88c88b8ec1426c859656d66b5129a582dd973513f3b0cb290eead2ea252973b90559a15724a44ee9694a5c48929458691753ecb1ee8920ab35ad1cada5a3de422e49fad6523d49c9396593582c845d66b191121a4ca28453bdd172923a455051322d56656516cb90865cd6322a4549945488b65c2c089ee73d12216774e92d53d9e52b927e2263253ab68e4141288b30b2cb388cd3c8cf0e8e9d24227e3a8cbdc29ece96967958acd6d290d2cb25613e85b3bdc2fa6582d1e3a14782d3e4241445d1c9588b82d9e32b51662bd4ead9da94908a77b89cd3c6f92b2ce9d9497791a056b2f)
(k 0x12f162a912f57b8c5a87758c546192f0918eace427a93d26e4847ba2d6a2ed2a474e720a42d1e78885c75669d24223b2145890c7566b5a3a649093923a32d5c9e94fd38e3b3a744163af79d8f1978c2c7453e3a8f25660f8e4872e474c1c869f0510b8eacc8abc68ea55c89526e464a78d54a38d2ab926e8c93d89913a7b0c829478eb9c59a262c3132e652f52162948ca6e0a2545a9ac4aa3ca6c15be2171d59c8562cb0ee12abf9d89f5288ea544ed2a48c89ca5eabf3c5624148590556d1c9b93d85ac49094a32c4162a4de32b1232a59da5572cf)))
(b 124
(b 175
(k 0x1846fddc3b844a2c61c8ece4a4a7b7cc1c8e6e9914e112a794a94428c3a3828d3ad31be2fd3a0a369a74ca30d0a774c85daa4938c369b2d4ab919207d42b7f0a26edfa7821676df24e27dbec9538cb10a529dd7210a24a8b61cdd8eb125220d4713b41a8e776191624f295388b2522947d548df45e14a2ae43b8914fd16c714a252c9a2955293299da9d62c5)
(b 97
(k 0x2870926e4dd864dd92594538a7a1b2492b1ddb2910b12585b1e87210071da7394a124a490ae485b7d9e42c91a9c48616df26e2e3293bae4848adc95beed649372172165891c245dd2a42e4aa282fcdddb29186244a1c96172163d4cad9875dd722b6af0bb4cae596464bbc858e2550a13eb9529252522153ec91218c9ce4a64ac776865c94f50a76f8b9678df6191917e30d1725638b965ca66e11757212425074512184a7c63ede2948e9a793b2cb2c267f2924a1975b055ea64b7794cdd8b3b1964fd8a32e2a516722771d8c873cd509918c3065ae58b3b28267885d058ef523263bb65237c94b2c618df85b142530b65b1e4347)
(k 0xcb60c27e869d04ee7e86e522a254751eb5ba1b243b58632c678df10b94a75a6775c882aec2ec5d9dda70b1495da6b191971d1a642d9632d87211864fd76485964844e9675dca430ca7cd5a6cb3b8d34fae43d6561971913969c2e422ad0b1f2c322c6190b7c81753a3b592424f91648430921489dc8b0a2a9cdd0ca292145c1652c552d1cadaee37d2a7689f5dc2fdbe5dbb49494f371764fc94d9cbbcdcc219715ada55320e67117f150cb83528cb0e49d10563d1c698c91da37d0b6f19e9d1a64dd97473b8c932c4d4aa644f89fc18cf09994b4e8ea55c8a3d846597724aab232cbc2845c760b150c3a3c84ac96b56f0e2ac5c8cbacc64c3b3850d5719196a7a39159fca58b3b)))
(b 136
(b 97
(k 0x48c5b88726e2b68f5391a42c726e4548acb5218289fa544c6273717e2e4c7a9c2e524d463954753164d66e486ee9524a4c5670b9199b0ee7514a295672110e3aa7e6f1421d4eec327a9894b9089f94c2e8ecf2ee2474789931908c716a5910963a544aae42c8c74aacea622c5995b828b3a885bd66c5a3cc45c8676388b0c35aa44bb9d68f234966e5e52d21216ac72e68f23217215d88b14ec5077a3ae4899139a93161afc4590b519250b28b6192320a8b2b70b9ab1e52cb)
(k 0x4849bca4638c753c8c9b9664845f2437969b2c6189e92b94b0d9e31c41aac7d156a716928f7791b0da630ca3cdc53ca596c51922e5962d459aec5aca4e79da34509234e890b4d9644c30d3b230eecf11a2cd6acb5c89bb2d922e45caec90921ab9179b8754a9922557305192e716a15b134e94e2ec8bcdcc926eb92421d4a7d6e2eb582b4c1dd3a2e451b4c90acd6acb9da641dda62e469b2c4f8a7226c369996c59495b2269d3244ab3d3d27e4fd9f052162ce4289b2ea615ab325261a16c50b5b394e285765658a2ecbb8bb85ae42a7361165ec5898c326228d6b05116bb0c2c50c620d16a78a8a92963b6eb31185a5c2cbaca4a58b598c1454b1642d325a2ec5197959b4e422fc30cee90b941de16b910220586c594b2e8ea5))
(b 154
(k 0x57c90d4ce71e216eb52ae9fac4cd8b176a5b474bdbf1513e51e622c4a9a632f919312733b93a2ef92b63c68624f393e4b6b9c9cd3c6fc855f5896711ab914e3df8e15f3912757d5d2ab118e2e4b3a4493bde7224a3de3aaf24eb094f24b677bce4b3ca5beb517256c93bdde259ec690a9459df218edf0c74f83adfdef5758b16762af311764c6ae2058ac722f3924a287296fc865e4645c93d8a8f918a2b6b16fabe3b3b1763162a30e462d458a3aaf132b91763485d9de3aa57ccc49182458b318a863ac46158af78eb9c4786b8e9854745a98b296fc868ecb)
(k 0x59c4a93fa3ae44a8a3ae45cd9c956fad434967488913955234c8d1a6b55c8b19dc6fa549b937328f74aae45f9470f79cd9cc8cddbe17759f2305147b3ce5a6b59da649b947469b21d5924dc40bc45c895b7c9bd1d02d35a93d252df2424ee56d362cbcb08bf48861b15057b935262bb2623149328e9ccd676f71ce56e764fd4798d4de254c969944ade2c53649592bb3913a98b9129cbd844dcae8f19065a388b6483f629b2a32b61de8e4c6264ec96d1e56c369a94a995b09ab523ac515e950b9a395f379d92f18657935a3a0a9ccec9b95e56e26576723dcb9a3cc5e24c48e862d1e622dc4acee6f1315312e6798c15ce314b0b7e42b1)))))),
⟨(b 126
(b 144
(k 0x2c6f22c54f410bf3d8b54f92b58ce4939254989330aa79c8930eec7272bf162a76ad9428d7e628d50b94cad49d5acf650424f835cced1a29cc2955a0866d8ecb394f8870c7b4ad44e5bf4d2eea7588b12cb2519231ecb3919b3bacc1490921aa9112ab1d498c723f1118e334ef396f96511b8f19366dacb193d444bea29c93724b3b1022fcbca374258ce6ca15592cbc638fb6f8c778ce6b32311a4749cbed624e48d2c695608a75294149c7dce58b470f6566466a68e55c91d945ad45479383d8e3231e327aaa2335)
(b 165
(k 0x27c63d66ca952aa29e9e4ddbe17f6d556a22c4b2a9e7b250bf5a9274b95d2ef89539552872716337116729195897164cf6b305)
(k 0x4ac3063211eb92aa2c632c719ebf0e2df4e8a70ee9964881146711be995ace49194d2b38530adf29e326b33d0cca3eb237e9b559cd4c5b8b113563ab35514b6314e163b2dacead51be8cc864a56451d72990c629e4ab11474c82e4ef692caa7b584cae593ac9d4c484f4ef650ef21b493d19e33ed325aca7e0a32451d7e992b2286b592ac49090524257b585ab26b22e68e13a5d39491cbd62750775f9a716d5fdacea17f1918efb1bea75885fc6464b7d329f9ccdcbc985233411934315da0cde0a2df3b1956fbec6fbc4c0c647889d97efb0f6f16f8974999e54c588528cd7f4f8cdc42bd626683378905c29852def193893aa99e23d812de61e86c9162e58cd64aa8b3cef42bc8c717ecd2aefba89733162ff034f8ccd6726143dd55392e25665f030932e2c39dcf63b11)))
(b 166
(b 144
(b 106
(k 0x15d28f231521fd336928e4968693ca493a6c4387193acca3923ac9231722069ebf94b1ca79412e74fae8bf167430c9a7ac337143accd6321165753abfa3aae9d9530c79bac73b1334755e46f92524be9a2bb27a3a771d)
(k 0x2fc38eb92473593a6c5cb1c27d922fd4aa317a2f62e4dc4aaed7252acc6c9355c8b97c8c58e83da4d7e2bd8e5e4acc1529137aec8d664bc5fcd49aa8cab9924ed4ab331ed24d45cb1cabacca3c2ad45c92328e51d4649a849aae5f2544a3a8d7e564b2d1cbca4c4fa8d8e5545b97fca96baacecb9cd42ab519d9579a93b9cc8d2917b4759bec5c92f159aac14f90f6bf498c513ebf51d344e96f828599eca8cd57e564c7cec307575ccd6462cc48d368d1f64754a9f2a33551b3463955d49472c2829235996563cdd414d6d2504a7cd6b25354351cc79497553ca385fac44fb269b2b0b3ae8b3c094f9488bb0cdcb48b3ac963a7cd5f319))
(b 140
(k 0x11c8b2725a632b32c7350b630c61c673235b4745919276c728e336c65aedf61ae864d8e6a7516a506c68c94f2cb1d9c8c08cd51d8cb48bf18f6995c6431cdf7d957668ab172bf8cce6c217e18f99b4c6429ec98cacb399b8b0c64a3cacabcec55e4630b1955959c8ad2147038ece461aaf41b7a7c9b8c3ba8b329e2ce9b372c347167438c91d2a737173472a653e5e6069a63e823ee8e59ae95313f4f326cd29f4d13e5c8ab1669f64c6413ea3b0bee732925263d5d16bb0d5458d666e4a4a7b0c618b2b0e522ceb319a18a7ca46fbec93da6829ac7c30d3e58459d357e51cb1d363a4ec95c0d47aa92f2273b4dc51d1ed25a4b4d84a6d54aa8ab33355b0cdc3f84dc0957298c919246b325e24ee26153e59afc51d32a6c74c2aae72bb)
(k 0x2dd61233372b26646066f598f8b54fc147d861723613a8bf185c8d3d531854acdc199194b84ab257e67d853f3930a28e32618a8d0cde27c233373be3c1394cd0d9373193234b9191338f3eca6ac40eec98c96a9f51c8f8b592947aeb0d7e584d3f64c08b5c7ddca899db0c6492d368329)))
(b 161
(k 0x55c5463b3b19a1276529b557c8c5132bd17eb56fce49193d92851d8e6a24c5596551be6736124e11578d5c5aa66722566a3bc77cf5352d22cb3578ce6c247491cf4a3c9c4c859e16e251e9a8ace6debb2aa5948ad54ef29b478e9791aa594cad56a31d978aad5e8248c91969b6947952e231df678891d66ba574bcdc69adf29a18c2be4771454abd35be28f9534f5959e14a6aa24ecb79dbc2d6647550a55187b1326554f151f76b51ce624cdf1bef1438df172c71553bbc6b3659c87730b712bb3b0b591a829dd964a334b293b1e365d0a34a1985b2daca1923b8a82c32ca5c5e26dd1e4efd165979434bc2be97357794f5642f6e74d097a68b58b5acced3578c0c64957a698530b597ed4464cf4638aca6d9a615272073578bbe7311)
(b 141
(b 144
(k 0x4ec266e216b3bac97118f5958ce497955928c72c28710f599cd949d89d6389dc74acd944553755498c70b17ccad1116a31d6253eb3396f94b0b1aacecaac446f96dcace48ed656613739126a70b195926f92b216eb1aa845d5df2b39ad44c28bdaaaa252e56167552ab152b2566c3259d9599b9a131eb32978518597c5428e96342df438a3b6d94276ca13373162c76f9952e75561567599c9574e45ed8c2c6af2b2564e458caeaef1256b1d84b992f9587178d566b232aa1934f9a95531e6e1f34d0f964cd6571929e2f457a5f1d1874fb88caa9cac8b9a5c8c5f98f64d3e724dcaed0463dbf511e34b23e8ad4d4f95ca463915306bf4091a2fd4a274b0dccabcaca728259672c758858ce4aacd4abcad8a29b2b1619adac2fe9e5854e9917953b057b47)
(b 122
(k 0x15916a9f26f190b19595d9b8c718e7f4f9b74127617f2f8f8acd566f251595885ad3ab1132c9394ea6a457ab3612da596c34114acf165b08c7b6afd3e5b4caada21d5e9f18a8d2deb10ae5b4be6550e12e9f579637110f4d30215ec921d2e132c978858a759da099f5988ce4a08e5a58a5cf4465634f5092f11a35e7ba5e3c27d7f6b25e5cebe5bea619ca1a7ac4c08b114f3bb25e22a6c92f7234bd66722fcc5304e5a3830d7eb52a6c918217f399794d2a3418fac65729)
(b 120
(k 0x51c949d4318816089366c543fcec52d7619b7194a228d22255e3e22b3d2233b3ab146386e3f9252471d11da5cf53e5be3e889751cc50b0c72ace52bd)
(k 0x9f1778b2c73747c9592b28f35b09194f57629c9ec663e88c54b2864d94ea2c4a9b245a9624ee6b0388ce452e2a4654b296162bfa7a86e25953523f5d46440d2e5629f592ac8a9ccac959b2a4c8c95933acca5a9f359c98317ba714b5fdae8f2916652d639a94d2cb3d0b11475db2ce497d04a399395ac7353a94d30a18ea3b2ce495d046389bc8e9628e733d2c62ae729bcd4ac8abb096195864dc67a5a66a1274d9bc653e4bd3b1565a6ca30ee33d2e24ae7a5366f195d9552b229f1929ec915ee5b8cf4aa87d51926a8d04978b5aba3216464ddd59a8cd63e28c51c743069624c9aaccae875a5b0d7a4d4619cb4b57dc45a8d9d2d3e28c8fafd8664ca0c7d514656253d4b9acac28d5613ec1116bd5fd1c5f8a129e5ce5735558bf4d5260b35d2ca16f0a9f29f35518bf302614c2c8eb253eda6759ce652f9))))
(b 181
(b 106
(k 0x16326af927b155052527a2c735b0851da5f24f62a44e82929d45f8f99e8f18a937a093d1f3618e8b0b6e4a4dd411ca408cd5e9331db7a7c929617793d7c8b7cf63abb444b78b8a83832cb2724f1d137a0b1dde5c4b8c9c3e7273591899137a5af68efd)
(k 0x4d492cf44c8829eceadb1f24de963c56a16ab3b7a729f12e475b71110e2563a10e2368f397895123a7f0938ed2cc296fa6ce5f2bb0f64772a535263e4bb24cb4ace6a5a5651625a6aab316216769d0c9c4e8b7bba9b358293927236eb2b3343271333591bf421e6a2e2c7272df1fa2cddf775a84fcd445622282b34fa6aef22a273554fb7c4d53a1e60a566de1c44ea6646fd668875c488d649abe42cdde4d64efd16e4be7a0e3619ac5493d0481903acc94616e237ca3acd357e84d4ffa11bf6f88ce5e2444c29159ba234b2235d0f62ab594fad5b6af26a2cb631615760b357e851bf49a9355d94699b496f0999ca7c9a87d599596fc44bb13220aa755d3a1d453e4d6237edefda686fac4598ea7110e5c8716fa656a5bc5be72bb162595df112b264672b2850e0cb37795591bf5e2c9))
(b 111
(b 196
(k 0xdf27b232724e5bf611692aa2f5bf199cd4c58de29388f2339129a12f438cb7c6799354c61cb3438cbc6731120aa0a4a55444d8627632f918635632ef9e9199ac7c918f11325a63f3d093788b1598f16fce69e1e3131f25bc59974b8911c399db7a65e339a98f123f711bf051e2d512664dbe63c2f5320eb5f58e4c258b12ce1de339a1ca429e0a0757ce35051b41d5f36f2d84fbe5691be2e4baa196b389111b532f19c9432d67109578bbdaa0851f16b5e9c4225be995acdc828d51bf059496317391bc46aac7112c76155458d7259c166a55cabc7d6349682126b9155a7b7c30ce2b39b8df126415bf4d14fa194f556de266461decaf19cbf51d)
(k 0x18324a4648cce57607d5ed35fa4dc3bce4b79934e8796aaf4f76b13a276d64ac9d14e8952919142612525be6e2df4d13adf9cdad329f0c23f4e24ac95d4c95c7d122840e53a5a9c4b79f57a2839d16f94dc494c4d32c30e2119499c7065ad122327112ad50ba144e221c529d5e8fd20a17a4dcf8efaba27830c35f8fd5393978a75333526a29a474f67d5989911994b648ea9c8c97ab37c919119b891989ca4a0850a7e9b396f8d527263494cad391de4c9281ccae522ee727d09994c4de2b1))
(k 0xdf141638a395db2ca4abcd5f2a323a0fdb8be66a40e4aa086ac7ccfa9631e3eb518e31d6a990c0dad02102c74e8550fe9d4caf41cdf24adfaa594afc1764d2a96f3e9b237c5927d1f4691f52b9417e678caba47e4a1f43bd745dc4c5ce5325788c711f94ad45d8bf94c65f28eac4508c74e8c717e3f58e9d4c8b12a43d855c98595aa842684d2aa6416626a64aa5a9427104a095627d5e953504a0cac7caa73d1f23c6c3351f22f5661646313acd63ca51a2fcb194b948bd8f99c40d9a50a7c5f8bd59942fd2ed4aef))))))),
(b 172
(b 103
(b 141
(k 0x48cbb85dc26deed2ee2eca76d85f95597471da28b155f8f9186bf246a76d861afd9703)
(b 106
(b 211
(k 0x44c5d49e8a7ba9be26266dea5d1c4b89776ac4a19430b255cf89ec55e62b456a46dec5058a3d8a44c58a0d7e2b42ca645698a58a458e444b58754f03)
(k 0x8eccc4ea944ecdc48d0ac51de3b4bf4e8c70febf818171220d28314a143fdacb7d0d8a51c48c8b37176ed09d5fc0c568ad1162942a86c5d7b6ccb961a395f0c5cfe064a2bec5247372274759ccbae99718ab3efe8a19f4295352d7e6628a4367a849137cefccbb7818a85ddd7c62aa6ada58f93061fc4cec2b14189950b1c0f6992c9139588b2227f6388696c22ec27f41afc50911768a34ea8aa781e1492925c8891c0c83c957e29436d3b0332ccdc948689d1435d818d7848ed92b1ec25848392314e9d3dc948399b9295d47c2462b2c5850651d22a56f99d1b6206b147c34cec8d259e95d0c55f89d9bc34958a532e6f0726f2393da46596b0cbbf1134cd4d3a5889db78a9c4c4e9354a37f3711584dbdda14348d7c65d236f6293d11ac7162135322b44eb1d228b18e5397154863afd224910d2485d0bb37a5a860793))
(k 0x32464ea464e043263b45146648a528b036b98aaf0a31963b507ca9cc76d65456484eb1ca28afc1e6ec913e5d91506f09638736bbb45f8a3ae4b0c0d8e20cb7a45bf0d4cda4778c94e8b9998cb19228cafc9a766e2142e72664f2e69ece9d5288562b348182fd570313f0948842a9c4253a425962129762b1cd75c8bb176831af2723b095787324e974945bd764ec2431c1b94bbaa0e2284c0ddadb)))
(b 91
(b 112
(k 0xf908694cce1ac1c60e5369cd4c2c9c5c8a6398b9848b993aec578af668cd1c2a7ad96d32a430c99ac149ad667e0e2a77da4c6690d5f8cd22da6a305b22da62753e3ece2df27e1dcb6afc4fe0f27297113387719a9d0714baa49aa8c8b698d35d851a0e8f709fac3)
(b 94
(k 0x29c88aec5dae45688894582aee7e08392aed4ed30e21855a4a8ad458ad1855d96782a667e4cc9284d22a714999741d6c83ddd4e1fb257db24409059f88350c40ab54ec5161648bbae4fe0e24d036a65935b53870c454f20b671f73744d3a5ad8acd09d8a91509e5764b85698a71854ca2b25a49137c8ae91589a9e7a50e4e14383a67810fe616b21fd0b5d0bfc2d2e22c3)
(b 85
(k 0x10d15aaf23a1b5da1b5ca70aec41576b90f3548a7206244aa37d0ae52e5ae1dc478fe51c9ea770b0c51a0a2041fd86d75388b09135a9cb4ab65268a531ca830e192c24a330d76152bb6fb4cad9930c2496b75f2caa7861936b73fcb84eda4db97589d6e6e51429c9b5b19f4eda4496cb3fb3895bbb240daa76496760c9a19c8ee5e6656c2163b4f0299985199c9126b6e4ff37674dcc9c4d3acd)
(k 0x44ddac32b7972b63076956f6e5ae97370f30daadba9433098a8195d1a62b449bcd86b133ec51f703db89292b89b0c3256261286c540f26316977730a4ceb7672222066299ed665eb6b3cfc15ea75f8b9698fb1ae6fa9d922759a4d48b1161daad5d8fb5f972d727e162ad53b24a29971936742913798911622c5227720681728e532e5c60691045d85aeb156972c310acd28d4c0b55e56c8ebec589ae44dbea7648bf20ad708a27b0528a8cdf66816a9d8a39453ab4ad856b37628529e246ee9f8c956ac4b4d0c86bed8741))))
(b 97
(k 0x15b2b6a708562891e154f10b5f05dc9d7606c33ec0d53a34cda2b6d3039038651a89128b0d0a4a82cc1c0d6bf2524aaf8d3a3c25da12261afc4e8ad28e9d618a927e5b76b1e06991f21b5163e5864fcafa642364a51768d3c966e2645fbec8892b222515f8f39291329e5be7e51b0b0e07652d244df230c69c4d3d0c38aa7f097693f0e59fb4c9fb1ca19692674f4fd1a0fad7afb0e07531923687dcde4a18b137c93f81d04649450a755b152e234568cb3725461b15f218ef30b229dfa5b5e6c907d192f376cdc9512641d1625c469225161b164a2fc61ab40be631467d122ad61b4c175860c623e8ac34682caa5dac711648c4894440aad86c581ddc618fb2e9921b47da768e30c638c3698a33e96c30d7e0b28b34d8e9d81853b7d0d132b94a85d12e79b0d8acb)
(b 85
(b 147
(k 0xbf27e1fd86c70ed21a28d86c754b84b0945418a1abca2aedae31e2d3812fbb58e222db2233d1160879b3fb1d86ad)
(b 187
(k 0x25c2ab2c27552e115e31dda17709698a70a39b1ae7b3e586ad0da59e7e6149eda53f59f3648c30a4430a9eee1b596b9)
(b 131
(k 0x53c1cad15d648a784dbc8995f1be3cd76424db6114e772b7356486d5c9346b97e1558e3bd8612ec7709130936ae0f2514e2eeef096483690964aecd730d726121244c84cff7e3271e59d1a9d)
(k 0x30c3e8b769848abe4d2758666d5ecd14e16e9d2fc83a9c20d865f90753efc8a184c2ccebec91974e8db539e65042dd38d746ae42295254c2691572275e644c36e266114e36d765952636d87232275b2269d568cbd7c2ea75920b42ce16a9c3da7573bf0cfd6d935f42cdc0bf65d6d9232d722b7252b61a7cecb32e6d04564ab465ae46f95b2131d538931aeaf568931b6cb5cc8eee951a669c5db1cb22dd9a4955a2b4cb18e2b5a6bb0cb64a9cd38bab9b78730b25f19695192c714ead0a1368ad69aec3db0cbb977cbadeb930824d5a29ccbefc8a31c1b6dea7afb24848c765851d854ed311d6698e2c35f53b0c2172e2e8a7d38a7c7ae6462b434ae4cd96f10b37df861ab461b3449592c7246b9d3914335925bd5a214b7e6d725d2353ae1))))
(k 0x29c818a72ef0331956c30ab618c9ddda650b84a2823849035196e425ae22ca393f81b4c848db81bb58e1deed157472865dea617ca0a9cc644450cf5570361ab46d8d7768c342ae4a59415c856a9dc2cd172c985956840d5e91a18b914ed320ec317634d4e41d8651b28ad14eaf286c3a095b10aa715acd28642b0d56c52065c42cd1d8630dc22a59a5aca1abd8a31572cb)))))
(b 160
(b 164
(k 0x2145ed1c6ba2cba94737b05aadc5112a618efb4c83168a637045bea771177113dcf4316ee5dc48d1ca3aef234c92316f628d34cd1d625bcbbcf45158b47176a5c8d7b092ee1c3417784da1c85629571da2b68eef4c89528e14f51b7b157b1728224c51b34adb5ca2b0dde54c58c5ed159367828a59845eb14c1c4c4cd9e7a1a68b1a69919ebda3a9452852a2da62ec9eb0ca518699708cf0fec33bca5cf622cb)
(b 173
(k 0x1470d365b8434e122467ac514e3152e26f3d928146af478484ab1d96b127a58461ab58a5bdda2b4b5a7461dbe6e4f68ebd18a29d966460a57ca6cdc58dde7a3ecbacfe8ea5)
(b 167
(k 0x69b2c5b9771a7036388527b0361ab41568eb91a6cd1a72e83faad5ac51a664492b2419776adbb8652e48ba96ada38cd2de972decb2a32524aa4d2e6e2ec26d8e4f586ad818c30ad57c56c34c381b1c28ac77d94527ac728f4961a9c9c925538c365b4dc29918a3ecda33cb09a6c52b737928c58489d1fa9565821d5afb28a2b58e31cbbd767ac307dab4be6188553b4e06b124a40d46516de37e9616466e367a2968510b0321216e7a59e9669cb7a6607450f6b3a065264a39440d8793a5cdd064dd7f19263a649bb9576324a5d1c4944ed2f273712563949539176fa15fa314ae89bb7a5c62d2c62c94b7c251721a155f65796161c0d5abd)
(k 0x17727a27ea7a8b142358b5b292516c2a584cd867f4715b2ef495393fb08c0d84488a17097756a3461af58e9ec0c5898a4452a2fc61b4d4a31b612ce5b6af9b2c3772220ff6db0b2c75623416f97732c618cb69db469b7cc09572af81a68cf2e62854ec3aea731114e6d99e3cda74919e235862358e37c4895bc098daeb1d323149929469ac5961e6df187975ed860632c84db4658911276d638cb69d8469909136bd62d245797632da6584cae166edfa8858b0c574abe066a2ed86a729a55d3226576df156335262f59e15e916f9772b781312b381fbbd74ae95b48d5c42d2d87111f614ec509ead6194a187034cb845d8abac5262ecbb95765a6e6a2eb5b17acd6fbf4658df207854c8db19361a757a55c6fde6627275b2b77758cde7b25))))
(b 168
(k 0x1cf1d18e65e7e476af332ca6274e476ef2340c9c8914e63a938ad196b11cabd1be55e3aa4a6716bb15a31eca5dd7a2ec73b1d5b6596734e469935eb16462c4c0a64af8bb4c9595ebec245330d30caca9e06324648b1488c35da64bba4681af457b2dbf6119617756961b6c0c315da8d6394b93b84918fb246a70cd18aa7288a75da34b3a96ca59418d5a26e468dbb8a718670ce2a5658a51622aeb1adb7cab93f52ccc70c8d32d3)
(b 170
(k 0x2eca99495de449f8bd17a91b78df594bda3877187499e8e11c23867e276d34991d84569335396f628c33e576db176cb)
(b 164
(k 0x2ce9f2af511cedb2ee24c69d9d474c967296a75e8c370c8c6d8b2d1d5a709232675738461bb42bcb948eee2aad76dd1d321ae35d33475294d192fb30c41ddadb5eaeca99652ff5399842d5f2e325da29a2467f9ba3ac41a68d2a349538db5dcb13196514e524c311a8ba3d84bb885c28c2ddd1751438af29a8b3343fb0c5d90a2455adb5eb1426d162f45c96295162c50afb0a953e2a4a569850d5c5da65c2cb)
(k 0x5253d2ee28f515eb14b08e1ad85db1ea2cb3023154a29255ea2a74c8bb177455e89cb4d97332a61635db09530b1b0e64b0d768a384b18a7aed866a5dc7997762a063e68f3510314ee7cc8f99ad14e1a894d19a2ee9b56847b6ea65768a70cf61a594b2edd471a70318a34c62a1eee54469951f4d86ca17367a9a34a28b9b3a8e2edc281a64b7945b3a8e21461ab58a81af693231c251c698c362a3481af6924e45e8c77d88d6dcf61b2b))))))⟩⟩⟩,
⟨⟨(b 102
(k 0x45c9b24225633052322e448c64e9908a310eb98bb1c12a758bafc879274bc30e832943e6233459ae4c322707093a5573199d8becb4bece5710ea2fc46b1da249cbecc52a9bcec5f9334ac3c4a897acc5cc9cc3beac24166f418b89318651e3224eab991862ae3224eaa51e4e8b1464ee32618b949a7c3b8a38b8778292993e146493b155aba4c89c9d2b712564dc724c422d5448d04c2cb5d215f55408b921d26b390be45b97e24457a1d66d71f21ac39a6a958b88f2aaf92524d527055c9290e75522e21d6545a4cc2a8c82939908b74e62e44e53356389aa4c9a935459358597926acf98c4c49c3c9c824e73619ac5d7e11ac713b89d54b4a264e6da2b735828a93fc2c682c71324ece2bd98a1c839719da5e95825677318b8988730f93b23d549588d32a876397b4190be566f5)
(b 172
(b 136
(k 0x13b20e2164e64ac39e858b0e4e8f2262c51e4b52644cb967be45c90d66c145a89fad60a4842556b0562a8c928c55899212f65277274995d30b051172751a9cd71318989510eb10ee9d8589929c2c927279139aa5c86a3c1ef0a139c7e152e7710d33a6e44cfa714899de4e2ca2d8644d6d22625f2b0549c359051de14b096582ada42e4e8b22619e0b35518c31835b49c629230f18620b691d893a9d1656e6b0d1b262ceb0b4985aa4c588b198c4daebf0b98588b6087507561a2d1e42c85c9c3ab0d224ec9387761a448590b93a5411dae19c37df60e22d259690b5fa4d6a1fcb490737a4c24c9fc9cce8b0bf93b0d5219d2517e93122c3116614cf275393b57854d6c54c2cb493f87907859a422e0a43d0b2cd3c2ca4293cec468b1549375ea4546c7)
(b 118
(k 0x9512654e4e5c5beb523a4c58e42c85941a3db41ecdca38b12a8b14a8b6c856b3b6fabc49893938914c54e59ca1c2ca790b90a56b5123476fc3429d6ac9)
(b 122
(k 0x7d16a5f9130fa8f58c2c328b13e8589f617370ce4ad055a927a38932328712e8b13a51d6a195169f6287d10e951529f28e58dd2919b96d0eb5b59c59e0ab551c92825626e9c2875075899f42c62695adcdcbe9672fb3f06bc8e163ac557859ee3270b4d1c43d9ca3cdd8e95c645e87d3aa8f1361ceca79272764ef4ab8d3d6a286c3628b18c518a9f5cd0d4f8593b2f25a6db9913b57e149dd748296a16ab962a7e8e2e433d0f8b0b9c592a2c5476531624ec3b492b8c98b2c287c2cec28f0b2d9bc84438a9d6e2615f5ba785c99c8920a2cd76ce20b3b30b2b2722fe572f2765b7564af261f469e770515f5b33d3d6a0cec311611e764acb36719f959435ccbd8a3150525ae91624f6775ba394728ee325630a67a1d9458c93cac93d1d16bf272a7971a3cb6170d)
(k 0xa72bc29d929314e9eb0c4784aced2227c9fced2619d86b927630486b2485ae526704aecf462ceca390bb0d3d6d61afc9b93b0eaa907590ac58641c2557a911629f5cb1c898a319a27e9362c767631c938934a86762ced7244c5ab1caf17250702b113a6456a0fabf859372b6b126f6589d3c5392726f2b116c78c856ebb3789ced862dc7191d95a9c8eabc2554e53d6a62a8c5389914ed187858cee32c36485ad948cb1cb28b93167664b0c8c8b6c65163346394762a2f0a18b8523337aea8e42f9))))
(b 88
(b 179
(k 0x2fc486b2b30a312b3b82919155499398cc145aa9d7246453c948ccc539638b4c54b4c9467ce57ee723221e4214e416b33b4864a4844a8875cd648ba9e2a1731553c97c5c4b722c2c8672df2be506263242e60b3b928c9172255be2e58f3b8c845b1c9db7e42e32624bcb2864d7e67418b9318c96525b2b60c6f9674d1462465a9320aa3adea994795cee42f9)
(b 193
(k 0x1d43aaf4c92561a5be4ac995994eb53450b0875a9926515e484415be695a835e434f15f3b588bf64a5461867b9cc35f9312165abe56625e69242a910b57ac5be7d20a928c38c92b2be2a3e49dc161a4344beb2df15ed712a25676f990b349084ec15473295517f0506b929058ab7c24e42f95a9411872edbc2d4ba9d232b10d655e0a37d6733226e94a858d3474d0616b9)
(b 200
(k 0xc91362c58e26c83b1c86e71391cf251371d9d8f9908f91f31739c96c86aa26e329322e5f94111d9fcec9dc85f2a31ae29d8acf2729893b5f830b3b9cc5ca0cc45c98b217cb0c4a8535a87d628b5958c5267598a8b523ac59292d28e62c74236af255c9864549dc95ce3345e93b5cc0c2e59b57187471724e5630b146b88b98383eabe3ab507d4994d19f0b578af4d90e61b1642df)
(k 0x24c8a92d86afc4e5cf552564646169f2117e3a88762c5e722daadcec172915ac5e2adf095739198b8df8a91917edf19b41958b52d2e7256e39092196c14b383acec62d351397882cec9dd06564ac6f875172c59dc5e5a59d2b8c9432af2b2165052a96d34689194a94362cecbd93bb8a4e42f913371a9e166f90b55989cad49cb144e56a5c58b4d6f8b31396fd342d5bf51c2abc415be254599f58a234c39756ab99d9330bdb38b95a8a69a440cfd8b3b0ea1a6ce27449a2443a058b2f8b9470c56fd344a89531eaf0d651cbab96fad44a9f26bb3448c2e4224c4b5269dbe466857ad566d786c74b493b6390b13a4755ed113bc9b14b55988714ec9618a3ae55518e2d57ec3162cf73858a5423aaf59ad5af31))))
(b 179
(b 67
(b 140
(k 0x1212333b23290a7e4865623307262f52274116321d6a2c4b464c667651c4ed8e4eccd45d4e43992b2958cf98a4e2732f8b853df52b8c8b12675708763d941376963ac33b90d741be322c761334b19879db1e422acac99a58d7f6109b74963969879db1e2f35)
(k 0x49c3b8954b95943c15390c2c64c2c9676a71364d521829052af0b93897c5d4ef522a39d9249e42127058bb8c899638a9259d858c4c89b5e622c7470a751899688a75e89a9359dcc563137a89328cc314d71cd62ebf0af4a9318a97e0be5554f17277217a8bf15ea76bb345185aa1d17ab97e5885aa5c61a9ca98a7c2921aec14a08a0a9ed224eb3259d935127588a760c4ca08a3b49279cc845896990c9455e822aaa79d8a39ac5dea21c53c5c4893557cc4609175a8a758bd5ae2c474c8454c5dc6c712b8a919277150a79dc95ce2bcb493b43d7471d045ac549789535c3ee0eb22bdc7252ba5864a12277c2ce64238d3924a978d7a09259db1c979258aa9e2edf))
(b 81
(k 0x1f47cacc8a94d5fa762fcba38c90cb46fa1c3e89b7184c99492975bf157493b13498a24d3c0c5585d438ab59ba52ab92b617315818b3276b91726d2424b57235d6665748d71d2691c55b4ab34b58bf276df08aa72d8a7ad885c85664865e41c41e8256e772513b08b7798c4d152766f9731908cdac8b214aac41dd2666896a4c4397449d0e95242b141d8e45d7e4548aae48288755d2a10f059d85bc6562c722a93afdce10f212df17334bf6b8a713990bd5662830525f172564ac3bce5ce4be2f152d225f25ac8931637b9cc85be25f170936392b59c85f2b522e1145fad49a242f512aa31637acb45996a2cd2b3b12a11d722e5c71574859c8483c64909144ee42b5a3921242c72765916622ae4228f55aa5562454a6a772138c9c93192bd606bd232136932543bad572184b55f84ac5c4ac8566c9)
(k 0x24f5924e2432716319828bf8a8b798b9c82b8c242c56195993be48ab7c5c93114e0a5388ccedf22632f44d8e46457c55be4bc6f8df9e931aac4c679576fc851513d9dc64ee4cc96a63130f9cac84a0882d9e77191ce5957e6fc5517991153b845cec464ee7f8b990c15390ef157393b0b998c4c89c9d217a93911622dcf151864e55f216fe147a893314f5828951522a572e316e4990551bd58e45c98b9cb4bd57e3a498c645ac5c93857ba64224c5197c57b1c8ca562ec522ecd2fdf33520a30d8e30d7e1628f09382ae482b342e676a0a9c689652256a2769558b1c7193b5aafdce42c9acf49acc4a0c9dea45459586416b33b1ce4ed2e4555f216fc945f927162951eb25639156fb5c93959908c2c86724fc5a516c3242af12a90b25f22c49dabc90b2662b3)))
(b 193
(k 0xb6a4b3b57c4344596c4c5fc3a324c5ac493b349a69db2167210b3988e993cec535722759b2b43d2a33482ae464890b3657971670f32d5ccb863ba45ec3c2f6333b0bd4ea1f2b4ad9ccf9a72ef2537662c93c84ffd793120b27bfd5c8ad9e7655ca7921abe5c2f67619386ceeae64e9e98dbe564945f95596c3c4ef4f194567e5bc59c846f96d47c949ec549892b86c9d5b97ad45665a4fe9e4b42a69f212fc90b1c86ace760b6b7e9f219793b1146190d9d895908bf739aeb5097908df26b052ce1acd95c0c988b1a0a1e1d327243411d33589921364b52deb995c2c21d266b9076f8d7538d710e4365a6559867e1f275f8d7121cf9d24d549212fc9d1215a8a77a935624ac908b57ab1c839216f90d5f9357a49c6d0b390a0a42e4e5522649d3a6525a83ad572166f50b385c85b347)
(k 0x4e46195f93d049886fc961e504adcd62f4f17245c98c54ea4c4ff23218f5b8bcd44d6ae31e5b0f263155a92725b0f456063d6173f29e3573518f0fab8cdb389d2deb9242b58593111d57b3453d2ab51416fae6072b29e17b132c40e334388cdd781c4e6b63342eae498ac40e9505d5c996ae31cb7cfc8e96f17e45d8f5b9fe9c4152656e4e455216fd5d6a2d445c0e328c75aba48edbece38c439859cb7c5cc94485bf1581cec44e624c4738b55ccee3a16b511bf391be1aec72cdb4639be8f17f9dc164242c909be2170f5fe2cb9ae442db221d73630b99fcee4f47)))))),
(b 92
(b 172
(b 170
(k 0x2f45f8a54bb0c25d7ed138c2949761852afe8e395c636465c3cc590b52d1d3b01e7444d86858b548d1342ea64ac295875352e1e32c9fc0e762fd314fc5fc2e8e692ce31cbe92f856189928eb1226a5346b643c5695358d1e17831654b9471475496c58a2c98a5d7e2b59225d7a42d6a831324eda266e5ecd)
(k 0x5b0fe5314211ecaa2a4c0dcb6a314661872d1c86d944b94715e20d2f1515f0b0d1b1937a3c36ea9314a09c33a955e5745e9373ad1d2ec310651cd65d85357bad7f6129a26e72a5c72a8f0a1fc8383bc2a5c3e99b83a0eea41c91b64b4d2cc8cbe8a1fdd73130a36489d14cc8bd3fdd5254192515e2bf6a0feaf19c5bce915c2906a50fe6155ed9618dab0d460af51ccebf75d2456c4bcddda6c8d123c5dd6c2f4b176cdd49ba95b2b65b16a97142224b531eb616c979bdd526365464bc239ec5ea629715e2b24776a9423b658617a26e474b95ebf75c44ad92bb28ed12e4ad4b531374baf4a5b444fd4b7694d95cbe222cf5f0bd5895ba3cfcadcec56d4976cbca38d1d189725e51d2f755f4ee51e973729697cae2a3b46394b532062ed4b47859371035fb4458d1ca3cbe4701))
(b 157
(k 0x92a44c48a9bb6d2256d98a859cae8227e91282ad92d54a2915998a0afe5640c998a55098e5a6ab672d32b16933cfe5b611762fd062ed464bc6cc54b5cb68a2b4495caa5192d9618912ed6675d246c8bd17b4d8b94d1c7771665958f3f5064a16b172676718f3f96871d95691c661d042f450b0dda5fd265e17f7f17ab395c444957a36a9f2ea7f0c2c45da976189718e4192f8511756e5546494bac445aaed6612353146ad0b3a4aeeaa2cc51913598a3176b31be64978d9c38a4d3eee5d68f511ce2cc64a8c97aefc228eab69a28b316abf75cc430d6651d6a9882d4d252afcbd2c239c51e82d9a9a92959d68a1a42c57f5b18ea3b0ca3cc52256c6388557b0ce30adc0d7f47569311eca5ac4a28b3a493142e82c338e2327)
(b 187
(k 0x149176868cb968bb1774998c4cb08b3a4850b1c97d265a3649fd2ca5a1c3669377296346b35316a2ed7eeb16a3ad62cb29e54d232f98c8c80931a2949759fe2854a1d499ad5a240c99ddc5243f5894952d4ca4cbd863fd764c4aac0c99a62a55ec54ad96128a5f6f24c70a156b75318ba9d24516773f918a9ac61a20e1727)
(b 167
(k 0x1032b24deee6cc99d6d45a9b445266263c96ddc719d46c93159b46a6262c71869915a54d8e750c79bb2cebac84c592d98abfc49422acd6a17f0322a216aacd325324946396118f455ad9d03468c724b77089ddea73718f032d56245498a4f530aacc567494ac59c95a33b04564895b34142cdac9538aad50216acd2ecaca0e5569295d145abad1a15e42b35321d65f36475accbb28ac73544c5664ee932b689c72f)
(k 0x2c44692758a44eb1621a493d6493ac66e75d449b89bc96a234488cad1318388c5e8211192b1dfe2fc5ecdc54b44509451431146902ed186a597b54bb9499692f9389dd26624dc292b375b44988bd75cec296832f8b8bbc94988c32eed1c48d9a49c7533365dd622cc98a9431e4ab1a99310d37d38dfe6ac8bd6c4bcc4b0917618af75857c5d66a2ddda34114f5deca344a1167bbc5c68d6e82294e329e31b73bbb46932f8892b858a2e246c8d96183ab668a2bdd7492ee75ac25de925e69a25f89a2c44a28eb3f9b5187754bcc454ea2a689b8cdadd44a9d17122f69226eedacc062b332929295b4be4e8585ebac96a4e92cee2e54d55494a2a022fe93330bfa4cbe2b03)))))
(b 112
(k 0x43c4a4ce9517acd19a21c94b66628f1625a5d63ae8224e5a44e6a33c51d270b26b1394a1a2c4365614ba449593b9a90ba3898c4d632993afc5190d5e893a55621a45aaf49d89586ac4ea22f3f22eb516a49d62771468716a24eb59bc35222ab2d1ddfa49c5a8cd24eb59da345ac3c147275aaf451851de66a2fe4eb194b1c49c9ac8d2243c63db45a9d7794385ab1e1ab3)
(b 102
(b 98
(k 0x44c9ac445d6270f263230ed3e868abe464c61e42e8f21117257119982d60333a897548e62247352a60fe4731446d23444c9a2ed08d3789f266d14cabc4888d379334caf6928716a27695da6aa45c8bd5451e6701a09232470116a24769aade66a4bd0f8889516a2d468ac47eff28e58bb4978b14ca84a894787af66297)
(b 104
(k 0x4d49ac8ca8a8297c5c85888a4c56cae1e4d6476916aa69518892ba09232c68b94780de66a44cbaa0ca3c0450cd662970cf4f90f478a54193509568c5c4ccbc4189957a94ce4ec67c3c57a9444d9ed143d246892fa0897c468a21620d33791a25e62a2653b8bd8468c466ae30d528ae3238d238ced3323b52f3b4bd3251c4ac4c2d68f4b10b76c0d620fab10e391a26992d5a244c3b458c4e9a7d21e4491398a6449ad4a192b87949a3c2d4b29)
(k 0x17b4b2527f07f9495527f7545d2eed2ea4bd0e4be524a52e8f29643e2e5265e23c9fa94c2858d7d5a47d2ca5cbe5252c8595f588835eca438e66306530f72841b45895244ae5f2966c44898979088f29697c442567f0b948a4c54a4c844869648485d1d4b297294724640e8e8705a6434ba3a5c5885ac0e7642d4ba3ca55a17aaf0bd6085a9fe5f2924214281979035ea5d9b01)))
(b 117
(k 0x2d22c65323246c9162bf165a48bf809012228ba5ebf3ed345e88763933224688d14f92954cbd175fcc44f852ca4ee284a4ac4445024ad06a547892ac420e1ea57284a516750f6a12524a4bed115248e06b1162bd5f94f1622c61a2fc944a61f0325f1763b0c45e062ac57a0455af65ecd)
(b 147
(b 110
(k 0x9f24e4967ead21ab51532f27e1fccd0feb58696990af449d21a2b44869599190d9296990ac49393f7192712dbbad4a2b0e1b0f10bbc90bc88cd15e5161f0b29e6694f6194743e165917a28b0b58a3eda484a9c2c5a87f61a42bd9b95d25e2ff0ac33353f42e4f29)
(k 0x9492947b0c4fd6215ac341b6468b34948c35e8af4a82be5254ddab16c845962c11875351ca394d908878baf55a4a44a6428112ba4b4497a2ebd66c04345c638e8a42ca2c3e564ed015062e38c38e47510e391a03358a9472c3652db69968d92b6eb1855ecbc75c3c998bd9ac5c58c8d2b42e925449bc2ca995d85857dd49f953768d1959f722216e3276992c686af66f6127654e6e27f5d1634cd3c52cae1e12769868b191db4a394520e7e919458794728b0f28ab185d265214748d8421741ad887a452f7928ea2d2430e1e2b66a2968f0d19a1d5862cf0f7692f43e5666cb11630da3ca64ebf06b419b524f51494908839b947569d7794b9212462f4478bdbcd564297b48c3107451624ae8a126b5b6afe1a15ec12a2d114a5e8af4c91a688c6b053e6b2423bac4a38b50ef5341866d4c5a99b214f9fe92b3))
(b 157
(b 110
(k 0x256ad262570ab6c9a49f9172cb25618891416488b56c9616e324a24e5a51e4e2b74724ab15a8a2c9d870d16249c54d635b1625dceb3f459411334fd62d914f58b06161a434df453db25d64ab15a8a916ac10b560840ad5b2931264798211f6d92ac58729)
(k 0x252c30b1a9bb4b49554b95d948b144861b64fe8f17a3044bb0cee33cbd15a0fe8f3b8b3ca506c3768ad0d24c58729162252b161a0db32712a2be7e1276361852cfd7a16a7f12697b244b8832528fa588f15f29106974988f3fb0dda59c57ad495c2c4b83b9ed2624e9758b24252773f8931295aa0c50526774bb0db311192304a8b253ea38cf2164c6a277179a990baa951888c393a5d0d588b52562f4c34193f531314bbf44f848d258711262eb3f8a089f24369aa97993a5d0d49acc568ea30471c9c95ca61639c34b65174a856cacaf5291524eff14b3492752d1d6a4fca4cc49d89798c8c52caf2d296619475a8979894b85c9c5294f12b337698229eeda5ca562504ad9b5b2ca4e6cb44be82968366ce990ad6c84752b0cb3ad6536d2d2515c659497b0e53110ea5a895297612a6d9ad94528b2985c9d26bf))
(b 97
(b 172
(k 0xa994783c84a38a528347618b55eb9420cea202444a9c9cee9712727f014ba3eb227f11a5965106c305b5785f17a8f4bc064aed2164fc9393fafb0dda23e2630c61c9ca9a3e8ed90b59f93f7195b898830a13ac2e8e2550b277130db4760860b8c93927418adc560347a595b14a5261753093c4ea642e7eed2629f8750ea919188b8993f14a23eeb5385d1db2bf28e48476ad6964cca9d6c89991859ac2ae8e54e16e50d6126ed3f8675fc9c9882a8eb5385a3db222c61d1c90ad42ac2d8224cb50fec306e404be0def28b1654588b1ba3e4ac7)
(k 0x4548a937939dc6c953808a8c56222bb155f921598bf2624c62a4c6424966e83242fd242eb0b61adb21a3157694159c46f2454b3aca5c4de6250553889012aea3b64a38c1b094728f536cafe2a85d24768bd88852c557e2172563b8c9287726b012a72728e8f6c9277289da5c7190d28ae3a989aa5dfe15c9fb8ca7d268ee70757f9490da5256a91a3b657e4d4acb644785f71c958e2172126218f539a868a0d0ba49dc51c68c8662244689553254d869714d9dc356723))
(k 0xc316ac721ab312a2d57e30d66992b254db210acd598b51b36919a5aa358e5fcbc618d9938d95992515926e6f56cfc97b0c4d50eb5639691274bad57eff15e3364e33454b0c1fed21ddb21dd12b5639290e63ad2ea12d249d2e94ad57e075de6aa9712f6943566d1))))))))⟩,
⟨(b 136
(b 167
(b 193
(k 0x12509d9592180b4d5911630e572927a2ed2a166493b8a12e850b4e022a49ba545d8bf4ae44419dc34e425d34e7c9795bc68a2e5d3314594e4d6f958d324a15ed32faa8a6c94c8da6e231c98acc598695db4c5dd26434f3368685fd6745cf8c7d5454dfe966ee6610a2a45a73d1492e4c93a8b6f0ee487222ceab3309a216aa1d42ca76ff4bd39552977f9b81a58e2a60b9f2eb932662cc822a4f24a97f91262a89dc9799b92c0529dbcec539455d8af215661d4970aab350873996af2ed2a1745d997715142eacd522141a8bb16701174aa8118e0bf2f824aa2145a5102dc85d661901578cb5d82d32cb33657e59186288bb106b3398a4ca71230c90ace624a58e414ed8c578793e8bb4a8a9bf89705a2bcaa9912aa9b18b518e25d7e2dd66930bf4ca9d0b77)
(b 181
(k 0xd31013f4eb39fa654869b2e2e5dc2356f7fc98b72b634eee592ff37cfd44bf899b3ce45655bd3aef33063aef0a4a4d3bb89912acb1d62359659b385f8cbd5a7464d96959bd8c5f882aee2e848c325ea7739211053be153d15ea759d244a5864dd5e49d3763c944978e75ec64f6de53db797865eaecf2b)
(k 0xd304fd4b3e2fec74928a75c245fa6e08480e9d373e9372c35b8b9c71964cf7c75f0c758ebc789918a69ab9d4428394ecdec666c5fe9c4cd9469b2c42bae9f3529e32ca4e24b2a7cc7b1ca4a58bbb7a6e5bc5997755203212722cf395ce0e28b6795eccfa2ccbb13aeb27229e56166934502195ca69e4042eeaa41e72eb32641eae546f7378bcbc12ebb9a8bf29d0a25ca709782aed1a2ec191964d57651082aee6a814a85918e7520a71336390fa31c829c4438312624cba815a84289b578bb63945522fc9a869cd46249aec6184bcd5764d57e59abd3377)))
(b 161
(k 0x2eca0a43574bc26eab3712a24c2758f359b9fa097d74ef3931eb6cb18a9d9392eeaea794917e5dc465e30617e9b62cd4c18a7629355dd54c1ce66f3d2ae55e9a55c4ab2ca4aeca7bb888e6cb08bba0afc1a58b15af9610eb5d1d692d5cad95bd3d3cb8865d8742add9e7653ca489d5fbac29e831197ccca49612c3339d8c51d75d2828a95b9dccebe22341075ceebb33293214b6ae5549894eeb20e9331c83acc5f93db08bb2f6752752a1d4b5a758f359bc144d57e45496c84a4cd5764e480c85a703)
(b 181
(k 0x2562fe932f25f0d0a4d7d76305a7214942cca7b4e42adb2c4d4b19d61a1d443657373ad8a525773d1a634d764961234c4be92bb1495ea9e2b330c595853bac20d2e628bd53b0c27d824ae5ebb8a85392749afc2fb1e1a09f9592fa4aecb789d9bb1e4329196304ea7593594957938d30954e82dd8c4aa5ebf910c74e9495dbe4b192bb7b049b8b34fb9e424cd3d2562eecec139e2b05)
(k 0x4b483a5b11223271972509f4e6524a4e782c54a48b5cd4cbd4e0b2126e40d5314b5bc8ab16be4050d819a7164548a9048a9a49b81922a4121bbf4eade276075326e3229d40e436bb192132c4e9491772d436a703a7cac5dcbbca6224d44c56f5325254d76959097117640c818bb61945579f71659ca2cc6c75320a2a73d0ef31b1d7c2052e24e062fe0a0fc5ba4c84abc25c82bd5d949176bd1d70553dde2b330bf99a062a58a17f15177552032117e4857617e77629532572181997b33e91118a5dc84308972d685629b32436b819b3ad94999906ee4ad251a632c40ea66b968bb4a6032113394c469f2f))))
(b 154
(k 0x15d127b3c1cc72427d25e5fe6a486922ed1945d2f83b0c13f15659394d831e46c386bc48e8cb538cb86bac4954e26c3ac755e4e56f3ad96e7)
(b 130
(b 116
(b 172
(k 0x1312fc4c54e618a15f85f5acbc4c942618770ff2144d055192b2770553b041429d8a889a9c51c15822857e22aa7223055aa5c4593a4ac316268b5488b5391d17f1315d27c14aec8546cb)
(k 0x11751d7c609192c323a79238bce50d25658e468bc144e6468290545c4e667230c13ecdcbbe550245c2eb144bc16e22049595499c5ebf1516632c51ad6a627498ddc658b51975391a06e24dc82ddc7b8b365d4e9a46482acc51b16bf212b667cfa2069e5548bce48accd4e53c1475d40c844ec4d2b6589d15198abe4b1428162939167217bcbc60885272546bb130ee5187d5a95159c86462cc4be429d29621566b50b627c779c96795b05ee2d44b856eab235a898c8d668508591c4d4e28c48502c11661dc8eacca78982dace429d2a24e6b6a90758e8d21a6722042da7435a5c35a7e42b5659392425fb04576261ed0aa32ac658cba8aa44ad0aa7628a713ea3019409520bf5d5193353b045385d5187b4d8a31339a9ad2eb513a4752e1d5828bafcab2565563a576462475d998651979190ace0b3b))
(k 0x908939d93624caecedceb33f46187724cc52762cd86f78684e53b3b18245d669b0ee4ac4e53b3b59b9e0a9f2622931580813e932322228cbe45db21fc8ba05824349ec5d2f1512e4e646fd61859d744fd252f246c51495a86f10349519493152a83c15cea70c15189f3592b0999096c5aa4d662cc62cc491c1462a5f1d25e12ea7267394bc98c56ba435399ac5c48c95c161a2f52e2633b41e3b214d87729c8ea8c4f90d4d9234ad4e4ee3ac1035cee0ab5738a322b310f29b152b325a4e6462ec5da6c5ea5c95a7e2af161b2c9893b82949292a727b398a85d8e93513a48d2648cee4454f1507d95c7416b2b182a19189d88ca6020ef150172e8ae4be9220d4e9d08aaf67697142196bd12ea15189712ebd277134eca586bf))
(b 166
(b 116
(b 181
(b 107
(k 0xaf16e7b17697102205769d1861f5820f71742a8cb2842ca586a9106114309753aab07e4286b40851995529f)
(k 0xc116a752322cc59a3451b044ad46b5b78bf9c42d5474f999a70b7611712687d5ad3c3053663ec62cedf2b2c71d91b2c25e56608b0c1d324ad6a2d75653d3599935106a926a25e568d136458814bad646bb25e32d6e0cb51c8d662cca4cbd764d451b0c1d65eaf0393eacd3225c4b8794d9234fa3430e6201d3e9960814eac92d2cb796f65a972302caccfa174e34f5abdc4d57613d462468d34e4f0bf390bb4f5985b05b51ad44187951abc988c19588ba99c7b88b8c166abb0b6685ee476462d60ab33d8e70b6a31061dd46c10faaf08e8e8af0f7056a44e164828836a46e070e21e4a79c44e1e4722d2dacd3e4941dd665bc3bc8c95cdc73911fa4de4a646527b20b652528c96f91ce4918afc2865ace334f559a72ca5b29f3320267e9f192722195d2c8b3428811664ad965d4dc8c3e838cc76e42ca5869d))
(b 100
(k 0x2d44092f42a8c54e468d10a40d4257d1b6314611c979254da158a20d521fd4232cbbc0d6a692328e92380c5c348659a502608cb0d222ea703549434f)
(k 0x14f29e29f3191ddca78b314f95c0ca7b2e475326a2ee5e2bc8ea8c2b8a382acc82a62bb3d8b50b696acc9a88eb06ba2ccba23aaf5a8af98a8d96202c11232dacc8b8af3ea8d3e414a7cac8accc5d97780cbc5d98653d662639f978bb1769b196b3bbc8ee2810a212efe3de9e55e2e5266e44d2d1458aa4b334deee4ccb1903abcac4c74e574c8cc6c640eef2313b371313d923b8899c0d3e28d974fa98b7c0c48ccbaeddca98b8d4e0664dee5c57628d974f2671797d349ba6616641d972b19737b194b20b6344c40cccaa1744cabc98aec2862a21546c5349330bb8aa0d018b901a7d7c578f64c42be475d1035aa9e9f13e23b65aeb2d46624cb5d8b7cac96cdcb1c8c95cbc2d5ee315077712d24b015ad3d561fc51b2c576a625e93310a33ba7d8729)))
(k 0x2469f4049489d7bb0c5d929398a925494c055e62cb296f9489f8ccec5d88b22f0313bb7c6497ca427aed3e20c9d88397ca55f0161be41c6522bac718e51c149dacd5e2d45d82cebaf726a2cebb059dabc306dec37cb2c578c30930778ed160aaf20a4ed8ecb3a8b3276f922ecb15f9592b9196b57e6e2bcc70cab39dc153ee7))
(b 126
(k 0x27c4186b8889391820e93452ee5de5f11818ab23a474de5253e4e5574511da2a4e0aaf0abae8af16591a7cab4e93910654cd6af8189712e751063069d2ea76ab62b4c828ab3a895ad53e2d45597d57cd49593b8ea8da6cb)
(b 116
(b 181
(k 0x28c5791d51b2c928c31766311aab4b98257519257556593c5d86188d51d859644d0a31494a7465a5232e324f9593513e17e6a5547e32d3212e3931a8c4d7325752e27aae0b911823148625e3227d06275861872f262995d85dcbc4e8de975595d1761c4c7352cf1913e12f5bc2b0d97390c632c65881609194b98d362026f22d7626482ad5560a94b9a44ad2e856182bd02630af45b2d46a7)
(k 0x13126f8b0c1102cb959359bd8ccf95b2734918335b18a7a594530a26582475976399959161ac9f44b9073ed8e6f830cb40e462632316b371f73e26f5912b3eb2c98c0f1656498a9c548a34eb2c5086999c0ec75326e51535103a296351cccc28cb53cdd5e26c8ea8c4d5472313565cde0a11acb89ddc2deaa5c495b0656e53b33e8bb0fb5544eef2f0a79b88197840a84bb2c64be72a7998852ca9d2ec514aad2706a7919312e228d5f332af39818a36583188151a9c2fcd60b17))
(k 0xc31462fc5dc5d3610b2922ebb1ee4bcd2b780925126c113e08549a7e761ef0d98a5d172ba12f615e89f899319c89b95b2d86f1))))))),
⟨(b 97
(b 116
(b 99
(k 0x4551d23a455f6446764cc5f4769e5cc4a6b27d246fb2534f2fe636e61ef2e4471e48e9b3b34ce42935da7a62103572a3292f731919395948fca4a79579dd463a48c4dea33b8acac9487fd985f207b348969052a39d9292527da788f0fe48d7e5c5964c51e3b22a4c51e20cfe6317e4552e1f546d724623d9629f5b23b77a8a7cb603fdde9a545463b2521fe622062a630c64e69a636129f34935065adc76a922a2bb954798c418914bb5c9b2125229c5585b3d8def24a45185f41d24a7c451e20c94cac7f106b79b899c445551f1505faa8a741a0498adc23d072922a63e5309318911354894f2472b469f4a7a6e890c6a76b8428e48acdd3eaf)
(k 0x5c436597390cb46b8c9886cb2cfb2113a48895cc521bb9157da7675054b0eee7d878ae44e92b8abeceb471724ec9089cc44cb4f28eb94ecdc468b911afb9c85795356cae6230c4ea0c57ae4a78a898abc30d1ae38886906257657310aea765220e62c390c0c71890ca57e4ee2a4ae62262b7262690e388d3c67cec598a39b662b95385cd5c9cced4f789152232948c91c845c99f91921999bf571c6536724c6468a93190c0cfa5ecbdcc4719a99ca9cab89c99ef6b916d17f31abcac95c7c5c939958bce6c6bc8e8e29cb5ae6071517b9ca671d7da1494842cc4afae9232233b9c939212af27e69122214dab92622ddc77710a55e7244442ebdc65249cc455f3b5387f13b95a8c7190340a4586c5))
(b 141
(k 0x2e4c0a9c4b97e51c81ab54f15266454ca27cb922aa730299afd0b1d14e29c539d68e4ac95c8d158191f9b8a18e94f2421b450a063a1eeba2053ebf26256c9ccf62a3c63e272638ea9d6acb16e2dc42ae662524a48bda4652252b98aa1465a4654ca4a0e425262ab55f95922b2928f3153b5c958cb949c62d42f747948b59cbf49e92b9cb2ce3918e34ae42df)
(b 126
(k 0x13118ad92464ed8a5b895893488b75cb15b251cbbd5d336bc745382bd4f3114f39918bf9095b27331888a70478e47653ad49588f5c92108bcba8676c58eb2c27d4e2e59623a8f11d48952a714188981277518ea2d8ae3)
(k 0x1295aafccf07d888a17888aa22b553b2c718e314ecb1392fb7e2a32e22c50855393d31484a9d962d432e56a76b8cb2eec52d5112af1f6ccc46c8a76b881c545789171b143a86d62b2c5690ad79d8a717f1d0ee213150c25b9c8a3a74da315e6cb27e55d8ad91479589dd5d0ad798ae44c4c5948bfa3895c8cef256fd0bfb892b9dc55be4c4b8a77156792317a3665651c5acacd3772467d2e494a3e8ed3cac97f2bb2b8a84a52ebd888b58eced964f4628dfa2c8c2e9be1bf6d0c5aecf67715252244999fe7711475c6c32622cc9891d1773384d4bca56abf488b75357255c65122c511d2eebf94ad5b24c435e621fd6f1d678c31662fe9e4e5b21d494bcd73312ae5dcea2e58a5ac75961871d718d717f1513ecb0cb8a9f4488815a9965b5497185d8ab0dbf21))))
(b 103
(b 141
(k 0x172cb1ae42451b2e7aa71b766c748e8b91b71d17e38d9a9d1ae635b6475c6a791a140f6935f8a7040ace46a319a48d4f150d248d0248cfabf658bf0faa76bad4296a794848decaee0c3ad2e462ed9e14f236b8275724e54f1509d34c8c5cafd97470b9658a72bf391af2914b94b6c4f5b6e391931262b91b73d2ba27b5d6d9456ba9e2b03)
(b 161
(k 0x4cc5ee2b2329233672215656f88eb6e6675293771065eccfd7c526bb779e8afc7e464e47eb6ccd99b14a68e31c65ae72cb36e0f47)
(b 166
(k 0x66c54668b8b2d87291aeb32074919a30d0aa38915ac745d8cd62a064eca3a6c51e72b965cc46c85fb0d96196c37189cad62adf)
(k 0x1aea71a95ac62b8e52db16a29c9eb2cea326db628418a7a5b6e07151ae5dd4e206cb788b527a25e92916dc8c6ca723bc9d252c517f471b7038a9772a2c58f94b25620d669133c53b5c5993b53b2e47311b66285fb34a58a77eb6e4613acd8a8f11e685196276524a62a91cdc7199f6db1494929292db8891129e2b039d9234e4851de35e2a10b4b91d1c3be9652e4669e76c509dc56964ec9dc8d964559f0398ae45257e245de4f45cb8c5cb6e461c494d241edc73d8a888dc4a38af106db28ecb94c54958cd8ebbc2529113ab96d8aeae59723988a7252df16acb2671f266a3c769e63462a92db0bf1e341c6b2c42b8c9b87b628972e3972ce9d13a1779f3db165214f114c471cf607151159e937091c9c0d4b9495398a9323177a5c7676c3))))
(b 73
(b 107
(k 0x115123b6b9c4f55e52ccdd5e573126266e56b585f99b85b9c843492924648cd3731cf3d262a75788aa47311d38aa4648e8a475ce6995929252692928316ad91a640cd32b0e7a8c76437716e215ce614adcf448da7735785bc0cb9f1e7248c8fd14bf94bbb95f2ea4f6ef9babcc65648c4a6e7772e66fc0ca891dad84762b5b23e6922b2bbbd5e42911a630e523c4536e6d39c92927e5389ea4db60be9f6f93d29d96af0c6d549fce6e655e56d38a98514e831df3d88933272852af2b2562677d15c9c951509ed96e730e3a4a48a939293292fdcc8a95198cac5ab4e2b751abc76433b1b64f49eb6d5e32c42b64579848e88aa4eb64567a77b6c9e842e063acdaa8476af5b9089ed345aeaf5b2b73134e5aeaec3b367317)
(b 99
(k 0x48c3593b23b2b538a15fb2c4757e37d8222abf6b894c7c8ed549e9958ece4ab8f1843cdd5e464a6072b65bec5f9156f8df1be7540c948a5ca5972395b0c475de47448d3f3b23afb1bf4f13a4ec52767158195d9994b5ce46699c91f1964c6ae55ca296eef231de54e624ee730395b4c4ee2a60915222bf6d92b17ec16b915222a127a8f9292ef3191acc9e9119d895c8c84c5662a7659290a39c9737794f94c444e89ccee064a441b7caab2f0a206d753a57151e24ec94ddcbe4554e55cbfbecabdde572369abc206915f9b21772317eb7668af5548f1577dc74ae92b98a3abf6588d48c579774ece2456e654531958a3146546ef294c69f032664c45fca6ba40c98d3ea253c8acee7227455e3b232f33322a1c547033489ca8caac555ecb6993b1474f05b69b2c578a335d961225de9ec35fca49c92b69c55bf21)
(k 0x1aa1176177211849116ea1668af4f45dccc33d772356850afc50bcc4eb645d8ef9d86daedf663c9ee0c8adce2ead3ad5c99a9e535f66c8b323a45e6739668ef1264e54e77ab42ddf66f8d3539decdaba14908c35092b05590a7491a15822579f2573b3ed5b371398888d14f157d8af1a7394ac5f895a8da7213e8cf18688b6c8a861cec71b994e4c45fdf6576ef2395b4d5b03)))
(b 107
(k 0x1c6d31518ec8469833abe622ddce206b590894de429b57d4b0c5394b2135d579465ab4c578bdc754640d6b2124221e3a4c471a9c29c71deeaf1d91b9eee6923a27c9ca9caf1c8578e68a19c5be6c425a66916e519891f0a3ddeaf1d0aab6cd323739731264756f7728624eae2dc2116e39bbe6c4c5a7b390a442e86dc8d6e4e491abe524b494bbca48a4a9dc6544a8ca5a72316b6c8e369c568a245231578ea2a307579199c67e565198853c749894d6d93928f316586d9ddc723738cb30c8aad642b91de474d929adf34cad8b9e6e7f4711d65c849f93f8eb8d1657ca68d9579c65d1c6b761893126cb4cc65cfc5b8af698af65ce4489a945893cf8afc54ef9f90a48cafc54afbbcdae3538475a75534e56e7eabce4e32459b17)
(b 99
(k 0x5346bc0c6591d172cb73a4c618c16f8a7252b36590929eef698cb47c98c8cac95a4a5731126263e52b3222df123489315ca9daeaf1720d618e2afb65899d3494ecd1d0d22e703d9c8c18d5f1569ce498a3a1a62a6cf56123532a665c69e6df757263779193128b5381cac5d8d723c9c8878eacd961af296f8b92725deae55e468a8af23b4f6bb2c1aca7a8e52df2624e494d250e5445ccfa4b69f29519516b9518ac0da721)
(b 147
(k 0x122c31961fdb6454b99f4fb2724c6434f69b049595515e4c6564c673231dea396b9caab15149a8c85a64446998398c8c55613156585562ad3445aeb9)
(b 187
(k 0x32c122bb0d2c38ba74948795393f77891618c1c54989313072310f7c6545d62b2922d4d964c46589339d4e04f7c778ef22ea7cda45536b93930c4554e246a7988e78eb2c8a94e4a5ded312634d311cf1d53b5cea12248d3ad30b3538a7619316b9150ab923a4c5b62e45ca9da6ad2ee48df64ce2e1a6fb2e43bdae2e596145be32c5cb6c6db7c54b4c43df27ead2a923246933bc91b7d0ac1)
(k 0xe71338ec5cd9111578cb15f237384d48e8a19a9d8bae45d8bb0d21a62e9d6c9170a161a43831262ddc632e435b0a0d754733668911c645c90bed7634c34a44485e65ae73175bb3434c49b3706ad12b7d8fd272cb9e81a49ac1c5dde1fb8399977196669af9b1fa34ca7a4a3a98e0e46b93ad5c6094f2664cddf176689d1b7234cc7797b9195399b35720e3498a79984e646b714f156f88bb0ddecd1c638d2648e6635c4c4b6cd77ae6ae85)))))))),
(b 172
(b 187
(b 146
(k 0x12f15a2c2ef18b2f6192f09124f7b77ab57edd1ba13cbda2d8adf17b5795b6188b5fb645a9415396f29cb883bdbe82b713a376debf78b445f8b1142bf3153e1674fa75662e49cabc62a7ee2cf0fe2cc5cdb6de724a7da4b6dbd6ad7)
(k 0x15b24c3bebac333cadb5cb8a42ae95d2cf2dbc85fd745fa7235f022feba2756b79ad8b107552b0460516cb0b565b5eda22c3be7ca8dec96dc477d758adf10e2d5ba32dd64b522b3059b7e2619f5b282b31be68d42628e3ad83b89d2d98d6cbd4df59e057e2ccb6865b66f6df9687318a32d1ea318644dba2fdb224457ad596b30d95fb7ddf3d15d7a8e31ba2cec6a3b99452c7813035d13a6054a6055a21e6c44d5a6073eb11351eb5d898b3b1b657e2fcb1a2c5fe643657eb316638c6ee6c71ac44cb657f5d778bf34b4516659f03631b62b4cd90c53b657f5d6bc9c6f8df6e8dd1136e8a8d4d9f81588a2a1ca28adc09dc9eacc6e8b7cf59e9f2263471f5d5f94111f7118161a7cb3afc6eb6e5af1))
(b 173
(b 207
(k 0xb1d0ca2c04a2e1458c6187d3d9cd7f3d25e67460687110936dcf57e35ccf3460232cb2941b0afc58b7c505870131e574c3b76be54c5ab765f3d4785fa74c7951b998fa1c44759416b89d67c045a57e37563c0cf567a318f2a3d9a1af2163afd955117e63f1741888c7d0cc798fa0e8ec257ccdd16021732f0fab19656ed7e7ac5151c29611c632d7f652cb511d63ac5fb0ecb412e739888dd0cfb2bd4458bf518a0d7c5fd4d66ef9e9791bb3d19a595d657dc62cdaf411c75119a2bdd62fdaf4580e44678498cd51b2cb2a82d71aecf888cb60435c65e3e862c683115984eb342d6cac52e42bd8a33d2231572b1196d76f99115eeb18ae3222df16381b5c27f02cf80db4708b5126db162dd5f9430b958a759e19f6316edd628629f4a99733ea74b1e2c5bb75a2f1)
(k 0x37f6b3576734f9f3565974e2db410bfaed16d61a4892c7032c567a9c4c598c56c963b08c0d8d39a8858d0468c4ea62c43173eada1e3cc796d24f8130f652075db59871623346ee7e8b5db98c9ae6ce2e451a745c8ae866bbcba9d3770f9715d4e86cd3b87f3ac466b8f03a9cbc5f99f14162d8d4667ca8d4c646c644edb4124a5b569cf8b2b16c743c08d11a39717e547569d0bfcfac4a0b16ba27456ac4a9880b15bb87282449013cf6562d8e735f))
(b 185
(k 0x2b437dbab50b36ea036f0b55cabe4969e2cc6dbc461c06dea11b6598b50c9d956b2f2a22ff0e51d3ca9965cf8b56e9736f6fc845f8c35689d1af6d5c88f15f110fabf628d71dec525e5a55a30f02186ad29e9d126c5b7afcfe15abf2dedf51b8c6c832d1b9ba78b33171e254b2b14c7903323a5c2a8c629033154381af8db2cf4d2ca59cb3e44b77134f6b2cad1981d69b91be2cd8ba916550aff0a406e35f1723bdb21478533e4962e3edf632e680983b39652ca32d1add2025cecba71be4057353b796f16fb9d8f1e2ca586022ded96fb76be3845ab0c588afe1d3acf038566b56fb2e9f39)
(b 175
(k 0x594a8c9cac901a8880ece9a68c48ecc62a26dd9edbc5c9d367127898dd20258db6a224567a095d9edac9c858ba46dab4b5d993d1624e626404b6bbede9d2026bba49cad57232eb527ab140dbb530b6dbc59ea6220b159c45ba2bb2715f7117f21a295d15d88b8e8256489db46f99bb30b56f98add9cdcc5f8e3808df0c5b6b8e821868530ad9196569395a9856cecd222cab12b457aa3714842d5be0b56fdbd8b396ed6c4056a4054227458925adad4bc93abf90881bc4cf18719badad726df9c89d37cbdae4c3afc808d75fab5c74f)
(k 0x1412c2376deb10e3614b19e903b38b3b76debf1622c57e62c64461bc7033d5855bc38b72fc6bae6ce645675b6df65172172e15f96d6b93d16627d9ea558e3c2a6721f78e40c66ba7162b5bb732da2cc59afccb0a149d7e2fcb7e4566c39ebbcb695313b115c98527b910d788d6d7e534b4cb5351af6d09d669b73d598c1b049e833ac458a4722336da57eb69d07a23d0675922a56f8e11629e89f96b3cb7b6c2765a59429d86992df535fb45e34f)))))
(b 175
(b 130
(k 0x29b1d16e2e32bb791dbdd24a0c048e866ade9238e035111114f4995986678f11ae2a29fa4a024ad4eb3688af256d1222dd2b6e362c0c8e8b56185acad9a5242be92406a32b156e362bbca894644dde0ec629ac7785cdc68eb3968b3365ae314535670315eacbbcadcb622cb0e3a08b5518bcdc65a2d457ae5ae2be912e411f4b58a741f562b5618b9256b52759a28c4865acb28224e5aaf2dd8adf)
(b 186
(k 0x3a4938a4ab493b3433692c55fbd49e8a4a9cb7256bf68bc45b8b7628bf15a5c5872b6e89318ab713ac309d61a22af66bbc5f8f517f21a49039e8b97482cd86335eb2b77b6c9386325701172cd16a10ef2292d149afc88acc1f65651e4ea7818b90af88caca3c9dded70872c4ef2cabf618af2fe4253c3e9d495d04bfafdaedf)
(b 193
(k 0x37c5940c61ba461ab47784916d49a76064d4a4925d2cd0c36f8b1748bf0b15fb2d6a30d5a2969d0723bd6a2dd5b031c6082e377ba59bb316a40492abee23a492ab5c62fce91aedf9091122222387bcc0c80cf46fd6e724768f4f1ae51dde1de91658cb16e36c61b35de23ab32fd965d0b7678b765ac53a30cdb14793b5c6dcf55a28c245496d92777b0c93b2c7189f8986da0d13bc94ba394d15f49b7b5dd2b908f6f8b96b8b31aedf6589f3bc48b7c2449b0309126ac57e2cd1a525a22debf14929ae35fbbd5add)
(b 158
(k 0xd71b70325acb2b6296d78194d77824d726d566d7172cb141969416bb7c35e5a2ce9aefb8abc4896f5f891668a6bbd72336062b6d70cd49bbd5a2b4aeae5d240458889bb97f6ed6cb79815894d77d0cb292777d2d8ae320617766bbee61725becac30bf2e5af032de669655fbbe9229303a08a6dbe7a5046bab6b7130b9b285aa464a52e6a1af4b2e2316be2d5af6f2e2595af03a096517ef530e506df5f9ecacb8973ac973af8df5e5d238cacb7cafb2d2b29e2fdc65cd974b8194d9e8cb197b31716fd3c818e36f8c565b76b739)
(k 0x57c126bf6d8bf7192b0fabf49daf032426b8b96d92771ba4a5861dec53ee6e38e8c389bbc7a890a4c90b0db63a495bbd9a38c4aeeec31433c90161b5c58b143cb44fa3e4b98a4d0656bf1de4f586b11f22833d1c70195b15ba4849e903a4dec90d0c30e92405af2b5c92b5b47a8bf30a2e566d71a2cf818b97486bd945f89d66c4ddf492061a2e989bc4b28c08c3a0d956e3772a315ea38cafd94688b974ded5b89cf4629715dcd234471b1471e7cfa2d52217149b2c49b8c749475ab5d731d2e2314b88f961b368227b41719496bc053f6f)))))
(b 166
(k 0x60cb7d0c7acac718e72debf3445fb8d5a3adb3470db669398e945939490aeeb056b5d5595a7c678b7cadaef512663eaa93b6d6635ca4d846bd2c938679be56a3a7416ad7a485885549b5e8e35e96ad2c235d39a9c4cc19476b9eb4f5fc0c2cd3a227275f91d0db599477cdbd3e16fa1d6dc229aa3cb4bdc75d6cb28a17f45a5945a38ebc192b25a65656b30a1ce57f5d287254993911ac519662aca952722ce8ab12de5165621e972db88478bfadce449d7e30ca7afea6911f255d7f4525aeb528833ac5fb85aedf0cd2e6df9c93920ca9d84315bf450b96d9aeada59531be65ae4b0a0c24edb61ab68ee9)
(b 178
(k 0x13d2a74b0d781cb474865dfcbf8ad74d4e962fc74d4e8f272fa376223d4245eb6b2235f6594533eeb32e8e36465d7e7a5dc93d1cbb977b58d7b385cb5cbbb36af130a5889534edfe072b)
(b 184
(b 173
(k 0x63cb0c4cc99b25ff1e59e26df2861f4c6acd4965c60aef67898751bea517e2e5aea4c4efe0d788a546fa945ca34528e31aeebb1ab71f0317e196346077fb586fc4459993b8baf1f512ee59e26584b1d4f1f3d166b1b465dcddcd8df2cf1e30c9ea2c36e7a516026feb42b6ca37eab990efaa827f2b3dd6acc1678f77d256e3ac618c3b2c0480d447c8dd186cd80866c0466d5566ef12d659136196edfb884eb6c33461b6d5b0314644522cb1865f8dd2929159bbdea5dc59ab4234fa2b71eb91d6ef2da2d56d59b7daf6f28a2e5220b96da46de36c5c9ba2cd8b6f1ae38d8b9f568ad16e6b94aeb14a3d6de916cd1cb18bf13b136f95d54c6f99711a88c518ba544c88d2e7a2468e3649eab4375b65d4baacdde6fafc3644fac53acb17ed10b35f9014f85fbbdc2888b717f116f8dd2cb7175b16df5f)
(k 0x28c5fbe4b88a55f8e1b2b7c2736fc182bdbf71a18a4dbcc18df294adb5e22a4d3e272d1c61c6c31c6df8885fd7ea62c73d17fadb7e9725))
(k 0x30c81afcb18dd30389aeae23145fa1c6daac4388581b5c5fb76faad1de898d756883196b974d4c5f859b75de36456c0daf450b948a9254efe27ebe3bdb240d9f2061bac5cf98ba5c9caf891b7cf55a2dedd0b35fb668b2b))))))⟩⟩⟩⟩,
⟨⟨⟨(b 112
(b 116
(b 127
(k 0x27226ce32124e44ec23469e5c8e2791399d9058688b1d61ad564d90c9cb0e423142ebdcb98986d2b66b85cb43a95b859835c8af29e8b116e715e225723e8333baac2344599c4b94cfa22ceec3ac8ab2aa53de27333ac3968772e41ad724582845d3c17c2d372312e242977596114ab959438a45161a4b0b8cb09dc90bac9f1c638f3a8b619215d93712f6118af74dc548587da784f216c509a8912226e4d1ab0b3e9139d2288909ae3ad83e9a4294fb4f978e30fa25cd26a87571b0c9b9b72686982ad4e2a3)
(b 157
(k 0x2341bcadd3db29dd1ca794f9d94f16e779c8912733b27f1705d91d3e0a08b230d64ed474f9089108a811228d22e364ea996464e65a5d07190a8d8eb518e31e5231c43867157612f9b248d8fa72eef74093f1395593f51ec25f177a3b649695b9db1cbb963abbdcbac5161968b7ab9572464fbb9672732328e2764669b18a69a75bc8e2e133392a64e4bf6113a59c17e9cca2d672c7132719d8a989b2c8adb1cca4c5132313610e772b679268abd6cca1e4e33ba7b44316764167e4ee8e388979dc97e0462cb4b1d5dee13c8b8a398c549f8a3329479ccb5b216e7755c1e4cb3ba7a9467e4655eee586422ef239889cafc3ec8e9f0b)
(k 0x1c4909a56316b4f0d522a9d8989894f96c4c94b8c6187785bd485c844c78e5867f15a3a94a38add1cca56d6a1c4389d43b8a3934e2b54c89d22a1d70a711d74f10e30d3ab952ceca88f5898a8bd4aba1d2d908a79725558ef5918b727e98a04ad95b98a962b2f1ea59497c4c82921b2c5d4644c45bd4a3c865a22c9486ba791938bac316624e45ac162ef52323a77f2634fa391962c86764a49899d8cae24656e27461dc6772109b5d8776186f09bb4a2d8ef59191720b3b1163288ba04db95b1b7ade9c9f3b26d84484b3ce676174bd93e6e711175ab662ad1)))
(b 110
(k 0x9f186f9058cc676247311a3177c9170b1a9cc5ce86c248ba320ea2458ab161b8c48cee468cfd6ea642c58add762d428cada2e4631586b112d91b44a9c2e52f513626c62b0ec22d4468b11024562921242f95ad8522162c518691186af948f9162e77b9770f)
(b 104
(k 0x20ab503bbc586b1089a45e2a514a2962a9c8b9828914eca7b0e264162eeb2524a61a1ce4a61ab14c9152530d45d4ae312a0bb33e91a3c8c6295385c4d6242c51e531352a5ef52c2254de22cba949fa8596e1a43bd1c75c4c98c154b0f)
(k 0xf6913f4978e99dae442d86e51ea1d5c64be1a4345db8cb0bd45c93b7abf64e3ac818eb7a8e506611e2aeb3bda473a5c546270d98a6c8692911612a8b2989096d36eb2befd3d58a454489295dbd5ca2430f45cfd1d6f56c81167775cec9da344f9ea54c9fcedfa0f3192771575ba573052164c487c5c91c850b1d22772133a4471885c849ecedd33718521f612133d9dca4919234abf425f6590bdd8a26e4a52a4dcedca2450f6c93b276a525a10b48c8646254c59dba572f92122723a5fa959184561f05162256771312a48e123161e2de2a21dd6af9888726eaf21f130939489a4567b3b25a3e491ce67645487c4e629b6194722b3127739739371d642460bad2b3b1d64dc3e2e454a99039da948a8a50b7139dba572f1))))
(b 124
(b 110
(k 0x13b20a515eb2318a505a31720a48e5220b0f8b82c52a3ac8c8bc3cdf3f26e3fd7217f457392327c91c15a71909d9d85fa75fe504bf878851db271195fcdc3f87f48b1562c3)
(b 116
(k 0x52c646aafc52a5e43e2ebb1aa14b1574976c32864364e2fc9fc3e52416422ea18ac1b3ca52f8a8bf20abab0458d8218b159dd9c51be632232d1115b3c3e2e830fe2fe32232c55587491562de58611749d0f855d8c11da750757fb145d8c14cb44488bb6898ae94192f43c45b44e938dcc2345db464614b29a688ba944a58b0f9f851c143e94a43e2ebb4c87f12f291ff231f24fe2f0f618f92941fd86c52edd361043aeda2177234c89bca4429a323a690f9f8830d120a7f51b0429546bf0bf41582bb8c829576c114ad5618c3464619e44484f42c8dd34f10a9d8bb10b19186c57f8315fe5268f1909d9491517e7fa3b0d4a1132310591b14619532b32f1132151a95d2b9)
(k 0x30c9096ef90a56189b28a9574ae4948c38c89b87d81b0d627fafc103178793b22f2fa687f2ec52c1415f2349be48792958afd164844ed4a7caac1391752afe3258452aec4bd9497cf4174fe1627f3b842563613f5072710639c8ba96c23ac52ca67abf1299d84a55f6187be5862ac9da0c7e84aa45652ee923d67a9b23227c61bd4d3ae64630c7eaae42f92424dd730574b14608439053052a997689f0f957ba476c658ad1)))
(b 110
(k 0x53c94bc428d225fa1ae7094a7ec2159629e662d313f091235958627c9db0e324c5ce2d491b0c5b9059dc65a61864ec45a6c3cb0d3e94be4bb86fb88aacc56e9486b13a2dcfef90dee718637a5e763665a4ed46d387923187450d72943612d113112f98adc82aac4c52ec369bfc3a92f0d5898b4d4e46d12a690ac66248cff15b69adc6aab6b12262c669919238b9534ed091a717adb451625303146bb1a6b7075918b790ac56a22ed516154da234e5f23247292c58654c948d9a9b9616f5)
(b 116
(b 127
(b 175
(k 0xa51ea1e6623d686c51017ecdc3f6a652662a8d3c8089b7a8ab86c9c2e6cea18a8c06f64e7061d47fb16e7132924365b0f1065df3e2d434dde02215ee30c45986850ba60cd2b5a78c50d2b55cc8c90931618855b87d21f9326f7b56f0a28c52b14c2adcc328ebb8092331462ddc629f6e613ec515575a957315)
(k 0x12d09f154fc20d8b0f1659b85189bc155783918b587d644f88a2427d13a352429b91458c34cec91d3c9ad124248c94c4c48e6321ac9d586232672425d032d12ca87a7c485fa4055e1160aab6290f4849dc64808b9a5c54808ab157871435b15771acc8d6a970bb89885d2e1e244b3ae438d3e7643ca3c4c2e6a7490e259d722e69f3b3c8b922685e744eca9cb652c3d9c829058c90589a434521f5b1136191317691b39c54642c3d65b13297218089125a44e8e405c39dd9c7bd2e2aa51ea28d3e24705247215589b3d4118a508a1753e759caad8a27c8584591aad72484f11197e92357aacaa9316a89bc64a7c8e0a2d642a35b90f2c22aee2215aa4a673230d591c648c9371598cc8dfa28e632161be4868b716e792a2a3908b7262798c89cad47c95b98ade464848086b4ba444dce4c513eb920248d0ac2ade2ae7))
(b 136
(k 0x61c4c5b92f61c8c8592f13189c5442d4b21a393b1215acbe46bb1864bc61a7dfe21642c8b4752897c8da2c511a7f8b922e8b529170a389a9586d527644d47528a6c8c8b9bda257ca9c4c8acfc68c8d3305)
(b 145
(k 0x50c68c8c5856a3b6e63469e30c438c161d8430da34f3fc3c46582688892af21759570514f6891248e5e46453e33472ae4eec2a7c3d4abb25e1871352b548c84ed2ef1438f14f91911941a95d64bc91bc519558879942e9f480826a1ece912632f0915f92f80a9586c5)
(b 115
(k 0x16ec31b230c53d0f31a3aec98b149dc149ba4651e771916a22c45adc25e52c34e905091a6d83613370123245d6ad95d92f2ac9489dc8d164a5868ce9c61a5e651e245d876508a405873962c548993b8c8c1b060a4bcb097541ced1762bac30cea21d7625a456cf472632f2cf1720a51cb3c174e55e733b41841647172723e50659ce33b0b797bb6e624230626416cf3b1ceb3d1c1bd824ed6a1fc9cc5d8723b0891aec578a32c72398a2c8ac64990a55dad5b22dc4a4f2c31462850e1942ee9d822d56e20c71619fc558b79194616ad943aec4588b5b8a509a875aa269f0f)
(k 0xb51aa4ed8b172422858a9713962891c2c3aafdaaf904130b3ba3b045858a4c49cafc3a8f75dc54ee17e45506c5769aaa5129898215ee690d50b75fb6445b16264846a92dbaca616a5a391912e1d5830529e414829678cae53a21c43e9c9c8d257a0c57c058aa59d8b516b6751c59c59cef85528b3cecb3875a3e158229452d9e2e830ea51d4a51d6a7127e1832da3bdc5a8b59f96325a5ee9269e2aa5a3b641c5825f8b73289dc1441547215ad3c94c2e1e1a454662d511598bdc1826f528f7629865ac3e5eeb)))))
(k 0x28e48c91bf536b1122e70fe58845d1c4a516b1629055592122a2c60aaf5d93112ac15b913113859498cd1ca3a6498a26b116b2f13220b81529cf0f45d7eeb25e2e5d248caba843a94f94afe1e0c587be474aec53e521edfebf7889b14a2c489a95164bcfa74aec4192380891d4d364bdf25fb0dea4048bbd42e5eac30875d8b14d87fb160278abc6c90f828a580addd6d51364a6024a5da45c2388361b15762ec22e837a9055d92914ae91294188398b0d5ec57589f7393724660c16ba53710f0fb19018b82425d58c874f647611214fc058ac37c9291aa8729e62bf4ab2eca7a0211398a942530f82bb4e74aadde2d1))))),
(b 126
(b 152
(k 0x8896935a7ca49dd1d2925363a47459cde82a70b64a9195289923a29cd37d10e9f5a87b0999bae5b6294b5947a7a6452cadb2bf13211b396c8a3cddb6c10bf5c97727b9d2751d53b3c8e8a55388d729391393da9d6a5040cd4b472d29f38c8d14a24719132b54f89d46ce572cb27a5a446949a6ce6c655e8a9d8ab282cb4589cb2e325a9454f43d94949cedb614948cac526573b141d084ee3aa7a6a2c408bf14e699d8959eb6dc6c50cbab85fdaca5a7e8a18a7b29a2344f9eefb23b194ba09572931f9e871a143da75239b855eab1d30b3914e24c1850aaba9f921331d2728ea9cf77d0539d50a2158b6b0a79185aa9ca6ae6729f1495fb8e76cd)
(k 0x5cc8c66c4433d2650622a70f62668e88afc4e646679692a20d7514e57e5de824bd5f4926a2fed3112a288a9a8b0bf91b0d8a314abcf4538bf9c8a8a3c4eafe932366b8c9193b18b3da08b928f1917f032d612a408775bcf5c648d862e33d46a8ec5a4b6c53821dc69cd26a24e44e98a2c6e39ad264655596fd17e2ddb614ed91499db6c525b62937753b8ea223cb7113dda5edb9e8c30ef391719d88d9089395921a3845b15c75130a979472eae39dcf5961aebf17e6785fa9d8ae325e4ec53ae5c64ee8e24e56db2760eb2ba68e30eb3ba8a7a09f859cb2e471d))
(b 166
(b 152
(k 0xb90a59db2ca3b646085bc0dae3149da9455d1ab9659471472b6cd34608c12af356b8abcd5b24eca1a349f4d596b511a2d29f2829113ea510ec16b8b916f35172c1679a914b69658b916ea4cadb3192763042f66e9db2d724d5221af372c33b529b2cd)
(k 0x871718ca7c8bd1cc78fb2b985a39854f9b56166b610e5bc82da8ca6c8f2220684beec221c26bed7edf12b7d98618741b08b4b64a7b34a18c16f94f65a926bdacb497509f85172d72df498c8b916d81b2df74714a2d58a5853a668aee1428c599febb6d658d95bd1914f978a6dcd66b56fb0d7f2919a4a4275f62747d9f4c3b0b2c4e95165b357e2a44be52c31862a56e27546cd6fb8ca38cd918bb232d72d261672cb13a28f6915d61ca48bce5964ac8cd1db26bdb57efd1f655c38d373b668c3186c5a38a8cecab8b9d5d7f2f0ea30d6ecf176d718ae391897d4c29e9d5fb645bb5ce39496329b391722cc6296a9f0bd7e96ab7dacc9b8e7622cc9b347ebecc78bfb5ad65e6444ddc4d096ba685fa75f6b39cd44b5ca49d8abc5c6b673694c96961d1d971d))
(b 161
(b 180
(k 0x2bca3852d1c8d7db049e94729345b4b8c2f57228f1d5388d11a4cae43995d4daf49eb169a31420711a5c541336da3afc408bf29d7a62c8c4cd5df6274aba342349da3a4c4aabc2584ec54e648cbb2469722aa94d94713bb7c544c99738b732357af5e2cb14e29d8a29465becf1a38cb91b3c3ba061dd962dc5f8bfc768e772f54e3f4cba6b6465842d3ede2fca5a94a48a4afe3a9b17e5984ed2d4b792c255c5fa15376f7789d16fb28c7c56d74b2df4f0cb18b15b5d5e7a64d570a2a9d03632ae409d74cd2ca58e3b7cee46cd)
(k 0x1474bc9e93d61cb54125e29c658bd53cd6064bc9725aa79e8bf2d2cba38cd27abca9c6f95d17b3d6d8a766d2647152aa4466a48c6d66b4b19a3165f579e957103a5cd4b7aaea5c8e9232e82e31776f9b65a49a9416fb0c918c396b6d8a51caf6c94f2825a65a4d44dcf6e2a12762465e52e6ae366bbcaa853d254197955524bc94fa4b7c6195766bbe5afd2ae6167664ec64edc64b5710cb9dd54629495145b89133503579db8e7a18b4d264a5d141d67a0eac55cd5e8f1d))
(b 141
(b 124
(k 0x3ccbd1d24625e92db14e474a90b68eaf596e517a1b59e2724e65e5be3f3d2bb5711d46c8d96b912f818a9272b91425853abd65afc26e3a17a52d3b1514ea39e94b0a5b0e2b3d1474910a5853abf948a5af497a34932961ee5e9d08d6191d2973d5eb2e46cd14a4a58629452b0d9adf)
(b 120
(k 0x85095a35af0311abb2749193d27b234ad1acb13a45452cca2e53a40d2b474c89d03da5acc257294386391b7d1ac11025099513daa96391a851a4a449c8d0acd23a4a596253719e8475672d21281cacb5ca4b5955abcf51f34951293472972328f3d29729069cdac72b46b145393da38b313a1d50a25c9210aa712e2cd3a3734d2c8aa522e58afd13a2158a2cd764f60691a294951c8ec8c8e94ba4cf495915b59452fe8f29398a712f81d245992d5397f295786297481afd86bd)
(b 112
(k 0x5446bd04a3cd4a882e68f3578a221a9b0a2335538770ef7913a15ea3bca9e7b1513d518f18a94b1422cd7ae52d650542bfb888d0a55fb0d3529715959750e552d842968d60b7cb5bc4c0abb3da3ca42e4ee26c52d3a4550eb9276c517ae5888bd336c528f3b2ba1dd2e4d87757c54b08a95ca1de218f91b049199baba76c50af8897935ad5be4ec4ed4bb311151a744567b2f0c578a1d4e554b68bd57c8c15f2205d36294bea317ae51235aa1d662e4959154ea04275828a8b9a3a941f53e1ed3628e5d39af57f392aa978c52aa9322abd2df41142556e24ed7b2fa882f6d691d2e7a52ca5af65245420697232ae4ef1e52d3b8ad4656684cac544ed425b595b5b426556d8ad445e8c7a7eda2de2671f4bca94db18992ab159dc8e731d)
(k 0x14f1498ca94a2af52b2721eed631495dc586294b0dd45e5834ba3b7c3d8bdb8b344a54248e7228458d86bd4e54e2e4c5052cae9231672bf2222132ba48c19c88717a5ea7679291776d0899194781d2457c4458e92a76bc54949393064e697470f6813063da9443b0c5250e25e468d60895ca45ae97396286fa157116f5513591a52bd0b36289f6fce59a464bb2aab307b10e8d60b7daefd17a9e8bd91859cecb1971a58c12cb4b9c8b3a167652e5f23306526d62fd7b294f59b1d))))
(b 181
(b 106
(k 0x2853acb1cd81cb45c4fe6553e27d4f3d05a596bf9a96116b45778bd3222d65adf19aa714a2ba316ee2f7269bba8c98cbc8d754b5094b6fb8e7b150efb0bf4b489ecbdc653c9592b6fdb4b69036fd841bebd14ec5bb92b59cf5df412961762f5decd28adf4b871cf4a0bbd4b491835992d0b3aba84b7d8d13668a5718c5a38972e2b1d3459d164622a52ee2ef36c2f94b52b8e7a5b4a594b91a8f4d147ab947a5cf5971d)
(b 101
(k 0x579a4a387b82a0623a7b2de1ccda29d6a4396f23b4b5b9a58a52c9d08ed14f6c516ba5c14979238ac0d7adb055b147527229697924daa5538c520a7520a4be06bd6db3c308994e9393a94b598b7eee7a1d57622abd25f3917ae341646cd14a17aa79185aa9c8e8b6c74f623a7552d2e0a08753cd43b8bd53c5606d71b61a879bf879978553889e87182a9c13acd8294d5394778ce49e995a8939116b5c78b5dbc9cd5c49ad53e2a2a7105abad62a5368f1d3a94b2d31519ae328f1d29662e07395fc47453c56a32f528a394b9ac14b4c543d96fb59058a8a5a3c74c794d4f94d9a9698a897a3ce532cb)
(k 0x7122ad714ae5052d15c6c530a5dc828a78a8a7312b3bbaf5ae312a714e2aaa39c8a78ae1596b50a7679152de4d64659e8f3965bc4216462932f38d0227c52eaeb7a0777349411bf51524718b37796b14f1538c935d0a797b26255334b1e238d7e59a457a4f505177bed043bd4f151a98ad256adb)))
(b 186
(b 106
(k 0x11d22a0a38cdb652bf28efd2c227e3a4764617f4fb88a723225e46fd2c247453d86c627a9bb8bbd7a2fe26cd18a8c9495a8a52fc4a4696537157d242d65b6123229ec22d65741778bf25a4b67aef29e2a294a78a7abe537112d77d8cc2d1c5a8b5ca6932b7eb7c779410ef7917ebcca5be454a3bbe7a26c6cafc3b92e4adb2dfa485d13abf14b256b559bbe3adb14a3bc53ca57e6163a33491a3a7718a8f122a79e9290b76f14f72a7a5c62aa0d2c9492991bf5bee3)
(k 0x234a48778aa9cb316aaf2525a935a692922b498cafc3491d2924f63a694f94913ac120a58ece1a4979499edacce60c7edaea228b151a2ec4dd830503ba7583474c92952494903829d48289f1488d4ca7459b148a915279492c6fd3c87b5fa9d7adb13e2f57e465261239cafd4e5d9391495fd2c1857e4e62b3727b5726e4a6972382b344a57e4a48ad854e29c6da57298eb5c5aeee29c4bd4e1368d9eb14bf6d8a714a28e7b050bd539833ac8d9ae3))
(k 0x4b44650f492d2e31be32d46294509662a4a5a95becb7285d968e3166db3644ec6466a9d0313a2f6be13abd256b550b2c64eba8c94b5ab7d7f2919a32e8e5b63251c95afc94947a4cb5befd0bf1b72d94c745a8a6af42757b3d5991d23ae503ea857abf6593d226a165c59dbc9e983899832a6e3528b0a9c48afd7a4d5329d668a6983a4cb4b8cf4b88bd17ab5bb91f8cd0496899b79851c777586ba38c6c70b71a5ca5beef)))))))⟩,
⟨(b 97
(b 141
(k 0xc12b2fd2624a66e14f2995b2c9c854c0d0a1dcbaa166621656d30c1819be4ddfa5acab931262e52fccc7ecad9614a4e5becb71c84718d3baa7a524abcc70656455e62cb2b2e39095930699053945fa29d7ec110a57706e594c8c69931ac929659739e8718a969ca45fcc471cf67e19c5285b2edfc9ed5c2fd9669b065715)
(b 166
(b 106
(k 0x95a1498d3c719fa19731196fd2ed3437cee37dc60ee61ebf156993325b4d8ea94a0891989fab71c647491b2ca2262cb15b1d89865b4c65acd522cc528a559e0caec0d7f29)
(k 0x10515e4ad7ed915e364e75fb5cab913518d7b79099c94d266d773b4c424d242572167334554a254a56bb2c5659e33d6e39c4a686a4b645b882cde922c2a594b5d7e2e42dd730516e177292064530635e525352afc8283bcc4c29b6584392ecb244ac915be53cd6915c1933aca954d0775fca45fb5c48e630910a1a6ee62d2219460a169e2b4855c98f25715524a1c1d4a612264e441cc5ce4dc9bb9606106bf2c297ba8df20eb22933184915a71905bc75762bd8a2cc4dddc98d3ca791972a94ab94d79ae59623c498b7a89cf051ce39d731d6ba2c579b218285698bd1529535cd929e6c90942b4cd220a65226d73652219cb71399b8b781b2c468b342b4c3ab657299))
(b 126
(k 0x29c9cb4c4cdae7186bcc5a629495d3d971d1c613eb94745cb2e632314e5dc4ada731918bf14598b4e3335)
(b 176
(k 0x10314a57e07371df3f2ae2dc3ce9f75b588c994d39a45a74ea5c1c4c2e707230d336559998bf172d90b0cdcee618f35cb2c524ee35cc0981ba9dd7e4aea2d38c8b5abc20903a795e5ac53bcd4acb17e47448afd4ad72f6477665aeee5ad33a7922d3898cb2a2d391ca45789127379698bf17ec32e42be26cb22624552d3948d9af8a70b93bafc60d7e5dcb0a7c9fcd54ecf2f65d66e29c79dee26564a314ef39f889e5672cb27e2eb195f95f89b4d4a2bc26a94578d34888b196a752c4daf151ae2be2a2d7193ccaf0a127e778ca95962bc8c9dcc08cb8e8d71de337d1338caa5a709)
(k 0x4742a33f9193f3c65b15119529222b6c1183772e6296b6175ca91898850778ab0c48a64a75488cdb491bc6a32927a294959159eca5be47494a7f156c8d917e6908f61a448c9618a9598ea9454983096997523b2913328c2484b8c17f159fb642fe2a4263ad75cd1460842d65322baa57894d4b66a36432c65bc7038318569d6479cf49acb5862fca2ae43645bdd66a23c3b8f189b2c6c88581afc60e275194b4e324cca2ae4466261971361ca63b4f)))))
(b 103
(b 141
(k 0x5fb2c38d73211c635e3210b091974b0a2c18acac2fc9ac55962fdc66dc5c5f9b78b94bbf9cf252db4c878c558229dca13b3d0bb7f306c114e32a659723)
(b 161
(k 0x35c65ce465cc491862997631b74b98c548e8bf1bf69466721aecb98c8452db22d2bf1af1515f396585fb2dc735)
(k 0x3bc6cafcb4c745fc6465cd452e468a853c8e1242453b15c64cdb20b36dc75ae36c305bf234d4b09234a67b151b71d61d148c889b2c6cb94a5c8e5236465d7c65ca62a4a484b2c919235fc542d6d9778b19762a32c5fb665313578ef0cb5f9376bc646b96f1e74b95c548c97fa599e425ae2977f65c8d7252d0913714ee53bd962fdaf192f629f0e16965bce960c18185fe153acb9bc54b5a525ae2a2a494bbcb1ad7156591d67935166ef116cb26aa76bc4d4b310fd6c8b323a9b658bb11d899074d972cb37c2fdae4cc3666683a944e91d45ae5974d4c8bb33c3fb5c9c8b1c8d36146bf4e54a26572cb988b70b7a4b6447b5c828976b852cac916cafc828692726f30653146995f905137b5afd725645bcc536cb0a58287765b7e323145fb64a0899948974a6c222a7798883e0e3acb22a166bf94b7d8721)))
(b 85
(b 101
(k 0x829316587726f051af3169cd432df60d79bafe622fc5fa14288a35f9dda72927235e662e7450d5a9c6bdce8a5142ecc69f3341e531d25a4b66e252d71739491dc5cfc306d38ccde8a2e7614b5f60d7d5afc4a8cf3f98c549895d14f4b18315425b617f1d3ec5fcc5ae1d460cf73165845d2c16729a5b069d15971ab4450cb4e9d460ace35d29a5a128569c8c659572e34b918cb2af310a76bccc52e6323848ef14a4cd4e10b8377b4ca694bb58b0ce74ecb26277b5e6b1717e2bcb715e4a60624576bf6b899d651d1ae41c9f4f107949ec6b8aecdd7f031098e83bc5d7f3965851ce428e72536462fe529d1b24cd3a244eb051ce41e9e3d8b39cb2da721)
(b 105
(k 0x29a851a66b92b1312a34c90921998df61e468538473a571661c948d790cce9e5511314f159884ac0e427087b39c9994f2784d81c85ae4645760b3730dbe44c455bf612bc53d7e53e6a2fcd5d163256cd5cce420839ba762a44e3a4d69a946994b4d481c866e2e229f1662e2a5370637c9cb4ee6851b635cb0b7d15a5a5646fb19670da636c90b7c3bb4d3a1be2c331919ded3428a70ba2bccad337d4a2fc5fa3a57642cb36d2a15ea71be4d5de8525490c0db317)
(k 0x3ec53907909237db2c5385d166539c54ac314a29c48c851d5f890a74e126e2a6328e9872d3192b33909d5fa3b0729a2fec28ecce42a56588511acb1522534f0cbc6c851d5fa95a617481a1453b84428d39a8d31a7318a8e3166cb196d3909078ea9586e512624e2e39c57a9473a448ec5cdb5f8e31c6a5206db618b714a8b97c71c74a769ab4a78691686bc4c6bc654a29e2e4a46b8a542c4c899199a9138ad14348918a8d76993f10a35e272913a89c554b3139c24f1611952a76272127e0ba69d4aef9ac5d7e4741691352d3c32915578a18a394c4c57c554b3114a2bd4f1664e57ea589c842a50e5293113998c85355b8951524ea957e2af2134b3157c5d9644c428cb2fe272914a47452b2e27210ee1e72989c549a9358ac5d86d9)))
(b 166
(k 0x31444d82d322acb0b96b90765865b5da74d14f9692d5c8d36794933d294e9631af338286116e5257ed92a2d75d92d15e4b5a661629352d29c98489916d72724e4c0a2e66e509f9cc5597310c56589f12ebb172d720ecb1aeb78288ad25be4c46166e585fa1dcbfcae0a2567710ed798da45b75ac2a2b3931ec28b0e0eba614bad85af291b233e068bd257e4e4616522fc5fe7662d7252586622fe66e515a82c1c8b9392731760d7ea8d24608c56790326f835fc55a7191a6454864558a2fc8397e9d25b039487ec54988bacc495db62ad38c9761fc575a68ec5453e322ba5599b95076592d252bf233156fb0c988b0b2c958e3b0a7c718e3186cbb0d7432e6f850cb9884594b5c8bd257e1fad75985fb2dbefb)
(b 160
(b 161
(k 0x5acc2cfc659431a762dac67997a933834bbc9cb2d5214f75197395fcc44d8cb17f5c99d67538a718aaabbc9cb2da6788c3123312c2a73c57f35)
(k 0x314adb050714b34cfc78ce414f13adcb460cdc44cc1d845d6c26a6a2616722ce60f5e85a4cde324765b630d99f853ca4b3a520dfcd30a216ceb99bc65a62536d0a794cf4c2c7587452965ef661e2771c2c39b8e5384cb17fa5cac728c3708e109dd3ae59608b9fae5a652db252d2b62efcce1b23674e52eff3f0bf94c8b65937699445ce0d522d6772332b2565b6e21b33f9a853cfdaf4b35254f0a367619fc0c332778ca5661c56cfc5267fcb28895bccd21dccec654bb5dd4a48d71ae77b494951935a5e0d7e5ec1c54e5653db18c1ad9a715b7b28ecc799a46cb6e31429cfec1c08d917ead1a634d4ec18ce0cc598b366eb6b89cc4a48e59ea5a2a4baafe6232c29efee1314c5b0656fb))
(b 154
(k 0xe3262524609ca39daf3169c648c8cb9ca8a266b773827e7319698b7396631d)
(b 172
(k 0x35c5654ed305fc1e8ac31ca4fdde5b7033126630e8a314959496f949303616bafc2d7375fb2df62fc2ee66d91fa2ec53dd57ed70a76b8bb2d27772b2e6252454d846bb2ca4cc48ed441a69e1a4da25dae4cd45175c0cc4eebf69c645f830afe9e3645fc743051683d649688cafdb34f69865b8429f06d915ab5bbcb5983568cb60b5e6313)
(k 0x16e415a61e2b716ecf65905818cb53856a9cd5e0dae045d3943d2d8cbadaddf310c3708fd0a73066bc4f0331659490d98999731779813525d5aeb726f491aeef18b45829631067717f4929230b45b0ce4b3aea0db7529eade0cced9ec6304c0afe8b0530a5d489bbf5644f3a58c50db313c0937a4cc5a71917e3643b91620d86d317ea72ab41778a72320ee2153f19b0b4c5f9a6f19c8bb272c52ce4657eef11641d4e58632d3a4853c4c53b5c2e57ed334e5f9c2364c0d84a7698a76b90365bbe6317)))))))),
⟨(b 106
(b 225
(b 103
(k 0xa30553da34a78971ca65148751467d66c4260c9bc8d039daa447841904b220cca276191fa41468a33b4ea136a33eac4108972e98311588d749232c58993293bc8b93b97c8dfa5bc8acf464ca50351a84a794240d8a4a492c0cb0bbd8e9124a28ac9948cb28a2959329192ef3a92937c50b2ede52c8a83db2413290a73dbbd3a0fda2e0c3f4a5cdcaa276df3b919aa71)
(k 0x2449188b1c9aa2bc5fa8c4b8a36b82dd4cc6a744894a9d22c91aa0f457b251248b146aaa4246425164640c12246a10aa55e2e1c522a72a6e534daa58c5094597c5ced4ec108879da458a8d0bf94891bf46f8d381906763e4fa22d22051b4e532108ea8e42a29f4519111472920d3c6583d91888c56073b2f231e7a29c2cb1e06914693b276916282e99f97ca46fa5f3d76891146894244a5faf939c51b2d92b101ca243aac58a32448c0dca32460caa1d56210648d7593290cb64cf44a5a7033b8a7ac458bbc58c0dae4ec32e6e9db9432d463aac552a5))
(b 211
(b 91
(k 0x1bf3725e9aa3b8314572871648a914ec9448c2147872d7135898b2919239512308b95899f62cf458945bf8b1a18c5146b114b2bb3b62a465e2a69dd75cb03)
(k 0xe50e5b79727527a2254e2074f2af431224a7074b4edca244a1bb41aedcbd8949d8e75167a2a4699f647571f24ee7b1311d5194e1658e1848990469cec6aa45cb03588d71ab3d0bb2a6af235ca34a283ddba2647ede4f490adecb25d621bf2914e72cf5aa26f2f9189b14595afc48883548a2c54b2c7092124faa781af4a1a3e2449eaa4bd0b72091f77a34a1ac73e48c22cd258a3421ca5974d2a92ba8128a1a97f249152bab197a46064f48eced1fb7841246b9088abd1604a2431831abcd29115e1a51622cdbcf522b124652448d16562df619d9459ea049184f0ceb13293d3a9112eaa6aec514e31434d9d2229cef98c8fa864f6af831be1dc2d98d4f5316e1c44898d4e4f54669448df18a1f7067518e9114647c1a2446a2ea2562c9))
(b 190
(b 103
(k 0x11710ab1276a923a3550645cb7cec0eb954e691064f50a48ceab9252911be274ce52d529d9c4549ca20d8a474835f8df2c49ea451e276652c445c81ced0a590caa95388310a552466907f41974d6a8a755c8b7a748f29ce252c2093d628835f89ea3c9ea0d724ec3aae49d9654e851aa526df1f085a78755f87f4194547b94529ad728df4793b539c7ce291620a365afe42106df22abfa296f2df2929747769258ba7a52c8edbc41c0e77af1136593b1f2475972914f8fcf6de58ca9dbe4637e067d)
(k 0x8514e21646b908d8186f929bda165eb114153b2464913589de4860640e8ea5075699422fcdf0895f9d5922ac48a768d2423f443915424a49dcf556696288f27ac91964ee06e5528f909162a3c65a6c92996bf37d628b17d8183a961496424a556d313b51b2d62122b1915aa55d1f14e8526a8709d9db2c9dd04959039d95791c858a8114a52c91ae4d21db732af3b588a52073b28244ca7d5d63e71494b1dab108d6590397cef5e25f2914655cc5cedcb0348cfaa9))
(b 204
(k 0x958bba4c84628fd908fd65cd428ac59ad04a28bf7c93525f11a08978cba1b4e4b0324a1caabcd5965e937147d3bf469d2642396a629c2ee9ce5a297b1f4ac949a2ae47e8bda599fa4ceca4c5e5f2326e9a92f26e4bef341123356392f19db0d06922fc5268afd306566de525fb4132e4eef1964bda65644baf4a5cbdda1a6630d55fb2c6a8c758cbe9e4bc97b1c47b4c4bd7e35e8327a2925196b6ac2bf10329ecbc2b1c9792fa2c9e4329149a288f1f3812536123f255e8bb19329659371db812f74f45d6d4ee833d)
(b 103
(k 0x2e441a144e9623910627ab94290427a414d8b9355066914621d3a20c8193b4b9253da9c9dafd0a5917e5ca4494a96294b09ee8a710837e859146a12e4ea1639f1551a1242968ae547d022e4c7206bf488b1146b91176a83ac8d728523a45cb23550645d4e811722fd8a910a91fa9b6f852d1491ced4e29daa22c0d6ba9b659c41baf19632d3a28c9d9fc63b14ca0df928bc6fbf491915638a5729fd06454454fe835c8a32767f2766068a59ebb152baa5c9488b2c38842a5e8afd538a728aa91969d0fea50fea31de53e52915f8a4a28c994913193833a894be5621f32913d4db7c9eb2ede3f49de9c90a8ae50df42cbe4629ca2b7e067d)
(k 0x58d8b472c647e523bc5fca68a4567a4a53d929591a7611df45157a3a2b4928b274942bee255e2b3dd68a78fda3cd455e8f491db2923f3dcdaac488814e89ebb494d3c4f6af3b05fca60673d156248c5898d7229c31a743ea244898d252a3449d4455169eac5923945c876d722cab52d4c565be15e152d33fd26c24746ad257e31ca2c8dfa4ee4a2bc7ea94c0947aebe4b0a8b0329e57e872594c8424b5d5156245c90cdcaecec538df8ad16462bb493b492d64576f74f52c6f9237e9678a8af117815fd16520a742ac571276a2c567b2f08b639211729d17e29cc6c93a83eac4888b17ea52632764a4faa94687113baeb9472a2d4a3549dac43e9aa9d20653e9639562a52ae9db1502cb))))))
(b 92
(b 211
(k 0x3b45db549d8c700f3b0a3699f51a31ddab127a415ae4a49ab2c3d92f5b812884e2d525291b5d1ab91ae23d9e1d5ca39436add62a528a4ed5e40cb7c8d434be2e1d494b5ddabd276474f636e2a263b58cbabcecb5e744f656bfbb4924d4948e710b3eeda194b14ba8f9c3bd225467631d639f1a70313b8893569d5e5e25f3d1431b62aed8f89327a446764be924be46e72764ed0e2bd7e2bdde7b1622766d76891c15cec7a2b141291f3c8ab18424b15234a8711845b86d8fb152204a28a7b2ac7ce5448c5144514b651491d5d43288da950a20fb378f93d24651abae4a9895e5ed60b7c1a564aea6ed147458fa8616c519a451944e7389ca893a8e50e21ed2ad50fa3c97260c51389d57a2548f8fd389d4a98afae9ce8923ec5528c50fa252a306d0c9e929a78a3ce90e136a3a2c7d62c9)
(b 190
(k 0xab2ec4eb2c58b3cd713a1cc4eaacd20714ee4d7a5890e24b352ae9b993b0d4489cf52310a50484a1cd22157b6f9d8b126e58e6a7524a2c7ad2c78582aac3566a6faf4679becbacb242fab222428e0b6f2deac9d48f909b7af492ac59237d9e0f7432969da149ecbd8aed17221d2f32f0a21c528d5a592392aac51b2d2f9a9472b323257032472f6794f2933b51c4be7723848c919653e5eb16fb4c8e91d298d328f494d8d30b74fb3ca332f0a828c528f491a71d415064d4c2a0c47897ac53ecf162a39eb9c55e8e09151b4c6f8cf8ea7a9f19b69d246fc46725853d9294718b039a8c52de71918bdd465f1702345d7a4a5724745ec5c1a50a5eae5aa2945d9ae1d546b9699351de6fd44a0c14acca458917559175eaa7236494125e9f444a597a4a75a2af124ee8297a14418ab88a3d8b45)
(k 0x97b3ccb1461a484af53a439830d226d7a9d24a84a1e764149b8cf9e9d49c93d6aaf493d4c82d04cbacb249c92567903494a3d261248c22d1d592473b9ab4c3a941147b1d4eae32e862170e1735350d3a3246392342ac44d5a6c54383aae4e224f510b191cec58d3e5ee732634d9632426d76bde4b0e654626738513e2f57648da688cd477a4727438d518eef1a7234f65f1726a3968e18a63cd5de33e0a19247d8b35424cf9ea52ed0c55489bd84a896391c9ca8cf4ea39c4a562c914635d0ab9a98d5162c91cec51cec7a0846b54bb1aabf1ce478bf3db144d93d62b1e5e124a4972d524625ddac735c4d87b6a9fa4f51751b257b45)))
(k 0x2c4415dabd17e2f62e4d4a2a55ced51362fe2e73b2c4a97a2457623d6228d4228c4954582aac6aaedca2ec6d0e2a36f8d539c2d9354893a519d47c8a365af57ec9084add362ec5dc7491d14abcbe2e2acb5a3e6d156156853ab5450d6e9164891d15ce176b721c5daf44d60a9eaac4dc845f94b42cbddac50ea494b74e9ca2fc518a2afd1228d2275295924ac55a6a4be8a730ab42a0c6592b97b7d8ad311254829be4d71ce24a8569afc548df1bd90a8da6235cecb1be13e8513f516992373b3d6232c206cb5bdbf211aeed5e8df12aab14628ca9a4576254a9a45567509b5d8a36f8a1658bb91af419e9f6993623c6d28dbeb1648cf1762c59e3e467a3d973d185a7a8b2919647f7e55c69a14a358953387370d33bb7c1420cd2d3987978699a462e5753abc8d727d))),
(b 115
(b 116
(b 146
(k 0x5449d8b54587ecbc95ced8723276106c34e9194493b256c36292b53c5448c61b1676ff29e4ec1fe76c3819036293718b3b8cc84348b70695ba2ca9aac9cb0e5e30e6e2ac55adc20e42c309f2fb1676e9)
(b 160
(k 0x16d16a9b1964ad3626d4e43c4e62ecb29ce7550c62ca8b558ed78845b2d37351035a8f1629d23c54e832463b6565743887341e14459494da9e77192764edda1db292f929272cb26ee93893741919252c5276cb958af9ccc384bc3dda436563b4c2cee724f11a22ef12da1d4ec3)
(b 167
(k 0x1372534b18631d9630d3a4c54f532a64dd8a29c83772b63a5ea2a6c714ee33a65e1d2c3948b75d495d94b888b5bcd49cb0e1f4f2e230d6e16f0f9ac5c9584eb0d0630c3ab2d364ac61a1d4e2fea718620d3a56d9631d4fa72e703029c8a73d58c71e287cfd9c9a30c5bc3c7a9d4618c30ffaca2d8ecb1c6a7328a718ef50c7879a47aa14b385dcf89bc9bfcb3cad8b3b)
(k 0x3d44ac4ed3e072124ebbc3c6192f8794f1872f25e262c3a7c3e9216ec718e1953ec3414829d4c1ab659cad8718c84d61d3e1ecb04dc3d869d2ca116c78c83a95b26c3d8703026c8586e9090a2d962ca8b559290c786c8586c59d9e495a320e6cb5a8c1116cb18aa7076b77392129f0f21e465e238d4ec5206b54d8e929e40cea29f0f44ad48b9199db15564ec94bb494cace92768c929878a7cbcb2cedd253ccfd5c53f3f3b81c84768e9ab853aaf0f9dbfd8687))))
(k 0x29c53bc47690953b9c53b8c53b2c1dbcd8787557d219db1c7687c9654e4ec8791956e76593b58e48d420a77cb0c8c8f5918f558b1d0753061a9df248495bd602232e31eab12b72325f016384f4bbc8e2aa71dac72becb78ca4538936296e29d9629ef108397b147f8ff1e33b439498a8f580a9d86186467562e9633b404564793fd8653c93cedeb2363bf49d853b15ce314439cea714e9b718a76581054f1539c45e2acb7889dc8ce3101618b13573b8cc858f37))
(b 127
(b 112
(k 0x24c9187161bc48a86b5a9351feb524e870e33b455ce42d3b5586acb45926e21c21e063ba792d859f438c96ad50e4e490d862a712163aa9d86d31862730b2d6464e49cb9c4dd5f0d297218a8539f42064d579d43ea948a8d390ad676df1a654c37e432f3370b20a186d390cde5a4fc968b5accde2a37ca9c2c08672414d239dfeb59184fb4c476cf390d33cd3c4388a9acd229f574dcbab50d390a0b039dae4485a6242d3ac921a1a0a3fca1c865a57cc38d3a5ab7371bf2f8a95b173d321f7f20a55e1e56482c3e9626b59c19a498bfe460ce911861bed3339394f83d94522b92e33d12638d86a747676c5)
(b 117
(k 0x11aab38c9b93526e89559c6b715e405f253c85897c8d0af95387cc2d724bc3e842d26ba121bc946628713f1526f0120652e165d295a6c3)
(b 116
(b 106
(k 0x15391ca42e54f91cbc9d853eaf0f4393b2db5913b5ae6c97a16462879b4ec85cd44bcbe02043b2c044ba9e2b39028c8d0a438b0c0c870b9628bbd3d0b2326eb0c54e648c9dae491d3cbae32ca48c48ca68740491a5e5d6295927648e02244ba454e2975a8691539197d0a4554aff08325e024a4b2ced3743896c0c54e9f2f129cfa970b4dcba40ca4cbcaccdc2ecb48cc54a190330b652ae919b894934389fe9e875a829e87bcd248ccee6321)
(k 0x7fa1681a7c46a6e10e16ab1be37d2e1126b55a94918a7438ff1ff2f1fe5661ef12521071597a1edf4f9211074921b2d173231592166b011165673e4d6ba20d014fced56c5116234aca1d2e25ea126a3fce6f12721ae6ae720c3590520a6b949398ab7d3e4845cc8c9d92d04d4bcee6a6b0f1ca60a90a1c4d5fe566430155ad4295fe2249bad6424bc7f93b90c6435cd43a94f4294f3cd543feb20ce6b01738891726b14f44d549d90e830859485095eb222e6b015592d14f3b12d8285d71ca4b8955ac85d71cbc71c844065e526762164612248507859bc55beb7))
(k 0xa7a7c7e90307591885979f481a86e2af09dca5f2173159b859647017ece4978bbc8e9e2521e50648c3cd9ca9e1cfa859d8759bb8c1f5624bd6148885abe521d4979f42e48339a766f211624dc9cc55262532109e3f67248abd864e5291299ccbc82ced3e584588739da0c9d9855cbe47384f9dc149793757820d87299d93790b7d1d1864ddce0e6c39da9dc6c5))))
(b 145
(k 0x2c41bcb19badc30e6e2fc4fceab17688b11549856bb6767aa9c4ed2229337918a4afe5226f299eb0d1962b8c8a92b27ea78c844afe0a4c489101739ea2e5c621586a7918c316e4ed5626d86b508aa256aa58789b2cae32ca1d42f974439a56a4ede250c8296795c8e32ab2be50c97d9c8acde5255c55d22bf10227cbe2569128a1e1e59cbbd5caccbc2297397cee46c362b4c3a9531cec72323f586bf05d91ae45f93f8a8c39d8b94142e58e2e50f5991b4d6a22a2257eb52ceb9528f10f5b3ca48a8c3c6443b0c95d7d579d85fc3e5e4bc64cace1e32175873b91b4cacbf58a1ceb51a648ce7552b238cb3c8e77271ce17572930d38aa7a306d391b0e6ecb2ce528c71865fb4e5e67cbdcbc698c362d5e4608761b4c80bc66ed5)
(b 157
(b 124
(k 0x17ed511ad318ead2ae6527e8b8c734eae750ab9488bafdf22fcb16f92363a145265e54c97d6d27638bf186d356bb47a9618b8df9d917252b12e24eda65d1a615e9f9d8b0a7e2f3f4584ac45b1e76d38c891c5d29087488bf5649da1652692b29d93a34dda2b439b4d0e8115b9d858612df122c794ac586424bbca46986394ec33b2760d39de9cf23f422ab50e810818b93fbb881919d47e9491db619dac54ec5)
(b 112
(k 0x1745aac453bc46fafc5893b46b1c588a718b5f42de22c49dc85bf611ce2d5be4c462d7d0b216e729e2d676dfb0a7c29d6216462c34a7c85be4ade32912b31c6fafd6a42d8a217239895716a45656e78694f90bdcc7853d55ea17e910c718e5d9fb146fa962e186c72967690bf46186f9872d45446cee063646ccb495afe163272b31c9d8c70aca461bd443887ab97725691919214ae2a584b9cac4eb1e768126a31eee31e2e22cb9cae765d628732424ae2adf20a4b58f3520a123274e463c14aacae462b327242df968c2ce62a5d2561f49c9c5868726a788696f92961afd6a46438cec6c95595c552d08a9ad6adf0794fb0d4ad3)
(k 0xa711a4a4fd58b645ab9c4c8b54f8b516a56616c55585aadd8ed316a29ca6afc62a7c9584d2b63c5da8358d4c5a98e29e62afe569091527656e5e59e962d69ebf76ca49c858ad6763069efd6f88710e5fa7c788df2ceeda58b110abfa7ca45f8f143842afcf109ef576d4cd594fa5ace859316294afd6a8d50ea18f2f40b14b992b2c2316564b54e9f0ee5685f6adcc9f1513b9893e0fac5296562b6421cc9f15a57e62c576876cec3ab049793b7a89794b158e7914e3b410d3aad13b569d420ee6263392772113b96caca64ad5ac52421c4feb5408ed1aa1fd029f0eab59492d61453a0d6e8713e12e762d49594c750fe99948991064ee56755b9310e2b552afda6c3)))
(b 136
(k 0x1432533f20630daa4fc5a89172c8cd5246c313624447ad4349d58ecb58d4c81891d4d625dc46ca42428b638adc8d8703698948b569a359631d8b3b10648d6a18f234594e4c9862d45a8c36ac546a84293b63b0d8b23d38618c352b5463b2ea62ce32d6a52d8b237e8d30ba5b62a5b6927cb0c55987010b591822edb2346b1e532f)
(b 124
(k 0x4ac3b61230c62bb4a78b2b15db291862758f219b890cdc8ab5486b2c48652485dac7a9ac4948cfc0d0a608df48c76a75a639465658ad22b6719426bb448853982e5698a7658c124256d86485dae563c0d1a3046192969a7469890b7dcb03529032521f5822348a3b490cdd0a0a28352b7c228e542919242852ae8d76b1d6227c2eb4c4ae3261ca490909485225866e1062458ec329c5389163cfe52b162cec3550a48e067689b0fb3f10e8b2b64a4f25fb0d4a106df4c8d508594861a0e6edf0fa2ba8361bb43b5164866ec70c794852ca4fa48c2989163ca58653b15632f)
(k 0x12b242b1121958e75f9374ada62d4ada4359aacbc528a71a7859c9612c2df909232524bd02c595cec5393f13e436c22de533b0b1ad921456532f6f8e72074f29485d7c63898b15ee2c49f1cef7243296fcbc6f8b5cd93118fadd84c29612e5e3299c8b6d3ce790ced9709)))))))⟩⟩⟩,
⟨⟨(b 103
(b 154
(k 0x5bc49f0e951157ac0c4c62a2ff0322b677accc7b8693a91581927628b724a29e2af59993326a99ddc4ce2ac58bd7cb79217b9976a93316e7ab54f7b38f545c911336fb256a65e062048aaee6920e32cf5b9a44455d71762cbc464acc9ede4e55f7b894abcf51964fc48d3dbe7594f7ae9d6a0f599d3c8a94f539ee852de37c5dbd66615f157ba56ee4f52923294efc5ae0c5d8af6f9976f11d2a7156f996176957accc8e842abe2a758af789197c996f7b3886bac27dbe485969113e495e24a45863a9f6fabc6588cdfdf2c317620ca7a89679ebd58b3b)
(b 130
(b 175
(k 0xd51ef971ab4f23a3de2a37e1b6721a27c9d93b3ab2c7bafd8613b2922ad57a89316e7ba148693b8a8cb90a75733723a29d36404d22fc8ea7522b51ea1029b1362fe0269bb8bf17e22d96c310af52570d9d8df115a4a3b33115ae879bb95d9bcf62e1b49f23a1e566b723a445ea5de2ebf21a485ee45e7a8eb2d22c5)
(b 181
(k 0x524a7ae4909173a8a4a9c8b9d4f742ddc809191fb211ef0da7ad459ade948b927429d2e5acce2a12e5cd263a2549eb0e32464416bb332562f6722e29c53995864849ea52552d64366a4f62a9b20a4d64232e324c49a931a9efe2ab914e2fca4a9e529eb0d3a45c82aec9aca49ab2c466424f62e9b0aea9e524567ac33a8b716632e2ab922a1c596c3166485362cd870d7bcdc808c33d8bf27b150862760a9ebd50d0a227e7f1d8b91d09f8ea448bbd56622c5f8bfaea744f8a32d9674e93d599678ea4596c5)
(k 0x99c548c8fd9a828b15378ab0c5389126697266c18abd4a59499bc8490933262cb09d4ac166a09198c1453cce2b170916287bc347bc56ce59e2e3dc8ab167e4349ec5c9ebd461a1b291732112621b296188ba75ea1ea9f5cc566f6b22626715b390d243134a93f5a90d29e435732917ef516721129988977ac566f53)))
(b 136
(b 147
(k 0x54c596524d58f17f6526b2d526a72b04f96b48cad7f2f12f63c94a98b1add6f25a526df6b9595352449cb66e52454d8f0197c844b66a2ce92a59350c1cd6cb37afc5c9a937a59299f9292634545c4c8bb34ccc6cd639acdebe263452fe2fd31b18a7bbcccc29855f8bf4a85d9e94f37a993d2ee0d6a69113d94ae65f15)
(b 107
(k 0x4a412f29888978a93514f058bcdc4a71ab19a72a98b34859c45233f266496522fe0a32e422fc94b3d2514bb184548a5e2a4f44f66b3f09db2a2b370d3338bd7c929332676f8b9351359ea5c65c84b7ac317496be4553d13f3326729b384d62f0520c8aa0aa71972b2565762e928cf8acf66f3b2524467a17681538c313194c544ea7e76214d24fcbbccc9e9764053f6f1399ecde2e4dc80ca44de2e5162a0d2bf88cf5232f)
(k 0x12f1359bc5c5ac544b864cdd861d58e4dc97c5576254526cf3b4bc86ab233d3e4ec2fe23639a89317ecf8a9071070eabf4bcac263154bd8d87374eca47e9355d82766b179b89d89b9a896cacce5bc9bd4d230d0c3307359bc5e7a41c86cd43293b3ab0e52cb2564ec93a570d25b17b38b532e759f95922e9f1235f16629c8b6b117c192128a83dbe76a99d4c58572429f30e15c4a8375274ceb3512f159d92d14b9ac5c5dc845dc56d64545c9159defea69d9bc14348b3a98a7cbf4e53c3a81d53a14455179da56ee27cbb177050da82953182955dc56ce50492c54908452629d8ad4e6f332ce454f949490b2e6e10b4f30630735cecde2e4456718627e5a1358bea57e45e2a64cde5ed5)))
(k 0x4dc4e66a29abcb09375cc5c4ce6245cea4a53b62b0c958a9ade6e2445a8f7b392962853a74acbde6eaf1eeb92ce4a494bde6ec39d92f4ecc2cac4a53a2d5ef538689d13ea713ab98bb7c78894cdd5e1d5869089ec962efd))))
(b 175
(b 130
(b 73
(k 0x4cc8be7c659ee9111aa12762d69d3ecdc29d422ac6aa46b72745da86ae7513e5dda629dea1beb304bc3429c5ece4ce26a7618d559ca129e27cf7146d5b3a456e851222ec4e6763d9678bb0d0d538b3166c32224ad1e524eeab1239593980a7c8b93b95a9dea4e42154e9f13b958f76aaada61b4a490a1b4d3770d2256c14f9873b09f80c5c9584727e023d448f4f31424f2915b8b712b48acc9c955ae88b0b79da4656a765b1437d3e4994f5c542314659f499865cd6474f1338a96791cee721f42a3159db14b783ed9f6634e9e61e77239590d2461ac9d22adf4fb4c24cbeb71776f92b29e546565b698c58eb2e42b5)
(k 0x274868313485b935239f0b715230cc3836f95d1a66717196242df4e92199ae4b59235b8d3356ee29c6abd47aaec2469fa4ade2e750d23d427d4ec3101a4ade2e454b722ad3246f55c8a7091a9daac31eab30c24d70612186d24d2b7bba14888919187ac549c8f549c8eaa5bc8690dcf894d4d73239596f1964d2de7d00e54f2e60c246ae69bbc8e42b5))
(b 136
(b 79
(k 0x22e88aec5b92b538c922eb76a99632c64c8cb7c5c8bc45767525253814646c36a8d516e539ab4513ad31aa698c363ca6ce851564a54e2dca4c84c75d996b5)
(k 0xb5176c52524b6061236992394b171e7b16a4458a354eb5925229d7625626f51ab9aac569c546a8af206bb3e87d176913a923429231a7015a88bc04274d555b4c958af0ce69808a153aed8a9f16a539355d9376a8b58189ac8c98c542772b4db4d8ab71aa35435523573a88ba7450b550a0fa1aa7d5094f4ec8c4f673158189ed14a112980a7b390be157779e94ed524633723488b7c8e772b62b0c3d894b14f218e91252c526eb59690312b81a4495b1431e4ab591b2c48596186934e9211764b597573289aaed211539ece4a994e4d49dccc8a8c99ac8d764ed1765d5cea2fc618cfb38bf49c8ca7428bb127a2abc48e0226f5348929297235c923a7ce42e59e849538ad543e89ac8e9e5c8cf29f5380c860699))
(k 0x15339cb3b7c5baa72516e54dbe4e54f1525245ece62be451921918b918e9320f39123214693b3a92324281818f76287bcec9d8454ecdc54e7224c9cceeae751cf0311726eaf9d9030bb3726e9f26ec5121a9ad5be30dce28c62bdc55cea818af628c2b7d6b390f7518f79ac8481b549b9311bf3b629235acada681081698c33a890d4c9d93590a56d35aa362acb)))
(b 85
(b 136
(k 0xafadb2c4d5262bd97230bf41461a9e465bc82d6c9091782ccc5f95b8293565c8d2b773362ed6f2689f22ebb998bb19739414af919272662fd3b052aa2fca48b3829174e4685fa4eef2342d9c8b94e08d12a759cc5c5984ace6672165915133aec5c45ec32124232ec24567a2baa78b9d4909338ba560b570b30eb3591865c349ec8d2632c42a9224e6b23aa8eb16f4ec5caf935ad8c1c1cc1cd4eb1526b272c245e9207565d8e6b238289f2de5bc726153b050b3a9c8e4337)
(k 0x9d23a1753a0ee9d1875b4689d9b9948298627dbe49907183b1d4c90a0b359b9d45c882b7d5e272f773a54918af2322bdbf39b389b2c77715f6765c242b73f9c95529632e2f399192389827f058b8b96582dedc9a8554f8c5832312191bdc89859d7453c5453b0d3591a16ee45422d8c1ef0122ce473c148a8a76185de3b555b8a75f91d22eb782a16ce32c8ebdc4f89d9984e9bfa713b333dc8a13ab911eb32e994498cb8e95d0bb8ec162e20b07909d6ae4344557249d549a9318a8cb2deb913ee78c883dbe2e584bb977ae85b9aae647051662cf063f42ce1acb146d3ae891cc43dceb059a86fb4c67c1693212522cd5b13e9da98a734e9dae8451a7239ac4e6eeb))
(k 0x14f0d2a63e49cd047f67172475ce31d3f0a791a56ee4347ba0f3917295b3893414868b973d9c618d3082912dc34eb6c32ecca56d2b572b62fe9d1a7330fb5bab98511d69c164634c614d6df1a7554ac9a85773e39518918b95373c16ceb58ab2c6595b999330a4b9e0a638d365c8c828bb2424ce2f05af8932b6c72930591a543089ab1e4685bb92310a618c730eca6316f4118e24d76252c71a61c53f055aaac5d8955ab2ece494bb075958ab73917699175d96705105909250ef39267217e8b56992b5db2eaef5)))),
(b 115
(b 137
(k 0x28457a6323166285831d13216d3e2ed5e29ac118e46582294b4b0450a5d869f1465b93b2b296d25827f23aaf94955142c3166cd1562656657d74598cd46850b0d324cca7cbd4b537e95516f6911acd276556662ce6f1992929142a30ae25cfea525e10ea33b942c10834591d1b28351adc4693b29f2d529754caec19b511b2bbaaabe63210bb0c2c3529212772b608c3157295092f27755146ed2852b146325564a58225ea11858654c296432b5d93f223b4a3b044ec97a8e424bd4ab71b2484eebb19a54e624c44b9af7aaf3293714a66d83310a160c6450b0ccdbd88d266a5818a1192b7132103315089751b0cbb0a564abd4f15)
(b 147
(k 0x12e29ed32b15195cbc5590d3f97e2fe8e12b3aad55f2924a2a54e28ca72771994b8c71845a5249676a991bd48b829d6b4538e662ceb5a38b51555aabce30ab42a9e7648c4095b4599a2054eaf38e5f151765ec9dcad8220c518374f95ec1106bb4584fb049294f9d8a7cbc3a891a369292cec6cccf6e812462942cd3e5f7b28e48c3fd3e76a90d65a4b7ad3293f8754f851ca54d5793b92cac0c8b49dcfa5142cced3314594cacd21d45dcb67f0fec70feb354d4d6a49480c54a8ca44f95128f6194a4b2b8c92b2c22a4294fb2b949fd1513e20c4b507613fc958622e9f0b64cd2f3a88b5583a9f53e51ad41a65697aa59b21)
(b 102
(k 0x2fc52859e8a2d4cd1c3fa249a8c2cd69a29f4929f292a31d4c8af53cbca792f99a2e585294ae464a4a3a94536529989bd45a8a59892f13b559a65629452a3460a662655431d1494aaa51c9ba268a66e6b5b22e306df4d465c62a49894e8d0de53a655f152622a497a6489919314be8e54c5a4a5a5e63471fb332524c6663043faa4b0a668e2dc2844cbc4c8b9cee2e06941a2c59a348ba5ea3276a9a6763231324ae9697d1cb21f4b502d4c8b50fa9997a5c4cacc8907d5183fa8c66a6692c1b784314ac312b44a8c9884ae8ea5a58f597a2e830eeb39694f0eefd14732c5419502519824cc95d1d4a22d53312bdb321)
(k 0x14f24b374ac5a9474c66aeb2de92a2e5de4657caea4b7b9986cca4147572595c84a3890d866e16a6cdee6658e57152763d5d647489bd525978b516a8316ea309757bac97898d4d4244d3210a9751b0e2a24f250af5a90d0afaacc65eeb0c7938508a15ad54bb953117455492b44b1e5e4c459a8454e62b5a3bd44283f12ea119a40afeaf277474ad6a132af146972259236497a256e25d8715919551562ae56a516ad949455bae3228c2a452cbc89a652ec310a8398eb51462ad9228c5190620d2f475a8574be9788530a234ca5d8628d5f150ea24b19648a928d6ee30fe2f95e17d424c4419fcaf9593b66bae52a7))))
(b 175
(b 91
(k 0x1dc32a445da8445576890a17b844a35c6a72ce2ed429914228e656f9218192b7b96707541877818777b9947ba851653d3f10651cea2a5ee654c92b04b5b4cc5ae56f70c395c0cfac122622ac394898adc8aa64a72564c447ca45790b0dee2fc459dc3ad164cabd9630c30e63215db648a8a115e8acaced9490114798c8451e42a1262445eaed5d9111431d0ee286aa47470e668925b5b7695323b67a394795c544491d2a34f408a7d1d5251e57216f8751134711253e8e7711222aeb40abc9a844dae8f2b659150ca1c49d994c7af6452a654cb6a9a7c84388919f854e9f215488ec54929534f9eb4f40bb48887d0a76b90cae06b5)
(b 85
(k 0xa79ef370fa750f79b8a112212321578bb50d5cea244b8b7c57a9d0acd1c638c71d5cea53ca74288d242bb0a76fca5dac929e27eaf51cea3dd0a14f5b1ef2976b645460e0c991bd5424a5da2bc53e535108dc1c94508ed23bbd328771064d24643489553da23156f8911234711241ce21c44c66b4f3b88926c8596b5)
(b 73
(b 113
(k 0x16aeb0ea7726e2ee06177230973ec0c4b933257236583edde065b5ac848184fb7d6a40c7ba4429e4655606b58aabc208a714f3b14e2d5a96f2dea716ef722a15ef790a570348a1448cea2d69e2ecfaa1)
(k 0x244a3994ed0c3b654f9096f95915256cb26e4ee56752b2899487d0fbab0cb6f15e4a64215eed4fcb7dde2a896f87737c28e9ecb0bba7bd49b9221eca9a9ddb15a384770a5469f2128e2cf73146a776c5666197211d72b22a50863de453f0f2b658a3a854f310a1a79571974f90da4488df1ea36522779095537d0a1f4bcb2ca75797963dde4648432a444de4295cec9f977252ebb89b70afa4e1573908af959f45465663ca8d1cb48b216ce23ea7cc390d3c0ff2ba888d929ea37caaa0c4feab731bf1d2aa28ca6a78abb606b51771be7d9b92511aaf09bc84e225e9e5e58e1f656cb5a9230b5770719dd3c61a5627f15579f606c1))
(k 0x176ed095b0d771215494d959f606c11421f457aec3eb7c1f5c6a73a8a714f77428bb116df0a6953ad9b6662adeea776b24268bb2472b284ea32491ddd0acd26624606122819642ca272e4ec8bd5c95c0c40e42b58a92432bd9a2f972682cabc48d1d2bb38a7242a910a14f470922a6575308581ced225909a4283995b3418a264654c388c43886596d9a40cc2a0ea72124681cacfa48495914a39642c9156f976711be1fc95c94f510614d4f1581aa45492b1c92bb5a25dab5))))
(b 181
(b 91
(k 0xc1156a723abb2bb031ca2b533472a628ead3b4ea46495b05ee2149f841cff127527e4fe8e990af72d4dbe24442b0caa91956b24319560c2eda9ad54e4ad7655453d64a39dd131ef2b65c545a841d974fc18b530b8f29f53998c152c586eaa49318392d95aec29eb538b2e8e30cc97b8c1115c2c64455ca27e4ac31daa392524aa90fb2b0c353a7ad607212ba0e31995a264fc8ac6495cc4ee22d5e0d6c1569470ea1d494c0ce32b28e06b4fd3e072125632ca78a89790abd6aeb)
(k 0xbb1c67d28e2cd7655cfa6514e89898d46423ad130c16f9ef219b8d3b068e751be4655a24b2964bb4718b3186df0f5aaa9d9a25d928522e51dda4743b4f7151829291d59c85be1dc53c48d1ce32165ad4a39192cac1818b3b245487b5a94760b7c56885669676487b15e975aa9c51ceabb14e30ca3aed5a214aadc496d1c99bb56a2bca39d5830315e30606474aa82e7128e772de5563b2b5ab2e2a2d45accca396b23226bb1864ad8e29d1510b235a983031824fd235ab2dea48c64bb46f95365ad4b79335d96523ab56fd5c5a8b5c7935177495497595d1c4958622c63c64bb976c3568651558cedc8caa491cad8248cb4d241aebaa386b0fa5cc8349b797391a042c87aede6b5695d91e3cbb97391d4ca398513f6928a323a1c2c36df2b5ac0e428d))
(b 91
(b 187
(k 0x2045dd4c10d76992a2ab2265e61a2fc549135f8910eeb72bd96d90e20e38f2fcd21fcbf428a75095eb52561b626c194bac1d8bf8186917f850d3435d9962d455a9c95b2e4e2cebb89bd4b0856d6c8c94bad95b8ec1cac9596c9598e963a4ab657c75c76cf3f9495315b5dc1c59eab3f968a70eebb1b2cb3de62524539ee8115a696ea476b33f15629dd665933670b698d4e663648c9ad5aaac80bac98931b893176d4c6cb2e5715206464a7ad666364b09317bc2e924c498c2c85c6485bdc9993185b2e6a1ef851ef3144c7a8b59496998c2ea62b427917311125687160c643ddb2c315b0b2a2245b22263253c1a512d929e71659be32c76d4606b595931252466a298aec598910434f11da899454a256acb3de0f21)
(k 0x2d45d8edb190395a26f52661bec3ae8c94fb8c999ef351da2bcea2b2a13b6b64b6062ec988f729e8ab18dfb8abcc2b8c538df5abb6664a6263dccb9ee5b0c37bbb6571525632d0b1972b30943c193116adf1976cb2e664ac98c2c8a907a7a2641e62d97b8c32530b15a29e815acce0721))
(k 0x609548ca1a1ef1332c5bafcad0bf57ad4c194bac2bd76395522ce465da890eecb5a87b186a71ee2d596913b5b260c54545be266b565854bdc60aec598815a952cb9a8f7246df2ee9237cad196d9a98ad1662454f65ad60f21)))))⟩,
⟨(b 136
(b 161
(k 0x33c4c88d5058ee929220b7926653e0b4919f3b43aecb38b3ad53259c5ad3c82b2c17f05bbccc54854c4cb266c63b2f0626480a26ef2368865c8e5e1b44869e97c045a89968c8c4ecec68880b474f6774b4c628a787780c0c9884cd367323272256ba13b4bce44ce9e2264699a6a63054f5a24e4578a3273013b89cc8d2ed1050a8cb4c05a2d374bac628cb105b3ced324f498a77052f660ec723688cf159b1c8c6998f012a2b3cedd337)
(b 167
(b 193
(k 0x7d262215865abfc5c8b510a9d69881ced9e4844aced96990494896a2557241485a14a90ca1960ab9132b56989512a567d6912d44aaa5962c69967959126a121592e922644d9e44d8e44cacb1d0a5a4525b313858c79b969818e91d39f1b22560a2558f772eec9ab95133f6932cabb3cd9a3ac49e96980880a8492264d90855a92a412424176ebf9f6ee293452e65d6ee5ceff510d389da676524a4de4c0dd466eb733a7880a85922ef313a44aa0461901175d2a112a012651693d177012aa66c6d1)
(b 175
(k 0x65d5c344d61ac5a95dd2345762fd979917e27442ba5a65a53965967147bdd5cacccd692f664ce5a2fd262698816c959337513373968bac4e579b38a9b4a663642ed6a2ee9ed10b7c2ba6f62d26b2d2931a6bbb9d14546f737)
(k 0xb50aa59f5a9918e4e57653dfacb102eb20aa490516963a0c5a6cebba28bb7e897151be9514bde482d25d60fa8103f5da6420aa5a62277b103639bddcaa85a906a25ced2266c61a35b11a5a5a3b74a9511a35b2b6526d37727232232cb2d169edd523f4c52d42660a34d764f5fa56456e073975b471e1a6cb1162d6ee658b51395aa05d6d11a65a5962e76328b3968a66cf3b16a17b9cad4127455addc61d8c2d6ce1a77754ceda251436663772f7211facb196eb58d1c5a6c62de8a7e89b2a2852eb05699132cf0510b7720a5db44bbb3d322b44171e5a66ec72aeb481ff3a5dba8812a706d3908a3adc3b85f9cbf4828a95c98ed3658459dc578a33b883276954bb444093b5a9675cb4dd6e90d14596715acf4c9311b369908b1b15d6ff)))
(k 0x2aacb2e62e69234602e926e4dc58cec97b149dba6a22c4accee0a32c698d39d8cb17b58baee650693752ae206e72fa3cc42c67a19713749063a55a6650d9b85c97d80ba474c2da632dfb2721642c978d39dcc59618b2f0c7688d16293b27631e276965cc4698d3658c719ec515575b2d630ba3880cc465867d4ca5a3c2c4ccdca49372a35398cee0634d372ae32c4cb4e773182880de5439984bbac4195e1fe724e4ee162915bb1c5b82dc5eb1a99795266ecf083638975db24122955b9f2cb15260ca48b920d4c6d15a54692810fa2969e85aa5462934710b518092f3965160d3b2a35364b4dd321)))
(b 130
(b 116
(k 0x10b322f7079b8aa30f32ca39474be263a4bc8cbc2d3ca8d264243cb8ba62e22f712cf3b0cb4c8af5a865abda34d0b52e8d117b48ad6021b572e991ce4899516a86594fa8c84a3c2cbca766b748a7c84a3d24a7cee1e344ba9631a37b2c7531dd3c5461e2d596d908a3fc65ba6a6b91d30b91cc4a797b6c8a794f9db462e4c4aaa8cabdcc359d251e633b9083eba4c113b2cad4609315aa0c5685d1328113935ba56a0a6992b6a11028968d3c5a89968b642a7370d6b574ae64705)
(k 0xaf1864f474cc56ed52724e4fa2ed5e35586d12630f1aa35474b46021515bb5663211724c64248e2e27438a649529289cc49882fd767d2b2e9578af3b9592bd2e2e72353ca6a6444bc4a4cc50f172763f662565d22052f216889f262b910f3e8952ddd3170ba21c8795791ade63216ac1436a7f628c1828c55793b262a88a7c5e0a9f26220b174e8c362abda230c58cc485a0a98a7ca4abdab0d05cade4248c8bcec57a26266d18bbc672564ae8b59cabc789396889cb46762732374c5cbc891ae44aa444ad65d321828bf29b23226556464ecee48d0f59087a38859de27691aa5a48710b2da46424ec4897ba793b4ac4d4a4eca8c8d72b79882d85b9dc84646764ee2f052e65ccb9a8ca3d5d3b89cc4a3cb61acb))
(b 145
(k 0x1458cc14a6927878a52ae7d0c33fc3c29f233fba4bb27633e9259f225cca9d3d7f199c874c4c3668ea7c3ccd8a9b4483a79c70ff59638855c8bb6cc8c3b49db469e2d6462eb0fa3c66624dc9dba455c9ca9855ba6771926e51e32192b716ab97488d558831d23ed3c44b1cd968c8e0ad30bb1a34f4f59248e1e3445bb26324dcabc3c828be1942a5d2d1a789bc157230db323276af8d9a39591a349a79471b2d191c65a6fd)
(b 154
(k 0x169193534e46495e3dda227c57a4ca990f4fc65862631913b8c8c991a169116391bdd96f9)
(b 127
(b 116
(b 152
(k 0x1172ce2d71e4e553194849383dd5e428ba8c9b975a9ace4dc35d9e2e55ca8d9e1e53cbbcde432d13213d521215a964be31ed113e44942b52aead16aa9a7855a84204d6ad6398f1759b85d5ad4c22aa5732316a9b92d046df4a1b3aae2e172cb9189b9b64255e1ec9)
(k 0x464a4abc9192351f8248daa28c8bcb58e5a451b1c4b616d52beb2cb036c84ac8859bc9f2365dc46385d25a7f5b8d52162bf3b23136a318f2d65d44808a7c8e42294bce3c7b2b20c9a9e3cdeab0c79bcbab7a884c90b46e3c679ed5e43cc895bd09ac45eb7510d7194f8bcc849d9ac5a86d5c90b54c8c4498f4686748b2597391aa5646a9ac6ad456e4e4429ab5155865216f96593b939550be1975985c8e1e51d450d75d20253c96d5647710f79b90191da491861c071a04f649dd975930693865cb6ab51909370d56499191be46ad2632fd2321727b172465022756c5caa5462a4548b51c7f1decacd4c774f1021beb220450d4d0ac715a51ef6a9c2c55ea6b99190f16387dec5c8c7add4d9331))
(k 0xaf0a9c4d72b714548d6ec91064644fcdc5b9194fb25ce1bc91cc454d929f2bd86484909bc80a4c7bb0c45e8206645ece9182adc558ab1ce0212751738913dd727f20aaf20a4166228aaf878af2faad20b378b9318ca7d8ef90ba48602215aa2a6d58c8d116ec943c55c65e2fd0be45eb22549dbde72254a9b266242c64c8c3256a638b55c890c8d2a272c985a4485aae2434f9d8c79692d91cdc53e46179aa8a9a7cb45c94f5ac8c22487a46f64aaa6c990bddf209ef906abe6462ee5eca22c68987889c18d5a9c8eb2c91395c97112b3957963173398289cabe1e3e45cc16333b2e2157bf937b1c8eb23242e647691ee5cd7211d2ab7aa8c2c8e4e4ee722d4a9112c914a4bd92712769189164bdc55e46b92864ce9e2a6936154f91a6e957cc85facb))
(b 157
(b 112
(k 0x10529a3267642d4a51c6aa545ab1c91c2d224ec8596991c85eef91922a68e0c73ca742f8afa786f1c94f1b55320b679da6418f23378ab9be9e0f34f132650de719daa5a224491deca3aa44c94f5496729ea9b89bc8bd34a9877122c75490db3cec9189138f3b358c74397951a056a4143b29e711ca51e5ad925a4b4eef7529192b3232b63269f3915391cc616d324642c42e46d3ac8d32166495961c8e9e59c56da24e56b239d8b9ad4a39575ad54acb0a618d38cd3e42fd)
(k 0x45c4f8b716ec7a29217bbe48ca1aa2b9cfd1522a6622a453c54ce50eb5293190b245854a1d6a2a6637137838a1c2acdeed0fe1bdeea12be9a274329bc79059ad96b8f3222d60b67176a99d822e9c44b4e4c6a74f0fed916736bdd4a1ac5ee267f18463c64112ed98a2d6ed32464c6325684869ed5a98bf18ee77b927868d514a0fea5c8afc5f8a56a94d2a73b3fcc5a6514a4c64f134dfac3))
(k 0x7392f29f2320ea632d0514933c666e5a49da8232596c37bbe4a78a9959b9a9f2349905192f92d29913b9196993b0c91c6596fd13e48d9627c96b2c65c1497dc49795799a943de1a5de0b3b5a87ece44ec8c96b2d864144ed97472ae4ed0653d8e2ddb323989172a7231ee29575a7cee32d3))))))),
⟨(b 160
(b 179
(k 0x1beaf21acb29292adc2f5be2edea22edf538d16984db4d3f14f25658619256fabca484b888cf92a9c3188bb0e6a61622d315e928759ab2c8e0838bb0c61bd426d2251b2c3b9619a8c3a493992abcbb89266256c6614bdcce2e0641a52b671054cd2c828b916e952dc5eee52c7ac9486b2ce70bd7a8e75cc0cc68aaa2eca4d60b17b58b0917c2b4c86a062e4a78b90513aaf73d2413999ae62f112b234cacabcea4c8df65c97069f27e4d59658eb26ce0632f634ce2e51465af458f0b051965ee2e3de973522e14457a65cf49446ee4d4aca5c82c5c9fb2c5c93557b9ed731)
(b 183
(k 0x568a95ac6b5711e20f778b93115ebb788af2722655f0115e45d7a82bd59e3d412ebd7aaedd627d45405be1454fabdce39c3c5771765a5423abd57929252c31265c4a4d157abb7a911267456f84c91da2abdce658c30afbb98c5797266d52cb69c0c2ef17b89173277712249246c58828be965c6c66922e45f26326b626377b19476662d872c74518b45ee38f20a1ea9b5e8bd2e71d5155f77408511236714f0915ee7051abda6cb15e1bf0531e2be47eb488bd13eeb01275508952cf45474d22eca234c698bc69d1499c750317cd91d1924a55e9523a24cda28b05b3a44698913a96375a848090148af6d6c5)
(b 167
(k 0x13526b17149e3899ada96d12666cc22cf5353c749b19cb57696c51863e9353ad2a18c619354fbac2454ecb62d9c4e6b64e54920335b1880a735b13e4f6ba4066b636289915ac528b632b2c92e6ae32c9cc5c51542c50a775a16cf831a2193579c898c5c68929c3d8cadd9c73d5e939b042d466aa28cb1973d28a426524267b4919e4a55e5b996515a735b194515e34d97352b24d5d73dab99b28a810ea5d8755ba341aba7578d29512140ab48985b5155e992e66777)
(k 0x15d1019a95d98d7c929019a96b96d9c58549b18a4e0f1e5c7362bc2655e36ae469ab4a2af6ee2b464a2eada549a89eddee24468aadb14cf93db18d3904958bb448b83ca86fe69d2b03af9210a49f5022644cae7929d2bb1d1335b30615f83bb8bbb4cc64764271c951a6ad4c9d771ab98f22ebd141d0abe68ca4d8eee6927245d7a2ef491495edc48bce4d3cb1762ecafb197a40c1e97142af6ee326be991d6506c614931b4c5cbacbb9c85da644eb2d5f83b3ccc69869ec75d6284ad66ee25c62b4c65b9c4cae6cf13))))
(b 166
(b 179
(k 0x15d26a952c7570b3c0a4a2647cdee6ac91f25ee2e26a99b1d247c98164917367599184c5a7592caf9167170f964decb2d2e6a296566672d928f910389187312f67109969accaed169377186649271eb053e451936d316e4b5f2c79a8f9061d65f389a4e0c5e8932e8c398891638c929652eb32336a30e632d1f241461be5b53987c89769b0e639d2d8951a662d2b571a7490d17a96369cb53a2e47c99769cb47a8c312e6dcda455cc8c48b256753)
(b 177
(k 0x47464a47a723a34cacabc7cb0d0a3dd2b770cb7e91d69d5c34d47030fd918c7c8d5ed11d6658b37e861d7d577c92329eb0ddc554ea5dec35769cd4699a234e0634ebe192d3abc9434ecad394f2b24c5a723bb834e037f1a634e5b4f81869e7c61cc48096c566463452b7124e4c5a69d2ceaf53)
(k 0x4a4bbb4493d5c698a3659f30b139838c3a49652cb9f9a90141c98d04495a72d1f2a495169cd6ee37d01293411251874969cb475851bdda735c18952025516593d8c98ae6a74b29241c95af9250539aa14a48f5196f99ac0c5d89a8594ec05a63d5d6d1a7c5ca28c1c2e72336a6cc468865d671ec1ce60e63c98ddc69b46923f4658b37e8acd560a19751698f5a4dde6a26b7b2523f66a851a660e0e566921eb839ac2cbd9490d34ccd71e3d736d1a79492b2564b9b4d97352f64e60f9b0cbae8f541434ceacb9ae0eae34e62c1c42e7383a58b8d645b8f54b469cc5668526a544618cbacd8c5cd2e630b185658b632ee2a2967571d6516960eb40bf4f5599ce26371152b365b46a723)))
(b 154
(k 0x64c64af32c5658e93bd4559723258630d1d57996325ea476970b20e49c7acb465a3b33b392d0c37cd9c9985dbd66a9525ad1a7c5c15d9213183a552d658c95dc32e2f6715e30d92c57c9072674903bdc6ef2d12a2b6c2a9c9c96c95eb3f18654d5e8e8af10ba9cc4a9c3457ca59618e752ec9e8b2b1e7e2849fabe920d1b19d66b6118e41d4953d149f8bba4bac30c9e27d3518f454a85db54b1d9c5158659a16ee56463cc45671f3d2b3452ab3585d4deb23)
(b 172
(k 0x81c45770cbc7a3b672fa3249c895b8d3c69d8f1e66cc7bb96f15f9d0da5de074512a34d9371a9c2c579495c8df13ec74159220b1dbb8f923ab918f013d6ce177968cb83b4c83bd4348f95e95f0113e2ad42c9628406e3190d367c76073f139858c7222d3518d32638d1f24ed8d05a490b2c624a9db5963a9c365a58d6b13e566c75313582d6c828c715705bb9c593372b6177699314bd26662e46fc347c95996b4ea71336632eeecd892c145c99b64e1c65d9c32e0ac59f9319b96710592925d9889b2d3377125bb839132c9b3e6eb631cc8ab2cb0cbdacf465907d98954cd9c369694dc31ec23c69b594f52e4d483b4d3165ddc63949b38c518b0765e6ec6435672c6d10fac5a591331c9e9594a93d8595930ece18f0d296a7b4da3712eeb3d6c3dd16a723)
(b 178
(b 167
(b 193
(k 0x28434d0ad510a4944bbd45cb2d5e2b2f563dfc6589725a5b2ee5a6cf5b0c9bfacdea2ce851733769d547e84f56e68acdea6999d1eab3ab8c733a2533a450f522ace6e11c152b3429454abd6cf6344c659662be622cd61698d32557305)
(k 0x3acb384cd3da285b4cb08b1a45962b7612cf634c8bb0b3ad8d1b1a84d575bd49e93d758b3a85ea2ada62bc9cbd468d3d96fd2c62c6977a82e5eaeb1a2d38bc14579d62be4a2ccaaa4c4f66eaf196d526e3b9375bb1dea25caf1eacb7e863bc49b8b975c5c6392e3ad661d6b765bd60a56c658ab166cbac90aaf12585b549bc4c5584cd8ee65cc15a7772c22cc42bad3e71d5e2ef5929e80ade4a4f4a7992f11562ad66d37e8eb0cfb0b4e0a2ec498b357a0a63ddc2ed2e5b91710a82a5da663d94b18bbaa90113eb39c8b382badea2ca414f61ef639cb4c829639c8d3838af3c98ef51a63ed3d9783))
(b 161
(k 0x40450dfc3ac62b4e024ad7c63842b4c9cbae0234eeb4ad9c32ec227e8a215a6514a2f0da72cf63bf869d9f1e254348f981c04d3b26be0b3b3a92f53e6ef332ca595a63d5d65e4568af6994c4055b87bb865d847abac7c837df47abaf1f87111639d62dd77774a8eb146d32742ee029915e4e5769568857ac2a2be45689fb0bd4cb81d3c64f6620480e9d8a31ece3e60620a1a5eb650d23ac7ac074ec52e29696180c0f1e16ca30bdd9a4a585f269c04b8cb48298b07bbcfc6990518eb73e52a20aeb5ac33e0aa319e2edea95a48b3106415722c69fa78f963e0c69903638c782dae5a12ab70b5a558ef9105a2b4d9337)
(k 0xd31ea3d511999319f90d1a6c99bc9c3f4a7b4e024145995b868b2b4e0ac90b5c35f2415a72d9b95915361a5a54d93831a64f56777998c72af319f8f783c94698d3a48b3be5922543c52ac99f9451a7491a65160ac99bc646982ce5ad3a9a6713)))
(k 0x1072225de033315b9f901758a788cb4859337e93f27e25e66c388863d666f2526e4b62f27)))))),
(b 164
(b 175
(k 0x2d46dbb46994b9d8c78b9daef222445ce4acacabda6664a7d4e43032a654e423f677231da2069f15e2d79590a348318eaadf5a624c638cb5195959e54908b5bbd55857e95917d95cec58bb4bc8cfa6c86a751)
(b 181
(k 0x8aa8c5556acb98460d6a28d2645d4baa99e75242254c2ad4ea5ad7b6f069a8eaeb11fa2e5ce2345c8cb2a74b5a9132d74b52e0cc258c2159b4b2ae29d4a2ae42d2d9a0d365d5d6b833a8a6acc738d359a9c30b4b3d966990a0a15722e453b259634dce75166bdb78e73275116a598d373d5d630516fb38751868d306a56694b15714261bfe0c32d173adbd6a2c76728a5ac734b5e8b358bbc699961334b5d8a5ae54a307451cabb1facb5e9593138358d1c4c94dc8ab25fcc2dbdce59ccf955c199fac96990acc6d92b53b9e8a17abfa16c66eccf882eed0acd1555960ab515e61af69723)
(b 174
(k 0x28d5c5fa24908b2d5e2f5117e5948aa9caf2ae538cd57ae68a2654b55e2e54454d6aaf0c3a78b5a9afe42544566ae75089d154f5314f95d94586ca2c6a32169c0cb18d328b17ab86c97f81d16a6544b1d1458863bed94c8a9a31ecac3a79453b454e56c3a5bbc5bca8d4e0654ece30e96186b334ec62cc7eae4c915ed3ac92b34261d4c81e0cb1b04546af5990c8c6868a596422ce5be069117ed5b4852d7f4514ba8b4c69bf69a3543bd66c33b5b747)
(k 0x1a703186e724258da653d8248458a25b232b532a75112229da7237384fc84215465ad4a55d622c58253d6ad381d34a6869d760747153b1d2c918a5818a5c8cfa123bbae54e6ccbe9a124d4c2eed381daca786342ac56a2154715f033bc4f97f65618b50a28d16561af5b74529a54f4e30d3e0bfd0c0e8b410dba39411b74720ea65d95917655ca0b0d7e265b70317a40e822ec53e158747153618cda0bbe8b27))))
(b 152
(b 181
(k 0x504a8937ae8b9a5cd4564a5ab2b926ee793893ae453e7449d728724eed0915cacd336914b0fa614a5d54abcd792712962c3353bf5581a1ced5c96f39d92589211222454eb92f45894153b25674d22255e4e206999a90331e34e2aa32ee32eaf352bb2714a69b7ce25445393569b2c34ebaa51a649d4ee7ce8e5103a6d776661457bbc9ab4ca6d6490881ae6836959ad43a8b53888d08d5cad45b6589f0b6850e2b524e8d739831339d0c23676365cea71528b526a29d1a6117a215332359b345659688969122b08b59bd664edb)
(b 178
(k 0xa72c7b315eb30b0c6706870d5ab85ad5ec22aeb914f8cacdfa5743ad8e6f59326467be64d6664eba60eae2d452a269646562594a1a6f5d19b5737e1870660ceb4bac87114b8cae41c6c2c9306c10eacdb1b4c585a657469d5eee58cb0d5d9a31253eb2fd0b3bacdcac8ab2feba674c8acea2d38cc842c6899b8a3e245ea9469d66322b387a68a3c6453b5696ed)
(b 170
(k 0x157233430b3b49633714e14f37b2b1e4de8eb69531967256953d054715e0eab9326b53254f37acb9c2e5b6ed19a564accded321)
(k 0x2aa5a6cae71cf5913e625620995addcc9d3efa197bbdd56519f85acd44a58b323eb91db4bacd34be96b29b4f698b90d3a8acdda2e57d1a78929e27da650c67e2464a654f510a769d34bc82c6ef6bb28a7c4d25cf1916a2254e659551c9a69bf59698a717aa576c54bca9a296c228ee7ae89f439815b9872cc6089f6595559b4cc1a1ed22d4a789f5cb9e925bc616d7933262ce9a32c931aab35a8d566c7c52d8eb321183c787129cd0b3439da6b251cbada4b4d664260cb4d65da12b9d5644aa1cba8b92ef9d8c8b959a9dcf411622eb4d8c8576074d0b35c9828a915a8d8da62cca72f2da963a8977a4c65ce16261eca5a566d32ca20da68b16651d0e234d5a942d8c159ac5a65356e20619dcebfa4c64a9839206694f9431465b58ad6432b))))
(b 132
(b 116
(k 0xc72c463ced2f16a4ae9a2d4a3cdd2fa2c54c98c9538c1a68756687eac586182df28a3f566c710e27e8b2b5acb42a2c75a9bf448cd25eb5132c7c18c791a8e3644dd8f592b32f58cd4b18ed0abb0b1e6a304a2ac65719)
(b 131
(k 0x3ab0ca094a12ec3ac8c397ac457953223375389914d9bd652e5045054e69599438bb249385649b110913ab1d2e528db14558d44a3d0566bd)
(b 161
(k 0x122cd0cd6c88d5987553ad460859cb43acd59b630a7619115ab554716a122cd115d28cdd4ad68a0cd5acb5fa235354542d59b591b65a959938b59ad4622c7)
(k 0x444529b658a9c4454e28b772cd8eb525e348992de7542853a5cb35e9931675152b348c8b3a0a5621cbbace5a163a8c44b0b1e6a32c4d4d2b316a8a8b3a08c715eb396863b566b8d18757a9a504b4c9c6acd54e8c888af567631199a86ac466f13ac8a50e2cd14adf2b2c724e53622b39d852d7459a443ed34a6891c98bdb7a9c2ce6e91c64448b3d4b5416a8cac5b32ba2b2453cbed246469f591593fa8b619694d2c3458a93b09fbbd3d2ba08a0b7e4e15f2d323150af3ad04429414b89f28f4152d242472268692566c22563263345a0c9d4e3232d15f791263353f411b64ae83275997d2a65145aa77276d977465fb5928a1fd2e60d842c70328e97a2c54428a2a9d7a1d5924dd6a17e5e5e51f10afd28f37598b160d058ec3))))
(b 144
(b 122
(k 0x21ca2d44588b16495f412324ac959d6837916a21e2e26495ac5f65055e4b444df5152ef415952f61d245aa764b45792ecd5359258c5ab1caf51df62bc3656217b6f5799c17b7796a1c9761a33591663068e4b55e4be56d3)
(k 0x34c4bacc598fb698c7093acc442d6aa2d50eb322a25e4d909212424d9ab4ea2cb2ca20cee6692f26b492dd7e45d8e36c43ad54759b54c88b7bc93b17665c86d2027e5e5a93ac8a8c84439354bd857e16e24d2f5528a5a67658eb25a4a8de65f212f219cbca4eb32d638850e742a45652f6925a49a99c7d8b95d92113b97bec97b0d628d26a2c5f6c92a22ee5a242cb2af2b9a92ba2ad4cd69c8c30e5621ca4becb4c86c25a443e24a299190cacbcd056610eb92b22c57a6acd622484a2945bca5c39af2b75658e21453f6a58f3a53f0b212c609a0e383b0b2e4263cdc2d4a7a9596112cb11f4558cada719))
(b 116
(k 0x13516b5551c6182dcaeaa2d66a4d4aed565e2c463a9e8b2328a6cc5dd165a5fc668b17dd565f03182535922159a4b4c2897dcd5f554ad6adf28e32ec6768850c7b3977aad14ed9b846b2e5719)
(k 0x44547186738e793c64598b3768b3618538a746c9dce8bb54aa8b92b22354e14fa93ad164e5a52f88c0c919475d8669452ed7327818bf15993c5c5797ee730daa39c3a9da48c91cbc5064f0346ae46a93b24ee746ad45c92e2230334af54f4927648d9e1aa719a903c292f45c8bd1cb1c658630b3bac8d51aa4eec7232ef19a287d96c6abb4578bb0d677b49894bd145da3248c97b3d356155e29d196196325f031ab511db19a2d245d949498a4c8d8617697a2db57e28abf2f265d649a90349996971968cadc578b1b3476da68a48c48d2f69618fbbca9d8e4d43b66ed50ee5154e5ad4315eabbeca4cec29dab459a95597c0e221dc25a715a9450d564ddceeaf22e22c6cb355f49292515861ab596492d25b458b84dd86894bddaa71865be2e76addbf15))))))⟩⟩⟩⟩⟩,
⟨⟨⟨⟨(b 103
(b 187
(k 0x23abf1b2a716d9b903206b3ca63ac319636e060cd4a52d030a74ba06db57841c74b396da5a5ca52530361cec356c26d8c3ca54e12ec36392d123696fc34b3907529614b45be86606522fe333781bb42fec229d4b958a72967b30ecb30646fb29a28aa79ac5c58d4a5844757771a59290a7528cb5cdd45db662632cd90ea4644bb0c52a0d4e2b5aa65d2ca2c5d7f31)
(b 181
(k 0x11726e32eee21696b3ca48e9671f6acacea52bacb2634b948476ab4b82e5c2b5de6f985297752ec2b696ef4ba2e15ea3256df65dbc769de2a33765ac46f94e3a8af5a9679b9632de65d6b4b0c36397f2ff4553d9d2e19337137c9ad5962b4638a738ad62f2314e1bec321aaf1376fadc586d2bf30a2bddaa2a9e5a514a28b9b68ae92d7695db8b0ec2bf0afba94b61c44a289bd8586c741652514a6d74a6dbc1356a255be15f49538836397714611522035ca646f848ae453abf267112236ca2a9d7236d5e61ab64703)
(k 0x4445be631f227432324c69652c76ca42934b98c675651477a5c2e662cb09ac1b795921acb5885ccc4868955cb2daa17e514ceed4a6073732e2eede5461a76cac8f94928b433562e524769678fd0e52162528d5c3c7e6232cb7997528c9659d432596b1192d518694c0e6e2bc86ddcbba94b7cdced958a7182c9131ac9358bddc8f94594d9ca2c0c60945bd90318359b1cde475f29620b319b9131435ab2cd95883ad2c9592b7db64868b598b2ede2632b053cde62cb6a93728a4deb2516ce970b598b2e462db1d1be29c4357e63d4f2d76cdc8e92986c8e0753)))
(b 181
(b 91
(b 147
(k 0xbf3522a6d3c2d6c5c9475f95b69db434c1d6a3b7bb977b88cf82d84778bb0ea2e556b569d54aa8a7b09118bcd461985a1853afcbbae69230c32d7f4726b0526a16abf61bb6c329)
(k 0x17726e3eeeeb3ca4958692cf714ae5232cacacf3f0e32d2522be3b4b8292b2ce2cea7768cb95ca45fe7e2ff3fac96325b3fb392d41d1da5c14eb97107b39530eacb44c65955a5cde62297778e905a88829459692d8eddca59852962160f379894b2c7678e9d5de16a1c4c2ef16aa76f8ed2a7675dc9bc4e538323a4de522be3cd2b0f376a5675bb913a9ca6ea414546565b47596b126220da644d4e0a7c2cb60a3cc9927e89d4cb0d05be5dc72977588995abb49ac1453977c2c4e522bb0515f6344d9620a4172f3f0d3828c9b1d9e3b5b20a3bcdf618ad28b1d0a66114b56d7d4e29df65d419adc29e5abb1e6b110556ae4678b9458df1e6b1618cf1bfd523abb12dbaa962fca5c77ae15539f675bb87da9cb71be56afc8290553a3abb176b94c88297598aec215164d56e2457e20d455da9d562c42fdc2a72628eb959747))
(b 97
(k 0x20c419536196a6b66e30e8f2926e51da7232ba2fc5268e83ba94915f619a9372ba3b4a21e73f4cd85862fd43a293f223432233718e2dd7e1d5a76d0c7b88bf15e5f2ef53146751474176d84578b569d565a4fcaeb1c31d4e2bb051a7552de743ee0a30da7711556995563d16470316a40c4cad73a23c5866275262b518e95ad947256b5838c8a8c51ad63acb)
(b 85
(k 0xbb26f051725dc98e5cea626a24745db4e4755122555761558650869aed055cd1c5f8c36393544c648bab26b2ed51ca39671875963c8d4e14e5becec92ce6958eb510acd779472ab675da5cb78c75a97118e476aab39d447583d2ad49f879568635abb5de0c7bbad64648c23a6f57aec5dae68f171be48e6a4d71a0a353b245766a4a5beb5828c9386261cc98cd4648d35a9935cc8cb39115a905abc76aa2e68ecb30a09a4a506ed5f8bf2ee1d55eef106b731f3510618d232330b291da252af3acdd8e66d0d14e4d58eaf145949812d58eed14e4dd8ec35686f155638c9ddcc7d2e0b2330a566224fe926160b2926e2bc77b1d05b08c72feda17711aacb57303)
(k 0x2bcc191d26397829d482875b3c8c29d722e6ef471762ec6198eef1a631d4f235a9670b542c8d9a9723a2d48ee5c5a99325b573ae0d5b17347778a0ad5be34f470ad63ad6471714e445860c75314679638a2838c1482aae5a2c2af91b4c918bb9c71e29d292ab2331b1d6a2ec2bce293222c324629e5a48c586af2d3addc4d622566924b4d3aaaad415cc0c6981c5f6a7256416b65563ad32064d5a6c75a95911daac1572cb))))
(b 187
(b 85
(k 0x107132da5cd8641d7244c62e3ad3add1430e06a2ab211d61d660eed206b98bfb0bed0d2da5b6b62aabb5c853c746fd65a6295da5b61a7da872d1033ed459fcd4618d317252da719a28c72eb614b61a2e483a944657e5cc0ddb371a61ed8234aee43522304a2d2d723057352df7230a2a9d5a14e41d7f611517794ed39ac5c32cd22eaa7196d9529722c30720e431774517629b7553a0ca5a4658b0c12ea5ba969a5c657f31)
(b 91
(k 0x62c526266163b291a64a54f374ac828a7c2b063ceb25adb3312627d8bb678fb0835da9d724b453cc45d8a7106bb89b4c89b7d8633ca28cf98a9c8e83fa9e524b5bec35f83c8c33888b5cab43cb94798df0eebb15a39388ad309738313fbf9ca691b2226c319ebf5690772a04958ed82931226a76cdac19e7e8195b89ac4fbbb9d4baa1a6168a2ed1637c6f93730b133aca4839452b30794c758634caad1494d667e516329592b7d905366635314e4adbe29e6237c9b94b2c37598c657e8ed047d949538b9176a70aad157319698d916b5ca9e6220f3128a66663195faac2e5a645d4e58e322fdf62e479a9c53961177698cafe62cb)
(k 0x36423586af27ed315e365864c498abc3ab4eee691318994517f31d691d1bf0d1b2d31a731ac9375150d81a44a89964fdb223a5ae6f4581ae44ada640d2a42bec5c95325a75173948f38ecfe06ed)))
(b 97
(k 0x313712146cddc6c9962567d86a546389fd5429d9305ac898b25973725647c9fc1453c4c6ccac4de624fe260b7319598eee19305a0882851c163e89cc53714f2b65a945167e4de3228b2991c0c527369a9411924a58759989a526b1925359a194120b5940e6e46656ed2aa56e265167e4145aca50d9b8ed958d308ecfddb290773106776cdcab831ad67e1973aca5da2d6464a491d566e8926238b294167e52626227299ba96b24649bb240fb9f578b5648af4ad4b310df8985b9592b98c34988a595bed9644c9fcb44a65a2eea589d143befe464cbcfe0a95cc5b24d4b6a3b2d0b7698b0b0e524a63a4a5f6554b0ca6b234c96c768b3f21a30c5fd849ab1cb6993b087563cb5db3727e30cd3a2c8e0753)
(k 0x4dc9ba575126e17337e289fbbee252e572927e27ed37692b7d8cb12b9ad2e630528a414a5dde624148c9b52e23b2fe0b319f959159828acc160e759b85b0adafd2e57972624c6aa2ef318294576882d9ceda18a2ca6264c4416639d20a41663070b526a62ed9be0c768df263552630516a2ceb5bbbb63e5547dc1498dfc98bb67e252b0bb66e474a29458e899197596cca4accde275b25a5163a34cfb2c3592ab4528b3520a3b687290ed5aa531d9f9631862fca717f6196bb66f03))))),
(b 123
(k 0x1a46f91d69aa437df6c50fb86a8426cf25a89b166fb509524927e19a9b12b5bbed8a1a66f0c7c2d5d525d24237d4263890e14cd61b949190d24c9289b86925619f6c719256da73919a2cc2d5be69b5821b4cfb26d3e3067540d5b468c724adf61c848688f54d1e76992ee5df2e818d39f92b1a71530a4adb22cdf6d71317c835ce36b69c1c4e5a6e5a38791a452c822cca1b5924598696999a5d25213a6990895a3a64909973a8d3818468df61c86b623ab3a3b9676a5)
(b 172
(b 187
(k 0x27ec51e63ccdeb90c5bb86918598ae54f1aefb46cbc7d87da35821aefb6c94f0d79dc0c40e76955ca644c5e634c34f02652569e34c1a53ba716f69d0d6b3940b2af5398af39d93f27f2f0d781a64f35c87725f034fc132df132b33297272a7460b15f6b124e8e8af59893a2d4e49ce5177070b979a7f3b7c8e50d786a76756f833a9c9fac49fcede241c6056235d4641d5f7d20e72aa56716b5cceda6a5)
(b 181
(k 0xb516a2d5b6af30c50d8a2d34324b615ab4c3a853e4ab54c8d31e637e5eb558e6c4f897abc584b0e155fa75a8c7628adabece2d453ec2236ceb907152b25e25a4b496fa1ab78518a276ce31e0761699677cce4a98c9af993a7899a356f15b29f9369cbc37e5e5bcbee4e9f975a94334f2f36f6f6296f14b7d1325a54a9f18a5ad6a8d15d52b0eee31c4c41af8597ad69ed381c845de9e53d7731e2074f97977a1881c96d6b52d657e86c54695d15397e9ca1a5ec513f13a5d698a1969a7abad397c0d625a4b2dacae8d7b4d3d5f28640cdd9d6bb771a7af98534eb1b5cfd4b2b)
(k 0x28486ce4a7c8440f272b27e1d4a5cb8c9d3f0e4ac29657931af518195327f2b2422634395890a952b871439092b7db144c66703afac4869436992b69cfa4c5723545794b6388195c3521bb895b5c4adbeb17d8af15f212569f1af650c7699931a70dc085755f0d6bac69e2e47553ece17293c34235aedb0fa4e8c2d2c5cd3c8ad0d1a54c2a56a28cfb4f58b4cf1818235b70d1462571540ddc3aae58a1c46ba8458852da6b586953989252bad7a7cac4561b39051b4eca544a9a3434d6a54662b16bc854b2f)))
(b 116
(b 163
(k 0x4655d354a69f6979479dd54b19a7a38fb8ccd464851e87614bcae923b4cee4246491abe6af9123a68d087db28e72c36391d35479594d9dc74919a7978c740e8614d90c0e772522e236c62c4959dc5a83bcacc8d3d636f6f8b5294a7843ad67672a343ed5f152a615346e0656654c2abe9e2bc57d54dbd867690ac606153c0cac519558ad8cafc846483bda49ad85634f8c98522e9da64588719dbc458643192c22e6b14e89dac58afb5368f39)
(b 91
(k 0xb106fd86772526717173150b5456764beca5ae3254c8bcec58cbe666916b8c8d797853d6226f2f1916303a993911f25596772b2664ac2c51d72ccea62c50721ad797895ad45892f4e9935ad6c8e898df69f3309ccbd6a1c663039dc8450e2a1c67623a4e62b2f27e29e864fd633bad8a9ac48e8719289998cee66af2d2277398b85b1ae2de0e77262f920f398c8774bc6c939549399dcc49dcae2a16e9b2cc3894d51931574b72b14e35e62af8e9192bb1d20e58633391524e4b4ace0e272b19d9196bcc64347)
(b 97
(k 0x133263230c7928ada36433b14653e7248d8e53e432f0876488eccc64c8ea656e5e11b5b4551d08dadc84b2cae767524655c6a55e861a53229c909f4476b6fb11db2863cce4b4f9792516192b1c9789c9616fe4eaf212cb2b48e76b514f999231cb331f62ec9c95798a8cfb2ba993116a4c4fb9f14e54e56fb11eb923a1b746c76fb4f97939059c36573127315161478b563c96770324206b193489fb05f62a65e49491cac5191d5ac8451abc4ac8ad6e724566a4e454d864ac79db149883acadf61969e23b5712b476ae1de7e75243039d92b11e18f211671d3292b81cec8c8994651d32d3c63ae53a4c495d3db22e48abec908a38a8a78eced8b47)
(b 85
(k 0xb9193571619293121a5f90826e15652cf3322b6f9cad4518b91b3573a9252624eeba92c843493badce419abd6b2f0af2a8552e53a2bc5491751995b347)
(k 0x10390b0ccd28e3c6060e3472630337ae42e8b74e8c757830d0e8e9a546c51f63ec7d95b2cdfc9238f33ab921594beccc7dc0ce255c95c0e86b5206275b255cb3ccc4958e9c939272c78ad6c9f977ad92b9dc0c6384fa3cd670c538b49cc5d0e6b91551df4919039095d8e8df8ad4d6a18ea718f3b15231d3e31d4e1655f7d628d5277391316ad5c9195d8a892d944621c98a8d4e277339cad456e7229cadce676c52aa48e9a4567224a49686b59dc0c5493f8b8a75c9157dd1c4ee66246b9ab8aae1492a73652af3348d6a272c7286a36291516a592723563a6f2aa4ee56fb50e06485310a7aec7539a3df4a785ad545a8b5abc845cb1c8ab547d8fb5cd1f06173571950319ac518e50d46b53495719a33546c52aab293999ab6b59de9c4e57215ea322b85256fb22b435ad4d1b2f)))))
(b 102
(k 0x30c7d8c79dbc44bc8d8a3da65697becc8877b4cede31514a35c61ac46ba942ccee87b48a38990e2a55095ef14b8588c5a94ee117a957bc56f3126211b4b579860995c8a152cc4978cd9d899a3c843588d59abdaf1d23621c3b925b0abcc99d93526b4728f1b15f2f8b8a50ee3064ab12bf15166294ef4798ce45aaa616a9f16ac32324f586a39d636192a12369f30c4e8875cd1d322e4a79579087dc7531486fb2f13990939b0c6c9c99b3b468adcfc72ccc48633471398cc6d2f1339099246d733b5292f2a73315399ce44ccabce6434f14a294b5d5ea655e5e2e419ceea5a3cc48d8b597bec2bc639d4958e89d139639d457a568e51d4a1f7518dced62f9)
(b 207
(k 0x2745acec4c4579f52a6287d1314ad5c485beb525703a989cc746fcac6f98b219d8e721b4f15e4c6433b232fba3ac4b48c92a2db8e92b2af3b7c864ac464ad44cabc588875a8b1578af64be4aab9e731b)
(k 0xc71e6b9115b4a728ea948e98e20640eef699095b243039c8b9a38f914e37e7248df28ee14485bf4318afb4687724aa724a73ce47dbe51d52cec98957958c9918b53149c8f990a3b5740e76294f91f7394768eb1087788c35385acec61b6e3a58c95d2c9a96390c65f218a63bec7dabc668c98c8fba3be6731b1b631caa891a3e562968e90cc6d20b547c6cad863ac6c3210c7242b56f91998b9e722c451d63312322734f55e662968f210b5978b558c8ca09238c96b51e731b7c9553033d155998b528ea5958b191be44d94758a2a11eb12965731868335471b11eb11623551a28d4a46c99a959224d6af90b5978c38db6e3b53))))))⟩,
⟨(b 145
(b 112
(k 0x9cc6429d62c7162b90e763b8c56d929595b9dbc4918a923250d6abf13ab9738c77193127f592b73b78d4c82891ae5ce27759788a7272bf212e314e9dbc6c29f27a434c771909564b978ca44d8937886913e9b10e1a2a7adbc4af11982a4eb99d92743dea414aad5e42fd24220ae32e4bbafdce48dea3d48690d629e25dd7273aa8f5165738697ab1cbf0c3b9ecab93c5264c4604ada458e39de35916582967adcee4f37)
(k 0x27c76869649a2b7242ab0ea5892309f8cbb42a72394c05a2192d12ad8ef11624492308b534a5b222da2f50ad5896e6084fafc82ba4999354fbd44f95b5695513f011d3359badd8e2ac2287b569014fa9c53ba59229c4fd4c1a54e78cdda2e714a1295fa4dda49c13d06bf1295fc14499197384f9333aa4d0f76a9c49ba5926a8a74dc64d649bc3424dfa534faf56296120b7720b5921e39e0a21c2c67691126c9ada2c234da306b249dea26e7326709739daa71226042c5233b86891116ad7389f2b3530ab9dca592e92ce41494d65924fdda2b50573c658ee3))
(b 115
(k 0x31c266cf78c550918f2114e38df2182a7738bf18f4f78c3c789921c7213d58e3b47ab1d6e5f8cf2323d6b65092182b1c8cafc2c5da748b18abc53f531f23b5263b5ea29cbf17eab658a71273943c8bb2de248c8cc8498c3d8efd21a21eed99919958a719ec509371afc82879adb1c27d7e65bc67648478bb4788f11e3bbb08e3a48c53a6ce32715416b73b14e435e32baf8768835fb8ccb27643eb62be0ac719222c6719e39a7d0d5fbc69e31cada1e53ea656c71e7e76c91c70d27631dd301276f591ca49d89dc55e2f70af6289dabc5bb258e0e2c918e33e02e99489db3cf72764e602bf182325964e49dcad7ef18a8e9256a714ef922e53a76c77a8b723233dd2c53dc648c9a99539d85bc66622c5a31935374b1e4337)
(b 127
(b 110
(b 172
(k 0x14f163371be37e470d13734a9e48c47d95062b49eac59e54e6af50b12177d26f2118aab7c9212868d2466a516b17a8c51415899cf50cf0d4f94f13e91193589a4b95bc0457828c04ac86782b8d560e6f5438cf3e5015b8cf202674fb241e5c65795b3e56e1c6b715e9f08aab628cb5a85510e7108a915686707f71adc2290571aacb3a3480a1a9f21d7257ca7891b8971438afadddca794f28e1c1896b6ac36e1f6f371e2829539bc0d633b)
(k 0x4fc7a903351730922f210aa21e2f0f0426df0e15b7ac8eee28651abcec558c5106c97189f0af55be4398515c89f73b8c48b2e6a0cb2cae39fa453113ec94361220a53e2ef905963e769190d845b8af9a8a17187a8412cceca78612f26d7aae5623d4b71724156f3524e4ed72e32464267e48442c0e76b14890f212b115e5bcd4ad851938b1ac8b79abd4155624fcabced2241572e3568d51623d5aa5527e911633b1355b942c91424166a9dae53f5316227717216b1a09411f22e5c69315e21b5521b05318ad3aa7c9e83ab9f1a5dc64d4eaa2bc2e61ae382adc648c9ac86786a024155eab0d55789f5cb2e6a2f7770937c9795bcd422b475919241676e32f205f774eeea47ac64337))
(b 114
(k 0x349297188e94d3edf57b248a853c54488915bc85be485eeb10872993b4f8e3276c93d50127721949291c71536f3b277219b857b2deec50977a955113213dd6ead)
(k 0x24c9d89ccec9dc8652b72722be029f1224d5152bf210abc493f3b9b8b2c142de76df949fae308727df213f0f538f721f554856e50caf24ea726e1e556c509f0459ac1556b97190910626652e3454456b64556aa709dc3dfa43e0a2958a133295c8751124cd6d1d57a7dbec91057389dce490d8490cdc5391d7b9217ea4c538e782aad8a122f52aa8f2424ed562adc64edcf055c88286757ca48287b628735c92957d648a8b5648b0c3d1d13f0557cec578af20a9115e9f878f78ab9cac9c653cb3cecaccdc48c3e0b0d27611f4f949ee61c5ca766f216f8b516a2e48f16aa73485cc5527391be071acb244bcc66a564b9276df94c149c955454b8cd6b24ec0293b3582abde2cb26e53c98ae596d5)))
(b 136
(k 0xd51cacb1c618f299fa660a76292163a1c8ad6e6e4fc85cf44de17032173320238e129ac8c4c64638d72d52622b70b638c718f9b2b739554d60c2c7508f93ea4ecf1314d94e55429cd4a0c9cab95b9fc258ecba9ac48195324ee3252e54dd626299240c18e6ba9a52b16792716a4247ec9d62c765cec9893b2775b1c73f638e7056db28321663663092172758885ab4a77193f213314fb1c6c8c7568bbb1c489aca158b3cb68b1939cacba98a727a24d4ee32f216e6316ee31c6a7aa93917d53d5526c77e8588b123e7acf1b24fd5b4993d27b772db3f2f35bb293b1c765c294f1633d2db3f67b1e530f)
(b 124
(b 157
(k 0x2fc3b532cf27e6496d76b1c4d69e3255b9d8e7212c5156c99f8cb126bf13f57b7c64b1c738e7498e784a9d3e24c24e7ec756d84728b7568bbb9c85bb448aa424616ad6393b1779d95291659aa56c354a7a9c4da4d3fb10df29d3f5964d4c136a762891639179d95711963d654f1bebbced9290bf4316b653e422661a53ca9ddc8298a5b617712da4f45bdb453c14d24fceb8729e2367f5b6494f15acf16272b1ddb29)
(k 0x3b44a6b6c92b6d527e639ce86919233379090910b94c3419f0b6f9052530b63c8428a424fe12eda9ac45684a46453b247eb2e66416062b74314f6162929212cb19694b1c65865d4cfb4d0c3c865218f21a9863c866f19109949daa71536f8c52c37d18f53848af94cfd6215b091bec11624a572cb1822cf29999a92537791b251a20c948adabc30a7dbec91624a5062c53e2e4b156b3c29d5e2fc6fcdcce2bdfa19f294fb2d333b))
(k 0x1292664342d58ee748563532b6c687bd6c2c6b6df2c22b7577ba52f19c89d90cec95921589290f7adbc456def6d4acb0c86771515e4d4af843b167e4d4bec26ae6914e212c743ac5ce1dcc91633b277216f8e71caaf15b6fc142a4abaeeb173b1d214acd5a996d15e56662f115e528695a8bf64b7c8b91942493738b50e629d26c90979cc85bf614f882cfcad8afa78af16b05acb242b33b82c342d69f213c65248c9fce50516f2b2b2c927e4fdcf312570d30e4acada96ae416cebbced217b8e50d25360adf23217f35498994d98f20b3b13f596fb242bcaca6c2dd22c7aac5c5ac85fb0f)))))),
⟨(b 141
(b 122
(k 0x3a9b4658fd3ad5c9c88f246c7328a9e1c32dad5b9ba744e66e605252825b3f5861b48f92986a45395f8af23e9f6793749c2fc8c9cbf4a0aaf1f13b26c958e851864fc6788fb5c9a85488da32d467ea94215a624ad3868ada4642ed)
(b 110
(k 0x22c5d8754585d48ab49e91d819232735799a14998819d55a4ed231db332d703429332b64267a9ba1442885208bb9b55b031153a88acf50aed09ebcb5893a9a6e4ac654dc55e56c192b11584f26a7035691f4cd2327737133a28acc76a7034290927623a8522a22e3bc9a9c0c8eccdda612ae184b89b60654d7a28c84cf5da55ca9c249ea8a495519bc8c5fea64966e19e8b0342dec5e893e0cd7908a9c0c4ecf62a2e25466e3f6b68522a28a857ee0e4747)
(k 0x11f048c750ab926e4753e27d4aa72a60da9b2068f89b9b9fea229c81c753e14f538aab4bb945919511228f0bb84bb4a7938c0a1523129b2c8481c5423d4a1ce8342d2451d23275fb5c8fa7a8e8f91f2a55c846a8d4e5fb2c5b88ec0d5a2edda1872948c4fc750a54436ab429eae8ea142163aed2064755a475da17991a9d1d428b75e48c51c0c13f1d81ab45c6725963a5166e4dd4f1471d81a14928a38ebb6f648c51c0c9d11d2356eed23a476665548eb3e4694a155e2fcaeaaa3b65715172596f695c8e8ed3)))
(b 183
(k 0x1512aad3494a8c7ca0c4407dfa34ccd94e522ecaab4caeca63a2bb2918e2edaf7388bb454465b4cabd4e3a40e224a494c9ca8851ab4ef2ab51be9712a2d7a996b2137394c745c8c362c45db6d1be40dce30c53b14c776965928a509ea2d8ae78f90315e51d87491725b5a654ddb578ed64628df0bf6188b57b163e564638a762bf499d06225c4629514dd24a8d54618fd63cf62b450d36f8df14994f4c938c234d5e445bf975296b186df17794b4cc7768d351456d86526ef29129478afadc458a454a499bb9c46073b)
(b 106
(b 211
(k 0x3b43489e8ad94d75db9f11f528c511228cee1f552a512e1ca2863c946a9f48698e759b9112235d0be29e5325768a7242df2b637e531121b3d528948a58888ba29d46f892946524467a9162bcc9e92b242f92773d29f1d23b7d29e2a63ad32e65ee9e9dc46ba2ec91ca4a694fbdb4c9d93ba188ba7c464a4acb8c8c4a57f211719ec5457ee311a2c0c5190379828c82d31fa2ee3a4f622ed025049231be91549951a514698959f4b9378b95b8699f5ae8d3a8bb01d44a8c63a2c9593d32a455a3cc5b93d9da442e8915b89ea4676630ce1a4c22230348a2c3aaa58b57)
(b 197
(k 0x125bda14909f4ac890e14fb9f12515b5d24bab42cec4346fc950b4f242488519228d111538d569884d75be85a78df2663f5be859dd5c8e91d86981a7d1cd3b3e214cfe5c88d5e76c50cfb4c48b7c5f877699bf9723b474290d29f1179a94a49294f53b27b6d8a87ecccdf908c0ccc14a5fc08a9a7bcc92b9c9dbf622ed)
(b 225
(k 0x14f025948a9a78d461e5237e9e2a67b9715a37d3a2b45c8faf3123a9a748a24494eccea53c9d52cdc488a9c3b149e8df0ff29cf96b14f4553d654f5e6ed13b4e8df1533d257233289d244ea2449eced8a2233d76d5cbc88388a7a39c69c3432c9dafe5321276276c786c446069f1d27a3ce7715ae93d23aed2573b3234fab94d2b3432873b063a136d948f388d3e4b03)
(b 190
(k 0xd3122bf246df26623e071117f1d1be13a91d9862ccc88c0e762fe9e3f46fc95da8b17e172cb9b829629da81af437c86ded224cd4a37dda43465cecedd793b3b53261cf32aedf15740e9e76decfaa9)
(b 204
(k 0x4aca9d3ca7cf4779450fb4f94a7b8733e2157224329529079d94f2449dbf465c1dbe276cbd7cafe0d6b7989ec341e92142e7c5150ab92422144aa508594d3ef73728a57ca2cf72e0c2a5c38359db142d6a9bcca7eae529ebb4958a7b2dbe435de4de46223419ed5ca794f9491529f2522a4ee4ac7b68bf30b25698cb277237c90d9e8acd7545050e7d070d36e436f74f88c0c658bf959830bf94cad4f526422db375262a2a75712933a164747)
(k 0x12926e57e77590c3c8653492da61eca3036d596074f2b254d59529475c892c85da2b240ea7819d894c8494c469f3313d9bc7c9e8af95394cdc94d1c35e8eb90bf6ba964226e5ee8f2114a4873f5f35eb2605430c765cf61a2bc99116c7346ad063af88b949ae8528dda524c087f5fca42fe0725a78613b457d0ac513dcbcdc868a9cf62a92c0e775d21a2fc3eb9c3ec373e37c90bf5da2de9e32e7624f2114fac94f2edc44891576d7cac9155c91576a9eb712799860ea7159ececc62149115d69a22ed2221f64b4f0df889659bced5217e7f30349293153f5af5721a48c8b948df13b91d2437e4291ca45fc355e51ca4ca457f533d8a8df1bf2324e91ca5fb45))))))
(b 92
(k 0x12514a2169a48d6ecf1518fcd452b7c4790346888d6c5cc950b4f18a32d4a446d2474abc7e9a42442c7cadc469e314628b2e0e7b1f14962c9467c7431e7a55e0711bbb9c4892311148b15ce26ed71ae8510ac55cd1432865ab891d6cadd5d0a2bc88b4e0634c5dcdacf32d4a39c428b45fcda34d0baf2bcf362cec9d92935c605bea2b1cbbb4e2a2f4478a2a5d5a42b146f8a9303292f8938192573b1e22564b2dde3aed)
(k 0x4761acf2844dcda475aeb921a55cea528d742afc569a3428ad252a52142ed5a4754703bdb4c4297719692d3e42df17eed2ee1d4855f8bf768f31044da4465a9488cec5fbb58a6f8bf18ead12231eee7529e8521aa52ee28e91868a590888c3676c51be17c3b9292aefd2fa34751112fa158e3cc86ca420d131162bb6b68b0754d8bf122b96b8b910a217922d10a4de9edf1335cd1da617c2f8df3e94f76afc88ae49d89bb7d474889b32681a461a40dce51ca39d49d929a3a15722e6911112fd5c51d29444ff0376b1ca78c7869ce2ed72cb1239b89bca75e2dca7d5c48a14ed6f98710b23a3b4ed21f437f369ba8e6518e751222446fb4d7e37c4d63a148a8df1775769826ca4174bf5763bb6b699))))),
(b 107
(b 73
(k 0xe32333923b771c648e0a29672366be4e6ae9796f177a58e748d5db32af6b95d1448ebe5ce5e20b77abc848a923296cd9cc5c42aae55c4510a30646abb367255e5a55c22885819a4a53054b95d8cb789f16181d359f0b64756b670c297c9c8e3a4a9e07a71cf7f4286116f66a741b6de2bd6a491852fa3a4154e85b595129b396acae977a8e7c9cd2e5e4142d673612a24be732b0b565c74828cb95903b0a9eaf3b)
(b 91
(k 0xa1c14b1ce4a2caca4a8af11458991354b0c8f83948a2c97b34828958863247d9ac10da22cd244cd6123397789143a9c459397885d66848b8c45d0c286ef349254f3b)
(b 79
(k 0x12f1b2465821659b6327227d0a20c895788995bec4485166c5c539170498193973814b1963578e7363ec31a9ca2910458e442c649e15f3915f1524705be88a929c1d16ce2bc9f15e1d4728ba889d289351b72f73ae429df62dc559749186d14f15279df910ab369154597cce22f3920763103b5cac7dd1c42973b5d2c28e57432ae476ef2fbe851aee1b56b45b39432576b52cbbcbcd9a8a264e482a8c828af97c8dce69)
(k 0xb710ab513e2d48ea2d96475861b6c62bc73a15f62af478baa428a2e1dc397da24a581adacda2bd6a28c5790545924a8ad482aa6ae4548ab0ce342ae48ba5e25e9f6cc722dca599b84a5e9f2894722e5465e9f30e769115222e9a2fc89c5451a6c31a9c5aa74a96183b23c97a3aa308ea2c6dd244ea713911736a9d0a7515e17e7551a24538419b50e19b51519175fa448f86dcb5163ba756e1165d172750ba4bd16a923e455169d22a23e92549051071545a155617f4525a5466a334b5bee72342858e9ec29eae96853a1c3ecbfa75acb3d5e760929116a525f6859593ba1c0c8a91d30b159d94533655ed6fb29b3b9cc248aa3a5ac42a9c91b3673171519d871cef0238d45a59032a2cd9ccbd3e69))))
(b 99
(b 152
(k 0x14b0a6a1e3c27e9a367ab11b23a2cac5353e5ec1668dd0df4b29236befa48e9a9fa298f099db90e27d7e27dcb7da7ce49094528a69be94f247454fcdcd0967949859bc54366ae2ae5866f83183d5d2e8a52ca588144eacc2a32c9e0e9f351511335d9090316fc2e267226e993565de0651706a524639ede48e965a49cd360669be94d2ab4b17390d4431f6f40f0a5bcb7c0e9b390e248d0a4acb932723bed153e64c8eddd67272cb40e2a55cc9e0cd594fc1d2e6b3b)
(b 166
(k 0x13b11a4ecb64eeaecb29a5bdbe646325ce46524a6cec46d4c1ac519a53e63cc8dad1b4f81ce440e9e4bc4670653ee660e878f468cb1d5518cb6b9f412ed7c8d444c89d34afed648c4bafd8729)
(k 0x4bcdf132276df13289d587b1be9fb799b296992973b91848a7c4fa04a7a94b396ba7a3606454a794b6f94f8c8d1a8663e5f4bdfa745381c53f4b6f93b77dbca298b2aefba596f9dc8c468b7584de234fe5345bed252491e469b3b14653676535ca6371f4f4f89f17346bee2b0334ce454e9e53c30d136f13b97c8c7d8b5d269e4e67703409490714fce49dead4a4546587181cecea0e481cec3bcb22d64181a0453e068d2d6a5428a5b7ca589263d4d28b7797c8c2949d9fc48e8a5a4c8d36769f9c8db2d75194c0cd32b27629e465459629c1a65e5454b3b6f881cecdba49151f61a6dedf1854690214ae559852d3cfb4fc0c318cb4f88d599e3239c9353272d2a248e6a5865b3b1858a8b0c56e295d14b797111a6314a9fa796f2a2a59dce5de544a8cac3be7232739c789d9ad3ca196b95d1652af)))
(b 119
(k 0x484af93960bbc949293bb2c3a8a3afe530511394935828b70b39cc16d2a728e7792113347658306d7298194b051c86072b28e11a7d59ce458e8f3582d349690528f4f94b6c4e92b6591581b0c3b8b0afe420d34f28e7709da7c14a7c866a514b93065616ea313a6b4c3d268e2cf479aafca1c567319)
(b 101
(b 87
(k 0xe30778ad1c1d5c66d842a65f62431d179a88694fce69b2325a0eefb3c6730322a32c29677a3afc398c12d87134a7c9ba93159cc644c885183032d74ba383aa64a7ade7253ca5bedc661ca7c0e432929653cb0d2c3ada4ab94ba3d342fdcecd9c96548ca2c566e232cb9a87532251e9627e074d1164dcea90da67705)
(k 0x26434c548c87b1374cb9ceb0509dd36968c947948c31674d2c719918a69b4d7465291cf053a92317991d1c9d875a2c1532a713b558d73d92f8a915618439d45182d359194492953adc94b5d1522ac334c0c51e324e4421452236c9f22aa9272af12b81c14ea4a475133051524552f194492927303061f34a659c8c464a4c8d0a48e0a6b10a17c9e45a1c8295ed75394715782cd471cbc2bdaf290ea2be473965a34a293922a54e72898c845cdc8aa9c42845dae96758286d2769706d6ba2d9658c9c99f9d8ea38dac456fe53676852560c319e1b049ccbe06a5))
(b 105
(k 0xfb1f74f1f683414a68fb2c319484ee27c9ad3e0a810ae3bd0312b7dc8d3e6188cd2c226f22d23e48f3e7d14b8c929a395f60cd4dce46fb2464e5df174ca1440c1ad1e724e43ea8c6dabc45ec6335f6184fb7319a2bc81ce5ca4a69219b39778a6ca65b4f2f93528e37e461dd4d8187713e9d8cce4519f6586420dd5f290cd9cbbc9cc150615efb2048189d40f7c81f0c53d131f3889cb2cb1c163a3ec7136e5ae067d07ab5a26568d08219a2122b37c18c325621d0652ce31910aa7a394f16bb0945b694b60e9e416423bcb0c14c3139b091538c6482a9ec7374e897e0d2b0ba3940729c813296320f0e06a5)
(k 0x2cc94b0c5994f818a5b0c59cd5968d09a94fa3c657e4a48c9dca3b8c81c8586a514e29cea2dc61c8c5b9d5321d552196a314b71b0c94842ca706b324245d0a29d860859cdcc9c8a742c756723468df226cb4144e6fe2cd0a09464d671316685c198458d6e755296712951b8c5296135645247150be898ef42a7e7213f399092314b2971a0abf1de3bef226646216a21de858e88d29f21948bf272ef14f2314e1ee3b3b82acd3acd))))))⟩⟩⟩,
⟨⟨(b 110
(b 106
(k 0x92a9c3a5464954e9121e16484c2c8574a847488f1d30f11f035180af1194a5d4ebd0ea1d41d68edf50b0420ca26083aa2ca71db0f08bc9507035eaa488875216527e9610bdb8a3d0d8489ba3d825c44dd7a76a3cb087f72c36065b44dcb24ddb93fd843a88348afca72864ab121a45e824a5fa22c7f88722f5b24eed87a4c27a9e4aad)
(k 0x10b15624a9756ba44b8a768937608ab92581c3d5b1703fa556249c8192f12b2536cdc3f93792af49bab5d2257034dc97a6e4dca8c0cb0c957a24b3756ba64206f4aba4b39359b8959f9378c8b0cd606bd8ba448c8a74487526ea71379293f84c65221be8f5856d25f0d27f1d05faa8e5b096d948759bc95160be592124de4b190bea711984b95524a44a5122252a425631911754a9da217f291633b232ff16249632496170f569251bc5888f5492545909519034bc6428c973aa9d7aed1624961e25f2526f290ff56827e532f2c24a4bf2558d6d161fe93126d1146bd212495da9bac6324244fd630f85847a5461c4aa111e26f418b87512e952864aab094de52e4de2e4a64ab70a168889ac88f848592230b1173792ac5d24bc9792711f458492f5104bc4487d165f412a217eb32924e37f021ff5b4dd27acc954ec9))
(b 104
(b 161
(k 0x40ca52062beaf99af45155ed114a1d57a56da32f2ca22c9aab44c935a2b46b62b497af586524446934f8c94915bb10ea3052b9b9f8a2ccc4ac9edf0f)
(b 126
(k 0x46451e3244bfcc124e49e3212b35106c32e7198a9650a791d252714f114765eb12165144d64b6124b1110a4ac9d630f)
(b 156
(k 0x1d4ff1824a65e4a49b89594b7e4ab121e37c6fd86521116fd3e5e919291230f9387510a0dab154875609f44bd62ed1371db2f58a44a5ada649b911979299189bcbdab4d17a1d4a7935621bebd3d8991bebd26eb1818b152b0c1b457d4d630b)
(k 0x9524e395be9797c939ec135a2c126a29ca3a662a26647030fa37d4ea5042a665229cd52224469e2a5aa5f9795d1628510a214999481aac450c2e1e5ed3e4a4ec22911a2822cec45cbcfa4a4eab1116122934c90f3aab49b853c568abd818b124b2f2262c65e21497ac62b451294289156ced4ac32522ee3a4cc27d762ec8651e86428859cd4752d6329528bd26b192920e62a587618785de0633291865866a2c458abe6617ac39bc548ca2b1d819370b156cec58db4ff13e49d5a13f3b21735b0c3c244c222c4995d6fabc294e6c3b08459bf810fec3a490f2bac3b6ca64a37c30e530f2ee2c6db152da5262b2549cb68bd9fc765eed))))
(b 122
(b 111
(k 0x10c8a96c2930992a5c0e67b978654ba844788f38841cfd42a521242cfa1d54e1641d7061d6222169e7d05994a9d3216435508a70a22161f250ea4fc252a29c41d0a992524866e59e5ee92169fc3d12224a987444cac3aa554aaf2524a4a49494acee122362e0ed22a440c542449213a88e9f48ba9dda8d11d27f4122f5176a665e27c5092f48499c5f36430e24252a44d0d4abb15e2ec5dd9dfe8792b4ed4ac127e0be459794f0db2f29e89428a722420e769fc94187539d893d4e7f0914e474b253ca7a9853c44acc767f2f768a72a72924b2120e20e854188928a6d53cbe6e32e6d2254a41c92a4249e135327f0f85ac41bd4250d4a2641da8441a95863b445e2a832546087552a3d462945292984a555e59d2511e7b2e717294418af5dc254ebd)
(b 105
(k 0x4dc5190f0d11a255329f9670b2992774d4fcfa51e16af0b2155173a8b71173aaa4b14193f28f3724e75508bb59c53e5f3727f0b3eb0c4a8952076b5e861d3c95c868e1945ae5620d32a127e4a63a7d979510b13eaeca3bf676a5)
(k 0x119121749aa242e5242487364312172d0d4a2949790b5794b212424851252d4a15f2929321848a0c448ecfe5eed58aec3a8e51d2751298a8e992a141ed0a3aa9c1edd2a120646842c3daa50c3dcdc9796192c0c8485d9787bb392f81a15d27d5485dc2c9fd4c455073b2424aea62a441a865ed52c249506e95297322a8329e8f10aa7216585064a4a7a2ca716154a0cbf250ea25e909d51e3b4854194297048a3d0aab853a9f29768af2532585c248587297cfd0a92fc95064254e4a49f9d52f1072147a9562c311e4a86f768835289ba552f4344789997bb4455071715947a95462542327f50bb48e8fd45507175d9091d226f218193f8494a95578294e2af1493f8859284d2ed3242562125a19fd4a832a645c861d441bb4f652a85864dc25937439161d5461bd76ed0fe2227b5487b22f155db0c8891152abd4ebd)))
(k 0xad142c327e42d92424859dc25d1e8361ac4a092947c64a887f11756d05513baec8c897ca487c65624fc47c657a20c9317a454a5ca5628f10f49ab5864d52f097a651987d04398bd3f873578b14fca5771115a2bc97b2481d350b5888315e45e5f3f42d760bb35c26331d232466a24ae2a266c926ebd92945048c3e2b2f4ac9bc6499861ab61e8cc94848bb57909a282fabc9761ca692212c9232bd2124fe5ebb2a2c08bdac8cf30a574d70957ca63a4dc9294d1432517a56d6341978a2b24c38acccc0c64a09551874197858ddcaacbd4192c3c33eb2295872988a9c5e90b5d8b1618c321a2c458a958637d849fd4461c95062a69317a20c5d8c352d4cbd76ca4578c326b3f8bc3e224fc85c849fcec8caf63a2b4579529929429576cf0ad8c90f8b90f57af4506524a429c942a6125f33a9722a4ec8ad1e52a5a4b0d4ee5)))),
(b 145
(b 112
(k 0x9f13327323759f4d913e5cb243ac9f5c95f64a5486cdc9b91d13f214344092348b0dd67eb146986b4892f2b8d34f8916192312390a44c9228f11879ccec97c848287d91b4d0d2ead45d89d262c51575ac3c90cccb3c653e17eeb34d86a525a4e822a95722467aa764b453da61aeb6285cb4c5292369cc46988b34ed30d5ad1c5d93b13e7114738a9438aa452a25a6d1)
(k 0x3644960a2b482ad512d323211222662d39aa82b713e5149364853addb214b0f48da66798af527e294315732316b212424ce631d28f0d6c8890b9ab93514b313fc145293b8788d21646a737da6eb21e4358e51c568c548c8ca2b9c86bac4d66224e425261e8cbf5b2102b5246a76997129275bf5bec326e43ca2aac86d042d3194fc860a679257897624a29e8b230639190e536429f2edea2772313591e2426b0591d4c44aac82a6629e7f91c848c9316194f1438ba697655cabd3d121929f53c3da6d1))
(b 157
(b 115
(b 116
(k 0xb3cd4818a79ff0a5d2461f59653c96baca7b2cdf31135b3931a389a985dc935b8d3cb8d1e92045448f738ad6aea523232cc34e890c64c336655fc67ba94d7892bde9e496ceb53881aad41fdd62d6427d6082d5966f0dec33b45a9c5533b1524bc64c8cbad3d199a81fe6a774594e16586b711a4ed3a2a446a254e224a79c56a32367113573e8bf13e55d63918a90fb3b65ce4c4889182715a865d5cb3c8cfb050b39c67648e9f252d82ca34469c43c8eb609f55e29c92a25da174b39050aaa7d783417756b51124b4559bc5d189f5434d)
(k 0x12516f0516e2dd3f0d18561931a28c92332119753514a28875396f49b0d3e0f2cb1973b435211961494f9e450aff2238e79a0b0dee1921f676cb5dbe49092312b3b18692adc61c34246a7a6c153ee72764ed4a36f3b9c93929252cc49c9235392398b9cbac860a1973124c828a7a4a942d3555a89f788cb0dea798cee1aeb))
(b 106
(k 0x10ead37ca6b2c3cb6442dbec918a35496acf8b48885a78d9768ad196c59d8af24ab73e4315aafd0a798b4c3f56acb43a045687e931699d6d51a62b5ead9a489f24a51e62d30cecb9687f0e2df16acb3657e0247e8f9049e4508cbab88a610ca196df22a4592a5)
(k 0x10d15e2360a2de1ad9292828a50a597b161ad50b74690505b3589db04ba9f15e414fa8d5a82850eb50a798cb428e5b5acec29e624fd254ad311a11a7d5490305d69a74988af2ea55aa48c91b4c3b95757c8469c34a394d9195e42ca3c8ccfd5e424b4c5a061a9110e03569d5d2248461f1e5468f2340d3c4a8912821971e9f1697d97848b4e8e2630d12251c6a51ce2244d3cd413a7cfad32e90d16fab89a9aeced346ced6a4c457cec4f891908df8690d15ef79da058a26a873545a56b212d30d29ab197f1ab479893186cb47b87d0ca5c66b4f0e34701cbdda7675aced4a4c5572168925eb5122196ae2629185a34698914690b9a82d48a912253ea564b2c608bb34d4a34ccb1966997469a94f632c6986cb4d6e65a04628bf216cfa4a968e2b485b4c858e72eb253e116b730429692d9246cb1b2216fd65b251af5)))
(b 136
(k 0x12313e538cb3e986c519220723698871959640c9189cae5251732181b4e768d2262e60641490ccc69c0ea6524989b21770b6993165c850da3a945249f868a2cbc92d4e461d7911538293b14353819f4a9c94285a64954e5cc3ccecc790150d4cfb2344e9a2af7932cbb2ae6ccabcee06999f4a9c945c69e27420a0497a84b1aa6a6a38952c7c31a6a99dc8ca09059dc4e621a614449a8442aa6a62759675c8d86d1)
(b 130
(b 115
(k 0xd348ca78c334f3152905afc348e880c0c988c1b891d32731a6c8e9e4745a94153c354b2f1a6292296a7053e8b4c348eb2c48e06a3c156a32d8640c2965e82b4c5a92f3e95752b2e63211962df512627d829052d22826bc69572e34fa88a730a7d196539c6df0320aa8b1427de23962df0320b67c2893b4a04a8ade715abdc548652d2715ad1e1a14d5abdcb3d1e3a4f6262bc24e0a2be624c498abc69ebd02c12024e69a64c57ede62951260a757c3459e1a0fbc3b7c14e259c4e6cf0320a47453c170a1f6636f40ad6473b)
(k 0x21ad511232d2181853b4c1473157b2e46b515e4c491b2c91898a1f8f0d48843a4486b7e76c520a35480d1e1a3f482b4cd3b2ca0a0a32e62405fb47908fd29e3d949171b5d5e8f1d0a3d254f0d978c523a1229f6290d8191da3b2c6587d8190528f1d7bb4e76a51b2207570df698d965d1e424744360617303262b591b4cab891262b991b2e5e8d))
(k 0x414832064641c606b582a7c82b3c49a6e2d44496991c653e4d531102b5638919aa355ef19282404b4c8d3e9361be45a9035283cceede4666e29519102b55d8c914ac32a6b57bb2ca9ae220753529052debac0cbac8e7632d3326e32e9ef72ae296d64be77032a61029d9dc8e9a2e27f14a28f1d2db2c2ecf628e770fa8d65cc5162472f2a654ee25d10197855c58b8c0cab947919ec82a1c518cad1c32cba7a049794f4bd023dc65a26d61434fa9a94a38718292519182d3dee29ec1918aee14b4ebc2484c4d78d38840a7cb34f2632381ced6a40cf7169869fc9d82dc0e5a2a646cb6194f15f98d2492c04828455bc8caf8c8d7c9e28cbacd482c8ccba787d1974f2621660b2381cee32d3)))))⟩,
⟨(b 116
(b 160
(k 0x2a48094525b6352d9c5389cb14a8ad6521d6a998a3b5913ee714a2ef055a898c1573031863d54e2eeff808875cc944f8b54044fae5421739aad4b9829c717157c795d0c571d16ce58cbbad67e55c7fcfc7f8a1628a15cd9d3e14ed122e295a2bb1fe24aff538a58eb1455d4a59eeeb540ccc64917618ad2cac32ec4ceeeb5808619f4acbfc3fda28b15a25d8a2856a812be496eea953851a64b59a33693908affb3873dae7e9f1fea95ccdca28a95c8d10a9a4ad4b389f629762a572a1aa853b14528a7628bb2cfb35aa046192260d4aa92e61526b4fae6723145c93f51586a9718b914e5d9375caa5ab2f)
(b 172
(k 0x2d447e0463bd4c88acd458e9f2d25667f051ea2944fb17764dc4944fcdeb2ff25ed512f4fc4ce35c931286a513f034961637c4fa8c4b95d97a4ac32ecb5a7a3b4929e53c53a671320b3f528a893f82d3e065249c8c7a7e05711376abd65e35453ecac792cb4638d5548c70b5a893958d13592a7030c3ac9aa54e722b29f63c966e5443153ea515163c0c2d5fe13f5163c96662049ca84ac959a89671594bad64aff0c5102b5b396708962a7ea2c79f8a9cb4303334f89f16ac392bfc2056a27d72c716a173674f95b13f5354ce65f011714c871aadea2d480aae4a2b33f8289ba7e9703c95322ae462aad2f670809f5562a7676f99f2514631e0229451ad45aae4762145cb14fa68cbd3ec9)
(b 178
(k 0xe2a545cc525e45d3eb918e43c89bac8995963a7e6244c8b8b597863cbc6755226977a852956ff7e9572cc458d1b9c5e0aa31464e58620ab52ae2a5a24156a71b989cbf459d4459c169e29451a2cb32a282a7d7215659c144fa5ef563a172d0acd962e295c64bdea2721b45ccfe0aab598b30a159d3c5588559b1c8cc2c2ae3297ae53ec925e27ea23ac3f991ada7d519c8a52a23a9337584fb1eca4cc5caa965accbdea4e497cb5fb01)
(k 0x49492b8c98a4b4d26216ac34c67e203259bd64bb959a7a9227d9253e723f4325c71716a38d932599859bd4afc5e4e53c45d8749326623d4565eb3f96c3c51a02474aba03b53f8b34054e1ff396f955b285961a9f10f5e56592d655613f491fe598556029f6284fa9d731d0a76286fdbd723145adc4ff3914e21e9331758b918a59d6a812cc2acb3aa8ab8998f591922e4b3d55421e5aa28cb9898c563a7c518a3508bb202b3898892b2a363b45ea2947faa57313eb90a54fa9c4fa4a3fdfa29d79988ff16b4f0ca2a58a0feff5aae692872a654c27f1a796aa265658e13edf9ccb415749153137a8c712ea9988a97ea8c5c692525ea7e89712ec79286f8a93fa7cb39034092d54dc4fd9cc05862e48b1865caa42a58630c52ae50f49125558ab1ac5cd94df4fb25c72f))))
(b 124
(b 110
(k 0x9fc3d2f1ea4d5725042891756bd49a8c553b9c2ec9eca5eab9b2a549f886c9445a4ef5a082fc666a494a98897ae0652504c3153c0c34a285973a7e5eb1167a08859797639d4e56494c949b88f62cbd6225c19f5994c94e717317137589722af3f091369136762cbd3e1a44990eb921e1e64a494da4d439ca52eab2ed2ac9)
(k 0x8f13797a7c9bb3c4b89fa288b8baec528a52b22965e8b58852ac4bbc5552c314a4fc45cf426a959fd659210611577290ee2a55620587257a93514f0f1361dd2561c55ce4a61a43458a0c368a57aa9c5394130e8a20ca0a9dce2ae1a8b1624f453d158615b61c55ea27e1aa99788125eb0a1c4be1e4fb245d89f20aab9a93387a54a28bb4a985b3933187359f85694e819b8a797c562ec525e5151722ebb4a92f2a66515994c2c8b8bb6f839ca51755a55922ac9a9354b97695129ac9418b957097228dac921ab197a7d8a21c9bc5586b9))
(b 136
(k 0x2a450b0c8baec3b91720313a08a3283012037114f5597acc948b3979264952f12f59a9dce2cf2f61b240f29f5289f25f2913ea722f015db544b6d649c44cb71221ef206992cfeb21462c54e54eb3272ca8095b12b4f2cb3f96c5c499653f9558695b2ab0d3b855a54adac4bb88b46c054e2f3012d222ef36543c945464e344a332492ac54e2f32724f2543ace8224cd0cb49f25a22c64ace822cea67722f0d9a8931468118d968c9b2a7cba93d16693649dc1056a22cb4a7d9216a8151a9c4f8a9dbe5a27d930d1422ec62a04508a3b4acda22cb694fa1e5e27e7524eab25a4d4db3d286a78c327eb1ada6f2529e459010db654fcbe52c7)
(k 0xd525ec325e988c97888510eff2ab2f2b602cf1fe12f26f5926f179ca7d9229497aa586df25e4bdd6345ce21497aa4c96f90125edf6387917268bac64b9c9a8a0dbe5ec74fc344f9252b32908794a5cac9294bb15be09f62cc494b259e26f2963c14a78a7978a2a9daa26a93648c95d92f18d97c04564a2ce65e4bc928a12f73997a7e824fc59e5e9f8ab245292587859a7cad959ca8a9a28c9a7ce65e564a494e2e6b23269f2f7fb0dbefd)))),
⟨(b 166
(b 164
(k 0x1b3571672f1421b2bb98859b2d6b4714f74931266d1918af31c5dd6a345d25a596b397824d96b50cb59ba68f5d)
(b 110
(k 0x2c458a3c5ea5c68925589a4928b7588d55995f2a73728a4ad67478c9376688925e19d66cb28f0f2c56a9121e1dcc22c44bb45378c8b35a99ac92f24a5160b365ddd6a66abc8c86aa3ea62c49f28e4be6e8f9489bac46a8b13facd6e166a913791a020e2a1b0a4cae83aa8497a066e262206baa168bdd2ec3)
(k 0x3a49b8a5a5a4a5ad5397bdc8bb6451d7629452a6f1928e4bd4ac37b8f7669ca8f29e54e6e21e8e0e3dae6230e9ea52bb379789bc649bac42f64ae911960ad24956e4de533b12b52d1d5a51cc8cbd176c843af5ca4ec92aeee916ed166c044d56a48c65a335313e28e1c56acb4883656acb52da4ee2ec5d95948897de592e90e948b343889be2523194b89507f9a9478ca441ae6a1fed24ae32a55b94716a1fd1f592a28c9192b2e928f4f28f2b27723b4a1ca092ba895751c95d4495d06f22f45e9fc4dcaec8d869328f19aca5c618d64cef25e632b7808b12563253f6926a4d6323a444ab31913ba3947a98d530b239aaeed2871475d9512a3bf2a3579aa4a30d472a6b1bc9792ae7f0b319202b1aca5cc490121e911af1a43c3fd4c87caef22aa3469f2528f2b8c94f12a911b35314b2ba8ade62b3)))
(b 161
(k 0xd917adf35437d273b14980893918bf6592f6a85acbc5e9dc1dc3babcd52f65f4915e59d7a56c57cfe5f1d6fc5437d4a61a462ab41978c71b230d8f6d28311277619293f988c314d57ccc88cbd31bc86aafc3464ac75b86f8955fdc4d11a21a2d95d8d96fabc2cc9fafd6abd17e988a561b56930f)
(b 146
(k 0x1aaa512f5b93b988b10b15fd1ca9b4653230b72fe8e2cebb17edf9d8bd27e932c44fd76df97c742cd7a918b7169928ad1aab3acc8e6a33448ec644d646fa16a528e35456d1e474b052d4323b8c9652294588af5d97a30e4663622df17657967a38a8aed7a4745763b719197188ace5ee92ee2f46cd6e8e9a8bd2b6e99284baf460d6cadcd4a48bdb3c74b094957c96760e9296feaf149b3af44b9678ea93479989ae2456ddcb10ee54e52d115a16a7b57cec4fe9656db347919251e174d8c565bf551d2d52cf4725225cc6ca64abd9b8c113760af4a98df429d6a59599316ee956c9589f5d82f46b4957986df27e2dee256e8ed912b9f947adafe5f15)
(b 106
(k 0x505312b3111aa6f97917af717adf88cbc4b979a49b253c58cc57e25d8e4bc9fd65be26a6ad3c74cc459afc4bb1cb3a8edf8c92f1b2571d2466d28725e98a5c8c93726f2d6fd6622ff2c24be222ee622d452e4b412333118e31ec256c95d846fd3488cd495d069e4443fafc3a4e2b398e252e0653facca6931b6afca2925b687f2334198b1d6e4bc8897d47b64daaca8c91133b8921cfebf0bd92899c441434d2bc969e4668adf1aa19c9aa1d792189f10a875f5416f8625fe2f50a9710a9f0b595a44a0a6a9da94feb3a4c3c8585792fa3c8dbe4ac6c92b3569224a7fb6afc529a9a290b29ea5b194914a8f14aa195b7c53d2ead8b1478b2a5d42c787ca45b82f563499da221b28f1b3492561f55e4aca3d151e5fca5bf15)
(b 111
(k 0xdf2762cedf97c7498931474df262c79d96795c64aca7e2ed6a12ad59885a9319aacdb20b54ba4d8e15959c65bf230a7a965e4a59a2460cb91abee32917a4a6462f41feaf50d663b2f6f91924a476333b262ac9734767723065d56a648e162de324c6233526a4d69254e6210f4f2f3598896713f4f2fb3133e0a2d516affb3af69f8935ed663b2f59ba47b89312f50bde9e495295248c8af5264a42cb527caf94d3cb592f519494fd15be44468a1c9a8aaa7e9e9728ab70a099e9e5893b6885dd3e6b495992f2324be8ab72b62d5be42edb29638a54bc95ab4958bb47b644b9255bb1cb48d52d50e2c52e4d4cdac497b456eb398c3c97a222f4bb24a3deb29f0fa2f6b2cb27e4bd371112f46b3fac92f2e329a2abdbf15)
(k 0x4fc8ec2c4acd7191424ed66e9176256a1142bd7b9ca51c3ae523666b2b2f57e27c8c93e51da246497aeed28721695add670f29a37d49928c716b4994897b7c66cd432cc16f8e9c88cd1bebfa4ca6465246593f3b8570eec10eea5a492b1ef6d94b7e2a34432d9a28b492b2cb6fc545995b6fbfca2ca63a2cd3524a2b2b317f3591bfc21d66eb1664d4aaa6abba48bfbc96f0f1d625e735d46cbaca5cd61e8eca662af)))))),
(b 140
(b 172
(k 0xaf14e8f0a7878a72928f17a2c6161661ebf495874f12b5385c6ce21e8f195c853c755e2e4c2a9cb8c9c5cc6495c95873b28e5c4de174a4d1d1e27e4fd0f711430793951664a89dc9f9478cdc63a61430f02772a227ec357d2450d474e963718590b1538598527f6d43987391132b92c04cd8a51723ed3413d7e4dd62c38985257ea527ec58790f21e9d20e9313a991b251d8aa526e53d8e0eb378995d17353a3ac616f526e4ad4e44c89e155d16e1f55f71588538bd62cfd370bde3973474be0e4ac859dc29746284ef8513f8c93f85dc60249c53cdca38b95eb167671c5db653712bd3993cdaa62861f0b0b1dc90b50973472c6a390f85b169331)
(k 0x1312262c6324c442d62f58792714758c6455d930f48d4c8989cc5d8a58c4966b3b8ccdc938c59d9812deca0c389cec8bcc69a4cc162619889999c4c636570f7a90f4b49d93b9f8b921e8e5c667191331734798c9e12bb))
(b 136
(b 172
(k 0x3148ac942e6cb0b43c9d8675d91522b8517b354b8b14f95d243071733b2ea51efa666434947cc42c45ca8e921b27512162885a75734947858c3c85ae4ef2714a2250642c914e88710b419dd624857617a29389b192f3ea631529226f4974c8457e722a29f958af9f84fe168f0b6289fc2db22e45d92f57a64c309517ac58a92f90a7d9b012b627f8b14d9593fadc053e4fcc2d8e9213b2b98963838b109da4852a76b69913227c6c9d53ac31324ed3a3133758cc62624c5895d1fd4c589895283bce547c584eb0cb0a7ec6751395889cac52a604ee14c50ac53e871622c67e29eb189a661613ea4a950308334b14a78d995c2e1ebf13e2c53f37925051cde42c510e192752454644d3ebd226b17499a41c49a1c28d8a9f2b651f16286955c8bfa7ac616c7)
(b 102
(k 0xc722e544a9ba642b322663cd44c62e27cabaa2b390859c866b692022fe2a9a8b92fc3b312632029f28e20ef3351424d57ab398a5c4c62a2848a92166c04588674a90f43b1c8ba1ebf4f89f18f31319619a90f0a130c5c5e98e2f28798c85673925a8b8b145d8eb70fe2bd0e1d3212033115e30cce9b06734a1c349868f6289513e17a9b33c542bc859a26aaf2562f6425713244d7a87598a521e9f226b106999a644d55e875f96f49)
(k 0x21c9fb34a3ac4a3885c849088993562c7242cd7490b12758afc85ace1e49c909498accc508a15b8a4c856666ba49894959921859310955bb362b0327224eb16c859263275f92724f3159c3d075317a56d622c542293215988aac57e25f1566887ba458cc42c6262a2b190acc4c562bf256cd202257493ea62334a4c2ca8cc6424b4638879ccbd214c62ec5b792d1d3131d225749629495fc54639312630b62c86c29f24e45459c866649ca4949292675c94966c844f5365f93108a4c57a675cc56064bc525371515721038cb57a85825676bd8b95d0ef3990b1c97a4e4d62e5e4a4a0e42b374855d1c3392faaa731727a292bf2733d3e93d2725ec05d22f663152625ee72596d223c75bc885c0d790ae2ae0365a4c858b37)))
(b 160
(k 0xbb2064be6eb913381b345d89bca42f653035c93f0fe9f4a58a52452d0e6365f292eca691da8976616529f7489f2929f94997c0c4cba42de625253ebb12f8184762ca59aaf09918b3f9493312f16337949be224f49fca64aae87d0bd62ccc5ec0cb39370fac59f8ffad8b1a6ca53ebf0af628c54de522bcb3d4c97855a1d8b372567fca6922e43a8b75f8b75ccdc2e66e52e56315ff29928b1ae852ae44ab445c92f688ff5898c579517fa568725629aff99aae2214b4ab142944b2df4b62cac97869a59393099a8514a10e97b149614ac5a5a84949292bf3310f3762bfd3ea7)
(k 0x20d3721642c762930bbe9199d9a329139438b70ea4f0ea1f5324dd6e1d5867714a1f452a85624ad8a9f859372870b33658ccdd46fb3119a26f519892b8596332252ebf3918b2ba6a7c3a8a12f4594e8595883aa8499af58a5a53953b0e2226e12c9f05d9cb0e2253c285633f16543cdc5ccae172992afc988993b92f5c4add8421db4add953e2f481ac466b14f62b6a7252c5a68a8ac2e92c321262525d25d67e164c71d2c54f89f262776b44fd33713dca55e5356515e1df5a51c6697ea12328fb88bf23c66db468d6d3e334afa4ca56f1d))))⟩⟩⟩⟩,
⟨⟨⟨(b 88
(k 0x12922ee915a4c5aa3561eed21e61b9497a3a2048bb4606235aa28b354a44281aabee32f25e30d073125f1115f1d74b340d749212d122a4065287b24b5768b51924339d9a3344c65e4329586a7126848b1908d10a768cbc19b51262a797c24346463463b212b6ff6a98512b2571168bac9598515cc29fc5ad469321818d11a2992a2b530c506d2a731a257a9a88eb1a3533f9692138553cc61eb30d1668cd2632f14ed112398ac6127f92921249492c5d876126a4ac48d4cc21fd864254f318793515e255aa25e5964909212c35689558d6c848a29ae522442cac65f6d1924a887569031932f58cdc4a58659d1226f2992967848c32ce8510ac90ea9197a842359a425424d52a56c5dd2c7)
(b 100
(b 122
(k 0x12d1864864a2962b4925a64e4a25eb5b6892a9c5ecbd420be48683915992b2072d494a7cbc53ace9291121a488ec855e59e8220c918a70de83a4cbc8bcb62b4505f668fe4748bcbc66cae822b6c157bac5255ea092b322af9094b2a32f17b6710197d24a3cae2a4aca722ae92932192cdc2f991578a3c8c5ad0cb215ec70ed978912768d28e99b3876a464a59ad92b2ce95c54b3abd25508eb0edb3c542dabcb3d0490c966f29)
(k 0xbd25ed50a16abb458b64336066346365ecd74aca56c439db3724aa194c04908cd75c743668a41945849d661448a8c8aa0c8bc24eb4a6623ae3a4c4514ce1be8248d5641c549bca602a728a4966a25c4ba8492cde524bdfe5442829794c04a0d142d6a24a6ce2d45897e4b09b68a9c8c929179aba42a309a9c3c4b96d84ca6628eb1c379539285b21643e638d3590f0de425622564f264759be1f31a88a506561a4490cdc43d4a4c602eb3f9232a7453fca089198c3c5ebad4eb3))
(b 92
(b 160
(k 0xad25f453ac97d4c50cac56906276cd8489bb358643c2bd9b23a29d749137818ad91a56978a995b97bb52b949d7011d2256b54dd920369115ba3ca5376189dd2450cac819535acdd7adf)
(k 0x4c4a4c0c45cd2bd33457941619372831351dbe5149bc942beb37d26e56e2341638b50a3b5566d12f5d72f056d2b3763893d9c9bafa5d683252022266ead749912576112763d442cec9978bd95d05beff1d24ee2e2769193a6251c5165f5123a51e4e5165eaf28e2c547a9cc64640c871aa566463a6c291276ad92c246fa624ac51e82c3282c71be4c450486df6188bd058f614897d58463922af2120de63535093a90941cc4959612573148d068a30ca38e561cc527162c7569472a64c692b375c3c2a6c77493b16b27848285d2c709dc244bb0d8f613f8c31862f8c7c8b7c63c042fc468256c63df44058e879d693a5c17dc8b7dd341191a995bb089dd8cadd1e4f0957824ed98794597d744bd4d2b14791c26624248793b84d848490912fc8b1f3676a56df26f1115b31b3763c064b29))
(b 122
(k 0x2443ab04c92224258299084b1c4abae7631ca98c48a915bba065e31c9d94f94dde1e9598513b81a557ab512a53e524866e11b290a7ca4c2cdd02b52a62252ab16393b207375eba4a38c194c2c5861e9592550450d244267695d8490afa37a8345488650a9749f4a10ceb39b8911024dcea971c41d52e6c9dc6c85ac3d2e3661242d4a7d0773a8b5244c29d52ea194a22c324226f6b207155e909149a2a6f1597961514246433721210ac34bca5d2cd)
(k 0xad10b74b341870328245c8a9ad7ae95692f2470328a45e6a9789794ba59a6cc04488e956c7474881c9c809aef240ea212a50512e904ad65d2759b82cac42c8972c45ee90d2cd0ff80903619310d249d8761849fc408a2cd5d25044aba5626b488bccd49da3444bfc2d66b0f5692126226b315a8d561c3c189092c8a1409214aa1624498c251642586b12a62164a0d2255625b44893856e466e5b8195b4bc5b6a693c8e1251d35263090b20ea5750b0d2ee994b1d1125e2b45e866d252256c844be02eb81861af454662d13fdaa31c31e6a61ab498bae1eb3))))),
(b 145
(k 0x32c4fb7c7eb0c294a3b65d7311d7091725dcbb8cbb1993a9ae4fa34d5a6fc98d4ca98df469b275c48944a9a35935715a36522306764146cbd474b2d7347328df16ec93f4588c96cbd47a939263595c84e6b2fd64b2d2a3d44cb649a89f7a9311fc98a9dd6618a720221d72e9acb4c9c822b26b22e4bbd645cd1e6251cb9ce676cb5ac8c326623c455b9ccb8289f19632e9a5666b052ea21c91b0eb23a66b31698d913edf1864166ad32822d533acb2dfb1910f6c8b73a474b2441b6452b3cab8acb249f78b2ea6186c7195828acd55ea41458c9e76cb7e95b18e4c597534166e43c64b2c4d5d21d33b558b92027f618c93d464d640eced96b51335ca0b372b22b2a7648d9a48b99da02a53b5a725)
(b 130
(k 0xc5142c32724c542d31727e8c50aab11eb476c90f16a2d68f3916b4f13557aa616b0f7482e56277a3cc45785bc16622e42db144a8874cad6733b6585ad4c9a93347216204cb89adde9f05122a15ac3c569390ba56503055aceda72326248e0a3165e4bdbe50498abc578b974957978a530ac59dce43a64626ab99dc15964ec9d8d914b3b3bce487a84296770569c5ca38bf17e9337c528c58bb2c5cb4e5e27c52c5c528c5152a5a38b4d6517828b5122e945c5aa7d26cb0e23293251475d6a5b52b4e771d)
(b 136
(b 167
(k 0x2e49524ccdcd465959638992d2698d3658d34cddc0c60a0db37bf8b917337b1d4e6ae91056987d588d3568a9ae458b9c58b3cbb8e946b245d8c77eb2d2a1a7771a6cb1d2415a62e6d365a3469a656a51421e8ae962cec588cf11ad9bea763f427b4eb2272cb15365cf526176cb3655e34ca989f5a98b312b2565a74582840ab4748c54fd6440b0c4a97756882dc56a8d15a2458a2a52ab163c3c415a64ec8d2a417522b51b22eb161e31c44837a1d8e24596b51760a3536386d2249da35a6b9196a9043d158ec57498b2e456996550916385565b156347)
(k 0x314c4b2c21d0619739afac45393958d4c52895749062c55b0919632c81a966a2c6be32cabba4a9ab61232c32ea665485979a4df5a632d273919e65abc588d329fb97289f15ab12ee8dab8fd11a32edb5b1fa616fb319db1e1f250ada082fd96fd2dee9978c51a62d59699206206d3638a91fab565a346992a32c21d8ed35a8bb90338b1d5a2b58ae99d892b1c4fdbc63aec1ed96fd27655efa8290363b4e1f17))
(b 154
(k 0x87c8cb722e2943dd92df24610f238b857d157221d8630c57a344aa7d92c77cba45799237c64be493939a78c718ef198a46a64e4638c957be5763246287cd76723c64a2d4f98ecedeecb)
(b 157
(k 0x13ea12470528262b7ccf1f27384fcd45bb9d92c709f9c95e24ab5828ab142112c755ad6b2414b8a7c96d5caba966ad317e294a992f7bb7c6494173b1df21264eeb2df162c77e9591be9ace45aa84988439feb2c769b0c4e56a16afd928b51ee7eced8629453dbf5908d53cec19eb29e9256fa4c4687992abc556b256647056492d1e2bb15e196ae504ace5453d3e21d1b71159aaced6a18e9f13e5d6288d0b653e829f30d4afd8b8af2ec5a923a98c95dbe66240cab97d22f351172edc466e9ee92734d9191719dacb1d05968a3139a79dc4d65a17e9f0510e1651a1ad02c79dad42456ac924a9692d1f85a9c4a39853896385cb4ee4d52557a95a6cb)
(k 0x37c5d96f62be4658997c8c3328a152b4c2ee8227d8e2d5a64b462ced971d16e285f248e0a48c4dca2544bdd4e464c632f912e45d6e246b9156c97cc158e45d9e5647b84aae4f10af4abe6762e6632329e2770564c6478c5d965dc64cec568ad40897ad532416771715632d4614aab0eecb64c64448a794f8bad5020cacb9d8b1d6436c16a62bc15462a3ad53250c8da735))))))⟩,
⟨(b 91
(k 0x4bc64d3c34e77051219494b2592f698c37eb7c9d92972b2ca58a2cdc42cbed622b8733e85326a60e2551de859d97f33f8b10b534dd4b0d219c4a3bd0b2fc198438abe1c66e32ca2ca45fc14a9bbf9e4bca89638a9cadf28ac1c14b1bbd0a5149e84168b6bcb871c1cdc94b0753649d48a94b15ea3192025462a6c95ed45be32464ec63952ca5cec9dd4e0a5652f3074f30e60df74b1462162a215935394897b7c5fb2447e92514ea54d0629d22c377a749d9b38fa5ec510a096d62732177c4213990daf162ad224a5bb11d61b949ca536ba59391979c9612536b20a14a58fb9e8a312624546af9cb96a648410d1488a8a7514528a75b5e0ca79453a9b348d2c5fe9228d218e8419e95da7d4e5f03)
(b 103
(k 0x428ea4bd3b230ea84b544f5aa28c50bbd3a48c6ae7a0aa26d3b4b7795358e467b18a2c6a791834a9cc777a5c9193d97c0e8ac32c6354b59d4c1ad69d9b8a708517b7cd50f69da996b22b5309a0ea85538fd4ea5d09a28ef23e272df42a743cb569ec926e32c65d4ea22745cb2e5213b37829532c6cb9196311d9cd4e0647cc9ca4526a70348e5f212de30cea23ef910b4b3072f4e92f2c65169697a9e4627b1f13a19e52a3253236596306b8f6d74b0e1e9d0a94a7b532964f4a4d2e524f4e3d26a72f81bec288b7b7cba1be5be076ba596f14557c65e734bdda16464465f1720a32c488dfa28f24db789f27a5bd92df15e32d86ef1921c4b6a1573054e95332634e352ea5e9d3242e9931adbc4e9638a8df2de9d2c61ec7e946dea7a2a16464444fabcc32458b3b)
(b 79
(k 0x48491aa4a294126afdc191735453daae523e29ea6ef1aaa39e92f10b4b1474f12232e9ed525e28e9e9d9491522a396a683135658850d32f53b4ca5ca43d89d9c54efd91b0c4a5be10b293a8d32132145daa30c94bec3d92f53b4e46b71059d8853a83ee53154e9530aba2c5429ea2d76a8a91524e97425c0e712a72f28a55c3ad2e5e1e44f28aa7a9a1646b9085538b728aab6991709e274bb2314eef61897c8cab738b73bc61ced22c5)
(b 73
(k 0x26ca085f3aabc354c63f4eac31de5bcea55ca785fbee735318721818bf242b707ea76aa4465923508a723e29dfa4a5a6cb5193b28c91b1d5648491c944a6424e5f7032421365d51b2c828abe554f2e8619550ae75f8cb282e70c745293212a622a7165cec429453a93d29f29559292a64a69f039085f2765d29e17e767165e1494890a8e9252e2a5467621646fb57a74bb939273236990510b237395105fbfc8e4252c476d65ae7b578b89d15e2bcc2489511233d1ad5cb7825b58b7c753dab974b089fa0a1676c5)
(b 67
(k 0x3065d09a27b838b963307171b7b71eaa462d9baba4424373a98a9d1440cab21c58a92a6c326ad317e91c86c6634c1d854b27234ca5d1713232472f8b8c31ae59ea70329604f97e0cddd8d53237d8931af05153a2a0a514a5cbcb1d4d4f235ca14b7945af8b5c7453d16ae337571ab53488a2d5c54d45aba52a70afa8b5460eaf055cb24909575c8ab648a5a15f64bc909452e707570e260e6eabd8c7258c3eafc58e6e5fb2455f0648ec6b9288a1139abd8cb19f497a92fb2422ac63c866ec93126592997ae6d63546493d578c35f8c35c8d45fe8b1f18630d92325f610473984c35ca16a69d)
(k 0xdf157231aab92ae6aa445789314ec3146b78186325ebf0f68baddaa25ec316e186a397c0c8188b9297de0c69cee5f235490514e4a55349c8c6b87b5193668526d55ca141248ec86ae45e5e1cf1134cb9dfcabcbd52504b9884909244f6af2f488b713f1d0fdab93f4128a5143a5ae064ec53876aea5cbd0ac5)))))),
⟨(b 166
(b 112
(k 0xa54dc52d0c5c8b5c795d5345aedb5197a82296868d2c22d5be898bfa89851be2957f618ca7ca081b8a3699f69a18ea32a2df5a85fd85f616c69e14a1897ce8a512ed32dd8632b114a206b9173858c86fd85f747)
(k 0x6714dc8c4c51d44a48b5d16ee51f0aaf1aa33460c645854ab52b87f12fa9a4448899978b7bad34b08c195a6e4dc716a72b97becbb92f7d8c8cbd226e56152ad46f94f172d90c297a48a531ed996cedb0c656226452e0ca096517319a4919b0c0c428b95acbd3e2cd4d30a14b03b0c645e8bdc188cd244cd8606fba38b1106354a7ad706b31aa53e5a1227f357032f256302216571da28a5a3961162852c2a5a7c0c264ce0ea2c4ce995a8b148b6586bf04cac5665bc59b546088f598b997ac56d639511ab4f123acd1461d1e3afd29a448b3465622d5be4b46fa328f326970766165a7f32769b097728a6470a7d322cd5785aacc5289758b0c5ab7c818971667fc88d9b0c657e53421a0cced1497a9a4bd9adf29a5872240c5fe469319a8b4c2feea50d321665d69b432b34f5a99a5249bb344dda74d51ebb05))
(b 141
(k 0xdb1b7112ccac9618f93525b59a7a6e2e4938bfa7ac65e39453ae696ed23e10ab3ba8bd81a961d4d9aa6b92a6bd9796f6090329acb0df65c7c52a06852925be8a59b04c79d32d3ab07d69e4e9e60551af8c3f9c5b7cf93a9cbd632b14936f615f885294132955fc0d5932d6217f830ea4ce9c6581d81981a5dad7246481db45fd2491accb594b2d7035fc9d7a2fc52dbe50562851265997d69a4e8d26e2e57ea52f58347)
(b 131
(k 0x5dd6b0c923aaf61d4cae9158c94528f6f28f195e919232a71a646586b107f538a78caf6b2970c25757230cb7d1d7a1b6956a95111e4cbbc3e891baafcaec1562b30c3128e536857b0c4bafcd3ae8d3306bf8c922a52ba8f8755e8c318654d0b9f5898f1d436ae4b16acbc3691d2eea71164d49353c145d8855387b3ab6d195c8a130f47159b79d57a224215868d11236cea2151ab90c734a55ab4b)
(b 186
(k 0x53c81d952f2062fd66bd17a5acbea797b29f6b97ae4a7b246a8bf14b4930634e066ac76a614b5d2e4c2abc192a7c1a062655358b4ca4b6e9f1307b53497a9c97ad57e2345eb5434a9cb5aedb650c1ceccb28bda78c1b7ac4c394b17f03429758fb2636cd3bf65f531aa3bc5eafe06604a4bf65f6b618b50756cbf59264423847c8a7cd099153abc429815aafcb597d5acc75169caca696b8c8bd1769930a7514e63de4234b3c0f4f276d96923b8517f6d12614b815fde45fc9c2f6a7bf1796dd05862644cd34c2b0c5dc65a747)
(k 0x32ca8d0c598a72cd7a5448cd0d8f8d26f132d24debea1c1432ed2197355a9438c8755932cb7dc093557d2c59da60a26b378986fd34b0c668ed323e4c89947c31dfb855a9133559a354acd756fa68cb28cacaced22cc63bf46fb2e322642bd628d226a513582b246c9131b30530b474cda4a39039584cd1c1f49959ac458dbe274d2065456254437e5eb1959350d2225321a459a670b4b2cb6982ad44d706cd17240cd2185623068d2646f8df59ac6262cf6112f51639511815f8c765e14b7d868f19698a333444b2443a84818936aad4355fa2cdb6336c11738118edb1befd439195a54ba09030df2fb565e8d28e51cc640e5ea50af8eac44b6061371a2dea716660e3ab123b038995d1836fa3a646f8c71aadf7e859dbca3ac4d55f852632936daf5874f))))),
(b 156
(b 130
(k 0xd9135118254a3a96e2d53f8991235aa4451e56a52d89ae455eb31215986b16a2f676b3b3c748a89bd64163239785f9bd76422d42bef35b25ea3db4a798553cde5216b7314aa729f6d2265ed9e5a51cacceca3cb63a47459da50b33656df)
(k 0x4ac485662d6131d4c45990910987ace6253c49d6a95089d6d276fa9c2f5be43e4ebf16a4aeda4d4a0db458cc4d643dca25f5725f4793b1c9a825643916f92316b2bb68a7126b5938b52aea3c245abfe62b348d4c5e832abc9aa544b66ab512abd74828e9193ad5fe4c4a3c9d4e2fb275f979162ff5994714eff0d261474d4eb22f68e575632130a61657156fcdc6c891091b6a8cb48b3cbeda51e630928e2d6f33516a2a7095789dad474cd455ac54748c9d8e26f3112616a7b2cf3593c3d7e56c44eb77717a48cadceec689d9cada94a794f57857c3ee253e42b542c57915898b4ac6433711597a4e9bcac9598e5f88adb6f293d1dbf29))
(b 172
(k 0x49c3e8b18997abf0d2a395b89b64a3b942d6e24fd1d3952a0ea9f0ef1d6688d1633728f1d1d327538b111a56d630912a1a56ae963893b341a59e8485d6126993a9c9a85aac4591635b1622c68f2784b1e62af28e3954a2bccd2bae58e88f39448b364e334a3af416e6eb107d2d96e1dd3e19d26b52ee53cb089fa7db5275a943859419b8991de8eaf07da69d225e7d5a95385a562576da3a95be37c58832d4cb30908d32c9c58a065acb19b8b1a38a3c24a3a4c4961251d266b1633708baec9d6a9163c8484a3a58e4e2951d2b3276c94f11ebd0957494a6084dd4f3b5ed8ca7cac5a81f69eb52570bb68b5938b19bc85bec9)
(b 164
(k 0x1470af6fcec638bd15ec79dc24748b19d883b1e8f21242ff0c96f8615beaf849fe336422c459ad497866cbe423349fad676af242242b597c5c2555e4bd66c9b7a7c59859c2459ced5e2d4ff365924ec74c54b78b3b3cbe2e2d4a3b6448b349dc1e42bb17a56c51e7f0998909738bd20e336cf151779f8a3ac4ee4fd7b099d93144c951670309959d1d0b90bdc9d92fa8832d1e7e4ec918cd9da4416b579792f1674752cae422549d9d2a58b858afdceeb)
(b 176
(k 0x162910cd93abc748ff151a9c853e2949aabdd6b30b14597633d6627c47b65922445aa7dce2ec2992b5dafc758e5256715dacd4b6912a3951e5042f867de6435321254e429a8a31fec9135a9c86d2bb19e3fc52b56d29f096a95aa57bad662cc4aad51716aaf6387722f795fa1c6687bb64b4aed1e2323659ea522e27c3baed4b0f3fd7e2f4b684b93ad44890fc4c5c3989184abd8e9712a2567ba95b2255170d975a957e54c9acdc3985984abc90c5d8e36452a1ca99214aa4566b71fe2af092ef0f24f470d224e75ab8b75a927a38bf28eb352d4c4555f374890914ab31aacf4f913058a555e14d4b0f15e2f4af51c54c8925ad8bd216af93c25ee2f46ac5c48d7ee722a8b92b22b377b85a97a5759abdd6a7)
(k 0x9bb347b9379db249bc5c6689fc8eb211cb0895cdeab895389f15ea70bd968b5918af11ebd9bd659229c9f30b378b8a525e83d649bade42df1aa51c5ad85cebf2b249c8e31ec2424425bf615395b1b32715e2bd4e2f474cbeb2df29e4deb2b3648f711f2724e95afdce31c29e1e9122b378b97926e5645851ab54b9795ba442f3375aa1c499a55790b11f5313bb4d8447cdd2e294a9a44b4cdd6edf08f5b95910f37bcace4325)))))⟩⟩⟩,
⟨⟨(b 166
(b 85
(k 0x1bf4d24e49dbebb22e11656d22838188373afcb49095dae44d9291772715a39d62bf6b97d122b12a4bf6fb0c2ee0e1770717ea97284e62e27317b089ac5ce28eaed5a2147ca44ed588d728c739175dda45fb0d72d32464cca0c4c51976bf7c8a8a73078490573848ca45adda615862a6b67dcdc61cce064e45697abb37e2ec714d4a9c231662d86bd2a858b9491af5f63f62e2fcae8d38382fe9b8599b945db854a13b372ec84a7d72cb)
(b 141
(k 0x28461afc2f8bf41983288bf197e5a26a61f2c32bacb9bb9423d9e65ae440e66081e66c3332072b2e8f92462132b2ea5460e8a85ab8f918f031968197485b58bb106c3266cf1becb10342b1dcab10a55f99e3e5171625ae2e95c0d8e2e44fb1d96bd)
(k 0x35cc52ba50e0e18f3789aaeb117a475aa20b336289b658cb28ab15f8a369d342e596425f2586068b8df1be31c50b7cde474ff611f2fd45450929639af4db2c9499624606bfc28f91494e9cb54b7c2bb297cafe9a5345fca47cd64c18a394b2c94c25170ad95c0eee49c48b7c2e8b94295a8918a123ad5f8a0add8ee72ae2169e0ad89ca5222f572f92ba1dd72cb2d253ec265c24958586af2b488c70ff1d768a6a169f035895d20efd0cb9ac545dd2465be4838cbae913948cb99c745060623a1af5db0c0cfe122d73e4c2dd65238596bf2923e57f272662f6ba17ebd48b7d4ac3)))
(b 172
(b 141
(k 0x1724ad7ad709965899b98bd2d6b96b8e125703256cb5fc345f8c372ab662e9230e7a95c5465870b2c36dcc72d2d3269c6bb957b23)
(b 156
(k 0x34c768c552d6c6b8a316335698bf162df13748b1ed218eadada64ce85fda45c8b958b2d8e2d32b6f97118e5fb5c818b1698976394f6fd76c211fb511e3be6448e265de2b5d4d67a93b0c829031af09638c31ed7e30c61b1c61afd32db)
(k 0xa0a14385729907122af46f8995fa94575334cc7435eee9f96b6d89717edb10915f598ea4ed74c856a45410757290356ddca9923bb903206ad48a9e112d714ee15ca64919074898529af922a975c85d6273d1162c6d71dbb8a34769ebd20e37e2a574a096d8a8af5fb5e3a93a9587451ca26465ac2b10ff1d0ff23619be30d23848a72077713f8e830f4f1da991555a949191d489151871d528bbd9ca59133ac8d7299a2885196a50f9588d752a64296ef1da7b4c538f1d4c9edae7e2f69a17e994990714f772c22c6d73f8495d34f332d6396bb3f0991cb599fd2c5654e5ae97076189fd164e4ac6994961c1c61937d58a52db374bd9c172c74c9435e95d95c253d40c8e9539e862dac81ace9ea6452879dae06b1bbcfe2aed)))
(k 0x4e45ed24538a7bb9322eca8a9d7a1f2a565cd48ba9a2667e16357196c31aedb99c746d8db7d88717afb176db8b87dd942b62e991da525f6b19fc9ca48a52ef8528b4d0adbbcfca2b6e3a58434d62fb36e1b2b24e5dc53ae68a5162e34c868abcf58ba2ae4a597a52d5b174c94528b3f58c8c28abf122fbb084e692a718ad35282b58f612965cb4d322f49eddca58b11b6999eae4a58b99ec34a2d8c65a9617afd172e19ebec4293913f7e8c79cab53317919771333f22eada7f398e977163090c7abcf42967a6dc34a19a75c9435e95758bee5715))),
(b 161
(k 0xb30ba9d24213a9197b649c93b82818e9e66b914e14ec30eebf14ecd0a757a65b27514312182d5db22b76753c13abf98d5d9a4ec9d93b9ed5d729529a534c245496d353b3e899ae59a4cc579d57b37131266a75788aaf59a4ec51abc4d5328730d6624c8993b828c39ca7498a5499af57ed1262243314a93d2af0527f1d5184e53b2f16f355f89d2f49ac8486a4e5a38cad857a7c5ce567e9319a4c54f5f8a87d2ee29ebe4767e0fa3aaa45392a812728e91d539e76e1514e29d3a0fa815799355c8ecfd3926259e3aa754934ae933978b927b3125ea7ab8a6c748ec66ce23a819f9a428919548a73caf676c5)
(b 156
(k 0xc52e251e7655c81cee5643c95a8e912e65ab32baa1947aa9439c94150c30e074f978c32425a52a43edb4f13b4a9395aa8f5b0b2ac6870b94881d3d551736d08fc88bca4d166b9676719a24eb651e17719685c88f5adb48589dd545ccb56ab316a26f161a6c62d67625572c595b7cab8b910e5056959ad69e60e6a0cdc28b9a7895adcee524ec518a3a093514f94929aecef0ab52764d6aecd95c145b8b9256c59d8b508b58b6495b144ec81a5656b94796910f57277134553628e56d9a62ced1535d4e2836f2d3572a2d710b328bda39a31314795cb5673112d7f965263479594730b6528eb11b1a3859d6ee32d14e24d66d7978b30b3c2e1cad8b34ae9eb5166d130aadb145a8b7b459a1e43cb34a6a2c43ad58a315be2d6b7670d1122b5598b10f2a7256b562d1e771d)
(b 166
(k 0x77276116c543da45c8c50b14d9715c9ded24cc26cef7135eb212ab994a3c48845ad45a8b535d1d7216a8f668545732f131c2d1d8b1d1324ed2a2c421e6294cee062c49da768e55c21ed33b4566e27c33a2c8390e5f2ae6b5a8b91dc98a1d2938d1d6282e667576c93b2af3766c148ea0a2167d2792921641c6b4bae4ac9698ea6cb88979cb0c85abcee4cc21d236945431435ae69ae306ba78c3b0ce45a98b1d4f85893c9da1c8c986e329e2be6f2913b3e88762ce6ba51c8ead4a6abdaedf2622630512d1733b35e6277b48b1137abbf419d626bcc6b2077b4d3cab840ccf7d9d94f96cc6724cc6694798cec8585b5a88745ae44ed6a69c2ed34d716b3ba3a463ab3)
(k 0x58ca438cadd554e4fc4aad423a9dbf1507d588d78a812acf53c558a4ed673126e26f0353843cac53d5495c156a1944e839cbcfa21d16c5254534e6c281a4ba0e4d673272874f9660be6b21d16b58e84acdc9584dd366f050959bcf45a8b53168f1d8c97317781862a768f3b28ec0ca4b99772fe2a58b479dc74979539b85ac155717b0320b379dc5662b925a1622a57f3711358c2c9cc3e524f43e83acddbe3467b139d8a70fabf1a2a3acc89c2c96c3c29e8221c43a9e771998b0c9889cd5d8a29cc320a14eb112ac198afe26504272c59dcc45a9075c969152e329c53d058b058c84b98230b3716b2b6293916b3b5cc1462939272b59d9aebf8a8a322ab513b4a8b1a38d75aafc8a8959d8b5a3ae45f8bf9792b8a88cadc4395527a9c49ad44fe320b4a0cfe0a27e1ded265155cca9e8e8b9db163ae7))))⟩,
⟨(b 111
(k 0x126b919ea519ebd2c452962248b1369fa27cab95742ac6722544eb0ca0a6e256727519649d3929e5db592b0c739ab87cc9e3eb1b7b7c4e89f528a5618750b93aa7c1815396cea225471f6589ccdc4e66e31f265d26e4dca8d4ed6850a34fd5c428c0a14b622a9b515471f588454c6755dcf45396fb086fd04c9dbe5613ab909a5acb9c7d3a691965dcbb976d627a5b8f94142ac69e2c434b94588bc3a9c4d9cac58893d6642146b165dae6e3e45889ee772f6b065dce8228e923022c546a712618d46b99ec7c28d7a3c875272a544b96a7292c666d2a4ec34a8a306b1af9211637b9b8b19deed0a1429d9a5ca2549ab06337e3173834492a751519a939aca7a042a365ac6af23)
(b 103
(k 0x2ec3588558afc186a5948a3a2923147292fec22b32993a9ca9a8a4963e39428d373d5d94b12f4514514542a752efd25ebb918979a4978854eec2912765193b9aa7c4bd4ea8d1497aee06c72c29189f818454fec75db3c51850aec35b58c7186fd143292e955207530bf51ca65e4d529162285473d8f8a3146bb2a31f17e51ca5cacb)
(b 101
(k 0xa8dac46d5c47e2a23f73428755d88f9491d6a68514abb67cf4468a35894b127162a742cbca56bca45d9ae1a68d25e4bf361aea733f06853a8c1983aba14ab88dc1cbd632306a30d1e28f6b4bcb148cea0933d9d4a3d5c47ac497875abc8d1a2fc5dc554acb)
(b 97
(b 112
(k 0x1b48f272a30fe5493b1433736b94508d31a63514769d5d460c7394a51e3f434f39abb4cba1b428c36b7e7228e6ad37295114f3d8fa3434d1e26f3b27347638a309f9ca3c6f8c769a6c6fafc3ca84ba129a7939a9b7e5e13c949819ed3e3e9d)
(k 0x8513a22d1e48d0afd24e3f5be5d836ca461839a2c0c4787742cbd7ed720655c97c0d865ac81d4cab8c3819396fcbd6e235da103a9dac5bcbd3a4d4818bf94d4c819236bd8614eb76fcbcab42b4ca38759e9518185d0da30f3754e7a4d606e54a9530753032f9ea9ca891d91b4c3692f25e9f9cb7d0acf2ba28c5ccea9130c515225f28228ea6e79e9ad1cf891cf21145bdcbe465849cd1458673534be064bc429d5da51d3b13b9086fc8726486d65d27a4e64619e068527b1f2472f4e8a3a6ca9c0c1fd0640d23570da497263f6ae243458197439d06489fa8527a244da277212735381b952ac7))
(k 0xc1b0c2050a7514e8d25234d86cb27a156962a2df6b8bb141a5b7d036189492981a457e37c5d9346f9c4b0a9c8f9773d13b5dc7596a5))))),
⟨(b 114
(k 0x9d26eb1137c0a071107d58c2c4ec3c4bda258e2258c52cacbad1e162234b21e2be17630ef4726e2c43ba9d5e57d4b13c0cc4988b161cec0a7a4a3d7251c8584f52cc5175fc745567e4fcfa5f829692a75c92b2564fd4256e265eafc5d8a553ae49e8d1948bb6c9295c929628d129295296d904e52c1229494a0496c52e54eaf98939068cc54ec5052abd4f3315e28d8b0f8ba4315)
(b 113
(k 0x12f24c9d93199936c52524ee320b95eccc2f54f3b8b8c590bf45c8459334a6924cd3f0153c542762e2d5762733b16a4ec51a4ea31d30c2f62b176285ea743b8bd24e2a1269d88a170122642d3ac394afc5b9675458b0d22a4aeae4666e5dc9bae45b8b0ccc2decf1d4d9375ccec4888ea6d7f15173358b8b91229baee421f4abc5c62cac8b891898b995ade1b05)
(b 115
(k 0x43c9884389557cc60abb14ec310e41452c5d4e29c53bf58621b0312b8192997cc4436028b21ac325e4ee0a4ad2f8688491c8088198a0e2aa757b145394f29321171989314f8a0ced4f2b819514c61e51e3a16a2d6770d0793ea564ce2e2944ae1ab59088713b3b98a7c276764750e2ed4aa721a4ae2628c9dcc62e4ec43ad642af829334bc99cec97a5b0f0c59896982c849dc75fab30ee5a9298989dc4c5d89daf9399dc544189d4387b50887a26734a9134cca4664b1e0652888af0af99d7c99d5e2a3163a2bc00e8982a749daec184c09de0a50a9e26a59885ace4c6cdc4c6a32b2523166e6365e2d6571528e28e9d94c76024dc9583eabc43a769f112622843ea769f0f3f5864c453b144e45e8a557c554f332625c497ce5fb0f282266b643e9a4ee3a57c1f6734d9a8aba94aba7455e9a526beaf98c162ebf)
(k 0x4ac80a422962efd2424849fc5e0a2af2b252b12ae1a4e44aad41633152a9e2aaf1518e91d9882d6932b1779792fa8c7505868931fb4723b298089ccbcabc162eb726229d5e43c4c5672127290a63177e8b12268aa94b92ae454a0a5663170ee22d5e14ab54bc860abb14e29e1e28eaf949474a4a4c3c90c5c98c65fac30949de3a2273d3f4879fb4f6190b20a16aa3ca562af26a7e94721e89857c3cf643d7781948ff8e9b54f482ca4a92725fe970f2bf334ad138aa9485911c09fac39883bd1c316731128e4fd8b1d2664cd5f158091513310699988a54740eb77abcc6824fe6b05139373319f92b0f1571533f34b162ebf)))),
(b 161
(k 0x55cabcfc5fa7a8cccc9cace2fcb8accb8b1e7f2d16659d65082a1d4e256ab5735e661aec7928f92ce4167eb3969711c75793d04c293f8e84dc96ab1519a4b4b8b1c96acd6a4b4efccda230c49a1ef9267052669caccc2c9eae30656526a6c14bd905c2ace6f2119a27e8d5c89391a29d3acd3a9250b89359b5720a2e666236b7674a8c924a759b8c320a575f2a712ac713abf09557b35a256c17526b924e4960abf05d5cb0e116b98e859c9a91adb1c9f88dbf97f1288d06281999674eacd6b3b28229cadb0ab39c8b99092116b2d6395d063d456a51e5451e149098f658e8b88a763d945a939b8ace7a2e4499dcf923a9b0659f89dabc225925665a935aacc5186b488d749848ad516c716a272936493f615466562aa7aa9572f255f0b330abcfee35119263d6e4f2f)
(b 166
(k 0x30d570fad92e461cdca39390bf4799943979359bb1421c9b9b95526f352765a6ae59443da66e93465724cca6cadb24ac4ece33766c144d951958b99d877137692bac533acd9b9573165e3168f2714d958933445a526c59789ba3c745199d9b94727645d9482895bba4c58c9ca35a92907194cdc58c9c51b15864a4aececc3d1e32c71556b8896497923355074cbeaa31e6e77ac93713b2775d9bda4abc9d0e4dc4a8c92edc4959959b947a7a04931922d6ae194e24cd7215f574aba453dd2416325a68f3b7c8d792dc2d3c61b1c9ba8f279c8245d2b52665c6764a9a34f0af6bd1e3ab3)
(k 0x94834ca56abf2522d47ca9cca84dc966a2d586bf282b38783ecbe3a45426ec592c149489b97c748c8ff27f2d8eaceb2c914624f250ea56d2a7d0fab55f8b5071688bd4ac65664144d60a939715987d17ab38ca542667d8e810f5749c960a21c5dea2acc7566b514e26c5a5270560c4adbcb18c853cf62b375c8cd063d6c9fc16aa5f49fce49fd65671d23b15578b314e1d656f92520cb29b6851ca43aa9e4ec761cec6c825b555ad6c5a8b153b158e5b57e4f566f5)))⟩⟩⟩⟩⟩⟩

private theorem closedAll :
    ClosedState 279 (0x60800200000000000000000000000000000000, 0x40000000000000000000000000000000024c2182000000000000000000000000000000) ∧
    ClosedState 279 (0x60008200000000000000000000000000000000, 0x40000000000000000000000000000000008c0100000000000000000000000000000000) ∧
    ClosedState 279 (0x100000860002200000000000000000000000000000000, 0x40000000000000000000000000000000008c8100000000000000000000000000000000) ∧
    ClosedState 279 (0x1860002200000000000000000000000000000000, 0x40000000000000000000000001000000008c8100000000000000000000000000000000) ∧
    ClosedState 279 (0x860012200000000000000000000000000000000, 0x40000000000000000000000001000010008c8100000000000000000000000000000000) :=
⟨(b 130
(b 163
(b 116
worker1.2.1.1.2.2.2
worker1.1.2.1.1.2)
(b 175
(b 91
worker0.2.2.1.1.1
worker1.1.1.2.2.2.1)
(b 181
(b 103
worker0.2.2.2.1.1
worker0.1.1.2.2.1)
(b 187
worker1.1.2.1.2.1
worker0.1.2.2.2.1))))
(b 124
(b 163
(b 113
worker1.2.2.1.2.1
(b 120
worker0.2.2.2.2.2.2
(b 141
worker1.2.2.2.2.1
worker1.1.2.1.2.2.1)))
(b 175
(b 97
worker1.2.1.1.2.2.1
worker0.1.2.1.2.1)
(b 181
(b 166
worker0.2.2.1.2.1
worker1.1.1.1.2.2.2)
(b 187
worker1.2.2.2.1.1
worker0.1.2.1.2.2.1))))
(b 154
(b 103
worker0.2.1.1.2.2.1
(b 112
worker1.2.1.1.1.2
worker0.1.1.2.2.2.1))
(b 118
(b 163
(b 172
worker1.2.2.1.2.2.1
worker1.1.2.2.2.2.2)
(b 166
(b 175
worker0.2.2.2.1.2
worker0.1.2.1.1.1)
(b 175
worker0.2.1.2.2.2.2
worker1.2.1.1.1.1)))
(b 163
(b 116
worker0.2.1.2.1.1
worker1.1.1.1.2.2.1)
worker0.2.1.1.1.1))))),
(b 133
(b 112
(b 130
worker1.2.2.2.1.2
(b 144
worker1.2.2.2.2.2.2
worker1.1.1.2.1.1))
(b 122
worker1.1.1.1.1.2
(b 124
worker0.1.1.2.2.2.2
(b 118
worker0.2.1.2.1.2
(b 126
worker0.2.2.2.2.1
(b 130
worker1.2.2.2.2.2.1
(b 114
worker1.2.1.2.2.2.2
worker0.1.1.1.1.2)))))))
(b 118
(b 116
(b 157
worker0.1.1.2.1.2
(b 145
worker0.2.2.2.2.2.1
(b 127
worker0.2.1.1.2.2.2
worker1.1.2.2.1.2)))
(b 136
worker1.1.1.2.1.2
(b 124
worker1.2.1.2.1.1
(b 144
worker1.2.1.2.2.2.1
(b 112
worker1.2.2.1.2.2.2
(b 104
worker0.1.2.2.2.2.1
(b 156
worker1.2.2.1.1.1
worker0.1.1.1.1.1)))))))
(b 113
(b 127
(b 181
worker0.1.2.2.1.2
(b 175
worker0.2.2.1.2.2.2
worker1.1.2.2.2.2.1))
(b 115
worker1.1.1.2.2.1
worker1.1.2.2.1.1))
(b 103
(b 124
worker0.1.1.1.2.2.1
(b 112
worker0.2.1.1.1.2
(b 122
worker0.2.2.1.2.2.1
worker0.1.2.1.2.2.2)))
(b 153
(b 127
worker0.1.1.2.1.1
worker1.1.1.1.2.1)
(b 158
(b 127
worker1.2.1.2.2.1
(b 145
worker0.2.1.2.2.1
worker0.1.1.1.2.2.2))
(b 98
(b 173
worker1.2.1.2.1.2
(b 183
worker1.2.2.1.1.2
(b 168
worker0.2.1.2.2.2.1
worker1.1.2.2.2.1)))
(b 168
(b 83
worker1.2.1.1.2.1
(b 93
worker1.1.2.1.2.2.2
(b 115
worker0.2.2.1.1.2
worker0.1.2.2.2.2.2)))
(b 173
(b 88
worker0.1.2.1.1.2
worker0.2.1.1.2.1)
worker1.1.2.1.1.1))))))))),
worker0.1.1.1.2.1,
worker1.1.1.2.2.2.2,
(b 172
worker1.1.1.1.1.1
worker0.1.2.2.1.1)⟩

theorem result : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  · exact close_prescribed hq (not_goal ha) closedAll.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2.2.2

end OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 :=
  OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2.result

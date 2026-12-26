import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3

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

private def cellTable : Nat := 0x86c32170a84c220f0682c12070280c01fefe7ebf1f6fa7cbe1eef67abd1e6f278bc1deee76bb1d6ea74ba1cee672b91c6e270b81bede6eb71b6da6cb61aed66ab51a6d268b419ece66b3196ca64b218ec662b1186c260b017ebe5eaf176ba5cae16eb65aad166b258ac15eae56ab154a85329548a351285409f4f275389a4ca61269248a411c8c442190883411fcfc7d3e1ecf4793c1dcec74399c8e270379b8d66a349a0ce6632990c66230980be5e2e970b65a2c960ae562a950a652289409e4e26930964a249208e46229108642209007e3e1e8f0763a1c8e06e361a8d06632188c05e2e168b0562a148a04e26128904622108803e1e0e870361a0c8602e160a8502612088401e0e0682c1409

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
private theorem worker0 : ((((ClosedState 279 (0x800000000060002200000000000000000000000000000000, 0x40000000000000000000000888800888088c8100000000000000000000000000000000) ∧
ClosedState 279 (0x8060002200000000800000000000000000000000, 0x40000000000000000000000000000008008c8101020000000000000000000000000000)) ∧
(ClosedState 279 (0x80000060002200000000000000000000000000000000, 0x40000000000000000000000000000888088c8100888800000000000000000000000000) ∧
ClosedState 279 (0x80062000208000000000000000000000000000000, 0x40000000000000000000000000000080008ca100000000000000000000000000000000))) ∧
((ClosedState 279 (0x80000060002200080000000000000000000000000000, 0x40000000000000000000000000000888088c8100000800000000000000000000000000) ∧
ClosedState 279 (0x8060002208000000000000000000000000000000, 0x40000000000000000000000000000008008c8100800000800000000000000000000000)) ∧
(ClosedState 279 (0x8000000060002208000000000000000000000000000000, 0x40000000000000000000000008800a88088c8100000000000000000000000000000000) ∧
(ClosedState 279 (0x80020060002200000800000000000000000000000000, 0x40000000000000000000000000000888088c8100000000000000000000000000000000) ∧
ClosedState 279 (0x80000000060002280000000000000000000000000000000, 0x40000000000000000000000088800888088c8100000000000000000000000000000000))))) ∧
(((ClosedState 279 (0x800000080060002200008000000000000000000000000000, 0x40000000000000000000000008000088008c8100000000000000000000000000000000) ∧
ClosedState 279 (0x800010060002200008000000000000000000000000000, 0x400000000000000000000000008048a8088c8100000000000000000000000000000000)) ∧
(ClosedState 279 (0x860002200000000000000000000000000000000, 0x40000000000000000000000001004010048d8142000000000000000000000000000000) ∧
ClosedState 279 (0x800000068002200000000000000000000000000000000, 0x400000000000000000000000a0800888008c8100000000000000000000000000000000))) ∧
((ClosedState 279 (0x8060002200080100000000000000000000000000, 0x40000000000000000000000000000008008c8108800000800000000000000000000000) ∧
ClosedState 279 (0x80000060002200008800000000000000000000000000, 0x40000000000000000000000020000a88088c8102000000000000000000000000000000)) ∧
(ClosedState 279 (0x8001000062000208000000000000000000000000000000, 0x40000000000000000000000008000880008ca100000000000000000000000000000000) ∧
(ClosedState 279 (0x80060002200000000000000000000000000000000, 0x40000000000000000000000000000088008c8188888808000000000000000000000000) ∧
ClosedState 279 (0x80080060002200008000000000000000000000000000, 0x400000000000000000000080a8000088008c8100000000000000000000000000000000)))))) :=
⟨⟨⟨⟨(b 123
(b 161
(b 178
(k 0x314488b3166b5a785658b4f6f8bd146cf7385eacc1d752aaed79f0cf2822dd4a87b5ddc528a5af859af45ea955617aa567d3da6314678a36397c479575a99e5657a2f447ad58f4f17a4b59e14f4298ebdc7a6ddafd2d61ef3e0c7a0bf6ee4d92d5ad9b0c578b3e9ec91a63159231496b364d547876086f1662955687b592f273bb13e4b7575f0de305563fcc3eaebea30b323a2cafdac31d39c3873af459bf5579ba7bac2dc1266162922ed7e8a912254a54979357c9f459ad5e20dea53c44f854d7c6f6387fa7d76c511e4b65e5aca169982ab6f858cd45ad562a5f22443eaa56ec50c59ab1caa8c59ab05d64b44fb142958e4cbc592e5)
(k 0x33c4e95b72b1436e432d141a796f29ec1728df292c935231692565827cb944b437aed7a2cc59a7da6db8c8e517ac91b612c6bb9702bb1b653d9234dd62b6f12bfd71d73733dcac529614b2fdad6636e8226cc6ad5da1fec71b621562d31b6c972bf4ae860dbe9e5bc78eadcb2d90cd4648bcbad8a35cb5ddce5a494f2f3639692d2c65eeca596ee58f0f370965969e34c96b05caab33e2637cc925a5db6c5b973478c15583258b654f88f5d8ac88f55b15be3065ae58ccbc5896f24319166122bd60cb426d7b2fa792d0c196c4c968bb60896b1566c93c42199ba793db19635db5db62cc315e217a85698f1448c9a0939099bbac4789999ea45af217e85cd3c59b6c8cbf45d9a6485e2c918a44d664ddfe242c58c8db53c9ed8e5ed71524f92f5b92d55b7dcb17))
(b 173
(b 207
(k 0x1250ab60bdc4e6d7350f59c9396b9871efb31838fae9bb30b9b92c74a2945116dbaeb0e586d72f1ae35dd66d8f92d616b58bac61ce2dbd6ad42aed62f59ed31b657475dad4af79a85b9355eb5c5b93558b0492b24608f74db6e5e3e43adf38526a51d67611aefd32215fc2de56325176122bd6b89b608a5638a528e9b67bb63b03092bf5a6096bb1b7452d692bae5e574b8c9426ac1c3d846d8c7acbf41ef361af3797bb63b0706bce5d663855bc4b326ac14741bd76db81c04476be36e5e3f48ee1c8ed7c5cd1d2fbc903172fdb58b10b14dc742667af32422e67a52c58cf46db28d58e8bd242b17b8910f6b169bf44d8c94588f1ee9b5db6dae2c41f29b3d8bd9ec744db6d824f460a6c97bcc6163ac90d723a3250ab169bf64b17)
(k 0x4743f5479308651e1c2d787478a51dafd51b1c7b94718e8f28f5117eb3c9824606bf17ec9076a963ac7c3a2c55893af8a3126ab2e6cfab8305567b37610ed6b72d63f64a47582a3206295fac7c38fd4043f64b17a595333c2959e2c5668b1879a9137989318ba95863aab125117878eb1f162ac5190c59a2c61d16cf17a4a49c925abc7556324a0bf59f9b26a1af1779935207291aa75d9f177edac1fb575597b67d4f3e871624bc4045dc5dae5988d609db596d860bdcaccbcae9516ba4a2ad6703283077595918341183251831924a6bc5de63dcafd5c5b99122fa95886dc28c7a348bb5ec276e1c5b9512eb251f35d1f37920e7cea5623ac2bbe70a2738714597de6c2206cf2073776e2c5186ce6d56182d72f2ed67e7e3a31c94a3b074649a9758ea53030a0d2d9217a91354acda42f51ef76bc5dfa9b))
(b 181
(b 166
(k 0x96b313d6cb5c788519ad7b4f1e21be61e7ac127b2515667d3d7a3045cb5d629b1820ac44db2cfa79297896319e2fd174f629251796bc744f8f1a0d3d62c922649445b159222c5ba65ae17c58b2448b5de2f313a2fc8987b81b25661371d40c3db258222c9e93da89ec22cf65f056117851773d25d8c198bb7ba6dae30428ebe28d7e7b17e8ba7b6c558cf428c11b6b712a2e67a516268eac4ac84fc66ba898b18eb15ae2e453d8e23d56c5788b70ab2b84294b47aad3ec56f89927c52d1ea0ac45d88f4fb1592e5)
(b 168
(k 0x23a6b27c458f39688b4f9651e77325a6d98779e6cb9d2c97771b64dd764765a35dbe9b296156d914ac7628c936e5a0c164af5bf4f0b55b823ebedb26e332ad7641dbe968ab3e47fb1cb727d8ae5)
(k 0x53d4d17b2d17635e92494a5b965aeb16232460b5d7653c316f34509b92cfeca2a2c132458b5dee39460963768d0d8e9ebd14f6db265a17ac11574f6f8589db631625757b19e22e6f634fd942f51e2c6a23042ed83851f34fb1bdc53d82df1b661d82728f917edba79ab5ed6376cb6071d24a16ed31aebb1561dc47aacaac10df0f6c175a94a0bcc4585d9dcf639d3ec91a62ad823054a305e63059222c5289fd0aedb64bb196b12d4fddcb2860bce5a22c9f7bd8cbe37c6f8575d8cc71cb2d8eba5170ef7182ab13e3059213ec979b3d3633c5cc45afdd6305924fcb464b142add6df28a3249f2aec6bd94523f0ef7a785dac460adc4eb141ed8228c90b1d6227d8af70c596987538b74fcdc1926758b3c35d9e28af9628df1be37c9e428ff5da3c9e98a7760aadcb13)))
(k 0x3cc3058ae541cc1c4c9290e495362dec6314c935c4fb7dcb17))))
(b 161
(b 115
(k 0xcb13f2f0af351ae3c5fa283274ece4c38a3299423c48cb156622e24c3e45f36f1126316e2ef96ae4779494f935232c9629217e863b265b0725a25cac9fc8ba1c8e1fc5ca5c94c0442cbc66e521be5f17118d70fac518a25d96ad10a96ae4a61f477cb47cb8ca14d9d7242691def91ae08dfad326a4b927046478b8fd24f17429fc20af96291969a1c8c8f99494f1a7870b76f90a7cc3861b8885d5971bdcbd66ab)
(b 91
(k 0xd32f6c71a6b3121c39d3b58ec3f5664dd3a3bd2d465720b33ea5d0583e6c31f0eb9878b1cde6ac698c79ce1d2e8f1a649c93b4c762e429b2ef6ab)
(b 99
(k 0x62cbc6b9192332162d7c9092f2186bc5d2d25b29cd96c2262e9a98796864d7e529704bf0f415b9052032115b8985b4fcbec69d2be6065e3166a4f64e314ef948d7242f18b8c508b9b9634bbbc8b97194b265a1e6c58cae49694512e18a97c792dafc866a5ec6291cb1d7d37978fd16f031a61225d62896add92eb1626a852d158aef94c1ca08b99a8c582861d1f218b862e6cc39aa3ad8efd94ce48b8b96a89f14aad45c25ed6fd6993712f2963c8ccbc82917909218c9553bc82bc496bf51994e6c49883e1c97d8d1622c45a1c49ee2972982b1a649df2972328f2b9192df211e3293fdad8aab)
(k 0x25f0712937d7c2e70e972022ee4e4de5f632ae23f0e4e62612d9ce1e524de4e11f3506f5dca72631d3610190a6f9bb1d6c4cac618e2bca70e31ec713f2f9b9594145cc5c4b56e41e7231d7329cddec69bae03f875d8c7c5c5dc9c9bcbec64e4b59a65af8e1fb5935f53abca449ca7cb58b1716362cbef6ab))))
(b 157
(k 0x17f25b9b24ed7dacbf97b66c8e3377b4b956a3129bd9511932918b2d1eb27cd87cb147eb4d56b3059ae4495f2c57893d6b99218f25126f13e5eacf0df7c8c12aac9788cf156c57e8b31de32c67b15e2b9165126ef62aac126b178bd65a37c96ae465bd64f4b0cfbd8e35996b11760b3e7a2ac9318acf0c56a9257eacda625cafa4ccf19e33d4af1126cb638b31b637cace3c55d364e3f65355166315de63c1c718cf788eba4d96f5a5c644e52e49c209715d8676a8d5538c563e6ef65ec3bef6162cd369fa076bb6ae6c7a93fadd7cab518c518223c4f8173fdc58a146d5162c915a1f23b11ab6c531d2f9b13e1aabbb28b1ce4c0cfd8a96d7d6649442b0449d643d56240dfad3284609577685a858d5d5ad37a95714a2b5632d7892d1576312eb362be47e8ad12624deac933860bc54a2c4b51422c5e2fd62b1d9f1d)
(b 177
(b 166
(k 0x3d42dda607d8aab30b6331c9f8db1928d53c64ac4ca2c5022cb633372d5c8d3192b77a8d30adb0b15577b0f5588f7a38d3559511beab1a6f5b5a8c6385ca44dba785cb14d358869bd48d1637bd79252df1d19225da6f51ea8d2d7619b9471e23e48eb91aef5b98b716ec555acccda7e66e5ab88f12ef79b1862bc45890359b5d5653ccb16d69992b17ad2c658d3898a7ae4c1788c918ef123aef085788ad779a58a32477a044758a4fc37d8de2b90556994705f1d6baac594a369849bc69697bd562cf)
(k 0x40b6ccd99b29ef919aed49dec55acccf056ace5e33cab946b5862a5d674780c64b98b3bd999a599e27b29908b71f2315deb19f477a8481cb44b736a32c63b75e5866e5edee51d6c9ba5a2c58ab325acf8ec1ccd973598c7678933d46d87aded2667d1dee4f49e93d55d8c27673591562ec63bdd2618aab59d1e0258c6394749bdc564ddec7ae1767ba4ed6ab18a0c363589592ee8555b3e5e3dc334fa1ef810cd9eec47bd3d277b12eb30b1698c762b3e3b13))
(b 181
(b 166
(k 0xb91aee9aac588b96286f7fb1c18e6fc3d8c6489f628bb18ab93794525b6335f1d9b8649516bc7458bd5ee3f42b6c22ddfac555dec7e8bee1f564dc2c4de5594cc7c59472e469bd47eaaef6a3162629636d88f1fa0ae678e9ea3246bb6c5463ac5c5e1cb63f4b1c766e2b46bb040f87eb4f1622d6e2153ec555acc658df1974f18afd498648c97eb6d6635c77df4b1cb4a7b7c49bc5723f44f94f3afab49b14cb558b730459b247eb1c49b2deb4b0c25190215c78be63a1ea9329c7a9bd722047eac6f54f840b8c8eb244dae5962b45999456a04192b149ae58a35c9ebbc78bcc4cd144fef31d0eefd09918a95378c13b87c459fa2b5ea2845988b8eb15de6ba7d56cf)
(b 164
(k 0x3275f0cb16ec916ee9b170e51d8e57ec76b14e324325369f2d8c399e6e41dee2dc6284cf72ed577b0de32c7eb4c58b37563dc378cb19abb29e2f261778b638f525b472aef6a319238cd33c8fd6b85db5c569370ba6111f413c91ac95881eb04b997347b25b65cc4fc1cc3c7421919c39635ccb9e1c8e8f628c1182b596e62d3ec555acc968b1162f50857acfc4facda628eb115b35718b36b890d1d9a23aad15a8b1f29f1822155aab15a33acd8a3144b4c725ac17aac592cf)
(k 0x64e0cc0bbca78d316ec97ec0c2c696162c5c08a5b15faeb1d61262cd6f4b64cb4bd92d0b7c3a8a3265b7b498fd57c96cdcbdaad6635c3065ac9678bb2ac6dbdc7bd6c5470e2aef6a31b6af956b3196305dacf81c746f9d75598e2ec628c57e96ca3cdc5b8a9098d75daaef64fc9b8cb2aca664d8f8b1fa07e6e55ded4613f7ead68f1da41ef63f464b6c83b1476881bf5922b2fd62e2f0e5b1da61d1eb5d7ca3907bdcdc215fa3f58aab599591b662bfc18a4b5929f598b76fc1c16707ac8b72aab362929638db20e7aacd92fda58ad16638c64bd65a3258b070c594bf59f19)))
(k 0x16b2964a6aa838a30c3b16dab3a3c645592580c4c4b5722c68e2c5463d4a3e2c315deac9fb9b598b9125b69fb9ba59392dab91661672158bd6d717)))))),
(b 115
(b 134
(k 0x26c60a8ca1883de572d905cde65ac724a414fa50c1cbec60c753a504fb28650e0a31d371d5e897c34638a35ec754b0310d5a8bd639052e582f12422954113da0ad45cb9e5e37458853cbd6a13743276a35ec345a9255eb6496885528875ab1e522e44ac0c5a8349f57ad914a295225ab1e3afd21e0e26f2e487a5450af4948a3d361eb5639290e72f23b236c93113afd71c2c3e94253d2548cbcc365a2e45083e92996a15722527d5a88562c844a6864a58b257e92d24a0b942d0e433b48c2e5761f4bca864258e472f7d850bec48b1c2254a2443f52a239687126cd650af45892f2872911963358b14a4fa28cd950ae41dcfa50b063aef)
(b 140
(k 0x52bfcb19557f9632f27d21aff4b86152ae48292123aaeb1d2e4d505112b9928172730d272544e2c75290d11743b1e1ec502e2b456a945e91d4d8892b5e646d4a59a890514aad23a9b15a2942a1dc2725982a1cdac7968ad5c81b4b2c78791d15a529255c9d5fec1)
(k 0xbd226185fa4bd5a25f2986a950f14225ead89b04122b13055a10d4bab448b057a5a8a12862e61aad21ac10fd37a8c7eb1d4ad30a55c8fd1213e92d1fe977eab5620965ca8c9490b96ab48b8858687d2530d568951fab96ca5c12eea4a61a3f49786f51c941be530d56a942c49f5689f50a26c15eb9c3ed5a25dfa42c4ebf58ae31a63fd2d5c96d2c4a7af497c7442bcc928d62d42f6ab1d7fae51218b351a6113555e8ad62bcc555e63f5a63cd8b1d2864b57a51bec3e8476aabd7f94f252b196ae52e34c228b91726f172a70bcbc142fd94c3437b1c8db545687338838d44d61d492ca5fe50af54a31c2857a9b0fa2f6aa0fab19e92d8dbcc4f8b1b08bd92a36fb2e582ef)))
(b 119
(b 136
(k 0x21c44d1c62c8c31e8e415470e631e0b1fb5a4c96892d0d1fb5a8cb18a1162eb6389114aa12d69314aa35e947142759e67329f2362d2c628868a151af439b166649443850b64e6bd29ec5448a31cc2368569bac8d88f51af44ce364952986b154b3b1122bd1e2954623c9da8c8fcd446c849ecb428eea4ee5b1b79850a8e0ac1)
(b 132
(k 0x2a33b236c72464b6770d23a42da6266a5bf440cee523149db4e36252a32ec96ae5cf252764ee1a28d8e2c45e8a3589fad913b8e91391c0e82276b92464752347b1e9e4cc5893394dacb1c8c5c8e791d2c46e520aab110a7d1526bba923b1cee4a8924a2b57a2f51e252a33161a12c736c8489cc56b4d6e34c2b54634dba590a3a5cb48f63a5ca896b1a6ad08d69adc8d8b99494f73a8e4a16abd14663b4e065ac69cecbb925092b16ae5cf5e77290b969c8e1aa516a2ed463161a6c858a8ca38b524ed392dad8f0f)
(k 0x14b0b16b52bf41ac8f9d88f6e8f3182a5146bd23aad8990f0d24f491ce58e53c9eade4aa5858951465ae4e237279da960618a7324a6d25c398dd29673448569cd2ebd2d457c3c51927a6943277278692981851b7423e5253e1f6b21f3b92a95fad30ff5a90d1472514b0b5c8ff14b036090d023e52a37e92d5cc944352a1f47ea3d469729e1faa356892ced1386a945183eac626c15eb9c8e8c792887a3e2e4f42f60a5784cd1a50e9f1dbda8c8f9358d92398d2c92a9e52cbd8d92514220d1e8d2b4bd9eced82f1)))
(b 118
(b 104
(k 0x38ca791d9d94c8ea8c2d9039191b103234b86b2dc18b5177a3c91b8e66fb11b71a164e63a306264ac5690344d3c2396e71ccc47512c17d87b0b229cf6bf0f6ad22640d0223b4194881d4636897e9cc4b8892074f304b23ec8191b8e95d7e8c189a244a5faad0f644d2e95a88fd7f889cec25e7650d46fd060d9dbb0525e3be662074f4b8899ed82fb47a443d8b723b2b16e6c9cc44dc6fb0d69344873364974a91d23a18aef21cac5492536a4c8285b9990560beca347abc24ab74488eced4111b9dccc47676974951e252fd0b7398b74bc75feb90579edde414b1c9424b9d0471b77ced1e0fd44a1481c15ba23c2de769725e29e46ecf3b479fdf62b4378ad73a3d263f429d0a4955a1715193856ca5fb0d08e2b4a7959ec11d1211d4eb7398e715120a5492ae48286921a6f0c91d237139d94f1fb3b1fb0592a3d46a5)
(b 110
(k 0x11b236eb44ca394d95bf42b5424152246df637d5e0e6c712bbcbbc94ab5fa4d46f8dd7e86f75b1c2864612b9abae364ee3aef2b69e8911e3edbe2d5fa7594f31c86a9c828757da3dde3ec58d3d5a9704d5a90a23c4ae772916f1b369291ba43676694b86b23751252fd3989d1023abac5b88363ad55f2523a4d5be4d49095a1cc57cac47b766b617593b8986e9b5632c647276ff2368f0ea23d6aaf92b044791b2750b08995cd5be4348296b2d735958b79dc95d64ecab92b44cbc97b1c26b5795c34d97ec3c398fd47861928a11121724a57492d3cae277297e89329f3b8da3dde00f8d85d824ac4794f278865bd5e83097a7b7449ea69325612a9387913256fd2bd42736393b1d79dbf4a5856c9c4bcec46931824d5be4a55a285de43c92ca5fa7322627735759297eb761aa5)
(b 101
(b 92
(k 0x9194192dac91c9cd196b54abc4198c8f9130f31f0990316322cbd165ac759c63492f099673d907b5f5e46fb25edd0832bc97a4e4744a8c1b92b24a47c42e8c8a86bf48e2bd4b1958e3fd72102232c6d191d4221b791f6436574d296fd53963252512a261127a8a855a4bc50e8c878812bb0f228ef24f2511b1324a43c8afd1bdac205fa12f7ee2c3f61f272289d06730c61bc42923256fdb5a0c44cfdb598c6e5acb90d683518ad04b23a3d2e4945690f5388d41cf44ccdb0d14f1b048a9c962572f1b8eba97a324b8f23bf4e73b)
(k 0x13b1d7452348e87d92375a8666ef15e15f337588d6083985d4690f34bad3a3ec8d88946abd6a2455b130fb2522b491a34f6eba089d13adf87c1c2356a46c8108340aa440b04ad7580e6757fbad732510216c51e5673998a6a4b6b13b2f2f33b878fb09eaf1337da2c238377d88157a8c42842dacd2215724cd221855f3b1d627494ab4d22b51a103253a9cd1221e9d2d643e4e9115ab18ad08df6732de3af2bb59dba3abcf62c64ace75724a55e1a43eff3b04e31ed7272969dd1d2efd))
(k 0x2b4ef21e49c419edd624e7b4886d2567b57b1c58e42206ad48847ad55ec11de28c56a3dd6b9))))
(b 121
(b 123
(k 0x25230f1d82af45e929a197517aff9dbf447d0b22612dda4ee4afd24a12ddab95eb9cf326a48885c3cb72f5722f5fa4cc3e93d2731f99af60adf0ae2750e2768110e4960ab16088723f050e21c63e36828e86873dd045887d10e4ed1e6d73c94998a19d8f6284fe12c1b67b3b09705479770da47ea7350b1a389996c86556a71d2a70543b057aeb)
(k 0x37c76bf437d8b0f3cc62c14eb24a4c5da2b482bbc9785ac85dafd37d8a37c8291b5bbad8242c98925978c194bac504da4a5dafd18262e66a0bccbf889206c18fc157b4b0af769be2851324a2d636504275366358bac2354223636df608929758ebb48d8b90af7fa264a0a1a1512fd142b976bbc4beba8690f8d9fadf6295712ee73bc99c4c475da474914bbf44489535848c751e1bca3889b392d2eeb1da47435bacdf4496f21d1eaf2661b65ab91ce2e44f63aa1999413f494c3475c6d124cc5cd645ccb52e4347987f75a84896092524afd12a4b5731d769cd7b3b2762bdda3acbd8ef57bb58e2bc5073e57dac508871572f7a33377f8ecec9cc16662e4416eae7929b4439b32d777a18fda39479991d23a51d1eeb10da0ae676972620e3297e843ae45ccee3a5554382bb57aa3))
(b 123
(b 106
(k 0x14a5e4fa8514628c28c4e28c967d7d8870968f52b9d1317a49410a9197c75f64860a1f67d73c0c468b9428a529f556288f2ec9a87d8e87d8bbec2098e104f7055eb7c4bd76256bb7d85b4383aa5c3324b2b1070d12f1b9d94343497889a161b3526a536522ece1cec664ee364a42950b3586c958a4d49e885929342d85b478a33785b1466f53c4628c2d9ddf628e0a28e5b439f41f50e9d5889d90c909dc484868721a1f64a7f10d518a34094e23b435092129e7b0eab12770d24a4b47b9c4880926afb113078b73b4787da3cee0dcdebb1218d88728269e568f92c157aeb)
(k 0x24421d6285091a68915ec142f51ea925c8e94f25851a850e4ce0adf1722e52fa791d43bb49793b22ef11fa4bc9aa161edf24a2a487925286fd9da165221494ad436aa66aeb8688f16a43153a1a5c37854a951e371d623c864b0a528f4f6f93312f2575c147891d6f8a51125b4885b287534ba1d8e51ca3c744bd8cbb1be5adac6f8eb8e83ec956b3b24a878bb448fb76cbd6ec5))
(b 111
(k 0x256b514b2714a4ce362f6162f626f326a4c4b7256c585c3c2bdde5645ad4aa93ce8212e95146a924ebd8585792f4edaca39abf4948a51835114f62c3e4e41e4621ca990c53e8e7312e18a4f828b5438f739dad264b48dabc47a5248e36eb13d8f8a7b16370507314b058fbf6961ec5790f15e97cd94cd3894a86ee53e8e53c5e65a51e1f77e59050b31d28f4128f0fcd9cc718735790b93a2e24444ad52f87dac414f6416d6262a15ae9f2395979073529b45292efd0c1968895091787bc546df)
(k 0x13b8ed3c4ba649786d5c8999f5d64bcbaca5fa4a4959799dcbe1e53c9790f9492f99ced1e4ec97c9c94bf49abad330d272256a18e8a8a9ca125e236fda5a3c4d63e4ae3a89998abc74574b5d3e568f4b91d2724ae3a48e528f27691c343ec6d4aef27621b3b3987308f9cd752e4bc86945bda4c8ba5f2b11ba286d7ecee1eb70fb4784791423d5f3523a0db1dbc905b188957af45663a16dd611f1d578af97d56562764c6964edd68f8d89dca4aac9ca6c3e1ac125e216892364d6262f494ad617315791329e5363648c52cbe4a8bbbca78b516b4f44c2df641c9d09d95ad44aeda51c9496f2b5ac2e1e20f0f1beef23621f2f6f887a253b351259c89d87c2dfae3)))))))⟩,
⟨(b 99
(b 112
(b 101
(k 0x1635ec6df548eac7873b436a448ba5a45e268187a86347ac476a744e96d83a44968b18bcacb721292ea94946f0e4888d76907236f13b4b19096d5347acb50328e95c5e968510a162978ea1a23b2f8381e7328f162972368927438e8e91898b1c4d0781b4c48897628b9b196f95a06484b1a74a1c74f589848cb4488c7a3d6248636c583bac8e8915260e25572123074692f0b76f2533f52e570b)
(k 0x8518218285182ffa1bb460869c762e869071c6390794783ca3c56c74734328685869978ad69c4d3e1754346b6c4b92147896d6cae3ac95c344288f8e92d7ac5c838eb8688f4762e5da19072c70d98847c5c15d82eb22ed313e2b6d747cbe26b1216285de215c656c698db05cac96c1e1a81a949789f18257a182db2132c5cb795f28b6f39c36560769716d4894d5091d42bbc4f92d7f90a50b049792d50b8e0e2c44fa8441d4225c96855c8eb45c909177f94389d1cb694d25b21869c70722e2432f25fa325ab625f17a1c748682b97907b9d8c8ba1642c86a2f21b785710b4fe7ec658e5e45d43a5cad1ec5))
(b 118
(k 0x35c9dc34b290b8c88522eb17abe45689f7a91720e1550245e3ad7286eb0aa20eca0ff6b50e763d62e23def135889d11913b134fad5b6c123295a3a4d495c95130e3a1dd6d727244cc24e60a5be568f86895c2c27e16a57c8ff24b1308f8691b92bac298952148e9f51e2273f1153e48b5d821cc55dac55c348989706e870ca7f55d0c8e93924b05758b58c8a50c2b5057959d61656cb6d1c7c962ab89a3d5ac520e27df22e42b33d838b924a9d4fa0427d827513e3de0e4762623e2eb10975888ec5d0ac56b91310b490859ca26f7163177a89d10d479233b13af71622ae1a10f0d95b15d644c3e94c8e97c899e43ca7c4b87955a1c3090d7c9b6244349862645c3cc4d628f21a1958a64430a462673568850f23dc86871ee1e53e6313e6b1122ac50a7e9223707207137b9cd4ab7)
(b 110
(b 161
(k 0x4b45099985984a28a4cb5de2d616f933e3fc858757587542e6c6b9873242e0a4d4e7bc45ac4ce7c2df3711e20c2a17788916f6575855d14b2d6e16214a4c2c42b5c9abc44286d47ad6e2b90917c89ad445ad94a6ca5d6317511d75b8595b0bf97172b76bce4a8921a68ffae95d85842a95ae23490a9aef0462732f429292c7494e5230b75c1c4b6be4de1665c489512dd7cb9cbec621739303450eba8981a296edf2b)
(b 101
(k 0x85142534ea4750aef23a4894d54baca591d16224736236ce8da15de2c5e3172423ad2e3ad8248c4c0680dad8957180d11a95cbd0a1d49cbad230b)
(b 181
(k 0x41c489672737320f5b258ef318ef959cc3397302841aeeb65ce5653c5690b9c913a3890bbe0f8b0ffa594f85d6c85cac9659442baeef216b5318ad045778c2910b6b5232a909620db71ba15568f20e38cd61a48ea34ed2174b4ac9580bb9a7e571d66347abcad8ad8589115ec1215ae114c114a9111d8b92b8ca0e85778bcc2ca3c656a9f)
(k 0x52ca4883bbf16631723ae0f7328e1ff1729f0b55913b98831497ca2e4fdde890b63fc9731c58f72173f20e0eb2d859998bdbe5625307292949397183ae65f30bad87cc4c9c88bcfc25ca4a3ebc8bd3d5644ca7c2ee79b30253471cd50b0c317cc85f216ed276476663be8aa39d6ca16a75216e345c1d69eef44e2c8388dce4a7c1f1645c8bc6c82d3c94c1d574bc9a3c8b9712b834c2e72304ad95b58a9eb9bbe0e0773f0af8b8878594c2b99e561de8510a41dde9703733e6332e5342a3d576b1de3bca1156eb4660a4752515b652571924a27f4f78a3ad713e486564863aef8b9213031d0eb47898a911a71b5c4f91d0a152a7f5225c909fe9e95bbe0f43))))
(k 0x1190c68313e45c8ec4d1978a06f92864656a45d1356abca1bfc4f88120640d3e8f6d8ef22e8f5888f05d8bcf49dbac9f0ea2053e20483cf51d7f90304792d1a0e53f4313f1357b6c40a265c51d7f89dc347bc4dd6b12062c62e27cea25f07095a9e7b174290d75add82d7))))
(b 75
(b 113
(k 0x4e485aec779319c92db390520713b1a3cb991d22747bd92d2cf8123b03b1cbc5951e53f7673e5e4bc96dbcee4b4dbc9c96dbe730d0560faad13a6f3d87d326e3868474783f22e49f7627baf97aaec6494b4cf41fc149ec5e723ac4bd8aab19db383f1bf59c9877d7ec637cb1bbe4ebb83dac9790728e97e2c85d6d1e13c56879258b10ef30b04b5218453fa3d574b)
(k 0x16b2d6a51eab12629f1a6205b67b0664bd3e41c818ff6fd6cf651de2113adbd441cf6d720edb58a9c41c75c4ed60f553dac9da3df210db5cec14d5ef16baacad93b8e8ef5886ddad5ecd20e235e25295a4e8274f681113b5ac4339032076b3da94578af9d889a3c57cede2ab6b86723a2760e6f20e4353a41ed67b1b6ed0efadac59abb0ef2b68d8383fc98838cc7c8ef8396385d6e5e41cadb5c6f8f14a53b9c95b839be1a1bc2861a4bc50c344bcea8695ec75b4783f2972f034ce6965acc68f57838daf711179f8a794f8393982d9ca390523707b3a9f93a594f2da53dbf1727f1327f1912307b5a3c98a3646e0ea792508fb1c2d1311f1929f07b5cbc50850c9c75bfee21fe61226f9b1951179a29133c47cbaea3712923e65e4bcef63b5c3556c5))
(b 67
(b 195
(k 0x32481ad6979032b5924bd72db02a0df05c785b4f90bad94795ad651d8721657cd984fb04378bc3a3c47a6e5ecb18a1de41d3ec505ecb97aacb898fdd8dfb293d8c92510b5b1934912f64cb4b192f7a87aa4592f7161648bcdb481d8c4f91a53d35a6df24a2dbd79596d8d8df2da854fb160e3247cb4c316c6272c51932d262df34d8462bb463f7637ca692da73d19237d8a524a4b246fb170e9f3165bc772b8594912525f87c58abb3c6c258d3d18abddcf4a3cae2eb7)
(b 179
(k 0x12f16f8b5cc5b8b7e1dac67f563dad62eca88cb3beae1a514a294c42ee65b5bdbc558a622eab0f98baeed642c77a165662ebb0de32c83b1446ab156a79792d2169735632c9b951b7b1446ab8688eb4c8ccbd3d11d9792f8c8f79ca5b0727a4c68a57e5b0d5bdec6f9a782897a7e1a25f798b86db0462c2c6ed8b051f24bd8b170d76d878a845711e6f6293d65c357643450cbc6090d6590719fb7c358a23558c925a13f39af8f797e9cbdb5f3706fb789cc1caf86f2e601cfdbcb9cbf4f0b2a266492cf67e10c1d96edf170766cc37e9cb625b074f4968d3a28bb9edbf3e3151797c356f63)
(b 101
(k 0x9ac9c83dc497bd4c7d1c7a98227d8a23d9238c9ecbdae3249e89d4fb4cb0c760659d2f35c37eba4bd3ed3326163044eb4ce31a659d1e6c55af92ce13b0311e0bb9cbe262935103f2d25a567539b0b9648b9272df2a29f698b90a16fce45ccb58b9f00209f1dd94a6b173f2f31e66c2c99c968c95d804776786d8c978c910d56b4c8e13ea71430314f1315a1133933f2f2fc34177b00f4e97334f639784691d62be434e7b392cf2f8592d2ce2e407ccf674ed8c6b8d7788a1759bf3986ccc608d76d9032168523641e1aeb6494d2cf034348ec2d969b)
(k 0xc908f1ff2f60b6c9794a40c86a7d92295da0cd7ca3c898f9818f985cbc2e53e1bd1e50c35b60de4bd3e8f0a19c8b920ea11dc648c937a3ec70d62aec5d90b2733320b632362e6161bf6381e9d1e2e6d614796d8c8ec0c478c59cc2e5e4b4968c54b4304ef13177034ed8c2f6977c8ed62ce61acb))))
(b 59
(k 0x89a6c608b12de9f8b94781d0c9cdac8e91da1a3623c3151fcd8b94781abc899435d917226f96994328aef46c6093f47c4d8aab15673d1e35c8db4e3a46c60848d0c8db5f326f8c511ed37cd1ca88d37cc762651450bbc26d564fd72d7172c98badc64896e7d6e4cc60b5d56266d39cc344a52f85ad64ec5d8d35b943579172e21eb218bd0c96c3477ab0d722f6b579aede21a0b25c3d877b165e32e1a29aac6292fb593f0f985dac55cbca6bb286315ae85abc7a844b4dae34d923bc8e8d79ed44b6c652d8383253e0b86adef72b)
(b 179
(b 51
(k 0x17b29c448af1a65bbd8d3b7adc648c9588df57856b4c8bcfc8b8d3d5ded6e7b16e57f5622eaf2422dcf6484de5781f3beaede35c3e54edb15ec51aeb7bdaecbd94b6090b25b2111eaf2df3f32f4b071c662e4ee1a4fe177b6293f23ac107bd5adc5bc57aa7ab47b15a6ab)
(k 0x7750c90c348badc3e73e1df07a1a1a42d6eab19645d4e4856e45d5e7b0f62bfaeafcfc858edd1f1645c37eac62c34908c92ef4645c8b833d5e9d5eb7b79ac2c54e1ec2bd8a3e469cbe0e34e1ab7358772dc4f8d71af075b9ad760f61709fb7c35577b25a1ed97af8cb18b210ab60c1c27d570b0bb2bd571715e1ad7632e0a2ee162ae2e7bd39810f7a8c1c7c8ab62c5e5e27c192851d96f35cafb24ee3d8c93032f30232cee3173f6f65d1ebb19633f6f62aae1a4b496dbc4f6a3371be3d5ef2f12f6989f8cb96f4e8f16f2d9ac1daad8b0b1de3161618a6b4a99f3576f33f2f479130d1ea36c97d44cccf5ae54593175bd8ca798128f179796fa180996f25f5d6f4b))
(k 0x3144786627f47258c51b71d0df13a1a1abb23a21d62a7286206363bc5cb5cc934e2e12c4dd0c2589ba1d1e262ee1ab711b5b8b1898b7bc5763d48989fc4df2c110d478e321a8f89adda635d611af4f16f1b11e5bc5bd1ec24ce9e23e371316799896e3ef69cc358aab)))))),
(b 166
(b 120
(k 0x5144869a286c11aae18e95d0c35d89b8c8c36ac757b551824aeaa9ab6c3868650e5607947af63efd15550c60b557ad118650c678b160af63a4fca1c749fb6e43131b6136bd10ac310adb9f92b1871f2c7435f93f13f8ec4c4d895d8eef43588c113630587558c8db1a39fc14183055ea6c6889b0feb3608c147b0dab3d)
(b 162
(k 0x27ac117e2ee7e285aadb1a7191824dd8e305ce8c8db13a6dd565ac916a8c95d4f63efd1fa2c31d628b6b4c6ac757af523a4a6a63568e1ac8b326c718664d0ed59b94519227ee143c742f50f2da193f253594f63ed1)
(k 0x1facd2862c5c22c5aac91fa23d92c520a2872b64b445891313ae75e8c323a09d50bd4f6bd1ceb1648b113a13b1d24313649edb623ebf232b910e4ac43c7d42c92c6db2a647d8e47dab0510a3548eaa4f6c368d04588c323a7eb557a35490ac44e8bb355eabd6488f628bd1aac9365a630c47495b26f23263e45d8c8e9fa47592d568acc6d8d513d6a94358a6c4fdcf0512a356b204d4d9654acfca8cb63adb5e8a12e45e8d5968d58cc148e8a35eb6da230c90b145b58a4ada3050b162bcdea2ab3f3cd191c22eaba554708ba2ecdf05bc9056aa872d1621d6b218f2d2872179c4c6892b26e31657834d86f36c8fac47ab157623e346ab3f051bd57b376a92d6384de0ca8b9c96b6c7ab142f5b6b10f6d1a1c7592c1)))
(b 116
(b 191
(k 0x1332562f65ac9b248e8b3a96ba28ed6174b392e673f182d53ae47516475aa1d628b3763c74c1864b1e9b2d2fe2c3d87bc38dbb595112dae306563ae5236c51bae5a3549ce1d6f17a564aacf50f3f1b24e45f95158e1c51dbcbe59c2fe73872b222cfd0f2919217eeb0bd4fa1f0e2fedf2d87ddc22e3a6793f4b57e2fc5ad344e94d99b258f6321ea692964c8ed34d64749e8bdc196f70a8dab3b)
(b 119
(k 0x28482b1c39acc59a5c4586d2cd0f2954643c399579dbf43ec152eb514625ca38a34ba1e1e4ed7234c4aacc1ed4a972761f57aa382b045990b879192170f1c223d8f1d5290b116c7216b35caa43f89d93d8ea15824b44686785ce552c32be25d822b22f636a39d93728b1d1c95093b58cb4ae9a628dc263c6e9ac9)
(b 111
(k 0x3244666e26f1926e2c65b4d26ec9aea94648c3416334128e28c6489fbb987939ba3f0f17e28ce6326c6534a69ee0b33)
(b 183
(k 0x13f0f72d1931d147190a72597e8cad6e927e2d9192b287c593f2ab198285b9d8aab24565838b2330523a4fd933b518630814396c2e887b1955829ed7f5720b392c22ce56474326564667b792e652d4e5f8e127aeb1829959d54c58292d9d83accac11169f072bf23a4ddd63053b70a9f174d)
(k 0x4fcab8b337955b28b31664b21ec3bfa8e5e6972d2ce4f42a587551139e8e9aae8c36512506ea506af679fc7436e164e67a2730b182ebce861cfc60b26f22733f13e325674daacac608698c1acaeab0b64598c161dae7e64c7c3269a6792b5f93923e890c947a94d76192b1cc878b152a1ccf0bbcfd725de9a9f27e415021554abf25a182a7aa8bf15319408a9142c952b0c9f8bf74c7cf7530c114eb1a98c32a77727f19ba88dcfc7492d1a71bd1a3e5dd6264d7f635ce722721b67b8ee4c34e7694dcc5fa0b53a69392327b0875393f20b1961d4c59e7f6325eae8b)))))
(b 121
(b 107
(k 0x2f463b7c8fb244e931262bd14d98ac5d62645faf5be0f550d85927b0b562874af44a464d36624a63eb1758bd738bd2c2c716a62a6dbf0f25a23c5cb7e7e163618f8df2362c63e2f662eba9890b145ab7c89889a7562eb4d91f19c262b575a3c8ca0d8e17a58bad76c113158a963063e47dce4fd9230419d3ab11613cb9c75b2536b31624c54b908b109d75ce63e47ea64c44c458c7ec73923a4c4a0cfe434d021ac643574d88c9bb11a3c98cdc9fc7d76d7)
(k 0x3345348d6baec8d91a23576c10f64edae1d67b46afc18e9d7e9ce2ec1ad0e0f2873dafc4d88d2829d3db1ca688d97713b633dd36622ce26c93260bf850b3909ec4dcc41ed37134e94318f1364b05d611e34d3f430eb908b32f88fafe0a7b23a2e6424860abb1638e95d28650e7b1d47dd630444d83392634d2624fe3b4390a6daeb110e3a5463ac2cdd6a355c96584aa851d56c30511e1bf615fd4c1de1eba8874784e83758bad6623f615fd8cf65850f2524a9775193158bac1fc60d867f055d933182262a121e9f266a36f86fa644eac458b05d761638672ee6cd465fa1c37eee27e664b1461ec3db7c3c8c94792ec62fb1c518ebb1aee86bd19226d122d45e8c95abd44f98e10d36df878fd09b5abd52e4148ca6c7ab25822fc7e94d82aec4f89f9091d58a6daec5))
(b 111
(b 191
(k 0x28c96c3c5361e2f582698d313e28d62c97a860cc487b2487851b06de5c70e22e66b175851cb4648eb96e1cb78c18edac758eb8e8fd1d71d1b6152b175cb70f0fbb97c8e8f30c18e8c11bbac54b7e6225c571069f17d7e36c8e852a7490bccd3262a907b4eb05d6375884b12213ab13b97e7b09e585d670875cc45f58a3c588b11e64b5d89d36c4e90f1bac4869f0be9764d8c5a8bd6d825e9b1d0a32c582db7a83ccc4a38574cd762433d54ac5d628dbe3d4998c4c7e1edf30ac13541bd76db0f625adb11a7b3b81dcf2434f83709f3337ac5929b)
(b 186
(k 0x42c43d62294529214bad5aaf504b529464b45193d4a8589c54a4ebd582db0b17ab4c608bf62905588a52548fafc42d4a60cc5d220b4d3a4962a46dafc06f4bb191f82ac4f64c44ab0586eb09627452a548fafdd2294b59e447a54b1afd86df)
(k 0x82a53931826157e3130f98d8c2a4c2b7d7e37e635311e4b6ba46475cc6822c46ddd4b0a2c5897c6aa5d834712f572de232c1c99770f3313544b887b7f2719ba873ab9191c2c3b5cdc4b897b089712f61398731fab5cc6c6464589ab614dccc9492125b5d20a4c5874125241e5a4140ef8796b2662c1a5898b048788db066393151c593120b1b96e8c9e864b066363a389f16a28d623049a89f64ac7165f3463556a732363d8c9b0464b56ba57c4f89f2f9bf4b8f7938797ba0a6c21ec9192c147b0e6e2b2355935f2a617ed62949697ede136c12c68eabe2c5898b16257198c52584c592db3d8b5146c96ac146284eb26aa36c65c58e8e5b5f31661f474798d8e674d)))
(b 131
(b 106
(k 0x63216a51b6f520ad72264b616465e62f44bb15ea42c8e8febd6ba6c3d96a0a53dc2cbd6d8bd6f89728e51d17732d22c71612fc74d9312ab1b9dccc6d84b7089b589475ed0dd62f60aa30864ed461fc4285ecb60b533d90513ab989da1a1d1636c6b9877a9dc9f89d27ef54a90e3d44bb6d4612ef558bac36d2a22d0e8516251d46bd4da9c8d8876a8528a92d92eeb10a5f3dafc10f3f338a523285262a923305a98b1564c3c144396cab9fd36152871bf0545b0c6189b42c51c4c82b4d7a1629b0fec32ea2c67b0523a2c67b0f6b8a523a4fc3ba8db679a6cc37a899294bd10b61cc48e8c398a546fd3626ccf92d3226d4aa31362ee632ee37414eeb12fdd6bb)
(b 120
(k 0xa52e475b14bd0913dafc5f89ec850a1aacd858b12b3312fdd61622c6ea9b5ead426d624f89e99c976a86a9ac999ed7ea92322c445c654ed32ae4f4b5c76be4e9638585e82aaf6bf1d21f0bc489d17b1d09f5ecc44ae630bba9572423563b5f2748cc2d0a2d458a2c8988ed7dd64c6427934c2c49fb863a9d0b19de630b9c87eb34859a6a511d2c70b528855a9314eb6c2763a85b14908c33dac69abb)
(k 0x162bd0bad0662a913eb5ad4528a52f63a2f49e88d6aa96164e8d52c6a5162a3798bf17f335ab6c8790f799337a88536c9094d85bd48586b988a558d7e4d562eb5d858aec6aa944b875a5d37335ab14858a55a8bb13625eba10ad5216a352ad5e6cd0d62ba8b5393d668a90bf5e9ec988859e96b758bf5ea94528c575854cc6162fd7b0f61b7c359378c87b6697a5345e8b143a667b27e8b538a56a8255d67342c87873bbc6475c1576d3)))
(b 191
(k 0x3246d87b64a9c1bd7aa311628daa4b43dafca88bd1bdd6a3bb97c6d8a35389fa8c89bcc89d646d967c28db9fc7489987a38dfb3cc4649137091d146eb6d8c91b6a35eddcf61eab103eb6d462c5eb77459130f697146f51b64f63abd6aa1c1f8eb1d6db3d99e4c4950f550b244788f648bd0f5bb9779eac4ee2ef3d708dd77631ea226e75e86bb5490ac451b85173b02b648d714f21087909768514621e7a28cf6eb6d885226a11af3d6a8d72f2f512f3d266253651469fc754d7a87b4e8378ddae0dea3176c544d92eb589134b47aa5b0f0de2c42c50e5dcf6e7096a95186f5dbac6b52a08d51b9e621bc2baed6227a23d6246b9dab1d1ea89858b6cdf133b0d9498d065a4ac890ca2361edb0bbd86561bd62f58eb257a9b)
(k 0x85cac75a1c45afc988d7216790f6875388b0f55d90b529ed7e4cc5287b4ebac5dc2d46db14621c9f8a598c2dd62edaee111fc29b661e622ee2643c3d88589b6c1be7a2ee3e6288589baca57a9050aaeb07b5fb6c0f6b375a6daeb12eea68a92ae2151e8b12a21c61b58f554931739eec627f2d1eab11ae85cc6a6226d71ea23dd6951316bac576c312d6d96a43c6ddc447d6236e7a91105428e7529ed1b7a8899059ec84989339ec75aed5)))))))⟩⟩,
⟨⟨(b 157
(b 172
(k 0xbb5947caf62ef025bcb3b047c95bc3c7f4e7b1a626c2eef23b8ed509a7811371f6088faf606514a289f2ae7f6528b1f2be6aede13ee74aef72d7cd0c50890b5c28490af5da50dae915d85eb9c2cc5ebb522bb2c63269e9fa7c3253ec5b28bdd0cddd3e5a142b328a9ca7b638fb64668d325af115a5365a50deac958847d92f15e8c1558f129b2b12b43d0cc3d3d8ac7)
(b 118
(k 0xad293a7156294f63d5821ec83bd5f214dc76b14b7c9ae35633432e627a1674952ab6164ec3552ead17a9f315eb0d1ea14a5916af56288758b1c638752a2ad15abd14b56a94a2d8d5661c86cec4f8bd438b352c7e724f465be456a95cf03)
(b 127
(k 0x4343e616162d7b2ab43e5da71d2420ec95890d78cb4959195a9076484a67263c35e2c5)
(k 0x40c7c9295ebc4d729a31e0e0eac990bd45ec642b6ce818a2af5f232459a9496af452b161a2ad8f0b1ae272d72766a17ac5948bd17ad717acd8592d172ad27ad7162f51254ec0dce41c58bd45eb9d92206e7162c93c45e859b9dea53459cb59278d3c7ad7471b2c7a8f5868bd7ca06ed1319e90d85b5d236523e3d5422073d909192cf2d25b392872512a78b650315b59d769da5a4b6970d5e8c12f483a942b5ce43643032de66bc5f210ec1192b113921a4960922bd0b2ab63d048693d21ac5788a17683497b652ea6b4fdae7182adf22cc2f6434f4fb648cb1d431163150e5953e52c5890b31d8b7914f6289f38c9ca15db652b845b14244a1a16caed55c35ea5acad8966a94935d56d9156c7b18c150ca5c3447c52b150e55b1e56b5))))
(b 127
(b 110
(k 0x42c77ae5071722b4ce2e52b0b11fc1d663c5576b0855989f508a16493f10ab312b90895acd42ef23ac98b8a3ab4475f2b389d0c569061131d3243ebc4ff23a14aad95c2c4e93f8ec4c6091d77c1d3e22405d5a2b9cc3b5126f0b98aef60cc568aec67755cbc598a544c7cbc55615d52bbe0e2145ac2e7251496a177b95c34528ae418a514a115664752b5695d2e2c4508b142bbc43616a52749592bb186b9692b59ad50ec7)
(b 89
(k 0x60c1ca497341c4c7c913bdc5ca788bac5064f73e7f8ff33e4c28ab1899072f2811da4f60683be47fcc427eab699457199313b28ff1930727f13a4907216f90e37cc4e5a5e4305e31323af98bcbc2d5da8c864857778d37aac62e2cd4732c7c93f69aae26192ed06bd95c6b11925b5622c5f2b383d0c7c9ae15b039c8a535c59b260e3c44bea296dee570d)
(k 0x10b166465061c631d830720641d930d96a7625f1310d60b1de2a529a4189b1c621592f5968ef46dfe4e4b6c1c9dcae1a3d4a096356b4c4db1c7889b1a65756be6262b43dd1c638c9b69f31d28a0a14ab8c638970fb26da2b4d37cbd418d8e15cf91e28159cac2e89b102972b84dbbcdeb98bac458856b253629c608f958c5d39182b941ed620e9b10eb305cbc62e2c52e15ad35995e8635c6bc1c64ae61ad521a588419ec41c355a2c486ae452805a18e33da1aad4db2c5c90d6085abe5c65ac69a570d9d9131f21a713a194c5386fa4cbc589ec78a166b9df0d4884d0c16988571bd4428f9085a192d72ef21a242b325ec17883ab4d62d78b877a5c58889b4cae136c114c1f3b8f93fd0c65871be4ef2f2262c58238cb1b4d967b09e40c7893b7cdc52b3f97159cff4bc355aab)))
(b 142
(b 161
(k 0x1251af3d242f116f62852d462645c97b15e2286f1176bd292a56baac8993b5289715d77949699845a925778c76493b69db452ae5625cc2b9ab3b45d7a34cbc913142a5cc9845698383236b962bd4a09317a89eaf6165264a89b9c5e8b5292a5628c57a90b24ecb276bd6b951304bca4ac578ce4629314396f296296de73c5a772b)
(b 164
(k 0xcd15ac52f4d317b4116a4bd2730f4f569515e8d31a6a1a38c51c67b18ac7b1aac979621235111956cbd8a50c60ab458b1da6292d32b72f71bd45e8d313f92b355a25cc56c99717aa12773f60c741dd621632f6491f27b1713b59b657ae7)
(k 0x9b24a3565a62c642f58e3c5ae25ac90956caf45ebc4fe1923269f254b48fcf46b85ecfd8226d92f1979251aa3557a24b4542db4928b15e88135458ac2bd14792b150b5d14f638b192cb458890aad722534f5ebc42157229f47588a58b39dd1caece57b3d77877ac46b89fcf582f11ce2c5de3049c94f9fbbc92e2d025449dd3c2acb19ef773db38e70f7638f892eac4b966d96a8e72c2f129e53f0f3d49686bd19a31de21436d7a8a11aa3914235742752f3195eb163b170d75293d24a811a62923f77a959618f2b2b4929256cc7c19a65166a119b2f9ec5d7a1a4a7dac77949156a556cbc496de51cae21c2ba5e9ec723aae91d92b658b0b)))
(b 112
(b 172
(k 0x12524246ca3b057b171de59e2e4948dc5c7fcec51e2f2b33e4c9085989f0ae9b7391f77af60e162f113f2b97912159bd426ecee760af62e58483af607431227f9792c6c52f2b18b8a72c69f2b62cf164aec693aec5287353c83d8d3e4b0962853e3b5667b19641ca8c5d195e83d9dd629b609071361df0626d96b1236bd818cb08b1ae7bb18c59dd3644e9eb1162c556cbc7691722eb310e1d88925a7d7a12ebd6a84b1425691b5ca5d8a3548bc843bcbcff58b648fa1678943287170f626cdebb2f215ef64aec71f5e8b30b322e7bb1a9e8b0ce0ec57379173da6c819438ba1d62c7)
(b 187
(k 0x25a4b5e211b6cbd4fe2c48dbd419f272b778f11eabda0c5c7888be4c5eb65ea595cf1317a1aa4b162a112d78bfc2b8c1d28c16aaf5ea172bd2269117b4173a570d)
(b 177
(k 0x1070d57ac3471865c1cf641d6250dda3b44bdeab12f4cb122d586cb44360e5284dcbd965c442bd452941818e796c1c97c4d62ad20e32e6232c85bb4de39cbd182cb898c718e6f32c31dda739ed4a1035ebbc59c35aabb1ce3c44892f4e92f7ac4d6258c60c4d7a162c12e45eb9dab170f5788f58992f858858386abd61ac5)
(b 197
(k 0x18e44d63070b17ac345e8c752a16356b1cbe260f6529656a85cd9562f5868e70b0af5db0742c5e8bd18eb17a8bd83c34eb2d14232d4a295aa2caf514b528f596c1cb2c4d62ad05eb065a2632f26321262bd7a8a5296086bd52e5b4317b31839592cb21232162f5166e7c38bdb1cbe262f6169f1824e885286a10b325cbe0e1232f858730d24b143991eab91430786b1478941b188518e4868ef15c9212f235636244ddb0626bd1bb3f943b68f15cac43f8bdb29de3065ec57a842ac44f96589af5ce09f25d0e5717)
(k 0x18b31631ee2b918a2e69285a2e2f4bca84b18985b6df0d8dbd492897a6626e71c662dfe1cc62dbe1b2b2923663e4962e39cb28adb9cbe276318a31566434a5d1d1612d3e2f477bd45ec1c858c586cac41d4aa29499091fa5ad63d4bdd961a2f58f8b3991320ed940c5ec3476b1d0e4b486e3477bd44b57b071fe4be264bc77c35ea594a5cbc50c360e572861ed8e4bc83d4489c854bc5d1d3649490d352d25a2c63f031db0b18e97c4ec731)))))
(b 102
(k 0x31d6a295ce3e496af5def50f577bfc5753d77c1c5d8ed0edceb156a2b476b1c9ecbc62c354a18b4f21aed96c2c978f95e919779077f8c530eb1be4a78cb9eab497e4c4b8a7a5d8ad929e56496be5dac7859791def924a57455d8dde175aeb10f94d89ebbe5ecb143488ab50c3784f562ce3e242ef3398b3032f0f9bcd0cd5b6496bd16615d7ba1b5450d665164a27f794bc7cb6409b1e9ec58bc745e8c54bdda2ec60ab4c70b3eb8b1488cb568a562bbe0e42c3154aef15a2ad6a2b6da3067af53c460a16789df2d868ef2c4b6b1451c62b1e9e86bc51b8bc9c6c96d286d37a91d6b96b24b437882ad7a58de2890ae12e7a4f5561a6915888562acdde162d95246bcf5fe0759aacc60891c48ab5aa824f5a6f526a3fd6aa0bc45d98f5e8a5628b3d2d5695bbe1b3b)
(b 172
(k 0x1251de2c55b2f50c3fe56c718a56c81e2e5e12c818e756cbc95b1ec6206ed93aec3d8ed638b33124af6ec7bd8c725621cf627d9f97dec59cfce63b476c0c76a262c44fbb6072fb1c7c5060e1db0b63876c1e5e3e6862c43d91f63a86ed81cb489927a1cec595f25445f27a04df25e57b3f8b9fe41c4865e486862863e96a76065bccfc4f6c6910f612a55bc8916aac4a0a862ebd77917179125c2d8cf648496d8e9ef917af10e6d50798b8bd3bd3ab1668bd0ad5ea446a83e93fa1c5c5dc1d7ac122e2b65e40cee0fb035eac5ae2541ddb2d7206a51f2494bcc0d62ad25a2872d44d822ec9094f29f4396c1df232ca7be49799c53f0a7b24a4fd8251c9fd95f3438baf5ce40c818532866731cb1b6702bb0bd16b0b989211659fc0e872d1f2206a16399f17b07a18db9ecd9b1c7cb3947a1cedda9b)
(k 0x46c718b9ab5491ae5449adb4b5e055aa4cf5de182a126b2f7a8c718e315a6ef8c859d049e8d72d6efb9aee064bcbd2830396c1c5a903698c10ab56b4ca4b9e5f1329e639318193917abb778696292f40c62bbddb0b1da2f313698856b8ed282f114da4b5e722ec5ad8a34e929ebbcbac0c62c2d2d8392d35c5ec4c96c2dce2846ad643b65ee742c9896d9aa7aa4bbc20eed50d05eb0d))))))),
(b 101
(b 187
(b 105
(k 0x17c731a6db9ac1d92141e7c6b92121ed39c8df35e2e2e64a930665652640f169596c258973984b418972d8f30b511a5ca535d5cad897498974196b0a5a1a5cd6494b76722eb5925c585fa19b75ae572f)
(k 0x2f743121c9d6c7e8eb1d6a1ba8fda885b1762d88c929cdff57242364b2e2c5dd6c93177438ed9c6c873d58519ac428baf0db35181b3997cadb94de40c5d98fab921d5d0cb5cac399ab35e2d2e474aaa4a3ac92b4e53a311d42d0c34d472b0d3257a341d8c495ae28e7a435d70f27225ce61bd06a1cf8830a16ca4a3362c436535b2524957743b38a31cc1ae861cd1e470964949eb5e56839788525466a8c7eb4c45e1a3ae4a331d646d1e4bc7eb4e1e46ea38b24a34d8a3f5be43dae4bc5dc95d65ecacb648475a4492ad48bc746bcbc929aebd1da23afb25f0f6ba4acd08e3f5464944e91ce626a8f2d88dc0d254bb4d275f05fcf8bb346731989523c439423f51e3310f8b2d9571fe331a75b3946094329aec92903ad9cc92875c97465b4b8a32ce970e625f46bb25e05e5b1256989f464b1398ed6d079b))
(b 127
(k 0x25c43dbd5f1be1af1db3885d6ebf390de63c63e37879ac344d469c2ee72518e42c8bebed618357b98c526a35dfa33ac585ce4252b57598258cd0bf50b2e44ba3da6217636bc945a92512ec529ad37e88f04b1625b479bdd64e4869359c9bdbec7afcac46c8d11ab1759131431d6f935236df1befd35e722731d818c53c434d2ed78bd1cdd91dc588bb7d262c43d90f538df47b04588e6c50d76d9d636c3586347c4d2569850de58e27488a3d8a5654647b99af2c72b13e3d91139dcc4985f39e2c6f9492573d495a62958212c731be93628959ec95a25ae471ae62cc126ac5478d73d8214996ebf2f)
(b 147
(k 0x1350bd888bd698d36bce4b5c94b38b5699ae28cabbadb292ccc4b87eb4ebe1a71f242f31fb2945ed634c8eaf4fd1a6d788d0c85b072b0735e9632570b11b030f6eb05493a7d3db5c8e4ac88d9c444f614abbd78819ef37630c6dddad062f42582b3d87b39b5d7f2f)
(b 207
(k 0x57d2f0b4b49891356e7281c748ec5c8b8ff06e2b0d3c773f113d85f499774327229487b6469c961634c60d74c3b5d251a76b9a93963c4d716495275f17e4e4965d93d097392de6e3a57c69dcce99ecb9b654388c7c0593545d1d2d96fc1822e3acf637cfd7ed647d5734f5f50c6fc5e232b1b614adb23e504f6eb399111e2305d67311a2ed126dd4217d1e499251b6ed4345ecf4e3dcce647af8db1b6932aa498bd959ec3989925850b6ce3bac2feecf60beb549e1c7983db05d61eca097c4e9cdb7732d8878965b05616f6e259ec275ae36d4a735f8f3122304f6316e6eb12b7995d2aa4d3da946290f489416d94a5f0563144ab04b64b09f0d8dbb99cd072f)
(k 0x5cc2f6735b126477a65170643ed635c6bbcc5e6263cf02a2bac6d9136b9495346294d69d75d70fb9cbcb992e1632f4191f22f5f12f430db41cbe224e47ecd487917b7cacb7ccc478eb1d70fafcbcb640ca088eaf47eb7e735f2d6282bfc3d5c486d61a72585a2261cc3dbcc38fd4bd5e3b332625361e3c5e66146bd8425987b3bb63a30487a344691c4096c4fa1a8324b7375cbce78b30e504c096f964d4bdc776640f1e2838bcd90b2af41b596b30e5b10b489bb5193912f9b0b75f8eece6625cb28de59d2e1317a1d6c1cfa8e8655ccf8eb489412d8a151d7e562bf392bf1f317331fa4bd0e222e77b5ac768976b9825b0ff60a8e8e87)))))
(b 111
(b 104
(k 0x9ace466bc44bce60828f42bb421dda98ae48e881a445ac450b0a3bbca5da3168f0e76b093c5d04c5ccc8dd3dbefd12606e7b478cd0b6b10b6a14380b6373db168f29e930e62848e45cb6876fb249c9334488760887529335fc144960a28c82a4c3c89d2d87337a1cb253c488a360a1e5a2943386f1925b2f86f39e2c0b7258fc1451843126a35cc8e51cb62a449d1dee37d3d1eeb)
(b 134
(k 0x12f06d608e597a9492911548b924a52ad63af112623b8b0bb8ed350352c2c5892285977948949398ea15724742584ba1ddc4750a18d7614a25d8b5f95b944b8c5acd3d6afd)
(b 98
(k 0x4cc52b9489ad4909670bf4f0b6879688789b244292f11b4772885026a154a5f12511ea59ab946cc15fa415512a2918184723a16e9e4960a18dca8f1ee9364b4c21d1a5dc47d3c95897c951ee5116678a54ea1d8a06389a3c33a4c5095f1992d2570f678b68764bc48795f2866f3dd1e4d41bcee4965a4bc3dddd4f87a2c7ba4ca992123b25a185b9596b9796b376a311747316c3cbc49cae9e8f2f820d172f1ee5acb5dcc3195cc185bb99ee5e95a3c8693526b73959bdca47c22cc624b1f2ddcc3bd7c92a4c9290314b25a892b96a1e83828a314614a8b28ebe47147899038f8c16296c215fa3066a6f1222574d4ea0d0eeb)
(k 0x1128f2222fe5e2d4b98eb7c1c65e225e64451b2ef0f548bf50b244956acd23a4bc49d1dca4ac95a961621e4cdcab57e94d10f95ad44e91b23b43529295abf5e625c11ab5a2c3c1cd1a23c49a5e9e2ef2b4bc4bc99d3d1b4d0df0d8791b2eb2b2573982a94498955d88910daf91c29f335abdc834794d53cde51c8bcad2ee52ea870da1b46a1b54225dfe09736d1449a761eb9286aea9e7284b2ec43a845dd46662571110f2987bf5be2a4799cc24e5e16b4f8ea944993a13a5f4bae4379722250f5a8755492b4eb944b90f4ea1de225d5521b250de4bd4abb12624d2e10b1f06f95b9492c144d68f4f47a5ab512eb921a49526129928851e4baa5d6c5))))
(b 121
(k 0x10f0deb927a2e5fa991f644d6a39cd37e92f1760be7b978fb699f49d89f9789769c3cff6b8c39bc6bae437b05d63eccf64ac434c978a969b242c5a697b5c50b7d7e37cd7066a19bc635d89d1dab512e2a5a6c916248572d74fb14cf943758d38284b2aa37c759bdf67b9984b1725cc5cd0cbe414f6e703dccdceeb92847ebe5ccde7d28647466b91558e8af96e3f05768d192c5cd0c25c959e0439da3d430de5728eaf892c14de7b5d93b1faed0a32eefba1899bae766f0fa12cb1965f6475ce071259f5dacf4f8912ea47c8ed0dda6f276a18ae244a3259fc2595725a3991d48c7e0a54498b9c8eb7d2535df6649ed7ebd)
(b 106
(b 104
(k 0x8741447bac4bc963ac6f9ec4388d4792c8f5f0736f88b9f5b621dd65b11e29e8f0b13ea1dd621db6f71ce45ca7c4ca7c75b6654478ac958f68693392b9c737594126664ebf1d30f03829bc08773c7496cf0817d91f20a5291c40a3ebe295ee50475c742954623c1f3b23a7334e57d1e57d470537aec21d464bce612c43bac3dbecb612c99c14de4ac95cecbb88f2d8eb51a1deea7)
(k 0xdeeb0c61f46718c909bdae50dd69d25ea510d2364be267d2864be2735759174bc75c3dae16c90bdd92a70e64edae29d6a1ec959dd3d52afc9089aceca1a1c4e8f22272f419ec476866f75a8c34d4629cc64845ab6c4e8a352b4e0643c24577054bd2114ed33fdae23c90a9d9225c395ee7b24a5b10e20a6320a8144cfa8326244cde1bc43d0e6a39c1ee866f4e9054c43ec4c37a954392a8c14b257d8c650c51a070537aedd6b11be35da612c4396b95c954313b39c35d64342db25426792f21a4ad43759bd761bed314a53cc72f5fb148f8a71b62754a7797a42ed))
(b 156
(k 0x3dc49a5a36d3e36c76a9546cd14a2450a4c9e2cf0d35289313b338cc9720a126eb4ba9d92193210ed3ea142d452b4cfaa367ac48b899216a5768f10b72f1f6eb5891d14ac914a2c48ea94f6d76daec968a796c8e236c97b8de334a1b243ad266bbdc3b8739d9bd3e47c52d7c39bdc6b9bd7650c8f88f23a948297535a5acd518ed0a62448ebb4965d892bf50549a14295fa1f7432a30576a8d9ebd0c95e9052434327b3b6d9050f7352524a64a34e3b43058856d77d8d76dcbc10afd699e2768995891726b1f6ddd4fa22469b3c97b248e92f4754adba888e8a376b6e5abf)
(k 0x26dd43f6ea23b752f8c8ca44fd454a7d2c4788499f56a08ed0dce7d5ebb485813f7552c7482bb57acd09d08352b3dfa144b91264d6861ccf64d4544fae752bf47e9752f812ea26f52c157ad312650d3e668b129e53d2ea7628cd12f2bb15761a69f29e89177255e8b14945f832cf43fd9313588a762b5c5c9626d89f226b113f5914358c859236d5909f6b8a1a7cbd8af11cadf11e6f87ba09139289110afb6baf5322265e69e828fb92af5471712f478c55a92518afd5e8c95c8eb256215a61cd7b3545c7e93224d0b3b37894bacb10fd94ad4cd4192f5dc95a1c16e5f4f4ed4e4ecdb14ab91becd518732be5b1ae831359d9bd7617ac90f195cd45e85caf5da64ca45a8d71630f25b3b14f4f648b51266772cbc4ade24adae2f5da1e2b914f1270f78b246bb965e990a569876bf56a3b4a1b9d351e2b95ea8d9f0d))))))⟩,
⟨(b 157
(b 176
(k 0x7b11f23a776b875698afc757b3d0c527b3b16b1f6b8c57aa5b210bb8e85dc75622ec55ac58aeb186136b1242c30b6ab8f90b19abd23aeb5d8b534c7ac858ad90fd738cd9082957ad5858bd0d5259647a9d423d7a2e54afd698bb242bd25a2e43bac576d575a8c629538f91d2ed2d2961630c60bb43ab4ca6a3ac57a8b917ad917647d56c10ce4a50a60b15d6f91f23cc5abd58a2d452ea5a623e1358b8529458aec2ee3f511fa4d63ef523f0f216535632d758d516269a34bf25d92c7)
(b 146
(k 0x1650b658d56bd29ef51575e8b30c158cf5d6bb17a31f4614ae798857d7aeb1ea55d7a75a7cb455c48a3dda2f44e8c75ee469ec514e5544d84baf97f4f5e85b6189d28e1fec3550a1b7cf556df0aacb5d62fdbf0f0f630cb661cde1a67b5f8d35587b282ed0ab69a96163649eb045186761b9c608a35eb4c52855d163ac57a88717e132c73daf49a8c10ca7bc2ac22fe7aab0ce5fc5ff1ea643c52c2cb2cb5228eb0dbe3d4a987bb28c12e6bda0cb4a998ba0cd46295f638b11627b5f95755c75d71f2ae53d8a53e5a474968915eb9c96b15ea23b3d26ab913adb18e31d3a25b4f9a8c77aac455e825945d96596e16aa4741eebe91a7af48e8b19a95594b15d721)
(k 0x13d27af54a4a78c5ab93d6fc749095f8e8ab0ab5eac5d62aa475ea2edaf5f9ec7c9898f0975ad3d8a43e522f45d8bd317922f4c57abae4234c2b8ab5e95761b7c9a96b26a59a89357a95f87bae3e2c490bcc90bac5463adf0ca62eaa1877ae469e47652554a7bd6323d642c5a6b1c6f91f23e85ad45db5dda2c298a44608c19892d1bc96921afcc6c237e731d1823066226498de46f92148d56c31910e5197e61442cf556146870f7a72e6286be5b1466f166bf15725aaec22b75f23abf1869eaae731f5e85d89eb5cdf1d27a059af6c33d6b8ab0b6475227b25b4930a1bd773d75c7d6217a872fc909732b896bb18e858a190b0ca68df13436ad6c25861e35c5abd6425541c7b096f234f8e8b116b618faad8ad9)))
(b 160
(b 146
(k 0xe521ec513e31d7213e43e3eb769851add9a47c4f93776c7444db6e5628cd61a9426d3ed49370a325ae45da6dda1dab99891313785227736d8d908e1ecb6bb31e475ce215b69161af458ee65598a47c5dc3c5ea6d3d8e8ab23ac57288916b3d85da268b1f156296c673c745492f5291f8ec3d86df)
(k 0x18b1fa295a6bd17aed27a908555b644e7b6323a3b63e5ce2643e921b67bb14295d14aed1cf555242ac36dcec713c493d17713a68df5146f95b6a53e16adb6185db6e7a5bc6bcc459cdcd7a8f677ec74aaca458db6d49853d8b5618b535ceb7ec867227c528d35cb5cb5cc4c584db357630d8b1d1a62d58ae517213f1f6989f16ac362bac2cd8a28dce5ac259cc43ecc274b763395a6fd92adcb995561a7a33b1d0b58fc3dda44cfd1ea7eb147e99a2b6c54856aeda69311eac31faeb14ad3226bd1ea484c3c75fac59c8b91fac518af311f5b887b55fad3096a1e9b5abb64ac71723ae2611acd1770f23e5aae5da27c6fcc4c95e8ab23a156d776ae4f33258a1427b172eb142c9272df29a2064a263255c9575ebb41f444c3dda475ea6fb1586d9))
(b 162
(b 146
(k 0x478ce53d231d11f8eb044ecc58eb4c5c458d964a47c9693d7a89992b044dd365e3144c9739db049da5e2c65a2c53b1318a968bfe96771b9a93d30c3aaac4eb6c63eca496e24962623ec17a83caecb8cee6ab110a0975bb04cec58ebac548c313adb1223d47aa4722c51622c365468a32ec4ba6d0acd8ebc46183eb0460b0c89b16ca4f5ea58c5588961c4e8a51e9a4b5ee33469bd44391b12e8d60d9469a745959af11a65643e8bb46d9582ab12e5958514f4fc8b144488d6094a3653ac38e91b29ec530c6293b152c311b26b174a572b618b7325eab89d8c61d366adf)
(b 181
(k 0x5f95c3ba6c26ceeab25a1d5922ed1f75846557136fb0c5287789825b5e3edb11e12d4e15c2bced760b67f14edf618c3187d71be494ef3b55b1460a8c5f826cf27b58850d9c6f89923ec9b996c47dd75f1bebf619134ec9b0df75b0d56096bb16a275bec30b9a784b0d710adf259fe76ab62b64788ed4c8771ee8f26c4d85f2be9bde98c4d8f12f9ed625cc2292c528f547e258a5cc2dd7c3bb361be7723a2c62a3e3dafd8631489d8c37cb63db0c37cee9b55b1c5d8bb478f63c462bac23d76d7399464ec92aed1f28c396368f24a37d867b09db34c5788a3176629cc7b7591b6f8cebe3d4b1bac31716d7136df1b636de2305d62edae62a7634ef129b1339dbf7313b668a3758bb6b8736293d6fd7cb627c6b9cc3d8e6c30df3dd8cadced7e23c628c50fb948f91f60a6ccdced56b7)
(b 176
(k 0x9911d5abb4808f35ab3496b244a68a8992d64d9c2c6269484b5a929529fa1931f5b462962b51931323e525fa7b8a39da9722d319229425d76b16091f2ecc5bdd8e4a45bc74629471631d639df5e1ec5dadd1a18ac729af714a17767548f7b8ca47e8bb3dd62214b5add8b35b68d5226b1276d31325d93b5bb0546eb23e3de9a35c54ec71f3de3a5ccafeed6b9a85b8776adbc61d7c6c9a3bfd9e773d)
(k 0x464326264b5d6f318a37ece2c425b158e3c4b1758c34ee7b1d1da69955758f1276b14667a1befd2abad4747694f62a5a1873718b4f8ee0ca78c9aa87ab163a53e33591bf3d63d346f8b11af1b6992944c8e93b9ac6ca37586bc767a4748f8f13d4dfb3a7aa126a26aa56f8316df1d6b9137ab4c3aa02504df8e95594bad6e47c2adbf672033d2365b58ad3236789355885abd586eb6c91b23ac544c62bf48e92962bc48d9fa3d5e24a48dcd58653cc68fda2ca51b62b7c8e8628a358c75297a8f5aa84cc6e6a14a4d563297ebad8f39))))
(b 164
(b 181
(k 0xb318a69d6e317161b38b27e9961d14618c15999b5b875b0c1cd823f5dd8c538c762d3c5da9e36459e2ecf3b18e6d837f164b5e831acd8a6ed6e2c75723e19dcf2d16ac509b60b7d8636462e046f857c58c7728b361d145d8bb7387b0aebb0abcff361dd76c3608bd0f6b130d8e1aec130c3dbac6fb956f630c13f8eb14ec36f8aed558b4f11e32453b149630767176f9619c75bceee65b23a3148eaec9f398c71824b1827b14ab727ec636c5eb7c25b149fa783c94a7316c60aee7613a4fbac6cb1452b7d3b61afc9d86c91f2cb05363046987727adf608c1628c15dd8c39d8213ebd6cd3c3b90a15db2305773b758c11b2c5798d92f45e9b2e713ac503da95f2df16a0ee75759350fb1d25b3b6f93b5db058634c23dbe5bb146291d6f96b9d88f5db05caab)
(b 187
(k 0xb3c74644b0c85678eb044d447b997e30c584de3fbad56d9336306e65cc9fb4f223644b5d76130c69dcece28e43253864b8d91864b5d7652366da8c8db94d3b98b73466aab79b1cfa3877b78d9b393fabaae3af9)
(b 172
(k 0x18b19c3af12334c4ac58e6ed4f4f5834314e4f95b1b76727b638f9216bcb19eb576288f17b5117aa16f9fb391b23d58e4f722316434d17a4795713f4f30ca18df47b970e70c2de1ec617765315eaf91fa58e3e187bbab91f18ad7176bd1623ad8a1ecabcf57743609612e357151abeec69e44305873d1579f97721315b255d711d6d3928f558c928df9ca9b6f1bf4f18a3164237e7b576389755c73c7c4bb145593a182ebb297adf2c658ede15763abaedf39b11b558a1d9cb1be58a4854d2cf430c575c945e8ab6f8b162be6ca156df2868713621d578b14318b8575d8eae7ed1c4d8ab628bd6f850b7cfd162285be285fa12edf3d58b4d638cd09bd8ecabb0ab7598772986c505e96f0e0fa18536c1558ab61b7df383)
(k 0xeb25ac73b62c716d918a2ec75b15822d4bb058c94d28db158f470f36994718a3156af36384ecb5d70131e6ee3e5ad1b1e6b1a9f436087ec7c58ab72d638d3307451a6f331e8f96196badb213eeb0f38fdae4a314968c4cb54647cb0cb6ca58e82eb11fb1a9edb18a4e963788990c32d6fb95f335))))
(k 0xbd2ce2bf29a1a9a0c994d0cd3315ea2b2c596b1c21cc17994f6d830e4ac136d6a6f91d25aeb06fd1458cd5d7612322dc30587557591f7893b3648e8bb75b05af2f0cd788b76bc963701))))),
⟨(b 179
(k 0x5747f917a88c9d268b6b28b5333e60c59e7e923fdbe8bd2c5e66224a49616c5c09798bd8cbc9ea3c48bbbea23bc77de4988b5bcb965a4b4aed2485872d265b7922e5e5be90898bbe5b3d13d988e5968c992d46c61cc13d968318a36ef237d825e4aecc5963ce4a5b0ee32477de5823ae4a36d664ba5d7ccb8b3b58b751553c989cbcc62d16f636ca0abe5153dd7adc5e616c528aa522f25b1cdc576724a68a515ca324a298992b1498b7f0252c77cf62e4153132c648f977de477c94529051c7457c96e39cba8c764d8e6341262516f269c69e6255b1b965b6f)
(b 207
(b 187
(k 0xb327b6b07f89b94a4d04a89317fb06283139e9792064f6274107eb3156e54972f371923bd820b39ee7eba4c6d62d4a4bbc5cd964a262df20492ae5cb5f16d75ba650472983a0f1ea22dce9cc5fe1be2759b411aaef1034eb967a2cc898cd7cd0489b96b78f1de3bc5e712c1ae8f52f289a09399292d2ba6de8204d3177e0c528448ce824b5df8f998bd192324ce43ad464a4433993410bd6c8c9bcbbd662061be83438c93fa7462aadcb67)
(b 124
(k 0x6725b9b25f5b2176b20e2d6ad268b7106674ed049899b0d6b54394b4f949113a2c2c858f9b2cc666206f916bc7cc4a2c4e82890ee3d4b59312fab5062a483ab50e1ea955b83bb253e17a8927c4c70e2eed67755b0473847458ef3994b1d7074187b1123ac8e8b0f6516d68333933504558c9b389162cc4a4d1439d16eb3b85f1128b2628328a6b4fa9441898ea477a960e7393128a5b55860aadd613c4f97c1791c2acfa225d68308e244731068b2cb1d3acb15a2dce62dc5ba7c1c6caa90c520e16a58386518e7b0b56398f35a1c2d863cc454c0d0e224ce831fe53cd69f4e8c50e69f5c8470c156a1c2da7c3a9658192d27303cd933b59dd56e5)
(b 166
(k 0xdb19a55c4c928db89af4a09e624b2d25b1373b24928e5608a5a75b62445ed0592f119266d2225b4fb2945a0bd44e8f6172d95992d72996ef)
(b 180
(b 195
(k 0x5049894fe594d15365c28cd3124c682a9b3aba5e45eb6cc3baee2c10fe182676c8a0cc5c6182f12f30b6d9412823c6daf511a9d64acc649223256a18ec9a0a5ea52826dc3ac97afc18ad08b778c92da7c3bd1667c38efcbb36cb)
(k 0x77ad4b6b243bdb26494b5d0b6d952fa88bcd967ac12ca5145ae55f263c77e1e62192dbbcb2cd78599cc4384c6d9929fc39491dfafc79513662fb3ccc60949a691320ecd8594918a9d27ab977949648becf497d46cee51de738e52f45eb9caeac2b3ce6b267471dcb6d2e3795844e8dbbcd9e825849cd9e9a36c6497985899baddea095475b9e9220c5984f41b2c11d16192c12d8b33d848c845cbacf933f6730a1ee422e5d6525f3c7178c92582dc1cc0d971e39c1ea44d5419fc4ce262acd9f1c5e44c56be4b2b171e41a1c59873ccd924844ebe5ca9fa7e6c42e5ea08c577883b94a6d3c9992fa794d729576608366a76062d4accbcef1b7415e8c91eb131d62d459a75b6f90f972b16ca5042f5b650592c12944eb2dcf5b))
(k 0x534a6c4c658cb778cd72cf47792fa690b172efb5cc4778ef908c98989d81d043175177c944e91325f4d9095152e4a42c7ad36623bc56e9b132a32536642d134512585ce4758c9a694516aa5858ff28aeb77cc71ec52625159640c5ac2db641c98b9d9232c7c96b98b0475bc46a8b92f73165bbc6cb8c83b24b78c183b6c3adb6306623ae4ae7568f92f43eb0498b9c8188985b6c19d363bb25760c975c847a8c9a7c4c5c9837a8a9305d6276273105cbadcb2562d944e941569212ca9d788d914ac5242e77a8b114ae709a4ce6239e4ab57591305d1429189a4a9d1d6282a18996d2678918b6550642f541d92324648dbcda44838a59ed4c6dd9422592275b6b519a285b62cac575992e58582e45e56a5572b14668cb5c95b2cd8b21332cd8c5a5c9432566558cd4e865ad573311c65758a64c1ddf49)))))
(b 95
(k 0x4ddc460bbc14a7f20b8c5e8a5a255a2b4569fd4ae72763050652c17f1c4b16a4496b60a0c44847598f5a7cecfe38c5e9deb31eac14fb6443b1c4e8775a8a71b2873027f1dd8252c77b8d4a0feb5598b8bc42cdf2870ff4182ddc5667f132273672f76f4197b999ddcac526620ae728375282e3282f54494b0833bb8c9993bbd8cba9e972d2d6f56084f1227325a8309e6b1ea4ee523bcb5b59dd4a1f49992d419dc5bd069f72b7c738ef15aeb2f6dfa992d1cf130a1cdeee9e37c6fdc450906e7b58d9dbc528e76f92c3992d278f93fa0c6f8df98a7e96cb)
(b 235
(b 130
(k 0x3ac89b7c81925a5dd4759272773389897d2616a115a49e264e6162f64ae32421bef9a48d514b0b9e844c86264ee4af529e5655b24b4fb7925298aed9ef62ce29ca25b0bf251f2cb2ce24a4f6ce4b28a969620b6f4ec569134f8f953d3e672d)
(k 0x2d45692196bac66a42f126edf14a4167a285652e5e22cb29758db8192d5e84b70edb1e78b2c29b8dbb3d649ec9e1638c9dbae4a3142d566285e2db12d65bac52d967fb7d3b3913d6d94f217277792727ae33fdbe20c7fb7c56642a7b15d62b459e0471b7e06929275bc7597993d6c52dbe52e16296f25746fd958b4f96c1c9398e2e45496ae31e2c127620e5aeb276c56c89ea34c0b04a4939798a19db14599122b5b2eb6a93324e59452c2e67492ca0c544cce93212da56e9a2cb212275918b79a785894b48d3e932d1497892d89d05921f36516f1b29f071222d94b46cf4a79ec489374696a14f2729f4b41a9485a25bef5))
(b 67
(b 130
(k 0x64cb429542295ea912d62451252e4a2964b10613edf9985bb7c53b26965b60997651be5ac6fdbd0662cc918f9dc4c4c5f2df9992507f6abd450c0c225f2dfa5d045064e658ad6d8a512da7ccd932f)
(k 0x856dbc496bac20b7c608c5648cf216e313344aa2c948848b1464acc4b676b581333b2dbc592c1b2896be43faf42cdaac51254197b60b3c29542c91062d68360b7dde20c60b5452d9ee317a4b6266789978b247889dcb5f222662dfa0bd4ad92d33e53f16316d6b331f0e5449bad7651fedf2832db78df083b29bf6b0df41d6e4e4dc4c58b5129327131afcb6f626aef0c127b4f56d94718a5648c975d24719b653d92325d72d19653cb620cc1778a7a0e82dfa5c1c6292d6da06504b2b15ea32c4a6b63959ec515a2249dd2d3adb7897a32c2a58ae575841b042dd825b27659e9741106c595b25375216e3bdb95bf39))
(b 249
(b 25
(k 0x5055b0f52835b33accb594ba78e7b790b0a16da74ad92f1bf27b58dfa5c1c608ada083dcbd4ae72f6506d62cca0daecef5338ef6bc9cdbc2d9cf4f65a0c528ad8c5b5bd42d8c948b9e6637cad927b58e5b7c1c6f88d52b9c56dbe356d6f5419dc9087aa866e3bc9d96c9bb94a8cbef62cc7aa0cc59ae9e2945999c7720eb641c7c8f5508e76496e969f)
(k 0x1ac2fa6c59a1c5d8df5a9dc6f83375a2c6f931b2a662ca5069a19c6fa05078bb38b320659e16811e24edd66f833d9e5a9dbd921216565d620dbe8111632cb62836f41a7697390f627c62b258230452b1424a66c914f448c960d9522294a7843d358b8f2962ccb5a9713492ce092e329fbb1937bc4cb4b3cec56ad6a796660d956a1f2d9122c510e3dccc9d841b3e7ac1106107671074b338833ba9475877a5c95de4cc5be9e596cf8b0bd77979719976f93164d2c4188b20cce22cef6ba0bd4b293718a4f6a327b598b1bf31b78831bf8b1965450f6ba7867196598c52fa2c770b6870c598965a7a7c8296b93891a7a0e9707))
(k 0xac6b1dc394c092de2355d67f1be1acee3c4fe40cbd2d30b1d7254086b0d67f0c5788cb6fa0cbc9ed3b39141c58ffad993a78249030fadfbaa0cadace4e0ef279689692c77292215be14adf96a0c5994f1bf312da7e970711242c5687d6f92f52dd442e72e335f2d41864a242b5b24914b6096d3e2274922f750ada5cb4fee7))))))),
(b 161
(b 123
(k 0x934d45cdbe37ed637cbc899b2dcc2af9f6332737ac963356ab5d93733d932f1761935113d4b5537b978eb2be3e6b7451a73919e34f63579ac6c315fe21f652c6d308fb2b265e34c328bbb899eff9ac94aa89ecbdbe4bc89bfc1bd633d6b89f06f96cdccf649fb1716a8184b552f92d5e24d49a9355b9a65652255c38be49badd52c50ab5491b9ab045489aa0d82c37593d25a55c6097b8bcb4fb55176314fb4514257f4a5153255e6f3517624d6e698ff61bf5be23ca8a659329)
(b 95
(b 207
(k 0x20c11906bb1f25e4a8cbe2e25f65938bb0ee2d44645cbed5d06ff92b144958ad524a4bc4649c5cc9566d312f898871fc92925e19dd8ac3)
(b 186
(k 0xd70b7979d72749489925798c9cbe2f790eb629356992f6bd4426aa1628aaa6ac57589ab15be13547badfb291297984d5fb2934dd6ff)
(b 221
(k 0x554bc917978df5cc5cb3c29b4e534523634e524bc3c58329b8d449e877d64b9cbc77c6e8a2b373556a231474eab9b1c645ddecf96dec5c83ad07711bec31d6d51fad3949550eec31d6d50a6d31bf1718a14daf1b0a65550725eb8530b640c07df3ab1d8b94d9fc698f9b8a7d9f57)
(k 0x5cc0ad745764b2f1de2e5d7292923fc81ca6ba37cb9ca68a4bc81c6ea39327a37e262ef4522eef1a6fd94862bbc81da6377b24a678cf0dfccb16f72d2ba6f8c57596d818cf7888f15ad37e8b3b15179693512d62bbcd78d894b146b82ce658aff05347b4e4b572a25a852b4e062cc25d6ed32ca4b66ac57592d2cac56f8d3544a8cf5af2727a1fe5a0ec2389722e245dfc911a4c93929252ef7c983978a92f28512297758eb11eef7f94cc9856c9cb38ebbd8ad7ff14ee49c94bac94bbdf21297cbbc79b92ebab92722e5488f5dca5be831524a5f2b36291b236eb2a32f0aec064aff6b8a112de4b14215de4d572eb236315d6d76a8b31feab8ad252ef7cb148b9e2b91137cb04d76786fca4ff49c62897b56b731e4c62850c6c477b08f5490f037aba3d8a43d72530b93e7261f27f93acda755))))
(b 102
(k 0x5725e8f326b724ea30c33f8a31aab3146b7e98d5122b3478b3b18b30a668eff570c577d8c675f17623d6e51824e367faecc9b546ad8ebe6f0c37f85bca6ae1666722f7b18a3f9397b0de25a535ba4c29a8c6ba6ca28677f83f93acee22ec64adc92b0c8bacec73706b6f86b2989114adf6999224c29b24d75d86b92975b1447b2566970d59e85ab152527b1749c5889362cb5de25e5ee5a933e5e2cf)
(k 0x1651be37cdb550cf1bec594bf42ee5ed718f75c946b85310637e52bb326252eb309297cacd8a3144d63658e4ab7698d72af296a8b9d447ff24a8a3494be464bc42cc37a4ebe3bee6255062ccafa4c9f78aec628245de835d91b3932958d66d532625eb308562a4c9486494eaeb196ebe37ce494cde253934badeaa8f0c56fa6a3fc3789b498d711ac95995515bdbcdd8763163adce65e504bcb4c61ac69cbfc6bcf64a66c5ddcc89b3c768df6289b8ed6e33d87550de18a83499735993761d8e4e9d))))
(b 153
(b 164
(k 0xb996d58c947c8935799a2cd825d9924d55618ab32b79b23b5f5cc6e8dd6991d62aaf268f1a64d469b742b63acf3356233586a319e4d4af9019b8cd67ae6b130e4b6b22e18223d931758847c5c60b758a18235d8b1755d0c61856b263a325ea28dba2ec5d98c6293947accb19639cb0c4793eddb98c318a37d868503bb0ec6182db47aec61b26be10ad325ac913ec530d9e2c4e323ac518211f1758b5c7cab22b2c18bb4d572f)
(k 0xe31464bd8aeb25ed73241932560ca418ab19294630c6192f62badf31d27a2cc46b05a62142e5022e692173257c8c1a19fad310210b2508156cf572ef2e264e3acd0950ab46d364a1726f9e86f8eb5cb694f8e8b924c5c9be4ac95892f0eea3162e31f20fecf5cb342a5f2df1eac9618c12aabb23ac33f41be3ac911e3063ad76d9453245892f5b50afd28a55497aaebaef137a1859d0d56478ef64cb4678b91375da26ae5551e554a7aacabcde5f1d11d469354f8b92968f578b91736b1df2f61b7d8b17))
(b 181
(b 166
(k 0x3d43f71646f475518255458aedae3f5a647422ed4a7d54a1857aabc4a7857aabf58aab1ea53c55d0de2192f11dec5aa8b123ac57eb3c55462cb557370c3236efaa8f1928aae8e5a2dc44ae4aa8817e8b36bce46b92d64b76e655458cb4968bb2dde2dd2c658c6ed5f431d9b8c32c47cb1440ce449562b918add678fd057aa88f568c560bc4628c5112c13e8f15688f7eb7cc991b1293fc191d23a7db4937a78996183bb159eef15d6291d44e3611ec57e8bb23aef1828f58b5d5779172172cf779252af55305e21e3552e59255427de37312d62d3c4e6aac31931b1864e58afd6fca4479636e9571636fae4dd9b96314f93182dd2361dd82d717b5bb4d562e45cb0ce38d7d08efc9aad9f3d)
(b 162
(k 0x13d24a49513b2b0492a7b1d0f97a98a1b5565c56ed318a2758618b135bb7c7a8d7125bcf1cf24951e30d9a514b1cf5270cdbcc950b6b0d7678d724ad338ec5478c5968d766aa48d89d2e62aec765899132273d6b869c4dfa33deb5916e2ddba2adbe37c24c7455893b18df8e846a3dbab7628df66858d275f126ab6b88324ac518af1236df23a58e4a3ae264767ad7156f560aec8e9131baeb588b311edd62877619c611ab311eaf85d9bc742c73749ae56ec9)
(k 0x125186f919aed1aebb1656db24698d3186df23a34d5685be8b7297552aa6bb76b23749c8b76ed7c618b76baad762dc4cb75931b3065c46db069a3ac9fb6cb2b163a2ac52be458eb657d6f716993d29b3f2e32d4e5be3d46fce4c6945b18a2b4e73790f3a2cf49093d28a4e6b7716986e95551de5e62e345186adce5be85b5869adcd09a116e37d8661b1a746182356a85d08c33bb74595be3e5a662aac57d3b393d6b231466d0430ec67ab049fc74bca72df1b61badb5a84eb6cf507720dd6dd608dd113396fdccc99411829137490c76c73711e75d862ddae0fac162aad7616e5ccb67bcfc283799f93733c35d62b3182c3b1a746688f6d96e1dd831d15a2b4c2305e2f51656d8570eec360b759313)))
(b 162
(k 0x1172b215f25272c327aab6089ac4c9abd469aadf237c6771dac929554c862bac69bd5f22adc7570c14e8cd3d5622d460bd5aa1bef733d863543bb7c58b4d56a31396d8db315e2156c5758c30ab7ccd5be27ab91ee1752e1772555d946f6b992b7)
(b 164
(k 0xbb0eb31acc58b3c58e4a9323a75b0cb986bbde7240c30dbe2aac37bbe53a2e71729464b54c37a869ac4b7b1437ceec355dac45c29b05562b4ddc9457956c138c7bbe56226c2c456b3156cfb986d8b155b067b431265289d6d8cd182f56a99b5549bc74f56183bb7cd355a8c4486f6088d6299b167376985993949b14358d759b4cc3408911f28d1f228e72b11af3d13931dcc4e5b6c34e8d70ad29b4cb99958db1556b7)
(k 0xbb38c62bbcaa8a3252b75586dd8450d9aed28e2ad461a6971a6811a6ab5bc6e3b030b3628c5296b1499216194d2df251ea3d6e654587550f9aaaaed646c49b1467b54928bb318976aac47a92567929a58679bb0c2391b3b8d7538b11eb1b15aaeae354778d37aac44df363d59ec316234dbeab5188d8c3b7cdc2b63a4a5de811924b69626e93238d74b96337ae446d8a0c640d271b6baad6e2e462aac2e5ae778c9146d32cecf7aac496903408d7558f97adce8717))))))⟩⟩⟩⟩,
⟨⟨⟨(b 134
(b 172
(k 0x15942af48f828f0ebd1754b52e1bd464bbb8b722c48a4c96a722fa5ec6b91516e95112f2d151519394b92eee0de67a149ca5ec6a51ee33d0a488b9668a5608cf0b233522970c1968cf6e81652f2d66a157a12e2450b2d3c4bbbd4fd126d95aa6c2c50a1628533491b0458ad4ce46433d2610ab34bbbd8a2c432bbc42885ac9359cad5fae518a3dc4bb15de7e92d5aabc5e84daf59a25d820dea50de9b589572a261eae598f8851367109b2f86f4799949ac5fa4b446adc4da945bd641650a41d4ac10b797d1e2bc3dadc999bd3626d26b17b96f16e1678725ddc11ebd10ab7ac86f58d8c3a92616d93588f51628f5ba6d22c9)
(k 0x25c96d8c56bc46ec645cabc2b65a596c6c92da56483bbc7ac66922e452bd433ad448ac61628d10a4051a9899d72ef16349955162b93d522c9968afa4c4694b49cb45cce4a48b19093526a25d932d12f2116f23b6bd55a12d6ecd49493511a97969599cbbcb6c658ae527a2a49aad6723bc64d04778b958de4549415a979123076487ab24a0cd563492ee779512d68339968b91337ad24a98c85ba4463cae22cdeb930ea30aba0ec90d6295ea7f8ff96ae52e365464b19e57e5aac8b14785b838a91ba855e87ab656a33c649c4d95ca6c62abc6e9395a837a94aba4c28a648f2af0764b9652fd))
(b 152
(b 127
(k 0x10d42c9117476b24b67219c8ea1c6f509c911f392b31d41e521bdbac511ecd88ed7c376328e8775e4bc34eb28122e914e4a1b0847c64286b31d429390855092948b147ab265ab710e5bd9e20b2d192cfe39710ebc4cd45ad0517192312c542c771e32496a4c41cdd968d32decf8ea1c16e5a8fab92919f1d16e3750e4d42222d5a4e467c7526c514113b3596bacceb1)
(b 183
(k 0x14b11dac95919d5c378b3a5a3c2e496dd12e4b71e163812ab29648ddac8ad23a25efe1bdbabd1be5fd92b7192b1d9a6c4b9838e937474bf8b12e2744a5bec5aaa721ec5678f9d61e3aaf2b2336d5bf92925b8f10f6f2537fa588f23a56652f51ab2d38ebe5fc14c48506cf89969792f21637dc4d9c69d663b63)
(k 0x1636fce4a58df1feb9cf867bb8a35796f82ca49b95110eff94c64245926a8872bd8a22f3923aa15e8c48df77ce49c89358cd52f26f192b29cc74798b164cb54b5d18a12c25c1462abc87a58c9192b71e6bd1876ab152e2c462a5c0aef362842b1562876788fb3c9b92fb305b6485ca1d9e59d2f6312e4b697050976aabeba2bc8295e11d0f4b0338b75cd2c6ae1e5297b5acc32652253ad122dd04ba844762e917ab249c96113a7b4d8449bca143b7c4e89d9cb8d7a25c25d9266c69b750f9f0ff69abd8b0d38e8c996d8d6e16aa91293cd424a522c92528eb4daa2a31f2af1d17258dba15b2d8ea0ec939213a7b96bac5289d9cb8d6341)))
(b 98
(b 172
(k 0x5bc9a8f119b231df3520ec9968b0bbe2e3148f18a2b59287ab8dd31e851672315778b651705b47856bc4f619978cb478d5d0e63cdec96089b23e62cd457cbf1765e1c1d67a2f4598ef9896f356c1789d417dea305de4ddd667968bd25aef2a2c98b8c90be3c5929b32c43acc48cc978b955a2745088759bbc60bd58a325ef7926e3acea182eb19a32dd667969611932d55d2210aeb7ba2e2bcb7bbcb1bd58b5d1a64a5e24b456dd47b92d56cd5d6585170b32c37578ab4912c6f764d04c78f50d3509377aab6ae192eb17a3bd93310856089b6c86f2ca37ab592f19688f1d6872bc43c158a214afb25ef33)
(b 144
(k 0x48ccc2950e47c64a1c6592d99a6eda19210ec1c3cb6ee3243d8c94d8dc3059287b1bac5687bc8626526522533d1eec9968c98b98af30c9598c98ba5232523246a5c7eba48ed65252999c1410a676998f64aae246f316e3bcdec911e33d0e324de9110a4d5d62cd8267968f1193131a7214d529568b6c8c4a8914296d64d24b6bc62ee5)
(k 0xdd283491ba2b5ca718c9282dd79c4cae860c142ce0a36663634e9291675d0cb828b708562a4cbf9bdcb2d05c51ae596cf5722636b5760eef19e2b592171778c59acb43396362c5c59b25723242758ae56ebc46498a4d5ee9789ab063e3748fc1cb194183966a23dc4ece41bc33a4dcab92523959307087bb899d843cb053621dcadd968c90dec104ed8d82234009bdca670de63d92326ae911459ca0e26b87b1c7c5a91a2146e9366ac509b6e837b06c6f74790710e21c439d78e07983c171e2665f3c4cf2d11e43b14b1c7d66eb)))
(b 188
(k 0x4b662ef15af512e3d55a25cb520ac1969058fbac918ad11aa911eb5728a5d14bf82b7c60897829e62a48eb05ca13b2d7587587560cb4ad5cbc47795e1ef338e87ba95e64b4d316ae32d64a5522173655e9691b7dcab723a4750e3c6ee47d5e55c5acb45ac7dd63365febf5782b546f9170c1abbbc77b344d536df8e8911bac10aba5d9625b29cfa6c55d0e2a454e1e5b770a99c897565222a49760d8dd610acd33e476ee336c7171132c71d66bdde655c948c12af3377cb48ec5c506af1f0931228f658a160b7e0abd)
(b 161
(k 0xcd0a578b249484eaf582eb1a6525ea2f5291295ecb5d6912263ad723cc5ebadea83ab4798a2c4d7a1e6cb78c5c988c95c8bd75849ae491b2ccd8dda2a62b1addca2f449b2e0adf2323cd722a45992e4b1825992e877592913a305237a8f58cde60a374556c69a8b73569d13ab9a2b7c0ba91a29299a95aeb2be4d5724ddba4852d4ebc460c65cac5)
(b 206
(b 110
(k 0xb91723d48eae4598754bbac976311a09134ccc4bb05d64cc2b6ee5995de68724652c59ae4599a6f223a9710e12d1f5f99c148e9052ce57368cdd7d5d4b82bc75821728e95d66af15a4b5de47449e0d354ea321272d12eb92724652ab31774babc498cd5ca745c92d9c9878eab4ae554b1ae4dd19aa2c751ae5)
(k 0x1ea4ce3ac94c4648ad75c1cc3857182eb12ee5898ef15aeb15adf83b2c4b5ca37c56b9447522525eac9898ef0c9b1b7e62b715a5c91d22e7b608f51ca1427b4db0447b341d582b9658a10b966a356e4cbc49685977917305be1659a19659bbc6fcc572136df0e3590b977b34910875087709a7b1be6f4d84db7e62c1648810979cae4236b22ce3a96a444d8b305b64a6c7ba5caec1758cd2ca9134291bdc97a3b17798a116b91b7cb7897ab8b30eac1bc89757e66a0cb4325829ac5c8e923aead6a0c7e0abd))
(k 0x2b46f8f564adc6f8cd648eb6a9af659d47aa643ae263248e9a46e8f564d2447cc56ea50a55084cca46fa85922831d6689d12d52bd452c7582f1157828cd25ac18e9631212ef2d60bacb792dbb875de6c71d1220cc7ab3d8305aa9650dd25cb44765af798af4759051e298a27634e92d202eb6e92d1e2e57a8df1225758b5913335b3499933d78f196b063a8d))))))),
(b 110
(b 127
(b 103
(k 0x1331239b2af2f11c398a516cee4bd1f5f0b333244a4ccf3716b4984b10b999b891afa5c6e8974988f4c94d50848a4d4a6f)
(k 0x2cc6f92a52a445692f59b3c48a749994d2d85511ee649519a5887678de8515e2bd0a2dce65cc8e4e44395723a145b867599cc19d0a1cc3e899b895126b92e6b5378fd0c22e4cf5721cb7acd9f6b1de1cd1a528a56788686f77adc49849bbc62b3166a54286e9029323c4b4e3498a5a4d1e5998496875d08e3bc9498ca156a1dc5aa1c8f042ccddeb74e8a5272612155f591661272715b19429292e43786fafa968f5a8934e89796d5e2b4b521c43acd9f352c256e9a8694b17ba6e842ceb7599b93723af919f4da789cb7cb5294466e34d2b7354a6ee18450ab49b95e15d6b59126679c735a98df06259dc429966e32975baf90f2f3632b6598fdafccc7c9376fc9c5b8b7358ad2d4b1a952629d5ed697))
(b 103
(k 0x572be3aed66f0a56e92e5992cd1b0643ca38f3abe8c8ee0c2659733c5837b3ec6731262d450bbd2e284de2cc59c74e63b4a1529d625acb43d232713377a5e37d9aaf)
(b 211
(k 0x464578c36f8cf52cc42d6429cbf4668a4ace4af32ae1aeea496c67a89113990b4d66eb1c62959e152df15629552579b6a6152a50af54b7e5e37c9cca519489252738d2b21228fc6a24a2913791d65155ea7ca46a6db192756a2441bd8c3e66a871be4e5d6112b31566f529cc516eaaf69c3c295f2ce8cda299e272df272cf1a629edfe1a6e4e59e6bb1879ce4a2bbc9cb4d424e42739952b4d66272df24ad38789511948b7c57ad5c727)
(b 199
(k 0x93b4c5297c83a4487baca7b0c6fabcbca663ce4a3ae1e465da851fa1a70f13969c9d4a0c2ef5c8cd1be5357a5c4659e49d222953a1daa51da4642fca54ab514a9d3085ca24a5429291e65f21e913acc35489110efd0ef8ea4ea524ea7ae52e53ccd21ee357d6443dc64e44bcea4ec3f1a53e0e27233e1ea525eaf6990f21f7724b4f30caf94cd47f83ce4baf438b921e3ce4a87bb8973369324a83326cfa7896c964e12edf1c3a7a0d5f47)
(b 115
(k 0xb912f39897bf431e0e9e6f04e3f4be294dfe0ec60bf8393a9e9314a214962b96341acc8e8cbd342584e9e1cc77a44215deb90ea1cd5629f191eb792afa329b8358c96a5bb8730e4e4c97771074f49e8e9710a55cab90fc9d3eb247436a14a6a5c2adfa3b57a5296b5921e3f56b35bb885262a516b0f166f321ed1d3e8e87)
(k 0x133094bad6a4bd5f352e632c57ccebf5929615fa3afa5c418917592d57d1c4a49cb4d2253c8eae694df4b9cd6ee53c43ef77321f6321ea92c735979252af0f23a2df8155f165eeee5854d93a9fa329e5ce4f33a393926a43e72d326a4d6e77724a3bcb634ee655e674723b2fe59cc6f8e3166910b58793c48a16b23ac87a44afa39252f31925f0f28f2725e2974dbe8cb10f6fa46b249420ef693e0493dcc05d5e8fa31a647493d36fa32ca7a7291ac91d29a91a3ccce79b1e60569352949093868c311e3e456a530d647ca1f355a8932aca796c24e9e3f4b759488cd2c30f1d66196d0a23ca7a4c34e1e618ad522944bd969d19a32c8553eb262d4fa3a44a48f350a1ed3398cd1fa910df77ae49384b29f27099baa529a4b64e5c8d38794d7e927799cd2f83))))))
(b 104
(k 0x334b5afaed25ec919a12ecdabab4938cd79892e0592bb24e24acd5c8b524aa924586335932d19a16367c754a38d8658cb1bb452ccee364c7c9488586a4a495924b4389295c8aca9498acd220dd42cf778c920440a4f392af5971bf4b1848c9c5b9274b8befa32451b0cb64ccc9a242b6c696a94e21f33316393a9454cbe9cec6973250edf)
(b 134
(k 0x15e8512d72ab4578cf8f897568714348cd3522a510a4a87e9bc8d05db95267ea15de47c379bafd06f38aed4a25acd56ae4244ac9defd54b8c5792f9487e976a3a449e94921e4b19f275291f619172607ecf179969fa14acf16d3caf8436a7bf3092e43e6a536d66f25237f4d969fa8fa14ff4390f14aa6bf4c6a7a436f253df32d14abb47d665bc43d0b3d1fb2919a3f5038b23a5261eb73e64ab512e2d52643c5a9bd3207387cbd4a5e492ca4abc3dfa29494944cd56979176495262b54acd43e5a5ac59945ae867a96fa4a63b2f8f92d15dc4c85194a4474b658c52a66fa33d672f1fa4de5ae32424871a4860e4b5498cd3522c9)
(b 113
(k 0x8d2949688d59bf4928ad40949879e64a5222049d272bb24572eb15a12541a96928f82ad22b328439c3dfad325a4945692d92bcd4acd0918790f6183989141a949924e7e916fa0ad29b944cb0cb61fad375b7c37d8613a48aa5fae3)
(b 107
(k 0x911125c8fd72bac9c8ad1065ac8a2bc39a0efaa548844ad53221c9cafd724cc9ca5a7a9fea51fe892624f45fbf672112717cc3d52df07516e957e87b0e30f6f93113944be56ae324a29ef96f8f911979a0d4acd0ee1677b24a7ecdc3e5544cadd312d94f2957ec9)
(b 101
(b 127
(k 0x1be6132423dcc526c6536ae971be24d6a0a569bf4df4be4416b0f6f8b5122a56989975ce46490f6fa145d91d7ebcc64a5a3244954ad37e8b9122a50e61cdfaa1265be285766f)
(k 0x3f66b411596fc3c43dbe97324d390f378fd7993348925a0a3a52c7ed5c3fe823e61e4d64b63192abe8eee43d2516f2c925abe8cafcce8e324929577edcc47d9b639791f127bbb7c58df24bdfb0f2be56c94496c733e59cc3cd9a245a61ed9237ca5a0c4f61f57192948fd8792528f4193dcc7e8acbf7162ce4f3339e6c7e9630e66f1faf323affa091d1d6df242fdae8f92defd2fe5b11f39d8c47df32799e0c9382c70f52b4cc9a48eb12752ab41cd1298a46ae0def90de3e54b0f28243e73316f993263572af631c7278f857c3c52bbc1bc7fa054b2553469b74939930bf2f87b7c2d435a95a6c90e66990f6f90f64b8dfb6b0eb0e6a5262af6f839a6592bb))
(k 0x910af0b2a58fc3c56ae457b8c2461e25cb62841be3aa504d698895ac3d0edf)))))))⟩,
⟨(b 186
(b 101
(b 120
(k 0x4ecaf8afb4c9fb94b28bac25a73b8d93b909093ac69cee3f3512647e6227dca1bb2b2db3f2c71f9aa271116a5955e909e23967a7588d91b52bec62bac84cf5a72324646e662ce86314768d362db6ca18b6328658e8e6b84856cccbac8cbdcdcc5d1c48da75b1726ed62316c2768b99ed8e3e236d31122ada76d13a43d5e69ae6762772113b558d75128631666305219da3c13e9b759659ec3eaf1d)
(k 0x15ad519731048bec8a2ceda166a5167232eb3b8db4c84963ab8a31733b55e36db18218ac16ebb4ac8ad17b0917b3b8ea6a4244f855cee37351358daf4a3aae2c6761ee42ad698d317b5717b2173c4c9693b18a4ed626098f1573b69c6c9d8a50daa169c7e6a63d6517b2d3145c84da4411c5ee6ec6615feadabccc5e95fc985ee6e662b465af44d562dbb1c7c50cadc4d624d4618ad6ab6cabb16c22ae373b8e8bab4c58896b2c36d96b11a6c5b08d523eb19ec742b71f9ac6e46eb2262ea9d5b4acd5e3a3ac9a84eae63ac56e861cd45abadaa2e4c1091a6dd6b16593b1964dd869d186ad096b0eeab2a132321251c91d6c58d0e3a8fcd5b6f1))
(b 120
(k 0x98c8448e7f1b20a5ed5488862db459b6caa87b88bae3e41c59b6caa8db82bae424146edd4b688f75cfe3631475c6e1f351018fbc447dd6484acc7e0a2d73191cf49d91151e371313d13eaf788aba3d7a2ad8a42459af48d90558b15bb1d)
(b 132
(k 0xa111355ab49194654446c47c7cea4d11b3a9b44fa742863aad5588da3cb29b42865a9d11d6291189ab5ca17a9f26255e26ad23e55f2e4915a4d49aaf65a4463f5511d968bd8fa8536cb2264f4ad589130e610a5355cd58ad326628c0973fc9c8c4e92d569ed664b49aaab330f7236187b0bdc2d9489837ab66b3f13a4d49d88d5536db17a1d459a7489b0ca1889a6d3adb23a41622bd9689ab0c43ccc4d6222f5669b11b5eaae3e2ac1ce6644d1b2372155cd58add)
(k 0x15715b1f19632c3ab55426ecc4448f62c46aabc259433dacc96b0cea26c96acc8fb0dbadb1ba374b27f83de4c99a8c9ed0d66d31435392d559364b4baa5a9b06e48d8627d36a112d4dacd9e11edd0b29b12d3cacdb6ed14a4e93b5e85292521569350759a91d588abc74f64b586bd2222768f8eab5b64d484c85cf1313d8f9090d5aac14ba8b2a3e7a15e679b6757f94727b7550c755a2ac8e89f3b9fecf24648c9ec7542cb36d3a23edb0d53a8c5509337fc766a1466ac14bc87bb19851433d30daa1aaa165c757af1))))
(b 168
(k 0x10b1d2a3051665cd4a11e26ee6af29e2becab36d99634c4157b5755ab45e84dd5cb2addae33c7f966c976a7c4759a1f6dd3c43fcaaaf53614f1d59b25da2cc4da34789ecff0fe20aa7234f641546475364d5babd6dcb42146babe3a41469bec6d8fb95857e063a4b9191d36c6d8d73263aaf1aefb2d9ba4ad9e15e63728e5048995ae5727ced55b14a586dbc4ab578dd1b6a327eab6989f136a311d13f056baacdd5e9fedf)
(b 164
(k 0x564abe3cb1cec4b96120f41648275b6eb808df1622c51e2c4cb4e9416ebac1eee23adbadb9acb42dc6fc1c6bd1ea253cb296564d1e5a36c69bece79fc8c3d8b727b3b4d99e53d6f4f4c7b142c399ba94f64cee4242484855abf328f0f6425464f536a109ea6dbf631a6b3998cf05b5ba6c2df36ab14f1ba376eab175875b2e7a7d27a67d9635d56445ba8f14653cacbad5613ecb1973d4da86ae2bc9ea145586da6c5ea8d2f8f2ca16ec6426622dcb0d5677475645e9475bc8ea31d)
(b 172
(b 180
(k 0x32c6f8b36488d18adf11a27d66c9baabcaa87b20e4b649462cd9e6e95628ca7a6c9598158bc42c4b69d5662cdbadb147678b36d81638132acd92edba94f2f2c9374df162f10c9598970ca9b67956edb3af429e97599234d5da1ec46acc589672f33b4d85ec1c42ac49581bbc9d566ed64c841d5922f2c916564cc57a4ac5bac458833af566c9788a115aab162b3156dd6295526a1ed3ab326c30ab19ab75b6eb)
(b 198
(k 0x143751422bc98a851a53eca34eaadf1e22b6ea36eaaeb1a65dc4fe3d2e4adce37e8e8289b1373b15e334cdcadcf091a6c50d3558ab6eb7eea2c4aad3c4d8b14a8faedb2af4789575e8ab4f93d27c5ebc4598e517ab324b144fac70237c55b156e315bad7)
(k 0x4ec158339da6c2ac15a6d7acf0f660cc18afcca3c2f51ea118b63559091d763212b385eb7e7a8f0b63c42daf5bea14d8db29edf15f65518d31a6d729e53eda19e0b8f1b634d7a4f8af1a76d62d9567330cf648e56b858592b3c78d70b7648b16ba6c50b7441dcecf2bea384864acc679ae3b4bcd85937517a584b098c95b3d936f19e4d5ae3b411ac476b3c76a6d93639dc8433e36cb69b5b88713e7b07b5ea6d9e2f44d955758acb75589b1beb71471bb3d75ac42dd56c510aed19626d9e33d4637476b3c42b5d56bd3e86333e2146baf448bad6e9b15a6587597a496baac5399f55936dd136a3479090f6e533c33d7a39ef6a790aab17aa316e61466cf57a15acb7889f76a6d4357)))
(k 0x21455b7d3d1b655965728a119ebd3fd932d27e16372cd6564ec27a9f4db7e5232c65b94dd13a2ce56988cb5c9b6284af72bc44e967838b7728bd0bd83b6d66678db6eb246589d162c95995536d3613ecb7284d8db3dacdbaeb96c442774d888b9253077685ac2472cf5ae4f49a8b14c9555e895cb5b662c45d721))))),
(b 191
(k 0x4e529166166f924a7b5f86fbe44ff06d7558bd1626bb06bf1d1756f9f235cf98e9fb19196598ef5594630430556df2be60d571f0ab1f2e562cb63b0517ea382dd7f6625c2f5965bc195f12e58d7e5b9d8c91964716e973ae2f47e5bf8617ad72b2c91ae2f51ed3b98d3242c912d9daf6be5b0f9b99ed662f49f1edba2c425d66bd1bedd16e4757acd29e25dfa1edbedb102574bcc757a0dabd6fb2d4660c4742dacc59de4a5d3d7a2c4b3163411634f7eb4c8e91d7e95d778c1d3dbec50d3628996fb2cbb93d17b632973f51f9615548b1458cf49a9779e89f8ae3abdc18c1b4cabcf676d7558c515d42bbc34d8adf0d362b5c2c5922bcaeacd8a20a34f06c555ebc8c85bbf5a632e7a37df3733ae33f3f49f0632c4bb146b96ca3bbd2dcb17)
(b 95
(b 101
(k 0x11d43c7184a5dee5628e56995911d92aedaf0b2ae65885698a8b15ae6ccd1a4d76396e7170b1b5e3a8c8fd23ad7878e31f23955a7eb4c2b4e6d729a53456565cac585862bbca59cad33464744eb4c8eaf6f28c857dce7ad78bddc3148cbbca6b8e161c6ef0fda08fd4288572b4c34ddecb292195fa10b1d5e9510d39fd745d885a8adf1d8db5e2f8323a7e842bbcc890a2f63a77b4c8eab246da612f1d5e9579eb5e2f3b)
(b 91
(k 0x10b183173070f14d6f83bac5d6dd17e588df3275d276a515ec15e9cad30fd162ef69850ab42064a61c2dc642d176f8b98b192c15d6cb)
(b 71
(k 0xc121f9b14ebb17a47461d642daf472bad82dd0eb8f91d0de66e3f175eb5c1de779e86fd561647c92b05d6cb1515e8cbb98c1bb95747c60be766204abbe48ec7c8b917aa8bd8f8bd7cdcf363e5051fa1af175e8bf7cdcce632dcad3)
(b 81
(k 0x23af916249425e3b175eb5c2d5ba4ec097a7c1cfc8eb161ded7c1d1c9dd5d2e245660b79b0918be0e9e45d63066ea2c1c5e7f7f10be19c32977f8bd3c90a325ccbaa977f8bd1c838d73374b8b92985d5dcac512ed99571de0d24b8bd3c8cdcf3666cebd5c5e90fe1d3d63167739d91d2f31b42ce313ba393f59be46ae8ed193f59891a7c5f061bf1d276fd232c12c431616f972b4cbf9cba7865123731debb22ee5a397f08f5714cd98ec45eae3148bd5dca1bf57b996ca390babaef3642c5e6365563e85bbc3aa16245ae6fc5f06cb)
(k 0xe533adf0d39fab46b8c592b0460d0f6fbe40ea32e7f837e869bf61e17b8385b8c2f3598b8f9879171f27312ee50ee32ca6b5d779b0d75d8f987cef4643c8b90feb96c8b8d371b26cb1a646462c5c7cc3f66e51ba4a4e638cc134c8bb5dca07385b14d34b9933f8ad22e38e177365ddc3b951c98f9728f987cec5757)))))
(b 127
(k 0xc11f2bb0de37d2ecb2964ecd5acc09b2c46c50c2ddebbaf8972bfb752e8e0973f6bc77e6c25996465391def95dd7c598f92d8dea3dcf4e8f21641492c2dc62e43ae3659858c6d970518b197788e91b77a32c51766dc2df37f0e3858eb609a62e7054e485b8c8586f75c9596a31463e47cc3c4a6a633419e6e9327df2295b70b5d9072323164a25dc70b65d5c94a3a4d45db5cc987a3212eb914adb10a0e65353aef33685ac94b1c75f2b3834b866f06ef5db1442885be892e6d76d713956b4c4ea4ac985adc325261becd325b655424e7b9b6594727615e5712d1e2bca77f33757628fd2a23e469b249eb5f373f58c9e93d127a3cdd5d6e5fdaf378a31663e5765b1f2b11552db2c378a3cfda747847a7eaec52164f5ae5bcc937adee624c5318a65a3cd9d5c2b596a310a10ad356842ddd926cdae5195749ade9717)
(b 103
(b 166
(k 0x2dd0518b472eeab95717a6049783a3a5c6294e42d9632c1623c1fadd770b79edbc6f93d6bd5f465fc518cb2febd2dd1c7cd5cbb8d71af7f6ee7e5353dabe8c3167e4fcce36cbfcecbfcfd1e17acd5188f17a530d7bcced6f834be6cbb9772837f346a3b78f96bec618b593e6aebf0c5db8916586293d38bbf4e4f477de477be49eeec5246ecf6f37f3d93d13d8ede6ae4746b93d8e93da09c54d5b8abd748eb5c859556f8ef9691b8ecfc6d8cb6f91d6bd342f52e1e6bd322df659571e6b76bcf47c9624b5b741d18930decb17a4b51e32756536c77f19260891a099625c4baf5aeb7c1d7c19a659e8cb0858fb5d22324b318a9e88d1bd7acb27ad7778cb21647e7a36df27b2737f1aeb7a0832d9aef19632dfadb1820debd65b7d4773)
(k 0x8fbac878d718a35ec75f85adc51a3a66e421ae2dc4ba7b57ba8ad75c760e2dcbaabe1e8c8a9b2ca32ae5bd06506e6b785c94858bd758eb24e87c2db64642dd6b0b668bd2831f23b0b216618a2a3d8b0f6fbe4a0963928896f862acc7525ab727a496e73f13f92ca59624ab76b85b090a5f377f056cb57a6f91d6b91f649ecd39638f89fcb73623fa7b98c56f89fb15ae25b7f47457d971f18a4b6f2cdc85928f1212a31f768d1cb43ae377365a8e0a2cc65ade32ef))
(k 0x366b323b070b63f5670f2e62cf664f4e71723a3e61e1f30f8597d17e2f5965e4a0be55727b7f618bfd996c35db6d982f59757499ce2f5f1962cc7cc1d1f2d8cb23eb339c1461893478dd10b8790f7cb0eae1bec308f85b2d4632c64b0c66a8c9cb04192af618fd8d856b2c87a4ac385b8c65896b2e16ef19a33493b6cdf5f885b6c2f9573766a1663adf61be4f753)))))⟩⟩,
⟨⟨(b 83
(k 0x9b76c748ec1439eda3f65614aff5cc344e8f11e6d78b8649733b141359cc2e4d68711373a6e1a9914a3c59a45c3cd9aff6b8a523b51017caf438e9f5a653c8f9558ea1aa523a296c6d710a25c82a1436839429ad24a94fa42e5b2573ab40debb768852ae9b28443c9450a5dfa4944d8b122c75076491d0ce9779929151949445f82ad6532710e61cd124a55a910b50e69995a854a2444bb3419d3619d124352e1cd3952bfc588857690d24e674bcb452932a15cbbc73892b9dfa3bc4b0958ee3a5f5c90d7992524a76ae486bcc328ef5c896c95cea59d892bbe4e2943b94725ae50e2447392f1723a0fdbab9e572582a8c7f8a8bcc49ddf4111d668c9285df4f4b8cd23a28672f3059629fe50bbd4a2e47ecb64a4748ed3c2b91d399643260e1934f26c738e8c91434d91da788d732d21612e458ea85dac7)
(b 179
(k 0x571e66f09616c2e7f1de3045cbbc962ee295822e5de4ba191d45c47496c10b91ff2525bbcce1ccaf9572bceca0c9e1a08c19aef3995c9291da894f243477f92d8e9719203fa95ce7d16cab8a5979cd5a4143fce6f311247542c96088918aa11fe2554228512c93f41cd2a224b21fd42a57785b1ae3bd427386a7c9692d2662e285de16e1a3bc264d6672ae3bce70d4b87792c7791c39cb4608a539a858e87143928e717573c960a3bd223bc73d45e617ccb15a639bc3c582205de0fd26b9e4a4b03f6eabf929ad4a12f2524b2d0ef9292529eed969bd724b4a8b3439e4ab92850ea3)
(b 191
(b 102
(k 0xd712f4dbbc3b8edb38975fb644889eb649625d7e29ecd2ef2923a8724a3b52525a8f0e7d1462c5de4a427b558bd3d2e4954a3644bafc15d0a9b1b247477dfcdea3769972d14626c58a1ddea1)
(b 130
(k 0x2b45697623b613589529e4a5faad25a5c3263aa88c12b65a2b49294f5692cfa2ed429f25a5084b21a6b4ba1c89894c955a164379f41972d3fa7c32cfa1f592ed6088586a6c9692d14b752b4bfa6e4a25421eba09aa5136752c6ea5d412d4b7f66ea27d13632e5f2d0ed929ae3a0fb1d89942a3)
(k 0x51c8460a6c6c8b160dd43e9ac5685b4f82cb0537630668594dca5da325632d136658cd28ef343a84488cd5452d0ad429f53e33e9f0be53c96ad31d2e244668971de8510ac776964488cd429ac7d4d8d91414bbbc6cbb542570aac4de647dde7e8d724a5293d798977ebbe7235c6989b60cf44d89728cd2334af4f0fa1653650ac42854afd8ea044950a6b8259adde096ed25aa30ed8ec9d4a50525146a534c508a348850c7536ed35dfa182ed7d83f63b410cda88c71834196bb593071761bc37815360972bbb478a1c40e3e8994f0ee5186f4dbb4aad063a59a88c1043de58259182ef969051365721cbfa8cd625d429d)))
(b 47
(k 0x2c9344acb46cafc92881ab87ebbca7b9e5e4b58e9b1138b92f92a723260e9f03b3588db05021f72504be5aa592bf492c4dce49492cb572a30e79da0652e4a39c4bd1c26e3a15ae792a060569b77ceeae24aef30414d5ae7136bf1de4a42cb063a49496b05ce9f978e727a135feb948c58d73472fc44aa21ccfa9f6c8ff25a88a5c87638c11dacd276a3a0425f0376c1c9293b7fae4609b253e2e4bcbccee4ae751e8c2c8fd0b86f299250ae6b23a7d3398e53d0e4944762f5718246e2e7799c93b1caf91d9db652e15c52d44225b27d182ff0d339ce46c852ab6a269b9d3f8b)
(k 0x5dc4fdec262c94fd8c5dbec6b8d732c02b06c69b1634d8c54fd3c77aaa1fa8544dce18a9f05655ca77f0da1deaf2f176142734bb640ed2ea38e90d364bf21a1bdde9b0dea35ccec44d368394f12ed98ec8c17e5e31c6394cbb1da9b2b93b1b331112c54f89b12ed91daa325ac743d1c3387d107778d4b93786f6587ebfc298535693b6c94b6395c86b2d2e23a911361cf5739a841ce3aff0e67d4f8a1136c1172d90b6284aec7438571b2731de475b26b142c71923eaec21b234b8531730d12ec7378e765a6c8682b9ad2e27476a858e870abc744d9f48ea848ebfe7623a891129b1367d97a7c678b1966c8bf1de891932535c7e8ce3f61a639bc2b5e2cb4d89d142199cc158839658e49e1a9b438331df45226f31b3053ed3e1e75513a21c8e24ae71f6ed968c1508154773))))),
(b 179
(k 0x772921974d968df9c92db198133f2d0be970b20a31702262ef263393fc7c8af71c15be1cadf475192823e64241c165b6f23242e925347fa04b76f8eb216551be8962cdc828872c6a5d247790b719f2df312b7cb44960e37df3c71790b28adf189b1cb5074f1028e9251f252d8ae52a31db786fb966e3148ebe69f172c27c8aebbca0bad1d8396b2d77b1974b82a2f1f)
(b 158
(b 197
(k 0x30606df24e9ba938b1de3bca6b7ca6d24f7c5a947b8dfb58b18c1bab7e064b69a92cc430491535be42dc71319a3355a2b5ee4888317a2255a4b53a4b54abf1828724e1aea22b65aaf6fbe49285bdc6df1d72557859b950ec5)
(b 177
(k 0x42cb595b96b7c52c6b1832d6fc0c8e941668cb2c77b2ea4f6836b0af728bd2eb61a0964a08c1adcb5bef9166232c5167b17288737cc5b58a51824f15a7b1bebda09daef26a37cb637dca37d2237ddee3)
(k 0x1cc43eecc594d6f99ca49976f9256293db997396d4c989972e77b5589ce5f363945973a37def31272151c7cc5be4f420d6f317be5c898f79e93d0a99ebaf2e17b4113d6fb96e79b24a596d637cf763e9a3dc718f96fd466a31f319c840ec2dfa0e2ec63bd8f5944f5ca18fa6cc4cbcf6c61ddc65adeadf01fc3941cbcb4cb88372bde9654c6fd047b89d6fbbc7b8f619d660cd0e19c6fbbd06e50b76fbac7b87cd365b1daddbc7c93155b2636f310ef4e66387ad925125cbdacbcd4c81a3b351df491be1dec7b2e6339b1892db437df216edf31ecb77cc45adc61dddf05a5c7c4e5be2caef0c529672dfb1862bbc6f8c572d8dd6206ef49492d4c575de4e69b6f139338f7b7903b1d6c9c86fce70e57503b1dacae860b7e7281dee62574a09bf031ff4d4963b37)))
(b 172
(k 0x54cb1845ec73db7ebc3d462c96723fc6fc5e7b6722e61dfe63c8cd9c8de749ede5612268bd655db79032c317b1aa737192628f56f8f52c7372a33d8b94d4143050f1716f7cc0e5a7bd3c788b16499a0431329b3119b6529e53c98d8e163e6278f628c7d3cb09032df1335d8c30f05988b79ae27513d49bbfdbe37ca2be453ea23e6c7037b94522741141bc96372cdcb798f9b8afa2d3e2e514a8e1d3319a4c5253b6068bd8e3f8b27a6bede5e437d8f99aa620b791bf8b3bea237e733122f3daf979263390df98d354122f3db3802a0c4f5f27311740ea219305a0d9cb09519c881e1e8a45e7b632c7538f8c537ca6bbd391bf032723c683179bdec5e92da691f2c32d7c8afcc67237dfe334c513adf0f5629bf4d89860bbcc38cbb1c7ca788d2c2bd77850b2ddb2d09d7c8c196b7e075b)
(b 144
(k 0x3cc4958b1b0e5528c976875d249ccb4bab7e6237e7a314e318b4d0c530ce66e29ac510e6f5bef9a78295beef8fc2c1bf0b7c8f9122c51de4e616a5a48df9e872edc99e1ca5d3c62c86624c42d54a305bef916b3914b3b8f64f582ef8f96f92c1450692305f20914cb2498b169a282b592c4c0af48d15666091b2368114f60be464c4dcb17)
(k 0x10b2172545c5a87cd144724e6b2072d6f85291393b7c8f8a557ad5c6ab19632dde1dccb0bf15acb488f960b7e2637e2e2bc71b7e1612d77b2c65a9a2c4b2bc4a2b35f2244a2d64448917286b938a0a268a96be43c9222b59b036fc4c335de06aad19aef7cc2ca29416f993174e859b94122cb77c5d73630ee1de9d658cb6f8df8d9212d71f25b033c48fb8c3a83cacb518fb7e0a46d3d40c5eb7c72bc62e2b4968a562bbc5cbac62b8ca88a5afa6e2ace52a2a5988ff9eb7e1739)))))⟩,
⟨(b 146
(k 0xd310a295a6bd26a528c1176585838b1834fa694f9eb5c4388528e2aed6878588116960e2e9ad11af3109f878c15289baa54f16653d522a582b929e53d52a568c74a698a3161626eb31672f1674d0c109aa98e881a6c3c5392d5c93d5346ccdd670b4a5a2e5)
(b 116
(b 127
(k 0x9bd34c992cabdcc5669b5b0abaa85f1675542cf42af1e2943c895aa9556288f52accaaa9c52aae9ad314e9b88127a29eaac1166c5a6c2cb894d7a925968b987b1c92854a3ef242c31b1e411634d0e29295d4a4958a103590ab42b048ec2eab2f)
(k 0x52b4eaefd047b36160fa7325eb35c92f31d456489905f528e6b0ba4b3c947085acde16acd345354a1532ba9541534bf2f878d32b74d28213ad3a69cdfb8b25e41d4a4a4a38c5ac90f4d0ba564b8d354b2f878d314969b074d29b597e91d166146b163d342d54b2f64d3c4e8ae4f5325542027d6085ad0ec142cf46295560c2c4793d51992e1192c7a6953192535c24a5a7912022969b3d92843b0451a9431451b57464f6aa7d0d5699799ecfc609794089ea1d4a4f5aa172c7aacb4648c92c52e0f6c7528c92aa7d60bd6ae1ec41ee23c907ad973167bd9e92d92a944c99b16564de4f6116a72b851dcd571f15392b14698dfac8c90a3b8ae6022f25e736ab6bc7adcc0bd6e5228ca99467b1728b252ab60d565f05))
(b 131
(k 0xdf1a6fd23a4bc5eb4c60bd48d9590e6bdb0b7e1e17edf14a2d63673798cd29ad30c76f94d699cdfb8b23a3f47a892c056ac5798968bd87b1cb0b141b355cbe1ec16f823d76d9c741e4c5d35764bd3d60c3dae9b1ea668c118e5ed8463d3480883a049ea94c587cbdbe2745cb7c5c92f87b05ae404a6bf4928fda6c3da74f)
(k 0x2c4a78df7eb143169e315e66fc3d2d0e51fa27526c95887329e9121e9b62bd46f8f32c2df10a2e6c2bd878b93ce5a17ab112e5361ec57a882b4ce11925851d4d8c9a785ac7c295a64dd560abd2363d64218e295e6571e6f5aab15832f2622d5a621f674c464a4dae46c6fd842c5af4d0ab6f85d9614fb5cacaacb547e1c8d858b5cb5ab8d737ec262c90d3e9b3f2b258437ec2939789f16b4fa6c3c8790fb089b60bd58a51c5ccbc2461e7315987a1c608a38938e90f83b7ec2abd3ca78dfaa8c19e8d71af3f4b4f5ab8b5156c1122dfb0c157ad916a43cfd065cc982b513ea58b19090f0a7c84cab1638c110f96b1dc2c97984b21ebd12a4157a4156a2d54ac1192c7698a6c04808c9a6ac45c953649e67293d87b05af25)))),
⟨(b 79
(k 0x172ef172b11720d7198b94bbbe8623e3322e6adde6347b14859336d89712e9310a89a3aaf42dae3af2f25c4b844c5e7e9084f6bed78f88bb5c9ea965f6310b529390ad9cd248dc5c8db15af232ae44d22236ef6291b0de4bc75fb336980b2367194b97ccc8d92d839cf2325ea592f43155979214bc8e0fcde4b52e47c97cb69662e476364adc3d8c5999ae2643da1e265aedb3162e66c574c6165aec5778e712e58e6687b4c5cb6c91887ccce648c49c7c4e85cc7e7b2fb1b5d6ebf)
(b 87
(b 113
(k 0x2455adb0da2c53a2c55a25d7a2f5be2b42daf450b7c4b9624fbae86c12865fc4bd0d724c63a2f45eaaa9d18258c744b88da189113abd5bae65a4b412348cb72b392c8919ecb71275750cfa55412e661475f8f93905656f6f1fb99bc6084b5e9625b15aa594ba993f3175799a5c4fe3e17a5b9cc8d1eef1395e86fcf6ae23e9647449d5c318bd49cfc1bd274bc18c5a3e462844ed545e8df50c7477ae45e850cf5be8fa1c5c13a48d43569de7a4ce1617d549bca1a5c96a757a23efd2262f65ac90c14a57adf2e61bf6191c2e0ee3)
(k 0x11d11e978b91268f8b8df71af48e88bb5d7a3bd62cd1261828d5e847c7562c91e62052e39d6a13ebd1aedb609332667341c66e7eb9216e7668730f652efe50cddd2e662bf55b98cc0660ecd8e7231da1ce662f6166f1de05eef5e91757a5d92b71ae3bd7a2644f87d75b05b63f43db24d71de4cd921f5ae735bafc0ec3dccc5cc3d7e44c42b7c4fbad82474759ae1ef36bf11b25b3127f1375b04bf9724b60ec9588ef324588b9669073e8d687b5cc1284e324d6ed9))
(k 0x2f49babc578cb7189f9b94d23b9706ca5d6e20c9ccb5979b17a61c6f30e272efafab59664d7e32c10eae830cb8b8d39cd7d6f1f17a35c5562e192478fd7d6e36c398b78fb5c83b24df5fcbec67b15e17e5b6c96e3bd4a31448af44f9871b29f2d8f6af057a88ad3dafc4b89fa5d373daddae39c5fb644b8af1b2bf3dac427dae23cafd8d9223cd6b7a086496c4b8d6b77688f09d9e93e76ab44ead46489d30e6f25d5a57d6e5f9ed97432fe17ad99b8d62e429572d30bd4b91d76b343db04508abb6c3e07cb6bf187bf9074b97e0f4779054ece44d4e9c5f0e5fc746fc1c34d828f2db2e862b41edd6c115e096fd5bb4c56891779becd07b5f89f143c392c378ad0deb9259b496943ab92db99ed7a0f6bd5b8bd1ce5b58b64608c12d85b4e8b11e64b4deef8e97323a2fdd7579cb2e66a3))),
(b 186
(k 0xadc7c6593d62c7688330f1f6591f52b0e622e496d7c7bcdcbd8cbad862b2ec71f8e8bd186c513de3b2de62375f2bea52b614b31af8ff9bb15ca2ccafcb4a5d24bd98bb1ad71f82bbc3d8c5528c58e949236c579852d7cb7728a5d2469cf60af512d778e51ca434af6107772b0d8b0b131659612da32ec261e3d8a5846acf45761b319695b1a6a53049adacc398b64c39deebe30e966b4afa2cc3daec6cb297418f9eeeb0cb86872c34662949ecc45e96365bac869960670d5bb96b657c56ce9d8e3ebd15e295cab73d907136bd1d62e60a8ea04b716a2a2911169d658bd60cc43b8773590716f51274f21ecadd8c98dbd7e5243960e552df4b1511229db1cc506a515e13a870d6b7728b59175b52b1586df)
(b 172
(k 0x187189a892da0d9c596a36f4dc788b198a3637e7a58c6089d0eb96ac462ab456e5456de4488bd6687958d76635111fa8cf458e3f4528b37b0bbc6693126365628b7142cb2b6c518a3051261e62c36f9311da0c3c3d46623b68367233377b8df306324d5366c3b3861de6b73196d34a696f47e8261c6fd9cb3d8e7a5166f17)
(b 158
(k 0x52ca5d24b7b7ca690b186c9868dfb6cb49ba825b65aeb2262c48fd2ca88a5aea7b6b778a5bbcc28c525adf61dbc6fcde9a31edf86cc49e8eb13db3bbc9eb7ea2534a6d4ce9d8e5a4d4d7bbe9705)
(k 0xdf1862972d759bf0d1bf1728a51446514a2c346632c4c6bf6b19647db36145c6fc358647c8fd849e8c5a2896e3c5f0dad8cb149a688d2df4d98931868cc8f873b09495be9a312246938f86d6cad8833a7879e9af1bf5b3a75f1bf0d989db08386f4e922c2bd192535de535bf3144ece74e3e7b182514608cb576c2574a4d16d73115a32e3f3d778eb37d5f30e7bd9d134f549a68f119adf86a2ec34ed8c588a59e8e58d82c6534928b134f4a296230d8a4ddda20aad9ebbed6283131622c5cb4915b3d25aeda6941282c3166f326e59d622dd1361b962e41429461b8e9246dbe30d8b5d105968df9eb0452593413b61af5))))⟩⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker1 : ((((ClosedState 279 (0x80000000060002200000000000000000000000000000000, 0x40000000000000000000000088800888088c8180000000000000000000000000000000) ∧
ClosedState 279 (0x20000068002200000000000000000000000000000000, 0x400000000000000000000000a8800888008c8100000000000000000000000000000000)) ∧
(ClosedState 279 (0x80060002280000000000000000000000000000000, 0x40000000000000000000000000000088008c8140808020000000000000000000000000) ∧
ClosedState 279 (0x8060002200000080000000000000000000000000, 0x40000000000000000000000000000008008c8108888000880000000000000000000000))) ∧
((ClosedState 279 (0x80060002200000008000000000000000000000000, 0x40000000000000000000000000800088008c8188888800000000000000000000000000) ∧
ClosedState 279 (0x400860002200000000000000000000000000000000, 0x40000000000000000000000001000010008d8100000000000000000000000000000000)) ∧
(ClosedState 279 (0x80000060002200000800000000000000000000000000, 0x40000000000000000000000020000a88088c8102008000000000000000000000000000) ∧
(ClosedState 279 (0x864002200000000000000000000000000000000, 0x40000000000000000000000001004010008d8100000000000000000000000000000000) ∧
ClosedState 279 (0x800000062000208000000000000000000000000000000, 0x40000000000000000000000000000880008ca100000000000000000000000000000000))))) ∧
(((ClosedState 279 (0x68002200000000000000000000000000000000, 0x400000000000000000000000a8a00888008c8100000000000000000000000000000000) ∧
ClosedState 279 (0x800080060002200008000000000000000000000000000, 0x40000000000000000000000000000088008c8100000000000000000000000000000000)) ∧
(ClosedState 279 (0x800000060002200008000000000000000000000000000, 0x400000000000000000000000008049a8088c8100000000000000000000000000000000) ∧
ClosedState 279 (0x800400060002280000000000000000000000000000000, 0x40000000000000000000000000800888088c8100008000000000000000000000000000))) ∧
((ClosedState 279 (0x60002200000000000000000000000000000000, 0x40000000000000000000008888800888088c8100000000000000000000000000000000) ∧
ClosedState 279 (0x80400068002200000000000000000000000000000000, 0x40000000000000000000000000000888008c8100000000000000000000000000000000)) ∧
(ClosedState 279 (0x800400060002200008000000000000000000000000000, 0x40000000000000000000000000800888088c8100000000000000000000000000000000) ∧
(ClosedState 279 (0x80060002208000000000000000000000000000000, 0x40000000000000000000000000000088008c8180888800000000000000000000000000) ∧
ClosedState 279 (0x8060002200020000800000000000000000000000, 0x40000000000000000000000000000008008c8101000000000000000000000000000000)))))) :=
⟨⟨⟨⟨(b 119
(b 161
(b 178
(k 0x167551559693daeaf5451d6c90bda7c0ca894a2acd3598eb172d387bf4598b37e8a5aabbc6695182852cf4a797d2eb3da0af424abd73bcc528a53595fbd8a56eb4dfa0fd3697b69b9cdd64955779a357420d1f4f17aaea5c4199b1ba7dbac949cc3dd7572ea3149eb9c2e68a4f6aed37e9252b2e78195115541a5cae96ba8aeaa52725d51f250aad3ea217b4f11f259c9395cacc3151f0f759570b6296e2ab77e4c598fdaa8c5166eb14a81842acdd771558eb9c8eb17310acf52bf5cf27)
(b 176
(k 0xb1bcc850756b896b25ce2addebd1621e6c62c463598c58794b0a33abcd1e969deeb2721d6b9ba8fd87905226bdb1b4c2d5ae3d5de2e5920c23a9fa23d92f322ef51eaef428dd0a35c90625d8af31eaef758cfd14528a559c9c3930f558f567d5c599eb4b14a294723268b6369de43a9371365c8837a9176ed5c7e8ef7ad2f463ac7d1d68f17234dbab343c34cea2eddef5c997f2939f63c66842bcdae779d66510581dc4778b969d146099a504b773af6c73d)
(k 0x1ce7a989227796497977c5c3d67a5445ccf72a3d4a5cb47a883a5a5b3d0c98b87ab25df51a7864b1462a2ef51562cc5db05eaef2ae45e9675b5ef235c62bd4eb87c6c8994bca8a51af172e614ad355c4ed61fad316eeb878a5bf6821671325b4107969c3eca3bc82901ba8e7a8937b18ef7adac77d0429c6bcdccf7399db1c3e7a2cd131e650da6fd22ec927ad7182ac8c19ea967c9d669bd6f327)))
(b 157
(b 170
(k 0xcf1de26ccda0c5cb3c305ba374ce973aeab92a1e3069f571d627f2577869b04739c85cdd7255c85c8b9608ed5640c2e45ce4e4aeb6ea8c598b3b88b31252cd7b71558bd54ca7e4e72d9)
(k 0xf51a634e72c12e6314f118aeb92be4649d65ce52d92f254546a49412f2cf28373a183ade41d6f34f28229ef1bcd0e5a3e458b4cb38ef5e8b17c8ef69de64a53c7c8f53fe2478a8c2f5ea7eb4e5255d290b978880b06c72d9ec5c9c8d9bd925b1858cce8320620d823d64a87a8ee628c59b64574a8cf50e57e4c6cd8ebe2bc306b315d0c43fae49573b1b655650c50d66bd99c81a8c9eb659f1f1ba2deb36c89eb054610cb193d2ff25c99412cb255fc2de4d2e6724a5bc41c97662ff251674fc9a8c928fd9c8c17a94f3045eacd56d9cd8f31cf03092af492ac5ce4f5a64f582f50d95eb245693d60a06d76789b2c29ea5c49893b58fc3d64a5ae7e11298d5cb3d98ef1df4f0b97593d7ac9726a31361932544861bd58220caf1067f59b66bf21))
(b 173
(b 162
(k 0x3cc7e8d37a8c16b8d975ce45b8d7ba8cf9e8fd6986575c94ae8d78e88d142fd788c9b5e7b17)
(b 156
(k 0x4f49eabcc31764e5865589cb4d46156af47a943f447bddce1eec91a6bdb68cf324c211ee746823d7adb51acc33867e3e8615ee7162d35b8db1cf511cf3f518fd192b1478b511d5e93d5ab6c2bd76e708573b243256232451a948eaf5fad3599311babd5cc2dadd6dac42f5b6c305ecd5b73d60d743b8870cfb19dcafa18b350c9b89b23ab3bfe54185676b3389b34683192b35b859bdc6487bdfdba02d066555b2f566b5d8c2158264d2d1ed71923333517b1d6b9631934b193212c73d739292c273c75d64749e8cf588b17edb5a725)
(k 0x179242485ae476ba4f6822d6bb2824d566d3052b4d6261b0672107932ba516f65867eb36c93f1d63aca2b4d1b6108f698d3cf8f3908d375ac49091d75b0e4b130d38e97b898d305b6d88f5055d8eaf428cc996d7a628cf14b518b1a0af5ce28ca5a3c48ab5a6fd0b9162bd7387ea3da6f518af12f25ada64de3a44cb1a0b25664dcc928236eba5695164c4ca08b99ebc4a098634d622f636f56093f27e336eabd17b212ba51dde78d2c648b15c92108f5cd75fad3073d2d7b3d928b911d598dfb3c4cacefeb599c3f6429ed0c9f993b999b0b32de4ebe202f10cdacd233da5a3c808c15e88f57addaf17)))
(k 0xb1287411d61af75b7c94928ef80c6c5191b7891b236a37a8c90c97a8d37ed0c52dfaa3599551a6f51562aee60fc78ae469a8eaa9baced65547ed0c4b5ce2f5ea19f437ede68246cb6d2c2c6db731862c5ea475fa305e217a69b9d9379928b92a3572e6476f2a8d0c398bd59addaf170e64e56e30c7c8ac8b956a317ab76097116f391f240c7bbe47e33d464e4ab5bacc4f5ee39e7234d563e464d0deac1b58c12d7431ce30556b76b8f71eaa34b457ea42ad63611ee58e6ec31462c375a38a358ede2aecb7392c4c4f64a45d323d5f21f3170f57c8aeae4f47eb4c5dbac55ce43d66ef945d464dc5d8ab7591b69c94579737591369ce475be56f0f))))
(b 191
(k 0x5754f28a63c55daea24dd6667c2ec36ebe6baedd451887238c155acf262dc64acc51c58b253e67a6c68c1fe3aec758eb69982abb1c7c5768e71c7b8f9c8b374763ec6574928ff26574ae963b5f1f3e7f95d1b6b115d2c741b2dcc2adff613361839faecf47fd3e5f130fda39519e91d27b010eed3b18a32febb1564f64a93c98bfcf892de4496c6b12c7735849286dd45af3d0abaed3e5e2e4db0d184bc9d7d3ebd0d79badc0975f1994128337378774baec2f6be2dd2e9b24a05cacd7ad3122d77eaadff170a2aadd62832f968c92cc5c95164cbe2e29ea50ab769750dae7678df2ae55d22ed629572aeab69bf459859b169e17b4f26d82eb2d62af4f4db26530d)
(b 95
(b 161
(k 0xc54d435d6e4d8852c658e5ac17583fe4d872f1be37c78ae65f1718620b3d14ad3a7834d1f056b90576821cbcd1dccb4d3cacdee1f1b18222effa7ae620c2f50e43b18d72dc55c69aa5d6c51d6c1478d31a77917b3d528c527ac11ff739685ccbc21bfd77250a56f9fe24452b4cf11a620db2eb21e3145eb65d62cc314b74f7edeee605ab15da244ab95747a95a6fd1b2245a655cabc145295747ad4a799f82a448795792aa58a11f55244cfa0d82eb10253d4a2858229efd87b7f2729)
(b 157
(k 0x10325a4f5eac10bd25b250eed760c6c4c90160c5c908eb18246e2f8318353ab917b591f1a6c105b7a91b6fbe7265320646c428b348c5c8d848c7e2ed75e8df12a6fc5d8a64d2924a2f67b17041d9e7b212cedbc7c5e8abe4e4a818bcaf5be49490af5af1b60a3c69a5217adf1bed71be1aebd4896aeb0c56bb4e3635c3f636d38b891172628c569bf49e90a136ed5abd45d8bb5e8bd7cbac5c89ea46ce60e6262b5e421bc8f16649526cb8b3272d728b0f2d325b3d8c21a8223dae59d2e3ed920617ab1738bd17afd698909352f2bd8db05d6a3)
(b 153
(k 0x14f1b23c5f31d0bb6b8c1478c32e5b251c9429ec1929e23cca7c75af2f1f247413d7cc75d6c1ab94f519255b9930da1d68fc9c75b25cc6cd3c60a6ca7a9420d82c397c4c698609254ab15ea39c26b4d7a47424447ac63afd16e0976f8eae5af17)
(b 181
(k 0xdf182177517596324a46f7e23ed6364b9a3d66eb8f8abb0d4f8ec0ca7852b053664c2f49687547ac582e70b160a1434d660f22c51f9360b6423dae27b6b60aedd636423d62c1798df1bef91d6d90850fadf3f87d3bb05871324a94913b2aa62cf061b3671b223ef9dfa9f7354ef66855900f54adc9b8d9bb99b1368f2a6a51ef59bf90c6c87ac6eb227ac147acc5262623e4a2ddb79edac6287ac6cb2c4db34fc993d23a37e8a37c6fb0460be67b1f1be1fcdba3d825cc5dcf56f131f22e7678f94d39e7ab2c96c70f1ae64e9e26e1e35de62f4acb5d722f48787760b7d8717)
(k 0x19f5cc21c3c3663a80869b646c8fd5bbae1f391a630e7e2dec634c3bbae1f250c511ec17599316e58e8e2edb31d87be4bd85b0ef7b1ae34d1f4bb991d1a6fd11d5b8df69a3c8eb66c624c60a8c4897635d1d5e8f360a3f27170d7295a614afd8e9252cc5d94c58c86b70d95d982a5a3c47dadd65ad8703)))))
(b 103
(b 107
(k 0xcf6307786e8c6c89799c8dadc19c76adc0b9796f7e25eb7226495fe83b5dcc218838f883869a31832f1fed92c70d3b9734fd7c8187312f239dd8227c609de1a0ee436c8ed0864f9ac979cc8683797a0d6f37)
(b 215
(k 0x11f32eb185782dfc478b1cdd3f2f25a496024953f0d083338c1182a3379171ae46dd72f5b8ff1fe990ef2f0bd3786f4c92f7c99c6b87f9bceed917a3acdea3106868d927f1b24a20daf0f97adfb6272fe46db2494a322e2d6c69fb648be4c64d1eb78f917252d97f92558c378fd11ec994bfe1ba31b20ccce326671035ea3c8f93d8b85b21e8fc98c19fcbc47bfc7c8670b68f7fc349617a8f0b1478d95e88f6d89164cbc58d1f0d2bacc75cde1ac8f8a31f8a3978df264948b8a5929bdff6b)
(k 0xcf2ce6f1f21da6f4fdb239f375bc7c6c8d98984dd5e2eff1378b81fa7eae0c9949bdff0d1575ea1e36c3e437b66bebd1b2c59086baf62e1bc5b9055eb653f117afe4e3e4dc5b89f7cc3c6d8bd9e88f7e86bd5d3f177f92926e192f194bfe1a4b12e3666e5ac7fa3c7fa8c7fb650d3787f9bc974f96b25c92a1a57e3fa35b8971fe43e5e0b0f98f90f1b317435ffa31992f06e2dd1e12547bfcde16c7f9be6e27d7e45c53b3c4fcdcbf59e4c8d8fd9097f8f8389374f9377ec5dfe86e8c978b17e67df24dc1fe4e0658c81c6c3259e9bc4c2276316f3d60c3e5e0ded74a417b67315b22f5f3210af1f8292f1f233e5eabc6c6486f2d683c9ca61b5b)))
(b 87
(b 215
(k 0xf911e2c5b31b0a35ec5c5ba263646fade2eff19a2d89124ac10b3cac0c66be6fe5fc19b26b3478c119abd518bd0eb6085bcf8c3a597d6e1634b2dcc36cc7c7c8c9928b719af3166db1be37c37ec6c1ac8b10eeb527e5ee5ac1739b2c311e0cec3609b2c98994b2273f8d8c91ae2272d64af460b6c5cadc25ae7608bd59b0e2e3247ca7c9e8c9898eb928c94c8df7c8836cb0c4185b759456f8df6bade1f2f19a505923fe2e4bc80bfd630db89c5e5a3e4b2af45e696c98d8f1193650f164bfe4a3b42c506eb2aa52b26530d)
(k 0x16f1d16e2fa9f2f29f0d05bc5dfe4de1ba31fe434de3fd2e17b2f2370d1da4bd7a4b21a6f27d9f5b21a3780b25f0d9b9ee55c7ccbc45d330d1e24bd62d967a4c53e5e86886a7c1de5e5b9b9130cec129f037bb0cab9175b937868c13269f55cd922e215178fadc9bc34962dc478b16c88696d6ecd21a435662c5b2c92ae3e65e4143392f2fac5b2cf498b71b2c123e44e5e8690d6ccdc972ae40e5e415b2cfad90322649419def13608b3505258195f0be4fcde2f2f23a4be2626f2f878df8badc7fb64878afcbe4b0d61d8c6d92564982365864de3a495012031f8d99717a365871b82897bc48fb3c7fb24c11be7c8f7338836cb0e1f53))
(k 0x49427db32f1b31b17f0513e23ea35e91f23e935fc0c8e91f81897d3db2c3)))))),
(b 191
(b 95
(b 113
(k 0x2036b1de14d1a3dd1c34e0244e3a6109e6799f0691596f1e13303c19a527a9904763486d651cd434c69c0606a91a62b6064f4d3778cf08d89b4dae4f4c1afcd36fc5c7c8f930496bbca3bc8b0be43fac49fc78a11222fed6eb4cac705)
(k 0x13b206e72d6eb1f23acf640cb928244ed6b752891122f91463e6d67b11914b1347a34226bd1d6ad47ac5820a515af45e82b2bafccfa1c2d96b1fbc73fa3c3f496b759b4c7e82660d1622e29602d3b58cf8ae762b4c1c5cd323a405d6c15890526a4e67628e2ced7172d7352268bcef5ad320a584566d73d8bd94c389f89159c5f0645e771d5eb5c598c1739de34c515cf031a6fd3bc8b837cfc59a1da6d75893d3f46087f59b4c2c91d8187b60b5cef5eb3c60a4a4948bbf41647423d83472d24758317c385bb4c698c1b4daf1713f05598df03f131ae4648bc4ee66911789ac46bbf6d6c5))
(b 115
(k 0x13d40cb51057ca94608dd5a9929f0c94f8ad1cea3c399f18c7ca7d661470335c698ad2bacd16045bd2b43e8a396b2bc0c2bbf566d32522766a51e3a40e2677be42b5a7213d8e327aa120af948536b10a34f8871cea3c38c91fd661dc218b1c74ef1f8a12dd1c6e8c1122ed3ba8c8b96382afc2b8a3a3accf60ee61cdeed2ccd6474f30fd8eb5c7e9358191d82bb4275daef4daf44491627d66c51662cc9e8bd76a8c828bd349929f2d9131af1d1af071669d324f613aef13f0500f23a172ae2b3bd1d36cb)
(b 79
(k 0x13723c8bae423cb6768af4f833ac56622f5f2be45e963b2968f5bb2423cb64dd3e14b8bb5d6e3e47ccdd66c50b735e7b598b70b96bc5d05b187b0f7d70f7af163871db5f63dbabf)
(b 55
(k 0x11d23a9b30e60b4c58b24479876bb142f5ae494a8b5c7b498d351afc8b8eb22ebd608b11da24d62bf24a5a860e1e3abd6b87b1aec1182db0a35f83da4451bf6ba15f0ebd6998323ac1182ed18213f8747b6cc1a6eaf903c3ac59223b1715e6b30e4ec7e9f2e64b70e8f62acc32542414a0d7c488d3d9e1d5a2646cf0ead30e8f5a98709f4edfd7e27d5f1a6afd1c61d262064762f8747e0d6651c818915891d60a3cbf9054798730e9da38c183823e2f878ee0d362d41e97347cd48e8a127281c789f23a81bf8bd17adf47c5ca5abf051223bc5ead6e6206d31b6b5136efc3d1d46cb)
(k 0xc5126dd14a375da61d96a314628ebe3266eb30775f85b8a965d7d2617ad3226282d7cfadc3393726ec9016d320abf15aced611c5b8ded31f25b88ed1d5ecd1babf20e45ebe28448d7e8ecb519ec599475194b38e5ee6f3b198c9146dd23a2dc8ea3c2641546cb3788be0c59cec5186fc189d9ddfc6b95d7e9b)))))
(b 207
(b 71
(b 157
(k 0x55c749a8ef1debf9e8b17689127a1e6731d5eb5c5f82c2c19caacaeacd7ad328e2c65a2bab19ab244e8d35589d769395e93534c34e073d6b8bd64b3cc389da493524325a39251a7039e93d0b6832cf9f9c8aae1cafd14e5939afcf47c8ab928bb9ed1f26524ac9bbafce4778ab1df59df89d0bd47edebf3dbfad6cb)
(b 193
(k 0x771ba45daeb11ae324b62fb5f3baf45da7c8083c99abb0b6c9589bb5eabc4757a6996b64acc438ef5d8bd17a9fabb3c8e8c16e993077abaf5a634c3bd5d9eab202598b30d7118efb99661cc77aed2647af8a12062b5aebb30e59c40f0fbbc9accb624456a4c6baed0645cdd9dd576796b16635c69f4eae5b59d56cb)
(k 0x8f16e496ae55c6edf2abd666e6cc81d9444eaf7d5667255e7b1d11d496ae6ec35d6f715946bd646b8468d7d18d756e66ca35c2f5afa3acd5e7a5644f6aed723b791fb0f9cc5c7c8b7182ed326cb3bc2deba24d96d38189d89869c4ca289ed5e2687be46b9662bd6e5156233ccd17ad7769394d597038e8598b365c0e022ab5d0d3899217ece45b8fd17a67b4c47bbc8eb7d9623c2bd1ebd336cb116b76bcf62f5f0cb818cbac9652722b5f2d319632cfe1aeab778cf32e0233c67ac41a59eab156cb69c0c3f859cdc9baaccbb3da7079a8b13f4cf9f3351573f0d35982b4efaf122bd6b833f3e9d2aeab65cf62f6b)))
(b 95
(k 0x72c438d7e5e1c4591d4d434e7b1765e0c6b8472025cd9e20f5e7765d1c5a89ab4c3fbad622f5fa43c5eb5c67b2e7b6b11a0b7875893b20aeb1d64f7463aed6bb20e30f1d8193d2ae59c749d8259ea462ebd6b8dd1bb3530fa30ae22ebdc9acc8184d6b3031554f5af175edada65153b23a4960a8be1c8eafeb32267edad8a1a48ea6a1ae918ba0a5b0819f5de6f903202651df457588193d8ebad22bb0ee3cd761a66915dad968f16a40c9bdada661dde1ded711a515fa35c6bdae7ad38b8d73f49c93f468d37e889b5e7b9b1824f5964fdaf838e877dac438fd59913b5b4e76b7)
(b 103
(b 101
(k 0x20644e72830cd39959498d71264341cdc77876cde06126d79cd7c13c499039b90e3b3b0d781881d7e3a306d713acb44d6a32ddf3517a35e7a3f52235c2c5af5f8e86ba0ddf17)
(k 0x304658cc27883498ed11c7795d7e096cb27a933b8ed126712b6c11594f4ee66e0a12ebfa30676b17e5cc7cafc77b3cee3e480bacef4199b1debf22f5f49b2c7f5719651c9ae1c9bc846bcf60659c6de1e2e11c65a0dde474b28dbacc148be0d3bbf94724b9b1f2458d749e1c3b973c399e5cc92e6d06cbab883202c3b599c2b827ecb036d8ef27c5cc89b048ec94adbbdd62022be3b0327b1749ac42d66a27d822c62edb1821231d8193d2ca9113dafc762ebd6b8ef13558c0d1720a3bc8f7322e45d275f20a2f62e6f6488327682be460bbca2925c595f61d262cee7176295924464d94b2947968b12ca939e8839cbbcaf8bda3bcc7c881e1cb61626dc0d6a28fbb2e64945ce1f770577cd424e066ecde63c9ce6d064e425c0c5ebe6bf1d15b2b78727b7381c04198f9336bdc5945192bd498bd1bf3db9c5d968f))
(k 0x40c9ab0c9b8bf1fdac3b423ac44b117d18fd7e5ac7795f8e8ad875713e3e5668f1de26f036993d13d9c8fd81b4c49606c98e892b245f8fd3074569b5e2eb7))))
(b 215
(b 95
(b 101
(k 0x44c9d919b583dc0c3dc4d8213956c4e823f4070f647206871fa1ed7a3727212d0e4e48baf46e7359a1ed311769b149b877abc4fed6d38b8d3a09550d389dae6a0fda5c5c52e2fa308f69843b4c6eb39db5c14b0326afd699d6cb)
(b 91
(k 0x37c6090752b0c7e8c121efd738c177b3c11f035757a3e489ac58287b4c6f88bb7df223ca29be45ddf790b181a0c162699abf5a6cb)
(k 0x10f2e3830ef0d75ed1d0f8717e6287767852d44c16983eac4a0afc7f18a0157a876bdac8b8ee2b4bca5439a0da641dd6cb02de1dd644c89bac16f0ebb34627f17b29035aaf5ae52c158ad31ec12de1c16e8eb32063f41fc9d88c9c8ae2ed7056c1232b35edada6297050d7494b74768ca3acc949179c81f9fdac879935981fb5ced8a45c8b9fc22f57698911bdac1d671e0cd21635711875d5ed62b28e4f62e5e60a5b125091abc0dd637d577caed968f28240da634d4149ece55c27acbabca49cd6445c89b8cf9abd07365448b917a8903acce471cf475d04818fd8b8aac5e7a1ce7eb4e6a34ceb226f9a0d5c839039486bd5cb3e1e83371ba4e60619ed383935a086f99febd5e5259e2f3fb5955304568f911ec10af8bb5cb35eb4c43869d949abbceecf1de37d421fab1698d37cb2e8e7b)))
(b 103
(k 0x87c0444d7a75b042b6021aec1b38b75d57a35e7a282f32530575c945a9010a580b6cd79e9591b64e4db51cd5295e93d18641d972907b588b71b632d628f5acd4545ba46c58cd4b5ce5ae1b75565c05d7031fa12acbb386dbf465b7c5b86da44eed79e86bac4afadd5e35c44e8e35cf65b1ce23caed95ae9105b6093965a8d7b171ae1acbccfe2e15f829175eb2cd7478aba3c65cb42f66a35c47b2e7b031ae31597174668e55c57c5d195c87eca50117565c5e72ef22e41e320db9ab046db9e064d4b2913a0b74a0883a465251e6acb7593510751b2c4d60f4143dbe197252e465c5ddef9)
(k 0x30c678ebaf8bd17a4fa3b2c4f8a5dfc83618b90ef13dfd9e673662ff362c459dc6a112277af4f9679ec578bd18c648cd66377830de33096325660cd626097a5b65a3c5e8dd6086f5f87b09d81bb43f5dabd6784e96c5cb0e3db3d861be9d28ef920a57e6a23e2ea3af59657a8c45cde27b17b889d207830df3b28eaa17b17336d717acb9c8bd4edbab7)))
(b 223
(k 0x16ebf2aa61d6e43c5bc0d7e19c5ed5d9f5b047c5c6f659471af7f6788bae56f4b17e33ed617e67c743ac73ad5019a84fdae6f2aecf8ec0c1966f8e95f82bbeb6bb2b2808c38ef65c168e1bf3d3045967ad78b84f6af17a084f465ac68f03147779033be7b051de1a6cb15569922d79ec5c1a6fd162d71f2df8bd0460858b04a5166fd698529fd9e207a5142fd6593d11eb16bcd6d638c13cfc34ccbdd4ee87dacc9955b5a3c77846e7ef969a8c1cd66166d37193f27f6b6bade76ab)
(b 103
(k 0x2dca295f5bc0c3e66f5713f81a82216023f487cf467cfe2f6b14659ca2def9e6dd2117f511ae67cfefe40c5b91e330af6baaed73b1ae44c35dd71d608b517e35d6e40596eb167218190311e23e6b057790728b051376fc746d8ef65cd5f241c9c8cb55c0c57d1c3e75e519035a9df3527a0fd1375c04379473d98651c65d9d5717b59d70f99bdec45dae3e61f5f11e24f4624efe4b17e16eeb8188f7786f7cd6c6e97b11f6b6baae7793)
(k 0x32c808a381e3c37e5261cb8b2f37172ca40e530511e11ed35189eb5c4785715b0447b2c4a596a3c3d1ca590f2079f0df819037ed2e524e4b3c9c4f5ae28d974b8b8d33368f0e31592524ac147d2c609ae23d8aaf06e35ea3a5b2e8e75c69d547e8fdd78fd27a34dfbd7a8d5c375823ac5e9a459ae49ea95a630f5765d9c478b16babe6b6b16e15e271af471bf1a387b5ca7d7bf80b24a02dafa3a581aed329f5c9c8e3aaa4e43faf9f05eb5f2e81d2ed73b))))))⟩,
⟨(b 136
(b 113
(b 83
(k 0x1870a79326c1727d908b996d8c5a8bf8cebe2c6b9678c51eab541cbcac8ee33896d7c4bd5c465eca611c5cb3c6716a3259e23b1cac594f50ed96ce55a25c2a51f391678dbd56a4f45314af515a6284b4fa3c388b1915da27c58dda1b62cb5734b)
(k 0xcd08d4f95ac111eb513e2b6ce1e27d968ad7a86f47ae43999e419231734b20d8607dacae5162e53622c52e6241ab464ac4316b2b94785b19e2319e3b0b77b0b74b25a830f55ca2c165829b2e6324b50e6ad2d973173870974b37a3cef2f0ea18ac92d847b155225aed0d22cb2d4f85b47b155a3142765a450fa25c6f47bc4aa89d968659e84ed25e2695c8890cd31a7c7aa0c8b0973189598cb68f5ac846f80674539a5d8a20d86256c55a8a511e910a54ea7d2d16a2967e116b596b15730b1061cd8a0de46d068f52840a7c409234e89f7aa6c64862c767e56e963164695a3c9558848e724e51648cc695a3d6a163313f4408c92aa9739b155a27c98ab446cb44f88f4b848a3ce61632d45b1572eb))
(b 107
(b 110
(k 0x106ad0b9a59fc958a966a1c599394e94b8392114239c749c91d6693750a7507ab8fc4585b3589d418a5a4c2dacc2ccb626363919ac2b672834f83ae0ea114b49ae43f3bcbc508919233fb36c654458cb63b86b4fa843face564844290e48ceea1838330ff919fd730d25e0c2739c9318e8499cc40476854e8c3a74b166835a1442a2ca5a7cb18d6935c8871239592183a440ecb64f9068511d3092f83852ae5628b2964e6b216cb3a0d0a2972d82a469d5088b2569142c5286145bac3a8a545a842e56a93256464ca9187341a156667)
(k 0xa90f63d506a51ea1ea834887fa0d82183550f68154a9c9891d789391ea8352ab4499073c83cd25e2b925a5c893958af24e3a142edaa8b10f2b925b2b0f71d98b34204ce4a9310a530cd450c8d824ecb1cac58a759a2772f13216285538b14594b498935299d72cf24624c9dcc4ca3f467d5e3a14ea50ad6b14a7b7a8850a142a7ca5bf60ec9))
(b 110
(b 97
(k 0x41c08c6652e6e296330b6b30b6930bd0c839379585727452e5a25d66b941d2ba194c358931ad0a14c58d728ba5907127b709e45d261f9b89593cb62430741cbc31a2e45e9612c31cfcbfcbc3f83f25e4f49d2d064acd191db392b2973fbf92d2e8f)
(b 99
(b 81
(k 0xae5b0ae20e960510612f4192f91bacae3ad0f5b2765fe7e5565e5fc216ff55a597f1073b08f2f08e20e5f4b29723ad8bfcecbf85b44cbcbf97f97d2ee64b2422ab7f2d75b9fa7691883885aadce5e6312e326424fcafc852f42825d7dd72b15216d0a554aace67695955cd95fc385ace4c98670ce859791c5a96e9693)
(k 0x8116a5708e6084b429cc2d92f07542b3ccd96c968b28466e6e295224ad6a154b942a4c7f85350d0a48dd65283e99d422565b2464ae1aeb2b8b1d0c41d2d267f0ea4e40e434b608c298ac2b8ebbf87517285a199cc65fc2992b42d0c7fc34961726752c4750231e5310a675cd0d2b49a5c52ee625eb617297498cf1734bbf94b2960fcfe194c6a103e933fc648914bbac83891408852c63f32b0e5ba1921126b91264ddd64a61657e432b8688114a75c1ca8923b185b9fcac91ae65e9f1fe25d260fed64848ca044fc1e864861a1cccf81c4ba4e5687))
(k 0x19ca192b339173bab495867a592d296286c6671192d3b84299cd6b913a2af1d2755a2050750a7c509430a69d568a1d2c5272652e864fe566713fc994c96c357297)))
(k 0x1311724bcaaa3c2969149ae507475da2c224e36612af1d25e23e970713e27d26b9588a110a9f12f10b432d8795292f11e5b13e27d1f4b2969749bb44b885a189f988a15289125e570a6b913e8f49ac566c904ba4d7224c4fa5d5e2043a897a7e56af58b346085ccbd4a2944295725b432f24bc9aced264a54a677a89c8c9bdac69395ad44f84abd4ee29542c1166276854986796ae5da4b4a1c742372d4f5ea839843d5936d22e286c9192937a93b5712d429170c6852844be2e933387f25252e5a670674995d5ab910a3252625c4b82c4f82349d8cb39ecad62cf))))
(b 161
(b 113
(k 0x44c58bad511be7d16a5ca84968a197841cbc1de263165b23b185928439cb67224c42db64c5d72d5c8cf246730fec319e42ce69712daf939abac69395ab4918eb3f89d25e908b975cb4aaa853e3c44ebad36c10d3998736ac64843b1d0ebe64c3dae76330e2bf55c9864d7c64b0f2122f2fb1d0c398732b357afcac2d5a6979552d70f332d963163af8f1023afbaeaf4311369ccd2e58caadcd06217393264de1d3325a4bdbe4b43dcc5d689d8e468f)
(b 107
(k 0x58c6eccc3265e16c675f2563fe66285ba19d67370e664f5e9d93913edd9ba0c788b985992325d63fc4193d4fd8dbf2333c8992b7e8a124227e5edd0feb92029d788b1142f10dd4f92141ad5b66683b8baa113a485baf1648b12564cf0e4e5064d405a1e6e28b8f91b1426aa162b25d64dc62a0c4e497b7506a526eb96fa143756a25ec57887d4bcb1bfdbe44c89d946ecd496a7419446d0edd6292b4fb25d6c125244db620dbe3acb1b7d024ec4b52fc38df2274191d8c44db7394e8398c52d885d7e47632d7339593358d72ad)
(k 0x2d44c95f2649aa14a19ec7587d62c908b2c4de21442cec26552132a9c5cbd06c526a3ad92b911e2aa9f12b4894a2753e85252ad769351fa6b913788a6a45d68f256ad589436d9132e4db698d725aed03aa7dae44d92b125a4e5fe69b6d8224c8b106b527c871075ca5c4192b08eb933833ae52e0d6b91644588b2d9c99ba462e52e67258c90e7390d350c1cdd4f84b2470708f2b43a146b87f2b896cad3e3750ec1199a199f25b212df0b4be56ad272b18cc96dfe58d732324165ab988cd570e5b1fe75f0e2ba5e8622c42a4c159451d75907c9ce4c97731264ece2a3519b996c49857b9a0e5e34c25a5c11885979550d325e64b7739985bee64c6be5b9597125b074e498b3e15ec72b91a3d8ab326a1f490accff6b82cdfa850b59cbcd8a2cc3753ec912d25b2142b14c1788b946424eb2f12564bd0afd12d95c2ddacf)))
(b 166
(b 81
(k 0xb3304598dd06ec7626d7608b312e10eb31cd0c6e9bca594b53a4cd49238e93b7ac4d92226d766ac4b994b588ad28a55491c748dc4d92214a5994ad7eb4c7e92f8d923e994b4989f3f68648c89cbee65fe56d7286123614ae4261d26f1598f310afd1fa46e9a46e3a27f8748e26d7106556c2588857e92395bc49797fb9945918fd11a93a5b7d5ec5056c762624454cbc5686f50b05e244c89ac4918b9ac88ee1e422c6b9978932c343a5bc444d62d36489314b50b0478ab5becb)
(k 0xdb0fa56450b749aae58af115e4e5860fb455cb7c5885ccf4f1678671669f172af62b5c628b1226c36e8a1bc572c922644c5ca7d4e618b165bd429dba44c1726f2328153b6c4e50623626c315e4753ec56f88ed0ca1943329bb132564ace65c837a15ba44d660f71d57b6c1cd3ec56b862a7c50e46af286b31ae3b865508c3d0d5f1d2325089f57ae5e2296cf2aacb142c313b1973f1a7432872f89ac5eac112f64913304a5a26d314e3d4ca3c63a2e852d9ef14992d2db830af1d89b2489b356220cb91138eb34418734ad925ca9c588a1b5d82b36d873287130a5b6d2faaa869f0564bcf62044bbd6869b1fa3367a95a8620e5e3f69693658b9093abb248eb7c898a1b78931735544e5adb226cd61896bc47ece4618c3ab9210dbb3acc69b3e871d12e97cad8aad))
(b 106
(b 191
(k 0x2a416ca6ad2e64ccde324b60fbb0b16466311e285be56a6c3184698c7a9844dc8c8e942c92da7c3395a41cd724258c9da6ddaf54fb3c2da322643fcf29f649e21bc4f96cab87d6f8c9969edb616c4fa6cb99654f8dd969ed62a71a64ec91cb5b66f8259232da3d8aaf0ea3ae5a1928f21d5a2c5da08e876d965102b51fe25acf42b2469875bd592b10d791992db4f8a115e572563ac8e4ae4648ced10a8d25987564c90b64723a96c8cae8f08e3256246a1c48c856b885648b9cac811121f75a7d8ab3)
(k 0x12d26a2ab2d162ad6595b1421b51f1b12b5510612b1ca3d6620586ad62bac488732aa83658815546ea95da4eda6f526a1ec3da9db62845295a8f2469b6585d09552bd44093d52ab586df1662cd3e2777944d621628f10a9f0b147abd8ad70db898db262cb30c8c955789ea2c5d62436389a7eca464ac8a564a4478867bc54a326aa9fab8f10cf789557ad64898f51eb132db267632458d9636c83b24bb670cf7a90764a945284e89d65d65e232dd627c2954e8526c488cf4f9bd935526a48c4fb26c6596763d475b2cdbacc4e5a4d43261ea73c441963246834786f0b6c948d36cb0f641d5e325234f852cd43ec1d06c36f90716a671023259e4acc6284e62aa9d41a7c298eb398b1c8d061dc39a0d3e8f256419074ad3e226d719295bad1eb31074f85720c5566a6347abd8b2f))
(k 0x2743dc8ced34c5c89a94d261268f41b143c65236eaa5ce563b572256db66a9c58895ac53e20489985550ce48d1f2b62acc948d713b3514d7a94ec95883bcad8acf0463259e0ec8987d628cc6496ce61ea73418918db9aa74a90f6285eac94d96326a5b0e74b12b64b3c30a0d264e4398a12c5925b2264e58a4ac47232729a93991a0d1ecb1521e50237c89889b6ec637e73851be26a836d89f62cb43990b10713b1b353a0c92d8df91d8e561d70b37d72c3))))),
(b 179
(b 113
(k 0xc116b8ba5fd715a3ec5bcf4219477daf52e2dc7724a42e2efb2730541e6c4f4a0c9464c36de51e5f23)
(b 122
(k 0x1cc52a0c6b91d408bf529ec1ce3e931be43dae11f632c72121e35c6ba4c449ec8e192ed47d7caf945b590b3eec723042a95ae8397adc6b93d788df075c8e633d05bb7e1e5ac5bd8e47352761ee5bdd43db24e2106a75297f1d9791d0f62bd1f5f25a58c47abe3af7a1b042c5265b88f16ec915edf18af16091d16edf18af1878c523af7728276c6b76bc5c9792fcd82da7c96a6ab7af896dbc4f6df634ec9e93db796397b96470d)
(b 120
(k 0x810a627df615d5ec51cb0d15f7d9ca1068957adc8d82babd6246d0a27457ac5821ca811025e636c520ecd0977db042beda25e7b7dac56e7d13baf89310aa521624cb2ed12f839230ee9f42b144989d3dac5de204589bc398835889f5e839b258a596086f0f6fb1da2ff5e93568fb11273089398ec408e60dd5e2054a830bdd7df624c7619a295033d15eb1419f45292507b8fd7c97c8df622452a0c97c8c2967af7399ad6f6316e16f2f579254b87325f362bc1cedab751cb58b7b1cbe46ff27a2049aac497b15823ec9712f7d8a53992f5792f9b0bcd5e5e2d4760132f14a83cc90b1528337d7d6f0f)
(b 114
(k 0x434514de4f616325e23bc858a18ea5c86823a5c4751e6f77d7c4b4e2bf49bb4648e524a675cb3d07bccabcff77ac43792713a23d7223b7557bb443435a7ebe127574b84bc85a4ebe6f47b95dec511d0db3306fafbb424e4e24d5e97778811bd8223aef1dec992af464823e5e47494a5e4ac9768732be14d2e46d06af2eab1883a8bedde25c41abdbeb7)
(b 112
(k 0x3055eb11ee0a6af4faf44f921a1a1b310ed7d95a10e862beb1182bd77c7ccb90d4f8fb3d8ad7b8a13ec8698d2e4bc3dbb57ea517e4352e17f7da5d1e3cc47c5c2988947858c96ba23dcaef06e3286d298478dcfb14cee2fcafa3ce6c14f8a127c9712e992862be5ec131b14578ad09f3e94c779dc2792f398894950f162ed0b177b94b68faf893bbdee3157e931263995a06f2f4783b4e6215ca8f2d87b0f65318c31512730f64bdca7d95f29a3e460fa530c66b0a68f24a3b6363bd22737b86515e31a5429ab429a3d2eb7)
(k 0x4bd172724ee522beba99bbc23d5eb725e5b83ea3cdec10de2643794cb9126a17785360891a8497242284e69f0a69386849a5c42c8c35bb439bac4b83aa5cc6498e62149d7e8919cdbe1cdd6a1126955b8a12162bdbe759237d82dd7ce6b70b6868d5bbefe14ede5aca8951c0983a6d7e5e6f25e571297787d23892885909c42dd34a6c34de7ba4d1ee5))))))
(b 147
(b 83
(k 0x1672a635d7f572dc3bf0e4f505ab88e881e0e6b87b197f23c6ba72b71af03afc7c659323151e2bc3b63a14f4e14f260b156c775e9706756866c74f65546bcc46bc7cb7871af5f2c68f8184bbb425ddac90a63951ec535ddf470bfc6cc90c9bf90d1e11d6e1af7f4b93d1b63f5fcec778ef2dc5b9f41dc3dae08f92bbd8a3bcb4951b3ac6cd2c6d717a2a31d768b3ac477bb5921f5ae23d8a5bc38ed057bbddacd29247dfa4b4aaa3ddac913d8f84eadcfa4761ed7af8ed1ae3d8d7588ed62bbc6da64294ed6dab57f2f)
(b 71
(k 0xb11322b42dc9460c0cef5895f40c50bbd7b1f11d7692f77a94468af1e64649d2eb71827693d23eeb11d988e7928ad9ecbd6220d6e294bd246b7107753590715e474b7d1e06205deb105eb063a2c65eb73e841cbcc187b5c648c123eef4f81f06f48a35575e90313a28502ef588ed26628367918a10e68d97c756ecd0af0fb2f6b86f75877266af87723e468126691c4c9196720b5f23b87999bd7a1bc668d7af8cd41cbc6699b08f636bc8d6ed924649c6fc8e7249c9c8d9a3c8e0658ca0c8e2e4f4a0941aac5c5f93146a83212824e45475f63207479892da490b50456b7e7b2397b6c8598235c60bae4a23b0511dadc9cddc8c9096b1bf792435540a3e89d1e0636d6f49c6f88332664ecf2389d1e2ecb)
(b 203
(k 0x10b17ac10bd9889d90a26485131aeb79d89712d56b2c6f336b79395916b3517a2c5d71d8fc0c5f88111ec518a832fcae2c429b149d96799a3cde25c8db5c4bb244ba66cd5bbbc58daea3811f1b779be66d9)
(k 0x972be40ef6506d71f07e49ed65ac92adc47b66cf231c32463bebe6fb58af9bdb2ab8b2d9c59eab5f5bcec25eae2beb71f92312337bbc5bc96cf331b235ced1b2bd141988d7aab6c23ddec5378c52c66f4f93d1af070c98389b35d7c3363a6b9bc6b8d783a0c8f9b68f5bcbc8291dd78bfab941af8b3ab46596360dac4fb645788345963e9adcc38cb4c465ce6ceafa3e465ac3787c5f95cb7938c91b223d8b231b2bf1ae21f256c8df3651e6f0c9478de5f88f08f21d8e469f08e14cde35d06b797816dd75706f47d9c538cb478bd6c8b1bbd6e59e0a366deafc8c2b951b58a15bc9c9c865c0eb223acb1578ec9462bbdd6506431f18a3664635d063157e2fc3f5dec524abd23a43daeb11deed378d71ae811b63bdae6f2ae3aea2c547d3e58d5f2fe6f20e8311a8f5bcbc678b))))
(b 187
(b 83
(k 0x3fc6bc5c64c0ce9823ab8cd1d89cc768eb72722aeff11c344b894b7dca8b8df11247b956e2dcb903bc7486ae4de8f236df7787391c768ad29a1a971da0e6ed8eadc8e8b9928b7878431636d08a4772a3d923bc5bc3c0df1d11b37b15de3161ae525e2e5de1bd03192b78ebb59a3fc531fe25e1a8523a23a237fab497881b69659caddaf5f13a2857235d03428cd4c88eb6d5abf)
(b 59
(k 0x1bc78a7c1bddeb118230491cc473c4d621631d52b247f8b9102c158b5c6b9174c883106226e73bcbc6bc8487abceb60b6c48ed62fe86294a120ca1abc5fa7d0a5aca62e5325ac50d5c4bd0c64cbd82c51822fc5fa6c4d9bd623fd8a2bc19a6c62e469f2190f15f5f17323b5b64225cacd8a3eee460cc6fefd063b448b352e25c7eb7c6fb04b68efa3b3426e42d740862c66271139b09cd6c4f233986112ec935cd937d3ab7)
(b 191
(k 0x1ac62a3cb5adc6b91e6f3362c5926285e9ae9b3786bb053e1928f1ae7588f57c756e97)
(k 0x15caba3cbf89f121629bd1f5f0ae3fc9cd9c3053f6f47c8c478b3a6cb5a3cde21b6b919cc6c8c518a8faf8ae29491a040f8a1386ff13c748f5ba0c23db211f1d20d2e23c398ef1db2f4359a23d8a11db3a3db35f0d929c8cbf378971b225d8b5f07e3151e1bdb2734f88f0ffb6869246ff12ebd17b474086ca6d3a474326676d4794c40864cbc99c76be51e46735b90f21a970ae5bc6cd9e462f462a0d7f0b1668aae8db68faf92118a735f9bcaf90d4b842afc648c923a8518a8f21d7ce69f1ae2063a478831fe3fc4baf63a8112e9d2a37f26626d2e8f2996f23b5f48ce6b7c58cc3b9395b89faf847b043b90d47d7cde3245ec3464add2e3648eadc2df3e6f27ab58df35e1b232fce62fc6cb146b8c5778c5868996c9bc66a7a36e4275add075b))))
(b 83
(b 203
(k 0x3148fb5caf8e632c23d971f12f438291d48465badca28485ebc6bafcf793c0ca388316ed74d88ed060a2843d8c55ba5dca41476dac66b9458b5e4eef24f0d)
(k 0xc535c8292d2ff318ec0c3ae521cb2925b6725b551af3d8ebbc3959a1927b968e594c5c3985fa6c65c160625a9b17ec915ed777c7c4b8db1daa158c6bc5c769afb1bbeae2aef75bc9cb19dba3877d1c6dbdd361ec57a5cf79391d2fe0b4328243ced6488791d9a2e45bc745bc4dae2948fc3c278b73eb5c2870ecb4d84f2c643f0e5b192f71aebf5789ec748b8238d79ec74b78727a4765208eb789d7c43daef77288ecf46bbdc4f6c6bf93cbcab8fd14516efdafb248b8b711e4f56e4715a6faf9ee45d7edb97a8e0ec3e95cafa3c9086bc852f471de40d7f1f19a35c87b375e18a7d5f887b25ef2f5786ecafd9d2e35def2124223e2e6bc66a3c3313204c7e8151e6faf8839bc62a3c35e4baf418d77bcbdca664a3d450f15e206819c972bf07d5b89d64bde4f6b))
(b 75
(b 203
(k 0x4f46d847b95970318aef3649ea5a36e42b721a21b39c581fadc37b18b189c50c35365ac658ef62a3c3b9679c8c583c35ca59c62b660b231b23671609d3623b9b1b323b18d728ecb272c13bc62b660b1f1ae37cd75b8d707e5d6d6cb07eb7818c518ad7778cb1be6b8e765c8e1b27)
(k 0xf31396d887b6c6ba965e282db8f9cc5551aaf15a31475ac4de15a9d658735bc9c97842db72f0dec62dc37b6c4eb2e4e15c85d8c62c1d47728db04e9b5b72f1b71f1396d8dc869679c8d713ac515ccb97b94758236583f2c32f6dc9f163327235f2f38731a392f2470713160d1dca3b43f65f9b20e18bb797b949194116f39cd8ef2bc9f16631ae43d4a2dc58b5c1bb648789ee6c8f898d733721a381fd8da391b6d5e35c8189d898c12944eac5ae2269d6689d65cbc30481c8440c5db644d9747728ef0af58b5c71e0645ecedb1254346dd9f36cb1de2dc5bc3dae27a4f6172f2ab036d84eb6c97bace565e8e4e7b))
(k 0x919235eb6c6f98a6badc5b8db0c9afade4617ac18f8ed1aeb793c0c5b86f19f60add9a2dc529f5ae2fc41e46b716e8f62bbc5b8a56d87d6b8a6e658a37c6db046fa678737850ce6bf0d105afa8e2fe66d9))))))⟩⟩,
⟨⟨(b 183
(b 121
(k 0x1ac2da7c4dadc050c92d8c911e3ed5abd1acae4dc648bd7d8bd8296c759929b4fd0cbf83aaf53b17a2f52e9fb28bd0b72c6bd96a5c7dcde860b69f0b923adc96af6e64b2c6162132ca9f0db57dccb65244d85b57cb66e59ce75257e7b)
(b 113
(k 0xc904b64d8c77bec56891629c771c143d84b7187b779a3868fb047633168787143649ce2aa73cbc5ec352bb19f7732ce4b49cc349087e0b4b2be5cc96d7df60c5af96e0a57e72719873a64b4b7058691c7795f829059f8fbb396726e5ebf)
(b 110
(k 0x3247687315564a3ec23f47e8fb8da3efeef2c644d6e55457e1cb64ee972f2764153b7ac342d88f978b94bec63d464a3c5b9ac5fe3634e1a4b447c4d8303eb99792e762e5f7731ae35c9a96d824e4aae4c64adc23ac916285478aad7c3e2bd2f7f15f6b77857b25c616c664b657dce5e6330e2382de42cc96c87b19392c64d5831d2e55e0b72f1a60b6c960c745bae5f61c7afa5cbfd2e0b43053a18f70ae5b4797fd98b702dadc975f34f0db193f57caf96e0b2b)
(k 0x27c26c39bee72b71ee3dd3e26d6ec104bcd58247573568b516e977e9739d9eebd12e5bc5e83dcb55b2f38d7e4bc5fcd489b9c25a5c3dae6ad1e22b43da75d647412f1e975ecb47390d3187396c973b60b6ca19da58c7ac4d622f4b1c4c1ed622f4ea1ed5a58c96cc48e847a6c9796af45eb6c474f20fbb53f436092f28625e5b50c963f444bdcf6bd04baf4ae2f4f6b1778af256db25639ca1cadfa5adeebd7182ddcc4f8975e93b552963042dbb53e1ed7a4ecb1a776d41562f517ab92e72b8691d2c65ecb49d91d9093b7f8c10ea915ebbc959ee85b8c2d85bb19679dc349d963b981fa58a1dccd3913afd8c73cecb6226610b69d5fcbd6ec91823ec4b8977785b86bf4aacecaabdd7a16c9797c7e89131bec3dc14872733b588fd2e62fdfa7bd8c52949569377ebec778f7359671fba32277325ced6ed3))))
(b 191
(b 113
(k 0xeb22e4154275d7c648ebaf87ca292bbb91f1932f1456490d7588ec647df6414648e32568ba7e0b3f33efb1de4b60a23c6ba747db4e2e0dc4791d77a7cb292fc6cb59363af8e711f7ab24c7ecc9a92d86d8c6ee5a2a32d47fae27e1b050a23265a3253e325db77a589b20edb5642f9074f89f4d9634789b868a6c1dc64b5dec939c44d7a26e3a44c4b51f452271d6488eab5b6274629631d7dc5f0e5b0913f95f0d38763d26192ad0bf2f122ef4f85b0c92df1cb9ddc69c1483becf666c488b71bd8d05459171927505b4e8f69122e5727d36bf)
(b 110
(k 0x122f51ae324ae21c8e2bd7e21c5cbec2babd2eef1636bc345f97f4badc5f9674b92b57b8c1c6af2b825a3cb194b82a4c1fd92a1086a1d92eb238f50ce3b1a76323c931f6b730e21ac91d8f5b19c68711e23ad3778d3868f57195d2e24d7e8b25657c476bf63259519d91d11f2b5791d23a9f828db12ef323ac90854f8476bf2b25d8c798d7758976d92d0ff96bd4b1c75933b0d34b8b9a3d92fb22e14d2e1831d1828f64abc5c6be1a68f8b8c92bf2b35b2d7792b71c16f22bc978b7242c17a9790575eb063ac97692b19baf842b274e9f23a25dd627c57e568f6492c6b8d37e8ef35dd61943f84f975de3fd82f51737a92dafa3d933b0c1699398b8c164bec4b88f6488f8b8d7325de4adc6afae8fd1831d19223ac94f8970ce9f1d6305928f25d8c698d71af17192c18e89f83bec4984b0b91723a5747abf0e5b)
(b 118
(k 0x47c6b93d102d727a52e5379232524bb5d4282dc7cbcca4ea5e63afd1f61229d7e8911fae764c4c0fa947e8577d91d0f90528c28abd7e1d448a5c2bcdc738579b889b257f1723a07cae15d7e4a52efd358d723ac91394b8916bc148c93d8ebec61df6b9ab47991d7d94b82c7c8e939c989cc76c247490b5e7a506273b1ae4fd694095d4888991d42c5dce52e52fd2daf48f84fa5c4ec7e2661c5057b178e9178c85944d1d7eb6c2e6524dc1614d7e4744fafcf647461e3e19cc3c7c215929f1bd8c759fa47592325ae3acc9ae8fd23ac9a0cec7263a4a47ec770e1923f50b1dae951a0becafa5252e3e15abd8ec14b6b1)
(b 112
(b 55
(b 101
(k 0x970f560a7c3a8ed7392c79894e7c9fcb5fa8e8bbd2c42a5ca5a7efe2e6e71feb147a6c8e92dba92bac941a5858c5c6dcb65e244a0af32d1631790a3f632be8e82fcac2fd8d3a214aec4c3fef32d7392f13abd2c51f3b)
(k 0x1292ce1c52e1c70efd0e2ad11d779077194b6ca44449293089310b0d23aef489ce23d1d60a7c7a83c8e2ed9489f5090d10776b648ebbd22574aa91d7ede424c96e373847cec751611b2912b82b3a92c25875969638f9ec8387f119131e8652ca791d4ae1e442cedea9f60af46b65a484ad07b96b063a1232d26ae307596b04969212272f4fab60e4b44bab49f4e87b17f2f23a1ee5ac173b6c414fe2151e4ec60973569fcd90ba3fe5a1747a054c3dcd5a8f2b98707fafc7c0468fb1dccf63646c90777a444791d7da0aad498898e49dbd51d24223e7661c77982f51adb4839132bb2f738eb8e9844edce2429d2272fb1d041def5a5c14e191daf979b9cad3eb1))
(k 0x24abc4382757a6c57a2c0c1579ed7a26d625717a12c4fbec6d8bd25aed83abcf61f22e1fc3dadcb18d669276939787b15ab150806e693dadcc78f6b1908ad22dd636c43ac4bbade964710e2bc9da4db23f56e1749d848a3cc15e95c58a1c4786b0ea5f5e97942add3643443a4cb1add161ac359297f926b70c12b8f51da9135af420ed935b6c963bc9bb0ed94fa5c3d8ad1d9ce5288d2c641cae6b1227b5e84d8f7630f72b5b8b71ac609ed3ebf))
(b 122
(k 0x2d420522ad0f2b713a2bcb1a5cd625a5e5d689b9c4b917c3c74b6d90875e8b1758879b9171598b8ec8b91d5787c473d8a5c5c4f9e2485d65565a64cafd8e3a2ef2b8cde4738e715a2753fad2f897aa8bd5bd0458e3aed23a2766a555ce39c73ab6e612d1323ad78b84f89f9adfe3f872db046091722efd41cb787b0f6bdbc85ec5f0f1d0976bcad0216ebd182d70f62f56efd10549916146bd3dab5cebf)
(k 0x1273d1deeb3c427363799f658d36b70752d8854f84f93620b1f3dbad62c10e204c9ae2ee74b8ad139132e79e8b1788fd8988f8ec5d225a8aa879c5caabad3e3ed0a5b60af42d84d8d77d96d6212f1d5b84eabc489074755e1f0b9578af1f61f2b9630ae9dac64b0b948abc2bbed2e6b1224744b5da91b19872e64b5ddd6305313f4c389f60c755e5cc3ae3a1d6931ae5773e1df62ff1f11f4995c73a7e0a5b5e875e3c7d9ec2f8373187f49a6c4b8ddbed263f461d5e57359631fafb23aaf3daf47d9634dadd7ed9))))))
(b 87
(b 215
(k 0xb70bd8982596dd6c10b617ac10b95ec5e3e16c3dafcb797b5c9b82baf4f7478851c71f4dd6e2dc31ced378687b0b15b8bd2596c2156ebf97b242dcce4bc9798c9b8f531b24b618c75b6c50add7ed916e32435d3a6916ebd3ae5e2dc47cbc5e92f6492cb6cb)
(k 0xe316e11e7b5ec5c47873ac57f2f1ea1ec47a4c49adec216e971070a57ba3efe16d6f3f11f3b7789b9ec47a7c24d1eb10ff3185f49ade2e6ec47a4c7b0be9b94b2dadc49ac65ec92963245fa4c5f9ee2e56c5b893dd96c608b773afe5edb0f5dd9bb4f8af3d94b13e05cdc2156e97648930be1fa9dcdadd7ed91465de5e12c8bc7c47d2cbb9c749cbcb6cb2fe2f5ae59d7e47c8faffa632c15fbf2f0ea086b72fb648b8b1296b730ed92770d0b1c39878fcbd922dc58b657e1931f23eb71928f6596d2636c86af464adc2f8f647db215c9d8bc58c7c3256e9f97afeb763))
(b 79
(k 0x61c62cdc1ce1a2be3e15c3ce967397e7c4e636c38c51556492d65c34418d332423b6ce6b7a5833b144e58a5708e7f873cdadc1cd06cb97ddc2dd264f61a436620fc7184292d9224d970d9692d16e4b6b6324f6ef192e30f62dc324f72127b2dd1c5e7e32c7ab4c4987b18a8fc989317ed35bc5e3e45c17d3acb08f2aaf525907b9b245b89323e2e6e6b764825d6c44c97736291ca0836d6e4b6288f22e45c97730e75b65a0cad8735b839adcdb3d89d49afe5f63)
(b 181
(k 0x47c6db048ba3ec91fa36d8211b2d64dcc8b87ea4db257c759176bb6d824b51f11e4c53e8fe1ca28fda0dcd9245c96b6cac8db8b97373a4496a3e24c56c7f0e23f7bb9b25965b15a44c857e8fd528d31d6db6084eb6c4b65a0c5887da0458bf5ae15a73256bd698ef12b2fadd92594c1cb5170d996bf47ecadb65dc6d931779cd96bf)
(k 0x48496b048eb2c9c9392b71dcdafc9699323b3d8b8cb34f2dcbd7c69858c7592f727234d823246da0c41dfc4e5a614ab7418b71963247eb4d6e232dddee62f45eb5c5e8dba4b4c7795a2f65a35e2ecb25a7195126223869558bb26be35c39b2c77ce439b8c176ab170e6b75f8bd17ad30a55e9775bb25ef2b13f69898d444aea33db589d182245962bcb5a457ad71fa5fd6e1fa375898726af75eb4c2c68a958bf9fb262e182bd14ab714a2dd6261cbf5eb4c35d222457a22691699d6cb9c8b70bd9cdcc6483532f055e90758afdb31f)))))),
(b 140
(b 112
(k 0xb2add1d27f1f4ad291864ae523043968e8f2e46a89d6193558c76cea11664a44da7491d1d1e2232d5c8b3958df424594db2d8eabcab955da97123a13347e4d653a4b49692da7b06ca09b60a76f25749ac744d891b671230491b66f32d58a52bd28226c609d44ede4275b660d946c9726eac65a53e5208fa3b96574b30a5644c92b56b6f1a277b523aa1448992c22676aa4a44a7a844889b36b2359b6d3a4748ea844c9414eb6ef24ac47826d229d6d98711f2b72d8c488915c94d95cec95a86392db2eb41b793b4b4b1d06f31d588dd177a6cae5321)
(b 122
(k 0x26a853424d26a614642b55e09ab5d1eaf0915794f61348479193491915a576aabc47ace9e1ac36ace56c5121588917c85987347a455a28495ab4b1518a15bb2c3994351943146b94d9216eafc568468d49d87546a3c5c975878b3c8c596473f4ad1ee517215b3f47a6c2351ea325627e578c9432b27b3aacd5e4742752216723a795c9f89d2c74f9b91d919ec23e8e2e63a8d11d9191972cadf2c125a1951a5e4fa122c58c93b243374e4518f72b2e55a25688cb43dae68b26a091a5adec69b142484aab2c8d3ac3)
(b 120
(k 0x11f1235d223352933d13d908ab2e59e2f224633211569f058c8c9fcad1eaf162b7628b91dc26e465646aaf60b94b2911157aca467a4066a1ec67d8cbbaace595c142be0227b395c959232bd11f3d4888f11f3d122bd2bd622bc26d7b5515eb760c744ad8a4e4b29599fc7c8ccdc8ccad5e19957b05373331d08f37cae7b0f)
(b 124
(k 0x11d15ebd17a1431d57b0411e7f82935142bd8e8b96e8931562528f5796f3572b148f91f8789d136ab828b709ac123aad72b2c8c8ab2570f548af6090f4e95a195722ac60c757ac3)
(b 110
(k 0x13517a2b5aab9042a46324657a33d3a4ec2bb555e3546cc8d871d16650d162b48eb3c3e850d3e86d9558ad2f5ab052c62577555a12474fa256ab8cc3c7c8b28db1d2e50a51db55444794f36ca4fa15e6d256a916e2876115f4f15f2b478af21eab44895aad728515653c9ac7442246b219495a4696958c92906d55cb48c93996aca692e495921968c1a1c755ae5)
(k 0x2135710f4e8ad72be4918a3828ad7292361a84aa8a1a3e3abd0f62e51d9a8af8c91d1724b63b35155b6a0a4f63b19429471431d27a48c5ccb44b55f1d08e8c9692d8e9e48e8b927b1dbaced1a20494a3c84ae4579377c8910ea8f9ec755a2ac48cec9ba9e26e7a61c757ad512a186475691d23b1923aad4d50a13495c64488896193f4da7420522ad7c89b1364fc4ecb5230515a30c50e5a9baac757acf13a286ab11f55a460a25a4eec71d03d88d3ab563ab32ad5e4b49d93b39b54b1aac9691d9dc8d86d9))))))
(b 120
(b 188
(k 0x2af3b156215722aeb78ea346091d7d8b772c4c5799e3059a334479d4855c8b323f0f3ec4790a2e5aae55b90f3ed9699136305221bcfa2ce86478770955fd94958d2d317e65a45f624482b745b8c137cadca1ec5593915f63b2c7e1e1b484a746ca442bd3a23d222cc45adda6755c890b051319e2cdb25f12226d82dd28650db247a2c4589b4e95eb78eac4668d52369b888b3699220d24ad22b30dd8f857a3c2451f21b1a6c245b247ccda451eab0d221522d511e5dd569ad0e0a2a4e72577715224ec624cda1f55e73b4c558753688fa3dce48d32917d91b236d31514292ae715e33d0acd1a62bcdab11aa2cd5e2c4ab85bc9a3d36c1136166d915e8f4a8ad2a2696451b42a463abd)
(b 164
(k 0x1471f739159729393985bd545bb95573b30658c5891ba8af4569095bb4cff9d8bd4e4b1d5cff9bc747d8a1d463a13a9116e2dd56e5137a2967a1c755e28efb2871d69c8c4e891a3d622c69e2de7653c2c5933b1373711a2c623438e860a74bcd3c4e8dd888b38eac5b60eac12dc9b937c1ac5cb21)
(k 0x72cac4adcb5d25648490a169a4ad2b6115d9095d91857d352315ee595b6caa965aeaf46d9555e8c51335516547c6eba2c49db2a51e8b1b14357b6e9b3528a4ac87d24808b98dd14a483aa3e37356291b5eb7c2f6862b5432f69e2f656276d50d22346ab324c91bfc06a9b47abc1748ab7123a2921a189528a326764868645ce8d326eff16e4ed1e61cd9ace87212e94316590accd546b16c2424a8d0c9d84dced3f970d99b9519dd3cba979a8cac9d85bcdd43b093724343a783dace56dbaa9552564e64623447ac67775257590a8a356ed31479c86aa3c2af07519d92b51646bd3fe371d)))
(b 124
(b 104
(k 0x4fc2bcb74317f090fe5b8fb2866b4fb744fd965791d15f2b6d87fb6572129aade46cabc6cae48e92d95b6e12a315a4eb0c3d89d8ec8c4757e30473d544eb6c8ec6d92325ba46ca5911a1c14a3bec2de464f6871d6589d1cea361a6c1fd8a4b67a284448753151eaf26e3a314609f2d37d8d91b3892564f6871d34e0a2246c92b3d9fc3d87560c745ca8d86ab)
(b 110
(k 0x11d11d57a2c6088128e48e3aa110aa5a3ca2ae56e2dc5bc748cae49683a913474a66a52c4495c31a368a15e328f57b947c8b912b47b953e1a634e32e55bb748e8a9474578dd5bcacb97283e5131d91b0c8e961143672534b252f923e23ea253e527d2ee3663a9da2842c7c52c949f4c89768ee529f1d34e6a29e9334c8e98727881b890fa2d8632ab)
(k 0x3bab4b70fa2ac91b9e8ac31423264614556cf63a0ff1833d4d9a71d5b8c14b48ec8d87130c92969b6089b28b1d28a2e5a6e5252c95b896a043ca644f5569a97455a34c961c6c5790f6991d23a7d23a544d93ecd48d2b58234c4dc74aa9a6e55b92d15a2b5cb3f11d4dc7c56c8d964f422557351128d252226aa2ae8aa911acd0fa8eb662268aad15a48e8a48e3a9d61be48e946235365c87b1194bb94a36688d648af6c873136c9232c1142d35b8275426929630ef94dab596102a323b2b126b95f8a325aad1272b39c8cae4459734d8e791a7586db)))
(b 112
(b 164
(k 0x12d276213652cb1b16323a3b6c9094316661d8ca08cb4d89b61cb4a0869d06c7236da74569423fd66484b1aaf371feb1ced4328a848abd3e768f6dc745894714190cfc5ecddb6dd2822768a55c60d9cd32762de6eff8e8db09b3eac4b7965a78e3c4484d3e86162d5223632d74f9f89f2c2d59da3c268b316685a29439dade42e7)
(k 0x34cb694d69b144e94d14d91a3e8e23e8f6e94d17ac31f7432bae595b6c668bade4d3739622af1f2c22c72128eff28f85a2c8c73e8248726514135ab636c8a10cf632cae5167b1a6eaf372aa5e58611f79a795d58848d7453d5c26d6345b0cec6196f30e462ddcb2b0b219991a6d1e2c54234cbd17b450d6276c32159d0db62dc486f36114211ed59d85bc8e6e4665616547ace86db6293b276b70b19d89dac68adb8dc74b28bd629474ae3626e50ec31d1f72b18a5555a4752a4acc2c757b79236426aa48c235b3372cf438e8b36ed9495891c75fe4ac26d1e8d57848e9f1d2472b5ec645069e55c50b6491a868f059c2994598a1e14cabd8e97917ab3958b310e8f6eac495b3a334669744a94bb1e748db089512aff26a4479226ef248ecb21c28c3167431668b19646a6d09aa8a18913dacc5ba6cc35ea75b72d))
(b 104
(b 164
(k 0x514b7c8473b8c554da50c55c6d2369bec848a7c25aa66c9e9349ed0cd4b35362c67948d865449dc8448df6b1951a1abda71d0d5a89453d851b54478af4e9ee5a34c5189fe6d1ed51576a9218496b9f83aace467ba789187bc1acc47a6c5051ed511dbaa8d6235473c8d864e44d9936acecb9cfc8ec8e36db)
(b 172
(b 122
(k 0xd916eb3444a7941bc955a8cac2de6e2c6769b139bd93588859a5ad925a30f07571595983d50e4cb3979d08b7b29a65e563639b8b129e1cc8da3f435729e546aa54637939db54a792d51979554a8c6e762dc5455ea395c243d9634794f1b3ad13aa15999329e8f4d87b13ad96191b2c72b5bc8caa89d9691e162d9509230ea4e9ec60cac438aac14f74f07b3aac5662fd36444b12c72b53dbb43)
(k 0x47c4d9ec58b5426e5a53e8b2330a2c6de4deca2be33431634d428785abd756250eca3931f0db4316365a286acec5d6f3a10ff9bd94353759da5751aa8b3256cf09a6e88f19e23e77636caac23e764ef269b26e53f06336f63064d0af2691f1fb18cd03966d5e76d52ce594b3d7e4273e8a12a4d5146cdd6a32313661c9de042870b99ab9992fb859c895a88c8d8e8b439eb9c2ce7a47df6579371f73b242546762e66f8315a0aeae4f53b6c8a8cac56cf56f63558b3444668b35ccdd3b6a93d1f73b1219ecae123e43ed66d915e6a93b59ade462f2b90ad9e93d358dd3ed8c39eab51121c2a322728ccf6da3044ab9eaa7cace86d3))
(k 0x51451e7a27a2bb2936a15f6d338c28d7248e8e9592328f352232b4a8a7d0c6a94fa1d54accae5adb)))
(k 0x51c428fb50cb42765a18ae530c47965918a3c065b755793b28f2d7f84eb044b6f2b2d3c96b0ca78cb2163ab190b6c4893a3ec4eb6e4232c72d0c72b34589438497991bee3ad3))))))⟩,
⟨(b 101
(b 179
(k 0xf514b77c6416fa09caf96f8c5296df77a4b0725a4f52d1799ca4b97b18ed2d6e54967e5acff24b9327292d8e6e1df6b8fc2c665de474b1c85926fa9717)
(b 207
(k 0x2e452b7ccd1aa2b5b66fbe462b8c52856be5b62e58a1e456a95bf391924759a71c946f965788b2a447ad0437e72e5a48b38f86dbc472b7e7a4748eb264b171be37d02334db37c36cbcd066276a4a651be6d9ce3a3b436ddb1f2762b5b73d21647e3b25738eb4ec0c648211836509a897c99b9288b19aa50b2b50f952b7c598b381a4a71b25ce2d4928e760b54b5b25ea28303244c51ca1234144879598b38bb6c4db7d3b13141172e56f866b0449c7b6fd0452dbee57c8e71d6db11acd07d60b7c90a82c98184facc285eed50918eb244c54a60b7dde3046da44ef1926fb95c61eca0cc464c7462b964b07)
(b 235
(k 0x1392731d1e2575ea325412735d8e93d27b1d1bef52734b728ff92c5c488df7a93d316f39c9ce4e439df33d939252a33d24ac1cfc9ed6e3b0b242484adcccb2cfdf2928d522ec97a8df10b6dbe464b8c8ec95cf131b637cacb6c4944eace273b1db27738ed1db372763267f1b2a3258ec0ca085bb78df206db396b24dc47e0692cfe3a50481cdc72d6c7c95b81d2c9b94b9edae4f07)
(k 0x56d4b1aa4ec96192b329a66a5d9c45e764ee969f139b38bb1feb32d733ad9ec6f90b5bdce3ae0e0b3b7cee3a8322e106396eadf1beff0f1649bf1744dea2cc9124af71663249ea946da7682494b37b923130c9598c992c5cc59172676548c2dce3bc6fbc477c6c6a8ad6dc0c5c8e56d8a56fc2e7216d5f1922d8c97795f72bacaf95bb7af65967e47e97590ebe7ad64e6f661cc3cdc969ef6fad9652f6e5af89f244928a172ad76f28277c7e9731282396b62c38f10372eee963dc305beef38ed72783927267832675f1fe46f9f6f081b06ce73e7e5bc37d4b6722e8fcfc7693f728df52f0cd64fd5f1be294dfe7dbd0639445e427fb2448b556642e678b20e0f5999a79fc4d077ca722855d1b741142e58b9794ec9d8f98f8a18dd9c6dcde077b1fe267133fdf237cff9c97b2de831b6b381d6e3a73))))
(b 211
(b 61
(k 0x193070cb75c2c829259cb044edce8f94d394f524e3d5221edee14b4ea9dcadf838489655b50aad18a3959aa51da395b6b514a22452ab5ca2256adf8592b41e322cc6fc9d1f2de37e4f0718af51962d5aa47c59af5b62d5bee789be48c8cd37c7ab151f8585eb24938b39db9e2622c459fc37e7a3269615a7b85a4420dbee583b8c8991f649be42d9a3ac85b6cdf9c89127b0528236c59b25ee6f8529acb39dc4cc3993a8859d667e36ec6a5c7dce2e7412e63e6caad1ce395b6f70bacc68229dcadf2c61fdd71f83c0c928cb4e89cb6eca3247c8b3b6cf6325162f5aab324ec1488df0d63c5eb3b0bd89d1527a08cd16389b25ee37c53ae49fcac1433f60bd5cb17)
(b 71
(b 166
(k 0xf549c939036d87bb6ef2810e6325ea40dced51563965628adf7a9cef91067b96355927515ce325eb131231f)
(k 0x20edb1f367354336163d6264dc67c9e0e19b0b1ab07e38bc36e2622691839ea73a0c7795e7f93920eef9391322631272e52ceefc993f1b6911b67f1aaef5989cc2e67731920e77cc2c98c1c7ac4d5a216db38cef41d24729396090716fa0c4c6dc2df241c6a8e7899f36508193dce06272bd15a539970777aec3c87cc1441cc60e4c4515f313a093144c89b045695352814e0aad838ab89be439e264c60f034882bd4b07107131c73914a2be7e5bc1e6de17d1a55d460e2aca7c1e26f90ab8996383c0dca3e47acc453a951915a1554a2de8398c1ddedf1ce3be1627f072b23bec703758eb4e47187ca9483bbea30b2a65660e58e7303988ef54c6fd254130f3d1be355df3930f3382c7cb186d91f6fc0c64bbc3360653dbef9838b341c50592a2b9d251822ceab6f8db73be626f7))
(b 51
(k 0xb91beaf17217a9d3f95eed1f21c70764acc6f8c527adf1bf05173179c8b93a6a732485b7dea3e44391311af95395edf1f2f729a20dc6c5839172773f95b94628eb166ef398f915aeb15a21d66ef839175c913206c90f781ab456badce2c4608c54a8ef588b94c9fc45d1aaf22ea77ab54468f9358ad122c1418f51ca7f8c17aa0c2c81b9f81f7a9fe730797c9ad4e22489b0424d4c64a447c8a76088d56b9441d823951aef3baec608ef438bb3b8ad20e7d2bc3e9dc77b3ce3628910fa106f9538b3a14ee3155ee51120b2731ea83538bd0fb51438890fa4920eef3bb05beab)
(k 0xd519b191aa669cf0b19b130db106ad16abb14ac51ea5a832a9dcadf8585d1969116af50b59d8cb5d8a56fb9e2642cbd3d46287f56bac3b8f7448496589129ea772b7e0ef9062bd4a8b7e0e1cebb18af549626c127259462a746a8736f837d4a7362ce45c93162848a2ce56fbd4cccae1627aa53e4a7b147fcae3215acb0cb5d88b6fa9429d7629dbf310a75296610ab372b1450a962b450b050657c54a0d66d583bbc3ae2636e722450513f5d8993585da26c64ed6713738d514258e6e9faec528f9669b6f72821adf254662df83c0c448c9598916086fbd5ca4f55f0bb67292c51ea4f5cf13ae87f3bc788df7cb965258c2ed9c5e88b4ec4d9717))))
(b 71
(b 231
(b 179
(k 0x1170cb79bbc37dde3364aa524a37ede11d9fb7c83bde9ef930642ec63e6a71f)
(k 0x53c33b947791d7cd948eaec44dc74911d9e927b1abe4767e28473dcc8ea0e9f1711fa29059c95fb98c929b1d20739b390723e6fc766e68d1f2bf7327a4ce3a40e736720e37e3b370f9072f3391f24f62f1d083b6e7f2727a7a90b9c93d14adf8ed9c45e3b3723a45d931f2b875b041acfecf26621c60a9cb38af9fa0dca2069fb063adf55dec8185b658c16d88bcf48eaf5be324b28db7b9bf0324a4954f5e8a7c75b71717a23b176691727b036d8bd15f1b22f3d6fa06ce17aef292cd10760b7d4a58c99dbc92953b0963b9cfc8e91722edf9e8f5a4d9ca49be52485a76c63dc9fb6c9fb7e3a40c99b7dce4fdeb4f7c91d117b3d8c40d5b4f243492f249eca55871d3e0e7a92522e494cec13e63b3f24e37e9f330e564a4a19dc681cde2623aa4d9c6fcfc739330b73f8ed4c56a6e4767e9cd8e3f9b))
(b 166
(k 0x29f8324a4b45ed469e3be7b631921de8319239d074fb794f14f42c74798851b626daabd8ed9c5988941dbe7e49c474c4cb69e92d9c9c855c4e7e5046d8bd739032da7de49f8a8a469f6f1be42db60af1d5e8df73cf6c79b0c933aba3243263b795993d24f6316389cfe82225632363d6266667b6772dec508bd6d91d2b25e6c73f0dfb7d3df260e3f2b)
(k 0xdf36f1f46c6dc1c8f85ec75ce1d642d5ae76a82ee16e717a176bd89bad9639c5154da0c4c9692d5ec2c858a15ec7456bddb641c3dd7b1d12db18838ec2d9a2c77520a20b7bb796f29e13b1e5c53d3642ec642d1309dbac74a0c1ef63954195cfc8390599a2c42dca5b683292c627f2b83bddbef927e25a7fb18ad23ac11ced53348390756b273658c66be6572509ebe61641e26464488ed989ea4c59254d7b0b0bdb0c4e5a3d69242c326c29120b410ff538f905263532334115641b95bee325637c6a8f96fc743563f390f9bdcae0a33c4ad963563ebd17a4fe56cd14a29672df859bb0d52a9635ddcc64d246abdc3c8bdc15f25be62df2a6c397b9fc7e0eef)))
(k 0x37c8ec7d071e626e0a16789af50a7591319e334668d67e334fa195670b56c944963e1be37d7b058384957ae78996737c2d5eac547e16e327a37d7a38e727a9730b76f9592524a2ed9c679bea51971f2922e64a59b161628420d978b24e284aa1ad7a575495370641696a518254c5b72a4a49e96c50cb75c7e0eef0f76d92b8e83caf464a848ed943cbdef223a47e56c911d898f16291d6dde566594cdc4c95bbd9632466a7a476ce4f696bd3130b928df24250c7442ae464bd5cb171966f8df1d66f8bd6da067232c65bb436ccb8f94b3d277250df7598ba292149677137388108160cdd252761d6c12d93fb3c7e3a2b33717b7919b9fc4c75a949f9535ec7c8fd2e0f03)))),
⟨(b 168
(b 172
(k 0x2b4228214a8b79ab143e93d87c7cb29655692b4cce1d0ca3ade5a26eae2463edb0d96a8d511f23cb96ecd1b653da629f3350d3e1b29f4ac3ecceae2a653eaf3718fc3d0c59cad8a48c51e67312575926e4ae877924625c53d2f33989332af3714627d3743bc933acb34998cd266d9989370af42d0ef2ed96891d14c1d1c5665b538faf4ab861a465a8f899b64ad1aa4f91e7fd5c91851eab99267356d9236799630ca7c8db32d0ab6c9534dc7d824cc99d5c4da5655cc1d866653e46366872d1ba2eb534dc7d9a5154f10e55d862ccdda7cccabc7caba9f3714f4792dabcac57933a792d95d0d8af1)
(k 0xdb1b64b4db78841d1cfb1366a8c325ab395b6d6b5918a52453d672b6dd34a7947166fb5ab4c628a5608b9768fb6992b28f3f3ec4ce930f23e2f656db5a9311715aa9e9593f61b14958833153a29d6adb78cd4559714acfb6989593376bed7a25b73256152dd2b32b72b15e329))
(b 140
(b 162
(k 0x4ed9462d14668ab6fcac6091f4ed9a30c3ab3466cf5be28ec104dade66cdb28b12ca26c51ccd0acd0af6687d62b7e8a2ca669b6aa32c8f89b658592667b6cb048fb6c9992ac513b619592776562b7d3b1d)
(b 172
(b 124
(k 0x20aab30c54e6e9da6cff0b7668d9518315b305559ba5e456bfc1ec2a2d5b36361cccb38d95f8ad61857b657a25c4dabd9a2c6ab0dd44a527d2f58b450d9468c5276adbc8ad16ec117a32cc3568e6ca142cb15ac3156376b2c54e861cce532d)
(b 110
(k 0x12924490dc4b89620ec8959529429b42b912226ca6d4d0a246d50ab112d42d94db35105368196e2612e329428b19a9f46686147929253455950a4a49560ab44cc6096548a253ebd1656e9752f34d12a596eb6134a50eeb59ab85c4cb63113759c975367612eb4d4d6422861b57fb0e14ba97fb0cd420d9455af65a9d)
(k 0xb10919689f11a566ca37562915eb64a78893c96a2343cab49ea4572d515a50c5860ab19689bab89f091b1ac63ecb13b6c8ad6a858cec47c1499b0cb2947569759db544ed367fb3ccbab93327cb1ac491b0c408a536861de57a9ab3c0929bb28bd94b545e8b113abd26a27d7aab75846aad5e4d49da5586d996b04c29651869d19661ab6ae63456d943489aacd824d499cad869d969350b7abb04276429ab0e764ae3edb1464f8ada2861ccc26d4267ab6ae2f4b1dd4618c112ecf4dd5c28d5b33247459d84db3c67d1451cce3e2dc579d426d9e41546b11861ed62b2a145e88d3ab065acd)))
(k 0x4acb298236e832d2c66089f628c56f9b61b5636599f35095b172729)))
(b 132
(b 172
(b 110
(k 0x1072e28514236a855891b3a96130513351121d6ca46cdaf34246c28d9d585a29b4c2933243dd58921246304adade6637687850ab26ab1609d6ca7d0624d4c26750a0eb2160ab4478890af2ddcb756f971429222c4b514316eb16ea4457b7eca8d1823ed260b7336e91b182dd559aabd)
(b 119
(k 0x1371673312253d7a2d45c8b75ea4667572c2b38d9a78b2de455cea30d0a50522b19997909158af66f2d16a2d55a5543ccd458cb458a44bc89147ab572224c308fcdd3d1b16f5188f48ac57b3b)
(b 113
(k 0x16228d7b2d1224f96311ba3a6dbe1869d1876528e2f60ab1968b1116c300e274e25b94756a6eaf3325a1f6b1d392d5b882cb687231823389b08ba3d8c4dd4d1e58d331628b13547a6eae26c4dccc4889b589452c2919ed8d6f1f)
(b 122
(k 0x7b276a314247c1765a9137d7a1ec99a8d5abf0b653cb2c8c969ed662ca7b51848e6e7b4db04969551b22b56edf998df0a16ccb64648cb7106a1267559d98715a4d53b450d9b1af63ec3)
(k 0x2f4458faad0af9996a5557a8917a569354a912c11be2c6662142c4569d8f8df27b352c3651069d25a1ee6655e561163eb705d8fb0c969432c2752a71f9aac4ab9579b9538f855d5c4d979abcb66637e86bd60b749183d9f5562ac59859d1516915887b246b3166b116216e48cea2b2373b9a95727a572cb35aa82c70b2d27c4fced3aab6089316b5317228b898f9bf332664b5573b1061663e6fc8d860b797366cdc7cb78b128e627371f11e1fd873bb1aac9c8dd0b155a4e3e24c14d625e636ab9dd4c225be27c4f962ab089aab0ec62ac6fbed424ec113654f8dd667f8750a155a7428556b196cccaa85bab89d1234f18216d22b1969372c682e154f6fa774323e58d1a8d8a15894f13b2d163c2c7d6613a6761c8d7ad9)))))
(k 0x37c658bd16b5917a375bf650dda98dd5ed065a31473c1e8b1f2ca2d57e595aa1654fcfc2c69b33659656289ecb55560c846085ed55bf1b112305ba6d98a32c22676c5099cedb213ba3b958ac117ac68dd9eb7e3632c276ca172ad2aa53eff2d998d59dc164237c376eb531562c446d56bd6c8b19badf62854d428f65c163f351b22c6cb166d99a82f676d90c156b2cb2b16422a2df17a0ab6caf53a282db2eac56fcb46d896b0dbe62d360e4d4a2b7e3723))
(b 124
(b 172
(b 107
(k 0x2ae4a65b5313d16b35ab8d9a2d8c1f722ab96f879579687b4d4abb9ec67fcac5b85ba6e6a6ccec39862d14fa0ce4f136b74e97a2dc306aa60cf657089aaabe6a3044e85413b2dab95caf8289d15e7d13a950ae5784315555966c63761e2d5fe896c967364364fa55d5b6373ccc3651657d6e64c62b64bcade8a2745fb64baade5b23)
(k 0x2b450a74b5146c10e614a714dafc5959a275ba26edd3262ae9766ccd3651cdb9188d34dcab715e4143ed94529570ae793ecd4b285b4da349a9553e91ad960844b04abab5a6ab2a61369db189b8288da6c4da766634ead2dc96d0e46cb0895788b49845afdba12347abc5b67610e56b77284a70a8f2522c275b29f48d844b666a5d0925ba7556c5057a7e862949f6e86b25b430d9c28a1a79ff33518225b2c115e15ed9c2a3411ed982a7c50847b16c696cacbc88f57c6d5646c5fb6c4fb2d36bd))
(k 0xb2b0c61bec396eb51193ba85ba9a821b76b7289b196fb15edb282c39fcd45e8bf2ddb650cdb22df636465bed562636f2eb4f619292ddcb2d2c626ca99376318227f6d2d7893f923a093f519a6fb2a218753b1cc66a30c94a8e5fc3760ebda98ab1574718a30d7addb2cb4b28e3a997d2a7891bb659696594d14abac658c6e96eca20f931b36309226586dda986caad6a375a73582c7c25651cfac518ac3a29552f53d1562a71f6e8ab2a6c395d160a4ad3d918b8b149b17edd18aaf1a62caab156a13758a65b949f89fd4c3eb95bac39ac6c46eca47c4ea3446e8f65968af1568d8ab95b140cf7f95b0e8a4cca3dc49eb74558d35b8ab5f8e516e55d1eab62899d3d5761cae6b0f))
(b 110
(k 0xd90b6a9893a1b744794f918b5a1acc5992b54cd650e46cf23630455e5621686dd2664ce86d976aac29c3aa35b6d5)
(b 180
(k 0x55c33a6c48b0c5c87bb19635e52ba197991b3c558afa983aabd57998b9a1a46d90c33c850e0acf19e5aa6cea26c51ecb890ea4db060e26c61875579e4ab875c4a15622942ca8c3db7454ccec314253cea9b4eb342764621c596f2d51450b1d94f3793a93a7ba79312cb4f2ca4d1979ba47071669d468b713ab39584d2470715e54d2333a7586db)
(b 173
(k 0xa3e1d930c36c9b62ada6365db631232c6916c9530d94ed8d9a26db6246b3107156b16cd8dcf4510266d8630c39d866ba98dd186d934d5664cb1d4d375726a30ca2acdb216228586d91b22cd86dd738c36d85a9454ea6c50a8d9a11b9cacda733)
(k 0x1390d3aa88f11edb0eacda7ccc59cdc2ce674328e4869e36466c6cb7d54598d3377274f998b7166d99b8d94e4c0d146cbb457b4ccda1a7c50e0a1f59e32c82b65ce1ed3310a9b6686b1f5a656498d546790726f65739a7d530e41d424cdff5d1a6506aa9526f45488d5266355b667b9c30d82cd19e559336ab4d5b57272bc95726b439082b55ec65144d0eb436c858acc3aaacc309a4ac9b3a855d0c0eb93a1a6d62cf0ea1367558b55ce3546a8d522d3d2b0f2c36d8b10ca1e6f2215625553a9f126215362eb4f6a9d59a2ac55d8c5192b55bfc8d91b2ab4f9994fa1acda73b)))))))),
(b 166
(b 127
(k 0x36c2ce96c518a4a562564b125e6099af38cad473bd4598f92a2c54a8991f33d042b052adb2a2c59f8f91e630d82c58c93d091a6be45d8f28f1a61233d7cb0562d725247469bd45465ea3b49251fb511fb290c1aacf4aac2e7e5443f65255d0b4b25af92a25b64a545fad31822ceab3d1b70ba68c512fa7acc40881c09eb79146166c14a8815a8b562869d3d634d1a6fd8cb446d9210f29358847d358a24c9f84988f62d36ff4b1b612da233d8b2f18a58b4ea23f460b44162d3478bb60b1632c9)
(b 112
(k 0x2cc67a4c3391ec519f730b12bac54dd4c6d88f62aec7a9591e777ab89d4965b4316630c8eaf6aa4bd73206478bd3792faa881a3d8b83182a34d8bd0d747a4c35db635b16a62f45e8df551055e88eb6e5ec55d95919e25f064bd464bd778b2d7632d623acf9795523a476ab9325a73eab85c1d3e875124a24c60af4306b33051ec54d8b10c18eb15771914617ab3182d126ec640c3db04b4d06a628f9306be4d1e9b27e4bd836316347b0d763f4aca6c6dd8e871f)
(k 0x4dc644fc58a6d822c56ae709d2422f632c130d8af518226e7a5f89b8c88cb052511e61cf5622745eb058ad70b64df061eec62c49bc6572d116a0cd8ecfd7a30cd313f338bb47b15ea3a44fd86f917633d799e97ebd24a1f490a467a23cde3063eb11bda88a6aed36c56b94d1879c93d23b9328f839faac558fa8fd8da30513a2f5ce2ec4e9ec2c57a8f232e96994d39c5ead46197a6291f1212aa3d62bb121489434c8995eb3dae166ab297432d48c959558b1a1b4da2fd1862c59a52c60a74fd16229b0b1674b8cad58a30425582c56bbcc345a62d45ab452e2742553658af44dc2d82136a72c77713d60cfc60afc8f94d58aedaedb)))
(b 156
(b 207
(k 0x5dd4d14a4c65f072ae4c65e0e561e0cf661c6dddd572f32f5d8bb143bbac4305ae2f5bf3128b4d0bd9894a4858a4bd66c98395f0b1b095f98bac5d8db60b84838b4ac45db6e632fa8c745d95b58951988e51a6972b705a687b4ec98cbc4bd8b072762ce9a5365f5164c6c9a92f11d6b8cf9ada562474610796da3abb09b1b6bb6bcd6621ec870f69f13b0cf2f61a6c4856242db61dd4a50d82bb12f5d8bbb5acd931f)
(b 127
(k 0xadd5c5e5a2324aba3db655e632f2524c5861b5a2eb0a3598a3d74b59475bc384dd36aef923b251f221e9a3ae62344546f72f29ad364c6c2edb628edb0a6c1db775478c996a9721166186952ce9a519931518266447a4459b05ae3e55629ad32cca694d3e4aab4c94bf70e19379a5a3d21628c93f5a319)
(b 191
(k 0x14d129ab9472ef57359854794f14da3d743ed5f0e3044c69f47968aba6cc198398d3ea31d0c164a771f29e2773d14d839f6ea14fb4ceea315)
(b 103
(k 0x18afd23adb098e8eae518431d297358970598eb0474b5ea2968eb192a35984773fa347a6c2c821a6c7b3e9579688ecbca8d5cfe4bd3e304d711d6091f6be1d1ec3147d1a5e14ac918329494ae8a8ba7071d1ae51f471fc38295b75d29aa29f49c91da687fa3accbc92929ac98d8db25f5b8ed472705)
(k 0xbd1ec678b1519ac28f0b5123c758d79dacc6799361929455193e8cf1aec330ac1a891d0f6d739c75b25665ee5a47e0ca3951b494f8d94f8c91d20b6b2334fc394f8a9470d316acd52dac6f91969d3cb58c1a38d160e9e2336b183472334fba9f48c94f08960f1cf2839c35114f8c8a97589abf5a6305ceb3c994d1ceeb0cf69bf4a8852e4ed33b30f05b9aac4b8535f8876194d2630719e60a94f646d5629eb120ec91826486e83867ac460afd4a7b1055fa32ab119ae9250c98dd7519c98cf0f6bf14ac919229552c38a919ab9aeea46492869c66eb570a58c8c34f90513ac33d94d55e1d1e3f48f9ed8b1d629cbd64a6c4c5ae60b0cc994d8dc153ba88a6c6e5b53)))))
(b 165
(k 0x4d4a0ac45dbacaa898b0e161aee514631576eb92892d3686c127a3261653e524ec7590bd9aa4a2a177d15b85dac859337ed66721a6ab36c55bac55b0cbf907b58a2acca313eb2145b5acd2ee513359859b954a4ceaac9a687ec1c55d3686d1262214c11536faa4a9b9cbb618a3216d76d8c315361aa49f95955b044cc92a6d82a3186bb75be4948c135e76182a3c19192a33b26a42ed616e7793216335fa4fdd783558fd146d9a6c34e9b4f999351469b2633ba18d718a42dae35d3f75a6c4fb0d76e9)
(b 168
(k 0x31462bcc295e7310a57291d37e63071832508eb05ae182f50c16fa946b8d76f93160b0c9885ad64555eac162bce161bed71721764b52b4dfae92d6998b3a28c929a2e49ea95571d8394d14a25c30a955653666d37e95918a315a74d18a31462ac44ba4ab369bf4ab9590a7acb0442b369b0b72b44698c1a68a90a6a1566e5152cd8e8a918731266266a566c74628bb2f25669ac36b91d2ff5968b9616f9)
(b 160
(b 176
(k 0x314665ae4b54ac11f230da24ccabe652d60a54698a51cad7252eb609554cc9eb95a234cf92aa4f5cad14acfc94860a949fe4c4394d82ccc5c94d60b95a2a31d6416a61ee66bf189a98d1a495318a908d1b4ccca9c1d82c9)
(k 0xb1b6c52c1c26e8e4f46d9635ecc4989076d93f9ea9472a424a67ec58e9630c9b9c863f2f28e36d7e0d7c1d1cb5963abcce624c4c9aac5195761aeca293b9ed8ca39312b25aeaf4db1cce3a28a5ae43930c1278c15dab62acbb5fd8d338fba4a28a3748448b39ea951f2d6306aeab2be2d75b0dbd3a0ec9ab9299fb946d8db648c9e5866a94a3e2d46295ca3958a3141ed2ac11cab53a6d655563156e5abcce3ad10ce295764cd462a7455f855cee7e2f4df1be51576d7988a3146728bf5da943950e519075eb346093f17f63558b5acc2e52ac1998b328aa30894ad344e885ada522167b3f72b446293f16b9fe4d565ad410a961b06c631428d82a52d29b9984f6b2c172b7e3af9))
(b 158
(k 0x2aed37eb44ae8df9a8f996a8a7ec7c10b4d608c16b993210d76d89b136d72eac95e8bb146471b6e71122ecba8d5b6c9146df058cc6a2136bd9fb5e5e2c43150ac1182db37dd227fa918b351861edbe2259e1ce5d146db60976bd7c92f28a2cd52f914a5151a4157a7eaac608b5d155264ccc969932d6879f8dba692f182bd64d0c978f9ad8b3a694364b95a31d0a8a8e3a17b1d6b882b4c9993da1c75a219c5892f8db446bb059325)
(b 173
(k 0x4cc969297ab0455890bac5d95bb1c75832f1825a5a2266bf6f9211be1e577356bbe45d88eaeeb635e62e9)
(k 0x56ce930453da64fc94d44bd60bac69bf462b249f945a683dd16b651652d10a6dcc5dd7dd65ce8a4b4156c1182b5759a73fa38d3326a32517a155b1aed8a5ac55e4e622ac6da946db1458d7b559f8cf15575993a88bd99b064a294a68a59fe4c9f8eb9294d15b11e1fe0ef33f97b949ed8cb48e11caeb2ab3d142225d65567aa3a6ccda215da6aac4fe4ab1162bf28ac52d651f0656cb5836a76f24f69b3f7296b56ec6534d38bfb58559cb4d51d545c9534599b44356ab9f89fb0666bd1865ad563149eb0dca2f4bf99b7df237c15b049f9450f93ccff06ab0b1a8951c9837af45eb6c37bae7ebb27e4f5776374c74536665acaabac5367af52aa7a9558ea532f1562ad3d9f8a6d1c7ad7e6725608db0bd5882ad3b8527b259f8c15f8b162bacb5a8e2fc23d62c19eb5df234c27a64e4ac19fbac988bb4d93b9eb5dd321))))))))⟩⟩⟩⟩,
⟨⟨⟨(b 177
(b 191
(k 0x29f0315a25a6fd85821bf797c9251560c9bcb2e0e4b57b611259da5ab1058d05a6fd0ea96bb6061eceb8ecd79556f98a971966f8c162aac6293d56b3e0b1d2b20969ed8305aa81565760d8496bb4fd8e851b2c4707b57966e1a5c1ed966baac909255eb3e8f192aa15acf0e369aae8e4f4b5ce462823b2d5747808c5157a330b258ec4c3d86b1ce72d7e7b598b31acb59ed9e25dca6c4a8e8d5760c37dcc968e757d2c596822e459a6ee632e9622c39e06b34b57fd31d8d32d639ee631696af0d729ebd166c52dafc2ccb6cb2b87cb2c28d96226d35996c49872a9f5e971a64856223b215eb3e8e18a5eb3c5aede2c6062cc59d3d7a53c5bd05fad329e2b596df11d698ac8af5622c60e263f50ab7a89775ac8ee0e7e494c1c4cfd71b5d5717)
(b 199
(k 0x12d2972520f033e492867b8c96be49c8cb7ee4cf656c2ba2c198fde98c52b84bbbd96bb03f528c5358ef5db0c618cfb98ad17aef19af95d8cb7e9eed626ec518b7333c62afc7c87b98852de60ecb0cb7c8cd15ae392b0eae2ec3dafca78fd92af4b99734e89cd573649492dce8ecb13a9c94f738cb25b4f17973c9736c351c2caba064e57283c6c7e881d6c92b0cb28d37e9ef26494cb24a46d96830cb92e6c81941838d792afccf0f61ae9319a7b5d97561cdeae33c66af49b8cfcdb0ccdb2d471d)
(b 215
(b 95
(k 0x35c226df7cd4465cb46087762826a6956c2d96e3080922ad8589e96b85b8d9e30442ed703216e30c15ec5dae44cc111356c0c216b356be4b695581881af62717699ec5291760860be5a614b2515ae367856c0c8bbf48dbac8bb7c85b8d96a31ca464738c59cc2c5e8bd89c5dae4649ac4c5562644df22caad9cc2c35cbcd562717698a88d79e8d3aac2c69c5d96b7)
(b 127
(k 0x1425a9c2ba6c4ecc6b327215c463b8c518a63598b1539511f2adb2c0d9dc628c531acc30506af03ea71fdac6785b1f256c7e8312d77570b1538ed206db5d85089d7caed967b1d62ecb91726f6d9172aa9d2170751d96a32262bc85a2f715c91b1a61cd8b0b45e72b7)
(k 0x284d190b60c67d1d9633d5c6593d1970b19b9caf547679ec6085fb0d9a53cb114f85af59e336bf6d87329ebf2aa37df25f39e6f65a8c858d78b90b11765dc57235c8bb2e7235d251af0b73adc508cb598a709985b2c539ac23859b2cae7319644eea1f257a89dc02820d970b50aa20ee7e314e66f12585a2e32c89ad5f267b59b7186504163f0ce35c2848e772bdac1f80dbbcda2b485be6f24d90b217550e61030b33d1c85c1d06cbab877903a0c2c7cc5c679511973f6b90b2169d6dce485917bc90b528db898db7cd1c819417cc1c5e90185b9cf629460889b06d645e82db085be4f6cd06da06164e485d1df24fcdecb51850dac85a2e471ae44ed613a35ce70b65ce46bb9d6ebb)))
(b 127
(k 0x13d404518b95b88db5d57171562af260979b1a6ab5bc4c9698122627305778b38199f2666c40cd1c6ccac2f36bb196cfab86725b7723a26b07bbebc89869c0e3b9b1f232b39cda77375bd6c4997716237d5793518b941ccf1ae508df9690b71aaeae45c46e06ab2175526b075bd2c6596e2cc59d557237e0e70c85b3c2c55e2dd2e2cd9fd33185712ecb20f211964e4cf1315785adeb651ce9b02bb16e8cd5c40c5cf63ac33f5785b8c14e16df0df9c865b7e264e62ed31175bb5c568d78bb3c5690b216ad226df7182bab9135bb15576b)
(b 223
(k 0x1a312e11d81a5eae6dc83e6d6f5b0efaddac475da56c32d2ecf0ae9d91d29afeae32d4618c8eb864ef365fd6c83d2d6e9b29e44c69cfe0632df245c75da6a3c4c69c1dc6277031ad511972d0f96f8dfa8a5a18a9720ecb67dc62bab8c1117b5b4ca7b3c8590720ee328f17b5b2d462373b226e31618e93b818d371b5c8b913b5b2d6eab)
(k 0xa3a5c92e646f9256788bb8d96a3196b719e3e8a1ab90b7e8531dab7629516f9351fb9f0f632c76b28d74885ba45fa28dbe2d58b0b718518b3698bd6b8a5a8dbf551659ac4e2f6b1ae44c7c8c5718aeae34d46273135bcec9e9139b97e55855c7455c4c5bd9f9e26f1d2273b23a7b096c0e3ab7ad8a0c2c6baac1bef91beef8586dd062f552063e466a8e16e714694c1ed62cda31aeab0ce6ac3bd9aed1f2cb508ef13b6095ea224c81ce449bbc47449d1d393e48ebbf367b59d6c55a0eaaa8e3e5071396596755c4c55c5d4245c858f9898c38ba7492b9d0722635e1637e2eaba882b2726066e19d9e7b59daf26bb))))))
(b 191
(k 0x264ccaf47c93d5e8ab62b7c16d96315ca37e0604ea8d7acb1962adcac5778db2ab4b1b65c9cebd64cb4678ab578cb1ced79e8cb172cd7cc94608bd6d8df3660e5d460c1c5e95f47988bd22f553b6524a4baabc66cf64a196df166db96c646f86fbe437df3850eb37df3610df7ccf59622f3d2c21af3d8b83db2dbe28ccf4fde4679590df7c9ec7ca7f0a4b496ebec35d1565970a2aecf9ec957a35c32df240dae4945757af9bea7c515f2334bcaf4a89799fb5e7b1717e0babd6787cb3e822c6cfafd5cae8bcaf475bbd965759e64cb562182eb35c72ec45895f2d8bf45877f5d5667de4a299158c958a2f4a2be45f8f9678cd182505f2cf4fd5c2d89fde5de60b15db1d)
(b 189
(k 0x3145e840b2f1632ce7b3aaa186e31cacd7c8ab62dcc5d9471676562d8c376af5316a6492594c3c9e8dfa49732cb6319237c7cdcd3a5ce8e19363b2d545e963778bd6fcf65a394559553161625b675e8cd7c837b5e7b731622c6de12d62c2eca2f6f219aef9ed8e4b17103276ef1ba9b1debbb9892dc43bc65baee7cf51903182dd2b63949aaeee626b7355d5472ce507ab8b12b6bb20e0df355ddccbc92d9c8bd839bb536cb4f1b2b6324d95af063bcaac0dcf1625259645d563bd8b6b728c91f2eb196ef0f652ece53c55a5c4b8e555e6cd1d7f4e8f1563e4f76b16627b5f3db66c7212ae2ec5e89b67d5f0637c67d5dca4f52527b172ce1973dd3a3c3383daf52eaf93e3049ea3d564f49f67d5c3795f3d98a33d62d9b199b18a61e1c6ca8ccb93d4b8bc99c68e0697c39791f33dafd5ea71d)
(k 0x17317a324bd6ea722c61e35cb9af62e1b2b190a6c60a525ce4a4961e3bcabb5c7586f6bb74b92a7398d88f28c60b659390aec699ae5543157a69bac628b3bcbbc608c5298aabbd0347b5e361472511f0329eef90a1eab)))),
(b 201
(b 127
(k 0xb1333c318a1ed12b72b253444975e9d673670c35e6444b8d0fb5a1c0f84724c7e9be629cd6e2c6731625f56e5b47833162c916a0cc628dca1865d696d0a18aad398ad16e3164e650f5f0aae99da18ab510ab1338a526ac530464912b143b3c5685ca15262b4be9557f3c54a3f4b92d4ad6582cbb442b242b5da16592210b641e5a115fa56dfcd4a66895b84a5e2b516e42d261deb7c8a14227a77b1a64d49692ddf392b64b49616a56bf50bccbcd8a97)
(k 0x5f4788bc52a6476af479a1ec508aa3106b70460c9199ed1e112b74183dadc19cccd7af218b39878b943c87b25da9725d8c314571e6cb4b8a6a5d6e32c4705eb2c668f047658df87adc65a0ce98c921f77d7899d3485ce6be97133789335b90f0633965afec6730b65650643e6ee68c919e67d835d19e8ebb45bc3cf63245ebf4b48c518b69c9bcc62a3ac12f667dd332259252ff4e5faed16b0f4b839a946fc3ccfe6c70c7faef93127634e5fa2f4c579a5c87d7c87851c3f2737b589711253593a71e63163a46f5e54d6b5666f8b99a1c9993328cbfadcb624c7b38e2dd2611d0e2dcf79318a2256e56547339b90f0df71a246f9da879ec7e821cc8dd14adf44dacccb36cb418c933e10afde686e399476b1125ac4e664f70f16a27526518a939b2c64ccd7ec3))
(b 173
(k 0x21f6b0de56d862d81ad876b57afcb591da9c8c9c97e3d4d3d464668ddb3070562ebe3beb77b2be5fcce2ba65d7d261ec9c8c90f6a10de68cf6bd1d61bd92b11b8c925d7d1e5ac618a5192b13dd7c9cc8d5e3f4d1b244e5fb5d1fb6b1629cc3c77a0c5ae63232f8cb0e76b2730f27248eba1ced79f5f95f0566bb31a8979a29452173d87cbc7e93d87c5c4bd7e416463bc77bf4415de3aeb37fafce76e4f4a2bbcb58dfc48fdb88fd3beb29ace47ec5f2f63)
(b 166
(k 0x2ef430bf6188310e25d039bbb87ece66f6b1ca2ab93bb8f32ef0f05e04d62544aabbd8ae59b893126bd0b343b1479a1eb7afdecaa8cf7e82921e77788df17efd9e82ce926f9dec52826161e34d96fd18212cee33edaf10fd9c939a884b9eaf6be2aa831799c95587ebcaea1e43cfd9cd7eef63155193435e8f3628cf192f317b1d06767bf467bc5662c478a72fda086f2a25664624d9e33cdec51fa448cf37ac5cb6f)
(b 180
(b 213
(k 0x48c6fc14accc45e89d98b24a4858dd6f24c5824c4c50c9a8ac5ca4dd3126a5e6b3612a77f769550c5e3d657f99bbc6093526a4deb2a5262c1ae8c31774386f47b1491adcb1729351cb59768cbd7c7e9bc78ac498c8e8299c34b19551236fa9471aceba3f6823f5da1fb9b58c8395962c8dcb3917733977193a34388e92c99833d0aa4d3b24bac16be6ad7e18267e828721a507aee5b964743)
(k 0x1632c650462d8e0a972c6cf34e3b78e534af27a71ce38be9ba327a476f323cf9411a3e3d35398287b1da132c439b1475f8ecb2eab712e937293116e4f4a8ed662a4dfcac90b988df2b2c9a481bd93a7a0c34bcafa5f442efb79cf95510779bd99534f0503fd3e86fe12c82dfc75de72f392b2565fac2876e369230b5d68c58e5e62aad344e8ebd0975c684b9e97f34fabbcd0ec6324cc9552f731829c7ac90538f3dbfbbcbc9052f75904f8e245a725d34d38f3578c9313c7b186292e0a58d0e675f0976798329a833565370668c65e0dab1793d41d7ef61deed352326fa7886f5b825b8c6f6297a9709743b5617a9708e8729a6f6ac5e6344bcf437de4964c50d3426567a416f33931b4d41d7c9c865ce506bf2621db4352837a0d622f24b2cc82939aca6a8762b3ec7770acd36be04c8ee86f6686ef37))
(b 124
(k 0x13151482837addfb3920ac10c316f079cd045b9932736397c3cd092f2a90f2ab0513921e89b5957279b0cdbaa320bc52a0e7258c62b8e1e2f441bf56108556d4aef50c3d87b12613e38a0bf50739b786189ccd6c68397afca48bad36f6584648cb7eb062ddca1ee0b7b25f63a893d27b2f2d615e2f97dee1e53450ec64c69a592c68599885d8c555d62c6e543efa43e0b9d2ea2f5d610f6315e2f50e2f12274ce683b58aab1441b2e0afd9cd7ca88c587852a1cb702f529bd921fa87e4e6a4a4c5aa739273333ac999fe30e73450dee5272519e25b95b62c3ed7370c3c995d3574526339b18648cb828b772d449ed8ebe2f7459b9450f628b6bcebbc98c345ed0c9a8b772ce6df23)
(b 152
(b 185
(k 0xacabc9c9392b397aea1e2f45f8a933b0c7185f162d341abed619eb612f391599cbb47a8f39cd7413ab771c3eef931c660ce38bd9271caa8c527355c9dded77b2ee566ea514efb58aebbe736f29a536be566de0bc19dc6c315f8bb5ccc2ce9a565c660ebe3bc2ccd1a1c970d38739b78c505e13085a699ef6e5)
(k 0x4159b139b1862d8e0a9716382b3c9a8e33374d35e2f3fc3bd07d30a64e5060bc69a0d7f93b590f21ea321e973fea64e459a1e27673af1da166c59cb3ec625cbabb49ce7c59d8e87772722f61862dd5ee3c9a0ed633e8643c5981ba0b8c3982a54ae341afc17c09b9526cfb1cbc9a8e3778e386a7202739cd87b13571a72a50f7335f8a50cea08677680d99dca9317a29682729514e5da871920dcda0bcb182fc981d0a2728733acd9f6f0c9a1877cc6a254c75b96721c74d0a5828831978b2bf4624cb772d442bd0671c3c17ce6f64f469cbcac88e95dacb1412ebac9988c987d44ac8a91529d719da14d2cb8dde2d5d739b1861abc5ea5c4e9a75efae8710238ce61cccab2d2e30d5e0cc6f25c4ba950e2f2b3ab2c660d63ce963779d7a18e59c92e675f))
(k 0x14d2b2e32c25694d52c2c50d4d8c9218294d8e93787bd4949459a91d4a48cb04bbcd6863d456d44aca769af115aa28d31a6af29a9126a4d6aac1a896399a1eeb21e315c643c798a1ca522e321e50e0a1bdca3960ed31a64e61e79b15ea294cd196f51ca839961673916352b9438c3d8ad316a4cdca87bb61628c1d5861065bd86e352cc45ca362cd6208569acc9ca958af3076a15723b56a2cd4a5ad62569ab14b6f4ccafd8d8ae515fbd95f588afb94b7dad3362c15de4bc2635366ab4a289d988730b2ef9496b8c9339aa1ec5788a51eab7242f1262ed2c4a18971bd4a499371667b0a6574e7ab1ea57cde4b5b842a46ef6181358a459349)))))))⟩,
⟨(b 161
(b 184
(k 0x5cca0b06732e65cebe5cc41bf437e3287a9b078b062bd64a495924a464ede3fe532579925758870b73ddccff03dd4e6e2ec2fb159f9387ddcc18c91332d90687296cba9b0c99a1e5190f698df2a2fda0887b3c3f68256e1f832824e496e56b773bb8a10c54ed44ad99f0f14a25dbee3a9c9c5fdc34b84bd5d9e6766e54c3f50ecf2b616f0fabdceee0f116e2f1bebb9b937b9c9f064649ca52fd4b47e9371297ee74f626f73b88fd25d9e3f5c757afa5ee5)
(b 181
(k 0x1192b462e046795172ac6fd1ca43dd643c72ca433dca3950a5442ae1f6339b4dfa16f0f0c31076387aa5bf7d1ea3d472c658a0e6cb252ed252eb38cb184b5bb4dfa096b1c3c65b0ce56fd6449949488398a537adcaf873a5a3dfa1cab76fb24bb8fd0dec9272dfb186fc3dcabb)
(k 0x48576f112164bf4196abab891b79391d63f4f757cf8b75fc9b8fd67dbc3f73231451dcd1e3246f95962bf61e325c757729572dbc70c979851dcdd656467b24c37ee7ca89598c95123dfa46456bac314d6fd162c9ab8c917337c64568b754973ac86564bf6f6e5af89bd64588c55d847d7c23d5237d2f57d089cd5eb2e5a98851e6f115225d8afd12e25e1edf21eeb16a43de2515be5345e8595abb4598971cd4ad315f87b7dfa10ab375df45a97a394babb43168a2a5a6315bf0f7ed6414b5f0e66f33d0e33d661e56e28b930e7574bb26ef29)))
(b 162
(b 181
(b 124
(k 0x8315e4e40b510a97e893649598c9c49d1ba176a54182fd8c37b95264c454d078957b14c58bfa7ac61bdcacb0be1076bb183b57837dedcab7122152bf3d8bf499532c76b1ba28aa9b58dd9aa249acc5062fc4ecd546c3175c988f258b5d3ec64d42749e0dd0abf61862a145eed61111e2b16b6193d18b4542e8d5eab)
(k 0x26a5fde6c51224a49aae5da574678bb6095d79a9415f93a39199aad4584a89bf031d62bd45a8932957658cb92be3e51455e4a8cbccacaaf1d1a5a2ca58af10c58e8d1cf49edd53a1a74916365c7c39b15ea2c6c5928b73166aeb0899ba9224c2fe6e1ccdea50529cddab75d98b17eae8f5162f1a2d8c58abcc38fb249a88516b597893d27a3c58a55ca7d156b2916b357689d26ab51635ab95d64f4bea74295624f5533571885274428854ed744955221562eb0af3951eb52e251541685522dca7c946106f5b9cc949635ba16fa1ceb2097932d7639aa95a61bc5fdf476ad42966a6185b2c66f5b93558d742bc8f528ff14a6f282b149bc592fd))
(b 172
(k 0x15f2bf470c9bad5ca3947abb1434d8a34d195a91f176cd13ac57891f0b15db95d62a6c513a5d45bd6dea60e8b5914562aec4b8a7b15ea2ae8b4709d52986285565bcd5bef9)
(k 0x938bbebe5a232cf62c94a494f34df23e45abb467852b3ea6255a63e56ac57a8bb2a3393e458b4c69953adb15d61db25648c927b5557c42d4c2a52a1473d1629d34d4b6b2662d414b9d5bb4ed64f6ee33cc5a9c945c98a295c62c5d7397e8c51feb720e4c56e2d58b6b1862bec37e8d38d8c32eeb78396b083add4c41eb2e515ed362ce469b425de7227457857dad4ad310e56f135337ae562854afc53ea68361963177c4977b19a73782bc8964bbce556f96fcd46290720e5158b6b6f91f3ac5dbd4789739ab7c428aca1d6a2b38d3c58a193dead45aaa5d62b67114a911775ba84b928a516b6516eac56fbf6725dc2d5cb5728a33d6a75b142ddda214a2ad58a3aca2ad4b8a6aa5698f164bf64b29)))
(b 158
(b 172
(k 0x8d8aedd6fa576b24966ad312e25aa5162fd28a3f6869176af4629962ddca2a250b3ca895150a52c5242b92d2576b246e6ad37e893b4c67d8e3eef18a2ce3e5d8bd96bac58e4a2c453e4e1bd62ef14fa895158bb5fa2dcbf16e97ab9630910deb176d0e5a504a196377b3e3ec91193791e3e6c64bc16dec5953ea258c314c9bdd344d6b64d57af9968c50c52a75d9ba9462b04ae95d62a5dfedf)
(k 0x3d4a9d14b5bf43268a325c655cabb24babf69b1b1de5ddfa192b375c84629457ec94a29591937d0cf7697516b7794569df5fb1f0c9ac9453f6fb1952872c64f512253e32c91a65459232632fda68ef9e9412837d1fa536fb1b15e988acbf69e18b4b72c65be544546b2fd28234eea32ca5d068b1f2c658efa3969b211932575cbca78bd306c532c9cc94a98a569d75fa4dc59a5a53442bf58a2ddbf4b728df14f77c9c4c582c9085628564e2c56fb963233f51514988645c76b7ed5cbed8c272fd2e6dfb5973a0c9e3f35))
(b 168
(k 0xf318ad310adf0915bb246fde4556d632442b4d1a52c62d344e88152b4c2ddcac9398993376b554c9a7d646494d628c969885125192edbb9aeea554768ed72959a7d0c2a5be26449a45db4d495ea2868525eed33f251be4952a3cd5a5ed92e5076b2455b7e5f4fa89773234f2f6b794ba7d0c52d8a9b8eda7d34698cba7cbd672919dba8abd465e2ec52b269a15797bb522206d22146fa4442881a6b4eb31d18a316ba2bc62dde4a3169e5accdd5c732e64c6a6a3abc5b92524ac57994d2d65aed3437ea637733620d37b5b0c77a8e55c62e4eee25c69bf73617b43a9d3e521237315ec30f119f6b29f471835962bcd312ba5569ebc8a8dac33d8b4f948733374facbf65e18af33b56b1923266e25d9f4f9a8f91f22958a7ed74d586ebe65a5644be4eae7ed3e3aff)
(k 0xf11be3264a2d5fb2915d7e896d37063f47eb3ea73518a3d66234c69cd49bb24aeacc19ec552d3ca88c9abc95fb2f2ae2f2f51a6c926e4bb7eba674cdbf46fcb4bbd5e9e4de6631462bf64b1d))))),
(b 110
(b 124
(k 0x6f21c2da3cb1a7c1bd1ebb16ec32bc11e6c4992f5d8a112fbd873b19bd6e2255f372fe6590b5d8535789316f0b1baf911eafb88f98d8af71a5c428215735913f2f10af93e8464ca8538d2a50c3ec34858c1ce94d2f07629b8d120e68507f0e66f4292f4c85c3994d10ad337add422149fd5cab8af1deacbf823abadedd0de6cd2f6e8876347aac6185792ca630cabab8415de38ca6aba18e310a46dae7d236b91561391d8e4e649a856e65c2ddbcb1e0c558fdebc14cbd3ca6d5c37aab42d1d1e16316efd38a4cacaae5f4b)
(b 140
(k 0x8f11f8d0c9ac957a5ca430d5223c909c55657c64a58af2428504caaaa71a32447d2e524849ad2e3224c47aec4a8fd21a3f51f6f2431942aac3e85747abc9f9d29a2848ca16b254519172751629a9527d23aad7c9290b394e6e421fa8f2df4312db7d5e97711557c92da58f91f24b6978d1f2b1b78c93e49fc84aad2e52524a4c3ccdd3c57d64cc9593ae8f9fc845de8651d1f4b8ca44549573062ce8685a588cae4599d45989916264556859a9527d2b5f22cc598b38ca1421566ad90b3c0de992c69f679732a2226337b2a253d1f4b2e64a551bd937b1f3cae2a28919e1bd26465515597357dec579735591967cfc9f959a8d2c679a955d8ce32f)
(b 136
(k 0xaf2930b3062339ba191e5bd2c8c8b1162b3678c9234f92f2b1c9457a976d0b1a8bf4e212e6b2e763091559475894327f2f38d2cae1fb7b28e33ede9faccb49622c6a24863215cdd74ac8acef5a13a96d588cd24a5c4eb8d16d38ac6de24451d574b2db59a88bbab2f98c885142311b4508a118dc430c84a58758d95932aa6f32d0ca2de5767ef942971579513783ade4a8e752e9b840de6362842bbe4a1c859e5ed634dc5586759b3e5f1d)
(k 0x2554d19f2d0a9699431568f0c1d2e8638d1f6d428d38e89116e858b716e8fa595197bcc8582cebb512c50ae34abf442ef24bc9ad2ea22b632284a694b96ab423cca22444a3d0ab304332addc62b427ef72bb4b47acc598fd4794d29b19328978eadda6c92160e3798c88f4d4bcc2c526b3190c21c4484cdc6cda617e93985925c6891698244979b4154789155bf6a2245593f6328523252d262ac2cd0a2dd567197a16305a695ae8a94644785b5b8aba3c4fb74acacc5994747add0b4b10a2874b3294b47abcac8fd8d922d31672142e9a23c44d64ae9379ab4c568aab051f2116e58d5e155669b8ad112b72c68f55cbe3ad7))))
(b 101
(k 0x79142ad10add1195491adf09a9333d6e95930deac115a2c52a6d895778ad151d58a3a5a85becb23ac891dbd96223c58acd0a166164743a8b18ea34b1a9a588a3c764a51c598b350d7458c75fa857a8f92ac8da347e855bf51e3f4faa9292194ea5f53f2fb4b2835140832bf636214859947d6da846dae4a5ab5bed31b637d524e56226459839a9c55c953252e364f5b6850f7298995588fa5abd8247446c6c9e8ab6f95afd296a68ea1763ab169b5c878952145251a699524cd6438ca50f12a3d54d42a45fa35c3a8d749d2c8ecbc42841aeb4e3615a971ae851ae2152e8f04b55b793a84ab5e32656d85d2ba574ea1969a25e3ad348442885b6859d0e9a96d2d62c9)
(b 146
(k 0x8515aab166b1ac44f84fd8c4cacd0ac113242d5a10d62cd1665359e04bae8b36784b5ca148eab556d325a21416ef6216e62a34fa5b05e2db08d2aaa72b496855f4e5b21dea55e6add558a89f4db5d973216972bd9a1646096c27eff4b1122648788d3ea258256aad86df)
(b 191
(k 0x13f13f67b5c9295a4f44c899aca14af6bb049e92f25ef527aef7198233c24d9f2f2df210c1bccf5ae474475833d2da4744294d4ab3c51ae64af516624d5afd69843296ef668b32ba2cd9f214bc6e893678fd0737759d2d92b115666ca649573b182c737252faf1a5b2c28e7a12cb633459b245d8c959e6d2e5446ecf4fd2a254576c97b91915f5115e5b0b96fa8c4f8bca326564ace96db)
(b 200
(k 0x2e49784bd4b25a15aec10de5d92f6794b54490a972964a7c5c856bf5c64f59a2147ecdc46d2c1833d4295eab6f8f121a5b2c6cf3dc78d2d92c315624d5a3f460bc6fa1e32f52ea23c469954a32c66f1e74b92b2c97979be8b1dcd0e5cd662145dbf4508a1b98cd4bb7c24caac92a24be329eb5f9a27c21d92a7232c31bf2fa58c327617681a8b7c60bc546db)
(k 0xb90a5c959a1e5be52d92c318637d726b94b64bc4698956691d1233d6b8b6d2d92b11491a6e3588c37e858b3dde6f90b15afd6d94b33c23d5ec1788c9156fd19233ca6b2454b7dfa37e36c31be2adae2a29f64bc451935a594b1a6b3a38ad192951bf351ef1d15af1a88ad2ae97d2e32db2d611eddab8cf5d466b4ea219ec923ad3b78fd1928553423d92f1a5ac5278b132326362b5fa0f2e307571b2456885778fd6fa05862144286f2164a7eb4c4f50aef176475a64f4bb49b5c29da61a74d4b526c9588ad1fa32dbe25aad11f4b6494b6ba4db779))))))⟩⟩,
⟨⟨(b 181
(b 166
(b 180
(k 0x584608b76198af119af91ba37422de379628b93d5f34f26e5fd263d5f262965172c9bcc6c5ce8e594aede6c67ac94658cb192db106c5259631f2545b7612ff1b0c5d0d3d26182f11de53c56bbcb6c5559370f155e0c594eb636193f1b6b32f3250ea576f257b16e755)
(k 0x58b5caa8b964a524fe323f6caf111b0ab2dd56f2df1e25e4b1dcc699925758afdaa8df1bf45a495728f5d3ce361ba24d725552a24d935d0936d91962b7cdb98a31556f1a78c50df1bf4562d5462c951b18e37d962b4b30b1a3a4d92179aed558afd0df658cb2ade2554c91fa95155558c16e8af49b7c5c97d55bc58b4feea3cae8b11635d17965bc57230c56b2dbe6b8f51e2b91e355649631734f2a35508e15b4f3e85596d423f54f47bc49c8555068b55972df62bbca89516f8db2e3791fa2846ea3de2c51eaf9a7971192dd1f2f5a48f1207751922dc64de5e22adfa325eb5d8d8c12325b2ca949718cb148c88b3a9293e9194adf46bc0c558fd228c92e2c12d89fa4c5cb0c466e2ab62b7eab592aa254efae9190e2c530dbe55606cd))
(b 170
(k 0xc50c5aad642956e23d8b472e62deaa7ab24315827e8e37a8ab19ee36b81573562b05d63e46eb0dbe1ba8f38d92ff2b253c718e369bf66a55c5b98d7193538dde1c66564bf69a3f4639822156e62b265a18afd0fd5b8b761b24d18c9106c57ed1ca88bce1632634d6e4eaa314bde1da3a6d642dc619c70e604fd1074f62cd5be37cbbd346f8c5a6d64aa861ddd6ec975c1c558fd839659c9bad099d1be7ede4699656f86badd1f550d3529ae1c6c16fc1c5a9ae2a24f6fb76b2326c10c9b8eb3570cd77cb4499b623d963ad56df0b52a22cd0a2cdaed35bbf68e2cc49ef4bcd94265862cd4a1232724a23566fd5bc1c4f89152b759303)
(b 168
(k 0x17d0d2df51416e756fd648590bb99be5dc61b27a30c58395f73939e62c2586cb070b8de60f73acd54528ffa29e7252aa2960e3e5fe79cdc819866ecaab8c5abfc64bd6ae32483e15611c6c36fcc4b98c51feb9b888f1b7036e965217792f2852076b2a47fb2559aa9311daf93fdea4d4778c91075752df47c8c9ab9ef0319627d8a22c608a571a0d86df26a5e5932d83d3c648b7b08b518adf0e2c9988c51a662ecc5295240da61159291aa9551c6f231c63a94b52aa49452d556ed315a49447ab68ec515a5551ec9948c50df5bc1c698ad64d55b6fd)
(k 0x32d252ae30d8aef0c3196fd4e8c3166b764c0c32c58adda6525921f4399568f2ca4956223e9e215fab362bac2a652314a294db186fbbadd932d25a346216f32dad92930a4a6e3791964b6faf90cb7ccd69e324a7c1c6496b7bd8e625c494973b59cca7b246dcd6aa41c3cd549886197962baf162cb55d18abe0d77ad9ccbc979a48b1de69e3aeaa186622ae0f6b1b7351b653dda618a4ef483bf56e62b26422f2cd1ae41cbc9859a254bca95a6949cc6e8cd2f273aa88f1f2c5b1a0e7edac3f652c94d64b0b))))
(b 177
(b 166
(k 0x37c6fc6d250b1d95de5b52a2f33f237470b716f3fb2d8de246cc36f861d54aba8ca79962358651d62c72e2aa8b192a36b796ae4aa92d628f15691b1f2c316ec56f8532af596baac588b129ef1496d633c49b2c6baac8d8b177b0eae32c6fb0cb1518f1292b1494428c9969796fc6d6ef5)
(k 0x13d55c7ad2477b147793581c1c6b97231c59c0eaa554aabb480d8481cf463e0773a38e37a8acadd4118a525de818c57ccd437d86242c377c160f1915637c31542ef1bf03838ab2ae37cc55b98f478083be0e55d5c2ae81a3b1e0b1b0f9618b333979638d32b6496e67325a9330d6e40c30f3624c42b0d9aad14ac5aa93125aed2da4a6aac52c6335ee4a58a96be442a7b255c8ed2aa55d8ae30c36f98af94955618a9535c5b8af62b7d2525a12d52b0dbef9186ab898d6461ca58aef83856ae4df1964c58634cc95bb8c7194f29ec36f8ad69be5eb0b))
(k 0x1651e33d263191865b7665b69ed1c84b388fa7a323f42e74d1bef947cd4558eb7ece63632c62a3c7ee2c6595562aacb393d33b0c23dde595f35b90e4ccd99db58df19c8099b948ab9ad5c628ef619ab6b8c89ab047ee4c7c9719ad5e3629cb3186354c3c9a8c538c5558976e853b6cd51be4f8df53b0c2b6dac5cd862cb707571262cdb65b5aa172a761dae2eff))),
(b 104
(b 172
(k 0xb91723bde64f5cecf286c913f8d84b9e8319593d2a361a1b4ca88c2b4e864e469cec89cfcb08c995d1c7c8b2b4c6fcb6c343bcb04d5979a39a3b3ac64f51e4fc5dcf56e136c12ccb09874dde686cb1675893b2574716345167a88b3d46f25170f43b093b0afa8d9c656a3798d8d9332466f34319a26dceb79eb5ca19472ce4be8e58e8b1f11e678c1558d7096e759d0ec22a361898b38d79cd445782258ad7bccfe375d28e3e6c62eb5d179aed9c59eba9ed8e7e62d6f4f4c39adb1cbc778af6b9611364b73d9ea325)
(b 179
(k 0xdb25a1928fcda449e861cf6f22cc66cf6ba5b4a1cb69e27acb92bbc2b33d6b919a790b1436b8b19956f3d59b4c85859d76325764a58ca88b35bb5e7b2f)
(k 0x1194b4245af3d08d8b19ecbc89a7a916baac30d665141bec37cd3c575df251662ccf632d873d4e94528b1f25a37e5f4f1af252b22c5af3d55d8c5d89f598911debb17627ba71a71359dcd1e12e5e4f42ec6ddce7a19f3dbca04f91ae36eca69c4c9e98760973bc9736baba33e4b1f3d96525eaf2062cb6d8ca5a5962634c69bbe7a4be4ab313d24b2d1735d778b369b3e8612da7d0cb6b1489903609611233dae95d5b4b3cf46fc4e9ed32062c67a4fe26d755d1c6d943069de5deb30b3d8c39de5de2cda6cb15647cba34d6ea1b5e7a654bcbbe373928a2c4b2b047c8c960d3e5a12c5d2dc4882ac975d8f94510ad333365a18a2cbd6ed79e85cb64d714396b243265b892ce29e85ae90b9ecbe4ae7)))
(b 124
(k 0x3045d8a3a3aa11cad3899451569d15aa2d1ca3dc428ba756c75f2cb051513417cb0c2d6bb1f32f09ed8cf6a134e8225ca70cb40aedcadb28a4592b2c2d732dde304a1156d33e63a23ba39796b2572f08f5db2c29860cfc9dd3d1e97aac97945a192f95abdcac5)
(b 120
(k 0x2169925e4bc9e91d978c157a364a4ac66967aec7636b72fa254ea778d327f1f2ba2367f672862dcb3d0e5f258e88f818694744dae42a6f225781d49030ee91ca869e4e8a23d728ec7c6993f5c939a28e78ed0c578e522da6b79eac45d8b716f034287295f97cf45b97616db1259582cd2a8c8a7e25df491454296397c951bae8e546455a570b232d3a68d30b3a1cbc198b7699a397c6cb196757c963ac51824f42dd66d327a32d1e1a7595baaec6244579dc55c2c59943162cb4790355b4e8e50cb711e5067e366eab10b78d91b27f7958b4c69cf63b13)
(b 136
(k 0x32c5bb3469a8a2bacf13a6184dde596e308f6596315b7959b4cdd91fb1b367ab119614b58b3d7252497d2d922e4d8adc979dc40c2d9b252723363b1b0aba38c36c92d2871d25a956587b13b4727b2b1455894365c759a2cc59aaca0adc25556cb69be4a2963a792b9296911e16e8f7284559d242cda76d0cfa5c96ba5845bcacb1c965a4844ae42cb23623686e51a629edb5d4963ac5)
(k 0xb128b631ce515a73d272505ce5b469b2c34d97470b769b9db64f45bb3440b8c65b4ca697929b71a7885a48c31674f139b2b2c5bb967adb12d6d8e59594da4a4ac5858c518a2ca910b7456994108fb2a82db1562dc6db2cf6d34ed8c27acb718c52ca9127ee52cb416d8b31965158a8f0b148aada74728a50e7e335e6505272822c6f33f19b4569c7626ad1e62bc97a1497b0dce39d324bcc2842cbebae71cf495891d8d8b34b496b8c4aa32d311bae8b3458b772c758a4b450e5a4b46592f8cd0caec7d1f47051da74325f2d59b9cbc94d8c8bcb165b2b6d9413cc45b4c1ec59b2db61a4698cb50b6c69ac51f470c5598b358c7626c9)))))⟩,
⟨(b 104
(k 0x17ecb1124665a59ae428d961b4778b46943825d96ef5c85569ecb48c14908df19f63438cf27a972146858abcd3cb15c851b7d871d0da1e2c50de91122b10914b88159b3dde254518814ed74274e65dd473d7195713a2a2a34bd3c0e6a1a89792eb519cd044e4e261b2dbefd0a18e8bcc758230491164aeac56623b1f127448f1a8e9c9391d122fda89bca19898f92d77ac68216466962ef9288719e15259e6eaa4b087179bc09725bbeda25d2293a7b24a88918c8a895159bbc92df52a33459ac46d09364cbc67a44a312e13ac9979223f546750b32b8c97ea5499ae93506d44dbd29196316bb51465e209aef2ba3065e5dd46e39e95f0b37e955a7897b1b3cb193da8b363af3)
(b 112
(k 0x264a7afc4289d5fa4ca0c7c468e50de38d13594a45f87537a446fc3dfa494aee0cbb8b342b9636b72be21e965b433a242847886dcb4b1eacf498f55b88e9de8910ecf8f8bb25a21c72a4d4247db4a8a4487c7cdeb1)
(b 124
(k 0x6f2963f682971723f48da147ece69646ca5bf45ca5c9511aa90fd9ca64dee510a21c284e6fd37c3c7887b879271831d11b0f57897112f17e89713d4bbc572ab0de1bd4669893102a31477305a1fa292c8999ca5cb792fa59bdcacb13a3943f4f7cd2a843b96961cafd4491b1124b10e5fa4c5fc7cf951b0c2e50a1de735791d10e3bd5e5cd3d2e56450c758246d9610ad3112275872f8788f15f37172172894e79a9710a25d421cc8f5495e23d734b2321cc39a5d6e16f49cdd762e673549bdcac5)
(b 140
(k 0xb1186e508f97b2c2f85f6592f112c3aa855b3e86165f28fb048c9ba32c7e8a98c96b77925162fd4ab949e172ef0a1a88c18c8b93a849d2d5ae5b88b9097a790f4ec745490e2b52e21d66e5678cb196f312a3753b0f1394989347b965ec5)
(b 136
(k 0x8dabc9e8751668569bf44ab941668538dfaab0f6335ca2047e9d4cd71b0c6683ab364a1443ab4c37ae5facb0e57e86f14224dcb4b2977d4a8a1296b314b59a16ba0eb793cc59c1450b967a4f448ae65a33437ade3ab119e4497959a4a49467935d0dbcabde4b891f510cdb8923197289711254566fd15e296715997950847acd62e5ae857d3c48c14236cba78cf92bcc2bada5e6aa569192c51a554a591939db48c8a9bcd64eae5969472334f1ca245964bc97de79a5512e13b4f358cf5983750a2465897a796f729be3ac5)
(k 0x25af30cf4293a05be76a22c542e525e2534b72acd2a15f3d27aa9314225221d4b75486d16e9110a244ca1bd1ee558a55c62cc26b2cc5172b123a2cd0a658656294b0b3a58dd629d69bf410ac37e92512221546fd075b6b95622541be3a1235d4288592adc8e84ac3d56f910e2160a215ca214aec1448b969621c48b94deb1698911232d0b312f4f43d2252c59c3da6952ae33caa19e9537c758af5)))))),
⟨(b 101
(k 0x59cd1d7cbf1a67f92e43cfd3346fb048baf6be43c4ebf6e65fcacab90f3379f8b8fd2e79f9cc7cc492d529131e2d77991335db67dcbc238529bebe2944fbb4d79b85f146b32957e58c8bcec62a1cfb4b87ee4c6d86bb6c37a96f2305da4b1e6238fd1831d4bebe4b91f5fd8c9b92e871da34dfa47c548238baf48bcbdaefb3dd0c365a64371e0d3869ccde4e45e90b9ce2e6eaf8fd2e73b3ee9614662ee647978d92772f1be8717a1e27362a5a1af0d9db6c6b90b6294b18abd166d386bf4b64bc47522db3f4b9a1c6ca5efb3dccc6d85ac3c36d0b7d39e5e3c4516e70f2164750ad76c8a1bc52e8b8ff1cef513d8f91790b5cb98ff8eb7d8245c1d6726fb5c50e3e44cfb2871d8b93d6fb057a9b)
(b 106
(k 0x4146f896c358a669cc0e6c523acc7b9a60df395ea8c75891588aca9d8a29d7a55cace2c21ee73b2cc5e93b6da8e1a18c5992c29c96c5979b25b27a69943287131ee2cd469d2c64b60af52868fcd5d63ac5fa45ae21ca7648a714f2f0bf8bb5ca18839a8752cd3a488a37bbadb6768d98ebbbd0cfb4143a87dcddbe8b8c92ce877ba9c4b46dc5cf7b1acd7a7b14a10a215aea70cea18918684bcb4f6eb6d94b16a4f5ae649dc64bfc1bcc61ee3e1ed0623e63488a97b89d25d1f0deb094ef725a91a1bad625ccf71be538cc518db0cf2fb992c979171b6a3379ee7b1460ce6e0ac759778e9ec12cc19edcea37b91d26661e2e2b25a6706796a6a4762ea337d0d7a9b)
(b 121
(k 0x4ba7c489375c84b4c86b8863b48ebee6ebd4f8bd5997f4310e628cd122ed0e69f17ab325ccc1bc6e669635985f0b64b66f3319b998d730f6326efb37a7c47ec6b35e8fb11f8291f48bacb18eb399732c71f82855d42df35df6bd5f9ec5a84fb5d624dc9721c4b9ec4883dcb5d66f1ae7887b242d7162f137a7d929b)
(k 0x32478822daebf286c94cb6c489436d9722659a26c4da9c8991647d362cc599ec59a6e868f64ac46b8d72d86f4f8b34c87db5c699926d9f67ba18c92cc548a1a451ed74daf44b89759897286b30b3b9a3d16c50d32658a41464af44884b6488708744b24b792dc3c151ec52d91612c18d62994d905136bd3d95f2828b19a35d929b08f628bd296334d8c545ccc7595f0c1b26c66f5e9ed3e1ec234b62f42dac50ac91fa5cec6414b9a3c1f22c30f05478992b96e664ec45a1e86c5598a5286bd09b6db35470d)))),
(b 147
(k 0x4e891c856b032ce30606285fa13a44d4608b1348ab616e322e2961616458a74569a456a36a58188ec7ce37eb4c62834b4c5da860622e42ed623e46ad718911222951ea160842e630345d46df0b5c4d2e13c94a5ca39434b99b8296c47a0aa32ae5ae4e14c58a3e8ebb0b659ed6189b1d3c9ed9c5dd1d1e59d6f23818588b794ad49587d23e6a2c447a8e0a2b41fece5969e8f91b064aeb)
(b 87
(k 0x10c5696c152937e841bcde218dbe2c45ba742aac7278a531b045ba5dd74b15a30485ab5c6cf)
(b 157
(k 0xeb22e5acd36094c40e4616aeb236d31d6c145e961a725182ad45e568f2ce45c508eb11b06567b2421bd8215b036990326634c52b04b12ab4f95c95d6a309e2444f4186d09e931222949e83a586315127dac3196e5620c29606d306395bad46c7)
(b 177
(k 0x2dcb1a4478bcc2187b5dbac459e622c5baedd622c86aed4a231e21f46fa45fa31d4a759b316ebbbda4c7e8fd3e863aa411b4d4a7985321e977584eb8c859f45abcc3586b0d6d3a88e771a947382c55a23a88bb50baed6a30a55185b0a56f92575979d98eb5df5eee51c39e871d45ca387d2730f146e3abc2f362e4eb1faf307d71c2d17b5cac568ad488719a6ad79860b4c7ea854a2b572cf)
(k 0x3045c8ad50c2ecf0c7d985b2436b0c723958309cefd0d634d5234dcea511eeb518c138c4bcfead6790b1be2aa5f6265458b2f48bf4788a1246c556bcc92a1e44de64961639d0f1fb259790b918a315acf8ea945690d7e8c778ae497897b9ed65acc3c7448497d2d1ee751a5623c978c10c13f8648693ed68325f2b91bac474f1da47dbe4a5a640dce4b5724350b3c5e643420e5f4f758d312f7ed3d46304b9151698f371ab59e4b)))))⟩⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker2 : ((((ClosedState 279 (0x800000060002200000000000000000000000000000000, 0x40000000000000000000000000800888088c8180008000000000000000000000000000) ∧
ClosedState 279 (0x2000000068002200000000000000000000000000000000, 0x40000000000000000000808080800888008c8100000000000000000000000000000000)) ∧
(ClosedState 279 (0x860002202000000000000000000000000000000, 0x40000000000000000000000001004010048d8140000000000000000000000000000000) ∧
ClosedState 279 (0x80060002200800000000000000000000000000000, 0x40000000000000000000000000000088008c8100008000000000000000000000000000))) ∧
((ClosedState 279 (0x80060002200008000000000000000000000000000, 0x400000000000000000000080a8800088008c8100000000000000000000000000000000) ∧
ClosedState 279 (0x8060002200008000000000000000000000000000, 0x40000000000000000000000008000008008c8108880000800000000000000000000000)) ∧
(ClosedState 279 (0x80000068002200000000000000000000000000000000, 0x40000000000000000000000000005888008c8100000000000000000000000000000000) ∧
(ClosedState 279 (0x8060002200800000000000000000000000000000, 0x40000000000000000000000000000008008c8100000000800000000000000000000000) ∧
ClosedState 279 (0x8060002200000000080000000000000000000000, 0x40000000000000000000000000000008008c8108888000800000000000000000000000))))) ∧
(((ClosedState 279 (0x80060002200080000000000000000000000000000, 0x40000000000000000000000000000088008c8180808800000000000000000000000000) ∧
ClosedState 279 (0x8000000068002200000000000000000000000000000000, 0x40000000000000000000000000800888008c8100000000000000000000000000000000)) ∧
(ClosedState 279 (0x80000060002202000800000000000000000000000000, 0x40000000000000000000000020000a88088c8100000000000000000000000000000000) ∧
(ClosedState 279 (0x2080000060002200000800000000000000000000000000, 0x40000000000000000000000000000a88088c8100000000000000000000000000000000) ∧
ClosedState 279 (0x8000080060002200008000000000000000000000000000, 0x40000000000000000000008008000088008c8100000000000000000000000000000000)))) ∧
((ClosedState 279 (0x8000080060002200000800000000000000000000000000, 0x40000000000000000000000000000088008c8180808000000000000000000000000000) ∧
ClosedState 279 (0x800002060002200008000000000000000000000000000, 0x40000000000000000000000000804888088c8100000000000000000000000000000000)) ∧
(ClosedState 279 (0x802000000068002200000000000000000000000000000000, 0x40000000000000000000000080800888008c8100000000000000000000000000000000) ∧
(ClosedState 279 (0x80002000000068002200000000000000000000000000000000, 0x40000000000000000000008080800888008c8100000000000000000000000000000000) ∧
ClosedState 279 (0x860002240000000000000000000000000000000, 0x40000000000000000000000001004010048d8100000000000000000000000000000000)))))) :=
⟨⟨⟨⟨(b 115
(b 103
(b 161
(k 0x68c9aa5c9487cc3ea63f5223464b9789f77cec3253e27ccec32da3be7b272ef0507e54dfe41553b78a193887cbc558914bcec4cc9cb7c1453b0f266b36e64cce32ce642c48e4d53939272ee4ed6b9382887cbccb14aa761a0c3fe5213e379d8d729c29d239382b742954e3153e4bc0f9d8f13176f39977033b153f6f828648ef1f99e4eb3)
(b 146
(k 0x7341cff21642c629ce3a3d676b913a42c85b154a10619d8af55a8b5122c178c3c0fdea43c78cbcee58c3b90f21d5d3e2b48eaf4f654cab9ac76dec8b8a585a1f6333b0cbb91dbf8b3a1b2705)
(k 0x2f45ecf4f321e62bc40e7076b83263b071635ec2e4a1fa166fd5eb9c59bc4658735e88ea4562d78bab47a8f520a50d0af19e8838c58bb264250c928f5a1c14648d7242f30e7bcb24c38e8777b9432c67b48c5d7a2771d4e5fe3477b19283d8cc31ff3115564a373b1ae23f6314a8378c3e5ec11fa1932f8e92125f1d23b772592f2c71f0f658e5f1d398f74848e96397c7d862d71f9391d49e362e673172c30b325bfe323cc2ce5f8b162314b1649214f5e631465af5fb631ae0c933a7d673b11d5ec9c5e840af596c38b87b3478b14a2944b86752bcd7a1cc9799d8b6319614aed55c7e55cce0a152af4f7270853b8773d8ad65b0e16ef)))
(b 95
(b 161
(k 0xb30b394bcd830b3a5b065fd430f10d6c57ee4c6e8fdc9e8c799db358f3a5a5c1e69fc9acc9777252252855c9e63f73e2ccc982159ca5310fd5992962bcc67c7ecd7270fbba1c7e97b1834bc18c522e1fd4af343c6594afdc9b0c71929928fd4a53d8792f9c8fd0c587dfea23bd3d0477f1de545fa8b8f12e6fd87cbef668db71664a52f777f869859499c97fe4c3bc92a7b69c9e8c11dfa19456cfdaeaf3b15a4f67664c60e96fd2963f5a6c59a9731ce4f5c6fd09979983a6b14c1cb61634cb5dcca0d0c789793a8fd50e0e2f272e62a293cef2621cc992c1bcf7731669fb79171839392c65dce9705)
(b 91
(k 0x1ec44a5c3d8c344a7c3e93b09717276ad5c8ad529fc9d93b186439648e4645cc5ca893b2767f2394f1ee7122f3bd989f2de0c2d8c33b9977311dec719937f8ef25efd8387e92c39d5ac349e164bcfd1eb278b8f904b7ac5e0b4b1622e47ea957a2f5a62443abf5da78b74448489bc975e840bdc5e8f7096fd769bc3a9dc7fa2e48a5d726b)
(b 71
(k 0x2b4609f42ce2e911e2a525e2457a85856a45fa3e61e216ad52d8c5e91779842d96e34894b2705e2b45e8bec611c488ef7e856af54a7f1e258dfa9f599cc878a55e8a1608ef3e5668716645d3215b1d3b456b4df21934fe0c93c7d8305077238770fe214ef63058cb1d8d6c3)
(k 0x23a27bbc7ec647787f489ae2243facc5eb5de629eef11d44ab408cfe855cc5c8b86bc5d5b051661dc56b9c379813b91d3fc5c3792ec638c7b8c54f85cbbc968539cae95d428c5788ad12d7b06f572ab638ec5e9e244a939c78bfc62859bbd72265fb179d8275dc7fcec5c8fd29e43e761bbd9bf5dd4fa5e0c908f30dea5858c51a6b93f62e1eac51aec187d8ce629432dc6fd1cebd119609638bbc4528a542a2eef61cbc7c83b186634f9270864b4b89529d4b4394bb991d0ad9e88fbbed70b1fa4767717b18ef15ab9873ab6c6730b38b862a14fa4ec3162f6339bcc4993252ccb1fe77778d729c7ab2c7f9dd5ab903bc990fb18ad6597353a9418d4ec3979290875e8ad7e91d5cc1c5e8d73e8a7bbc6092e7d17a8779849ef6f5003632cd73171ae18b932c6ad25af98ec16862b))))
(b 191
(b 71
(k 0x4bc8f8f996a4e484ed0872cddebd7e8476c72f0918e982bd64c1cab8798b37eca6ee93c345886b24eb309eb5f03635e8f12c697ac4598b343877c76c62ce4ebd648dd12f630fe2f99f43acc438c9b1a7c2586b13eb3a78a7ace4e122ef25eafcf6c6bd7ec5c34e2e182878e81dd3f4109f60c74bb843b040a0bb18a507e25af9bd8bf51af4d619c7cc740917ab4d6212c6996c8ee0d7b1711d24ebfbdc7d6705)
(k 0x92ca45e889588b11ad7aaf53e17ae7518c518a17d7a9f5984bd82c51ea9794fa5ac43271d4faf43f9e215b21588570fec15eacd9258c4cb5c05cae26464ac4c54facdfb171662b45e85f608cb568c1a7a7c5eafc11a9c53d3eb364c1c7a93b4f8ed7e897917a5a7d9227c3253e45f165f2f73b2772759c3443853bb4460cb8ba7ec629c6b8a365c5e962f431a9c8b8fd35d2264a7d670525e326420b390bf45ca8c62be63a474fd8c86728d1f82853d2eb908733acc448991de2b4b8572de25c5629e51ef634e4eef1fa1d663344fd72971fab351af4779054c90551b2e2e2cc9dcbc62dec7e91782dbc9dd5c45ed6a0c9e1a6b))
(b 199
(k 0xa500eb9172171fe2148fc1c76c657267042ae4ce4190b43b0c20ed6bf2ae55d7a9719643d6a3fd8a42c838b58599c58dfa42eaf2f61b8c76867216b9067858b962c3d262e52e1fc10757858fc47e1610eae6761be4258fd4987cc2d4a1fe6d3264664afd5e8bd65877d5c9d9fb9361a8c4a5da16f7ebb57249c93d5c92ced7a12777ae4439579d95942e4e93132a7628a4b1442bf47796b62877a4dfa43e7793217270431f8bd65d5d870d0bd1d92d21e27dfb9317aff2f8c117bc30fd41dbc879257ee4e9e4b51f23a929db0b1c647d830fb191f1970b1824747ec2dde86af64e374f90f958b0427ec6bd43887afc65bf464df243450bf57a648c91f2a5719ac9692f8f892ab51f858fd87d8c7a90f2af0d9e8ef7ca5e10aad85a0d867b)
(k 0xa50c9bfcd52129a608c4a9416351cebf4a8951bfc7dde3dc52bbdf31d17e5dc8ecbc59893bdd4a5f48fdac8fd65faef089c4be57a474bd12573ab42fd4a2b59aef282e361c2ca0a1623f2f608f523af17cc3c9090b718838f558cb496bc5f3050f96085f850b4d5afd2aaf1658c91ae64de43be7a27e5f1f20af958879bbc69897b06a247459bce7b551ea3060a4b5927ede47e8fd6b89959c7c27e9ef95e8b117a4bea22f67b55096a05ce475df790ef65c7c5ebe58717)))))
(b 103
(b 157
(k 0x242f514a62a3eeb17a4748eb15d6162eb51c9436c55af4f64c8d717b4117b1d47947171464757a4843389147b15ea28c488a537ac4879bb2de775185ee451eab2e61ed7edb2a6c5758c9c7c47c75bef92c637d8375d563e45a8d7a0dbcc9ddee660c507467706fa0a3c488773d8a094a4303e7b37d8ebf0d)
(b 107
(k 0x23f411639788310f1399c42e8a37e1e7bb98a70a67717a539ed56294295ce7b27ebe7bbe49787755897bc4999b877afc347c886924f73d8df3ad0655d1910d73bd4c92d63265e4bdfeeb3b8eb075cbe1f7333b04978890a5448a548d7cf64bc50d7c3da9cb627c58e167b9b98921645dbf410f71d10bb5ad45293914b0b759396fcbd06b7)
(k 0x6bd0c6fbe435e3b2112f609f3191fe97c34798c57e8b3122d76dc5c609737f8df7c8b717e27d579397c3c294f914ab78e8ff1be2de3af916e2dd4b2f8787d4e52f172f9858b91222458afd1aef317a475622426f62b262e5046485bb5dfb171ae2e5be606621ed932f868928db608db7cc743e56e3e47c9e48eb6e5f0f24a3165e14adb7cc2c6d8b98ab6fc3e5f0d0fd6289f64951192996d8c92f227d66db5ec5c97633262dc518afb156eeb16eff928a73271d7c93d147251eaf924a36c41a95aeb7978a34e45bbe492cbe360fd48b142c522d718abd1e229ab76bb6c4c8974f9375e8bd3b69925b262e25f0f1fe16e5f7309f879737f9b70d79ec5ec6abcdc9e93d9789fabd7e1b3b)))
(b 95
(b 107
(k 0xdf1da27c87b7c7890f758bf6f85e5e244eb10abd112df298eb11d3b522bd2824154a87b7cf6f91938b9070b6a717a772987b8f58bb9c9c8831fc2da9df2df3d91914eeb21edf97b041c58a4bcab8d78bed64be767f122a7528c521f2f1c5f216a0eea578b149abacdf4c843b7cf639c8794e2f50edf13b97bad830d)
(b 106
(k 0x9adf3fc8c92f1f33b6f89ebd497b7d22276d31a634d8a4749bcd5f2df08ba156ed743c3c6b850a1dbeb922e8c91722e475fec56bbcc9d91d0a562cee4a4b4bbcec4ee6b1d7c8accee5e4ec9a8ff4393e3643caaca425cbc92925979259acee1aeb22e47c5ec5c9da444754a2f61ac57a8b1146f94345fc58a8df25de1b2d1f22779f9293b2996f86b14b591d7cc7dd60c592cec1233d5ec5cb5c7dae3148f9d71d65362ce4c18433d96f23a47ea69da3f22f916b8bc35bf05)
(b 110
(k 0x12f0a69107d548bd37ca94384abf47e9598eb5d0f48a3c3fd1e475725ac4ed4b2f12f26b3b52a3e1e2a5d65ac858a57a83e9239123f336f9d68f82be45ccc1bf50a5dc21cbc2161637b185b11e1a75710d0b6b438f12e434e52fd143125c9a9652eb10af913552a649492997a3e764a4c1933b5ad4bc92952b4c9a933b5dbcc1ad63e4e25ad337782c342e4862442dcbc59e0c488b62cf0625e6b12283b58dec610b5551cd9897bb96c8792245c6fc3c43d0aeb69dad0e3f4ff09169c5c565be26ab5262a975c3e76b7)
(k 0x58bf49d80de770f54adc8e93b20a8f868a95baf4828f647c48a1ca38b8852c63714b3b2ab058684894624e1abd589050b38f9222c71d52af442ae5f22246cc86a51069108f0d6244df772187ec9483c743f6d70f21f171bd8c8b8fd1fb17041c9726a314e5bbb90d2921bdbf0f157cf95786bf4b9c5ed68717597875a0e4a4d63637cb9a6afd868df1662cd72bd172d78bced6ed3))))
(b 183
(k 0x4d44b583251ea30dbe47c62b7e3af91f31923a519259c8b91478b0db3dd8c3d8df2db0df30b1be47c69c2c8e91d62bd428c96eb17e47586df7c8f9096c592c14c1851c16e65ae6f0d)
(b 191
(k 0x16b19a2fc28e3abd7c88ec956f070435e8975987f3e57e1a6b3518d73cc10f9d69bf44bb6d6f172ae5aec61466fb9c348e8a2b6df223b255b9822fd9212e872fe322c42fd46bd16ed73cc2fdae11c51bdc51afd7adb08f21b262e58cb5dce1a7b)
(k 0xb725c8b917588372af9f23f2f5b8c161d7c5b90b23b072af1f7c8c143c5bc2e5e2de2ebf1f242c83b050d192305424ec5d865cc4750a4966b5f23f2f1fa36dae3f5be35d7b175b8f7183790fe4bebe45deec321e2c5057c8998bafcb988ec1ebe45c87b7e5eb7d996c5e96e0a925adc8e4348badc8bb0e6e4b83253f177b87ba3c2cdeec31a660860ace2ebf21a35c25bf62eb72de0c45dee1fc436188bb0442d866090d7e41c488431063769c2c3f61f4123f2f0d37e8bd6dc5d6f6b19a29437af45ea8c51afcbf841f8f2fb1820e1fafc990babb0df234c528d35e90520ad35f9572169d2a454898aa61edf61be45f963878bfcb60a3e52d47c8ed5cf761b04f753)))))),
(b 207
(b 166
(b 188
(k 0x30a65106164dead1aecd0deb90b6b31fa43dbe265aebf10310616c81a0d264ac3d9dc81a4cded75d87b11649b5d7e27c4e8d37784ee8dae7b67ac44684b6d857a0d623946b86b91cf75f0f683698930db6b9ed9a1b6930e67b5fadc39d2b2586f498d79295f598b7396bf16edd0ca37aec39daf251b216dae69acc738d73baaecf3daf47389d6f8cf19e5f9287cb7e1e2fc5ca2d66c3059ac5ce40dc637d862046fbe481ac4478b93f8b739af5a634c92a34991521cc4a90a6908547ae5ce3228f48af49d856bf4de1f4165fa69272912e63e2e4bb49ac5aeab)
(b 176
(k 0x35ca2c7c58d946b98d58985a3862d3eca0c1558bd9fb5c73b242c69695bc862bcc60b246b9fa3359295a8d74a2987b08d743cc6d163e4fef23e467cfcc8d1eca30435f36b112be1b1460873558e75d95767af473846e1d62c9a8c746c979628bd858e709373ac5932d)
(k 0x2f51d15dd3bf4ae8df7e9518ede4235f25466a126d70d7a88c1aeaf487be63a475de818ab0b7aeb4cdb2726fc3c5e96e2dd16323393822c73b515d9451625851b514e556d77ec7c4b455b7ea259d7925a305beab5e8c3103cdacc6b9793dafdb604bc3acc6fafc679035e8bcb7d8aab7e8bd25aef186df7cd3c9c9036091d207851a72b1b6fd6b8df1aefd0e56485ba55ae2fdbedb2ba575de475ae1569308155d3cd76fb14ae869a15661b7031958ed852b6b8ef1a703182df17e4b50337cae7ba7af6a2186df0f613aab5990307d55b7d8253d1d6baf4ae844ae5de35e3a53e5ac50b3968b30eabb81b6c4a8c38184eb6eba29ec56fbf6f24d4bc9a9728dba7cb459c0c81bf6cb55)))
(b 162
(k 0xcd0bb95ad45163e3144dd0aed8e86f0e75456f3716ebf33e4ac918a41e6a4ecc0aee7a24c2fd6f65182534429275727b655baec27b795bcec2aeca5469ac59287b304ab96149458cf5764f676b706933b3b27b655dbb42de5622ddac58e97d116675765460e674aca36c25c64a315831d08b5f9575d9c73d8fb5c1dd9e31424a19656a927b415db5c2a33792b24ae95d1cb3d62e56d35b862b5db2fd1b64d586315564ac5f9453532b5db146094562aac96aca1571fa2a169ab0df230dc64ddb2df)
(b 160
(k 0x2ac969fa2f32d25a7b17ebb6d8ad19eef62acc3f5b74115a41cd35b86dadd8ae51f23e43245daf5ce2ed8b79598cd2945da72fd0b7ab8b77e956256b75daf480a565e5fac56b8adb14272ef62aecc972c743f437aed7a2f5ba2f45c8ab7c8b32caad5eb9c61b8d9e2ec5db9c5d8bd14abb73addae186b716ebb6489f16f572ca4f49ed956e61aed9a5445db3496957bcc058b25)
(b 158
(b 174
(k 0x2cc5bbb476983a6830576db96b243b59e2ed9a36461582db34d5a1a71f5e8bb64c0c598c97694f69bf455939bc8d32269e36473b264a31481b25caeb)
(k 0xfd1ae2eeb3030db608c16fce4326063f5da5f5af452fa55455acc55b0ec119eed8192b2b62dcb1c29db036b855b05bf351b613f650f61edbf87608c10f6c976cb4609450c9abb33652ae296a232303a2dc5ce1cec91ced79ac946c945698bb322430f661d941cd7a17ae737cf637d5787608d915a305ba2f59e17f571375b88f56aed92e715a51df2cd9284f95756b9c56b3455b0422eae1a4abd84abcad762ec69d65fab71767eb143f52ba88ddab8379e473b64648cf9fab42cea30315ec15d9351b22ed6e3255b994585cab556b16b8bd17add14ad7176cd06f739ba2bd9a22c9b88937aed92b717616e2ed56dd5e89f0ee47aed92c1768df40c62956c11a63f460aedae55cc164addcb1d))
(b 173
(k 0xd724ac9162cf0b375b0c5e9162bd3e35c4dce6dd1628b5b8c90f95bb4d661bf6b1925b20d862c452be4671663742854ae75887ec757a9f23a73b0d9e7b0771da836e8b716ee711eed13e57d1e30d06db186df609851822c5cf256486b0afbac74c14959a574aecd57928e4d6a3252624c563852b24de022b2296f3371c559d463a1a64a2ca692a2a59c95557cc5e1caccde6aed162928b198837ede72fd1261594ebb5de2c66a1945ba4c36cee4b73cf5ae2d44eb045aa643da94ab8660cef91da773dac43d89f13a7b3b8d737af42d91d338c13bb0d9ebb14a0fac339d823047c8775694ae7678dd6f9352c45e96b52cf425bf5a62349aac498d5440563251629cbf45d935588912af595ecf5aeab)
(k 0xdf6146cac49db5c98be4b2987552f22eea255c58d970a55cddd9587251be2a325738e717a2626d5dac5ae2aab769bf45e88f106b711eab608ab95612d76bd0a51769daab059e2c4bd157bc8abde66e5e6aa16e83adaedae604abde4aad959aed))))))
(b 127
(b 166
(k 0x2c4629551bf51bf93db393d1634f59f86162ef35d9eab0de1bc6bcf56233d8a2e56e34c7eb5cdf2aa2c2fd6fb15576b0df609192ba9528e75e7f1d11e51cc5f5caedf62cac6087cd756235d5623c42b5c85a542d95b2d11622dfadf08f779be1beab6ea7c55b3c5692b35eba2aa9f6fabd8a34c628c97ed5464c94545af1b10a4acad6f4b)
(b 162
(k 0x12b2570b0ab10a9d69bf44758a315c64745fd1eab27b6b26e476375b17dab9579b8c50debbafcad6ed718a256c57184763623b1b9bd6c7e8fd3788edee6f2b5bb244ae3a305b638c62be556df)
(k 0x33cb71573b1521af59608a96799a57c6dd6d76375931b29a2de5a40d3a3f4a6895ca56ec525a4b5624ad8ac9758b716f5b0c196d345bc0c2dd92a527a3255b81b5c7ea522935b40d92eb8d8c92ea2eebe35d575709f6092d2af375bd6e3a6fc1c6482cd07036d98a2749ec1d6e2ecd331556554fd1fb75306314df838aaaddfa8f1be37e0e206c97ed446f8db7ecb696324df0b76b95f564a6b15a62a3372b592fd95c64678f9292912d6fd35c5252575b256e2b45baec4656e95b25b62dcbfa9eab2435b0b769cac67893a336153e96466568515a52d6ec9137779372435f95aec3f57618d5e1ba9cd856e2b4570e74f242fd55dad8b0b)))
(b 223
(b 95
(k 0x34c47b5c4f847b1427c0b96d662deaad7cdcfc8da1e5548d955e1d762f4f3162ff7514a41dae0bdb84b25a39e3e30405b5e2fb711f73b3f57d190720e8de8cae8df609551c6fd6bc7f0e484bcc651b1be3147eb7d122aabd6bc5e9f4b1764c42eddb1b2bb1f818c520653dde215fad311d59a2453dbec128a4aeaa5e63616f797e9512f3579eb5e2e37e1f3b2ce35e623169e33e7a35cad1016baeca7b1461982df3f63241c83b4e4218ab31fad72ba37d8635dfb55155e1d3c3f87e8bda6878912ceb1302b76bcf62e2ab571864f5a652daf030fda5c1c305be6bc647ec3e3f6b)
(k 0x43c81a4c879ccb3a1e474aae8c979b1ae4f5cecf16650447db6b335e0e4746cc86168795143c39887edcbfaf096edd7f5f3792125b0740c8e88fa3b0343cae43d3eb129e41d8287b0d9f5b0c32d8cf1bec3a788fb0d4a464a79172aae71ce6fc1d865b6085eabccf30eb76bd2c499b711e93598b5b0c6b907b5adc8e43c8789c768c513cad6b378db21e14b2d43db75b18a2950f3b52639c87a4c1db2d83a1f5b2bf2b05e8c6d95b4f93b498015b64dd6cdb8d9b3a4caeb324f6b5f8d72421af030eeed8e859c0e368795c8e9de9f0bd3b93e14cde06ed78b1de3b5ce192c113e68ceebd1dec5ad92c538671da77adb0d9e33f0ebb))
(b 103
(b 239
(b 179
(k 0x5745b9172af4f9b2a33b0de43e7643c9dd84a2981a8ebe6f7b19b6b95927b5d87959839558cddc476a285885ade1f5b0df878669dc5d56ed7cd90f2a22961eb723c6bb7d5635c16ed7bac1c7c873b5d6f0f9b835eea7d1926f9af0f5fd5c9f8b7a8a9a545fa35e7a5746fbf48d95d9d8ebb5ea31d0bd6bcf62e55e16183512ce323241bc38e6c41a956ed71756ba2efd37e1f5f)
(k 0x35c5597b3af7f8f95f2bf7f0eda8d563b0311dbc93f1aefdaa91f0c56bde6362c25deba35eaf79928bf2ae2dc58aaea2d79ec5c6f8db16f677e87eadee20b75889376b5e3b0f1179f9370b1378cc9e91f24b514f5aeabb8892d44818b31675bb5e7a4f64b1713d8b8a592c3c98951928b32a2d743e7b0b7399f0db819af192aeb2c2c6b8c3d5857599651fad7a8c5eaa514a2b1aa51fa5563f032425463eeb0d785cf466460d46324661edf83dac778d72a24b5cf1f142598c1ae8a8c6dae4dc4deaed709fabb3ddb1d818c11b64dc41b7d837919a4b5b646c5296f1d64bb48f818273d7d4459ebf3f8eb5d41839270d96dacd4116ed7858739576bc748eb0485be61f5b))
(k 0x1372ba4de1f5f2a2af876afc177f36e2fefe4b2acaf870d7e832b8ad1168f378e1bf48ccf46bc7c5170a4667b7523ea11068f1fa465b70f3d8c522e16f3da89898788c9951f47b5c87b3d562328314e2950620cce470ab3d8a5419f452a8439d6e4dcce37d070f61dac545ae46cab8d707b23b763e33e3b510c18fa840c33913edb8face060d7a8cd4305af1b1da2c4abbb6a31d17a40ddb21838fd18ab31fad785855e3a8590b64ade1f5b2323b5252af1907babc5ea256cabe6cab9ed1e5090b10b9bb5c85b256656436f5d9bdec2deb25e6bb770f96f8836b993571f227a02f366fe6ed75bd6e1f2b))
(k 0x167470ddab917a7f2c5990f29ec36f8bcd3ca7d55af9b2ae37dba1575bc3d4f69a8c45d823b43f88f2db05ba1171722edd2363062ee36294714b4f305a61fa852aac11170b319c3b14e58af5e8ac85a3253e2e22ec569a2dae2321ff4645ce3a792c35e2e8ca7d9f4b26e8f9711f3591af018d85aadc2ae275bb5c8fb7e1e4f433c5eb5c4f6b3bf1aeb3ebdfcae81759ddc1fc07ebd5c628c5948dfbc9559ed3e2f3b1fa3169e9e8fd3164a34e4261d652aac51a6fd15560b7e3242c62b5c71bf4df87881acc6b9867ed546bc94628d7818cdd55bf4f0f959967172bd6bcf62e40c71871c96ae4e6ba3169245eab8507f6fb0c4656617b176bcf44650f6993911b176bbf63f6b)))))⟩,
⟨(b 191
(b 168
(k 0x4a43b451d3d7b1d20e25a245bebd089b0b163aaf0876e91d2474f33ddac91a6305be2ac6fc75e24f4abaf5da3271d33d8b051ae2444a546df5e8d3252933758afb0df6688ecb57a4d5f62bc1ee9ebd17aa4a445b91d25ab566db)
(b 172
(b 99
(k 0x2f448c143d9daaf3ac1eb244156234db60be8d13f0513e4e67a4b5eab4508b1608b90af6092158b25da0f67511b2115ef114f1db673a87b58af5b62dc4e66260af460b6c488b796c33a2d9260ac5d72d13e11e2f53f6f1d8b71221c53e64e72bd16f96b6cd62346bae5573b)
(b 95
(k 0x6fa84ba95949b14968d6a7dce15ae72f2c13e8ccb9c9e89f67d8d22bd15ad30c5428588ad9eb9c286eadf13b73bb57ab913e2128f12a2450a6b769756988f44d6a1333e93b35b14b393b35c25ae20ac5788572eb4f0d69f126bf0babd2121f4460eabd47b05beaf1222dc5689348ac57e2444889111ab43dadc4788f3ea0a6eac5822843494f24dd44f92271122ad13e4f5233915a5089d6eac4bc8a19e92d0cb851433d3d8119d53e58b057aeb)
(k 0x16325a27d92b116235da6565bec509f5e8b713ebd08b1dac66e4f676931160bf09589534980dcf6b12a688926444d6bd4f9115bb748289724d62212b90f6bf20a935e8ed628a10966bbec76b253ecf0b90ad40afdb608d50b4c57b7d6e172d35889f20afb1427b1512daca53dbe2b52196ccc5c85cbb4be12e762e4a13668f438a12f2b12433d7d87b1da8f57c245670a2845dc48af2127529edf19a9fba896a450a27a4edda751da9f9c9ad7aa3)))
(k 0x4c4f126208fb1acd92143412fc27c9c9ed7a1929d58acc5f93e21d62dd75cb4769316b8b117add41cadc25d618a9d78c8453c5ebeced27ad7156df058b265a2c5162f556eb83c8c316b29d8a31bac91be2f48897151ac5d628db7350ab9bc065a3247d86dcb60e73acccf0df5e96f9d8eb98aae4713)))
(b 186
(b 120
(k 0x4442ce6705084cec7dcce6b1b0bd337339e955808eb8889d88b99c166b1f236bd8b3444316b31f11f3bb191111f3ba98c513edd0d63161e3151eab0911bace662be131d18a2445be3a5be766b082d957a8f5586b678bd23afb0b75884b5ebac4fabc17b1d9dae56723)
(b 140
(k 0x55c145a89dabd831d17e47d55608db20a3fe3b45629b45588faac55e4c5ad4c6098b338e8c119e595871d91a742ad828992d25a5fb6c678af6a87555b04478af96b163aad129157974f4ed828b11622cd8250a7c30d832d142ad13ec5060cf63ea28b7b296596a463abd)
(b 132
(k 0xbf2363042d586db30a2fe3689ac49b35246122ab23e4f646d3156c1588b96d91f2264cdb71d20f2361a746da0e4b62216305908b735482aac2db0e4640426cf42693525ac33a8c34b70adb8e899c7626ad2964cd572c73b908b313e5967b052ab358f9338d88fcf48d93b15a39a6f3db1aac8f8b15696a6151b23f3d48b544b5b6888a8c6e77531514f93db291b9d9858fcce3a16e5b13b4b93b3f8673dacc9d91b15b3d8faac8e89513ab3282a18f91f96b0e46bd)
(k 0x56484dd43aab43895a15b33ab8a8ccc5c84d56d8e3f3d09a2cdf62cc55b16da2ce7ad3142616122c44cd1e97075baa8c8daddaa2373b1ab2d5993b47d2d23e1ed3aa161b6c99859abeca15f8f628b32b36315e2e587238f855dd67623c55abe122128548e5aed2762b5f64d61e2745992d11f3b6a91d84af42124d8eab5b611f3b04d9dad484c85cf13))))
(b 196
(b 175
(k 0x8d6fabc5bec6b720e41db62bc78b6c5bbad824ec56b6da61d4489ec9d8a1968c64b4f6b113b4badc476429f64acc898af788817589129e2b55e59d664b450bc51b328b1266af47c742865b0764b54245da3b592cf16a508d320a4d1aeb520af111b62b7d5e41c21edeb775aac988abb88136764865af110a4ed5e4b5424edfec914f1033196bacba889ac967968ad3b89d7591b7fb7e3a28496ab415b7557b7c275b62b5beeb838c3ab456b7dcec3)
(k 0x12925a9eab632476cf6c71d1fe1ae36dd705908a38d3a7b14db8ca262b4d98b36e882bc4af5599b6ab04589596dafc5b8f16a8ad2cab36d8b2acd62485dac90b1758c919291242adab8ed1b6b50b190bc42ab9b56bae5a4f4eb1e2ff6fb0c6494f698d710555e1c78cb642c58ecccb9973bf92d226a123ad313a37562ebb789e91d4eb0c9eb76ae416971126230dba3265220edf20ed336e324f62655c43eae2be5ad518a18ac950991698c3186db18f96ac5d62cc7dd5cdf9eccc87a6620eeb33b8b3eeae2bc838c958bae5b538ecdcb3882d8e4251ca397182aae3633cc316f618c930cd733424698d39e8bbcf522326f11dad7578df6188daddd6ab18234e262b5d6166d3186a125aaf0a7abdb68f64b563b3b))
(b 206
(b 175
(k 0x2fcdb1a6565bec52c6b72262fdae34c3db041ed7eb113b69addd651de241c9dac6b704ea451adb28e4ed2d2ce9d2428f8e9418384b97572b164acc898c515e8f7888d0a623566b97592d15a47d42af14f3facc5995f57933a3a3c8dae496c1d92d509f6b992325e2cf336468eb568c12d448ab44f95e7f942c911f50bac2256a36d5adf2b86b1bf592f6b78dbb3cb4968db6f94588d8d3a13b1d2d4b1b7d724b425aad57b7c58e5aeb8382b5431d23adf1431373b0c5a8859e8f1509a641462c746bad49691d62bc47893b0571d6291d5fb7d5e21462c74b52cedf5c85a8af25b6360bc44ed12df618a0c1c58848c75aab90b923a9158afc8d91d78962c1162305065155a6fb0dd6ab)
(b 172
(b 159
(k 0x4f46db7c4d5a6eb1f615ed7a98ab0b96abac5d662d7b1d1c6a887d98d55788b315f7330ff5b82bcc6d73ad56162b96a99f3b)
(b 183
(k 0xaf162d311aeb1923ad8246d863048cad4909fec917e36eaa64bac4f8bf55b5d23570c9618b3192c3359651d664a45aa35c8f1af6f55cec5a8b324291242b56d8911924d583590db61bfc9dc85e22344ebc44eb6c2457e6487d60ac5d72d0b3698db5a8ab6b9574c496ac496b6dd71f0d56989ebac61b2562192b104d75b04cd788a2abca3192b325a615fec36dab4648db578b2d3d2d1573b908fb698b915ed51e2c37fb145b8b71fecd518c50963165b670db5abac89cf45698aff618c518aaf3ad56df)
(k 0x5dc7f90f13aff2fe2b6ae3b17253d5e63cd8c5478cfae45898f8dbac6bbfedf3b18a16c6fa2e5a30d2d1b6df1be2259255dae8b1beabcd90fa393d16255e6f9b0c55599f478f8b1888f10ed6b967a2dbc60a3c58cb677630dba093dcbb2610ee72f2c3ab867cd4abcf6c62c455d866b889751b38fc3c5887b156d7b1d5cb38c3ac8b2b0dd72d9b8cf30c7891e96aae775318a15f7b10a496d96a55ca9cb5d62bcabd8de255cbdcb622214b527aab8c928ab928ac3bd885186b1b1bae3e34cb38af668af60bc4468b5618db122b15cbac5095736a2cd1b216d89111eb17589169b2676d5)))
(k 0xab1571b0d79e8c915edf34e33332824f5ae5065a2bc9d965968af61aadbe514db355d71f2aa5dca3cec6f8751bab1758b969cce36192d54dca792d82cce4228f531a634efea3cce3258c64c649d8d382b5c5c8dd62857c158630db6df28a2c6122c4aab4e36eb8fcd43adbe908d71badf8ca6e46455b7c829478dbae3f0126a37430d624b5931f0c3b0e5a8c9aea641490d8c25cec908dfaa92d25b553589d5c9cec31be73875b0efea323230dbe6489f13ec375b76663243a90764859c7d2d5cbac9dbc5ab11)))
(b 172
(b 183
(k 0x4b4a78a1b6d64b1963193bba78db61c845598b8d8c561bfc5ecf44f8bd7d89f27464a8436cb6b5618bd17a36c9bc50db6fad546356eb1a6b555850b0c5ea8c848eb4ff14558c96188dbaf8a4d1aa6199c685863b5562f546b542e746b8d7428b51564ed86bdb3913236bd146db25ab1758c50a347bb64235475aac50b0dff8913a3ac7b4a839bc47b50850b0dba28450b0daa414dd91927bbb218c3112eb2d91b7fe6c72d6ab7d4c4c49a47ced56c127a2ddaa36c714b62e5febd10eb15190527c7584d5ed3c89ac4162e726cf55636c1c8b126239c38c15ebacb78f196c853d2623365070adb26bfd86ad)
(k 0x1a6554aac6dd63ac49e6401d830f9e95505375cf5ff3b18671433a4c16d22c31be1ed928b1d65967aabcd93d19e7b185ac855b5c3dac67b9b19e4f557478f893888ed11f313262f51f3d9dd8cbd8b127b5f11f47b18c3888285877b0e62b446558ad618b15b85bafd8e6e11e6b10ecfe4c9e93d42963639db54c297f1758297561a4c83ab66a24c2ce9c6eac6822f41eec6eb988dd15a66eeb051562c527632c6c39e89315a87a386ee8c24d57632cabc87b75941b38ad9e8dbacb0c1ad7a22d622f67afb9b88da1428f3b3d11e35e36604479d4a19e93d76aac46eca3ae7ad59dd4ccd99bcf9530e79bb19532ea54dd7310ff0e6eb988bd9ed8c28d7afba395517a9f076dd4ff5e8bd58a8c488d717aff5c8b78ff47af5d6ab11a18d629eb567709))
(k 0x11921e43e33331d643d0e596c71f0bd5c8fb2ab4f10e2ac5ce0e9e37d864b5f71b2b287c64a7c866621eab44c8cc866e3256b1cc64875b750f8b0ab75d8c3260e75b0e3f3527a58dd636e5a4f455d5460a3d0f1bb2d8c855b7caaccc355d7411425466630cbfae507a99aa1e2abb1cd423d7a59469b5eaa43dce16575aac9ab5ec73d2b2186df99841aaea626a595beabb19ab2d8fc14b29558d8ab1be34c5eb7c4b666eb55c6c8d8eb84c866b3b26a3767a3246e93d6fb0d37051586df8f9aea62e4359194e9cec30f62fe0add9993d2aa8f41c8fb9dab11)))))),
(b 136
(b 158
(k 0x3f4628abb16973929b372ba2ccaf166c3a289b196ad15ec5758a5a5c9facca5b2dfa30423e965b566c572ca44c5864f60a4fc56d5ca1b15d7212ba30c57cafb16bafd2daae9aef79f830eba57d973fabc7482882b2eca246925751b20b0d166c362861cfd317bc8c4d5fa28447b16ba1e43c9cc58c1596574ab89b9fc75822c460abdaf1f)
(b 172
(b 183
(k 0x66c5e832e2e8660e362f67b572fe71eaf6735e6f2fe23f1e50d1b236b1968d311ec520abd7e95546c5ecf6ae0cc47b26775f48c5798b62aaa50e6256459dbcaad5c15f8f67b093f5645b98babd9e369ebdca18c962dee18759ab8bdd8440ac65b37)
(k 0x48c26d2e26d8b8b91f91cfc9ed5c568d3798ad6689fa6d622c58a2bc5793b15f431deac5794311ef71633b1de4c2f52e1ed423255f7b091bdd7a3dd429b6089ee4c5b88dc5c5e8bdcdbf52e4ed9e31444af440ac5ef3f27a315623373f7ed0c9e8c5b79439fc8c46d5e3658630d633759de49893926eaf8d857b34c19e862abc9f995abcf562d718a3f433b152e3159e3164664cbfeac3f67f79a1847d7e762dc50e2f939b93d3275f2363367b3f50c2dd4337abb9466848b0c2cd87551824b59a11f5148943615e8b314e14d5e23d668d166c3628af1661ee675ed843dd7b315889126225d42bd1394488f50b14578955eac41639b9fb4dfb5d))
(b 144
(k 0x35c576524a67aa51290eb2d64865bae7ab124213459847b2d92b13065a13b52ca448c843a933489832daa858cb450d144a5eef32673b1225e5422458290c167abd2662ca972b33d2b32d609ae305864cd17276916485ab25ca47c9da45d71b16a1633546d2d648b32428d93396b26762470b2331b15e50cb5e64d4b0949a6c8453850c35672d828569792dab1599972d2c3212ae5e56665c6dd6c5)
(b 186
(k 0x34cc68eb1366f27a599f933358a5a465a24496a5d6670c8fd848bcf51b12e99bf542bd0970b3511972d568e5508fd59b14295995e8f327aeb4c49ec6c5be52fd173338c5569ee4f62e3149ed0dfb87598ad47cae91f75bf6ea2f498ac4aed84758d3aac6c35cb3799d62f55b3d2ba25dd65758afd9f83657aeb1221ed2f5d0975e94382b2c82b065a810b1628a52368f91b9daf4968af8db15e64c425eba1cd96bd11f5796d9db15d62944b69255cabbae36c5728a50f2b34cc4b8eb58b2c5b459cb50a10a21636e57595752b15fa8f)
(k 0x13f0f35eccca98f312db0cc462bf666af30e2d71f252988b37ea6e9630f6509646deeaf9fecc8d8c999e2c628c92ae4850ac54b8c53788d326cb2376d5bc6098b57a58b319a1668562a5cc9d7c98d2e7ee52be57ea217f6bc7c59b96964b434ef31b9faae1827517b3d15786c6cabca6673b)))))
(b 166
(b 120
(k 0x1550857a85cabcb710b1b7ed742ab1b9a9397ed349a8c521ec17a88f23e8d3f49fc6d726ea42f12360b190b268a46e76565fb1327648c72a3e723cc2cd379f4ec8fc15ce3f458b3446e762ce0ac16e89920a26cce5bcfc2bde6ff16f0f16e3044ca14c6122990914ca1686b3096122f3cf923728afc86768f5ccf48f99b9b8a8d0c7f921a1c4d625649dd9c57c7c59d1f437e89b26eaf2b24ddfeb7091afa3e57e7659e468f8d8b116743162235225450acd1361ed5e2f4a1a3566c11160e6c14684db0459ae50ab72be15f4de0d43cf9237295f9da3e7b1d)
(b 140
(k 0x1ca48d5e8f17172ae66911f52d1efd30c5093f8794b112bd15ac521e9921ebc93b94a85ea2436121efd46d7217ab36e8bca849bc3e3ac90a164859e1442cb55a6e89aa1572db27e4ee7a4b4a595957b948fc148fc3dea25aad2324167e4b496d649ecee96850ae14332dc51aaf2857230c8dde5592be59e460e73f9babc50d1246c44b0e7e4fd962ab19a0af4a197b8c88f17aa1ab850a5457ab42c88f56b2abd9fcf63ac1)
(b 144
(k 0x5742b63efd243131458992d2524fe5b558295d26ea1d863a52c25e271d7eaf4ae93b96860cb49bc76c2514bccec21b235ed64269572c33f448eb213fe2615d2bb1d448b39daf6362e4286831f297354a5fa52490d348dc74a1cb49f88fa2a767f8b34ee431358b24428b94a96d2ba50e3b615e93510b2927f1d7e9371622ccb1a28b39db249f93b8fbf48eb9626d313248f0a2bc96ab452d5e9da3d662b5962c49dbcc4bc1450b0c4de3aaf6089dc7e1ec5)
(b 112
(k 0x85243132764ee264ee5af31fab916634c86a15fa27f21898b11662161adb96b744294bb68b317b233164fde69dc86265e43ad849da8686b6c9dac42ce771396b9c6987b9edb636dfa36cabb4e265e6364fe3e46e4664cd9242b733d5f9d9570bd166d3bcadc5990f21e736db666e5e473d74969411a75db08a17e8a158d5c3d8db5899b7ecfe871d)
(k 0x11d145a0a72db0cd478dd6d93b09b60b7460b9c73b0c50d662435d5551ef38989b137572863c9e62873d2ab51739431733f69850e7a545629b058a55cef316250d5a272b32ab5125b3f4ab6c33d66d3609977923e46e7e3ce7625a2cf2761a1d74b09439e937232a8d9cff2a33f26ee1d5c96d0db62cc4bd5c89cfda7418eaf44290d4a816d671f2828fa76a1c75b62cc50f0b1d1671673b283438eaf5a62c4678cba5ae45987b895a5ace3e4ec8fcfc1eeaf438eaf4a193d0859dc7d1d59ab5cefd)))))
(b 161
(b 187
(k 0x9ed04b3ccc2bf3959a66eb17a23dae55dea1663951eeb15799bd58b1b0b36e85ea8c9719e3269741192c12ce2f45ebf697337385ca8230e662b582e7060af6ae315792c2b1a5b25ea52c17aa352d745c8539b459d9c36d5e9655d2f33395d72d)
(b 152
(k 0xd31a6dd15969bd5310c919fc385ed06bae74d95912e5cdcf5d19242eeecb16226f3f41a58db192f5186e799cb4b5905a08eb728b911c5ea5e6729)
(k 0x3d5394cc8987d7594b7ac845c9eb1926f2916a42d922cc5ca3dae34c6b92164d1499c15eb49123478b32724e6ca2734b11f579085ed56536d758eb2aab90db699572968f75ce46bc1e8a2af21166b99ae525eb23828b924626729758eb73d9662ad2422d44c673234a6163945aae4dd8c939186dd8987f29624cceb320e971522cd7242e0e6ea644b97248e0ead2464e4d58b959d0dca8f758b31838b5dc246a54c982c324252647057ab14546660e24894156b26624d45a95973c4c9c856b2e962966e566670b1364155a2872315b4b838b36eb25b6244c524255c4f57b337393362c15ea36c5ccdc82d0c25eee61897648b35c98b5d0ad918a312e1cd4777a5b2c9c89106f4dae6862166ee51573d52e0a337dcca1a5e0a4dc51d2d8672ccdd72d)))
(b 121
(b 183
(k 0x23c518970fd5c23a97cdceca591d187c79b93b4b9552fe66e6f1d3d425cc35eb9ec215e416e7c7a193723b55182f5a6cb455e3a1ff1d16e1cd2e59a344b95ec24a6e655cb9c167a24626d2f1d58875c7444bd4e761ab4568d623a730e6db0b5b0bd55e224608f505a1c9babd86c5)
(b 162
(k 0x64ccf14626cde1d470e3a911a6fd15ec54b8c967cfcaa9938d847b995967cec8f8d318a957a8b5788b57599123e7b46c8eac59337)
(b 106
(k 0x9734c6dad498a322bc968ff2cd2a2b682db8eaf490a8226e0ec915e2255a2bc5ea8455caeadbc8af5048ed551ef10cf598f14d92d47c5e8bdbcab4508c3bcb163a52caea3444de2c315b3d46e76f5)
(k 0x1d44e5d623d92911633b30a3d55ec51624757a6158afd19ea48eb1d6c919e5a2f44d9572cb263e26dfa26c758bd8e9646d8bd758f578a44518eb29a96ad0de29b29a5bf5121371d1619e8c958cec5a88d648c9588cf2d1462c446d5a9632536ad2ae26e7e4e696fd4bd04488c30cf1f20a915e8c3568b1186ad2d430e960f99e4ed2ebd7e939162ad1fab508147c2c52ead13f2dbf5ce5848fce48e93bb091d9cd048fdad22bd2c22731f3a88d4888f272477eae5d64748ead49a856d04fd2c32d7392312f798eaf44a9fab96d857c7c8991b75cecb9a964752efd6995516b4889689194d0dfaf51fa5767648c96cdec2037931635da1c74b989fa5ec21faafa1c1d92b3))))
(b 106
(k 0xff0f2b309ddd6625e67ae7276246b38fb4cc52764d65a4eda64edce47469cd56a3948eb6d5b1313d828af588ad15aa514ab1738a517f8eabc21eaec362bd48988eaf48eabd6223b1f8d88f23aad246f72b22bf1d57c7e7ad723a20af56288eacc8eabc44dee9b5e8f52af1d788f326223eab191e64c5cf132e2f10e58992d82bd46beae575ee6296596869d044157b33b0c751a4b447543131ea4ce3af102f6f32d8eb6c17ae796cc4137572eef78e8db568e717b1d648bd7a896c75e36111f4b5e64ce0b733d90713b73cb441e62165cf131920b36db264236ca88e796a6c79a3c19d3682acd7a4d5a71d2ee47536192bd9d8ad728bd82bd5623cd1d23a4755a9b121798afd5e3b771e63de3aaf1ea48e3a4888596b949489756957b98f5969578fc148e9ba2bf21c9cee7b43)
(k 0x569135ab0c4b6964cd8630c295874b50a1652dfefd0244d3618e8cb2cc39a942967ea5a66977eaf4a08ad998b5236bd898e7172951338eaf465ad5fa2f45c89765ab616db2362ce3e4ec50ad48fab6263de162f4b17ab4c3a847ae55a1521ad2ebd7e9eed7))))))⟩⟩,
⟨⟨(b 185
(b 127
(b 166
(k 0xa120457c4c325fa46c37dea5ca4c69891649eef64f469bf464bc6ae0f549c6c64bf696b727244cabcb5ea6e864d3464d5e3ab10739496d3c445b7d7230dba3bd4d11b77d14b3d64569027ed5e3ac5)
(b 201
(k 0x40847629935296b3361f07e7341b0c5c891528ad2d4b96299b58a4c5a8b523aad628f510266d263c439bbd8aa12723163aad6196b14ac926a3b18add58a1c9487b3c54a4742b4e75b21c4e552725729362a5ccb96dbd87ece4f51eaddc98e3167a6bd7660937ec1c6fb74f58d8ef8c99943e3a5949ce3cb68c918b91d9decac89cb14e6e1d2c8e94ba28c5ace0e5ab7)
(k 0x58cb496c1c7edac2c445b14aca4cacd542c636f59686fd14ac8c3d6706bdcb63a46c8eb7cfd1625ee3b2dba8ff17329b5bbc34dfa325be5947e8d4596968d37e0e5ed072826fbd6523147ebd6323146fb25598e959336ff61c5566a59c261875b20ec525987e183d9cc33a4edf830ce2b2fd2c5ea5160e10e4b6ed2c6295b5482f64dee5b4d1be54652244b8ae45bb76321bb6f16e41f0f5b1d641d3a63d726edee5b0d1fa4b46fbf47a8f59495b968a5b14e7b3548ef18a970ed16e731be93bdcb71e5b4c9c74c796dadcb6b237c628c36fbf6d739)))
(b 107
(k 0x11728b1f22f1d30fa30af531fe71a2455d929c86fce41ab39629c7591be71cd4285ea8eb26ba1d7391923f67329466d6a523618b777a84eb6443b74a9ce65a18af51eb191922aaefc3cb5e65345365b5525b0715396ce66226c9c887abbd4c191755d0eff0d9d9987c186ca1d57a9cb63ac110664cae305e22f267778f11ea5e63aef01f3387357badaa514a125a9d41c96c75924b454bf4c9ce47e8c998c1dc6b32720cac916ab918add41c2d65b397e9932b62b6d9c3cb4b2963572de6ece63aed1b3a68b8c7d1d38c838f58c8df8d8f78ed3466c5c7a8d97595b0af535adbf39c992d25b6738c7e825d4e5b4d5ac6fab64b462bf6a739c3849ad49aac46c8d9126f53399bdb93939eccb589b1ef8e22f9b56c6ce0c6cd4f9a08e93d98ec296721e63a252df83a24272dfb5867db8df39a8eaf0f)
(b 97
(k 0x3b44187c1ee436295c449da2e245e3b7b5b876ac7163322e528dbe4d6e475da4b4f525b1d23aef0d98ed848ec5f464b19a3f483a95da3ac4b5931d22ef51eb395887ff4c7a9178e91fb5e8c4762e76e0c21e4d6e7b20e4b63a5ad0725b1d7791941c7b97996c769a43c87c762e34c60bbc629938fbae72d5)
(b 87
(k 0x3c496ac4789e6d521a475e21eac9589ab8717a528c96092d668d514af5759be16ef571d74ab917bd8b1a997bc5d048e849b6445e3ac95899b2ae37f37b35b9171e2cd1ba2c62ec9162eb6ac3c7a8b9648bd326c912d64ecd8b7e9399887b95796d363aed)
(b 217
(k 0x83ada5c41897198bdad9bc2c5167b12e5ef4666eb6324798dfcd99cf6b71ee166eb968c18bb545b85eb792dc385732645dba1bc593112ea523ab7374f6584c783312f8f2bd4d4b1077b1076fad8b30c58d95b9694b8b8ec8bb75aa8716e1dabdd191d15dbdeccc795c8794d528c15e9bc6cce48ea1eb7ad8c91daf1050b26f659af4c190fbdadcf64c452c74b28b396bac64917c3c3daa7323a315e63cc96c770e31462b04798fd9ca949c8ddc992eb7ae864d931d272fd599392969ccb494c653129a9cc75da2946a8f562a5c8ba8c6e8ddb091b9c8c58be4e1e4b)
(k 0x1a330e931822cdea61e734b2aa3f6736b0f63f526ad8fda587ea86d7d31ea2ceb22cc326375d2b294bb5fa0fdaea5de62b3392c224e9b7b0979cd6cad95b76d5e3b9b0abc76360cf0e3bc7ad348dce6ba3543ddec64d6d664a4ff1fab3b58f54c4a6c75da7323211baea94ed7e8ff4e63a2925edee2c5fb4d45e1e21f1b758a525c2b35d8db147a9178eac43261eed23a2731d62887c6dbe8f90f8bb74d18f38c96f12f578ee6d0e22ec91b24e464d5d821934d87c6c2deae55d6b528b7a085c939529395bece1efd2ba45e830d21a8ebb4e78b))))))
(b 195
(b 186
(b 119
(k 0x3bc3d6363165af315e315e73107365845ef2b362bf47e9299685b8f91f23ea5b584b8b3d99cd9647e82eb)
(b 203
(k 0x4b4bb91f25a9725335cab2c9498f1fb571676f1fa3f7323f5c646dea2ce5b77d98fdb1de454865ddec6314b7ad593949298f9b398bb486d0437c7ed5f6631462bae425dcabe85358d8aae3dc30b1bc8735becc5b883b79a1e1f5c9ae1c9a96d1d6fdd9d5e5ae5)
(k 0x3b48fe4c7e8edb78ed86896bb63fb314121aed968c3b2c52b7c7ecc465bae3f632c6296d6a09552be25b63c3ebca9dfcdb93d0b57ee1ec71f65c143164226bb38d93126b1bbfb94c991b0e63b536fd29b31d98b323e2d4becb54e0a20b3d2fe20b79abc6c3380dcb7873172eec6e8796f91f9493118a79bd421f0e5ae62df1363150e46d06eb6089320a2a5fa4a70eb5b8d662946097d4b4f241bbc529fa46e8a46e62df11fb592d2787939bad9616b3d20a3d6af1b25b312f2556524d6377f2624f65397728b912d989eae516a2a4acad65a47e52fd76a82c3)))
(b 182
(k 0xb31bf0d2f65e5365886f2c51e2c566ef21a5ac9b25ab1778f72de179acdfdde30c2ce446cac69a24e1b2d0b0a6d971f4ed8c6f92d2b247ed69d13613693b195b728c582a3dde37e1a30c9489d96a3e9b551863dc5abf425b7c3049627464bcc60a6d86325632da68c3182eb376ed86b749692d435be324b5b7dc64f4588fd4796759ca4566ba11ea5b5c7ddf07)
(b 173
(k 0x504325664b5dec30cb779299e9571724a5daef968e345e82fd14196aae30465cb5deeb0c37a8c31862c51ebab2c60849e0d97612bb5796877b0c5fe5a23e2ecb9ea8305)
(b 178
(k 0x3bd1b0fd77d24b5a2f3d0b37e8efabdfc72979659da5e6ae2946495ba28e382ac46cbf4eda49591da24dcb5732a516ce4b6f3178d8d53cca6bf45addf454167af51451fb7fa687ad367aa4b7482945ab8971be2ce7afd2bb592ce59eaf45778fd1de2cdfb7928a505fb5b33f3d1626cc330974388372a4c9ad6dfa3f6ee3ac4d5a6fda2d9e9b0717232ece1cac9ab8ef1be77d9c6195b72d5e8a45c8b8fda6eceb232f1b0cb7785745c83d372e55cced36fec3366366ae3d69b5bbb9930b36c94d49d9c61862a3d4d25e8e0b55)
(b 184
(k 0x31462bac7198359e1a3f6b662441cadb9586c11db01aa8e5163573070da4cb471945869059ec647a8df20e618b97595582b2f0e1056fc34abbf47ec5eba768aac15750d34b496b7e0f4d20e2c52626eab5716796c5dcb1b)
(k 0xcc8f330ec6ef0ef79bd4abbac79d046c85ab0dc63f461a84b1648c52c5d63f4d51d6c5192bd2a637d5986907a6a94649597e8b9758c9315e63547ad4562b3ae84b21aeb2943760ac52b6b10816c87746c8bcf5071bf558291b79b0c64b55823047abcc75a6c12de77709760961798aad65fb6331e2a4e646cbbd56b28bb0c00233d182fe1d263bd63b39672a654efe932ca3071fa3aac159632478c14275ea14af564bf4eb3ce82504a68a9bcac48597177d243a830deef256ea3597694916f5b2369341cb38b17a96583d842c6ce16371157d9d25721d456692ed06f9e95749ac5ea5847e97f13b57548c382dc43a8fd4ed66aaef1621db678396741e3635e0cec3d9e1ce1b66adddeab4d162126f58d8b72cec5aac5dcb2d))))))
(b 201
(k 0x59465cd46adec6e8c1618c382e4c5893510fa1618c1182c3e5d8c61a8a30e7b8350454cee64d0e30647e3983326873268f82887c59a9196c33b45adbefd2732d15a196ef618ef1964749cf6c75f20aa987ebad2d2ca32eff3db189319c1ec87daec68728219ddb138a0bf6d6c3033cd586304e6cbd7a0c5e85e15cd9b2cb18cc878fd5293901cb18fdd991d969333e08ecbb19ece6162a51939c9ee0a60c20f357186fce6d6a0a942d7396fc3c2d8e61ec519cc8ecb61afcd98ef1db63498571fa933a624ebe3776687c386ebc48ebb4f6cf)
(b 207
(k 0x4f49ed44968b96793d28b352173171d849e91d30e61cafd76fe296d7312fa17cc785c6592efe30cc785ed73da893d27ac317e4c57fc3b2c1631d5d4acd8662ed968d7d6575a2bbc6bd961457e9723bd86cb1bf0f9ec5c27aa56f8731d66f0df7ed74b313d37b057a0af0f1913230f6fbf58a30452a4c69875c17a67b26b5b5896b0fdb59bf15949e3f6ebf1ea4d5d65ac6f8bf75e14f656d622f4759bc5f9ee7a0b6ef02b49a7437aa4b57ee1c39811778bf5e8eb3d882a4f520bf6f8eb77a4c5ad65fb5f6585eb04d90c141b2c9a98af52be5f9b2ef0bf52b8c9a8a92ba5d6d6a51fa5ad4b0f5f89e9aca2c3dee2945f8c177e45751225acf6bedf618c31b2549595abf49e93dacc75db39)
(k 0x1831c76b1352639fa88b15868aef34e7b97be19b71362cb1bdbafcb5843dacdf872d6f7c9ce44b48bd148bd07064871656e72514e321e5043f683a3a2c5c82ce6f64148788ed45de38fb73d23a152a56190f1defd48465baf1637c529e4b584765bbc3a6793da3e0b39c9d7c8e96b9aa8a3b4e327a126ed9687be9bbef753))))),
(b 163
(b 172
(k 0x514aeac211f61a0d9caf8b1584b0d06ce332be58464cb4cdd045455b3db39ecaf93d0d3cc52d72d9c7693172dbe9a9cd6c76935778df096cd5bf9f57e7257cbfabc7ca690520aafd349657c59d6fc70bdaac14f65fcb0d9ca686f0968fc3dbc649872589b2ca8f5450f1a9b0bfeaa21e2757c5ccc2c6ee4144eb054119aed2c96120a15d0e325e26656e21d8a58ccc585bf412c2c10c14db2c26d9aed508f11828d0978296e1829b6585762d8465843b059282ac4fd192192972f84a50acd2ee2dd2ec94d8b157bb65a1bc2d8eb30f5f2fe2c7e86fb38ed47c76d7f169b1923b70e57dee59d2eaf19bab89ecccb1afc151f43)
(b 158
(k 0x48c8db14c92de4b491bbe976d1df4530a325c73143c9493918a50ca471cb696286a5107af1de50686bf1bf4b8f95711f4b2fa545bf1f1c72d97bf46588e2f48f9bc971274b25e56e9b23478c5192b196a1eeb)
(b 186
(k 0x12942c858b12f49aa94a1a3e9d7eb8c85b4c5e8c5548cecb56aed23647c9712f7695d52b8dfa17a62b8e0a1fab7093b6ac4aa9578dab6c572bbc4f696a292f9891b23624e7abd236c5828c58792f15f4797ea517f332b6a1887a1ce549b1463e3ea5a86b7105a592f4eb2dfadf)
(k 0x11719a1ed832d0c58292d7285e9ede64cdfaa13fd0f1fa305da724275e2c1658a50f3a584d3988582aa4a5b163f686af62875126c511bcd94b72b7c1b805e48914289196b256e046c96ccb0e2caf849b7e964bc157a8f12e55666217612633d3f71a4bcaaccc97905a58fdabe349a4c49ebbcfdae92f12e4d59743759052ab8b22e4b1de4f65e9356caa9317ed0f0e414bbd6c76a4c5c5ca6cd84d18dfb8c5c1996749cbc82971b09627e92976d0e5a0939eb9456dde4f446bf6864bc72bbd277f0f1b09297ea7a76d55424cc7ed0caa93319d7caaa669748dfe1fabfcbe1eb9))))
(b 195
(b 102
(k 0x14f0b719a6c36a1caf15b4b86f25d8a494e55b94a7317a1bd62a320a7282bbc8ae1cdfa930df337b31990e33402dcd5b378df1caf11a6fd24aeb258a514a3bd628d16a41646c51be2abb37594f7e9bcc637c75ac546494872a66cce78b25f4f41490b95264f4aabc476c2c3269f250f190a5292bf44991f494823155e4c91b30b297e934858c9789177793192885c7dfa24c8ba4a41162af2648dbf49b5d12e2457a6285888b659bcc5318b151894d0d2549baf321626f19218a33b98b7ad9cca791a5a882ad4af6298c4d92fa7a0a51dca9396a3c48dca316163bde246ca318c936f8d31966328c737e992a1)
(b 158
(k 0x1231c648d8aef1478db7c6fcc4515da5342baf4729dab739892d1497d3d26c921a3b496d05214965e1bf1f94bf4478cb8f8c9929312b634d0615ed331a3d2d918c94b652eb)
(b 186
(k 0x4c440da70522ef33f48d89d989fadf1be48c62a0473828ad2e6a50a56fa049d7291c579ca3c5e6485fa2953111b6fb94f31cafd408fd34c52bc4b68fd6fb144caf4ed39a84728f1628e5778e57682967b056fcb4578c5c7dbe2be62295e628c3148da94c629526df16242d8ad3828df15b6fadc2475fada0c58a8c77a5e9372a3c48eda46de646c96ac60a2f6162631b6f8df20b1b495fae3)
(k 0xfd2cb0518250c8465c5d250834894632c7e98c54a4d3619a730a54e98d5e48475c94326432fc5925242b99272f7288dccc648cb908bd8bcbe9e0c5608c165c7e0a8f13d77977758b0c7c65cf429acb96c6e0a2b490d5491bbdca4f48dbcc49959758c1555e628c6f903e998c9398ecc52929237173464b09ad36375b5b877c6c91a9446b2c75ac50622ecb518b108e3674d9ac6c3248decc8f1749b949a88d29ab5658a314a935e877c6d8a46c32e36630c98da4d6305479212c31f12182cf4828b19096191cc53b47))))
(b 91
(b 203
(k 0x11d23a9b242196533b63b7714d3de3a3b44391d37ac48eb2dcb3312e08ebd438eb6589cc749cc4c25e3b31a78ef14af10c65e50eb103341b2dcb471fa17edf8ec7c8e89c86f50b7c2766ae35e80f9bd6247425e3b9b14a4bd1d9727)
(k 0xb10eda3a1ca3b2c7588f5e92747d0e65dcc5c8235defe30426a5ca52be37ac50e49c5fc15974311a295da2e497a8e4e6be4711e23d724be0e6f3dd6247c839bc4eafd9663125a788f1ee5f1cc2e6bee5979058f84bb9487c168e142bd3dc528bd39afe4e9314a49d7a24fb76ad6216c82c7c7691358d1d0e3b4589475ea1c4eb2c2f4da2c5721db1d1315ed1d0e1bc82a7597a319896d3c1f0978e85b13252a5f368720a1bc36a5e3acba18bf1fa08f1d52bb45a8af3f5020be473dd3a3ac37d7d72b11052384daed7ecb31896dfcbfc142e4dee549c768663b8a517a811dab94b8e57bd1c5f94f4b9e228f1d769cd277b))
(b 83
(b 211
(k 0xff2423dcbf4f12e874145c9257e88f196b911e2e5ee5fa790f2c2325778b0bf5ed3ce620c5d8235494a8f2ce4a513af9137bce4588df7bc1c9486fc39eeb972cbc6fa2e51498a1c5e8ed4b8a17bd3c75c164248458c16534704be726f47939272bb67ce62bf354394728e1ccee314b147d7c314e6bf82c7c42c9a2730b0df9c94fa3966a22744e87332ce50771883b7c78a9462ce6b73b4eb878eb0c569a84898a56f9d70f0529cd3a83b8dee21e730ae142fd18ae339ce49c8fd87ae57f27)
(b 203
(k 0x16721cafe2c086bb5f90e274e608f5d8e7411730b3062c68265cd7171f23a53496c75ca29a286ea0e74d96a1f1dc194f2fcf70f7729af8787ca79398793570d7e7b95ea727139bf91b1395e839ce58b1d19321c3896b1521af931396730462f48db14be977b82303626ce65f1368718a772528e881ade42472361731b9a8cd2071b08e3b4bea116b0f3fe3a18b1b3b652972422d63a9491d3c54a2b48eebd966bd62831324758a6493989896c6dd623e06f7728dbd3c75ef70f0cfaf35e8325a19c03b161e76bde4f47)
(k 0x10529e53d7e5e70e94d4ca99413170f176cb4d82b88521c769e41c5d8ef83973872268ebdc89d7dcb2f0bb08632d777f0bbc395d3657e0b1f2f250462b97322a6cb2cee596907718f72a6978787b99f6e2af8325a53e1f5323a325da54f86bf0be43ea672bdcaf2711d9c905ab9673874f1daab98f17bc3a7a5c6290fabbde4e11c9cadc629daf727234e3a3fd726f29e76afe5e7323a2ec948a18eb967a3149ccc42bb8f8ecb45e90f27a79550aac765b1b0c98dca429adf8ecc48d9a343ecc2f59646f0b05077cb6365545abb4c79532baf63b4fc389b30a43e37052ce968bfcb63629b1b94b948e93917b2d4bd3ebe3b471864eee1f2711a55429a356e589dae511d5e8bd93d3def47)))
(b 75
(b 203
(k 0x11d087e3e3b8b1963f46fa04f71961fadf62c2c43d8a39cd67243c62cd60e37c2b67266eeaa119654c3e39903cdcb485c3e3b2710d6f8a5938b72c5d65b42c5df673cc6f8315bee5508c596c9e724b46fce4296ba659db8b162162334e6ce29477ac6dee509edd5432733e81d3e3b232722370f2d72715a21e3623d1ae510e71852b7e734f62845b4c77b95622744d9cb7518a29a060ce732d0663169b0f1ca8f38d9632c85c3d6f47)
(k 0x4145287b7287b57cbc758a17892715e565fb2f62a7416305918b2cc448e62899fb2f052a75bf2710577c7f164943f6261bf1387cbc9ac7c428635089d87c9ee6415730afb9cbcddc7d273dce4878eb075ebe4a2c6278b1be43f367b24e21ed321eeb928b189dce5e3f497a6b738f8ef4c481c9c58aea506a2eb91c1c6592775887878cb7290f226e516f273d889c84544f72720b1fdd887b9462c5caaca482c7c9c91f14b1350883b7cf187c9ee747))
(b 101
(k 0x31f1d21a5c9299c9611db4d8eb9496931135ac90d6492177b960e4c47197259cb6c35bee59c8ed23676e2c1bf59a69679cb963b2324630eef1da418e8ef27323cfc7c6f8c1d366a29af744e5a09b6fc6e523142e52e8f18b0f0c2a18e837d1e286eb031c663dbf392da4b51b4d919031928f28643470df9c86f8e96b11a0df4d237396fb9472bb5423249c86dbc89da6b965a27413adf72ce448c7bf7dcb477194d064c769b9b2736b11dcd89d7bd1e1f27)
(k 0x37c8db94f31de436732315a3bd72225924e48dd35825459b1d2163bc51d9224ec177c8d0b19a25c91afcef64c754aed19b8e885c8437e73291ee4e6bf1d7293929a4e6be3bdef1da78b921c50afc9c87ece6529aa5c172df9cbdc4b52e3dd1260cdf1d9387ebbc9cc763e53ca6bbc83dc4bcaea0a160b969b1d21623de215dbf39918d92ec3186372a3c5c95a2e443d73d32ba5c6f92d56a1e8ec517e4e716486664e50b4d64e24f034e6461dec91d7770874bc9e8e5dc64bb491d3c6f933306c2182df8d8d97689d10391b7e9f790a1bb8cda7c845fa6693bf63abd)))))))⟩,
⟨(b 160
(b 101
(k 0x534bc9457ccdc5a8bd778a52c21cd22b3698d372cf4a6c946d8cb272d70cb5ebbe7a53551928f91518ecc46b8cd569636dcf435e5f0727f2b2522059b25c0aec1edae39d9a197396d9255cc36e9a2727b9fd8459b0c83967478cab6c9c8cb6dd9c65be67e35c6bdc4cbcfec635ccb718d3156cb59cf55a2f42cd7ad71ae4764acd15a2157a4f53a5ab6d3f650b7a7e722c7618e961559291d739929650ab5ad8c9c967a8c7662494c3839374fca595f97e0656c52724cec625f611b767838d92725e65edb9e9394fe5658ce792cb4738a518acb9c8db1d6c5256d7325ca20c5ae7aad106d915a36dd65e54b39698d3122c50ab62856a95a666d8c5e6bf2b7798b60c234c375dac62ec239d7d6719a6d8656bcf49bcae5f49)
(b 121
(k 0x2e42d57e9b17eb32ec4f9650eb2d2e6276ca12e629f598b30b9acd1e571122cdf29f11e6f24a36c92a7b674086fcbe621b6b37c9ed76bd1be4dc8ecc45255a4bdbf4f4493108e9f5ce813e64a2f473b6c5eae65953e2f492d9e5a36e928113e2f65a2b693311062753ef959b0c5c82e496bf24aaf2ca968b96f96f8ea7d1636c99a241736f4fb5d7653c2fc9586c5)
(b 181
(k 0x92ab46fb4c6688f6b8ad262d7176cd376d3b28f915ad71ae9b2edbe24a295f2e73265abd1721ec5ca2d7e2b495d2464cb5663e47ca7c7cd84258bf3d939818bf7ccf46b9f32b5db6c6d8db29edf7c9494cd1212d2fb9cc92922b4becd9289d27b2d1f3493256615b2d3247cb34a48a79c473d45f24b55adf52b0ca4872be4bccc4a49f3854f93915b372cb49496c213ecf15ab3292aba790715aa5495866acbc872b6d5a585f381175bcd2656c5)
(b 211
(k 0x2ccbd272cb196ab0f6495c636d66c30d336cbcb2d6641d8634c53d7a3e5967b55dcc36e7a2b64a32dde33c529639e83f5ab6df2bb29e4f483b0dc632dde10765aec9e8a583b0c4fd96ab7cb7c34d96245b617edb528cb2a6c36f8f99286fbe461d8ddf49272394a4ae42ce9f072adf227eab053bacd3397793941c9f8a6ab30dc6c5)
(b 81
(k 0x3bc6f8f959af49c8e3928bb818bb6db5cc92729e92d6d89b5ea624e49ed84bad2496a733177852d1d4f2622ae7ba7818991492edae819291d2e664e92d309120f2d56b8c1232d326122bbb9cf55a51d6adb0b653d7a114c9ab5ca4e547143675d89eab556df7cb2c959312f32ba694f25b2bb08ab157bb11a32f77492926ee8f4f2f25868e5869f2b7794714bbb41c59cac4ad674f7c8d737a2b17c729a7598b555ab64ac5)
(k 0x2cc81aec65b6c92899a4aad408df52b0c619611677330c61cadde41dc6c51565849cdccb0b7ece2f6624e44cd844e5bf31778cd1cf2d928ef24a30c9cb2e7a36d777320e29ebd67848afdb72d2661cc5dc1cbcaad96df7c8db176bd17a1b703568c36fa045993d4c8e76da0e2ee4aa4d9c2ac6daee06a51b62ccaf8cba2a9f73163056e39e8cda7d955a34c59b6e922fc99b0c4e502cb6fbe7267b))))))
(b 158
(b 124
(k 0x23e5ad4ac3176d71a6968bd17a4d5a6aba18c349c5e6573f17647d87351562d6c33e8c547c645857647d872d97b046284ed958633452b0c5d9632e33f56b2e7a59c56b2d278e8bd176db30e948abb58ab9fb2ca094fc9867b58528a524dae5ec39a94114f4f17edb27e2f652cb1762c2c129a9165894b2f4e8f19743182305872f96be45d82b576db7c92f1aeaf25e11e9769aac4bdaebb5e84794355a444d5822eca1d04a1c755af915ad3122bd658532d66723e4fc6768249b59eca8a6e54662a092da7cbd87030d75e825ec12daf5560ee34d56ad056bd6581f2493dd4ca793129f2d60cbd86e315e17e60a6db604f469f440b5d7a2f4b1cbc988a7be4f74112f818bd9887d7cb0586d9)
(b 132
(k 0x39c58b24b28c5698c3186c564cbc34e9a25ac95ac969a64b58ae523e20e7ad7978b2b9c62858d967e47e9659e5ac992adc496e250e821b6bf30c648b750d22cbb28cb141b2b5c92b25762c71d2524a64ac92ba35d96d38fc0c9289eab49e93f5e9433cc7465562a0a75965944ed05b6f91222c445a92b70b759b0d5a2cc0f69158afc39e9ebd12f5bb0e5a1ecb3059d457b2503bd18b198b5d76d9)
(b 120
(k 0x9fc7cb68bd15ad38fce4a594b4a8bdaed0c6dcbc8f8e39c91f1638d97a942f51e6c88f2965f1916e2dcc5b391f16e85a583eb057a2965f252824bc5796397adc2de5e2c5a6adb28af1639b90232498cd7032f5d8b70c958abc496ca2f6b230b519acbcae9599c93917b599ab4e3f0314bb286c9dd3a163651495ba766a40cad5246daedce0b7589a456a0da73d1515b8f24f55a2dec22de4a564bccbe0640c9f90a5755e1e57ab713f27f2f5b897d44c1cfe869f2c62dc9ed0e7eadb28bd28e4c6a211aaf9f85eac687032c6304aeabecf252322c473adc5e92b5bb06a32f8f94718195d0ca895195cbd8b1d)
(b 112
(k 0x47c76c742f5da3b59e484b2af56672cb42b4b2df5da10a4663eed23e2ed1f76b04ad8e967121bcb6c286b373bb47386dde63e2f417b7959bb68630d8ac12825856617ab36d95110ab376ade5b2f085286bd96b64a58ed578750fe4dd0d7a2f36117959bb4b3d3e5ee325a16ee7b391d4b438e5b755e9192cf3f2a276e051f2c72d979432daad314bec7c768b773cb697251a6162b3282b7042b9d6e9fb285eb0448566618929a56ee71ca50e5e4be425eb6e5a2dd7636cbd17a17a4b1ef0ec112f15ed39adac69b2c2356e71c963f03)
(k 0x3b4669656d9434d4b2bb65ac115ad3182304f63065e4fe4a4bc4fd0ccb7692525e2de4ae713f60be59a5e47cd0c8fcbda60f95d92d598ad92b9db31d2b24663a059cbe3ebd609590915eb059625ac116ead1824764a60452b053a2c47cb0c50a955acf738cf0a567a74bd718ad2f24fd5b6525258e3b1f668851857cd94a5122bd1f22ca85568bb177535ecd4908b3619356094ae76d93919e12cbc9649c919aea4566bd2329aa94476c21968f17a5363250ca59aacee6182b336c2caac55adc5588f0b736a4566cbb2ab5a703)))))
(b 156
(b 172
(k 0xb716e0f68f658b76bc7c4e6ba1756bc7ef3430bd6c93f33ca3b049f9a7a3b2e3e3045e96558b4ccd11f6989f2f3616fb2e86f925e25f81669592a33b17a2d4bcaf59f2da19430b71767bdd8b3a1af45a9635e8576f2bd3d8a52f2bda1b3cb092fb18b79fb34bc8bd57852ac4a1e765ed78fbb49d95d196b128665b05de17ab725e1ecbcd0d7acf76897aed9a3ac58cbca38b7182bd1db2fa8c7c13f5d5ecedae0bb6baf45465ec36fcc44be8e5d4a1951739db2f0819cbac336a6f9b28834fca28c91932fa8d8c2f5ae32dd61af7997d1c75d0e3e6eca1dbc367762f6c3679dc94b792f192bbb294525e2f32fb3d44d39a7b3983ae967a8cfe3e11fa8b5e771b)
(b 130
(k 0x6cbe46d8c37ccf469965598a51d61b6da33f2a2966ab16b8c109db2ac467b0c568a5b5b4df227a9126ad317e8b09ab5dd6bb2ba60b0db62cc4bd5ebb186db1624f53a215aecf0b7b1b35da324558b142d2d3d16a57592eb2caf9332312cf326c6a2cbe4b1f)
(k 0xb51c6cb27a4ecc18db5c0f7292c2bd2f33d15d2ba915ec6e3ed30f6df1f24f53a20c4c5622ddda3308fdddcc4966a19f51988cd19a32da7bd9e9ec4bd9e6fb0c9e8acbad9627aef071accd5ae32dbe3e4a88b765cf5a6ab8fd8c9e8ef2df3b16a2ddaf658d8b1182ed16a1374b1233d77848a0c92b049f8adb1ad5d6cb17a6092f9a93d25eed77b5c5eac22d5f2df1822d66a6fb6c4fe362f5b63e4b8a945eb6ef261458cf465af445b6ed6d38fce44f5661b6b30cb40a7eca294f95d9be324409a70db6be1d1e35cf6bb1ae36d92584a1b6da6b3087c3b3c598ce30ebb2f2d5b0f731223bc2f6c77324b8b5deed1e1a6b3a1b2c5e99e3e5a616cc49a68f24b4365aae3f47)))
(k 0x11f2724e6362ce56ef236e302dacd8b251f2b9875be6ca465be59c55be44cd9325125b1d1457c65d8ddf3d8f96327e4c430e7af9cea32df2427ccb451657731d632dde47666125a8c745673739b3c7f4e7b2626ee3e14d62c8435e626ed758fc74909639fa9e8fcac32f769f88eeeece196bb8fce5de4e477c7dc647c95a3a57c76d9c9ed8c8fc7596475a6ef3760b59ec849ec7596eb1636589f93fddb2e3adf7c8ab23e6eece2831f75a7ad723a23abb5e8a7c6c9fd9dd6cb23a2c71f75b264a8f2723143dce5de0d7a8ac7258fa336b26a5065a77a4a8c93f08fd857a17ad7056ab6296776b042f56663c4fd8b6729b6f55bbc8f979a28df939811db659f8bd96be63b430eb8d8c30efb2c6e724f6c62f5ce2ed2d286679311af3d49576bd0df5eb0c608bb6b96592b163ad9)))),
⟨(b 123
(k 0xf75f2dc5b86b2c75f4b8971e6c11722e5d7255197c638c14b8c70f6bd30546872be3dc4bc5ed63dc7bc95171822f5ef1d51d3c475b635d0e176c91471d17b39609211d6438b54bd3c8588dad5d69cc158e3042d8e77bc74638b15d91b242b14bb246d92164bc45bb5e2f4718e7b8b74b90d0e7cb030727bb9a8c1d7e3aa3a792121ed312d5ebacc110e2d52ec782ccc828678196b10581b0455e0b2551905638c12879f1739a9258e925afd8d6f1f20a4354e182b5518d314a5f5b8c916ac10fd64a3c3ad76a31ae295a6495d6b74b8851bc869828f27a5d68640cc147a5c6d905236db81869c95fa25c5ea5b25759e2a31257e9e24845edd5ae47494c95d6b7af8c10db5ea8def3b)
(b 102
(k 0x99d0c9983b9ac608ee8f4d859dfa735bcec2ed129324a4965a445fe305425ac75ced1ea315e39546498931caa31a92524c7890d75a8dfe4946392529eeb518e5499e434d6e298af49860abcc68d478af16e7328d422a4a11823646c9fc6a0d9649cdfe1d66d50a6c1fcd339a228f1caa70e667e224967672a4c92a16495e23641e6532575a8c674b18e415255192514693a190f2b673939870fdc39af43888eb356a11276324b2d9d8f11465de23432430d1d62eea31a67d0eb69a3e6b250a39d9af1742e966f1e22ceb70f93931c4b5ce1a6eb5bc34495921422451f0d759ae63a596b1ae23dd70d11a3254224aeb9698e7647485ce4b3c5e23231ae28e16162e792bdc69a5a7f887b4d463fc3fdae9928e2e0ff4dbc5824b473852a8da6fd0937fb5e1a2f5b2cf)
(b 130
(b 106
(k 0x51eeca18871ceb64e4bbd0c4dd86227b0d947875c696728ea28d12a28d1e11f3b49536b129e16311a19310fa8bac44c59f0d96863046abcc74b136cf92b2490846d0e3a474af15e5943e4ad715e2bd626b85792558c85925288d14628cf65951a7541c4ed1e49536b15ec4c6d892cec4d946db9094b14649676b15794303)
(b 121
(k 0x1cdb61cd5abb06e44d9ab511d5181be3a57c16664b45d9b4cd0b19da3e4a1631d2762771d21b3351899d8622eb276af22215b29a08ad92bf52ebd)
(k 0x1511054ba3e931fa2c5934b0735eac63f449b251e96cec52858af42c63afd3ea5acf3362b423d7afd2520fabd99baed65dc99c2ceba582956b7e8fd6651e96af676a30b19294b13b8993b92ac51e42c2852e4ed1f1d24e28d9653e771313b47c957a495ae4b45883aa5d7b1d23a4ed932556c5c3d89b0a169a95621ec69bf44d88f9d8f712f3b4992167ac4b592322f43a58929bba7a3e76af6484ba3c47a8d962bcb5c8c2950651c9c6b91d589fb3b5d8672964b4564b4ce9323e830cb3e9faa35ac0c8b96b948972e6bda8c48562282fd5eb3e4e5ae662ef511b679c8496c5e962ec398c965d2c56b3e4659c69891478cf24a9356b2464ad4968a5acaec9487712d94a5ce64a59e283292532551af6770d)))
(b 158
(k 0x9127a28d7a29647d473581b044468652e06c91396d8db29652e4aa5818a536ca1a4b1d5e893c34c9c0c94c948188ec9d9692ab46c9418192992af5fa43d0d28648e97032872564b4c9292521a73548cb6494724ea3177a1a4e91dac6cd6cbb98e5de4b4b948c7206732f69328649eb6a38e94315247db223c58cb686c788bac918819f66a50c9ac0d924d443696889f492c3d8250e3ad70fd1cb4b88852dcb35908c11b14a5cb478da4a4449c92992a82fd24aeb8f8abd04499771437528363ad8509ad9f471ae2ef5b518fd2c59f438e94127a52e836d2b7631764f7323068230430506611d741b18adaecb5b16dae50b1d06b71d919291235d8eb5b98e49dacb18b77289ec8ed75b182305425aea2a30b1499351436786a8651b3e4eef)
(b 172
(b 115
(k 0x2c45884bc95a6ad0a7628ad14179a6ca15e93d2844b8a14d95d62ef0a61029b15a2f536459e89b136818d89b1366558b0456b64698d31a73d609622f45eb4d02a3)
(b 187
(b 175
(k 0xaf20cc587d408b3f3d1e25c8d0bf414188d097b3cf4a8c6c929259ef3ce6b715d64906d9)
(k 0x851823ad7667136d92ce8f1b64959a22ed360a8c9e92128ed3398d91a7472fadc648bd0e73d608aeeac818b160d5c8bd1d1e31447b2466af5b208c4796c888fd35d023251e631d63f5a68311a2aebd8d8d37e85eb667a735b93d3348997a7eb4c2857aeb51a5c7787e20457bbc92ab415b068630458a5c41aec31abdb21ac26ca0a86ea6327a832fa4b477a84c6285068122659e36182d99e9cd6e34ccd3aac12ea668975e9751cd82a127a40dd64f58214abd6453d40d443057b2d5196d0975e94364e646492e236c125c60d3d7a2b4608af4baf449726a511b4bb25a7750fda1ac219393a7c84a0836683bdd5b3367236a791b92bac998e5779759284b873d19dd833d47d7c669036d8c1162b76b848af430b05de36c8dbbc39add92f7))
(b 163
(k 0xef6bca8d9c6c89ebbea287e6c556aef72b22a37f4f5de546735f282214439614dd5d77e186571c96abb6720a47aea4cea3571af77cd8d9a1c57d9d777b8c1182a325a5f2669b26645e5a6bc58cb4cb9b2c271fb6667168fafd0ce38c182c7ca091b8b91b33f3da6967ad93128aefb789b08fd3adc9e93999b1ebf23)
(k 0x14f24f032c653c1eeff5f3de8e2be3eef28e25f0628452ab4e6c750c50c394f6ef31d2e31c60bbd1f11ee52be1caefa38ef93aec658c1d38db3bc32ecf395b88de2d4f638c16cc8d0623c9998e6c94a970abccd9a31c9137a6c7e866942ef5e8d96282b89137af53648c326474f63ab45288d17a6f4d8bf88fabaf48da844b4a177b1cd94bb04418ad6caec789b6468bd33e7b2628db09394cd9f273273963629b41273279eadce75b282ab8366c2546735f99905a18f7938e52fea7d7c698bd75a5cf7a38bd0b61079b4399af10bd50bbcaf8fd21f3d229b2d318e2857aeb32941272abc7c418c127b17d1aff47105afccc7897faf8ef7bd3ce620b33105a8a866f2a2364efa394793a0c6692769939073a8bbc7787dc9873a8b4c8a30466bcd0e6c84092d48af4b175a5c798bd77bdeb6a3))))
(b 81
(k 0x9314fa1a8c72d6cc1a364d69a496164362e3f6534b16757894d5d177283f6be304c572bbe664b4c5bae868fc4460879c3494d9d2e445252375724b4f14f8dc369653dee44d171b65d53d778e575c6c648bd7990d75ca525afcec6388dd2d3b182c5788a512e2c5125689752bf448d7648d4ae513baa9418fa9e46ca5c7c99c4488925a5cedfabd14a4f49dc6de6c1778b124649616a518aef27a8da16bd6991726aad17a14b356093b8bc0c8b8c19abc49abf491c2db73912e3bd06246efa7891a0d39729130cc9708b8fec6305ca83b58731dfbb282d945c5291b60997b31fa55e363be724f62ee5a59134e42f5e6d9246968c9296e578c5ca594b2973353e362262e1cab791bbe7747)
(k 0x35caa8d385a86c717ad92825ae4e526463f46bcf4678cfb19aca785ab3426b067a7d1fa34e7aa1908b12773d2eafd9493d13d72a863630463d3c4b8f360dd499dfd4396bbc41458b967a46e5a4f6164f456b0496af5e31717a2f4a0bf42455a146b75ac2db62f45e8c71472552c2da645c65b6c4f55a1ed7ac1788a51a634c52b3cb36314a57499cf421d470527a28d2efd2957a5758aa124a24e44451d2dfa975e8bd60cb5de33c5d9115bdd485c3dae25a97051a8bcc52a5a9112222499cf5e60f64cd466f7e94aa112246d4a2f445d4619cf45e89391ed622491d46b67b26a2f5422aebd5bc6de2c118e45de21d450abc7eab45798ea577b1429646629332257a22ead26abd60b6c6389eb1e1616f13142c514adb568c724a8116f1b15ec5778af14a11cff51a545460aad5eb4c5b947b18b787b5ce739))))))),
(b 113
(b 132
(k 0x4844d88f90b9d472232b1f6444de09b3daf456ac52f1d2e64ad06a592b257852e6b72964aed6ad30888d552b9a86f5d94325adb1433122355083bdc4dcf2f02c6ae978e8e71439aa3cc3ca482c6cbd987ad987a1c768e3377b978bda5cb9840a0f379914328f5bd784ba85137593c0ccd955a5860b9cc2163272aa26d7ae7948a124e2c696e72972b9ac345d8a514d40dce0a9a92baa858a5e3a8394329e295a62058252d62890b197a6dcf25)
(b 88
(k 0xb52068bcf4889257eb4c5b9255ac2c4960a3ce2ebd155bb94323a6dc6f4f4142fa6ef640ca7a4c8e917a3d0df62f411d42256adaaa04799f74315a40df640e0b1f256b7b996c9285ea6e3e0fd21e5f88dfe5e45e4e4bc5e95b0b22edf95905273332b74f14fbf97f7dd0c1ce9bbfcbf0e6f1133d97b23f6b07e19e8c90d6d4244c8f91795cf4899058fb4c92c2c49cf72fcd8df47c47e06d30dbaac2ee6832d6476866dd2b2d670e565fa791722f9b14b2b9399b2a64e6b71f4cc78d0d4f1c72b8291722ed37d85d8bb6fa840ed1a414febd4dafc485176d88b96c81a4a3c4f38b97e9e3c478bcc2ddb6fd4d94721661217177d8b7495ca15afd139dda43030f196c5e0b4b)
(b 176
(k 0xc120a1f63a4ae16ed1fa1fb2b1fa95102bd85b8c948818592b9c90f8394f8eb4c7e89b5e837af45e8fd9792b85dac4dd2d4ae7)
(b 198
(k 0x38c9a8879a65edf23a17f2f6f8ec5092f25e2dc89c5eea8d142176db106e597d55be4f46f91d9ea848e85562edb7891d81cbd5a12b8bbec78c1420850b7cda88c757a226df28ebd85a046f8a5256a1608d358895c5c9b29652e56e520669a17055691d2861be697189ac7e0651e2efb25a8b837c7e07055ea3c7e87ec0dbe23efd25e8bc757ae7)
(b 55
(k 0x2d4a190322343c387b50cfbcdea450e4e42df682cac8192f12e2f6fe1b73743d482f5430b0a1c5db6ad9c8db25a7691371ab469af482bc68e2d48eaf44f62edf1056dbc656811036987db057a2b42b23a971f6bb6fc1c5ce5e37e9645e9e38cddc0e0a30489b8c81b4c819132870371af48f982b512b8bb7df68f07ea857e44c899fa829f491096476869b5e895bf48fc0d6ae7)
(k 0xc117a2de1611f36e31f6898db788834e60622edb0adb9d1c8bcae168111f9aa2617ed37e88326abf6fc1c44c5297afd7187eb7e06e70dea79177290b82a5e8f0bd608bd1422f6163f5bf2b15a40d9a2d5db1d328a127a52c2c36e16216db508f18eab50224c799137186920aa16dab4b50eac11e645c37b8df640e0abd478488a16db7ca51e64b60a7eaf5cf7d1a65a88eb7c44c8bcf5be305e245ca1c0e3b75468db226e72949e93d508db69b7c60bc66a2d48388f50b7c5fb9c50b8c5b88f6fb4dfa34c40840b35272d07637cca37d02a1568e70ca478bcc4dcefd147819079a92b8bbec8b88f81c148292f1f743d48e75fc757a71))))))
(b 121
(b 104
(k 0x2bc1cd2b051212ef1dcdd0ccd8a13985b57cbd472aa2aaef908ef8d8aac163e142db39e2650c2851b5f1558284b2c35b50ebe6f286bf8e8e711dd1a845cd425b23a39cd1c76be6f23a475cebf1f6af2424b4b093d77a863b053dccc479d64e5c638d9a1bc21ceb432aa4b7385cceca5dcc2e65223d623ec8773d0c739a39795f1cf439d92cbe2fc335cefb3dc94a08b940e624c42595f43287470be2fd5f1f7e87eae492b9e760e49d2feb923ea1ce48fa16e78291111f2384ba1d7c9793baf9bc258af12343bd87badafe3aed29651f764468645d11cf812d735b2634b07647736928332f89743bb847bcc47ae4438ff5c8ec4796e2dcaf8d66f11815d050f4322621dfa23dd637d735b1fe89808d1f1d7e88f7592d1da57e7aff5c92e7660cdda8e7b2524f6be1d71da388f11f5f11f47ae8e73037792d0df697)
(k 0x2772515e1cd2e1ed060fd5ac75121bc4bbbc50bad72b71722755e4c8af15e9d0daad23a3b4da4761eb56d90f0fa4689ea6dde5ac7477ae5075b8ad23b0324a4ce3aef58b3447d6a1fa12e666d15aed1fa9923a8d2662be5e668fd4a9edb64bc3bc6db7d428891fada6c97bec31897399210d6a11fad3af8fd21edf97ced6ebf))
(b 118
(b 101
(k 0x832b65aee64bc9c4bcec7eb94928a5858a5778751b6df106a512ebd39ce47789729486b95fa49e1649ceb92875266ef19a49512a5236285b64edfadf14a5390d50bace63bc8dbac5089da851238d4a4ed2e4a45ce1f2f38dcafd32cac45d1a14acd9e8afbec87cee36285fa24b2b14a2952f3b22e2852efb24aaf2bee54092f24e4f65e2f63f7b24a43d25bfcec6093b55dde3f64b2b14a4eddf5b39c744ba1e49c60af4e22964a4bc93a5c72a9dd7071b60f63d12b3cdcc8e2369641c39ea426a4187b6ca38af3d92f878a0c85cafd5087dce497913a3b94939bc7ed2d4e3ec2fbf57e9d0fd7d8fd508378fd4bcedfe28b7942c528978693b92bf61eb9)
(k 0xc108d47972af21e1ed5a4d58228606bf18216e961ed0629dcab117250e7638c8e9071d903409cf4123a5ae0b253d84b0b99284ae4a7dbca4c40c416eb253ed0d134b8c11821f4f65b2069992b92afd5ebd))
(b 114
(b 101
(k 0x43c5290b7b87b4192f2722f3b1b62c44087d32becf3778a536dbf2b07d7d95e3b4a1b05031434d8fb22858ccd0e2ee76ef2772545d022346090a2b69b46bbc9db7c25c4dccdde2bdda92af430a94e71d23a24a30606ed5e8a543dbf07060cbde245c87d150b6f89ebec5f63a92cb48e86f9dbfddeb9)
(k 0x2bc5c895c957e494929855e9f1c627c416564fad64a2745792172cbc72c2c469214ec7606414c124b1d7884eabca38932be56e524227423d769395c144edfe24c92b965ab910a5785450abb0454eafd271d77bb45796a2142be7b176f90d788509ec4e95ae345e162945aa3c5ac750781b6c7991d5052e2e4e3999512429d38c83c0dda528a51da1f4165f77573c74b992849bb4768963bca5c952617cf65b2864f88b9fc96194f6f72561cdda4ac96494e71cf073dafd5e4cc9dd0c82d6cafcac37a7c7da4c399e61bdf67b1268287b7d88f4da5d76bd1f63ecd240db650d0713a634d8975c85d850aeef2ef7288ec0d1728e51cb641bbd5eb1))
(k 0x7d1be4186f1bee72568397aec3ea072112a204e64e82c979968fa6f22656cde8f5daf437837a766a43e3a4749e91d3d8b795cbc2768f37d0d76eb0eb3c9514683ca2ebd22e8d7b8df1e4408734a87b102750f6615687b53cb475c3ce30ad4383092d1a8f2d875a7c56a2247e96b992c9690f75cac528e7568e7759ed06af1fa1bea5428fd82860ab62e43c8925aa58584ed6f3915152c0c9dc5e3a3051d14fa0c5c49d6f0b95850cbcb58a55ac87dce5e544a8dae9e4be6647eb654490d6e773921627adf42e72718c18bcace64ac96bf51d1bec107ba89515ec5c8e890ab5da485824b48ed454b03738a7c0d3516e50ca8d6e071d14f56b7c978af6fb060e2172d0df5bcbc3bb0487c5d72bf)))))⟩⟩⟩⟩,
⟨⟨⟨(b 175
(k 0xae9b39c43cac6c91397d8c3bd362b4d9b1896a6cc5c1d2b0f6314a8c7e5f6364cc495b161ebbb25f7327244dcfb719650d725ccaeac5ea47e72574d92b2ce4b489c5f4e7b22644d3d8b8f1968b362cbec6f3095cfe2e27b67594778bd968dda6e2fa73d9933165f27e6149ebc48fbb45eac73e9ba1963131b1b2458a6db31d1935e8f64b53635e720f6a17191f1aeb13144f91f59af5b24d4a49497697a62bd45ebc4182b17a9e32d86c14b383f27b672ce2b6e60ee3e44ccb27ebd8be9cf61aeef2cebd315b227ad73b447daebd166c516763978ed30e9f30e32ece7b2e64bf8e35c6bdc48b992e722e2f63f1dc392d2e46bb9c778bd8b85ec5d5b1db395e86fb)
(b 87
(b 191
(b 134
(k 0x3f5df391fb3d1727a98717b572b3510af4b7eca4778ef7d877ae450ac49a85786af5fb2d0ae2f5bb1925a36477ae676275f72102b498c95996213acd0d63dc9f590a5aba5c38875668755898748b24accd57a2944eef255c82935c39663e55c8fc15221dc64a15eebd32c828bd738b50aebd4284294d2164a7d822d464b044fac44e89d5aa4db31d)
(k 0x86a4c8e91d23a930fd8bcbc27b178ec85ae1171eac13bcf4648b2a11ea93bc8f51af3d0ef2114a295dea124eba26497ab41ed42c9192f311d64bc48e966d71269c850cb53ae3a0ac48b9318687abcc8b92d614f60af179e91710f57588c939cc1c5d3f1d6089922ead06a2592d5cbbc97b5c96856bc63a1ee45f0b1d20b2d3d8738d78bc767a4b46486782c75620a6c93264167eabb0f1d4fb06f23249695c8e8b34cc5c509170f6911224b06a9f598911232d142fd4bbbc159853da7a0f71d33858bd47a9ed224b5ee25a2c63ae725ef54fb06ba55c86a6412986bf51d73ab49a8c2d5dce2c31d649e62ab5782b0682bd1e63248eab458a8e2e12c5ea7c7393e58b248e87b3bbc5821358eaf44bb048bae427e3a2f562c90b15691d8b89f2c593791922462e3253f5d7787aa8479cf5c65cc4e5e79f4161acb))
(b 215
(k 0x21452a84868c196bfcbf8ef519292272d86af4258b3ca477dfc6ed5cce294bfb2d464ec8bcd45e8f15284b7690565cb61a6cd2c5e8b9778afce4778ef9cdfcf638c658cbbfbbd4615c51a1c9f17a7b1decbab813a15b31f069868f54f8f31b30f077648adacdfa2961e571927ea1e6f0a14e9ae1dd9239de647e1e7b588ef28ac91ea45d7244dcef3059ab5ce6bbf57a41c9e8f56492d73bcc7a8b977864c1dc627b1773bf483c3d972f)
(b 207
(k 0x2766ce3eef077a763e9317a38c5c89f7893558bbeb62e5266717a2e47eaf48f9137e8ef4f8cc2e304f11ce324ae37ac45693515b2eb63f541056a543c568b9192ad0bb2d272f16612c8fa647aa4dda1dc7f9bc23b3f6b89f13a913f5da9358b64778b1968ef162d98e9132f2bd192938b8bd13ae31ae275c6192bd192c177dfc28562d98f9174c47a88baf5cef31e30f166166ad588c95ebf65e7b)
(k 0x4fc27c7fac67e6f25ecb157298bd9795c4ee1a1dc8695d77af6fe2773f64c338a54bd5c58b8c568b1528c15ecbc96852cb6770d2b97f1922fcbc97c34d94f85ed5ce325b0d2ef2f65d6c4b91f7689f3bc2fcbcb491b9fd5d7a4fd2f6590d1b242d4aed0b934b2c8f89751aae3be5ebdad92cc38e32aeef338ad15b41056a543ce3b2e5e61c968ed8297f98d2c5285f6b82776cee1a2c490bb5b29309d8b8ed1553dcadc7e3aef23a3d49ec75625fc9ee7caac157b179f93f5142c498af5cef32ae3d4abb9f8efd43e5e7b0ef4987b127572770de985c86f1b2937acec2590d498f729139ad9553dcb4b393b27b39162d99fc740b92199c7b77c7efe35c5e8ed2593bad95749957298ff3dbbc94a970d2b9bb53))))
(b 79
(k 0x3dcfc5188cbf61a1da53acc64b2e5e4d432dc6c5cbcbe3f47195d9f33f1f4392d47e0b730be35eee25a12ddacfd2dfa327772b63a14c658a634d6632c56accbf771de67d668715a2b62e142b171c146b91d778b9768285de9762becae2cc3150b0d6ed0c788c927b438f8f12837923e4f63a78b5d5a4843de9c5c859ce42cd8a24d72b1ae8f16b88eac40bae5da172f3242c965d0c50c5292d97577787b077a098a768c965d0c64cc5c632c7d9921624e5facb5c8b952bbc7e913599da4d4a1c5d622cd8ae3141166c958ab65f63)
(b 71
(b 199
(k 0xcb0d6bd1b23272b5192b4f97caa8ef8e8930977e95964bbe5612e3f630a12c6bd95a1c4c52e4f44658296af686fb)
(b 191
(k 0x3044c8a5339963253eb314612f6baff2627cbd23aa51ae52726c3bcca891976ade34c9c9cebdc3bf5665f2ae32c2f4fe9125e6ea7c4989f5992c7b917ac8931829f909179797d923c464897b24beb113e27c66e2eb3258f70b360c5cbebd798d724c97142c913eb109f6c8a1192325b2bd1b86ccbcbeb32ee97afdfb632c627d8212f4158d621e6e3324f114a61de612c95bbd92bd59a1c4f92d4ac9e92917b1d7e8d32a24d6babd8be4c17ad78bcfd6645cab8ad8b97913e4f5631760c743057b2d47ec70513e0bed7282a10e37e91d77b4c7e8a396cbd2158858bbcc9658b31decb15a8ba323265a22eb3778a37ede4599b22cd8227f3977d74ab89f608dd1231d8bb5c3293a1df1f1672d60bb57afb)
(k 0xc1196ef15a192f16c8c977cb4648ef9c8aad5db31d23a30b1d1833d5e89ec75e21f71d89c5c52858a4c9c89376a95c625c79a949a97f5ebf414af75eb25de3044cb2c9eac464857e0ac1aaaf62f2b20a2b45ebbd3e3ec60ce465b8d661aebd192ad10ec138eae242b10c95989ec5d3982af5b31f1820bead15a9f0e7528a15e9dab30e752afdfa2a49cc5c5995ae7798ad32c142c11eaad1d9312951359a7cb9913295662b52641c27562ad22698b053e5f17a3d5824989f5992d921df1714156bf43b966bd3b5f72f)))
(b 191
(k 0xfd1227ebbc95c35411b22b895bbd0eb307eb652e36526d70914c8fd1fab37789178a944b897598a7142b35288517258dfad912d25bbc2bacc4b82fb64dea35e8bf97c2f6df8b13b2fd8ce1c1526ed1264ad0d4b810b3b5ca5dda25cfb1faaea1d66c50c9798f519341448a70f530f2f64a7c936b8850914fbf4569ae275defb13f050c6323212f2854fb2566126d72cde23eca587a97ec6325e67da7cb18c944d044987aa453ed712235c415ce911ea245cef31ea4350a6c895d8ddec94facd7a3ec438532c6431eb8764a7c31877a153e5bcfeb36285ea8c4cacc5a96358894ddd66910b3948a38e85eca459c7523050d643411b644ab053e4154e20a1e58258d0542a7d66c917a5fd4e41c64a4464bbd3e27d46fb768598e74fd8c17c448bf7792f56d8d3e59b244997f51c14598bd4f8bd51bed965b)
(k 0x29c58dfa55d0d5ca4c49a1a2b3395a9e2a512228dfa3f52e55c4ba8dda3169fa5c7ea4db21574bcae1abd2ae07e93769c657476cee1a4fc5c8939fa5db2c5)))))),
(b 164
(b 172
(k 0x3248f951b28b2a5c6bb2752b10c9589be1634169e14ab8df23fafc18d316681afd845082f4eab1698bd6f8b16b8c518acb16242d8ad718a4d63e2cf1b9db4d6f392c235e1632ca3b2458b145e89f1bab16b98a51ca39f596c175c94609ae2b5a6284df2c2cd15ad313edd1a6b30afb087bcd9259baed7a2b45e88b488a356d5d3b17a2ccaf9edd6bb588d737c2db746faed8a142eb61b645d8a1176b117ac16c88da4415e6a28576b128e28e572ecfa2ed42c16594727e63cb0d95ca8517691628a1182ab0fa1f53a46b14468a16c8a159d960fb6562d842be6ac34f5be4ec8796946d0b8f1962c54655cf74717ad926e587321eec630e1ebb669352761578f23eb38daf49e897b0b7c2ae6a9f89aaad1e59ab5a6f9)
(k 0x324aab6456875ac64a2f5b33b2ae968ebb28b1242cd1921cacb75b064a48459af5b22f5c74715a494a3b8c9cb655e51c93b8cd9698d90cb55b8e7a1bb2d16f39365d70125a2f70632df23e5a64f4306cabd3e4d3aa8d92c64b461d8db658cc36f96369be5254e8db17ad737c5abe4b18b74ebac5b8a317b730f6bf8fb4e722f5251b6b71ae14679759252db045bb4c9691f4e9b66f9a6f917a14f2d6085b6196f8716e51f86970b16c96e7cafdba1d4c31762247cd9582cb1421ed8650c22586f960b7c51b8c718bd60b5c7c8b8be4208b8b8d5e4eec6598f847be5be2865cc564e4db1f568bd7eb4d57351ba51c488c518b4db88aba3c9dc63f46d8b3de8d3a8865bf461b7cb9b15c7279c8dd1974727a2d6df276aa0d3b9dae725ce8f277c8eb1562d5b24058ae3147a7b5cb59554e82daf68ecd3264b0b))
(b 160
(b 176
(k 0xb71721025b7387d718c35f84ea7c37a5aef1861ec4b9676527b734f91d5d8b94c54f96b9d7ad91722ec9cad455c4da648f5dae5de4b44a939308a34088180ab5c6cb054a055a4fd761fb2f1facb25e4bdcebb5b8bb16f3915a4f5764bceae75eb5ca49965e94a5245ad7e63e3ae75bb241c8b5658a36192f28d6e05b65cfce5196a30e373b0d5a4fc95a8c8e9ec9f93f4e973a89799eaf44f63a95adc658519bb0d76cd066aedde1c6f92ad3e1b25b31ee5072294b53aee25e8b57194e691ba43ecab58b3a3a36e6364e512eb31ca1a5de51dc697aae9e2dd297e88f1ca53d66535779b1df4709753958c938d86c5)
(b 146
(k 0x4b4c525aa508761860efe4b62b7c9682ce56e56292d25abd09162a9495ad5b64dca4a44a7a56c56985dae4dd16b0f66c64698cd0cb9eb8c66865cf5c632d6773568bf27acb16acd5d96d2574d6293d157ab0ab65873d54cb61b8c618aab0d56225cf516fc9c30dce0d998922295cec36f8bd55c9eab4618bdb2aecdf668ad156df69887a35373264b6feabcad8b1d)
(k 0x2a2c521e39e3ad718ad32922d5fa43e561878f37ab393b6c9094d2737953dfa4844fea4485b6c30d362bf6aa4b4a7b169239c669276baf48cb6e7a30cbd31493929649216dbf452db694d245691d7385dc75ae465b73d5bcbc4c8c908961ab456aeca3c65b637d4f2cb3d2aa15b3d8ed5cabce57a16c8e91a2e69e8b0df4faec8e857c7512c362b642dd725448eadd9a4853d4c8d723adf23224596245ae37da73d16749529394a45cad4df1662cb215bb4dfa16e47662486aa9ea445463b2937c3f63ad3142d915a47576cd5e91924e2cab94770a8d24e23d665251955d3ca89554e6426f5398ebf455b0c5264257d6e9c855c744b99cd3adefe49eaf2b62bbc988c51866ed6e2ad8b57958db12b6d96b2d7731864e597579eab4738b7699471573965992fd196272815e8c398b7c428b7398b54e85ad5d2f55b164ee3)))
(b 157
(b 174
(k 0x1554e49fb651918a2ff2d0b33d8bb60b6c8eb14b584e96cf614f3ee1caacb546cb7c8a316579b2e4a2fc555661bd76bd6cbacb0862ab64ac927a5e451b4c5689ed7d76d95e8c91dacd6191f5585abe4a6cc4a3875aa8cd9e93f2c73d2ff3117355b2aec3a8c975d241776347c7c183615e9470f7631477f7ccb5962cc18dca62c2ba5c95d7d6670cade1cad91f95d7d7623aed0e5a6d3d568f19625cb292b65aec489a6ab47dfc72dacd930d8aef)
(b 168
(k 0x768bd59e0c556b2aba866188f2e5b630cacaed8ad90be2e696698b99ebbd25)
(b 172
(k 0xed4c42cf0639426dbe17b556be0d574337647d8a236aa50c50e56b6b14d3895bad8b55286ed19b31c191f15f31196ed2aa4e77655726ab8aba1b16b232c19ab111ecbafc7c618c366d5e7aef17a335de1ec20582b123ecb35a2c55a2aeab60b15d7251a915facd86aa61e622aea319abb9e93d619432f33d30f3158861b7d8ad912d658abaed9a698b11a65931f711660debb72bb44bb358a1ec5dac42ed1e47d46ed18add30e30c37aedded90b3568a30f6b38fb4c50861a8f0ecd5e92b24ab10b2d86aa2fd62d916650d566eb14598b31378325ae5a192d51b2dd6176d913e56ec22ee56c51762fd36cb1b23d85796ebe25ae75fb0c34ca664d573d91e11e5962aadbef9)
(k 0x171327357cb7c75896e0e8637c59cb5c6505352ca9e93d989591bb659696534e6adf7c9551973d256566aa2f5879ecc4588a32c68f659861f3731a75755cd4608b1ac44dbacf965cb5de4b419ad777cf4325969d9639abae4b1f))))
(k 0x2c4d4a3a0fac111ad3aacbc585623ac5d8c56c93560c765e14abb11d6ccbe4ad71961432d628c51764ed8b5555bbcbc8a3d05b62cc6d8b369d54565a71d5ba4a2dcef15562b7c37d823bd9653c535aedd181b0d1c92d558a3046f86d42a42156d757b14cb05aade5ed3c3a3c628579558fcbdae485deb31b6315be32c8db15df2d80c644f63a37d82464628d358b5c8eb7db227adf1a6fd7193b1fb3516f1d0b76bcf64a3cc5bb6c4945dc756217f25628850bb8ec7c6291d5d8c510abbc39bc4d89d45afd6e314e32764ecea3b5764758ab755b5c8da6a2de322dc76c7e3a314459bc42afe4ac909caedae39d922e5a65194771bf4315c6df978cd25a36785a291f1864ad8b4519a5663f658e8c39ab7df30f))))⟩,
⟨(b 207
(b 158
(k 0x12125a3be065049696548b05bf3115ab290b648bd23ec9818bd1134f16b9ad05bedb11f5f8831b6dfa09311cf252922f5bf41449415cc41d243e4ff2d0b71f59bac9b93f929f23b7022067cb05be29b5b2c22f5f34f9689bd64accfe3f1d)
(k 0x1351b6e71d637e62c117a9c89d73bb440844badcf2529e4ecdf989792cc4b7374f6d91f0896fd3df228212e3eb52762863ebd76941162ed13b75b9e4b1d044b6dce36d7a5ec2f5f31f4fc6d8f57cd3c1129f5e8ed5c92d5689d62e24fe3e43169b3349453dea5f0ab7184fae5b6b328a4c54256502275b620c44aedf2ed5a8f923ea7a24ac99b96acca68c5c094f968f98fbb45dc963a3142857a7b1f227d7ab323e524c22e5f2204b9276623163aed77c2c8e8db2b33d23b65bc9671df4923b1f2ca4edde4f63b79598db17af15244863b3da092d192911927cd9464d04cd8f91f39bb78f92cb210aabd6ee5b1d0bd409f22ccf6efa78f51cf411f22b5cf1d0c57c859166b958bbe4b17))
(b 95
(k 0xef07575ac4549333a93348976bd18e4c552df2062b442af4b5718a0c0c5ee630775898af485be48ec1dbe24482ad45ab8c8bbc48e961a7b7d8a8911237c8fa845e18c4893d0614cc713aa12ce226c5b58c552e9e832b8653d44eca641dbc45e7a45e9e8fa272d1e23e5be286267923a61c41d3dbf074382996c5eab48ea843182f2da6c50a0d3e44c968eb17d2c9988c718f9789d69b29e833fb048d8a681acc56a4c5df212ce316cb1d8291d17af925b31818c5514a7cc51d85a0eed0f62b5161ac6e5cc4b2673b15a3fd6a83227870bd739879899389d3c2ea27371225a8b52f5ce4cd4b75c7cae52cb5913bd96f17f1c75dcc75a263adf28323659e0a2062e2f6273b1039d93f1175eded6b2174b73883965d71f3f97306e5c68a47e3b3f1ce988bd8ecdc5e913cdd3c828a1899050bd5ac4f3f3b20a9890b8fd2d3eb3)
(b 53
(b 197
(k 0x9f19e6b0a18e907b9b1ccd84b969735684091dc596d3eb3216516263143164305167132cb17276ef7a93d37ca2c5d3b8e913292f9112c583e4cad89f7c99b9295b2178b2e4e73171d828a10feb53d51d89ccc20e163be2e27d7242dcf4b)
(k 0x5cc57973438c745898decf7531da3d90e1dd1659d6d4b1d60bd82a04205670b9c9131de62bcc2cc96bb61731292a092d5998292c14898ef8bcedea64c5684ecb6cb0b45c508e36089daf441ad5671373941008bb577811fe2edda2ee4a2ee67650b39ec5c3d9bb67987adcb42eef73b8ed9c5aece474c1a99391395a8f9a0e9c505f35338e35459c772f3b25a3d42cec32d7393d2a3418e8f51be2f5eb0517b039cd9ef622c77bd48190376a4a2163e606e759edc598434387a96d0645d9c81a725adeb97a5859b9c73a3b0b16b7a8f91eb6b828a2b9e27a799c7cc58edb3859b6ed62ec6f98ac71da6b145b9acf0e41c8b903899ec41ea28cb0447606ed2168991f18e3a83acef64749c9397795b8ec2e6737))
(b 235
(b 172
(k 0x16534f1f4ec8c899cf6cab0abb3710645e7a586661671313389e2e7623375584596065e62f595766f6f15e4967e65ede61e6e05ba0c1e3f530df13389ced2db794dc3d6c61eb244e821fe40d02c127f25b2841a855d27226e7eaeb045be6f412a3258b9512a24e6837b2f22b58ba8cfe3e4fc7faf643136b39d93f96d9c3e6665367e40c6293f3307f568df418c530ef94fcfeca5bc2cc97139d93d0c77a92159dbc4d8a141841dbd3f3f8b8bcd9c639216284388340b04419edf220683b3dbc4589b259794fe1e5b4f)
(k 0x11f12177c14acc2c8591f82a745b62642c48c4d1779860d3476c2c27d12314fe79c5e9e29e9146c5d89fbe536494be1fd67139d96b25a3be42f923f394960af509b778ef8b8db3be168cae49da4a4ec96a7af517a52e071f828eb17a47d5a056acecf0515b4fb29fe164ec42db74f8b8b50a1759ec1be5b25ab54db0413b2d7587b5e89d5aace26e713a40d926f8a917aa1224a4acd6d7593927a21c6f9ec6fa6f0f5327a2ce5a6fcfe0a37c928c9598df60c4ca48896fbe444b169f07))
(b 249
(b 25
(k 0x13110a60bd4568ad22eb34c94f4fb9c46517183137a91373a0e46441d3c64bb4a7b0453d827b19253e0e40dceb3b2a448c94d8994f8b97229f170bd5d89d13abd59c4dce9c96b83d044e89d3d88320a9f17c41acc8b9edea53e0eef3263255d2cc89ccc83bb6f64f55bc393d2cb330be2bd673b0b33d91b1bf131830341d6ede20c678b34199c768a13d906771064f6f69dabece4ec4ef162bede8310662cd6193652da7e9f1d)
(k 0x10b2364f453e9a3be7b211df1f4960a25aed05abe5db492d73d2671f16b106f976d3e161ec96acca796f177339db062624b3b18e3bccfcb6974f8bbd4a58a5c16361f27f1133325b25859678b84b6ce4b697052f3038fce4198ffdd8b30ce1dcc3a6c830a8b361d5f670c14f96f5786509a9d41d3f1659c5d98796883b7848d349cf6ebe9dcc4464a0c5ecf3d17eaf8b33143da85aa4ec3dd9d071fbdc74779355aede61c77dac9c8a198deebf07))
(k 0x45c48c1440eca2f5de81272b920663626a9889ccc509874fd2cb613b2117b1348b9cad8c3e2ebe28277d6ede27c679edc7a7c1cb38d9cb53b0d6504628c9509aceba7d5e24b3941e2ede29f3bc995b29e9f14f4fabf0f1d)))))),
⟨(b 158
(b 197
(k 0x89e04dbd946dda48e913c0913bac842a8a56f96ba491d7b9b736ef9b2d446f8dbb498b192f79089f15a015be7be2c4f8c57be6ea38718a32464e65665acf7136df23ac5ba961524b5d94779bef7a89490d615d36df71c9ca6898c9d356f87ce2c819037ca26ad1be20ed6c53269fb293d1964f9356fc0ee64845059b0313681b7cc9242ef7bd8c9a8df1d6c5b28ef30f0ba497d1f24d5b70315edf7bd2c18f732ca83ad8f92f2d3d6c37c03b2cc5c294189e6ec658c898b37c889edc4de16c79bc38c119bdb8a7c3be6972d)
(b 182
(k 0x57c545962cebe4f463d46d7871d66f9650e56fc2cce9815dcf4afc7464b02156c16fc0ea37b2a61be830b3adeded727151c3951b5935a093d18a17751c5e1c31735a8dad7929b25c0872e2ca8dac81d05ee324a8b04d8b94a9de4a8a7b6b49541b291d2d65f4bedaea2306a70330aa9c963f63282b58c17791f1c6df858f7151ceb7e9a5346fbdcbcc7e0647e4b4b)
(b 177
(k 0x2965f6a3191ee4fc9ad8cdbdadbe6ec5b941d7dee5a58e27612822def6dda7e106df035cfdbfbbb5cf49fa97491beb0961a98f91f33da087ccf513a4dcc2ce7a2cf3e1bf4b15aa5192b3bc8b1adc59a9c19dbe19dde837291d4b477a0464adddb5b)
(k 0x14a76b242ef7aef22644e5a56c35adc9aa9513deb7c5463e185b0b0447f0e56e833533a274a0ab5f33d6f88fbb6162832d898f94d47cb9cbd13913f3560b7c4d63ec981b6c5f8c969f2a226cbb58c5272df728c91922b5b2e7929131b62c55b6513d7c93f89b7cb984dadcb682eb182485923dc598cb8fb26063e48932c5785b5382b9f536c16f855a725ae973518e5cd82295c7190b1d6dbf031196fa26c90b7b2883106a56f94d62bbdca394cb5242967a89b7c89c7cc575d647695126e4dc72d44e77b2a32baf9792cb2116190d3476b3247e4a30395317351037bb088fbb4648df77de657514f6c647dc72eb1924a316ede38c5d3d8c5e476c7ea37b3022c38ba8a5b87a992d2f25d6a37b25a17ac1566f240cd7d45db63ad8bd2a7251eeb297bd1cf46fcae7f1d))))
(b 164
(b 172
(k 0x15b2b74d0f7b2d3c24b1fb19614dc7cde6f74536258eb6284cdbde9f2735a2b466b1c8fabf7ba296557e9a37eb6304b2e769f332ce1ee5662e6fd9ef2564ddb3eca1bf4d2be596b3a30dfa6eecace6e7b3f)
(b 130
(k 0xa79651bee3b5d147b8b3b2ad6516ba2ce422ce5b872824b6ba1ec3e6b2b317381a94cba2dec9e93d2eb4d516f21bf751bee31832da7c9cb585ebcef20d76b2b25668b791b6a28cb93d97533f292327022cac94fc69ee77b1776ba28b3b7e4e142525929f3132da7ccc528c15e92725a59582eb11f7cacabd2d5963045ea7496a959a4b4a0ccc99c7ca792da2a837924a0c44ea6d8228a594481ca344dac56765648991424e9ec99b041e666b3166896d945192890d62dd4a334f69d09fa796513b79a29e4608c144b6dbf63)
(k 0x12d1621832d30e60ab596eb1e631c9b1e6b358850bc58259522c91f2c517a4c55a42cb2b941ee83457cb34418670ad9997c56a0cfa224671827f0ce83239330f6cb5091f17b2d59b6c61e821e6b228b41668ad2cb59488239ec896db7c7884b562d97587c94f609f5be40ca4dac52bcca6c9ccd99b99d3dc631c96b0472b14a2a5a3054ae31f25e4f228af9568770eead60b7ec6ab)))
(b 156
(k 0x14aed23ee337c7ca2e4c4a2bbcb5bae3e47c98be5be0ce2b5daf91962d465bbe624f465cc5d66fc7d174ed8c262bd778595971f7590b085d8f32736d8a8cc45eb6dbf3914f8bb0a36c6dc2dda37c9c84eb2e8b1f7c8cb23f4514b27166db9e8cb2c65cf134542e4ae71be37e7e37ca8d96ce326ed2a3591f25eef2516b212ea36317bd3d4e3e564595b2ed9b9672a254ef2547776323e59c60b7ea37b988ad54cbc856b9ea262ecb639295d0816dd44a8cb46d8dfcea2e3b42cec6f9b2e2e9e4b4968dfa8deca791f9898323ecb769312cb4f7cd8eb71d)
(b 160
(k 0xf90bda2cdd2113d508f3a49f2ab0a16c979628a56f8c527adf7c8ed2623bddacd1662b4b33088946b6c15b3d25aa56689eab5b6f94e91f30adb1b76125af90b2bb56b3119b2519a3355a2d5b73d5cd8ca6a92464ff4fc92b8f0229adb4f6c6314629618fbb46dcf4769b7791123fef34927a59be68a2c65269779a79634843fe928fd2e632b179a48db4dc2edb73db18f91be5e66636ecb491b73da28ef14adf2e2db939512a2df1be5ed976598ce48c8a59e8dbbc9311be365dabb2f2c51635dbe70254cc39792f2edb1d14508929cd9b518f899ecca2c7e5a5ec92b34db1f229ed95abb6cb1d11d6c88ec7e5a2ec5d93166cf43363f1d292275669289176cb55a2934d17b2d64840b6464cc45d8b356b6dd625adb29e89152cb6f88909a4527a5465acd262df13d28b516fbe45e92540891669496493d27b516fab54ae7)
(k 0x193591515e95bb2c745c8f9302f318b599593d8ec648f91f13d6096392b9ca883cde566db8e93d2c22e64a15ae59ed8cae8c579cac9e95d929256697b629792c7250d6cb5ec75de1cf254b447db659e4a5e69f1d6494f23632d7b512f677d7453ea3452cf2d23a475b71923a36d8259cb1955cb3d6f84ff371d151a7d8c4f6c64fe3af914fbca3253d1253d8212ae592b144e9635c97b8eadde317))))),
(b 107
(b 105
(k 0x12d43c398ef4585716d37632ae55dde122c9a6c746fae4648df3db743ad9611da8e3dbf390a56f902e3)
(b 175
(k 0x11d1aa3d62616d8a8732664c6fdaebe302c521b2d4dede1c7a72c70db39b706fabf075f22644ce76f59f8e2f26238c38e63afb78f554c567376f9b88eacd6bb393927b639799c779650879bb1485d26721cc295beb70dfb1a1e1b8f)
(b 185
(k 0x3bc33d35574646f92d778d9166efaaae486aae43e323f6523250d1ca56593610fdacd365af531e566ae3d51910f2da68332ae876cb74c992db39b3b78878b196a1eae162c911651d5dde4b4246bf592ca22783b7857a9aaec9a6c747ea3a37d521df1b23b6f6c8fd16562c76b2564aabf6d739)
(k 0x182d91ea75d0e828df6c97421db2c518a3f6722bd662ceb54d9464b2de44c97d9d0a37c43dbdb25be0a670879690d9ce3c7aa3a4847ec3486c6d0228c5e9e466902a1aa860bac4750ec9898ef21a316efaaa1d8b5709d19216465cc931b1a2c9c83cd9732989cd6e2c61b2cb573b957192087366ea2c649ac314aa718799c9cd0e32d463bc469dc8708b6592f649c6fd10e324ee325164753939ab4475de4bde216ea95a9134c4bec6cf2df2b237ce61ac6f9cd5e2647aabcee22cab9cd0ec519905192af2aab720a1310a324dbcc46e8a37e8c596e8e9a979059c92c98aff8f0735b91b27ab7ddd5cb75f08299d8f96867598ed07c7990db891c77a846c83eb35c8870b69b0c196d44aba85ba46c8dacc7eb8e722330d1d646dca7e9611935796db478929528b362c14868fdaa957a4843b048b62d6486961b3d15eb4b))))
(b 119
(k 0x58477b646e8f59bd34a9c35390fd4bd5c7794b57c96cdc9631462ce5ee3d47e91b7a9372be975fe3aef18a3d6c2588977ed3423af562ce78eaf1ea46cb08eb869ccb2abd8a48d37a48911e65845ec6e3a97ab88ed5dfa4dc5096f4791b7abbdef8b1fa2bd8a0e687238ef23b530f63d5de3f6735f2c2a49191eb87869bb25b9b61e7b574b9314364705)
(b 71
(k 0x12f672b25be3a59c4e57b6f5ace73722616c5b8cc2f5fa739b8cdaf52f570e621a7311f552ab1d1eeddb38fd1b31d376ae30f673a69d0aab247ea5ebe3bd2fb3bd43f59648dbf3916e379ee4bb778e9b24625af7263231ef8727a4b6aab59559cd7c5ea3b5721a1935faa8bf9ecbf5e12c6f25a4b464bf6aa16e7b5f15a57e3a97bf82fe5a366af871def723b23b391d05b779ff7f30f6711d9cd5c9e8bfaacbcab8c94b96791c37a62fc2f42fbb5929114aad2bedf12faf92d4bbf48e92d2ab6fa6bdf47631922b498817d351adf0a6c751afd37637c3e53498b461fb78aa89db789e6e586cef75b89bb247aeac9c8217abdd62af17a1bef117e3065aabaf6aa272df1396f90d96af433ac66225abd55d4b05)
(b 47
(k 0x3755329b373364ddfa52c4b66f59b08c916e7329b9b28ab9172dd86dbcb890dedd9c528edc748e8f7b79dbafafeef1db8ed34a5cbd8a5547acdc3f51f6f2de246bf613677f27b2f5babc4b8ed23a4b5db5fa697f34ef7b08974861a0b72d97d8c9e89498598b169a25c556bebd0435791d98b16c22961b051961fab55e8870e637d1eaf6290d2168f1b24755b65236fd3791d30f53292476c27e9218691d1ea8e91daab1637570c56cd9d2e534b7a731b2a63bcacb16ae3b69b1d9b96111e16f57b0bbcb79575bd35ef8b)
(k 0x54c4c83f628d62f17e21c566bfc7178fdc78b72cf617bd8c7b97f628c5438af9ef4d05f2f5babc172cb989552c30d62c1421c62a5cae25cb7c8c438c5528dd5bcdc5e44c4ba0a5350e196cac512efd12faf11db384788edf232d73733923087b7ce49b8c591c371e136b711b43862a1d2f8716ebf13608c7ab750f37ab8fd0af612df4d17b577b8f1137132dc75acabd0c9899578eac498bb44b8bf5882f379136589723b375bbf4919135f88f1de26d1e57123868c18da1d7a46c8d96798c8d6edf12e48cb38cbaba5c91886bcd968f2aeb73986f04db1987aba5dca5fc4bc91d9cafc757905247671b36f2738f23647475c6d2f5743b147e96fb08eda68c913657abbdc678b)))))⟩⟩⟩,
⟨⟨(b 121
(b 105
(k 0x25ab318a17ab3489327f21ea30e62b5463b16643e762242e98f98a26b34889d15e896f889629ac2d889358be9b05d8e864c7522102a307f40aa5be7b)
(b 175
(k 0x11b21636dbe5be3b7919bb790b9badc73a3b132a682ade5ae6f3121a37c6fdc57215aeb37dce5adea37d638ed9c449674e4a2bd4b656498bb4d6c5)
(k 0x183cc999eccb475e1c448f53dd5c519673f939359673dcbc5e96a64860d553144d5a1131d12b1b15a3ad373115b136f96317a27c5e92eff5537613f79bfcc51315e26c963d4cf6796921137671031b15a62d463ac3cdfd3f551f63dc4eae1dc448ad33b1e46d55aba1c2263a9f6289caf4c552436ece39cc5a48a117b574beab2d1578792f6e8eb9cc6c4bd6713b996c198ad146893be23acce66cc05abcee3050f0e664ea6a6844d96af1d2ca86833a7eaee70c543b74d98adcd8ebb7ae612ea7392d93d1655997355cae9f172878b09cd672d1da2255e85b14d6226a15243aede12ece142b7abcb42251adf3d8df2ce770df5b8333bb7444c8ec2c89baeaf9b4dcdc3b8569dc2f8813fb046628ae759c5560a3d460d55d6811eac52dc9c8df73cc4b74b)))
(b 161
(b 175
(k 0x182db37c6f9312836f052b24e76796b9cb7ce496967a4864d158a18b456fbd49686dcb67a4c498b7c6d98598cb44eb170e4b46bd3b31b7889b6c4b53a3adbf311662961749113659bf3dc78db1d6668876dcb45cb1445b7ecf63)
(b 185
(k 0xc53232d0b6bd1296492d739653672dacbac6e992256c9799414a5fa32464a94948a596b16b3572e255592595ce314b7971c3b072dacd2cc7864a8657531ba374f58c8e380babc2c629ae576b)
(k 0x2ab2d306bd1eb2115596d64739559094115960cc4ac8ad73d565b6313194d4caab1e1cedf33d9c7e91b27a7ede47ed9d021e6bd3f6aa4b460bac73bccfd89d5c5093114359439595395713b850436f5651237566c51926591b4148e272792e2a52ca25bb3d7d549ccc490866c5066554aad8766c1cbcc38b9367872393554d9316d7ae6f5f571d63d5821a464ebc3f6f0a57a8c94f896aa44b6769f1cea7196a319dfc5b8855c860d95ba73d9c966dc325837f4d8a713153f4c366dd2599c96a7caacbccd93b66cace1fa75710a4f96526305dddbc7e9052373baa90525b3b6290539e637f19222d3a1de2cc96c97a8c173d9cb74b)))
(b 181
(k 0x2b45fb2c89b14719136d91348dbe811458997d1b72307622d1216cf65b92360c4ec644cf10b616d22c9122df25a7898a2443da859236dbe66ab43d9591e6c92db04efaaa741fdbe6084715b23338db518c10d6cd0bf87b7d6eb915d8597f38f7328a48d5b67968ad1b7350a56f8fd5bcb67a2e24b642db0a51dac1122b796b244293d60a52dfaa8df2c6fd192215b66fd146fcec968a56f9e637c506c6c97e864afe76e313e6d92d79a76c189b9c6f9598c8bd0ea29d8aeb252dfaa8819e82dd8c96e1e262d42d5b6f113d87b7d6edd)
(k 0x16573b2c7593589b6c2d8f51fb149a9eaa58e79e8899e5fedf16a2d5ea4744a9354e96afd6d8bf23a2bf2b87c2cab90f9bbfdbeb71022fe679889b5b862a7428ebf1d48dda4c491a7491c74f628c3996c5ea6c4e495bfc8e5ae462dd7ea520a57c8e5ae6e19646b391d5f9edbe22cbf9664599c598b3cc6465f9ec238472d8735fa8d962fcbf8a17ec74f51fe1ce567aadd92ef1be46c62b7c9abf4e637c812dd1328a55c7e33b15ea1ece39572feb7b996c548af528c925b595b8af62cdc8595f10a57d5f6b1935739afe564b47ea847e896d8662bd1fa59e630b17a4eeae91c4dcee3)))),
(b 173
(k 0x314c1ad6b52871d15f99841aed96526d6ef1beb590b28a42d56d328a4ce175328a4f6f257e671d1a61e2cdbdd05f24b460c756b15f8eccc99af741a18a51462fcaad7ef7332a269e6690dadde590c961ad62f469ccd6ba196b0bfbf95631451a96bf3377a1496935ae851b4e664f4a9bae82b59294743d8b3a291d6ebd4a992da0badf24d4f5718c12e64cebe51e961233318ea52750419b2498daddeb129672ec616a77edc51955bdccebe37ccbafc398471f97fe3af634ec75f33ed739)
(b 124
(k 0x16125af91537ece465899d8d2e28ae394c345e9512f32d585de394a295196d3df232c41ef32d14b72d469a296fd4b43f6a7519cc6ca39457c8072a331a68bfa192d12ee51861958a57d7a49d57332c92d0bd2395e2951f330f939a5c579263878339afc1439b77aac83a7c7462945b58afd8ca2d4e1a30ca28c5529536195128b472a24768fa75596441899d7c99afd8a2fd874f7c8a7cd493d4d6b0c5b1d7e730f)
(b 152
(k 0x2930b23a46c9149af42763a27494c35e25e49284bc9d970d2531b798b12ab1b2d69111e16d0eb988fa585ad2d2ee577b14939276293516b252bf29868b11ea506c739494629caef908316f34d1222c5caef8dbac509518d92550d7a2aa5b6185b21b4b0ee3d50ecf58b24928efaa91b49450c354a4a490a3aef12999c3440c958a4742a33d8ec9471e7b430a3b9a964959f0d58b4cbc92d2f34d858d32d30b9294b125bed4cb7cd4bad642c465aa6f264d3636e3)
(b 180
(k 0xa9a749c82b2cf62be59a43c43af5c70b16a9297929ef98e9c6f524a141b7c9e1a1b4cd8d991162f92a26693362d363af108fa5926315e25cd622e44e941237357c94192ac4a08c18eaf45a8b5162c1a98575d843d7dcac56e8b50c1a6a9424d73790a56094d48b1543040a8c48a0d835565bac2f925938cd17172b14bcaf41d596b18e94f14d72e34a5ac42be9f6f142a7d4452d862eee56297a58de63608d98b2caa93166af4999333094f4e85dbcb1642ef19e4e91da88bf6191d284cd24b1b183795e8ef0cf8ed0ca5a941986767a4d62c9)
(k 0xcd3ac24d92bd1921caf975ac443d6a4844ac3dea49492929a6c851b2370f7593543de221ef928e2f666a1933a6a4a591665fde232deab18eb1428e4a496163e478a948daf47790f1828352b2d764a4a2a9b2510d94c2ca897924b5177c6c92925859d6515e30f62dcc56869c3c43d6a2d5a6c57a88323646d4a46d02b51532b4aaa4596ab1ea324834994d1070d52a86b110d15f350af1e90f2cd0b2569827c954524b1b5a8f548b15d6193251d64d58a6496f94c351b788a6b2cb7c9452d9655499d358b217788324aeb08365aacc321e9490fbe8afc95715149175adaa6b161749)))))⟩,
⟨(b 166
(b 95
(k 0xdf18258c81d44c1588b10d21fd5ee7085b0b0415eaa39e7a915eb5c819f223ae727a9127b4f15ec104884cfeb35e94113b5eb5c1a56e5cacce57eb4ca08b1ab5fa2cdde1bc3f9034f9a43d9ddae7c8890ae1ecfeb31cec11823f522d75eb3c8e94f042d55cb2d2f31d778957e9613f475122951221dd831d6b9550854f99d7e88fa7b94a7b5c3eb05bec5)
(k 0x1aec528c51869b5d16b70b9648b953b942751e2cd5a29d821fb83192c113acd588b347c4f8d923a8f59e0c59a8d7a0df49abc448c9a39838eacd8a5b1825185eb5d5e28c458d337b5d6e32434c664f5aebd11964a06db11d47b15675f14624db2304d92dcdd4d8b91bac52aab7458b925ab10b964adc57b15cb4b11213a7d6b84eb5c95b6c6d9fc9d9b3d3a7d665189f6cc6db6636c56b323a1bedb73a8c16387b5b74f630437c6bcf6a236e063265a1aeb78e8bd4e9737f1925895d3616e9d163588ec6b90358b7516bf28a2744dae5de495925749f89b73cf5ae274bcc745093628ca8d04f6e72e5fa2a44487d6b91d1dd829b096364f62e43dd8cfeb30c18ea8c265ae4f42de0ca3166f973a7d7a23aef29c8e8c94facd8acf))
(b 168
(k 0xd9acc30593071b62a5da23d5a3b45e8ed29adb64a7ca7b160f650db8183ec0eea1bc35d6f5f1bb4b1a6ab4786b8bd67c0cc928f6ba88c5202316b2d720ed3206db0ed8eb25671f20e1aec120f035e823e9f076db7c6ba065742a5aebd16ec5388b3166b7488bd314df29aed94849b245ba9ca0b64bf1925f94d9bacdb6fd10760876b059202f6c37964c1ca0bf5b72d)
(k 0x1a6b333c60867bb53b5519228e6e61d9f4716e16d7e36d460b6b117edb598c130228a6113f633dac59ee717a28d6e1da9f6787d1da8b5fb745895d9e8c16e8b10fa2b5f2e767858cd44d562accf5aeab19234cb70f969af70a15ae7147bc951b2c956216ee733c58af24a5cad30e75bb5dfa2ac428a5608855e962cf1595eb5cb193fb2b35db1d29e53db62b5da53e9a32464b6d498192516259d246292564cb5d63b4648e569c0c588c594badfa2bf2b27e4f64a514d1d44c8cfd3e62842b34c976d946c8b3649a62c5da2aca8af42b5ceb1207596bbf433dce58587162c9608c9728cf10ac976cb4bc860b9dae72b7e3a2d3251da2aed62c59f351ce4968268c51b3d878ed44cfa4b4b24a1fab33b6072130e60d2b6b91d19b037697d92d145f8c95e5823264a17acf19e2b516c9768c9a0cb63f07))),
⟨(b 162
(k 0xcd12b6294e3159e42c628fd73b24df61b8c2e59a08ee8c9392b5d622d413b7983b7c49b258630c6ea2cb518515f618cb7c6f91b8eb5c6f9a3458df5dbf58ad91b636ece37e6230c4c586df5291923ad715f5db958ac11476d8db12b6da96165142ed870b4d49593d61c75bef9)
(b 160
(k 0x53c1aebb56c648ead62fe9e49cbb6b89fa7c679775719efd1f32d92af4939271fb2553d1627dca24edf13a0457223ae5495264a6aa35e56ef5db148e907466d64b496c669e18a2e44dab5cecf13e1f55a5db344db2496b8e4ac3)
(b 168
(k 0xb2bb429461a6d8241f3a30c4097493294c5ab872b7eca7e8c313583d3c83e74768bd186df83d94838932b8c3339034fd5c69bf70e7d2beb299b1fb5faea96106c128f4bba8db0936caf46b8d75e849b5db6bb1762ef1649b170e8f192295b636dae0c96dc0c9baf6ae35eca29447af481b6dbe37d8a23ad77ed44768c118adf839fb2d)
(k 0xdf3144febebd096137852c4f636457b7d878727e3e4eb326ae325fb2509f6fb94578fd588b1628bb1768f5689b60b5c96946ed176556f2556ba5464a107aa95798b04b1856b9eaf25c2864d742c5aebd1b2c37e8bd085608bb5eb3cc0979ab95913f792d6cacd19e5f89f27e932aea515e8f5db5ddb031518e935759de36c698bb47ce46b957bc847b5c544c3a3daebb2bac9588bd0a53d8afacb5dda335871d2ba52d1e1ac91316bbc382ed62d7176bd1aec9a88bd96b76063b49694b032ae2ee0653ca6b8e5ac90bd92bf464bac1b6c9818c9162d918ac18eb5e0f1b)))),
(k 0x33c5882756e73c1df7232625863e879470e72b29aab8d8d3182e51364ac51e13237291f7db2cbd0ad8fa56879291232383a36c39eb7c9e8ad508935b8ab2af07618c35644ea858a55d7a2c363107889071ca23ec71149d2c94888b153a4a42569b6783a845960e41c88c8e86bd64cb45992b628ab61872c05312870520a2ae522ae5639623594985b92361b7e7a2ac2adcb237f8ab246e510560b2da64a494a6c88b0c91b6c6582ce6743aa93125b2383c157b191399692d509a641e2229ac918641d825a88d73cf4558c920efba1af45b8bd29458a45566482b56eab72b4e4713)⟩⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker3 : ((((ClosedState 279 (0x8000000062000208000000000000000000000000000000, 0x40000000000000000000000008010880008ca100000000000000000000000000000000) ∧
ClosedState 279 (0x8060002200000000000000000000000000000000, 0x40000000000000000000000000000008008c8108888080880000000000000000000000)) ∧
(ClosedState 279 (0x80060002200000800000000000000000000000000, 0x40000000000000000000000080000088008c8180808000000000000000000000000000) ∧
ClosedState 279 (0x800000060002280000000000000000000000000000000, 0x40000000000000000000000000804888088c8100008000000000000000000000000000))) ∧
((ClosedState 279 (0x80000060002200800000000000000000000000000000, 0x40000000000000000000000000000888088c8100080800000000000000000000000000) ∧
ClosedState 279 (0x80000060002200008000000000000000000000000000, 0x40000000000000000000000000000888088c8100880800000000000000000000000000)) ∧
(ClosedState 279 (0x8062000208000000000000000000000000000000, 0x40000000000000000000000000000000008ca100000000000000000000000000000000) ∧
(ClosedState 279 (0x8000000060002200000000000000000000000000000000, 0x40000000000000000000000008800888088c8108800000000000000000000000000000) ∧
ClosedState 279 (0x8060002200080000000000000000000000000000, 0x40000000000000000000000000000008008c8108800100800000000000000000000000))))) ∧
(((ClosedState 279 (0x80060002280000020000000000000000000000000, 0x40000000000000000000000000000088008c8100808000000000000000000000000000) ∧
ClosedState 279 (0x8000000060002200800000000000000000000000000000, 0x40000000000000000000000008800888088c8108000000000000000000000000000000)) ∧
(ClosedState 279 (0x800008060002200008000000000000000000000000000, 0x40000000000000000000000000000008008c8108880000800000000000000000000000) ∧
ClosedState 279 (0x2000080060002200008000000000000000000000000000, 0x40000000000000000000008088000088008c8100000000000000000000000000000000))) ∧
((ClosedState 279 (0x8060002201000000800000000000000000000000, 0x40000000000000000000000000000008008c8100000000000000000000000000000000) ∧
ClosedState 279 (0x8000020060002208000000000000000000000000000000, 0x40000000000000000000000008800888088c8100000000000000000000000000000000)) ∧
(ClosedState 279 (0x80080060002200000008000000000000000000000000, 0x40000000000000000000000000000088008c8188888800000000000000000000000000) ∧
(ClosedState 279 (0x80100068002200000000000000000000000000000000, 0x40000000000000000000000000004888008c8100000000000000000000000000000000) ∧
ClosedState 279 (0x800600022c0000000000000000000000000000000, 0x40000000000000000000000000000088008c8100808020000000000000000000000000)))))) :=
⟨⟨⟨⟨(b 165
(b 99
(k 0xd52d6c117ad905da6c8ecedaee91a6217256bbe41eed622cb590b9297f164f451c74a6bf69e23ab93f451a967662c514ded95adcad1)
(b 189
(k 0x5ec7466e9f3d0f6159dd965cdd3d1fa1b444f63a51475cd53db0929a6b642d91d4d94d12ea6e0e9e1931fb8bb0d6676e90fe21c6ca7c2dafc9b2ec689622ee52eb8d1c4aaa49a8dd647494b46ce29b4f9e8a31cad185c946963a1bf1d1b30b21613ea98ea1f1635cc5bac60b7c54af536534518d9758c56f86cde57b1da795528adf1456889f5ec746ac2e76f9)
(b 198
(k 0x14398b5ca6b245597adf10e366c247c85d15f21a263c76861935d10ed192e2c8e93518efd9c931a18b6c3c8eb264b4f1d2325b2cd94d1fb39ac8d953485be59b3b14637d821fab1638a2aada2e5)
(b 162
(k 0x162eb13d6b93d859311b71d4f68642cb8bac75af64ac117a27aa96b88094fa694d1378f51b049e8872e34f60afdd628c6093b9cafc62d35be50c808d7a6f1d76e913219359628d31761274f5f9252634d64bad6250c9dd84a7c957ad927649485c04d5558870f6b13253e50c8707b8e959a6d3c6cced7e3f4a1ab2bd18f8ea9aeb0bc8bdbdd3e3b3d2725264aa6c2d46d119a5345fcf5ae10e355531d6893d14653d7f1d1834d758a6b0415cb4c7716a6afdbef910b7c8c99283263adb18adf1f22c6622c6022f5923e69aeb4d854b447c94dadb7cad8799884b5189f11677d2e375fbacb08eb928b1a6b269e50c51b443795f518570cec949ac5cac7)
(k 0x9f1562c686a313192943192d90b175c94f9e3a6c748abb591da18b4bad0b928eb475f38b2364c6863448eb069a4f46cbac948c1c8a7aa3928a6bac51c75f34f13da1b943e5462bf311932510b80a6a3264a30b3124ac9a6f1d363f48ed0c43be464c9716344c1ba44dab6d923a3641ba5f26005aac708e1a256d7a233b8c127b9743a8e9e18ad9156d1729311b38528635458d376ac94f4a6cd436e624f69b0b2724c69a37dd21931d68bf4648c968c9732a1)))))
(b 170
(k 0x4d468b9468bf460892aa5a31d0bd979ca4e5fadf0a7b46ae4966a36c9692d6fd3c53da258d831d97b242f5be2f475aee3a37c7592d6fcecc2862b7d931d6c8a2b44aa8d99abac4692d5e84d8a3a3af68a2fe6adf7c8d51eb1d0df146ebadcd6722f428ec18e8b59abac1aaa98eb44385a26988d2aaa375b264a4d4295d6182bd6f91d68a8c698c15e825db6c17a92d68ac48e8bdb294f928b59aafc6894fb0868e96a237c5863af5b28a4c1cc2de565969899a8931e6991e77992b265f0f23a2e479d15d2554d32a2c71324bdb6c175896bac58d846d8eb58cbd924f44bd72305d75518eb095597b25a259c1ab2d589a61a73b68b264b01)
(b 162
(b 176
(b 112
(k 0xbd049a6de63658a27d7b2f2d2534d6b9d46e142cd329a3845aa5ab179b1c6094d14749126a920b352ce17e862a52771588e720a2a546132a333d7d3b2862c546c15e98aeb25e3ac97c06be5bc164829bcb133de5370c1a3b56e2105698a597de4d59d97954432d5430d261642c30d24508eb58dc69ad1)
(k 0x3546abcc3557a2ecc77e8d57ab4c608355831d5eb9c6c9823657a17aa929ad323a1f281a6b056229ab1808f9132b1276bd29ae92957e4f470a7a4f536c117ab56ab5c3058a4a57a35c42b1479b1cd32d23e53226c37bd40b5d6a04cb71a6b05624ec3cd62c70f62bf4f5e852be443a65c25a46143edc4cb4d58b0546364b38a1d965e5f1cc265625ec145184cac4f657e5e5ed3c6c9473b5fbac2f5d62f65217aa9858bd116b969882e4d8230e4154ec1a697927b1d1fb0b1824be525e6176916a4c8a51d68160d35464ec54dd62cecf2929f1d27a5f475db6533f0c5b05d629452cee5f4d5884b16a85b64d690bc2ae2c10961b60ad35f9550a15cd9c15d730b13b8fcf49692d5ccbe0231d0b1473094f4b87f0f69782b4c5e9710898280f26c1059a1ece1ecbd85aa5aad1))
(b 178
(k 0x314fd2626ee8e9f9bbb3ecc518c5131ddaf5b2354dda2ca36396d1d75560d3ce51625f8a2a95aa28ab93f54628d0e404b172b44b68df7e8fd1d7552b6f521653d7e2a5ab4568ce4528c56f874bf49ab15d63ac6f9eb59414aab95a34d1d6a1896af60f2f)
(b 172
(b 146
(k 0x28c6a8c166af4275662f45ca8cb113abf6c8a319a2fd3b5527b0b0fabd60889156bd15b26a8cb117ad554b44aa9551a29d0a3689b70a4f462d555213d5fac66a274bca6ea30795496560ac4bf5ebac6889f5e8f221e9a25cc70c7adaf546514508895293b4f29e19f144584ba788b43d0d7edf)
(b 116
(k 0x1910bfaad8c6acecaa85eb249ec05b3611d656e16405ae30b5ba2ce4a78c98395b2773d52907628a8c04a2b249dd6e3f2f2aa2c49a16755338e528b4f4f56b4d16a5bd922af362aed64bc80e0c75d35462c51635497afc2b17fb329a5546f6b1aa4bd7e8bb185358e43096bf192d51aa37d7e8b14d648a913abdaa97b1b371a2a8e9e2249ea8c9ea2d0e1633d28aa3146c91015c89d58b1dcb43)
(k 0x36c615b73d1aa36c26d93611474f136b15e8f50f6db29ab1758a3708eb2b6b129ebd9ed0ca6858cf7432b6bd30aa6b16c23260e2f4a1ac458a967b2f1921274f6d8c915ba7de6c224e7a1cadb2bea330abf1beb18c1aaa0e6156214fc1e4c54726c109f5ea75b6c90b164c045e8a31b6f564b56861d6c50f560b6e720bb7a8aab0458f14c289d13b4fc1d0d92db1d67ab169ac710a4f5762a58a18af5858c51019789b58aec2edb638562c16b854b044e8b11629d60b6c58b15d63ac4daec9f8db518bb6ab057a41cb0af421ec2c56fba4649439e8bf0c1c9b26c20c90e2bf6faf60e0c183cbcf3282404bd9ebad625b43260f4f17e59603612c58ad9)))
(k 0x3444ec43d25a30b2f61eb9137ec73d1a22edd65145ecf5be5652d2aa5557aeb1a24157b3d6cd84b29b3a0d0cac94113a74c04f5759417e9632cb059ece49d9055f9419e98996985141c2b7cc2cb43393751b445fcf616f91b62f2d130b41858df30abf16968b268a42c5959254d8968e14688d145864b44e6b1d6e5a3d4a0b5c68a8cb1b0abf4067b2f))))
(b 158
(k 0xc9192305ae4fc6ad4d4d68c14345a6fd193311822f5a64a5fa08da6b04c514d42b4dea4d49eb0452c2dae4946da949294f97cb473a5a262b10b1b6b05eb4d64c84525a23d4b4c2db642e62494f512597b24b9a5e92c2c2f5f2df0b1cb65e292672b6f949616d182943217257ec7c3e72e6687d24ad51469eb047cb34639ce29c96a8c47a6d82db5e9fa50d0b5344b5365454d638b0c84a7af686c112d6db9d92262c10a5638a560ba46165e6384fa55f2c50e2157056c8d97c8a51929b60af5be08b54ac42c55242d76e91215892fca8bd17a9b9e92f1368f6db05ae21c5ea16b91121aabd3e8895c94a2f5b6c10b27e97adf0abc2df253c45a1c4ad6c7ca8c5eb55720f70b25b4552aa431cde164609bc87a69691675b5192558b94b494d638bd27c2283d914f2c750905146e56083c96495286bd6db25a31d)
(b 160
(b 176
(k 0x29460ad41128d60b247293f9d89f8a56aaf60a31dfa64b4c808d57c8d517b3d1317cb858274b5c5e58234cc1748e9166c162bac3acda284304bf1d292fdc5955326c9252525fb3f19232451a94ccda5834d29a28d665ac5ca8e7e31e5ad58282a54b69534555924be9b9929a525fb3f4b494b567621c97cfc408a560a8c3f542c9405cad1)
(b 173
(k 0x8d11a9dcf46d8bf75b44c28c162a925cdb636e7a2e4406c6eb2c6db0a3adc1415b8292c7bbc885b1b25a32f1b62ccda0ced1059b460a95ad9630c53470b055f8b193db5c767e35cdf36e62f9)
(k 0xb5ba43f6c63a6ae105bea965e17edb9c8bb1c2c11d6c5a6d546a8dba69b2273851a74d74d2460871ab8b51eaeb9c8c1064b1db7850c15db869b3118a334b392962d5c4ace5a22245eb6c5db35d2534638c174b6c1cd6a2b77972939b1b442b76368bf43572e36c56d66e568be66e36c2cd82d130a15231d8a8f3ada3571825e88f6d8a8e2c23f17792036368cbc6d860a55a34d11a4fc22566224b29568be6aa1c271189305c2235b3570c96d8db7498560d345f88d6c8df30adb6388d14ae160ce4669656fbe66235c52b346f91ac11aebd17e16a8f748a525e8f4fc6abd582db1aa2d451b054a25e28eb6c172851b05b6d109a0dab304aef60ac1688876fbe67b1d)))
(b 173
(k 0x4d48e8c9c28bbad8df98af48eb1458e3ad11ae47490bd5824c4fd1eaeb17edf639631673d1431d16afd3d5a339182b98c1b0860a358a6d9354b46dc75621825ee167a6156b56c6b9559ec0462e972d68cbc5ce5e34cb4bac9e92fa88f5a9b0464a8c64b1d621cec95e89eb05aa34d013ac192a5b49532e75580cbda32502c66ad913a275cf95305d64f5ae4b5be0fa39d62eb162d7b4852ac46cbac689bd59945b1c76b64f4a9b7e62f9)
(b 174
(k 0x16c529ec654b6933844e9d6bd2e24b5ced51b636c5987b9fbac5ecb464bd6aa4f46a852b567af59c8bd3ccb48bd9fb5c2ed622c4b2315665365aeb29a26daaf592b0453452c95924754218a3169aebb187087b3168f58c942869adb12558bae5a18b3928c51d3531052ad58ad52aa4c69ac97ab1c6b8d719325378a4b252635e62494929bc64a4c6485db067f554c57a23a9b29af562b649f95f988b117e17abfdeacc4e89d5e8c129eb1a6cb45f86dd5492cf5822a58b3f758e729ab19559fbad351ce1aab32e33f60cf5aef9)
(b 146
(k 0xb330a55572ab1823067a0fa4f67ec192ac460b6c5898759ac62c67ec513f56dd63549496158974af9cdce17627546c16daf45e8797283565345548a3608a91460117e4d2b7294e8ab156e52c2156892f6f24b652c10449f5829d2d26aaa6aa5c458aa456cce16433a770ac19eb442757e36498b1c75b0556252bf1635fd3d8a15bb1afd7adf)
(k 0xe11c2c937635498b5e7a2f473b843d6d25e8bb62bae4a56c53b6c928f59ea94c28aba7855d3eaac597b04355b62f453592a53262857ec53569e37c5e9016f852b25b72faa8c51b636c3cac5eb4d988f592b1c9e96149860d8c9eb9eaa586624fc3dcf4929ce934c5625546be44235bf5962b64759595185169ac7528c76285ed5daa5e4b48b3c2a965e6452f3f6b62522243ea8dd6c1101759b36114e36d7a23d8e4a75b573a6405561f6d274c80aaf365acb1963e5901b5aaf5e5a45a512c136f162f33fadcbeaa57cc8b1c9f929aa93f62bacbd852e2eab2f928ccd34abcfc518324949a2c56aa52c666e5e5e6ae58ed658ec2405520a5b75516a2ae7d60b567ad1))))))))),
(b 127
(b 113
(b 75
(k 0x69bf44b837c32aa9132b652c961fa3a44699473d9472ff4b25a5d1e28e8f408df09c15497a451e495c65d13525eeb3dc4c97b148128e49696934eab49095b75942295133c44b53aeb4f848e26ad1be5b0de1bde2a125eaaa8eeb47b044bd5a2173924244da62465d75d1ca38a19cb0444e072f4951e48e1ab5)
(k 0x12507b1a6b74bc9cdd917b983dc5d2f4723a40c9ce4c60dacc618d362845094789902ad3d806ea115a673dd9d6f232b65bd2c718b726e962dc8be1e4611ec12b42aa554468f96dcc18c9b6086fa6c7e97f11a3ee66f2ab4b20e2c68f3d98b11f734dc8e5f1110230646a59110c55898c4491c979bc32486326f210cd62d74f5bcc72352d1e11c6f48c6b1423785bcda467b5b90b15729adc869c651c67ed632737575b98c6b4bcaca790311e60d7ba3ab48e8c997adcb62b54f0a661d6b13b5b5bd1c0a69d5694715a235bcad2e2e49c88f97ad49788f0a1c3cbe4237c64a3e2e92ab49491b23717a3a5661423e42fd4ae5e92ade9693))
(b 101
(b 112
(b 179
(k 0x9f07344a143dac4759578586314e731628f9789d17f2cab439863c889d042934282118a3b58a3c23e5e95af96c2c51e41ea241e4271832b6e2e5e4072a23aef37f92bdc225de1c7350631dc95a6244d72c64255c71d7e16972ae4965e0a7589f49792558a3cb649460e2e4965e851173eb5ce74b33258e9aa594124a63282731251d96d4bb794da3963296536c7070d642ec77915f46d44b9d1e5f23)
(k 0x17f0b6333166b25e51d3a2c42dd7c2dc8c435d697478975c98c4b892c8d554e92f24e97237238e94b49c524c2d9e472f838b1c9491cbd72fb22e46d072971790a166985b25a4c6c69d2aab92c6554ed3f6bea5c1e5f112665ccb9d9e4668e5e4ccb39131db55af82dd56e72f888b9206692522464641c91c6dde20f2386bac8d9077196386b4d0bad95524a46e14aabb492bf4988c1928ccaa90791a4a8de2c94917a4a362e64b7320648e375ba59cc8b91d20f679781b23a4723a5b2262544491e0e5ee3a5545896d1e6cd732f16b9a9039dd1ebe58c5ccec56e3a5cd1d2e5ac96d1c58889ac6d72f23a5c9971c71b47cedee4844b62292c1cb19253672f96ae4978db2d92928f1bb28994d845e8e4f24a5b58a3e9693))
(b 118
(b 179
(k 0xb6b1507236a508122eb13ea1f3d20f1d2c6ea89add6da9cc94536463166a4d452cf48e94d91c1e5e11a7324cd0923b6a3e4aeb2725149ccd5b611b351427d13922f6d9aa3d8a13a4e5af3d1c658e733583a36df27248c6fce5b652444ce58a58c5aa045be92a592c2c4f4dbd3435847af92f578886f2ae6304e9ceae69cdf1106e0df6e1ec548dc28476d9888a748ed451273238a90a53d8dc1753a7337d7d4b97921056dece655d2f292be57e1f35868d710a2b52f7f2c61cc528e68faf9bcb6d2e4afd)
(k 0x12e8f2460cee646cb9cbd1641cb393919c8cf7113764ceb657c25c8c91dccd628242e736720f2729268ebe58cb3c1e472f3dbec9789d00b2f1991d49c59f47233d90320723b997313d9cc8c85856d8e272f88892c1c4be0e331fa58e4a8de2c4e63692dce9641c9391385850cf5be6bce44e89d2cf4727b278384ec8e2635e37032662848f0a15c8a19ce7e470dad9cc444d79c9392de13b03b3bec4760659e7288d6e463a73d20efd1139cc465e28446d4303a38892049ca74a388dd1e0648dd61a5be7ea3c52ae6766325211c2728f4296c949398ed1c4ec3e03ea915a7323cbebe56cab91d2e6bf3b20644eb283d1d2e4e48993d1af07b5cbc37e5e2370f25f13bd927add1c5c86fce51f3b7b8839073f43721103a3c6c9cc969693))
(b 110
(b 83
(k 0x1312aa4b40e98d1c9491b21f299593908f2f25b474ac2d51e15241d0b5597913a394d0912169a5b958873203f3b0e62b7b7b308f4280e5bbf92b0563bd221cd0a4744d7cb397f367af1ae4a45c81f664e6fe6cd135f9592b159bfd7e7630fbb56ce323a56e3695bbc564e717a3a5c4793b243471c72b6b895cbdbe4add6f722e5e5292d96311b77d1c9287797cb72b4084725f3914255f672b398df142ef839390fb254e89703397ecd722d44e8ac428361849793c88eec5621495f6ce7b33dc6f9214e83ecd56a4851731f2516b1b4296d1f4b)
(b 67
(k 0x48c978a6c8c67a324a4e647732ce2e7552af3999963155e9d7c4e65a4e6924e6277397c444b57283892a747ec1c66494928fd7890775cbf1623c96c5c23c6c97c96e74b2163064868e9724251e3651e534b23646e8f237788510a6fa8434c2e724d437d421bf591d8b9b3c8e1b5b07542897a1442ab5fa4b483894d34eaa123b0b14791cbc5094b1e94b9994b8da15de42c2a4e287a15ae5b494ce48b91742d2c49d2f0b6f87d0eaa109a284ea44a14929072692f358eaa924686a5ea6a45d72b)
(k 0x5cc4e6e74b155b9cbc9789623b33adbec62ebe29a9d12eaf9582a4472b15795a5c478b910b2b3792f19dcc0285b9588719c8e2258c216575f0af99dcc23d6a0dd3a57c8c4cebe977d9ac9c8abd54afce66613f7f2275f3a723979212bf292bf1d49cafcbce98b547c8df61129f0a14ba0455de248dde12efd6f9d68f0fd9c921ab9be9d12d919394bae67648447bac838d74f92f1de5b47a144292f6f92311f2f75a444bc852525b47ad44788590861215238592397a744e8f7509723dd1eaf09d77877a3d5e2ae23a85a3bbe422735f3af7f2be67ed75785a5e5663)))
(k 0x8f1f4a5cd488a75212bca59f61ec9598c4dbec2e892a05d673ba92b13273112254f659b192b1d60cc959ce7a85256af878634adc6d7))))
(b 97
(k 0x22644ccb0711d25e8f2596b1ee235068f3192f9591711a48dbe8f25f1108f91cacf6db26a5c8eb226d72e562d32562d4506469d14b1d8185b12697778830b693106e3020e267b56c5c45e8e4ee3b036d84188310a7b408b547526ef58b3428eef318f74989d2778b28e930c638d2f2b298830d61b34662ca64ee22d392c25cac959391bf17cc93b29fbb15f4bcac764acb5b0662632be419ee46d6ba5a4d1e12c959232b8966b08fb988f9193b7b98cb391728ec3a3e9611f0b7ba4c38fa64f9073bcad499072582116ba5a4c9d8b9d2fbe4b47a0e5ec5)
(k 0xad126ed206172ef76ad4568812e449c75deb1162d316a4ac49c9425d72ef7691d2a32b15b03257176d893173252262968f49c5c5287d1728f49bbd62c92966b8475289f24ac97686f1ae16d3e43897d2cde730d79589ccbe227b09ea04663fc4ea3d3e29447ab47fb5c40a74f6836d86ba0c32c1c4da0441a3c6bcad62c1))))
(b 79
(b 105
(k 0x2b449b2477877965aeb11ae4c92f2d7391a69d12d64ae5dec5142968ad8b8d728606db07b509252373350d8a50c7b58b64399e613a692e592102692b2566c67d07b3169397c3dae35cb96d8c9107c3883e1ce67d11da189ec765e2763f6313d252fd97c3da6b7)
(k 0xdb097758ef10ad762a7c50d3e16d2625c6bc1c2ca2ee707a9186cd1d2e8f1a6b9588570836c8df4c436f2fc5d2d1e6311e2048fc385cb645c853e18d30a777c395c8f4bd0ca38812da4d8aaf13a3bc85a2666878e34b8fd768b914db1cbca1897b1a1f1d6b92321f1f1437e897ae840d64c3c6dae46ca1a3e664be1f1d20646c8da95de2c55a236896bce4919414b87ea3d4a878a52ae9723a52e5e506467d2b5af0704625c4bd8cfa3ad1e4be1eb96996711d76c7c47d0d3313ab18e60f72f4cd1e4713a3b56b8388925ab924b0719d2c66f165c57211f8b8eac65bc6bc1ca0d8cf7231436c91d23b33ab95193a5d92b7))
(b 83
(b 113
(k 0xc922252c816ccabe0cb3a97115694b28e37e965b2971147c5c5a88f08fc397a23c4cd0d6a296d32f423f0eb5e5d1cb623c509322d51e5bc1c0c4e84f6869d2d883d791713b11a590719a9d4b897549471369d13a6f22250cfe1424b51ec92dd2c4acfa975eb8c47e960af06b7)
(b 101
(k 0x1871af4b13abf23a93a5c7683b958edd98ed23ad72831f1af2b238ef49c4e8d713ec9b1cbc2ae7b97cad7e4e48ed5cabc9d2e494669af2fa59cc279a30f64fb18e65ec504f71f09f431988f4187b1ae4f1ae735f91d57d2e1fa4b592ed236d7a5c449ca4a6b819b2487d048e85f64bb41cc4e1cc3e34d06d7af8c9274138ac5fe5e4d9cd7e56c206d35fd5ca18d34e86b9c9721af9f95d7d2f3b)
(k 0x8ed8c81b5c8e92fa59064747b4bbbc35e5e23d2f2d8ef4bb241067d778e3819036988f27d92b125e4bdae4bc95bb456895cbdc6d72d9530d7a38a9d1ca624b533dd0d2ebd11d6b8e3a191e28ee312f87a3c475af43c392530f2f23e9620494b8c928be8f41854d3aef092d4dde2b4bb146b8db0e76d87da8a5a858192513b8b943430a56d92d16adb769af2f5691d1635123a7d13a398fc61ea670e76056cd35d3a02b649f5734324a35d256289d588d723ac976cbdde2046b9be40d932f2562f6ad9786dcbf96730db15b17a0c4415f1d5e925568b177d4cf6bf)))
(b 113
(k 0x43c12cb6e305b5e86f222971825bbf94c93a22304a39de467b22e1db114b9071114e89d58b8c38e2e50ab475b04b65fd0cbf85091f3b8cc47543bb918eb1be28592ad2e646af45097a75b04b648c45d5a9d2a4de50c91d3c37c31806ff47117a3a23574ba3c93897158abce45ea5e2211e0de3b1bd9e46b7)
(k 0x2042d87b1de5ba18c16b92f66ac49785b0a614cbe972b8d7057a1a5cf6bd132264336a2216fe2ba18ef0839f606db978ef162d71dac91424bd82db3dafc5a8c125f0717a4edd4ba9ac97c3c5eb8dae2bc9734635cf6546b6731af072e59a2e441cf79b0f28f222214ad8ac27ceebe41e4635c8d398cc8597abf2469da8642c47af458baeae56c5ed5e4e9764adc26637cdea15f84fb251313eeb60857b5c878ef50b345787d15a8f2069d75b043b9233d93b2963320e5ba191d077070f69d89b2562223672734b15bcd8bfb399f23ba3afced430e61cebe4187337842b5c735fcbc9c9a38e925978670ce1b9ed2fcdc8d6ed9)))))⟩,
⟨(b 175
(b 121
(k 0x11d1e34920478adca4cc51f1d658d7a2f5176489d262a92f5be8f9ec4bdb6475de42c8ebbceb0eb9e93d526c646e3a5db391d1eac95b8f52cb1d1d6a2b9e2659c15d5a4bec76528256f0e1eca6c76cf2d989671cf4b192585d625f0b20ec9bc87bb5d8e3eb31324f9662645797c7587557acd0620d6f29b3f1036317b391c627dbf0713e2b5be265d6e723e2cd638ebd4b6474989791cf672cf31598eb41cb420d5edf1d64c6c71f3d82d8c93b8b733d9cac84b0b667b3cfc9ed2c2ddb625b6798a3f634db0473847e7e2e65b0bb188147e0a42c4da74e713b399894d2cac52632d47e3aed)
(b 161
(k 0x8bc4c98b7c7a9c7648db6f9eca590b6689f648c91935d9688b19238cd645d758a61d93326831eaa08b5d153145d2c8590b1ce77989d7636fa94909fe4e551c9896cc43adce3be0e27dea4ba58b70c5649fc12d2a1dd3e44c2865b312f8df2629fc396c8b8c9968eb6f9eec619217ac96dcb536c121627496bac56c2ca0c4db627c5254a286264158af5071cb663072625bcb62de9f25cad92b32be25ab3c38a48bd969d64b5bf3125a26c4de1d3b13b190b163afa945696313f8796cc696cb)
(b 101
(k 0x13112f98cacf522e58c89c2ca0cb65ee747406542bbd662573171b147187ba092f768c96091d11d98bb5decd1924b6562244b60e4b5cec9182b5172f19789d1e34123a78b062e9cb6c7f8a5dac57cc54a1347fc7582df)
(b 181
(k 0xa2d8c6f8b1b6c2dbec7d93113b13b19ec205bea5a08b50fb4e94183b6d664aca5cc46489c9898fa75d64c49d6fd8d9616a98c2ddaad10219f2bae8b93edda4ad66131c3ce49e826f5f1f98d8d96ef1de3bce6514b31bf639592d192295bf318388591f89b24a0b7dcee31de3edbe7598b2c7671bf2b9f9317687322696c1c96b9d92324ace4c98a0cb3bec6fd2c335de4fe262ba7f2569f6489f6fd8cb6106f32cefb26244e5a5463e2b5bf633d98132483b7c6f9679f85b6495c3f89f192771927f0b8df2cf3f33d8d36c1)
(k 0x11f136df17a1bebd608cf7696647c59a2c45a0d96ef1663bd4247d7a47e162947ac7e96b3b8c5e85ea6ef238d6647c5ed9d97172621ea836f90b113b0acf2d193492c64c69a4c672df47dc64f49caf4305bea50559ed9c576c6c392db387baf6df3130e60e7f1f778fb23e46cf5b3cfc506276f27a4f6ce2bb5f0f59fd9e27638b841b7c8990bb9913a48c16f8c98fb8c2f582476ce37d4a37c5e8c175b2e3eef1ce1bf510bd6dcfd823bc79b06ba2bf131cf6765c5f267b14a1bea545cce32c3d592ef15a3d452b7dc667459311ea3d6e63d6923d63e2950514b450af41cc5bee30cb4093d4e63e4acb7d8e62ef06fde50223e9d89c5cf76b)))))
(b 199
(b 161
(k 0x1192533b2325749df4c9ddfd194dd2d6326e2aecfae96fa08c11966beaf5f1933706babb3cf72b)
(b 121
(k 0x11f3223ae725123e3eece4e6b246dd6a0a24275262257ad389319ebdb288724c5b27a8315f374289ecfe72ed2b25091f758bf2fe9be1c7597e1e20d870ce47cbf4b23e9e86723e5fa5a4c7a91d77a85da76c4f8eb338cf3be1c3d6968f97d829b30e5559e2ae770dd968afd58fdc987ad9eae579b96719f632c76b17a305d637c87bacf26bc64b3d27573be3e7b)
(k 0x3ac41b7caa8ac73a8c7a841b746ebddd64f4bd6f9ec85a3632d1913d79ca49e99d4987bb398b2d0c9abc7dea3044b6ea4c67adf23f0b07e23f633db260e14a3b19a7b2fe296723049e82bb3a96ae3dcb442f564b4b5cf6c664ca0d5cd71f7396f26f9314aa30cf6b13b1f96b8789376d5c9c8bf1266b073a4e7a83ab8f51075f0a542d06cf1afb5afec637c8fafc296b2cf0fd52cdf267b95b8c518993d87b7187a91d925649a939829190c55fca50adf18a47efe10eae518f6cf1eac9ae92b05a97d265388e8655ca1536459571f88b2b2610d685519353db3c4748625a27b8f8ea148ec14d6474f6cd17a1f8af3db25da33c2d99f7f23f5719ea315e5e8a97599a6793715f2b649ed82076bf17e0ed469b09b9f93f5f8c1419ed96ef)))
(b 87
(b 207
(b 181
(k 0x20ccf37c2de262dc275b645dbe8315acf3d8e30e741c4d4b410fe6d8839fdb21d6dd22e326262591fc1de45a9ba6c8e320eb764d04b6b3102374ee27cfe1dc05dbe431b67fa589ec5c98a3f4b25a37e7aae889ace83731ba778eb13ee78989f648db6fe1cb60ceeb0cedb11733b7c2fb6506226f33c59ec11de1df352264b63ec98385ec5c2866a0b6a164ab43fb053a3040cc5eb3e5aef5c8df05b89b243ca646f88375b05cecb10636c41b667a5ce2e42c2ddbefd2773d8f8d99899f0f)
(k 0x17f2fe486be476ceb707697eeed927a7bd5c5e4b6576630d1c627d823bc90b3c77d7d962cf1720cb39673282f65aef22717679fc1fecebf3d8abc5c36e2ef722e4c5c677b3cce242e71bf172420f757cbd7c45e8287afd6e17c56cbf1d283211978793d8e8ef98b3c8391d449661272d2636787afdb33f18230467bbd212bb17bf9672737f48496c5d6e4ec40841bf5da59d672d272205664b643316c96d193412aa4eecec1126cb1c6a51963bebaa0cc427dd613ec959898bbd972186d2c22e5b608df19b1726aefbf8bf17ee345c6fce4af87f7b832cfe304eeef67dfcf64fc9e8eb9ae1c5e87f609c63db2c325deed43eae324e31b73916637e1f175b9c30c3791b65b2f2c11922fdbe2fdd70f0ef2f9732d8ef2d4c967bb5b31f))
(b 215
(k 0x8722ebfaae64ece1eacf5299c3b917aa94a33c32eef55bfa8c59875b06aa5fc75accbcce52940b642f87facefeb728a566724f43dce43de4ebe4e42bbbc9c9ec719599cb2eae63c77a2f7f0cf5719e19c8b9defea31bab71da4e77e3d566d9a5c7c6f8df5b86495d3921e94b9cf57191f2af0f8b94b15a3d6ce89e1c44f0e59b747d967abe6db33716645c77c7eba768eb87939076a32feb725a59b66964a4b77fcec6f8dd5b8e771852cbed919ea517e2262b65ae741cddab9fe7ba0864e1c4182c2b87f97c160ce5bacbac0cf87969baf332667e96dfced8241c5bb9c0acfec930ed90eb33b74c9867c38173730ebf5987eab4c11bf3915a33c2eb90a57e9d7070eb96b9d96374a285f1be836e91f10252b7e7273a0f930ae41c6db9cf7571ba5e50259d4a8fe1e1f2f)
(b 185
(k 0x564e70b6476ae598b3c74b7a08a387c5ca08df5c83b8382d9672d43dce2ddbb2f1cf0d13e52cee3d4ce27c059dc5f87b3b8dc5f93c739075999f3602dbad9)
(k 0x6706796b9c98b7489955b39078fd5c3386e92d7399db24f460d9e5f3f1462de7e55c608c942c1c5bb765f5f05f968c3d548913ecb1d91720e17eaa4b662c10ce25ec95b873cb5b2b31316cbb42ef5513f3186b2efe2f2e722e1b38732e5b550cb86cc72e30f2f0c971c1cc99b2f58fd2c9e91b9a957364608a57ec365a39c96c36624b4102ed96dfc96d3477d5c9e8fb1b2f1aa91d89c5e7e47477aee4ff265fd4627eed6c94b5fe1a5f9d8bf94b0aebfcfc33d5dda4d5821ed96ef8f8c11975518277c1c5e459dfa155565a304a589b9e5ecf1b61eac13d83b519938f92da5941ab8cf14ac915d192ed9fc7c4c4cf4b0cf3b27f5777bdc2b857659173271f3d91f518b35b93b55ca09578fe6db2334658d9b8ae432dde4d61f0702e2dc9e1d8e32bb9e5ebf))))
(b 79
(k 0x214448b165d5c339299adac0eddea327237ce6b7252315392530739dc637c64ace2e325de6ecdc32eae4e56e37c5cb2ddf1f1be32c56acdb637cb315a32ddf715c8cf16e2ce26db13adf3ae722cceb56459d1464c3e0e6ecbcb592d5b9414c46494a38d972d868ef2cf170f793073b2e5b57112528df8789d59add6b9f8ed1b632597172d62fd96ef8f82cdf6db1fa37e2e42c34649073d96b5289d5993576ab4588c9106ed192b36d8db2630f6fadc1dd9e162eb1fa1f4ceb965bbc7e8c53997983b8e5f63)
(b 181
(k 0x2a4608c9778c91bee7569fc668f16d849d559224dbeb70ce50444dfe569e4fe4ac6919aa15bdcc5b8b3192ad2590fab8df2fec98f8ad15a2bc27c71426755c59c7f0e2848982c58823569fc96a3e32626b31223752a17d3a63566b7b996c9a856c2cef6690715abfa7496abdb61d6ad1de91142c1658fd6c8a089165ab47e9824c61ea92d64c5523066a2268573a95be832026490f6f8998b854b7c39b256e32dde24473b2440b7c3260ecb56afc1931713d7eab5ce2949d779e2cf)
(b 173
(k 0x3b42ba876ebacdf1dab70b19a9594f45fcd6ae2b2cb9c89cbf47ecf483b5b8c738cb7e8c97a90f6fc5c6493527ec96091d0eecf7685ec5c54cd441dfd962945fb7c5fb2ed6ef1824d47e88375ce6e638c64c3d7e07f4abb59ed9)
(k 0x33c77d25571def72be57c7aafc7ab3dc632c65a75de37ccf10fabafdb32d15a1eecd14ac937dde13adb282bf25acf6cc744e9798eac24842f6f27523a892ce486be678bd7ba76aa3c6921be9d1df211971d9ec5c868eb6d99a27a67272af6f8a916ee72aec11b7170b2df15e2556e45f8e2f317ab96c7a8db7e9de32dd61ceb7272af6fa0ebe3bc9ec5c6f9598b8cb77d5441a948595913b0b2d95e37dfeb7b990b14ac91522733d52b7c48adc5997365bbc6d9265bc5c9c90f71d5d7e1eac11d6305bf391da1633128aa5649316fbbdee42cabbf485b244d5fb391424d5823b54aef2aa49c5d9f2b))))))),
(b 161
(b 115
(k 0x3f46bea7d32df2708533d5c77a5c52a4e49c9625293abb0c32eae51972126e361896ad485b0c5ca5d8bc307f7e90b4f8fd4a462c2ededd0f114a29b574989ddd5f255e7aef18a28da6fd9493d2a212b517eca4628ad7ec665e5145a9ac94a840e623a2b8c8ccb6177b26a3199b04b94e7d0e292226b265c86466d68716cce216c50fd69c147ecd53e13b7789778ca43187eb153f2f2924be330bbd92d3149ecee4eb3)
(b 95
(b 120
(k 0x97bf49cab46fae437e1ebd92f9d94924b6b858a8d360a15192d250f9ab14428c5828c52deeb2af3d9a9215ee5ec12c65261643e5ebb)
(k 0xdf13e1f30f17216d1258d5a7f1f2876fb0c928fd0dfbdbbc3f6f69328a555be1675977be4acc84306f6306fa3044fac826adc8f54bae524a42d64a1456ea3d3394bac8795594b7cef829332ae5464e8c933779276fbe44e6525fe664a7664ce8aeb9a82d7221dd0a8f10aa1119aca9216b5994a73711f237d21508df94d1496907272eb909598c8b394a441cc4aa5dbe514ced656a37d0ae38594507ed652254ca4b5973acc6437e1f6397b14b5aae49f562ec9cc15a72d65cc8f5718a4a5d77f998fd2b2eb14225dc70b023b9cbef64bec6cb2e60a55bab4b188f5ab1616217070eb3b27c4d54aad15594882ca64a85899d366ac57585692f47adc42d422672947b15be2f6a50da2454a2ea1d5a90f24b354284b8e72956b14d38decbc52bcf5e4a454a3c39a846e21f2f428a12e65649e2cd5329bdaddfad3))
(b 85
(k 0x15f2674127a4e4d63bd3dbd97f99ca4d5cd4bd8b5ccc4e6bf57e1c2cb59255dce1daeae60e662bec52d65af5e486be73b1896c868249cb59ac7eead339a8df163ab18a4f5bf7b1fb33948b1bf449b14c99dadcaf8afc2cd7c9f5660c486af9b3073799ac6bb2163bc5a94977be4afc845ae6e58ebf0b62921085768b76dc2d923253b2165ab14b1bf5a6b3)
(b 185
(k 0xc510ac907b6e92f21e19ec6730d637652a910b590c65ac545fb6f6ecd5a616cb192d0e9ca5d621cc96306b5af4d12932f60cf6325b598595997a6a73629570eb94dec218d739d8cb5ccd92b738637ec607ef66488d17b979ccbd92d085758873244a4d6e285354ec508fc5ecb6b1a4d0e4bc62e844e6c660e67592c621729bdb25354fb0c0597b3590b998a16d83d93537adc6fb05ba5ecbdb7d86a313eab8b742e6660c6da7c6f16f410df87cbc1dcec93b1aec6287eb14c9b78c9bd8b52bec302362dac4386dab53e4b526c90cebb859b33866eed76f9a97b9d98b2e673192324ce9f12964dee5eb3)
(b 65
(k 0xa309a9ce4e4656397adc358c5998c1dbdbabb16a3f66a518c929b190d38c8eb112d37eca464cec6e8a9699ab64a82293ab85869bf66b6f13e42cf66e8ac90b64a7ce7635b86bc848594c629ac908f99aa16dd0d7829219794985d8d775f)
(b 205
(k 0xe332cd9adc629291466d9aeac3be523f5461a61cd2729658ef1421cda6fd119b9cbc49ced6e29b1959dec24da642ce66592f12f90984a96192524ac559d8c618c34293526ab1192b7298d710ec312d85addba22461a4ce394c508a15d9355bb749a921968b7b9acede4f43261e6f921c0ae72f27b3b2ae2937929ac590c2c2d53e1ae5358b215d892b149689f5da4d6705b181cca6b26528721e8293164a7c1cc4fb0c56a4e52cb18621ec5252c94facc3f6524a592b7bd96c358c918a6b5b9ab5d862ca5396e8a309f35b2c33e3bd58d36eadc6eaec698b76489a994ad9fd8ab3b7897b2c32c54b152634cf615b2f3987364adc358c93d92f5baec4bc2fa158a3256e438c53facec633)
(k 0x730f667c62cbce6b72f66e8bdd5d96a31a667d8a58eee3156397acc5888f18d3e23c4f88f5646fbe4e733162dd5d8abca43992d2c6eb18cdd10e656e12962dbd772533b4d49490fb1cbd665b)))))))
(b 162
(b 146
(k 0xd318b350b96992d6789f6695d33b591a7494e44e94969cd58b0b12f55c4a9574f93b3aaac9ba92b769bd4968c36d99123b5962bc49689aaed5625b3530d622bb2537a6351246d62a8cd58aeb1374e9374690b3e837ad51e2dc55b4c8edd4558dbe9cd582216bb6693b23a9d26e4bd574516a34d6e2242ca3d562ad5f0b0adaec55ce6c6224b7a3d5f35628b714e51dcc5a92f2dec657979135b1dfc85a6a89b996cbf89795c9fabd122bd2a53aad86df)
(b 126
(k 0xb5cd4968b726a9d0ab9997359a3d8b0b25e2d45adcc62d5e164949ab14b0d665ac92ae34d6e42d8ad727a3165e09144b161625e756992d25b351672f64bf4498ab659291932f11e35dfad32630b5b8ab12a58d6a1f45ba54aba3d570b1260ae8555cbc4d5122e70b4798597abd8adf)
(b 176
(k 0x3ac3ad54252652368f75847cfe5ec50eb5a8cb69a8c8582ecdedd7590b23a51de61b65246e6a1bd52eb6293b08db05d63067b3512f5dc750b6b9292c72f08f2be6fbc90b9bbad9223c3793b4ba6e9f23659b14ae89aaa5d64f50a2c68f5abf5a6b7)
(k 0x3cc34dbeaacd4a08951a6f50ac9c58adf948a12bc57dbed32ee3f6beeb9a8fd0d36fb6c565be69b1616b71e24d4df98855b5caebc46dc64b98ababcd58a1d4bc951b1b7d492a242ef24d6c7574ec6f9577acf450848b7d96276eb16347b7d8a2d5ae10a5b649892a3753433d232a88a39ea15a6fd1b19f8d727fa53562b2d3bd95959bf439d8c8e2c69f11e35e7a46494bac94b7f66212c77f2d8a32b208ce7d72ef6337dcc2d5fa4c46fb05ae13a23d6a5ed632cd0afd699731bf7b0a75720f630dfbd951b1bf58aab1856da0e7e837e8e7a4f4df20ea92934720ec91d61bdbe1bdaebbbd98b112317866b3463175f6310a37d5235d76665937babcdd6f2f))))
(b 160
(b 176
(k 0x33c71b2cd72aed316e72458d6ed3b78811d6185e6c5056d8d6ed3bc8b1b4e7b490b9658fd718ad6997931aad15b9d2aecf38d8b3916e2dd323bd724d497ab4a7bbd8a2d4ad6493f16a2896b40adda612b4f71ca46e84798d5cad51d0daa5628b90adb1adc4a86725e8f52b15a6f919230d3e21461bb44bb2d5a1bcc325acb5d98d25f7941c5aca58acd)
(b 146
(k 0x4b43de4eb5374388adbea3adf1723dd5e4657624cb92b25ad0a23d2eaf1be5a93abb6d8af15ead37cbdaec8e8df7ba1586cd1da5659a0dab910a295dacd8cb3c2ae4e14d59a9452ab4df14b194756ed31ee25d7638c53558df0a5b8ce46fd1452d36d6142df5356e574accb4ad2b25d6ae5151e97a944790a9388fa7ad63227ecf16f1577f998895fe7e8f1456f8859fadcb8959d387b8aef6a7d5c9fcbe3ac5)
(b 126
(k 0xab2ae37e0ec30f6abbb4ab93196b6c568db7b8c96f864b6e5ab713a2ac5630c9caac33accafb58509bc37ed7395bb1430d9a2d42b56f2d6d86b9d45ade45a89757b345aca42ad6a4cd0a5fcae1d4b6ad69a11eb557d658b19)
(k 0x850d36dad47e93f10ab362bac4f45cc1dbe30db636d55699332f34d20eab8b3b9dad8b270fd6591914b8ca3c5ee3abb6d8db1b7195291d15e1932159a3d8a3f4628856d89cc85a6525ae731c3aba336b23a36e7e3146bc86c6bb23a29b216b94d42922a486f94b25355bcbc4652237c48949758914eae5964844b522b9679ae4c4ab8bed5d761771996bb59a2b3572ab39273072b2565d655e9a4e54de49592b2b52b2ebbc97516f592b2ebc699d2b37996c84908a7cb45dd5ef24fccd95bafa3c96adc4cf3757ac95566c74dcaf257cbadae9255cabcfc5d6936b29ab7acc64bf931ab97f55da14b88ee6c5ee3b2f5d933166eb0b6dd69319b5ca58aef))))
(b 157
(k 0x1ab14257dd7814b44795f5d8c57ec94ac8c5ce95518b59968bfb15faef15657d76334d0b147ab3e5a1275da5c61832a3d8aab6fbe437df23bc7cbacbdbf54613f5f34ea3478ef0cef9bf8fd2be8f0c3a693560855b15f23043399d75b2cc31fa3f592b377dfe971b1de4b58252d4f13e0df6f5dd7c5be5b4718a2ed961faef2d87cdbcde166ef4b93f1f223ac577dbd6355e9d1e29b2519aef519250cb77d2462bf6d721)
(b 158
(k 0x34d4d29a23eae37dc629f4b92ca45b8df4e42ee216dac5d8bbcab9fb25a5cd4ba959a694d9c8496fafd1be1dcd9a4dde75d36ae4947ecd4ab975347592eac97ed36972f0ababa4a7c834d6e2dd92e3a68ef192236fd1fad33befaa51fb3d1bd7e9593f6f632460bd6af4d0babf56e314245fab718229dc6abbd864d443a8d75bd6696df979570db4e8c9236df62b8cab94ba48c58dbbc315aec115762be66b1927a3269a3dcb195760b243abbcb1971928c5a6bae5e32459bae53210aba88fd192f7b18dd0fb7b1fb995446ba6e35d5763ab92f03babb4ca3928b70af5bbdc9095797b147698155e5ec91a6df608bb25ba918a9d2c7351beeb7c850b244b9966baec55921142972f6ab15737baaa24dca6d7ec6c51624bc50d449495d50c858afd15e2ea75449295c8f960b7ddf1d)
(k 0xd3236f71922d55e5d440a95a7291e62a2c56f8a52eb59175aca241ce968f11b52acda63d5a10deed14daca45922cc599c49f9671b6b8df1aec911eb56d8a59514496692b4d46152f306d5288f658e2d31a69129652ea2db56cbc46da62bd8a564acb4cf3a38275a6b716e1a522c914b57992c518a16ec938de4698cb548b764c6cacb6e5ee3))))))⟩⟩,
⟨⟨(b 187
(b 161
(k 0x99bac35d22630853a92208599bad923ac48cf5aeb32065ac69ccc630855c8915b8d356acc54a0dd60ef330e6bd16aeb2074b6baac648bd17ad32456e2dd564cd76136b508f5b94ec935cc62cb0341b9c496ca54666546064cc75acca5d45af3918323767bc93d2ceb3b58d31829b192632d634ef29eacc83bd8bd15a46cc6c927a3bd7a46d929b2d659c5cdae9eab2be46eca2e6f22e67ab3a58c91776b07eb316a5e54214f31b59792cb1b64d9c27803f1d934f99bd456a264f5ae305de27af37a9d644c25d573d3575f125b2e7cb58ef998ab9ee3ccf8ab206439e92d35bb725b8f99d9ce616c96e5cd58b9cbd7c4e4398fcfe2e51f9f2ba998cfaad979ee3c92869aac3bd56bd9e92d24a4976665bcd9d6763)
(b 157
(k 0x2cc3f27e206c1418af19c4e63e2671f559fc8359b6543)
(k 0x3c472bd4929737a8f5778fcb39619294ba79639ea3c4de3a545e2324a58b3a3a364a1f31d39f258d8bd0af6b84d5ed8cddd2e7ab724a2bc59ae5ea07f6dc757a0bebd778d324a5c8757a93f8eacd92d91ae4b6e651ec20efb0accc632455bbcb9bd47c8f929b67b991fb09479eacef74327e2f6663e64a23c47bd469c94538cef9b58d32365eec235e7b1d17a475aee71562ccb0cce3a2f5cef9166b087cb9d63255b96129ef92d7270c1ae93d7adec3f91d0c960f1d1e2de8e51ef61f39f93ace865ec60a6c36d82831a634f064cc5e8bd699945793f5ea3e3a24556192eb7a8b5266bd73acdb3131a611b47b06e244c59aed271ae4f582db0b3b288f69859b4db652e4ac9739315cc92d851724b1b9c9650e76319acb88d3497b14a8324ab3589258dadca096f9296fa7b644d95159d0e3b03)))
(b 99
(b 161
(b 144
(k 0x317132db1b179968a5a4a3662d3c246ca31732246822eac95ccc4258bba48d32f799234b962a2ef316234c5ab244cae692122bd122b91deb1968d311e594e78b0ce25d8c5952e3fd3d8aeb05b4b8d317ad72cf33bd84ba583fb14bbb5c9c5e8c95d89ad3d3131f256289ec8462decc7dae923acbcb245ebbcac90764e6e5b05)
(k 0x2d46288f56b4c62b5c698bd0e6d3568b19688523d8aeb1a634cae18aef1d72d4b81f47875cb4a292d82b14ff6322e2ee4a6345ad945dcf616495d6216eb968b51a6c9149858bb1cb179eb5c163653a929a4855a14b2a3d8aebb8ae4648952ca856b85ec15de35ca0c9ca6c145893d48ae6eb5689bd6477d74416fb352c682d358a49cae93785bac3ae16c9192d7a490b33652e82c924a42d22245caeb96c1c23da62d45292d132755ab6c2455a2e54ad38599b0b565d94c594dcd8d312e47e2d9bc79052b252d1e5f65d29b2b149990bbd963a5d245e85ad8f3632e972d7596f17a45e7a75d8c909518590b75e2c9e90510ab985dec5c8b9b2d2daf39))
(b 211
(b 158
(k 0x4fc50d5b2724e4891f5e90b24f130bd6dc0cd3612b21cc7fabc8f937c2d8dd64e66220c43dcc65aec52bde4e524a68c9a4d860a7b1ee2448f9ec9ba0c64cc45fb18c1122ef728d716575bd5131ef03938c718aef18b2582ac47582f2639f1972710705b2973107270c16bb957658ce515b05a48b7395ef3d)
(k 0x3e48f8c762c2c8fc0c72c5c15d0e6cc1434d5a93889ad45ec5de652481c7e0a315d77124a4f49ebc62e46492c2c2467a4f5e317b8ae46394917b3d779f242e3234c60d0c60c9469be6264f42458f4914346b149ec7e0a61458b947894389c9c6988f72878c9d925b448bc5734f8bbd47a87f15af985892c7e061f2732caaf1f3491639fc7c5143dc9e06f7899132c45ea274f27a42dae53e2634e06db0d79e93d7bbcc8194589c9e2ee715e2f477d2463925b0856e1e7b1f829491a67b0699bdcc5c9055686dc16933d858db2e62e4d2f12c67996772cf62f39))
(b 191
(k 0x36cf50917591dc58c93bdca938ef18b58bad5925b27b98e55646bc9c0f6bb93c76c239c2becaad24ebb9ec1c3396527f734797317b8fe7d0e71cc3e7d36122e72df1d5793f11d62be5ca93c4c9397b47441ef327b28e73371d9691d49d7636c69bacb0c763f0317ba383b0d373b268a23c7a98b6bb129128eef7993d1722e5af712f652ecef52b22b3732b33dbdd1dca4f49b62cb395959c5ed770a47ec269cb3e7ca3b967b7b8e84be0c4b8fe5e50e31463bc4596f2bd17af92b9a7a3dec7ad2e4f172b630b1d4f4b3e0d8b9f9192bac29192f31db0d9ce3c7c8f96541ece34e316cf1dc282f4cf670ff8fb095ef6b7c14ed87ae0505629652e38751e2e39c34cf3a88e51de60d9213d585fc7c5c90848c5dce0f63f87f17d9e3b3fcd8b897109e1c728c97ae3cb8c0e974f)
(b 121
(k 0x16112eb15cc4b993491b64fe3b1725a1b71d8f8f30f6eb15a25c96db11ac9858bd16e5e8dc33ae45684bab496db142c9838e71ceb90975e8bd2fb6c5863a58b262f630ad8e846c2d7241c47e8250ac48ea35929b0c22e4be66cc58e7b09a439d773d1231b22e66eca59c8be2e3a8d4788d524b3cb4475b647593174b8eb11abd3247a83ab6c992457a64decf6af18e1928f56a5a32483192ad8588ecb60617b1d1db47b244891d6d890a7f1d0eaf564e6c6d9074b8bd3c418db15f8120d7634c3fae4c9a4820e0f672a265ede5267e41cb120f3db38b7c769f9b969492736720612da0d9ec37b17bd3d6e3f05)
(b 111
(k 0x22eaf16a8e8b511b57c7462e9f057a8f5122bd119a6ad5e6c524e524a793d06a975ec5de62f6c111a29636a7b160aef20a42897778975a90720e66e9f0556892c2c1ee0aef0f7b9c0d4ad30c5a7a9246c94d3f36bd9638f8ad29ad31a620d5a62bbc5b8d3a5c960e34c2458aef4e43dc96163e626162d30b5558b183ab606eb1623a8b9c1d5a24f077b858bd5228f8b114f89bd48d96258e9f1d2e62ec9)
(b 101
(k 0x1e7672de59d37b325a4f63a45f4e34f679fe7c8b896c1c8db4f3fb3913b7b946491f23f3d699251d634d84495d6b109bd95d73d838bd1b6f9898b3cb48ec7e0617adb25a9fdcc17adb9ed9c9e925e7c7c2dcde2f6315a2f45ebacff1a7137c8d3d26721a70723af717b2d1924f5a71f8188ed9c9e91f0bd79d9ce79f1f21d57a9b1924f5e62f5b763227271f269b962f7b22e9b881c1ec240c8e91d9bc5d1a3dc8ec0c649639bc5d622ce3fe8f170d73073f8bf3e378b1ea524f7779077f8d31a739858db8990734ef723b2d30e34ec71f81d6d4b)
(k 0x41c8291d3af0556c94a48bd5d9eef9176127b98d60e5260aef2ce5cc6dcf6c661c9f9fe9e36c8fc748eb26f717162c39177f88182383d8d33b39811de162c98b88e8e2c41f83f89a0f619f8ef27ef944c6494700c5c55c0e9e4f44749ebfe2e40e3f671679f845d7b25c5d1c2f67a8190327f2589892d1c9fcf62f631de89a0611c2d804819519ed8c8c93db18b9c1cfe2f4fcd88ec2c8ece4948c583bbc8fc0eb68f)))))))
(b 195
(b 75
(k 0xef1cab10be41d5acb20ec122e4c481d8db640dd620ecb93adc4391f12edb23eebb18ab4649fc5d0772862c1e4e1cf6314e53a7dac6091b75b6462a4e23c5251b0b0b1ae8d392c1dd6c712d8383d58b497992d18ad76d89129f4916b2d16ac73165accec96c65ae4ea7b15d70d)
(k 0x4be3c3ad8e45c8bc6d6e3154e872162c65a40c83ece3e35c5cb6e2e18ec97ba6c639fe366162624968b1f8191b0bef30c992d162eaf20e4f6d627b07a19073dd8f271ea2e447896b6d92e724e2c59218ac95cbd62f4f24e2e69e67c73d3ca7c9e5a3d47ab262f0d072be55a8c98f5860e8d92d17af7819031cb2d2628d1de4e61641e065b477bce2f3d1278bc6d6e47c466924962e49e0e58e3f6122e59517c788babdee67c81d8e3f3d1175c9197b8ab29d3ed62bcbd20e692c28d22e34dd659e4f3d22f1b1e645deb4f638ab0c555d3c96dbc7a9955289112281d955a8b8971d6ab628a7b2455a4475a5e5a1330e316be458cb192c14b862c9c22deab95599f141b18eb1b605b2ab46dc5c196c9b1cb56e4b2c64b44dbd425ec6eb4896341dde2822f52f63b398bb799e1a73))
(b 203
(k 0x2f4998237caec53ec642e7258dde47e06267132670b21739176ef1ef03d3a3c5d84bc2e6662ca76b272b093923a505d7851f3613da364e5fe2ec25e64cb2e45e961348bd9e8cd46bbc7296799be61623aad1ceeb899272825325a35dee4b4a0ab496a5c60a84776326e06b719225b4175a3647452b4ceb12ec5858ad3e62625b1d3ae06c72ca7a8316baeb2d6e5778ef6b9077f8c511ecb1a6b713952b1caeb64a7862ce5caf98588eab45dbac7cb1c4bb66262ec5db660a142731ef6f33a41ee62dcfb271762edb247ca081c8fd9d6e3ad8f631f2183796dcb60683)
(k 0x2d460bc481b4c8192786b5cb792786bac4794f868c1038ceb04ee3cc524b2eb63d8c3d927b9a7a3e6063949eb6e2e18b0b82ce46b8bb7790b1422958aef728c523ec118b0b182d78282b606c114b0b6d94909756b2c69b1c58d62bb1222a61ac575c1c818bb10f131970b6d88bb5de629e0a32c8f8913997393aedd6e721635c86a945b97c6293d609cc63d3c8bc9de612758c1c49d2f0d7590d21aa723ec112ec78287cc1c5db05caf5))))),
(b 179
(b 157
(k 0x524869798ed445e8a56597962d8cbc90e25b7b65d2c64943242e52a325628c50c586d16e62f4aead6a5272e52f213962a3ce6272a541b2dbe10ee51df311e2a5166bd24a4950ec52acbc963598ef3988124aa54c506cb96dbc90a964c48ed44ced2dbe5469217b7929b9752c1cc1fa1f5641dbe5b4f189778ab598bd286a52ceba58da765a824c47ace6d71f)
(b 127
(k 0xad15a2ce9a2ce5ea526ea58bb0d3a28999e85398b7c19e965174f2db7adc5be5a31b2c2bef64e54b58ebe0df4528b639b963a78992e737272bb1725b94531a3c5692d5aa1ca28a6af11e5b90eb3b7b14a6a325365aa58b352d63978c5272735ee6e25e9e162eb324495d6c515e6586f0ce531cd6edfb7c1c56945859be9688713116f3daf9cec605e730c6bb0acb14e77319623cde2c56e166b12dcbf2d0876284b4e66f5bb7edf0d089b6863379963d458bbc8db2452df2df5b96f25a47632df0bb25aa93992f10e9159bbc59ab58b17)
(b 197
(k 0x29af317adf12fa5d24b7af27ccb48c8dfc08af29aeb1dac9a48a6cc51d96c1ca88f12f459b15e650d9317)
(k 0x1a6f316a8edec79917648c9d28df4c90b1a6eb41dbc3ad1dbdc7c56eea1a74923a3cee65e6d77b11fadd2e5e22f2f13197a3b7baf8b9263451a6f312d83bac96a2f1db79cca886d928bd6088352852bfcb7b245bdfe2df4564f6c4e1bf6fb58b922ec920d2e42c5cc66c95990b1766f292b747c7794b978df5ccc48c87fd24c0b16163161a2deef8bbccb796f2decb8395d86bacaf9518b9fe314a8c5edf1d398cd21adf2924368ac925e629078f8b72a2b1242b98bc748f8a0b7c65ace0e5be1aeb2fe2c9e939b595d4b852b4c52de56618ad39292f7692f1da71e3f1d1a616f413985bce5664bd96eb8394925e4b5661cd73311255698af3166eb869411de2cd8af38bd8c6f862bce3232497b7c528dfa0a4aeb25a575bf1d839451575d05769acc8ec9451592ed858c53ce2eaf))))
(b 99
(b 95
(k 0x294e315acb1b2571a6216d348a3c48862b4c3da451e15c65a0c52997197bf759728f25c474f0a5698b911f75b4c8e0b1c7dd6d30f311ba6ac6eb698dd6e3ace34b9cc0f6ad14a83698010ad292a5698dd6e38d2f2710618ad316a2e5de20c52ab4b5c7da647658d3106911b32d2961d5e22c5a71f16a16d22295a6c5478914bc14528a5292f956856881dadf3058f8b50b52bc14494aeeb62a2e87)
(b 71
(k 0xf71ee8eb4c2956e162ad16ea56991d5ebcc2f5223bda70511f82847c148297d621ee8f0c2b7698bb11f9c89d8391a9111d2f837829055d89913a8d0ce8348ac43cb4d96eb2bc2460e0dde224489a0e22ef52f9139399b8299c4589183889a2dea870911b90e22c83891898dec682a3d6224483889d06c62877b8299c96a1c2c46e48a3d7a5ec39e7c4e91a474e2066792348b5890d1ef0730d8c48a3a4b4f783c9d6ec9)
(b 203
(k 0x1e4c50c572a0c85891649e217c41b95621217788d85b958a8f23e324f1338a54c9630f32d1cabb1b28b1a6835882197c970ce735e852a3c839077c907468ef3386d14b0b12e8d47b94338b54bae58a5711e4748fa3c52a0c64d8cbe44c5050646d8aeb2371d226e31da868f78d89146b24e619c33a2c022f7649cc83938b915a2047c9d462a34761d4565f09762ae6314c68f1922e446b265a41c64c0dee44d5a43477a3486ab58a7372adc6289c97c419392fa2c2c4be8f1222757a44da6737594f2c7132164ec35e6244868c5a78c593c2d72cb14a2b56220eeb628b52c4899398584291b0777b15ca2941856e0f26758cb4838a5a0ab4a0c7d9287)
(b 191
(k 0xc505bcd80f3382f8ce82b2c62abcae05e8d172375ba2c6485f21a338ec62889568894894ca38d32f96dca3cc5ee3ae511ab926425b0564af4ae9723a47d9231489c7dd63c4a5cb4cfb169e0c98bac486b148b8b56298c488f162addca3147695d5e162c529e59e965720e476decb82a3c4697241da6528c91643bd420cdca6723a69a2c1ba45622c31d123070c23d60a8cb4d8a14228562672457a87)
(b 215
(k 0x1e477b146dc58e6dca831ee7896d17c2dd3d622723be0ee562a3c768f14c823d6ae562abc3acc5b251e19dca2c54a3943999c2f96a56abd8a17c055e95c788c10c2d3226c95890d22e8396d9cb958a0cd7a5ca1c20ce628283b18c50e78b227630e6e3798f50f38b28e8710f63648e31033927464ae64e28486b145085c9d5224e5124353a631ea871ee314c68f72adc478371065f4e9e653c33a2d72172733cc2bc9cc6cb)
(k 0x9d1328f3cc45ae423ec947899768bb6588eb945dbacad628bb25d7a570c9478c9116b993864a3cbe45d0772adc5b856b25620ca810854b95ad36297a8722e3b67299aba4f49e8a59cd649c91727305c3877c1e4f49b38af125b7b9527a38c512162a5b890c58cc950311e62c5e9e71c58a2e45d7242e724e60ee50b18fc1483c9c628c583d3ed6162671b25f04707d06414be8f196731928711aafa58f71ee23d22c93c47ba64468657b85b19d0619d0eb11ca1cc7ba95a60a53c9cd92b714975883698bb5ab2c5a846502e51970ba386923477ac47bd3ced46e3a11b77c150b9c8d308d48822a454aef838a512ad37ab171663))))))
(b 195
(b 59
(k 0x37cc52841b5632d2162964e1a6df828c521b2d75aac8588fc0dd62945c8a51d68b5a91f55b2c4b5d661ddeb12163be36c582ce44bc96bb66249457cc42c89295dc4c7d1eeb818f38b89ec2e4f4717225a2bdc6df938cb1bea5058a446f94f62a951eef828bcbb592324470c537d4a27455a45968f09165cb5d7072921b486ae6621bf0d758c57992f45d5e3b464c1c2c5930d45e9e314968b162b04315be8fa960af5)
(k 0xad0ad378f55c95ec51be7baf48190b1bf0711f6146903769078da1ab71e645d7a26d5a3ad72cb24e4f476bd43156eef728ed29ab7648b1e3dd61921eee55bc1e0653465d846598772cf45cd3c988b97298aed858d5a5e1b5b1e621adf758c5828a5a78cb1bf3121af3282659d3b5c9c37f6f4f1be4348dededea7eac5e37c466921d72d83d84828e31be1fb3cf4ed1be3cc034fc79632c30b20f311a62b597058faacae8af9294a41483bad6229483c956e08f2fbac2c51f05659da1423d56a8715ee518aed1823ae0eb11423ad625ab2c7994111ecb75adc6646c2d5ca659db0b09cb2dd70d18a3d5623964e394c5282b775c1eb6283050456ff6c7590d5754a23c78abd823ac58abe4a431d62628d57a4e09160d9e0b6b105629d63154b4f21ac58d37984f4d873938d31a64890c0f93e0acb3b55683))
(b 203
(b 67
(b 110
(k 0x3e47988f72d1c6f94f7cc74f51ca294286c6e5468d339447ae69e14b1d76c2c508c116f47b951a34cb910ee5a7c1c6f825a9db18b7217590af459cb7c608a14ebc5ca165e616e2f51f39759eb0d)
(k 0x6689d60c4c2e46fce5cb0d1723bc9cbd477c6c72c34668a8cbd930b20f0352bb444e7a3dc3cb7c48c34c29854696f9e8df8d89186a96ba4b483c0cb98c928f61b1c4c79c36821733d216ff14d8ec4c938df75c366629498a3437e733d27b1d122245922446fa947cab5a671c4c698c90e2dfb08d39ec1c5d9ee41c51d1f036fc6c3e60658d7221c911e2ad9c8c91232d172ad20e0974ed8e72dfc789d5dc35ca474e31cab912f4761683b25dab719a3b4ce56939272cda449890775d0475bbc306064e44dc0ccf1d6f9030f64cec237e3676c74b1bae3e1db2744c2249d64c0dee334a509d81a1ac90de1826f6fbacf35daf422871cb53a49c9cc76a2758306c6eb13623ea217b4f96c76061a640dbee513d7cbac15a9d7292d75d1c6faa31d898f122652b7ca48f956bac8192714a9d6f8c131ebd75ce496ae61acb))
(k 0xb7206cb2c6ed27a3fe3634e06769031f281d8e9ea50ae41c96a1c47d3ede2946fd7452d3c15d3acbb1bac899e22056e3d54f6284ec4d96f30df8990723a2ee0ea57686f3bcff20f0d10710e9db19637ac4d6253cb1a75393fc23d3b130ae2c6597168f9cc340aea96f8a92bab177c1d8a40c47aec86ce48ea8f7b23a2452f4e9514760659460c0d3986d8d96e50df83913196e513b790876289d65d3c85bb6c61bf131de316168121a9d41d424e4629636585952a7481c746fc1e5b27))
(k 0x2ec81ac4a514f52875c4d6223443b1457ac4678b15e32e2e4f4c58598b23e7b82ce43d8dfa88c51bf3157852b1493ac5ca1c6b1828ad15acb2a2c51a6274ef47ac5d7072c62c5e60f763759070de988f98986f8bac5ca0c6c582bd4819076f8cb2a2292d3162c1b19eb1318b0b14a2450e2c55ea7c1dd631453e8ab7c4c7ac65e641c699596fd8c628456f9ac295a6a19391f27a3169f630c5b1dbc98c9e0aab)))))⟩,
⟨(b 112
(b 176
(k 0xc31434f89aac50f2ad7c4bda2cf096cbdcec12d2287458794f96d34a9849ac498b065e17ec31322772f44ac42c686306622c5aa7dba8d3146e7262c129b3729e53eeb431037399560931356eb3b47931162c11624ed82d114fa18bd14d51ac45ea6676e796896d3caed344f90e3aeee2c4a3a7d0c28dce589c33b87d946a91b25eb1216c1688a4b4542344c5ecc5a65e3469239d1e2d54305153688e751d3f0e34c979798e98d85b44858a7608b1638bd286b151bac9b9bb3875a316162e654f16b1978b5a7d361e2e2b10c118eb1a6b444be9e60b9e5b3316226b37af83163b79608c15e61628649ac495b169a18b2f14597977a1de41c90b62cdc2595d2fe956294589d344b946d568849d7c1a30b6297158de45db542fda258d35a630c4762e41546b12bebd099508e10baeb588bb142c3262a75eb05cf51)
(b 166
(k 0x121162286db979430c162d46564de37031556bcd497921314d1a1860b6e561827b151538c14eb6ca8b46aa8dc74a89432f254687856d94f43cd4a1ed10c15e84e9ada8b070adbaa8f38dcb4b191b96869d069e2ee58ca6d3e8f21a19632c623e8f211bba7cb5519b89d30f932e6e51776329e62c72969a79f70e3267130a9d186b1b196396d965f13)
(b 156
(k 0x1070897590717ab13eaa33129e60ada50c50e5b79183516d8a51599ad0c296562ce79a794da1cbe0e0b2db182305b74f1822775b305d6b1075d6cf6d798c74b49072d28f2cb59c38b113ec32eec61b636e0f2f989414eca7cbe5b130bb6daca25ed729b4f839650f6bb1475d8851ed3e891622c52e41576505866bb19632764ee92b1276db29e31692536262c663471ca3169f07479072cadb96c842c5d68aa5a51458d34a7d1e56624a7d366e484566eaa8d3e771b)
(b 181
(k 0x3152b2761474f588a360d0cb28d114ac14ac60d0ef2db14db38db1bec729ac1a794fa1c1c53db66c873af4519513db6ca8b0d824ccbc885a88dbb2b05a35514f2b9b2534b1d1c3ed9453e56575635160cc4a68db30ac118ad1a795129f07a1c3c589792628594775e651e2c4c1b194236c275b6c12ab4d96c846f8b1d04b8d14b1d35a21cdb217647d8cb1cb58230ca78a7d070e57442d14995361e2c65ac71ca0e547d3c4bd8d62d12ba28f0e53ca6d761e2ec47b0ec658c5fd3e5ac1b2860b6cd128b73033478c74f8d113aa52d2711634d51d3c4bd8e8f13)
(k 0x1311462c51214ebd6dc746d93b8a98d0b36390c4c958a3588a76d9c32d1464844fc7423b5f6de2cbe1b71d12da3c869e236f311b9bb0c79898c3dd646e3a0ef313ce5ab1a6b1c8d875a8e860794fbad5714772ace5d11d43d0c27d0f1358831a34a6a7d8a46c90cdc50a2a4b66f4d61b6489831f371309f698b175cee9a0dbaae64aad3431f174314f7591311e4b1475b11ec3356ae1dc11bace112f67a1cee3a514758eba68a313eeba1c74888a1a6c2e5629487a645fecec11aab1276504838b188c3eea524bcc3c51b05d60f6a718e97b3d0e5ad1)))))
(b 119
(k 0x146db26ec74945d9ce69c0c4c86760879c2d4644cf363ad48b8bb11d23b2d8ba8d826686d93b61b044393b928a38bc75ce3050369af4928a92ee067c854cf4bb162c30fa4961e9760b5c4794328f0b518d731451af55231c949544f64ac115b94c2c478a35a84327abf0f69727aa360c754a1ec639561ed7ea512e54a1c9694a4f45d64ac13ea8e0a21c35aacc18c17c93b10f0f85a8d7213c33aa586d1)
(b 182
(b 120
(k 0x2c461a6458885a2586d924a39d76f91322fc4fac4a9b0db22ec43b0d824cc61c55f236c1ce9d61b645f96227586c127692be6ea7d18630cf630c61c745f92f619658230c2c5866b1624f5871d6c94d26a597cd8c9e8a93e443b064b0f)
(b 124
(k 0x3ac4892f3c94643d9e44c44ccc596c30f6c84163aab0b650c8db6556871222574f7587b52a8d82bd11e29c85afd8246db22345291b87afd8ec517a42dca46df253c97afd8e4bc5ecec87d05b221cb2965759f42967289c2c828a925f653caf582c3)
(k 0xc317e1469d11351cf582db14630c63bcc51b6e26b510b829212ed8e28c518a76d94f5292f61b044e94636c4bd62c360c4dce7caf4908519cab50a3a7955468a3af6b248616c16dc0c4e9772c6522530f9d8a911eb524a1633b54be49688ea35622c56a456824ec5ad4e4a29a4a56ab187b65862e45a96594af4db03651b4d5a9e643c6cb0c968a3d351ee54eac58e23d2942c47aa42e9514ab1d8a22461cf5514a42ec8ed1c51cb5627cd947c9c2365864b44b5e71322a28313b0889aae8e1f27596d949592d8e92a4be2651c2cd353790e15629d14a2269561c2c545c26192f18f4d35e512a36117f9dcb563250b611f653c91d1372d91ba9b650e23d8e0b6875386711397b9ca98b19db65862c458d8d766cc43ddc9789592e8f4f28650e8e2c6c33b51af582eb)))
(b 105
(k 0x10f12f9eb04c50fa36dce4ec0c978c35890b226c16dad4818c344dce40db6bd10f97a060ae97544a794f97c3d8e42d827c86ca071d29e9792f07bbbd0db27cc3d7a4bc22e5ec727644e1ed961b7c26490b65862d5b62264f63b2f22f2b0d98eccc8ba3a4164a1b73d97dd4fa4f458b0490be4a189ecbe3ad9b193517b3322e2c44eb0db260cbe1ed727a4f5824ed4242cadcb45892f9690717b5b50c75725ac94ae4bb963b3a1c4f63b4f14da7ccc17a87a1cec89907c287329b3b52cbe1e4bc50ad4928a18792fa990f9db65862151714b0b2ca4be2e28e16c1226d36d87d0c7b10ba43d8a45df38523a7923627b338e93d9290f1558ecf4abca65ea529e4965e31c92cbe9abbcb60ad1)
(b 98
(b 120
(k 0x5b46cc749320abb1b2c311d6691d528bb758bb6d89d99d864549d8ebbbc9430d8230db31d3edd48b89f45e5e1b2bb0cec31761ee0630d3230db26b908a940c4bb04a1b663b632d28b917133355dc608c199d364a33c52aa44bd4353b040ef3db4b663b0f)
(b 116
(k 0x44c8d92d89b9489bac97c745367a27b1d879b675894c3ceb4392d18e25685a6c75ca474959d63e57796e160a9d22e1be3a47572305b6304a97597782af4549172eea525250eee4f69a87878d314fb5b0452aa5d6504a89512ea8f22f0f1e851dacfb6912bb593d8bd35ca43c5287dba93d87da4597334d9d933167a6a04a08a3a6a94a694d99b160b25)
(b 104
(k 0x34c9296960c745de8656c51c5e2681b6c2a68218e44db3413d94325ec73e61e4ec40da46cb9c94929b4ad64a21c21db216eeeab25e23db2c305fa18871e88754a0aa32ed82eb)
(k 0xc72ee9d1ce395a66dd9463cd473c94529056087d415f2275a6295b7031f25d87ca047c94197c4d821f2c325a4f63ac714181846d6b4d63dd51a2a487d251311d0c340d367a27b217c94114396dde276525e30db221f4d2ef136091318f217ce153a053d3b3b7cb0c52842d35f2c51f23e452d365a2ea96a94a19f30f226485f2e52e98b44d3ac79a8e7186b534c8eb04d7937306ca30e5223cd630431c828510695a886526b37878f44ec40b6586594a0c144a7333b475827d2864dc306834306f96ceeca2946ccdcabcac3e90f2fd0c51cee53771768e84b4cac75a88b738852424d54440c3c206cb2d11e4ec576e3055385b1ce8b1c285558e71f3055186f5d9f58269d364aeb))))
(b 91
(k 0x10f07b2e9059e98eeb0959f4c775da459495c2d8216a595d64ae16c1adb6c4f84bad8eb558adb949490f6384eb3616a55a93d29a5a4a7e7c43cec2968ee524b059e9dc5a5058d92d87be48792d6d94d4b4adc3d4b0b14a2161d4792928f653e86f25b6542eb65ecb286143d1c20cfa9709494f9e9f6aa2964a53e5b05a6bad822648e8c792a170f0da4b5d685d6d72d11d6296ea09ed3d82eb4793b276c1276dba8892a1c94ddc45d82475bf4f1f292a8623da33b878db14b1d26f9f1b33b11b7cd3c6c94f8dc14689137cc3eb6bd)
(k 0x11b272207358e91594872b1e6630e578711d758df0bb60c0d86276c1112c3688bb29e7b2762ee3ac15ed449d8bb9593b182bb8dd8c898bfb0e0636c8eb4672476872d1be33c6fb65564ac2576b75b84a38bbd0e1e51e761ee0ad133c6f93d2164a67b0520e4b5f250e7b0f688829b425d127d1f29d0fa4ecf5d6ab608a127459e763054edf1675088f20aa16096704550cddb2d135d86344688eb63aac40c6bb958abb14e29d8a544bfa85a242d4ac11b25fd1eb1ad42d485a4ac17589d142c1688c125aa56f96525f636bb0d2b4d))))))),
⟨(b 107
(b 95
(k 0x2445abb45abac2b5e2176ad7590d3b87750b0428e16e310a42d137c8ad152e3216f9519191830f176538969dd5b139788912a2d8ad39a7cb19fc56a1c938f958cfa3e61e1065a7786b7c5d95e2268908585ab4ee2ec8db0442a6456a546fabc448879ced6872986107c4592c4a736599cc2155a22ca9142853a8b925aa1308c139e854487ea15767712977890bc752159cdca42dcecca14321c78b1bbd6689a1c7f88b2155a37d121cc8296c226aa85599fe1ac5)
(b 185
(k 0x11918a18b21868cd928438b7b8b6cc719a25b6362bbd254e8e37a9210e621572c518adf9cc2c5d867b590d496aa48493bbc62c9572524acb1487b7e730116e37eaa3f492c3c6fc2e7229b590df87dadeb292b23f4acb14df5b855d8b0b778a315762e6e4a0c5bcc2c53617590dfa6b258f1d)
(b 195
(k 0x96d5450bd4ab8df7a9554e498bd6425fcaaa7462ce64b0b25e5e5723f5eb192731b)
(b 55
(k 0xaf01343b1c31ce6b70ee1139eeed3f2f0c5429765549294eae18a8720a776392510b9eeed6f9b24a2cd6e3d6362de273b096e3d0ebf98f5b87314f4fc765e4be1a3e44748dd5d0ec723ab191327ab7af913a794f11d87be6afbb0c73e63a4a6377f1be42d022c2506c64169f214ec373615533c7420b6f0f585d5e420cec70f9aad5e3b9b22653427dbf134e82ee1755192325bf138ecbf1787226566160509358a85226ad398f925e316172524a1cd3b4e45d89f649879ad8e5f1320a4fe5f194e97f21757216b710f94a1682b1deb73)
(k 0x49c85c943e61e3e61689bd46390b20ae442d6f6312594a361be15d8b27858c7dae27392323f6265c9272d7139c87743c39a7313b1cbc5c877568f5d7931b59131197cb0490bbc568915d8a9122ad3f87c9cd0f571f8b52b47cb6c20b7d461ac469cc5a8f5459dcb180b1936345946284ad15ac539a1d8e1cc39aec6fa8e5e1e44e489d8cc23d5928b12527241142fd8796518b39858719e431d3ac5899cd6e28489ab4759136f91356a04aa9558290b9292513e27ce61162dce7abb1cbe261fb2f8ca749093b8da3289bd418b0b929018d90512562c2e42b92766382ee7bbb1925d9944f8c96f8735dd6e9a44c9cadc2758ac755d2f908b7192ad16221d42c77e93b2163bd8b8f18b59227350d6bb57c74675f)))))
(b 187
(b 161
(k 0x272bb3575b1a78b17655492e3c58dfd6651e6c3785b1a7b711f675b8b911f8f0c96284daec89a3e721928d4e96d661bd47730c62dd7635d2f25e6126a77be43fae401eae26af9252efb39552ab8f0f947d9fae11f4fcd8852ed9bbf94d8a4d4629358dbac47b5c598a56bc945b92fb592e46e6b133f5a6ab)
(k 0xd71a72529618c81a38bb2aec555bbc9789cdec9cbf56e2dc578df5b9da2bdfa4967b5fbf92f18b251ea4d58af91bee309ac6e724e53d8eadf762dc16d6f9b1a64be363e63af7c5897336476be4e5eeb70c95b9f2b30b769a8eb64bc62abc6b86fce51e37d72b719218b2560864cbd6e7cacc2dda6a3b992516ebb07ec956e7cb4c929595b9251bf1b7c8df7191d1732597b15570f056c758a519835b823d5e5c64b1d28eb7cd93512eaf0b64b6ceb70a3929937c9939792d47434e8f395beec6092f18af95993913526b1b9cedd6f5baf92f25ebb26a409394bd1eb71f26b89f2dda64bc34eaa5b25e816287a9d716e5b47cbd92b328e51da666a8ee64bc3051ebb07530856cd5f25cc5ce6a6136e8525d6ed31f21befe333252368ebe51e46cfd5b8531bf6b23abb97b155713))
(b 91
(b 114
(k 0xb8bb4658cb899136f88f216ed77d54465de89d1c928db296164145dac5de12ecb568db6f8adc2def1d)
(k 0x11312d78c7477226af1ea2b5622ac55ab46db7d8242c8590b7ad244e9729f10d5c9398d93789b7c8988988955cbe8e44dea8ebf56ed32e607e7f1131f97c3c9ceb637c89aec89ba6a1dac828b55d9fb5b24a869018da323cc92ce61773238c10eb5b292911422856afd2e65fd4247aecde2dc50a0469c74f521a476b623c39d6f762311d7ce0d2e4947cc149c9214e55b0ba5829adc4b87f1d8df2363f643831bf4b23a247189f04b6990d7c84d8991ce611c86b076b20b4b3fab4495f21bf6b24afd69a3c5b8ad3f8bb37a8556cb10f7a9130df0d3f48686f8c8fd8ebb54a12c7edaca79ea63e7246e8e23c5a9a4ada3456a06be4720a2d6174b0f5548f55689c99d6a971fa34d6a47582475766f658898cc9b8916588133973479017b98c8e91d227474e8910cd0247a1c7e90f44dea44e3a5c9bd62c7))
(b 99
(b 95
(k 0xef5fc8702eeba323e62743042c15de4945ab8e1610aed163057ca3c225da7eadc858a7a5c3feab592b30112216c61ac94f2335942c2caa90b1deebb28a7c86b305cd95910a49cfe23c75a5c566e27fdd88cb897185d9ed70d0ea05b779841585b2964b0ba151e1cc16d12854fcbca190b47885e6e1a27e5e5b9190fd5ba1a610d242c90c048ccd61a4be3675428415d62367542b1582d713e594f9608870a56b9f2850fe1fc8c886863f54aad0b5a1b04858b50d21a6d7135692510ac125f0d6b9fa8f6291314af721ac52022539b86ab492831dec89ede5e86bf56ed3)
(b 110
(b 172
(k 0x5fc63d12f91fa2de724dc82a5dde53df23de5fbb50c33897bf9470cb371de57df223ca62bd8f4f1f31bdd8f913e31d2f050e3dc60a6561e879b0ce25f65478f94f9051f3875145bc6d2e25cc799c7c9deb71fb439b9252332f3e5ef8b1de2dc63d35433beda46d1342df257e0b5b)
(k 0xafc956b1199794d1df292330bcd8f712f8c88e977321a4650520b29cd905a5d0c46e4aa68918594b29b218291b1fa42d4b191fb1397e2c8290d9492f8d91b89d6c18e4a2ee5e41497c4e8620319778a692c638a6c16425ce964a65f19316465df1b2e64965f0f2e660cb62ed2e34cb996e5f1347d1c928a5858d789925252fd46c6bc3c9ac4c49f3644c4a9cc85adc2c9644c9a99b948b51a6d70fc3eda44c86c2c898a5859cdf24a43f65218e42972175f1df4b82ce4808b74dc0af6b9aa5e1a2d63249476b1c5abe44788b9b92f0d858ed20b212529b8b2c8425ca52f0d042a46e20c6854bc65deb9))
(k 0x27c8ebc46d88f588bb2429f0ebb9ac486adc9ebdd82d721a1825b25a62436867890d3c54a14e18b8996d3f2f6d90f11e9292f60c4c4293b0d5890d21a2362644e42692961db731fa3321e5b236f797a148e93586bac488697186da761a2e64b0b5bb246084755ac12e5624bca38852d84e98d2e1d48e9e44e8b175a5eca9f27a2761a4f6325cc979e447a5e2644e3aad1ae4660249616f725e4e8a544e8e44dea8ebf56ed310b1ee8f5a8872162348cbdd1e4350eed528f729623d165715a0ac2ba2c8e875892f253370e61f11e5b1de970f511eb1648f15ccb4458e64bab4859e250886b4d2efd1197e8b17592f12f0f1fb0b64bdd6ec7)))
(b 195
(k 0x1562b68f65bbc7692d13992ab59615b2163863eab731fb21273255b9511724956ecb142c555c2c9794d1992f1fa4b478a72b2b725f2d5ec3f56e314abadc0a8fb9901037bb1fb73a38b720b2d5c856c2c7eb1c698e334dfab77a8f51f2cb29e3bf0e42dc6c5305571916e7f850b146fb1e031b)
(k 0xc90dec11b6315de315f213f0f12789dccf7978c518a67062e1d1e6f86aec5fd3e3e42b5f35f2e6bb238c118ab9136bb379572268f2ab0d18aa927a4861ab94bb2c6f92f868f721aa5768bb1132ba747e913569773921e43616b921621d5a5dc758a2348995f4791c44d4a5d9bc87939568ef5ca5d96c72724d64e3ac69b7c63d3462850c6dbef98ea524b43d63773192f79786bce6024e490a7c4bd924758aed2ca34f4e35c7cb4e3b3d85880c9c9ccd4c78c7a693d9cc74b297d3430f35f27b9cbe2646c9692db3a72b1e1c9ccdcb3dacb19632390b119392732963e6c9ccbe1ab7)))))),
(b 110
(b 136
(k 0x53d26ad15a47e5e12d8ea5112799fa13eb572814f21769434bbec46d6227d6ae5a3a0490a5a4e64a494a5938ad42ca4cb460c95ca4b521495fa9d30618f6d72925162e505691f50cd4c2fd2924966b2752c1c224499be5e0a797b0496183554946092553dfcd92a2c72ba1f64a49464bb78b433b8530ada7b1c92850d3caf43b689f14a2253ebb1125088763926b11262c5820c99da7e9ead1433eaa27fa9eaf1d0fe4296a1cc90b955a112b108964b0439815ab4a1978a8cbe1ae54f8ad08e9cd5b5715b0d4b84fa257624c529766f073096e556a5c588b15086552a1d8f2b12e3f464c7526224476f258a4c3352e6bb18a2c7453ceca4849ceed6a511212d4e4752f4f0b529f1d49b95fe5741f5db1d0c257652a55089da4c10e85498b553bb41be1a45b942c68e4ac63d1c86d3c8ed0ef294a5e5ab9)
(k 0x274474fb23ae5698d32875128e8179ab4548d3172ed172d92724961ee35a8fb23aa51574f94f4b9392572f52996f32724e60a7db8d5b0b1762161a4ac58c74244e64a63aa525287ad58e47432e530d0ee2e449cac5ca1d4a53d2ec7365e64a41ce532f1430d0de2b52ec76992f26aad71bf4948b96c92d608fd79889c1c50a5c53d424b49760ab4b571b245394f5c9392a32b484ff10f1775195845ef2935ca161a45c45e5b2124a4754a1632d07796a4dca32496a4d972f24aff568730894eb2456976a5a144ad92ff6089689d87a4c528e595895a963a2d5726f073568855293a275729713a20452e0a9d5890f5c9475aa1d8ef1))
(b 113
(k 0x40c69ac42853a495a6b513a64849897ac62e2cea181b25ce22c8bafcb52e50f6ba647e8fd146b13e881bf4a550893226b13cd9232448c5daead15a2d4e713ad38189f1da26458a6cf323aed979dc1f9034c9e6a1648aac3c5d89d4f89d4dcbde2c113a1d4a7a85922a482a747e9420ee754e9132274383b246b9497e84ec1e6a648912560fe0acdb637eab2e712f2fa75261fc4f8fd42a55f8d313aa524a22d424a852cd4294fa1a5372f4ebf44d8a514a971fa8b69b5d623f44996d251220913fa4d9307049d1e268112228592534910eaa126ab17ea755ae3)
(b 98
(b 83
(k 0x24ac920ad319281a149d833a6eae2833da194f17c92a6ce597bbc768a56987719d92c726a2d5da295a6788a6a6ae31cb176b87fbc486a1496b1d920d76490369ab42eddac78e9943f4e569848b8c428d77295dde2644b4eeed1364748ea84aeef64c1c43451c956a0faed0ad429258eb95de38c8ebbdae810ad7e84be4a5f12f87cb441a9458e4b037192f40dda222fd08592b95de294719c47fab4996b9e21aead31d929d14a215da7889110f33b1c7fa6478ab5921e2c91e2996b892d3c0f64a494bf632521cb2f19d3f85f33cee4a51c9a9fc9dd0422b263aff07d8e8bb1166752a8464843a1419b25da21a5f4b842cf420de49ed9dcb2d77ae44d871c940be83226a171a94957e93b02fcbcfb2503ec95fb03568b912581a6481836cbd4a4b417e5e7d92ab5923fc64ab44d92f88b8daee7)
(b 179
(k 0x494ed0ff52b04928c77684bab441b1da62947285f52a7c568ad1f54aa31e69771bf45698229441afc9771b5c4b85b518a39d85d5c6a5146b92f8b5d0cc718e6f93840a7dcaef07fa952e14a5f4fb24788770b6ef08515a8e7a434a39089d052a7582f10571889dbabbc4e91f0caa531b258e87)
(b 191
(k 0x5b1ae30642699f464cb4a10ee3664235e5e508a525da61dac96395c6b92d779fa594ef226d73f68e3b497a5a50bbc458d93eb5e3a8115a3f5de34dae494a089b9694f5095d930718e0ee871fad30ee1929f2d937632c8590b2c93be5a20ad709b6b8c934cbc60c8485146d33e92522f0324ea54148f89ecd64afd719429d24a28e5a29c266826997856bec4296360b26422b422d4afd13626d5ac95089720ad70ad45a95a6e706f518853c44bb248b877046857692eef968fd1021168523a637692710f1d52bbd42b9)
(b 59
(k 0x43c6bc7c6cc4c63a94609ae46d2d77a04276e3779ae21c5292f4d5fae31ded321ed74ece44be8a2f73d4c497c7c7dd9e8e1fafb10f938878fdeeae57d570a3afaaf7f1b3679d885102ef1faa310ec7a78c1c8c25efe1ddb220a87638ef1df8351d1c98987262e5c1d5c97887638d351d3c1f5a640d0a59dde3fdb21decd51cef7640cbfbbc648c960cbcd91163c50ec7c5c749887eb8e0634dae3fc52bf4b6b95de0a152bbd930721a18e9576992325e223a97265ae296a312a4f49dc754aa12761bece494a7c750217d4aff10a40881b38ed8fcb5deb923e28ca1528ed12f92a744bd3e4350a51a95fa3fdae284818ff89a6442b0592e7)
(b 215
(k 0xad14aef252fd1c6365ae2948db95de7ed1c93805b1841b058e55c8796372cbd3e31c23efd7195c3b9bd3647c9f10f608673951a747da262b49ab8dfa25e7734dae10f2700552b95de14a1dc76ef44d93071f64bd4a17cad3b492a95fa24f2f6b8876480d9aefd1fec989b9c76a1e3247e9bdfe21d4231c5295c969bd16294779bd46b9)
(k 0x14ae32747f94f36f5797c746086752b9c3e83ea0c838d71af392831d408834e97205db887cec7390730cbefe6f24241c91c758e8723a2868235e723fea631e9e41e9612e5314a8326e7614c2fa0c8e9ce9b21e8ea2e5e570efbb91d17226ec725978fd1638ebbc3663ad71af1b1579e8b97f8abac73b9785791c950258c63d1c55c3bcbd3621c48dde9b1b2974095c6c89b918a725a9b979bece36471c0c31ddac90ee13677978c97fb5e620a38ecec72cbc2f864ab536571ae485ce87898a32ce2fe6fbd8c108757b1a6c5194763a1e3e12ed313e6717634d176b1033e8a1b39117fd5c4db643bd361fe1a6825c8d73ba6c5ca2cde39415d92324ef1d1037db9d3f2f17f7f82d4de9b2b8ef3249d43b1f1633))))))
(b 134
(b 83
(k 0x29496b247788ea959a3bdae2944d92b39b1d92bf12a6b8ef12d4db1d92bb24a32471a450fc68e31caef9e8ef216e394892c3c639963a4f43f50ec7139438b1cadcaef4090f1de5d264a38a182a8d3ab512d7e896b247eca61a3f492b242449cca5fa495922324a4961625f2564c3c85a858e1471d19a564964884b8f4d76327627759b28acef67a27661bc9bd50cac94310b55decee532d045a967a4ea85deb9)
(k 0x334274fac127a1b52a5fc2b8fb6327aa177877c85e2b920a1b3635cb5c12d722ec879748794e4bae943a6887ae5e2c914228e1e47e562fd0f4e96318f0f1faa140ad4246ef5f9462d49491d77ae48e91d64b050a30441c39c74876089ec7572ef508b513a293635cbbe16474215722532d5abf45a8635cbbc40d9b0b0964b52ec91de3bcea20450c756a43d728763a9443d9a47d923ed4235c649749914ae328d7e50c285df3920626db31d10b7190b87a756a1644ec0c8ebbc4a8a725b4b42a42c911d528a5aaa85829f))
(k 0xad2568eb34568ad398cd8e8914eb241188ed5cb25561e0f35689d649665e47425f1daa955409649cc3d0a2049125e9b226c97fb046698d4493aa88b913ec112b6489d1032b608cd5ccbd0a26456b5ccd10d97ae52635c64ab424a615cbbc5d83acac964ac8e9d49d4fb05fe49454b245464a1ce3625c8786b045c92d959798e92b1931da8b358ea5)))))⟩⟩⟩⟩,
⟨⟨⟨(b 118
(b 195
(k 0x48c9cc6c8d91b8bcf4236c16bc644f8a59cc2cb6bd423d3e45e9248db69ea0e5b5458db7c1ce522ab2949a86465c635c948df97bd46fb762efd)
(b 65
(k 0x46d1d0c947c4c868af88c5bd1e2d5430d1ea48e672f4f8a1226c910af548d242179947913648c112ba6cbc9589d44ce5aec516395963978b1cbcb5984b1aa4b19cebe1cc9cb766e1cc5394cb39ac47d8e46df0bdd7d6f959332a2546deb1a672b8680173b935cc9d22616b29c991399bd5630533d97339ac72b41e5efd2f61cc3f5ea892de8f2e59225644e5f7323b376b846cdc958dd9b91391dbc91d8dbf17)
(b 78
(k 0x2d51397bf4bcae6c52263267635cc96294d042a3eaa2d6572f7e8632af330e642ebe18d9fabcac4acea3f6ba22d6a4d4b1bf54a4e49dccc506736389cbee6472362d632272a5859178e8528bddd61a2ce5e2162f2b475fa3234d7a89ccbd1d15b1789cdc8d90d6288dce62610b2b226e37e88dc75138ba5c52889cbd3e256a55691b8b919227634758b23)
(b 221
(k 0x12f15afb0e733272ac92b2734342913648210ea5b5bf1709a4f4439d2733b27a325c7330f611f1759d0ee65b056b5eae9d889d2495bf5c646c42bf447736d7162f544e2e97)
(k 0x2333666c8f118df318a76ed5d4326a6a47e94a2b58a7312263ab94533f3914b570d614b2b39d8c50ace5e4727237d724ac85ce67e41dc60e608e2f7b22e6b7a92b22ef559cdc7e8b1cac95cce1a2aec59ca5c399ab7d895d1495cfcd69995b2727bb190b14a2158ad7272ad226f559c8c5a88d2469f1f69325dae1ac4588b468c142b5c7ead54e2a43f58a8509795b25663f455dfaf51ba4cce658e46df5088b9d46bb7d72126f530a3149a475f673568b109146a147e8854688d608750be8f588fd549175cb5c3284899566194589d4868c591a151e47572c91236294e5c88d23afd10af550b7c7e88b53820a047ea149f47ad4868852164d5fa6510a7395913226db9c83cac5ea5c9138eab44399)))))
(b 112
(b 160
(k 0x5ccac4adda7125a09d9592d83bb692910b395ca4113630b6b395b6c388ed948b987894d55072c683bb44ae8af5488b3227631672b14d3e89b96c1db72f25a12ac52bafd26a5e52b2d37e564a5ea4ac89b6c96ca60ee3)
(b 174
(k 0x8516aad2c6c51de2b4914289fd5497d8d264727e4b656436c63c4a4c4d2d0427b46c959ea91cc907b296c99963a494358d8a4ccb926e5a4ae766f06947a564ac8241c99cae1a1ea918ba5c4b69a2e69224496b068629a4acb763868b2bd496d8e5e2df1d227638bc8ca48ef13af117797cb6aa4b497bc4b146dea4be0f4b)
(k 0x12d25a9b058ae65a41e36ef2365551e2c4aec6deb171ae4ecabcaf364fc10ddf2b50ebe0d6f54752b9b92d58c1224b96c1c9688faa929839292db2d7abbc4f95547848bc49496d96c6deb17a5a4c488d71221fa23479bcb526a8ca56fa2521bd224abf5be1bcaaa747ebd44a5c7072e65a5544cbd6263b51b0b69122636eaa9d06fbf9557697f8dae45c95960860a7dda14e5b488630f75758bd437e363eca5d8e5a5f52dabc1c5387320e5b118a526f5735847976c616d672b4289f2c617e0e55e56174ed4796c4792d83ac64717b4f92dab8dbaa89f0732ed5dea2ae9195cdc8d88f1af7faa91b28b2d8389f16b39bf5eab1d2d272f)))
(b 113
(k 0x274378569cd8aef1c6f52d43d85d47b7c18d8a1574eb1462ab4b7212722b5c6245722b5be2443a89d489cc164de8b6296a2b40eaef39b1456b6c12b3956b8d2f0b1231be5b9987eb6d2e45c910b69d0c6974d89712bb18ad7ab8c8bb0426cde91b7cf6a10a608f63a18e308c56e6e7e4bcc789d2398458e8658c66a91722b4a697af92d13ae313adb21623c5ccb5de3b5e2c5047bbe72b5142479361531b9cb7e9693)
(b 107
(k 0x27439934226264a8812969d50bf432850d2d0d4ebc4508634092f4ead455c4ec2ce64bc85cacb622c358cc3bd4216d67590d62b483accb6850d622c8ea906b4e9cebe19ca14fc95873ab92b9f9ac4492f59e4c5093985cce6e10e1950aef0b62f13a2e5de6b9196d0cb072729d0ce24d16b913a2755a788f1599ce96c525e42c4ecbcb62e4569cc96a16be2d70b36f939b8731ac17285858ad57d8e464e41185f499634389d45a544e50aa708b42862bbd3949ae696df10a52d3a13b2f788ed5c91713a137359cd0af1628335a98214e1f4662da15bedd)
(b 110
(b 195
(k 0x9791743dcc5c8b917896d0c17d6f3627496ae6c641c37e734310b5b12f9cdcd1e8b21642c8ba15ae1d45c95b47a15de2e5e2b310a5565e6ec661df552373323735143294dc4e89d969e32f0d73291b6fce6e61d48da142e65a2155b0b10ad72ae1bd1edf13af1ad9cc3991b2d8ef08f634e8df0371710a1ce5aef5c8df236ef838ef2da8517210aef568b94ecb47ea5447ad4142fd8db7e7293)
(b 181
(k 0x18c5492d3c5424cd3a73166b196385a2c3988110a739c9551599992bb18851e37c736e8b1cd53a5b27211637ec68f35933319391fb3311f63399bc4584c4c68f2388b3789d0eaef126b5ac86b0be92d1e470424644981f3237c4789f03e6565be96c2593327cc601425a3d166f42913226d715979bc4e628439ab48c8b335873038851bf7db29639891c42916399bd535f2b21bd6b28b17bd97b15a733332b376ae24c058fb2d66bcc88b3783fb737727371be3163166b22e65d325a739c97b838df95973173869ac95acec723)
(k 0x2e446ef23d230dd26ab9869177e842a3c999cc9ba4c25e3ab3778430e66f48dbea11021f5ae1e32d5c89748d1e55c5c8d759e6c38d6a6b92b28731225df5f25a3bdf64772635c969b3c9bbd67374989d13a4b496a74ca404b336a236366b1231b933379cd0a1a42ce668d3abbc3e91d7793af150d649c898a5ce32b739af89c98caa96328add86a73739992d27f1d025b765b0d1be5ce5b3938e6e664a2d8caccb4cd9292d7492af5999848a5e9aef05987b4e25dae534dee31faa6a5a2452a5a87320e856fce65627f2b20e53656ef25616c2dacec70d0c25c9be2cc59d8e573991c2ca19afb383c6c799ab95b256ef2cb9b9f94337844e72d72c6f12aa4c63a8397255656efaf8a1943c7e4ccfa576f1736706b39ab695d8ca188995cfe4721)))
(k 0x4764652e2ed713a3b5ba52ca596c41c826dd948e8eb3b2b22e4e0c75e212b3d6d85ccf637176b8dd11b6b93b64c3dd8cdf3d0e74b6fa145a88f18c30a6c16d369f6babc9a93d469eaa1)))))),
(b 107
(b 185
(k 0x1b662c2c948c5859cc928ad9489ca4aeb85ae43245abbc778b386b1616f5153568f3a0913808d9047cd8adb592d52c348092d25aad51c9616e71d6217652172d25b611e266e27576c887d5c85d7c2b6ae3658b8f217539c8bb10bafeacab8b77f95a8f8c762e6e4a315df1d)
(k 0x9d8ff75c943b90b13587ad5d6415826490b77bd45a8f575a368982b74e2df1f2785ce45186b398449ac449cd5e39c9b23a2b56e73272474ca225ea5c88973a8cbe18e4edb2af22c779135686517ae73aa8cee1b32d28cfd0d94cb14fe1df05226859cc628ef6c87b0c56c9fc44a2c3ba8cca2f412abb10ead78b0492b24e71d0fe42dd6142d9648ad0eebb60864a1c6ca2c6c9fd8af50c7788bb8d8c58c894c9616b923e47cfe3f43bab61616ea1142f989b9c8f5f20224e39cb3c9ed7352ff5318a136ef9296793cee1a3f6324946c894bae4a18b259cae43154af507d17b2d92b9e174b))
(b 187
(b 161
(k 0x1de2307a98f76557075715511887e464b7f17a2cdae4948dd55de46deb6713d7987aa45018d8c9949bb155799bb928eb94d5c96875ca7774f1a62cdd69683bbae537f55e6c8d8a314e6f14294aaf761cc2dda62e4fe3e51eb315a5ea8c4798326c47aece617c7a9cc7a97a8f519bc3992d08fc93795908e284de11d6fbb1191bc1aaf1e3ac3ae52a3326968a8bae52abbf8968ec470ea5daac9c8ef2ec9692d33a6cde3bc7abac94cb5567306cae4e64785bbac8f37e7f55acecf7336e4b464bd6ce4b6ae0c6f34b4698bd51bd4aa8c93acd3272bdbf8c9a7ace4a4d4599357ad9e4f4b)
(k 0x3c4969613935755bbc578fd176eb5b8b71573d0c95bb4c4cbae4a3ac9e9579b0c9192eb39dcdb234c8ebac6293d608c155bc5f30f1d65cc5ac95f22adb22fef5046a327a4fd462cc60a8f36ab12228c51af64a4b69e3be7a5feb75f908d9147b71de5d807598a35cf1e472725cc4f4e77f6caae3f052ae2f4568b0abce62bd671d6c8b1928a10e6596374755ca7cfdf2244758d34791d7a89173d848d8b37587eade43390b3588b190c943655e318eb5196646c7aac5763564f6ff1d9abe6be2cc58c953911ef9b98c11f28f14717bd74d5f2a32ae80ae6b712e17aeb1a6c13989159b655713))
(b 195
(k 0x67147470e57cca475947585de4b64b011822e56a2adde3d43d653257ec649392724f25125758ef93e151a4c472abc92c9e7a3bca3893a8dcf25147c5a43397e893be4b28b95971e3f45eb9ebf25a7c2c458485fb0b398f3242fdc189ba98ad2ca2b4c51eafd9ae0e9e3f4aba849abd456856d9f563d6af6b54e4f0d)
(b 99
(b 145
(k 0x32494c946bc0457a4a5347ab4cc9639f30f18a1fac50f593dadde18ec59c8b5b5c3db4e4a2bdf30b)
(b 95
(k 0x94c34a1a1a2de8ee50e65b82ba190b6ce0c25d8a5b88f2ceb77289712e3151e131374b91b5b9cf078b1521e49635cae44c878f36395d2e0dc82d0cfe1b24161bbb20a871feb71e6c72186291b3f5a6870f253e0a970ef489965303ab065a56b6425da6b196f2df2982c34b191f8e85ec2dfab73985312562a3c3f9bb4bc3408da6c1addcb9b1ca31e0a21a7310f055691930f051f2692c447c358a58d8324e61e0ac77e882b1e3f6b)
(b 85
(k 0x31c85b24216b7698b12265f15c211b22363a7917a3d4e6ef10b6d86dc4e3a8fb2ab4828f90ef3e4af6146cce20b9b1031d336f511a3beb27363882bbe1a306f956c949833e63b9b15f6b47b1473905b091da6a8686880c4c929f30f2865188129f1d15d8f051eb0dcd90badcb4dd9195696b10262c51e6e3b05779835b9d73378b5ae1a3bc732aa8f129cdbd482c758efd2265ee0a4747791d0c58edfc4705338635190b2fe75caeaf47872905c588e1abb)
(k 0x4047aca44a61b0b56cb390d939018c90d8d8d385e2c2c70b86a7e1ccbc9470b2b23d653bba7e6ca78a1c67178321a728c51475514e43616f51f2898b718ba727b6785ce64f6b06b14658d767b5791f0862e4ad51e6c61e3f6b2f90515ebdcb482b14fe58c898bb8e91db1875a7e6d1e50c64ab439b146090b629135db94cd8c5b591d5d92547c47b149eaee176325a2ec639cc9ca8d9628c518e6c7438593fc148f5f23607c819c8a3c9572738e72347ca7292dcc6cd3c9c92573cf4ac867c78c5b5c36162ec8d8c986b9463d3e5250ca6a872d0e6c53371f1b20e6d957aee3b37))))
(b 91
(b 227
(k 0x11946c90ac4474e641458bac58bd41de0abd4b85325c5ea3d57572e64951a4043feaf1d8d937868cd216ef23614d62eb7287751cb99cc3baae4e5cc11a5c3baae0abb097162f5759351d7211eb258690d0f9b9c9cb983975c961634c93cd62636c8f20b3f3d63219b1330244eae0df8146d8460e2654425d1fc3b2d3c378db2ae26b18eab48e91d21eeb6389abd4e720aeb86885d1d1d7790542cef10ba391b8eb4c8e90f758a8cfc5ee1e16e792bf48c94f36c50bbe16f7)
(b 203
(k 0x11b376e726e7e8d9abc7487bdc75856c75f277b94879131ea3dc7b8ef4f0bb591310b239efa739c9c8f8bb47477c7ebe4a47ac843d6422ee3a733794327eef0abbbe3bbb1dd2f05)
(k 0x2bcd5ac429aac7aae4728a703eb13785f4b887558c7be46dc6457e9e36f1f1d217133a8e50d7c752f0533cb48294fc7a4e49e1625ab93d632898afc1433d963aad29e42e7214f37ca61a435defd0eb7c846e3af93bdca3f4eb1df0b0978ebe60abb1b2156d926f8e50e4e42caf8ce0b1f21e172cd85bdc2b66e216ab8f90f7b91f23f0f1fb1923f13e392543c43df3190bb92c4c5d8ad5cc35ca50cc790dabeec3b8bb17afd24b1febaac55a324a53587951898b908e6f24aab858a1a3dccd5892d5e1e47deb3723287bde4e25c37d243d64a27b258593f3d6322ac9ea1b5790ab47390d12b255e8f55c98efd1ea3f42f4b2f55cc8e1df5755c7e0b6b)))
(k 0xd9272b718a15b4f4396b5b87763d6b5d92903f5bc9ee631c5bb96be470c7259ca3e50f23b132731bc788990f9bc9ed66f2022c79b8e9018d8c1122b787831e9f8f85a5c7c8ef18e4756f3985bdc6c8bb1b29b3782f63a671dd2f05))))))⟩,
⟨(b 104
(b 91
(k 0x252df1e6752e6415827694a38c779352e8714a296960e6a55f9571e67323b4f2a3271c7054ba4c26ae3af8e3398e31fa4d2c6ee0eb1d2c69e54452dae4e6f1e617eee2fc37a5e4e3ae0acb)
(k 0x414bb9ec91864d7cb6872ae5471650c26d7e0a17c9c92eee9717e16f1648c5f9ec25a5e0a0c92729daf96c5ca5d0e330b58ac57d925b19323438910ca255c6f30962256ec906ab94b94c528a553cf62254f3783aa8429542c90a13aa44998a1448c96094a9d43852b249d24a2449a448a54ee2c64c9d6e32467d6f231be6f5d899b7d9f1bf271be23552545227b5f877a44828b9bc91d7e8914cb7c9491d3a93a3be2ecd49464892b26821bdde3ce220bea135e1d26b2d7eb8d2e732ae5ae8e51c3369f832425460a216a193dacabc47863ac25e22870be504e78b08e504bdd452f050560aed6474e74faf9111221c6df2294f669cd7e0ac828c9244a3bbd2fe99ce9693))
(b 113
(k 0x244879a62472576ad45e67228492c3da6a52a25365a2d51e39424d1e2ed72b5768b12a2ad11eb50934b90541a95a624425dca9d26a28d521452ea571bf44e8b56689d2f92512624ef341b140be47519250935124e9d41b054a49414a63478534bb14919761bd46c172829a5c19cc68f5cbc4718fd878932d6838285ae0a2ee4e83296930be42e4ea35284722e6f22f4b272519571274f51f86a5a5c5356a2dcf688c8dcadf24e1660a16c1bdcab726a50e0aa3b99050c246e0aa3a5852dbc31d3e46eb)
(b 101
(b 177
(k 0x41dcc3d93318cde5f90b23aed1db474be0c38e163f49cc2e1e3f439e7c4e4e683b98778ef03807ab8efcf9cd7f6b1da287322af0b0e67b5f887c748b95b1e7578e9cd2e04c32e65079b)
(b 127
(k 0x5e43251e264e623c929cefe5b1261be732f8a118a5f042264e60c95a87cc68f2d8a510e2158a0e72f0ca85699c6fd09d6283b47926ef10a23cb6c909939baf3213a7b21e7344d7c6292922f6f24b5f22f2f1be485de75d1ce649d2c628ebdbe5a16d4238caf8668d284f657cb9d1c5adbd1e333731d6a5d7c4a51e235c634eef50dbc4c5be3bfa72f36f77d1ce72324a29442bf4c9222efcc91d0a6ef448ebc450b47525bf89ec2c42ce7af2f611d2629d7c6f8fd1e71d39e6c778c90b6efbf9d344c46ae5b52323ac90f648c8ed3521398e329bbe8e9710f69ee65e61a6dc5288f7e84096dde230f65ed2e53135db9222950a1122b4398c7184cb15d6135a6b14a6bf5be73af80fc8d171d6545a72511e44542ef2b2565de7eb8ede6f)
(k 0x1991e6e5d7c6652e27496b26bf1106faf90643c77a23574bdac535927fc8c9295a3cdde2e4b593dafc3dbe49443a5ce314a92cb45f9574bc3d9234dd67312e1deed8886f20caba5ed657cdfdbe462ff0f2f64444bdadbefd0665fd2e49b2487bacbe43c9a93a2848ea744e91fa890f92a95a6fd14a1d4428b79bd4ad37e9338ebbc768f37788d25dfa928a5878ed2ae978eb24bf85f84537bf4a0cc54a135bfce61edf24a1124954ad3a8820d4ad387bace78b14276d1e43c1ddcc99d2cb61ec648b6739183b11e0eac937ce643ca75f4b8eb2964c4ffb5cbc3ada6038e34485ba5d7c768eb9287b1fb6b4973f6f14a87d1d06af)))
(b 98
(k 0x23c54bb407b14a9552146a59ab8c5282966a8f728a5578a582b4c8e8a52f8fd3350e23a5b0f683578bf24a527523124b418286f25a832fe4e18a37a1c204b6624de0919bd8a6311a3c92a8c37828cbb37a3ebe9372bbc878a32be3a798af2a2a524c328de12591e643188d1e23d26c572bc41ed1e21f295782fab4bc86fdd922277023acb437c3c53d6f9184c646631183aa95465ad268f72bac918593b87715f5f5d9230a59191f2d9ca634782b23e33099bc45325b11a196d0e23c72d2d26c9)
(b 110
(b 83
(k 0x20a2b306ab872d5ed63ce8e33f6b5fc72d5c2e4774f29e2b4e63bdcb47e1a5c0983b33225c7613b5a2253c34cdfd339855139398975c9bc0f881238f313b7f4b8a8a3cde1b7284721e6f2b623a3c46c8ea94de7308f055dd7c09882aa4e623c9d0dea91572393c96a8e9772d2c52ad68894f29f5f2be43ce1c9ed63be9e3b39976bf)
(b 77
(k 0x16c909cdcaef0779bc72984e6a52221cca63ac268755087544b7c14c9250a74b611244672df3bc9d41abc4e899cb44bc3dbeb901d4e6977789d23a590c13a8cd4ecb44e91119a85caad0660ccb625c6121e9d225062945ac5691a749198987a24c616c4790f4ea0c528b5a651243d3a63d085b06fb5a466320e52b5)
(k 0xaf0ad0e2af2e52e532965cc224c34f5f9763f4a8bc42963a72b7ca3896c76b625b9993bbd2e731e612edf17e732ed4a75a0c5f8a796c732fd061139b1bf071115aa04b915a37cb25565a272df878a5719cd2e2bee52523f4a59355225d5e7318217d5e52e9e834792c7e8bb4189d14a851de8d21e295c67714a245023293a835789d0916f86152b04b584f2f82dd7e9e22451d6f15c8dcab5091b973253e96af4798c5ae1e0e6df5d852b7c26aa42a4e65f2de3f6be2ed323054a4b4bb15f7e9355209ac11faa90fd39a4711118ef29ab515f60cbc5adbcc6e50a515273afd3d1e23cd7ddc7290f5c94c528fd4a98221edf5c8cd569cd2e6f)))
(k 0x1250cdbaa3c5d5bea11930f2d61ccbe195921744959a8f23b2d1bf0f3ae3443dbe32542891394787b60a1e9d08709a6f24887dac5497d5529a46dde4be72a16f92f24b412db1d668bb12697097a1497d3ce6bf64d445c8b58584b11f550e71f6488ed4456b94969cafd10e1c51e23ea2246e571bbc9e92d72c2c318b54384b0229369a734b91d2fa476a2735fb254a1dea50ad72b348592572ae47e92d252b9928afd050eb514f4b9c35fb2526ed)))))),
(b 107
(b 123
(k 0x304608ccd930e6713a47cee8b18a1edbeb716a525e22972d0b7c9c3dbe43c60aa496ac496a95d6831d62d6df5288b1be8361c8fd8e1ebf)
(b 158
(k 0x48ca2aef370677ed6c6f93925b779be1c6f8ce37e3e3f46febd061971f5f931262df2b72d47e47631be43c37dfa32dd7af418df1fa37e1f830eb87e4e6e32cba9c67587b64c3d7f571350a562d35de42ced968fd1c7316f8b319c59b2dd74b)
(k 0x20c8c91fa88b3a2e4c90a3e4d65b870f63354a608a16592d72d5c608e5a8942325674b19231485b34abb25e62f4fd1833d4c5de1931318355196ad25afd7588991398b35be878c11820dd96eb19a4f61edf8fd8c2c9e62ab2d067c3c7c5ad97577582aacb2cd148bbf465cc452c3dbe42c7991f98bbc4b5da6fbf4306aa166a2294d63f56632e5a87bad022ae768bd152a571bf4608e53b8bf6596326ee5abbbc8f97a1dd8aeb39ce4498774d84bd18e5326b7238f10ce24c26d96331a8c1126e523cb422dcab3a587303e4b472ce76637f26671be773666e26ca5931b199ca2c7e466aca0a2445b2c272a56fc3d7eb9)))
(b 83
(k 0x3b48397b8c8cba296b9cbf4648fd5290732dbe78c3c8793943d4a45de632ccf5c8cf648f51bea52721bf1f2aab234c52b8c87b7ced48bf4908df878a5e55fab918796bcc6788b8fb24bf63139988f58788d347410bfd9b2c529e30f2beedc58ed1a6648cc968ed8fd2ca58b9324c3c3e3e6f21e43d9227452c3e3ebfb19cc6f89d64858d147abf47e84b64d8e822e464ac45c8bf64ade1e1cc4193c911e2a965a6c2f84b2aab92b64c7a73958c8e07c398fddbd6c98dfc2fac6bf9652b3493f76e6733e64c7a9cf5f57a584b03e34ce607c9f571a62d4acb4c3e78917588acce46fc1d8a679b81f16a5c8b9ac8b99a8b98b99d9e3d43b58ab91ea45d72b137935196f11de2a4aad2d1e2a53a37e0ec512d5488f3d56aed0fd9c8184cee37aac506e5)
(b 71
(k 0x25d7d5716e5ae7222e0e2ddba2a4963f45bb2459bace77726e1be1e43cbdafcb3b3c67d5f0632cfd16f0fc992d0f5bdbacc9bf49cc3eb69b26e265da2f6fd05f87b7cc95b9072be3d7a71f20d62af1ea60847b25da11ea96588f1497aeac8395b4d99347a0c6711f5758957326df2aec91be37eae1bad3c9cdd235bb948fa1a7e827626fd1ca3a71f87b7c8f8f52470748b2483b356e26c48d5256b9478bcc5fbac5491369bf59634c22cdd968609ea789de459b2ad8dc1bcd63eeb2ceab90f8fb24459134f5a6274a6bd592fd5891706fd068ac911f04b0fd7c64c8d1e1cd7eeb0b6378735f8b367bf57a20e87cb447bf5db63)
(b 203
(k 0x314acbcc9ccc46ceaf0f0cb7e939878fd2a37b1fb5739e2c7e8a548e821bf316095914b9a97954bf5962dc85c7c0e6c95b93965ece1e9b26a1bf664b4ff0e652d97b3419391fb4b2584b21eb760eaf770fd8f8b308f52a0c6e3990d086b119ebd4d876a3c9637c9cbf410dd6c11fb4143cde1bc569afac88b9aa0c1ceae06f57458be9cd06bf1afc0c8d9637cab93d96bcd0f5bd8c9c95708354b169608ec51db5f0e6675988f11e4cbb42cd7248d1ec524620c42b3d2333ac4ae3f45ccb49c8675c8a919c5a94b54a0d1ec51fa504215d7070c2f541ac4de12c0ecac9937e90c1febd2cac89d9a8e6832c7236588b2b2236ee9b81f34f639199c378b325a73a592c39d5d6ee5)
(b 227
(k 0xaf22e29506b104357b14bd086295061068b2f8b108f78a953623dca6f2c6769631be64a6e1e246ab90dcab70be58c2f0bf873782ba6d7e58e4610c7597d06cb1ea43dd6396262c5da246af3958a17d7a2c45ed0464c3c64bb4e537864bc455d36df21f410ad64bb49b89bb1b956e59c3f4af97d1e47d37870c5399b3e1d5c5b89d4185b8b67347860bc48fbac8b8a97eb7d3763658cc8d917c986fb94629172ab51d1e1c548f15786f5b8c1c39556591f11f1b8788f76e4ebe2bc41c3c90a3c6592154487d151e3b55f87b3841b9465a6cd995f72adeae5e445ec3411362ab5f478b741b2cb0c3c7ebb6c64b)
(k 0x18720f4b16e2f87317ddc43dfa47c659cd163ac4f61eb9162c923fab479b313af3196eb41d8c106b1d7e1e3f43b94bd5ac443d7ec52babc32f8e0bf5632d06e530e51420dfae5af86f06f2b2b7afbd507bb852abcb3a3cffc1864bac5b8c976abc599312ff554788f5bb96961975515299066b50de324e641a94106cb3251eb310f62abc648913891f87adec64b))))))⟩⟩,
⟨⟨(b 162
(k 0xf72727b2f13d92824c949ed56ae494d3b591723ab13d8f10af788459edacdd0bb928ff899319ecee5ec11622fcf616acf32c8b9356fb14c197b8c7593b959331773b15562cae6a49e2e2e42a434e4a855293583b1462b045c982bb97c3497882cccbbcbdba2c59e3b44758aff22637d1d23b2f62abc3f91362b4ceb9db647d94123b57958b2b4c4d6ca41e82834cc9a92545c52c2da65be832b24b1fb591d24e49dacdd24f2ba38ab9f44c6ae4c68f2714a295a6732bc5787591455d02436c73d39cacdd29a34e7a24a8b0471220c8e9ccb1a2c8afb15e4ace613d761ced6939792526ab550460860c967b1d1762ecb1cf7462942ee573db586f2264f63a7399cbc5c8a510b6b41883106734688d4bb4e76b7)
(b 153
(k 0x15325e8b0f197b3c4588ba1845e5e83a599b10d239584bde2b96792c43656554d95e8711de1715579c34a5b65724c46ae058255c97e2c91d8c930c153ac74b5b9cc9190d2dce6498b724b436e95721b7751c86c8e568723a31543246b70b741cbe961832f28e68e5eb795abc47462bbdd6256ef24a3cc60d5fae53a1875bbc5cb05212b3133031d17317979133f44884b94d1a182f39e9fabd0c621dbab124aed6c8aabbc77baca52cf2344d178691325e3bc7ec76d2810736992f4910e3cca609d2b398af41b056f3b)
(b 126
(k 0x4d4245272f25e70ca62def61435e94c3051ab79d90b1a6b7958a512b9a9be295cebd122c50835b8b74490358b04b598abc779258b8d31dacf216c51a6cb0e650cb6bd298d3226858499a8a396e46bd3d8af185818699e9dacf2065866a1cc58abe7a39e4abd24ac597860cbcb50ad3491b52b4d6efb0d38d9356588513b8d88540cf57af30d38d93b0e798a731f1a633dcf130af58c965e0eb3116f3d1f71317b1f49616fd)
(b 72
(b 207
(k 0xcf10b03099ac89358bbc488a94c8aca445dac5de1f6bd2fc39abc589dc6f60cbc588b11f7035d8fb658b15e857dbca184b914a1d55f621c2d9ddbabd609ec768c5a58c54193d2ab2f25f3b45c4ed7b2520a3048a306ab1f6e88509a5a52260af49d9052dac59ed91b23cd22588bb2f5ce3cc5ebad830d0939796a8e8b90c2a916a274b50c2a915273978938e93d77d65022ec4d5d6dd11a8694b9e8bf959cc5da0d82b7)
(k 0x45c5bcbc8b8fd97dac47e6a2f63a2f49654e9e4f4609ecacb660a3ce5edd1de304a39171831da1c84a62f42dd1c82c8db24d61a3641dd731d0d95ebcc6cbf65ecf0ef8fa6628f234ccf63bc60c748ec5e8650c8eccc99c8d6e26517282ef3044989340982b797bec8b8ef0dec1979552064962e1be5ec110762982ef2991b262c1868f341523495176c92327ac122e596471b5bd2c83903988a94c90762854bf48e9cc41d530312f7e93b90b648ebbc16efb548a94c91d77da5022ec779ecc794b919652f2279dadc79c36361330315e0eb6541d7ad97388ebec67a647595ed9117a39d62be3aef588cf17afb20a297611633b75895b147dac48d3b8099dc9096d0e4b84ed1abd25eb15794c3ad62d92de2bcdd2aafb5e9ec5e86e84c8ce773d25f2b7588e87344cac8e90639a355e0ea41cc2af7dadd8375))
(b 63
(k 0x34cb515ec516e315dea91e65a92b77a645a87eadd521faa5698bf4c8fd0af42bcc4cbeca562984a09072635d918d3898b78ea2e315311a616ea9b4bac8bbccfda488ecec77cae361f61cd2659676b73650d9c9c49d8bb1a685266063c47db15de276fd6c92b21c3988dbf5e64754a0ddd73b176fb26d6e8113b768af2f5b286b9c6288eaf6065cccf778c50915ec0c5d8776284989f7db140aef978ed1237dc0ccb1debf246bd3d8dd4ad4108f17107234ee1a3b441cec4768e1fe5e9db744d91d23a692630b5c88911d5ca457acf6c8bb1dea90d3b58fb9191d2d6933ed3b9c9842bed623b893475997873918fb9d9c449841dac6e2d9235d8a3a4c91b0e2744f2f39a056f63)
(k 0xaf40c3f9177d8910d31767ab45e8914c8418b13bbad8226517037bec7348ab41bc399ddd61cd5ec10bcbc5f848ac47d9cd5a122b112f379babd122cb818431e28310edd2622b57afb609ec30460c8dd648460cf5e70d15a1fa479d91d3b50617afd2f2eb6e88fc159ed91a61fad30bf548fd69d64e220c7d845bec6e6921c476b212b7ed65a6734085792b39a2582b7)))))),
(b 185
(k 0x2d4ac885ccacc75bd4566ca567063ad8933a85b5d8cc4a272d2d6a28f998c64b1c94399361bc648c77ea2c5e9faa3a7862bf443dbe3f47ee4496d96b2e51922a43e8c57ed6453b250e39464eed3f4fcd8910de10edf0de235bb96d729)
(b 195
(k 0x3ac7598b7ec2cc39356187ec871637f214069f8315622d876b18b8c91b75973a28c3c6c9087f6192c3d64264a7e9f2f1357e8d71ae670ab7e8c533bd6de3169e314aa98af5ab8b3186673074f18a5e583573377f968c52cc6fbd462cb461869b14962f4b2b16e7871b318b8b61ecab9d3cbc8698ab53b151e305ea3065b578cc145988fde9ea968f526bd15e4b3b56373b)
(b 95
(b 187
(k 0x3acb98eb2dca49a9554063666ccdcf64a3c496973a8bae537f1d6cc97f31f6d968cddfe365fc96bae4a89d5c4799b75a7a17a8517b9bac91bc1d3c70e5a1d773494b9cb66a4b4f117396bae5367155549832b373e38c1d84cdd3f6e0a65af6e770c52596b5c8df619fc62a3efe367d726cbfa3c3677feb9fecf2f)
(b 157
(k 0x31cacc6435b5594e1c1de525ceb36f07cecf0e496e6c1d5c51881c1d3d630bcd3652b191970c75b878fa794d2a237c63bf6923ae9f2905b75c96e634c98c84e58fd1faebc398fa88f996ca4c3987d9c96afbb2b23169e554aab147e8fd96d3c3b963478b518aeb7a869bf5663e65b6516b41908d51d6c5929592bb7f2b237c3bbaeab6f08f628f9c38c796d5c3f57a18bbb7587eeedbf4f94e6cab852af5fa53475ca45aa9b1930eb9c958a2f442ca5bf6b)
(k 0xf190d34eb242123212e498a265ae4aebb19834d831642eb61896c84309255db5c92b4dcb0b38e237732db6772967a7815c6cfd2423e632142df8db97766cc7e90fb3b948dd3c7e90f61887c64acc6dca13eeba7eef063f443e32c51f38710f8ca1c90b0ed7351594c4fde5b862b3872e4378df2d9162f546eba785b4d87f618b310afd1fa43c75bf6dec31fa5655237d76e50c716b21629596995987896e3dd6564c2549bb73d3f3671c7c9d6495823f47eb7da6e51d643dbec3b5ca49284f8a51b39b25b169e4d8df24a37f364b0f1152c53f8bd3153f4f1829b758a71bf6b22608ca7a792ccda7cb1aed86186969630b62643f732b24b629dcb995921f6b2b3732aaef92d8a8f30e5151e15c6b9dc3beef6ebb08510a8b05677629635da7dcb2f)))
(b 65
(k 0x46c8584dcb62c9691b72a034f141a298b1a6e542e321a70f40636146fd25a28c26eb94e3c5db176b1aa538bd17a9117afd519195dc149a85b39929226f94d8eb1aabd519763e4ac9a680c6c16dd729c783e6525196e9e29c949295b9cc609925ea6c2f66abbb3cecac8b53766ecddd9c7cd6e3634e32e525a28c9fdd8c73069fc7d3c92e2e6a306e52272d17725858bb6cc006ce3ad36396c70d37ea8e9f8f948215aabd17a911b62ab295ecb44a4b6c514d8caee0b87)
(b 55
(k 0x2ec53e538f24b05252407066cc53d3f364b1762ed322cc5db947ed3c98c15626dc7e92972d5d6e631fa44ec6a785eca60a7b23646c7eca71e5be0a53e5e4bc82872bae536f2265b6535712943d3f362534f2c72fbdb0c34d8a8c925cd8670a7a7d94a7b7ca2aee5f8b0b587851b0430502bb6d929097e2e4a811761d72d9a87b136bb97c4c96be5621ae5725253c2bcee26c90f63e652eb253053f57a12c58a1c19899258eebb1320f925a3caeb30d3479290c997cec7cc1496a7629871767ee3d2f26a3ae5f8b25f63166136bb1fb351098f25b354becae511e4a76e4b529c7ced6f73)
(k 0x1594d4db87f97d3cc18d518b83c3c1469cec72e5e42c2fcbcfd4592d496c64046984bc78c997a2e9e61c85e3c2949633cbdca35425f5c25d9ca7cbe76b324ab19673463676e59f1e4b9d8732d646f1fbb25a1cd1f2f72adc5057a3250531efd479635b905c192f0962dce68f16287728d51d64a5fab128643b1516c70bd9492d338c717a2f69ed37e87eaddbea3))))))⟩,
⟨(b 110
(k 0x77c748393f8ba3c46e0f2f075cc73f0d11645d0d0c32fb188f7d96f21ca292f47abcb38c9226eb8693997d8c2de72fb25dcc9c8e3b59390af47dac7dadc57cbee66316e5ac5cc3476a5e664b9869cf3e5bc25adc5c8b9968db9cc344f91e36cce2dd172fb196b1ea3ae730d82d6c54434c69de5df3fb1917b796f3061eeefb1cfc67c98414c68f1de871aed64fc871b653706272bd2dd8d6e23c34ede8728a54425e7ebf632df058684b0ae5cc96af16e0eb3995c6da7cb626b8125d8e5f2b10dc38b7b255d10d1de1c1661c588b98684b9582f3e47495ab413575a3e5657c4fcfd6f0af878eb04a2b8d5e3bcb9c1c6b8d3c285eb4ec2305db1d7d91d17aed11d4f92d259c634c96af5de4b61b7910e02cae45dae0b43)
(b 113
(k 0xef12fb2ab486a7c5867e476cf1716e4e49639cf647ccd8072b8e747e1c16f0f3fa1f1c7990d759492e6bd1e69b23a74e6274e3ec910d9091397b6c2455aeb3d8b72272f30f0dad8b7096cc74e20d6f5f4bd1f95d8c9f973b190b9c8b1d7dde2f48ec7c4ec4e2e4e49b06e7b5b8d322eef5c469c1d39a1bec508eb256bd286d3778a48ef96d7e1b05)
(b 118
(k 0x4341d90d648ef5ce7c2f9732b88b438c93dd8c47ae623c8b8ecc623b171931f3dbec3d8e38fc148b87b14a47686c95691760b6c6d9132871d182ad1056bb8c258b1c74f658d3ed98f8db1cefb0f61f697a1c762e3cdeebd16f26767258f31171d2366d8b92373917b2b7995d8e9cf3e1cf1314a89bcca4b6caec76c658cb9ab45e91b8e96389c5c9e8bd8e88b89c7df6b7)
(b 112
(b 101
(k 0x45c8d90d46e8af541c3a93fa691796cad1d0ff22ebd258bd11d25c5c7ac3447f3743cfa1c5165e46c5c858c351f457aa0e50c2f6879f8ea6c2f6862872f839438ebec5e88d033d305b86c2cb9cbc4485b4e9731baf4f6584a0c34d3cbeb64348fa2ebd4be5763)
(k 0x11326247457c1686ed07b6c91f15b4395898921a1cb427e5f13838c17389f287170f626e2e27e86d98eb6c4762e4bc7ac34505ea68c9623ee7178988692d77a7e624b4a2983172562bc963db8c8e8adbb6c6d98f91d13a3ecae4a417e3ac13a8ef23a5be0ac14fcb4ac8c1cfe3a6c85971c7c958c11b7798ec5e86bd12d838d98e84b60f051175ec748b8ed7aa5621c4862f8f2429f8e8e6863ac4ae1a4ae872d12da1c76623ac8ec5c4b5f72f2c6d98f91d13650e431723ad91d70d26226ec72f89ac476a562bc95d0c5ecbdc617af7778851c72d0a183ab61aa5))
(k 0x3ac4ea3a42df6b71054d9437d89f78879a156ec116e3ac98a3b65568af11d9f9c74312b98cbc4f49ec7583398f9ee27359272fb3462ce4670f3da1c762ebd16e25e2e0e67b23b1710b95b8c5e8bd4badd7e2d4a1b5c78bfc95ad60a68d1ae9fa18f1286d73dabc8391f9aa3241c27ec6e78992b4e44167e21f0f438eaf4a193950e5a50c4dcbe3eeb60b6c75863828eb4d8636d8fb5b8f10577883dcb5d6db1e2274ad1371f75ac43d436de39b4dadd825cc98ae48f87b1bbac3a92d23a46dd68f23e6b2586dd0d3e50cb2a7d1728a58e3b1f3dabc8b9173d91d11d8bd94b3cb68650c96d9ee6fb1ce59c9f84bb7d0e5a2b7398fc157ad9))))),
⟨(b 172
(k 0xd72cb6149c5463f3f484a293fb4943668c9192af193691e6cd5b8b127e79af49f8b0b5c65b16a2eb60c94b28d0d950a23c58522b718b43659650cfa717a5aadc67d0d9a47c9e9a7a29759fa3c47d561676156adc9fd0da658d3f07b658cbdda3c47e4c1cb4565d0dbef91d62c5ae4cc47b5d8a2b4d3b296116e57cb0d9c67a32a3439d88b1f2bd30dbed9)
(b 193
(k 0x32c8f8ab156cb6fbe5250d37c84b1178f0bb81c7f1647cd724ac51458fb4d562c2e31922ada703b98cb0ab628ab65d8455982072dd6cadf1beb5658cb14d99aada6f90bb6d8e56493d698df1932d65c0c5a8b164c97768f19241c2ce668f0cfb09ec2d88b47aadc62cedf196d31be28adf2d5962ada68f7c8cb1a634e3e6f9ee07931b63246baf55e34c908d36db24326ca47da6bd12164b15666b437e061424360a6c69acd9615ad3182810f69d678d322ca0a8438d962f4a8be45ed65a70355d0c608a1305665d8d71d6c109175b245dad456916d35886babc5aaed8a2b42bcecb2a7ccf0ae5953e3daed7ad9)
(b 158
(k 0x5246dcd42f5b6c90bd6db04858c9ad6df7c971818c937e9a5c4a6b0471c2f12910cd18a1b632d233f56b8e1658475c0ce30f2b3c95923e430e7e818ab71b2dbe2c236e86e31beaf4841f49d286ad6d9351573f27f2d6fbe5836521633457b15be6484b6ca2ad5edf60b94545ae162245b22b4c4cb64ac9758db2caeb0c1b2ac650e5a04961dae7edf7cd044651e2f5665249b97b191664f459d24b0d055a5ecfdf25849f9659e979a696b5ce82ad0bd55b7e061674315b4f53456cf4b2a4f49718c516ea4acdb2d3)
(k 0x1a75118a2b522e31be1bea769a4a2945961669ab460b7c6faf5c623f6764e067b1a65ae7632d252664f6a2e319703b396b4946fc0e9e8f05aac469af5c62cadf2de2f6a2d37c96b11f699ec9f23eb160d0c418b39ee3e14934b8d5a1ed961a58a277036badc458bb198b319c56adee61491fdad86504a08bb60b6ca0b344f99a50586df16e2b566d33d88b162335cc698d3505622ed967b1a62ccf6b72826fb0e0642ca2be64a69c85b8cd7196244d3b2df232e06df0bdb58bd28aad7c93727b1f23f6b81b4c608b55e8913e458b05a637c8fb4d2523ee309ab7ecef9658911a79fbe58a8f27a2f448ab5c62d448af4349673d94146ab5f2292d3658c16b96162add5763)))),
(b 107
(k 0x44d0b13d8d8ad62bbc628c527f1356885778c5528a50ff52a0c49b15be73093af862abc4deae55c97877abb3ec693328cf2ba2ce3233e7aef27adf1235693962c2d032b2163f47eb3c3a92326b5d428a12474b135a6cbd4ac57796b2c72f29cba9359792310735a5a95be1fc1d8a5a5a9c97acc7e88762a8593070b1968cf94854b3e3656494e6c4199c46d9f3f0f72b2373708e70cee15846d6acf33d2d262b48db3c54b7d0252c4188365885106cf3f83fb3d4e3f15a2169620d9613c14359aba159e670899191b469922159e7b5283db3e26f5)
(k 0xad29c598d3276af6b94a22677232af6db045688dad449cad0776883cb425a5c49a949787fb192f95b6d66c91fa3067a0ceb3978b5508b54c92d25655e362376796bd5263f491bbc9aa469d25a4ec94a7e5b6777f3391b3d949918932772d1b19dc6eae4f5234a68624c4f73245e266122e53d5e5ef525a46dfb0704624d2e34ca72ae97bd88759cad62cf20e2c72d0460cab5bd8c935cad074988510b591272f2270b09610b1b499235088d97896c36170721a57d26214a2c349fa3e1623e5f2b5987ea14b6a9497c4c52e36df10a812169d23623e463f6863f4c4b7c4a5069397c1ca69432468fac891dee5f2b57b1437852bd46fa6d425494936c49b146fc8c9e8a56f93d85897cb5fa45e273912d7689cd6dfa4be26f5246139629cd2e314afd5caf8cf6349cad5a45c96a844eb4d1313a275422b5a6f50919ebbd62cb))⟩⟩⟩⟩⟩

private theorem closedAll :
    ClosedState 279 (0x860002200000000000000000000000000000000, 0x40000000000000000000000001000010008d8100000000000000000000000000000000) ∧
    ClosedState 279 (0x60002200000000000000000000000000000000, 0x40000000000000000000000000000008008c8100000000000000000000000000000000) ∧
    ClosedState 279 (0x8062000208000000000000000000000000000000, 0x40000000000000000000000000000000008ca100000000000000000000000000000000) ∧
    ClosedState 279 (0x80062000208000000000000000000000000000000, 0x40000000000000000000000000000080008ca100000000000000000000000000000000) ∧
    ClosedState 279 (0x800000062000208000000000000000000000000000000, 0x40000000000000000000000000000880008ca100000000000000000000000000000000) ∧
    ClosedState 279 (0x8000000062000208000000000000000000000000000000, 0x40000000000000000000000008000880008ca100000000000000000000000000000000) :=
⟨(b 166
worker1.1.2.1.2
(b 146
worker1.1.2.2.2.1
(b 126
worker2.2.2.2.2.2
(b 121
worker2.1.1.2.1
worker0.2.1.2.1)))),
(b 159
(b 95
(b 120
worker3.2.2.1.1
(b 113
worker1.2.2.2.2.2
worker0.1.1.1.2))
(b 119
worker2.1.2.2.2.1
(b 123
worker0.1.2.1.2
(b 115
(b 104
worker0.2.2.1.1
worker3.1.2.2.2.2)
(b 111
(b 179
worker3.2.1.2.1
worker2.1.2.1.2)
(b 91
worker2.1.2.2.2.2
(b 103
worker1.1.1.2.2
worker3.1.1.1.2)))))))
(b 163
(b 111
(b 179
worker1.2.1.1.2
(b 191
worker0.2.1.1.1
(b 183
worker2.2.1.2.2.2
(b 181
worker3.2.1.2.2
(b 175
worker0.2.2.2.2.2
worker2.1.2.1.1)))))
(b 119
worker2.1.1.2.2
(b 127
(b 101
worker3.2.1.1.1
(b 126
worker3.2.2.2.2.2
worker1.1.1.2.1))
(b 107
(b 183
worker2.2.2.1.1
worker3.1.1.2.1)
(b 115
worker2.2.1.1.1
(b 123
worker1.2.2.2.2.1
(b 99
(b 175
worker3.2.2.2.1
worker1.1.2.1.1)
worker0.2.2.2.2.1)))))))
(b 147
(b 175
(b 166
worker1.2.2.1.2
(b 164
worker3.2.2.2.2.1
worker2.1.2.2.1))
(b 183
worker2.2.1.1.2
(b 181
(b 191
worker2.2.2.2.1
(b 199
worker2.2.2.2.2.1
worker2.1.1.1.2))
(b 179
worker0.2.1.2.2
(b 173
worker1.1.1.1.2
worker1.2.1.1.1)))))
(b 175
(b 107
(b 161
worker0.1.2.2.2.1
(b 181
worker2.2.1.2.2.1
(b 121
worker2.2.1.2.1
(b 111
worker0.2.2.1.2
worker1.1.2.2.1))))
(b 115
worker0.1.2.1.1
(b 119
worker3.1.2.1.1
(b 111
worker3.1.2.1.2
worker0.1.1.2.1))))
(b 179
(b 111
(b 166
worker1.2.2.2.1
(b 157
worker2.2.2.1.2
(b 160
worker0.2.1.1.2
worker1.2.1.2.1)))
(b 127
(b 166
worker1.2.1.2.2
worker3.1.1.2.2)
worker2.1.1.1.1))
(b 183
(b 123
(b 161
worker3.2.2.1.2
worker0.1.2.2.1)
(b 119
worker3.2.1.1.2
worker3.1.2.2.2.1))
(b 187
(b 127
worker0.1.2.2.2.2
worker1.1.1.1.1)
(b 191
worker0.1.1.1.1
worker1.2.2.1.1)))))))),
worker3.1.2.2.1,
worker0.1.1.2.2,
worker1.1.2.2.2.2,
(b 168
worker0.2.2.2.1
worker3.1.1.1.1)⟩

theorem result : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.H3 := by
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

end OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.H3 :=
  OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3.result

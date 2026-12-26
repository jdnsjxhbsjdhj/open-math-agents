import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4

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

private def cellTable : Nat := 0x10881405fefc7dbe9f2f87bbd9eaf479bc9e2f077bb9daec75ba9d2e873b99cae471b89c2e06fb79badc6db69b2d86bb59aad469b49a2d067b399acc65b2992c863b198ac461b0982c05faf97abc5dae972b85bad96ab459ac962b057ab95aac55aa14ea652a9146a250a813e9e4ea71369a4ca612e9449a49208e46a25108642a10fc7d3e1ecf4793c1dcec753a1cce471381bcdc6c351a4d06733194c86331184c05f2f174b85b2d164b0572b154a85329144a04f27134984b25124904723114884321104803f1f0f4783b1d0e470371b0d46833190c4602f170b4582b150a45027130944823110843e1e0e870361a0c8602e15098441e0b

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
private theorem worker0 : ((((ClosedState 279 (0x28002300080000000000000000000000000000, 0x40000000000000000000000000000008429c8000000000800000000000000000000000) ∧
ClosedState 279 (0x400020100300080004000000000000000000000000, 0x4000000000000000000000000000000442cc8000000400000000000000000000000000)) ∧
(ClosedState 279 (0x400020100300000080000000000000000000000000, 0x4000000000000000000000000000000442cc8000080000000000000000000000000000) ∧
ClosedState 279 (0x20500300080000000000000000000000000000, 0x40000000000000000000000000100804428e8008000000800000000000000000000000))) ∧
((ClosedState 279 (0xa0002301000000000000000000000000000000, 0x400000000000000000000000008001084a9c8000880000000000000000000000000000) ∧
ClosedState 279 (0x42020100300000000000000000000000000000000, 0x4000000000000000000000000000410452cc8000000000000000000000000000000000)) ∧
(ClosedState 279 (0x50020100300000000000000000000000000000000, 0x4000000000000000000000000000400452cc8000000000000000000000000000000000) ∧
ClosedState 279 (0x8020002300080000000000000000000000000000, 0x400000000000000000000000008080084a9c8000000000000000000000000000000000)))) ∧
(((ClosedState 279 (0x80000020002300000000800000000000000000000000, 0x40000000000000000000000000000008429c8000080008000000000000000000000000) ∧
ClosedState 279 (0x820002300800000000000000000000000000000, 0x40000000000000000000000000000000429c8000000000800000000000000000000000)) ∧
(ClosedState 279 (0x820002300000008000000000000000000000000, 0x40000000000000000000000000000000429c8000880000800000000000000000000000) ∧
ClosedState 279 (0x400020100300080400000000000000000000000000, 0x4000000000000000000000000000000442cc8000000000000000000000000000000000))) ∧
((ClosedState 279 (0x1000800020002300080000000000000000000000000000, 0x400000000000000000000000000000084a9c8000000000000000000000000000000000) ∧
ClosedState 279 (0x20002301800000000000000000000000000000, 0x40000000000000000000000000800108429c8000080000000000000000000000000000)) ∧
(ClosedState 279 (0x400020100300080000000000000000000000000000, 0x4000000000000000000000000000000442cc8000000404000000000000000000000000) ∧
(ClosedState 279 (0x28002300080000800000000000000000000000, 0x40000000000000000000000000000008429c8000000000000000000000000000000000) ∧
ClosedState 279 (0x20002300000000000000000000000000000000, 0x40000000000000000000000010800108429c8001084200000000000000000000000000)))))) :=
⟨⟨⟨⟨(b 116
(b 87
(b 106
(b 174
(k 0x1a423cd2358f64dd0b2b8e3214041a51e3888e80c4c20323a7a5e25f975fe2e11f03223214ed139ba3435a42baa02fb)
(k 0xf745d0b47c44e34343be1a6390542d1147bc4fb090c5dde638e648cf53ed2d22e918338183388c851ef90a5cd62222685a3e4278891b8c6b86b944ae8e81a2643921859f701))
(b 98
(k 0x445cb3531d190c764a8a8a92e77bc495a4259e6a7da1701)
(k 0x12e6947be44d5164bb942530b34a6ef11e28a9f26d9fa3b96e3981a51a33adc8b394f13646347ab41a71326d0d21de23f9c63ba2a25dca1a6f16c846c6515394771fd0b1212345d69c8c8f32602a3)))
(b 105
(b 71
(k 0x42d3ef148491242e53e51509e5b892308e68d3f4c30ae4b46b45d869b06cc4642239b65b9867887cadd3540cf1468f14d9fa26af93c5da8f)
(b 79
(k 0xfd30d433e446872a39237da1701464c70b77da267890e8b91e23d1ad9)
(k 0x8791e6326c9125447a343e51a6cace2347721c7289a6e6193717404226450577895e39364da15f43a92a3bc5034453f3f52145ce30b08d3e471244c35790d3dd176c93e24721809fafb)))
(b 93
(b 106
(k 0x2dd051f27aa6e82c5cf140445d6687a460eae590c2c485f29685bbd5178aa02fb)
(k 0xf759bc49f146047c5e0b1523286bf423e6af95993e773947893e619362c9f67ca4c43c3951cf21237eabe87acd2185ace0b759c8df697c0497a42859f6246f13ed0b485352dd66d9))
(b 167
k0
(b 89
(b 175
(k 0x1de6381847f7c9ea2947962af28c9b34c9f3f4445629a83f9dd5e519fae5)
(b 159
(k 0x2bdf280c8c2bd624f96e5192e2be7f154c4fd)
(k 0x1dc25288be51e589ca78abcb931ca33649b12681a1e209362cd2d14c49a6eae1e2b126cc79b9e40f790c4d3550d3b4cd030779a8ca4dc8cef3f6ae0ef90abc9b3f68e23d1540d233e50d26e6e69)))
(k 0xba6c946578e4b91d49b11b485624f8f14d8ca69a382bcc68f1cab127c7895e7f3b4186b9248f29b9b87eb4cf9364b11237ec05f691))))))
(b 158
(b 71
(b 175
(b 96
(k 0x5064a971cd1d24c2b892a848911a573682a23d233bd26af11e7795612a061432191b843391e48d5b61d374655e45c44242b972956919de24288b95232acef5090a7f08f568308feb950926c3)
(b 103
(k 0x25c1fcbea11c457b1c87194830f55ba223faec3968e919677a9928f)
(b 106
(k 0x115284c720a39926e334c5091e448ef2ed4959d0d1951b3d09aa3e5aa89a686c4c112e571956638f531dde8a9a60aa14a4622a24712b51f21)
(k 0x2b247a348532423521729ea47a26ad34c1fd9261ab27292d48d378987aa3cc72ad11384d32de42a1))))
(b 103
(k 0x11326ce53dcc93d42bcc7a69118aa6a0653fa6ce13c4bb24dcb0f3f43964286a6a4da6629f49c3847d250d3b48726e8e1caad2ec65137353b6af23)
(b 215
(k 0xab81c85193f48cc6cf5394ef11d72a6a4ba9a7791d3be425bc3c31d56399368cab669864d4337619ea09b7ba529ac85cb13)
(b 191
(b 180
(k 0x57c54a122c932dc7f046c8d5e12f234da6a96a368f0ad7ba468891649a76e508f88a869496e6c844bdd234a4b74455eab)
(k 0x1131239e8af28489454b724cad48e264d89b769caa1d2411e8d5796e4992e569da1eb553b53735))
(k 0x9b2354326a90a2281a9b0f3b53b135469da15e9b25c652ad2d1fcb790c8c4a65aa99ea72a4615b233dcb790c4c2471b9eaa6818a1aaf2340e427e9db47)))))
(b 191
(b 53
(b 96
(k 0x9328417249104ae398da479428d05759d5e729f6851fc65142790e6558fe9191e1fd2325d420db431cd671948f1ed5e89)
(b 99
(k 0x246d3454c32ccab091b251a8b8ea0af2344abc2362e9aa222bc7f3853544642e5)
(k 0x3b832a3cf534cc71355e2f9264b9767da342dc731b49242ab459113559334f47f44cd34554359c0aee523d1a329572157a2479)))
(b 89
(b 55
(k 0x8b1ccae9b2dcb30d9879724798e90aac536069d8734ad0d486469a9caa112389a0644d0f40d513d6929aa0a888bdced6b60e5607f6494c6f0a1dd51eb722e42af)
(k 0x2ac26e424fce67184dc85ca508508dc0f3ec65558e48f0b755d5a7922281a6a0b72694c559182dabcab23e7689))
(b 152
(k 0x48c93144b71d4b3)
(b 134
(k 0x4449143d2134c23d22508394492aaf)
(k 0x9b3ec499f6398c6598e47915e751724d9429a8729228a8eb21a191944cb91fcf522e24a6c751227287da44a122572288eb21b395c136e52cc72618fe479265b972448fb12445472b9a255e7b)))))
(b 215
(b 171
(k 0x7f46a85ca558b215793195775343d66aef12ac31cc5c11e7fa684dc75353d473729e2a9)
(k 0x50b0f17164fb2a428536549764bb94c33f4232ab394723a91e2e823e42af7d9ea2ca447ba060a177956392b4a91447523c50d0a4d8da328ea137215452d5091407277579fa4d51e4da362ec9))
(b 203
(b 103
(k 0xf5079175ca3991e558ca6c91d4ad214d51b0f46c154792b9123981ed12af328c72e8524e6f5037478aa2f88239844c85154accaaf46c8cfd)
(k 0x246d32b5473d4e5091a848d24c72a3a6c44ee61433d9da392068d918ea89))
(b 59
(k 0x1937f254ad27a48daf4cd3f46a2690abc4a53b45c17747ebd1a4aaff2354d5e64beced)
(b 47
(b 239
(b 181
(k 0x2428944ced2cc9b15757a9a80bec50e428c98e499666c8a1a245ed432badac3a8e8d2555f17080dd521a393699857a6d01396aea9)
(k 0x48c4d2b45c515338ba067db2411a16c5cc3534efa1ad689a670f))
(k 0x2268b9f7553b43b68e9150c284a93f4ab2ce2e819da7db24d9080aa55e599367da6a137191ed0131c83aa926136b8a4c8bd04fba182bd527dbd5b21ea9734cb72cddb23))
(b 227
(k 0x769ec93a3c8cb91d5774fd0344c2a4aa648ba3a9726cc5c7a992fb09abd4ae3a95e2a4fb649da448792a4549f6892ce4621)
(k 0x1367955d1340d331654732472aa4893ec8b9f610e795496615a4a8ca611e47710c9b2844d045a3a251b23))))))))
(b 144
(b 167
(k 0x27a9f3d4c32cc23b214f92a5c966d34050f1116c98694a3ae509b9e95206996a6d9b57d37564b31d4a98ba4625b733942b6898bcdd0f1cb234a51d50e42af)
(b 175
(b 156
(k 0x24e6a4bb9456622d91362231548d1a3d952b38fe0addb66f112a5596cabc50a5e3aacec3)
(b 164
(k 0x22aa1465c29b145559868e8a1cdd5927e2a8cabc5091a5184db0d1528d594f966d3)
(k 0x1214f42be2a6c9865051d69a32147592bc7f27b114dcc372bdc34a46599866486cc648ac85115651d08f225b270a2b3d57890a329f2cda703)))
(b 163
(b 191
(k 0x124e14693e61dcc27e328aa6c474fe26ab927d194db4cc92cc0e624ab491215363f9b2484aac551d1fcd92ad1223aab08990c553f46966af)
(k 0x4da9699a46649a68c9a41a54787a467909fdce329199227f67414ed46523698d289))
(b 157
(k 0x59c88a2b575dd5f2448946c26b1554cbc4853129f15404e1ab872cd5af1376726a8095e70a2a6954c3cc34fc4bdb21e5352e46911475729c215e4586a36023c855e4dcd6228296737)
(k 0x8aabce54756730d2f4dc2be1e9593e9188dc85355c52f4dd3b1cc26f3b91cadb31134c384afa39db0d05793654b866a77a370513534a22a3a5e3fa3a4ad2f3b4a99196701)))))
(b 172
(b 146
(b 167
(k 0x9b484a922d35115a4915a89219aa267b135456429f112549565891e9e9e2d9)
(b 175
(k 0x9ac84b93f5194dcd90af8aa4a8caaa22523235574bd63564a961d0f6ca6af5)
(b 191
(k 0x5395a764faa69aa4242bd49a95a4d93ea88ee5d962f7)
(k 0x1231425895a478f74d93e04da848d87d24fd4d53b44cd35712191873879369d90a52d23959fb47101898a7c8e56a4a1a9a9ee54c4d5eb4f435016bd2b879faa9))))
(b 106
(b 134
(b 156
(k 0x32c8c495653d51c89137469127b8514dd237d891a342262a7b0c26924d5349044d351e97cd50b08985a2a3ec893088aa474f1a444c2d5321045ab45fe76aba364644a1e226892148aa366f17)
(k 0x22f1540c90a2e85c350f4b4bb3dcf1))
(b 206
(k 0x1237d9dee14548f1de8a91ef124244923549f701)
(b 98
(k 0x58a427da6ae13c4c7096c5ca61535132e85a9e9bc862a9abd490a569a9f701)
(b 89
(k 0x5392aecab5dca49ea78a1a80c8c8bbbc05787d25528b9f648d174be4a59a7a242f545e6f15)
(k 0x38427b157aa02a59c291d2480cd44dc84384d278a168090b2ecf12ccc324701152292f54d4ae9b87ddee4a4067a59c56f27b)))))
(b 96
(k 0x45e0b150571fe4a6d96649aec4b4b96d8aac952b4d4ed4551d7ab0c48d3e508ee18e7b6197285a2a59a32f1151bc9723789aa3c6f48d1a1148531c8f4d4b9aaa324652b4d52124d3ee1)
(b 136
(b 134
(k 0x11e909665593ea9a2efb43d2d42c59c35352ec216478d2a95d92608d24692bb4b52112234a3d56216a92ad2b48cc31cd3ef5)
(k 0x25417d1a8ea849f0a18a9564997286b0c08da8ac4fe96a6a3793e4b51ee1464a5a3254a2a22f053bd0b9a9f6bb))
(b 121
(k 0x135454fb0a947bc4ab3f40fea980acc5891e7d90a448ee4895a11ea8bed5623d013ed3e59b84ed)
(b 110
k0
(b 142
k0
(b 156
(b 134
(k 0xf71176191e56a169088bcd5212a53e0fea945d21559a4b104de9b134bd158ba7a4dcab4b53d14f91aa65658823e9aa92ae9273)
(k 0x454d278a7c2a6024893e14b44d8f254553545cd2bb113349daa3a168b9f6c3))
(k 0x119404fb)))))))))
(b 88
(b 186
(b 160
(k 0x1a731325670e5549f65995c698f2549f68d2441ddca699865d9a4ed)
(b 154
(k 0x12315fab98e12354d5e928a9ca9fa6b1346c054d06ae69a4aa6958a6cd5499b847924ef2a6cf0f13608f549a543a49da5982e6ceaca6d432ccd93b66b0b)
(k 0x13f0b3eca169966ed395190a4d162697a6a15723db250c4cfb454e54d62e90bd457a4628cc354d2194854c2d239aa5701)))
(b 200
(b 162
(k 0x1eb4d78c4cfb4bc50e330b40c468d285843bc552979670f)
(b 154
(k 0x534f7465034dcd3123549da9bc5426c8294a4634891cccf5549db0b026d1a6959cc29b857dd49b94846abc9b08f308ae6924d530f)
(k 0x28da65dbf423d86153254d5765693622f252328b9f6d908e8bc550b57bd409ac5d5ef587a5290a4a515fa859dee5)))
(b 207
(b 71
(k 0x1e2b1bd51526b0123ce53b4fd48448d0b43e6a8ba2a7e9941eaaf468e2770659a9fa4290f54cfd1eb1744d52bb03d5ef354a5ca61a0a819a60578ca4698a2b35789da9b)
(b 167
(k 0x48c751e49b324b921421eb99a9354064690992a9)
(k 0x728ca8bc3cfb1243d65690a2e2a42a4c2bfa34a19188d4845987ace21030a361e32a427e869a028d394f264d3c3951a0d83d66a82a3475484ed248b337)))
(k 0xd312389a6a9ebd4f748505051b4cf592bf420b1742db67d9b24fd214c485cd4fd3b5eb1527e8b9368a9673f61677b941d512918d2a3869859f701))))
(b 186
(b 67
(b 167
(k 0x3d44795a3890a4a9f6af0c97daac579b2b3176579b2559665c88723cd2a93b420b0f9a94115d29a1a429da628ba46167879def134ce145d21349da9b)
(k 0x53deb1329e80a0b0f4bd1913f57bec890d28695f2cdfa7da1f171b623c893ecaa8b88bbf5053c5013bcd2648a93950d3bd0545e1f67))
(b 160
(k 0x23d1a559865d87723d6634b6c4f62e90b95013b4499564ba2a59b24242972cd42d3)
(b 154
(k 0x43d4143531414122853251287d9ca308ac0ec282a633721e919caa92829899214134d9d313b69212651d9c282a9b39da9b4166b0b)
(k 0x1f68f42c22eef4fe069aa2a90a631939430cd96d9ca10334d9d0b3ed31365c30d06ca3d35454b36dbb490a6a76c14a4a3a90a6a2172148d5e25e91b94af2454701))))
(b 162
(k 0x69c4d0b32451a5690a8f193ec9147415e694692a85890abd52489f723)
(b 160
(k 0x13d4744850d599c2287171a4fb8ab6c22e8d2a56290b9445d424bb4c91)
(k 0x26a9b45642e50b90e4ed1462a8ebec76c2d173bc394fb918d29aa168e9ee489db0d08f30e2e9a82dea224337a1adb174d62a137a1a1b174ad4509b8ac8461a6a4d91e95a42d3709db05))))))))),
(b 162
(b 167
(b 208
(b 144
(k 0x1132343d1b4753728c7f)
(b 214
(k 0x163192ad454b4968ee47)
(b 104
(k 0x4843fa669aa4644b348e96add123a2ceca3cb42f8ee4190e449163f9215ed6398883474891fef31f)
(k 0x65394772d45f1cc265466e8a62fa0c08729c84869a8f66ea5a15c8717cb54582fa2cdd1fd0779))))
(b 188
(b 199
(k 0x21d028b1bca31cc2654629871459ba83087b6ac6b0a42a683f916cd4b563bc845a1c5f1a6eaab0cd3b9fecf)
(k 0x14332429b7b2b6be64a8d2f5c455ee30333c55a8aaba9652d5737545bc87767c8ca1aaeafaf2a5a7735))
(k 0x19a58e5a89a6e97a76f528cb0cd5034551d2f6918b733d47a2a06b88a39cd0320d15aec6450e469a9334de065e422cd36333e8f21)))
(b 179
(b 87
(b 181
(k 0x17b145b7a968aaba43c74fb55c4c545c3a96f5222ab8acddd034c70ea59f6b7131abaf6c3ace54d57576ef3325622a66bf84521ef68a95950d715356712ba6a8ea28d6a1d770e45467114cf38eaecd)
(b 199
(b 146
(k 0x14317566d8d655554552d5d)
(k 0x95e1d2105566c6c585215aac643ab2ab122669ea3383bb35132a56b6916a2ae96a1ae62d2b0cad71c3961b1d3430f2b5ceae61d755c58fa58ba9ac5f0851d336f6156873241beea9db199f31))
(b 163
(k 0x2f333bbd355717d4b34c8709bc851364aa6bd91da595799c544bda6c3a96ab895a67776490f3116f55ea69588ba58bbb255953666b5)
(b 205
(k 0x12243aac8328c6f38d3d594cf4442d6222fb1e43d34439464ea22ab99f310b7246c651a668e99a0bec95de2315)
(k 0x4cd311fd3d4ac914546d0b722ec66699eabcd4b9aeeb385dd3b111fd35998728d29d1c491b19594d4a32deae43bdc1550e7f8da2fa220b5774c49d146888da81649232f)))))
(b 97
(b 111
(k 0xd375114e34b4ad1d2830652291a418de77)
(b 71
(k 0xb1164d343c699c6711ac0df45b19ee718ce1666e649dc3d8e2ad)
(k 0x21e551c40ee914090e2ea1085a5322c873741dce6439166e592b4c9087568ca2a9c638aa4878ee20d0e1ad9209a2c8de329dd2299)))
(b 117
(k 0x9121c711cc6d28428f3b2c5024890e8a9a49506e3988751922588fe99071718a64190e50aa45493240845c54b148bec4cdee48a264d4a32a6a610277264a92447146e8e1dcb722ca30ee26a4676b5)
(b 137
(k 0x10248964a1142a9087408ca39906509a44091a41916509520aa912a48b284d62469da348128c9ab5)
(b 82
(k 0x530a1534b11359a3baac8338d3d12f9b9f6d121a2684dab9069e9c67da5e7bc8c56642446aa71acae50ca268773ee5e9e84391c831bdef31)
(k 0xe699244e31bca915a8b0912c83dd1a40d5cd2162917d92a5484689acd11a239942359a489dd6ab7))))))
(b 159
(b 123
(k 0x652442ad224388e9e9fc4652172a224450351d6a8a99e2565aa05431e4990775acdd2275)
(b 172
(k 0x4bd3709db046b2252f8a99e558e281a44d113768a76077229ad215ba36b5)
(k 0x2d5454f54d4541d52260a5f31131a3ab25aa472d46448e7a8ca2a958514dd194ad0f4b66214798cb44896aa1a473b90a2ca3a5e48a328aa364849121c6d1ac7f9d89d9364699)))
(b 163
(b 123
(k 0x6955d5c9112291a2a98b7442922248f275048c566e98a5699834a1e468915746855a34911dcea0eb7f55d7751d12b5)
(b 137
(k 0x2627948523474248ea55916438f2508e737)
(b 144
(k 0x256b548cf758d574553b2752f4cc73)
(k 0x233634c47bc342d515ba820d1532dd53316a9ba663589a3cab52326e2fa4634a26ae8b1378a95aa3952267154489d22522688e626a3b17c6f077409123782399516869ad6b11))))
(b 171
(b 191
(k 0x25f312627bb757355ce34b42eea3dd4cdaaa5a9ea8aabc440eb8f55aae71a2296a7b59)
(b 103
(k 0xad4b52b50d6738ccd22266a5a69)
(b 125
(k 0xea4cb34e3)
(b 70
(k 0x4cd454552f4ac44d75435568acd4a391146d2338d6aaba2b3d)
(b 224
(k 0x2ae8b374cd45455e464ea2a6908b5b8d671906b5041a75163f9ca8aa64262dd3995716e97903475555366851e627f2452d4d4cf4c8a3a45572d6223b)
(k 0x59d4738d1108dcf52b40ad52d1569ea4667a2a99))))))
(b 155
(b 191
(k 0x4369b1d0cf72c65354bc4edca66c852d0acd5e426699f3126b15179595caa6864cbe2a6696b11)
(b 111
(k 0x2eecd375334755955cf72ae88a96489ee9aa5b131973aa6633ced21)
(k 0x8accd4b50d3b08ac44894ccbd2b0fe9aa2222379264ab27515648899fcd35721a97ac69da2644a663492b4643366721728a5c44cd2055715789d8cdd4be6347)))
(b 191
(b 181
(k 0x2ca14a92646b2544d204911024c9224a8d27f33c1296a22946438fe488bfded571a4aa89)
(k 0xac8598896a75225354bc6ea628aaae978bca45594d56732eb1af267cc5153ac4c2ad0e48891454d24482ac44a3245155a99f1b))
(k 0x67c8c649ff3508989b94b393291))))))))
(b 172
(b 144
(k 0x8597d155152d47c4dd3686a5a7703fa6e163999a8f9a50f2d405e8b1ec77608ae358ea4492e2172d244e53fa841dd5db1a7615d4dc2e8a8dc64c7)
(b 120
(k 0x45d8244c348b0654b88e2bab6a5cd62fc84459124b8ef150ce6e8ae44a1655857636ab43d3d484fe9b)
(b 168
(b 155
(k 0x1336d12b5aa2e55a768aa06dd206a3a56a5aa650a2451498c3d772d4ee9d09bd4d47ba8d64da2a8b84e9ca7745426a994b49b1bad6bec1)
(k 0xa2c5c7d8a2db57b3062e96aba13a6d879dccd21e8190a8b86268a9eaab1751c57e629bc3cef3508bb044d1d4e60aaa6c8aab3f92ea1))
(b 174
(b 96
(k 0x26a8b10f9aa4250879244a19b9345553d339ac11d422ba421ad6d514ce89077858d2269425493533836a84814ed1626e3754d772a48b0a9afaef174edd2c1)
(b 72
(b 148
(k 0xb1a66b555cf34bd434acaac5d0f2b51b08b5abec5756e3265ea6a62958a1a3eb599a244d6eab08f25b992b2890ea4c16651b3ec97b691b3ee9b37)
(k 0x1131f4dcad46d0b43c0459e99d6aae92e728c1398abb24732d50f07c4319e6a770fc216e5449351225a9dca942c895ba845d5caa29ae648a5ad60611a60b249942ec6f3))
(k 0x132748e6c1094571d4891830b374793341cc8accadc6704cb04e65557d244734f56e338ec325d24886e6e9423993150d5d57d613a4910bf6d4d56e53)))
(k 0x19dba8d83bc2d0f19c8b4d5332851b6088b19d122b90b43ce928443dd2509e6c19681fc8f6d1bd6533c2dae5bc956f317923ba6429b)))))
(b 137
(b 120
(k 0x42d174d47c6b48c2629785a46459fcba88a99d21574d62ad154869a86a1e9680d721aec2d0f43523534535572d3fa1c4848143c79284fe8a8ce9b)
(b 155
(k 0x15d2d1759896a8ea9a9992b55e1e85bd445f3a3fa6295a6e156949feea2065f45e9b0d04dc2c574c4b5ce842d367f20ccf2d6ea0d25aa0e9a5bc845dd637a922358da8b86b26e0715)
(b 148
(k 0x5ac849b43c6b1dc43c6b9a90f26d2290891584b781a9b15)
(b 99
(k 0x9bcd47f36cb502d9b89234912a695f2444d5ac7c136732de2a71c0c7a8b1a775f96a8a8aa4281826d379dc550f4866b0b)
(k 0x1c69b13b4dd0f86ab298a5e122732dd0f8a9dc2393690891a1ef546cad4848b43445516b08fe9b5352d348818ce9bac71546d2d16e9baf6b4a5e399b69995987bd40ff9d87c34ef35)))))
(b 112
(b 156
(k 0x1311699ecd5215651d00a8a7150be6a2390a2fa2c3f9e642c22b0b399227711cb51a66acd)
(b 174
(k 0xa11dd2258c5d0b04d4eca19aa068b0915a8de508da91a060df195893d58d655d5815857d4c497a32aea06bca62533bc7c0be918c8914bd0b28442ed21d8a650a1f3504714e6a91923433b9e6cd)
(k 0x8cc84de122b550cfb10a79c859a87942b1)))
(b 117
(b 144
(k 0xd71931c1a58e9da3a7f28cb50a13f8639fd47a6946b0c5c28cc7a68eeb0ab2509434b51d48494a82acb1cff0b)
(b 95
(b 82
(k 0x10d42cf51368688326e5a7d9caf30e67aa7643992869ca4da841574386a16a0a62729f677136209024393a72858e4296c2d0d46ce534a9ac7)
(b 72
(k 0x3a4f31a48f9168780e70b8aa435746c9286cd4868663a51d8a9ea828de91)
(b 202
(k 0x106f331cd305ac85068aa1b3521aa30a62fa4431e2a298be418435a7353990d5199e2f)
(k 0x3b84b3507a9aa8ccf13c484f520e6a22aa34d51b434ee1dcc73a42d469458cf352a47983a8b286ad4ee43a8c22b1f4b4ee349ea74a46ea43))))
(b 88
(b 186
(k 0x4545320c1ed1fbe922217134ee6aa124289902f32bebaa9a41ba41070bbaa628a8c94569ac7)
(k 0x9a98f455a4fb0c78fa52879a2d32c217a8a2f81b8be83a690b46455e16c73a6ea8ec841fde650a762c75746d759abd450e3e85ac2ab8f510ba6b1cb0a6c8da16baa9a6b9a94715))
(k 0x4d487751ac735849499ea6a445361a948c963a3a9a9ea909fc464d2509f622a86a423fbcc3fa856110d679471934c778f9d2122679dc7f216aca3e48a8490a5ea6bccafa5e8bba65a6f))))
(b 157
(b 144
(k 0x42c45a8294a46a2a36c757c2074d90a36a29463bc650f)
(b 179
(k 0x574b126a879f6c0b4c465f69a98f452ba63bd441a86798d66388919e6a192c71bcd314c8b214ff21)
(k 0x4dc84d35153346cfb2467aa1e4da768d8fb0d3349366755948ce56390b5790a2c465f67a831c8691d5e42868c743c913ccd626af5063a6d0f3ec53166af21434fe99)))
(b 167
(b 82
(b 144
(k 0x504731dc94a3ab6a4281a84e519d5352d3968294ab2c7)
(b 186
(k 0x5326d211a43d506bca4269cd4265054d92a328a64850f1a50648562948eef316d9782abd6be2bf599aa8410ef24ca0a419166996356652c7)
(k 0x11b0cd4a51faea9a98b1c47d8e87a6ad32daa0916aea3e46d0f22d1f9abd42b3a55357579942b09a645aca8f8cd19a9b34e6a2eab6d5d5d53425c4320d29ce823cd4e5bab358f21)))
(b 97
(k 0x8c3bac4853ccf522cc7063a2e9ab0a5a3b932d3069378ee7998e1a4c7459ac22da6728eeb090a3996ae3)
(k 0xa11a4c72152324269aca359423493663a6440e828d8abcd503214c7909f67ac7c143038aa46325031a52326c50a8e34a466b90946cd1219aa9a699e6639432d0da3b8d263a06b0942e3)))
(k 0x1a73531d2f077a1a1e638d29924687b8c74a7663a32bba860f53bcd4c74668e1a55d265772d4748d26396b4d38ebf1f))))))))⟩,
⟨(b 102
(b 163
(b 106
(b 125
(k 0x8696eb112f9488b1fc7b21d6f1bc4eec7057b99f2141c979ee2390e67c04a1)
(b 111
(k 0xba6f18c7d19cb922c274a6338722e8ca44a343190e7da1a50936459a4415ee809d27b)
(k 0x1f66796f2143467c04809ee6391271a1a16f21224c74366265032b2cb7224cf90a030b20e58837ade026790745c65a248521e34ab64271a1a9d)))
(b 162
(k 0xcab907998a669ba92b2ad52f334c531c54d6ad0a461f53a859a20fa810d29d3440f8ce4e916b59e821d6b9b4bc9d0674493a978a69f8aadc246b36f92211b6f2248b2cd6acf)
(b 122
(k 0x1575a98ee9)
(b 98
(k 0x2d66e999ba97c544660a12f88ba4a9a5edf4662ab73dccf38d0d)
(k 0x25eb933c3756e86882adc20b2f5b96a8c8d321314b137d0da69c667885ad52f3a45a886978286c7214eadc6fb3eba6f09b4357274a164e9fcc7)))))
(b 171
(b 148
(b 187
(k 0x2568d1740f78196a031519680a2a9693e15b0198a04569363f9be6da744c8ba8a828b15362098e18f45455be1759ae5)
(b 97
(k 0x10737c608a65a98e67cb57532cb70f63c902438d2378daad)
(b 197
(k 0x202a299e66c8d074b454e024fc5421e4241a5a67827edb538aad452521517368a83352f2145545a99aee5)
(k 0x98c451548d1f4944b66295a2a18f2b4b4a3cc6022d4e59298427cb588a4ab4ab62a737515ca2d68b32d5f2bc1e62256b5e624852d4d5491318090e37d152591d5c8aa5a98a8e4ca0e72a56c1))))
(b 133
(k 0x48ab50d1313296a174651ecb52b4b791a16af0fa408fec70ad4b6465a9f63fae4298fea1)
(b 124
(k 0x65d14123239593a34c04196464e90e4ca1668abc20292c8d6668a62df)
(k 0x10143ab422e423792e71a7a88a520913292bb707b22c871bd5b230b92ea86fba280dfa1a4d161aaf08b304d24ea5e569625b92f6f966143919cb5325a8b45472cbd72db))))
(b 123
(k 0x4049147d0b3ec11ab54bd0a4bdbe10a46ad49180b3cc71236296a286b50615690aab933237d843b2c2150eb58f8405fa913949b21e5ee9)
(b 179
(b 159
(k 0x5a9455b962850b16babcc12e415798bf56e246456790658a2a48c04ab90e72a2a4556a67837d151527d6ee931c4656e5a9622872155d5d5781bd6243d152158c8333e025c98ef7)
(b 111
(k 0x854550d464b735cf741c22c8a6bae425a456da84e30f72464286a0eaf0811a59e2bf0d3dc5156e998c686ab2ad919bb0112d10ecb35caf3949d9082b68e474b4cf276021124fd4ce54b62ae9)
(k 0x1a59e63858cda412255ea5c845699f01454a1)))
(b 187
(b 159
(b 83
(k 0x3052b8aa5a8395ae921432cc12dc5356e9f4b5d263c84b10fa959ca524b748a226fc04d1)
(b 125
(k 0x4845c96f45304db)
(k 0x2645d2b480a5a214611447d369463f821489b6fd1be48d2d74a168c9726389590a3ea5aab963235784b5d3234560257098e3cba428a4c04316474524418ee65e6923ca8f21749b6e5)))
(k 0x4395ae916f919c683a6ca12443f8a1c05154b5d2df3444641a26d20abe422260250a5a6da2a33dbf0b))
(b 167
(k 0x4b53531d1920296a2b5f37c7ea84af)
(k 0x1d31556cc5088c84df5aa4aa191286a84e31234add260a32349be9d9ee4298e20296ba4c7305074eebe6e8e92dcc5304b14acdf19e7bc042b646958ba4cd0c2d4c52c68645d826ed7d22fb)))))))
(b 122
(b 162
(b 124
(k 0x1317da0687a2c7b2442bcad8181f61eaf1cc8b919fa28f2d3f5358594ca3)
(b 174
(k 0xd72cc1f58e8b2c4fd1662390e4893e7a962b728ccd)
(b 74
(k 0xdc8b09242a1cd6b72cc3e8ac9430b4f51148c1f53a4ac3c4692344a1638943035794ca31497d81a4935950c951c4a1214318fa1a2ea0e217659699ab1)
(b 64
(k 0x3ea46c721c669166b096c3d0333646a4847e92d78583dabcb71ac734bc1f55e87989fa5314981a167a9fa668439acb114c859faa2ab5633352d8fa2365)
(k 0x35a7c114ce578c62185e1b89e8b2ccb128c246af1eca6359621f07d2989794c8511263c0c7157902508b514c7b4f8565035794c859f681d950e6694647)))))
(b 120
(b 148
(k 0x26307314cd3952345d2d0e657a5afb27c1f52e7da5b0f)
(k 0x8b81c84f5514516223ec3d0d08bc85362f7351fcf548d1185a1a48457c7d117d845a46399023fa6cad1454da1b110b339829cd5160fb233fcb61ed741ccd))
(b 148
k0
(b 108
(k 0x11f0deb69ae42cd73fa065ba8443c533d90e23efb4850d43c15cff2d414fa818564f5859f686c7d2f40d0723e368b74510b50a3e879fb2d37abccd)
(b 96
(b 106
(b 186
(k 0x50c2d0f22c2747387a5e7d91f4d61648b5c85850c4a6f87922cf)
(k 0x21f0b47d2320631b1187c34fb0aca238d0c83da74574b81eeeb032452f67aca82888c3d1f40c2068937b3c8f212468f9ea50a1a489112451f7da0e26a692442b63e45c8e1f45))
(k 0x19f4587a2e66a1a819ee42cd5153244593a5190b3f86925cad6b9baa1115979428f88aa447f48c7b8781237b90ad5234bd2d13181891cbc91a2a5afb096a2ef686a8a91c3d9eb9))
(k 0x47c2e6066ba5e859f642c54dd41ccd0489ad6e50992246979f4a1224710a14b6167d98d5d52128485cb53d8f87bc7e1e535799af5))))))
(b 106
(b 112
(b 108
(k 0x5706683a5e489427b11c6721c06580cee068788d1947d214872863e6f)
(b 156
(k 0x3eb7491047448caa292a8095b1f45ca141d0f)
(k 0x7d2450b15942d5a3ec7c469163ec3cc5285070e60ca9d3dd314bc7f3ea1668847d1a7322d5a23e5b33d230109f53a989bc47ce614998914de46aad1303)))
(b 137
(k 0x2167a9f69694c2b6c681a163eb8c952065aa6ca1)
(b 97
(b 171
(b 96
(k 0x57249f4249a4ad1c492a5a20ae94850d38d754b4cf889ecd1)
(k 0x14986a5a979f4a107d229c64c85e1c55a7b9bec725424a7b64ac4889c622349869ea21af72c6ea2b3111fd259687bb1c18a7d249324395a38b24e933e0253))
(b 163
(k 0x1110fa329be568fe588a62235d1bc5733c2f4dc841367d8885e509630d01a55a38bde420e35d42e6683b8c3291223e89718e23799e0892494238b24ad1cca48fe3d9d2c7344c52996301)
(k 0x9696a85c5d5f405134950748cf751c4b58e8087b7194238ca11f441d429b3d58a58cbc638fab1962142c97a9111fccf7185335d6333e0208999937113d52541d0d0673d9630121d6b1f)))
(b 87
(b 167
(k 0x17b81b24df1425abd4fb2cc0dead64c044448b4be4296a025084fc863ec70bdc0d2f515237b90367a02e3)
(k 0x4049102dbd448dee7ac050d4949b3a4915a98f1f22213788a9a86ad5c67da0e5582677b33ad4ab23e91b1d311925380c0ca1))
(b 167
(k 0x5d87a6c0a6a19691f284b1049878fa32a0650c84248ba87cb536c93ecb310147cca4c90a298428ecfa58897a7c8b3892a50b1cd1)
(k 0xdf1236498e58a5f0f51d3715674c0c1958efb086aad012c4e348e0623ec73d47d2c5f6292c72c46509aaad925c871c768663a6e1ef7))))))
(b 98
(b 112
(b 162
(k 0x9d6a6fa5e858838df1f4450b448249f5117d83ecd491669ac06583c0c91449422757b43cfb42c7f194fa2149133d9a53)
(k 0x16346455e5e8ba3ea19226ea1ee903ea2606a109791c7b81a1edf065349be50bd4cd))
(b 117
(k 0x1a50145c22b7b26e3e5088bdbd2f96c2d0712d3f8b625a5d22d112650780c3c16c532460287a2271936cf25a4442229b2462a809072f7d84462aaea6c5862a4199ea0a62a3cb61ee9)
(b 162
(b 121
(k 0x40d0b23b1c2ac8250a0c818fa87832ab45b4196a9d11f56829c7c8b16d1111e065a826a672db1c4766a240ba898f94213aad3a41511c7f19cab4760648847d5a9d4447f878ab19d3d5951122d9a6b)
(k 0x42c1fcfa115449f6067d9ca87b1cab374ad3dcd10ad8788eb750322d0f749ee7dad4cd))
(b 137
(k 0x12d4563ee93ed0d3d4e3244f733ccd)
(b 157
(k 0x11f7a9a5033ed0f26d0d38c85020c7cf54bd9226e1e869f6c7)
(b 167
(k 0x969f50f2d40a715568879ac651658e3eb24db33c1be509eaad64814d16c91f58e42a2443cfa889c68f896b7c21f417a8288d45d266425092f3350f2865ac7649b67f)
(k 0x54e0664936e9022d92bdaa71557606919a2559aec720648432af71541c52c3d454b4d763a74e3)))))))
(b 110
(b 162
(b 179
(k 0x5b43adc103449159e4e9c63f854d6efb7ba167d07a449f6559bab502d9ad5a37946468fa4390608b718fd12558339c6cd2049d42cfec9)
(b 163
(k 0x9d33c48d9e5595cb545448dbe6499e7b9f66e8fe5aa350b)
(k 0x6488a7fcbc8d2d42b9fe0d644aac734565e33cff859f6cd2845253a979026b99e5aa2a2d455906c9454cf2b80cd63c8cfe5aa2a18b24cf4696f0f)))
(k 0x429726f2067ba3e9789e8ea5a8598e890855aa1e588c9639429d08e99eb937d45484d6419c696b7437e06179ea29adc8590f08d4e90f85b24df1cd8e5b90a5c9427f))
(k 0x9d4d98a5888f9366960844a8e021d29b2c4894b99a6381d2c12e536859125898e6f90b66c850d3ec4bd9a4198a11f11469284b142d563c916cd315927e9ee6bc04fee5)))))),
(b 179
(b 74
(b 162
(b 87
(b 181
(k 0x14d4fc2cab3dc9319e5595e49966a6ccc5a966439271d15198ab22fa7a9ca32b7)
(b 199
(k 0x21d524f96eff464d30a97fa6ea5a56a98daaf27415f49a6952e52360daff276c690aaea5af695aa7090ef4f893548dac9)
(b 217
(k 0x13152c6926aa5b944e6cea49ee8ea56a691b58e6aff042678e28ea440928d4f92615f315493ac908a24952b5)
(b 187
(k 0x394af1b4ccafa9aa92a5a56a9bfc3f9025491536b244297291)
(k 0x152ffbacd4fd09dac8db090e23f84eb24ff2d53334c49956e5ac8baa66e534cb59abdd4b0a9439928c9a68a95e244ab1fd598496b53)))))
(b 159
(k 0x11aaf29a3fa7cb72d4ab24c16d3e5a926558875492b590b74f92b230a4a54be4096aa322a4987757a469590e22aa35b95691)
(b 111
(k 0x135164814b4a324451caf46956509524e9470d152489464e9942766e50906428e2579566791a2352677)
(b 103
(k 0x5590e83394af10e0fea157a32368a8a5b351b47f6494ca3)
(b 167
(k 0x19277095abc25212cc2bd2a5193a714bc969669089dd6612a1)
(k 0x12d9aa846548c772740e2c12753e304952ac4253e9d2ccb72c95f470714f96e559664190e579264290f3048334cc92cd3a32491274899724e9a4851b4aca5e518e69a9654337))))))
(b 168
(b 166
(k 0x2eaa2deca109a4e8a4a9ac129a9d5151b50d7c6256572a7e9889f28d472be9b1912db2ae22eb476851548d2da491d27ec26858f36ca351e9b43)
(b 178
(k 0x26d728942c85a84c1)
(k 0x59d235251713b8cd95615c55351caf15fa39f65f4e5919ff453f42cafb3f6beb88b8acab0dec145525276777d7e2eba9532d1426d95e2ccfb28d1333d212f857bec9d25ca1698b3c5cff8c98f4d)))
(b 174
(b 159
(k 0x136b92ac872dc9f34c8524c2d96a519725ba9a5f31c6d93660a4269cbc57e467496f45)
(b 166
(k 0x8c94c893a5226b13d48a465a8b551956969b677091505d2a1b024f51da49455f58d5d5418ca429b)
(k 0x13596a429b30f2f52c534a9b592d8baa6afa468ea9625b415252300f6d77ba8a72a28af97367306c31d46536ff44d3d1925a952969a6fd)))
(b 180
(k 0x1ca9b464b529a72a1e8ba5e9696aa3a830b0a2b9536fb06dc6506578fe4399e5996e4bb1a969ca2b343464147c6d663274a92e55853709)
(b 186
(k 0x3ec91464a12549310955a1e8c9de499f68347418d3fe6ab1bbe322b35f3a61291a6cc7)
(k 0x5d66a8ba8e91a724dcff42e3a63a7a9b46cfb0a1c3d1baca9236972a3a468cc24fd29a87a16535fa9ca7a7d88da7cc093687abe12d3))))))
(b 60
(b 162
(b 106
(b 87
(k 0x12f545474d5230ee779ca3992691cf4329de7ea46858e65b96c8493e7b95259884914a943926ab)
(k 0x27ca11fc87214950872d90a55c2d3d24c0ff3d16d224a965122b5a473d16d1a4396655bec85a7aa8956a9))
(b 86
(k 0xbaa4495274a920d47564a124cc71fcb311c2b3352cd42183473ec7b91a64a250b1fd3e4996c44a6a212891a48119c924294225e593ed222be648851d2d952ab)
(b 98
(b 126
(k 0x918aba4430acac9fc7322ab09354853b476a28694d396b25b)
(b 146
(k 0x84a26428cb3d314d4ab2336504d6ba8942cfb51d9e55d64485d2242f74d5474bcc91128d2d833b0477678ff51)
(k 0x262fb26e8c9127d867cdcab4548984a44a942c216cf305023f90a4891a069aba0d522468d4c55510d91a628ac2512c9)))
(k 0xbe8d7d93a509723490233992b12245665e2d93a216d35096e8ca4c951cc83039a248d728ae25926ab2a44ad12b3))))
(b 174
(k 0x17db628421a448516cee33ac4425caab2a427a6c3f5561fa3a589422f844aac93274b172a1cb71367f91a48a1e86a4645d2f48cb77d9522c71913db0a4298a455d48e129f)
(b 168
(b 106
(k 0x4ed5145cfd5350922445c9a4f92648942449fa5b0ee43926ab09530ac644942588c3a34b12849b29)
(k 0xa15d556499dc5f072d4529325624e952849fd4d14324d56548922fa324a45b2ad42870fe5ca3284a46b305b60a164994d554a6c2547476860d3a6a3a5b16572a3aaaca4cfa891d55565636329f))
(b 180
(k 0x3dd1744cef2bd2d4d5192a28ca6b0b036a0d5d4f9ca3f95f09)
(b 186
(k 0x216b34195e638ef193ec948afd44979f71742d6254906fd15955942a19d211ab12ac875796709)
(k 0x2369ed45094951d4e51904a66e44d7531849dec7044abdfa85a129e8acc650944d313a61e22eaf42dde11a92a12af27df6d3))))))
(b 162
(b 86
(k 0xb6b32bc2c8eea12a4368d65098e3b85365b2f2cca144aac08e454493a368be469022045941952a3)
(k 0xfe4e9ca9305087649b94ee398ceab17c952a41265572a122f8fe1030b11a49a24a12d5a641a8c5496a2facc1c51a428774a9464996a08eab2dc7b28c931264696d12af))
(b 168
(b 106
(k 0x91a25172a4fb2d49b1f65a9fe85a528b9c45496a44cac7794287)
(b 146
(k 0x24cee44942ab0a13f8ee4ba469b17cd304697d26608a1d7d42a3)
(k 0xff50a8c549928485097d0e7f2d49b0a3d0e121f74391a2e8c85aa4cb328c2854691a1ebf2d2a6afa8e60942136a92d52351e131d)))
(b 159
(k 0xa31fc3b936549466998f2d136449265a90a4a9524bb94b31458496a448ee699faaf)
(b 174
(k 0x35aac0f6a12054649b4c44a466d9fa779fe859dc968a34b51d849353952f4ee169b)
(k 0x8993685b4cc710957884a250b3fda69e96b1b475390af849ca8e94542454c75370f14726e3254a2e898b33bcd37e98e10e832bc85a6cb384cb4136e59a872a6c8325cac9fcdb849df21)))))))
(b 186
(b 74
(b 167
(b 96
(k 0x27741b382bf49b3bbe6a8ec55711429d8a160c349ff714ee6a91c35594842c35f57a928aaf690c2439ab2518c1ae2accd5174bdff19)
(b 100
(k 0x93151435f68499e8b9dc0a92bc056a689b683)
(k 0x1422fbfcc7039cd4ad699fe4e99e5a91533d5293087224d331e022f8ee8482ccff013f5234252aaf1097f95e6495267836a4c89215093f50d3b96a2b29895301638c9152ff3446d1a47f36d06ab)))
(b 159
(b 161
(k 0x74a03094bd0f45c77c5439d4d91b1eb5ae30d)
(b 188
(k 0x36d12ab0fd8da1290a1aaf1098095e74a1ea3)
(b 197
(k 0x74a4709394ef3f44ed465596a54c5457e76a388aa9255916470d)
(k 0x44e027957c8aa2684d240ee9162c83519a6638e92bcb94d9527b2a68ba7689b3a2468a9fb9d9e8afc5d232052fa489db94fd2bc44e9687bbc57e7aa4a2b232d6ce8d))))
(b 171
(b 166
(k 0xa9b4a2b6756d374f49bb442a557310b0a1b8f6ba42147b4a6d5343)
(k 0x2cea2aa6a7a8f352331756c2d5269b85ac668ea0a5e232938bab228f0d0a8dae3aa0a2eaca5ea3a329b54bfd2119597afaa9ae2262a98e96150cd15651353d379a846acf5f3264701))
(b 175
(k 0x137494c4afa63132cc57d5e599464e8af5a95691d9cb3a5e9ebf450a1a2f9a65251b434af5053641a430931c46d46559a626a8cd9d2f3a5094753663952ff)
(k 0x20323046b4dfa8989bc4d3b48e02649524da3a8a92f4dcc94652314d8ea334721428f1d95aa5fee7)))))
(b 167
(b 96
(k 0x10d15c77454af4645f34c7b4948ea1a90ab28c9463fd5950a1cb3)
(b 106
(k 0x21a7f28cc508980aac435a6932cc2f2775458d31e0290a1c7b)
(b 110
(k 0x16d4650bfcab)
(k 0x324eead2847f14224c552247f1ccd112f77b6ceeab254a917c23315544831fda607ed3464ff4245f33c33c7eb51138a99ee53ba8c0a1449dc89a468ec0556698a112f4ee2a679dd01544835192a87))))
(b 159
(b 106
(k 0x2ad3709485133fc4ee363da1e89c045584daad6d21d1a9d9fe948f70d)
(k 0x69ab472844b1c7743966919b6ab1d205f8aa4c813b9663f9062d50d3fd0f4bcafc8d1380a8ca898e2ac7b204ee0dca3749669b))
(b 171
(k 0x21d37354a423aa9a98f2cba5e4562e2871d4bd75a3bfc28747d7850abc87349313a489a7aaf1465990e55d0ece40c241475f848e565d4f55e6a29e7991a5e50cab4c5234768f01)
(k 0x28e03231473bd23435fa89897c4d23474c951e025493612f46ecea7a24792a5fee723257a460d29b44cafaf88334d237e857c8cc73a417289a8546918ff5f8492f45428546a3c6d7b4fdff17)))))
(b 159
(b 162
(k 0x13151c54872a4af4ad1b1264f82fc5546b509f3c90a5592642d2b23)
(k 0x91c254d394e9544fd4c539143526469ba7298923a6c34c70e5a2a7a74a9a6d884abd6b2109f50cda849a65a84da4c8534cc791a6209b72d0db715))
(b 167
(b 162
(k 0x212a117c6920d2312632942c931c4362684b4c33e3289a1a54b9417d464e9664f952b5)
(k 0x9f119849fa82b4d1d544c714563565579b636d192bcd3a693672a3b0d09f82946a4a6a2329f4d536a8a6315))
(b 175
(k 0x27ad3514919b63b9a7153f45f4db48e420ee4dae436d363b947434fce98ac24c73bc29b1934a6a4766e1ca7751646123a2c64535b691d0e130d)
(k 0x11b425151054fe268d9fa919de2bd2336ce58684dcf3193152b47515434c9077a8c8ca980b9cb5))))))⟩⟩,
⟨⟨(b 99
(b 162
(b 185
(b 132
(k 0x8f9848b52b0ca90613f8e63189f2651f388de3aabce9)
(k 0x1863e268eac30f6438423aa743d51e40a120eb092cd860e6b3204a721d3b2d08154a24518fe78a120e71f3c4810e928932409fe9a9a8388ff113b5614c4753d5871b))
(b 205
(k 0x1314cb0c8111fa68e63aad2ad8b92cca99183fe2287a3e7f29d872d11f4095e3a81a49a3a9fc9361c340fe8124a2447d2f438ae23e711a5867ca421fc73445234a48559952d5)
(b 215
(b 132
(k 0x4f9a43fa8a0ae7f47d212a66aaf11b2bd0f388fe91b0cf9047e6a6157a529194a428e6b3)
(k 0x18735535294642b3495ae3e87a96a1a669dab61fe472d14d4258651a429aa4678a530d069578e6535354783f8ea5191eaf1cc579a42121d3a5352f4244c6b27acd5871b))
(b 95
(k 0x3fcd519445094cd210f5b798f186a6a12249d242dbc84d7e9290c6c49a6a98a4207f59d25216aa471f0acb554d8f9728ca2284876b0cb3445099a857a3e432f)
(k 0x4bc4d5aa96c3da34a519484152699aa1e0fe979cd214245789e849d335c7c6c1ecb34e90224c9d618af14957d8d734ed4352d212cdab1f08a24f112250d4eca4b471b288d5408a6a74818fa1523)))))
(b 166
(b 177
(b 195
(k 0xab1ccc30e9579e2589b29d0eda0a7a9ca921d29d3b5392243d53a492666e29e427f)
(k 0x4ac1c69290874abcb3b39ea1ed3521c8195a2278a749903ac4656b39323994e0ea22a1469264feab075958feb394ec3))
(k 0x1fd572107aa25568689b61a3e98c4496895aad4d54d2f14d4ecfe1e94a3ecb1435249d38e3e619eaed))
(b 154
(b 177
(k 0x713fc204d5879ea7fcad0d214990b394a324f461bb48152e1b3f)
(k 0xd51369f93d13a34aa4c34bdab0f10f6aa5a9396697c44ff3b4536ce94902888716a98614d619cc9d4d4264c2269124ea6a54c8d1176c3519))
(b 158
(k 0x287232bd0518604eb2ecea92ccc39aa429e95eacc3d194a43a5299187aaa48f2acaf9a84dcd53b535871b40c3556665936558958e6a9aa4b33b5214793d2cc9b6190f46d0d484690ea712655f11)
(k 0x2a69aa96a6a5e88c14e307f49ce9829da7a859d0491a0b354f52986b2c9f9fe749ea8799671a0682b4c534a7819864b5033b52114d8da5a61bd622d9)))))
(b 95
(b 179
(b 162
(b 118
(k 0x4f90e5310c8b28c631cc57a22218c6399fc192711854a9320c0e69321c9d27c7f28c22c7f388c63e8e6af9e861418b6d5)
(b 132
(k 0xe927cbf0713f8fa18c3e9fc5b4a4a4ab29a9c50eaf03fa54564827d07a378b6949c55eb3)
(b 97
(k 0x57c24a33a47f1da30967272058714e598fe51a1a5907f2ce12399165886321d2f214730fa7f2cd5e4115e3f9b2a691e0e63fd356671)
(k 0xca7d9ac9328c10e2dabcca4294636902a7039b662274a129a8a4c25594d6167f))))
(b 166
(k 0x39cfd0b30d1114d9f90b909da968af26a88986579041a53e6195e718da1a9d3ec8d956a6a2240a6285986a703bccdc6274ab90a8a96a1a7d8f72fce950d0d4867e504e309b38edaacc851185a627f)
(k 0x4d52e7b9f669986ed1870d354e92367d88f3ed21889eef9)))
(b 187
(b 162
(b 118
(k 0x95a13114641c66a3f8eaa6926539071b)
(b 132
(k 0x7b8239c66a958b637866a5abcf13b47b)
(k 0x7da36d948c5994e438e2959128105d7d89aabc7322cf58da3c14f634d55990c2c908e29392129d3549d1291844cd47b1d42be6aad94e411b4810bf9a9c6369d)))
(k 0x1b3237ac443d52e619a6515e282c2cf746c7a829a7b95a329bacea49ee9d29ced0f14e9db3f8da6296a167d8f742c16357a253f8594e7f4464309))
(b 172
k0
(b 195
(b 166
(k 0xfe0feaf3652d5f58d4d61653c85394aced0814f986538c21c6389d29d29d5e17e9d2c5e23a54138c2fd5f494e4366db213fc6cfb)
(k 0x1295352d091acdda589aaf10a6b664294a5a6191b2cced78c2cfb))
(k 0x28d193c52b424e276a667b9f60fe80904fb23c3fcd4f14ac11ef18581fcaf9aa750b8494d4252922ca93a4f128c2bd52439665fcd602718da4f5f)))))
(b 103
(b 185
(b 171
(b 132
(k 0x445669a95f014b44d51e0e69d174a58892e91be413a5150ce21c833d54973e42ed0d02f1)
(k 0x47a4d232ac2b8e22287255b2ca72020d45d3c59653a04222451c6124d511205237c8a69fd234d6020e451205e29d))
(b 162
(k 0xa6a6b1b2421e35550ca74c49d366229ad3c0bb5b4451e2238d4d53a918b322335595456a94b425352ccbb29d032f0fe98902848b639a6a15e7f177114e865919464d49eacb1148d2928dab1f)
(k 0x1b23551f535f2bfa6a969fe97c44409ea888a6a5f1b4e94e76a630941527)))
(b 205
(b 75
(k 0x23e7dc45214bc8156c1b230c7d2f2248180a1a4bcc413e81174693de1e9d819602f7294fb4363ed5)
(b 83
(k 0x365f644a1311414d52227fa468fc050d0a529cd9889463f87f0bd412e8b70f)
(b 67
(k 0x10193d3d194350911176a1214a5b80c7c1aaf92cd3525d4a3fa126c9730f23e225211271f809ea7f9f28ca1a8484d51e4bb547f3649329c9b87824df30f364ed2241a51f478fa44c06465d)
(k 0x2fe7d0d54f0fb43d097b87291c7c8911147d1e329f284a1e51))))
(b 75
(b 190
(b 167
(k 0x1fcbb3b44be422671146d2f7aa32d92cccb3550d08b2d8fe0fe9f1ec6f2cd5b57947010565da3fc6d194b6be9781a666afae7675ed790572e8d2acaf7433661ef1)
(b 132
(k 0xb395f59af9ee58d553dc4b50d931fd2d8fc050d286a58a2978aba9697ae78f5ed02485a3a7a3e3275f52d7b50c351f45d116cf0f)
(k 0x11b11f80a0a7aa420f9add7d1f8da3c56e363592644a040695a6c698a76a1b3e99c063e15e848ff593d4813c52f4463682a1a2635f5ed43212658fe789a61e9d)))
(b 180
(k 0x10184a74d529a14387a3e59c2e12749aa7f09d3e4d98fa1e97817cfed985c44a3)
(k 0x59d647f3644b51f85a6211b859ec7aa04b33fc24f928c3666240a9e3565e15e98c063e85c441ab2987a5a8ca1a9d9fef1)))
(b 85
(k 0x202d52752142c1fd11809e284a1613aaf426422363da766a5104ec6e127f9d27da1a6584ec453142c20cd56728e027cc7c8f8b62371f42d573ee22519e207f3484c4150c9d47c294be6a81)
(b 65
(b 190
(b 83
(k 0x266890d31b5ec09bb5d0c7d85abe30a9e97c3d1f)
(k 0x486168d8a230cbc426deb387f3b56780c7d7b55c2cecb91a36559ee0fabd8ff6d5054355daa2867d5ac79145571e284dec3d51e23926358a6539433e92a28d9e170f))
(b 180
(k 0x7fa0c2cf543c2cf2387a3ef906ac463e40ace91af7010813f887a5e7f2261709)
(k 0x96c2d09435191452759c109a69fe02a0acf1f5ec445b229b014b5410f585c24fe216f13e498917095059625a972b2f9204b3505ab0f)))
(k 0x1eb2346c510d230a371f3e4f143434941424f116bab91e558a8bd54166d772acd222cd40d3019a9f26c94e22c8cc30f))))))
(b 87
(b 195
(k 0x3c5034644f4ed9aa3278c2ce9076a6e6a78c34fb09d908810bf289027893e6c8e252a763615f212fc1367f90ae4c927cf129ca5859db09)
(b 163
(b 113
(k 0x9a9e23fa125d1244455680a1685)
(k 0x29c217354ae02af20426f091c899c05270bb2bc724fc850a2429f0e4999a481388809452713f212ac81959da9d54c2bcfb4850b809da78885c852b4dd532ae12a5))
(b 187
(k 0x25cab294c91014ea1615e9d909c48494a5d97255880c6d0942e6a14a9d2ac53e670b35642850808e3114654a8495664d4c08dabca29d20612789fe828713240bf38d8ca2a7a748180a472b)
(k 0x26dea809da15ef942c9f25ca734cd9909f74f))))
(b 97
(b 195
(k 0x8cbc52d3652138d033b461a06f93a476a4269c343fa36658fa5283fc85663a54e769e2171a1ad6cfb0638c6d2f27d7709)
(b 185
(k 0x13d87a42f934c7f4bd03088ace1ef13b43c54a21f11599965388fc44f527d7709073599aa53921424872cc7f5d94701)
(b 75
(k 0x84a7c9707387a06849114263e38d013549b46e6a203091fe42b314387a36223018f823c6d0d5ec9b0979ea130f9a9091fce925e42bb)
(k 0x48439286a4a424b6130f60c424fe46d1f5d946788b34bd1f3b49b1066a1769b1aca71064285))))
(b 113
(b 195
(k 0x1214d94f0930d1938d0d3e4932127ab2c81986868fe1fe1274bb4a3)
(k 0x217874d521121a1a5f0f40424d365594f1b101879da3b543126177b11fa184daae7d84e5e65901486161378f61cfb4846514e413c4298da148fa227a8abc8d1f80859b2c9326c404ae6ccbe1f53))
(k 0x32d01889921117ca9d167686596d034b846d968540ced4fc978488dacd3f7894609b54e22a71c47c838c7d1943e0278a369f9367a9f6d50a99c63e8d838c6ce33d53355e56bd909434f19fbb586a5))))))),
(b 106
(b 172
(b 110
(b 111
(k 0x49d5527e6e89bcc2ae6e4fc0c8d0ab3551a4f93a4591f0f48c1de8aa6a6a5583ba74a927daa90c7cff)
(b 95
(k 0x5dd3a73cdd2748c8d354fb2f448cc2bb93a6ac7c2ab7755a7a6a9f70f)
(k 0x5cd3a738f337324ff49cab48d0f3ec225f63ed56398e2bd05555b232985e94c7143d5643c7f48c9f6a8fb43d3740c48d571f3fd1ea9)))
(b 102
(k 0xab9e69ba3e879f69912343cbb394d1abaa424ef367a42899f687ad491113799ce63922909129d15547a1e6893d555355956b03065989235693a5a9ca89a421fc914c8879fde643d2106d47beda2c5)
(b 190
(k 0x72b148d2d462c0ce71558f931878ce2c71f9bcf43963e1e4990ceb5344c52f66e739ff211275aa6e73a06a598b132061aa4295b035bc912f4d19b98a729fe19c7f5c4bb3254522d3d879cea9)
(b 198
(b 78
(k 0x43cb552cbd314e70afcc5e68fc4d3723291a1e2653743d6acf2320e2b56a97a86832cb662e0646fb)
(k 0x48d1f43d373cc2d5e6cf3142ee1e79a6e86cf423cd591a1e9bbec939ce4654b43d8348d529b98a24f1939cc54de2619289089bda1e55ad59e48cb5244bd1c4c54ddf657))
(b 206
(b 78
(k 0x1e7312063f98b27044cc52779a0613779a3f814ed0d5ab3d2316a87aee8da467398a9bcf49b85de1fb114e62479a1918991c53732daafb)
(k 0x5acdc4de0639d033164f4b3cc7110d5a9ce54b3c9da6e1ab0393a1afb2368cae286cf45a84caecb56a98a559ce5e9fe72a4721))
(k 0x93a7b193fd23))))))
(b 190
(b 119
(k 0x1131c42acfe3d9a2992a4729123296a112ab48e264e952e315a9895225e994e9212a5a25aa9c72889a42ab449526394e5684c626472a4c71c4e532823c4d6a8b)
(b 111
(b 163
(k 0x11d06954c3d23292b3034d1e1e9b9379893f132772122659a431f)
(k 0x9dc855f52cafc4d1d2f45264e0ca38b8ca7548712b4a7374471674393b4927e270f023b567610ed51dd664485988ee329cbb0f53987d1c50e4f91648b55520c2d527c4fa74892f49148e271f))
(b 103
(b 171
(k 0x532550d29c9d3447131c47d3a9188e729a2ad23e639161324715c8716c5d3eb54bb)
(k 0xe2bb194aa9eac9ad26892f91d5c1eac72763e91a3ae7434d523ea5957225631572398e3493ed549e6e6882dcfb514846555d0d2eca731e4703))
(b 115
(k 0x39497a1f232ac2630348d124295a4c92a22ce54ece338cdcd11218fa5e8d9a28796612a992264757)
(k 0x389cab9448d21aac93950f44cb327532f324659a42898e272a3e1373263e59a755b48d12226711947348c1673763a7532e7)))))
(b 178
(b 163
(k 0x11943d4537374b352c0b77598a9ab2a1ae3044cbd4baaa4a98847224b39bd24d3)
(b 179
(k 0x39cb348c690a2c8e5e59a927999e6aa628949c1fd315593aa69a26a92228aaecbccf5ed672ce46a915191aea929666794615143c8e26b5)
(b 155
(k 0x9ba653b524ab5149143cd316648ad531)
(k 0x24215c9d4c4d148e5e69b1423d552d50e9b9baa2966167674941fd532fa4c3c26676449c62653728ce3a6821e6ea4a65a22ca8ccbd5144d3b33cb348646e7))))
(b 202
(b 179
(b 180
(k 0x324d522dca8702da1c9149c8bbab2a5389da1eca67c6449de64897a5a8912260755)
(b 176
(k 0xbdb1a8a93a2418d4eba90ea297a991579ea4e2da8a48ad49daaab1b2a59a92a2843c0c912d6eaa913293a8a24eb52ed2227a6559d492c606fb)
(k 0x4dd67495552308948818e999795245dd5452d50e91847a254f31)))
(b 163
(k 0x13b93cdd134f491a2698a932108b38ecec596a689a622ce34ec8718eaa98863aa491262c511a31ad418d2254b454f19)
(b 155
(k 0x15544ca2a6272a9269c6c53aab2105e8f33b4dd3151afa978c5a25554c4693168e12f44d9d474dd2718d2319)
(b 147
(k 0x127a1c35494cd374bd3d41436a7a9ba8aa1a8e2a5139182454e6890e4e24757245474dc11abb48a8e51d9e7719)
(k 0x8caa521488439129938cd31225d95a54912a797b1421ad393853a93318d8e590a0a1332f0c55393e914c4dd8c862932912f5314ee46fb)))))
(b 214
(b 181
(k 0x4bd255450d5142a59e48a7ab39325ea26979678198b191ce67a5f21)
(k 0x4de7689a8f214950d0992759e68a4e489f65a98a5ec6448556689226a89133d6a72c7c08953c866e1135b08dc2912b527e3303))
(b 220
(k 0x2cdc6e73ec73a464e9e6994c43968e98a5e47d0f38e46a914591a4a519f6389e6b5)
(k 0x81e153b276819e67dd549daaa8fa062aa9d48cfb53c8481a3e97a1e549f7311473ed0f8c9478f8992d4fb5752f43e47450999da066e91208997c863f25)))))))
(b 124
(b 111
(b 102
(k 0x5ce464514623311428226228128eae48d3b1f15546c9d44c7988a76f322248d555f519ab818a65434ec3c47e323491a26e79798aa9e4549a48d56854c6431185a303)
(b 110
(k 0x11346d273ed0f40c40e3287a46e33fd1d087c64f3a188b01faf9dc9ca067d9568faa9ff110774e91223b5551571576468da428c893a3689a6822a245646e9d28ed31f)
(k 0x23f474448f956a2a4a4593a499dc47e4a568ee498919dcf340d3acb02326744c7d52498ee23e3ba4c752352540d3a0925e8b6429dc3d99d32bb)))
(b 146
(k 0x5da64ab3ecb94944e9564ca4a649463c9125c847cee811e4994955ae72327da4a878bb176a2aca919928f8fa22a911948d31485114fa4a28a494a324c7facaeb1f23f114ed13464eebd)
(k 0x29c2a4ce53966e72f42a55a0898f95a54933450bd47cee448ab4c953554f827d5b112f51f09ba750281a2420622878fa389129ba5e5e848e334d8fa0655aa4246778f95223c9d2ad0d79a6566c9)))
(b 112
(b 102
(b 111
(k 0x466be810a9229628c90e6b93a48c7cc50a99a922888ce2a9ae4ec3c8ca6af30fbc2a320be79043a9c64635548b034cdea67d99eb22a66b03)
(k 0x224a97fb9d031a2c53ecf32223454939cf32b4792a4fb4455387aca3ecc5345112b29d23c4393a7998a7dd963291))
(b 172
(k 0x39d352aa2accb21e9a90f3ceaa819f69f33ad4913240b53ceca5ea7e3218248a7c5e91ab5316aa659dc08955bfdceb3)
(b 179
(b 111
(k 0x9d0ce4693abb22caa8ee8ca3a22e6a9f131ba996aa93e929161126f304479a84908cd65135da426f3549f22eca87)
(k 0x3053e599f6246b3449a2e713e22d0e44a4e819f6911fe2984c512c93d4874f864a2566bd2ca9a83eaccbb2f5651a5ea929220b2c65766f0bb23cde45c3d0ea9))
(k 0x176f517a79a6a81ad4b323a6596a22681ad4f5475233ee767d08ca767a99c11d575aa1d3e928ee324f5475668b))))
(b 100
(b 115
(b 126
(k 0xa6a0d574f4fb044c7c1a1197da374d4189ed352315c81234fba8a2d05)
(k 0x236a6ad51d33d550f3242d5327f88f351fe246e347d1d64a227d844dd50d46c4d53f0f3fcfb50c44906408ef1f5aacc0b4c4e3e889c7351fcfb3b8bea6962e5))
(b 121
(k 0x8973acd1308744932799ce5495b1f14987a46898c12a5032244e95259ad63f353145996aa49a6459126293271c74598891dd355a95a489ce6295311)
(k 0x1525390f0f464fb2cc2ce3e286a77d8b387a4a8ea6a72ad4ff)))
(b 172
(b 121
(k 0x24e7732c72a8a5e9351fcee9f1564497a54829d352345814d034d2a4ab22444af50305f8691e3bad4e6b3)
(b 115
(b 146
(k 0x3bd557522c932a4ad0eaaa8eebb)
(k 0x9c95d355a9cc1f7191dd221dc8b08cc7cfba297755d373ccfb486aa6740d6a9f08d1dc711e4a92149d4648da2c8910f47cce8ea9a7991b9b95281a6a735a8feb3))
(k 0x3954ec52747340cfb27cff31c992b4b309f819352eca72ce3e0b3a9a7d352b49329e1eb5)))
(b 178
(b 115
(b 126
(k 0x16a598ff1f524d1)
(k 0x3d45a854d545565e8ca8a878f9cc9905556b7748d354c4474651616aa299d232a45a8af3540c7f3981fca71f2d411cb656a2d0e9f2c421d162468927c9d2654d398b61131f3cd3540d6ab3))
(k 0x5aa1e73314818a4ad4b3458fe4c93e22499262599563faa4d51164f8835991e69956b52c63ec9))
(b 115
(k 0x5ac7d0f1cd1b3fc15223cc63e73bd48da9a2aea6c7cf340d6a91acc3b82b58e9f1dc11d3e898fb944fa4672a1e6289ba269f2b459c0d6ad3)
(k 0x6296a599ab0f39444d3293a1e8183d53e81c7c6ac3ccb5489193f0f34c355964c8e259840acd5b1f5a98ac9))))))))⟩,
⟨(b 121
(b 179
(b 110
(b 95
(k 0x33ad4eea303baf56a5b3dc2d4ee3895a47a74cd1026685d17c611b57a89)
(k 0x2b422cc146946308d64790a56837bbc611cd2d234514ead4cd0b54597a468fa3699a1745f64466c8cd320c2faf5468908d419965890e4d48b21cd6578569848f4b53a2467320ca32bd12a9))
(b 126
(k 0xb5264b12ac1255e7393a4497a5193255a3422d6a65808b4d308fa55ad4890b2a1cee38a5a44a648d39d46c1)
(b 106
(b 190
(k 0x2d51a10e5b54a7ad52ac6f33c40d128999e8584699c8b24cad03ed464655a1d529394c3896a81932439565ea2677)
(k 0x119299626f535495e4472ad2d02f56a7746a5e25ed54c9567385b11d592ad53550935e99e548b68183ead4992a55725))
(b 122
(k 0x11f2567ab4f33049d0c193a16a1040cd2469dd3a56892c8c3bcd5032448719d26b5039c551e51962298de9a91611e5b4b46911c2b696238a689aeaacd950ea9)
(k 0x28cb12ac6716a58926163595584eaaca3226aa2acc1284ad22c939a9dc42d564c8baaad654d56a2cab15491287)))))
(b 167
(k 0x5251d4b42be3234a6691a5e226a12d4bd224993366a196a94bc2a57a66acccf96d9c4b52760a324d59e91891b9d352f5524652d48d3559d0d2517b438ee5e982277754bd0369a4731)
(b 183
(b 89
(k 0x135394acc653b444b31625595e59cb4466b296a6ab2a2a2ce22e722259a330348c39556cd)
(k 0x44b9c913152333419735a4ab28c99a88a46819a49a95e55a4669cc4978a348d0d2456573a2a83a224c96a25ac12cde743))
(b 163
(k 0x13b8ca462cd234d6ae97a568d2468e8892be336734c43a4a69aae65cc4c50a94595a5196243a46475114f50d4cd2548ccf579a6276a955d2341ccd2f46695e46a256755)
(b 155
(k 0xcf1873ea2aab8b388ad4cd3144b58a8caae59a2a9a859a64ab88cbca5a32aba7a8aa3a97a2295855da7494d5119899b13)
(k 0x46a24e52644c62691a2a9da5a88a0ec5286aba22778bb8d246a62a1aa455632a1a635791b9cb5))))))
(b 115
(b 126
(b 179
(b 110
(k 0x89a59848526455d3244c8c9d3dc0c35f5185b1bcbb1dd3a7b95eb5)
(k 0x21c7f234b52b49911a7b95a4392a4cac4a122c1be9a2aa463b90a3980a6fb2ba34991bcfeaf02d542c1309ee4091a3f8536d6c11fc5aced32a3))
(b 95
(k 0x1f71b0d27dd1c89a163f9764e9661231b7d9cf5f0fb73967230fb48a3a91a1689a2b2f0899fcbb7985d9fcb385859c2d2373a2a245251fd23455f73b)
(k 0x4ec650b44d2f454fb04a9fc8daf9f6af13b7d851d2e162cca320cbb9792f3ec2c5f659c6d2312b0b37cb411a57a888e2347f0450625e73d44471ce8d096c64eaaaa4afb57a2a1048d48cb5275668b)))
(b 106
(b 110
(k 0x5e63e8942d1b10b2565a9196a11a7328d4d4497c469ea8f8aa8889dbcd5f3ed0b47e5a47d6a22c3b2645121abcb9e4677)
(b 78
(b 159
(k 0x11347d2f12f57e931944457f069da2268a3f2d11fcaabe5ba7723)
(k 0xa3c653b1fd1128e958fee71c4aaa470313255cb52251a38c7d0b13ba2a4a9aa3e91a071311a3f916488236462ac7d11448554ff5f44d332f))
(b 86
(b 114
(k 0x3ab94448fe9928a7994748d3b7d88d1ec9197cb41ee89baa6a0fe531865f1f)
(k 0x11f96a8b7948d3522cb11bc9a854a1b2d4753542d1b48ef292a32152891fc2251a3fa76184895496ea24bca948d5653))
(b 182
(k 0x2f9568b28c7b1fcb116c3faec23eab1234c94cdd3f8791c4754982d63ef548d1647)
(k 0x246e744c8b3cd1124688cbc246bb96916fb25e54a168f8fe8988da3e91cb50b44d3d2d50d2164f4bb8fbd48f35)))))
(b 146
(b 86
(k 0x227654d42a576994942cb3b7da5e153431ee172d22c14cbb5f4372d8ab3fa32458a99289d3047310cab22c932c4a3b28225572f28ca122e6b1f)
(k 0x9aaac3991a2b92a569322b5261b93a58922bb17c8b28ca289dcd5331fde6929ee4465e24b3b4652f7d849c956750e164ecab3dca122c2ed6251926509172512397cd63e77))
(b 110
(k 0x892a4c31f264235e685a46246892749951e3e7314d8ca864edf6a7a6aa3a4685a060d68509d39a76519ee3b1425193a511431dd3a55aec2265a309164e8d74d0d6449067baa63eb5)
(b 156
(k 0x85a1d2f33525454b52443f9221ba2a5aa644d4ae9e93d1252f9283086e5bdd44ecc3650a997cd50f1f)
(k 0x47e2a9320c730e68749410eb78f9324e8ee8599a4984e8ea7747c1d5f68fa1e5a23ea913c9133c99494831ce32b5))))))
(b 133
(b 111
(b 179
(k 0x9321c12d4ea1d52489f649aec12db2c659e5b91615a8b1748524552043a46e25bc8c40e7a96a87197d942a71598da5a9aa9621461a791628df6102a90e630a7646b3)
(k 0x6f38aeca329d232ccc50549a65a091a06bf314647b53beca107dcc54f03))
(k 0x46ccb48ca742d0318a08d47ca77995f47ca7295f6915da1651c64b713554996f505dc7ca7284b953ccf54893912ad2e499284c579b94b3))
(b 112
(b 181
(b 123
(k 0x5daa4599191cd152249788ab354b7cad1e4116cb5490a2a53d17d552047953ad43456f2354e778e691)
(b 179
(k 0x5995e489f6e70a7caa4a9aacaaa82c67a9aa9c872ccaea7b25089a895b5557aa422b1da89139a99e989133ed4b4c64a0a98ca9cab4544721cd5aa93519c7724aaf116448f62e95e2fa9e7ab5)
(k 0x2a54f2f44c102a754c2c14f6f4095e28634a9d1548becb30d19da62aa842a348caa52b59cd13ecc52454f03054cee8668a7aaa93d51622988aac4487244af12234aaa77a069d93d9889168c654ee7)))
(b 156
(k 0x16689ced2b46d0718a66a4a85a8a8a9229acbc2ce8e44d6a608fe8594266843a44b3098dd50e59d1c2390e5dcd5531f)
(b 141
(b 163
(k 0x9dcc413a8da491266cd55741c4c4a75782259f2faa9f71110757c744c52f3ed4f1905551b2f53a665aa7a7dc5411abb5a94297a167d853a3451e32b4a769891d522a6a74c51325)
(k 0x286fb27489184a13350b39c3361683a269daa4b308929de685956439ce7d976668a7444fb4552259843c7525245194553544443a3292922a7555532f))
(b 91
(k 0x1bcb2a3e7d9dd2f01bd531f5da1d2511f9d9ce54846cec6333e4e4f46359c14d5ecf818beb228d3165e25f3147d4d4ad6551d671ee97d0df6a7)
(k 0x23e51a8e7d94aa72cc3dd1293a167d9423ed8a4bd472cc87495525aabc23e33dd56a18c6791a47d274adf6b5538b1029a35315452fc28c6a713d4688e112536790f550695d9f7255796703)))))
(b 124
(b 111
(b 163
(k 0x5a64aaf4d4116464eacccb12591a62888c213d8f9a35f4c42a71f9ea5698aa419ecac2aab3b8ca6aa7)
(b 181
(k 0x49b34af10a66a1648a9c9d32cb3057eaaa732c93428a748a4a9a8a755d6549535548a72cd3b1f)
(k 0x23f4f29ca79e6538b38fa6a24afb49d1f32c8ca9d233b14e85a6a88a0e5989d494674d53b1469da9e3ea909929cfb8c8acc94b328c9d29e3ef7)))
(b 106
(b 103
(k 0xf68927525135659be88a0e96a325324cb306e95e4aaaa229682da346159a3c47dce818c6a7)
(k 0x23646b3047e5f2d4450a47dee1669d79a068929c224f397a7625b2f7da4691053bed228f90a8593a598914444bd4549dee48c650d4750b37c37d0a4ec8dce99))
(b 146
(k 0x7dced224495aa32750b33460aac9192223e799dd3a7d9eebb01f5832547847cae9aa0c4c99a96a22839ed76a9)
(k 0x1e69d4946740c95976819f654a9ca3098c8d035d9523daaaa51473ed2f3cd0b2743ee769904692d4e478e63daa57610a81a249903399b234beaa898e6a19f696a16a959b7ccb))))
(b 159
(k 0x525134f52f34c5a9a71f435112622933d4464e5265e2aab949e3f19151539ce92a7a97aae4ee3f23)
(b 147
(k 0x4bc2ed3262891ced53192249ec44b313a4c92217691cbd19548d293c7d0d)
(k 0x49c4ed229aa46a94c498a4aa4a7a9ac4c48d5246d192272397a22c52968991b16a489123cc4cc5728c55154b2cd2f1225d98a59cf632f3)))))))),
(b 160
(b 162
(b 116
(k 0x50c914c5490ea3f962994ec246365b912a18fea323691830c8d1f5688ed2d4748d4311d3aa4690ced46d91192d526c311a1dc611fd234c8e25891b4851f4a91eb3)
(b 126
(k 0x2867f13150d165890ea3a9296ab4b34ec0fe754590e46a46a30c94496641a8e8f8d663986276911ad6299)
(b 121
(k 0x2631122d49075225b2589533b4b4418d65498e5195a5896f1f)
(k 0x91aecb11438fa229da469130c9928cb325a24c8b22646898b328c939d83faa4a314391a4cb18f8c324cb101cccb1f308ea242611d686b323d32b5))))
(b 142
(b 186
(k 0x74bb45748515425114345a92269a974312664aae63a4617e8659c7cb9)
(k 0x6d9474d48c121a19b33b5a9b689847b653d31cb991a648da4623d9248c441dd1523d216d890a64930feb123d6a63877c55212c5920bea32c5a71f))
(b 126
(k 0x246bb45ab4a34753b23a90a529fa4aa18a0ab4b71fca38fbdd2d26411ebf8a932598fe4b9621629925e5aed)
(b 134
(k 0x47d1b4748f5352522a90932ed3d4bb0f52fe2684a32244c98fbdc4367aa6a3a0ff413d642126a2922b53d5761ea44ad473246c947c912fd1f11)
(k 0x16a3ba33152e44b52676b0c50e124996e91a229684468284d0c4568649c7d2d5a9b6bb)))))
(b 180
(b 142
(b 111
(b 95
(k 0x112d92bc931fcc915e588b69f926a3a027511135936378fe2d84555e6b1fe3e85)
(k 0x4550150c1bd26478eb2d26e7495e4ec9f2c52346db28089b8e4215362f96651a068711040a3c6f4d96e3aa0241966f90ba5493e378d946d434050211b88a6c532a4911bd0b1f))
(b 106
(b 90
(k 0x47d374b4750fe448da388ea62a3e28be459d1f4551a62984488ea3da4699)
(k 0x8fc250f51d030da3095a4a9224c8d637c8cd928637a62309b2a4846b24914dc958f844cdc65245234cc541cace9d8a1a448d8f98a325234c96eef))
(b 121
(k 0x1129f4c48536523404b124cc70aac7d0a4cbbc74a3e7ca023098a1129f1845b24d328f)
(k 0x1258a98f0f2652d24cb903691240be4995cc8c23d464f9624d93259b6d01093568809d26f4f96e589462471527c8f4cb4c8790a499b27c972136e93649f2149337a022e4b123d3291))))
(b 162
(b 181
(b 112
(k 0x16a69cec812871115ea19a69ebe4a1ace1121cd9d43314514bee6bf)
(k 0x27d2944a2c32566699fc264bf4491e598fea30b39353e58976599b30906524c61469224c99759c6555c6d0b9aba2a4d2ce98c74991155ca3d12af))
(b 111
(k 0x59d1f4a5114248fa5288d0c3f946459263dc7f50c91849933b)
(k 0x1434651f146d32652d2044be2a989b29d97e778a1aee8fc547f3be129123c84a3e4091e98a2aff0f78fa5e4c9f26c9a659a26a3847d5f4d3fd474ed1ec9)))
(b 152
(k 0x122b9054c44e9475365ba3c50e6e5caccc727c47926918b64f92e12347ca5726384b53e5ac4dd23fb4c245114f9465ba3a09941c8d1528c27e228f8c24ca3db61d32d47c5353e3f9465bc456ad9)
(b 112
(b 158
(k 0x428c23aaec48e86d33d4bf0b6afd5a8f254b325cc90d34496a4a88d254750de3da257648c3d91a77c451f0923ad0d1eaf)
(b 134
(k 0xff09454db4344ba1abf0895795691a1a648ab4543d90a3aaecb15a97f11)
(k 0x11123e26f1107246c7c4f5854952f88bd55e82c549708faad76b6a325f849516f5578fe5c92f090ad7492e519265fb4cb3)))
(b 157
(k 0x535118aabc444bb47d1928c9726c993262a16b1f23d1569ba47f435051378898e459a64b9765cc24b3)
(b 172
(b 110
k0
(b 134
(k 0x2669a8f2acc920491a6ea0992a69d28d89d9d55b4ddea96ad46492d424210e51b2654140d135a9fe23c264398aabce92eca31fe6e89)
(k 0x9f4ed3774c2405374cde2a2daf55554950e12af24ca1a6ea0a1e91a127a972639925f85596a9b434bb47c32536ef0a1d6cf677a3c0df151947b9baaea3aee2d423918488f7372651e77a255ef9)))
(k 0x25a8f9224ca3ae90ab4768eaca524a6464ba76f9)))))))
(b 200
(b 162
(b 111
(b 179
(k 0x4091ea916ea30fe9116b94a3a9da067ba4c174d63f8ca99)
(k 0x12d11187d2c895fd035ad2926496d1c4b5d288d0c96a3aa5a527ba22a192928c8b1fce1424f74c6bf1b2227ba868d9020ea491446116c7f24d333b))
(b 153
(k 0x11112970a1264ac4b7049cbda68897ea3)
(b 174
(k 0x98adcafa3e81aa2af23cb32b284a06949c2b123684a3e9dacabf0f757a3a8f9fe879c2a32368f9fe709762131f46d7f5ccff50d5f11)
(b 188
(k 0x20d92a3424e10b170a3cbb08ea8d929697e264ad2a61287039a45475688fca47f51932d31ee69932aa8de4750940d114a47bc6d474ecca5d92623f25384995551eaf)
(k 0x43c913fcb3122518fe5b9664cb4d1112f7f95e2ccaf2461e8f)))))
(b 142
(b 90
(b 172
(k 0x9ca2a919ccc92445b5563b926db5043fd434296a9ba46639729b2ba4d93b47c6d48d1b8a962af)
(k 0x12d89bb496a5291be44bcb93e5feafaa28fc7430a766495750c453dcc9185458f8ea262c92453315))
(b 106
(k 0x4c4b18fa470923e505452c54d91c3423f0d4c58d3593158c444ca3ea8a6255d8d5fd1f516220ea8d244870925aa8aada46993dd6251c54f9)
(k 0x1a67725d45132b12cc26487589664992f1d26c434993e51d55a8a9684468aab544b54b496bbd360e6b969849db50931d1d589fc8a8ee7f992157153fd8e127451dcc74d9b622a9b2b509699d26f)))
(b 152
(k 0x23ab92dc8ea2ab31bcb13a4c70de638d65a85b9bc99588fe7a88aa22db3d49721c913a51ed908f74a364ba7a378b78aa1ad3)
(b 112
(b 158
(k 0x2bc8345414d5e409fe7495677aec1ce86439b6286532ed5e64a3c49a528da1274a3ad3)
(k 0x4555e6496b112fcd3494233115d8bf4547707388916bb34c1be22b16cc248f1098f9025a91e2251942525699dee9))
(b 157
(k 0xbf8da4a74abc6f1fd1d2cca0a6e879d24789ea4b1145531565ea8c87aaacaf40c915a44455eb134e12d9)
(b 172
(k 0x42a6c751fc1ea8f48df22469b9328f8aabd1d0735598e8c9ea4d87ca3d5e123a1be526bb2c42acd6ab98e7aa9a5a8b5204c9264bf2451e2acc71eabb514b115e09ec6d5e7b4bdea5fa3e8f49b64b3)
(k 0x14d0f523db24651d265a6e94a417647ba68e6da76948afbfd4336646f9)))))))
(b 195
(b 142
(b 158
(k 0xb8a82a89b30d4e50344d1d31c50e1a15e5f4d9670f047e82e987a2691a528f)
(b 95
(k 0x96ba4a0a528ea47090a19ecd94ee4698a3a11db5b4d453263e9b84dd0ced3665b0d0e9504d65aa626d98e27caf6986b2d47547857e148f5894715)
(k 0x115262769fe28e1aa1966849394c4e93b4879b30d474c32d047ba5418aae29898e8e90f8684990a393dcb323a84a46599ee813244a4be34dee64a44a62ac8f25cb316695324c31f)))
(b 152
(k 0x86be4749b2869867ca0725047a76e989cb53d4a45b9867b88f4a4c35c9b62a3236c98e1a69f25cbf2448f2d49b36dd251963150c35c86d9adb31d)
(b 157
(k 0x8ec3541595574ed134951f14d44da6072bf0c9b596f1f2662ae9098cee2a6997e9ea1a84a1e9b90f27c8f24e3af5)
(k 0x23f433d42fe5e92a3ae91436c97e86a72589eb0908949848d128d7aa1a17e8f2d672598a6c3529455093a686f9))))
(b 142
(k 0x1150ff8aa1e43e1b2d42487a46f91564d91e519520a28d2248f57c441b48555946589a62c4ab26cd326286a228a962af1f243a3d1b1f15e9b88f40511364ed4250d3bd9299)
(b 162
(k 0x3a4af424bf44447e12ff2628892f47e2a77b2430d268ac3c42439448ab8c3670c31f0e51a54828d1ad3408649fc891953323)
(k 0x64a3c9308f64912d930c4561287a228f9d294a1a82bdc0ea56ba5a661a22ed)))))))⟩⟩⟩,
⟨⟨⟨(b 147
(b 101
(b 118
(b 159
(k 0x8688e6ad152d29c6394e591fa828e27ab4c1a451415393f9aa2c8e206a693e4bf2467b1b31f3094e8f)
(b 96
(k 0x39511034cd65a729b2f54741a46169a3b0503ca4cba308823650a08ee517c2f1fc8f348e2f9)
(k 0x3f48f42d054342fdfa773642932d7ca2a88a167ea0a11e86cb505af9c42fe0b2f0e39faa269a0a3ba160ff514c48f2fdea86c4c429f222b0549d355f9b2b3)))
(b 116
(k 0x16deaaf1fc7a9f6d90b34d5162d83bc8c8f4b85b1c53548cfb57823cef352e4af3bc733f4fef90979a9724d9de7a88abd535889b6519fa24288be50b434fd3f9b2e5)
(k 0xd9135445f25387dc450d6c89d4448f4d5c251888a4626a5b444d2f934d5ec736ce51660ff2d3d4db2c4e61fcaf6a8691ea288d2829fca916471478889fd0b59d0d4d5313f4db28dcab9)))
(b 181
(b 116
(k 0x4561aaf30d133bcfd4f4e342d3534c15ef590a7a67a26e515f9e87ea9d1163a326c986728d23f84cd1a3f9b2e33bc6b22a44c850d044d651a7d87767bd44451a3f9ea7da3d5ef9)
(k 0x286f907ab4df68593686854a6cac95550e428fa22af7cb1cdb454cf394564f542d0d4d9667e8f93d59e096abcd2f5436261f28f3f47921ad913149a8656bd5f6c3))
(b 71
(b 118
(b 106
(k 0x7c9c4d518c7ca0a26ef93dcef4367a5849342d1d0ff053550db3a6c4ce0a968b0aaf2d4cd257aa1b130e37c885cb48f44533495ea86b3c23df28286161dea869aafb)
(k 0xd5022bd48e8287a0e9a6729fc6507f7a9a609323bd4e54d99eab1c49d07aa3c71a6d13308f54ea6ead))
(b 116
(k 0x15f0d454db4149f3ec11177a348f1c5133ed5e6abe4cf3f436d2e678fe3e5155650b1159bbd55e0f557abef94550b9ab94d3)
(b 113
(k 0x8f4bb64e11c2d33551106cbd5053f912242d985a1ab48ac9ac618a87db85aaaf3f426a6b4b81ae6ef52c50d4855e4d49abe50d42ccf36c3b91f114d896be433e9290a6af534d0d3f4fee5)
(k 0x12ef526a2b34d4d48f3846b26f117ca16af3f47f33cdb))))
(b 191
(b 51
(k 0x7ad64e134c7f33c274f7539113dc565ea90be4ef41515579b669afc15ef95f9a6719c2779b2b309b4296653813e9b7199e750ef3f99e53a15135795ac3)
(b 31
(k 0xc331cb9162579861cb213e57e6315e112af22d1128d726d8a19d5331e493194d3619629b0af729864fa22519b65596253b3c8c83ab1c772555e6c9b6779a6b3)
(k 0xf930cf5394b109aa3c7f7c9ca3d50b3dcf96cafc44cca2c8fe394653d48926c7a1168928c7f2489b1ac8d2247c986699fcdab9)))
(k 0xc72bd5916ccf2c4db071abdf286a2a6da0a7e9a6bf0bf7e8597aa0a7c81fd9e4ea5e899aaaf2cca77183fa149d44c772fda6c3)))))
(b 179
(b 159
(b 157
(k 0x57d6b154951d15f5ab8519)
(b 142
(k 0x61a94a9a46bf8e2c9104b50529a75358d8608f34abec32cd7f91a123275f48d6a612e41a75f618afead9f58d8762d6a3697343)
(k 0xb5a1b65575754d4949183e64631aba7623cc32d6869c8e997a9c50e228c9fa8a9d257a3ad5)))
(b 111
(b 157
(k 0x136f94e5634fd1308f2bdf29fa4a07132d8cd54fc7f7290b211212cc0e2c66957d432cce315)
(b 167
(b 75
(k 0x869ca17424b94ec708fea2aca9c9a68a8d25ca13633555f23a84a427e9c286a2b43)
(k 0x143849c2852bd6312134a74274d233f3342a6aaf9fcd50d93f87f4249d1a6c69aabe67a469d94486a7eb7abeb38d926cb330ccf07f90c2515b1a4661))
(b 97
(k 0x2cc38a22929666abf4cf44c4ed439e99e07f34d8e4257e264ed4334d5f354e299be458ce18a888ab6422871186a5b09)
(k 0x3fc843f8f9354e28a94e42d0c2151153a1aa18545de9fa1af92af2150c8aa4257a1b09708909fcfd435aa61))))
(b 153
k0
(b 151
(k 0x88a3a7299f0b4d4d34b4b34940ff0b3b838d0e7e30a5a92c24a181fe5b0b354f74fe669d89f8e2f73652f4242da7f849cb0b356c7212666aa5a8e9a672a721cb3350d632ce170d)
(k 0x21264c84e3434e557d23)))))
(b 187
(b 151
(b 166
(k 0x13fa19a63b98e9a9729c84d5eaaf2e51296c2c3d511359c6308b211157904ee18e71abd12222af2ccc31dcd3389629d121749860b69d272c3444e9395c696a9cfb)
(k 0x2da1438eb0d45053c757e63b64b3494d371c2c26d86929a7053a435586fb46c4e8a2bdc9d0c3936891c5635795658c2db26aa3a0a27f494591d5113549d12a5590424af724cd5579c586f5))
(b 159
(k 0x29cd5070c56626da0a7a9aa454a75f896c4519424f52e5b2a508ab8505a98f5b18988f66cb847124cd529eb6c9)
(k 0xc90619c54b054b4e511e528716193eafbd4295129f8c238c2458e126285f8e36364d6f5295b5bc4164a7ec3c2cef)))
(b 195
(b 75
(b 111
(b 157
(k 0x1163fb94c31214555f552e4b33842bdca8a9d2519b63fcc41d49d57a7c57a2a709f343)
(b 167
(k 0x729dcc3384db10d61a4c729a684abc909ea7e8e684986187094d4d328d3a6d9c2d90bf3ae1a84893424af7a9c62430905ca6a3384bd4fd435b27f)
(k 0x9ac24f930c434fd499ea0fed930e131b3ec3ed86728e57cb5450cf990a124f9c6112d91857f50df6e1)))
(k 0x3157e6c95e85a94ad2c4b350c1b07f24c89355f6c961c6181fdb2bf0bf7ca4ce98d9f69c859be4c36a886abcb17b893364b123a909ea6785f9fd3530e126aabc1c69d6c93e6aa1ab385bacb9))
(b 67
(b 111
(b 159
(k 0x3a4ff254e414591dfd216c8db48e8698b84619c2f7)
(b 173
(k 0x12d49586f5434e30c36abe509)
(b 229
(k 0x13529c93354f74e4d33844e612929ee10b21709a6db1667199e9c9ea849a6c32627e9ea7c852b9453c24f63e52134d0d38c8dc257e14190b8525141908b97a9ca86c2db27f)
(k 0x61bd4fd4f5154345b6b7211b28d8909fd1b4ee160a7d5e3e870918b90a1a36525849557b9ea425154f521858f507f5fa4a70c249d33d0d3de879f))))
(b 151
(k 0x212c530c9d2422427f33cb330df27a8a6b0d8384c6c236f95fa627295ed50f56c859d148f7c9c672bdc86936ac9ca1ca9b908d95999e17ee36954d46c60e86b1c86130b)
(k 0x1091fc9b3ec538fe4da2617ec336df685a9484a867aa267c8e93542bcf66c94ae134cbf7dc8cf7)))
(b 167
(k 0x212af2d42be128987267cc4b30eb3fa6a59a326798e42a7c12157b94b33f99e214af58cc70e3579fe12bf0b390a12589860e33fc25212b4655a992d9)
(b 157
(k 0x90b24484fb5390d4855e11af959bad13061996267d8feb5)
(k 0x3f9aaa72fcd92bd094e4424fe8984f9b2b5295f642b84929f27584fb8ce18497e6796646a74729fa599ea13d33dd6bf364475214d4e95f98a5a9fdf21d69d1d65a9fce148e131b)))))
(b 167
(k 0x8ebad39084a756a6ac55131099ab0e929ee98935a1952212b589898c254750ec6f5061bae7a5995267a26b1c344d4fe61a4a8a9667092d4d545386131b)
(b 157
(k 0x186af7aa2a8c9b6fb3e41c71d2cd867cbace50fb515357a9c65990d3edc27284eccdf21473d3ee2ab5)
(b 132
(k 0x30d05314eb3f4b346ca90c35aa3654a8659be42bd6a7c9571954361972fb)
(k 0xc367a5af5454eb092bd51d7da1a728c333ca9395f2212c70f59a99e5991eb54ec6c84884c352d3f53d4556a89869b0d0936c7546c6532434e868da5a589b651ad5f6e1)))))))),
(b 166
(b 102
(b 80
(b 148
(k 0x273113ec1932b4be229ac541f67e4d9120fe894fdcb21)
(k 0x3fafceb1f407f5fa22554492a1053a6182761f0d7584593b393ec04c90c94ea72242652252f3f9861547f4344bcaa36c84b1097d2cab114a8fae5))
(k 0x43917013a44f95f1104c6f25b4f602559fc2a9724d890b24115769f93e7d26c3f8fabf4e9f6484908aabf3ed0126c4be424be227d40d1222a809de8943c4fe427ea02779f74311597a027da7d2267))
(b 97
(b 114
(b 70
(k 0x242889f43ae669787d16441186869d91487244222413ea7c80a069da268b88bcd53b889a47aac27ba9a3fa722248b1bc9f1fe22bf)
(k 0x8b431648740425e7f22a864ccbf31956439f49f03fa065945c89999a42d8ca3b8fe448ea8893e40c7f444fa45d434ed331fcd2c7))
(b 120
(k 0x888e64db2c1fd423297e438ee7c834a85124cd0b40d4d50c7f4bca1a7697c44faaf)
(b 80
(k 0x222f520cc32fc488fa508c64047a8c686c45053a4ee3f8889f5211fd36af)
(k 0x26c7a9433ba84131945920c26d5e418eeeb22e809a4bf27e4055f99aa69d83babcf526e5e7d09f5b8ca3d4694492a485061eaaf1ea9f4fcee21f114ccef3d5392fd3667))))
(b 112
(k 0x58a7e22a80a7cee2c9060fa9f1a4b12bc975da1a851e44f83ebd4bd4cc52cd3213bd563da1a80a2419cb132cfa299f27597e3d87dc2cf74f9129510157844872f52c4a1c3501428cb07c571ccf6a1)
(b 122
(b 98
(k 0x1ea892acb12ec9110b245eaeb085c455e558ca2ad223fa6a7d)
(b 104
(k 0x3ea24a126c9119c2af174298e878ab913174350fb39a43e8472250d20c90a6cb14298f43)
(k 0x2427faa9863998e9b1ec1ec977a8be459222447d454c7214122691fdcb214dabc952ec1a50a2bc851fd423c83ea152a1ecfd488ceb1)))
(b 87
(b 162
(k 0x488de4587f5fa163ea7c4c4a63ea167aa5a1cb2f8887ac55333954942d7eaf)
(k 0x39667212bd1504f954abb98ab27d034ecfb0b244a1042d0c6f559422af153ed4b5152d1dcc715677922f54f885d5cc7435454b4fb3bc55e56899de8bbd55f11))
(k 0x1212bd150f53b8fa7d8c61f56230d424192b0142c4c61e99824666e52ee4227c2fd2a4da1e3d92eb131caf2e616508530715d9ca3e8ceb120cc72f4c32e48b05357962a11063e92250a723ba7e027f))))))
(b 162
(b 159
(k 0x2528ca5e9109f5b84fa3d4ec9088adcc34f848a3cc35384bd269525e911fca5a2546bf090cee5a988892451994a1e047cbd0a44a529dd2c2aa33479df2d2870f46622af)
(b 82
(b 116
(k 0x4d50f1de47962989864f9aa51c44f112d4e9224f9aa619467ec4c2ab5b3e6228e896a3cc9354e53ae6a7ec8429e3a75a96989aa7298610a77224d52753130e232f)
(b 146
(k 0x131435214bc4ad4e51aa29ca5a9aa629e9864f9629d853d0ca3214c34c4b110a9f97a1f11)
(b 151
(k 0x57cac53662ac93a6ac3cfd4ed0b4741555ba3cc388cbc354ce8591e9883dd354e7e9f321)
(k 0x1354ed034bc19a5f1128c0ee8f579465393e14647abd313bcd5aa83894647a42af142a796b2429711489e29690e7ca3b0f))))
(b 173
(b 116
(k 0x2f41551523d5e29b4b519fa5ba2443d1e208d2448fa488f69d)
(k 0x1228e9e30f225112dd2d1a47d28413ab724622f526213b551759dcc6324bdea1853142c4451e9d96abc348c6518ea3c8fa338e24897ac9))
(b 180
(b 106
(k 0x20a44a12665fa327aa250b4b429cfa7c92d5087bd8d2d4898c75a5e64a76949ee71)
(k 0xeb28ca12c4b707ac56228e96e649d616ebf1c4eb9aa7c51896ca5ca7b851a5479275d68c9112fceb4652d23d225b8bf15592a7))
(b 187
(k 0x1ca8e853b24af88d0d673d472c55190913395e8ea326aa2b5514e14f2d31d3a28ca744afc245e245986394bf3ad465099212311474934c51942c7aa255e71)
(k 0x88b2cbb2849f30c32e1e95a6299a2aaf))))))
(b 158
(b 116
(k 0x1f68f3dc7f2dc2248f90a267d98e4aa9c222634749790ab25788f444d58996e9d)
(b 71
(k 0x43d1744ca107f87a2e7b823e6ad521e8bb2e42446260cb8bc85394751944c32e428e8fe89a1af7b3aac10acb8b9f689a9a137211dd0f31deeaf21e7d9ea177113548f3de42b7)
(b 206
(k 0x3e8ea9b0633fa726aa8447a9c3f9364298e45c4dccd3b4fcc715e63c4cc69d16e5395e3f9f645d1543529414f514b95a529ac453610f4dae49d072c44ce63936a72dc43e2248abe4257)
(k 0x26a9b4a51d11d9caae7ba6a949b71305bb54af759ca5acf7879eb21))))
(b 146
(b 180
(b 102
(b 172
(b 206
(k 0x4595e630aa459224da8c53d519494743d2b50c952747974a2e6701053f431852b45cce6484125489284f67f)
(k 0xa5c5433b1685a7cc96bc25e9d2447fa7a724aafc274ce18d22a595e649515b4c952d2d4f4ff43))
(k 0x10f03dc2d0f31a2e6d08596e527e9d3470a1d1d1d8791e911392be16478f67ea1a7f1173c84d9e5174bd2a3a99243d421ed4b44887d0d4d4bd22a3))
(b 172
(k 0x4da7ca33544fa5687a4e57a2e7baec224fe50844aed3e4e9462f4855554b13e3f90a459469495c4bd43b994387ac6a585da253e674dcd426e5209fb9cbd2b43dd210f45d0d632456b56dee64a2f15)
(k 0x149435170ce4ba1a9497e8ab552f14725cd52ed5552dd613a9b5f8a1a454b5251743e2a9dbdcfd12eab8f69a9920fa4fdccc95165a25c9f215451ecd57584ba2442a6aa8a9a7f3557f0b)))
(b 187
(k 0x142478ce9a83ea6ca17a987111124daae858e23e8a3538245d2a123c13685c6942ab8e27d2c5173262315)
(b 96
(b 172
(k 0x19e4e98a2e95c54f54b4a30ef8b8a1bde1e53a3242cf463d123c90a08574c553523e4e618793de1f4b)
(k 0x4ed0f3556b185572251945c9d29c28d7e53a2e14e8c99d29454bf2ecf136e1e9dbdcf52767588ad0cbf3d6b30b))
(k 0x88ac4f745cb92ed0b08ac4562d50a7055942d5939629ca1f4b566227ea163544c62234cf47d2fe1a7f))))
(b 154
(b 171
(k 0x2e67ad53dd0b2741ee5d9aabf4e92250c4c3de2a2b2c2c9e2295a6a3f92696a729f857a749585819d7e9128d35275aa9b)
(k 0x9108593b135789125d62519d61439ec2d1130d3650c352f2221eebf32e4e9fa0685a322751913e6aa167b87d4eafe5e17eaf01ad1247dd54d5fbdccb3562715))
(b 174
(b 156
(k 0x1133544be3acb42d3521e8ea6a7d8af4d62e96a9652d213250f1c4c395827c9d3e922bb3242dcfa1f51247a7a4e922af30e5f11)
(k 0xa7504c3415191fabf4b50f26caf087a46225b89d08798d3aa59127dc455e17e9131c1234b88a2697abcc9539aae9))
(b 122
(k 0x96aac96853c844ecb4fb87a2e77a0a75ba50d26a7d9d6fd11ea2a5eb2986123133ace93f42c6aa57a871142e5af5)
(k 0x2232133a5e7dba50b096d16427da3253bf4f5097bd50d88a1613af513625ea1215453bc4da75ea828ff110f55db54fd28e5a7b94ec3))))))))⟩,
⟨(b 151
(b 162
(b 110
(k 0xaf0966cadd353c4a321ac890ec30d5578611d49d5ba544b53542a9ad30e6a8ab682a1a14d8ec144ace711618aac352d4ed09143868e696c7dfa4e8a6c7d0f4b44bd1f5baa293a5b114d5aa7f)
(b 112
(k 0xa3539a6630cb4e9fb09354c323c579fa698e61dd1e6a93d61a3421a44cc5a66c8ee50d4b225093d53d1ddfa619aa222f947d2f4c51d4851e7f)
(b 118
(k 0x2e48f4ecc90ee8d08da18eaa693a7128c38a0a3262228e332f058e627a9c4632355f09)
(k 0x1c47f1a4053a1cb50d4e847a1c771fca36a94e8d27c1ab651a4e2cb1ec1fc9d43a129891247b1cd30439c521649a6638e60a28531cfe1facb4c612b1262478e647c811cc8f3f9cab9))))
(b 132
(k 0x88a1af1485352ac46be52f087c45175351e81ab253adcc70fe3c5051353fc352f5794e559f2cb1f2939ea8ba327e846bc61ac31353f5968ca220fe4696f0f1ec50d6e4ec7df2b3)
(b 122
(b 168
(k 0x25a9fa6e93a76448f7a707faadfc598fe88a729d5ac7ead64ec7ca5a7a1fd865b9fa5590215f111d4ab214453f4b7204c38487f30c750d31f48afd2ad6743)
(k 0x475093f52d30c296f995a5a97c4450dea88a0a16743324972ddf2748ab1ea96a74e530e130f))
(b 112
(k 0x4350f4e4e93651104350343599866c91e9c9eb1d11143d1e1173fd0c9d30d398690d4fe42f94bc1127b7a9594e52f40cb358d119084cdfa9ca227f5ad038698709)
(k 0xb940c479622130d4b5215793e25ae52ad4e3e4d923c9f3c4a763872c84f142572434a75990d2ac9331c7f2cd2729d8711)))))
(b 175
(b 121
(b 102
(k 0x21486a123ba266aa5e45154157211dcd54298e518e412fb1b9622739faa88ab39e1a8d)
(b 172
(k 0x7b3891a4fc542af13455357aa7ac32729698686a4211aaf2ae2ae51864d996478fe21aaf9e84eabc8f3549b23642f916e908fe2b5214ea5ed907b659560fe8d1dc2be1a3b9ec50dea6f4e93f09)
(b 158
(k 0x4850d3d40d255c850f456ae056d8cd321a1b2c2af2126d5a47956d50f54f55e558d25b8a1d64b71fe42e7)
(k 0x90d0c8ab54ef22ae74e52f21255ce525af5415969787ecb5aa242fd739bc395ce3f9269793a6a9968b))))
(b 171
(b 172
(k 0x59be52d39455eab0936426ef9ac8e59e93784a5a6cd4d21090abcc34f5f29a9153e6126d9b215a6930dcb43)
(k 0xcb2dcb929cb3424186a66acb4b39aa5996e187672cd2b2b35355dce9084367a6ab0c618fe59b2ca721290a2a6aade86f9))
(b 191
(b 172
(k 0x10d4852d454435561677b32e2a4798ea29866aa5aaf22a5ca722c6af90a5a61b94136c3ac8adab64216f152acd927cbdb0e12f5)
(k 0x86c2596f929c84ce409d90abdf213a3abe61259a2a17b58e42f91f27aa2b095b9ab4311fb1a2a96a0b2f0f536d491cb1f86865a6cb30af909725996f5903ad9d594db0df2e7))
(b 231
(k 0x7a9aa73abc7c996b912d739aab312f8a9ea3d4b384adc8c8899ab2d3953d535430f557c458669a125882b2f57ca6d1110d7ca3f0922d961f2f523d6e69)
(k 0x25ac32b4b135411157c85ca458fe6190d2c5152acc74e52d84b2c15ad390a1ab7)))))
(b 183
(b 172
(b 110
(k 0x13a8a9aa829e242896c04b735492af13adb)
(b 146
(k 0x5c8ee6cca54d29c1374bc1a5e53b0ce92c454c72a5956ac83d94e391a6421ceaf29c6123d1a0774295e558e4c33649f23e5ec9)
(b 121
(k 0x65c849f3654352d2f07d899363f90a454f6392023f996619a422aaf1dc9f23e0278830c058618e39125b28d)
(k 0x65a32f127cb12dd0129cd91158098e78a5a9a94e8e937659b20e45198e8d1fc8f36586af))))
(b 162
(b 121
(k 0x7d518e48e9267f27c6948431e06789fa61814cde398e54647873ced534847d24a34ad)
(k 0x59ca50523d3106330e065b966788c348c655514d96a3a0c3a9a36525bc3c1468d94b9424315a6ae29aa768e896ac5134845c9668695a448735bd2dfad3))
(b 187
(k 0x47503)
(b 147
(k 0xa9ae4969212ccd98ea2b0d4d48ec141aaaf45889ab4af414c945461ace5a41676f11a664a4252d66fd)
(k 0x276829fb4314978a3a14678a52e58696681a0a22aaba5ad37eb2c061abc3de28f94e81a324a50d72966d5)))))
(b 191
(b 172
(b 110
(k 0x5bc2422b1f7cabc1fc9d86aa2a2a4296b6cd5)
(b 166
(k 0xb73d4894b452d6fb5a870d0898a9cb210692dd026593e44ab4b91364e95e4494e15e4fc550d29d394856e5c9ec22b753d55e4f9163c9866c94ec7)
(b 180
(k 0x8a9eaaf055a3d9211ec7579eaf922a64b64db08565855cbc49648f2e5)
(b 187
(k 0x192e50ab91e496198e5bbd4319292dc893a55e3959315)
(k 0x10d32cb92c4c3186f531d2d0c38783d56f15354b131ca7394b918e96a2ac39e87ab1c5924489a5a344555e22aaf65962728639a4451d485619729b)))))
(b 187
(k 0x4b63a90a2a4596f05016eef57a26428aa3e63842ba54e5995b09)
(b 147
(k 0x1f29da5b0d455050b5a45ca8a9157c9ea9da0b1d03ed4c91878f2bba329da2af1)
(b 132
(k 0x22af11f21247d1fc793e5e30f3d51913590a1a78c0cb3)
(b 122
(k 0x4743d63a7889b94966a6c3c34a52a6c3406957d5e430321a9691207b7cd4d6b9ca2a2433f40d1f4b4f520715ab8491e4753d4318a65898e7a9a68709)
(k 0x90a731d4a4af465053a4f50f6bb91543c1263f0d2b4f5a1a0709))))))
(b 207
(b 71
(b 112
(k 0x52d1f1f15ad32230f464db3d434d1e8098657a3287c4c454ee7ea6244880c7d134cd5a9c9eb09)
(b 122
(k 0x84c0c7950c1ed35849d254c8b94c3c192fd25e42949367484dabcad84c7d3b)
(b 118
(k 0x23f0143cad4a53b4cc94a2698a6a9da668fb9c93094c7d5e203294461e999ead5)
(k 0x4862210347abe0284c7c47857c04f96ac4d3b0f139d5e7ea1211594a629091584a76af3f602212ab2128aa068fabe22c7))))
(b 79
(b 171
(k 0x32c32df2969aaf129c45a5a53a032912d8094e1f33f2b4e530d9698c2413ead649b25398e2b58626d667297311)
(k 0x17313040e5b21699ea25acb8a9367382d54d7740e226a85cbd461972e589d2c5ba324fa068998e5c9ca6a9f4444f65390229d0926c8a2a8445623d8e4b727e26c9))
(k 0x22a89c0c16e858491a5ccbc114752355e34cf5235015b95422a8597909266818f52342197abd8e2128b1ed72103849ed3b444db464f5012603093dcbd6e7d)))
(b 215
(b 179
k0
(b 87
(k 0x4252f2b50344cab1013c4f957899a5eaf84b1c4da963ea5e81a1253ae40fb1d699b681a5e8c87944d034be12b7)
(k 0x72c84b729c9084b5facb2ccc32e613013550312d808ea4b501bf93b132d63e901538ea5ba86135c1b2cd554d014cdf24fd53212599e3432c4b94ce5b0f)))
k0)))))),
(b 137
(b 162
(b 163
(k 0x13f7998ac6559dca5a1691ab491aaea3ac6b29c64ad6352c47696b1cdd2355a7a89)
(b 167
(k 0xa113b5095a42899ac74744914195325090a44d1256d5c29aca0eaa12246d5595a918de87)
(k 0xfd2d42d6772b039de4ab3b84dcee2fc4d6a50c3c23552918ca03bddc8a54a356a428c39fca33f4490a9a3ad46d1453389b23449231f)))
(b 144
(b 167
(k 0x888da9f1fd1f48d1d17b4495aa91218895227cdab3a3f6310a508ea3296a3bcec9bac6a594303)
(k 0x1523bc5c9ba2e8da668943c990549131facb0647ca94eeae8ea56486072325a1132358d774ee3e95a1eb5))
(b 156
(k 0x1314cd2f123285523295a7e8f751d1208d23912495a9231f1639096a3b8851b4a91d4b521c918dab1a248e5693b1b5430b0ab3691a5096a4895a5c81957299234b52b6470f)
(k 0x51677172844c47633aee5ca6f0f40c85aae5088d4947f87912b1a06c70ca1126d40d56918634de55c4405f888cc89558ca459427f4145d5125aa22206a92146d85a46570bd3721))))
(b 112
(b 162
(b 74
(k 0x56a14fb1036054d8f8ab90a241163e489312ac88a462c731958d0aae071f42d12530496041a7e8a614e62a49568889ec44113698fcc4915942863f491d9dc4f9214c5495651ab1)
(b 88
(k 0x4544a7a398ca1994c5f098a7cca4690e3983acf56a10390a2289124fb2d48d2a55647)
(k 0x7755a24a12b48d0449de7a3d86608f3d4f966028e55249dc8a2e8d28924556531312ac5f27c769088915581a42ab2b49553565299a311)))
(k 0x90848df68d215031fc2d51a4ba36569432137922b10474494226b574ad21564a64383ba845f1314a96a13f0b4958d4f4c6ab2a3a4731ab9a2194772249f1b4878f91d1658bd511))
(b 87
(b 162
(b 144
(k 0x123152b1aee99aa6959575a81fc8b6351d5972814d52bba8e95aae4591c7cb1836d3666aba6ab4899c7d3755d195a5355a9574ce4697c0c2931f46533a39ae8185dd615c48b4540e470b)
(b 74
(b 60
(k 0x157125231ae91a8f2d4ad032ae818f2bb9f699a47110f73f922a9898bdd77888daac89588a214746d42e8e664874ae462c71148cfb42e071f)
(k 0x10d1dcab22c734844742c3b04a3da6e458e61b47b1ccb3234711d90b045248da11aae425f))
(b 104
(b 88
(k 0xb1cd52304515e425f1dc114da158e25984551ec604523d251f48c698195253)
(k 0xbf0348d2f055eee451b4874863e62a165498436855e8e97b160399549347b191513244a90ca3b9494bce7038f88f9145f0526c686c0eee775d49f8894c1fd2f06d48c7fbbaaf1f22a2699))
(b 54
(k 0x9911a3d4871146d4ca062b8ea7312c26492979ca9ea0621d6556421dfa859934726703087ac8e633a7b238f8a4a66bbb95238894c2285a628ba5c8b9594ae5a8e5242abc2c15e17653d4b54f53e8b)
(k 0xfd298c2458ea3493e3394940c3f5ea1da4681861dfa4529c7c673d)))))
(b 172
(b 144
(b 167
(k 0xacd0d5740c4deda0e46d66e876348cb19ae8ba46978f72d121a1a8a28b4347d75a694540d77ae8a191c691dc58cd29b9fef7b6a5b33)
(k 0x1170bdcdcab81a3e45dcb214b51b48c1779b9145648eb1b952355e2e16b2b4de0629b6356523574b540e3f33))
(b 180
(k 0x28ebba9a29aac5649785817c8a7f558cec73948b08eb292e0de991ec5727c978588b285a14d52f25dca0bcc2c667f1bc0db632b94d569b)
(k 0x21636bec8f4531c535d477055d262ea3a3e8195b16522aad3d2629bc0cb52471f99a9b0d)))
(b 167
(b 144
(b 163
(k 0x2c3372eaa68f68fccd1914d7f9733fdeec18da9ba333f)
(k 0x5790a3b4329b174a52d47c1548a4a858e43433fd2d47d194fcdb472362869991455466c6a311b4fe3a46d3361d3f4b4ff47eb213f41264691ec90a2e979151fb19fca1a3a968abd854d1b68b23))
(b 180
(k 0x9bac984431ec504574d9bc32523248da4d8125ae9b1b43b58c6934cfe9902e9fd3e55a4a8194240c2f1fc91a0657495a663a9a8b)
(k 0x4cb4d573ed6526ab698e7dcb4a147c4d48e1239891d4544d631b53250827d23b691e5a11e3ef5)))
(k 0xfb26c48eae3fbd4a331d03055cbcfe48a06206ab2d4918fc850d2462aeb1cd4a38fa1a4893723e91a9aaba6f334bc15d21196ce48d1d9bcfd1981a36e3))))
(b 82
(b 167
(b 144
(b 99
(k 0x1374b51d159afb06978eb6314b4face8faba80a7f3b27f03)
(b 93
(k 0x2367319a645115cff090bde867512d51a3639921144494d894c744de3a96d6557534a69f)
(k 0xb1194a91c4691e47522c5669294a5a1da64a31563489a248a212122d651d4b50a818f227c712151d55d0f14c96a8687995529b)))
(b 180
(k 0x2a40f73aa2c8e828de58a5425b598ba06a116527c8b6348e8298a3d95903bc6c45654b556041368c922cca38aa440e229ab42a1254de9b)
(b 162
(k 0x43d25328e8a3e665a23a7a94eca471253baacb112d509a6149b194cfb4b5626f)
(k 0xa147c284fb43d3288b1c26c9d93636c6d32459427db4c23942133792acfb0ab5492a6ba0b0f4d92958cb44c88b09f9b8690ed369923905699654d52d50962f5))))
(b 162
(b 144
(k 0xa49dd0d8fb952f40c47eb281c8d1d)
(b 104
(k 0xbf2d1c4308888ed328191677194fb)
(b 74
(k 0x10d0e51352d5251d1e5425346cfb19408749329f623ed148ce53f4a6b1)
(k 0x1d813233229ccee3898e329160d1469dc7b1f64c8cca73d15211a792a4c521ca6639460ae329e4c52a4fd458771cd23394fb4c91cb1))))
(k 0x48c7df6d34cc2661eaba6a69962f54440a955a6f11878df0d045b1cca5888b31a6f394991328888eab415372125e81a467a8ca8688ea6ce587a361e67ee3)))
(b 162
(b 144
(k 0x5695703264e50a4c6e8e8ca5e81c2c91)
(b 74
(k 0x1f6952d48b2ac08d319bad22b9167ea165590f689dd2115a3b90e4f91a1f6914a93253099518e2818aa1f72d40d1ab1)
(k 0x4928c4688e1dc95344ab2998f1142c1ddf65aaca55a6e85a42638ad079879f6e526b0b40c88a069bad4ab23a2c99a5e7da1e9b96ab280a737ab98a7731d5618a6d124b51cc8e99)))
(k 0x3bb1efb4d55731d0d43ce310f85a1a7da8cab822c86b54fc732ac77719627dc0c486163b82d6ef0f4ccd1869034cd0f4347771a3711))))))⟩⟩,
⟨⟨(b 134
(b 95
(b 111
(k 0x30912579465d089309942255e589668521228284a238f45e86b589f28caf4e68e2d6fd4267e750c23aa123386a8b9922050a7f)
(k 0x10a892fc651c23a8fe2bc7f449a44a836348820ab849a4414bd1232cdc1fc954b465ab9f620a7297a132307dbb4e11fc4141891bed2d47a1a4547528c4555e6d23c814bc850f512c9))
(b 116
(k 0xaf0424eaff598a291946808af1fd015ba54692e4b12d4ad07f4a8395691128cfd1fc9738a4c33838a4c8f0a6a3e22acbd5095796a395595cd4689)
(b 144
(b 106
(k 0x54a52b894d26b510342a3c6d09338966378ea9528c972b42a5178894d466068ea52978451fca99b84fce32928d411fc5368696c452f7f85de8681c452f4fca1a6f595061289)
(k 0x8925c2226b2ad1d4a45b23c932a51224d2e2254656b941130928d3e49a3a5995ad338455888c24198a659a8a3a9fd294f92d1d489464e55190ab5))
(b 172
(b 90
(k 0x893f47f384a343cc9112549562996658b6c535123a90a72a526485e54d50526f5309c2af)
(b 100
k0
(b 92
(k 0xa0a7a3f9770d0fef50897ab94b14b454543515470ff1dd8ce5868ad2254d2eca929ead9929794deaaf)
(k 0x455a8febb1caab31c69030ad5765c84248a6b0cd563aabcc90b32bcfe72a54b10579ac5b1bd125b8fe1fc728baaaeaf1fdea894b4ad2149517cb12eca69f))))
(k 0x2e2933b4a35345725c51b850139509084aad122bd26919da611b6349ca4990a4aa3257845cff3f46cfb7f90987854a5b573ec1fb6b49ab5920e237a4c8f1fc5493e5b9468102fd052d49a156b1f)))))
(b 142
(b 95
(b 111
(k 0x1267f2cca3114498d275194848ba8f8d23288aaf2225986dabc7f4d8b64196285)
(k 0xa1c2426d72328329ed5f3723ce508957936112af26e132347c4493624a36479de8f824a6cb147c831fc8fab9a42493e419666383d90aaf24d3672836bbd1ec9))
(b 144
(b 106
(k 0x194931d48f09f3f8ea95081dce122d53f9b8da96a145c926465094b5372ba7a167bdc24f6091d173b095442d947195053e89)
(k 0x4fc6434d192b52d49ad47f254a923cb3424852e44f896ad52659a82205729189f5052d8ca6cc7))
(b 179
(k 0x2a4af2149690272953571367784653e96a6c8f34ce5aba36692d65489b2a502c93ed3f0934d872a4d194a91e1369331d030f09f1fd26479060fe9b464a34050211e812bd195ccb31bd0ab5)
(b 172
(k 0xfeed31cb12e4498186f289214f64aaa2af28cb31734dc5343ea22e6e536d3743e6a91a129f02da7d62639462bce54792d4549f4f42153e9e9ca579145e4ae9e9ca6107154992849bd3743)
(k 0x5723cb325c3fa6a5c9669b0935a9365c8a324caf9889325c8f26d0920e861373531dda6f)))))
(b 162
(b 166
(k 0x16397d345ce925face81a3e5accd3548c48d129aa3e166bf2649f2d51f564bb3fd0c2875940d125aa368f979594bb3f93950d315e64757)
(b 181
(k 0x5cd2d53c2a4b52bd165f99357044a8d7e16ead2526496e57a249545849b24614a532d30612fcfe9496eb3)
(k 0x3248b0935365aaf2dc2cca9524b728e86a3932979931d0fe8c9767a9927284c984a32dda6fd1ca47915578459d4bf5985cd46bf47c53ce2a3ac653dfe72a2da729)))
(b 146
(b 92
(k 0x1453dcaba6ea7a8f114bd23475414a4fd0a371962569769714329a2e4b87f8e8da1c652a3a46d3071a8877d44471c51e5492e7a8d6222af28cf525cd322d125683fd5e4b9c576047ccc452955d3735)
(b 82
(b 190
(k 0x4b556f51515795651a3c3335b88a3e5f92e25a889150a1564b9a4afabaa29b)
(k 0x55c24b10cf512d4446124b93258ae4a8a2ea2a82a6a5e919ee8eada1452aef29b1454296a13fbdd654d5055758d6d4492ae384abcd3))
(b 87
(b 106
(b 172
(k 0x64e65de7faeaa8aaf35286adaae99ae69ba5e64c540d76d99a4618dace655d2ee869784571f43535414bec709)
(k 0xae6b1d4991a47b1bc4fdfe84933491152b88e84afc4a6c2a692e91899aeab1a7e91d6612a3946e3))
(k 0x16c5b5154f8b6a8a4b1136cab25c0ce9b1bc8f8892e12eab109c788616c6755e229f2b4d33528c1a57651ace26af74253e4cc6409ac451e8b475234d9567e8b66da12b9))
(k 0x26b3750d514fcbb2140ea42d0d372e551496228ca8a4b81a6b25fa2c216b2b6c7cb6c466a6b))))
(b 126
(b 92
(k 0x8b1235b80533aad5169f1be6aed28d194951d4343dd462da5ea3aca918fe2870f8e92ee3)
(b 106
(k 0xfe9f1ed12425322b96ef51bd2d47c10cb929a7b5b4991bc9f08b84a3a518f6574494d47405332a7d124ac24fee3)
(k 0x1ee89769b682a7c5184f8d34d3d4fd449b719029aa371a7cfd425120b8c25c69f3f4fec72dc15c8f2b46f4484cc24fea6a3a7e96e59962b9)))
(b 166
(b 106
(b 144
(b 82
(k 0x5867e999459bded79525411591b5364aa5ab18992acf727c690ba7b44d0c5488a3292a0a93e4584a95cb329a3f6d)
(k 0xeb6340d3f28699ac6abaf69f9492c2accfd2f4654127e99d36062b2a2dec5868aa6d5e462676d585733fd234bc5df0aaea9aa281c93657b6d0e2289))
(k 0x27d136d023a266aa4a2c4566abf4b40af6d999795ee6e91a5f111164c97e28b054fa4a1573127c4fa66da7f))
(k 0x5db6c589c62b96e88a7c971926d94556c8b36d1134a7e8fa5a2ae4da2d7659cd426dc65dc644d8459ee88bd4195c645a22969fd1f4fb1cb9))
(b 114
(k 0x22ab55252d049b2e7fadb2513e338ff357ac446f47d1d)
(k 0xf7b6a5e8b08bb1899a24ffb6a6a97c4505103444d644415d29888586fa719fbfc2a623374bd414651287b8c3fc85719b64d9728c96e2224dbb44d53f4b5dabf2e4af8ea4ab3)))))))),
(b 195
(b 166
(b 102
(k 0x10365be4b138c9f0bf313b448dc64bafc9a92e4595e21f2f3acda3c84e9032f91ba421e9d28a62485423c8c24087fc850f38dd27f)
(b 122
(k 0x2855e8b2aca507fabe42418e6f92c42adea50a1a58a52eb0f54847f4d616918c7d24f93acb91e61e7d)
(b 142
(k 0x975c9632d4f40aea12549d2e4fa459327f07dac8da44932309371f5213f90f186462c5214c606af)
(k 0xfee344abcbb1d4719e2194145ea3fa8298a9b0b4952f284e9579f2263252fc9f4e47f5da742c53eed))))
(b 154
(k 0x97d0c9f3fc7125c7f1d6b1264a128ced2164b93a589daa5074a74e187a36308e25290a4c9127ca067f89b2252f1fe16af21e13b354544ec4c7f859f243c9b0fa89976973e50d1fdaa216a527ddabf)
(b 142
(k 0x2ac91a5e389da3f853bb4faff2067f9f20c2972c4cb29dda8ca944c6067c9fe2432d3fd0f3e5f6af)
(k 0x1970f3ac3aca74bbb47a9fe8a976759dae94a4e31362fd211c5134b8fb94a9a39865c3ced74874a42cb4955ef9))))
(b 171
(b 185
(b 97
(k 0x1cc2126c849565d952788fe578414d95c4054e7b27c3a842602bb25cf92c936bf)
(k 0x710cb5189b539c2848bf1ccef3fa54af0313a916978ce3995e5189738a4629cf2a51260d5498b4e2708fe288f29194e4448b3e4eb29cba15502a9))
(b 205
(b 97
(k 0xd2af2ec8b2949f1ec0d2af848fe3d93e196f5425527d212bf)
(b 132
(k 0x62712848b28c7f1e48122292a2a4b8693ddf2539c2a9)
(k 0x4094a5095271a9c933c41025d54936269423a88aa467fbe54a1364592ea1024a85eaa91fcfacb0711f55e539563a848cc72d3ec7152902e1)))
(b 215
(b 75
(k 0x25b013e5310eb80845aa5e25f84d5eea97cb55093bce1)
(b 55
(k 0x404f748413abb3f8af5493735135659aa7b956f9057a84a96590d2bd1b26c263011fe6abb1dd3b090e3579f2e1)
(k 0x1164aa947d1b47525e8491e558e6a10393e8a2a91e4ef0709a4794054a3f92a549749d)))
(b 75
(b 190
(k 0x80aed3132d093dcaf38465c5425d4a4146b24ccb549c30b2d65c9425184dbe49f1d6a550ca19f47f54b54ef)
(k 0x7b9d3014952925c88be444e5254a7a3de965565ea1bc413645aa49765854c2cef3fc2454a128aa5e518fe08f54abdc321))
(b 225
(b 55
(k 0x1e3591fc4ea467bc4c4e9967bc24fb0f774865d0e12116af70c841fd765195e0bbabade9ba74a18492d50d333e41f5026a9f35738d473dd5335)
(k 0xf14f47f14ea1c24e13dcfb08b659c2578fe84c8439a463e91e289024d4f14247f38ca738616a9))
(k 0x15932d01454a73e53d3ec09b5cc8d2f659ee3aa5a25ae91fd4f090a54d8fe4f9565195e082390413e92a53c2cf754cd4525d228a314bc81abb0693a8e7b8549366aba68721))))))
(b 163
(b 85
(b 166
(k 0x3862a71889909ee7dcdc969f72f4042fcaf4e93e559424d857c2c7315e9d2ad133309d809572b)
(k 0x969e27f3b4cb495193ec3ae6a85a33013e493a5e2fdf699c541d735809962ac9d354f77c896a627dabdc321))
(b 185
(k 0x1e602a52042fcaf2ea6ea5871abcbf404aa4854a89123898e652815d7f0127d31849369d)
(b 205
(k 0xf79abe5155350d38d2512f8a9daf107d98489529424eb845094e458f23f9020fb334bd122670d4853a779f709)
(b 215
(k 0x386470d25f013e448e1a969c67dc2428caf4a6023ddf24b9232747d7088093a44c8e1321)
(k 0x12344ccd2f0ed44c9c4266697a2a26e4e7fcd4fb0615295e4ce12759fe7bc8426ca15c884ccc80c4d473b53a7d899c242bcaaa3a4e8c8a4c24bf3b4fb91a24bb7b)))))
(b 187
(b 185
(k 0x222e1065c9622445152fcff3ade2f5484e304fc45ea5397614ec3c8e2a3c5118dc24318fe2aa96294511c4815dac63d47f8a74d5d68f1d67aa74818d80e3351ed52a521dab01)
(b 205
(k 0x48d132ece10ff92852a3d2170a8a9aa4e71a0b11464276267fa4ef114a9ba327197e769e215311274977a9ef15096b2ce3919ee53976136b6c8d312764255cf78a84864661205692c5f709)
(b 215
(k 0x9ac6d133dd211e305098cd5d67fa0a89a3208b52c6d192fdaa07f96cd4a33c4e13a647010618d95650a62484a14b56f61d1b918e309)
(b 235
(b 180
(k 0x10b0f77a997151559a94674a2a5f8a52654e48cfb29d0b2755f012468c8fae103fc8d123887f5d85294e617d93709)
(k 0xafa2aa2a5a7a5397699c44cb49ce32268ca22a59d7010af48cbb7a8fe80c24455ee9693384852def157a9d67f91144cf50a52a4c24c943233ae0335))
(k 0x212f1444e13eced0bf578fb010a58d95e85a4e0fe7d2942251eaf809c335)))))
(b 99
(k 0x22a9b86bc491c04ed15f9aa46ff07ca129bcae222ce7cc3521444a727490c06460af9a90f013d5110af9a9e288be44d5674ec2636eb)
(b 203
(k 0xa9919e30b3ed1b080a435795890c8e4e77a2a769ee8d880cb4f53adf620323214bf3ed7b384ed3ae166125a8d94a7a9215042bd3588bd4e185848617013e5d671)
(b 183
k0
(b 211
(k 0x2028ccac849e24c94e7081f4bb5721c559ac2d530fe51a46a9bec0a9524af4ae027cbae3689a4a8aa3270a12227094651b25ca345489a7692bc4213019d9daa19ea779018dcd61671)
(k 0x3e52146d374ec26e4625c9d1fe127f8e6439c253c2d2b)))))))))⟩,
⟨(b 110
(b 162
(b 76
(b 179
(b 66
(k 0xa4cdd4d44559448ceab16a44a8455d154498299)
(k 0x7f22410eab4493221d42532d41fc369ee0ff49445232287a8919d564ea7a679ac4c93a9e9460aa45039115124e9024ccdca36346707d563f99e770a36ea063f86e299165093283))
(b 161
(k 0x1234dca32852f25b0b)
(k 0x12366a24a12741323317e2a5245722d1114d5667907551154c9424493a5483ed32b5224532a50f2748b43088ad52f4ade6536068d8f254a460ee1dad45f1e4a9879194ed2b48df68d)))
(b 111
(b 100
(k 0x4c91277076419167195c8121c6f06566a764590654d0c85bfc0ce7720d324e9022045d1344521c08b373b97d131f)
(k 0x448ee4e9ac830454c8372a506679c666a062224d264752048321d595599c224de4187e13a310fcd625a452ac4dc8a992345140cee8b))
(b 86
(k 0x48d8d3fc149159758d85ab24093a96c7c1863e33a0d7902fa651f519623591629c544b48a112a3234a9668ce299160775185621a248b2a47f234852863eab)
(b 121
(k 0x3ba747522c7120c792148d106234cd204fd05f22a2b1f42cee992a40af156691a5493a4c88a902772a42f85de2a57718c2469064c896a322e3e89)
(k 0x48c6f106509324ea7abc9fd150678a8fe968ae3b86e22a8c8f9fa7daf285a2a8b)))))
(b 82
(b 126
(k 0xa6bccf750c265173b8de9b90a9d2e4ff25a798573fd430b)
(k 0x12137ac45590a23e43a754239a6a7f972274ab1cd3d3bc34374f715eaa27e7746a4648d1d05539a4644a7f5d8fa16f527e42b8c36cee588de1ff0b419c72d))
(b 186
(k 0x2366e93585a471f077608be8d13550d82919b62868922c858595c1bde66ea16429724ed34156873049da1c94ff039b6c573fcee182b5274893fd2342d3711)
(b 178
(k 0xdd87a84b92dcf30deb696f2146447d826e8a117e4b0d142859727998217d6f15)
(b 74
(b 202
(k 0x2d48546ca117cfb0db4e96e8896315079bdd6a6da2239c344e90a50b8cb91825090a4a9eed3)
(b 210
(k 0x22a730a14388ab750b6da06679ee6b091ae5ee6ea16237374552136d0d37687610d686a42718093215ca247942d191dca34dc4410f43234eeb7)
(k 0x8dbdc453742d5826ec7c6e9eea19b6609ac8fa1a2e4f31dc58d363babf1f8ac44b7)))
(b 66
(k 0xdda19ee5c9428dd848f9bb250a186a461129b0774d90a5c9cc978ac44b70894c9564b8dd34d157992a5c888a251f334dd4850d5096f4d)
(k 0x1ae2a8b1ccb108aa14d65c91260a6c275c6588d67a8e6454dd2753677)))))))
(b 112
k0
(b 137
k0
(b 126
(b 162
(k 0x4549d0674c8ac93c2863e8591a4a8f27d9fc9937a2ab10274f73d55d1544e3e62a763a8b4cf48159515459315952543d1f3ed1504eb04ee3f9061d46546d0d1fc892fcf532a3)
(b 82
(k 0xd28f92f0e33d91b170d31f8da06a126423ea143cfb3cd46379024e8d263b04b90898f9627998e4593af703b84532588648da9947d2d07b97a37631a28d9b67aa6b3b40d430b)
(b 117
(k 0x2b9bc20d1615c7757d353cce93da3a14d71c5cfb46841c951d0e350ac221a4a748ee5f4ca8cc7)
(k 0x25c22b1938e9a92a8c9b1bc7e8e623a892b5365a838e9b195198ef72c41dd1f1f9c6339164b93250d1d38c8b5349731c9e086858d69736c734b48322c286c29b3a4de9d))))
(b 146
(b 162
(b 82
(b 104
(k 0x26af7b1a771f4bd0f22290ab3332430b3ec485f699a161dc286bea3c352131d3b8f96297d245361a5666a9789bcac50cd22f922448ab1f4bd0fa4897c4642cd)
(k 0x38d16a121a23e772252f42dc67da8c535946f11a19a92b28649950d33487379370a9a4c7d0b4bdc6b1))
(b 86
(k 0x13790b351528499274b10a19dcde4487645acaa308d669167fa421595268e91a2467304a322e3eab)
(b 100
(k 0x115137868c26662ab1881224616795711089454ab06a2c16aab33c8a399a23da643ecea2b33147d434366e29299689bcaca6e978a3a24265829aa8ea1d8c40933594ee3ee3)
(k 0x565358f99aa482666e7313d35334cf1128b248a4c550f48c09da4cdce667ad233c7cda276674bd5909d9ba5697917494d4cf88aac91))))
(b 82
(b 144
(k 0xa4a2666ab2553f2149b484a90acccd5666a7f3524260aae9f8b1c5e16a5a5e87a840ee992255687942c7)
(k 0x19a564142ab2e62245db46f1a1446eb354d81125f4caac8b26d8f210c9a193a4c8a10aadb4ee2faacb909d5090a349729b88a765899b0d))
(b 94
(b 172
(k 0x1172244717c8b9422f699c5d12799ad3b42c9a93a224611bd3522d3721334f703b943634e935485593354742d1287b8c4dc893b83b9ed42238be689730d)
(k 0x1639ab8d0d48c8aa424ea1e589430b11658a1e267354653f42d0f2e5c6799f6f7))
(b 78
(b 172
(k 0x4d63f63519573306d3049db1835d0c674da62458a13050f38c9b117999c62650b60d8d3b51c54999364e9173cc51de687b05470d)
(k 0x16399b8cb131c2c2a38a956639630b21a58946051cedb66f584ab8a98e28cab51d2f71b040fb919acc7a296226aab28687a8c912c5c6f7))
(k 0x8faea97a4a7b9169b182b109d45b1ccd)))))
k0))))),
⟨(b 181
(b 69
(b 72
(k 0x57bd4fb474a940427e3259a025f93663826d3ef52fd5f5f1217aa167e9e2a59da69)
(k 0xfb45d0b2a52b3b5010af4d91a549b2769f75713f7ca1a7e886abd1d7d9da2a6039702039d7aa355e559664d9061dd0106d7e989db5f0c7518d28088ba34fb579da89))
(b 89
(b 67
(k 0x80accc70f98aaee8ba1a7d9174489faaef9404fb47abc03b577c9e2809fabba1aa1)
(b 87
(k 0xd2a134c9727c1b469125f2869e277a227dabd01)
(k 0x39abcd91a4c720c71a2688a027e9dc45c521c87cc5d2f2888a24a8404cb67d86d144913b98e1cd420b33b9ccfd45cab2a49726cc720878c34fd404d26b)))
(b 73
(b 175
(k 0x1f27f03a7aa169b4550d25a7293713364392be8695efb)
(k 0x10b3b4fb07f9aa7e7ea427d857a52014493c6b0a13f847c4d0b578f542d36769f6610fb3e67e97a02769fa284f9395192bd434bcd91c257bee9273))
(b 65
(k 0xd6bf34cb126c8913e618e6c710b3ee860fef54f8b330cf93957e770e51d8e6559da61a4c2fcc23f9562c2fb434ed399ca48952d90809fd3e42d174d87ca6d5269)
(k 0x7f22473074a9104398fe5488259166158365103f4ee7dafd0d26d664050b3ec4fdf6bba16d945d5e61)))))
(b 91
(k 0x15e3aac4653649311b58bb477042a1c973595e3bc9f1d4ee329068d034a3d5e429fc3e46b36882779ee1289330cba24857c4cf732a6c26e498a8579d51e3287aabcf93867e6191546dfafb)
(b 71
(b 175
(b 96
(k 0x8a9c6d33d4479de32be41b6738295677b842bd2524df2859c27b8bdcdd1958d574d6226db940f5ad91cfe0473fabc3a478820f53f926869b542778cac3)
(k 0x8f04761a2270c4cd34d4db0f5479ee3e4f7729c26d9fa58caf32a1a77a3439526a90afad9ee8695685850b0c8f42dea779fa0ef4958cd32bf0d3bdca7f))
(b 167
(k 0x2233b09b94952a1bc51d3b494c8454bf43d5da5788f54a6e59d574eced30c1d91f5f3d4e54dd3735)
(k 0x16714b8889ab964261cdd152a40fed33d4f9414f1b38f94d4ed9ba2b1b072be4c3404f536c2975ba4bc43951e32a1a809db35b38af9ef49546ae26a24be4ed394f53c4f72763aabea98d6659bc4cef)))
(b 51
(b 191
(b 82
(k 0xb30ea7b912af31c7a95e4da425989f729a685)
(k 0x22a7915f70a3a88994f10b38ba167da4276a140579ed3646ae4924f9561cce542a24c3085acd0a6998e22aa1924652ac7306bbd88e39562719ef1130d5e75))
(b 211
(b 82
(k 0x10d44ce51fa8ec2d2b0af7a97e6c882a15a67e98f17)
(k 0x30dc7173ed0b3b4e13f4f1085afce52d9870136c5c9667691a979f6d3101619e230da6769b67d90b45cf1589d4579cab5a028e885c75173f5b60cb0b4bd2b3f5e26b))
(k 0x4fd19414f150d014d5113f53312a90a3abfb0ebb842c44fd9da263288ec84fb44ced9fc2c465de9f8e5406ee5c8ca4fdf67ed2d17)))
(b 191
(b 31
(k 0x792e4729266d9122d9e2618a28516685850abcd361956249ca75078ae536599da1dcf116cc7364853b4d665)
(k 0x1251542c5130ce50fe3c9ee448a21ea54454e53595647a3442cc339652136e534d0536ce13648d8b8d9474e13952f11a4dc5ce66d13b5ca2e9aa22789ee65))
(k 0x25f113dd014351b2e5131e4510f4399b6729d4769ee0e535d7ced899b265)))))),
(b 163
(b 111
(b 162
(k 0x222a59c67f33cbf27a32e9d53d491d62640a3e25a9f76d345562244a96869aa6799c8f99e0773f8e33d1878f99f6b3554f26a26a591333d6b3b4ea0e4cf44d3a29e712051293)
(k 0x3fcf52d4651d274b729d054e525434d31117188fa153686b84cf26e12d49b8d35535c21271d4b54d1fc9d1d4ef6c9e2ed))
(b 119
(k 0x88b0c214af3fb845361ea594b43d3148e5e8ca5a0529d2262701)
(b 99
(k 0x197013b479224d934cab25a78a0293a1a769ce3cb0c11301648be6d9a6b7)
(k 0x202a52fe14902e706197f3714846b264ed58f2404b130dd69103996e9d39d23809a696a1a6784c62273ace5fc04f13b50d3659289))))
(b 151
(b 162
(b 103
(k 0x11aa7354871fc9893e7288d8ca8f6586546d2f5384d51e4395c949069f6ab14d9224378ce9290e53adc57d43388caa79220ba38d3d1250a3eb5)
(b 187
(b 213
(k 0x1324e964950a4490c32ca444e89a489028918a64888b949d5f8991ccc9619c41452a408713a9052a912a1)
(k 0x30c5badad5192894e4b4862ba48f28481274c31ccb7a88c92dcc36a842a44a18d84293a64afc52ca2b744e3c61e863898626481284713b861a64c5286362bdaa0d9a7afd1293))
(b 124
(k 0x938e2992242234f428ce43d4347d1b22526b5)
(b 152
(k 0x1292d42c542619aa4881c5229d3569f1d48c30d7e40942969aa3552d46d6b1f)
(k 0xeab510a6496e46a848929eaf95f8d912712451f0e25c4c94d55f1ab292de1e44ac68d82fd3271204a132cb713ab5a868dad63f3d)))))
(k 0xb14b44956a9a98a2855296986d50f16a91d4b4e307f5099e54b941fd6296a7261aaef18da32ff3a4d319671a5b05))
(b 147
(b 162
(k 0x445434b2fccf4bd571c48116e5f9da67a8e790a7648b3a957e89246529da9692f52c9119e89a5e44c8d7e58a6443992a9)
(k 0xf2bf2c47895e65962679930d2dca9065a3542408b2588f25b9121a6f15f85293ac34c95305))
(b 119
(b 171
(b 162
(k 0x15f94a9b3d3856b3a52318f5353a509228dc4c2fc7f206da4ea6289874a44a52fc95204ee6acbc46d167090e122655394aa9)
(k 0x111094a9e4a0e997b94e34562286a5aff054c448b7099705057d6ad526d161fca926e228697ef1))
(k 0xea9b404e5324a9152ff4fc88a1a7f8809945d50d522aa4448e2a7f94e6aa7e7887146c911225fc643894a3197e3fb94446967197e1dc91224a1c3881abc8c1ca7788a328e8abcc6366abfe032f))
(b 87
k0
(b 111
(b 171
(k 0x1114350515288b84d50109953a50922409c254a3638ca9948ea27a3caeeba9927f0a798b3d4f24446d1e53aa62301152a48afd353d33ca99681fda7015f89b33c7f3646caa622f1)
(k 0xa89b3114b5194a51d1da8e9a672c34a384915f94a8e9a9c67a077499c4a72059e4b45965a94a9a3bc8d3546dda0e2a7c6d2355c7f3555301))
(k 0xcaa746d2d589d29aa5f01414f1384d5)))))))⟩⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker1 : ((((ClosedState 279 (0x800020002300080000000000000000000000000000, 0x400000000000000000000000100000084a9c8000000000000000000000000000000000) ∧
ClosedState 279 (0x80000020002300000000000000000000000000000000, 0x40000000000000000000000000000008429c8000088008800000000000000000000000)) ∧
(ClosedState 279 (0x80020500300000000000000000000000000000000, 0x40000000000000000000000000000404428c8000000000000000000000000000000000) ∧
ClosedState 279 (0x20002300000200000000000000000000000000, 0x40000000000000000000000010800108429c8001084000000000000000000000000000))) ∧
((ClosedState 279 (0x40030100300000000000000000000000000000000, 0x4000000000000000000000000000400442cc8000000000000000000000000000000000) ∧
ClosedState 279 (0x20500300000000000000000000000000000000, 0x400000000000000000000000000008044a8c8008888000000000000000000000000000)) ∧
(ClosedState 279 (0x24100300000000000000000000000000000000, 0x4000000000000000000000000000442442cc8000000000000000000000000000000000) ∧
ClosedState 279 (0xc0020100300000000000000000000000000000000, 0x4000000000000000000000000000412452cc8000000000000000000000000000000000)))) ∧
(((ClosedState 279 (0x20100340000000000000000000000000000000, 0x4000000000000000000000000000440446cc8000000000000000000000000000000000) ∧
ClosedState 279 (0x10028002300000000000000000000000000000000, 0x40000000000000000000000000800008429c8000080000000000000000000000000000)) ∧
(ClosedState 279 (0x20500308000000000000000000000000000000, 0x40000000000000000000000000000804428c8000080000000000000000000000000000) ∧
ClosedState 279 (0x800000020500300008000000000000000000000000000, 0x400000000000000000000000000008044a8c8008880000000000000000000000000000))) ∧
((ClosedState 279 (0x28002301000000000000000000000000000000, 0x40000000000000000000000000800108429c8000880000000000000000000000000000) ∧
ClosedState 279 (0x8000100a0002300000000000000000000000000000000, 0x400000000000000000000000008008084a9c8000080000000000000000000000000000)) ∧
(ClosedState 279 (0x820002300000000080000000000000000000000, 0x40000000000000000000000000000000429c8000880008800000000000000000000000) ∧
(ClosedState 279 (0x90020002300000000000000000000000000000000, 0x400000000000000000000000008000084a9c8000080000000000000000000000000000) ∧
ClosedState 279 (0x20520300080000000000000000000000000000, 0x40000000000000000000000000000804428c8008000000000000000000000000000000)))))) :=
⟨⟨⟨⟨(b 190
(b 171
(b 116
(k 0xe230c4d2f1b4f778ab4b71fc1fc714f824cfeaf0fe80acc9b1ca540e3092cd3e36c711fd094a92e75)
(b 172
(k 0x29a4e8eff709ea6c976aba66a90f750d4755ef73d0a99685ad52e1395363b95a5daee5bcbc27cd65d93709)
(b 179
(k 0x24ca94dc64e51fcb316611b70cc464a4d530136c48e6309)
(b 186
(k 0x23254a0245a12834142a50686a0284817536a94dcbb534c9829fc20d1d435c22a6024fa266c91310647aa48128229eff0f22bd9cc24fa6de293)
(k 0x1527f926bcbc5094c5434547a92698a870136ce5059a8de2829ea1fd3656846c9a9f2549b505052b612126ad1c4950a635936389741ad5e65027ccaf520cfe5b8a6499a55357)))))
(b 162
(b 116
(k 0xb512d2151b3a8fe9f0feafa5e9194d57d2359a54106b376a26104b53fa5e9914d76ab44253e4789eabcb71d94697828caa3fdec2ae9f91c251b4be9a890ad27dda3b8fe99a369ea5e93)
(b 95
(k 0x1ea4fc24d32cca93947a95e8f96697c8c598ee51819dda9f44d2f4492654b24236f58488a2da2a27d661fc9f24cc328ddab5)
(b 88
(b 111
(k 0x176651c48323c1c4eaa3214224e2ad0d376a26930ad98a5a0f6657a94642926a9)
(k 0xf513ea4904e53fd2d1233f8ed2a59234a24b30697a95e498367285a4b51b7f9c4236f5396be69ae60697aaa4d39196653448d3ea92cd9357))
(k 0x5d9db2342415a59c8eae389fe84c7c21d665791e5a93e2a51f51837aa4ed49cb4f5))))
(b 153
(b 152
(k 0x24c4262a69a3e9f25cb728cb313e498de4290e4792e519672d)
(b 166
(k 0x2d5328896ef50222476daad7616b112149b3fc4edea8aa06691553e1eb114ed3f4b55e89)
(k 0xaf4f4b5394f504cabd3d7a9a670a0a869fc70acc7885dbd50d414d30c94cbc5121851f215290c997c45c2222af434db3d49f2ec47d118cb9494bc5269b)))
(b 177
(b 116
(k 0x434f504995c854da7aaf81c6e29b3f8d6a6966f10d62ae894edea9c98e1ae8a55da70904dd158613e4d90e41d146b435e25988ebc51e1129b27c75255a6ed)
(b 156
(k 0x59c27723999a67684f96a34c2423d129b24c5c8ba34926a9aba2c348af4da46479265483c5366cd5cc323cd33f89f48dda99)
(b 126
(k 0x25af14ed1f4353d11229c2422d3e172832d5324a95a3c52d49a76ed)
(k 0x12d5abf50d0b5498a0a329bab9b62bf134cd57969fef109f94d1e41a1a63855e469947c4a51f2d4ed36ed0abcb51f57e826d8a709))))
(b 156
(b 207
(b 152
(k 0x1ad3245c253f1508b4b53f23)
(b 96
(k 0x19cf10694f9761169f5797e132af3596747a244ce121329f3c5312fe465da227f1e25fa2293)
(b 103
(k 0x22d513f9945aa22648ba2a8c247a24459272d0891a516bb)
(k 0x6924cb52dcbf25c9907f2ad324592a4b83aa54990d6b38671ad7e558f698a255e2469f9fc714b4388aa9ba4617e6722d2d4448e892ed3f09))))
(b 189
(k 0x25e890adc25124d8d69f23c9307f4f8a926c6944a7e918e25a81fe5b6d1c6ce8b15e4d9ee49891cf53f3fa5e54a649ea5e62a2ab381ff3296d6d5d59e12bf)
(k 0xd69b3b4ad152a2a128897e69835c55da414b4424feaca2a9e827cd68b4b55248ddab528e8883aa7d672fe76769c4133099da5a7f9da5149b1fc8f3b57f3f)))
(b 168
(k 0xc92bc3853288a6c4d9dabf1234c9b69b9fe136ff888f15f9ac82a7696946498e2224713b57ed30d35f95f4b56a6da7630676a65929b9ff3f0f1b3a229e8225931359d7f33)
(b 207
(k 0x53415112fcb3082d0dc29897e9b272888eaa0a0a9896e1b298a24db5045693e57936bf414d7090446129f2ccd69682156b374792e26ead4b505698af99cdb2d4c90d6b5a77374d946ed)
(b 189
(k 0x32612f72dcbb4b50520a14d359b7093962207784b954d36d7e89)
(b 195
(k 0x4ec4328d2d504504af359ee5146b424d376a726d96ebf)
(k 0x4dde284e3d5f53c44a8d2d076d449b4267696c1426dda136a2e3d3b2ec7784a5a08f4dbb4af394bb1dd3d2ce6f111ca1366b2b4d327dda3b96e09b67e870923d1336c11e124d91e3bcdd12bf))))))))))
(b 195
(b 144
(b 166
(k 0x27c15e899b9c24298f5925c5853e8c93663972137a0a24752d4b157c0c16a9f3b4ea5692e4db0c429625a8a0a0cf52fc976c8505a69f6389ba151d5242b31720a655e7f)
(b 152
(k 0x1b329454b330c8e986147414dd2d6c966b52fc13e9394a5aa0b4cf5)
(k 0x49c752957c5ab84c323a449867090f3fcf52fc24e328eabcc338cbc4be1e5aa6e7fa82929ea969c27f0af1fdee44a5296a329ba4a475264b5195652f4953d4dd1d70a6c28d6a8a97e69a4a868feb3)))
(b 95
(b 111
(b 85
(k 0x4349b4cc3f92696a2a471b68aa1221a9b455e2729ac7d9da3aa12b1)
(k 0x126d3204ed0af358ee769434251223686b651f3f86cc34f511d86bb4e547d265d0d344a32225b2588ee769941a70d3d4e549a122d83fbd4fb3952d4355e8c90d3ed2d454f50d33fc25b275))
(b 121
(k 0x1064726cd33bc3861a7a9ca7891e8e9fc869e26991e729da93078ace1a84884abdea76884bde2a6b08ab651931d3e0f14f974751b55e89)
(k 0x1e3153b4e51e23fa5ef54641dcf53f962329366d83fbd5090851d8caf1115768cadb35d7c76a524651544c5357f0d4a5e2729ea17f0d7ba2e115789acb90b97a9fc46de23f9d4651b61337)))
(b 116
(b 166
(k 0x13e35a144f9d4b726e289da0659bb1c77214d93fa325b9b69508acdde2729a65c9b25a9b689)
(b 154
(k 0xea3f9b294a541ae2a4d98e949ea77a5a8546431e267f96a76a245a8b5534ff44c8525ce20e2ad214c34d9da93)
(k 0xd336cfd3d4b9464af0474d685769b71515e7e81fd66952b61ad90b2c35158ba5297a3ae5)))
(b 88
(b 156
(k 0x24af734ce54b43fe4a96cbcfd4f42262e7eb644496a4d8fe24c7f4f9b2f13b457a6e698f65c83f913576c9db09)
(k 0x25ad33b51b3bd0f36ce525e778fe8d9367b96676bc4a29f64da7277a5a8798f0910936662319b651966a8847a14d37696f15))
(b 179
(k 0x6d1fa59a127da5445134b9076ca6d6b9a14b59ee8ea130f16b2b5f6c9070becb3409da1b2fb3b51542a12b5)
(b 186
(b 67
(k 0x5aa24479067a98e572e43d65e84bfcb312e47b644d966ed087b661a728c37a9834bd434c4ff789fa2d5da93)
(k 0xa0bc5311d4573942c30f435e29304dbfd3d44c632ce32a0843d47412cdb23ed0998b84599624994663bb4fd))
(k 0xed434e53f51b4643f9b709)))))))
(b 200
(b 162
(b 103
(k 0x1feb34650f42494a32979c29691284abce53d44765a2bf311a4b52c4b320e12729927f0ff70a8c7a9266496a41a1e51932f1)
(b 100
(k 0xe52fc3963e4bd5f5f96e989542befb948e670912898fe5bad43ee523f96f0f3b4449da599c24b489978feff07f409265683bafd12c9)
(b 95
(k 0x3ec3497f09044cc4bf849fc5fabe8ca125790eb324cb10b32d9da78a1210afd4753b21cfeb5)
(b 92
(k 0x3265ed30bf38bc5032c40aa8989894c7ce14edf647ce140cf14ec494a671ca4e2af)
(k 0x252891d4f51da3b4b53ec7121d16878d2ad2cc2fe12769ea979ca3d96e07f84ac4751544b57eb33c52faf9092be97a8eaf3b4253635facdfe17799c24753c4b74a61e95)))))
(b 106
(b 144
(k 0x1372d535454f4e50ff1d2a4f51754d95259c543990a4b9320774cafd41267034484dd04bf2c52d17e58a5446e825fa24ff09)
(b 156
(b 116
(k 0x145448fef1051264fe459124bc24e5)
(k 0xb95148f08f2264a8a9254bdfe84c4444a5a479ca3da4a8a9a6455253ed2f047448d70998a2c0fe4784a4a78a5a499234b4c334d3d3947bb3a2a9789b424fb225154be6299))
(b 168
(k 0x2252d444969fe59a3e8993728a58c8d414b5f6e143d3d394bf)
(b 174
(k 0xbaccc7543cfb2fc029e3ef7118493313388ac65aa6eb0c24ff2a5e26d91e69a251f2dc58a22267093ecb11c68696884cddfe0a7093ecb12e47b3de622d4fb254712a63ee1)
(k 0x11184a8a479a6fb4b51936c15c8b499768898e5fbc4e5)))))
(b 92
(b 154
(k 0x2e4f7445365492ef534c4cdea648d65a8a32d5a677c341a651afce2349fea18fe1732d4d92e21d530f)
(k 0x2adeac34f51d3b49712976a1a7ab4c8883258f112d4db7da668d8de8c9a62d5c6073b690e699fca69bd1986871bb42c65e8ea331f584fd06f4d9f676c365ae1))
(b 113
(b 146
(k 0x2229b28cb143cbf23c1eb2d435434d97e589fc23d5217e88c54f54da5e89)
(b 154
(k 0xa1a669ba1a9b1fc8f04c9fc8f4951118536f50a99697f0f)
(k 0x10935bb44d84ddea9b3fa1ec32dc8909b7191e3f9322127f23dda7ab4c225fe379b6478a29fd2d2c533454456228f38c84a1a8aa2228b1d7f9bd36e1)))
(b 120
(k 0x132ab3fbd41375d88a469e90e44612699c68c8ab23ca32c65ae10f53f99256946698892b57ef1)
(b 176
(k 0xa1a3ee51d4b305fab4b335bc4b72ec8a9e2b3a1a7a9c67f97e17ea325c9926da68912e5195255a1a5980df1fb18ee81264548ce6921536e1)
(b 197
(k 0x26f0d8ea5ab338c4391e7fa5a719111fd2d4db84bb1c696858c6d2d3f8db5dc242ccbf8abc42b6125d9629795296a1ae506f47d2d70a5e5984dacde226cbf36d112c4bb3c4157118a9c658b961277)
(k 0x3ba24ed21cb330c92a3a599763bde27f2dc47d11478ee7287fc4562869c6e1))))))))
(b 171
k0
(b 160
(b 162
(b 116
(k 0xa256a54892d48f1665b912a31fcb1084ad4b358cea448b53fa469927a618ee3f9f693)
(b 95
(k 0x41946c9394a9424f558cb11a41d47f41946329123591e5883ab0d26b5)
(k 0x1272328ce51a4b316a349ca64aa4112bb325525992322cc934d473b0a95d966325467a9621da6f49cb4499ca6992a5899284966146e548cfb1195b92645ad5531f)))
(b 159
(k 0xf508fd0e12bb5450d3853d474132c92d5b28f15170ac4bf026646d94656a84916648d95fd1424cb9479daa197e58cb414daba2cbf569254754d518a6ad5254752d464c72e532d3)
(b 168
(k 0xe52c5112ecc336428e22afc4d1f264969caa2a4a789761bdb24b932a934c6d96a7f97e969a6b3)
(b 156
(k 0x2a4e55141134d4c6264ca368cb64d311628ad92651b89c9416a993fc2411ea945a225fcf41fcbb5496261a132d)
(k 0x47c22d6a8f9267faec9931cbf05facd2a4b8afacd3251b4c11ee15497650e12699125f858bc48f172d32d5db2d)))))
(b 144
(b 166
(b 87
(k 0x19dca9f033c45594fa065fb652325c1fd3e55b1c20a7f586b27aa8241541818f656d235752f50c594f6bcae2b6ab33326691a8757137cfa5e3dd8e22af)
(k 0x1034cd2d48c3fd2a464af4dc451b0b33b84dd37113bcf5504650b08e6871b13e7f97e8fcb55e0ee992d5b24cd6346d254f432a3f2d4e58e7f))
(b 110
(k 0x27e329ba467fa22e1364bf34d15)
(k 0x49c74aea5ae14dd254544988924db2465c28ea4aa9051a4da60fed34dd2d4555e72849abc7f30d3654851b4d15394d930c26d0a499b27f2a56a91cf458ece13363af9639b95161dff2f)))
(b 156
(b 166
(k 0x9f88b649734cb713236861666a2a2622af30cbb57c516ae9d97e9684d8fd722ae8946c8b2fd116c898d5d452fd114b58e7f)
(k 0x2ed6a9dc94e5454225ca928fe6ca6430db2bf09f97a4a89889b0d2f7285166ead951abc4d632c72f5b5156cc4458e5eabab2779ca4b92f4444da5ec331c97565262a25ca6d25394ff2d))
(b 168
(k 0x8fa5ae144cbf11f70acd15444d91367297e8f8b16cabe59cf4a9)
(b 174
(k 0x15f592dd112e44f5eee557cff0a1c45368fabe7f952e14b455db66c8d95fada96a3e58ac29895e638ae9729b264c758c954b4b722c14d3e559360f6aeccd45579767798e8988abf09)
(k 0x34c64db57cb52cd293fd3149426d2688b944b5c309132849b292a3a5fa5b1b)))))))))),
(b 103
(b 147
(b 71
(b 120
(k 0x299972512311e458fe85c45317ab647ea22e14142755e2aeb26a8b64b4f543e6a11f4d889fa3648f1bcf509d3d91eaf47e46f9)
(b 90
(b 156
(k 0xe547496a4692be51533cd9125bc9b25cc44db1f25ba4264a46ab99e9dac735)
(k 0xe188b24385157db6d0f48ce30b3cb51b485fa88a6a71b94d909ac8ce55d9969083fa94af07f909aa88b95722ad92f9))
(k 0xdb43a4a7ca223d8c23fa46bb25ce10bb7e8468f6af27ce18891571843aecb70bb87a2aaf26c499c24b99643b240d6cb579364996e43c8df2ad)))
(b 121
(k 0x4b596fd3943e51a3d8e22ce710a48942c39569469311e4488f59d0b0e4ca454f51fca538abc888791ec6f1c43ee8e9194a8f22457a463791e96a35f23f93ec7)
(b 101
(k 0xb93fbf41732d7ea2d050fd5d91a7aa1698830bd5b24f9cb1102eea32d464e57ec7c7ab8c2bc9723d8e51d330e51a044abe46c72e4f608f88b1db2256a9cb41858e47c8e3ef9)
(b 171
(k 0x1ea459ee709b28694e969c6554b950c5d365f37f0e57a94e969c686a0a2bc8f31cb91fc7290e4dcd5f367)
(k 0xfd8a9c2db4b4d93e4456fef50fd5c95e7da3282936858fe394cb3644111ef91fce37a9461052d3d5b75f1fa11ac7454e532dea539c659a3e26a9b3641ed128f96647847a439746abdf323)))))
(b 171
(b 67
(b 120
(b 181
(k 0x42686aa91a6cdfc495ea849f26911b444d57cd3c1ab357ca1a849eb67)
(k 0x4ebe4f51fcd9424e10d2749c28aa12559ea3789d23cd5578ff350d91a4ff6beae0af46c549d354b9116bba9a6a9a6a62bc734c48f276860feab1cc9d08b5794b1526c1a51647b569f11))
(b 110
(k 0x1728abe509384d538cd9)
(b 90
(k 0x1257a8d29a88dbd5157c94e6aadce5384d933c8295e7c9ee988b6938f6235b226af5274d523691a7a92be4d2bb)
(k 0x1237ca9c22c8d57adc9d354e133c11653abcf746aec0bdde686ab9ab237c87aa349326e22cb))))
(b 75
(b 97
(k 0x3e5670f7a7aa63acb33e4c9af945431f2569263f9c645857be5153843b4258e69)
(b 157
(k 0x936c9c68f384f9047abccb889c271c541fd7251962329115d8b922d5a71b941728b72a3a708aacd5434754f7c9c6d5)
(b 177
(k 0xe11c2829ea8f1944d5963f946a798a70b944d5ea71a220e95d9a54324c1a4aac72cdf2d5)
(k 0x8f63b84b32ec7f394638a2bface7fb06999732f0c57087c92a135245d55c8b3ad961721291ef922ce33adab43))))
(b 59
(b 97
(k 0x697ca22578fe729352bcf97aa468f0578d359495f20f6af0af5b9766988a5a71ab41a4af7c94e3fa5a7589bded5353d8b4c622c7)
(k 0x11129c954c4e53540af56d7cca0dbaf92af9384cb3651e5998e1f2d53952302de6af57ca2292a3cd31b14e11b15569263f906599764a821ea6ad728e33e53354d1536c456a68da4e99c451ef7))
(b 51
(b 120
(k 0x1ccf92ace14c46b29c7f48d1b3540f946916cba19563f9aa6918a2c857be4f727ce14247f4b4e33acd29d)
(k 0xca3c8e42bce529e868d09b275965d85da74274f6439aa4bd0df222a5a719a49193a6aaccc5))
(b 71
(k 0xf924ce1455231fc9ba744989724df24f9c60af63be4bb38d3a41ab44d596719ca7093a9691b38465a2a7da0a70d0cd91b272bde22125abd4c28f21c5a6f1b4cd230bb2de429ed0df28f)
(b 89
(k 0x91954f7aba5ea1855b1cbb2b523394724edfc7ca1a4e94e11e495d8399255a968cb37151ab9f65d93a13a733dccb4f)
(b 79
(k 0x1cc392b4e53542b69e1c98a59d0cc90c9638ba32966f72942294a9d)
(k 0x659cd8e3923c15ef7479665d274ad11413ead41813aaf64ab51b2e4bb3d8fe62862be4ff2dce127427b4f2ea8e1688a9bbdd1e65))))))))
(b 179
(b 159
(k 0xa1b84bb32d2329cd52628aa12539ab2f0ff294e16395a1155bb6ca53fce14b51e6a8a1a8a9cadeb731c2ec8f5b88f659ab57919847e9b6649c2f7)
(b 167
(k 0xc790a2b630758d3214b5152e6c6a1abe5948c2c721759b67294a64abe91dbc36c31cd9fe5284291d5c848d942515385394355fb1875bf66671a7671)
(k 0xf71094ea5e4cc411c5252cd357ba87214b47e9b651a470d)))
(b 187
(b 151
(k 0x26a90c14fb4948e98ef536ce3047d8ce3859f674b644e858deb0b0f59ab1a9d6394f091118d8bb3fe426aa8a93a12e5)
(k 0x23cf74156f07b7a93a614241cb1b7fabe71a2a849927126e9094e6ca32af9ca968714cd494ec64c44617a937719ff0b1467a9aa5385bc55b684855b842a2a2aeee17fa3cf514a969eb1535622fb))
(b 75
(b 211
(b 167
(k 0x1eac723d514e51532cd507e9a6368a93e6ccb50d10d3f9aa1b2fd395092ccdb8dbac4258ee3)
(k 0x6abac1318a7a827574552d38c18afb3fa6a8a9b6719841fb2d709d67aa128a9ca1faeb51ca322ce54d59671826b49b3a1a7e946eb3edab1b0acc6d093d4fe92884c6e6a9d))
(b 151
(k 0x1437ca22b19fe26b4336617211aaa19ee928bb32e16f5196929aaa18d97b966fb)
(k 0x6da2c172fd969666c8a63d5f24e9ca71a9431caf7d9c64ea86c90f54788ab84d9514f98892d3f4a2a5a45bd4b338463b8e16ff)))
(b 90
(k 0x8ab6d2d394f907cb550b49642eb0ab638baff0d55d96e6590b3147cadd1b32e428999ef50f57594a7f9433652d3fe228a9c2294b72ecd92cdb6fb)
(k 0x3957721354f545428af591ab4e3055a17117f9fa0ab88c84cb7586ca24d51fd251117ca8acb7ab1c365d6829c2969f28a9c6b3)))))))
(b 119
(b 75
(b 101
(b 116
(k 0x23dea97927111fcc33f539072a3d5e4b9870b09abe4e51cd1e4b98e8ab5509)
(k 0xfefd30cff15e29a2a849ca7098687c44126fd619ca11efb4bd9684bac6395e748fe32687a3d5f348ef3f48f355fef9121579867ca12e3))
(b 100
(k 0xaf30c12f58bad0a4484865e85225fe87b9425f1138dfee1)
(k 0x354eb224bf394fd1e4c93847f24c9525c7f92e10efd39497455093850a5cac4c30f72fd9b17e30a22ff4789f1a43dcebafa4264a5e24d2f445fe8f42a1eaf)))
(b 85
(b 163
(k 0x70b8e673d04fa25c70949c56d1211144d6d3f528f9648bdbe50b0733f49dff21090be4e1ad9eefb)
(b 67
(k 0xdb47becd27fa5eab2fc5522a75a7e63a12978fb7f8aaaf03e4fe8f2ed56849b61f2eb3fd5e5c9869b24297976638ee0fe8f32cc34d83e5aa8f1ddf68483faec3d6229aa3ce342512a5)
(k 0xeb11b7f9d67cc842ed3a52c243a9fefb0e3829ea15f2d15e58b94bb30dfe276120ff88a3df72f)))
(b 90
(b 67
(k 0x1365d29c5595e8194eff27e899ea979ca9d1d47912797a7e8198644a6a045d5cd33524d3624257a3697a5aaf8a4891fa72c9cfe1872731c25b11485c244a0a7aabdf6a5)
(b 59
(k 0x172f52bc2954625eaf29d1349ce14e9865c98c15f3f7ca227ea26978e67292a15f0f24d2752972449fc8791214f8894e97e3d3b46d4a758dafb)
(k 0x15e9d1d4a50b72949b1fe363a8f90849b59d3a692e47907c9366944c792fd3a1f29b0ff7c94a6495f21056f1e2134bed1303)))
(b 120
(b 101
(k 0x9d1094b93a4d9a4ab9e42168932f1f034bc5794e4a8d23c93e4e97614e8b22612510fb438f23d9260eeaf0c6cb4b5164e89fbe4bb4d91261)
(b 97
(k 0x57c0d5f1fd2f3ac71830aeca71fd379fa22918d24495b22607090bb4d95e3f9c22bc869365d9a4511e4bf0755f8f24da9e130f)
(k 0x14ecb4bc3cb928caf09b818fe7193e51842666909f2551b44d4fc614bd5e89)))
(k 0x4f64664a9c9d424e52c44a93a172e53c9f626ca5090b855e4d94a7f97e8981843cc6a703b98dca952c4b9064c854e5f81fdc2af71a24a2a3)))))
(b 147
(b 87
(b 121
(b 106
(b 193
(k 0x34a741a462248ea8f214ef4350b20aa3)
(k 0x6931ca303158d6734a86468928f072c451e7094e96a1a82943234cf4bd5959dc62428f7c8a4455ea1ea8f88a7a8ca1a6994e96834c54e15fd67718126ce8f2423916790a66a1a2a919a5f38f))
(k 0x1f2fd0a54793a4b946968fe4fa2abf38450d4e4b8e212172e3ca738c8f679c29782463993b85f6ad))
(b 101
(b 67
(k 0xf93ec8b3f4b7214db11a979727e90a511fc56d1e9193a5b90a3fa4eb19a42fe429fac70b1fa7287eb957e31dc63ed034341fd765cbf65b67)
(b 235
(k 0x444d33957265a2a8b07f7e96ea715ee34141c57f5796e48cb71c9163f81555e4e96f5b58cd2f90d3519fa4f976444e36c94e1549d11a2aabc393f4b71fdf2047458fe8f28dcabf)
(k 0x47ae4cb39415f5b5c96f111677ea1686a225ba9cbb0f56c9a67e8fe518f53f5cabf11531d5ee3)))
(b 61
k0
(b 181
(k 0x89a6af93f412147a35f2c728c242f93192140c2428f57be51a4848f32d0d4b4a738d9e2bd213844723df6ad)
(b 100
k0
(b 191
(k 0x9aaec2bdf25db1cb733c4d812536451a51e3395e3d90ab92545f9ca678cf579b6ad)
(k 0x1f25db1cbf3d4ab3f4b733c3e4af0f5872fcf54784b44af9394f531d36b925408f1157847be4d95f9ea4b5c6ad)))))))
(b 105
(b 71
(k 0xfd3eccf2ae479624f9b25bc4444d3667992e30f55b8cf30ccb31d1d4dd2e2351e25a87b0c8f39537464cf4dbe411efb4d4cf6193e26acf48513365cabf)
(b 191
(k 0xc3529b24104c8f)
(b 59
(k 0xbdb648f91afce508d2154e3ba950f)
(k 0x63996598ba64c2cd92fc8d166659ca38d1355d864ac8a9f2cbd0e1e1367b65cbf21d927da1618ef9119aaa6a93dfd0b17f7c9f643d0c4d9eacba1672b664639))))
(b 101
(b 110
(k 0x8d464bf27c8a91a9a9f28caaa4f9dc7e8c2719f2850be96888cf48d7c9c64fb1ccbb1e8aaae779f6d9)
(k 0x2dcc31fccb1c4bf4642997ea33644b5f253a229a93e589c205f1c5f2719173d27ca713daba5afb61996c7))
(k 0xe52dc23d6263a9c9b08f7c8571dc977e9c682acc4696e4794663a264d99e618a336412ef953b1ccf1c4695f826d1b0f1fad311ab1a7e86a5a3bb249f3643f5f28a9b28cafd669d))))
(b 187
(k 0x9abd4e90b98587b5f5112953b09051859927293536ce93950b5283d55e7f5ca3c325ca69a0a659f6a3)
(b 195
(k 0x29e7da94c74241fd8e4e94a47c2c4e8c60a51cb1ccb2e6127d9925b99e468274ff2133c3e54efb36d1e2350d33cfb5194411ea52349325c9526c9f5d946216e538cf53ecf94255e71)
(k 0x1f28f31df6a5072c451e6390b5cc84e31216c890a3c3f6827aa74955d9c6699965183dd1efb064c450b47c855e71))))))⟩,
⟨(b 174
(b 122
(b 111
(k 0x49a35092d6379163094291093af8a6589a626e1290a74399164f92643a0e849073fc6922d2727d365881863e3791634a6d42a9)
(b 103
(k 0x50d7d36ad2c5350a0a227b4db1c31e6aa089ca6d418fbfc5c855e3ea4a7697a669eae5365b8a4a3e9e9169b4c4cd638a65890f09)
(b 113
(k 0x224a550a5c24a6e409126b9467da6cb704da861226cff47a425893747c8b69a44e7)
(k 0x2de4f0f274a3295353fcd331c489ba374226873cb34c53ee1e8389141da60694ea84852050b3ec8931491849fead))))
(b 98
(b 111
(b 103
(k 0x6529c4de0e8c916891163293a8cad64661669089839168ca4c458a60ae9b8591e8694ea1)
(b 96
(k 0xe7193a48b28424e3e3a99a3b94291)
(b 89
(k 0x8ca9d0711f298be66a32bd1218f8eaa5a9e9122c3ba428c91f466129d)
(k 0x892f441e6eb5a3e17a45d449dc642997a45ba642858b0c7d374c4a14352127aa6aaf192c612551373a9174644eba642af8e62322fa4c731ac8b244b19e89d24477574a12c61271))))
(b 115
(k 0x14266c3c5090e8cc24b110942d2f52ce2899f6d3444ff2a42349a232509350b2a477214895763e49842c8d09668508bd236e826ba6229b)
(k 0x24f230a1ab99a849127d81a50f0f214a1055d12299f5d30929552b734cad)))
(b 90
(b 111
(b 159
(k 0x54a34a8883a2461a0abe9da731f1d531)
(k 0x535fea0c9d3b112b9244318de349261f90e48cdc2a6ffa89d2afa331f11f4292230842a243942c93184690c2a1465523ad2ca69722d9165b88b5751d16d4d0de43add25a891f4c5d22de3321))
(b 119
(k 0x44c1b68534becd34652f345310db3494a8890e538faa9)
(k 0x1cca54640579bdf61e9b54b1c910ad2851a49c872448524ca109dc9d193490a23b6d52b734c22491464a32a5365283e8925091698a828caa5fe1f644a5da6b9)))
(b 74
(b 194
(b 111
(k 0x8d28cd124cd3047428c2498f20e48d4893a42546a70694e97a3cb16459b61164d68952308a3184a9274932463e9b)
(b 96
(k 0xa904d3b8d207d1f23f172a4971e542bd49ca7093aae8be751a54822632971eca31f424a44a9b3869334a92849324462612891863e2f4a928ce7245a2b9)
(k 0x23e4b94ea1334a30933b95a2850f4656e464c553a4473021512b9284d14fcfb5398a5eb6c5393a56b4cc7)))
(b 120
k0
(b 202
(k 0x2de3e6d93a45926559a25e90e5698a6b354a30a154a326a8be424a92145f5c95a439f64258a66a9c4494e6293a5e95a55b4c4256e908a62f9aa469464651f2349d214d3344a336c9ba3f093ed4eb5)
(k 0x4245f212b722c9328cd50a92acd6b536ca88afc7d214244d5a8285131f4cccd41d211ceb5d25729b))))
(b 178
(k 0x149bdc25726b2c5270575b5729b0a9524bd4d9566296e0a929c7ca0a4ecd41d62870a894c97509ba45a0ed3)
(b 194
(b 66
(b 176
(k 0x5ea6cd32b4b72948d034a84cd5fc3099b675c98a9709128d6a4695a5bace4258aa7)
(k 0x11aa734cb72ae269b63596e73ae447c915a96e62a4c36d7262842c7ca35a96f272f4518ee5894a4697212245ad536046a14611e5b651ad4cd314b753d44286126297a4d89b28d6ae9))
(b 102
(k 0x15732b6d52b92440d331458c6468ee498ea84ad4c73140fab95499a4898a2be8d3454d5a56b19)
(k 0xb5294473ec2356ab131d0903bd9ab9488aba34933757a4594a9b03ed7d193354a58888ab5b629473824c659a68ae4bd2c53697)))
(k 0x2c4bd8f916d32dcad2948d057495725699a4697a97084c64db2e47e1215ac7cc53450e7f91aa7)))))))
(b 168
(b 106
(b 102
(k 0x1be4258a847912e37aa4fb4149129a548d14c447466caaa83dc252ea8a0ac515546a42849212a46314d2194631c24fb26cdeb5)
(b 172
(k 0x15d90c3cff4dd490a9b2956c6a43350972f8bd2d53626e9790d549ba4a908a4ccd3b4dda20a1999dc5f5d66309)
(b 165
(k 0x4dd2159551464556428c8b296e12b5)
(b 179
(k 0x11a5346f44a16bd1f49d084ccd2163962a92421212faca8494cb66a9095596611990a12599aabad354937ad499a12213334ed4d345174ea9629b095454b5d4a908934e9a6fb5a4e14b90d3616a1)
(b 193
(k 0x2329b425210635a9f663a6e91d34a9054cdc792948d6397508cd4f2e9bbdc1d53e68dfd0b5a88ca74e742cfb2a58a7d)
(k 0x26a54abeff4ad552cb19534fb485250f79fa56a9c2404742b1512859ee8c9aa7396723))))))
(b 178
(b 126
(k 0x16b1f)
(b 111
(k 0x1bc5f067d553649946232bd2a53ecd050a6cde4f957112128cc1c58942a5a671f)
(k 0x55a7e91ae442d6d4dabe939726dc4454c1cb1044ae69a91a171f10f4654b4257a5ca46dd044ae5365896652a160b99fa169b33e320979f9a2b984952cd)))
(b 122
(k 0x26d2ead2e646cd284a90a98fbfc1369d509525c923092427d98ad30936693a9a95221f1141d9eb5)
(b 98
(k 0x42acc26f5d6d86ea6e6a7fa228485363ea3a162d8caf52711966a2211fa6c85224653a399465b6125989343d5d28552b5)
(b 202
(k 0x855abec8d424bd31c2958e8c9093ed1f14acd375725ea5c1cd9a5a9b65eacc4245f5c8a9425461198fad4db59956152b924459a124c642999f6b553848972a72b4932acbd6998e6f)
(b 82
(b 210
(k 0x2fae49b2c52114e549566e9670f14253a2247d7a67bfc2861623f3749ca95c98adb2b691a4309)
(k 0x29d232ccd3495310dd5e98a5393129cff48c47354d35c95755133a4a7e95888a84d32f4dd3366309))
k0))))))
(b 180
(b 176
(b 194
(b 102
(k 0x334c51725099a48bbca913173a6ea398a810a92456e62a742456e62ac69fa8e5693666b444dea69aad69da469fa2eb2a8e2153122d552dc9f6b845abc912dcc6b5)
(k 0xca4b8deaf08b2f53e59a0ccd244244de5786ebbd7a5295a4e96654845a7c4f47c4708b238c68fabc615aa6c5e9725683ea4c194331bc4757a2c6720d6a5298ad3))
(b 202
(b 106
(k 0x2f9bd6513b1a4e73795250b54328fa13e31ad4974582eb1f5aa7d3137b4cdd18a8f96a0a92b912b91d4b3459ba8f1552d51614d0e49882b14b521cc616ea12e4912d4ad314dea7)
(k 0x25d8a5aa9c832ccd52f416b1f69821522b705be44d58f91ab53154e639bc08b5a93b91225a63e94a56966669525b895ad4b353809b1f4893ab56aa7c2b5b648854a4531628a73351f3156a8f))
(b 106
(b 234
(k 0x175aca4b3b525073751f54411da24d94e858deb393e8f9ab650a793a56a5a6a14e19d4497a3a7f55)
(b 226
(k 0x25e8ba8e4ba4a82812d1229d549bb2a7e8f5d4d54d414c662a4de2f92e4d8c6a7)
(k 0x434240c64d8b7a1aaa4aa0a5c29e6a92c145051e539364594192a2e9dab351029a7d0b3453125c932b46326da66a83790c9b24c6325d4e51d251848d28eb54c51f65)))
(k 0x4ba6cb533c0d30f14d6e505174acc547d3f5a973551094d91e5a9aa19f0f538d52f4cd2ccb751f1a9f))))
(b 148
(b 111
(k 0x22c834eb2c17c47499315391a27b1f4948b15d3643abc22da61373783a620e2d38f845cc54e88a7c17e629b9964fa9a8f9412bcd343e4a8f)
(b 106
(k 0x22d2e652f4a12244f66e4e9de9b48c4b98e25c6f62972a70689ed423295a529724497a48b4c92a1e5091248a9a8f)
(k 0x244494b74793f0f554c52f54d116419364fa9a09137d354f094f432d7256a7a4f847e127d9369f5e94ad3)))
(b 166
(b 120
(k 0x3fa84ad29c9b294a9274294693352e4190e69b2c2ca8b6294244b1a344611127d195071428b29d2eaf)
(k 0x10553d34cb0cf5a9a2aea6c7d8a60deb5112a1414c525da656b1a0534e9bd552e44fd8ad133ab2a0aaaa9219ad54e28f0b4dc8b505694fd23244116751a51f2394e2b78d37ad536af))
(b 172
(k 0x4f58e9b085aa9264faba9e86f27cd529e6ab511d5a972db137c6aba50537b2aeabc89bd952725cef5d49bb54a7aaa7a07968a166acde6aaf)
(b 106
(k 0x5adf5254f53553426ed2aea469a95d6aa9a22d2547cec54a46dd2469a93a9ea9a4688b2dc8d285a208da6d45374d4298c625aaf5521d6aa7)
(k 0x16adb244d306dadd4e4f936aa9ba69853b6d5543cdd52cd35099a116a7554b12cc7f2dcd35cd448eaba91a1e69854a7d3d32d1d5ac9c4385ad554e13eb543d3629da735))))))
(b 126
(b 166
(k 0x55cdd0919ee7a2d63e23f4b55d6998bed194cc4dd969e84fc652547d6a8e97307)
(k 0xa8d563eabbec17b3b375075a5f697aa32539d3d4d50f1239ea8292a1e6ec15394742257202753f075aa1e63972739c5279e98a29d0f41e2613b73ae53719))
(b 132
(b 176
(b 106
(k 0x46a3e34a850f244d12e42a35593a1e4baa4a6a1e83b1ab5)
(k 0x9197937551725496e1f56683a4b6d0b734a6a5992eb2a7c6f08d77853a452f16ab323c53aa49793d34066a6ef77593b1a31ab58382a56acd41e1f1d))
(k 0x2ba9b86695e548ff3587aca7da767fa9a8ec1452d0f49d2224e9f5aaba638555f6b94d55d26abaa0e93aba7dad55f11))
(b 192
(b 176
(k 0x5c89e8f96a239668e9a22aeef2ccb51dd3e9b054ad61ea68a91578ba4ea3afe9ba7e98a3eb559e7a6898aa72222a5252d6fa62854adcb959454b14cf496da56d67524e73751f8e8cd3169a8f)
(b 172
(k 0xa529cb536c3996a679f6a5a6e24e7dad6aa3ecb36da3d3d18e8390f4dca13453dbb9fe21f2731cb94d51d4f6b61b6bd2d48f32cb32adde9b)
(k 0x10f2ba5396a3a4a7285814f423d6edd87a7673c14db4c51f41d1d)))
(b 178
k0
(b 120
(k 0x1370ba9df337f83ed2eaf3349b2624dcf61f115a523041ed29fa5d0f274a99e91e26d3f39cbd1e489314a914f0f41d5f1922291a3e2bd494f5194960e13d83a6266da4a74461f09)
(k 0xb539c549cf053750709eabccd83c240fb6dcf54d23d5d49ca78f9ce83a6a19b230abc9d234bd4ea0c3c8f828579853f0b52bcd15fd6b9ec1c8f31468a62a3a6e95a7e97c3e3292d4511))))))))),
(b 159
k0
(b 190
(b 147
(b 103
(b 121
(b 71
(k 0x2029f21ce31ec19f1f80a1682a3c8325cf5)
(k 0x21693328f27b2248723e859161268310d42e467b328933890e4504796ccb1468747e022170d4450f47c7123d265d08fb951e11f1f659c2091c2d1696a23013c5053d53e81))
(b 114
(k 0xf510f7ca0278a1d05444438e24491e4aa461eb1506767c8cd546abc10f78b56ce47a2214e3e91887a025348d0291047bc5f237a3e13e3dc3d2742e2269)
(b 122
(k 0x80c7d0d29c8f9ee7c9aa78c3d05)
(k 0xf1afa6ca7105238d685abd0123c49dca478a640a3e910af8a9ca7891e809ea690af3290e194711adca6a94e47851b64a7408972bd0b3c4d534c3c29d013d61e6d88f48d0d454a73555eb7))))
(b 124
(b 162
(k 0x3cca55f3d5231234ca9a11f2d42cc27a90aaf2dc297273c57157d0b30a4623c9157d4b48c9f43e521128f5bafc43cf24e834afd2d859cab3a3e48d1f42d02c9)
(k 0x4dd112ce0b7be4d7239b9c70d51d2755c8f08f89c1423de257c0ca6a0a729ea3881a502c33c4cb3ca6291c3c2fcc93d5e265a1e1928f1ad5743dcb0b))
(b 96
(b 121
(k 0x6f05094c9230a048f1945d087bc6ae3c616939e471)
(b 118
(k 0x1ad0285925271c423e227c9aa5f861124d58787ba450348d5f55c6156dc6690a5429c647a1e23d572fcf94b4d24f9e47a9ee828694793e990f23693e388ae20a81ca449e0a81984973d4d2a1)
(k 0x48bdc93371c4a109bc54f1354f925c6148aae859a43595e4588e859e25091e99047be4d94583ca3c9978afc509f2879e2cb)))
(b 152
(k 0x14ecb4b48b23c9f09791bd4f136c618619a51e5b8ee3794e4f845a3d0b07721c6924646c327e02bf0f940e6eaba028f8f132c2468b3cc0616c9)
(b 89
(k 0xf771abc8f404db3d50f0917c94ecb01a52387c9d2244aec0d28f1251245878a1c6b2647729d225188b3cafc225f280a4e4084797f0f354db3d4f21f28f4552347cd2b7)
(b 75
(k 0x186809127b94b1347d033250f04987a0697d5c2761e808f28fd1cc7abe9ea1f0b)
(k 0x2945cd3744abd5f48d0f36ca3274a11e47c95e82a166db0c3e4db3c95eb708f789f261a021dc8f30845c04f13dd975dc2653b373c9465b90342cf74dce340480add12bf)))))))
(b 111
(b 171
(b 103
(b 83
(k 0x9f15c1f2bb74946789c2d51bc22d76b7364709b278885a2d3e930f1479ca709b261109ab9268e9c68c9aa8aa1a70a1608b574ac87809b2a7)
(b 71
(k 0x15e1d3c4f69d3849b354bb12d4e8e26a96e8708f8084dabc8f7ca164f9ea6c8acbe5e293)
(b 67
(k 0x7c94e8f9ca6c9e2931e48f029be51553d01579ca6c976425013a54e7b)
(k 0x1bc29d3e3781455e9d24ce5364f12ecf62e9365c994404f742cd9289e43d8f71eca2379431ecba32a440e98fb550e3d88b4f8de27d3a15ef915e4fc04d93d4f722245c2d2671))))
(b 124
(k 0x404af10145a22859f2bb38c8f324116815dadcc3038aec8f1e27c9dd260475d9e293424de619012bc773e4c93c48b3da7424d224191652880d5ce9425034093aa7)
(b 96
(k 0x76691dc6f114429d0d64595e4e9267109a51a043b8378269d3494a2e9b27906f389021f2e1444d52e89232a440d31d619d23b8de7291e0667b579e20de9ea05c26c81a5c29d0f6af29cd92052661)
(b 75
(k 0x85a2c51a264f85c9d28727d16d5069abc511a4f6424694fa74275d2309f204db391dee818af19ca3354f1244c91f27ba167aa2c578ce459867a93)
(b 166
(k 0x3248b2dc14374a05164387248992a7087114ca2ecd2188c23c906029d5c9124a1c2bca7309ec729d)
(k 0x539c67c93e5f9e49346c1648a2bf013c4f71644f9e4a21e2bf38cf91f25fba4d29d11e4593a16757c8a34a752661))))))
(b 163
(b 152
(k 0x34e5a61c343de3a69a6e84a5ae327c26723cba4e96a9647d233e6af01)
(k 0x29701455053c5254450b0af7188fc44bf80a5b0949c7ba1a718aba2602499c2a59aa7112d414e13e5aa55cf74749d424f924dc686a6c1134b55d0b47cc906949aaa8fcb602cf))
(b 179
(b 162
(b 103
(k 0x49b945d48c84aae72a4e8dd64649d291d0c48d022e8e234a7c20d4e4393e478df2d)
(k 0xafd5c38ab313245234b42724745a5227d57919462be30a2c5b28e5a61bb41dd921dd113a474a75ca1dca73b4711be5acf2be0edbbba55f33d119983a576612057727eaf09))
(k 0xd3718e908ea936d5f27d131a6ed8abdc66eae99be52d14e0e9b8da4ab5daee29ce94b68a09fb4ba5a64d89b1da88a626994cb72fd451d25396e859ee769ae2a15ef729dc709))
(b 67
(k 0x2135748c76a863889b564cf4242651696aae809c4d344e375f49c0af54c8cd3809c2889ca7ad3c3c4f555d325385dc24f134c8f2257e11e5b3f)
(b 75
(k 0x11b109c7cfd5753d011117aa5a80d1c69a02708a6518d62329d5f9aa22ad53d45ee2a8d9acd3113bdc05175f)
(k 0x1a61b0a7769e40a711c0eed10145a5acf26ebea78724445d93ea79c28b36491976709b28ca12a754a7e81))))))
(b 116
k0
(b 163
(k 0x96a5e88cdc6164d1f38c88a6e71a4e8910991a1e40992454e3424ed9ba3e0616192e9b3b4b732465a025bc24d357)
(b 103
(b 171
(b 122
(k 0xe943c047485250e53244af23e031f26c356024d9ca85c44f1067c8d3625ae9479760b68f0d29714c9b6abe4649f223c872448174a228aa1a859aaa7)
(b 112
(k 0x59cdb7ca3ca73640d29d2848b174f60df1529c8f469aa4aabc14576274f50d2d522df2404e9174813554e87)
(b 114
(k 0x8774c7d110531ad0e10f2d34a229d1063e48f22c7b15c974888d5793e0867c94cf10b93893a40a2c972bd0ed5080a05223d86b439aaa7)
(b 121
(k 0xe31f384a72743d55e7892e859b23e4af539ec47d0b32aae9f08f42cc223e85872610af3d94471244ca0f638b548f42cba9310e478c22b9b2678444d7013c52d1bce14f94681)
(k 0x2bc0c2655790e38902931e2518ce116711848d57b54d9115579024da161e50e479aaa7)))))
(k 0xa7091c4cb53d2f47c2ddeb230aba4681184715ca6c3585aa7a3e4b52f47e469babc309724c9768899e7a96e6903d4f689208f54bcc2ab9578f845c054f5bc6947d02c9))
k0)))))
(b 147
(b 103
(b 95
k0
(b 121
(k 0x22b0f057c3d19918af88a3af9415270f955e4688ace05d91a4d1121e3e0cf4fc8d1d4bd4713f113e4f13850301)
(b 181
(k 0x1113c4cb3b50d14357926ab9768c9b2f90cf7ca3e729168884519455c7288a9e8fa355f01)
(k 0x8b1ca7aa0258878b95964096f4b0724690211f94b959658a443e56e7a9ca6ca5265a82979b670857aede30f))))
(b 95
(k 0x14d4a6028a9ea86a0a6c847be501889b61014ea1c8f27c8aa1a58a02af78afc9721a3b92d3e50d3d55e246615088ecb43b4c2c3c8cf54a602c3)
(b 87
(k 0x48cb53748c88a1a82a0648830a95234be02bb0f99194a3090e53adce308691e73789b2949c6222733c52980a2a0f99b9ccb791afc247012048f679dac9)
(b 79
(k 0xd6978f80b3d3740c610619694e0c2b8a9af15f992192f111a52993013b623272d626cbf32439789da202a55ad3720480b2622a385fa331343c084bf27c3932e266488f2043967c064757)
(k 0x22a3281324af244bf36464872202515251d44537101308de53a0a3947ced48c9c71)))))
(b 163
(b 187
k0
(b 111
(b 162
(k 0x47ebf3d0ed9691f84a4687dad4f44c3d9da8fad6409848499e9d040d2c8a76aee848ce528ba1769ea3a4e89)
(k 0x3b50f435273c519355134241f293879da7098410aed33d0922a9e40a241861e76a3e69a129d))
(k 0xc31e44257780a24f949d1f)))
(b 87
k0
(b 111
(b 171
(b 166
(k 0x1854522c9105121d3a48abc4d96ed90875754ea493e5f8f62cebf47c7b0e49127d3b01)
(b 154
(k 0x13e6a9c4812fc0c4a93890245922931b2528f64097e61126444f61c4454f8611457e9d)
(k 0x16b1c4a955d0505bd0df26a841626a59469ed35290514987b4e826a9d02cf38603230a6ab8e12bc934dad60abd3602a72ecaf3959ebb82749357be4e538413a7b288722869327d03010f549b655311)))
(b 166
(k 0x10d444b7364d355d5f38caf464bb8ee8cad6579b26991934ebf1b16b4898698a22a5aa6ab8a1d747b52e4701)
(k 0x47411f154cd0d88be4d5122a9ad650e52bba8e28ebb8f6229c9a60e64596f870a2a304d48b3c14e91a1aa64701)))
(b 122
(b 172
(k 0x91053abc6250a86809227b27c711cc8f0911c849184d55791e7aa5e8d05378839c550929e023087ad550929dd281)
(k 0x8f99ea74a5494bc48e3e0bba4c7dd309385053d4f11094889b78aa6272809ec8d47c308ba40d0e46f9))
(b 112
(k 0x8736ca7424e13645ac413d8ba0398ac452f23c30883233551aaf)
(b 114
(k 0x23e87444f92bc5051a40a5e236224fa3e3db54d909180848902e9848f66c9b6a7)
(k 0xaf09f446460f640c44f9708873e48127d2f6a82470140a7d053d44548f88bc43d4935791e43902f94e82bcf71123d0d3843291e4ec04d54bd4ec9))))))))))⟩⟩,
⟨⟨(b 163
(b 126
(b 115
(k 0x1139da1e4e85a9c6428b09f2766ea582beea8b4cc551bd131f)
(k 0x9356b24a329cc73ecb92ec484554e99248916509464c4fb2754e56b142d3078f8998e29d047458fa4494eaf90830c7cc92444c6d2a89928b29c41c714594e8fa76264ed3d4c44863e98abdf6b5))
(b 106
(b 182
(k 0x5a95667c3d214dcef3f5230b9cde42375215588e9db1a67cc4d105ac8d37a8aca679fa9e98e5542256a559a33790a931f)
(b 206
(k 0x1425a9fa54c7c2a2a72ac8b374cf8788d3eca733c878fcc416a779ba7a98c443e8a616b0743a226e8f6458c52ec6333d4f21)
(k 0x1075dc852752d4d54416b694467a1be53322bc9a25acde436543d231de918431ed21046ad4c53ed21a885494d7667e1662b2a22a7)))
(b 102
(b 111
(k 0x8b98aa417662cf4849f18c8aa6e9097d250633c9464590a4e8b291c631845d54a1c4566e568ba46820eb23722d524ea0e41cb727642175212b59f55)
(k 0xcf04fcacad33d220bb97cc49d494ab4549f31d0f0f113509f66789bc551148c41d0e569733149552df))
(b 86
(k 0x324b729441ad44c4b6a9065ab5524dd0f5e9132a4372428b3ed6a9f0615a9225e847e6eb54e897b34dd4551f41d52bb)
(b 98
(k 0xb50b5ab8e66fa1e889bb3517c5d9922f97a5ba468786fa844596e5ead49d2a4dd43ed31511137d525e890af4a96480f25b9ae224e914275767d8ee7d0d68b5a9bb55)
(k 0x1cd5b1f05ac7ed25494641cd5214c525056a356e548e62390651d5447c375a9528784ead51143ccd2f4e609155aa4ad0775aa7433c8d274cea5aaaec5f))))))
(b 159
(b 115
(b 126
(k 0x1472ecb54ec22d224c926af14796a2a2d7154b5219d82da253b8fa7c0ab1f97a7607589ced2f47d0f4c841cc5251131f43c17e7623c5516a3)
(b 106
(k 0xfd96a1e98a574544d655552121e969fa97c9425e714481b65e8943c7c498ce3b8a711)
(k 0x11139bfcad2a49902bd15564c8cd43a2ab5111b2888c54874b56a9f14792a62a4aa67b84cd5d6527e26112770a3978d649a1e3e27ca32aaa893e9ca6290cee2ae5)))
(b 103
(b 187
(k 0x123088aeca543ccf55495154b4df0df48a2aa71965398a25b0f4c521455768729296a4a438c73362a9098f5ad2331e3ee511f5d8ce88888aee8ab291f2647d9294549505485113954eaf)
(b 181
(k 0x6151496abea7495151434c8a798865a1cb7a28675162229d454accf96c3c11f456584396b43538fecd155539fa57aa6958b58a8b529ce516e5da1c5454e7babe8b1f)
(k 0x22b0f0b596853cdd0f4b6235315398a6e57a2688a4292a964c61ef70e592a5a2f64cc94cd4e4a751537286a994ead98267cb51187a4e90a5747)))
(b 91
(b 187
(k 0x34cbb29cb72ac222af629fe8f96e15e7d34d738f27cc1334315ca5790e990df5395e90a4a8a9a6ad14e6696ea4aca8f95f2b)
(b 181
(k 0x14f773f4ad47ccd32c7e9964fadcb92ec05d43ad54e4f9965cb5c5554e9296e9599a8db3c23f255c8ee5394547d25439a6277054454562a4247e56af)
(b 193
(k 0x4ad4f2d21d15554a1a2a8fb7c45582679765294e6297255a42e50713a862a652b609968fb4caaa269084ccb6360d35ca8a718fa56af)
(k 0x3f50f13e53ad4c516a7294e10ea74961e6987121d3734e3ef74552b))))
(b 133
(k 0x48cc529491a5a5d8c22230f47d5e4c896c448751d150c2408f23ac3d4eb5)
(k 0x414cabccd0b7204cf5a95e9794a04751976b566850cad5398f0f33ccb2dc22a873954ecd224f3230b97285ba9c994448b043b963e698e23ca8d6a47c8790e90a4a5aa651109987a2291b155ef7)))))
(b 171
(b 103
(b 102
(b 187
(k 0x48a048f275152629699a47a2a870f62ba5a0f66d15c7f4eabc66aa28a8826395e968671f48121c8324576e5)
(b 181
(k 0x1394b5554c4910a19bc3711c5719c7baca564b45d4ac8f19c9967d14194af37cf71a8ba0dcaf21c915693a8b)
(k 0x12d3dd112440b5568dd2d9aa2caf3955b28507041ccaaf244879882b5175110667cb56a20f314b4d72bc8b495cb47)))
(b 86
(k 0x4bd9a23b2c9f37d2d2acaf18a565234d5965e99a8a94c832ea9ca2aa2a9266a0e96883aa3474b5713dd49515398e83fb35074552d9784ca748fa9296b064b6b249169969334509d4c96996cbe6abb)
(b 174
(k 0x546ae88a3a9f1074e84fb062248aeccd)
(b 190
(k 0x1511cce52ad2d11c1828396aa24e8e6569be9f09d3fb3a27dca5a8e65586b1bc474b437a28a4da4374b411aab33b965ebb)
(k 0x14948cab334e50298d69f1fd7711096d44cf1bc476591d2ac37088a3d23399ca675d846aec930dc4757d1425f2d1b812fa8b3c6e8f156639fdca0533fd44ab31d5f25)))))
(b 115
(b 114
(k 0x13156410e692651a60d1d1516a60c442759e5591a43833d2269a74874c81cdba8d264cf5acd410e9d2bd326299b2f)
(k 0x2ac609569691a6690e4599e16967cd5154e511499dcc711d446aa97a8e9689ba7421eeadd24d112b5571272d9aa7c47d3e3054633a2a26b7945526d328e89a5e9b926af))
(b 111
(b 124
(k 0x3ba4b4727457933232451d0bb4ecd44b4f2229234e8c27b922a7)
(k 0xaf52c3ba9657a5a66b24bb05da66ee9d09cd65ee262f7244d72ee8e8aa5a29d4b2eca8cb54f54d4791869b24a712d4fb5c993743dce2a994e5da766b132924e84fcb50744592c1))
(k 0x13297a9cad454ab394c9151578b3c8cc935d15095a9e469d8998229cf72048b1e4b712b1c52dc7855cb6ce4c99a91324ad14e5798f4ad6741cee1338b9683ba573159d2d41d7656a765ec5))))
(b 179
(b 111
(b 103
(b 102
(k 0x2be0f4748c8b33d2d116108ba0c28b5690a50a0f5712d91a7472c54428ba44942489161a4631ad5a51a0e87)
(b 114
(k 0xb5aa691925070612368e48a464ed1413f5724cd491c547baa68e93a6b9fa838cd37461a38a29749d1f4859192287)
(k 0x43d0d1623a46cb20c6e9163295a41a5a1b88e9f2bc50e4a6687296d454452333d154481850f475ad232765a8f)))
(b 124
(k 0x3266a47a4cf72449d09d309ee42922cb26a1354ca749341cee33aec2668e4e86fced22af0a2a149d2454d19d3522e461b8c2a7)
(b 180
(b 199
(k 0xbebd0bd6994e43a2cdf41cb70935793e9a88b184894399ac9)
(k 0x14ed71774f91630b241173572aaa8891e53a5a9d1a64ed1102da1d1a3886f351553ebd2bc2aaca6bb1e4eaee578cb21cdf2dc8f594af29ccd2ee7691))
(b 173
(b 97
(k 0x9bbdc71185532f4df4b41c522778e688846caa9f2ee6a5687b96d7c494c6a995b23)
(k 0x112a3056a2dcad72dc7b8fa4ca8e448ad224994b4ab30b24309324dd1246a5a5daf4918b63250e6b8aa2777f8a97a0c27ba4c89374e291))
(b 89
(k 0x10f594ecf707bddc8a4091266b243dd3b4f532388126ef59246ce83aa69d09e99d154d53e5790e28b595d99abd)
(k 0x4e9475f2bc4d4a3abbdc9f09f4e97a5789f5189f2bc9320cbb48cec28caf4999747))))))
(b 115
(b 126
(k 0x3946938d1d37264f70e24c9469d0a38989248a8e26a48cbca351ce213ec951ca31554b2bd1a89)
(b 146
(b 87
(k 0x27c3382aa7c872a5379a95f6b244a31354f90e51a265495e48bdc234a9438ee50859e668d2e7354f9220aa49444915782a9dd472f087b1af6ab87728cafa482a9dca966a9747)
(k 0x9f43cd491087234915d98e4c91619e991c4ee9d51ca30ab3b95a4e9425193254a4caf))
(k 0xa924439a7c5f1a44c5124993e8733c0a53a49a2a5b94221c7710eaac5512c915a4a9423b8e20a94955695a42571fe9b9fa7719c9886d559fa64a1d12af)))
(k 0x48d6e9113148d76538979f425b2f29d0e25e8733c6744aed272b49372aa49a95219e772a44866a92aa2ac8ee7f55912c9)))
(b 183
(b 123
(k 0x33d4e43c8c7f294a33945394a7f9354548aa9c4756a879184bd4f114d47f72aa41de22c9)
(k 0x6ba85234f55f0bb294c930aa51330414f5588a7a2bca7549a68993b60a44246573447757883abda65690252853a2b8f345072a42a622bb4b5cb2f))
(b 187
(b 119
(b 181
(k 0x224556de57b0ea2c45672b41438ee3ede2cb0e8995b2d3442bcf61e66244ece529a3570a95d94ecd)
(k 0x554a74b490a227b853a7626af4951505455f318982ad9d794c4f741d554553a68b4c1553a3f9925794e968b2952a7214ab28cc9889eee5))
(k 0x2a4bb2acb9294cb08d2457610ebb4d4a75499eff3244c97a21ca71ac9332c7f549728d99ee5))
(k 0x1c4cf29c0e5a1c448783a6a92a568e9155151d374c991aa4bd))))))),
(b 159
(b 91
(b 113
(b 179
(b 181
(k 0x3e91eaf5049b0bda653f45d6757d37152dd013dc0fe534bcb723c26425eeb1)
(k 0x14323cb113f849feaaa829690d455094848f4fcd52c6d71714b80a2a8d9092c5154c9fe098bfd0946d63389330116d41c785f5052d3fe2f2f0b1c25417e93698a42479aaf7))
(b 137
(k 0x3dc3f52548531425a62df3107f589a6268e24d8bf5f4fe5b17454a1a6e455314147b485a658c7726e132f)
(b 172
(k 0x30423e6e38b5d154255f05357e5a9ca1a909326ac5c47a7286a5a77a4280c8c1be8a90a2a25aef5053957521287154d8ff26d212867fcb5394551e18f7fa6e849c6032f)
(b 186
(k 0xe94251508dd7c8f2d9628ac8d4f2a460a9a3793263d5f455238d84d23c994546fb59631709b84a0247a42a184dc2532588fa575174fe2b2f)
(b 200
(k 0x4be02710e284b4c5f1ac9b2bf150a1c8d3786858a5e9fc8e12809fe8a9f44b95e22b0923d312bc662bc9b454b1304d2115afb95232c51a99)
(k 0x1aaaf1fce520a8f404d3454c122e849ca8086f23e2b2f))))))
(b 117
(b 162
(k 0xb110f21d678f85b4250f2a532249a6f7455114ac8fa1288a2a878b5c7d8395858a05270c4ef2a5332f)
(k 0x46933534fc53ac66dc5c4be2a7ea36829a696a1a7f853b6d2d2a4a327e2e88c9c25a8f8b847a652b54896c552b51d467b96e264a921296c5cff3dd4ee9))
(k 0x968e94244565ea19843b91f112a4f75696215ead6e8fa45a3ecb1015691e202a536cff43c21e468bc54fd081234a95695e5893f09538fa454af43d096e909131979ef0145d4108597c54d58fadc99)))
(b 103
(b 171
(b 120
(k 0xe52a61cae94068e2649523529424ff571b4405ee84abe85c7d1511e3fa2e3cabeac94a98a164353113237b94a72068f2d11523c6eae90b2ad1523d360df0b2ac8d23d5e1ac8f22c991c54b11)
(k 0x7388b2c5663e9796f0125e1371520ea653847a962e2228f1bc7f4ca565696e8fba4126ae96a22af))
(b 179
(b 136
(k 0x10b15434b13f4e524caf)
(b 146
(k 0xd2c11b437909484809ef4f4a4fe2a71541d171c4b136b1ccf)
(k 0x9b9e9963fae4c742c532c4b721c456225196228cc1438ff01080cae5ea2a7243a9a58936a0a5a8ba5286917444c18abfc23e620db31809628681fd8f09859aa18f3123cd5889faaf)))
(b 187
(b 161
(k 0x55d5d8ea28cf1c4ad54e031141ce542d27)
(b 136
(k 0xaf)
(b 146
(k 0x26c8f83c8453c550132c0daa790a5a6a9078aa02b942cb103dc1c8d9089929e2a8b94ac7)
(k 0x1fc8d1fa90a024b50129c8f88abd150a1c557218255a6ca72dccb7495e589212958e4c52142d494ae0309))))
(b 83
(k 0x18286b950b444306769b9ee8590b0904ae8ee560912889ba4da167b8f7214936d885d1dff4f1074de126d884b1d114051536e767f86db064f5f)
(k 0xfe888c2c720e9da228ad0c4b58e89a2a88c2cdd36c889724ed0745cf772885c45297f94a6d9ba088a3d5e8ab1c9b0693f94a8b8da51b954b182db04558f172be2293a1a80bfcc34f)))))
(b 133
(k 0x8094b0926c7f2463da6e2891a388d218469145214de3eaf07326c818483da054a6a91e11f1f4b55f4fc714246557ae4db)
(b 157
(k 0x14658a030903ea8d5f5c98ee50d2db05b72a6e3689f9864624636a5e9ba3e51104715cabc262909b495579465999f0f)
(k 0x21e58c84b32e43be1e349625c966679826d83a5430961e97abcb333c578e52947334c7d97a86b9919e42c55e5c9a6728fa4094a16252abcb30a3294af28839d051516c8240ae65e85)))))
(b 103
(b 171
(b 186
(b 167
(k 0x202a1c246160ccb63d3503fc255e5896630694bfd1163b5c29a8650d513f9a22db435599f2f0a1a4c8364996349624a46f2ac71579a208f7fca426cfe47aac790c93fa0ca7086d9e6aac9bd8f47)
(b 162
(k 0x15fb4ab6157115ad5942662c9083c693528d0955aa29e99e72d4c26247aacaf64830aac9d6394e6a9621568319e33dd28f21cb129d8347047b3eb69a8c72accf2c5ca28da32f)
(b 166
(k 0x26cde3fb04b122acb2cc26d96af060cc5566594e8aba45b556acad2599965393d98a2ac7)
(b 161
(k 0x18e1831d4bd171176099e97c451e86d6c63a8e8baa6d10e951d1e53962ac98f3108f74a1a8894eb595a5898ee508f64847a8d826394f15)
(k 0x29f150a13263a679666598e2754333c8d456235304467b15a7a4e74c5c2b6c788ad674872b2cab354d15a68747051ba62a6a94331dca6795f2f)))))
(b 165
(b 132
(k 0x3951924c14f3d88a2ac725e928a7b24a7889caaf09ed66228aa3b01)
(b 96
(b 120
(k 0xa2c24b6a7b1132d475451911e8899715)
(k 0x11150ab4af544cf20a88a428ea32a8a72474a11bc9f32d6d464e98a8fec934451dca0d23dc549d2aca71fca8a2a84a8ae57481153b7704597b94d11b64f91e51c5542c1))
(k 0x15e64a3ca74544bd4e4198e8a82be428f29cb1404ca25f5951ce94a4db454a7510cb3490e1d2cb31c34c2cd1a38812be5e12663c54474a6a3a030b3a592ad)))
(b 172
(b 132
(k 0xc6d555e4fb251934408f55abd929e8ab639a233a2b012cd0b)
(b 168
(k 0x304af3fcd142c932cca70aeaae960fe55a7612c733c325566796701)
(k 0x212809fec124cb32bc11580a7cb325caf24d0b6481bda2af4550b639caad22a28a8f27d3549d827299e68a327fa166590915c8f1157fb2c971fd4242ccb5792642c6f2ad3d4558e9b)))
(b 179
(b 157
(k 0x57a0331395533441830129cb1989a263a162c4c772d4428b214651d729a29b13572b1aaaaea479678e8d0d651d4c602d5)
(k 0xc164c55292be85c34e92621930d42cb38cb318e9a272a2a6a86490e57d4432502d5394c79ac046495e18ea2abf59474e94d8c131cafcc4d150e1b09))
(b 207
(b 102
(k 0xaf14ce941515404e542482a1257a6c1955e6d8d2ad18ed5)
(k 0x349947bb1c1a62a5683fc258e57a6c579eed50c7a39922bcad33cb331e6a849470103fb558e11e6931caf8caba9e8af82a4a8a91531e1226297d1d091fc2b5933528e0299))
(k 0x21b47414d5274e54bce910daea6ab6a7a7284fa7a609a4b331ce58c962f715e63a7a8694309))))))
(b 99
(b 121
(k 0x5ac14e0209dcb50f0124d9d0d12d84a1b1709acbe5a2bf1588ab40d63aaca5e888248fe454444bdfe5336eba2ac4b5b63d8d28f12d559fc87308b14459707)
(k 0x8ac255f4352d31d1939431e2aa8a8aff0af5b95a439a27291f7f9b622ab7394c7196ff83cbc4d8c7405095790e2ddb73b))
(b 179
(b 121
(k 0x58994809f46923c1f64286a6641a2a2bd624d4b18090420499bdace83a2f5707d1949baca764066a88c9c404a630a2aa5a4e458fa31e0e89)
(k 0x10aff1f5092cccf40421e026da12b71218ca12939aa599968687d1047158abc1f50184a0e86a829aa22a5856613017f89aa1375404d55452d4350772a2ac7))
(b 187
(b 162
(k 0x719ba96af20eff294e5107a39123fa6a55b2428645649a32d)
(k 0x222c925a7e962429ca267112c55e4b58f071924298f150c9a1a4e8c90a52a122829b14c7d29cb12826a98e5894e4123c0ba9b659c559579b721))
(b 203
(k 0x20f514852731d0112783a6a9690a80bfc83883d1d277fabea59b625a93c1d0d222c72bd21649a26120e52a02116c772888b1d2d579b671)
(k 0x4dd094752d445251ef2746435a02478fa58a2a41d012b52dab8ff4ee4e15f0d31d01354b333d15344e35f))))))
(b 121
(b 82
(k 0x13b4d5330141d050999ac34132efb599630a2e98a132105665f2d8089209997c05aa9fa2e4d9172661a84aac2767d24a7e4050d83a2eb1)
(b 96
(k 0xdb07079889324586e84892bbab44d60a97a2e0de4c93f655ed4f88a12af077578d63793a8481be5e4d15cda2228f2bcc2ab)
(k 0xd52dcb136d112ee20eb136e5e9aa228b8348f61f1853132d5f212b4ab1fa9da2297a2e4f8da10eaf22c932dc7b1566a98c4c8faee87a2608fd66ee7780a5a13f55c567709)))
(k 0x226af2cd192dc539626596e59c24db0ef32d075795a10958c052741d155b9a32f12d484a54dcff4255e68890a22af15f093fd8e22b0941d135b8ff4b50d484a536d6717))))⟩,
⟨(b 133
(b 167
(b 115
(k 0x3d422e6a88a6ca90bb8895626b11579354bc8426e424bb8c3f61a97a3a929c688a6a5d89aabcdb4d8515c68fa22af22e4293096cd5ea9ca2235aa25888edd52586826e5b35909c67f)
(b 111
(k 0x4444a53538a826d84d55f4f47d2788c851d3f457c4ca31357aa228e9fa6d946a909b485de7ea4a879c6cf)
(k 0x4fabc974546328c452b47b32cbb26ca72c4cf0f5a7a1e93a6a11e6164a5e5692f3f57667aa44d91129e4254879a9c9b23a7acbc7143c42aa686c5)))
(b 155
(b 172
(b 174
(k 0x12162a9c99215172749f2b4ab242bd0914e90a2ae9d2f65ea5aecc9)
(k 0x5ca6c992f6429c93e093b255ed5434bd26ccf3bd54ab9de4d9768799e156472bc11d123393abb90cd42428943d724e9224c8184ff4b019d763dd55d2a6a772145d8aa7))
(k 0x96c75174a4a73d4fd091579463f9fb0d22619721050abd925398b0d94976a0a327ab552f))
(b 171
(k 0x18b112225c9264b5112ed964b4bb5ea366a857936a724c7128d1d4d4cf2a56aff04bdaa8b38e6af5)
(k 0x2366190c453f3d50d3f5250a78da1a4e811d271b7ea2a6ac7c26a897faf4cb4bc355234451b51d3f4de1ac5))))
(b 148
(b 159
(b 117
(b 115
(k 0x1394fced191852b4a52144d0f4944fa4a09f48cbd414e55336e2a99)
(k 0x22b2d1658aa9ccb33c932ec9b2e4a504ccbd3f4962a67a373b27c50e2a21ea741e8e7e8aaa652d4941f6a692c64ff14e1b94a47ababac1cd111e6d9464c855538fa48c565ea9))
(b 115
k0
(b 122
(k 0x4855e96a76979fa9110f5391689a3e7e97683a5e50d0f55d13145a1a27234a54d22455d1683a3f1714e838fa4890e9691e3fcbe42a9)
(b 102
(b 187
(k 0x12145cb92bc8531c1b50f48b14cd2ba969fa92a8a6698e18cc70dccd314b9244a38a947334265060860fa6481174d61b49931aec7f0fa3fae4308da48b1642a9)
(k 0x3f523045e86916290a6397205ca2c4b0f2d4812451f5499b25))
(k 0x28b3b494cd4bc9734d15)))))
(b 155
(b 172
(b 174
(k 0x3044896a5098a9094e5584da9c13f4f44aee62aee5e9d334b90b560a4297b241132f46942878a12ec9f24e4245c894ad3724cab93a49cbd0f52d365d40993bd8e6f2f54d4f4ad82bd)
(b 121
k0
(b 180
(k 0x914d49d565494f54d33aea5592657aec15597a76bb4ea2e489962395a668be9723c2eeaa12e5d923554b65ea3a9aa7)
(k 0x224ef43d2b4ec852451b044cbd3a4884bd557b3949c3b8275df355d996458fe51aca47862cbd4f2d))))
(k 0xeea329cc53254332d392153b51c4fa864ec3d173f483932488aba749949c854de5e8785aa74fd29e2f1b))
(b 165
(b 103
(b 187
(k 0xd75d182aec84cd5448331c8f4f4fd5951d0bb65d14874b423c6731582449271515151cda6698a6d82ea7355594cd4b62206f0f5aca336ccd8a9faa7)
(k 0x11d31425c87514af4e68e4e63acb3f51518266a6ea384b54e613162e027502bb306a6aec852b4c51d0c19ca2f154b61f11))
(k 0x8881de7a53c44a34e9b68999f173240619097638c462e2bca717653a2a969b6529fa8e890a9c2254e3b9429b61d0f07d309023baed2d88a765e64b14cd))
(k 0x11d2926599a2454f2f57d4787aa44b5531748cc92f44bd7a17abb14e5da6a96aa61e8d81775353a6a60aa42ab1744a6ebd48cc990c4496a368f93a6598269bf515))))
(b 136
(b 102
(b 103
(k 0x5ca225a97693abe57a8e8ca530f4352347c93a325ca5e8f9625abf435a5e90a724996a465290a397a9aa3a767ea4d82fb2768885960e939782ecbd7694a468b90a23efd45d6b0b)
(b 111
(k 0x1841214ec45e685a0f3b43d531e4fb088bcd22859fa7d890c352546d153ecfd42d0b17)
(k 0x6b7d92e57b9cf34bc276993f5e697a169d097a75e68b9153f5f69104ccf52f485158bae4b134408aca6332f7d8d27fa225093ac1)))
(b 172
(b 174
(k 0x12f5e9930b2b4b541c8b314152c18399262a3cb917262a5c17b0b77952bb)
(b 168
(k 0x7713a3ba4abb2845d8ee2ee4a8b952af5d4930c956942172f34d88e2f8913cca95d8ee97)
(b 114
(k 0x90ad52f2a445e42bd1dd2317ac143c4b90a8b97a54839af5172a4859aa4ae726a8da428790f83897a5d2d48467595e69d)
(k 0x19caa9fe8593a609dd6541c7f08a62a5c79aca4ba3c2b82f2bd85cd4ee47cb42b52e26b172a4a1972974ed3721))))
(b 167
(b 174
(k 0x5490e934a4772749b2c5351394da431725cbb054552c18384d4bb96932ef5e98b2f)
(k 0x29abb4343cd2e8c9fa13954c1cbd8e8ef7547d29176aea469ca3a4d82c6731d25c7dc8e1a94d952d077968a9484754652f5d9933521a5d8c12d4bb4bd212f63f25))
(b 147
(b 160
(k 0x12523c1dc6f8ca2eb125d1f16535a3696a8a9293b5a52d8baec2ea3e932b12ecc19da5a3063f0d)
(k 0x25b170bd4b62e918df0d1f48b47ca93252f0b2ce41ad1f5dc8d2151c51577178ca521455da523b92e8ba661a9684e58a85464930bd49a324bcbc5ec5d298abec3263a3ea2a4597aff))
(k 0x3ecb11212ee5e8d90d4bde65899277a74bd050af61a87813943c747f4961e9d9fa8f976a93260e778a947d29454bd0992a4a38a85dd94b18ccbdf6c1)))))
(b 160
(b 102
k0
(b 115
(b 147
(b 126
(k 0x2649d232a31fca142c8b)
(k 0x3b95f1746491a2e8e8be970974c90e85848e3297668feb144492837aa44f33c732bc48eba978c9fe133454b4a925e2e49622bb125444ee5d95e25b452647f48d254389ec5cfb4a5253fd2350d2f0d))
(b 168
(k 0xeea124cbb8fb044a52548d32a187f1ed43969fe176a91fc972bc7734e3f0b3342ad253b88bcf53352cf34b95f11)
(k 0xbb12d8fa5292c2d170878ca4a8b84d52f2509389a5b675e4ff2ca92a6a609a71f85bd511)))
(b 121
(b 147
(k 0x832ac2ae4a771bc574d4cb046a2d1f578af25d5260bd42a5564ba7a57c3491886c9d2342cfa2982363285a5d9a24e54a5d258fa2eb10234af273063255a2ed3)
(k 0x5651121aa69967aaae28d075ad2d3d55992a6a88c7c43596c5047e4e88932c145e1af333458850c356734c9922626968876781dd46a1444f360a6a4b48725d351ac91a4aa2c35530b))
(b 114
(k 0x16b17444e71b439e7665a2260a4423f0b3b9357992e24b2d4ed11085cb6768ba65ce9d11f7d92585a469a99a8882462e991bccd47c334af19445cea9)
(k 0x21692ad4b91fc152cb43a222d5172a511465495a64a8f)))))
(b 124
(b 172
(b 155
(b 144
(k 0x21ebd2bcb94bcb55943255e3b9825c97a3fcd44c9725793a4499a192ad26c9d5ea2e97)
(k 0xef0f4bd1b4ec9149c26b5f5ea765596a15ac9554b5479822449d1848506b43c7d4ea5c9b5dce41729b8b97a60a8e122bb9aaea9d93a6488bd548f2b49d2bc5e93a4ca7666aed2f21))
(b 165
(k 0x10f05da9f254e52d5d61e85acaa9324891dc5da5e648eecd)
(k 0x42a7e72bd4d9765794a64cd4152e71dccd2f6aa11d0b17c7723cbb0a95c95e64b9d174b854a5e968bd4862e9b1528596a8baecc909b25d7a9795e8b96a54996e39abfd25)))
(k 0x9abbe1692aec5156a5d9223baaa9aa4b392169a8ee92cb4125a2997075a97a7fb8c8d9494954d7d9768fa5a718b5839de2b2b5324bd48c97496167f81368796ad4e73ce6b21))
(b 94
(b 168
(k 0x93926cd274892850b39cc51dc1dd3a859ce4498aaf117508ee3891a89af4669fea9)
(k 0x79c54e73fcef0c52acaf479de7f8bf210a91dd7a56a0e046b35264ea86ab2bc89ab5e6e325e7f8cd284a985871484a149c8d39c668239f49a9dc5f4548f4c98a48aac2c72138ab5e6d5))
(b 78
(k 0x12f4357a7323c931fc26ebd39d82aa883a351545812fbcb8de739434feab05eb0527355073bc8f2ade67fa16929070b542de673a3e93b04ff8aa8c09993a6a73a0e5abcdaa0ef8fa2f3d86a4aaf)
(k 0xa12bde67f2d4a93047b15c7328ccb02d642af23996e31ac9088ba1666a3e0e1ae1b250c16a91654842d4266c1c46982f3479fe04d4d7215aa2c17c73798b623b053f15)))))))),
(b 124
(b 106
(b 103
(k 0x1bb2329a349d38c4724c23f2311cab42e6a5546f42c6738d6698a4a8923e0a633c44dd38d21aa88fa25554664a9ea628f031ad5313451a22526a7)
(b 111
(k 0x2328d2452104499d92309763a88f35083df46147c9423dc6b31658c8912248d8fa1a9284ed660e1933513a4495646d5622771264891a2344f1849d28c8f9d912234752249d23d6ea7)
(k 0xfab323a0b34ea629abcd6e5299291a252529c7da7623ea7445314956e91)))
(b 176
(b 102
(b 111
(k 0x247314e4175525193a102a9274989a29ca8c9f952aa689959c9f69199c54d47988afc7d134ae72918ef646769bdf457e3e4689ec7d2b54a6e18676c18752a5a365)
(k 0x166a93353142c813442748f3456e54a44a5))
(k 0x48d55252a46729419a5eb24bbb28ce529529f0a9aaa168fa760aea92751f2f48d13e33a259227d4a47c752756ab3))
(b 121
(b 110
(k 0x26f1d1596459a5a912732a4274898f94a54df42c847a75526f9e6388ee5e9de0e69d2aca35a83e97c6122ce34451355)
(k 0x23e934448b3bad4a90b4ab4a647d652b50b444ee4785e99a7720ca923eaa448be9f))
(b 111
(b 102
(k 0x15105f5b9a230df4a9083ce53b92a7a908be95830dc48b6553b2a45f8f95937d3748ca91075b9537d04b5b917354ee636909e518ea339163ca1e4492209e8f22c9d19d6e26b254c5274852b3095355)
(k 0x47d6e9d89654da47308b2b4ee339c75526a1b8eeb28c23391f594e627461336aabb17c47d125644e53b1f39a763a8c2b3))
(b 115
k0
(b 141
(k 0x8f569849d2acb92cc262a74d5123c93e5284ea9d1f3452292adc2ee6a66846b356673131538a727c731248f41d765c82bcd4732357d4750b599a2a9)
(k 0x54aecb32dca705dc44fb33525488bb295525c9670f)))))))
(b 112
(b 106
(b 190
(b 102
(k 0x91a35631fd2111a54aec22d525093b51)
(b 172
(k 0xab2ec235569894c2f2a14dc8e1569f09d5222566d5)
(k 0x11aab4f45aa169886fa6e98ac67d90cec2348e08754b547f554d13e9663788991a471dc7f2cca7491375091a2ac47234c91fd515a52344845c8d6a11253089b7af6aead32357ca12d5531f)))
(b 172
(k 0x4f426f4dbaacd214c47704519cfe54a7a538ab29c632a455acf02152bb1fc988ce3bcf4ab0899ba7ab32992f224b519cb311e3e91259aa4916a85b2acbb29e4355)
(b 208
(b 102
(k 0x98b3b190fb2ee428988710a348a64e9be338507b548c75525e98a6e11ab53ec7f18d772508d4ea3e0d28d3ed1f48d6a0c68d2d491315a33d)
(b 182
(k 0x4c41f6aa2faac5b3453d2ec549563ca6e448a7a34a95a9430705350a465e9525888e20f375d83b942492f4a91f6549f5571f)
(k 0x5dc850749cb10c6cc4d25e9f719474355525e85ec64773ecb15ac7c0fb3790a6293a1e91a323ba7645a7a5ad2f2243e912a98fd542ba7d548ee41d125e87d224bd2a52342e3eb3)))
(k 0x2267b1f2762ed552a63e58a1c8b11946a9206f29c663eb31513f814cdf19908c647c299f631c65499ea9c8f819d5243c7d311bc8ba8a42224872a46314c23c948b47c546aab31be931d))))
(b 176
(b 110
(k 0x22e9a3794e88a351d276334a7a6a0e88a3a9f08aa2592509531f)
(b 102
(k 0x3ee623396b3d1164eafa6ba5e92897d441f0917d93a3e9bcd711f2a48c48ea6b5314cf594544896a4f9a24853d5746f2d51a2d55d4bd526282267a5d984c51bcc74d)
(k 0x671dd2547447d3a9797a1aeb52f4913369a2a63a23a4a87444a6854b1a97a966754521aa9f64f4d51aaa95762a9f)))
(b 141
(b 178
(k 0xce9f12c5f4944859a9caa24f8fa45a1c2471f4489bb3552a3a16b3)
(b 190
(k 0x19c7909d5a85a8dc794f9120d2cd1e4894384ed7d4e8d044a7e5e3c9fc2fb1f525215552344a16b312f4393a5991611697b35114f8b5274d112d554454ea9)
(b 172
(k 0x45414ea9a99774564214ea91fcab97d5473)
(k 0x121089aa844d563eb34c42250e9ea9c4e45daa8e62ab214fc54558ee658fe20ebb224a96147d22d0e2249d354a142d662ad3155448eaa97cf54e2a487224669532f0a754a747922e4b59))))
(b 121
(k 0x27b55455350873fa2a247351cc4d46e8fa2297d548946a7caa99a5ea168f86f5548d4495ab3)
(b 171
(b 172
(k 0xe7354f45f27c668fe54aea244a91cc631fd766ad54b3)
(k 0xbacc53927d512cd2504391d764f9163baea568e66a96614e8708d439529f2cd9b351556689aad5763f85da7d07555395252543966157255253d0ad46aaab513a97b44545169793a2f8ff313ed4f59))
(b 111
(k 0x159aaa9a8e98d3d22a8f91688bed35089aa833d543711e2a45a4a20ebb22d0e22c9d2254ea90ce8ea2a2ed1332c779aa4a046cd5775944cfb4563e263134845f3ec11b258fa429e9a2aad654f23)
(k 0x4bd0a4898ab3a9ca9)))))))
(b 121
(b 106
(b 190
(b 87
(k 0x1a48d22c44cd26289894e6f1148cb4a2691aae95ae60a75599c7c8fa623f8d22a31d4ce46e3)
(k 0x8d0e73564e9b93a48616a1029a84fe4e95ac50876a8e64e98e3288b24c692755a08a9d1746922c9f4c48d3eaa41d5163e8931d4732b4477188b2347d42cee1c44727c1850e45aa41d5c645a35aab5))
(b 172
(k 0x9ead4262c54bcfe5e91a5ad5463ab65a97a29a8d47d12b3)
(b 208
(b 179
(k 0x4e924772b52f9b92185a4e46a84931554ea465592616523a1c6738daaa90654990e468b2a4b576aa161dc7d38c6f4ead42a5aa3b98e08e5d45855542874f4b3299317185494cd331cde89)
(k 0x5ac85752cd252425991a45a623ba4b494f42d51ab398d98a7a92aaa167192353d4c555494fb3b0d54398a98846b54931856a978fe4655544943071555aa7a9182a61e44a1e62e3))
(b 178
(k 0xab23a5f5549455a2d310d555c1c6f2aa559a65997a2a28734cb35e5131f08954844c8d49614bacc50ee3)
(k 0x2853106ad56329895586965554aba49f434e329ea92aaa628b04491f1959b8c1656aa8555439a64fa7a598aa90f6f27d52086378c28738c9f4f45734c298e645acd131f)))))
(b 172
(k 0x11517d3f9108b5a92f2a53d4853e23d557d4645a91a5e952448fe0738aa249d8f95609d40b9c47aa4ad0774e946b509bc762a3fa26aab3)
(b 178
(k 0x6947ab5527324254a2cb119a8a8669fc8b4555141d0e2f8a91fc98c1d7325e54c7eaa8ca7c979628396a55b4c11683d556a54915224a32ac7f66a160e6a922ccb1841cd52518be56a263eb3)
(b 190
(k 0x1f448e3e2f489336aab3030ad63ed32a4cb0693888311d551525596a56a1d3e3b831efaaaaa4cd13a4fa3e30ad50b2256617a9f4c4ab2b4225665095656c7da68b)
(k 0x44a3443aa47f116668fe8f88fb8d124eacc568fa3f912d3)))))
(b 141
k0
(b 115
(b 106
(b 103
(k 0x42cdd48ce74650f38c58a4cb5097cd6628c84cca71f55cdd22e468896a89)
(b 193
(k 0x11b192468ca3e50b4cb35549096a85a960776ed446f31d632ec938caab5910a3a9425acd42d6ab11)
(k 0x38e3a98d65195250d10b6ea325a9c6564e32cc8b3ee46854444f6329a829a24dd1d4a1439162248559923484225f63f8e6569431f2cda74d)))
(k 0x3350f2eca948c8b444b31568e8730a99aa2ce30ea87a33114f8225c6a313522a2c8d08b1cc9daaa1e46a3e8cc4566b513e5189da7a8aa334d484b31cc8547516d3))
(k 0x2325da469104f99d0f88a469a8fb535164444654eaad348551ad4b2a4e349f662a165349191a6a87830cd4712cc734447da15210fb48eaa9a90e59d356aaf))))))⟩⟩⟩,
⟨⟨⟨(b 136
(b 115
(b 95
(b 167
(k 0x176af4147a93660cd5194a49da1aba9faa6a329c95e0af94c14fd3fa4a49cb4a5a427e87f26cc18692687c745aa6a8c94315)
(k 0x7f12f87a1a22ea12ed2f7e9d24988aa4c773a5f67ab04f305dcbd49879f625a734552947517829e622ef348d151fcc13edfae7))
(b 88
(k 0x1174d6a2af27d3d274c123f1d3a5033ed2d08e97c7f5193a3780ff0ba8cb5354955efd0508bc9da68d64da4a14d7da3a5f42d2d1bd2715)
(b 179
(k 0x2cd254bdfa87a069d3ec166a12ecc23793649b04508b326d12909f66092f484b34e93f0b)
(k 0x9d85c55214351b3f4fb051e368ba46fd4550f7398249a1a234937d8509ec951d49d2ec811a483050cbe0a9b21a9385808ca469aaf285fa8ab9d0d0a197a32285fa8ac2c933a4df2d))))
(b 147
(b 174
(b 121
(k 0x912c52f23428556c14f447d123c94a6f91ab3)
(k 0x122990bb3f48d3d4ff4850b232e5291323c8bb3d51f3eca72c52262cbc142b32c50a4889124ca3285820bb48bf4a725d73170bb4294e50837a449b47429e9a8b2ed7303))
(b 160
(b 186
(k 0x45cfe912ac3f88b94b2f22e994892a23f2f4eaeca128ca7314c92324e97655992c108fa24798b91b42d3aa19251e592b3)
(k 0x53632bb42cc5324a7304156b347d5ea5982ba98a64845d224ea64c15dc9411f2665eb948a063c92a42946529424e99262864aad82206895251f3253b45c47d3a9959c74fb))
(b 164
(k 0x274579663790a5d982488475224eaecb34c9733b07f8b97297982dd1829e97257a9c85830a74c12ccab2e473978f2948b3475925390b2d)
(k 0x1130974c9929d9ee8589dabd1f8bc9427566989fe85cd42e6768fa6287a46649ff1d))))
(b 111
(b 157
(b 194
(k 0x5793f210932be1e7dbd4a713e40caf3eca32454e4ec1424606428ce518c26e8f23cd032451727ca35393b0d)
(k 0x8fa74a70a790a1e59a3eaf087c4d216e94e45a7c869768f828aa8c7deb1352c6e94e8fc850d57c94fb))
(b 97
(k 0x226f54548aab289a4afd3a42bd66a39928ea0e41dd30f2522a95f47582276af27d1d2856691a430b038abe4b03)
(b 121
(k 0xf69308f284775583bbf5463d51d3a50d49b049f)
(b 163
(k 0x15f2153c9493)
(k 0x2bd670f3ec126a32cca54f46f6095e166a32349327dbb1709da46fb414a141e368fa148294e899263f58225b29534af7d89da35251269689e8e91ec10a786a0a8da2a90a262352d535157db762e91)))))
(b 119
(k 0x3ed0b1512f83a1a8d9ea9d3f4891129187f649a225e4dabd1d2ed3a81c2c7a9463088b2e4a543d0d3f4a13d52220e509225da6a3dcbd3ac12322433d3f51682a1af7)
(b 155
(k 0x1b5328da165897650c5c53a3a50c0c45e1a7e9769110d5c9faf723ac9)
(k 0x8ea5e598a72ccaf8b9624b89d2ac51a5a37a9a3fb05924944963eb341d212bd3d2e44b966569fa479564f95e58b7606a109782bc55464d91708f74a2e33c54fd53a45825995e9190a81becf7))))))
(b 148
(b 115
(b 157
(k 0x4d4a6a4a8e816a9381cf525476427ea2ca6a369a93aa2a7299881cf49d029ad6067fd364287a3b1f)
(k 0x2428793a4c88f93e81344af4ec991bdf682c6c969768293e379fe1329f3bc8b474ff8788a94d9691aa30244d73b55e2a8c95f5d4c5d365a9f7db0503))
(b 97
(b 163
(k 0x1253e3898a08b5a9133d2b4bb29cc565c852f07b1c51f284c51fe426f93677c9515)
(k 0x14f83b055944cef484f71357ba0f1f11d45a0e8b9de82a470f0a360a4225aa71fc6f2661e43c4551d6094f2f839dec5))
(b 121
(k 0x2b60ec540c41c24d2557c0c9190a0ab53f410327d1648c848d5abdc990a1969224544b53e8e9970f5a94ac1)
(b 106
(b 157
(k 0x8fc9572911fa9eb14d143d1d071206a4a76389038f9a3253f5f68e847d233d022e3e3ca4c8f2467b0348d4547642b5)
(k 0x1173cc3165e48850ca3488f24696a42bed1f2841f65762d314858a0a72918c47414935ac0e4aa7474829fa48c0fb2329d1f92a9a97a36917da0e2ae8fa4ab529cef284fd4152f41e06cb))
(b 117
(k 0x93bcc96a9a89a3618f9693f154ad3d97a8efb4750f0fd50907184fb284f24c87ecb53d4749927d2317092bed16f7)
(k 0x4bc017e2b4d7da447926c7f3dd4ec5474a146c122a6a06fb53822df7257ba3ab5))))))
(b 121
(b 160
(b 122
(k 0x3060e8aa4ea120e8aa5ac540cb3059c7d3a79a6a4888aa851681892c4c8b57ad41131d469625194a23d8262845abc8129566e7)
(b 147
(k 0x475633b469827d0ab8aa329a88ba34c18ea2c15e8959a96979831f030a85822177513d5637844c5d4b5d5255782be6b4d49453512a345d672d)
(k 0x227758f9ee9d40cbd31444e4a9aa5b0b3cc5191f0a6cb5423ba8d594d56a9792225aa15e84d62aab013e5a99a697a509229aa8de6c1)))
(b 157
(b 144
(b 178
(k 0x8149a8c8f25c9b27445de634aac40d124eabc2071323517499224791351a4e243032352328d5eb5)
(k 0x49c342069d6297a1464524d6aaf2ac975141473d25d7a5596a11abd2069d2ac22f134996693ad55f35))
(k 0x8796a8bac73547426a8b5a93a489ce85c7c7d4150d))
(k 0x13d86cec26d165196682a1a578ff0b41ce318a5a93a5294207fa6cf4b38684d946ad22cb38aa0acb26a37828e833b8aa528e83496735555314a427e6957a6255c75c6e7)))
(b 115
(b 160
(b 186
(b 82
(k 0x45c265768bc6caf3ed2520a2ce89314fb2a2998d857aa3494953128e2ee714b50916b19329d9825d93a97a1a7dc2cb1)
(k 0xb34ec6c0deaf28d292bb9c23eb34bcfb8d8a306f468fb8ba3a85aaaaf20c9d21c634de5797641acdce087a89662f20d834d1762784f51a9a298f6588bb5791725))
(b 179
(k 0x4eaccc11fd7657cd4b08fe97a171d0bb9a8a12cc7f2ed8257a174d07f50a6a8e889578772bd7725)
(b 95
(k 0x3fa3a5db05232bc1a513434fe6096a91a5e599f70b0a5c6d2546a1606b46a465e2173545c9fa36a5c74fe7d8a5abd193ed154be46e7)
(k 0xfeaf454b12849722a738de4b951524972ce3a1fd0b4d5570fe599f6a292f3ec7f929122bb9d5e8b))))
(b 186
k0
(b 95
k0
(b 157
(b 144
(b 178
(k 0x1375c9269b2d47f04495cd149902469e65aa8c2d48d49a1640cb542caeaf044c0cc1a6921234c12b93640cd616a38c3d0b3049b4983ca4c893cc4de429ca969fc2cfe9f)
(k 0x1174a47f86a8282cf45361a278de1270348c731fd0557cd50b))
(k 0x12381c341cd5e5993a2996b1f23ea692e2d50b2bcb3465173fe6a0939fad4894ee3a8b4a4a3))
(k 0x4de42286968cb8c284a3475c69d88c837d3526218d67126d1d45c5424d16a0a528e9468294d4d53d2bd2909334aaa988a14653f1d71b9d25)))))
(b 111
(b 163
(k 0x27e26b795553d4a5415364259b8cfb0e39ea3aaaa3227d66319f653a4b0d)
(b 91
(k 0x10d1c48e98a8ba1e45c851f06ec95729394e8fbec3ec624f9e68e9128b88ea2d458fa0b13)
(k 0xe30d41458ce289a1a51a3690a4e87c940c31f1e646909e638871c4d471d13b79a4e8f90d4fd0f47c9f21e8b9088fa246132d0d27c9d5983ed7c6147e2735)))
(b 119
(k 0x50d3d0617aa768b4155726a0f69d344752461a122fb4d5faa747421b234da82a68fea2a269489148cad23c9d1fd4d8ea16e3)
(k 0x1052cd1725442a064ea0a8b84751e869fab979a46859f689047a251748cd13f57208b2ac575c97658a07257d93a91))))))),
(b 95
(b 116
(b 162
(b 181
(k 0x286aba3eadaee90a97291ccb34f429c364e8c33b1fc53a327d8c23f96614ecf2ce1a1862b5f)
(k 0x9dac699a430b3dd154ac2ce9a2e70b466767b887464614469630c7f2cd3534c59c647dc56bf2712d3f861a953b4d47f1a4c21f6a730c8b3947f48aef1f))
(b 146
(k 0x1213fc6d0d4452b48d1f07f90a8a6999f27)
(b 154
(k 0x27f19096a4dda8c9670b2e42e5da5981b63a3231c8f24cb133c7fafc6d114542c4d34684bd148f31c7f30d15172d37699e0c23fb1d6727)
(k 0x15f3fa227727a9328c3ec7f27ae44783b51ec393a6a5cc54c74654d023ebf4b46636ab8c3cb48f1fd4b4663e25b5f31d194f646f907f90a0a859f28c827bb4b32e4a70b985a42638d27f96a2ad3))))
(b 118
(b 126
(k 0x29505033968fe8093153a2a51972fb1c446c4398a0aed)
(b 156
(k 0x8d9fd1d33cb92b4a5)
(b 146
(k 0x11f1424193147e027f08ecf)
(k 0xd2fb57c7b25d552cc3c58e2f8fe8e8a898602ed24e38823cd2617da52429661fc2f9426a966618fcb4544cf53876a3ca78a90619f4342c0fe614bc7c690a7428d249bee5adb))))
(b 110
(b 126
(k 0x1067f28c0c67d0acfe51cec124fe4e89d28ebe4f1014e8fe7315f85a3a8ca361dc9d3ec8d91a0aa594a6114b4b55f938b3bc63622a492963e85)
(k 0x3ecc749d154054115263a32919429390abbc7c33d4e3b91e8ab6c8d))
(b 113
(k 0x1e224e973851f3e50129e5aa52364bbd47096253b6c07f909a63646a7e234b14847f29e4e25a9785b94125624198e4491e4594e57d0b47c49244fed3)
(k 0x88a328fa74eee529c8f21c9189191e52aa5e2246977094e8090e4b4b128ca529ced698fec7)))))
(b 103
(b 121
(b 179
(k 0x19715065a3d5a693843e4a723d5a70a4c146ad659c24792e53a848c9f2aea9a4ba4a96b1c1a596589f6299c26382ea4c8d53853a8d3559847d2d575651d5dc43a3a53834b3d1e52d4d3b4ce4701)
(b 183
(k 0x3c4e50453e83ecb44988a3da9ea72ed0c65843c04e5539e24b98e96cc411f112494e63a9e9688aa5b8f57d3b95a3431dc24392e11e6f4455a690a78c8cb31d0129e5a449ab67)
(k 0x2234f3ed012b52b065bec8cd5d354cd432e869404c7a9a9e22a6ad5d2d9599755c392854f232812226956c8c43966478c7cc47698f230c796af644d0cba25ac719489b389696c8b31c694455b0b)))
(b 146
(b 114
(k 0x29d11a48d23d94a47c9cf7057a29313d516515357c94e889631b0cb184d22b94a92a463da2253c2c26a69b4975494a7809631f)
(k 0x21c4b461479f248d4e08fa14df0d46d65385252b562cb2ac2cb1953a2247847cec3891e53d0d63294ad85871434ad3d4aa8d290a86a29ea88a3c3fa9e36b9))
(b 136
(b 114
(k 0x23f1d495111054662a9291f1bc8b9a9a4a708b8d86f22e664563e53ae48a8a6928fe2871547d2d4d4de047789ad1621c8d2051f1ed2d20c914554e85)
(k 0xfe37a9ccf0de5c86f0206963eb3d0a51c74b14f54e3f9e25091eb3))
(b 156
(k 0x286698591e88b1ccf2c50124680a4a4650110b43c945c8d315458809ec4719d3588aec2163a78a4692a9212f1b42c7f1f65acb)
(b 101
(b 186
(k 0x4cd1f49cfa54d672a71f1fcfb1c51eb916749d2b78a3e51a468086a9f4615993525c711cc5317ca365b1c0e62dc7c809fca6256731a5531c51f48cc2bb)
(k 0x1e2c70999c5478faece11665d9f249a322031f3c423eaa8fbe58f23))
(k 0x3ecd293a6640927b3901454f98faece125cb1))))))
(b 99
(b 183
(k 0x324cb48c3db4c0b9478d69647ccb2dd0a63a467f069ac4ab31cb72494e1541dc7230b24d54b491428e556a3432cc3528a8c551b47d2d69bb44b5b68c82165b4b57ca51f4496995a3ca46b3)
(k 0x3b636919eab731cb91e43482ce2b2b1a41a5f259ab52d236461da24ab5671c63f57))
(b 87
(b 105
(b 162
(k 0x5ce8e64c2c3259ea594a7291a15d4b1dce523c875f9db27093cb592639165da225b817592368c2a721c732dd7f23)
(k 0x2ec71234ed3ec769f6459ac3e4c965919324db3954e5fc8467a4633e164b5f61972d484ed234a29768aafe4e8f))
(b 113
(k 0x2427d08a9bdf64b8fe7097685444f931c11e429f5a66da9c711da488c239871184fe25b3f51d330ed3ec2cfb206a9aef274296ea5)
(b 101
(k 0x2ce85445f69e91a10afb53aecf93b4c9085a49f2b70939ee560c2211cd1e7d9763f8a6b4c7f5c49114ec92dcba0619aa3cbb1fce2bf)
(k 0x3950134c07da4e5d51afe02a71c48531c478d2389925194e63878a8cc72ec7f1c4859a57e42a74ab))))
(b 79
(b 105
(b 183
(k 0xb314c6f464db3946196646a2c8099696a321ed31649b672a9c23dda3b9668698e90962539ca17191b0c6f21c2da427699e4698ea714d8ca9e6481cb255f1ccb791ace02bf)
(b 167
(k 0x131202bf4644b71e2097e34abf43080b0ccb2cd4a3488b08b80bb47b1a5927289a96696a6290a7b013957f23)
(k 0x232a552d2b18e5f8d231ebf5ce0288863bc429d4a485155f90e34c04cb4b4e5ab91532d1911198a7a968d2a18a1dfc695fc051d7dc8cf7)))
(b 101
(b 116
(k 0x167232af2b1fc714fc2ce02fb0d39f86b0b3940bafb4b5a64b8fe728ee61863cb5150eea9c056727)
(k 0x49cfb48d9265a9c2154e889f2b71c421662388f63f863c8d0176b0c95a467d863c8d011c44b6af2b46a1642d330809dcbb234adda3d8a70ba3e8c2888a742a3453a5a85a5642bb64eb3))
(b 97
(k 0x3240ef1142d926d9223eac4d328c93a46b71c42499e90a4646880c9d5723e5638afc93895c8c7d69a1625a8d48d0b648e20b6a72c47d23d0b1c57eb3)
(k 0x78b1c8f214b30ba7b9f648d112232b53d3f9391648a9d0b))))
(b 91
(b 159
(b 105
(k 0x11f114b44662296a3ebb4844865acb2c4bf15b8c992a195f1a4610e5291cd439190215564d4c0e5928cd2d778fc04e1)
(b 113
(k 0x8ac7d254b4c32fca325ccb38447d1e5297e0a71f5892ed3)
(k 0x4648f069c04773e9c24392e47a22b130cbf042a35625fa5a47a9c53896a3ca761857d0a88984a75d96229c52e02c31638c90abb8f880a3c714657ea5)))
(b 183
(b 105
(k 0x1771948c2fdda25a8f394cb25cb1678bb1ad1a6929c14b7bc657665a5a918c6648969852b2c59e2fdda39)
(k 0x46a1429c7f52b0c08fa14728d1ec69648fe76ac425a8f8e5671a50abb0f62ec8f20c775294e29c7734d46bf17e58892518726791a5588cc452d1fcd3294ed09269c7d0ab9))
(k 0x2342ed012c63e65986a5017719357276754e3eb918f08f5f986235771f52a76559de999ee81a460bb29c7d2346c855884baeccf46c2ee029091f1f40d5a69)))
(b 159
(k 0x51c9740cf51eaad28d2325410b3f8191b4452346501a38fa8f880b0cad5457b464b71a454e3e9fa14c2a5)
(b 167
(k 0x7131cb72e4ab166c929c76876d5cb31853f5ed7360d0a23eb938a952311f679667694367d92ad)
(k 0x11f215032ac9d124951c406164c7e026d9ee8ca8681ab4a5a4605b31e3f2b2e43d1c4769de176f929cc331e3e99a06855ed4a29454cc3529cb1f4ecf72dd3340d23254186e58fa068dab4d347)))))))))⟩,
⟨(b 121
(b 108
(b 162
(k 0x36a4c4be2a873f4b34249f0e5979664f84fa86125b14384a2687a4e24e391c4a997a444393e429264792f2455306993a151b2311db8ab21cb3b4bd0f9eaca4844becb2d424b67f)
(b 166
(k 0x8fc350b4849f45523085244a1439663a8854f8a142cff43)
(k 0x44d228596b0d051dcb1da1824e3b6b51e1618ea91fca15645b49d4797c1c27ca18589148cb319c8f16e4f05093c8d1a34a3e5a95285942fd)))
(b 110
(b 162
(b 98
(k 0x919cc4323cb722d091fc46932248e6548fe5304094cd64785aa04852348f918fe5b)
(k 0x48c1e4ae3a9028f21c19f114790ea9234a51fc1ac8f97a1e16a4523c751368608f97c8d1a17c8f12339a9a7e91e9c9ac298d6479fe3e99))
(k 0x9693f0d09b13691a7cb52691a47a5b1924e84a1673a0e969de26e9942c9f26d114d527869fa8507f41e1a4b47f42e12c7))
(b 112
(k 0x7725c938d63ba167799e83a7cad17c8296a50922569fa8f08c9dd1a84843c2448d262632f1d49347b3d5a0cb094d423cb648c770a70944b3cb525e5a9aa47a6a39d2f2264687a353f01)
(b 111
(b 98
(k 0x24e8905b90a0a848931ac75226028d1350b14384a6a939269b2224991224922a9)
(k 0x8fa6a889dc8348406954ba68e2662246a0a1233991648a64932a60277a3d0943410b0943a7a8e8de49a1a829194450548cef42d1e9b))
(b 105
(b 98
(k 0x41c48d0a478f23b83b934e70124c830e609b053c9263aa6c405352ba12a3926a9)
(k 0x6984a1c0919a4ef014359e43a4c7b14785a0a4c51d43d0b28698cbce9098b9d0249a872380a3c710e5549277e99e8c8a1c361263a5c48d1e97a3a2866d1860ea38ee86a1212642c748f1ee169b))
(k 0x8acb4d52343fb943a65e948fe4bd0b88a3c23e9349c6772a168a8979bd1e88c0509))))))
(b 103
(b 187
(b 146
(k 0x1554ee923ca142ccb21421e0e849fa93829e2afb564fd4282350e358f61f80ac424e6a7da0e8488ac1c9924c8d4a5254650936884a6cfec7)
(b 166
(k 0x143154843f29cfd22ae9345191153eb1c8a8de5387eadd225299f01)
(k 0x29c8f21e0282a42b74b4a53ed0742c9b0c7839d2528fa2861646a626892223c53a6a989d2aca1c8d1cc3151e298d65393e46a569133e030f)))
(b 199
(b 162
(k 0x21e43cc5194b4fd3547327a67a9424cb34691619e932351e0d2a72358d5450e4f8932b46515469234deb50d6498fe24cc7479224484998e2a91cc52454e4387f5893ee5)
(b 166
(k 0x39642a74344d846a9c9b72906449a2c7)
(k 0x86b94b525a729fa88a4e10b90b953126d8e24b43445d2fb085a958e43943085c365a9ba329347c89046c752da19129ba7ae95a811ae94ed6a6396343034c753b1b5270b225cb07)))
(b 193
(b 111
(k 0x2568d0fca521c2031132a4c808927da0e29c9f26ccb889a449d1a9a869858925294685)
(k 0xc72030b4d49b1017d98e83a9a2c4fb10f01859fa68c24e749c80829d0a4792e6d0857d9fa84a027f58a6a24e8fc05154350910134ab23691e8a8c2abbec404ff0b63a22e5))
(b 171
(b 67
(k 0x2028d2950d41cb54245aa12d11ca5aa8250c911b5358a90e69)
(k 0x1270120c4de128fb948f101b3a131505acd509808fe7d9ab573444c8ca4686d349f63e9229aa1a24411f1512ad6022f321344b54952d47d3d5061343))
(b 159
(k 0x11108f88a6e80ad449e5289a3ee51019588acdd1f50531a19bb09)
(k 0x39423e2a48c9d13464939628c837a4c694549f21c938d24390a2145d4646949c7d6b0126ca524e4d88f99485234695a94b0722a89901504b131e3f09))))))
(b 91
(b 181
(b 162
(b 108
(k 0x15a8d0871c91b4d4845b1fc3ecee27b1b3f90e4f83fb947721d1a850ad2d47246adc26f5919aca97a2b09)
(b 112
(k 0x848c6773548d23c1be623d90e3488c9ce7746ab4958aa8aa4219884b44c64299e22aad49cd14ad1aa70692690a689272151a9f)
(k 0x10f0d4aa4a8ca5cb14cf27cad09e97d464593e908a18727723d3129c5527df60d44d099268ce49a5617d0aa746846cac8f67ad4a5)))
(b 159
(b 113
(k 0x12e6b1f52d484d50de7793235a6ca2842a6e8698a3e979328f1098dad6a2af69787f1dc8f42932b1)
(b 108
(k 0x4a55f43497a368522a8da52a6a5f27415091154b89294932516128288498c455ca20a350b43)
(k 0xa75bba49f10a3b8de6591e30a4e4f81bd0a990a74286a27d328da1ad4692943499e59c9349c47d0d2f1c81de8acb29c5154e6b197211651aad)))
(b 166
(k 0x4dd6256a8e9fa330d4bd694b42e49ba29434bd628cc544d96253a332128a11ab531499749630f)
(k 0x33e3eb544cc51275896e538fe6296afd13262858a1a9b33c46d0b213a66e468b71a4e93161e136b52dca722a8f13e53c8446a3697ac64f05))))
(b 166
(k 0x2e52d29c5195a284d15393e284ad4dc54454a774a3321236b6a8698a1e908feb12625c843cc44c5f7154dc9f112d13156e3f8fd4c56301)
(b 162
(k 0x638a91a68aaa4fadd2d33c5358a18c4e6cf1526f2b1a2c55b8e256c645653953424d1a8da2a2a8e262a4e3fa1562308e6748de5c99ee5)
(k 0x16e629d30f49cd12e42c5ca5a6323fbf5213bc2c49094e5cc55ca5688aab5534ae1e82a22fb))))
(b 181
(b 85
(b 111
(b 159
(k 0x115778c2a297d2146d3d2c50b14d519bcaea3696a2230aaa90a8a98a3e85a3c094b7538ee47a16309621853142d1f04d4c8ae498f230d0d4701)
(k 0x12111a11aa74c5436798a43963014549b08f909154861265a7a4da2277808b43598c69ea8cb6a8628d5faba56cf80cdcfd1158484f4bea324c55d4e49b3e02449371f19e51966b39370b))
(b 101
(k 0x26277cdc89314e73f5051015999e34c2c8d06b1fc698d899124813165e859ce4991a4f89a2ccc2fb)
(k 0x4c55a51c050d08ac056ea731c092a3a1ac41fdf64b88facd322b9a23493e4aa16629f484a2a10da1a168dbed629c9de67b9413744a5d7258869859327782665e8da428a8d286a0ab92c5f69b)))
(b 111
(k 0x4042355aa7344b123c9304d9bc8f56880a34455391249b3c4097267895a1f018493627c6150df6a3)
(k 0x455f653aba9aa42b7264cf0c74355a53a0258840532b309228d32b93ec243ed5a1f715434ef5c9fa67b940d2ad4b9629b)))
(k 0x57104da398404773726d46888fe7e9a222aa32cc9f15cd13ec247d907425627ea0253a22e50b927d467291aa5))))),
(b 91
(b 157
(b 162
(k 0xb10e4c11543eebea9b5c8d126519565891eb91f643aa42c6ca55a7acca361bc54d06c12aca93ed0f27)
(k 0xc17ea131b093b049b8c9d2389ae54a130f0b9849d287a4efb0b1728464a674b96a249d3624f7b6aa369f9f61aeaf2e45b84a2f21))
(b 162
(b 181
(k 0xbb98d2d194892860e487265de40becb90ef6cd1d57cb72e6866ea349d12b7793acf)
(b 133
(k 0x213212a450d534f46c548e2438eee94e444636a191b50e12fb)
(k 0x44a9d1523cfb374d525a449aa872c46798221c8f548c15658f4453557e4ec908dbda4e2e8e233cc1235dea78aa10e6b2248323cd52c47154d1cb9)))
(b 166
(k 0xa1c354748c57e2a81284af05326e427d96206f4da84e98aa1aa9145538ee428a75152174962508af27cb1484588ee3893699a1b5c5055e558d6458ee08565a6ca38aa361dd62b9)
(b 159
(k 0x1111d21ca223088aa228f2c5218daa61fb53a1b5c2870d6ba2a15f2edac8a9faa4aba2150d95d0dde27ebdd0d73231ba2d65d77a8646ac66080bf5f96dad2312326d0d7317)
(b 160
(k 0x545831735429d82658de579262fc341bc8f2255211ec9608be1627729cef305279ec551b)
(k 0x324526972330490c5ca9a96449923899ea3a2e9191a26867bbca952c50acea5c56d62d6b9465474352760a36ff))))))
(b 103
(b 162
(b 100
(k 0xba3f18d0241942a715c7322c932147127c44902968e250a3c409f68a8e217a1a6f2a64498249d3b3e9066b9ee3ed0a87)
(b 172
(k 0x2249f23d152bc22d5ed529cfb)
(k 0xab22cb1030aad0e59a0c890d64190e478439ac8f2e9aa1bc8f3548b3885d1a50d354652347124d1c728ca1fe8743ce524ea25782ad0e53a0e5a116af27c8308ba48ceab24dab35)))
(b 168
(k 0xa2a4cb92bc2159637926358ce8e9664fa4f110835392657814d4ea114293214b32bcdedb0e5509261f4833793ea3)
(b 174
(b 136
(k 0x96a2c72a4c25a8cbf4fb41d4e127074d9bc3f54293a1624df68c9ca8f)
(k 0x2255727cc129c6594efd3550b1f65592672996212b94d5273a4934d9ab1141c21c935390a4487dc5c893a53b42cfd479626a93ea3))
(b 159
(k 0x1470945d6b2c496a4284b6c4d9ab11)
(b 165
(k 0x26cd50babf56b969aaa31218baa28ea7214f85c5d535ae5adb151969fa9397257a5284a4211f2d48539516322429b474a701bb951e53cb5d347)
(k 0x13d3dc848f7475094d91e299534650929c8f968a36ac3cb111943cd2748928b837abc534b441ba5198491f21))))))
(b 97
(b 153
(b 175
(k 0x3f53d45521494c14449199e60a430d)
(b 199
(k 0x15f2d4842ea77a1acf0d4d43053259a0e2bc894352d184e301)
(k 0x495dd0d3f5111c4388c2bbb5c889371860263d2b1c44959c59d471986cec40492598c32310d67a0e2aa7a1427d599820ee4d9a49f2cce210b014347141d1b5f)))
(b 133
(k 0xe54f4546424fa369690e3bc0515434fd26c7e94f48e02b310d4390a4ca2e388579263221ab31c6be27dd20ef6b1855f48e0309)
(b 53
(b 193
(k 0x1678da568ba669faf7094453942c1435f1851784a7f1535422f43285674fe130d11b428422496b5bd33b3a8e958613552b216f701)
(b 223
(k 0x47422ee98a82dabe4242850d0e1b0946c425d28eaa2949b64268eafc1c5ad321ca87a13473091aaf90a2883bc24b39194301)
(k 0x57e36bdbdd0b4acfd2151743483a42af892c79ee15e50c24cf2ccc18bd8d23)))
(b 63
(k 0x4254f1077e9078caf687a42a8a6a0b6c142521132348e246dd6022352149d1c0ef0d84a8249a431717b54e32859fa8481c6bf5928e024282890a24c06eeb1a2ef7)
(b 193
(b 162
(k 0x16d32410714c8d23e8a35f0714f91a4907759d233096763cc7d7d5553e36a388526449b1e4c9c70e1d)
(k 0x29e4241936588eeaec25514cd114e50b04d8ef4327d5d46612c78c249a171535423b43264378ef7527e130d))
(k 0x28f074552143d2315f38aa701))))))
(b 121
(b 67
(k 0x1028f2bc7121d09087a79ae22926a1224b319e9d9025990a7795e202b36b86b23cd32bc41072aac8f1e9dcd522a6442e9e6b93222b0b43523778af1dc854d4871c4a13fc8a214db24d029b)
(b 83
(b 199
(k 0x808dc49932202691dce94246e6726d110ab349268b21a47926202c14f9125b9625b)
(k 0x9a9120ce3922ed6405ee88a465ad4f48d2785824cb6852648922c26a672db04f7bb86c4059e4da0e9e91a25afd3dd0d41d835f))
(b 99
(k 0x1549d9de851f40725b42ddc839164c90b5f0c16d90a9ea121090ed0c0d24545b050b2dc5c286454687d21c116868d578871bc71077bba349b428e649)
(b 75
(k 0x5b080a367624c8522aacf722441e9e77a6cd70734ec8a80a6a2d880d1c4d779ae9910db1afeafaae24daea791216c4957d47779eeaf)
(k 0x8d0e49909b2cc8a4493e34857d1c228bb4345c45b0489124f7468182e51a5567722c9323446912af06b229de8aa15324111a249128b9633041d136ef35d3251)))))
(b 133
(b 85
(b 67
(k 0x13516d2d434fb26c80a42869097daae27b45485154dc444b61290a1a4d88aa3c992cc6f2bdf6db)
(k 0x2bc0e40a0250909404a128cfb1cddc20a1a9e855c6d0d849ee4d847c550d425017dd7c3ee8685a1a509ef171362093222aab21c994854249))
(b 100
(k 0x9a7b9f4a1080cecf7599f68145c4047aa3a9e9c9ee8b9d21f5f671)
(k 0x8123c93284808d22e8e20ef013bd2123cc25083ba7c9924cf70e26123cfaaf021d5e512aca13e9369588493607404fb40a2e10130994fd3dd0b24d322026b06c491326145c9351ce28b)))
(b 85
(b 175
(k 0x59c1fab333dde85cb51134d3942442d3d6d9fe50cb984c5426d19b38af4b54584aa30d22220f1950db67ba6b211433bc8257aee9d9727b8b39155f50d3b53cc2fb)
(b 99
k0
(b 157
(k 0x17258a6709545391278589321043adc8116d5791a6a308922367d9847707d916763b902712c54701)
(k 0x5dcfd0af8499f0d3fd0b04d2496e6792701080dded65794957cb777a165cbec25b0b4550d55ebebba0428e1a969de4d84ca76212bd773fc817da9e61))))
(b 67
(k 0x2054edb26c2e6028d9f6938faaf040c661e7da1221c276c1228b29910e68a047180972a3)
(k 0x808fb5f51c87851c058f51c8b689f690962812244f851e02815195e7145c4664239a02558fa0ee809628d2ad6e059c8b01289f54649))))))))⟩⟩,
⟨⟨(b 154
(b 95
(b 181
(k 0x4ae9676c452f25a8095eaa9a6153252fdea4dc4d1b0ed32a863d9522da9b44c4dbb54355c819ac2c061aad2d5e4d97e405666c81858659a95da779630d)
(b 167
(b 200
(k 0x294c3093cb4d2a1a32af2cced23296a6abf0af89a7a3f97e599dad3)
(k 0x96a82bf1372907d8ca5ac3cec0cb19698fe9c94b5f0f55497e599da408f51a41a55f732fc1a50b370ca1ea5242952278c35f2953735))
(b 173
(k 0x619a51904f8d2c33a80dddca94bc3d4e8fe234694b5aaaf0af46952b3aaa4f9974b8b39a586f50f94793e3f87f0733e94a3fa75663489ae5c1b4bd2ebf09d97a9294aee9aa7ed3)
(k 0xa5a032b49d3f26e0fe9d2bcd530e4f0d49417f3793a664da327aaba979de294ef95c44186a557d4d82a7f1b))))
(b 103
(b 185
(k 0x1130818788b4b5672054b4d4349b2bc1f2a589846d3cf9444a6a049f87b5415789bd5167c8bad3d4b3b4d988840d1e1b23)
(b 200
(k 0x7bc44528bdd5d4f59deb131116c92786902a7c8c91afe40a5aa7ace5689b226bf902a7a3cbb2bcad1354588e339f3676ac3c496467aa82969c21ea64dd686599193254108f529672d3d6ce4b5db0b)
(k 0x6a9f65b13324f51024e82ce8f4dcb4a56a95a7ac3c3e4baabc8c99a460d23eced237a94a87a821673e902a53246f2bc2527d2b8a6498fe768deaca6e5b0b)))
(b 99
(b 183
(k 0x15f351f41cd5e5295a8090a699934915a1730f4346961886abca56a94991cb461a56468a4abca54aeaa769b311)
(b 191
(k 0x43e53492b4855952b091abe1a8dcec8195a9592f3d50546d03435aa4ecb41869b56a566996620a4957be448ea66c9da246799590b11)
(k 0x10d6ad9c2969b87a2630caf44cd33d4c95353b4cd190ad89c8cd357)))
(b 87
(k 0x246af27d0b0693262204baee6e8d1a57e698fa9d0d31fe164b90a6aae40c28f968fa0e2af889377ca4609d69ca4d532417516519928f0e280a1a735fa945297e919da57992ad)
(b 79
(b 105
(k 0x7cb24878c22352344d0b45a949183d93ed51a4812761e85a6c22cae6a93abf)
(b 101
(k 0xb322d3742c3ea2613a7d20d6638cb42ce1e89be4b124e61a569b9627693e85c4425e2621b3f5993e69936389354fe16bf)
(k 0x26cb110d5f911125534fc8534c289f47109fcd63280a0a87a1638a22a9afd6634a74a3)))
(k 0x56c3c446565c815b4ba9c3d034d51b34d1c27656428d25c8aba6d5a9fcdc26ce24e992529da56a230b))))))
(b 142
(b 162
(b 121
(k 0x256b34e9e4a12bd0b242893ec9196685ab496a3295a1e858939a86f56e22a9)
(b 126
(k 0xb929c851fc732744eabc8328cb1)
(k 0x98a2e6aad21e85952449f62430b274a94c51128c44d3234a167db0e5a4c52b4d5294848991a944b64e9188d48d127da164851154885c8511121a6abe97c8d32af)))
(b 158
(b 106
(k 0x29299869cca915740d4223d32389dea3953213ec4d6aa46a56389f69095311)
(k 0xa11e490a229b8de54a321678cc0d3b2a529969969b25a9aa428ca524c9526a88f889f625b39465294452191a944d5234b61e7d8a3a6d1f3eca988a32c9))
(b 168
(k 0x98a9a3eb251f444994646f32c26e427dcb49b94e7ba7677a16969f688a3e2c5193bd23184a93ed0b4b532af)
(k 0x699aabc528b94fe7aa49212255e5252b4c53f172578af4c4ab50d9e5b032a442854e6eaf08f2be929ea4291b252d7da1e77a3311))))
(b 172
(b 134
(b 156
(k 0x1769d284992b4ab0a1899f656b0d0b089284734ad565d9fc3f91346d0f236878fa999fd2b173a4a1e73a687d8586523c49265215eca12b44b54d39cae46a9)
(k 0xa6cb4ed2a50d176a6a32f92260a6a93ee46a6aaa4ea928c8a923c8930e5642a43010ad3c9f2202994e8fe86a16bf))
(b 158
(b 106
(k 0x8daa9245293a5591a4ac8d91a241f71930b0ebb9ea1248d9ba64554ab23e9a27b0151521919eaa9)
(k 0x4dcf447e7a2757e8c936b32ac6f08faa489524e6bb1922467319d5244a6e769f612b39a46a92adea4c82654a8b1e57e8f0998faaa47a1e1f647b25363edeac3))
(b 162
(b 118
(k 0x1f687a94af0a5a9cb4f5)
(b 110
(k 0x2061eada941cc8154b24992fc64bbc2963e4c9423c97f23)
(k 0xa515a5f8fe648f519d23549327da7c2ab2748d120654fa748d47d527d9de4cabc0fe8d5494a2468915591a655e7783fa65213ecad5f902a7)))
(k 0x2bc4f94a4d8fe4595ef50a9c3d36a095e1fc9f3eced38c8f2bcbb7a89b294993d4fb574e34ad3196b0ca7))))
(b 184
(b 162
(k 0x91a94bf2e4a126442d2396a9639a1e8caa46c90e538fa2a5924c9f6123449f6a727c715f87da64b169a8c1f72d8f92d87a46c315a90891c84712751295852984d357d2346532247214148f1cd52af)
(b 158
(k 0xbf89a3cd329d190b0c8d2152a06485922651323d035fa329704ccb6267da0ac312181986919774dd2351c4fe4255a4703449f644d5f30c61494a748cfb4c9133251948d52af)
(k 0x57a6a4593254a426ccb525324bf464e33bcd33dcfb)))
(b 190
(b 181
(b 162
(k 0x127224af234a10af30992ad12157a7698a5e769ea9906f5194a7a95ea9)
(k 0x242a94b9b23f9925f9a661bb407d43d16a9294a1265b269bd4e32bc76912578971e5033266e4353243d9755cc922cf52bd52f9))
(k 0x6a8f30f414d34650d20a8ca6e5d9ea6c9a69d30c2be5a8c9b28697e131419465fc3d0b4860212d5cb4ca3324c37684bafc4e91661c3d191219babdf303))
(b 118
(b 181
(k 0x3e501899369e9c676a9421e264d9daad42c14afb80a1e81a16811011a53789a4e869daa11da1f6a54ae02a492d535013b61a8da1699)
(k 0x52537043ecf0596a4a0a12b6930f4952b2bcd33260225b677cc0ced))
(b 106
(k 0xa92669b2538d0324b05434f7242508d25f854c3561564bf1f654a863d93321919ee82be490a327ba5e54932ac8a95642655a858d250a5b214364701)
(k 0x1035041672d81946ed1239699651c34f712d899a6659ee86976f50bf6c843ab646409327b95301414f9)))))))),
(b 162
(b 95
(b 110
(b 82
(b 132
(k 0x554bf0ad2d16caaa7abc9cc9ebdca9)
(k 0x2131b214c72c6f72a52d05e408b23b839895427d85f534731145d389ee2a3b357c21b1e3997f4d18f90c24f720953430eea8a422fa224857e969556791d4d53d525514b50661))
(k 0x3ec7326a699f691984a33dc19e6d1d90254828becb52054647a9cc303b906339846d1f586d511e3b9623996f50e460cea31cda69d))
(b 118
(k 0x1636aa3dda5096a613dc8328c0eeed309168c99e5c92d50d3d33ced5a942934246aa1205d30d7d6aa19425c9ee7f1639e8b63f91a7da4a67a9c7694a5198e3f94e41aa2969318491a9d)
(b 102
(k 0x6d0bf488b5428fa30902468da3393a5c98e54c647f1462d9223f8652147f0f46111ca35a97c184fe36a841850a4e8fa46952c9)
(k 0x3bafcc9050ae4fe5a93a2d4612757e35b64b1024ac53a3f9462f99250b4cd5))))
(b 99
(b 177
(k 0x2a4c72e4b730cb326698a9a28cc39da5230cb331e6a092b92d4a9214a4aceb36716a61a865b8b696d672b)
(b 197
(k 0x1fc69589c48d2a42a57293d4cb730c54a964cd4b469232b)
(b 97
(k 0x16a712cda315f96aa21c6c69dcac95a76b782ceab2d1ccc7356660d2712cec767)
(k 0x24a36df5321439cad2321259a56468e26a96f6b123a5858d6649a98f642a4e2c72d958b31c4b68e3532172618e59aa74b58c714aed661))))
(b 103
(b 185
(k 0x7331c534e68898eaa9222ce6b1b041408c2389220fe7149ca324c912e91b43)
(b 205
(k 0x1cc9c1fd6643859a3cbe21d2666e4e24ce26109ad44d5b7ac61496a0babb355359383faecd558ce228ca755509365f6f7)
(b 215
(k 0x64d6f52d6348ca58ba612d42d50a5c976911669aa7649946176511a5ee488c205d5a9fc692441fd67358da9671)
(k 0x81a5d655f42c9d17721e662ec5b2cd3542ec6afafe292d92cd358d859a54912d481a19350b3859ee4e89dafacaaaccc4d59659a163fa7a6c9262cd3b6352c9a9663f90e5185d9fcba48d0ce38f))))
(b 111
(b 97
(k 0x2456b28cac6116622a14c788e618e6969761671b4b54f4ed2b28884aecb330d4a71)
(k 0x8524c4391e4882ea44614d5111ecb91fc50e5649a050aa72ce488ca2e8929590a1267d388649dcb71fcd540a8c15facc6d53408c9a1d274ac59d0b1b5acc207f5ddac851846184f214fe74c6ce2a5))
(b 91
(k 0x50c6923c5f91e679962b2309c4851ccfb425195da94a329c92a12538ce439a6a19eeb103dece35ac4923fa32458bab9)
(k 0x51eccc91878daa60c3969665658df632cc331ce2a50b3cfb0e2cd5f5cd0a24845c85091ccc30c91cf1eb328ce29d))))))
(b 177
(b 186
(b 95
(k 0xb507f69a42b32a4cf28cab2c4e511e930e92f98e509625ca9cd50d53f94e8493ac3)
(b 99
(k 0x31cc3424850c7a06962b2849538f6bd87b18b3426d60feb530c4093a3facebf2b07f72972848b956596619595254d58d6767)
(b 103
(k 0x1638bafb0f2b13532d1e5987ca6a8f2c4b3424e38f26a5a97265847b2ced354932c4e367)
(k 0x1c49d214c703b9654aa1ac66992ab330cb952cfb02436b58ce2a55d94653842b2d09589a6910ee488ba409260c3499d2a52c4e208fa3a4d0928ced2c4d3081a3adea1a96b3a9d0ab5))))
(b 146
(k 0x14a5890b092645a962cf05d9c499b78e62e94ea1aa426aa95d94709d4ca6a3fa7f6f14e5d4642e8e240d0d6b21)
(b 166
(b 114
(k 0x2d29d4d4d3484a72e42154e1c53a749a6b50a732c7fac890a2e6aa92c4276325c9d291)
(k 0x5abdc536422fa9ced2dcc314d598b52c4bf2cda6538a1a8463e8650d35655e41669d699436d636427f152504d32c50d50922cb))
(b 158
(k 0xcf1648caeced31c6598eae9514d55d5d9db330bf6aa22aaa9a92a528f16a61996153113b58ea104ec3566d309ad554b4783fced4325d35ae848a949d2a54352c4654a549c57721)
(b 182
(k 0x141242a696613259c84a13fb4cc3434d50d342b2c2b341909f6a5952bb)
(k 0x232a71fcd315931d3a539424996f2111e53859a3ca790890aa47f5d96931cb355596274196b950bb54d0a7274a1a6996b32eda735))))))
(b 180
(b 167
(k 0x1430275767140ace24c855a8e54cccd4713db689213ad938a5a1199ea8ed950d094cd8ca198e649721b29d464b950ca1a156a5cc3669b634d5470fe72909534c96cdad333f)
(b 157
(k 0x14111e8c8a92d576f90a95d94e5f962e53ed3f34c50df6638b99fa66232b52e4c75d96f09)
(k 0x2a69ac440bb49984c72cc7f284b788a3269a5a84dac9f8325cb632ed2b8896e8489fc264a69a5a76a744e9763f9664984354ee52ccd90854eaecfb888a925d256a85d4ac8551ca35b9db43)))
(b 168
(b 197
(k 0x424a92641c5864b4cb5996e7298f84952a121228596549ca5d93a29d3242da42669629ababe4e54745a9524c9433d4271e24ac8dae7f33042b2d665b9f649612d3)
(k 0x1252d4912151112792a221fd1149542699845a98e186d5166638e2cb2dd436b059d8d5f50a4e42aa28493d444cb4258e9d2d261a4a7298e999a70b))
(k 0x26566479431d0545b28f88865a32bb4b6d21ef09588b52449969bed0b)))))⟩,
⟨(b 113
(b 87
(b 116
(k 0x51d114552f39cf74fc459a6e525e31a2667a3c4462a22af73c4e925d1e9b35445602739ee7a838c05aa10a7f1c51eaf)
(k 0x57c248734c7ba02458f93dd5697a626aa220dafb33c8f1f63891e5d1fc81a2a7d57838b94cb4c48f35447a631107d97916969f3154d95c34d1e04d4dcde2a7ea026a9d67b))
(b 147
(b 159
(k 0x34d1d4b53b2fc9732d290fd8c986698d39dc048ca3e47d3b8e83e91eaf9492ef9)
(b 183
(k 0xf14c6229da02b395d2d0b1b9577888fa69a3422a5378a0296a723f81dd5b591747f729a6bf07f5fa3e9691a47d564b964404ee469763f9a6559111f4d347d155885fb950d30cd34147b2353649)
(k 0x5252d444ab3e47ca031f4bc2c6228ca2a8fa1a21e7d41439563113e51f2ccdd13)))
(b 157
(b 151
(k 0x5dc250525e51a3f014341755e4d96280a130f)
(k 0x10f28d212b4f911999a3e4857347cf944e1f4712184a66829aa1f2908ff5915b0987937374540f12c9caad16892518fe5589b59c7b4c51f0e53193678afcba1f44918c8aa6c7f1651f3983fafe0b27))
(b 132
(k 0x49d1a8793626df6969341651a6117e8a9e215572a332752d3788a3e749eb2f)
(k 0x61be4e549cf12c4979027e986398c224e2ccbd091351f184ff011f6b39d624e7d3ac9a49cc2394f53ae5e4444d3ac613d8759363ecb)))))
(b 105
(b 159
(b 122
(k 0x424a7226a19d294be52f21e9b955979374be87113f419239aca5a979ce0c234c25294be871f)
(b 147
(k 0x619acf9325293f52111d7a9f28f9b28f2c447a3e618186b6bf97a8689a3b01)
(k 0x1218aaec23d152ac935d992579864c48f3f48d204c31564097e4798743539631134c2fd1344a3e1098fa9cfda1811ea75fc54c32065f01)))
(b 87
(k 0x7b33d11424a707137a26678b3c25134ad031c4617c8678e54ecb202728ba699e2348e66a888a2a511a51e404e21772129c2e93b0167937084c06e69d4fcd335472bf)
(b 183
(b 89
(k 0x2022966150e2281a3a748168b25322ca77ba5ebb053965ee69a5ec314e39473739869790f4550130d2929caf395aa699d210e6b29c21de257b547311578a4289b95eebf)
(b 124
(k 0x29d113c43962286a0a9a9fa8eb9d2f069309166187e9dc8f0d2c35f94f01)
(k 0x1b3214bc691011ca5ec32c453a3e968d2cb115565ee96a2280872a9caf34e42274d53a51197afc26878984c930c39d86889d2bf1c91f4b41eec3789d2bf34cd29b)))
(b 191
(b 47
(k 0x23ee71ca43d217c9e2f733ca74bc50e427aa2a82a5a2351f5cccf87c448793a8f92165a5e8aa5a4b54e14a7f09)
(k 0x1ce26a6c512fc73a3432c932fca7354c61217baeccf34cc34696413b0f32c9a14b48509c7c3dee6788fbdd2923f114b4f1455ce69))
(b 199
(b 71
(k 0xd587d0ccb0bf398f14461e659929d047d867180a1a2e6f90e5469e2bf87bdc1e2bfa5a8696872c3d453f4b123c6797e61a3264c063ee7)
(k 0x291c4a18da2e902c7c3c1c90246b9c2031f4bcba6788110fa18f689880cbd135fdcc19f1958e025ad4387a971f1c84be3e390d38fa1a90bdd1a59))
(k 0xe3013dd0313f7bc4c6581cc058f4e8397b91b0f))))))
(b 121
(b 108
(b 102
(k 0x726d9fae508d518fe47c05091094542ebf42d23c65809aafb)
(k 0x80b9c9f4551123c671fcf142478ace1ec75235099ba021cef13f52f3dd11235159388ab9d111fc97355097d9f43f91e4f92e33a2a849f6bf))
(b 104
(b 159
(k 0x7535423d4e4da12618fb1104b50ae94651d539972f097cb5158ea328f94e86a22e7)
(k 0x3e9b28991a5910f7b9f288839235ce39cd25387d29cd54448f1a4b33708d69a1a65a226a9361facb4451e394fd454d923d4f27))
(k 0x809dc8f10a1fc8d619b2080cbc3959cba8999e84afc19dca7e8a3619aa8d2c93e44c8d23cf23bd2f28c425de4edfb0119cd523c456027e94647b0c757da9c69)))
(b 114
(b 75
(k 0x17e4d0e42033347d0f13cd27b8fb472021b33d4845749a1227684996889aa2b30d5b348446570f485334bc9d95e33986498c239c0480a1ef746bac75)
(b 90
(k 0x43a247f17e4d9ce878c2749114050f679a4f7)
(b 89
(k 0x11925011854710132a6624a42eb1ac6910f49e3e309de82a8e4ad3323a88872049d29781e404f784d0dd659)
(k 0x3e964aca86268faeb3bc34a241f472249122ca1e5f8d21245922469404ef849fd132223497e9b))))
(b 116
(k 0xa6a3424405123a54e61a132f2bc5891e448f67f11147b3c1ec71579361019798c224c63be126721d4e3901be026a96479539628d08f1952d434b157a127b8ce6a93669)
(k 0xa73ac043b8ce448f63483d8e50929c21a6784bad62cb2344d956518e247871194ab3488f26c71234ab758f22c92f1e45923ccf4254ec3)))))),
⟨(b 111
(b 162
(b 185
(b 97
(k 0xcbd1d6f4b55357caf872da83f8e3875bed6a9c7c5994e91a228f97e67a274f)
(b 87
(k 0x6cc851333ced135bf8fe4398abf03aa8d7e6c8f629f217690a3f8cea7)
(k 0x75a04912144994e59cb427b2d8fa3289875cf52d3b54d21496adf21b59354b08596ad65d881568e24f54b53d515ad4a4894261081c3a42a79d625acf44cb3364eb1eefe75)))
(b 105
(b 179
(k 0x266aab4c29e7b191517da67230691ccc34b030bed4e91a664e840a9c7721d266aa972d)
(k 0x2472144d19524486aa9ea96a4a628ca9c6944433e627d9662670b76cb42433396aae89aaa2d33d5554f918bb53c6924c732cc592147124696bf))
(b 85
(b 201
(k 0x3faae394846901cd257e98c9c29eae8c992c39421f6ef38424efeb5cb4c31f)
(k 0x53a32121526af2d8f9f76b0d20b34865b5725a30a9293a62fb8fa9f5323e8594f4b51d47d5f555da14f85bad5747c98a4aaaa3f2d90a7b33))
(b 75
(k 0x2631353d2d52c1134b5f84d2748942d29759114850b4a65b3309dc3a9e0e74d5552d57cc9998a1a584b49b4d57c9d049bed4a61a9a531f)
(b 205
(b 67
(k 0x3eee32349c9d07752a264ea4ea5a3ca11424eaaebf8ea408bab3)
(k 0x29c25bf974752747da661ea969393a76a274d2cc479131fc3947d466797624e391d56673112538622e91e3a90206344884a52047f2747551942b7))
(k 0x4b64b3344c8fad612198d3cb33ec29c7d206bf3d9184b6167d2040e546899984b50b99a26918772257ea328e42e66a4a9e7da26a7bd9754b))))))
(b 167
(k 0x2cc33d7669842bfd332fd6691c34d944c429274d566a8a32116ad1c4ed2e27f28cb769825b7199a14612ddc2266bda8c7f47c71274bb14ea691e5dcfcaba66a79fe2ed6b9fa15b321)
(b 152
(b 154
k0
(b 180
(b 134
(k 0x7547a8cd324cb32a695a7e1ecdb2167aa7)
(k 0xb7053e5a45d447f4296ea72b45b53542acd2704f6a2a6b6d555050a9a96ee129a24e85534fe4585b95b353e51e2e53532429d16589355451e3fa165ad3))
(k 0x11e77d442a3353ee3ed3474d504e8c35f53511778a8a15a664a526aa468ecb4f9)))
(b 142
(k 0x2161a939aa6ca7a7f0858f92d47e1a309b2b34545fe4e25a69a4e618fbec25b3349d0a498fe13f42a9db23496e1c47f2dc55cfb4b6a699a56a5a163f21)
(b 132
(k 0x871fca72ec126711fcb75dc84fb04854e751854f429023b9723f87553c450ff1f1ed4256893afd1f1dc7f1ed3ab3)
(b 172
(b 134
(k 0xa5a3e99c544f6670d44d2b27a27b9114642d54ff53a8229abf14d55478855049d2dd7721)
(k 0x5545f1fd150859693a5ba2ac32c423f6b8ea4e22b1f4347b1fd3ab30ad9394e4e8e259a6a24b274d53d4ad2d4c4ff42a32bb))
(k 0x23e92fb23e50a327c91f2133c89a3e9fa6693a5a778a0aecf94652d90a744352d33d668983dcfcad215f627eff4d5274c51f03fd569a5bae68c829b6d1942b6642a7)))))))
(b 99
(b 207
(b 180
(k 0xb74498e59a944098eeb065cfd6634912072892b51f1a56ed336c4791296a0212d31ab5a66c94e55a7ec9)
(k 0x11f0cb58986899aa5396e196a559c54eb34c4f5865b9d659856c7da6898569a52729cd348d9301))
(b 151
(k 0x2cc47d3da6a4a24b1f4fd2334d670d3b431c8f354b37c851bb4c92ccc76ca5a256a74fc4b5665897244bb5a72113a91acea58a5b0c4d16642a74b78f8ea93912242b731cc530c4b53ab352e5701)
(k 0x2476b059c85da709ab2d44d493e41dad3455f22dece96a25110709f33f4cd2b405119093f89814aa79f90b2176b151f03eacda66492d2b5123a86d9a67f9446947f4f27)))
(b 119
(b 159
(k 0x59e0323385194c4854951353c2ee4a769c33f)
(k 0x85a0253c348c97e99c4c70a227ca326d9927597e80855a149d24a973e4b75d863a5aa5244c949d19044a8c7f80afd4f2125a044a154af95ed51475273864208991974cb3248530e02ed))
(b 91
(b 159
(k 0x1c65abb809c253a9e9fa944054e699c2ad0a76497e752e42fca732cc9529274fd4b4046953d5a891015fa5a495199fa9ea3a22758b914e65ab4392c63f6b)
(k 0x88a957658c84c332cb91124e99629aa5235766999e618b15cc0497))
(b 87
(b 113
(k 0xc3c04fb5ed4752c3b54e85a144956b909973f)
(k 0xa752d47013ecf932cd325c95a7a38a1a93ab21a65f9ec8d204bb1c4c71a4ab90a745d8bb4d4a705bcce2264b651d90a5a85a1a789964aca72ec8f1c4cb324c712b6c8fe9a8eebf33e02a5))
(k 0x42e433f47d5352cc90abaee423b8e2266959644b586ab9c60247df6a52662942c90a0e63d38acca72de029f8712ac4ae9a42a7ebb2de429d)))))),
(b 171
(b 162
(k 0xab1dd0919c7f1233ca8e9f2c442ebe8e956a3ae2409d284a2a8711a9ba164c926af1355ad473dd1a27c45205829184691566263774ad4328d3d4de12b5)
(b 153
(k 0x9ac552110b9485aa5b5f4a66a15f5ad9e464b62f0d3a519)
(k 0x4dcf4ab21c1ccee284e94da4641a429f2c4918eeaf0899de6aa19d28c95ef731d2d1438a857d157720513285368684d932af2849d2058f09)))
(b 167
(b 106
(k 0x2858f0946569544b1054d65414dc842cca996896ced334dd4546531849629089dc24b344e4701)
(k 0x4da42159b3cb5215260298a8a4fa2b092c50d3bc26e2a09dafbbe1a90a321530d1a51548542db037966ef96a3a26d214fa1213b8facc23e8151c25214d602b5))
(b 175
(k 0x22a91a6d190a8abd1b455628cbf4173454d85aa6e4217ca1afa91a7d4d4752d36cc78ac24f71464d93e2232d27d4d84a3a2beb6aaaef535153f4a92c4b36d8ef484b34256b0d)
(b 162
(b 111
(k 0x51a04a1274b324c359564996257a34a92125195e599528917784962579469d9268ca6e77)
(k 0x5184deef494b5562264634a2a2c6894ac712851548c24143572a4d214b55a6f315dca3bf44d3bc84c8d12af))
(k 0x58cf45a9632d12660966449529ba330d31d2126caf05f5150663813ab5afaa6a148cb9464c786854a6cb524523464c78ac24f7)))))⟩⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker2 : ((((ClosedState 279 (0x2000230000c000000000000000000000000000, 0x40000000000000000000000000800108429c8001080000000000000000000000000000) ∧
ClosedState 279 (0x20100300000000000000000000000000000000, 0x4000000000000000000000000040440446cc8044000000000000000000000000000000)) ∧
(ClosedState 279 (0x1000000020002300000000000000000000000000000000, 0x40000000000000000000000000800108429c8001084200000000000000000000000000) ∧
ClosedState 279 (0x820002300000000800000000000000000000000, 0x40000000000000000000000000000400429c8000000000000000000000000000000000))) ∧
((ClosedState 279 (0x80000020002300008000000000000000000000000000, 0x40000000000000000000000000000008429c8000080008800000000000000000000000) ∧
ClosedState 279 (0x100a0002300000000000000000000000000000000, 0x400000000000000000000000088008084a9c8000080000000000000000000000000000)) ∧
(ClosedState 279 (0x20500300008000000000000000000000000000, 0x400000000000000000000000080008044a8c8008880000000000000000000000000000) ∧
ClosedState 279 (0x10020002300000000000000000000000000000000, 0x40000000000000000000000000808888ca9c8000080000000000000000000000000000)))) ∧
(((ClosedState 279 (0x8000020002300080000000000000000000000000000, 0x400000000000000000000000008080884a9c8000000000000000000000000000000000) ∧
ClosedState 279 (0x20100304000000000000000000000000000000, 0x4000000000000000000000000000440446cc8040000000000000000000000000000000)) ∧
(ClosedState 279 (0x2024100300000000000000000000000000000000, 0x4000000000000000000000000000440442cc8000000000000000000000000000000000) ∧
ClosedState 279 (0x28500300000000000000000000000000000000, 0x40000000000000000000000000000804428c8008080000000000000000000000000000))) ∧
((ClosedState 279 (0x1000000020002300000200000000000000000000000000, 0x40000000000000000000000000800108429c8001084000000000000000000000000000) ∧
ClosedState 279 (0x20500300800000000000000000000000000000, 0x400000000000000000000000000008044a8c8008080000000000000000000000000000)) ∧
(ClosedState 279 (0x400020100300000000000000000000000000000000, 0x4000000000000000000000000000000442cc8008888080000000000000000000000000) ∧
(ClosedState 279 (0x10000020500300080000000000000000000000000000, 0x40000000000000000000000000000804428e8008000000800000000000000000000000) ∧
ClosedState 279 (0x20500308080000000000000000000000000000, 0x40000000000000000000000000000804428c8000000000000000000000000000000000)))))) :=
⟨⟨⟨⟨(b 195
(b 142
(b 163
(b 144
(k 0x4b64e57a9b0d43c25b096caaaa8a4f214d4f91461474d429164e95e4253f19)
(k 0x6cc665a7cc3d2714d53a3a579b2308284fa751850b96c34428b2cb54d28527545da57a120a730a14af1fc8f6c93f21))
(b 171
(k 0xf107f4e9365190e6a91eaf0ff5366a8eabe9492147c7320c811d612a1041c25420f32d4d9624f91e5194ed9)
(b 167
(k 0x14eed0a776a76849c6d946494a4296a128ea324f83fa64a728ce36ca051f25a8fa4a8d9e284a3225aed426420ff0951d19719c418f90cb5da7ba768f9c61b321849fe8c9e261)
(k 0x48dc7193b4535da9490b0d4ed213dc3f873042e3d427f2bc9d86a461b27f18523718364fe491864309136589fe15e9b28c830429fd32579aca70b9519b2428c2579f48fac61afb))))
(b 152
(b 163
(k 0x129354fb4941fd4a509464e9e285a6f0d3e413f4d6d842a9c7f324f7184bf8e9167cc8450aae128a68e71d22cf133cc94a5093a8a155cc229a394e859642d91fcf14253544e172d)
(b 167
(b 178
(k 0x1852d4a4f747c20cfe51a42b90a39694e58b6496a6e539b6589d61c4fa25a712064285)
(k 0x5342149f22e2a071519171596ca42148b9092d5199e61cd47f22a4b64e759b2f12da71a2694a5a3c4bf2c62b09))
(b 159
(k 0x1470d1869a969932322af7214968e6619b729041d04a36c9731d)
(b 179
(k 0xa19d70d3240c323c79d6a3946649f31d4a5351358aa3af723a539163ad774e88ec352d38cc257416bb6a84e620cb1a193b0d4d52d1626cb8cff09)
(k 0x1fda7094a4f138d2349d2d4851d123a685094d238e9a648de208530a941857242a644d1c49d28c286838e9e284a84ff0d)))))
(b 132
(k 0x4a50d3fd1f43d0b4947b896c0d0b50d464e8ce4fa463fc8747d2357a6b15026646b914d7fa3aa13dd86f9)
(b 157
(b 154
(k 0x1dd0d264bf46c8521727)
(k 0xa1a749b2fc99028a8e4e4854357a1a3fb8c486aa3ed0f52686afa6a5f93e0fe2428f90686850624fa82af71c251d21e47c7745686afa0618683484a71327f33d7243c7340d5ef9))
(b 167
(b 154
(k 0x163191ed0d49c852a2938308b715434858c9a6bf07386b6434cbf4b61a8793e479627f)
(b 166
(k 0xbf8ac645fa7296a42d92bd0f10357a32ac93ee302ed0d0a5c9023d9164f9c6a70992eca7909069c82655e42c854143d134955f719627f)
(k 0x264a7495034546b26c1fd0a81a75351033fb642be2a7594e25a53c0e52928fee3)))
(b 102
(k 0x1fdd66cc94e313545a3a9490af91b69a96267a064f818642db43ca13ae3709)
(k 0x87a7d4347ca1be4d9484e321e4b5438fa269199e81c2406175c3de20c2d33acb12850f84a261cceb484bf21439a531f7ca4f1b)))))))
(b 185
(b 163
(b 97
(b 47
(k 0x1dcd5404508e22b8ee3a8ca1c6716c9fc9b0d937a4e7895e42602779ec77a1a25ad91de229c9aa80853cb4d51dd0d26dda61d7738496bbe3e85)
(k 0x23e3c89285494774046106180afe4063e7685a7101ed0d428f3370383a1046115f9ca15338fa26450909de850ed42a866e898c23892d43ca1404853be9e75))
(b 77
(k 0x38cf93641df514b5274295e4f884b8d1123db2e1030bfd4214e90b85051ecf92fd0ad5070c86a2042e9e434f6c8ee0968e50b3793a6aed04fded02509d643e9e0eb40a7c6114fa4b66ff01)
(k 0xa1809fce11013f8de7ca5a243854352d53a14142a790a1e6a8968e453a04bf3b51f80814e3942b8d0f05d4b4ad1e54e0e75133cbf5295f01356fe61)))
(b 171
(b 97
(b 162
(k 0x3b9d51f091ce535b3942450b4310ee8f83b985091ccf6390bfa9ad6bbabe7089cd9e128f856d3e522736791a2251)
(k 0x48ceb287112fd0d29a91860e86b59ed77889c25fbe52915e88ad66d9c63cabe70c2475a4a30a929c9c27c95915993aa35527d198897ef1))
(b 162
(b 67
(k 0x117353c423ceb1128441a9a39a125f99e6a826a94a7284d5889fc1fd42408ba0fe8f22d4b23)
(k 0xc54a549c4a117f28a8679053ab6862a8509fca71ca520f27328c9a8114664902888eb146523894222ce33acbf4461275))
(k 0x109509fc8b28ca938d2907330e229a95251a52d52bcd93c44f9e230a4ea1830b8c9b2b55e8f95211f1126d09435b2e1)))
(b 191
k0
(b 179
(b 162
(b 65
(k 0x38c6c81102a9425231342685396d1120a1451c72288e252abe2690208285549fc8ea2229aeb475093fa722664661)
(b 78
(k 0x213434ed4748d5746c28639144fe6ac45291114a5094c88a50a74444fe9aa9e94a722236f4b64661)
(k 0x5298413646811c54328494a6a24830b549d6184ec74e14e54684827d2d1ce9aeb21b093bcff8d)))
(b 166
(k 0x184a1274d91595751d27e2a3f8a14d47f96bb438d21bbb8442ad67693a3f9d622adb3b6be70813adb1cd0cb09c2d957d353b6ef1b)
(k 0x4d4a71dee11fcd547446dc26aa2a3bd211de39a8535464af88be4354e6a1a46779b694a365745d6352d475c30d)))
(b 162
(k 0x28c29b21b3a22446fe7f274524d38e9aa46d7b0a5c163a7f1eccf34ce20ff1d34d035f48c3aaae26b1d4e9521768535460e2290934909d50214a4ec15210bb3f916579524ec44c34f)
(k 0x1053b51d464f929c49e0a7cb542a2f990c446aafe888bfcb425a7f76d7d45486131b))))))
(b 180
(b 163
(b 85
(b 167
(k 0x6ccdd835bc1fd37b5a6a9ca9f5749c20b579ba8ea7d6c709d6a08e11fe5a8495a1c29b2ed0d1c253cb4d5c7ccc575c2759fe579b68c901364ff96a137b)
(b 179
(k 0x177772ae5d9f64da5aa3dad4b2a6769c2612a622ad654d6b5ccef4b4729d101ac9c2f7)
(k 0x109274abae63b56149555cb89b3569e3907bd4d57465835cd5b3ff2f270fb709aa929da9682bf4e2bb84ff09b70a5aed1ecbf3a870a6cef2b4652ed2d0d992936768e4d54e935414e1355ef37)))
(b 97
(k 0x9bc24c93dd131840a67f1c87ba0284e5d3747c4250d4c49cc2ad1b230a52649ee84a328094a424a165e3e71)
(b 157
(k 0x9f116185721895e1cd4c2e5467126c0c238a2d72ad)
(k 0x1163f87357204790f5293243b5b2809427508b91a4e6a9c257901284af3869e25b4d174c92b4af8f984519923a8f293857a3cc207fa3a0479184ff426f61fd29185093882054e8b2bd5b0b))))
(b 179
(b 85
(b 142
(k 0x21a7d92496a36869f6a914fc79845550d7d9f280880c36129a9ef77)
(b 157
(k 0x29cf911d1938d3536ced0813f95a209097d93743)
(k 0x36d293e422e6aa695e16c9d94c044e9b2859768a9c657a9a779b605d5fbac50e9abb93b552be03112023ec5ba1a6a9685de36d34ea161622fc045b274e3504ff09)))
(b 82
(k 0x4ed01038cd4cf55547809c6769f2eb0a1c2db29397250817f8f38d349d809f20be3d184533ecd54cc441d651206024c9c2f707ba0cb18093a579b25b56318f4cd0e162e4a150c5d13a29a66ef09)
(b 97
(k 0x612025288a8b15e56882509ec99212808f74055342492435327d0eb50cde809761f8b63d9b2479428491671)
(b 67
(k 0x1156da3c9915e889b62da5a76884bed3580a2ca1)
(k 0x389ac8f3e8f6af20c811016a8eb3dce14089a249423da8c40857be50129dee858992043de8e7170a2c22ca2070ae5166b23ce21c9aa2e8a73dc5b54c3935502a9)))))
(b 171
(b 142
(k 0x7f86b8c918ae53aae96d551107d578f2409429f3e44f8b623c6126d5e849520c27d1e4812a5434307f5091e4d94e51aaed9)
(k 0x6cb8c445f26ca9ca12bc88ace222f9424e24255aa9a742bdc6d50af50e2a84845ae49d1fdf2939b6f7))
(b 203
(b 99
k0
(b 167
(b 67
(k 0x4a65b01093c754d769c2db04dbb4eba19ff350bda15db110e1809b25793b23)
(k 0x53c047f3644054e4b622405d6a0a14253474d51196a8228f1d444db5050a7f89d1fcff504db54842bb450d0a54c05d671))
(k 0x1da40c8c28e0210130a8f1b8e91b7089bae6851439d9c45d0d940636a19862275bec9d)))
(b 99
(k 0x853fc808849d54d36ecebb9327cc6d231da88a02849fe07f566cf013b4f9446376f)
(k 0x2a4610c254a8e8dc04111309ef431d51b9daaa7fa8e9ba141fdda7b9fe25b1d265238086128c538e2a92b5b24cc5063a849b67bd0d3751d0b0b))))))
(b 171
(b 105
(b 97
(k 0x196023788e279e27b02fd0e65108ee08f82c8cd347cc2451e40b6bf4393e1ac3f4645b1c49f4595e06182863013c4f651)
(k 0xa922c6506ca9d522d9aa81045c05c215c831ec9f539b25f9aa790e13c94a29c812e4a5459aa61))
(b 75
(b 132
(k 0x2749b3093ec310eaf28c276f6f71c257aa41531f3de021431f7c97e4fa0a7f)
(b 82
(k 0x30b850946c20d42275923da3e8497e4f852a0d1138d530110da1bdc2028341552849b28f97e889ef0b)
(k 0x8f27c8b26ca3030aa5064593657946136e328d0d29b8438d5e3a8f24591e1347d23c7b808a19845347cee9d)))
(b 65
(k 0x7d809aaa34249b1848f10d33d4e6a936792944253e1889e28d024790129c83309aa7f14e6a8a24385330853c2cd518502a9)
(b 205
(b 97
(k 0x3d8c25f8e51f20a709ee195678094471aa24d97686a5a6aa3e8491f59e024454f59d2d47cee21)
(b 77
(k 0x1aa4f40c813dc513247fa863d97e6c98422caf8897e404f7519aa0cb01354f229caf26cc22113ea6a52849aa2029f28dee49)
(k 0x1fd02548d4c901ac04d530a943dca229c3928c4d2a50265030cb45e5d8ee0213cc04e35383fe5b574344d50dc22a47f28c9f50daa1fcab14c77435ee7d)))
(b 83
k0
(b 215
(b 55
(k 0xee86bdc512847f0a5309ee27ca33a87728d752fd1b2ed0d4ec044d830a850651b847ca028695e8e95282a52d5)
(k 0xd528ca722c7f3dca90219d65a27daa869363f9e4868285062dcb50d80936106751f50d295c230c8326daa61))
(k 0x7b328ee9d1d41f5ee0e47d1953a3c9924d94a84885132847b93a99ad63a83abe4a9a1a277f1446aa2337)))))))
(b 163
(b 167
(k 0x99cb5152670d09f809b37b26cd5202266ef969365d9aa869c422cbf8093aad15b77a023b4eb435413566685)
(b 157
(k 0x32e851f4391c51351c385c680c7d371735ed0aa9a2256a3f27)
(b 97
(k 0x1f5b54cd134dc07d278e4751851fa681cccd374b51f84d4c5ee4699ab54f26652aa6a3a263a9c438d7393a02a3a9e778451c476a223947cbf3566685)
(k 0x89c050d1394b5c649d1f80a2a6adfc86a028a8e13564e779d4465113bdc211e1fc8596b8c772b5da928ea8a82848596b8daa444a9a471f1d60357))))
(b 179
(b 162
(b 132
(k 0xe27f4c9525093e51bac309da568ba4ca5323)
(k 0x29c4b551768e28b151769fcc309930dda3e93e2e8e242a124e5513fafc3f87f1dcad2150946dda4e5234eb3c9c9395352996a36a309da7aaa7fa1311))
(k 0x25ae342d1d45511354185454e5273bd2d7f820dc32d4551d859c689bb4516229ca5a6aad2719def9222718fe5da5a514532ac7f284a0b4e3709))
(b 167
(b 203
(k 0x1111111c426e2251cb4ad76c54e13542fd5f309fe549766a891c1529758ed2141f6526a952714e4416a29c876ab5066a9865b01)
(k 0x86c750948d01030c75da6ca1242cb51105d8090a7090d6c9aa77856c8d15096a038f679aa51c6cef7692d4551335496a8ea1a2a92a2701096d147f55dda6a9c2152ed80c6ce35f))
(k 0x21b1d2ce71853cc3052649d80c8d09444ff2028693a7bc9c21501354167769fe02789ee29aca71af83fbb4f9051bb4ff01435431b)))))))),
(b 178
(b 144
k0
(b 110
(b 160
(b 156
(k 0xff264a14fc7ba8e8ba5a4b5fee72d422ee746d7a6496ef30c999902799424c99a305253dd7a52d354b55150d75354f75484e9acc13556b1f)
(b 186
(k 0x10621b24b10e7398b61d99936c5747982458865185e992e73050646d634d1796d91ea89066b95e7f0f342e1a47c448fa16d5)
(b 168
(b 136
(k 0x222a139d4509d39ce6bb11d250bd2a4fe2bac4c104ca4ee79d9e6285273ce228b8f345ca940d5542dba2349921c9d2863e6b)
(k 0xdf679ac7f192286df47cff35942609626ae45451ce6f9e68b993550898896a508ae3f9aaaf))
(k 0x1bb7517c873049d23c36d7a7f035b6dce8d8fe7f9ae60aecb70e76d9be1b6e72f56257d141f5be6b96a8f82a4fa37942b72650b40cb55799ad5))))
(b 172
(b 132
(k 0x575425490f0fa44b9c7142c3e91a8f93242ad5eeaf1524dd0f2054f42d4349d1f5aa0a4cb5ccd)
(b 168
(k 0x858aabcd6a91af4cf2952d0be7995623a5ac916a5e8ce6ba4e5192e5c94291a6c4ea060e6f35a85dbcca126c9d47e1691b6c2ad6a2aaf7325123fa4650844aad234d93aaf)
(b 96
(k 0x15e891928197a7f99b5b49c73c8c9093a83a064495e829fe6b858e6ef346c7995f0f7ba3eb51927b9ae81942242f739ca17fa3f0b)
(b 114
(k 0x1fecf073879ae0b69d14d9eb50514d687a429d2d4d779a4e8197207fce69a85b9c8196b2142842dcf1949c73ae552db)
(k 0x7994d0b35c2756a5b847de6e74b5926b881a144fbcd2747cab6dce42d59ea19036d99216a64c0e4e41d0b39ca122449ec65a829ad4ab49d1285c0c9957833eaab52dc2ad6edb4b4d719a5ab25e721)))))
(b 156
(k 0x224e75eae51945d0f2d423ea9225ce43d6a8b8daaf05ebcd6a4fcbd5b816b5f87af4a944d234ec856e9824fd1f3fd47325172145e9be4cc8c7973b6ccd)
(b 168
(b 136
(k 0x5365a8fa46e741cc1044a74a12c60611abd5ab743cd3a7397a44982509ba2ed3b0992f5e650b750713b79a067d4f9678f9ff0b)
(k 0x192e71f51f275072bcdd092c6606466169695ecf304d50a35a93a799328fb5c1aaaf818b69a8fe51a16216b51f6760f35ead4c910f6aabd322d5baf7))
(k 0x48dee6dc840a95454573b6d7635daa588535b6e72d52390ced030b790b3442d3a8b99f070479e697a747f14d47b9cc16d9ab2d)))))
(b 94
(b 172
(k 0x4847124473aa46aa42990917395e90adc2a61e91ba4cd054c0dbe488be79824526578c8f34855e08947aa4f333536cf13626e1e8da42749e67e922bd)
(k 0x1aa5e8faf7334dd0dd919e67b95ea6b3c2a63eb2a2e629aef53fd071ce3ea3e669fe8389d99ae741e3247ccd264a97abf447d07879fa7f99ae9))
(b 86
(b 148
(k 0x96c3d073344bcab43d9a7ea0a3348fa5e87aa4db3ce0eb709d2a60e82b74226b51455496aaac7e1ef7)
(b 160
(k 0x2a6474543448dce93a2f653dc7d09d6daeaa2a3228a6937c5946fa2c650d48dce22ee77acecba8a1c65757aa7e93a1692a1b1f0a8a8b0b54a07070c13f86d2f4432a47f679af2d)
(b 136
(k 0x39d2782a2e85cec4bdeb1f40c4153a8188512182bcd034657a2470d42cdf3d552dd0afc355297a2e81c1d49)
(k 0x6ec34b723e5e9e64993225f1f4150d484dd57bdd2d14b86b5d072426e99a3dc79b75251f45aa1e993361a96a0ecf))))
(b 182
(b 70
(k 0x11f7aaca9914573c44dd0a97aa2266adc47d5e88a06bd2228fb5c87a0e81a227e891274bd2d68685845dcef53f63edb)
(b 62
(k 0x17a9b2324991f7a99ab70a96f906aa89621a87c45073350b4db3c3f63e81acaa497a6e847b9cd541d0d0f7478fe489ce6297b0f88abc3e9ba0fa97a7629a3ea92f4fea4a223583ebd50544536db)
(k 0x1ea935e9fc152b5479265e99ab708f88a1a528fecf0a962a068f91a5ba165a97adb11224688bdc5b33cd721b03498c66a952222b535d1f39ccf09b889ab0347907434e7264bd2c43f5ce8bbd4feaf)))
(b 190
(b 62
(b 103
(k 0x2ab213d47ea164e9ee8337cd5122748d26f9fc14e226e9033dd1f42cfaa2887c652f61545484deaf216216ff4c6226f9ea749829b22281a0a969ee73a1a6a9ea9f)
(b 115
(k 0x96b9c8da6d514e4b52bc4be226ea5b0f2227ba065b9ba85888bcdb657c847e9baf5)
(b 97
(k 0x79c448943d0b40cf735ce945caf09b6d9ea87a22c510f6e89f88a3e969eab5)
(k 0x913a4f727c9340cfd1cc7f0cd4f888ad4e74db3c2349140d6a6699e608feb712281849b5d0335448622f73756a1f5113dd8aaf))))
(b 70
(b 98
(k 0x6e8d6bd39c892451f334c12150b40ca935c36e7290936609ae54c44d505ea36227a9ce608733d5524499ab7)
(k 0x13257d2c43daaa94bcc1057bde872107f7aa22444d5264cd909835526c6d9fa57a225b8e73d1ea7b95257aea6b9fa3a4fd3d4fe1eeaf13a5596a9b3f6220a92d51aaf1fd6e6f))
(b 98
(k 0x5e96cdb214cf24c485b68cadd0d3d4d5)
(b 74
(k 0x44a6d56bd2149535ccf1fc990e74d9ee859fa5baa43de6690a1ea2936868ab344c52d53148622af)
(k 0x8567a6c235ee4d9451a475204955e94a10f7aa350d1a5454e4a520552679cc55819aac735794a4452d434d53dcf5aa936152f5354a52667a7f12133ce935cf5354fdb683ddeaaf2de7a93)))))
(b 198
(b 62
(b 136
(k 0x2a52f3047d09d6296b0747c1125aa75e6629527fa467ec4454a0e7997a87a1add)
(b 106
(k 0x20ee942cf339c232e79da5afd26e3ea3e6ebdc1528d7396a9398aa1a3e79a420a97bc3ce733cf32f6ab11)
(k 0x8cb9d0f085bdcf3889fad737c246325a9ae87adc1ccb53dd7a4296e122f32d53a2dcf7464df4b523414fd54ba420a912a632aaa468787ba4d555a90b3dc91a326fc4536cf)))
(b 136
(k 0x6ec34fd41cc14e49f2dcff47c13f21799fe919fb11)
(k 0x2a4e73343cd192a622079a4245aa91a37c445b244ff594dd47d5ef71ee1e755464ff88a3ed715287a0a7b9fa7fa462bd0f41d6e47d55344ff2ae22e9)))
(k 0x6ebdd1f335071176ea0e8198273a5edb19a609e6829ba7bba42a50d8797a979e673a36839820a1abcb949def0f4bc156b52a55e5c9be4fc0c0afb1bde6e6d9aea3a5ea6bce4311))))))))
(b 160
(b 136
(b 179
(k 0x245172750309d33d0a48a768b9eeb510da1af450e1a7aa162170d93a6aa9)
(b 197
(k 0x1274b6328b833e2f232f52f244c11fca93d5334ca36e71f4b544507)
(k 0x52b9d0b40ca711773a16b49eaa92d4bd041e06a75a92d45d3b22469147409528ba9c9f94591a9699a65ce8d0a95160e96962869ea5e8992a50341d2f2f6161ef2740d5946d174bdcf31)))
(b 106
(b 115
(k 0x46bbc6054523926b49234b5de612223d8ee4890e532c445dce1d477225f65487acccfe99)
(b 103
(k 0x11e61083a3d695bc0c88b9c10eb77d84794dce3fa0f431455bcc416f076f9ea44a5a539ec1eefb919aa96a0f1f)
(k 0x10a7bb149d40c4293a8b8b623ef7308920617dadc9d81ad449a2e4e88bc8d3f4bd1f1f47f7ba6439d1e8f8fa8198a28ab7265493bd1f16e7b9f4f52c52d29df691)))
(b 156
(k 0xfb19a8da268ca2e83adc9939cf707f2396260a5e11f43c2e6a26632bd)
(b 141
(k 0x21c2a50ee742d1733445d524e8fa66a06122d145d0353da48b917245ce66887274a754a5f2d18a14ec52d5034893a85a0e4bd192447f12753a0e8754883aa497254914159ab7)
(b 176
(k 0x2a424d7a11b0323c8724d6e4ead49719a16f49335f69697a4ca2e39c2de22b2a5afba18a2b3da291)
(k 0x24e6bcb4be9ae67952122fb24d3543823f695bbed1b2f4b33bd07a087dd0cbd2466b9528597a4eb3e5ab5))))))
(b 136
(b 172
(b 180
(k 0x55c7d072750d2f54d14daa8f68fa2e14d2dd6a3fd564e6fc0c2dc9d2f56d81bbc4ca3e9a9bf0b)
(b 168
(k 0x4c9eeaf49cb541c2d59f030a5abe630b)
(k 0x2a4e741450d0398a0a9195685c3c4bd0f9895685c1c4be062970b5e92eef0a9264c554c91b9d377b97a97a3e9392f779be16b174be0f451de93a0e8b9074c6172d)))
(b 164
(k 0xa92f517314b51f50702bd36b581a5ea715297854b753b819ee0a95ab762e83a5a8d09fa77035397a8b8e745dba45e0e96d544b4dd879ce2d49929ca98ba0f43)
(b 156
(k 0x39c2f63f132cd4346cc53dc054a36279d57a862a5ee5cc3c44cf7579530b41c15e99879be62a3e8382658a8fabe16a1cbc1df1343d2130889b9d327b98317)
(k 0xa19dee742cc52f52d41d1f13b33d3a85b069e840b3c9d2f5ba07b5785954b2142952b542d4f03))))
(b 124
(b 172
(b 96
(b 188
(k 0xff0f3dd075152d2ba7b2f683a067baa693a6a5ea2e57)
(k 0x224aeb907b2b8ce30aa49d2f4215265389140cf713cae1ee571ecceb50216f745264bd435177da6673a5b23040a5e857da064897ad1085689be83a6a8ba5b0b))
(b 106
(k 0xa70540c3dd32308d238912fb4c5074350b0991ed034791a85a62a9048cfb817da068787dd14a7868ce0eb0324d0729e42b5)
(k 0x4bc3c0dfca9adf74507bad51f210977da0e3d8ce16c9724c7f1ee42bad043ba8b190fbc0a4283a6285cb50d)))
(k 0x2bd0f276b542cdd35c0fa9b9194a1bb6f8785964287a9ccd3753b11e33034b42a6765a85ad652329c7f11e918b99a6b8b53344ea468795edd34419d6a9193faa95a245a2a781a5b05))
(b 133
(b 172
(b 106
(k 0x85c85274340c75b506430313a7ba164890b549ab0f0549fc753561e9ba3296862cb50f1d4a5234911ed1f44c449224692634a0652decc22d47105748a077b314fa15a42ad54efb)
(k 0x232a51fd2d07f5497a52a468ca6c20721aaa468793a43e325045f4656e49a5ab5))
(k 0x314a71f67ba0a3ed4981a168b97aaf47cb7))
(b 157
(b 106
(b 172
(b 180
(k 0x1032068fcdd4b42cb6a0662952a3a4e85c3d4d)
(k 0x24745434287191f6ba244d12f4266463892317132488e28cdee8afb15ba585c532fb2d4bd52ca954e8a1332342cd12d53d11e5a9a24cbeeba16b6f516eb0f))
(k 0x4dd194d5654843ecfa90a32a743cdd47c5a846a454348cd14c53287a6a132bd4bc892a5ba2262fa5f414d63ef5))
(k 0x994342f8c71fc934da43110ee29d19504ab274935a90e152dd245eab7))
(b 112
(k 0x1276fa76a90915ea82cd0acd54ce4384851aa93ecc52455ea7016a6711d06422faba4e8a9576325e877b32536042d50f3ed1a55b547f1521ed4118d6a5e98a449599bc855f11)
(k 0x2be6e4bc451921ccd2451f))))))))⟩,
⟨(b 95
(b 147
(b 116
(b 106
(k 0x10b0a789a1a919ea85a6ae54bd2d3ec4be46489ef0141414e6794a6a3be227d8fb2253791be42028d91844a35ee7aa6e82a163880e6233b4a5f715)
(k 0x4a49494e52a468cbe54d27c5385ca9c9724d357ba3697a46779ea86a16e513e4a47f5349d4d49112991b3d4e69c0442d466d9f6978539fca388a6ad9))
(b 181
k0
(b 104
k0
(b 113
(b 146
(k 0x9a8fe48a231321a89c0531364f51b30b4bc24e8d4bcfa9b889a6d1b4dcd2f7)
(k 0x1f29b25cd923c4bbd48aa0a6cb6c4166e7a9053ecf54bc9147894b86167b855e0a93a2a88a3e85b85aaaf0fb709223f92e6d8bbca616d3))
(k 0x3dd01)))))
(b 179
(b 111
(b 82
(b 166
(k 0x53a9a1613fb6c2d01b59847ba026ca369127459e36a1a7e2165d50cb9286d6a0aa67bbac709ee7d93629d0136636286389854185e3c55dd20a69d5d6866c9ee55d3680839174d90f4a52763777)
(b 157
(k 0x26ef927c1c4414eb9541202e1)
(k 0x2364eced0b5043548b28ccf80a1a6d9da6ca827dbac395de6c9f69d842b954126cabb24d57ca9a274eb52c536ab1b15ed53ed5780c444ea26a3a5a7d86aabcd355cfb46ca3aaea9a9b2d80a82e9)))
(b 97
(b 166
(k 0x1bc418f6488dea72fc488fa38abc8b27e349229f)
(k 0x72c2c5395ee127d1534ce903a6229a91dcaa18a0c551970bdc18d5e67916969c2f92220e2ebb2a5272a5a232af23cd29c9296984fb94eb46cabcb5d301))
(b 67
(b 106
(k 0x1148e1ea168b2448f1094891e5d1ec388f74250134d166c8f6651f27da12859ee22a22a6c4d98dc285)
(k 0x4d8de41b84bf22cab1093190264811cb6a1c24ed3dd0b33c849caa5c4450e16869f6db42a9c385168f))
(b 102
(k 0x1f41013286d02129922ea8c1374346eee26c5b3b4f77590d4068e7da14212418e686329ee40854df6393e837c24ed404fb46c5f3dd0a91)
(b 92
(k 0x17c6f40446cce4590a858ded33dc75894c04f72020db8511389b27c90a0fb3e8e343194f748abc8f)
(k 0x8aa7c391014581ca8cfa33abcf905b4f91e084ac5c2d923d226790112210b091a5473a686123093ee36e13ad5742c0e28b2392210a32a454770bdd5e6b))))))
(b 151
(b 113
(k 0x212a70fe8f0538fed9405da57a130b)
(b 116
(k 0xd93e4d5093a9d35366222a3594d61684b94ed0af28dca94a9a6791629d1e4248b1fc714e9ab01)
(k 0xa7061849ca4e93e699b29793f426167b9f61256ac050d3dcfb2ad3f1334346b444822c701434e247a4e9fa7425ea7b79369fc2d5ec9)))
(k 0x1f5c38f212c95ccd92c4cf042f1eaf4bcd31ee979f497a76a508ab855e84a457210953c04f9364d55f897b64bf404d523c126ae77a765ae5e8486d85abd92fb394a1)))
(b 187
(b 119
(b 162
(k 0x3e9225fa7d092c40c2a5424fe07f44b95923e844b247f1f53a49d2240a9c13b23449222f8d6588fa24942388294fe89244712c47d728a7674e51238d9f688d55294951eaf)
(b 166
(k 0x21735729fc26dca389424e8faaf25cb138417e8927c9db6a865590248a6a0b7dadab449439fc8c9193efb4b5d2a7)
(k 0x48bdc26d5e7ab94973a4ed444fb02475582a3d5e6a94a768af4fe1696a32409cae1)))
(b 159
(b 113
(k 0xe107d8a876918da488e2af28c9724c7f29c246e14d92e1f4eb2954e8109bc550157b54246af2fceb34ca238835b85228f)
(k 0x40470a16808f76a8e21ec71404d9478525254752d465d2a734d56c950c4255e2e294abc7f364a334c8b33e02bf))
(b 167
(b 113
(k 0x9ba464115e1d91e728fe40a461ca89204ed4047d0af1e9a641b1bac71)
(k 0x404286eb6c826ca7209136f4cd6d23cd53bd27579dac90b9ac6af84aa26a91e9f89aabd017292e6984e9c50954411e7157a248526db2bf))
(k 0x1d2ab539722493f324e92c53a6c90309112939aa959622bc7f5c9b26981fd4e9d3650913184b95233557f01))))
(b 195
(b 167
(b 151
(b 134
(k 0xe50c24e9464294d3fad49716b30a52a6ae4b11dac916d3f97e565b126d635792e5596309)
(k 0x7f434e33b5294742157b4d57e6293e58ac6b6972e54642153e3f850dc7595346d0fea4ac24fada72dad1957a6b09))
(b 111
(k 0x1ee5b69d5e3390a214579b2d3c24fe518c436d4e9a9a6579ea728465b6a70a09fd365fb64d30a0b64feaca62af8498457a526ca3b47)
(k 0x15e5cb840c2af629625cc24d3365470a7849f68e9da7b956a39b2c9)))
(b 159
(k 0x5ae1325749b2a716a6ca9a94a8686bb43d50957bdc648849ec9f50d5e939b269881244d523c7d3dca55c86cc74af13b6c9eea1c54122af3594e308fe4fc256ae1)
(k 0x5b4f98dac27ba86679b6969da9285b5cb1b6985add2a70a52d4d329cb14e9025597272c6c2d73350d3557bde12eb)))
(b 219
(b 167
(k 0xd9314c9394d342470946459b21b31d38592384d94287f40612b5)
(b 159
(b 91
(k 0x404e10855a9dea69ab1124670963091b46ca02385013b64684a4e1098090ab53868689984307093ad474766e6ca020b584c04ed35676899d42bce988a5a69a125353b4255b1a653a1252c8e031b)
(k 0x51ca1a021890a6ca1250ca74051b30ad4a9))
(k 0x10d40523394356024ea2272813d3a74943014442fe024da0a50972612264638a1214ef92bcf534d093a45396267972104653a49d2156b0103f90ab52be021fe123692e88a8636eb44c81)))
(k 0x15f014d497475153941d60291842d9e36eb))))))
(b 111
(b 142
(b 163
(b 85
(k 0xbe579d4811aa7d9bc0df279ba328095c7f02e8ea379554ea4895c065b3103ac752d9b972ed0fe3795e888af1bd4f969f6d90f7b9a9a96a02aaa3225ad940519b5a56a595f1f)
(k 0xe28942ced12d465c653b6495c7c3b54e8093eb70714594e7688ca7ced718b94663ef7))
(b 179
(k 0xa19df3b42d352dce926a4b4d546dd28c8de5b90a2751b9dc040ca9f2890a126a92454743ce213587a2d0135451ce3191fd02f7)
(b 171
(k 0x2871129d7374becb70e94094e0ae7524c8f1fc8113f464a69f71bdd05)
(k 0x42a84f70c59b8a1cb537408a225b114052750d41a7a4629cf7435434b67efb14eb78ba8e8a7c448b464e228ace7b8205ee790c5474654138d2d9fa470b))))
(b 134
(b 162
(k 0x59e36488ca40bad2711d96a4675bec94a367dc7c4ad4e3faea0eb4f20519448897d829e9b912aea7ca65b03)
(b 167
(k 0x14164bad234a49fc751153429d92388539d67e8fcb445652b89528c896a3242a7f0343d23a6a3ae314f88a1e8fa7e47d3f2143a9c51d1fdd6e5)
(b 163
(k 0x6493a42abd4129c7f29a5888e994fb539c64f91e09e8f1fc4714c8338d1210aa71bd3627e752748927c2747537b265aed)
(k 0x27e74adf1b4454f053b96228dc3d270a7889da9496f1f09fc954e88a3e488e226f114fceb46d2347ddafb))))
(b 126
(b 162
(k 0x7114f48a76c7a46fb55d2728459ca2428ba1c8e21c69e9490285bac2e67b538b74a5d68584fd35299681769e894b4fb5fc0c2755732a367d84e99451d0b1b748fb5451b7b87d9c50d46cb7276531f)
(b 148
(k 0x46c1c6755d4eb0e24f9023fcfd1b8789f1c47f46c858fbdd2d2244b54e8a89fc951f4f5eefb)
(k 0x8dc34fb3dd194550f47d0b2328ea4a287515bc4dd0a38a3b0304fabd438ea6a40cfd1f7bb8c85a528fa4a87823e9f38a4d75143194e33f46c89215eee5)))
(b 146
(b 102
(k 0x3fd274348110288a1b1f13686c3d3f0eb40a7ea689f8f6530b0a1ace4dc3c6a8f90a1d2811467e3f912f7)
(b 174
(k 0x2a30f4fd1f40447ce2d5)
(k 0x2230f4fd1f46d0d07f8fc0423e363f9124d9aa27c8fa7e38a3e1629e8f47c7f80cd447dfe939d280a7647c654fd0b46c9b225ee0ea499128f1011c50d8fa16879fd4f355d725)))
(b 162
(b 102
(k 0x96c2c226568694293a168d902eb10a325531d54f3fd43215228cbec3ecfa2367da2d0250c7c91862c8c8514f5f8f75144844a165d54d4b869028f891a24857d81d5925d1723a9027da165b03)
(k 0xfb14f92bad0b11c6f28415d16378f7030714d5271f03899dd605f33bad253ed152fe9e17471194d53ed2d4952b81828994912a4136a6811aa92aaa8a9c63e9f))
(k 0x1130350cff4143fe0682c2cfb4951f103389725587dcfd1f7490ad5))))))
(b 119
(b 142
(k 0x1028795471444a136cfb4fd03071a24aa878e221542af05ca2ca238a942a62242a064b9ee0e2af7190f2a4f7539da91)
(b 146
(b 102
(k 0x2028931cbd0b25e812a47b8ff59d534ae5e77a6e75a1aa7a7e9111159d5397a7e77a84245fe509522849120479748911224d8ca5d46def0f)
(k 0x9b87bdd010cb1fe1e449aa1c49b20cd58594f4be029fcd4222f7479c64fa1a809d22bc9426cbf4cd3b42d277ba22509de7fa7f1512f7f8a1b55d64497e97))
(b 162
(k 0x3262a6f2945f892529123c9523ace211ebf489029f10a8a8ca4885fa3ce20ea535096233abc246bf4ac798193a7f9d65483550863194893ec449233fdf68c9d65d48902a7)
(k 0x10b2aa0a891c4e9112748ea50a9c2854e42847a06a12966a93850cf748c3c14f1d48bfca574a0acb))))
(b 103
(b 122
(k 0x25a85a94ff47ce53241f57280b9ca1125354a77493685a2a86a0a709430f)
(k 0x216eb404d90a775a323eca57094287853a16db23e739f4a16cadccf1d61030b4bce76c942488e214edb4dc913edc287887a050d284ff1c43f94e80b9cd93843fce23e94e73c2dcab9))
(b 99
(k 0xe14144364f011e50f101364a722592589c25c8f207d44b64e117c8fb4d6f030a7808f6449265590213f72a9c975ca0a03fc051d415a69fa04ab3545f23d6eeb)
(b 147
(b 113
(k 0x9bbdc6dc2d013ec26dc2479b2808d97d99691)
(k 0xd3101248b2388939f5129ba16bf214b11a60d380ca44f2dc97364e55f90258a949b893c05154dcd348a16578e2059cbabf5393f0132c07b9bc55c60a69f29cbf80abd12c9))
(b 151
(k 0xd9085c04e210b01296064b8ba9fafccf216809aa6994f2fce2405312fc8f35606c91016c9564e94e16ed9087db5ca76a0680a9d7267a0411f013dc9729d7e91)
(k 0x15e5391e69c04e9364e11968a91e215c25fa5a4b9b2b9)))))))),
(b 132
(b 146
(b 116
(k 0x1353c478c347729d1f3dcf53e42bc633c5ee18e5e38a2e4dc5419cf17ba8a3fa1a26aaf8a8ee7a94e7cc4c29c47339624d9e22d8b299d134553508f3394f2157811c5b90a9c8f3bc9f1dcb93c4ff11)
(b 113
(k 0x23c7f97d2cf74ccf94c50d26689a1a93a4224e7729c909ef3723e228d45d0b)
(b 119
(k 0x978c7112c47126cab12155a2a9f)
(b 106
(k 0x5b539fc63939eb1151423692318e289c341f46e7a93e35a1715222063aac454ea28e24ba2a27e1721)
(k 0x711354ba2278c4c07d3fc7e427aa3286a1697a2a26b213d5154f92123d13293154b50d3d51aab)))))
(b 154
(b 116
(k 0xacc9c7f4352b4cd2d26d0b093d2d0e9b98613f4b4d8e23de5e8592f1503edec3dc89239a4f923cc91fe821acb11f48f1fd354ce9610f0b30c9727c8f1fe5b13)
(k 0xd246b0cb942d2f93a261a48d2e61a44d374bc9f8aabc21c9723e268593e2ab1327d311c48d4141feaa9e8e246c355ec9))
(b 158
(k 0x3ad2ec713375b0c9131430cde478121b69fe2296a3d561f64dc44fd3a5194b54ec904cd66c325cbe2431144d1e7d90d44d212e50500cd1f2139cefa88b695a0a7ac44febf)
(b 174
(k 0x1373f42fd3e7e8de50897a85eac33a457eca9aa6696ab22b29b0c945d367d97e46c447d4cdea9489ec44b919ca318d2112f7ba9a9eab2af92f7a91ac94cdd2af)
(k 0x4bc2aa6f97af311434142698ba5f1325e11ebf4bc913262275a1b050bf59922648d2fd)))))
(b 147
(b 146
(b 116
(b 173
(k 0x2bcd64494e3f9042c62ea583baf9a4d31e23c93a9a8fe4ecf74a4923d65e7d1eebba7697a7eaf88abdd114a545c39a691)
(b 172
(k 0xa591b2747d2b33d173bcb124ea5a7695a2e2a2673e48b4566f2114e3b91e4d8369689b1dd220ef2929cfb2f)
(k 0x26e90a5b173f5314fd3b4ad2747cf73c52f136979467892e53c554b12993a6e9da2f0d)))
(b 115
(b 96
(k 0x2770b2168aca4f752d2f10d61a6a90946949b69ca2b171179a9861fc1b186ae4de565889ba262b11)
(k 0x2ae690af4447baa92212290c45b2634c49f09aa7c8f88a160d2899092144d4b869fc3ba2e99a56899220d70d0d63b95e47963113de6e8d))
(k 0x139889dc870ad7aa525384da5ef529e227e834a6ca7164713be1ac334c3f8cf1fe227e8a5c46628689b9254b57c25d62911851746a16b9)))
(b 154
(b 116
(k 0x1ae32b352d2f4a41fd2d63c454534c27ec78ca62a283fd7d115357352c9196c4c44cd6a59366c92e5887f1ac734ad2d599870d1134ea5e4d92f1f4911a4d34dcd715)
(k 0x2f49127cb331c88a329f90b30d1986859c462a2c31342c7f4bc9b09b23d868aa171124e5aaf067ac61689859b3c972bcbd3661adb22a9391d60d2d5d6161cd3130d4d24626a5a5ed3))
(b 158
(b 116
(k 0x3ed864ba6b2d4442772188a2659a2e8f33c26eb38883bace2e899fc8aa42639ea47a6a828f5484ef434c78883d59f374555f23e2eaf)
(b 106
(k 0x4848aa425c9864991e53ca4cf34cf5115afa7e8ca0a9999e90c7431cf54550d1acfb348fe9aa422b261a6cb32354d4566e67c5c3488f2351f3666e8ca96619df11)
(k 0x17a5ca3a5551136586f52cc5e986539567e966d3)))
(b 134
(k 0x6b4b5212c4b308ac4535579863fafc285865697a588c345d1d59b6c618829ba5e1fc2bc7f9b8d248af423e2ea6afc97a5ac388bd4d3)
(b 126
(k 0x186b2c7461a5e18659b6e3a5f9468ac151912d93a2e8e91d455171ad4d7d8e229a4159890acd4b4ad1f45cfefd)
(k 0x47e6ea1c348f2bc9b26e5ea3a9a967152440d28f2cc7f9693d2cca186a262234b1a51d7ea2a2f25597f110b0aaf1334c5c45d37153f434a8a4f87d9a51e50c75eac3))))))
(b 157
(b 174
(b 121
(b 102
(k 0x9f9b51ae544c912cd3530ce928c9b)
(k 0x14cc7435111048895659946771f29b12711d094fd2f3e95a908e22ccad47a744448d4f9e24792e4d8e21414c626f1485175ad2f578444fb274e4d93f51f3e521415666b))
(b 146
(k 0x48ac48929cc54454b1a497a9625e9152d2144c488829b3594b4cd12bd097d85113b9394448b4d48f3c43c4c688abcd61472f424e94454ebf)
(k 0x8993a23ab244bc41946b3eacd2126c1948923c61789fb4b09147d05579864f8abd350b4d42ccd7334c5390895fcbde31927e8f84457e6b31db261889d5d3f4c46b4e5350d6abcbc5f91298ccde309)))
(b 168
(b 134
(k 0x49d8332445d933d1277896299d2c58a6709)
(b 154
(k 0x2c4af25e629a987134742ccfaa59629fcdc2ab3f5a55ea5965589360bf9f9f50b59987271665fa968498733)
(k 0x14ebf30c9fa6661a3b09414af07f559729f9431fd668c97e4853f579862cd3d30c9f93a90abe66f9)))
(b 146
(b 102
(k 0x4dcc53ac912c42566e1792dc265e48a268bafc8fa4e209099fa5e89a2e18d5ac9)
(k 0x15788af4ad2e4bf0bd4f9725789b27e8a15a8f2e4afaa99c45d5e554bf24d1f1fcab47a7e41be4b1089478862c489359263fa5c13f63588fe9f91217e7f20d292ad3f33d3709))
(k 0x2fe864198e559625693629c6542c7f1ac9b2253e8e95f090fd2fd3f2ad4e4d826d57574fd5e15f5b2829ba96c9112eb4fd1ef9))))
(b 167
(b 134
(b 166
(k 0x58cb41acbf568fa58c54106ad6497e578fb210566429aaba6b5798e1573491d7a4da24505574e62e2ae55a6cc70c9abaf4699f6b32fe427f)
(b 180
(k 0x4b429afd4a57e7d2f463857d34974a52f29c7ea5e7f5f97b731ca8e8fe979660ff1788cdc9f95e4e9366394655a227294e58bac4995a4191e146e5539363ad0d444fec9)
(k 0x12d1923fc34eb3f51d44515075c5ce5b1a2a94a6693a3a78cbc1929d60c611d46b29e1ab30d325a53a829dc35392c63a1eaaf1f4db324a788a2afb)))
(b 146
(b 116
(b 180
(k 0x9a91d09071579364199e6d8b6699468925c4d48e69a4c26e6a4b9a6849fc4e497318fe2b6a2cdd334fceb32612a7)
(k 0x4544de2a538ff2f13622235abca74e49d26e2a418fe58c250d0b7dccc986a5a1f4a78ac4ccf))
(k 0xf52bc9b07f4d8ee47a2abd34c712b4cf2c489a5297ae6326428a864abcbd1fcb110964986a7bc9ec26f118a888bd4fe8994e2ae9a8ce8aa6cc5274eb34ca714ec91c4cf909629f))
(b 154
(k 0x12f3e8d29bafcc92862327d4dd7eb3137888c71f57e9893f58c253925e13735abcbd4be12890c94d972618569ad9e99962324ad1ecbd2e4b125a359123fafe262c4771fd670d)
(b 166
(b 156
(b 82
(k 0x4f50520c3493e9897a63aac972fcb90f6988a2a254926d574d477cb62e50d2f4d49f1ee22163988779d1a47b2ac9f1be42af)
(k 0x30c10ca66188e5894d1b4a197f351a45b4485f972891bc5fcd4d62fd434bc26a475f8f69da7a67a2622af04157a6a3889baf4c51ecc74499e6d9869f))
(k 0x11753cb4b10fe4744b57e58a62db53bec5f9a627ec91149fa5a324febf1ed4e34826edaa72f4b14f9d657c8515))
(k 0x53a0a96acd3d4c47b1a49f2420d33d868f64fa6a8cb4c29c3330e3a4851d4c4a7325a63d8d2fd45445c9d8883fa23134bd4327d156199e9e87f4d5a6f5)))))
(b 172
(b 102
(b 146
(b 180
(k 0xff5b448c2bf3acc52449d1394498a74a1229a5b2f28475029aad1a568ab9b44328c5b3191751d5149d574bc97cb4fec9)
(k 0xc90ff2d26c326ae8fa2e07d4eafc854249115ec926e5f1544c8b98a5f884ded930d))
(b 166
(k 0xa6aacc31874e95661c34324db559f23c903211924895f1503ac5d9295896afe5eef)
(k 0x4dcfd12d8a9d2c926c50cc38eb6d193ac485fa9687dbf53745423df72d2bd92639d6d90c986a2a4da768b8bf23cab2449b30e6e23f21759b689a3211ec92454346464986579233745df6f9)))
(b 97
(b 108
(k 0x78c5413ebf1dc6f7a9cb09086abd7e96a4e97b642fde2b3)
(b 90
(k 0x718a9123fa4e112e532642af44c9133c3e4af5ce2ab3)
(b 78
(k 0x27c0b2e53650d3bd92ab314a31de8aaae93a8a63a5a213454bc7d0d23ed5deaaf1098a8fa969deb3)
(k 0x485b233abc8eacc21289579375998a55c54ef13e1126b3bc7d55d5ef530c3d5093acbf6c9e261845512f5434f14b55ec7))))
(b 110
k0
(b 87
(b 106
(k 0x2355b5088e90a8a9abd486b64cf4744f4d97aa3c52e5697936aea4e45d3711d3549c47b65754bd0990b95310f597bbc56e2ea5a5631d4b23e5e1f646afcb923c9b09791e12469f647af66f15)
(k 0x14b33c54ab5e9f256972f53c40f533a7cf91dd13156694257a08f4fc547f434ef11d7ee50849dc7f1a4484d29f24cc723d7a3e9465697ed9))
(k 0x3ae428f3d4c7434bf2425f8ce869722fcee58b952d3c4136a1868a1cb4bf7ab0c1567f45d2d7a82997a8f2c4c72fe4293823d5ebf14d90a1a96b24c72c5f6d9)))))
(b 166
(k 0x574914d5d298c54db204c3064ba46e61b0ea58fa48bbc234fe8e864c753e378914eaaa409de09f45c6e4eb24ef24533205b6016ef27f5fa2431b24c524464afab997ea49226dcfdcb21)
(k 0xab6494715)))))))⟩⟩,
⟨⟨(b 75
(b 142
(b 110
(k 0x1170f03791eb3d548a859fe8527c5116d4f09b2293e27e9f2148726c8f71a1aaf09b2291e7fae411e6f96a1a40d354b54f71b644e95e4788aa19721f645434b138d0b1f)
(b 100
(k 0x1ef0f434ef4b4fd11545a1e379aa40d050937bc3d3f4b5c68dcf4889123aa1aa1a768f9eefb16722a7eaba5a819b2a4a229d8e34ed2d3669e11e8ca4c9f2963f21)
(b 90
(k 0x1c70504d5c72d4a5054dbe48b47cfd08dbe55e1174f44a3e11fa0c0d0f28287aaa8fa7ef9415372114f889f23e4611d48bb0845c6d3b50d7214a618f9eefb)
(k 0x8b1524da1c333646115c9d224831677ca8e6da22445f681a169329421e9b889193dd67425c672a6a9f07f49986fd))))
(b 132
(b 110
(k 0x28d72fd4d5192bc8ab8c428854e952f9)
(k 0x13ee3214873e40d2e97c824e42f922d15092a2d72a97e93e57aec10ebb74a223dd5e22a7fc3ce310b57a4a9ac852d43546e51168995e3e46b38d36429464f4fb4b5fac3))
(b 157
(b 158
(k 0x23e9d28acc871a4c31d4890ea568d29b14347c6956a4c1373d87a369fa3e4951f4fe428f)
(b 146
(k 0x90a3c4d5ea51d5cad594fd09fabe42eb0d2acaff110c3af91e5189aa8c859fb8c56a2a15574d8d194d6423b90a22a7f1f)
(k 0xf53f4e32cd211193f4f561c750d3a450e22619661839fa66ada86afabdc62e4e98fc5490a1a829ea7e8c2379723489fa7d6744d213fd432148f2cdc62429d495193f4fb36e3ed3)))
(b 167
(b 82
(k 0x11d48505435432bc929faf54d4e30f547966d31453d5fa9aa2269a7234c9f94735909c6e513e7ea869a90b0928272a1288a1a1d4bf7a9462228f28dc6d9)
(b 92
(k 0x1293d4fd474c336c2bcdb4d4c37a9468fa1ad924a8e95e569fa45826b214b69e8f889a6435866d86cb8c8f46c7743546e5)
(b 97
(k 0x3bbd51ee542447b0ce328cd32cc5296628d3e34c643d9ea889ca8f85a34abc889fa84a325196623cfd42461445391a4ead9)
(k 0x6152aec9b152d94250334c6da7c0c25b36ceb4b69eaf09ec555e92a32484242af3aa325f90e3db8db2a3))))
(b 172
(b 97
(k 0x364a543c513d4e950c3e4add7ab6b79a449642779ca256f987a3671a5a1868f2bcf91ec287353a51eaca26e50899a47547ab2d97ad3c86aaa729d647a6a749de71a3238e131f)
(b 110
k0
(b 87
(k 0x4b546d92ec0f59a8f65fbe51e0f58a9fe8f11d76519c69693e0af4d5ea7ca3696a3cfd7283d5f68f38ca346c1528f2bd764f947216cd3d09)
(k 0x21ac30ee51a4a7aaca61b9447df60af2ea3d1f908a7d0dea86be434a062428f0a6a3cf672a6a96bd4b138ca3a79218fa1ad9))))
(b 177
(k 0x125394c343d0d4144d56634c24243354796626a8f294511a4fe29e8561be44d4e93d4fb4783965acf484d97e9210dd3536caf30c4b5f69aa7a9485c61e7f90a3df293)
(k 0x459f271884a53649f07b4794a2b9664f9b271d3c4253e499f2579b25110543d1e26a8f7ca1229a06692c6819fa77a131f)))))))
(b 163
(b 110
(b 97
(k 0x1372943a86aafd53428ca308ee57888dfd4f6c8751f1b313)
(b 77
(k 0x38c4955c591e48aa6a86886b84d5938ff444d596a72211515ed0a8cabe7bcdc1850a57aae71d3c71aa23fd5e3ba6a2c653c850d4b5b30b)
(k 0x3ba9c3094e3f9aa2e5ee14ed9184b92b4a5859e43ee3ead94f6aa563ed1f7ba6e29cb914e5cbfca54ccbf47e1685)))
(b 90
(b 159
(k 0x3e4448226b6f945525a0a1f114b53912d4c51f3086129cf9449722b7114b4eae1222f7)
(b 180
(b 142
(k 0x1314b5634fc228d2308c68947cad0b9aa9b25555738d4947d2d364d29b)
(k 0x444d3414fd058e82892ed2d88a4ad915e5b95526cc9a66abaf66ca3f4143c0eaaf276f6b1cde220ff1147c9308b348c28fabcb74fdeef9))
(k 0x445370f4fcd3223153bd274b5390c388c4ccf3f4e1)))
(b 105
(k 0x42c59194a51e45d2e493384f73ec238c667a122b6898c73733c8a89212a79a67c95e22c9d2163e7098416e69a2642579c24f87ce4df62ec93678e12bc933546f27d3669)
(b 166
k0
(b 100
(k 0x89564c33ed3d4d415f2185b4d250551952d1fe4212d448fee3889367d96e92b64719368f844a7c852e49d2945793e6ca5a7547e424452d47df6e1)
(k 0x12590aed3d2750b34c96847ea67f42e428a88fb85f66aa14cf))))))
(b 171
(b 105
(b 67
(k 0x24d5f2753f3dc274f65b9c26c9275309d3dd1b28957528bb6750c274f62e936499f660d4a5cd3c26d3a418a92ecaf498b3c8cfb54c1edf2619ca70a6a67d0c2af113ee86b3bdd1e69)
(k 0x14f55c6524d372743ed6e4f9c28499e6a8931ed094e9a40b72a71e229aa6922e362228f24cf921c797b9670bb7c986cf135438de459c67094ea915eb308dd9dd257c253a51))
(b 110
(b 97
(k 0xee610750eb069b877184751e68609ae11dece2103db8d5e8c9f251)
(k 0x1f28b53952610d58c972849b21b2611345170826df270915ee790d52bc8f248ee3c84db84a7309b23f84fc64772bcd923ca275))
(b 90
(b 77
(k 0x74cb5f2e13dcf508d9ee9b7ca0b3d2222bc9b7b9b20694ea6c7f4fe8629eb38d221366372114353d5388a5a8ea0a0a7a7a8f1163dc217fa1c447f36df2fb)
(b 97
(k 0xa933c791fc9b14f90a7a67986611c692a22679de1373534ccf545457aa5a2229b049a1a46a3c843f9369ad9df269)
(k 0x24df31b23628ae13096e5d22cb91f62227f22c54e227cace90b84c267a94308aa9682ea4d363ba7e14e610889754f432dcf77d99e79)))
(k 0x364f71437f9f6268a22e4517b9e4288c6679369d0ee318a2578aa6c91b3851550df675))))
(b 179
(b 67
(b 85
(k 0xad4fe127bc55395bc445670d59d2d276ef336b79fac5a167b8fe2a9fe77a9eb3a7e9dc843872611f4121d150e14794e45a19de7fa76fb)
(b 105
(k 0x45a9c7720c8f0abbe4d29304db1890d5c8a1455791e7b1dcd29d0479a56ea99eefb)
(k 0x5d95293274d51aa548af1ecd922c774e9f6418feb31c224a7f16d5fc877db850b52a865b9ee243112cc7733d3f44d3a8f)))
(b 59
(k 0xfd2b465034c851556bdcb9134b328d7f0b6748ad499b23a51e418fe24254ab43fa8c3661243a32b332871abc9f1cc933f44d6428f22cef1fd0d34a745d)
(k 0x21dee7e9a4455ee2296615ef9114b33d9167e9063ba747f1545d2944ee2226c2cd62099f6a71a4a92de860e3a1acd214ee163ec697b833acca93f4999a53a85)))
(b 67
(b 203
(b 110
(k 0x12111542a7a69a4a96a9c88be50538c222fd42986579c6d50a7428ea529c623db25cb84242d97ea6a61a3a969c21edf29d)
(b 90
(b 77
(k 0x18d771130ca746c48622709b69b049586f54e94e7f9b6cf07aaed9e9e9f253a2629caf2ece1366427f11529d396d896b842ea9cf58899efb)
(b 88
(k 0xa712a24bf3144d99e7d96e70952691fc1fe899a9a67c8e953874bedc2a5)
(b 66
(k 0x6923a2a4dab4550934951b3f98685a94cf)
(b 198
(k 0x559fca50e1445f27aa169b1867ab3c29e22928f61ee866796e14e852947b33e36fb0ad3d8f5348de439564950b46d4a3a4af29ce11437ca4cbaa9)
(b 209
(k 0x4b5ea829b28ac2c242ff729b29ea271138425ae18894efb10a538ff366165693a70a4a1357f97e5d2741eb3590a367daa296a4a709a4274f6d949e221d)
(k 0x7cb6c5b4d52533cfb3842a4a72e9fc9e857be4bb29cd9496427d9c311))))))
(b 105
(k 0xa939642fd30ce126cd338c349368a81bd6f2333c9b2148b2be42f915e7193613b1124c8b909a6f514e0a78ac6db60bb3da2493384a74b622fb)
(k 0x444a9454d530c9d34c1cb21549f63f9dea71766794e6185dc44e150c619b6a77d81b2473bd7672a94e10ff909dea734cfe85))))
(b 167
(k 0x60cab212a7384d92751334c84a2622d1361a5a69ab426ae57a8adcd4db3f4e190a2a8f0db84a5a70a2a868fe1194eb0dc6b3)
(b 119
(k 0x30c7f07f7e9f27fa3c9b)
(k 0x9d1164e936719b2b32bc2fd4e4e936852241f31b599ea3e4db3d4e97d99e8f0a70f75c8f68b364af274679f693568fe1194ea9caf364a55993d484e93d43ddeb1333cff08ab84b74e6fe7bbed1e51))))
(b 97
(k 0x3f4364fe51c847cb3c0eb067e8ff09045569b238cf947947130849ed0d6c95e7b9f2b3)
(b 87
(k 0x1fc1fc8f3d9f66495ea72ecb7294bf4249333c9f045894c63c8921c37f7da6a5787ccd4a767ab43a47f9099e89925385154b519365f6a3)
(k 0xfb2dcd52cd090a33f99e59a130b146479264fbdc6509f22d664984995e589fcb34787f2c4b3434cf1137bb8d4675)))))))),
(b 195
(b 177
(b 75
(k 0x4d4a331cd92848e9ca6c849b951eb532c23aed438ce4ba4a84ac407f58a156a31cd91fd32658475da7f32c9550acc2147f59d0952a8659820612d94654324c574e9d2bb)
(b 99
(b 110
(k 0x3e52542461355212644850b5911d58afe51932908c1c84a3409ab430cb849e24eb1ca69e28e9aa73)
(k 0x14eb52dcd305142972409325b4b939642629fcc716e196b12dcf66287f639b261933090a75a9725ba1261847b2c85264c32c4f169865cd5093c58eed))
(b 83
(b 110
(k 0x39973b14642ee426aa3a14eb969d64275b25c94a4ab1c5356ab692e519e2659aa5d8774e92b43)
(k 0x42ad45396e1b38329d6a628d9495772131c31cd35598a0a5aca14a75d96e61c246191e538a55d996cf03a68b5d53a425b842ad4b7699e2ed))
(b 91
(k 0x494f925cd33f94f2132c3a54e5c8f658a3309058a9d0a729327891247b3c1f2bfae9e26794a6298665972ed)
(b 95
(k 0xb529cb92c4a314ecf05ab4ca75f9265199e6298e7f06c9748531cfe4eacc3c5663c4b329ccfa29ca3a51e13ab31fcb929da62cc7f0855a9661fd726708f5aba64261)
(b 87
(k 0x307210f1c1a94d32741463fad48553921214bb4254a4a884afcb72ed3a51)
(k 0x212c71fcb90bb90a1476956539844111e518fe698ca2cc8f1953a11eb31d52134c11f65599a678a129d308622086da9cab34c3a54e4e927593c50ab5)))))))
(b 167
(b 180
(k 0x4654f094f52523c2d50a9288cc249338aec10a7fa1976629435caa28cb94264975c9464a93a38b4c5d9665c92e5196e648424feb32fca72e53229cc914e5da7438a8cb7166266125b9fd6ad9)
(k 0x102b3494f5177094655933ced))
(b 152
k0
(b 168
(b 157
(k 0x1434a50917227a5da0687251439e9f71d08992a3a4cc9cc7)
(k 0x48d2758448d96166d52dcffa58b790b063899e9ea12999f7430911097fa8493a64c51c6de1feb949e5a3ed21424cf2ec714493a2c481424cf4f5213ec93a649d315831c68725))
(k 0xa1aed273fcf53ee4a484fb1f6b33fdab1910a658bb3d4d330cb12d6fb92850d73214749931def09)))))
(b 99
(b 177
(b 215
(b 110
(b 186
(k 0x54696909fcb918457274429da518aea72969aaca6192ad5)
(k 0x4d5515150123aa4a8a9a91d210f158a423fa6a6ab1c57d0a3f9721b4854c8e26a8c33c53528c952acdb3ad0ca6a8a2a32b4cd458ea5273))
(b 166
(k 0x7b25c3dac4712ac10a4758b2ca1adc7ab0c3f996559ea6c986c7)
(b 103
(k 0x45032d7269478c25390e3d8d4a30842a9967101aa1d965896a6396e539b285)
(b 152
(k 0x15f4a562f14844c646aca42aaa92a2c04c730c4057261996748458f6b9699b7350d9808ac91d4e659aa61c748098e629f265825cfe8f24c6129c7757d732d)
(k 0x3a4b74ac994ed5f196711b64c8a28512653b1e4b96e27701535353e4b70e95c96f8f3f8e321)))))
(b 185
(b 211
(k 0x42ad4658aa2293a6c92aa934cb730c2c59661932538f65bc244054e479a66596e354d361840aa58eed0d94b5511eca2639aa529564ab2e364ed094454c81da8d5131c831593fb5502b3)
(k 0x8ea8a96a6aed2cc424ea154b332cc730c9727431ca64eaa5035718e3f9966196e5b5014b56650d358489acb52950525424a5404e976dfcc5))
(b 95
(k 0x31f4b2cca52159f022ae4fe84986388d959836acc1b4d239ae5252d5db6f0b92d5092ccfe2cd431b55530d31495db5f)
(k 0x65aa4c32ccb51355996a589860cb9aaa4d35703fa6a692c5525a9862047f59d7c12dbabe4a931541426ae283254c52149ede85))))
(b 183
(k 0x26a3475072d0e4259a0254e3ca990a57d2b63d53d394418f01a99aa769a45496623424a8d50d669ea14a9869b282a3276dfc436fe449da909010809fe9a64e3e8699)
(b 185
(k 0x2a519111396ae6c9a7214255f0c3a765a47563a1a963bafe2a50916654a3284a043fa137fab829e5aa58d5a1c75571debf01)
(k 0x1055fea64844350130886acd3d26913533b42873b809aa76a649db78a59eacb054d0e1a7ab55332755714ba1a33013b6cf23))))
(b 91
(b 203
(k 0xbb48c3dd0a7d8e22cea910b274853b14690976a58b52ec8954cacfb80c7440533549fe429f62868f3b4b13dc50d7672996852764e1ab335452d23c2ed0a6ca9a96c8442a96ba9b229d5261c065711)
(b 219
(b 177
(b 95
(k 0x30e023a92647ad4a925cab04bbb5e269a12b110176a62b19d2a7)
(b 215
(k 0x2125c884ac4a980adb493fd555452348423d722b2a74ed4d30e033116a176788d4855494e4ecd41250a4e8d25492a369722c825d6254ae47129c751a81354eb548d092a4bb43)
(k 0x2e512388d3972e93a368ca2089a3a86a248a38f0a9bf8a2348659a4515897e3881fd524b99684ecd8a85)))
(b 183
(k 0x2c5435fc612242865d7d8a22aafeb5048513432e85dbdca2bf8d2a92742353a769f64048da195299)
(b 181
(k 0x2fea91521a89246d0c4d3a49d0b3cec922e8a1a3d53010b52e4c24b9d24695299)
(k 0x69314994b4cb3653d4c55359d05034e93a17b9323ac743161a10162aa6225aace162692fcd93b48d8e831686bb25ca734ce990cccff))))
(b 183
(k 0x995f9fe6cad53d0c34c9725da342ed0a539325882c69a854a4611cce980b3c406365a9aa32d7523ca5235766caa41fcc324a61c045c932d332e36ed)
(k 0x12d4ad3b809eb67444f73fc428aca152b4b59ea19254b4e91294c90b017684b53551d0a10958a645da19474d54513247cb5725913b42ab25265a8c83921423df2849744927476a124da1ad6cf1b))))
(b 83
(b 203
(b 159
k0
(b 180
(k 0x1533fc1aa49ad68676aae92822623552ee02699d263cac5da6659901364b538b460e544d0cff3b42ee86cfaae851435494a4e9c6f70b)
(k 0x152bb48c31d869acac3655292c2c444bb5486aaccb52254b0449ed525d98a4a94aba91a4ec46569d95752d534764616a54bb531096d5e7699b0e8513a54a4ac79c61701)))
(b 177
(b 185
(k 0x1daa53144eaecd317638932639566992a0b3831c4bb4eacc1fe02539aa0ff0124cc33e4d376ad42f96a6a906538bb31cb329cd607f42cb4c7478f12ccbb29e02a9)
(b 95
(k 0x1b253b1cb9294cf02c8f54ac334cab0d9399064794e6a90131cd376acc167013a94e6a88528cc334dda0e2428cc5918451202698666a9263d1ecfeb5)
(b 85
(k 0x262a72ccbb14949a32aaa621eab52ed0d514d5c2833e03254d531ac91c2d5a680a625d9cc0b6a97ca6280b1c3b64a7c94e989a65dcb4082b31c53a1daa724d6a5c88f0a4410f55343)
(k 0x1432fd5c3b5464c543364a754a12b52541daa35a92e5d9664e899d0c34a9a2194a2ed3a2acd5315492a71))))
(k 0x80a653150d2910986a7a5aa62828539770135633332ae8c83b6772946557495312c7438087151d4386c2cff212264a52a49d14e59976a8a965a9531d80a0b2b)))
(b 75
(b 203
(k 0xd3076a96b5286a930cf7314fb80c74ff0a97a85daa4b116a5d92663a5a59c8413ab352d6a4d5a750d5301959f7111b2153350a528d6a26b3354ca53163e0292842a8cbb2cca525c72a6659aa6430b)
(b 177
(b 95
(k 0x4ba4c7f126c321cc528ce533c0fec38094678afc515866c91e09e309fca31cc8b27467809d2b507f639e21467535450d066792a6a9fc9d80acc4e9e24b9cab1)
(b 103
(b 215
(k 0x404936840d25b5d98e4b9664392651cd45db6c25c87358ae478c2266c72c54549bc42cc9321ca263863cccba9a82ee02255289aaecc71145d4b4d27f)
(k 0x1969a9b66904519596c52cc4c6026c926638fe1973107f5a98f35366160932ecd40d68b2766abb4c4d38f176638b331cbb2890124d8b2b))
(k 0x76a949328d2b0406ce4790a755188524ca3364533a43b51e58892bb52b4c6026c9fd4a30ced0ea6c8f6b33a4934ead495)))
(k 0x12586c04c34b4bb32c4356a5dccca52a48c8b5294b128c9d2a4a8a5a9aa86a5c76032b3fc548a1a64a918a5db0ea8a5aabac73b8089ed0d7b59cd333e1b0b)))
(b 185
(k 0x8f49d1d4b5452d60bba1a1493494a6b652d31e2321121539664ea3a76a964692a3c431eaa59a5b114d55301)
(k 0x15282acf2152cff0176dea9b390a4e94a7a8bb404d3364c522642b1c2cfb01f743bda9ca988a0a11e80a5aa9294b5416a69193b27)))))))⟩,
⟨(b 171
(b 103
(b 172
(b 90
(k 0x1d27924c7319e6914c6f484829d2a1882d2d0733cd24ea1649a4257a6c0de83db5423fd2657867d1d531be02909d28acb454d8257a025ed6b54e86fb)
(b 96
(k 0x5729c4f9022b92223956a13440729137abc3888a398ce2b9a24f9f640a4c27cf2408a19e481378ae3394e182491949d1c51669)
(k 0xa1558d2569d27d9266b039c14a114d0b4f834a2d5e48946d510127cd63e9665790d22c6b49942489010d131b950b27d0215b01245192bca14c4dea7)))
(b 165
(k 0x4b6135311e4da0284a8d414a48ba5a4549b8ea1257b6cd50a8b963a909aa9495e8492d1518ea3c6527c8d204a7749434750b4dd094f5193560347)
(b 186
(k 0x153a1ba4115bacd559505296b850c756b55ce9a98abc64c15ae2e0de8ccd51d2c48f2bc8eba68eff0a73787e5195f09153425060df53354a79a91e069389bc2b502a723d671d22b5fe389868f01)
(k 0x151142849d27b95e9b0927bb543566a98ab301034cd6a67d9d223269484913a5ee15980aea6541482a6d29424d5119a2a6a7f89abde0237a2a82a5284ab6aea7))))
(b 133
(b 172
(b 96
(k 0x22abd193a422e0a8595e9f24c1e4ba498d24e8a99858f4252b2c3173ad0c1cd5e8ca6a74a2eff)
(k 0x45956a19014fc24d528c9323c48827d228f485d21d2a3808711434891e7545cad4c49f57bec22e0257a426aa1ab3))
(k 0x40d147142426a7b9553e84c84b3213012021fe9128cba4e9ee3dd09406aea706f8691959aea55aa28a9d2aca42948a3c050d28d4145d157da7a4dc22d4e43aaf3122a41a1a4dd0e132d))
(b 121
(b 172
(k 0x1368f2ccab24c8596684a1a0a69160a7c27d434d8599f49333e0285c9c678ee8aa423fd795553d0713a8ba4c9223cd0d36ef1562e8f2579664e8ff49832c1cc1274914f824e0e9b3552d4351b4f)
(b 165
(k 0x10917784a3280d651753d1d0a1c752174a334711d8ca1293926db)
(k 0x165012b4710f73893e7fa043a61293867cc52349e0257a654f3bc19f234d55350d3d59d098086f16430d3d1749dfe037c553659cd5232bc913a5df2d)))
(b 157
(b 137
(k 0x1231942577114e9024643474cd5a9fa04af0ad9093686a0327)
(k 0x18a64450a3b690e2348748962812740db53ab3192630128ce92ca1248d2113d458f3194a5094086d9d28b0dba2947191f42659e9ec064f57))
(b 97
(b 153
(k 0x14348429ece9193290a570d5451546427a778889aa332d86a2aa8c5ce9)
(k 0x1734ad6751d07222839825091ab3c5c2132d80a2e404dd2b4b3bba0e590ad45935375118babea992b1c60285896d7c1454690869486231736e0f4f))
(b 91
(k 0x11b436ebecc1164bfc9c609f64c9baef4244150277830a04932bd4f3bd27145a7d0e2250d4f49d09968406128153c9b3bdbb23)
(b 181
(k 0x1579aa86a715746c04fb42d0d3bc33e027d8efa1a171142453d9e7d94377a1684cb429d1a80a1a77a12dd)
(k 0x51c150929eadb1693afeaba132d1274d60a77b74a78a7a349f50db64e5194b51d3a50951c1c4d9de3072d4e5213550da7c444860e7d88a98a328ea1a0a7a8e5aff43537484fb77a136b))))))))
(b 175
(b 91
(b 137
(k 0x242b92a4fd2368ac24f714384a4254c34127434b4a9a7855505724cbec4b5317ea328a9369093eef)
(b 186
(k 0x57c2bf3dbfa9efd59cb926ca94842bd522bf1b264615cc242c51a22c995c8c29f9527791b08b8da3461a78eafb0a133d3684831ae527234cb21cb129d82549f60615c91b15444a933e9eff)
(b 172
(k 0x1f7391094da4e6a8a7a6ca750df7451094f95f0d065d15494c6127d85ca3c7dcf4e5a7a4f15143bd93e779f721)
(b 200
(k 0x49dfa90b4c9b3bcd509b5c9f6a79de7e89b23cfb7f927150fdb38a22ea9e434fd0df096887e9fe37c9c593bc869de8d9f6e546a9c5c890abd1d3961a8a9de47846c9c57a86b93bdf699)
(k 0x1d4fb4853d2bd432ac9306f548c62a8ea60b447d98254a7c0866f13d0a465213ecef53d3d298ba8d21a4f9f6578fb27c9b93a427789b3ed1e99)))))
(b 99
(b 172
(k 0x11e96c1cff0ff4e5365388acde5a4fa1a4cb04d51154d9553f65a6acf4b094e26ce558ccb4c52d8a88d2652d86c24395414dd0d4b60e143bda6d2d4361321)
(b 136
(k 0x8f54966fd15155e429ea7f0546c2a52db3a430d1368d842a9c9b8a93e50e1a1735f96c2422a126097259a864250d3959226d0d1dca753d2d428c150d3742c434aa4f90a46d3d5307)
(b 100
(k 0x1378a91d86b04fd4150b2641cb154d9aa4ed072661a3fcb32a4c1152fd13654c365b670d1839333d10d1de2a539a709)
(k 0xe51ca96aa3072642cd3a578de4c90b0d2e409d37cb4c986a2a13b8acdd4155cd329e0a12d54c55ff35))))
(b 75
(b 203
(b 165
(k 0x4352d3f51d0af96abea0afa8e93e5b2e428b434d9ca57a1a6a955908e92be5b1105ce0ca97f8574295e4f93a9ea8c578579a50a2a9923093edb)
(k 0x86b6ca34d51515e6d9461feb9309d29a9932d1157f8a336c617da6a82a2c435469ab7411f397d97d4f55f8a945869ca17b7dbbd5f55cc14f65a5ee4311))
(b 211
(b 165
(k 0x424cf1158b137b391aaab0660bbc1456dc6d0ab909d28982859454351134842a8c8f51686a9)
(k 0x14384c54fb354213154e9ee579927da642e61a4eb740c29b8688dae6125499e9e91b7dcb4779f654a129c8cb27caf24e1b11))
(k 0x10b3c9273b3a5434d4f7116499ee4cae44b5f690a12d7)))
(b 67
(b 203
(b 103
(k 0x4d9ca90c450d4d4a30fb499728690644b6c445f683bfc11e69889464190e3fcdb4452657a6b2d)
(k 0x1213ec2a99e529661fecf4d8479745559c9b304b92cd3d519e441e4251982529669d107414b3b3a7a0ff96c450d679a2505114b52316d35908ff1a4a508f55a5a5796652b6df685))
(k 0x28644c9cb90a33c8ea512941436da46a726cf26942c182699da744355e4da12609f66794699))
(k 0x8e897d966d71d435d123ab241ef214599e26cb333d4e1130933e0e0b92e88a893dc757d9e467a428493e9d)))))
(b 159
(b 91
(b 181
(k 0x4696d414ac50d32a9ace9598c8088588a3cb70817fa8609986d0e4e2128ad25733f07d454b15c9de10b1b1f4614088aae48135d335f)
(k 0x256811269591b5321450e52869fe82a4207d96d0cff84a024f8a1c9d4f3fc9f88888e3c6b4849957c29e5b0127cb18db5ca4a4282a1294a4a495315be36f7))
(b 103
(k 0x13b445373dcdb42c850a9b064e9d874b050b8390a10b3b185113750138d7c1d26190a020c33b519ba10b9da4caf6d844abd0124c54e4e4f92680a76812149ba7685abe809c6234f)
(b 133
(b 195
(k 0x12dbfc8d0b24651c344fad630a8715)
(k 0x21557114548b2950129cff04dc44a34565a6d829e5b969b73b0a34796280c6ebe714dd2312d919328596e42a6e42d1b1869e0a796a031b4542026145c8ebe81))
(k 0x25a2288b40cfd0b3bcb94453b11b30aee88826d24614c6be85a1416280cee3686846a14568a38d83f54e852664684d7d020c285c15091241860b2128d254c43e99e519022493f0d9fbdd4f))))
(b 103
(b 99
(k 0x2bf07101388b39a4458382ba6caf29c8f688444ae318850b3b)
(k 0x49dee6909ba4ef293a624288ca3a8aa4aa1c1d4b10751a2a8cc04e35f22a90943047b6d2134c752527cfd3fd3549840c1d0a11f0757a4e0a38ecb53b41e034f))
(b 211
(k 0x22a64b6e7767564a351d1148cf735c811ae80a370909f9fa025090aa1acc2765a80a7e40a467bb3c8d9dea7822a694dd9d094041de0247a8acf9d851c65ee4652d425156b9c4d1)
(b 99
(k 0x121154b321509)
(b 195
(k 0x19e84cec86a6aa3a42c949c0c2db28e4e9dbdc7fa8e4d91984946d7)
(k 0x7148cf7080c8dfe909ee85121919ae19f234850a83a7628e931bd212cc9f0b3969ca7fb5ce2222ef40490a02d70851a686809673b52c12d7fc0545485664d8d323344c34f)))))))),
(b 179
(b 162
(b 67
(b 207
(b 181
(k 0x2948f4b4a72849317659cac969aa9914333926548d2ad)
(b 217
(k 0x1c4729d08caeece6aa5a95a948108e528eeb78ca509de498a529cc396a56850772e877ac8e677a4230c93969aa9918690966498e60b6a722cc31a4832ceb2ad)
(k 0x286e5056d0e124ca26b9ddd194b54b07f42afa14b4b1c4992b5514f45d2972b619d246d2b9ad7c4268698892889aa13abb29ca1354932ce6a24cbb2b5513552d618a54b4994d4a1354ff53)))
(b 183
(k 0x66c3b69295d7d715fe5a72a331b4f5773dd131ef730cfafa32ac9a73b0f78999e769663f9a6afa5b53152968fe4c96669a3343096df6fe9d84cb0cb350d594556509137966adc7aa74b)
(b 215
(b 177
(k 0xa6cb5494c423e5ad0a7669a45291312ea9610aa72ce5b6b25296a62c31492ce5a8cd64acad2aaa5b35)
(k 0xafad72d48c2db935665a98a127ba9e2767695859d452d266476f16da98969fd3b284aaa529ec8efe176ef1cc5393247cb6d74b))
(k 0x5daa49d3550d2842e9c430ea6afa86919266aa64b7a56a7a860bb3150d3b21289cd6bf1b03fa94e298a5648a86186a5114654c8b5a47431cd5b4b13215393265434aede6a95a4ad43284994ee3777))))
(b 91
(b 97
(k 0x96a3cad07b379463395a3b90e538e43b8fa2882e208d6378b66784f1f42538987329aa99)
(b 177
(k 0x8b24c6f2fc09a5f56a562050a2a86f464baa73542850a248e2297432e5327f)
(b 157
(k 0x3a4e129d0934c589327f)
(b 197
(k 0x20a14251f4129c449037a9cd52c8538fe6aa647b3e899ddc3b9865d92656e1d53428e4849da678fe5483f9778f2b4748ff273544354e49893569aa5de1c725d0a7678fe849723d90e5d87f65ce24d)
(k 0x7f0ad4390a40a9cbb053ab72e24ca742976508c3ace1ac6319c722a8fea726dacd5)))))
(b 103
(k 0x1576a9ee4e9f4b71763f96e479c26a9468b24c2ecb33f9265ba461fcbb48d3a6f0568e5024e8b62a8fe508fa0e4811fd2d274f742842904baa7)
(b 199
(b 75
(k 0x28c48636a588522e5a399ee8ca4cd30254c84c9f485a18a5216367b9fc2665a8c896b0cbb349b25f966166bf06659a647d22da69d)
(k 0x8dcb52152d4e56a1429d0a619167ba6434a565346519d212cd322ed2119d0a9d1de28c852cc7f1c8aa7b89929690a14ad4645d3b63681))
(b 211
(b 75
(k 0x28c4d22c42916619ac1dce951a6a399169317659828acca50b5460433ba647d294b31ecbf61a744c94a50899294858d81287a99144934e9ee7f)
(k 0x51944518fe3bcac8f1025d1a40ca51038d2ad1da2365096ca3539ee4e8d209d5d904073face49a1459833c6cc90954e19e51498618b642a4e071873840e96944cf4e81653a3e81cfe99))
(b 223
(k 0x3953a140e50a39986458a71fc3928a6410aa303a124255a9190948c7f4ca04434fa2a88dc24491fd0aa1)
(k 0x10a2aebf5291ea1932052e6ea67165d3b49c70a5ab5a369d9de4eeb23ba47674e8294fa711a48f0a338966a11aa7ba869904b4d2513f99e5992d4ecf7324e938a771e49)))))))
(b 177
(b 186
(b 199
(k 0x6a9c4539666a8fe59384ed07f7c8e953c8438522b103a4e2e13f8854e85f205268f07f59a42409d2d3)
(b 211
(b 215
(k 0x3e56b11d690a3769664e9263ba841c546599f29a9b661a3c3f9327294e84966b1059bb6a25f946989d2d3)
(k 0x28cb34d4cf30c599fce934c53ad2999c26a942589a7590a754962699aa0b1aca158f3fd2c4ad3a284e953c24478a0ccc9955dc284957285655995a214b31849d2b5a6ed))
(b 235
(k 0x18450a42488fe67d341a6edb384866a69d9cfee909953922a1c245648e2854e5da4e050d9e9ae13e51ea9)
(k 0x167074a14add1a3250829eea90a14a126a8f296ce6161c56a969585597499284b924299a4ece91))))
(b 146
(b 142
(k 0xb184a14a323cd30fe465555396229d2721)
(k 0x57e270d2ecd333c53a76a0c850926a49962698fe1268f1fd773dca790a8e4715290ae2244a92c47f29b214d5268c99e849744254e678ad1fc9595ac7a9e4269a9743))
(b 114
(k 0x54c642b2a94d632f923c506d3251134e85663247ab52b54c54566326da825048550e4b21073598fed30b754890d64ad22c7f1ecb3539a6389191c4b32453550d3b09)
(b 202
(b 126
(k 0x122a73849923ca32741853a2f91e51acc4d506a88b36c9427f)
(k 0x1331fcb1495152848f14e8a9464ea6a92a1290942559213f91eb30b2908fe5091e39926d90a737a2a2cd624551e6a88ca9c8323e42e1))
(b 210
(k 0x1869d2dca32a4465f29a8a14653584a9c930ed8aa429a869bb521504991c5c28f35429653ac521709f25f850a9e124ca6aa09862949d284a30812f92250abe8515f98a6a90a8299699aa7f)
(k 0x485091dd51355572c43e50a508c24853248b4c90a6a54962a8a9670a3d15))))))
(b 174
(b 97
(b 110
(k 0xbb63c7b50cd523c7728410932389aa3b9435f17647a9eab873699aa91a5a61)
(k 0xee9eb8471364d31ac692fc7322c28dda871ec122a784a260c2771a4a1215da30ce26f14d57d2d48ca176a428f2ec176e9438dea9))
(b 157
(k 0x4cb54911acb722cab2a44092256a3a9e9521da5f2cca942a9c0d6e95494e5990a5596ebb1da5388e398ed7096e8f)
(b 197
(k 0x11e50accb128c388d63091655932e12eca9166af9463eb1e1da8b30cc9424c20c937bb5220bb8f2852b1428554a9c61838d7c49485464897614ead1f552d515a428fa909462a67d21552b7)
(b 207
(k 0x3ba15424c95a6addd2d2ec8f0e14084a4c96f5f2a61ca56a90b388896a9c8b2cc5f8a639a5a74a3dda14b531c4992aca9709762ecc32cdaa61)
(k 0x6aacc4590a51922aca5aed071709660d3bbd8d4b0a8a96d393d7d5348dda5d9276a98419285535193a509538922056e2948110238a2c5ddda5b892850538e5da389aa912694d65cd52dc8f3bcc36b)))))
(b 168
(b 197
(b 82
(k 0x48b555f4246129ca909184926af893549741c67634abe54a129d2dc848c2bb96650892a3a9aaf96e54a9685)
(k 0x930e5538e32152c2aca7428c24e96f090a788b3cd510a4e94238902309c255acc1bdc2729665d850c8c812154ea9))
(b 97
(k 0xf9364d54b52507f90893cb56684b84d3)
(k 0xb35854d29cb7495111414f62227a5d92a9a69a1272a5a07f598e2a124cef34dc37f14e214fe679863656e698e2849425995f285aa10b212cc3664250abe7f24dc36b)))
(b 180
(b 157
(k 0x58d570bb88aaa5396669a136f464132e52154e9f9aa599194249d24d77590d356a1221285274715d9aa9fd0c2654e59a12e1)
(b 197
(k 0x53b94a094eaa966ad16e72aecd552c29dc25dc64d34b45d96e3f92270a5b09)
(b 97
(k 0x2c6e52ed4714e6c966aa9f311464b73b4d53bd2d018e32a74c8fe4991ee1)
(k 0x445533854b59cd51222ee85324b74d62224acea39da12242a5aa71fdc26a816f2ea72dced354c36b0e14084d284e1bba5a146e10968e5aced14e24d77115648cb852d354c357))))
(k 0xa14744f4f929e22ef3dcd3))))))
(b 91
(b 152
(k 0x17ed53842fd1e919967fc550123a809fea7047d9e36809c26591b2654f2d)
(k 0x202bf1673fede21ae52ec39386869fc8480b6a7bc4d1b05d9eefe047cb5cb671ec854ecff266361327d2144a8fa9197686a9))
(b 99
(k 0x309cb430e59090a7f1548ca47134b4ff061a947d4ca7e428857f857d1f156dbb43253a348fa6d87d429fea9)
(k 0x1414b52331d5305da3d525397e7692e8d97476a140f31576a262be4ec4c2fca7919b696bb4c33f))))⟩⟩⟩,
⟨⟨⟨(b 157
(b 103
(b 190
(b 207
(k 0x8fc04694548f11eaf3647c9ea5a95e15e8f27c833d4cb510f5194d257c6c4f95e24d1e6cab421d6e889f22b8c23faec23dc29893e5d9e20d67aa2d1122293385ca9b)
(k 0x1ae2a8b2ec4db8cf9041955023c9362c92a3e51f66ce332841d35312b46b09371b94515f2719167a9e28f34cdc8f9c67c84923465558314ca9b2edca1f2719a48b185430e56b67))
(b 200
(k 0x1470147515424f9564e508f3e515579666c9cb1110e579264dbc4162af328e6a8a1a43936544952c48f7296a7f)
(k 0xad2ac7f23c748b6459f238c9347cc72e4fe518b505dbba2aa1abcc724cb388c84f1)))
(b 111
(b 77
(b 195
(k 0x9f3a5492bc610d3389d209f8ea6b6757b8c2cf43579d2f9)
(k 0x59d37445432ecf907acf53e9b8ff5708ea8a6e404f98da1a21a7fa1d24b3814d3ee3446a27ca1a5da362a25da7d1b424f9ab89f3850d3e422df22daee8721))
(b 83
(k 0x286a4cf43e5269b424b30a31fe7a2aab21170184888a7d661f2e130cf12ccbb27c8b4dcd43a5c25b8fe459765189f1fce5444bb136f94996721)
(k 0x1a68f9f2789c2930f159d364590e5994679137889c28f95aa1826df29316cab2697e911c24f8ca5f9621366b1844d5033c4ce308b6935691669)))
(b 119
(k 0x934bd092ed130958095e7ca1a5d9fc27d16888fe499f29b07f3c4c351a124b8771d55e7c872ae47f424f924cf1455374931c26e2a455f20a997536a1a44952edcb21)
(b 191
(b 71
(b 105
(k 0x84a3a4ba227898e1c6c344d093c66a6b3e52115672a2278a4cb7)
(k 0x90aac8d9063b9620fe8f2c4ca911622a86a3c88b2e45540a6c729561caab31d353b8821f2ab868e5384c322cf1105360533a96f493a51926c4f91e578e14da1a5bcd4ca8d))
(b 79
(k 0xeee522c9b0e5519364fb8c9ac44f9041468aa3282aa04485ca849c278a227ca34b326878ac4b35cdcc426622b4774fc4d4d69b729f357)
(b 63
(k 0x1563935a447f114651d44d4a33fa425d95a81)
(b 89
(k 0x21ad938551464e92dd214fcc718e559764792a5b9665895a3124286976568ad3b9374327e59962559ca56936137357096e4d)
(k 0x9aab056cd61259a424d9d2236552b438cee9b22c9a811113baaea19d2639627519445)))))
(b 79
(k 0x8f3941cdb278858cfd21729664dafc34d467093612151a4dca80a1259b8c4d55af9049a8e929c95a4253f989362b49f395314fc9326e6a7c8d33849b27c7f2cd09126519d25c95a58b964357)
(k 0x24c8f25c27e427ca6cb729a5891e7c93520d492c6a263b0e26aaf22cb725cb124cf93b83e5c33545509444f14da3424e9278a127c8e326cf94f5093c66a3e4e538642ad))))))
(b 142
(b 158
(b 180
(k 0x6495f2306f2849157906b539450cd21d335464af28497729de037b246160e86933a56a9b)
(b 190
(k 0x284af44cab3a4b723c5a906b3043aad0657846dff674798e72aa40d359408f250a8e284811e50514d9212d23d26b51948139552888729bd1d0f2468d28f44dd29b)
(k 0x9aad15e9ba34591c48f20475314a9136ab9223a8b24084d25c8f2dcb33c888a3257a6cb35a98a126b53c541535532b0ab8492e5791e5a83aa85664989757d0907924ba5373f)))
(b 144
(b 180
(k 0x15ea691f353bc11aaf25e9a48937033a415d4d8eae94f9664b98e2d5373655f09)
(b 190
(k 0x1567f28caf126249d2648f28d041a856ab30b3bfd92949d23489bb24e93bd47a1a3697aae9b20a5a9364092608f22ad52f4c51546dfea9)
(k 0x2128d2a48f1d4a1aae84966bb9155351b4252f55e6e07797a128da458a13649c450d28d03245095acac94a5e7789b5352f8189f25e9119c9726d1f0795090248cde133f)))
(b 172
(b 180
(k 0x137151437296aaf31d031435abbc8f)
(b 190
(k 0x9b97ba4612cc4569697b248a8a619caf1fd3663897a6d0146d1ea9)
(k 0x649fc8f235092a450ca64993e11f1531d2d434919b81dd224a92653628c22129124c14d2240a6cb328c8f5a865204ab23ce52d697c5413639aba5e8dddd532b)))
(b 179
(k 0x20254a2b3547521434a185ad0e430902a663019aa468ea2a86a7e9089fc3559455294c523849de530a12d6ae175abcd50d484db54a4661)
(b 67
(k 0x8115340a6a779d298a9f574bd210ea9f95a3483fd37354248f5a92a4684dcd4ab4c4e554a4367)
(k 0x29b190b32ba1a7fac297a833f4c5093a4a91378ca1aa1a62a098aab9318495274cac534a9418a9869b62a682a889b405d3351de849b321))))))
(b 112
(b 158
(b 90
(k 0x15746d352ae8dc4d434fc4fcf288acc2ea8d50cc229b3548e36a911b9a9d257a0a77834abcad2d68721)
(b 114
(k 0x1d48b44caf2b5091946d2540d2655592a56a3497222438532ad1a4a850d1aaf21c8140646a9)
(k 0x1cca15496a4992aaf0abc8d155696a1039fad52350b4c90a7269a9a29b094d51d8d92380a0c4fce94d62648d114d51a1fc6296aaf848952856677)))
(b 172
(b 134
(k 0xa1149b6a6a4de1a9c85da349f90c24ff2925a95301)
(k 0x4851af523c909de8aa0a74a5e8eaed0d2cc0d36d7a9212bca14fa8658966868e92bc9527d770926a46a2a15f359eab29789f23c0f73d578d24fc55521155496aaf0ee5da7e120f28f2056701))
(b 116
(k 0x4d60a8d3643b92a5992e57c244d51a48c9f3c98a1d56b01)
(b 179
(k 0xbb434909b26d94292a629fa2a9189aba50d4853f48cb5a1c24534b51fd233491d4252b0659896b3548c84a6a499d26154c04ef)
(k 0x22a74c2410ea99896b013bd2115274a0a1fc2ed568a96b3556523849de81832aa52b204b523c7f0a95796a3f927358096757)))))
(b 162
(b 92
(b 103
(k 0x78d5d172b25a72a8b1138cf9088a63455785aa8db27cd244b53e06956ad5234bd5e23dcb35)
(b 111
(k 0x2534959d4711b94cd5030aaa5902324613a9fc17636308f226abf4b4eb13)
(k 0xc3a49d2710754695a1862461b9aa348144ce9ab9a426b2da7a8e588d24f88d27d131fc7ca5aa12c6ce409e430d7e9192257902c5)))
(b 77
(b 111
(k 0x949dc9125a848ee589d294a842ce9a74a52a30c2948ce4f6225d9672448b849f281cac8883ba5b4d0ed4648a120bb32a2c6f4b4e9109c78febf4f9f335)
(k 0x142a3861a8547968ce889627c9e4518c3254b127c653c8ce7c95e5d867033ca5092ee921dc659aabc8483ba36227ca84e934d5c28658c25220fee523d420e530c45a69c546c5))
(b 103
(k 0x25a84cad1f38c5dd57204b546d2f95c451d16755c873d646888a37289f1a56b3511e39857c251d9885da1d6a978b1425cb49)
(k 0x11ba4a84652ecb127d4720410ec350966479922cf094f946790c35082fd2a9f2eca184946c52121c902a491e458c234942b5))))
(b 172
(b 103
(k 0x1eb352b447bc51b4b50d5144be5a56a3646d351852b55d2f7ab6439536559023988e143c2c84734798ef9)
(k 0x29246bc4f5394e909b6189b30ce52ee4a5247f6ca3a1eae53666b4b073325b229329325e28185aabc9b7ccf461a6b2f09aa6eff72874c6d474dd2d4a4c955d03435b22acaf0e55d936e97c98b21))
(b 158
(k 0x715ac84a953440bc4a684dba4db22caf1fca95a98b3530ca3a7e9095216750cd4751d3215ac749084d4d36750c875498b23)
(k 0x54a42e914d7495e4b8c2ae97661a7a5fa3af5030ad65a919869f8364e248ad52330d7ef1))))))),
(b 148
(b 186
(b 102
(b 106
(k 0x242f3414fd2349112362beccf22e10f7d9e64618d22b5031c161e8b850e470f2452f7d9faa9)
(k 0x7db3ca3079c456a51a746d3344448b5952f7d9fe8b93a7e9e691135829fe88a9a4ea0e48cff44507275055a9faa9))
(b 78
(k 0x3ecad3ccc92845953a88a6a57ad4cd)
(k 0x5d9424f8595fe82a3d522a55e5195c05aa46978dd52fb3351f2503cdf61e419e6244185f652b3c732752310764a0d0522d6a6295e13b2163887a748fa42829f691a6a8b9faa93cd7687)))
(b 182
(b 160
k0
(k 0x2a4912eab54fd4f0f46cc728663c148798e54a3e939de29d37224ad17c91294c937c47d6b410af33d4f55336430302a61f7d47867ad4df05d5aa1c9717ca35398e0a9a8854d45215a9dea731d5efb))
(b 159
k0
(b 178
(k 0x5aa1c282ff20e8787887a1cff48d17909be8f2bc28eadc1d233dd1f414fd549be79847def0f41c10fa1c1d0ea94456abb)
(k 0x67952a7444fd087ad60a7e99a54aec0bb5498b0f505ee889de15266c3d4137c539263d8d641916b5818a90cf5396e45906b535d2f284ef7f99321)))))
(b 133
(b 119
(b 186
(k 0x1f6a31354a5170510f5494e52a6a79c44939f6fd3d47da160779ac8e0a539de1e6ef42d314953531e22af)
(k 0x11521a94a467a854b25fa7d10f9a9fa1f6a526cc98aa2c26e1e2473557881c3e2a7ea9c23d924d89ac0d5e979f67988bc9454936859de98cd4fb08b4d9925bc561f11))
(b 103
(b 171
(k 0x53bdd23057a53235148796a4b0547d1d0ff9aa3b1510b53a3a6aaaa9e847c150b4c4f74364a26d0d2b531116828fe85b566a26cc73fca149c45cd51d8ac44f5)
(k 0x1218abfd234353715e97a4e86a2a8fcb496bd488a6e13739c45298a9fa7a8a6c8d1745423e5e63a1642d5e40c44fd3d65afb))
(b 99
(k 0x11786abc45652abc3d134bc3bcd51a55f113f44b5faf521a10d93a42af2dcb3889fe539fa28c8b244b70b78fb262b03)
(k 0x276426a9de7aabc43e2282a3a649ea7e8c98a888decad0e6579fb2d3d4294ad8892e7ec55f691))))
(b 124
(b 111
(b 172
(b 186
(k 0x9353aa4770c93b9665390291c2c7d9de2bd350857f95e479263d9848da78ff48c5c3ba8e8b83ba6b172cdde919025ca4e15eb35151d4c5274d5530f)
(b 190
(k 0xf63b92249a8aaf22c2ab0d25926459bea72ed410a61b8549170324486b25453bc90a14ae1c449184af22c91214ee9b)
(k 0x23e79a6cb32860a77bc854538eaa07787c35215787738d1f14c47c8f2140d0d4dc9539)))
(b 160
(k 0x10d92c8d0708fa157611f83a74a949d1e48a6a57891215352a54f2d)
(k 0x121b2cd43fd4e92c0d073dd2d21e2bc1a543555e6968c33541e2e1123093ab5a167ba7aa781c3481891bdc3cd7581a464292283a1d35719fe82a5b1d)))
(b 103
(b 160
(k 0x434a5324af0879397249a6a5790b53a1b2d)
(b 172
(k 0x12138d553ed0d29c08f5cc3e4a9a94e2b9f642a6c42d2e9aa6242d4e4d5c6af12657869494b385a6b2d)
(k 0x10f04dabcb94ba4e47c0d1741c48e0687c14fb3fc81a3a87a6a4946f37449a9c7d47e467fc352d)))
(k 0x40c2429d81a5e8ba9adf304b93f44754d4fdbe9ba1e7e825a8f92a4711414fd2bdf69122e928246e342d5a8ba77353de1a12357972e342d052ccbb3fe3a9683b95ec929dfae7)))
(b 121
(b 172
(b 174
(b 103
(k 0x8b14181c9d0f5552d26c969c644a823283c8dd36868a693097569aaa091202351a3e5a868819fe6f25d36a1)
(b 111
(k 0x40c3b9264795a508be4f88f3d08baac8427cee7e8f309c7745a4ec10734eacc206168ba4e24c9d81a3e07977a9e81cf44fa3f1d52de615c4d204510aea1244c104a289dd169b)
(k 0x4dd82a324256a160dea360a844b813d0a3d8f32f25d363ba425bb14b3)))
(b 186
(k 0x1352babcc149492a1e9aaa4912cc53e0e7ea6a26d254d4b38592229eaf1dc5b5651d49e1eb524a3ba4e82a5e9a9fac526a1368b15c935a8fe4f897a84285de7ea16775794626d4323d66f3)
(b 190
(b 78
(k 0x98b14df02364e85a855e60b544d8a144cb326d5f0d)
(k 0x2d5162f1135a92e59abc1fd5e4f95a5186e2b4c54848b5152e60b543bd2e9c862abcf32d71a5982d55ee342c62952972ceba314b35950b18a972a68a9b))
(k 0xaf0a9508fad538cf3121549e671a1e8f1e6b304b9095e869c620a7995c973fd2347d37450df818b2b153d414b54d8ee05b3babc9b25ca98684baa46317c7726c8b2d41dd6a85abdaa0b35aa2dc725))))
(b 160
(b 186
(k 0xe74f517314f311562a6b2f42c50879a3e9d4d56a73b044595e8ba16519e6b32ae51a9a97a4a85a6a578afc2d171c52f39c7d0b651a3cb143966a9)
(b 174
(k 0x1472748c91a065496a62ced174bc2af035a9ce59912628a140c8f14d528b0a18196b0712f8b9222cd1229b3d4d5432441dd3ac1286b35a839f372750d5545d233d4378c2458a648dea4ba4d531f)
(k 0x15d4949aa7e23f354f51d25c6f48e4eaa82be06a94760e77b5441e4a4bbd44d61679a4e83a0614394c94972ce3f0d)))
(b 186
k0
(b 163
(b 174
(k 0x16a9b056c7d26a92949f2cc3ce0e5691262966a3093548de5991262a5c1e713a0a52a6a6a59adc349124749f52d13135aba34b32168ea6d6a6282ea847123c65225528b)
(k 0x8682345e44abd751fca52b4b32a429b5d5d55f0d719068f8ef3541c2d60e25eaf19c8f11c4e4e6baa5e15aa91c4895d55e509ce870ad548d273a5dc71d))
(k 0x152af39d4926a8ec34c53cd2122d05057b14a902da46b539d5f0d9a89326cb121e34aa4970b546829ad46d439164d92e3fabe3ae3)))))
(b 186
k0
(b 157
(b 106
(b 111
(b 190
(k 0x51458d4f215a55d5d53f5451d4cd1b088c854e878fa2dc34fd21e399368b966538a95bd1726e1a21c8b26d4529e0ae3)
(k 0x8e86acc1cc8b26eaae32c4f52441c49b889ea9f86f21c9b48d140e27d48a2e87a0610fa1d1622514a72c63f25))
(b 103
(b 190
(k 0x12110b90a4ea2a3ad558d75544e70d587a2253a0ae312381a2e99a8a858fa14d45524b387c34fd)
(k 0x4350b27533544b148485bd505162fd10d87a06299ea73aea12e7d0a2c44fb0f40cb16a842eea8701cd5b0f6a9169708785d15c71d))
(k 0x38c8b95a7da1e79a44733f50b2742430f8890f4d53b8696214591a6c7f4447142dc67e9eac5)))
(k 0x1218e8ef115dad4b11525a82e5531f8e98af5))
(b 160
(b 156
(k 0x1fca92cd2324448df697a0ea1a2ea3c94276a9286c7cbd6b48a2e2a2a91dc693ecb931517919e715)
(k 0x7dc8cb111a54a6a3b9e68ba2208b54926b539d139196610ab51358fa4e91a86a945dfe97c54af))
(b 106
k0
(b 174
(b 196
(k 0x912359a6e94a83c3c54847aa52166a2250bfc54a9623a6a898ee508549a535909e6b50c65096a11ecd4e4a11ad1a1428f59847a34b327e42df)
(b 206
(k 0xa188a34a922cb3045b7e42a5a7a59a5f4d11a5d90e359166e9631d)
(k 0x1de230f59d4b44cfb534b31494869a45a5eaea629c92f1dcb39aa1d2933a6691613a1b924a122c7317d2fa68a14bcbb2766b69)))
(k 0x4e5119aaec5551d6fa0a4466b215a4b1))))))))))⟩,
⟨(b 172
(b 180
(b 102
(k 0x4ebcd2704deaa9d79a3e54ba462a1e489965d90a4c952d71767391248849eaa9ea870f163aaa76f35a85b61e93d553d494d139d8aaf)
(b 94
(k 0x3eaec811124da6ae71c4910b1ab532939965c936122af27576f3056abca9478f32bce7245363a4af5db141579a91d124d55a2f8af3a4f322c5f4d8799553742c9917d76bd)
(b 190
(k 0xae8babcd1f3fc8e33abc2f2af23996d52f2ba856d8aababc9f36c8e9b091275e68fa1e0dd522166726c931ed5e2b71747d3742d7abb)
(k 0x2acaf33d2738c2d55e79b551b12757a36679528f9ce8f0c55799e4e9d24c9525eaec5c9961d287ad4c93151e5e91747c9b11d0f2f55e24e912f50b47d7725))))
(b 144
(b 115
(k 0x1dc2b5e63ba5d174d49ba16b2a2e9accca584ea6d355652e4993e9e8ce2aa9b4f53527a9add4ef0f)
(b 106
(k 0xf3aaa673d32cc92451f45d0b44ccf2a4b5152628ee4896a53c9c5563aba972ae853b14992d4679e99f0f)
(k 0x1530f27c7f1dd0b45d3503bbcd5656a665ab24224a95ca4e8f864ab4c179887c956a85a2ecf)))
(b 132
(k 0xaf192136c52bcb57990248a6727047aa5335798ae70b59e93d5555e5d92e2ea9aabc6725d528ec3cc1)
(b 192
(k 0xbd46ce749d3559454874a6b0f465575e8fa970aaae4c92a5ce5aa3c33c67a36a1a4e772a4b93a6aa23687a74a9264911f52e274bd2a66abb1ae2a4d736c7f87acaa7)
(k 0x13a57d5d2747c57a369994e4eb9c912a4bd42c4955e3999e5e952262a95653d1f4a72652e11c972a66b0f)))))
(b 180
(b 102
(b 136
(k 0x43c25ea9215f6bb3cc910a2c3d52c139c2a61eb915787a325c9e64292229a10c4cad2648542d3a2870f1ec9149d1742d3f47c8b3ed5eb5)
(b 148
(k 0x2ed5eaebcc2bd1797922fb3fcc51451b55e0f236abc2b69291a758a25e6bb14b52ec874884c994a2a5e19d4517123abaa6a39324890efb04c90f451baec57a8e4592236ab5530f)
(k 0x6d2d41fe164887da44f34bc7f06d1fe17a12183fb8d162d545554a2a7f233cc893140c6992a58e62a16a19b45c98aaa9fc8b93a62a4652af)))
(b 179
(b 190
(b 115
(k 0xbb2bcff44d0b26c465766995a4da5c225927f0ad5aa7e44a164d89b42c7f44eea8b)
(k 0x2bc993241d2bb879ea08eaf32c9726c57aee16a9304749524292264a8215a4eb4c6b3549b32d1608ee3093389164c91a44922d526d5eb5))
(b 136
(k 0x29abb2c4b519caf09b2ed532523c7f25d55)
(b 148
(k 0x176992b42b3455d9fe89a2ea934cc921eb59a62ed22bd0a3a249d24847c9555514b6578a28dd4119d59535550935eb4d22b5)
(b 106
(k 0x65d1428ed5a2ca49749451c67a299651e4a3fad6aad048c9aa4b9222b9162ee4a18e58df547a2aab4d)
(k 0x18eaab247f1195e952aaa52974944669aaa8daa3849d654d0b55d9366587dc64b52f54343df68a09b49d657d928fecf)))))
(b 144
(b 106
(k 0x23a4ba16a3dd52923a7fd554d036bce1648d7a73923451fc3cd12a3a6e939fe58d618ba5e6282d5165e98a471135a98a5c97b7531e1f35)
(k 0x21ebd4a45a9fe2169ab4d7a62972549ae8b04d53656a530f42d195e9929710b549fe8ba1e137595aa46233235e8fecf))
(b 193
(k 0x5eba522a898e2e4974655121d2534cc715f35738baddc2766a48ad4d351de713)
(b 200
(b 88
(k 0x2a4fea299c51e1eacc954d4746798e8717ad310f5495a649e65ea5c32e8a929223f9b6a6a3a29936af)
(k 0xcb85aa4912d4f30b5579d26792e5f4e948d2928b1d31d5954c3c3a51e0cf47c3cbd2d4ce37857c3cb131d0e85887a3cb13550b4ba64d3))
(b 88
(k 0x69c4d0b4f428e9787d55591d21ab29339b631cd3a6823c8c5b36d5f4511b34cd526ccb15e5ea7b75878a2b553f5d4bd34e1735)
(k 0x19e9193e3cdb68ca9aac9d34505d97b45679d2499921234a5aa49d14db57a1c7f0a9748d511d5e64cd42f62679a7a879d22b3371f47f326ea3a6aa2ecd542e6a97)))))))
(b 176
(b 159
(b 179
(b 198
(k 0x29c19d7642853b0552db4a47322cbd099534935d97acf1125896a24d226a97aaf)
(k 0xb4d357ad32bca9159679d2519625396b2455f750975d99e58d27579d20c23594ebb2c4b531d59549a6247571ad514e57b65))
(b 102
(k 0x123454bca30bb54922123316095a262b7a1e815ab6c4a5ce30946628a9879b65a858a1eb52ed22af)
(k 0x57a44a90a331d7a4d9ea8b33c2eeba6aa9226f594bd492bd3dbab2a136cf36cbb126a4abe8a2c6af28ccf25e4a08eaf2ecbd27cdb1766d952589826796a304931ad7a87097b6d766797a7aa5eca99)))
(b 171
(b 190
(k 0x22d36bd35caf354515366ad241366b5e945565769c98e6a9831f09b5e9520c521dd55ee3)
(k 0xa2cf55ea734d25564928acaee8acf0bb4954e1595dc7c54ab2a3a9e8ae90af5892ebaa4a17d2bd1ab52a6c14bca895a5daa54edb0bd4d95aa895e5894624b4924b514f539719ab1d))
(b 147
(k 0x8f93260ac4c52e4a92b4a333c6795219e934ca4abb0995d952609225198aa719eab9b65397a9d9394ec8b4dce329d354f84cd94a722ca34d6621655d94edb09ab8d575c94e63abc22e8abd28ecf13)
(k 0xa2af59e51c2c14557aa6164882ee3e45bf4af38d7a62bd40a2b6d6b132e4c1314a333de71b1465a922099a39231379a466d98b27))))
(b 178
(b 144
(k 0x26b3f054b2d5e4996260b9c4895e5a94669a6a8dbcc28d6a6087f5e9a70b31413735629264b9a679879926975446717c9f1364b9463fb4d7a23d351512b8911fd3598a7aaadd55f0f)
(b 179
(k 0xb52c4d30bd9c9624baaa9a9165785ed447322d391ac8323ce934e8a5457535dab0f1265445592e69cd5455e9622a2a926444e8ab54bc8957a86f5)
(k 0x2f5cf1311ba2a721ab5113d2649b33d5e749165ed149734e1f4914557a6aa89e67e98a93a173b)))
(b 160
(k 0x2ed334524e12331494b12f4d30af5dc7e260c553d24bb5a51f34e2efb4d424aaf7d9ce97a169a889abca950d518fbd4539ce58a2e8f9254d54b5a85d9ea8faa294abdf66099f1b)
(b 156
(b 190
(k 0x4d95f4508b4d96a2af230d55792e639771f549830b314e716a4b84bae49947c9331c9f2ad455457a5d87f5b531355454bc3563ea8932569c697976a957c3d1b)
(k 0x127130fbbaa46a6a364fd3b45d0b0fba2c7d1b5264a71abd0f))
(k 0x22eb5539366397a69bec1535362a7e4c91a4893a12fa89f6c5234c123c2a58ac733e926997a2b35131cacaf4cb33e3f0f))))))),
(b 157
(b 179
(b 162
(b 103
(k 0x65aab2410f5198a9a39a7232bfcaf3f4989faa893a32c64fb1532258ea89f667962e5)
(k 0x162c915334a6ec128cb32e4fb13d728fa5194e5796e5c9566893a91091add92489a67f9ca8902b27758b95221cb212455e5599e59a4699))
(k 0x26b0f54b1c9111363abd1d3fcc90af5ca2efd08f3556e5c936389665785cd9d122cd3229ce5354fd54a2f19))
(b 95
(b 146
(k 0x46d1d0c798a2e31caf4d6268ea36a4c84485578994560a1e11a9d6398a68c644dd3b28d318ca729aa7a91854946c12e5578999f01)
(b 178
k0
(k 0x1e549869a28d9228b82cd3b5151363c36467eabc2767f86a7a4fa465895e47a2edb5044c5355153d55d4f0f10123cb327ca326d82245726298e0c236b5491314c72752311a90a1a93a464db455f19)))
(b 102
(b 176
(k 0x51c45cda4e9468955c5930455d17468ba429667909d68a2e478ba4295e56a442bce5108e50af6aa3495b393a409220e56dc9d0f4cc9d22e9ad5d3b34aa4405ca899a651982c5)
(k 0x152c55cd133051b45cb90e598a46fd4d4ff0c5579222e52746caf45db67fc14396420c5a8cc61e449a648a0b0115260922879a24ea466293626e9d3455f0d))
(b 193
(k 0x4dcd3395233ec729e4af0ab4e9015796e589a2c508f6d847a6d21515018ca1aa9)
(b 200
(k 0x18afd57956d302a5ca56c9e329ba4289c04d526c112b97f828e0327516329aa6e98a5292a42466269fa460a37fa6a68c9d134645895f23869f67d)
(k 0x98a7a8ba272129a639a63baa24dc64fd02a56e62cc61e90820592ad2e4c52747728e3301))))))
(b 121
(b 172
(b 162
(b 105
(k 0x8f55d0f246b31b47109f98aa4c558c2059e54a6327)
(k 0x9f2942268e9385354acc913147724ca1152aa886c9c774dce6a398a23f474ad374bcc52a5ca2632b51cc54de5aab0ef62ac69391a47d2748d120a6fd1c552af))
(b 161
(k 0x63aac4dd36ad2250b047a258e77acc25e8996a8a38a1aaf0a14b54547a2a9a896c2ca3a3d8354d2f2bd8ea9)
(k 0xb3434ab284c545cc125a2a55e9ea8a56a1a60966fd09f4da8a57823eab2746411b4b93abd176a96705)))
(b 179
(b 162
(b 103
(k 0x24577131b5b2295ab28ca9696c7422b1d4c4a644a5b2f16736a968ccec58d517fa1eaaa5b3529a47a16bdaee98847cb4655590b2ac98cb54b554a747)
(k 0x12491122608feb11847108d938e2ab2ccaf42c0ff775ac9234aa6c798285a5ea10cf2cd3e30922bb926508da938b32347148d5e89))
(k 0x2968b95660c35192dcb34550f0c186a3259a4697a2a15350c7535464af31d52ff12234855cbcc18b9174496685837aacb12bd52fd))
(b 186
(b 162
(k 0xad499bca122c8d274a51475494a9193a3f52346acc859fa91a4297a7aaf4c428f0b49d534ae3a919faab)
(k 0x85abc2a62a8699eaca465995e979472a51d4bc918cbfc1bd523b88d2a55e5691943566fd))
(b 193
(k 0x1b68cc9d174344d9521b6a12049f2355993c145550250952869de0f351316470104daad4254a2e9f99f0b)
(k 0x152fd485011fb0b4a5194ad1d4bc2a5494a5fe0a993a471545cd542dfa90a3a8782b61698cd51951c2b50246c8c7f0e597a5685a6a8aa434980a2d05)))))
(b 103
(b 161
(b 187
(k 0x12d0b5aeb2b98acea9aef1f2b52708f96aee9890e7293658c752941459d514e69b193f4157014b49b5c880cc4af5b5454b58f11)
(b 205
(k 0x8b4352d43c87c7453e5a4da1e95c444c60288a827e9358a9f71f)
(k 0x10b9aa9d2b1018e926578c78c9fa5ccb557085dee32b38b31c6027296263898c06571f038c04b9609669589aa5b0b4c52b6395b11)))
(b 162
(b 146
(k 0x12788a3ec14d4c71196097290a1a8798e7da1747028d830f969f630ea5b063e67a232f10baf85a329f62cf2742caa8f886c7d135448fa42fb455114b4d20fe494648fd652721b1142d3528cfb3b)
(k 0xab86a3e85abca34c4872448f95e2569149e5e34b069da26b5abe8594b1910b9aaa655a2a4b65f0f))
(b 160
(k 0x3eccd5ed55451518235a1a22e60cf54e4196257a8a59b6c1732786a3297a5647a2285a3ee532c1496dc9d0b45c872454e3f96665836cd32732c45dcab92cd1e6a823e2eb9434b332d5f2d)
(b 164
(k 0x53c5c8f2355728d154442e5362766947aba3f966a2a1a4f95e888c12049d2bd0b2ccb953b6c1a5174bcafab89b889970f)
(k 0x10d62816e699da3d1729d2d4be2a57b6cb931c1435c98e698b92d47d470b16398a609b651cee1a9782462eb92c4c124e2ae5)))))
(b 175
(b 91
(k 0x4b51f33c14f1996b049f344047ea32d69a2ab9979625388aa9c53a4e5ccb545264b143582fd1455395e889b68799658c144b543608394998ad25315544c636adcb51f5ca468896efb)
(b 79
(k 0x53966a52c4994452d086a66428c93d7e8a7829a288abc8794e889a634dfa7d8ef3f54ac1)
(k 0x3f5051fa4ea952304dc64db34ce52a84e95e6d2dcd220adb2bd134450b9b94a87a84fb091d25f696a32459b651a6e09b34ae43958efb42d0a6798214ac12bcb34ea1e99)))
(b 181
(b 91
(k 0x1f657cb447e027ea2a909f6899deb744499)
(b 79
(k 0x15a2430d43d11344ef4650b57b1cfd0fd4054e08531a27015795ac53fccf0aab1cff86a322aaaf809fab30a7455fe7e9de9da428ea2687a164d49595a7da9ccf4ee02b7)
(k 0xa7309a6a532c950a55ba24c7043c04ef25d8e99344202af97a168688a962db10d34abcd328cb7295f6c518a11aaf14e89a7a5bb14b12b6027e844c05664d99e9d)))
(b 187
(b 91
(b 159
(k 0x4053282a22c12dc4b6228da0a90a2a22ad3444e54ca7eb9)
(b 162
(k 0x1d4a714ca12949f2c42c54d2263eb6a4289b0630a2293a2ab91fe5890e8aa568795ab7)
(k 0x23ed38da2ab93051112d8ca2a88c9c49d6e5ca6e49e230511b51c8947d728c96e5396252496c650f2b5052c64eff)))
(k 0xd34cae4a5444c545449cd357c153718a6985098b19058ae5331f5795a52c045ae2a80a0a88bec5c9ca7e9025694e94aae3c844ae4798c9f68284b902b93ee22ff))
(k 0x31caf3f61a183114ac349031f3160216f2133e168d836caf9b9fb0d46d1144c8ca3669936958f30516796a428ca5618255962994acd133cc57285198a95a8ec12bc792c5a70118a679664dc2e769d)))))))⟩⟩,
⟨⟨(b 111
(b 163
(b 142
(k 0x29eaf11453936812944065a40906478f74254e71cc415147a15022e8ae528de93bb415e30a15365b9a42327bb8ce29f)
(b 162
(b 102
(k 0x1230cfaba130b5dd2712242c7cfb52c0ea46a5d3ca7aae998ab9869681)
(k 0xb71095b99e2fd2d42484a5a8145aeca30c65193a96a12061a7a251f4b484a9e1863e24d024745b4c8f82ec7d26224f60c27ca4cd2af2125f8859c48152d2745a9e9f))
(k 0x2164db8cbb4b48f3b4a70f7389b629c9336c93a6a9693e8b76b4c216af465c65d8af36d4e5bc2442a1267847cd429d7644ae4d34651606923cd4a71bc9334d6e1ee6b2e4a724d5ef9)))
(b 179
(b 166
(k 0x1ed4e852649f085a04f7328ba388ae3496ea915e5b823a15012bcb916d2d1bc9920d4e6c984490a1b24f64584faa44921469b5850d927b216ee9d1012bcd62150153972749b291)
(b 157
(b 98
(k 0x80aa499101549a44d1244e9164989a71)
(b 197
(k 0x1ed5e4794e80c545da6a57a8ef916e7d8e24e9dad304e9ecd269956519164094ee5)
(k 0x9398622e52ed413e4d31ca8aace80892b1cd47c88e9a874a746972dbd470d38082749a42be5760e293204851a5cb59)))
(b 172
(k 0x286e93b43a6ae54922c79aa29cd5a38a72dcd93a49d122af08f7296e57d0eeef927caba962878f5acb99d3471166a94f7772c050b)
(k 0xf9146a3afa6bd5754e5a48ae628ea7a5c0428741879f69293a8a94e7696b25a93847986ae8da8653cd54b1434594e4896f4780ba4db))))
(b 171
(b 67
(b 90
(k 0x13549be4af4950b364286b77c93b11111748b657bdc0d29b36502e1)
(b 106
(k 0x6c8de7c8d628a4c8b08445274690f7489165394517ca72449b22e227b)
(k 0x244de5bb840de9345956d3093488f6548e94d51119d09459b2bb04091552419b62d90918cab2944524c7b16d1624c5b1bcd94893aa7)))
(b 83
(k 0x27cf935bdc13e8b7b9b25d88b7ca4c23df2b74242f8de26d22338b638d4611ee94596ee10673ed525b91627c452e61251a1636c9f2e4a324493135eea7)
(b 91
(k 0x50dc253a3693274bf424d50af7ca227197e539c2f7)
(b 79
(k 0x109aba7cd32dcbf2e4d9028dcdd20a28b5c9b2a7)
(k 0x64abd3a3389341892519360933d972a912421459941ee28a4c84a74f6709aa249a4699364187b9ac9d459b2384c91477b9f27488aaf1a6a322c445f24f9116caa52671)))))
(b 167
(b 195
(k 0x1b27094e2fca79a9e40f6af2eca784a52769c225b093dce19a984395ef47)
(k 0x16b48e867da827698410a717bd1ca097672a121465bc45b2a91c6176f58897e45a52222919f6792034725a709b288a827a9caa9408d94b541474d309a94eed459766ca228e83970a0b23394c34f))
(b 195
(k 0x1034323a749f2ed42411323289f240909a18a73091696b85250af8a9c284bdc71)
(k 0x50d520f945c44c32351cad96e4294645a8f1b3dc05f6ca4e227685b3a50953840a6c7170a44488618da86a085164d13184505c25d9f31b50d27406234f))))))
(b 147
(b 122
(k 0xa529c2a4af2454f0143d1f45412e914d5ee53b95053d4e108f4882464636a4d9e3c90a11d40d42692e4a5192549ca52cd4f54b8f54048323d6e3dd154a503224252a93d8a3c046b44c8d5ef9)
(b 121
(b 142
(k 0x40bdd530f49d0148c6942c444f64292627e02fb)
(k 0xa912608142e6a4719d3e9285f9e49149cfb2a51f53c049722a33d1180a3a4b9ea26a4785a1a53b9423d014596e72834a853540c894b8549a48940d373ed5ef9))
(b 116
(b 134
(k 0xfb30c44a311e80ca5414d42fadcdb)
(k 0x252e33d44a55e8a9ee5196e2165bc8ca519e9153c04444348f2b74799e1ec8d06b4ea2a7ba247157be442d4d57847be52743d0d1e50b22e5215e8922cf929cdb28c7933deee5))
(b 112
(k 0x50a3d0111d7ca02a50fb70b6c11cde3d832a349d2549323c85091bd5f269548479ec6936512af)
(b 113
(b 106
(k 0x4dca51a453dca8788d23cd27da16a9101a5a6e7da1647836d6d033553734892892ce9b9f24c8f66ca3e28ea949cd54dc9947cd21299bc55f691)
(k 0x22d1925cf543cd928c6c91e7aa029136c539ea1524bc4d0f7c84ba450f12e697ba16e5))
(k 0x111))))))
(b 159
(b 91
(b 122
(k 0x25ae9385092bd1509774a06708e276a2a6f1268095b48dd22de76c8cab45686f902bc8d158081ca354323d83749daa7)
(b 142
(k 0x29abc994b4d32042695245a3c47b24a7)
(b 102
(k 0xe9234db4246f097c552d74a0284a068104ca3dd280b24ed12380a2a7ba12979b26d9dabf)
(k 0xca5d9025591e7692e6c9ac405d257a22928ca4b9562edb29310148cd324ca333cae6c8f92fcd934ccf4795615c8f1ec9322cab3dd766492e89))))
(b 163
k0
(b 95
(k 0xb94dc614fc712044bc815cc8c5ee1647a4ea3a4620a88a3e8f978e2c9)
(k 0x6da0429f0b88880abe3e7c9a44b5ea6c857a348126e5f23044686697a8a76d9c2858931ec6123423ca63091a249a55f0f21e11e6942cc2918e244a5ec9))))
(b 116
k0
(b 163
(k 0x9b23cc93549d404b127caf034a355e7087cc051f23d271e5a6b70e13e6ce84b2e88a3e13534be50128ce12beae0dee12da4ebe4979ba4ecb)
(b 103
(b 171
(b 122
(b 158
(k 0x1a4490c9479373545449a2a4e9ab110693891a3d90247aeea0a2a912d6b3a3615e391a4a1206aea389b59caf2468723)
(k 0x9311172a4a57ba49714d154341bdd23da1640c2422a7b5792674bd4e14152d))
(b 114
(k 0x29c8d3e45b2e4f50f95b9a4d90329bd1a8592e4a91e6a93aaf1aa4094e378f691)
(k 0x817c86f23c27622479c2af2050b3d8936c884a74a74fb24499aa3e4d557a120f73cb6cf92bc8f42d4e6cae40509a53a459ec378ca34a349524d5e409b2b7)))
(k 0xf6f597a3eaf49d1936409557906df37101424651455e409b32315e409c284976197098f96e69088b654f4091653a4e1b36f49e5e5bd0949e3ec9))
k0)))))),
(b 171
(b 172
(b 103
(k 0x12d2844b55ec750d0523c7498e85917a19aafb0ab6aa5e95897aaca329e628a9a301)
(k 0x50abc951e5232b4b50d51dcde3f92e5788bbed1e1a4fb4252f12f3f9833120284b454e91095c8d5345e1277a74286fb5590d13ac74855e22efb1434594248aa70953b5c2967f80a7a90a12c9))
(b 186
(b 166
(k 0x11753a8e9d04eb1c958b91680a5ea184c9b5938b13191c4c1bce955a026598e262919f46f5ad43578488ff3153b5ca19462998e659620e955a0cc798a2a6884eabc9142d4ea9)
(k 0x91c4d291d23695e16b8ba5ee94a50d489314bd4354bed1d4650b123749f6244c997982a3a7a35d1d13174ae2acd1c72a86489a253cbd5301))
(b 207
(b 102
(k 0x4a942d745c909ae9ea6a8b98297a026a95a7910151e268b982263471fd212854584a742a22a9f6371fc8772a6a1947f3ecad578faa9)
(b 88
(k 0x11508f8a95f053251942cef0af4f5a654a2b0913d69a1215256b95094d53d909aaf703ec8c9d51e628aa7a0a3314f5ee9a898cd52f28cfb4ad092b55301)
(k 0x2b4a348caf45c51c72609de9d07f3b9aa568f6c93443791e57880becfe6d946a9)))
(b 91
(k 0x1347d194550f7909528497491a5e7ba1254d0c3dd529f9f684a02690af97a024be1277a1aa38a8c050d2a42a55e4798280c65eed1)
(k 0x485290ad579091fd3a7dc8ca34d45554d2f0812ea8e3ca5ed70af10532348aa5a88cb950128d091fd02f70e584a8e9a81a44190bdd094d52f57946a9)))))
(b 187
(b 162
(b 125
(k 0xaa8953bdcb72a40638d8fa3ba848f428e249d52af096a2253939265b956548771540aa8948d2d938c2368ee631fd092a54e91)
(b 215
(k 0x236e52846134ca72652d2127d10a89a942e47d296ae12d42abc6ba94ab1f4b73095b230ab4c90a4495a54a76968e2c902bc6c8935692b285cc6c525571329cd72a65a91)
(b 185
(k 0x6baab5715591c45494eca932484aae429923e8bcc8e2254a7731)
(b 105
(k 0x3ecf70fb91abca5aa47113298a22c9)
(b 235
(b 188
(k 0x54c24c92aca52af23464a10af549226994a649c4476928ca2291a14226463e8a74894a6a87f6495252d5558d233ddf699)
(k 0xa54b43ee4688a266a92253d1396de44b6228ea320c3574452d29e47550ee389aa9183ba64d52a52d1c52343))
(k 0xaf1f41cb3d889fa85a0a7b464c914a3ea461f47f1c563489924455331))))))
(b 159
(b 91
(k 0x93d248aaca82a1223e227b29c53a2e74a4214f454861223e2331115b29094869296854c862343)
(k 0x2bc85969b75f395230a7728fa529a6e949c14eaf82853c84b184a5a12157a3e235522e6994a90a46579d214ec71f4a52a55f28e126d8db2be23312463e8e343))
(b 166
(k 0xa791e1c3a646ad465435d46b99248cfc7498eb6a872d1234fe629da5a246ad4b686102a745d2d74c841ec91344c7af891b6a331b)
(k 0xaf68c8434c29cd3304d52c69288a44a58d864ced1148ca746450d22549929a94f2d8abf443842b4c9136e3629c5953b4794e91a162babd35474cb90847aaca332d1129e2b05))))
(b 159
(b 91
(b 172
(k 0x14312750d1e8094ed715f3b91e9094ea9c8c93a2a8694ea1a42359ab17)
(b 186
(k 0x57e36b7a4ed74ad8f4fd131725796253a4e47877d0ebf2317274982a9a4e8dad60f76b56cc146e9e46cc149cb1255132a6bf17)
(k 0x2468bd0c75304f705d9191748cf79888ab9573424d2a7084c6dae86a26101afc6c98c4d8f435437b898b94db50d4142449515699329c9aa58a1a848fd4254f5f8b886d5429dfa848fb5f4564749)))
(b 195
(k 0x28d6a8a94a112573a55e29caf484c72c4a550e12d7)
(b 83
(k 0x4c55656afe610a7aaa9e40509434a7496bef71b61565194f315ab5c84a1624db688a56a9)
(k 0x14a6daa46d4ec893dcb50af34ae6a59ee5b946728ab444a35aa14ad10b3dd526b96a14634a14a98b94a13142a2c7d2652d1093f9b6132a35ab5d11028cf70b444db9da2eb5a86a9af9c523))))
(b 167
(b 125
(k 0x11b9da742bd42a91f4b53dd23)
(b 188
(k 0x25a90943170af3fb24d715ea948c968a157d3b48e02999179fc24f7)
(k 0xa91552152c2855e5695284b241861a63a1222a96c4d09afa4612d89c347295f214566a48d2d80de490952213772a53b50a2e15ea92647d2d4e343)))
(b 175
(b 166
(b 195
(k 0x58d253b4c56931c4dd3150d654c818e9b494c47f53c34294c25096a5892215e612454f2131698a1a6ba272d)
(k 0x29c2af314ed429095eb798f2d145a184292345afade63a431b25a2b68cdbd1b50d1148a7699852637374c5532ff3b29a88ccc59666bdd0d430d))
(b 164
(k 0x11648b04a71fc86c4c8d8e248a7f3d2aa58857cecdb4592216aaf2454f21)
(k 0x4c69a1429acb4c946626bf850a8d19608534af53a45ef0d0a1b961a47a66ab89136c994451929c5085cd2591489528ccb5824354d49e26294b52bc834ccb112753cb67afd)))
(b 157
(k 0x80a051357c9911b48513a48a19753126490a46728638cb451353a453b)
(b 162
(k 0x63d210993fb24b728d3d57d4f48c8144c90a866b99289a4451d7f48856a85929daa4c1)
(k 0x8988f3251957c488c2579930d44d11355528da46fd030cfe462a92213b90abcc93fa2289823db69dd0caf5498305))))))))⟩,
⟨(b 155
(b 95
(b 121
(b 117
(b 110
(k 0xab0dcf522d0b03bc7e269d04d117168ea168111f2ad0b269ea7f)
(k 0xe50ee72a1aa32446b2747b1bc7f31c8b2049b21c21a9d4fd0b3ba5a2870d4b50b0c497a9a88a0298a2b130fe3aa6e3ea2226a05569f))
(b 97
(k 0xef011ac7b22cc71bc8092e041164ee7f20d3eab21ca31013f95a4f827e02ad434d67a88ac441f67a96a6e9dc04db3bacc9089798f2d3e851e3f014452f4dd2d4eceeaf)
(k 0x15687cc42cdeb2d0452ad366f96721072ab425d5a3faae422be1af70b34f8fe3327aa4263a1a7f2b4713f55e8a816d3e578de7291a599d51f131859eaa4a1a8e9fd5701)))
(b 133
(k 0x80c34fb09f4e94e1f4a72ccfe08980d647ba024e9fc6d29c4fa924ec455ec715e8084ddcb214051553ae491)
(b 124
(k 0x7b9830d08d379824f922a72b4b9394af086a74ab29cfa6f844d3b4e9dd5e5697248c049b)
(k 0x29cc73ea74444b98b90a21a7f1014e8da4494e8789fc850d3f90b43d0d40622c77b9fa48abcd312145d114bc915c9564e962db))))
(b 91
(b 112
(k 0x374af2c4a713e224812754e8b9f72132c81837a25174f54e588ee7d897954c93ed3f15081a255e1b9169d8eeb18fe439f62628f9dcdf224ab4ecfb4f82ae06b1a25434ec813ed4f01)
(b 117
(k 0x64c550d4041f7159793e34a9cb92c4f7)
(k 0x80cbd9e29dae7b9624f94227490a9cfd4b4f54045f2c4d33ed5e8bb2c1a59612f3dcfb3758834a7c9734d568bb248084055e8943dee26ccf47ce93dc892bd174b59608955b6ccf32cfb45dbab9)))
(b 99
(b 121
(b 167
(k 0x8140c592b5130ba43996349ca40d2452d3e87c44aba5f2d12d45deb3b)
(b 175
(k 0x446c690add0d4b4d322a96a22459fa86b2ce5)
(k 0xb1cbd071a413aaf65a2255982103b19be56c7d3b44cf55b89d2b408e536593eb73cd5c136af4ea5e6995a3593e0ef15404815b84f965821156ba764940cad4bc790ad4f9828fa059737)))
(b 133
(k 0x2ad012cca727c8b25c1fd4eb92c42ad1213759c462a9995e8796227dea14e8980adc396ce3d84556e7d4492d8b93e8f872c8490a1a7b3d51511524c7c9f50e6e121aba5aaf2dd15444d2cb)
(k 0x34ce903dc450f4eabca30892b53acb404b12ccc142c852024065e58a2a29cdf4562e07f9796257c8429e168b93e29c79274fa39c542bd3a8589dc2c9d3494e23eaf1a49f55c0606b7)))
(b 97
(b 112
(k 0x8fc54f5474af206438d22c9b6839bea732c3b82ce06773e8c245827e06659f4731a44be261ec771bc7d19d49819aeaf2989ac4d110a3e1cd3034854f01)
(k 0x33e0237abc691f4f51ca6b83fa9d110aba4a666bc050d4b4f541cdf101818fe7d57b1cdb2061377bc352107d97a6ea3a230167acc4f9d2c1))
(b 133
(k 0xa5a9cc71a44de221319bc851553a0232d112dd0106d98a2a818fe468f6a73eae49f)
(k 0x80b7d6f033a4db101679361be5b9b4af8b84856eab34c9b33c4c60286abccb81ae4953043e8157375796669ae4c128e02639b6156679375796eb942cc730642f7))))))
(b 159
(b 91
(b 112
(k 0x12f609971527657bd42bd72b1037568a63f90e3b93b4f963012021d2812acfd4fd5d454a613e80a050a29a57d141bdd257c841ad21559fb0156a2ea7)
(b 117
(k 0x379cb19053cbc9980a2e4d90ecf2768aa024194a67936256339472f2651753ba4b9)
(k 0x207235394696b3cd725ca2a1a96a0252832ab54e7a9fa3e9a6af2c4035a2c6f4da5a80b3c117151c536d734cdd3f4b13dd962ac8086f26cd3559fa9fa24b1394918de45b2c4d9ee7eb749957ae4db)))
(k 0x3943ca02af25cdb1014bd0a5cb3cc125e60827c97a3f013eacc9b6798e07f4361e97a3e2433f4be76c758c539a2398e244ae55ef7101080c2cfe44b1d5e4b99e4047f5996210a7d31c7f2bd4ed7))
(b 99
(b 163
(b 167
(k 0x8ac7d5a57a7e27c4293a65837c7d12af22c2755ead4fe420af99c7cab4ee02c929cb30854fcb137cad90856a5c37a9d3f2c47727e3c90a59a7e2a14955a15574ed63166ad80adce3)
(b 112
(b 174
(k 0x8fc04dd08544a7e348baa725d17117649be449bacb01f49259cdcee8ba7e6f89b91c811a5129f)
(k 0x41c55c1bc864093a8945d4e6fc840fe899880de8d448c6af0f2a74dcb34e834abc9f37cad2ae99a5610a4527e6e5252155d315a54b54d4d8fa255701))
(b 121
(k 0x7d4dd115352f4eabc0e53a348492b48144c040f6d32b5010deb14ea7e25cb18a916cb)
(k 0x32c47d128b8c62ea87a740f6974ec8423eab448f30163abca3454b9081435155c93e589a28893adb026f0d4eabe222ad4e9f9720d298abe028a880a748fc550f4fd0d29d96d7))))
(b 121
(b 193
(k 0x7f1dd1513f0117f8bcb57b0fea69b73f)
(k 0x13f04ccce8b17475a7405831e48ba224ca7f2f09997a3e988f2c1a049aa2eb2a92aba23131218b887cc455d0c891a6925683d5213f9beaf0fec12b5320adabdad452b2564816faea56cce3f77))
(k 0x405174ed1b053ceda25b9664288b2dcf54ed2d2162edb)))
k0))),
⟨(b 96
(b 74
(b 159
(k 0x18d0b54985a9c55f48d5f454e4e9434c715f3a4b977a462e343859572d27a50ce94b4b9afa16a498f15)
(b 167
(k 0x2853531cb6a0a0c949abd1977a2e90a1286a3b45394a5ac284a82a4a5e90c544d6beb89928b843e8ea950d4f52d2f45dfe84a432d)
(b 161
(k 0xb6c744d61e72acb3945cc711da3a4697a6eb6a2f45074b955b45d6d87cb443cc154a12af92d8b9cf15)
(k 0xa2c7d2d39d4926e15ea1d149a9d31587a32919cf0528a90b1a8da8296a7a2bf3d1459ed0d495b62a1cb2146c1d35f585639ec563e514e94b44568a74ab34387a3309))))
(b 53
(b 159
(k 0x2be5acf49712d558f685926409fce92cca2a2eaeada74a429f)
(b 167
(k 0x285154d45e66a0a177aac811ecff2d515210ae4988694244bbd0f55a0aaf064b3d0f1cd094368a908a2a14a1574934862a9f)
(b 171
(k 0x2beb516a679528b840ad54745c695592e2a62aff4f43f98e7491f4f537578a3abf0d51515a1c244dc791a53f05)
(k 0x89c5cb55254352d2d02861a99d0dca16b3d8a8a2abce515572c853d55d2d09f9ea5b158bc2421aaf4551d8fa8699a5e96872ce5235752d3bd1573bfd05))))
(b 67
(k 0x7b9e92e5f10f749725091725b0b55d093bb943050f1a556509173edde0ff55cb521859fcb314555a425a88faadf673a5a1457dd055785855d150f484974f5571fe34a7b2d77a0aaf)
(k 0x3895cc755a7a86a42af1fccf4149c99e82a7a908ab4250542eba2fa7c424fb74a6a448d20a98f9cd3742c895089ebbd2715))))
(b 120
(k 0x152809bc2172d3ed567f424216a99683b9de32a02ab14c893fb253d17c3d886a627f3bc4b4ff0b508ca3b9f60ab80cc52342d214492a43cfb40465484e745c73a432324273bbd1aaf)
(b 162
(b 60
(b 106
(k 0xa3a76e7149a392673a24ab089989ce87aa43f9574495a3c9273710f50926c524677a769ba927e956fb)
(k 0x2263e64a1e7d872a34893b92654966ab0a9645fe12fbaa8e9184a3226e8939d0f2a59251d0f39cc90ee84ab298cddca9f))
(b 78
(b 106
(k 0x1d489314ab27c8d0dc79147449ce348859b98a45)
(k 0x4dd2287a3221f474dcc5244737288fa4c6f4256aa332443d6a34a6e37837ad6128f86913a44ab29caba49c7c8d72aac43d927d8d22f9224dc6f147ae8df1f5650f7289b9125ac7d2f3ee129f))
(b 72
(k 0x74a4469324de25aaa338e6ab084aad6a64acc16b40c3c895a82dc34894bdca1ca5b4247f244793ecde9f)
(k 0xfb4353d33cb32d446926c687b24d219e89ee052d4dd23435213453137abd152ae5aa1aa39f651591615752bd195c490cf4e5564de9f))))
(b 168
(b 106
(k 0x4ad12ef44c38bed090fb96a5292aba4bd0c37966aaa4a84d7c42c7f47dde7f91a878516be6f495f616d559cb1751cb53ec9bc3e1277)
(b 78
(k 0xe6ab28c6f091378c95b5572d36c28e2e23e7f235565ca2649a16e5045608be33c6f3fcfb6d8c17285162f6d576129f)
(k 0x455599e4b9fc6f03fc24931bd425cb942eae5509266d9f65b6129f22e7d89f2d4b90b584a268aa86be216a12d45752684a7e865f)))
(b 174
(b 78
(k 0x1be12a107294e126091aab17c933ec21f314bcc1729225aa7a7da72a30737d92297aea8599272835d0d6d42ce91634c6fab6a16ae94e129f)
(k 0x50b9612970dc672d47324c5f4742a5fe7d8e674874cf5655d50b57d5d84a7cdb))
k0))))),
(b 162
(b 86
(b 181
(k 0x5ba12a6bec471fc4c5f684a2a5f48484c64359625b9264c95ac908d4f932518392355a44cbc16d32b3)
(b 166
(k 0x5b946689bce55e47f07c910a4ac5220a9da6625f5198eaea4315)
(b 171
(k 0x5b1bd5310b89cd505454176624c8da3a922469022c5ca68cbcb3)
(k 0x13b7d95290ad5154d44d6428989f2cd152a50b8fa561df1f454a942e5ec90898fa169b84655197a425b4f9f65a95a5495958926e5))))
(b 111
(b 98
(k 0x1c40732d9ad02b324c911dc728e62f839c8d1187a3427a8a97c6b556463aa22fb0779e8e61226f35962338a9cc4b18ac24a9)
(k 0x84a448d2dc15c6b2659e46a3e23a429302fa651924ceea32a40b6734c952b3))
(b 121
(b 98
(k 0x162e597aaf134552b08d348468be5b45509448e6488fe54c7ce722a848e70f0d659912112409dc6524499678359e48946c8c26a7767966548fe113471fe130b)
(k 0x3fa04b333c6f31c892b4a92dca1057568fe5483bc8c7f2a4d21caa92c63e08ea92c51a93))
(b 110
k0
(b 146
(b 98
(k 0x4e55d4d54702fcbcb69ad35711fd1104697e469a82fa347133c7f97a1467867c6511454be358429348d2546b2a8ff3b11148dce7d88a94c6b9789c9dd9e730aac455951ca64c511398d63fc24a9)
(k 0x17e46cf2a47f28484884cdd229d94249849a14a13f952b1))
(k 0x43d373badc0ae379de127d99e468cea31fc0b67391a2a0ab232347106b4c8e2a3cbe322041b534d14dc7126ea6a8aa18e71584a7c4f6129b8aeaa8fe7ea5ab1))))))
(b 166
(b 120
(k 0x394b125c1d5ca58942874443488739542469527f)
(b 108
(k 0x1ca8727c729fc4de2a918fe969dca30e54893e3f9fa8da16a107f408979dc4d50d220fba1a5dcab9)
(b 96
(b 174
(k 0x889dc6d5b55f2442266ebea5e48a22b928d0f0a38792290a22e906142cde889221cd3ea1)
(k 0x37ae4a127c1bcee72c3c285a27da1e9fa472d46448d0a0d7235c94287c3427c6fa189f48e3288a5a1bd3f344b5748ff21))
(k 0xaca7d2d3a477087a3522919324b8c6438a1a1d5d4f49f51c5413e918c9662454287a8e519730d))))
(b 159
(b 146
(k 0x48e8686a529f1acb931d213a450dd242a765ca3e8985c9263090b234be2a9b12324cfd1d5478698e878ee25c6d2455f3123bc8e2ab1)
(k 0x9f48d0cef15434c71534462a6393b24c4f18497544c725a378feb90734f8d6308ae3fa16469b09b27e2a0bf2321c6f4294605f46c8cfd444136469ba3685a7d2612651cb5d2b5))
(b 160
(k 0x3bac59315434e5)
(b 164
(k 0x2dcb32c4123a19bc678a9a25a8a29bd212d63aaea6c20c778790b6496248c775a9111dc57e1e5a9933521415d0a34c8d369f)
(k 0x91d1c4ed6aa388959e468cc7d1311ab3a8e489326492e50a530f0874549f87a221435d042c566a508fe9f5344553658cb59224ca35349093697a7c978c8c92d4b125c4da6a90a7dcb0b))))))⟩⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker3 : ((((ClosedState 279 (0x20002300080000000000000000000000000000, 0x400000000000000000000000008880884a9c8000000000000000000000000000000000) ∧
ClosedState 279 (0x80000020002300080000000000000000000000000000, 0x400000000000000000000000000080084a9c8000000000000000000000000000000000)) ∧
(ClosedState 279 (0x20002300004000000000000000000000000000, 0x40000000000000000000000000800108429c8001088000000000000000000000000000) ∧
ClosedState 279 (0x20002301000000000000000000000000000000, 0x40000000000000000000000000800108ca9c8000880000000000000000000000000000))) ∧
((ClosedState 279 (0x80000020002300000008000000000000000000000000, 0x40000000000000000000000000000008429c8000080000000000000000000000000000) ∧
ClosedState 279 (0x400020100300008000000000000000000000000000, 0x4000000000000000000000000000000442cc8008880080000000000000000000000000)) ∧
(ClosedState 279 (0x18020002300000000000000000000000000000000, 0x40000000000000000000000000800808ca9c8000080000000000000000000000000000) ∧
ClosedState 279 (0x820002300000000000000000000000000000000, 0x40000000000000000000000000000000429c8000880008880000000000000000000000)))) ∧
(((ClosedState 279 (0x820002300080000000000000000000000000000, 0x40000000000000000000000000000000429c8000800000800000000000000000000000) ∧
ClosedState 279 (0x40000020100300000000000000000000000000000000, 0x4000000000000000000000000000440446cc8044000000000000000000000000000000)) ∧
(ClosedState 279 (0x40820002300000000800000000000000000000000, 0x40000000000000000000000000000000429c8000000000000000000000000000000000) ∧
ClosedState 279 (0x40020100300000000000000000000000000000000, 0x4000000000000000000000000000492452cc8000000000000000000000000000000000))) ∧
((ClosedState 279 (0x20500300080000800000000000000000000000, 0x40000000000000000000000000000804428e8008000000000000000000000000000000) ∧
ClosedState 279 (0xc0020500300000000000000000000000000000000, 0x40000000000000000000000000000004428c8000000000000000000000000000000000)) ∧
(ClosedState 279 (0x810020002300000000000000000000000000000000, 0x40000000000000000000000000800888ca9c8000080000000000000000000000000000) ∧
(ClosedState 279 (0x400020100300800000000000000000000000000000, 0x4000000000000000000000000000000442cc8008080080000000000000000000000000) ∧
ClosedState 279 (0x400020100308000000000000000000000000000000, 0x4000000000000000000000000000000442cc8000080080000000000000000000000000)))))) :=
⟨⟨⟨⟨(b 179
(b 111
(b 157
(b 180
(b 85
(k 0x8caecd32cc8895e3f9a684a024c966471119b9a6aba028aa3259a7f4309929a7e8da02e1)
(k 0x8f349542a8a2912ec4d89b3a4bb13f192aa02812644ca32349d2578b71fc4d244994f99450d1e23cd340526458499a53ead))
(b 162
(k 0xb5cf454adf3b09984953330ad84953430654c946a89522a4998d91e499092a55b49212b3a36263094f55924cb3ab9c335)
(k 0x4754907f84a7f353a49346492a2284a32424b17ec6c2be1254966478849666b7e9da7496e1d2e52bd434267e267592dced3853f27c06572aa45535a7a4c96676d5e6b15)))
(b 162
(b 177
(k 0xa92cc2ab0d3fc24ed57c3a529499c2598fe143444ff4d57cc384d24a5a8e9da2207f37ddc9184c8434dd2abaee7f97e1db7757e12aacd44291e5190245922166612146b4c95a46526fd)
(b 207
(b 105
(k 0x23c851c4870e4a308176830aa4d22e85b3a4fd06172cd503444e293)
(k 0x99184a12152123ce91345265217a06919fa42a4c174fe128aa7c89a15471499dc1c4391848b2a5024190e4282d986614c994425023f926bb))
(b 197
(k 0x49c34772cd2123c3893491019c5e7f4c946498e224d525d9025d042693871c952888284727f3ba9624d768512638891a4dda9a8c290a12ad)
(b 217
(b 57
(k 0x2446548428c93909670d2ed2d09128667672b43b6565994387)
(k 0x1b9fc2a4aa4295a5daef330509a48a488ca4c849bf51d51cb742d2c195322a50a2a8e23b9225084c9fcb37e95a28ca938c452fc990bb4b50a2a8ba93a4e1c24d52389da77ace4b5972b5211969661))
(k 0x61aee852a430cca3f8ee4995e0772a90b673a511509525d84f9fca328461e569aab29326dfcad)))))
(b 142
(b 177
(k 0x2c4614289aff27ef92652119455141a19426ca32749b68888ad04b1a4842ddc9190c241be42589a6ae849ac56d3fa2a5051e11eab28cb11da90a4e5afd)
(b 168
(b 197
(k 0x136812a52106c9fd32438e224d52418ee409754b28259a9649952a9a7e7e858a4461135412bb11848af1bd3706f57dde4285)
(k 0xa5a7e852a452eceb1a7ea9a84216cf934844d1212a4912a8ca59ced1bcaf4649faccfd16657c850a1213f902932cc1fd2637a849b6b))
(k 0x42c0c3fbf49950c613e426d0a88876cb53581a8607f4c90b3f24612e310a7e952479328181dd574910eb13f4b70a1c4557a4a6c9f84c545046f23d368ca2a072852860613ed964c428fe41d0e1321)))
(b 152
(b 134
(k 0x109195133fd2d185113e4fd23cad0733fcd67ec5430891264933991d1fcc3a1a5b0d0fd47a7a4f858d749f84a5b1b)
(k 0x10b214552d22a9f2c4ef38d0d474872843f9362127f115422dacc84a363f4a18a823a9ba1a161ac308dc24ad3e50a749267f93e81a1a2130d4b5353f5151fa26c6d42d3))
(b 112
(k 0x484db3a454837c84bb1fdb28e8a169bf42861a8a91e779a60a945aecaf1fc3be6aa1a3e42f902bd0aa12ee864f842d0c9f908d321c9f1fcaf2863709)
(k 0x3bd432ec8f55d392c535514e3047dddf27fa6e4f8ff4d4479365dbe5cb2124a7f889cd4fd1fe94a23217c9a71b))))))
(b 103
(b 162
(b 146
(k 0x6b1cac43fa3c8b21c9f4b4ad0af56a1a6c9627ea4cbb)
(b 121
(k 0x11e95a356f194498c27109f8a91e569faa111a39874cb51e40891a4d5a7e84191e8d2043928ccb57)
(k 0x2dc58c8ce94d41852f3dc4c70f1b3990291bfc96888c24873fca14d48f98830f4988a43091c5198a8ab886328bb2b4d646af)))
(b 157
(k 0x1877f9371b324e51928ca6e157329a4bb325ca8d9ff211877f8d29a99215e6b09b9ab9426aaf35936c92deaf15)
(b 177
(k 0xb37ea1a58976db26d3705762315709fa22a87284b1484fd5b834aacff090fd2627eb870e5256724d473896e1c22495542ff)
(b 168
(k 0x444e6ff1231670e128729fae12dd43431c56f0a5a85c2b3aeeb5a467683f686e12dd233b6de61)
(k 0x2132d0fd8896e09b54eaee14452f4de12769ff211663088f049184a6509b7094b450ad6ff709f22ae56943093f56f15)))))
(b 95
(b 92
(k 0x13790be4e53dd1938c728a126d4370a268d8535c323475db0d4bc64a26578d2489db01)
(b 82
(b 162
(k 0x43477284830771765673073509ee0e8b2419a457a442a28f298444a3978a4ee868978e6af3bc444ee8f28d42c9)
(k 0x4844ee9690850b24d376c355744d1b11b69a4648bf52f0838698e4da4a99a22aba42978918dc2424521848d22c9faf7))
(b 72
(b 157
(k 0x455227e8b28de1d374d5211358485d1a62a7e87780a375709171a2b3f)
(k 0x4542ce970d46d2f44c9b24625f99123abd24c73f62a23ab1444618689f2bce590831a45118dc2413f8e89f4d8cb158482cd4d39d0e1a909de8d91eed12f5895e238c959884c8c91325db01))
(k 0x9b4fd4b1a48aa4280a1a8d857c050946d0db3a845911552cdb8491e91a267c832abc8323c7780a36779ef5705cc8cc94fc8f5995752c869368e91f23136c940542ed))))
(b 71
(b 207
(b 162
(b 99
(k 0x40c2ddfa61b4d113a48f24c5adfa88a6a3fb2414d1a3f874c852656b949a9ca39a4261c24499fb23)
(k 0x8d832b1c775748a91e389863dcb714ce132d2416e65989cb2146a46af0e224c532dc6723d5d0f732a1296c851a5d90a8da7cfd084a32b739523469213f53548ced49986ad))
(b 160
(k 0x23d214b51b2ec23cc24997646a5aad12d30a225b8b7908fe34e3672926a1)
(b 166
(k 0x12370a6b3315e0af35bde924f96e5d82b5ee6b26e6b1515f4d62aa6aceb8ababbc6c18ef758cca177a1b85369695a5da3721)
(k 0x137889da70c8429ae38a9f288850936e1365251fc93444c93e64277c0d1b03b66ad3464af3955d8aa227c827dc256c54ab06b8a95a89b9642f7))))
(b 67
k0
(b 191
(k 0x88c84426931b0ad2ae42f70e14887bc85135596e1c6f740d0d569645b9213b61a9a986749ca3b461dc30952e861c3090ed7fcd55d48636a1)
(k 0xc3a44ab26cad038bbe2217572b0e7180d0c569c2c39fe76c6cb7))))
(b 191
(b 63
(k 0x1150769351b4bdfe7b8a13b52d38d2f3dc3869b1b84d241daff426365bcd43862a409567b84a90a56bdca172a3721)
(b 112
(k 0x23c8aa54b943457a7e869a69a8a1abc9f386428d01ddc27cc54b5c351a8d92aa1)
(k 0x951ad3f13465234204956c9d2468951b48d50a42ed0ab27ca346d8726a7e1364d04d21488ca21a90dbc29315849ef57468391546f1441ec9a289b4450a4c5612a89da7f8fe7c826d261a3ba3542e1)))
(k 0x242e5569c23f96e76a5e2d03b4ca86afd2a409b6729c224c958d95425566404ef2165e2024aa8cfd2c63655bfc4865ea19de0a338a4c7f8087eb84f93b63691))))))
(b 163
(b 87
(b 162
(b 116
(k 0x5ab4c16b21698ee3992264a4647a8c8d4247f11e9096e849225a9ee22a8f48e6a9f296988abc85498a8929588d7783fb24484af091ce46af)
(b 106
(k 0x39c8d1ae344c8b42455d1671a5f3112b64a5e16b7f4bd5784c4498aae8ca96aaa9288a1211cc51a51721)
(k 0x2228ca7c4b5b256834a23574ad3e71b244f848d0249d5c73104911a516485f2d321c95a5a49a9eaba9251838ab55753c751a516719f2b5)))
(b 144
(b 142
(b 166
(k 0x25d192ad6d3644664250a7cc71378aa2229ac222b3748d674ad2f90a0aaf)
(k 0x1351372d67f1d2bc3fe7e9bc5476c8c244af9781167f674dd365a93f1913e4d84dd428f2049f48da648c692148f3dc7bcdd5e0eaaf464853656b21))
(b 172
(k 0x3266f212320abc86f7374bc2d642aea7a9accd5f094742af154b66a2673758d5143656146b50ab3266e94a56af53642d9)
(k 0x27ef95792e55a5e4fa32a6c84484d33666e64a3297c743fe7e8cc54292adabe66266af9b9b20d98e93e9acdd679fc2416d4792f293254d2d4a33647f908978e8a184a1aed)))
(b 180
(b 158
(k 0x5b9428f3647f2ec1fd6e48aac973842852e116b9444b53851e64a32559769b05ba3dc2498bbcac8aa125baaf378886944d3f065558ea3491ab1cddeeaf)
(k 0x1a66a56a9a4b96e509fa8b136e15251d454bb2bd093647095e2d4ab014e6f1584abc8f28db245c4408f9496eed69a12bf))
(k 0x14d369cb84f12ecd30a49cd36768ab099abd5709284fd4f4ed3be224d4d95fc34f90f94fd33365094c52f4d5ee92a0a0af46d2535709fa0af84d25354bc579360396cabcc784a5f373f62315))))
(b 157
(b 191
(k 0x11a494d5330e14753f71a530d4955144d1131d3955c4d5a68498e70a325f95e9882455f09474ed13547be457aa2498de4fa32e12ed6b21)
(k 0x849cd1329290a023c83251aa5936326426999a7f574bc22abfa5921489927fa323c90289b1452e029a884c04e30f93850a8093e49c866638c71a6a812bd099fa32b5))
(b 207
(b 162
(k 0x2928ad2c2065b211494c4d256c243a926619fa4f8b23c8bb4b4792856a56c4c1c823e42af0939689aa12d446ab4813487cadc90c24733cc8d2f)
(b 142
(k 0x11a4dc54b53e41bd2e84a2210a9326c9f5ac844851927d23698e6115a6cdd212155e1159babd3f1e51984884934a124c136399ba156ae3)
(k 0x7e857a3c8334ca17c9490af90be4b327d3536d053f62ab73bce312d91864b8cf92fc9b26a3f8814b9b67e88b5bb4e42ed)))
(b 187
(k 0x70c644b5474789321123014cd3f3bd151c280a2a9fa422328aa42e111e5d8ef0148888c544251970a0264b8c8b50936c5)
(b 77
(b 53
(k 0x404a8a1ac384f70f6b80cac5ee42242b5809da89d1ca13156704d65ae171850b84ed8685ab8465434bb90cdc698926296e6485bc850909f71a1aed5a97f3f)
(k 0x5aa84f92124ad2113f091cd6a628d2e344c90890cb50d4dcf922c8f27d355a8923498a89bb469e42a59428498a143154b48ac84bb9ba27110b5c3a2701))
(b 57
(b 191
(k 0x2d6425bc444f519718a12dcb590b0ee15fd09096a861a9c896b66427cafeed)
(k 0x1db2b12d50a7ebfc8d092024da42849c29f9dac5038e7ee14acb79e87ca66b74b5234fc42b864210d4072f2b4fdda099a4e7b1109386bb6feb5))
(b 112
(k 0x39a85b30d2fcf9405233bd3f)
(k 0x71a42d93e42d642142af28cfe5991b014fc485b2789a6808b325c16a6f6ca4c9b969f2ed1365090a4ba426289b9377188a9a26df209b9fa4679534c52bc232932cd214cd0a32ad5c6e1))))))))
(b 162
(b 146
(k 0x29250abc388ee9f2648f0fea32c4bb1097b9c23fc84a9)
(k 0x244ff32489a36968aac451d485fe8f0bf4d69643a422a9931509f848af909765b91e548aba7c46cfea10f5a691e30902892dcbb9ac8c91a327a9fe848710eaa1264bb24d5ec3))
(b 161
(k 0x72c452d2928e9e2589ea23d4996c6cbb04254b72a3b112fd124b91e96c84224af30e1223d2d4fd0929a9a91e96a7ea4c6dc2e3)
(b 166
(k 0x9fb85113dcb726a889daf507f579ca6193ee30154feaf25d125da2270a7e5bc845097215f49afa42638abcdd239aa331b)
(k 0x7898711454b7057c84489da9b32438d2264a24772ed878aa36f709abdcc38a857c85111dd1b70a5a7897705)))))),
(b 142
(b 144
(b 166
(b 181
(k 0x9f07f5888690a8490b647731cae93f110a6d0d628c9cc1131199ac290a92af)
(k 0x39dc4e910cb316a3998e82a427f0723a96abf855bfcb5099dfce690abd13031154f88a9ed455755b57a5a598fe25ac927c47e66af19d560fea1224365129f47d6b11))
(b 161
(k 0x4d49b4151b0aec3d369c912505612a4e946e5b674fd110a6c3e0a12d9abbcc38c896b0ca9bbd3188cbd15)
(b 111
(b 180
(k 0x247431a5363fbe44fa33051d41149f55d128f8eb03137499325193e7485f27e32f7)
(k 0x7f09aa1e9b8289aa3c7f264b330df23a81a6869b284a32247586d9d0310a4f8ea449267784fa24758188ca8cc340d354fdef3d))
(b 121
(k 0x9b2bc89484b326ab391290a3d0d01e647572253d4d9525988f90be42aece908b69fa2af7)
(b 126
(k 0x8a9870f4348c89f90c0c2bc9f9ba4630c679e88f48e4305)
(b 106
(k 0x73234b3435214c41a606afc652f455114142250db3a42818ea9f90d4853f7ba5f37161505f24860a88a1b23091ab4d23a8394a88f1fd52286f94f4f7484ef48d331d41ccbd1b0f)
(k 0x1034753d27d3f07234a6e4988c942c33bece54a4297c3c4b66aa18f99ea3323)))))))
(b 95
(b 111
(b 159
(k 0x1dc9320c890e944994c946c22a3e484d3a1a36852c48f11e558a1b6d62239664f9463f9d4f7)
(k 0x1758386a369b3f5053dc754548aa2230a46969de8d95e2870d3fc244d926419464493e4786c9851b50cf755cff21))
(b 121
(k 0x57a247726cfb3f42232f225f6869ee730ee0ee6d1d4597d9421ae1a7baac50c753f53f416424bc75164897d9ee8f)
(b 181
(k 0x1de9b1ca82c84bdacec996690a36a1c3515145ab8286f661869de90949435214494936637090b14998e6c8c24491e0d7491948923d1b3655efb)
(k 0x1f6d3424435f28aa5edb394395093f642485de82855e2aa1c270eaf8d3426367b9a461e0a96861cd636a371584a7e7b91326cdb3941b37f44a868dc24d34861b37))))
(b 158
(b 180
(k 0xdeb52ccc725ce509ae359243d373952d40d3f13f9bcd43dc8d5e8f20c0af5791837abcb35a8889bd5711d794a49772a0650535445374fd0348d1e9b)
(b 168
(k 0x10921cb730c972cc29aa15997c888bee531c2131139850934972247f1ecbe157111ccee82926af2fe37855d75351ecfe618a09bd052d4c310a469263f912ab578a124dca9b)
(b 186
(k 0x74c6c2ce3623f41584e97da268f11e4396a9a966535357fa3eb0a0cb09673eea241830a3e828ca1e7488f9cc6959d9110f46d04e9ab8ad9a6369b)
(k 0xf639abd4919c5f5742daab88a0aa0a6a7f21e948e61162274a3ce5061a6e7a1f6ff43d1e5450f3ed5ec7))))
(b 172
(b 90
(k 0x2dea2a5a87bfd3732492a6e91a1e729df2144c1851a44b0e0eb615a856efe456496d58ca0c553109b228f7454e52d177a1ac6b92c71f7fa1efb)
(b 96
(b 74
(k 0x4d52127d6d4f47da4690a7a3ed214f5df4539424dde72cb44866644a7a338c27f93da489aa7cf315)
(b 67
(k 0x509723496a7f1fe5aa469092177a2aaf11548612e5)
(k 0x1c5262a4a13d9562b51a3fd12af0665c9fc908d254a6e49a7cad83fa6690a1f093fc1e4fefba1ade77884c8cb51e484a42779a6ae0af86c24ef2d4ff3ed1245)))
(b 108
(k 0x17d3d1fe9f3642fa632d0574c5234690a3a9de5a92d57526af0509dc9f2547f84a7ae50729567f27c7b508a1c352d3bcff3ec9f115849deaf4690d3ecb52bd2645)
(k 0x425423dabc1e6129f30c951422f9261b3094c5430ab849f64a9ad5f0d08d2bd5d1fd2d849f64a98651a7a0a7093ed3e499dc3252d4f52651843d1a3592a3f8c3093bcfb4855ec7))))
(b 179
(b 67
(k 0xdb84c5521050dbe1277a430d3dc455fe5a9864a89591966fb)
(k 0xfd3bc1de12978b1cbd4348df7153dc4d9ee7e96a7dc84909f6bfc341494c6af098a9deb3a269782a2a1c8c728d254a92d5f67f9ee424f70fdab9eec9085a1ad64253))
(b 186
(b 67
(k 0x57d092d4fd1f67e90647a4287b6c455f65252184c8d3511997a127d9d2ff)
(k 0x434fb43c4860691a6a639f6479fa8905ac348a3aa2b7f0fd98a131b050b6dfa90a068ca1e26e13574bc46e3a8491997a2aff))
(k 0x237050a1b6df697a6ea49de7e8db84a6b154644f54d3edb629adb849de7e9ca9ac84c70a6d5512468ea8da626c846c8cb53ee870d)))))))
(b 157
(b 158
(b 180
(b 82
(k 0x9b5a97e8f09ac45369fb94bb34c4d9ca5a90f5d859557115043949b35479a6af)
(b 172
(k 0x4d556e50ce5ba1e7f9368f2fc2ad368783dade2a18c9b7296f554b7aa6a1bfd572af0f0755a9133747abcb3)
(k 0x5a92e13693579665b89fa872559d5756c1a56a9fadd6147cd423d924d855a4c7513322aae9ba255f03)))
(k 0x9aa369f966618af47505495450e59aa7f413fb8cc72ed112666998617d579fd119ba3264c3426711a09fe7298715026d6a72d9e6a61a22176931fcb54fd15ac84d95e7f4354140cb71764dc467b0f))
(b 146
(b 180
(k 0x14356497464e91125f9c649a3ea32aea9aaa92ac68fadeada669bc44cfa7e9baceadade2c75b4de224c823d8b35d8e3e0ad34c3d1f326af35)
(k 0x27311524bf049a6e3a5b5595753988ac6a2b8d1317e3fafa7189b44d8692858f06ff9a94f4ce22f52be2c22d8cf35474373a51fac95e9e8e31d53d4bd2515d462249b2ed632a62315))
(b 134
(k 0x5198e6997efd46d0f2bd3746457932559870d3fc28e2a889fe8c88aa8cb31fd7e1471569843e633d454c32cd5ee308a8ff2f5666a7d9fa1332f61a2624afb4de22f5)
(b 126
(k 0x7da8d3522d0f48430e3a45a92f51fc8f8fefd43427eb257881a3c9f1925aa6ea34489ec0c8f234734bc9b5652611aaf27d253f966e3)
(k 0x13788a9271bd4b347c4dc26eaf3fb8cb53fd1924cfd61a3f1d3a44853d5796e4d90e4b9d24f976aa850d5ee92ce1e618b6a9259c84c33f51f2edfe26261a22af565492edeb15)))))
(b 112
(b 158
(b 177
(k 0x13d4854525cb34541538d1dd5ef515a424551a5427d966d31355592e4a844abcd325c9590839a2c873d552bb1d27f97e698fe7a9422fd660ffad9a4b51ecd32fc75316428f)
(b 197
(b 180
(k 0x46abe467e92a44b4c0d2895aaec34844d04fb5a50f48d5eaaa7e6997e8f)
(k 0x2b4d34fc8f047ab4bb91a1e5abecb34cc1a51e0a6a1acb065d8b554811d6566246af36cd347cbf2d5f715088aad23574ee419f65d9529e8a12a56b0d))
(b 172
(k 0x8d8aaae029a251b152cd133babd3d5744704866a69559524a91a43c46bbd5b45448cb5ab9132157aec0a2fb2a47f579668985dbd4c92fc28363308fb3a95a12c7b1a44544abe428f)
(k 0x47abdf693414e903bd055e47c542d46934d767f81fe8957cd51e74a332103dbed5e90857a34933fd195d9633fd4744c57bed1ef5))))
(b 166
(b 172
(k 0xff0d50a42d9254b13d4156892361a156891dc8d2c62a4a855de5157aabc15e890b5749dcb18a8e94d457a6b157aa7c2be2a77844abd564f8d93983aa2d6abb)
(k 0x484fed91214f9154354246b6c455b23f9ea9d8fd4e5494864646cf51765a87f3498b573be6a81a2c2ed2f8aaba9f9a61925ad0d2f90a1b1f09aa7cb325cad8aa422b5a641a1abf))
(b 134
(k 0x48cb54e424e1b114754d495032252f55d1b3fc2ee225f891beda68c9927f864c44d32fe42fd)
(b 126
(k 0x8ab6c1eb133ece992a6a7fa069ea2d0d1217ea2a86c7c4753d749eabf)
(k 0x4d48b909f697bd4ff4651d47cb308d7a874a6b116d90e8f9fe17e7ea3d0d5992e286bf05f9adb608f7da7adb889630522d1f3bcff11a35ea7c852b4dd2f88bd5034355f15)))))
(b 172
(b 110
k0
(b 87
(b 134
(b 111
(k 0xaba7c5d2aca323cbf0a4614dc4f9f6498fb4781ed5f0924c8f44e6e519142a88e84a2a718fe86a360aa9f2ac7f04511f5ea78fe30abe42690823a81d2e8a61e8ca2291e99)
(b 161
(k 0x2c709a1ab69b952a7c5472cbc5dd5b47bec53d4d56c455dd37579460c222abd564f8b1d3d2f4ddcb21)
(b 121
(k 0x194bf08e71a1a0d7094bcfb0d7218aa62af31cfd28c8aa067e9f615b34a5eaf27ca944dea8f)
(k 0x868737f1fac39ca7a84853ee5285312668da5a8aac6adaae12690554355e157154352136c1162a54d635052d5654d71abcbf31cbb8482ac73775bd4d212468ca47a655b05372733cdab697915eb37))))
(b 146
(b 156
(k 0x2575744d331fd194d447a2aadaae33a4a4f8feaa96f55e6b212c6c39ff2f)
(b 180
(k 0x2be9e9aa6eaaa5e92adeff0509729b3f92650d355d8adccc1887a2da3d5ef928614355db4fe5f9b69a9d2338de8a93750d355d832687334dd5f09)
(k 0x5373253579369a8f655ccdc709133579fe13f332ec32667352e54928455d5b58e66af8491f154b4fd1420b94d9fc4ce92af2ee1277a270d)))
(b 114
(k 0x2ae5a9def52427aab29ea5ec3a6e7fc5422d3e55936578b530c244849b3fd564d48b5a8779565ac847da428f4cd5ef9)
(b 106
(b 174
(k 0x1211f2aca7a50d3726a3da7ae384cccef36d2f3ecff27a234a926c9bcf5417c9d271a5e8f26e90949484fb5fa5e2576d4dd4953d2f546f229f5958dfef5)
(k 0x77a354327c50d6a7b71a633352427eda179b6cdd1356d2b55a925f8f69abd484a668d9f61569b62d493be42514ef242ab535512d5ea156a8bd53d14164aee4d55350dfe2b6459b8ab91c851ef9))
(k 0x12136d3522ac71ec7706533b8c4d66e74af2718f6509def51f64da2648d137a8fe9a83fcfe33a6cbf03e3f8ceaebd642f9)))))
(b 134
(b 159
(k 0x21ac905ad369292bd48fbfc46dea86962ab9769ec8c7fcb50f)
(b 156
(k 0x25b23394ab9769b95a11f494d53717e37210b5286a286a8a56a6e96c4c72992c398687a8b2f)
(k 0x5064263be4db48ce54b49688dad5514b5232854d90a72ac98e588eeff3f4242bb5a9b687a4654a5a72a270d)))
(b 158
(b 114
(k 0x909a4ad2a27d91e898a1bfd3748e42af075a18c2b5)
(k 0xb52fabc4f5861568697cf507b198de06a67558e34557a6cc71dc48cc74da2655d5146dea07b3fa6ce52fcf516c55cc24c8e23a9238dabe428f))
(k 0x15d7647a8a9a8f65f93e7fbd42b6b1cd6423b9867e957485352c69aaca619772f5b5597aa1ae5)))))
(b 158
(b 180
(k 0x3648f3fd5b26aaba5245ad44a57157c8cfd)
(k 0x9abd44d5566da3d0d094a3db63fb4291847d6e6a4b51d4d5869b3f414555abd2d4d98e7e96a69977590afb4e527a8a3bfcbf96bec23e469ba1e1429b619d236d0d1ed234d56b3d))
(k 0x3fd1d43ce3061cb559575b26984cc8e4a1a6bf8e8bf43c8b9abd50d0992fdb2fd))))))⟩,
⟨(b 103
(b 185
(b 147
(k 0x8ac9db687c15233b4a11238aa325294242be4d92225788ac461e11f47c44e14d47f3c55b5a59207222d114088e974652348f8fb2423ebb434ed299f245932a511121abe4701)
(b 171
(b 162
(k 0x1e267a520e6b727481889474d1e20ca5d1cd4f254812762297c54176eb2be22949c297b545354388a72869f23c4cf5365a535114f51f4e52921894d5e4a19f5711e4a95a6a9852f204bb23)
(k 0x50be5093c4d532ce1088c54cb7c9e2709aaaf10d5b94ed9))
(k 0x93b55113b4d922290c24f10fe4842eab6a7a5b113c5694951e20a7f4d5114e85d9844147ca19191f07f8f902519431d1c447a5e388f640943114d5ab01)))
(b 180
(b 171
(k 0x10d3e48f2849d42d1549d19414d538ce1324a503fc2e1a70b64246f917cfa3f95a468e2156f71fc9d7187ba225bbe505479aaaf)
(b 147
(k 0x216b9365192028c9eea0a967c822d5b012664671abc11f47be55e081a6c7d231fced2356780b24277053ee3a979b2919eedb)
(b 167
(b 179
(k 0x5ae0264ca52f3dd114642e5dadb076b671eb3a6a38bac4ceda9aa86a28b91c4af3dce3b195b09)
(k 0x29c7d1b2c92e4a5123809023b5b656992759b21f4ff5cceb38d3c5794a4084149c9f3fcfa2deb19aa968b261b38af27cd93b4a54c8c9568b795e84904a5204ff42875c04db464ff364e32f))
(b 151
(k 0x2ec7e230141411f3ec445f809b6810f77caac0812ec065e50a364cc8c3e8e240a9e50a469d15e7c97623e7d2ec852047128602d5)
(k 0xc2649b74f109559098a9c240c7cd548c325233b51e6ca124090a709aa1fe91c055e455b72f)))))
(b 171
(b 132
(k 0x43be45190e418fe5d91e56a5b0138519284404ba08d5b8b7013e9c6568e2af)
(b 105
(k 0x111091a2e02c912d1542d0520c2464582a1687088c04f646a160a6309ed1eaf)
(b 75
(k 0x14429f01434e31fd022e4af1ad1f4d111bdc54808f6578969f5fe4fa228f9b30b)
(b 65
(k 0x859027d21ce3029c06a22169521c8186a366b08780a2aa72226d90e82aec16e028aa8212d3094d0b2ee0a8f)
(b 55
(k 0x404832ac812845d60271a1a50a4e7d111809c611f0120e5a274ab42c8386880b3cf9445777b0875d95e869c62950620253194832ecfa1f54367)
(k 0x14a5d90e4198451164790813e95e650a51f616228f2439421155767))))))
(b 147
(k 0x101414789064fc2d1f464f91472320282a2aa0a22af085c560a89a369ca5a20acf47a3e53a46db20a479c68894e4188f42d1f0cf3e95a41c8e02c9)
(b 167
(k 0x1da84d7c84c7cd949c53ca376a0a6ac54af2beb39da7f9b30d0ad8f88f9c45b1849f14641b24af968cf8481f65aed2051b1c4bb434d575830b3c679c5ff01)
(k 0x38bfce32ac9d1430d01fe5f1147a3e2b9da43ad22a28f266461c53b0123e86a4e769c68d9f2d5))))))
(b 99
(b 151
(b 195
(b 168
(b 197
(k 0x13b2113a7c9864b8fe58b2c73073849e29aa3a90bb4db1217ca3a51a12b7043d351d6190a51a525b95ed5)
(k 0x185855bc4d1d56b2dc0c36b494f961b547314993a6a92851a74d58ea1205b6aa5d093c65a2d7094749d4dcf91d4e6ed0b7308ea4286d184992148e389022128ebb4d53c4e71b))
(k 0xff254d52d47432e1ef1354e346407f6ad0543464a74861e76921354738dbe40429e2ed699ce360b7a1b4e426598709))
(b 180
(k 0x1092148f0a686a3647adc972bc46df2ab0f95ba9a82a029492f2310d57880abd0526c8f28c7f15e3fc25a69d0af8ea227fa1a81857d4ca512c7b80a4ad5)
(b 185
(b 162
(k 0xeeb708f9cd0569a744456e96c8c0ef0520cc23b4e65b8730a5444fe612dc9d1d4a6c3021e6a8f9843fa3e736188f9cd6e42a52d5)
(k 0x282cb7c9c678a230f49c4b6127fa227c94e71c6c14b30b1a65cb5254760a76a3614347d861cd6f0f475f2d5))
(b 132
(k 0x4bb2c4352d618fe8ea4e4c90b0503fa3f0f61a2242be42648f93276985869490b01)
(k 0xcb7c9c70f3b4186ff76c6ca714388a4692a365183ba347159d1b2153a53c341c5a68495e087a6a7705424836190b01)))))
(b 163
(b 183
(b 47
(k 0x91b0d2111a4451f5b92d4856347cff308e6490927793ad3cac3a8fa5b94e4ecfc2de6e8c94a6d9a676a3e25b3f55dfe85)
(k 0x39d0b2b4bc9d2b46103ab9d0a794fd1f10a0fa85739c694a3e16e229f48d105230b4854e8e60a4cd65eabd9ca5444a9c7cc249))
(b 191
(b 55
(k 0x70cb4e303ec856e768e61fcb71f4791cc8538c7f95ed51cd5c8aa1e22ab790a572f1112355e4d9a6718e6e70da6d90e4d9a642a3e2c4d31dc9b354fa9d)
(k 0x13b2b2b48725ca51f253a5a71a14d51cc14f3fb584a3b5934455738cd53a8fa10a454e95a13614cad210d5532b5ce79))
(k 0x395ecd54b47153c852b443df276a468ca12029a946a3940cfc70a023aa4232ca74ace3b59f209b878e4db1d53a27f1915a9fc8cd544c2b6466ac86af67)))
(b 95
(k 0x579d436c334cf10c276a94404d395a1b23)
(b 79
(k 0x3c4f94851321e889e323464db14f878f144656909b7270b73c4f99a90a414f13e65737)
(k 0x54d2b1cc851054ad214567687a3e889da71848d1a8fabdf24957c446ee959da779e291821622a53c5232c84466e3ea5b0534cf120a788e70f48c9327)))))
(b 95
(b 147
(b 181
(k 0x2fc789f23c61a92a2a7da32889dc7da1690a22d906171a427d8124615fcfd213be1a6aa2285abc4e8fe5785f9952b4867625e772b50d1e4e634c61a22908619dcf12bc7f9aafcc301)
(b 101
(k 0x42dda80c7421b015f9b2f13840ee734057e42c448e9a68fa026c847c450142c9757d7f35)
(b 81
(b 190
(k 0x773c4b94048aa1a80c9cef47c8fa1497286429b276a9a5f876cecbfaf92f0b0a661886abc773557ef7)
(k 0x7f0f4cf27436e3a851e44057ef73849708cbe4ed42e3a09d8cc2d131dc853e525475157887cafd254851d7ba5f3f))
(b 191
(k 0x1e295a6a5ca426cb6c49de29aa5e7b9f2bf0d985a5e8e9f67cb4c1d52a3580eaf8ee3be5e7b86b194ad254f71365fa5eaf9d436af)
(k 0x1b6c3202d33dc1853f4652157893bc5114057e2768ec2da617f27484fba5a563b4589a6f138ce14ad054052f1056d8f15f9064d9aa8ccd6be41)))))
(b 151
(b 195
(b 168
(k 0x23e929fd1b1d4534ee358fe92a746d902a71f2d511f84a5a78a4e102cf3c51d42d0a14e30c750930d72ed)
(k 0xa19fc9d4963e90a5e8cb8c09d69d75da30c9d7189d90c6c69a828ea52a887f03fae63aa6a5aed2be4292a324b46ca363fa425797253a53094951971c2d27354fb))
(b 179
(b 162
(b 180
(k 0x3248b2bc21363564ff0b28c1ee71a190a2ca4e9d0fed5)
(k 0xbb11479fc1de2276b0ca18ee888e696a74222c3a1ae25193a30a52d506b1fe9a2378f54529858771fd860e2a34453a21c770e23babc6b19c769fc834a4a36acd4fb))
(k 0x4ea56968534fee33b63685c24274ed1fc7185a227cc8442c35273ecd5))
(b 187
(k 0xb7ae6167bc851138d2b4651b0a6c84ab30dc696c24f13ec3563615129c760a84a222c63bb0d87534410616193b1b1639ab5523959f60e296883635652b3dd1b48d273ec3fb564301)
(k 0x23a85a528c9c69680ea4e9c63b01958a54ac4127cd91aa07f95b0c8142c73809b24e9c636939f75f))))
(b 195
(k 0x2fe3a90a5a8ab6c0d71d86bdc754a5253e5234bcd521a13f2948d2d5362a5c82da5e30afc1ce1661b65232e63a89bb4968474fec948d272e435abd4386a267c8b148612e1)
(k 0x246611ee848f742d9252888a94f7384c26ac7c7951c4b57257a4e649b63b5b28c852c2c8f3bc67c8c425de45a5267a2251a46c9356032f))))
(b 147
(b 79
(b 101
(b 190
(k 0x247013b4d92152b27e809de95d1d1304db660677a1e82a564b50b3717e7698671a22778ef30e0a0775fb0c85454ef809ab271e28090a24656e3d3f2fd111c4b5a15db0b)
(b 185
(k 0x30e068a9de22b8f435e32755cf925a8aa3a4e9de1df110a68e2a2c31dc29d5a3ba9642c46af01)
(k 0x49c4e902859c3011235693a77b6481a168535449dda7897e719c277a16428769c642c9d1921a969e28aa3ad9819f33f)))
(b 105
(b 121
(k 0x444fb42d053b4f908187a4e82891bb6173511e1090e3dd0b408a21c9f701)
(k 0x769172729c9b364e321cf94051924e6c8a6c65e27b83de4f153e4d99aa421e2889870f44d194850b15742e6a95a2239c8e02bf))
(b 97
(b 85
(k 0xa76dcdc909f4415119aa56c9)
(k 0x202bf26c114ee3e8a240a164dcd49b8ea6c9023bd4c169c478a1a3ba4681869bb4bf3c5b2206bf38ce18c9f33f10143c062075f939051dd0d4ecd33649b29cf99b8e32b))
(k 0x454490a73bcad211c4854fcfb))))
(b 159
(k 0x1196dcfc95445015247d1235b9b60309ce1ad92152f9fa22a5)
(b 167
(k 0x4ddb3033254348d014641c4fa91a1e439a64a94a64853bb573464c94283921c9b56cd43653a7689abb54a3b5933f)
(k 0x80cbd1b1924ea430f48c0b791c05035284540d932b0649de6a90aa68f89aa1a326c9722751950c7d21c9b34c951924ea6a4a9a6853643ddb6818fa69ae49337))))
(b 113
(b 195
(k 0x4347f3dccb29c505969094a7f87ba2c8353be4e30738684bc749b90a126794671822e426120ca728e5aed)
(k 0x88cbeae8fc0485c349b14e3fc6c12f23659463fc3c8590b55d0353d2f2e88094cbb43cf726ea614ebb1da9b3ed0b21))
(b 97
(b 195
(k 0x78aecd538c3c632848424e7434d61a77121849c60db90d0c34e36733561a8501c612d32ec9b909e2d9)
(b 185
(k 0x2a28cc850f088be53546509879c6819dc28c73b0aee9a8f68f9aa28d0520a871050934c535e28fa52848e2733b94f01)
(k 0x164326664349b2ee8684c3c43ce334ca33ba366a851b2505809c4389764da366aa14d90fa16d01389361a6411aca71769b3557b42a1f21)))
(b 101
(b 162
(k 0x7f87aaf532ae8546c428fe7148c4bd57a9b1e38a166aaf7211cc4783fcb55b27d231cc71298399fd762c27f30d1f4a4ed28cee077619847323eb74a5ab2b)
(k 0x1fcd528c1f33f6ac652121aa89369691e909aa8c9c67da1412181cfddad9))
(k 0x3bc352121501)))))))),
(b 103
(b 171
(b 185
(b 172
(b 83
(k 0x534fb2471284a717c8f1543e596539c29b04fa74e2478d645870b54c2a5)
(k 0x15a8d57c547929426d4d4c5966c9663f92673093254e6ab2ee969764da3c309160bb52984f63f92f0e4294f5ab9854346b540a62c94445398f60f69b2948f3d527308ad3c8f5294e29d))
(b 158
(k 0x2aee95295640937351ccaf05d25c9b295aa92a3665a2af1202539452bd21414e947d964986494a61175ab23)
(k 0x235e2d50f17aa754348d1b0e2294731149d0b4c208a9d3c50357136479aa91902a71d28287f29d2384a2a869b27f8235aa611c47f1bc81455e32d0a3949d24e9c27fa2a26301364a7386131f)))
(b 205
(b 97
(b 75
(k 0x7d2cc971fc512bc9f12d4f9c26a9f23da1aa523e749c6848cb2bce12ec8f8892e3f91669)
(k 0xb6811ccaf01b83a531855e5d93e4b9a45914a4695e3f87c8a5024584d9ec7f23c8b34826cbb1c98427dea849c2810d63d9164f8fe479a4fa49))
(b 132
(b 158
(k 0x22d2316ce111f9aad62af354b4c2a19eee90c2399964d9665397711)
(k 0x11557c8d293ed0d3dc0e2a5579f64dd255153d4d48f1fdea869ee59c451f29c8a9ee3ea1ae10af4451a458e234846abc4691f1138422d5e478ff1f1ecc222a9f2ec8f2cc7f384b928cfb01))
(b 174
(k 0x11ac92bc7d11f9a9c696846abc7da3c7d88b8422dc27c814cdeaf23ca52048b1169b8884fc44f94b4facb08d579d23c91ea7)
(b 181
(k 0x817c8faa73d47f2127a9367d95a86857d0c4b4c256d5df2cb12dab95a978ad40847e5a7d95a5b1f656d5cc301)
(k 0x7dc04a732cf90a51f5968094e81384236127c926174811bc5d9f229a5a869f59615e8d23c9b136869f5c2ab)))))
(b 190
(b 105
(k 0x9707b4e9264f8ba1669d40b2424cde4fa6cbb32c246a74681b9a4f948ca74e892459aaaf)
(b 75
(b 167
(k 0x23cbaaf204932e49d13e658ae309b28f90988a6c96a9478936659c28fa028684f8aef14044332e5a25af13ddaa7d)
(k 0xd547d93286815ed4f10252a748a832e628f2d69d24cd2bf84da74551f5028f8a7dec50f1e814c4451165786e5298b7c9a51f6ad5c65a361a4a51f53a0ba7d47c692950508f78992f93d5ab67))
(b 65
(b 215
(k 0xa503b25616539261fd561f29b46cf52ed1e1f29b324a52bd1f2827d29daa61)
(b 225
(k 0x5dcf717611f4f48cc26a87d409ef57202869ea8486cbd622788e12ecf14352d204fb0b)
(k 0x698dd5c5147d4750c23c351f4c28114a209023f87f0746f1051f445365386926c7f4a84d882299fccb4446b29ca1abeabb54fb0b)))
(b 55
(b 215
(k 0x35a947b1fc5926c832346f0d24e9f415e7b4e8fe4a91e1f4af468a21f4e1354f5364bb1fcd21ac7d528de61)
(k 0x28711c7aef0b3e4e33dc42f067bd1d7f49c1f61670a2a3c5093d53b370919846f968f5204a55d870c2c8132d363e461205ab57))
(k 0x356466910b34944132ac0d3578594a2951ea087f5588a156451a4b920278a95aa61)))))
(b 200
(b 105
(k 0x4b9ecf522c8d24c6f1a49b09b3792e94a122d9d251b2cd929c7886908238878c243d34a74f66a8ba45839c44d511cf716c6319c7b29d1aaf)
(b 75
(k 0x12580ba5153e44a6026c9f2f742c33996929b29896b274d58aa17112161367325c8b6589d42d1b3fc2434902a3a9eb38b3ca543495aa7f9134bd434cd2d4950d859b2f1)
(b 65
(b 215
(k 0x15e8f10b84a826aa5249d2f78886bc50929e4661)
(b 225
(k 0x22a919aa390e9a7a1278878b2cd591984209aa28afea7bdc2b315495e2889434c612539670b)
(k 0x202e9455410d280a3e4062a40a17111134bd436aa2a4554385bc4103234cd0b46d436594e216951f4692051b47cff09)))
(b 55
(k 0x7cc8cf71016a8fb26c7d65902478fe59a7b114a43566e9e9661a50b3dc9dacbc4bba4a80a162ef3748d967bc24d91e280a527b891985f20af80a741f4f68fb2cf7849b367)
(k 0x7ba2c951e4659f4a710b84a524a52f788f13e64661)))))
(b 105
(k 0x9729c9f3d4cb364385963793e6ca6c13af542cf6459aaaf)
(b 75
(k 0xd50e13e50924d642870b849ee7f0977c93a859eb4728c85adeab9aa7bb46c7a9697a8e8da3f11)
(b 65
(k 0x10285a27575cd1f49d47091a06ae23709859ab431773a69e94a8e23dee91a121c284a9b4353d4785dec48e12709aa478a367)
(k 0xab3e48f384d51094b5167194748df213b433653742d0d354e18889d42cd9216e1434f7356ce49))))))))
(b 99
k0
(b 185
k0
(b 167
(b 190
(b 179
(k 0xff90bb4af0abca65a579ff01064daeae99a3709)
(b 187
(k 0x1eb115bd274041bc9b2bede998e252880dbd2750d673e9ff2d)
(b 203
(k 0x1db153c5011923e87fc04ed3c4c20fb29444e32d0d948d160718ad5d2d78a421b28b2be22f5)
(k 0x515eb1146d01384f1109969e23ea028694f2312db7a020ba9b2027d2b6ae46d094041fd43788faf510dbda36849eb2d38a4f5f))))
(b 180
(b 179
(k 0x52a5f2d3dd69464ff2b2c7857d251116d43b594358d6b46cff09)
(k 0x48c61266aea1a92718fa53c25110ff48e027aa9a7082be2af53653748cff88d3cf70a3384d9968456c6f5366227187d4454929c992b4fb48e132f))
(b 166
(k 0x19678a463fa375f2672f29d1109bac94e099589c68dd655e4b9763ed011f533514c93fa471f)
(k 0x7aa5c3fe0291abc7f28d1112d4663eb9abe518fe88a6e4444064f2f7fb8424b6338a2a93ade1fe7149ceda7892bd65ef1))))
(b 180
(k 0x112a520a8dc8c22af588a529b9c34f3246a9414452930a6e52888abe369da86405097bc7c659b270848cc28929c99404e11c55e09947984511c5924058f2652d365092154b2f)
(b 205
(b 179
(k 0xaf1017b9fe3f97459264809a44565e51214a52627bad2479aa71204324af5a4ff5052d466ae478654b5194246908d9191ec922aa53b60261)
(k 0x14f11e80a768a9fe9ba3281144f72464055b354d948d2d889da7a91148c9929e120614cb253748c852049b0493090a3d8e24ca962b2f))
(k 0x74a5284a4648cc35f4440ff38c46369d9ee89d3c2033119cb3354a726cbb32d3d3662296a4a8c9ea9191148e132f08dc45c27fa5a8cad291858b861222264c55554b5193fe031f)))))))
(b 99
(b 87
(b 105
(k 0x398c2378d2af34ced32497)
(k 0x2940e73745a227c8fa43884b85565199224e9f9444265e919966ad9c6aa22708b1c852d4cd0d4c5674fe133757924a7057528a23793e0729b2942294e1cacf09559da85))
(b 207
(b 71
(b 105
(k 0x10f39b849732c4b536579840e2af3d8e63e50e4992e9d)
(k 0x52b84212e132d1a2a858c04fe490e12755e7124ced024abdc20713dabd3a619267694c22cf1658969cd114856748cab709da9b21e22a713c53541470c855e4b956d5))
(b 79
(k 0x2297216902769aa56a1c1fd72768815694e42b4c0b53a6a95a9b12d2b9da8092653996a5)
(k 0x12d54c850fa20335385211f6ce7687d8f94a042abd9688be4ed38c27f0f3995a4d90a9092d4fd0f484b92b612e12e2a6a5264b566e491c4236a61a89d214a51cca62cdaa908e221e52cdd5a59)))
(b 183
(k 0x4dc7dda92451192428633e9b2768e4792526495ad39a4969533fd73355634452d1c8b210aff1641ab199694a49b395b2f)
(b 191
(b 97
(k 0x731e49b0e47d2bcad10929857c848521df215e3facc811ecf13e916490af849923e55aa49da69)
(k 0x114792b53f23438502768849c690b850f4fd1a49084b84ed248d5569a4444e34b5da10d46a424da7e4921a9695e8570885538e438d0a32c4265a77ac6e10e642b549253a572f))
(k 0x43d230879547225b014854a4d8d36b354114fa7c94e9d)))))
(b 195
(b 166
(k 0xa75646d48c4b5232f82963f591b430c8c7357b842ae42699de919fcc3)
(k 0xc308ab0dda57c8d29090b54f934e2ae908ab0da69b90d34e4648d0b18691c54f944d4a25277a42a6c34e923c4c55e47a4291c5592e1))
(b 187
(b 180
(k 0xaf0ec7f2acd508ab84a73649734c8236cdca312e74a1220c8c70a0284946212bf1ec7157a9410aa734dd26c9da08f74abdc22aaef1b4d548e02c9)
(b 205
(b 101
(k 0x13d4b447d31709ea76c5488c250546423eaf918a25190a3890224ca72158701)
(k 0x369441e86257901425151d2849ea76d349330c8c23dc223261d2ca729a478e26a8a31f8092330e12222d92bcf529c8f58d1f4de2ac9))
(k 0x47b24af34cd93a42ace9579df093d51915e539a615f1128d4a17eef3548f6492701)))
(b 179
(b 67
(k 0xaf57d4b444c334c2a6e1444d55795a5f9a420329426a69da9422249b5a167ba1261911124f7385413b509a9b243861a889aa2973d4b50d4a5311a476a96020afa6b85093a69323)
(k 0x7bcdd3b14b34a46d38ef42cf755d93490f764b1f5311557986918e1424a548c277154c54d54dc291abcd63a523324f714985a47093f92470a02919013a4fe498da6a94607112d5ea75f))
(k 0x444c2a542c166eda6a42188923fc8c1ef5789a2aa99864a5098d9091fe161043b5863fa17231d5035f))))))⟩⟩,
⟨⟨(b 147
(b 158
(b 110
(k 0x7f48c7b2351f1552d4644851a8aa1aa0a228f986968734352191932af0771ed23ac8e67e8fd48cfed3014cdd1a2c8c24c9534b5574ad638f8f2a5)
(b 120
(b 106
(k 0xc34d4a928a9192396a669ac4c0c69da89de919354b5eb5913788a0a479a696a473d08d4e818eb2ab9b8aa52a1e435de2c288db47b55e4721)
(k 0x4da3c0d28b9aa22d53bcfd1c2ab07092e9b569564790e7ac8cd3029a94e269894cf5673d51156536c3))
(b 118
(k 0x12d43c532bd23394d307a94cd53487156a466992d3d51f1310e5289aa0cd21b4a506d9a8a63a87e1353fbd6ce69215324a54144d6711d7aa9282a5289a4a694451e9b)
(b 112
(k 0x8aa42af294ab35473324fd34c19289469aa87a26548a1c8d3559dea8f)
(b 113
(k 0x26a8f2b5169b03d51e3dd6cd24ca5cab34c529aa7e86aa42e526af5478f6879a67f)
(k 0x4d642692952e0a6f51ec6350535579faad082cf41a513213d511579faac87132c3488a9ea5ce11cc7722c8723c48c7236a6cab56b2499))))))
(b 156
(b 95
(k 0xd389ae421a694bd3630a464b44507f369ca4d88a568ea869a49f89b0cb1)
(k 0xcb0b3a2d726489b25b134458665a3c3f65a889b2524711a511137718c22cee334a6d86ad11e4b8fe55936659fa4393e6995e223254d49b0af9a49b48ca589cb586c7))
(b 160
(b 121
(k 0x53a2a532a412d619c4a6196619c4d291cf432d1e4b92d699674b5431ed4f21)
(k 0x1a425b3d5ca4261b94b311b4b52390859e5a552651f59b4c46da6969ca46830b0cc72b52329cb12de7a2cf2d12da9ac699c7c791ed66a5))
(b 164
(k 0x22337579724cc54cb04553264b566e13da1b8e1e167156db0c5282be22c39b9c6af826e5eabb0e1e8c847a6a3db8d1164b8417230b0d3208f9aa7aaf4c51d31dc6d3)
(k 0x1caa529cab28cb12dccb26e8ca1e919b6b33241b6b388ace53815f498ca9c466ce90a272d0b361a3287c45c227aaf36415a699eacec322296a2a69acdc703)))))
(b 163
(b 207
(b 179
(k 0x246f94e496ac6849fe91aa26ac540d3093f4d515736266f9649b68c89b4b4d57f834d8c9b3549d2156b21)
(b 71
(k 0x1ec12d57c85117c9c62a30f4549ea432d4ccff44dc2485aac72dc4b53d4d9c6898e12bcc92e4ab32cb790a3c136c37093a849a692909659aa5c96e59ce3454a0a6a91a5a69973214cdf2ad)
(k 0x2ce6a6ab8d093e4386466a91f213f491898a94ff48dc2649727ecb425b677c87face2a88a7a8985556cd95543aa5ab543c469121c9ab2312d889fa6abfe434f)))
(b 97
(b 172
(k 0x13d42443ea611b335ee6e95adeadac6af464d944cb7ac6a7b3e388f9899371d56684ad447d3356e4289a12c9)
(b 182
(k 0x25a93a2afd4253743d0518b878879ed1f4de42f9)
(b 192
(k 0x849669094e48e3e89b8505)
(k 0x1a592f930caf12d3e51313f91a3e34c855e8482489e20a34b39140f32359a3e3907cabd8e479a5360eb211a56ae122a7ca1224287abc59ad4d315e3495a5996b0944dc34d))))
(b 87
(k 0x4850509fa9e9bc9642f936cd94350938d3916753d8f52a6689b0e06957b1c7b2dca353cad918c50afa49f253b1cb72b66e7fb84485093feb63fe9e95a265ece324284c550d58e6f11)
(b 77
(k 0x2cd093f426e42968b36abe50d4e45a84b6ceb344dc28498ae30b5496429c8b559a12a72f6b1ab29e98656d4f58d668487fd452d58c2d64287a7b4f44d0915347ab6b1cdf2711)
(k 0x1395453f2cc852b42cc72628d28fc543548f5795a5b9664296a15ae122cb729c71cfd4b212ce3694e65a12889fa0d2e1569aa1c2a55990b2d)))))
(b 151
(b 166
(b 177
(k 0x15e3f94ec7132b52dc73111578fe6c90e6994e4d51138d6662a74565665a98a5c98e4b96e6cbf4e50754e8e234932c3)
(k 0x1539693b21beab2ab8ee4d91287c94c730cf5434484fd3d68642adc1fb3f26d2d30dea28343584e53d49d86a6acb4e450e1a44832e86ab3649f29d3130d8e05f559c70d26d454b56711))
(b 158
(b 180
(b 172
(k 0xb54ca9cc72dcd92eeaaa6e9ea4a8f8a8936b1e3e868f08fa3d3a538beaf)
(k 0x5051e7f14e59897a1a3a72b54af07fb7a7ea1a6b2514e5b8b925cc52ccaf11eb79184ba4caf2ce6a16b353f4b32dc2656a59e3cff1b))
(b 177
(k 0x4d4b52dccb2e42be6ac70d532e6a8ea6c9907b57a6a619323f9fa53d6431d3a619aa549725396f3d2223d8a208ad55456db3932b3)
(k 0x18f1109d54b54a72dd251aa4e91a9fa5ab3047b5552aca22f5061c7daad395b88912c182f741274d559d9d11266870d)))
(b 168
(k 0x90b163665a22e54b53530c4454e444fd6192e6987f354fd6596e63cf4286c36a96e6d8b3bf53d8da22b3)
(b 160
(k 0x12d65ab26398a92c6c25b7f2a296a92a2a526cd9e364ca3eb32353d1125b8554fea72264a59a3a96aae18f53b4d3f2c698ade92aaaa0a7ed98d9ab21)
(k 0x65b951e6c9866d98e92ab31b12d88b8c2dda671a2207953ae4c93148512ed5225ca63c8459d866c9966383fa5ed932e22f52cc5b897bd4b3485aa3b9a644a2226ca95653d49c71214a32cd9705)))))
(b 111
(b 177
(b 166
(k 0x1fc1fcc23a90e41accb722c0db53acc8a3d94a2b9fe6c98a851a4229c25c94a128e209f129fcaf30cea99)
(b 110
(k 0x70ced113fcb3ada8e93259ca796bf41ed3a708ff619b659c7b3f932f9)
(b 180
(k 0x3a90aff22ce1435052644b6a272ada4ec996cbf45395e274e12dc2bd4e4e96f111c41d55e4596f35478628d28f0ea99154579c4fef9)
(k 0xe196aac712e4a32149d05c8eb2d264857ca1a829469b0f96190a51d640d27f21425a9b4e8fe5396e8f7c9473d))))
(b 97
(b 110
(k 0x318de6aa148f1dc59e1a84a226a9467e9e46111e3d8ee4450b1f1054b5c27c8f94de22751fc6a91e388e63a87ca1b1f444d53f8614450d354f651)
(k 0x49b0ca707f539ec4d9de25a7f7ea26a325a7e9521fd2d446427a844586f5414fd8984d5d2709863f8eaf903dc550f554f57ca0b114e5368f))
(b 77
(b 172
(k 0x3f946fd0a790a150926c13709429462130d484d526d2d3f9ea9907f90a5a7a8ee8f06cb6d373fd4f4291e3fd0d3f8f6b3)
(k 0x7e9fc42c251330c89a12b726d0d03d9fdf27e946474e3414f94d566d5096be47cc35394f5367e81fdf282b8cef3f42ac8b0d598714150f36d0d3f438e867e94ea39084da6421b1d4ca5a9b9fe12e1))
(b 67
(b 85
(k 0x47d66e13541ab214469e8f96e84a9490b148489b1fcb301daba1b21708f96a9ea99)
(k 0xfea70fd538aa2425570a0a7a88a8f2e4b73540fea5144457088fa945115505474af6aacc35586484fe7a88b24ca73544fc35909de969fa869ea82a127f5295e99))
(b 57
(k 0x9b9096ea19a4a73547b1c222acc26d1e243053fcfd07f86d0d097083fb0ca324ce527caf22daa711214354a6a9368f96ea190916690a12e107ccdd66d52dc8a85)
(k 0x47c44b93f952692cd09071b84f53f9167128cb70709a51e59954264e2128b20e254894b328c8a136cfb8459d360deb36a95284a3e451c4c54296f43))))))
(b 119
(b 166
(k 0x16e832c43267e8da9cf50f6a18ea8d92e589364f8a525caf1b4c9539869907aa2622928fe4b896ac4a52423fa1a0f70d4b622af7093e0ea9720c7b21c7f27e8da5a8b6587b21c752954ec7)
(b 158
(b 161
(k 0xc242aa4d53f4891fc23f2626ac71fc89216ae26b3f8d96f21)
(b 71
(k 0x12e9b38448d12af21d113f4c31fc7aac292a7a8db3ec183d54ad589abe0c25bc84a944eaa1eaa9385612dc3d5523f9866dc6ece8f)
(k 0x48cc943c9b5341b6471b057c849b4c842a2244abc73354a721d8e09b91a2257c8487a462f9aa7aabe55d926d9151f55)))
(b 161
(k 0x32d592368a9ca30aa4a7092ba5154d4a765823e223092ecb061479122aa9c8572c8461888c6d0f3554508f88cb53f70a427aa3a135aba23214e51d514486da9391e9acb4e33d5cb2f)
(b 160
(k 0x1132229e94a969ea8994ecb1fcdb27a969b654a2643a3207b53c84a964b8486896d5d434fd1b909eae5)
(k 0x464e311130daa518c271a3a4c88f08f29a366acbd0d0494a6af47c851370c14e54b425e4ec56226a92f275864996e22b1123d96f5)))))
(b 97
(k 0xde05b349ec716590ead03e62a7b2355e4ba12459c6969c253b1c0a68d7c90eb3)
(b 177
(k 0x610e4ad1147119626af93858e72a12690b3be51e3094e848e2b9)
(k 0x1a44b58e659363e5aa07965be55a39024a34451a4d5888b90e4b72cdf27194f4311156a5a6a9ff2f04dc4523434a70d2d56390d4b4ff3556604dd4d97112dcdb0cbbface6ac8d5a61)))))))),
(b 163
(b 162
(b 106
(b 87
(b 144
(k 0x4dd355ed2b27a88aaaa6a9333)
(b 179
(k 0x526ee989dd4d149198de5269a6788e98e048ca621bcab596929a8ec99c3433cf62d9572113da4949a9ab2b2a9a9a92b5e68f69)
(k 0x99a92559f46f22d072f298a929aa329294995a1615798aab1122d079ba467734c1a67a9899ea7)))
(b 102
(k 0x46d94cf1a46f1ec4393a4689ebed0d42dbc3ecd79ea4223aca6f9c759)
(b 97
(k 0x95a1a33b8cd337cad10a838ce308de15d3147c6927cfa77)
(k 0x469226f1844893e5891a0f29f2443dcfa45a0e8d3badce30474293e2448d27cde13b46a227727cfb4845fe7695a6f0d41cfa08e77459354cd2b4ddc675))))
(b 112
(k 0x15a8722c19c230ec6b468b6458be0778888a379e4d722c8e58a7c1c8d20cc6f2463491c98b3d125591a68834cdc8d2accf3455a1164ec7d1348d25464cf4c5be22aaec7c44cc49f345f6a7)
(b 124
(k 0x4693a23ea322cab448e6b34c44acc268b3620c91235312e95a4e93d4dd3315b314d48d1a512a7)
(b 133
(k 0x47c08e8945a3e7193a9f2c549056a2e46429f6a7)
(k 0x1069f1e487102aaa6e3daca92a9c8f841a2d3e6f90e1378aa254e56a741f5315188f916891129d34d663491a55823aee67067468fa9d4744495a3aa2d3ec9)))))
(b 122
(b 180
(b 106
(k 0x11a6f41c5f4448b2ca11219244471e59e7b91682a6c23e6f4e916d3112469ee43922428f6459d2a7)
(k 0x11f55d6513a34ca10c2429e69b45b24793dc50962b706fa2c914d95a4e9d22383cbcce92454ecf))
(k 0xbaba4fb09b3de2264a0e8fc34b708b27cd64e9365392315))
(b 102
(b 106
(k 0x67c351143d575350b058f1b29aa8dea6814d0ecf22c33414631ee4a2ca7b2148785c84d338c2ab23435c692a3e98a3287831a794590e471ec4290e08e8b3a91a89031d567e9da6e7dc1642f7)
(k 0x10af733ca311f7badc8c8215ef214345f4548b6d9151bd6e51d344896e6b89e459464e99e19f0d7b9c73d3a41ee8b35e42131485d31142d3a0534e88f113ed6e9f))
(b 106
(b 112
(k 0x531bc8d90a0eb1)
(b 157
(b 144
(k 0xcb63214ad121328e24daf64289b91d5a4893e750b1cdd1f53553908a9af66942d1f99a245d4863a91a4e93e1217fd854917590d54af3f)
(k 0xe64e8de122753e936309a6589130d029ced224e8c2929362245726d1611c5f27e2321))
(k 0x2431f19e2393a1f49b17cfb1a4ab184a186a1e267795551f1a47fa1a998d246a0e8fa249f2adc7112c4445ae4e97b4cc5853f3f52d1f718ee589a70b)))
(k 0x86a751542c5f4951d21a5c9c6428eef71564ea16d32dc4863e6b809994cee38a42e935e2a9d28cdb26e227183cd164ec850d444e37b88d029a362245a0e7da9a58c556e9f)))))
(b 133
(b 102
(b 91
(k 0x33d0c5d3a5672b42be8696a2a4393e8c8b7c6d0f0334c8734380bec8d9d2929ee57a5a5648121c439749f809421327d10e5d4ac9d27c61136871f)
(b 179
(k 0x8bafa049902e6b28145932611751707b264c22893e50a2e9d2020c2991bc5d21a7dc5cab88abe9685f286869bc86a36e545ca1cb5b685)
(k 0x80a2d3f1170b4449d2bc8528407542c44db154512654292a17170e98093e96956578b740461204af08196a028b91874a2ca11ec9f6d856a74a12bd171317293e80a5a45c61a1a2e230f)))
(b 106
(b 91
(k 0x12140676afa7e752222991696c3c99202588a64d9c69693f1f)
(b 172
(k 0x3d8c2399363896e45b1e8bc7c125363e9170f3ec89)
(k 0x1629d3d407d4fade3f014b49926ce32242433f85a1e2c63e1ea87a744ea1f0122ce3226b25b1368b94222ce387843c063f350249f480c7c991450b4e91323)))
(b 98
(k 0x2249143d1b3a442d1f1dce271a2248a744d4fb3a84b516489d49d8789d2463e44c04a101f62b1187a7e0aa7d2063eb7)
(k 0x1158ba3e43a74cf40447c9b22d017b94222e7103bcb4fa459c70f1911dcde96a4650c8b1ce028bc7d3ab3244ab224b7))))
(b 121
(b 179
(b 83
(k 0x572cc87809caa326c6b0b645b04912dc28e022023596dee888f75b89a488489ee88bcc2acce48c04a1465829f1473a4914f9424d8c2cb)
(b 173
(k 0x38d150c1a69eef32244455e5fd5765aeedf3a455cada99127ba7654d4b4ed22247314ed334d49112299a26ee18277274c3a968955e8f01)
(b 87
k0
(b 193
(k 0x11aa1214234e21c89a3493ecb1f49942c612442ce8608b354353e6584f9dc9180b04a39c680ade0f3bb914711868614386a2a4538ca195ed38b9221063b874419ea8aa023b9147d2453e9d)
(b 223
(k 0x10127c7d21c610254695a3eb2c4ca02f70f5496b2a696e4f9ee13e772b6020ee3e8de438e4a114220a36869d09d348a258d2b50d171a5e6308a1c5d42c1)
(k 0x9d3dc88a86389ef4728422d1a389325195e1a5432853b17))))))
(b 155
(b 122
(k 0x7d2845b20d6b22c2da7cad26c4849b45841d4e5a86cd422e4286a031109b4593e91)
(b 112
(k 0x5b1dd1113589c0422b07a1a224d602a59ee489629f)
(b 117
(k 0x8b21a117a1a647b15da637a8c9d2c49b14daba5ab34448aa42b2a1a80848c4e5a28d018391388a169f)
(k 0x17744d2b245114b428eee3c9233b111908abc4e0257888a17214350f35bdc2be1a7aa2a969620779dabc9f20c8b2ce029d))))
(b 171
(k 0x4f942bbcd4d34b44fba51350c25a755191a378ce43850d16ad2356644cad4450d5dd3f011c69289938e028388b65a5aa1a165ba22af)
(k 0x4ea0e45b2c892dcc150c1dd8265a5a9101a516c14f95e968ee439ca9284dcd45b37c914450d41d96a1090a648537ca140813f3b9ac552137caf51ca39fa230b))))
(b 157
(b 106
(b 91
(k 0x4fd018fa1a4d86211b3f1c4997d9c68dcec27e1eb3a8e9fa6e5ecf54fd0f46e3f130514b7438f9e687a1a4da0a71962b9)
(b 155
(k 0x13509dcd4f218c851d47d1343c2624544e02a30abc4d3b43602879360f3630c4b92264311)
(b 171
(k 0x132611e4313444c996539464dae471056b7546388623c8ad274999189fb8d4929d0d26e6b13)
(k 0x1c638c2d111852344d6f08d91245428a2389462022281c4848b474e89fae5114eca34051b28a9fa37133ecc31f))))
(b 112
(k 0x48c0428b354863e879e6444fb43c3b912409223ec7e029f08546d0fa289fa7d1921642224ad43cf32442de8547d0287bee02a7)
(b 124
(k 0x4042b5c6559464e8ee4dc12512569464ec7d0f80acc9b01a5e7114db2c205128ca8650e1e85a7e2747943d0128de6a7)
(k 0x3ec5890a3ba8a2facd211e608b9093b4d8fa1687b4c575212763e2be817d8f2488b987a1a21a9d15491415e6a710f1c53f4e9463ca86489f6122fb8c84ed3b0d22d5d34ca6aee48c85e69f))))
(b 97
(b 193
(b 155
(k 0x15e53b3d2113e8899e6595f0d3a49b4fd2d)
(b 179
(k 0x202af1214da1a599968d8771ce02cf34c9f04fa9c9b8a90e69a7ea295e6588ddd483484a737e02e90a19bc8a4850d4f9bedb)
(k 0xa727cb733c515215bd2d7499e578a7509c6698af3a51b5549f42e7f17)))
(b 175
(k 0xa721aa290e359063ba5a222658d30d514e32bd4ecf27cd3069c6c591465393e8da3a439a715196888b321bb84552222a7ccb196d326c245ca96a9cafb1a26e9)
(b 155
k0
(b 179
(k 0x15b0134ccb27caf12d679d2264ad80c4c4042639a866d84fc66c6108b1d0d012dc1de3237a6a9690a6fb6cb2404b736e2747)
(k 0x4fc50ccf3b89948d674fd012bd2b41ca1bb96ea98809d29aa7e5b9b72389c3d63)))))
(b 91
(b 175
(k 0xd329c1452ca7cab26dba0f36308d268df3b44d4e5cb6c145a19bcaf659821966b4856344ce31965953b3c3b88a9bc9f53a3a8990e6595e589eab7)
(b 193
(k 0x10d6ea26db2dd01069a7cc11023793ea76d9961214db2d9e10f01454cb3d4b15bc7c12b40b74c13951b6da025c99657896a9d432bd9e0ee7b204cb27d6efb)
(k 0x29caf04d4095e29d132e596cf46cdd08995f018f9964f9f6b7)))
(b 175
(b 85
(k 0x28acf284e52bd253a52d28d1b42cb92243cd9ecb04869b1f53996b7)
(k 0x24251a9cdd1364f8831154f4a659a2c6f27d4edb0485e696b2d36519634fd0b55d5f38d2d1850f53982cf053c55e6a2942589eab7))
(k 0x10140a9d0b1727495e6584b617132e54367840ab56f0f0bf93480c2d3753996085a059e9ea5a57a9cb919ecb145186ee579ea8a90265ade3e85))))))))⟩,
⟨(b 91
(b 179
(b 197
(b 105
(k 0xbb45c55093b4535a65da9cb14f52d24c69b2c19ea730cbe212bb30d165f89210ea749e3301)
(k 0x8094e96ad4bb0a723cf72c56a5dcfca917614e4d17c711242d0b17094e8c974d55a97f530a7808499f449184a7080dc6a65d5a9aa2d4a723c2156b0161a64cb))
(b 157
(k 0xb5708d65c97f152128ca3a6c91ebb354cb23270a1265ac4b1858d8ca7574bf4856f84ad2186a72ec43992619725dd64b11ce330109f9c572a092e5194e282929aca732d5ad3)
(b 177
(k 0xb104cae4857096256b4cbf465092ec29cc39897ea7a4aaaa528484cd65099dc04cb038c049923e9622ce934e9e2c4ad29c99466d61a6a730cbb1fced2c4930c25f9765898701af9972d)
(b 217
(k 0x4959261a9cbf2c4bb1fc9332cb908724cd95a9865cb8519354132bf5394665a762682165a9909329d0a394ec499356a5d8cb29d29292a5876986bec3cb54f5697301)
(k 0x61b851934ccb2be12d5d9c51521d4a658a5abe995a95229d5b01)))))
(b 195
(k 0x89b8429c758abb44c912a09ea96a4725424d546470a426a9da659625fa5b9324a91a1a96a128cdac29d0d425719197e8cd0c8ea4a196b129cbf2ecb52662614f272e4b505ddd64ebf50e2a36612f7)
(b 203
(b 177
(b 186
(k 0xa50c210198a3cbf3b4cbc79753b080afd4a54996589c43851e0c2bb8096269a145f88b5392e708be61996ad)
(k 0x22af5384a74042b4a7a490a9db4c23aad4ee962be9dd2ca75a60294a426d9eaa0aaabf))
(k 0x11115a538db50622f74752d07ad0e4a9699680a0a404f78e9a60a76ca15010755ab0e539166ad0e2b3b125a0a525f8a73d4bf12756a76d37ba0313))
(b 211
(b 177
(b 95
(k 0x2d4c329c7697e5ca9ad3474d524c066c31d56a56962678d31fc3a8caa723d7f01)
(k 0x17e7129d2d14450e7698a4a309c2202bf29e5a8509da157684828b8f2eafd3b809967081850aa528cc52c44054a589c65b671c2202ed5397e34996ad))
(b 197
(k 0x4b50912d428fa268e2a9c5567056cb4bb32d0234ace628d538429cfa4695a4995236c053323)
(b 157
(k 0x2667b4b51d413148c89ec051d5fa920a761c654b44d3269a0b2711d5a8e292909405333b)
(k 0x12daaa968c9aa70c8d2552449527a4a7696b265fa027512d5255a3498ab3853c0532828475253a8e30132d059da8f6b))))
(b 177
(k 0x8ecc54149509047d9d01c7a872d05fd9e3a849a653a4b3b12d5a9868ea12131328eab517ea723e0299)
(b 181
(k 0x111569329dace5595261080a3cba568d28915388a0254a121b31132d5a14f014952d23cd33b4d53853343)
(k 0x406a7313dd2508528a5a3aa4a445014852d2f653c96d640525424d3365ee3d52d4c4d934d670a7849b2a099721a1ceca19eea0ad25f8a1a265b27)))))))
(b 179
(b 103
(b 136
(k 0x1c32724ca71153251e41a1ad94750950c47616bb)
(b 121
(k 0x14f0132ca3444a8a770b1c454e32a0946f7)
(b 111
(k 0x4ec24d012b4e25390242a771b48d5350c216b2539c2f7153478e25696605da9a8723564714460261)
(k 0x58e62bb80a1c9731cb3384a72dc2b56e85c8c0e2accb6369daaea9a22918406a6bb31d11264c2a5))))
(b 95
(b 67
(b 111
(k 0xa70856c9c3214752d22a6c94e74a868f0d93f9c24294e74b4cd5045c8d664292667ab20bab321cd522c933f843cf4c7ceced45424dda33b1e8ad2c49d0d8701)
(b 121
(k 0x126478e256b0c22a8f70aac3591e5f4c348e0269acca5b327791e10aef4fcf78a82026718abec34b42d73f09abe6dab90ea7)
(k 0x2acdb082bf1cc8713b698b6af98688880de441919b6b32b46910129c8f3557e5699e31ca7355693bd3b15f91a320a61e9260bd7d8f1dc85a5a129dc0586a5)))
(b 211
(b 82
(k 0x2d47d55c2fd860945d5a9ab0131c5a9725f96618aae0f4850c636d3)
(k 0x5aa8cc925c2ce02699b6a68da8e9ac30eae0e2c32fca58091e58a4cab9923ea36438b61f4b546d4605f2d9047d3250a55d0936cb121cdaa7))
(k 0x7f36c411a4202a7619625c9aa2a7431acd5599f47b95a55892a5aab4052612d36dac7d55c85539aac916a1ee42acc8b2d4cf35850d66bf424b923cab236b531cfe49)))
(b 67
(b 101
(k 0x10f0124c7316643a02499aa7f0a780a168c9d2499aa70a2cb73264b5593b6a6a6a4a6da229d84b5b79b4ed7764da348636b9a1685)
(k 0x2ac5d479f4931156d9263f876acc811031530c8b4648716f5ad434fcb64553a1471053a05166c8ee5b906484a749842accd94052d24c731751ead))
(b 55
(k 0x3f94aa3214ab2b48f)
(k 0x286455391e498ca2e8d256880ab41b053b6e42aaad284a02854094b7702b54e459263d408822e94a34896a9cbb4042ed2628d4e5b8fe814281f4fea32ec6b22cc32b48f080a8dc28ea4a6ca4ce35f)))))
(b 195
(b 95
(b 67
(b 111
(k 0x7094e84a5a29c3524cd561d14212a7b5c84455c292a268ea3c1fe1670986d3)
(k 0x1a6539fcab36d4b0c3769c3230ed5991e449aa559265f88aa3d2d425194f51d3b431d1e8cb0d4ec924e7098e6a896c2cd931ddaa5))
(b 167
(k 0x3657e69a127d20460d3b3ca5aa3a946c88ca8c4ed726ca867f1890ab511d6ca3296b2414f09a2ad2ab8d65891e9292d36dc216b25475b21727f29cd9475a75f)
(k 0x15734cd950c2d73b48e2a8ebb50924a50d154264698a4293abe52992898eae10b593a4a6c97e8e9ea47612f7)))
(b 111
(b 102
(k 0x28c1b03cfb5f1945d0c451aee891fc2130b2e9ee4791d11c7d23d123b50b969e474a1a9da128c8db464d3426168105b1acd3569b2438fa4990b24ce93651e53d0b4750d555094650a61)
(k 0x42c9336423cd928a8c1eb25479768b0f6709b24c4d985cec455da5b9aa51926bf0935f886d0dc234ddb2d))
(k 0x162e1424c930c9748cbf1233247d44a9ca3071859164488253896a14bb29d1931cc2a5)))
(b 83
(b 211
(b 95
(b 177
(k 0x25aa50c26195a5cb4d193d4308d6698fe3a90a214cf28c9330e02b5)
(k 0xdb125a191d7b9266aad4a524a98aae8ca3a96a870b045539260cab52b55731ca9294c2203a311d5b676abb644514596a929da3aed50e1723))
(b 193
(k 0x5194aa99c4db14e6287ba37554c50b14e96a02a9d0cd95aa1523)
(k 0x25292ded434b44b53153946548185654584d1865a61ad55a62aaf1b54c50e5aab830ad422a8f28d6aa746d572e8287454c54946d4eb50ed184a924d6b2d55d5b23)))
(b 203
(k 0x364db31423ca74295238ad4a54741b7216c9ea929a608554cec28eb95ad0e5b0b06da15525dd2d28e5494f3b0c2ad1c56b1b)
(b 181
(k 0x1110d98891253aa45398a287013b55754d4c2a4b71848b5aa1269aaead4ec51d6a53a16248b32d59750cad3095299)
(k 0xa3c465b43504d3425254756356d57088bd552111a19f5321b3114251d4052d4c40a747cb622849414b50929e43435acec296f5549322ab2d50543445214c4a1a024cced6b1b))))
(b 181
k0
(b 75
(b 211
(b 95
(k 0x24a751fc93355573dc7bc7430dee70aae4653180c4c4066296830e8b29a19b2929254b51d07f69c0676abc2c4056604ac31fce12a54a9288f0c3968ff01424d54546b2c56a6c9eb1b)
(k 0x9525ca31015fa5a70a4a65a949488ec2d1b3557e92943049e3e02479631b968bf24a3fa8cc32c4f73542172d61a3a939dad49d8c7cee16519b6a1822f1e7f36cd932e36a9))
(k 0x25abb0c480a22a1a5a25b8f8d859c0493384b150e76b50d93268224a6cc447d42dea709216da0216b3b31e52c6cc936e5aa9))
(b 111
(b 105
(k 0x80cb525474e10858db6c23ca78aa5ac3053c8512459263072750d1547a0311)
(k 0x4ee235329434e4e49a5a809134b51b5554e5d24a70a4e8596669880c2cafa5b1b3654a2171d46c8dbb55521c36e7696c554e85))
(k 0x3e99285047b0d0a3da026394ea525a24ead294f5888fe2edb680aa4d3)))))))),
(b 87
(b 113
(b 151
(k 0x84c2c8ba170d4b5272ac0db0b7291a3da625596e1554791ae54c4ab40d5e072a366ef740cfd4c42162281cbc0b6e55fc2d4f212628597e4391a024d6e228f4ec0a3112351f2f42467c2d5f01)
(b 81
(b 106
(b 80
(k 0x81cfd2f1844bc63153ed0b10b455363e5094051a49)
(b 90
(k 0x1fc266d17425e8d228ca2ea2625144194534bc67469f6558c42dcba2288aa14e92b9134bcb7404d540d1a49)
(k 0x22c2c733551540c7f124ab022a1597a16818e4262088a44509455033ec423f95c1363699e21184492b90e354e54cd0315c4be2a729251a67)))
(b 102
(k 0x3f4fe4b9d2bf081a2c7f7e9f274b4d2f0ce74a222228f3fb948891a3db6c8a99b4dd3f52d3b909d2889f6103013947f2ae5f09)
(k 0x8f424e504209e051c81614882338ca11372d1d0b097228562998e33cbcda1ca9731d111112b99cd532c3625f573c5273950b1fcc20576589e8505745a3c3d99c8d1bc8708715c267f24a6cb7)))
(b 191
(b 116
(k 0x19ebb0978590a9b23c7f354b7085729b65b8fe6a91ea71217288e398ca249aa3591eaf)
(k 0x22dca8899616ef96990ead23c1fd1e429163391a3da6c228379052d14cf942a22454f63391e46abc36e1a8a83fa15ca478f607f7295685c851544612a7))
(b 201
(k 0x9b93aeccb25c93a2280abc10ae5a3a2a80a12a72ac4bd5a1ca9b42515404d344481a126da22a72b956038c05a68b26c974ed1112f84a22a7988808de5688a7c94e69abc9731d1a1b)
(k 0x445f681a6c4525cad0a77d9ec3ed4e579ca24afcab)))))
(b 105
(b 71
(b 116
(k 0x80a7dca6d0f4610d347adc5b06d72a0239823a35aa1e8788f46d859130c4450f4fb47abc80a1684a2a4f9ca33d1e699e26aa068508aae64727c8f898471ec9f23d9e4cd174dcf55ce129d)
(k 0x1b4612ed3540cf136c5331c9d137425133c71e0cf36cce8e6d890b4d37819f63086d2bd093d4e7394cf4d50336cd58bbe44e9ca45ce536c735d8849eabb4056e6382ece21333c6591c67a3d5f11))
(b 191
(b 116
(k 0x13b8f0247a9cacf3ec2b8c66785398d2f4e9f63923c445ca979f68a9e220697a74a73947384914d50e55196e8d)
(k 0x1178f849ec9f0241b26d3183667a045790e424e5538e43e56e578f28d2121118486c849cc855d9a6102db21cd323d6e45))
(b 201
(k 0x102a7394732bc8b27c611118991597a063959e450e6579a63888896eaf36cc22c946818f28d19e288728191a14f0d44d010e52291b110851cc8abfa3a1241)
(k 0x2133f3dc42666288c38f06189c9c8084057e6d8499e938f5406232f25a7aa3289a227286c98c393e4d3394711757f47))))
(b 116
(b 71
(b 114
(k 0x136f125c2b16c7f085c24fe319164f93685266a3a7624301758478b9c433cfe8f26a8aa1a7a8445cb59908adc85154e4e54361267)
(k 0x4048f10b455334b61290840e13014858e3388e44daa47890bad4728f1311184a2667c5cd57aabc9b))
(b 151
(b 180
(k 0x10abb2bc9b053b94d94253f3e4c62bd2f4fce22d70b3dd01354fe5107b1fd4e36c971fd7657867202af36d113dcd525cb7378e49c8fe29884a9cbb364ce389468d)
(k 0x7a85118d0b53471466032f21686a8a40c5daaf2f4ed6f80a7f09))
(b 81
(b 47
(k 0x539bd0acf5651540d0b0fe338f72105dcec92115abccd7381c241250e14786ccd3f49d87339aa124f7132124d90e639463d88490c7f36ce95392f2f)
(b 59
(k 0x42440df280a161e890cfd3384d9c3114e7299e2e70b849e32f)
(k 0x12724e8e8fe395011fc979090384d9c3c71e9f813b3b0e0c63d8c44928c79aba4e3c4e5404f5a3c4c23c8e2b8f628ce95392e55d8714e132f)))
(b 191
(b 89
(k 0x2ecc71145320688a3c7b28c889462ae4d1946d164ce2286c578fe2989241)
(k 0x1832e72f40ccf11e0d9365188210937a148f67884b1cef23cfe2391431d5784936518f625f092147b778212675d946632bc7f1ee4239))
(k 0x3d9fd272141fe424cc809cb2797944a3a025b9475d95e39)))))
(b 114
(b 151
(k 0x93c04389968090e4f888c048f469b33d07299ca74d6026ccbc8ba5697a660ff17445014bdea9fc2419cdb4089f22c7f49cd22295e4d8db124af1c4411151b21)
(b 81
(k 0x338e47f1b63f86759e8e81c84486069d8c288c24cf147439563393f130c72b88a18d1e3393f2f)
(k 0xa72146708d53916639f24291e2227321c8522cdc711848491e4243d68e8b9c4d53f43f1b68f1177a9ca6da12673784dd1cc71c48f40d162770b44c6dc9cc269)))
(b 112
(k 0x46abc0d301888cf235177cbd4a71214550d1ce6e0cef534a024389f19c3922290a2a65a1a539ecfb0908f7a814f0e86a328d486026581cc45613dd3f4cca74341ed5e53c8612eb)
(b 106
(k 0x1013e9ec404f678bad2d29cab3e47107d406124d8e2691f28d0189ecfa53b0eb98827587b1f44729c6f2887b07a9ec724d8fe7d11ca32290d4044448e3ebd4d50a63d98e6ac84d2cb)
(k 0x7f121658ff094548727c8d)))))))
(b 83
(b 151
(b 113
(k 0x11f42c0bd4e81a3e2ed574fd3b4bdee4c6172111e3e8ee3dd0b1865ba5a518ff2f53c04f52eea7a7e4a54baba62197394c501b593185859a349723c7b28d3123e98a6def0f)
(b 97
(b 110
(b 162
(k 0x21cee591c495104519aa17b45aecd528eb24445b28cee7d1fc564fa0b36147d76868531fcee73)
(k 0xf909b95a5b114a519474db0f78496e4d98e649b72116b8f9ee46a160fa99e1c715ed374848ea433f1e284a669aa428ec3e870d))
(b 114
(b 75
(k 0x222f54cc27e328f8abc251f4bce63fc053f0f736cc325e7a749e296aea8e96147d114ae130f133aba8e9d92e1d293424973e9366d97b4fcdb5cdef21)
(k 0x809fc8d55d3f1eaaba7f0926c4ccb29f8826dc840e66380a1a8787ac752b47d574fc4463e95c3d2f849591566927cd94fcdb2347f9099c073809fe7a9091f405214bcf54348fa5e9bc4612c7))
(k 0x4b58e659aa8690aab1ed0128c3d50d8494e3b8a8cbc39236026aadc71)))
(k 0x7ca3e42699ea96a5eab156478ee4fadc9b)))
(b 121
(k 0x1cb11475154bc9f46aacc328c136a3a5a8d3ca3a3e49b4352d9b9fa9d89f85a5e8facc27d9e9b8879375722c1f2f7abcdc9f3c83985a5ead)
(b 113
(k 0x235ca4bc3d2f2ac235ca0d9f28f872c4519435153e51f24cdc43ed69d8f70b0f924a8e97a32fb)
(b 126
k0
(b 105
(k 0x394db1117a9ca8e9e27ccdd1f0fb42d86080b0e8e30b963e5b9a4a389bb3c33c9d618f95bd1cd2bb8c363cb733c8b18426e52789667b96e46d5cf30f)
(k 0x21ea76db0c6931c39a161368531c8d9b885ccd3723e878121687a22d1cd2bb1f48590d26db63e90eb3))))))
(b 105
(b 116
(b 154
(k 0x8ad650f2344ae02cf0692364e95d2c55e4e7ba56b9ab69f8479a6bf13)
(b 162
(k 0x51d364ef7454b742c43d1b2930cfb44c878679677352cfb3264f11)
(k 0x14596b0c8f22e86b642571144d174799e7ebe49f26a9099e7a9f2a09866da1a7e9391a57b4ad5b3253744e2e43d2b4dc8a8ce6c94f2115787a4f4b44e22e5)))
(b 121
(k 0x1f2cb22a2e91622a8bd5d377c9f67b144458a29f0f97d93e69)
(k 0x1052d26d573e4f5444226c3729ea7dd2c889f27a95746cdc3993e6d8f929c6f175360f1abc4d0e26d1159843add1b0f1366396e1177ca6d866d99e69)))
(b 97
(b 116
(k 0x23b94f94050531d174b49f56480b3cf108f3993e9698e51a2f131c4889fa469b629d2d23c9b7c90d4b6024fd1540431eeb0d4b48f26de2b3)
(k 0x3241ca8d3b8ce4b9b653ac48731cf5364f94b49b28c3e51e539863e9b26dadc9c9368c9b6968a3a4f11027727cf91622f142cdb3f4a73e51726e2228a9dc9b436561fa1d9da7e8d649b2b3))
(k 0x23c4ba2ab145cfb31c9b34cf9111399f2248ae9f92d7eacc445aa0af01475177e8fe6d94b2fdcaa7)))))⟩⟩⟩,
⟨⟨⟨(b 167
(b 116
(b 87
(b 71
(k 0x479dec39547f424ad1152a8fe809a6789ee9f1093f8ce9b)
(k 0x1fe0272926c39b24b890b952f34d0925c22b134bdca809ee9f3ed8722954ad26cb904bb9642849e26984ba6d724f878c543f9b24ba3b2123cd34bcfb4348b37))
(b 93
(k 0x4cc3f8fb1065f7339c97d7c4edf673cdcc7aae212b14046139cf112980a3a78a128a956e64cd87212fb39cf14549dd5e6e2dcb324cf711526e86611961e39)
(k 0x1467f0611ca1228926096bc52631c4c24c6178a6d012dd0934a5e7dab4b31540d29f3f95a4993306c391a49b24f0e2132126eae4b5013651550df685)))
(b 172
(b 171
(k 0x1e35907ba6dcb214f4fb4249509b729e23dc9b849f743)
(b 121
(k 0x2bd154242c6124095a78a7cb31ea638ee8aa1ad9)
(b 191
(k 0x15784a24e74e42af2d84a5ef52cd0d09f849b6225574d5ca2128955c856c9672113e6d85593ef56ca8a98a86fb)
(k 0x22c8aa6c425ea22a22a6dca9f2cc1cb21a3a12a2a5e8aaae2c72fc395415e894f5ca8995a8c9eac3855e6ac3b94f14d890a251701cd0d13572c53b3d61269))))
(b 88
(b 186
(k 0x15a5d24cb92547da1e7520469087a54ae349fc728d257a2a6c9a678a0289)
(k 0x8921e8aa12f13ecfd1214d8fe9c9eae50fe56c045162e80a26999f73b09b8a9ce779f6809ea15a4da04fb64884a04f7124951d61e06544a7cab2ec75214d357))
(b 186
(b 67
(k 0x4aabc55d0a4ad7cad13656b2489055c251245d5a9d8e7225366908ea6e8694a130f)
(k 0xb3828eae721ce52bc974249b1094d96242976418d27f0394a8f24d992878d29309b8492e318e63f87f26cd289))
(k 0x23b0d395012030926d13)))))
(b 147
(b 172
(b 191
(b 146
(k 0x96a6cbb1373d2c42361f4b4351512dab912a5aa2589172262b2f023db66a137557c88bd6e2a9d822a246b2b45f2c5b321)
(k 0x9ebe4bb2ccab4c429aab45dea5fa62d928a47936a8a1e639f213b7dcb51d535177ab0c1f6af26c897c8af27cc3484d926d177a9e315))
(b 175
(k 0x14930cfd0fb26d92c3a322af2b87be4db097bd70ed915387a2a9687761e5e1935b90a26e5)
(b 159
(k 0x14b1157a992ada972f3e4489867e9f264a02a5a633b)
(k 0x1cc4553e59b25534ec34a5a4d9e2b9c4c590e553d1a50aa60e595a34b33bd3130c3ddca8a9f29b3c8b30f4bc89080cc6969084491b4b55d21365874b656598228b2852dcc997a7747))))
(b 158
(b 175
(b 82
(k 0x5449b69d0450a1e4dc34313674da26f509b5591e779fb21)
(k 0x1434da26a69f6af2dc5585bc54d34848925a908c29b31d5e7e977592cc3bd2157877a4c374d96e7da9a7e967470bb5789322c374da26a696e59cd411542428f259a9a899f6c3))
(k 0x46c65294555f4754707ed5cf32b23a48a8e8c9ee3fab29a98678a1b3704db951578a4226d3d50459484792ce3b0f13b48878d7eae61aef13047c550d4666e89986fb))
(b 116
(k 0x45d193d50f44c565ee86890bf49b8ba96449171e48989a5ee54149aa5297a427e9667dc041869b87898d5ce55de267e96697bc4227294d5434ad333f5374beae7d872a349b4bcfb2ce2f15)
(b 88
(k 0x235494b513034c4d358bbd529047d361ef122e909f6fd41444d0f46966909f7010acb962e9b84dc3d013c4fd3244cd0f4f5134851a69414f53ed2f4deaf15)
(k 0x1a6fd43486a264db94d91fa8ec0451a426da0a599a66ca2a22aa6c3d0d44de280851a2e8d4847f50dfa29b0f59d1d3f53b4bc3252f82a267ebec44d0daf90f729fa59c5cc32d)))))
(b 162
(b 159
(b 187
(k 0x14b5bc65de47a2aaf30c61b4c58d732a8468a2498c242c4696bf0e64691e56b243be228ca2a6984571e9f2b4af8498691)
(k 0x14b98a5b114742bd43534b724d1351e628e898d2c932fe530f046b25192fd4388abe48a3a2ccaf30c919489f2549184c7c4a4fd5fa3aaf8fd2149f1e4916483aa45a755e133b))
(b 87
(b 166
(k 0x2aafc6952d0305fa227aa428d1a55e0ca889ca552053e4595b57)
(k 0x2fd3359d474ad3b3e47a9ca95827cab11a58d27f07bafc69c393b12faba42bf0f5ab9ca9da0711a5a3410f4b7b9fa2968f3968e97a2a3f469131889e27ed2eaf13))
(b 79
(k 0x424bf0eb131439696259c3cf940c1674387a27472b40aa938ca2a11196d2ca12b656819192b5092132d126c989852d3f1128c5fa5ab32b5132f256c261f57)
(b 71
(b 207
(k 0x2343288f18677184f71169da3e7b91e6546abc810fe11eb719422a530ebdc7523e4597e4d4690a9f1095ba7687a2616f1f4d529424753b87f4c5093f4e596a845b872c44fd469e261a12ad)
(k 0x8d1cd0c7544cad))
(k 0x25e951d4b12449344cad)))))
(b 157
(b 171
(b 158
(k 0x4d9354855a3a89b3c92b570396428da1a6717084a1d76478d25995e4a921568b09a47f4d8f337)
(k 0x56c56ae869770945c2af218aba40bf35cdd8647a2af10d22426b2c449254ad165098f8f24544d4ff215f8ea1318a97626a5390d5d4f0b5a3e4258cde22e5))
(b 174
(k 0x81a661dcad23d1326cd2978ea08dcdccc4bcaaa6a425da274b4451357046b0f596995e3e5922aec39128d7293717)
(b 180
(k 0x9ab4ce91567eaee8fa2e05544abc972ccbf34cb79bbe41949bab84dd5d09254b11e551104592b66e699762c73755e2e2af4b4bd174443f87f2ec9b426225192e69a328bcdd12e5)
(k 0x13345d5f3258752c889f255a7737))))
(b 112
(b 158
(b 197
(k 0xbba7a59a6f15424425564aa7a56906449770d15e5697e44a13210af9b9214561e69a2efb)
(k 0x12a509de44a42af09bc555ebb10f578e677abaaa9125d9b60c9b1c5d3d44c3dbedea8f05dc75568a9de50844ceec921cdb0c98ea3efb224d32fd1f39))
(b 174
(b 172
(k 0x8b8491a7d91ec9095a6f094fbd4890b1c262e2ae5092469214ad9b864a5e8d27c8b7d92f3ed170552491f3744966af)
(k 0x9ab64bb524fd40c15e69becbb45dd281a1a7ec7c5692a2f8494f92e598fb47897abc8f27d12bf))
(k 0x872cc90a1a578e6649fad92fc3edd27eb4cef3d45589aa72f550d168782adb6bb34e3e8689f5f814d56af15690a7c952b4fb2ccb10fb4f95a4a95e98aee2309)))
(b 87
(b 191
(b 174
(k 0x12197a2ee509f97afc910454f9768ba6cfb0e555d213d4915153e5095639c2431e393587ac25735098f9091e2127523469ab85561cabded9f66d9350d7305597d2c8aaf)
(k 0x14c8147490be4bf435311099894b56cab55dea90b64f1057aaed94d4f97a9733e44525e50976559463fb655716397c2642e5))
(b 159
(k 0xaf8a9ea47a3b2f44ca5a769797e48a12d945cf9)
(b 175
(k 0x15b57c252f1de395933bcab4554390ab222b5b2adaf3be12899ea69)
(k 0x26e6a7cbbd4544c36696819f295c842353e6c8e6114f51d55e1098ad2c2b6f5848b9a2ae9425ca78cbd034ed133e4aa4857340cd357))))
(b 159
(k 0x11d0bb558ef23d5ef927c7a95e96847bd50d31e82072c92bd2dabb64b1)
(b 175
(k 0xf53bd0f50d0d44d2d4bc23dea34b0e9ba1ed909bbd6b247a268689aa3cbb90962e5)
(k 0xe5909225195a5896448686a59370f1ca09b9ab94d9324f93c976364ef3d52d40c749e24854b50d3d72c3cd3571422af4b3e53d87a5e1b234b94af56d2d1e64337))))))))),
(b 114
(b 136
(b 115
(b 148
(k 0x8bb04b709987cbc18cb7439368fa5f0306f21d6e4c982fb)
(b 176
(k 0x132e73747342c4bd323bd3a39a16449056ea1c4e952588ee4a922b7)
(b 85
(k 0x13744a2f034949da46e74ad1f2dcff46c45d3659c2c5993a889ba5b9369b911859fe0f659c451f42c7539c997dd0c888ea73a8a216739bc993756735)
(k 0x21e871d51742c4e83ee76c14c95a264b12b49d4692a1ac892549d1ccdd5988d2251724495264858e68b912b39a9dc9b))))
(b 103
(b 102
(k 0x10a4d8a6574bc4f05a9549d40d0b299366b9bcfd12c971f6979fa81873a1f534d5270af2f8287ea1c4be1e73a34b9a188d8ba161fb0550d1747d0b429ac45d6e819454cdfa4ce5e859ae7b)
(b 147
(b 187
(k 0x2637d3db7d512354359c995dd194d4359fa2ba0644ae51f)
(b 160
(k 0x6b1121c4f64693a3e9993a60a640d685469bc06947c9e768f847b7e4681a5661)
(k 0x42c8c40cdf2e5ba3786fa1c8521967534653508fbee468186e9ec614d51f2e62f412069d0d6248234e643ccd0f5998247a8b1d)))
(b 137
(k 0xc28fc5d1d42c4c57749d4352c3f5b51f465f72f2752326246a1a8f90a3d9722e47b8b82a96cb94496303)
(b 112
(k 0x222428fa3595c1ec4e83a068f8a1c451f40d1720e3ecbcae8f1d2409623d91a11788a0edf3a5034651f478818e54342d0a449bc3a63e81a329791f4be0e87)
(k 0x8f50c852bbec2164f0342c26b0f88a0692a1a10b0b8fa742e62e939f69da168fa3205774a6c8923c871ee5ec1)))))
(b 91
(b 159
(k 0x60d0d1b1394c96e3054f1735d0324e60a76a1881a14df4ed5f2bf435396f114642964e8f9be74856c451f5b84c8ef1949c0ceab4cba45737d4f2f)
(k 0x7ea3ea743c132a56093a5bb1426e4e304fd3be2e87a3e7aa2614cf54dc2e51a7aa64a797b9cff08d5396e4e8a77398b03))
(b 97
(k 0x11f1a66e1fb234cace85b9c2cdfa85a1e08553c950b44606b511981a6a60883ba65ec5)
(b 85
(b 147
(k 0x3f5329e8c2b3132afa869daeefb11a7d98b0359c5987ebec9b4c8e317)
(k 0xfb88c5d0b2cd233f481a7853add2546d0b8f8e2b5093c450b30abec51365b88d224a526d0b2cc3391a4d816777339363dd56225ba16a75ac0cdd))
(k 0x5ca0606e70a56288191efb5a92a6091ab7))))))
(b 148
(b 91
(k 0x2428793a5593696a36a724c2f51a8792f819de79a422874145d2309f29e332f46df6b708bc3e5a53a76c10a75497a5b8bd2752f818aac3c9b3052f4b5e650d3740d3b19d1748c5755587cbdf711)
(b 103
(b 163
(k 0x1365ba9c895351f10f5391239c449aa3225f692e47d485be53a3edd)
(k 0xa79796f2345cbd3042b840cbd4e137551ce230f3f51f21e36a2e5398243cdf97897b3426d4e4e8e68ec3e230713647c6d5b8b6449821132343c73304a52de22fb))
(b 115
(k 0x8191add040b049924cfb40e1e44a6c1365b8b70f799f68186ea7c4b5f6932740de9633a6e22b5)
(k 0x22452850e46fb14e88c0c9f5aadcdd3049b1cc6d10329c87295133058a4c8469371714e88c0d6a9d))))
(b 133
(b 172
(k 0xc7528e65caa4852f5031fe54a1e910a9489fa29cfd4b49b47d0a8797a4e8214fafb354b3274e6027c6f277dd0473555355bad4f3)
(k 0x9d10353a768fa3a971224ea364d4912950345cf53cdaa7fbf4879f68197a0a97ec7d272151729d035a9e6b7))
(b 112
(b 163
(b 103
(k 0x1195aa249f04fa4ed55a94a7f92214f0524632839a4504891cd6a1fa918c93e7fa1459e6a7ea821ec8523c878ba3a9789aa1c634f4e607d6ed4c444b2538ca8545c97c1d3edf)
(b 89
(k 0x85334bd12f669be34a7688a1e8b93a913fc8913e53a2233aae3988c9aa4d1d54b14190d5d1d4291241d1f495114f53ab5)
(k 0x17ba09fab543c47c91a097a7ec645e96a10ab52254a2aab54f52f37d3a63)))
(k 0x10266a5f231b49d3ccc10fb919febd123939e68b9176098a1eb5f1438894edf1a4f32868f97b19305f69108fa46327f9ea88a2e29c5726a91a1c671cd114287d9f44654ee74bd0733473445bea9))
(k 0x9aa6d394954d2451d1fe33a1e4ba42639e71104bbed6226469274873bc7326ac17a9fe8883990e9d1117da4a932a56afd)))))
(b 136
(b 115
(b 74
(k 0xef2d035c15ce819ba879f68d035a9afd73a229789db9df69ba1e2147785d0cb71ba449363b9f63ec6b5bc7c1de224d96eff)
(k 0x42a6cc147cb70734289c93d35444ee58a9b2d284509ea23e85444ff359631d0ce47cb98eabaa8a3296844c351921cb1254ab28e9a5b8ee5f))
(b 147
(b 121
(k 0x57b391a7d05747a3a8b08fb2a3a9aa9b2d26b11077a151285a2e389531f)
(k 0x1fe8949c5513745d4354d1240a153b48c142a74752f48d6e7926411f03aaa3e9d11d5b813cfb3d1168f8df1d3fcb735a5a0551f69a9a89eb74b54e58885224fb05553b7d1ea9))
(b 111
(b 179
(k 0x3bbf4d728d0345c225ba2d94247aa41534f8883f64b3d23d0b53a5a8ea36850fd44503378a6bf51140d1e9d)
(k 0x53a3cdd59d0b3049d43c8b9364591e9f93a45d4219254c451d87d0c43d4e4e8a7446068d))
(k 0x4749d1ba47c37e3e168e646a3c775bc0c990735ca167d9ea879424e8a5c0d0f4bc46a845690a7dc7cc9479621175ca16429f66f22c8712f6f8968f4b54ea9))))
(b 133
(b 112
(k 0x2053ec92a47d2941f5fea1)
(b 115
k0
(k 0x35c2c8f47d193eca943ca7285031437ea168192311740e9ab2a529aa8c6727d4e8e891a06fd14d3ee3e87a2e85a068e845e5a8ee0dfe4fa8daa10a6aa3eb949d432648b23ca127c47d0fa1a7622b5)))
(b 121
(b 172
(b 155
(b 98
(k 0x66d5d3742c812d4991353b96a86a754b08122d36478fa3b8475363b9cd32c1)
(k 0x205824f22cb716e4c93a8f25c08fb1a649d22a163c99a5b8af430ef5aa2e9399a8e9ce5bc7c3b9828b93225d1e8ea4e5b99a8d))
(k 0x3f50b2f5174bd372169b96ecd43ca90ff8e8de9693e6683fce69f0e77fa172d3bcd481a3e608b65b95226b054355547dcf2701cd9a8f1bd0b27d1287a5a60932c7))
(b 163
(k 0x8f96a23a4fa2ca344c2cfd14da0816d528f7e9169e93e13e8b26ce35e4ff9a844b363ae710b3b91e0eead668669dd12b7)
(k 0x2d4ef1f49d173cc3ba2e5e851a65e6c123e3b8b649d4355d1f45d2d91844cb546e7)))
(b 115
(k 0x8e9acff534874b496a228e8889ae9a54ad43ba1e09f44c448b4956a6e89aa5ca34747fc453703)
(b 163
(b 141
(k 0x1398f8c223d9a47d3a89214a527c26f4d978734ea2e29a5f2749f376827e91f504732830b45e3aa10734f94e458de4290e3f4611fa7307c8b12d1ea9)
(k 0x770a935854ae4ad4794e3b93e2f8be9cc888fb1d3f542ff1354f8be8e952a5))
(k 0x1eacd04723cb97aaa4a149d173cc5081ce8d45d1f233eca354b7ca5)))))))⟩,
⟨(b 121
(b 102
(b 159
(k 0x4b53144555535474a51f45425ebf849fa8fa8e5794694bbc245fa25e6d1e4911d62285a3c1863e9da62276bf858469071942c84cc65ec3)
(b 82
(k 0x3947588a72468daa894d13474ef27425eef394d9889dd0b09a96e4261aa25f89391e3313d61cbe2251cb44463e276129aa267b9b267a3a77a170d)
(b 118
(k 0x29a266312931c24d34c49f063968ee8d)
(k 0x1133391afd089c46ca2227723d1a69abcb32220dc631e4338c63ca7436c2ca68ea7269c242761a3ba16899ca69a8c11b637e8b6aba7215b551dd2f27d3a85a62cf))))
(b 110
(b 97
(k 0x11f1023c8e247ab47f4347d1439687d978e29da4eaca264788ecb48f8f91a8694c3c4e6435294e5469a89f47d9e848a3cac37c9cf94be2277)
(k 0x47c7c7349cfd01ccee96c450547a128ea1abb896d450d20d056183e8e509778849f6167f1fa3b91e0ef2f4368689a2a106fd0ee8f46a1610b3e91e533ec33e16774f90b4551d25b2125e95c45b275))
(b 106
(b 132
(b 167
k0
(b 187
(k 0x889c49e90e8ab4eac94d2923e23986438ce8aa42a1809d42611dd1a4fd94aabec142c323c711f54588a427f)
(k 0x2c73d435210531fe929095a47c9c75a922b34958d4b468ce9083bd25594847121c5b1bd4b3fa2b1f1578fbec526228aa6a155a4d4d114ed47789f713)))
(b 97
(k 0x7ca129793e53969f46b23c33e5289a5a9aa9284a5e7a94747c7150ceb4b4abcbc3f99e31c9e2277)
(b 82
(k 0x2231f4c51d4249f0c761a169aa4247a3f2d212fb05559e8f4d4a330cf5889dc9ea6277a170d)
(k 0x23c4795a1f5f66992f14cad434fb38a4d0933c8d1dc1f70b3bce53e88d38846d8cfb479293d41a51e4693e61c44ee75))))
(k 0x78a0c779ca85a3a7f4f91ebd038b0c7f3dd0b3b942418fa3aa8c613549d021ce2c36a99e4f855ce2318ee3390ec323d2733c408a29f4e80d27772b3d26699f6ad))))
(b 151
(b 110
(b 132
(k 0x4a632828b686a6aaf08fd3622aca6a7e9fd0b20a93a1a0c239cf45b20e3e85b0ca3)
(k 0xa31acfd30c2565f619a6859d51f081298e6ada1a2a31d4452b425860774b63e6115586a2296a42a8d0dfa25a869c6167f073638ee10ec32fca69d))
(b 118
(k 0x95a3e86a76999ef4b4649383893a498e67ba62b8abcb98fcf51d42c4ae223aa1686b3cb18414fe7aa9253544a78e8ee88a4e8c888a32af6acbc3d475434772755e07f98c7d194354f09)
(b 116
(k 0x888ff2747c1de4e86a3ecf4651d2750b0fd42d4e6c9a6479163f9ab2110d538ca2bd3a4482436b57a247f85c240ff0923c7329894b94ee4e898abca31cc1c6c70b14549d5e9d4491f445212c5ab2f)
(k 0x3563f3d4a4a716b98a23093e40fa9d3f82430b96d0d31434e527c6557b14d934ccf03b9d49d5794e0ce3b94e75679a66aac48d08744a16232e542ca5ac7319783fa1e3eb9))))
(b 91
(b 159
(k 0xbf44c2fcc239abe96a86232a794c7d470c3738c2b58eb3b01c58696c457e8e95d699aa90a2a14f294749f1ce332f186454ef30e5f09)
(b 183
(k 0x5c95f1934c2b51a3f99ec33144394e909b26184f9ac6127429a42a7468c3679a611eaf274febf)
(b 187
(b 231
(k 0x61ca53917261c647f2f4f5073588ee478a730c711cccf2997a9c91d444febf0bf30e3ad31624ea5a5398613e7530c9d0c3b1a92a72985fa755b09)
(k 0x1aa3a91e5395b7717a29c7f2f6ee6997267b2e4103fb0d4e67972589a65e964297752b622e718a5f9863f9a671))
(b 179
(k 0x2e429dca69861cc6a7849aac328e67a12a58e733c27d3a53c270e6aafcbd)
(k 0x46bdc7112d8ea3262a74485ee38ab267a874739c51d1a6297e4ed29909ce2c4a75dd9e1629d50cad17a3f93a11a535395b7784cac13abf4270e26ae7bbb4e30afe7b87be1e8f13)))))
(b 81
(b 106
(b 187
(k 0x119424491196797e3f9ea7734c2fc4f4d53a4797239a3e779266994f2d024afcd34693a14d9e77a164250b6bd8752cef3fa242fd09859de47bec19d1a3f98e598b2ca4f15f9f6d5)
(b 199
(k 0x2931147d1d059ca61688a628fcb442e7a67a963de26909f7193d4d3)
(b 211
(k 0xa5ca4f7425354ec969e27ba1a6ac4cfb212899f70b)
(b 223
(k 0x899de22e52628fc24f5)
(k 0x23f5744c4eced433ec2ce4e89a127da8611b273ee764942cc3a3eb7a7689a962131944d114b6ae13ab344ccf939117d9274c4f14d53342d4333d1f2ae9da868f9f63ac24938f)))))
(b 116
(k 0x9f2cc4bd669d29c23c9d53b3c1250e699266c9660be133ec4f5384f94d3a39a8c59a1a85a267b9e2277131ccf73ed1f88842d672d8e885ace122cc9d1cc3993b093565e7f)
(k 0x424425ca62ac5353c4d924c8f21ca13d4d331ca307f5399e51ae423e3aa8dfa8584eb3c7f3ed0b849aab3)))
(b 71
(b 106
(b 166
(k 0x30d1f4e8ea44e1c276667ad5cfb18f999212251d4a4fb4b6862338f58e770b)
(k 0x4455949d333dc30a668f9113f97a38d2d1d42c4557e7b9a72128e4f5274b58788abe9a8afcb5314d4d378a2a1874ec64c37bc4c61a5263a7658a2a69bec24f114a4ee9a8cecf))
(k 0x11f0ee358e632a7c8924cad33c9d23c425ca6c90e69ac410b3faf53e4e8c342d1f49c71235094854b569f6bf))
(b 51
(b 211
(b 106
(k 0x275353dd090c2359663896cd54bc859aaf13ec4b53a729aa7f12950e162766646a968a8bf3d531898466caa4a63873ee5e0ee9d3563ec3)
(k 0x30d0933cc71fca72cc8a97a2a2fd42d6656962d30cf5391639853cd53a6a8355166b7883d9069d39c771063b8c6a7618a747ce544cd51cc8ea74febf))
(b 201
(b 106
(k 0x3dd4d1fd355264e7d97a0eb8784e3c4454993a6a8487595a77770637b9ea44d1c07f46e1dca0771b8c63f90ebf6a8ea7a83891ad51fc851d5872f)
(k 0x7a9fcb92c4a70c32c57a629165c99e3fb94b32129aa8e3999e27cb329e22455e218495214212798a8b6a739d86354a73f4f751d2f4249f1ccfebf))
(b 116
(b 187
(k 0x2242255e42b9494b54889ccf116339cc238b0c61a22399aa7f089579864394e29e7259885a24fe9d)
(k 0x4871f0947c07f84e3e17333dc7bc9cfb19e84a3ebb92790832c2e26388c342df73b226a69f629d1d444f790a5347))
(b 106
(k 0x1274bd3b11197a76939ed0b082c2e76949f693aee7b888a427f1ac8997a7c4454d4a65a2425b1fcc34461343252277114a54351c7f318c38ea671f)
(k 0x394ad29c8494ec32c4cf2e4b30fd3f94e29d8678962d3)))))
(k 0xc3424b129c224a7469626297267b94b310aafa3e3891a448c2bb861c7c35586638ee8d50c9f224f5b2889065aba34b347d7aaf1133a94e58a3e61889bf4c3455e297830e27574bd2147e12d3))))))),
(b 133
(b 172
(b 171
(b 103
(b 174
(k 0xa70675997653d5445b942b5965b9664bd455ed495857673)
(b 102
(k 0xaf48c1035550d5a969767dad52f15a5db949d)
(k 0xbb2d4e515397af695b541aa675d8b69e99e37997452aa0673fabccb6aa5a4e85db55cb35095aae8d2754308f56c7e46073468e2af27d1f2d4816a9feb3)))
(k 0x7dabcbd24c7f3943ed6a8a9425e8479aab559a5e733142bd6a98a2a6a95a49b243555e62847ea6fb5a966b7))
(b 155
(b 146
(k 0x3c91256a7ca32e48f314356e644aaa12f4ca4f5544c8933ceeaf09aa25275793e56a2abb25e5c97646a26a7)
(k 0x27c8fa4e7dab624e89264b36a88f315572249d5c473089c1b5449caf4d96a62af4542deaa8ca5a659270d20d597d55274d52d4c97a629dd5e23c7f2751f2f566c9))
(b 159
(b 161
(k 0x1772f12340a9ea1ad489053d4e5e488e2a7a2aa90b72d53e2dc7157922bd)
(k 0xef294a74c429f134fa62a1ad416ebd4f94e8f9325990527d315fd4a554bd1dca72d48924423d22c557c8c919222aaaf97a62538a9ad4a72463f19))
(b 179
(k 0x2329f1233f952af0c9ab952e5454549ca5185b9dc934d55e0e29d11c4d2dc5546d3e232cf5653d2dd133952146d4e103231dd392f48f21566b5)
(k 0x42abca1c8424686a944c25aa715d5e64a2a29c7b4ad4372cbcbd)))))
(b 178
(b 179
(b 111
(k 0x27c0614650eb75d89321c6f57aa4a324acf0275478f3e90a4c8d6b3)
(k 0xc94c4bd48c48dfe1674ecc54750c4d6cea1c8e1ea94552730e58c7d49c38a4eff464c90ad2f686b3843dc53532549b5c3d530b))
(b 167
(k 0x2870f4bc9948cbd0cfafa46649e6978fb3b232e302d97a57578e6518f32f53557d2f17586a6a97946acaa50e67851ad43315e3fa7c2f4deff33d672d)
(k 0x59c899193a98abcbd276aa9ea2bcb34bd3196a2af33fcb513154a5e4c4a31fc73087578e651a62a933c3996a51992678fe409e6508f25ea4ea3ace5a4c40d2939aad4a12f49f71a2b0f)))
(b 124
(k 0x2642b52f85856c2e3e9394e4b496ab28fae2b30af8fa5a3ecd46729e1e48aa453a16152a72ccc92de1e4ca4e095a048aa71665697653a763eb5)
(b 112
(k 0xc557984b50a985a1e408a9184815a9f6a74ec08d226aeaf45976bd09542c695796617656a1c9ea629284d4a6ad29cb11047dacabd526489d3ec8114e478fa4091649aa56b1f)
(b 106
(b 115
(k 0xbe612a4531cd4d0a7351338f9ea24295859f6269fc1533511c8b38e1689)
(b 119
(k 0x4b44f2a53b51cafc3c9d2254f42c2565d4d54eaca5a08f30a9d594d47d1dd332f)
(b 111
(k 0x9d0b34e95253c3c913ed4d26409153a1df692a7a9a9660c27d23d52565132cd354ec7c89)
(k 0x30972990ad8f94e07d96cbc2df67ac9f71f8591f38ca709ed9e3e459c6ad0bb43a56719675652fabcd61ea9))))
(k 0x25a6159a42b50894faf45e83732c9d4cca53561e729ea448f5394b321ccb29e16a91665ea166286a94f0f2f5274bccb2255211348952aba8ea7a4e85ad41f69153b1437af69aa3))))))
(b 121
(b 110
(b 179
(k 0x56b9c9d2f4232aaaa65373aa424f2b4093a890d6b50b54499a09d9ed55327395693bbc1f70e9b9ce1acad2748f5484ed34af4ad13230cd4496a93952224b52a4cd1131d49ce715)
(b 155
(k 0x594f93a810eea3af423c9f4dc8d7397a792ac9791e4ea2a157273bd152750da1955468ef4d54d23d154fa643b9271568d21a9aa7cea6593ab5)
(b 147
(k 0x2a59d5351514d8ca7a19f1991a2a19b232066e9f15211d95a6e8165e46aba2a7782059e8f28c85234894564f550cfaba5e44823d5acf225352ae8e8a83cb366eff)
(k 0x919f4479165aa1a399563f98e35a2aa91dcbd0fa5a952534b545523119a68fe91b3e4e3bc3f95677b3d152a65e7f85aa7ca31dcab1fc45512478feff0abb088f2d59e9aa2a97d0e6ecd))))
(b 78
(b 106
(b 147
(k 0x25ee5062b96ab3b09799ee548eab2727a97a3eef)
(k 0x1de992ad2328a77ad52743c4c61e89b14b184cd8d273bcfe0d59e8ea994696a4e83a96b271e49d678bc9d48d47d3189872b14394753549daaa8a9aa665ef3))
(b 98
(k 0x1551cd1544cab28c39946879329781ceaa8ca5af339eca0e6374dd155eb045baaa1ce5bc64c13bd2d232bdb2956728bd5550f645374b5279ab3c5e8e6728ab12f79a3e8781b91e6ebd1e6aa7f)
(k 0x19e8791693ad439cb5274bd6788fd543d4dce749cc548c7f5183363e9596a9398a264bd39cc597d54f305ab3e3e97a4e2651324d9a62cd556e5)))
(b 174
(k 0xa32a41cd5a55a5e60a3cb704dd823739823b0457594a5a429b96a9792247d8237aa873aa521305ca9f)
(b 190
(k 0x12faaaaccb296d6aea898fe67879a5ad50bd8f9de9da2693b948e9f127468fe6a8c58998e14cab31c89548892d59e49c2f4e7b1a7689b94224c529bbc2649f798fe97b548eaf)
(k 0x22c5499e96aaa9f4bcab071c4d6a5ea5e62855c7d0f4bc6f415522d48f3ccab2a59eaf)))))
(b 103
(b 102
(k 0x246fb098c3e5691334d127419b23aaa5e969f6df1f691a8eafa9e9b8ad48d534ac9d879192763eb50b52749924c8f879f6689ceaf)
(b 110
(k 0xb77fa3c8115cab1ac9d02db2d1e4e8d6b508fa74de71814caee7184634796aaf)
(k 0x3daec4bc8f27d760e791a5e8f579fe8c95ccb2461132305b5296a319be8f1ac7b28c8b2aeaa9a89624646a3d21344b538d3557891a253938c6b0495dcd5ca67)))
(b 115
(k 0x19d551dcff2dc9b9464e9764996eb543c112854f8fe2d4bb2ac932149f4bceee5)
(b 91
(b 102
(k 0x3ec2beb539e4695a14af274f323228ab697c9d4acaf46646464df3449d97adc4c9e6669f650d2b234d147d6b3b)
(b 78
(k 0xaf0e55d95e85274b50276aa995d9727d83aabcfb28c935acec21f554f96a5685aa75233ed5eb7)
(k 0x5549d32cb92d4214f3274e7a28a6af07295f2f185765aa9a464af4d4e50bb739e66687d9d56b559d99cb7)))
(b 97
(k 0x26e9dabc9ab950f0775d84dcee29acc48d6e8929c711a447e76a6a655ee729e53aaa59a4614e9dd1448e8e779ca77276b34663eb5)
(k 0x33502a72cc994bc2bd66e71322ae95b0638abcdf1a53b7394a0a5538ef2314a5cb959a5fc08b431a4814c54ecd2bc2aecd539131f32d6a85)))))))⟩⟩,
⟨⟨(b 162
(b 179
(b 86
(b 200
(k 0x2fa8c931cc53015a8cee638d66f053579464991c08a5f5a992638d2a59225b)
(b 178
(k 0xa65b2cca122496942a32c493)
(b 167
(k 0x2d72d4bd0d52cef28e91a5ea5cc44270e7dced63)
(b 211
(k 0x2bcb5274b30c22ca8ca92442ccc21588e2198227546102c1164471acb6488847f059115425a8c1275061469ab049d24cee37)
(k 0x25a6925a3bb2451e5a98a729aad50f0b63b926588d751122338563788e13b9b9dd465792d535194bc47304b30da40b242d477729933b2d8304b6771acb116251c541656a8ca62831bdd523)))))
(b 106
(k 0x14c7f224774f5630773f96a32912369664a96c379421788e6389a324691cc5f48d125a85354537344ee49d5c1ed1ab1)
(b 111
(k 0x114d65894637acc8934c0bec1409224e83589b3b46a7c9309f409261ee9f424ab11ccf24c8dbb8c9778519f63911c16d3e51b04cf234939d9ae77)
(b 121
(k 0x14942c4d09c6f3b906aaaac41acc891822f8d609d46d7c7f4550b3b82fd75129f)
(b 110
k0
(b 91
(k 0x13a770f74549d60a7c6b0be69872bdc5f3b8ceb133cab24c7f)
(k 0x42ca12246f1fc9331ca3037cdd234f9263f97c1ccab1b4ee508fe4998e1dd62690771b8e622a2a4988d5898e2133d04499e7a418ee9d9424f86d46d3)))))))
(b 171
(k 0x43a12a3cc53754c16b3bdd48a26cbcc592a54cd42066289c8c8da1a2998e2bf3d4dd434c4ee4a95311212a99024aa4655d2f54e26748b120d532d)
(b 167
(b 181
(k 0x96bed2f2152133c24d9e4fb24bc93e5599e98c24b3109a19f6b392668a633b)
(b 193
(k 0x21429309a19a298cdd2d21289a3a98a32728b68aa6a4115e54a2a8c99e6925a3ba628ab2433d464f966b5)
(k 0xa5c6d1d3253725a9ba3651a970914b90a268d96b35098d0e129aa962c6411a4b596d1c448e54252d208da13f4b649f72f)))
(b 159
(k 0x69c6d21425434bd154444262a262a372a265795688cdc8aa3669a5a7295e89a444c42166e3289b1b24c248b7219d9de6bad4578af21d2f245432c4f25a84d4ec7744cb12bc91164d7256bf23)
(k 0x1a676a59eeab87bd7d3b9bc4c27b3bafa268c967231a62c5113151572a128d81dcf2e757e461ee772c4c54887764cbcb5)))))
(b 159
(b 106
(b 108
(k 0x43c913f43327c3bad493)
(k 0x11ab52d83bd0fa296d49315373b90f0d0919964287b1c426ae82a225596a86a5a7784461691d15212d4efa0a6c0f741225fa3993677a1a247132e46d52d0f244ca0be17ced6ad3))
(b 111
(k 0x16296cec75574114ea27715434ce399229f0b32f9a67290e37a1421e3e428ea37a4c0eea324e2a908d6419564841aec69d9a71543d3ee9)
(b 146
(k 0x1269b1dcb134c58936488eeb91a648a12a2a7296a42439265590f42447d23154dba41fd5643a623d8bec7)
(b 91
(k 0x9b1bc9724c1d4eeb121cab1fc1cd153baa213660c55d29f)
(b 126
(k 0xe6b924c9713d2d28c7f0e920a1e9190a9f)
(k 0x10f48cc704fc462a8590a3f98e50c1532d8aba4ef31e1e2e49321d5d2cd6d31c8510a5c9fc19cd69f91a6c21b454253e9689f2ad152c55f4282f91526db))))))
(b 167
(b 186
(k 0x10d2cc28cee2769b509665884d9bd212c55e1fc8763c2457a42183a1a8ea5cd4326872f5045ac5c0df438aa223fced3689966ef)
(b 168
(k 0x8aa7e96a1cd52945d471454f95ea1c8ce509b91992484fd579a672d250f064d2ddf110a5c45df1f0dbb3a32578fe4652389952679ca28426ef6af4551d394c70afa69cb192f28acd6973b)
(b 174
(k 0xb11623ba3263c24a927c1b5423ba328890a09dd049a6d2248504d50a6b114f9269b)
(b 180
(k 0x167190acc65094fa6c9334cb131c21cd38496229912565112ca37c2536af23e4d89b8c89b9a89b27c69a8b951d)
(k 0x72cee8b194dbbd5d494fd2c51d4244d943514a112357b1e128c9453f51907f48c6d5793f094d51d69c6c5661288888a6c6f0934d8eeaf3968a8eaa30f)))))
(b 171
(b 157
(k 0x1190e54daba9ec84233514744d4d96263c7d0d)
(k 0x51c193439acb48fa8691aa71145c22f3d4d826b4535d7c4d4f8631355e04d4f8fe57a6e2286c151d10d4b7164a85925542136b69b4a957a268e8d3455114c51d1532d74888cdca94b58f09))
(b 179
(b 168
(b 166
(k 0xb954d7f3051b2741834d439cabaa624ea47190a1609622688a9193b5f16a91a2ac693e3f523456babb89f20cb10722697d4931cafa6858973872d5193053f1156da863b43)
(k 0x5a983175d56750c3958290ced131196ce7694912a1a934b1368993a26a8723058d2db669992729822854b34cc1afbf51d))
(b 166
(b 174
(k 0x72a8cd327c530ee55a928e9728c90e6b48413e77a1ac41825f9eaba27a5a2bf3d525574852d5d565585413795f0dd3e2c2e98ea6cc7)
(k 0x15d9fa6d4d0b52f95eb10de4f897a6a7ad309d2469a57891688e92bd6a0de9b72c851d))
(k 0x15125cef4fc6f1fda6162d32ccef96a7a27a772c62a72bf49b47511)))
(b 175
(b 168
(b 200
(k 0x8ec24b5143246126986950d6a6f3245b6127f111848b6509a658a42af04dec76d84a3254a42e5)
(k 0x287091bc4c632af1fc51e129a8ff5f04d4f966a18ff23057d1626e502bf6db1cc55546d2348613114748c8e59b96a28b372d5558ea473b04dc65de9b8c1af966aaa3b2d))
(b 166
(k 0xafa934531ca49a32d47428d426993e2849f358a62bf3d4b51d143494d9622cb6346d3b475494fd57a198f152928ca6268a864e89148d439fa36968e92bd6b21)
(k 0xd3a2a364ee429c8afa3a4dd3e9b2c47748e2b053952d3bc4556257a36232832bcd3969cafd)))
(k 0x11b415213dc13759af8275a75f2e4af899de91a5a8882465ea5b4cef12d97c8d11435fa72872c842be470d2c4fd415eee7))))))),
(b 111
(b 179
(b 166
(b 168
(k 0xb5a63494dcb7cec9d2ef3315db5d2d47)
(b 159
(k 0x57d2d5d4ac4d184f717b98a7721)
(k 0x16e9f20cb12bc9eaba4553d5969251d590b18ad25074ad5dba9dc99a7aa3a560b69f28c8322eea52d2b2966f51d3341c244ba42a9c8322f0e890852454e149b2a1d4645854add3ecd)))
(b 176
(b 194
(k 0xb8e45572bd7f3dc610b7b5a46a9a8e8908eb590acd)
(k 0x2936b57d3754d57555651759da629bacb594e442a163091222a891950d3548354d2c54ea2b5a5698a96aba72aaa8e55d735bd47a684f90c5b0c643abc8b23ecb210c254a8e9c93acf))
(b 191
(k 0x39429524596650a426adac1a4396a97a0b31c9950a26d5c41d525b9223897a43a246a87da42d5a9b0e3ed3d4850a5e9a2f7054dd50e08b515d566678e29d)
(k 0x49a8c4fc850d10a9895e45a569dbecbd2744c6b29eaaaa6a2a9aaae9ca1a6aa96085acc75354f5663dc214c2aeafe7bcf50d455397dc8ca9))))
(b 188
(b 102
(k 0x545172120d1511c8a9063788ac853d8caa4ab14641a7a26ead43e2a8688555c244dd0a568ba3a912fb222958be1a8b7244a92e87555d115681dd02a3245a2cf)
(b 123
(k 0x9119e8f2248b42ca51098aa7a67a8c848e64596e489529f)
(b 172
(k 0x848eeab33c8b07dd559e8f27422a6b436129f05bbcaaa37a7aaf)
(k 0x1aaa92347733c8a8ee6a9c448e124091a54ab44866e3e9563b91b493ec67a12959528a89f909f622b37484fb45833cef194850d2acfb42cfb3b))))
(b 125
(b 166
(k 0x335334850d2aaa685395648dae929ecad0b21a53a7690875244a366a0f37)
(k 0x4ec20d758ca2a87a22a948c29e3299a6e419a691891a355e51cf52b14e55c7baaf3b8ca9e858215aa932f49129cb7232839aaa99bc84122a741e6e13951952468d2a78ca46cf))
(b 206
(b 191
(k 0x149123525654596553922ac93f2143d1d1462a90a5e89f48952cd08b2dd5916ce990c1c90966558cf214ab5393a2a4fb47842abdab11)
(k 0x42dccd353c85115244f6462436533c56e0f3d93859d44cd234d50d2a933e7719026c2461274cf2a42a51a3a9223e8e72e485096291209f84d94436131110b072a53b40a9f2b))
(b 98
(b 176
(k 0x5353941d232129093a599526aa173b15154a0eb2a2b3706583a2253a8e6696f3d)
(k 0x2c30944416e54da61e9095e84a233d42c1559a5796e459ee48a0e4e890ced074551154859c8c8b484a91214253b074740e715c8c46f337))
(b 89
(k 0x14e692acb14353b2d284a233d5853943d4f4d51d49c5fe92b4a1e91cac1527b90a695fe4e0d2491c4859da5614eb74ec85276729197b19)
(k 0x15f094854f09d3350e4795687a468ea22578552149d2a51737)))))))
(b 126
(b 115
(k 0x1dcf27da4685a7cc70fb4993a2165350a120e277224fb14d44a5e5093a8c9ee858fe455654f5598494d3f1f2b4a3)
(k 0x27a9d39d5e55b1cad2e418ca18f956569a29128c2269d48493285195555e2625d09190a12d1224fb5395ac5))
(b 166
(b 91
(b 191
(k 0x8a9f749344ad4357558c579564f94f1105cd770eb1af668829d8d4b3ed7b1f08a94d125095e5597256b745256e2b9624fa4298af6cd)
(k 0x55d2523454cd344a6aca6ea8e669792ad1fa4a232b0a948cfbae88fc56c6a5cf45d656aaa9a5ed6f2a587a9854c3d1fa39872257751ca4a3efb0aba4b169731))
(b 106
(b 119
(k 0x4353d4c44ad3b11224ab04ce1ad1b2a620ef1155a7b49)
(k 0x11f4c666b3a24794ed2f344a6a6268cdca4a430b03e9bd3a23956688a495c7b4c44729c8b63aa4b91560891de3eab4f4a1299a28580ef1fa4aad3d6e885a848d4f54d2229ba1691a24debd))
(b 101
(k 0xab3eb14cf2e4c729c8d2cc9f03bcc546cd)
(b 81
(k 0x4c4d25c9dc791079ba3e9ea62639728943458942cd344434b74e84ec34895399a58b14fb0694c4de2398a639665c9621495393e98adcb131e2a4199e21b314ed2b4cc3f21c7f27d56a9)
(b 115
(k 0x1a492ab2a4b12842ae622aca1a4a42569bc52e3e8ea429188faad59485154666edd0a33786528ca18a9a2cd)
(k 0x10a6531cab2c45595a0d2893454e9094258b14b319a538d2628a6509495896641956a9))))))
(b 106
(b 176
(b 194
(k 0x2b4c72347117c91284bd0fd2f8e6a488e5ba2429d1f34542489720a18f9bc935e8b1a351f27531345520c7676294c58d7a93a6e6898a77)
(k 0xa3a6ebeaea6a92759d1fa4a6211aa71431f2b5491679da3e5ea6f8d3569a6f029d357aa488e689723458aaa8a4ae46f54d94234912256e25f1f2cd7a29c6362846a626f23d5351))
(b 181
(k 0x262912b48908d8f9ba14d98a7b1f4851256af44c54e45aaa97a7ac5)
(b 171
(k 0x1524ecf535054b1622ab96f31374bd)
(b 180
(k 0x16eaaa75795cc28676ef27d1f1655c942d542c1f4a762897a9c8f548d238942d12f4316a2bc8b65097b31)
(k 0xa6d9c4c48ba48de53aae9da9b1334555595514bd3d050cbc912e66259a7a3550d03ed5556bcaeb312cd3d54c7d074ac355722a5a24faf25e852eaaab9896711)))))
(b 171
(b 91
(k 0x16751d11314a72c4b712f8c96754e7a9aa8e153792c4ad3466215a732a4d19ba56cd)
(k 0x14ee72a4cd31cb316e62829c61468dab7669ba4dccd2dd315c4e95e82b54f570a797ab2a3a6a30b34832ad5287))
(k 0x22d57042aaee75ba5656a9cdd13728d625999ecd0a734952638a7629726693e6784f9c463234a72b4cf2a433d4e19e6915393a56a3a359a0a6a91dccf17c8f29e3eb708f548d298b152319))))))⟩,
⟨(b 103
(b 179
(b 162
(k 0x38a8d351fd573244cf1eb28d218f59d24feb51274ef1eafa8ea1ac719053a8d6ab1a765da6a64b94b781fd6b598d95a0fa43e3cadb1aaf092ce25aa8e3d67b78b2568adaba4b23)
(b 180
(k 0x50cb55cd1929d1b58cff2eccb2952514e5da6a9ea862e5c292b6c9a8b196a6d9938f70aae539772d2aeb183ed8e870928eb993db19920715a8fa64e3e86e5)
(k 0x12d1fe709b6589969289aaedca504b131e126a80d28f5a98ee10ff384e2ab94b4742421d6a5d96665a12abd7e5b1b166b38b1d1d734eed2a189db951d4953d4b54331d621b34199a470d)))
(b 203
(b 75
(k 0x1cabb88c84c71170135545295333fc22e4a909966c93549622f5087379164b98e5d9663e85ad0cf59a81ea7f2baeccb11ee11da7facd720d2bb32ce12cc348fa30ad6032d)
(b 67
(k 0x1214b51b48cc918eb39ea88af6176e546cd593853b96020973e94ec731e9191224d6a2d64e8f969740cb64c46428da02af8a7364e51a4c93d646ad)
(k 0x8244a2c396427d3fcb517280a9c105ea4ed1b5a94a7fa1448e026c99229dca22deaad)))
(b 183
k0
(b 211
(b 75
(k 0x23357089deeae12545a337b9dc055113bbda870d10198996729c28496676acf2d13584a326d9ca24ccb3b47f4c44991e809865a11f2d514d53d4c70695a9eb0145876cb509395331b)
(k 0x991f52d23cb52b40cb574295aada8619498ab47d265434ee47011463288231d3242891b943b52345ad46956a771b))
(b 181
(k 0x1672d1ea88af612676a868f31e5a868b53654e5d0c7378c245aae53ab42ce025c94e99)
(k 0x90d8c26a8b5aa131b5ed011f4c956c98a8264888b64f14052d7a89ac861333051ef67d9091d3d54114e5da0259cb5095a8366224ca13214759343))))))
(b 111
(b 179
(b 67
(b 180
(k 0x143119a6a9e80a4e9ea829a87f34ca7cd509a1e3c85059a3c8324d3a15aa72cd014596e13553c244794ed94050a174a55047116642a64ff6b)
(k 0x2cd5115f47b36b4cb58f05c9fd324e95ad335448d2d59c3404c9ff1f2d4d5098dae60a49fe5a9aadf5f0bb4b50a4e8e2499354b55b5750ed62cd279d859ab64701))
(b 199
(k 0xb4acc598b32165a92c6c0feb355e5a72a3291c04366c68ca7e27652119b1b85ee24b1b4296f21)
(k 0x48ed2698feb38681c5776928cc31fce50514cb4e36ab88dab45d14567021636a181f6a13b1b48ece236513fa6425a7f43a9eb7a6a277194b5434d636ab9c6035f)))
(b 195
(b 67
(b 180
(k 0x72afd2d0a7849ca69a4b6b09316d7eaba5a2fca74b7073511e5f956214b3364ed53b6c2cd7e6c91e499563fd2d4254e7f)
(k 0xb3169539aa5953b57c7fa29695151e2838344d495ad3b23ab6a770969c6c9d8fa5f94ea2a7a67c34426361e28992bd45161b2d))
(b 75
(k 0x7f44cd34ec2fe2684bd4d51629d8f1365095f9162c53b13a3fa8abf22ebf1b085ab9b22150934c424627f5fc845f9326a9463a9124ea32709da485272d)
(b 83
(k 0x1831094c8b34254e45c6d2d1665d9a66c9461b242d5cc50ed42a326ce0d4f21)
(k 0x4ec8f1ecb33e86c9ecb34e890a8c6ca74c32fad39fc674c8c44e8fa5191e968fe0febf3651b3b52d4cd7c25a5b939b24984b4b70d464d95391e79))))
(b 203
(b 75
(b 186
(k 0x26a7098659a14bf3b4908c256946b90484febf529da58894afc693b47d4853a0bf59d353b1f547010612fd3d8090e909c27f9da93)
(k 0x2528ec6d254d4d934c4ee26699ea8dc041871e42a8e07f41b64bb2ccd34057f21))
(k 0x28e02a72cc52a0253a368516676ab452926969560cf96a3c404f6a73b4ba4e9432cce5354f51766d9e23f94f1b3b47f8b3404e5b5c850a1772d4d4c33d480a421c9672357c80c4d5a61))
(b 183
k0
(b 211
(b 75
(b 177
(k 0x1a53a989bcad0ad619468b1092cc8f4e9da589aa203492c458a0230d9d313fafc3b586479ca849c26c966101309d45d0f4f1384b3394b9364fe99)
(k 0x24b3b4351d4a543113aba3a33e875a55155e77011195fa62b1833f0f01a19db2d))
(k 0xfe9929d3b276a189955d434ecad5ee46c1c04286995ee0256cb41db354c54e14f0933d5a19407a8fc7e0c854ca771b))
(k 0x4b499099364715271e42837332b56304750abde0cad309ee38a460a7518fe5d07f90a468da641172156b0696a3661c7d0c25a755194e4595a1670d404e6485ee5b896c6d11264599b253c850b47))))))
(b 195
(k 0x1fe5fc8453bb47f0a776a135f24276a054707da197e6483e9932153972769fe0bb4291ebf31cff12d47bb54a610869f55f2e4995891b485091ecff3b54a71)
(k 0xa1a47210a7848aa429fe29dda8144c10aafa54a325c9958899202af9ca84afced529fe71)))),
⟨(b 106
(b 163
(b 162
(b 87
(k 0x4acaaccd3d56d3741caaa0e95ad499c8c4dd554ae9283aad0b2561dd1122c7fa4a8e53a7a2ae0f31)
(k 0xaaa9c244a7aaaf2b5284929f686aad0b0a69ea0e538c69dcfb2b4de0ea7743557310a49dd2256942d121a44507344e33b94e6395a9d))
(b 144
(k 0x13a694bd3f27f0b59c48d4e42a963f91214f555347f09b9a6f2899982253a55a145d2b642f7)
(b 180
(k 0x63a74f732c6f1ee458fa9796f3b11307011d6b5542cd14dc445964a8287b95d05b384ea5cb54153faa96f565b96341bd3a3296a85d966209bb79f6f72d47d285a2a7)
(k 0x98a9c1eec7a4c3c4953b0742d1126265844cccc91dcb529d4d43e22689314ec3c9224493aa7185ef0d))))
(b 133
(b 91
(k 0xf74044d9c648e02589ea15e5a55855a77671ee372f1962f8b5809ea3b9620bb432654efb1433e99626e22459ee03bcd4ae9d71863c433150d4f0f)
(b 187
(k 0x42cab2750f4c48089b29c9d2ae425883ed0dc67f18e7aa02539c73514e28afb4cd363ba028da5b110774e94a132fb1849b4b4fa08a99174486aaa1ace2424740532959851323)
(b 171
(k 0x34a94b503fc44a7728e655a84136458883b9fdc61fc655384948d6755ce3444fa9d)
(b 155
(k 0x1332dc10b739096253c2d0d3dc07f98c2d3250814e5b592253b0110195a5a90a2e7da1711)
(k 0x11b3fc2c15baadbd2188a4aab9ea718574447b50e36a148ca1850e46892859614f558d9c6121309c68ed0c5116590cc6173f)))))
(b 157
(b 171
(k 0x222ad244710fe53a64e312e4893638932b90795a8a7568e248d324887f22cc729e6313)
(b 187
(k 0xe2b9038aae0248e4289244d1091d5d4b80a424da668d9f699113809f644c6d44922a7202c7838c6cfb48cec429323892244d231151256a86e3)
(k 0x1c6769103f9573180a329e90d99936a1a528ea42f348d1b38d0b)))
(b 121
(b 173
(k 0x4b54d4445a93a87c0525055e02f398a1f0b224699ea2260296a229a9c72f)
(k 0x2872148c28642abcbd3f45c1fe429fa4b07434e316e91a1e0faf32423fa62a11ecb143e16719b42750d5084853669b2cb71424c93b0179a16485012c490a02a14fc71979c73b))
(b 148
(b 162
(k 0x10b3b51c1dcfd428ae5594268883a252d2b53a1f6969a26f2ad232f)
(k 0x69c949d097539123093b231214b5965b921245574952d538ee4d93343c51686aac84d188c5c4ccc788a5a7d88e2f92248c9d69a1e3b96e13b0f395173f491595054b54f2f))
(k 0x53bed5d048d9cd1979e70141cf5))))))
(b 102
(b 133
(b 80
(k 0x1f44e8be5290eb732ce51b4274813e9ca971f6448ca4393a11dca5296a71a2c3290252890de5654f55938dca7f)
(b 188
(k 0x7dcbd0f74a44b70fba69329726cc70449f57229a021a87d21ca511c5f6392250a2c37897c850d405322e4e94b50d1070131cba7f)
(b 197
(k 0x674ea6c4ea1c992d4a10f29f9f6208da4c845c45e6509f427445798c24c9427f07d799f63c92a1a89a4bcb52e8a6a02e95150d4b4ae91)
(k 0x799f49b394b5284809e691079729324e96e2649d26cce0f372c850d43ca131cfe3a4485d280a2d0313c2467d65b1c7d9e69f9368ba06672dcaf55))))
(b 112
(k 0x1154f5234848a9f69ec0cf707b3e96a4090e50d31489a26f07d57606489fc2749197a7668879a25ee174454ba4ea5689344532acfb81a3701)
(b 97
(k 0x5152d4cd5350d374fc4fd2d90a1f17044c54c772996a68454fd7526e425684460e56a26020fb8b96cbc0c637b2c97595119084c60e8980a2b03)
(k 0x22a891b50f4b48aa468ba7e2af234b65ea19e4979a68792f9685a6632f5960291))))
(b 122
(b 112
(k 0x143073d47d10a5192a48ac511)
(b 133
(k 0x31c970969f497489214b50f444fe0fb21224611c4814dca145a6c215224d8de50ac49d)
(k 0x4b4d340420e02a3294ad21cc725c2849b1c49117d160f6d326c974455a04942902a314ca526c9107f489f46758b24f7)))
(b 112
k0
(b 94
(k 0x1fd1107f5891256bdce9102698ee869ea4198e529429d)
(b 126
(k 0x22a8b41c7f60868cbd0380a8c3dd721429d3dc912155656826522c12747f51b6cb11ee09f251bd3a588fe0ae7f22c2b8de4e8fa81aac6922602c9)
(k 0x3a4db2acd72c4454e94e92f14388a029d3dcdb3055625f013049b3dcdb434e35198e589dc1aef790823906868eed717cc93a490c04508d264b8d561c697993013dd075898e7f))))))),
(b 121
(b 112
(b 98
(b 162
(k 0x348ca8d2053711f4088591826e4729994774bc5f8aa2428e892a91a8e8f21575951c8d5952340cce45922b5286a2a6e9da629a92167a5f0b)
(k 0x3fc2cb51dca1829c454348d0319c791132f3b9231516a44a469789aa85234be163c922f5))
(k 0xad8092e46956b3))
(b 162
(b 110
(k 0x13e8b294992344c916ab08a94ca533cce48d163c9fa07e97f231f15940d2f718ee9ea2b2342d4689123449320d62fa5ea698e9929556292ab858f27f)
(k 0x911d49b8485e7474dc47cce97a64fe5aa16ab224a52b40b253459024693252824ad48b5582d88e9199d1242922519625941aca134a161ad323baaca5224794f4fe9f))
(k 0x8b1358aa462facc7f394338f526d2131c31e427aa2a9f599425294672824a84e52148926ca33d44f98e9090658acca53f95b0b)))
(b 112
(b 163
(b 162
(k 0xa31cc5591a56942b342cd12d42625d1b487235568a8c2428f2859a211a349e4d122c46a2a855aa9c1351a53723ad4f225efb224b54dcd148a169f)
(k 0xab27e425aa9c972cccb04665e378f34d4f54e374852453e8e99715))
(b 91
(k 0x40cbcbe90996358fe43c04f52c448c1bd43150fe9a4f85765e349426f909be58a7a878fe3ed3b4dd1b48515344234abb7a864f9a32f43e02a7)
(k 0x16653bf421eb54854e659627a93e2b49708d1bd6a3fa42a727d0b23)))
(b 124
(k 0x214fa3bb75119182f8ee4fa247915d2f03ba8ca5449164fc0e02b3086a16462030f07722e02a2a15211433ee029ba1e910751e53128c6180c0d6a4fa9ce5)
(k 0x91404203154895a5c82876980c556aa71fc97))))⟩⟩⟩⟩⟩

private theorem closed0 : ClosedState 279 (0x20100300000000000000000000000000000000, 0x40000000000000000000000000000004428c8000000000000000000000000000000000) :=
(b 142
(b 163
(b 162
worker3.2.2.1.2
worker1.1.1.2.1)
(b 115
(b 123
worker2.2.2.2.2.2
(b 137
worker1.2.2.2.2.2
(b 95
worker3.2.2.1.1
(b 172
worker2.2.2.2.2.1
worker0.1.1.2.2))))
(b 123
worker1.2.1.2.1
(b 147
worker2.2.1.2.2
(b 119
worker2.2.2.1.2
(b 111
(b 179
worker1.2.1.2.2
worker2.1.2.2.1)
worker1.1.2.1.2))))))
(b 166
(b 115
(b 106
worker0.2.1.2.2
(b 98
worker0.1.1.1.2
worker0.2.2.2.1))
(b 103
worker0.1.1.2.1
(b 123
worker3.2.2.2.2.2
(b 119
worker3.2.2.2.2.1
(b 111
worker3.1.2.1.2
worker2.2.2.2.1)))))
(b 162
(b 148
worker1.1.2.1.1
(b 160
worker0.1.2.2.1
(b 157
worker0.1.2.1.2
(b 163
worker1.1.2.2.2
worker3.2.1.2.2))))
(b 146
(b 157
worker2.2.1.2.1
worker1.1.2.2.1)
(b 126
worker1.2.1.1.1
(b 122
worker2.2.1.1.2
(b 174
worker3.2.1.1.2
worker2.1.1.1.2)))))))

private theorem closed1 : ClosedState 279 (0x20002300000000000000000000000000000000, 0x40000000000000000000000000000000429c8000000000000000000000000000000000) :=
(b 155
(b 95
(b 162
worker3.2.1.2.1
worker2.1.1.2.2)
(b 119
worker0.2.1.1.2
(b 115
worker3.2.1.1.1
(b 99
worker0.2.1.2.1
(b 91
worker1.2.2.2.1
worker3.1.2.2.2)))))
(b 115
(b 147
(b 95
worker0.2.2.2.2.1
worker0.1.1.1.1)
(b 167
(b 180
worker0.2.2.1.1
worker1.1.1.1.1)
(b 175
worker3.1.1.1.2
(b 159
worker0.1.2.2.2
(b 171
worker2.2.1.1.1
worker3.1.1.1.1)))))
(b 175
(b 99
worker3.1.2.1.1
(b 95
worker0.2.1.1.1
(b 111
worker2.1.2.1.1
worker1.1.1.1.2)))
(b 160
(b 147
worker1.2.1.1.2
(b 163
worker1.2.2.2.2.1
(b 151
(b 179
worker1.2.2.1.2
worker2.1.2.1.2)
(b 159
worker3.1.2.2.1
(b 167
worker3.2.2.2.1
worker2.1.2.2.2)))))
(b 120
(b 119
worker0.2.2.1.2
(b 147
worker1.2.2.1.1
(b 151
worker0.1.2.1.1
worker3.1.1.2.2)))
(b 110
(b 111
worker2.1.1.1.1
worker3.1.1.2.1)
(b 105
(b 180
worker2.2.2.1.1
worker1.1.1.2.2)
(b 180
worker2.1.1.2.1
worker0.2.2.2.2.2))))))))

theorem result : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1.H4 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact close_prescribed hq (not_goal ha) closed0
  · exact close_prescribed hq (not_goal ha) closed1

end OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1.H4 :=
  OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4.result

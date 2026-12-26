import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1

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

private def cellTable : Nat := 0x81c0600ff7f3f5f8fb7d3e5f0f77b3d5e8f3793c5e0ef773b5d8eb753a5d0e773395c8e371385c0df6f375b8db6d365b0d76b355a8d369345a0cf6733598cb6532590c76331588c36130580bf5f2f578bb5d2e570b75b2d568b3592c560af572b556aa54aa14ea55228d44a15027d3c9d4e26d34994c2552893492450882409f8fa7c3c9e0ee753a1cce471381b8da6c359a4d06733194c86331184c05f2f174b85b2d164b0572b154a85329144a04f27134984b25124904723114884321104803f1f0f4783b1d0e470371b0d46833190c4602f170b4582b150a4502713094482311084401f0f074381b0d0642e160a848200e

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
private theorem worker0 : ((((ClosedState 279 (0x40006100080000000000000000000000000000, 0x88889ff8080808000000000000000000000000000) ∧
ClosedState 279 (0x8000042004100080000000000000000000000000000, 0x8000808081ffa080800000800000000000000000000000)) ∧
(ClosedState 279 (0x80040006100000008000000000000000000000000, 0x8989ff8080008000000000000000000000000000) ∧
ClosedState 279 (0x80000040006100008000000000000000000000000000, 0x808288089ff8080000000000000000000000000000000))) ∧
((ClosedState 279 (0x4a004100020000000000000000000000000000, 0x81ffa080880000000000000000000000000000) ∧
ClosedState 279 (0x42004100080000000000000000000000000000, 0x8008808089ffa080800000000000000000000000000000)) ∧
(ClosedState 279 (0x8042004100080000000000000000000000000000, 0x800081ffa080800000000000000000000000000000) ∧
ClosedState 279 (0x800042004100900000000000000000000000000000, 0x20085ffa0c2000000000000000000000000000000)))) ∧
(((ClosedState 279 (0x42004100800000000000000000000000000000, 0x20085ffa0c2100000000000000000000000000000) ∧
ClosedState 279 (0x800042004102000800000000000000000000000000, 0x8008089ffa080880000000000000000000000000000)) ∧
(ClosedState 279 (0x42004100000000000000000000000000000000, 0x8089ffa080880888000000000000000000000000) ∧
ClosedState 279 (0x8040006100010000000000000000000000000000, 0x89ff8080008000000000000000000000000000))) ∧
((ClosedState 279 (0x840006100200000800000000000000000000000, 0x8089ff8080008000000000000000000000000000) ∧
ClosedState 279 (0x800042004100020008000000000000000000000000, 0x89ffa082880880000000000000000000000000)) ∧
(ClosedState 279 (0x40006100008000000000000000000000000000, 0x888088089ff8080000000000000000000000000000000) ∧
(ClosedState 279 (0x800042004102000080000000000000000000000000, 0x8000089ffa080880800000000000000000000000000) ∧
ClosedState 279 (0x8000042004100080000800000000000000000000000, 0x8000808081ffa080800000000000000000000000000000)))))) :=
⟨⟨⟨⟨(b 171
(b 157
(b 179
(b 103
(k 0x49ca5434b11e249aba5d9628697427d964091e6b994b93140ba7f529266ea541345d3fa4e8392a629c6c108149ab4519823f98a7d)
(k 0x2329320c7d14a40ab52d434b12e423c9128d9a528fa58ad4c50f2176a52c4fa66852c64390a3529ae919e43be4e519c64f98a6956c142e927414912bcf13498a4a8fac1))
(b 130
(k 0x126ad2c4374e24a883b755b2109ebfc7d529127f3141565d9627d41d2323c653c9ba38c9139d233749356c14949291e4e32455ec1)
(b 158
(k 0x20ea90ad36e0a9998262a440a941aecc17783bd776f99a7e7f15a5591e2a4a52accb56d762ad8b2727e43c7f4bdde909b6a3)
(b 165
(k 0x1271094f64e5a9834138c5a8fe609720d7739de91c9ca346cdb38d1b29)
(b 193
(b 191
(k 0x7d5846532c7f204a51055864e91a428592742e5e59c9328cc55bc918da3456e168d96a60a42b3a7eff)
(k 0x12f32c2a61644d04051ac51254a367a90982b09fef108da8d0736d3fb48349f5611892e8b7c3d9d3e9e448e1e574915be368da4a4f05))
(b 200
(k 0x3fa7ca91ce6bc9ce30795292254ab4156697399a438872ade239b04c512f2a6827898223648a5e3f98a71a34a52e652172a90975895a549728d32ca52d6b2304ad194b11c6629ce8389158a360a7d)
(k 0x2ba939730b2b53528ce32940ab49c6d0b41d226d8fe519c7050718da1691893c8d075698add)))))))
(b 117
(b 161
(b 104
(b 71
(k 0x49d5b3f51135cef46c8bac50720e439ce478ff3f)
(k 0x11154a727d1522cceb1f6b26b9d52913daca82938125de6dcd47f94a421667384a3417db671a7e38cef4253f41e8e0f33d41e6222290a7f7541e3681))
(b 103
(k 0x9ca228742c222ef39d0e69505073ac505aeac8d168559506727505d47ce2148fa9693f47d0b505fe54c63504f342e22758f281)
(b 71
(k 0x1de4faccb141c7796e6da5a99a1222e0ea1)
(k 0x1ccb50a13aa82409668884fd2eb523c9321ca13aeb2949e49f043bbc6338ceb4683991f5935ca1504ea27a93435353148b2349527d028913998a0e7784fd128141d6709))))
(k 0xff6b88d45d1b949e6f9087549f2578931de579c65bb54ab34c444e5e613991bbc6ba2f492acd25798e94c1535))
(b 162
(b 149
(k 0xa9499fb153fd212725489ece51191c3c4e48b1cce258840916a347d125b9a25a8ad1ccd12c5531b)
(k 0x1239ea5f4108dd265e5ac45210449ce4625b235a5254bd190fa3a91a5cce4af77c1454a7e5196e2a61e849ae225214fc3aad4cb0b147d11989ae68aa636f1))
(b 112
(b 165
(k 0x1af0f46d0732d15354f70a1789b6669ae7bc84ef)
(k 0x42c8788bbd1747cdd11549d763f91387a7eeb2c4d1090b454a54a722356286a2221abb4d4fa242d1334eb2c5121df351dea935cb535475c852a1d65c8eaef484ab242d72268bc1d42f1))
(b 107
(k 0x129354ad058b5d094a48f22c95224d138cbb464e77cc5d3f4d50d)
(k 0x276ef0a91a50f1129432e3e1e8879deeb5051f9c8ab1547f5988dd4cab3ad3344e22f11118d96668aa6529e239a2e87a7689a4675891b45214bce32cd053adcedd))))))
(b 183
(b 157
(b 161
(b 179
(k 0x7f1c407f77b3552952c4519562acdf2a4e6152ef2ad8a7d)
(b 130
(k 0x1fcf249912a592e7d27c8f2542364285ac4df)
(k 0x1fc8f35cf30b13796e799564891e0d74bd2e4e1feef33cab315333f9f4e30ea4591285a0e216c4dc487922938fea5a341decda598a5a8feff3eac32d)))
(b 146
(b 108
(k 0x1be87be45b24e859f2b7414910f9a5a5e38a7a909fed11327ca22a3)
(k 0x12745a3511414889120a37fa950539cb93e831ce2af7cb34829ce08d73bfd07295111270593885a5c8b4883b22cf951ab45ca0a579322468b4164e15649bbd333f88d4b4f92644cc4546cf))
(b 126
(k 0x22f3b4447e8e68ba0b3142c5c83fae4af8592d45cdf3e6524ec7d8283ea94df2b487414266a93e922b988bbc4b81fe168324c973e93e54922cb)
(b 156
(k 0x56446a0e6f9fe3fd0415d46bbe167fca4e311e5d96220e77926ad688ff05)
(k 0x344156d1568691f475678e244c14993e4cb4cc20b49346465694a8896214ba9b453336d2d46ca34460e2645bcfa5694662a941f51a8299e4ca22917783f94a7d2c5970b)))))
(b 161
(b 152
(b 99
(b 160
(k 0x1727f13d6f49d0f35c21e4e5c9aef907f5c9ae3990e4ce1b11)
(b 178
(k 0x1538f9669728d1141cb70755994699a5a1663ea7e65c7c974b6a6b1a2273)
(k 0x1731f35e671541ccb11f8496688cfc47c4d1862a459468396e1fc8b28dae86c9c4993e3a8de5a9624391e0ea8f4fd0735d460aeb135c5f1cd2f1b)))
(b 108
(k 0x3aa548906bc7c6fa5912658449bc5987a225990f0ea39aa71f446369710e08f4b9ae9f9f4ea59a222ba8c10e896b8e64a9e68793e88996b7)
(k 0x54a6f1510e87bbc9f3cc9387d23d2e398fe8896a0e67d2256e4f9f2598a52553b4b48b224f92cc399129f77b3425c958aa0e358ea4491127dae2a4a34451e2d4f921c225463592ab335ddecf)))
(b 112
(b 99
(k 0x2227f41c1f573151de3ea2228a620fb3583a424909aa36161fa22222612883f9f4ea909cc20e5f3e91688a4e3faac1d52699962518fe45a22d7)
(b 129
(k 0xab35a3454a543e55645a245d53521d5651a0e399e67d)
(k 0x58a342950643a6a498234633555886c54a31cc934d59a4b89325d627d0e6438d10b66a9f47f22d13559467992e4f8d158a243e99a5881d5527d7e879aa4d5485ae21acd3ce2295)))
(k 0x444ef4f43f877c45523a8fa59d4c27f1b49ce33460a285523faac898e68aa361153a9af1b43c7f519161d531718859fda2f3)))
(b 165
(b 146
(k 0x10552cb128c67c8428e0a46926f33543f9aaa5a0a519e69090b58adc0dd6291946b78296b973a86972dd5328e4e24f4310956c8ccd54ddedf)
(b 126
(b 107
(k 0x11b48c52dc68da2e909be8f0c77f8b24c92acb11b6fa5e90c544161a3891a94839a7c8f25dbeef)
(k 0x415def3505154a4b9265210ea4c88d2652165a2a5cadc32d4b5ba4e478fe172f727ccb445531d5dedf))
(k 0x77a5f0d11568a528295e39996df4845791a1de4f3f5272e60a8aa4265b1d11)))
(k 0x11107332d9a222ad33cb1264956bbfcb34b51f10d01ce2e7f88a16cd45499a6ad75b821e0b4913388a0a6ba528a9fe89a5a59b35beef38d01))))
(b 175
(b 161
(b 117
(b 109
(k 0x79225265893e87285070759f8ee2f8b20ea41262710a53e5894208dc34722c9d4690b5267308da4d3f399ce6d8feab)
(b 181
(k 0x45aa50b2acef3acd108d8f9f267875509a327085934e62e95711)
(b 190
(k 0x5d388aa3498e44a0441d029f234a103490e8b73aacb1)
(k 0x13140aa42a4e6479129f10f39aaceb09f6f91e4992e8ba162a654a1cb5779535584ba04b511177a84b1222ab1bce44ce624790b3e511779d6445567f))))
(b 129
(k 0x156508feeb22d11485172cc59a2af33e447ceb668eb47d2128ce6112f94451328556b7)
(b 99
(k 0x14b8fa4288adc0e6a38fa223ad273fb7cb30a5c5d215b854e531b23cd745d2b1fc24daf27485bef922a45a4e519561538da8293b7df213377b7d670d)
(k 0x68ac4b3139549565894689093308b20d74bb7d213cc935898a5d81af276fac4c544956f9))))
(b 165
(b 146
(k 0x19ae92dcb13f52394a35495052b3cd1112b949e628d174acad57cbca5a824ca232112b49a42588ef799cf050935696e449464792725ca32dc931d5115084a5ce971544ba4e4f926b71cd62df)
(b 121
(k 0x2aaa1093b064698a2a77abc5087797ca11e5825199e44825c7922b048328c8f2255e16ecf09f4495698b04a32851a5cca42dd5644a465ca422acef579e705)
(b 126
(k 0x15edf45c22e88abe7a11b2728cb994cc5050c188a0a6f8434ca60c9e525cc8c16f4b8b9e6959292e51b445bf1516e4f4b53a50d57a227982662f2960a0a27ca7c8dbeef)
(k 0xdf5046f95e91b447336cef11e45847a35156895645dde6d97329047b7da305))))
(b 157
(k 0x1829935ce710b56b44cd3acb72c463a1a1333339d0b33582889ae1ce993bceb679fca5060b458e52a166799a8888f524bb334892c5ae75c9c14b6ec95128891167a7a86932a3)
(k 0x4562693b9d1f33444d9a31d21434bb2b5d6689fe7eadc6688a9fa75b351f31c68a1ae728d427f94931ccd3f51f39d5a58b7cd7))))
(b 161
(b 117
(b 103
(b 195
(k 0x17cba8123cab2c48da66408a677a1c9f1338a9aa1463679a7e3fa1673)
(k 0x39a1a83a1c439c63fa1aa11f48123e2e8e677a36859c61dee35752786885bdc931cc519e9c435d264793e8595658838a4c3bce2f72c50e4551b3cd4f434ef4f53f354e779))
(b 71
(k 0x8116a1d0b38a7c594a438d0a45852b0aac7909fa1dde5596e1673913533399c6a1)
(k 0x4b8e6ab244952d4175265090a4896a0be932d502056399448504bd4ea242a04b1285573916a5990e398ba24c73204b358556509e49f)))
(b 177
(k 0x1263ebbc8141cab20a508e26f8fe590fa2c9be9898a5899e266df36d274fd2138d432906947843adc9323d2a58898adc593e893adc9328ce34e4e238cdf2dc6f9fd42a9)
(b 129
(k 0x1155096e5aa268bca421c496f96f21137b0a62e9184455e60c2a143cef6f8a35a4597491516f21236e936cef49c1862a87946454d7909d277b7ef212730b7d1726e668e6e92851398a7aa9)
(k 0x14b595b8ae8e4a96fa72285174fc1a28dd64e354a26f311b2a56e68a6693a7277b7c1fd52ac96ae94acc450a72254a1485bef9))))
(b 126
(b 165
(b 95
(k 0x4f45a7f18c931547d3543552a328fab705bac62a6a8fe9188ac8d1b2e5dedf12e91a367b87d77891a1eef1236ac6ce6c1)
(b 191
(k 0x56902df434d533cc1214cb2e47d0932dd5a05a952b55e5890a3e90e6596a5c964a10db869d25696e6093d37cad7794269)
(k 0x32abc7d24cad204c135425f1b43e4646d27779fe909aa5c9a40fb0d37d21408f233cb32b4792e485578ad37cef3ccb7284d7484d339)))
(b 157
(k 0x105569823cd2420acfb0af2aa9333bd5342e1a9284ab7ccf414c198ca41aecf349025c94a3e83fc35434cdde6584aa94cf4156530662a9)
(b 107
k0
(b 145
(k 0x1b73f265013fc4c6568684094b0d4d49935ddeb72628ba26759337e9134144cd3e3fa270d77b7c54a1675a023f443ce6479164f8a68996eef24ceb40532c1)
(k 0xb52b4cf779feb70a7c35de5b9327599e7eb7d2138c24d0d2b6722b4cfa4877c34a11153fb3d32f3)))))
(b 146
(b 165
(k 0x16e3cb04d528ccb2c40b5496091e5d92a569273bd0b94abc9c9fe6aa42879d2182ab2dcb125ca128c24da25b946ad1f692691276f95e748fa1234b9630f0fab71176abbd8299)
(b 157
(k 0x4c441c7f4cac24f8ff48a4ec128cbb08b24ca3a4ab43f92e0fa7f549de1ccab24d3220b291f546cf)
(k 0x2845192a3f9425bbcc4b92a5691328d9e2ddfa50a0e828df2b4b71f4bb254a11564ca16c177a02d5)))
(k 0x4f66a749fe98b05493744a9ba62a2a6a85ba7ad51e41de938a8e20a375c54f73bdab4956856c550d0ef3c96ed550a94f9))))))),
(b 191
(b 165
(b 187
(k 0x609a4414d26092a793fc18aab4bcef38cf246dfea50bf319ae918d23bd073dd231a634c6cff438f12b4e3224d755a3446d82dd)
(b 157
(k 0x46b4d4f8597591c9d0138c06287468874b50b52891a1d731b)
(b 182
(k 0x734f9ae859a65b9ef2738c3654a579ea608ab919131b)
(k 0x112b71fcef28cdb38c17288cbd018da4693d243be468f82c69e871cd47123a7b34f147caf8db7c9c992294d32dd49939567182acd269a4682a1ccd0ab44ae42af32a52be36d9))))
(b 116
(b 132
(k 0x549c663c14f1204e91943a55232922b904fe0aef2dce35692e5895e8d1277ba16999de62874a0d72a5)
(k 0x2b44fd5a52abc872e4653751724c17d2320d5a6689191cef1cd2a42cd762ba42b48d294b92bd1ed9))
(b 179
(b 157
(b 120
(k 0xab374c12bc9507d559a6568b24aa9452956b9)
(b 93
(k 0x39a94454bc57662529026bb7444ae4af)
(k 0x48c7d294b9216568fa830b9268a33284d608b297c6f2e46156d845298215a81306c2349332ec48cd2c135cb11aead4f97213e6520469134c11f4872e5134f)))
(b 117
(k 0x115038913495374ff2bca526677a46be89f3c4a596a36692ca97956859baa9)
(k 0x1078295e32882a25723c4af525960fa62a92610e4af52b4c950e2569124aa5e578c6408956eb7c4399607d5ba668742d4a579bb0d)))
(b 186
(b 154
(k 0x6ca3c528a50ad43972d982b4d173750b)
(b 202
(k 0x21cd92b4ff04ae250e6ea826c972f10f14796ab2852b64f14e50d494c13fd0e7d2365a9525695e162df649721badf364d3519b66f)
(k 0x5bcf50d37aa42db3fc305e2578a3146909ee7aa924f1bcb510e7a98aa4a5da66e8b0bc4d941d4353dbf1b054e82973d5a678a1b2705cb4de257854d4cf56fa92869ff0f)))
(b 193
(b 81
(k 0x1a6a5304f14e50d364890f1449be8689a216c5225d211e55c14655949532db28d)
(k 0xd33d4f7224f10a55692adf024c151ad9085a0d9a6c9121ae5cd84812955a2352a62ba4859e24090ec10d2439226c9124a82b4d343c149542c6ba16438d2e946846d9a48a24d934d726f))
(b 200
(b 81
(k 0xe992bc46508dc9556cb1e4ff3141e52244a727fabc399fe869d232a94575e26f9fe779c657a168684d18d225a6d92a45f20c38d56c5255d28d)
(k 0x77b04ad254af43523032b2d316695656a46e911b65a46d93150735c91a1e6e99299906df02955b615b9823995e629121c6ad22556d3))
(k 0x2ad052bcff21c3ca466f9de7f9eea5123748ca7b9feb90fa389066594a66907364cd554ca268485de879530548c79554b956a3418b2f8d9c6dd)))))))
(b 103
(b 179
(b 157
(b 81
(k 0x83529cc451a4af1825b9766992a5d08357956c5)
(b 93
(k 0x504f11ba41ada43a94bf134af)
(k 0xf12e427c811bc9346d9643b34bb1a4c511e519163998aa5093669026ea46838584e2314398a13e408ca458c4c552829a7c731948f34b04bf0bf2f8e2418d28398aad)))
(b 117
(k 0x3bc1a4fa13f0f2acb737ce6f124ce30c5409168593e37b34af0779ccc27b9260818ba7c932aca63dcd337d16a5076699ee7892a878deae88db8cef3de7e8389743c5f41cb2bbdbe87)
(k 0x5dbc4e320a5293f66a668ba4a56821d7261194691f4812bc30a95c6d303ed04652b60a8a92a6e865254af52b7c34e0a26643b8d96578af37c7b9c6b099a62b4d4b0d)))
(b 116
(b 132
(k 0x3dd065090eb92943a475458e64b871a0c715292643d04ef13b878b0c3dde6c9ee24e6721c1d5165091a1d5065c92743cedc705)
(k 0x1de5ba2f050e38b962af534b93c4dd1055694a78926349023e962579ba414af42cdd24d8ae913f82a2ad9))
(b 186
(b 161
(k 0x1a4e24a98ac141c13e369ca666e9164b9075053987b7ca0a0e9cad293972d9)
(k 0xa0c5c1b34945a1a49a2e57c141b25ba96825c85256e86a1e0a65bdcdd1727a92e5b89713cb98d9ba283333661edf27e57926314c78b96e2667ba941c6925283eb648343c15a6e3))
(b 193
(k 0x748d34d0e9a49be37cd92b4b734c145dd536f94d5e5257496e2ac396cbc40ea956f95a3490226897609726c8d911b39901999ae91ba4f706094e9e4192adf4583a99ca53a4f1364c1204fb41)
(b 200
(b 81
(k 0x18aa535c870d32ad0e85887296821428720cc53495f05282a785664ae9469820756f9ccd920e72f1)
(k 0x2670748d0d2bc194c55290e91912569063bd0b669aee91826283c4be27b04e64cd9a5d9c66bc5c3364641a1e439ae99976df05f6695e5290e17ca521cd7a0838b34ad225078298ad3))
(b 203
(k 0x26717414db405273dc879ee779d3233741d48e8295e469b24f8e6529ba7b8d335d8b1b)
(k 0x12f48cd945c3345d65972628699c4d948d0745cc5829ee690df989ee93a5e99a464391b6e9b35918e3e982af)))))))
(b 87
(b 179
(b 113
(k 0x2bce91146f19c6292e699568744c5f32cb70b125e7e5b996cd)
(b 223
(b 149
(k 0x13348e1e71ba539434b749cf9)
(b 125
(k 0x38d2ed32dc85a6691ba47d25517)
(k 0x20e7d1822670f749f25ba2e6f8da123749be86a1c43aae0a69254599a63ea2e8696e7c839a1d172dc7d0ab789c73f608f1254ad1235896656a1c2b60e7d74a04779ae85956af)))
(b 207
(k 0x6d091ba4d343874a1d9646dba8b95f05)
(k 0x719e26fa9a928c11f57d74a1a813747495e658e96e9650e45d32d0e95055c1cfa46cd3439be4a9ba86c1412f7d408ba55966659ba868550e4451752a7c95e21a8745d2f3760b39))))
(b 215
(b 109
(k 0x3d420e75235ea5946f9d28745c36d1b60aad0b40bc440b2c1a4597492add08717cea559ba6595e0fae9434d32bd0b3758a4ac144a92257a2e69956b9)
(b 186
(k 0x38caf2e46c8fa5b8a66f8c245a165c869a1d0b71c14dd10f699824a9b612765459ba5c887254b9374c22a725304faf1)
(k 0x91b74af196b9156859ae19ad932d7246d0748dba1648123446d0e6ca4639a17052bcfb3b)))
(b 207
(b 173
(k 0xef2dc48d0e90a3697ba4dd3e4334ead345c21cde29a3e3999a638dd35cc74592239075458fa9c98a47c8b509ba46cd77c92208774ab4913f50d38d1734d6669156639225c95aaf)
(k 0x59b2d9a8b9827c8f53e55e63d3474a6e7e9ea5b9c6dd))
(b 199
(b 161
(b 83
(k 0x13b4b4f969c6d1f374b713b4b4f98db7d0b0b360a3e3ea0e9e92b17182459f321)
(k 0x10b2e5533e454e4abe9725992a3e43937d672de5a82aca8be2434e0a8f9823065a6e907314c12ac9759890b7d53365f269))
(k 0xdf2bcc1234cd20437d9acb31c3d6767cb747d3125996e14fc4cb5be90aca5781a6bad37ca2f05))
(b 149
(k 0x3a443de227ab2c3d33749c6b31bef9434b7)
(b 173
(k 0x4946f2e4a122c29e8790a2e74a5e3ea9aa8a7e59843ba53f37cf91747d96e24879a68ba4a9fa42869d229aa7ba4df41cf9599a42ce5e6b9565c98eaf)
(b 161
(k 0xc122d3b0f47d1e48d0609a7124085ca16e90d2c132cdf2d04961f53485a68ba4ef924221d3f34d5345d02659726f92d484ab4fd1734c593d4b937cd2b3)
(k 0x12d3e4d945c9dabc246ef42d17a69ee7195ecb1f51f))))))))
(b 199
(b 71
(b 117
(k 0xa0b7d3e558f92b5ba8113eaf284cb0812b5261cc8b1f48f4b5565b96a0599c4e6814f86c83a9fcb542f1)
(b 147
(k 0x2468fd35f2b90ea1a655a34ad1f5f25ca7ef108b3d4b91bc5950b2d15)
(b 132
(k 0xb262acc8f20cab0c55f96683a2265a841f3412bcea88a92868519575d5250d2cd172dcaf829967d1055f9e23098a5192e88a1a57966ad)
(k 0x18a7d2b50f05374509f23e9e256a225c9ba65adc45d7e7c976af04bb34bb2bce21d4fa4783ea927cb0b0545521242cb1f23e9967543542df))))
(b 63
(b 107
(k 0xf91d4732cc1f2936b91e7d2e4950471e46f1dd5a4b87d114b91d51e45d2a49966bf)
(k 0x374cb0bf3760a65adcb31fcf93c4b90f95c9022baf1204b94a8fa20a7d254669def93ab7c629165995d7c8b307d599f27511439285e288844543495c996d3022de2cb3e5423a8fad9))
(k 0x59c141847550ae48d444811f4166a15c85fc14f92e4ea40a423eb4c2ac757cb64dd2820be479fe8162495285e224c97255bac10ad7c98259ab25c8fa88a0aaf)))
(b 207
(b 71
(b 149
(k 0x932b6369fb7c19ab32b63683ba4236f95095ab71f25995a71942c1)
(b 179
(k 0xa55a4e90da5987cbfce92acc5304af52d046321c285be529a6748b731447d1ba0a5e8bb4cfa18d2f2ac8712691ba4b756c1434ce2568c23295eb9)
(b 173
(b 99
(b 147
(k 0x90a3edb13f8f8e64b9923f916f737cf92470f2dd2f022e76d38fa2ee3454fd05d244c943a823dd1f5c9fb1b)
(k 0x91bbcc943d073e41d4e27cc6d0d38c46dc641b0a3bce362a0ed336c20d7e2fa0e55972485f2b7))
(b 109
(k 0xcd3a446d2e83b4d212bd0d0e33e9d2c507134dd23092655a1aad)
(b 89
(k 0xea7134cf9294ab07f8d9d25b97e2fc8b699945598a529767d0d33e9f20fb1b4b53f6c85fcb5d247d6ead)
(k 0x236d92bc062a9712e93e8ea47976312f92fd1f569e4458a322a77a368fa95a65d93e4883ae24bf434e92dd5a65))))
(b 113
(k 0xdf23c7f91a5995e3c8a332b4c8b9ee365177c9be74ab42cdbeaaa2a7c87caaa65d05b2a1)
(k 0x7c9651b1850d304e918aab2cccca669fa5a74a2a3ddfe5987b9f48b8d9d43a94a608c13e5fe6287d59847982d32ecad2ae9aaf0ab5282368b6fa2e69bd4fd184e35095e1a69728493599eecb)))))
(b 107
(k 0x22ef95647cc44b33647d30456aaa1d54a5c887c8c73324e33bcdb7c87aa946d135834118a314633e9622ac75568e22b57305)
(b 179
(k 0x30421da6128c28b9ba609560ca3ed0412683a09ba593044574a944592e669223f91e5089ab9)
(b 203
(k 0x2b4355b469a7e8da2e749b2750c1569267491add05956976668f746d156c891a2d821f282c3d1b3dcef69a9443d1b6f95647a7e8b8652cca53a48b1b693be5a6b9)
(k 0x6fab4a52cce93e4a110e5291a508bf5c8569848713f56a2e75234934bc7d097c3d4ad910f6fa369fa428b82fd7252ab5a649897a95b239c488fb7cb923ed345c7dacc14c10f96fab246dd27e9c6dd)))))
(b 179
(k 0x20a5c98412add29505aeb7c8295a52abc18b418d92a25d3f2bd1b294932ad1740b0418aa51a68232982268ba27ead135020ab629f46548cdd82852b752a13f5fab572e9)
(b 186
(k 0x27e957894a57a2ec14145760a1f55e60a424fd5d484c178b4c515214cde27a85190ef111edd2bcb99fa2adf)
(b 200
(k 0x4ac85e257b05050735f8fa237075998ad3061aea4690982579ba3eb7c2b4fa579724aac249982588f1295052b48d254b95993ee9)
(k 0x3bc735d43aa4260a2e4995f1b38cdb11b51956939624f9269092ae91272e5236995ebf)))))))))⟩,
⟨(b 162
(b 146
(b 184
(k 0x1768b13cc104cb06868c9cc9b0b9a9e7e90ab688a96a18fa2cd3649a8c2e516a4a228e9963e9664ca9ec9)
(k 0x2e4c32cc994651126c28d4b2e4fec9304fd139b99f2ada767e8f91fd3f5251920d4b32646222a19fb25465034553b15145509cf95b20eae40d15425513fbe65eef))
(b 171
(b 188
(k 0x4e5510c23998f0f3751d116a48c77ca771b02e4e230c16ba47d8e399965261a23ea38ecfc5c8a4a72b94360a909820fec34849b5a5154663ad1)
(k 0x193174ed2f282809964c5ba9f87ccc51532e3b1b3ad0512f4ee3aa0a6a68992ef))
(b 181
(b 180
(k 0xc9344b70c75a53284a0d490b73847d4ca9c3356ecf28f19)
(k 0x1594d4426232f0a1c3cc94ca12a3bf53f47d190b14da929a926608992d6868c91f1cc5f0ae2fa6d931b0f98f839a6cdd1e69231d6944561384d1434434b94d98e46d25324fe3323))
(b 126
(b 160
(k 0x51c8c19e7f88946abc4cf923a19e8ead49d414c1889bb51)
(k 0x222e314b4c56e87a3a8c9971313a9a8b128d362751f32d6a8e98289c6c222829ba40a8e7e445492b251a931f4361e7c886accb94647c9068cad4c124dc723))
(k 0x1cd0526d1322cb92d470a36b711d70a368c8e623ca746646c925e13f519fcbd3264611f1d20a8eb44dd2f4b74eceb89864d5d3f46d351ccb74ece1087c74a65e99280c8e3ec7)))))
(b 177
(b 161
(b 119
(k 0xb73047f05b94e3a6597b1126651a0a8988e94b571f4873f982a70c98d8fe9d98229b27899ceeb)
(b 175
(k 0x192a7077a4c8160a9699992b32b24fc93a09ce08160e0e671f19273bacab94199aa66496e939d68786096f415163f13)
(b 183
(k 0x5ca3a3924c32ea69d854e7f1b3deb32144429cfa5b9568ead4126b32d47255972c9)
(b 199
(k 0x564bd2acb1324c72d424c8159916c1042b050e63a9c5660a3acb30e6c1289724d81cd77212ccb740a245898a39a0e7385997b1b3bc974998e4150747ceb33d6e69)
(k 0x73cecc529c8f28cbd05f89a7e73bac49a7e5bc7c16f2144c9731d0227e5b8d4c72e43f94a5c926b224299b2cc72668999e93a0eb73490b49)))))
(b 156
(b 130
(k 0xb33053530cb93240c728d04b94d4cb57bdc08b83d052724d5eeb039b1d366484fd2f2335cef60863a4652abcef2e51340cff1d07f5ca722c9860bd34d25266094f05)
(b 124
(k 0x4eb2c9723c57a64b31f4eb055a655e458fa52912599fc4765e829d6a7)
(b 154
(k 0x99a0b0426582599f261c5c609664c9f31d32c18ef991a7e27e8f2accb8fa7305)
(k 0x97a6ceb484c112f44933352f2a8ab28194b1d193ac897a9ab930dd69189f9fe3a6b93f4bcc33dc97cd414ab33fa3f1d99a5d0523aa4a26599f2aba96565391a4c3189a4aae5c9872344e0aef))))
(b 146
(b 196
(k 0x14ea325cb70b7b99067f097a6a3b210735d88bc451d5b94658b54498995b9623f838dce2ec91326492638a22c1)
(b 188
(k 0xb309329e3677a2c45ce649a5c5c94e49a8c0e2c7578ea6191249b444bd5e618e6689de7f0544aa515798e528fa61b2424d32839f26194ec1)
(b 184
(k 0x4cabcb711f5b860a652f14f2fadee64da3293029b1cb7414e2909266a936a310928986449963e9328c84497d1926526c9)
(k 0x97d5c2dca797a2e9ac3d7324c8b906499461a60a0f9a896f270f93fa8255a2b1751d92ef))))
(b 121
(b 173
(k 0x2a2693dd1f48ca70925284763f695655e5e8d27ca247591f1fd4e4297a5b9f2c3)
(b 185
(k 0x1191194e96eb930429d1e9c93f849f225f338cabc0c29b578fe08f3fd1d1f53b0c8993b48c53c4c89bbe8e14f138f84bd2eaf304b73be6699)
(k 0xacd4ca301733f32e9271979833311f3b91e6894747d4e4d9f2c909cd05613894747d4e67c4c344b957ab22be6a52996a6bdc15357a6d2f8d9925ba1e939de9d8cb50515534b747e26eb)))
(b 126
(b 112
(k 0x43cfd2931327f334bd03454f7089c549f1f)
(b 82
(k 0x67c4cfd4bceb3dc349111a549a88fa52a2a819f32308ec256697a7e226973be2333)
(k 0xe6a8c44b90cb58a468897289a666945425d3677946828be6790689abc40a224ca068a88aa658a7cb04305334b9165188b25d0526ca38da2693)))
(b 171
(k 0x29ea494a4996e6911b4e43163677a72933496f0529d3547420ab73554a5c97a578a0ab23fa94af8ea242e62e4384ce5f413dceb528d126ceb47d338ec240fed14d98a3e8d15397ac3)
(k 0x25c8f20c8b0bd4b9162ad929312e23ccb14d925590aa71077ba6a88a3aac956829c2b71722e51757982498648feaf24d3222709564c929c20d92919ee9952a3315)))))))
(b 182
(b 102
(b 146
(k 0x297434fc5324ce743cb13041f09960962132c130cb931a5c24d8258b44354aa2891a498fa3d8a631cc32dcc6a3172318a1ccd46415ce7f)
(b 156
(k 0x12718e7f234f9305094143e5498298213d5158cc725e5e84bbc638fa55a12c9)
(b 121
(k 0x47a5d0f13c7f384ef10c0975b46a5e2ba3e4ccc64ca8ccb2ac274b7318fe0967f47d012647b519562ac7f28da277c4c1c48f468fe6594a0ee3fb2c8f559121ac8f1fd32c9)
(k 0x2247f1251b2acc91e4c30e146a3a1d5966a9566e9333bcc32aca33249778a2a91113818fe58cb15ba667792e4591556cab51c8f08f99c7d92a5))))
(b 117
(b 95
(k 0x2fae62a3fa6c445c27c9725463a7385f4762a39cf9474e194b5c525727ca3acd0739aa3a2f9cea4a267c87317cc518d1d38450e3691be652c7)
(b 130
(k 0x1232e51503ac8daa49a3a2f972d70734f9164d97ac7)
(b 165
(k 0x14133515474c31594498684b9cc71ce93a4663a96649360e68d26cb93363729)
(k 0x57a5cb71ae30855a04b978c44c716578a5ea0a0a8ea2231d295788ad24893c491093291e5728b08188a3a82a123141ee3a2624f3ace440c2479525e2b3))))
(b 112
(b 146
(k 0xd5298be779fb4f1fd333243ca12819c288a3e928d5414f12e499a49c42fa9668993071537785cd164cd2511999a31902f94e5e2b66b64a0a5196290a96f9)
(b 126
(k 0x34d25034c43c52559a228fa0671078acd3a1fdde8fc64102a3598c629a2a25e3e5591649b3c45531265298d9def9)
(b 121
(k 0x116731fd1327c1c6671f11b3bbe489a3e459f25f)
(b 165
k0
(b 101
(k 0xb34455b17c55d244f91641ce15995641c5f1c5a3032c6839626499f1509fcee0e679c28c93288ccc16a73998d64996264a26299571f)
(k 0x11f4fcbb4a51126688a3e9fc64355768f93e3884ccbe3fd24c34e59e51d335b4bd47c47d6b3127e98b56327d))))))
(b 107
(b 121
(b 165
(k 0x20b23097a5eb26193e909454955426ce63f87f64b2c345363189b519de116991fd9329)
(k 0x23c524b28f9128490a51a528b232a49ce8fa2a1cf4917c5191e719287170a6426e4664946b98c926ca383a261fa7f2ac9b44e32d1))
(b 126
(k 0x92c443f9de5c99e14519519ceb311b399467799e5c9cef9)
(b 156
(k 0x5d9fc852649705dc9e5e8290a4ba128b132589564592ec9)
(b 146
(k 0x5cc0c40daa5c8d52e4a3388d12f9c34f0a38da9639a67070c95c93a70c642ee465c94624c9706b4b8e649c8d92f9)
(k 0x1671d082accd2448c2b92ace1069a4a1268932146b9344c97cc5440daa3463a45a327099ea5)))))
(b 165
(k 0x8daecb94241368f28d725db5cc347ca8a4e4d9c690847ae592e70779cd968297273b341fe524a4a323c7141572c7)
(b 109
(k 0x7f0a25ca92808ea70bc481454d70755192e23275204e64589713c8b28c489e27f3db340e6d53c6326ba0a8a9ce8499e69)
(k 0x5cc64719931f31cbb0cb6498a1fcab5d832632f11cd6a639f424ce72ac635d846e930741511335095ca2cc3)))))))
(b 187
(b 112
(b 146
(k 0x495314ed494651f11f2f8a6aaa329fa2294a0e5d94e415494ed07446871b3e4a1a3283a36b1a9e53a764ed111cd291fe66fd)
(b 126
(k 0x1314cd033dd13455193f4f92227e932ab232788d27ca529d)
(k 0x2cd014ed113f50f3ac206896aa3a8aa52233312ade223e4930c896793223a89504dd4449970a948f94e6ea32618d2405f229d073e5d617ce10f994a7e759cd32c7)))
(b 102
(b 121
(k 0x75be51d2ca341851e7590a70956af374cb0633052e559a251a648e8fe3d91d3e49d44d46689320c2c915596c3)
(k 0x186a31fce708b504ab8d8fef10c130d2e429664597651b5c788b294946429a23a92e448a340cf132c9d39d866ea440ff1d689c28c9e236932132c34b99e42916a5))
(b 117
(k 0x8ea4de2b322cd131caf3e421516689924b97a2368b344e7324932901ce06f94688eb1ce133ccd5783d902b322de2891365db0c13388b5c416aa2a739c24051535d251f31d3858e99)
(b 121
(k 0x689373f44ccb464a3525292ad1d20eeb21e8d883649167394675be4286735191647870914554b99222c97324d60e325474f9384fe99)
(k 0x11d354f9455291157ca0634b9d1938434a2a659c281a525db5ccf0d29499e8ca06cd1866ab0aa6a4a8c9117099ea5)))))
(b 117
(b 202
(b 156
(k 0x13541d1f2823465297a6b1544c40e4e83a26f108baca2a929292e50944cb3779860f2b94a4c768c14212d192af28aa26186d122d293bc732cd09819331d)
(b 161
(k 0x17a938f94e83c6c938889cca722cb78dd0c10f59538e688936a4894d9c9b83ccc2de0e8f96a478a667936f712e449868394f13)
(b 121
(k 0x133084ccd4f2944cf722473204248e214c6353956af22a80a0e89877a9e3a99)
(k 0x1ef092650748d130c38e9721eeb90a7315731d24c733850e6a81fd72c54dc0c5b89a99a4648c7f2dd4ed723a1549140ce282891ae4991fd0562859abceb20484c459ecd))))
(b 191
(k 0x122a7042a054e87345112bc10aa746aac8da66839ce6496eeb07f7792e539921ce9129da28d96eb906b3145f29c7f3858e669ce99)
(b 92
(k 0x61c0d054548133447d1b80a1277a1ea49ce7e986f144499)
(k 0x3c4794251d0c953b0c99a65110d15c9ae8a883d0ca7789861093fa2c245728ab45cebb1e23dc892651f6392266863c1d153349b1fe662131541dceeb))))
(b 146
(k 0xd5998c65f234c911bb99fa3e9c43f5a29da3e83098bbe5e6a9c280a3e81a9c2f9fa999ba81a530701eeaa38b554a6393a3a853b1cd146947029aac636a9931b52cfb19)
(b 126
(k 0x20cf746cfd47d3111b98a3e4e9c42649d5a8f147dab19)
(b 121
(k 0x11f809d631cbc7f14977c1487a02538be8fb24e1)
(k 0x4fd1f2cc5ca923a8492e4753bd1f274ab8c902619f4eb07d5cce675a9228683cc54f287195855b5262a7ba4a9987ba0ab920a98bc48d25f1d3860622ab53851b2ae3ea5))))))))),
(b 161
(b 102
(b 99
(b 82
(b 180
(k 0x64bcd0f2753f35c205e677a9693a1e6bd240dc4b17e8ec30813aa6a8b85268f615c90f4fe82859d733)
(k 0x42db6a5993170638ba02a49d7334fc4c5498ba4ee743cf31ce909be859de79a1f43106306f342d0f5182fc5db651d926b880cc4d753d3f43d57999cf2b))
(b 100
(b 77
(b 59
(k 0x190e85698a42829524f040ab2c0c3565388b2c6d316f8f46d)
(k 0x10ec92a43703527866258da2697123c7b59484268821b84794c4b15c7a214870acdf24c632d4a9278db41043b25d64986e158da5a83d1b4aaa1a4cec298a42198995281))
(k 0x252df44c44cc63d8de43952b94840de8f368ca43b0c11edf3253a26a422750e548ee4994410b496f96a799c298992548190f4b31141c41e6d868631364281))
(k 0x4ece49386e59840aa46d2ce1a0de42db026a04492cce20df3686f33162d717cf6b70a0a3cea408c2938a52482593c5f5990ac9)))
(b 187
(b 83
(b 109
(k 0x53324930353685a2e8b2a49c2a3)
(k 0x1130dc852a4d132444e9aab9be85a56a19ce7fade226ff0f45123e667f11e288ea07179a1a511bcda709520c90a1d68546d0d0b2c6d0b9ea86f31644f46ab6a1b1300c9d50abab847aa3))
(b 59
(k 0x892eadc710c92da744e9b444d1264acc1ed12438de36896a0c931e68735c8f3aa8c4ade673a662328bd1d2942d418991323d33466867f)
(b 75
(k 0x464ffa6ac27501fd04875287f50c3f225173aacc89a7a5991e1463fa246da4a1a58982c3)
(k 0x7f8ea852249d1b56133c2d2cca31145d043d04fe3685a1fccf2cc4ceda7fa3696a8659d04ea2286d2747f23cc92ccc161a5261))))
(b 83
(b 195
(k 0x37c1be75518df3f8c242a3d0b2d452d9268a865b8fe85bcc1c5660329a9d54d52489135332d50b518c21be3517c8bcccfe8ac4c174f2174db5990a266ff42d2b2cc7921cfec1)
(b 219
(k 0x9b2dcb3166c923c712d485085a69122691b3249b215331c4b50f3a0a2e29a7e8ac4ceaa30e1a49e63cd494ce5673957525294b451dbe8bcce267f03a9756609b9fcb52921417d9299cacfec1)
(k 0x23e86a8c7f0b39aaaac289ab688fa66dfa4a7e2ce1b131baa6a92308f259b841474d50e3e3f992292ff95828d673d8da168abcc8a92b1c4853f966c1)))
(b 195
(b 59
(k 0xa31fd172750d0a36fac48d9923251b42e868bbcc1576fa7f853aa2e28d122164d4e8504e3613761b13)
(b 75
(k 0xa6c9c65584a30f3173bc6fb75392cc296866e87f0f4b33bcff146dd3ad045c9de60a9a8b96f859d6c3)
(k 0xf35048f30cb7a2a93986df4a45ba2e93c144543a6196693a5254c4c22f4d6197242850476a69e56133cff2cceac1)))
(b 67
(k 0x18f2154d42cb5374325e6869365aa94182876880fd62875b8872cd9247870cace750cf327e959beaba5a79c4cfe75)
(k 0x145e6b31b50d13485374899e6b90b4c103f2d86e1e89e429ba778b116d66594652ccff11b8fa2695b754351895b04e1374ef2c2a19de6ec4cfe75))))))
(b 130
(b 187
(b 109
(k 0x38adc9b216798a27ba267f0144a67f4f98a5d96255946226f34d9d42e2713f8ee43a741fd6e54a265887f1c4451d546608209a4754d95689039ca6c144d3e5298a5d93d1d4b75195681)
(b 100
(k 0xa545c412dc9d50c3cd123a85d633174e9be8694427af33a96e2ea9281)
(b 82
(k 0xc115399c5d4f55cf342c99a176f1ee899564d8a3c4cf3a6a174b266305337f93aa183a9c481294e12769b27)
(k 0x41a745b2ac295921497a38d3481031a3c514e8b6c32264797a609021ee8996d6e61847b0d431a53b27))))
(b 115
(k 0x9f899e6b70479d53e7990edf2c4204871fc54c7a44d66754f91ec1)
(b 195
(b 117
(k 0x11323c9b1e4a903aa6cfe6d91e8a966812c4b9)
(k 0x11744cc303fa2481899525893ab729685912a196e3fa0a4e826d4b4b0fea34549d89bcca1a3e79a2e4e875274a31fd17478504fe81184b723c892a4a5274b945626df))
(b 97
k0
(b 203
(k 0x44d1b4d48114a3f8c24d90b44cb9448a6c4ca9184f742ceaf3036c4d364f98e5c86144ca9226aca8c8f24e1f810eab2740a6ceadf07f4f83d1a536589664782d27cb340972c1)
(k 0x1d4b71fc6108fa26a33aa528a8c24fb7c8b93e5991ec1))))))
(b 109
(b 83
(b 117
(k 0x2ac0ce450685f168ca4c4672a4ba9f1ec89314c906a10e67164114ce750685f2f45a3d80c8be75256ab12186bacba93)
(b 152
(k 0x2dce29f2a47b3243acf6933141263fc84a21bc7f759baa483ccef0d58456542a0b854917465164eaa3)
(b 112
(k 0x90a8ca11b489294e121c3dde61747328e422987b1c4a314e267f071798ba9899a5085aa903b89942299565290ec9)
(k 0x51c4d0f4f417e2633942c90fe236868f4a924c95a267f5180643b3aa8c7b1cd92f3))))
(b 99
(b 82
(b 59
(k 0x1192dcf333d311e698a741c56e2c2f370a624ec844e5be64aea9092149d3f4aeb30d)
(k 0xe30d04f7597654828cb238c344e98232a925d884b7ac838874110b4328845190429a09d412151b7dc23286a67849b85822b29d504eb49c874ccdd86836a8c350b40a41a1686a439ee9269))
(k 0xea08e513ac9b4e9764f9ec43de61630f3bc23e4fac93a228aea36f8c960a1c0f661484c92886fc3521304c937549348c10289ccbe238ee5d9ecc50df43a8cea93))
(b 115
(k 0x9f3ccc10a343a24434ea3c912059399d58293)
(b 187
(b 75
(k 0x691d428e7e348f6758ea548de5da249b3244fd461436684d2b5ba1c7ba26758f743e8685854adc7e99828d950b4ce2e7f)
(k 0x28d0e4d9d44e9361464d99d12690f60be9321c34a256e4d8349ec7f2759261075298730f3648be399d526368b143c23a8d13384ab4493a0a317c53165267506a89274fe51))
(b 195
(k 0x5bc149b2751330c1ecea44b042824f90ea55b93a6083fadcc13a9ba8b9c4c28eab893a08795adc7f42de60ea7f224712761a51)
(k 0x2a4a522460a6cab21a79992075be93043a956e13552add13434ef374df448c24d98210eb70b16fa8ccf1e63fa7cc126cea71))))))
(b 158
(b 112
(k 0x106872ac89a0a549e66f992a5121418f638a743ce2a5da269309e2ed133d99293a840771ba05e62261ba045318cdf2788ea31e687a7e9ba4e10731998c9c856352cbb49d3343e267f)
(b 152
(b 100
(k 0x284a7534cd0e0783f1f10223e533a9267793a8f24e899fc194754fd425e889d1d33778266713ad044984c64f413aa85ba26c628a639a2699936435134cd3dac9d5026f)
(k 0x50ce5929326c4cc93879fc8f))
(k 0xfec944c3fcc53f2372121e938fe649de2bf151fe2673a4c13fa5a6d9228490a7e9b404fe47b041367387855e5a8aa6d925342ae87cf5029ac4d374c5434fc243312283248a7526c9340c6d46f3)))
(b 186
(b 67
(k 0x26c5b0c1479562d86e43b24049a1a3dbe869564d9b7275bc6d454294da429564090650a2a498419621fa868712643a7cab2864eb7)
(k 0x14b274933044e982869e64d902c9454498511418dab2a1a96a99d50b4b49379a4e998a7d653346d652751d24c998ca21b1393a96a9992a4b75bea3))
(k 0x4840eaa389a16f3225273bc93))))))
(b 149
(b 152
(b 158
(k 0x2264f4fd1f43c8f23689a929fa1e21b294cc49e1a989c21d67f1f37847e7e9793c275478984369b134ce3f2747a8c44e1e8aade9f9c2a4a867e8e144c9b999ce7f)
(k 0xff4925eabbfce14a51507f86889a1b3345692ef2528a87f455dea739c205467e99a8a8899bd154bd4777a1e73acd1f))
(b 112
(k 0x2671713589850cd4c953889c5ca12a50b59bbd050bd50626989474be1a85a7eeb)
(k 0x1660a1a0b5d0b39c7396539d0b89ade709fd1553992ef2267e9ce051a9d2f8fc6c94992878ff1339dd61c44a59273a661672d4cd573ae26932d473992146d71fd1589a9ddf0d)))
(b 107
(b 158
(k 0x1ff213bd151154da4e49b244a5fa97a4e2dd3f99a167f23e94a6613340d049ea668fca51d6fa16283335656f3350b47e42a3)
(b 102
(k 0x1e642a4ec91b4809b642d2977a3a939fc959ae6f838d051f8b88bc6de6256c94fc7f45e0216f6fccddea3)
(k 0x296f3454ff49c45549779fe1beef5352947d01519ae7ea4e0a6c5e92ff0f319a92ef404fe99)))
(b 119
(b 99
(k 0x9cadc3249293a7437c993056e6d023ee6df7585063664c7d0b7993668a02a323a7ea0245cfd40652b29ae8590b7990d49d0b4fcc13cdd67f)
(b 203
(b 67
(k 0x52a4eb732414eff8b93375992939ae809e67f1013049b999be75a16192d7799deb3)
(b 75
(k 0x28c628979a1a499829901d626df7fb444069a5bde67798e0df7f9e6a3136799fc493aa9c027c7d46756f8da5298286bac2670d6ba7a60a028fa164fcb73247f2c56f4751750cd1799deb3)
(k 0x28de66f98e64a244d04cadd652a89a36b049b4344c94e1cd3664826e3e7fb7c44daef33bd0d4054675)))
(k 0x9b9ed35d67fae2df185490b397a168ebccef061acc3423a7953b0491a2e8084dccdd61d6c14365208fa5ea375b7d014a52b5246124cb742cc127c37e9a94aca28e16146eb42d2b4050d3aa9ea281)))
(b 185
(b 95
(k 0x166892dc613041fc75345be51877b7d593ad4b86893252999fcd160a84051999fda2799460fe5bccd0b50dd721)
(k 0xc95996e7145cdf3ad0d0b31fc9a428f337cea3bd5986a8446cfd4cd6650ccd42c1fdfaa1ccdd721))
(b 191
(b 95
(k 0x2dc6f96ea0a9a3bceb26c93215430d22416d021fd426887a7788ac11a21fca13445196f4d75851a9cdf24cc12167e9fdfe67c849d)
(k 0x595bf710ebb087f2dd430d2248f8a3144a11337ea26a19fdd667c849d))
(k 0x613ac485fe85a5686a02a7052666859fc61435fe11b68a3f2175a02b7039c2cfe5887f8a29910b44a264dacd46236d7649a2f3)))))))⟩⟩,
⟨⟨(b 116
(b 97
(b 154
(b 191
(k 0x26e82bdc8bbe432bec4064652a0a748cb09)
(k 0x11753454c74e9293053e4525397b9f27e845b0552829d31109fc7dfe80c643f54747e9a1523493238d367a50c242463e3a92a7ca8a10988b05392a4659ea0afb))
(b 148
(b 175
(k 0x1ad16c111f4053192982a7035d3cde9b11f759f27da84359ee95a0291aec92a6698a2e29aeb8f8aabecf995a7a8f)
(k 0x8fc143e622993a4f1099c052745d0b5382231f7b8fd36669055daa423df291a3a8fa2e78a0a7a84cc95333a6032922e32a8a50a227ca0afb))
(b 112
(k 0x859a427e7b22cd2418a14b84cdd6cd29d57414d34ac9f1f125286ba6992a828418ca46d75051ac815395f01)
(b 124
(k 0x7b359bca10bc4f4bc832541f755164718492e4ca3ce9)
(k 0x4d952278848cf171acf13a576699053a445d4269a57092651e1371f0ecc1314b120c953345454247ca142cf7349328f4bd2f27136194753e50b3a54e9588e0a19fc24fb3a51e6292aa3)))))
(b 124
(b 90
(k 0xa31c64589215d2e9b182990751ea0a4155a4b86a27e6f01235a6cfd6092a91091849f282825d8248c7c577d9fa1f71f819e213389becf11e2608a635bde7ea1)
(k 0x206a1136919c68b8509dc6f26e7e8106f20c5f2555a4c84fdef1f4cd2748d17123218ae7ea3ee34d85f0815b9464385f4bc7c5724542fb))
(b 112
(b 132
(k 0x13344d3f0ff438be41aaf1f22c15aff2563ee319c20cbe3d8ce4693f20d4e82842516a13fca719cef01)
(k 0x1fe99c7c424b257c045f42ce30614c916518ee4b95e4887ca6481414915683891640922a926582244af4a87b1dc0bf0b389ea8ea2c304be0ca8b3b9064accd42fb))
(b 100
(b 90
(k 0x8f8bca70ea7f8e233c5c212af8ba3e7fb8c284ae2795e538b7a03352952b8490174ccc3ecea1a55e388fb488b2508f5244751c49e9f63aa7294abc24b0999a8a82a84ab3f)
(k 0x10938ced3e428a8fc4c953789b29c958082ba2e9b31491255c6fb14e379b691a3e988267357d9bc26b09444de89bdceb45c113999554e21936818cf019f885c7d33405171362bc8dc681))
(b 94
(b 90
(k 0x7dd2d4548d7b2467d94edb4fc579026d8b234aae671f62a87548872288d2216ed1a55eff24660848cae751a55e40a2c99)
(k 0x284e326406537b055257942405b64c850a2c992454571bec37886978989365f33495284a76d87f9be7e0873f48d0b22dc681))
(k 0x176871ec183012edf69b00b6f741b4dfe4d8de3d8f748c813ecc133b8c47d022b9c6809761d445e8a2b99445d76809c62ba3ec17d841475818ca9ea46999d252b8da68b))))))
(b 126
(b 112
(b 186
(k 0xab98c5554d453fd131ea284837d9ff3336c38d165290e4a9f24cb4c438f6758d64587b698ee809f61d6713e49938cfb4043ee664c8fd069d)
(b 170
(k 0x3fe76a1b8cb14fd130b3a768b699f275c6c8884320d131edd69d9a61a64346d1733)
(k 0x1574b4e944cff3e469c6d3f069be47dccce94b4eb20e163e5338d84c95467899fe7f0bdcece945a1676a129593a7f9f2e3)))
(b 94
(b 88
(k 0x34a84772249b18c8323c6b0e313c6f23e5617e2e35b6cdf)
(k 0xdb78c3d1b4050344d233fc48dea65a06718aac3df6809ff1f20685a260fb4e90e3e809fe6f13a1096da74174872345cdf4091ef90fb87a1681a0271a367c91e7f91f404fb14d41be53a99))
(b 97
(b 148
(k 0x11747886238de8b0829e30f45906379327a9fe7ca46bb47c8782bc3c449fc8f75a2691a2e8f83fbad1110f78a2284cad2748cf904b47c7c87c5d169b)
(k 0x11b037b4d0b4ac9ec8e228f888a05f2e310987a36a8a02718549fc4f264e3418829fce343cab03e3b91e3789f013e5a68b3ad13))
(b 88
(k 0x3ee870f11740906478af3346c2227f7d91e8fb6cdf087c5dea88a0a09b60a0b0f38df66fc8c25ee381a2247a467da2e01f4495c6311c7f10d36d3)
(k 0x1a69b05f1be224c8ce759763ad1e43b6c7187db6d2334cff4d98a5d87d97711132918c275a6cc5879fcab)))))
(b 161
(b 91
(b 88
(b 186
(k 0x2ba8cc946ccb274db09e7d8ae4093a65adc508bed311b519528f)
(k 0x1073dd368d91262d3c4cd4628e3693a168f0f76d952bb1256da3641d493ecd399c0436ca95d93651a6a62935305f63147f17da70f))
(b 158
(k 0xcb2c51346ca9162b714c9d0a125d1255a6a8f96edb02a9bd424e91f14d1e5898aa308da6a9b3fa0e8989726e3e588dec9)
(b 179
(k 0xfef72dca343cfb2a4c52242b4c15153134e3e5598a3f9967d98443d76548db3dd2e4fd92629a6099a84af1f275466f)
(k 0x2ba8cc93ec5198b0f2250b0fb304531ac8334c875b9362854613587bed314fcc94b9b632531204cb43d073ec9d34c4fcc227ead254752b84ac64fb69a8cdf1f))))
(b 103
(b 96
(k 0x4e51309d8da2621a1e9711e8d906050c5cc19c98c8f99a2c4449d22d170f8ca5591e7d840bacc14451f9c8ff27f114e51f30b6c1334091657379113f8999bd1ea3)
(k 0x45b042754e5595a6091e5193f41c8f7b822d4f073ec9d23e3e87))
(b 87
(k 0x3287a1c3594a8b1842ed0e4781f44c61234a147cb49168f94e7c88b254db6c2c4ab8793a1f29fa748b47c47d1647892c051f4eb6c4e9566590624a270f4da5c3b89d4391f2f92e338feb7)
(b 99
(b 97
(k 0x97164a30c2405194b9169b2dcdb0f54664a82aa2309f2889f620f253e67269)
(k 0x13f21c29caa4d8c3330819c9f63095669c3c1457d955364653f0db9c892fb29e1e972dc34cd2769f699a2c3f9164b810e1e8fbecc247815cbe8b1b4431d53f139879fc21e5f7d98536c9))
(b 96
(k 0x4936c5911f2f91e378b27a93a3084297c9d4fc4461e7f23c92c9133968d20aa5923cf93a4859c9ea30a8c0def7a791e80a1e4045f36d3f23e3e97)
(k 0x222a33b4ff27446d46af91e64896a8c973267e18aa3274a78790f2dd331848b274c925e3e87))))))
(b 171
(b 91
(b 179
(k 0x91c95eea2a0e74a048901825364cfc7f7b946749168f18a44a7ea2aaca2a4a23699aa426d5651c3c6f265d2b4a3e7f9eed312e7196e74b2c5ba5a25cc949ce32dca3a29b6fb)
(k 0x224fb4cd291c6839969183de0e85a66fb46529969fe055c146a65a84ffa4a2d0918292996990c17a89fb253338d1e7f9252dda6136c92dd9612b2d49d3f585f71f))
(b 96
(b 103
(b 88
(k 0x46d1f5b47d1712d7da36f737c28cc17da4a3a94a74ccd3b0451ea4a7494a32b4c204fe404ae3a9a68f888ba5558783fb0555494cb23)
(k 0x3ec1fda6918de5191e7dccce307f479c69fbfc4b9f6719a61f72d444593f83f9952d47cd351c3c1969a9d8c205783ba4c13ecd3224719f6919a665888ea67))
(b 94
(k 0x3e51f23d09065a2cd211e8b43ccb1953f7d8b2a12ac3091f29c19184d23e48b47df64fd2d84a046488f19ccb378865389c8db2332d163e4ab194c289)
(b 100
(k 0x29a9fa5a99a044094e748c221e817c96415d022994e204de05550a2c6f4fd1e309a443e5a329c699a7e88a3efb0fe5a50f4cca5699f699)
(k 0x21e5738c478df3f45c45d1e8fa1e8b0818887cbed095092a4b4f948d4f4fc61448545ee193d4e942481185327f))))
(b 86
(b 103
(k 0x60beca32acb70ff30b4c8f1d27da1e609fe47a9c0758fb4c815394260a46559768b)
(b 124
(k 0x132c12249512e1fd163ed4f4bce33f5074fd1f30a848f)
(k 0x32a8499021bed42cb06f58916812ac5691f3e50b17c8b4fd4e4cc65234ff4c962b711f7b9d27d87dc7d2343df218b393ee220caf74141968afb153879f6f95085529ca119532a3)))
(k 0xa120428b1f7b89922c832260e5588ea668b3fda6b743c8fa224ca8c5b9a64198a5d91e20c8b194bb23e22a9))))
(b 124
k0
(b 176
(b 91
(b 179
(k 0x2d3570fb71cb4e927423d4f7b9d27dc9c4c5ef1b09acddf6ff07fa7a0271892d3ce3518c134cb15bccc26cb1ad94265982988d6163355d49532df606f74a8da70f)
(k 0x3a49a81bd46d323c9d0ff9abeccbaba64839d2718de7bcb425e627b9c64e822e5aa121e5bbfdf669c7c84a4e5baae8d91e2030799858aaca332e1eeb))
(b 101
(b 103
(k 0x4092e55b04a3314d32242468b274ff4da3c83)
(k 0x21ca12644ccff838fe98a3e07f76955a671adc43d09889f27f91e45932a3094be512349d247a0a8e87ccbceb47d0123e128c9fe7182f13c7f23d329d))
(b 94
(k 0x1bdb69d23c8b17c3a4ff425396da4701012d1e8b03e9d6dc7c23d114594258a5ae30d6b69829290250996518519bc8b3ec6b2847f919061bd630f)
(b 100
(k 0x10289942a5962444eb4b4e99987cc8ca14c49d3ee1e6f13a1940650254a2e2a9664a7d8eb3e5514b542899fc91a3e7da5a4c962e315727533379d63f8fb2bced2a5168f)
(b 103
(k 0x2ca37c3d0129c8f12388b8c15dc6378409ee5f6082bce51e8b25a0b28519471b067a22650a4a32ccc71274d27f)
(k 0x23c0968f53db67ba2c3710c1a6f98d9062534f1277da52f929db67f094986568b8fee3))))))
(k 0x21c4f38c8f2d49110e459062b93322cff40a261dca720d3a1167fbdcf969adc22d4220d0f22d023d4ff2a49947860a64651a46b23d3a971a6057458aa81479225b93a30a9289932a3))))))),
(b 179
(b 161
(b 117
(b 103
(k 0xa7e24591bc4fc891be9e959164acdd54c874cd0b9ccf4611de74a5699a7e03ebdecb2d9c9c616ef718cc52acb113f4e9ccc331)
(b 87
(b 223
(k 0x44e429f8ba7710f9bd3c77a4e53e7f254e416edf96a6674a7f3126e878faf9)
(k 0x593d52d043d452a2f8b27a9747d0ab076622c9a442cb65992e3082a9f46155899a1dd68104bdb74aa88d2beca43990ea9aca558dd32d3f4c50796a167a9f339))
(b 199
(k 0x2553d3e56d284236713e502126b327662509a425dfa21e7ad941de934fefadd9ead285a8212f41324ef46df259)
(k 0x8da04f525d2d039a54de439265594a2c4a524c4ae2a972c94f2552b8dd84205622fa0e09aa1294b196845ad47325cb14a957310ebb08d20aeb76c30f3d57d2ca3655a5a98ca565))))
(b 165
(k 0x13a690a375850c9c95204b71f51b2e672df0fa237212c89d9494a5cb4d170d2909029588da1d1f35dbe5c93946cb943da689)
(b 189
(k 0x2a44152a9d1a437952568e2348fae948458e42939ea87a66a9a5a9f95295885cb4c4a17693d5054a471a1eab27e6d96eb96990f27e2d30f3ae6654a865ce244b6b3474c5d289)
(k 0x1ba8927432da62e93a5994a2695217f3909caa51766962b71e5290615ca722c9128590e94b4c1ba7346c7d4a53a4e4b9134f25b86117c7d1cca554843ac4cd1cd12df095bacb982ba52b31))))
(b 126
(b 165
(b 95
(b 112
(k 0x2946915481134c12843bd468d9f41069db08fa9ca1a07d71a766a0fb694563e59)
(k 0x46c48d0d544db46cb2678ca5ca746109746e4641962df1268d84bbbc91c6c7d398c6c10931f52e399de94824cb2a51f5b6252f52e636d3))
(b 191
(b 63
(b 101
(k 0x9791c9c4fbbc34e0a91c6c1dd659aa1adb)
(k 0xb6aca9d37c2d3172dce33bd3a56b7414735434613ea4248d5a4f88dc8d8224e8deb4e94850d5442285b65123939de8db7449cdbb4cd53a81077add1b36d3ab9))
(k 0x1c4951724a93a8136c7d17e69897919b686a94236a5919b6749727907d529824e95a236df36cd328cb7304732e4e269))
(k 0x2371574a466da9477a4e91a1e6da361a7512de0a48d7269023f699aaa66fa429ea2aa8a04952ca0a5c83e98281126ad284b91ea82946919a65ca74d339)))
(b 177
(b 160
(b 95
(k 0x719076111b2fa1634c832de674f266919668993a6990626cf45b8de8d9be1ba554e5694a66652a541a5824e85acf)
(k 0x33c950ddb08256c323414b262ca4a15246ea5214a56a674f4f4c133e92690692e9964a83e974833154a50ac2a914f314cf609d28296610e972d49f6592a4f46927a94a672d415ba89))
(b 95
(k 0x2669371bf4db34d3f2663ea36528c19ebd4cf)
(k 0x41432dea82a523fceb52a92591744a45a1748720c8117e51906629f4db52942a937416a6a859d275a0224d01659ba82a2427ef54e91e596466e8e33fe626986da74e92dd274c4d338e0a69)))
(b 117
(b 160
(k 0x13e54a1c952d46304494c734f93a5096a4a8f2dd062c8ca6a50a9ca4a99e8a9cf5fa98869c3e1675a040fefd67a9e1ea919cc8b18ca92de7a99)
(k 0x9998c4ad26e33ac4ce8275bfcdf44c7348c2ddbe13d9ca4dc6878e6fd113b29fa92a72a793953c8b99839c3c8b919234ccb708940869d253f4c8ba5494a9ac6e7af5))
(b 129
(k 0x6dcbcef13a75a0a7ea6a7f93f77adc9911b7f91f7a8b77e90577b7c2dca3809ba65834a532b829dee9)
(b 189
(k 0x4aa027aadc999de7aa0ad33f454ba4718de828d343dde919171f505484b33a46f7a9fa89)
(k 0xb7809fa6f8b73a47796e4e9d2dd34c415a65ba9422cca74ae692ad0655b996528fa20aef3acfd1337eb7c4ad4ae94acc4f5))))))
(b 146
(b 165
(b 112
(k 0x1f5eb29374a512f77a826942cfd082c9dde9b9027ea2458893bd4fd18582504fa99)
(b 160
(k 0x29edf49c25ec190bf4ad12991ba413289b4a7aa8a8256d735d452932949bb635469317)
(k 0x14adf2461a6974ad3b0593752ea0c8e2f274e55742ca33f40ad1cd5f41a4aea45c45d329cb04b11129295ad34b917525d30f)))
(b 157
(k 0x20a9b9a507129809073d69277af2c129e80a2e85899a7d17839decf0dd96a0aa0cc41f50b376d242e52a4851ccd2b3bd233d53325)
(b 160
(k 0xe65bc949d37c92a7a6fab44c913524992262e415be54b3c132b77a8994a52342e4a98a264e5254c4a15254f5353d0ab2993d4cc85fac1)
(k 0x272814c5492950526428d9f132825ba5e4c92efd41c51a465094f41cb73f4995e48796f250998da6a9f9a67ecf582f5))))
(b 116
(b 132
(b 154
(k 0x414f7254e93bc7d404a11ee829de91c9499052c04f7a0a470d1394ba925692a5c9d2f9)
(k 0x45d1e9704ba65f29995a94a167fc3c7ba0a5092a7f9ea7cadc4f53f4a51ea789cbe53d4b50597892c2d294f61eef))
(b 112
(k 0x4e9f4771c41653a4aa0487524511741dd264e9a4dd25234a3ea69522927721c814d62a0438d24f23cbddead2641ef493e62a26b157793aa1)
(b 107
(k 0x274710ef869f41f61ab123c38e52951224b83a61e8b349de21f291d3331473f36c99bbcb213ae9255327eb3c455464a926458749653a6d85f44d25778db5e5290ef9f9c6749f24cdb6591e51ead)
(k 0x8f38d311cc6ea7e479424cbbc1f526588ef1acf92055ae902cb3e4a568993e4ad20cc52562e0d2ad36d332a4a5264828b258932e32861a9d))))
(b 101
(b 117
(b 191
(k 0x531a49f2a517264710398453298adcad11625cef3e51b3d467a7a1a6491f4dd0d3e4f55ba2e59)
(k 0xa0cc4fd2ac1c761bcad2a3a64eb1a40b2b7b08fd3de6291aa4164fd549d615ef9a0d249881ccbeb738d321a6b75493f0b097568e6349927196e1f2e31cc1ad0e398beb71dd320beb723c9738d531f))
(b 99
(k 0x10749a66698ff0d1e416e56c7dee7ea1a7a9f349)
(b 105
(k 0x918c2348eb4b5051a61a9e8f274851be4df24cb73acef3a4b32905bca60aa08972bcf2498af2dc8724cb241cf734cdf3fe3f49)
(k 0x5bbdcef69a627d524bb059524af8a96e38a160e3adc7cc545c8f2ee52f9094adda610b69aa4e9216b8aba74ca6622028f9c64150b94b4e1a95))))
(k 0x24aeb56add31315214f4b128492a7a969ee7fb4c99040bae5227cdd2bd2b448d26982fadc771cd2b4b4d348d32c109bde59e112b92664ae9))))))
(b 117
(b 161
(b 199
(k 0x1614c52d4f41d64b0f1a67f869a5ca1274b527c8722e1e8bc7c6b8de16e891dc933e8438eb354595307)
(k 0x59cf51f43d170755094a55c1c10798acd0292883a3e3e9d696cd4fd49c459fb3145d21aca2483a62a910775875c1cdda7a5b29))
(b 146
(k 0x12d0ea9c87d1d49131d122453925e82af0839f4f2cb0fd599fe24d237ca0edd04b90255c5df287a0f292a483a5a9c883c844b5f3176e9613e53da08ef4050f46d1f044ce56f073fe5299)
(b 126
(k 0x8dcf50f47d171263ca943e9328b9d6cb2729e9f2a49134494a27b0f45d134cb7424cff6ea1e898237238bbe53d43d132253329)
(b 121
(k 0x8b93f2923c9c912548ea8b3ac94a94b7284ab027df32939992999527ea26dd1f247c4cd6a5593e50a47073f66a9e848e7b0f3f5171534cce7076e883a7d49123879f22dc9f22e0e699665299)
(k 0x22e9741cc523c22e0e9f02fa660e98a7a389f2b7)))))
(b 129
(b 126
(k 0x4fcb73bc48cd30d484e904ec7cd2599d674849a2d5227652cb09d4ba0a899de99a7e8f9fa74a1edd)
(k 0x43cd2e927c2856e4f869948a18fc14524a16f9d254a26dd01f6931f82aaaa6a7a999d2759f249491a0a80a0ef93ae52af27a1d5394cc794f682ac83cc7e0a74874c5d0f416526eafccb))
(b 165
(b 191
(k 0x1df172ecb737c8f24e2372511f17638b76bb4cb112e5b85ba74a57797282a3e8082c6de9d37c4cb4d238d9b6cd)
(k 0x47ca50d2699326ea2e5791e9e98ac711b4e4d3434d23ca7a80a1e8f88da74ef2dc8bb4d32cd0cd699de5ba029d9be8f9fa838dd264634d24495e698d363a5a0dd34a84bb5bd262ed7))
(b 177
(k 0x4d4828e2508b73154a65c7d47069265a69ca6662b1c894f4053e66ef6fa666a132a147c592a4eb6594f8298acd)
(b 99
(k 0x45d3337d3532ca50a4b7e0a6ea6a8bc7d071be87a0e659ba7eb5c4fd396f85bc7e0e7e8596727d2e4dd2fe2e89bc4625ae8f97e31cd74151f2447d2fcf15b85260a99a0c82c1cc50ea44bc5a725)
(k 0x829d494a655321cc52e4eb374459326e9173a58a133231565ccd42de0f292930569b5c293014ca0a759d2378fa59b34b48fa94aaeb2a3e8ba5a598754a48b4b46f2e441ceab4acda6f1)))))))⟩,
⟨(b 107
(b 146
(b 112
(k 0x2c60f333bc69a664a97677c5c0fa67a595b0b)
(b 196
(k 0x21e7319c8f1fc9f0b14c97e74a8c56cd33162e74a5688a168b)
(k 0x934ae2e56a2658b2425e564f89fc8d113e47c97f2b928699ccab3249328cbf16348d1639b162f0f24687a228a94b484f54fcbb2b64a89839cecc52fc5361e29b75526965c894a5deaf944e2eef)))
(b 116
(b 132
(k 0x4a52e5ca6e7ac5d1e88a9eef07d528ea389324b92ab707d4591113c8b19d0648883444714b9630f15287a224ba465c96ee3)
(b 90
(k 0x1d3174ad573647325c4ce1642e2e7a9fe81b6cb109aca51547d9e5c92a58a22e3)
(k 0x17287ab4952a4972c411799b14cf879b65b9cc4cce610b31c54489d59e1c7234cd62759721164f38c5f16e71a1f1556a047a8e24a8ee3e96e0bee920c772dd5aef)))
(b 121
(b 191
(k 0x1f30b45cc52e48908a4ca763e91738df2d347ceb22ec891ead08b9cd2e628fe5595a47874c2d0f4cd3ec1)
(k 0x908305567ad347ad962e86839d36167ba2c43d474cd0b455a62a58299103484cb2e69b1f3e4eb))
(b 101
(k 0x4ee0613381c3e226dcbd350e66d92e1471725c8f3a96f1f26640a0e4191e6c99639bac1ce1e073609a70f38eea7784bab4e25b85bc84ef8385bb4cc528c7f27c8f3ae670b)
(k 0x14945933291829ba46a292a2fb232e5d26dc4492a2a182732dd2516f1508d3eaaee994856adc993ac23dd669cccef9a8baa5cdb0954097283ba6230b)))))
(b 112
(b 129
(k 0x9fb3455254c14548391527e16759568d117459d64bb2c751f26697edd)
(b 195
(b 179
(k 0x25a9f9baf104acfd82589d2668ca814d42d03ecfde266b2c489424aae49fa5a99a92748954cca94b582a5)
(b 176
(k 0x69d2c8b36d3314297afcb11de4094af93ac32e4271a6b1f)
(k 0x11741d1f44c2fcf98b9ee75ae46b9d67bb2c4562e8fa265f9d7291ea83a2a81a26dd2268f9ee96a2a5f9d67c850c7c5f22c9f2ecf93ae0ef1)))
(b 63
(b 179
(b 101
(k 0x176db38ce955c5a60e7ac8515077748c260a7a20f69464f59aa2a1df195a5373d61b33)
(k 0xd71ae54afa9fa324aa0e9906b9f6669f9ea9087cb358281a0499a7eb94544392627f373d5194c93e8a92acb))
(b 149
(k 0x25283bbd3f4ed354950d207132fd153ad2b099b04b14c97e7c9d70b)
(b 125
(k 0x4bd16a524c9527c21666a2d4a499624ac7c22e6aeb074c2d0745e5292a6a42e2a7f8d73fd35454c281866c04c74550b40e721338bb350b21e1a99)
(b 113
(k 0xd792a6515204466168aa2e8fd641d2d72fe167f9ee89a029fa0e8aa3f293ac10f0734cbf5292e509228a8834553335)
(b 101
(k 0x226bf11f7fa3359454eb07a9d5658b9ee0e5d63051535cd385e247c99a41e3e8a866c7dd65fa043060e859de8a9769920e13e9fc1d0b609b24199a5d8c142dde0f98bcbda729)
(k 0xf93e9d232b4cb10fe43962950d38b99a85a2a2af0b4052b41daec12ec27f17195156697f35))))))
(b 217
(b 95
(b 146
(k 0x12d44495494f93fd034651f3bc3d5de304951f6671712969a424ce3295a230b)
(k 0x40c91206c1224b12eca1254cb47c399a644883b742d535824ab1c17e028b90b779f23a9ba08b85a24c13d47a9f596cd))
(b 125
(k 0x9535d1104cd171754b34889f4c7)
(k 0xf5465454d4e942d073ac9544411556838d74a85a5482671f839a6819f32d1f31942d213abc4485ae95a6686a0655616899d65fb742455a5091a388aa6390e3a92a284ef35d7e8f9d6b9)))
(b 228
(b 41
(b 179
(k 0x112ab25cb12849f0ad409225093f388da3e9e271a67651ee77a174f12d529826110b47d4a6597f0d)
(b 191
(k 0xc1052c1cad224be269b2869a6389065da2c83bac295826695a58be41949a6b9a62f840984b1194872250d60976990cb8588393cd35297678845df28d41dae7d)
(k 0x81a9a9947d0d3acf710b3364281a1add20e25f1f3e4992fccd8ba261fc9f38cd747e173522e7ca5a89a064fe42f1)))
(k 0x3058edd444ef3acf747c0998bbd59677b34bf0d33e996669623363e559de182914f8cb71c2c21ce39f93e5d89993c9f2ed3f839a6f1077be5338b8444993ecce0e8f96219ae94cd2b45cad85a06d7))
(b 176
(k 0x34efadb4cceb2c4455e2409a6748ea19a99659bb4b0b1304ef94a4a8a9c7550b1266529089965a2319)
(k 0x5fc055341d4b45458cff8ba2281a0eef3c447de24c90ea5a6e5fbdc819ee5d996589a66b832d32cd1f5032fd178089121c992c4eb252c7129468ea4c9f60f330f188a3e133012ed1f669b313)))))))
(b 132
(b 179
(b 154
(k 0x5f9530f2e4b128cab21d2324299a02959de6da6aa5)
(b 178
(k 0x5fc5c8322ea532cb924a5298262874ccd7244a445aa9e3e9025c96252a4651b34319625a9025194a55972f1)
(k 0x35e263a4914d51540cb905997a947f3c666a3052a3d7e8189fc5d9aef2662672f4fd9a379e2db)))
(b 161
(k 0xd783ccce32fc9736d0b3e41d6ba3e84ad757e52a5a559165c850afc9323491254b90735fa5ab122c54e663ea8cdf0f)
(b 191
(b 95
(k 0x19c7f1be0285ccc55e5e8bb6cf708317d4a3f99a9f8deef14f749b26691212ac7244b1224c1182cdae8bf2459f0f0c72a4e980a06e3)
(k 0x8b0e355a5a5186baaccd458de588e37c8a925cef38d7e8d0a9245167c97e4396266ae4045dbd1e71bbe2e6da7e3f9ee80a1ea5))
(k 0x1b64bc2d0138c42d2f38dde74a7e6ba5a6da94564f996842d066ba8cdb3353271852c0c4cd46d721cf74d4cd45871a0c6f1dcb121c8f19d355fae48b92e6b81d62e972ad1637887a5ce335d32cb))))
(b 117
(b 161
(k 0x52c4ad3b3e6964cdd655837a54ad204a124c41d1ea520eab96b250b1119992b25cc92c50742c733792d4ad214e4ab4a6bb0f21e0734f9d46324e3e4590f7588fb2e167c90b43d56db)
(b 101
(b 195
(k 0xd743ddf174451f41d2b335133dcd942c88b8c7b9263a8fa859d733)
(b 63
(k 0x41cf9434cb5654d22f153fc41db6399f27590e6ba7e64917454d74bcd42a6f92653f24dde08b4fc2d1724db664ca477a1e8f93e8599a24dc6454e33266711)
(k 0x810db0e4da7a8e60978fc5c7f40cd5030ef8b9263f9932927e999c71101fe229fa789f23c4f24cc922c4fb6c7f8b88b2d4c52ec9f1fe66669b242dc747)))
(b 149
(k 0x35c569228593e8b83e62e972c448dd29f6b89f22c736687c9ccb52ad8f0f00e69f8bbe427deb114cd136b91613ef941d3344d8e42c970997ca1699a7cad44d9aef)
(b 125
(k 0x4440e69f7792658a3e64b5cdb364e322c7d088a4d5207387c453e3796a6d8fa0a94bbbd134cc93364db4cb34eb)
(b 95
(k 0x7399a46499630f048c5d8e748ca3ea7e27d9a55b6c6682c9cc1cc8a6b10c651fd3eef3241b73385cd4e32464cc670e64fc5d2b4fdae3e84ce17234b4f54893308b9cd3f91a5aef44c93669c711)
(k 0x4fc266874f95ad738c4595a5a92e9aa4413e8742dde9995a7196acd))))))
(b 147
(b 161
(k 0x738fa2a15d2d3ac739f94a5f9f255a8c27ea1839ee5c95665b241971f4c61689b6c1d66642c591d62a5c94a12eeb27c9322d3b659570f)
(b 101
(k 0x2635912185a668aa62cb056a8e8e36d234550732c732ca6335030c2dc63f8e64b898c2e1e0d70b6da7f29)
(k 0x11f0b1cd314fc4cd4d36cf54b66a74a7e21f0b8a92a9941cab035afd1e80a1e9fa6255a0eb909780845a7c97859d6cb)))
(b 161
k0
(b 157
(b 176
(k 0x24413ecd4198a4b84fb35b73b28cb108bca5def914b56a6a58848dc72936cd6bf0cb5ee1e1468732e6671a5636ce34642fc812955b0f2c4d643ca3314ff11)
(b 179
(k 0x11529646f94cd0141c0bba7c3e4615b4f4c5474ed074bdde71887ac4ad294b931667031de87aba9293e09351c1c7f99b5c8b90f40ca54bd0138e665c9534fd3b4cddecd)
(k 0x12664b5d034a53b434bf3e4cd4ac2e51640ccd6e8fa7c932679970f38c2b4bf94a6a529966692932ca5264bf99c041bb0329535458b9294991f65a14a5cbbd0f1d4997c85c9d493254cf2657f17)))
(k 0x1655a47e66879dea538c879c68a891c450f779b6bf06db2d238ba02759c68a9bacd)))))))),
(b 191
(b 117
(b 112
(k 0x811c4a725c3888fa04732c90a35a1a328fa990a7809a29d1dc91)
(b 94
(b 107
(k 0x4d3386a7923c0ce2fb44591cc0231a043b9a26d081154be3ba141035b2a8da80a828687a71)
(k 0x85d4d3f0aa388da3e93a05717c8a491bc37a744ae1e6da02551b4ef40a9c4f5ea488fa05f879049b1f5022630f19cff3bd0d38aa485))
(b 130
(k 0x8564a046d2569d3d471244319021e44f19c7720526378fa488e64e485204732451eaf0e24c8fa409221025f1bc674d93aa9)
(k 0x93102378f653d4e3992291b6c8705f49a9e10f3153bbc6d94e9d23c0be85408da388389cc811e49b579b2439224c93a204912649d23d4ec9))))
(b 85
(k 0x19e325411c55a488fa5d9629319e56a740ce6b569f25183eb451e3b9064892e58abcb7)
(b 97
(k 0x17aad1196c94e6533c70895a3d9e268ca4198aa4ba4bb03cabd9e23cd92f487569b67094e1b2e3344b736d2b29cfa489770512195a4e5e8ca3e9de2edb6f9)
(b 105
(k 0x20ad90e3829d29320d0f20aa908f7c952d129c378d64194e40844d2b829d26d49932c90a743871b846d44d26414792bd1e184f9104708827ca32e911502a3)
(k 0x1b60aa3264652f440adc41526579a24894e548ca2656e7d)))))
(b 201
(b 117
(b 91
(k 0x24cca3b8d629acc32aa49d0a4bb2bc8f02c52ee3b99528788799c574d91e5d86725c7723d5e1c69736cd1176359630f98934b723e4b96ea7a1e6da9c2dc975389758898c3ce31bd5271)
(b 94
(b 61
(k 0x388b2b32dca7274cf26c79214179669590f1ed4e5b8164beb36d83da9c7726cb148e028104acbe81338f217d0a0ee450ee9ca02a8a469fa428149ce2af)
(b 81
(k 0xda40d450f274165663693b391e402db28883999ce221aa47ea2687a46f5)
(k 0xaf1b4852649d035164be549365391e4289a4e8da810338f48510d5e5888499cff1cd115443d549c4126710f55e3a96e589320e281134b129c7b2649b1644309b2289a795489b29d3a41)))
(b 97
(k 0x59145310e33846d889b6410a909c6d165a2809c61edb6d90db538ce5b9c668a04f5)
(b 103
(k 0x99a4c6f1cd3f21d2709fc4c7685932226338b5234989997c671f46f4db444cc7a4d8f2408e637879444713fd433f526e30628bf9f474af499323e86f17c6738c574d94f0f)
(b 112
(k 0x2265f408b4a7081164be59887204aa17d0a3ea646d)
(k 0x188fa3c8aa3babc219021a90a9b1ec872642881c4e6408f21b50aaf23d2617c794d8f623d4e43932c92c415e6d95536429020774cb24db0597a8f2d138c1dc5a2c8fa48c594cc551f4be81498e2b3))))))
(b 77
(b 91
(k 0x314a703fd2ea35393a4d9d25b96658b84bb)
(b 81
(k 0x26c97040d16a27aa74408e259aa42b5264e95e4c91e54af4b7)
(b 51
(k 0x162973246d36c73059578f27091ea32dc23d5abd102b29b2709f29d)
(k 0x1664e952ad314a7384cf3d425cb24793a42952af1364e9f25191e4cb6410d52428626496e7109d23c792a55a4c9064b99ebd1c26c8e2628715890a5e8af67966093344766b44cb11655a55))))
(b 85
(k 0x7125d6206b648b459569225197667a4c0a55a9d11e3e98a0be8f1ac551f55a419624babcb7)
(b 109
(k 0x688b271a4c8728c195c6b12bc771ac15b498d62d408f2ad2dc71)
(k 0x3645e93a578f24cab4ed384b70499b2a2a8d5a4c952489925e96e65023d5ea32dcbd679767683c93a811b4a92f55aa4962e90e3498579e47d5694e5b93138453a05212f53af9)))))
(b 186
(b 91
(k 0xb323c9b2c49fa6664962e104660a4f4e96eb28da1270f4cce13d52d484ea42a84388ee988d64d91e37849a5d8a0772ab44b71ac8f1be5611e3bb24b2add0f13d4ec1)
(b 81
(b 112
(k 0x13aff33c971333b93aa149c27a9ce3)
(k 0x2469312613a49af4c1264a12c4852a49e274e64db8c09e39b04ad49932508a5cad3a54936d129c0aeb1878f26c97a039a861f2349850af53a256939ff4b2754e97))
(b 61
(b 221
(b 99
(k 0x10a73274bd0ae398ee4090aa3077608be3994e4e92328c2b1cd2697077409323193a3690a298d639906b7)
(k 0x26c9d29cc53b4992cc853841c5926c93a53838b84a73654657ab4b10595990a4c9365393a14e992756e15e711b485071589da5396e812752ec1))
(b 211
(k 0x2849b2bc2dd9e5ea3270c14992049d21428d055693a5390b552cc14285649664c94e4e814d02a12649d5b853d5d23274771c52ec1)
(k 0x2745693a598e642b2453a56a5a7e968ee7096289a5c07760ccd26398d63d90e419324e84292ec12750550b442649d608498eec12150550906b72563a8a12b49d9a90a599f2a3)))
(b 211
(b 51
(k 0x23c9d56943052dc38d425b92e7f9a24ad3a750815492e07a9715e50a566d26d924ad3ac1)
(k 0xf59275509521853b0504ea861a3898a588ca76a1470acc3fd6e6885f3444f29cb399a463453a25c5f48c91b646f0da4ea9d0d12e8bcad92c1))
(k 0x2567b2f4874e95e398e305095a05523696e102af2649b2b5924eb047f96e133508c48f51850dbd7a26cbd4e8af26cad06d95a84bd2759275)))))
(b 176
(b 91
(k 0x9b99b848f0a73aa26438a242a84b108aaaa1290aae889fe067a790d2b23c772dca79aa5a0ce9b21ca70a74b9bc7723ecac1)
(b 81
(k 0x612a49b1cc852cc36d0e7191e9d0c1218438ee434d8e6d104ec15b295895aa5572c49d60a5c21e6f4b9b68091ea70755090e3b94eb7)
(b 61
(b 221
(k 0x5545795a4194e588216aa9760c3ce1121a799ee3364b70855795a5193a2aa8127542d1)
(b 211
(k 0x1554d42dd822794e5195a5993b2f0a15bc047e93651a32e307725d8256a32d1)
(k 0x20ca71e485264bd2cc2dd06284bd43a743b69e679426c8aaa84c270a5a25ec13ba5c2155a679368b8ee5b86f43d4ea3)))
(b 211
(b 51
(k 0x4ea8ca1264d1204a925cb71024b8da479fe23d3a3bb0429dfe5e96e21a70cd54611f354ea5a75)
(k 0x2ca7465264712842855e76a1489962478b2709b267853aa542752cc719664e92f404e34b9314342052e3690b2b1c4d9275a2c1))
(k 0x12b87a0471548ee53b04a323cbd182519326897a56942750ea478d64190253a74b7)))))
(b 81
(b 112
(k 0x808eea129d2719d4f4fc508be1d906d1)
(k 0x932741be9e5d91eef19c1663b4984353936db04ec655a54966629620ad27acc9d23c9b284b13048524526e310d60a268ca2e42a6a5995e0b3a0c5ca121ab19430f44d26d1))
(b 91
(k 0x3fd13519d5c2a72ec4d4ca26c8f1dca73a8daa1214b32c419c4d31536a790e5891e2ecb1388ee5b847b254ec1)
(b 61
(b 221
(k 0x2268533d552dd3729cd92c40a750b261e5b93a166932149926c9d68b04445c64e8812b47120cc56894ee1)
(k 0x4ec4dc3354648533ce92ccb116e809664e8de4d9c629f2b68b047088c9c3355698a4299e9b85bb849d21555509665884459235274344f24ea6cb12dc4b29c3f6228ba027744d8379))
(b 51
(k 0x4eb855ae92f4a92dca1101519a25b84eb85d214e7491ea3274bdb29d44aca73682fa656e4d886a4c5f29c9b1ec126e3408e2378f65094e4dd95520f6db4e8f2c1)
(k 0xa49da329c2e928420cad1c61a589da32a140e349c655ab308126566539424d8da1025f0ec499c4655491e0bec5284772dd0123c549c50a0da2ccad3ac1)))))))))⟩⟩⟩,
⟨⟨⟨(b 176
(b 96
(b 130
(b 102
(b 167
(k 0x488f57f09da78319e49d3e922599522a47d2446507c9d0799c85483e9e8160b6c43df2a30a5e3e4e8f9469989ec9d2b485294ceaf13)
(k 0x12127418d3a09d7fa9e93aae87b652b6dbe53344cfd32c1fd82548ea3e8ca2a92283946ed))
(b 167
(b 82
(k 0x2467532c1664e7d2666d93a3eaa4a30fab32aea99660f297919529682a966732a66624ea915e40cf4f94b5b6c1)
(b 72
(k 0x2286cb30ad3c9225993b1313e6c8ea508851e465204a2a6e9aa7a93a755adb)
(b 182
(k 0x8f9998c5310d530245525f14c6760942db28c282c136d5e73)
(b 192
(k 0x2671303aa5c09569123e966338971bc092a4531526760b6c5793a43887548ce598671d4652247d079579dc54a1c17d523ba058243087568de2bd1ea3)
(k 0x1f4a921cb344c1e4be399124f90e17c87408fac1)))))
(b 157
(k 0x41c56d3a65a6691a4ad9464ed090d6e0e10d53919b231a668bab4107579cea632db61b221cac811fe46c1)
(b 147
(k 0x9d4c4c13f44ce0ea98d63fbac408e6a88ca65a96aba1e9ea42ed48c54d3a8da1e9c95a4f4ad5194a49c7f55d2b43ca329646f9)
(k 0xeb45c909fe445f265a0a9aa2e2668f244cb76abc1fedb90839c25f283881244195176da1aa92b5dac1)))))
(b 82
(b 100
(k 0x1f6b929cb3274366463e53b254dd1307d95572a1294294a68f133286021f6b37194ae1)
(b 148
(k 0xd91cc75aa491194b33851748413365539f22456650beccb0a7badb20495cb65f28c9c2509669d)
(b 196
(k 0xfb96821b04a53a48f274cb88aa4e10145f67360a1a8c9eeb33aca7)
(k 0x4e9cc0e6b34b582ab9c24e84ad6696b047391b8d6f20c25aa97d9f2418305f7112cc3652ef991c3c21f237c94f385ee53c6d13))))
(b 100
(k 0x6770a2e4e90ee30611553a049bc0a56cc45c68ba3c0e12ac94dea7)
(b 94
(b 102
(k 0x1fc6c4ea0241860a74fb384c618cbe358860f8dedb)
(b 52
(k 0x88d9d1b13148df2166c12847d2c5f6659d70f0c17d8fa88a9e4093a9da46e3)
(k 0x10f0fb32e1e71a3e18265c3d1f3847da22e30db6d010ac8f1f271a3e1f4b36dc5c256e37ba02878be378c60b371bec25a746707ccb1cdb66b)))
(b 148
(k 0x38519091608fafb444871bc731d26c9d68fa2210d0127c6f07d4ea92b6808fa5390e3b92b2cdc60f8f91ccde8ba3e9d)
(k 0xb37d93b53167171bc3ecc68b8e624270b04892bc1acce0ea913a4891f4af21bed660b34390c7323c6f4eb8ca7))))))
(b 101
(b 102
(b 112
(k 0x1da5513cff074ac52746d2d414aa869fe1573b8d6b13dc7f20ccf90b2c8ca223083e8f8ed405fee11067093e899ee68a7420cfeef)
(k 0x13e279662990648b6c53db6779067f23c182cb275eed11016d8b690a1e9893a479de1de8f36d0f41a5cb1))
(b 112
(b 108
(k 0x32e5e4f099b849e83c042ce42e323e71a1c83844906cb41e027ca62670ed889667c8fa0a65519e0e9f)
(b 117
(k 0x8392e38cd13b9de0ef888ccfef709d3b8fa3fb6c708fe7794c1dcc27c8fa6c843c85a24c8384e3113e4fe73)
(k 0x1dc6b17c4acee2fb84ef38c9f067889b27f9527d48476a627c9d60fe557088c9cd214450d20ddea1)))
(b 82
(k 0xf93641d9b24e9f21c25b274ef23c358e27c8909c4af3e45136476734bb048920ca3)
(b 72
(k 0xceb117a3992259a7c8323c222ad7091174a42989964e8e66284ebe48f32ce336db213eef504f738d2b405130f9709da6cb6d8297)
(k 0xd10228fa368e2c128459399064ea5c532c443ce64793a68a8c4e8c51c67720cd126667a3d46299832b0d924582509124198a0ef7bb049d0d93b4f96093a734b87ca3c9d384e93bd4717)))))
(b 102
(b 167
(k 0xa29d4cb0cbaa91236d2d43d453e91e58947190ff3a8caed113aba6624eb14ccdba79fe77a1e96814d3eb74cc4ccaad14b50f36c6fb2b04a7849e3e99955453fd015b8755183ed5d3344cff6da5ee1)
(b 153
(k 0x77c9c47e227f91980adc2ddfe99a0296cac505314a5de84c5c5894676a322749f23d2f1fc97146ef94996e9)
(b 160
(k 0x17992c143ace93053592c447d3fc879428b8d6478fb1944c11475928ca60aae11160aa5d2ed)
(k 0xb760cacfd12b40c25051129899e8388f285d6809fb214643060e4791284a52e910f95a6a47868c84db3fca3839d2ed))))
(b 117
(b 112
(k 0x1ac870e9889627d83bcda71299da9f4ac631de389fccf0e1599023999629855ddae1484fb4c9a25f0e188a42759a27499614cd17d93a77)
(k 0x7f05f178b62a47f2998a25814cbf53314864c4712bce935a7d2b0af3f8b63b85e6283ecaf2f98a2f1dcb3398153671197c7db152b218e12bc631b4b935a5c4f486878405f67098a431c52e8391eb1))
(b 108
(k 0x25c1c2e3339dae928caf242769114652d2cdf67487fc4413f572abed331d6e970adc8f)
(k 0xd6b3494af3b43a52ee10993581c29723dd3111f55e8b9521fe888fa7725c9f3ad6ecf1555c8fa8b8ed444eb415172743ae0b214243e8ca6887d3aa0afb5b996a1))))))
(b 112
(b 153
(b 169
(k 0x679dd17094964c2a8a62489494d51738a9d0d0975c9d64c90ec1)
(k 0x27f114250125680a5a83a929aa3a86a1275a32544958ed6090680c4535464ab330cf3b8833dcf94c491539c69d0449ec832f90e588418fc5f3d45316c76a1d4ec9))
(b 97
(k 0x7c9ad132247d0f628c353b9113d4fa3988ecf0771edb66490e498e6c1)
(b 125
(k 0x242eb242ed3fc3de427aa32b10773094e418facf101889b2719117f87d21c773fdeac1)
(k 0x3e4c12c4c9090964ee121a49647d0d6c95387c9da4f588f515cf72c46b09390992490997a9da7f9cd825e896a12553d43b4f7399d721073499067ca0a7b9d6bd10653b254307))))
(b 102
(b 124
(b 153
(k 0x7a9d47921c25e027f90e7c8eb2b02993dd67ab7c7a8ea389421eeed4b93b0d)
(k 0xf5434f93b427eed369827c9a2988c17aa36849247aa1a909428c9fe25d2176b2c1adf23ea743b4f53693a2d8ed0d5224fcf54c44fcdaed464df3e4c28f))
(k 0x1113d5194ac418b62e8f69d22e7c9b66f841e2e7932c8f20dea0533c922e12744793b217bb440837ac4d960938dbfc83709f27691e274d11214e99670c6c831e5ee3e41357fbd5115062ee1485b697))
(b 152
(k 0x10928cc941c46d2e23cd188bdc4851e13b1b4852e5997a9683997c46e4288a3d92143094851168be50f0c92797a8783ac8ce123da24e8c155c6923ca13243eaf52ef5)
(b 147
(b 94
(k 0x43d828097b23061518ff7b8d641a468f12160a0a71a1e76b2c1ad264d90689880b04837b83bb047d33db69d)
(k 0x1adee9f08f4d93a5e9cc4e936db11e7ca46838609e5ead103fd3a7c9658a56a264cc1057b8c55a613d4d13e51ea3))
(b 117
(b 94
(k 0x7cc451308db86227a93af748d093b43d8613e4d63892625b24659ea4eb6c7b83266af53fd09484be4d911435217c98a73)
(k 0x1b66b23c93314792443de220f29b1cdead12c41ac5f26ce6369224e836cad07425010c2ed3d48b93a8dbe51ec9))
(k 0x11e5eab49708397d5a39936c90f545cfa4499e9d2c422e736291e5690626d925883ca0e4e98a4d9dc732c41d4c25883a9855a389a28f51847a8c830326126170ab4f5484731267091e41a852eaf))))))),
(b 129
(b 196
(b 109
(k 0x1f56e3fa7c890e3398fe9b29c1648952475264e1339361024f11240c049f35cee53850c3c12e2f7344d5729cfea313e538fa3b8be5b88ba1ed3338fe8b)
(b 117
(k 0x19c47e1e733bc0e133a3dc6bf3ac7f29ca090f27c6f699d6aba563f94e8b)
(b 157
(k 0x1c2a322c7d1318ba1e8aa0f654dc5b9175714e4d91eeb)
(b 61
k0
(b 181
(k 0x791494594e508ba3f9d66d1f43c91e3eaa49b88b2649b29c771e449e6e8fb084c9648fa48fa13647d5ca722c278d24c94e368fb651464794e5bd17493af2245)
(k 0x526577d07f4c916479d79111e3e8c21466f1fcb23c9174103be046748546458fee1))))))
(b 160
(k 0x3f5133048f141b2c5ca0a1f0b12756a264c62e86a427eb5cb738c4191e3e91609be066a9e9157e44dd6509434ddf24dd2744d2345e9315)
(b 178
(b 88
(k 0x23f41a5b4ca497e8ba832b56d0b23e85d0c7491f1ac7d4f8ea8b95b23)
(b 100
(k 0xb2991d4a71fc5251f264f92ca249b0b344902a127a7ca929888a549ea7d)
(k 0x9b08689ab691821c4d234d9fd0b47cd32fc85a464d82067b8356cd747e2642cab26c6b698675f9132fc993e506970b348d3e71a868597e7c85f9f3437e9d673)))
(b 154
(k 0x292455ee3e7ea52859e4086998a97e2a8ce8596e47d4757)
(k 0x3deaf0945d1f0bf2a83b1ac733ac4b3c90b20c733388fb7cad424216f947d3e5f95af707bdcd4322a93173ad172707d4f8be568fe2cd128590650a3e112b33e4a127c7f909173dc9f42d16b7)))))
(b 99
(b 165
(k 0x8b43d23324ef0a495cda40aa3151511662a98a720da832148ba0887b5d274e60a7094479282189022e887b5d1f5460a709f52111f84a4ea896eeb)
(b 153
(k 0x1218fc1417d6e51acd45304cb42cdb38c116bf6094e75847d068b38d961c66f146539fcb716e5f27d6733)
(b 177
(b 125
(k 0x64a0d0b38d15106538fe4d841d5d65525eb33)
(b 173
(k 0x68c2d13525573ad3f1418796e71a7f1f)
(k 0x1eaa0a9236a8ac12a2a4a7e98a8a40842c251538e8248dea0da83164a741cf52047d161a0902b399d941b58214566758faa2c74314a720e66134b32148120e260db913d4b33e9d735)))
(b 195
(k 0x1350b29aa3ac12e54513e26902a29729aa7e8e8f53e8a2b3079a2b2c8f8baa12908f31f2fcd142c6a599274250b484f51658493e71c7c9a1e557515514e4ef2dce33f4fb05)
(k 0x107045bad02ad4745138c456129aa3a289d6591355050a097569b49f1cc7f5148b4741bcf24493e538eb458fe596084adae42c5443dae42c7d51829727ad24cb)))))
(b 117
(b 109
(b 196
(k 0x244771fc17d523ba2c1cda63fa7c45a9c17c1f3c8ae379163e85910c9f0f4894048b97ce627a3d55c5f405171c65f8df2b33827a59155321a98a338ec57174fe9b)
(b 201
(b 98
(k 0x2265322c7307d398be89c3c458e6ef13639a1edb)
(k 0xb2510d4458fe4b8bf4f12ca71dd6b054c3e6270a8226c97484a722c4db6cef2ca931703ac3d2e3c8fe40916449ee3981d4769b2ac8b2248164c241cc9b68a1e5f80527f68a6ca7649defd))
(k 0x12eef2fcc929c38d09b0887caca73e50798a430b091c3ce63b89b1cd2e53838cf248a6d9213ea950517325171f)))
(b 79
(b 219
(b 154
(k 0x4ae3f1542cd1314f9)
(k 0x346563f94e9b2248f077228da22b7da786a115a49d6828ea4429a45855152c8a7134da5251522cf9a09c21365925c8b3444d385419aab422b4f938a09dd9253e1e2674d077b4a833d44da2919f309))
(b 195
(k 0x26c8b3792f1f033ccd364b91e8eafc4e5364792ea089ea8240a6c971369a74a6a8eb444b9163f4599c8ee489c2a70bac5efaf9)
(b 207
(k 0x26b334550938c3f67220e9b23ca73f4ad99a527181a9d4e30ea459651d0a62b9124e8a899c551f44d0fa68a27ca6b41)
(k 0x99d354529a2ca429c852136292fc8f29c8b1f4991154124e999327597e87bf7233d09cbf72244a82f9))))
(b 199
(b 88
(k 0x164a92b4751f41a662208da4c94e266a71ccd34acc52c8f4f914f87a0e858ea7a8f58b87d204f54f66629)
(b 124
(k 0x591de5699204890819ea1256a822f912971a4851b4f9)
(b 94
(k 0xa7048ccf3d1d8bea0a1253b451f3e4e312b29ca93a8da40912399f30f)
(k 0x1126d154812648f0db26e0e5a87a629f25f956479cc3f536628878f54e7f0db95a7a4cc7323c0b33d1e8a2149ea36a6c81689f20a48f204852657e67))))
(b 209
(k 0x45a7c459d4971145923e3f9a26d1163fa64384d1b2932890b2458485a245cf502a4894a2c731fd2125ce3708a477)
(b 59
(b 219
(k 0x1411b4e31fc992aca9214891324490a3fa7c0bf154b96a5f8649bc733453641d153b8fe91)
(k 0xc94c8ea7aa6cbf1b4a92ac850b23a90a44a5c4c4e66da8a1ce663f9de9f0a0964899e9c226d073166291))
k0)))))
(b 105
(b 219
(b 79
(k 0x1b459524524a72648f22cea9a85a40c54855145061e559026da2af91d27cb840a9c203266f151aa464d05529a490b05)
(b 59
(k 0x1b41d52ea49161a90a26a8241c540d68322cdaf95147c90ae12241b491a4906309f215d0a448244b3493851705)
(k 0x41432851d46d045cd4ea4096423d155350abeacaa29d27c83e48a4288630ce50207ea1693392260a215c229)))
(b 199
(b 207
(k 0x2579199a2735075c88b31551426c8529c8b8ac14f9)
(k 0x16d025733b49146dc88257330ae44b33522585302a8c1545020546289d4793a7224490a36ad2a2acb3d04de168fd07520150ca048514469154ae914791b72283912f9))
(k 0x26a593854541482a6aa0be56d0abe462aa29f29ad241664240a2a36a821338fcd521515c2b28e11e40db4f3cc5509a4d350d)))
(b 153
(b 102
(k 0x23ef728d1310b3ca42db3f50904d849067e912c90519b4792169ab089b1fcdb22d6733)
(k 0x14f3c9666d84fc7cd723d165bc9c3cb8c20d324587727c9b38d664797f33166938fe4f936123451f47971b14c9))
(b 165
(b 81
(k 0x82bbd5729ce94550f20aae90f8ba2a7e847c1682719e4879c64096e7e887d968339)
(k 0x149314474dc8f0a36294e648c528852448539025ca0a895991e224a4a3c7710f4f9c67e9929b115a4ab66d9d647a9cf259))
(b 87
(k 0x99bd66b39214cb5844ccea3e98a33a12829c65b902b3)
(k 0x1051325b946266993390f47d16117054ccf5504a962887c5cfd27cd11176da668b53ce428cce5b8ef4ccdb49d3e7183aa2ce33f58a136d122cef28d4eb3))))))))⟩,
⟨(b 117
(b 171
(b 191
(b 112
(k 0xf464a3699a7f4f484ef3fc1724f1f4e3390be99aea9c9fe61)
(k 0x31c46d4a63c5cd122e9fc25330db43d8e689fe77a669f08b55829f4955c6cef2e52ecd20e9e8c224b3d29eca329074f5259191f1cd073dce1194efa79fe91))
(b 185
(k 0x29eb317359cf51f1fe3c92299a9c53e76a0a7a29f2134e4e29f3b47e662dc91334d32d67f6923691ad246da61e67e2c2d39999309)
(b 149
(k 0x9ccbd4f44cfd47d0743c53e368999299a1292c5caea126484bbe672a8a7e6890f46d3f92a661498d9fc5761e97122c93467b23)
(k 0x5f5bce49116190a5a91aca5964a07a972dccd9cb2c406928fa1e9ca1269899c7d0f0d75b9971b6fa7a7c8aaa9d5d26d4f43565494f98b845da2a53244d3e64741))))
(b 126
(b 165
(k 0x56d2e6eaa71b43c07d4ec469e8fa1e6fb4cd72fc2cb2949e9296a6a86a729e9fa87bbc94a36938fe3ca0287926528a53bd0f4bc8cdb)
(b 201
(b 112
(k 0x889f6712267797c9d099cfe367783fcfd39899fe7e844e43653ed4f8087c3fa662f9f70d)
(b 94
(k 0x4fe2289bbcfd4bc575de49a4669c3d1f4042183b399be4845f499162aeab1dc8b0eda71b)
(k 0x2facc137231d834d36b38da4e898e2498be7f0e610b114746ba1e9f9ccfb5988e9cd293ed8eef236919f680a1e0beab699268b)))
(b 75
(b 219
(k 0x22292c6c9736d233bd0f16e4ba46529b663c7c25d665594a6387dd956f13)
(k 0x16f3999d953522f2956d011395b9b71f26684a8290a523f51f44e735522e7ea6a45a5e9198e90a528085baee274903fadc97888978fa1e12eef43d3324c4ce22b7929b74f))
(k 0x237013bd0f1336ba1e52aa30d05dccd6e4b9de87c4c8d92e8798e8f93347d015b9b62531b3bc5ba1e8dc94db11b4b96e6da6687c34bf4f))))
(b 121
(b 149
(k 0x22d572d4a72dc24b07b4a72849120ef9a97df27d8ef44cd32dd1b48e7a388f426e1e84a26459925394c4fe7a899f67e9fc27ce63f8e28784f61f1b2dcbeab)
(b 109
(b 167
(k 0x10d44e665f03d406670709bb08de4289b4496e16e9997c7726c7f2c9173d)
(k 0x46d2333cf4f93bd173ad3f16a4f9164d9570712e80a0e77956711ae55923435615552544cab35cbe7781fcab22da53938c74e1))
(b 189
(k 0x2dc2896e38d941529c33a1e64a66202b73ad160fb911648923cef29cab1e82faacef23c972fca738cd42273d55a46699df1d)
(k 0x13d5ba828e8e20ef5bcf4f99483ee1ab743d072aec2510e25aa129e93d4cc8b4f9fa7c90f1fcd14ccdb3254e0f994a3e6b8e3210e22fa2c83b24538e23fa022021f22c7f2fccd6f39))))
(b 146
(b 112
(b 177
(k 0x7dbbcfd0be69c6ca08fa52a7a8e9f733)
(b 199
(k 0x3f507444f91f28fa3669a0f5111f70933839f3291fa83a3680933404ef2fcf42763e7ea0e7d)
(k 0x3f51b47d0141c17e028fa2e7e94e83ccc4cd4e4b94a438e67c8be0be77c45073f501203330fd3c292e129622969ba8387cd955594a3a61)))
(b 91
(k 0x5dc94495665f3f48ba9e7ea4a71093689dea712368a0307)
(b 124
(k 0x295f29999c7d94a75)
(k 0x1f2ef27cb134d330be398fe1fb1d4ccd35045f4967a7caa2b3048d3e9b5994e5887307ab12fc7f7eb4446d560438d9633d47cef4f82c8f4ab29c7f3be2e808a7484a5242f910f90ac68dcf5fa97))))
(b 116
(b 201
(k 0x13345c3c7db24ef274d107564829df63d4b92168bf4779923b92e6894e9103d8f9a27e834c1f9cccd3f809deb7)
(k 0xd32cc7ca52125b9a6244b7999172dd3f34d4348c8b96e99c3501526e6713f4384ef4b93a13b1f17c813bd6e47a9c4a602879def9))
(k 0x525fedb0594bc24794cc16ce2498d6298ee0b6d125d4e911012754e839333fcbeb7))))))
(b 121
(b 102
(b 153
(k 0x94c949f3f48b9ee7d9fa89ac23de4b2109e5c83d4e56e3fccc45e7e979beef)
(b 81
(k 0x699573532c8c9192acf93be6a1d2911fd968d3ec3262e9ea06dd156698923b9468699628d3343cc9af82de1acb23ce325)
(k 0xb734cd71214a4ef818bf4351e6b89291a8cadd96711037787c965a66b9727d91e89)))
(b 132
(b 112
(k 0x1334047f3e48099a7c9c4ef2268196670a3e74a029a90a292674848093e3f8be8b929de45d017ca2483a268084fc1c5f4048d9fd1f9993317dde7d)
(b 116
k0
(b 104
(k 0x4f4fb1b3e50f40c80a8e6b9033e59a71)
(k 0x459c48336c134e2374f91bb2553c6123512672448f936a301fd6b26a6c977088ec0c6b23a7ca6a9e946cd384e21cc8b080c6d166711d80a1ea322684a1e92a2e9744acc7d))))
(k 0x1e88c8b2a317c9b59906890709c4b58d9de4f906df2ac11f41b866677a06358be167191019294a59b8492a1a41b5c86bbd127c84e5969aa4b3319cab35cf90cb819f3213bce2b7)))
(b 113
(b 171
(k 0x166538ca44adc328e23591e5d94e3f93616e77b349a2cd1d3752526d12df0894584d99d46779b62368932cf9194ef5bb4c28da65b94e92a2e1a6b32dd12e9)
(b 153
(k 0x3fcbf5390eb72c4912ec9b08da8d174cc7f6994e4b9a20a799b4cb12956e7eb5c1168925c61599f66d87120cfb3e4d346d3a1fd1b4f4f93bcfd033a2e67011123890632c7d6ecd)
(k 0x236b720e4a479627e887b4cdf2ddf2d716e528389f73d275663088b2749721480a7e6b9deb7928b746c4596ed336df2cd244bf)))
(b 171
(b 112
(k 0x14143a02b12446517ca38b241a0e90a360d3212447522c5f389333eaec2694a329ae2f846b8459488d221aef3ea9c47d0677a362374d595294051d47c46eca8ea3f213bce2cd)
(k 0x29c19adf34d2e539a2b122c0ff2125c7538936589260ca7574887a5c748fe87a6cef2c5a6b3))
(b 153
(k 0x269628c9267d94a55b34a72ec0a741ccd213f50d1c47d2c40ff0199b4dae29f1b088c8686868fb1729e8dc044e49e8ca9f1f3f59ab7)
(k 0x2dcb147d0f3449132533046da65dadc4bac4c96b9192dd9b0d)))))),
(b 126
(b 95
(b 162
(k 0x22289cfd4b45d3b43c65c2cf711189a76107514e6167abbc42e867ba2626b13444f714fa4c2d0715)
(b 66
(k 0x222f777c5c22335779b68ac2c4566689a6236d314561655cbc106d588c0485a66869df0f)
(b 82
(k 0x531ac8b88bbddde9fa629a9f4e12244ce2e7ba1e8987cc5d11484b226a7d31cb9989c4384ef85a5e89a628aade9fa1e83)
(b 58
(k 0x445067accc1cc3b999b626a4321290a327ab853d2047acc4e28a8999eab7a72cb1ef151bf3f10b90cc5071f3e4ef0e2b0a328a90d419f30f)
(k 0x36ccb10d2e205153850d418a6358e6484734c61e558fd3f3bc1f8768c9f241890c2ccf01)))))
(b 99
(b 165
(k 0x36d313bc733dcab)
(k 0x3bca62b8e67f25c3f3acab21677a2e7ba1e5597d1f08b534f11f50217311779c408d98bac7d408a31cc5f0fc49204f31ee2a2230b4fd0f7795683047c9e5c8927d8a82e4ff113cd151d5de3d55719))
(b 103
(b 179
(k 0x20c8132cf71f55d1cc1d27d4094aa32ac4ce1a84b542055a588e63f8813e8f73c4b92959e1024d1f4614850715)
(k 0xcb152ac9888aa357a5190e8f95622a8347c73354a343502389ca7d32c7993f36c5f52e2e559de808ef4ed3352d4347e168b0cb118a64594649a2627ef31cc78a5272c5427a1e3fa66cb41956eb))
(b 104
k0
(b 115
(b 101
(k 0x21e8f9641d671519ee1d671115079f45f0fc8b41a048891613f4cc9e88a0cdb75841ccd0f3a4db3dcfacb09dcd4fa45d353dd0b88a1eef)
(k 0x1263a9f4852e48722424c8d99a267b88b7789321c5f1dd02ad2d404f399f62a8893f3e471444ad13f88a0287a1a749f502a3))
(k 0x10f))))))
(b 121
(b 99
(b 181
(k 0x55a2c9f394a72425e8924fa3e8d12f6fa2e78a0a8987f759ee7b0249ee96759ee84a1a17a978f9e67cae439897e54f72fa1605f4fca54e8f9925c9e699)
(b 160
(k 0x43d2f45d33434216f353a8cf912f83a76829f2f5)
(b 104
(k 0x10b44c5f4b4f53ad0141c264be429464f8e70f)
(k 0x10545d0b3e4173393d49e8781ed326e972491ccf5484be132db4ccf552d3f070619ed4e8fa166e9d67a826709a0a9d0b3acf3528729eb1f23e86a0e809cb3342d32e1))))
(b 95
(b 102
(k 0x60bbdbe87405133844051365a2e728be405293951337ceb70cccf31ca9fa628a86fc3c434faf51ad963d54148442666e54a5c31f0ff389c27788aa1e611c6621fce12ac6d44ca34c51541e430b)
(k 0x1b54116ce21b4611c45b90b2cab21255a2ae53cc491213fdc274a62879de0bf077aa2a11f7fa2ae13e5cac1))
(b 115
(k 0x8d25cab394613c4eb22cdd2549f1297c9e24a9ca4b8899b68d55b04c32e4a503eb950e458ca77ab4cb)
(k 0x2260e4a94a28c491ac7d44cf50a38ba1679bbc5187fa548747c425e63fa24e2309ca7ab84998922070f49479c85133693343d212250344cfe2668d7ab2d4ec3))))
(b 101
(b 186
(b 99
(b 181
(k 0x222994c53b2ad2f45ceb3c45c9568389a3994f05)
(k 0x7399a7f0910d428e692a5279a0a13f89906a722c7327c934b13384884a9a2d165354b5c226a42ccd210ef3f8390742e62d521a9f90a4d54170a52a2a4a79a0a98956f5))
(b 102
(k 0x3861290a7e989c410eb130a1e2a92ecb0b61d4714188abcca5a7f1336cd60598bb6cbe99)
(k 0x3ec443b9c28c984a904f6fa1699059839162f9e68a8c20c3350816aa965945410e818abcd3242912ad088b85216a892518456227d4848917c61549eacf)))
(b 176
(b 102
(k 0x3cdc283a96714c420cff388fe77a1e898a6cb041d2de6879b6299aa2f838a0c3336cfe99157849de1e6ef2ad0f4854b204fe04f41ccd216a9493ce2aa1)
(b 179
(k 0x424f34ad213a43a5813ea6270879bbd0f485427f2c4cf1c2a3086a16667799e98a1295b5443ccf95858c3de715)
(k 0x4f9b6a1083a5adebb2c5013cc4c4ff0f1359896267c54e91e62931550a2c20de6131279727f455072ad423cccb4553141d629914f3f95a79a7a8392a4856f1fd3143d2b455765199eeb)))
(b 181
(b 99
(k 0x1cdd688cbc53aec39c3c4bdbe87a260e7171d4b9264eb43e67313dc4586e39a324192d4bcdf45cbe53c142265f77a56419ee1d70f3dce6f3)
(k 0x2f907114844c5113e906bb111999ee7993328c833dd5a89af4b129c2055a29e1e17e627b88156c872c47329de699))
(b 95
k0
(b 171
(k 0x75bdd13444a743c4b542539ee26b2f28cd588bbc2862e539d60c30732c8b29ce12c84f677173ae6333)
(k 0x7d0bd3e9134cdd6bb0ab3fb3c8113398a9c2f853a0e85369b62266db84ab1ccfe2ad3f405aaa1))))))
(b 95
k0
(b 161
(b 76
(b 99
(k 0x2e67d3de2f0742c3ad0613f45cce0e29a33093e42bb3383a3282a767c9e675a171505f184eb6f9f30f)
(k 0x4c52185a7ca32241c53e3e9124a8a9c1d332d4ab6084ac2cd545487224a31f562bd11179820cfb335d87d1165f0ec5360888aed62a9))
(b 86
(k 0x2c53e10f83cad3f3ccdb4854ec321e4f9466087d589a27992abd08a924fa7983ea05075d8f34fd0f29333324db538cb5884597c89254b129c3b2ad82a9)
(b 181
(k 0x14f1f98a0429ceae51354095660976589264aaf42ee662f93e17c9f42e1e0b9aead4493acab27e3e2043db16afcacbd465e6a1)
(b 178
(k 0xa30a15265605f50caeb69faad33024c7d426f9625188fcac9f99a270709f2c586cb)
(k 0x26695a7e5d93e9aa17072accb11370a1621b332ae3e22ee19f996db13f47d56999723298623ebd27d3528d02ff)))))
(k 0x1067d2549f0833ea22a930c42d7ab12e44aa0a72986c127e5490742d0f47cf30815497cfa1b70742cf73cd163bcf742da2ad09798644c15074cdde8f9d672841bbca9112cb47cab41ce12b616a7))))))⟩⟩,
⟨⟨(b 146
(b 169
(b 152
(k 0x1331ccfd46c4ce1e9e9f2b72c50720e479ce87b25132e673a2a879fa88859a933349e2697)
(k 0x2929ec6d0141c8780ed2f7314c9b27ac98da9612f1f738c91493aa5d4b26d1f89cfcfd0b725e66a99922ab1f52d01325073f5ce19349898b725d133263721))
(b 163
(k 0x83ba4f931a749f28aa351114e908e288a2a9d1078aa728d9ceb0a92c70b75551588a027cb844063699986b18be3aa5e93a4a91a928f9f21be5f88a2b3d12687a4658992999f28a9cf1d)
(b 181
(k 0xc92dc7394f3f1fd070ce64a4213a9cc3cb795be4324df5ba9691a268dbccd1)
(b 178
(k 0x111485395252954d4d07f53a7290c04a98cf29e4299c7491a568ea22e917990aba9c8b2c45311675131c499933948656f9)
(k 0x256c9162998e6272f94859307444f324279a7a92a2624a974f6024844bacc91345fb1b)))))
(b 156
(b 181
(b 202
(k 0x8ec24ff14e568baa69422b4ff4d95f25312d4cf424ac980837a3dee599424d89ebad1f7fde423c651cd2e5588f6486f53868bad3761)
(k 0x1f23fe4cdb3443dd013f92650a2ca71ee9e89d80a3a26741475ff7929ab483458e6b26c809fc9329ec284cd447dee7c9fe6488fbdd3d424f568a0edf1364b99229b27325f2849613dcaf425a32b))
(b 169
(k 0x15f494ac7f29c8992b1fc8b93aac5392e599164d95a2527f55844db73952d1f097a69a264c9cf547cfc358a4a3d9214e9fd25b68f86b4fc8b29da307)
(b 175
(k 0x10729a4b91a68cfd4937d2333d2b19e4eaca2a95a29b2729cd1284cf63cd4a7a6a839a212ef79fa3e6fa571d055c9e9a6883ae4e68d36426fa560c77aa3c9d2ad012b67f3d)
(k 0x13992c04f918e7e81eb45274fd25839f2f5))))
(b 126
(b 148
(k 0x15fa5cae2af743c2571f47a7e389d6879c2ff)
(b 112
(k 0x84a7a98a04ff02f99e26ab3dcf90f58f8fe799fa93b8455dee9f9be8fa1e7ca4e05fafa062715)
(b 154
(k 0x27a8ea56fd3cd3f13f80a3a87ccd1f12ef72a29ea1e7c89ebcd3f88a0323202919e68e9eaa193d4adef15)
(k 0x4adfe7e9ea7ca464984f5ee70a569fc2513404385fa9fa268fbfc95a9e89a029fa3f1599a5c6784ac8649aad2e998f54d4fd3cd21524ff3e4e70f))))
(b 121
(b 181
(b 99
(k 0x7f5bb84ab32441e52798f6649cc97204a7)
(b 219
(k 0x8fa7af744ca707bcf50775a8691a273f3d4f905f7ba1e9399253a0e1169f7cb7c4096e538a764bcc0be971ec7f23c8726cc97b84ce7a64ddd297fa132b)
(b 195
(k 0x99c04f53cd071ac4ce03392769f9be9588137d2b999f2ff)
(b 231
(k 0x13990a6b01226f337d0f4ac2f87d4e48d1ce7aa7936629c2f708ec8c91cad019ca5290be44d67a539be899f23e58946e56ff)
(k 0x1553ad073fcf911d79aaa9ea2699ce447d074f6d2243553cd2b468a27ce44e10b4d569a7f9c27c8aabdd0141c595e6f99ca1259)))))
(b 169
(b 196
(k 0x39ad4b726c524fe95a3eb09c623f6f9fa3c6fa428da3e8ecc4a49924594e5b95b0707f4b9b65691617c7f5b8e6e1)
(b 186
(k 0x13f45c9c9c902b75253141cab3447343d4b38c7193e488495396edb)
(k 0x93c252f54c7327e649eb1b2ae9fc4c3850e23d0721d922f887cc52b3844dc1db62a70f10f5bea71b404f739ca44fdee93a566d8e123e2629268b6cc9839c747)))
(b 175
(b 201
(k 0x838b64b8fe8d24ecf27ea9a0e64a3a999ef391397b9fa44cf793a660e2fd44d3f404f3524ff4d)
(k 0x83ccd6d594aaa4683a931d26683a93351fa67a2649e9279d351f584a0825d4f659ca42a499e24f21a69a2e1))
(b 165
(k 0xe348d1f05960271ce67a8fc6d2743d2116f83a4e0beb737d534ae3729)
(b 185
(k 0xab7ac4c3254e4790e4da461fd562ae38cf4c5254cf2ace6fd1494e5d287a4f07)
(b 187
(k 0x5d5399ebd4f30e168bf47f1ccdb3a50f12e94a3e1cd332dc7f3267b01073aa8266f527d566a16ef5708689ccf73267b07)
(k 0x1333f47348c4e62694a0e4e507405333f56148e7a87a9246d494f56128635a521e8c948d422df333dd239cc1e6af5)))))))
(b 105
(k 0x17c4338c673ccf91f283a7e6f821a45ee325e68b)
(b 83
(k 0x2c2538fa5a9beff3cce13445d)
(k 0x7522c6499c499e66f9cc7b9fc398ca688c22f9c22e87bcac7f3acf929ce13ccdfb78fc1e67314a0e7ca723e8ca1e899de5214d5132d2bc8ff2b37dfe50817c82b3709543fcf91fdb67190768a126b))))))),
(b 91
(b 158
(k 0xb70aaadce24d91e4192b3346505015c86b722c83999decd099d84ed8eaa296884dd4cba488cbd5513b66a109a8b06aaa282dd82772cccb514a398bc4137491dd828c80529b4bb04612dec315)
(b 125
(k 0x3dd233243be066498533274db2064e8c28b1b685a5aa89e28f9c24b8ef1de9726c8b3252d81acc17d929990655a16d1)
(b 180
(k 0x28c4b96e88a8a4e9de611fc533244cd4613d6e4bafcdb06d9c47b3f89e02193c7f99a02775b92eb30e12aa626485bcccbf4549d41cee40d159183badd151d546d1)
(b 114
(k 0x5fa74ef184819124e9828ab6c22d82358ea3fa2ad1)
(b 213
(k 0x103099b4d1525497324c31f14cc152428cde699824b96ebf1fc37840c6a6914cfe6ba3e2f8d65f9624392eb3037c2c6b4ea0623d828a84b5332ac0cfed1)
(k 0x1198fa5a4aa8a8298515524c1246519bc829ae8fa2a518ded1043954954e88f21c6b1c5823bafc4ba624d8de358fe0534a95c6b81899c0dc2b3))))))
(b 161
(b 100
(k 0x650f46925a551b447d06878fe6114e5f9e44ce3e839ae4aa225989d4d877a9d7f3f2664d91e9897e2664f8fa0e80bac5267e6ba3e8a9ea848599fd3603ccc67e87a9d7f13)
(b 112
(k 0x1029f83d5d0ef133ac99a022f90c9999a6b8bf31)
(b 94
(k 0x192612fc7929c879df3f29243a3e4193653966cb1065fa628f895b6cc94dbac2cc61c88ee5f94f13)
(k 0xd303e4e29b2d4fe53916db38cb12fc2fd163fa7e7182fdde4f3092b3e55151533444a2aaa7ccc4616da74219166f847afd3a0b39fa269b3f8328ea4ea6cbf254cb3e4c2c9))))
(b 171
(b 79
(k 0x51c4c51cb4cd22c4f2fcbb0432cd0e6689e5fcfc2fd66db0c5879ae93a3e649c66d97e47cbf8994e10e6f35ca72fe7e9722693844ab4e324664a26fd1462194e41ccd0e0df4f315734c57ed1)
(b 67
(b 196
(k 0x835bb34d11fca322c2c44328d668a996aa916873243f992519c65da7e8a9169b)
(k 0xdb1fc21a5c43a8c34adc519a29397665a2c3f92e4388656906719a24589b44d465fc3c3f566459465b9f25f9aeef0fe5f8ca7c8e34392a6b996c9))
(b 199
(k 0x304f936b2438c4a8b11782a2aaa95a4a9f2a333444aaa608ea9fa266586f2a97e53a5c22cf91284ccdb555f9ae9fadc325fa349334d9ae5f86292a7c9fc896693322c7f35d6eb3)
(b 211
(k 0x53cfe68acc26cfec93bc1dcda3fa26b71de9f9925f96665a26971b65ba662dcd1aaa464197665a2c4bc9e688fe7187f4d9aea3)
(k 0x4d9a227e7f09b3fb6c77345661c72d4fd46154892cca74b85fccc3135ca344d6f69)))))
(b 181
(b 96
(k 0x2c9fc4b1dc3d464831ac750eb445b671a329d1847ca828ba668495aa312d609d6888379165692475a489d3087f3ac611d5f297)
(b 126
(k 0x1f24f1fd094442762e3e4fe958ea65916309be47e2697232309f2b7)
(k 0x44cc12645bc7ced0fd4b93a649165bd244e84a37976f90aa458da3c82a8f35529ceb44d2e698c2829920b2c504de9a2584a2ef9464614153a1246d275051856ebf)))
(b 211
(b 126
(k 0x1fc551de42d176da2658a32418aa9d089a764e778de3a9963bc7ca74df3482feaa89b049d2aa5c1ed3a4584322cf920cd23f8be17e7722ced20d050774b90645c64aab7)
(b 146
(k 0x24e9d20e51a333322eef1927793a2a830a8c7f1823fb44a70fe5184a45ade6755232959df3f0344aaa31fe660fe60b44b32fd9277c4cbb)
(b 116
(b 61
(k 0x16e59a8b333741dd6e4e90e37916c14144b96e5193a0a32ca741dcb2b726e6755)
(k 0xdab725cef374a304ad56669d3e50505f599463892e08399adcc20b2c13e53a0a4f91648341465368b415510cee2fccd6e7792e182a292b33465053e53a69))
(k 0x13a8faab6ce3))))
(b 71
(b 146
(k 0x1a331424bb5544166284a8a8c898c24ef7c9392dd09aa9194acef9f97647c9d2cc7f324599baaaa0a84b46278d)
(k 0x84d5484844e830943c9d414f58fa5aa28a0a629cb055d262bca325bd14306129c8c355999f2bf0db4e8972dd3f554e38fa5a1b6c10dbc6a32b34b41dc9e3f91641ade66cd))
(k 0x2763e6896e84a5a515350b730c65094b4ed2135599afc3f92e60a126d916769134fd554256ecd)))))))⟩,
⟨(b 149
k0
(b 183
(b 165
(b 115
(k 0x10d242869e65a83faddbecb2242556e448fe499e68b96af105bbbd966fa421e6891852b45c216ef9c88924e3693c3456c84d21e28ba42b73cc545dea09b693c34eb05)
(b 187
(k 0x7bddd2facaa6b2c7c7f5051713ae737d230fe87b5c2369d2cca23098e388baf1)
(b 107
(k 0x475469d31c1d4fe4e9851b3fc28dfe87992639b618f41718df4bd054764e791e664a0a6f90b77a8739)
(b 99
(k 0x3241368f24dc61b96e31a0a9d154df1e6869be1e6c945cdf4e8aaa30e38ba1a1e30f4b52738cdb309be21af142e727f)
(k 0x216ef31c52e2e878df939e659984e336c9ca5a8b8f2345be8d9b6236df0639e512f32370d38824d930d2749b54c3fcfedf4ac8da5a77bccc331)))))
(b 161
(b 115
(b 152
(k 0x14a5a9fc872c48f24c8a8e6378faa19468bc7c1fe1e30839c3c4f8da7eb307f5292a79a26489123e91ed1)
(k 0x3dc732247e518fe42d534fd1b96bcd1736cef34493926418e231a2a0fea924c7147c871123f90e28a6b2d3e890a949f2c49518da2b7))
(b 187
(k 0x1bcb30910d53a13a1aa1cc24a96731059a249128b2c3191244d3a0ff13274c21be3fd4c8742d225d1465b8fe36ca30f47f2954e0f395a1d6671)
(b 195
(k 0x25539224df0647328d811e66f9e485a269d0fac0a8444a72ae98ec088dbccdf4d4f27130ab8aba3fdbe9aa44324df8da4e6db02615fe1a2df4355777871bce5a61)
(k 0x236689463f9fef33bc4dc63a9972df38d0b038a9c9d37d2229c7f4752d30a72a1))))
(k 0x7ba1657b8cdb44c1c5e6719b70137d071beac922565490df30c5e821fd5e94a1aff0e2a8a0e9a9ee579e6869928e889bce16ef)))
(b 165
(b 82
(k 0x45d0f4048f2842bd2a1e9426099e23aff2850a20a8eb8d3b29095e049350e1e80a2ef10b741992519fed7)
(b 100
(k 0x2155eff4750f415010254a31b49902c0a0223dd6f148c5b8855794e0d257c6c0e68f8d9453a80ca446e0a7fa0e23671326028b9bf1f14b8ba46d7)
(b 154
(k 0x3990ac12bc39a3e739b664a4d291ce1271d1a4db4d98a4393e9d)
(b 109
(k 0xc93c49327cb135c2c49d439324a90249adce7)
(b 112
(k 0x12f41cf71b71f275433f48fc9cd70a18ea3e57a4e38a8e6b871789244c902788e21fe992c63e4e9ae5b)
(k 0x18c37214811ce72d124c6149c5b09d4d9764f926db04db04af24c922d94e1d64923c5124d3ac9))))))
(b 158
(b 207
(k 0x284c10a3408da52bfc9d44c565b6a9a26a187fb7c3d0d)
(k 0x3fc3ca721487a448f1124090a4993a6091e147015f4e28ecf43f93a309122cce24790a28d4214e60c6d22a1895404fd40cc40531b28461ac9030d))
(b 102
(b 75
(k 0x21b1b50d49166d131c5b9fe8d8b66896610ec93f8fc28ea6859a23fa051714989982db)
(k 0x2ca5d2cc9d305310fea105ba24c64d92643966284fe6491e6105d3199e8da7a689b660a44318fe1b5966da161135198d0b344db3043cdfe899fcba81))
(b 130
(k 0x226a3254a5184df0114093e4483fc2c8752840c4d2ab723a30a1a8590e0521fc34a23fa7413e9521d66309124e98a4292247871a747f24536c1)
(b 109
(k 0x21cc9254811c4df27c3893e7f0474e9bea30c228c671cc7f288b23490293067438fe448c2368d24c48742d024e843a8c3fa7ce2b7)
(k 0x2167f32443cfe4890ac1047a75926f95351a1613ac926d0b24cdb2164e94249adcc31f)))))))),
⟨(b 99
(b 88
(b 196
(k 0x65cc58a8933d0d45cb3069174cb1cc614f90e2b91ed309b5258a418be8699e7f25413e2cacc6598a3286a2a4aa9c1355a0be7b29c4333d0d34a3a789ba334839be8b94e9f4b4bac1)
(b 117
(k 0x2624d194f13742458a1bf1f4f8c5669e26922a7887310cd329d3e1a72736d9a5d)
(k 0x47e464fa567b9a28928cdb12341a866da167b9fc09f6fc7e4e8b99a6b82b6471f879b6d309f43e3e6ba16439b6a7)))
(b 160
(k 0x4ba247d1194f98ab30bebf07b51a2e4190e489fa4fa1aa7)
(b 178
(b 102
(k 0x6314c4320c629a33336cbf07f5c90e48906a3)
(k 0xad037acd36205464193e8903152f1f28d665593641b4cbf06894c7b4f87b1bcbf4b868a046f1cc7b1e53655b041e2c5378c209acb1ec535992a418fa7f))
(k 0x4fb44a74b53f0e63f8fa5f8c253859bc4a76d86290c9b29cd720da27928c38c7f5991e6297e53808739539ec194869b434bf688d1194a70c4bf0de438feb32554733))))
(b 195
(b 117
(b 83
(k 0x99c3c7d14c71c7cdb3bc0be651f53e17d2e44acc14d0ebf0a633a2e719224f9e20fe9b27c8f998910653aa67234e68ad113624f2b34d171fd8a4f4912f9170859e8b)
(b 59
(k 0x12396c3c269564f9b63d90e449de4a98a1352eb3133515364b8d278b4427a9b3c52e3d8e64a8752550ebf)
(k 0x9c96645899c8c3d109d441076df68a24616d1566748a70f6ca7884a8be9198a53bb417c3e449163ea0e53acc4b4673bd335169e3448b14d1f474bf91994ea91)))
(b 93
(k 0x22ca71da4b4a72fcc2752cc116bf3a9662fe262cd9a51)
(k 0x20c32a9ccd2728c8ba768ca2290217ea74e40f7336999a8c98a48acc53bb4ea7d0651d5da28853bb596409728f9a2828810434a33aa04b98c99628b34a759a244151653902328409f4a722566cf)))
(b 163
(b 117
(k 0x1df2d4e53333d614744253348d16899de4cc17efd48d33cf96453e467ea669b33e1f3d1652c85a8e89e8ed336253929ceb0d)
(k 0x28d9a309e22cacc3bd4e99b74cb11934ca70a32694e89315670d1660a389accdd879de0a734946b3116dd3be66cf))
(b 91
(b 159
(k 0xaeb75190c187c7444e3a91d14266a72c98221f4948d1d3448b0353a8ff334dc5420ec196a7aa2a263062a8cd443a4ca5c92a14e7d3a8b2a5b0f0d58341)
(b 183
(k 0xdd2cc14eb3309ba19546919f44cec20ce37b34351ec8718566518ad6ea2495)
(k 0x375492cd05224194de219ba208dd2c8535d5713c499019c629b3aacc351a541a483ac551d09a6e875134a240d944557b4d9bab2966288d428b733a9322c826a6499a1e7522cdd4dc8ec2c1)))
(b 83
(b 117
(k 0x9726f233d4343e9a2459668909b8a84488226a133d33d45456ca1141119c5d1d4899c8655147195aa099b3d91871c7cbf22cb323e599d61b61)
(k 0x1671966a24112b3219ba2082ce82d322632ad0dd4793d46566748facf))
(k 0x8a96669435615b41ba9f23c99569666686f4152a4dc641c6bf6995a0e92c9a27532d4eed08f348952cc2d4c90ecf)))))),
(b 117
(b 179
(b 93
(k 0x7f1926733443902b722c1bf0f204551753e499471856e73)
(k 0x93be50f4fce312358589d2aa292af29c9f21f32338cb7b4a05071ee26869b8d232fa0ea93f45667a74a4e998e67b893c5ce32ddf29fd04489895846fd3d3f41dde2369f749fb2d))
(b 149
(k 0x91c3d3351cb721664a664338c3d6469fa66649c66f09574a46a4952484f94f483a9e32d249ece5ea719fb1b)
(b 191
(k 0xf54e4f95343e4c22a8fa1dc9a0e69f2acb72a4d23d29ebea9a52826a44a5536469c9e49d896e24f747d25a78237896fa7cd34fc7ab652545e46869944a9f2ff)
(b 203
(k 0x13ef53f4e3364951a4911be9e9d23d5b24ab2cf7216919ee998d947c91be4f73fc5a2927a9cd1f3de36a5)
(k 0x3bcc7524a922a9ea1a8fa2e92a9246d2d40517a69ee38d391544d0f5928f4f71b2a1b2b2cf9)))))
(b 132
(b 165
(k 0x61364af24e528b2878ea74aba2695e3ea734122448cfa9c9731124212f17334b79392f365178d9c729)
(b 147
(k 0x1d3414f5554552d524af202749c67bb2c399ee528529cdd329)
(k 0x5f5b90e918ee5a96307334e3077719d247852c44e91d4fa25288c94e344cf4a10a4c55723eaca578ea16e652846f164af658e94347d52812d3e8b54b0d2e44d0749f6e665964431bcaf2262283)))
(b 147
(k 0x2fd592bc7c88d95639a840b2a17aa37233fd4a929d28ad044b5f23e87cc8d2a5c9d25594b2929a9d9be5baca96a168f9d2719eecb)
(b 157
(k 0x17c6516491294db02ea1e229507f2f9f26d9067d10b4f835a54419724aa2493438655f92203ac3e82999ccc92dce346cfab1)
(b 152
(k 0x7ec3cd72dd1b24427dde08377a3687236d75b922bb10665aca869ba7c886a1cf9a0a8427eff5b9169192e7c84a57688c4c106a1308fe4a91239c8ddecd)
(k 0x106ef254cd88a4cf945c1baa1225ea4a9f206ba85eadd32c1aebb94a564257821d2a7ba16ef09566b2d153761ab7))))))⟩⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker1 : ((((ClosedState 279 (0x4a004100200000000000000000000000000000, 0x20081ffa0a08a0000000000000000000000000000) ∧
ClosedState 279 (0x8000000042004100080000000000000000000000000000, 0x808081ffa080800000000000000000000000000000)) ∧
(ClosedState 279 (0x840006100000000000000000000000000000000, 0x8189ff8080208000000000000000000000000000) ∧
ClosedState 279 (0x8040006100000000000000000000000000000000, 0x89ff8080218000000000000000000000000000))) ∧
((ClosedState 279 (0x800020040006100008000000000000000000000000000, 0x8088089ff8080000000000000000000000000000000) ∧
ClosedState 279 (0x800000040006100008000000000000000000000000000, 0x82a8089ff8080000000000000000000000000000000)) ∧
(ClosedState 279 (0x8000042004100000800000000000000000000000000, 0x89ffa082880000000000000000000000000000) ∧
ClosedState 279 (0x8000042004100200080000000000000000000000000, 0x89ffa080880800000000000000000000000000)))) ∧
(((ClosedState 279 (0x800042004100180000000000000000000000000000, 0x81ffa080800000000000000000000000000000) ∧
ClosedState 279 (0x800042004100000800000000000000000000000000, 0x8008089ffa082880000000000000000000000000000)) ∧
(ClosedState 279 (0x42004140800000000000000000000000000000, 0x20085ffa080000000000000000000000000000000) ∧
ClosedState 279 (0x800200040006100008000000000000000000000000000, 0x80a8089ff8080000000000000000000000000000000))) ∧
((ClosedState 279 (0x820042004100800000000000000000000000000000, 0x85ffa080000000000000000000000000000000) ∧
ClosedState 279 (0x2004a004100200000000000000000000000000000, 0x81ffa0a08a0000000000000000000000000000)) ∧
(ClosedState 279 (0x800042004102000008000000000000000000000000, 0x89ffa080880880000000000000000000000000) ∧
(ClosedState 279 (0x800046004100080000000000000000000000000000, 0x81ffa0c0900000000000000000000000000000) ∧
ClosedState 279 (0x4a004100000000000000000000000000000000, 0x81ffa0a0aa0000000000000000000000000000)))))) :=
⟨⟨⟨⟨(b 101
(b 103
(b 179
(b 188
(k 0x14987a37033b5153f4d111585a7a749eee3)
(b 67
(k 0x9bbdc7bc0cfd2c4bf3350f039a3e9a6966283c2c438fe45a0e478a0c0d0f3b53739ccc42d7e5885fa2c7b2dc7f21c8f2c66715)
(k 0x13f7ba04b12067b9ccab41c2dc8b758e6718b187834a048f1c416682731fe67653fc4392e3f845612eb3fda238ce617f331ccf741cab23d1635)))
(b 185
(b 169
(k 0x23cc514d1665164d122a9da9268a0612edb44cf7644b78f84ca757e61)
(k 0x459847b164711b4751338aa027b9eacf43c22d238482fe2b095050308b81d646217e7ea3f093d71265045c04e38a8eb42d334f51f84a067b9ea79109456168fa0ea2a7eed))
(k 0x76c550347c8f14cd13fc22e9a3c899bde4698846dd3010bf3c9d6fd33e2a76868c2cbf455ff41)))
(b 97
(b 191
(k 0x29a8aacac8902588db090e684ba52308dc7d026d8f2f7048e431114502216d109b858da8db6cf2f911316451c499ef5)
(k 0x16571526aabe9e4f51513fcf5aa9d28aa642ca8aa7a488a612345092c47346cf73c84262a22da51f3dc5888ac8c59399fe811853311))
(b 112
(b 95
(k 0x115266a79114549110776a228dc8502459ea1f3fcab0738a92a88a827a88ac7d093b442622769eb351619abfd0261)
(k 0x36a0f091a5412ac953d4311da0b31f8aa163488ac24693291d42c32a432939a443fc8226f154c48725cab88822e124bbacf92ac5133cf594a820aa7bc7c3dd098fc44ff4048aa6229aae2ac2dda81))
(b 94
(b 79
(b 76
(k 0x222ab2927c9bf151538d9be9fc7cd128288a1671a52b985f5f90936cf54fe3e252f940da323)
(k 0x23e75b6cbf1416da2636cf740cf534499919953f0f6458279a2591dc5f5f9328126a94926a0a2698a22ab))
(b 95
(k 0x3fcab3d5410ca4899e815a4551641b6ed3e4fd24cff2ca271511b7a902398550ce879ccb26781cc720d97c4f0cc810fc8f1ad1723)
(k 0x1013e515050bd4728a8ca22c734a53f4c4ff2c9561852143c673fc55284184531140c2488a16909fe95891c25133fd29081859d67ca53152adb62a67336d2987a7eed)))
(k 0x129164910eb3d54247511488d23f8a110b298ff113fd03091023f8e67a8e93d5167fa648ea165fa621f31741cfd37d1d3fcf53982470b88a6a58c2445e46749ea75ca50279)))))
(b 167
(b 116
(b 112
(b 83
(k 0x2133d40d334553f12d85a2ae30a1b98b24ea62d126e88839c453599a5689c045962645a6267a5612355644557f84f29d3a0ee4f4448b15d2b346671f)
(k 0x652552d0e6249224e89d4aa5aa10ad438f65392a488fa398ce19516a90654382fa2c87454b299))
(b 130
(b 107
(b 88
(k 0x8897c5736c49ef623c5f15e2e3bc2c4324ceb1154462f230ed2862a7fa1288a729184e5033d03523c9d23246172b)
(b 94
(k 0x24f0b44d4b45cff40d1513d8ba468a9fa8987f8f2451d46d95c2444d2b3cc7c455fa589b673)
(k 0x24c6d1dc8f1cc24f0b44d2347d034f4918869f8ed3648d1340d3d47d26398691f52940c00f39948d25567a819151e791558aa8a1e9134cdda4251d40d1f4a50b1cc42ef7353ca2291)))
(b 103
(b 74
(k 0xbdc2513475032560fa9e2bc2d3f087409364991723)
(k 0x22c42d2e2eefd4391643264930439a4764593a590871d92e3e8f6458691f493244eb310ea2f8f63382fcad0b25c67a792b0ec3ac2d1347d779c86519c10d0e2f9a410c671d9d6469b))
(b 99
(k 0x732a964790554b8f2489ea752744893a218aa3c81befb155544591e1dd374d4b4da6906f4e8f247d5550535514aa1b4798189b0a09253916a2c16a762a81)
(k 0x26412efd44c533b408697246a70b40891964774cac4049369d4214d90e2b93a0aa6a1c8a24888a29b2d3249127532388b9a748b12b4593a4890e899bc10cf23586e4393a379223ba6d02ad))))
(b 124
(b 107
(k 0x91a5c9f2f26c9122c730938a8e6e32124ba56918e71f)
(k 0x491e4995bd2f0f24892e47c7c14d34a6cf22fa694893a389174fd1f06f4893b0940ab411f174766696a1289871a3c5f8a813e66398877308aa9c9e4b8be399652d12d478be4ba6e3ea1))
(b 94
(b 154
(k 0x711e4b528449dfa8ba3e2729d3fd154b6168111f389b67ea3a2f6fd8aabc9917b8fa1296a7ea2969514812762b23)
(k 0x10b3dc934fca74ad13081379371f4bc508459d47919d7b1bd231cd5e4ea3c9902ac5d5ea792b85a068a81dd5f1797a464e93229d1750e02db))
(b 148
(k 0x10b05f4d8ae53c5c37899c0c7d244ea4cc744d976538de19c8b1becb1509e97d16808869faae5d8e72327aa6a16b2825d362a7f839ad46f26ca74a5024ca3a9d)
(k 0x2568faa4992bc6726d2f23c9981656a81264e611f456aa8184a3a4453f26c5f2c46f15c24e9d9ea3e7e86717c4f1be667fa4c2bcbe668de4da2d52e3))))))
(b 126
(b 112
(k 0x256a12a45336d0b44c7d11380a56459f285a5a93813dd73355c978f9c68103fccd4f2c8e699)
(b 103
(b 148
(k 0x12e81a2c6f55c87bac7d)
(k 0x23e6f12d85a868b039a652d08a97d2d49a2e4685b8c22c9344c4326e560fa7f13d47ca67324ca4a5698a3e81a2e470f136398fa6297647821b14991d41025f10e1e37a4d1733))
(k 0x116719cd2744c93087be56a75b6c13a4391a2697)))
(b 96
(b 181
(b 124
(k 0x1fca78b9174fe3f3315b68a1e8bbf42153f539323f8811dd5f4fd3968c4c4890250868a0451174a11a6724c84cb8d1722c6f3bcac38d167ca3e16243b8c6f1fd32204125022ce1b36922af265a323)
(b 130
(b 188
(k 0x1d6fb572bc814cc1b55e3a902029864ea2eaa4cb6122e5090259d577ece40ba9321c6f22d52488592a46d5793d5150311)
(b 196
(k 0x29c45cb224abcad03acb67e912741b54210c8b56a7253d4e58a040de93a794e6f8fe9fa2e0d2af174751ec811bc6716672a9)
(k 0x49e169fa2e2d34f2047b4e53d246563bb6d1f3f4b1040a5eae488ce4e853d2d3f3b94b43e7313)))
(b 94
(k 0x47cb11cce30ea7ca220ba39c3d17230af458de53dd61dd4edb)
(k 0x1b459244510de3f9166da0403e4c9cc7d29c430a797d3987a2e66898a7ccd2b3adb62c7110e63eb8d2736d572222ae671cdc69947c2235f87a2eaba3e93a2e46a9))))
(b 171
(b 103
(k 0x43c4468a96c9d1f22c88a5b3312768a220ea314452d9ea3e2671722cf744d1f4b4d3391339ea5a9f827e232d5561f23)
(b 130
(k 0x42d2d03cce5b689c9d1f099459022043d097415551d4b4f24890b45cfe0aaabefb39445414b445e8283a268fd34d33313d93a66aaaa29fa5a2aa8125aaa9e4311267323)
(k 0x91c3c53cfd1d47c4fe3e99a472d0da48824c3d024594229327515295553f47d4d47449dee91cb4f297)))
(b 130
(b 196
(k 0x2faaaaca9aa7aa090ca79fcaaa7b1755d2d1229ea4ea7a272b)
(k 0x21f4f0f9635352c55e13134ad2d0a7c3e620f2a72067254e5a2ae9ea9b4f0a745ce52d9383b8fe339feaf284a91a4652452d43c6f26656db2229caae3f91618d9cd5e5723))
(k 0x1a48b1f2db0b2c3d4e71a461c63faaf3d888879cc7f4ce5aa914f939c643962222b136e1e97))))
(b 91
(b 176
(b 193
(k 0x511352a8a1e7d3187c447528479)
(k 0x99bb48aa6693a1f574c4ff07349e7a7fa6b1f26a9381037d54cf53587a47112fa21ea92bd692c42470fbeb2a58aca819e825d5e812c4b72666a162af4541334f31cceaad1))
(k 0x165192b2a9315165939c745554514e691aaa8fc3c2be7a8a834d16228f8d18eccc3dd234ccde3a9b72d))
(k 0x99adc990b740b250f1bc97053b44ab219e4266d121839c3d333446737916a9)))))
(b 107
(b 116
(b 94
(b 181
(k 0xea592a42f9e48f1dc38cbe3ba167e962730ed18e2e34616445d6a0a5281)
(k 0x1a2b117ce34fc7740442dda7a9fa7ca027fa06810757a92a48902216ed3d440a9b094fd113fcaa1b7031549113d3aa05412529fbd4f28f))
(b 124
(k 0x11d3ac81a22759ea7ea467ba0417dc67b9fa73)
(b 130
(k 0xe9859d67c8ee91a2c1dcb13c81ac44f93a5233d5033fd1649a0442e2a919fe7c9ea7e9cc769ea257093ad2303d8b84795a470b3d5167e8e63fcf540c2074d4a48b0b3e4eb444f28f)
(k 0xce9336c246732fa2cbb29d3f))))
(b 96
(b 181
(b 103
(k 0x53bb503504ff3f4df2ca132bec3e662ec4409b330f8f27fc7471a0281c8ceb)
(k 0x3b51f29c91be4eb0da42d0740cf93f4505f3233fcdf3991e12ba6a6a88c2d23504eb40b444c8fd4e6223a9da9aa1294836bb4998e820612773f5d6c9))
(b 171
(k 0x8111fa6a92a0a7e79246a0a3a40b249141c0f28fa6a828e837ce7415347542d1d91b443dd33a69072ae228e91149c9736cd143e46a9)
(k 0x879ce23312ac55c7488c8c23f316d96271a1e3e6469741c50666879fe7c8927e8aabb4f9479d67483ae53333fe0e252f942646d1)))
(k 0x1a32341d151d448e4a3c9ff1d0451cd2e458922b9020a758a5c738aa0e1d70940c84a0e2af294cd358abb5a30b)))
(b 95
(b 188
(b 116
(k 0x8899d52e31016da2c8f20210c3b45dc64ea4e47a7e9711174b4410d0e56916688ce4b93ac9)
(k 0x23b093a501222769363fa6a68c2d293dcf93d41e8f25492e459a2116a92c4c94883faa52923a88b25370311d7a871a031d549b6818f92a4f54a4a140d2ecd))
(b 78
(k 0x94c1d1521c12b718ff154fd367ba3e83b248b25c94a0e1a2b13262a7aa4423ca1204a764875c55a280afccd2529d)
(b 67
(b 181
(k 0xed534e907ed950254a82534954b54158666a1c44df1d412f8d33d02a0cd407e9b548e6a0a064396e4a88b2a4ff3f4b75f93b1d)
(k 0x107344911a4ab274871924e90226af73fe7e7aafc1ea9d9494d889fecd12d2ad3f94a8232507194732ae3a26d1b07f5590ec936c8b344972de9b03))
(b 210
(b 34
(k 0x136f7405352ad1d42c3981032975c24733f57e669ea7ca7488a524dc1c0d6b11cd03488eb50d9a64864bb5333f4f94050b4d885bace33a5033e439bf5294057f15)
(k 0x16b0342466aad1f4750b111476070713d16445888bf8e9527aa9a9d1d2a682aadc9d09b1e5024eaa4972444de66a09fa73888ea192ed3f5015066a1165499479324912763b15))
(k 0x1074543d081769ee3de067ea6a7aa44ab0858a91547507549564451d40cf764a6c4ccdb7693a819f2cd088bdcf59f91609185a2eed3e5012a62a24b093e5152131133d3abf)))))
(b 185
k0
(b 116
(b 130
(k 0x455f2e33b44566e919d2819ff0b44c8496e3c952fd098bb6162671584a7eeb)
(k 0x1bcf722c505ee759fac9404a910975a7e549da2fadc3f4973dd0b1fab740e7242dda4884ec8d3d3de124c46f0919bc5e5ba7e8726d52e3))
(b 126
(k 0x10991be4ed099c8d414b5454fdda81a3675aa4b513380a7e8f9c6819f2b7)
(b 171
(k 0x156c926c910ba94ad2458e668922792d214d1548d3343d0e558859fc8b25d532ad36a9)
(k 0x38d26fd157233b48b3ac759c63f8e676ccc425d6749fe7eb247b9c63f9da39891c6d0f2c52e2a4ed45523688849157d22a91ca5594f4759ee114e954887a671576d9425e123ccd5230b))))))))),
(b 161
(b 132
(b 87
(k 0x1570f20e55a2ea98a643cb513405051850b1c6659b64a8b93094645c7c2550e0c287114955c8aa85848ae4872ad971105ae3ea7c6d0e85a1e6bbe487a7a519d248825d6acb1fca3858b15c956b3)
(b 63
(b 165
(k 0xaebbd1f405170a5a9a6a5c8ea49c3c12e874e8ea40a431b)
(b 179
(k 0x2544d12a85aba5ca7443eda92a663882cd2243d3d5ae9)
(k 0x5041d542719b61d5352554615a87294974585054256a94954548130c7ce910171a1626a7493a4be255d09d1d712ae8c2a187afc1d53a388a09d55a5c85fba52ab3)))
(b 71
(k 0x45a3c6b1f0f94695652a22748f9599c425e0a8aa220754b926cd4948740df225d6674ab4558752e46f32c8b8f8a588a4a0ea4f2e566a1)
(b 79
(k 0x58a3428df252a22659725f9c4ab2cc4cca3459565994a588752948b4b8b122cbf43ab42d4731acb39b8a3899720e6a3478a337d9a46ca3244b938d62950269bcea5992a5291629622a1)
(b 99
(k 0x4aa448b2944a984b31c65b8feb904fe9f053099692a7311)
(b 93
(k 0xa55ca4aa0ad2489d28b20a7192ebf2d443dd2b313f828df2747766a2692a7311)
(k 0x24a9d1662e4b34e48324c8f2adf29a9c424572439269c90647925184e92fc6f2cd0208f5cafc9721c4b53ce9184b33a85bafc9719c13ce2438e92fa2c2e487baa82479226f2cd1aad)))))))
(b 147
(b 158
(b 125
(k 0x4bac47d1e4692448f294ab11b878fe648ee24f0546d3f53d2ea1)
(k 0x1631b9fa4e89a168f3f50143c5d542aaa4a9c846c8b25554952969a9d1018da7e87aac2deae64a7e43e662025dd8d132c53f3263715099c7d42589922675350d3b8791e0e6a1324b723e7f07))
(b 116
(k 0x10113f80a744fe267ea666da168f)
(b 186
(k 0x11707274950a38da566da3ccb02969b1b4790b1d53a4a9722868b46d968ab3429b1b5060a9a9051d4958394a625418a836cfa973249354d96a1)
(k 0x1271b43d0b127c7a02879cc2763687b349fa1e8396e85a0246d3f43d567d216879133f50f455072e50b378fd41d0f54c9fa1eab42cfb2d))))
(b 157
(b 105
(b 179
(k 0x282ef13f8da16959dc12e6f2fcbb27dde6bd3c1661e83a1644a56a3)
(b 109
(k 0x21e55cfc6912743d0b37a7e4f9760927524cbf21c69a0bbc6494707)
(k 0xef27ce343d3f35c4a6061075ba3451624793ea163088db5cfd10f0742cdf2d21687ae69fa0a24aef46902bf11b9f97693a66929474ce0e85892c6c751849d3361eeb)))
(b 81
(b 108
(k 0xa337c6d273f411a753990e51a2255c3cb738c2de2b0b)
(b 114
(k 0xe69536c3ad4a439435592c93083aac874ce5a1fd054550f41dd68d)
(k 0x1d4db2d48b23c8309d77a1ebf2dc9301fe370f77a5640a628b9c66ba8c24d666b852926ef35c9d879c635ce35586bc6d3342d2b45d0738d46c5)))
(b 93
(k 0x3bd0f4551755d053f50742c2c2ef66a1692afc4fd0f66837d851b23d624e88dbbd3f92bac10e5d41cb9ac8bf2890f42c8740acc505de0836693e4997eef2c4d7a78a0bbd3f51a6311)
(k 0x65accc541cd74fcab23cbb2c4162752e48b96a1609a8d41cab5b4cb274b6ab2a8ad29fc95d619aa31cc4fd2eb12ac9338cbb59858ae4cb09da79d69594685b34bb88a24bf))))
(b 152
(b 158
(b 100
(k 0x753992e4ea84952b4c5224879fc46d2b4ce7e8f)
(k 0x1138da1e4592647aec3bc8f4b96ead1cc4fd6ecd32410f279fd761fd92939069f87f5b85f47c8f4b8a9c3c8f41cb73f51b4cce6a113f43c9d23d2e3393f0fc509124ec3c8f3996eb1))
(b 165
(k 0xa6a86a9c9d4b4b450d42ef049bbd4258a2a29b114563e5dc6d17)
(b 179
(k 0x3ea76eac2acc9508dd3d3a9ca8305)
(b 186
(b 178
(k 0x11b14dae8de8da8489314c1a768daeeb1075325625348d4b93e26a75224955199753)
(k 0xb715da0c9cf528d2140d5308f8392e40d465b99b3f047d060a1cc8b13f29a8c9724d4266827a8c9724454e0e7358c6d33))
(k 0x27ea332533106398c221eb13250e458d75c8de0eaa54d42c61e3f9deb3a98ad1f44d0fa599d6833b028a84c25c95a034bbd66874489a15a44acc950de3eaa6cb142568fb35454eb2d)))))
(b 112
(b 87
(k 0xad2eca11254b4a19aa0a9c902659f46125441c5d2e6b2349024a9971f1254ad769f89e8f8fe5084e93d012ad3f2047f9abac32e724ac448d9dea9a2e9592b49daef9)
(b 108
k0
(b 99
(k 0x11522a0fa9d28a6a0fa458fe613ad4a889f222b211349d3e54105526cd51a490ea8aa0a4e9f269)
(b 105
(k 0x2174b22a6b892b5c874fc813a875c6d0547d3b2b54c2760a929f32107c9d64a043129f4bf44d1a358c335)
(k 0x8d11b2966a4e9f49127ca90b91d53a1398fa74a52a4a345cfa9ab350305fa74d72a51754d9a3349d90a7e95)))))
(k 0x42e765d9f4950c555c4477a4ef923d1f2fc3e61e17e8328c73779166db340d27d9da3e5c827c2c751cc8f5f8a89a4517c85cafcab17622a1))))))
(b 173
(b 157
(b 116
(k 0x2aeef3ad0b35c3491e698ef525035692a66a226bcbcb1094e26461636785a2ee3)
(b 179
(k 0x51da71b45c4a5418d9dea8b5ce348c4fcd338ccb8da2e9386269e8745e4703)
(b 158
(k 0x4991f635698ea51299f9decd2c50b)
(b 109
(k 0x1df0b4fca52ece321c10f4f8d9fa8ba16939c69789fbbd2732e8303)
(k 0x35e5eef0cd94846ab5418194a28e97dad575ccb99a6a0d3daf1b0e38aa1653ce334e060d2d345d0b3bd9a234a551c38d8b031c70b0e36da5ecd2c4fb3b)))))
(b 152
(k 0x2371f4fcef2e429e9fa1c3ad04b977a3f031a6939fe9fa265b9d68aa96919fa14f91a52872e5270b99da23515bd153addecd14f88a823e8ea5ca3e2a25c96f277c9fad7)
(b 112
(b 158
(k 0x2fc7f50c55292c4bb0b18da266d9decd04eb34979fa761839fa8e3658c7d0b)
(b 165
(k 0x9d22424a06a088da4e44b4e5214a3445103c4a827508d69877c44652c97650a941af2177a6228cab295a62ed1f42c6b90e9497285b353a69)
(k 0x8b11b445a67eb34234ff2948b69c7cc742c22c8321da685afc454a542cc74a47d4fd0d9da0625f03889ae49d0b45d3f22ed703b9c5495099e56cbd7eef)))
(b 132
(b 146
k0
(b 154
(k 0x65bb97245a7688c6c242f981a2a88a945ca3ec72cc1a5698f8a0c7e4e59a5e25e9da962222572cd08b43a0293897c0d2977a86918a121c8358d4352ca52749548cb123d72bf)
(k 0x97c44b96698e92c6c2965e59823e176f4fd2753d7e88894cfd2766bbd01)))
(k 0x19aeb3f4ef4a47187eb8cef236eb6684dd6f5cdded70bf2455d4853977c2d4747e2e8aa750323e6da025f9fa0a39fc6cbf49d2912b4b94715325d67fa16d9)))))
(b 179
(b 101
(b 177
(k 0x97964992dd0124699c7ceb1de999422cc2d1b0f591a664a9de569424fe8e266fd3bca19883fa54274ef519f4ad8d83e6471b4cd3f3accb3a46fa669fa164ebbcb2cd)
(b 157
(k 0xf92b4d30ad69c2d372fd290c2518e25690b46d3151df2cd0ad30877b14ad20d1ba78ad3151741d0b518ad46d3334d3f1fe4703)
(k 0x29eef4d4335f27fa667e984102ad9a899cd4cd1352cab5852ecc2b70f99a838eea80d758515a11f43c6d0f49d9a6ba165ba52f9284c2d31a66696e34c252976996ea8b34b20ef8b9becd314fa9d)))
(b 126
(b 125
(k 0x3d52b45cff24c44b4d2308336cb74fcd3779eb0d40c09fb6d3d123e9264e885a261ae9)
(b 113
(k 0x832fc778fedf09d7c92ab7236779fe7a89d255f2d30957ca7e12e87d3dde9891ee9)
(b 95
(k 0x4352511421aef9a9f57537d03284cf02d4e96e309422a89aa6a6a67be49f9be81a1a7c99eb32ba3e5a6c282e9f61a95)
(k 0x37d851be599d6891457aa1675854636df45df29d0ef3e93a598aaa2c34166893e5294e8ef2dcf537cf924cfa679233511b7c92277aa207fa7a1eef858b325606e9))))
(b 146
(k 0x5bbe5451f3354950b5046796e69a64cb0ef67840d16518b4911f535568ba4a8cf27cb1245034c877aed96e9)
(b 116
(k 0x99599f30d2e4329424aadc2b5de81a7e2b5724cba4495de7496e8093371a063e4cf2cd32152ad2549d284672448f1dd72d3)
(k 0x53ceb14f7796e65a46e95151b43d013f4e34ac7c9221f2895153f574916f9968b85d32cb32e489254ad10269877a8c8953d075c8b16585c95b6d27d254fe468774c0d0d)))))
(b 125
(b 158
(k 0x16ea510d8d9623fcfd42d1f4056e87b34c7)
(b 157
(k 0x13b091a64cd6fc0ccf4550731c2ed328799ed71123e88793eef669626b91f0b)
(k 0x10f64c0cd712a9ca9286966ff41c19a3a93244a9e9696f036fa2e1768ba16cd86bbd1f4048b859cbc994d52347d011016cca59a0cda6b7cb72529da5a8fb647d81822c99a4c0c6f96e7d4b5aef5)))
(b 191
(b 101
(k 0xf904ecadf24aadd031fc293337f9157ca3e87a0eae9ea9ab7c778a4ab5351c69d7c92ad310b55ccd77a024b5617c866bacd37fc340facd859327aa1a75885a2f894c5612171b38df2e9236749ead9)
(b 89
(b 157
(k 0x9f4a95a3ec2cf535c3be163bd0b55d276ba363bcd749d3145d9a71be44bd0f6b93343d5d859c68ba4654d4934d774fd3b48c993e63703)
(k 0x22ad95fc048aa9271bfd070cd86a4a8aa6aef04cc95126cbd4335fe6cbac335de9a9128693a71854e36cd38cbf35da66d90d1a4d34d499225173bc859deabb5d6ef9))
(b 113
(k 0xf544c95353649545493a6a9588bbbd2738d1b69be4eb10b9697e87932759ea0cd77c2d2345df2e9)
(k 0x45dae6698ef93641d29182ca322a6a3ba1a7d0749f49d7c9fe86b3c669d26996e0aa9a6ca1a95))))
(b 113
(b 197
(k 0x455165f912e919ad9284c721687a3e96a8e71a36f9)
(b 203
(k 0xf90ea809de18ea8c5d0b7ca2ad3035cd2757ca92489667eb7c45da67fb642fd492ce067e93212377b5d0b51d512cdf2e9)
(b 215
(k 0x22e7fb4cf53f4893bc206f5599fedf254eb1173d6066fa46859d6d91334a98e6ca2a56837bbc892b4eb2ccb13661645c8b1e489265492ce06e9)
(k 0x335f2a3a7a63a3e81c5d0b0b780a8a719fe4a94a59a3e8aa16778544d281c5d0b46df2d33ac5450322e2e8a9fa59a3e1fc8b2dd1f3ad9adf103719d68fa16d9))))
(b 197
(b 95
(k 0x1d70d3e4910ef86a027e9019e922cd2027cb1c435d6679df153a41faa18a9de0cad37c841bbd072248f34cf9295d30b)
(b 63
(k 0x1ae85be4eb364f50e93ed64a1434b31f27496e2c2e9568f96998a811d275a7e8a9ae809b341)
(k 0x235d25d9f48323c7134c23493749be699023a8d6ad1595061aa10bb2b4cd749a6389420fae937cd33e63679)))
(k 0x404ef06b965f27fa028da16b740c435de8086bc3d2742df2a3a628db4c5ba02819fed911575a1e246d7235f28dac2869660faef35d47454195de91a2ab09665946e16e9))))))))⟩,
⟨(b 157
(b 171
(b 188
(b 121
(k 0x79a2c7f34426c8d55a8297897a448725586549baa7)
(k 0x559f60a5499236d7493916539463692268855af4cb3ecf43167a8292a09153cf426cea3fcbd866496a0cac31f539324b554cb43ea5a3094e1275da45167c9365a992ad))
(b 184
(b 102
(k 0x1aeaf08d518da4ab0c9db1c7d07d78965518b6938b28fa96d04db4398ea90c55198e55855aedb65896a91)
(k 0x244c5055916736298e6195e5b9933b0bd4498a35c915692a08744ac4d754cb45b9224a97a35c932455a57c442ad5e5e98ef9))
(b 196
(k 0x444ad29c8f0fa888b10b548912a71f4c587b2c4bd6275a22222a9324ad2bc4bcc961952c72d54f07)
(k 0xbb4042ad526395a6497b0f30c53ab656aa69e98e1770593c1c25d5b939c664a62153314b4b5324d187bf4d7))))
(b 146
(b 184
(k 0x1527d0a36192a5d95e63a9c4c9865788b28d11264af27d7a388935d936cf32416ea91b895aed2236a96444a751936116b728d92ad)
(b 188
(k 0x68a1e579f282996a703ea348f5192ebd146ad2a4c907cd4e1e7994e68ac4bb)
(k 0x57a0d9e53c3c55ccd3fa4ea584c9b55ab71075790f4151136b24d10a77a99e0a390b3cb72c4ad3260216e9533cad3248b4ac28d5a61a4a58a9e0f33)))
(b 126
(k 0xdb4750575a132b4cc2254624b214c4b7999f30149c759564a4cf22662659f30f46471854c3d274cd053e92743cbd7c9d6fd)
(b 121
(b 105
(b 196
(k 0x23d1b4a50f236ff474a4c241328f539d62de9307)
(k 0x8b47c14ff42429c9f6d946479925bc1c64a3280891bf5f254a13291394067e799fa8ea328489d2ad3713a7c9335b3cd490f957b2e361366b29c832a4b732499838266930738cf3406473d))
(b 129
(k 0x11ea336d070fa538feab2dcf92d40fab79493e4796a51af47c91b41d054650947a6e23d0542507759e6af1214e97a2669729d0726c6b5790f3fd0941c9b559490973e91f333cce33e56a99)
(k 0x55bf50743c274ab4ca0a54a9c266027ea32839a279a54eb0147079eb0d234a4919466d992995397af9)))
(k 0x4065b1b18b1141c32d4e4aa0e689628897a11b5da442ddfa83a1ea922283af4fb1920a88986cf)))))
(b 162
(b 181
(b 103
(b 171
(k 0x7d68a7e889928ea5b2314f9786ec8e2257a3eaca8227b1d1f54168c6ceb)
(k 0x9d8fbdd414bd2344cdd24698a7a8da26519627b858c6d0f34632950c54e8fa3451d274584eb139884dcb5414bc9d21cdd3463263a845382214a4a26d3a30942274c92de32ad))
(b 95
(k 0xc708d638fa8dbe5251945e98e8d9ee9544c296f729d6e8d96268b841f323399ae50ccd5b9c21133fadc9b29cc9639a2a116a89a367189d31c9b64a1ead)
(b 183
(b 99
(k 0x9698ec92dcdd21ce303e7068d51839ac5931b3442df2d3a90ea09a28fbdc63a3e6ea7f230c94daae669af13)
(k 0x9fc4d4b3dcd109d63976589a31b48c2c636919a28995abd1922c636a5a267b96e599a2af))
(b 175
(k 0x44d4ee135ccd12b6496e68897cad1392a86a12f503)
(b 199
(k 0x59b8431cb2ad2c4d10eabd3e49192a81858cbd1d5693a68abc8796e68a3653875b1d1d57a2625af94c53f345032dcea29cc558426d9263a425a96e68be52544d3aa1)
(k 0x16270abc95075cad5ead09d9596e63a06758f170897a74b121cc72ddf2a1))))))
(b 146
(b 184
(k 0x2e691952bb14e7a8a62b4a12a526a5adc9b44c5e9665b95a54936097a428994d019f952c30508fa631badcb353a8c2cd6e3b9361495997c772229b464a35691ec9)
(k 0x46418ea76197b132b543055d5a933854b959eab702f95ab723c9b9595e519627a9f2c9))
(b 171
(b 184
(b 125
(k 0x186916493654dbc64a5eb30755495a5796ae3)
(b 188
(k 0x30e5aa498e7c9a35b0bb3a95e639cc0897ccbca951916539a2aea1c2ed166e9868e896cbd67598674fd462ecc331caf2cda29b)
(k 0x14ef13247326c88cf51d18e9c8fa4692a26cc9448a3325863c5414748713d9da3a969cd5331)))
(k 0x1fb114ed2f47c5499213963d64ad3252d096a24a1439ba5494e56c16470f2dd09))
(b 161
(b 184
(b 153
(k 0xa0acc2727580aa6a08c984a4289a851d21c21d6e8902fb24c64d90ec3)
(k 0x296ac91261a3a9d33d214f5092a444a7e3a85dd4c2a6724490e599874d5a53aa083a93a449cd1f21d971909d548888e6a93f52a899027c831cc69d1d43aa6c5f0b180a3a7321d421470144d1331))
(k 0x6196f3f32438543133dc4fc9d95b8cfd344519927eaa6a1a26192a99fc1927faca26baa42a5c65964099f0f))
(b 126
(k 0x8fa2270c8c59c252d04ca7b3f959ea7ea6239adccb25a9ea3a8ca0a2d48c95e67a7a56c14f916a5e95f1124e46e322698949659f239839a24992a5390e6928fa5696a4a95298d44c791a330f)
(b 186
(k 0xa708ea27099fa8cf748d6f16c7322cd12260a75bc05469f9a31b0cf3994e20a989f28ca745794f2351c3c414b526e46e3)
(k 0x285c267c4d05132e3344f94b44b65689895addc268c245b853abc9952ceb84a46415c67c9a22bcb5314a926c22d5e4da124c90ead0914e4f56496e4589b5190ea78dcf50f)))))))
(b 112
(b 187
(b 126
(b 95
(k 0x4062a95224ad1fa809ea7caac12a7cc3dfa7a9fed7013dfef78f9fae1)
(k 0x1092551933c234e17599e1c2fd3ddf25983ddf2372cd2aaf11f558d27ca3239a621f2fd6b82363e7cc662aa1119809e2389fa9e91556aa49f9ae6592b33d3146566459c289))
(b 146
(k 0x12b1b0c3519064082c9551254a9c0e2697e9c24aac4539f280a0a789193d50149543415078d9293c4c73e5faa1)
(b 121
(b 99
(k 0x13a70a9d2d1ee7ea0283a642b7011fe52f91477cbac3e5ea519c28aa4e5393e14e6328d13559153e5071cd331f)
(k 0x11f0631c63e3f9fae1274c3146418c24592a53b3c205563493a8aa128c9c22929d1ac5f1c48702fa0c878fb8532ad))
(k 0x11b1c473232988d6950e6cf10ee109fc66364463ea49fa87a8513))))
(b 192
(b 126
(k 0x4ca26598fe54bfd273f5050d74c96670a3f0907cabca965843aa4b544d569992f6ba0b0f132549e22b5ee5088ea35f284a0a6b9c315)
(b 146
(k 0xf946d052ed09454c907d82a4a12664be61e2ce128aab4e107c9fd1b4265ea5a2a2369cd0c5320d27425158280fa991ec937c92f0f42592a1)
(b 121
(k 0x89a54a31fc525f220313709929909e57a024f8fe13e53c1ce11fd8684b3c45a92709567597a8985597c9d385014cab487a3e6da66a5a4e4f902708fe274e184864be4eb4162aa1)
(k 0x679ace11c2449764e92a549fe8a9025e8ab2ccc3678e11024e9b6878fe634542b93a408fe7510f83aad427d))))
(b 126
(k 0x165032b4cf046ab4c25992a1fc8d255d6af1ee40a1e98a1243d566ba841e34d89a626ba12759ee9e9ea829b670a244f62a2022fc4d5638880ad5c299)
(b 146
(k 0x12f0a74695b0747c10f58a2443d4ea1254ad97bf50513d3e8e28299270889524e11f55a0faf54148d4bcfd29d431b)
(b 121
(b 99
(k 0x87a02c940d053ac8c9fa1d72f83cccf747c81a8e1c2a727c7f9992d2f9274563f13)
(k 0x11340c8d4c51946c9d0ab7a92a0591c5ff1370a64119458f25957a12524ab4548fb84456028fa4e87c4d32ad0812c98635840bfcfa849c224f1f29e26cf))
(k 0x43d4f07454e1204cb25419e892c4fa5994e4a843c1c736193a2cc64a262495644a0a7d1e50950bc4ad))))))
(b 171
k0
(b 107
(b 192
(b 126
(b 148
(k 0x1112651eff415154f51943c44672a4a4e94a7a8ca3a8280869b3c9335f8abe509)
(k 0x63be48a81ac6393a1ec74c87ba6d66970fd195328889b2646324df259956e33ac405c243d15265f29fa125590f7591ea3))
(b 121
(b 99
(k 0x29d0552529484d10d17ec7515071c75fa8aa641fe2a82bac878c919297ca4eb8aa4e8282662ac92368a9923fa1f2f4167223f395258122aeb1a251932348ff2930e42f9)
(b 105
(k 0xe30ff9485591c459ca3a1c2971851d27c8f3cbe42c852556973c90a479b6a70633fcb23c8649647955a2c22e664da1e6d88f51bac4848f319b65a9c64d890b84d723d161dd9299)
(b 129
(k 0xfe4195631be41fdfe8b10751906359565a9369944ceb07f87a66899b640546a720a8d87f7fa4280a12999ee28e5942533519c68f)
(k 0x2368f5240da6b25cba56ca34e63e5927c325fa8a9213250944c6b7f9b6e1))))
(k 0x15aff28413a7f22d761a2a11d4ab475924cbe4212bb9382862abb688679f27faecad29d096d91529cad64b9ce1041b0e1e8d84bbe4ad4150964976d7)))
(b 121
(b 99
(k 0x688ff1933ce1474555315b4cf9aa1270a9c3f9568e99e0ab193f51d454e66b8f73f5c29922aa4bac5961e8aa3a1ee636586dc7dd673a364049394edb54d4b0a3a9c6e52f9)
(b 129
(k 0x2a6c31fe84a2c611ac7f1536da4e8cbe40c68f619c20ea8f25c6b9fce11b4b2a7035a6ca76d87fa44711b52e0e29729d461ee89bfcfd43cfe99)
(k 0x7f8a4c3115468527fa52619644d14e26697334694a5fe7ca32e10d2047c1dd653cf4fd525051162399a3591ef99c9c21c2991c5090d2489564593264d25fead)))
(b 126
(k 0x59bf418d7a8893207f7e9cd0f44cf759a5c44d667b9f2a30cf599f27f95a8ea228fb8ceb03fcbd537ca3a4c9d6db)
(b 146
(k 0x13d255314646899253be4e108d3e592619c2a118651a36879f245b3cbb)
(k 0xa138519050ca5196dbe42ecff1fd153e64e398cf30cf9122539f293aedb62544952a8caec1a53a61a85a222a948d2a129c4fcde538be7cab592e7)))))
(b 121
(b 99
(k 0x1fc265b684a1e688fd44cdb39d093faaca3192878aa84838b5c9d15546369b63f93ec3)
(b 119
(k 0x8fa5c9d051cc51e899b63fa54244992349d4b88d44c8f2449d519b6cf)
(k 0x1ac0ba7f5596a4a8ab44cfd709641fcf936c8f344c9255561ce899b68f274378dac9568e2236db3f51328c7f70a642b51e289ba469fea9)))
(b 146
(k 0x929525daccb1142678910cf89c3c71285094fcf51224a9431b4b887c4d231134a9431b519f21ea913c4f93fda2c3)
(k 0x56aa430d12192a1224a92ecb136d0e67825596c32a51f4f450e1e8a91e55850b2d132ae3719186cf11b7eb8522f109d6d9926898a13ad1509f24c962122db23d86e7)))))))),
(b 102
(b 121
(b 119
(b 160
(k 0x12948d0343d2544c51e4697bcc206919189192a52296d128e1a9885454b55ce3254ed2f79c2c44d3397a5251a0a83a1eb7b7c27db628e6d244c64b8f691992518b7a7e6328e6609f2f2450927dcf17)
(b 100
(b 153
(k 0x8fbfd3f23e4d9424cc2422e89849fe72a06839d6809233321d0b36c20f6599a06e9)
(k 0x206752e4912848921c20da22790e3791781a270721286a2e7a9d2909d69190948d0e3ac5d2347524487226668f))
(b 148
(k 0xe2e104f48a460ff38d04a14c5c31743d21)
(b 124
(k 0xe938d0696490cb4861e47a0a819b4e110f95a6689a063294247a12405137090e7f1e687a4670a4447ce74cd1e0fa99659c2f5)
(b 130
(k 0x47d2b42c51dea788a59be94a5ef570a171341c7aa42e703fc0e2e87a168392333)
(k 0x10c50e16999ea91b2c20ede369ea20c9913250c242662ef507f86a421f5ea36b2c265ea16848602e73799e98a3e6697))))))
(b 95
(b 160
(k 0x10da094279c2c913d40b72343a0e9994689b7c0bf296da466494628c63998f62e5cf17)
(b 148
(k 0x48c1c0ff0b3445f559227491f290ad83a2687b94b9)
(k 0x10b50c871433344c55a16394632167ab2e669739c878242f530b749b89a6673873b2e1672b44949c2a310141d2347a628a86d1859611387a6ce74040faf58ba1b1f559e6c9)))
(b 91
(b 155
(k 0x43de71520e55a2a9da5e789a2919e687a0321)
(b 149
(k 0x345154fd0342ce912355a268f9a29f94683c3c45e0a83a5285843ab5d273912ef)
(k 0x2d4db28c6da1e749de1b71743cef3a6526f9e6a517420e755a95a47828ceab539c87778879d25d2152b344ad55c1487a2e81a0e7091ef1)))
(b 99
(b 113
(b 177
(k 0x39ca34cc8a8ff0f11f519163f912db0a3438da73a6662912ef14189828e47415c54d999df09)
(k 0x10f37d331be998f31536c4551768a66196df87851bcd170e5de6dd746da2a659be798659fca34561e7c8073598b994791b6134907ca2dea3f9b689))
(k 0x19733121689b623cda3bcd1458f21a31342c85b6cc5424e73faaca3))
(k 0x206134711647d234612b60a908ca40de247887c1cef455ba051bbca3311463290d3a51e28c8f21dde71455721e7312e27fa82649d2779c515075648ff2103f9461e74a5277c0d9610f8abcdcaa9)))))
(b 91
(b 119
(b 160
(k 0x1e72d48c7539d1706893db673946298988c2e14d5e6a2911525255756d40c5168288a52e174c2cdf)
(b 153
(k 0x28294a2f0b4fd1144d2b47cf537cf34b4f1324d1)
(k 0x10345c7d44c4863e73a3cf321e3c49533e427a9aa11f64c84f53544f1fcd147cc425b038785d6d9927a91f230445d333818a94b53f64885c853d1f52d44d0f285b63a4e73c5a307)))
(b 114
(k 0x409065592670b4491a2a0ea569430573a6609ead2147f08d294811fd06e934616ef24688929444ab48c4455ae18588141d0305d709564095a9ac2e42db)
(k 0x3c423dfe879e6a5099c5e061ba5d385e211ea51954148d07384ab2663eb5133548a938490a16812654645907194b1284e16894a55879a950f41d3315a54a22689e70b37ddec5)))
(b 101
(b 124
(k 0xd50b6359069921c790279acda42812d57473f83d63e6d4c916b522423cd58f89fb2ce136ce925cef0e130a7e79a06779aa4ba3cda0bb0f184ef3848f3fb0cad)
(k 0x23cc545a84073bbe12530cd335d820e1629bbc20ce736dde55912a15c838c2ccb06b14cf31d238a0d0d85bbc8f619fc2040f659999ea6aa84793a5721fd133d4db3549339c1b4b28f07f85bbd8697))
(b 96
(b 119
(k 0x204d143cc922691a9665a5ce12261b71748cf3818db48ccb386167f0f324a989e70b4093370a0e0753fa2683a0497b84f30715c8ba9f9c246c8e06a3)
(k 0x21e6d90a32ae45190f3cc7f40a0e07d68a0475395766589194c831028aa226aa5c8b22a3cd0f1d50274a0ea3103839031bd0f2ec7f17d02db5caa4c9))
(b 86
(b 119
(k 0x32642e743cef42d033d491885d0d23779e270a56649fc0bb2140a0e1e3213bce925e91a1e98a0e70c2e06a3)
(k 0x1fcef42d0f4ccd11e57651a8443de25188ab6c813c4d15d9e6a92643f868a053336ce73a4ef1de7983fbbd0f3ce162fc0d522668b36c79099c0e1a7f09fc35e277a8d42b9))
(b 156
(k 0x22e549ba40bbcdb1fcb10a94ce2a7f9d222aa93a41fd13174d5b60fea12a48145c8940cf577ae4c91ea0f586a3d3f4b892549b6c3)
(k 0x4f3550f36c7f25cbb224454ea43d155c9625daa4999fe649526a9b6c3)))))))
(b 152
(b 160
(b 126
(b 110
(k 0x2469f4fcf344c1f51154a262767d3e5427f10648c6b44475399ee8984cc767344c26b139fa0cfe99)
(k 0x4ca2252b14528446467f9f9f23798aa79e65684cbdc829327cc8d1321a56c453ebd0894ca227c98ab9))
(k 0xc2bd0fa4f96a25d72a1051bcd32c533ca914627c43d6a4fa64a3628fa459a206116a64bd294cb28d5a1a30f036a2a48ca5335e95a9f2e4c92b644a5c82a8d42c7))
(b 178
(b 121
(k 0x11f0c9568ca62c54152c53fb2d072463592e529d63e91209991b14a121d5327d52648c509b94a656a7312d83862af49b1f489399a2508ae7595aa3)
(b 161
(k 0x28cb941cc32d425ca35c841a5c9f24c7f32d7a075649f46128d6aa10d68a9266591f99b143e992489462a7111bc54cde30a2b1f39ac4d1)
(k 0x2c49721a2c89a96a7a419124a8fa4d99e73132569726783ad7a73628399ac6158854bac99184d1294cb2b4b12d53715)))
(b 130
(k 0x3ab951132c544247b9ce27cea47a2249933155090278af4e132c2128f44cc708328cc53f8753dc7f44d2f4d4c5739231550ae48482851e5eae4931848126c9931e2a51996ad)
(b 124
(k 0xbe913ebc4a9023cfee728e1263814b3f4592e8f1d4f90e79f9e67f8aae44551e4896aad06d839f237a2a799e23c4c322a528c299244a92263eb1)
(b 100
(k 0xc547cbd2b4b12d47d30c914a45ca2a3e96a88a426199e589fef105762a0e4488faf4a13ace67095ac705e9fe2a6188b264eb47d8e0df1f6295b33)
(b 186
(k 0x78af4912e428572f531cc32b5111525c83ac5542569c24798709)
(k 0x132b90998998eff3c52d22d233dc19ab931d3123d324595a70c243dcb93f9e3113ac1ee9962850a65727584462f3f44c4b62688cbc6f3ad7b15)))))))
(b 157
(b 176
(b 82
(k 0x444b913e222834cca33e5de71af49b31ce111148d5251827d7a8b2d4b928dde688d124511559c2c517a08352bbcab24533386227c9a2bb)
(b 72
(b 91
(k 0x10f56a6433d32bd1deb930cb12ec2ece6314b933dde839c26196271c4462873a5cab5692a24307589864f936d1)
(k 0x2c44d94a5596a04fb2e82ad38d8e619729940c810ad779a287894be48b3469618aab71962bd))
(k 0x2e4ab28c81294cb048b3ccd45af4b130c33d7a799c238d623e996993e4bb17a5d936d10bd54862bbcb938cab4598658825d8ead2c4a30fabd4c97631cbd7c873a0e65ab4ab2c49b68a2511)))
(b 156
(b 182
(k 0x22cbd24c7f2949b27cc52c4c30e380a642a60e62932719626483fc153336d7b2d17261992f9)
(k 0x1168c9224ca43071495c98e629ba22cdd31cb9314e35484fd226d8fb0525cf538d7a2f532589f32330d2b14b1f592969f23f9162b4bd30d23049d5d32b1415c701))
(b 126
(k 0x49cec9728c889460bd82cecb932db7172764ce226e97255c3cf93cc828a92f4dd2acb98b8a52a51728d33889f2ef)
(b 121
(k 0x5591651c150130c99a4655a65173e44ae0a8b83fa66663bd574ed0f3e646c52763494a65890912cb404dd4a532ad)
(k 0x31646ef1723e8875ececc328291856c3c15a8b489532326cc382cb42c4dd41522d10a95d962568a31fc7d2e57a2e4c52547d38448cab629b69aa0e999c2ad2c52311)))))
(b 162
(b 160
(b 176
(k 0x889fcad033a23235495a43b14c32e40a94449941b34733f98eb53442a473052ced0697ae7113f91644a2668aec9e96a548a96292a679126395a5c986a3)
(b 126
(k 0x17a87c15350bd51a266398a5d9729dc5c27edd5eacaa0824577059d85660abd2b4b5116b9968544ff0d4cc8c5498a4c9422a4a537496a65355a826a7ca1264a31f57a153234d57311)
(k 0x91932c52ecb9183629769aa865cc4421d3b91891b14bd30e5a31456a1b2330cb90bd2ed265ccbe2268c0c246c582a7668932c7)))
(b 130
(k 0x21647b1c28c9121e2a708e6c522485a6c932165093681aec2450b26cea5c92681ac4ad)
(b 154
(b 176
(k 0x51af511264cb31c4dae42a4cb8f9320cd41c44733fad4ad30c28a611ce3eb1)
(k 0x5c94b1509388bc4c70b9829112962a5e95a20a9da252d2658e47c0a9329d56a5894644c14931725497a49962308d69695b1166c8d03))
(b 178
(b 76
(k 0x2a6bb28cb10fe8aaf49931c6e82458a828fb033765a6594a858c52d49b2244dac4932963e19ebd314a12c4b542e220c53fb34a526c932c4894353323)
(k 0x2c48aa163792644812d62994de3e9d49344646a3184276a13359656d4d52c9945d1150e2a819434ec993acbb8584d8fb2d264c713296b350b0c55ca5a6788aaa4a127ca528c9966c46467f))
(k 0x11166a07233fcf12243c65639a7a8f94a8199b09122958f70c5a49364cc8cfe899d658843b147d44ceb4ac993ac5478895d251331e2a38a0691952909867a88a9cc953c46f2256256b250b)))))
(b 115
(k 0x36d96719568aa26f13bd230db38e3e77826542ef344e6414f1264ad2acfae726651a223f9166d8a9a6691c7dc6116e7445dea51171c9ba809ce1c7053764689897a2f234055b4ed13889d6cd)
(k 0x38dcea906f9990e388fa97121569de10ead2acef12ea53c5424094621f230998b9e288ccc48dceef34552c5123778ef32cdd4546dbc4a5444cd3faec2c66695a1e3f92e6894677b0cc9))))))⟩⟩,
⟨⟨(b 117
(b 154
(b 92
(k 0x7377c5d3f58d3b10e6489e54a669fcac5668238a62559f2428408575351d0e12db3d4e3b1b)
(k 0x4b5e643a36559de99a7e8b9cc2e6564390f3bd5639b242d91e438e61fcf90739ba3696bcd174ad3e21c853e51d4dbdc4fe3696a164c52d3dd374fca9ab31b79839aacf74ce2eb1))
(b 160
(k 0xa7a675d1fc1fd432707f7ea0e9397285ce414f1b68a4e8788ea665143d274f96adf0b596a7293a660533f86ea124ef9346a629d721ccc95cd1355c5c1fe26bc88f262899fcb92ad42113309fd6b3f)
(b 124
(b 175
(k 0x9b0a9e49d21450d0e558c23f875be53a428e2499a4b909fcad133f966a1153284a73f8ba4991e2d8a9284ab59875974352862a81)
(b 181
(k 0x3990275a3e3ccc4692acb908dde52a5cc748d9a2f923a4e8439e495475211f29d288d246cab4c5025d)
(b 184
(k 0x54d653b4c47cc9d1d05d499564e87c974694b50e3e8e25093140acc8510e288e67092637902282f39897291)
(k 0x27f134cd2747c49922714748b8fe9fa3e93a14284e290a72489218e91f5849142843cadf30f))))
(b 130
(b 108
(k 0x574a8dca24d8b6a09ec3da448513a48ae50b)
(k 0x22af72cd332864e8a1a1c732052a2990ab744c9123c0818aa1c8f44c9116cc6a722a8d9223fa66216531fe268b8f745d0b39a7c1b922398c6b19271fcb32149145e669b))
(b 112
(b 82
(k 0x50c247344c4fbdc29e7f33166299d61751d2f4531c4a293)
(b 109
(k 0x12aab028c753a7b1e4152412e8ce349f20d2b138a1c2e8be3e8a650a4c114e2499f24a81a6b298c6d15424ba81)
(k 0x27e2e8fc6c27ea70f05354e36859ee9994e0f347d2642962a9c6cf74cc6f3902d97a38a1e3e1ec8714d3e42c9c13e534a8bd348ca3e8a71f46714d020c2f31f4a717c812ac204a63ea7cbb15)))
(k 0x25ad73f55356d268b89399a169fa124fcdf24cfd1494fe83334750b054c2de69fd0c4a90e499424d85e9449b4895613ef324cab4fcdf5242ea6d663fd4ce70f))))))
(b 97
(b 187
(b 59
(k 0x474c2c252d45c2868b9ee7e710db3ac29474a990e759750bacc3416f9ebae12585894b5694e63a474a342c85b8cdb11e418b24a8e2d1aca2ee11276fa56a1a2e4dce156c8f50d178d9b6f9)
(b 71
(k 0xb2a84284f684a1c5d2147121a9e9c30b3025661a4292a8a959709633f52b50df2eb)
(k 0x4d4348536c6dbe4954f41dd0a21b1d21d0b3081de3a688fce28ba941c4611bc9a14a2e0618d9d7598690a2092a061499d7590fd891048545d2d0a49170887215f25d)))
(b 152
(b 160
(k 0x41dc3394fc27f5947c654544cadcc48da8689972b54f48da4e379ae3f9a2f94cc439331cd1e21e4b4ccfe669aea1)
(b 178
(k 0x1639fa6f5913b28d42b1a5654e6f5511d5166f3d)
(b 184
(k 0xa190a871c47b26e9f35c29cb52c63e6b8f34fd1ec90dd8fa2eb7a669ba9e4f9aea30c9a193651a6ed1)
(k 0x11f58c565e65bcfc612a5333e4a19e67e8879b9d699b44287578fa5623f5544d2b4f67e11f51a62a14f66656531554b73454d3364f09))))
(b 182
(b 113
(k 0x68a3c672c42d5c6649b67b08f6d94633a6ccd068a8c96999b6669367f)
(k 0x3f8f6492147111b95a2a93be4324c2519b63fad43d992398931ccfe7c8f90b139a3ec92a51331d4c8d9452159298a121fd3349e26dd))
(b 162
(b 184
(k 0x456625ad9c53722c1a564c52d4e473a9b2457662a2a9a9fc4c1f2c9b7a5a48a8a536128ecf427e9b2d5469c9a271a2a21b390f6498e6e3548455d7314f4b53e59359)
(k 0x15798c4cf70a3abab2b78ff2b082cfca92d4f9959fa85c5413f5caa63f8fa5a06196b253d4e4a92d6569d84ad6a9eaa72d85b8c1274932656a9a3a9694d42c919ea330f))
(b 177
(b 160
(k 0xaca8b274c427e4e7196a614cc15f8ec4e7e99e053d27e5149f93aa41ef675489fa8d6a498f782828a559339)
(k 0x1132b689a166893f2713f4adee999ba4e53385b8c5a68aa99f22ba4938c1baba718e6c6aa42927e93a9a85854c9e6f69087c49d666a165cce6b227f5957531192acce5bb1b))
(k 0x21cc91ed1309f338baa91dc3d93e71))))))
(b 112
(b 187
(b 83
(b 153
(k 0x9575942f91344ab2c28cc63f97446cda599c455b0251a4e85)
(k 0xb31350d08c388fecf2545f038acd462f92a3192655b342cd9e7c8734292a84a849e9f23e4f71351b44d45a093d8592a86884cf4f944dd6f3))
(b 85
(k 0x287096743f9862ea2ecf2541047e34a5a8b8521ccf450ed2f943429d960e23fd0d2d52a2ee1)
(b 93
(k 0x24b84f92cca12f42d9662490e0a6e1369521e6e13f944709967c9593e4ba61)
(k 0x1e6709fccf4349aa5049c254a69077499fe349525d0f341a921c27b20d42869f26d0391b44d52986228ee318d23d8ba02a958d2b3058a7d661fce136cb13354a3f43a2e04d2671))))
(b 177
(b 160
(k 0xd793d253f3851b42c1fdb651b35330be3f93e49e1651c4c999ae549469f893b5d1322699cfcfea1)
(k 0x2272727d5f11393c7d1722e89cfc6f9461132d9847dae90a4084ab248520444d028b9c6d21be81565052867251527204668fb392848509539942388fa42d7455d5b799ae68a8d531b))
(b 207
(b 67
(b 181
(k 0xba9308795c158320c812846359c6e8f650a3a7c9a2df)
(k 0x324df3bd3f4cc8b9be36a670936c4392624ca1849023e9b61261d1f5feb32568b9b61593fcacdf47533878899fd33285df5d21e8b94227e2627c8720ca129ca5215bf27))
(b 57
(k 0x2a4529528527c14a851f852925de8ba16714548491554a169399289a044287f24d133ae12548faa1)
(k 0x849b465042658ba51552989f281069548ca538da3e87d2a5261be871f53e2568742cff5a54a710832494e4f9263e90250917324a109fa99428e9ba2eb7d059c850a144932c9f1747d21d5239)))
(b 217
(b 67
(k 0x286f333c439e658943191f55511995c1446de6549065395643962c938423f1b799de93a6685c4c14289a94fe5390620c95294b14388abcc5f43c79a1e7f49839a825121cdd4cd3edf)
(b 47
(k 0x92932a47b2946d3841fde6248f6708da3ea543cd66262a528c9324a168b9c40ff136f9e67caf417b1543dbe82a268b85e9a552a1)
(k 0x4f9e4345e6a91b43c94a3e8e65593ebd21421dbe49a2e859c41b47f2990a3c952a1)))
(b 227
(b 67
(k 0x10d1b33d3111598bcc50d56799d705214286569fa4e589c2c928a848fe879194dccd2c64e21cf74ce2adf)
(k 0x799594305050c3e56c90a15582367dacd55194f5319596246d1579aa48788dd8d3756cef4cd465095b4de4e58ca1514c1cdd3b4ce2adf))
(k 0x2269f24c89a626e99e829fd1521e38ab236a4e3fa128a852b34a14560a89cac24ca91c5091fd6687ab24162af3))))))
(b 102
(b 187
(b 85
(k 0xf9102a49f267c7c28e922ec243ad49649466d8ba8e99f6143408f64dbe3696a2ee1)
(b 73
(k 0x26709385151fd2742d0287a2ea327a599c2508c27cb24479225093e565c2849f2db)
(k 0x30c249a6787aa50e23f85a529263d9460e2a33250267acc1e64d52952133479c2899fc3e4e1128f9384ff1e952a34081c49a67d2513385225d)))
(b 177
(b 148
(k 0x13fadc6c77a2685c9d2b57d170b577a168bccc549024794642a2f1f)
(k 0x51acc999fc8538421672d10ba899425995299cfc899a258847d1e6d13f43902b33cd922b33f51d572a53323e54893414ad471b))
(b 207
(k 0x49dbe95a665d47c324ef2e9e69993e8faa45aa2e87a673f04d7785d2e43073f95a262d666859354624edf295152cd930922e84a2a879de9984098c87214a52e4f96fb445cade8fae6a1a7699aa6db)
(b 217
(b 67
(k 0x16a5d144a127c64b74b921e4c63696a2af338423ec98d9fe3fa628aa66df)
(k 0x1b4a31fc5123628992509e41b6718f8fea905d79a1e3f9a27793e6d9c29102e9f546688d13f8e1429521bb1f3847996a70a165d489b639))
(b 227
(k 0x32442542a3344849c2999fc8549c87a2a8d858cc612df10964898a8e369ea1ef30c9939b650a2a998c979a3e599c212284b24d121e7f455be61)
(k 0x4898cb5454dd226779b6999fcb92263f859c6d0964a2af3))))))
(b 152
(b 82
(b 178
(k 0xf34dd1923250ab75d13f8ca6e6113d519e72142456d468488ad65099989326cb928c633aec749)
(k 0x44d02ff15b7fc5ceb2268bccc84a6656e2e7eb245bd4f5fd3744d5b51c9c26dfa89946848a4c4d3756d439384dbf4f344c9f90a2ed14344ce2e226a34ce7ea9a76a1a1aa794f4fd133e64eef))
(b 67
(k 0x2c7194cd3733d55126478932668996c8720c4cd1bb7a1e734fa7eef0915892a528d71bc5f4989fadf1b514ff49d334850916d1ec90734a8731c28309129c4d3e43d1346d1558c8745d36d1)
(k 0x1633bd1b2a50d2cd21424854fd2706f549221dd6642b241f51e073238ee479468214e3a23dd658d333bd0e4ad5b3bd1358d274cd0f07d26a85baa3)))
(b 92
(b 177
(b 184
(k 0x1bcbd2145b0ef5490a388fb39484142a9779ba3e902b313653d1d0875899b594c552e30adce4f3648248e240da6265ea7a1747190a2e21471474a14c53345d52a3)
(k 0x12b3241c2c9939fa4f6661c2599533f17d3389bbd211733ad029bab649e2649dde9da6623eab4ce2edb))
(b 184
(k 0x38c719364546164dc51309ea8c61549361ba711851d64d746490e8e8b1b85d721)
(k 0x4252144caea42849fa185154fd0955e56c91cc486c664875a8c873755326c6eb26570f1633fa420c25f4754748592e3)))
(k 0xb33dd2d4544fe264253f95a86c942c28e169b936117aebfe269db444d94627b2d4652b26d2185a2e27f2b4651d45c90cb4d17bb8c858e65a98a4f99212baee0d4954d470f))))))),
(b 153
(b 162
(b 154
(b 176
(k 0x4dcb53d1c4af48427cb1cbb04cb5448aa4216c8355d2f26ca359e5a7f)
(b 186
(k 0x1833f4e53d26c24e2aba8aca6cc19f9a32348409f63499465793e4396b2b0b54f6c71b)
(k 0x13f49cbc0999eaa3234ad262cd467b9fd1b10ec103fc8d3295a3651ad45665e40830d65ba5785295f238ea366091b24c612bc4fdee9792613f90e054956d4f919fc399364996248b053315)))
(b 160
(k 0x1fd3e5b9cc6320ca309991a36b7ad42653dc1a2e58c2f35b96aa2b1d0d1b97859f133d5052f28e68d0c60d3e471544c29e5e5a90624641a5e51d44a1a7b2d3f96e48d2f15754cfe53cb4b7426270b)
(b 184
(b 100
(k 0xe28137d131f424383505014093237d1348499405ae2662a85a9cada7eb7ac644c4f3251d37dae33a2a66a4c216ad6ea128ea0266a2a2d4511f4471c5329d0734c8e2979d656a162b63a42a26af)
(k 0x506269b10b5892605f59a6509214b16088aae6b1a4c58e2ab13ddbe2835b58d5789adc4e96e1bc5251d6eacd2624d5d5bc2dd669cd8d098f8759bb492745bd264dc762ac9))
(b 130
(k 0x2a73f1471314e43bfc4fdee9193612b1d64ac63ad431d72b48d024d49b0b1cacfe9fa4721306b1962a1b047b9469193613673b1b7d3315)
(b 124
(k 0x27f2f4ad394f5375ed8754d6f3dcb737cfd2c64e451cfe3f094b40b756cddfa978b7ac6a7959ee9188fb7d1d29ceb26c8ecae7f15)
(b 112
(k 0x75a8e167fc851347d393dcdf0991fe569e87f2058250dbf150f78aa6e454099af98e2b2195a029da273f)
(k 0x57a1290cad532ba90a124ea3e57c4d433dd23159487067587f485ee2d4991549b91850b7521154af204ad425bf15)))))))
(b 152
(b 160
(b 196
(k 0xd1abadc914bc3456e4792629e688ff0d49d595bd1d4bd3f4249257d6f4552f244bf79113318e64998b6305ba651d86a6a42a2a89a12a1)
(k 0x11b545274fc4fa7e979a211f07434d14bd0a49d1b073839473f58c6896e3faba4ea1b394c91b5550728d1384ca457cd14be868ba76b1a3715))
(b 169
(b 130
(b 95
(k 0x5bc846d35d1343441984a73044adef150c19ca1a848518e6b71414f5495846a528a2acaba7f9096f5955d565152ccc333)
(k 0x27c9b999e4574a2a5254ad2148722694ab6518a9c867a95a9214e852549f0c23fa6ca399a2a81))
(b 112
(k 0x2273322625a7d1b1cc8717c4dd328da7643a4ed7)
(k 0x22694cbd27456363f897a43134d5195253d46d154ae7e11f133ac6f12f8da12a71139faa2849d67f151485092e90a52a9aaf99a8c2de8f7ea3684a2a1cc8f21e7e28daec9)))
(b 164
(k 0xa38f98c8705f5ba66992671d11f5ba3623a4c9fc8f46e7e1824ea529a8c29946da315)
(k 0x50e369384fe36a350c735be3e3f99a8a82dd0651c7c8f44c9b345431fe670902bdd653a534f3fa2a0b7bad5f4d90e5b93b331d61333fa6cb750d326490f1568bf50d))))
(b 117
(b 95
(b 160
(k 0xe7152152738d3f0734f95649acc29ca649a4494a6a8aa169ea7e8489cc351324e667f)
(b 154
(k 0x34cce429314cb14053f42c26c8642826e67811fce62d922f704d8f5ee49858ccd0a42c194e46139922ff)
(b 112
(k 0x99bfc873dd27133575277f96c1ed3e3fce6498ceb30512a8953fcfd398ba0b65d40c5424dfe80a860bf470b4857ba267f)
(k 0x9b8a839a7d1b2c5ee53a7e86a2683a123f48546d2b44c3149b186667f7f9d6d1))))
(b 83
(k 0x7f2cc6d1741c6350a87e9df1538cba68d64911397e86d4cc91099a9cab64e05fe2fb2942dde0b4872ac9371a143f4eb68875a849f5b84ce032b45459a7e8abad924bddf09)
(k 0x917f926509c52d46c126fd8da7e9390d77c744cdd60fefd95a2e77a17090849e49164853b250a4787e975092142166a8ea7e84bbcfeaf)))
(b 112
(b 187
(b 169
(b 95
(k 0x1022a92a428be21cda6327c574da519662a9c4a99ee95a164dcfd59d5b5cd2b99a267f)
(k 0x1fcc29527c1fd2a389264295aaf0c22e8aa848554295a7590e0ff0b504eb38a94174851b9463685b28caa59851c7d0b27cb33883f5d73317c8756cd710b0b44cfe81))
(k 0x23f1b1a23fc4d070774090a5193e4382ec54fe4183fc551f27d134cbdc2df1b454c613333455a20529dc99a7cccd7344fefd))
(b 124
(k 0x5c5092bc57c055d1496594a1fd5e6ebfc9d2de3fa720617fd756f99a4e272ff49e3e2b62a6bcd43fe363fa0e77a4e759fa809af0d)
(b 180
(k 0x28f3946d0136d274249aa1a3f9fa5fd5f2647f3453f7f88b9ff412bd1b80a3a75ccc9c9ee9384e53335575174fdfe75a131f101999de2ee4e8f81fe4e809468fbfe6a84a570b)
(k 0xef544a4aa2ff3f52d4553925709))))
(b 107
(b 82
(b 160
(k 0x27e5aa5264c352f4253d)
(k 0x11d085898accfc8599bfd0b40499a2e95a03091fe758fd849ae42a02c908bccdfe9fa4613739937597b8176b3517eb8c4dd2b5be1625f334ad134f4538b90b13a99a65ee4a602db))
(b 124
(k 0x29cfd048a9e56429c649956518deff41d0949cf73bceb4541af1338d2f25e55a15fe8ea1238dfa83846e3e6f17d153f5d721)
(b 100
(k 0x13345e26959329ebfcf73ac3ad1e9b38cef11b4ca2a84839c5c811c4857f91777ad485a668384ccfd1d215331c49f7b9b6052992b4319326d1a4a5214368269986f56a2e4c9c5ff21)
(k 0xb54345a84da9cb527cf72ecef4052238b6d271364c8de08590a64834ad6ae3))))
(b 102
(b 187
(k 0x11f0918d92b44d1f42d4a51830b450b49d1b11721422a34c885a3edb46c8db252711f8da4e68a261a32b4d45d4547f99a8d02ff41c2df2f53d15648b7c6c7f103150993f92242ccda2fd)
(b 177
(k 0x99a650b46c0c3332cd1b8996a0e299205462668514449175591c592ff10a99a4e85851cbe85c4cfe59946ef)
(k 0x2671346cfd1339a81fe27634ada29ea365a85acf5134cc616dbfc282b1cce269ea2aef)))
(b 97
(k 0x25285a66e346d1d1394b5593451b71bf52741c99c044ca26998e264bbc44cb5779ee90a0207f8abdc713f50114607f66bbce339a3e6dad5324dc5ceb)
(k 0x1330851fd2f99ab266a02e328d3f49d1b1c611b38c4d461b72f485273f81c5ba409f41baa542ab2569666164bfceb1463f9c6ef))))))))
(b 162
(b 154
(k 0x51cacef07d33693234ec5750696a1a25b0d525470b1834c52b48e2a4fd634153b46e3e1c4251352d4fd1b434a99ea4c48e5e0e6b5162a985926648b1a6d1b2a53f2d5058f92d5251b2a62a9d)
(b 160
(b 176
(k 0x53d653d4bcabc4d2323a9eaba89a6a86889d9d3d4665a7f)
(b 181
(k 0x4ecc5490fd64c6d0f26230896cbe6a4bd3aa4d0c2847f136924e8c323)
(b 146
(k 0x274b34353527c5194f134f4c92b68b8a1b26469e9fa1831dde5432865e25ab1d054946d430a3bccfd3d89a4ca4ac612696aa37958e467ea6a8b9630a151cfd454f52d89a767f)
(k 0xb6b537cb72cd3d0b1d0626a1a469d9be13589a476328e7a7f))))
(b 184
(b 100
(k 0x43aa457549199428593d455319aa1aa719228379525ae4897a66aa223e339ea2a54913509be9314267a32a49ae86a169d)
(k 0x4c42834947d391c491499624796a53a7a0929d4f54917cb52c62ac916ca18c1963156fa5e126b32749929d9285a26b7))
(b 178
(k 0x15d246aca871542d194d45750b4ea3a7f8ae9ff63414618aa5b311638aa1617a2fd8d0b2deba099b1c550b54d439a96b3d)
(k 0x35d2b2266badd5347c8fa6286a7a7eb253b37c4ae924ea5e9e96a58cdf56d4945d375b9fa163a4cdd2d4bd1f4fc4ea929fcad2364c550b)))))
(b 152
(b 160
(k 0x23c9eabb494d55b44c9d27293c34a1098cbec62bf07a1a3691c544f55f465fe13f4f17cb51fe1b331272753e9f96e21b2344cfecd)
(b 169
(k 0x46c43e6295a6e938c28da323f51ba4ca48da7a87ac23093f46e931543444cc943d374349f17d2621f315253f5b96a2273f43cff33)
(k 0x11543cc94f47f335332dd0715d058cc6c71528416f31ad9423fcce1e47bf50d)))
(b 112
(k 0x4fd154994699cad1b4350b44c50a0a4ce2664a7a27a7f56ca109e9fe5e4fabe9fc4ccd9a81470ba4aa46bb2505266a13344f8be85c4e1aef)
(b 177
(b 160
(k 0x5acfc43334c91338bc4c66a266b99239896ad6667f10bbf946a7ab69f992a717f91a4e898a4c8d27284272712867e93c4dae59d3f2a53d38e6693)
(k 0xff2f2a66639854ce729097d9ed29ea633349bf4eb28d27))
(k 0x18ec6d72d4c9064c54b57e8a39fe268ca75334f4e3))))))⟩,
⟨(b 117
(b 91
(b 221
(b 109
(k 0x779a409b41a4912e13d4812550b1d437c9a45a22b4a3aa286977aa42827726887d04ef2fa644ddc6919b6a09554c4954dd1f4861e0671bd52c550481045dd4a69541e4efb)
(b 159
(k 0x42e42db44d2358d3f1156da12c95147da766da0e8989fc94e9485495850791c3c444be9fa0e6294eef)
(k 0x9a8f9c24a864a1efb2a4efb098a34912511beb4992449a6849c67e891cfdde90c94939c68d92e9f809aa97d9cc99224b9204d3879c222afb38d921ccc92241345fa79faa941ddf11)))
(b 179
(b 188
(k 0x68c551b4fc7da7ec917d9eaea769d22e64aaec3c5caba9296a45a168ebbc18aef39992339a61157daa551574e94581cdbf633ec934dd1d42da333)
(b 210
(k 0x515374fcdf384fd11670a8b1b0a0cfccb7bb24384fe549933327e27b337da0e8a93285c3c5161e8aa7aef)
(b 78
(k 0x18ae33fc97bbd5d0dfa08d2749fa44a531b236648c227937689d333137999c6316833f)
(k 0xa0cfced3a48aa8aa0bec3490236aa499972a19be7e9de8da169494156489474ed3bcfd42c2e68a8e9fa34beef64b145475da5c862a2c8ea8a7fd04fd1497fa8a39c3cef54a5261))))
(b 130
(b 167
(k 0x99d151d48409b27484353ccf4107bdcceaa7ea82899dd1513d93a2a8791599a3e90a3b4f2c29fa4205c9364e909e56317d514fc3d9ea1e8ea2b23)
(k 0x1612e44ca4a11e795c967593b442eaa74823cf3175c996979bf290797ba46a4840d5545247254f51532cb38b961314b30a525254a76fd046fa7e99a4271a2a4250713ddb1d))
(b 207
(k 0x3bb241dd3230a5c9f23c8b1c6a78731d5323e9924597c36e527da3b070e18e85a3a99677a527da9cc5145caa1e6daaa116e11d4ffa0ae2ac95536d4111b45992909dea2b863ab3)
(b 186
(k 0x21edf25cc92660978ac75b6b1a53170c97ba46266f7326826f8b33263b3f4842832387a668ea4e246a7a5e2afb)
(b 200
(k 0x133252e4599fe3485f4f4a74c88b9cddb412c2aea4a5ca167fca4385663c952949fe1de9748ddb1d)
(k 0x14ec923c6722d3338cc53bc384df3aa4627b3349d3154541243457d833914a913c7f04d709525f254770a62f8fa4a84a99c53269ce3ab3)))))))
(b 103
(b 70
(b 116
(k 0x18b3336cb103ac3d36719b6399091cce2970733ece291a4cef08bccdc6689f6a7a5e9382f98b0f919b6859de8b)
(b 96
(k 0x22ce311b91a26699c7651be71a6691a0e6d93346cdf36d17491a64fa4e83a9e282459ce66929fa34dc73b26608b99aa669c5d0b87a7e7e82e6d3a0ccc932c5c683c4421689a463b7da0e499aed1)
(k 0x1deab2368b9faa1a4693a7e779ccd102fa5ce614526899b69984745a94b1)))
(b 98
(k 0x878fcbe29a2cd724c7f29c710c529cfe378be0c247134691a64097c6f45a6c10f2690cff4d8e33bd0f2f8e273)
(b 77
(k 0x1cc7f0e608677934ff36c732557e970951c57e8b06dc5cf20fed11bc73999c637c9736ce37f9654054137cd742d2301a9e69253a468fbee1e1a23fc5cf72ec6f38cd337d169b)
(k 0xff0f3bcbf0534f29b7d91ed10714b87a528be13b699f65f25c6f459563f845becd34d91ee3))))
(b 94
(b 116
(b 154
(k 0x9a79264611b4a129ea9a869d9de5f036d0612272357d9de3c9c43ee2e95)
(k 0x3dc0e67123c7afd1dc5f1093c932408ee42473344ef2f9b621efb4fcef36ce134ce267254504fb939419fa420799ec5db64aa027687ad04fb879de75))
(b 96
(k 0x166fd4a8a46d205090e3459a25395aed1f23fc4d29cda3e50219d2a0ec953e4ea490fd9e8ea45d2a718b94a5f2890ce9e9fa1e95a3a870ab4e32f8899d54e38d174a509055a68eb413d5f279)
(b 101
(k 0xad03da087fa9c713e493091d4514442908ba54c253a12ed05f184e6458ad1d50942df21d54e79)
(k 0xef899ac35b24fd25e7d9327e94e9314f2194e7c9929fac42464358d13878998d87ac95de47c676497c449323e4993462e2830f48cea254491c443df22fa653e1c51b345fa73))))
(b 109
(b 96
(b 77
(k 0x7936cfe458ce71b8422d323cbd4d1)
(k 0x132451845d1f4849123fa823e92a4b22c3ec8a2f9327c839bed2ae30d25091612a7f36c430d28b4c8fa9f2d23c868bf5f671a3aa4a1246c9922dc27a83d448fa264fd2251d3ed2a67))
(k 0x1dd324a9126712cbb1d4a7014cfe2fa64e67d9023e9a649a7c1a4ce3ca121e92a5a899099a8a12e336c951d516bf))
(b 124
(b 96
(k 0x3fa54a707f7da123c92c8b1dc5f0ed4a9f67c932e3068a04ab36837bec812acf25c932ad08b7d8d122cf5839c24cd1b2f9c6222e938cfd384fb4a88bc6df267)
(k 0x2548895a529163e8f29308b1fa9cb10e30773c8be67204ad4988b99c6f0fb9997c774592abf))
(b 79
(b 96
(k 0x1d30b37d234a5114746d3d4204d76f8f93162e9f94f4122e899137e9be9f9c66d89ec5e460a76da047f0741d89a6d0750ed0666fb)
(k 0x22cd724c8f02bab5f65886b3f50938d331ef3f0b99e9f31747926bf))
(b 88
(k 0x1e943091a48908bbee161b639c5e669dac6889968d84cb7d171d44f47a88bee4653a6c8ea161723d1b5f605f39a463d2040f4e24aa3c2e47a36bee2ebf)
(k 0x7350d1336d234cc4324c670676d8869d9fe8d9c67e8629cc6d17ca7256664845f314953e6469b))))))))
(b 125
(b 91
(b 93
(k 0x12e7fa9c3bcb743cc97d97294c44d1)
(k 0x2642368b3be925b906649642a2e33bd0f599a294a4a4c9f4a927692a3e6885caa4a7414e116d62ba62217cd312c351dc9b0ef39926719729995608a733dd3310cfec50de278b2b49523aa9d6689))
(b 96
(b 130
(k 0x266b3494b13242ce460be8b0aab33fc671ccb24a93e76c5c4b96291a669091737ce633bf4a9)
(b 124
(k 0x45e1efd1fc3f8da4ba0c67)
(b 94
(k 0x8b08bb4d6691a767510f53bf483)
(k 0x7ea24099864d3498d9d27d9127f27c2667f599fa4f94e41aa40b317398ea14934ce4e9226360e29390717505251be0bf174ee46b5a4a8da16a7c3c1a833a0c6f27ce209f8bb14b24accd528b))))
(b 101
(k 0x14e4b96e68ca4a12cc7d0495b9423f83991769124bb24ca71fc6759a2414e83648999f51f5ba16ed08369a3e5982ba0cd3459a2a9)
(k 0x39a7c9329c0d3a0a2c9362aa4b11fa5c8fd5892a970734bb441329750b2424d76699064492a45966b7))))
(b 91
(k 0x8f164bb154b10d462ba4750e9628ea1f63fb1566e111e628a6698de0d345b14bb59a240f2fb8288a1f65f41c833162a69888a0cc574ab47b9c28f912112d1749be16f117d96695)
(b 116
(b 132
(k 0xeeb72cc0717199d525b94256a2ca723c79)
(b 167
(k 0x7145ce4b725c4b902459b45b9364bacc9508b748ea5992e25c8b4a984599da2caa41a27c895425388a999d21453a98a82b455a3896679)
(k 0x13353a8c8b43cc92dc952cca90797695a4a868c54f91f2970beb32a4954086492e68c8dae0c533a8c8336c977090914e569e53338cff19d1f17)))
(b 96
(b 103
(k 0xeaa3224418ea1337d90cb27f25ce306a7181aa9cea8b071114e9458de4c838da68b28c591d56667)
(b 109
(k 0x45c8ba724b916699a4e938c2c8ce991c6458ce890384eb333f4e33f912266e93392e45bec41d420f54d0350f6827f154e24c828dff1719cc941cd32c8971fcc919d1309)
(b 94
(k 0x2fc5d25424e314ea33a487a3e7da2237916ad19c15b0930887ab4677d9126fbe48f)
(k 0x3fbe4674fce91177f9b69f9da0c3051d69227f151849f8de3f91ee9888719bc6dc5cdf0553791f3f8f91b42443d5a8ba52849927f985f2a3))))
(b 61
(k 0x1096fa3ea315ac93bcb71465392a699f6b308bb148f285466492a5881e626ad3f5f6d1)
(k 0xa4a5d1b19cb714ed111f6fb240eb1b48d16688a4a4e77a0cd14b8f95b841894ad224e92cc956488da9c2b5d2d107982c7c389425bacd25109689926f9fe77be54669))))))),
(b 160
(b 184
(b 179
(k 0xa7a1cdf4bcd314fa9a870f153a7bf414e7e37c3d14974a44ada79fb23)
(k 0x97b7d0b25b1d48cb325aa782cab3b99a52d14672f10df22c9cacde24ca3a9194a5cd64b28996457343d4fa9a4648e7f290696b94a21a91a663b49))
(b 195
(b 179
(k 0xf1b9c9d074cc5964ea9d3c929a6a1c3c4bd337dbf44b533a790f929fb23)
(k 0x1236fa2ca70bf52a7f1d2cc9fa268ea16f143453e4653d234cd16788389e25d2049ca9e53e46752ca3aa4678922695994f4ccfd43d4e24ee34fd2f53d2329ebac3d7efb))
(b 206
(k 0xa71be35d4e7bb2c246d74cca4bf0a2ac891cfd0d4ca531d12d85a3af104fd3d335e5d22dce34ce7e6685fc9e1a1c7337e87f4fc8f27e4711)
(k 0x7dc2d3b4cca4a1a9fca54d13f669c67e9e299c75110299fd3e9f91e559165fc8c669fa788be18b2729cbf48dae998a7c2c53dbf2344c2cc7688c9ca741d3e43))))
(b 178
(b 96
(b 188
(b 167
(k 0x3fb156b27a68a931716362aee93a7eb592b4141c62ac2a4aaa839494467b33141b2a928aa7a968732850b88896b7d174f)
(k 0x4cc5d1142cb93d4dd4f50737c378fe29e8b41d3e6d95a4b888b14dd2174f135072e4cee9))
(b 210
(b 148
(k 0x3c429da2a983addc53a9b532857b5ae92fb42d1f)
(k 0x1f6bf42d531631b37c58dfa9da161bc991416fa16752368599c3ec9a83a7ccda99cc8b153889be80a4eaf972949ba8584994e4f9164307c969224f99a7338c889fc85a5a4597e6899df733))
(b 177
(k 0x19d174ed2927add40444e7ab08afb156117c9529e66fb)
(b 199
(k 0xe32fd753f3c427af1a99a6af862b4e671741c3996141cce1e93edf067a99be69a2622f3d255076d91641d113443f8e668b1468a9c1d692afcf666fb)
(b 67
(k 0x9992b113c4dd4a420666a70f139a165c819d731142da6c522278962899b707)
(b 221
(k 0x6724d1334d1b22d070fba99163a9cc4f5617da0edb11737ce6af9a64597e9387f89869bec7f45ca785893bed0142d2941db61f)
(k 0x45cb94050b4f469b744cd7e6f9a6a4aa683a7b110fd5f9a66d8732fd073448ad8422e2268cf666fb)))))))
(b 184
(b 161
(k 0x9facb414952d4253d41d2911155996999626fa0f4f09e9cc9329cdb9f9bf39)
(k 0x272a6acb971a4ff292718d27fa52a51d42052e5594eb90d71ce2e4399a80a1694a469cb2ca794e6f92a8fa0e7f9fa71b7418ab098549286629a7652932309f399028599b4f74a7a7f9fb11))
(b 195
(b 167
(b 91
(k 0x13d0bec457599a86859b74f155a0a9e9ec8cb30a1a1a4683a225982546aed2ccd365)
(b 77
(k 0xb7ce5636069aafa469eb338529eb7a7a53d234cd6f9684aafca186dd46894e5fa1b450bf49962539a66fa266da4765)
(k 0x2fab292a691e4891f42fcca4faca3e8a21f459b349f29cd3412e42668b6697237a3e6894e6b98e3e97e10ebf1fca727cd23d)))
(k 0xed9d9a21da8b5c967174353f37ca723e9191666a6685b2c5eda618a6199a72b2a86122e991a1711))
(b 217
(k 0x252f110cdd41d112e4df1623c6265f862b7d0b50ce6d72829498a8591f4edba8389da6662a0e614f5654e622d31729484f923112fc53e229db74ad2e5d323)
(b 167
(b 188
(k 0x534aa456b13e4590e5f9274f09362cccb1)
(k 0x2c30b2fc93c4c0e72d7e917431fb0d36c2a7377e9be6da260c57e9cc8ba1ce42a6bf7e9b6a193947e174f13e4990e2556210f531fc8b24c5fa92a99d4ad27e722eb4f584c58694f33))
(k 0x7388d4e4662a0e4994e6bba418a9191819d623a9ccc5999ae6dcfc2831348d2e9983aac49f39916df))))))
(b 196
(b 130
(b 167
(b 96
(k 0x49c5c434447f2ce13d188ed078b9fa6f83a8c54f3907f7ea174f0431e822f5b57cd23d0ed57c7675188a2b09430d09383a8248ac23fa2323)
(k 0x9193c912268ba468399c2f8c61988e8b02fade2663a463e97e4308b5f93e3d91e49922589bc5c902638fa03b3fa1cc53b4a741cdb3a9e228b11504db3b52211fada1c9118343bf51341cc53c4d331))
(k 0x29ef114e3f91ef73752321c505da14e6322cc520e9b2fcc26593141d1532e7291c5c4db06478539849b316823f62a91b7c1c6a54783aa6c951a4a565a530d))
(b 88
(b 132
(k 0x23a1d3e33a023f9c43ed3f070a0c6dc67da5e8fb148f05cc05ea6fa2291abe979ba7d8aec44fb475170a5aec35c65f)
(b 167
(k 0x2fd0c44687312dca74b443027c8e0b8d6f61191e6294e2192745c8f314a741e7238e1a31647731c6224c58ba0e2182fb6cfe6f94e9b)
(k 0x1012e52f42cb74a5273744b61688c1c26cfe49c8c47d738da9e91b7c5f98a4d91e83839b14a72ab0736cbf32cc21368f314cb41e7217eb9264dd91c5c48e828e87321c9b659bb0d)))
(b 154
(b 96
(k 0xfb3793273254c50ba7b91e1d4ff314e66d9a67f0d35c84cd062278a166e896accbf0d41fdfa1ac45f667)
(k 0x7334c22f7369a7c951bc631fcc513f439a68f97e1f6732048f1f41b37ac417c6751d5d5f88fbecde8d966222cd06f7da3abf2961a93))
(b 112
(b 102
(k 0x7d2449f1ec1d49e85a1c7f)
(k 0x27d1f21d3f34d07067398ea789ba7d9027d05f409ba07143dcd07255f6b310710e2f9a683dcc5a0e6cb34d07a3833b2d0734e360d32fa3e26a1c9f1f4869905f278f6bf))
(k 0x264d317c9323cbb314bccb41374f27cd3315d27ec4418d224f8eaa7173a088ba6c7f23d728591f4353f8e93f23de20cf0114e5f91e4f81dcf54f41d3633d2429e9e3f9274f91e33dcdf6db)))))
(b 169
(b 177
(k 0x37e36cb38cf709fcddef1149d2936cdd)
(b 199
(k 0x88a3ef74ecdf41cfd1176f9ee78a767eb450b22e9da22a99fa85b8c26d738b932db)
(b 67
(k 0x4751f1376fc6d0742d133f4d136c5ce7668aba44cf74ee4ea2a5229db63dcd38da0f171176d85fa5c6f1cc7f23c8726dee08753bdcd3424cd26cc54dc699ee88e44b18da273f)
(k 0x504f714d689671b47c7ba366da6e9d93f4ed49a0c747ba369bc44fd))))
(b 88
(b 184
(b 232
(k 0x8bc04df19a748be78a4ce326c3c62e5cb6c217179898af722e97a032313d445c67ba3e47a0223ef7405234bcbe6fa0ed3)
(k 0x149594dd066d2529b284db6d439c8db3c4933de9f1729ea1a2a83b7d0d05cc7e72a489c98ab937507b2b4c4f996488ea8e853d37495c9ba66c8c34e225c8a0d953953dee869b68e9bb45))
(b 148
(k 0x91a16b93dd1d41d1f3c42969a6982e918839574334e8e7882ae8685bc51d9885cc8d1d17307254a73c5371705f937179c89ec5e4622e53a6cb31ccbf335431be4efb)
(b 190
(k 0xe345c9350d0709f425412b5d21a2c542c7153d077dc8c42e62a3a2aa18bdb8c9f47d4969a0e29f451bc2fece218fe53dcc29e9e8ba829b2ddf6f7)
(k 0x115a0a3e96a1a7da1683bdc931be7dc8c9b17350e72968a0c7d094dc69a2e9bce469cb5eee3))))
(b 205
(b 148
(k 0x2e4f519ced3a449ccd218d18b8cefb)
(k 0x12d85bed133dc335f67b97e539366ba3e9d90c89a223097e14f1f405070fb7ea267bc9c86b7113939da7a9be11393bedfa093bed0e4345c9f245eed1034d0622539720ff112ddee6f9a31b))
(b 79
(b 232
(b 184
(k 0x2e4a5204d337ce90a0b4dc6918e6dd0d326d37719fb1103fdcd5696a3e6894e6ba0ef1)
(k 0xfb7e9bc9b444f147c1fabf7da2e589264d9be282ad45c9b91b445ce2e7a8f1849d2474fb8ab6c3ed7e5892636d36559a6e3))
(k 0x864dbec3c64e91a7e84b44671cca09e294a4684a3e8ea2adb12747d0b7da2e69a62e3))
(k 0x96bee16e344c42da2db37c4752f71a2e17e88c9cd1859a66fa269fc353b41c136d15cdf66fa9a69a7f23))))))))⟩⟩⟩,
⟨⟨⟨(b 129
(b 112
(b 186
(k 0x22c9d24c971134983ec153a055b7c15426903f4392e4a9423e882a74ad0faa144c9e9e9d409e71668be8a8ee13a51aaa8a88a4f17cfa81)
(k 0xa32748e3583aa747724c973e87750835c2ca107d57942ef44cbf2f03eccc755195e56915499334a92e508731dca328417cea97a5c0421dfaa9a86a5a027ba528b89d1ac952845a92e519f616e3))
(b 154
(b 94
(k 0x42c0eb1f5791f4e9468f3142053a349264c92a229f4d33f422a4f348ea3192aa1)
(b 157
(k 0x1facd0815692a6b091a756a498474cd0b519f452e16292ad28d314ce468f)
(b 121
(k 0x2929993d5e3aa3c99254a1)
(b 202
(k 0x8fb350e9d264af2546b0de279de99a4c3a8c24f54b3dd152aa8fcccef278ce8f)
(k 0x5549f655e49346423d272bc5495075479460ea7c8aa8f2648357848d5a691b47d20526116af20c9928487254a3155466667ea4cc351)))))
(b 100
(k 0x11f33040abd1e3b8f23890ead28499067308e64c8898bc8f48d26cd22ad911e979ee8fa4685a2666a029588bacacd87827c3c9f89e6ba328ba3ecd4dd131bca116f95a7e8fa268ba3e6675)
(b 94
(k 0x834d4733154f334b345cfd12b66a2e16a7d44ca13a92657c3c4f50689a7ea79ae50a2a0e2811d59aef)
(b 160
(k 0x878e69d13a50a0cd71dcaf1176b9a68b117b783e62eaf2841ff17caa7ead2799a2bce68f1427e9064784d51e8993d5a93)
(k 0x4aacc9302fa4e66a107137a5e6b80ea478b95a6cabd1e668a4ab4b54ccd3264932861e8b))))))
(b 99
(b 77
(b 195
(k 0x44d3a758e421d3a39906478ee691e41bc62478e62f858d049d4cd2d3d49e4aa4c418e6498be4392a78946a9)
(b 173
(k 0x278e2ad17c832549f952a89b6a2a423cc6422eef6b9c6879b6859d6f9071c7c0a85a5a199b639b6427eef36f1293a42598e658a1f03)
(b 74
(k 0x4330b8d2d43c43d266c9cc1a6394aa327aa5c5cd2685a3295b6c49886519b6a9)
(b 52
(k 0xf98ca068acbc36ce699a570104f7ba56178be99c7c2f94643862498dae3)
(k 0x3e47a30a3ce336c972dca917c6992648a568c899cad194fe965ba2e4f206349223e84f17d263c503548a2874f909149c64819baa93d45b5d)))))
(b 113
(k 0x8cc8c9ee349d132a50f13f2449e459316d895a2c834b9529d0e322eba218ee4b832a8c9522cf936cde24f034b50b3d60ad9057418be328da359464884895c3f4bc5f18d013b932b7)
(b 71
(b 173
(k 0xd31c4871ac611b42f2cc3e5661286a2a8da38a4cf531c3b8e22f9eab712e439269596e4792298845884ad7c832c54a4aa31f36db29d)
(k 0x16f335352d0de32c556515415a87499654eaba6ca9af94c409e9dbe8160e7337aacc28d5a9896edd))
(k 0x61868ca389229d056c149d454c2488aa59a4cc70fd42ea22dd228798e8a843bb44b5b24993a599bc2d10c4e52a95a428ca5af9374167114aa268ca3e639f3317894410cfa3647d10c2d31eba99))))
(b 105
(b 107
(b 90
(k 0x266779f24f3a493a2c4ac8a3aa0a749b27ca8c950b93aa0a7c92adb)
(k 0x17cb1091378ce74a0cdb0c98fa6a1ea1e9f8471dc8319d6e749de6da4c7908e3893a4892608e38a04913b8f2a3011e72998a46b08e24d2503229494e8f2092410b41b6f94149303389d28b))
(b 74
(b 92
(k 0x22d3f48d5753cdb3f4999de544b3919b6aba869fb8c718a09d4b399a569fc04a498a81c3c51aa254a4e9f8466c661415432a5c71f)
(b 132
(k 0x123254ef43c87a6677a2d2d)
(k 0x2a49522c27ee3439acb10571ad165191e808939adb61ee51a3c8321e7ed91f24a88a828a94f4953e4e238c751f4a32448f22e9227e752a495b6db249cef43ca938cdb4ac21d668fcfe329d)))
(b 173
(b 77
(k 0x649b671b64dd5b479434b30f2a8a3e63967190efa8a3e6496e6da1e3c98e48d2b31c439e62b490b371a7e8f96e6da1e3c91f03)
(k 0x40cc2932a4c73a4b70ee4782da2c9123cae2dc1c65265454791549143ae43b86e97d26698d64e9663fca34bcef17cdb43c0ff1daddee69a9635a3259926e343838def3f52c8fb24e949cef36d1e69))
(b 52
(b 86
(k 0x3f51f22cef28d3f36d4f048d263b9e8e26caba4551f48d5d7c87524e8fadc5f31cdbb98119272342cb13f4d31ae32e3)
(k 0x11f0b740a8c4717c6b038c9d2b278ee8087e16e812fa2cb10719c4ce27eef5cd5753d234ad1f3b8779fa470752048f332cd1f4acbe93))
(b 217
(b 41
(k 0x18a67464ea8b1a45f059c5cd2167173a922930ea3c9164e9b28f027a4c9d1acd23c8e254871c65651c4ea22269374652456e87)
(k 0x831c4770aa6e8a2872747d13a1b65f13d2669047d6e87d2cff438ee2064f17d2620687a3e490e51675))
(k 0xb33e8c69d20c278c63a8b63887e2dcbe8b2c4123719ae474d4ce266e3324be6ea4c6d86da4c752a5c677871bf50b44c5f09e71aab1f5ba1c339263093a6e83cd2cea8f))))))
(b 93
(b 107
(k 0x12e8f38c2fadd0f44cc540c0beb723da73327405e834fd2e999c6b1)
(b 74
(k 0x19a7525cdd204d92d46b2e42a5164b8e69d07378a6634c9771a4e6c8d649ac4a3)
(b 173
(k 0xc524cb12dcd3364878909063e6ba324ae2a638652c539818f275)
(k 0x20d6a49b3424e1e7196e871dc970970fe1e809ae2f9c6750c23596a5b8b75c9b2698e3274a32d4b717c8f4089198ae343cd717c8f34c99ad41cd2eb131ceb31))))
(b 108
(b 154
(k 0x10cde9d21c910af34c9e8f015a1cfa38952930269d5b240966246d3274932cce210c9314432966389fe7695275264fa97)
(k 0x102489f4af21c9929e0d886978ca7c9a68f9266b8244e2751033b51905d313aa0a379f4af3f61e97))
(b 120
(b 81
(k 0x879c6458569fa4c38cce9d038cbe6920471a1e669d516398dea9043408a249886a3281864713a882b4c8ca727510c6f205529701be33333a95e6ca2e22e671bdc6a3)
(k 0x75388ca63926a910f2a6066c9729721c910b3389b21d4caa31ac12e65719ae35a1e9d))
(b 126
(b 81
(b 109
(k 0x10f3a4204528280bc5a811bc51916694140ed2e51916758ca7491)
(k 0x3d2d4829f2289028887f9d5114d6329d0ca228ff1cd193b51f3a932a9043408d23088cd75313e56e1c63b23c4749a0a23ee323c8fc650d4e4f9102179ae3991e54bb4eaa3))
(k 0xa913209aa325c9d3ab641b23ba8ca93a86ccc4914553d4353a652cc20aa9465033e4ea06f34a2c8f25c93464811453a6e8819023b88a438de9728d6671))
(b 81
(k 0xf9018506e3478779c699a3d1687abc872d4b70e35ba645b8ea3647519483459da408e64caa4204b75a86cc143b62e6c9d443548869d4913c56697)
(k 0x4b88f3703abb5523687532c0c6b0e31c4ef4ccea5aa3cb3))))))))),
(b 116
(b 129
(b 112
(b 154
(k 0xfa9d20c9525cfd)
(k 0xa4906216a324cfa389155092e8984bc4cfd27a49a2a4592eef52cbf2f1098583ea5a7e99851bfd2108b56947332749e93c7c4192e5092a42c9d44ca324eae9f80aa4f509267720c672766701))
(b 94
(b 154
(k 0x5955550d0d28234c7d1d5241551e8592a70ca4526469ba3e859fb15)
(k 0xf3491c4950166733d2850b47d5159c5c898ea1651319c2c906258768f3d64e0eac11c4832f2a127a539425987c2497a4e059aacf4a11a51387a2afd))
(b 100
(b 154
(k 0x204ad4544fcce7d3a422f234cc9e3a9d285a3c9b)
(k 0x27d44e94fc0eb632782cc9e479650509e751e67e11f4b11ce174c5c09f2f4cea208a81414759f8f211dd2ad1cc809c29fa1e15542898592b42862a551d51f09))
(b 97
(k 0x99a0c1855a4dd2b849d20598a8d2bb35e2e424351f4212e9959aca187a2cfd08ba2d760cf154188b93c7347bbc52c73478ce458e91a49599839c1495246e99491f3f52345d3f4de2ae3)
(k 0x4d99c7399b8c991dc9510f95a2e2130f19e663e9de2664f3a5c68b)))))
(b 117
(b 94
(b 91
(k 0x968f03c92c7347ac25890f26c63a7895b6cee4d07742a9c378c63b8e695)
(b 154
(k 0x867145c572a287ac24aa427f8f31f3e40bf6191a1a7e85c9246d1e5f315)
(b 168
(k 0x2ab44735153949c79324ef067428ea398da599de3c82cac47723c9508f939ea909de399c4ab3d1623b9f2539424792b15)
(b 175
(k 0x7712f95a4e2568f1e5a264a02a7a7e878ec1e51ea7284958ea4c90a509923c97c1e5f29594243c81324751e4be539645543d2aa026d83d948821fea90f4791067a71)
(k 0x76711dc5f0e21a89e8f96a272711dc6d1e67a591498a8822a82a8a4b350487a2aa91e67a7a9c275)))))
(b 130
(b 88
(b 192
(k 0x10c9115c672728aa167faa29088a97d028f85a478879fe491f4910aa3e8be792bab41acde2050f2f8ee0f25f284ae47c2408e812f8ea33834d35113a417d73393fcaf17)
(k 0x13d47cdb0e349c8d4b06b33c2c5ecaead9373313d3e51ea78ce4d8476291f52d3d139a0a1b3312c25902348ae3cc8cbf17))
(b 92
(k 0x10f568ce3ccac45d9313244e306d5692227a2f964678b85f71c8c388da3c9763992226cce478ee246e345c6744c368ce54cacbf33)
(b 90
(k 0x19d72ad0c4fd04b958aeb09033338cb0a7a913e445e5299a267e8fa48884ca427cce564cc4c4d30924523266fd08a5cc5e7a79)
(k 0x43cae7326412b6b9d4ce408de3f45542d1348d5b35d173e47d2451f25684a66918678b923290c6958ee6b902378d73d3ca6c85))))
(b 90
k0
(b 124
(k 0x848de792040be7156a2c7328485264951dc0ecda7190a3980928b99ab4215338fb8cbe2025f3e46f35d3f38cce48a4c1dcf24993202fa055a3a9c51705f0ecdf334286f1dd22a7)
(b 103
(k 0xae37b6c730ea5898a3e8be3881c61a8ab8d26959de670710d4ce2c88e378ae05984d0c7903d8fa1a85a2ae33bcbe8b)
(k 0x6d9224dad4e319c7d2049509517e66778398cf33719b63ba4c9388bc3d0917e7aa89de8585f718489347725471109889d29e97e668b))))))
(b 153
(k 0x3e4f536c972dc27f1f56a128ba166dbfce92168f91e4b8cee3111749220539bd5aa320d0a4a93a50822d42692456733)
(b 165
(k 0x18d4e51f42511514858cea29b6649c677d4443d5a4e9661c6124b96f3d15a5b9c684851ab49d3cca40a55a4792a4e84bce4eb424b71e4274d23cd54bb5096315)
(k 0x1051aa8aa889722c91324b74acc41e4d211f14d55114a47942814a2c7923c83245112862a116479540d4b1148e2a4a2285058bfc522ca4410a8f1d5a28a9e67aad)))))
(b 146
(b 117
(b 130
(b 196
(k 0x2a922b11fcc9314a709195a1a43d17434a1aa89143d0d0a186c5e8293)
(k 0x4ddad5b0f22a87c5d4f27d0752c732c43fd398b84bab47958c2c9ba968684fac3394353da08ef1313990a1a485628a90f89a56fd))
(b 124
(k 0x3e45f4b92255936ad12258cccb30ce1dcf949a3e3e52e259222993717)
(k 0x3f53317d2629acc4f8ab26d0d59a3e7c922730e63e88ba7c5262e86a669344cbb5994eef2c41f2b145e166f941898538be48a4cd30f94f922b14349b0fd9e9ce1e07c9c5fa2f9229313d7e9cdde97)))
(b 129
(k 0x1cc39895a4d168fb143991607d456230f3bd0529d1f62aa513045964731f61e3a97607d49c5dde4facc4fe2e88a2a849be83a3e47c9f952749f4a799a8c97)
(b 165
(k 0x9c942c934d272c4d128cef12e599a27ea125b90964551504bb50884b7d0b43cd33f67269)
(k 0x18d514b355495509fe449d2694f42669fa8d091e4b78f83c9d41c546648f285204892648b689510ff4b946458f315a4ab49104ba6ca32dd338f9d248a92050c5e66a3324b724566e1))))
(b 96
(b 181
(b 117
(b 130
(b 73
(k 0x538a339104ff08bcf4a77fd2579179408b31112b649fa88a8425c76408924cce36494e4592361)
(k 0xb0a72752445128436cc922cea3e8ce1e92e5084c97cc53e47d39961489641552e189fe88a7a285554f51658522810693f9fe458c8bfcea88922408289d6c2a9))
(b 124
(k 0x26f3336d493dd133f40ff574c85245a3e213333f50f88cf488a1e378be8f92f2b1411b69243dfa1e47f2046d99a9c38c19a4a127e962f9)
(k 0x99c3ce3204db016623334591f719b7610db0ea45ccc794247e23e958fdc67e888c3ce336ca78bd244f5b68f837e4e7358d4b36cde21f135383de2e91c751697)))
(k 0x2c2d15092e54c3429d114b9b64581d54e129169728d11246925084b99c4aa748b324248c21d53aa17cae4525c633899c4561133879774923d528994243ce35192ecf))
(b 130
(b 117
(b 196
(k 0x22f3d4355503d31a9d6153c53e7a8b94e7f55c3b8fe5391e37a272b)
(k 0x7b172449f19c7f436a673121a59fb1322d2b14155c86a789c9c75753d0f95c8ca98b0d5d4143c9195a0e53893a526b076a724e7494e48cae9e5353929cff29a9b9fea5cf62edb))
(k 0x2247d4f4b1))
(b 154
(k 0x51b1411798ace667ba468fb04b1)
(k 0x60aa49723c7f274595825196639ccc60a026593e29f271fccb4054145cb95991e8893adb045b3d8a659424b9625686da2f752c52314136c7f598a922c671fe23333e5830f))))
(b 117
(k 0x2c30f55ca71314583b9ce664ba0eb313d22962718e3999df110a759859cbd57225752c6bda1f1122e7a0f2974cca743cb19885725c6b4ac7f27cc50f2a722ec2d1)
(k 0x17511388ab5552ccb11f4891115b9464596662b84a7)))))⟩,
⟨(b 100
(b 167
(b 109
(k 0x9eab405a81568b24da747113f1349b7083a9f33d3284bc2d173e4e2869fc23f5170871ccc2667170d46326290b43d6b3ad0145d13089a1e32229ea2ca622f4f53a8190b45540cfe7a89)
(b 77
(k 0x13d87a64ad24545414e94048f1fc43cfe80a2682a3eeb0e23ba16a8a6643a3e2b843cf4932449747c9195dc62a70f42d2b4056745c91278749049147afc256e924c571fe1e6d9def9)
(b 165
(k 0x1026dab436e5691a128ba529d3647f31cef)
(k 0x431146132ab42a2488f6655f9d64ca7489594c71fc1130f2763e498329269d284711ec915f8ff05099c65d63fa5a6d9c677a1e858204ce3d8ca4da748f2457ee9))))
(b 147
(k 0x44442e3eed4b48fbd49d414e90f589827ef5999d49980a2282a162033348dc6bf1431fcf52fd3a4083b9033f808e94cd1b3d5112951347a16eb04153b4d8da165897e20ae343d0b91902f9)
(b 157
(b 160
(k 0x3e5113ad0543c3e45e4f862accf93f91f0b)
(k 0x4cd1e59844656894650f759db3f42cf924299a2e8da3287844c0519535d685885c44eb7ca748889d4747580a0a7c9b60f51fd67333e6362229d4cc7f3ae16e1))
(b 97
(k 0xcaeb3d4f92568144d331113acd294aa284ab4223013d67e849f2bf0eba8a169493f1fceb44e22ef0bf445de11ebf4bc7f444997aa1627a94c6df317)
(k 0x89a3d31384e31c7333e43d4ea71832b8df323)))))
(b 94
(b 167
(b 160
(k 0x1f4fe54df259c3d1744ce32fc3e47f6d8c62a5062757f4f12739a2e53e4641a269f8c133c7d8893f5fd442b5f217ea96091329)
(b 148
(b 176
(k 0x4ad675fd5706b26ea6bda4698a2e4181fa6e565fc3c4acf99caf691aceab81dab49f46531244b935cbc10d6655cde7193eb98fe27a551f5274a5f34f)
(k 0x13d38d2b2652d2fd274a44be8695a9e5f84e97ab39ea4694c5cf913160a568c9126c9725095b0f))
(b 178
(k 0x1265fdec3999e4dd4c0e2435f9272b4a40c121acd499e8938fc4c05e738fa5a5fa56889667c87d264bf2cc2cf567cac65f90c17d665897e739ec8c2aea790e46588b631a86256c154d7f0b)
(b 154
(b 188
(k 0x2b45693224c119cb34849b2747f13fb4a42498fe731f2b1af6b2a4e9f848a42b34b4bf2e4ad9e895cb4bf58c735ec2e67160a3295acea243)
(k 0x58c54d7b97aa290a861276b93a56fd0b197a3ea1a570b))
(k 0x58a4649bf5112fd2b1112ce7eab91f13059cbcf97e97e0b6b32fe273d4a417b4f90e4689966a98b1a797f0b050d7a90af6736f92685a571f)))))
(b 160
(k 0x17deac14850510dafb7ce911348c899f93e719d2a78b99cc632fd83111f20fabd4e9121069f18dbe5c97e222732fd1343d83291538c97e17eed10c633e4a7a1f116090f20d7318d432fdd30b)
(b 97
(b 165
(k 0x47d0f1cd1b10c93870ab4a18da4c56e1e8b9c6bf1396c888c3c4be231b52e7a8f9c62031b38e532310f7492325298c2d2f6ca327aa42db)
(k 0x11b42c222932fdc70147cdf1116d8fa70966399065fbfc15b2159a325085997b3d88bf44f4e6899b60e71b24c832850f36e224fd0f5f891cfd5358d354841d4e68db7d17027b2d238bb6e3ef5))
(b 153
(k 0x46c1f27984a0288884b6dfec10db7c97e88ba43fd2f589faa1a2e91a3edf)
(b 125
(k 0x3050b4050d37d11414fd3fce908897d82389426faa4769ea49a0a7f9be7e9d2b1112b3)
(b 90
(k 0xf946cc11cc419f27e9fe8db7ce938c74942bf)
(k 0x46cfd45c7e9f2df14223ef53e5116c8fe449666f887bd4f9284ed4a583233a48086cc2dda59a2e6f843d1f91a02c10b391a22df7a9017492945d0f42c485666c9266fc8ce936df281)))))))
(b 160
(b 98
(b 82
(k 0x41c44a11c4a507128622222c13ec433eaa47d8e28c9f2b3)
(k 0x39c9d0f1125d9d25695259839aa4b36090c275f67ca1a918e63e982488e95998e6b132599d27c88313cf91ccb342d0f4ec5c54886af5067c8b61f4e659a26df))
(b 114
(b 97
(k 0x15116ceb23c23c7633afcf921a7d9d6949537ca2e7321a7d8fb436227588b9f6cf2243ac34eb386a27c8e14dc49e2ef94865283)
(k 0x833eb7ca13ec732b4418ea444fb4152945c733a4fe0ec8f05d299fc889cd82a9))
(k 0x7350af4a52cc43d3f284916091e8b8f641827b8c5b43c831cc7b0838c8f633896159f245ce68f4eafcdf)))
(b 148
(b 167
(b 98
(k 0x4cc64ad2a41f2ad88a2e9d304c71fc07d88a755a0e285cf4f944d821c24d1c4feb3)
(b 96
(k 0x48c9d5f8c1599f263b8ceb2ed1307d5483e3c9225d8e6639f2465670f45c7c9524c8fa48982244e13e442dc271599767f)
(k 0x1c687a329d07f5481ce1eeb20d134eaec89942449320819eaa27cab53a398f23f92221ec12b4e31fc6f4455293)))
(b 97
(k 0x5d926d97595a3e9668f97e8b9c271c14365368bbfc9f08fb65118d88fa7e2e5fbd429a94c44f5485d247ceb2468f8fa94c153d42db2f9)
(k 0x3b432d3e399261db0b414eb54b64c72cce110b4fa0a75a1ee9)))
(b 154
(b 92
(k 0x444bf3ec84a02214e988a3682942ad36446e22749b2082c8d5abf3e5f68faf4911d286a0a267013f52388a3e12b33d444450f47d434ad833d16c4c61e9693d888ea749968f923334a5f6a9)
(b 108
(k 0x1191514cd12fb4c521434ad3e4bd2a432d7ad9)
(b 116
(k 0x9fb64b31ac3ed523592256a7e858912a5365294247b043ee7a328fa509f23a4d68c9b22663b1ac734787ea464342d369d)
(k 0x222598c60e6a91fc9d7d8166fd9590d3f0969fc534fd664e95239bee469b))))
(b 82
(b 178
(k 0xeb9f966c11d6e93650b3e43d5827cc8c599d21b27320d0d75a164450b7ca741cd3a4c9264f826d02eb0931cd8241a641cd3e7d315523052342d4344d66fb)
(b 92
(k 0x7cc8c7c9323eaec77204a1039a85ea246a17c9fe7493ebd04fd83117a8f5425d68b9fea9)
(k 0x599f25d9fa89a6c96a2227df27ea267f9d67094ce91217a9527f9f24384ebd4f92f4ff4f9427591e3ac54dd63ea757673)))
(k 0xfb224d999a84e927c759f67483f27d2347c872fd821829197ca127d26a931c1337da7d825f962b30fa5f8d64198a27a2e1f2c14f92644443afd292a6eb4ed769d))))))),
(b 187
(b 83
(b 112
(k 0x3ce3e9ea2aad1b70d2847f30428e3e8a8c62a8daa4982ff0bed6e3e66895d962acf31255a364551b759b64f6a6a088fa4edf3dcdb46efae1)
(b 82
(k 0x33c5d49d091cce34f4147150b5a265926e1434679c253a1adb)
(k 0x10a93344af29c9e95e5eb6c2285a5690a1fe633acba2cc2b6567f9b71f11b1e9b6e12b68a9c26b9754e2b65a6371f3351535cdf48d26a3)))
(b 107
(b 85
(k 0xe670ca5471c31d4156517424e3f84b5c9c9a26d926ae87fd6ce12b5462ace1719d71f)
(b 82
(k 0x38b3c95434e14741aeada652615a022fa8e5d0b2c54dba48f78e9ae38a126f9b41cd92689b67ba128ba029d)
(b 76
(k 0x49c7cb738d325d04762ac92ea548f28423651348e271a728e8ba0bb1d594698a9429d1064e9364c9466d)
(k 0x1c2499dc174ce832849f11f1a4ba2a8ad0ad49a0f1f4f4d738942a30de33936318672dd1b3453938d1d3b82dcdb2c8bb511c46141a742dcf3265925184f28d0935c0dd2a50add066d))))
(b 95
(b 112
(k 0x1c26329c93174692146d1cc8d8922da2a568ba598da5f27c0f4c6308da5e94360992871fe5995a2d93a21cda711e67b9fa8b8ba87a027f)
(k 0x17c93109498fe87a8c730736093ae306159810a4f49d44df8f9ee0ffb1c54e684b2423d92519e60e2a338d294f4cd19d266fc6c28e1a4ea86568fedb))
(k 0x4363ead23e9d1746d35d2916e869fe308ba4a8348c31f4ea7ac347407f86a84c2568ba3687090e398fe951c56ecb))))
(b 152
(b 184
(b 186
(k 0xa1a647d4a4aad4d2f3acd11d649a5e4397247b245be6eab8b4d54e1a9a9ea3)
(k 0x12743b06668e6ab856d9519051a66ca68b8505534ebb7ca55d2cc1d673abb0e55d63978a317c9b68875cf5690c995a5e58d546491e68cdcb29a247d0edf15))
(b 160
(k 0x48cafa2e9da4e554c92dc16e5f4994e4793f6328d0948e5f151154ca0ea9a7623c9f939a21539edbd195554928c8aabeaad6e5f290a8c9d3215d64974a39793e8ea1213ed142646d7)
(b 190
(k 0x4a55b2dccd3dc57a3ea9982a1972a499b091438f91e3fac664857cad2350c9d26da315)
(b 181
(k 0x2fb1f4cd447f4bcb923f092de56d1f50cf73f6aeb761c12b51dbd3a309412e4eb4093616f3fa8c9f47ca70e68f26d5ed1)
(k 0x12f12f8ba76c93dd2b0f745e52d11ae132b34a592b792b09d479c260c7da309)))))
(b 117
(b 160
(k 0x236f742d5149c9328687a629da168d87327c9391bcc48e2aa9aa29da4e9795348d27948bec54d74f52717)
(b 184
(k 0x26c931ccb12dd49049b8d3a3996e308b64acdb592cc38d398f9664e61a8a89332656949548aa563e9d6948ce68d0c0599de56b738dee186551cce32147916d265ca46811a2668c92e4d14be2b17)
(b 154
(k 0x4e6c686a2f1f073ac93686a2f234ec933f55110f8fa46689ef2b)
(k 0x13eff2c49311fb78b19ccb74262a6bb249592b42cb97fa464acaf285172e49d8ab4409f7badcc995a47271633990aa98409ce16a8a125b9fa3242cd26b7214c526c673449f426570f))))
(b 177
(b 184
(k 0xa30e34bd9a9d1c693344f326ca72dcc916eac879a6d53a6a7a8284beaa49ce55d515515f505ad8a9b24b5416d31f)
(b 160
(k 0x27b232775125285ce4ada52829b727)
(k 0x1fe16d124d3b3dcc949c7b9394acfd48eea1932b48da22571f54cfd3cc93a8b8c4992b47d3d574cd7f9013343fa5e5bc2d0729c28d5e5bc7e722b71f42e4edb)))
(b 162
(b 107
(b 181
(k 0x2e6924e96b3d4bd1b03699d463fa1e2467f68a6c979ee1fe56a18f241a464d8afcae121d67924c9d48e36c9)
(k 0xc9acc7c1ce1e8496e689927f9fc1ce1e248f2429a21e63625f0b4ad1b84a8cb1a162a73d47cc9879234bdde1935b26e373925e27291b25054be3e77a36e3))
(b 97
(k 0x47e12c9091ce6c6e34ed0b091cf4fe64a0b0f19282a7aa9bbc47e5e2e493455928596b1b)
(k 0xe70f3fd15097d44853fbbc38c6cd111b97992b7236399a2648ef325155b868c549ec3cc93fc85a5e519269190a40bbcb93fd243996e8d83fad50577a2a4d882a4dc66884cacd0938d9261)))
(b 182
(b 97
(k 0x3256aaf07f5ad4d3d4143261e7e8c9779c6938a8a2aaf8dcbc5450f38d6a4996e4251564a4e991928f88db262a77a1e9399a34529334feb9)
(b 107
(k 0x91a6c732dc4251b2156a479a25ca0aa31158f90a6ba12454e6c90ef324c2428e68a87b8bb491c4ef1cea208e6d174b93dda20db594bcb94f6127f)
(k 0x426467f2cc8546cc947d2707d508c93353d46d29a4864b5d054251f30a2ab7)))
(b 107
(b 82
(k 0x12f38c2df0b6d9c6ff5755716f275b65b82ec8cc93dda3150da4e9722a2cd635152e85bb5ccd4fc3c1ff0b97a0a9e9c264c2527)
(k 0x10968a6c851c60869d38d3649a0adb49c46c4949d263693e8aadc47db647a1e23edb4260a7183ba64815a9a20d13ca3c8142536a30e33b90a8486d56c930795193a36b84858f9aec9))
(k 0x36a04ae8a4c2dfe1b7491861e8da3e84a2b2f2741f4d22e95a8492930d3b0509d575096b87721e3e7fa2ac9))))))))⟩⟩,
⟨⟨(b 117
(b 96
(b 124
(k 0x59274f52b42c2f54c566569e4412e417d7ea105f3d8de53a448ba3e7ea0207f53d951f89a0e05f42afc24a9ce31fe5681)
(b 148
(k 0x8ecdd2b49c4b5b298a4295c2c4fd4e29d0949d3f3d6ca90c4c9697e4f9c613d9cb64913d52168a571724253a7a68955489665483cb44a912b7cce5b30f)
(b 130
(k 0x24e87bf5171cd6352c9337c9f90f10c812752158ecb13111548a917c3d36431a9eae4e8e644cfe204a9245db33)
(k 0xf559a5a731012a47f4ae6658b8d1321e0a1206567ec3c8f5f82cda4a93d4811de267196297))))
(b 195
(b 103
(k 0x6da74730de438fe399b7332ae689c617ed19991177d3cff09d8b9fa839de65899a1cef1f47155ecb39)
(b 97
(k 0x911177ea6eaaa165c9fc286aa40cac2fe4ecd1a25f9b27c94edb)
(b 91
(k 0x13e5f1c4c5554a115f4f94eaa95747d337a91145d0b5565a772e43d4b9c2aab4f13332502229b6339deabaaa0be53c4d1741deb65)
(k 0x16ebf3447d224f529c792e4b10c950902538f29704b9c4f52c8ca2291243a5a3c94e1de4394c7d55d2b334779b69729d02b3))))
(b 85
(b 116
(k 0x7aacc498be4392e5b93a810c471244b10872c8e2a9111a481696a424050f55513b09eaa1)
(k 0x29ac46f27cd10b1b0acc27af54f95a4e926549f45b9622c27f3b4772c45389926126b725cc995a1c7a96212729add0f3453336d3e479421114fd3d1f41cc53655273))
(b 74
(b 94
(k 0x29d7e7ec3d0147ca9a4ea7a3ea1a430b0a100e1e6485869f0f48cac5f8d94f52736eca66a5713)
(k 0x1432fce6a910b5fb8d2b29d131134f9262ecbf29d3adb091998e6898932757ed12c429d3a10f2fa9d2239962c9))
(b 63
(b 94
(k 0x10f88cdc93a2735165899f2a1c85290f92fd9a80a16aba3f390b33997e33626364f5485b73d1b285a268f91f7a84e9cca190e252b)
(k 0x53b2427a53409ea27a5f3e47d498f253accb1284364873d672508faa92243f90e53a26648c539895a1c8129d7e9d))
(b 52
(k 0x4063b3336cef4843664f0b3d429d22688fb1303ea7ca15b8f213f611e47d2247159844da287285521de731f443a04ad202bf4e875adc7d13e2facd4f10277a9c80afd2373)
(b 83
(k 0x9fa671154416f1fb0aa293a2e16e8988cf45ba9e68ca41cd663f9221f2732fc4f97d6f2103ea7ca75b833b65525993b39)
(k 0x3ea74a727cad2cc1c4fe3e93a49aa45b90e3197e5894e499174a5553d4bf2e4ee91))))))))
(b 165
(b 99
(k 0x215994e43109d84895a74ef2b5559c9619098e8109d84a629382f8d52e5b98eb921e5ea969098f190b931c15308aa18a72908c943d214297b2d)
(b 97
(k 0x2057a2c887a9d376da1c8f021e6edb5694e47afc5265647a6e90902808adc9d37485b69b10249c815e9b27d10f20ea6499c65f9468492713556c3cbb4c4b9425b6cd)
(b 105
(k 0x9bad966db112408c2a33241f5b2388b230a5c3247d36c876ca425f9be44a14c70973e9b65f98ebd)
(k 0x29c9b224bd1e4cd31c36d2e3b9366f94e5896e629260bd39b14a744acc29da2263194b5661beb124d7a7d1364b9125f93e5196e5d8b75891e85))))
(b 147
(b 85
(k 0x266ed75c3d073f52744d0b1845347c1ad5ad10a154a3e689627305f64a224e946299522b53342d1368a6c1a32d569527d)
(k 0x17aa12e4ad136d1324bf28c3452d56942398fe6496e4b4c912743dd65f9a29d2263e97e668e6a912d508e69b90e66a8e8a6502f61eb127cdb3449b44843dea97324db5089baec7d2dd3acb))
(b 105
(b 85
(k 0x284ed18656b08e240d95350bf1c6ca127652cc5f408fa44cf440a9355)
(b 109
(k 0x9b229c43891236c9f29ca3409533d0715393a4492643837a1d7a19aa32c4a724d0319)
(k 0xa4c44a12756114e5093a09d5ec7c5e93abf29cd12acd42cb61408e254a5aa4895a6e225e838c849d4442759a9398e612225faf632e9)))
(b 99
(b 125
(k 0x30aa44cd2d88848a9d923ecc41f52e4e8c94ccee548bd2a4db088af4de53a5e9f19)
(k 0x2ae8fa5a3ec644c53a3ea92a887d9683260e89a222a53b31a299565152b6ac25f93aa4a6a23e9d3bd1d45d073b6aa85))
(b 159
(k 0x16f3504bac4a7448a754b2cc728cb915207d99add6285)
(b 81
(k 0x16ebd05bc45125eb2ca91842f52e4e94e1cc7f27cb124ca7a78b7144914ccbd3b949655511538897a98a6f5d4d4f515d50e1e77aae71dd4c2b3)
(k 0x9d2224d94e63946e915412eb15e9a25b89153b2c4d922408b262a6e27e87cf53338d6221d132c47713f9ea8d9ab3)))))))),
(b 103
(b 67
(b 199
(k 0x55c9d0b2a766e9996587c44399d5410dbaba668787d4e8e68113622dee2f8a647885a05b611e7b3995669)
(b 195
(k 0x227570d27ea2a839e481266ed0aeccd2755d4a74c443aa3a564bf4551f528acc7cd12feaaff)
(b 181
(k 0x4dd794443f54a89a3f41204ed11d888eaa09fe4e81e4b27d2745d1d54a43d1350cd349)
(k 0x3fd3f2ac1a556409db2d274c4a7e55a823a95983c74aba9299a822ba5d9fa5a4089ba369fa94e9293334b69b11))))
(b 199
(b 71
(k 0x6f1fd1b29c3e93ab708f3e9f6db07b4cc434d90e49b44ab07539883bdd0e456824cc9d23d078587350c45d36db37c937d9568b)
(b 83
(k 0x7b99a8b14cd108b2e8ea2488a4e8ae3792e9b0a994d1f8782ac8a5f11c9b459cc1370b68a02217274553f274debf09d3992e2785f458ba2d96e7d)
(b 77
(k 0x7383a620b0e5410e65f94f1524eab843936d122e667f868b6cb150d3347e1efb)
(k 0x732fc42e2a478929c422d565f8c492a2aa105dc41431d4ea9a988fa55d644dce647aae55842d7f372853a22b4354d0787c441be8645a66539b6688fa117274ccd11f439942459b63ec3ecafb))))
(b 169
k0
(b 210
(b 34
(k 0x3993a6f1fc4e94e7db6d333ac0a0a06a7114cd2d399d653c3c10c814d8ba3494a2fd0e5393ed11077b8fe8d94e6f9a226d1b43c26cea408d3151cdb62045737ca52fc7f29e668b)
(b 88
(k 0x137077bc9c5f55d150e70f3442ae4a7d9ea818a0a6d318ab6c10e5d4d98a3994e528445f698a04bf33)
(k 0x26cdb1fc73099b45365590e398538de5f974d14b9e416c6f6d8e61f68a9751b4452e17e811fc8768a743f94e4f88a9f6db4d9564391b204451d4692846fa66859bce70f)))
(k 0x9fb444097e438d268a74202db8aa5a37d0b09b83bde4e8b087399a27d8de116871ccd21f6ed1ccea3f91e14eed2851140ccca191d4b48176a7aa088abb5591ce4a0aba99cc9b2c6230f)))))
(b 79
(b 130
(b 101
(k 0x45c8127507)
(k 0x4583a4391e18a0e4e84cdf628a6c8740ab49524c0939ca15f6329224a88a4793a0759c8ee0fa6d0b11b64a268740a9c730957ea1e4e83aa561689a361370f12a489370b41d1346d02b1))
(b 124
(b 199
(k 0x7526cfb274102511d536ad09b3a83b50a29a1cfb25c6340a9c43cf95be3695a2e47a7eab)
(k 0x44d3f3ed1541d6f45c4b5ed1b102508ee4e83ed024e9dc8f53c7c7f43c1db075396210eb10fced1fc5f4089b1fd1b17d574f))
(b 94
(b 184
(k 0x131454810e696a3f39)
(k 0x47bdc733ed4b13f7ba16a1c7c7f44c17e6f85a2e899154e52145d2980847a9ca52763edb06f399620dba0c5529308294ab20536428dedb444932c69e09b6dbe5431847d22d1129d1f9ca270f))
(k 0xa1a929da3a8f8fe49c3d292fcaa9ea98ad27ca16349023e529474bf4c5f6db))))
(b 83
(b 167
(b 199
(k 0x8556b452d0dc7f4451f034190c45b154bf13c671cc43dfa85a4e8ba3e95a6226d0a9711f8590a95a667ea02b70971cd33879928fac65fa7e27d6e29afd42da29d)
(b 91
(k 0x4cd7b4ad0f53d653b5591618a9fe959eaacb0287cd4999db3149c4cddb2d10f9ea2a21ec596c4529)
(k 0x10aad136538fe45b24f519c730b12aa1e1daa7285274c4ff24a5c85a26125338f9ea1f4f51266229c734447742a2ab70de2893d4c5fe87aea949ea509155a6229d)))
(b 159
(k 0x21e85c549b4c5574fc2b60e7f94288a82759625588529cab87b248993344d153fd0b8f8fe80adc117075694e6da2e26687d9541898b8c55314e5212de16d1)
(b 199
(k 0x10f4550141c9d21e429a2588e6459425a93e0977fc2c512fc874e9641ce1e6882ca1c9b284ad649b623ea72749f28468c2cab4056e69)
(k 0x4545943d072ac8aa0283a1e4909d248a23288dbd5151a275c3d3392896d4d215a6234f))))
(b 91
(b 167
(k 0xe6b127c68a67552dc8fa548fa529ebd45095a4d93f2d14e7692a509fe751fe8aa929e8ed96a5269)
(k 0x88df52d15383a3a20f53624eb4551da7ca4750b798839a55554b62a0eb2d22ceb5a4ff43e0eed))
(k 0x8b27412e64a74ba20e649cc2ea74db34ce41652e3f8e65ba0e42bb48796e4590a272f5164734e8d223ebf1cc6910f4397e8fce592fb)))))⟩,
⟨(b 125
(b 102
(k 0x21621c3c59a2e48906d12867ba2c59bbc1a5e2489068fb241fd662185d184f12cc9f459df33)
(b 104
(k 0x4c90c22e1e859b67f3bcc91cceb)
(b 109
(k 0x1fc87087a44de2f848c3cfe689fa9b3bce31127b9163988b69a5c0db48c648610f21c6516359c64b8793f8c22fa7cc9)
(k 0x789bc834b9368902ea0d1266886689be35a2c6125a75a66314914584d688c27f))))
(b 158
(b 196
(k 0x86b3384ad23cbf022d5abf2f8de3b91e3fb04cf045b04a37897e7e9224ca9c4fcf639807cf640c04465023d99e4f3b8a733cfeb7)
(b 161
(k 0x1434ad1d4dc3065a368ba7ad25070c19592a8fa0eed2e421f2b6da3e84a427ea8677a0ef91de286a74ae1eaba6a64a7e8a96f19)
(k 0xdb3bc2655a558fe5c89bb24ef7e99a10a7f33d6f1504bb2612a78e64594628cc95683bc848b5b99b1f)))
(b 180
(b 130
(k 0xbead13e519728923cab146599364f84fc6483559fcbf04097d36378fe4b93ec11826e8ba214691b556649464c9069990f424834cd72a7)
(b 186
(k 0xd66994f0f099ae4915390656a8c2fd4e44a668b95a41b245389529c9f99a7e4b906384b3304cf455653d642b7)
(b 116
(k 0x5f408d23bb24cf0f177a6621ef14249151a9cd30b2a066678a42b7)
(b 109
(k 0x266a726c29e1e3f8a71fd3e66b6c2e94ec93bc1adde4da5c17d022665f4fcf6358553f82ae7b25ccd3eb7027cccee879ae538d74381cbc4ad3788c9a4512646f21c8133cfea3)
(k 0x28cb72141fe2a6089797d6f57099ce5825ca8a829ba10edb28cc93bcb70433d97333a4885a66db266808fe9fadcdd28c973248735ecaa7)))))
(b 81
(b 112
(k 0x2924090d1d1a5571ee3dd3e85a023f9ae8b0f63493e1af194752d454ba8588ccc4df3d502ef2641eccd2794e4c85d1ecdd214992f8465076d974dd4f8ff33)
(k 0xdd22505204505ba82b4c3bcf63585192e8126c8b1a5120ba67a7c81254c569acc7f08b4f9c621e9928cdb22cfe77aac3bdc687a663991648afc34842db69f20c4b25cef4ccfd2e9465f932a7))
(b 202
(b 102
(k 0x78c3c47d726496ef72643c57edb16e819e2ef05bafcd2418592dc9510c835c8f733)
(b 116
(k 0x6b10c9b1928f05962932971dc404ee958aeb7)
(b 109
(k 0xdf669ccf74cc7b1fc7736c533246d992314fe4b8e667a6c0aa7714c4b18459194991ec9b4484a8a44d102378f6591a46533cfea30fe41d1f33c733bcee4c92eb7)
(k 0x4cca32b42ddbe6691e438df1f2acc10fe5b90a4a95625cb760a648fa66448a35690a8a91e4d88760956d1))))
(b 102
k0
(b 59
(b 224
(b 196
(k 0xa34393e22ad345932ad13e4cadc7f13609e3ba246f519826493e13c9f22516404cd27d6e12b31435234251d3facc2196ebf)
(b 105
(k 0x3e41f2df84a0a77d0443df24291682ce444d1443e3e5f9a27cc54525e2439f2459beb2a0e68a0b2d)
(k 0x1e2f9344feab077b4ece6da028fa1e6484acfe7b1bd1f1dc8751acc4b92278a2e779a641916bf0ef2ccbfcda0e55c2b8fa02b7)))
(b 196
(k 0x26d826eab44fa3eb71fc34d3e689924398a4489e1ec4f15c8731495518324be7b1cca315d6e4b53138523424dd4351d3facc42936438ae378e651906bf)
(b 178
(k 0x731fca31a26f8c269a5682932ad1a64d8df1fd3e438ad1ec9551992b312b4392e8b9a64a906bf)
(k 0xb0c75413d41c72359a0e8b96e5f9a28ad1445d82809665b97e83817e932b21cdf8fb241e32d8b90b4565eef))))
(b 196
(b 112
(k 0x438f9dc612647f20c11d3e1f8fe41a2cbf)
(k 0x17e853446132410d364facc102cd1bd664c9be569a25fa8c315022e8d25c93e6f90630827972a305d59aae8f8d29f2fda68b0d16e92a608256628ca8ccf27d667f))
(b 88
(k 0x256db49c77a4e688cd2e48327cad9697e6ec0d0912743a9237e1e808c168c544aec65f9a6d712b569128b9a615b27325be3dd6f1f)
(k 0x1bf1f12e44a56519b63e4b33f9bf0f34cb721aa4a32304b70ddf243cd7598de0818ab057eef07c9fd725696e5997e0875cbe44da64812fe062b4832de3ec9)))))))))),
⟨(b 112
(b 165
(k 0x1632d85a0295d5d17454225a64e93e458e65192a12e7d37d15405075897650d2c49a0e12eb16f9a60cb29254a185977272860fb2f5d9929b88bcdd828585d9cc45e0a9350946ef)
(b 81
(k 0x41e168ba2a1634f28e32828d32d2bc95284990c139a7a8ca625792a284c14f5192e88ca045d284c14c66b1101d55b33499a65894612b0b24d2f1f)
(k 0x49a84ed0438d66282a550308949922308ca5084f9cc892052a43c4408717e6635d25375684acc542819768b112589420e6b12bd2a0be4314c3b2558299)))
(b 100
(b 196
(b 129
(k 0x899d4891dc45a3e8f264a113220541117ada932d3aa267d)
(k 0xb122419c6f21da68c8fe4491e7d2cc8982e07598a26d3378ce4fa544591e5247547d353ea262c513525664647d44c9541ced10eb123cdead14916966166f19888cc7ced555312ccde3f932a1))
(b 160
(k 0x56c206f1878fa8bb151323c264f18b922a115385a3262a7e24e1e26e96dce2e2ce26ad)
(k 0x14256cfc9127d7b55d070b3255e24f8ca9887550912678571538fa5a6f22c6756c3c8f0b15ed5a575a6678fe1fcd38bc2c23ead87a22b9a0e8c99e1633d2851933e7f13)))
(b 124
(b 105
(k 0x1bcc26389e8f022a25177c81d6566b2c4638fa22972cc968ee448be1427717d6623275037dad177ca0e899a443dde89a3e466668397cc248a4c4ccaf246568b)
(k 0x912f91345c913b912b313278aac8f043b7de2489327ca0eb1049a54b31a4c12e5e2126f93a932a1))
(b 160
(b 92
(b 180
(k 0x13d5249925519)
(b 196
(k 0x4f693173f4256627699f11075a4a5b19)
(k 0x29f2f18a6092a6795a478fa7ec5c40e4e18ab32fe50982b2be61e292b30d6299823e86ef92862f5329e20741464912b64e142f159491254cf3061e097bdc3d4f4e55741515465fb43)))
(k 0x1be97156224972ec8f8b82ae1ef94b5fa0f98ba1ec14f862bf47ea5c952848f26453d829fa19cc8b14988916579323199e3e91f3309733d664c91e509765692b13))
(b 178
(b 94
(k 0xcf182319434358cdf2b46095a5088b97ca1959be93093598d713166489427888fb7c8b56b4c37e7a09e9d5be6f7894b568fa7c86f1f4737e922b1)
(b 88
(k 0x1f4c53c4932841d6929b8fe24d433327d0b37c6b)
(k 0xe24a8fa185429344c508a137d331849d499525794333d635585097c5317b37a867e9f2a5b05634f86f90ef113d3c52d3f4de753e49924454d2a858d67ea8699a7d6273)))
(k 0xd6a187c92256c2da61d856cf4df3e4f146562498b352d65265054e5198987d24c9ea0f334dd1f464f940cdf42d1727)))))),
(b 116
(b 112
(b 167
(k 0x4aa748b0551cd351162a11f80d95153fd2a32a0444d0b3f5278282aa848322c9d1467d8a8999dce317d2aaf)
(k 0x2129d4a420aa14e9a68d17442cee2b9423993aa523e404e33b62a202ed3d4e36984699c7d1a4954eabc455da45511464ed809ea7b886bdcf515e8a8f5454e94ec065281))
(b 100
(b 154
(k 0x9936cff465293b50947d0513fa093284a0b2313f4ca12f71152ca62408a0a3dda8c93291c2c4163e8b86554d2d858579547525499918994d47525666fb)
(b 170
(k 0x9d4a50b454990ea7d8c2ada468a89d23d11748e7330597b831abe528a8752753208199933151d5f73f)
(k 0x9fbdcff3d49d13f8a8eaabbec4adee8a9f650a263ecad2849d454e99f9bc3de1294a227fa2a74a0a3dd6f42c5be2efb3a66622e75414ff1e52b0849d55e46a524094af73a67e8f)))
(b 94
(b 154
(k 0x11f04ea662a7687111547a74997d9d32304350bf4ff11552847bfd5e12aaf2051529529265194ea470b)
(k 0x11f89bac42d424a932fb3a4fd0a77d9bc425d685847e0a6929c47d3a2a8e6af265f68f08aa3dda759ea918529e4ed2bcff3d63e08fada86a748e02db))
(b 148
(k 0x3d4464f55295e8a92b1d213113a4468e9436024aa3240a22295ea11ea5265ef2908d84942294f2248490eb95a2e9fa3c9357871c7cf71d493a564fca78fbac4961294c2cd305)
(k 0x3d4a6a0af7264ff22a97a3e3a9764abec294e684a3274a167f9fa464793a4399d3291ee7ea3f098282c71f34c14b1a16849fb15255f6e3)))))
(b 126
(b 112
(k 0x759ec732ac415d68595676a342a666749da94a04415c688a027a80fd069d2ac5322c9375a9445845c55424483dc7d3a0bb0144c1f9fe45c7d2afb)
(b 110
(k 0x1165d2762afb29505404f53a413b1f7d9fe82a02e310b769c67f9ea828409f49512aa97d93f0653092afb1fc7327532a3)
(k 0x27444616829fe5591f08b4986119453408df157daa4eb0db828fb4c94a20b093ec993fd1748cf54053abb)))
(b 101
(b 112
(k 0xfa7fc1cfd4049b91650bac4bd2122d334ddda7193a2529d75c2c10530cdd4905f45aa5ee282f7475ea8ca12809071f513154ff455da10799a2d010bc3f49d3f25c20c7e38a75d71f)
(k 0x152e37fc549729ceb007e9d45aa4b271946146f725c4ebfd153e9431f06b6d952bb))
(k 0x919c67d7daa43ecfa519d27eabc8d244ad20aa1494eb0fb4588b54a4abb10f4e8e6519c625ca350857a74a34c52329cd3488ed415294745d22a8293a8d222299d6af5b9330b))))⟩⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker2 : ((((ClosedState 279 (0x40006100000000000000000000000000000000, 0x88889ff8080888000000000000000000000000000) ∧
ClosedState 279 (0x800042004100200080000000000000000000000000, 0x8000089ffa082880800000000000000000000000000)) ∧
(ClosedState 279 (0x8042004100000800000000000000000000000000, 0x8000089ffa080880000000000000000000000000000) ∧
ClosedState 279 (0x800042004100080000000000000000000000000000, 0x85ffa0c0900000000000000000000000000000))) ∧
((ClosedState 279 (0x46004100800000000000000000000000000000, 0x81ffa080010000000000000000000000000000) ∧
ClosedState 279 (0x42004100000800000000000000000000000000, 0x8808089ffa080880000000000000000000000000000)) ∧
(ClosedState 279 (0x800042004100000008000000000000000000000000, 0x89ffa0828a0880000000000000000000000000) ∧
ClosedState 279 (0x20042004100800000000000000000000000000000, 0x800085ffa080000000000000000000000000000000)))) ∧
(((ClosedState 279 (0x8000042004100000080000000000000000000000000, 0x89ffa080a80800000000000000000000000000) ∧
ClosedState 279 (0x80040006100000000800000000000000000000000, 0x8889ff8080008008000000000000000000000000)) ∧
(ClosedState 279 (0x42004100000080000000000000000000000000, 0x8800089ffa080880800000000000000000000000000) ∧
ClosedState 279 (0x8040006100018000000000000000000000000000, 0x80089ff8080000000000000000000000000000000))) ∧
((ClosedState 279 (0x42004102800000000000000000000000000000, 0x20085ffa0c0000000000000000000000000000000) ∧
ClosedState 279 (0x4a004120000000000000000000000000000000, 0x81ffa0808a0000000000000000000000000000)) ∧
(ClosedState 279 (0x80200040006100008000000000000000000000000000, 0x808088089ff8080000000000000000000000000000000) ∧
(ClosedState 279 (0x46004100810000000000000000000000000000, 0x81ffa080000000000000000000000000000000) ∧
ClosedState 279 (0x800042004100000080000000000000000000000000, 0x8000089ffa082a80800000000000000000000000000)))))) :=
⟨⟨⟨⟨(b 171
(b 107
(b 165
(b 187
(k 0x9cc6c35536639970535ceb4246dade5b9923f9a220e8d2b4ff9c9ae48ce1334d73fe4e6a9c7290d159a526da4e639fe8a9ce669c71d)
(b 157
(b 199
(k 0xad26c8d335111756d084cbdae4d9e675a0eff12f8599ab90d14064693a36839d6c7)
(k 0x97c3d115152546d231276b9c28da2e91c6477a36234468639c245609e4b9939c72925297a362530b48d1b51897c2ce748e4f09))
(b 182
(b 175
(k 0x11b5652358cc950cf739c97a1e2873d939ab41)
(b 184
(k 0x26c8a99a919e4cb02ee22599a536384cd414aea2a66c750b2e4f3490e1639466aa4729)
(k 0x325ce793fcb75152906ad24c2ba8925b9a263aa3272251909b50d153c92f0d14d99a39c8cc7a4aa265a330f)))
(k 0x14551bbd23344e33fc444f291a331b0c791a3218f1d8d9a31522aa0c241ccb9889416ba0a46d8f39))))
(b 157
(b 179
(b 105
(k 0x22cb271204611b49113364a7248845ad4a32de3249146309229c9a41c2c9528be6691e3052283855b25074d97279)
(k 0xbaa91c4cb4a44894e58a62099aa6b2bb4a99209b99aeccd3bcd73250b38982ff08f30536b90b524a3238842d9a7f1b4c928ce31a6b2e1))
(b 158
(k 0x1fdde90dbc49616a35741fc9177a1651ca43461664a7e77ce431c6e5289cb6d3670a13271369f9de70996a098249d2133525246b22c2e14c65333)
(b 130
(k 0xef17264c8d0f0c9a09566d94a58976b2972489ae2e5822129dd04fd48d6536c754dc5c1132f2e54e589764884e512cb1e5253fd364a8894a50960c2c1e55a949724898243434ab4ab1d4b92467305)
(k 0x45ce47f19287a3642d464b9b61b73928e0e9b0db5698265a441c58e26c6d1e4495691e718fe4892a0feb92947906d459524b99211e8b3267239d3342d39114fec710b41d8e9135d4e669633b))))
(b 162
k0
(b 156
k0
(b 153
(b 187
(k 0x29cfd94d253535c6f3dce311b94a6a71c7c0cd26ee683a7a898ea32b313f7f884b24c72ccb722666eb)
(b 182
(k 0x1c6c70615b92e4d9231114999a4e9d9aa50a225d826d83498d9c68b2364b9b663a3244a2a51a9c1371b44a2a7f8c11e51d1c4a7226923363271acc237654756645a3f09)
(b 177
(k 0x5a63b1f29c26d67494d53b3ac6144499b5e9f842e232736d33b4ca41fdfaa0a528fa0309)
(k 0xef889ee91d250906ad96228fa8a75a13290f24d912669668a9c684c746d96e44a32116a5184eb0c7759b671a2224eff3bca73ac29e3a2ea0f15a4b04f335))))
(b 160
(k 0x254d729c4e5425295253c348b)
(k 0x1312ac474914a8be80a16c12e4cb04ab468288884a84958ea161a2bb48483a4211e4b9367e5cb04cb4885cc5cb34fd7313f8e9925caa71f1fc11eb98ba3a86c4536f729cd7)))))))
(b 157
(b 179
(b 105
(k 0x41c9329cdd08f6d92a6b936669c65d2449f31449922cb)
(b 113
(k 0x58429d824d98a4891e5d32c36d4e32c335164198aef23c9b3f9927194671)
(b 81
(k 0x41a94810a55d9024fadc693242a699a16f12eb041de55975e2c5)
(b 65
(k 0x1193faec1fd8a5b9626d866adcb5196c52c5fe9283faecc5869c43f99a6296a6ea5e64a5a5894e9527234a5a2acef49d3342de2c1)
(k 0x1310528c4e2196cd2698b0d0b5315964a982ff095aca6206939b04b52c4a5314953885396e589c596f1)))))
(b 158
(k 0xab87a4285a0edb3f45ca5e65850e630f829e21fd2f28cb0c3d3f94bbc2ee1698a7e8791e839ba65ccc0db5ca1d0b26d4e4796160a1220a41a66ef2ad7642d8b27)
(b 102
(b 125
(k 0x4e5123a89b4114c9b2048d195011335aa441c64631e66439ce7f)
(b 113
(k 0x439b66393727266779ce9796cd7071438fa479fc0e3096b9023e98ea3)
(k 0x2b5df0b0ca3e98e1deb739c9135cc746c148127621d71234183392e90e812726298251b29272728ca6696bbd0985a5231c814e41c672849ae989d418a7d24a3682f110793a7e408fe479aedd)))
(b 193
(k 0x7d2e5014e53114144b2c35d5a4996e3f9827fca4272a9a831b98996f103e9fc892b51a3046f32c2dd72adb09312b5411a67305)
(b 200
(k 0xdb2e4b749d3324ce716e40972ad07143a0a0bae71c572558cac111799a1693a0e918fec504756a52628ba3a94a0ff40b04acb14b52e53d7881fe7eab2c4c12b46582823d5a891fdba7d)
(k 0x9fbfcef50d0778c9d2f4143044324e0a5bc6cf31ba3f98a9c95a60c8c4bd6e2ecfe6b9e6629461367f304c5939c70b))))))
(b 162
(b 160
k0
(b 149
(k 0x11538d0f42d214fc21d632b49b6895947d3b4f5394461e62c8cd704a96eb36b9424f9465a91e4d822566cb58851c8c934558a12165acc8f35c438ca47a8c5b0a3a4992c1a3e97c554f1b)
(k 0x54cd14fcb19620e70b20c7f24d969f91ee33250935c2b3418f8c188a3a9d93d29c3454664a044755396a822a6c188b068f9ce6207160d04b93349b22cbb6b824eeae3044c65626294eb3255971b)))
(b 117
(b 161
(b 202
(b 175
(k 0x7394ea141c44ce73ae4e53a5aff09b39da29694e77ce4594ea559d696a3aa094eb3)
(b 75
(k 0x10f710f74392244ae407f05bbee2750b7439624994e6393d3991e512eaaaa9288b16a0a725cca72784b9f4873367a81021a2c7f1cd7622c7347a3e4996269)
(b 65
(k 0x17147559204565ce4aacc83ce4256e253a0f110eb739aa69)
(k 0x13d2cca71077f89e0b334b9ca7aca72559241ec8f2e5ce8394e3c868b9ca74f4ea4ac741ce2268966142872ac391d52a0e6a183a3e1254ed5))))
(b 182
(k 0x2ce3671d644e5b6909fe8ea37691738dac65899268a26939ced74244e6370724e59a221656dcf67290840cf571284b4c45298d9652ce1331)
(b 174
k0
(b 145
k0
(k 0xaea629ea131b1114c63687a3ee311d4c5661de713162284c9c1a4d7176b29995684885c46628fce45d4ba9ea728e859d3d3d39dae3fc1cee2511753913ca74253d2122174754d7d7f8ba8da066321)))))
(k 0x7366bbd332371706671cfd1d062b35de4d818d169b38e2e6b94eb9))
(b 112
(b 161
(b 187
(k 0x4c67a8132c731277fa7232c81599c4ab2626ba846b8e2658ba95)
(k 0x519268f9c40e27d9ea662fa22bb3442ece6b106acce0e6ba84398fa8f9a259a5447cc63d8fe4f9aea704f566ef08753c9ca35762284a1e0faa717393bbcd743ccb9c859aed7347cd110e2fa9e370d))
(k 0x2b416653c144394b11475de6ec3517))
(b 102
(b 187
(k 0x5db9cc705d35d7612a712447f6591a2698ef1)
(k 0x14906aae6666499626c8f93933879ae11651d94c90ea3e8a64ab45118d9316dbc41598ac9d09325ce172ef10b779728491e8fa1e65ce4d7374989de6598e6b93f43cd147c6517c9b35d671b789ab0d))
(k 0x9b043b5622599ceb13fcef324eb3344753326cdd39dc6689d677838ce71b3bceb47cd143de2c5)))))))
(b 165
(b 121
(b 173
(k 0x2853b2b39cdf053aad2168a4e6fa2f23050b9da2648df51a4ed70da979be8dbbceb)
(b 191
(k 0x2a6ef48d1b10775c850b24677a0e64abe688e134637170d764aae8da0f2b146429323c9654951556a6225cb766907384ef4558212e9922cc916e45c9c4b8e64db44709fc4bd1fc09ae4ca8d42df)
(b 203
(b 152
(k 0x2c232936e109793b35392e4892343451ac11ae9386b84b27346aa77851b5ce141cef4548d2891f49dd6a1)
(k 0x1217b9d22d5950b2e48d52464a167b94693cac97a1ea59de3386ba8dfe2daaaa84c13fda317))
(k 0x970ca6f8fea73248923c1aea3978518fe51919d685a849b))))
(b 126
(b 100
(k 0x10b79a528d2170506779cbceb08385a569799e759fc45e568d9ee918f345c9d3be163bc878ff174ad32b50773f92e4094d45d054852b3891ab3)
(b 82
(k 0x97bf50b52cf71ee738e25b927270d795a470f12b7b9313a54f1c61675b6c4a6169184f5ef3748d0552e2e799beef)
(b 112
(k 0x22eef37cd74bc46de66f9de87a0a95ce4176833869a39956989af4b01fa0d3a5590b6bc9c204ee4bacc3dcce4c92e4996b15)
(k 0x12304ea0d764793e132b559bbc9b2c49349c13b0b74a1a5984dacc8324c8f95b6c87835d2d2b37cda11edf45d2b1c25591ec1939172352f0c260a36df8a88b9ccdf26d6697))))
(b 146
(b 124
(b 105
(k 0xf345d1539d27141a5a2e20c5f25e5e92a0e25c831564edf11794aae86a9245e2b231164b85c906972ac773484bb554b223154a4be25cd149c571dd372b)
(k 0x1578fa4edf45c94a2b2325614555b29de739260b9a0944ef414e7a88a5a82df524f34352b8a89d435274ad4b38652a1))
(k 0xa5cad4ee708350956142df1fd4637d626905d43d2e948ce37d0f51a6c4f51a91a4e4da56829aabb038a4e5e858e6a5912828fe6f9462535342d2b2ec0bf2b979be9350846c5cfd37d62b7))
(b 156
(k 0x11e3fa6c4952b85a0a90a2ebb37c37d2345536558fe48db62f8e622b412e5053ada227b171a50577b046fa628b956959dec9)
(k 0x13abb2c4a3344535631738436d7693946709a32b14d4ebcc1fd1728d7295822eb2b58ce918f72c52e75ae5291ccbb8d86fa2f236883dd732b304d141db63dd2b48d2f2468dc5d9315)))))
(b 153
(b 121
(b 158
(k 0x8ab252744cb71fc44d4e458e65bccc99a429ea8ccf05f4b9365191e4486497ca35093318c8b324651e4895399f29)
(b 102
(k 0x12e41916939373344c8ab240ff85a03333252e7f0a1368ca4488dbfcf33bc79a430ba681c69a508cb6547e82a3)
(k 0xa310b799fe8b1fd29039ad696999364b8a18a8979394949d293f8ef3fc834a501284df26d4699)))
(b 126
(b 109
(k 0x27c46c8d5a982449760711d9fb334b9ccab26c0e2a53be2edb3ac3f8ee799de44a027594d4051d3bc8b9def33ace2a3)
(k 0x3fcc11bc77a9645d4636a4e28c474feef47cfd405279e8df5262a3be529913d5ba4e2953324641a66ef49cfe6d879a42991fc9b4bd4711038a8c8337c53e167f33d155b982eb))
(b 146
(k 0x17c836a8e26fadc9b2c4a314b445e67f9d294a9259b24a7)
(b 101
(k 0x4748b29d010c9799bf110ad64a2699bac444cf79a56a495a1fceb5d9365891653c2c22286b56028996a6f9fe5884bc05152d4b12cc5690a4b9016a86b59a9d92939471f)
(k 0x972ec7f09fa5d1375879bad2b649766dc54a3)))))
(b 145
(k 0xb0a4ac133e2208f45b046f2eccfa4a1af742c9093f0c94ce6a46e7e6fb062aeb3fc2930d4462a53a62388732ed1f6791285a9432532539fa50a0a58912d7)
(b 117
(k 0xd11b6459de3bd071e4df42d0568b9ceb4443bcfecd03fccce664a461ce973254e839de3bd337587348cef3ac368e63fccc06db4e063ae742da2c7)
(b 129
(k 0x7f4194e4791679a0a29b1c9b39ccd1337783fbbc9366a0e6da4e85936eb0fe779ae85c44a3)
(b 105
(k 0xd164b9d1108b5c9921172f2dc2532543492c94ada232622d73ac75b343249236aca518ef28c7141dd61930748c8f18cab0e29291e83a8da2c7)
(k 0x1a2d7294bb26d1d3ac1fd7626d4e75841add9a3cc1b557c09d66494725594cd63a2511)))))))),
(b 177
(b 126
(b 129
(k 0xef13215134a8481458df230bb77a1e4cc4c55d028890f3bd17458df33)
(b 120
(k 0xbf17f0f4fc5fbbc0de931fdc67793f33)
(k 0x222812cc16681aba920b2991f48188cf44bd025b9c61434f77a5615f77d8477d3c6f38d2b99a1e14595d4cef4a50f113aba1e91a5a7a92d55e673d9897c44516289664c8fa3a97e95)))
(b 116
(b 77
(k 0x1ba9885a509c48101d9a56765584f50efab9fe8f9164ac7122c9529c3b99d44505fe3eae2c8862a89eaa48b20c4432dcef22c0718932aa29c9eaa09ba2d38cf443d33508a315)
(b 83
(k 0x10eb706a37ab49b29c1c7515696e50a6288888865264ad446c33d4e72a16e512842fa223894245ab6ca2d038e13619eaa294817c671693637d44ff1a55a45)
(b 71
(k 0x38efb330c56e9de4584ccbed119c732dc8bb2c44a72726ea229890b38cef43c8bb2a52086d124ce31cc6f29c7b254850de8b276a27110e3996e16516a1)
(k 0x65284951f412ae322ea27126c166223e94e4a8ca1ba16d44267119ea521331d8b51d164dda89177338a6515))))
(b 146
(k 0x10b44d171ccfd1134f9fa39c3c8b9263e94eef16653a1e0d29321ca16889f398fa6996213d9b91269c44f529c45d3259a224291177a627102f996e6399124294e812856f33)
(k 0x1314469f273fd2d1119eaa296b8c8092d45d5771856c45a3334a4266c25252d344755094f15))))
(b 188
(b 116
(b 201
(b 154
(k 0x1365724c8b05f428ce4b8de4da0458ef65857b2ce1e96aa29f8d324cb122c9b256671105f4590e2ba6639a7e588de05a811d51d3752671)
(k 0x675da1e8736c3390e3a8e24896258d26d105f66a2e7e89143c713a8de97266879a2c3a02b5a9e2ec4f1bd9a1766715c889725f1d62e8b))
(b 181
(k 0x4aa45da2cc45410812f8ea4b8e61a4811d58a4aa84439224c84dab46f344e3408489bc9b24d2b22ceb61)
(b 191
(k 0x694c415ad143eaa813d4dd1da4b916b09726e9de91)
(b 211
(k 0x12b85b44e33bc2192a628424e240d551d2f9228b)
(k 0xd18fd04e95171a694452d474a2a5a14f8ea82b0c3e3e22c7121c731bc950dec599a4451662b08d122cb0a62a0c3d118f848d84b098aed3f4134711f4ea18ad138d0f34cc66765)))))
(b 126
(b 88
(b 201
(k 0x12d525612051f08b9a5664b9de713d477a8a2bf756658758e1f11)
(k 0x286e34cca892287d152915171a1e7793343d0223f0f38d3348d5443e3e29f335466294a572d037a86928f92a18aed4ae220f2a1264652059f15))
(b 74
(k 0x1cd3319d2629b8cabb6c43)
(k 0x40a5cef10c17c9b3f8ce218222ef4bdcc9b39a64db07199d364f90e11177a1f3d1f4915155139acc3f850a6c3c9027f17ce336c93878ce4b52907f4f956719024891f3d455de53)))
(b 96
(b 181
(k 0x1bc812851f25c329da95826d24ed4899e9ea2cb090250a66939fa62a7a9cb447d056cf5410531bc8b4895b4f8792b5849345c8168a4e0b33d22d6d3b49515a5c8ba40d85c711)
(k 0x2c271cf4a155ca0c7c878feaba66d11577ea6671cb493a8a27b4f5061eab8e33466711))
(k 0x10cd325d1f3446f23cc508787ac48b))))
(b 199
(b 161
(b 195
(k 0x1c70b57cd14fd3754d274b51d4450737d433f55720e85a220a1c8d54f54de2f3321613d599cc8b18abf29e2eef)
(b 201
(k 0x267498b9c5573bc5141d2d3d51d43d1f12b50c7387a0e8fa2e4b5de0855bbf44ac3cef45d2b38e6711)
(k 0x10f544f52568fa167141c2fe3e95a852d26695843ecabf47d2d50bb5110ef4ce2e8e822e5699c3d6338cef5cd078888bbf5ea6d8a1c3c8b02c9cd17333bcdb10ea710f3a9de458f24eafd4349)))
(b 116
(b 75
(b 201
(k 0x84dcc4111f44e9a22e2e8ed450f22699a027ebd41a5a27190233afa7a9de0f45956c7387c440f48b424d2408ce086458b4b319ceb31)
(k 0x1a6ca3ad252901aaca69a088bcad13a8851204852644594d547d2122081ed554543d093fcd28e8fb31))
(b 99
(k 0x2665faaa047502d2f816d84ea28c5495021a1c7b2f94e4e91610c8b2758a69)
(b 83
(k 0xae3aa6c531f53112ea72aa22a7559445b080b6c2ad2dc411f445768411f6625f)
(k 0x5ba1cbe1d52a4e9a417d65524d2314b9264b25392a1373a4d28a96531288c510a458b73f4e318c6db78d14cd3639887b14cf3d20c447d5840a2852f8da3c8ea3ebd541))))
(b 126
(b 179
(k 0x6925620aa22665d8a9df491f4b2cc429a922648b2c92a378fa449021173338cef08ba1926959a70f1f4e33d)
(b 186
(k 0x43da69724c99926b71a66f8239c49f23c6f99a168b)
(k 0x11734883493d4752046f0827a9271b677c4d0f45d1d38a2a96a647d12b285132041171799a1689cc4d2045974d2713d4991f42d22684a2e87a067ab3)))
(b 146
(b 112
(k 0x2247d1663990e8f9a23e9c4a12ae22e83a651f10cd1999de3e97c1e942a1962a7)
(k 0x3494e2f92e588fa4d863e86a9bf5175051f39c3c39a221ccfa629260b66353bbc10d364fa662c7170a1348eb3349962d1))
(k 0x4cd3d4b49e93e5687522eca968d23ea04aaa5aa10d127ce32b67b1110f99ac68595a289ee0a2ad4092e1a3491bc75584cf509b715)))))
(b 210
(b 34
(b 116
(b 195
(k 0x123110794d90e5103393522aba127508b2f92e488ce4396e53a0433916409225b8de398445a30b3dcef3f51f4394e69)
(b 99
(k 0x25aa8a04750533aa4417d16439a44b916f105f4292e11187cacfd4d94f15)
(k 0xed5451f425152522f9da5b94f6113db8b1259826c5509b09ba1334dc55514b54176a44969fa858a9cccb277933546c24890f3dcfd08b75cccefa4887ccd0b1cce33bddb11)))
(b 96
(k 0x445ee71c9d571cc674fc13d88d4ce66fa56539170f34495a629e96653a52839eadb0734c9661bcfe7a942408866d84450248a16635ec7f2bed337d16087536894f33)
(b 126
(k 0x8ba62ef4acdf10c45dde87a5696a3ed31bc3ac8b47d6e4f8df3308b4f96e4b932379d6db)
(k 0xb0c55410a794d54c496688cf48fa22b2a7b3116213d1bd3e58c3d3129296a2e8e888bbe628facc8b399a253bc44456e559a64ba3e588de539a2d7))))
(b 45
(b 91
(b 88
(k 0x27c7f3490e2b8ea8fb3405a654f8eb0b205150db298be398ce9b)
(k 0x21acd452fce325cd114c730a63f9362fc0d2cce610f0b3aca70e64bafc870f1315994e1768725d7eef099accd1859267584d16531222989c49b4ad7e67))
(b 116
(b 195
(k 0x10c6740cf426da22d9de0ce5f4596e39933444bda5685c3cb74394e69)
(k 0x4f4695140f33d20965456c2812ca10a758aa8a8ea5aa108abb69aa2a5a8e9ba5c82669b628e68490429b15349644245aa29c67b11))
(k 0x40b44b3266a2c444590253a827e887cccfd38cf725c7319e226dc54499de5392e24da24db5c4ccdb7588121d668a82226987ccd1d45d0b47c43e62859b73d13332e2240c5516cd)))
(b 195
(b 161
(k 0x1e71b2755d3f3d54b38d2d07388bbc84a1688a5b33)
(b 91
(k 0xa2a3a968873302dccd7e8f94585c3c88a16b2bbc1a62209362b34ca8b)
(k 0x4f4751f50f4251f38cb71cd2905f5b90222828cf4ea5ca3a94afc2125d208889022d9e85f96c731bc7f0a6c24e288a2d2d34859622691d4facd)))
(b 91
(k 0x10ca14b4b347cef028c44b31948b448c4c44dd3d54138cf44a51d454a1b89ea4cc692e4cb4548b3be23490b2a2aa2ccd1f18888a3b3347d152188a9d45f459df61)
(b 179
(b 161
(k 0x42ce6a1c3d274acef09b76a7a5893e398ff33)
(k 0x14923e6b843bb47f224851c47d2066677d945f9da4cd9e22ce33f4f7043688ad5251639ccd37150e35fa867b8b63f8e6459de38c3d1fc87b349f1ce673d))
(k 0x55509136759a31551493a12948f21655fa04cf3361ea2a5a8ad043c63e1de99bc48b9e99eb0bd4aaaca96849c8645d947ea56428bf3448b504fd4d99f494b62aa1))))))
(b 221
(b 34
(b 91
(b 196
(b 219
(k 0x26acc6f374bf05f3789a81284388be7694e3793617e35135427532c345368398a5f92a51)
(b 195
(k 0x22acc3d3b4a117e2f94e1c4311244d599d462a3e758de6894e25545888351c5452544d17d666918a4a9d63785f6889a2557e51)
(k 0xdea14a5071420d32b32c99888ea83d241c566449416e851524711a6233d25696a3e53a2a8ea0e2e72d5053752622ed)))
(b 178
(k 0x88d2561475370532fca24c8d33d09ec2ea695a266f1765f94e58a14223499594e838e6859074467a2262b10c8b1cec29b1ae859628984f4ea4d29d7f31)
(k 0x1274fc4fda2698e65f99ca19c680a0e584bf50d3149e166fa2c4566e93a2296885d85119e86bc4d1742e62ef)))
(b 116
(b 83
(k 0x2853d3149b22a9e817d16ad2dc6795a536129c1172b568ce5b94e3abb423eb71d4be5398a4e89b31)
(k 0x3d18a4a96e398c525482691bc4d1b4f50d2378e64a9ea4ad3d584f5428ea10f439a46f19c7325c9d98944a710f3d90e4b916a1))
(b 126
(b 179
(k 0x9d22ce308b1ce870f12d398d293902ef09b4c8c66292a4491e4f81cd6687204993b4c5348df33)
(k 0x131113b0a3e8794420626378e6cf3b4a1102788e28793650898a1c9f26cd2b31de959b64084f4e2694a5153d4413b6668b))
(b 96
(k 0x3446722d1710b45a2adb3f445b8c3f6226f9a6959613d46789a62285b70f116338fe398f6378da448789cc85b44db288ea7a89f344755082fab46f15c7f29d0333)
(b 146
(k 0x7f25cab1fa89a4e8f9de689a68702cacdfa262f177a3e27c7516495041e22595ba64a1999cca7)
(k 0x4cd6e9fa1e31c4c87ac4a122c0bab7508de62a7a4cc1c49541e673143d6625b0f4fd2747c254e2838de62cce2273))))))
(b 116
(b 83
(k 0x142ad4f4671c475244454bea0841849363aa5248d8417e12338ea48cc4a7)
(k 0x7104b8e642c3c9b3bc67489d48b021a853d3b467a0887a1ca710cd126c27a5987a2e224cd3f47c9eb8c2663b95b44219363d8b6398cf0f29e6269))
(b 126
(k 0x13d1a43f9b61367f87bad1f0ba1334390331284d2b32862227128491959be85820c447124417c9f989da6916150a6267a06666d8ea8b)
(b 146
(k 0x1749110e5ba9c7521ea09fa58849a048727c7b2c666d1)
(k 0x5396dba45204511a5411d450e5aa288187cc445a8a282db1cc8b878a70fe53a56d138e661163da84146c2913f4a71c67e8d1314cf614a714666a0c462a9b)))))
(b 181
(k 0x36c5306da7d3640a2c33895d24ea42888d8502bf)
(b 201
(b 116
(k 0x48c7d0f228828ed85490e23a902969bb4113387a3af514d8b97296a3e33b0f47d174b4ea8ecc4849fa409224b899a45093f61e7784cd165725c93205c711)
(k 0xb33442f966911c47ea1e8b92e45cb1689ded73ac87a3e398a612e45a04ab21d1d59a5acd))
(k 0x292a11338ba1645a3e83cc5451d610f39aec9599d7e83931475113150710f49b45ae2634151555346161c6ff2dcd15648b5b541045a56632d1fe87a835517e3e91))))))))⟩,
⟨(b 121
(b 167
(b 196
(b 117
(k 0x33ad32b2d49f2646d384a9324c51fc244ce3e952758da398fe117b48eca968a6c3e8daa099248a52759077086293c9154a2c36936325225491e1413a8ece13f816683292a516a7)
(b 125
(k 0x3ea7ca13151f3acd123c242e16493e21a591f4ef38506a7)
(b 157
(k 0x45d1e459064d98abf141b298ad10e147946548daa7)
(k 0x2826d2851d3153d1c269a826886a479126295b452e44194e2c9361f40d23b568b23c84d47864657394f4fa45b4851b3cbf1d4c526d3d0d49117ec09f5525c94315))))
(b 181
(b 182
(k 0x4ad827c98a53e054b43cb9)
(b 154
(k 0xb0cad330f42d1f08fc76b23e51f9ca7e2a5692e692a2c8cd1)
(k 0x89c3c8b693dcdb3bc8f9164f93614f91689b43e82fd7d5a50adca9182b0ada5090f29f22a4a420faad29c913052323e68922539d665964a1b48d327ca720c7d54d3cb9)))
(b 187
(k 0x83df5694f51d2d28e9d29e9f317574e10f994a3e22ec12b53d3e5a341)
(b 178
(k 0x23b1f1916090a65ca4f95153d022be4cb2e4b20a7a7b04cb3a5533113d7cabe75a3e1373d3051fa49d2256c126cc52840cc9b95a166dab5a341)
(k 0x28b2948d07474e34351347c1c717515578596e648c10539a5a2abc2c85284833e4b94f5b739045858a49f3294fe2e45e3aef)))))
(b 185
(b 117
(b 85
(k 0x12e4f91626657539b44ce5653d0453a66f5)
(b 99
(k 0x4b96489a7c7923ce3)
(b 43
(k 0x1dc19d926da6cd12fca7098c1cfa9f22e779a65f96a2b94e9103cb3e82549de48a0e53a3c4adb664a1e5395677899a3d073bcab8b9a68b)
(k 0x7348447936671b4ab1fca7099c5ca76da2c9720ec909753916ef))))
(b 99
(k 0x69c24ab3bc20d477aa1627c83aa96e8fa150702670d28a2ce67791e3bd4e75a940b2a7aa86b151c64ccc541d3e4b9925c85c8747d16506cb)
(b 129
(k 0x5a51752435244754850f3d447cbf524eb29c4857e75a3e8fc4a9455)
(b 102
(k 0x65c4c848e286aaa8f10d7792e459a264a1f2521aaa996898699550f21e86bbe4a590db74a1e69a2a6493132cd3215159992f45d0f215493a53f435de7d)
(k 0x22ea4c3ce34ccd104fc1cefa4a4aaba66172891648f455554c8a5214b9165154957e4ecdb22c41d3eef2fc5f8be4fa0f0f38cfad3)))))
(b 191
(b 182
(b 165
(k 0x1ea2925ce043145af52b5de8ad2c1af655b53753d3d77aab21)
(b 130
(k 0x56a4b0b435073d424355859eea0a1ac12e4cb)
(b 186
(k 0x121)
(b 116
(k 0x97c2d013d4529d2478a6c050bb29728a9c7330efa58c5b29730f)
(k 0x384855552545533097cce0e64a963d5334ae1e8b10f435de4b9462170f35d2b50d134fce108927a1e608fe2de9fbbdc333b2992a7)))))
(b 176
(b 196
(k 0x28ca798262d4c67adc7f08f5f9c6879a26bcac1f53e3797e47b4c749b677a426092b68a1a3f8a3484911e4db1fdc2a7)
(k 0x21f5d494b74351538c71856cdcd13061e5b9c32b0ef6091e9ba4a494e33896e314ad689c2e914f2b5a2839c321))
(b 170
(k 0x1825b9eb2138c14b55d253b3ae568997e39c3c5195a479368399e608e141cd332d4f33)
(k 0x1334c870cce2a929f2a0972f735ce344d1f3d4999de5395a75c3c2de4256a1e2dd4929cd13dc60bacb9999df07))))
(b 203
(b 176
(b 130
(k 0x11f253a44ad5a539f2ab30424ae951a6618a5990a56d713ecb)
(k 0x2ca77c942a5de959f238cef869c269a621f30f848a1494cb29ee13ad1f44c8f909c4386564f6429ba26609963ea7626428eaed7404e30d397afe1a989d733))
(b 182
(b 165
(k 0xbdb5ce9484f508b91ade3ea7b0f38c285ae478faef)
(b 175
(k 0x23ea530422e928fa26539a3653a4aa94a8f838702a55557e4c8b2a154e74982305a333)
(k 0x1494f51f909c3010ef35e4aa4adeada7614f13556668fbd49da9668a728f85fd94991d4604a28f916a51f422da68fb2ce9304709de65a1ea7346670d)))
(b 170
(k 0x24b0f4843261292a263252352d1390b5cf516f1f38c5957e87a468f98207547a8e428999614ead32c7d2647334c8f0d35b91e53afe1b33)
(k 0x4844e5f2909464f94f0f4f5333ad1f0b2cae1eaa9d29e9d68fc2414570c7ceb52cd33bcf9345ee87a5e0ad91a6689a770f0c599bbcc16b9970d))))
(b 209
(b 176
(k 0x4cc43d3799cacb759cd31524cd37c0c5caa899b23552a6d2ac84de672b3a703254c41af1799a1e1835568a3f09125879c25ba2683829d96e1047afd475544e668f8304a123eaa89964ad32da321)
(b 182
(k 0x1de999eeb8c5448eca1335547d69059aab460f2143d310bf91a3e539a20da8fa2c41942bf23cc10e128546a718247942d199c2468a1e9da969fa5e9ca1220ca126ccf23d3b0709d4da65a9e66f5)
(k 0x22e130f29cd14551f4acef0998a8d144d0747e425c9a6f74ec99a2695a7a1339ec94c1849d29c855657250b73d5323acccad90a3f01)))
(b 125
(b 177
(k 0x10f54d3255c5d233dcd14bceb16985a024b9de133496baf56053d8b9d76510f8bad270a1759)
(k 0x14ed3879de2d33345e167bc950713353a0e7b9a62636541d498bae3151137a835a9c9f3148f13ea1226ca5b9c321))
(k 0x22f3110f69a2e34e16759df25109129d28391e698ea999d715)))))))
(b 146
(b 113
(b 130
(k 0x51bee1f334242128b5fa7221850546aa9168f1fc4332537998a69da8717053a3ca1425252454615a84955625ba570b22a7f92292a2e1561313)
(b 112
(k 0xc9339068b28c970bea1117459f2d33bcb1)
(b 124
(k 0x13f7dc4c3e656749463fc3d072924c916509eb171f2898f94d6569fa667496309)
(k 0x419fc670419155a5397e3a56221ef544dde971fe284b144e1e7487c9f6a73a5de314fb2c4a14fcd33a4429d213550c24e92aa9e66a3))))
(b 125
(k 0x8bd24ef3049929cb111727d8241a5c399368b8754b92645b2445d3385829d3f0b495624999295b44107338ba568390742c9908b19e668322497699a28f80e6954fc2d62b7)
(b 112
k0
(b 117
(b 130
(k 0x5ec3392e2453949a4a8694f0f4850710d3fd2605f1aa4cff29e1e1cc932460f33266a084fc3c24527337dc4cf529622e4fd4d331fcc53982ba44a71e5630b)
(b 124
(k 0x45cfe95a7e48a0e89a6c0be855687c99d3293085958feab256a7a827a92b0f536a4287a82f92562e97)
(k 0x9f24ca72fd171565397eef0e64f9225687552473a09ea52cbf1ce2e1cd1744cbf0da919534957c253177cbd5de97)))
(k 0x20cc54547326a87922974247f0ea91a0e77845eeaef075849d23e94e7d8e7335fa16a3)))))
(b 116
(b 113
(b 181
(b 112
(k 0x8b2bb44a125c8319cd3)
(b 182
(k 0x4597c23e5653a1e7193662a8ca132429cef47a1e2f9c6972ec31481458458cf2b3e4914792ed1)
(k 0x109087c953385a12e9524f709b244ae568d6479424a90653bec19cde28c9787976478245d65725c670ec92a12a59093a6668f68cacd3)))
(b 91
(k 0x6889a6293635906ad0ae4db049525cb12ec182d19592a8f21ed3)
(b 191
(k 0x47a8c97344e343c0e968c2d0f56952fb099b451e272d11f2a37d92e98841aa49723dde70c5cd30d34a902709deb7)
(b 201
(k 0x7db44c925ca9424266d1479de4b92a70c5cd312ab7)
(k 0x23ad1555f692ccd392dcd34241097cb471a424fb8f9d29283eda284b0484ba4a32dd1125725999a445e1e45d1f4251e6484b91f17779c25b9a610a8f0ced348ce13bcc908369ade6765)))))
(b 117
(b 130
(b 181
(k 0x35a449331417d2a4092e4d92647c5cf90284b254a2c9125cae478fb244eb1d443425032b)
(k 0x2169119d091d445eca349cc7d033cae167ca12949228f14b8ba3e1168f1cc8525ca91451aa46167ba2622e8b18a934a47d23c1028b56886499532b09395a4666fb))
(b 94
(k 0x23b0f12a2a94ae31d4b108f8e962398ee91039b8e4647a56539927088f3847348c7c1cc8123e2e4287fb6d0f1cd232915f92a3e84a5e47833a3cef0732fc3cc98b848df62f45c8b9431d7196315)
(k 0x2f8ce8b0fb878e6db18a4994eef0ce498e63792a1112b9a61e97d1658b8c19c076e399a15091e526488ee0fb9197c9513380cad174586f1e4fb13370a2a87a14ef53b248f)))
(b 112
(k 0x42c5f44c7aa1689bbc1dd024b9064584ccc277708e71f1264a9a6294957092e48c0442d6ae3)
(b 94
(k 0x21f2921ea0a3e1c5c65942453e168fa5280b841de678b9d691a028fa5245c1ff1f2bc2d013bcd371a3d13)
(k 0x3a41dc761d3011d5024f15cef080ba5c26f1cc8a9d239c3c216e93e936e311f08aa2ede908f233c5d576d8750a53aa2b091f49122e3e8eae91ce6642d1f4cc4cdd284c5dc68f)))))
(b 101
(b 176
(k 0x38d96a925c3a61e629de478889b6e345d093bc47a9ceb3e4d34b962c1071589062671147d21384e31c683a668b3bd9e509f2b7)
(b 186
(k 0xa30b2398fa14dc289add0f1e48f0e603aa2d1e39b6c934ba7e1d6a724c5d14c7364b04648b24adc697a424fa82879d60c28b154b120d6ecb)
(k 0x2de0e539f32f09f4ed16a7aae8794e849c699891bdd0f88c745ba6684996eb)))
(b 96
(b 181
(b 113
(k 0x6d1bc6702fb061291109999427f08f9587cb8db6998fe34c8f2673f47e1215b1174a8c4ce1e51902718db38c7f28e2ea913f7ba1e7da165251f42dc611f8ea2e2e97)
(b 100
k0
(b 124
(k 0x17c6f0be378daad2646745c3acea29932339fc4fdf68e932e3095a45177d93288a3a75b44688fe92a9e33868bed0747e2e3c906cb)
(b 130
(k 0x45c14d95c2c914a4eb474a76d89189a2210b95ba4a924d3f116a711739a4666c1)
(k 0x22f1133cdb38c4462e45a46408ea5388ba9ceb19d093a5b61237da571147cdb4edc6c10f971ad2489d6459d25399697)))))
(b 130
(k 0x121a583ca9c919991629855dc665cad31205074a4a74247da45b65884f923534241e6a648c5ce6c1)
(k 0x4fa3e8bb042e64a4ccfb4acd345d8258c3c12b88ccd82e311e6d9c6ab9fe879f25499ea308f9730938db674a425a96265844646699f253b04b1878e297)))
(b 117
(k 0x29a7c8f1ccb11111cc8a3594e0e71f3bcd329e3a589d697031a5cae4f962839161ac972c4e62550745d2b13325a9d1ed1)
(k 0x770bd074ccc511e4b96e7595623cfb147156890f698384dea3628572dd62b929cb5))))))),
(b 121
(b 186
(b 112
(k 0x3ea8c951f240a9a328ea8c9da4aa0aad27c1cd32568fa3ba624ab04027cd502828a23a9f513519161f52a6093ecf04a9848b3e572398faa1)
(b 100
(k 0x3eccc32ab49f15c4707d4159e629da7ca06af2848295a408ea3284cccd3f6792a8903aab483378951578a9426f998456666f21dc6829f2d3)
(b 94
(k 0x869acc51f4cf0ad7ba46218fa898e664a248299e47912af0ee7b8d6918e66fa26218ad64b045055e939523e9428b94921c5b719e2d3)
(k 0x37d829f31441dee91a668b8ae5a9a68b4fc4316c8f095609064f98a43b8c9596ac9))))
(b 165
(b 176
(k 0x40a8c872d4ab264c5254c11de93a3c7f035bbd5a1b68126489608ca4aa7ca113e4a95a44869c5cfa419430f)
(b 86
(k 0x12b48d4f12320cb7779b67ecbc0d644dad5aa09427e9e25bc9c28cfa479124c92a60a0650b8c95912569830f)
(b 76
(k 0x1155e97264a32dc5e4cf40a7c3ea8495)
(b 216
(k 0x2b4a3264e32544a95a3ea5ca10ab7196e7f0ab459122052e5c92a5a851abc972d4b94794248cf736d3e4b12343d56459b6449924a9424c96a4050745d6e36d3e5f)
(k 0x47902a325cdf2e4b50ad6f91260a7c9528423d56509325a98a1a6b73148f2d4c92849f36ede5f)))))
(b 158
(k 0x142f123ca31164b90e51ab4cf14267adc292ad5192a6099f33)
(b 193
(b 74
(k 0x2255a874049f41cf1142aea0e56a030b06fa7d2b879de80a7e6991e6490f1fca121e81942d323d4733)
(b 81
(k 0xa103aab56e5198a608fe0ad80a8ca19990c314ab2dd825194265cc486a0650c1428d6e34932266b521ea33aa0acf)
(b 88
(k 0xf743c6fa1e649826996ea5a028b9b76f0ed8b93e4155a8396e27cb7679435b0f7939b680a1f0b0ce9aa2a658cb509ba27d824a847a8c9f2dcad2859f33)
(k 0x5f5ba66c142c2d5749512320e1e99946cf))))
(b 207
(b 88
(k 0x12f41cdf4550113ea7a03234ac34dde6dc5c58cdb50ede304ad1d4cf27cdb286b70f14619e50983174f8a2c5d27434c53bd2397a9e378fe45ca12b602314753049f284cb2b61f33)
(k 0xed2242a69e7a96e37a822a656c1464a0a2e21dc60eaa320c9f23e66cf))
(k 0x4aced464954f46b23c052af2267a4a9dac10ef7e93e046a323e66cf))))))
(b 129
k0
(b 161
(b 195
(b 81
(b 186
(k 0x58c9c614cca91cc8b4fd2d15599a8c4e582999c64a94254cbeb7)
(k 0x5dace4e6da7e71a0e51c644b666779b7171339fc4c49ce3a7c2c779534acdf44cdb93946a2a165b90b718ef4ad139f896acc45204c132d3d0c54a942a0997650498fe5d4ad166711))
(b 76
(k 0x14f4dca1a9e81895284f9306232724e7ea969fc1c1f34d4453f4e5de6d859a84c14fc8f99c5c305f2478ea3f8de599272ce9f0b050d4d9254cb78594669823b04c94fca32ccdd49e671f)
(b 86
(b 186
(k 0x1929d5095363095b26df2d063e2727b19926fa5a9706125d42719473f34c309f2999a6b7)
(k 0x10b1de89946649b6b3050ccd3f8cbace312785a5683be42c4b944844b2cdd3e49d5087fa7e814e43bd132d6085964eeb3f51342d4f1535da9e9f81bbbcb722ebf3338d2b11))
(k 0x22f3341d1342c4e85d27ca34a86f22583110519be7e5b98a698649bc8b609631f024e5a4b8d5429e98a1024997c6b224f541c716085b14c6b2c52ab3))))
(b 74
(b 186
(b 94
(k 0xb139c3ce318ca350cbab4c0e6b1a9a4e3588cc9e8669b7c34d22519932b24e9e9b26494713)
(k 0x31527184a94fc3e8c2274b12567e54a8cc924e0ea4a9824fc3d2750cc90609437587992a1d2dbe09581c3c7d15d444ed40d553661ea109327cb187b066673))
(b 176
(k 0x28cfb193051326e53d373051381854d4d219ea561d3338cc441f52b878589ce4ef9266bf895d8c6ca562b67a8cd4d570b1a9d0e1f2d)
(b 196
(b 179
(k 0xac9ccad1f42c5373061e8994f4ad13afbb407daea853744d664ddd21dd971929e26f3f58d7f5cd67119bad3f0629e4f94258a3251c3d07a98182499ce9ea1c3cef28ebf03)
(k 0x13987b050341caf9c69f87daba6aa9c64455136c851c4d154adda162a32ec2e49151a8632eb12180a0e0736cac4d32b4911daa6c0c518ed40c953f555398fea1049a846a5a93e58b061f2d))
(k 0x1670f4052e719924584aa6e419193e5423e9630f41c142ef1f526459064b91e43d632739e0c1df1993854d42589b7193b4d9305973f54b8790f28c8f306561673f49e2687))))
(b 217
(b 81
(b 183
(k 0x93a848f254b11625a8d21c6b1284953a886559841cd425d93a6d9525a92e4a8e358d3c4cd6e6da7e899de770b116858acce93a9564a91ea3)
(k 0x4aa3eed029f1159a168fa0f2d5f4baa2aaa54805acceb0321e75a3ed90ea1434193a6a47d0f3bd17969b6f9))
(b 93
(k 0x166b91d422d4249a266496e699628703950888966a12c45322cba759f22c51f284ea73)
(k 0x2066998a5d9c48f3649d3e476922398d22e9ba7c88cbacd347cb13a93a2ec588d265c65132e566890d225d2d445964e8ea2e40d2932270a3c8eb19598692742ed0e499d5f2a1)))
(b 228
(b 52
(b 81
(k 0x11f1d56ead2ccb1284050cacef1f2ed6e93a4c7f07cc9d575d8ce9f88b97dc63faaca90754fe3e339d2284fea3)
(b 86
(k 0x16e71ac440df289ab44b4b38193a5c9ba3aaaa769b256893bbce37ca8449dfa899d695a0e9f9c61f2b738e3ec1)
(k 0x7575a85032b423e9345b04b111950a7a3897656962b310b4cd27609a662a3e232ef42d174b53f47c45967335096273)))
(b 81
(k 0x3a952bb314e32b48f24cb1043b04932d63e444f95d8feb7071a3df25996a1d4fea3)
(b 86
(k 0x38cd3314bb23c9d0c23a8aa5c9ba1fd0359830ae47524df2a1085b6ce37c9669f952ad0a1649de85a263e48917d6ec1)
(k 0xb74449f28d2d47c569428898285a3e8b126b3059a24f93a9264f8309d4b3126f95549f5088ba229f4cd3f4048f4a45bc7d8273))))
(b 81
(k 0x47cdb12d8f9b69ba4e3f9470b09ec7d6e5d947133f4569625094612d9ec7ced40ceb33)
(b 86
(k 0xeb99bbcf927e93c1c93a9e999c70b1d713192a5a16899a6b19c62c4b72b6671f)
(k 0x8ca84712c513134eb5b5553b44f62259b04ad1169f92f1f3641f2754493a3893349d17444cb4050b554eb41cfd509273f4f92671f41d8273)))))))
(b 171
(b 86
(b 186
(b 196
(k 0x50b14e62f0612cd929315cd310c2b5668a8fa32aaa6c9a6a307d6092ab7)
(k 0x16ef754d634851542d1306b34c8b2ddee41a3258926899932748cb1aa689a7e49845a4c8327cd9918b125ca327cd95ad1322dbe64c3c4e5535889fa6e7130541254d97b926e3))
(b 109
(b 154
(k 0x13f3dc2c65e93bf458c2cdb12658a7f33)
(b 196
(k 0x31555505191264891660886519624f95b1107324d76648865193e58849bf47541cb137a5f2d0ad519926d96373)
(k 0x7f62c9d0f254778973be464a9ee58d3c4bd2349dde89850b7cc187a7cdb21e519027b91612e7528ce97780766949c3db6ad12d97a266485cece9793812753aecb52f44e1efd)))
(b 165
(k 0x2de98a6eef41c6d93e71856a849f2ddef27089a98fe49c3c0ce9f939b6978833661f0b077daebe97a9e12f6724cbb1fe4e6495b4f5315054f54c9f879bb23)
(b 179
(b 74
(k 0xad3dd133bc54e1efd41cdb21693a6ee3095719425195a2b4e3609a733)
(b 195
(k 0x1527d194a112d448b148e1e9f96e99b041861e1c88a06187ac49f2e97295)
(k 0x13d4b4b92b519112329424f9ba6295a2832748c4498a2193f334b50760dcd0f254719723295a48cad6e9274fc44a670f36cb938d2b5d)))
(b 193
(k 0x5f224b1574bb0b465216778fe6d8b1224c59996e2edee7d1277ba1e8583661e97a9e4fd6e46086ad284c1254d399a2c41e46859fa0b17bcfd5f0935895a50a0f0f99a4e6f)
(k 0xf743c56a1e4fc8c8798a3f96e7b9c6979a73308a328e349c6f60a3299))))))
(b 186
(b 193
(k 0x1bc3134f5aced91c3cb306f56b249fadc1d6ea1bd825999733)
(k 0x4ccb7a4e18a9354cd337cd9879ccbaa2a93af6499a690aa2649be971278aa66b714137546649c6b6aca0e651cceaa5b850bdd1348e0b3f))
(b 109
(b 196
(k 0xb991cf4775146da8a9f8fe748c55a5412e6ba58c44399266d93e58dcc1fd764f8c517c77499632d)
(b 193
(k 0x1234bd3f314953dd071fa879be83dbc1b707939923154f2561f5b2830b)
(b 221
(k 0x141a1a2f0f4fd130aead33d5253187c8c839c72128238a0a49a0e408af4a8df27)
(k 0x12f43d0b45c51616a4a7b2736c4bd3f719de772162630f5cd55414e649db74f087d24dbad9de9f9274fd5543caac149539a1723))))
(b 179
(b 196
(k 0x515822e8812bdd28a9967d27c4b5828a9ba4a857b0495175765c860a7caf255968b0ad62a8a749726e81cef7454b5820e67f2245728d2a6f)
(b 193
(k 0x1311ee7edbd5d08a4a97265aba16a0f5b1bc1f682ae9970b)
(k 0xafbaaa238e7e5b9b6aecf5272c6a4a6ea8a5e9f87348d0b27d1993ba4859d214f6fcc61e53cf75bd5356d4344e4e8cd141bf2f57816a7d39abd374fe4715)))
(b 149
k0
(b 193
(k 0x1771563c9465d3b4c5204f70a1a7a327b9b24a98a7509f60aba991277b887a4cd31fcb727cf7ad907858304ca9f2b4a3172a199a2c6da1ea79da1a6b52b44f92aed0733a97265a86666f)
(k 0x4555546449db67ba2a8ba5e1d26dc3d833be460af22b0475464cb2e45ca86668b)))))))
(b 193
(k 0xc58791e58cc4ad2dc28d6e8ba67191291bc8932e7a508b2c3c691d47d32d1f41e62c12ea5593e5b9461b7074cd429b962d9)
(b 179
(k 0x6dab4b72a229f0fa2aba9ea6a5ca26ed28418ac1878a7c9cb73bce34a9726dcc41f66687a7a8999719)
(k 0x12ec1364b126a3885ceaa38b046b225139e9420953992ea109587ae6a0aaac134e621429bdcd132c632b328cb729e35a8269a4e719054f4ff3641cd825193d69c3d194b860a4e7d4856f1f)))))))⟩⟩,
⟨⟨(b 167
(b 100
(b 180
(b 109
(k 0x27eb2a9c4fd0238cf579524f1334c74c50d)
(b 85
(k 0x1dd5f3d3b4b12245fb3c7f)
(k 0x142c70a7709125797e68a32ad13f8f9a2212ad31c915382858ea727511a29949f97e63a92133a0d9551205213bc91464c73854e2a2ad2453d6882b67e50a1a98a929ea32a7048b84a153b468a75)))
(b 160
(k 0xaf4455a591c4639f2748aaa720c152a76397e9ba3c7c8ea3f96644b344654e7ca4286a6685a22a1)
(b 196
(b 102
(k 0x23cbf21c9115474ac40caa9a2a84b303b639223a9fe5989ec2d1947cc7284aae1)
(k 0x1fd6683b854907723dd270b3c8911fa098a0aa7720c879b89d224af7083ac5d1ead05fb3d3a448fe27a891fc7159b34579129fa02b127e9a9a2a28a2889325f868a747faa952a1))
(k 0x2aeb128612ad8a154e7f1f04dab66e5382aab5621d5430f0a72c942aba6e23e679f353284509fc7ca8650a9e1e70c2d01))))
(b 124
(b 108
(k 0x25d8230933132ccf90304f9a08e6978f92247a0edf)
(b 99
(k 0x2273544453264428fe29896398ee3d90e479068ca0e99b4443ed6638a278be48b88f274752bc774fe567782fa5c831de26bf)
(b 105
(k 0x2bc990be77a560af95c3d09435012651918517358ee4181d55e889ac9989a5c308d689895a05332f5135fa3c1555e938e91c5112741e4b222902af172aaa32969c289986569b)
(k 0x2fcae1e77a3e8ba263b8feaf03fabe7a3c41aa44551174b8fe3c8eeaf434b995a6c8f))))
(b 160
(b 116
(k 0x3e4c72f485264912a4a11ecb330422e3b3f5136094247a5c25e5e8793aa7)
(b 102
(k 0x24497274c70c11fd5218287a27434fd0d4bd174b98c4fd8e0ba4b1f435435134ba0c53)
(k 0x3e57a299064ca26bb2cc0b31d8a6c123cbb284e62a64f1fd061531189a7c1f31956a226091708cfd284304be66d0c6b3982a8beb318d19898679ac7ca847f44c7d3350697)))
(b 130
(b 180
(b 102
(k 0xaa3abfd210aa569da3e955909064ed8c3aa1231d2c1024360a96418b6328aa59c3c266824e9222a9da0fe754196733)
(k 0x26cbf4cc52cd64f97e49caf52c10e569d4e536ad0de35a1a3b8fe4383fcf4430ec6b4ad2e2452712bb0a0f0f1fc9d0bf391dd0d3fd36c1))
(b 196
(k 0x2bc9f1fc832841fd0ec507f2658248a624491e4e8508ff453a50659a56a7)
(k 0xea59a6c9f272a7a1a8ba0e62826d66517eb04ed1526f9725684ea6ca95eca12e57395a0c21819d82432746f2846b52d1f4d8ee4191e136431cc8f2a4ad275fabf)))
(b 94
(b 178
(b 180
(k 0x9ae44c14e441a7b1f13d8f97e1bf1f67a561025792298b05660910fb04ad434cf3b4431554f65)
(b 108
(k 0x8f9ace35313dc1a9d3150c1f289a994e8cbf53f0ad9ea6253a1a8c97adf)
(k 0x95a84a70cf7e9428f84ca84a73e4cd41d4c284a7a58ad419663e99a608cf304cd39d0c2a73d6094e07553a8419d362f8b317c3bb281ddee7253a1ac120e56bf)))
(k 0xa5ac54345c071a0d9c6b589068b8fe95c2cbf0c15fa928fa1a7081c5834159a3313))
(k 0x4da0c18e7d99ac62198231e2659a9c2a63b50c7d1ad825098a11759a5a7cd4d365e97e1bd3f15c6b37d6273))))))
(b 157
(b 160
(b 179
(k 0x14f251fccd15a5394719304283335497e9093a51853d3e1664c34f10c152912409662834348c8149d1942cce94976f9)
(b 177
(k 0x2b4a72a51b094ab6a254825cd6ad2a499a9cbb31682ed2cd3914e5f99a5d99f21)
(k 0x3046f025bb52e2d88629a9cc528cb31294b57aa098e5294e8792f0c176a4b1749cbb48e4214abd0a5bca974148c2e7175e94f292ee329cbe4f1)))
(b 178
(b 102
(k 0x23697274f52a4912668316c60afd0d2c4a19be0b2ed494ad9999e7ca36a3)
(b 108
(k 0x519bc9710ba99be991ea8395ab32fc12eb5aaa5529646f9)
(b 117
(k 0x22e688ec6b10c1f311649ea0e6f94ac9191a5cc51da24af53b646504f521d1d445292e59231a6c344574d902358de398f6bf)
(k 0x1cd2320c871fca927c3e64a6897e38a6ea31f2889da5fb3426d5e4198a5f888964bf51b3c51a5ab2a525f8972bd2528e123e5418c8974fca95e5293c49942e22ad))))
(b 184
(k 0x20ef50c960946990a3315257a864c04976095ab31c2a1870c250d4951952546a7143325c29595a679469ba3311)
(b 176
(k 0x129088a9ddaa3464730ed928fe8c8d647892a8d634cd4e26690bb51148d82d1)
(b 174
(k 0xdf6745c31d21aaa9c8f19d112de5194b4d90643843d2d62c949c4793331546299da3590695860a577b52c7328d36434cb4ad4ed1)
(b 170
(k 0x1da2ccbf1fc525daa799a4a889f2a313222eed4cd29a09724a4136afa08a8d062294cad332e5824f53f4a4f94cd62c9)
(k 0x344c13b51929cf105cd4e88bb6669b9be91c243d686908a72bd114843ac8da25e8a0a3260d2d0948592f9)))))))
(b 152
(b 163
(b 165
(k 0x20c53a868f9064793660a4e7e9423149b28646d12c422ea14b91e4191a4e9323eb244bd174b93e5d94653a32ef)
(b 117
(k 0x1667346c9f3bcbb23cb129c21e75584e65894e970879d67ac9)
(b 99
(k 0x29e6b0f324e14441f622879a225ca353c94419465396220d920e69d324a399c341d52e3f94e325a27794719)
(k 0x3bca714f19344bb2c4c90a73a94a2ca75484c7868b329c972647526ccd2e4b12ee4a8901d6aeff5199a62a465d9627e992e1))))
(b 165
(b 160
(k 0x25e5f4145cff28d29434a58e7194b4c7)
(k 0x123424b1485192f639a868bac60a1a9c250d465113fd4614156c25114a4b991b4507030c26828395e5ea5a17309435074e527465111f54260825e8252a0f09465111f562c9))
(b 169
(b 179
(k 0x2b42933752a7a59a65311639ba269e853b44c928dc32f0a770a7a5699e2a89ec4cc960d0519)
(k 0xa0a9c29d95556825295e98b840eb3d38a9257a4aad092a8cd153967211f42c6a64e9524cda2649465ec64c1))
(k 0x87a9c7d042cb6ca52c44b3089a5c39a2699c2458c461e4cd190a799a2652c442850689831a9e670968bf50714210b0f2a62298a1214f25090a24a187c653130507a9825d4e68c6572f1))))
(b 117
(b 163
(b 124
(k 0x9ea3e5f43cf915391c1c444f952966509fea796226e0f2124e9183f91e4b97e3699a0e58c346891ea789b0d64da5aa52cc9d4a5f317)
(b 130
(k 0xff174bc3f52e548e6478d6628a74343447afc486ce1cd07436a6434fe9f8b29367314c7f27e2f23)
(b 94
(k 0xf94d53d48414b177c8869fa3e58c8d2713b5cd1149d2f50d3f43cfd398c65388bc950d5857349d233353f5fbbc9e8a19fd4f39a2e3189cc3d4f1b)
(k 0x1371ba9acd3f1ad170a9a6ce653a861663998a9b22ea714e36939fcbf0f94f91e6297e22e4e98d4eef))))
(b 159
(b 124
(k 0x2670143d4f0852bc7f246824c972789432b3fc3bed2579fe2965a5cbe4b110a14a8f2465a879a307)
(k 0x45ce69b29c27ca786bbcb12fc1654dafe5653a1a3981f57f6542e4610d5957f174752f4450b50c0b99cea65f5461a8bc8dde58a5c554a73fe169585fcac7329e1e9fa5a0913498a632fe66d1))
(b 179
(b 160
(k 0x29efafd3e44f94eb34fcc907ccbcb2408da8ea1a0bf0d91a169709729d66529932d1174ca5e8ea16a9)
(k 0x99b2499bf49d45d0d0b1d054e4b99212f4132636ff49d0725609d959530f484c931a261fb218ebc50b12b6899224668afc7342d632c4c9879fef9))
(k 0x977fafca72cc4b4a74cc8ea26d17e99221c4ad2e4f9365294353474b187bc50b41d010592cc8519e1e1652d505929493a7f8a0bfc8bc8cf14ad2968976f9))))
(b 107
(b 165
(b 176
(k 0x28284a5691a7258a6b0f4a527384d14450d)
(b 160
(k 0xa0b0eb1c84c74a414e51df65e25ec5285ea252972147331e8317)
(k 0x1eb170e6073a0d564268a1a849630f4442d7091f61e27b414bcc910f97d54bb4a6421ea909440979dbb6caaaa7b0f49e2f23020cb250a5e1e09750afda212e50d0555385932b)))
(b 159
(b 176
(k 0x3bc20d0f4ba6684952a747d2b1f451a6eaaa96a2a12878aaa8c9726c8f90a56d1)
(b 77
(k 0x121494cb3fd0d34417ec9809fe435de18192afd4947e1e68d0484889a47093be1a7f8a728c7aa12bf3462f65121426660faa1425920a353bfdde41da335)
(k 0xb2bbd091fe86a129ec5c42ca42c49b6494e14f17779a204ba0c85529222aafc7d32cd128d0429546959413d511778a329da32f)))
(k 0xa3404c93f414664a968207551c5dfe929fb0914686892a2efd42c14aa942c85a0c362256bbd29077a8c7d92976588a3325c222f2143c3460e5f94f25444e110f39946998fe7787d344ea53c3542f5)))
(b 102
(b 100
(b 187
(k 0x10192a2444caa3a942ef1452a885a6b133fceaed0634b62ef9)
(k 0x1c3093bd2542c2e6669282acccef3a98eed0ef92a32478551d46931dc2f50f54b5de84ac6a1be42827576a2287a3645dea5093a7c8349d4f9129b0a6ac72cddf0d))
(b 130
(k 0x1210860438bbd5194ad4324a98a6a88a43635cdfa8346c1530d769e290a4a959427eccc58d0d3c5fe0ab17097658eb215150f769fb13)
(b 94
(k 0xed1f23fa0cf54347ca4a3eafcb10a1789fe7ec4c284f590c6c43df2a1a7e8da16218ed2250b285063b6263fc184ba505139aa0d4b0f9a09654d5da4cafcb38b90f45c13541bb67f1346d2942e1aef)
(k 0x445213b41c5964494a3e97e4e9670d3e41db338b8612850d274a9419098983ec34f138453233138d83a93b0d464f950c612cc5320dde7f))))
(b 177
(k 0x90a8539385514a4ff404859c27f899c75234650b77a031117e9387cafdde8d976518629428bbbc7f99992f5)
(k 0x24250afc7d2cd29424e11fe31a32809e31104957ea18c9c259a0ef53444ae125ea522570f4252748e2219a50964cf26cbb908285de4da5cc52eca3325eaf9)))))))),
(b 175
(b 121
(b 165
(b 191
(k 0x12337d2b34419f1b70a6e60c8407969b84c123e367ba46164a72b4c168d5ce30ad304f29291ac9)
(b 203
(k 0x2871737ceb3dc305a28f9c650a2a6f9a6a49e448e2e759ef2122a8f8d1859d6142d142e475703cb7c738fa7a4d956145176bb24306162732b58d5352cfd42c676b9d70f)
(k 0x892468ba848f3a47929cd31518393155616509d67a90b48ca10a9d24ce50c3cc96bcd41a6b945a42979c64c63e051879572b3f5ae21e68cacd3859d705)))
(b 153
(b 158
(k 0x11f518e645c6cb70a14a4e29e93608f9c6831b4954e83b2445936b28a15196f33)
(b 170
(k 0xaba64b72fca304f692d34ae368b14e95a3e50b245b8b30c4675199245cb75c4e94352b4a516478a128d4d3257e141a6a8cc94a50d1e54f33)
(k 0x1be91a6685acc86829e3e97a4e91a26acacc59d3529495be1af1b0c529d665fccd2947e2ef538c2dca7326aea4879485333256638d7efd)))
(b 117
(b 158
(k 0x9b324bf22c86a7ea493f29e666fc540d6a72ad9307)
(b 163
(k 0x12e949a35751cbf47c7324e989ee47e4655a0283a2c8ea3e94a265fa470f1299894e83b24a48a0a02d34591e3fa629f9928394f33)
(k 0x48cbf29d1541dd30110b475663254ea491d5f9be4c4e94f533455a2fd0c94a6e68ea169994e2aa8f46c7f4cce3204c9ab9a508f4ca2a94a176908f8594222d33551313c9424cac259d05a2f7)))
(b 99
(b 158
(k 0x1332ac267219ac1d0521b15)
(b 163
(k 0x46d1748d074fc595558da0a8389ac6e4a7eb5d130a586a0a8ec7c2cb0d52a6a4c9354764a0b28b28cb7205134fca721a409fd6733)
(k 0x14e68b7d052fd0122a4749934c812e57e8283990347598b94d515414aa97282c95a2f7)))
(b 129
(k 0x8b38cb33a4f544c3d60235a6e42d1b38d1e89d5c8ba031f099c5e8271d244fd1e8a96eeb)
(b 105
(k 0x47bdce9585654e4a0c341e69ab0d550516175d24a682c87b699a8ea3ae0b25)
(k 0x6b59b14a744c8f1d694c95013a49a868b7ceb3dcd71ea749ee75992a74142024bacca71578da3e93a1e8b7ab4e4a89)))))))
(b 116
(b 117
(b 94
(b 181
(k 0x256b93c8ec77284cf0bc7b99268a565f06897dee809fa292797c99e59)
(k 0x246f5404eb05747a2e9592b918ff7092269c2c17c59408e23ca7e504991e51e808db708f569cf447a4695a7e708f5384e26992b4fce134cb329))
(b 124
(k 0x1ad165f284771cc85091c04be8ea4c9924424622508ae3ac9140932a7)
(k 0x132549b67338c9b1237a9d67ba56809c68a9c28b23c1236295d164983ba6ca105f95a46508e28b4082e4d2f93a4f53ac949f2988f94fc714c67a792451ed1)))
(b 129
(b 112
(k 0x133509cd3f0528c50645b4c0598099d0650a744acee2f8932349d28602489c6e1)
(b 100
(k 0x1132d4571bc731dcd703bc04b23a8de6b9c6e1055a0a0a3a9ea748a1bdce138d1f3e50b0f79f9f32b44cb28f)
(b 94
(k 0x59aac94f529c774dc2571f7ca8442df2809ea8f24685a427f8ff959a67ea7ee13ad13)
(k 0x99a4c419174a474c2d1f71a5649a661e4932ec91a0285a3e9581d8f24f1ae2e8f6da74879ae70885932f73a48bb84f528445d0b7c9ea11f152edee594e9d68b))))
(b 99
(k 0x415252742d4d4959542a31734a6af906493b177ca4a70a02758ab15)
(k 0x95a741e5a64ba1e51992590a77493a38b843e6565b9d2b0848e56a32dcd79284cdd2a307195adc91709a6085479a41e4ea42c54d324692ad))))
(b 146
(b 113
(k 0x22c489d26490550c94ff5553d24a74ab482856a8cb725e3e8a856bfc97539327484d94e3fa2e6917cb73249724566e111764a1e5b9626994616e8334c45e16a308bd55422c8e2949124db24d2f9)
(k 0x28ce92ec48e1ef92a5013f497))
(b 101
(b 117
(b 176
(k 0x1110e253a3e1c5f269a5ceb1557b9f21f2730f93c9fe90a051798a46d1)
(k 0x70c0592a73e41e63a7c8ea8b0a18e8ead10a14cda23c9111e49764bac475ea6486fa2ef545a0219301474ff38cdf1b6f94b88392ec936dd71f))
(k 0x11122cf9384718f908ba0a3ae144d6e75c7c7194647cf922ce35b94e7591f0b))
(b 96
(b 181
(b 117
(k 0xf47919ce31177b9d68b0bdbaca0be4f25c952b494e292f73acdf45a5c4cdd254aae459f2d1097245724c891264752c91122ca740875c047f524e347c993e4f2c9)
(k 0x22b8499234752046d1547f244a925cc90ce4b8aa45a924891717c6f64ab42569d324151d5f22a932a10bb549f275b3cd1))
(k 0x9d0b350895c04e345dc29e88b2751713b0f7cae4d1033c75c248d5258a626987ca3d0f34ce1404e348c3ad56709a71d4b8409f3311cd6948da2c1))
(k 0x1648916e5591e68a7a69ab475966cf29c445ee75a46398909fa75b44ff4ce624a4fd3acff709a6c1))))))
(b 121
(b 87
(b 189
(b 191
(k 0x55e031b4cd0720aef3240bef9779a264c5ce91829aa9a8b93280848cbe85a4a66749d70f)
(b 185
(k 0x3bd5108fc05a7391fc43da67787ebbe6769)
(k 0x4051720289a768b9a3691076ba6689899b4e03490b29f4ea4ca7e758d74350f45c2dda70120eebb49f246d5743c7f3bd173ae93350a777a7e3faae648b4a2d21405573263e314a734daf05)))
(b 196
(k 0xb3909164cd34c14343be1a609a680c741f50d5083ab056646a72166c128692949d735)
(k 0x107144cf41549384285ae8e9074151da7a7c1df05405429e92122cef67a26b71236ba9a9084e4e73d8ebf49aa8e53a1a4ca3a68a5220aa6cc50d4a69227290b6cd13263e4d529485f317)))
(b 99
(b 95
(k 0x20ee14e51d52460a3a5989f2dc839a91729cfd08b999de4ba0d970d1414e5ae9abe45194e7ea6622ca741d3e7c883acd6e08b42c7cd73bd4d3e50725)
(b 199
(k 0x45cccb3434fd1549f13e41c146fbe453a668f9161032f1451d59891d05f221a8b29cd132483659d659)
(k 0x296ab31045b5d067e92ecb27c90ade5ca8ef90128b2cb4591e3f8da3e9d65c9f32508fadd1635d3e47847c4a8b3250705)))
(b 129
(b 191
(k 0x7cc85134148b11b7cc5d0714e609d2929173311f6f9d6a494e5fa2f0f)
(k 0x87a9b25294f90a745c1443d1d405a691a9a8288dc150f4ccd275ce41a71f4f922419fa8b84fa7b418788f77822d1f175340fad3c491f1d3ae66a9))
(b 117
(b 199
(k 0x11d45a1ea923c854d4fd1258ea920cf174cce29904fb6cfa3fa8262a3a5f88bc3d071d457205161c4fd1d53d4b94e59)
(b 189
(k 0x13d87d04ef13d2ca6ac488b404c93be9299a642669e7c8963b90145d0f9aa3a0e2290f44cd0a408da38924c903d488fe538e23693141d1640966cb29)
(k 0x11d09f87993293bd0d08bd96629e84ce0f354744ce6a38cf4e13e532b3)))
(b 153
(k 0x4345061b253e50112586a7a7c899d243d53a64899a60ef8ba9e4a2898b29)
(b 165
(k 0x12929c24b31829327d26c1a7252669210f69d067224a82bbd2341d394065259)
(b 75
(k 0x116a75498a4cacc266a935d0553c953523428299b2d4e4798a267892163a1a60a266d34948f3166b39)
(k 0x2929f28c8f13d8eaa432cb29923a3493ec5116a0a0a415524c89c955053bcb3116cb2c992a7))))))))
(b 146
(b 117
(b 124
(k 0x3e9d4994a4df4cc4c8fe41d362fc771ac9b4b9571705fa793291)
(b 130
(k 0x12390c1d4109f92a864b9623a94e5fc3c793fc07128d05260e63adb49321a7cd06467fc5c55d621ce2e9aa3619d211e646fd)
(k 0x136670933c9327f27c910e63f956ef0fd3992294a2e435dea91f20734ccf4fd2fca72961e9f84f642fd53c9f4a455c5dde488991cc914a4d31267e8eb3d29e3697)))
(b 113
(k 0xbb14e7c9069e96e89154912c445e3641a0e5b9227eb8431aa29f3173849f92e5bc94d2a1)
(k 0x54b149929d651548f2c4a50739c8a0ccd6e3f9a2649f4107295b8f23f92e64b841e6823a8629cc9d324d125cd220eb31d4831f532a1)))
(b 116
(b 129
(k 0x2a274ccc972dc7d23b3d41459a728792245d2e1a71f4056e749a447e7e9e9d27ea0a7909db29f28ea4a1ccdb0fd2241831c5d135b9d729)
(k 0x24aa13e5294f41e4998ba4a489fa539f207554c74ff4447921e92870a66227fa444c8f2549a2fd9e90f0f9919b7174cc77a7a62a453994b04b7))
(k 0x45d0d2dc435174592e22c7d24c830598b912709dc975bb3cf921e45c7929da229d9217c7929c711ad2ec1)))))⟩,
⟨(b 125
(b 126
(b 109
(b 148
(k 0x2665f0fe4b8ea71274546570d09f22c1fe229b1ee6624eef43de21fc55276a319)
(k 0x37ac4ef2d47727c9b24627a2c1bd16899de3b8219bd622fa5ca19fa43c7f49d3f34e06b2ab6a8a3e6f886964435123fb157310d2c8fecf03fd8d3f77c666673))
(k 0xb1116778de719d62d63e731fc3791660b6c2761a8c9323c921275c6127112661e97))
(b 161
(b 109
(k 0x166eb3319962a0f2d48539145a093336cc941e5a324db7acc4266bb6d92e64a3e87a421df2d0fe9fccd213b89704ba6c5f1feeadb02cdd61e778f27aa5accaa2909ce9f19)
(k 0x734c49536c36e9e6296a8fa7e539631907d88a3e4a94e4c519589169714e8c9624395609142a5aa760936c9))
(b 171
(b 91
(k 0x12d044b24c277ad47322cab2ec133a7c3cfd44cf75db444063a8ca82b285d4b30f38cef02fc7d266994ea4cceaa1a5410c43464293b8519282309a23fcce8a0e6fd3bcc90ff333dd2341e5ab3)
(k 0x24e1e64936b14cc8b068b24977e93e3f8937189f08b9fe667eb453f22cc925d36b3))
(k 0x7e922d12acb52c48b25c13e7f22c9743cfd599330298d6714f94e62916b30731fd664b94eb52ad2258c2cc9))))
(b 117
(b 161
(b 124
(b 199
(k 0x2149594e8f9373f41cf90ad2c8d27c838afcea53817ce6b322cba930fd45d1f43d7e0e65f21c9b3e56651)
(b 78
(k 0x167132fca73e4eb3f5071eaa59be9f87a8d2714b50725666505554253f959f31f)
(k 0x1367f23e556565f4fc8094e3fa4e8b8539f92d130f5318494a843afcb2968438a4592e82fafcf93d4a70d52d254ea099a1613613b417c714ad7e49089c24f5485315f966594081d1649529cd365)))
(b 112
(b 85
(k 0x2f8e6b307738afd553ac9d22cf9)
(k 0x122f53e41c46277a42272ef1cd2129c9d22d020409c63e772ec7b27ca722c87732541c5667c87cc5d0b44dde53895a4d162ec814e8248d2b33acbf2045d29e6731))
(b 94
(b 83
(k 0x19a39acc2c255484e210d0a4d8f27aa6218a591bc9b4053abf)
(k 0x256932551302ca4c9559974eb0b32ca7e539f221ebf7592a1eb611dc95899d41bc9b87926398aa4e92a7c862bd49ca42ab9de4e964258be951dd7e51))
(b 109
(k 0x9b99b8c1fe5aef4240d28749a2c38a4e7ca0e0593dc3c879f27ea0e4a8d4774985fa567e7344c8192a85ac2898b2cc51d4b6562730f7c94edb)
(k 0x1268b3bc3bd02bf44c3157e4aa3e459f2731ea409164a94edb)))))
(b 91
(b 77
(k 0x5fd850341c4c61e2670f48e8a85a129089b8ad04484de952e6a794e83bd4266d72ee8a49a26b6aae75a6a8fa1613314afc6f34503b2b844998a4aaf2b2aa2669765c62a838b341cbb254a781a172d)
(b 185
k0
(b 71
(b 221
(k 0x1ef214b4384e26289a3694e1bd2b3305bc7cb24aa5acd25a4cc4cda25bc8541426aa45c2c3140b2c92b150369c34593a2a87a4212368d3d079692b03)
(k 0x3860745035c6816a46590a642a2a06888590b62a26c9596df4485a239aa25ba0e538da4aa06a2a224ce5add))
(k 0x49c7cbb44d4505fa5cef22cb25bd54d112b2d40c2fe821666897e59aaa069692a51))))
(b 171
(b 96
(k 0x175163f8eb2d024d3d3e2f9f2db1f2c91133a90297022e2ead919be859c689817d5a792cc731fc9f999fad1)
(b 195
(k 0xb75f9ccd10495fa5d33093669028b090a1dc29699aaaa824aacc409de70aaa4a94e7c9b62829683a709d5a24599279)
(b 74
(k 0xe313f718ea7311366b6c0eb2342d133f57e3f9ae4fb4407962b8d7e5694344cdb4fd9a97)
(b 228
(k 0xaa64acc27e875992673071a4d7e8b1b4909de369929709371a4e99a269f9aeb7039acd3e6492e116ad2dc2f9167cb8d7e16ae3040afdde9724cdb44c2268fa428138add9a43)
(k 0x734facc793249712d3f65e9fa028fa4e85a462de66bf08b3892e2aa2d175332ec511d4fd44d66cd)))))
(b 181
(b 96
(b 130
(k 0x43d2337d1742d133f41fc924ea5a188ea192753681b66aad4247540cac126bf36824d7e2d40890a14c93a8baf9)
(k 0xe62eb8c6917edb04b1d57e2ea2275916971fc990ea036ab51e87afe560da691d5f2c9))
(b 116
(b 77
(k 0x1a26d1e46f154b7090be5a2628be5396e85)
(k 0x3447a2a99e59194b70398da59688459653a691e49515a4b90a0be855b83e4de538b4cf25cb74d425d8a3990a594e8629656144cfd15b2b2dc24c5af94d5a281))
(k 0x1a264ab4ef1fd331cc4c9f2b733c37916778fe6d99e266eb3e4752656ecd)))
(b 146
(b 71
(k 0x8bb246d1fc7949d2143c506723f642868a72fcc94c47999b4447cb286a227c81fe42b39893ab7)
(b 61
(k 0x45d0f1fc1645639a9664a7e970b23a824d02599095a7ab444cd26aa933909fab707ea5d7e538de3f9664d91744cfd166428fe39ccda224d550aaa04934c8e23a96451133aaa14f95b99f51)
(k 0x998e64eb44ef2b41d57ec9266779335552b55d212f93ab70bf4b93a39899afd923f85f325073e4a72756e27527345332b47f0e64e94e2fca73e5deb712b5fa0e7cb26a241)))
(b 126
(b 211
(b 112
(k 0xdaf911d4a8da3aa56592740ba8b4acc44e8ba458a23ab3c17d020e2812aa869f2992c85f9dc9722c7f24d9e551f23892a1ed4d43436be45f2c83fbbc932744349e3fccd9e69)
(k 0x24e8b1fc9506f1fc872669b719d6899543e5de498a2408fe9d0923693a0865d2b4408ea47afc2aa71b99f237a64aa97))
(b 71
(k 0x11684ccc21f3f426667313125666db09e21b3f47ce67c9264c5b69d15542d1f52511514e24a82ce8296ccd11679f2b7)
(k 0x1323d1161b440a2e66b70629cd7e75a74099aaa26971cc8b8fa5a2fc23e7340acc752648b9982ca044fe663f916585b6b30bf879166da5c09ecf408fe4c9f24a9c62fadeca55)))
(b 116
(b 71
(b 196
(k 0x24d8a7336c7726c544712ca2c1164f2c9c64a9c29d05f26e56538da4ab2453c862f84ea1c9b1b4534beaa9e42fa2e5621e9322d8ad10f65383d93c953b916b7)
(k 0xd15b9211453a36d552d1e5130732747922d51718556570938d2d6487cc250f3dd3f42c2b53a3c9172b44da22aa712746d3e4954b56f1f))
(b 211
(b 61
(k 0x812dc9d095b248b84864a4dc63993a56853cac9333c775bc7c1cc714c8de14f5b97d2b254c529c9b408da678431b4b71cceb33)
(b 41
(k 0x38d212741c50295b243464289c2cdb3bc64895a050a7787a6d8da36d3a2045f0f44b38d160f6a7042a06028fa9e5f33d6f33)
(k 0x26649254dd1946d049568da4b83450b335b8b213d3a8104ada333428e6859de75)))
(b 61
(b 196
(k 0x2544d5c684a5a688495ba043ba1a969d4990b72c9c66d9da688b7214ea6e85b97c8522d3365)
(k 0x5bc86ca5940d5439132511d43455a0754b8e765534dd4749d22e124e53f4247548579718aac251d4b438c84cf2756f1f))
(k 0x4ca5ce31cc428e640b24458eab72741029daac2c3d8a23448b1b49d1cc44cbe3badd02192853a8df33))))
(k 0x517192eb344c555323a902d1))))))))
(b 116
(b 112
(b 71
(k 0x1170b04f8f9c69d4045f3d40ab1f4a82f8bc10d027711c93599bb33)
(k 0x99bf50b44d3f0a74e99a77a163e87d17c1f5466675090954e22cb014e9ea0aa771d53529c2563e5f9982a93c5f3dce34d62a81))
(b 94
(k 0x11f14b4ea831511536966991c68a85538c1658b154e94e7aa04388fa698da4a9ea598c25391343d173f4ef38d3a69095c3e3e909fa719de858ef274f53e890c4d1f55cfd38ea275)
(b 100
(k 0x27f150398e67e30b351742440a9c990aa719ba308fa3c9329313f4e93f5e53335caa96a1223f3322e99cfce3a89391cc61544fa75)
(k 0xd333718aa779ae930d269a2c13cd213362c3ce63090a3a83aa3d3f20c8110f669cc8522dde0fb330fa349cd21215092c29fa42aac55c69d))))
(b 112
(k 0x24e90c7cf93ac7d22cef1f2288ba459661032b3bd273f5132ac932a849a27571f2ef34d4424d3a779fa90a27150553b9163f8ea154753747f3e8810812a8d23f9cd1322d6733)
(k 0xeaa322c35cfeab039c7c1fe7eaa827a747f3ea8d9ab529c0b351518d23e9164d89748ce33bd33087cfe666f9fa266813e9d6730b2a24aa113b293cd70b4398fe7d3a9322ea8d9ab3))))),
(b 147
(b 97
(b 176
(b 130
(k 0x53c4c870d2a32dc47afca51cc0ff5b495361ad254c54e8ca6edb)
(k 0x39a3ede54d2b8f81fdef4f8da02974cc478fe53a8c3994e809425f906b7136538de444a74f97e49521809113fd3126ca752c182bfb4c851b4663edb14e2229726ca722253a8d2b486b70f))
(b 165
(b 113
(k 0x43e22973250728d3909ca5c87ad94a66c6cb7)
(k 0x10f90b6ceb3f50141d170598da5298a2f5508fb6d0f889fa80a2e83834a1cdb1cccd8da0428b1f93a1e2772743d1b51d4d4384ae2294c9c95a4294c6d0f525d705))
(b 99
(b 116
(k 0x474cb0144449d0ea68cb05)
(k 0x43ae48f20a5ca3b1f4650105ca8e7e15387cfe228e9966f09718e0a9ca328e9f41fd0e2aa9c4b99a51895a8c9744d333247f4396e36ca34e5333253615b8da4f054450f41c54c94e6eb))
(b 187
(b 158
(k 0xa686abb29ccd44c5289a44a262c99b3d13688a268799b2511ead2265bad288a1ec1)
(k 0xbf2b52508f5d83f6a689b446f4aca34d8fd5f98ca533417ec17a8da889a26599b1d15a24a693f449538f75f8ad1a5051fcc1688c287))
(b 55
(b 116
(k 0x32480a0adb3f4d144cb7)
(k 0x6dbac21e8fc4d2e3aca76491329d1f475316d836e666344cad4750568a6c5da3e379a25694e65856c4c5267e93a6295b6cc93de0a14f1314edb4cd633de4a870db5694e28aad24dd68e9527d))
(k 0x53c948f2b4c112582a0e8fa368989b6091b66bac305b65d8fe6291e7b8c64f96e236eb25cc523c9f2dce6518d11bcbb5fcdc87))))))
(b 125
(b 112
(k 0x12d21d829f0897597688a3e3e8c2a510b3e824391899554a60992a7)
(k 0x13e1d6731f4c90fa7f5091ebd26c850bb24c7f29d4a4f90ad10de758ee4f8c142d1d3ad4a8890517a88c3cf742d0158850a431321f0b3dc633254e97))
(b 174
(b 130
(k 0x7931a9ca927c7309375a16a5226998a27599253a3a399462671328e169b)
(k 0x23ac12f426cde47a9a8588726dd623d0f7c90f53a8c7d49c2665f509015391a499465883ec2c874f843baca75dadc17d2656830c3d36439625183a4be8d2854e0faad28ca129d1ec9))
(b 90
(b 124
(k 0xfaa7214a12b4b9226609724295a398fb3f)
(k 0x9b0c6419628589b7b8a52357e2a73f398b14fcf729e36970f24189fab4a721e2614e6324e663997ed10878da629991b3acf92fd4a5c90a3aca54746f2e4873443294abf29e7ea3))
(b 83
(k 0x7d4ba9ca928c2a536852c42de163f97242962345333fd1f54b043447f214614d8fa66942588e65f87d5b87ba6c732fccd2c5520faa92c458bacf7344a72fd2e26ca12b4cd21c3453666a15473f)
(k 0x9f7cac4a326cbb30449e0a7fa2e85a3e23eff4cd82a93441f53e4b8fe266c1465053d5a25197aa5))))))
(b 117
(b 163
(b 174
(k 0xa9db415263b697ceb21d012daa1)
(b 195
(k 0x55da29fc6c4fd4e9093a62c7c2a71b90bf4ab9ee9fa3e509b699c240815bcf6426f8c223ba71024e8fb6553c4cb2a3a62a9e2f97317)
(b 201
(k 0x29d014444d97247a3a14e59a041654e7597e9d90cfc5f)
(k 0x32cc53bd4f17c888276ca7790247c84df89a729ad8454942778be9c90f32d8a3b81567e81194b32840c71b7799650a441fc912fc7d2494243a754f25))))
(b 187
(b 83
(b 158
(k 0x13ab72c49729c9b0a79f9de988be68afc8f)
(b 176
(k 0x17944d694b5111c42754e96b2d2b)
(b 86
(k 0x7ec6d1343cb12fcf913743e7e779fa7ca6265869584cd3b52b4ed4789d9496a6e8da3e959fe9ca9e7c8d146dfa12ecd314a73e52b3b61f53)
(k 0x4eb44b725cb112e5b8fea729e87a267f8bf9e9da958ef43df211ead2c4274b75fa9cc753))))
(b 193
(k 0xa11cc853446926239a44ad2dcb31e489061539f2a799aef03f92e611a4795290a6884c4bea527ca131522cb)
(k 0x1f251324b725cb329c4493e4991e7113d3889aa790b5393a910b38ba165084f9cc977784fe7a95df45f8e63f90e379d668a6292944f9284a74e96461)))
(b 179
(b 113
(k 0x9f92e7f2c4e33444fd92998f28f2dc4dc1c4acc67c9ee8394e62a744391e4b94eef)
(b 158
(k 0x13d41cef1925b9d24b84eba4ef25cb3694ac4ae0e9f91f2d14f99a265f96249aa46492e5b9a2958fe266b726c9323cb12fe7e81)
(b 176
(k 0x10f3a56923d074c4ef)
(b 185
(k 0x54a5af73f50f41cef)
(b 212
(k 0x50a740c53a4bda4b724461068a9cb14e61e5b92e811365389ca5c6150cb4879c6988be778327481fd3a74c3cd146c2fbbe9e27b3743d073be72a910f4fd024f52b54a6283ad23dd0f969de87)
(k 0x26e9d28497244b7064cae1e5b9d2813bc48942399121eec92dd0277cb42929d4c53f46cefb8895c3d333be7274aa47b864cb50f32d0795ad2779d287))))))
(b 160
k0
(b 175
(b 195
(k 0x2dca51e4296169d0c947cb4b32847f93a38d0e3c89d859d6a90914790b284f94eae489a523dd1346ceba9a9a1731b41d132fe6a858b2a750b1e4b98b864cb51f284e32dcf92ccbf42e5681)
(k 0xa7545614b4142c9b293a538eb4aca73b489a5a5c9d65363e948b995d85033f0e66885b9925f3ad223ac73509f307))
(k 0x41ca90ff92a0e87887cfe5a8113383a1e9113f3460e7ca1620f2b42dff31))))))
(b 157
(b 105
(k 0x2c337166a88e24b44fd0eeb2fd7a539a3195241368cc3d0282a2e8082053f5a67b0f465054e9fa85845ed296c945861e82a768da2f1977c841d70f9583bd0b0f41e4a20453e1643bbe3311)
(b 183
(k 0x2ae88c6c4393b0f45c7e8cd2c61e8ba363ba722cca734616cb0a7b69625ec1c14649b15665c94a5b93e479764452142d4eef)
(k 0x3addf0f40475c2c46d0723dd67ea7668bd428d07b49724091e2cca728ddf11)))
(b 152
(b 158
(b 165
(k 0x326624ec24ef047a5e4e47e3651a568396e68c4449ce68d9df21)
(b 183
(k 0x9d3bd334fc27473485424d8ef4fcfb052b4cd03344aba9093ab310f838bb23dde68a7e5193aa5090c15124ea1ea789d2f4732a542cb)
(k 0x7793aa7344b31cca32c44b8ca4294a77a368399655d1b4cd0f324a34e47ec864aa11de5193a8499a4097aad)))
(b 113
(k 0x978fa849b17cbb23cad3441928f849def9)
(b 212
(k 0xf52847d2b53d525394a4ff41d090989849d3e9a24dd671910784be45889d5395251837c447d32c3e8aaa7185424948f41cef5692746cd13f4ef41df263)
(k 0x1ea4ea9cb108527662838aa65a8492a0e77a12ad0989ce0a778509ccef90a0ef9))))
(b 112
(b 99
(k 0x8c9942f4429f3214fd33398cb3124e9f88f97d928593e10a632e66675c1c42cfa82a4a9fa927ca22232eb494f990bbc0fa771560a32882c660271840afdf2429769d)
(k 0x3e9f2a5214cb08744a74a90ca7c90292a424e865c849d21ced24206389c84ef4890e7a883253e48144898c5ccb444f54fcef274faa70619897a488859f5021d6659cc8124642b1))
(b 102
(b 187
(b 99
(k 0xf918e7c8aa528fe36bbc8109fa8e0a9d04d3f8ba2aa5a3f52d4150b4b902cb)
(k 0xc77794af932c9d075b1e4a7c90222643c94a53e53a588c7114f92951e0c736c94d11fc8f274b12046165a24ad91e528e24090ead))
(k 0xf54693b25222f94e46131c929da7ca62778a13e53b651de9293a7683fc65313b5431d2627793ab90a7bbd338c9f276a1f0b))
(k 0xc559a3f19444d12fcbb165888a266a1659a323eab4b90bb184c685892a1549555191957e5ca84416229088114477c66a666a1606188a6d72f9)))))))⟩⟩⟩,
⟨⟨⟨(b 113
(b 132
(b 88
(b 154
(k 0xa1a7699ab445d5a5f2451b2848923c46d1982a5e94a228e9f677a66cd236569428729449eca6da1e8b838d253721d478d8339c4a120c652243890e5f9d81d4e22699c28e325721c831d29c97e669b)
(b 178
(k 0x26b14a129c89294bf2b40e331489563297e5694e5f0713f9222f95a0fc5729c5f18c6111d062feafc8d1b37d271da329133b33a6c20d7e2f9124d9d23fa32cd)
(b 184
(k 0x4393ccd17c4d8e2748fe5095a4794e7bc04488ea6f99b1f032c5ca1224dd575057a95a2f6cd24417ca23cab5d2d7)
(k 0x137011ee47c9ccd28d3b2dc7f3a4df4bc0674da3e2e838be3f8915cc19ce22fa6d0729e033308797bbcd7))))
(b 102
(k 0x4ccea6bc3c871063a90e8fa12db2b410e832791e3fbbc20e663a82c9fd363c9de5687f9de4f1fcd743a8c8f88916c5f1ff1f2350e809aeb7)
(b 116
(k 0x1c71917d5a50a1c99a6d0f31499833ccc8d26d052ddc6859ee3c90577a4683)
(b 109
(k 0xb70cd2dd126289a718d2638ca559ae7f19c8d28c22437719460cf3f38c1c773444fb388be8c98b33037136662f8ce0dccd10c6738c3cfe9b)
(b 95
(k 0x14a7151a0cad1948f0591c4fe568ca30851934611c4ce9b)
(k 0x519d29111e87194a52dc43d6a5b90e890832dd2252956628ce518a143806a91999fca30e27f8833145f9990e7bb8d3616e4328cb5224ad1e4c543e3e61))))))
(b 157
(b 105
(k 0x4448336ca32dc372642dd224399a8b98a8b0ef85936458bea706f3a8ce2b8be459c6879aebf)
(b 87
(k 0x19a4d18a379362994a43877a6663077c3c6a99a0d9b111b6b30489fd966b9766d877d0d3b37d1b0658d506479f73366a2c419361d4c7495b65b9aea7)
(k 0x1ae66a2d112fcdb3bc8f164bb2dc99a1e418b25ba9c10e7f5d841a466d9fd365596e246999767f07f419b6cd459324786da1c7f3bc754948b2dd4e71)))
(b 167
(b 102
(b 196
(k 0x1aa0cb3165152fc750a1aa851cf5667689a56a2a870329d5b64195a0ea1a8b27f519969b)
(k 0x167694541d5b61374f4e4ad2fe4e9fd144d906899fab1a865f856c4cf145d470f0829c57e2dcf12b50eef))
(b 87
(k 0xa115d88af6639a265244266ed24516284514c237b3445a6e2268b2c48d4d968f29cc1471a668f93343d165b9234ccc568b744ccfe6b9764387114cc52ad9a14c3fb6d3f1849738d36b3)
(b 112
(k 0x6511682a3e1b68722c5f599c40be614590248ab4a3083998a7a669c97c7f45946a1)
(b 82
(k 0x111021a6d9a41994d1088a448b5d9564191e5186544443db67b946b348d36710694b4cd24516328e24cccb13465456220be7920d33315a2021d148b164e29b14c2670f4d9165f133518a677b1566a1)
(k 0x4cc1d506568be5d98b0f0a35091647a6662b44cd)))))
(b 152
(b 87
(k 0x31cd721c9b2dccd16e4591e66ccc32e666ba470f0a74398e6b94a05345c8d9aef)
(b 77
(k 0x21d766287f4d96eb325c832b435d762995a8b1164da661e2a311651a6cc717e1e1468777a9c4398a06534b5d4e65976d1)
(b 67
(k 0x59b5ccb0ef6ba2a1070f22d966ea8422d334d96e6898e779ee5194a6508b4da0a779baad)
(k 0xa7344592b420c4a4596e56822c836ba9ccd32d24ef1c41372318cf73f9065195a629a220ca31e5334546bbbd4e4d))))
(k 0x2b57e388a68b13322d9a56a0cab1eca319c28dea8990622c8f28d331647f43c756384092e655f84325d0f10f659fca3083658ae449ae56a2d36a7)))))
(b 125
(b 112
(b 102
(k 0xd31f64a8c6418c2468779fc4305fa1a2c833283298c5d44a442c8e2779124a91687)
(b 130
k0
(b 126
(b 88
(k 0x8cccc9504fa188717da63f926299c423e4f999c683)
(k 0x1de8920c3ee8a255de7f844926438fa5a610fb4e51b3fce20e6594a97319cff47d06990ef899224c9fe1a8d252956408ce32839a1c67205194491ab3))
(k 0x4c9cc8747c3f9ae2f90e82a3289089218e64c9fe6bac495))))
(b 132
(b 109
(b 154
(k 0x5948b141852266a1a71)
(k 0x6722c1c5fe19a711fd1674c6c8902467e7f27e373307d9fc754d87d9c5220a774a44fb0fb4f8fb1d4fe80a6e66292f54f5192262e1557d9c51966a4b0f03fa85222f9120e69f17cb522d9aef))
(k 0x66c3c7f089244a74ccfe3994a8fad49b25ce3087932cd388ea53ac40e29717c83308fe0a1489fc9745d4e3384edda7dc3cf73bc3b62e9781d5370f7dccc38b8d16c5))
(b 102
(k 0x133089899de4b8fe999164cc9325c8922d361267514c8b3a43286a45a66fb48acc22dee6b91b18d0f24c973a522c520c87a66688622d8c6236f74590653d0f27c8377b1cb1)
(b 152
(k 0x1cca112266ad53331cd121c8b24c4ccfe6892e339169b23c832541c49526c1e31919cde30906732961eb101f6a1399bc498751c48939962b387849a5a999bddec5)
(b 157
(b 108
(k 0x888cee30714b866c6cfd1bd3338d121c5270f)
(k 0x20cc713311b26a3299a248b39acc9322e4da222ac6f27c8325c7503aa0c933fa2ce23ec1fd4348d3345ce649acc54d0b3361e20c7348dde0e75399c4445e46859171fe668b44b148f))
(b 167
(b 82
(k 0x1112846f31c19a53388be9991213338c3d133dd36b321671888a6d0b2cc71879733350b22dde1c4a14b41bd9a4dc444893638ace66c5)
(k 0x4cd2d38cef19a1cc976290e266e35893711043ac61e0a9bf4e633c3c0df3f39956ef66acc5245787a4e77a2cd11334d887bf49b58916778669fb0f0de8785f4596733122ef26d8a93))
(k 0x4ccce59b8cef0fd7191677b14d1)))))))
(b 132
(b 167
(b 196
(k 0x20e3aa5a87a2ca7115315bb1f08b879c6bf053a8cea3f9022847d29d3e4c97e1fcdd08b4f9c62f8fe752fd1f26536b3)
(k 0x18a8b1454fb6ca747ce32fca3127599c69797eef0df8f88a539164ca0e5f891a7ccd264ad0835f98a53912569d6930f))
(b 149
(k 0x47e368b0fb0f27e83a4e9d93387a165fba40cf7b2fd699d887cec8aa831f5cc7f99b8ced)
(k 0x10f3a4ed22cf73bc8f1d25298a539125689a92ca41c66759a4a7691232841bbc89529431d1662ad2545ce314ea14651a26912568a21d28b36d3f38c22ce31889b0f292ac838accbfa0bbceb05)))
(b 102
(b 167
(k 0x8b598ea5fc9ce94553f10d1f4b4a314f6d90696a3e5f826862969d45d45d470f10f4bd3f3a9e2ef0244fadb599da1ea2a4c92a4fd0f13c18b447f0761e9661bc4f328fea34e4eb33)
(k 0x1bae9074bc48d376b2949b7074349923c4681d567414952f828ba42cdf43d3f78a3aef))
(b 152
(k 0x1949b518be3392ead3341069f28d5a50bbc2669b17d4f7d942d11fc47e6607ea6e66fb68a0e398509664a946fb295058784b4ea6f27ddec5)
(b 157
(k 0x87ab43a9ba5681d55a8345cec629de999233ec813755a28d0508cb34eafb48d4d234a5375121b6fb1cd233facc9912a56a7e5261e97a02bf)
(k 0x999be8b2d37428dba45c7c2476d6eb445196a438134e64d90e2fb34ad3448b3aacc629424a8fa134a131489255664c87d285a27f))))))),
(b 117
(b 121
(b 191
(b 169
(k 0x23f3d6a5313e5330292485ec5d332286a428fb49)
(b 189
(k 0xe70f4053f45cd12dd0744c3150717cb244a2c1566a0e6af448a222f0753cf929cb23d)
(b 89
(k 0x14e839642ac9d2c8a33d3a4325fa83a4677be5150399262e50e2a99a2674a7b4913d3e4a76f839c762e8391b41e6a748a331)
(k 0x3e53d43c5f2251341cb288a7ca3a9aaaa708a74d51f3a51d2ca6fa7e74cf448602f92cce549))))
(b 185
(b 75
(k 0x28da45abbd3907f5a9fe64a3ca70fe53b5c0a2cd5a989496029d)
(b 88
(k 0x1314e4c539c7c9cf2558439ed2ff)
(b 218
(k 0x99b156a4f9cc8f39cd727418d2e68a9cb705f4b8ce7391e3a845c829fa34e65b90aab)
(k 0x31a9c5914c7b26cb722413aa72aec298912c48b4d542ad2e7c96e5922499cc44552e5b9569aa676146899cc4f97f89d4fc7fb5c234d63baacaba67319c88d25))))
(b 197
(b 169
(k 0x47def3d32517455074044f5618aa7283ccc41d5ee7)
(b 199
(k 0x5bc1d5b384672ad3f0a7999c301)
(k 0x1ee73ace48c8b2fa668085ba025d1547d29ce212f1f3f475c1c39d3375c25314047b250c953a3e7b891d262a808b737cc93ac4fe1283bdcab48e7a12ea741cef45c1da92389ce6622e92c25ce8d)))
(k 0x8d2887b311d42cb252a91a3aa240b52e6b9c271))))
(b 156
(b 185
(k 0x11e751c4493e46522c4f8fe9d2427cb5c59a1a53a7eef0c9af92e3fa7e458beab0977c9c668a7e7fa1315)
(b 191
(k 0x115345074fc5392ebe9169d22a929d27cae483cf41a32747e9283bfcef)
(k 0x1ae91a2e525178ad652149411b15578fa2a2af1f61a558d11fc9722d73412124ea7a3e9fe559c67783ea5c9d2acc9345073be1a0b2b0c34ff424a89de4b9c668d262b35)))
(b 146
(b 165
(k 0x2c4589262cb174f4e929e470f0738ba4e49adc2a23d4562e8fa4e252b126c7d4547f24e46c9049d46a6b9a865ca46619494f51d4e5512a29e8fa93888498e71744652ef)
(b 66
(b 196
(k 0x9f06358d4e599728ea4294a5c88a7a49a2a8ea5290add07)
(k 0x16f0f50c446c6a1bbd0141d4b1495b95625d534a55726ce68e83fe7b295254356438686565495ce7a86c451d49c6c5ce1a21aaf29e1e27b1177a3a5c839acd29474b929da323))
(k 0x253253fd1516225c49319362996f634351d4f43fd0d61a0e751c48e922889c2869fe839338a8e12351d3fe5230d0111b539ff2911d91a37111c67b21)))
(b 126
(b 165
(k 0x9ca3b1b4a4b747d0f22e27a94aad318d9be934543ea3e8aa928e88dd647d524939e8ef46e5323)
(b 120
(k 0xf721c9b27d2313331a368b2ac930ef2182fc45264597297099acd298b8489c645aa2b32ad154a51f8e82d10551245153fd0d0e34baad291f48da2a2e9fe8ea1a7093d4fc9fccd4377ad62273)
(b 75
(b 201
(k 0xef27c467e8dad42368ea6a7fb849d1f56a579cc9326a599aa3e93a8ea5c759728e83d1f49d889eeb7)
(k 0x11d5aa44aa9095864a98846d6a5ba6649c45c209d3996eb52442d25e3b65035566732e66a7fa2616b614c63b51))
(b 66
(k 0x4464725149a8c342668dc468698a92e12e42a2b38e9aaa092226a6ad442de2ae13fe225cd844d6663fa2626a79c4529475de459c60a69f2d4ab22c70956938d9721153863699c456f3d)
(k 0xa4a42973bcb70f77796eb538ca48b72668da1e809cd135a9593ddc711)))))
(k 0x8dc44863fb8d090f33c8fec905f3ce369fa0e64a2c5261ea0a527b99213da4cd4f91762247cf94f63a7305f9195e89a0e5894ed1)))))
(b 126
(b 177
(b 87
(k 0x45aaeb9524eb063c95be75cd447d727596f1d0fea4a4273a2675d34475358c9ceb3)
(k 0x13359c6499add1531423f3563a225991128c446366f96e65d4c4f623237c9ce591276f93aa6a2a4996e709941fd6a589264e9565c899b7cf93ad130be9e9f3113dd6e7d))
(b 153
(b 112
(k 0x236f34fc7f2669aa52939de7ea3ed51114f4fd474e244c8488849b5ce27b9fa44962419f2033ac67b1b79845d0cb13dcf92247d24e3edf)
(b 107
(k 0x4dc5c8920c651197191777ad44b8ca41a32448fedf028eca8dacc9d3492e1ff1f405094658e71)
(k 0xb29c4a531cb12361df2328c4747538c6d666598ef30e65886293e45bbc9b2c41c4e63596244a5d66df24cab)))
(b 165
(k 0x12344465adce70e65894694877ad47f21e779c55e3e9260e31b2c56f170a32c49b8da2e11b88cf51591a423ebcc589724596623f1949d175b85c96a59c8dde48cb12e4af24e36df)
(b 87
(k 0x6fc74c298e3ecd52114d798b74ea426e91e55cf44bd138b89ec6cef14713799aa17259a5c8b6f8df1fc35dbe5997ceb1669e8d24e94a44c81639c56f25)
(k 0x5a9d47f274ab2e4226dd5362e7ba3e124252754d889113bcab1fe6ab7)))))
(b 102
(b 121
(b 153
(k 0x976fadd0148cd13bc37d6e689de8314c1652761a36779ba9083a98659225a22829db7d015bc4c4a4d761a029a9de35c894cc7d1c49b8b9baa3)
(b 87
(k 0x11341cc928c534047f48c18d6e24b215192e3e8f31f4fed710d899be928fa388c6027ccd6f258087d3fa742274131992298fe8f)
(b 81
(k 0x1d329274c31c47f28c2ae2e4ea023f88daac7f7482ddfa3d48d151fd019a8e31922eac9ae758e29187552471a089b1fcc91c69a2466f8f4ab1c66b0d)
(k 0x45caa9de7fc74e7324eb11b8b8fe5196e6f9df291923f9ce8fb2c32d6e478fe4e8658f541226739ae4e91e7f14e1a71))))
(b 146
(k 0x929fd12519f2b9384242892a9f21c23e8f5214b8f24e9221332cb84f91067d484fec307f448be328e237c299c45f1ad4a4bcdf1fc6b29a7c8fe6317cfab7)
(k 0x16ec91fcd125c4b96e2dc7c5f1c423e831c56ee126c6522421a973e8ca3895e7c93a658619f46f47cd12bc7f64b9c91)))
(b 108
(b 146
(b 165
(k 0xe9021af5be87a4238a5cf328c25e9d48e2e90a1a79834c5d414452948d271f5156fb24439fab7)
(k 0x6fa2ec92dc4067b2125c535865c94a8e8b71d4e9534fa888e31914d52a42348aa1d2c92dcfa8882de5e9087425d968e9d4e30d26661890a1d6ee1))
(k 0xc90ea3250d1c53a33946309d249864a3ca3449c25b9a2a52441928925e1a093d8df32f4cc7307ca3c974e9c657b262e23c32e2e93a3ec94fdbee7))
(k 0xdf2d46b484590933e566528d64ec55293a40fab53f9f2309c22468fa66b51fcb928c834e90d3ccdf29512c703facd3a7486b345bee7)))))⟩,
⟨(b 163
(b 117
(b 161
(b 67
(k 0xaca9d414e50953d292530713388a2684893aae0e94d24206367ba527fa268e98a7e846cf299c24ef4e62e45e0f31)
(b 199
(k 0xb2c2662a4a1e779c5251028f9aea49fa7790945e62a70d78b9a287a3ec50758d9de749173d117a19ee99aa707)
(b 210
(k 0x2131b45d111259fc3cd141c28f1192a7a98bbc45e6277a0e8b266849fa80a1e8fa0e2c4f74ccdb3bd079f84c5667336e2e1f)
(k 0x87d6507505490a199a2e83cc49faf2a4a1ea09bf250a4c5e4a99a7b11))))
(b 121
(k 0x8b4350f0ed83a920e22d92a7a20eed33d4b290714599e7783894b5722cefa8a7a6294e0a94287c7434e3e99a2668a2e4a513494fd7791f474d74f41225fb6a7b2945e1edd)
(b 126
(b 179
(b 160
(k 0xafa7f1334d43474fd0a8a169e67c9429e5f2094b0d04fd3da687a6645a473d)
(k 0x69c4cfd48c86a7a4fc4cb4d2328469a2eae399ff1b1a618b2922e468f9fb0f13f40891cf4cf284c517d173f8934fcd32756e2029e8e2d345d1733))
(b 191
(k 0x2e5734f51333c265de699973919e9ec8c24717a49d68f9be6d9df4f)
(k 0x45cc523434d72629e91722cff43d3da09d6b93bc8ba1a96a2687a0222f4148d018f91f435d6cb2f265922a78ba918a2868323a85a3ea7a1174f4f4b2a7a4e4e23e9dad34c8db22d232fd4b1d)))
(b 146
(b 177
(k 0x54445c5a0cf794f503113f45ba0e6294e4db2ca9a663f57e58a46a5)
(k 0x13d24418a8fa44a74f6830f405073bc13d4f98a7329e1e77ccc4cd0169a3a8f8889fed329c938d9be77adc87bf450e3a949072ac75294b932d41a485bcccef768ef43e6317))
(k 0x5725c9d21c8f27d0d107868999b71737cbe4798a8b16e6998a48869c74dd44487b143bd72a79988bbbd3134d2321e779a6c5948813a51d435112743761e2f92e77b4e7abf)))))
(b 129
(b 126
(k 0x435453156521ab316ae913a6f96674c151d0ef6f9b61127f20c8b5b94649a9411199c358a6f89b3a5666d9de7591747c9d3bd3f4056ecb)
(k 0xfab7274b523c156d343e0aab9be99a3a7790223e748fe8b29cef37dba52b1cbb))
(b 121
(b 132
(b 178
(k 0xcba49363a8595399aed029e4a8b5ca2505125829ba7d0524c286a3e8b1cc97659196ea0aa1)
(k 0x1970d2242cd7265a1a6eccd0511f8084360aa13a5199385c9422c9d2268ea3ec95191970d8d9da45d014748ec34ed99a2c4353eef))
(k 0xfa893b422566cd23c204ef4351210f3fa6c9728c8318542df0a14351387a0e4791b4ccdf0cb7bc3516173252cccb3b4599330d375dea7))
(b 81
k0
(b 125
(b 99
(k 0x1a5a70f3b5191d477c349d2c4a493a6f96a309265898a08b49b14b52c4eb4461acd09d92859d3c9d29c6122dbef1)
(k 0x2ccb12942dd1756cb24d9626891e7794a04193c5f1fe2e75a02b72d4b13a4c566bb4f1))
(b 99
(k 0xd30b78c88b82966d749437e0aa2aca598ea8c84dacd0569b344594e4e84ec94652cdbef1)
(k 0x23d131de52a8a5b8ea2233374b3423dbe488299a67f20cdb48c9722e82a02878be74a2c6f66c9445d0f1fd2336cef6697662a264794eed)))))))
(b 117
(b 179
(b 160
(k 0xb2ccd133dd071d283c3c27e9e529ae5f9c65462e49c8d3f)
(b 178
(b 188
(k 0x4d9cc9f34e9e53e56b0a630b45d07)
(k 0x5f9a66bcac5360e1170720e6997e8b99e26cbf9594e1fb289fbc4cd2fc19d7ed3a7965334a54550735c95aba39bc4c33309b3faa6588aed0c4767699a534f6985866715574d395a630b))
(b 196
(k 0xd3254cb214d741c8908b2f94e8102fa64a727c730f8fe33d3c1ec87958e64f8fe9f898cb50b3399e611029f9a68399652c343dd7e7889b839966ba1ad148c0e74180a46e3)
(k 0x95a1645d5c3de2ad11e52302569b8a99b092fe46809e2e3))))
(b 83
(b 161
(k 0xa7a0f3344c4cea292a5296836e168b41c53cce6287c5c84a82989c6838eb2dc5ba9c932fe672b)
(b 191
(k 0x1d2b099e6294f0b3dd3f3fd07045ab6164b9fe6d91f5bcac09b87b4616b9a0e8f9de969ff170b75299a0d7b0ade664ba7e17f6129dde8795b0d)
(k 0x213513352d2c298a9485a2e919ef152f29283ac2ccd2949b8a9fecb10ba8a12dd2666b85bccccd809d66e9ee1fe913456532c2f9fe95a3e98a947d29e1741)))
(b 91
(b 203
(k 0x3c53f0d44ce02859fed753c21f294c9166eb4c84a662950b144691d4b9879bb23)
(b 191
(k 0x4050745d0b3bd0f374257334c6161338bd552d83a0241e1f651153be168b9333be0e80869c2e1f4f216999df23)
(k 0x16142cef20e84899c5d57989fe87bc4255615284cd727fa1f610355ccc5693bca278848e6687b4d073fc613bd331d)))
(b 99
(k 0x22c9b069458f6bf21ca741cd722e668d2cb31c86a1285b7422d2b6d8b729e669f84aee31535d412ac7387a0ef1)
(b 67
(b 203
(k 0x21ed34352b48d3f17f1d3dc754b4ff16e68887ca59a8ea3ecb424dd1177f96e71a5a7492322cd32dc7b99a7e6b8d325432a166ba6c22e2ecf4ae1ea512d87a16849fef1)
(k 0x8bbbcff38d0f2168b99acb4244ae1245aae7fa2683bc4e9))
(k 0x11741ca5504ef3fc4ce169faae7fbc523))))))
(b 157
(b 179
(k 0x35d6e21e99c2d172c59a8a936cb1f4ad2ecbf17e20cc52248f2b4a785834e1f4f424bf36d9ab9)
(k 0x46a62c710142d31206c253ae4cb087c8dae8ba525f835d72d332ccd29265a1a8ea5b3333e0219b3b31c61314b10ef63a9c7d10f77afe1741))
(b 132
(b 121
(k 0x293294242530b308eaa8a450d1725397ea110f5f972659ee84cc42957e26a925147d465254b5093a877a94cb869bb41)
(k 0x22262a9481265291aea08e24c9025090e4da165a9622c54e21687b348726ca53bd1588b2cbf03aa2e2a52875091a49428b265ae25a8ba2c9944cff42cef1d59a0ea4d284871c57eb9))
(b 177
(k 0x1153bd4ab7374a70d7779112c4d729d6e5a840899c2e2275962b766936cb13265b1cbf)
(k 0x2c8ea2f88a9d57eb91726d8f22347599996292d78789793d494fd4143ddec717e50912489de52880a166da2cef66820dfe88b35961498aa5285a9422d4a88b359eb7)))))),
(b 181
(b 95
(b 162
(k 0xbd4344ad0ba6a2f2125e85b743fe42369425e95a3ecd4908c29a8419855a32a162bf214bd374d4da4d4fb11)
(k 0x9ab04a6a6a9fa226143c751a2afa7e878eb212169a92942d4d4d4a19087d4d57a6e8508fa6d304ad88d747f2527fa6a4d4fa528ca96a7a6ea2331))
(b 83
(b 162
(k 0x23ef145cdf3dc44e6a6fa6e97bad0b2c6979ee27f5f21e5685c4420d2a4450b51942d1)
(k 0x4d55b1129ceb3e43ae6a88a5a29d1f425113e50b1134f946d178cc45194e5e9217c95a485351f5373049f38622cf))
(b 179
(b 101
(k 0x43bcccf0fa309de6da76999c37142c21e56a299f210ab3e8f22863f79a6670a1667a6335)
(k 0x6d18221de6951f5174244aa5a7099e568f29a89acc4fadd0df21e0a5899e608a2984ad424d1305e6909a42695a36a6a2bb2b15d30cd4facb))
(b 173
(k 0x1a25389aa3304a924ca50a74394a499844d6ba3698e56a2f0313d3e9d63293e68af4418d11d535515313e94ea1)
(b 149
(k 0x53c1d0d42d032f42f626509e686a06eb)
(k 0x1d63094ef34a44b5420f6a1484d11a6ba5394a1d6a1144bd7999e47c7d1a2539d6909e68f9448bab2859d662f1121256ba3e8f93c5293ad0b4853598a0608375a94d129c9f24de6cb))))))
(b 100
(b 187
(b 95
(k 0x7b353a90aff0759ab84114a23ab1d111e61794e239333f90e6d)
(k 0x1414cd290a13a9026890a969f24388fbcd3342d1340dd6c313f8fa0287a567c93e043bcd026d21e8fa7e99a2675539332150b255a2f114a369422892a56842de709409a311))
(b 178
(b 177
(k 0xadb6cdf52d2b44c29d0378a0a75c7c3c5a333)
(b 77
(k 0x14cf3264df45c95bac95b4450813d0287798fa3fa06a7)
(k 0x1ba82a233d1bea9a16a1a66f10694f88a439ba538f661878c44c3284f929c9914e4cb74735d2628f92b75a0a818f16892b7c8789c4992054e89)))
(b 160
(k 0x26b114b4f9414435328290b7c899a1735436227f1321c485c44fa70a069f053d5d4385a5af3)
(b 175
(b 197
(k 0x79bc4eb4b450902d126699444cf)
(k 0x81374533acd114e689be6ea0a386562050b1c299345e681a244163e20aa1386561e2a12c4e18b88f9dc95a1642d2b4fde2a7265e6819d43e5e267932429d6529bb0d))
(k 0x899fd0b27d170bd4e4cf4c49f1f1037891f4154140cbd3a94a4c85ea64752961a1c43917a9894a8130c10ce279a8298a666aff)))))
(b 82
(b 196
(b 95
(k 0x4fdc3092429abfd294b40ee2e85c344a4c22f61a50a5a1d642436222dd743fe0285a2290cc487935204bd7f895d0535848a10ec8311cbd8687fc5cf744d0190853612e14362285)
(k 0x1e286ade67a946932c81574872549f0788ece25ea166e9961c50f3050d576227d098c25424a9964990f4247fae698a272152bac3a9524fb440cce21e2a11f662659066788492c3320d0aa7))
(b 176
(k 0x89a9c4867a9594e82a6b57226a5aa639bfc4d62286a2e7c84cd7586ef21c30de622273a19f253c3c2a69929cb620475135b7a9488a629938884cad210718ba9ceb6190edb0ff42626399eed1)
(b 126
(k 0x24c811d4871f477a267b90e6f90f44dd6a53e43fe267b9b61c61e99)
(k 0xa18e70f3bd03078c25ee206db3bd2b8ba020f139b7d2b21d4387dbd1312f779b64fcef3fe260f196a527d029b7de3110e6eb44c9987a035b))))
(b 73
(b 187
(b 95
(k 0x23e4a53e9fade88dcd0f10e8525280a3e1633d87d741630b9e9fe88a6af3)
(k 0x4a4529564fbc53521ef90f6214c91cc5352956eb09ea96124aaba5bd3e5595b1108361942528ee3a93e3d8589c4cb40cdb43841a94872050aa7))
(b 179
(k 0x256f1534c14cc4cd3d7793d849e73533c4f882ca533779e695a3e2848714339a669f2ac9987d750d)
(b 178
(b 217
(k 0x1d4a1414c30f18fa52659f282a7c50a063a9f25690a23f0565a52a7095c3652389f299)
(k 0x12917aa0a06f1264ff3e4c11be8b860d065622660d04a1a58a129e73051538fa662f6521071f4ad33a08284eb059c9330d))
(b 175
(k 0x205431f224c34d4509e282b441430b61843b0cf1106a5a09173c50b4d4c12150281a9c5053d61899c4e6a99)
(b 169
(k 0x1d6a52b4ab081c7d0b43a9c42d626d94e899027ca7c27b5d205619aa5211f75a1c9f5e9e60f6439e6614d5392068299)
(k 0x1134351f0eb869f222f0d4ca266589f29e0b3909cc162e97885ced174150d10770a0686a0ad13e652ef))))))
(b 64
(b 178
(k 0x86c4d332650b54d2145cf30a99f506538a799882c7e274b4441b73d829a26187d3449f4b4f978885a66f1889ba2c4f340d13539134ccad47d0b445335d)
(b 148
(k 0x4be0a90c4c14f57445764ca42242994456f4fc2cf709e2fa2253c5c29c9f2b53927897d75534d6ae4e6df1f)
(k 0x85a66f126427de2529f21e658a24855381c58ec3375354cd2d1109f5884caaf5d899e66f99210aa755c486028ba3e99998a547ca721c673e49f04197e026f9e68fa6696ff)))
(b 199
(b 46
(k 0x1a4711f485204a72843e94249956106855392a7537444e668ca1290a2e799ba1a3173dd134065217c851ce3e99)
(k 0x3ac0c43526449c25495a4a94e42b2cdd4c4a14843a9564f9420d2a9284fa0e2819d54ef121a9086750521ae9e69890a99))
(b 187
(k 0x1d70d4d50b384f9345290754a61a9916f7590e969f24f8a9688832154ef1)
(k 0x4153f2d3c50b2ed314d53f23e8c9f2a2a0a21d3310d8fa66f1374993e682858b127c832847b29c999483ac16630f0f12954e3850b43427cea52bc4c20a75494a4fbc4dd4d49998852a1442a654309))))))))⟩⟩,
⟨⟨(b 102
(b 167
(b 99
(k 0x1f43e92d06f1fc87518f7331f68a650c98f8aa708fb0519285be41547d4b8fe778224c67f3447b10e66cb)
(b 91
(k 0x1452e9967d28ce9292898faed4144b88623f2d49d2964a166d8753a4b310121b2c899d23aa8e66e1)
(b 107
(k 0x20ce108f998da0599ea92ad23ce14b9da3f9d4b332cf92a40b3297c9069899e8989b7091e790973a8f2a4966324a30b62628d1e3f99612ec91b4cb2cc7f70a2418da2478fe7d)
(b 163
(k 0x154b32324c9f48f2e4cf13570841dc33544e6647a0a90a1e77a24a9)
(k 0x385665499e1c2e94d4cf1d4cb44d321363a8c67928c7b065778ea8f5688f36d0f26c433e8898fab320c8f2e45c9f2828fa0767b598c965a2662464f91051aa24cb2ce4261)))))
(b 160
(b 187
(k 0x4144f17c9f43c4fe1a7cd6d0b071979da21b295699e6b12f38a1e9f9232521f13105929ea86a667ca8410b76a0a7c93ede1db0b3e517464eb3f65e89941475293ace945c51c167e8f)
(k 0x3865e86ba51723b3343ca105bd1ee9279464ba9e87a1b0b1574bc9f47457c950f8589727d3f43e1a43c4bea298a9f0b4b45f107b7ccd474fe2eed0df97847ccd4753d3f27e2e3dd1353c9f86a1ef5))
(b 153
(b 124
(k 0xa0a030d464912bcdf3ac282f96f838d06024392215f1b37c99a848712e9175c2418cdf1d61a97a52809d2f5)
(b 196
(k 0x42e5283a321d30145d46689653461aed07fa8922809d65095e15ee9244a13ad470920e748991fc7518c4f8ba1a6f8df4d5013a546f5)
(k 0x21701244eb3b4748c250a6a76814244d95a3137aa2e551617495e79)))
(b 125
(b 159
(k 0x113389a24791250c843ea26689ee3fccc8592e899a30f22e839d6878185333347e02508999fc7d225eec9)
(k 0x7b9429883591431224a186a3274c8404f598ff0d64a4a2aa1e0978fa1ac93445543d42f5))
(b 90
(b 124
(k 0x1412842aa713a61a828f77ca267ec849146474a128f9f2869214fd0d7bbb44654a92a0a44e1a7c9d2f5)
(k 0x1daf7518c4f93d4e91da3f92e748f27583b4f50fc95014d44527e75a3e7aa17050eb8da16e9519f321))
(k 0x10621ccd2149c5344c7946d0f0f53a666494a1909f23cb6c47e42999ea0613a90f213d4b2243055087a8d4a1514caa3091768fa07e8326c7717cca26c5f344ae0e3251ac7d2850ec9))))))
(b 99
(b 112
(b 165
(k 0x3bd3e7d51c7f424e3484eb1927092e1f5f64fa431f)
(k 0x8ebb4f5086cd666b2bec2125570a0e7d82fccd0742a647d8295c277809ee779c6bf41441cee7d92eeb1ea28aed1f4f714c99192eb838424aa86a9535415c20a28544ceb1947d0832a90a3ec15f71f))
(b 107
(b 165
(k 0x1fca32112364a0e75887d0481485f670c7cef1057dc2c8f)
(k 0x1d70723e659927ec14814043ae4a4297e47a0b093bce120e47a4a0c596779c2ed1365197e1073b3ae660aaa343cd125c4bb263ef50c98f851c7cc90be41afd0a3e8aafb))
(k 0x11e6342c9f344734cc414f98fa8cb926c3e57a1a2659990a649fc1926b4b9363fa42778e610537c3c7f264eb41d213e4ef51b7cbf)))
(b 105
(b 107
(b 167
(k 0x3e5a21f295b44ce4fa3c8920cc91f20b2f91d4a4c14f240a6c6d1922147575912478b24146d3b45968855224857c9c241a5c2c9c2418da08ec9429127c84f51e42afce938447ea69ebe502a3)
(k 0x70a429b27ced3bc8921405775c24f940906769dea31f2769de970e93e5293b4e35f83ae27213e4834b819e16ed3acf921677a0a749f2101416573f75c85468f))
(b 152
(k 0xef26c0eb0d42502a3324971332053677aa29097a6483aaf53d5052e06f8fa0c4f9a28126d46fb)
(b 157
(b 72
(k 0x1a2812648f1f6918813edb671a6cbd121779f65ea5c204f24190e22ee342d1ebf)
(k 0x974645196681295050a3759928f38417a870e13b9a281518be3d9064c8e14b890c1c2671930bed05084d0666e14d8338c2bf1bce3102d13ac0ed7a30921759a2a325d1e75))
(k 0x10523c6d4640ceb351a044d63e7c946bd))))
(b 112
(k 0x17e831c4911f47f224708ce41a62909dea50e12790e040ca49e77405f27783a522e15fa8c7aa427d97a9f)
(b 107
(b 116
(k 0x257013ba8ce31e48d17c711ac831ccef1f48ba1607589bd4e93ed0b51842cf23abeced4cdc60cf174cd0b3edde8f)
(k 0xfb71be43f9f2708fa479c68fa6c8d875a3ce11ace621a2641a5c23dea709f648ce142cfb7ca8cef))
(k 0x10b74be47f0c23a8fe328e23b91e4fce13bd053ed0f5fa8c11ee93faa4a5)))))),
(b 112
(b 126
(b 95
(k 0x10f1f4cd1153d1540d1b37ceb11347dbef512785a261fd0d09f1f2ee66fb11390a367a8139cc3318cbb24c2973b769d6670fe6701)
(b 91
(k 0x22d0344469c053337d134b51f10145bd444e0a88a16eb088bad3afb)
(k 0x121405da18a9478a74932350325420e02529da5892aeb1c68d855a2e0289a069687d87e9d404ed38d038f885bc5013b5333ee220e6589065da74414ed90a66a52add689)))
(b 101
(b 95
(k 0x76c2cf7226f540c7e9ea76a2a133609630b3d448a43030fd3c7b88a965da7e9ea1557bcce064e9842c46727616818b13b642459eb0d)
(b 87
(k 0xc295414eb4643b5ee809d68cc7c82a528ca2233916719da12958c047f346660d146a22b11ae430b0829568a29c911866629e4303)
(k 0x85a34511f47111575a067a8489c70b40cf5949643dd4e5d982558a2232eb42d9e692228f9167b889c7c853ae427a875ac55eed)))
(b 91
(b 171
(k 0x22245a24994cc4fb0521234d113345a427e8a69d9a2bb3249511b7aa8a899ee46cf7586427d8f747c9946489648949f6651a48126417632409331123a94a3666a7)
(b 176
(k 0x194cf5a4b4a5b110a77b9d2419a6991a436e228a9c682ca44cde26999e46c6496901346664a93afb)
(k 0x53994928ee34ca5111f4928ef1914e94ad28ca0a156238892a8930499ac28aa5a305194b622fb)))
(k 0x29c810e37ea26858194c2fb3d66630636990769f49d609a6588ed1cc871a52a414a7404bb344b10613450e458be9544bc4af))))
(b 124
(b 161
(k 0x429370f23c165f6348149da874a5023e9ee3892d1a5293dd22a713f174fd3dd220a78f8ea91274972147f14b1ce1e8b89598c758f9f542b512a2550f3ac8f0d69b21c7d3c899a1c9b5094eb1)
(b 171
(b 107
(k 0x88c6c3de229d9fc8b17c48e229dc3c25dea9fc7c0e6994e4898b83b9163fccc2831124a73237db44585f6a48fa929115391291)
(k 0x1ee912547d22c971b481185392ac730fb309330ad4e4bad41cd2a3e896b7d110f4e326d32539a2b1))
(k 0x9941cfd27e508f2b1414758be8f9fa37a1e828fe02cd261e899fc6f57c1ad2f1f1133ba1a91a72273173f51348cb20be5950b45f6af)))
(b 130
(b 108
(k 0x216790879e52a8aa328284b9024f9e415d5689859cc44d1b3c83cd4e164ca2aa53ed0302650a431ac938aa523c89d44d3f43d3324d1b78839a74ed27c2c69da7adea584bd8eae939ad1b4ce169b)
(b 114
(b 161
(k 0x22e9b2ac49a940e7374953a0d54a81a2424c8350c9b878938da0e7e89d50cab45ce691)
(k 0x133073f51748c3495e9193248bed430752847f21e4611d327e92a448e652887ccce945d3b50cdf3f4f546d23031e4ed))
(k 0x7927c2669ce2d0f1a55741dda7e92b08b9ece410e568bccc4452291a724bc55f606936bec9981a6cf50ed454e93f53609189bec99819ea266fb78a9c26af51cd3278894c7cf2a5)))
(b 94
(b 108
(b 126
(k 0x1e4fb25421e9d85887bc63689c450103ed75f67aa028d9be99)
(k 0x879bd1b2241bd428d88dbad0b1fa968a1759db0f404e653812d9cbee1ea12228d90ea49d6379e4ed3ebc424912478a7c6d1348d4b37a029b))
(b 110
(k 0x1e2136a1bc4fd40c6f22e1e7b9c72d29415b919fb152b6a1bc61e1f6911f4792749b22e167bc448195348cdf12b78a067ab4e1f1f)
(k 0x10f0ab90c8a5293a919f42fa9ceb04957a16668c238902789565294221e8aa94cd3c5da25a7d42c9b2bc912841db0b3dd018f8ed3de223d4f775a94f21150321c1eb1b8f99e8aa94819da7db3532c1)))
(b 148
(k 0x22c0e6f19d93622afb464e942c814150738d013de22b53ac9919a748fb45507295d6809ea7b932948449ef111a5191e488a3250cf2929114952744bad1b78aed1f)
(b 154
(k 0xe6b51112c6168aa94fb0fb88a3e55a3686a0a62a16cd)
(b 88
(k 0x959d67baeca50f1319060df4dad4bb3992b42d2948dd269c3c1cc9b4a4895d9ee5295e859331b)
(k 0x53b15013dca5334af26485888b14bb7894a7a99a7d88375932139788f255a3e7d3d4fb2bcbb0b53e9d2266b52ed530c255ac5e3112644ccae5d90e4194a559365798a85bace70f))))))))⟩,
⟨(b 107
(b 82
(b 209
(k 0x10f435231ee91a52799fa97b7c505eea1893a96d74564609b51a86d143d6349e1673c5cdb)
(b 173
(k 0x12f485274f40a128dc4c395a428bb1c147315dd590fe56779758bae487a4e77a9279a2ecf)
(b 191
(k 0x36b44ff434cf37c9d384909a2869be7093a778df30cd18b8b48b99277982b9)
(b 203
(k 0x95b5ce748d1542d3d38435e568b9c224edf42d2345cdb6522e739fe67aa21fedf3bd2b3850d6b8ff85836bfc799e8b43fdae93a568699e91a2a739d4344f3859de3dcc93fe2e0a2a326dbeb9)
(k 0xc928e5ed70f397a7b0b0db85a1e10dab986d791aa28a9438ba43593dceb)))))
(b 100
(b 152
(k 0x3cd3d11e3993695c5470a5e47ca414d1e37ac6a5aae3bb5c5355f50a5691a2e568a0c9cc95bd1b709631f)
(k 0x7bca5234bc0cf2f26e167bbcc1599ecbd058591f2b21e4dab277941a5a4e649a22377352d2b54cb5325433be5e35c9382c5c8b9d6679fe7ba5721))
(b 73
(k 0xa1429cc9f36ca726c4ad1731d36558e64eb452109f979069488982932b7)
(b 181
(k 0xc94ea73593045519c37e9a5c9e4cf)
(b 190
(k 0x26d2b3cb448319c9309b378cec9242559926f93eb7)
(k 0x4e93639b44db484d71296f9aeb7083289ae7f8cea69ce2146734652c91297ba5e16f0b46cc97984db446bb265613cc9136d12e5be1e6eb4bd490678292642cac275925bb7c6f39))))))
(b 187
(b 161
(k 0x284e736d0f21e5b9b651cac5ba2e9bbdc277029394610f3fe04a349d42060d4d3e5093b813ad6649d0c27696143534a546286eb51d17565671b)
(k 0x6d1fd7549c36bfcad33c0fec7a38a398edf33e8273828dfedf028a85bec73dce748eca1844285964e454e99ea1224b1204c194b0c30c47eef6d5953a0fea163830a74756795b05))
(b 152
(b 203
(b 190
(k 0x30cb95c48f264932dd85292619325ca245248f284a3788da7f972750b74f91e6493249936c1)
(k 0x1d562a1d2c932652f45cf741d631296197278aae1424c927578f95ac9112868ea79a0a78bbc3c5664d942828da29a8930d0291826ca378c7d2b48cff3a95a21aa1204793048918572d1))
(b 195
(k 0x7f50d350d204c75c5651445d41450ca36899277902b9157a9a0e9595352ca355d158da2e3f94745d4d50cc10eba499a60d4e4ef1)
(b 115
(k 0x146c74354d1d43bd27438a249ceaf1)
(b 99
(k 0xa3275271fd0d31c8a841a9da212f4e8eb5951851d1cc93bd273fae40ca3fae6e3051d6a1b028ba3e0fec928e4ef109960a2a93981519a23f88f0a3478dec31fcd14153a36aa329)
(k 0x28c811fc51273051852b26529)))))
(b 162
(b 173
(k 0x10f418ce779a213187d0cf73f94d19d470b32407f5ca84a3b887f324a398a96324d128e832b)
(k 0x2631b0fe51a630b3dc19cd1859ee64d044ad42a09dea38a0a8d3d306167bb0c1473d2d4c1858a5b24f743e56304c92f445d929ecc636f1))
(b 177
(b 161
(k 0x1294e50f3bc4e59294834a74654dc4ad1b9c9d6b211f64a74c113a7f2de977114d60af43bd829ea2f3123e95a1e77a7b41)
(k 0x4ea841d71f5453b594c43fd0452d418fa629eb0c1837150902246ef49d174bd2b14d6096e3fd2d320c29d2057329))
(b 182
(b 117
(k 0x935ebc52f5955903fa844a33ae4ff264c30fe1a4b91e4851146d345421de7f49cd11b50329296879a28292741)
(k 0x38a8cb53249b14928546a19ce7f097d058646d4142e0a40adc2174d389e29498609364bc52f42d290a31fd9282b0cb50c9478a33fae5429d))
(k 0x2852f4a424eee9889d4a49350c148121636cd194a3e93a36879ce97a4664926ac859af4c34a53909db88ea5ca860a142c927c671ee7f43de2c1))))))),
⟨(b 99
(b 165
(k 0x25d2b3bc14393c5dea8fa1642cc9849f64bd41594fd404fb90d543bce6bb0a0c451942c9f7793a5ea967d)
(b 160
(k 0x11942d21119a298285bec41a324cca555d194c95720d4e5188329c9749d575fc344354a18c7b25c7327c833e9825497711)
(b 163
(k 0x47d1949d0d29c324fe838c65194f1b2fcfd0995d8fe8f97e41831a74831fd4f33)
(b 167
(k 0x13f554c102ab06ab21515191f43e8fe21a8541946588ca6093e5d8608c4551f54f33)
(k 0x295192663ec4442429e1218e23336f97e8dbf42963298a4284bc414f0b90a228fa6a8ba768697aa2a7e106992fca70bdaa8fb0b3451f13290a6a3ea1a88c1e66ed)))))
(b 117
(b 163
(k 0xfb112442431b26476809625fa3f3d222809524f9dea792e5fa2e5f133908ce64a030714a3d92e319025f90a439624fbe49d0975f89f1fc919993aa7)
(b 179
(b 196
(k 0x61058a1cc2a52fc67204852cc3b52b438fe3887d98cef3fc2310cbe990e22f96283a7c9d10b4381050e99244691f455274c6a7)
(k 0x13f2119c9d1394c93a8d9de630977eafc87085be4a7ab90ea19be9fac425e82489665890e7793ac9))
(b 187
(k 0x99a651746cef0998592e4e922fb2c4f10819ebf4689327da0225a99769fb073fc205dea0be41ed321fe71488da348fe0c4b11545312ebf4093aa7)
(b 167
(k 0xa9099a153e4b842cab390aa9567254d44314c9c48910b9e90a83a3e17c8786838ac52e989522165347d334f82aac4bf53a049d14e2827114ee60bf5541d2d4291742d0729e6291)
(k 0x244a799c04a6a57073bcf90ff539de988d129e670b)))))
(b 108
(b 176
(k 0x12f5786bec5762293a5298a32849d2e104f88a964faae8f82a9c47d4b84315731907334250d4853153bb4438853a4af3ecaa2f5273fcfa8694af9)
(k 0x2be12552f50d12149eda5e94d484bd0a5908fa3a838c847d1d4831ed4eed99c1c0fcbb418e627c04155f24f92e709f6849221f67d294911554948666fd))
(b 102
(b 153
(b 196
(k 0x2a9ecc7244bf0fc5710c5b17c264811da3e7d9da3b60e8590941e56282371fd5710d65c45fa6303e984f5ae82ac4541294f52ca6260d0145d0b2181f954fe83)
(k 0x11737d0b4ad3f03fe177340a229f8754890e63a8cbf))
(b 81
(k 0xbaef12588a62789fe4c491768868dc7f7accc1df1998a224d4ef7aa0c77a2ea5a3ebf)
(k 0x204518864e8aa88922444f528c8399a2452df28d8f94646a769c407e434197e6b07e9def5928c73d4b3274a52fe1a12174a648d204f53fc55295da222ef3d54b2fc3fddea1a5295a9652c85f259)))
(k 0xab90e3ea649d07da7cfa4e8fd7c9cc530ef234af7c8f52bca944488a74fa13ae121459434a51f53283))))),
(b 129
(b 126
(b 109
(k 0x408408e3115042d4c4f53f82999c73194cb145133d0713f88b28c6140a46449f416e7148cef184a12184ce1e919c49b37c3bd0eb7398a669)
(b 112
(k 0x734ac448b24c459063e841c7c734a9a41c50e499062989345b2c456228f8ca81)
(k 0x22d2a4ea65053a473027e4696c5ce342d163e89338ca38f9de1164ea04691f49508b8b92e77b2e2275b14133749967f889c6409460d30f3bc7d20489274df45932b5)))
(k 0x27c2853e45a16398cf0f4fc8fb8c39aeca32cc44626538e6458d328d3f1cc7f09322cd2399464547d40c3c22d263e946398de53bbd8ad72d4b7))
(b 81
k0
(b 113
(b 99
(b 181
(k 0x4b44d85f994328eb7130a8291c64334de568d2828ca2748322d7e488459fcdb38c972753749)
(b 161
(k 0x3f9969e3a947315551915a5397e96b7428d3629ca32dcef98a72b3)
(b 91
(k 0x7547c8fb5cdd2fc5156696a2268c2c37516378219367f21c6f1ed665f94733)
(k 0xb314585aaa82afc116b3466668fa0acd2b4ed051b7632988d1828b759b5c999c6146dd1d4b36b86ec64752b4b35f9050fe828c2778ea4e9a59b51))))
(b 105
(k 0x11f3343c5ba32825d36651e62b49051b5d49438be19c594d916414dd1d57e1d59a710a76e936668ea7490a810b73c49b6e99a3c5d208b69a6e2a44c442ca0a74912768891848f6e90a91)
(b 159
(k 0x1aed31132fce2a72ec894541654e3f89a449e23a9029b27a8a9023a88893275a3e77b2ce2cd09b9196e3a91217ee93746a5191e91)
(k 0x14f3c51348c22ce9184f18887a3a93d2661a8ef4ce4691204f159a0acd))))
(b 126
(b 99
(k 0xdb1e286899b8e3e613bc3bd8a5a8fe6d9bc48d268b3ac1cd8a10c5f3f86a0fe358c89a3161ab3)
(b 159
(k 0x6562a6228a2ceb2c44f5329193d8f9d6712ca21f233bcb79e8c278a2b11)
(k 0x9148d573acef4b40df339e9e3111115b8de91845c7cb70c54886e228df113ae624ca542886f2a2719b69991689186227a9670d)))
(k 0x119099b151987916a14f51323c1a5424cc4cd430f628d158a6cb711162839ac5194a8185633329dda14962c3d410444df0f39917194e5550739996a599626dcc542f1)))))⟩⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker3 : ((((ClosedState 279 (0x40006100800000000000000000000000000000, 0x8088889ff8080008000000000000000000000000000) ∧
ClosedState 279 (0x8040006100008000000000000000000000000000, 0x80089ff8080010000000000000000000000000000)) ∧
(ClosedState 279 (0x80040006100000000000000000000000000000000, 0x8889ff8080008008800000000000000000000000) ∧
ClosedState 279 (0x840006100200000000000000000000000000000, 0x8089ff8080008000800000000000000000000000))) ∧
((ClosedState 279 (0x800042004140080000000000000000000000000000, 0x81ffa080900000000000000000000000000000) ∧
ClosedState 279 (0x8000040006100008000000000000000000000000000, 0x88089ff8080000000000000000000000000000000)) ∧
(ClosedState 279 (0x8040006100200000000000000000000000000000, 0x89ff8080018000000000000000000000000000) ∧
ClosedState 279 (0x42004100000008000000000000000000000000, 0x800089ffa080880880000000000000000000000000)))) ∧
(((ClosedState 279 (0x8042004100000000080000000000000000000000, 0x89ffa080880888000000000000000000000000) ∧
ClosedState 279 (0x42004100900000000000000000000000000000, 0x820085ffa0c2000000000000000000000000000000)) ∧
(ClosedState 279 (0x8042004100000000000000000000000000000000, 0x89ffa080880888080000000000000000000000) ∧
ClosedState 279 (0x80140006100000008000000000000000000000000, 0x8889ff8080008000000000000000000000000000))) ∧
((ClosedState 279 (0x8000042004102000800000000000000000000000000, 0x89ffa080880000000000000000000000000000) ∧
ClosedState 279 (0x4a004100080000000000000000000000000000, 0x8008808081ffa080800000000000000000000000000000)) ∧
(ClosedState 279 (0x8000040006100800000000000000000000000000000, 0x88889ff8080008000000000000000000000000000) ∧
ClosedState 279 (0x940006100000000000000000000000000000000, 0x8089ff8080208000000000000000000000000000))))) :=
⟨⟨⟨⟨(b 161
(b 187
(b 117
(b 146
(k 0x10f44cd13e42ce7a868732c61e7c91f344b71fe87a9cf931d4c32636a1a668896273a1c4b96e3fa0229a564d94e5891b25ca734626739f31d)
(b 97
(b 86
(k 0x215026289b3d29cf90d19ea62539267c9661a2fd649ee9539c878fe309c72b)
(k 0x31a9c693ad0b02ed02d131922599c63f8bb44c67859421663fd351b36c91285d69b3e40a2635d9423096612b11144f92ee3a1fe1673))
(b 90
(k 0x1867ee32ec475c63481be7e95b8d0ea93aca71fc586229888a46d4e759a291)
(k 0x7f9f31b404db0bb8dbf42a5c68f96e5d9a30b09b5494e7592214eb32a4e328471438eb42c950a985a2e7e9cc9982eaa4eb6d9c6648e69b0958da1a848fe4ac7314e16874066281))))
(b 129
(k 0x2a52e519f25b98c3ce225ba1d1d42c28d0e9892e08736a8c7f47844cba4898c286a62448189a8643a8dae8596ea7)
(b 99
(b 165
(k 0x73759763f93663cc487b5c0fea787b2ce3)
(b 177
(k 0x13aa921d1147446c516390f8e9021471b43a9d0b0fe648e636895cfd46eb)
(k 0xcb4b421f536ba9a54d964aa9d0b0972dc6f8f839adcfd24495758a546c4ea8cb736c519b65b92e3f8be529224d2554e71cc511)))
(b 93
(b 195
(k 0x48a74b10e658adcdf0712dc5f2cca921cc92d90224899944fe4e94644cff0717fa3cb11ac7f489b6a7)
(k 0x11131414902a735c6baccb11ae4e80fe51946a6d72742451b47a2658b2d4e85967190cb5393639962479aef9))
(b 87
(k 0x4c49d0c685b2cd709d8987f47a1644c971fd96a70fe6296225c6d1fca314636a054e10ea726d6671c3453976ad96226ca72c5962c5aef9)
(k 0x5d90a4d952cb23c812cc11ec7548971fd4a8590e2cd02a714ead9ae4796216eb129ce2f9))))))
(b 179
(b 117
(b 91
(k 0x38d7250cfcef2924093a509d6858e6c2ad277a0ed535ce11ae3bd4950a6e718e68591b709c4709c695942b09ae83a16779d20f750cfe931d27e6a85f2e53725e363994237c5f7795371a1731)
(b 86
(b 192
(k 0x3dcfa59adc29cc67f14c4fdeee31c24e9ae719525091ec9)
(k 0x799c698a7f1b4dd0b28442d3a549922a5c6589093e471599aa69276574a99e7398da5a7f9d2998c993a1e9f84fd673d71a5438d3393a8675a1674a1e799fa7f))
(b 76
(k 0x4c4fea9214951c4f927ea11f27191e5892e4dd4c38d315493a1fd427c877c34e32cd2b1d0ef38e1b0b)
(b 96
(k 0xb324ca90a931ccd6342c275525092a5990297214205724756650b245c96264b8c2e592879ee8587bcfceb43d0b386667f)
(k 0x632a485274c92cc9f2c43154e2cc972748f1fdd6589c625d724f84ea04973be167d)))))
(b 177
(b 154
(k 0x49936a92e505324b1)
(b 160
(k 0x1336fb148f07d5ba2682aec17dd627e95439526ba6685a9c8995264873414c99c8d7518eb54d3b42d4f3f5174ccfea1)
(k 0x15342d333245494e3e9265093a8b84bc4cb111f53b264e192b7275170955393a979c913324c52c49b275661429d25c4393681384d745d471b)))
(b 157
(k 0xf31be5c9d62568f41d1954b3d0b324b1)
(b 152
(b 158
(k 0x1c31b3149b28d331cd4901ccfa975488f538735bb3c46cef49ee216f84a7331a4851a6c734ea1ea1)
(k 0x92a9679314a9c24b509525424d2624c542779c26107d53a7409291539365196e26d3a23e734cd314fc9b50d4c11e9728d9e1fc7d185427c93ab9))
(b 162
(k 0xa19f9ff2b44d39574d11f29fc3c54b8c2a546263130e49b2dc3254ee135eba0a148b24a926cc31b1ee6484dbe4c987a262842854671a6c7d06353b26369d)
(k 0x384faa7255131c2cf35cd5262409c24ea845094e3e922499367092a2eca72453a1527d0f9284faa70a1539769da9864be4a71f48123d7317))))))
(b 183
(b 99
(b 102
(k 0x324b70976b9524eb54c736c0e31b649b6910ee3791e216711bd22448f643a8c44d332961293831b2d1328e1e43a166d81f6731719299c35de7f)
(k 0x20ed549ce32742f4a36f9c66f0489cdbe4e90e859721fcd547d2d1ec635b9f43cd174e97a4251b6f83f9cc9d35d6ef9))
(b 115
(k 0x21a7d254e941ccb44c893ccd723c4796e4fb3c1bef94b8e643a1671926799d2b1)
(b 91
(k 0x3e9e69d2c41df6362b7c65ba4cf0c68ba268e9d27990e1e663224e921d8e7089cc5e16a7)
(b 195
(b 67
(k 0x1c69d33cb704facd6e71ac440612aea667784798c87939b60fa8d3249b599131f543324db3f83ec5daaa7)
(b 75
(k 0x2c4859f25d952b737c3bc4daea1263877c5cb123cf34485bd6f1b55d3f9a95212f1b2cca31fcf942e1aa7)
(k 0x7f3ea54a50a51e4a95b9266f9f35d059bbcfa529530d0fa529c639946599aa8908dbe4fa439526a9c69d)))
(k 0xfab72cc8926c933a44369a3e8e11fcb321d492e4be2930d3cce1638cb3bce941e16a7)))))
(b 99
(b 102
(k 0x3d8da40adc9d0e136a5c21d92899ae23ca521e66859fcdb2260f67144c8d474eb42c23e62779c26b88fa3cef35e26636390252d0ea3)
(k 0x37d2e608d75b9b71f1fce128c30527869bea59174adaa0de9d24d461df1737c439af2b3fbe446de65b83f8e731384c16f851a6c46e7293b7cc11fc28d371339e1aeb))
(b 195
(b 117
(k 0x42c11e9736e4e3f853b448510c9712785a267f4096639a6c712368587f3265687)
(k 0x15757d49a99d6a70815398a4d9623ccbb2c4e2f904db7d1a589661d6a786828a9d3ae110544d6ecf136434f39ea163ce0a29b0d2cceb899aa1131c58e5c9d651a9dbe89))
(k 0x11e07f639128f2954e58a6f0d0e6c12cc0b38dd4ceb49d1d5254e85982e10b929ec25da264789b10e4d9d6a742dc22749b29d0b10eb30d14d9de6d8fe5b92e3993f6160a044356275966bd))))))
(b 165
(b 121
(b 102
(b 187
(k 0x5583a8c5b1fc1430f3f871518b644b5c6119216c7f48ce230942cb0519926d9a2591eca26591e0b2a31ec8d185429d)
(k 0x272970b64ba349b21e919fc2d8fec94143bd4257a8c234f3414e2708649e43848f388eea31c27f578c925c42e466b9fc85a0a919ae8698135d476fa8ce750c24db))
(b 99
(b 187
(k 0x26c325ae7f23cbd20e31a3a759ae5ea8c28e3e6badce7)
(k 0x4db8cf34e47d32cbd12b6b9deb71174153a28dbe75a5225cc90d74b9927f06fd050528897b7e5237dd62575985a8d5e0836faaa253ac1145f6fa57293dd0b4156f09))
(k 0x90946e91363f91e49ce34b9de415192249b1fcdf11e4e9af2120546af2424b93e11b0b18c8121d463e8feb7)))
(b 146
(b 187
(b 191
(k 0x2868f99291a0edf404e73f414b74ac5ce689925196f27)
(k 0x2cc9b25ca32dc29cfe1630f49cff284cf4b858c3cff45cf35184b9fab12852b5bd940fe811c5a25b94649cc9354b31bea312e7eadd6224765474ff60cf4bb))
(b 175
(b 191
(k 0xc90a1649de1c2a12c6971735493c342f51a64ba49394e0a331a35424e936df)
(k 0x127579432f3552b37cc90d53a96e37ca33554e5e976384f3089a095eb14acbb0b79586a9d48d6f9e6a12ad9415592539ce2dca78597a7ea56889773d))
(b 179
(k 0x42ce958adcc95143a61625c8f27c9b28dbf2724e5199e1f54e4792a4f9761772360966ef03eadd42539d2256c929d82589470f)
(k 0x95c3c1f62e39bbcc9053c5dde5197ad14b4f32567fa4e325de29ca16aadc2e4c2594371fc7328d5e14658a34df5e992e9))))
(b 156
(k 0xc938cd122eef0e35797ae936c36e46779293050d4ae963044bb7d313264e9ea2e59c24348d11553d2ccbc8d29ea524eb8e4664a6321)
(k 0x1967f4c428d429d3844b8fe518972049d28dd28b9e64a52b4f49d524f398c241fcd525ca349cff4351b5798209daca8de6399294bce11ccc12c457a8dd311))))
(b 153
(b 179
(b 146
(b 169
(k 0x3f51302c62e3f999921638ba7e9746cc98990e51d04578fe5191b28d4e9bcbc0914b98e6652966588c15b946990a75b9823fa7a89a370b)
(k 0x2eca72847d45d0742e66b7344df25cc9097b7dfa64c2431a3a97a0289946649be089a445553a8de71b49c2de02978b1649bee9))
(b 176
(k 0x12ea73cc80886a0c9f21daa5d9e6b7274e9079c4d6e74825ce2830ccdb538e6519fc14e7f77a569e9aa1d2b105353bbc732ec29e6a9760a449387fb05c696a128d9b607f29e5eff74851c6de69b)
(k 0x132b7435073ae66d51267b9be1335d7990e4da1b1b0a379a030916e0ae9c5aa994bc5be5ec953bfce3)))
(b 175
(b 121
(b 102
(k 0xdf12f419be4da260553a8da89d053214193bacf34c4ef4047f1b5127109999e7f4b912369de112df26c7f022bfd2e79a02779c546af27425f0d3686f9b455225468093a252759e6df45d0b404fea1)
(k 0x2dc4c8869c5d652a5a4ea84d1))
(b 146
(k 0x51ace82df404af23e79a84fd33cbb3a4d106f94b334b855355015b9233fd0d45ce968840cf4874a416538c6de646dd28995546a7)
(k 0x38a9ce93f4f33ac4c54e504c9799fe167013ad5e0d580add420e938a9c25d4eaf3aca14c41c506599468dbce16a5)))
(b 176
(k 0xcee38dbccb729d3335429cf34895e4192e3990e5198e8696eef01c5df2f53936e9)
(k 0x14ec98dc04db26d2738cd5051d049aa7b014a50d41d2344d4ec737c3454e80a26869aa282b72442454153cccc944c8da3eaf7fb5cef))))
(b 157
(b 179
(b 146
(k 0x93ac4859362a4a38c9be146b186a544c93e09197bbd2153817552a737d465d936cf3244e94e2dac226ca929cfe9ca4e26677d45650b6299630b4f88ec8d612c522c1)
(k 0x38d9677a9454a46839624ea42950ef1ad224eb3c475de4da0ec1))
(b 183
(b 146
(k 0x10b0a35e8b7225624793648a64af2ec613440fe71779ce909e658890a24ef2554620e51a550b3cd22a7)
(k 0x15e839de6588f4750548865d1d053bd3338a9c5d92541c1231d77a3ccb2754e589c6e71e64e8e62c4a78383fa9c91658a92ec246f34894a3fa9ddf0b))
(b 187
(b 129
(k 0xa320e549823891e4da649d2ecaf2dc61132478fe2a8be43936408832367f8ba86a7e87a02a3425aea7)
(b 117
(k 0x91a04af1cc7f93a912dcb11c4399524e9221233f5381ce3aaf10548a75a2e71ce80a7a969e6838e72dd4e42da2d7)
(k 0x39d1e83a9d2d0b728cd153b5ca69ce1d73f63a5a2edae8908f53a5a759ae14ad725c690619fb1c9b2052d3ad1239c53b5c811ae6894ea508ed2d1e51b1c693ace30d)))
(k 0x7f1b54ea49a2715840fe36e054eaf2f45389ea9cd16b838d058e949d70d216ab94e4d90b75a0a94b3c918a706d399024eb4469739d6c1))))
(b 146
(b 170
k0
(b 160
(k 0xb70a11f61aa74b49a9760a51f4a9a09328ec354237caf28d0b2ed9e2cc8f2dc9f0a6a75858311)
(k 0xb14cc50a5e5ba66a393691c2420d6e609368796311266589411c63294859cf49960a4a9084b947111d5294859eff)))
(k 0x4bcc4b729d3d3fce34043dd42236eb88a529193aa0a0284c351919e5ba328ba1224aeb33e42131489ee77c4509609113acff3dc8896e4e9de53a961b0b)))))),
(b 117
(b 154
(b 179
(k 0x9321e8aa5b2b264b113158c2c22ae1799f2a2866d45218684cc565b2318a8b9e290826cc249a14bd1513f97a9986a5733)
(b 173
(k 0x47d2d0a2c7c7d2c64668bcd670d121cb124e3e97a633f0ab2d9366193e489724996317)
(b 161
(k 0x11e4da7698c5cf34050f4ad4104dcae1ef910190a2f2d0ab26dce1a29b16db60ff4d984a91bd922f4a92448558815e4298d4cab5050b3cce6434f92ad271f)
(k 0x5062e86ccd0312286c2cf901fd37174c9a27ca06b9))))
(b 130
(b 96
(k 0x324feff434a105361317484fec337d031b49106d5086d31cff244ea2ec141762a36c441744954a728190a3c881c4d1711589a1681444fe0c70f0d522f1)
(b 102
(b 95
(k 0x1fc634447b39cb1)
(b 83
(k 0x2167f1b4c3444c924485115308f242922f1)
(k 0x439e49110b21d22508f6c321448885206909fd15262917894245d2b47c85c3d3f089c0c91a2bbc44e622ec54ff4260a750da439521427b1d451174fe3e90ab9)))
(b 98
(k 0x3abc445d7a5488661a0a494441ff535e85ed4d0b2047344de261a0a8896d2b1b40a6db8baa687a4295a4410921ccdee8988ad34914ce167f)
(k 0x999fc455ee85a650f4acf322a4388aa4503425115c88a8f705444c32047321d424a87bbccdf22b114ca3c0ac944eb15485222e8d23790a44a22123153fd32b1))))
(b 148
(b 95
(k 0xcf2927c09e858b8cf3930c195355e90a8791e4994e5b45413eff6191726c8f04f8ba9c9394816e169f1dcb526c9323e6a9110b9a9ce42d174344350b425029092335999f24b50b27cf73e5867f)
(b 102
(k 0x2849140c2625d548754893e42bc440ae4c31338b90b43c43ce1408ea28ccd3f7890961a0a7f)
(k 0x43de2ab2444c60a2ea7c9303a97d3655972299171f53e49c7c96a42949865c8789729b2d49395be41fd2647819d230f075959022ea127f23d36eb)))
(b 160
(b 179
(k 0xda5ea663cd74558d21ccc94c94e4f90e6f97315132439265393e70a4426a8142d0d2e4b618af34fd0f4395140d0b61935436667f)
(k 0x32556488d25cc14c30c33f87f245038290aa712d6191545cff4fd2d043215430d9485e93d091fd0b454a73242d60e85a466a99))
(b 124
(b 181
(k 0xaca443ace1408fa28957114a42451e5588f484f9284ea08f21ca3312ea123ac732a498a2237c2502f102ec45521e6eb1b47f4d96248ae4399228897299)
(b 178
(k 0x444eb2c4ab24ca7043cad0a48a07050c22e9522d8e6488a7285114844916d0af10de9494e43a3e99)
(k 0x4050b1341cf345ceb048dbde2829731f3e41fc7380a56799be75894a463e9910a82986509024ca725ca068888ba26f140c990993ad3653cccff09)))
(k 0x87053ae4994399b2330c3ad371307d439d6669329309fa56a7314c64d878a6c9949a1b330bd244814b4fa61826dbe58a86f148cc38f89fc04df42d154c8858fb152450517a42a1684bc46d889f273))))))
(b 152
(b 130
(b 181
(b 77
(k 0x4c44846a36973355345094ecb2a4612444266230851324a790922f12f44794611e511f4352f5224d94305)
(k 0x8743542b92a47d25440a6c9127c4a61a2845d17c6d4dd119aa6419542368a34d5024882fcd5214ca9c2a5e20f3a1bc4ef2049b4387bc450d32d3261))
(b 178
(k 0x87331cc2462644a6cc5284c9047de75341a662668fd7626a711f82a66948536427545de288942a3)
(b 175
(k 0x36a7c9944ca1023de34b8f9c250a26a726c4da2ea5ade9784db0d133c4a927d11999fc899e29aa7a97840a24504e250a26709d5214463e45cb93ac993c4435864c9731344666a3)
(k 0x11115d99a969ca769bc34f91337780ea9b39ccc3c4e26052199a8e2e7395d4d49f3c4184993f9029b0a0a6a7199902a389bfd1f))))
(b 160
(b 179
(k 0x735453f4cd0d11786a6a9fade9ea2a87a5e7f424aea1a66a469783fc3666266cf50e2a61)
(b 165
(k 0x45c4e61a82ca52f42515)
(k 0x13f1523ccd21d3322a932267b9fe94a1e09996cdf2951d35454f38688aad44a5fe8aa1e6122427e1a7f24e769910d918b7c153b10f2f8a8a1c1d0f284e14354744e522272f43666a7)))
(b 178
(b 100
(b 186
(k 0x9b91ca11f4418fa89962296f344e42a71e63cd0e4fa243ce1a2130da085e9bc9fa13411f52178891d4531262a8d645d509c1d060a75)
(k 0x1290f13aa6661936aba52a74843cc9b95a5e98a261bd1394878c4e66eb1e678a669ea6e27af390a1311))
(b 82
(k 0x8312c5f21c3ccbea7314932c650a469b09964a4675d6c4cc4c0739da227d26de24ca6e84a1b33)
(b 76
(k 0x88bc4485e27588326c99444c524ceb8fbcc47cc2868da63932a109f244995aa22449267d22a3a9322a66121a3e891789d63eb1)
(k 0x3096243c7d113ac99224454de309323e90e9326248afe215420911fa1d314546f5888acac4b20de6a7))))
(b 124
(b 181
(k 0x2230547dbc63a0a84926244a1262812648f3ac7c2dea795a6e28c8f264938fa4675bcc285313e88f1be229091f4453220dd73f)
(k 0x2428b9f28f3cc52de673a669f9d629c8f4e45b0eaa590e9992647a8e3f09))
(k 0x4bc4365e75853d5d6f23e3f093dc0f184a6a4cc7cea44a427f83c6a71f0f395a67151fd297584dec6adc55354cc3fc855d88cfcf9)))))
(b 162
(b 130
(b 77
(b 176
(k 0xef5398c7321cf70f187a62a6a825ca6a84ac4206f18fa2e9ba569a935144a12062a869c620640bc642a3)
(k 0xa33bd153ad0f13d958a3244ef263132f62a19331245135053b2c63f0548409153c3e3e9a915426625e8a5d049128e42f140c51839a64f1414b917248a42a38aa06f7))
(b 102
(k 0x22b2b087509de89c1521504172a38ac453b40c5052d4d4c690bc42451543d2131884cc5394d5211354090f15519630b)
(k 0x454088a1c9aa320ceb26e2a7fa432b40cf10999a9727fa5a88a2f134ecef1134d8b8a23150f12ec847d4354677c2c9692178a6a869d6819c61094c52178a6aa32ecb1859de89)))
(b 160
(b 179
(k 0x10b4542665a97d7458e16a1a273515191a769fc342463bc5a26319924198643a2a6125aae98b58d0f45ca1c8e2a86a4c2ea2aa3a6ab784d55d27a0ca342616a7)
(b 102
(k 0x115a1c1428d8e2fc8d4744d170fe0ff1941a1aa1a2a9190530d3526b572a5470b)
(k 0xeb638ca468310c8924c48c7d18cb90a391a1d2f5060a21b2345c8944dba61cb40bd5461add96897a8d3b4d61699)))
(b 154
(b 176
(k 0x1cde20a354bc505162549f5513a94a6199620b454850d26cc31f0cb90a2a990869be463eaa711)
(k 0x64c7d1509921d27110751f45c4c25d5454b4eb1f2e60aa0a424844554d47cc29e89ecfd2d5461a932e62323))
(b 178
(b 82
(k 0x1d6c325a29ceb1468795a2e90a86f13350345420705594fa4c85362a618894f230c627aa9ced2b50d23419113ace6484a731cf127a95bad470b)
(b 100
(b 102
(k 0xe2618b192dd71f0c32583e0dd417071f5dd4b53d6f54cf143cad170818f8de4dc8c2b90955d4347c9ea5a9e52c9b08cb150cdf0b)
(k 0x1bb231f52b264eb090d353185a268ba5a919e2892264c82f21c58a16819bcc32663e4c543505530cf2b75a2e75))
(k 0xa5264283534f4918fa624c9d6754551123e47d0d6ea826592188c8c37a0a8aa465a9e2958f148d154ad26589328880eaf14dcad2344503031a451378a2a2da0aa589b91c7d4ec9)))
(b 176
k0
(b 124
(b 181
(k 0x1d7130afbc5058f899919ba8b91375a56751fd1108a88a4682a2e759322d962a7)
(k 0x44ca7484990f1b7a26829269fc7d413ac4b5869e9214d451cad434e52d3dd177889fa26a73ac931845b4e63f0940d23))
(k 0x96bc52b3ad01264a0a2610296a9de29aa5e80932889ee75c250348c9aa4688888e0cf70a78fa23232650e20b1f3c4dd4456315)))))))
(b 102
(b 187
(b 100
(b 161
(k 0x11606712066d21444c82228a226a048ba26439d6858d13848f40974405028b9c28584fdb75350e065888fa05574050f3462675)
(k 0x85c24a144c47e6a688c75088fc5d0b58875c1d0b70a6503027ac4da8189a4799e5354731d3d4d4b148d030d189a070b3a9134cd0342d0d33cbac3))
(b 148
(k 0x23e3fc4c8f216899c3290fe85a95030ba638da50b0caea668fa2b1103ac0cb6478da50902708144eb031b4a52041c62ee10f6a123cfe0b2c4cbb6d4c4a123d221031345d0b43d0af1)
(b 124
(k 0x196752245d2048f162378be47aba9c9428540c87a22619324295a913844cca180a0691a1e3c5034350f40626709fc899d68388f8ba564fd6f80a468890344e1e6d)
(k 0x10b44c0ea40bc626889224288ac4cb121616d1))))
(b 177
(b 100
(k 0x4fdc31f51c8bcccff3bd0b2668f9c3510e144e1221301999b677a1e7ca16811c31107f85a56899a287884c5cf1446666d9090f184cccd142c42b6d2b8fa84205538f90e68a8e21ef14466677a1703)
(b 82
(k 0x44d2b48d0b4550f123509c242e2647a0688906ef12382a2e29e7140e164da22db1138ba2296902b68849de40d0511708424f7173c51150887bc4d142d2d4460733)
(b 124
(k 0x308ea3ed051528478a0423e3096d39a09424c902851417f9e240847e27412861e8a9de47d15819b511)
(k 0x9f9524f42cc743c285724c90320481bc48f4a55214a3891e40d050a88b6c78a1e829de848414e341285293c5528882c4ea712851142a2ad1))))
(b 82
(b 196
(k 0x12cff1f4505617fa13134551103ac268248a22e14050f09b6da2a84c0c789c2146f13861204da3c266aa1)
(k 0x424c943d0b39c44e169691e7ca7a50986ef38515206479427090b38a224d90b40d3f44c7d61b6ca59fe8a8e140ca1206509c2b7a565f2069b6d9de12b9cb6c50c254b45616d1))
(b 100
(k 0x1135bc7fa1e5083e8083acd51f3340c4cd9f2791e0c73344cdd2667f1f42c9b1095c90244a161427b4c89992c7b18d0b26cead1)
(b 130
(k 0x1e289204a126c3e91e3a936409e416e968511331a2264a7a5889cb6e065088126cc784a2a6d0759ea0a2da161316d9de8298c9e91)
(b 124
(k 0x7fdbd152449340481adf0f084b9d474ce7e1ce6d2150927a3c9b)
(k 0x11e89a44932142272f27831dbc1f47a1e5b091879724c90a085708fa50c7c26e070f1b91e0b942a3c3743cb610a8f96c47cb68791e8587530c9943d0b31a449edb)))))))
(b 154
(k 0x1330b6a53418b9ceaca0a81cb52b123969b695be4f11034cea68b9ce42a0a0eabd91a5e4ca571f042cfd2b8f9de2a3294dd574f5215151f5052f266460a34121c993be6711)
(b 100
(k 0x47c227058f9330f45ceb1e275a268b932db44421e468ba8e9ba267cbbc264de8b93f889e333)
(b 82
(k 0x1d69199b0f0f1ada5689a468b932db4451513b73a1e89a229190eef2468ba5e80ae6ab896c3cdd4c850bbe2333)
(k 0xada2699a070f445213fc44626ef1de3ac996d9ba54839c3c7d2648f13c5b19c8564ce43bdba48d332a59315))))))))⟩,
⟨(b 119
(b 117
(b 146
(b 102
(k 0x133309fc17c8f244c63e8ea589f23da5c998be29adc10e791d4a63191a3e9224750747cf9435ced1)
(b 165
(k 0xeab33249f21c8d1e4e9214b123cb93bc9d2ec4fadc86a3e7e9411fcfd879de1f5292c62e5ba0297)
(b 130
(k 0x730732fabc631dc919cea0821c5f21c8c4bd1d21b9d669b23c73a7c7f2e4b7)
(k 0x754f5071624b95e87a364e93e25d6e29c7c4f56257c440a25f4f85f48d0f37d1741d3f1fd367382a63b3999d430cd3339c7b2c52eb3))))
(b 156
(k 0x3ac7d47cfc732cc9d11e4eb24533e412e8f9f89e9f30507d8fc364681b8c4095e598e64148f40c9721286a064f9cc819189b29e0e5cb444b93e579764e8249f51d539f2ef)
(b 161
(b 102
(k 0x102871fc9d25cef0b725cbe3f93a7d09adb49243817cc6d11fc973ac8798a3a91)
(k 0xe64dc7c9f2dd072745893e4ec444bbacd126a1cc9f0ec9721e629f9c2589364e80e72198a3a5126ce10ef2fa1ceb62a0eb3))
(b 91
(k 0xa29f4e1344b33acb913d3ea3e759a25ccc41bc67718be8f8e16891e779d61a33f3bd4f1d)
(k 0x475269e90270a0eb33e4eb23c1e5de328da3a902a7070c7566478920ea8eaccf9399021667c903414b8599cce129cf93ac812e4f73fa6d01)))))
(b 129
(b 156
(k 0x75c9d1e5c8fa5ea5cef294bb)
(b 161
(k 0x1f43ad4a51b7d213a444d6e4092247889bbd31484e13f848a3c9b21d46a7)
(b 121
(b 102
(k 0x478f4ef0c6b748d41404530e12e9fc0ca634e87f2749126cea3690e18c8747cdf1d49b4488fa671d3bd2921d1aa3)
(k 0x2241d51d51847a348920cef7c93e3f8c24fc9b75abc7d2943b92e4fa264194a3f946b7))
(k 0x14daab729c8f38ca3))))
(b 102
(b 81
(b 177
(k 0xef59b7c0c63d6fadc9b08f9371339c8f3547a970923c4874bce740d4112e8f1e8bac9098c4de2419ae9198e444d731e667f)
(b 152
(k 0xe14654143c32edaa0adc47dc273a32971125cb0625292c4d0f3e505ab8f9a0b4441a6663a467c9927f)
(k 0xc63d404c94147f0c7344b78f8fe24697bbcc981bcce72ca7c87a288ea819925ca02325032349b354632de820c713324f935cff17)))
(b 87
(b 121
(b 90
(k 0x3aa8c1b682298c227a4263063378eac9133319927f)
(k 0x2023fa8d0d07cc8cef51bcc4b8f621c771b5463f91d3ac7f404bb250c9839de319363fc0c3bda2518fe121929746f4ea0f13051944636f9369f8ba60592051c25bed11ec7f097c26ca7897626e1))
(b 146
(k 0x27e7f0e7479624da5c7b0fe2e8a6b70fe219c2246531fd064790d40dced113314702489362369b0cd213e652164e13cd210ea90c0d019fa8cbb)
(k 0x6fb8489a429e87a36a0a86972469f20fe6497ceb1d50e4fc7f0a33aa3ae141d370313610d68c4d3325cb72f9461fc8190bc44892e4e9dee7)))
(b 153
(b 121
(k 0x136973246d07f164ea30a940b2df3199228c753fa74345be648fe3aa4487)
(k 0x1be6494d1b25cb75041fc0eab3689468da6cf98b90f0306345d229aa3a8690ea6bc406346ccd2e1bf236896222e9b4cd1d2368727a819227514546d7))
(k 0x7f46a1c3f8f29b09a469e274a443252251a1a3fb1c10e653bce78184b9642428b98d1a598ca81b44b76b93a0a2a308723c7f31936591ec475e68191d1ae779967498d1f3ace748cb28d63be4a5))))
(b 108
(b 165
(k 0x2371721c449d21f59265b9cb71929088ba5ca339dd23e81f62e2cac6970891552ec91cdbe45cfd5b9e6d7)
(k 0x2946f37d031214b8c25b8a671a243095f110f33aa1a49835d1ab726cdf449ceb3073a3278ced1f4ba36499e640d1f35c2328d47dae9724c9f5b9c67d))
(k 0xf903ebc5670d38439d665c9f24f94670b7ce93cc08982c356674c0c73839e0aef86a42749e6086a0e764f93a7d3e56e4344195e4dc0cf9385a2bb)))))
(b 107
(b 87
(b 121
(b 102
(k 0x1de3bd92419ae709b48f2141c50631831479ae9709fb5ce22b9066f93664a2c0e255288da3291a0719991a233a8c0acaa491a754a496384c64da8c0ba8b18d1e6b8a24cc51709d67f)
(b 129
(k 0xb725ca320a73a46949ee289be11f1f8ea2c11b4da3e7e8396eeb)
(k 0xeb4e439da24786708d91a0e32b453605277bacf91cce7246388431cc631967a48df20a5ced14b839d2e9ca663f3ac631d4c945b054d)))
(b 126
(k 0x4bae428d0228dde4d956eb3854d02887e7344d2e0ce651cd3629956384750e138a331d2ac0e71d2a8fecf3ad46b3)
(b 146
(k 0x45d92d11bc59839a6c9320ce74591a55aec3e4b34b9a23f86d2ac8d1d4e6156a0accf92a922c129c4b94e45976419622c4d22c522b9)
(b 156
(k 0x3ad729708eacceb4b93e55b04b12ec82a1a749171cc853a5766f827f2747a6cab245828b29c25cbe3fb244d5825ca067ca9a0bb39bde1a1ccc12e4c93be3ad1)
(k 0x39acca7176539d61b51d194e12ccb91162fb05227c91d22cd53847f11b2fa0e7cb048d0ab539d683b2453992338ca488fe59ae53703)))))
(b 117
(b 79
(b 91
(k 0x2f31547d072f43bd158e97b3d354d738429dae67cc4689ee8e8e61aaa78f85393539599c3030bd369c246826a2c6d384a73a99e17a97759aa11ed125d7349)
(b 96
(k 0x12e2a9a33d3e53115675a3a7cca427b598e8a7a7a67c75414a4f9bca6a33d812ccf998846aac5da4c546a91a70a5e688ba75a0a1c29ed65099a93346ce32b2f93463b03)
(k 0x1f2972ac5d33c4fe3e689f31d0b1479593e447d925f4b9260beab0be7ca7a3aa5ce6d70857c91518446d2673be52e75966cd)))
(b 175
(b 121
(k 0x59059408da38ce4851d68290a38a3a47c940eb052cb3c4baf2458e2399a24da9229c7f1cc8f26c9222c9b204ef031318ce38a5cb28d)
(k 0x1d4932ac9f23ccf23491a922225d125494c43392e3a9a2329023f964cf8a833a343d1947f344b381a6c4f87c9c4ab184652152e2491ecd))
(b 191
(b 63
(k 0x9b25cab4745129c3e4c6559ae7399a4d9aa811566b9364ba344f57a839aa18d4e7399e12ebd4c5d631e3a91)
(k 0x3fc7f24cab1dca733ccd31c7f9f26a9c253972679168119419d366ba065e94e0e69b29d8e8d0aa6399a344e7524e645a1464846c0ccf4588522cc953846a9cd52e51d40da291))
(k 0x4f622d722c8e8389559a4f5ae9729c1b67a9b2348ea444b94e8e8e2409f2c7))))
(b 129
(b 121
(k 0x11ea326c97184436928ca528485251f0539cf747d0908f8fc74b24da2c4ea92849368c828d0245c6c9b48c8394be42347f2d5292c8921b447e127520c7f26d46a70389cce744d2e53936eb)
(b 126
(k 0x1051bc244fe4e92e2056e5188494ce3111e426e4e77a3651aa25b91b25cdf3bcb7348e32de52f913a4997655936479deeb0388d6b527cfe5b8795195628c694b88ba127f1e536b3)
(k 0x4592e5da52849d7494c4794641fdde1cd1f4ccf728c3cd1f45a0c6b2ed6ea508bc24df3a4ef459c6047bad728ba1238966694b8e6e7)))
(b 75
(b 126
(b 165
(k 0x2d6fa5c7eaa6b738c8bbbca306fd4d2e4d931519de4091e2751d49c6c48469bcaca5c8b981828e36f325e7a28c9726c6523d8f23)
(k 0x23a4b902b31feeb31cb90498c2b71a6221214b9a49d204795998ee1))
(b 96
(k 0xb932469069688aa9e992d7294e11967c9c2c703a9fd965cb067b8cb8ea0a758f21095da725cc5d0da0897b44b9172b33acd303)
(b 102
(k 0x65973034f43c8fea503fcd61a116d723d011248d8c8a323497214eb44c28dd68f22ca6b8612c7)
(k 0xd107929a94553e4971bc0f94bcbce63a9721ccbd2e4b7444c93494ad70ef7581fdee939df0d45dce0e6f912f7ca66419ce8b2ccb96baecc7))))
(b 153
(b 126
(k 0x9718446d6a2690a97a424dc441d5363289a658beb30ef8ba42253172c4938d8832dd1b24dbef9)
(k 0x12ec92dc912944596e8a8d252aec45576328b294a3e81a6cc714a77822e2226a9592428fe6b92e518ca091329243fd22558ea592158ea7))
(b 69
(b 171
(k 0xf91cc690797ca6c9113d3e53686891be56a89a0acd0da8ea1a5c96e4891abb1368ca5284946475291fd8ea7)
(b 126
(k 0x26e36849e4c71a446d2e71946739de91ca411b91cf4d28aa4e948ef46d4b48d058b8972ddbf49)
(k 0xc92ec1a5922a91a5db5c5f29c16652c70798a8b2738d263893b5d114752931e324550d1a53d3ccdf31e929b)))
(k 0x146520c7292aceb46996c70d76491e818aa46ac411b17444eb648ab639669b0df5b8fe5a9564798e0f2b331d3626c8325c6fc45051447f09739acd3acd)))))))
(b 117
(b 161
(b 104
(k 0xb71cd1a7d039c3d668890a45d293a5314348b4d4fa5908b0a503091314f51147cfa439532fa2649dce7902f8e69738c8b1fd660754ee7b1b44d1f45d0d4a4fa89)
(k 0x1f420509779ae988989d4f739d133ad1208d97ea6849643986889e871ccd740a25265a8f2b34a48f2dc8f9666887d47a2213d9ca5288a5dae83ac41131347c493aa22948a29f))
(k 0x13d81922a4acc790b39e9f216aca8192339454c7424334b52acb2810a48e58e1ceb3313033c8920976baccf93ace731d12043be4f2b131c892d46b98e22e7339c893eaae528d))
(b 87
(b 161
(k 0x415d27d22cdf47cb30fe8f91659b3ceb089baca34993e589a20eaab599730d)
(k 0x1f2df3acab2069c92267966638e935cc7469ce27ab347c914a4d73e54d39cc733cd3052043add24f9621468b819565999e6fb7403eba51ab13352eb9))
(b 129
(k 0x111078c6d564f99a51ba4b339d0d0751cc6b31ce74b91e31d46df08188855c44eb1f4b378a4c4b946889d6439164993eb7)
(b 81
(b 183
(k 0x49bccc52c41966946cb93152e5a94603acede294a6a88a5d6268b7cab1ae559e25299a5196a19b2f88ba444ca5789ae0d788a959a5c843a5c632e562b7)
(k 0x14a58c0c66a063c9e6b706badd62df1ae1632346cb54bd258199a88ba43362239d26073aae0a932dc1673d82a22518b3444c552d24d30d))
(k 0x3c4b12ccc71e67496259a1a12652966869625cbcc46d9a58a7675ba421c8b3ad76b738c0c39e0a9482dd1adf344932ecf36b86932cb96698ef9))))))),
(b 119
(b 146
(b 178
(k 0x1533993e438ec633241cd2a959e2819f29b1ac1ce0e4a8fa3c656819f24badc4392e3e9227cac4274c61d49117c3f1ec3d922634b90e2666340c711ecfea7)
(b 184
(k 0x17d6695b248f06399a06a72ec9f087a18be29992b71134aa7a7a94e50606909d2789577e853cfc5180a5697)
(k 0x44499992a5a4f073cd0147d1340c99a0e12168c7d07738fe64a026f82451f332a52747c9f52c851fe26ff)))
(b 161
(b 86
(k 0x9568a3c52642879f29d27f0738441d525b94e5993a4b83e53a6324cb314cb11667c9cd2b1b0c9598fe4b9c72b)
(b 185
(k 0xa73449d43cdb38c2752e12f1b36dc2879c69b39d071118d9fa688e38fa1e7ca0e73)
(k 0x23cbb07bc451f47aa4e12dc7c9525ba7436d214896e3fa9c9c82fc6d1f1cce3988ff90a1e13a7d484911cc27ea9399364e96f1109d4b96f1f0d1489b65b92e3fa9cc753)))
(b 156
(k 0x53bfc9d48d0114e8493a7ab244f51a8e86d0d29d2352b849f21528f1cdfe81b4440d364b93e5382faccbb27c488d63da9e0edb)
(b 153
(k 0x4a90e6294eb32853514e7f96607568a9c9718c7321ca123cbb2be3675a44b7)
(k 0x1ccf311d8da1e9e84f4a78da449b47cfc13679c74a73e6369aa13233a40d13aacd36748da04953a7e4db6d1b3a52307)))))
(b 103
(b 171
(b 202
(b 185
(k 0x918fdd4b4a4f1b11f48bfc1ce3ee3425152371103a99c9a309124a8ba388559cc7b1c6d243a12b3)
(b 161
(k 0x11b08747a0e7faea87b451329c14e38d06ea989fe94c7c98a0e41e82849ce4a956b329e4aa0e55a7b11)
(k 0x2ac6522a3d90e55a4ab3022a6e4a5987b45487aeab40fb0534672759428fb1c59672928e388cf43dd1b44cb339c59a3e88914e3ca88da7289ceceb4248ac7ceaff)))
(k 0x11b07d55a4641ca74bcff38e733b20eeb03eaae37110d13de2a719154f4f111588a82b9a766bc751f8da12f3))
(b 161
(b 195
(b 83
(k 0x1396dc851b41d2b3f4e923ea9a0e8d96668a7aff3cc7f9d28aacb11)
(k 0x1fb112cc36e3e7e9a253945132367f94e689d4809e6689d293883accd121d118d9b671d0c20eb3649c66d895b6d338f899c54e3889a27e8fc2031b9d9fa749b671a4e68838c85018f8fd46e2297))
(b 109
k0
(b 201
(k 0xe94a51d485091c655884c9ce39f9ae83c7c485fe7ea0a8ea0e3ab4446ce22d8fe5592227e8f2adc711)
(k 0x53c3d1f1ae83c741bf078fa3a959423f957091fe136a747c8fbcc524ac29d8e9592a9d9d44e63e7fa1d1d2acb208b47c7c7550c5450e0e9b9e64fcf34ddee55a767ea2621d0943c84b247bb8e5711))))
(b 121
(b 195
(k 0x8dc750f454f31658ac051f02ea9e7250a3f0523e14ec947d1354cdf1f95644ca73452e1367555cc52a695c7d02ff)
(b 219
(b 169
(k 0x10720e8da4e89822a5c7322e3f3f0978a8fe439154793e719572b)
(k 0x6dba50f4a495849e3edf23c871fc266977584b9d4876899230cadee8794e3ade715043cadee538b29e715759d309071538ea8f9d621c7b1c54305))
(b 201
(k 0x8a9d41f5fe811cc7f1a4510a6bad028e94e4f9562883dd2ed127cab29cea291164b8a726c7308499539484738aa5cea0e6974393a1f48b55964212af4b94e28902438719147f4844b9d5fe71)
(k 0x3f509284e94a468a029c87bb45e6838693cd43150c98394e41c166571535da28987554ca6a3b2b2ae3eff))))
(b 146
(k 0x1fb1d08ecc5d29ec452747cd12cc1f5d30514e90a0a444c946de668a0f150ea539ce89ac20e31337d1d41d0f455574856644d1b3f53d889334fe3e24d3f4851f54d3d41c4fe2ae71f4b13f5a2ff)
(b 156
(b 169
(k 0x90aacd12f2be8b2b0a3a23a7595a0b1520e828eab9aae8aa3a25e3e49cab41d1507f4d92f61758acc549721c4245a8aa05a33f)
(k 0x41d05474495614a63a34893cfe7b091f42b60e3ac8e8fa939669727ec923a4e942d17b864ab53d808275a256d860b15))
(b 126
(k 0x455e67bc95313a50536c4948b409d2829d6ad10145622829fa75a133d0f38a8ca479fa9895675c744451e438ea7584ac747522c7d3ae2a44d56ff)
(b 162
(k 0x38cc94742472f719d687c444ea3ad1)
(k 0xdb48513053503076dcac83a7a3153d1d51d41e7e0ba874747527eb0bae56f70691d6661ee8dbad3b0f668a3e88ccd139f90f6f9332ac873452f4149cac27547656ff))))))))
(b 87
(b 171
(b 202
(k 0x3faaca12b45595a8ec7c3f9b64596e48bac50b4478a1ea2a0a9295a8e8709d5595251d24cab8d8e7474e1849c6b3)
(k 0x12341d1f3451d3ac41de298a470f08b83c24e3272879a271a12f320e8da76789fa999ae156f92b48b34646e9))
(b 161
(b 109
(k 0x44e62f53f52b43cf92ac28a623a9c255c848389b25d0727481879c655d2480a0e2c421d3a498be68adc9b22c1d602978d9566d839c6d432c49d2ad3336e1f3913f839264b93a4fd5709)
(k 0xd1439169d2f43aa7ce324c9721e50a0e709024e90eb714d1f52e213354752143da27c9c6b116e939c646cf547d3138cfa6d8879f5f20e71b39d16ab))
(b 146
(k 0x11b43c7a96e87c7c49a4a8e921405614c5494761e939e65b4e17aacc909ea70a7a8e9d2959ced112b8396e8092324ce912621c935b8ce4f92f2b4761ef9)
(b 156
(k 0x27e8ec9cd12428389fce4ab41e0a93a527cb6c2ce3a9a9a2b0a0e56a92325491514bbad2947c9ab469a13f75c9cc906d5793ad12b67b09)
(k 0x16f13474e912371c1412e8159a0a949d63acb355a3b0f384db043c8cab59916949d709)))))
(b 175
(b 99
(b 121
(k 0x133398a673a271f038a35163d90e55855a34293f92ea727e4391aaa8d240b442de666892e64873cfce19389d384811a4fe24e539933f4d62aeb)
(b 161
(k 0x22dea5bc7d074547f1391b9ea3fa668987222c4424d16a70d20ea349ec719f93a24a26b3)
(k 0x18a83cfcf31a32b13f8e9337094e469e6a4c0ccf2224596675895ade2a6db341659fc9469b6929678369d694c944fe4a69a683ae4f4d29cc937d054d52b8aa0616552e7f255249d48d1540e3ae7)))
(b 107
(b 121
(k 0x3ad367f08acfce17588aa34ad2154e38a5c9f23c730813f94e4f87347832c54393fc8f234714bb441fe81978dab28ea349495587fb9cf741d4333dd68b)
(k 0x1d73d29cdf27af32cd354ac7b9be95d8423a4945897344da475663fc0c4fd163f9924091e0eaff5351d23da21928b0ff3a91e4991ad13987f22ceb2acd2e70de879666d9d6cd))
(k 0xf1234b5214b72c48f075459a28a96621c6939cf10a5029f062a050739d16478d2ad11f39a927594d25cdb73a22ab)))
(b 71
(b 207
(b 91
(k 0x1113a53d4a52546ceb12b789d271a3675c14e13dc1d5667491a71a1f0309f459d649976819ae1373f385665895aff)
(b 99
(k 0x1d68fc152935d03059cfc9d2ae1e459c6f1)
(k 0xb36ba4c3aa0e6b832a2c7f38cd12cd0e9f1b645a1e39a3e236931cdae49dce71aac87a421cedb46e0a75a5292a22386061ce8b24c1fdce459d68f0c74090a45aacad40dfeaf3c49d)))
(b 199
(b 99
(k 0x71c44db2dca090e82a5e5598e70a2c3c4b78785bb5c1d4e645bc636206e14adb6b3091c3d8e16f29093b2956f140e361c5076dbe429b1510ec754d5d7c9c226e06d1)
(b 91
(k 0x455a27f8cf59acb79444f141c9d38433d665893a712b49e9d2136b32d4714f46d2b4872367f03)
(k 0x1ae8195a40a4c4551b479023c60e79859905ae46e069f1114398e31d2b7c96641e0673aac7c8345aeff22cea889661b4cf11eff1ff0331cad97895a2cb355abc9d)))
(b 91
(k 0x3adfebcabcb12b4d10b545a1e6d9d2689643862a78a843fca12d4ad3467f03)
(k 0x344c70eb8aa0655a2c47936559fc11a9f208b220e852347d5595a3fd5d2b606bd0f18da427c9a28789fa56eb404f11365ba36909e26dbe62aa1))))
(b 191
(b 63
(b 107
(k 0x4ba047f29ca122c632341ce22cd474eb0eb8a8e63acda55a3a474fe9b0759a222a052e0db072ad011fd165384592e4d99d1ac71365a9264b94e08a8eb847e2d51129cd1318a725ce124dd691)
(b 83
(k 0xb704b9e2933e916639b673aac950f1444f99cad23f8a9bc47f3e6422b53b29d1134495a42f93c62a35d35274e733ccd2a6f17aa8422d3a8f9fe6890e75878b448b36ceb3254e91)
(b 91
(k 0xb12b46f2d4a73ac5393a4b95a871c24e98a47c873154e588a75a94414d4e5895a1ae70a9ca214f5731856a9d0e15b15275d68d)
(k 0x21cab1b47f1147322c25cd73d90e4293a7399a1ae972dc733463a1568527497788879fc8b25cb524c8a35c7f024a9d8f4321c649a26d96e6b2b51aa1))))
(b 107
(k 0x6708f7593611f1f1fea72858e1feeb38522db08d4d94e48b247f91d40ceb3a53655a2c0daff4d8469029b29d8e81922256c740e3ad1)
(b 83
(k 0x13e8b274eb0e128a6a92a5e7588fb6cc97f99ea72dc2358e78916ab0e16b9ce3999e234cf66a061b6f922de207775add8ea1)
(b 99
(k 0x3842d07b63922668e7654841ed8e3992266c7503042b1d4e39bc40c2c73d9264d91624c7b4891431cf97a8911fcc9344b722c3e60e9f9a27ea1e73148f147535576068d)
(k 0x9fa3628aac9f0a75a8a740c634687e4f8708fe81992a7274b1289d691)))))
(b 91
(b 86
(k 0x385a264a9c73274ad25cb1)
(k 0x4e99b1143d074945a95a4e94e18e78ad4ad408315e270a9ea6632bc6b8e6289c25693a31c974691f444d122aa740cbc5688a57a22398a222ab16880d6516892e8d2d54f1d))
(b 107
(k 0x7fa5d3f41cf329c7f1166887fb451f3e4ab3994ee722a5e92e55b341a2c93f82d1d4554f4732ad2ed70c94694e3a96a226a71cc7fa2a82b44399566bbe52e1fe40a5ca70be3faad16c7)
(b 99
(k 0x736795a4e9c36522268916236937c94f1508d94ce66d91b4594e648931452ef108aa051613a8d44c3faacdb4554e07f558f64b90239945f2c7)
(k 0xfa972d4c722c0f96b9f526ad081459ae26b1131cf93e9ceab))))))))))⟩⟩,
⟨⟨(b 129
(b 100
(b 95
(k 0x6518473364750b340a5ab2863cb5ba8b92a890fa3b92a930889f61e8b9124aa26598e67f)
(b 77
(k 0x25ab38fa0a749556522c0e27f4652d44c321cd1319c77449173d31c25c892056621e8125c6545c8f8f874ccd0f08bc3c9e47a265a7d)
(b 83
(k 0xca892dc6e8fa2552613d6f1f1fc21630955ba4aa6a4cd353e9333b62b1122a879de85be41cc3209599c5b3d5440b6fa7d15d122f216cf4feb3)
(k 0xe50e9d13e892dc4ae1e99a269321e778d71f4b52548b24e3e4f9d21d3192a49527e2227d665d))))
(b 112
(k 0x1c69d2a4ef1276fa5685d4cfd0a15a93a42d1f4592f430814394223e87254a139840a74a94182a4c65d93c7f45ccc2b50e4bc4c25ef97e9d68088b3ac7f9993f0be3e93)
(b 160
(k 0x1ce46872a483043ea691a7e7344d3a1cd522329d14d134c95abb1163f844c8ce343c5b4196627551454fd4cce6b50889cd5241a264c8ea569f210f4fd2739cf56697)
(b 154
(k 0x18c9922cc510c533e4b33f44196a63a7e478a654c8c545f2549320ee971855316e3e93)
(b 178
(b 76
(k 0x54c1fd6a4f932458374bea127d27330fe5da22a99f24f9168f85f27d2723)
(k 0x49b1424c9fb1c8c5b0498dceb9accd13024e3f63309324fa5c672cc1774315c7f20e5613d2b1fc3335c2f93e238a96b8823ea4e66358a613e96c5c54a4c9731c574ae468b))
(k 0x1bc815993e47c9927d06a186f27d1f4997b3f4b3444e624d1720c49a3f3356d0b25e35af627aa8a7d5b50d4f8b9666fc8d1727))))))
(b 74
(b 148
(k 0x57c2337353ea72738d33145889de99aae9fa5a7ca5282a072308324e7f1302cd2e6b2d69e9591f0b)
(b 160
(b 188
(k 0x12d55c4a6ae9f3148f25c54aa613e548868b1cdbe628ae4bd7c6f8e61ad2e2b8a91ccc522c973fd3c88aa2524b3446062a497274ad9ecfce3)
(k 0x10388d3d37525314e56542d0d93d4c254e62998a458c67ea17431111ccb39391e5a98a31a7f3334c27d063fa7e5992a8c89e8c73f4b91f13))
(b 154
(k 0x11550cb1a0231a227eabf2b54c086b347d6295c2cd31faa49261678cc2c938889fac48b0a9aaa4cd38fccc4fcb5093455625a9843d218fe1591623e935498e1a6b35ccf9445534ac6b1fd2f23)
(k 0x466a6a18c6b9ac67e84391a7e959262e73f1199facc58e7e49c7e2629f671cd3320d2b24d1727))))
(b 173
(b 165
(k 0x7f9196f0b246b2a0663c3cdf3f4e322e91a72879a693bbc4be169c9d6919c695a1edb)
(b 109
(k 0x11347d2b27c4b8fa719de6d947311516292b0d27e0d371c8cfd44ea2b79df1901fd3e519c6e662a1a568569c4c54483f9752b03)
(b 158
(k 0x43e3ea344c3abbcdb)
(k 0x1427536cb524cd92468ba16a1a562870f6c95a126e34dd6f56d2f4ac40e46a1c3e928b17b10d2b4b89fa5795518939c5134ad6e3985bd5c9724d270aee35bcfa1be71d0d2324d171f))))
(b 195
(b 109
(b 93
(k 0x13e731ac7f144b922cb528c25db6589463f80a8ba1fc3c9f1fce681)
(b 100
(k 0x10ea103fa06067100c4fe87348279fce93a9ae2e9f41d63238d534acc51c4f11d5113a4d71950289)
(b 94
(k 0xf53a9131dc731950243b042fa84b105f7a852248d20e6c1465027d0752f97258a260fa732c51340a2421f23399b61631936c8b114ea13f779cd232c47d40a2671)
(k 0x89398ee1cc87204753e8ca389629d073438ee5c962a1123458a99cdde11340b04f9285b61c48b43cfe9f))))
(b 81
(b 77
(k 0x15743d2d0a996ce4eb44d191338792e58a2685bb41db45969f2a13fc2849e399163e5467f9522c4a323cd724c3f38d2f1f)
(b 83
(k 0x7cbb4b5274a9255390c6d16fa749f23a5454fde22dcc13a4a9b2887ad66b11)
(k 0x4ac7c28ca17c8ca5aaca609a53507f3a5464892e509261acb71fc50a4d2a609742852e4aa5a07f99a84e34985bc7d2d2556acb)))
(b 165
(k 0x1b6c12d4b128cb916e968e628926329b663982a10ea5c8ca22aaa222f1305029d2ee4996a4f839ac49f28d0223ee336c7349d0f0734e9463722cea95)
(b 158
(k 0x133255112df1f194c13f50d44c89bbc1272b28e670f)
(b 88
(b 93
(k 0x939c687974b91d4b555c2ddc693a1f1f)
(b 117
(k 0x5f127388c5999b245db69f2dcb508a3288fb6417d26c53480f6225f1c4d9194ba18a65224eaa9)
(k 0x54942b931c3b4e210f4f9725d2751205f4993e7197542cb122133a2c64d9434dd448823b4e27510f8198a77a4e6ca561d4d932e5a4eaae86891c0e2248d335563e65)))
(k 0x9750b2cb90f1509d46e902aa9941d5525a9264f8d751972950a91967a509220a181984915c8d240891a7c932dcb5245824e95d2054d594cb2e445dde939c6f147d2b11))))))
(b 217
(b 52
(b 165
(k 0x4b4ff5358cfd4bcdf36c969b70b27271c8d1f0229f50e4e88cbbcfd48d0b3a8651f53327)
(b 183
(b 109
(k 0x711a4874bab47f22c79244990fe4b916399b6a11b618946658d27d1de5c962518a33bcbb1ccea6d96a89)
(k 0x49ac49931c4b942b914469274ad0e38f9d69e92d74a9a7fa8a7509976899a4711434eb44888d453347d42132b70bb77a84facb))
(b 147
(k 0x2269904fcb61675a26cb)
(b 201
(k 0x7576972388b91d4715693a65a2c25aed6ea644b5da549327d0ad4ba5a5ca1a4fcb938ca344cdb448fab3)
(k 0x53c18b2d36e2e8f9378595589bb4fd0759984ce5acb554f5a78b362c3422dba96a3e4c8dd3a8aa9152d27c753156703)))))
(b 41
(b 165
(k 0x2b49d1f4444fa6293e50887599a4328fa990e24cd947524642d6348e1e4f52d7796f17)
(b 109
(k 0x3acf43a942162b944c0c7d0a33f9163995a35839a5cb50eaa32c512097399d43f862a32c4fb19)
(b 81
(k 0x88a1cbae9050cb5b2a49da126a125c998cb2c4b61aa4896a863275)
(b 95
(k 0x11950b2cd92e445075554f47699503)
(k 0x364ad09f448c20c2a15c89356c44912747515a51a1a6cbac1066554a3213ecb3886da1acb40cb91de91a6719449b24e825a88d3d238ca1acb40d420635cc5c914655a8b)))))
(b 77
(b 183
(k 0x99c7ceb144990fab348c7c851a248b1f566999da8fc5c769669107d59a3eff)
(k 0x47c45e7a90a3e85bb5131c4eb2cc9509eacd125494262a827a87d4ac340e6994aa92a29ba0bb2d2e5670327225aef48e2ef9))
(b 81
(k 0x879ccb722c690db4b9165ba1c22d763992e9328c45c938693a448d699)
(b 87
(k 0xa92e40dd81a54ba65984732446905d4fd0eeb071658d22293a4a835a7c932549d34cba8b0655c8aa9aaca2281ba87308aab722ca34aa64132b14b9165196ab3)
(b 75
(k 0x152614aa1c91274b31a42ccba3488a8b9969f28c4aa3e349d693)
(k 0xd2ad20c374d24c9f2598434ba26b2cf92cce6a113a569526c932132b9419940e4b91742dcaa33a648b4192223e8336c5b19c32a2ceb2cd0e09f47cb3819d65d22c4fd6e93a1e49a64e695)))))))
(b 178
k0
(b 228
(b 52
(b 165
(k 0x4448f9b70b37cfd45d2303fa7c978ba72ab89ca7ce3919faef09f919765b926959b68c9c68f9fb27)
(b 183
(b 109
(k 0x1d4a32069f8e6969e2a8a84db0b128cea43916ad04ba1d3a09ea348cb11cc8b124ea6d9f44596a4393d38cdb4b84fdc699a054689)
(k 0x12d038d46813ec4479534c72b41369a6c8e2568f1508fa3ae8a7f9d41d65a2670b3bd2788ba413388a25167683bbb5327586dc44994fd2725d4212ea12c4facb))
(b 171
(b 109
(k 0x9912e58946569164d204a10ef4b97c4b946c507f40893e9569555414b9b64597271)
(k 0x1550a1659824f95a408cb111d436e16918e347d0118a41a7e668b0a165aaa27acb32a226c84f994a91dca12dd8299))
(b 147
(k 0x4ad2d44c99a4e71c7ceb)
(b 159
(k 0x4b4db0aad262e8f9d6a7ccc45a6671c8c88a7a8fc2c17d6e4b9df13)
(k 0x5ca2e91a260a52d52428d02a09166d93eb39eaaaad2268f942389667ea4649d3348e924fadaa798a1f459c4ce3484fd1c48b48c89c7d0152444d335b92353d3f77c467ac1))))))
(b 100
(k 0x81598a471525552842ab64206228f896a25664cc0c284baa28fa4ad17749feaa8a11347514c8b8fe7d3fc5d59c6448dc677a2ef9)
(b 112
(k 0x94d24a11f4eb2b5274848bbe4d940d2d29ea486530606958cb53e7a103357cc4425cc6458a63b4f938d06399271f)
(b 148
(k 0x11f0b4449f44c4e69227ac1444612653e96a7f172228b93e93)
(b 160
(k 0x39a3d1322c9f1194fa7e99b7c3b4f9419822ecb53e49f398c7170e6d322648e229094222e8b445da1971112339acc7181896c5d0b7c888a24f9039d3d963aa84284ea7d07d39ace327f)
(k 0x3e4fa4c96648ce68f92b14991a66a1966a7c5d1f34d172709391ac6858fe7e8b610388984aaaa51931ce92ce66e3))))))
(b 165
(k 0x47d273f4e308ba7c9728d0ba99a6ef1534be16db0b1bbd3e96a5e8098eaba2a519b62332971a3f23)
(b 183
(k 0x4086a7d2b4b925a77a4e7e9d6e913e509d64e8a13eb2c85a6691aae3e9234ce3e752aa267554b475514f150a7a0d2972049128c8b568788d32d4d5451239f97665a266dcf512246e31473336cfab3)
(b 147
(k 0x11706199a464bc7cdb3ad13)
(b 201
(k 0x12d062cb51f34c83998a7bbd2738e468b102609da54a921d4ed969f448e4e71a66969b6102ef08189a4697608388ea4527c28c9e6da055ab3)
(k 0x11747d8a91d244ce9e8f9d66da16ed44c5ca9e2e6222ab39598195071147cc542e5b03)))))))))))),
(b 162
(b 149
(b 184
(k 0x1112cc0dea9588436228ea7aa949b8c0679ea769359adca723e3a8fa97897a828ea22a95988fa82a92d54ea3292519225b8c24482c4fa8ea24a0a3aa490234a4d66c9)
(k 0x7f07f9b853d24a991c552f47d3b42c0938aa5f1142c58d273b4e5fa8ba869fa3ee3192a1ab2a9828e3f594e5434443ae633d85826ec6589ccb79d8a74f51147c26d5a63b26470f))
(b 161
(b 184
(b 124
(k 0x153b7cf5394c5010934ac753f0939c9668e9625a93651d04b9)
(b 100
(k 0xfa754e4a743453c4552b296a7cd64141689c4bd47552b29f25acf4bba168fab27c95b4fecb21)
(b 130
(k 0x254f6a90859d5820f2489d536b1)
(k 0x3aced433048724c306227ca3e96d4c588da0493eb06722b6a0aa45888ea4e86ada7ec13dd66b704dd053f514b54b5217ba862331f4b4f9444445524a922c158838d053d1d51d59d2126d26e3))))
(b 178
(k 0x25b3d51543485354e49d87f2c67290a22051dd63e96a9260d6e870b4fcc9)
(b 154
(k 0x9fc74f94448ecb448567173442d67e549fe90a72648a0ce52d485831f060c7e7214359aa642888b1c7d4354cc13149b1533aac464d7356e8eb7ac68faa6a396c2c93)
(k 0x8f91f4267e7cbdca19ee26d1f56d377fa7ed1))))
(b 184
(k 0xff5950b4bd015c4326e271b2c4bdfe498c260aba24d6532e7a28d73112ba96a42b49c65189b324a324e6f1d)
(b 160
(k 0x4f40b328e5b052be868ca2260c2cc924d152ba5992660a2a64821da3059cc8c14e1ba8c732cd1520f3e20aa3184c12bc95454ce183114b5c623b5123b2d51515424ff2f)
(k 0x9b3fa2ac922264c8d534bd2d2dd434ed0942c27cc1a196a415464d896c15112b4c72e40e75b82a8288ce6467fc3c20b2d4863e45cc7475214b66ee3)))))
(b 117
(b 161
(b 82
(b 196
(k 0x142b321cc52d46f087b151d598e275a4c4c4e221a76968de3ea229f23c4fd313881427b38b6cc91c28898c5a1427b218dea71098798a478d2122c3184816888eb8ceb444ba9b)
(b 202
(k 0x262db50d0143c9b23a38a2e84a02e7444475365a9a2f70a75091e49a225a91d4d95713)
(b 190
(k 0x484f726d091a29abfc21ea655937391ee2274753d533ad3b58e42868ac136e373a16899ee709df671494d9a25b91e7902e8ea3d599f275a4d11)
(k 0x25b134755d4e50d0715a4d126ce13fdb68e8d14c6127ca231707baa5c66d94e80926b196e649fa899d72113638a1a42d2d29ceb909f28ba230f))))
(b 154
(b 92
(k 0x2a699c7d1d1f45ea1a77c45173e417c4f62834da4e73bcce4cd1b4b4afc74bab3)
(k 0x136b3484912d4b123c8703aaa5622f53e2b84aaccbd284792248f55d4c2f46f174435896a50858c6d1f5587bc752746d373f091588734c4bd4753e5c99219c7339cc955833b24750ea559cd3717))
(b 109
(b 92
(k 0x27eb73fc8e9928089ea0a7e3ac6c9f93eef04f9f93e93b6c2e8aea42511d46911b90a6a5dac91b849f30f)
(b 112
(k 0xa1039aacce0a341474f6951d4a70e22f95619c734a94e870511752a388690c4513e8299c4353e5029f)
(k 0xf691688ba34ac417c6764912ab36c1d4779f8be398ae37a2e6da6ca11b693a36278ceb39a213cd1425274cd0f8ba7c43873a1c9116da2778f627c7b6d942a7)))
(b 91
(k 0x11d8db247129c53bbd412f429d419f92a8ba1e4d93e7797ad111e4f9263896a26a8f9d4630758f9c4e15397adb)
(b 190
(k 0x344932d8cebd23e3794e5092675a2222e8f26c9f13ea768aa436d1e87936136a7254876889e379e406e68aa50e498891f49321d3e53942b7)
(b 199
(k 0x3aa846726c2e9023a9364a8faa927e649a2439de79039af4fa1e54e7c81453e499f56e152b729c9b689248f9de5e853a3db6223534cd81424db3e61e2ce9f21c8f29da25b)
(k 0xd14a8fa4994ea4a22ff15253a3e7c8e25e8f288c6c47cffac9267ca230f)))))))
(b 165
(k 0x6d949feaf07ac3204939928a96e1ce1e8e8c3474e72e5c68281f67a61c44752bc126693e98f05136b91927f9271d4a63717)
(b 107
(k 0x23a792e9124ab248f1c6a2a4423a84b25d64cd273fd15889b67f)
(k 0x38c351c5813fd2d2dd3546d1d0ff46d4e7193e598ba27ea738c9b1bcdb2ceb21a2f74342cdc71742d35a2829e7e7f166a8c6c79049cfc9b5991e4f89b68b8e3a3ac812248723c9f26d4945e12c3))))
(b 112
(b 187
(b 161
(b 109
(k 0x11b4a942c91d443512308ba1892a254d25083d17502a90957fa86988ba879fa29a0a7f0289d435204694487a2e9424f83ad1cfe1b435174690f50e71)
(b 130
(k 0x102a38da4e7f9063f974152879c8fe102ff46d46750717fa36b08be987313fa940ff27174a37fa361931b4ccfd9ca8695)
(k 0x87584a10713a986f9017553396d9467ea26eb0a944902508632a45b1ec4d30ca527c87388c2284893246d906439c4da4051343d3b3f50b2029fcccfea7)))
(k 0x1d6858ea3fbfc344ff292cc75820cab594a64e579668db2c68a366595f1d0c3948ba658ea97a868e8cb414872ccab1d40e2a361c7636f9))
(b 177
(b 194
k0
(b 180
(k 0x444889d685bbd1f08385a7ea09a2ff4551b4248891199a169db0275a128f899d761e292a193850676b3444a349e36f12be9fa2275a1edd)
(k 0x27e93a126da1e9989ea6277ce5090dbaca1699c9c49a6e93a7eb3a671b43d52f11e28d9ba0eb7f9ee8d9bae19ba1e071789451d3ad42c903abbe728f9fa7ba164fd274e53b56d678d9bb05)))
(b 197
(b 153
(k 0x1333fd11545151469cb020e2ff445b614e7f444a34e5de5790b4b51f0ead1184af374eb939892be2b131137fa669f852a72d17783fbfe4e0f2a52851d3762ac9)
(b 161
(k 0x93c251742d3343c1431fae94e29d4615dacbfcc328509112b338859cfcef4cc9fa6693b44eb4b50f3fc4c124955994e388184bf5d4c5091e54a6390f50b2407559cfd2d7787993849ceaef43e7305)
(k 0x1fa7f43d0b)))
(b 165
(k 0x5ccff3d414c9162b98b123a934be0a24d931b)
(b 161
(b 82
(k 0x4cc28da2598888b6ba53bfca9a66a1a622274768c250f21f05)
(k 0x1273449f4cc9f87d24e370513e2da728f94613984a247b68844ce4a30759ca7cdd3e81f43b17d3e61023995263e9d4710ea1310edb484cf539288fa8925566a90ce50926c9))
(k 0xdb59a22539a28495e0a09d5668f9a288bfcaf89a36e1))))))
(b 107
(b 165
(b 187
(k 0xdb3949ce33fd1b3448092754dee8b9260e2ad204891b4758da8c918a9c9d3d325ee80a1e7f)
(k 0x48d0531d2f454b51ee879fc345fe7ba468a9c61367965d55445093fd2924cb58da8c38d094492a22af7424fe7f926c9))
(k 0x38c1c683889d653a2ac942464a927196a978715446d88a8c4be4e475273fcdb889fc36d1549c6138d1b8881c5fea309b6d9fd4f17051c7dfe266ff28dd671a3b21))
(b 102
(b 187
(b 161
(b 82
(k 0x38d4d43879a293c4cfd5bd0b4e4b09fe969fa70ccc14349369860e3331454a3fd09384ea1236145d0b49c6746a389c27cce4badb)
(b 100
(k 0x31a25864d2cc8104798d862368f409b4145220b6db0f4b33fce230d434e4ff11bb68f5332cd025d13f3fe269c90f42db680849966b794c8f35cd144cff11938b12ac8c6409363d2269fc063675)
(k 0x2cd1240aa450e36912ac0bab34082ec6cab4052252847d1f1b36b241767223c8731c6326cda0e23911481144e12726189a289c25d4f522db)))
(k 0xe2918dacb36d292042e9668eb0c1fcd152a36519b6e1))
(b 177
(b 82
(k 0x1137fb850f0be78a7e87a4e85bbc45d0f49de243a16db23a88a1622687d85392a53d424d142de333)
(b 100
(k 0x27e757fa0293b8515226ef43cd136c27f098996a639a23be662831f4cd118da162271f26d0b6da02f1)
(k 0x1c4e11865296a2e8a140912c926d0915d8883a944a117672a93741368921da20408eb1b54a7a1853627bc5b60c23894270a1c89205926eacd15)))
(b 82
(k 0x26ca33c50b43c17378c2546879933348d153f4e7099c449b7f8a139d3317d092d4a4c2de2db)
(b 100
(k 0x226dd26cb540489a168296a42db64dbc44052fada4685936f9)
(k 0x10d36e13c4912a42871b78a66634542ce26123131c4599229b13f48ad4a196a9ea12a978b6c0dadb26c932042d4ba91424b378912c9)))))
(b 109
(b 149
(k 0x10f8dbc47f3ace706f4f4c94be668aa1e8fa7e06f1cee688aa42ea6e36e3)
(k 0x65b249b36d1b25e8da271d48424f117793344d098782eaa4c926c175524d9d5b615288a933347cef7189b1374154d1d2a69da22126821c7738eaa636f1))
(b 82
(k 0xf14b449dde6da668ba027e86ea5e54cccdb3bdc711127ad9de7e9c2899ba979ceeb)
(b 100
(k 0x44c51d5378c6d2336d2d054bc6360df7354c5336cef71c4444ddeeb)
(k 0x1fa9cc451f16ceb4546f1116da3697a4289af415b87bac5b1116d9d7277881be66f1055d651d8d8f199c45313fce73bd2d71a2aa9)))))))))⟩,
⟨(b 91
(b 160
(b 179
(k 0x14d5318c5699e994cc0d69962ae51310e13596acaad5145ab550215ac55cc0c385d253a2a39a8a679ab0b)
(b 173
(k 0x30cad0694f95a3192d2a4ea5ca2c5ca0662a2a8598e25c8f22c935693ed12d43190e81aca1cf45455313a9864d45130e16a7)
(k 0x40cb922e0ffbca64bb85a0e969ea7ba07350a78590b27cb5216a7468d222f0b5c88bbfca713e2f94f072e5351316294f0b39d3329)))
(b 181
(b 113
(k 0x117610a92492e5a89b4c837a6c2edb68b37cd13cd5a810db5d8a4b6d3325d3673837b24738de973455a572c40a52e269167187ba0aad73a0e6792b41456c1ccf265316d84d55ae717cf34ada28f)
(b 95
(b 197
(k 0x83ac52d354e133c839a26492ea7043998b6459c62783ca6ca76d992ad)
(k 0x73a79f4650ad859ee2d3fc15083b6d6a6895a58a34c913353a566fabab28638b4754ccdf2360e79b94345c27b8e6aea5a3e99f11))
(b 155
(b 158
(k 0x11f4cd21344c943d130ad99a1e68cacf3)
(k 0x2db334bc7cc936c7ba0e9a9e687b443dda2c4a0e73a468704d2049541de25694e21edf3dc799ef2b44d0728907384a743d5d21e839eec73ad9441e769594e41da26f9e72f))
(b 161
(k 0xf7234f31a44ee1e7ba56539923dda28383260e493dc45892bdb29d4185626895253a1c14edb98a228797a22e9f29da30b0a76d99250ab29997aeb)
(b 173
(k 0x68ab4ff33c71a3e459d66d94e0e72f1448742da28d0d14b43929f122f53141cb1092a74aca234862ad4d12c4124aea73aeb275)
(k 0xb2a16d54d4e10f768a6a64ab4cf087ab52e5a97a39a5a45842d5ae726ca768a3475))))))
(b 153
(k 0xff4ca9e52729a333083bfcf72268fc0dca6691a6184d56a98a64bb85b6cc938c7199a85a6b1111753a5af1)
(b 174
(b 130
(k 0x24281a17353a52d31c40e5a879ce94a1634c151112d8ba1ef1)
(k 0x1ce8f23ea73c4d52c43c6a688a466494f0f3d4e90b99a9ca4f84fc2d3243c8f7584adfe37a6c82a7c578f9052e481ad4bb96847b94992d423ec727c152342d4edb))
(b 188
(k 0x80972e925292a3e899ee9692d4fd0b2e60adb35511022d72e71ccc782a229990544616e30c746a5a889326a9254451f4b50216a96a82c739511354e70f)
(b 195
(k 0x1056dbc43fcc9789ca619631f2641e2ff6d972759864c9a3134441d6ff2e606808a0b6d03404e345cd1445e238c27e56db484d13ce168110171a2e8290545cdf879e68892143cf33461673)
(b 83
(k 0x3951353a0294bfd113d4f743c2b5ca96a226a9ee314d55cc0c485529aa2e88840db6a726cb92d48b8f8e67b97af1)
(k 0x3c4294440df3378986952e44bb3c991053a9864ca9c5051f2e5fe8b986949ea758c9809ee1a31347c68a3e4595ab921ca73ae0ae7))))))))
(b 161
(b 154
(k 0x86a2e88aa4b1047dcec9205524b97a39d625acfd0f42c4cdfe95a02888a9a22a98596b310f95093342c874452b2e5525ac54e122e3e8505cea92f63e96a02879f288864a1ce72f656ab)
(b 181
(b 99
(k 0x4ce230f3acb929c8b045d3cf95c94edb0814451e7586e7c8ea53b24bd)
(b 103
(b 83
(k 0xbb4f4d8fa87ccca739c29ea298a56db1318f83ecaca747a1ec93cc29d174d90e739be7998ad1)
(k 0x17432449288ba85cc4d5424b9084a1d92879aa689ef1104ba545188af441d2b1450e21f11344d23294e27f1f484f74ad073a9e6e5))
(k 0x21688a7d0f2d4ab)))
(b 145
(k 0xdb14e1134da9c8f24cb54092a3997b3f053d95b6759fe88853c248f8983f93e53b6e173109b6da5664a26ab099a6d52878ab6497b07)
(b 82
(k 0x102a92f4444a7989921cea929da3092ac969a27ba12759218582ad1668aa62edb13f44d2b21d570f)
(b 199
(k 0x12b2fa2e1281484e564aa4892f45ea2e7fa1690b442851f2e4a716d1e153175353f434f716d0208b73c5ca7559c2db03eaf5565394264933839a30f)
(k 0x3eaac1a64268a5aa91e48941c6da2683c3cc338441c975493e20ea929da25588faad17344a76d8ab878505314859287aa487aac34536a727cbd13f5493e44d17558a953b6c934b))))))
(b 121
(b 155
(b 95
(k 0x129425133e50f07f89a0e8fa1e13f6dc4d0f0db949ce99c1e72ff38c3e51e3d897539be399e715)
(k 0x23c1d62a83a7c959b6ab070ce5b6999c6144ab29e2aa11a41fe1e0eaa5c1cab21e7f7fa8a7189f2ac83a56439be7994e5d1364b9923e92a4f90e22c8714d4e559d62aa9))
(b 173
(k 0x1b68f0e4ef3a53e22ce94ad568d0d16257198a8271a125eaa4852b46908b558f6628fe039a7c7227af46da9c7f1ed1aa1)
(b 95
(k 0x267153fcc936ce90fe8a9c268c844b54b2adb6878ab29ce13f9de2362a610d11cc923f83ca9e2aa108f2d5b68795605b4fd4c4f778fe1de55d2d0f74a2abd1537fa2a708f6749a26488fa5d4ef5)
(k 0x10a77a9c39877924f51946d1fd154f91e318db559d6bd))))
(b 126
(b 95
(b 160
(k 0x970b93f9ea8acd4f90df1fe1a2a29f43cdb4b62e9fca42527f8ba861e7153d4d555ce34fe46314e34fccf99a2711)
(k 0x12323ce11ee5c9ce3d99f1512619f11399f28595689c3c739ca8590b48c7388b8c45d35919f29884bae62a9f9c2db))
(b 103
(k 0x81a2c7d394813ad534a4e908136cef40d05458fa989d6b912e0bf33409264591e559ca34879c544ce1ad5778813bcab42dc711)
(b 99
(k 0x8525cdb3bc718a6399b68b1de718fe4b97c3787794c7388926246b924d16c53ac172ef1a4814bd0142ce5459d6e70a8ae62e889b64b9c687926909bef9)
(k 0xad031a3d2e4392624d025a88aa04e51d442e52db135408eaef4faf4691e49b2acb9))))
(b 156
(b 181
(b 95
(k 0x10d484ff184a13d48d079648fa39cd44fd92538fee509b25d423fac23c89b7aaaa28952b92f4cf)
(k 0x2843a9523488d4b4ad5094f052044d87f25c12536549d65da527ca2ca71bc25cca40821a2c7f3e48737cd29ab45423eae43457a3ad5d2b52f29d055491ae5))
(b 160
(k 0x81cd427d7a559765c94f2938c2f6527c9867a94f170871d4a95e8d24f94e7a9862341fe5281a1c48d166945d4305)
(b 154
(k 0x11781ae4ab42c2ae9986a5a7cc8c1431f2f67e116a1558e627e3aaf4692e64705)
(b 148
(k 0x89a851723e72a068b8bd2860b3f42c396ba9f84cc5ce529e7241499394feab2122f4a18294e6197286a072320a5d89fa2c9947d561a26b45d2d4f85495d5345d291b5361247d16c8b1b54f07)
(b 130
(k 0x23f0944c1eb1f82a5a90a1a7fa069aa5e4ca52759ca39cfc4163e909ca94c1d0b)
(k 0x7aa843d5727294e8f26426d7272a523ea03230fe39499284264fe829ca36cfd1e7a89da3d294b51f3d4a1838993a5093d556c9))))))
(b 96
(b 181
(b 95
(k 0x3f9c645c447b29c22d075ca4272b6c2233339552d11ca54a6a539425c9ea1e48b1fd332667319e22c9)
(b 103
(k 0x56c0c29b0799a4655a167bc443acca19268cad0737cfa7994e3ac6921d5ae508b34829d2e37d34ad14ce33245c61256aa294a2d023ea6281856ccd093546743c7f38e22b9)
(k 0x11681324752341f2533fa6638d3341cf90f747a0edb31516b9)))
(b 171
(k 0x172628fe4588b839a2a10d2889c69484ce627f41ce35c83abfdcaa90a7409c6399521ee98a052314ee13fa0ec3)
(k 0xfe3996299c3ce906aaa60e39b448b03f984d54c8a961a0a5c8ab41cf950894dbd5743d3525cd130c346565ca6a90b546d061d954e7c9a27f40b6c205525085465639c8e22e3)))
(k 0x1933f38d0f23e889932341ca704bd4cbe4f9621a2c33952a1a2f762a0e3954f330d17ba7697a461165f315074ec54a9e0a2b4c30ad409726aa8496a2a6aaa622ef))))))),
(b 159
(b 117
(b 130
(b 176
(k 0x1154d42057f110b78997edd0975f96e45ae4cb)
(k 0x88ccc8f4c51323ac743c17317172262b944656909f262bdd0f4357f1532d071314fd7289a1a90a5e122b91d63a13383c4cbf6e997030a5c4cb71ce0e7c9ead7))
(b 124
(b 161
(b 192
(k 0x1114b51f3e440a626b9314e51e3bafd0727221f131fd1f0f91f3ba9ca0898a3cab4465a879ae23d2a2c99661)
(k 0x12145c4057e879d645a548bbe42274147a1e2268743d028095665a9c21d4e889f21b9d645a1f07))
(b 146
(k 0x4aa6a95afd1d41c5b8b240c444462e8ea64cb)
(b 116
(k 0xea8f44d353ac9953c709724cc04e343c0be811ce3e2b91e719df1112a4893229c95454eb1d)
(k 0x7ca1c49a12959c65b97d3f0479acea259965ba9c11f074593212d094354e7c822d724d3acf94dc542826141d4a41d3221d4e65c0c539d64ca0e7c8a2558bac7))))
(b 112
(b 196
(k 0x22c7f4ac5f91649a26b997c1768b3acf61025f1fc734ca5422c7b529e2759023a9720e64597cc74cc1c2027b5f8459ed4a5c9aea7)
(k 0x12d8ea128aa0e5523e7899a398a7a49ea7c9ae8584cc2cf1334d72fc738e8a535e0f2104cb6e3a7b9a636e0e5da2c41d4a5f9116b9ba6688ed5616ef))
(b 94
(b 160
(k 0xf92953b4fd792452f43c88c54f744d1d31c14f3f88c0c29e3a7ca230b)
(b 178
(k 0x9b34c7332c85a465f1a65f91639a5422b1791be4126f169a2275a7e5c996c50d789a9c222878a94a639ae65a172b)
(k 0x10b0a588a17234fcb932cf134c8b852d3c4d47c9529e3a669f2759960a789c848b3ad573e5e2db)))
(k 0x254a71f229db65f91613edb1cd3f1fce32663a75a944cca22fca743cab3e5b645bc4399de45a6689a7edd)))))
(b 121
(b 112
(b 149
(k 0x4ac4b4d383a563fa7f3355c35c9f8bbbc20e999994e959de7ca7e75a2721)
(b 161
(k 0x34ca2bf44d3f10a64a9c25a618b8428e65644a2c4fe0285a27213e4eb)
(b 113
(k 0x125999175d294ef3e515)
(b 165
k0
(b 101
(k 0x2430940d0b3ac4cd732ca1689a3e26655429d6c4c344c512369ea2c92a4b4f51b4592564215599965415153f3bd4947cc2aca7aa161b1d)
(k 0x8692aaa2ca6283a2a6507f5397e45a144354e98a541558bb5c732acef41d0a4849f1cc7f4552a99))))))
(b 105
k0
(b 132
(k 0x7f27ccb0994fb6d4b4fcf128ce3053c2489878da10babd7439524e33bd46488f25249da929599a8bc3cf7404ef45ae44bc9e4b84ba0c51244f144ca71f61e80899bc523405c6bf)
(k 0x1c97f1d26430a946937464b2c890d1999b632d164b8f277877c4c8b44ae44761e778d2999970d1321df4144d334fd4a349d64fcbf788ef44dba20d9721))))
(b 113
(b 112
(b 197
(k 0x216999545f454195161df0b425152aafcf10992a8fe4588b98a9498a8229a226891691)
(k 0x17f31091989de752663288b528ea7ca2445d9283a3e219d69fa260cab9a2c5910e67491336b84a328e135cd32aa7e3a9df5d))
(k 0x147333bc778f2bf10cdb22d033c4a50e34d922a48ea03aa465a6f22de213599c25aed332489))
(k 0x4cda255324b51cce3335171e47f22cab314bb))))
(b 117
(b 95
(b 121
(k 0x1fce2b71ccf9117aaa1296a467c88b92b753913e5b9d689816adc55388b753c7483a66779339f99a4cdd735)
(b 171
(k 0x242d143cef22c2470f6693e8087a6d91677a5cc90c2ac88dc85ba868b497ca78ea72b7)
(k 0x1614cca73e41cd6e4ba1e648ea1a2fd1fc754ccc92a8445deb725c7cb2507a8b5c0e6715996e7c88b104b71def9a8b343c85f334f935cfd29d2e3f835cbf213bcf941cc922d6ea5)))
(b 175
(b 161
(k 0x5fd5425e3e9996f3f2ac44ea68ba7e2cca74b4df3ad5524e8dcd50223f331558fa7ea7c6c64c4cc5a0cc42063699a7ea4a2307)
(b 101
(k 0x22d1da3b1c4fe3a2927922e827ca5b034440a723689116492e5ba266d891cfc8b326831f083c056e64a1a9a8ff33)
(k 0x4fd351d499845c6d332dc4fd665ba059a6893622e8b25cd12dd8e22e8b4fd0f1231ca7e99d0606dd2669f848a759a23a4b9e48b32606b9)))
(b 87
(b 161
(k 0x25c7f17ca2b347d3f22ceb44c2dd6675a5aa4a227795707)
(k 0x244344d72e48baca94c73340e6c522cb733d4a66c7448df27ea268387cc0d333f507acb744896e9f839a953343cef25cc96b820567650c2a52459b11))
(b 79
(k 0x17e3a996911a27ea66282d145cdb4ce3e66a953914a6e891374f9aca7240c0c2fa6225b314fcd736d4e2aac98392141d3140d1314f4bd045d53f1ac469213a3aa9ccb1c51117e72f1)
(k 0xbe917336ca65c441031b5999235cd329d3f8799645a224060ef1)))))
(b 121
(b 112
(b 95
(k 0x13317e1b414e55548490be519494236a56ba068ca4b1d03fb4d167782fa9c4f1fe67351216ba4a998fe9aa7edd)
(b 71
(k 0xf127e8bacb255754155455682a5484f91ae77a5e7ea269f913494f990b750d02569a1a6b99223683d24eb90828e2e8dd250d77a2705)
(b 87
(k 0x8ea34b93acf126a5c96614d4a7c93e319d759067c754a928d741cef33e0a1af214cdba511ba17d664199e7c8fa81)
(k 0x374ba2c94a1338ba6add2ccf93c4a53ac723bd334352140c6451051699ee0be8fc6d9275a7e375414d47f2050d99a2709))))
(b 132
(b 109
(k 0x20a51a4aa6690731d2240a71ad24d28188b27c8128c7f44e32dd0a722c7222d1266ae48ea2e28c7f22d9a83886c744d41d3e99)
(k 0x2124cc6d4e7f04fb76366599a808cd4c9e28b26a525352654682996779b61125145c39265354644e4d24cb2d16b90978b8973c5334661e89a02bf))
(b 152
(k 0xa7144810f153867a449f294f1a49ba849a429d4a409ba8907f38a641fc8b266929a89a9fc8b3e4a7849de1168326d0f314ef29d12b9)
(k 0x1fd72559ba39164cb22437566aaa0a7c99692864aacb922e92691352c95665a6415709528d22ad32758fd65c34226dd32e324486eacd133c4eb11978b2cd223cab32d3321))))
(b 113
(b 152
(b 126
(k 0x14c9b13c9d1768b0834e91640dde97232779326b9162f9f2b7)
(b 146
(k 0x109034c5e0ad129ce1082b2692283493c96e22cb34494d2961303264fd0fe34916449a24c99653c944d63e92841a95a24cc64425927796ef9)
(b 161
(k 0x8b22630884935163294b313145f29cb309d43c9434d6643d4645a625b9921131143d5d4d5df19)
(k 0x64c24754ccb70c9bda369fa1e77a66a4899a8c973bcc910687992d122d0e28d0f22c974d834a25595054932d2303))))
(b 132
(k 0x2fd1e6d93c4650336c9944cb529d667f0a4b5d3a8b906464b36697e9aa068b0b33a90e4883ca133f0a4c96a28f98a697888dd2447cf292a333f265aea31033f90147d1144d9a4c94e4057e4cdaeb7)
(b 112
(k 0x892454928a27034653f232bf3bc9d0834e95677b34f9109384a28191b92a0a7cb5c3c6326ba125f9327c8bf35)
(k 0xea793bc9fb5d3322c1a536488c28894e8fa666d9f20d28f25cdb5f899a2cf9034a5e327ca12bf36d9a9d))))
(b 125
(b 109
(b 126
(k 0x1ec3f632868b24d8f27311948c538d9de45a660fe9b314e6df2c43aa92268ef1fc8b36d0d07b8f8de4ca5e32d3)
(k 0x37c154694d87524319315be53923031be3f92e45962648f2538265169f1d4976993ad7083a74d209e5392e459a6923c877a1ecca2ec29d4a49be9d0ea1cc8632f1))
(k 0x1fce63092e698f26688bc651f29d3ab512222cdf29cd7434db4eaec992323c93a6886fa65033c4485323c93acd29d2eb1))
(k 0x1c311504c51ba6f851a0a3aa75668e9266294a07582c7c7f2944454a82a3a2fbbd015b956cd34c1d4975399a9981d51766c15094cd214e9ba0694bc3cef69884a3a88c7ca5484ef3756ebf))))))⟩⟩⟩,
⟨⟨⟨(b 117
(b 188
(b 124
(k 0x4262b2b02e4ef2b4d8d64b926378b92fab50725445d2a2fa94b1)
(k 0x25adb37ad40ee431fc735a916990ef22d6a6290e3fa94dd039bbd4a21eb9444dd378fa5882bc3cb50e6a534c933bcb15f8ab8de8797d1f2fc73215734ac16612cf2c53297))
(b 78
(b 112
(k 0x2e4dd4ac7d9025296a4f97c9703ea7cbf25cd19890a95021c055a08b49ab4b52790a4f890ccc8b325a307029964dd7d842becea708e12d453528192d49740a9c3fcd34acf73bd0b4cd4acf)
(b 130
(k 0x42cc53ec64c1cdb35889becd7424dd49ab48598f24d3383ac49527c7ba3e8ea22959ba3747d85a124553535c474ea4c9bb3f24299bee26a7)
(b 124
(k 0x2565f45d0726495a7e89a2e1729b2660ead147898fe99a2e838be0f184a05073ecdd8fa9cb1)
(k 0x2d429616839d6348ea789072b4a727df6db3744c889bd54e6997e81894a9d2d7dbbc778eb3bce3529e27da7e4f9ba23e993bcd74fd4e972c4b9))))
(b 67
(b 149
(k 0x4fc29d0281a67133acd71335ba624b9170b13f538e69984d6999f0f04fb4d3f3456e53c1c2053296a266792a5397eef)
(b 161
(b 83
(k 0x1035465a8a85946ac99882c59275d96429510fa9a9e75a8290ca442e2a838b729c97294b59f9a6206878a3654a5353fd011ff0b262eb9085f2dc9726cad2d65761)
(k 0x1d6a51442c4a2538839448a9494b2d18a9594e2cd04242d73a8ae3994a47847a945b9a5072d6622c2a5544b5594379a62a95))
(b 101
(b 129
(k 0x1de8106a2796e45c75091155bc44399b65b91741)
(b 195
(k 0x44dfe85adc85a3b0f3dc6744414d4e252a78e92d88bbc88a2e9aa3ac9)
(b 63
(k 0xff0d7386c241dea849de8acd4325c277a1675a3a8aa1f1113388a129f9a68ea1e7fd0483a6a69a029fa3e62a5627e8aa1f613bcc54ac2ee6664a7e87c1eca1deabadc8b4550f3269f29)
(k 0x88b14530534390245a9cf52248b9c6a08254d68f17d9347))))
(b 95
(b 197
(k 0x15577c2d133fd01424f533d07)
(b 185
(k 0x9a2c8b46524222a0684cb46789a9fd044cddef5085a156ee1)
(k 0x70a07653a42aee1a795d3a56d64429e1683a5687d54ff22a2a29cd745cd34fd2b0ef53b84f545424317aa9ea9699287c1ecb2933c75)))
(k 0x8b455d56d4541156e11ead08f4ba9cf516d941d6d18592e64a2671a7e77cd475)))))
(b 56
(b 102
(k 0x204fb10eae27f133dc81909167f831ab47599adc3a881899169586599b4427f1f1e29fccd4345d02528429a237a04a515e266eb242671d52a16348ea1d5f642dbaef)
(b 101
(k 0x20e298be67adc973bc42d2b299a68b0ce4792ebf)
(b 113
(k 0x47cc953d3f38cb72fc8b4cc22ec94d96e95315070c94b91e62a0e58b44ef)
(k 0x10b3249b2c4973bc7506b4d9925b92a5892e2fc9b27c45348b726ceafb12b2048f5693e588812c49b2d60e6285aadcc94abc413358b460e8b9165aa3e9592e5f8bf77992dd))))
(b 45
(b 210
(k 0x5f8f14992e4589315c671bc872dd02ad0bf879b63f96e88916b50c95697e3f90e5b96ab90454b96e13e6b15c5f24cd3458fea5)
(b 221
(b 101
(k 0x16e4b9263f91eeb11e4b8ce39afc7796e64a6a49929959a68b)
(b 113
(k 0x12ac91366bcacc52c44cd170734cef)
(k 0x6f2552b1624f8defb21e68a164a99277837a42a0ab49527de25116ea0a22282ad27cc57d9a45a9622dcb57d9ea7501bcd65f6498a5f96a4a93e3149758916254cf17d6e81)))
(b 179
(k 0x256bf10195a7e75a0ec938c256932fd5a42d624fb44ef)
(b 167
(k 0x4ccbf2dcb122cd111f68b145665aa2aaa7b9b6859d70717e56a820bf78a6761505372b)
(k 0x22aeb42c45d7e95a1f4141c98a8287a0e81ae4d105fa5cb724c7f1cc23d928b529365893e379a31d2622832145d0b4a9d6628bf2e50b3ad41958b740d3183bc44861681a12242d1839dedd)))))
(b 210
(k 0x404c90f18a9a70f2525fa3e888e633916759c66894f0b41c55da2848f29f92b4fc9b41c5f6496a7abdc3f93e2991625d7e5d885bdd4eef00fe512fa656e5f93e5d8c93453622c7f1bc5b10d4f33)
(b 196
(k 0x4ad928f314870ae9b1fcbb27cb102ba2d5a58b4410a3f97d325893e3992a4599eb70be6487e3689e2b886458dea7)
(b 160
(k 0x176b72fcb514c9f22c7b9ae8597ea7)
(b 192
(k 0x4db454b2fc431fc8b09fa1dee698c6298be859aeb719ce3081268be5b931529073451f1bc94c3c5f539aec9)
(b 180
(k 0x4fca72fc26cbe9f8ae8b8879d4872054ed134c7f10cab88fa9d3f909a6679c283adc58a0e9f87dc3d3545d4723e43cfd4ec9)
(k 0x29d5733c5f41c9fa2e83a12a5b4441d4e8ab16848be9bb2452d6ea2916759c6338b534cb129e1f0b)))))))))))
(b 113
(b 132
(k 0xea7d8fe6da5a44a6c0514499ca52ac9587a2cef0713b96a358be4492a45956b72c426d0352471255162c44d2d4871bd322162c8e2e9254b710f8591ea3a664d93622a3)
(b 112
(k 0x5fa9499045cd48952932830d795a66709fe77a2a9f82aca5132254120e0ee55418ff2f8e242c9a44d8489c466a041c05c333455073bdd226a350c95f9d6459fe7728df6ad0809dc4f999fe6b9d2b1)
(k 0xd156b74754b4951fd1506f2255a5898e9997e36cb1094c2d1740d07569626b1d47f68ba4a3)))
(b 108
k0
(b 121
(b 167
(b 102
(k 0x23f652651528cdd09a428596e91232a2a4aca45d1d495a2aeb05d518724ca8212d518c5193848b3a9f44cd45d3a824a8a2afd33254f14745d265465047528a95386cb13)
(k 0x9698a3fad438d0f699a2ab0ef3e9064c9c23b92ab711f544d2359322284863e693756ead))
(b 157
(b 149
(k 0x8ccec4a5de90a666886bcecbf346330b48d4140cf51415697e42d4e8199b0f)
(k 0x8b42c612650129c1c24585a02878fa56a4667855c04538fa2cc2d1a0a7454b30b52ca42fca7328a73e8592fca7528539f5331d))
(b 132
(k 0x41d0b4fc1fd3b5391609a999692a3e832ca4a53c6930f38c22d3e77881ca50142c693c4753743765e9fa0278c4c7d53890ca503334e12946b1c4751f532b704cca5de528e6339169984f5b9c6bf)
(b 112
(k 0x14957475224952628a9ae70a9c1069999992779e26e889bc5592654119277913293754f17226858851d4998e9d64a8a7235152aa67a94892b545256527890b44c892b5bb21)
(k 0x44ceaa4a1f1d0ab9fbc4a32243bd3252a1e8a913291de64a7e87b744fd55594eb5291a113559a54135de249409ad1559ae77c4d036e9c22ab1523405977846ca70a94f15143be26dd2565321)))))
(b 112
(k 0x1bb1541cef070cccef22f0a266e147512446927fa5242d1f164a711553bbc1fdd68b4a66a1ee5fcd4dd42c512668fd041ace15397f290a270a0e499de9f93f47e265dc4642a5)
(k 0x43ca32b435d324ba1e42ca3779a6a738cc52acbb)))))),
(b 160
(b 191
(b 117
(k 0x5496e8714f97976930af53cb72fa7e970977ca3c262f58797647887bb53f53c8f4b96ea7)
(k 0x41a74a321e75a4c8707ca4d3abb23c5191e21b53484f94e84350e97c451345d26ad2dc85847c5d0f194e976a0a53d173fd112ed0544d3f2ddc222e971e47d274b77c837d3d0f2761aa7))
(b 176
(b 102
(k 0xe907d86d3c912dc8c93a10274bb52e5494623276d56432f083d19423e982ad9470f)
(k 0x23e2ead31456a1a2428f3162e9d14276a2262a1a3e94154d1eaf08611771bb50f4b91747b042f99e4191138d42b7))
(k 0x5dc5c3056e28349384c13d44ec662eff3f429642769c28ca4a598ed17cbb23d83113a449946a784ea0c9345ca75d84758a5098247a4c9d718bb484bd1c64794253c45199f96f0d)))
(b 153
(b 112
(b 102
(k 0x388f67a8ee4389fbdd0b41522132971f4a12f9094ccf50ba4c8fa98a1638bfc9f1f2268e9d64caae2648d2447120652514ff85827a0c7516c7b17e6701)
(b 99
(k 0x425929f9ea4ec7c2560f87f01344eb3d5193b83ec05093f4f52fccce3)
(k 0xea1fcadfe772745f14a4b8fa2f84f4eaa3234930ea2a8c285a94ef0138c0eb092ccf5245263d88f9dcb32050b2452e4382aa53413d53d1333fc732f92f11245321ad3ac1)))
(b 97
(k 0x23d1129ca1464f531420275479ee6293637cfc972567b9ea7484a5d2a780b248b9d21d67f9f2c13a622d110985a524fd173a50188b8c252a748d0b749ee0c6a726e2edb)
(b 124
(b 117
(k 0x3d425e3e7ac053d3acf93f44adfa15e972cc9b29c53a44a180c241c55e479665682aa4c97509361b4933ad4a284a54d44fca6a73ad2311)
(k 0x99ab4a5146569264babc9126cb3222e921a8ea227ca0a7b9ea759fa998468eb0174922a7))
(b 100
(k 0x40666ad10b24e8a212569d4c599ba4123333a4c53b91a1bd361d2814455a4ccad3a50b38c4d1c4f947942af1174adfe8583abb4f51550906f80ba666a7)
(k 0x17c21e668b9d28cb8c1fe87204913b4f5609d2d129c4ace945caa509267195e45caf24ce34fcb133880a56a722e88a1694b050d2c5fe97)))))
(b 97
(b 163
(b 99
(k 0x8f8992f3f226c922edb43cb740409e8f1ccea29db64296f33)
(k 0x47cc52ec36e02648de1056dbdcfd44c6f0b25191e3e92f01539f262976d92264d84f6033f45c9747906358fa404a71ac7d5b9762029b47c7d45d236db3c43d4eb68c980a7e5b83e6470145db6c1))
(b 165
(b 191
(k 0x4acb71ee85b4519414bd16d8597a5bc9d010bd439eee3085b65365d95b53a32db)
(b 176
(k 0x95a853d29519584bd12795a6a1a32b3a4b736c7d40a331112b9ca628289b25c8323c7336cb729e4ed9)
(k 0x121bd96ef745d0152d0f465091315b99287a968c946445a284cac50a22959fe9889b29d3190a6a608fa87a128cb6c86917909c65e9b687a0221e6de46233d)))
(b 157
(b 147
(k 0x9790c2c95c7519071d6e17054951114d42d5126e422477d8ea2282823d36a32dc9738e5301)
(k 0x2932980a0b2124b1120b1912206badc2c42e7a94a5f0145e422170188a32cf29a0b30b4750913d4ca3a85c06424ae22c1))
(b 164
(b 147
(k 0x14aa32dc52b8ca925c29e3e8097647ad260a6285bfc329828097647a5271a1611f3738d0b52c441b7210a32787e5b9b625c8f75cfd1d8fa160a2a3cea85c7d29475c68097705)
(k 0x2b4c14c49ba62a148d0b09fb8d0b8696e8b84ada28725c8f10ee360c450513f86a0a9483a9b4819e895a3c9b1649708f64a9c4d315820a51d51ea3052a3e7ee32ecb767906222554349fc154321))
(b 158
(k 0x1010205fec1416232b14e82a622c8a6a62811b45923d8321044582ff43e56899fb0d1013066686813e4f1f3460ad9)
(k 0x60cf49b1ac7d4640fb0545db623c6b26e16d93144f50d3162267a128ea0a8c84ccd3112dd1d6cbf411133cf55a21260c8505679113051d415296c94301))))))
(b 90
(b 124
(b 102
(k 0xf728c4f1e54d4048fa027e9ee973a46d20206d90c3498c251d4446cc15ef3f)
(k 0x22ee33d5314fc91a52999fae903abdd514cd420a8c14eaf73b4e93f55ad90f742a12949da7c8f76c848bdcf53e5421b4445ee849d27c8f97a9da2d1eb3126d4ac1))
(b 100
(b 102
(k 0x1ea989d4e920a7482459ef73ad013a5053a9433f)
(b 147
(k 0x294793fc0eaf941646859fee30e948e027b9fe7accc45dfe829d61d29e9d6024a4a54753d2bc278ca26e7a75445ef3f)
(k 0x266e34ac4067a94ba4eb44cf742c3a4425d73d9f9da85a0a0eaed414ff3dcf507f93cea849c6829d294a233f678e2509f2af)))
(b 130
(k 0x7c94a85a6639b64932847f9f27ba163694248867184911b54ac1081245827a9f2999053fced2827a93d7f9fac11f4a11c4f94283aa0aad234854c4711f49ea526ca227c9297ab04f2af)
(k 0x21b052663dced414ff279fad93e4232674fd5a67ba40ea50af42b9c6a56c8752c4e333d2b42ced2855e4f53f45d2b42ce30ae71a94a1608fd47cf74a50b18d4e97))))
(b 188
(b 117
(b 94
(k 0x38e427acf4c505e80ac4ed284771ea222f9404a99eaa284a5276a165f1ee7c9ea13f7ac050d4467a21ea9948ed1bc2f344e34061681)
(k 0x670809da5f1bcdb87a7e93a4cbb2c4772448704f67f11439112a52684936e30877c922749ea3e5263e487284e632b44509013d481284e33f4653b52648840c046f19d36c9))
(b 147
(k 0x9b24c9928424dc6a91c682a16509f268a8c68992055a2a853d2c4e94ba521f31f1a4404ad3acf52951a040ea836895e58932549464cc3eb24a525d4273)
(k 0x324f5484fd3e4d1097ab4ca58b8c3e616869fa7b9ea3d4973b4a91f4913a87c9429320c7542c972c4bb39abc94885a66c538cbb76a32102a367936544325da51a3284a04d14455ae9)))
(b 195
(b 76
(k 0x1daaf033a956ecf10a49899bb5093d5055b9f2a12c4bb12e57962549465db64444f97e9ea27e97295172dca17b824353769ee7e9fe972de16c1)
(b 117
(k 0xf2f93d5133f50d3fcb290e4d9929494253922f7053b249e4850d4fd2e48911425a2eb0445db2b5494e488065f32b45d0d4844261ea2a42ed2dd2f0b)
(k 0xa310a5092e244f9678fa58abcb30ea51942428ca59adc43ca32ddf2329226490b45cf73e4eaa70fa7c96e518cad9)))
(k 0x29d1343ce92668c99e849d26c9eaeb1bce305bcbe6653a524ba8222333465294ac97759c7010a3434ad2849e719a2283334a425e7b0919b4ca8275c458223e75405290e34cc45b2f7)))))))⟩,
⟨(b 121
(b 187
(b 112
(b 85
(k 0x1ae8342d010832ca549f0404cf336b9f29eb34c907b20a0e7094d475ae189eac1082359824a9ea1ead32c8833d5c2a7)
(b 63
(k 0x216e141cf9254a54753f1653e476fb334dd454278a29f99a731066094e779f283a564ab5c22b57c094a808955563a3a55722ef929515576523bd1342dbad3)
(b 52
(k 0x196368aa891c409e83999de23f0b38a26cd1040c2831b4891ec9a468b9a26928d6cb38882a711594ab43a9ea2289a3481d63b2d3d541384c2c1)
(k 0xe241b2c2fab489474fb3e4384c28e8ea449f6c107082e4d15431658dd32c2d449574a8228aad70b44d1d4ab3bce16095b5d))))
(b 102
(k 0x5549713c611b47f44d0928cdd4943ed331d9d655a4a779ae7088e9bb174ce2632596750977796a3f9566894665a0c10f55ca5b6779a60c2db899969f0e1388da1f2fb454ab374e1344c2ad)
(b 117
(k 0x5f23c64a6c9733445d3f399c29991e749164b839a7d554fddeb521e8b99292a82458fe6d86dca5133bd3e84aaca09c23ca06504c26e862ad)
(k 0xdd2d5331fca3334bf2ac505565f81b62e6b37495464e156996e943442d0f4f9166ba7e4b9466697ed3))))
(b 163
(b 117
(k 0x8baaca54350729c246f98ba1e2933354c8b4e4d13250f4fe0f2921e999de5390b1d)
(k 0x4f459df17202869de899c203e64add0f0fa929c2a3bbc8f8ba9c999231fcab25c9f28ca72fe1e6d9de22eef03eb760e8994e9f8ff333dd6ed3))
(b 171
(b 117
(k 0x16ed311699a1e77d3cc91337daaa649c30716ebd9928792e77aaaa70e35293e5396e95)
(b 132
(k 0x33d244193e6d9de538fe9fadcbf38c792ac26d562ca5b0f)
(k 0x123a094a949de6eba4cd047ee717998fb3755a9692ab70db64889bee1e65a5a4fd0f4b5de7083a57247c5d072e65cb2d153bd1d25a749c265bee66a7)))
(b 203
(b 67
(b 117
(k 0x5f99add0f254c93e4267514a4b296a94751925b8ce4f9c634e1f1d)
(k 0x1df174750143cf932c12b5d4ae52266d73bccd2b61a8eadc32c9529d6e55a1e7cb4c20d0a7c99e14eb73bd0f3252a56bec1c3295392a10d949aca51d55a67a3ae9))
(k 0x2b5091d4cb084b85132b666669deb7086ce4ef5ba127c972d30a8c061a8ca3a878ada4b4b386164ccad48e12e9))
(k 0x8bbe54d32c2675594b4c75375091295ba028b95a91a1283ba40b2cbaaa330d)))))
(b 117
(b 112
(b 67
(b 146
(k 0x83b240b142a545f85a0f214fcf50f97aa6e85bbc0c6a78b81ccbe7b1fe028a83fb4c73858f515534aeeb8c860f33)
(b 101
(k 0x102a70ec2831f4a5037084a49f174251140845c7dea5f04f3d916439c65d8ce1d8e61ff1f4ccd332d073bd152f96495)
(k 0x699341def71697c95027a9dc28a92a243294cc810c4430ec7319c8b3fc44643152067a9c6ef2fafc4b90e3f869a27112670b455173bcbe42df2cd)))
(b 177
(b 85
(k 0x813e447d02809c6329a2bf1a47d3d44861677911484f5998d2d7)
(b 63
(k 0xd7424494544cd738f8928599b51133a0c441cd7e8592b42dae77a0e8ac846ba0e5f99af5)
(k 0x7d888c561204a725b073e411f24a05090bef54454a218709025f29cd3194ef5f9333d53f55daf730555f8553bdae85a523483129ce18192b5d)))
(b 199
(k 0x214b3292540f682669ae3a88a70a0e8a92a4102fafc31168104b6bf3350a2668fa0289a128aa0e5f2c453224952aa047d06ba2e8f9047d2fa0ef50cd3a8a234aba41ca71e84a1334397caa3e92b03)
(b 210
(b 34
(b 85
(k 0x1334097d014251511199b34f50e141d1f45d0190a56779ead7)
(k 0x10777ca52b4952d0c4544a599a1677c444cd9af50a58fa0210f336b8abb854b32ceb554a70c55d85c85152168b9927b9de3bcf74cc8703))
(k 0x10927f114a499c0d153bc2099a438411a46252973204872943140d5d2a82fb350141d151a50b210d777a0652916f5))
(b 85
(k 0x40a227797ca7334f512b90a2a77a5a41dead7)
(k 0x2fa042a8ef42533408d22889997dea204bf10ccd90dcc505036b97e349eb5d2661af5145485c25114099a288296276141c510c4f94ae4247cd741dea59))))))
(b 124
(k 0x33ae5212c4ad22e718b28484da3e3e53a9456a42a08ad408c24a8612054ebf3d429481444f51662e5c91156962d709b52a9e8489a5894e102a741d5b03)
(b 94
(b 126
(k 0x3bc21eef2b6a6499a6529b610cd32fc9336e9e5f2e42e723779b6f910222840b6c935293ecf)
(k 0x14f1c68f8ef38c71c7cf52c921455094459ea505923e2e84a3e81a020d384a2a5933e1e6884991e69a94b171afc24263858a1c5cad4ad2587a467a889c5d232fc7327dded7))
(k 0x1e54e07985a9db6958ce9b22c931f4b11cc2b485538fe4f8e6d709b08140cfb2fa2d5abf))))
(b 113
(b 112
(b 126
(k 0xbe891c47f0ce086891c47f458aa43d3c83214428b22a95a05565bece3391128d)
(k 0x1d30b44cf747d09058924850fa0651a94f51d28a9de7d9a641838954ff40cef539eabf0e241899b8503539ea21283ccd0b69899c2d62d7))
(k 0x11e5892e8590e5dba49b28c7f0b64190e17eef424ad4b841a6c206e985b5cbf51a9c1d2596ba161c6e90e92cc3c8b08ac26227a882674d94a42b4ccd))
(b 105
k0
(b 129
(k 0x1fc295a63085265ea7bbd09538e21f413e66879c6930eaa751afccb2acbb)
(b 112
(b 126
(b 187
(k 0x17c21423ef5b29c261455032691a2a902834653d2c417394a7b0b70a3289043a7a7a5289ec7d5d5954f2a87a934e1554c23691a71)
(b 196
(k 0xf50ec3d4fa4d1846512f899de80a2e5f15d80a169fa2ea49f61177fdcd0b44d033091a7107127840d44f547e1a4691740d131c25d8fe7ac451547c45dc240e3e8a93cc283)
(k 0x38c2c8fa2685bfd1540d11404a7a1a88a7e1768317cd74653d4e62eef)))
(b 146
(k 0x41dc277a2f334ac14a31b847d99a86778a681a9cc904aa16427488748490a23073d51f4066664a7eb101eb11b2a3a8bccd2180821d633383a2a14e399063eccc4292a2090638c851585a06d3)
(k 0x13f4bda6ef3fd1f107219a65d9a28fccc206492c823ea72cd461a10a899092a7a976164b142c8934c95454852ecc2a5)))
(k 0x26703099c34aa4d8f21a69f21c8c9c6cd29d2e266e964ac48b))))))),
(b 146
(b 165
(b 190
(k 0x5342bcc32ad950d2e51d32c09d9c9a55e8e884c157260a9351149a6a3b151418ba3a82996c72628aa8288a1a829f49098218f2f3855e325628e8634bd1d5baa729)
(b 160
(k 0x2629da2ac911d88a326157b58d5d8aa2f2f0b94ba8e8498e45d5394a3b23)
(b 130
(k 0x73a46fd45543415114a51d52d472b22f6c74347da0a524a60a65a328ea22a1a2b1f28291a96948c997a3a25c5324e8717)
(k 0x94a5d1f28c2a6a5a52978fa22a1a0a3fade9da46028f0e4f3bd8cb18992e46b348fe8aa5c8f8bb24fd))))
(b 183
(b 113
(k 0x2ca990a787add1b4253f24e8da128b28c28e1a5ba6a9f8f14352e8ac7c1ad2e2996e1fa7f1a5154188694546d1)
(k 0x324992bcd1444a710f5394648a224e8fac33340deb1878fe519164c9a2bd11d1948d3c4a23193a3a8789d52946d113e8d54748d15d889f47545532b7))
(b 156
(k 0x10d1661330d2cd1d9997ab1a969fa5c1333386b250511d2e60a20b318fa9a94a767ea5e938acc8c7d32d2724e1ad1)
(b 102
(b 112
(k 0x4ceca512954317c3d8bf292c41fcc6419327d)
(k 0x106779fcb324d1b2125c90d55529265175258e498fa59a8cb13044a49399a3691996579665198e5c877ae50658a5c5c92619898a5251944cb24ca635a860b998c8d43419fad1))
(b 84
(k 0x12ec98fc2463c34fd4151543c4c61e93946b13443461e4590f4264a8a84bc7cef28c54d3b4bb461a7eae425cef999316161e79a4e04c93d2e2b87f3350d273463eb7)
(b 75
(k 0x20b31105989c20d2b72ccb186ce52511f82a1a888a7c34b934d243062287a9231d51474545de8da674186a6459531579e29aa9a8e8af445359285ccbeb72c4c72e61b09)
(k 0xe6b70c721e3ea313629a2c424695b93e918de3593623b44344bd2652e60a2207f689442662268a4d6e08fdcd26b727c9b4ce9e5f)))))))
(b 156
(b 130
(k 0x2e44fd728f8e694c245cc4ccb27e479971d1960fa754951d91a27051493051a36a9a598fa8e8aec6509414af5cc542e62a12eb92649330e4675a260e69b2f4b930d970d)
(k 0x11d31c4fcfe47ae4bd125434999788ec344ca3a5ec552530d358f9152751d27d1f15c22d72b7a3e60a3e4e535133c5194d51d1729893292a33154167e971fa0e6b129c5f8fa4e3f84cae51ec9))
(b 126
(b 112
(k 0x11345c9702762351455e73f4cd273ac226819f9d67c829c4d33779fc4c4e64ea9693844d028c93a4f9f9271f)
(b 160
(k 0x1825a83ecd4c74a6925ca641fc9f39a2629916b314393a46a7a5229f0d49529998c189841a26b509aa3a7f8cccd5b4a4f19fc4429f2991be4eb)
(k 0x4f9825ca2c4f91ea58de45858a7e362cc4ca228c98ab9cbc8f22e660cf26d671318c732c4833167e2631b3e4833148f21a8c99e598e607e7320c4f62cce3e97)))
(b 161
(b 186
(b 202
(k 0x212a7cc4b706f5192e835242d4bd1cd2e2254622a775bb3c54d965a9465ba224791719)
(k 0x11b2dc7323c56636ab9535854749d574a565526129ca328ba0b3111b4259293946639160ea7d424735bb84615198d8e6a4992cc98e0c941d04c50bd2f98b334661315))
(b 178
(k 0x454c13f4272c977a7689a662ccc365a2b0d4440e6cb29e920734d94ecb454ef324b79d95d5262319)
(k 0x1df271cc4453193a2e398be7edbceb24e8ba86989d63ac9f49ca32dcef899fb5f08dbbd464fa328b8be64884bbd171ccfe7ed3c89966226b31ccb78c916989d73f)))
(b 121
(b 186
(b 112
(k 0xe1454732049927c8a8e640992a5a1e5f)
(k 0x31427d7a4d8be41b44b949ca746c27d5e9194e41a2cc905ca0c63ab93209970abe82398f920cd20d2b98a88a9ad7a97063708409bc4f11c7326453344a75790e2b97aa3))
(b 196
(k 0x7f5c9173b07f3899670870abd0d524bd41a2a6090d3058a9914f92bac4b9134549932c9e15c8332e1e3793e226e143cfea7)
(b 181
(k 0x2f4f92bc524929d9d66898a2f4af204cb7cca414eb98693a6095e4a5f3090f95798a6096e538af304b729cbe99)
(k 0x2be124c8be609869b2f4ef3247c8beb724e649a24bdde65932a711b4251d4166221f4f929d670a2612f89a0aef48cdd21c9932cfd0344975b89b854e1a31b4bd273f429da24f9362fc5df329))))
(b 181
(b 96
(k 0xb31fc3051e65a2c227095ca8c17d6a51a1e1a84ec64b90e4796591e97049a6566d1)
(k 0xa4adcbd0b94c97a6884ccc4e15256e83084a056e2e492478971fd3265a9c132733466270b145251d5bb3c4c9e687a7e97839c3d475bd3f46e762bb353763e1352bae49932ce1375a319))
(k 0x21ab90975ca3cbd19e2ae87c351d33e460dd87b551d989cc87a928c853b461acb094b25314fd1943535298d24592ee1)))))))⟩⟩,
⟨⟨(b 165
(b 167
(k 0x185512247d48443cc290acc28a61b5a2a2d72747d17a8a42a14a448d0f418ce649a26da422832736d2948d15484a14f85064e908555a4c54950529719e443d23ca893a7ce348e0a5c96f39)
(k 0x8b9e50948d394942371748e92ae9bf0510f69891d24f54e53245d0f8492f48d0b4251f49cc110993992123cba2b4387a8b173cd0521093c5ce95d4f2469de9c84698539a28c4c5d4f2dd392b64329))
(b 186
(b 167
(k 0x86ccc5a54154666cb49c116c599a9a7199270b052147493a829f95a5b99271a43050836491691a2ea7829eb6a1d054f879c62d2831f58530527324b953ca1116a09923ca9e6715)
(b 159
(k 0x2d3153250d0cba6a828696ea9ccd451c3211c265a466497214f333063a94cfd0f)
(b 154
(k 0x18b3f4151d52422b33629926dc5c20a713ca1e6da528e946d3)
(b 164
(k 0x2a5396da531746d53434d30f327141345bea991d5062e65ccc3065282a4a99c841cd1e518539e52264831a9c8f28d5a5b9073f)
(k 0x8bccd0925cb73250d15599a4a4044e6ab334fd0f21f25a0892cce3a21ea0b4d212860af5)))))
(b 207
(b 173
(b 99
(k 0x226919929f95a71becfd0b330912ef46cf513f7d9fa55a36529e521)
(k 0x20e7d1c4e32cc1e5c2b91c68d9161567d3ee1e9089122ddec5045992353c9129cab43862e1f644c5cef27d665692146d0f5ed393c91aa7))
(b 167
(b 181
(k 0x2267ecdd0f49c3aa4e50d04b90a1b4a2eac81a9e4a7a0ccc505825683cc3d8a5c94323)
(b 109
(k 0xb938cef1233f9b6459df275040759eb05522c9425cc3c304a71fd5229dc25c98a5082458ae12868333)
(k 0x99aa4514e4b907d9c853aa539515da1654270b2c488f29c8a724539369c65368253d2343539549c21e53d53443e9e91aa50d13d29db63fb84a6d0666c1)))
(b 185
(k 0x22f15424e346cfd37ca08b260952ef)
(b 182
(b 203
(k 0x3142d0fcd11d40e70f325da29aed384f2c103151653ccd3f76b2c4cdc7150a7389422347f28c8b62a7ab3)
(k 0x44acc22566ac899aa4f5565da9cb2c21f5576ca43856631860996ed97845b04cb2846d55a2a0c1549c2ed38cf52853208b69acca108b69942308b264b2d734d))
(k 0x65ca55938470a125ba4250982569fb4d38c14f0f425156999213d5998241b4d1599d044be9a535294bca6284fe8a87932c4c9fa778f2b323682df)))))
(b 200
(b 159
(k 0x304d3484b721e4052f1fd0f99a4a71c2cd141c4ce169fa0e71c744fcd1b487364a3a908cb114f52fca734515878749828a98b4d22b1d18274d044f9426288353b2e6717)
(b 191
(k 0x38ebb055152530482c85530ef929828eb7d0d048ebb89414f29297232d239c91ae9)
(b 199
(k 0x1eb1742c609c6809be919ea5095b4d15538cc58b85398b17748cb29cc5304d36fd046297253aa23d5428395b05)
(b 103
(k 0x779f48b07aace1e21ee94593e7e839c5dc668b141c51622c8327ddea703ab7e9a80a1692a1a91a3ac1)
(b 95
(k 0x22a7498286d05251a660c7521090c5e9a709829eaaa8a8f5304e38eda47a9d260927485157088ba847d2249b48d9759)
(k 0x609d259ccd053447d172a0b7c22f2f42e9a1672f829a23ea463d4db8e8df45c74c2d0d48d25416b289))))))
(b 130
(b 102
(b 167
(k 0x53e4f0b3f5154852f4fd0f1453264e87c4c504fe3a8f29e8ee2827d7e99618d412cced36ee733)
(k 0x10774a1b0b083c2dd27aab68a992899967ec5c4cdfadf1161fc1f01198e2e8b1e51e0b28b3f4c94cd96f7))
(b 120
(k 0x4d94645a47418b8a36f972813a44ce2e859da73146ab2460ff2393a8a51a2a90a7e22f4122ced27c519362c912599427f99a1efb)
(b 99
(k 0xe69f25c7e9f6649569197d3f10b264b25348123e12559da711b6769ea7ba129194707)
(b 117
(k 0x7f5dc4f62f0b4bced454df12e45d1e9f9366f93f4147427e2e8ec1c22e47c1db67ea46a08489e46d0794d92e4fa054103c8ed364faa67afb)
(k 0x994a4ab0999ed047141c3cc1420f7d505d22293d8aa9a2689cc1e0afb)))))
(b 109
(b 167
(k 0xdb38cef484718de3f94f3f0d34f8de3f86f1fd4f2714e26ca71dcc1a096e4585360e9f6d84dcf4a780891b143aa9cff33)
(b 102
(k 0x112cb4cc3f992518ea45b844fbbcab)
(b 120
(k 0x79a0956e322c45e66859fa4cdc6939ee7f)
(k 0xe308d99e029b2445f2fcb74bcab25c9f21aa285a2129b27c8b9c291a644d92e4593ea9a6855bd4d33be3ac1080d55392c8f226a0e1e53e7192145ce33bcbea1))))
(k 0x1166da3d0122e8091e69ccc53bbcb703cb6e2e649d20e733424f780841bdddf3f2669388317c8f8b9de1c48323e3ae3))))))),
(b 161
(b 191
(b 89
(k 0xad2fcb90ad2e60a4eaaa5292b1f2ac8792a0ab3eddc955060a74aab2d11b47a1e89a9a5292a2570546e2a9884596ead83baca5a2a64864bacb92ad538d9b6f9)
(b 79
(k 0x96a3f413e4eb069a5d4a5693e2367d2b4b15597f4f087aacb13e92b391f2568d2528da4a97ea3)
(b 59
(k 0x4ebac21d394ebe42952e7d082ab5227c843bad2a309821258da1eab47c6f3e92423c8a6095a455253e9d282a5a48972529a4bf)
(k 0x592542743d348b339225610915c8aa369827c92a65855b4ccb3e97f25))))
(b 199
(b 71
(b 165
(k 0x8b324a32dcad36d4321e8ad049715a66ae421eab4550eaf8f73260f2d)
(k 0x1f442dd655a7e839a698972968df252b42169d41d161ce5aa0956c10bb4e912479264b95549517405073f542cb1d63e896c1d0f23d9315))
(b 116
(k 0x216a94044fc793aa2e8f1fa64c54d3)
(b 81
(k 0x22aa93e4454f29688a9e4f94b51a124ea65dc459131548b24a90f65d642cad27aa5a14892511f23a9969287e9d62b41)
(b 76
(k 0xeb07216838f32d454cb624515045091a25c6122cea2299622a75a08a31f08927596469524b4a943c59454ea43d073f48d4abac5045922531274ea21f6962428297c4a5a791251af9)
(k 0x46e031f3ac4b596989a70b21e4ebe51510f459ee7ea162ec46e4a8ac3d3f23dd627ea325cb73251543cdb5063e097c4a5b1b2dcc94550f36df287)))))
(b 103
(b 215
(k 0x8d0a13060e558fb2d274ff4f412b1f7f94612a7323d1f1f51b3112746e9e879565c91e838a1255460e66f41c2920e7d2fd1b25)
(k 0x29b711898aa5a29f8992d448d1823a91a669fe5c94a5f852e247531275a34bf1c87fb05251f48d34cc485896a34a547a1e7f8b4bad255597e46d89294ff494a35a42565a92a3ec495a5fa362b41))
(b 87
(b 215
(b 193
(k 0x105699d21aa34a12e4ab1a4398a6458fa509d442d0f929ee7ea0e9eac24aa9acb)
(k 0x2761655a2c8d43c285ea4a97211a7d22c730e67536ccb116b982c7c26b077a9310f4a15349d32e0a4a91f41d0f46c6dc164aeb))
(k 0x2422e9e4115d62e9968f8fb2528cf91f22c4e9254e62f8aa668fa8d))
k0))))
(b 116
(b 173
(b 191
(k 0x2167a96e90a751534c3de3e979d637c9c15a69294b97b9b674cfc4fcdb47a162e49391891ae53b2bd412952f69a2ae3)
(k 0x71a3e5794a38d510db7aa9a7faae13b6511eeb294ff2e4659f9a610ef734d5148dc71f1d31534d2438e16a8a4612e71a7413dee21cf77194ad38f9693a4fd2862aa9))
(b 191
(k 0x1233ac38d325792e52c54db0595ba7e8aa46698454c9b6e9132f724a89bd4b91ee3a44e91e97963271be1680825e4717434db455c6f9)
(b 95
(k 0x7aab32507aa951e295a6329ff41047a861a749f285842e4ef93a5a67fcd451cafa08165c65bc066b15)
(k 0xff454f94d4f523c4e5ea7b847c5d1f7fa467ea1611f93d35497c9d212f50602e342ceb8aabc4e9f2858569531744d0b7f9d2b9))))
(b 126
(b 173
(b 191
(k 0x1b68da2ce34ec469168da16e94b434e3635832a9434a34b94ba5af91434ea7eeb)
(k 0xeb1d66daca879c71f2e4f90eb8d9c67fd44e92a213f8dbad0b43cdf3d501ac9c6894545062a809ea07dc4bd55152569504b94063e1b69d4c50f455d6a9))
(b 165
(k 0x13b391e45a66a5045263685cd5a64ea65150834e896a7ca338cb736d1a06b93c2d170594b94691c6ce352814d4ea5e4f0b4051724e8b8ca51aa65cc6d3329)
(k 0xb4cd53252a5315046cecb99492e51952e91354ca3eff4b422e3e405135ca5a9a845c04eb5650f2272965852d3443e4686cd46fa1e80b2c596268d8ee51ca532f5)))
(b 101
(b 191
(k 0x85916e95241a4fa3ca0e80a1b1f1018f9ee9904bc560a839766091e7b9eaa1a1aeb22a05923da66fa5cf741e4e1a6f771a46518a5c2d0141db60e6971f56d11f4b95a8f2ed4912385b0636f9)
(b 186
(k 0x7fcd4a95052145408f51bacf71cc75b6cb734e9203f22c8f69bdceb54c150d3e44d4a14348f7a9f269a9a8a9fe99)
(k 0xff4ed053acf91893e932aba02bc89328d13759f220274d04df14199a1e89946eb073878a343dd69fc169315)))
(k 0x4b9c7012b21a658cee5244ba4f7242969d29dad225cab28cb123c7f759fa71c14ff)))))⟩,
⟨(b 157
(b 102
(b 91
(b 125
(k 0x709c6832f60d055b448ce29713d38adaa09c2d1246448e270888906651c6667f)
(k 0x2246d3186a7091b453143f8ca60831a8dc26d9244bcca78a6a4aa2211a65ac9746392e80a16248fe46dae6d885c148d3fd2f20ac777965305114f5c271))
(b 82
(b 188
(k 0x2eb5d5d17d3949ce14cc3aa162e9c2c705d4be5a8698e28d393a8a335d729b102389962ce9fbbcdb49ca6628449524d5199287)
(k 0x26e2e20c7126c6565cccfd36c25f173ae6609b51cbcdb85b8421683978a1bad273e5633f533143889472f20a97a666dc2d0eef25e419a2b3ae679a02a3a2e9fa76d7))
(b 100
(b 96
(k 0x13354a7e0ee9568c1c68b84f3040c2cde438af230378af0f91a2e14f85c245d4844925636d7)
(k 0x235218dd94d13bcf910799a5ead9c28da4608397bbce185b1c0428d154c9449724095220a894d412f77bcf06709ae6894d3311b979f25ca0a88d042462387b6ce287))
(b 73
(k 0x1c436ce2529de609c2b70e2908be9711a2250723d233bcdb388ca70b1c46dc2aea6643d2f46ce132d0e919ce90882cbceb3858ec9)
(k 0x8d1e4c92a46090e3898e38487649ae2d8639b6713bd5212a65a1ce135d6e236d72545b4bce41372f42d05689de2d838bbc9b548cb3bca19de65962873856e18ce71969b36d2f27)))))
(b 130
(k 0x498ef0fe78a1a712257670a9448d5ec132420cfe399821fe7f57902719229b2e4a3)
(b 158
(k 0x48b040baaf4890e0feef49ce124cdb52aec36d769b324a3)
(b 165
(k 0x1628d304e70469465b98327588fe77992d724693a36236b1519ce649c66da6cc7)
(k 0x17a971fd0526cc136ce3324b928c15e1cd5249bbc9b2e57658827ce657bbce360946648578c643d6505324b91c69192270972c128cdf11)))))
(b 153
(b 117
(b 91
(k 0x282b345d3503aace37454b4db0b188878a5471315661e31b36d4e75cc44b5de236b38b81fd4eef36c9b2bcb1043ac49b2556657b8e7f1d)
(b 96
(k 0x9264a9c7319c2054e71a5c338794248968833a24791d5c645db6b31093149536d664254e509f27f)
(k 0x718eaccf928412eb38da4ec09f296a72d713f379424e53f1e50946d4e29c7524c950313892a498a662a1253cfd6687)))
(b 177
(k 0x1271399984ba9e372f2dcef0b73f9464d92e6896618eb709b9c96680a5c491e24d9aea3133849de7f53c4c5b96227eef4bc5f31d1f4cc2ce3a97c6d0153b24e3)
(k 0x1f4b128449dde1816da9626a72368896e599a26d828d369fa5c57626318fe51b44912dc4da268596e68a470925e4b8da2d9221d5469caba5bc6c26e82318fa639228ea16db539c717)))
(b 165
(b 187
(k 0x1371b23c1e2c18d9ccc7043a9d53518875b98307053a1c9b8db2c8e94e938fe29d1d3cd0e7383fa9d8f2308d539ced7)
(k 0x12384c9c146a7305ae3049b9198f0f039ac67a648b328d3660c6ce3051c2cc7304c94ee1e246a31f4c73043c8ce9b326366b851cb4c11668da720fea72cca3828b34b4b760a1cc7325def3))
(b 117
(b 195
(b 91
(k 0xe34cd3f3444abbd012aa9693d4fcf34ac6c4f94edb)
(b 76
(k 0x38ac48590b3e8a2a93444f4872088dcf50728a126d8db42c8d2548738acca1)
(k 0x799c8813fa6c9f2c4a12dce32cc598b6999c614eef42cfe58a1c64a7ea8a5a9ca6612f5149c6716c498d93d6d8c92c5c67d)))
(b 160
(k 0xe63e93f1110e4fb45094d52d3ac9aa5a4fc958eacc9a8ba8593f8ea12a7)
(k 0x4daa49325ca10ba84a9c1c5c66892e75972539424d8fe848928f27e87a370704d4e31387a3a938324e2a927c9b14d1329e36d7)))
(b 102
(b 187
(k 0x7f26c952444392228c4b294879f8fe8f1134fea604ac6547538d9ce8eb5c1b512509223f91b344a92448db24999fd2acb)
(k 0x2628113f8990eef35c31e6693850d56363fa1e6d86da0617170519924d8dbcc286722cca1254814c4d78da1643d2744d0942c2fa1693aa4c74cddf0d))
(k 0x71c44ef10eb30a977bacd10fe71962519ae64bcc0feeb528a63d8f2369024991a4f8ca44877c34894d4fa0e28925511127659f4d7588989de7d3aca3484d741d42b7)))))),
(b 126
(b 112
(k 0x27b3f05ce13334f495465aefd49c42503133e4f7143709e209988b84a1465ea7b9f2132e1284954654b4ce2b1f)
(k 0x17af947ca92125e952888bd7f9d27a84563ef70e13fbf4cf44c44daeff598af47d092a4b111f37a929e91667932232e747df2bd0cf385193487f9c46b4ca1254912b393a5cb5))
(b 121
(b 105
(k 0x236f90c97c946879232947ca71297f879cf5298aa3a87889bfd0547692790a347d5e50a2b092127b9fa7ca1e0b76bc9dfe142f93dcc95853d8aa64a9)
(b 99
(k 0x87bd50522a6293e4ca9251af5091293f4b2c24f745507708cf2663aa49a21924c946acc55f282abc47e2687a128a86b9c2f5455095383dc55f223f134c50f3f50712935d1f8abe5094cadca9)
(b 129
(k 0x1fd32a325c1ae97898a4bfe1e8fa0a83a9c8b12a21f0746cf33dcfd3e51f4cad43fd168fa1e28d0f46c8b5390f2de35bfd32af09d7c8fa5383ea74a725586b7)
(k 0x3a9f4b51137fa0e79883b0c79265151acf37c81497fcbe1294abc44d095b91b7fa0e68a6451a263f96e68a5696992919e2799f27ea3e83838a5c9d26612c370a9cbd))))
(b 146
(b 112
(b 99
(k 0x2967ac24f308329e66fd1f5053e52741c8c9e68394ea4a6292a0b1b0d23e829e67254c47d7e95a83a0a78c3c8ca3679a3ea193b8394b47df315)
(k 0xc323241946839f42367eccd86e13e4f323e799fa70a0e53854e330f455053fd2741cfa10f273ccfd7cac44c90e539067e84ca2b073f5f245899a871552cbead))
(b 115
(k 0x12e9f23cb321e7fa264c9127c9e6a3116688878d67d3e4cf4b88dbc48f51a847f9f24f8ff51ab423ef944d2e23ef15752d2b61eb1)
(b 119
(k 0x51b3e22af1192847d4b9c2489f241d0943d92b1344286669899e0957fa12899ce8fccc678fa899e24ac3cb14b8879fe552455748d1f3ccf541d467c84abfd231f4f939d1f0a392c3da2a7)
(k 0x7ca5c752647c99251a12b3084bcca325d92ad27c8f254a90974661e3a56f49ce74249755d230a13e96656a0f0f3cd92b133ca7))))
(b 156
(k 0xa72f42cd8a89a5e7e9fe11f153fd092ce4e9708ac1632449fa425526183998b195e9967f95ed10fa6195e56884a3d62c9)
(b 161
(b 99
(b 178
(k 0x2dc3990e9f844d63a6d953b8aa2211b8f9cd355253f4ecb744e0e0fea714e59936970b159a3e148a63e9cd9719)
(k 0x27f1347d2132d49475313f4c941447dee9fa267988fbdd074fcf33e56f1513339a0e93992a4c245e82c6caa0aa71f4fd2e1155eaa71f4fcf35185f23d9208c9d63e4f27c54e3e799f2589cd6f1b))
(b 129
(k 0x83adc91314b5088a3e3e5993e0faa323e0ebd)
(b 108
(k 0xc9084c663e6493f273e43cce141ede7ca4e9ba7a9892e0e6439c2b722a7ca6270a5c918fa9f1b0fa5ea0e619120fa971cd964893b0f)
(k 0x21c892d40eacb21ce18cacc813e40fb4d4c4245eae13e4c6c3032ce70f344c341e3270b14bd))))
(k 0x7bc64d2971cca934459952568446c725879252cda2709f2c5))))))⟩⟩⟩⟩

private theorem closed0 : ClosedState 279 (0x40006100008000000000000000000000000000, 0x80089ff8080000000000000000000000000000000) :=
(b 159
(b 112
worker2.2.1.2.2
worker3.1.1.1.2)
(b 171
worker3.1.2.1.2
(b 179
(b 161
worker1.1.2.1.1
(b 165
worker1.2.1.2.2
worker1.1.2.1.2))
(b 175
(b 165
worker2.2.2.2.1
worker0.1.1.2.2)
worker0.2.2.2.1))))

private theorem closed1 : ClosedState 279 (0x40006100000000000000000000000000000000, 0x89ff8080008000000000000000000000000000) :=
(b 159
(b 112
worker0.2.1.2.2
(b 117
worker3.1.2.2.1
worker1.1.1.2.2))
(b 155
(b 117
(b 95
worker0.2.2.1.1
worker3.1.1.2.2)
(b 152
worker3.2.2.2.2
worker1.1.1.2.1))
(b 163
(b 99
(b 152
worker3.2.1.2.2
worker0.1.1.2.1)
(b 95
worker2.2.1.1.2
worker3.1.1.2.1))
(b 119
(b 171
worker3.2.2.2.1
worker3.1.1.1.1)
(b 115
worker0.1.1.1.1
worker2.1.1.1.1)))))

private theorem closed2 : ClosedState 279 (0x42004100000000000000000000000000000000, 0x81ffa080000000000000000000000000000000) :=
(b 119
(b 146
(b 112
worker2.2.2.2.2.1
worker2.1.2.1.1)
(b 161
(b 167
worker1.2.2.1.1
worker2.1.2.2.2)
(b 126
worker1.2.1.2.1
(b 121
worker2.2.2.1.1
(b 116
(b 167
worker0.1.2.2.2
worker3.2.1.1.2)
worker0.2.1.1.1)))))
(b 115
(b 167
(b 116
worker1.2.1.1.1
(b 126
worker3.1.2.1.1
(b 146
worker1.2.2.2.2.1
worker2.1.1.2.2)))
(b 159
worker0.1.2.2.1
(b 183
worker1.1.1.1.2
(b 171
(b 95
worker0.2.2.2.2.2
worker0.1.1.1.2)
(b 147
worker3.2.2.1.2
worker0.1.2.1.2)))))
(b 147
(b 113
worker0.1.2.1.1
(b 125
worker2.2.2.1.2
(b 117
(b 161
worker1.2.2.1.2
worker1.1.1.1.1)
worker1.2.2.2.2.2)))
(b 107
(b 171
(b 121
worker3.2.2.1.1
worker1.1.2.2.1)
(b 159
worker2.1.1.2.1
(b 167
(b 121
worker0.2.1.1.2
worker1.2.1.1.2)
worker2.1.2.1.2)))
(b 103
(b 171
(b 117
worker1.1.2.2.2
worker2.2.1.1.1)
(b 167
(b 121
worker0.2.2.2.2.1
(b 117
worker2.1.1.1.2
worker2.2.2.2.2.2))
worker2.2.1.2.1))
(b 99
(b 167
(b 121
worker1.2.2.2.1
(b 113
worker0.2.2.1.2
worker2.1.2.2.1))
worker3.1.2.2.2)
(b 159
(b 91
worker3.2.1.1.1
worker3.2.1.2.1)
worker0.2.1.2.1)))))))

theorem result : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1.H1 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact close_prescribed hq (not_goal ha) closed0
  · exact close_prescribed hq (not_goal ha) closed1
  · exact close_prescribed hq (not_goal ha) closed2

end OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1.H1 :=
  OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1.result

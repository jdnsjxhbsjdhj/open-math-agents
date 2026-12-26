import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1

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

private def cellTable : Nat := 0x20f0681bfdfafb7d3e5f0f77abd1e6f278bc1deee76bb1d6ea74ba1cee672b91c6e270b81bede6eb71b6da6cb61aed66ab51a6d268b419ece66b3196ca64b218ec662b1186c260b017ebe5eaf176ba5cae16eb65aad166b258ac15eae56ab156a853a994aa451285409f4f275389b4d26530974a24d24914823d1889442190a833f1f4f87a3c1dcec753a1c8e270379b8d86a349a0ce6632990c66230980be5e2e970b65a2c960ae562a950a652289409e4e26930964a249208e46229108642209007e3e1e8f0763a1c8e06e361a8d06632188c05e2e168b0562a148a04e26128904622108803e1e0e870361a0c8602e160a84c1e0d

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
private theorem worker0 : ((((ClosedState 279 (0x20008300000000002000000000000000000000, 0x40000000000000000000000000800020c20c2000080082080000000000000000000000) ∧
ClosedState 279 (0x2000a300000040000000000000000000000000, 0x40000000000000000000000000000400400c0004080000000000000000000000000000)) ∧
(ClosedState 279 (0x2020008300000080000000000000000000000000, 0x40000000000000000000000000000000c20c2000080000000000000000000000000000) ∧
ClosedState 279 (0x420008300080000000000000000000000000000, 0x40000000000000000000000000100400400e0000000000000000000000000000000000))) ∧
((ClosedState 279 (0x20008300080000000000000000000000000000, 0x40000000000000000000000000004444440c4040000000000000000000000000000000) ∧
ClosedState 279 (0xa0008300000002000000000000000000000000, 0x40000000000000000000000000000000420c2000490080000000000000000000000000)) ∧
(ClosedState 279 (0x20008300000002000000000000000000000000, 0x40000000000000000000000000000024d20d2010080080000000000000000000000000) ∧
ClosedState 279 (0x440020008300080000000000000000000000000000, 0x40000000000000000000000000000000c00c0000000000000000000000000000000000)))) ∧
(((ClosedState 279 (0x20008300000000080000000000000000000000, 0x40000000000000000000000800800020c20c2000080082000000000000000000000000) ∧
ClosedState 279 (0x80000000030008300000002000000000000000000000000, 0x40000000000000000000000000000020c20c2000080080000000000000000000000000)) ∧
(ClosedState 279 (0x40030008300080000000000000000000000000000, 0x40000000000000000000000000004020c00c0000000000000000000000000000000000) ∧
ClosedState 279 (0x22008300010000000000000000000000000000, 0x40000000000000000000000000000000400c2000280002000000000000000000000000))) ∧
((ClosedState 279 (0x804002000a300000000000000000000000000000000, 0x40000000000000000000000808000000400c0000080000000000000000000000000000) ∧
ClosedState 279 (0x2000c300080000000000000000000000000000, 0x40000000000000000000000000004444440c0000000000000000000000000000000000)) ∧
(ClosedState 279 (0x80000000420008300000080000000000000000000000000, 0x40000000000000000000000000000020c20c2000080000000000000000000000000000) ∧
(ClosedState 279 (0x400020008300080400000000000000000000000000, 0x40000000000000000000000000000404400c0000000000000000000000000000000000) ∧
ClosedState 279 (0x8000022008300000002000000000000000000000000, 0x40000000000000000000000000000000400c2000080000000000000000000000000000)))))) :=
⟨⟨⟨⟨(b 187
(b 124
(b 101
(k 0xe7073a5a6e91beced0bd2a5f6c93cc1a592b48ba489d6398b25f9420675326c7b16c8fbac2fdf66897552ff08b5e8e659936ef03fd7ea11b4614587cc1c2ebb5529493a578175528b26c735e96705)
(k 0x50afc7f27463053318ea47a969984a9425306ce58f8239e677ac5013fc2f5f6bf1526193a588eb052182661abd2a42971b2fdf63a952164472a63eff3cc3a92f0568abc142a9829667793a3a9123f9a212134a0e6dac49d1fe4ea0a7797ecd5e95a3643fd624e97ae52547728485414435626892f3447f82aa5869b))
(b 118
(b 166
(b 105
(k 0x47bc4bf0d98c47d763d8b64b94d1b28c4a47b54a922a4a68d9b2432f533314dd)
(k 0x25280aa59e1cca52a47f42843294635c83f8c6a92daeca109e9e6a14090a2d8ee1dae7215214ccbd2c49d1fc428aa0aa1b7387b2ea22a1038894bf7394a4293a12980b9d25444712ab3d529b1423b8252e73bcbca10a14ed2973a02cf1fd52648bf076e0c415f9e4a11fd175ca8c3ccf95890a8b8f25f8ee5297a1fe5192e790febd45d72c5))
(b 160
(b 131
(k 0x254aaad2940b1869e5ca4b8fe528445caad4aa6c77324b91922367940c8d08e3c9fd7294846e22ad1650d4b5caa3)
(b 81
(k 0x730a532902218b62b495294e6bb0a633d02779b2328b172a6c08ead1e5ca1e5725490aa31294a95a518e625253205f2162815e972c5)
(k 0x8dbfdca4bac4b92a4f92f4af0a3479ca40a6e6c8812a53639851b944daa4bd2e636cf0c60f6b106c9b28cbf32897314395620da6ca340c7c15eada3d9e3992a449e6408e50889a59e718ba5e9caa93cc892553610aa92c4bf5190c12972ac4852a4bf11154b3cb93cd7612ab1628bf2a5293142fceecd0869c51b58b954657)))
(b 154
(k 0x5c995033cc7315ce318a0733fb14974a95e4d91e729b2254e53cca30c54a9cc432bc8f86ac426db206362a54c92be0e728394b2bb2544a56264a3e729bac523c77869469d17a88a06479425c94a4850d3fd464ba02d1)
(k 0x13af12e4ed04db3d520f126d9e57aa62262862c44f34a61af904daa4b9889e7030c5689b294833ce3112742048668a92998c24e8fe2bca5525ec042c50228d8346cae1838da04bd3e4fe0a967972bb0cf8b972a3284af3168e2a473484a11dc2059e50a8c39b14b99986328ca125c3cd029b102c52be3e46c9b4a4b1284c5435a2ff))))
(b 148
(b 112
(b 131
(k 0x1b25496c5503eaa4a176a2c3c4f2c5244038d0552ed8290d33c613bc992a4a103bf06ed829e6224890d12c91284ad3ed237fa8c445f67fa368e9e656a1a77a0aaf)
(b 101
(k 0x4443b4760d2ed285165490cad2f4c52027d916408ff2f4791eca13bdda530b27f9523ca0a779425687d1e4ef20499285daa3)
(k 0x2bca923e5d9aa5292e4c8863095e40942669e6bf244bd065518f6298c6578768ec81474bd2a4cd2bc866286298c8b10d56a8cae086bb314222a95d98a5e95e7c98c829fe21a3aa38fac418c8b10d524b94a0e24b2455e8183e8371115c9151b3c2c4415528b3bd760711dc14652b4a1205462d8c65e841546a1079829f28e9e645ac456af58a7f)))
(b 106
(b 162
(k 0x13639be4c70e65ea3e44a2263bbca31125e94e66845c8459254a918d76db2fc445166692aa11da5399a5e822ca6bb0fc8e12abb39845c7d4d45cbd88b3c34516af0319fe221c70341428e331f409a24349b88e3fc0cd102caeca66895b1f1bd16c5)
(k 0x7dc45033bc90a061e49d2fcaf8297ad90bb33e0690a2a5791115c8f2f4817d83d91671aecc72f4ed82aa4c513982a42152e36d81cc9d45a22bb31dde5184797a68c455e6682cc442f5c60aef91ce221e6638f9a28b3358b0d))
(k 0x275de255c610a31b8d5257aec38dfec5344cf0eb8293a489aa15d52444111199cd4e8fa84892bca97f8fe689293e5033ed0520415cf24a902318a33f8e62548122d4e445018fbfd9ebf)))
(b 154
(b 112
(b 131
(k 0x79534bd88c0cff4351f3cc0f3031b2bd2d9ba9ba7645853622d940cbd22c8d76a9c81915435da67a3e91a76055a69f4cf244a102981a1a8f876bed0348d2d6c9e53b88a8c1f688c349133cff919baaf)
(k 0x7f9fc8147cbd2452d2cc59a228aa670d40c5195e59821cb50d88a6a18aa325d035c5354ecfe5ec1408150ac5465d95ef320a579f66ca028190141503204a59dc6515d46cf029c1e6e7d9da20b113ccbd86876a8c533ccbd6c89bcce06a7))
(b 172
(k 0x102fb3fc8b41d11334b30999f5462755e7992e3f8d247b24952461c6692a29fbb52d1dacd4da96538e6bd0555e9161ca9b18cf23f81fa2ce53b53a4896609d34964d53349523ce6bb2a22ca7e918a8a465588a2e48d4b205418388b504ff9685545cff669ba2a240a8a6e93a68dfc6e93a519a35b4163ec5)
(b 167
(k 0x811057fa8218abb7995f454bced444629929d93a1fe79c151648d4d3cd033729a71a7a496665ec0c2ede65997ad90e6639b63fa7a6c97a3299a0c639b14af4a9211ccbd224b30a19eaaa7da4ac53cd0329)
(k 0x33d76594849547cd9062a56524d8da648a32edb245c44811294a9924d9b317096b25da78a2f050485da9b6c98a3cc3cd3a8b8f2e33ec51bb422d4d998ff1164c0c28a558a9113ec4a98f155291945d054551f6d872c55195153740c1962ec53269a45503444c7315e61e48b255170e6c5344cd26c7f2bcbd47e5aff))))
(b 131
(k 0x48ab49909091d1156932bd414a502ab25163c94a1c90221a3f96d7a6ca9c0553e97e7f9e51d4153b2456222279264594c5054746d2459217f1946d3740d2367a8c33d4b8e90d0b68d97f4b889ba21a5b47cbf3744b7f8710bd889ff0d29646af)
(b 101
(k 0x3563f190158f94a2598a44bfc3ae3e828b23cb24414f64588dc44790561aa1866988653147208b299ec6d1947f25ac42a636bd12367a0a798ff33ca94598a5997a81)
(k 0x1055d946b1063379028db3c67a0a589f24a95a7990204779a05464490cc50a9829e61e4c520497102a35885fa94972ed9e5e95c7c8793e4f320562648b12a60a12ca522c816797a7f0ff318b12a41c552489926a99e533642c69a449162da2e3f98d76728cf0ed0710c89254e546d4b5797a031a2e1a5f96648ac50562867994c9394ad1f4c517e82a324c98a408cf1e4f3649fd471f)))))))
(b 124
(b 147
(k 0xff3bc08ed17d9de1ff2346c5e9870d37ca935850ddebd30ca9274c941abc4481baa958becf33bd861f6d7246b12757a9b)
(b 131
(k 0x909870d3acd9090abe126f9d680b246ca6a7ea52459f64d81654ed926cb130cb984bbc59e525ca3a6fa122f4b92a51615f336cc141534b07d162d9d614ebd2c5362397e29c9b2a5293bd095b92e03b86ab6258d73f46c21b3fb9a968b0adbbe46a5b64152339191637ae6298548cd4341d4d5eff)
(b 83
(k 0x2a57a9b2e4246ef5989b45c4f06d0a8d2a90278575b4edde73a0ad95ea9c0cdbbdb2a75e942618509d68da9c471c49d37d924a8c34149d29cff32464a0aeb54abc4092a15eeb2e47f9f69da971720275867074157a12a9b618122ff1e682909870d41592485070eb57a42fb36cfd15b83a768bc141849e1d8be50d1b41d213f48e172fb75bfd52b7)
(k 0xfb324425b24dbbcc30af5497305060d36a5c1ced63eb645a86578966c8a64b87f9d6829526c9ac15f537fa4259a0aa733437495619665ea6c671b))))
(b 136
(b 147
(k 0x94bcc9b40a12c329caf2cc8c868a0c8914ca77d8ca769de83a124083ae1aada5afb425364eaf40b19bcfd2d3cd39778b120488a5286b44cf7d846b44e37e8539fabd41dd6c5)
(b 152
(k 0x12905cc46769a8af94942a93cc253013f4f941506117052e4b71293f5765b9f66345e761f6a93f47dc15460615dc4636cf2225b97259a0e5d89198a632ecb394bbc40576629f68ca464d84b8da865ba7eada0e56c3ec8d579364f3e5434142bd525c98a53c5cadc1d0608b3ecf31146505688cf274a946cb920a809a28d8a92351b41abcc6bd)
(b 167
(k 0x30cfd3bd05285025c91d4153548d293e552831296197a84c6c1df29464e34084a5535b82a12a3)
(k 0x630c3689f228cc538d05062ab4a768af4bb45c3433d213f5024e9a21464ec5d534351d346028881072957c35f20bba9a0c5ea528dc84a3115405765b94605ebeeaa8ca0d631aeb673c5e0aa90cf80a3a88a121fb1168886a0cb146ccf7c9de28b3b4850d46c28e1aad8c68dd9c1068128ca1548835ea3677d4c2a67651c5e0ab9))))
(b 118
(b 166
(k 0x1533b3e4ff15f1b0a94d8a62433b518a962d1b4356b344760ffa3a5254a231b4d50d315730c9a499a5fa373b31d9c2856215f5b5152f1ec852855213af32bcfb6482bd1a6328cf30f39d9ec4b5fefb5cd4c15b8cccd065889bc64dd2e463519f7172b68c97a7d87d95eff15ef331c9d37cbd14257ca52f8d8f62bc050cc7b1734de2e4e95e206535b51c1c11131aee3676ad6b98f6d9)
(b 160
(k 0x9b20cb745d3b023d6d62e552c2c5ca449e65ca8ca68ff0554d92ae558972429525fce509107ad8c60c6b12a4af2e63662be44fe1217a7fb14854a9224c92e5294628d922a6a32dd726c83cc349531417a3cc34954dab49924485294b912d1e61a469368da8dcad1)
(k 0x10d365293cc344b954a363461af945c58906a59460f6b728cb13651b68bfc3f92a6c86cced07318b14e5ca0b27f97309234fd324246b162936518b1729095cc3501365a2ef)))
(b 148
(b 112
(b 131
(k 0x236679f28c94286a03110a188a3a22caf3e553053bca59f2296af28d7ea191a52d3350e1a222b18d87b50c6718cf90b131ae641abea6ff)
(k 0x5f9523f9628b854c04b1454d53bc2ed5e4ba4262c14c66c8873b22e8094b2a5fe7c9e66c8a92dca7364a182a0c0cf4098c4b7fa2a869e658867a2c637c858a2d5306d430af5d9165e98ca182c6c3adf619eeb284bf46dfe02c4f311999e67f95e45a3b8b03ba79f68c94258cee0aa3))
(k 0x18cf93ec953650d041c64bf549028d9766c98f053142a5195b9765397e1f6bf2dd198d8f6ff082a427ccecd15484a57651c15b2a598a1118dc143160ad152e1a0c545c154b1025099e8895e12c637ca971b07952cb75795367a42b3912349de12b4b62b45feb1))
(b 112
(b 154
(k 0xd9419cb5b18cb150d3b0a32396644a328ba0267ce5090ff46888a130d5b9ca08384b647f2354e146d93f48d45cff4042974d88a5a80bed9eeb0d92356bb08ed12d535ac37562a7d6c7b5183cea68d9dc14162a38496e829153fd054694e2f5112bc4654657c2485245056c812d62a304cd4711589e4b7234950fa4a96246932bd2961ad1)
(b 131
(k 0x10d184632dc910a786a365f9e490851c6d4b4349588a468eb24854142469a3c9468ea125048d07957afc2dddb1b58bfc90a7e8e9fe4586cdcd4b48d5e7293b474bf3fd0948d1b51b3c4861a389222427fa1aad5b84852b0d50d1b52d5e4c94ebd)
(k 0x21a67a0d1b394a30a3ad9caa5bfc3cd922c51b3ccbf7fa773942418daa6497a27e2bb24ff2a4cf2f54320696445194e6761fe8891676ac445b3dcb1d2222968dc459272852e1ab746ce55e97e40440676ad9ca8d97b11678a9d2ce528e9697a50e9b1b7fbac2f50631ad608b2992c638dbe45fa8620e8baa4a3ad879b2517474bd406766c90750c8b12e4595e6354ca33763705)))
(k 0x4358e3c99e599e6a314e4da9613763c1d293fe72e54ed091ca1473748d2d4a5635054b839fa84a769d15345a0e94a128b9b2769459da870509b4440599b9c58b09234c97284aa5a9b7f9fa82857becbd6c852d33888d24eb2408ee54db1c1f96e5794ebd28288a1227e6391b161ad1))))))),
(b 166
(b 155
(b 172
(k 0x12d51d4f30ca0be50722c27e3615f5fcacbd46dc683c7428ee317e56a7b2e8d98f110774989b22cbd959f283bb427e5a889da5fa0f29)
(k 0x13f0b09f99a8e1ae9f85a1e88bd4f94a4e33b4c307d2fd334d52d4a4de85a6e9884ee3ae3408fb619291ec7d284bf22c5d97e949869b25daf07045ac4934f849afcbd081738b7a4d476285d5025d35d7e5ea2dc67c82fc5d71a2ca127c73cc4195169331e22618d74449f30e521742f53ed74c4810bc5717a9330ddb2b))
(b 99
(b 177
(k 0x509c6850b7209663e96a61b3d0d31c1728b20a1a598fa638abc55698ec7cdb11b7da1a9a9be21d6650a52638c73edb620cb74c49f3ecc78ea041271d62966589c66796a10d889251d44c3ba84ad9b7295b90d618db639543e87120d6916441a857294867a7c8329c892858e499c607711d0e2baaa49055b0ca53b44c49a856ee7)
(k 0x89a364fa571d31c869be0b789c34a1889e438e2675a6a4f9269091163889c75355c9761c6889bf1f2ec2c53ec72e43f94eed95a2c508b73b4554b440ac22e962509c71d36e42888b7284c73b42dd42e77593108b62ac71f24c8135cc3050b5d72ed95cec176d29688dbecdbad82a98e5d738444aa63b9cc510e63932b32d5d618f2d3b51f86875b1cc52cced9598729))
(b 91
(b 148
(k 0x111719426fcad0b4ed293acfb2bc4f942ada76b1a5a3b97e6e823dda3d1c47728656bd129b3af62525d15642445d603345a9238c7ca10bf85942e34a427a7e56c509f85a663b8bf554dd10f2f89ea12162eb7)
(k 0x61b7d1119695a1b293b4a11175fa5276a5e61a56870a18e8155433b33cf98b9da869ea564bf32c50b0cc595c544563a6ea5a23d33374f98688f7a97e22cbf4a62e0bf2fb7d1d4b4db0b28b17aed4a656b1))
(b 83
(b 148
(k 0x12112d86ab694c7d113b52f49ceb62c47df275ced7b3a42f68a17b274cd2f44529031d9d7a94cb61a0c6611dcdf32e430b1295b819aecb72797a4751138c54e3b213ac5ba426397b293184ec353f1b040943555c97a5d9560e35531c5c96e55a86b618e5395e5bd1d532aa508e90cca715e92718a4aed452de536728a7da82524b72ae6270d6e3717)
(k 0xb92525eb2c9720418c81b5c349490d4751733d352056e509214b50d5ea1c566666fa22215975562e76857af4b529cc52dc2f63a871e676868b94451d142d0ac27c99f178dc548ba5a6d9695447d23d2d4a4db9da1a4850d4a50745e1675831a2f5321b11224eb1b7298daec45c816d9f66197a9aa0e9688dce4bd2061a509d6c7))
(b 171
(k 0xb76dca497284bd37c810ab3e96e6294e4bac41fd8a13a44c7c812ad2923cc6277214a43ca53073e4f6bb086ac4a14a4bd2cd2d4f95661b1c25e56558c63d862a74bd2adc657a2e26a890a18ba528d2149d5b894d6c3310cab0dd909ec3e98e4b48f5e98d3ee7)
(b 179
(b 67
(k 0x63bac4355ec7a56a398e4b677110819097a71863a7e56263672ee0f1d136f915b1256e5784090eb731d362dc7d4f95717040a1e62ad9863896a589253ecdb4b51d5d91747c9f10e40addcf29)
(k 0x56e628729cbb39c10f1774845c7e889f3072be8ba7c27ad827e535b30ce395a6d130b3add5b43a5618e7d16c7f26c8f4f976ab1c64f8872046f1fcb125683a2ec31293f99e5396a9f38d363312b6190e7d9c65596e10eab8b89e53))
(b 187
(b 67
(k 0x8bc7d1131c9f4b4c34a4ed0bf2ed1321dc661a528389f639db691298fa6a6fa3a969d2a39db311112c93e5eabe9a98e7ca2e74a8e61a2676c541628b8f9564792e438bac7d17719d20fab110ce91fd294f9dae70b12fa2644ce788a2e5d873a7c9b204c36391f27ccb444c3949db5b)
(k 0xbf2bc4c8d23791a43a0e98aecb9204539423e98e47a7c3fa3e71942478a11f48f4f9baab30c263071ea3e639022d53e0811997d869b01631f2ca2cc35d84d91ae32ac810bd0721cc331ed21648d21c6f4346398ac38a9da05da2e3e5930c813b66205dc7d628b2e487172ed35c6f2049b0b18fa2e438aec457a76b8dce53))
(b 67
(k 0x7f2c44f204e3162479ceaf1dc8725c043c1ece4347c7a22ebf454c7619da9b1292f4cf35cb11feb61cf177486ec5ceb8f91e9f20e94a3a8791d58a3e898c345d138a8aac5ceb47dceb70fd47e528e8812bc2dd7e73886870e37e9d28b8b84387c2f1fc2fd0275a5ab71678ea5296bf60ebb)
(k 0x25c4b4bf2e91a176e34098e65972176d73a48143a2c6f30c2047f6860e8b9d27a83e4fe333a5869b040c1c6622731204ee5dadc8a86298e5dbece330cb7909312ed6731dd6262c3262a759cfd2dc81839ea7b)))))))))
(b 158
(b 172
(b 171
(k 0xbb0815d9ce5893e9382fed281244cb46702b731c89ab29aa2a63b0c2de3a40a2611ebd2ec812fcc57394d2ecbd49c5d55b8c38a72658e305a902b79fb5c5729c933f423d766398a7c996b118640afe9b4908f46962498b144d3f7c858adc8f11abb5596b11)
(b 179
(k 0x29ae930d333f4d7455414d45f8a3a2b4d13ec78b8619fcb17cd245b88d0469a5ce5894628d02b72fe3a72986e3113a0ab29aa3a18d7a7cbb45897e5b93e6191a2de261af3f51cfd1847f38d5711)
(k 0x3f45667e75a66b5a4e7e8c37ca4ced4455344c6302de7f3331cc32c62e93a1e979dab585bccce33f4812d4c331626a3021e2eb79fa62739d205f1de2ebf3e48f3b4eb3f48e97a4797e3bcfd314998e103172ac7b30c932c4c531d474b0e38ba263f94e1028b18c7b5f92675b9423b2771a229f93a7ca6e8a9ae47511999d2f1)))
(b 177
(b 148
(k 0x29cb104ea7e16719d253af47d3ac67a768d93a539626b9c685874bac574c53f35d06bb21675a860b6ca5f71b28c9f252eb4083bc2c894452689adc2dd0e379165794e858a5bec9b4ec1a8a688adc3b9024ca4526bf)
(b 124
(k 0x24d4efb22a9f2c4ad0938a962c304a50687255ae61962252fb2b54b46526044cfd0efb2c502b7)
(k 0x31d552051914658926c30e3929ae8a9157d86bcd6628988121ca34c4d70c35ec56da4c4fb495190fd8ca04b510e8a92651b0e9a8516e9891a56932718a5976ab6b9d617a94954eb7d827536bb24cc528d86951692de4a408812dc9f2c662204fd42e320e340aecbd52cc517651a62b716e937dc741871b3ed365b91618ca71dd0216e4098c9b384a752d0e12325525195b461cc5151312abed26bf)))
(b 157
(k 0x4ee3b33394cf44c49a3b153a4d73f424d7e589ae89a2a7ec442fd86589aea285953f15658a4c55312fc81464c54469a0aa955314faf4bf0535f906238fab7738b113f88c64cb2045e96e40cee3b0b)
(k 0x24b3b47c548116e58a4a29b134958698932953ec10b4fc4d315893f4c4817dc748ea165888597a8e954c325cad3e62acb1115884fed30b43ca321688c6d7607d85a04934456e6598ae70e794932659fa7d84650ebf048a4d7e63b9cb788bac2fd5529cc74c49387a2a658589870f456324089346d117d8ab11d5897e65a33550cf5d97e6f1973111d5da0451b0e26e5))))
(b 146
(b 160
(b 177
(k 0x17f192dc2de36518c7290bb45a370f16e439463954b5d96649aac4d9465e92a7392628d8a24d7e59b84287298d976729665ea764998a5f8b728c7720cbd17e933167f1d)
(k 0x252b74e53b4550f11e9fa2a49a5a8dc8d1f3f52f051d367e48ca30bd8d98a5d8a6add4678cfe3a296ab44c8f3f4f194c3418c818da1e7889198c832ec5fbc51547d138ec1c21e2a55852aac634352f23b135d9028f98683889a04f15f966e5))
(b 161
(k 0x10b62e8e49a231741d131499faaa74a3e28d072973f48e325353b14b5d98b174d53f92c7494831a363aa390e8d926106bb60d1b55810f3f8ea0499a26928c6bb2c4c530d470d)
(k 0x11d12d31a360c6bd5349d4d52913f94a068e0635d927294d4bd878a6a7ea3adf23093a690e5ec44529869f9665e98a488a594d7f29959514fd371f44a49d9f9165d89f24d455c47720d7ae746d2521c29a9b4092e49a4abf8ec34292f18ea6e17f1d35ca54dcc38c8256bf3293a6bbc44ade2c32de4a4e42067e8da271d0874d8c72b43e1a8f9c307)))
(b 174
(b 160
(k 0x10d1299fa2a8791ebf3f4908ca23e8da9a29926e7758759948f1765fbe4e122e5f9ea6b89fabe3a729c4b3ac88db854d294b323cbfa494b4fcf156ce546e322974d3e4a523cbf484e538652cf0ab7e9ce44873a3cab4751b8a855d2d1d46c7c956db455ae126f923d39474b73957ebd)
(b 148
(k 0xa3ca4bf42c224b12dd5675a7678a5627eab52d2b3c4c51983badd2b52cc52fcf187936f5384ed048a4d4e528f65c9066389dc7d2b5da3a106a726438912ab2348585fd66569b9ea9aa76256338ea4d7a2569b0ab3f8fa2ba5a368de2fcc649a4414cfe788663790e4b94e3192b0a5476962ab148f4996562f9)
(k 0x2769b61a3c653151d2acb52dc5a9568ebf47c855c34bd21c99294a37e8bb3e5ae49b6c3f61a4696e2dd4a599ea5f86bbd5252852967bacf1)))
(b 178
(b 160
(k 0x74a2a8543415b8b91dae74d34fd08765a2e2ca1aa89cb291179697e2c88126c8f2bd1b2fcb723a4223abb2dcf5395212e820a8c9b484f91ec499648f5993e2e4bf534bb2b52939512cf1212e8969fa8746c8f6b9e2055969c65273855a14933e50d4a4e74862a0c68724c814e57e08b2d2fc5b841b5cfd4550e78b2c3a5298bb9d12bd)
(k 0x24c8f1fcb721c9d3a49f8b74345599e5f98b0b2c5ea90a560895fa56910ad5398aaba769690e578aa44935454473148941af5f2e72d4fd0bb7e8505965d494b9839eaeb))
(b 126
(k 0x3bc2e42b7042d22bb2c4c790a3af93c42532598929494593d4b7879ae9c847cd74c972bb040c75765f92b3131e0eeb20e08575c5d1d11d8395d4b51d46e2ea69c43694a3282dd6673c5cf940a2b21ac8a34c4c721ebb454b72fc8f2ce924751546ceb1ce3b82eb9dd659a3a24c9930cca28cb727c9330ce22cd6d46ce71cf1d055c08e2a8d35031723a639f27588da04653e57678c1e52fb)
(k 0x27e161029d2c5f28d88aa4dbe749fb211d25b9262cacb2051208965c8cbb0b7659269531d1d9483bb2d1d22e91a3a89a0e8da1cbb6b8175973b23a65a4e2a0b765af46124cc7027e371765831c5d7e749f2478fe7e810f1b20d6ecb3e426e468a92a7897662afe0e4985bb2c8f2fcf924e1b2961becb539ceb)))))))⟩,
⟨(b 131
(b 162
(b 114
(k 0x11f65aa45d22432e42f744509404fb4b41231996a2a87a128eb6447dca7e9de8b92b284fd8a9f68e841a1c5f12d47cae8e87d2f8a6414ce8d5cd4c7ea5a9f8458fab91fc9b21c934fe8625b1f1f517a591e4c6670d)
(b 177
(k 0x2c6125c9427ed0c20d524691e4fd2c486865ca8eb1a8a5147d286679308d244ce549264f90a508a152c5f3f6a633)
(b 168
(k 0x43452e1aaba7e989970b585192e4282b130e86b0c7cd91967b9625ca1a27d19a294333)
(k 0x14542b0ca1324b10835c890c558646a1a58aa4a89627794265a427b9124cd0b10fa2cad0d61896d0c25b0f485193bf273331cfd4fc26c2f2baf95450c8e50886d2c9b8f9ee9f87b90ac32e45ca9b0d2861624277b0cc92d4a11df53434238fe86ae666670fd8f922509ee54996284b51a511244891fc4fa5a41a1a88aa5728b))))
(b 120
(k 0x9b79a04b1284c9226739431114305404bd3ac4c5222121c92f86a4237a7c913f42d61b115897a17b0b4244a93e42c5c4391e4a93f2f61bdc859094bd0d09d7bc2d3e44d0b4252b10d3e9424d91e33a7d86514e521a4d9d6508bf092363e1b5534dcbd19c2f54b54d2f86c4c7f26c4dcae22ef)
(b 106
(k 0xc3089a7ce5505eea91b491454fb115504913edeeb34143de168a8f77da5a82af40de9f2a49d19dee5e95a6b9cf1d16606d61bdcb92a43ed865c848b0dde869569a1ee54b0cb32dd638b854c35163dd0d364a92e50535c0fb2d6ca1aef5ec4423cca4d97a2ee6135cb52a2aca8a5aa5a88bbd314161a0c46493eb3505112d48b274478ceb08952248f444aab72f5ef09)
(b 148
(k 0x1112e535274f3284cb14d7993a979528b9421392a9434d45ca988b0d1d)
(k 0x22284ad4a107f2161254b0c244b526dde7d942bd0b7509ee3cd214c4f764932548f74444bdee4ec25174c4fb02ac35de48a62f32a58695088a84b727509779ee0b95b9234d19d312759254813b0d99a5689bcc9125648942218cf11232a6a26bb9f68fa2a9894b44e224dd0d4653147d134fc24a96190d3dc8cc74eb4143663e8ca2a989f67bc242b31fa59f62a4d989a2a1836cbbcfb95c457a87)))))
(b 171
(b 158
(b 106
(b 197
(k 0x1d9fcaf3342f4c68f0631d9ca3f4e5b1a66471022c99aa58ea4897c29a84d254fb184f6c7234367298a6632d3d59d4352ca6a7b194cee20bd49ab50d2063a67)
(k 0x16352ccd26c638be4d9ce89a6614c5f1fe961714da3a429ca26aba861865b95e530ec9f26c2197e5f772429787615e9f335369892e5682fc8531a5825c8e3fbf47d3549b998cc18d2e3f8a7a427d58cce3553649852e226715c932049731ca60ff471cb6319d4344c8e2b4be293092456b24caf17c84b1d13478a599c8f24d9b23))
(b 120
(k 0x750efaaae63d91aa7a629d52505)
(k 0x152cb30cbd2b4535ae61830d248132612187154f57b234743f866329268684d55ea6c64ea16aad65bfc1fad724d82122ef434cb5b84fe126d2a49122a77a748f61a544882046293224955cc7527440a1b196191a9eb54106af274955b8e2409aa449325699653d3544489a5e4e9de9f32d8609f41a748f2329895e8ea26890244db3f9e8998cc889073f52d318ca4d7ae7)))
(b 144
(k 0x3256e739524498eff098a2592249960a5a7c9165a62ff5a98e4c95214247ade0a4b46752d3f284c788ac4d52321d49328489057cfd127e96e508ea5d1265091941a964d93e337f93a3fca12a48109d9f89d1fd42a891e30c85ce58c9d20c3ccd28c9124ea04af6a89126c892bca124c8f0a1409125691e738c450a123ea96499fa479fca5a121f48f579ca49a270d5898ec3)
(b 172
(b 197
(k 0x11ccd90a625b9fe2358553d5548c934f6237b0d2e0d6f339833f8e62338b5fc9f23893354b147acf330e633879c84d54c511b792d47d1123cff4b16265888a4d2d204ad27d7a549aa668849a4ef24caf61a6c111a8a4c5d35d7a4a9866491129aaa96b191147b2349f32dfe16d5ea4daa83)
(b 203
(k 0x4e963ab0ffa7a8e7e9928b9aa330b188b0a529922228d2c65a4fddc8f1de9198e989aa4984fc8471334731bc0cf113ea5a530917797d312228f58dbc38877a7d112f4fa759aa56898bf49117a64cb4eb2f873af4b530c51d82d532cc94191e7f)
(b 191
(k 0x26c83a2d9c41a334f16f7797a589fe6a98eb5c8c7e96eb3ad6a3ade2cf175fd4f0fd7f92a73adcc95be920ceb13fcd551cc72a49f66898dbd7f3fd6796811d626a9ce7f99c9f26c3fce75ba0c27cfabf9fa5c9fee633)
(b 183
(k 0x14f5ec3b28e1dac4d71fc932741d5866393a5ea6c13b4577a6288aa28c9fe6a8eb355514569e83)
(k 0x1773556726d2d12d3ad366ab524789d419fabddcc5262a2aaff4c4d531e5a9cad62ef215447398f2d3f4d54e6e6bdd1c61d392c4d51df150c7619aa5ec846a9ff2d4d92139d1525aa2a72a8a3eff4c4d54f507431068c9aa4d98e424cd0675ba226a99a5a94d1506761a6c3252a8a9aa83bb8578f61fab724c913399a530fe9b27c186fd7fa2a0eac36aa0c674f)))))
(b 200
(b 95
(k 0x212c7354e518e4e9626696aef16caf24c1634d79a0a27e93224757f93a638632bc9d30495778754648932c58a7e12c3)
(k 0x16ef34142d5e65898eef3242dd62648ef239aa15eef4191e63bfc9d109a7879b0d119f8b10c35898e6ad3464a74b90c37f861b95626a8be1623b8fc2493b19053fcc92b4893547323c93998619f4b53fcd5225110c9589ce6397ccba3e9627eef39c27ec3a696a7cbfc9d109a79729e91a5ab55067f1693adaa88a0a1f2b930cb705f44962af27d177f93aa9))
(k 0x11129a2e93e6a85ccfcb731ca113f418be47936bd88b9d39324db18f05)))))
(b 187
(b 166
(b 85
(k 0x4cc6c9be5493a98857a24bd2763e6394c9b1fc5057b4bd5729a6e31f6f47d2fb18acbe496bfcf34c51d99861be4bd4bd364305f54a6e6c8a9324bd2993693)
(k 0x31d371f0be3791e1ff5f3e4fe430bd2e8af9361197c8b58a4c4597a284b188a8297a6a4293a6f9e647cc33bd8e222bd274f331daa3064326cbd3e4a9c7d470afccc867ca3e319fcaf0a95c9865ea4dfe17097588a149896bfcc3454d533666638760af3a93eb124c7f9fd3633))
(b 156
(k 0x22aef465133ec232dfa698e8aa627d9f277a26c32d426d82d5050b0cfe21e50b0d152e477a1e8ca427da628e9275f2a83fb1cb924d1f4582848f61b7d5eff1b24b4c7136c3324aa2e516b785330cd531cb5325f26f844b0c27e5953d3158d62d92d46326d5f11)
(b 136
(k 0x2f4ef01fd3e9b4dd7a4a96a6197221ee74049554c4545)
(k 0x6192698a4a12698cb4db37e3290a3aff1357798e8788ca1efb12d8caa673a627dac28ebfd213bcb18912f46331dce988d95f55d4f54d54df67fa3a4fdbf1158c7c2f5ce6f82c6e78fc4513395314849d2cd1d31cdb37c586866195e7286f88d213963eff12d9b8aca6d3731e2298a26a2bbd62066bfd52b908954854b9d36bd364b337c514df7fa02739de3641435973aa4df88b0d2715))))
(b 147
(b 161
(k 0x22af722aa09ab1f4b4163177ba3e84a5a0768abdd09bd82f61b1f3dd07434642f5197d95a619be18658bdd118b9ff630fb58a2229af78ba0284a5a7fa7e2a509434df2c286aa6ff8fd2c58e328885ebfcb1524d55151a1af113fcc352c809f68354884b0d116f85ea126395ab1524516128ca6ac3445ef23)
(b 181
(k 0x779fe6a9234fd5358831ddf4354d113fc2333f589aadf1de4c77a22799fe1627d6f858c248b324c7274fe2470d31cff4fcbf4b1de6193a7992a5496a6483fd2c937f9092f49d6aa0c3fe8e1fe88ac67e969aa1df4d2bc9d2f6a69b)
(k 0x12d111524ae7d90da392e56886c8cfeb120c172ef41886c8c9b5ea26930bd80a2a849377792a27ebd2d4a909b4357a77952872545ea1ab188b5ca3888ae4c3484c73561e86a8624e26f3)))
(b 203
(b 91
(k 0x27aef88952988fe46a123dd094450d6a87f4348d444ef47dfe6fbf4e707bc8e9e739de3f85492ac37da7a46b5c1fd0d254ff5c982739aa1230d3fc479fc9561bcc0a66d88a127f9126a96654817d5e3f964ad37c9d0f347cbe672a5921161ff1f2f8cf0d23ca95e83fa3cd905f36a24952a41b50d2f9b25492b111cd86222a9234f7274f34259ab1)
(k 0x77c34f737c2c632908b13361a89bcc23622445177bb5c0c958c451a6a9fe8c913464fb424cd7b851e5e66ac49535c9d86bf4d91fc779866a830e670d25f112d4ff15e618fe6a96a46c7de621ac32f4ef0b93096a7791a3fc45ae1df174c4f337d0905ea3622254813bcbd4647f7b9bf231097b9e68891a549bed510d3690a39916608a2ae5120cd234248b305113fbfdfa83))
(b 91
(b 227
(b 183
(k 0x3bc5735cfd26e349fb11354b31115e87fa22ef5b99266a344357a409424a99a5c9926acf4889aa5c96625e5d354f74f4b73f57a649fefb07f218ae31913298230bc67334beb1)
(k 0x1153ccd522aff12184a7e424fb2f62b2f3f4143153f6c2669ce1660321df69ec5c9e92a799de3dd1145d094bcf3589aa4251d8ac4c5b9861df4d3fd3d354ae1ceb74691358823dff1547513163099f8594ae83524cd30c2cd1eb114d0f33))
(b 191
(k 0xc33bcff11e6ac54cd41422d125e8e675966570bd77a0a6a9826491e66a34649aa5ea1a82cf43fe8a6f9aa7b88ebdc834fc1ba3cdf3343561a7b9be2fc5854972e730cfe1fe83414eb45461b548f9bc642445e118666686e33854466b721c9d2a49722c91298e6b1)
(k 0x8d1f16e1f70d4263e8ea9e9ea0c90b2641a7e8a8a964c1fd729ba0e3ef908a94f5279a3f1310d4187ba0daeb199a4fd634dd413be3e3dd93284b70bcd533419e6e7b9521aa63d494c619aa5089f9ee6d5e95259a0e2b23)))
(k 0x1df154154739cd53e467e1a9cade505095be2a9f9194853f3549fcddf31f1de8f9ae7b9f686a327f89fc7d0d0f786a125aa42a0cf47d97a2f5fe27ec37b96a1fddf155bc8c2ddfe6f9ee6b8174fe7b9024aadcd7848439def31097b97a7f9517796ab7354d7868ff2f4ef3dc9795f3f1864eb562a284872123a912548a167c8f544feff2bd2f1595c9e64eb560b33))))))),
(b 165
(b 152
(b 174
(k 0x94a0f3f49c988a539cb7a78a6b5cb745eb74b4950554c8294a5990e1cebd4254d22e9e559c333048a8dae5e94b4a4bd4fd2d67916255a32b)
(b 177
(k 0x1434b4fb41c4b656ab9f652eb683b5c2650641d464ad3350d3ecf4142564a98abe4c5434f8adca5317d98b2465ae902ba555321d0683a661cf29a5946060a44ae1fa0c09d42772524e9568728eb6b7)
(k 0xef5b094cac83679765bc94d13a50509d92a4e5e94f5949f073a7e9ea1ab69fd5d254ad55297072ee5282c2c4eade3194a4cd6542d054fa560bd74cfdf613b3f4a4bd4ae5a15b48cd52928c872f56f21)))
(b 167
(b 187
(k 0x11c9f28c874fc2be929bcb95bc575190f333b4bb42c57cbb378bb4386f21cef5b)
(k 0x273172d4f332cfd42c4f62f4b13392a165c962e10959ea325c80ef2540d7c874c5094a4e1446662ce8321e7e0eea302ba553a5a99e70a0e2f5b2fe1fa60dfe9676abead87ea543f69731659769f8948ef4b094cc5174b696b9b36afbf52f60d3f08b27d3a9f96a5dccc10e732ed3a60d6eaa2b6e30d594a674b3b4bb2852d4fe7313))
(b 117
(k 0x508164f8c6089cfc8e9f274d6298f647dcc3586b3a4284d75b50d2b478b9c2d174bd434ad3e6f06f2cca539c991ec9d4898671853c574a9ce7703dcd6268f1cd6e0e996a548f04ab9e6a8ba7a6b4fd2c03d4f1bd425993e2dc574fe861333d4c44e97a274a173a873531cd529e4f93aa1ab73f85a0c07b1be5a951d8284e363c2d172dd3f4184629a56ab)
(b 112
(b 187
(k 0x2b6fb27d0544427d6f2bb5c116b1889e66790f330a13795612d50a44ed43b450b)
(k 0x9ca5b19266b29da2bf059697b1349c22d125b9ae6796b110b3af8f215389cc57128cbb0a1afd6de612d689e4b544416f397996291214b3a69312c5055ec844449f5a89f3f50b2c5563a5c217b2d3ec2225543a449933c85295a33f2b689a629f8d69c89f9fa82a0e86968fd35d5ba5856e13054c54d4e521245014b66717))
(b 177
(k 0x12d9495c52d1f5b1ac4ae224e92b96ccc5593a65bf46065292a1244e5ae90aaa3e9625b3956c8f354ae56cab3f52d3550eb706bdbe5635a26a18e721cd74155f2ac891ae6603ba8cd5b3d2d731ad6e0829af526f50d3f2ac1ad2a439aa8298e96a0dd29f)
(k 0x53d6f1570b2dd254155320a554550f363c1525a7957332e65ad5692b362ae9694a0ae91d235a665b94d9c96a65a52798afbce0b130f371a9a6aa7e85847b1c874fd3b2b))))))
(b 151
(b 177
(b 83
(b 92
(k 0x9dabd0d274b549292ada5b3116d4955b75996a3cec2534d909ee9fa2ab4a6217b214552933eab0b27e23f3f4cd49b6a8296a72274e156d3d456761c33b56d494cd2d98c244fe125e844932b39498efb)
(k 0x13b59a1d0b2eca52acc7087989565dc242958f051326394afb14d43a168a8b382813e7eb37d899284ab2d4eb84ae462d3d9facea1aaeb986b31d4d17f9d9d64396a55cfe1217b553acc77d9aa31c285671549d312960a9f))
(b 113
(k 0x166fb18d2d22c19ea37d922b930c7dac68fa1696a1295)
(k 0xa524499284ee3593f17d2612afb438849dd134150b08c4fd7366d0bb1a66829ad3e5b021e626aa45fa7b98e8598284986a4a262268f47c24aeba09ee85a442256652962fb4aa0a18d730ec7d835c2cc64264b635ed3309d4aa5aabc4c31cee4f4d7054f9bc0bf5330c9f2529ea2aa3a62fb55ef608f48bf49f41666858a317c2f9724fa1cb131c4a52247a16849862529d2f93e95306c6ab)))
(b 152
(k 0x4f9fa96ace18e8363c8b2ec872962293252d492e67649a7cab0894b9265d8a4d2d3b294b94196a55cfe12a9c7d2741452d2e2ec951ac5364212a774fe534b465220d52d9dd6e6389563cc718c3554d9098e8084ca54b32954d2ae528cd9ca7aae9da12938a52ac635063e5ea333f41820d7a949573f132c7415194953f0b)
(k 0x93c652944c536aaa5a725599352d711ae7e82c2c2ed158084fb44b54d5052dc2ed1252d63204cb2ac3cad67f1f84a4e484773546b27c20d66848d6498ee4fcfe16b93f48a92d454c7095c6ca5213f4638a52dcfd4acd46184491d3e479f655cfe2608f4a9bc972acb1c54c72964994952d3b55d154f9ac1123b4b8955591e35cfe16c1)))
(b 158
(b 177
(b 92
(k 0x759125b9635b1aa09192d2e222b6b7485574fdf729274a496e88ccc244e7949d626339526125b4b74ed5b4c458e53499ac2c56e16888d67da763855b2ecab47c54a4a6292ada8a89d6198e4962235c53676aeadb25454f55251348894acd114ecbd31df6fd)
(k 0x102b34045599e8ab948b444fb32ce70894196a5993249b041229d415ce5199e6396a4ca227d8102fbada1cf52650559996eb0245cf0b21ca34488739ca34fd3a6a94b42d4344d0110e829d68988f73ccd9e08f73af4a349889d2d310cca3454d55b85ec4ccf29a80a269d3d4991eab331cd69f))
(b 171
(b 157
(k 0x244af224992ad4931ccf2d4b1097a562a9aa32c309aa75ce5893b455134aadc4d5ce8998e25f518a83c9a3154c51924c3c9064a91e9d1ae7e9f0e75592a3c9667596a6396311)
(k 0x9d89b9ca7956a59ce23a3caaace68956a5ae24a571a1cfc2456642a129896a638e7254b331e42106ab23c6b59c419674f2d4c79a84ea0cb544c449064faae7ec10ab8893a49932a484aa747b1dcaf1ac9361859cd5194c55553d137191531cab4fb94525665e98e4e9354f53b49d4904aa753b525cea69672948848abcb3888275ce90a676749cd55b855a449931c4657aa798e67a6688a4293b9d3eeb))
(k 0x68aa311415151629f9aa2be9f2dcd58a9d672ccd2114d4bc5a8a6a54a375cee22fd50ced12a8492699a425ba2a4f9828ca0282c9c39e52166a5ca53b424ab4bd3f2758209f688ab2556f093f5ea11f5b5449d13b35a5e6aa7f1506b4793a55b8c9c96a65ccdcb13)))
(b 186
(b 67
(b 167
(b 211
(k 0x3b4fa10e6b1652d5da74b504ea65765b9621655f4fced51a04973544c94a25abb57cb54e97aeb0775b92e2be7706faf8ae969c24bb3cd73ccb73b5465e896a56b1a8ecf184b72c4cb578769ad634fd2d1cc593148917644bac970a3b9546629d69f8795791d3a95)
(k 0xb7cfceb4142de2e85dfc6aa7e57d7fa3a2ea9b845569a759aa8ca5a5dabe0eb84c2d6f3b55f9f84a9d70b095aabf57f58d5f106b73b676121bd9cabb3b68f671daaf96ea9c4c1c32d55f16a08e1a9a8e25509466c71f28285aaa6a9a676a3f2b))
(b 171
(k 0x156b1d058755439d214d70e4ba7e55a7d1942439d2e455566a8d65bb040b21da5f263593e55844aec13b4d55b8d4f4449fb1b94255065b83e9224ea54c7a08c7aaa3217a9f525112dc276af525064f92e2cf3f4852755a45ceeb)
(k 0x16310956dd6a1a0ab1c7d5313e8fa2282cacc1031d1e5ba5b5f3546b6095f7292a8fc4c4b5ca8f94756cb14846b3ad2d7da228996e1cf4382820f575f2ecab5551944dfb17)))
(b 182
k0
(b 74
(b 167
(k 0x98a04c11967596640a1c2cebe96a3eaea646aa62aaabe1b680a06b7050d73949fae98213e6ad7cfd3066a1fab331d03131122dccb48a0a719326399e19e9f304991324490e82a0567490791ecb715c77ad98e1f6b322c791cd3223eb34acd32dd0e07350ce4fd3052b3543056e4ecb62695)
(b 152
(k 0x277111437ea0296a22254cf7dc5cc742484a0282a5a2550927c2ae6301a59cb1f39c2455663932aa89d0a5a495691284c773a0b0b)
(k 0x296fb39d5f4149d4cc5b9664eaac525ceaa9154b51f7ea22605157da5496a9282a2e45452d5f9aa2eabc4d3b7ea0295848b9cb320d052658b1ce848809e4e72ccc7a5d24296594a94245d3f41aae16c11155299696856e5a65c4c65c7d634ce1215d84a94171beb8e12a6aaa88a5549112cb85848c2ccf27602e5)))
(b 167
(k 0x13241224a52d4a1354c756c5ad24611e427e7e5a9624ca0a4e9fa609123102863e5f2d47720c5093a6b4596e19e772f49d20cc74f914328b127d6a70a5a6386b2dd823cc8b20c9f1acada4a9ac0489a0b2d36d3a590594e9124c99e5d96a529aaeb04e9aca331ca25a96214235a2cb728c9f89863a94db3ce0a8113289843adcb15ea4a638169c3254ad4944d9e95)
(k 0x216831ac39e167dd2d332ac5797a5b9fa8898e9506ba4a2e2274b25cab20d3b7ea0210655af4c72d4a52dc39d7a9f9aa5592a63d2c9785b041ae269fa3ea5a729694b4ae0299a4e61d41245651651147d49186a4aaea79c68fd2e16e5045a33313f63e5362273a0a0918f9cf634b5114c44abee2e0a5af4aa0ef1148b9cb535616eb)))))
(b 207
(k 0xab7aa6af329276c54c13ad253ece504f8d6b92dc95394f579a3e76c4c4b5e67696e9795b92a828284b5daada74735fd3965cc129ab7899352c696a8265bccbd8fc1c98a0213ed72c458a0a989f66b043d35064792a4f8eeb75e82825982a758e4c53d45427dceaaa2a52c15130eb92a5a47bed9f1715b839f659c1b45e6645cf5414eb8f84fc1cf523ce512aeb304d644cf5083b39a7073b56f11)
(b 174
(k 0xa5a269fb05333ccfb4145361699aba7d94a82bac2d6c6608d6759f6e51e60834aabc7985a7a528b13cd2fa5a5a16e870a6b11ad4b31e76f525e96a66b1a7ea390b4cd3f70845ac4b75a94d225d707)
(k 0x4d51f4ad153b4e546451e3292a82759418fa5a3f47ec55414b4b751dda0b5a6a2a97bf5054ed474ade70714d4d53a48a2a1eaa513eb9534d710a5291ee53ac525a2959d6e72aa0aa3c8b37d534c792a6a9567841aac5ba9299a0af52c66aa2ae579873cd52b41d3d53481394eb2557b0b)))))))⟩⟩,
⟨⟨(b 118
(b 186
(b 160
(b 92
(k 0xe6248aa5fa04932dc7106b569324984196c931dc8928c265e721164a220f094342fcee49c4c49a64e7389e4b12ea62a5a728ee196bf3f51214677396728d851afc6b23c9f2dc5b2ac2c62ae262e86bf6d26982abcd391f42a974cb90a4449847a4ce718d3e7e90e0de9358932bd)
(k 0x39512609e4bb454e731c569ca5f94a58964913641235f5295a4acfd72a0e5e82a9ae7928d153cce731d3e2be58a44c72b47d395b321014b955f962916c946849e66397a558ad2ad822c8489dc712b4e924cd13cca531c592647d4fc345f83954658976651f4bf4899632c552c57a3050746d0d0e551c848f2fde628d0d1549727cbd264ab4058e81))
(b 148
(k 0xf277274a12f44f62e55a96509d281a2676a7cf30913ce262b4ee0e2a54989140c71184552f49344d0f206f3444c737d42c110d4897a559624e82857e879a29114cbd2dc9d2ae0274a42d9)
(k 0x7da6af4728f29d454bb28cb52840c6a3728771ac8f1f53e559429113a31946508ee21a794f89d60824a7250a752b0900e3157eba4e131d828591f3f60e72b7c40dd295a261f2b1b4d2b1dc9f087699963b93f1383850c54e12acd7109749c24ea54b5242c76086bc4d0932d114c52b465013f5ca0ea3593e91164fd2fc61121478b235a3e8397e7e96a8186bccd9)))
(b 174
(b 160
(k 0x2ddb2912f4b1304e50714e55d2fcf2639e66c9144f858994ab6c9827e9ae728e57997a6d055b65225e8aa529e7210a5309ae798bf51cc13e5225589fb5cfd5e836ce4d923d630d0519c8fd4e4513c8628a8aa639e6206772fce546cfd2acf948862a456224cb12dd7a95)
(b 148
(k 0x3e4b1284ed2f42729186a7cf316e809f2499426f9e6c109f4496e55855af50b4ad152fe06689da58b6443d0d37cb152cab85a6e2845b52c8325d0f2ad37688912850d798972724bac4f92dd0f149255227ca842461e4babd7ef5)
(k 0x21ae5304751623ca545f8a31e4c186a0690c040a55f9e4b70ea5f94b1531c23d7e3a9398694ab17ab7c87a42839820dab14c52d5542866263a9a8d4649522a72843d6531244da2852abf485ea3e5194c545485512d4611f25aac61af3)))
(b 178
(b 156
(k 0x3a51b2851337c4559695aaa68c349ba2614989ba50337d1b8ab04bb2c42eca37e9be50a6e89b94246021bf014b487484fd2670d98a6e15a612ac9f1be74a14104da30a74b51be74a62a0a6ea10a49b5be749f25361a9ba462a37c4992e2fd125a9b49123c2b61a5097e6fa0562f5)
(k 0x10312e50843c0d3e3b885609ca13e9d2d4b186c2421a9f2dcfd4385ba7e2a689d21b5621076ba42853f50d2b4d12c4a58497efb36422f0940dd26c9ca85a0e13aaf27c808815fa1a873a424e16979d25f829642b724cbf84836c253b150a1408b247a5a3161a52ac5eadf))
(b 144
(k 0x509fb150c1309024f92251956e90e7455ea308a539d4251902b714932cd630ae2959566096a13ee7204b531d3d50bcc3d67e809ce22af539d014895672843ab4a3408e730481509769d)
(b 156
(k 0x89c1cc135ce7284b11f627ce1488c26b84fb854258c0d49394f503cab4a318455274cb2642546d568568d4954e8c26593263d650213a1a8d62ad340d69f5bb2c99488955d4fd46ce558c341e52a51ab25d8c22ac9528c7727d222556239d3b0c173be4609ea7c9970940d42e9)
(k 0x2a9d34d27499a360a170a54bd32dd2274bd4e46186c2412b172ada258a2a1ae42a72811848692ab18482ac5c12ae558c35094544f96e68a2a7ec0c12b174f95658ba57afb202a09628a89d405d2b0aa6a2a6e87a1a12aa0a44c77ca36769f6e7))))))
(b 114
(b 174
(b 136
(k 0x48bac8b86a363ac8f46912af0693951e4383a9e4e71850314465244b52248a90e739c48d45873a068b2bc931228715572ad089739823e91a7591e1d703434e51f48d22d0eab0568fa8b86893245095ca0e46ac44891a44a069b972256fb8a85cb852b46c8f103609c30d3c9d623681aad1d23e80a0683bad0e12d4fd4b85c34112ab4757262a5675c0dce9f)
(b 148
(k 0x27cd94fcf53ad2b2bc23d3e8a972949d650a4c22d7294855ae6068a9b2859da7d89fc35eab127e7a9d67d850974f5254553eeaa13d509568b8895cc0cfb16385bd529989474e51d3ac9586926b7)
(k 0x1a286ae48d26531385192c44dd1e23a60ab48dabc2eaadfa4c8b92cc0ea7931d1545926ad0715caac990b94391e599260deb99c46343d5e4ca55a2156b91747924d312b4f515b75a3e5ca6e2e5291d61a7aa55155b894b941f5167e9ca47c351b2cc21a7d489263891a44ae44fe1a8d9fa458628b9ca0df4b5796e27f0d49849984f53949947a5562fb)))
(b 182
(b 160
(b 151
(k 0x5caacad2cc8524c991295692647a824c9e427e073113e1069f224ab9f9fb150c284a5205b5ca242651e439867e989418aa5408e7d869660c2b94a8deb1)
(k 0x27c812546d1f49108b2491e7a8368b2874aac42c6569b96e7ec0c9fa1a9898e81a2a0794f92b3f31d15043c352ab1949549915b4495a8a956023a251694a2aad20c8f264ab3ada24c47927c892ad6e102ad2243ea3c5524411d0e378e647a556263))
(k 0x10e3cc3421d3e8f93a559625bba48c84abd51535c27495438de578f2558b73b51e4cac49386b6c0d64fcc52921c0f2634f90e55ba5ae09d56b5cb924c7d244818698e6cc046b827f1f84a0cb72449f74a0623b49534b74a4ed8690940d0d18c55274994a98eeb))
(b 148
(k 0x35d0d3e53b2dceb4042b6067a9d627e1a0ea9f0b78192686ab47aa0686a74b341087b6616808d717256add0b2750d4b6067d874c2c2b56e4e9d303434fb2ccc420cf974a067da642ceb76ca022e30b7a9167d9f246c2ae7e95a5a9a8df0324d0f3d5013ed724a4f543d013edd689)
(b 106
(k 0x45ab61adb2244355a40a3a5988b474b92446d036c351d45922599890d4c8729b4396e2812066da3ab944becd9)
(k 0x839722b61a46b5c9ba068d9d246bec13e894050716b0d395ae7a8226524fb04f52e4e52350d7dc54993ac27f1d74a1a0fd98c35b67c841e0620f3186b5cf5366024c81268350d0d2ddd30905bc5dd2fd41dd615b0d24ce915a4f9265b9d268973311d299292728b227ee940a068d82aca51d7584fd26e940c8d5ca25f687)))))
(b 110
(b 178
(b 156
(k 0x9f3d50d086a04a121477265d210248ae47ebaca123dae5b9caa30d93a9064891647a1a10d368aa30a2c9d23c46b95aebb086b5d7211f0d729c25b9b216e8f2ac7344497245eab1)
(k 0x36a2e22a327427d6627976449025293a08b7ec1cb75888dbf49f3a50d484b7395470904eac51b445fa46a8a8aa6e6ca52db0774050d6b93a74888b5ce946dfa5b89da3e75384d33f4bf8487ea74b32149142c10a612046d276127ea5248ba576eb))
(b 136
(k 0x52602798ea5fa1a793acb34e42ee9275a2a10d76b94eb519844b9660630b692988a25c9b54627d2944c5193eb917e8685fb950d27cb980d24f27117227cb944cf31d4f2758759dc3ce1a5fb943b8ea3886f15d7e8bae5469121a3cc0fa4b848d30d4591248817eed3ccf2972447d0fa8697e7e9128b40c715c91ab1)
(k 0x8696ea337c03cae5630d27cc13ade6e144c0ee79afd0d3c819d7e6c91f4b43d374f4e10369e52e5b9568489eb94a13cd0d296fd45b7d6275bd4db)))
(b 160
(b 112
(k 0x8d11b3a8ce518d6491f45bd5e564f3459266145cb726e5b88ea357d5753d1d63e689e6819fa4f51959d31385178d8519f4992349722e1a6d0923e8b2338da448d6379563d9464b8ea4c87ca1cab28ce2b304a97ed1358ea484993e82acaa5f98c1bc9268c5ce12c82fc4231c7d674c493385129123e0ca536c9c21e8519f61a8191a126d9a48e27281dbe41391ecae3e65524a49223b5269b8de29b457e79)
(b 147
(k 0x47e7f1d2fcfd58c58e2e7e94b4348b2563eab10d8ba269ca3c47ca69088fa58ed4e6c62971f24e7f2b)
(k 0x93234af3f40b29323d1d5fa3e7e8e236a4227f13515215ec4753255cac55a6f1b3f41e57e358aa3e871558f547d2e1a8b0ab86a268da429d8873d4911bcfd45d8a04f8bafc71235262267ca56bf0b4cfd214e626958b3c4d1f3d6970d12ba59764ba1287c6d5e951ea8994b43d1b05f3690e868c64aaae3eb3895a1e6544c1bd22579164dd1352cf24ab440f2ed95a1e89a3d26d9)))
(b 148
(k 0xe142c89a565fa7259cb919c23cd28b1e6370d21a47847a4d2b4ecaf53e1e55b64116c5868cea6a528b848aac15dc255a2c875cc0c3cc4ada6a3ab289a428b2bc938692b17e44a362c9426d1f41f526458764b9e418d2a5d9128592668a4572f91165298a69872388c64695e5c9b22966725cdf4743c866d92549d9f25c92a8ea57374992d4fd514dd4727f412351d4e61af5)
(b 156
(k 0x4ac58656a9a2683ae5195244ad7e6b91e6fa32e5256479fa0faf95ca0e70a3611e958c6a0b5c8d2fcfd4a844ed28f4e47c91ebf08fa59f299bf4e10abb4a429cc6d170d36455a32a5a6e7c88d37cd94dc952e5134f526297495854546487a92bf8f89bcf5c25154125557455394aca1365372fe6223cfd52d414e61af5)
(k 0x798691290a2c2fdf28da06b92cca51665ba540a8cde6683a2e1a0e72b2544bb857352c85a56a3a6e8ba760b347a5a3c459ca89a568aa1622d2d45539424a14aaadeadf))))))),
(b 106
(b 53
(b 126
(k 0xff1bc9b30684a0a35a267d92f1ec6f2d49b23e16306ff3ed052f4e79590c7fa1691a069da2e89a3a9589144d1e1214e9fea55343f44cf71553e8f29f9ae3abcd6a630415deb33cd921f7133cd03424ff39ca54795a8e83fd052ca94f71c51307d82a26f318d6aa309fc5d1b7da5e63a5a919ce7a9de07b59b26128e96a1e47512d8db0699a4e8f9dec711f45ad5fed1)
(b 154
(k 0x10545d1f36492a262d53f23cc64360a8bac70b0c65aa2659884b260a799fe99a8c8ca1623cb50fd2d8b9b22e73986886c0d2f82bc4436827f9164fde666a521d5055ecac31dfe079434a522d933f3fe1282a52d1)
(b 168
(k 0x64c943c93a5b97a7b94663ce4ff07ba74c61fe7b9153b4bde251c74798c7484c94bd0345e863c54a5184b3c4a386c1426cf64580f323119ec9b22de20ea3f23f0d474d7294c632546b507e7aa1a4d9425a95a50d3f45d234cdfe1233cc352d2741be8251acc8b29592d1)
(k 0x5b88d2b04e8fd6e4357a63344788d68e93a5b91e68cbc4ae066496a39d0d2451d2cdee0d6f746c475059d8f24e98c4162e64b452b34c4c5a8345166c9eac73ccc94860a414b522d21345fea1))))
(b 73
(b 110
(k 0x7fa1b0908f399a2459a4869e64ac734859a6a91eef07b7998ea126c7f9ee829361cc9b344a352873414f728e3a2427318c9b28de6cf)
(b 122
(k 0x959df0d09d35ac7093dd033fc1ce56498d68d9468f012535acd2d8bb3cc77d8797f9c6869be44c731ec9322c6346c34a264b24aa3849ded1084b44fa8d9e69694218c931cca34784593af32a4638d2b322e89a5e8d954d705)
(k 0x1ac233c481a127a9cc118d2358279accd08d1b1cd360e726c4d0938cff1fe4e895b9e0a408e679b3c4161aef3e8345ce39bfd1537cf310211d8ba6c6b56c7b689e61371739c14ef50b1c9311e2189d23cc64a889d6c953bd1b39889a3d26bd)))
(b 93
(k 0x1cc68916398f62850535a1a77b1ca308ebfce684a1a5183cbfcd11de79a1a8989a3b31ad493)
(b 183
(k 0x18d6e6931c2f4c689caccd28c6b24c02c8635a368586749946811de12bbd9e2631ec766aa365199a4241f33cc93bcd649a743592631955425460ef24c02231ec4b23a435b99a21a693bd2b10d77a26630f2935ea3c5181e4770b076f128cf63f889bdccf3fc07e9d1fc770931ad40c6ff3dd0d4bcef6387f98cb3464a938cef274df1de3ca1ab696a4396613c6b51c2592d1)
(b 193
(b 33
(k 0x6b4ad9e77c5c4ae2e51a3aa599eff086958c66784759eff1e68ea56adc84e703117599e68e8ff4acd11e4f34853b508819cca31f6d14b59e4551777c144ee3a4acd145df66f9de7982eb452b204ef3ce0a81c4c4750528e76a58b1bd503474a35ad133991d2f4b533505325e223e649ef1746505294f54c4d72d4ef485a309)
(k 0x23a931ccd118e8e97a4a9a279becf52266ca561a3214ac938e9de6f9ea19ee7284ef194938bc148b87999e5e9cc6328e42899e3030ef5e98e1468f204948f2736796a0869b12a218ce8b8f2735092b4148119526ff051b1cd64d9263c8c63253a1d831a956a19ea324cf5478328f2c92d46d688529924ac6d032e281a7e68c854916af50fb32c5ce709))
(k 0x11f84b44b70274fb0b1d811c2d1e1794253847cfa5996a47c24a1689ec13ac9476167f9ea08faccef84b24ff689ac3cd920fb5e9e721819ea242f339d1d3be1644d494844be4289a32f559d034761220695a3ab5abf191253aa62aa9ce96c2dfe40cb508fa4a82819c66a96a694b52b3341ad924799ab896a68bbe1a73))))))
(b 114
(b 148
(b 91
(b 83
(k 0x14b86c75013fc85a1a8aa2e1191796cd28f0acc0632232551046985a1aeb05b97893bae768aa6e78aaf05)
(k 0x117257053ac95bfcf13d4254a72b86718c814d860bed0d474ff274d650834d2d2b2dc631ac270a0c64d26a99c236964f0ce4b10d1f23182539fe75a0a85a562347111991b0414a053639919434f14550544d173588bc150b3fcf54ac23696b5896bda562f6a5bed0d3fcd24dc8d1e5b21a7fa0a8583fe3eeb44d15274d62771742c85a972f4ad1e6f))
(b 83
(k 0x23b174350b13b56e2eb9a1b051d5011318ba028c9fe8f880c64ff758aac5d0b1d62e8e647cbcff829ae85206112eb7f9ea6aa728aa020ab551e53b2ce979bc7511b8b9d685a765d82a84205f613a2aa05351b46f2860a7a894c151d52d1f42d197fa022ab1b3dd0b3d50340494aaa4085d8dc15d6cf)
(b 75
(k 0x464d72051b44c1f7179788dc759e8a88dc14cf4a515464d75091b89cdd0d04fcd717ad84ab3d138d8474baff44cfb406966ba1a5b12a4d8ff4150b26d426f)
(k 0x11e4dc8c182a12275737a3e9f875cbe469e9ac25eeb23e4623e96aba0a5b047902cf1bd1f415fe868af91c11cfe3c91e828812d8ca9b44d4b1be560812691e8296c52dfe7ba0a30505979ae1643091c0c85455013dc9896d059790b4145b4550135d4286bc41370523e2e91a0281847c8c6b41456d1e359be2602397512eb11b7fa3d052549b047c5e7658c3b26e568fa026f35d9e63))))
(k 0x5b643234c4753d51d3c51912b3c63a4852b7790675c0c1064296639c860649a5e7aa3e78a3627a77c54cf48c833ac3c5de8ecfc3ad668e92639c862efb23608391a56fb42e429493f499e30d03cc84c6a58ea8c94b47d0e7a83ca1c0d26b90a326790e63919e3012624552346d82409ea86a420851964287454f19c860cfcf14e5013d50d4856a13f40bc50d276a5a6e4bd3791c84f54563b09))
(b 110
(b 120
k0
(b 136
(k 0x3062b0940cf328cf11213c9e28aa2e948794a43ca04f54853984946f712180a128ea328b880c84f53cc90c251b45cf2103213dd46cf0858f281c8dd68aa2e27f2345cf184a42519e6ef)
(b 162
(k 0x45c8b1e5054a4494f22a916a10f1928e6a5a6e41a0a4dd2518d053c946ef08f93cfe22c85a369b9067f2a8b720d051cc6346cf251c240e7318487328c838ca368eaaa4e5458296328d5b26d0b334416b6830d539d2c20d9a0ea8362d71b2a8aa5c6e4acf)
(k 0x4a60684bac9494684a2a59ab28e952678509022531d90b3c9d37dab053c457d460eaf128c39ca483455055986ac15016781659ea3092cfd131fd46c93050d3ac408b2869057599a7945612ef))))
(b 111
(b 53
(k 0x73a7442c46789c68e9ce890428f2a5829e27f92a59b5442ce34e848e16eb77a266a9fe91094a62eb4a9de8291d42d4acf1ce478868294a9cac68ea766083bcff52a0ac14dcd778a84c9)
(b 63
(k 0x11761d6307598247c8d36930ec08dcec3ac6408e6b9a0a0e77b9fe77bac73475054dc2c285ce47a3a0aa8f49a0684833ca135606a51ce75c2c6a9cf13398874b1027d9665299e849124892a5099279839a8491a95fe4a4ff39e0b1b086b05c6489aa779fe848c13bcff509924be0af1)
(b 183
(k 0x38c8f3ecef3fc1dca352926212e33553a24d1f39031bdcef4d9e28d91e64942c1021aa42a61a9d425c67f884a959e39d431d077859527f9aa10c6367992849422961f9dc4f18c4b15c2f23d26eb)
(k 0xa173c2d2747d1346c4313a71966849de679fe64885b9d2746d13425427303fd2a437394a4d9422268f4983fcf23e8e2a53dc9d244ef11b829172954b7f9de78a84c939829d3a48a948f3fcb3324a9109518e67fa96cf1053fd1d3c4e63da843f37))))
(b 117
(b 100
(b 154
(k 0x34473078c5d0b92a6e90a265918c3c522545fe4e98e688c6691177fa0684a168993a890639ba162849b92a1a908a1899e495a1678a5eaf9a305)
(k 0x49a3c9b16cf1126758e678839b1c0c526df42dcea1126236a71fd212254b42c4b22c4644f12d4b2a8f248a4d4231bfc424eb2858e7892a0752d9cc6324dfec9024e7f2343424e5e54a43177da165081e4b67318e061268bd651b11b39a16a591773c85fe12f78c747942c2858e3c9cf1713357d3750bfe0a18d37544ff11b7dab721435251719ea4286939929e48da2a81a1678c1612e3))
(k 0x48d669939d1324c4c94eef4143c9ee489e2499de86a1222e91a16792649540d6682b8cff0909a44dce668a43317f85b82a848911e42936226829c690b9c4d20aa13fcd6214c60d6f135cb610191a2ef720a1ef23538e216c4a4de7f9544f47816eb3234146b10d36e749aa4c9))
(k 0x94bece7142ff081719ce24acf284e77fa1a7b9331d079324e7719fed12747aa06719ee86a12509de528949c677b5d0d464f73546ac15067882059efb3bc7190226aa750c158e047bed4643906cf1a4f12a4eb0ef1a5060ae77519264399e78c1592b3))))))⟩,
⟨(b 118
(b 166
(b 187
(b 114
(k 0x453c90a388de9ea6cf11950d03cb3e5a429cd010851dc8f679c64e8fe4d47f32a02389354f5014498c4b5fe76a6e9ea1a94a0293)
(b 213
(k 0x344934550707f398de258ae1feb933cc63552617252bd9363b8b6679e68d84ead4e62b9a216b212e4a9274b107d5891e4db3caf31858c4d153fcd549d6c2e56a4792667824caaa9434df25ceea3)
(b 81
(k 0x12152bfcdf162f312d7fa8276e0d3d4045a96251a74a11638fa6e76cec62a62528ba43ad25198e7f99f29)
(k 0x11e3ba74c526c5b1cc3cb444bd1716ee69b9ba7694293117589aa63a6a7993a649427f8af1219ba1a285e6b1276523d0aa0df3ca4ccf2bd292254a68896bfcdf42a021422aac5e749079529c625aff4a4c7588a34e8ff4b59e8092d374df1e33743526cd10d4b5fe6a90d33cf3444ed2a4c7b8867a6c8924d5e146f31dc734e8dd4de2e25d35434d54065333))))
(b 175
(b 131
(k 0x3ccf294a8ccf2142852979cc443562c72a515)
(b 91
(k 0x4f57a799acc55ecdd0dd328e647a8cd92426c835a04653747386ac4295be86c54425b290a765ea22798a53cd092f61ad5)
(k 0x3ce527b9526b1bb1f01f4d75f23adc13ad9768f357cd6678de4b9cc25d62ad8864790d56ce60c75f1cd6e2130d4b44856286bcd1535c6c30f2f4ccd60bd4498c6b63a5a6e90d37cf3375630b1ba218ee478de7692e6786eb34c51bd1b8f8628de47ac4774d47333e6606562a5a6aa0e4710e8f1cd1b5b837d5e8923c7126481234a916257a370d2e4d6a3)))
(b 199
(b 155
(k 0x3ccd9096d268a8da6e818155132d24d7aff4f52f54c58a5249858c2d274ccd124e130d)
(b 179
(k 0x19f17425293cc4a4cf424f33196e399a23cd42b10f35097a609b286a2ed503ec36129e90a67858a950d4f4f3212b590b1c2c4aa84a525797a212b12e61a33d33224b7079b8a521f4a1849fcaf5282aa84af7995d16d908faacd5441a847316ed131d0aff)
(k 0x1fd6f4cc2dabd7f9e64ea531f0afade2e9ba5e939093cc4b57a9bbfd0d0bd4362a84c0c2250a4e99e7ba1b17419635b3b4295aa6fa7a969e73b2627fab66c90d424f34d53b4542532d2bac64d942ff8f819d6ca14562e930bac35fe212ff8fa2a9dabe978a53fe2e7bb4437cf358a5a242f73cd2d638a12956d61cbd3cd0d0b3ccee206a8323c9b224c72857a57a1294cb5ff0b)))
(b 181
(b 211
(k 0x3349b545634eca34cc4ccca9334418e366292668a663e8ff3ccb94050d35a5c3fd26869aa6f96a79a762ab0d54cdf31d46809a3730f399a1250a2e9497a68a77370d949a76ed152969e69da528493a5a87fc2d294ed372e480c5d9a14a79154b91953b1249d3f85751aff434654057a830aca75e69d9725499e85a220f24eb14a9284cf9497add)
(k 0x6ca1a9341cdf4a496b447b374a8a5a98a9eb1896d25414e54f7f8669e46b2f56313966a5affb99bb0b292909f66a97264890b74d579cec1fd062d8d66e90a2129da5c852bcbd12d7f9e6a094184a779b172b5a7737374c71b))
(b 91
(k 0xa54ccd558d2f344949da9da5ef1)
(b 211
(k 0xbd02857b5f31d097fa6a94cb42d6365c98a97a530d45c628f25498e6f93a18f1b4ce120fb1b20ca167a9446d6a8387fc6cd1509e214309154795cbcc54886788e6519a20ff7d8e68f047318ce9b1c4a1047519547f9f56e23cf120c733454a6384dc6c8331c551cd7a85)
(k 0x1030351ccd0718c8bb4418ede8b8d679a5e939a33b2b20e6ffaf9a28487f9ccfb555271a239a1b59c1a2e9d8ff424d145c6bd0879ae5171073cede68b3c5acc7cb94a5a9465bc24c71b1fe869e62d6b9c252999a5e3fcf34a50d4bc5ae1b095b9a2f1)))))))
(b 131
(b 175
(k 0x8d13f4ee36af9c690bccd931d0d4e4f70551c66e2a33731d3f9dab66ea46236b9464f72c41f569589e70d04ac351b3c9227bb269a0f30d2553d8bc4491a367b90d9ca828ca5a13938d2c38eeaa0a728ccdd2357c58bde7f0903d649ca0b17298e421e77531e1a7b86b314931dd2b29)
(b 181
(k 0x27a6299eb121488893488f21f59e6390d0f61242dd421a90ac62242a46236857f8b6ab612690b77fa2e3c98e49a52951218499e88a324b5fe21a6b1f5450914db74246da51c6d62e50648e27988a329da468ba824284aa971b435feb9)
(b 187
(k 0x5c8f28abcc799e210ead0afbcd5a4b98c9b8da468abfd3b0b9768868d93715b58b94770d99f8fab93ca771114b86922908ee6299e8dca44a4aa3198e4090a11a8d98c9b28d9f17)
(b 193
(k 0x255ca5ca43112427b9929ca530946456e1294c3427eade0c62c96add353b88a2aafa466390a678908d4b729539464b92c42e50e5885667e6b3c90a4b09568642869caa384c6c719624a8b110d58a7aa38890aa0871ab4812458e8a86b1e4c79488d18c811c46d244853dd9f17)
(k 0x7f3fc8533ce53dcb946494a130d24629656a14e510a58d7c0aa952b4c63fa2ab97fa76948ad2e5834944a50e7f9636d2549b84c6c2b6524fd1b214cf02151f5f5696e630feb64fcad2bf1b929eea59324557317)))))
(b 187
(b 126
(k 0x4d8ee854048d8ee5883ca6c2a95c714a42f0558d9da949fc93568fa7314b5197a0875ea14a3219623c8e617851a1479499e68f)
(b 156
(k 0x9098c7347c9ba4ce52647f90e64a329d93246d37266527f252af44c4d8e62c912388c54dc9344cd51ca2a98a5798cca47ac4b9)
(k 0x15329042aa55aff12947af491027f113feb614dadc44ff2bcc71f3298e3997a898389545e92295294435133c8fe0931a954631fd2224c633947f0f64991e3f8c74d485526399652b113fa688bab4a93958e434794b517214394aa3c90b4d7f87f049d34ca47adaa94f652077add2cad3048f0aa932651347d7ae3)))
(b 117
(k 0x42cdd7a94c8cf12444860e06b7fcdd094a63697929899e249bcc40cc615a8346cae7291b3f91749842a0c31e131b294a91fc434d660e36e50bd8aa2e939bb8c109319733f8d92647891a4cf34a46b42495214739b88ac6d23899e2b7)
(b 194
(k 0x39c4c5ec24851948148c0facd398d64796d4f52f5349348d0346cca528a5c0d070734897a2a82d9cd1b4aa47135bca424cd994894c4e425ca0e7fc543fce678a46909ca152e52148f1cc72af52924c46d6240a0647c266e10d5b9030931d4148ce589b8c2c4aa14b7fc3513a6a7a8092a1557a6390b1f)
(k 0x1299096f6d090c6d0dafa5e4360618c932c62f5b02f443ad902cf42a52589c67985ec552f0ad8ac5ccf3cd27370cf518e633d2936517499e624294a4c6b04aca4e74b12139c6d6f13))))))
(b 166
(b 181
(k 0xd514154a6e8c9c4994e438a62c92363e9264b9da2e31b474939b9ba68ac42e3374b636959da499a2ff1266e94e35a361ff433ad06bd)
(k 0x8ddacd641d6c58b4405741bfc7129cb78da0e9d9e268a9445d06689e22927fe5d5b0e2d12f6373122e9311b34562bc94a6a97a45cd949c4c2a9623c8689f4717fa2a789aa5e9122375f3b4d13741c59e6f25e620637fb3c891c54a22f373b476b65272b033d1b5b8b9a2959b2454d54ae06465377881fc752f4c68929c3344c60c8e328e253a2c096ff4597a8311d589fe37b463743))
(b 131
(b 126
(k 0x8fa2a8d4656f58513041c44ed8f8f2afa12a1b648fa2e91a1289a2a9084fe2e91a34a547e333711a1fe7911d16389190e28fbfcb13194635818d12ff454a306346a2a519c48a9ae631b)
(k 0x4fddaa0a2e91815516ad224958d8ed01e69b9b3b5b31f45d230534c71f76a269bc6c3071b56e6ea58a8d6d5348d1b8f8c1cfc7d95c3622b1051c6d1979a2e489668e90d0aa1e7393c95b1b06f8d83ca626986cac1513cc6d19a6a2e84a468ec7dfe0ed53e1b2b5dd315bd574ed1748c4a8f21e5134ad6956d2386a63370b1389063a9fe12a3d488868f49555d2b3cc7e22c9))
(b 117
(k 0x24dfe2370d286934ad7a8892315)
(b 152
(k 0x8d94e8c9261131b4ddff1f25a49aa29e8ff1dcbd3247d1c49329d1b95845d0690d6d1da188ec444dc854b69a8ebfd015063ecf)
(k 0x51354a710d3c9529099221a8dc7e226aac44dd2624d629e99214b5b9aaa93247126412b86cfe226a89dc449354ac63e4842a5fe8ba224857b1532450c92888afbfd9289932f311546e6e528a518c9395841bfcd548d2145d1324e86cf2d683aa6a89bab1a863b523376561172b20ca312695bfcd9a5c7caf1d)))))),
(b 98
(b 179
(b 181
(k 0xce812bd2b21c9712e9ba8ea9c1c1ad46438ce16eab4189ed902ab3d06338de10e4720c6755a6e35a7c2aea69bb4ab7ab2141ce88c55bcd194dd2d424cb3f6d6c58ab20c3316c8c9726591cbf1ac2713eee23296ac4834dcbf1af068b)
(b 199
(k 0x2dcaf09badc968f2e48138c970c19b8de8ba9271a0c0fda2a4a8eb29fa8b03ad7e5a7182aa2473178ac8de39d7cab0cc976885b5ba7c87)
(b 193
(k 0x47182a49c6ac95988ccc204d93792e2b3554c5164f8bc2bf0745cc122c25a7eaa22d1741c9f9889f364c1619ac30d1e23d02528731ad3eb7)
(k 0x54d6f57e6261a8f2b5544e533aaa9296820e8e6f2be9f4cd4a25bab0bfac9026f2b281a7d2734d8630f1734d413cd254b4b2aea92a5b5f4a4bd98d6c182ab22c9f5284fccc304de4fcb4d9446aa2228b57d2d0b2d7d2dad89e45abc5562265a9292dc6620da40a3c15506c121d2b0b6418fa37a7d874f))))
(b 137
(b 191
(k 0xacb0c56ebe8ebd52742d110a7b6d6e61a130f1254b5ea87a2e0812d9dc934246745d6e938afbd53e88dcd0721261a427a93e92a0e96a3a93a233715611c8b4f87996cab10d3743a1e4989e03f3743c87a4d172bc873389bb1f5945d7f5bd4f54c19de6c19276b56cdf1f)
(k 0x30d5f470af358de12734d6d065ec7c8b8834852d53d6f4745782e43d8d938f91730ced47d2d87a06126bd88cab27c126ed33b453711f0fced5b85e49a0e4f43252141ace6d0f51caf8f97a8babe62d254b5219ba3b07))
(b 116
(b 82
(k 0x4ae83754d52550d31425270dfae9e69a9279596d5753983d242a70792a3293a56531e69b9beaf89c914b984a320ef0941d5f4664b3304f93a0ea49c71d)
(k 0xaf46cc49711d16a4c3a84b28c8724cf2a196eb912b52a1e8ba16a996e838de12b87a4f7541c5c65a87a133354d5f9898b56d5329ead9e73341d8609313c3c9757c6f47424d865bcce867721e959c623aed38e864cd2b38d37234cb498239e50719d4a42419d62958de46a0f751635668662a0f491ac50d1a5297225a0f1d12e25879a3a59378b9234a533cce3e8b))
(b 144
(k 0x45eab3949c0aac3499278f9c72b3f424e2e85a529ba3290868a7d2b62d6f54d3745e3f43155a3a2e525355055351d198f88fbcc752de6f071966d90226f1141d4a5b9e61d4b7a197f53c6f182799dd371b481618e34650745eaa2128145c235e66594a49a2e3f33)
(b 165
(k 0x43d5b24a8ba2209f85d55114d51d12161d7d2922cafcb69e1c71d4452530cf34b66f332424752d3cce399a163b4c3204ef6898b2b077619c66291617196ccd3e2669f3057b45d6e76860a149f39d0b2332d3cd1d22d0743)
(b 88
(k 0xa1c5d333f55f34d0f13f1f3b476a672b23ea3a5679a3a99c1c56e0e96a869383bd0e1e524c34b4a54c4ef41e6620c6f28c6b17cb92f4870751b48e378d69f055b8a0e7188397cd120cc20932d474d1589e635a2e3f530938e899a94f34b48fa5b1d41d9e22da65c96332ce71ea95a0f2dc19821114996ec12048527db737)
(k 0x14347d164f9f48f93e99a0e2c65a5514393a6683a5a5e9d427d2630a0e8fa9458a4e5ba2e3591547d1d2e4e322d114b4849c6c19995d36d2d83a564751743cf522e5298265a5a6dccc45f3a87cad2737)))))))
(b 100
(b 86
(k 0x1099c83457e526ca12ef109949da559c51d212248e28898a6a88b579822bc8b41ced7795445a1224a22c7116298ee629fa6d9de1aa7795caf14c931dc96bf6be17eb942494bbd11a48bec54e70ef389ab2d0e309999e445cb5388ce579162a98630d7145c8b81a127788db0ceb23c418f277b55b285)
(b 126
(k 0x286fd292af9f52d4745793e2c8aa13723a2d1e2989f0f24595cb542d1f286af9fa8fa8e51cb79b98d071b01da7d0a40a36628a63d8671dc9f0adc6cae3b9e50618e6745c8147c0c11c8b3f52d354fa13326a7d06027cde669f47822964d53f47924cee8d0311e4b5458499e475234ee2891e09e4b9f47723d02bf)
(b 106
(k 0x41d2eb5364425c66c95e8f3147924c7e83b1e40fcae471ecfa24876e0cfd2233337d3747a2cbb)
(k 0x849063bab290a367eadc8f06f23db2629fa41a4c129499e4eebf133afa5228caf3f57e42a420e2671dcdf1035c8ee794a56e7782b9e5291548b49b54446368fa521e48b1dd7e8393e6f88321411d3e3b906793b56eb503ad7dbe3e91a388a34848b31437c725fc24db2dd0223c1a64a6d98a3b9091ddbe81444713088331475204612ecb72fc9314c515266f97e95857459dcf2e3))))
(b 106
(b 87
(b 181
(k 0x124ea5946d1119c350fd869e63aad4c518a6b13379a369697a890a35ca362786a6c9be338a9a34df364473d82ac6c631de8d0d4df79a0e7d23649d1b6da72a9aa2565274ccfd86a0e26ea8c9d073f63a41d9d2f51d969c4849a60f293093a3a9ea1aa63dba83c97cb52247d1c50d4b509a48bad0d475ad0754e3a564fd314388d69342666bf)
(k 0x58d273710d888dea48cf4b66e7e9f71b38c928e253e1a498c57186ca4d31889df333b45be5aafa8e409da3b57534d5936ce33161a21aed7785f8e311224ed49cac2bd1e4487e92ce22e4ce7798a4985fc5cd94dc7111c8f037d7da31b40cc57d83d9f48da6e8f234bf31493718933f47e927274752176d0c77a6f07))
(b 82
(k 0x49adc731ec872243cd1d435513e912388ae359fa0aa471c4898da8cbf083a25b67986a8688ea25fa0a6d341d33474934257e9718e5e9b63c88d798435a6499e57e434db34ccf3ccea60d21424fb33c93242ed3bd333f4aa8f)
(k 0xc35aa5c2fd129ba4cef03ea1c7128c1650e33a246b578de9083c8d277adcc315355a16af3b5114781f64f332250b49b643892e5f8c6378f626e7117d263581f5566741ced1d455892369c4b73146b2d51a0de55abc3f4c60926d5f8ea239de9724d12b9)))
(b 97
(b 114
(k 0x1259e49a3411a8539c41678d27191b3aa0c812d442899a359e859023a9c649a3c216cf3151a409ac6296e4295e7184291a22d7424d1ae704dc6685b8cb59e71046e12458e8229c48d24cef30c4a5863a9565a2068dae4c53bdce89)
(k 0x11e8d2ac9b92610b0312d8191a7d4748d90396a6e2aaa19f63a711d59e236851d4ef36cf344ae4cb0b7578c71b43d449566590208f55adc89154c51dcc73448342b0c2e4f25b91a8ea1a659be848172ed3cc355f1dc24e7d3c997094752168845a34793b5033452967838c34db11baeb3ceab5))
(b 99
(k 0x20e45b3c8911a2c8f26a9263e9c644afcef03ac7d0d5f8c2499020927d1d4814747728a9aa1257d1b49e5a1e9ce0967d8e9027167ae441d294097e768458ab8b1e45f23c7741c435164090aafa52849847b3aad42fd124acdf40d0a11e8d1d50d3cd02c3)
(b 103
(k 0x2366aa1415536abd6e7e91620475479aa7182ba2c3391eb7154c3354e30b98691e753eaf447cf3345162356e6192eb508da5ad55c91a738ea2a83891b2d15422c6f5c982b69d4ef1035c8c66c9a6e72057a46d2d3cd8689)
(b 105
(k 0x3ac34930755f926b905fa5cd96197a851b247cc31d57e77a249681c4fb2d20ceb3cd9e868ea6a81c641249e409307379160e31d8f92636a62cf2157e6581d487434fa2fae48b24c31a3cc5044cb48f3a8ce4cd6e839dc0e5a28f9c60935318d555b8e744916434b941d535146f0e4893a926835e820c92d92fc8932c3a81d69eaaccd434ac92449dd868d)
(k 0x11d57d094a44261a7ea3688b44222db8d91a8ea2447d1676a52afa12267091b58642479355073b445986838cd02bf))))))))⟩⟩⟩,
⟨⟨⟨(b 181
(b 124
(b 166
(k 0xb15fae44d9ba589da7c9fea9083375375c9922826ea0d734dd3b1bd5317172549fe689de3357a2fcaf589928b083549362c49b2be66186ff2c4a726e16d9)
(b 154
(k 0x9b5eabcb130cb3324252955b810e81ada6d7a5796664973171fc0f2619fd9a46a52598589b536e522c212af4187945d0142515599da7f986d9)
(b 162
(k 0x48afd625932551484eb4c4a12e4116af5e9927d94a1752726d626c9e420536729b221aaf2c4ad28462106af26d373964ec322aa79ceb69b68e95952cb929673a2cfb4547d97237a6f17484d9394ba4c4b7504614a445cb7a5a1eb3a42fb395d611ae54555139cd922e4ea9)
(k 0x39c45c5d54a1a59916fb044cfdf62831742dce35bac13772bed3654c84435e614b6cc05ce8aa126f92ac30a5d05e6809d66ea462c53f464d9485311fdf6c9))))
(b 148
(b 112
(b 137
(k 0xf2d188a7661becef15e54a2e9a9e68e9f705)
(k 0x5fc14f93ec7f9622ba16689f2a91d67f9a2589f25ea343457e869da6ea169d882a3481374573448098af93b6ce6308d3aca93ee0a80a42589de4cd4b14b68ad67cafc43e96a19f3377f8ef4147fa0a88ac61a8b05fbae2280a1a0b15bbfd0b3ccfb40827aa50d3753725df221aff68cfc828f93ad454146f375521117db45314e505374f95f858bfd114161a20b193acd1444759a2fb3e66f17))
(b 118
(k 0xa321a5fa526fa2eb12f42b2f93451786a227da1e95031642f9588ff7d93a688ae3da6a222f93ed1542cd19f8f93ee2ea90b143cd17fa7a2b95e4e9de1334dac4af8289dc3df6d9)
(k 0x6314cca3da2cad1b28ea1e22eff3bca17593ab733426a4ec64df33e0a4a8465526523467952577fafc22d177ca0a5f902204c5444d145c0df0562a2e1a2253f45d1122c49e96448c69fa2e3e54b88afc1531d9fa1e2b9a262d6b3e46f11d53a329fd2d6345b15fe01e97c6551bfc813cc99c150b1da2b9024ea0a1f69dc456b42d054f48987addb2b1)))
(b 118
(b 166
(k 0x136ff28cd12c4dd3245714654a427d9620f386ac592152f93442950d2fdf36715dfe63099a0d1a5f962868a93ecbf4366e809bb1713a1aa7f56d6e5c9525784d906b72be167d9a2d9)
(k 0x86b24e53640c6955890926dca6cb444469618b0d14b9f9ca51843da4a38b9bb474250f40890aa4b3bfc54c5d3b324af2e4649520fe812a6b64ba765c95f3f7c819d7258af4444bd7290a6c9fe489029b25c4aace7f85fc4517425ca9fa8da2fb))
(b 154
(k 0xff4650b14b7fc34f32cd0906386a12729b29d1b25ea127fa527e98a212c9444953944a9ca4c916bd3661ad1099c3516ad888b25b29dc140f2f386a0245d0b5153fa39fe8489da2c2bb64dd42e0a2173f3953745c27e7b8497a7d9670d1095b8b637a6e72a1a82b64ff758572344f22c63222648fb3253f48cf24c87d98ca75ec341f7093c95e67a5a76a2a86a0a8090a48b65a2b9)
(b 131
(k 0x3cc349fafc63244b31174ed46d941521037a8db28e9ca919ba488c646b243ca1aff1174693b56d314fd151e543395b2919fe25aff464eb4fce55fb3c1632148d153fe1abd)
(k 0x8895290af505324cf2442a57eff2cc3fe7e4595253be4d90216331d1199fab2a93e4796a86ccfc71415213ad9e2027933d3f2cd92728223239f9db1d3e5055885fcfd17394eb22cb588b45e9666a4672aa5fe6508b3fceb1471743cd935696829ba1ff23729f2571629094e2792a3c889484b31e5924c4a36785067f0d3650f6a89bc5cd982845c3ca098b3f3556948539435fe81))))))
(b 136
(b 177
(k 0x17260bbd0d2a4bd43d1107397ac188986f93accf13b5f9c66795a61847ac4575b99a65848cecb32dd82304b12fcb3234cb0b74694666c6552f71ce4448d5cd3199a32232c145676659f2235195151532eb7050a3489865b862a2d625686097ee32c4ef59853c8c8b204e53ad7a6785bc44c1334eb1833f22c0aa8f5b94e669d635ca552fb)
(b 117
(k 0x21305534e738c949ce99bdceb3942ce223394e8c93a059a65df114351938c4fe2aa930c29d7e7591529cd63eaf5f6252f713f3594aef30e13233cc27f257b9c68ca0a2f427e6988a1a46922a94f4a530dcef9)
(k 0x3aca89d693a1f0d3bd051722530f2e4a92f61a8285ebed0543dd64f013d529b869e293d9c5e94e75af6909e2222f95c9da5494666a2c0b747bb61a3ad11474ef455192e5099182e58b11425f33f08aa1cf128df6196f128e125c9e63c61ee5)))
(b 148
(b 177
(b 160
(k 0x2a4bf444cb3dccf0bf889fe40a7e459a26599a67ac40e2d167a428c9fe54a7eb904856359889fe304952a652c3129444ff589525c860d6e7e12ab1a59d6bd)
(k 0x4a56eb105ba3d626594eba85b6969dab30f5f9829f99af74f4b917a71854a9cb98899ef93ac1cd6291861ca4e35cc609965c97e61a8a13944d8d45589d733446f67c8b72c4c31115897e619433332c6096e61ca446b8e9630cbd2e4b703352b045b652cb3aeb6ff0438aeb7344c3a1861a22d1334b70b98e986a2a237b99866ae4c35cce34f4eb59511ad8b92dccd0a92e99a9e97a88b045cbae7705))
(b 117
(k 0x50bfcd138cbd12d4a70679cccf70b7444c37f9c6759ef4b0a52a4df2f60a7bcec4a5fe6a9c6759ee869df2311954a1a53a3a5c8aca3b493fd0d56d3b49c15542618c354c860a152c32449929c16552619424891aa52f622f9)
(b 137
(k 0x5f96f0505cbed467f93311a3392930d1e50d2c4a4c3479f73b5bc3ccb)
(k 0x2528aa227fc8d050eb9dc3c829fe7891d434ff3ae46094addfe7dd2cdd3ad3b26cf18793c2c49526cad062c86228c97a8ea6a8697e4baa42c46354ae4eb7cd9c14b4361ea73ad7e222f90e343e96999daff4ecf15eceb62857e67053c452dfe82a770f20a8894ef95ca2c4761a93a72b18e66893a6585899cb926cd14748723c977c9d73f))))
(b 154
(b 177
(k 0xbd284b34144a992b704e982670fc4f15c4a8fa7d9b28f5bb0ccf08d758cb8aa1a32e0ab9252848a3bfd0940a225999e0b730de30d3dd3a2dcfb3dd096585e99e4e8aa59d547fa846304aaf5f696a232947856eb333375154ee0ab1)
(k 0x5cc244e9964fc8b415114845bb653b32466b956216265c24f11096c9e3054ed73273047fa227582f4c651b44b7274eb86a2a09d64996b12e67e086a1d7a51992b10d188ae4b3728948793ecb7445fea49ca9d9aa86c54e3344f70555290a6593a5e96653c258323))
(b 160
(b 112
(k 0x19e06128c79bdc45a28ca8e609fe112ff444d130ccf8ac8d0504eda2d9519bab1a8678ad67f8c660867bad0d3fcc145c3c59d3f33da2484a73060a79be433dd68ea1e789827c8813a875b3d053153d3e4f145860c567e14b889860e33b6785fc44ae278a625a8cb32f41e5b2a7305a317)
(k 0x45e52bd3fc163295e966849fe79a1e350b17b932a0aa2549fe79984dd22e7f9e30508ea52a97b854b9517484b35ec548a847c34c9109689533f32c17f1168a7265b94246528497a54b0646828952a42c52a54cfc2229158b6454b05f22437b4ecf987911414ff10254b3cbf09ec8d1e7ccfc56d1e518e6c5a0ab19e27c982549ca12ab72a697291095897a60b462ec3))
(k 0x1e6c93c45ba8e468c249cc34c54133652798b124ea930e2aff15a58840d04612a5153356e5e91668923455daf716e769626c850b04b17c99a143153fcb12de2e2dde22a4ff2125c9e24f4bc21aa97c993672766a9f235ab69eb04446f6949da3fd2f788ff7cb648a9fe8c85fdecd14ed623fd969ec5d8705)))))),
(b 114
(b 91
(b 95
(k 0xf2378b7293c4ed088cde2a15315949da67bec11345858a17180c73f85d14a16789a37523949daff10d8583ca3481123ad9547394c04508dd2790a1e89a2a8c680886285293364f57cb67885bc6a5b26e730da3c9bc398b6711dc66159169024f1bc631dddb05)
(b 172
(k 0x165e2cd4b42329ceb35505033829e2408e677016768aa918dea59aa8f)
(k 0xff42c7f454388ee768ff05354590fb8ba267788f44e0a768fe7894f374043ecb23b8158b6218c637a3cc51f6770ccaa15cc5284773acd52095ea90553b8862589e2d8571bc52c56772bc5b2055239823eb6199bc199cc154563995c3adba919da4b0ae5b3880b9c489122658e6773c4112db38caa278968f318859dd052b495284ff29)))
(b 67
(k 0xd24746515435053c4436f67748c1aedb81a469b44c7f9e281a476f08f679b68aa266288db3c5b48cd71018bbbd03071c3646c5b795c01d971d92a77886a2b23628f148cdd3b9fc4a4ff4151b23901414cd6e82260aa93fd0d62833e0282bacb100758995371f0eb2af2340ef628a239dd0316c7fa0723b1867bad871bce306d23ac408eef0388627eef2da2536044cfddea2ca5052a5bb0b)
(b 75
(k 0x2347527426dfe38ac423d9a40ccf57d363b8de6c90c252713b99e5895a6c95c7f89bb8ccf819e23b8b66e89bc0e0a7f01f9ba268babe8d82ac0d1b199596e8b6a71360669b1fdba6ca070b)
(b 51
(k 0x438d23f9da8da9ccd142448ea3291c8d23c4dc65819da35c6511c6d2c4cf45a16918539a4cf43847214cf2842d08c119b65d1053b511437061fa46690476d84676a0a1f994fe19f0529d1542ce34343b4aa32b5cee4a4ef43423d9e539c6ff564f13ec2deeb5850db9abf052da6c6f)
(k 0x514468fe8696c48d453c87e47a1a3ba0a08977d14de9b3650308e2d93722caead871c344b08d052461196cfef105b469523b9e28187f46c5729d1642cd700737ac4e303cb74b68da9c0f265205b682832d444d414f1285de679fd3633)))))
(b 118
(b 186
(b 102
(k 0x6295ca10868298a50b440867b479362c8e2344573149b3eb3c1f58a678862b91e2cac43d8ee9d077828b6629427f1363b94a4e95a47852c05053ec591fcca93)
(b 105
(k 0xfa82ac4a11dc891c41e49149886859e66b99424602829129d)
(k 0x713ca4c9d1fc0fe49285e6389121fc77224d73c8931dcc74eab4cf04d379223f832a3c715190b28c9d1fd8a5086531c911f47107f62a5e18a968999e55284f607d3fa747124413d362b8fe1f4b26690d389e4488f627946258ae3f90d3895526122ef33c679e4712249528c971fc414fa2a9464b9223fa4c0fb8186b14c6136ef204ad0c4592547f0fea11c40ca794d8b238a4ce6b1)))
(b 162
(k 0xb1284da7f2141947d71962a90a571890a6c85b151b33ca158867ae446e7290ac41f6370522493af9543ce36c1a66858d144936499522372124d0d7187d67882a66ef47d1b42c311211f536cf52c32c654da4c1be16518c63fb1562790577189a44813d362ca4c4d2856226c26d1e508faa928cb967c5c0ca8dc7d628599eaf)
(b 166
(k 0x292ace0cf311214e29a9e6b9284df2741f4a1638fe8899e0fb0d1b26fa4cc53cd210e29ca8a90b3cf2141319be8f3153ab10b16f93a798e2a4a165099eaf18a47a423e82bcca9b1f5622c93524cc571862a2697abe790c649c5caf3882aa4c7b1fd42a9)
(k 0x2671138c0fee354d2f3554144471569de29aef0ad23cf24ec8471444af35562f313f589c6a2a92969be5080d29b274731c47f5892b0d2e5de6c9530b33c25b17549e698a721395cb44cf07990951548e24aac4f388bec489a26b8912848935e22778ef4e888aa59f011515899e0f386ac5de9c9aa13a548fe58c34fb33dc703))))
(b 112
(b 126
(k 0x8fbfc7140c88a168083ec6d0345c8daa28f98d0b24dfeeb07f77882588a31fcb107658a36631ec933e8af91c6315d1b24ce3050792563653926548f63787faa4ef3b818e36ff42cfb1fd112a5013e857e36ff1673bcfb054550b404e2d1)
(b 162
(k 0x82cc5a253c6d0347d16a124c8f8a71f4a145caf82aa424d5253849aa5a279a16890239126d1c516578869f67d1a495284aa4883e9bd0d24d5246c388fa6f51419606ef0ca9307d82c34f2b1)
(k 0x133076b663efb5894e509226bc450140d0b3cc0916bc0e2242903799aaef022cfab11fc7729c1fd16a107d4b5624c99a8da9222c4329cd124d426a9e6222be7d10d1d9126294e49ac53b04945ab224d033ca36a12bde635cc51dc22c828914949aba3f9166b866711f40fac511cde53ac4475266ba855305)))
(b 117
(k 0xfe9322c5b1ce0aa12748b8d294a2223c594893a0ef98ca4525263fbfc389363fc44f2e307f50840e226d2141427f7f9f6869e5c66b93aad0f24891a4d89b38d322067322c5b5089b6aa9c68823c9b6d98b033ec1fd8af1344a17184e98c8f29ca1086538b69b8284a4b299a7e68bfcf1445010789bd1e4d84d96c711fd430535526a9)
(b 124
k0
(b 134
k0
(b 119
(b 102
(k 0x49bec8c9f689a0685942cf3c44ea528aa22858a315c5b18e06e3112204795891610b2ad35c6af99e57825e9b1f688859e55f4cc631fd1d94bfc295623f92640942207754cc7f47c0cb6f2b94e68a3e409271d374a1525161370b3455e24c634e8971fd0b4dcdd9d8a2c75494de5305)
(k 0xd1079cfe1a50b8cd722493274345fe4148d2559e799be8693aaf29c3f879a6d1d828da4e871bcc578243952a994f245c44544f3504f2639be94c161a03fc0d46550f631abc9308147c8e8b1118fa0a28a6f26c7f859e5feb1))
(k 0x2a5f67f90250b8cf326447ce34350334826e42fb67a166d942788a94840da9b268b222e6f204facf1948911e408f63fa85fe26c0f29b67879509be3da944b6270d47c67912348ca0c75b28d1e19e3523c494bd3604f3ca6c8b1fd426f25e0a15188c34cd1cc8699a63284329fc13c6f99a160d4fe66a6ddeb1))))))))⟩,
⟨(b 171
(b 97
(b 187
(k 0x345a913503225450915597a99a9329)
(b 205
(k 0x679bc1f58637d423a8ee389126720c1a31b98a4e929e452c8368956af08f88a32bd03aa0ece44a427799e524e333cef30e9729)
(k 0xd158d1b3bd254342f50655ccd170e3226622252e868b60bd4498c8f20d5667cfc3b81e4c5032247733d254a4aaa09de38d293bd0d464e21d668c64285296897b312ad0d46d2c2864eb19561568f8d9d667830526832acb733d0d9f849913674950d554c32e265986559be57cc6975b)))
(b 187
(k 0x24cab25caf0eadf43c55c0c24cf225d3350875244c357afc448bb43cab4858630e921234d2f4ad2adc729)
(b 217
(k 0x2940f2a16c9725bae6932b43055a5c96e52d2953c3f46c4f37d0350a0cd32ecb10a56199e5e9a65d96e2dc913656204e951dc4b3640874b6ca366f50a3c4a9825c8c658a5c499f2b4a223b827a0c633646712c271dd1e62a4e44837a54a12343e9428323c976892d444913dcef75abc0ae8317c8f30d2a50833ac5035c8b760847ac4e320cd111b5ca528930cc6ab)
(b 205
(k 0xf915615641ae55e6989e7c8e65d8632acd347cfc252a141b1e4795a770a1419564694ac1)
(k 0x2ae2f472633f041cb5b286a8a90a0694a36262d9939a655858d1e8d9bd730c392a5a75a4f4b34c4c57a50a4e6791275a0e2e4c5972ad0d09c23cab98dfc2ae62d39fd6c31f4587896c3e0692ade6fa1a7ba428da5248429a9387a84834a4bd2bcb16c8d13acab3044b6337f32c47921559264b8ef970f94ab4e7e23c9332c8313144ab52133c399062b9b215cee479a6b70d990ac698847d2e8a8db0e2f43)))))
(b 179
(b 126
(k 0x11eaf25c12d165ba8c4689628636906234644f2e96e588ea1ca84c30b73995e0a1d5472a12dd25514ba11a6b2bca302ea851eb721c579882aa8c9721d869502f15ce65c92e578ce08e8f08e5712c673b48345a9412b6f2de3a52ab64dd2b15cb716fad96f317598652d4f4ac254ba529873705d5097a238476194b5b4780d74b46cc476cac199da318e36725d4f30da29f)
(b 131
(k 0x9f0692dd86568f250d63210891bd165b8f2b9088c346f244950953792e4489693d9d629893eaf0b7a7cb71e51753e6216f45a2f3143d2960cc3958ab23c7321c21dda2585d572ed244de8b25e86117715449f0e479076c75164f9b2a79be1cc842ab0c0e24d1ac8522439b68459c4979595f1248b45d2d46cc6cea1)
(b 146
(k 0x1b6971e4a32f420ece3596e3ca840f257528d6589565b97ad30c6b3abc15db6528d216747ccd423595e8b02f51e896d9223c96e16735a3cb75095e9f)
(k 0xad34ca52bca11ac2265a50a4288848a25115ccccc3111a39ee61861ca5111e542bf22e9ba426d9068797e578a1b6d2102adb34b5095e90d6c50a623c9ee909876714a2e8c6d394adc22d1257ace3483ed726f909ee1129f6192b0889751e8c95695d9c44d0c27cd6959562b68f5bcc4cb30d42f3))))
(b 187
(b 131
(k 0x2529f67c5ce32b491444c33b42be2e889da4b98624c8b12ced30d42bf0545da8b58c34df)
(b 126
(k 0x14594c5d0f1453a9c694a3a43e224a53e76a3496a22499da618e62ba3205c0dec3998aea34a4bb2be1ebf088ccd1e589722b94a07747c3d6f3ad5b15d46475174a45b1e4c511d3f03)
(k 0x1e545254c343d21079458ea48a1e117036450f88a4261ccc1870f23d1158926a890f50a42f312da3a3287aa29989524cb9889190f949a628791e79c452950824c7787a8c99a22a12bd86bf0578694249858afc4ce0646a1a49e462261821a842991e9387a42e3)))
(b 191
(b 177
(k 0x5868b4b4c4c333d5f2ecef037cc542568b6519064c4b155898a353f5b0ab6197e06761a24735899e4187721c8315c8f5bd0c11130eb2bf5097a429126d9720aeb95647336d624fa421d69f445494b59f37)
(k 0x12d4745f88b0cf673066e3bc452111158c34c30e32fe6277a1a949e662972678e303998912a13145cac45b91e9bb3e3b0320631f0365d4757cee2074b6c9766081170398a84b12aca33dc46542d943553a7871a2ccf09328db22fce345d2cc536e6f0f))
(b 159
(k 0x49917170939ba527b91150afd2730c4a68e0af94beca1444c38b88cb143b23d5b20e6ecf050cb66e87a8694a428eb8c2fe5a7192d49d624654290a22619ee56a1ad1)
(b 199
(k 0x23d1d08f3cd1d589c6678284ce5ec750d5bc0d210b138d16499b2cb99e818ee142d91dd532f4af5b84c51657afd3754cd9a392d484ab08b5892271abcad0275f8378ef4d2bc8b6cadea168c3c30d7e0fba5ac6b1284ad039b4ef63bab6d4a4258d454e4b2bad1da5ade522fc23d6250ca42fd5e5581dc6691509736530e254ad41abe11f212bc6755d6da317)
(k 0x4755b0b78ea528c911466b70351c4c5c65ba52143294650d3ce9e142f3304a52543b28c4457e285c667a2d532f66f0f21a4dd868c9f60c34fcdd4543d194e51d679254356f18650a5a8c93e90a4e86d6da209f6796e48cdd0d4951906b4f96296922619125f8b1285a2515032fcf74756f67055adc896c906969d67d875c950d3bd2a28493224cf344ee2aacf344c34fd6e5317))))))),
(b 99
(b 154
(k 0xadbed050b12ca6aa7a0b094ac4ddf68a9629a88fc1d3b4554f52cd149e1280a0a7f3cc54d174b53583a0a4dcfb47d15414e7889e680a342a81573f41e12b14acd18f825b1158c4e0a8a9221536eac48d3ed2b79c344ae2248884c1d2d44d1167a0a52d0d44de70300bf5f4fdf6cf4162e9aa0226f1347d0d20de62470347c56c8396ac675a73170c391a3e7d9231dd0659cfe12e9)
(b 166
(k 0x9ec453b45cc33ed070154228330cb58d9e68688bbed534923e11783a23612b9862931b30dd22629bc5c2bab1b3e2f494b51f4e5f6469c446ce940d0679a3a54aae8f91a1d2f36191d8384759ea0c5d1f43cf3425f68110974a06a9a3a888e98ba0ea111b90822cfb1b5cd5356e229da3a46c7547cb347446e22548e25fbee2e4dd174760eb1)
(b 174
(k 0x11637b3c5783bad3d454d12348d9aa5483ed256940c8d1fd590b3a4a3a7167beca108b87841a72711f6918d91a50bcc0f30d1fe368791a81a2e1fc2acac8d4346b11a86c5d030fa2f92e568e2358fe379571b7da0eb1)
(k 0x2b2e93ec06b749e45540942f339ca909ece54983a428781d73941ba5072fd034c471849628a9ce4e44f6430f5251379881a2f512fd1b11d568fe5fda4475d68ba36a49c40fead58835d4d02418fa488a4c3dd7217db3c4f5498388fafd4d4547490a9ca2b1d5a53d08bc75034088ea9d6210238c5d3d43d15a4b3df69a966236cf0799cafc9329d0345612d5))))
(b 103
(b 134
(k 0x2c4f50bd445262a636a5bec43527093bc426d6ad96674911058c451644c24a107f538ea468c644af6370511b429624685eac4b3869de549d30b)
(b 106
(k 0x92fb2f51d42cd739c914253111f84a1a85922ef2cc1f68b24de65ea2e59a17052a40bf0d0ee1645a66ad85ec34a922da23f833cfc97424271fd03414f90677d9a317043799f623efb0338ce1af3389224142d4a719bcc5f14d152a91a54a2e3711)
(k 0x14248bcce92a427efb35d0ebd23a236951fc8b79a4659a1675a02c91ce1cebd244a13267a5487f2f4d12a4d246ca706121cbd8daa6d124ca9455f646c44b51425ea2a2841c4fba4942a92345091249af5ce5a993052464a9e6222912f48748d152551a48c95435152d50545d0b30dd2ef)))
(b 101
(b 83
(k 0xa11ce1168b9a5424491a4c96a8aa0f0508bb9d073ccfb30875c8ce73ed02cf055989317da0279b24e910345d0799a92298259dcfe48cb374bbc109a78cd434ed233ba367c9f6bd882a131b40d161d246c1440becef4262ed5)
(b 91
(k 0x1f6a912377ba4414d574a223ed528b2fc445f67987dc35d280888bed525fcac163117d97a74846c44fb3a4dd82a026491f3ec8d33ddf17)
(b 87
(k 0x12712c3f41d1321c45c66e907a2983fc44bd2a4cf3550319cac5dd0f259d2219ba0f37dc3d0d40d07058cb5e684a2e83c143cd623fa1e81864b3ca106743d3779ac4aa3ed531119c6c12e1e818fe959d240cdd43952d1)
(k 0x40d7a3fb444692b3f8665097e532a40cf91a16899d2771f71747da2242bd3bccf0a91fda311959aa8396c45dd25f8fe3bcbf83825e2279905446a6818cc3ed054448d2a46674c5c48d9e64a23078d8eb4450d524753bd1f0dd8fc5cad10d77c1e166b))))
(b 105
(b 91
(k 0x22295354b120abd1e51d04fcd6897d95a75aa43cd22829f68ea0284962bf17a1412c9f483485de989322c60a163092f5aa548c3cac6b25c85a0d3f3444fdf658c8e230d)
(b 67
(k 0x889866bc6c8d2d4a9354ef4140d6717da0a0ea85887454691141d093e41c5070548c244d64592e87bee36cf11f3e5aa82986469225aafc95844646bd33c9945c917d97e46a028296a11f5ea230d77952d1)
(k 0xfb4a9de6f264914444697e872a421d3b5899e199521e73347c2c60a7d90e362228691afb237053ad01424ef2a5a28b12212254ac4891c424466bf859f6264b122cbf2a5a221c9544c4b3cc972448b0f34a9223453f7da0a0cf7da26552a516338d9ac85a72649a23ca0a6196a489ae449aa08b35bcc2360a84a0e22c8d7da7acf35e360e2fb3ad0742d053450135d5283)))
(k 0x66b12a46335cbd11140d6252a0a50952d108fbed053cd0d589066b97e3182e6c93be06f31032465689c453b48c509630910377891c45f680a0abd68a1c435f61bcf52f5093ac4dd629e9528abee22809e603cc461a3fac4912ccf37797e0e77daa4f31fc852ccbd1337aa1e8b9526eac60a93)))))⟩⟩,
⟨⟨(b 103
(b 97
(k 0xaaa3e4785a9d4ef02aca4ba77a247f1d9ca538e7630fe1d8ce47d2c0c72943467a7ac6ad82d61ab7224ef9fa96dd04fcba551cc6d5a90a5495e11c8929d0d09891e7ea79fd7a83)
(b 197
(k 0xdd8ca6217cf3374b124c89a4a44a28f92f49386c449881cef6bb86ac6e32c61123b3f9271f023876bd3f8811525eb9ccb2e452d230d47cbeb70895d97a5b88e1d2869b4a92d4c71849110231952b72f82461ac918c952a4cb2ecb5023c34a539c61549eab72e55e16ae52a4319ea73af4f91122eae4fe83)
(b 177
(k 0x98e1d8319ace8349c19d2d1f58c20e8ea5aec296932dd7b2f88e262a14b5273bcfd41a3f5b)
(b 157
(k 0x48b2c2d4cea3942b1890a0e861134591adc1f69eb3a4a989431123c20e1a91854a0e8613146b24bda59432d)
(k 0x2ecb27b25a8f2dc4491e5386e578ce8337447ac67ca5a8f8fd4256314cbd2228f3e4dda7a1e0e9b1d25253f5554342a32386a9a8285eddcaf98a4a7cd1d0f07f86a62949224995e21b11479bb4fbd896ea57b4c4162fd1f4ce2f711479134f3755b16396c7c2c7772985b99c37418762f4c7479ba25b05434ef47e5327b398c929de24eef4b6526f9ee719470bda3a9e831273ea5b4b2d4dd8687d4b63ee5)))))
(b 97
(b 110
(k 0x1430b1ba4ea5b03b8fa9e7f52c1f4ce9fa3ea58cc225ea53886bd5054a4fe6789a9fd2747cf707f7799692a1a82a0f293a9ec27eb17a8363f81fcf729495273a9cc4360a74a7e8aa524499e434e9149bfa0a83ca51f3aa0c11e41d9cdd93a46252dd20c8fa7874c9d234d47f25ccf45ca4a731fb19313d5191d4525d2ef33c226da0eb6d1d9071f07f2deee94a6a8fc367e63)
(b 166
(k 0x2729686337ec686ab2a0aa31f514292dfbfad6b9a8a4e52d5f52917a969bb45ad82f4eab5d15295048ba525eba6cf270c9869426198e5e8bac24bd2bd2558e8a58c7f526534f)
(k 0xc30f539d0da7ab674a8a3a4754354512c7a9de8ca1a639faf42f51fada1a22ec34c4ef2948f31d1f1514fc513761a749de81a4858c34a53bcc9314358fa508bd47902c37a893a9e73294a72bc652a64b392e43596e282b74c52d03ecb48f58b0e1a50a420c66da6220a545529471324a129e520835ea4cb75488ac64e73d5eecb)))
(b 105
(b 67
(k 0x186f547c22232b25264a89724c955fbe4588fa4190a58c7d4b52746c148697e5492e4692610d48afc932dc9520efe0c392afcb9c34ef93b2c0a6b924e9fa3e972a57e4180eb7329a3e8388ebf2dd1ab5071a4d313bd7a64a224896a29ee349c779d44b2453f588a7a46f52a52956d270869a5eb3f2f5868f)
(b 91
(k 0xc92fcc314562deb110bf4fd524a994e50c3176fe93b2c9f82f18664952f52225f8889b5864f12ede8f)
(k 0x8f32cda4a81d466952250512c8f588a7224951c5726b089395866494a0cca549c8950d524a90d3e4cb5ca0c5391e508a95ec53d52f530d2741d1f298a90ed2741cf5226927b88fafcc9088afca6f541c893dc0bd6e0d91e1d821a34a5888a544aa42d5495f852e22b5869dee5b794948d4759d054e52d41c28307b3a8f1f50c5f96a44cff167b)))
(b 101
(b 112
(k 0xea5bd148350c8287a3a8965a8509ee3ea1afc0f2b52a5065bc34508ea5ba3ee9)
(k 0x1ed52f9129a7a8e8ba623163e748771ee4e81083be632778a943c8f1cc2f6724294a80a04ef152cba4824d52f932e4a511d2549963d887a4e969dd1f41d1a17f274853920cbd4a51f2b70740c142dcbf409624a9967c97a16e73286a4a9693a3e818b8f6040cc61e82afc56e0a3dadcc73bb9c445052ed924096e6587ba0a812c4e54457e0639668282afcf73a57a107409cd1f0ee7b48d6a75))
(b 111
(k 0x4fc6b658c687a3e952248d0c57a8fa52cbe9fa4cb507b5f97a8ba5210594926748ba349dce6174751b56a404e91e4e745c2d66b2940a848f9ce678671ecf51237a8e67f4fd17409720791fa52879cc338f294a050926a3aa4ab53ba94205262b8a1c3c813b83318c931ce92a0b290ae4096b4d3c82d4c68d2e481086a34c67732c4a60a40a0c330812fa4d7aa9)
(k 0x1314097282afc2fc66a18f6a908b99c572447f58861a0456e4a25b6f7aa7ef90a1a3c151f54a4c23dd277a1a82a2292a3ea198a20a8d30c8131440a4a5c9ce828a1b9d1943505495f27b548b51cce7494c514c8f3a452525a785a9d4e9b391f839ce152e72e4b59f9ed4abb)))))),
(b 160
(b 114
(k 0x8de34ea836091b559d68e92657bf49f0950e29f8d89eabc9f1d4ab4561a81adc8d895c0d1b4b5154753d47d3ecf12640912369221c48d4591e08eb92dc44e3afd40d2ab123a589262871d384935c9ea7590d474eb4bc5ca3a9ea628aa428dc5d562430343458d1b455211d8b93588ea152141c5d3ee9)
(b 156
(k 0x2149928926869564f98f3904ace5b283a6260895b651341e9255835926ad264c3908a4ab475264af5a446ce4c33e61a910b4c1e3a0ef4944d1d4dd314ad1b86a12126a39c84ca8c4761a5b9d249956a4ab4cf90a048f90eb39fa3f5134bd2b4dd162bd0d204cf235034de0e498931b48154c5063e97c34e94ddea043ce597554caaf2448f22db2b1)
(b 126
(k 0x133175045309f908da11798a65d69112bafa8289a4a87a7a8da9a5f9f284a041d53e4697e298da40cf92048d27d731908d5c9167a91eb1098a8caf5c851ae4a541cbf4083a53fc5ac29ba06b98c8a341d631d0b95f88d2bdf27593e1324f96252c6c40afe3a748712448f3a48d0e29f03bae5465297e4fa062f49)
(b 168
(k 0x12b0d30ce4b10c1a8e728b9265bafc10286da63a8784ad64815f83ec348146cf512e578da9558c7c46e3a27f1d3061a7a97efd)
(k 0x2931714944e2ee947c5666255a06fd4842b28940a929c82e5d29c97e8aad2aca24292e95c9fa8c9195f9c44f56e4997e81428ab0725f93263ce4ad1d2759fb1930c74b126e52d132e56e8c886c7c55c6d034edfa292b930d0d294c707a9dd4a499b291475195f84fdb24597e87abc1b31d8f9ea869f28ba424aa267e9b56311)))))
(b 148
(b 156
(k 0x11544cf94450b48413160a570b509628a95e948a7adc6f22290a529ea76930b190a734387b6408f6fa85312bcb1859569ca261b2938786ca6e61ac4ad4c44991a98a84ab88bd40d26b2fca32dcc32ad224c84a927112b4d930cb708f195226196eaf5893f0d)
(b 165
(k 0x9128cb9224a12b488a2a369424aa1648a52b1304eb27c27e3a1232d2e61a262a175ba42726927e1a50a1e28489c3c850a15e96242c75b2061429431d5c83ca52a12e48527d8214b98a85d6b7262aaa3a464e956d3e8a8712f4b15c84457a9f2449924a96aaa8ea865b85952b29475332146d98a85d6cf)
(k 0x28ead4565edf33c90a32244af2852b2c5bea0847b657a55c2c5889109195abcb95f9425e824d224bafc4596252cdd9e0b147a44971e443d1e759be7090686abcab2f61689c4494848b050d294b947537498445230d22ab958821eaf7ac44b95f90a12a9122cf546513434791178a9d686af5d223a87bad192e4525064a9632145412b373895e589725f848a554b1167be4b7)))
(b 157
(b 156
(k 0x42db231c8539425592164684ed4b88a2685a35424babe5795684cc4bf26240a920f996d25114c54284a1e55b0c43e5ab3887a6e9388a0e898972ad3d2be3e1494b9b5864092d41c5a91a96a83114851544d3757e6284ac418721018a2c7956d251f4e5028887cc7d114c422caf6365e8f9f289da50f10f569d65f95e499f3490d24cce5221034722c31be447cc70f057b7d233909190a2297a2661a3d630d)
(b 168
(k 0x49a3e989be86c2cc320441e1a61bf41d4956f839b0d1f2b5312d51186966b133c103194b96649a221c55e4a911036d663286a5c952cd62bf)
(k 0x17252a1ab36c98e5ec2c8c824e3290ace1698a1a63ba42631146a424cb3c22e8186892a950d4c6228fa2a2971103bc6566469865094a479024bc2d5f4dc4365aa0a32afc552614b92bacab454fd131a3a329cc35d21153892240a94b32d57e2330b0fd4594a2bcfd4a94236927112044c65e70a2257c97a3a2e8981a51e9125c932bc959cc3562df)))
(k 0x13746c451d4f42a93329095508ea599725ec0d9e8ca1a49bacf91721314cc0d3d4659e49a2a61a1a117072e5622e5035fc245aa3a8193e9ca528c8992e493294186430d33c12325a0a525291f3e51d45e1a23b1f4a4a54d632fd27c33e3a5caaa94921474b34a64a4b61b03759b28a8509b298c2d1544ca0a2630af258a7294830c84932c63e2052142cf91a4b11f313a4c35e6e9))))⟩,
⟨(b 165
(b 131
(k 0x96bfc08988a2ca17fae4cb2d4f3088cb4aa44a6a5aa44e321529090a2d294782a25558a2ca13ac954a491889c6c72748689fc64a5a7f211f5f6488911d55d4f422d8e58c36222a2ff5a5311bd3f48c22712b7a0a90a1e5abd0a13f8fa10e895e90a6393a15d2a4d91e9495b2753f48c4b57a4ea1db2c3)
(b 191
(k 0xbd514b93cc1cd62910b1649766392228d724aa5214ec72452145c445ea2e40890cf50d534f34b59273b8c08d62398a6518c93f936274f32e50e47b0c3fce6759165cb3408e8b1fc86398bd1c65897a4493a479172f54e434382390c5721c5b0ec23096af6de9ba9c6618e48a3cf31fc30f36bfb2e6cac6232e45896a799664e91d469f)
(b 171
(k 0x186b9a226694c53622409c6618738cd2748c30dcf3f4f93a9b01fcfe22b9829936c12e5863fd9a0e79fd9c2f5ce4e90c7348d3f63)
(b 101
(k 0x13e3356c4b5825eab63ed2cbb08979a22b1863b24c1718764d8416c68748d5f49c0fef32a8da4293a5ea4647d2d3e2590c2c8b12ccc72f5f69ea0a12ad7888c9305c653)
(k 0x186f348d1145c4aa227d99a71a6c242bb799ae0fac97199b4b06d4157a63a2e1c66f4b48727d3a4289d38d2d79dbc444c3334305ce6392a91dbca60e7b7c5d1935d233cec617a435bca356c19ae6b7ab6f3274255823e93e45b8e965713f56d6f1cd3632eb9c64a348d2927d05b186f5cc9f2422ca224f9b22f91e431ce967f)))))
(b 171
(b 186
(k 0x2af3547cabace4b9458f91f31d572d5112edd66698c6396218eeb2c4b52ee3e31d9a71a04b31125daae71a2213a9138d8e6581bd369d0c69a8e69161a5448898a25ba3f9574fd31515362ae9d334b3165111674d94e2f8de49a447fb1b04618fe4e9824a9231cec1a6a39b0d1723ccd0e631b052210d660fe8929c1cd02448de31a6c8f5e8a098c5b154731fc28a7d19ac6abd549fc8d8e9f)
(k 0x5ab1c589e663b0ccd0c34fa44e347c4f91a79a3eaf18e8f9d66093e4a8e5255869d09fc691a9a9028f9ce5d91e0cb729829120a2d86bbacc647a7d36bd048955e64f8fe63a2e27d7a302a2ab2952eca6a82ac9ce7d4e8b32bcc7669594d527304b3334d5245177185ea9a15e5eb9eb33f4cc9fa8e162970912c4dae7a6c9e22167a6cfd17344bd14c59ce7a697ab9c9e3f0d))
(b 172
(b 181
(k 0x15351d2d25ac0d6c5465279a225edbc51e22c0a4694cfc45d8ea89e6162c74469a598b7b1cb39487d5ed2c4cd4b355e745116b793aba99aa283fb7551a582bea2ff31d292cc9d1a5a5bccdd9fa5a5ed64063ad69add39c22e233f355e603fdd6974d45505585354e52d5a4459926397b51355ff27)
(k 0x18158cfd2194bed450c727e3eaf5f6d127419b158284cdfeb138e4e53a969686ac55f7173cc445334dd5f4be0a68a46a6a2a4e505948afa7efb05e4e9a24989f47b0c3467e9baa2a5a6694c45e713))
(b 162
(k 0x7daaf291455e96327cfb30e5296c551105526d62539158284fac4a74c4fb94c5cf315e5e8d1455a13cd3322a828c23a9e69b1fd4ba99262c668c05213cd3f3ee531f)
(k 0x4a643233cc72848aecc794a465997b1314d91aa68f8648aa5992257a273f6c91617ae531cd930653110b3a898e5e9866aa5aa5c5c6397a8b9e62751f2f4f34d830d318fa2b232cc98bcd416c85ac8cfb30481334c34c4275b25998e5ac7d2194c044b5b28897a4da5e899213acdd61d4194abe9b899c451f0434fa6c712cc4d62b37073b1d3f2902ee6a9d355868ab662f05))))),
⟨(b 137
(b 91
(k 0x1da508de9d10f5ba3e3792b76a16f30f20586693a3edf044ef73949d2d43cf245ac61171343cf31966657a1711)
(b 105
(k 0x176871ec8f088d3e36a1a164b43c2760ea7a4e4590e236ab4ce230d1bea50559f53a8897a468f644b0c225e66f879a648722c9d5d87d0b4c45e66d1246118c9d5597b1f)
(b 98
(k 0xd65b99c871ecdf2ac611b40ab1f79abe8ba8c4c4274790e047baa5ef34084451ef337cde529e428e0e7696e559863d8ce47a744e5e66f86fb6c11e3e37bcca54760e2366f4cd13889da8b)
(k 0x869f6769168f0c373a3a9d1b4ab07547af42750e1ac79444752f4670aa5ea228ea266f93ab74794a1bf1347c9ba3e4dc4b47c6f888f376cbd166928c22c922ac6728dbe8b8a363896a3cdf31cf20d68b41c714b48f2dc4b5164391e594eb6c28d32439568e97ab9))))
(b 112
(b 156
(k 0x8d2ed2e1b46317c472aca128c553a6ea98a1a4908d7a87aa246b7d8869f56e1692ac6c47d2e98afd0d83ce496a36959261555760f3147c7d256935f88dad46b154692ea459f61b11059284963ea1a35834912491f4595f9c2499d299)
(k 0x1554b57e4de3a81a8a7da7a17e8ba4d1b235ce0fa8b2349325cb58685a62ea4afc2847d17e2e07d9ce061ae74b4f3110995fa3a9ca5a8da4246cbf484f512e5ba3e5aa5b0d6ac243ed3d3a8459f63a49a5a234932ed214adcecf36c08f0d519d20f69920489284e249acc2130d5596696a3a08b7daac46a4d1262932bd))
(b 157
(b 82
(k 0x5a64a9eb3cc7167410b77ba1aa49b612e47ced2f2fdf70911a7d8e25e96e7bc745f90d2fe72435aaf325e8ba568f88724c8f9d98a56c970935fa1ac34ecb709731d868f9992f4dc23b4150a5d194ee0edf)
(k 0x469ec285be0a91a9718c731ac870849e6bf2852d4b956c3061a5d6b0d033b5814d2ebf3a4be9ea1a7d9a2932be2fcc519c6b4cd263aa0e11d7b9e73b41c83b7dc21be8f41d0f25d215283691a238fa2abcc753ec631c40b2a123a2262b7e3e4dd1d47d4145cf94b5094461a8b))
(b 87
(b 172
(b 167
(k 0x2e6fd06b47ede1ad0fb9a3695af72f169349a662cdc5dcfa6a97e62d4c62a569bd1c11eee5a97e5d9fb5f)
(b 174
(k 0x5bef72b45c95c9c6b47d47514fd2d2bbadea794f7ea125dd134266f1b03c954d311d1e5d8c25a9aa208da4691711c53e12b99a6551a4fa109ae9156f585691e493388baaa3374b541306baa5e898d2369fa49da4b333)
(k 0x31c9d4a4bd06b84a3a948e28b87d565293ccea18b413cd692cc7ca0a3a5e9f247656a9869a3c7d1ade6ed3543e89ba068f3f5271f5be76a8e1f41a51e3ea74992fc712346d0fabd8e91b2bec7ccd5947d372ee818e297d0e12e3)))
(k 0x47de6974dd110be5d8d63e94a631c26da3e9b9c412cbe0d93710e665d9317e9293cc92ac31d1c4bd8f8638aa6da84d68d18e1a731284c5799026a94abf05f50825a842fc5550a0475aaa5611c7d528378d6a170879aeea2afca536d5d455194763edf))
(k 0x6f9f4b717e03d24acc0ab5523a74554aa796f8f6a12248d294314a19babe13adb3cc3ccdb4f51d509fadf354de76a8cbb079a25a6389b623a3a47d2937dfa679aa23a5f954711292a93a3ca3a2f867274554655f29b7d4297))))),
(b 148
(b 114
(k 0x26654a56949bb113d5195142971718d2b1654db024e8fea5ab263bae5229f112924dd454b86bbc3ae2291a526e956a5896aa2e386a330346c1bb459aa528d9334052728456e8aa0c6d738b863d04a94cd3540d2d4f41e6b3292d62091249aaa2a865156529798f45758a766d870e323c71545272ddce1b05)
(k 0x994e942ef38ca92b446e42269429499e8190d77ac424ca1485454a55225ea940ca171891284794346b26d03515dec12bc206b188822e83549627122488a85038281ad630d33d4577ae4cb0f388a06718a09c658ab250c5d114b60a8090377847942a2a0aa93cc5c66282aaaa0c6d010fe4493adf3be4207d54c14c72449d2c51333cc14ac53cfe55a929a982ef40e52c3))
(b 120
(b 154
(k 0xab2f4296235a8d6558771ad7a7f254a514f52cf6469064c8e6558b54854957501254a531ca49a9d694a8683a5629f2158d514aceb9189ac4d3d4c69703135a5942358b9c9c6b8ba56918a2c7d01031ad6924cca455652abc15d6e929e47a46a58d6246b52ad33344bd1ac9d094ad5d34b758831f4472f46b44494a2e5ed26a30d)
(k 0x277114a49ebaccf424869629891b244c9524a121ab19091b67a12f3242254f340d86958ea4694a83a4ae3050acdd6588a11accf8b875a84cf9493a7190d5e8b33cd0d1529ea02428855e8ea86bae8205550bad1333e5a17b2938d17484f30eb55a2e358c65e8b65ac6ca4c361305))
(b 106
(k 0xa140d072bc93424b535c4357a64a0ee3086c257a8e9bf0533cb90ab44cf5618791fd72499961547329ca125c8f11c1992e99a5aa2a36227216e9ac9364bcc3d5365e99281a565c94b4add24152194a2e23e4b8eca748c9311c9b23c44666979ac2ac6b8fd2e1aef)
(b 183
(b 154
(k 0x795c9366195709444af0af4a936cf0897592a3591abd06ba5a4293841bad352f46babba427abd9099e59c0c0eaeb485355a956292b3296499367918cab4d46b6081e4234dd24ab1d4a7aae93aa29098d7b290b94895e4e8a59e4995983cd25114a49d5a823f513ca4c53e66a59acb518d7b0d)
(k 0x149909eb0941d0d40c5e95b2f4ab44cc381a4ae34442b31152d2f4f59224b2967a428488cc24b92ac9099e8198c933d57aeb))
(b 176
(k 0x33c0af35bcc9d33d098ca22809aec3435292a4559e667966e309a96612479425999e6e8792ccdd33cab94a1aef)
(k 0x632e49990af4d70cf3264288a1af322261a125eb8cdf1925e97267963284dd6196684bbc404f361982779522930132cd74150d236f35a879c14ef5c88535ce34342aa97015e81432161bcd11435092126e9825595e5cbbcdf4a864b8c99414ad33ccb1012bcdf90a2e839eac32a4509e677ae4297038ea1a949d28490d4854b809ba11fa2d8d3b4cc4aa7b4b77af4d731))))))⟩⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker1 : ((((ClosedState 279 (0x2000a304000000000000000000000000000000, 0x40000000000000000000000000000400400c0000080000000000000000000000000000) ∧
ClosedState 279 (0x22008300000002000000000000000000000000, 0x40000000000000000000000000080000400c2800080000000000000000000000000000)) ∧
(ClosedState 279 (0x400a0008300080000000000000000000000000000, 0x40000000000000000000000000000000400c0000000000000000000000000000000000) ∧
ClosedState 279 (0x2020008300000400000000000000000000000000, 0x40000000000000000000000000000000c20c2000080080080000000000000000000000))) ∧
((ClosedState 279 (0x4020008300080000000000000000000000000000, 0x40000000000000000000000000004404400c0000000000000000000000000000000000) ∧
ClosedState 279 (0xa0008300010000000000000000000000000000, 0x40000000000000000000000000000000420c2000080082000000000000000000000000)) ∧
(ClosedState 279 (0x30008300000080000000000000000000000000, 0x40000000000000000000000800000024c20c2000080000000000000000000000000000) ∧
ClosedState 279 (0x2000a300000002000000000000000000000000, 0x40000000000000000000000000000421480c0004090040000000000000000000000000)))) ∧
(((ClosedState 279 (0x40020008300080000000000000000000000000000, 0x40000000000000000000000000004020d00c0000000000000000000000000000000000) ∧
ClosedState 279 (0xa0008300400002000000000000000000000000, 0x40000000000000000000000000000000420c2000090080000000000000000000000000)) ∧
(ClosedState 279 (0x2000a300000000000000000000000000000000, 0x40000000000000000000000000000421480c0004090042000000000000000000000000) ∧
ClosedState 279 (0x22008300200000000000000000000000000000, 0x40000000000000000000000000000000400c2000080002000000000000000000000000))) ∧
((ClosedState 279 (0x2800a300000000000000000000000000000000, 0x40000000000000000000000000000401400c0004090040000000000000000000000000) ∧
ClosedState 279 (0x4a0008300000080000000000000000000000000, 0x40000000000000000000000000000400420c2000080000000000000000000000000000)) ∧
(ClosedState 279 (0x42020008300080000000000000000000000000000, 0x40000000000000000000000000004000c00c0000000000000000000000000000000000) ∧
(ClosedState 279 (0x202000a300000000000000000000000000000000, 0x40000000000000000000000000000401480c0004090040000000000000000000000000) ∧
ClosedState 279 (0x2000a300010000000000000000000000000000, 0x40000000000000000000000000000400400c0004080040000000000000000000000000)))))) :=
⟨⟨⟨⟨(b 158
(b 106
(b 180
(k 0x2ce9da131b13f5194f1324c31acb0b4343f6269ba7a98a0aed13a43465264e144d529e91a36ae2a0a0a40a62e302167f4e9ad3e4783fc2d1b21d563c5161fa5f1acf333c6d498869fc87226812346d51ab413f7ec4eaa7093f2bd4d1948d869eb11)
(b 156
(k 0x5264f0542d1103ec16927295b3f53b0d6e594a660e743384fd90847d553d4867f13085dc70227f131a6da7e94688c6428e2685a82879e29992f44d3713e51c9d333e9555352150d3d505fa06b4f9570b3e56d22c633c447a8e7f0d)
(k 0x1fac72a4cf18618f133a92b294145558e7c96a67c44222c72564aa4a6282836db53155d494ec898f294a7ced65c2446d0b1e513949ca988fa309da3687d1e47523c61888ef43d6d06556ad5054c6133d042d3f4928c613e58e5498628a9d1e49f07956d24ed849c6216ab1f4a918ef9194a318442cf299946b5386230d)))
(b 113
(b 118
(k 0x48bcc85105429e648a8c9510aa90899ad4643a364791742d1b418f342d054a5253989fc4d1b3945aa6277c2cc69d)
(k 0xfb2447525482a74549224e8bd27443632913cceaab24a87a1682a027d8274de85254ef3ed018b8ef888274dee329d118e848bf50b38d1d2761a8d0759d9c685a128892a7d89aaf491254852767a0d66f8e8246cf19415e6990406527994719435228286320d0947495245134c4a39d9194351d44d0f424ef4144fe329891d869e69d718552449526446e52849ca8ea9df681))
(b 99
(k 0x7ea0a63aa49d204489f65591aad3bc1ad328993a869de82abc2130544d294093a3184ec753255ad42156a9490d2b485255015353a4890f79a22c3)
(b 105
(k 0x3abbcfb46ccb44c8ba32869de99a2665a1cc304ea1e364985b50f1b24cd608da3df687679e60eb0d13aef2ac5d30d1985cfd0508da1d4e2147925526488c332c42d964c9ac954ecc482841c2d051ec874e91667886a751d4c4fb494f53e4ef3591d1650532cf943c0e4be158c67d04fb2cf585a227c9ad26f1)
(b 103
(k 0x1ce9aa5c5d1321a7da7e98c6d05394950a5c35d2859e611186a35013bc993cc955388ea653a10f53c95114d4f342c889d27984eab53f859f70d414eac7)
(b 101
(k 0x434fb8ba26478659f64b8d8fb23cef4351b4aa0abd16a4e952059658ba87244790d67ea168d906990fb7e9068d8ed3ecd6815ecc443506399ca759de07586c2d51164eb20b1b4f83925475214f34c847a0d1ac7)
(k 0x21a931e49508121cf13ccd63c92a26293475faad31ceb20a61818655474d663a74f332c935699e475312370d264ef08da3cef43b3cf122684a1ae932c474999887577a324086b65c2c8d8d68581ae635178927055e91b18e8695284ba484a16828f286a743ab3d6a9f)))))))
(b 156
(b 172
(b 155
(k 0x20e24f4b4ae22719f5194a54130cb09294ad865994988a6e5ccfc1acb95793a4456751)
(b 99
(k 0x13f54cdd415373f487a0abd8f2888c321245aa69fc7d4dc59d333222619fa878fe13f8f9c5215590f4b23aa098697aa6a5a7e3ca9a1e51d888ed30d1182c4c2265c9e69a2c98644c6321c7f9fa0b2b)
(b 106
(k 0xd69f44ca72ac4bf163ea27113a4748e347cc318c8fba6d6888ab3d4c3a5a4ca2a929cab23c8791f4931fc8f4fe4206347abc733e4931fe2211f1127d1f41c6322231a3a499568fcfe830b089b0e792557530c9d21e9a479762c294b0c3bcb234d04ab045db486398c7210c6498fe0aa491fc7d4592f119fa0b2b)
(k 0x12b254a70c6af24cab0636584593ec521d5a498473156655852d0e6b24c0b9359550631a56499e55f3f08f2cd3e13b211652b29648c455682b1c30d2a156b91032b1ccc3488ef1e52141423e5685b0d3abb))))
(b 151
(k 0x28cbb30c558c32e5471f1a4c727e27ea332cf93ac838f93ebdab6979ea78c249595639a3e4f9c26192b51c4c29b4190855c85094adde65aaa09f3f926b1244a73c6330b05cc4d4613f136398642cc313b93a1699a567891342cd642c6b96a7d624852d4dd334ad7705)
(b 186
(b 67
(k 0x1e4ba44bec1acab40c147898e55a0a5182eb1f4ec14fb174af5da6423e51db4ad254aa4c92e7d9224f872a5689a750523d5ec332c30d2b879f2838d64ac6b89a7e7e94924d3f56d63127a4a1e9fcec0ff056ecace541e3eb1)
(k 0x15587a2683a56b6ac265a12b10a389a9248976c309d78946559664099613f48abd8630261a235958c6427eab8f9fa1fb498991f83bec275765595b3c52b589270508ca3e815d98a0a363c7c2571f519ca83aecf14c85528d866582abe42ad2b8fa5a499870f3f5070a39d91f959e249c15627f))
(b 193
(k 0x5c5dea4c251313b3c6126191351927194744f89d9269f4acf1589861628b2751d47d77050e6318f64192e4f90e359261635530d3f4acef24d471105de673f8f9ea2a69dc7e0aa59ca959e21debb4ae0e11f5198ea6a5649ac4f10a38f9868ca56bb878a9c7cc303ea8e3e70ae4f9153879f2839ea1de7d6153f95ac6227f)
(k 0x1577184a731f1767789d61946658ef41c9f9bb1f58c840ab6eab71f5895a7d9867ac449594614695a648591f959469d3e57678883c752113b51a0f1f24cf13d45c541c2cad6305)))))
(b 146
(b 166
(k 0x23a4ea1a42a7caf30cab040ba45d599325491a61a8c549324ea36849264b91b314a33a4a924d666189f2a49924d5ef108ecaca75e9464250a40a1a5796608d85d14db4344c51a38a1b1d4e86917423a69a8a5b1f30d52bb01adb70b4e81f61ab31b5174c6221672aacc5149285a3678c347f84886bc48d10d204924691b38a74348da3291a78aa63ab1)
(b 160
(k 0x44c44d6687a1a5795618cab43c935ec8c0eb1b29c935e95224d66879765194d166a92ed315590317043acca32b5025e856e429cb1a72afe86c4d1e15b8baf4af294b34ec1d4a75e94a549671b708a5c5cbd44c14a895daa54d46c4fd122e92ab355ca42737159aa2569325e99e61c240ad34cc57a519564094aa888d1b532102a32f4a72eca52359e1a4a3264bb0c24692651c8c2bbc5531d)
(b 168
(k 0x29532618c6a6c64295323185d98ca524e6eef0c3294ff25059c65d24dd2d49d4577a4aab43416645778fe8da7a89a4a14b195252d46d134953d74a5209d58b0c69295112ccab2052186ce43c481296528d95186c750f)
(b 161
(k 0x43632b31298ca2685a364a50b86a3c03acd6c7292a51b8c8bb28d4d86a7445ca946e32152bb46e225e851aa531167112f61aab051cc626b7a169ea32232bb24b315365244e3613f5191a94aa4bd4c61b1d)
(k 0x2f4ed4d50f26261aaa9ca1f291331ccbd95c442975154a631d24a8ea929889d4761a748ab2f4e9055ace2261c35df0b44c3bd7a5981cd669f25cfa5495e5d83f93f19234a91ec972bca7b188ca227f2a5292bc2532b78906859c30d052a748d2648178c767e13a53c363707)))))
(b 154
(b 151
(k 0xfb47ceb4952d5ed4954d35484519e30d4ed2b1265184fb1ca32ce0a8695133cbd12644acd217dc5c4c93a9f91e4a942529625992618ea5ac6339671f5583c93a80a0a58b1c20ac7939e235a7e55acc4356a8ca4298a6a4aa0a78af53f0b092c2d3e9da660639fa92b51acc32eca73ecab91a5a13f5158cab3acc0cb416a831ad3e5d9f661cfe2e09fad5465dd8c531ac8b29c8324ccb13f859d641aae3f09)
(b 172
(k 0xa34ac2f4b5a491a5298655c2c24e2e2f4b341d3329622fd053c2d8e959e305141859da27ced4158e9698627e99b0d1f12d99c16121f4ab414959568bb1cb505accefe2aa8aaa9c27942622b122e7e8506670948c51d2d2b8f9e22830520b07535212a2a0976a6a6aacb0e169d)
(b 193
(k 0x11747c275ca4fa230751d333c4f50d6298aa519ca27c8318cf124d9e15675a46a356c934ece58fc2418f0788a1251a56263338b9e305)
(k 0x48ccf3f4fb0a3639db050c733d3e559462aca35894b1115b92a668f82d60ecf2c6220f558c8cab4b428d6a56d5665a771f84884c7cf14952149d2b8283c93a42ae3254d4bd055af67aa69b6528ab11063c95625d88fad505849560d6f5415252ac2acc64fa7e4c8ea82c7d3a27ebb29c32e9282a7d074ad7a7f2be1745))))
(b 160
(b 126
(b 99
(k 0x89acca52347ea2e80a628f8e747172599024ca92eb42490b1614b47a4a2649c3c25281524a95991a4ca03051315c94a40a2627f11485059b889a3499949312e4b32b499295478d9271d)
(k 0x2631b4142528ea0a6b1cc8f8d906749263caf4a531c2063649acc246812b4fe639325994a46d1a49a9cf12a43c5524991e3c8d641848c966b1e4f14c49929636af0634c916479225989954888a0d494b531244752651abb))
(b 166
(k 0xa35da6278986579b42b68d9ae625597646d4e57926bd0424e2811754649acc2ed1a8e97a59a224991d78aa4449464c8ea4b828e2e8d2f54e11a7f29d564a4895991f2cd52c7)
(b 151
(k 0x484a921aa39c265af53931cf914690a76549268d98e17aa72b4a92ac9398c5c7ca629c828d5771176f990c244c91e4a966759521e48931c9920c934c4a95394a11a83264635d9e26195a204eb087aaaccad30d460c78ba0c932ccb191229906a30678b93e98c6d5729)
(k 0x83a0ce54344ece588a3446932a924c41a2251a3298c6c10e731d51235946868f298863a0ce51075ec6ca33f855c4489154611e51a10e65932eb23d1346d532911d54884a3b1b51d0d9092631c8dc750d3b493426621528bab689a1aa324c539d649cec28cabaa9d68ec6e220bd8da9cb32a4973146324c538c649aac1327f5d9868ea76598a5a255689a8e52fd))))
(b 152
(b 166
(k 0x2a511424852745c96676ada2cc855a84a6369f4ed1124ced15e5a9671fad8854a4a944662a30b54c6528b9528690a8485a9d4852a67659aec1327f4e874c04995a94227ca728d66435522527f1d49d26556c7)
(b 186
(k 0x13b8898ea70992963e5a8aa2ea5a59a1aa4a230932ccf15603ca34a72b28ce55392616b1952452ca35aa4b1f7499f0101067f4ec7d764f9528696652814b1f3faed312050d2a40f6835da354f070935996a49499518754ec6328c23b1b3194a995d91f122a331d0d24d56fd)
(k 0x1729ba3709244b31e4c72a48d4340a551a6455cc612548ea46a1e869f29d24d010a386a362372543509446627a831a1abb2a632fd040567238c941264296764fad447d073184ba441d727ea368ba1e9e9ea8491b053a164a4cc1caf43d093d66274a02cf)))
(b 166
(b 120
(k 0x1129f023a3eb14f9024b881155571b03ecb50758c34a713e85a3e8688dc85498489988883a0475276527f23e41a523591e5890b20d4e409424b9460cf1d23ea4a572908b3fc45568d0629fe3e4494e5596213b1f4950d224a74453ea9)
(k 0xb111f7c9e20593fd151b2349345d629d018c8b2cac4838fa624990e519e2a904f92683a75623590e518b147c9d1ac81989662749320d07435e31d2928f91f8d9e21969d86c240e240c7d092a576579465989f2cc8924c814248d1d40d71f1c53e95aee78a6296a1a06338a7e0e9d588bb290993f9461527f1ae62869e24996711))
(k 0x46a3231cbb1e4938fca48ca168d9378f94e7e82760f19525250cb4963e8ca62b194c24a90899894a49a4a1533144d1f2e51924dfb11095be63e91a628d946789262351f4b50725a83a629d858c729c859525393abb222a324dfa2630731ced10798a3f090a3768ea7893e4acaf25ca783ca5630d)))))))),
(b 91
(b 183
(b 158
(k 0x38c4357a679668c9d50935ce92c4c14543ad7a5999214bada92b19ceb6bee2f2910d6099e5695e589094357a8acfc2f4ee38ce9a598221a9faf4c1454cb3590d1ad8b13)
(k 0x5eac4eb354cf02f4f30d26dde758a49d6ef9485ecf235af4a52b4b32c5d30937cc90bd7199e7a9925c88aaa5112ccc91d50911167a3e8ca12bda28adb8cb935c754561a13f86af47533d2506b9fae5d2054d6dc6c1314cf0a5a5b17ada1a4b5171d4144f23acfd57a48b0d2dcebd2c652fb))
(b 175
(k 0x13f3cc3592f34042e5d227ef32f52927f1186bbccf2a4d511735839f0e998c7174bce95ac9dd5cde2e4774b82a50d37eb66b5ad7baf8325e75b45dbb05266c5835af5574bc97ad9eacda4eb3af69f84a57a9998b5b5eebe3250913f58bccd523cdf4a44cd29c5c5e96f7)
(b 177
(k 0x15298abe86d6e664aa7e8a9d25b09b3d501b7af6b9a0a7494635873c1519444eb37d013d4ef5cd090bd9896273a2af79d882b7cfb40482bdca2a032b14157e0a80cceb66f21a39e0a5c99e77b1674839d42a93242a60af79da0c5eb745e80ef2973af5f6929de849727a9be0759fb8ca311967982e73d5ef4b)
(k 0x5ca0c2c31195a667ba1aa59be84bd42f6b6314bd404b9424de2a4c94b88299280ced0d424e94184460a86992799665ca035b4cdba172e9404c90b138de65ea3b0d354a937e971f))))
(b 99
(b 112
(k 0x7995248b5d213548d9d2359e70508bc0cfb4893140c45e928ebed1f3a4f3425132be6ea369cc14e2cf035d2e1a8287f48d1347d9e10967967233ccab74bbc22e3e2b88b46ce2548799e4c5414fe8187f3cd03414a9359d2b1)
(b 119
(k 0x8d67a64912747930c71224df3dcada3e8b9ac1adc679a3ead1fcdd0fb8e9ce7b889a066b117318d6fb7183fced1382a028aaa411f869c4de439be7ba46818278de0b374fe1ef0d4847f2a4df3cd03414d6b1)
(b 118
(b 167
(k 0x6b99f5b1065712e41c7cdd105afa026b9ac48ce367a1280a0a779fc95)
(k 0x80a140d73b3f8c67484a612549d2fb91a562466b3754b47e2644d0520c851e69494a42842a0c631ae7e4ac263648c2346c3b1fc56d1f4b44d5f09fa14cf4a6b63fa0cdd81c843ddae8da0294a0a20d5b1bc549dc632196220e3e15b41c0c2c69694a36fb374ef405052b841bec9918d13414ab7483b95efb4153d3a513424ef1af01254d717))
(b 120
(k 0x20a9938c435eeb10f7479e7133a483040ab5c682a140e941c156a2a4812cdc6489dc3f89dba4f318d6a7191e3585bcfa5540ce91fd62ef06b58a56479069a88fbbca9758419d51f3a47db06749dd0504d1de963e85e3a5062c92a6f0de6b18e2e05156bec59bbd053ae0ecf)
(k 0x11f3f9ae8dab729485194443acff033a5150633bd495284a5de7f46ce93ac251308bd24ea89bdcf313b83a4e8b8838da260ff073a4f746ceb05)))))
(b 83
(b 179
(b 166
(k 0x1acb3045e7acf6a9beb54bca92ace72bcc905099ee78ba424849d949e684b0caa9e673a3ab58ea848239e4a9424b350992b91665a9564e5215250d8481a62ec92d59e0b65539d3d33d09094848aa9d9fc891ad42c7)
(b 168
(k 0x102d74451931cd52e4a10fe6b93a8ca922b8d68a8ab74972c327a8ca9261972cf034c5df655890a92ad49463a2eab21ca561932598247034bd4956966fb495414551960a1ae3)
(k 0x909c6549aa5a9730d13d2e51f679af0739d153a4053a162ec7719e664a52598799acd7578c95c85b4c35695f172cc10eb38bb0646b248aa22b967bec2adc6649e654a5e4e87f2751535c5b619665aa523cce330cd739d42325720f78bab4b5192b939c5c9e67b9c67391748d297dd6d9f03)))
(b 211
(b 186
(k 0x43418f2182a2286a0262c7cc1090c45f6304eb436128fc8c30e42919668693f4850d3ece760c0c38d3d81a22868af3a46494a54b3c73304ab35ca77d863d7d3382c5c2d54e618ee4e98a578afa84c52be0a1d4b32950535cc32559f07)
(b 146
(k 0x86c24a947cf34cd2744491c1d050a982a0e29aa91e4c91d4b37d824d453f33ce71d4b37b9154148d42424b3f485517dbdd1141d8e50c5c0aba0a158e4e96682a0e5499218e4e95654b0e4288a1a24317445054550d27e359aa63943092758303)
(k 0x61aac1dcfeb5314b92bc16b092a5ae8f9aa276f54350722aa4c5e0a74854b0caf2ccb51058ba72a49d279a12b9679c43ccf7425865998e6296a6a8c730cb53160a0c7829f7172cc1d56b093cd9e8110981a2e839aa8f9ce7aa0240e22243034ed2741c63ac24da0631dd259c5e0aa10cf88848606cf47df64ea1a166cf275037ba026f879434f549d1f445e6097bad8f1740e0ac9)))
(b 195
(k 0xcf3d5072ce7a8415523312c9d18cdf8ba526b49d2329283a2e8a9ae809ea173bfc5e0b331298484a706cf83a0293a0a7f084bbd17456467da0282875ad50583972a73cc4a5177d83adde949fe128a9be13ac92d51129cef80875b1ce735448757291ce6a9ba64dbe0b1f0c32e60209fc7d314a5194bdd6ef484c384a0a0a8bbd8e619730932519355150b4acd8e8ac162ee9)
(b 203
(b 151
(k 0x29a80bbd2138cd533cc33dd1d4643bd7263827efb5c98eef3dce32ce47091216198e1deb38693d4357303)
(k 0xb56f9531f02ae7f1f79891b15c66b94f0d02d6527f1c4e362d0d918b5514d53ad294863e6fc248f9ea1926a9af8b2aca73bdf66fa120a9948cc7da1a2b94ee350d337bc5c67952869ae435c62cccf2a43594e7b266526fc1c5c956a1a322b9294bd1750f0638d0d475294bd4335ccf21d1712145ee6571aede1e68ea2f733bc79d0e66142e722e559ce86b1cd52d477ae54f03))
(k 0x3068c9eb3f13d415c679a8675a0277a327accc9fa8684a520afd5ca50913a94cfd2d4ce0e97c7d27094a1a2f8fa066b83bebf07314b93acf514a56973093f83be53030c777c254f23)))))
(b 75
(b 203
(b 114
(k 0x8ea26838fee333c1dccf7b96253a7a6bc2456ca744e2e849d686a0256c77284a74ad1383ca477a5273aa29e8fead9216b9aa2deadbed191d5133bce76792d44c3b1fd1b2842ca3650a266aa9d3f15b86a3a909312551d39e266b71c0c4fc8f8482af213ecd61f81a4ee9)
(k 0x71d353f226949de8ba1215b17719426a99e83b1ccb064ab4ef1d9423bd0931d07404e70e781bdc81b554ec10849d26b1fd0745cd733d0356b0c252f7898c9679ba07f83ca4f3779421eec745ce9376120f24e94e8ea26949be47b2606b1))
(b 179
(k 0xf250a9c0aac7538ae4aacc6b30c44dee868754a4571fccf35e1283853b54871ae0abd0b147942b7a5e6f03cc0f59cd2ad284cf35a4e59a5d030b17994e678b3b4231a86bd44cb330cc182b74749865885e2842860a849e6c73ecb30f789b250308790a123dd0540ce79eaf54eab)
(k 0x3cc57e4297c0d3f425433d4771ac5591e4d853ccd42848d60bd99a9c4257a6b2d8ef171294cebe3b99e84a7f071039991e1ee81ccc5b29ebec392e3ba0e0e98b94e5b162649ee60a5d0335c4c4d8b63f9d23a52e8194e4a53f13381a0294a0f5baf853c1dbb2b)))
(b 67
(b 179
(b 126
(k 0x10974cfd2b5ad6359d4f04aaf4b58bad6bbd6c4255a4aace2bcb93596a9740c5cab683a121175eb9e0a3fb747ba0e2b6bd53caf2e5155dc74cfdf61ce571094a4bdbbd6e0723)
(k 0xfb63ab48ba0abd3cc40c855e98663a223f93a838ab1a60a8fa527996a0895ebed0740d0531cf32dc84416b62b6f779a3e83a066ec4c0e391ab58211771ab45b25d1f1ad866583cca4c747d195a81af4114b365b47cab1f671a9ea4a525ac8cdd5ec248f93a1f6e33cccb48cbd3596aaf088b25e65e9ce8a9aa1414b51d44af60ab9))
(b 187
(k 0x4446f077c1d9e719e75f25cc537479891c45ae3a9922b9aa2430341cc57182f4438ba22fb12991c1c48df6889cf0344cf367d6c2d862b8cfb454ef918de4b9ba123afc1c2f47791c0cf5679e67f2c65ab365e97216b1d9d677b3cf5918bd2e5ba0cbd159efb3750162c7c33d0d5e98e9492e79889b0cef2f60205964323bdcfd5b63d675bd2d58e06e9)
(k 0x94b3d194550119e20b6710e0e849ee3f9ae7adbd273cd130bd4a4f76ba12485e66e82f5137b9ac1dcff0945457c6b94a1307374f36782f5bb292e4c52931725cc93d47f49e0b5b0af35867c45294ba268498a212eb3d6460a9d7c150944d291295e952c56ec7c1ad7a5aaaeaf9724ba4e8f87dcfd15484eb3bc2f6b9779827b97b5ec2646e9)))
(b 119
k0
(b 179
(b 51
(b 103
(k 0x11f88b24e30275e694c8626a495e1e7132be1a9a90af7455173ac1933f88a464462e9488fc457a6390afb0e3639213cc9561a325996a5c823dd28731cd55e8554351731d630910953893d6ca1ab71fc18a1c2533506ee8e9211f43b1bc651628f2d49b9796350ce71027398e42d6e2f05197486eea585cd0ede087a1a9ece38d671fe7e242b14a4bd63c4fd86649525ebec214c79099260b8eb703)
(k 0x50c8718374a567997289cfd0558c6b212b3894c25353cd27c1a0ad29093dd058bd6d7715b35a0a84a262da5e6f40c1298bbec7197b09252718b703ad85e96dd21c7033a5294250d41d1f89d2ca1881bad0745eb63172f03ce5d875ddf67bd6d6340cd723))
(b 71
(k 0x14b10550a26c1244cb0fb6794289a0ac30977b916485174250750879c850708781a2683a92c94159eb10fa7b9e64883aa26f72b6888b189bcd0564a12af0750c4e7134a1c59093dc8494e588e71d59e6b9bafbad94b40e2615f5b44ca166e0abd16227b03075adbed1544d9e6b864bed394450d5053130de617a8992f674bd4f15e8ba125ed6e0ab9)
(k 0x1727d0c92d4aa378ca38867b74fe3b28454e3eb58de163051bd2bb792e97a26bbb0ea191c414aa469ee5e9526fa9c4385e91cb50bcea0a182a2c2399cf740d095885a922752f44b2047d082489625a9925e902675392108e33a8439e0a43a466aa2ab90e35696231d423acf35ac24feab0de679623a848d7a609e475538c32f48541482a0e759e6a11079196261b3c20b655e986246795a8de58c24fe9b)))
(k 0x16dd28fd2c3348d071fc2ce3e5890140d6a73a264715291a06af8fea70b5224d521c8f2d81f62277ae4c1082bd11179a06b523a2c0e79fc0cf540481d7cb361d172bc8e204c138cef29caf2cc83a02bd2d83ecf2cf45ce348519455114352f0bdadc0ce93d6469b))))))))⟩,
⟨(b 181
(b 103
(b 112
(k 0xb72c4a145d592942549224e5522cf94890a5ec8445d46339065e93e4bb54418318ea4715d164092eb510a5d93e2d8be0be1dadd0e4b89715cef17cfb52c812951689)
(b 134
(k 0x11baabf4912f54b22ea119c9f1199094a7da96852528b8c2ef)
(k 0x146b5224c32f4518cea10596199677a142353e508b12d469225166594a1bc9f22d0a2317a15a8b234ef5aa42529091867797a3495445a95121132d404519d4812954216b552849f13e3794a4b86e8942c6430d0a1f5de3389f4a42c65a8b50bcc8ca16ac9fa8d89fa5aa615d5a3390a2c696bbde630d0120415d1233a14b116d619f677a547591633a94cb17a3391680d2e4291)))
(b 112
(b 93
(k 0x224912c4d532c790f38da0286a6a8ea128129a4593e56612b1a3ab50a6459621d9aa3185d18d6af9)
(k 0x1ac8b4cc5327c122a14394a318ce5b9774faa6c191ca313f23946504b54753e299273702da1d420cea14592a528762b96a05b6797aeb2d53f4b099ab51633a3a429d64a8cf204911e54652aec10d3cad4ae9c99675a3a5e92268a7e469264a84499c5f13c2f9a279354b550885474d51e41c516b52853e83))
(b 97
(k 0x3ed254050d244f308367a971d04abbd7a52a4a3a82251a25c64ef49542eb2da929de8c8ea56b4446809e8b92b3d4aa4986495193a9e6869deb5)
(b 87
(k 0x1a46f659a277a84a32c4b518cbb0b55291a4992a1a2952d5625e83ae679b34454dea8346c659a34b2d5424f25c46d4277a5a8e9d64499ef30a13ca4232cb1436828d99b9b850b2c87344b515e96911a256a42349465299e11b1d3ac475ea81295424fd3752c2155a752856b19)
(b 93
(k 0x1026727ea996a3b0f950902a6a963ca124a94a434f94256af523a529f20d289255626a9d61fa553e5095aaa663)
(k 0x40a448d0ea4749531a7e6c9eaa512a37a6e40a4a1537ab64ce32c2d3d43ca04f9294428f27527a843bd22164cb1e445196953e40ea79a0a05426796e870169a2a16c95a7c8ae20cd115d2a142513d5371428715d02930de177174dd097590e163298d6bb5cc1aed6a98a68d9bc9321d02a3))))))
(b 177
(b 97
(b 83
(k 0x62cafa12b390a909425cc6cd15fd9b49d733369bb16b3825a3d1d2acb5416e733167509de15d7239d1d3ed3f0c368cb59f5320a438ea458e6688bf96c8b1e48f1ce7f43131368aa639a25c8e6908a12d4a52e4773c88f15cab05e27b450b5b)
(k 0xc60b0ed330a1479123ac6c932ce4a926b9a3a0aa3aa3aa1204b90f9ac28533b996a39843c6c763bc475729fdcd6f61d1b42d67013a548d60a0b5b3596cd10b567942478519de6648636498951d4a331cc32441d582739d682a3aa13581aea6a14cd43689bc0eec650a661784610b5b68972ab))
(b 103
(k 0x59d254dd3102ba0e6692a6e0beb198dcc5aa6244a1a5c91b204b928522424a12e457224d541d24ef24277931464ef5097217277985aa10ea1355132d10d6aa42083ada25defb11e418ce43a16137c1cfd2762e364fc5f15c67b18254e71b21c23033b38be4a91e43a0eb6b70735092a5d8ce2f8bd214734484a9bc3f1124895d3f19d065183389c030563090a33d6cbb28d1ec3)
(b 83
(k 0x206428688ea257273af422dfa5c8ee44ad4475724761a96b541d52a49912118858c9aac30b55c82470294a4e9b95d6e30cfb4b5124985ba04794fc8f30d2d2548b67a9465a3a98912738e723d0524cef20493c74a55b898c25550ee94b9d19415862cf272553116793a1298b2c98a4ee72ceb9b16a9c769228f7357d672e69baff330b930eaa52a4a7796798d4c113312e94a3798677afe7cd6e5aa1)
(b 113
(k 0x45d4c6f21c205164490ead294eb0cf7d96a409120aeef4890d25586a3)
(k 0x571d92d17cb913c7722c913d587122871cd4246c204d7332e7434c41aec6932dd5b1cc40a1d5a5b039a55162a66b56c91478951dc9314d4a5a839e429ca66c349573292a9a4a99933526b6afcb5422e74754c3ad9efb4cc4cc5d54ceec3519bc7da9296b36bd9314399e3ec57519865b8b1d057b498c324c12d5a5896e49c243792a52b3c17ae619cb7a09f296839b0d2dad861ded494b51d25a851f37)))))
(b 179
(b 97
(b 213
(k 0x294bd449023e92a4356a8c8892548561c24929ce1ca0a2392d30cab39d1216c83414ea1e6c3555252051d39d0535a84a197a3a8d66a9f65a94a86ae4414fa4291250830d0705347064a85d2e4c31c4731d48510639a9439a56da0b6811ccd11a2399ad1a11d4611d1d16c793cd6acf)
(b 193
(k 0x84d354129a30e12076851d57a5ad9423b2111a9a5e8449c76d1ae960cf712f54d2d6ce156c3474bd254812d6136b05713c4b479160570bce6cf1d44b418e729495214751d833a847522c30d2a52c2452aaacf3ec8f83)
(k 0xa4b3cb914dc3972acd6cab18fa1b56bba3a5a9a34b1314a9865296a8685ebacb5418cf0ed2e8e9a22b7215650d1d4b95583b20c4f2d4892dc6b03aa54891d906d08d6ad96e973f08d358de172eb474b5419a23a8570ecb53452e2f4b91d4a10a1b887c1adce3a87e689728d172b5a585c87cb530d0d28d5767)))
(b 87
(b 160
(k 0x43ab5672c45297a588f30928c59e7296a6e5ea8658ae415ebe47906a592ecf)
(b 146
(k 0x2c4ab15a1bc972ad624a91afd1a4cf1fa44a123ca6e11d33cdc5767a2a34a944153158850e3b71415ce929aa408306899b91d4aa1)
(k 0x92974cb464e749c3aa945acc4414de359564499e5c92e2b92a5bc79262a1305220aeb535485224b1112a111223a612c4895aae55b4928ea5ade98a869384c5436ba78417569ba62a13f4d514acfaf844cdc5d435310b96aa62258a5679475f025a85129099f8351ecf2d)))
(b 117
(k 0x26f0907535813ca6679ba84fd10a5286f59d422ba6e972e425522428e25e8731bce317cb750884b0ca525512ab)
(b 137
(k 0x42b0cb72d4186bd4282250ac384aac872c4a30ab9a833a0c3988e25a3c4f1e6ca5190e0b75ea9eaf8f34b424418be33d9e92083af9bc6721d3149c478ce988f251d9e5aa1)
(b 197
(k 0x1d5423199f493ec2844709cab18d1e518b64b85b4250e9505b53d560ceab25ca3b3851bed8338ca152e6e4246128d0e810875e9625094a0f23b3e5654b946b9)
(k 0x24e83083c1a133714fa4a4e2b4e32dcc3a39f65ad099b851bf5ab25ccf2e5373eebe052da49537bf52133d432e43f21d27c798c2548f2b8d62f8ce3785f1bc67558e6162952e4fb30d2e25426295204f941a84a32ecb52c49e08d4092a8304887c674191e46aacb11cc295c6589725556a7da5c8ea9a75956c7a8e3ca52112571bc5fafa8cc767))))))
(b 185
(b 97
(b 203
(k 0x7798692c2c236e25a94a969ce3a848bcc7539c4f68c645ac3425a2d50ca58ca1b1d)
(k 0x14955a6ea192e758eb2aeb6b9e4c0b777b9ab6a9aceaf8ea49a6f3342caf92677811a248f1dc9315f508eaa6e6d2956e3225cab85d8c336bd57ee62e4cf4b4a1a9a7e17282ead7308b0b83e3c8b6b9e0c0f2173af06b897aa6a3b9ba1875d9e16243054e4ebada0c21b8359c97a9a3299ac6ad8c1cb55b5590d46479b998341493476bed1))
(b 193
(k 0x2cf9b8ca84a9ab6bd926b923c22e32cf23265a7211753829d68e9f3211022b5164a8e6509b2279864992f4b)
(b 217
(k 0xe72ad0110655a9e0658fd064792ea12c42e476aba4c2c568c6419ce478ea15ab54b572045a3e96fd2dd2d19d570d02b6bf4b4596e5285aa2cee4782bad48f24c4a56e5a9a27ca3aa1419461425c96261d24754b85c916529865719ca1112419024597c22c4e2ba3d5719)
(b 205
(k 0x4a9b256a0c4355a8b24c21a7d55926116a1294c324d0667033a84634186322d4b55a3c24ebea5a3a90857e2a85a0d4b509162befd52d1d39cb9569dca3)
(k 0x5ad2707a1a5a1699abe15b7b21aab23ca325eb618756a2e862a70d46425ab986d2c3f61a8ca5b5b12d2e506a592f43d595c42d5f52cef9283ba04ef15c9313d053648b4769213f8aa0e861428324c4f28c8f2e6a5a928b25d8f094a86867794a5196e619de337f)))))
(b 171
(b 203
(k 0x15b430bd3ac656538d0d5241df5b4c50dc09c61834f2d4eb0cb3ad425ad9e93292e4046b04eba4d9d420e6a53accb434b94a9632d4942428f25d3961a929288f25cb196bd494a4298a5a1194099c7320e7e0db212e4737a8378ed8292aac39e427aa7e52a72a197277a9286830692a1224cf3acab5365a4c52d2547514949a62e72950d94a4a9f)
(k 0x830e3b6aa2a29d6a4ac620ceb96d9c96a8ab1a32242f559df25ed1cab142b18b65b9760ed561053bc84eb4e5152ac186a190bd5074f03f5893e5d92d4c5192ec4f8be3397247aaec6498463597f11956a5a1f9f36725252d3c3e64296b16a4bd460eceab0bd7596a55a7d073f))
(b 165
(b 191
(k 0x1052aa4f9ce98a0aa5a6e2bf3150d3796898bf5434ddc71d3bcc311d719de6193f0d156969de4b60a92852b8d9530d2d4a66f21)
(b 199
(k 0x22ebe9be4c22d769bdec173155a81fb1552d7c694a4bd82a727592a116a12d4b72f49f8ea0c11ec18c9969c9d61dcad2e4a54dc871729f2c63b4b)
(k 0x53d151dd1d57c57e3a909f68a855b44b523d21306336b087b98eeaf91e4f9821066723d575b262ada1a94821cab1c93f318e84195647d9c2ad0245a1c2aeaa8ea7e334b06bb58fb4752d5c8c9c759ebd85ea0c4a97a659d660d6c534748b045c74bd4a583c98a76b08f5ea3a38d1675a537b9084a8aa8b1e519534bd4a4969f671acaaac769737)))
(b 191
(b 159
(k 0x16b191dc93454465062862acda6f494841625094b1d829094764a4aacea49cee3060c26323d62a49a9e4aa5286b0c26f054663aa7a1a61867c751aa094f4253f8a8afafea7a84cf2b4ef2d)
(k 0x2b64a82c242aaafb8e0b1d59d49149a7b2ab491d2ad05204c1719870d2ee14a96cfc52956c1bf8de1095a982752e52d29296aaceb476cf1923a8c884c75650a563e3aa3abf193554b485314555a212aca8f19a497115979a125fa8e80c650d2f54d014305afc270290c55861678ea1a3ca2b71535090678ca2a61a1a6ad7e5af5))
(k 0x2b6cea8c652d4fca1186b78479c696dad73c9ab62b6f54fd53475072124d25)))))))),
(b 97
(b 131
(b 158
(b 175
(k 0x6315f3d83d9c48121c679f96e470b71e4f6319647325445e9631a3a0f659239f43d9dea58de61ce68f22e92a1298a7a86a5e8e886d2c1f4f2489bc97a09878a89dc45094bdde6b)
(k 0x13f8abfc23ee69f92e19ab7090a5a76ef56e224949dac7374c55f0ad9a4d6975cca1a765aa628691d1d84cbc2c619cbee6aba7e99a868aa628e8238c73f098bbd926b1cd2f0b084d5cde99a761999e90a5e2135b315534cd3b4bd2133c1878491ccfa891f439b8adc343330d431f4b522e9717))
(b 162
(k 0x22e99a7e8f91c1558a3c9de72a1285a3e6f0ef99a9667abed91c405595b14cf3948e4b696a925c4263ea7ab68baa6728c1dcce5314979992d47c5ac5e970d)
(k 0x1112d4276828b99e1bc4acd2d91c4a547d4b1364ba96a94541833cb15368faef3718389a96979730d88b9d05109829b289a1a21aa5c4d174ac9b09b95a2a6c8c686cde22fb02a29da0c2d2f8683ccad3b31c3c92ad952c8fa9696a5f0d03ca6e569da5aa5a1b37889411379da669b52d0b4b51318c23e699fa96b7a6e16ba8c7d2d99c3612ef)))
(b 187
(b 95
(k 0x76730e5618456c6ff45dde4318c1f8ff2347c1836390dde6b86342c7f9198a33063859162c2409e46d2a48b10e45af48626e692d43f394a13f91c414e68f9f683a2e8885e9ccfe18a5095e668cc231ccbd366166f)
(k 0xff1578a3e0976491c8f316164e83bc3e3790ed91fccd23ca92164dca137cfe4e9528996647219ec3e91e388b56f85a942473c54b394fe8b02f669bea592e2b87fa0a8ea23373fa1673088b966e918866c852b15214f45d4c50533c6f99e799fe82b0cd7ad89bb3cef4452336ce53f8c525c7d9fe77c8e3e36cdf33ce52bcef3361663))
(b 171
(b 93
(k 0x13b5a98c0b27f324953d9634b41656a65cfcc63b28421219cfd6a78ac69d98e4a89fb2c9d31c86ac6b53194247086c75925c98e7790d3bc11bdcff18d9621a7bcbd334ee0a6b)
(b 73
(k 0x10514b1d89de6d1358c8e7b2848f08f7ba8a679be509cd730236caae96ac66691e63096c7ccd2846611ac66c96a478e673a6c58e5e2630527521a7a3a10ccb2bd390251d58c47d96b1bbd2fb9859b2c8f275631fe966b)
(b 183
(k 0xe727e6595ef74249d434869ce8e8bd2757158dee9c9af41061a6c6b2447f1eca565a3a6bc5417a84b2cc7445397b86326c6b53e1aef0338486f9ee3f8ec869be7bac64723cf608eb888caf58c8f318b491d36b5)
(k 0x778cd367f23e83a5e9dac6789ec57040b3c6a89a5e20b574ed392752f58e821059da5ef7779ac286cbbfa7682ac6276f7779635a91e6321a6f876629b213f6c9be3b23cf616a7d1fc73334c50ef869197b839c34df9c9526b364674b))))
(b 147
(k 0xadc5d134f4f31398ba266b1fca1a5e4b8ef5bd0d50e4618c9b1ad1d50cc51cc56e22779fea1d8e6f1510d4758a1fe9bb2cd64e96a07fb2eb6a9aae474dd360d77fa5c7c4556a8ea26359e6778731fc11d6a9b354331ac23d16398d6f744e1200a47a6d1331433354a1936479cc899ae1b33)
(b 155
(k 0x21a8883fc251177c8d1705abdd074be1286a2e5497a8eb5d5b15b9ba5e77a228ea0ea18434f64dad4631ac17b5177942a09eecb4748f50e4715033435177784de2acb2d41acb936c8b6588b5ac3422d6b1d1cdfe739ee1de9bab66b22c9b0b9ad62eb5a3a6ac3432cd63998ea1916f784ccc88a3a86a8622b094766f05)
(k 0x213234459f6f3cc9c96a65d6c9b83bd965acf64679adc37a6e7792e5bc1428aef82a7e2466dd14f328b0944d6b1f07bccd1e1983fccd2e1e7054250760d0d445174be6e45c97889a72ef19ab599a7a6bc3432e6697a22f71fe16b3384a227f37e9673))))))
(b 95
(b 73
(b 131
(k 0x7fafcc7484b311f4597a409f2c5109368ef11f77c249d2ccffa28c58c8ca509d4445e28ba4272a16849dead87798aff99884bdcef9d8779ff433953b1ec18f366c92b5b8f99c3e4e57da7a8ca42348445f6bf4b469485fe6b82ac450b779ce911ca5ea424e98e4b50b779420bd3ea54e51e4811a521285fe17e229844f25612c3)
(b 171
(k 0x1862047b244cd17c5f9862fcaca6338e536cef17cc6118e604948be4cb3dcdb3bd1d41418607629de811ccb519e0421ec37298a8493a829f21e662b0d094096a6c9d437d86369fe8888a6c89e66a848f922368ea618ef30ccd409b2c7)
(b 147
(k 0x4ae2a7f4ec9ba1e9d99a6b084b0ee610943502c34ac3635ccca2a729baa699a5623b534ed111ae1f1f)
(k 0x799fe4accd47444f94bd170d65098e778a13bcfe07540c15093be663d88894233484ef4247b8f8c73bc415de5f96b1f31cec25aff45c96c4477c1c415868799a8ea2f330d845d22578da4ee047517e96a1e6d98cc72863e2445331c75284c33fcac6397e6194743d0945c75284c722c445055f9873b35861bfc46677094bd0747666f1))))
(b 67
(b 93
(k 0x8fa1629bbd2d45521475113dccb1a5092bce523e0ce6d22c8d4ac755781e63eff3ccfb354f772afca09fe778858d6791d55e798689861221ebf1ac2c7099fa730b4ac56e3e95b45cac3)
(b 173
(k 0x11f2fcc51f48b0e55f8f150d8a908bed123d471acb728e9d96e3598672a560c39697e5d8589dc4475315533948b8f91eaf)
(k 0x11f0fcdb485074ac0e1fe88cad8a8b88ca131f45d0b7283462eff484f34750d415091acb74fd3b41ebe470315f2d13bd3b334db43846728020396e1b87e33888ced2b3445cda2a3ac635b943f23cdcaf1caad8d69d9ae17eaf0fc6b11c8723e8e222755b83cad49d0bf5798a43cae3e17a674245f0fc9d0cb30c663a93a47abe1723)))
(b 79
(k 0x256af32cc731482882a05112a58e5f9aa65c1c7795e868fe5a84e438829de79424b52753b2392a750da97888954cb72a426d9de3958e62a4411d8a10d1f0492857e62c2c47dfe7ba2277b44da6c99c4ecfe9189e4a88f9b5cacd)
(k 0x3a91c6910550a5cef48c30c8e4ba2297a3e91888bbd230a9204d25091c872b3142ddb66288bbbcc54153b4bc4cc77099b907445096857350d2b9192ef104e63e054deb603a9568f0d4251db991f959094ba22e5045b15fe9786d8891f84882c7447c8f0930c3bcda54917119b87291cbf4b8ced1))))
(b 111
(b 85
(k 0x1ad370cc47414af016838d682a227323c45e1a0eb093fd0547445d028499654a0a339ba220951de2c239ec8115e6688e628cc8f91bc44362697a669da120e27bc25112a66ed1)
(b 79
(k 0x12b3723c1c4a8d6668460a182a128ea26471fa549f684a6e6f943231929091e829ef0f29cec9d86650a263189d1ac7f4fc673144a96a4e91ca10aa98a86779028f9186d88cc55341bf1f3aabc37cfeb7a850987c2c4253f4ed0b238ff2bd3b424f74461e3fd111f67fa1250cc4f74547bb5c7b9fe88a124784eabc8f9fc34869024ea1247bbe46f110b4251313d3b2861e0f28f224913fd092748ed1)
(k 0x1f4954245c92a84bc47356c1dae621a86ada3d131ac4aa7610f1acef9d9fa3ca12333f9124e8ae3388e3998cd1)))
(b 81
k0
(b 105
(b 67
(b 93
(k 0x83b245a8be1d84697d2b394446568294d075fc7c9f889a228ebdc8d3ccef9dbf40c338cfc595a8ea4a83fcb23b033a3a569d94c951d43c8ea5f5f8750c33a87c1b19c5517c530ed1f0b23e888ef3aa7a4553b47c8ac4531277055f9694143aa3c9d175866b)
(k 0x13a444992756a628cb3150e13a8730c99244d62233b0bcef4355b10c9119c445b30b1ac42db2738d6c347c8c434c33591e1e25f23d6b3946b30e8e0c33aa3d6b858ce2fc992548d22e3f0f08bbc48d2f80717e95a0e5f3368e118762d5054743b444e57e82fe22e7334b5858b505a81ca68d21c8b2549d0bf858ec95b163e196912649d22d1347c3dd9248cecd66f))
(b 79
(b 171
(k 0x1999c6b0dc530d66f23c14b5a932331da1e1b8de5085aa446f28437298332a4912f91f6f25c0cd6a4e91e488ce1fe8891e0191ae6296b1c7d43878199646b07c3714d2ed9)
(k 0x52bf55344d0f0a92fd725a9be64c7c2fd2388a0e828c9879df6f06cc8e228384461eb1a9753087aa59703dbcd98f85f9b28787c331bc8666cac8389d9bc1b67b230cccdb7888cbd3bad8415531d24686bfcef37c4ba1e6f9eeb9a4648ddeb3a1b11a3bc451e2a95a2289a1e56d3b2770f52d473587da23237e86b16f298d65499262c8cdf088afd6a5491aa3a564ed2c316de5a9926ac3e3ee5))
(k 0x3c40a0fa96226e54b886986a5b2cf9199acc54ac3e4195528d28487244a61d92a10d16119fa112a92549d3bc1d4954b849548e27b93a6fc2c8b13351d0fc5a7623b331949d45d0fb98cb4cd2f45eb6f12968593a9da668ea2647cc34ec1b44e1ee53596a6f)))
(b 93
k0
(b 85
(k 0x3cc7c8b2744e8f645886a751d414d6f1116328fd3fc14e8f0d4ad023dd0d22d3ae50d622e3a7e88fc34fd4ea0a7c851d4b3748cc32449d0ae6fc7c6f9598cad89cc348d45e96898c66fa56238adccd053e5471ec634ae6e732228ca0a7ba12223133fd0902745c7c913dcde1168ccad131ef090ff8fa229793b0da587ca3afb022ce2fb7ca563c9de7bc449d0b5bbe3e5f9ee56c266ed1)
(b 73
(k 0x147a5a3aff8fa22e508390ede2230f41e8ef1111879e2318e72b3f4f911f7fa123a8e27b87bc3d374aca1296220a285ede9517c6b7d84ae22fb45519222f74dd413e4ef23522d1)
(k 0x17e23c3cced10cc4751145de295a0e728662798d3712f4650944d072567c8ce962b4bf02cf141c4acc6889f46b12a78a56339b829552869ee469645511fa59ac152fb7f88d88a0e7d0a57f9ee0f2a547e22bf8791f2b55344d07083cdd4387bc42a8e62f88fc4541414ff3e83356cac8e57)))))))))⟩⟩,
⟨⟨(b 172
(b 114
(b 146
(k 0x44d628f274992347709373a624e9564c9094748d1c5628aa2c5690e3c91e3ba2a9f0e7859fa047c4c7297cfcfd2663a689c28788327c8d2dcfd2c434d1e689c2af4563695)
(b 106
(k 0x7da4c8747502f53b4d94445b815df6398cc6f499a6768194447d1d49114b7ebecc33b51e8aa5421c57998be4788bbf53d7d88bccd4b4f4d1889da8b)
(k 0x2b6167d93e3a845eb6fb8aa4c23c23a5b309263adccab21d5a12f569847545df68aba4454997d9564198676b44266f53b83ccf53e559aa8a88111332c7223a5b185029bcf4c339d15111579d52ab713e7398e43840ab47d4c4411ac4b21ce709339d6f41234b5b9a2a454cb3f5da9d)))
(b 90
(b 174
(k 0x5bd3311b44e72999c2af2d41171b49e7299a178356cfd30485a6670956609134cd0b9c96b4d12f7ea6671897b9e17710eb46dae5fa72a9962898adb5ce199c5c2275b6b96222f257e93f8587e8eed734c9330666f9)
(b 156
(k 0x8da2cc144cab42cb53acfd3b44cdcea4a265ba869b85bd0d1b4dd130eba4cce9b0f11674a5e2488b8d98e859db390b3ccd371d513a4986f9)
(k 0x25e749fb170b33862e7593a87a72729f3593b46b9d29c889d26667e9d63f5da0774ab5cbf24c9d7c9732b45aa72639d74930e174d05c65efb2b5398b9f23f4e94f4d731cbf2e30b2de9276898ab29cadc9cbb4f94ed04e317e15a4ea03711eb392d61676916709393a4c0a7ed71d4fd45424e66859d27e96ea5ab62fd0f3ad262e0754a90ed72fce924df335)))
(b 106
(b 174
(k 0xf26947b64af21c6325c5987dabcb745c6930a3a46a54b528c2d51e9b869544f3306fd2358e23d0934cfd45cd13083cc7b393f49bb45331f2e113725ad4f28b)
(b 168
(k 0x47bd4ed2dca318cad2649d0fb5043e7993a1c53f2b4ed3129cbecd530a54184aa3893a3c87cb5dda154797196a0971b5054b50c50e3689a2e9b985f68b)
(k 0x12aad6547d2d5454c47a9f66c9dab33940f2b8ab541459ea6c98676b1c4a917534c746d377d95a769c60fa4092ab99a6b73948b3f411a3145b8ced4ec745696e318865789e4b8e6598c208f3c8fae33b5ca42db21a7535cc2ea55879fae350444da6ed46d16f3)))
(b 146
(k 0x3097e8b07da8d5a5d97e79c254d2bcc31551109ca9b0928d2a13f2bdf6954c9768a8eab304ca7dce43976519ca4a88e9855b535311fa8d8d63ea8d028aa748592f46d5b4dd0b44c99798952b499889da12ae13449d264c143e1279)
(k 0x829f4eb0c44566993544ba1259946799aa6393a4249d61a3a1f6acacd1d1fa5fc4415a8b748d64aab2859267ec2463a229c98676bcc9d4c9844fdae27c75254c32b6129aa3a09956946e963a2a6a88aa7ca3354309fa68a6495598ed4e9c427c9928c950a3749865b92a61356120f2ad2d41252aac8c2c37997e27ca31f623a611d5d24757e689da993ccb75984a9465db0d3a81)))))
(b 157
(b 171
(b 190
(k 0x2db35424b50915f92a1629d53423dcebd1e56e8493f8104eb0eb258a8213a954d5225755b4cd3f4851d1fab19aa955ed944e5be4d4af4896b49057a461e4e9824f9069c9a28e93d475621e56b3b)
(k 0x2231d2434915658c64cb023e6a758bae75ea928cd54166d51d63229295274aaa3a608eebd265ce2925958a4c3a9960935696eb19e85bc749d25e326aa6aaaa045565e199a6d3c5c613492fcd52ab2f56e2a13fb6c54a4b9ccb90a7227e97c563211eb6af4812445b62a7398f4913a6ac666ac3))
(b 177
(b 191
(k 0x39c15a6fa056270d2421e9373c644057a8cd5480a128a848c54cf2c4e7354c7a4a32c312a6fa8a75aba264b18ea2a738b72457f31)
(k 0xe13aac49f13743e76a9962b18ab11eb146696081a5ac6a2d124a18b30ed32546535a58a5c9555354c32d3319dbf4495394d6aea9a6e17a9b9634d39e764253b3f52f44d5f54e62e926274a5ea9c5473962554fb46563979213f4d39da2aa284252ad13accb39d55465159b84555a4fb0e6a454b1274b53ae635b))
(b 175
(k 0x58c74cf345332925ed54911d258a765f9fa4251d09d6e68cc443e3a84a5ea5a225892e930fd445219da9a4aa5e0c33357498a54bf354b14961272b0c5889dac4aabf5be5e9f64f53f544d556c525629fa4ace9ab3305eb0d3dcccc6123ecb74c53b1ac3ee7eb385359d6e98ac63a81)
(b 173
(k 0x6b27a88d2d1d2dd53058c85314667a545316898e6acec2c4ad8ea6a618c34c53b5261333)
(k 0x476639d040b4563255155b354c314992a7a61c455507dcfd314053b52e321797ec75315247ed2d5b0c33ed1eb8a4ab196e24b3f4c63ae9848386b73b52cc32dc58a965e8f259b444eeaa55962fd88898af4912c4c354e2b2f098a03198ea2a72a4a9a858c74475629ca925ac9515058ad4bd279ab31038dc521a4a62929aa9cb0e1333)))))
(b 152
(b 160
(k 0x9da43114e5314dd29475434642f60659a76579ae15b67c0caf34ca3949d31b1af0f033e4ab340a323f5114dccf485194884fba4b73f5195e828d02b30e943a6e73af5190a6a05667397e92a45311435d98eadafaaaa6273a665317)
(k 0x4ea449924a84a2e88b844c61e8b887a2ecf262819fa8b85355e9588a464ad742ccb02828148a532532cd7565094f4bd7ea6e939f24fa920919eaeccb85ba42b2d55996e4f93a8887ea8ce94f53143cf94ecb33ccbb42d226597b1901c622a36790a4e82267a49a7cb750d0343d115e8a7abcb745c24d7e67c449ec0d43344f93a45249f2dc9d2aece908aba1c2d22e7))
(b 147
(b 160
(k 0x95aaa3ab12fc24e3acf32c2056255832ca4ab23e72609968e95b55494c753d33d1532cc149c4c297178e855a2ebd445094ed55ad8cb08958cb355c5e86fd)
(k 0x45c2c6a324f2e38c9130e670f058cb2a7ccd3b87899275310b1965e68eac4772d51585c6412a8ea866f5889906f255c6339da1cac4b52b6aa1554a9e68eb8d493b6620f347532e342ccf2fc274f3aaa724ce3a48ac50210339254e33ccbf17eb543d861da5ac54f330cbf65c4cfd))
(b 137
(b 151
(k 0x4fc5984c903493ed312f53984a868eaab1724249a32589324f884cfd2f52c7539c9398841af4990954fd1f4b5ccbb9e88f264b32c49fa4c2c5ea628b9266198e0bd4aa92c3494fb848911f49d264931649526ea5956aa8ee8f356521029f2c4933ee3b13)
(b 160
(k 0x11f3947626b104ac4e5259a3a42adc24249ace2e88a06162b34ec11e79589332940c8531d1d89b4509)
(k 0x1ad7a9f13e6197ad12b493055d0d6e4ea2e499a257a424ec094a3e96b14990a68cdc999265788eac4bd1dd6e68d0e1e13e4ecbd2124cb1047cc493a58af2f49d24506588de5dd9c23d624897a24d3a5d8831dd5e37d0e1609d5797b0b2442555ed144413a9598818a44bd61a3a49adc166862428f255868e8df4751149ac626e7)))
(b 117
(b 148
(k 0x11e9120c1227d6189d03ca0e1689a4d7a71a7cd525c9909d245864c9c66a97aab1dc095489ae5e35c692dc6ba149d0d748c4e7e1227738c85a4863932e324642ad)
(b 160
(k 0x4952f474ab1a27e84faf493264c72c6ab74c5d0343c113174296e12ac32ccbd2661256c992acb37ec6c24d7a5698e4c835a7cfd1024fb44ab454b735d2b13)
(k 0x55b0cb7524ad204990adc8636998952049971a928b926e109198a924a85a9e49540898ab532639961174f9567ea3695226c74642f53e4e8912155663c5586e913d4890a5b892c251b42d1116f1316b313c9560f2b32140bb492ad669aa462a4244953a89a2294b0cb3034c955a558b72ae26914ab5cd5)))
(b 177
(b 92
(b 160
(k 0x23a68ab299059d251d4c98e98986fd35d15222749ae9110957a9a8e89ba4cab1cc6f21d66b106f9ba8689909485d24751356dfa15b47a4ce934d1b3f62abd262aaace49a4230f538988fad9a670a6e08fafcfd87515575ec132b368996bdbf4bf0bb7e8ee69d8cc5a1848b9cb32d31d31cc6aaa619234da5824686fd286b3abd2f16ed356e3729)
(b 148
(k 0x29238a2294b3c9930c4951d34d3a24c8b6795eb116e22aad1291cade867493e266ad4a62688844aca4ec2d1598af452dc202bac51e4189e438c64fb3cd39ba16b39d216261ca533486261dcaf16c5895e6f21c4555a94a925895e864bcd344d214e66291)
(b 151
(k 0x2762a84b0c9f21c994dccb1456ba3b130b758a52286fd4893e9c92670c9444d7a58a52489294d51d2f5fa30cb184cc40d759bf51348892d353567a62638d72c4b38499749)
(k 0x1aa7562fd43c990b358a52b6a625255b4c515286adca522d74e4d532c5556292a9213ebd2fcfd6592211eb7146c32b531129a6a7298a45ae6ac4c6b9165895649906163152cd294451e4553b4ccd74a55b9884eb0c9f444bf4ee4ae1))))
(k 0x102cf4c4cb2dd190895e88121cbd4fcd5454c730d9e5584c9e4c768bed0b08ec4e62a4915619668c8aeaf4c733c6899eb308adc4815ec75f6e91495aa6e53529929f615b67a8e3298880a04b34d4a4c553116522d72524c912428e22269d678f213a70a92328e23b8b7478c4b893a499ae59489aa1638cc2c7745497a26e911970aaa8eb3d7ae7))
(k 0x897393248c4cfb35d2f01331d7192313739ae7d9f4e140c0e793ba54f464d785a0692a869b9f62528ebecd12644a55f7198648b9c1ad75269a249b2e268f0b733df66ba4a8ca4e554d746424556e7264cb859da18711205392168a91268b2ce910274926989cf1d89cfc47626a1a92aaa4a8c830e12e3445c2204e32d5ae15b9fca51d2144ab44d733cc77d83cb8ccf42c9d4644e58691385cf1b)))))))),
(b 162
(b 99
(b 177
(k 0xea81419164f0835a8ca308d6a73444716741a464ae3eb997c081189d7675d88e17f4091cee8f98c1d65f91a4c3ac8e0fa3e91a560ea5329c23a3367a0a3aa0d02870459ac953ac759b819da4cf3548129cb591861e049120430986469224a9d5760e31d1e4d12dd052d48106b82902c31a25aa448e23b814140f32d75b0261a0a7523699a3e54a0a8b16a75a5a46cd58ed5430e5a9ca4e91a3e99b450657)
(b 87
(k 0x56cacb5244af5f2568daec871e208ead3ed579587d92c814b4918dcdc1fe9e14fa9c9d37137c1ace93a5a2ec6cae83023e0e36c98d6cdae6999a20b56895d071f)
(b 168
(k 0xaf5f4dc5ab067dc7d331dc619f63b9492d4c33ee7f23)
(k 0x49d674dd1f0bec7a7f1b0855dcac81a320af674fe3616b31aec835ccd154e3e2ecc33ecd561d2d11e56057c19871b47d154766e16a634ad051dc93093a0cee8d861cb6565715a6192641b5420b0d61a040ae7791a0a077789ec17e36a89a25795926fbaf954498f62f840b0cad25c912b90e24f2147d1b48c4e1d69711ca4c8d374152b105b3a4e8aa475f31857e4e9595d4f21c8aabe95c8cee79))))
(b 91
(b 185
(k 0x2830b27e8bc8d634dc1e5d68e97b4b0a9568ea3ca4622ea91e4bd41a9c658869dc57a5a6e82842d5f3ca5d3795a46cd)
(b 152
(k 0x10549557465675253f15260cb5334753714b549429b94e4bc7d2b08eaa5069bc5c0cea52f512294fb525093c8fb154795499f23)
(k 0xc360a845f25c3d52ba5a6e4acc19188122cc14bb348304f41a9c2b59a1869147455508e22f90653832b35ab691820a0b04a6a11c47729c833ca3a12d95a84a742d172dc83324bd82852b347d20c976785f2b46b23e9ba5a8e89795a82908ee91b34a12455220acd0cd95c751f4b4f96a9740a6a560854a05053e4653445094a8ba56c12da6e2a46515cf9345062be8cb050b4fd374851d48d1f4252e89)))
(b 101
(b 83
(k 0xf31b2f4d150cd52a449cea96c2c5a9a28f9f25ed4c9396e43a9eab9f621679154a94ccbd4744bb38792f4874dd2312cf9a993c10f4b7ca0653e1657d539182b9e4f9939dc91889284b5ad8962f51b2a50e0b5429d4bd236b296e96d54a92ba3e15d2d0cca159c4b68c5c156ce68a3e99844dc4286e24096b1b2068fb45171faa611f5a8fa6ad2cfb4dd2d45c408c27d9778faca528ba96c6cae8b)
(k 0x8bcb42a4b5569377da2cb38c159d175b9764ba3e3595b0b0c2648ce58942549121772b19e3e91847d3745bad5352c8948df60834b1a4a546d6e5311f19c7b3ed230ce961678d9750d48d173ec21e5691c7cb6d1))
(b 93
(b 67
(k 0x212c149d1f0c196a729289fad4f98fa4693c2cfd4dc04758bec6aab576489867c863de2939de8fac69b8fc8b0afc36f6458f2b1d9d9b2b0be5a95aa48ad4394a618409863f9b8ae0f99fb358f4ad638f9821e4cf1d4831846b254b10ad958c225a2411309435275559a24e5322692b2ad6cf1b)
(k 0xf5043b34fb45c6c958d68482b47e9b84d1693bc51f0c30b51e5760813c8fd4b1dd9b2b424fb3da362569b8f643a96199e2cd0fc57458ce531530cd011d4cd23e6687f3f1d90b48d673b8309e24b459ea83))
(b 111
(k 0x5f15d3719c47040a13234dde23da962a660c8d1f4dd1b52ca60f284c8c1dc2c9519852c6ccd0ccc67f084a964614323254ad85ab6219529390b0fc7ba59dc0ee7e21a2e9ba9613f5ec8d1711d0578a1c48a3a236938f34d10e75a3a2bc5c23aeb43af55219d1d414333ad1707940a1c5551d4059e619225495d4a1027945d1d2f54283)
(k 0x478da56b54b4fb24421b453c91b4ac3352cf12256aad07956922669e2a1254256a900625511ab51a2367921453154f14ad4a7f319220b52995291254a5861a2475859f20a6912148995a94f630c1fd0a7ca2e06e751fc57415013c922a50f27ca2ea9852be51720512a94182d48e531f6868633c5023d90644aa404f0d5a82d48e44c6cf12590e0b52391230c6cf140ab4ef25516bb))))))
(b 166
(b 113
(k 0x214972a485a3a798ce23b3b16b0919d2e8b98c15252be50b4744395a127891d097295f2849fa5310c61c2cf19d9ec236fb7999e7893254a2c7c93284a2e458b522d173bd4e1d479528793e5174748b54a0c9da3a419869aa0618cc322cef366121867db3ca92cc2cdf6574762ea3)
(b 93
(k 0x4ecf933c4859a7899e6196a236fb589def32a4509aa4396278a568a9462a4b119cf97d873b34b13c46320d1528c873d6771d1378a9f64dde2759eb09)
(b 99
(k 0x1869d843ade2e45818cee271863ba3a5722ebe471264753b438c6359163f8b32951d24df642587371169b9b28d8f63b89d9dd0e1333c9dc4b5e63c9528b2b83bcca0fb3b3ed59475028759cd10778f59e236cfa49528ea666195e2e83)
(k 0xbd2845b1e4a520ca90cd50847542e71e484bc4b3498f6c1078c250b5290e8d9620f6f14dd1b50878c2d1345c330fa50867371dd26112e72cc103556a9de61952a52343c5e675a8506b70fb354b72d93b2561e6759d94c45b448aa5605a4cb79b80a19abe5523c88ec6d5942d7a4cb9c4d56611d258fb551d50b5e916d542506a7))))
(b 154
(b 168
(k 0x83504b2a7294a31f4a11512252d2c94227f1f09f9de464fe3e89b3ca1077bfb0d46d12cccd1152154a59891a4cf14c848d272d284cd0bb31926a544b041068929c8b5d98218c41cfcb13c52e5089f9744730c1073f3651725ac631c7d46b50b74b62e1069ba8c932dd4b25c106a59fa8251aee3e53d715344fd6ac0a5aa2d251956539024e76419e54e5d8834c92e6796a1d51f51d4646eb)
(b 156
(k 0xa30a35ac7cfb0a78a9765189dc85154b5f713137465135197660a4f0327e89a92618a38fa4e5b99b0d14e9f976959822ed6b0b)
(b 126
(k 0x12b3f411f95d34eb5c53551c04bd2dc091b8902a39280b490657afadaa8cb53f75a8df68ca6a9c96a5292678c5c7d96e75a5a68c0c9296e75a030b)
(k 0x10348527225154350142c990775b92b13f44a42c14d52678946419d61f6a0ae279868afbad2b81807960d05237129c974d44194e4bcec55126304974894a53d36160a375adc6b3045b0fb9198290a6e4ca4cbb07ddb54d40d5942d0d75a6a65a0e2eb3028643232dd0d4990e66932459060eb45d1549bed3540d0b2dc1f71791a0d4ebd))))
(b 178
(b 156
(k 0x8b0fb24a8c8524cb714691154690972b57649840ced0951b3cc10c65191a3f9063d93244942499225b9f2c309f9e2cd4b94e11f46cc64cc248d3e4a724447e3641883319e28b5d811e1a8b1553b3ac3653f259d631c2546b5)
(b 168
(k 0x69294a330ca12c40c2812c52e4fcc31d54660ad451932649625981954a9f8eaa32dc93264f967bec51823e973094a3aaec1863ea35a966508a75e96eeb)
(b 160
(k 0xeb3e420512a896249d34c15c429abb44acd650875b982126eb224833454ebd0a3958688d641966a32dc9321e2e97a064ac8346c937c92ecf14653875c34892049354ad20895baa4ad3c4992c57a599014b49716980a5aa352c93040d2d06b1a86b5a56789a249cfd9f1d)
(k 0x9fbc50d5bc742a4bb29e3a959470305eab54e419426699e48be4d1304174c3122bd215ae2573b3e59e27ea52d5492f63b012cc166fd4068214b5ba16d54063a0fd43942b73046aa9c992457aeb))))
(b 182
(b 168
(k 0x40aecb1344c132d39040a8cb18e9865097a20ca368982d72926189ca8cf92cccb6489329d7a2251d32cd158bec47c99a4848d06a75e94a5096aeb)
(b 156
(k 0x2022c4b585aec933ed030817da8c10d51d6493409824a92b3e5223e542c3095a9e964352d4dd467c8833ed0d4acb530d76c9)
(k 0xa90cf54a3af910d54966818f22a5032dca345cfd678b73f5033057aeb14d5485292e81244a322d9e5989329d1522c912857a64c0440a825891764922618832dceb474a54ac75a4d03344a4a3a9da36a3a02959d681a8c9767848e3629d06b73448b304b4906a584563a894f53951d0d4ac86bae467ca4d7afb)))
(k 0x14679c0cf13e51f3d51319a4a94a969e67581f67a815b98709047dd6a95d9224996e2dce725d4a9688fc752d2454661c042f50d7c852d6f0342c29d524599a4992e9cbe63a7a8526171d3f45351d9c97b0d75881a04eb086ce50296a2a75d0493292cf1398699a5baf42055251ad24990a29d7a0a728e2e81436921271328c2054678a3649a767caa429e1abd9cc75f6d5))))))⟩,
⟨(b 175
(b 137
(k 0x90868ac52988a5e8e9aa42952fb4550d464bd0556231b56d6e9994f0308ba534b5ba2a3192f4a4c3244cb444c145d2609194b0cdf4fd1d214af32da2f709d5097a4486fca51145ccb09d9e8da42a6a54a22c32e526222b137cc314eb2a5e3a93e61a3ebd17a13b5d61a425387d2056f298d85bca5172e5a305)
(b 117
(k 0x1ae1424752c955b97a1eebd2854e6e9cc2a60a4897a50a320dd4ec14f99484e96f3f354a77bc2c11a1aa59225397a93)
(b 177
(k 0x2dc7b88caa60b333ec7b84f9733315e0a061ccd530538cf7499f2538e77b2522f6a982a064149f40c73999f35b1ee9e86abde6627b033e5c6254fb27c49bde528fd2c1c68f40552186950aaa7e673f355ee6e9730b016f4347aa4812852937cdd829f61028f31cc306f5892223d868c8e29490265a7deed1)
(b 172
(k 0x44616a93cd03172829aa949c65e8e75302c55e61bccf92452a1627b23c9354cfc41586719268f96e0d2f34a5032ecf74a9a203eabd6311244bd5c98c8282e6227cc6d21354f72b5295899a499c647c9329d7a8b2167196e53a022234d2751d2f5ee2dcc34a459354991c4917980fb1b63a16b1204b738c71344a72f60a9f)
(k 0x82c2c93344914051b3cc16f038da32499a26acfc79a0a22294c6cc74741871b94c150116edf42c1946f5896e408f344455c9b2961bdd3e4a5114050b0a6ac6168e9164ea362ce8f46e52f70e32de3a2dcc332e5305058a2e3649be55321)))))
(b 181
(b 162
(b 179
(b 112
(k 0x2a468986549125084641947530b7438b13391a3fcfcf92f41133f2848628506122672bda251a7c4897a3f8c205fb3af512799a21c54d225392f51128cca9b6cfd05626302a9a4492a489508e2409225e9f60974f15196a42fb49c486a76d28c18d2238d05628b)
(k 0x30cbd17146a32659625e9862c4a72f42fadcc316d0f96e9f32ecea117650986106b7195524a8a92f4c3448c7add5332cbd30c5ba7e962c45e96e8d27ccb60cc304fa84b12456e6184fadcc344db4a3b3abc1129f5e9966391a5d9051524892b4122d62db1462a4c312d2928df6a0858984c742cc35351914d5898622d8f41a7996214a953424ac43453ebaa727d962c332edb21))
(b 203
(k 0x5cac6224f9867d164cd142618fe6598e8b9165d99adf2f4126a92367e093b1aa4c34862e3f8c72a51620c8d28d3f2908db99f6619963f9e6234a930da2234b92c4af51d4c17c1a45f1845741aa4a308c8dd060f6a32f93e498b6a11fd6e0faab9420912250985860bea129d7ad9)
(k 0x8ba85230a9639865e87cc15722e54613fa198cd949dac3ee869fa6654d3f45cdf2852959c5ea46d927d0651d6c8b926284d9909160bea92249557841916a914f3ec354d5ca52d10b757986938b159d5948427d86a16f97a27ebd284c730c9329e4fab665952a1c86530b)))
(b 166
(b 137
(k 0x94b0c49e3a8ba52834cc2e53354b44a32ec2e562509525e9633ed3122c4be9e98af4db8896d2852f295313ed4529f2136e531b)
(k 0x63ac442d5e6389d42caf45c18ea18dca6425ea7c5b8d20c2c32dd5e6e9265650b3e44b603299081632fba9f424c83ada862ea90a188863a84af94a821068b93e8dabc5153f2f31cfb54c8b5ebaca9a368e9866a94242853e1a8329ca122d175e9114d43b54c9f0839aaf4a107f46d0668a2c266a3baab675c5d52b9))
(b 159
(k 0xd586a0c30d525c883435212e4d5374953acc75b62c86b1e5c9d6159619c6a9204952e67e4652930cb94862f0b22c445728c9d62f42f4b188a32b94a4c7319c71b)
(k 0x7d5c9b30d4a49f22c4a50d2bd116ca164fb54c711b4349543e425cb0c9a8a927c678893a8b850c2cd918ca334493949294351730d0b02cadceba5926318a7bae17115ec04e304e5625ea8e799a31b0a98dbac9388a5209cae4a98da531131e4216ef331694a5ea9ac62c4c323261a52b72ee9645c45b27185ea535b38cd109388a52718a9a0cb72c55268d2e2efb))))
(b 199
(b 162
(b 171
(k 0x46e43713e41c74f8d9d69696229a94c84af4b4eb2e4bd1713395e94c6cc7672842de525885baa5965c894adcaf2e63217b190896dca48da8aa6a5321a7cfc11d5e50a3646d72a58b14a51b90c5c2857a4d9520a76591aa194a1ac1)
(b 179
(k 0x133048bee4214e8d509b61b68b18d2945d62c72bccb02bac5476da0a508fe53af468942152e32c46caa631a2e44b464257b0c152af218db2bd2908f28486279f8e6a98578bf6715c7f2f5b24a47dc8473284b18b88ba53212bcbd31adc58831b0c8b79a927d94e1172d05ea2eea8bbeca130e0a152338ec5f1bc7f0ce630c7170a92265a7da2da2b9)
(k 0x137218b829e06c145e96731238ca4e1b6bd285330e38ea534b81a4259caf52ca72e5338ba0c3050587a665ba529fa462dc2a4b1a5ca4cb284c12e4a711e509d66e97b0551c479825097ae38ba4c1875324ca12bc50a5a8b879b28ca529982baa4c73eccb2c415e423e9ba33942c305754ae62ed1)))
(b 166
(b 177
(k 0xbd7d8ae5bead6738c61972873345b894b64bd305265c98e093619aac12dcaf1b4eb2e49e9d699a4ebd1577594299a4e63aa5075b24299aaea49c65cac70b01f8ae8338d5263b441f6bb5494261a826f98e1f6c39e80cc87b2af5731b)
(k 0x2f48d9b638d2930d0b37cc722d0f49cf99094297a6a49aa442d7a9494245bac46d62106f922d5250885a4d1b5eae421b0349d2f4192687896a6d212a4eb4344357a909528c9424b4a153e528385b0442942499a212d5e9631d3ccfb30c24367969b67dca636d9))
(b 158
(k 0x13fb49130b46d193ec30d3a29ac32f4a6a468e97ab73e552638bd45c3503094a4d5206385adcfb5e98e68916eb07dc6e4268a96759165e848adc2de16719a2a922cc74284d9070b2554b22cd157823cc6a905f5bbacd126c8b3352717103a5817eff0f30d2643da2d9)
(k 0x142c1909629cc3ce346c8b4a5192e42b6c143e660a96197a6ad6e2ea593330d213ce1a4742a5d690a7e8b9634530c48692619630d054c5d865e9d6122d536d2130d832985be44fd0f8a9e67ca96948f38d8b715257a372911b52c9354b8ca78b9a2fb0c656cb943517305063990d8598622f4b42c4667ab590d8588e9cd1743696c146dc703))))
(b 171
(b 117
(k 0x13af7414ff3e4a92f50320a5e9fedb0fe5e922b920a17b0530ce34868a38cff818f929cbd1869d38dee8507f198259fc37c0cb726c2f0dd06548a6a1)
(b 97
(k 0x3fa854d2744a5fe549628695e4eadccb0fe5491248ae4162af8690d404f71f48323ca14a45793b0590885534a14a444abc8f7fb0c41844cc5457fa52539367b919089a288234c14817591e23c832be1abd)
(k 0x4dc84af0574196e2d8de81aa44457a54a5263bac46d5e37858954ceb915e284952bdfe3f8b72f4a17582de1aaf16c1d9fc8f5485ba22670a95797a835ccfc5b97a0c2c32dc955790a18667254af088b0d5e94aa48990a7a17ab731dd624458bfc7f465053e4890897fa0abd3557263)))
(b 179
(b 162
(k 0x3fb0c612842e58644bcd2936c752bc908444c3055c9b69497a6195eb11974f986ada8e2ba9657b8c18f05509225e90a71a9c42898d9d425884f99d4b2ce90ca54d6195e19ca12a4af2242cab14f9229895a7da2d72d12422354d508c627d21949526d94b36c635e8234a62720c1a682258b6d927c2a4c34198d5eb7)
(k 0x61868b0d2122d292a6228cbec88bdce32f4eb09faf529889d7031861f671aa471962b8a7e3a4b46322cb130c8194827d425eca5410a13ec45d62525494ab722c812649d32c9493a90b0cb905392cb78ea5257af5b3053e44862208b88ae4af2dd414b4c3484c736ce38282233345ae5f207daa99ab93dc34b0d19264d538de70d))
(k 0x3f9733315d8b037572ffa99b29e95ed11ccc15ac6f8799ccff6c9d6869ef4b007e39c457aa9a7e6c94694d6e661ae833cce343417a834f917334bc419fe61982298b729a58c7030a74fc4650da5a7f3341be4434c3454fb3546bbdce327e7ba530321a143295b97261a8eb5bfd063fcb927caf5184a5b2c34045097221aa957abe94bfda323)))))),
(b 172
(b 114
(b 179
(k 0x55cfdf6d73a5193c4e708f258e641956c1a2a46a5676861a747308d8ea0c4c63a9b9ac7578a0ee30b1888ea8a9da4ea162b383474438ea48db4262498ea351571bdc35906989626384ec752f29c7145d1173a568a96b05)
(b 89
(k 0x137bdbee4695a6693415131cc83048cc7271d5054dc734992b49d1d59dd248c8b20c6b99bc4122ef31dce18cef4a8539cc3be9282a4d133c8e708c415ce634cd4b2ad621cc1d6ce9f8b69311c105a2a936793a6a9197f5267e6350de25254b3a5051ce898c74c55982a972f18d230f702a0a415261190589807dc69d31d3c3a5ce3269d319ee186f789cfcd70b)
(b 71
(k 0x47d2344c73089b8ce6a89ae99a3e74a474b18c4752371a2aa89d2f141477a427b88eb9d1347d49a8a5a11a4eb9c8ec4c933bc811d54932e7e4c57361cc73c52d44d1747e0b0b)
(b 188
(k 0x24475234ad11c713c49520c4e92a38a56c30e14ae96859e25909d3ba626394f05)
(k 0x296930a758a4673a030b1cf2b13a4196af1099b1ce785aa69ba46107277891c4a8ea3c902388218c6652558a1792612b319fcb744d330ea73a4cee5a81cc749306361a74791d4b541841a1649b2ce138ce92ac788ee4192b1d091b8ced3f92685a3e74cacb212b3f90658a66f12ad1f2dca496e3b875244b53183cb5c9d41c2c8f3f)))))
(b 118
(b 166
(k 0x4ecc5153c4c71f48125685a36409e294ad45a8d66384d954b531d51194f237ce236863bbcdf4acfab1)
(b 96
(k 0x11528c951394a49545d1f7792b79ac48dada789e69184a5e30745efe266a318e568721294878a56ad7996a6f8b53c46320c934addf37063d46168f9c67b9ae6f8c0c2d2b38c5be56f194c9471aaa94996848b13cdee83a0313)
(k 0x31c246526f83c9f49137d63392b410e7f798f107f21e7e3987947902f331cdf58cacaf0f26b96e499be1227921d130959fd5ab13c5e6cb0b73c8c73dc9b1cd292448f58a2a80879444916b9beb5)))
(b 110
(k 0x216b1475193bd2929cb32448291741c23d463982b48eb8d263631bdcdb5893a40a520ab47c2c7f2743f87d58922408594e9d2079a4c2d2b3c4eb5110bbf8fe8f82a9fc791cd628a841c1d3b3f77b1c1493cbbcf720531414424f223ac5158591137d19204918d88da3e7f1d491204730fa771ed46b7)
(b 106
(b 120
(k 0x95a163072b42e7e99bccf12162833f44473544fa42d1e78bbc1f4f31ad153a546283113a5158d87327616f70871ad36238d240a5a2c83cc2ca346c9d2051e2a30b4b57137c2595631ae2399471b1ce6fcacfb05)
(k 0x3ec147786b39a3612179bbd0947452d571127ea58e64451d8dbdc37e36bb8ce2186639c14fa498b5c14734dadcad29c0f2f33c6228e9027b81fde6a3709be0f2f306b858c651aa2ef4c4f123a85bdd3a0d6f32047d0f33ea163c6124990b4adbe949e435926958fe439e29d82b148f))
(k 0x42c39e7265aa2b73c52b31442d3af711d7b8f2959e20faa3254b3535094a4a50359a53a55a449f8f324d0b4ea36829e56ee3)))))
(b 167
(b 166
(b 155
(k 0x26695a5e9b2f42575750a5f290b392cdd0b)
(k 0x3cc3cd868d90a67adccb236b53149b8d685a5225a8e9ae3680af40e6df508adaf4632d6764e96630cbd9585ec5d1d2ccb547ccf8dc5429c83508fa598ea4e99e359126192d3bd7ac7063a16df1fcd6459369581b58e9b42c6b15f386b695c6c862cedf30653cacb742c102c74d96a389863f9e75b2f4e61bf0b4a55757d1754d37077a6cdf5bade07d77dbcfe85cec2becb47dbe8e99e5ec6cc6b1))
(b 154
(k 0x5a9fd8b2341293f9e56a5794e830d75e9c68a96a30cbd94a22f127e46a4a075c5d253f265252923fac67b94c2c4dcc53f8b794e859fce602aca4feb12cd1f29d372b0314ff2b42ccb589373844a6df2b1cccb47c8fa8a9fc2d7a1293fa476f47c5fe7ea491a3ec2d6a48c12b2d9485e9364ab747d1659627add5a99f3b1cd6e63)
(k 0x464098b5c8180ca50b8ca3e8d95b46c7f29d3d47d157d91abd37cf304e9224090f019489d6fa4246d2117a12a6306b4a9cd6e639c23fca5f62571f20473445e6c302cad48126e0279a3a7084fd7a5295a59b848131df6cf04ad3a7f9f94214a8d962509cd0b18d6eb19c267913025c6dc2419e2fb5e827e8bc6d2948dc2fb274f13cc79cad86e3)))
(b 182
(b 166
(k 0x5bc4ce920c9347c9aa3e05561a8d2733cb5284e94ce529b97a84a5e0d67324ca120e2f5b0c3899265395e6296e5997a39c8350a5a6e8b1544df4a4bd8fcec0c78fbcd366f91f949668e9d25ecac5e8f23f8816f99e7494225262a85ce3cc79bdd0908f4eab729589663dd29284df30d2d204b32f58f0b040b3dce4e946619961e4df5a840c757a59929204b3155b29c29d8ba40a628fac4c32f58f1b)
(b 158
(k 0x56c12674d95434ce7e0bd70cfc5eb2ce72d6b7173b48f16e22f5b3a4a74a4e60d6b12d41e6b1ada66c33144767eb751c4ca7847626b1162e73e861cc5132d51531ce74789c996c30956187d58922b72acef11361a3277847c4d968eaf477a028e9968cad67f0b1468e996b6870a54cb44d5561847626b1638204998ec4d3132c6592afb4657a27a619ae6532d6b1b)
(b 164
(k 0x4aced54d1748c9c9ce7096b42e3e8e81fe934f5b4e795ca51303fc7d4912b7996f1361b7c1035b44d2924586509666795b1e5134ad7a439cee9)
(k 0x2e274b0cc531ce732c17b4f3198e929ce55a562ace731c2474fb6a927398e5213255af549494f374bbd1b1568582c63a5aadce1264df09d4ab0c2928138e3abd3cdd265c24ed13b4551145d13619668e98e1968b98d3747d6b4754b44d7a254b7474cb0819185532d392ac8f2051db69babd31e36fb))))
(b 166
(b 179
(k 0x53d4c2ab715e9625a966aea7aa49c2e930c5eabe40ac66b865dcebd2c4b59898737074d8e632b0aea7abd2d6625198616a448ec831aca72f58e162df2148138c9d264af32ccf025dc54e44942388c65255d4e53d1654491b4535af5cf672ce5553d5144f6ce98aaa67987993687dd9ca138cc3b8a521ce7daf4b1ae873af4b52ccc333e921bec72dce330d035b)
(b 211
(k 0x162e32ccb531c30d465898e1625a91c2b2ac5b1cc94a4ec659026dcec75896e599c6619f4bd0a3314b758986598a2d5d01217635457a6b074af4c7418f23398a5b8d632d263a51537d012cd3726ce6a1)
(k 0x2dcb12d47d58c3ea4ca12660a193b1ce74cece12949cc463292b9956c70e9498c6e7b1c2c24d6251a3e5e986514dd28529988519276357c49a6ea18a9631f4a129caf73cac031b1c932cd8d626196a5e85aadc8aaf4cb30cb31f459a667b97ac7a888fc54e74cdba20c9329c9b2d4b32dd433b)))
(b 158
(b 179
(k 0x2551d98a120eb09a4ba458d7ae732c58c95110cb618e31d4a7454892dccb33d7afb)
(k 0x58d2539c9483bd8c6b2d5d2498c35ed132d66662a8c545f653a26c193f0a739926b19ad4394a674b13f8a99e46513998c331cbd4749326c83106b57494f3b0a38caaa7398e5e9552dd5613a63ab4c529c35926988c6bd1f5c207dca67ebd65880cfd6b5b2aaa4a623bd3130ccb466a25a96d39d5b15b2553a65cc5492acb5b185abbcc332d5b554e70818e9871310212abd73a6a5aa3b310bd73c667f0b))
(b 160
(k 0x1c2cf0e928d1b6799640b0cab15b49839d2641ca537a5a760d6e174844b851523a398eae3095319568e99640ca636bd)
(k 0x23d8d394c53f1ad192aa22b7d50555526c65fd1947d499fa97290b54097a418d68d844af4812cc79264cf06b384831cc7d2967ec37198e266a35844fd7a9c96e1493c9473f4cc731656a55a5ae977c24df4442f49ba99be14977e2d6738533495192928f9ce92d2c5596a9299e70d6c5a986678bd49a1653cae5301)))))))⟩⟩⟩,
⟨⟨⟨(b 154
(b 165
(k 0x13f0b0fd8ba6668aa6bfa228ca0e2f4b15fd3395a1c9aa5a939e686abea9a0e8b91942e8611150b449f42e564b51150d0d10f2b99ae499a16949332952d6792b08b96ccd0b58c945b84a48fa5972b73452544542679da2528bb3cb73b5461a28714b4aabe99a3d635b0fd61a5a99a228b896ccd5b3f50b5884a6328ba5aadd2d330f38ca2e12b814b6534354d6e4b55b0fb90a224a9e6949872b42da2ab)
(b 137
(k 0x79d3c2ad6e24e999634b456b69290eb9c5c99963070bb4e52558841a95d649893658635a8832549f10943a84b5688419131906f5e90e4a88ca428b5893e5184a97d6f4b214e54cc16ea1c65425a9aa96bcd571f)
(b 172
(k 0x11f0c35297a5c9026aa3e932acb5094d9e4e8a9e6a797152c9f2d5398f94b0fd49d06ab23e160b94fd2cab11e66b70ab4a91a5c847d023ca5c47ea294a669f4ad6ad11869c89547eb696a221872b5452d444fd4cd0e1f94b504c34e64a4457247cfd1c48f4b55109593a5696a6711558592dcc33b5114cc47d224bae56ab1)
(b 186
(b 67
(k 0x41adcfb47d274252d3b4e529a3b56265a02799a32b27e2d5538f96ebdabe16f172c4519da4bd1eb62bf5b22657072b6a08a7adeca4fe0e424a58faaa2c68950555296930b)
(k 0x10b52d24c732c953f4d133cb122e4aa0e8f98e65a1cb50b7859f68f96296aac2dd125195e32c5147cb734428602aac2cb5a4858c5d0732cd11a31f438ae96f4b20f5f3b46117d61a3e3ae0e7d9da950ab019289f49d15464fb4b4448bea09e696c7d568d))
(k 0x2c5074cc999f65bac7173cd270b5799d625acb3ad6e95a2a589155592d455a31f2b68ca5aa1a2a7687ebacb5454b73cd2b839a212ab912aa6c94b8d24bd16e4faae1745)))))
(b 160
(b 181
(b 103
(k 0x2b4913cc15e614a9225e93eb72340c248c6ce5318d53891ae308da2c8d569114a8e23e8e5484889764aabcb2b11754b537468adc256352e52a89d66a8db30cd56c875485092543ccc6b917adb294d32163689)
(b 193
(k 0x2373940ac50f28c24c97c5946532b49f17ea1840ac4a5234b927e971d32ceb040a4c475896e1ad3e41af42a707879968d83ca353f35541184a32fd021215c926b17c9d695272659d6e5)
(b 112
(k 0x25aeb3eb3d41205311acd52a258c340e2a3679122a644ac6ea4c5113552a272b14c52d1accf2dc835e93f1b05f469264492e6a94a7292a40922283394b5535451d494a0a72a5a7ea8c4562bf)
(b 184
(k 0x10719e68a34914b4eb3546ab6433d0258c6c1094ab45628e99e6a946bf)
(k 0x2fcbd17ea9a3695394d93aca327c96a9646aa23957e6a9b22b4d92449727ca32342555ebf43dfc8e92a2247518d7a65986044b0cc6812fd4630cbd1c47518d3e5d43161a389124697e871215199e4b812341629652a2549736d126358db413ebd759627c9ca296ad06f3588ea320c972fd02529962fcb146cb6a728da42849aa5fa04063588e55e4fb44cb3ad2b5b)))))
(b 193
(k 0x9f30c1e52a6a9725bafc11e9f5e98715544256426a92655bcc889268a9ca83a36849b69096e24c545f29cb148ba0edb0db254c721396522e2894847930d1124ce579ac43951543e0e7ca128ea42868c1424d35a4225095ea7c8b51e3681926e31264748b46d1e51c632e49308963aa2ada04c3519f2183315165195cb71f2830c640a3aada3c9352840c6c8d40d070bd4091e49cac5badf1d4f9cacf)
(b 187
(b 131
(k 0x5f0ed5ea1c8f27ccf11b18c7521d0d5e97e87abc971299095e5caac1126f24d0d5c886ab486b145924c1bd5e44afd2133d164792e17249a2c6d25c164de87abd2ab1)
(b 91
(k 0x11545c5b25d5f43c28e1e7692e43972296555895ebf)
(k 0x2e63655435151c44a94abf19e21adb589c64f972314ad3cccf2e4712fc8f2ec9710f52cbf4592e6791e72ac4af6f2526a823db71b2350d3151558a0604fc6db75f52ce53150d7183baf4b12945894a8f2bc9767877294b92c4e52bd7f5b0953191a23c7721c971c553679e6718f386890a1d512e511354c32144b90e5db3caf8d82b94acf040ac4aeb9186af3957f47)))
(b 179
(b 211
(k 0x2ae42f30ab57906769b65ca1269adc1468125db65c890bcd5688ac4698e67ca1218d562bf2127309156d3408ad60857d7adb2ac9cc254b2bd3ee304fab5864248525556588989568727d7257cab0634a9126f25c9f57b442c51e23d464b852a3ceb2f53ecf)
(k 0xa4a8ca4ada929725191d2fce32bcf311eb12b4b9358892bccf294a490292972a3a3816e529f28cd320caf23d6e0b6ad2c42628d4a8c6afa4a4f896af112569224a93eb968d9cab08bc18f338d2959cd30ab58e0c116b1c1adb472b861cb69f20caf494b943cd31095e565545159fa2ea3aad6e10aab1215886f44abc9727c4fb3c98912679564fae5a343))
(b 177
(k 0x2fe0ea9d1d51454d14fc9486ac94d1292928e25fca55140ece86d2c4fd5198a42c1a8e505218a86dd14afcfd5124b4b484ab94d0c52d7e90849ac53120cab27d21689aa0775793e98a34a540d9e0af68af4cf2c5071a283d7cab095688ee4f996759574b34e535b)
(k 0x6796e8ca53433451154d154955b4842957eb396e67a3a818bf4fd414e52d48425b219497f5ba39a70743454d7e03baff1e5d6a655cb503364595a25ba8f31486870f))))))
(b 133
(b 172
(b 106
(k 0xa325c931ac8712785a3c14d2e2a74747a162a6939fa85a3cea628d65b92645d1b3f50e2ec5f23d568112b47926444ed24447a38d67e84717cc51ae3e8b06348892969da5b4ed4ac55a5691988ea1c739494ab475ee08f318d69124cb71b586951224a9114596e3c9464b830a5d6ab9)
(k 0x8b9b90255a94f708f3aaf47e8249d4f34a81dd6e731d4933954a7c95ec32e40334098c14e3e7ea16488eeb94b96e55946b5))
(b 184
(b 106
(k 0x46ad4911f48724c8f0591f51a3a94a3591e256ed3f48ec1d1f5fa2c378d2308ae2492e8e9566196e18c8f1acab488455dacf24517061b3a6e95c1cb724ce695)
(k 0xf2a517e3e847cf92c972af1cc8f468f24288d23c7702cbe5164b8ee3c9262551ebf529eecf2ac888ea8d823a6720c6b4592acf24cb724475469720518e91e2eb3c911d519504b91241dd1a47973311e57ea101e476838ee48ae57e5b8ea1ec839dc591cc8523c831d54a55946b514293a0e4baa6a3a568b926518a12fd0b45c286528f0972456d5fbe52a579cac3))
(b 178
(k 0x3196aa3214bd244af284932dcab08b7988eca5115152d37caa36a36b1044b6e36b9252489ee409be089249ee38ca51b37d6247d1746c714a48933d4228d293dc8f284b15a9d422d625aa526191267a9441d1f5c95e25c81474b523c915896e222eb4748f30cb50a23aa043391640ae54224d112e48112eb530d4abf)
(b 112
(k 0x5705599d621d49728cab224a11acb720ea68d2d409ea1419464b94d2bcab424a3588af25d9f1b0124cea1254914584abad5e5a829a841e4ce84a3ab52552ebf)
(k 0x87956a12d444ab622d1b234e337c712ac790833a9cab524692a51be0a9cc60e972bca3318a28d8e525cf92d51d9b831a2c710ec7512eb546cdf071849e66f9463aa069205f46a2d5b2449546d56b117e05358a5c937c96a6f80ecc69724c3a8c68da8d02c3)))))
(k 0x489a56f511648aa7cab3dc13e93244af9487ea962a27cab79852a4c9118c8f25c6d204952dc875fb0c08e4fab48d5c92e9287291f053769e48b5c986318ee975f91e5588d27d6eb5)))),
(b 166
(b 83
(k 0xaa7f3bcc70553fc243ba75170286671773a5a8ca2a86a0222e94b9ca33fe421ce7d4c4413eca531ccd97aa4154c74289386a12949428092f0578d91e6a98f17435cebd)
(b 93
(k 0x791556a3bb444e8f2389134499e429273b98c849e63f94a142cd5899e4e9cc1559a528fa930ff1dd6aa3252a9a76afa6e99a366b)
(b 193
(k 0xff2847d354f128c1e3092f4c74296b3d15f7fa129a850bfd092acb44a5f66388dce4857fa2a6a9be3fcd59aa9490a2635a36509e2638553bd095abcc3fe3625690ca6268aa061263994a8f256689267d2829098f1b3543992635a862ee7)
(b 73
(k 0x12b12b85a5a359e28aa075746d132428997a3593b8dd9c9994a42a925e895dd4d546cbd73c5c1ae76978979ad26999aa23c6b519a278dcc1acc99da56689e217b6b4ec858d9434ec7fa5757859ea0c77b9cf0b4ed2b524731297ba12f19787bc340d6bd9da564d9a239a36e72962f871a295a06518d118ca324e2e35a76162d128c770ec549466b898814bd131ac5b216375f)
(k 0x67588d70b49cb740d1345c42dde67a1289aae818ee6307793a2e8999e3f8d6a306899c774d8d607d67ac43f2dcbd17a851dcc613a77134811accf215475f12146e5284a26abad695878af4ff4ae1635863c2d1b109a497af19791b1ae2e073af53697c2d330bd93bc4b531d13b9824e7f4d88631d6c935dc6b0ff6791250844bfeee35c6ebe5b)))))
(b 131
(b 168
(k 0x18c7952d134d4973d494a324a519484a379a2a0f21aa2a51a15211491aa541e49651c35c62932d3ed0d7fab4484959bab6899927fa927a9213d54a56cc711c25a46791cd4b28c9786ac43c9ae4e9ee7fa369e88fd8e0244d4a50889a6f3f3d5e6b5)
(k 0x2752945cc733c952153d094bce429199e19e94ab4b1484918bbed3513f24e527ba267aa827da6a97823a9b3f1ac8f46d2979c34274f389a829a9de05541aa4773be5267c044b69694a568aa4229b1552d194a4e78f89498c7957ce79185352f210f24b95251b3d4b8d88553419ea4d7d5a8cada7acb450a425483eac48528d9ee74362eff))
(b 187
(b 162
(k 0x1e7214b5174544b59e91a960e69b16d5f48d4b1eeb64b5214a51724d159b9448a9362da1611f3f405268bbd41dc5b42c6f4da96284cf484e60352da6d4b49946e714d9f96d94a02ac949778ee78ac68babe26d0b4647d1dc2f536b1a368f4059e63)
(b 164
(k 0x4e99e50cc426dbec392ea5889b7d3b5364679c8497a266793b193bc0c7213c9e273af448d5f31a9630f674bd230e74b57dcf29)
(k 0x13679b9d19454e322a4dbbd6306344cef8ca522426f4dde673c0c18e46a5929739aa51894b9de227f292c4d557d19798b13cca32f4f177c342274d5499e0874b26c8f24cf146ca3798ad2a5418b831c5c7352d2f24c5b02d89e9333c4347c8d7a3cc26ac4a324ccf14a4d8fa738b68daa424e1a2a9ce67af652fb)))
(b 117
(b 91
(k 0x97a3286a869da6ef50359bd1e9bc5c39d7a7aa864bc2c3fdea1f9ce0bd278f25296d1e3182f47e6323c2707e0993c7b1fc1e47e319ea5b4d873c34ff405092745535c8c2551e7789e2f5174a50b37d09359e713)
(b 67
(k 0x10b46c5c6469da2e2da6e2db3f8da53213c412344bc57a4ec9748d3f85a6eef15b2d8b1a5c6b85abe818227533f23c4fd4944bc41f9ae469b85aada7994b3f1c6c71ae37091236a50b46cc7449ce03ea94246925cef3596f13)
(k 0x1e71305b4a98e35c241ae6eff01f9ec6791886238fe258a144cef07c34a96899de233592f0b16e3d44267e97a46b7434b64c9ce4ea964b8ae3788cbfd1545c2dada4b97b09434ef35bc456e2e0f32931d0d3ecff25e3637a0689a164a53f31d013c52f39cf54650b44e963cc2275f8a8aa5b13f61e2e8da6ebd3bcd673)))
(b 110
(k 0x3bcf705358e3cc2cf17783cc84f14a5be6bc344ea46a4a826383cc8653010536272757d414c61a8fa3297a6e7a83ccfd0128e428d942f311948d1f45d1b4dcc6a49427abfc3fe3e8aa428ca266b93a9e87b9fe63dbc7fab5134a5211297f9de6b9e61a0c6591e4df09c9a56294912ff528106a31e5933f23e94c346d4c446d4658c85e709)
(b 194
(b 75
(k 0x13c95848ff424f247a2e5b12181a3606707e7f1b45dfe89cdc7891746d097f9ee7a9f689a9626e73ca4a13d513378954bac48315b858fb3fce78da068ba26788d61e28dc251740e6e21aa0c2d1b44c1ae168d21b03a5890c0cf545c869fe73c6cada967ac2d06bd)
(b 89
(k 0x3bc7933ca30a5849ee7a9ce126518c66f86a740ceff8da0689ae685926a580f24b058da27a4c3b46c44cfa43244a39183ca148d46c95244b6b720c4a5177fa267a889ca5f67b8899bc5b1e529868899e49d80aa41fe9549a12808ca5099e3ec654d839df6851949612c6b16cf14887d9ff3f44c651fe84a9689c3448dff0121a7fb9cd2bd)
(k 0x16c5496e4dc6c852853b11d4b1dc7aa2e7fa1a0fab784bc43c8d6338cd1acb68692e9329a808679542d1a57a6f92e50a1263a0c3b8d6a307621a364a8f125489a12779f4d53199a519260c6f5434cd44ca3354ee424df2f444cef01454ef4dce728cd60c77bc2d1540cef39d0d295069d)))
(b 96
(k 0x11773ca4f3073d34bd2147d7b93f7799a8da5a6f9e70b146778c6419be8b9cf030349ae323c97a739df011ce5ea320d2df909e6a0a5238cf73cd414a62613f8598cbd2dca3144834b5df0d14d39d3d7b9de81873c2d1980a6e0959bc5d313dd014a4f54653d2961363)
(k 0xd2df3cd2933a768badc0ce734a94a7d9e680b3c46cce3995a9d9465289bbfcad8ba142783e518b60b70b3ec83294a38b82da6d013ec8521aa43ee42809e67790d3ee52214cd56c95242e7525017f9e4079738db311950d1683d51a931b4cf1348a9fe39a328da26857d845d217da1453643014d44d5c6129630d115428ca46dce86bfcd2bd))))))))⟩,
⟨(b 167
(b 82
(b 166
(k 0x1be4eac4f104346d8e5f8c70cc5325d1d3c4731bc1e5866b1be79a3e869e28da3a7f58a6c4a49b798734e90e1e69b475628d966b72f40d69d5b87342d7e8d84a4e6299168db7cf32f5625aa9c17a95a3673538b71ad1b4d89b12c4062e79a5e25a3685a3a899cc45eb68fa16359fa8d98d3abb)
(b 154
(k 0x6b1cd0d07318d62539fac533ccb2d43f894d8d0b29cfd45ce64a50d418858164fe9553652809e690a1a9d31aec42cfe4a50b3d84aa0c7fad90e10e358f29197729434b131adc4ae6e3187f5d867cad3347ca15a94e358ad8fb3b2846b21d6e9b)
(b 146
(k 0x434a11192652b0737da5685a7b31539e2bf12b91a623c88eafde22631d534df58b14255372887e43883ad898ab49d2c53756cc611b8ecc53956e26b723a3591a8688e958733ec7f42e7e23a634350b7e9361534e98ca74ac9b3ec2530f4769685ab69c9cd7ebb)
(k 0x80ad4b72ec4ad5a87a3e899135b9424bbcc18d2256bec26de680846d4efb4057a509be5ac8429c9b36e120a75eb5e025b8262bf56e52a730df66fc642ee025397a5992e5ba4209b959071f7988da4698a9ca53c46325df6cf))))
(b 110
k0
(b 92
(b 154
(k 0xb12dc425294866f5b18d0b45c0873f9cc83ad8f62b6873149b0879ba6291a16b747caf31a7462a76418c685b8457856d0e731ed0b27684a1635a6e635b92e53b2c0febb39916318165627f29ca12ccdd25caf9487f2ecb329c39ca5372b)
(k 0x2dc26e42136b14c495a3e4ba62899425bca586f32f42ecb79497a53becdb37c1cd4e079cc55b539cc6333caf2757e2c49d618632753f3f452df6ada567e99e7320d7607b439cd0f0fb8da4a9b98d5b061a74e687c4d6ee3))
(b 106
(k 0xbb29cdf012d7e2ca9c7f3860a779fa1376f31cec26ede25894bbcf344426e7f1ad363189705c5bc415e0a1e682b14cf1e6bb3e4fe20a63a6c829e27caec9715cc5998a0a0af35252f3e63e4150d09e7f0cc730e69b0e379afd4f2b)
(k 0x1c33f31c5281e50ea73c4af4149971afccb3bc275c6829de3c90e3cc3fbbd051acfd2fd32488e6bb1051fd4e7895e3195a1de9d4c882c7511404ef434ad3ec41486af46996bd)))))
(b 172
(b 110
k0
(b 87
(b 114
(k 0x579571f29c8f9d23dd3f7ca62223173f4e9bda4d130f73ece33a54e4195a469211a4734448d3dd56578a09d27ca9c8d274af07129c7d234beab49d2c8f84a4b2b12fca736e228a853c4602989d2769c67785fabc8f4b4ed071afd62a71f60b2b15a4b4e311f113b562939334ac931ad5ef1)
(b 106
(b 124
k0
(b 120
(k 0x12b4152d3c467524912b411f133c55aa58e6f7047bf54689a7270a0a7c9e228e99be51f3c4ef27e9ca6690bcd3d37e5711)
(k 0x7971bcc910309ce9613682b9d1d3c453e72989e29fbce571113339ce32452937c4466671c14e94b6567e9de7b879b8cad244f94b4889e7333a5e2bb28c256f38f84ea563cbcd097181b63b513cc913f5ee6f9335aca88eb2b4b42571d51b8c673b4f182857384931ccf918cf10798def9155ce6f9de2a27982cae22c5)))
(k 0xf33f47e93abb24cf1294af1e65698a6b93a1d2a35d9e24995e14e935fbdc11d89a8d0295818cf281089bdc9151a569d44576349e24992a5794a1269113179a22791249d3c4424f2a52bd055fb8ccb)))
(b 118
(k 0x3aac4a335d353dcc713928cef3c963091063996e4998abd094bf5c6044d7b3f3badcbb454b17b94324c7b26cf14ac3aa8c91a16939468fa566377a7471906499362569b525133bc8f5881269b94be50f4ac8f38d5a21f4944d2b10f568e289a57293bd46f3)
(b 158
(k 0x5357e2628ea74795ba04af0e62749352c7346d6e5fac4ef314c713f7993f504fd3cd6e6289d1446f1d47b18cb15f8a4aacbf63a443b696298e66297657a2a8585790e6b2ec752348ba7e93718fd20d1d14c7318d0b44c43902898e63ac6d6ebd)
(k 0x31ac4ed25249a2afb0f3a482767e913f42dd62958fd4b52b5e996591e682605414a4b34b4524638594691a56913b448df6bd90bbd31051dbe5d9e6fd1e4fb3c43cd223cafc5891abd9882cc2d091a47908185bf40e556348f287a3a4cd231de7ec2d1352c7dc6d02b70ba77af642e3)))))
(b 158
(b 179
(k 0x39c831cf3730c5b491749c263d249d96e55a9263987312527199e4889d33d6216e9b28d872516e555314557a619365198e5592216d5395ebd244a32ae52fb)
(b 116
(k 0x2dd02a726c30d3a57a16631362b6992448709994bed4e61889a050b5b9cc15ba0bed7a4299e579366196e4e96293)
(k 0x16e49ced4b1cf0b28c2dd2639ab6558c685829aacc522c2edd25ba8c2625f5b986932c885946ad2bcb735d8c639265895656d3b4cc730c70b3ed760beab32c870319dc874eb0c41956279463587343a0417e163b89e7da4d6f3f0276b6835d8e64592609392a751d205493ed135b82de96732629353856e9289a05255184c6b6e33ecb152ccb31d56fd)))
(b 154
(k 0x91063aad06408e6658b1ade76e92344fe3e9ca2a4ee6e9985596e298c639d8c969065bd6c147634e9c33b74c254b1369d8b331cbd74a9628cb3384cb2f46324e52fb4aca0a728a8d65da7e524e716373a3eadd04c318f5552e530b)
(k 0x1494844ca3e8988da9ca398b8cc30b16784e4fab694a4963a70851d8d86e971a63090409554e31926123292f5865f90f4a54d504e147426612bf090add0255932b30735395e0e71b24dc261af5c6fb))))),
(b 91
(b 134
(k 0x4ccb98a896a676b4ed1149e0af94bc436125c94e7ba528c97f23084a9e5a88c4d2b05ec348d5597e54a12899427784b60aab3bc91426530b)
(b 146
(k 0x584e9849ce8c8a182a7a9588acad3f7dc5c20e7e4f53f88a3a35a32828a73ed052a53f2ad3d52dce143174acb34fca98abe486a2a77a568ca6282897c14a14acf33bdce35c2c508a11e5514fc2927952a6a86bbcbd849ce3597e2ccab4a5117b95210994a648522491252a507984a1ab31aca945484932548d655cfdf723)
(b 174
(k 0x263174fd150a18ba5e939ea15250b9df28ad6c285526b92a59a52538a18acec6ba2b2b12a2f4a13bdce8ac2c3edae142a529d0b1acbd779be54894b5def23)
(k 0x4a6468aa0235a0aef39cc937c326024c811323265d279a2b0977885a84994560b2d2a4f714e599e66495222aa94ec6b1f4eb7b8a14ec9982a0c80835a2a868295d74939d3b1ae530b3cd2d779f2226a9434b32ac44d5259957157ba44485f21d29dcc50539d3f3e4829de7bd6e2e2528baa4ab2650925286a2aef25286b2427f0d74a3284890d6d0994af646fb))))
(b 83
(b 103
(b 171
(k 0x3bc4a5de5ca1275942954141a4fe3a93a46b1c1329d30dde5497213a46ca50350b9c53dc6869d67a8a7c6c8d4bd298288cca48d435ded5)
(k 0x4cd4b48c11dc67c8a59a4fb8ba5e79d6c415128c9f60fb42d6ca1719af1b2b626a364483e5c63aa66954550531cd25c9ae4322a22aadccdf277a12639ea938d7918852848a98e4cc24b98d82f8870342433356967f1de50850c0d233dd11739921a4c920a46a84e36393748d6b20a7d9f31b52daaa7))
(b 112
(k 0x46de680a12c3212d53ec2262a81bbc2354e5490206973c45092cd3d234f3508c705)
(b 94
(k 0x1c46f2d4ad37ca91097196a6315b6b8f6a59e68d90c738de5a95a849e6509fc3f9e66b8ef254c7598739aae335d52571e6849de42877b543926d6673842a752f549430b0e731e42849de13a7f4245d37c424fec725842c2d07424f6a7)
(k 0x314284a9919668a9ce56b2cd538d052d411aa135cfe449e60573fa52ef285191ec794e8511d43cd426f9ee4b35d0b2348aa1690a361c6758495c79a2a7b9f680a222463fb8d0b8498d5a1c71535cfb404216430544552c3))))
(b 103
(b 171
(k 0x484a13bd112a43adde6b8ce7aa2323131435c664a2275848ca691445de954143bd8688a0a96a1256905424ef20a77ba51771b1c55d22222a75e95a5484d9eca11a5863bca140dc6e708571a7a869d67a8948673d143191ec694348d828199ec8d435ded5)
(b 179
(k 0x1ef09444e340c232f361a0a22517244a971a1a7dc54244c37b942849f614ec92860a13d61c250303f8cd4305212fb71b1c0d32179a223a45b3ec85122a7275ee1f64319c8514d4b3a4a122a40c8629c25c695084bedc68ca22759ee8694938ca12749719c9b0fb8ea22849fc8d0b97da5284a2246a9e0ad5)
(k 0x3a5de5f39cc70ef4a9c67ba9c7f3543dcf34162626674a6ca7819aa7d8998bc9b2554b8bd6c63)))
(b 101
(k 0x99719ec6b2b4cb0266569b1ac7e3d90c42cd63d9ee216bb9ec4ecef3dc8ca1414e752a36258259ad725304c6168da266b2347b454a9236f739d96073c0e56e3324b541452dc64dc2c20ac7215c65ac6d4a6a8fb415112a4ef046c6e0a77a06d54acb55c8cc11335bbe628a9ce7b831cb6e30c9638f24884aa849152c88a1285a96819e5c633529aa1072d95c9712c212e341c4b2dd6d3273)
(b 95
(k 0x3a4970cd86ad2cc779c6a50a577a225a9aa18c81a2a73a95c60e97d9cf03404548c715444f361cac38daa10d5b3546b61a466594a084b5c81288ea79a0ac303cc55c65a95288a946615a61c84b52950506b56c24c71b1ce1e4e745d092f4d519831a6482b0cad6e838dce77a948496a5292a73952c33552e242e33d50718c295c70913261894b8c9d52bbe470b)
(b 93
(k 0x31cee5a8cc9d2cca922c5705cbcd5a1d2752a4230e961ae529276163d9ac5b0e95c9ae4e9961cee34148b46cbf52966530719d285c251137d864696610971b1d11414e7109719de795291673074b0ce33ed113e4d4c4cf551d279d87c9fce944e5641485074ab6770920ab944e3630cb52748d35ccb08db0de671a12ad0ef38ce93b95a5fa94889aa77ae61663)
(k 0x3d9be74a943a62e35a2663026e3329b8d4a4c9725a9ab2b15a659324e96a324425d22b8b637b8cdd2d54b1b)))))))⟩⟩,
⟨⟨(b 158
(b 116
(k 0x2444b92648a663fa62adac4899864451d4c439c4d62bb3ec21ae346996899125a8f1245862451d2d444d0d31a3ccb58abc554e6468f6a48475c7313b5023a84cc4d0f1ec934547592a22226bb4c5157d83aa26b10ed89a047b24cfb2d61aa7)
(b 118
(k 0x9d06b718639c69d24ccf32d7a9f43c973cc2329d2a902a30156330f46d1351818e4a86c3c31c2c8746c21cd7134eaec21e937990a488fa4490d3cd1342c4961e859ea3ce266b4eabc4e97657ad43bd119e89532cf549612798f326caf24c51cc7254c4f58793d1cccb09d4f92e519ac953ce262670931cf326c914461ab1)
(b 114
(k 0x869de9d102438e64a8aa48ac4fb044d62631193aa4cf521cfb4796aaf32c998b285a3612d6f56d1315b5890631c2c278e64350b56d192aa4d1e21b1b45cef23298a1b0b13147a724a9027da1b1335a7c3ed0d4c5c642c9323d1b8a98e42ce32b41f62256c356240aac2042b9e8ea1ad1b4563244cab7d8ada4e8f45c6b77889b8d1524c97a4e99a36752061aa7)
(b 110
(k 0x55c2d4ec7225192648132c1b6269ea928ca624084553ec74461ab111320562a4a2a8091a7a875405decf)
(k 0x293292b43aa1679a628784ceab133d63a27c18dda99a86b99ea8f2ad0b86ac4fb10d569de21a9d2255611367c94fb434ef4691d244fb29ccf08ec4d0b4fcef4256371a769d46d0223a40a9c9d23a6f956479224ea22e31315562678a16f34c91111d40a23194249145d43222ef46d311e68e88f22ca71f495aaa8655a6248c4c44d09479138ea2ea6a823eaa244d3388a370d58aeccb)))))
(b 154
(b 172
(k 0x2c48f9661718f9f4a75891ec7444e32bc0694ed45c683a221571141d6296aec13e9342d2b28eb147902658a89a53a4454e14b88c2d2d45556bd1514ad62798dd5449325ca528c789363eabd2d21635aed3ac302ad4ec7859467889b252632ad113d48f58a2ab5)
(b 186
(k 0x1398391eb14040e69b83a164989b4255e63a025094a51b0d113ec1869d8487daae2e95a220c34a9069d245118588104ad8eb626e2ca5b5b31a74a583aec32c934ad3e5588f2ed2b0b7b2e4693a2e958b1d3d674ae169f47d4717641aacc653af458d36539422c831cf4cb52431e6a22aaa8aaba75164a58583cb2cc7274552961213631c1cc326a839d4ab0c753a13493b602b5)
(b 95
(k 0x1176797679987014449098656c112639a90290a75765094a5796627cc36582067ecf2856b071e608971a75765294e579631cd868f9666589fc7d334556b09)
(k 0x6397a67c55253ed1f1565ac4441d7a6399e5a82f69271c5616a0986969552ae2211f84a0eb115b8386198cab246167d99ebb32d1104fc2d1f2ae129099e88ad4ff450bd8a96331cb51351fcf34853abb294b325e0e7a8b130c13b398391e55aeccb1ae3fa3eb52f61337))))
(b 146
(b 160
(k 0x1092ad1d9191d838a3aad1d8b84cc74a789aec8e913475314351b45d4e57afc46d3e09ba4e468dc550944ca747896a351f4351b29d56bd)
(k 0x1092f5152fd1d444b310f84831c2d375d84ea3b095f99e5997a9585894b514441e61288a3abf2b4b303a90eaf2cd1e0ea931ad3e5693abd1469c843ce5234cd0b4ea8e95b0e1af126287902489569ba2646a0e0f3214448d4c61a47d0b2bd374250f4ac102bb98a2257c357e23283abc569765797f0d4244d8aa8c9e2208d289c3d86f3))
(b 160
(k 0x12979b2d392fc2b711478e655835a3c9308da0d9646d1e88a7c48e1a89a3e4463646aadae204ab4454e29d7ebd04caee2e2528d97653af5472fcc74782349994902bb102bf24c9f2cca58e986cf)
(b 156
(k 0x85c35134fc1170d8ea567aa1ebf09b9086bc3d135da625997ecf32c0ada8c35014250744c2be3e9b9ea89c3e42121589465095f2b8882d66387a131f0a356962b49765466263c34535554f98e9897695c4e5212b4dbc47f25c43eea6ea7e94a1ab11be878da858879ae1aaf0635794689a569ba1a4daee32c3)
(k 0x2625aa7cbb41cb1444bf3b499484659365d95e51a1e46d0d4a4bf5ab0c23d6261a326598e90b7ccf08f2fc918892b234ab48429c9f2ae42989314acb588c34bf5e9426f9312fc2fe925ea424ea128c8434c29d2f48106b5e96a51a44a194b5d86232bb252b5294a72f59f01)))))),
(b 168
(b 177
(k 0x5f9fd8c21ca62b88e6cccc919719fa7a8aa6627b334dcfb44d4698dec9c91358d319fa3f0b2c63191e6c90243a166093618e9b3248112d64823bdd2d4aa7f63399d6266c918c6d20495284b94b4b8cfc96bad075b)
(b 197
(k 0x8cd8cb95ac9f52c30ece4fc34eb041b24a3bdad665c9f3657124e9617f7ba7a44b24b92d431d925ca7ceb68c8cc1192609b24f8c651818d8e79a7c9323c6768c4c17ca3b59060671d9f6ac9166493ec7a0d315ad63a58c606933b24bd364eb10eb913ec32d5a31f1195247e5251346483bf860ca6ce988a4c8d2f52d6345567464b1273134c53e172b52556317663a8ab1bae3f0b)
(k 0x8148c28666a8a5b1f14b89a4696a6ec11458fa9699a0697a461423eb1c8728d3e147134550b285235c842e5e954dd232ed833511399a5e91847d47334bd0b48d2d4f8c660ab70d25e8194b20c55d06519a29f4de46968b198ca33456b4c48b0bbb3a622fd2c938fbac13ac32dd2a5d8c321d313aca5aec1666668a8d158f875c7d5f4dc6323e5b96a4fa8c515865eb4646d9)))
(b 177
(b 171
(k 0x4a527a6a2a98a7e6393e555042c6b34a9765e8836393e8109fce6831f1412cc98a452a1bd672149144d1f4fd76254c130d5527d8f35)
(b 187
(k 0x1674d48d5b4c4bd4a4c731e9ba92a0811a8d3f0555d1f0b3a8a5afb)
(b 211
(k 0x5b8af6318c31cc9099d6119b26f0fbbd97c639d6648fb08c21d664a98e5b9824719c3aa5a4a97ec618653a5481366662ae1fb045f1bd3673033ae57a4a9224e821a5943af4c71fa520c9b2bed29252954b4b92a85998f053acfd18c59ae45c60698a566a02cf02b790c0cfd5650d17a5c98efb49d0216e4ec14b32a294bed3f4b5b283)
(k 0x8727c574b45f47d0753105438ae2fa3e96d8c31d0e2ba3e4fccc2af234cd3d4fdfa2832345419e6e439733f4c5f68298630c2ecc971986fd594b90c771a5261973050aa6390259a42a09b25cbed477b))))
(b 171
(b 114
(k 0x24259091a0cc638e7e98a0295b2448e7eaba5610b1948e3e5bbac164915d942c1075a6c832856352cba26a834353f2849b6391e9f)
(b 186
(k 0x2dcc705ba55220c71f205053358e5abacb314b58848cc6eb5550563a7c4a94b2ed634544acfd225987bcfd4b16495204a14158ec1)
(k 0x32495244c1455313552313f4a9aab313f10d6213eb1324c3255312aa8230cbb2c52b27ceb489aa13eb14ac912e45cb54892d4eb305660fec93ac95304c32458f4d0c39f8505771f758505627d3acc72846190671cfd9211cb1041c34fa31ac63292ac729cb32dd3e4fc43254eb24c53285829d)))
(b 186
(k 0x13f95c0d132dd050b7466025e9ee296bb4ac9d2ce066395b82bac30df6246bd49cb330e0282b6449a264853f48e06639ee7ea0ac10c39993324d23bda3e12ac347c9d38d2d2d5a24fd6751d2f1169fc7ed61496cc9c953ed2d44eb660859e430357d7b47caf9c68fcfd3395863becd92dcb111f6397a5aa2cc33543998e418822ea7e9190e6aa7cc10915ba5a529664c98e6aa56970d)
(b 156
(b 175
(k 0x4d4bdcad5326b4b4353f2423265aaca3e86a7464a1a31a6a68831e833f56cbb4c4d595d7c52e7e9a8a5cfd513561a90861a54c96884fcb4fb31c6492a47b0cb5356574d)
(k 0x257190b3a0eb69593eb99a26694d2c49d31c8ba5c352d0c34b69aada6a4b4bb27c873067e24ec3465514cc27e7f2b86a628293f5ad373452d1f661cac4f91613e4395b36609a34b90c0ca988b5c5214c60212bc1cfc28e83275279f9ab4b3361b1f))
(b 165
(k 0x2e4bb4ac8b3046486248a6a3392a60acc6483787e4fb24eb22c633045ba04a3a082ee56419a290b24eb27cc19aa749286092ac32457129645b361ac72560c99fbee329ea6a829d62969fa1d7714b91a574d2c535908a5a7f4113534a42e32dcc331e1abd)
(k 0x18f012cc8a9675f22680a1a1b28310c9f304934ac675984fc870d4aceb3058f4d2428c9ee8a861a8cbb3acc131e021872d3dceb86a74305268a8c641a5623ec955cb72ec6331c47a7cc18084fdf68347cb71f64fa3e6309343a3e1abd)))))))⟩,
⟨(b 191
(b 116
(k 0x5ac34a524c4655144859cced12c52b98a1a2bdab2d0a55a9123c83cac526142792450e43d5e24ccf354258ce29a62790f27c8a684ad52f1f11e5292657adc1dd225894a5a823cdd0f2c4932951e0a1878667721c933e55e2d43b2545b24c8723c0ec535a9428113187a5686a4aada32499dd2ec3)
(b 172
(k 0x2d4c315a9687561a3a931095693e5cb4411e6b61bcd1f08d2549f1f53161aa28e83ca3c9f3bc915aadc0ccce4c52d4596e314474395e11c7319d564ba3a15a8b1e4b75a9532dd0f2b52d6a5734751eb1)
(b 137
(k 0x125a5c2d1f116a597a84896a84b1af95f194551d15f8ca133708f68a125ba2a578b6096af632d1438e6ab29616e775096a8495652847adcb147d3124d5f0f)
(b 144
(k 0x186a12b632f345cab47d1529440830e2ac1205428f92257a4cb5061b05424695a5a94a4a90248adc95a3296a3e61847cc4c35589722d6ab1)
(k 0x1e496a096ab733c8aa3e8ea5a9896eb12028ba8292abe2392e1135557e3aa58b730d1f878b1c655547c8bcb54d49467847a4ca5316c68fc5427d4a589e64995a5ba5b1d9b8465deb0d952555531089529628cd2445d568cae68795eb7131339aa8c9df2d1558aa5a4b6329b896b961e4b62ec3a2a3473a9223a9356873a3aad58996234b1494e732d6e4651522a58957632dc7d11745707454c5592d586f7)))))
(b 171
(b 203
(k 0x2e3314b5175544c52e52926bf47c23d565694a4a9064993edf23290a228bbdca3a4a9ca7e8b8c3444d596a3f0d0674694a499623d94229a674852524a96c5cbd47836a3c8d13cb92549320d5e3dd0d16cdf4fdbc3466256820e62a130d1e528529e526073198b6a12d4bd4f847c3d5ed9)
(b 197
(k 0x294c3284b14796ed327c594df90a8a14a73e0662a48d996a3e4c4a527caf869f2831315fa9a84a328f8af1d5092d5be7c85aafcb1868b57ba5c4a91a3a962c59060ce5793f6320dbe2bd6b60e1aab)
(k 0x28a90a0d63096ce50611a98c3d3937ec655a831f061b4d1fb1a1e68cac62e1e8aa568fa32929635c4f94b84861e7920c50af44461eaf6c87345cb11e5311a665abcab2d5be2e7394c43158698a226acb61a43cb720c975ccab08947abcf915e55a1e435193bee711a2d1c07318d868f16d0fb195686887a3c932b447abc9f35857a5498a4b0d4849ca62f7285074f)))
(b 187
(k 0x284892c4a296279a8e27c8f2c4f349aa621eb152e3e2971f5150f33d1568a349b896a4d1547d11355e68b96a08b8faac8f24c8158b7c6a90f455224099e454934c51924481475f65a897244b92bcfb43cb515b2ba8ea58888524ca51428aa5cb508aa3cdaaf43d860bf4b43c87abc930f98c96a7295e87a5e3ebf)
(b 181
(k 0x2c61e972bd5b2d4ab0a66890667843b14cf20c899b83165a9f92eb12d4d586862a2c9524487a4caf21e9ba72ada7e0ec5f14c584f295b1a5d7ef93645a9591a287a725aac4f38693e156b158d1732cb53441432d68a1e67d4d1a16355a8e9cac48327c6b24dbe224b510e4f94284b44a52bc4995e3cd194351696ac5b21a24992eb112568a1e65a8487abc5d51629ad57f4b)
(k 0xd153c868bf58cc33457396a228ea434733cf34c468a421115fd1e634b2dc23d624999e25b4756d7e2fd47043afe8e11b453dd692fdfb253ed5156c345865f912a89bf2d4869698c5c25f16a5926294a143cb527d9e7294b7996e8acdd3f))))),
⟨(b 114
(b 97
(b 158
(k 0x2870b4cc931062633585a1a409222331d31d31434cb2cd4420c4797a2a4753b08c476762ca0d112acb50b5779968ea8661a1a4091e173f2668e92680a3286a228989531d6f4cd4b4ec930c72c4c655886498f2418b625cfe168f)
(k 0x1234ccb70b1bbc71849f61fc7324c838888f3c4a11fcfb3be0b3742c82a2a96a968896e0934796aef35d054b6170d11e98a1241a2e89923809428684e52723474837da0ae9))
(b 103
(k 0x1f6e94347f18cf720ca5aa69588cbedd285893484ef2c5312d50586899a0d4b0e7419123e9230b23dee6d07bc2d5a7d90647847a4c833f50e8298e81)
(k 0x475e2958de85a1ab120ca1033c2e1a468869c48d3dcbf2456259a0a50a4c11a434592a858f72fc5fc2c8356cc64450d17e4692a42d11255ee7da3d26af1fce913a0a6f721c9d4a96a5694210b7b98cad434a13b95e20423af74391a9d2d4912bca1418ad1cc4350e1cebf3b8e69d0597b9063dcee918a63e97e8128526b7)))
(b 118
(b 97
(k 0x499d2b14ad0744d172dc80b3d1122284865ac52b24dbe67c54fb0812c4b5848b588a56d70a8a7e9d86a2a9a91a8899e639ae7482d563114541fe564793b196f88f4e55132c32c93630b14ea7257a1a5aa233f7bc2c2761a6f96e429426390b4ac9d4350931d6296c140b186ae32113386c64a165a2298858c2d194ccaf82919085cfcc6398731e536b12be56f3)
(b 105
(k 0x6347a62f34d4cf424fb35d530498622ee2e324ed314ae22829aebf0b188a9286a2a1271518cb14ae3290b7c426669aa7e78a2a43e2237d114d4f14c616f7)
(k 0x4e902df425112fc0f293799be829eeb10c74e8fe7495a359e64997e528212ef4eac52a13b212d505121829be2333b84a6291a2e7ba1ab140a6c19d421be7ba1d3a5a83fa84266df43a74426769b408872947342c9124c6fa846b26689a2e918f237cf71ccd69d3b84e5ee9d26a878e64099f09216f33ed2ab7)))
(b 110
(k 0x48cc47b33c88aacef1cc831dc81043338ee1633b3a9d25692241858bdd052fd029b1de2946d3bc638a9024eccb29484a04f2136811cd62b720a3bc83a226f99e7b9d33b434c61094da235b3a4e699a9645506424c73dc84c1519444e97888498e46bbcd74448f0b131d3f77c34e916288b7c0ea8f589e207365c25114ed1d2767e41bde169f)
(b 126
(k 0x8d88a92e7126fb4c5052c4ef29495204ad2cc4a8ca42d1d1dca524ce641a760ee93294bf28473878b12860a07f5294c7309f3e9ee359de5097f0b1ce4f96617962930e785a0d02b7)
(b 106
(b 174
(k 0x1471b5051acab1650d42c3cd8395ab6859ee35a7c256f3499de4153e7ba1a24d0f414fd3c516c50ab2bc9385826e5b059da26b71f24da0a9598a256f9498959270f3e50543516bf)
(k 0x41d094551742c92a428ab1d0d1099da1a2a30d85adc232812be7610298a6cef83a1a4984ea4d0b25686b1d3b2cccb4f877cec9f11d6fab6814341f6d61e68150a4d6f0510223a9342c85a45491cd8a658408cd3f44c9307d4f81ce7f0b44d2a4d9270910249ad689a1b1d5b884a7cab4350f4158ef7))
(k 0x40bccf12bcc72fcdf2acc517e4e93e6395621f3b035c653a86c2d115b996f7085a7cfe12665a0a9b31d0d5995e1e6859ce8aa469d294b3246868e743616914444466e40a4685a856eef)))))),
(b 166
(b 114
(k 0x1ad1b2648d2dcaf2aca110646d3e62a565b916469665595e50c544351b4f9f6f12c42bd1253962358fe958ee38932628539132b20cdd03cc3616789ac4e62f1b4f84f9fc833a446add42e7)
(b 106
(k 0x11a5197653b3c0f24b5fa365452b4cd2d0269f672a89e61b1136c27e2eb34240966395829d1651cecf19b84fc85d21ac8b4742630745cacf55f91d28cf109ca8eea87a0e85a427d4c61af3)
(b 98
(k 0xb728c46dd66d946792ad1d146b33a53516e73a56a9ab6859d23a5e25584acff371399dba546f3)
(k 0x109464992bc435113ca128b90a9aa8c3c8c25d90a0ab0d474102e93a9ae1031b86c253551ad4b30759c55e13946b9d1911b2996e85906815388db9c46e62834653e08dbee928e91a1d2eb46cfa5a9844e51a7583ee7a73c5d13475d20eb174763680a041113ad25393cd5975a3a16759525392caacb9c8dc75018b9c546cf))))
(b 126
(b 152
(k 0x2371128c47509b4932909315192e80a0414683beed27ea1e90a0215ebf28d1b5f52d13746df6e7404f388a44a68e2878519331f386127c9f6308a31d4692fc591449729c892cc9f2d4990a339e368e9e65f9325996e7188d24959f2809d292a428ea368b88ecf5434dcf54c61223f1b2dc9f4dca74ac53aee0f39)
(b 160
(k 0x28dd3191c4bd1495195e5397a78c3c469325291b539e2f90871ae36035af4c641c6ce94f9494c5213a4775192e53b84236a7989664c92e27ee95248da3a59a03213954681)
(k 0x1464f85aa7cb79ca5ae93c428d063196e5793f1b4c4273095193f0154d4521657a021113597e8c91aaf25641a9df24b93e78946e71398e9c240851c3d310a77c818d62bb2dca7879fc44576519c66e12253ce5192dd7e11d1f49740c050b27dd2f3)))
(b 174
(b 106
(k 0x236f921a0c6872ecaf2ac31a5c0bf2992e5678a2c46cd65d956917cb9cb528c319460fb2b18ce54fc6b21ea39b91d045cac96f94c57e11a4b922f905956aaca33842aca316702257a790885aaca39c9f61af3)
(k 0x17e6b46cc52ed0f2dc5728c65384a1048aec3fa8dfa848795f9014545d2ec28d063092e790f608f01518fe4f906916bad486a165b9f67e846d6ee7175567089129d1b2dc70a7c8d9ceab265aebd))
(k 0x12228f0d409f250bcc42dea539ae27e127ea2a21695b5e0211d9eadd0d14e4f956e9455f6bd2d42bc8128ce9798e90fd5d88fa8cab29c9727dd2102a325d1b10644985af094d4bf36c915a9664547136d0b3f5094042a2e7559165093ee907f5393e5452261c357b19))))⟩⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker2 : ((((ClosedState 279 (0xa0008300000080000000000000000000000000, 0x40000000000000000000000000000404420c2000080000000000000000000000000000) ∧
ClosedState 279 (0x400a0008300000080000000000000000000000000, 0x40000000000000000000000000000000420c2000080000000000000000000000000000)) ∧
(ClosedState 279 (0x80000020008300000000000000000000000000000000, 0x40000000000000000000000000000020c20c2000080082080000000000000000000000) ∧
ClosedState 279 (0xa0008300000000000000000000000000000000, 0x40000000000000000000000000000000420c2000490482000000000000000000000000))) ∧
((ClosedState 279 (0x20008310000002000000000000000000000000, 0x40000000000000000000000000000020d20d2000080080000000000000000000000000) ∧
ClosedState 279 (0x420008300000002000000000000000000000000, 0x40000000000000000000000000000020d20d2010080080000000000000000000000000)) ∧
(ClosedState 279 (0xa0008300400000000000000000000000000000, 0x40000000000000000000000000000000420c2000090082000000000000000000000000) ∧
ClosedState 279 (0x80000000020008300000000080000000000000000000000, 0x40000000000000000000000000800020c20c2000080082000000000000000000000000)))) ∧
(((ClosedState 279 (0x20018300000002000000000000000000000000, 0x40000000000000000000000000000020d20c2000080080000000000000000000000000) ∧
ClosedState 279 (0x30008300000002000000000000000000000000, 0x40000000000000000000000800000020c20c2000080080000000000000000000000000)) ∧
(ClosedState 279 (0x24008300080000000000000000000000000000, 0x40000000000000000000000000004444400c0000000000000000000000000000000000) ∧
ClosedState 279 (0x20008340080000000000000000000000000000, 0x40000000000000000000000000004444440c4000000000000000000000000000000000))) ∧
((ClosedState 279 (0x80000020008300000000080000000000000000000000, 0x40000000000000000000000000000020c20c2000080082000000000000000000000000) ∧
ClosedState 279 (0xa0008300010002000000000000000000000000, 0x40000000000000000000000000000000420c2000080080000000000000000000000000)) ∧
(ClosedState 279 (0x80000000030008300000080000000000000000000000000, 0x40000000000000000000000000000024c20c2000080000000000000000000000000000) ∧
(ClosedState 279 (0x12000a300000000000000000000000000000000, 0x40000000000000000000000000000400400c0004090040000000000000000000000000) ∧
ClosedState 279 (0x22008b00000002000000000000000000000000, 0x40000000000000000000000000080000400c2000080000000000000000000000000000)))))) :=
⟨⟨⟨⟨(b 168
(b 146
(k 0x1714ab0cb3474bd2366185c48ac33ec751a50507281638a53ecb12ccc747c5c50a40a3e9cb0d2b1704cd2d76146b14fa46598b330c692c4994ac341b5629e9024c834a049930d2a13fa0ac44fdeefb4f50531d661a539204c32649ac161a1673f18c8b31d4ac90c72562e999269193fa59762054b2551548ca4d3c30d3e8cacea7cfd0d858b6b0cd759d234fca50a29d586b394ac743636c1)
(b 158
(b 118
(k 0x25e5e40ac51508f91b64214bd5d882c128c23cc2369264c8fa2ab24c718e86a2a42864a2e47935469f09264a928d83151ada8a96231e5295)
(k 0x2b4fb32ccd2cca3038a2e1a6093ec703aa2e1a5b9ea569b231d3e21ab740ad421ab5419464993a4aa626584ab2d31414b528d6e0d261174c72d48728d5a0c295434a32ecc74c4997db243aa1a434c13d5f665af424d6e2ceb74bd1b8683f52c3096686bec3ed2640a6286ab5923a99a11eb73eccd3445b99a937a8a497513494fb3d44a9e73135c283490fa3651c353eb1))
(b 166
(k 0xa33d4d15ed4f58d153e49aa1a6cc4cfd146262c9284c32c6b69c98e8ac5c56d3e6396249a5a66ccc7598e4fa5a8ba630b0fb649023ed86bb8d9434813ad7621af35882661a96bacc363a2b1b)
(b 122
(b 190
(k 0x27f3d2c4cb27e2c932c74a45dd12349324a896a263e30d5a1549540b7c155022752d5296a65bacbd)
(b 182
(k 0x4356e8132cc32d5455240ab678c9961631946d4f52586266f94bd1b868225631b2eca34b4a11f63ef31394de368ba5e5253753e464e5374bd17ad8c1bcda73e49347c112799b4616194a1471b8fdc67efb)
(k 0xfb2e902891e665962b529447cc79e99647ceb4b61a205f6529269927a65a1a2b5f652a024a9490bb8f8e73f79b0c04ea0e8249cfcfb2950e6196a16d75c7cb515444bec3693ac3295760c39fa36f337d62102b508ddc4df2ab0c9909bb0de6fb2954719)))
(b 118
(k 0x3cc9510d79b054937cd913f79a463cdea4087abcc8123c891d5629aa2e6c8226364d94ac120d175d8798bf3f11b26a7d47190815181430b589b4d17aa728b976216bb6082aa14fb3cd294a9b2565394a4b105540a2a50a462852a0aaf358883712f53f21)
(k 0x10d2dcd72c4cd45c1d67e13f58eb31f798aa8b94a42ae4f510a0ea8b1b44fe3e40a157698818ee31f45c6d22d464fbac21d121eb3f305177da364ca025d96a2374148c4c96a34aedd68a94b2dccb4e4d11f4b50a5c7d0e274698696a4cbacad1fa8da7e7c976fb9098ebd))))))
(b 166
(b 177
(b 118
(k 0x37d1510a85a36bb10a6fa8c01f50b5b9eb649f5e9be2a94a86b54136e327d0a40b1c5e90a13339a85824792611e851f424cbe4191ea1548a15c8428c67d22450a0cb916c8f26ca31cd3ee7)
(b 146
(k 0x4d626a932464accdf0a973976c12629a90e8a926236a144c9373af420e368990a6a9ce0de9f2a4a520542c7)
(k 0xbd284d52ccfd2148e90286ae4050a0ce75b5e85ea151d44d0d2058e51972067ad982a12a4b90398de8326c6716c8f18eb643a1a40af5ce9f24c25f63354b9285462ae8358e16284a926286902bd294b34a6b64c5294f4b34750d294818dadc58894c6ca3464b14acb924d526a99219355214816388120cfd18d2b0adcf6aaaf9fa909731b1ce933457afb)))
(b 186
(k 0x5d9ab1b2d50355d274ccd14ac73ab6999214acd98d9a26a8e755c95a36fb242cd4d50d3544598254cb49b1325e25aeb305493563686bf427d7a60a56589aa5a9460ab4933557988608fa54b9ca3354b56194a256c320c8da5668a7ccd63a843cd92859d616f1328db24590b6082a5ce6ab0e5693)
(b 114
(k 0x73a2a7dcac734352720c6098eb29c6a0c6c95a6a739d686c0c18eeb9ea0286a625885953ea0a6aeb1872b4c4c173c2c12f355b3498d8555aab2c6d6e689269592f46d2b7d8c14351b485c71d)
(b 159
(k 0xa135515028656e760a74b5324b118261a566a96a4389330d62f305cbed62b31f68ea5a619069a861d64b920d2173aa489853a84a960906869927e9eac7)
(b 96
(k 0x30c9f20c38ca98998290942649d70324c4b5624193e668f5284c961bcc3f4936696b46d6e4acc124dc71d0c15093e759aa7a850bd562142c13d4eb639920c161a15770b)
(k 0x2b7272431b3d5530852e4a1a7a4f0b10d81a3a898f38d8c740d35354b111b5085ccac93589aaf328c5b9aa5196a549831d2ad7c21a95aa6829a84ad9ac74d4e340cbb6f926464a1304e32d4204e354aecb1050aa48195a1ac78e8b92849333483344b51216698e9888ed9d31968c97dc6de68b))))))
(b 158
(b 175
(b 177
(k 0x31d330c7aaa8cbd4a51d0ec6314c9342c27e7eada6210a6f27c8717d46139a6a63574cd3f30c9149dec1670d649ce12b616396a8e97ad1)
(b 186
(k 0x46cbcaaa4f986c959c931f6659ce12ac1154f354d86152e7b39af2109130da26aad62cc9149ab6d9)
(k 0xc92f4a92ccc710dbf9b29c9eb4d3044e642283559f9aa27af527d213057a2cf0d0ecc152c9f157a5bd4187391da973fa6c2c8b048b041629faa9234d22e1a8ca4213ab74051922d4948592f304fa7f0d364f53053a336a927cb55644be1a9f9b28dadcada689f3d4b72967dc34d95ec745ee42648a618ec92a4d9306962ce9fc35652cea4b0636f9)))
(b 161
(k 0x56cf529a29b3f3ae464fcf99a8b1cfcc19485bd2e3b190f94d63697ae668ab6a9a8299c34325492aac24082bcc4d7204c34344c56e5e9f6aa98659a1a53a4ef631c4a5925ebec9a92aa9a1ac368897b0ebdadf3151c2cf354890a59d25258d8fb4c5415255505991cde2fa8c870876498209564cc50d639cc31d225eb44255224097a9aa32a4a0eb717)
(b 91
(k 0x13f05ec55ea7599260c8d3749ca6a668ea5e086488c660d340beb73267e60a742b33f52d4f7d9c660af6470d13f5edf699ace97c5c64a2e7590d465235253d4c51d2ccc9335ea2467d3358216e5f0338d5865699a9b3242f4f5739864a96664a0e7f0b)
(b 84
(k 0x90a3b2324697c54eb3d427e2a4a85ba04d7524b531d5575a6239d4b4bc4c97b3d17b3131d821234d30d31098c65cebd474c77ac2c5662a51a42a4a32409ae7c9494641072fadae6b3ac731859a317)
(k 0xa58a49174d8dc35013242453e9f9ea2c5522dd3a63c2cd10a4c6e1a5993526b314649d2cd6385a3a68c5c2f4f386a2a8b8e72ec9121c95504b58d83eaa4bd204b53acb332454922bb16648a561623a7c93a49d1b79c3515237171ce39cb13253179a2e8e80aab11ad3517185522c5664650d2c53130d3b0b3494721)))))
(b 146
(b 161
(k 0x12951a4319474c1119b19028e85728c6f21c6348483bd840a8c83ad84c63b5f4b5414f6371714b81982458a35ed1b3062e5e93352d3f24cc194822e96a9274b12ccc12f63b0d)
(b 165
(k 0x39cfb4b5154d414d4b95a2ac111d8b80a996cae3a8ab9c9560a84c943427f1d2f5354a5179589fc652d64a2a30ca92445bca48b474b305f9f91ebd86c4c4593314231a2e83ad9828e9573053f59e1605d54b0cb368891ca541475314dd194b45acb6b390a9f97b4d9589fb249f4b48530ccd2848b30445a56bb23a3e9be6690a50a569721)
(k 0x60d9d1904dcacbb73c84c9094a3b2b4d51b31d1724d25548bb64c4c61830ca71345cc72953f085619ce52c8552050b0e569fa675946d83150f924d296085e966a5c8e1a14794c34674651d46c8b3e51f9089f57c27f4ba0992f905dbe5531d08d98d52459660e761aa4c92ce5663ca6262cd2d4fc0c363dc55d54549255412050a649673d12d94a7ea0a3b1315ba097a8e9a249c862efb)))
(b 134
(b 160
(k 0x115225734d0a6a24835cbe440a9a5da568dc5c4654a40a924c85ba8d15184b152d2b24c434fa419125292622632a4ae5531d30c242c386a2a5dbcc116a73d6267e8ac9d5498bb1c48626455214650d95a6e8d895d2d190935ca431546ceb093409730d9184f4c30d2249f4543e90a449032b8e84565e9ea0cb1cad7b10d97a7b1b4862ebd)
(k 0x2b2619728a88997af52ec2b4c38a95242d174ae3a90ae5f25bb9cfd11b5b82531f41d2d1b2cd178c91f4f496ae4a552cf50bd8fc652585bac30dbe42d7a8996a8b85c97b1f2b4914b4b3334c37c98e0815bd2cf945d1b31c8ea52236cd459528b986df7ec3429614d1992b214b616c37a9b294a3a8da2a5352119cf922d2909166986a496e52e5258c4c2458659a4e1af3))
(b 178
(b 114
(k 0xacc342b30b7a8566032345d0ead9f2236fd42d76eb454b10eba5a564da3624cfd4862a246f546d170b1d651f2b11210289348ea429728d9a26b88f20d273f43895a151b434fd45d7644cb93f41274b26cd19fa370d58bec23ca1041adc93b688fa6d81ac91f3f858aca4cb9285f298a261ea8fbe4b6a8298a1a31c8c34a632b808834d5174352b81844a2b2340c5c9272b44d1746df6e7)
(b 148
k0
(b 118
(k 0x4a47e88990b4d4a49346d52308dafb4d49d0a38b992868a14345d7a976608a348c9d4bd2980b7cb89f250a529794b1b52b324a1055b8a26479429f58889cad0b1f244ae50d5d864a846346c5ca7d46f3)
(k 0x9d91c0428d3a2eca348bf50b05d7e94a49844a8c6711744d34f95984fdfa8905596a1a52aa44fdfab394bec484694c6024b5625d946df12221b2144cfb40e7e0b990a45764c8fb1544fe0695a9a2ce82499a5623ecb915546f308b5c87e954f91472942dd658822e1ab944cf928416b86a968b8fa0685a26bb08fc34815ca8d2979966b5))))
(b 182
(b 114
(k 0x2dd4927d1f0a7addea246b9c350343a3e1fb495dbacc32c4aa89b20d3d2cd1d43449a1a9146c8b9924fa9e4697a621f481225314542ca14fd11d48cb28ba2a93040a26469faca9e9a423b7930aca8fa2ab94394b20286a3a42cad1b45d7645cb346d0307d5c91697c352927c4fc46a594e0fb0d5cc7562fb)
(b 152
k0
(b 122
(k 0x4ec048b4a4f547d1b45c588919528d96ca32c4613f49304096d0e51962b3948dafb42c12b6747cf95c90b5889fc2d1b2c4a325a4a94258c0d8625289b0c9347d1b7d830ac4184d14a91e439073f2d5512ec8fa9a349f2a4d061af3)
(k 0xa14ec2c44d824284fe16c12e51f3d522868498d529454a11845d54be42a418d2240a9a9d155ce0a927d224093ae794c04fd0c2174c125446cb6a9aa49f948dafb0912845d8588153e02819527ea2e94b7c155424a90a25a555c5594ac85a6850a549f244bb28d3a10daca26066f5305227db9c40972bb14b89ac444d227da55f21825b2852d46e52f3))))
(k 0x52cf54b49309d434f58ba06eb11f1d489275be54c04bd17a8180ced128d8efd16c938bbed0b14b4c8a352c989fb0347dd68da16131436965aa16eb809f221b13798a5aa4990d18b932b18b1c5e36fd08baccbd448589c4b320d52937d92b37c7e92297a070d15297a2a64a1a7ec0427c813249a5e98e8b83462e9146cbd31cc17e851a4526fb060cad4954c9f898a8c4d274be1a80bcd8729)))))))),
(b 91
(b 114
(k 0x2630920273a25051432735431a2e82bac208ea33889428cb214631d522398851d42d105451ce80a450d10542996869f413414748c972448fa6a86717dfa479193548f2a489474c1a5a344fd0b49cc6459fa99a6e3ee2e2634b2333f58d178fbbc3be7e22ecb4754222daa48dfa47c540872c94d125684fe9659354be2c4eb3554e4d84889a98c05174750550848bbd212e505354fa296fb30d1f2b)
(b 118
(k 0x3ecfead0eaa52546905099cfe5192a550cb50a4415d06668a64a9422567f28d17244be2565f2951f7f28e99a969ba2e958be732563185f2a9b2608912154b465f21b46128c858488f214a38ba246c814c672b365f207e7f3bc8525ca32a831984b9254ce0cc5f23ca34fe2f27)
(b 112
(k 0x5ba843acce9133433872649d69390258c143883a9f4a12b4aa7c90611d45b34ad1d4831424295a41cb4fb2dcc2d5045b34e245d065b9f67caa423a7d90d524298245d224b83f17ca91c51689)
(k 0x56a2ce32a47d05936bec49db21534b1b22465f489e66f8c6527a841c2d3752d27338630675091232c7cfd4dc52e7f232161219ca3145568da2e9d650912429522ae5f48dee2eb70a71752d3f4733347d26d224692a1cc6f119399e65399c7f0199a4ce3787e915090205d489c4cd5483892a571bc3f0531f8ae488c63797512c1))))
(b 154
(b 171
(k 0xa0c0c4857b4748c95afe4f8c637ace8bd5c975dca4a82b3a568bc9c33427bf936418912249b20c7eab84d91e41b0ece1d55945c671fc73334c923c3fa0d3f3f16793a723068317c9b4c42b4867e27f01b19e71f26261a9229b278f88fb25493348f9f85bca4674fcbd30d8207641934c929cb723d3f4b)
(b 187
(k 0x214b528c8d254b1204c1061d2e0627efb49cb1b0e328a9aa183b1c640ce4f4b4c63e26ac3544d548d15414811518cbed31af9544063e869964a9821831947ccd52a0b2925a90aca4fa6693a2a485272259aa4aae2676b54c16b2786a5a80d2e3e8b00eb198fcc602819f63ee1a82af427ec675a4a86a3e155f64c43f47e5b17)
(b 131
(k 0x1f7214a52d4950d9fc0c2d62a57cbd4a5494558682a421e71931d054853f274246396a27e6736529619493ed7a0c6954652d4353f23101639920c98c95485a689131e52325414652d458accfc2b17d4b3ad334b61249d31545215053f434486d6b198d7b1f)
(b 203
(k 0x5c5169493f37464fd01fcfc76a98852f53e5b8cf230b71d93e6c8b54597a63c9c19e7e36a525e85e964a13acd53cd096c8639927f2f53e28489564a52d4a8a42449e6c94b5171f08b3ea329fa6299a1a7e827e02b3a7e969171917f5c702a4a5b0d93a1273)
(b 99
(k 0x1544ec320c8b3ecb727d0927e6ca124fc8c08e8b11ae6848a641a4699c7c968ae8f92d58d7343523194be4f88f3ec5f30c871bc57206f630cb70ae834ccd94b6b717)
(k 0x13f4da660c69b54c12b296196ed993a127e83f224227426c94e338be5bd8c61ccc8118261a5a9b8b9210d99ba0643afeab87f2351cfd06199cbd0fc7f3185eaddb240c9d330bd21572369924a92d49c93af53f6c98e244b740c5d075b))))))
(b 112
(b 118
(k 0x25d6a81146298ca4aa14a127cb2a0a2366711cc27d0299a2674890a0418d98c951f52e7513e3294a5d8be4888d8cc9727cfa28d427f033a447f4546146c761212b94a9bd6d1f0bb1b42c95319420a13f8c4858fe5d454477a94615d15185052ec186ca678b82e9fca92f53e830f9424fe6092e6aa2e04710d06193545a8868b9f26314d0a1fc854057a89)
(b 181
(b 134
(k 0x21421656b5a1646c8396be54b28d1d15a8aaaa548be1558aa149728cea44d342c6859590685c5c476da3aa1abd)
(b 110
(k 0x9f9fca927c4fe326884bac47f269061d5025525641be4448ea7a93e51c24519071709f105a24187515c815194a3180fed74f07526a8f6d2945b50db581d6da4d29481c1d642b61aaa90a65dde368b)
(b 102
(k 0x7d484553e4bb11b4f92e438fe328e25da2cbd45ca108d94ca3345165b97a5f0635e9168a8c28b93e2944d3ec8117d1283)
(k 0x25672509e6b11429153473a1a3aaf48513e649225e9065082aac50252d443ccc228d426897a8a9020f34897c651b4b69f63390255588535e68a974812f4b08aab13483fa849528ca522e7ca4485204732102fa2ca1324da3096e8b94a2829aa9abb8644d3ed174890a0d23e8cb4d214fb2571d4057a89))))
(b 172
(k 0x272b111b5883aa357a9599b510649565a1f57a4099b052a25b817516616693e688ca7d830c9c5f27d06a908b6888b1851711baca442aa7e9222cb11d54b42c9f20d9ab50959d48352d164f92e519525b8939f656e6d172dd1d41412b7d2acb4c2d5)
(b 100
(k 0x1d822cc2a13eca92d636330cd45a163a96aab9f610e850ea48a2c979596e530ad5a9123f844becad336365b98c22d5a5b922a3042d6e2a5190233912489425b845a255283)
(b 82
(k 0xa9154610ea80a42913cc670694848e7ea361fd4946d6a475aaad053338c68d90e17c6741946b708ba582263b19416569189399e161e7414acb511d30a2e36cd2568ea42a5a128ba0a4e43547f2b58525484a38da6efb)
(k 0x12b46c3ce825496aa2a9b193545a9124193e568ad6a8cf1d05963b619b8f3536327388382c8438992489125485f6acb428506116a1254851f43932642116a11c483214c92f60a15a5b9a47d474cd4b5122247d4b4b717c5554842c747d20c692f5aa5349f45d6b55))))))
(b 168
(b 118
(b 97
(k 0x891f50d28ca10fa4494640a365095451a545262a8c9123ea3682a627d8449554685)
(b 86
(k 0x7f1b47328cbd204612668fadaa79830125428a616ca2a5a9f64a94685)
(k 0xa69717c7f204a10c685a3c3a94a4a90a8307aaff0b9faae51851d8d3f8fa6e4746c478da4a8b6c850a6090213fb3c2d4b364c14dcf645d3f52d374cd1548453e0a9fc6eb62af0b5fc854cd3746e8a2849b23d4d29490982858c9742b7217c84fd42b1a5b5b8b8a5bd5171373f8584aa14551b4811842daa16c92a4dd828bd6c4292b452ce9fc663673)))
(b 110
(k 0x292752c4cb2b45ba0a92a3aa48aa80a046c8c66691618c8b2055a3a906a50838ba969fa6e4f86327e462028127e17310754093e46d451d5254a53156c349096246d3327d4b928a8cfd338684fac475205012169214ea532c7598840c3501214428fe45a949f03fd667e4f91699a82989d6331f)
(k 0x15ab731d413048903f8c357529463e9128cb24cb09f82840a62752956e6688dc14814c58264996a11190491b464fb4c4ea32a028ea2a29ca1659515b5052b61abd051bde1a8f91648c51c5d0b3d5574dc34aff1f2388f2549728c64946a5a2cba27ea5c2d3328c8b0a7649031b398989b46547495155120bdb6c2d1b2825095a64b4515192a31cd3eb1)))
(b 161
(b 179
(k 0xa525652612249711f94ad4a79254c54930ebecba46a38536834f131a7986a2ab6a4d7d47c785b96b4d12db696a2fa6a51d7c98a5aa4a8f29b398cbd063c95c661aaa23ae34b6622b69512786a5b6721d97a4c5c1a9afeacc32b839ccd6d525354c42fa36cea3b045ec5733597afa8e0ba98b8d6546452e632d0ea5dd26ce4152d2c4a5a78a0dde3e8b)
(k 0x871065d8be47cae4390a40c5c15d165553130d0d8bdec21ac1999464b4a31bce34348130c8f19e2e8aa460ff0d4fc4c52a4096a5e99717465075b0ce16a5ea04a530c951d8bd7a88fc35032f51945846517670c945c35253d4e660d2c5a886a0b2d63a9240840c65494150d5e84358e3dd4d634644fe46a5916bd8f94b485150456a77133c7c8fa33230cba4a8a96c5d86d1))
(b 98
(b 203
(k 0xdf2dc4858258895d4521738b107560a3a58974812d633672528d9628e96e5aa065e80aa896097a5d2d633550184ce37c85826396aa50235e6b731cce95a066496a0b196c0d1b38d16474e3525579488d2dce3174cb5ecc4638c74fcd92952b94996069b894ec732d194597139ca74757b1f2528185327e167ca563ccc14b4671e69f365358d95d093d7cc281a572d27c13e832a8cf010ce6093ef32f632c3)
(b 217
(b 69
(k 0x96c5d374cd035ac61a3a8f898b9d55485194e5418bb442af2d8ba9e20e7f0b20a116b1294c330a627388b414c1544d54693f1b)
(k 0x8f9a446c66731ec8308d9cc833450b21a7c45ca6859068f029b04b63d8c327ce605dada9d063f017688ea4799a519062a4bd28d172995b0c37393f173351d47c28d064f96260c6d0b219bc51a4215ba4cb521505395ee2e7ca3a8fad63051749cb1cb61612dabb24a9204c122e561634930d3147cf34641865245a2e95b9c5496e60cb6365f))
(b 182
(k 0x2567346c6f224b720cb5033a94ba4095a494e74a56e649625a97a65d548d9629296a5e8b6af5971f0b1216e2236adadcb18b8cb5ecc4428aa3092214a6113782aaa552442459680db6520ba855e865c54e749df25556d0839bd6d1b4c62ec3)
(k 0xc91837ab0cb7043429626496e858e69f1192963691902c118e8fa323cccb47c8fa94818da2c0df1b205825a8b58f90611ba4cb4a539d0509160c5586f911b8e8de9686896ee732cb1988e732e3e20ae7408198a6c10cec7528cb4e41b4851195248cb4d54658717))))
(b 182
(b 84
(k 0x3e5128d9d6a50eb54a0a7d916bb35446ca58b8ceb732c659f245a0ab52568fa329890211282975151bc817daf42eaa64fa365b4f34c431464671a31538e9a4489f23c895e868d4d55415155ed0b49c738b829cad534dd195dcfb41480c9c731159fa5a80a25f2c3)
(b 70
(k 0x2e922c9204d51227d99a6496e65aa44592a8a9ce9285bab69a2a49165a3ab111fa691640ad48b8ce0e6e3334896095a6a99622ccd5a9175ba94454da465553edf273a369a9be16d32eb6fb37e2e2c48934436ad48cc0c55617151c6799628acae9ac3048995863ec6f414814c63a22a911f596bd)
(k 0x256bd2e99248a3e79bec4496e2e98256b9cb50915b8da3997a3e8decb0c25b95a4057a0ab195a9e64a9a281091b491208ec91f481608e64a4675b88b2dd6aa508f548da404f34083daa4bd1ccfa0c67f49c7d344730f9479363e83ec7c8f949e65d27d222dd154ad2a1b50153517344294f339cc24aca446c8e398b23e99a552f512c3)))
(k 0x6163b54c13dccb2dc8908cbe51b22d76a90ea6594a8fa624951929516b52168e9f627c8f49d1f98844b9cfb2046c9024fadc40a3e32bd07acb5274c49f85a561065d1cc332ecbd2d63249c9f30489184d92d636c3))))))))⟩,
⟨(b 85
(b 124
(b 111
(k 0x20f3711ced26abbaa69f84a6a71b2e5233599a2f8eebf98d170cc6191e5894e238f74cc3dd5a4e94f1b1de3b94e46d2d92730bd7b9de3bd7223a6a2f486a7eb291294bdd35414df3f55226e8f11ca90fdbd98c2a45ba688e40cf743646770f79b9e6778ee09d31bde4753023a75e6988af25418698dcc8ea5a74817bcfd92d1)
(k 0x58b94d6c34acb322c8f9165f8c68d85f98dfa0c331a473b025b24c33652e838f33de971b3bc0c6c3799de6b95247e46e53581b25b77a0a7baf44707535884bdcf34a5f68f922c968abc7305495566a995e2e4bd2a4ed45883c14f7324ed131829df2b2188b03dd16339dcdc9117a9596c5e952649eeed48ca60d95e9225496da2167072fc3ddf683a6ebd2b43dd66ed374e6a7))
(b 136
(b 147
(k 0x2f47daaa8e94e41c4e6528ea6efb3cd0135aecb90fb5ea02d1)
(b 112
(k 0x33e36519028cc742c67667a32f911914d52508515871951a1a8d8ae5ec14ef08cbcd8686a122a461244b188851cfc717785baa4a12f60ad1)
(b 102
(k 0x409ac5b2bc27f1d7da0a4590cf909d45a361c71782986839f2531ec8292e4151b41c5747c20a8bcecd75b5d823a0f050474e8baa9c6d115b9f2631f61338bbdcfb4a4ed47a067e8ae8383ed9e83adcbf8e845ee6c33b411e66b725e0aa30f79097e40ce34a51d4dd051117b97a8ea5282c356e7e9f2d1)
(k 0x29d5b2ec634ec61884ac49145dee162737c8444dab168831546b1414ad2bcbb082abe36bd45c3416f21779c60c6991297d92ac34c672889314ed1b28e3a0e6bb28e0b07))))
(b 118
(b 131
(k 0x13f31a5abd589930d14ab93dcbf2842a87dafc8d4352340c7d8ee82a06791f7095c952949ee0c91e62227ead848c9948eefb7293aa304f589e60eea33ecbd25572235053ec956490554adcd9)
(b 166
(k 0xb715e8390754857aa49d2c4c90af54972fd19283adcc73b3646c86cd9d535796e09d7ea3ebb2a64b9769da7aaf176b7318e71b2ceaba2e21cac6f96e1e624a5288ac4b721592958da17f332dc81184cf5c888cec41df7294ac33c6f47a6e6ec5d52a3)
(k 0x31ab65196efb4cc951ccd921a6c879b250710d79b94d977a74162a3999f618afb8f886b94e723c73204b92a4d6274fb13a7da54e72e4a95bce4364532e64b98d173598a398867ebe44795e095839467310d019998b2b)))
(b 112
(b 166
(k 0x29dde8d2fca90a95dab662a6e63017eed73a2cdd16d4e5dab6628c72b2dc1e6a7445165499a1e68ebed5e5e96e84c6c11aef578b716d4e6e94254b4423eb129e226896e40942768425113b5630d40c2354e68a765b879a2d1799cddde4ecf354d41295114251726e8ec7df6a3)
(b 154
(k 0x147330cf53a0621aa379a232b3f4b71032857a8491140cfb2354e9d94a47d11434445f6819e4b09f681c253b51891c448d36491224cf3ccdd5785ec8d374242c62284c356ed1)
(k 0x23651a2b03344f31218f94e27ecf68be41e653a7a819585ec44bf10d6a9925ebf444696aca725497b1f454f31518fa428ca36243675e4f34f51f40b3e3a162a747c63464bd11f8d8c6cf7c81ca7986a8c912dc28de6149519e46d244a588b242b58a579324694ebd14a53a4214b11524e551b3da2fb)))
(b 148
(k 0x14e7331c1cd4e99899aa60abf33cd10ee6892ab7314959de7c9ee4750528d033e453cacf7549a21ccaf2dcc54a4d12228d8c67ca56a928c444732f54e1cc6b47d7657888a9cf74151f3e58a8b868117055dc6d2b31c63345b2b1)
(b 131
(k 0x4c9ee90af47d98e84b952b3642764a96a1a3dd5d4941945531e9b0d2952d2562213f889f70d4b49539612c9)
(k 0x28d9e3cb24952bcbd2dcd90e386a2e6c84a9ca31aeca33260e12a635ba7418c8b2560e2546328e1a9d88494d334351f6499e6c8102b335aecc729ccf47dcb39086a8c8b2360e099c252f86a2e9daa6a33dd926cc1451b066698a21894a6f0745c4a9165198b03999ca13788a52639543cd114a4aa83c0ccf2f4e5539b32b)))))))
(b 79
(b 124
(b 111
(k 0x3b42306b609928392a19a6e3f4f7414b91535886691b249bc1ca73b023b045391c2c23c7709d076497277847b252140c7bb06161628f0be95304a739d2c10286bdd2954884ac49d1dc3ba54a764972d1)
(k 0x10b1aca5085aa4b36097e5a87bab68fa12e558a5c8b1ca619de82a0ea5ab67e97b25cbf434b9364649b34b85831a0e5ccecd917f56d971df1f4b87ea7a1ee552cd6af34441552919ce608d64a885c8d920fb54d92958ec2a6768b19ced192959530736562a7))
(b 136
(b 102
(k 0x30c7647c2c13a47b0e165a9ca530f985a0a729ac4ad72199667296aa73442beb9828154eed12046b254a16199e5aa8c8291e488f925d01415867d94e83b0443d059098220aa795a0ea592b47411d122f8ae358fa94c14b5519050556091ec31e51f27e95b8e16bb06341e760d6572ec5f11d469f96a479822f6bb11cc11766b0f760d2e1647503162f74a5a2b7)
(b 172
(k 0x1e5467b98a60a64912dcb91663c9ee146711e453546918893a90a52b5182579324a8a5add3a72883cacb7275052971f13a6b3f442572d151b0c4e52a909c65c9167285ccaca3474e5344b723c1e54e7c91e7ea2e22b1)
(k 0x2c57e5aa9c630a714e96b7094a5d625994e4c916bb25646a3a8492a30c2ecb52cd9a3e942814b652459052557ea31092bcf36194e599de67b94f708d5396e4e8de9192e5d9661291854b112cc8f29c91274995a894adcbb6181e52eb52cc9529deec10292795ac05052c62227eb718c0f34d68848d356a8e99e4260aa342e06b9)))
(b 118
(b 99
(k 0x252fb0dd41c6b9c94b10c81276575b43c29e7741e1e2393a5aadc43d07395f71f3f41d93b57d095ca561bb5b0ec3cd114a4aa7d9ad2b6492947d354bd3b4dd2b0a9949da97a6f5f83c14425de4a8a9a225f13d03425729f95210d84922b94a494aa49d3b90d3ecbf4a5013ddcad1)
(b 111
(k 0x13a0e23c9d2050732696609cc2a49d828c941e1e1ce9d245825a82a5730511e8297687b244de0b0729cec12a4ed561a9c9722ed4b6ca7e2a5830b0ef4e94aa4a6a9f9025c94264847c155205f19a6eef3ed2ad1)
(k 0xa5054be529739f6848f24ab44732d4893ccfd1ac198c635962399ca09a38b1c9d3647ca0aa91e4c9394bf1ac95284b168a5c20b21548e686a0ea596a6c929959824a4c94352b204952e4d90f77ca5260aa616bb192839721f6a98f8415531f2744341cfd31a962a463959b209d31bbcf74a4df2e4e712b415ce71a02a9029c15ced98589aa752b3edcaaf)))
(b 112
(b 154
(k 0x11f42d09053bce1a67a7281a12b53642de1653b0410353d6d9e29ca3799168895e27f0d85cac42d5e9b84dcf329a3676afa12818afaf70d54d3b41d2b235466cc1414ea13c8c27998a468da4c9225890a08f033950d0f31109586c253b51982d1)
(k 0x86bcd1f88be4b73444aca77ca065b9a251b3c959aa50a3a4d5217990a0b740cd59e6c92b4ec51adcd157d53052566896e7e851c851f234fd36592548265e688ac4505f28ea3e88aa5098290518d1f42487a222951f4f63aa36a88127690c154b47d7f4fcd93e428d4e5d8a65299a57cac1bd4653b44e567becb5))
(b 106
(b 154
(k 0x4152b0a2c15e69c83d5552b2ce5284a044a4b74dce69da5428de628e525393a84859cacc52752a2ed170d3447ea56839a285a1250453656aca82f348cd112d829169fa0e3196b091a29595e829164ac461a0a368c45057bb241a2c9435294ad460b28d3254e57b94325a2678a5ade524593a579cad9)
(k 0x82ced0b344f910b5d98a82cac7c9113dcf947d4b28cd13b552798889cd8347d170d10b8898e7b9a21a28f3ed034156ed9))
(k 0x14b5bb6511484e3344cf082c2c575d838e172b5f93a688532750f4fcd13656ea913b3be0ac1))))))
(b 118
(b 99
(b 131
(k 0x1293244f2052b03ce9b2b19a328ba1222ebf434cf40d097d91ab91092fd174852d4a5f6809eee5)
(b 187
(k 0x1524091c950bf42902770fb54a3c38d52799ae1aea93ce96588416bea9254f38d93a1f69ad7d57838bce5054b9e062fe026f84dddf4d324af4a5e6102a93cc9d4a48f3260b33)
(k 0x235de4a96a0ef0d60d331fa6ba6658c5d1f551624ea0e5fa2a424e53bc9d454e712abf08f54a0ed7ad99e22ef73bd072c4e799894bee3f39090bcdf699c3c58a6a234fb4644291a479635b8b89ac6481234fb5c835cf5193ec8d2a5114d53164837d29b59ac8d10d4957c57f2e9e9f6fd17eb59be94a768cccc2362254abe94823955291dc6b4093a39d6e0f05)))
(k 0x5884cc91ac4ac264a9fa648d66313a5d9526b94a3986398da2999421526310cd1284d6c1016d8ed160972549622c4fd2e4b5304d139cc61196b962729ce7daa4d6971921523b13d0f2750b1dcd68ba5672827486a9324e508d274652996abd9f30b03ecb154cee0a7cbf4265727c922879ca2c4e54e9acc6af))
(b 136
(k 0x6b22c73274a12ccb52e40d6a96098a5988c98d726892a256b9589ca970b118cd1264b5868b15482c57e6372846df2959a31117b0533cef5cabc08d2caa495319ca1cab12a43ed0b549823598d1e0995ac6cb927454b952b1cc838c6728d67da3eb145aec2944e9022ba0a993dc82902468d6a95d9621630d41d0512b82962a9254f75f9a2152a55a876a6eef424cf4e51d2a430902a78ea508758cc1572a3)
(b 112
(b 99
(k 0x1030a1888ae8b8c2359a240c141e70d4e5623cd514565633c1027199abeb10f3838ea8d82888c0d093948d4eda2ef23a589e67e90277840a3f1d60d5b6788baa4d53251f1841e57e3eac479a128ea060a32511264b12cd05475091195f99296a0690b3da2fb)
(k 0x1059d98cef10cc14ace5077b34c67298a9734446d058fa16809e64448d2c5a208fac61a7e99e631adde1078d97e869ac20a6b8d99e87ab6633952b111588b62230d4852a11186a549935b45f6af))
(k 0x43431438e0a48a3287afd1f5195e85aa4d1222c136420aa34ad8a5d91e85835abc91254f9204733462e4b8f92a4812ec9723c5d98a968a38f9da8b869056c92b12b178c6649ca3587345a0e409b282aecb5334d125c72a56444c56891a83a0a5a916af1ee8691683a565a883c15751078f9fa5339482bdc8b9ca95a0e57ccc889cad164a8ddeb1)))))),
(b 100
(b 117
(b 146
(b 166
(k 0x8da2e5db7c06f8da2e2ec739cf142c1e2979590298a1a5da42102992a42b3174ad0b211c50d73c7440a1a3ca428ac24b3a2e0c71b4ad0b90abe2bf1b7e840c5d370c69bc6e12ff)
(b 94
(k 0x91c0d593ecf942c39926789f23be168d8be93a772cc5b3f61b2913f42a1a8594248dfa116f11ce071d16624de2458e69093a4a81dee30d4853735ca12553d3bcf309)
(k 0x22eef534852751d37cff040c250b4c58e48a2a8691743509495fe4e9be69024af18bc250291a36859fe7390918c2316c7714c9339e1a0ef7dc5d0d3fcfd46e627908aca53137d093fcea1ec933fc739b840ee33d0ada6f3fb8c24ef3fcc6890fb40d0d739fe7e87fa4cc6a91527f82391e4b976631beb6a58849ce4a0e631c0c18d130924cf946c0d31bd8bfe6e23afb0a59cd4d85bfd0d54dcf21)))
(b 162
(b 91
(k 0x591053c891dc56e0def542d2366a84fb07350a62232eb4d52543515348b0a62a13ca443edf29696e66aa43aa6e7aa0a2166f669377d96e89)
(k 0x1fc4b2123ba96339df0b4dd1b0662b8ad284538d9120df09256ef24444d2de28b089909f6296b52452d859fa7b26c1d56a50aae48905244828de90866a1142790de899684de2e92bbd1b7d96e0eaef225572b4b7a59cc2ae7f53e1681a2e91ab69b83096cb58d8ad11985a4a98a6eb51dd178496756dfa4b52b09795b35172dd054ddde63))
(b 154
(k 0x93919e4bb1126496a86d34994145c5e213286912f1485134dcbb48cd47da469da168299ac71324493a43505638b2142754b4cd42cfb434593c9212542931cbb3c49324a89a5a3a9429b8c64850d499e440e6ead97689a2421af13b9769948ca48ba7e9aa2a4a8953c459324a10eb9d9e2793465a1131748d13434c97d8793651743495285352056e13531c2d1324d374359b09)
(k 0x212b7096b1e5284a321177ecc4b3425210ea89976498bb2a5094ca6f297db24d737ce704ed26a18a91b37d8e4a53b32576216b71d4cd739e20e749a372931cf14e44251b63b25f705))))
(b 111
(b 162
(b 168
(k 0x494ef47d054dd230794150249a3aa111f3aa4a829ea8d906a5a6e0b6318c4571cc850ee2b9e502b50739287718c8315d375a90e3282bc8c8118d1b4dc738e84e5070b4de0acf)
(b 177
(k 0x48c8324c33cae3b942aa9269b8810c4774288348f16530ae7d90239a2a869cea69266912d779525099e952f608e8728c77679fa509271d)
(k 0xcd0285184890816f892a129682a6e2e31b40c778eb3c46eaa91942246a37e9269b88fcb523778d52248118487474b52a6961f7474650b47d37237050eea9c759f2921a52e3e365478d8772549326292a850d47c3b9264154280d94ef10231a6ea5a16e20634a96c9341449616829dd371d692a0a7389321c77a5a6f6505728502365263184648d2539d053b8f652296cb3649509295e968d9ce9ba069a79)))
(b 102
(k 0x12939d012d53911d45d0b759be23b397db5422e813ac9d6a96a7ac6446e2e7ea064ea1613b2152c43bf4f124e1ae31be4ea3a71841a1ca324c778b8f20fd98a0cf1236bb4de5305)
(b 152
(k 0xbb14729031a145d849668e9eb192840897ecd6468593122e85d6c6323286afe85c8d059485ac8d0545d1f21e12ef2068e882ced1d365660778cc15be0638cbf420493054e8f242d4b24c870c643a96fd39caf8ee59c1652d5)
(k 0x1216fa05c70d42484bbca1098b8e3a77b3ccb078a16814e4b5254106819cc259ef541410267c75f61424ec752922e78a3685946cf4260a7aa1a808f111f48d6b0944cfb15b8bc15ded9))))
(b 113
(b 67
(k 0x186131f41444df65aaa49536454a0a232eb7ea1681b543ca2e094bec9b132150d11751bf4f142d52e30fb54a0a3f53a3490a80841a74e31fd053ee12c91533acfe8b82ddb50544885c1446e3eb51e61212371dec8347d6b7ebfc47dd64287f4ac3ca252d1850b415fe16785bacb5324d9416121d6830c985c7cd538d3aef)
(b 83
(k 0x64a241d4957fa7e21240bbcff75a0a3f47b21c575490b54d2d648ec489664a8f24283fd0590a1492a0a3dbf55220b09214756493c1d89e1529d204753792a3fce31f684b25152d4d539d051fe82aa4ae424fd3bd0f170ff1a5aa82a528e9025493a13f84a2eeb404f1415ded9)
(k 0x532a47f92a14d526c9bc6710564854b8cd5325050fb54a0a64a77131134099282bbe5684864a44ff3bc3bd3273a271f121b38819f854c4e5677b8e1626484b24b52a5e27b0e354992829fe3fd0544c3ecdea9274d907b648eb09268d92a4c90719555264a12574288f9d491122954b4e313ac91177da125aa0a4eb65dea3)))
(b 110
(k 0x106ef26cf525ca7019a2c5b20d4e3f92e08364c244947567906ff435471f04585acf1d49b11b26d316798cf57fab40671b1ddfe549062a41be36958618f8ef9bbfcc6cd)
(b 116
(k 0x11d39d19047c5d317db3c81404f5284df26a7d9aa5099f054242471340cf90fb414de4dc5d528484e9528b1e5052461ae33ac0ee792a5c64899aa590512d1e4e68fa9c40a6c8f225420638d9e28b4247709e4b9523b8ce4583c8ca8291f6919c8931833a2c7739a6c4747592857e3705475f68fa8d9e35491065719aa4a99a79224116658e9f2478e6cf045974ca659d6a591e7caa526ff)
(k 0x98b24d505751b8c973d40caa38e9f253bfc25265bbccd3b8a3424eb484d56ca327a9c6204e326ccd464d523c93548164a141c141d683448e6871a47783ba249321c0de811de2e84a5243b3c837d88c90efb3bc9d435097185a62e84bece34cd2d4d53782a8d92b3))))))
(b 124
(b 111
(b 122
(k 0x205f7293bc7b95a488ef07b478eef74e9e42968d2454e56bfc1023dbdd3af10fb4089d425ee425fe7e818cee9d77a54a9ab60697f9e6ad2763654a7619882cbd093bde212f3bc35053fc5993b0911eef41a1c8b8662988b97cad4bcb63b83ca3c3f4fc6313c8707e848798990e773fe461e4871dcf13fd1f13f7b9ff174150693)
(b 102
(k 0x18d0eeb24d1511a44d1742dae5ea3a21d1d2f61a129a4c8d1d484eb1315ea9294c5d260ab29104f14743324610d34cbc653ec5fa08bf4fc3317d21a691324c831de5279097c8d1b868a0a528dbed1d44e2e8740bdc7390622f154a52678c1421e3618c3ae168da064246c637e885a0d232453752d26ff)
(k 0x5b499d68b93a31893049c8d3686a2653b048726a8b90e950751fa6e53bfd22ef081175d60ee4da123ca048f18dfe3dad424d0e7a849a1d2339cf5318279ea3f1267a9fe8da1ce74080fdfe7390e815393a16c758b677a1a7fa1c8d1d43122e909fe4ea4d2abd)))
(b 117
(b 104
(k 0x8b3cc4a5326486326c733cd1d40bdca10d24099254922ff)
(b 102
(k 0x18c991ecc93fc6f113455ee59a52449d64560a7fa4c14d3612f213197a2d9e244d0d475210f18ec14ff49b34988949aceb18c8ba6e75a4dfe91)
(k 0xe71acde8f19c330fc7f26c4251577a024ca0a89a6e73a4c42cf14d9ee3992e8297a648225f721091a45371f8fb22626788524f323454eaef26448d3264a2a78bdc7dc1526b308949819a5a7ea068ba16ef3fc7fa77053a9ee4c8992560b7230cd26ad8e68d932bd7d84557a5d089a4e469ba2e448e6ef254e70a5c2e8239a6e8da42ff26522a7)))
(b 101
(b 114
(k 0x7d9cc7d92a73a46811b2648fb47dfe7ba0a750eb4588fa2cf745d7329a4608b7d9b23a96da24851712c491d4f739a1c1f6d14acb39194227916324ff48c13e472b07d91c5c663ac89a46153593ae56fb1d67fc7cb69307fa3ed93aa2e4583bdb27539cae3646b22eff4151539c991f88bbfce72a52626e8da1aa993c484fd7d9de49aae9d9431747ca59fe8da2e7c9ee82b650e83)
(k 0xa909145852e4e93549fa84a0a7b8e63a9f6ff06143a2a03ac24fb245d687455de5087da25091a4419ee3581de1280a0d0e3da572364a0ab30ea8aa3e5692203345840d25063d8fc1cc8322e9252c838f9d5feb5))
(k 0x24dfe8290e59aa4a12427f942bd3bc828ba0a5afe567b0813fa36637fad4f52b41bd427d92224c1266d84a42508ee48a2aef434f541566242598cefb424ff28411254926873fd05758c63783793c37aa5428301bc9e4490635c849354a12778c6cd1fe915e95a142f53ac77a44ad0409e46d47e1279a0a7503f20cfe2189a5f884c7cea3195aff5aa6cc9))))
(b 117
(b 91
(k 0x4354991a44f2b32dc9d334952240a48fdef23123359228948499255665bbbc8496e0d644c8d150f78b9f27ea4285a1a7924448cf299599cee309b91a421d4e38a8754c53717f7e87d3ac6b7dc8d4e4e9cebd22a2b27944c48d19a6a52cd08cd352991bece70216826b188ba7c94948d174a62a917b89f9f30b43499494456464cbed373f5c6a9)
(k 0x153133f418d2f44cb53f48529d2206b85c4d2f345291ed52f7085a6d6a53bbc5984dc2d174350925284bec91a2e86a45ee3ed2947491a528ea965dc0cf93f41cd670971859a546348dde99))
(b 114
(k 0x3ed269b33c8b29d172ec8d26408b9264cbee472153a329f916319ce09b9099e8739d6e27429d068d8c68712141a6576eb1324794e5b83ee7eeb38c2b6eb418c68d9a3214387dc8d151f6e34a4f14c4e7087809ce5bc6526a9)
(b 110
(k 0x5da02a90ef4fcbb94a624ca428cbacf128cf5)
(b 113
(k 0x77a748d264fb4351d4ac2cd294c840d0e9d23a859e67ea659e8cbac21d1e4ea6a85a1a75a5208759c845193243a167bc4c4762e51bf5c62068ba1d1d1198ba0695a5a80bec1330394a029cbad9ea9)
(k 0xeb21ce31d659932435173ed527ca1228d0d474b3078c363a819f2a971942bf3bcad0eb13a4690e9492a89bdca148859a1dc608347a3a2b8e6932344952a469f68194280bad9e05d90a3ce712340c050321680852e068794a72eb08ac5e3a919e2486069c93a85b8c45d1e3487e31917439ea3d90b28ce721d2944d024648d434873ed254c52975bdd52b7)))))))⟩⟩,
⟨⟨(b 166
(b 162
(b 187
(k 0x389fcc12bc14e555c9264d9be4b90a3a9a257a8429d166095e136a12bd26a91595495ec30e63a8f222ca91e4973bc7768877cd4af955294851f25cfeb505b508ee1365b1bc4d10477498ca398c63a94ebd14a77a1a4981fcfab9286c21368b1fc933b63e2bced284ef485291de49a92a8cdc778c6579b64da4249d7caa0aaa11952eb1)
(b 199
(k 0x1feeeb5126bd21d06b1c7caf9da9ba66106bd2d5335647d26cc32bcb72c5638fd6c17383868a9ae5592d5294752121b098fabe23eb52c4b92a62ed140c99841d85370b986bb52d93a6af123e8ca42949032a4a14a4bd96c2c1727f6496a047afa2d2925d626196e12eb5214b96884326c7325ca720c5b16530caa7f1d5431b)
(k 0x16b41d9b0de5492e933b42d516a9a2e84b444e682848a94a4bd969570fe5ea0d4f41d6326cd1b9c2c2b6b941a3284b371b0338ae41c7c4263f5b41d17998f6319273bd5936ca8c25e22b38345c3f98cbd2dcc31095a90a5e9720fea547cc345cbd50d6e3737)))
(b 155
(k 0xa0b24bd4351b25a8da4e9de1d03425350d98ca5a9d97a8ea6b7305eb663a9abb41daf34593a97a765497b2b0db2e4a18e83cc34932853b4bd1b799de3bd7a2d50d2dcb146ca15261337)
(b 106
(b 187
(k 0x57d592f4ed14a2a8da8e93a599f64ba3f693bcf309bb9b1a5e9da274ed2f5b26fabe07f6ebccdf474aa134932852f310d1378fe129839da4d90c332bcd13d92e284e65e857bcca9274db3347f2f4c61baf337d1757ced2f5275b)
(b 91
(k 0x4dd66d14a4dd3b50b364868de2c73b56c573466e14390ca4d145dba76c7c12ef7908b59da0b0cc978684bca51d6ca2e1292a8f30d45ca937dbb13)
(k 0xa18bd0ced41c83abe3792e76a4e8bade3fced1f1096eab64d88626ca11ac8a9b65c98e6e04745ae4db2bc971cc325b657ca41cde6a1a18b392e9b8cc6198cb723c61a0e869ce271b14135a86898c6505434c52d53cde7b90d12935a1a898f6a4c7c736e82d4466328441e3eb3a1a6b1cd2f0b0797ba268e943435666ca3e54850d0cd944ca4c35bed1)))
(b 176
(k 0x226b71e5be5786b4e882c303c9c5be77ad4b94742271b20c93345be2746b0ccd14ac8ea2e9338aa45663a849de59849a951f564db474a92bcc303cc5da2b56fa843de2e83a9e8d87ba4d1b89a3e3b656bd)
(k 0x284a92bc2a5a2b71cc8311b5b942c31ee95a36bd1ba7595e4c82aa266195ea93cd092e45c9be5b8fe1fd0b34612b5264e21731345d1f42d41275297784acfe68bcc932a46c83fa0c93345e654ae4af50890bed1f424d95e9e442dde2bd92113125e68eae5421931f46d0b08264a53135493b46d0b27677aae8dc4d7a6b)))))
(b 154
(b 175
(b 186
(k 0x958f2bd344f33dcb50795eaa2389423cd6a7bcc4b30b7478d65395e0ca76a3cdd5e966508a72dcd15ac54274bd8594e5986b18d6e0c67baf4b72cd262dda3230c68b9b272849af52a06b7d97a3c8fa632752d2ccf33de424848f18c6529c951c448ad61ab1)
(b 156
(k 0x17315505350795ccc468a6ea2a3521090ac69698c0c30d0e0d6b92dcc33c96a29b81079a6d84630e5a6a972107d1e9ca66d05630d)
(k 0x42493096c0ce6499eeb14fd3b4d40b586c249d72a96469b29dc7d2b18ca88b907bd95625ccfd494d416a892bc95295333c93a61b6407ab1a892a5ac3612d12625cd4b48d498491a81a429a8bd4fc5ce469d1513c84e9f491a097ab12d61b0b2167b835acaf70e57ba166ed357a4350b9a8c12e4d141d352f61315)))
(b 193
(b 176
(k 0x3dc5252191a5e8ba1a7baf49d1cb3517a7d9865aa1a599ef29276768b94ecb74ae0e3fa4ef31726196250849ae4b13c966083312e5495e871165494d56b0903598cf2529721269b254a11c5627994e5b8789fd3347cf320ca72dd6aff)
(b 156
(k 0xff4fced13f5aa56a0a8a99a430d4c49fa56218c70313172a4286a525b8c69da5707)
(b 131
(k 0x27e5883c92a58d34b51713ccc4999633f8f85ad452f7883cb0c1e662b90a4d453f3cad64709)
(k 0x10910d849ee83a6af14847324c1e32d8ba428c9da919ca4990d18186aca908aab11d4eb535fe4348b45ce5286731173aadc35a4c8329e133312b7fa464e9664983cbfc6324d6e0ff7dc5d211ca394c65ba5b070e591c24a587e1ce5630d263029331a5b0d58ca41ff4b2d54e08e3d93635ac489728848bfb0e1a90a2e9dac4754996f1f))))
(b 181
(k 0x949feb5224d9324b32f4126b33c96e0d641926bd988e51fe833456b7f0c36c9a210d5bb44e52ccbd28659a0efe87123226164999213693599451d4516168924451164a721d7a4a4ff2f4893cd861130927e85a0e80a1a7907568bfd6b49041cfe167d91a14b48cf3849e4b33ed15244bd41cb16c9fe3cc5906b58926419512d509689e4bd4861ab9)
(b 187
(k 0x4a50b454ff2bc0c6b142d7a4d95f3125279a16b509b10d622f4fe2f54e68a1c0c6bd224c32d62a246bd0226ae631d4a7919672985d248aa169a90d6894e5983cbb5194550742de6b9)
(k 0x545e6a4c35294552f21a0eba2b4418efe68ca50d2e61216aff4857f3dd0d0b57fa4f491fe84ae62b2311549a12869727fc5c45d0e78c0c52e520bd90d142566a58ca40bd94d14aa5b9a24b9e749319310b584a46a4a97295050322ea49d664bdcea16b0940d0d5052125d730b)))))
(b 175
(b 158
(b 106
(k 0x689ed4945c631cc1e56aa8a170d3340d74b8592e0d70d12da2af063ae8274633f2cd1b5441f53a8dca494a7a796497a548949f4814c5514ce2e252fb535412d5310e63dc76420d1ada17414561a4d11b688f62d4d14799a2be9ba3cc33ccdf35b942aaa2388da9f8c6338e63c99a12ced4792e48ced2cc793241b479269522a9be3307164a5cd693)
(b 131
(k 0x1ac931744f21c4b11c4a8989e4511f4410e4952053a42846a1a40cc552b701cc244b24d2364a2ab3224948d68490a4a5523e92a8ab0c0f3649e67e94902b5)
(k 0x989ac9526249a360f25ed2d7b18c4fe3b1b4ec939ea4646d49297174852394adce51665b97a5a94b4a85a97a89434b79194e30e91cbd4b4cd2140d570a92cd92186974e9121345b24d7b3f35c2c324e6093599324795a6196a23b267e609ca08d6090ec339662f30935494e579665ba1a214a92758642c93394cd12390abe768ed86a6e6b46d7b15)))
(b 156
(k 0xb10df35848c545518cd14ac23c815b9e447a3681ac64222aad08f86add21284b50e53891250a42b194b0c4366690a928c91b079688c68d91214186a079b474d72124e7e2bd414250d24d6106386a52498e681c8562c9)
(k 0x163038697b292a4b547d0b455190859ad6e8ab7c476628cc04049a25528da3e86986bd8a9a20b7489627922418c9358aa49922a4aa824c8a922562bd1520b648a54552a5235b83ca24c90d6a91f49558b0e52fb)))
(b 160
(b 181
(k 0xa94848c9623cc24af2153924412240952e5588dd499066896f29255151260fea726c729268bac6325b84d926e529d2b20e42bd0b184a563d96e25279688bd418949e4a949b24419923c9e65696e2969ba631b24c5925672a6e49936795881ac9b72ac45b2dc4da2a9320d864aca706b5ca4d1b2dd52ff)
(b 186
(k 0xd146490c54a71a25e94f09297034bc17aa7ad96e244af689ca0ea931dd03a5c5c3c966549125397a242c93fd31204f716d90b0ca95b8c936d1739473454dd40d631b15b588c617a736d82de631ec7361c1d19455173cdca5390668856d6ce50bd90ab284c8d3b52cdd49cdc30cd1569266095253849c857a5981f55e431fcd115e688fe6d98c730c676a2e1f91290a4d632b)
(k 0x12664902f78bacc2c58648cb3649728c8b13251b9bc24914ac1732130e360b1869e49130e56ff14358986959129090a8e9221cb2345c089adbdd417290a5c9b73753d2b256a1936868d683a2e81c857a2dcbd484c30935ca4261cac45c914992b395073c55146d6261cddff1504de370d4863228686a07215353b4bd1d3c59283826f21649871b10d3c9864983eae56253cadfef3)))
(b 162
(b 106
(k 0x2972b39446d6a28a96849266d90e07d2cb0ca95443dad63f4907d57a52728af4a6568a82c8fa5aabd093963f2514b4ad26288c60de31a6c7b52cd12546b5790e1391f656c32d5ca152bd1548f9da959e5312d5b75b26622a792d52b257296da3eac8a5e0d2b498998c6b56646b1da8fc6dcb370da548aa488fa08e31ab46b0d1258c6359f5033ca2a06d238fe4ccd1388de8b25c65244633356ab9)
(k 0x96b44c92dc68ad42e54e52d0b0b985c7d6e95854ae4651b4511c5491f4812b5a351047d2d1f5b9ca9ba56538b718ca75aca44ace54985057b3729d2b6d94d1e46523495124db2f4915cc5424f51505727b835abd8640895a6eed47c632bd6af3))
(b 158
(k 0x3cadc1e5322bd0e5ea745ec54b55245a93243bcc5ea825aa3a292d13b612b11e2a49ca76aa20e55abb5e654a2a5e8b1454f32f52737)
(k 0x668669fc912bd6298a2a5bbcc85a4275a52bd404df2161e48124591524994dcd107f43902a4a6e5b8714896a394932bd631913f8fa62a8a4299a2a838d72979a02c32160adc0e52793c50b6d9a28f894add1f42c9375a4227f0b46d4d2d495a92f112b4dcf24cca49591f14b8fa56499a2799fa3a0793eae4735251d24d632179a02c9))))))),
(b 112
(b 131
(b 172
(k 0x9fbecb53c42d5628298709454a18da23f2b5a986ff0c3164712a83ea8d6a4cbcc5365678a5a91a1699975544b58f858c7d334ad054b53708fd34fa3aa8a1e91347d232aa6e52d46221734de4e9fa5a99d450b0a6ccd23a8a0b1307d5885cd634517399ad6a27d92b1f84850e4eb54852f42c9ba965ac4de679)
(b 137
(k 0x95a029192389a7ea1a6e99a4e97b3c95bcd4141454656a9a629d9628992a8a9e282a5b111739192a9993b09f9ee9691896794cca38f8852542a36798a46255339fa0a79898ff09)
(k 0x2d62aff3ecf341435a6a67c4c256169a8fe12b0b4b5fe24e792d5152250b84a23451e68a860e7f2b88a8290a328f896c460a10ae558c369f4551aca10f3519173f3ac2a34d72aba798898cb4d2949549e7e792a29aa2a059a6cfd35394a13ac95919fe1337)))
(b 166
(b 187
(k 0x9bc54f12ccf357c7989acce064981f56249cce1aff0ff9ba06988ee6ca2a53b3c2a9e298912bd25a9da0685a825ea6a7985a8e2449428b14552a1a96942792f5fe2f5e27f)
(k 0x84d153354cdd24cd9086bfdda3fe1698a2a8ba064350b789b343093589335ecd540c7d1ac8d5197a9da2a6cc4c15e2681a62418f631825c7c84c4c2e73393a0c6309ac7cae7fa4ed63cd5f3345ce3e969fcb32f6762f5094ed2f455e337))
(b 110
(k 0x13786c44ff36c08e7f7f94e88c540fe36a8c634eca720c8984851ac5fe48c7d3514520cfe3187b29e1b0b0fe838631e61228c23e8384a0695a2a7f52a1680b3c86881a0d0d18d0b06631cadfe11f86a0ee54ecd942d0358822e6e89b94d940c23eff455079ba0d0b1fe9f86657cdd31cacf22663a89b0d15ccf40ca581e606ed95aa684a0e9d9fd46f3)
(k 0x599f5463d8c65eac49310d589130b07f225fe2257a529aa42967150792ccbd0936cc24ff8f891a252b2347540c47ea30d85891c24a5a5703514d9405071ff0b04b5cb073fd119b9b20fea3262a29b28324e1285a031f67bacf31094ad2644a2617a919fe528aa89a2248a4e6e0835ed0c912243c97a379070306b5e9230d8590744d2b4550d42c9921645a45e6c1))))
(b 106
(b 187
(b 172
(b 166
(k 0x76dd49d3ccb31a4c72e2a09667998e94ccc59a52cd26e9694e32af41c5463f88e538f6319275f)
(b 175
(k 0x8ea381cccd145488c2c4869a8aa66a5a0f2911e2eac9a6abe94ab223a2a6a8c6f3)
(k 0x47b1c793149b3cc6388e4d8d3410e663c440cd8e23ad4d517a6389198c9b8f9e64b9b29930ca7a7e8f862cfd2d9188fbcdba4ba6618a47a8c10d1e73a5a1c7f9071514e922c3949c68a9a2a0a166494b325660fb2923d153450b63c945469aa098eb7a2a7f8a5c0c2bf8d66bfca6b1b1125cd9998accfcc7355e627f0753cf112161a7e88a823c4c31e4b3a8becd50aac69025a986319b24be065337)))
(b 165
(k 0x2be6f48d4b0953998a459e65726c1cd7a91866a714d908aec1d4536d219482bf2594c1d219e9e69692d829fc26ee70b13723c871bd5f52c861fc871bc0ca876291d4644c066ff4ff061fcdc6f1376690f4b57ce733)
(b 137
(k 0x254c933d293cc5a99279a2307079ad59f052ccbd)
(b 95
(k 0x48424729bf8c70745cbfc2cff2521f9da40a2e8586325285954692559e59c944858d33caa0db8a9554d33cb54b5fe409e64cc1f99e4096a4329c63839a3371fe6ea52768555e8da5998e3fd171b4f32ccbd3c66f05)
(k 0x91bfc4ec2c3fe17050ff998796791622b33799664e82c7157f9f6ed3151922a889da79a76629e2918c7073f9a33706dbfcf36292a59892c2cfb3c511079519e252abe247632853f3c64a2d473294f19bc1c3c67aa2c14fe18e799b65edc41f4b557e0e47d749ba2682c848a937a698e5e8eaa29376d91f79bfc0fec52a9e64e99e85a54c729)))))
(b 175
(b 131
(k 0x4252124a4eaa6023a3c7d196bac772a5225642f70c37da0a4eb652d16e266c9314b72d52911f9fa6e99d34f227f413dd3a25c6d52d375dd234bcdd133a6899cfd774bcf7aeac21f63d1a4a52d53329ea2ac9e612267115053f3952f48cc3a661eca71aea3094a58f0d)
(b 166
(k 0x12d51a172945d033dcd909d618aa28294ccc4266688a5e94ded46639455052f50d298597b0d)
(b 194
(k 0x999ce970341ce50b384bdcd906383a167b9b272ca453616489ca76a5e1030b3948f1ce820c385a6679355413761212a7d23cc74cccd394b5356530d)
(k 0xf7395293cc296bbc46668aa3e14d23c9ca6a2333455e6336530d41cd92222ba663994e5b99e2173f3252d0dd2a8d239a54d510b86a4294926729b27b9f481a167b885b0d214a4993dd51869ad3a12af74846336493324f30a3999337288e319270d1ee48c6f11e1a6ec2d1f55))))
(b 193
(b 131
(k 0x18f1527e7d9ca2964296a0b11275190164f2a5b88a89e6ba6492b091538f84fe671f60d6b3c52d8481731fd4612792dd2915184a529d91a5f0d)
(b 166
(k 0x633b44263e90a1b6b45d0324218c5e9476f29d835ed5f839267ba4f3b092ade062c686c1e528a9269da5ef1)
(b 110
(k 0x19adcc712c7b04b5b8f686ca4238ce07cf6478ae25b942067f1bc710d8964782ba3c7b3aa8c435033ce9645d0d789ca0ff2926cb729d154ce0e731ca78894cece54f51748d5f838c5c1cff435175ba0617766947074ee3e63)
(b 194
(k 0x8690238a0e2b90941cca44891e2d1e7fa8c47e1a7f91e9321a639331e56f24d3d23cb784a2a7f90d45d0794bc4424cd1f8509fd8e1f463c34b33cc714e8cd47b940d74b81a668a9ca1276350c5c612949ff4b8b899b0c84a062a8e23da1b4b12ca35ecf118e0e73)
(k 0x40ce717484ff3946324c4cf1672859adde2798c649c3494a42318e26c9ca649e67ba2a40cf10fa4ca8290c1d2d8692d1ca8b96696a7b093642567a71a3296a2a8f8e3073dec69d)))))
(b 181
(k 0xff4349124ccf2ccf3163838319f6526c8a342c8598c9386a740ed46b187e1e6a34c8c9c2c9b58d3b129859362736d86b74c6b52129490e4964238a7e252951d5fe4c9924fcff465156c86f18c8b25c03f769e6868724cdd2647fa12a081658709055a8a5aff504c64cdb4a8a8263a52889ff2586b447694612d3ebfc1bb1186cccc768a0e14fa0c352985894c867705)
(k 0x16b2772c25211e6948b7bc64699a5f0d14b8696a23a764dc5c0e6b6c3517a5a4a31c0c27e975a91e26c4752d234fc973a8398ff4b25d320df4543439d2c9792c2c0ffb6c264697a4212131ca475858a88eb090949f475b68ff31d0f234cd2f42c49d0b4e9ff252661ad10425e2499ba4bc9e1a908bbc352985a7642e2f05)))))
(b 187
(k 0xff0538c318f24db449d1fe799461ff0548ca3534fe2029110ca31b41ff29929e63fe0a550f382a164d9fe796887f3540a27f23e1aa33c4416de85a3e634ead4cf21667886499b2868c60c67d2246f1dd3aaf11e12aff42c77678ca26a0a8f88598d0540512254731dcc54e863c1499254c521c255ba118ee633f84ac55134050d0ab0527526bd)
(b 175
(b 131
(k 0x31c7902761b3f3c83d8f239c348d3dd8e08f0d51ad49521a2970d4d5215cc47a69b2af9098a84a613353dd2115184c3646b7)
(k 0x42d0d3498ebd28cf3079859464992a3e831c8c4728c7ba1a6b5b98e9d091518256534d454e657886c2ce5354dd24c23d466a8c63e834a3c634a86342cd6b74e98f390f20f67bc2cd50aa8fa8d3a07723a8c6342d6eb50d61ac6f5cc972dd4b374f324e16c10935ba168aa1a13ab74551f31ccf1ad4705))
(b 193
(b 110
(k 0x4554a0c71f28e7a10651c7e1a9d3fcf11093fcf29e88f28cd518e1ab709d1561207d63c8d1f444247273c612793761ad10a3869fe728c68c886b55053fc634ed3f8fa2a1ca7f20c632de0ef3)
(k 0x3c9124e8ff2341448c9345582678a2c3515424934ea3e10b1531e0abd3cca329678834a72952aa853cc91478c6255353244a51235c1d2106b5187d1ade231c353a24d822956b1cc551f4ff25284bc60a22af12130d3cd354842a30d25485849f690c8da2b7))
(b 181
(k 0x6ca728598d0d28c8310d28cb79286abcd320ff85adcf310d72a1641a74c6b50ff868849e49d319225186b1ec428f7251ba091b69ad2d376466312386936239ba875b932d106cd0ed651a0e94a16a2894c867705)
(k 0x7f40d0d71b04cf2bc20c635e93292a7448d1e31847c0ce6b72d4f321276a5e3fd192d4f71095a9ff0d91b44949e226a9d2958e4a88ab04f727f0d3ccb5a484d56a9ea74853cc79255323fc3fe464aca5030bbbc6a30d92c2c30f0d85a2e28b0b435fe9690e267274bcd978a2b05)))))))⟩,
⟨(b 117
(b 91
(b 100
(k 0x21b013bc623c9c67da0b2914282a5248e1a9aa2e7eb7c9501c50a3141529789124a90d41489a1aef4c5213cc24298ee4b81a9d50539d174ded24291e23d4b398425eb2345d054dc13eda9b9bd12ff)
(k 0x212cb2553148519415010918a9129aa12ff073829fee703f14c8f1f646246df244f3508b6449fe3988b96c1f89e7f91e33a6a2a9cf234dadc97091c55eea090139e526fa0a034c5495a6bdd054b42aa6294c04154ee4a922e7b49f6a9))
(b 95
(b 49
(b 179
(k 0x14d90a7a79a5e949f229309af96c859fe292b584c8c20612869febb0df31c22612ff2a4b61ff091d5054b82053b093fd77671fe79a2a454bb2d61337)
(k 0x86c25210ea3ca7e638d619c5c40642149bf8a69bc8d19484f584a5e7ca0b3b121b9a5e3e66e11e2e3fd013eca13bc9e9430991b444265e8aa1a17399c24ef4bd3b8b92e5d84f46b84a5a8c8d52f3fc425027f9eaa11f646f12327aafe97834c85094bd670c6a914d2ea789fa85495a4f513d5694273a5e77d3c891de84dfe46225473bc8ca5b6740c4853a84d3d770b))
(b 98
k0
(b 67
(k 0x5ec5d0342d2324685a3678c64859dd2900ccd30bb387fc6d0345cb63fd17167448d30b4ad035d87d8bd3deb6a49cf4f276f5918bd3e50548d3b45d299bc8423e4685a6e8b885a752345d375d97a3596eef13b03d7623a06a789aaaeada869e92ebb5fcf51dc478585d8dc225764b98f678d8448b6ad8ee4eb374f2f44ea9235a765ba6a5edfe4648cc73449711c73042b1e2a5ac6e6f09)
(k 0x82c852f10c73019d6e9e4f4ef5dafe23c2cd1))))
(b 93
(b 67
(k 0x9fc2d05253134dcef4acfd06b3b83b9acd189a3646d3b7eaa41c626299fa4a5093fc9d478fe227673ba9448d1b84a167e8e2309e64352b46cb3c4c8dbf53794844c25fe236f337d293ecf93c4fd3fc42e7e8da6e9d9fe3bc2632ad0f73bd8e216ef44cfd94a368c89fc8d371de94a333b56d1b8492b2ed1b4a4f17992b10991a628ca56852950d3cd373f5feb5)
(k 0x14a7fca4a93cc4fc7ef9081a495a5094b0908c8d246a36ad2b839e5e89c2d1b37a6e6b25620aa985a127ea265a89f95252c4cff4dd2b689ec3094a488ae9b8f357c5096b294848dbfcef2a8c72b4ff3c8978eaf54fc9946d13079899e285a36b54dc258ae3ca961273))
(b 89
(k 0x409425b11a4e8eb23264a51cc15b1568a57372ec5493a3590b52c9d29a6e2188e2d895688e67b13a548b60bb17424952f4b539834c2c1ce6985a2e8da2621aa4d1359bc4e8849746b1a55a2790a4897a0fb89c8ce71bc5b06b898ee2d9fa5d549095854d364f12b5353e43fa26e710991a6eff2754a1092d97a428466127fa14fd44cd2ad276168faa90fd425296f9527fa94898d6849fa9d3bd7663)
(k 0x10b14a2569d2949d8a52769e9fc2c46548b610a99234a9275378d91b7e98c42d0944d324a8232f94294c3490a3f84644c2cfd529ecf103e98d0a8da5242c3f508f24892a548274a6508372316c431cc2991aa5922548fc276465498cee42c1768585a76a544c8d3f49d254471ccf6b7)))))
(b 99
(b 122
(b 67
(k 0x3fd1f4ed05434939dd2924cac9de0d613c34ef2346c57e368fa7691bf413b79d54a682a568d9051ad394ad1b94c4c9ba728d91e44d1b2160a398ee918a7c8d1f2cf1b44d6b09)
(k 0x13547bbc574a4a11e6809fe8d87b9ff5b3ee2e4fd171bc8ba7f3747d49849443f57610ab5849f679a563ba641ed671262747cbe27e472ec93478331ecee26703555393bd01424d13dcdf1306f1dde67f82abfcf31de521b4552948506f5a9dd1b8485290a98c25414a4a93fe2f05))
(b 102
(k 0x5fc0c5fbed0124c1aca17f9ee1ae027e831bf51346e1a8112952926899132072b3fc7f9ee7d92b3edcf1737894cad01435033fc2aafb6792689c5c433f4c68f02bc5dee48e028182aa4dfe9bb447f8f2a9a8281a1a97a6a2432d435019484195c8123c931dc31e1a428aa408bf2848f46dce9a9be2f05)
(k 0x2529d4acef44d393f493424d1063779ce13b3533dee4a5f627273204d184c5c1d59e50a1248cd14ad263d8cf1cc8f424c60dea124d590638da322aa02cf086ca4c682bf420c6f86847a36e76788f499431713f8fa362724f4162f09409331bd21414106792bc9d0912931a120c6794ac75424ae73c8c11ee64995b48ce707cae82ace19873b45052d4de41c5ceeff)))
(b 113
(b 67
(k 0x8db3c8f214ad3f47b9fa7d8b68a8a0a761a79867a3cfd7fa129511e47ca5154fe4196e3c92a27f0940d2b405053f48f4ea26c9052c2d1b829629595a12eff3bc9b4f56a246f745d0546d1539d1313f9e9df094eb642330138cfb95a0a236e74b62e101408ca52da50510541d4cfb9090513b7b9f682a3d1b898f7414fb435013fdfaa9)
(b 83
(k 0x9d204a9212909f24ea0a3689daa72154890a3d2d648ec429024a822af9908c5524f13a1faa93bd3d4150933cb52046d37afe1de9d324a5414ff1f27ea0aa92bc5c0fc9d3be8e9ca1226efb42d150fd0d405f246c9d33cf92a60ad9)
(k 0x42cb70438b992259028f0ccf12552b25c8d8de95a2e0e78587e9fa2e2eda5523c50b0f74f50985a3e788fdb29b089d4d055492378a1a9f9b20828c4a74f55c20aa93fc95b49129ed9c2959211f2154cfc1f2a92d5ee84b6616252d93fc7fa144333c0d28f216421f682a525389840642e73ec80c159e78aa6567b)))
(b 111
(b 83
(b 157
(k 0xa527447414cf1024e9124692210b7fc149d2d542548fcfd03cd1d029323c486468ba0a7fa122948f5461657)
(k 0x20aa9254a504c2751e8fa12d90e74e8a2829dc1dce74e9969b885b651e2ce3bc2d3b82a4c3fd2a1e4e7425b2808ea45c4a4f778b65213551b4e96a45c9d49c42e5b053fc7d46d524095c51d0349d2345cee415924ea1a284814249324448dde7ba75b20a14eb9c0f2cb7f9ee808aa4ec9d523f10b6c9094aa768d99240881414fd46d5239ca91e4c90ee84a54fd4e96a63))
(b 91
(k 0x1966c97c45d1e2ba4e399e33757c3c47f408cea588baa5967a8e62b8425e2d90f55093c794796c770a9478c6868c913a05c34ff3b94713a649ff7f4dc3fd694f44e8f9f81dc8fbfa6ea38af7b0ee2b91ef18b83bafe81225eb23)
(b 89
(k 0xee2346c810ff3a8ee40bc44dca67888eb12741522d80616246a12a5e2238863997b3c66e7b0d9788299a51b45d3710d5257)
(k 0xc9a597c21b3f2fbc50b0a140a1605f78c8d3a5ab64489520736cc2d3b46d424a89516cc67f13748db2279522745f3192a23a6c0a70b4e8e6424f5434ff26c95788205363d8af0b0573d6bef12d8a9a589d0b5508d94e94c9526c4e9fea49ce5485ac25eaf12764a94a5a97f3d50b4e98e4677))))
(b 122
k0
(b 95
(b 102
(b 185
(k 0x2ce5f25c4193a772164b8ee1f3213fd05205062427f688fc1f22da5c779f8fa47a6e632467c873c86029592b3e4d123dfe39c4f1e4831dc3382a6e93)
(k 0x91bdcdf4b6b2931197da0282b3c8593a6ba5281a2a43515405290b14569a94c85ee679c611735b7e0a12e3289e50a5e8109795a162a9ec79216242633d6468b9e2772069d9e28b8812844059e90a747923e168d9bc37691fe828f6479a2257194a4d11b28bc165e318971bc18d1e16df239e0b0b08f7c902268233f96221cac81873c8cf57fa0a9bb46425d))
(b 137
(k 0xe7091aca48f284d509bbe4cf23cc6939aa50bfc0ba8f8498e5081fd4a4291309435feb51053bd3a63890bed9e24eef284937fac423501508673191e404452c4debd)
(b 92
(k 0xef0909d3b8e3849fe11d176791719c731dc7f0e6ff49ab47b1bc0c6ff4bd093484e9bc7f49885a367345d9eb1)
(k 0x13b2110b909aa98a2e9da568cad523294930e61cc9306367cad5a68a0a3781fa84d52fcad5abfc1e6428497a0e77d943215644853973b3d0d17e3ac24935884dde7212365fa0a42a6f091d56a0df8cab2a10b1869f68097a7bcbc3ccf2429423cd624893a498fb5ec8425c7532d621aaae5f8ee25e471cc7f2145d31d6a5ec25ea81))))
(k 0x31ac412b34a54a14143f5892746d3f48d0b4dd1f4ad6a56bfc3b8de1984ee430b105189fa93ca44ae267fbe4c6a90620e6772c4634dca506f5ea6e4b94b2b7fa0a4e847af4ff2848ca75052942f51e82a25092160de6d5893a737a8f5434df38c8ac1480a0a195ff273ed5293))))))),
(b 136
(b 166
(k 0x88cb529252973cced3aca133c26f295482aafcb3b499e62a62a30acafd7a619424bc973e5350bd284cd76d655267c545f95e5c9865082f54260b8d294b4b90575f942478b2ed2bc1c57e47942c35499ae70ac9c6bf0f4b33ec4be3acd164af28294b0d521531d3ccbd5c98af1)
(b 172
(k 0x4abe4b90a903ecde47211d4997d8ad9e53f3e49fa3a8093676b9e22bd33440632ac97a58a722a4ed2fccd2447d94847aa49528cb116254bee22c3252549328e861a8cb302d5f986a978a22e3)
(b 174
(k 0x1e54a5692a6199f293acb32c4b91d6609e61825cb9cb17ccdc14ee730e02719624a9da17b493adf6bf11e4d99a2fc5730df659972859827582fdce5323d371ce5f91f4b3ad3f0ed9fa6e37a6df2a9)
(k 0x27ec154a52e323a8c9de94a62618a2c65155449930d310bda2953293be2e9099efb3acf31419199e799e294c3c91a8a7c9528c9629099e669726197e79c2c2b4eb306525f8bd2d2679ce17531cc4e794b0d5301))))
(b 148
(b 112
(b 102
(k 0x2b4fb404914350b30c46457525f62fdf2809a24897a6094275c44284c5444c2a8a3e539d6345122256229d9e0e31130d0132c5d224810aa57912915fbfc1123894d168ea0245d115451d1e8411dceb2fc71564bd225da508aca22969c4a12f4dd6187117c555a51d1043ee228ec64769a2b11599aa84b305)
(b 116
(k 0x1f650987050e26194a449f6799328c82ac14f31e62a853195f67c9e5620f2d12c523111117da7280a3214938bed5e7c92e408813ed4e66b3c2c46d82819622b13b4f24091212ccd4459e20279284812bd86134715a47d1dceb22522ff)
(k 0x3b54e5e92ccd2b49120a769f2859fc3ce2a2c4f93cccf2f622778c533cf330ccd7f858c447f264c33140f24b8891a66a84892f4142f9629827685ebb59a7182cdc768779e4154fab13acd58895a6687d2c4ad1c4cd205fe1627d488b129d150e3051dd7b0d07982882ac4ef284f307d589422595e1e9e62248986d9)))
(b 118
(b 102
(b 174
(k 0x23cff0575f9ba36942914144d8ee082d1194ff5f9ba1293d984693fc7147a9423ccf38942369227f8d33115e3c9e2768288c2348da299222d15c3691e6e995f205a715446d2860b59071544ca2b9051c51e9092a6e97afb)
(k 0x2862e94c150b3e5012527ca424c42c8e2328fe5e92250ca4411a6021370b344cf4a51f485fe1176e8aa9b0aaa123c48652ac90a6f8c60b690f99086fd650d514ed15d374860a1431742d0533caf48417d371f21f377fc9cfb094c55f24ea62879f61f6528af29286021dc572f4f929a949f2657f89b17c713442aa84404b250ca60ac5))
(k 0xda4d8fa659be0c59c9949b17c892a97ab10c53f9bead0653c8aa06279224a10d115e9691518f35697a7717a1113f8dab10aa5298a4d99650a2258afdfe4e8789de9d3fc2a95abd1e4a586a54af20a7d9be5690a5094a2fc6542d112748f57b640b4559481565286bfd352149d37c829fe489bf11529e6c1))
(b 106
(b 119
(k 0xf38fa5a8b2b4e33342527f2c82caf4a30b27937502378a3c44ad1bd1f08f95cfb514b2af95b0f4599aff2222531132a1e40832bfd053e46f718116577fc7cf104b4ae3388a3e8ebe42530f2b8ca2a9a305274b2a9)
(k 0x111122828ac9e4af1f6912b26d88b64e32049537c829c67d8488b35952c0f4ca348822a8b22bbee22a90da3c9521c648aa50522e4e578df44845d2c91116fb0f2488fa6692b5988bfc0e6f1869f64586d1cc8926c8f7f87d936828f41a5fe592bd52bd))
(b 104
k0
(b 114
(k 0x10b0a97da1694913190792a57e4dbfc304cd5095305)
(b 116
(k 0x7d8a5bec1955eaca45fea901e43d6092ae33ae226a93a14988964fb3540f58a7d9ab19244ac9e2949f682b8d52455012450f38d0b414ed2559e0c12c9bea1139446a209539c4477165611ed42758ca829e4890657d8e23c88b3e52964479a595e01afb244edacaa4398f228c734447f3b92e165525783290431224a145b3dfea5)
(k 0x651190a8ca4627f8aa65524d1678f906f47cff32a2c551e47110f88ca60a4e9642b8571bcff42c1bd17053ecb227b8c48813b8793694c1622a10a1949fe91274fb3347c886d36224d8aa429f682a3a414284fe4d9e469435fee3529513fc0ef3f1a93616d1e37a5225288be4fb414b2e3244cb285526ab04af)))))))
(b 154
(b 112
(k 0x67bfc76c151f0cb57c2c608fe7d91a539a214acd3c51782cdcf34044163e1f6cf8b922579e227ea33ad052be22d9162162593147729d7a1f6d54b4ed3342c59a96a3e76c15fe0f30b1517d8f148d2d3e94ad1334c13ac3b64e78c162227f1f30d113ede70d)
(b 106
(k 0x136bd51529364c912d4a66f171254a5cb0b28a7da9a8f92e799da12362ca50e5352992a5a65896c5d2902aaf52b153ce6eff1377fa5276c145e98a6e868c7d1757cde4b9da282fb445173c49719aed18688a2e96a46489c6669db7f438c947ccd3653205561bfc91274b39282559a40af4c5244792748b324b325cd93ce6e0b31130ced3360b0d)
(k 0x91a1691414c90d98a9e685a0ab312394a1a599429b94e3fe0abd0ff9b882bfd354dc9d529926c87d26ccb274c923d5e51b0cc5)))
(b 124
(b 166
(k 0x23ea9104a12f4ed054c7dbe5e9665cc54c909493ac36c972769164a4c326ccd3b552b107caa4b32f5f676bc42f55e6188b1bd3725d6276847cde9bb34ed30c6137d4205957c7c9749c26e3e4bb35374a449e3aacbb552ff)
(k 0x8764c7cad0ad79b0ccd3b428259589927695a5c8ad972cd0b948896ad2c0afcacc559a5d2b42fd228f9db27548af53c21ed239d65310af92c9d86ff0b1b482cdb2af47c631fca9648439a258c652105d8cc7c4364298953150ba4c94e4485d54ca4b35e84355e98af4c92949b1a53714ac32b4b948421d7e948a5c65d69baa5fefb))
(b 118
(b 166
(k 0x21e6523c9b0df4eac4cf3c4a132478b04812f428d7e6a9425eae437afe88a4e314fb28e6243862daced38d012f5173e62a3b4c54a4e378ad250aa40a996af68a9b942328ea799be152c51f4af23e1a948b92849733c8526c26cf29492962a227caa432abd7e21e96abe769e47545ca11424dbe4af0c59c9be6aca54aff)
(b 174
(k 0x2a4bf36495038a72a95f9e6649b2990c99492a162e52546d2be1a5e831b34f92648712967a968f54d6c1227fd957ea69926cc94c101e63ea31fccf25caf3e57e6c982b90ed8aa7e5e9f27981967e8aa9aa9364195523ca54c99498212a9b294a32fd3b45da337)
(b 186
(k 0x439fe5fc6424b455f92a29745a697a152cf52e029ec5cf34844897a54856bccbd2a457e7280a7e5e98eb60c531ac4a52a66e18aff254912a50e244a94cc342b5fe4a95315)
(k 0xf926e8a952233593453d5061abd244bf1726c95222ed94dce58c9c6cf10d5197257bcc225a25362a719e6548af0b95795240a1457df3392968ca2abe95f255f843b8d8d1cd472e4bf15a8b8f2579aa5ec54f386886b8cf34566eff))))
(b 166
(k 0xff0dd7f9d62f8b280aa4f11fced35405587ac62242a3a408b14c51520418a571951676abeff54843d46712059ebf0af3ad9e549e62c515354f188b64315524c99e3fcfa649aa116a94497a21eff44515474e2081bdbb4f91d4d12f54f37)
(b 126
(k 0x52ca711151a027fbaccd4dc2c8e2548a6a29b24dcd91f4bf5395c4f61e8099a8124226eff324b188a8a80888afcd940632650795395e46a6e3ea7e758c63f8e2146714657ed1)
(k 0x8ac861a5494ebd3cc1b34b6897a53a2a5f95203cc3d7e5709faa4be3ca6e6521a3e83d28c915fac69fb456260c441a279324bd8885fd151290845dd6111758ca8b45e3e7cafc2fcca7c8653e58a6ec5552ff0acbfe2ab4a1a5ea7a0cb1547cb12bcf92f4c1889d6d5))))))))⟩⟩⟩,
⟨⟨⟨(b 187
(b 166
(k 0x67bbd59504a9444e32bf2925a8fa3686af42655b66972208ca4491e3ea620239dd9e38d6c1c59f695a95e62a8c0e2b55982d54271c75115498a7798617271284ed1e59e23b594dd114d52d5ec54285967798657838a771d214f3154af2cc795c98a2b249a5f1d4a57af1)
(b 154
(k 0x2469b4542173148cf278ca535444a32540639fc1e52686168b9e29912d919f68ba0285a220638a94659c1d1742c5aa2259831af4a52ce0f233c653491362c4052cfcfecf83a16b53c65259c94b922e6096607f28e7e39c452118c1cec69d8c7150c7233c60f371235e9965298a6094e4a9665196227e9b1cc6328d233c66e2c53f48c19e7f91a9a58ad4f192911254b14c56f29d0b17b233c57303)
(b 146
(k 0x94aa476a4626b519baf44457a8ec1ccd2ccc100c74d8ab05520f2a9264cd59a825898a22a8f46d4b41d2150460c8d1f5ebed0b016e229560952618c6589420f2994dd8a2649b3141fd8aada16632857b03)
(b 174
(k 0x7d518aeb93142450123d46244f28a92ac3040547296796679972a4894c04f33b4eb3cad49189bc6c5d4fdf685a0e8184dd37034553148c46e2a23e7efb42cbca9298a5aa59d647973013caf40d1ad98d4946d3f23c2a97aa599e6686562cddf683972b1)
(b 126
(k 0x1e4ea5992b292f407551ad4959497b0345caf314b904fd073ca36b190a728f8b185a3af3465150811c4c551a2a1033723c635887323d3115b47c553f48ceb5ebec08e795a8a901664691466524da72b531494af4c6207190a35a952b4a2b299293940d7301)
(k 0x3cbeceb48c634550b41c98a925cc042c5037997a91a1683a028a94218c4bc353d2b4811949504ba445531c049d076cfd3786a0283a36f394972c3129405524ea06a497213f589726379a4a3c4a34dcdb0b9245e25193a79c050b3ad6a41c4b475ada9211f5b4fd159ba428dbed0b05aca4ea8ac04b93ad7b19))))))
(b 193
(b 166
(k 0x11b9096acf11b38ae49331406b1c59ab3678a95c8716191208e814252936d6a62d6c19f17ad9a24385ec34ed47c446b668c5e669d828edf3b1525e9425aaaf5b838b530c8ea84e35048eaf637311095a99e9a9074edde30479424a5224c530dc68c93b16384a3b1733d075095b24c32e2f3b4b50712f8bc6d0d5ec544b57aaca325a9529d9094a4a938c18b5181af61a8da9218b773b52f3ce0ef1)
(b 167
(b 67
(k 0xc38c9de9d4851133ccd0bd849526d96e4a5de79b2cb93142f5de9ca3262ab694952eb15b9fa362b6cf758949d69fa4672dbddeb5)
(b 211
(k 0x21c4b0cc2d4ce788663f98211865a1cc121a6c187098c9829090927539719e68899e759ac629d65aa8c1d79b5ea723c59b3ad6a7181adf6bd2a4c32d5828304ab05f68ca22679d6425115a84e4d729554ed2858673)
(b 55
(k 0x12113f41946b515c732ea9db051b01c706e5aca2e52a5a435e33905bddf1146d3b465723957aeb)
(k 0x77a756f08e2a4b1304e33bcb3444cf358fe628aee50ecb72d4c188e5b85bc6d365390c4c417a589e72a2a4c4b330c97359cc272f13ac0a4598a6096a207313c5063acb551dcc26d215ea72678feaa8ca8693254a22718a5e2ca938d1b6084c966ef246bd464a12a5d62463ebbd21454f34450d116cd46c0ef989e4fe8cbad6a33))))
(b 165
(k 0x4ccfb3bd190b75a9d62e6ef43666a3133305633ace6358c12f4cf30cb54253f2e519285075b10e9a98275a422ab21304ebad886dcd1748486d6cb5475194185ba3d1d3acef51d2c8ca3a18ae34945b9965abbe2e3cd2938e1af1)
(b 168
(b 177
(k 0x16abd3ed1146ca103cadda28e97a60b8d2133c305665c83cccd6a5bbbc12ac35b881264cf5987932c9d4e48b5888ddbca74ccd156d6af7)
(b 172
(k 0xc11025ca72c30d21f98a0aa4b28d860a38dade72669728e996b11398da4678af446c794a5da8ca46297113dd23588ed30d197897ab5)
(k 0x4c4f29abbc1a2ae9e5354546377a32b54e51b4744fdf60c67903f9fad49930d1b9197ac123e5e84ed6af12f51547e3217afb7185cc9cb532cb3304bd1512d57265936599823597a9cc8ddee50b1344cb8fa728e865ac4e34a4bd4664650c2c5f739304bd5b49548c5ec763721)))
(b 172
(k 0xc111b4a53972926c3314b34743adca9f93f5ed5b396465351147636bd058a32b91e4ed5a91f4858694926f3054a9ac32cd1d719294757a659725abc42dcd18d845da2a92c4b32dd26162d12458af7)
(k 0x166c109dbbd671749cf346c2527bb04ef918485072323d7a61a366785eb9427eef60a428e97a0bd77b05d7230aaaf5ca90c6e22252b13dce32151d2b4265ee58acc4a596718d675a3a51aa42b8d628d1d5b9ca498c65698a61b3c4fd06408e66094e15b41c7c9329dd656c4b3946309e78a4d1e2c7553ad5324d3f48d4b121aaae2b18e675a7e40d6cf135af62efb))))))
(b 181
(b 166
(k 0x9dc5d6b18cd14a45e93694c2c485071b15b8b8a945ccd58e76b5a0e86a371504bad6762a4b9424af1ed06628b4c351754d07b99daa3)
(b 172
(k 0x2c5e684a720f30968922c338cb32e51d3ac485397d820e2287759628aa3abd02c696f346e2290a7283a0275a2a9182e5e6a32c632b5)
(b 167
(k 0x3cc515d65a90258a12a4a42cf2f411780aa6c28dc6425dca5aa165190915b75b1685b3ce591a3628cbd1f6c32c4a48ea4cab6b5a5ca44d96e75962629464c966063859ca792c49928d6a5cbbce3)
(k 0xc346cb12d43ad6e5e972173239f85a9ca5ec8cb34c4b14d51748652ef2a448515688b72f5d654817aeb41aa52928c252ebd0ab74b3462efb25a8d865a6d2990afeb1a3a8b973092a645c8730c56e2f195244397a31c85527794b484a3067c9646a59520ef31c8d6a51bae5301))))
(b 166
(k 0x1528da0d3b3457325ced0bd869e6949d63cd298d99e5055f8b9e41436133ca0a12afafb1b4ec933462e9ac5417b2d8184b57a5c96b093cd1d4d529024d7a5ac264eed25e1af1)
(b 172
(k 0x17258bcd4903ad5b91bee428b9e285a06bd0d1798789a284d6d03524b98c858b2ca92f49d244b594a72c30c38d891c74795c5394bdf68584a552d12c4a5af4b3788ad9e4873c57181b8c4fd5248a72199964c99a7892a56935424f36198a34509504ed4bd39314f3588409e519244f30551e612b11d56af7)
(b 165
(k 0x475e2f32329abbd1538cfb3dd53119424fba5a3a8aa6292c5c25296b3cfb8d97a2472945ddeeb)
(k 0x1df49609cb230ada0c934fd4b54931486366883c98c3caaa8313fadd7c9534468a365e92667c8cb110e919634b94c5ced3c416a60a429c9e29aca6468b8659a26196b177b8b6b8c6197a58c8430eb725454b533ca4a425ac66365cc2438cf73ae320b58b966f72652509ae1ceb3aa4a4c9e2588eb145a4adb3f91ca4b9779e70b))))))),
(b 175
(b 166
(b 172
(k 0x5c9e4af314c127414b3388885bbd3a71902c331c24cd140975474c5445c66ea5a4b6528daa43c952068bbe6eaf9f51b3b56e5399a2227d619be11db5e550b34496ca58a26f115cd5f3b4c52a29ca36afa5296a8a7d29d8eb1099986934798a23da31ccaf358ca8d94ebd)
(b 182
(k 0xafc74c331c5896ef736535050b3e2e3453b42e6a1279545d5f4ec57c8eaba063aa90acb0d028c98a639323051d2beb7334c350b7c1bea15b93246c634ccf73358663830cefc3bdc554c33bcfa629126e98c4ef0e9babe65ac2555886eb14b7624c305561b2d5329)
(k 0x9d619a2b1294a72229493a6fa3ab72bc2851b2be22b9055c866b378e6bd25227694a84d52649d0718c942a96095e2d668cdc51632afaa4d940d395c89ba52931b30b40d7b3502dd1e473766613d26458b6398c6ab94e30e931ad5d49caa8de399273355eb661d37376760c3d6eeb4549d335ce163dc38d52589435f2e416f33cc952aecdc5ca8a58b75a317)))
(b 131
(b 158
(k 0x47c8435a426f222ef2a42b64b3cc343ca1aa8b14912049498e36a7e3e8aa272914a62e868b14a494c5d5279b0ccb0814a552c11024bd532a2aecdc77d9c619033f6cabe23c9124619a049babe9191b94b0cef9084a5033752d23139488fa1de52c38b84bd6311274ef30c813ce1ab7)
(k 0x38d870d404d91c4b94e4a12a4cf464b12228ba52222c318c61a3729909820f28f95e94c45b246bec42e6a1e4b72a24e9e6c33040f35158b1cb986abeef))
(b 117
(k 0x2dcc3a597a730f72dd1e3894e778c379942932064fd4540ca737529285de548b711e9fa469d4a4f329def0b)
(b 180
(k 0x71c343663e8b858adca736642fb2f40bd86add1ba5871c5c9d4a5355199e3184fd0da5a46bd4a61703053d2d7a49894d2c51cccc74ecb9a970b8ba3642c46d5225add3124e426285cd6eb116e24d0b5e9468bb8cf331e1af7)
(b 124
(k 0xb798986bd485013cc36602909e6ef121949b254a2a53894ac4a72dd7a8d9e6f7)
(b 112
k0
(b 194
(k 0x733be426cbdd0d314af0949b2f711f0d58b0c94a6aad9292754631a36809f6909be678949cc4de5288c84a5a6717435eeb70e345d294069643501498c69da36769f6bd)
(k 0x121435eeb13ec8129ca13cc85926718218e6c71e4a9589e6c322e948f2868aa0f30d37d6238c6914649bdd52b726631a168087bc2d293bdb21c67bc2d154a61abd0546522dde676b8e1a90842cb74cd863ca424c98e5ec3471365de6a85bca4bd31c97c344a5865bc8435666a595794c5dee9d))))))))
(b 181
(b 166
(b 179
(k 0x2f58e57e6cdd4dc1fe8b41885a0d7a6fa526396e6895e4b29e90aa69d98e6d9113fc97375374ed726307f8cf715c96e4e98e242c39487fa16835e95f5b)
(b 195
(k 0x54d65193bd454e4bd16354e2a3768a99ae66fa73174a41dabd2a68a509de28abd2be529bbac2c56e6193a578c36f98e233014a494b75455497321)
(b 171
(k 0xecceb92c4c72f42bcbdad9269b12d314af5494e2dea9515722db5740527157cda5f455ea0c55e8a86a52435291ad45ad8b9b1a5ca285e97257cd54115e5ed14d6145b195e8b96d360d157a8ab921a6ca5a50a5ebd41dcc5061a9aa2e28279a283155258d265228b354a57add)
(k 0x284c32e44dd164eade5e9b23fd1d4d461b6486af526a98ff314933bca132cc71736ca3a7f8b92a5277113730d271768ccc43622a9ab279a6a9793a2af73515378b888c35352f4126bd7594686aa729344b96e95f5b))))
(b 162
(b 131
(k 0x8bac48b4a44a4a15681e4fa91c350b4cd62678459074b1eca9ca4af48c6354b151b32c3bdb256a5250a2e51a362963dd343eca4a124552c304e562af3be467699ea6a2e8da5207d5090e488cc4a5527ba5adc45f22a981e6a254ac4c386831ada5b946ed29b4b2be36b9)
(k 0x2c58a5ea4c589865ec6c62ad691858906c52f4b71ec234ae5b8ca5c9b293a5c746342c14b8d94f0b24d7a7799a6398a129a5a84bd18c9b29685a36a95b852d0b29edea946ca5a367da3abd0838da46a5a16b931d9eeb0335896e419522bcbd252b720e16217294dc9b4cc2f61658aa526cb))
(k 0x296ef354c31960c79fac54532d352e5295fd1758cbd04499f452850d5b8155264d90631ca57a63972eb779526ca3b0b3b51b4549089da6ea9a3657a52d1354cf2a4bd05eca59e54a32eb8889ba46d12f5290935e996689c74b8bbec0a59fe52915b84a552b72bcb967a1a6f98e0d9489ded14e44993a9c9461534968ca4df618d9274a9554814e50d10d4ee22779234ecef1230b20c41d2cc794bad7b01)))
(b 165
(b 155
(k 0x23305105629de63972618c3414bd56ca95ccd55bc342f6e658b2ead8334fd5b2855516377ca56e8a97317)
(k 0x4375f334555365d3f18c9cb2eb5ac616eef3acff45e66a360c5b9728b8bd3fcb130ccf399821733331c82a228aa1abd11782a2ac1ace799ae4ea5ec141d6c2dd1e639fe8e9727598a28445d114751933f166baf4ad30c1d647c45175e9875b1ec222ff19a2e7b8bd286b6618f667adce6304d733c7f4cceb0d7608ae539e7733067b050a3286b8d827993a679d65cd6d074b))
(b 166
(b 179
(k 0x15b13347ace6892d41434ad94254a42c332ca71218ea1aa0a2260dfe3ed5b515632862e9dadc0c75f285fe16f41b06cf56d311a4a18b9b218341ab64b364eb97a1abd1ae3f94645d83359a29d8389fe6b2f47fdac1f4ae53a2cb72845de22d1258ff57cbd1f717ad8bd57d4134455549b7ab65b9a3174ecc6b9)
(k 0xd1484c758cbd54c2f5278ea1a94bc55b2f65155928c5658651541bdabe930ce66b98bad15114f567ad87798c93284d15a4c4d6c2f519359192f52658ab7451726396e68c867717))
(b 162
(k 0x3c9c667a532352c33e72066a338c830c3719966094e5c96e67a4e9691852e529314199b8ca33ac58e96cfadc5cf31b6196db5894e11d5ba85e62c4b760d4b2f49c860c968f5e902db719724c51d31c810819ca3a31adc8e860d1f552591a9caf40e69b18c5758eb625b0d9f1b)
(b 172
(k 0xc1719a293a5c5c4984eadcc7445176897a8ec8c5b97293986f33ac38d7a5496e475b6638a94a4bd4758a6a8c713a5eca53577972f1)
(k 0x75a4ca34ec619d690b451d23b1b1a28a851ac4ef2dc3e9825ea4ec60eb77d2d33346b31719e619629d97a152122c394a77218a81e5a28ea32a499e5e9d7118d9e20c388b4424d7a6aa43154642f696549226dca416e858e9824fcc1345266db8c146b1ad92638a96948e352c934ee3a129adaf5d6136b1204e34a519234a72e47168b3e2efb)))))))⟩,
⟨(b 172
(b 156
(b 94
(k 0x27c9509f3c91e728ce4893a0d6e7355163ba341469539a1e7091e4093abf0769b9c2519760ef2b4e5434dd27315ce24eaf1dd3d44cc5394fd9898cdf)
(b 118
(k 0x8f3c906608ea4692643ab4b12bca29ce208aa989829d2ac155f698ab2a68acc4ce74c53a2b4f295)
(b 106
(k 0x34c0b3759097e445313ed1ee5384e7354272e7536426a8d557a2284a5408e7d04973954693f51b908a1bf48f44d1b989134ace746ce1888479f6552fc49234df18daa8b)
(k 0x75b097e3498421ed545872709825f93a12a9d2bc8b348ea9127cb325646a62709665f93a4a898ab4d22566922c8d46cd51f4772fc2b4d26aa2295245ce7929a4a4e12ed4d908d25f87e925131a51b274bf98887d0d2f44d2b52d372fdaa81))))
(b 165
(b 97
(k 0x12b11373ccd434dd0909d618f24c9211a52f1dc4bcd284ccd4547852e62bd204899e5370c69935dd417ae7384ee2f58a90a132d12b4cd465e9569b9321a479264ad294c373d442cd3248a225b8d261834a04c33153a0863bb9c952dc3488e909326b5e84be22e70e184a423bd6c95c4d373ccfc5cd7a3ca4294a3a9b88eaf5291e6264e612d5)
(b 87
(k 0x6928cbf254d51e45841ad8a48903312483ad44811ad1323cfd3c8e7474e1235aaad137889be689028ea124ea943c9be8e93aa697a8893139c7944d8a0af11274df424e12acd2b10fd8493344457245ce4cdc25e9be14b8e95c3f2ace1424bb21dd299)
(k 0x29b215c56130d313544dc831dc9d5696639d3252b04ab18289848652914245da64c3099419e4b616f094d51d21cab089cc5614790e37e429d3497a15511424b31cebd30c8994a28dce599e4419465ea64ee95)))
(b 160
(k 0x15b5353124451e627ea3e9ca2695ae2a8a9a15ac3265314acab5e840a3e8397b211074aa56993f4c159ca4d51294c8b108d4ccc43927d4d1492bd2a4fb557aa8c74162812494a0929ca54bd2c481185862b71b4bc9cc4d1f2ad372c5aa4bc2933f21c95c19471b3f50f13f28cd59cc4d1f3c84fe3e89eb4fd56c4e4c25fa3b4b43c630618da3ee914b8fa36978f287a8d3309)
(b 148
k0
(b 161
(k 0x425d2a1a2c948f259a23551dc9f87794a36ada5e768c60ad61cd4b372a22287294451683d1c989564c9aac113a1c8b224946388c2b8ad25e8b18880929d45ac422d62bd53e6257cbd255aa12f84abe4ea2cbd305331d)
(k 0x39479254d31394ab0c9914344d4b4b5334a9164749f8f9821e49909951a7cc3306361828f9e49542cbd585132c40f3134fb0c11b30a2e3a9c8ee85982999fba5111099ca3a959214c53f4e830d2a9d2c53113f98c752b69c1cd5))))))
(b 167
(b 160
(b 116
(k 0xa52c8f29891d58a92525328b2cc31d2e489325990e5ba0430c9994a622663a9283cb0c998498e95)
(b 179
(k 0x167af95e709469b94747d3752a2c525c295a3a5ba6e9f23a848adca53d5a54d4c49a3c91d698475aa51a94b767a044babea5a4289a6e84835b855e3c96e167392bda695)
(k 0x8fc251945413e45264a51dce59f833e7eb3409fa2be9b8d73f2647d164fd4a857d3e891e69925c9111d2c9faa5079d6d1f3f54628e7e9cd4a5b9b681276a39c27ea268fa6e95a54c7290f3b1a7e254f3296525b9fa18f6f1acd33f4a52de3a8d35497a6e9893213f5b3e8b26299e25e959dd37474cf295316a8adc65134ae7e52dfb03)))
(k 0x22290ac4a552494a1272b0c252fd8ea7295a1f31046cc4c379a128ac7c9c852a64a18ea56878ef254642272998a1247c5fcc54d21d2b8ea4217e9d8ca04245159a966948f261a4a9087c93ac322503486121fa8d97f318e89bcace527d25077959f29530622d72b69ea2a95a928e9322368b8c84aa5e4a2841167118e3f099b8a5c740a584a0eb699cf52b4648a942988f68ccde06e1))
(b 147
(k 0x2db315252b2354543d1542447e1e6fa63133b52502fe73133f612d7055c263e4a45ea1294ce5212ad1f1298f97f1d89a56fb)
(b 117
(b 160
(k 0x13f18c254555b4d52249984a2b1b055c6e129582ae7f6d1664a95652d6e4287a6f03)
(b 151
(k 0xe74841a5ce4ca328a95626f15264ab90c0d2546cfd1214a9ae9ea4a3c84ab1c6d1547935d1d20525266928c94a166794f47507992912a52ac9ea651911b4a8ea55a9e1570b46e920958dc567a8cb0e7f09)
(k 0x11b22a709265098690a7a8c899cfd0f0a4c5519508c69eca545155cef90952ae7a48662858d695a322335b4dcab6b823d7a9f2944194a772644f62285a96385710e63a4cd1d42e568c852c8385cc5432648ab0c35a226f9aa85cf0337cfd)))
(k 0x1cee10e1a4a3292a6e2da952ad158fa3a79c252b44c94868a728eca62679a5e95955474f34acbd1438e9c2bbb066884ab84ab23eb7098dbed11034c653d4c4d714b9894a89c75d246cab4dc8d9565ea6f392969ba266ac742b71b2ba7f2b7d82f5f69eabe31d6cd742d33131a5a651912aab70c0ced))))),
(b 152
(b 148
(b 165
(k 0x16f691c4154778e92a3693aa105bc5d425193a48ce4bd146508adcad7a339f31112b4cd4b5193216f1713c8708a969dd420551ceb6a1514e1264a32742bf318da5685a669ba453f29)
(k 0x2452102238ab29084faf45ea447d55531071475465ea65432de5287bed393b4f509143cbd4ccd7949da93a4274c044a61e256bd43cbf4ec70a5615f492f6b69bc6df6091a3afc2635b5fa849927cb72f5ea05dad926a12446f35c632f4b92648d7cc442928350a368897e8093b525014ac994b51117a9f2de530b))
(b 160
(k 0x59c5c4ca450115b26606bd524172b33891a4c98e11fbcafd1b53537525222cd7b110b98b95e4c93e23a9940a064680ab955fa9a80c450301d547655fa5a63a9b1748cc44b4aa5f9325d98e056e2e814fa1c40d8e3a8ca4fa6493598164baa6a02890289c4d7ad8b292a6ea491215b74c5d0746d4940acc07b6946cea91234474c64b4e28183bc5d7e46a654729)
(b 136
(k 0x83c751742c16f5974881a1d429c97aa4c842929bc6d2a4391a5d96a5ea0692c444960607592a0643a6e9d5d896cdd0147c1d63e31a7a969259bc1d115190f04966e911d5465994246c1c9e820f81bea0491928e288a5b034aca40e3294e92a5c8256370709592c0c7121494c050f488713cd01117438da4a93b0343d4331)
(b 151
(k 0x9f81a84a32ed1f084a553e14921d02b327c9108123a8cbb90ae44085ba5606809463f50194a9325051a064a4ca0209f46a8529206061063aa861331)
(k 0x4c53abb28c8d94638ae5011761115fa3a8d7ea3687837a3413a6b46cc60e80c942650394a229e8a4c1d09485722231b27a1029babe4cca503444bf92c1d0f5198e255170a15fc75370bf4c8954751a9eca48fa53093cc51933236a590227c674c9acd150c0e62e1125838bf58525526226391107541d325c96ebf18c8e82457f4b88abe92a6e8ba1e8d98a42f5)))))
(b 160
(b 112
(k 0x499c4991a2236e7709f28fa4473af44fe6e5da36b1294525c252a3a23aa34089958847503598197a27ea39f281344a53849f74c8445ed2359128d90608d70a257a5889906b4f9264c946e111d46932d12c4e21470346c892fd0331089879026891d4ad3f8188f902bb1ac838d80b2819fc74a525af9484d127dd2444a5194752351d0ca990a588a24852057f19)
(b 147
(k 0x16288a3d1d12b8ca3a11935a3e2e83a3e7ea352114a5191a398a52363a3b8e24f80e2dba4a42b1244899fa46a94994782b66351916499225ec5d1341d012649f1462c8faa540ca42048f94a2223b1744d1f51966bf)
(b 157
(k 0x13f114748b858a2c6d4de2228aa52c6328d4842c62e11eb329440a7eb18c8478dab32649f294e71de42e908cc45ce989028e8f25b89fc653157966bf)
(b 167
(k 0x94c7519524bd3841154198cbf94a32a51298ca3a8da42b10991c6529591b0a292a923897a4cca51970a6e9f23611d35a8ca53f6625881766351a631b2c4fd9097e0fd418f2a52dc9f1acb12ec57eb6708fa7e8d60c75f4dc99a3852d9d472dd1f8ea8e5281)
(k 0x292891f51907d316521d9d211b4b35a361672941b84292892647d94846d24594893138b442cc71244b20b328ca491a48da0e246b9c794fce91068702daa9ad7a8f1d22b6a340431cb2478d73f94837a3c7720e62811124c90a08ecfcfa449c2618b34c9465208f5298d034888daccc72be8ea2692c0c994088f46c0f2e94ad1e70a3b3f4557b21)))))
(b 148
(b 157
(k 0x4c427d123b9069f9431909fc75064ba964ea269cba47140430e2e79a4a89a628585796e6d4d4631648b09185916a525c992e49d8cafc5b87cce433a1e47a353f9b848cd48d2e5594c49526425e925c92a0eeb923d351646548a940c4d143c91a4a6a4588a2c8927c852a450f4aa857f11)
(k 0x14948a428da5a26e8b244bf46e228e8d7809d227343475314b415c6b4890e4196f111394ea564751156c48a6eadca4adc651e17398ccd4b70a7e07173cc49a6a90a160a58bb46028e9d2768445c2bd28cb14650f2460614b1720c22e898c9e6aca7ea0a9229642913b42c5163b90e4991a41c45f2b9))
(b 156
(k 0x26307262bf4848d822e431b13f032fd7261a92e1464255164f8bb254af27d722572181a92509ca4ad11525394651ad714626e81475135242d602849f21228122d62b930e42e902c51f494f4b98887eac4a14de624463210958a632144d012723590e80c65d20eec32e495204a126457895b0d1934515474e1509725acc57ef5)
(k 0x1c52a4f89ca3a5092ae92322c6a6ce5312f4b12ed5b2d5d27ec5c28e368ca7224d3928dd24fae4106a5284a327e3638a6e0e1adca4a14844fd031944e0707849cad7072a328f85941c9f9598c4e94638a04a14844fe4a8c9195cc0d13081929725dba5af01)))))⟩⟩,
⟨⟨(b 124
(b 158
(b 102
(k 0x17b154146091f291828912930acc8abb41928753ab44569a9488ad3529b488f3064ec30ee6489194e2e90a7e6084de2eb3d2d3f47adc48c53bda528a87294d6243923484c15250d4fe9613791b050b4a44563285b94d6cd)
(k 0x4a4e5056a5d23358ba3e8f24a9f6c91234e95a43986b7224cd29cc10a7918875b8b2569126c932b32fc3584abec7d1ad215799a869864e9172756e9b9da0958bbed4ebd0b74de2e31a7e4584b98d1722cdf2cc79649da668439ac7d23c3595e1e66b3c8c24e91ecd4ccad7284a5daa725db2b1))
(b 166
(k 0xbf2243c9726ca849d26406b9ba8582bd2dcb30df2dce276942474f93652b4bced0e3358a9293ecbd164ed1378baddcea93240aa388f2b986a526f90d45d2b374ed5486b43ca73b5b2b1)
(k 0x10e895497efb404115b0aa4af29d454dcb37dc84ed4c412958af5f619b29305e6809ce6f880c8552c33645b9b68091d4641e55e589661628f3f5526eca5f64a47137de6c90b99b9e65e89513a50b06526496617a872cc3e8e2b1254155f68f982254775b9da790e26092ac3868b3304af2c5b2ef)))
(b 136
(b 102
(k 0x12b5e95ef92049d344c122261a62ac97ea499e8cc042fe3a44966889f24fcb329a58a6e959471147856e226b4a582fb1829b9468c9ce948bf235851ec6b304a353ccd4561a7d86f4dd3128cfb8b851b0c8f3347cc542f5da889c62cb9e57052224e96259a0a948ae5fa1e7c9a22fc61a3cb12cc9d3e4d18b848a9c4896e7d9dc710b68f0233cb344e8aa7d966889f2a0a5248d0d4fcf9489ad82f7)
(k 0x17ac107ca0b194ad723bd827d9cb374842f4c6132ef6094267963291f6618c12e46d2549fa568b92a7eac53588a6212afb718c182afc23d6e629f65985257e9126521334952dc9d30d82f70b97c8e6479a2444a72cc9528caf274ed2b4cd2ddee166fb3dcb771a0a12a68a56a32b4af2c5860fb60c84959829c8ee47a3a2a8e246c445cc157b0d))
(b 118
(b 160
(k 0xf28ba8c13d6208133b147386af4850635796e3691a7b922c9065959025e81c62284a7ea3235a2b925627f113dd2907788afda26695ee50d18896ec104796d0f578e6609a2d9117206569f86f7ca1e4acf9304a6a2eb39fabb99e829ce9fa3e22a9)
(b 166
(k 0x9bb45453890284ae4389e684992588f34ec34bd3dd2937c869be9a9ce88858b7ce74662e08198b7d1503897d7e5089e3b91e43a6ee795aa4738e2689123e94217a776a8a94653d35b045494a07776a74790cc8d5ba321ab7343c8f5785f2bc9744562d9)
(k 0xe34a61a950a95f8a16c9028697b012c45c9114ad2954894aa5828bbe487894c3db2689f22dd82f704eade1a7b9ca6c884992b728ca52bc653967221ae5366565c89d28d37235293dcd9689291293c92aa53ccbd1ad82ef)))
(b 148
(b 112
(k 0x27ad5344a922286a3290ac29b9a2f9404f31172a6029ba16409e687a3a7691129d214fdf2cf10d79bbc9a88c96517285524ac9c858e2ca195c44f30a1b0cd57e908bdd7d2116f173e4d12f5110b18890277912389426297a21c9766cae6e13988ac4ef4b4d5204b73341c562bd868b72bd35475b305)
(k 0x94adc9501c4b72c9c7055f9da7c92943406f7cc6622475c72b4fd8aa93bc1118c964994a5371e4713be0a48b0411eb77b9f216ef73e52b45cbf3b43984ec1439bccdf62a2ccd8681be22f92dd0518a7c97e76822cb2c52de0b0d0f75f9f67cc5c2b9c653871b15117d91e489db2b548df3ec4463a82a1e0f2ed47912b7345b2b1))
(b 112
(b 154
(k 0x20acf4441bcfb6891a4ad152c517828cb37035b05223296211f58c242465558c452f4d4993cda26a83b56296c2415563114d4b34560b0d109214c12bda24b9025ba2e76a661ab0945e0ad9)
(k 0xfd4655268af4b31e45fa427c8d9485a287b3c4fd514f63a7cab6799fa48d3f52d51122588f2bf13fa594ed90a33e97e4899e5ea7f376898311095cf5da91a726090d84857b65690c33d304fd4363a47d2b3e4c188b542a511a2854ac4cf2057e29cc945d21454c19b89eb3d09445b305))
(k 0x469ee90a7e95a544266e8293ab0888bec957b966c90b39ca561a2633dd7a1ac8f335ca4acbd45a0a0cb113cc319e6792dc38e129d2cd930d1055ba22959a2d9)))))),
(b 166
(b 83
(k 0x10d78bcc7942c8e946789933b3bd1557cd50d5aca3a8c946649de3c943170ef45942ada2b092867a8f23455f18396abe8b93a1250e16117591d5550b3dc50d459435f30e3657d0d39cd14762eff1171d6b69da4e7fa3a39d1d78a02508aa92d414ed593ecc38d847545aab9e16bd)
(b 93
(k 0x77a247b1acb32a4551e41871b4750944a263c4ee859133598c5a8d6a3142788ee276f142cd693)
(b 193
(k 0x1c47f2348729c65284a92f4852dc670f2508ce32a2e5ea4c2f51a3e9463f845d267d3c9de6b0f1424a728cf68d8ae0e2f310c653bca32951623671079799fe8e97a892be84a3a7d45cc633868c5cf340cff2f45251d4eeaa2247d61c6cd61f06b2ea563dab60c37fc6cb13bcbd1acc619ee76888ebccbd3fc7fc24ef788ff354b12d42cc85295923c96aef30d4647)
(k 0xbd789ff274cd134bd171133ca123465e7f9631ae2ea30fa45a561fe7922d3b08b67a128e8ce2497a42c6cc63f8f63cca1a2e95a4eff2cc85454b5294ef688208e2852d48b1ac476aa7791746d277f9f5475f0ffaf88645c22ebe35986ff47636b990d4b57339e16438b1a9c6b3fd263fd1d17b2f4cd034d41ae5eb9c25e25b))))
(b 162
(b 131
(k 0xf31f19d5f23621aa98f9deafa2c45a6612d61a871749ca49121c8ba1e48528d8635c6d333bebe472be14336c64a1434791f64e849531554b50c85424a59e63e7d90d3ed2547d4923a26abf3307986a3a4299f438ba0c42a362aa3267a3a50d151e50147519afa1a10a3cd25250f31f01ff0fa99f927434361225ac35551958525095b6c7cacaeb0d15186d0e2f23)
(b 110
(k 0x12b0478da56a5a3e8b45d2342c7725c0f24725d0bb1a46ad88b4dd090f32345de2494f34351d5241d6be8e91d238d98c2368b0f2c1a36528aa7f23a8c2a83cc34a533e7e449427991f434a33c492a3286a931b4595522ccf11577a1a793aa0283)
(b 117
(k 0x16d9fb0d0b244b72247b4ac8b044a2cc32d886c8d0b2251b2a51735bc446d865e8ea488e208ef146c6b4498c2d83c82c2329ca92264685a2e93)
(b 152
(k 0xf25b87c1ae32a4a868f99e5b0a9358f24496e458891ad5f48c9512e36431491ac76b195f45cbd6a6562ca9515f3ed24fb2ee4bc7ca58d98c46c6b25477678ea48952a302bd2e3eaba8699a4e95a6e8b8524f26b2a4cf45e469308b6a89fc6d0945ca4a2d9e2ab4d22d525081c99e3481c42a2ca14057a2ca4b45d253ed233bd0352d0947ca18eb0b404f283)
(k 0x54cfcc3214d52244945c750a323915668fa6a92679404b6af4239128aaae8fa2c12b21224835e8fa38a9680820f168b2f51748d520d6a352c8304b28ebeb5c6d9e1066922435abe8d97a91a868baa446d165ea468aa3e95a2ed5329431d)))))
(b 154
(b 168
(k 0x13f4994a892845514344942f122e106cf21c7928e3e86a3223e9ba9279292a2b3d7191bac11d35af92a789069984709f91e8a869ae4aa92794563e31aa8cfceb43489525710a2d0d139f9d65461a5c6927991b4419e832e9164050d789e619ea49f47f20c755189bc55392268a8fe20cd18f8a51d64b3f3ac3fc348a8ea86d24f2b5)
(k 0x29b2b2f4f1075b3df60eb5ea2522528fb01276609e295a1b172d45ea6a18e565199e9c96b030d6106bd2542469a86c8d19758795ac2c2433789a3260a2a8583cc350142c42cfe66c556af3))
(b 178
(k 0xbd86c74c1112eb244b3344b50f18e96aa69223390a6498659c04cf0893ad7a6781ad46cf3acbd8ba062f4d550d0d294f12c63afb035b0586459324894258848bc4a3206519628b5a9d6f30d1325e64c94205d75a257a518a3679622c4a33c4cf0f1319a24192e47d46f33ad6b09)
(k 0xf3051c7e0281a2e23a7184bacb52c4e70835ea1a7885ea2aacaa2248e2a09631d33df67a96ad530c24683434955e96a489ce17b0b3051d4acc3344a12d4c980a2e22ecf0c149a36a5a56bd2c4106935ec75f610175a44c326ec925c83284b17984aac33f434d7194b14e4fb4045130ca13241e4f364b461321)))))⟩,
⟨(b 114
(b 166
(k 0xdaa11c4872341fd723691675a528924c5c85cc7c4b14c811cc63448fe28aa912ca749bec2850a1a51324d528d9fee314e3f8e244a1a319165791e7f926409d41147f215b249a1a4089323c8515c651fd527f8378fe31a24935cb0c11fb78c64708d1210e43478e2398661123f90c7318cb14d83f90d1b26d4e9f)
(b 162
(k 0x4a42529f4497286c2ca5a52268d208e8fa25728591e0b28b2a48f244409164995246e3e896dac429d423f8c6499521226928531214cca8a94ac21c92689161448fe3496249aa5b6e3)
(k 0x4a4c338c1596dc55455054b45d2944dc6a92e51b11f30d270d3ac49850a4d822ca268d84491d722aae308f2ca4c7f35d53111318691253aa68c824622c127cc30932caa481949b30113ea8b06ada5211e69284b90b254a260c6892457275b5e2216411239195b650aa4a713f59db698a7a45aaa89c4423d3e22c990caa96dc35c7030a9888acaa62a9e94e9498246d1324cdb719d6fb)))
(b 118
(b 162
(k 0x1a2a93cc11ea98b8627ca96949be2aa4c890f38da3e859527ca0a2a4892c5058b855244a91847b1fe52a1079db63685962040a6c89a6ac2f32aa0a10a8fc6d057c88fa85813cd013ec9323649d16532120a449e68692685a06b907d3d8be3291e508d23687b4490a498c23a972af)
(b 186
(k 0x5092289a1e86a226f87d274811fca182a06d913a06f219fc61509220a66f498aec113a81a42799f6224715782a9fc9150a7c68a4213e7d23cd740487579023f8627193a0e2954145949a0624d011f47f0fb0540d42a9)
(k 0x14d036abd628dc4443616152932e48928623011ae71c0c0535cb5cb1889c663849ac48a8fe07d57a6cfb44d63112268ab8d52f90256b2698681a53a2a92321285034c5116095e5cbcc58912428df508fe3888526ce31c40fe9d218e6a124d822b22acbd171268bc45411398b94281a6a9d6c889284855c8e33e447a4cb9154b12740e27d23d62af4840be9d9aa222aa855305)))
(b 112
(b 162
(k 0x1362253a0a8b2240c24b458aa489fc932a215a49516429393e3887127ca1124cd8287f04898c718da0a8b45caf4480c6fb8fc6c348fa48c349388ac48f9224fa16689424988fa2caf27c432049342d12a9)
(k 0x26679a2caf42ca945c4591a388c6378fe81952f9036c6ca91f48d5f5538fbec2731f1c6360fb448fa6d156222c99a0989e71b88a2d42428a1444712c4588b1464a5205123eab2fb071379429f54c141131f5890a8294ed5))
(b 117
(k 0x94bcc930ad445e685a1a7db54a91524e9261fc37a4c37b352d0fe9f50c14d70b38dea97ca528684cc0ca92750a0f952a82908d2912149d4144893a1364714cfa40aa5b61b4a5274a949849be41bc937caa416d36378e63fca5533cc218fea5ace4f8de53c0d42e3)
(b 124
k0
(b 120
(k 0x10d909526908893e47c34a92049b588c2758a90f6538fe9f4b4612c49d3354305082952db27d6211147d163d872b14a46113e1224fc6c7f45902949523d872d1082a3f1b40d1694a9d42ff20a5092145c40db60fe691752141542a290a8b4a5fe23b0542d4d43cfb44485a06889f71314d8ea4292a221260adb0398ea6a96a4a9086f5860a88a8552e3)
(k 0x10ed957879abc9545c449d36c8113a759224596257b544ce064aa2e42b8c11f45a532103191c898fabd625290aff1b6889fe948ff1fd290af1be2240ac4577d9aa48485c44894882225b7cc849d4a51742c45e0a7cc4c45a0a23a9d4a5118188f10c7f7cb6dc6a9))))))),
⟨(b 110
(b 99
(b 166
(k 0x852643f93288a527520ced129809664ed174acea8da7c2b2c73a9666f8aaa4a6a8f9da2dcc714999a5e74aae2373d0acf71c47f15676753b6120aab747c1556e8f8e2b34f44ec3e3c9662aa02753b65281)
(k 0x35d3eb733c8106bade1a67a52f7040ade528ea222528118dfa4c82156e811b49d27c2528148d6e9e9c286831d9c9f8f9d6127bc648b8246638fca53580a923a49d869ee9d831bf6221373a53ead94f2301feb27518e46b7444404a24c89da7d3356c793aa1a5295672c7e12ef))
(b 113
(k 0x30932829d491234e508399e7594a2286a020eb29464853bd561de850c27b9de429d5114c98ca50a726cef849227b846677097491f679ae1df074251d2ad19434b32941d4fe999484dced1f4ad072ce0a81)
(b 120
(k 0x4a48684fced0d74a2283820e127ba2e752cc852449d4048f25d9e7e8919069da7d2b53bbc3983fa051f1bd113b4831ed364e91e4b88ba0d56253011cc4a602869032b4ec9ec6d3f05)
(k 0x20ecb233093a4854750d37cfd2fc202634f95ecf22e90a461d523204f79494a8690d2944893ed788818ceacf2dc94a4b013d42532347e76adc24f73f5214351177a0a1370913a5b883ca5114053672a34a129c4456ea504eddeb78484dbbc85679be8112980a2282a1286a7e6279))))
(b 126
(b 113
(k 0x77a7505254495294c60e8284c49531c1dde88883a75227da34b3109518468fea345a0e489ca11f3aa0e959f628a3b295243960e82a1288bbcc636a6441517318e64a9de59829c5ce54ac3ee36732648353880a0a831fca71ac8b12d2b394732444d89ea0a98ca5094051d318e7074e891bbd173dcfd43c1663e8b96f0509b2cc998b8c62aa0287bed4681)
(b 111
(k 0x468ee9b21ca720a415011ac874da3a8491a8108ba1d46123749dd26051c5e52fb41502b313e49849c5d1b3d50f73946262e71298b8e94a6623ea370547502a10732360e878f640926205ce438ea8484a64a8fa630709d9d68a93a2e43c24f53ddde95)
(k 0x1464093f29081519430506b1d4fb1c511518949dc9f47d36ef1f6063989f630a3491031a34e2234888da80b9d222ca4ca12555e4088dc1439e2210134b9d2242a4c7b091989f672a0a8d2545092a9912b43dce8288bc8d1d7da054ebf)))
(b 154
(b 111
(k 0x3a4a09369ac5d454144f92a318fe2631f48dd309234f744441d4a2b69540455a953a2b68124ca5599cf290e94162e254b3949534a622a112186901434f74d62e838a5a7c91a4f0d56ca09f69892a73a4286c5d3b0e631ae2296831ce63073de52049c8c9f94a962291)
(k 0x29d0d444222f743522fd04cbee2e80ba4286570504dc5dd262a3e8393e4a93251a2282884a0ae963accaf080a131f0638fc1d0548d2b3953a5984a5f7171d2969070952ce5415114ac252834ea564dc1d3212941d02a722c890a38bba445dd286bf4f744522bb))
(k 0xaaa740ad24693b4a5ce2371113f293a48598adcac93a127111cc8598a36bf32c4c9024f8f3445291748155b1c4a62e5593e84a32889465798a4248ca5245d1941cec4a62efb0fb94c45761d30d4a4e71fa869e6bb24cd73149d046c5dfa879ae73adcaf08124d0d5b8445ce43a4d1b579321f673a04872350d44445d0e9353afd22f7)))),
(b 166
(b 177
(k 0x33cc537ac4b52e4831ee5c9926196a55cc47ba8674af699b0eb1956af99e8dc54dd06b6e96255942444b156569474854e4a15c9bee7226a1b3659aa651ac69996a3dd4318ce94bd6f4cd060e641ba53344ca31aca918ebe067349f4812349929c8b20cc92a4b509eb7cce5491637a8556c7)
(k 0x86952c72c51518e8aab72737421a97dc4af99a1294875aa4df9dc7c54e3a9497247428557294d53b5452d37642848a9ca53347c9692f2f3761b132125a80aaa0a85d6ab050ca52f425565ac84cf6395e2c46f3751d5c888a52a0a5ec74ecdd2bd931b))
(b 168
(b 118
(k 0x216269aa72e946c50dd294a5a979421f6b3aad7747c974ed2f48e3721042aac9b97bd52702ad0aa6ada96ba455295c688a629c9ae8c9367a840a6a857ba0317)
(k 0x8fd84f2a0ba51b4a53146511484b331424a89a3ee977a369095e62a5259b3cf53dd0d32c1ef4b869f6908f75252127eada968d9d30d6399618b134351f4ec9b7a90d33d72b121a5250d7b94294a324d50d07989a760793fae6473f284dd49ddeb5))
(b 164
(k 0xc7a5c5cef2e446972b532cb311374a2254a522a539465298bb0c88a2623edf4a66293a2e24b1749d2b47d133bd8ec9)
(b 160
(k 0x4440aa55cfd218897261c6ccf4ed1516261972236b918e948f25cc849fa362aeaf94a423f9de9ea3ec94ae2227a5cc44c7314e33be1b233d404763ac58a55972599961c685244b94a5860f748abcb115e49acc8d47462b1d923a52d4ecf71ee59a52830c72c5d28a91a4565651d7d1b11a2c4b37ba92498e34b15e7497234a9218d4928e36599362c4b37bc8d9f17)
(b 158
(b 175
(b 177
(k 0xceab33c524e794a3298a1b870e7b28faad902948afac4d60a992d96977518a8e90d639026798659997510c6af95ea59465982c51e67558e73f)
(k 0x4ed1d0475dd674798aab95e6596a1624a93aab4ed5f0eeb532caf9fc84b313f5258f0d24298a826f95614b65d4cab949ea097589ad4d2aeae4747d23d513cebe0af35a5cab5ce5e55c35d448f4a53d4850d9182c4b5b98c69191c7724caf0869569aab08e3c8a93cd5f11db2c8d5e489866b1ce7ec9))
(k 0x11d1864f4ef649525a96615297b14b331c9d0bfa75933f86c8d4b50ce916d31d498696a659664299e61a2b1b04cabe1a92a621630d495316296a679966198e73a2b17))
(k 0x3795289a76e75141e5de38c2555e27ea5c4d1b3c9662b58ec9204226c788ad5e654c352345517))))))⟩⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker3 : ((((ClosedState 279 (0x2020008300000000000000000000000000000000, 0x40000000000000000000000000000000c20c2000480480000000000000000000000000) ∧
ClosedState 279 (0x22008300000000000000000000000000000000, 0x40000000000000000000000000000000400c2000290002000000000000000000000000)) ∧
(ClosedState 279 (0x420008300000080000000000000000000000000, 0x40000000000000000000000800000020c20c2000080000000000000000000000000000) ∧
ClosedState 279 (0x2020008300400000000000000000000000000000, 0x40000000000000000000000000000000c20c2000080480000000000000000000000000))) ∧
((ClosedState 279 (0x20008300000080000000000000000000000000, 0x40000000000000000000000000000024d20d2010080000000000000000000000000000) ∧
ClosedState 279 (0x4002000a300000000000000000000000000000000, 0x40000000000000000000000808080000400c0000080000000000000000000000000000)) ∧
(ClosedState 279 (0x80004002000a300000000000000000000000000000000, 0x40000000000000000000000800000000400c0000080000000000000000000000000000) ∧
ClosedState 279 (0x400020008300080000000000000000000000000000, 0x40000000000000000000000000000404400c4000000400000000000000000000000000)))) ∧
(((ClosedState 279 (0x8000004002000a300000000000000000000000000000000, 0x40000000000000000000000000000000400c0000080000000000000000000000000000) ∧
ClosedState 279 (0x20008300000000000000000000000000000000, 0x40000000000000000000000000800020c20c2000080082082000000000000000000000)) ∧
(ClosedState 279 (0x20008310000080000000000000000000000000, 0x40000000000000000000000000000024d20d2000080000000000000000000000000000) ∧
ClosedState 279 (0x20018300000080000000000000000000000000, 0x40000000000000000000000000000024d20c2000080000000000000000000000000000))) ∧
((ClosedState 279 (0x10000420008300080000000000000000000000000000, 0x40000000000000000000000000000400400e0000000000000000000000000000000000) ∧
ClosedState 279 (0x40002000c300080000000000000000000000000000, 0x40000000000000000000000000000404400c0000000400000000000000000000000000)) ∧
(ClosedState 279 (0xa0008300000400000000000000000000000000, 0x40000000000000000000000000000000420c2000490082000000000000000000000000) ∧
(ClosedState 279 (0x420028300080000000000000000000000000000, 0x40000000000000000000000000000400400c0000000000000000000000000000000000) ∧
ClosedState 279 (0x2020008300000400080000000000000000000000, 0x40000000000000000000000000000000c20c2000080080000000000000000000000000)))))) :=
⟨⟨⟨⟨(b 112
(b 91
(b 102
(b 162
(b 97
(k 0x25b554752b091a6f2b42d9a1060a6a994a110b3790635832b34831ad5f48e2a8bb0499abed1)
(k 0x1032319b34ad17e3051d4153712340a2a82a16a5c648aabe829159ba5aa2a972b66974913ec830d65b9224392e3b8be408ae3052b0b6218f29b9165766a244ad9a7c91d3ec1bd4b95b34b73289597acd60c44d1083989223d96e6688d2b44151d99a46cd43c913e6c20eebf45c4322ccd4151d2f6320f2298be3ba16cd3e4813450547e560459957e60c5445d7f054fdf6c5))
(k 0x35d1536d0b0e775a2b193443290287898c050b4e5d6689f2cf0e785a1a22ac13e5f6d50578e9ce39cd51c4ca9c942489ae6881cf1d16af4bf294a124465345d660c441f67135a565e83ece3592f5118aa322f5192850b445e305))
(b 137
(k 0x88942ef204911e64392a78a6282b24992228c93e779422b90259b5410f8cbed05578ae778358f2f368888ce4ef244b775902cf)
(b 116
(k 0x98a9e929e505465823d91a44902ff3ac3c85a52b541e4b77f823673110fb2891d3ed117f9d665579a240b3c99)
(b 172
(k 0x57304990f33c8fec9235051112b9665791a0f2eb20c594153e3e932bd0e27f99a1f57a409827d966d5)
(b 193
(k 0x1112b4653442453e689f4233240aebd164c94f9328314c23b0527cf33fd8220a68a2ac188902a10a18291212d82a84572658a7581f51550b04cd2b47b15cb7889f644457062af62a79b052b1de1e491156228cb446516b7f9aa95916339a235a7678c153e7122217a67c44ff3ccd119e3c97b054f96e12d7f86d88922c1345428d)
(k 0x44bfcad2bd1d0ff57a0a759de3c92e48b3c0f2c94f93223b09195053450f679fc81))))))
(b 97
(b 131
(k 0x45539444798f254a22a11449146473a620e73ae6f11405220d71139e7284a0a39c6b2a632cf1113c9b23fa3a8081e6233f4dd19799e282b2482a16868a59b2714ed45434456c66ca1641a767f88abe09f92e3e88a1b370a5c7cf299b6433e6e859fe12ef03ca0ee69588cd2d1d4ad530de98c5c35c7d1a07f45cac3920d0b45c1f44722c6ba6a2f1f548790798fad52d45c5ce9a8baa61aff)
(b 83
(k 0xeb3bcff04b428f2469b23fca12f5520afdadfe26f6b84aa73341c88cec425ff0b3fc1430542649fe8e89dbbe0a7591511f12cfe795abcc222a9ac888c34c14748ac157a5083c60b09444bd1554577b5c2f4e591a1622ed50ed3b42e0a9f88f9fc56e2277a4a90a3a82a2f3742c47cf285a0aa1b64a9758a9354790ef2e9aa174f3475fe7f4056acf)
(k 0x56de6d9011ad48e509fcd70ff3fa3e469426b9e68b17a8ea6254982889ae2a5114bcd94250d15b4ce129dcde0af10fe33c7991cd5458b61fecb3595262b94067053583bd9e489ac225fea935c3be228ca42989fe829325496a7fa293f1dcc50fa628eeb9adccd091779fe82932549ae1a19e2336ce73cc6b415b30b)))
(b 111
(b 83
(k 0xbd75a34b32b4712944fdfe4099e7590182a2221aff68aa467922528fe3897a468eb415394051146490a22bd10d4462e3c90252bfd5257284365925299e9b92a468d72050b3fd527b)
(k 0x14a21eff42d529195a34452a1ed915350a350d259dc3fd0b56887ab5a2298792b4ff14d0b2f442d829da6e43d376897aa1259fc39d5250a0a8796f294a105b57aa4953661611d40a9423a8167aa4c943c3fa85e221e671fca533d5f235372cc4ed9ea9689ec294bd8e9de8282062eff26f051dd11548a54dc4351f7fa0ac3a6ea9425a287))
(b 105
(b 83
(k 0xc91d43fd05a9847dfe77994b567a1a79a3447c964450b47505679f279996d935c7583899461105a1a246b3788fa0a653acd73d996a9)
(k 0x335e2469bc4b43417d522992272afc5f86f4647167932869e2829fe112f124487549ca649de6b0ea10529aa6cf3bce53351a6b822632fb35cb53fd52047e225367cac6b0cf8f9230b6c8958e2cf414b51440caa5679531903cad6229ca3291216178ce3a9221ca5352c914763e66bfd7e7b))
(b 93
(k 0xbf0244fe5342d6a4a9ec5b3c41855250922779ac10b25952ff5f91a649dec50ea06986a329bad4fe448f6225521f90e6ca0ccf)
(k 0x1228d1ec57434ef264a50033a3a3e5795bfd7e418d67e895954831eda2a9088bbcd75082f5a2ad869e6448415a2a1224994687f9e4995fa1c02ba957f2b7f9de5ea969d9326a92a56852bbcbd3fda208d5e9a25a912799aead1bc8297a7fa1641420b5b9b9fa7f42cd125a84b31ec35d7a408817f8d73da321fe35a24de6aaa506c1))))))
(b 124
(b 162
(b 111
(k 0x4cc919520b53be2b234e45d48537152a7ccd3f1ceb68327c5cd09999fa8bb450f1374f94a48952578af3bc818b8f64361e464db2a4af2fc13eb577a1254c5646f107eaa4af23efe4d857ad487aa49b1bf212e80cdb65a9de57dcc4561b234f8e70b)
(k 0x11f1d43f5523a9e6c134412b4f9a30521d0b3f542548ea57af4419e69b9b27b89b14b9ba568590b2128357e0a9f1cc6323cfd3f850c7d491d4632b4476be2bf1947d15475b254a2e0f349869ee9f3f5a230ad42854a4b85a8f27b97ae5048aa4de3aa853624699922f1147a1a6687b942a48648cad0b05d5496aada9611a5922c4b72c7d5ebf))
(b 154
(b 111
(k 0x8bd7c282f7266afc35090ce2ef11367bb0e73a2b0b4ec86a0e8fa760874da1b5b8b878c34e745616830892551522ef12961283cdc424c67ba2680875a6d6b434a515cb30cc7b05586a428ca2e8a84daf4a52ce02224b53de135b41901454f71378a91e99a5aa2c24244bda8c35e226ab5505211665e9364692aa4bde1723)
(k 0x84a241ef0b3cd3aaf26c8592345421668cfd0d3acf22ca0a8a9429f23ccd2be1213715234d94dd0d79ad42bdee4b90e6c92266875435053ccd94f847e12d7106789ca4fc550d4150b4dacc41868c252342d054d8fe23f09274d93dd0d41427ab544c2d3ebd))
(b 158
(b 114
(k 0x6357a16bf4149d09fcf49d475195561689a1a82a7cfd34442c9d258344f1b9a1c9527e1a09d41a1c4f2549f3c502b7)
(k 0xfb40a4630a3ab3035abd3e07309689f63f9fa3aa0a254ad20cf137c852bc8d0961e26b23491a1e1a1ac7720d029d5bb24bf22448525848859ae7925caf2fd1d3f6466f83f4e26fd262a0e54faccaf00f34991a1b3f4f9325695e5f9930978ad40fd5698c7b1bd825a97e57891b04af6688996b0b4143bb5cc92bd3e2b30b3c443c748ba9a90b5c21e2e7892142cfd44e4642cf18ea056ea9))
(b 166
(k 0x4253e5792e7146436d59a49a297a32a908eacd35564bf2bdae286cd41d1f6fa844de3a26c9f474636ba1abd1416b8579aea9294992d4b31525793ea14644f9f6bd8e817b0f6ba6cd92fd0d32612f1)
(k 0x2170d0955b912df404fb3441ad0d2dd3725e7ef31154f87dadc405156ba7c6f548fb084cfe6e839153eec2d72750b4d89f6c884a9a8eb5d153445ba761abd39c1be9d57810e896fa74ad23478aa56e26d1527cf12640db91a0cf15b93e7e9a28709f4496eb0b9d7a212b736c8fa1a6dc550121a85bc56b19)))))
(b 136
(b 114
(b 97
(k 0x98c05050739691f1121282aa695a7e75891ced5312691aa72b396229b42c23b058a9e2a5a5a6d9ce72a5e83a1614b41a4c772bd2f39622a91393bd218491e789d68b95b3c52b829ce4b54d4c51d48ceb0c649cfc26c9395a76488e6e788cdc205415357191a7215b91a16eb4c53923e2278a3a4560b0d)
(b 85
(k 0x931c4a12fc8d0834155221a8318d1e1d8ca1117591f534351a7cabc4151a5693a2397e242833c4d154adc848b740507276fb3ae421e31d4be0a2475b4bd07396229b)
(b 91
(k 0x48d050e7879067da4761123909cf0d3c45fa6e868af2cc9b8895a2cca9414bf3c5f61531148c24731889f70d11d6c2fce723e22829232b46f4d88f1be6f2f10d2ccbf88a444461e95a464550516173a46959f71154852d5e30647114c4a12dd7e1d696c8c30647112b61a222c111582a2291a569b2b66e4f)
(k 0x57c34a90eb919ce37a6c0c723a999e7da3a86a7216ef12a49b20e0a10662ab439d233198a39d06a591eaf276859ca37a6e228d))))
(b 154
(k 0x85a6442dd68b9e682a3448cfe8493a9a9ce46b04a110e4f92312349923114150b4d9424099e22287304993c53b3349f7bacc11b114e473205094dd2a52a0a2468d42c42d3a88bdc9b3452209f1fe6f09234f31ed42b7067a7e2a5991e5092e4c94a4e9e64d826e22a53cd0920452e228ba168491742d098a93633d3d406469f3c814ab79bc251742de2b5)
(b 158
(b 90
(k 0x3c50d21c634045bc4d1527c304aa3ca767595e4ea4c24749a6b129da5e569329c9419884f62b4d564b54c49d2653b4e66b0b0b35ccd2166937d89c982a92d4af2fd1a16f2f33c2de1a80a2a5ad653f17049abd7e5698208d41a1f3b5b96a8a8932bcb72a49f08346926c143c27a7946ad64711)
(k 0x1265791a56859b05394c9124e97e611114999a5799e5f849b04146228bade72a927cb505653e66a4c991264fa1a89add5216e8722e91a7d155991a568426468aa7c8d4e56a712721269f20cfb047a7cfb8ba2627d1324e46b7549325fa12254f10cdaca731721a4993e9ca1e89a1323598213239fa7d6a81))
(b 126
(k 0x889c48a87142523445014f94a409e2b524cad057c44a5275052851a4093ec5123528932846320e6e23aa1444eb20473a22579d73946857c2d3b21c75903234dd0f2728894a408eb41447ab71143a0c255d682a6e8794245d3743ca147a4d52b7)
(k 0x54a13152442352e5b95e293092453e792644fa2a7e9029c8c22029ca22613c42fcdb9884fc54873c6b27e9c481548a92ccc504fcde2a26e9f1ede279adc2a63a2051584afd4305)))))
(b 97
(b 114
(k 0x24e2f014753d445131d64e9071f4ac21a9d9188bcdcf147423e229e9de7ba33234cd132750d49c544184991e318e68ea77113fe6e99a268091145d5544c99c75157bb3c195b2868eb2dd0d24e327f8ea7793a679190d4474f52f1cd553043bd3a679268f27a1273f8ca8299ab688a5e63aaa86badef0b)
(k 0xd10d13fd1f4ac814455212b7fa2688a16a967b14ef3cccd1a206938c54813fd524c95a79b0485952093919529d7b8216917ba1a9d2843c94b113fcf3778479429308154c2c152a54dc8ed167adcd5))
(k 0x21654add1120cad244cd2bcc712b2998240912202593eca149afc435a21e489444d12756e57bbc2461649a328f93a4db540932b8f64b93a3b964832bc815490f09ccfd2a3b9a28ca34465a23e90640aa4a15b98e1ff013ecb73c4d142c6898a5792e458c51dd271927678a16147309227ca72af3196e0ef3b22da2574ff2849149c457ecf))))),
(b 122
(b 103
(b 106
(k 0x88a2eef1a4a154c8b071c753d37d2945dee8f9d2819427c8af0ec14255888d290a5a569c68b798169909a5e688a2d177dc6cf506757a2e399be284ef3cdeb0b20a10d4f622af1d46930dee22e88916af7d9ea21a88b1c8b77942d110e1f30d3ed112a51615af7444f9152fb8b9be1e71f2b4f73ecb32a5ea93)
(b 120
(k 0x3fbec994150b29c3a5ee79a0a8593d3a4ad29c9b131ee09ec760686bed0168a3e859d64351b22c993dde620697bed1f44e0a1f71d44d35535253cdc66908ba0d11829bea10fb8b83edd31747c8b48d068883ee1b234ccf3405054bcf549d1347da217b0d3a49d45e16ef)
(k 0x909265e95ef742ceb3d42f5c685bbc246223f92611768a4c992257a53952fb117274e94194e828e33ed033a45ec149d284f38d82a5f674c5d1f44cf54148b49845c0d1f48cdf3cd1111104e466f93a79a06549173f3d5a28713d2bc937b935445de1663a912af24df64845b434613ed11374a124c99186ef799be95)))
(b 105
(b 106
(k 0xdf344a710c0cdee549be0a77b9ba3325cdf21e363788dbed0d2a4df68a2d0b08b9eb1144dee11786a7a829f6f768a0ead82abbcdf8584463af7096adbecdd0969fbccdf8d9ac116a77b9be8fa1a1e66fc35292a6167b0997d8967a8ce829c614b7dc5d1322cf54fc8f7b87ac45be93)
(k 0x18d86f30c69914b86a4c3d5be7b9267da0a4347b9f67aa0e6b12e838f26342cdf4ccc4a50633bd328da52619c65283598ca520c7b32cc3224a7252937d8b29d4e35e5514f5334a49d29c7b33cc37bc8c18df6091c45f67998cdf4c90611131becef3d4f337d269514e7b9c67782a4aaa7475111accf18df67aa0221af54ac9921b1b3ede6226f340446ca5889e67bbeda282854becf3196f737cf54152687))
(b 101
(b 106
(k 0x11334505a984b1ae36859de3b10d40ce63d9f2498314aa949cc7b48c937dcac234664790e1f6a919c7937d261eec746d2d24ca137ce717039cb5de4ad1b7d952869bf07089c6c8d2a49337d2e1f677a34f73cce933c7f24ca91ccdf222349e6899c69e9be50c6e6e19f1b3dd0d41d0540ce337c2271b19bce1e8b)
(k 0x3dd667d90735c8c77a541d4b37d92241a0e56a1cf3206a698a41439077c15064b91e448f6552b47f22d8e5a92aa5234358fb0fb3bc7254cc47f43c3a52621a1681a0f235e9065696a10d2b1ec73414e910d1cbdca9234df3cc3adde56a0d8e99))
(k 0x31cad4fcf3254344ae56a94a10568de3395a0a45d053dd0368ac47181172b6890699c0d1f44d173d507404df3dd5a5ea0a1e6ef40ce33dcfb20e3f8d6899ba8b9cc4750d37cfb08e99a2cf781a3e829ead158a1c75a0a569e65e9f65296621a87bcce33bc8d2a42230da8ac6879eaf71ee59953050cf8891686a2e3f9e659bed6293))))
(b 102
(b 118
(b 99
(k 0x1136ba2a71962949d2f7414a512973a3642bec4edd268a0a94c044551146c857d9d21af0380a26509bf2b03fb3cc540df64d60a17efb4165288c1c0d713344572c4e97b9ce838e9154cf294e782835c64bf15d0534602252bf06b9798ae3445052c4e90852c8d618c8f1bc6ba690e1ee8f445757388f21c855fb3df717)
(b 103
(k 0x68bdd0539c833ec8721673bd50107f31873c14fb40c834463613a58b9e1607b32bdd052147f20ca142cf544447c05a321)
(b 95
(k 0xfe693ece95ac56c81a0a631fd1790a2a9a8b4b8e0e74c6c579c6909ae88a0245d0518cf573c2c829ce092d360688a2f213d5ee2172180b44929be83a066ba2242c859ea68c453138d1b43d170cf94c0dce19e0d98c7f087588ba8a8fe7197e433a4c57d831b5c870c594a423f93a50b9e032b)
(k 0x4061611173bd51b21ce341cf7404fb1ecd66287a8f66b1e4066cf348f6e722e529ae80a0a4e9c687419174ac91a5683a37474148322e90a224e99e71a0a41d6c2fe566290141c7c4ad21739c70b0fb8da0e919ee89a023dd054548cc050708ac8e7e94beccb9d873bd501859acc6af))))
(b 119
(b 106
(k 0xdf3d4f910d8281bdea9328d0573a8b11117435ee9141c3dce789a0a48d0344d0586a7e8aa0ee30958671f29c571ac7f5190f48c22e232b06b67bd50506b37a469fc5d26fb)
(k 0x2c298c1cbd39ca4a320c649afce79497afb3442fd229495a41a1a7dbdc4984a63efb41d4668890b9ca341c1428cf786a3a10794afc7d1ad034fd1d7d9f28294b4852b3ed0573b8c3e6562325941c834847d4fdf6818a49f69308ba4cdea30577394649a0e0a0af2140ca341c45c5751bed151a251c15c6a5))
(b 114
(b 91
(k 0x86a0295c44f5202ad4142c61a95a92909ae2668bb9e0ae322e5f852cb3172fc6b449aa829ba22f21465294054b43d0575882ced1f37423daf2b25622fb)
(k 0x21dae338d9a28b24258a164c9ac07da54668b58932117199a26b22d2b4391a0bf65bed1141ce34150b3448d31abc2429921c630de3190e42c6df641c8692a73a650b1bd0521a8e95eb17195a9b1ee23ab139d0b20a81c35c67a9d6809210cc8518df6ab))
(b 116
(k 0x58a8e2e319eb051628c9aa67c1cf721a22ea318cb10d75195e7ca4dee67a0e910c64a4b11eccb5790a97822e94bdc854ccbc14512309222331706383a7e3d9228daa3294cb3cb151923067c8ceea092258a6295a2a82c5cf93d526fb0f65790b0cc872c5363ecc603bc5df6a5434f7414b10215f74b4162e8384ae52fb4752567a64a151828e1a92c5c13f519762e87becf926b0542d26e3)
(k 0x499365abdccf28cab2c415539dc6869ee7d9a48b91695a0ecf588414f758935013ec22efb4551d589c682a0e4c9d6cf519420698894248b449d234488fab13a434bec50a0a105309a5032c6427db8d56c7)))))
(b 152
(b 114
(b 103
(k 0x42dcf052648d21245a0a8590b318869d2ef3d4d52cc7c2530b77a067b9aa910c722da273926ad9ae468c61cf6785c448ba962472147d2935caf8d8253216b90f23354e74989fc0d1147d170f79e90e888b263890a648931c8da2fb)
(k 0x18dcf112d4a114e889664da027aa0683a0a87037a46d157966509ce25448cb68739d4ecb0d1094b45f6858d66ba1e63225055784b08cd131445df688a1e839cd4e4acd141c9198c7342c6f39c344c69f92a439d26712368a45369913f1646342cf58f9aa87a027ba0a16699464a74ac8d88886bbcf7444f54888bcfca7088a4263579ee678ee22e3ba6ce94dcf7539eb23354e7415f693))
(b 110
(k 0x83a9e12cb0ef659e499354c713242dde40834a2cef2060aab20a1d2752ccf32848520ebf4c99e6b94aa3)
(b 116
(k 0xc708b8f2a329df611762a651940d0d48a12f70a77da724a8c648942098ca4c68ec1d0940c1bd1d46d2394bed46cf32ca5)
(k 0x48c84854241a269458f69e9d2a120474840a0e0a889227db542761648c6947c7b2850b4f5a253a2e2528ba5efb42ca5a171f415d2ef13a6794210cd13dc9b0cf4a4d791a764ea1279a0a634cb149332c29d4a1235198e74926997b9566587ba9c7931c99254c5778539ddaa22281a1c950959f68ea0a71518720ee834da659eb3))))
(b 157
(b 103
(k 0x444829ee88b44d5284a59190b140a3244906478c6df3be162ca6e4a9ee2129b1b4954444aa22f768b0c930a59f4d522c8f18e1a4d9ee8287bc4cc73ec7b9de45ac53342da2bd)
(b 105
(k 0x751dcb51337b9aa82afc9522cbd06fb15e60ea9b30d335899e6a9195f861a6c872b56c5897e3d93665a1a09b19b0cee4a97b0b10b0df21a22859b46b56c9b619964592a832166296a3cccf414d756c8d09d6fc2d862331540509414a53ec95234d732cf72f57e631096a92a3ecd7414f75ea324c9de6791693)
(b 95
(k 0x2120d1378ce219b4951ce2240ac5053dccb42cd506758a56839f6489eebf0b1859a2458ee319066aad44bcf24ea2e84a46066b52b61637cf3404f74142c56a56c250211195ac52ac30b147e562c61643a0a5f8c60ef84ac4445632b4fd3342da248ce73552146509404ef3dd0542d26bd)
(k 0x4151a7bac46320ca137c358c641942598cf52852cd6239cc8b588ad1f64de125fac4f368a1c33cbd2ccbf6ba32829de4e94252886af51145c7922d2302c23e712c91a459be5f95c919ee82a22af916b797c1ef13c5846c7d113ecbf37e4622e999f24aa463322e6e670fa37cf72552d0e28b2c8d65097e6f5890693))))
(b 167
(b 87
(k 0x95b8caf3bca3414d503fa8d4ab50634c94ebd32c29c7f3da266f8509f6c52bcd504b58b119b89baf6528f98e4bbbcdf9586fa5c9b2be3615f779be3fb1c1bc662bb1546b1)
(b 82
(k 0x166e34146f8e6ada76b11194752948499719ae8299650885b556a7798a35d7a1f64314ccf38d0537c829df0b075415867799e629cd629b0b18d96a06b5eac4b51ec665998a0d7232fc779f684a0a6fa36b129811d71a858ab146c56d3171a0abf374e641a9c0fe58b3d6a7195a598ee539326b882882acd1d508ae9fac49962831962fb414df40586a3)
(k 0xb113d6a8c394bed0b454d7444cf136146995846935531234af2c57e6382d73d4dd37094a586e3057b3ca74c986039cb50ec51accf10eada6c972bd0b58bbcdf)))
(b 172
(b 87
(k 0x1aae98d9de4e90268aac09689c44df8da5651844e2251c6dee23cd14addeb11327b95e778a9b757340d6b43cbdb160ab053ccf751a0623c4cf923e7182a37381cdcf31be232b58b14cb2368f9a26595a26479ac4ef2352b88ad41f2c55895a3b8d67494e2e674c0d1f3ed0f68858b9ca73a42a2c54b53f58b8d1f058c866e4cbecd595837beca716c425f6889f2739eeab06b379f68f896438b155abe36bd)
(k 0x91798f73cca7345de4eaac0a3849aa997d92294821257518e62d8c634a64b103ca8d327b8da4ea4dc6bf1667b9210731fc9395c454b345313dd623cb14cb12b7d9ee4c821dde731c66888635a6475538959deb138d3631818df665b441be36629de8593695ac55e03ebdd329fb8cad47cf93552b4b423cf947d0f45d621363d2fc774c8ea31bed26bd))
(b 158
(k 0x2cc9131412631bece95e9254ec526129498e5ebed7e41a64ad0932bd3b5eb2c3a4bf3ed466297ac309d779153a4fb28d86469665395e49aac899165390934536478e624563628b1bed114fcbf49956b1)
(k 0x25281b0caf32cbf2225897e6182ae2ac72fcbd2c606e335c294c7042d2561558ee4397e478aec32bcb32c4bd71a62889ab09137ada7613f55d6d3b74a962aaa5ca4c78592b444c32ac8328c4cd565eb8e06ef37c236e355932256b162926051967094a532e35f9960a356b8cc7445292c58606b5797e991de11b358cd5eb10b1909d25fa229330d7afb))))))))⟩,
⟨(b 181
(b 147
(b 172
(k 0x1fe58a2248ae41096e9b4ff2456291a2a599d66aad4992741852d8483a955e62a24dac5221627d2552d4eb0c296a2ac52d3ea2a9096a75af427a7d205a24c94e34a9649cb2908a5a64b5275d679852e52f3425aa1533fafe24672f3344fb14b22d6a7da9c164fe3690e539168bac5bac7)
(b 168
(k 0x91b0cb52c50b56c56d6add2e275d2c2d67e27f714552741829546589975168a5a75cdc2c94a4a82cbcca53ac9563a5a6597b2913f18e466392a93ace9bad6408fb32c811d49530eb64fa6c30ee253912498516df232e5675ac21d7a649965a843a15875b689e629c8530c5f25443a748b2d4b328c7f16af335696d9)
(k 0x44ae4bd44d2930c31c9b9fa2a96c5ceb14b1b592489667597b1117a46816b4d799273f9b9aa75a5a0cb5894275a5b1922a96af4c36c8f34b652ff0dd7995e6a93a5e9216384acd4b527abd13d9c9baa0b1e530b)))
(b 171
(b 172
(k 0x49d4b5bc28b7393a829ca869ea8e8c99a6a9d6630ff2ee7289c5c5ae4eb784a74b4d2347139c7fa59fe91a7c4f52a3a866469263f8a0bacc98c86499c6498c3b1fc6d2e56214b9cac4eb2549b055638ce57b453e3cc95344bd275973f)
(k 0x2edd7671fcb91193198e5c9620fedd6492b3f27e17ae731dd679a429f0b1b3a321195ecfc46a325b96a6398dd64fd3d2352a6582f5ceeb2c4954d52327eb1a96ff18ea5c853f29))
(b 131
(b 137
(k 0x30e6b231231150485455134350516e5a98648a526589696ac94590a0aab12d4b7214915794b58d014c42f8fb2d2157aff0b76490a4e88552d5b454ff6180b28143d2d7a5a9462de872dcc927c43b0cb92d44e92a4497e4709)
(b 172
(k 0xb730cb50a8bed925a8459f48132c952dcc3045966a2619ba969b563094a46183ab249522c27d6e459f562469022a3271f452d166d27d6aff0b725a4faa2c3516129d0fd59cdd3ac760f7094a67e4fd4356d2954d2331806d3eac6a22b3ad3e296a99d66e9ed4529d2f4cd16c712375992246c92c4eb3184fdfe43d0d16bd)
(k 0x29b112f49b3ac1d69726e7eb391709484404b727ccb415d72917a4c50526d21a9a125dd4b48c80d4e52ff)))
(b 203
(b 137
(k 0x16a7d354a12240f38896592b12cc9d1090dcfe13a849ecb13ecbeb71225c834913014257a6a966252bd444404d28ba527d9d62bbfcd51426a8af095b8bd424c32ecd545d3a1933f2ccb74b4a1355e683196809720b15c96efb889aa61829a9a2d90a4884e1fa523fadc5522dfe0574a87e3fadc8729ceb32e1293)
(b 172
(k 0xb72d45c4de4b8ae43ac4bb2549d162379164f8f327d172b93a2dc9d22cb12f9c417d725da343ccff2a93a94a1216ac72ed167f07fa1294e95112f8951c4c33262e0e2c945a4ca70ce4e83ce9a554fc9d425291d8554a4755b4e329c9d8b87998e7f2ccbd1e69d4f846aec992f4b5242798da659fd1683)
(k 0x1733f3ec9313e49a128bbfd533ac13e837584fadcb17f9272913e4fceb3f62213f5cb073724d8f84841bcc2b4843329c5f10c937f9fc3ad065c93e15341a2c5324dfe3f4252eb418be63bed0144e2e8d)))
(b 211
(b 67
(k 0x3fd36d92f50944c9fa2284a524ab75231e691a1263d23b99fe8b9094b54549cfd1094ab743f62f23b092345cc93fcd98c92931cff3cd11425f683)
(k 0x94b743fd0608e834a91a3f88484f0d2f4ff235925ccfc4ce1a10e9b4dc6f498ce2fa521d76d5bd5315d193eca9a345be669fab30d4a507170de3fd1715c32c5f0940529499f69188e3d8be4d8fb45d190b75797a8bab28ca7eff15780a2a869ff2341a26d9))
(b 219
(k 0x1b3014250d44cf3045bfc8d1fe6e2daf38683f8def36cccc14c9bc79fe16e86cccff30d2944db291a4c3650d7985eb648b27d3724c8ccfdfeb784352a7f93f273ed6f84822d0979cdc79c356f2366606380d4c24e6e86cfcb7a1a7fb664683)
(k 0x9f85cbcd2921a80c5ea684b74404fda9ade1d6fd9f8a64693f45d0d365061fb17364236a66c97ec649c8c45d2679ace8293f3fac2a9879d4d1a11758a1c8b4647f234934fc4e9e63a96e3fa7e1a1728724db333)))))))
(b 175
(b 131
(b 137
(k 0xfb0c394a0665a6a8096a57972912140fa5f61a524aa743253a5c8ba324894a52a8a96b0912d2c606318ba37a1280a2abd)
(b 147
(k 0xf364a8cc7a892f0926a79a0296a34639f66596a5eca41f49531c71619724452d5ec3429ac7a8a525e8c72f51e12b090957dd348132e7ef7)
(k 0x4e8f6949f658b0cb732c0c6919a97a12233cd5112f50d2bea68484897a872bc639fae427586109589844aa7488b1cbd318445e74d0c69d2dcafa9818eb1274c69711eaf2f416d7a7992e5793a879fb248491a1ee9d235929490b444f39085bac42544964986f34a427f113e9324694e4ab1c28294b0d2f3ccfa538e263a761a9f)))
(b 147
(k 0x869626b9c61d894d554e6c927932227d82bca49d4547bb8eb66b88d499b236515234d738cf353858c343b5153f32c9f85dec434b179a124493a5382c5870d4fe16163393cc9329e52dd)
(b 171
(k 0x28ac90ec0ae955ae4e2c495b3a5e192b19fc352921264a524682556f5532d394fe1b1713f0eef65ad6755d3f6ea328191751439c357f24c2f99af71bc2ece703a5b0418e529f89fc5c2767f21334c17b94b4d53f39d23334478185464eb391f3350c3e91e73d2d234bc07d318ec8f58cfe1a9f)
(b 91
(k 0x1eec94d521095504c645845ac622489665ea470d4a432d2a2a8c646a0a213052749552ce3244b386a53170c694a6e53816434a73de96c122a82a2e88858adcc324652d9)
(b 99
(k 0x1622bc34b723463021ab582ac4a1246226185f5b9f6b904ce0a61c352d58845e6705719f60b179c35037e823d671717d4b21cf35bb2408d6b5892ac58e3274470f78b84723c571c61ab1226664342a82abcc6dbd82ba590a48a3c7318d6e9f)
(k 0x1332deaa05579a670d196aaaa71740d9240d7b2dc8d60894a668cadd2d3edb21e67ea2cb703dd4f554ac5c3f61a819c6849e69fb242c606a89c6799ba9f1ee5b912389ae46911244d531dfac11227d93e1f495284d55bb669673))))))
(b 193
(b 177
(b 203
(k 0x2b6d73056324cb71542dae332e1286962b1bdcd94a4ff2353d041b8eb62e6adb5cb199871d353d4b54e09147a8cbb21ce32aa909835b5bc0c1c5665b81273fb8bddc67f84a9769113ebd22c53b1ceb09340ace52fb)
(k 0x571268c90286a7b333ec1095b954d999a22919f6246c0add3338d11246889866599b634f4194b958e7ea89b2599d6fb49dec456f6b1a7e26d2358ca13ad3f335263ed3d544d7414355f6a8adf151c73f419464145c92640c25553fd0d3ae6696d6c27f6335c27ec6adc552d4f61294a1aa389fd0d6f5cc17a8749dec9b1ae4d9c75b1152b9269fd8df6e5))
(b 165
(k 0x90d4e66539836b2dc139927587f11c57584811cd82d0ac6b39475b1063191e458c72748b446a6b3b4405760a566a4a49f22cd11a33f8caa67582dd833568468cfd674a5550bd6ba52eb3fe222529f29ce33053f0b566aa2f30f34196ed18685bd548b1fe6098e45a7f7128c5bab69fca49f8c71fd3f4592a94b46434b)
(b 168
(k 0xa76c9fe86d6ca358c9f3ad3f13f6497226ad54fd8275a4c2a29f869727582e47e7f27c979f815d2ac3324b92d4bd6cb4411f891fda1ad876419824d91526abd936e3b78e323c9b4a4c34984292ec32d443b1cb90a1619727dac64f9967f23c2de9fac61343af5a2e5)
(k 0x8f5e966e5304d52e45b89fa4cd93eca31f6e527e2aff0e5bea7a5987536d7a519a2304eb3de52324f7304a29eee554cd9a6c449d0a34cd6e949c6305294fd3349929728c73ec3e9f675a7ebd4a5a30d))))
(b 171
(b 97
(b 120
(k 0x8d4250314d919d64cd4b58e2ef70839f91e66a928bc3429c7f4fc634d83f1547f41a661550d6887bead774fec61ec831cc7f2845b23e9729)
(k 0x4feeebd2cc94808e835ea267e72a4259a1a68c8cf30c3534bda293f869e690a2ea580fa555ab2cab8fe44af4c394bfc6184eb0d4186a621d69fa74b37b94b274c32cccd156529513f319214fd177b81dcfc8f335a9868fe818912f4731b4b32053609fdb61a72dbe96b1))
(b 117
(k 0xbb8c844b2c635048d0c3245771994d8c46afe4a50d2b8de19759435453f92910c7381d2c909faa5a7eb39354f55732c7f2344fdce5552e5223246a7b6765c471bc7fa282bbf4252577e9d74b39d3f81a0c0c6d5b38be3f8ce239426691927e3da1ac3232cd2347e9b)
(k 0x40ca5a527b936759454942ddaa7fa924aa1b29122619c65bc84c76721a75b4e9e87b99a273fc3b254b9cb84a5870d464c92e6fe1d72140d31424525d729b3cfc16ee74aa324553f26d3386a622ecc73253326c246da2ba6a46996957ba97170917ba1a0cf3f2850d6184d587291c69aa32f75cec62c4949fd734642b4f48d436961217bdcd3d4fd314a51932c8d52c59d86abd1506e5)))
(b 165
(k 0x12d719e70d465334fcd92326092a7fa66758572ec23554a717cc126e2e233670fdbface93a7ec11515ba0ad90e3939fa0fe7e99c5d075b0c17f9769fa1213f512c4fd4fe1a7584aadc873f4c127cff4fcbb8b85fd82ff0f3b3b649f21cc91fb3f424eb0306e2e34c9e65b8d93047f27d865ac349ca66aa9d6ad8aaa1c573045f5ba7e26a9eead677ec5d074b)
(b 177
(b 147
(k 0x5ec5458ec29a8b1af62a94996a5bdd3d36494c34d7)
(k 0x3fc4fdf67e98682ca5090c38299ab99c67dc34759925396648bdc0190e7da7ed908d648ff3ed09bdac69982dcc62358ce7204954cdee29d36608234cc2551ef722abd9f6b1b64255867da6ccd49893ca4fd0c64abdd09082d8702a4a3265c349391549cc355e0a9fb644a8c646a1a12af718e524d859c55b2fb41d6c10f0d7ea72b29ae12afb3fd0d21c9f94a669e87dca5b34b))
(b 183
(k 0x39e52ff3dc4993e234f7729726c87ea0cd10d965af52d16d4193e13eb5659b696ca5ff1529a5ea5a9e93aa89622f5c6a5872a0d4b3049f4fe524fcff4b5293ec9fae6a49c6968aebd68c3409f3fd2d3f418306528326ceb4352628b3f13d9f99696ca52729d0d7284f50d1fd933f05fdf7454a67eaba5a86b94b93ac18d3a25286b1c6d2e4564d4eb436de42a7da309)
(k 0x3053f49535484f741438e9aa9841b065e99916a0a6a12ad122cfb306530d)))))))),
(b 97
(b 131
(b 162
(k 0xb1adf4555d8753cf7145a6a1ac1cfc0ff73a29ee6cd2ca1a7ea5a5a84a1b1f57c10d52a292637a972b21aa58de41a3ea7ac64ba7e22a835cd4b4369a52cf75150d8492d0a9acc552542563afccc516867ba66379154ad0533cf7af8a93dd45a5a1b17)
(b 168
(k 0x23eef1fcc94644aa2a789f6d927e4852f465e67da72829e26bc34a11f69fa626382b64333799e25aa2a1731552c874ed770f2f11acc7778c73701ae5e9d9b96af7)
(k 0x1ef01081514ef73a2a8682a30d4569aa97bc2cfb4147d8a59ce9a99e8aaa4c77ba0b170da44d4b4352b2a4f7a6a5e9b8f13dca52552d142489522a59e6bb9d059d854c04549eee7415514b50d8b872cdd4b35c4e57262a2690b9d0d4152d23e97a6e96a565abbcf31112185a5e99a62969f68ca0282aa689820683214cd194c48f4de1af3)))
(b 166
(b 155
(k 0x84a16a0ccd3b4b50750d114dc2f4f784cbd2b)
(k 0x836a884cdd0d3ce668caa697a0f6b04256a7f33e665b8d63fcaf9e68ba1b334052f498c68388bbed073cd094bc2bf37435fe4d50d8ba5e434b52945526cf784ccd0141d6c47e623f8d61ac9d1fc8f93a528d6d533d061ee834dd265bcec57cfe678ff1fd212bcc66292d354afbfd272b1556fa5a272a2b3486a8b3361cbd173aacb5fe1df0d3cd2d639ef0b))
(b 156
(k 0x4648f1cc812e41ff1944e6683a5e858ff19cb924cb742e9a262ad44ca1354c78493ac1077c2d5e9da96729428986342cad5153744ca190b2c8583fb1ce69d8666a96e445213fd194dcc62427f4548fb55312848f912ff46506b507f1cdbe46a6e4998a1fcad24c432bd372b)
(b 136
(k 0x11742425650b9cfb41d528a832d7b37848b8c8d0b86c848b873a050d85a028a89fd6612f70912a4796091e0ca8f4050d5e96b11)
(b 126
(k 0x20cfb8aa335b44d1111754b9ca50857bc048a92a7794a73c2c1cf0b465ee9d2b69d95e5e9722a95213348d0ef78094a22ef773ce42a51e7792a12a732a4a57fa0211ea9739b32b)
(b 176
(k 0x196f7424ff37cb511706b6591f2316de2318df3dc3ca125e9ce6fc8e16afadc42e4248a266aa122466b405098c89ac2d091fcb71ad2b77a742195e1fe9b4ace68483caa46d254a1214ad12a86816d646973af4a547842bfcdf2846d244418d63caa42561a9b942809ee89af582083192f4d52453a93)
(k 0x13b0d77c8c27ef778c25351cc45d09495e2b5a1a39bfc809de6aa2e89a1249a1a729ce5bc7d111517794297a26196ff3bc9539cb617a7fd94e73bc848f2739bf5191811f55b2bfd1139c9cbdd0d424ef03ca3e1a4294a95911135cf51499093fc88b9c5b5969a98e73bdc39d1e5a996df4b51214d4c4d71939c79254c709fd153916a3b90635d448f86bbc256129aaaa4d531738bd63bdd3b0b)))))))
(b 91
(b 160
(k 0x7fa3d053cc52b047fa04f934457a8220aaf2b5fe2bde6310ff3cccd569cc246ff5b9725e95a17236a9aa09e66523cbd3255e4ba24a910f5b868bfd5a0d1869eead5e90f45d050d65fbe52f54b142f4ee4a97224479305053450933d4a3686cbe52b18d05086a352b36a3cc9578953e46b22a809fa89a7ea6994328f286a9a529ce4a9392f5018aa3d5311)
(b 178
(b 134
(k 0x37e164e8e688ab4224f923dfe0a518995be8497a4eabcc1)
(b 162
(k 0x756f9b2a12fc912e4f91548525cbd1362aa62969e686a8aad081a69a24797a7ca1a5f92d534bf2f4f91562217d4d15cd12f48697ef962aa44891217e893e52b48cca9f88923413d5a449a4a947abc4784a399827c92d23c7520d371826fa84fd4fc9e0cb0115cc128482a5)
(k 0x878870b48c448caaf2445fbe4285be4294b092f44c4d27988206e628be4d8d29d445173e552609222a9425c88f3ccdf5a511579ac6f91e449e6328ae95a0a7c9a24e8e616edf2fd172f4f73e58a11eaf2b4b92953148ca988a1c436166c9a28899e13b80b450b48d33455ee2128aadd394acbf43c58d5a8794a9c9530b6fa0af1)))
(b 187
(b 174
(k 0x22b4d3cd4337364df2fc29b594b5fe9893180a0a6b823cbf34a6c28582328cc5773aa414b299948f5f9366f9b2af1825497e7c95e2d92e45caf305bea5)
(k 0x2a4cf44dce7c9aa6bc84ef0af6f9e6679f277c54bd45c739e6a09df010bf29501285be6797a799e305034c550b415521e54a4b95a5782fabc9b2b4974dca118a1e294e608f6f90aaf26cbd2b5120f2bf26cbd019afcee2f97a7c8de60d5f2f4f92baa58aff))
(b 88
(b 174
(k 0x1f2af48c1855e17a774346d254d2608f2548c1284f948e54079479b55e548ae39983450af479426a9e62a583310f22fca14b53f23d457f9aaa5)
(k 0x1fadf0815693a10235a2b4d4d4955491542cd55ebdcf30f32756e5799e52bbc1ab0b989f29d9e678c1426d825794a11eaf28428536306468f95f69188b73988f3049b2f4ad23e7c91e91abc97448a9435254dc346967cc7c1bf3699a5aa5a6f1717f232943597e9687350c3d8aff))
(b 205
(b 61
(k 0x2a43de167fa0a7c9e684a1f6b0f787a1a8a9e6919ff552464e94a7fa12569f2a5a1f013444159a5b95b11)
(b 70
(k 0x10f13587a26f75042bdbeff4e491c04ef0a53056e5695e4e9e65fc243e55e5b97a7793a274a53995213b213bd8b0d15e548ca48d3a689827c847adcaf3e5120ee9d62885e1d370a15b97b0f3e4e715142579e65fa1a7c9a24a9820d780a1a8f304f9548455fe779948f3054b11)
(k 0x96c553542d4144cf708f87cc4275de7f97e6f9ef2313343d0b29536899cc136b7295822f4de3b8879948f57a2426d6e5f97a7b9be54b1423d5e4a8fa5e972569422a8af2b4a9a2857a3ca145473346621cc8f304d13554b11)))
(k 0x2b53a5e9fec54551108aa02411550d37c9d62922a93bc3fd524a8ca7995a0df47abca12b4bd4484dadce64e887adc455fea93cc48cf3909de9d3e58a0c150adc6d06d47ab4bf25423dce8aa6a5eaa62269))))))
(b 95
(b 67
(b 131
(k 0x1fe8fd0d3745c22e47a1a3e9faf6b9c85191173fe8678a7e8fa33091f687a6e8bb94ef12d7f896b2d3f4664213f8cbfe1208eb777c2c5498a8b97a0bf54bfcf37294a4e9df2b)
(b 111
(k 0x2313c3f11c730af88a32798ee77a0b3b3fc4e96a17334d56426589fc643332e12468b991ddf0b)
(k 0xbf3cc9b952578d791d6c455214e98a12b88c84c56b9ca448ff2bcc5445195fd1c22277a39ae8490f3cdca78a2a77a0a6b1024e97a8296a469de222b54650f3fcfb7288798a2d92ebf35c9d484ef226571f0d24493a17eff434cb464f745c465be9d7297a2fd19294ad2f6121aa9d295de13bacbdd053ccef0f2429ae3a8d7690a9ac9e66b9744648d5fa56122bf3ac455f0b)))
(k 0x2b41074368a7619a46959dc3cccb2756e953946890a3f97a0b7090cd6e82a04465e290a0a7fa227c810e5ebf2765672901484f74550d414f968aa48589e5a8790bf5a8ca35996af2949d2f41e6a15ab44ee0feff21279244732f5024a88f32c7f2326295e729960caaf3ed01414311e47f95afc789ca85a75526f))
(b 111
(b 85
(k 0x7732d3708e7323c0b16c33023ccee6434a99ba22198b990c6b12c3391bc44ecff2394ac3a6e4eb4411e6d469226892a314cb37cf70df99c644d5ee648c68d4e86611e4f18c3708f8b9fa4e91cd120a68c455283)
(b 67
(k 0x8ba26d1484794ed231fc42e2e9d92a830ff858b6afa463f8ff2d4d141a943bcc52b91a8c9fa0d71341d0b26273c3d1913b7ba428cc8cee9d10f2449d3b8ff244b50d69d44506af)
(k 0x216b948c85a1e918a639a769ba84af27439da2919963984696d231cd421a26b5cd3b48d0b4e95e0df859a2a50d678a751354c344d2469e2a1879dc1dca62183c51aff204df0bf1e97a799a54248835b053a8f08f3c4b6298fe198d62e445d1a5c8ccc51157b9f682a42629fe2026988d6c4a9ff4341821e5d42a46299dc951cc1e5fe8499e549be832fd4a15b23bc48f1ac731de3c92a35a0d3a57)))
(b 105
(b 67
(b 96
(k 0x434f2ef4c4d5035c8dee799ab1927277a3e82d4c8ca3e95a1ec5)
(b 116
(k 0x6b29482a321fe6b1c59607995bfc715aa5c651f454895c45054e4fb3886b16d0f48e3216b2b2947d114fb7fa3c414da23ee50493b91f0b184c57fa3410b47bdcf3354620c46b23265c2cfd7fa629c887a468f2d4e516a3291e17cae2291)
(k 0x10f47c2ce54ec9910d5aa22659be8292b2348f4ed2d47cb54c5e675043984831f552468f24281acd295c4522849e6d710e489321fea5414f34692e0757bc641cea9328ea529a4f312378906879fafb14a79a351ecf)))
(b 83
(k 0x82aa4b532cad9967c8ba989e26aa342351235a741526bb9a6647c8f274cbada8656c9d32c332e4a97ea1c7c9964e8e220b196f8892747ea6685c14cb3e51a6c91e4b)
(k 0x433948592b3c4ff879fa1e277829f26f1ca87274196a94b8cb4650544517788f37289d1421997e89a16773ec4f114b93242457e828ca4e847dca85afd96a93785fa5d2343d0514f8792e1986fc3c973e48f434d948e32365970b05fbfd967b899c2e1ea9b94966b)))
(b 93
(k 0x1ac53274d12845b0472947939952079a2c2cf12a4d61d8a64e8b5154b91e4f737c9d0fd23aa5065710942d2b3f4f737c8d35c9d5688c9fc735a94a4b0fe1fa8342d0545513549e63891228b0b4ad132327fb4448e327fa76fd35d5a1aa7f12ba2c2d2344c529e686a32fd5a98c14af9204d12757e325193fc3446b7fa349d10b9590e2bb7cf75680aaff3dda24e8d68aa0a8c95cfb33d52c5)
(b 117
(k 0x3fda2ad1bca11ad0b10c532a49d1a25a9fa5e93a2270b35cd116c9dbf55a44cd74550542cfd5498c465e66f9324e888b5d055489d07fa357297a124e82aa342561abd1e49d37dfaad1157ba0a6f8a1bf5214bce52385c8ce22a92b80697e9fd1e1eebd3fcf346ab411135d6d53799a26fa843948e849de7e97a9d2589d1098587fc8d434edfa79a6ead24488a2a859a2739fe82aa4c683)
(k 0x79a441c491959fe6f90a67a9473044bfd1a6f9ee6b8d6ad047e32df2f55a9d))))))))⟩⟩,
⟨⟨(b 160
(b 118
(b 187
(b 156
(k 0x449fc711fe8526cb1254c708dcb5fe89a6286a0aa89aa297114b4d54c4934bd5144c1fee52e5138da0719a695410ec927e3649936af11186aa26aa5a89a0a8ca2a2247f2e636f91924c95a4998258827e36552bc31114593051246d212ed021cd1324d2b29)
(b 131
(k 0x44b2443244c710a08972a431b414aaa2a1aff5045c90a6391e409b31718e192a540495488fe49ca4224872446d1c485728895c91ebd)
(k 0x5e912ff2a503505174bcaf445134a4435fe8f9129e8aa949225ea4cc7088aa4910d4bd3e98e093579fe6d0e594a442448f579ca2b9023f926a931cca968435fe72abcc72f5174bd210908e2af86ca51324d052a80fb2944552e54aac44a4c21177295c6944c93548fe0db0d5e846dfef945d4b39452df28ba9aa944d0ae3)))
(b 181
(b 147
(k 0x2248531d5500ed0eadb893649894a32b68c26e86242dc512f325539112548a91fc611d88e5c519435091fd061fe7d4d94d3fd292a4bd254c78db8c0d4714e43b8684a5129090255184911b5e60dd88d34af4a46131c912a4ca087548ed1b4a8a69f4950674a9e73f10f1b4dac429b1b7fa2e0db0d26cd9146a2a331b849221fe9b1c57a25aff31ca5254d912d2aa4652d1)
(b 137
(k 0x24461344a9296a6830c6c9357bfd2f1222d8ff4992a68a272910a308fe49a2709)
(b 177
(k 0x1fa3b44c0a97cb8cb7414fd4196251ac75b088a4ce2588b724d5244d2c11d46639fe3e9365e90ad1)
(b 197
(k 0x1fdf25b854d047fa59fa8310d849523888e2f8c657a8c21a71254be099361fd521117cd6c8931a4c2b54d4461a424719490a5e936d10b72a461224d11fe22192af2e47f7990a6397a94831abc8515ea3455fe13f6d2e43256e7f9c63f9623fcc930dc6131b)
(k 0x4da2aff434dd445412a4a30b5aef1b849ba89a965491b3cd095ad2f4a61a9194352cd158c9ca6ea5a2b1b7fa7c5797a7c9e6095b4c44e31fb298682bccf111228995ea69e7293e59212d5ec854b0b131abca34a5ff53)))))
(b 175
(k 0x30636893951521a0aaa31cd3e375ca8bac4d90f344a528aa0a08e54a7d17395626c90c54e52829828bbf46c946319828b93e4a50d304a790f530f388a133f27a94b6636b70f34a90d2a67e5c854d562e10b3d4a5b2609ca9303cd0f09244b919e7e908889b5291861a5e8f311b4fe6f095046757c9110ebd31c5198e4aca5ca0dea331d292f48522294a562e2552945461215b2d1)
(b 193
(b 131
(k 0x395e71b2a98e4890b4d18e9090a918613241b48f4f8c630c6c859faf60e291a8c61214c772a1e6cc24bd02a9b5464a98e0aae524d2208ee34297b17)
(b 91
(k 0x4a4f9365094550f52c455064d9117c8e68ccfce50a971aaa204b158d4b256528294717)
(k 0x9090cffadbcd4736517455290736097a1fe572554b42952e3027de6698da9651ac410af948d06519720ff4fa150d2e4b1242121afe5e7e60bcd158d9fc45eaab5a7e399460e73f45d29a5a1e444f35352f3643fd0b170428ab719f9b3098dadc9f84fe22b79fd554c4ff51de618e54c5c7f4650d09fc24fea3c6dc6e5)))
(b 199
(b 179
(k 0x1c70d4550324254890a7ae363c5d0505ed5421abd172e60a434854b54d718550aeafa9a852f50d2551568bfc26290bfc67416be7eab257a328aa069ea8e4c4e5a6bcc112c12fa7a4f9ca07f9eadae34658d4e67e214c72c487464f32e49568c244267e6ca2e9e9fa4aaa61b32d244654f4f32564210e6131cb1254911837fbcdcb29)
(k 0xd154d2f4a53f3049f086a12e34a4fd4193d30526a987f4a519435ca0b30931d292f5533f4b9094bf53f84b95a3233e4d92127f9b29f89fa59fb0301fadcfd224d94a49f41ac64d9620875ba0e962c56352c834f489365ca2547321d3d4988531d294f5092dc614346d2f5a317))
(b 179
(k 0x3fc8490551dfe893951506357ac4d91fe71a127283ce1321949b2570a3729024a97254a1afd084a172e4c52d4f60a88a8e588853954d1979fc24f979a2a7e84fa1cfd58d15366527f2428885798dfea6a121ff556c9823ccaf15418dc7099f89e9e721212d954e52b7153255fe81a7a2e6223cc2165a4a912ffaf8850f37fb950da687fb957a6c8225e64ab94d93f652d1)
(k 0x16ea5a52848c62b9fa3f93e609b297c0ce524c1fc939492128d4b4fc31a4c58e12e57189fa0c552524fd2d6e042a7d3db899cbd4a45ea1ae568c8cf9)))))))
(b 134
(b 102
(k 0x10d474a302a9f489a69265e9f28bac52d294850835291217a7c91689a25263fc5446e1a4294a44e3afd)
(k 0x5bcfc8922c7f24c40a269eb640c74158a724194e8cc348d8c2409592060a7ea321c4a724c893f53d84a148d92645c428711554b1b82a1a12d8dadca352ca74ac938fbfc23e7f4188f97c7f256468ff3749847503053f45896e538aa23b05454ff430759690b1f8d83ea3483204a711a539d47122e1abd))
(b 106
(b 174
(b 181
(k 0x86aa245b66b1cac933959344d5b12b54ea210e594dcd99fac67eb4427e7f9b9261f552959510a890cb217d5e8bcfdb2302b4a733f14738821cfe9a84ae28bd44cd86d2c4fd71a593f8493d4344e492448e2acbcca94584fe9739575314f545424a5a9aa9a56aeda72e2574d4357d5c44fe9b374f50f27f09a8860d16328fe48912598fe331b)
(k 0xd113f2ca569c992474f356d2b389124acc51327e4688ba26596c8fe54a4c1644ae7e9ea8e9cc6d2f7981650ead0e24ac6ca58d27d6894b44dfb0d))
(b 166
(k 0x22ed13e5132a503364969f24e5e697a3a92a2e5997a81cac225e62aa12929665e87123517038bfc968b224bd1bc95a128b9fe68a04d925e8628e38bcd532ccbd4263f1b)
(k 0x8ea1a539920e2b3505092451279c647990911b2a8be29bcca3344923e9122b4892cc555ec84a905b4db1f206362735f3450d51d512371f98a823448ea6279c6c0aaada897a38a630d3482f9f5521bc49204d12f4a924c9b845d6531544544db4d424bd8dc7d12ff)))
(b 114
(k 0xea44b44932363790249c1420e6e8d9a23ac7d0d11f24d1b5b94e22f1f50d2122290c6c4351b8cb95fa0eb314f4ff0fa3ac4446a3681a25a2206ff1437fc6e0a87)
(b 122
(k 0x20a98c24892ec95534910bb82a3ea6a728692a11243924a34341a61a9590bcc1550d9f9267e88998844a7e2148c3ce7e95c6444cc63e82844bcd055d886bcc75224934c52a1f47f294933f4b7414798fa59a0a5292a469231f4c547110498da1a448a1a253143511151226371f6888da42694448914d8da431f799260ab2b3e51f2251711f3f912378ea468519fd4a98c6e0aff)
(k 0x296a695eb7117449265191d5d88d9f27f08dc7cbb458be4995e8ba25ff05))))))
(b 187
(k 0x42be49d3243e65aa9434156266090a4e94210d58abc85285b24985da749354b7cb918e162a2b24c1142c7ad972102389429f98bcc8693a428551d47d24c1545e858ae49a150d6082153abd0a14ea263aa1adf0a54997a86ca5116c8855cb5490a6a2a5213e65a8a9e66fa8a8680333f9f57b2d495451270d3cd729482aac4df434932a55eff)
(b 97
(b 171
(k 0x86b7cf32842761296a7a978ca2d94279b1c2e4453e942798b1224a12a8ca157a2d0cc740d0aff)
(k 0x1fc3fcfe5793b1f04491f1399a3ea309b81929275092e4852bd46485174dd271fcb9284af4bc214fe368aa7993a57c7d075b085639522aa5279a5e3ccc7216265cb441423ebfca94a49d31e5a6fa2e2c4ff0711f5626a9324ec25178682876d84c843468a638aaac9091f4af156daff45d0a2c4c91125090a4e96231e5321044d7caa5a90294bfde71b))
(b 137
(k 0x3e427b29214f9227094d5116a9fe93044cce267f822c5d06233334c4ff4552747d17499635b23e7bb448481fc89b6c25aa88a6211309285fe43884b542154aa28aa44bfe321134f454215125b9025aa52528454eb54879e84790eaf1fd631b)
(b 117
(k 0x5ccbba2a2372d14b3724dfe214a55d87f90b451fea55b4f3adc6411250a27311593a90442a2650902949f5aa528812151346d37295762150b20cfd26ea144d8f3d00feff9bbe5060398fd122f0ceb7274c70cc4d906509fc215aa2a976578d8a120c55274891fe9aa524ea1ad508984a524eaee162842161626caa8993ad54c5274f)
(b 177
(k 0x49c7c84a26811d485295012e53d)
(k 0x226c95ed6b50c54896aa5fe4298e5c9ab0b058bcd922a48f224409531925c9b15244ac5ff1b4f43cd421d8f608757ac4d128c831ed529e88d9faff44d920aa3f8f613bfd73531354e95e949f2214f328d720b584aec411f4a5155312a592093b3a4284ac4a521597177576ce79c643e63337079c6d622da52c6e32b98b1a9c7c8f9ba7cab628ab92bc79c861611ea9205092e44265a891f2858dd3dfe63))))))),
(b 147
(b 181
(b 103
(k 0x435621d9bf930a75e9925ca0c339969b059589422f97a9f9c6969d74b)
(k 0x9b87d44a73253f2bc146a4dd61ec306357af40f34f9ac7f24d86cb3ac30e1e0f74b14c928ea619ac9365881294b124c4361e75538495967b234b11d48119640a4c2a61e7598c30d963a87e338c6a3d6d36bf05fa0536529064f88d26c9f3a9625188d28c06746cc4811d50d5fa6c7f20c9f31ad43581ed2e46ad46f22c6b5f86b4f99e3f9060f3372a50d51896aa496c35612846b0b53dafd4eb9))
(b 173
(k 0x14b11554c34c415ec32e5e616349595072952d94a2b1938c15329d2329a4a4e9b956b992649de63dca92c5234c4ab09346af454d3651926c371a2b0d)
(k 0x5c97f0d53c6324d374648aa335b2ac1635b2ee523be2a719e62d51532c8321c8b2fc972ec4fbcce39b94f073d45e847c35092ac5c61abd324c37199e7a9de8c8b119d1d2accb2e4791725fa1a49abd093bc063ada4cf547a324b61a77af44ddde8ca1ab58a85ec5417b554251e55996fb30c2fe2a75987252d432d865e96a80c6423e8e6597e589862ff495ac365323)))
(b 155
(b 173
(k 0x94e8507098a8d9e9b9362949b116af5fbec4a5862a4c52bca9a2cb55f8a9abcc34dc26f47a9a5abb71c3461845937475f86b678fef509aaed5254d5e358bdd3d314357349d3751845ac4c341ca94dc141167586a3262a0a9b8ee2466294315415ea93)
(b 183
(k 0x23e2ab12bcb92fc8699e13eb553d438a858d550727e52659fc3197e8699e8e9c76f18a408bd38d2933d1e5f854a7d9693077a3d258aa3a2525797ae317a57afcb52e61a0618bd7eaf314bd7ad1c555766595210947b0cbb5a9728e97a13f4757a8f0ea4fe1a8ead53ee9)
(k 0x5faa296a7f0d424cf4645fa327199e7982fe0ac52d4cf1acbb27ce33cc82ac677c552d9bc1ce92a627c4d93ea9c14974e457ada3a1871150d313bcb98ee479364bc368e28eb99c70d4555b4dcef4640a14fd6d7a4d94657c152628f0d4750519c8b0b92d61a8ea8cbd24c8696a8e972449269f74c9cf5)))
(b 203
(b 91
(b 177
(k 0x92bf4fb10d968a4ca51d2acbd8c894aa4bf51cc392d9c3e4cb39d492ae5277861ca4bf92d6c32d4e2dcbf2b854af5571f15667ab628b2d7e873d1d2d4351d4e5493d57e152ab4e5634749f15ceb37e3e0ebada3a658b755c643ad7e39b025594a659b68eb9cef27e6195275956fb94e2c2fd8a1625bca4ab339525184aadcc32fcae1cd634f8a93147332c2045ebf2ad4f37)
(k 0x4a43a9ce9293e6591d9b9563acab475d3273d432cee129a39fb19434ab3a67e0e95ea3ceb32d3e2adeb2317e409965eac628e65abc7f9f82a58a4097e5717ecb58d3f3acaf45854b2d633ad3e13f324be8b2bcb755c7c2dce3869f61c6bf1314a5ce7dadcc530cee55a328f847d8ab15ecaf32c1af36278be11af6bf4582f633472adeb0f))
(b 99
(b 181
(k 0x116b18e8ea7583e9d63b3f89ca6e812d4eb1d675c58cc2e4ae0d9d6b1a1f7302bbad06358ff5b09faa5765393e459926395e618c31fccf2a57229d374a4755a9ec0a95ba0c8b224ae5792e4f815652799525c8ecfeab)
(k 0x5abf51d2ad530f257862d6f3f4357b54e52adc8c8b4dc5b9f62dd2986a330f14767962539fa869c64dce3434b12dee613738df74705baa63b29c58574342b9de92bf5375584199eb71aca73f4b12ace330eb717))
(b 75
(k 0x14f0d33ce91535594ea1ab613eb52acbd4742ae924fa7e71a8e5fa5b0d30dd327071aed4a5891643443466988eee71d5192c54e29d56a1c3c103493f6321fe4a5382dcbb17e5aa9cf6d0ca66e17794c95113e4fb486b7073d4176bf4393ead9fa27c1b0ee4f9ee5fd0d25046a7ca54de535b5b90d56c204fb5f9374a61b8b0fb5fa1b433bd4e12ab738cbd2d4bb29c4a61aa19ea92bf55717)
(b 181
(k 0xa92e49722c952f4a111d549429c92e62a049f0915782baf4a95392a5092e29d3ecb07b3f5524f9d21025291aa92856eeb015d1a52aa56e5794e286a73a4972bd7229c754fad417a9f0ee9a94ace5786ea98ae2f8ce0ae8d1c45f2a46119c338861187ea39fd1621aa74a4e32242f912a937e2eab)
(k 0x3da9e1a29d114748f54c972ac8b7e93e0b77597a8ea8f1914e55a7e4793e8ea8e969c70d30dd32704c56e7b68652ada6e539c679c1cf51565082baa48106154aaca15b8d6316a95cd4316a5b93f5b6785bc742a56e5eaad5b30dc624aa70a98c848adc5786ab633aacf550dfb17)))))
(b 211
(b 91
(b 183
(k 0x32e2a75a6223cbf444eb7d9cf7b07d9562a4085ba85d6454b72a5969f15e40bd45396e62894adc39d527dafcef325d626d194c52539d1f65a6e3255717)
(k 0x1213d51149d434fcb1a7e409d655894ac49b04d97d3f225293189e65aa4a1294a72adf31f17e5596e23f3f49d5123e93afcfd3dd96628fb314196a994a4a8fadcc92add620cc30fb96a7ea2a0a92a6e27efb494754d986bf324ab186929627aa3e9b8ce82b15f317))
(b 99
(k 0x828c30ee4fc65211e5d257a2284c9c102eb5494a5588133d72359626498e4158607540d74a55ac5ced47c0c7253bd313ed11bd84ac54eb2aea619eeb2acb54f85c9dc9f21cef294572c4c30c6b52ae2f23)
(b 183
k0
(b 83
(b 177
(k 0x2d4e92241d2755a986658d639a7ce307dbe59eaf3f49ba0a3a95e066a91e572439ee63877ba4813dd7aa7314455527b8faa8a0a14aa9759425a898bac754249f9d6a5254a140502b71fa5b9310e4bd2e4b50675ca944abbc17c675b97a8174a3eab)
(k 0xc32321295a972528cf192f4529868295715749bb27425110632355e829567e94ea193932ceb4f96f1f2527d8b5605455b64a409f277882a7c759725ea9c4a902b79b833adcc52f44b60a9f2e42d4cb508cb9f9fa12ab72d5d79b14e5a95c2d4af6794e5c98af98fc1cf5))
(b 167
(k 0x27d6b29294fb0b14d8c1ca56e7cc94bd3bc5b93e1313cafd4e414619625ac95194844a56e5fcc52d4dc5c4a8ef5b942829927597a4b96a16f052d4eb1865e91a409aca54f8649fcb53ac4c52abf2f54f37)
(k 0x1f661c8426c7730d214542d632a697aafa7d5374a1327444f50b5254b122481559865f93e5298a3580f2915fd0c39d222c4bd27cb52dc93a06c62f4d6e93154e04fac58ee9224a73142056a58afce3065d84e77484c5d6270133b8fc33414a740add3717))))))
(b 219
(b 91
(k 0x9b5b97aa391622d962b844af4b7559871f0c5459da0bf3f27e3e749ea7ed0cab91687a8ea1a7e31429819d62548ca2315ca76295625a2d8f26cc306362cfe3e3b9eaf916e7199e3ca3e14a61996b713e65ac4a73d612549560e75bbac2453653952cb43cab9482de3a8129ccb0c6ab23c32e5274a7d7b23)
(k 0x29d1655c142e5db27054bf633073d405753c9d169cb522ae7eb79fa11a4b50c3faac9b156637c96e37d535b5052da5c95c5494ef983c7c55a6e3ac51d02758205773fb18a62b98cab0b5318d69f044aad1dc98ae299368b8fa4e27e3ca3e7e98c9f0fda2a6e868b50818e96b3f2ac9f74c245aa028c8ee86a1e438b54350f464c60ff6355ca646a3))
(b 167
k0
(b 159
k0
(b 227
(b 183
(k 0x27e94becc339d730e794a8e53cc4fd22a55a228b9ce38ee72505ba062e849633727e8a94e4fd0f2adc70d129a3a2a5589fce4c3849d6176632e4c321cab8bba42fdce7a90f2f4c530ca3262a3a02aa93f43e1a9ba8ab740861aa51113cc929c7da22bd4781dd6e57974a12c4c312986a869bc9d962631131473a86948cfa48a992adcc975818ca647af4b1019d2a633d5474dca69fadc9b29d5693)
(k 0x61b2ca33f45e813cfc7714d6e6194e0b798aaa61a0a3a98c6f24c39d255b9f65ca6eaa96a5351c5c22c7986a6e187293ee1e1862f0414ee3dc5956b729c1027731896438ae558b72e4b54142baad06e98bd4c30645e4e1e9f9fa1f6bf584b73f4e33a47db3c26ca73ed0e7a9568102eca5475b94e7195658b9e2f43))
(b 183
(k 0x23f634dd5f1dc8f9de98abe9b9d27e90143ce74dcfd94d4c57eaaa0afe98a72b9a6e8f8c3204db3749326c7729c871de9ba3e86a628c972a294c17681319d2499ae8e07db3e8e7e98cab454e30535ba4ca4a8e9c936359271f29ec7170b98fa6ea4894bed7551555405394251d4dc4263eb9409113bd0d2923f9371f3a56a11f94add0d38ce924d573f)
(k 0x8493d4727c21c811d4ee399363797653a3e498ae040b9ceeb72ecb50df1f2e4a6187492e50535c5c29d1620ac3948d6319fa048ca56eef1fa5a94f0d09ca1d6e3aa3a9494f050b909cee4f8ae29286ca4e72932d073addd696a7f31418c32e52d4749f35ba62e05755a0d1d39c792d63f53))))))))))⟩,
⟨(b 103
(b 181
(b 97
(k 0x2247d21405e96ca3b5e9457d4cc6c1ac615b3e922b1ac4ce4726ca71555a98e5c97a2b73116b8caa617b55addb5592385b4aab1032d569ab52141994ebd31ee2b19fc086bd4494e13f5e8bcfe83)
(k 0x2525728caf26c639726717c40936539460b50ceaa8331c77532f4225062d92e42d4b03b5a9127dab38356d535acf951cff3f023ae4893f98e7197a2d4c72f54ee5046abd6e25a4a98592718911fd7a2048d414b91728c922755a825ecf3f56c27f6751cbb6d1224dd3d312556316bb38bf2705f4692a4d89b4897b53588970b184aec5f56c910853fae42da7f16af51263))
(b 111
(k 0xdb172950d18c18d1250a7c5e9228688bc345d5490d4a8ea5094b6115e9497a138a93ee2e39aa619c734fd2c8c94a989d231857aa4bd86cd40c6af13ebd244a52869ea1821c8631a249127cbb1f4952867e2548927c439062fa52a9286ce224b1254a550c33a844390650a522faa62ee729a948e242a1239c858b93e1127539d7a19c5f284a327ca7719172f50538ca5255f681)
(b 146
(k 0x9105495c7529e1a7d8509744b244a773af49529481)
(b 160
(k 0x15512bd1521029f4c4635ec14b9131639524482353f552057ae9)
(b 174
(k 0x9f23e9e53acf0d4c48929421b2db3a62fd4dc56e620f9a9d569e25c752249f2a4a7b3c1515)
(k 0xb50feaaa62b1224e713153a2e16325b3a4e9fc2c4dcfe1754e3a913050b16396a5e8ea73ba41fd7a0811d9d47f394a55a8812ecb5295122630b4950d0b992bf4535020beb11d61ae94893722425a525eb06167318ee16b1105639055e8ea40a52a721a5e902e94fd2430a623a5524f97a3a8ada870b3a5122e459167859d298a7c75588b3ac4b3af53131ca10a15c97a2395e9f2a60b2d))))))
(b 67
(b 97
(b 110
(k 0xa7c2c59e17054dd0d26286adccf2aa868ca948eae907faaa32828a9d553759d05868488f25e91ceb1f)
(k 0x2bc13f76c7d9e3aab60fe7d2260a32a3ab91cc8f32cc70e61f6738eb5547a3e23c6b0b88edce8f9868982996bd0e98e986324c70c73e9123f9723c8ec730fac38297a262858d44b4559633d0b1accb30ce905537a1a858d661af51eb10954d8a91ce3a44a3e56d1f5ad4f59c91758d60bd32d54494a43eb0e0a1e4b12f4911f596b7))
(b 99
(k 0x8940bec754b5110ba448a94a5023aadc5363e8cad4912bc2ab05495c676a3e5a92215d6eb104925922204b52c5053a92a7696eb90fb40a5a878aa829725aa4a1034d3a85cb3d1f3f50538cb72250a28e812d51f43d152aa638eb058690f3ec734352523d2ac3)
(b 105
(k 0x555314650b58c16b0d88d1d050bf4799e244c9254eb414b93584d92b531d5293ac30d9675cfd6f4f11e096b12fcc32e4d64696a11b05444f912eb5858589236d1368d30cb55bd9ca3aaa7d95f82888ac4de4788d2d5639884dadc8f1accf3e4b561d6c30d2e429c66796e3a92a12af92d51106b7ca4527588b93acbb2dc2e57e58aaab543d1b1f)
(b 95
(k 0x42b0c610868f9960f21b3e45b6d24361afc8903a97f1f40872c7d8692996b51ac494974c4d69b9ce8cab6828e6186a956c8f1cc86338a92447319dd21f297254a91e4432ee3eb10a9439124899e658ea4696a8f83cb2cbb21c6761898ca48945c0f9122ea1c2708fcfedaa4a2e829d20921f45c6d21443ad97d02b7)
(k 0x25a8f47c2528f61a3e44a0e2348130c611fd06a905d21c811cc674a815c793fa345f2d517204911292ea1a659862252917d028754adc97)))))
(b 151
(b 97
(k 0xff5f829028e861c14815183e92d1523ca3474e6b120ca70921ac83758ca8e94233ae420505474a12181f58624ad694ce48b94e3ca851d39946b709bb9e0a2563a31f1d03bafacf051d506b196e4355539c9891a7da92869631d2aab390a86987051d4e68faf40d2cf2964a494ea829860fe3aa0ca38f855414c3204b953417a83239d692b5)
(b 177
(k 0xa50812950e3a91a338be5c922b71bc6b2d4a108db385495cf92d4a5127a4a0506b1840af4a54b4fb38cc72c4c92d4e6a730c619627588720d525a8a4e3ce307313add029b08ea1d6e5d8de63992588e6415865a898ab6fb435370895d8ae93d2502a3)
(k 0x63e9e8338c252533fa4e5190eb7820707552966eb7093b0d525a9063396e16a751e4a52dca92c54e2dcb52848f0d62d4751e4a5235061d48139a9c37a525d96247b1ea327d9c41847d6a58a048d2940b584a06929bb0cfb4d90e14a40aecb52e4831cc875187f28c1025e9fc4e1f9cc2a476a38e64aa1d6f3f)))
(b 199
(b 111
(k 0xa726c4a6728e9d6871ce1d8da4097a419525cd4c22a3b4396a5789613827284a521ce73f08e9d6a94395e508ce11873a1cb928e7da04b53ad061628709ceb0a743ab68139c5c6587919c8920440a1ca11f486258fe2528705c714dc2f56c2b725679029b8ea8ba6ce69f)
(k 0x95529765e872bb4e3588e33ecbd56c872ed025aa9cad855616b7ae28c8ed5b58886af4b553a7c2d55e0f2b3ae4754a4af31c3ed7a5c8eab2c5c3ed0e529020af1f5cb954e719861967f1d4b902ac959e3aa16b52bcc34fa0c196a747d7e7589130ced38d1f20d525d96a04353afcc32d40553fd4c671f40847d4acf30c2d64a658cb10e3e8eac4af38d3e9b))
(b 211
(b 97
(k 0x2dc2a56e19bad6312947d15029365389b5bb2c8303fac53641ad4a308310c5b5e8aaa8c6739cbd58a3c1c7555ea2a6394a4a44a6624a5868bc9537186fb4656e33d1929d6a730732a9366595e0a12a9ad724084328481102735b821a6c5b20c735a82240a4791a6b204b72ce989cd7a0fe9b1f4832148f1958705)
(b 99
(k 0x4386c30cb73f8589bca71ac30d2a572bc8fa989c238e6538812c4c32d4ae35c5c20d0247c81415725298e4795e106b9204b74156a4f)
(k 0x173051ac952fccb3acb510c8f0664399646817a1fa98cd02066813248d31ca5030aa4792f4ae3fae5062d47521cbd01ab9d7e829625aa04e6a7032d4e5d2050e118fe14aa9254b520445d0230ca52055257418528e74151740a9c8d2c4e6b723e19eb129cb739d313eceb4a843adc6f47c5ba94438de7c91e3fb0d5231c0eb1f5ac1c8338cfb043589528b9f6c308b97ce621add029b)))
(b 235
(b 55
(k 0x3f922509cc97075a84fb434e747d0535abc82a2e52a1a989ce5ca9e41d15535113acf99ba3e0eb2acdc5c97a57a0cb713740992439cecea702c6bf056496a528ea7388fac4b530c45e6e61c15022731f3ac8babf0543d3f5ca8c07d65815625a8874dd6e538b129ce742c2869eb72d4e69f)
(b 97
(k 0xb10b58cade7381dd269e38e6e5c9fc5e962619965c9ac16acb38e1b0b17a6596a29ebd2d4e64da9c32d865a8ea739d71f)
(k 0x911ac8310e5c8ea6190671a0aaf17a43962155722f4913ad021025d3ad472a44dc812d5312aae50626e750cb86a1d050e33ed7e8396a8139a9c0eacb5f90e5298629c7f51d175489bc5d0747c16a3b3f8d68bcfd029b0fb5d90e528c94148147d6228e734145d61882c5c28f55418fe9fb3cb13f572a3)))
(b 55
(b 247
(k 0x28d6b0b9938d651a7f530af8f857c149730cbf2e53f2ecd62b9fa20b253ecfd49ce32931f4fd46103294353547c1734941c9d4f670e523c835794a4a4e34151f3f54603b41d24e347d4e125cbac4a4a9ca4c2c4a4a7b3c146594641c7d3f4f0bd829723f9065a9865d94a4ba3e0a584b3c2d63e82ae4c72ecc345d465f90947d0547482c5cbf0734f902bd3e54f37)
(k 0x2e49f2bcb7098aaaa7bdabe086c1dbd3e4ba3e72cdd2714553a4e57839a4ea72ec972be928f96e145c1c151d3e48f2ec979b898ac4b920aaf2fd1f2ec573f4989292bcbd41a8a103292f4e6a70a782a4ab7a9d9c294e67290647827dec0e6bdb895f5348cf953833c1fd625cc14af35d4c2f4e6a7129b8add0b47d3f4f))
(b 181
(k 0x3955e9125c61a7d15254295764f89f30ca55aa0c0feb11bd07548ea3696a0ab3f29d074dd2740894ad4792bc1f4fa6c619764254d5c56a5794ea3)
(k 0x1f6a528c832ecaf4fc9b0735395e5196a4da0b0d0a3398d682936c31559298685a0a9f08bc14e3aaa8e2dea3b3ce352871c5e1b3709f38c738581cd364bac4bd284bb2e46197a5ca7cd62b9fa3f4292439559e5895c9f1bc7338d462e4e71d48732d053ec9f0bf2d4e6a50c27d97a8c9965c9465a8bf2d4bd82a054f67))))))))),
(b 148
(b 98
(b 137
(b 174
(k 0x8dcc55524d7349d171833796e2af1749c4d0b10f3ca523a95e6197b2b)
(k 0x8bb0d2d42ced1a489a2e9790681a5a8593ec71135ba0693a368b90b45e92df10b49a362e2248f2b731d593b68646e62f3143af93a2beb7465693b4928b89d45d33ac92d46d37524edb8c7420e161dc834b68627cde769492746b1d49a8da5cade621b4c713a448eaaccd586bd2865e906998bd57c83ab89aaf5214cd2f61a3a2375f2ad1d2f65a2f5da0fadf32cf3584711d4acaf69329))
(b 117
(k 0x15988a4d1d44c5e93a75ca4528de3ccbd4d5111266e859c217b0b124e194a3499aba037a3c8e9d1ac9f44420d3ab79a97275c0c4ce428ea064fa5e1337993b3554cbd47626859d613335a76bd31d1d2de2ee90afa53351b6265c5354e55d38470aeb498b85b98694a7713385434bd2b49e42df)
(b 112
(k 0x8b5fcc4931495fa36791851d0bf4ca4265a5688bcc4751241a367496e49833a24b712461468b724caabd)
(b 152
(k 0x1559e63a570b43d5913b6797a9a827eb65eba6b28cc5ced06ba7cfa809325e855638b23093a76ca44c51a638d23a8c25e8c0b3d312a8714c55546ce1235033694b11)
(k 0x15d46d394ed1d4d5490bd9ba52293295951d4d59e71035d6c4f4be6252926445c28d04e66a4d6385249f3949d1d46d9e5748305a9315941b0d7ae9079499c28db7c85a528ea760aa8ec5c2166261bcc2aca5d21c33b3a4c32dca507989a2e934adbf21)))))
(b 114
(b 97
(k 0x7590a7738ce91d4652dc992749310b3151a899ad1b11aa8a5a29f0d3651785a761296bc2d0d24dd61d6d73a46f30d0d8da0c4d5174ae5e1b485154714ac8d6783891b1749a1a3b8ada2e6f09cc124d2b436268f06b1bd1b97a261dd136184ccde8f12997a266b8b895a36471ac93385175c8b2d550324d354452935dd689)
(k 0x8d9128f578de4ca26439164e8d63bb64931060836ba348957ab2629164993aeb0eb3b820e2e889b24396e89558f2359264cae4c1))
(k 0x3ad5e9f185191dcc13650d11e9091a0b290ca5395254a4c89d07a4693a4f882638b3295654921461758a51113e93252984bf0eb46d2d519064c868a2c791493ec5caf4f9c572cf037e72a54a4993e9291c4b7478d6418934a4792bcab2dc24e2e2426324c599490a9d6c80fa856f98e275014e52d4cc9994944449be4299e714fb0c20c772648d2bcc1888165355c61a36a6539305414e98ee3)))
(b 120
(b 98
(b 152
(k 0xd6f33a46133c8908a42912309663905945afc4fa029e82ace501444aaa7adf40de62828889683a2c8f3b57e690b345d291553e44a3e42c8309f8dcec8dc7de68093a76a0e0f345c7c45d1f338ef075fa044f8723d8ee2048b164775f87720c9f10194a226714d124b4c2a5)
(b 137
(k 0x2aa692050757ca520c23e8383a1684a524fa22db3b52d09ece6428885511692aa88f1cc6d11e6720c8b4c9495c511469070f5294cd5547450529baa731f0994cc8a2a87b4940bccc3)
(k 0xd29d2fcdf03599d1a19c531dd7e282874dc11cce268f6178d63bafdbe8106735a6e4c5114b57e08b83a05116f98674bd440c868d85e949d211af3449be0729086a598de348aa52b7cf368811a7379c1d012cc4540c2a967213a53545cd69f08181a4a52a224293280a526d84f4ce45bcc831849d468a51434f906242394089f52b44e130d070c34681eacd3721502709adbec1)))
(k 0x1d49d2acb327c1d5d646a6a90a927aa72cf1324f9564eb0c51846cbf83a42fb405392741657e3b9064591e11f1b51a06eb0b3478fa3b8d61d6777491a9f679566f912811be3c912236a527c8330cab2748960837e9244a940a6bf4ba3a6d93e8130e0ee304c90632b45d611e75a1a9d20477047a15f632a022aa85265d640a253ebd))
(b 113
(b 112
(k 0x11155b5c851e422223a2dae4294a448634b932611195788d3a4bf4b9ae2148d2626b9c40e2494048b7d88d98cea2ca0546cf)
(b 137
(k 0x9928de6b530ca5186949ee40a74bf)
(k 0x7167a8cf3224e32fc8da1a8e91a3e97e34a741298f9c698a6e869e66fa74798395623f0923e9d3a4f337c46dae7ec1d6a578bf2d4184df71884b8d3a799d25fc34cf45d3244a2ca51314e84e9d4853cd0276845c25113ccdf1442653a6f96729062369e642a0e815a95e02c9329d2096b291b4852cc599464ca128ba0e4591a3b49490a5fd15010bf4a4c7074ea059eeb)))
(b 176
(b 98
(k 0x35d372fc2831f4e94adf26e1873341c75186498f26d6f90ef526e26e4f1e4db1548d8ba567aa4238e062f5d2109a4abea1c5c2ccd252a3b214ad076fa7c84a221a47958525445c61073b0839da4ce10e13a91a105866b0e14993e479066592e796fb040e3091e5416b91ab9)
(b 114
(k 0x23caf1dc873d4b736441aacb52745c98a44aa2869ee3296a0ae44d642f3dc65434b58d8ee4849361c428ea438f33744c6f2ad5f3b50d478f73a5034850d10d7bc4cb947d071b283a2e86c6cd69f)
(k 0x3c841a6e31184a31e54a20b7c30a32209ee9d08f3d5665f93a46a72146bf35c6146572cf09f6f96642886a92df13e6b91e5f99e5993a713ca3237c58d1b4f9fa6c9c51951ad4222b337cf20f28f41c8b4e91ae3)))
(b 190
(b 78
(b 98
(k 0x1254b51b155294042061294aba5cb653d3a4bf0e9154b932e425f840d552d46e0e2e5113a5ea94855492694050b1d4ac973111025c8da90a6490a1285b2db2f3)
(k 0x4eb0ca52646c88208a2cd756a5fca50d2e417ea53ecd76193a5c94537ccb4244793a52c34b92fd6a7108352a367b9864797e20ebf28c8f2949f2dd6a8103bc354a10d3ba95be4ea82e30d92e55e1072d1c4c51dd0d544b5425012e2aea7a96a0286a3c83a429ea2e8088d869ad3ebd))
(b 99
(k 0x3b8aa46bac59364a52253930c2661ae32e4850855a932459b271811d3e75ad53a5c899045ad4ea46932eb042d65d6b9679c44288537d295a8d671886b8d3a0aa4c93aeb41c8d3f51b2e59e810592051a0f345a34cf4447117e3b9d4213113a9e6557582aa12f35c8b71d5291551d11f445569ba0ef33b5b2a1)
(b 110
k0
(b 100
k0
(b 71
(b 98
(k 0x40afc0c5967a97275ae290a7224954990ee3990224a024c8e25781095516cf1714e559799321e7392659e3886092c770e145a2e8d40e226d08d838bf7aa3674a0606f5fc1c389ea8d40d16126e91c483a35820cb18bcc80d05296ca74102bf79982389d290a2e8da0622ebf3cc7746c8d2670375a1490a0e469b2bd)
(k 0xcb36a0e9a92d2a87a80a2445d266297267a268d5e9e66fa7c1217da1a9f5e9be5ca648510d7196e4081a8ab2145d0d11d072dd7a7a9d69d))
(k 0xb7224812fc719029d2e4449729904fa34fd2e5063b93241cb93f4992751224289a7c77434d947af41b2af4a4aa13e7322c8d45d9e5c8b95e8839eaf322d0902da7ced67a12eb2f50a0b223a2c6720c7505fd05d66ca053aa1))))))
(b 218
(b 82
(k 0x19e8f2247706f47c5c6b4acc52e45a8d67e91e8d9870d2845ba3e76b641293a954b70afca566fb67899a36753cd0307538ca4df5a9daeb1fa1c485474fd5a9be1befd3b8d60db94b7ccf504f3564b517f55d5f899c28fc754307)
(k 0x2aa84993b53717e4e9ee5ac351708f61a0e449323696a252c32964214a791047186a7c24d1f50932d90599c48d04194a64d76789d35c6d21447e12388d3949d56a1dc8d5b559264e135d42eb0613c87dafd191859e42966798468ea3cbccd72cd42b9))
(b 137
(k 0xea8f8de83ad43ceaa40855a75094dd298fa84ed)
(b 97
(k 0x6b14a9ba32188825c91a4c87711d0746c11dee6b234c5408b345cb941d1b234332649738b3c890898090a2151e38a5a8694ac308137823a051336c3147823a05291c4ee5c9beb5093769be9082750215189ccd1b3cc3612e3)
(k 0x6f9db7ced45c7703791d42628ef290fb478eea4a722053a4297e469374c94a449112dd2947d075a9da4ad1741c6b11c1acea2090e41c8e810154e26f3a9dd42eb0758484091cb54646b2fcac9ae7da02969c59e22f094d4794441e57e84bcd42b9)))))))))⟩⟩⟩,
⟨⟨⟨(b 118
(b 95
(b 81
(k 0xcaa9204871d42fd02329224a8eb292eca5049588eeaf876228509d4a3144873d5054085d2d53e5516a3b92a548bf3cd014091e791624a94aa7ab22956d4b50d494cb53c8517552f9)
(b 91
(k 0x39a7c95294194ee4f8b6298d2948f23791e7c90ea90853293e3e91eaf)
(k 0x10e3caa48d1d47321489254f32bc439ca2c4f9204cf5495e0732aac53e15240afcb1445452268e17c7717e589022e8d2a92bc1cd6244a7ce5ad90c0bf19a04a6519ca2193e08554b3c1d4818d8fa488f279ac4548de204b54b88e429764154957afcc71f03797552398ea518588cc7528cbb16d024788620a611d4ee2447328c2fd02b51023c90a3eaa48f3181cc761a88e47ac53ee9)))
(b 99
(k 0x129499d23fdb447d76f32530116a2ec471cc9321cca74849aa5291fcee4acfc47e1f2d1058690a5d8ea7199e27c6344a5a0eae94548938d2b1b06f408e63b8fe102b12d4aa57a84414b53c99e075c0c3549254496be3fa95019495e8f)
(b 91
(k 0x3fa54812fc91284a51dc970952b85f954791fd3f32a5a50aa4408ca2c9124a8fa5099610d34a8abd47a7c28abf328da54a0a14a34aa51e6493eaf)
(k 0x12947a3e40aa44792a3b9725496a0aa7d2548f5887d2d4dd2f4fe9f0654f814d2f1f1f57e5d9e66790e0fa36afc7547abc528868aab142d2a369023184292acf07f2c9ba3e8e947ac53e509cc0ae8129473284e32252e5893e5e9761291cd2ab127c092875898cfec5))))
(b 97
(b 114
(b 91
(k 0x2cca4e6772842d414cb027ba4d225a1a6da8a6ea961674fc86f108d4b1a98aa0a6ea964f42caa8f)
(k 0xb7a3cb5284414ab449168399f1f1dc7311ea28e61cc112ef38ec683a3e6394a1b0b0ea448f24290e4091610139d12632049522c8e5088cd350147437b9c814351ee931431838ba4b121481055778de40a24164e6951d9053b94227e435bd1f42cc5239fc46cfe1ceb11250b434859fd573991662952a7))
(b 110
(k 0x2028910c794540555cd951f1e5d211b65ca60a7f216519d2559368f8179551f4349b3192911f659e44a47623e3310d36258e63185e6e954feb100665d2a9fd5674a2e549363ca9c1e47f92a3e8c83d64a734d54a03fc64eb29205312e60228d4d4a51f415172be3acf)
(b 112
(k 0x18c47cf254a0a41542489fd0b14b21956a7047218e9319ca890475598a378578867d25c911fc95154c64151f10ca71a46f18ce945ac43f82bdd66322cfa2d92a3a4ee4494ecf)
(k 0x82a241fd169495e07d2198c7f0d23ea2d521967d1cca71a48f3c818d53815851d484549d28dd0d0515682a8a868c647ca4aab10731fcc92448b538205364790ca309b82a2a7306a399422c947170898d9422931b42d1f2902e90d1f29c765091e8b58b1c18cfe8594e115278c682916654987f1e52906f548e23e9364388fca4fe6503fc7d4649a0562c5))))
(b 146
(b 114
(k 0x21c21d524a9228f90d62ac4932841cc69415262498a458ea3e9051f4871fc8f0754a9ce7319562a723a469626d8ea234910912990e7d26a8f24ca78685f284891fc9329dceab)
(b 116
(k 0x1cc87245ce164914685c4cfa6916e71251d1758e8f30540a9c4150d534ba92a3aa48a2c35354a51d1549121d4940aa44754d24d17548e63f8535030d29b25525313c848a630d4951d41c494e68ec444b63a87a72a2a0e929bf0545ac4174970e68b1fd4d679224082ba2c8f24c771fc8754939444c50a6d16a298ab30d37c39c94f2a5)
(k 0x154414aa43a8c932ad1702acb54e79a2c294ca1a51d73a9282a2e27f0d415172850224ca31fc439027926ca1107828ae39c818fa2d62c533c98a0a538d23a92a739020d2ab0551e4432c9561bd168d13f39d0523a055222ea923c91204536a2479e4b7b0674a2e8394e20b2d58e3e8b58894a24691851722e47aa485136399e54abb)))
(b 90
(b 116
(k 0x1728b204972950b08147d16bb2d48f0ea0a614d731f0e55b51c7532cc65291e438b617abc10e529023aa2ca60f287144750f281124cb2d4e6a70e78f8ea468c68688f89c092278f98c731fc18e3e368fe4a9bd6216d8f8fe86aa479029b2e3e74a1ab540a6c2895e3147354531589d65094a2bd1205745ac4752962214a6531462a0457029a6dce31b2d5293)
(b 156
(k 0x88bbd292bcbb2224650b4451f5d95e8688b62ac41d47f558f26291257ae4cb)
(b 151
(k 0x77aacb92c454902589731b464931614c6caa8a8a1725eaac51aecb126c938cd5d0d045aed5264a42242ab5c92665cb4588a6519ce458c628d725e9260a93f8a71b18e632e5172f4a322c9352d571f)
(k 0x514e75343fc1c43e028daa2a2877204751fc73ab8ef1cca54c60ea73b50d0534d916519266291b0ab319366294649d346069aa0927446722a6ab2ec9b316a30d063459360a98d97c895592665cb5631f16a5d84794cdd225295598a129399fca95385597aaf0f954b14a132d270b))))
(b 153
(k 0x434f32528f8459c43b2d572b12249331c829628f9265481d5627f0eb1f08451552935fa6cbd021d4639a36c95890223f1b234a91523e91a259428b16d7249843926a91f51b1fd7a4d8528cc811d4589054083692996468965285097481438ea8b0b1458a243a0a409ce4a9cc8eaf6a2a4e444cf2a6964da4d7ea7)
(b 76
(b 174
(k 0x64a94a31e4a108b2bcfa5394a50ae496a1a504af5554d4544b72b51a78bf31e4e26d371254b516bf24f0d5370221aab11f8697e8b28c17e89545169bacac429d1a5295e4161a5f8bf1dd36b515549d565a9424985f9f54ebd)
(b 181
(k 0x9c92534592e499d6659928d96aaf162729264496aa72840e28b5894a4990a409762a25346d7a4a85eba52946cbb4494210c635aaac2da8d5d9125884a4aa815a942a317e102472fd627292a759de55996508154fe518863ca04a72bd6a9b)
(k 0x7998eb12f47786fac4ef17ebda8a24514c71756250853a4d0d2c4a15e9df0508b28d76529365f9265e91b26c9357b3c42d5e16a7f22c8d5394a08182ac44150292a2ab52253707)))
(b 167
(k 0x5fc148725211f2b902a9294a157d16adac4f342c22e3e4a8e68594abb054c65055fa5c22c538f90ead85e85abc5a9de8f9962184ddde82a627f252a0a9a1fc7d629b1022c48d2fd5f1029b21a166281e5628b0968d1a42fc668106625ae45face5e95279a1ca62fd29145050476cebf82a6e81040c157e8da1ce6a7)
(b 174
(b 95
k0
(b 55
(k 0x14ebf32469434b53bc1fca15e95e5a8b55f8b51dc8b53a342fd4e648eea507f5194a4b94255a16434bf46d4eb902ae1682c351b4dd925f851abc7d1e4890c69714e519427f5c8435f3a95bd7b11f29e0d533c516b1)
(k 0x105284ab224bd0195cec55495657992933bc54a3e44a168a99e799265095e19eaf5fa34b504baa4467168b3957e5d9925aa9492b0252a42565e6a88296fb515061a9887cd2d712f63a18c9713f54a4ca31cc7f9690d4b51d33ca51719694e8ed1c5fc54475ce8ac7c2fd265d63e77a6286bcd16b1)))
(k 0x8d2ecc5204a50fea70bf5798a2b97a379964094a17e810ed4b314cb1768d58ca553a2c22c635d9025a94a21a8eb24e708b3f8ae40b14b558a8c1ce792bca62fa9632d7a648c651818c2d45ac4414ca2f94ea9204a162a4c1172d2251d58831ac4a95d90a0e28b204a12a51b6382e9fc81214cb5a853a2c58cbe3e8fe9346d7aab))))))))),
(b 136
(b 147
(k 0xaf11d83a22849fa86a1eb1083c750971afccb0797795e53946b50c654a0e8496a62831bcd5e1fab52a4bf51b0c10d58a3254bf56a67a72619deb9)
(b 102
(k 0x4ad86e73f4eb2b62893288bec18e326785d9463cad4f9485727389cc85315251912b57976518c72961c048ca469c8a33acdb94a16909c67cc1c95a5285a0e256f93b4b722d078a82e677530a12fd372b22dce0389433b76ae5074a546094bad2141ecf0b28c58ddac1ab2b885957a72718b1966532b145a4a72909114a5537592944539404ed95ced7705)
(b 112
(k 0x4eca341cf942cb124482a32959d68e96283afc519629ca324888ca5caf1e4912c4a7344465e6838f282a8d6b0d)
(k 0x61caca72dca30a3a5852e232b3456a8b42c5d962a58bb51850adc9b29c4ba9292a96b14145293282a56424b133cc6bb0ef91a122ecb52865259a0aa34084a5e6c34248342c2ccb74250265bbd2b070a598b29444bb2cdde04a4c70541c952050b5da649d284b32dd9e8697e33c3be2248cef416527908cabd1a77966bb10231a8d6aeb))))
(b 124
(b 105
(k 0x43ea7053bd1548c3ee464d99a1fe7539c12f055496a50afc3ed055f9922c99a50ac49d29cac58ae6a5877a0ab1a1e5310561a6e561fe648ce7e1930d2fca98387fd2ca126c9d29c6b48db30b20a5c82767f0d649420ffa993ca72755224ec96ca0c0f29d778c9434ef58a2a5f845ac47526cfd1227da464b97287afdfee5)
(k 0x2c42d5625fb946b254a122c9d4ec832cd0509d3fd0520cd15483fbbc5f8eaff2a56a4a966102ff2550941c1e5f679a321d5de6fb950558a6c509524a56a5f9ce4592a0a95cc14df3bc7f3648b588a9107859a2b120c54a0e6c905458feb57fa9c3fe1a2a4c93bea6152831ac234ecd19fa0a12946bbcff0ff5392a4ea129fd6d0521a82c2e0eb7))
(b 118
(b 166
(b 187
(k 0x2a41cf2931552508866c8c69b2d4b92e61d839d2e98a2a58a1ea919ab6af274cd1078792e768fe2853668a5266a8ca09e685a229783fae6760cf3eaa5f217ea99499a0faa91b4614b4cf52501214f31d4893355ebb)
(k 0x5dc2c28b355ccecff3e454825aff57e6cc5876970b92a692bb376160f364d258b3367767051953359d8519e73b64a1a7fd4c33e52579062a49d4a454abcc585c1c26d09316af14957ac63fa12bb27616d9))
(b 160
(k 0x2b2a3c1d36e552c7fa1a8ca02202cf94a8d094ec2e4bfa5a770f05354972f9054ac4b90aa631e4432657612e6329471a52218c6a9364e5265362c4cf2fc5fae4405027297f295182c4caa92e489111549febf334e53cd5f2b021a9772a6c9539d625c8b8ae52942442572e54ed46d1)
(b 148
(k 0x95a6e425f9a3114b53538ca143c24622b91f26782059f214c49d05d8fecf2865729549bf013bcf32025ca96689de222f9254c53be5651c342856e5793a77b6487a96419467c85098ab125ca36895e0bf54aeca117e50a8c102b1c192948575285529b0ca6797244abe56ff)
(k 0x294f2bb172af3fcc713542d0972891abd925b8256754dac52a9d03c93546429fe4695e0a33fbcd72949366c818e5285a74ff13b0944441d0d518dd4da565c95ef372ad43fe96519fa94a02859ca6292e10b7298d36d1))))
(b 112
(b 154
(b 137
(k 0x296cf3cc101679e656a739483a22202f33c9d682a8c919caaf146a596a7284aa9c85225a283a0b09)
(k 0xb71f6848ea5b96279a0aa320e84916318b5729f69da0a10791a22cf42d05216519ca82c268a7f2bc3fdd67da0a9d9a2072d352d839f67e9a282b3c4a96a82c468a0fba5a0e72a02eb1e72b13b5195e41c1451b46a68d09cbcca73c83cc249175932146ff2446320d0b296519caf35a8632bc8b28e0a12257966519e64aac479966a7958a59caa320c8d254992dda30d))
(b 160
(b 162
(k 0x20cb1314972dc29906af075d2ce55194f372a212e888f351588a36aa5b0d0444926a99ea8caca61e5ca44922414829d679424915188b68afc3ac8347696ad8c67c8147835fa2d4d1f4af25c890eb45a9ced3165613975afd514b51d535caa9)
(b 122
(k 0x1e662a72bc2347f5395e4bac446a969d83cac51d33e56bb0f284a3a4151d679a27596614e58994f333c3fbaca6a1ad141622a3)
(k 0x95c451928d1d051bccb3959a2296a3394117395f99a9fa1a4fe3217f0f1950da8cac0f2bf4594ed188ac42f9f22332b8e8f29d9da15f2b1e53b09dcfd53198894b4ecd984b541d6af88880c443b60a84a0281b4895c14af4ecf9244d1ac9ca444813e50534562051afe7f1d414f9394116535f9b32b34632cf)))
(k 0x4ad1d033657115894e8cbe481284d13aced4042765320d0b29df23ad2b29e0268946cf045b45522850f2ec638594622ca92b275d4d192c5219d8a3354a129c7f474852bc22d1acf0595d9468eaa657050a99f916ada9641a6e518a5a0c63054bb5165b92251b46a62bcb124495314a329cd1224a107c94d7657aa656ff)))
(b 148
(b 106
(k 0x88ced0542c15e62a52fb88a3271a1621f115152133cdf4a4c7829db2b2dc11705549dea5862c14af3bd4b31ccd959470d176a5a565f98e519a2769de224a12fd2b14c9b344c728e0ad90c66c95e5185bc3e964598a52cc722d212fc2a7935dd164da529fa16c5688a331ca726ccd08ea9a4222e224483b57aec548bb43c63345164da4657b1656ff)
(k 0x4a4bb12982a965db652b22c954450d31cc52fce333c4acfb71895c058a5b894ab6b74ecc522cbf344315764d95f2b28e0aa91d65181d6d95ba0e96639f25f8a5b64a92bcbf33cc731616458a9414c5224cf31ca32bca70549e58a579394054b67afe56ff))
(k 0x49426d8e7fa1ae50dd94c2c1e631c1d4692a17474ed0919212b0b1e694b960e8a9b227f0b3961a7ea129d07fa0e3a9fd0d51894993073fe160c6a33fc31a6c8b424991d4af29dcab50acbce1a839b209d46b24ff36481254839466295e63adcac0ce9b29d1142c977289b4b5297f86722c952649d12ab728c9786b44948435768b958da68a1285a7613b799fcff4244ea130d6485dcadb305))))))⟩,
⟨(b 162
(b 166
(b 187
(k 0x126fb3e8be53ae4c10b9485f64faf4a505d4f90a6da4266ad40f9429fe42c30fe549724587f16c7321c154fa3a974c31bd3ea102aa3c93649723e94211b579731f29c8f24ca14580473692d728b4a4bd2a41c5164dabc7325d3eb1)
(b 179
(b 181
(k 0xb52e4bd284c907f9495e58b642127f58952468fa42868a1c8357a7c2857254830a9d6a0dab53cd2117ca10c26f87a2a9f5628b)
(k 0x1d48d2a4b72944f99ab513e96a844b5163f8e686ac420d526c93e1b27f27d42c3142969712d52d4f99a485867d96f370b15b8b72bc9f21496a2eee1635f5a5194dc285623ad241164b5894a54bec50a1290b0caa27cb530cc12a4b94b8c3484b12f44591e43906af36db343))
(k 0x49c4597a6cc7d67424b714293a9e31a1ebda2e45cc32a4a126d333f51fa1a4c879414850945d598f8fb59d2727d334b4fd5dc872e28ba12bbad67e896abcfda9c7e86d112d9ba0690a4e106af4cc1fd3341a7cb959e3e7e8c61b32147d633e45663f333f5278bd6c13f2996a3290a1e2cf3343d274369e8b84b52194a7e3f0b)))
(b 172
(b 106
(b 110
(k 0xb24b84746c494f9fa5b99a711949b23c12757a7caa398fe3091e5b9f42bce552cd14f884ab52e2b42caa2848a8966371f459fa6d17231a1622c7d23d1b728e691)
(k 0x5241cc874a91e49adc12e632d26254bec1a51e488fa4990e39b0c45e82729b63ea069f09322ce248830bf4cd4a8e64d857984912a48b1551e1a4c34a5033ed3c729e6998a8b6e2a81cdc49ca9349863e838aa4fb216a89a42a269309227da0c7c2c87dd44ad34a5a15127ce31f244cd5484f9f46d2449523d872b))
(k 0x8dc7c590fb47c8d094d3514b4394a4fd123313dc244b7348fabd071669721598f9fa836891f534fd2f41c52641ca40c247418c64f8f64691eaf5baa4328933e90e269364795a6892a049abeb2a92562a245e6c3292394f38f8b28a93e23f1b3f54e6189f2347d12e548e25e8c236c7c8b6881995e910fa9f23d095b99ab5))
(k 0x7995a5292a3ea07214c44a47d90a62bd12b1249b40e42a09b29b8b2154f31c459544d94dd479880d321a98b31b4dc9b8fa5249ac40fee552d62428c284a2a4996e8188fb65032547d0913e95a4aa131b68b0c54c20e2e8dc7c5d27c8f5b88dabd1530c9311b438fe4593e49c7d62a9)))
(b 166
(b 106
(b 137
(k 0x12930c932529d3446d1868fa26499423ab7c2849f3ecb98d8c649bccbd)
(b 187
(k 0x1e6552746d47c8b36d0d37c4c4aa5997a8e93a6d87d6fa7c4f843be45525d291ec7f22c8f7d9bea9)
(k 0x45d0df71b0af79847cdb1b2844984a521b57a9f24c9d0937d9868faa42366322d29125e64e96654879bdd1b505292a4b34751fa4847cf39493a7ca828ec6ea6c91098d96ead952a99726199a1ba3f91f0b1cd03159849b63ea168ec6d3f0d1161f64f9548b688e61990e998485f69ba625559e367ca3e858932e49f274bd37c49aa6b717)))
(k 0x2848927c22642bd434d92d4b305e9fdf65b9a250aa4b911222e830ff2b24d1944cd154a124594215e20aa4a122d092741556e3693ac91f68daf66287))
(b 160
(b 106
(b 158
(k 0x1c5a294b240fa9368a1a4fa1203dc74aa30b4515505ca94acc4491e8aa527e93e45af411ee52f62a81a8245d1352c8ba4e52a9)
(k 0xb28f08d92d7294a2424d12a909f2a952369fa7c8fa0aa891fca722c459f4d18fc842b612948e23e9366c894bccbd2bd3e4a88fb948f44cfd2549354b0c2e3094749930cda2e31b40de6024d0e37090a1c248b2be36f33651d90a1a988729c4fd4c5523082871b84a246124d514c4992cc1ed2a1271336cfd154e5388fe0aa8f24c8932aa652c9))
(b 114
(k 0x1ee9324426d4e3fa24a927c242a726d8238a1a458fd54c54089729d65cd9646818396334311331435fa13f3951254c65218f84b124f727d21112a922e520b9ac9ee59126a922e2a87)
(k 0x4550e93085439528a890a1b197992a254fd4344aaa4f34249318652c3264599522bd21424ad2cc930fea94ae5230d21474b3056b0c48913214e67ef33dd312a4610e27998630a125287e926c34889354ca50e0b76195230ca51d4252ac9)))
(b 172
(k 0x94a0684b25152f459bdcf310616e8ac857a98a52799294249f952fd030c8d1b45d6ef70594e8d2a686948bcd921224e9caf3364a961a1c13f849852936d0364a54949fa8ea121867ea5a8fb25be7c81718d9fb1f4fc8f2dd6b1907d27592489ca4591ea4c84cd4c4909221fcad26dca4991ec3799411e6a4916ad2a4604fa4991e1f53e2752a3691753552b72f4648d23692a5e8fa54b0c85b35eeb1)
(k 0x192b18cb7cfd4a4225820c368c0cdf4a5925a890b942d52161aaa49a3ea48c36051f24e52c958bccbd2546c98654982649265e84f9b25e952c31e612c935bb250e04a642df1c952b709d84b0d154a82752647b249507b1cc8764adc671d4a936421a36258c61f49d1b4a96889488dca39a7ccd0978493e8b93a4a9b213a3eb24e5256524a5525eb0d62f7))))),
(b 106
(b 158
(k 0x6d4249511e5993e84847adcb34ac5cf322c0859ec931a8ba389974d5489f799fa459661f31324c953f4b527c8b888cb254612d48122e130d)
(b 174
(k 0x9ba07173cd2b22c2be3a719faa914b44caf1f5213f51b7da06236fb24d1740cf9424fd4a88d9f695abd034f8a5a267eaecd124cf945c340fa6d2a43f9524aaecb313946e1ab19fa9faf5f65a836c6c95116a79fa9fa6ebb44de6e508da2d6a40d2d3e9125992a4fc6a67eb796eac9167ec348909f244fa244fe43823f61318e22aad53145c6d2d79952b9)
(b 146
(k 0x8dc35ca8e9fabd17a45c0c9505ebed3e408bd72917093e41b72b434b78e9ca4a9662571d7c91d36c952cdf6a9)
(k 0x4ab2c1f5530d19509236f340ca109f0631f61a4d8aa4488e9f46d22552fb1957a4a96a1b4950fe9fa267e942e579c84b917a2968da7c8b3961294922599527c84849f45886cc52146dca61af4869964492659aa5f605590c248b27eb2871049318e31b8f99ab90555693e488424fe48c6d29434fd2858647b95e719))))
(b 113
(b 114
(k 0xfd20d4b23505088bedb682cac2352b809c642895d4c834451d8288bd2c90c6d130af4d90a408b2478ae3fcadf6a91014450d95a327e91b4ae0a46890cac8344c9090a6dc6cfd7db048f885cfd018ca6e9491f42e0a81a5608e966427d2342aa24814149923a82a15f6eb096c8e9e7ea869ba2671a1207d4d90e46a1a5bcc7231192bab69594f1714f1312b9094e60d1353d378cc6df6e5)
(b 102
(k 0xfb290f695a27110e290becdb3acfd0af8690a38a2e3ed029aa52f7111474c29aa2e11195a2ce222d17408fb16d2b10695abc8fa56b4902db94c1412b9aa960a45cfb4ad0b414eb429ca42d033f61a8e8a5c7d3339442a232b44e031928a22caf82a962271936c7b03f21a6689cae067288bd2c6d90aa6cac2062e89b95f645c6328d1d44c466870b395fae3)
(k 0x79a2c952748508b869ca4283da2cc184a525694a42d2b434953953ae32e47588b4661a9ba2e819ee1841171930ae4f7204e584a520e31911936c448d222eb2b40633ac65392050545ae411b2911b95a1a9bc6622e52dde6b506228c21547094ad7257a524e9130e64c92b094a52b2e4831849b0aa4da169aa56851098ca0a7ea1a89a529d6087dc25111298da6e2b2a7c6cfd8ca26f338dcac3)))
(b 92
(k 0x7b24d6ea9061a49123890253d225bb04af22e484f7152fb4256e49a56728ada2a49a4285cad0d3f4f742442491239527e926fb6095ee3284b90f95483daa49126a857b87b214495c49d4bc554c4a14a4b9848ac9022d155311ca959272912b88a44a179854c44fd4844915493214f3222910e24886279a1249ca5f6c3)
(b 99
(b 118
(k 0x10d2369ba5689bcce34a422612948c6fb404079a249b093693a488812447142a7c232552bde6232814c45521612b90857da0a809424886294849c4c405ca83214aaa9)
(k 0x1173890642aa4990a138cf70e271a0a2f90650c5d52b7424af22ceb015d1733204a141ae4e50368aa229323a8e30d4596e464af4f90211982c4cb736d5272827f0d8fa06f3404a90a94f9e640c14369523e93e0da9f1bc5f15d173892e04c49a8b86bcd034051748c4572b5))
(b 85
(b 114
(k 0x4708cc8d292c83f67f4f88916eb40d05088c35f682a3223321415a28b844bed01414f9498fd4fc934843b284db41aa4344334861a2294f828a58ec8b45e32b90206b93690ca7284574182064257bed058da7c80a2271a6e8aa2684840b0c7d23c8d26c23c8d45cda891118da523e91138964232613691a428e23eaa5f6e5)
(k 0x38c22643669264649338d053450322e835baa48b28422e834c552b93944669a80a128ba0a10d88a063b086809a33f3e49304741c5d52142853cd0d15e830854097286b44911cd3e2367ea1af32530126c2127f449220c28354bedcac3))
(b 183
(k 0x53553013f51d2cc15986a4603110484fa50ca5193f55213e609cb194a612c30c154a12183092cc94aa5f67eb8c38d213ad0d81a3e1c42c2894c5ca1067f26d82618855494ee30a944ac67ea364fa1b193ac1b45972a568693e435d654c4427e814d899418b23182fa6c6327c319fd125682ab04812a4fb217daf4549668ba2684a5229a935c48545c42c2582f7)
(k 0x1658288a44c3122b92852922ce51c6849fa07f2ca367eb050d1378889294a42e57d82e6b2a0a1245c6d2d4850d82af430526579fa5a9425c8389ef438b847a4c9b2d4a19082aaf5ca186fb444b512f5663a5990a2ac1656a9)))))))⟩⟩,
⟨⟨(b 96
(b 92
(b 118
(k 0x792ac6f24c871fac71940cb439f8f63c904194623187a1c8929126a9f88e2c8d696890c9d814b539949543d90e2c8898e46311d2b4fd3349d1e359ca6904790e471ecd2378e6628aa24e6950ce531a524993e7d)
(k 0x69139488f29684a7033f4cc58a57452532d2cd04e302cca5024b44941ce30e3799a441e82a69da0abc29f6526dada969656208737ac48120d7a1a4e91bc571fa7591e39156418de6310744ebeb9ae2b6afa73876e1d3f1a682474b523210eb45d813b56e12335565c6f7))
(b 97
(k 0x2396a7922c731bceb31c870ab238aa3893231847518338c6c363811e6a94a5ec324499739f4049a8b0c811e58e7aa9a1869fc2dce2f4e943a0c48863638723896a4c8ed31d3f3c8898df333b54b51889bb48343a3c39e162a6ed4be268ba0e2f55f5cd133b67e1328330c6f99885b9d1f1a43f495133d6966b)
(b 82
(k 0x4590eb1011c3e8b1cc7b24c6f58823c1d465b84160eed19c592dceb3150e4b9f4791d63c96e718d6830f34bdc6489751a5055463e1e4591fa35a647ec14eb838a6bb)
(b 87
(k 0xa32ec493dcbd00fb2f7689c9f60ea89c61982871249221547134818dda8f1f5273148d1c483a3e468e34114779a528fa5aac8a31be82472cac40ce873a44398c915d8338c6359ce1f4191e11f2f38a641db2958a2a9f90747c6924576b5)
(k 0x14738d2b226ed2a31f41d2d3ac4263e638a0cb5225b97a5a894c1d1353cadc9d4345d2b4b44b4fb1f7298c4c823de6c32f52d13f5598ab17a9465a88713261a8caa9e62c8e25aac5ca6d07eb1d3f45586358f28396ac1)))))
(b 106
(b 92
(b 90
(k 0x23e42a0acced2bc8b56422c92c6ae270c441555627e7d664d552e5623cc33567270ca4769162528f5365657839355419c9c2f3)
(k 0xaad35175c52b4b4e11397d96e968d536987090af478fa5b8e611efb1a5161da8f2dc55c44fd1f695a3e83b555530caaf308b37892328ae264e6409294452f51d2b3b46534c474382a9f6f728288ae27696449264c347af41a5475556e889c620ab21da8f1a5113dcd5384733e855c8423ce2993ddf6b3))
(b 87
(k 0xfd2ec11dfa6898a82964d54b4e918cb9a9689976829ac4fd56848f297a829498e711566394d2f4c719c87468793cc6d414c721c55a0a5a9a3112a8ab21cc60f3afa668fe5cc70afc85e65562295a3e6d424133889655676a1c157a9a18d6749a2958afc160e2234157d2d556672f239f48898e3c9e6719da4892b49d131732465f333d48e12989bece349d33425054b47eafb113d4aa8f)
(k 0xaa7d1c4b521c99212972342d4d5488f24c91a4990e0911daacaf24c873e8d60c70b44d333d51ee511376a4a558426a27d8f8489f48f7a8154faa325d091acd583a04519264b9da16b073b4fb79a5a414992d497848550794bad52d24c6b1052354617ad149a424c96a7d888ab1640a74b88ad522b9)))
(b 111
(k 0xf29f212a52040f2519f5154f94ab508f4f9c643a2a0559c4b54a53e7d20c8f6aacc0ee9f3ac6b4696a408fabd1d61569f3ac2ad06759ee768d687a6982484b5544f74b4ed8a894bac9f3048f7391307752ca5413cdaa912523c8849e6792ad8675830c44e34544855660b1a0e7969e6722c85975ca4f3488759852911e9f38d7a18130a270905555bcc5594a75ca5aa95)
(b 91
(k 0x12ac30da57a64a52125791a5c871a52771f4c514c83529e45c8fa4f946628ee1d2889ce6aa6a7720d4a910d14a91e75a567083f39c91204b94fa0a74932bd1c685a2a76a2e8284fa547d23c4aa7e4c9aa83748445fa8728d151a420d223ea128891e794144a50648b54aab3)
(b 131
(k 0xed5e99424b9294b5054612b5265294f885b9d09529e41a52e3e91a4f825e83458daab25d323c90276b1c265562527198d2a4091a8a96abd)
(b 110
k0
(b 146
(k 0xab1ac8d0651ae520daab1e4bb888a319c8b1e4af235e6079519ac51a0a613047d84a6412ae718e5212b6aca5713c956349864ca12829026081e52b1113309414c130a9420a8d2653e3095e23c6b2bc612652a3eaf41852a55855a55223594a14b133ca0a04a95d0f212ad05408d52544a9ac8f2ed32b3)
(k 0x18e94bad3283094a2d06849666aaac9728cf329445d8eafa5a24299254d594a44c310e47922245463b98245986132b312abd4f89530c4e546598cb57a2691076a8cc697a6646a65e66b)))))))),
(b 98
(b 137
(k 0xc30854181a6aa4b2651f2928f8f281235e6619aca5022e6aa54258e2a830e624193e94af5ce46d1147d094a5e602dd5e669f41c838ea24293294f5317990a56565445095ea5a750aa4585647599c246957cda0d284d64552952d3c906931ce5c8c23c8934751f2e4c336849a3c731dc8347cab30cb92a87b4282b2c3aec254937c84ca45751e4faf4ea1e4df085156670942d17109acc75022bc771e54ab7)
(b 112
(k 0xe22a8eb112068ec2535234e92b2988ea9692d2aa123e8e924e3abd0b71dc6b8188bd651d74926b3)
(b 117
(k 0x106752046f474475268d8ea429660752aa4cb3949c4348d64f9023082aa3c9f5b888c5d292f4eb031027182aa3a815b9667382ac4cb3499321d73b4a45513d94d247945c6d3ab7c0ab2d39d7a6f98e124614bc8b7990a8d)
(b 97
(k 0x1bc770863bc0d1f0cf908234ce2ee941d1b37c9305b1c47599846b3e3e6f9263d416c4f4744b67912acc5dd283081338da3c8868f8e214aeb449662427d5b810dd6b31e4bd3a91c23a511f5ce3490231c471c51b228eb2656617b1741cdf1e4473d4ea18ecf1b51a6b)
(k 0x26ecf46c7137c9ba7a9aa3a07af31d4a5475be3ca043cd116797a3883abcc852cca522dbe23292a0d154d4b33cd2d74bd44993216acf4696e22255564ea075aca144ee3684bcca540a520d70744445c6f749c240a0ca524d160b33aa0e41ca44edfadf2dc5bc0c4850696ba4eeeb)))))
(b 114
(b 97
(k 0x33cea228ca5992612c932ac6f42a3c23503679267705ca14791b59e469264088b9b481434ea83011db237c75035c91a94822b55385731d31d6d329021f6b9424ea4f5314bc5b2bc8da2e89a566f236e130c937383b20c752ac5b47418c1d259a41d9562d91489a128b906818e50a89)
(k 0xfb0d031c3d1e4450720d1f30c93434e346abc812d4459c65b86cc34f52e4c1204ea106618de3ab64228d23a8aac12348121c20d1b1d4de2b8be438836c9d246ae512ab))
(b 82
(k 0x778bd64a344d212149f2ad0d075518b55b9c625d7e20ee30ee7545d3b21444cceb752b7c932e42fcb75296a224bf1dd8e309723a4bf429271d0615a84f9e4994ee5e6385aade42116a32acc189926f3046e3afb3ad07519e64697e5b88b2dc459ea8323c7547c8ba6a8ec1d4a08ec5dd2a53cc8531c79a34991c4f74fb3c99932559f64996e13d8baf6869d4c3519c60c4cf30cc72153f09)
(b 146
(k 0x26634c461ab8ab290a3a63a95092ac1166924caf529328483ca130d599129f03b9c48924d66c1)
(b 74
(b 186
(k 0x7523424e1a73a3a3ca6455224bf093188f2a514a608cf4f95eb3)
(b 210
(k 0x84a7d8685474cf23a9939c1f5ce848ca9a8ea47c9f1bcaf24cab4289f24c311246126e55906378c24995e858eae4b895e2bd6e7c9263c9ea75820d5eb76f8eaa51554f93227cea83a3e1324b0474fb5525a7caf47d095c80ceb78b93e5189e248f2b92bd4ab3)
(k 0xb997c5c8e967113d4df044ae5667e9be224a588cd4eb137aea3a5f8bf9ac24172fd1888bd55833f513154673e4af1d5663c85f8ea315c47924caf294b89265b8eb2f6f852adcbf2bc930869e546449565290d598eab9888992cc167552d62e9f24c51932418f2429267c9165791a5aae59f49)))
(b 66
(k 0x3acb5214c30df49a64890856791288966b9234429125a91a2aa8fbccb34250d4c846abcb34250d2244991a44957112d4fb5cce425d66468af3ac772d4c12cd3329)
(b 58
(k 0x189474992fd092d427c75c4acc494442069f5297e59a3acf09f5296a5f98e1323cd25212d5e6294c72fcf32cd219a9d6132f32ccbf848a5234932ce233911a6196a5f8eb5995e1e6c733cb32fd321218ea0ea4a6acf1dc752dc9311249a423cb649ebad4b29)
(k 0x1262cacc4589223a8323c85126a4916909d6df34a52a504ad7283a92858e85f9dcb95998694a246f97e1d4771a56684912474df2fd0a2cd1d36a6428d7e4c94a1d4bf30dbe2489f2d4b29ea4f89aba516a51b59e1d4c72fc0ae7983857cc6cf4f9d66ca945197e2123b9d4bf63926578756783ba949f3ca665241))))))))⟩,
⟨(b 91
(b 93
(k 0x105434d91026c8c6ff37d093d4b3)
(b 73
(k 0x310b38ba268f9c6c92449d1cc7197e7a8ce489b29b1527f88f2f5ea4eb348b)
(b 43
(k 0x13c3254f1721c7d952649ff2b02ea8e95b3502f50cb459b29d9e27aa8e8b8e61277fa9c7f334739587da12c921da27ccdc4accd44cd93d5470d92fadd094096664822dff7f3647fcad96325a22568b334f5399f34b)
(k 0x1f6d94ac49d2b8cbfd0907f2ebd428cb747847adcce3990f17090a6e7e95865bdce38b99a67823d6ef73352b0cb59a565ebed520bd54a3c5eb445e952cb4ac0beb7bf8c695a05fe21c8696e849a33f29c0d6274789d2f90e2187e278cf172267fcad920655b9fcb300417d7a008ba7f9923391259a3deb23))))
(b 113
(b 67
(k 0x11d3fc892a47b91d3dd0b40d523ca525e88eaa50d82c4cf311b45845c6d0b7f8b52748f64c244e9fe4592a899b222c974b49d38ccd25656ef20a8e847d25fe6f93a23b174149532676fd1213dd5273a06779e684a0a45846d2945a3d092749564857e3b051370b48d1f45cef6c88fa049b23c4b88f7f25753255fecf)
(b 87
(k 0x1ed1d3cd15424fd1fb170fd0509d77a0a0b2691d42721c4b3ccff47c799fe8fa0aef29cac8687cc4df6239ce8b9be799fe0bafb3dd1739c1fbfd9e4480523cff0fb649fef984c6c3ee2e1fe8bcb4fb779e65251732612f1)
(k 0x22e8d886c921ca92547f3643f22e10f17434f3275927fa1608767bece7434f33fd0b6c9de6b4ac9087e199e28491233d2a12b37c851b3c53f3fd520f385a0acf3bc876ca6c23a64aa49589a12789b207e89d3c23f0d649fe96d9c5484cc24ef64cfc25a8fbcd9ed985814c7990922599be690551e5fe6c966ef02a626537d9de7991d3ec757fb3e567b)))
(b 93
(k 0x7b96b092a52b3353f48469284953bccf19a779fa1055a942cd3999e8494654886b34bf484a9147bdab651bf45ab3cc64a83f43f53c6cd1484692d4ef32ccf45bfc19f052858e6597e439ded920a6396a34a42f5)
(b 111
(k 0x7eff4dc8c4f19cf552c4b1cc668154734a93a54d2c549026c87f232f9ea364f53c495239ec1d896119469b8e604ea11e2d928c9523a96318f504dc847e67aa66c9df231ccfd0e61fd2c667f1ea919e211886399b200633b29b249e1f3669645d230cf8d8a691a767ea2685b250d5cc1ff1b9ba5e89a16d925a3c0fe2e318e68d88da8cf10fc9b9187f8e619cfe9608d9cd2a6910564b3cfd18d130fc8e87)
(b 99
(k 0x23cc73bc424870a1a99bd236384157e6f4dcef33c4dd5a37ad516ff047afcde67aa424ab567a0a77b643cc9d346127f80ab3747a1aff3cd5a82837c1513166ef37c1666b37a7e40a3e91c25c61092a98e599e6ef2648720505081194de4394a4d032964ad438d62f9051c4fd1ad2d14d32966d137846c464b5cd1304b6ab172592b31a369fc8c2d2b38ba26798ca6f47b3df6c9)
(b 95
(k 0x21d1631a3e958da08b1fa2a5ac250b285ea4a91c45df6679b25080fcc2478492a778ef4ad2133d0949c0fc8e909431b063339cdff3721a17aff90a2e16af5848fb7794267877bfdb24ac8c23ae3549ea0fb7a952bd908224ce40bfd21508c64a81d5fe71a428b07bb1d16f52d4cd256126c85ebfcd94ecf142ccd255de12acd3ec8b2d4b32a59e6f)
(k 0x849427f91e2f8ce439528587c0fb6ccec7b0f72b3fc458f74b0f90e1f6c954c6b366465306921d4b28427649028692a3d9cc366361e459204b3254a93d8a154c8159d0d45c9539909102284e65e9965aa4f1b3bc32d211d9b27f87fa065a94e56142c92fce74b5cd1633))))))),
⟨(b 156
(b 181
(k 0x44bb4b556d091966b4144a501446968284cc2511414fa09a8f53b0935d8c1727d829232d26228c9d1e6024ca5a5a89d2d612a0a22131b9cb50920ced82a851516aa0956579422ae1296a2a4260ad5)
(k 0x14311434b1355014151508f4c91280a0a5a9427a8245a32d889aa8ccad433a441a122425a9d27d5461ab1a0296a328aa23270954bc8f27d7f5ba9e2c686968d668847c355727d2d99aa611f5b4cd2d3449f95c0ca39eaad8d5284f54c52d41457e8ea5a5b5b90a2a0793ed352d162d51aa90a5a76abf5b4565707))
(b 96
(b 168
(k 0x2dc8e81ccc20cb7456b699a0b173b4095a5adeb7271068ac1c98a2a1da61a1e6a839028696e252c32852b1309f3b4ab1bd4641a2a04532a8a8926422a8507438509150d20cf21d6891a479142c34a822a65053acab2d5771f)
(b 186
(k 0x76a3d5503ae97752acbb4b63e8a9cf012429596e93a662ee5a4f91376895bb63f0508786a66abafea7a5a11eed45cbb21c83a18c0c36564f84aadce727d5730ea5cb62703095c95624b5872ed4b4ce265352d8fa2a0afa54bb35dd41134bba882a8ebe4a9f425506afa4a76a84508fa388831ccb23c8c34acb6b707)
(k 0x41ce544c8aa6296c5c4b5a297a0e9d88abdd0541d1f8bd643b61a45d1f4bd138091f44ce53b60e7a85bc35314b4b31e6074d10d4b4e74c60a8082c5a32112d4ce0a68a7f0d25507819d62033d44c89c152b09596c7ce98bd045cd213b5074b55181851c05134363e7a9ee404f78a9d245d1507d5596e4fa5a44dda41b9c76912a8a3eb19d63896a96aee0b35)))
(b 106
(k 0x1f683994a54b481b9c45d137da0683a543e95647a725aa4e4ac34122969f5564c8d64a9134343b61a908aa1565b033d51ebd08745ca37da06838d633926252fb14b9ca7a99c0d153d51eb311f9faa2b1a6635a5a244932bc8b3d5a25092d07d739e4af2f4bb828898de9692a59dcc899eb4b0d195a0aed4782c954242fb8fa6689a5a9110eb313f8fa265791650a6620a7d969b55711)
(b 111
(b 168
(k 0x10244a2a7923cab2ccb501dc8f28ad5663c8c68297252a8cbd0ab4296a518552ad420fa9f2848924d66d515b50912689d230cd5184899ea62186609a35b3acab4c65223e2a95)
(k 0x51c5cd54544cd4676a2a23cab28ca144e2e9dacd05055ccdce3c9da23e2a40d2abd055b9d124a9023e851956550eb4490655a947d1132ad86989126aa2a7ba54296c13ae0680b9d2244ca3254fb205152ad01434f759ca4519125e92255a2a26703285173d5ce1d655ca53d3d51f4552b11))
(b 131
(k 0x4858676af48b25499438f30313f909f68ca2a80a4e8fa1a82ca4112bd558ab4c8ab2bd2a12b4d3d53d4144ccf2e75096b11044d128aa7caf24cf24790e5597a0f242a1ca549c226cb3ccc542072bd454612252b09)
(k 0x1034a4455cf112266594a9ea2f09113849661ac83489aa212a1294833b4a34a48582a96930a8a65212254d455f640421d1286a2a8992a35a4421e7e8fa428ca1a5d9aa89a2a93ace529aa0a13ea12acfb2ccb52ec7d9562ad3b41c5c3ad064993e55946618f25ac7e12e9)))))),
(b 173
(b 111
(k 0x7d6295d131413e95e338e63fdad7b58c2989e6c8f6218ce398fe8f3c49b09e3989b954d926cce14cfea1)
(b 119
(k 0x910da278f2488bf1ac7128516d110c3e8b27311635a5a3e90d2fc651ad865687b97ebd274a91e48d44c5497e46a2c22f0691a8e06f5122ed6bbac71f2c95c0ab0d1943918cdf4b5631228d2c848a347137cd64d89115c6544c455fe59a0a7ca12d14457e2053737c9d26d4267)
(k 0x79b24a91c48d1ac52e22bf0b25f8ce4898688844586549f6bf324be650c97d986898ce8f2740ff33b457e7d8fa47b02568338be47c448160473619429b)))
(b 93
(k 0x179941a2894fb0c5317ccf2cc27c591cc534b4fd3886193e7c911329f677abc571cc8d35942c90be35a7e3fd052269fa3b113dccabf)
(b 73
(b 131
(k 0x2acb5fe44e228ea1259c34910f28c8911e6228e96661a0a84afc3ec918ba66f70889e51d2ca1261922278e7370955e899afcce9d93a222bf4883cc44ff425869b0fa26f095050512b4da1b11324f245a3a4e96667899c25114753b02ceae488d4d647a828ac5dee9f)
(k 0x459ac154e27c8d6828fa2f895a546b45b14172333c9522f84adaca917e3a89b344acc34455e488424a68aabc7f2444555f2b1524f98a2fc76d6152f74441ad52909aaf936626652849b116869863e9227d9ee2125e9b59a4f83357a4f8cd367305f27d924a916509369d14b2f94b4752b3e6266ca6e4d9428f))
(b 183
(b 96
(k 0x25629c4c8f4fc6726c40b163191a4d97c316126f9aa739666689ed8d1d44dee4f91f4761a0b)
(b 89
(k 0x40aa48495e5e98444d6e2bcc62b8be5502b9f8a61b8ae7919c164c3579663c8fe07940af4455ee7daa59a44c575b93e1bea12cc792f4ce0b)
(k 0x552f48d4249f19cb70e233a122f8fa0a9388fe3ee043897e3edad7a358cc22b3f2bdfe89857e5c4de9a9d95f3f44e22152ff484628ce9d95a4f8b766bdca695e0ceb74eca95fd2b28246a56af9fc463a6528447dfe9e91f7d8fb8482b9fe9f90d3f8cca1066308fea091a779be5997e8e3fc7ba127fa82b72cc3396617d333c4531f485a6c66bd8e8242e7a6c2cfb44e5681)))
(b 43
(b 203
(k 0x3dc86a2e8fbfd3b3ecf337c13f0b45d09628ce7d87fc5cf366861b7ccd3dd371fc9f39ce4af08ba05fe0dabf88a5e799b26fa272b0fb6c8ce548d612b88afcc93284b61a54a6eff3ec44e5a8ba6e7da7e54c4521628fef9086c5ca97f9ce779ee0e33717c673dca988a5e3dcbf84827954b319c911cd3ed1)
(k 0x43c76d73316e32d1c2d6c5a19094e58151c7fc748b9995c19c476128ba1acd4b46b27e664d9cc19b154752d55dfe0e71722d6b4ee0a18a73196232b17a17f5715b7da229695c911113c99e8299d8a9dbe43e5f6889362564f1ac734fa76d1))
(k 0xe6ff43427e728fc244384459b2b3f91147862c54f34cd1d398d73f19c1fec64e882add1e95a2213682c24ff4ad1d1fd1139a8451d6b4ad11414f162a2c15e3e4d81f4ae459e49d19e732e53ed1))))))⟩⟩⟩⟩⟩

private theorem closedAll : ClosedState 279 (0x20008300000000000000000000000000000000, 0x40000000000000000000000000000000400c0000000000000000000000000000000000) :=
(b 115
(b 162
(b 151
worker1.1.1.2.1
(b 166
worker0.1.2.2.2
(b 157
worker1.2.2.2.1
(b 148
worker0.2.1.2.1
worker1.2.1.1.1))))
(b 154
(b 137
worker3.2.2.2.2.1
(b 172
worker3.2.2.1.1
worker0.1.1.2.2))
(b 166
(b 106
worker0.2.2.2.2.1
(b 134
worker3.2.2.1.2
worker3.1.2.2.2))
(b 158
worker1.1.2.1.1
(b 146
worker2.2.1.2.1
(b 134
worker0.2.2.1.2
(b 126
worker2.2.1.2.2
worker0.1.2.1.1)))))))
(b 133
(b 162
(b 187
worker3.2.1.1.1
(b 179
worker3.1.2.2.1
(b 171
worker0.2.2.1.1
worker3.1.2.1.2)))
(b 122
worker1.1.1.1.1
(b 102
worker0.1.1.1.2
(b 112
worker1.2.2.2.2.2
(b 152
worker2.2.2.2.2.1
(b 147
worker1.2.2.1.1
(b 157
worker1.2.2.2.2.1
(b 97
worker1.1.2.2.2
worker1.2.1.2.1))))))))
(b 145
(b 97
(b 171
worker0.2.2.2.2.2
(b 131
worker2.2.2.2.2.2
worker1.1.1.1.2))
(b 117
worker1.2.1.2.2
(b 112
worker0.2.1.2.2
worker3.1.1.1.2)))
(b 151
(b 103
(b 162
worker2.1.1.1.2
(b 154
worker1.2.2.1.2
worker2.1.1.1.1))
(b 97
(b 112
worker2.2.2.1.2
(b 118
worker1.2.1.1.2
worker0.1.2.1.2))
(b 112
worker1.1.2.1.2
(b 118
worker2.1.2.2.1
(b 106
worker3.2.2.2.1
worker2.1.1.2.2)))))
(b 157
(b 103
worker0.1.1.2.1
(b 106
(b 91
worker3.2.2.2.2.2
worker1.1.1.2.2)
(b 118
worker3.1.1.2.2
worker3.1.1.1.1)))
(b 103
(b 154
(b 187
worker0.2.2.2.1
worker3.1.1.2.1)
(b 148
(b 187
worker2.2.2.2.1
worker1.1.2.2.1)
(b 136
worker3.2.1.2.2
(b 124
worker3.2.1.2.1
worker3.1.2.1.1))))
(b 97
(b 148
(b 187
worker0.2.1.1.2
worker2.2.1.1.2)
(b 136
worker2.2.1.1.1
(b 124
worker2.1.2.1.1
(b 154
worker2.1.2.1.2
worker0.1.2.2.1))))
(b 91
(b 175
worker2.2.2.1.1
(b 187
worker2.1.2.2.2
worker0.2.1.1.1))
(b 175
worker2.1.1.2.1
(b 85
worker0.1.1.1.1
worker3.2.1.1.2))))))))))

theorem result : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  exact close_prescribed hq (not_goal ha) closedAll

end OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1.H1 :=
  OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1.result

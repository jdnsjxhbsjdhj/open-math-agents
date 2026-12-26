import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1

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

private def cellTable : Nat := 0x8ac52271288c421f0d8642e15098441e0d058240e0501803fdfcfd7e3edf4f97c3ddecf57a3cde4f1783bddced763add4e97439dcce57238dc4e17037dbcdd6e36db4d96c35dacd56a34da4d16833d9ccd6632d94c96431d8cc56230d84c1602fd7cbd5e2ed74b95c2dd6cb55a2cd64b1582bd5cad562a950a75329548a351285409f4f27134994c24d2290472351887432150883411fcfc7d3e1ecf4783b9d8ea74391c4e06f371acd4693419ccc653218cc4613017cbc5d2e16cb4592c15cac552a14ca4512813c9c4d2612c94492411c8c452210c8441200fc7c3d1e0ec74391c0dc6c351a0cc6431180bc5c2d160ac54291409c4c251208c44211007c3c1d0e06c34190c05c2c150a04c24110803c1c0d0602c1409038180a04018080200

private def rejectFast (code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect cellTable 36 code s
  let g := width z.size
  trail [3, 2, 2, 2, 5] g (active g z.size) (clipped g z.red z.blue)

private lemma rejectFast_sound {code : Nat} {s : Nat × Nat}
    (hchk : rejectFast code s = true) : ClosedState 279 s := by
  intro c hn fr fb
  let z := collect cellTable 36 code s
  obtain ⟨_, j, hj, hfr, hfb⟩ :=
    collect_cover cellTable (by decide : 279 ≤ 279) 36 code s fr fb
  change j < z.size at hj
  have hj' : j < 2 ^ width z.size := lt_of_lt_of_le hj (width_ge _)
  exact trail_sound hn [3, 2, 2, 2, 5] _ _ _ j hj' (clip_sound hfr hfb) (active_bit hj' hj) hchk

private theorem k (code : Nat) {s : Nat × Nat}
    (hok : rejectFast code s = true := by decide +kernel) : ClosedState 279 s :=
  rejectFast_sound hok

private theorem k0 {s : Nat × Nat}
    (hok : rejectFast 0 s = true := by decide +kernel) : ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker0 : (((((ClosedState 279 (0x1060800280000000000000000000000000000000, 0x40000000000000000000000020004200020c2102000000000000000000000000000000) ∧
ClosedState 279 (0x608002c0000000000000000000000000000000, 0x40000000000000000000000020004210020c2102000000000000000000000000000000)) ∧
(ClosedState 279 (0x1062800200000000000000000000000000000000, 0x40000000000000000000000000000000000c0103100000000000000000000000000000) ∧
(ClosedState 279 (0x60c00200000000080000000000000000000000, 0x40000000000000000000000000000000020c2182000082000000000000000000000000) ∧
ClosedState 279 (0x80060c00200000000000000000000000000000000, 0x40000000000000000000000000000000020c2182000082082000000000000000000000)))) ∧
((ClosedState 279 (0x20060802200000000000000000000000000000000, 0x40000000000000000000000000000000020c0102008000000000000000000000000000) ∧
ClosedState 279 (0x20000060800202000000000000000000000000000000, 0x40000000000000000000080800808800000c0100000000000000000000000000000000)) ∧
(ClosedState 279 (0x80060800202000000000000000000000000000000, 0x40000000000000000000000000000400000c4181000000000000000000000000000000) ∧
(ClosedState 279 (0x100000062800200000000000000000000000000000000, 0x40000000000000000000000000004010000c0942100000000000000000000000000000) ∧
ClosedState 279 (0x400060800280100000000000000000000000000000, 0x40000000000000000000000020000000020c2102000002200000000000000000000000))))) ∧
(((ClosedState 279 (0x1060802200000000000000000000000000000000, 0x40000000000000000000000000000200020c0102008000000000000000000000000000) ∧
ClosedState 279 (0x400060802200000000000000000000000000000000, 0x40000000000000000000000000000210020c0142008000000000000000000000000000)) ∧
(ClosedState 279 (0x60c00200000002000000000000000000000000, 0x40000000000000000000000020000000020c2182000080000000000000000000000000) ∧
(ClosedState 279 (0x62800200100000000000000000000000000000, 0x40000000000000000000000000000000000c010200080a080000000000000000000000) ∧
ClosedState 279 (0x60802200008000000000000000000000000000, 0x40000000000000000000000000000800020c0102000000000000000000000000000000)))) ∧
((ClosedState 279 (0x8000000060800202000000000000000000000000000000, 0x40000000000000000000000020a08800000c0100000000000000000000000000000000) ∧
ClosedState 279 (0x400060800280000000000000000000000000000000, 0x40000000000000000000000020000000020c2112110000000000000000000000000000)) ∧
(ClosedState 279 (0x62800200008000000000000000000000000000, 0x40000000000000000000000001004010000c0942100000000000000000000000000000) ∧
(ClosedState 279 (0x62800a00000000000000000000000000000000, 0x40000000000000000000000000004010000c0142100000000000000000000000000000) ∧
ClosedState 279 (0x60802240000000000000000000000000000000, 0x40000000000000000000000000000210020c0102008000000000000000000000000000)))))) ∧
((((ClosedState 279 (0x62800200000000000000000000000000000000, 0x40000000000000000000000001004010000c0942108400000000000000000000000000) ∧
ClosedState 279 (0x60800202000000000000000000000000000000, 0x400000000000000000000000a0a08880000c0100000000000000000000000000000000)) ∧
(ClosedState 279 (0x80000060800202000000000000000000000000000000, 0x40000000000000000000000000000800080c0900000800080000000000000000000000) ∧
(ClosedState 279 (0x80006080020a000000000000000000000000000000, 0x40000000000000000000000000800800000c0100000000000000000000000000000000) ∧
ClosedState 279 (0x62800200100800000000000000000000000000, 0x40000000000000000000000000000000000c0102000002080000000000000000000000)))) ∧
((ClosedState 279 (0x2000000060800280000000000000000000000000000000, 0x40000000000000000000000000000000020c2102174800000000000000000000000000) ∧
ClosedState 279 (0x100000060802200000000000000000000000000000000, 0x40000000000000000000000000004210020c0142008000000000000000000000000000)) ∧
(ClosedState 279 (0x2000000060800280000800000000000000000000000000, 0x40000000000000000000000000000000020c2102124000000000000000000000000000) ∧
(ClosedState 279 (0x2000000060800280004020000000000000000000000000, 0x40000000000000000000000000000000020c2102000000800000000000000000000000) ∧
ClosedState 279 (0x2000400060800280100000000000000000000000000000, 0x40000000000000000000000000000000020c2102004000000000000000000000000000))))) ∧
(((ClosedState 279 (0x80000060800202000000080000000000000000000000, 0x40000000000000000000000000000800080c0900000000000000000000000000000000) ∧
ClosedState 279 (0x400062800200000000000000000000000000000000, 0x40000000000000000000000000000010000c0142100000000000000000000000000000)) ∧
(ClosedState 279 (0x1062800201000000000000000000000000000000, 0x40000000000000000000000000000000000c0102100000000000000000000000000000) ∧
(ClosedState 279 (0x400060800280100000200000000000000000000000, 0x40000000000000000000000020000000020c2102000002000000000000000000000000) ∧
ClosedState 279 (0x2000000060c00200000002000000000000000000000000, 0x40000000000000000000000000000000020c2182000080000000000000000000000000)))) ∧
((ClosedState 279 (0x400060800280010000000000000000000000000000, 0x40000000000000000000000020000000020c2102100000000000000000000000000000) ∧
(ClosedState 279 (0x80060804202000000000000000000000000000000, 0x40000000000000000000000000000400000c0181000000000000000000000000000000) ∧
ClosedState 279 (0xa0060800280000000000000000000000000000000, 0x40000000000000000000000020804000020c2102000000000000000000000000000000))) ∧
(ClosedState 279 (0x800068800202000000000000000000000000000000, 0x40000000000000000000000000800800000c0108000000000000000000000000000000) ∧
(ClosedState 279 (0x8000020000060800202000000000000000000000000000000, 0x40000000000000000000000800808800000c0100000000000000000000000000000000) ∧
ClosedState 279 (0x2000000060800280040000000000000000000000000000, 0x40000000000000000000000000000000020c2102124800000000000000000000000000))))))) :=
⟨⟨⟨⟨⟨(b 175
(b 187
(b 172
(k 0xa5b242e6f6d333e58ca5d575e326dad70e7cd8c9728b6e0444eaaef2f73d6bdcc5d97b7091313dc0e0dcb371de38c9bb4dd258db61f4b1ebdaf432aa34dc65b55770bfc6a8a16b8cd0db59f1d362d5292f355bb8d328729b18c119b7f72bac2b351c698713d72a4ee2326f32d)
(k 0x5752d0c16986594df491ad4a892dbcb249f8b52f34f5cada4ccb094fbcae482db73e2e4beb3ab733ed75e41f5aac9948c729f1315e3cf5adf306b1b4e46e133e3bec66be6e634718a1dc8d32fed7828bd64e041f5935119379949771d2e50bba7d26ef96d2c75475e539da88990d325295ceaf4968c14f97986f279a828d338cc6b36aa574728ad69c8cc69cdae851a2472bbd26395432d6498d0a1142bd72860a55c3235ad64708e3698b56691b6d88d9948292d5aadf3a3ac69b1c74b349fb7cdba18cd0bdc0a8494c15ae4b4c6d645ce1b891837131a394ca5ecb7cccf9b06378164aab3d))
(b 180
(k 0xaebbc60e0ca7ad64cc2e55ec16fb846f875d1d6e2bc47cedc23246f8df0e6d7aeb05de6dc5c89933182bb31631755bc98799acdc25e5fe3bc31dc26a8d79eb045fccdd72f0c71d73dc0b9a4f4a5b5c77b7c6bb860a3ccb58d7a5bbca5885b5b85932915652c2fcf5ae5ac5bc4cb08c75b9b9bc8c1266c718f4f64acc608efb0b5cbf96da79cd9e8e6e2d6adf7096b35cb0961898b7b5b8460d37a7b7dfe16b615dc9e8bf102c770d3dd71b)
(b 124
(b 107
(k 0x1790f2686877d0cac915624dae34e4650e2e5465afb1ae32652496871b12a45d72264c4904639175c9e6fa21492a1ca8abd9210a1e7437d50d74508a1e96f22d6c2142285ae7dbe84d9e464a86bac1)
(b 101
(k 0x97ab2a59bd828a5e26724a7027d1a6285ca4a5ae52cd7c96865dcace0d4b968b370850dacf31e658b43cd8bd748b9637098bdd999bd98d1c35d9da5a4a496b945992f1af5772e2cbd9172871b3132942aac606bac1d78ab2f6e51cb2d3165b73257702576e24b6a285decf4518ad6e8b3709cab5)
(b 110
(k 0x12f27b1b142ab0b350b4caeaec2a6fa4a89543542cd2ba4a454d760a574686c2576b30d2ba9550af43e981508adc98ad302a13a91724705554a1868a114355166695e60df8750d752ac1)
(k 0x20b5d1bf171663a58e2cc57b05be46c7dba5a743050b1dbe21ae969c8cbc929499c72fa46e5fa13275f10a2d4becf636ab2af2da18a112a24d6b250fb5a9551cab5bbd66468bb746394b2871b69840ad4a1a52555ca59afcaa93d126e55a9432cc1bd52e550b1dba33b3d1674317e4bd67556695d16a9527a50d2b63126e513d63b7d82eb27a2cc50aa450b4c4a86f50afdba48cc5c6cabacd722cc24d8e2bd6662e36dd5a8bf1a6811a7235e8df0e5ab8abb1c2fd8f61c5a4c55d8e2ccc3ad463a57025f9572c72b75d542af5363c8d82e1))))
(b 117
(b 179
(k 0x564c0fcc57ee3cd31a6658b7d1ca11582266cd329710f258b058b5511bbe9291ff1b122284575b98349b97162535339abec6d5623773586665c42af34c6d5428df583af)
(k 0x22ea13022cdc2c918e5e44595957e643ce05927d312dcab4289594697950a542892f0e6e1bc88bb9ca789254e2ee1252a58e12de5e5862e1af1b9297a652fe2aee2c69532f3719294fa89e6fa3fc95ccc48851149793cacc4ee2e69becbfb945f8f22dc4fb85224a962c1aa86e75b3910a166d324a9729e3a6a6af3cde4aa859c9492866f38915639caab694fc6dc44c885bcd6592c514fbc9552d6c12274f18e34d83230b3182dfa7c6dc23a457b0470ccc5b94f28eb7b7b94db8b94336b51287791c212b65698e1b5d565e4bcd722e37636e13a46b92d07dbdebd6ee5a597933a4cf3268772a11623052a62d56b30d))
(b 110
(b 179
(k 0x34c53b945f8ca6491b56a3c4b5927d2ca6e6c2333d1c08b1aca842bcea94bcc8d8d3237337d875ec4abe2d0523733728393727913b28eeb37d54a3929729573ec1582c5)
(b 99
(k 0x15725264e87252ab5928717126324e7d564a4a45fdde962c2e58b943237632ab831b717277592ef4b39eac899774793b0b318b4cc28c114ed3bb983abb957e1336993389a5cafb95d255cab9e4a1b4c92d7c59cedb650d578ddfc415664b451beebe45cb36984bd7f55177379b1bca85822872f8da7c3c913266556bad34b9510a328d86365741d757bed8492877c392f99d55832b)
(k 0x1432f14b27759cc9a1c08c96e9f4acab4289423360a951a1e695a5f5ba2a57a17e8f2b2a117e2b62e74543770ddac9438be85922ccbc9591cf341c393608bfddd7b0512e4ed5252dba58c92bcd83554ad742c6aa4bc97d65421e4a1668a92370517e5646250e36a15e94b5e452eef5d54499d55925ccabcb48bab24bf43431e614397d08a1bb92f95d55830d33a2dc4ab06f22c4bfa56ba2fc8d90a5fc62496566507d5b9e43cb04669793ca26fa26cb12ba89302929f592684cc929c083cdf7aa7d181a5a54be943d0d7542d5)))
(b 103
(k 0x54496896a8dd24dcaba4dca4b4b8c6dd74b34a1d76bc698d6a872a44a7bad2962c9486955928c5167ab21b8728f63b88b59cc5c96875a87164b5055b82d5cabd91851332b5aa9935912a5c91b1d6e55f8e5538d311b51ba417f4f5bb9494bacd631c55a36db27a45da6e9126e50e5929559ebad1e5f49e96d4ae044aa1b5950873ba460bac21dce28c40ad56ee562e4c69923728e521ae92faeb358ab22ee922ee53ad1e2db595087dc94d2b549192f5adf491c36a22aaeb2aa7291775b9d8b77)
(k 0x36c508d518ab56774a930bd72c8c699296d8e915ec572b2474874b25cb5506f5234fb08e5a8889cac8dd8cc1d5499873c6e9e636775118ba78b39d93b72d5dc239c28a54a89634ab54a78eb8d951948eb16a7372b164a126fb3a46e91b69bac8db8469850addba31592e5a58355b43964648e6657e52c51cb0dac89db845661a2b26ad74acc3732a117a4a5aa4bc3ae5eb5be8e737436d9285306d5ae92f86d4439efa3959228c48efed34a891b756a3ec64ca51b1d6c16ad8c758e725eeb698fb6d860aec5e636eb709230e6e12aaeb72b16eebf)))))))
(b 165
(b 172
(k 0x32b51327592c236eb2656a2c5354968bfc88db468db1b61cf5166e356a151c596bbbd9cb5cb5aa2d5db652c2ac9593725ac87e94c5cae34bb98ddcb56a3290e5b59ae545d62fc6ebbc43ed6395c2335d78d5a8eb1d6c1177739b3a8b958a315db5526e3bcde90452b8ec264cafddeb225747aa99329675d542cddf61a18a53bc555c3771de3ad4a6e53718b5572c3ea37d)
(b 178
(k 0x36cd719a64d6e1b6bf73ad422b4a3bc828fc36f72829ac2fd6b61de8d71f6dbc6b54779aeed2b21f6d72bf7956446eef51ad85bbee6e56cc5d468637c315c2bf16aef1da245aa46d8a29582d70ca52b8ec37d2a21b6e1bb9772ef2d3ae40efb610db79d0dae39da531ac9595890d760df505ad8db12ae11e7171672d1595e8db6497d6ad0ddf5d316509716497f18361be864dc4c4df4b2abab0850b8efad72cacdc98bd2fec92c246efed72ba19ac9b88d7bed0dde3247d8fba1dc482d94c395f7ddf6b73d)
(k 0x3acae9fe585d75b1ce16a6ab9eca39eba56caeddcb1df6a33718a3746bb06b631459bbc4a3bc82718dcdf6ea63452df6a255c51e84828a1d08eb146d7bed6c6b97d6e8d7608a16a855dc592efaed0c62d165f6a262e564ddb650c51dd72b36cb28ebba8b562b346d947a197b519bee3c9967316d72ceeb2a6326e25846bebefb43779890c96df1cbe8e12fad760abf2b2be35caf8d795b8efa1859b8b53eb73d)))
(b 167
(b 172
(k 0x50d4d2ae5f49fb5a950610ee29a1af6ca44cbda6e04d0952605a5d693f687336112a52ca1af74a2976d50f33591b62551a2a6da19a295238d2f5aa0a1deee430e64268c9c68db21ee1266d762aa72a254b69b99ec3eb20cac91523254212bb9f4af69b51)
(b 160
(k 0x35d5f16b70d44578eb76b6cb2977a68c1b94be8c954b86266dcdca68b2a14dbcf8b31a6fb142ebb38d3112336d2e9116eb31e58e9a576faefa5d0cc48d318b53b5cc9c798d31b952d365668b7234a8b25696d8cc9695ee36fb3d)
(k 0xb2a9464d75331cb372d2a88b7a98951df5d17b69a19511aa575a7659bd9ca994f16f539ca66e126e32450da686ed1d250ebe50ed673469e4466da6ca5a4b1d74a9b16fb4b1692d2cd4a88526657d52665436d30a2a7337d628bd176d31ae77b246bb15da324628c958ddc99a86d71da3079964da42357a50d92efaed64a89812a3e9328caf5432861d6e05426b463722635db850de7a77a3371abd64afa324a7e84a8b35591925f469cdcc24dea3e9b49a12b2f31da35d7b2d143cd0b9a1df40c2bd69da4748a16b937729c26db26bb4d)))
(b 177
(k 0xef1dee50b7afba45357e545d234b05ba85ad946f8bf2d2e96bd76b2bd1d2375ca356ba2bad716ee52d63270a1d2c9aeabeb2564af8df20ad7acd747491b7530660d6b4d5e8d7157a6b96965acb5d3c9bb95c32330a57f2a576ca18ac170cac578b7a38a917e574aeafd7b591590cbe2de75d6dc5e5a5acaab04aee0e573b2ea4ceda59e9a384668aac37cabad94aad646496a68460d961a0f39527eb5b68ef9eaa7825d4609d4baa947293f6bc341c2ad59ad40e172d56ee0f3956bb14d28b6d1cb3d34f25360a5b4a698bb68d762c4cb2caeaa3acaa8ddb6b856a95d68d50d5a8d947295f6baca4feb33d1e9869d5328e55ad357b2f)
(b 172
(k 0x15110ddce54609621959b5931e59469ee7028117da18d3958c121ab328650e9ad3c08bb1a66e50a21fb95d99b951de7461e7a69b7da8857d930f13b878e560e1c34ec6a6bec4690fcccceb2bd1ca21ec57093f6e9556b8e51c25ed3b72c3cc58e5de8eb0d63a51e1ad7e435664ec70a2d8ae58798b9fe545ed36a22c70f21f510ef8790d60e1cb68e58683258b0fcccceb2a91c234dd611ae11c6ff13f77bae362ccff1a6dd1c6e12c63bcbae4f161f58234ebed77d8e14ed2d276db159c892d6d887d8d6b7b25ab192dba8d7c9d7c87db482905a68cd2f60e949a6e5a58c4bcb566c987d45cb71)
(k 0x2a437e1f713122c37152d74639635f8a92bebf20b712bf89a88a9ab8b8ebe9a324b4a05b6536b256582624c3dc4409695e877b8b343957a6bd64325aedb7d95b31b692a3d70ef6decc6b8c9878f3b496956d66bb2d2c2586fa2bf125fdc2334af8bcccaf92e4edb3549732a395669812d256f33431523aa655ed46fa5a474c345359a674a6adefb5133e5771655b6e6e5c4a19672e343debbcb28a9c4850b5ec250c75d7ee39321a1c38b6d961a389f19aeb102e11513c951628615eb5efb5b3722ff99be835f1f99c494330e2ddc78b3175fb8da6571b)))))),
(b 163
(b 97
(b 116
(k 0xc7afdf4d9ae21df790ef59e445decd6bae8c925c5d592bbaa955a48c913e53ddf0557cba8afb1f0e3be9f55accfc8797d1935f5d8b5d7d1f2b72b639ca2b33f52ddf3d12a4fd765acb5d6d232be326d73f6394f48ca7cae26728a120a950df63a978115a468c74aafddf3529e4fef25ac9aca4bed3eba3267a5acbfdf6922a69a4fc959570eb71de9bc55d7ec71575fd3eab3b)
(k 0x6babc7195f3022967b6b6bc94325c625b576b8c926ad71ae9327f4b5fc8c4d55a52855e8f2d728950aac91926058ee31352af594ab7d6e284a5a925f66b2528e34d3f176a99713f232ba25ac7aca6b5715e6064a4b4bec5c44abebb474adaeef24a1433528eaf26a2d6c7a19772d72b2ab35a39572fb499dc9431e5651d5e94cf5ae53c83d0cd2850d1efb491de576b63be9f356ac0c2bd3e51cc6cf5ca2dc9e8c99fabcbd8435ce5a576965768eef6b93d0e6ef29ebb6f8ef2fa3bd47aec95ab0f1de48c9fa7a2b4a5ae8ad9ab25c62eeeb1922556ee316eef16e82d35a627ea35254d2bb3526aeb2fa52e8ea697da48c90fb7d9abbdab09))
(b 118
(k 0x38c4f96643d864ed4728f3526b2321ea95fb7474835509230b2ef15f77c9487c5e8e2dc63eae2de8eefa594b948519df173822371a53c36da4fa635022fa7d9287d54c3c5d64b479e8c33842deaea3bbe7648c91a1585246a32b248d0ae3142c68bfde959ae9516f42969fbf8a137ab7abd750a24caf16eb30c2a13ebbe6ac925a4d6462fcdb386b612717246c3246b7719491021532564cf61ec5)
(b 167
(k 0x1511be19369a98ef6d8d72bac9b58c9af9831022dd8f6b16940d7e1236c828dbb4b549195d70b24618c3b9b75ef3f0efbe848b854dbc8c312a2e71a61c2484bded33b27f4330ac48792760d64789ae8c8cfd99a88e13bc6ecb41e5926e5ab3fb4d2c9f8ef2bb3b2e78127f793126767e1932bddd45c256cb6d3cb6e049fde46ad46120efb6d3cdccfe9735135c49696e9bd1c38131b892059227f813128162cf46d9232869d6e90f1434d1de7ce9b4309d6ee14ae9a53ecd592574afcd58b59)
(b 90
(k 0x13b24a50e763265b5d14b5b9ae566f23bcaaabcad8efaad5c7793e3255e54caa86fd3bdcaaceeaf792d262f0f6b708d535c8d0bca8d8b0522e55dc21aec5bcd55b73f22e35d5e35c4d686215af5d77d1c778dd2b3079f93f16b70d5e760859ab5c2ab356bab2a11925adaeaf1af3da3c0cad8c71b6ef968ef1ab4d1476b9d8dd1bac918ee71ce30dbb552d2256aa3bdc2375b64edab792b61e5aa385936b9fc24beb3e818d7779073be5a1934d2ab53091b4d1c57c1c3546ab26e215ec915ec3a98f71beaf8391752d55a3d740f3096a94b64dae7e3145db267b0f13e5f8bf0f6c9579872bc6ad1cabafe062964bb5473b4e122dca18952b57edd15e2b3034689325a85718af70b25de15e4fc77cf5bac920ea1b561f4f)
(b 83
(k 0x57c9edf44ad6f551d24edb6d7125a19691d279a4b5438dd243c95a8cc8a1cb8cfdb6c90d58489ecedae50c84d543ccf656424db9fb1caf9472ab8f1be30fa75f878d7819131ab0716b84b1c6b9476abbc58e86526d2db968db2aa686921c6b7a1c96562ec898c95786d77b5c63b7c7b8eb123e984b548491757f2203559b48c91ee84efeaadb9f9031c7091de27f1706b6e775d2e22ed7e15f25749be494b8a541df47968ef9d9099fd74a3d344b4c25a43be5ba53cd25ab4f)
(k 0x27c4693b81aec57aa471b1c77ad22b3b55d8ef5f93527a52d0be90855fda45b8ef5d85dcb5d22baa163d65c6c92d24ed7d2d34727e2fd46f731c28aeeba2e2c99ab54bfa1231caf98b63c9509a49a52b35f22f69095c96be2e5df470d5b9ab34d05bb4e8f4b9695539c709deb916b638d75f848d55c65f45fee355adb144a8c5be877dfd42d59a8c7152e71c2b9322546aa5acf2718c76b8d71c3556db144a9422e42fd3a7912b71246d21137182b567e274958e756b7c4e8e156b8ca68b956b4c6d55b0e33f70b143be925769a958a14145b89d73da67e3bc5fee6a117e3bd437d9ab569e97))))))
(b 175
(b 167
(b 211
(k 0x7d2f44f5ae5c98d0934d64994cc84adae81142dd17ab90b25e477e24f262742c9aea14bc9432132321253e464ee56bfad85e994448693c9793426550d769a4ec92c8c608c1abcadae21450e12b92bac1312bd77b54325b65843c93d4592b50d6d7e48c4b9832b6b881081c09e5c6c5)
(b 141
(k 0x36c650c370a54708916ba7abd302134594fa559e870e0448cc77098755daf5d4ab043e830a34ca2e42e9843bf03a14f4134636d42b2448c4ed6f3f708bf091708499ecfdb648cafcac9e93d9fb6daec5)
(k 0x3044adb4af937b28d4d7459ac93715face74699956d0cb3d13fbcada5b4fa5e4c0a54cad50c12a33f7095f6bb1772a11ba584f4d4484de5597185bb4c797792b1e5ae2b3853435d296384a5b5eba79628c12f3ad12e2e6bf4a923349236b6f25ccafb5c35f4b4abbeba796ae942857a564c0af4b6b3226f81c69f4dc9d1cc846ee702666b223712659e99d14bc0b7b6d189a5b4235c55bbcd0cfcac8d3d0d7d37f9d750a224735626d31234373f9a158d14257d0a6524a7d6a8e115e5cdb67b26ee508b71d7d8ac9)))
(b 164
(b 118
(k 0xef183439bc619515e957929c2bf07f64ba458b6c86b725857f1bf4d2bb573039333b51508c705bac9c2bf424db5a9391637f0abbbebb6d2d455eb256d52c522f0d1595ed35935f1a62aebf17fa35a8d31a6a13e6c9ae8952a2b5a6cdc2c5ba3bca68d35fb9d6a31d822d59234c5a8c3bfd6d8b5517a4246dd6d4634c89b8462c9461c257e2fc6398969af489b246fb05df7d)
(k 0x55c968d5d4d7cc18dbbf9575446ab6ee7a52da6befe1a687c3c14548e16dd54548855e94d172790c23c879a6a85aa35d8b7d1462faa36a8bf649591bf250e96abdd8e21c70b14a88bf17aefbeb545b909a88bdbeb4d2f4f14d708b1d7eb256cb8f36ba35ef23dcd8b1c3bd1e4957edf35489b5c8998e1c3576f87d6a8736b96f2637c415ded738863b84b50fa1b6bad56494d1bebf09f0f35d1f5aaef2ba3bd362bb2563b5efac1))
(b 165
(k 0x5eb1c37d8eb52564aeaac5182d50d56d8c7958a1748a7bacdd81a8ca39571cac12fb119b97f1a6c6b14b0b1ad5a790325c59de4738af70b047092b387476ac449b8e79dd3c70b96b61c32b40cbfcdc326774f22343bbafc56d92142e53067a26e386aac14a8c10491c29140d5459b258ae316e31457accc98c7bbb042be8e59d0ca395713dbed1d833b818aab4caad7c61cb5d568e07562df4adced8ec12ab1195b5c548d75e8a7acd9237abd22e21566c92ba1f4eac19e8e10a2d738c286d782af454b752a19255656e10d3a3c5d43143af8ddaa8659ed3d6a36b4f1922862226d835f0791427d60df5aaef)
(k 0xbfbbcab9575b8b5ac8ef84c44778ef1922bd2f4f15553d8a326bac1708bf12b5b3bcd709db1d2ad6d5470af431eaa31c71b4caab6eff0988cac4de7e30457b94758b771b4e121aed316e2c5a6e5748b70b1bbc246b96b88cac72911bbcdcaecfdb63942e622b71424baf4afb5cbe88728689a78a188b546868e342e5a7b245b92b16e956f8b5648af12b4727b2b6b89528f9d1935d0fa26d3f7d6ab05df17))))
(b 154
(b 167
(k 0x56c5ecb4254accb5a62159259daa5ac6aadcc970d3c6b8afda53bb395d2d2606fb4512b3b70cac7b95dac8f717aafdf4afb427cefa1cd8b590ca35cbeb56ba0cb595f57b4da2c8c3992314a6069ac91eed5748c5246648e55bafce30d564d35c2314368c9aed35b737)
(k 0x8929ac10c19ccdcdb222e92b2cd8efaa8db1b60bd5aafe222967083d5eafdcb459b85fb95c10dd17ec972eb4709592b2c572983852ea1830dac8656445fad69abd29a3bc64d35475e94d7b8bd18235d7b050b77294ac9acd7673231ae2fad57094f2fb5d17a6097d3036bae8d5a7d9c6b8b2dad82e1a2848ebf5d15562a9e2a4b5d7582e19ccacb9a9a574935d67248ca6d9ca68b76489769d65d24e42f69b6714d698ae957a2af5ae55caf94f1ca35d4b5d5ece59359779b72d))
(b 178
(b 167
(b 112
(k 0x35c648b4b1dfe5bc5bf1b431032d5b96770c247f8e327b695b8b72ceaf16f256b967415c32b1ba0b2b7c28d5b495b5893d18b2518ae17195da6cdc536d33f)
(k 0x17d16ee317a2b725beb5c5885bcf5923245dadd8e4fc4aabc61afc6a9694aaddba31dcb091925f58e324e62945bb4cb4b1eb26b49e8a5b54c5bea14ab8c79595f6b2ce31eaf596bc0c9f8c51766fb39372ca3ccfc30576e31eebf5b8bf17b4d1ee2dd778d18ac3648b5cac5eabdaee116d39f5dc495d1022f6c3051af4b189ae95dda80d52da48496930d36d62cebd0d3a7a545ba1c5f94f84aacb58c9afc0c6496ee15d87518e5e8bd1ab25a1adc3986d0db09193252f5ab0315652d92e12d612285ab85e8d55ba6e56d7be8c10ca52ed2bd085a5b26b2ef))
(b 168
(k 0xd727ac12fa4160656c81b8eba5fc5fefb653273d1892943cb16fb5d2ce0fe0609ed75b9671775b70dad83250a9b28d559c52c26fa2d4c4a6f5d0e35b875142d56bdf64b11)
(k 0x16b2134916e36e1236c88b4cb5aad5f77c5c6485bc457e3245db9d772af5b1b6e37097d2ba386fb7715e2ad8e2fdb65849570d6c576c22acc359452cf6be304a5beb8e1251c6ea8cab8acd75ce575babf26e216fa314becf5825754ae310a355822ef0556455ce77dae8c72ce8f1664f54aafb5b5e0640cb2b5482959648d71aee138c48905c4ab2bd2b2dd4a9471835f6ad745e8a16490559882b1cc90ead760cf435d6638c3cb067a096c114ec95a95d143509ccbc9f5116adf5df2526e5549e93da6cddc22bc929671aeafb5b046e8c770d3e071f)))
(k 0x167564ac8d5a384dd92e3192add1e0652c9b947afb9412ab35bb74a18dda3b5461b7e1e28edd0e5ae8b39eb2439b55df250bf10f37ac93f13d5bd65ba3745bb046ad35be81872b24328bd49aa6d5778a6cb45f8a18c99baf69ad321e5acadbde9ad574ca4af8a3b4c2f67aaba7856652d3156c79b89327a891aaa527a73b04a98bba6ca6071f061b8e4a4a46a9296994f6fd9c778ef87c96a72b1ca152e5a68a6af417ee564d76b23546fa5c39eb2c116777d3c3757e17f375eb968a37ca39596f864a95c66ed74aa8c99693931e6ea98bfa3b964a394215de7bd4c6299231cc16f8956ed665323)))))⟩,
⟨(b 122
(b 127
(k 0xd31176a975a68d56d8b176cb41a6a15f9556dc9c5396a6b8b51a587db458dd5aa2fb9916d87d446add5b72f1824cc5fc9dbe30463c9c93c6da646d9a2eaad0b92fc9ca88a88b1ba9ae832f6dcf4939264b62e2dae71415fb54a6b6e5f391439e8b5564a7cf64e2fc4f582d712e5057ed50a1998c14fb4c6a966db979471ae27da6ef0b5668b36ab6e2f352ba2955a39d6a2ba2d67aa11e61d4aa3cd4ad709ea1e4e2d636df609395f46d94f5acf59a29ebf236b326a2ccf2c125a576862bb7d9aa84b08c19aad5ab25)
(b 106
(b 123
(k 0xd50cf6cac2ad1f62e59e2e47f17236d6acf35d8c6385f5b8c3ad5673f854b653e39c5ee625665e6149d9ea127a5ad43988cf2836f969414f64e8f)
(b 179
(k 0x126d124e46cafc9c97943b0cd582234b7a3da2951322c2919a867a9c35e02db608db46da2ad0fb9796725eb725ecf4587f27c60b3d8649c8089bb7cbc3bd0db6cd23633e2e23cb3afcb3b3d1b4984cbc48cb0542b5)
(k 0x3055926a364c198a8499c5c8d935609436cc949c8c1988c192845ec2c19a9392b24e461d04aa4e97f66cbc5664b2d13e152e767cd6da9526a4c4bf93550cbede18319bed3462e6244e4e26a93afc8d9274d57ea1a5897029d274180afc6692733460cd5429f29231731b789bb395134e3f6cf41b1b3c3a8b9808b94596b19f0119f513bb6e5e0cf50a5a2fe67411de4cd7e5059f358b8cf131a78dba1a7ca19439abbe4ad525a53e6a23e6636497b3ca8c6e4a16445d7f770bf979019990193d9c4969e5664e58e5ecf14197925a8c6d2649caccbc2cf1bbe99d1aa60df65e5864f412aa304a8c6e872533b310bf60858c5cc592db1cbd9f3513573d3542b5)))
(b 92
(b 197
(k 0x3951718e4f5364f5cb1b0c151cd4a1935728c15ad576d94f116db116e52ba5f56a2967ac1a398b18b63d0e372516a2d4be893aa8937c8935ab447397d528a13eb5c1d56ad96094730c4f6378b638a50ca3b51ad108580b044297d52b642a88560ad5b72f)
(k 0x1590d94d9473348b89b4bb3d0e305af2f25e336624d9314f7163069f1b33e0df5713d8d97f163b471d1c9ec6e9e61b1ca38971c735678b33e59a30db2e52627692d2bf43928aaa34d797b6c728a3b1ca3c5c63868cf7164f5cb1b9996b0d972866dd6374f15919b678dd0c365434728f4b9891b2af4b22f4728e57cb593da3b05b63043f85f63e2e3743928ed0ed688a96c9015ab6c5a88b59aea4f5c6cd26a66e864c459e6287d993d12e87cf835b6c31cd65f2aa60eae73c589ea962e61b065f7d))
(k 0xa316ad127235c51afc458d54bb3e5e28ebf8d90189b04428b56c8bf4e467c94679438bcd5aaef11b26b2560b948d955608c11835f16b1ba189e96b479c94716b179a867ab45fb44428d96a8bf52b0468ad65edb1da9996d96876a9adb9792f19ae518ed109633d3696963938ed61b6e7a24c778c74fb5c9e8d72a2e797b3ca69559eb6e6a33cbab344f52e3356adb0b5afb1cae87d9eb04ef928ed1864d59ee726a738f924a1f67aa16b83d14a8d6db0434893b3cafccc49c6e7a2673d9c87cb1c9ec6cc192b4433e5e2d67250ca1bbcc192b66c2a9))))
(b 132
(b 112
(k 0x9bd6c6b95f62cb44e6321a75f969dc968d31677313169cb59e28c25f172d1624f65ad36b81a66bbad0d531735ee733761cbc9b8d3a1a5a34c6ad6c97cb78e35c6aacf3e35eee325ca5d451d4a324bda96a6c12a75f61c9435506968751aeab2c6cf698b524a48d375316aa928e62cf2a6cdcb18b22d48c9439eae51ed361896a2c22d8634e47412824f5a73162bb454d866bcab1869fa198b1ab55b0c5dd56d39192508da9b0c6195355c8eb6af)
(b 118
(k 0x48cb49519e87f1a634d7e87968c55347ee5c315a7510af69cd646334fd08d9eb461ebd26a26b371a6939694d31a4b457d06da4de9afd2f234caba4eb25ae4b35919252464de62fd29ad187b24495922462165acd18ec5266a22fc5ea34bab64336dad3538951422a74d4ab2425b6d50b64ba8bac8e722a7232fb316cb15fa564698852559225464cecabb066f25147b5c8c509659bcb66ab725a4b4fa59c8f247472fd1b538ed126c568b5c54931bf9392de5bd8b318789a8d3a6ccc5be678f2665050f57d4c62975a9d1e4662c99e9cafadf0f968c55353d17dac9619e919a6a84536de52eee9313168bb66ec3)
(b 117
(k 0x39adc4ed6ebb1764ed8ed727a4ecb3cbd9e31c67b4e5a2dc6a93b5bb4e868b11a3d457e7ab7638bb6784bb54a196f3d69a6496864cb49eadd8e22c45adc45b159e27c9dadc6f6b896adc2de7a2bdaa9969cd49b8a55b89712e2555e8d102c5668c524ab75d92524b47639532a73d0939d937bba3c49afc91b3c91abda6c3)
(k 0xf517624d36ab24659d3567b4c429435d8bb619434b4918d59ba4c3457aab13268816a656a2bc63ad70e23eea176466b2b550adcbb9c55f497d645f9bb0c4b523ac923b695361b3da6ed25e2fc66a9da6584618bdb089d5b94362b1c26e36d37689dd0c9a92517aa74d6dea9236d3779571824954232f3d64bbcbb18e5f64b1b147a19439da4650e365ec46ddf4397a9c97a9655cab9be5a699259dcd5ead725aaf8bb236d322e863c58634dfa2fc499dad32b29b9372eb2da0a626bb19531563b6eac70ed30f2554b5c92b0cfa3b476d5476d642bf9d76961be8ef1864bec2ed1dad5cc923ae9431e3330c376c8d2dbad04698af619df312da35cd3a18d35ac954230c978c3ba92f9cb4d8ad9))))
(b 124
(b 127
(k 0x5f4247579a872a84395432363b7c4b8b3a18e591b4c52a7a49452c5caf6d95326b1726a43c9ad5e7a2969b2d17e2fe6b2372b249c9239a85dd1c64ce4928a160e4634e2f3560987528aed0c5aece586865b61f2b1a72f14a5346fdad2e5b66a3b5b72d13512bb3a5dbe23cc1698976dc8e8227e36d514e5d95127aa10ad9597d52a9a1bc4ba9ddb415e8a115a175a0ab4ab3d166b691b9ea149c92d2d32b9ea95922f492d7425d622974750d05aa505352fa5067a5342acf6862866a7d2971307d9a859c954d3a95d52bcd82d7)
(b 106
(k 0x1135eb5c3a96a1cc952d68697b0424ca6cc59e12696b3c9cc5c3589b8dd0d7603d97a3cc3a7c97b3e6a59c4dc8cb39753595347ce52ed508dcf5924d46495b3d678a8a6acf6ab8c6498b0ead797867b564a27ad719eb50cf47b562e3545cb3ddadb)
(k 0x2f456b648793571b2426b3d71b3c6c8d959941789431bf3d64b6c2ee5e608f33959e365b62ac498a1143b551b3cad8938b893a1aedaa43c9a89dd061e1f4d0a5c79d1c4292f7ccd582d71422f64a286a142892d755a3e582d919e215aedb22e182bb17719979759c95b14228efb439292b2d7390a34bd06461239293b246a38bb0450b3e6ad5b0a6c598bd3059e17b434e4c48a1be6c2a328297ab442b05b23373d1934d22644ca69f49abce86c12562838f96c3c9e92524ad98783d13556a84d93e583616b85a93952b6467bc45cb5c51adec93b5b6a9)))
(b 118
(b 127
(k 0x62afcb490e9b8e38795722646c7095509356f93d7184acd496b1c4ab4d825f442db44683a29c6de34cb3d6697d12ecd24a7925a66d04a1629dab729612b6d17f4b9c86da964ae71fa3f4b5b152db6896b5b7522f5d2962bcbfa16476d9c92d2a78d29e54e729bd764a45cab9cdbfd74b58b5d664652e5a36e2ec59a8af2829d26abd2969a2b2b725a6397557bcc96a2f3522e22c8bd7e5adb9eb245e96d428bf528c96284b5b7399292336e824945be5adb9e95d534398a1bfb145fa8eabcf66ad7)
(b 152
(k 0x51cb5c8c6196ba7cc44c68f333065648e566666568228d9b2bec39e8a7dd5252be1fb95acce4186735b9b74124e0855f8cd5bcb6be10b519dcf716c51b6928c3346cf25adb9e86b88b61cf45072a3067acf186af6296b51c9ec94b595798c8d3313dafcb56f6f28ea095d2eb391a23443eb0552304bdced8b3d938c52f462d642f5fb41919472bb55356f928e1878b93cf64b6138219f7d7e8af9c8c319adb9e8c31facf998b31175116ec318adb91862e5433ef75d19e28d26598af19ab761cf64b531ce22f336195324ac3c594d28ec3bd97f9d8ed02ddc7519dcf4b497b9ed365b37)
(b 112
(k 0x13518b254c49e8c962afed72d631672186d93155e505db232aa54e7a3146f8a3b5d5cb0ce646324a9d866b172721dd579e89acf6df2d10a627165365a89925273173b58737)
(k 0x4f49eaa44ab4c929277991757d4c5782154ecf79cdca085fe56ba2fc7eb3eea3e67ac51669e8972db5f19a9eace7f2fe2059a5fe6abf2d6cf2bd8a234f927aa91177caf47c93b67b149d8c5af81179a8ed9b08cf28e4d64b1722f67a995931a5669b8324a565e753296496f7479badc61861cf59e2b3390b0a859e30c67d849ad5cff3d19238d366e15e3059e956995722f7f1933d31cbe93d1173551b3c9a847ca88ba2e7aaf6294f4b4abcdd192a64a9533176d62ce48cd34a68c5e28f326ec3ac89baf4c5be89bbce8e30d9b3d1923354d328a12f2a6b252a272c962cd56ee3))))
(b 112
(k 0x1531cc56e4e57e5a9b1ae4b56f2b12d5b997137cbb249698395ade8265cb72b6c9ae862acd9e295e2852822ae8615b9eab5ae4ad6e678aeb248ccf66eaf1435288b9b96b25a306872b2bd6e2cdae4b445a44b0a94af67c945b8b0dae8e2dd5b2bedf1bed3958b39b8bbce45b58b4118b3d96947143af947b5adc1ed46c9147b5b3e6b17)
(b 117
(k 0x324146d7a3b04295b2bb0a7cf52ad318a4dc2f5beb73158216ec935dea364f169abc9e8df26f3b5793d9393b0afa9add764f49ea54c569b3c4952a0ea69b5ca3adc5bb3c4ed6f4f9e9251177d13940b658ac7)
(k 0x3645f5b2bb152d326a3173a18747be925ba89dd1cdf9eb1ccd935af93d9d9310c3aec95b24d5beaf0b5b09375e8df9e93b08d52b9cdf678c337cb2b5d5e14acf45c9d9172b25768f25b09139b92b165aec96a6d916a5acb5cac5acd6c216757c96a6df1a631c95d1ec2d75bce4688a12ed8249ca39312bd6ec116e49d4230d5e16e51d0b710c54ab064abb6c91749dae6fc3c5b897097257355bb044f92b29b2d5bb1dbe314638af64a94aeacc51e760ea2858a2854b25638c3cf55ec1276968c793d05aef5))))))),
⟨(b 181
(b 112
(b 123
(k 0x5949fc4c21d861b33f88cac69c6d19162664da29a5367f375489fd35e32327e4fdd667c58887aadbc3f94b3f619870b386d8c61cfe0630c59da4a6cfe4727)
(b 102
(k 0x48c58b3c529862a562d927e2068f26f3f9390f26f3f959678d86194c9fa1e46f126a2c4b243c5f4e33710ed313d43b150239429e5ab13bd52c9)
(k 0x314919e23ac7b8b1923556626de22cd8b0f1ba3329f0c54fdc4b21ba83368c94090d78c8426daa6996f492d22df0f909570c99bda4656bf518d9310ddb4adf0f958cf18f2b18e3760769938a98c96921f6f2af2116f1b1e3271de57d8618b0f5bcad193b9274dd5110f8da4f6f237571de5bd072b57cf4a293f16fc58b116f0fb18b79fcdd318d90f0ef87ced1b167b7cfe4250ca3bbd1b17f378e93943c758c5da66e31488a1e1f6f19eef2aab38ab9bcfe4e33cf116e12eee354e6112ad439393175f1ab451356aadd36f319e0d44dd15aa61acca68b117743eed0a2a426d52c9162f1c8d442de9a638b76a92761cfca28b3cbb1646f7)))
(b 118
(k 0xbd4448e9212ce2a59f4f9da8e2a65e6854796bbcc48c315f5f8dd516cf2d17a2fd97378ea3230e42fb1265b8bf1e2cf7593d9b9331bac70bf97a9eb7133a68b75f9730a797b4c99d2c5bafd0acf2a2c5cdefa4dc59e66b729ecfa38a2b145bafc9bd6ccecc66b1b3122873a2a69a29a53be91923aa115ec529b5126a61cfa1bd6633d8b836584bb2462aa459885a88a2df58aaf28e4cefabd0bfa297d1df45b089728af1a6a86ce55cccccc898c5afd1462935b6ce4bb97da6d465e232b7196a930ea110ab3314bed45db23232536fa2fb2312d79b645bb14beb26ce48c30db36d10b516597d4649dc8488cb67a2a2eb2a32d2da4b553a12377d14596d1e5f0f)
(b 114
(b 92
(k 0x11d14f9ac6ca78718790d64cac3197d2c96b5e9532df3715177d3c9b91ba7cff06cb13e285ba2f54a2df1b578ef1e2a124651656bd0af9186ac3e5685b598b122a12bd2e3c46ea849d8ef30f7d95af577671ba53e3271487dad352db7d958c72d34f5bca7d46373d2622f6563c4a6a56466cc639477d8dbb4a18c9878b1d7c88937b1aa29fd3e363244f8f387a374f29e7326e3bea29fabe46f7)
(k 0x32c65bbc7cb3c879356791d21f2b21f1b3fd14b38a78789529c3e57a7bd3d9e192bd24eed17b0f17a4f5931b638beaf443cfe2ce7f41a8b2b8197d17db39ee7191cdc46f3a12b5dbbc5f8cf938bf5da847797d4292319e1b93abece5c4428b6aee1f2b26b1b2c3191df279e9372570316b81c8c93c6dda48cd521ec72461ad93c8c36cf7bb74b391b24e32e5632e4693638b118b9ec6c5148e2bdef236793727b4348c41cae06d3))
(b 111
(k 0x21449919889610ff275084a9c566dd18e20d5e0cd9e969558c927909692971905dd2e232d1764b59f278798b2d230c64ed6b787cf45ac50aee1f679588cb3cbeaf646f316e27f275f99e1adb192f9fafc40adc52b3d0a1a7030b743b3d4240c62cbc6ecfd9321e374d381a0c2c6074527eb7579daeb16e28465b164652e3a2fe42333611ab638c881bb67efb17a5852e28475a0c8e8bd9594791d153617ac7246af17a33c7b471aa52d9e24d7e24d7b271461bd7a33b0f5096149aedba27f232c32b17a2850248c91b3c24d432bb58388bdb0caefa9712a4861e3b431b2c2fa4c49af656bb0ed519d62f65b475b8ad25633c93cbc59b2cedaae749582ed864f3d246685262cd9676db4b0df552ef)
(b 113
(b 130
(k 0x3ac798b757c3c4f9454793f5992787b1c8c8a1c8c50ac5a62c48cd6c8ca7e58c8c58cdd86fb0af918ad4f9762556e4e58e4d5aaef25e43c79bbe4e53e365b45573aa191856c9d2327b19d69191e242871d6858e756150c8e8a2a4a3a5487a327d2c56ecf)
(k 0x25493bc49592fbba331103fdf6322b49cabe4eb3167af94b2d72b27b2d5b94b27a4f61f2b2960d6ce5567b27167193b7218192b119b3c0c2c67ab76799d2cc4ab3cbd91bcc2fe5e4ccda4bc24f3d5fa4c79abc4f44ad9e4e1ee32a124e5096749acced819271439e92fb3afc5fade364bc5465e57c59c0d4249d5f6787bac2159251c4dac4a197d3097d54c65a62b48e9338c96d91d1d3561842da59e124618bd1ed1cadcd456aa4b3911968b78d943908d391a157efb1764ae7a24ecf13f93afc2ed7e10359e764f2f093b255b3d4992312b4727b3517e33d5a4e5672757867c9d7d14b8e8cf93e749389a9fd7ead355423545189549afcb35e854ab463c9ddaef))
(k 0x57cc723649e5ecf25621c97b3c5fade3615e2fec627d432781bc48c8f17591b638c9286b7444b995143969153517cc8c62647197dbb4978a78792f818438c7a8c6da623acb14249e1a48e33612329593591d1450886e94620fa48d36a4bdcb229f4b13f91bde6a26c1263a0f4f6a117e674fa43efa465ee895eaddded5))))))
(b 175
(b 112
(k 0x32462b0c2cd52cf26e556423155117f6333f3f8d8ade64add8e3a61c629379fc6d1193bdc919231cab1ad8c977923246f30fe445562ddef37988c90eb958ab9bd564f250c97792baa88dcfe6e33c9fc6e4f3d)
(b 124
(k 0x48c2d723679532344aadd92e50ad9292325b112464b62248dcac929652e4a1574f91b3de632464d3d1125a1934f4992f91849a3eaacf9394719f392478319e256c32527288d2e3add11d7da221463cc5fc9d26cf6e8cf256f329f4b30e88c756ed5)
(b 118
(k 0x1252c2f929652df258e23371863e65a444adc966efb12652e9e52c49be5d6ad94b0cf5ebe4a89b1b1cc4af8b149d6d4d9bc6c61e9a55e6e4c4cab034d2c7895857a2fcce951a6cdca897a2bc99b3d8af9978bd31630c9cb757f5b133313125f57a2fccf62be64b23)
(k 0xf32defb11124ecf69cbc4c6364dc5c93743c8c9bc6c53e6f3129e30d8a9bc9d9ef72463de36aa937a58fb8ea4e3ed46cb17e49dee2ede61674f13da7bcc4dc2fd3e5e64cb0d3e46f71e6bf6794b296b72975523a2858648d375fd6d3f7db749e8a1368a793d2decbd545fc7666dd818d524ad123add24a345f250e3ac71f24bade3653c2d8f9aa95593c947c93d9396fa5c6caa82db45f239ca78beb4eaac593cbd9eeb27e32e9e111b9c949ba9f2767892adc6794f5bc746ec9ca1961cf817ebf45c59511ef3fa78a71224fdee50e4ab7b1cde36374b726e989732be4ecf1f217f5b474a2be6363e66725918649971d137adc9606df))))
(b 187
(b 112
(k 0x11f246d11a20b78fb447b8b12781a6e4de7f4924f2143c908cf9192134eaa47e3a27ea947e4e5bc9f8878fbec439a38f92317369c7e72f106aae68b1b9bbdc9d8abc7e5a476aa34c4e6071f9392713632762a4ac488afc4091f4e51178a1e6ecb26e4dcda4dd0249c9bb2d520ab0d749302f71878b9bc7cc5c6c26ed259e3e187379fc9de33d10e2c4c5cf5e2515f662e5a21e4610ec388863b9e362a3454c491d55a647cb346cb195f9fbc43c8c378c464eed)
(b 106
(k 0x14b14e2868e4dd0ae5232eb13e3958e4dc9bb9ce28ed7c9372fb7c9bb956e12aa11ee59d5edf122255711ce9142850d2d52e56782de96a175c6c0c6a130d9e31ca1798b710a515eecf6f8bf23629d9e2457e8528e5b9cc638a1678b3bcd7ea9728e516f1b76c8c9b937498a15b9864dca3cf449c4449c6ca8c8c5bc65dafb17e4449ebc52227cc691fa2bc45c6322852acf738b3cf5d703)
(b 114
(k 0x11d2324e6465bc67931b3c8c9ec6df261d398eadc7c8f79c98e4e433d7af3818b78dc7cb3c9c888a4ac425586f11db4f2231d818f73c461ecee54ce4618bc8adc31d6e31cc5adf8a7718eb911f868e5a8b3e3737)
(k 0x43d1b1f32f3dc7cbb45f85fc8d0f7c889d5c54c766e2a491c7cf30b7a8cdc475262de6e2563e3e491bcd1d54af59e23abf1e26859f371d6a9688c70e2fb23e9b21e255f62559f37312b890228ccb5e8a3bcd2ab711f96867d2d265e8ef29623cfacf659daa964b945b893c0c9bbeca28fb4a8f356a1452df72f24e4775a4e4a4cbd238f9699b89bab4a55b8f32e337a2bdc4752a476323c68aa16785bceca5b24598b8bde462de368fa1f371ad67c9d96e70b23ec7da6c79adee22b519a488eced2703a3cc44bdcb230f1d5eaddde46dd6d5))))
(b 179
(k 0x33c3eeaadd1ba654a4e356e5c4b8e66aa666d2d91922a5ba394a8bc4a8b1533c50db10add6c8da3764a7889924e2568558c6dcfd6e2dc518194aa663ed923610dbe465b6c919ec5102093bd059274a8812d29542b76e23c4c5b7522554679716e97169a546c9556dc6467be553b10b76d9277897d1b629799b7969beadc7995b92ad31f6c8d9103aa9713cc9da6544648d940971dcda430a545452a1248d93f6cdc6d2856e90f2be40eb62b61e32e7f7127f5154e748f85d728f36d8b72371f1b6d316f6d82eb6da69978854b6d8a34c9597d87adcb305dcc90fad9673335593b1436eaa33c81b6e4f1f6c8d918d7b9b4a5dc4aa881b495593836881e750369b8ab5bb89)
(b 165
(k 0x634a5e74b5b54ad893cb697652563ce964aca1c3c5bbbcfb7cd442dda63ad5a16e49da6997886c552992963cda68f91fbee25b21e4366fab71bed347dab4912a2a4a1e65b225eeb6297124e48bc46db142de86d9d8899b7cccbc456e86d9ce9314bc67acc6dbec40dd7331ba58cd6375668fb655b55)
(b 185
(k 0x4ad3f49c47d1d6a91f9391f2a28fcad3f49d96152d90b76fb55436727e53e3a93bdc9f8e77d95377d2c728e76991f938d0a853f47db32f)
(k 0xdd12775927698efa5a4c62b2cbe8becbc7dd2d5e36c54b9596710f19fa9636d9697c349792f62a3e4bc97b77322b64ce4ec547c97c647b9336592f6ee64e2277272969786ee66678927769868f72c72f1ca6992f6ee6497c7c9993b659337b9271baf7979c449ca5ced3fb393f7b94b97c37923110d1b389b388fe25966253b199b6d2e5e33cc3a3c78b1599998d938b692e22a7339d1b70d9fe44b48811b3b9cc952185e2a13224ac5de3b334fece56c8ececa7cfdee374adc6c33e9eef29e3ae7f0fa58ef34c132f172be65f510f769a963152a1aa6dcc8aac3448ad3c9688db25ef923f2710da7bcc7795387d2ee331))))))),
(b 73
(b 131
(k 0xef19e38d8f531f71f18e5c897b3c75c6cfb6a863b7da2d3)
(b 106
(k 0x14b1426d43a952d252c6bda461a855ae3252429277190324ec71e6cf13ebf2aa3ab0c42add4248c59adc9587bcd64697b3c35e6afb1761c64e7d94f17f2759c0c4f606505f60df4191b6d5a1b6b320636e32711f6505b6ad1f635db7291b6e34eb74475ae4bc78995691bb1d4e8f11d23d1ef691ef1d4a856bad1ad1185d893a38c52cbb5d2aa33e4f352055a32c46cbcf768b9c578a7ba498bee9625f4bc89b9246f329f27508a6c9ed253493ccd358e9231ef63095b5a6b510db91bcc076ea08adf1670a236df2d6e9ae9319aa8682d51864c59e555c625c4989529f3598b3dd22ab312068d94481accaeb3dce4744f6561265ecf75897d2c28637410cf56d55aec5)
(k 0x4f4eb1423dce23c5721aedb62ba44a959638ad5d83be7a3bccbc5ab5b6dd2b22b49db8d9e495aa282cf1de566064b43a59f4b87a578b1772972d74c7d765646ac958e33c6f8b750c57d05bb0f276123a9addaaef0d51ab0f98ba5ee4fc62dd49f8d9dbe1e26c59b7487b1646f721f256dbcc3ddd6679b6b78c72465be7edb0b36dbbc2bdee2ded76388519f0d77a84598ef7b8cf6d9035dbcc3f8af778db166c7206ef2cf23c5afdba4bc6bc0c4fe06db8fc9c6b8aee3dde36ca8936efa98d70c79994b9ab54255764cdeed1748598bba8abca88b3658efa5899beca0c8eeaab12977bcca094b5070a54c6a991a887ba576341ae9419aa85ba35c65b1cb3b6d8b1d)))
(b 61
(b 106
(b 140
(k 0x4c425e832b0cf6ec9c33d92265b26289ab7467b65435905d64edda086edd6861434195abc49e921b355a1c942cf190b7a4de3276ccf4648bf6e8976c8d9af8a7c649e93dd38e7c5d8c738d978c7e4f2f)
(k 0x16d2a29924ec32aa93b9c315d73525249db24bd2e2df49282a12fa5f6d25bcc4d3e4f3d27a49e925aeab252aa53e4e555af2f67cac52ebe57c6ea7e864bdae11357bac97941a1b5d8e3ac6e8dd6a8eb5c9136c9bca7a646ca9c35e96e75b8f91e2a71ca9939c4ad5e53e971d67c6c3174b7595514150d9e564748e94c5665af31723dd92a71766295ae74ae9e3ad2d13f431d74f1d63959f5597ba46197f23a2ae1ad57490d21ae9788cf0df1d15567a6467b0dc657cafa64afb0db235c1be6b1d1356bc34bbb0dbafb282555414ba4e1bec90b2b12a6c51ba19ed924eddae8e7c29434cde238cdd9aa86b21bf551865763a5aea295d05312fa3e6b3434d55e2a62fce7554d527978a096ed50cf93b7437ac367b9def23))
(b 130
(k 0x14b31431de693b9c43de63159e75811e9f1d29e53e1ef321e53c87bcea69b7797d1de53d5e53e82c914112f33a7c74a1852ca5de50e1ef374b54648b928648de6d5be94315f23a9a3e53d1d74b7c778918d5aecd5423bc9ac8c6794f7d8cf8d8506bad591a863a2e46793a4a58e9519ec56489d252e90b794c3c69c94abe1f3f2fa4ec8de6dd)
(b 94
(k 0xb76cc3c46de249e56d71ce2dc5fa4db22bd3a2ac4ad42d97786aabdbe102b74ac87bbcbac0de6dd29e25b2f35b4f4294f2bc2bd92bfa092d2bca7d2e3a31464b8ca094fa5b3de6e91aa1e243de6a52eaa16c8af2e4bd9cea1142285de79a75ba52c63c6c73cac8dbec958d987bcd8a3746bb1426e9625e2069f4b42871a755ec974df48192f1cf032bf1b6b95f1e2f97d94f7494b1265655e57e4a9ec0cb4cade71f)
(b 118
(k 0xc31e63cd7edd1ba274955b8b7748b792863a94bf21e52e363ce4697adc4b69697ba50a4bc42c6ca9c3c6ec8d5ec915e25459c3d6e374c3add8e0e70f6184ca94dd5fb64af8fbd38d74b93dbe887d4497d2d924bc5fc6c2febf0f6c9232830f798812bc7dd2e3ac5)
(k 0x3ccbe93519eeb57b54958af64a34648972973509726a714adbc2fd4652d5e6b94b45df5aa4946ae3d592b23432b4bdbc408d55285facd3250df5b2b717d15e4d6971d0cfab8cf92bcdaa4a4a5a5c6babd92e9142192851415f8890e69364e9d2a2565fa15b210aaeb242159e4d467c9d729517e33e4e255b2d5578a105f5bb253add0f9778fb186f36c8becf4e724ad50d7cfdbe4ade657cd0a5c79dac57d66a626477dd495bcefad95b8df1ae566be40e4ed929e27ad981bce3e50467bcdd24745f8e76bc9c33dc6f31ae48de6d962895085acafcac8ef648955f877c0caecd543270936485bb250a21542d914142c75bac7)))))
(b 79
(b 181
(k 0xb706bbbd92e929e61e4630d8ae513572b74649e2325d23c45bb5450b75de374436fac9728fb0b186ba4285d249dbb0369818b89aeb240c56ad759249d2b18aa8c8da6af6dd9c968bb192e58d9351d2bb1bae57d8d71bae9878c913e4d5d2d5056b266add77d2c6b8d77882c92ba50d32ae74315ca5785d65e259254432f546d8fb69ab47991b2a271698ad64e24d294f12ba5a585d33a95a88d330a6db4ca5bb59)
(b 193
(k 0x38c4fed250b7421af1aa8e75684cbc46ba52a16291b36d036eb4c38d8a34c71a52c56ebcc568d3a9be4d298a374da394719543be96dd4a8950abb5252c527f510efa58ef94e966a39443dca376379d0a5a5b8e4a43c38e9ee921e3a69eef1a7cba6a4a6869fbcc699296ec9ebac9)
(b 49
(k 0x10f042aeea229ebbdcb12e910fae989a7bbc878b726ac9778e921edd123b4b6dee38e4af31676d9a1157890f755da5bb271c626ac95b842b2471cd5bb1d16e47daaf9)
(b 217
(k 0x12b1a63149db6c631d3e4998d79d8db18c9c779357c8d39387293b6dc74525b727b3b2c718d6aed9250c5bcd63611b559356bb4df63a61e5f479ba439592dd77d2c6b8d111968df46bcd6aa53cbf9395135b5529735648265c6d37ccbc5594f49c9799991d55a643c6ec8de650ca8c3c4bd546dc9c91bcd9236c73b4c06566dd8ebdc6291a50ca8aba316489ab4df325)
(k 0x3443773252da369181c28dd23a81cc8890a2ad689e35515a5a5922558b311621e6c5408c5e08c57888eb6da35114f79a5e374e9a5cd43cea238eab25534494de267670e92a8b1cccbe1a4a4325b6c51aadd20635692d3938d527e5a61e4d646f77985cb4c69b55f24d495d244b8b7779696dd9c99bde3a1d33312f2b103206e94ad2f2f0dbae8a16e8a4c0da7271ca43c918ddb4ca432bc5eef30d55b8fb69be47186dd4c525420d5c6d3b39697bc7493a1)))))
(b 181
(b 113
(k 0x7bbcc63a6aa118b5d85d47542d923a16f5f1970319e3ce1e2fdd2102685ae4581e657648c67afc5bc6cfb16767c0da62fc5baa62ff326b1924f57e8f2be43e46f31a75f88964cfdb6ad23a1b2c721ee54582ede30f7995d102bf6db14a9891b3d5e5d444eea326a3590def763951246f37292344c54636546466f19ef31e6a8c0da695)
(k 0xe92a2d307ba558e33c4ac0da60d69b1376f206d3196a56d89b126b734c4ac6c2dea70f728e56b8712ea592575d0879e95e40da60e58ead06f4b90316f4f07381e2d7637cf7638b772a55d2c91923cc3ce4657b6d6e33c65c0cf3172eb172db6997511da79e6f70b1a894335d42d336dd2d51b6192db4d8bf0c96fb1c95aec64b6d6e23aa169b64878a778895b4dd635495b5c1aea153b4dd22dc53b5ca7ba4b396efb131bac8c79c3dca49c8d90d9a8b721e91abcb2c921ab116e3aeea25d963ac4bb25ee17ed79ea05b6c5))
(b 193
(k 0x2cae50c575c6c6158ae915a2c5bafb10e43c4ad3d7644dae29f2f728cf1d3291d34f77b245d8b4b3c4f59ea16e92d1ba3bc63cb5d34f12d77c3cb48d396a87030dd77869cc53550c8c5a69f3f6497d2970f0cf98c8d3f62bcc818ad15d73b25a628431d42951de6dab5ba246d327edb62c9c818dd9f8ef0ff571ca50df62ac9ea7ed763c6c6984ad0dbabf16edbaf84f5a7033bc9fb6e4e4fc67cbcbbbec898cf5bbbe96d90e3638c76497d135b7b944959259ca1e7532d95b8f11622c532e315e678998db25a6f9)
(b 205
(k 0x12d26b1b2fb2f1b66e8ad1bb1f19ec5559351aa62c0ca4cada7270e3112ddb494a145aa6444c8cf32df58af31be40ca7b3da655ca6b3db67793f16e878a9cc64653e7ef7262a1c945a6d61baef2d2e9a7cf5e653c4bdcb1b1ef0f071cf69e4d65ee9143878cfc38e9a79caefa5b249d8959a9272b5ce32474a549ad75756a943297512bb356e94b30b3562c742649ac8cad6997521e43ca6c8d6ee50998db4ca9861be94f6fbbd92162b71623ed32d36abe49690f1def35d418e8665cec65cfc8d84ab75de3be1f4bae8b7236b6a9c638d37d8bf778c787d0ca785bb261ef305db755a54d4a2dd330329e37471c96bf2b2569385a502b72d2c9afb6e7a764a589969b8c3893db78a58fec692d9)
(b 49
(k 0x1811723025769ecfc8bcca88ada597d303912fb51ecb24569ce254a6a847194d508f74aba5aa59c95e0592664ccd45bb1d17264592225aaf933216f5f594ae90f2575f9ee464a4f49eadf022657da4b64b4855ab63e2e4dd31c50b55e6544cccd63a38c5bb55f2374b49b4a8cd4ba85bbe6a3256492916e764326bf7592cf4af895e0da5b3b924a326d24ac9fb6cb493f64b764e394365aab747df2364c90c9948d5a4adc4d5aa64ba49ab763ba1)
(k 0xaf8e9ce24f696eab4508a19a9516d45d8b7508e52ad530229725302dbb289515f12bc140cf6d2d929a375025b474ad2394a94b2ea2df6a4a46a39a88a5db4a5d466ac93022f2f39a981989773242bd9e72bcea2c527e33c91df464da5ee3664a2bca4b6cb38e7a797da4b4c5a450cfeba3266add0a7b3cb3946bac5938d51ab5347c799434cb4df25a53507d6ad263a4c462d0c9193f648bccd454e4731bead2f726a296fb252064fdb6365ba31d8a4bc4adce5d56781d3da7270b96a97564a3e4c4ccd25a6f92d29a8d5256a12cecb2c6f7a4c7463a1))))))))⟩⟩⟩,
⟨⟨(b 107
(b 95
(k 0xbf145428bf196fb4890716625d7f0318e5053512b4d4bbed12f516a5d4b916a99b08cf35c9ad0c5d68323a28bf126cc941baa3c5fcfc4a8bb127baafe9ef37a85194130a5c65923558cf7993b5f92b227392cf2d29b3b4ba449a863a1d3b5587ba457e4ec24d04bec4c5fbd52e5a5650b37d0fb4d5aa256e25493d749cd049912ab12ba2fe9ab92764d612fb11e3dd72cf69bbc4a8bf34df631cd37b8892365056a9b08955afdde3bc9a895a0a2484acde6dd)
(b 144
(k 0x28ec71354a8b514761a6cb49219f863cd69ab7272d347dee236c734daee717e35c8094554ebb39292aecb68e292316bb3935a54eeb3f9394d4acae94d5bcfe423ec80a5c63acc599ad5acc5586b65ae9a5864ea9a6c6b8b0a5e7e10ab3a6adca6953598a9d359e4b5f6d39ab6c17347b08a2c6e6a2973946c96c84909578d8c77d8954bcd56e2cf032434f095a7beda6ef2ba25455ace3be875da38cf9393f55e42dd)
(b 130
(k 0x2dc5b94d4b92767d7458943ad8b71bf75a6d045f84d66edf5b8b70879bbcd9f3f16626dce4d4a794d69b7c9ab759e2a679272cf27f6b26a4d68a2de7f416dc8c5f8eb4d8db6e95d2d39328ab0cfd6f1b16a21e9a31d2a26c5aadd7e2bc9ab4dd647c292ad9bac53f1174dafdb62adbafb29e679357d89731a31b3fa49614acec9f941a7a8f3927e61ca6cfc64c069e2fc9fbec90c6e873526a5c9614ac8d6e2246fbcdba51c49bac2eb45a0c8d36ef)
(b 102
(k 0x31c6b9356391b95bac9393512eeb6b84bcdcd36f9bb03176a696246d7e1133518ac76bbec64855b5d75b8855b5ca0943959719da6b995d51e17e5be968b2423266af59f91b272b734e02ef)
(k 0x9f8bf8abac35d2e35d76fb27e4044aadd7e4059eef2062ec9dc1c4d57f03112e76b903206bf27f1b1a6cf759e63ec80c6c16ea39f8b780afc9d93b4db3dde851a650c5abeca3c0dd63adae4fdde28c40606d30d36db7436e72d712359b7c519131be7dc38b71bef59f93980bbece214919417d94123ead0f2c58187959842d0602db27e26db6d70a0dc646df1f62c60618e90bd636eb3322fc4d96b4ad06462544bc4e7293bbeeaaf2564acadc549a97514761a0cfdb633c5067edb161126dd5fc6dd6266d74ec8f9eabb1ae1663154ed74b8d7559615fb6df6574b08dbae9872875da0caca0cb42c2d7a4cec8094b2d75da0826d968f3916e2c4b7c545b8b7aee1d1e2dc4ad3de634e023d4a1ac2b79fcd5df17)))))
(b 99
(b 112
(b 158
(k 0x1492fa396bb4731a634aadb67e5247d98dd0d56733b33255672ba975b897da481ba31b3831648596ba146b8c2ce4b29daed04a09992aa593175d5267f2128635ec22fdf6236d7ae8e52ff0919b159c95d1eb7f153d68e7aece457d8bd6d867f35)
(k 0x2cc48592a319ed320e3353fa09371d73f93943287552bb4190dd4959391f76d25a4b50b5d1af7da389fd8454c72d6f5a0d7c5eb6aa19e550aac32ff89aece64e50c4b60234edc576735f2ae4fe7255e4f7525b49a093f14996923a0d5e425844b8bfa18a1afc4bcff567310a28e7256ec22ce870118e17ec37d8d367861d6dcb7f19f539ac244c9030fefb548a9194d69653a50419bec3ee6b3f4287fa7c459032ec9c548e73a97f938a90cac39fa8c4285d5491b14b3f48b5c52b352e2cda6cb))
(b 118
(k 0x4ec64c6c8b8fb64c246eba465a12152c97d98e3ece931c41f5abd14aaeaa474cd6eeb1045af6461435b0b22a5425eb0c9a9bb177d9371862977f64c8dea51c89d9c4e8dd42af49cc5d6e26b7775afc59ebe4d45fc5c8b89ad2dbb571d22fdbb672ba2dc90a86965ed1df616799b749ae04ae8a1b0c5c50ade3650450af43d682add2e4648439d04a0ce450cd48fa8e12d71ae2f64727)
(b 113
(k 0x284a5c1c7494bce8d7b0bac49e963a59631e0e35ccb41c6bbae8235c65d0c53e96eb8d9ec4267249c8bc6dd6b326a26aa383b3cae8a2c6ed65744fcc493390a8ebb1b28b3b429391d73f28ab50e6c7a393f236bf17a4ee2e41e96a331e6afb)
(k 0x25b347d8c752c51c5e3660ca584bbfd6e2f44b97b8363c6c5ec8c32cb0cae67032ae4fd17282142bfa5a2e5dd59354f93b282297179a86f9dc6d96fb7a92718f2b79a12d720e28d7e47c90bec678737d82ebeeeebf698731f6506bed326a48657072821f7415d9070e6fb69d1c99c4c91917704e645c51cd59695c6dae51c8dd24286eb41141ba97954ce48394b7a89722ecf9ccd59ae911b6591f848bf2ba51e6632e36d717da4865a866acd7488a95367ba4438cd65851d762f1b7593f2423a546237170c784eace62853ed70a19a8a39f84f122976bb2df6e7))))
(b 95
(b 113
(k 0x1652c34517e286837d23628c9aa543cdd285838f726e753124b68e4253f17784e246bdd6828512b357d927189a39f337a250bf84e16829aa149a95a28efb42a56735d)
(b 118
(k 0x5949cd247a91f3d6937d25a47e7246e8a504a0d84635a6f5bead463824abc7aafe46246bf9b8a11ea28546750937da15a65ac4ec3dfa6d21ed4aa16b896c8d9e1fcb3afc3e966343455f96ac912d2ea4942a0ecf2464ec74cb45fc8d0ad75b8b72ea74d3cb39879dbecba9757dcdc9ac25974d25a2de6e4dc7989bd3542e9839410cba0cdc2ce8f2d0ea1d77a4b69b357d94741c49e12cb26e3cdd27962a4d5de52ade735d)
(k 0x28c51c1c9ca947d94a3ecbe4b451a156f4d1f628cfb429694a8fb2d26b4be953b258c23c7df675a6b4cba94142907196756724e6eb4f0aa5d5ea4e59741a6b34b293b9c8e9266f51757ad06fa10b415ec778859cb2c508a3ce5defb14735c1eba2833914669beccb212f31d25e68a5044d64696a1ca3a6c30e8f166d3b3cedf650c74cb4b3cec5bcfd96ef2d22554a49e825ae465e4508afb5a9459927bad05de48dd2284c6a944b88f7792d1773bb4a55757dbd69ad7)))
(b 103
(k 0x50565141508dd9c9391396d989de8ebbad249c93926874d04ce8c97ae655b3542835e66f50897acd45250a5adeb411be62c6bbd5de849331df4174ce52b6d11e5274a5a880a95494d50a36c65d24a4bd6eb7d0da1d2f7a493b1676b1ad7bd3d2a3d4deb2c36d664dd9ef7077acd2b4b1de615ce4d4d6aa5b7099c8b31b6d6aa49f8eba58db7b859a0597718c83926e2c43a0775a6d24e31723a0dc42276b4909a33faa49c7ad06e22fe92a51be49c9fdad663a4eba7848d5ef5a0a56eb4d)
(b 113
(b 91
(k 0x10924e3128452ca23ea1456941165b4d173a506423dcb2937a2e74a0c870a6d283712c25868a28bad9caa47247beb4b6c64a0d967295)
(b 75
(k 0x5ac56bdc3ee978510a4fdee3ae4f752833529641f621ef3fba87dc8ec227454eb4579ef419c864ce4726734b9adb41ef41a38e915e4d4a3c5e362be4ebf34cc7758e915f0331e0e34cb5a1431e6e4dd92f72671b0d7bba7f212c22853a142d3428a1b292d909619fd1c3be969c93fb0cd5f75d)
(k 0x1cd0339915259a2bd4658c9306cb7a8f73334b56cd4548c70bacb3cd3a584a09e6c30b336b4d5a12b5fbac5bb6c26b175f832e36eb24ecf0a98dbed424fc72afc7da8d92e7202505ae32d929d2824fc67a1e4e32c6db25461d71b1d64fe8e9addc758fb698b76dd057e36c69bed62ad42d744cc9f8fb50ec53542864884aaf135d4e8d2aa45548bef49b357a93316341ba92319e32d0e24f0727edb5fd745f967c28cf17e45db635ba9092823eed385083b4d9e5fe66aa55475d5c5fc1c9fbecadd0eba6d2e24fc2ee26baa9199a08a5afee2aecd55b21)))
(b 119
(b 91
(k 0xcf32c72c1c9f91b8b91b65baca293928a9cb3e46f727272c245992122e26ebf4fdee2a5433b2c65367e5169650d1d9e0f59fcec9fc6d96fb)
(k 0x25c4bb1c558a156b2c56b4c518db5f84567875c05a62dc8c8a15db5c568f75fb3c6b90993b4d522dc74d0c9a9438d93972b6c74c1c72a36273779abed92851ae3a56e37c4bb4dd6584b97da54849091eeab619096983ca5c84b4d5a36d722fc448cf699145f9096d93f13b7da8422aad9e424425b6cf69aa46d8877488762465a8df613750bec50c8dcac9428575a6e94245089da8552fb4ad34748f50fb4d1d24b69b5d548f50e23a50b5d27f4d649635c4958a19fb4b551a7491d35d27ec6d356956c84619275f8ad12ec327e3966ebf7b8a31d2bf8b8c76f94d272b72324ed52fb26e8b92784b6d9e28c679758b9392fe12a96b8db03c06aa35594d5fab596a5))
(b 93
(k 0x4249a8c752850bec7db5d2ae935a8f89550a2e2d596df08b9ef5d114409399a88be649fbdebaad428b39998b93f7bd754adb)
(b 112
(k 0xaf27efb35a4d51a1fecf5055b211965054528375b6979505190e57b89fbfd9645c51c245bbdd375d4e9450f5cccd49ad04a289ab3eee5d6a622f47c4884cb493b4ca3272f7a0d7446ebb21175678fb27ecf7b8fb65d355a8534a406fa51d411eb3baa9279c9430e34125650dfe3de6fb124e49cd6d066f7535a2168339ae862e7f71147672fa0b33fb8832cfd52cb31a137ba966e226e0d5ff3faebde9aa5)
(k 0x11907baa60ea51f65355a5d51f23e6d29a65ca6a8682fb4ab4c9a94b8d94d28f67698a698774a55de8f889ba5964d49ca960e30b751434d20635aa08cb9ad16da8506554a82556721c4baaa69aa57ab5c2fdf68c865cdcb1adeba90941141a5d14a0dd41a9a5a5ae248eaa2166b212eb4d7a97d5045d4baa15164ed534d2ab391425359651df75d52851964849097dacc8498777b2d6ae51d2176a58394d2d44aa362de470747dee3be2e5748f95d74984ad0978190340ad596df))))))))),
(b 211
(b 107
(b 162
(k 0xcf156e91c25ce1e919eda7c2c709d31319e3866e18ecf84cec63885a294942ea2256e1a9855ba42add232dfec72b659e9e5a6a61d373a8b84748ff3ad8e2ceb512753709df5e25d7f1d656dfec72b659e925aea225ea6e1c192b2cf452166466f5117a3858e4ae16284cd5ad3c638977596b285c35367c6c9594ba89671d75354418371a78c6b848dbae92526a261d78eb2a642dfedb0d18d91b36d66e114ae9c18d70dbb9bfd4634436e92216e71d7510dd4c5d95e508d1488975eb2c3468a346a2214a8a8692b51652e345b996f2378341c66dc453ee6d3a4cad9f2f)
(b 164
(k 0x54ca8c6d050a1678f79bc1ca78e9a5a8258cd15c68a58c69c2cb5b46a32f)
(k 0x1534bc9b8ef83907a08eb186e997c3c6d8e71b3492922f60b4197c4c508a175951709513890982863dd463d0ca8cbdfe1a6af21e386d6ab7492b56cb4d4c97d14b58d3bb9aba997385a5f5128a3adb63adce7e885dd52fa8a57af3b92f0e19b90725a6c87c14a78c7b588597bfc578715e9135fba70653c3de6e3aea70f1d7070a7b86d229f69ba907a294942ea36b29228482dae8a334a4c16a32f6794f28aa78bd34b2b0bedbb1cbc336c659ed258ca49f1b8da6eb4343e831b1fe17a13767a4d0e263fc50bac74861d7d0e36364a0ba50f296eb8596550cba8baba57b412eb4b1423beea61c69dbc89dd6ce5d6d7493d24ee92316cfb58a4b4e366dd97bcd465f15)))
(b 117
(k 0x9d256c10c18f8c372a0e37e363a48fb8626bd23647c6da365e1f432a4cc691f49f548ddd4da21430c9b2f4090f1de9bc544ad9f1b2963a62633e3633474b0ca989795b3e5f1fa48d721e44dd31b1e6898cf8d8e997c7d7aa5)
(b 97
(k 0x47eea35cfb2f1b66f8ff5f914979458da2a4ac7bced1b153678a76dcbe3f4925643dca4bc46e8aa16b840e6f076faf447ca2c8e0e454a2c8c6b9b61858e67c7e5e3dc6963f4951436ce64258f758db44a28db6348f8df1a91125e3bdfbd9a29c42665ed9192e28c9c0864cbe8a6db89452372b25f1525e46c4bf5b8d1a93b1c32f1c31b3e8eb6cc7e923643f6a70f1663bd9e32dc2285cb2f19e3be8b0721e39435b865e386371f5e8fd2321ae3e75c1c8486b7f91575c6c4986b7f81d2128d0a27d67cbc4e9913e92f11a711cb843a8e13091f38af5a2b52324de3e11f72af56a5146bc7c978e18faf65635e862a71f0c7cb88d7088d84cbc75c1da2f9)
(b 207
(k 0x2148db3446c65cbe3e46e0ebd11b8f91b38b44899422ac57a32386262be3699689430dad16492f0c78dc3c5fe5e132cb8dc7c8d88d9ece3075ebb45052f878d10bf7b8731a27174c3c5e857b44e3071feeb8d94f1b6748b8a666f132865fd2eb7868dde9e3ac9963c6c738e923872a6463bacdb39cbe3ea5)
(b 77
(k 0x3e5c31b2263ae374326e33e362b3373a75391c1ca9876cad59839159d9590fa5a8df76d46370f08dd4d6a52ca2c6dbd599552474bc38bd0a5a4c6cc690b76daea252dad88cbc958ff29f1fb58eb1a70743e8e4645a8e19b8bd87c7e76634ddbb46957a465f21375ac3ddb698d94329fc123fad11fa7b44b18d1b5d44d6d565fb116a466865dc6dc8caccdc70cac91c2cac8accdd9e2f4a2ad5c31b8f8bf8cf81c7c67c8cacc6e0e344d689d30e5f68870c6c8fb3d7aed2362a6cf1465f68a94b890ba8971d296b46e8ab517a1fee2d94465f9d)
(k 0x1cabd1865089d28c6cc3d7aed22633e5e3443a65e36616a38789d1a2d9759711dad16da9451477d46462a242e8b8b50db646dd617b058789d1b7131d65661f1b15e386370b8fad48f8eb2331f5a8b5d6866d461620e3663eb55e840dc452b34528a2c2ce232c7fb64708c785d1502b52065156a2d75a4648cda6e24ae16c925e4bc918e58fad59637cb5879810d34583af73a85))))))
(b 107
(b 183
(k 0xb5ee48dda4bae849192395911a396b35ac08ff9f919b5a23734de5e384c0cbc95dad4b4de2622c5ad8c8f977e697f2931f32f75d6da6377132e8397334636c6f693792574f2936bb9cbe3e6f477b6470d3c8fdae276535a3bd23236eb1fb572c89d1c24aed7e92ca33cd2ba60fad5e8b518210af72cb752cef4b5895dae0e18459859914dac13b2724b2f797eb6e341)
(b 199
(k 0x47cbcf1493ae26d1c22eb2f698cf12b97b863e53c5465ecf74af48a91325f152f97922b6b45b448998d93847e4f6936857b8470a6e20f693738da9a6c97aea49dee28582d319ee95e870cfc4596b3e87d48a6c9d97997bfc97ba5a22a72728fa522b5122b7585fb49597b8c8ef898e92a23a65b132a28994f97c7ca994397c66e64ec85d3d2b30f199b96b3f474c2cf48e968937d6cbe2a4bcc5d3c708e124a771f18da7cdc646d632b8dc0d4e4e7645e9c1317a725effce83a6c72fd6e945e86d1d295382bdec8e985dd682711d634cbbb845096ba4baca4ba62a4dca4983b994969baca98c3cad2e3071ae18f8cf7b96717f2b36c8fa82e122ae98989525ea112aaf3dc50bcc6094967c264f05)
(b 207
(k 0x53c5523e47d13b59379391f52cb5d3e5fad19a53dc5c59ad19f15749ab2a38744dfe49c55d9e6b69f2f1965265e5cdf293c6e3f0b232636de24fad25f4b8f9d2227671674f9b87342c47ca7b4e4e6d1c89bc7d470db638d17c8b4ab79718f439bc6ca5814ad197d263e3ce6f271b646dc246dd3132a8d32226b64e89d2c8d8da2f69f97a273738dc43a62a45468da45e8ffd6913a48899138fdce176b33a7cdc4d68d1bbc163645463c7cabc1489a0a46e3f4f939130d18dbfcd6c168f9519a0ab632274f29644ddf1516389c6f1636ca1c64a1c546dc6c46ec71374874897a5dfa4bdb617cc5b1e871b05da4c55fe1ddcedc48990f7eeb66e50dad227850d3898db8dd260b41)
(k 0x4ec569f2551f25a43b492d619e53dd353838b4e5c65a44385a2c70ffb9a6eb58d82ab44a994fc394f9ba978d97dc4a48f70d2395e438dc73a6947490f7bbcf0b41))))
(b 123
(b 207
(k 0x732e37f20634c70dc6fe992b230ee30f0c9282716b8d169c1c59b6c678db23ecf362cb5891f61592850da47c6dc1c64889cdf9a85c289bd5d5522b591cb2726e31e871b0e2265b22656252da313b88e51d27757a49da26d858bd2e32f1df0736e83c523e5c65e47c5663f2f41e0631c4f8bd77b4c58b2c74c1c658b8b8470c6d5b1f89855292850da15616ad6d88d10f4c9541cc296fe5d21e9936dc5a3ad12a30c59c9c6dc4d32164858cfee92a491b66591f67a156239477c3c6991377b2c3978224c1d7a34c6d1378f937939c5a365)
(k 0x2ff092cb03067cbeca55477d951f0f222554709df655a861c7d3acb11117161d94a0d156adb2d620e6d16a444ab55b898dac90f564257a321f11b8d548dd178ad885ac3c6d874c3d9e36d4b6b22ae519e49e1ed921e25ee95ec44a1857c9e1e44c818cf70c9c9bc2e3e33c658cb276cf5a91f6cd249b8ef6593769af42763ed197869ba60fb128638461ba4a349cb5c2e3e12ab51de34e3ebd13ad19791183e76ca992e212f4cb3c778e15599d63897a659eb510b67ac6ca237710b585e768a8534a444cef052a2232733b1fd6897b855317170c7c97bfd6a2e2714e86d50c8fc1cb4c6c6c88face268df1477a370b1b697d068aad))
(b 131
(b 183
(k 0x18d46c8ddd4709dd25e85608851c26f55b13e2913badc49f9758591b5eee3411322229965a0e6756a675a25ccbcd2489dc470b458365)
(k 0x4bd952365c65f7b167cad0c938ac9c4b8b065e4de0e2b46b55b95133718f9c75534a2556a4bda26f42f52bb1428cb22234e3ebd14a296d6d14c9d94448994f293cd8fe941324916b495e846b85a241cff4ddad24f491493451a1c31f5ef643b8d0d35edd6639378a8ff848a71feeb1424ae4e236271f70a54678af68a0f196086faf495b0c2857a295322f488b06572f25707095182bd7096b74c4dc76514377911212cd97844dc267cbc978eba1c6f1642c678c18acbc3ad8e3ada23ac97982c7a1c6dfe22654465b0dc230470c4dcb2f9b81d32ca88bd89b8dd253c60cfce92132729e30dd2394a4b05c2544b2b459f2f18265d0b15b95688e9a1c6e3f75))
(b 219
(b 91
(k 0x1c50ef89d957112724ecb3626c4d71f29307b28aa91f8990793d94b591b8c8b9dc68bc5d696523624f85b2f16b29915e48d96708e12aab36c69e4147f97b70c663651484dc4e281928e44e2d65b2ad2aa123d6d55fa61446d24c292768e445563e12b1f8988d232d11c29597eb46f84a874c2124fa47cecea51138af6ca324ee9c4a5f148d836bf65fad26e03337c892fd6d94a58f333c8fa9497b2422a0e5ae268d9c497a67b345b89192969513b879557163e44e0b85353495c6b2c1)
(k 0x42c56a9238eb285eb4d89ad71e546696916ba5c7ca7c9f5a11afd19a23e99d6af47391ffb889dfc9bc6fc239f5349ac8a5ba47fc4c52e5f1f28615effb48e0b9d699bc6c6b55e36e5e18e738fc9ee2564b98d17f8bd8f90f82c6c878c78f90f1a305a7c9f2b7515a4be3652c979b4a596b2d69997f1575b8d14b897a19b1f20e5c5b237da271ba97124ed12a649e0e216cf8faf5324bc8995397cac1c92f46897b966f2726e1b69ba49735e8d7256cf136c74ac7d822bc8fa132735a6b6e26c46da36932f12f133d18f91f2a654fb3c138af5c765))
(k 0x88ab4979c488a6cff2e24455a695955c4e31f0bd17a858f9079b8f71428530472544b8e94e247c47d5e695832f169a0c9e0b650718f9a241c60b475a07168eb5fa2f68246cb5e061745))))))⟩,
⟨(b 141
(b 107
(k 0x995948dcc4386eb412074d13f7086ddd6626b46d8ad70dd68238470d948b91b7b9c34116351cc9b4c0851d34323849fc8c9de24ded4450eeb4d19e75909798eb6d8609adc3314c8930da4d1c22649a35f7b511d6a18eb4986f7087d6bd348486170cc55a1f56a2bc84909bacc4ba8991d775b4d44bc9d53e8c756d354ad12127948494a1e6f3c1a892b2561afc9b683ad5f67bcc3440d5e5b5c3c11e640dd785a091b2624c756de9796b6d2a8c24699ad529ae2bece97c0c818ab27f6d68aa2e1a6a54c18c355d8e2538352de66d8bf8d96b262535aea728e3ad4d9f9539894d9dbcc6bb6e1250c50d9cab967bb89755ceb529ae91c26062fc439133535198a6448e7e31dae44e62a11ae2af5b9fa769895791a55c35d)
(b 122
(b 91
(k 0x12f19681b7c57931849ded91358488157b6c77877a554db394a614b5cd662cf09340862d1)
(k 0x53612d31314c94b86b3c819a62bd036f83ecd59e29cb3708e52ce98b4ca6b5e12c125e4244bd357e30ee1153a6c2582d104abbd9e42453b3cdf60898979a6cbc51966535830968a94989552ab579789f26b312067e2a3559599640d352526d206546125365e9707184b05a6256c1196c72eb031a6505df096b8c715e891c25355197ca461accc4845a093fac9ada697527f5913184d04da27f599ab05b640ca692a4be62e10ea6b6f2a88bcb06630968ab4a38a9579470a760cfe5e25edb6793113fccd649fd5459a4c3e966af8193f52c409ad4acbce0859aeabccb778d31de59c57d7d8268cfd332ab2b27e346af3113f5f93fac8d198cbe12d9))
(b 116
(k 0xaf14b7296625c69cd4c392c5665e25f559aa4cd718359c8e1ac11a22833f237576d8d712b5918f511222cd0221c60b5d2a135a33f16631cda34d2b41142167233333fac995566a335868c1283851756b82eafea24fe9aa92da286a33518e1bc46cc50e4edaed1949351bdccd449dddcbc859b1eab3f26a5d5a3310d1c1d365ead)
(k 0x10d0a39ab3426b5197ab460b64df0a8ab65edb2ce5657e26b5925b4b778c711e294cdac95927f672d33b57c0c578b3289621b4b15289ad655a564acde452d2b4166bbe1a34c60afca18868d156c0eceaf19a60d2e5228495ab596848752ea8132ca0c5c5193fa6c25b6d725657c93d64568cda8cbe062622d55f036db0cc49592b3279a8e5335a634dde4c4cd0a57ba8e5213559bbc779a9288e543850c0ecec127ed12ba518411de951534d6094d68a94368a8d3d264bc4abbece1df351e75191ad44bdde5670a3bc47a1ca5acc77c8d514a8ef35cacc8e6acd86897cd4d9658d12a4778b3b393598ad5b6cf))))
(b 106
(b 172
(b 225
(k 0x14f077de6e699891d8ea61ab79a796da5cd4508c1468d709977bac60c0db221b871b719213332772b21261e6a426962134f0b377e1c84d2c9a53eea42457b86678956d54468e542c81aa5b2434c340d9a1b642532eb11936b84c356d643074a10faf6c93b568c6d9c56d5456b5c81a5c35d5b1b142cf95d2430e96335f2143a56a90b1c3773e4818eb8d8eb99d7c7c8b159d555b51)
(b 211
(k 0x2a453a1431d326348cc355242d922fd4264cac9a31960b9c658cf86885759c61354934582cd09968875d655238cc6cae92d92ea54662544bce966a52c852f26ca8692d5)
(b 204
(k 0x25a67dfc60899c8d8e23c465cea11ce49d1f0d09560b8d9ee50a7142d567bdc6bb6c3f8ad2cca587eda5444aa8453acd1a179d6b04a9cce323044d582a112ae31c6255aab367b8458a36525b21c296a5582384d7599351c6b12cd9eef)
(b 190
(k 0x1c92f261cbccc49ad64c3be4d6d7ec64c484d26978d262594a5e36b3191356799daa9558c8c3d565649cc58a161d566648c4c70ee1a5e04e08a7eb4998db858c3c675b55bc9550d9b6f047caa4a1c2eb37519e4c470c8e9646c71b9468ca6bf51)
(k 0xef1df4d2862e6efa68efaadd49a8cf30f6da697f2fee11d709aaccc75875bbd7e17caf708c30a6397565d12aef678eb2fed7132cf84d2c84979a78db307092ce3ae1240d7e137091528f679775659c60e06bf2aadb0db6bc24303559a94b1534d2ce9ad54bacfbf8c3d35c115553c2caf955c08aae971233eb33577d8c2ee97af96725291afcdb0d772c26fe36c6da3457e0f5609784d5596778a912ab129652efe5d16625562ef67d44b28c98a1c0cd6aa61c60a5c3ae12d91c31b31a5570ecfa48d7b3ea32b)))))
(b 182
(k 0x1292ba2b6b2c71d6f71595f9ef230b3478d55f8d5166c911e52cbf770954f8d975afc9688f75d9e9e26ac1a388d159c5d0498c64b989f2fb17a0d8c25683512fa2dad5349f34b8dbbd2b1de2b57e35d75578bbb042fdaea12beb303)
(b 167
(k 0xe113ed532475b343dd4253d566b89aacc49a846b898b6ea6ad708e32634f2834b75c6c6796b7095d534386bb531de33de74b32268d466258c9396398927acd4cbbd466a52c3573351a0c8c5098b53553143411c335938af56646968a31aae19dc0ca0903578ef6590b2a2e31aea115e7793371ab5c32b)
(b 187
(k 0x53cc294b65c8ca79673676393a8e5ae973110967afe5a69e386073b071c8d9f331fa33cb6a9e36d9f3b2ef331ae2559f2d848db4c46dcb4b39096dcee0621b2d1096adac98a3c4990970b2c58e5adb918bf8db70ced338de2ca79512a35d9198d20640e475d173aea3751988cb055b4d3c425b7039d9312d34f18e84c8e6753)
(k 0xb119e7292b6bc24db15a15f2332448ab53246d1630457b549aab65648db6e1262386662be8e0d6e19592b15e9717d1a3519ad3c71b861225b09819471673b8e37095f31657eaa5310257eaa9917ed184ccc4290b6a88166877d3d1bc5cc4a7cb6eaeb2ce3ac2be775f8e370cccbf8cfb3cee363bc56a6a4d6a6284d52ce95a08ef182d7a4b865616767a8e3866b272c65adc32b2d657cee0654493b845f9c296d2c93989aa8efa895149eb33551e470d)))))
(b 190
(b 85
(k 0x10f192cb19661a1232c7c8f99db1cc387b9484bcc578af3446cb2e123dc72b2d8eeb1e63ada3031fa4fc91d469a2667694909659192965e6321cec193cbc238e7143514bc3dca4ac7bcfde642484cac8d90f8b92b618d957cfcaa87cdac94cfc9fd54fa49c9fd2d672f75b3c13d5a588a330c6195187b94526ae33e7ea8bae5e2cc1de7eeb8b8c36593f24f570b32aaa367d34a093f518aae66770f0d1282c187bae12db151878eb0fb0f2f32f16b41ce8cb1975733a4fd9dbccbca88676a2cb2a2c3a08cbaec3d5a0eb8dab4659934115b332aa544db2fba93f1ce4ff1a2b6eaa8de44fea35d0a8b2c59b255b41a6919232db2bb0f1761e55e665191e586ad142f931a33dd69560975192792b25d6824fc85a8c3e52e1)
(b 71
(b 167
(k 0x39465a9c758eb97b6c52859b2dd6ef2b24d5b668c0c52859b242867ed918951664da2baa5858659a8a8d2da2cf07232cacb266a5a5a2e1)
(b 147
(k 0x10326aef0e561935649a2db1de50459d74c35685acd549166956089f6b44a8739fd749fcd59206960d55a2e1)
(b 207
(k 0x40cb3d5ce0c3ca88b6d6466d45267054a33468b84a7b3ef238457c0c66c2485b3eaa22ec314ad11a3576d8af15ecf1a2e131662d5e36586db87cfc7291b678d1708e181ccc305de40db743286256da3bc8598b99e049f879b68dbaf9ad7ede6aa346a32f)
(k 0x9519eb512ac931ad10ac9f59e61b646d8cbab9411adccd5498e34658e164d761ea18db186d91b63e5de1df4970b2c5af1ac9236d1e2ab4a49bd32b49f68b2d54d121ea19959594b97d243e897b3c97b852b35c08b1cbc9ad94a5d647594b2cf2b87a8605f95c24d6f665f49c69ed2b3191ded91b649e8240e76a18c6d5e5f492069faae1c2b39793fa1cd4709bd1f3ed978f99a8cd29319aab4732384eb179aa955a0861dec18f06623252b0f2ae4c498b84aad2e1ea1f66bac1))))
(b 116
(k 0x10f2542867631d9633c67a4d5e1f4ae90b3ea4438a55764bc8d92797a649792f38a5566d51aa2bd0a1330f29c9795786acd2ac91260db1b599ad12955a0c4c92f40acd8e43cdb618848f68165881116956487b0d6971271b13197acd2968ab4536324d55a8690f13572b2484b54e4b44a221e3461ac721ad5368cb3544ab2682b5)
(k 0x72b2c5465eeb0cb75a9c738af7284baccd11564bd5ecd09f97b2dd709097a4c49cec979692ab879dbde1ec729e2be1e53ca78d1b9895a5cbc49897978979dc3dca15e772377f135578d115157a54fa256122bd672f75b3c22e1221f094b875c254e56d8e33c67b946094db9909afbae5edb13e2cdb250cd692957b8d9a365967c94312bad8959d894ab5ee59c85e2c3ba4ccba5c3c9ac5c3b8ad45865ca4c125d5e6dbadaa3549495197e64a598dab94b9781da6d246b6966b4db5d1b23e5ab0b2564ae5e950d52aa9597cd59eef18e3556228d9e798a31579dc252f6d8771aaaf7598703))))
(k 0x4fc96cbc57c3c2a29f97a36534508b565c8c938958699639d425cd1f2f678cb8490915ec319650cb61ee524e175a08af61c9e1ef319632d8e284508b14788f9f8b5a0c3c1f4bacb67bdc86886d64255823cd5aaf6bc0c9d9899394d29a29b7999ab4aa8c6b9e9a61e92c1978cac9c42cfc728c360cbe1e31c4fb2c2b895abe82d794b84919279692d6b986166a5578c9658b325a870a559ac4608cb41c3c678ad96b5e1216621c45b0d82ad2d75f24e2cc59b0e7e2ce5f4d2321ae855692773cedc2db)))),
⟨(b 120
(b 106
(b 107
(k 0x14d29647dee57e4a5f65e5bc57edec3167af94197a4cbf29131a88a105f49a1d9a246ab6dc6cc1892cd476b6d5629c648b991bdc48f2eed09498592a16195f129618a1b4bdcbb897ca7573549bec89a2e324afccd564a4d5d3cb1d040615ca86524ae4a4ae830716950bec5694150b2c3eea2afc7d26970ba4bdce264e735ac37b9412a37d2824a6caa16692f48ca9c94b0c5e6acf)
(k 0xe70e310ea16491f19fd9568ad236e73ad345c84ca85925648bcd5c619ef7544648c0b27562bc67bded31f2522a592a111f9cb8e9a9526a17471a4d9a0eecd1424bf169312f66d558659c66a55e238c6193371ab4af94d5693310f5f669947d91b479c69564cf4838cf5688723e264da265e2c31f6cf5c91f23ee768bb48f931262a1356931273d2f6bf833a86a7232ff1f7d87daac9c939ace044bd2672a2c2e9254c897568f5132552ba9d94a8447ca0ce49acbd2f1764945107ae925979458da5dce30c94d9cbed0c94c8ce778959117a2954a9850c1d2e3ed537d1679eb34838a0c5e5e27a552b27994cd59ec5))
(b 101
(b 187
(k 0x18ed530267ca45dc6c57a263dc2d2d594e04a5c64fa2b37d11394e0494da543870afb9672142bb2af591b61dd7636cc252e6b81949552fb818cb8cac9817b8acd7df65663657c61becbe8c4b96cfed4f83de53812b345d592957c57d9c7ed2c7d89572a8a19fab2278d94bded24a472c8d971f)
(b 179
(k 0x41cbecd455999728e57b8f52c73961d7c998c397c5c83cac97c644486dd6e0e39450444e2d16c33debf290bb629691fb591263961f8b39f4fada971b)
(k 0x12f5c489d643dc7de8c7bd3eaa94d7c2f6dba29591b6e2d145173a51543314c95923e47db745187417a8db20eaf2b2878db55c6cac959b4d7e5226cacca4af95f8cd55c77d15f429a5a08b716e1538b812375924a46eb233f023d6e3ad1cb8da2892a53599a9911b7252e33117f7294a2bc72d7e53454d48b999ce91b7aa5341beb14dc9298c8f7be8cdb896919b1928622edbcc879392a518ea1d2df6826166ad522e2bf297b97b2cf5b2cf13479356744aa64ad282f52bf2912e4a5077b98ed550917153abc949abf489a6a958b792c1c6bc72d5d237b95730e4b5f1298997da5c6d8a52cc32b339226496bf2910b194d5c75d)))
(k 0x13d10acd186db20e4a5eed512f0cfbfc946aca5ee6b1b65c84e944529d446a55a25f44a94156cf59a4d436efe959e56919a7bd05ab510cb568851873d6689726b131164a6262bd86cd25ebdb1c67a2e5044ed355f94bddaaa1236335064985bca62639466b6cafabd86e30c36d959949351871716e5669729d5913226c312966bdd3e394398e58b87394bdc2dd4a4a5ca45db6c3bf913958bb2374b16e4be2ef7171928b74592f7e92f57b0e7ac5)))
(b 118
(b 111
(k 0x47c8b8db28b9d30f3916f29308db54d9423761a288bb6eca55196cd1318f91f7d9412824961e4c45bd163f9d428db18725b09131f6c3246b71922bd6edb948970b792b6dc77d0dbac8c1272286c2551925040ad67ba2f4149c1ee91b7eadc8db9f5a85a295916e46f3b452a632e8a36c8dadeb329187251b641cb39a7abca62648d8741beb145f8fb7e9b63ec53d7cdb282949450c262d1b298dc4d6e29c2cd96db24b0f7394145cacca5251c71961d74838a98d842b1e1e34458632c37d8b32a483adcb0b0db6ed)
(b 106
(k 0x8720ecf152c7099a8830af6b25444ac4ca6b9d5266adc4a8b1538ed01776e1ca7638a12fec526ae32a31f6791917a6529b5d2d2aea5439b157f231422a52612f3d18a3367a875e8a124a2857b3d2be54e6a953b56e5a458cf4a58ea19a959e9292bf3d62a849eaf462bb586fb)
(b 101
(b 99
(k 0x5bc61d7c33e1f1b18626c4dd7d16db094dbd164a4b7c5c5fd7e1e9715e47d1626dee2535d25a5f67a5663f5f878afec45f627292975d8dadcc1845b2eae55e822de3632d1f679072977f5fc8c6189d10ab1c091f246fd15f94b0ca5a47355b9412bec313b378f791cd542fb)
(k 0x18127369125afd5444cdaa2d646d8f52bee318319aa90f23edba288fe74852a6c198891c1e820cbb799adb283132a636eb35f94df4718c71c6db458e38b89918ec12aea0bd54256c8de64c89417a891c1d29cca846d8cf50d8c20f1b73acc7ce6ae3429ed67450a3c8788583b7ab319e505f763135abb8d2b5d12a0bd839357d89aa856e226a165c8d19c3889c8c52b6cc1cd5c6624c1dbcc1d7c60e1e232fd7d8e7679b7690e7678e75bb2e3f4d18655e6a12ac31875f9498712ac38c8c34cca98e3afc9452963af97d68ca61e10b6315fb1c9461c65176d99918e3ed06fd36e373d))
(k 0x1b7652ca790afd5e536915f9295f91d54739251b7297b91ba58acbecafca45071723619292532389df46d8b3142cb60913196c3305c75d091d457a215c63047bb9db639cbd6892367d34669173ec7ec3d7a43c3abed865559e46c8d8f761b34428c1598c17bb6d6f3d312516ae3361e36e722b2cd948c3142bd2b22dc8ef727317bf857b6e0222f7d142cd1b68159c24af76d8b38dade7ac5))))
(b 134
(b 112
(k 0x5b10ca0e74c3d9c9f95f1312e4658235517a0866a7ea594bdc3552e45e8250e527db0caaa9a584536de870ea26c41bdeab2f0aac65ee49596c76089f961b1961ad95561b04bed0d132ae2e2f797c5e824b51f23f257d857b043a8c16596757c7c6095f138dad4b78b1c6e5e58c66abc5394597c5ece35453b0457c6c32d62fba18aeab4b1ad52516b17aab4c969451aa698f98647c58c6c850c158b147184dc6f42a5658c518b810d262a2d559292d2bec33471f8bb644292f2bb17299172373f24afb5590122c4f69a54c8fd5454d8e5e970fa49452d74b647d5ea724afb31d824648f88dc7cef2f11f8dabca0a3f17af89ce1cc3c949cc7deec9)
(k 0x1932f19f1b19212b255d99e1aa8b25226a9592b0da6fb0cd13ebb24ad36199ed9))
(b 130
(b 112
(b 101
(k 0x1967d18b5d182fb2aeae8b73ec5bd058a534a6bec50d065069b5d9fc8c678a28bfb1cbe8219e1ae46c5aec5c6795527ecf9c8be8ad1569b5ad549fd35f71f11629a16f87acab4afa7e4fd9a659e9635749fd350a404afcfd4a2fc5bab43e83eb04d69b6a89b11a2bd0b8125e26e468b4fc4d89b3dadd8b29)
(b 96
(k 0x1fd471aa7394d52b0cc197ba3adca189fd7e32171a3d065f1716e1874316f97ae8d57dc94315863f8fb1867fc1ca43056f13)
(k 0xad0b373d3415b19aa9015bcf4738f50da991e34d5c8e756bb4245ce5f582464a895359c8eba4942e6fb237d85bab6522dd1715b2911e5bd6723a0b54a08e73792328657646fb61894cbcaec8d9ec516fa6955a3a3e58473d564a8b82f5b8af18110ed125f63aa96f2516e2dea64f421ee35597830dcf553173fa6c64d68d39796f176793d09bc594daa939a2c7ca898daac8de255421f7e305e34529a5343c86f60875a6d542ba9586171d6d559f191da5154a21c2a27957dda2cd82c3aac94ac8c30c3aadf64a2ab2f8c9cda695130e6b237d8c32f629ac161d54bed0cb72ae6644fd879daa8b0c6557be93f16f51a6c8ce394528b719789b5b9459f860c86c3afc5e82b5)))
(k 0x2cc266327895f1b3479458fad423e4ad15b96f1736314d5aa84a897ba0c8cc0c9586fb18a2b44ca0c5698d4cadc56853543197d94d16f3b8fded6a464d6cbd86cf10e6788f33c5a68258ca1a8632fb61b549a94fa294f09897da2a4e9eb514fa2b4e3e4d4b8d1460971aae1e4a0ad5ad54619ad69d34f18c9355549cd344bd749c8bbb4e9a32eb33314d439194d436739419874d3c441ccd6a26b072ab2f1425dc962d5874d69b3e464e4608cf28abfa78d5aec94be8cfc394d0a7ce69acf5ac7e1ee7))
(b 132
(b 112
(k 0xd31a6ed0d92c2b5c08abbbc94918873d8d94f93d232ed55bc410acd4f95b1a647d0a34eab255592d65b244d85ac1e3e598d52ee67e7a7727b252ee3c646ed69b3cb493f648b516ac98c8c92aaafc6444857eaa735ac7e5e2d45281d0d6335ab04295926056b5f928bf4f4838b329b3f91ad491b159653416b5f3887da6d54a6a94569c1698992874d29a60ebe57e8f455ac7ca3856d56bf2528233eb555c8ddac3)
(k 0x30c50aecd68ea50d8ad32fab523e16f0724ac3638c3186624fb252771923f1b5d91f1433caedaa2a6c32322d682b70874c93d24b510bd8cd7d8621c5c9195088f5ab0cc58a16c98b5aadc28662d53985a8b75e9c42de4a9954df4a88d9cee3e30c61d0e32344c5ade36bb099498d918b8da3eb55b91f6789948c5ac95875969bb45faa2136c909f92d0cac93b94cd58e41c9e8c9978c983b3464b046a87719a4acf592c72322964a2772912b2564aed8616f430b7a1a2c5587512ed55095949b0ca997792cd4a88cd5ed1917725618c31173b2b3299acf5a6e3))
(k 0x2dcb785391a6c91b4c43d9221494a3ea56c89f62d642cdb22169a44c9fd14acca5411e2bf23e5767ec95292d102c334c506de4d4924a67ec9628c326b2b29b1f0c3a0c8cc1c6d6acb2be3142cd6ebf18a9fb26522ccc5b4e373d25648e827889f2de3648ca697d91bc45bc6d6a44c59c8c95a361475be8e3f456cbb4c18b3ab95f969232d52d16ad367955123628892be792fa613354ad90eeb5619594f4ad8bed6652aea2cc3d559231461accb3959b7abf1f4b56f25)))))),
(b 85
(b 99
(b 126
(k 0x179c19e49ca754f0e665516204b5c26764eacc9e9394e8c593db3c24bfcde76e5)
(k 0xf725c9eacca5955bf92e33d7caeaaa476929d2ba1a6aa0d35d1664ccf7550587b21ee51555aaccbb3b0fe1095fb0cf6256c3136534b8db0bb0959e0cb0879a4850ebeba5fe6a1328b18679aa832b0c9d17e21cbb3b08745c6c5f955338bb266c34591d4e92b8de0cf646c6d95f8dbdc39b2c4a867af97f3cb0d2e62c8e91d0e7552ecec9d1b630e12186db2770fd79e45856a5263b1b5995517e43cba312748e85d50935aec6c4e89ec24556bb0f9d8d09d637af729dc1e692286ba9a93b6542ed7eaa32c65517791b6576565563a9d13652d875f4b9392ff490c350995aaa74aca6aae865c26ab3b2922fb3550c6dca363351ee26692425869a9e4aa93918633c491b9ab24bcc756757))
(b 101
(k 0x8b2eb252761053a25d5b5d31a1cbafae88b2b32946cac8a1cc8bf79b967a2f3293945fbce9a6527232c9f96472a3c9aa844d942f31164cd1b9aaceba85116394ca29f8d5649cd355a534fab52be30cbd97f619dd599e8b5cf4cad564aed)
(k 0x1111121867a4469ac727646b2c8e96a23dda3942d5cb575093526a7947449ad56613c5a859e84de206f21d526871e64a4aa9ed361ed4e5e484a4c3ad55667915d3695a60cf695618be93550d74b0843ceceb2ccdf672422ccea2c3354852a3942ec456b552b619d87235f92148d570ca486ba5d65b74598b1b957e267211b62c6e52ceae79afcbb6b91d213212435d2fc4bab48daccaba545984499d2a30d5ab563b9c898cb0cb5dbc8e513bb3b2d024d49ad7450d364653472cf48fdf43a93d76a84abc75aebd)))
(b 101
(b 193
(k 0x13913bccca4a6a524cc76ca7326d29a664c0e7462f541fe06ed948b50ef87bce7abd29a674ce9f460fd2c5c08c52524a4bb3dcc95b0ca2256b4f29a6143e9456ae5c6cd49a8a7e370a32a8b142d32fa9d629997688d90c944ed7a4f45ebb4c54c93d1b65f13e3b54e34d668b468bf1a632d765fa7c34d7625d169b29655e6ab3428ed18e26a874b95426c8a850c3639a66d5694f494af94d2af5f998c39dca443d873d27a686af355094f2af33243253462aec3998a19bca49485991ce53b5d)
(b 217
(b 191
(k 0x4ac4b8ef18a25d6a5d72cf44e56a3b503853326d13a27432869754ee4214e43d668d12ead9ed742ce7a4c8796289712f3d568ad6c56b35)
(k 0x14d29a2eebb3329f352a6ad8e5b392baea9e2d4a78dcf4a58b34ce524944eeb75d9a92939a59d7b5d9c86dcec3cdcaef2be576770f19684c6c60d2f2b9edaccc93b494a58bf0156b9dca6ba6b4bf9092ff5a53f0285243799a8bd26bad2d6721dc8da735b11b6dd4c9ad3ccc9adb4999bad7c2cd1a2fc79acd0a6b55b5d9e89a89d79af47192910f1b3091f2cf062d5e7ada697c568becd456cf4c2186d30ad309ec1855a971869b9995d167aece484cd443d873d2bb37598c515baecd41b5a659cf6366645908d5389b188c359d7427caeacd0b351da1950a27462bd94a2c958b3576721671b1a618636bd1ca38c8dacd1a56d767a2b418ec41e79a34d7a236b34287956d748dde66b0d))
(b 229
(k 0x18125625c799fd74598cca06660c2b34de9b1d3026057a4fed276499983f9fa4618859fda479aeca45357a2b455d36850b3229e6bb3927278702286fa6c6aa554429847650a3ce06ba07442a04aeab4629b18691bcc8c59c926f335)
(k 0x12529e53efa92cd4ae8bd26b990772ac95c73d2be2fb6b17b5df48bdc8d345a6aa4769a29abd0509b6fb699ea72155629554694d3694d94e048d90d236c5c0b1b799a8ed17a5f64a132651e6bd486d33d21a3d325ca92590d541cce44a4c0c967b3517a2f6521b62f61f81d7d34c3b927229b29369692734d4093f2438135a9ea73e9ae937132cafa4908b55aefa5d4b5df7224af033d16a574bcccf2a26721317735518a4f7d3399297d31b390fa6e49b93caec25662cd6b810d73cd5a2b70959de66a79))))
(b 95
(b 110
(k 0xe51e759136e31ca29cd4a252e4953b7d13a55d0256513690854d9294e89ddf50d2af4d409755848d9851252c636d75726b3f2ceabd35231d1a5948e59e88dd254d29b29d08972672b10e21da62b43997d2f1b1615d9294bc3c394aa8d92f699fcc21842ab1c55e9a972529d11ed3ac9572d24eebb2927f1d15d4a97d3435de8cd44a6d23b63b4d183b4cf522a1)
(b 164
(k 0x1da6b28468542616fa4ceba57c4aabb37ac991099509969b29167889579bc74ae8f72d8f31bf632ba45be8952fa6517da686b629594aa865234e2b3512e23462d5c5fbcdca6465339)
(k 0x6911ae30ee8929e31652e8935188c734b57aca84889a5948bf9a929b491a27ebf55e3a9114b5a86fafc4eacc77aedaa4744aa858a2d43191bada1c4893b50bbce36594b23e2351f731978b69d9c8e89d27623e9e72bbc598b52371d319394f49cd34bfd26b6876585ac248f1739e8b35a8638ea1caea55a60cad32d23b63a9513a43d362cd2a478c4496fa60e9a0c5691968d13a267d31ddc9249e8ad26d8e137091da425666b1114d91d59a55a64249d25657612ef659844792a2ced232c699ad1a0b335b4e3a91c5839033a126a3a31d18e2421b4d273d18ea46f281)))
(b 107
(k 0x11b48a5c55c9ab5d221321e6ae9b2364d512a1638791321e4a3af18e6052f5762aac8e8953c899559a137289509b61b4aea253a4e4d6bbc6daca696c2a6a738513a2767e50d7453ddf254d522bf26a4752a0d7061ec6bd4ed724cee12e9f7986d275ba123111853235c4ada44e430e0c37bcd226504ca4e9e4944abcd231d44aec6e89d0c29926a898e8ae9644c88896743491273522263895dc8c54214b4ed9ca5a4a31b1ba4c749bc4c4252ef309b4bb6c50963498d36bcd4f2b30612231dbe859c29670f25263765929111e684e2c92b9c8dc8e6ab5)
(b 99
(b 61
(k 0x2eb3d2a735186212d3598952bf25728bfcd623552224f5ca5d6a61cf091cf1bb584ba6cbfb96ce1cae7aad249f8a7276db218db30c87aad2e57484cccc08c3dfcf5ca4fc6dc249dc3d664d4c0cf4b38db26b33408ab738b349d2637af292634aeab4aa8d3102b5a490e221115ab0c5a95d618c75f92cf62bb2b2b52e4d4ae9bc5758ebf11b4089da4b6cae873a497f2fedbaac2567831ca4ee3a57e4a624509899bc94c0ca6ba654aade4aa99543d76724e4cae345fe6e8db2a046d795df472c86925f4c6d24c492e72567559ad5c4e8810c3afa9d2e57c53ce4afcf5ca4fcaece4aecf4bc8bca0707352f2d396b9d881cad2566f3)
(b 73
(k 0x13914b92d84508a192d642d6b33516a4ec47a5e6649484cd5ca20623552565767238e7a4ae9e4ac71cf48bca93521e30d1e9727ae5af93a10c87b9487ace765753d16b358debc94a72485394093912f554a888e2486d8486955c6d64aaa1a58e423734bbede66a1942ed2e59d5426a7328a86bb832425649dd5539c289dab37d2bf559293f1959cd5490a86ba5646bdf439677559ad5c9f8b54597f9d84aa75293d8672729d0b59bcedca4d494995ae9552ef3)
(k 0x69332811024d42e92532ec53355092c86aa1b1bcca44f5cb3b9aa849a840d845d9255a8d24cd26fa46c8dec4d2a536126a2d64a204408be2224260e237dd2d254234c4e8a14bccc928690d681af99969b96aba116a26c1cad5ca4ecf889daa8a5662048eacdc6474b097d9a97d3282ecf56a2cc8e954048d32a87b1a6e531ad49ca7426b1d2aa5eaa8116a156aa4f4c0d744e84e9dcc62052f5519a6433890f638981144698510ca2279ad44a89f2d623554c8aac941650f3534a39c3a9093b949574dc5acee4a26688a1cabca66b85242646ba45443d7c43b4c425cb3b9a9b932b55929748885ab0d2e4ecd334a9d72a554359)))
(b 91
(k 0x67486964aa8ace1555bec944cd67392aa2ce660a35f17eef729618d99d88cd4dea4a2abbd2376940cf4698d32fa0d77d59f4281a498527ecc9852c8f2f052b55306b386b22367be92baad263a584c5d246667632e924dd264ec59b4ecf652962669257e6e446675592853dcabe864b3f44c0879b29a9be91fc4c94c4d267aed26656c3cd55615666a26e223899dc94ac8f349276a79257283cd2623551a1e6b5a223c9aaa9225488a4463a26b335c6888d24205a65263a222a19a996fa4d4de8d49c9599aab4448f26193969a569ae7)
(k 0xc71677d12a256723b64b5d0da69469a56aa256b2196bb0c39dacebb2126e27ece6850234d9657c4a872d651ad311d9089594a75862425d1a161a05760babb1de751354fa1477a557e3b4aad6449879175661667926a21d87591ae0cc8ba2705351274209591b0eb35763a842a8930db36a444f5b65e536b36993d242df06bc6e7659a6d8e5f86d18e534db3b2d2aec449b9796dacd8612b3912a48eb22169231391928799ad745a656574cb4b845b0c69d649159c84509394a9390f369a4822c86ba6348da566b4d7388d0324f4c281166bb13a1840ca74c1b4cda8889127566c313acb1b6166ef48afdbaad)))))))⟩⟩⟩⟩,
⟨⟨⟨(b 175
(b 172
(k 0x50456b243c943648dda0a54668c3739776e861ab48b8fb61ddc34f3b31748ad375fe13edb2565055598b3c989612639d5b6825842de8267e2c4e93399aaafc6d98baa85fd56ee504b0d5467e364e8d0e96793160867c9f62a8a85d645ca4bac75ac4aa8eb678cf96c9caa979d88eb33acf60cc5cac5166335f6283631a6505877718666682162d3342a367cc5d230c4de62fb6d8dd1a6cf779271d3311a717192ab8c9a8a4f2d72c34d8979a88ad1d61d6cf32b3475b9eaa3eccf39c30df6db26ee564d345e6623adb633dde4c45b57e66662eb0cf498a1b4d7eefa0861bed92d5)
(b 158
(k 0xe93ac7adfc699416dc349d8eb0d5a8806c234f479c94f1b6fb2a24a9515eb961a3a423caaa8dba37592e51ca436a33918a37dd2db28e434b0b05a62aac515586b75caeb1b620c4ab0dca345d6fbbbafca98f56e895093bbc35d230ce97d8a7a5ca0b3c679854bd1dd63141476b6294986d8c54df73921a48eef516db341828d0b1aa9393170da0bcdb73f17a6646097d508d0ce4728e57af35935d428c90dd758fb64d752a334698cf74af4698a5afdf667b74c1868fb286792da33f161a761918d3a1d0469b25aaef)
(k 0x9311b7f8ef798d37db74ae92d7d89694f51caca9c8e1a28e625f434e5ac9a6ba4868952c30d18164d36462c4a8d365a48ca7adcb78a0ed5d32d98b94568c93738d4a92724e93139668fb98ba428dd6dd2d64c5f62fdea9cb94818afb9646a1b6d8a5ac75877cb5f636cefa1e74428b1bb94f93bd539ae8df24e262eb699236db142ddd2282e94992350b3466923578794699d545cd508ef14327aab748d8f56992334dca48dbabd869510ea1d58355177748e97289bb95eac9a6d64988fb6e9474b4be94f6e977818d367c9c4045196edda7c6dd65acd394fb5e14a6cb45feeea3cc5d255c96d0c69bac968d575b3dde12b3119e2aecf62bac75bd475a3605d62b3e6233e5b0d4e496d35cb4b)))
(b 173
(b 172
(k 0x30c34d86db17a4359243cb3e2c6196717b0fc5dd58a434a6cb5a6304bfb145a8db80d366ee516a404c5901a0dd4676aab50a1b3d35a6334d296b35acda0b4c4ab5aa131a33e0268893cc8d1b7d558aeb25a304bab552d678b5202d575bbc628d3689752eac76abfc2b5a24e59a5559212b71344504da5d632bd0a16798b58cc3d9e825d632cd8694b13f4137b9514230cf2cd35a19a9368d558a1e5552847d8a5255cac92c62ce1ae92cdbad069ae9)
(b 95
(k 0xcf0ca9b282ad0a6cee1e21410acf23c3442bed8a19e912d699246a30a30829b67b04579414393761beda6225392770d2834d0c74729a12afbb787362b2451d422557ed35bb94a3a1e576725acb5812b975a33d9250cba9b5a652cdad0c50eeb991755de1d9b4132a2828dba8c3186c71a71316ee5bed1e1a0e567df4397231307b729923eda62265d70f0d66d069ae9)
(b 186
(k 0x28451886afcbe8bfb397567c9da65f45d6e293a168eeb16e16e95142cf6089bbed9268867d0539282fb19e5d7170d19f7d62b945dd9a22daaef0e58690d668d3629412de2631486a868ee9)
(k 0x34d555f4698d373885648eb6280edd6c10a0c9da6c5bad74a38cf19ed37494718ad328e5a682c972c3419379192e5b783961ac974d347f90d18ac918ab7728c9193131934d748ff112951a62dc30e830d74b34699ca50452c35d2c93ee698a3d05b636c8091dcac5282d5baabc2d5822b44a86d86b344a99ec5508639cc283493c94d2d70d12ac54998514a61a5542cd19ec97495d14acf1423ad864345f4f251e1a5967b142158a5d4bac3c9bce6ba2569ac97290d3245090d21aafa49374ab05be40cc1282c909f21f01a0b15b759))))
(b 159
(b 172
(k 0x64b6cacce4368e51cad1b2d54b1868d56723aca1bec54b4c9cb96b2b519e16b437d8c77fa722a454bec625f6adaa8cf19e61c61a3d9b411a35574941187556d9394b4648a568d55cb0d2963be7e3a4669914a9615ab74c3aeac9ac83ad59c4ad6ab6d2e22d46896180b4dd65044aeb423d8633da787748eb1d77f182325a30f4b43456aba8e780cddca27675d54a18e59bb25b74d)
(k 0xdb1e70d26f230a17597572ccc3135d52e6f3b266375d727143758d33a4e52baeb2473fa38618bd67cccdb1824cc2557ea16ebae4e1f73315549e1add36e77590e966872af480b056a1baa11ba43dca655be12ad375ccc608dd7d8dd22eaf6dcdeba3acb0b9475c9c678d366879d0dbe27436e65b73786d049d96524ea92d3ad614a3b4464a82bd8698b17b2730a2bf5a12a65552ddac90a3758d5ec356a32b23b6ce475893bac64b943ae4e93a592729652d92e51a6e737d4223c66b4c9b8cf60b949bb7c64a1a4dd4aacb6cd1578a7d04999532c34191a5a16f479bb957b4d))
(b 177
(b 172
(k 0x1b90dd08d6ea56825e592a4b14759bd2c3ada0b546688d869491d7416a8ef2b2eb5ad941e5926b59a3ada227ed15656a33c43d92e505d5fbac348c90ba8d154d0ad75a3fceb66b44394d233c67b9449ef2ebd6d258a314315ca705baa91ca594d2d186d54679fe30c25f16eb17518bc3759417fb36ee2a4b08956eb94a08cd9999ee9878cd09559b744ab5467b25de1ebad3fc255baef9fdb49b8f5f08b38ff3a74f2d1cb3764937a08738cf72d4eab4d)
(b 158
(k 0x1751a672db4778d5b2eb44a96a39495b6c95629532eaef2eadb6ae14614dd6a96572af4316ee968bf699374adb63cc30acfb5caddea9d747299d1df23ba879b56ca0f574c8eda43c3addf2baed1cc59555f98b7d96d34c64b746dbd65b3b)
(k 0x1defb6b49fdd462e1472c4cae8c5728c544dd24fc576836d6ecb4b38cf728f56f867c355d6ec9c748a0e152db69412dae549eea26f23a6877e2c778cf728e989c8c3aeee5addf2749d2c7494d729bd13f6edb4728e510b756eeb43a59236d8a36dab85a089f9a7e4f054d2db751b6315ca325d385a390f2b6db18a35451b16ea33dbb031b633dbaef37cb39619198b2eac387b964e61477d752795abc939237a89195196d05a6127aebcc96966ef28efb6e90d2a234e5b5d14b7528232466d06474d748b4d74a093764d34a09413d4b4cde9b230f59190d6795d1bb7587c9dcabd)))
(b 172
(k 0x2fd0259d62a48b76db342847fac5d39d27e6d869d25ded51d54a859dd6dd146e919e3761ee5292dbd690f19e648e0b0c58ce0d67274328630f174922633da76766ba4a49779bb6e1a2fc584b09b4b0c057e34c62ef692eb117126cf69bbdab750815085919a3a6eb491cb012eb9d628b8b24e93163a61e9bb6e1b551921930d668ef6a959335ba3a464bbcb3b775a3bc58f92cd21eddb88c518b0d0894a96742995628896add692374b0cfce5136ef80db4609016a96319fb88d3a4dd45ed442f59b8f748f51822d5938f72886b24baa04b7d2475c05b74d)
(b 158
(k 0x1691037733c336bea30a375b7475b7c315d6e917e574b4a8c75afeee5d4b3d74cf2fa326badd87b946d8ef8790f5a8db624695eb0fb68cf2ce64dba31474937bbb25b70f16e25dd23d46ab7475b4dde294c8b25b51df8b6ddaeba3a487b94c593f7a8d516ecdb28d51d2c9aeb6e1b2d2d6a390d699ba585be33c67d1dd63743752b5d17b0d1d654e1e5961a2baf5b097d13b5da1b55de22c6adf475c346097716e8b6a95164d7428dd6c56dcacbea86314bbb95f6614d9891116e2c56d86dbcca8943286d3ba8d3b6bbdab23)
(b 95
(k 0x48c91d8426d76f528611f7591b4c6985dc3de65745ac3c4b6bad57791b0ef91df428d87757db74be8851bb5d8784bd75ea34cc3b34255a723a68cd26e5f6cf2b1a63369b2d86ba4be92d2fb237a95d193750aa5ad0ace88518addbec8c3d4cea15932d879371a6f51eabe99fb5c8c7ac9e9a5a50f19f4f4cc938e9a6cb61ae5)
(b 186
(k 0x48c91a4c5b5472dad3918b31754ac8ddedd19a16749afc49b3c69b542bb67518bf5398b77b764e33e5aeb0cf12add759491ba67d9e665365a374ba8c5698ef6ebee46e519a43c86aec34d42cd9698521ea15f42eb6dc2b14bad3646e9)
(k 0x254335832b14d4b95d29aaea4d83270fb6499e29b2d2570d66ba46798a2d35d29a4b61a9564b945b8950e9c2b35d6df2a23ad8a2ea95b6885be851c6cba9ea2fe1f2721ebbaeb74998ef21ae91777fb7e5634c51bbc51ba4255ba53592e51aadf918325cb0f939434dc40869c0e9a3a57d52834deadd4a90f1bafb19ae962999101a69bb031beef6ac8c628c5728d386862c8db634dab27baabcba8c719ae9a18db9b8b389572c3c5d6aa868ddae8b51cac52c2dd49bacadb6e4e33a1df677a86ebd61e5ee875d0f5b4aca3a4fb2cf432ee325d30faea4e5a334ba90f729b6c51b4518ddce9691bb750e557c3c5d5baf5b6a564759))))))))),
(b 124
(b 113
(k 0x12f16a4b5d66565f591ea3ac91bd6fa1ead71d6ba19e2bc91a257f756ad046799d5a8792ab6b232e530acf868bd0d5a0ab4a0d86bb391923d52a53c46e96f5296e51432f8682f673416acd43d57e3ac40c369e4bdca4bc56c359e43c5e5434710d59cfc75a1f4bae90d1ef799a8b3212f51ea6ad5c2cd922b5430fa0c846b8d315da0b5caecb5ea28459aeccd1ca5385559b261e2cc86a844a8b349afc5fb4dd62cdb65c454b359f3d)
(b 106
(k 0x4246dc0c64b5c6abac23d42a3a5a3560636e4651dd7410cb809671eab913ed575d3c9792f23c64c25aa5e84ad0428ae49588f11f2b7a89b1369f2568797a85ae25453def630859e85f4a9555ac0498ace35e8e24d7e574b0cf656a175b046d9634e4b3c349792fa3bd42c72f66b6daeb31661669f166c99190111e9512ac9212bd6b846afc6b17e27e8ea175b9423d8221450b057a2644d96ac1728ad15223d7259d5a2d4978bc97a1d42cd7590d1ee29aad10ab397b35b626c2e65e3dc5ecbcd76328217b6397a3daacf)
(k 0x26aaf27acd4342cc59cbd92e515e4f556db17a43ca0aec40d9691aadaa2846bb3c3193b6590d1823d14d8794125e1aa16baf49a8b55d682d5b0a6c678cf6092f2eb0f21f536491914d97b045e89eb054226acb64dbdae1d753196c96daa41de1e243570aa2ba539e853a0c3d662aec9658cd2c49690a5d92d65b25b62cea113550972bf0e6c116acb6f93d0854aacc4991b65b041a859a774147af41950d256825745752b414f4ab92f4acd5825a4afb5e6127639566774b4b48cd869699e8abdee9a39459dcb61aed04abcd57aa110a2a4fa27aa95285d57aa52ea52ebb213025a6ba506eb3d5084ed04286baa55387d48454a9459e425d426d767a8559b25ae53ca5d74326bb39097658bf5ed04758cb64cd5aaf5)))
(b 112
(b 101
(b 140
(k 0xcb15ed5196176135d080a8e7229aaf988a30e2af1539cc26ba32c61d4c36bd682a51861fc6a95390c25365f8a523e555532165b04a992f6e890cbda64c44dcd46e8a3a9ce58acf)
(k 0x12b18b232833f10b3d27a21ec5a0921bf83152f6f2ef379fb2c628c52de4ba14caa36779e89f23f0f18a37e6e976590f28cc311e4f58b2d26f1f9792d2be46e52ce29c728e562dbc62d7cbfceca98c5bfcc4a98e5afce462d061e394bb8c5729692aec5a08aed050f6f2a672d7e6e394b1d04a0c3cb7b0c6286b15c2fa9ec6cf9787718a31487b995335b419bb3e7e0974da14506ae7d09b6ac04908a9a6cfc2bd9ea0a7e39672c591bdc48ea654ca9953528c16add4b395fbf8c5cb67f5d9c93f18b7d12e4b67f5da0941186e5116cf25a4b50b5d2bad59a8c1147bad54c0cd4b7afe55e7f5d1695d6df41908870ef6f1472f29c2aede970abb7cb46298d52b5ca08a5728a9aeb0cb7a723164d77ec597b3e7b09))
(b 86
(k 0xa7141c8941578cd9ec1caa8dda093d8d85290c5773635682979bbdc3358647e1e504d72b70f4b50f0920e2e55e0979bd75ee46e135f11e5e46ace4a68cd5295709bb4dd5ab417b94d29b354e4336af4184c8c2e59a51c90b0461e9a28ea6cf0d5d6d74586c7418493726cd347d5e0cfa9dbd9703)
(b 96
(k 0x3ac84b5c6b99613962c3dee971ce4d4ae86fb394b3d7590907762b9586214af2ab096bd7c7b9ae3947b98b9cc3d862423967a8d1ee2aec572d546a8b1e2d8b41758c39bcbc848c5c25865549ea8250716c525ef527add75cfc8d86eace8230dca29ae52ab3927f4184c8cb38c59f86ecfe12294a69e65e29475e1d820c559a2c32ad33f0ca3330962d56ba4f469b04cd0b190b74ba96397b568303)
(k 0x30ca3c0c589870929a5c88f173016a8f762d0427ea64bc315d651aa94930c62bad1a18aeb246c3212d7a0b04c585511ae7102b10a36690962b5c504ded58192f1aeaf91acc9b9390d7b0d8cb3d4e1223ca0d9c628f783cdca6c26de30cb7abcb08c59cc264658c328c5b08d52a6c59cc246a89162abe0609a55434a0d345559aad31ae72c6d52a65555254e6a4e4a0dc446a8229c45c26ab35b197f116554eeeb95b165ecf))))
(b 140
(b 122
(k 0x3144bacc2853ecb1ea4f49ebd542282952c4a95f88f0b60ef553fafd8ad72824d6962d5968f93562b548797e2fe7a1fcb0afe5e2a596d108b658cd9e98a2ab2127a2155227b2f2ab21578a12cf3f1a2c551ccc518aaab451ce55eb314259c59a555e4f59b415f84ad9c24c9e369865555f3305b5f942354aaab4aace55eb35ab74a795519a61d0f4f5f94f578ad085b194150afcafb3850df68e127552fa32d0e9f2aa2359abf25624c5ad553e5f5555fc042353f1f28e12a2550e5f5392b15ddfcc49ab9c9e97d66a4d3e0e2931267f2fa732621fe96875fa8582d3)
(b 110
(k 0x28454d8487907558854d4aec8542c51462856655497a8582305aad30ff1f13d508bf17e23d3b410cd62b3e0e10aa15842488510b4118b6150cf61e8fb74509475990f1762ed7a5359aa114ac934e8229aa14f451d049e85fa0d1c5396950a422d2566baa19ec3c9c8cbaaa92314b5d74d39e8ae8c927abdb5a86832b4b93b51c97832d47679ca6a2f3752ab5da0b24606ce1478117b5d9e9a51077513b9e8a3b3d7682a14796726ac129257e6b33161c3961ae8aed9e42142bd155aeb167b8305dbc885ae95d90e64aa89d182a517a955094d3075d9fd057ef5)
(k 0xa11924ad8b2f18acb0c5519aa2860e42448b147aa85975d292272b58093913546cbc4fb2d8a28c26d929f29c46afe122faaecd48cd34ae91fbcc8542c125e5e61251c97c252e29e96e1d3e304a7a8d7eb310a2d45aa4c2bb7798a860e4654f18ba5a6c98907548c99ad8c636ab2b97b3c58c5f964b39215aa860e2bc96a3ea312f90ab451d3e5e93d2bb2184bd457b2ca596737b5566dd)))
(b 144
(k 0xab19abf1825766ecb25e91b4c2d6724dc5ace61e26f494d65ecf266486824cda62830f6592132c486470f3559edd12e6089eb263e2fc8718a97658d3282505a62fd92f51a630d92c12ba13f6fab96fa0b2e6e65418e8e2d4ad8c561b255e374908c39eb26be871a24f5ba4e4b1cf5932f2822f542978bd6893728e30e7a32e836f26e6567b5f64a5e1e53469cbc5e95316741648af6ec3c738bf6e890afd92f59185a92454b1453ce44da7212ea92733797b2c30e6e25d0e484326c73d1923458b5526f4d979214e45ed06470f67b94518cb23ea35092f5f8c16996117ec5141b08a169b04629211833d5089f64c7dca48c72cf49c94ba0a145488557b2dbad7)
(b 152
(b 118
(k 0x32c62b746593d6ead435999478a55085a95d664e53d8f8b517b4110b3d2bf3962b24b192f479960977bb444f672a96287d0d6534fabd3444bb2c8f0d60dd2e1ae4624ca93bb1592124a696443d746094d5e95da98cb62cc454c84548771876f5ecf542cf27a7a8f719ec39b93d0c364a844ed86f7628bace4ba8774e78a51cf6be284678cf4bb14a0bd443b746ed869e344cf2c347192a3d8c3d4d65d475cf6c333979311ea5d5ba55d8b4121ac5ce646bf)
(k 0x1430119abf2ba2a64257672cf141648a757923242a76194148453cf59edd1962d5ce2d5aa32cbcaada22721fe7ad10d1a7df454d84f514fa08a39eb757e294bf47cae95d9c85adbcaece462cf4dedd578e710d9eaa47b94f53961978875a942c567bac8da421876fa091b48459d057e485ce485ba14151a9cab14e2a462d565ebf1828fa5dd6d7))
(b 104
(b 122
(k 0xa127e8d1ca5a8cd1caa12d69e9fb14ae8b5578c5658c517f53c9adbd8ad39ecac688a112168ad55226b550cdb396772e2c4c5a23467a34642b52aa7550e4f552a1628d514e59ce2ba9ac5aa849595527b611619adbdbf4392b1719eaa45567349b3b15a72f)
(k 0xa126a55b142ce5ed32563165e4d646dd14e6e9371436726f3d95850d0450dd46ed6646df2624dd3518ad518b399194d11464d6a9c97155642a918baad24aa8d3c6cd65e504d526a14f9ab149a935aac860f230c5aa8c93566a2e2ad4d6429ecbdba5bcd9941bb941a78859c93734dab236fbdcb393518b3d538a0b14b1cd69e1246e8a1146d35e853a8c296a16b9258b0d918d139ca6af450ad42a69210ebd50b14294762356a0744934c68ad454a858ac11925bc50ad5a6554aaccc538a7ebd8c6bd2cac9a7992829e8a5a1e6b6f628a116ac56ec365ee5))
(k 0xb32f230e82f534259d422422ce82dd57b7c698d7628d79c89caaec526a4d546dd4be1a484282bd6bb14bc9599a9572fb9917b75a0a85eae52b23266e4ddee325ca29c578df2833d7ac1dae4f4a5872a1e7b5f2eab08d56293519dbb4f28231741b0975a498b9ecfdd71b)))))))⟩,
⟨(b 163
(b 166
(k 0x73b5c9d8d99f8d99eb6c5f5c62bc5ab1c97b3c9e92f679674f65627ad981df5d63ac73c0c21d96cf2fdae49492cd4928eb95cf49ecfdb6c526a21dae3ad2f4cc1d7c7678dbafcf4978c7afacf4912f7598f4f9592b25eb39b24bdd74f10e78966495e7491d637767ccadf3d81a46d31ae524aaa9f3d0a1a4cbd9e4bc97d3cf31e6d935e0659c9d9552ab679ec0c9eae62becf3f6dc7cef)
(b 131
(k 0x12fa490f9e8cf9ab94878d97792f2bf3d4d5ca257556b8d519ee51d6d713d54b66fab726a7594b21eeb136ef6c90f3cc9ed7cc0cd5ca1856b1f7594d5c75311e38df638ca1d6497d2c4d5cb3d8d97537b35918cf32c718c779cf656d31ae4ad9e38df71f)
(b 126
(k 0x1312a6b9cfc5091f2fa576a7239893148cef25b0fa18ab95d50c8e6a14f57d4e7f5927637e86778df2bad91b6c51de57d6f534b61e1c7351a62defb4916e1b6b7aad0e572515e2ddde55cd9818cf3bcc0cfe562a74306cadedf5f1b2316577d87cf4a78d52facf1b2a909767d4cbe93d1527d146af6cade1f4b)
(k 0x1431318fc0c99933263675093365c8c466062a59e62eee1526d2069d1cec517eb5be9639acbc75aee47c3cb14a16b8eb176cf0eedb71cac6d8d30ef1865f7170fa1c96ba4fc6f8a13e953b19c68fc94508d77191fd9cbe9238d4f3166ada7432cf3fac96312a54dbc87b1e16e856dd4c71b4cba8db548b792b167a3bc62d5c9f953779f6af1a6316fabf030c0dae54ddf2b2ba50e4a3ac75df58a25e6067ab7b78a914eeba9c3c47e7e2ee5d6a68fcfd5e2dcb7c3cb7cae4a1b440e872508aa99eb6eaad90ef16f1b728d72fc53c3c2cee76bbec5590fb7aa6ef6c9312ef591af351ae38ebe53d9e3ad6f1b0e5c2beda74b))))
(b 175
(b 131
(k 0x4ac5fcbc63b1469bec678a191bcc6386f4f97d28b7314224b3cabb1d7a2738718b572bb3726f45ac96362ca2cb65e4bcae8b9d66aec7898c91c72326e2cda6b70b34295b63b5c4f5a624e96cf8db944e8d318b2f2ca38e5ecf9394b18a5f68b2f1136b8c518b992fb45978c59eb1ca29c61dd8acf0a2a14a29854252d9e62da2b78dbac3035350a2625e51646a96b91309391a6daaef)
(b 166
(k 0x3bce72badb16ad527a36c285ae4f5b6c71df2fb7aa4639ce33dee64c67afc53f76c76f8852b30d18ed52bb3d30e5564a9ead5b73727a60caecf58e39c49656eb8d93d1cf376d8eb1b6b313ae3818eb2ab2b2df3727a3ae374f2564f5c7032aa556b323c48d521a555aee329e61e0627abea8443d559eeb97b4c4f89331cb1798489c44bdeecf739554f434efb2f27a27a55efaa110f5597b3c31f131b12b698e357c0dd638c9d92f95b3c95afdae55448eaa3af36911d6c719e658cf929319ead5b6c5)
(b 126
(k 0x52ca2bbd1329e36e7e4f45bb6e6f292b656e8e61cb0d5c71d1e0631c48b7c6793b16b855bb6e6f250cfae8db16e3ad8e81cc44a95562b8cbebbe4a62c92df53f18e31e22e33be7b2b1aa34d9e21464953aaa5430f8d16f4572ad471b14ad8b76f89377b564a4c486ee46dd549fb26b231cc399ee715d4db6c16e9f6abbdef23)
(k 0xeb1ca38e07471ae38ccf1c6bfc395da38c2ad5b72312a18eeb628cf16b75cc56a5f65e262eb1c662e63119ecac5f64a4c4e7166e3819317da364948d92d7db9492aa6ef64d2c639032a6cf256c76994f223255a871ad8c7071c1ad67e0e6c924ad5256cf0b592add7e18b250bfc3d6c6a8d55f925649712235530f6524acb2c6f75acc47b8b75f959236f764cfdb646c43b24575ee6482ddef1b5acc5ce2542352a39d8a25435df59258c31d9f250a18dc8d6b3113a4944a9255acc56e2d59ebf728db11ac318ae72fcf98e59e91b0c77d86f67d752a86b25c737))))
(b 199
(b 131
(k 0x12728e759c6938e58f93d18e25dae3cdd72795b3c9e93d718610a1becbc93c64576fb312861a6e395cf5d657ca4937aca332f26f3d18f3172c6c6188da6dd646dcb0f16e50c96b963226f8914761b963efb28651c5aaf65e5ce5a5150f95a4eef)
(b 111
(k 0xb32063ce1e515debd196a2b9c93b5c8d838bbc798c6524b6324a487bcc87cde4ab72a643c1dd9d435e8ef18f250c21dfd920af56e57c959f45bc0daf3d256496de2dea656431d26bd21eb79b8d31268d18e4e55e59cde43e86bd15f4dbac7d9558193787b0c69b5c928a3c0e9623747afa6eb79ea54c68251b6bec46921b445d24d12fabda292b49c8f8255b8ef5ee36724dc4cbac49af49b84907a614cadca3a8a49da630e6e55487d2d375be764a36c59bac929258789393b0c3f893b3a86bd24a28f0f4a9d91de955eade7ab529623f2b17af325b4b11b6fcde8a0f39daf4afcbc5bd2d37948a5abe9b1376da3e1b69b37d9c77a4cd71472767d7797d798a7a58b59bade4ad5)
(b 166
(k 0x4f461a7a30d6adb24ad514239de6187af1fcaf2fc1a656cf14f95b1dbe31c929559ebc471b0c3c6ba9d272e72ce4c6fad51873c440c6b559288346e7ab56dcdc4adae39c98a7b2b142435c72f6793d27a73bce061962964a33e7aab2922ab03928839ead5b71f1ae4f5d639c2f66225f49928959ecad9e256eb21a4f65653d6acf13d75b1e3621cd710a2567349bac4e88d13e934ab8e0628f5d18d92ad4d2cf5b6d3)
(b 126
(k 0x55496a521dc67b1c2c54a4c57eb792cdca98db1e2a715f1bf376dade4a36c9bd1e5a29edf1ab5394c3c565a62f44a9319e88d5ec7c5ec649b937acc95be4c467cf452c44bec644a94b25719cf032e62defa2f44ae44aedf6524ec6a8b3b6d6f479294596bbc6f8aae349891f52a777d142d516edbb386fd4ce31c610fa9a96ba852a6c6a54758d16dad477937a98b7a3b564a64c6992d6dd1e7b2b)
(k 0xb528639d9e6156f1b1aefb232575c7031ce0dba9e3497c656a47c8fc0c92cbc51d9f2b4ad54285ce2352a1e5aa5dd6227a9571895bc4e511adb24ae30e352a746788dd656e72a54928796db557e1ef3124a59c67887e2c38d8d6ef70d64961e2dd7f7d8db7ce6873be898b4e8ee523647ca2c6d962873f21f3147dee9e9552fc5bc3c8d8c6b1f0f3192b6d6b37)))))
(b 131
(k 0x38e1b2f1ae618d312d61b95f64be1e16ea70f367b942cf6f97b5ddf192cf1326e15da9b961a31c5f6bae57996f1cb530a3c35cad38c8f313f379c8d31668521b7d1ded927e89b5e8b2327a4dd4e4f4a994597c8e1a4c6262bee57d8991175f263137583c68b2f44daf1b)
(b 111
(k 0xd6adc8193f0aaa15b929a2d7c61c9c39cda495c73724650efa31c8cdbc719298cb4c46dd658e4745af92524b032531ba590393887192bf1b69cb8c6dc9e6e852364a6dea98fb206f39ba54aa955247c154927ae8d713f73aa68a1b6eb949032c4b7206d792b14948efb98bf0dbb7cb45fca497a7f1baf8db3123ac66aa214325b75b2a73f9b8c7199759196bc0c63b6e4f3d)
(b 101
(k 0x34c4d929b789d5b9a6f31cf271be3e69d7197d73871a745ecc5cb371b61b7234696f549e10db5538b1925e3ce637d8f9752aa6d18f7d18f5d18ec690f49430cc6badf0da43d31be8a1aeb94e28bd1b681c96fa1cb7d0526daeb8e6ea523e52ea63966e5bcc8d4c429a53e66d215be44cf372cdeba9526e5746d9b46baa4aa54caedc43966e6d0e59baa54a2bee55e8afcdc77bcd2b3d)
(b 126
(k 0x3143c9fcef143232fa3164e4c6462961e25ca995562862d5498df4aacf63f0311aef2aad4c8dc651cb9cb496c3c9491fbec8dcacf08da28919b4c9c96aa247453ba4a54a774236479142cdeba21f2926f1f9e9293bc678b72a73749c8e1a26e2bc72bbd1abd24e46451c7e0618f4518f31919dea5beb7c5f53e57439653732532718b5518b7d6784ab957e232e704287350cc5cf0d19175a1a9529e24ae34db1498a4f3d81b4c63937d693d0f7ae9549ea17221b4c8d7492b147bc3472cf51a2dc67a64a98b731e6e49646a5127252b7878b791a36fa4c49b8297b9232a73792e347bc3493cf416f0f92b16aadb)
(k 0xda1b52a2dd0adf27a236a5788855bb6c948eb33ca7ade3650df649497c6478ca4948e7142e398df60631444dca37eeebf24a9e925beb8c949256288516e40cbfadfb68d21acfae88db9c5ec34c5becc66e207312ee5c6632312f8195a36d3b190cf72a546367240e460f64ac51314a9038ccf6aad31036b8a517f92b15b65dc54873a8d8ad721a466aa14a6d3c8915dd1adb55862bac78c3427acf6bb8c5259ee737d423ac4be1acf1ce33e5e39e36c710a26d8a5f53a275ae2545fb15d62149c850dde630d272c573c0c9e93d3f8c5bbb6da727)))))))),
⟨(b 111
(b 112
(k 0x2ebb45663e22ea62ec970b78fa7c8f916af42b245794140ac2919292bf391022ce4741b692f2ab374949b8b0cdf3a57eeb4508565d05da2144591f57cfe42a9)
(b 94
(k 0x6513eb711f2a72923ee390a54879ce4a6267ce5638efa39c8fce529b697d21ef390a143e94b36753738c31e6da5a65632c7f94b8f89b61b8c8a1cab7165b0db4308ff718b7b692795c852a175617c8b7769370f244e371f3b495b8213b5ba9c2dd032bb68e32630f739cc32d3e38d92324586da5d5b9f4879ce20440ade569b0958792b25f135babd0aa10b77c8da46d7d42af44691ba0837a06564e5ce50493ce5e65942727da587b6d07313ba0d849487d97d2eda8512fa5c84a594b8fbb4799378f8a0c4e5ef95b8ef46c2050b3b44c90cad962c33b11b319f48dc7df6a9)
(k 0x2a6c910a48592b7196196f95e895add92971922148dc4c7ccad96215d6a91422bc25ce2c37d88d08d90a5d9618464a2c90887b0d425ea5d6e39c9d93789adc5f95d24227e3ee715f94c4d6e57b24beaf50a242d111f272e7649e6b73ac8d9a246e26cb54b945988fb5e56174768c3612fa1a64329256c9256bd2365865615461ac8e523ec3193712d71b1391892944a573b4ba547c8492db3926f294a91f76aa48f91f273236493b142ab12e5ad42df95857b7c9dce490c7de6514a7937aeca4b6ce626855b92910a26d572b142bd28268876cee26a9659250aa6b6ba95272853164ed2a2d32b256c98fc85c6c7)))
(b 105
(b 112
(k 0x2a494cd4751922cd6e5507a1f4094eb3d5154d3287d28937464598b35bcf4bcd14bacc51aed)
(b 100
(k 0x27a9113948b9c549da4ec4bd3c499325d430f140cc8497d356f1b7c9f4aa8a91529987830aac69aa5d63a42ab24a7be56e9527279652394768a6aa265929d)
(b 118
(k 0x5ac4a93176cdc64c6c768ed4e895578c917e8d5484788d4eacc4d92e4864eaf26e3267aa94cc3c54955262ed4e8bf23eaf17ec94a869a3e655e9293b494cf459c851afb14e5157e24eed59bac5e93da684b93791a3459b0c23662bd11aa97691f39e42cb)
(k 0xfb2462665264d34156da266522241cca49f96d8fbecca950aa1d5ce48434994b288b94a424a67a8d1f6c94aaa4648fb2c2514cb691f6c9a684cc3c236aafb13fb4ca6429d1f224dda4ac7686b4692b4ac7c4acd72f5b92f75836c6449a5c3592f4badc8f89da6b2c2f8975bbae362dcbd19290a745488f7586b16930a5d6e95948ed236f925e4a636b726e3b636cb598c3236b7236b32a44f5222e4da2ac4f532974688d54bb45c8ab4693d4caf4648aac95da1328d90a74918bdb189ccbd1516b39c8d1e4c49cbe459e736d1699dc84aa84bce6d34d8fa55f6d3))))
(b 95
(b 131
(k 0x59cc31de728b913189c7c1857339698e522644cf72f63adc9aa4a34e4e2ec98b963e394a6cc413b41a68e5639537789d69d44a6cd6462274195b2c65ace4ac72b2d6e1cb4191c3ca5854a9dae32cc35d9251362fb254cd449bb0c4ccd5a6fb)
(b 123
(k 0x69cad0f2d2274b4a4454926c244ce259c1f65761a09690a991d069acb2a229dae48c4bb0da630d76fb29a1caa919657df657e3ed3be869c7c92c8c6c6fb31316b74689706616e732a93130b4c36aed42992a22663e46e561ae30e4f5f1516bcae7a3959137a4befa2ce7a8d928a129ca8b0c5b96b6b8d391cae82f5)
(b 179
(k 0x13b276cf256d32d649d960c350b4d0f1bee3186fb1864ae82cbc5a044d82a8bb4aced424a4b48a5c6ccb511a5a0cad960aa2845c9acca992522852f2b69adc938cb5b8cb2a2fb69cc4ba927102973a8f5429a5257011e8a9256c7256ef34c9a8c787a360975bca65655508af24e973bc95aec37b4c53b94cad71ea16ef712ed32365f89750b95324dc2abd49f8f79bca44a5de2a7292a72757c3de6624e786fd7f0f7d95929253255343287dcc929d2d666ac9)
(k 0x2dcaf827c0ca494cd42dcfb69091d7d8646c61c8ea231e27410e248c7a32d4e465e65d439596b78988dc4ca89fc3e8a6d25a43963e26e9b94bcc8d98911f9cda465d14fb132533564a147a8f76488f143231897b92972b25326c49bd146466f31a896b2726117e34d424a5978315e32d524dd2e2a5a6b9898e54649bcc4be8e518987bdca2d7d93297992f26e546fb232fa6e44c6977dc6ca66a652a23c461ca44ccc494cd5423d47abcc63c4c3d64751a09131caef16e266be62442c7de6303299a9559295))))
(b 101
(b 75
(b 117
(k 0x2dc6196d26d664dcafcd42aa5d6ec70da0e735598975b86d2f24e8db3526b4d5cb4c908d2d766a6b4859e91b26a6dda890d3c9aa424de9a30e7a4845b9dc1f652f326acff69e49e8f39095d9aa1472bb)
(k 0xa90cf548f49ca142a67e5a637211762ee361b5a61ce0d5cab32a9892375954d34548c7189a6aec9c86d2cf5d2ab4dc4aa532072e72ba1d2f31caec9e941aeaa50b0f1a63bc3942859a9ca7a74949393a729a9bbc29f29429292f883252df4b8e759b1c1c88b0929d3d88d2832b4baecfa25c4289d7b8e74bb1c3c8392f92b4baed36574a093794aa44e6824dd5f94b1c4bb4c4489d94aed8657c98dbd3721e30ea610a5d9bca44dd6739276556622ec2ada66f1f72adc618b6a64a6b0d522cc991522a53ac3728992daa70be7491f87b0d761cc398a94edb4948df352aa2866a57ece9923e4788f9bb0da6fb))
(b 67
(b 119
(k 0x12f2771913a47e76afce4a7a8b3528a276f53077d9a8a9123c8a2c72a76735d0e5ac8e3aec844b89bc7c1f5be1273759add8e26c9b91b509378caddca2fdb64dc1ab9471a1ca58fe2856e4bdd27d1455094f97a6d764e4599f5534d)
(k 0xded044a4b4d1626396827f08fb956f5f1458f95f94bdc1e71f9c8a5bcd1b1eeaf8e579c7e8a8cd3471913658e516f133f889adebe252bb879271e622d364dd43297bd749a8e32a729aec84a09419c98b9a9d550457eb24a494d2f033524644f6e2ccc8d0716505ee2e6bf393e8db506ea4bc9dc7c3f9ee47ebf2916b94caca586bca6bf1ba28d0dac8d8f7afcdc3cebf3b05127f694c95f8d84cda657452be4fe4e44e4657e57392467988bdae5741093ca516394ef256779575794f163bcc5cecfe48c48e83834edee48cc0851acaf329afcd6ba49d292d649deedb141c190f2a6af16e57d7d3b94bcc62eb256493e26bb352822774146f1615e83afcae7af5))
(k 0x5149cd6454e44deab228723292261cb133f8e5878a928b5924739af95f48c798f35b9594cca5ee3ecc0ca66a9d1321b66a2dc2ce5225dc6ef27230dc64d596d313f256d315ec394853b4e36db2a8e31b6c312ea712eb30b34b9899a89fca5eeaf28257e4a36e4f751ca09963a6cbaa848d94161a5d6e3dca59864fdee975390f26ac75995f2b33536c2db9794bdd5e7d2aa2d37dea893bcc3f95e3951654d7ce6cd6ba143251cb4f2befb2b263712257891b769beca46dc6cfa657acf49a93118e69cbcacc7d3236c549f69a1f434cda997191f1598fa6457e374d0ca196d269c9a9974a16f6faeca4579a5dab8d3b21)))
(b 93
(b 127
(k 0x11f2d252cd3291329d1962a2972ce6d698fb3d0a72e88130cda28450d9c36e3659e4e6592761a367a1a42e9b46d92f699868da0bb49194127b1b4d49d8a18dc4c77b6d962fb2910e07b2b5bd04aead211b6dade8248d425d1425163623657a0a04b4a658e85069a097617494d05e65343d12ea19a932534df619132db2b2d22cf372d72bae969a6ca48dd04509270df234b9237d96695cd5a695)
(k 0x13d2a73511a7518e2ecd723ec7132d390b6a46a7434cd24f6d25b46194d34e44aea87a23bc4d56e428611eb1c744ca1a8a6da65236b4c7249cd68f44aebb351b489bbd1a95196242857782eaecc34a96f15238dd2bb4e94d06b21242f91324ae424e5f28d2724f5c64a49cb8cd086f54ade260e41cb8d861b53295699b6f111a8c90f1f6bb282c728a2359da0b6d0a3bc75b4c98c4c10b0ca28392e897c648d93f91d050adba688d1f66189d65aecbe9454e96b2befb28b1f3688f9b69ad312336955148852626d46b6d32ed))
(k 0x471a626d8e3957e7511eed19e34c31dd31f5b8a9ceca6d161e53463bb447e32856d842d15ea791322cd0a2663e10abf6d89512a2cd331f166db69a344292f12a8fb4d6e215eaa1)))))),
(b 179
(b 166
(k 0x40c81b2c6b92d10ad7778e51aeef65cbc57885849750b5678a0d8c34acd376135e648a5aaccbacd9f531aedd778b7cb43b0cf316c942d2c6194f42d0456c67d2c4fb05765755f530a967986b515e53d5353a8de64bcaf8a361a5c49877a7897b792f61abc37546bf2a624d53272a95e8a96b8c96ebbdcb0f29e53d5e146c32ce5275ed784a071f0a37982a5e76f1bf4f4bd9e4e42a59ed781c1c4ed525f5468f9079b8c54de5a31462aaa5d4c4628a354b242a52e14709b0a959e574c91833119a81102654f266a9586db)
(b 160
(k 0x3ec35eb6e52d695b6c9fb7cba97dd195d2bb9d25f892bb754092f4b9338386bb952b4bcdbb0d043fd3b25f1f6d93b2c31f23f6913e3261f5b2c2324b0ade3f19728db16f076fcdc35df61ae83ccc4de32b7729df4b)
(k 0x12f0a3b0d04b596131268ec35f9d88131e63d463af65b5d8682ef282584b0d06124ee0edb2de5f462a5ed620cbea8ec2f31f643e5a4dc9bbecc7a76396bf332faa18816dcae821b6d31e63bdca6dcb68e3fcd74fc62c3c206a636ec22c32bafa82ef97c5c598ef1365bc3e623ccdb1ca586c6fb9b93119da9a5a214af9bbcc968b342b943befb4326edb2622866efba39432c677c3cb8bee7643c50bec5a5e72d83a72304b0eac72971ce8ef9cac2345b763163b88cd1bab5aaacc5a939146ef18630d46dbafcfe5f1913f9b8e53ccb48638bb5bb961e312e58ccde7643cb7c642d4325ca0987da47d99a2563217d5973eb733a7a5bafb2dedb1caf387cdc6b8bbb5a1235ce57dd2e8e36cb0c665f1f)))
(b 107
(b 173
(k 0x684b8b3b410aa4dfba4dc9ba14c6f16e24bf2a34dbda0dd449f42455711e7414286dd072b5d1f646d15778a3c55e684d94455de48c5ba6d09093d1d7af3878f38f8c717b417ddf4df)
(b 183
(k 0x43d0923f2b1de2257b1d23a43e0f530f38794b1debd918bd17b658ed1c4c8d7d692bb286bc26bea58db9bc6c8d8d78192323b5716bd6ce5df1310f7791b19d369675ac8c77cad5e325964ac2ad6ab710a3bcc231d12dd0fa43de6c15ed04498d0b5dce505de1fea34dc91d05b72f)
(b 177
(k 0x2b4a091fa4a145275ab52a66152a6158d36897a95493446eaf72a2d6ef13f6ea2e57cdb91d046e9156dcbc36e5e2245eb75df27d6dd451927ba8898998ee0c3cd9f275e91d1df276593b1a61b5b6585df418bd748784bcaf1e35b2bb59b6256ef684b3dac68b6e764acef8985ec768e36c6dbbe5f65)
(k 0x13323f6d2de35e3f652ce6b6ea1a6efb2a64ba84ab77124dc38c9c939436dfcc77a4e36fe78942895a6f07d6889286ddca92b12b37b2d74164a4ad4f267445ec7ad4a8315e9d9d8860ef436e6e8926ea5cc92b1ff17b49c105d36923b88c14df0a3178593f759518a1e880b6cff584c51a6dd4291db2ef497887c8ed65d8854dd174bdb640cef15edb93eb6ea11259404d68f342a56da4ac8ea56851ded9aec43e5a43c8bbbe576b1123750a57a2f4715a4750a1e54a57b6c8d9965ea9727ae9271ba85202a587dba8fb8d8a352c52dd64e35e56af112cb11677c5c3a8c29f5e628c3ea14429a5ba43cdd16eef44af6fb41))))
(b 195
(b 177
(k 0x51cb58a3d6c9ca0a2a5849fcdc9f92a6d0a56deb43ce564f7530644e62504455e7839593f1f3c2d04c1d1e3a4fcc1e54baa0fad93af454c629959fd063a3bcbac0c77cfe4ecb1de4dc7fcc62a0dbb3e2d3793d647790f081c5b6c255cafb12bb0bbe821febf3be8f17)
(b 173
(k 0x49cbad948c93793a148d9752eca0a1582455b7431de5f5ca4249bdd5b66c67629459b96361cb090992a685798b5dd5cac593c3cb3861b953b8a90f454bacde36fb)
(k 0x13b44c62933af8a5c3e6f1b04ab7e0e56df64ee1e15e2845f8c94bb15f6e520e2048bb24b0b5c4a8a342b75f71b998cb15a206c2db2fa89c1c5e8ef6b8ef5190920e59d76f31ba296c2efb58658b7b5a8db70f95989227431ca3950aa39176dc3d0796857c0cc18c1b78af35dba4cc4bdbdca32ddf0f15e31592db93d04ccb12a290f10a33341b0a84a0cfe663948bb6ca2c6caad1d3b9b8d3196db93c6477b6659c678b76bc6c95895699bf0383872e3d3712a5d8ddc7d04b0842b765a4666f477d8bf2831717e505de5854151cac84cb4648c5658a984c9db71d)))
(b 203
(b 177
(k 0x979ad2a99aa928e24eb2324aca7c72c3f5a041778b724c6add6691f1ba2dddf2f2963ee2e3747294777ade5e6920759b2a541bb894085d5492f31651e3f89504621df3b282af23f171decb2d6335df2fd688fbed012761de5e25ecf49996a9acad48f8c9a08d71aec516e2bdba21ee562e2cc2d84ff1be2d2e57dc7d2a4fc79dccc4d2c8fa7f5f25e466b2798b3c7c6bdad3faff048b8efa5915ac8af8991f1af3f13f77d2c35c565fad5496b23e27f1d1b71fd6ced4723e8acbe9285)
(k 0x16335b336c49792f5a91f2c92f25f1f4a8b8885ccd2c3334b97cfc42895eaccec35935a5848f8c5c5ec33ba4c7425e39543612a92f21e97eb452ee211692ad1339d12fa5d856a3cc46d53332272d23a52cb3c778b3b0db5f919699616ba972f42d14286c21174ab966622afb43e5a3bc28d8ae50add28a1b09ad1ca428ef66a56eafb2ea16a9557c1c6498adb9193f0b777e94705423bf5a669496289542dd44096180d165f41))
(b 211
(b 173
(k 0x47c50732628658a15ba056a332c916a664a591593711565c54a8123e42452da61ebd42e74509b18f98a3ec5af16e2284a540885a48b72d3b150c72c7c72bed7a9910a2288517a778bd79c3c4edcb1f5ab044c8db282c92c8c111a32d3259a4839a648fbcd7a2148ad1c62c9d1b16f4322a8dbecc191b898db93c7d4b75)
(k 0x2646275ab50b599d648c942284923cc509d44656e81332dd428dd1238790f958a18ca04e25c448e1e3be32bd6090f17b33332b88db808855ec8c325463cdba10abd728dd838c96dc9c60cad8a184baa045b8b7729966b43c8951983844c0466a05b68521e4490f0db93d24f2215718c9c54b411ba52e6e5046d9417dafcd718299c3e468f8a0de49921ec1958e526e59c84bec5ec3e4643e568fe7451947246f3878b7779378cb056b45))
(b 99
(k 0x26480851a56b26159a49c93f072a57c93e571a54c81c4c8793faf923a58e58acbc578d76e8bf72864c0db727d6ce41619395391f750a4e49cb5c97cfc48ed70f14235c5eb950a658dd83c9ccd202668809e50adbd6d04404f26686d8b74a89bb960243d7a85cecc48087327301468765b7ad548fb504388729e553392924e552cef14aa3746ed04cecc44cab3395a846b6d9b5517a1643ab0491a656a51ca5d645ed04d09a1082bd1a8abc5342566022fd52b5ce85d25e1c5464be1e1749f93f209c5aea913727323ba942791237d8f309d8ed0edb9f848d6ee50f2db5f895cec7dd0491cbc394b31b6b93b2971b1cb2f2ea4070b4187a147d9235f949878e554ad75b45)
(b 219
(k 0xc5e64b0e842a8cce5477a66c3592ca11bb0d96931d2b247d652a9271e422ab76db355a5653331292e28a915255d692b16e35d532fb282a5de232a96d99b2f32a8199572c9c5ebcea619adb7f9951f64bdb63361f751b636e062f5f636e5f658fce4b0831aa9273026b7132f11f9d8fb1a659bbc60b94ff97d663234c5bb94ff2cb431e70f47e621debd15e41d7e2b59e8789b19ed31deddc3acc7d92f5b8aaeb5bb3f2762deb2f313b7d89f2cefb43e331f9c95f2734f2576b20f5323e5ac9fbee3b3b2971b21e2dd2e4645ed7c9cd55532f30a2c32f8c93b2d72faf92faad668ab5)
(k 0x979c497d6497959d29154c92f60cc489a823be5e45c8fa5c254722049247d12bb2a57a22b2f47eb33924e614c886d9992fb1e668239472c3e6245c6eaccf324f0111754d66735511f508ef8ead29892326f1b1df2fd6887d9c87c1c48ecf1316191cbf426643c99936974b08fb1e70fc2a043750a3bd82bda09412ef2f1e71326f1b47eb345))))))))⟩⟩⟩,
⟨⟨(b 172
(b 187
(k 0x4dcc0d3cc08a9508fd9fa97792be598a932233eb3abb1937a882f98150af484909afeb6664357d212b0d7e9e2f4c0f54a8dc6f3232e22c66e33cee97cf48a36898b3175fe6e049bd869e5c4819e9c0a7e32ca9b461b732a686d2ef31f060a16e22e30d337612e34f50e0a50c8cd9ce6d3c68db4b6bae426ff61af97924761232606db43a58afc7c547aabd344bddc4af8bfad2325459ea12a30d9bc6cb688519e33ea2b5508bdb43615e5e94fd7a67481887af8b5085b6c8d5361d68c5c8ee311)
(b 145
(k 0xcf2beb111bafb24b0942d918e3a5860ad6cbbdae162e9678992f235deabd70bb46d8cf778e11ded91decfb583d5c31fa79431b63d4ace74ced85c3371c21c2c775d7e3699ad4176e96b99e35c67bac57dd62eb6c345d6e2a6435d1236cdaad2562e76b6dbd71a2beeb0dbafdac6b8c77591f9bc6c7bde73a36c5cdd641c2cee6db428cf4ce74749b6f5bea946891fa7a665e468dd59e41c6bab45a93f68bae36f9)
(b 131
(k 0x1d93464aed6a89618891918373bce64b9951a78d5bcb44bc89bb9434f7b798fd24659996a84517ba56086d86846c342bc46b3e3ec168999889753d2bd2d6d133a4ce1b99a890d21a33daa395090a7342a1b3b85831f09b50943ba88f96fcbcaccbb458239460b8460b5e1b1ba4df46961a4fe2645c60c8c868c18c8e98bccc8695f8bdac3be5a8bc446994e3ae8634c56b1e261af5f868cf5ac6f335919632c8fad6c221467ac4beb46ea45c09b69b226d5db5f8df1432dc285196b556849ac4af85ddf4b5b5a7e8b89daa225431234fa86a730c3b99648ddf132d433dfe2d461a35c2d160979182236ad6b865ad59eef0a567867b4e36e913253d5a46d6a2b48513e8d60b842a4a633d6a5d470a3d1f60b961b71)
(b 159
(k 0x1792224ccaad6571be96b569552fabd0db717b582b513f658d9132bd5e73aed39ab28cf07167e044c93ac11c2ad2b2b12be18eb5c0eb4da48c48dcb912d62d7ab555496511b7685fdcd3b7d689231cae90a68d8b57285dc7cb3a795560b84608c172b0c608c9768c156b5c7b8c91ef7308f72d556acf2966d94b679630c1708fb7d2468559a7ee7b8c34b994f2f26089b73dccbdcdc42963228b3c6c74d3f22b6d7ee2d5)
(b 180
(k 0x6b45ae748bc348d886b9dc39b1b6384d5d8495c4ed6998db1c317888e11ceeb316d70bf89db42d77195d847b9a17596d6bd0e375f16636eca594b292bb8dac3b7324acc6a9495bb47b96770c36e3798f8b51aa4b6db7188dcc5a8a51ae36d661b59f0dbca6755)
(b 124
(k 0x35495d94608d752b437d15a32456b678a48c91df4468e10fecf4cf1488967c6d856a22f6118219e77c69b54a46c56c5dda5ac60dcc8bd7daa294bcab48d96a23582e123660b3c53ebed586dc4bc86bdcdb215565b845983ed673a52ec2cf08788b256a3650717eafb6c8bb054a38458b5cc97690329652d4acf86aa4436fa355750cf86a86e65aebe354a7cae265b45b69faf416374929670917167236c8d7529132a2cb2b5da24d131a72346daabd)
(k 0x19935a48d7b8114a5ad1b6346dbb48dc37335925a19f8b8dd24d198d8d96d2474f1a66b5ab1b2f91faadc4698c334dca544d910d60de496d3d33898cccdc5d906435a63a526cf0d5509751ef5186b846abae3644ca5e955f1976d0925b65b9717aa188afca888fc6efe2d71f9591f2ca44f332bb98b113a47eb25fee30d1a38f97d95a96aa47c4363f73554b8955b5a225648fd56462b2d38ddfc5b6364ccb5c7ee65e513aacaeee2b4998e9337232f31fbfa570d2466bcd7a0e3e2e37995a94a497b1b7171d31f1d23179969909759998fc6efe2274935eb5c7d0995d7f42d7)))))))
(b 160
(b 176
(b 187
(k 0xed32cdb19221daa21d9631d7ae917ad68bf1feee6b465af58e858cb1625fb7c6491d6a95165ba4dbd79dc8f86dc46f642e863261a357222044ed74a1af70232ee3191b6585429f865c44a78a170c7cdbbd85a93b65a2e3a322b3e6c6a8b7dec9dafcb3ac597772cf0ba88a91a29131c68ad61acf)
(k 0xb54fc5ac2c9f8d51be5d5b6ff1aa1625457ed5b897fbe97f85f14ee216671ee38566d517edf073dd5aa5fe16cb19635566dbc1bd46790bc69592c242f3acf36cc68f51337d30231eb39d8597d8cb856a31c8c8cb85b84b3b3cdb769710e1b8cfcb3c65aa37ccf2e2e17cc7c5e8b53e4559837bb557e355b629491afcf942d9f071962ceff6d869a4c566bea748dd2564cc9da32eb2ff63d0c708d509367eb5fa2d4614f75ada4305c233daa102e15aafc6a8d511f67ad5c2f9be8c718e31d8224d6ae1162638935ab3eb30d))
(b 168
(k 0x3542f5af5f21a47ecf692ce4350a32c69ac4428e186afc4feee828e18e8c76ac70cfcb3c7ebed77ae849fb2259c848c78fb5cb68e1b0cfebe294435af4923e86d9cb3d0ed3710b5709616d8b0b863e59e0e384ced0c9fc1ca8bd4d6c7ed30b0d72bef5a48f983a86094bf95f671deed1eb1719635d825e46b8ef059137cd25aaa1cc9af2179d32254e2ed51912ff836bbd6a22d431f3b432fef5848e133b5f1c259ebed72123fd9e2a7790d5579836770be63f7d)
(k 0xdb1df0d0b3778e16a9a17ae6c41eb256686a6da466e9b1d0579cb671cf097591730642eea84d9c8b89b67dbc6b8cb0f7d9bacafb5d175f96767dfd2e3ac3d5fe534a1d7dd6bf1d6cf9f94310772afc3960ecf196535eae99188695fa6c8cc597d2eb1d7abfc5585fda4acd7dfe2ccb6b5e13431aa50c6ac75965a46bd7eb2eb638b50b5afc346a967b587d166b5167190cbb5afed720abf86df432e3a4367e3557e64c73dfc26ed6bfb5efaf52d25a71626eb664e474d70cccbf96956e9a8697f14db097fb397f59dc36910b739131aea7c7d2e3e55c6597ef51df0d286869fba119e5e45ad97e95e8ff13f70db4b3b3da23fc8897ae117acfc2d363b3b)))
(b 145
(k 0x36d331ca3b67e44cabdad4f2e74d77cb49f937968b4d347ad3c9fcedc229c2b5a34f74c7c6c95fb599635c52b6e2636cb9af2cf0ed6db647c95b4f8f8d31c252dac52d74afccdeb2b)
(b 154
(k 0x81ba49fb84386ca55ddf3b1656a907819837095d6dcdcb39c236e0636cd191170cfc32ee274be66f1f27e4fdda186a131c99cddd235436458acdb6ed81907107b4cfcb5d3c3e4ced7571b98bdb2d5ddf2d182af8dba99797e8b320ba720b6147d373269687cc466ecb1f34b3dd43b896326ee5161aade450c9fd856b1126e6461a4b49bcfeae4fe875dac8e52babfbec8c5f8d32d6d7778ef1de3be9f9114fb2a85512aa53ec33f1b31f5ad9631c7996b52ba46bafa5f6aeef5e8d731c59ed6e91aa594b3dadaeef7694f34ea108dbccfcafb42576e36134e35f067794fb897160dac9f95f2f2f960c7dc32b)
(k 0x3bca694d6ac744345eb56f32316a6d8d7849d31f20635d4a354bda395f17a196efa6cb42fdd232c5eba4a7c0e9b378e83545eb3e9aef4ce325a4a7d1cc7b6c6dab30329e81cde3e5f49bd9ced3dc818db9fd4c5f8cf9b99b2ee2f5cb2dbc87f1a7bd25b91aea9e4dc9bb3e674d14a3e4545f337728d9bc8bbead691e63d57f374feba5dca6b3e6759919231dabd2d25a5469f9f232ddf5395c1c7a8b49697ac465a4fc68e6edb16a7e94d167794cdeb032d6596c2525aa2a69a5961aef8e9a322f3f2d6534b3dad377ab84b49671b623deaa5b586dcfdb259d9e59e23031aa58979a69f3098f8f32cf911aafd3d4819fa5e74619f03b5c7e573b))))),
(b 140
(b 110
(b 96
(k 0x43c62897aec1c2f51e4a65e9d12ed3266978a51a6c51d542c12964d64a1fc638a53fa843daf6ba59c3d83a8a5427f948972767317ac39989d599352432f2964fe42624c4a467b5d1221ee7643ca4cbc9eb1cf25753b3326a6b67a3129da5907142792ec8ea767f2925e181bccbe6a5767ac11ae0c14ac59d929122892baa5276b34e983226a52265de96730f2c34b95f187296989ecd43ac949a8a1ae9552ef4b92e0cbd86d297251492b73a945da1caa92fa59079d86d9f9cd82771660a1a59ec87a4c39bad823ac878ebaf94bbc94b949e49fa743acfe1cd26c14b98e4a5a6f3)
(b 72
(k 0xb3156c127651c9ecce1ec71da0d2cd50aec51ca3b06c60bc83958c161a5c558b3cecb3cad7630c61a563f4b91f2678b28ec32672b2665a61e326ce5ee8f3be29dc999352bb3d839491494bd9d3a485354fcb3d244acd33d608a4ccc2f7339ec3c50a0e32577679de64564bfda4c7d74bfcce765eca6ad253672626ba5e42b513330fec150ceece6cc99b0c929f1aecee8e56c126a160d746493a576769e95b2c3951433bb3cce56a325229d66284fe1472aaf52e639391272b1273d2569ed1d82f3)
(k 0x13b1475d08fe6464a8e76315a7291665742fdae42584b0e55699493f979699c851a6e6667c9b58e7a971364f4be4949d9b34bacef2366a32943667f9ea5c9eb1eba28e674728e2673d9d93b3169dccd0651cc394da58aee2e4b332be51c3175b83b1cf52e57483a5e6b4566fea19dca54f0f2aa684a70c3508a4d6d3a5ae0e5253d3774769a5eba5742793d2745f5b2bb471bf2d75daa8d3a49674f450d24e5cd6b64bcadd768e97609552d7d72d72f27a6109b50a8c17e8f831461dc62b055db599902f98506c1ada5e672b)))
(b 106
(k 0xc92d213f4b9a8a10a343b14c6955b1c864ae70d5739554f8bfb393da3bac38967588c5648a111539ab45692b42536c91462ab3548b15ce51c9eae5d75d2422fcaecac959dc6593d50976aa315553794f15d50ddc62e92576aa4f69ebf27a21cff671259a967a49679ecad26574a68ad30f2b2135d0eaa1a4c84ac92b659e633456dad5d849212fb5d50cd4aca922aeaa5feba0eaa16a8ad5a88b1428762c95ce4d49184aa7d26c3325c6c12ce13e8564886de42852b5d26a2868f214f5ba39f2512f6712e436bb3725a2ac2b895da8cba6cb70e4968e9f2ce0eec12b32d97afc6393724b2f398a32f32f4d96f5ae770973acc50893ce8cca84bbe74a5de57e2fece284316f24bd2a9325f230ea1435d4aac462b25c729)
(k 0x16b14a7914ec1095b5c24296973d8a113550d74add3d46bf182bb1824a494893a7a8c92b057e39c918c184b0c9492991af4c963b8c3c8c95d979242bb26a2ef1e2a4febf59b7425e6a2cd8e25f215f8871837727ebf1732b65850b1c50b04a3acc508edae921a494f0d0a84d7491176592a942866a31ca395d5fe0c50b064ae706fa39964e460c950724aa35fd9daa29c90afc958c3478a326a5767b832f24aeaa2a6cf075fccc24d9a3f9476385b142795facdbaeb)))
(b 144
(b 118
(k 0xd32be2aecd738cd5ea9cc394d57ca6ceeaec734e39da6606be17dbdd7c69cd51a167cb1cf4dab8c714ed379a7c998f39485ac469a554b5d745ed36724e460b2cd314d6592969af46095d69b266b2313e4f57e27a93192bd638dd0c99ed7d6a2fde62754d73c3c5f9572aecb09d65dfc479bb5f53847d7d2e0c9d0a3c9da9b576392f19258c23a3465d5e5e9f0c5668cb828a13089d4693d7988119a9f69a9cab8cba695f69a5c52742192e37993b536aec79b8c92c72f2523250e57c4f59b7b97a7c9e99566a5c55742286ba1433bcc86b13b508a6ae1935f19964ceceec7878cb52cbfa972912fbf9966b56b4d16a6b58aae8b5a6ce4ab8a1608c1a698b69cd646c3)
(k 0x2d27925c31e52d316a57cafa8453b2491c442864614d93330c963acd86dd2fe57d0e2d58e4cd2e0b5b2c9455d975d127339b94d2665f6bb351a64febb399193731cbf87b9c5364648c91afd9227cae8bd0f323948a160992c3638c118ec914627f5743d2e246a35f8870f2c363b5464e6e61b4dce15c5d95f5fa1c4f9376193d87a9c4ac8dbaf3))
(b 100
(b 122
(k 0x12f4a4aa955c0955c589320ad72ef55accd414f052cab59c9552af4f9ac941cb5faa93e5768f3d0dfa79ca4bc52cf5896195d4861a2233373c3c998a3c75da2c31d929571cf4f1ca5e4b2ad69f259a90d2be29ed3c5a4cbe8a186b5e7b1b0d7b097d998b0b5e8e576725946b96c9997fc5df692284668a369b14698c5bec44635bef3aa8d31dc888b58dd5c9fe45962673553c909112af33bed2469942316d67ae9f55979332ab1d0d388d25da56c69e2c26ac51833369d543ca946994a2b6363cc1f506a160b5e7b2b)
(b 126
(k 0x11fbb2d6496ee496af2d1be28473cdd8628d6b182bd14a27d833d1559a8c1a49499d9255e8a53067b7f6bcac528c36492d2af356b8c335c39673751924e5ca252a16f9356bd657a2849f95d9cb9c439295eb7def23)
(b 118
(k 0x9ad5c3793bbba4cb792db9b5c9c897cb57e4e68e5766e4e460e544e5bf5f1433523a61c8edd70a286ba3266b4dabc8cac8559289eb257a4a476b246f93327b879d957a692525f212af4d2d33dafa85862ab5f1874923e608edafcf488d356a2d2304548c9ae9df5e5eca7da4aeb04b4d7f325342f6d38996cf61a2fc968c960c9464d35cf0f15b9e8ed1433d192142cb499299193d19293879356bebcc249464cf5233b891ccc9dcd6af1b)
(k 0x53cab8874fcac6757b0f1ba4ce9f232aa4942777b23a6ea18795991b0c4988f439294feee25229ef64ed92c38789fa1e3655c496bb55125bf8c1eaeba34ddb490a5afa361ded73d95b5ca693526a44ccc2870f29445ba1426d135bbaf5be3049cd75117395d1925396add276df1925752f92b9e1ef7))))
(b 96
(b 164
(k 0x555374fcaece45ecd49f95d9c9575394d26a5e87f65d7586d71ba4e4abcd5ae474bf93f968e7a695d9486bb04abca66b59508e310f50b5c94b76964e4a7cd49c9579a8c9a693735b39acca57af32ae4a496d3451e435925a55e9b4b146536af355095f2534d2971d2ba4e8a369963192f3a6ce4df8c9a6cd57a56430e96aac854d157a6ce4ab957a693369cd65e26aa123613f57a6af461aa596e5)
(b 156
(k 0xbd1324f61ac9059b267b0f26a4ec4d6673d24a9e9739af14ee26b13ab90d26b1396b5c4a93f15daca4e7253c5a997aaa843771639e9e3337faad2c958c1bc86f949572aac572cbe6a33459b749ab4c5391b86b5e7a4bcb1ad4978b39cb9caecac4ad8a65ec624c336fee7a7cd64aeb)
(k 0x64ca30eecb1464d6f2df19641dbe72cdc8e9579a8e52cf2b25cc1873bdee6ad93db3a1ebe2d45ad9c32eae4d656e7a78a518bafb9e7eeb306576ae4d52e41e7e53b5c968c972947798e730c6ce8ef36b845b54f7092cb5aaeb116255821ef3b3bb7c94894d2c4b652c34bb5c52a764469a56642a495d10f379285ee34359dc97064d1ceec39eb96be4f45767af327aeb3dc73892cdc94cf5be253076bd7d4e3749dbdc73bac6490daf9ce3dde6e5033baece1ef3773b7e9e30c929114b8c306e9ff0763af90795bac46bdca3ac699b965f0f)))
(k 0x4ec66b9c9e8d573bcca49baeb16a5560e116c12522f64b079b95f9d8bd334aeb0e7adf11b14729af92f959564f4afca59257dd62945eca5e6d7)))))⟩,
⟨(b 186
(b 124
(k 0x4bd0f25a4be43750d5928d390a845fcfc908b358824c8542155aa43c5bb2cd5428eb142b73b475859b2d6e2ddae8554db4a2961517ba4a49cf148c9c592ade71464dae8a85b6965129a2a2eba5045bc65312b258ec271982143616ac94a2aba17a7d6a8ab52ca4b09575b8aca1454d84fb23be8bb055ac8af1aaa114ec1beade4343272324a28cb6b93964a16daaeafa1829c98d98c8daa2de5be8e16787beade42fd16e5f4a2aaced96f17555df69eb71a64be8a514b7beb5e525046ad4a2952f51929659416adf647131d6494b0aa4b68d550a0c5fd7d360fe61152eb698b6d04ac961bec94acc840d591d04b0c96fa2824ee4b61b688190a84aa8d54befb012c224761b6cfd6e2637d2da92d8480ce68ab5)
(k 0x18b16d9cd84af94189df42fe5241c53e3e3174157cac945a78856bc4e52b7728d31a6e71a6b512621c43b04b0b95ce2cacd689610ec9af162fe9f2f2c3334fd6ab775c6c5396e28c5aa8abf16a30586af75c3c758ed5d91b236cb0cd1ce36d3458eb15ed31394a5ae3146b8c55bc865ae518a35d765f457aa5a632c8fb959b6d0f15d85f8b78dbc5a743538a50d6c952aeb187b08d3a2bb48f887698d772c85a21772f17777062b36be50e3e50e4a1c6739096d91abc24da6bf12e609770f2725b476d163e2bae31db1f9295f2a677246af90d1d8634cb68eda2c7d2323e2beda47ddb2505d668af699b178c856a2bcd68c5a0c8c9d96d91c6c8f8a162850aeb315b8af61c85fafb))
(b 191
(b 163
(k 0x41c5b975055bac7dd6af30e2a75f75c5c1ced37597515a29d8353054b3d5f1f23ed318632b3f4593f7e91f23e4fce68d23f1960854e4a6b69bfdb72f0c3ba857dd531a38d31b615eb729ed371c968608da1b0ca9176a19d630db6ff163788db71b4e5e38e7611ac325eeb5bca18cd7598b6dbfe7e0eb2eb4357cfc5bebf250d3758ff618609a5b72f8fbec41e864bc4fe0eb7b78c32625d460a367eeb0e361bece5a9953263251b73f22f3b8fc3c5d60e39419f3383adede43c51d86fb396a61ca7dccc66d0da7231823f59e714758bba1dd4a1992c146898856aed6f0fb7d182e3a1c94c5943579176dadf3f12f3b5b86dcbc5f9256dd0da6ef)
(b 164
(k 0x1531b63ee0e77cbc8f876beea73f23ea78ed1a630db7070b55bbbe863ecafb96672516a33b5d2bb75a9856bb6de2d4609c4aedd6fa16aed0ed6dd746d8a9768ce9849fb6d6a11b0d04729a643ce51fafba98e58fcc42a9591b6ace756a36eba57c72e5497b34acad44adb63f39)
(k 0xb71865156a36d9e3045a99acf16a3b457ad68a2d672db758b51da31aad5ad145b56b3977cbc6597d768cd15a0f2e3bea94b18a1608931b6b316e3adff3fc6adab501e177122a42ead6c2ed97c64658eb5aa624e4a9cc49cbae1e59c2d4b2db672af2845a961a28db98bb5f616a30d9aeb069bad8627257d5eeb5abec9c95f668afe0d31ca945be8eb32c59abd6a51567102bc8b58c8d398baddadb97c7c5b933758ed728db1b707266e5a98d7186db4e6be43c719a6295b75f0b6d7e871f15dafccc296fa6756b477d9391da51c56add6b43778792c2351de1d58236c2dddf4339f3ab51978f88fce52b6d1b639c99e54205b6b5ce87d1d6b5b0bb65f25)))
(b 181
(b 123
(k 0x6dbbca2a5a34d9e1a7631a72d77c5cafa7e07177ad457d0ca1871b0b6e5f1926633cba95f5673b451b77d28b6d979531424665e5f666d3a1c6c8d8d763957153432fab57796d728a90b356dd45bcfdb61c4a91b6b320e30cb57da85a72325e56879286b76a8428b78d92377a84b091ba2cfe0f2b)
(b 195
(k 0x10f143758fb7ec6c6d8ebba8a1878ada1cc4699e230c61d7c2de371372917159a9c4dde314529ad18b95128daaf15262b2c27f075796632c89f758a856dc8c21f3f838c521f3fc18658a1578b76b9b70716180856a9487b5542efb3939272df21e5ad4350bbe2f2b)
(b 203
(k 0xa2bbc758fd2ea8b34c578a169bac6a869d8d6aef97c5cb086abbc54bfec61d685a2c6caf963a18cb9d8a11b6c519ac1885ac8a1bada5638d8c3192db9f8af30c57b6e1e779c10bab55d76318b4597ca4a98efd88851b63bc729b1b630f59948d5baadc5ad8450b4ed2394448db54d86732327e4fd969785beb48098712e9b286d350b542e8cf28b9d389459c87912ea16aad5de18669cbc6db7dff2b)
(b 211
(k 0xa1adc7ec3c50de28cbec285d63ad616d878cce866942d5b6eb1aaef8b8db36236c3a846c2b58c94328a5d716b1d9d4f89cbc50ec643e8a58cc5bacc4296ae1cab36c50a10ab5202998a18c9c4a1da6c22d582226e54ceea50c89d5cb5a0edf2aedb6ac8c5299716f23578cbc045988175d5cd2d8e5e5a52f618d50c5bad4a28aa5a7c6c58ceb6d8a977cbc6d8d5778efb4c8e2636d234bc8dbec5b8c16abbe87291aa1aadbd290f6acc3b54a28d52c2585aba5c3bbd422845287d77e96c64a4608bd409b1147295296704badecfa56abbe0259c60e958b2b)
(k 0x36cb398397c6c4fdb64bdfe36ddf172c25ce7f2b05bb05b60fb9c9238db944b5fe2de364e646dbba894d0c6bc1c3fd0245d6a16eff42b6c8797521f298d866d5d2991b973ac525618adb0ff6df76ea1e72a6156a0f2ef1b6ff142d325761b29291291432d77929b0adc46d2e958b56db4c4ac94cbdb6ff22ec5d691b1ff2b1fa215b64c62636c69bbe2e18442b6e477512fa19676dc673ad5)))))
(b 124
(k 0x2ea3ae8f2520255eea2f69f292b250e4a50e52484a1c94596872927f495bdbc9f85b6eb239c97514316ea963db474f023af0e5ae8f7d9286b71b3914f3b94d8464939277215b84a5bf43be89f9679cadd2e1295e95d9cadd5256c8bb7c94badb75324a4a4be8dbaec94928db39c86862b2bf257299d92f466921aae32d672d30d7508ed16180ad49fb6e2e2c75d5d64a2b45bd853f0bdb390f8bc06565d49fd74b0aba4bd63bea965345)
(b 132
(k 0x1671b62bd8b751261d7751d76757db459dda1a6db9796717a28eb3391b636ecf2f8fd14285ca5657ab38c31ab2d7696d0c96d8e361d6450db74597c644b8a92bb59d69330a7acd1462d0efa25ac531d0a30c61abc61cbd9a30ca1cbdb72926623f43948e513375abece55c5b9272d14761ccc6dcfeb21fedb31b3f08b9f893759ae36d875997c845b6c22fac75b9212c24befa50ea6a29aeea574cd15ed3266e55093b16596d1cbeab3430c36d959d6ce46d9da2d6db458f9210af75a2c9d8cda190fa98b716f7fa3b0c61b6dc725)
(k 0x62ce472c1c59e564ad4f6f8cd0bd60b7dfe16ad30b569cbc999499fc84a29215756da1c94484b4b3687297594f126a728b33729073949f94594a4aeb5fc6c2de46494ae91fa2cadae35c34c42d84b6c7e7323729297fb1c639250e6c114550ad56e37cc512f63d15ae30497afc6199aaf7589dd2494d14316462be3f3972c3c8d92918b239c8a520247c6add67f2913f6fc85d6564b6ab247dd65265b2111bb0d162e465da56429eaf494e435ad61a26b8da53452ce2eac99696d8c977a1943b092b25a307033fa4896a14ba96d42c7e721dc0f4ee62afaa514a28d8a852326b62e3050ab5a2bfe5e2b648ec36d2c256e362dc4d95d61c3c16d9261c8e0f43286b7a3e20f43b0d1c75aea16aeb8f8e562d164adb)))))),
⟨(b 120
(b 103
(b 177
(k 0x34cbd8d12aac3c19a72f37a3636d628af57eeb2518f69889af94316b69d44c5cd4b19b5bad7d162d72f68c8c2c869c5ea21976d62cac5d55e15f75a994b30f7534b55979252eb2f2aa3ac44b0df6af396bf1f)
(b 107
(k 0x282850ad90975a091b8991b2eb4153ac42c9bd42ae430ceac68c3636fa9115f97a929296511650e377598a6aa1)
(k 0xcf3ac92c7c9eb14978b19288916f1b9e93323f4715e4f6be47da72f25f0f618cb237318994314234d52283135ba2c8d88d9291b98b44075523251257d42a72edd49290f242fb2832f24323a8897c3e5689897cd49e88fa09259aef4ca48c91a84a3883b88b7296b18d92524741afd0c92923a08b10ea9c5ba3713baa1457e4a53c34c973254417ea32f2ab430eb8fa2650e37312a230e6644cc58d95118a8b1971391d06ea564b5d546668623eb22a6920a54589f61beccfa8cbcc394314351cccc4a1861d551e34ccca2ea33325f2b908a8d053316257d5269c69e651e22d43210d3a9875f32fbafc9497cacba95f479591a37562c6e7aad)))
(b 118
(k 0xcf1519295191b2c919235b93546df648ccf878cb2bf398fb149b8858f89cc9451e731f6188f32cadbee6a47e26c9)
(b 106
(k 0x1391b59ca7428b2f4789da694d8fbb44c63e09390cbc6d998cb11b2f29e5aea22b51f2526259e5e2c66f1f0cb55c8df615eab11aeb1623b5af1f8db448d8998f96312b1f4e8c30da0e6772274154cbc53d2f1f56b24a89314c8ab2722e5162b65661b592f1d64cd7c458999296b8bd45130d653e3f2b4b92519f6324625e2e92d466ad51aa53c3546acd62f2f22e53e371f4b92b2865528b1f7893525f1f67861d4c1a3313996b9ac8c6b93191c6df6c5)
(b 124
(k 0x37c44d2b6b92b14efb33c908a195b2de2b92562bca1b2c8d94392bedae2edbec92a21ce264be2e52c45a872328f217d92f2db254c4ccac72b8d96b2568b6793916e8786b9ccad2e45c95a5c499439289d91bec92b3e6ad5)
(k 0x33c65c3c67cdc6f94368d3c92857b45217d8af35c9cb3e3f4723e13ac547dae26efb306b899c56a434d0c2af68cbd1322647dbe678a796c266fa28e9a516972f2c6494e657bec2de6e53e631f68c6c10b0f2e5da46c8dbb5be54465ab44cd972315f2b15a2b54a22c97abc5d6fb5f3ec945165e2bca68eb9e9f70e244a6aa41a9d498a54a6ab6eb1b6888b0935195ed16289719697a6667c8c284b5e1ca8d7e5f212623b6ea2835797c6c2bdd64ced619f6b15ec3a39c11d697af9431d7478dc95aac7)))))
(b 124
(b 106
(k 0x5654f2a2545763066b2f2862cf43af93511f43a786b17efb0ed5ab3e5f2516a54e724d686304b19648f1d7355465f17183132960d6976a8bd4b4a5d04a0ad5357d9250cfb5d44d2cd65e2fafb26abfa193526acf9cc8ca78ed123b1ded6a3546b85b94ed9306ea6b26225f41b19631ab8792931a2ad28f16f012ce8628a565532f89c6cb1854ea317b59232a3179a86ac6e8646c4c85bc6cc36b27abeaa4a7cd65f2b)
(b 107
(k 0x17d287352be46ca1cbefa9ac94928856593526a6f67892c3c49c5d77532be4c696b59132573b4b8a7a388be1c60d2e6a3644ae8252d0b6b2a237ca0dae5657e26972961c557472a261e86bb14245f0ea5cd6a64bc8bcd4af87d48c96c20b2b50eab917a256df47a4453931958979a8615e8aecad353a8495b26f4296aa124a5d4a7d46624966a123691b34b2eb1b2a3172a32ba09f6fab7)
(b 114
(k 0x12b09098596d91d64ac95c3d9643cafc94658d987cad1b3fd149d9599fa2e2bf4f929412834354e462870f8d953273691396cd7c5a8d9afdaca08a16cdf464cd4a79179ca5e56b7)
(b 110
(k 0x32c5f64abd10a46df6c929ab91424acdec114232c9abed7a4bd822f5172271b1832ba2a6c5054e4d68e44e5a29d138d85ea8c3665e326bea72c335928d92c31325ead2265870ecb226c195a46a9236284857883e8989f54249553432032b6c9350c34345c7dc6ca5c8d2b2564d647135e9351019a9bd82b7)
(k 0x22c9289a9535bc8c91c3d7a4d582cb1422bb2322e91ade6a89b24b092da0816ea151cbe4a2de421743ad4296c942ec8539b695950451a631b2b22fec616e855096725183212464867ebb917b39455f95322eb7a38bf1d6b78da2c5849cdb50a0a142c968a2c34114618b12312a9b0c96fa5f45dd4e427da187d0cf50a4c878935b982ab2c25f68a12fb0d15398089bb1a8c9d96b9fb2e5648c25f2a4b6de32d9dbed04a5a629592b25f4196d1626d9)))))
(b 118
(b 152
(k 0x2dc638935ba6c4eb14bf272df2b25357a2758a32c7d98e26f1f67af45b92367b149186516f7542b3517512664cc2de975bd4cbdafa2de6f47139a38c99bd7e4a54cb4cee421f75312f3b2769cd7c7d9255bcde3ec3)
(k 0x33cb10bf5ea9c31d53133073524a5d54e5d476ac45fb36a258cc718a2a2852fb7563d062618ac7282bd18e58d7a31d8b5910a1f57a668c762c966b072a22dd9e29c5f99f35628afaf66f3929b1f27a4dd1f26e8f9d699af8b726e3245bcccb48b7bac8e824dc91afc99ade6307296336631f89c6c589236292d272d7668b713e4956ec91269097592925968eb16f378fa9ebe214a0c8c2dd968f97d2a74d35ca6b4e46bd2a64e6828fb14429372eb234e516cda88cd19a5bd924e58a2843eb2c598d3b1af49c86f65b14b1b3707232b61fe6e699236b947143232bf376493966c966a4b45bd1c63ac29ccdc5786bce68e262a19bc7c5f8cda3c8586fb))
(b 114
(k 0x35c1a73d12f25342698bd66c7e0ecf2ae69a3e50caf8c71a65de2c9fabe8650c95a5c12eed98b4c9ed7e9eb716a2d56e336fe6bc95b4e9ecf838cd097669435bb1dd71b15e3b6562e46ca1495af6fa33c908ed99925afdf56a236b7a98af172c71353699abf16a958959ab3da65363f2318e57e566bd5f29e57c4ccfb7d428c717a851ced6b524abb5b9d70f)
(b 122
(b 152
(k 0xcf3548b91f619aa12f452373d68b04366a6cd25a51552c7)
(k 0x41c45b345a9872a2b52cb4c7f97d187a8b4cd72118625d825f4beaa4a8b35a71f18215f2f6a9475b8d90b1b665ecda98af25a546676753c6685fb348e59cd633c59d2e93b1cbda654c30ebe6b8a7abc5ad1daac72ce25ebf19b67a894f0afb3d7d1ed39288b304a18d566abcbb977b39772bebe1fc5ab3e5ed38fbec5a931608ff5f92f263256388f2dc39b1c8f88fa1a64998ed0b73347a3eb50b7998b798c4da62dc5bccc336832f1f5ae2bc39925282ad6693f60adc7d25e4cd452fb315bc4db223cb6b559e22e4fdda684b8df65f450d7979335b880ccda65a59a4bcb998b39a4d8f3d2fa31ca9a4e5e2dddb310bf3596a62c5ae7b43514cfd1cb9d3d8e66c95a31b))
(k 0xcd13969a9c5eb0c538a716f2b8d8bf9192f18a4863ecd27ad31f460b0df6d72964ada62bca096152cac539318996b95c6d8e5b465b645bb5c459376192f6bc7c4c5a31b16e4c5aa6b8d92fad592b1cb526e2ab2f2df3bc38d111eb517d4cd84aaab4d5a896653c6bd9c61abc5ab3c3997fbe95f5acde3e5542f51f59099bea9a535a33119e5a454d454e1534d5ad064647c9998c99d64478b749cdc928acd0e83230ba2a5a2d78db4df6ed)))))),
(b 164
(b 181
(b 107
(k 0x12724e85097698b516f0f6e8a7891136b52c8a6d4d2ab7286d37785852ab76384587b9fb14559cc34dbe6cd6e8717c9c935abb5a1272e56c59e7cbe21d162af8362d6e9b6dbdc2fd8e2ea9526a1d444a2efa7ba6c2af8b1eb2d4b8bea44a9a25eeb70754bb4dde3ddbabd2722c335169bed0c9c947babd5de5a44287d146c5c2964d6a426d199b0cd5b717)
(k 0x2fc5ec1c5aadc628ef0bd50afdea5f4c78385eafc4b57a314c5a55eeb787b245e8c560a1e564bd83b3c1875718b391862159f0f72ba45e947242ef4e5825dca5bbe1e294a6b04638bf93b146397d6288fa6af5ead712a5b67232438cdc4aadd82565eadf16a3dc67bbc7b912a31612152a5f451adc5ba157ae5878c31ca16ee55eafc2856acf8392117e952fabd17a897ab74325721eb5b90a9a2054a35c1e4ea4e592b8964678c16bcd58a19edd10b0129a53582a509b3d935679315b805d5d62c57b856b747adb464a9467859b89399ab162edb))
(b 118
(k 0x36ca594d90cb4a39075a8b50e6bda697952c6288521eb5a6d665b4510d679092e2a50f7908b7a6a559251450d642cdc4ac8c969a550162864b6c6dc25a25f4bed4c8797dce9530bf64df61b470c55f8c587c9cac8d12872206586b4efa51c32c342de8e8564d357b3121a43d262fc4357b59898b51856868b0d0c54290f5adb68e2d464961aab145ec364e344598b77bb2467854b4f9a344688f6d213231cfa33d0a9b1325150abf64af69b391ba28cb6ac464c26ae314546125f57b7f55dea56cadd660e3d4648c97aaf69a3a4afd1464d5caa8cf2a2dd5095119e8d5ed64af8bd7795fadc5e1a2f486a1442d34af8a3ad95993b167335)
(k 0x2dc28e1ed718a2f45ebbe1add1bad526a3564e374beb55ee4862edb1395a8c726ab76f9474e445dde5658e31e13356b8a6cc4a3d14dccd49adf49a8ef8bd547790963b24d52ce639175fb7c648aaaddee18b358bb6ef2c11baa6979a98e90b24357b7d464748ef8b8b6c5dee53697392964aefa5de9b45a39872c262f1256555bb8dd1bf875ace436da6a9cc64e424abbdc6a8bd868df123092aef722f796dddc6a8a162b1c3ddb6586f3539a9535cd552ab472a7311077bcd47bd3477d2e42cf17e2f490bdd355b8beaf543699132861bc90c5daaef2b2c7069bde0ecf6f828d52bf1475f82fc35deb32722ce1a3de0ecf6e8dd18ecf34dd34f)))
(b 168
(b 179
(k 0x2bc7abbc90b1cdf18e5c5ea48592db127b0b4443cc76b8b2a9452c85b61de63b5c638a590b6ed6c12d29aa1e43c6db5c6dbae4f5d1356f9bb4f1b69a8b4dae424845ac3c2d69eeb93a76cf1deb48b71a7691bdaebbe2e2c36f938c1182731477d25a9749c74b3c28cf6dd14a325ea62b6e1f41)
(k 0xb723ee916edd1397aa4e49e1ed715d1eaef89877d54a7939aecc64e214d30f51394b9277ad75ded737c75b3c0bb96c3caec9dded518a87b6e836719e355de2d693c3dae31462a0d2d2828790f67c9cb58ada08b5c3deb216dc24b28971d74712e2f4b5ce869d9c6e9436984bd9c4bb4deb6bae860a945b91634d7ad5bebbc648ea3054a326fa1345b95abb8b7b0d757d6a95f2ab3f62b6e822c4a78aad8e82bfbd4779412835d6d8d76ad8462a9e555479f9411ab5d77ce66b17))
(b 144
(k 0x36c6b8ef18b3f6dd04518ef9c8c91cae97a860d74ae8b36b8b35067ec56d8c96acd49f94f37477b5eae2d2d12b628e2e3765b576d8d31723156e152a564b6c639352d25e5732d77b542cdde1766dace7edd7a8b728f4b0c9ab8f70c6dda58b1b6cdda3cf4a08a0dbed65be8e3d4dd77cb42cd8633d765a4bcd05ee3255f1ab692bb5518a325bb416d98b6bcfe1f212ba4b68214143ace1e33c6e95f282a79bbd49c95b0af598f561dbd0e3452e2ec42acc59b75df0f729391a687bbdaa324a08872a739505924e5ab0f13db392d27a96a5ede62c59d9e7ecf6d96109bb08a343b1477b045284dd85df0f0a362b55af27)
(b 124
(b 166
(k 0x28e32582e52ae6db746eb545a8c1729b62cf476ab3cab90d609b66a859b2459cb3d5d42c111e506aebd7ab5c7b8bd2a624c5767ab37ab25ca2974129652d265767a4f59212f6b1664353b415ebd5ae19ebd296f56a86ad7496c8486ce45e8bd64cf5bb0f)
(k 0x14127e5de73591ca5a53b7a8952bad73a4aeb74748d51d2a3d75eb6ba095d4ee7234c3961add272c917acf141a18c164b546a97d609a73690d0d59cd86822f539728bd12ac12fad510ac97ad1cb2941b09416e94128ec17acfe6b1710a9f874c368e52c6bd1e1e0e5a2c3cb4cee5b191b63d48bb7cdb33c4a89712a286bb474d5ead7608d714adb16e52dd30f282295822bd666997522f416d81a93d42adca3c5dcaf5648b72ec4b5cac9296bf19edb19e2ce7e2fe6b0d2969ec3dba43c5a57daea14a782fefb0d2fb575b8a7935a0ade865061ef70f7a785bd3e8653cbad1ca3b6dea2deb787c5dab21))
(b 120
(k 0x534a6945b3d1ca18be97d86af68e53464c3c4294d5ed1e5a1930d1b643d7b419bc64618f55065a5dc728d74b96f471a62ddcb4f9ac5c9c8b744c325861672d2b129b194ab256f47728d13242fabd8c8c9192b1193199ed1e9f1f1a2ae84c58adba08c3262b77290d678cf12d29b1f5b9a667b2414ab78fb449a97edda791f1774b2bf2d0bb688c5678d129e2156ec9728d11caf5152c56dcf61f21)
(b 152
(b 166
(k 0x24cd12722269e5e45fa1c5dadea7a093d67b7457d924dc61dbc9e8c3b79dc64b449eb755e4b45e8c5bfa5c49843cdc326bac57bd3d9ee527a4f6de52ebe2f4a52deb333c285eb4153b5c469820f54dd758a294505aec52bec9428cf10ea719e538c943dbc72d7dee4dcaece490862a9e621d6c5a0dbd5edb)
(k 0x7764dbcae9bad599e13f5f6dd045066e60857e5b47649a24f44b56ec113d98b25b64c5ae5649e82ed6ec3a0cddbb190db4b6d6324629b64e44a8bd2e255d1902255873d64addcb1f19e5ac5bb3c1ef6959d7452ed645e8e2dac32f2b77bd052d16b5999f3d6e860a5464a7af56b8d1152c518b31292576825048f94151d7e7f17286504dd0d6d5282c9141628afa9b3e7ef718a4fd924fd6647d825f4c5678c5a0cf5b636c5256e2aec52deb716edd8b8a3adc2dd937d8fcf40c5afd1d6e57c64951a08b7b26beb79ecb5cb21))
(k 0x59c33d82f711a5854b3d1ba1eac94f94127aa767c9c5b8c929ab772c7cae92d30b355895d2bb3b15b418cc5c4384bc9c60c850a48425e4ecf7b9371ae375d650d6e67c84c58c119e29ecec57598b9bc9c60c7d5e5754718a3d4aab154a5e566555823fd9f2118251caea5c16f0d5fb04b0b3eaa64cd4c29779d85cbfe1a9b99518a28dff93316355eb751aa628b76ed5e4218b8b0c5bff2a3fc64bd6f30d18a3053e575bb619ad062f3f)))))))⟩⟩⟩⟩⟩,
⟨⟨⟨⟨(b 181
(b 101
(b 118
(k 0x27443e3691917143237a91b06b3f6eb23b692316ebda6a14968babd63630e533d27a4e48b87d91bd5fa30ecb8988f6da9461891d749eca4b6d356e2db234d487b0ea645c7b91961bec286463f6bf0f1872974a54998fb969070a17e8f6d5f4a15745b6ebaf516eaf933051be94b42bed072aef57e95f1ef576ddd459eea226cbae8db6ac6de54a5b2edb39919076748397d91dd4ad97591bd4db363138d8cac8c8794b91b0c4e6473521e1ef5791b6e52c5)
(b 114
(k 0x3dc7bb3c8bbbc8d8bd9486396b232bb2b8390f27edb7b89592ba1a2eef14d77c6c5d5aa59e9b23a98c12863be7abd0975090742b544b94d478f780ad6fab729a3290f7bd14958db53636ff1b65343e8436392b6dcf55a21463c1c9e92e46d76b72b52a45c918978bb6c7bb35aae9)
(b 112
(b 99
(k 0x46c30dd24b4a342cbc2152e7e9232570745a36cb04bdd429ca5868997d87abc5d67e1166f0f625c4b9cc5ba6efb5715212e7332e9b3c86f42d745b9730f6835789761cfe46f70e614c97dd44bd2f5f7f8cf28a0f395459757ecbc5ccf62ae9b4bc8def17)
(k 0x644f52be4b70e45ec6664ccbd4fa4d6033d1eaa68c14a6fa226af1ff2f1ff1718256d5e46e7a48e2e5f65f99478ef13494bdec65bc91bdc9cbfe023d448e274d9fa9428dde61c26dff2f45cee2e4ad2029b578ff1de8f0623fcee535533f29b016593927f3529b237bad49695f6195f0ffadd9cc5dd55e25cb713617f3f45bfc4bba62e5d5351372909bbac8deed50922fb2fb592d5b97d8b9134b5171d248d5e46e7a5ae5e8be651e48c7da8c9489b91891bd4faf70fb2dba8ff5bc678d7748b91829b7fcbc7bbeec632c91bec2deba32eda949238bbdc5b65e5f94d65bfe7e85))
(b 120
(k 0xbb18e2ee562eef6931239abdc498977a87d1ea0c53b4d3289192f8da56f54292b12efd13a4ad2eef30e23cfa20f4b50abc52e5ebb52897dac8da748daa444e5ebb62b5c5092b878a127246eea85b685bccd2b2eb1b25f1915e2ed1625587299eb344588b085a1d2c50b0d5e4d483cad2e2ac6bd1c50cd45092b8ba5c8b8a1a5a26af778c3638afc4c44d42ff16d9789d2eaa157b0d9a1de53d5f4325ec32ea22d8a2c422e86855088b668ad14aa163c8c2474357c5deed5)
(k 0x22c5d62e2b55e13ead7b883a7d43531720c27d50df43e8615d88baed4e2bd7e2944b430aacfa77659231972b4d542f529a01156cf545548c727a57cc7948c78d8aca9453c3c50afe470734a30d8a6686298707918492da27b337ea849eb3636fb1425d4fa46cca14e46cbecacfaa16a9292d33d246fd236a714e5f441d75432b52bbdead7)))))
(b 107
(k 0x3ec5ac6c45cd617dba9c5224d44993589c8d42ef22e35d82db0e22d542489be245b62d43c93e2d5160cab55e94f7b85ed0e2eefbeadc6b86bc3c2567eef1eedb948ef14ed727e5abacdb8d951186d70bd9cefa4be6aef36e46f518632efd838fb202f76db145847ea5c6fb5c25e66eb8d92b2bf1709112f8b94bddb6ff1222e4d2cac97c5c6d897ae652336563be2e59b1823b35332272b1b6334c5abeea2278b2eac397866db697232364bdb637ddf17a888b52c91abc3cbdd17628eb1d71329695897a9e36296af28ea391bd425c4ba46fa45e6aef12637c48e36934589551d864aca887bbac8e26cd1132274394bdd42e9)
(b 112
(k 0x2b47f96e2dcca27f2f52bd46b8410abdf67a695b945568bebac7fcfc8f52b041956e21461bfc8c846ea2692350a544cab79e8e9252918af97df54acd14a2fac1182b0c5dd631dfe4fd6e61ad4af9624ac59c5c9f94728f2f8bbdd6e22f3d6b84fdef2927e2ce5f1713f5644e8bc8d86c5)
(k 0x95bf42deea23475a852a3dca8adc50bac94b0e7a54494b0c94df54a126cf146b711a4e5224e502c362b3452852a84d98a5bec8d7a3f4a2af4878c391b159e48c42d4446c51c8d6ea716f1321e4e646c366b945688db2dea2dc7f95a8508d5ba5582236f52377d0f7bed357a3ad2b12a46e7af50eb1d76d4aba59a46c87af48d0e61cd82b724627aeb8dbd460a6250e56ff5ab7c899012566f13afd42875c6c7e9154a3c57241c95cf48dd34df25246c53c8e9a3ee7ae55e94b3c4748c320f2b9484bb0e4628636f525229df6266fd8d8a717b1317ac391b958ad7))))
(b 124
(k 0x11713eb90734f86b55afc4fd56cb14218dee20c851767d4f8fd4a95d45adc4b855cd70eb195d12f3150ba4a192526b3d4283eca54a4d6a645c9189da187dd0e6aab13e53d2645e6abb748a7c84afa5ca79299abec4ab044aacd6ee328a27dea1d313919358b91726aa69943e935508bd59a1471c848ba5a955bb945289d428a529aad14a2f2ab429759cd15522bca691335ab49295d9aa849293d2a91352acc949175792952a9dea354948bba187f89e1c50d2629cb36314a4f53542935568976aa85d2d7)
(b 120
(b 118
(k 0x57c25e0e8d9351872546df6d72dc8fa371726a47cc5a2f355bd3ca68afb0e5229b13988e31fa8514b8d31a51cbfd7edac512ab188571d367323)
(k 0x48447e332f4d46bcf48fce4658a5315a2af10a2154a658acca44a6dbad24a46e535d15994d353a32ca79338daac8d91b7e89b89b5d2e50c62c94a3ce4a7cd45594f9a8a561b8c9792991b5d5ef529e49492c8426d6e185864a4e765a8461d8c619390e74f30daac52522ae9f1f4e8c3186fb23eb713acb5488715a7d16ec5139a191fa78a6d0d314e646d557bdc2de8e2de3651c83ca442c94a1c6df61ccb5bfcd58a5172c5be9b5b68cb2fae3a6d0c486870f979213149c85bc6e864966ae3a7aec44eaa26a6d2729aeb5aa4a461b8c42b56fa4d444891a55f739116215aa2152b29b68d520e30dc73314257d87292871b90890da490d8c61b8e7acd))
(k 0xafc94af20ebf1624f4fe1f66a46dfa664b192ca39438d97c66ced4e28ca3aed86fb25e518a9ce440b155e2dd764d451b0c7dc1dae2bc61c95fee32ba576422ce46e716ebe8b697f62ce5ea28b1348ca2c5c2534f5bafe3610ad729e5b586b725a5ee6a6892d61ca4a38fd6b8af61c7cb9ab71b18a2a69a2bc9cd1d86534beb142be3f397ec8df6e5)))),
(b 161
(b 187
(b 178
(k 0x1850d77aec49f96b81a6ecf1df4f2971b394b393fab8f5207e91ea3855e3d5b6b3b59955fcca9a6293958fc0cff67915057ebe7ee13be9e728e130ecf1b6e59b93f1c3af27e59ec6cf0df7097f32dff578de3455e364df422c71b20779155a59799faa7aa58c709df570bd17b797acfc62dc33717b03c28aad2ca9cfc769de3bd97b12f6ab8bb9797ab867fbd2ce255aa3bc6dad5db8db8c444aa36384f4b446be17223bc81bd51ba59e30e19fe2cdeb9f06384728e17ac6def51)
(k 0x6dd4c32dbe7bbd547123d199f61d9e32c5fc8c64ba4bac0c918dfcfb3eba32c5eba4a597b03888bd14a32f16e9a794f1d2a3d75fa26ca5e7d8b063a4dc3770668af6a99693748ff6d86394f6590ee933eff3bebc8a9abae977a884feeef7b98bbc346fb2ef6196e1a5b3e37371b65c59e58cb1b3c678cf658b56deb6c232c708ebbab6c6196375b3ea6444b7acecf0b359dc2db15e5adb62bd4f67c0e3e2cf031b659e224446dd9d1bd7949abb85ea2f659eaee12122e3b359dc22f5cba91be36c6fbcd6636c6493fabb86228d91f246df246f372e7c0eee18887715ef3aee2cc18cf8d95723e60e7ee72df8b70d3e6f272124266e40c9fdd5ea49dfa26e9f1d35d1de3a66e3d646cb1de1d35d81d2e0f2d))
(b 195
(b 166
(k 0xbbad632e1b3f18ea3871c0c31b86663ac6b6932b3226f5b636f5a364848addeb6f2b3f54d84b38c1d9ec2a394b968e12ab232d70999b4c4375a1b761ca8eb2c3ad0dbb0e555248e8e794e9c8cf2a747088d7191b759fbad33248c64b85c6385d79599d4c839671cedb09d72d5c1679970c344aece65c1f122744db546dd84d6c1ee239c81c1ecb37)
(k 0x4b43de86d53ac81874dd5c6959232b6e915b74c0e665dd334b49989f9b95f6726640e6f4b3de8f071963be865c68e36e7e38481ba66650c32e7edb0e95ec1c658cbbe85ec1ecae39bc4cb7943a98af17ee718f431d3072c25dda6386a70d123a99537289b6389b70b8c2c5d64fc5e92336d4dc67eeb4759092a6b1ad884ddd7e3acb7b2dae3a467a5c69c8ca9864d4d36e171e24868e96a8bd19369b557e11e912f5f22f475a5c5eb85c77d999611c2386b7532c221ad3bb97715bbbb5c3fd9f13491a7470c784d0c7595b196eb1c232dd795548eb7fcfe562c483afc7fb8cbb885f98f91c2e34ee6442b3c41eee3a5627eeb4a18f983dc46490d3b907678d57c8a51bebd71df66f1b))
(b 191
(k 0x3a467cac99d1c659ea40c9fb86671319e654cead46d8ad1b640d872aed11f67995b8c34435c253f42f59f92b103c28a9f043864799c49031eae1cac3667271ee586ca7a93f3436101595f256a63481a96fa256da1aeef27e35e9703868ad24e4cb848fb2cca98db08e189b6c346070d09512a2d72b3f708a5192e12d6db81bd5db3b)
(b 185
(b 211
(k 0x41c8a8e1a7c4c38ec239cbbd0ea31b2065de8e19a385c753898e30eb5fdfc35d5f1519a38d7a35f0638e1276b1c759ae16aeb7c8d571b86373319e33c81e0e0e18f432a6d698bc1943849cc749c6df20e868e3a1b4c33466ad62eeb8dcac818e120ecf9591b20635e1b99998ef3b48fac286e0cb58ef7bc5ea33b)
(k 0xf71af071ae35f429d9899bc6c81874a6f5363499be6263d5ad07adddaa7cdc4768d35acded4df235475d4cfdd68e1071eb6eed51530dc4cce364dc53e3e3b4dab545dfaf8d9bdc4998eb266f56a9f3890e39996b58476bd67f9593dd4a988bdac7cb86369690d9d88b8d37098917ee199c6c618e370ced022a2eb5acb5c4c76d1c89cb475a0f2b16bc190da591b2578916b76e55eb3b6b91b20e386366268f3320e5dd3f7aceecf6d22651c71c4e6e30f679591f2ce214d36d3e4c494fb08a5718cf6a9eb8d1b64de0e7bc367653c8492bd2aeaf92ceb194f9d91f23ecf1c34f95e364f65))
(k 0xdad327f2328f072373b236214a9c1c40c4e662c385a38f51023b7328530b919ddb454d7a3b50d8da5b752363173b1239f90d1ee62f06a5bd67685b693f0f988a0e4fc4fdead58dcdeeb7122e5ac84bad07a394f1f3812eacd1ef0720e2a61a17af54359a2f5c71b9b9750eb7285eef6ee4370a35476bd454c35ae5d50d6690d14abd71c6c8d866cddd238e0638dc313998e11de3546aa4ef22f5ae529cf911b639471b866632dcf831c23d59a50ddef70ef1aae15590d7bc5e777d1eea98f914b4f17b2d898bd072ddf16f51ea3bd9639dc3912064366f4b45cf750e7765)))))
(b 166
(k 0x18b2aa878b5678ed6bd9c8388b16fb8e0c56d5dc33723e3575a324759d5532f1be585c22c2e11c323999232d21d5525e854e0d6ae19b9370e50be384ebadb0af4918a33aaa65ec319e26dc23858662c7094bbfd84575522a56b679d8db1c23b59e3848fb3d6a2a5b7619792f192c58adaab8454981307d511f4aeb4c58cbaadc5c2395beb519235ab5aa9cadb9bdec67a1219f0f19231e46bd19e31dab099bbcc3de4655dc215259deae19f93f0eb6d8bf708eb1c2c94aeb46195770af65e212d51e6e5064bce1edf36c648c7df89317ad307d54b0f06abb866f5f)
(b 164
(k 0xe13d443ee63d56a2bebea1ccc3b99f372da2d45ad454209581ed4c4d44afe04f78a1e1884ed450de59a2c33757f03d55e9632ff4b07572a0636d5247d2b89063e05a62c2955198161d7cb78c9548619d49556db75a5b45b6c67537ad4ada4094b4ae04a88c76188581b36e32f)
(k 0x3fc64d6cb08bdea99232533511d55e8e1b0ad43fd3f5ed0c5c74226c99db56a5b5b629ea25850f152ebaf8e92e36da1cbc649b61ccbba4cbdb24b7e2ebe676a20fa529dac717a12743ba8d597ba46a8bf1a6e915fbab7d323fdb677d789337cbdb6c9d8874ef2659c6fb25cb5167cdc30d0e749691a67f2d60657cbd97b63eb46fddc6d8bad0dd231cefaf1c26ccb3b96a2cf8d94318e72c3c878c79bb6c555ea4df12a8b846f9696b8cdd659f039d8cf09367b8435db630d9f732a7032fa384c4b6ca9c0ee61d783afd9cda9c2af8a381d3c6595fc08e12a2cb19ea9ea8e11878917b5f40f5a5ed511b633dc3d7b8cde5f1f))))⟩,
⟨(b 75
(b 195
(b 127
(k 0x12b37a46e124648de646dd248e0639c8d8c191af5be3049f1cf7f13e2257f3baa7271cf2b15e72c8dc2c712638c91a65c22fc3cb9c9189193b855a24d4312f235896b246bf24648c9b4d142bc90349a47275eb4c8d9270b153c8eb246c31e3695ab443b05c21bc35b6193915919ccab95b30361c1cad7ad7)
(k 0x2f43de82d323646e12d72123948ab3c46da64559f4d5885f91baca12d35692d1ae5496169c9cb0961c3c6d2b24f5360bac608e924f03143235e8c16f860c0c3795ae96b898d64acaa46b8cec466234e46bd679533a49b89f8d94f91d64729036994b74af47493767bdd930715e204d75d8d68aa6b6c2e163884bac81b5c48e36cf26e2bcaa35e12c75889b21215f2748d9e8d1a634eb2b110e1be7346b85823a474eb4c08749ce47591274dc24398cfa6923abb859238441d9e8d2261c5924759e63ba47091b6795963cdcff23ad692319f1d49f062772784d857ae3))
(b 187
(b 153
(k 0x4c44be9eef1eae11c30925e27dc33729e34ede33dd231dfe1c34f35dea1dc97b3e6f1b17a33ea63bc17ac72ae25c62a469b35d646c5eb85eb1d)
(b 189
(k 0x3d4989879b961bccbc7a8e33d6b257e1225d3797c8c269231a9771fc91b9475cbc7b923978c775ebcee56eae585373aca5c1d9f1b)
(k 0x2372f36b71069e6e245c65e33c70bd637b1137c3866cbe62454a78d381a7cc3afc708f5a7d5cbc95b60c24aa95234f16292e3a992f82b3c84a7f37939592e63d6e25acc3cdeb3570d77acfc27f0e305524bdd22f460d65eb639196b1ea385cf4f33e3a31ca593f3bebca592f25f07b18ff9fb3c0a9493497a3a6b3578de3417972ba65e1de19f7f728cf7fcbd82304999df0520b617585ed85ea4bc68d848a897b8f4e4548186f67cbf0ed316233c35eb24c65ec175c145f9618a95770bd472cde4e1c460871b966661c58b8c5bca7d865ec1b1b4c2bcaae92f22f5622f59a08763af469b8582f5919610d350b3d4325e19ed32a8bdb0b8c26ecf97c1c9f8b1698c1b0bac75875b3475b5e5e4de9648cbd70bd63781)))
(k 0x32469b5c3bd664feb38d25e6c467a65622a42fe22d356897c54c6c6da266bac3be3a5791b1d3811931197867c75ee636b22bec3070e95891b2b2ad2b2b15f91b105d6ab46bac58e56473afcac91b82985c0ac5a627cab2366391b41612e72b2285d263b5d9af511218ee511acf5892366874c559219f1d20634dae48d9e34d8eb122e1165ec9c08d723ac720e45e5eacb2622e3)))
(b 187
(b 51
(b 95
(b 190
(k 0x1230cb212d391a5c93893b2ce10a37aba6463862ae537a32f52353315e71a3844dbbea3291d24be07110a1978e32539d0fa32d53794991d3c2547725477b29648e32f24bf732998907146cb38e46cf)
(k 0x26c71a74708be4c52e4ddca9f1d2ef0ef94a36385cacb1d233c6065ee3252a3152f51c233c709ed923d4f36b91efe4a427e7f94cdcb0c9d3e4a470c9d1b6590b2372f7790c3a5c64bc28e667b1ae970d77a8e951b9472b3efe41c4b8d7bfbd47f8d7bfcbc498716bb94e637c96894b4ebe1ea3965ea1bca4d311c61cae3afb253e46c69ca5de46c1df29c5b8c33f173f659dc4a5de41c69bbf126f4bcd449fe3581978cf8591b23662e6ee323633e4ecb72899ba44c869d754235d524b52f7f19a2b5929f23646dc2cb7ae1cae8d7b78709fc30cfee59b95d1472925ead212cb69872b2d2f7497926ecb1432fa28e919af734e3964e84dfc668a16990919aa172a7c838e5708a17492784b2deb23))
(k 0x1811caa90a12c9b61ff1b48d963fc8dd15ae19675548a917e515465117e5d13f2e92961935a22bc605ca3d1464b5967f1d333196f728a514bee0454cffca4d2ba60471d74aa48e8b5964a746592319f1b41475bd7023ac67c8c5e5432946ea24146796230d038b11197b5cc0c8c26b277a15ee32c4daa442fda632d6269c6b34bca4e4752e2f2387135d2a697d4652544b88d7c4d5e36384386f2c988870c546ba5ca88d7b092fbcca40bee1d7c6c3865249daf1150891d7491a5cbc8ff4dea3293c2b6c6c9b93793c46b2ad))
(b 195
(k 0x2fc94b2c698d75f820a1c93c25962a542c11b63949392750b4c50aa582e735aac8c5d672a2efcd393a9b889bf34e1e2cadf249bd6454e4e39e6fadc4854b1c79dbc61ba42693fe48e1146c3d6d4ef260cea973caa84bc84dc4f24456f218faf93eb6c2ad296072a10d34f9793f8efa9ab469a8e5228c74b5e0e55c9fbbc9b8d71477993c2448c6c938e5698e574c8d96bd)
(k 0x11b34450e0426463a8497b5f0248c61e0562f5181449a954562cd1ae19b89a897d18361c0af4c0981de9ed2ae37c50877538104591ef58232c6db04e4b453a30430433a9183c926e51d4494b03bd5e9f4608990db5faa44fe6ec10e8c71121a762ee8acb0d4f46c1e94ac43e923ee9bd1321d73a52c17a9571969f1d2a30c3758cb55a4494ac59a2ded728cbc8ef2a2e994b2c4c66ec11d21c60e34ca5df59660894b5d232fb797a8d57b8d0e7c491b3d56d23646c9b712aa61f5b89d88cb0f591a5c4be6277442596bd157c38d784d664e2b2bcbd497cde46c127e4ff5e4c4e4d66af1b2c62f75258f124fef329c695f25f1526e6365e62eb3293d255f12386f31ba8897b6cff1b636e3a1976d8dbd497d4c70cde22ad)))
(k 0x2fcb0b1c6d8db9b8425d6a1698a154b04658a11aecb94894ac552286b11b635cd35f89fa7ca1c2596411ca02e62711ae4c77aa160a74608af639ee1262ae63291df433123bc74b0e53591de3be36f72370969866542d31fe285a630dd3592c3096b854b1c69af231c43c4daf29708c107fc6d8e1af4160c241fc54b050e584a9ca460c4d86e16d95911a237137f8a94dc37bfc8f3f24e49eae4768635dd7090a635c70cdd0f112624a6c2a165ab44255a4c484b5d824c470b0c17e4e23dded31de3fd8ed724e6f8ef6ba8c589c228477a3da62a4a16bb045f88db5dc2545d223ddecb948cb0c181a4ed315f74b5e0ebd))),
⟨(b 105
(k 0x11f2966675a4df1a716a221b8db49b493a663846dc1e7e5d453ceca991b333039da3d3fb4907a890721b3316793cec54d469989110f4de36769fda4899fb8dd44db952069d8e956cd71a645cc6263fc9fb5ca993f39f4bbcc64b99519bcc65e1b6e5126e10a99fb5c9bcc64f6528ac385ed1487cec6dc1d2745931465452876920751b590728b1f26e7115f97bfca896118f5152aa67f4d)
(b 95
(b 187
(k 0x13b48c6fcdc91cbc22c54b1e1e5e65f7b21e7492f708d70a14bd8c97c446b8436f8c370cfd4e3548ab4c67592e127eef4cd7c648ef6a92f31b27654285eb6928aef6b9451472767848b5c8fa8dbf0327e818d72bcc725ea3748df116d377d0c518c93bc6bc0e4e1c4569eb8d1de1c2cb9fd16371d24633c48dd2f71c26bd7c4de630f8da5f51)
(b 199
(k 0xa7d0c87859c0c48b85eb3b1c21c33b3bebe3bc23d06d781c9c3786f439ae4ad8e37cd7818d713798b4dd234ca98df748ab69a8c7494195b2ddf1335a465426b67e40ce126ecf9d8519675897c70cfd5e19ea32d6cb2c2d714b3f778b3e5cb3943b5a6459f5a6ba85a72f14e3d53f26edf818af256d312fa0b5dd254c6bba5df07)
(b 223
(k 0x54c8ecfcaf92b1eb3f8ecec30a9e1af5b1a76708fab9926f4d23d56248e94328b3de9847a9bdd2a867654c89c1c7acecf4c6e8612b1abd67f6924e20693e69039995b2c6ef03369a1d64779039997730bc150e37510b235cb495542285624fc709ac7086111fdd69bbc828ef6991374b5cd68492ebc135a412c7ba55568af1aeef12b6bba60e11c8d85f778ef45a3d3f12b545de775ad58955961ff0320eef0df89942e92061a713778a1749b54640c93cfc74a8c548b3b849dc0d42d71033aac5eb41)
(b 127
(k 0x49d371bdc2cec9b8e12570f9d93b93d7499870c3c48b5e7625711a1da470a375127e264a9cccafcfed226483cfec235d992373fa2e848a881cde4e32d6218edf879132070735b2f21f3b6bd64708e95193f0e2a52a246c9dc0ed259e56a16b8b48e5c29d56341)
(b 235
(k 0x52d372972f11b588b399d74a5907bd93726e1b68aa71858c8d32aa66be3bc52daf078186b49cd71d2b1206a30e22628d1a6992abbe27590d7508d712b3dbbe0e3a4b396374bbcc4cad464ad3f6588cb4c35a2cd0a44a2ac458975989ae2cc2ce5f0311f2b77ab46b89fb7e0637c74b5ddf0728a6193f95b2caa1a635e36e920e41c81a8f569f24f5311e386c644ebe3137581a3aef199b0cacdb41)
(k 0x237432bed2cec58d44b4d84b4951ee8d714307ced04b493113369ce8992d25a68a27c4a4bc99162cb2770feee9483e77335904a564746b225c295112f519031aee983d64478cf152d351d073a4ec93da71a52c8d8d720aef9d93793d74c2d44ea9154c4475df99ba9612629f20ab0a321f7322468a14799a8bbf0b41083b5dd21ac51b1ccf23683b5c3864ed3bf9192370f4fd67ba6d))))))
(b 85
(k 0x197893fc6389929b0f659591a649fba6d18e204db951b74d6199518e4ffab4d2a2544a1e86b249f2a18653a09d5aead14a3a5124fd6630d8e3a48694a4fcfa53b1cbd875cab0dae36ca88ef14c77b6c59a9d0a297591d341754fad7658db6cac48c8a3778ef2561df41cc9f442859a1733031662feb453951085bcd06073f0afc6cbac1c93c0e830d6b8cb454879136b889b5d1e116b165ba45061ac77293b276f51de2161e8cd65951ad56d343f8856585adae5356d05c2c9)
(b 65
(k 0x295b6c362414761638c72b6ff42861cfc8d8d77f93b61e64a89031a639cc9517fa172a31c93b0c31e3641d8785a6ab4d0885b2855c493b1ead7c2885312f52079513b81d973250ce90aebfe3617dd2d7659891ea22db7655340c79dd9732a6dec9f903313659db0b9561ac44fed24dd852367166e9d999c2da477874c4c74a6fdd428e97ad77126c49de1459e8751ca9452368506fe24e2a8e169ac9)
(b 195
(k 0x9913f27f698d93f93b54b10cb46846ac498ab4aa2ccff18ed715ad91327ce06235161471318b24678e965ac50a36c70b1ceeb4c34fbad715a6b469c9d3243ea2c93693b1ae43e7623e4ec97ad649da6e4d8cb7a874a4d43365321e49dbbdad1d461a643bcd7369155a26c59bd4879aa9935a8d21e5193726eb34c927428e14dce9569b5924cc47bd56389186508acc1d4a2cc7a8b4bd54a215433b13bbca63131aec4a63276a8791868d1de0a6763158d94679372a23164859224308aa6250a155651245dbd48a990f236caa18ac483847b4c8a910c7228911d2c72aa85aa3fc6386159bd4879625a49dde4eee85aa315285b1a67f1ae911578db1d5b4d)
(b 55
(k 0xef2cb692d231ddea51aa0ba896b8d3598490d72ea258e093a161ab4ce8ef15b1d1d2c3ba9a11eb79a287d342f52563be879533a4ed3389b4859189ceab4a9849a0da6a2265891c31318f4321f51acb246b8d35393f24cd75d8ef31236d676748c61cc5323844db6c938e16d8e177b4c55836f2a6f6a86dcfca0c6daebb24646ca0c8d316a92728aa0c6c7fcedaec70c76b9ee36e0e4dc91b6c9bb4e4ec35688f23a3be263d606b32761667d146a7aca6451a76ca86bbd682891de8f959227417485ac96e1226ef69ab59385)
(k 0x2aca118632d5e385663d459a154231d22d52a2515aa4fc4a41493e646b93435e4e65b28c72825b6b2d7051619f463b55eab109a1c458bd4fa26c7f1c2f51ca40e4e838d77a91b74abc47dae74aad0ac9))))))),
(b 112
(b 73
(k 0x5bcfc49eba57e53391724d6ae4bcaecdea24fc948975bce433ce262cc722792ae4966e58462c943159f519a8cf0dab92a6c598df47a8655ba429b8cf0f532d7c7fd4c32d9491d36736926246ec226e6e2bc57a9c8dae5fe2ec404dab9699231ec975b91b20c4fc4c25e6219f232af3157bdc3ab4d8b41)
(k 0x3dc1bd5eb323c5796657c59d056e9b1ee2ed3e0d6af2ed36c91a634cda3bc4789f36abc27dea973e93912f7d1376915625c8096e29578b7a68b38dd0426deec9428631662026d4bb4c45d2e50652696620cad39aa6c2cd3e2cd2eb712e3b8f74f86b59bd459b1a2ce469a8af479010de772cd2ec53cae45d97e62931599372525465e5766a2724e6f16690b9c2ad1e6293759cc6fa4e51f272d32726f0559cb9ed20f426d5ef70bebb08b92b4d9299))
(b 94
(b 77
(k 0x17d2564ae5369272f926e4d462935b5996fa4aed2316b37ca4c1c8c20ed368d447cc21ad9e65be869985f33123e33e6e4d419536cfbe8cf23f21b4b9c497124a6d260e62256859c939a68d6ae66ac9)
(b 93
(k 0x852f27d28249cf23150a1ea652028528295308c51ea4ed8a973ecac9485f4f8c93dca6a7d2e4c48da7cbecdd67132363d4da4a417e03672fb3111f2fb5d2215eff35d0aa7)
(b 73
(k 0x13124f295f494da4f91699592b2573124f3927f291f735d79dc4a9318d91ba89219a9cf8325e5f66a2d34f4ad2e1e5258d92b0329bd4f4b94db44c66e2726f0cb319589b9a89525e4be3e9b73b3c1beee2ba711752556e359f8a70de9b3596d1372b8095125252ea22be6a1be9795adc4e8b753bfca890f9590f5ba6cfa21445d4407b7597c4c2db2fc5cac429ad3ccd58b41)
(k 0x12eb717a850d233d0a5a4948b79cb64c295274c889b3b895a5c45abc45a6e821ec30a7c4589c44d662bc4df4a399aa4c958694d9652832b4d4fab714dc892f2631ff692f2971f23f4d3898ae74a89b283131a5a09f43e9411413ecac8db9f4a714e9e4629353e89f59817d3eb721d2e5047bc4c62cd55e50428b9c4acef354d8413323d50e3524acc9ea7d1353b935a0b153a4d49a935e2935c1935a08e42747dcd4ee0e6792da7da0b152ac9))))
(b 106
(b 175
(k 0x6065eb90bdb18c9a789529e60d435f95893199ae987b2cc66e5f2fe2e6c62272fa78af1f3779193b31644e5e31a61b5d3c9dca65652c326523be64ae96594ae66e69450ac65e6a295122245423cb1495c0682971723254e22ab9748992e723578a9ca44ab25239bbec918406832f2462665f87578791421934fc1984949dc43d7457626b917d97d066eb315e718795c8af0c547be448d2b41488c52462f4ca314f37d4c96125f8b29e2bb299ba5607962df65f3125222ed65065f2339d42cf)
(k 0x52c546425985cc85f652e532f18b98cdc989218dcac9792fa891b95d04578a15c8c7cec9795391d04a0d2c4c9414884be9e276727364850ba5735f5393113250542a71169294b23f371172f988a1a0df6a20a18cd3491ce45f54f2f73846efb1f14d9785cd4e6f2929f390eb8d865e3e5f41899312bf37243491965265f4195a5c2f65e4c6362845ea6e462473927227e63514c93b2a7311562ad9f3924625494adc9caac4bae4c3419591b1394baac67acdcf6b16619e919187dcc498cdc9c8af94d7d322dc67acdcef7097c8e522e54e29f3707962942cf739311375cca459d06262e4bfd7492c6c12b65988a9cc69257672cf1654bd065727))
(b 100
(k 0x1132fb1b27c9aa74498a10e86ca367d2521e59e994d9370cf9194195dad5f13110aa1bec6dd228494a65ea136992823a495c3cb6c7d2e504f6679e58aab2d2137414891f09765c8c17c8fa5e56d7509234caf4309134293b9a89bcc44dc8dee4dcc91fe3dd8b413d8bf062d050a44c55cae731ae5150df6361073b1a2f7678ab6cabc98898daefa1af2b26af728313949692ae0c2f9b5c6c4589395862d969189d04f639c26dee24e576b2571f12ba09419bc4c4aede46e273b4b9412261f4a0986d72b0fa18626bd1fe951420e6a189a15b2b713545849b9d9238c398733e93545873899e52a314beb9c5fe6a7905562be41e4ae1ccc2c94c8f516e49dea2de6f3523f13508a114239ed27d26aaf26a68a6d3ab3)
(b 124
(k 0x5f4b5a14f725697283352fa2be6a3ad2e265ef5316baf9298d96ba09419a8a132c4d4de50646b91aec94bbd44aefa14edf14ed7949691421cd3a1432b48d04f653c14e9f5729f512531313bafafa2f43e94c215ae6122ed72b4b9535f495c4c89abdb2b7)
(b 130
(k 0x39ea6c527ca0a5257e4a4d62eb729ab3272136c99492526f312bb2324a5a6422447aa86828ba893709626437b14f255d737d1579b8abb164625d6ea107d9c93f94957939238bd049384fd38795b85b9e6ae4fdf6c99a86f254497225a59e24b917d969126612ca4d6fa9194994368b93eb25a22bb3726eb326e3a67293d048f9419c91fa794d5066f2989abc3ed6e44c9bcd5664dc7b0f29b252ab0f6af1f6bf26a43dce9391339e6eb3508918e7598e75f946d2284949f49aa6c9f9364d5422af3562abc2f9257dafd929d)
(k 0x1132278f16644e5246e832716e4a54e43ca8cdd665944fd4f2912350abe2e48ba88b995d06362ac99272e72832b1bf3593893d74b694d9bca53589a5c4c8a1a0895d0448d4e5065285be8c92475114f5f253132832b4b92b153ab9291be655cdf42ad6ea1324759992c35da9d066aaf)))))))⟩⟩⟩,
⟨⟨(b 118
(b 101
(b 175
(k 0xafabc48f062d58262636316befb2d65a8cb15e970bae96291715d57c8c6593d2a857c8d0ae90a142b1eb6b115d9099d56d6d6289f08b3dc8c45add0abf1a59089a4b51786b34e58c769a37272ba2bf2d3295734a7d9089e8f56aef)
(b 95
(k 0x2373ddcc3c97cb4ad89b28471a6c8c5ba5a28c2157f07918c721eef93bcc3be4e3145f8bf62c8c9192376bbefa6f44ddef512fb4514b75a6c745b8336475128b0924616e4932c3d3647566b525e3ee5a5a474b362e56c8dc5c8dcbc5fc9c18e498acb61f0d)
(b 195
(k 0x4b43de6f1b2ee142af87921778a35fc8c28f5990909938c70f742adc5b542bf91bcc4565a2ef334b52787c345887dcce7625b0f90a4e544a6a7452b2c1428d90afc5ddee939090e6f787b1646c3)
(b 85
(k 0xca48462cbfdb0f1ed87cb4589da10acb18abfb687da6c8c9187d0a15c6a265a691b2a21f6eb239085fc8d1762c74a696d42927528a8c3c5fc8e42246bf62bcc3ea7a48c87e94919164232c38afd4a1f6cb768972fcadba48b8bfadbec9092139951a99519ec3d8ac316e31d363bd963ecef2a30f5995b12f0962ad46193b3ab6722b2da6866c5eb69395b22f3b1d259e365ae2b2f0c79ea768bcb496c84ba97563c9e1f0d)
(k 0x7d16932c84de975b6a141cdd256ccaafc42c3d16c524616f1b8e986ed22a8d865c6e464261eb525e4d88d8c391a7d7e1662fd3f2d778f709d868d4919a386a6c46ea24be1ab3878b521e43e364362f2f19a9da2f2d14d9d94dbac748d88bcb61e77c84be885b38b5cc951d28f3a28c323aa51213ed36ea56c45afd8b232cdc4938855a95b2670f24ef318ab59e93322a8db34aa9338b8b78dc3c8dc9e1a03eacd872127a8529a26c8aacd9a0b38acbe1f0d31646c8dc3d66b51eec5b89d50c37511466994b48cb162f3b6a1450885bba4e3ce1ec5196272c542ad70a81)))))
(b 103
(b 98
(k 0x2fc8bcbc4b5a6fb2b64ec276a5bdcde4e4157994a2f0912782879142a55fc3c5f8908cba6ccc2f57e4e56b93438a1313115d6fa948a31e465ac49a94d5ea86a323)
(k 0x2548dafd350735fa9c9185fc8e9b1d21e43c9cc8e9a7a484a4c65a04bec8f7a43c40cd4c492726f23508a140df74a30aa1081092a149e752ab522a4562e25c8aa061f0d2464466e4d49792f4a9e48286b21e755faa6a2254b696d3cc145e8a33998b7bafc588694ab4d4e45c46c6ca784bc3e5b152428792196afc3cb4e1a0534bc8422d7f4d25b0d3163a2945ea249e97a22d7e23d96a9204be8d45488f449030d17a40a542e88558847c5502c55aadc5b91b8a8b31dec734ca48a543c93bbc6ebf0b3bbe4e5bc561a17f0f22b172da256a22a2b7999159ac6c4a825526ef86c9d6a24c5fadc2c64250bbc9ac563aeb))
(k 0x58b14a688bc25622c64ec30de153495a98ab716abf0c3848a33bc63a4e5886551891d35dea18e8fb0be17df7372465bc6c588c393c256a30c295866f29e18e5ab7151a696a1d44ea8587235faf44a94d5089513ea726ab530c52446cd5de22eef4aadd82284849d727628314d424a547492f9191522ac775b15624b48b9868110d7498612f4d542ef8ba6e931e6314bf5756216b35779351e6a1938bf20e9723b27a6c8c8d897a688e8738da85de5fadd7ad3)))
(b 106
(b 123
(k 0x29c4aad45caf494b245b8ab0bab7246c35c8650592d2497b8f75a94646c5a87f309234bbec61ba50ea15e886a84a364d348d9377bc9c598974a8955084bcad0d12312eb78da857a2354324f234b5172ad92ef)
(b 122
(b 97
(k 0x22a93ab4358ad1266d08acd84c849a85bc2642424c4dc69a7514d56ad48d89f849772871b12f93cad8ec50a5ca61227c778e4ae56a930739396e5549b4f8b54397428ac73a4ac95ddc9abbcb3c9eba28490c269a95)
(k 0xba8d4619565ba544aad425c755bab4256364a4962d4ba17e3712ab549a844b850d0c9e82e6a2eb1b2c8ad1270d36ac4baa9a234ad9085b94c4bb0d2a2856a8110a2150252ca6d9c4866b094a866895778ef84a2c50efab52f222b35a18efb3c3459e56434b3caf0e214b51deb38ef5bc35422dd67a88b78497e3625e8b25f2b29a6514e5245ba5495d74be858893515a5551a450ad1269d34951469948a9678dc34bc91b116e919b094996e8519a6f56d24f5d42a0449e0642458cbc84eace624eb1a98c321303b4881c25de954b88111a65143aea14b4955aea5481a6650e370d36ae450977588c9c359a4364e30c8da569790e22c5))
(k 0x25c7da1424d169508190b34bb84a6eeb12474d5c89506d33843bed2928a84434dab13263dd0e316528166b0c9a89aa4d4348d2a2fd8a46c66e4c50da67a3dc9199430d2bc35ac4bd86cda691b1378da4c1be36b186af446e1a21c50eba2b67a554341b57221caeae6ee851f6c55889aa14269355691bbacf446d1f2109f4bc359a45c8d994ba8a1a1c85dec9)))
(k 0xa5adc6591157bac9a8529857a18f1b7594b2535f61a84a78b79a8b1286434c25bcbd7614b3d12eb775c542ee422556d1525d5130d21a0d2a95886b1170944a0c5da5c528a545921869e56e2377511b86df57a284a9895979ec2555250a9587051521432ca9dee46c7b8b78d8dd03758b740c87c357a2bcbd12aa52524a65ea12521ce8e4a5ee7961afcb4b4a0d6ea11745cbe1a50c3b8ad9187b5ba2c534ca5c54aa723a2de362de2f0d7b8a127a6514b3dc849092fcca949a90f97c3586c9))),
(b 91
(b 118
(k 0x4e4ac8b78d9629892f87d14bb9399195125f3923f31b2897bec97913d6947ac85faf683232ca43eb22dcac92f064bcacc3d9e204bda0c6e8b9d16e41e4626723a08bd17b3b18af72671719d7b9478fd161e32c3156f0f21227c62ade371f98df497897a16a2b48851f75b2ae55d6e1a2c9a3c3e3e3ec64a7c7d8f5a8a3f6914a0bebb23eaf6488fb256e5459f0f8dcf4878cb3ef060b769bee5a2fc97d5c41ea2cf15164d06474d2c233caa961b8c3c64bef0e4bcb8d1cb4cee3e4f4428bd6091fb0c3c60941b0beefa48c91adc1528f67c3c5bbec8792f7dc7c5b8b791c069b19)
(k 0x10f0db3317f1b25e43c4790f97c6c9cc8d197bb3c979ad12fced14ac8d3a3cf63e4e466df4838f7a38c397d16462b2ab8d86193d1532f69c34f78cbec8c919c391729ac121eb38c1bec654f4cca287f2dd96544ce99d8399d5c65f4567c6dee59497a3e17187b2e374528a4fcb8eb69b197db9ca08c12725060ecf7b85fc8e5650483919a0b2c4ee9b594f6063541acfb7d20e41daa41e1a17f07bed045f883abece27c7920ecf2864fd6ebf7b943acd144356f191924645bc35ee15f511933f83cf636df))
(b 106
(b 159
(k 0x4bc6f8df4bc0c9794d2ab3d608ff51eba3347bc0682db1b63259e33cd68fba4648a9668b119ac92a63267abd0c3668352d2312bf3d5ea3ca6c7dd22b43099b3d141aea55bafb0c10c167d365e4bc4d8974a94750af5f6e5)
(k 0x9f12f3331ca68b11cac3d35d32d1f63945ed057e394dbbb8cf10ae5989771ca36eab311cb451cb351d341d68fb1f65a5b741266162dba0d1498cd5aa4d45ed04728dbbb8db98b16fa4d5331b617b45a39ab978dd9abee1a37cc14cc9792f74bec7b8fb7498530b516dd042dd7a4252ae5a6c8c434979b5ba12e48d9f770c50b38766bfdb657467d049e8973564bc36ef2f74874bd5cb1729a4be623a5be4f49c94d6de1d825a53d0ba3367a27ac92cebda6ba4b4b75f65f446b3ab116e186e92596716efb96d35cb1f))
(b 96
(b 159
(k 0xcb2ba4ec42b3e9af70c77db7465a760cb81d058629429676ff1f6c314d52b9deedb1820a57fb6e8250e36df19a3dca6889a0b361a51c66d052f52ba4a3a622f68232ca0a770f1923054adbae857dc480df4658a5608a164a167a1cef716ea12e24292a5edd460c069ae5)
(b 160
(k 0x9fd643946b9d2c2586a37d0f5beb5433c7db75266fa7e4be970d1426675e5857267d746f90f67824d42dd1eedb0c97bb7e1a31cd11eedb14243d1ae51cacf6289d1657bb6c1ddeedf6ad14608db39460b7eea41c6d9dc87b3eba5fc97b9c7bb6c97b958a4bcdb286df6acc41cdf617a2ded30d126cf07362b75d22bd3b28e5a5aa7f8575bbddb62f4638f77d8f75bd74324e6c57285bb6cb089fd660e59deb5d0a1addeed52ee5a4d6478b780c35bf4110f668f5a58cd5a5ee504d1ad95b3ec56cb4a15d2936e90f4ec5a52f64bddb64ecb0bdca888f10b5116ec57bc3c508285f6c987d6dca32462ebe9fc1c63bd5bf3d)
(k 0xb3d7cc72830f2be57dca95886ba4afaec6f93fa08ab306c37db6cb0961bbb966a1eedba395d2eedb2c2e59d8c364c679b666d5e49ba433c9cc35d24f4e7182db87bdca898ae597c5c458cd19b076e8535f72f74862dd51756db6282506b3076f9312ee1bb411eb35cd8db406b65f6962b6dd89b14678cfbf8bdb48db80d35cb23)))
(b 118
(k 0x1171429186b8fcc42f46b1910e3ee623ecb12622de830f4290f2eafb4a91b899770857da730f8b99d283758cd749a8b1ad897c5c658935b899d762f41879750fb878851ef9d2ff755bc6cba8acdd75b2398b1410b173125c50b1f4a90718eb110b1fad9633075916f572d2256b2b8d1cb484ada462cb676a097197c5c748c711afbad9519d98712b5116ec57b8a39ecc1d6e3f1b879750df5b94b7111f5b97bad0ca5d54b7d8ccf44a8a534452b7c52a8455d8e3de829591854cf497a544aaf4b892b758c8952b2bd12a36b395eda44285ba152a3ec71672b75ecf46db2e3f4d)
(b 114
(k 0x2c4b72270314250486c6dd241d9ecd12a4fdee0931b28246d6f5312f13748cb81aecae93d8d9010b7b1c6c5373f2319a3a6329fc5e82db29a5352a47c3369f1b9e9eec7)
(k 0x32c4ab1ca6b3c4a8c72546ab35862ed9e2331b65bec8689fc6c62b3dee46c7bb0c47e7ac77db746591b21e46e7a33e9b2f44d524d498c6c8d99f4112b135d90d25ea53755e2f486cf49e94d68a549e8f7a699ea5639ea4e5350c3236f7bad044d4ba9ef4186df4a08b77ba2623e3225c5dbee3f4d21e25c97bee3e30e324bc83dd4a0c34f58dcf59ae91ee434a6a6ccb608d69b461cbc25e9b7bc7c9d94d97c649e88721acd9ac5df64fc9acb52b27719ae93525ecd1d30f4fc8bcac9c87bdd4a2ef5aabe88b076b92029b56c52b0e9b2310615d47a02a561a7719a089eabc2df07579cd3b1317fc7c6293d8790d2c69784de5ebe33d6f0f14a27d8b3127a1ad36cd18a43f633fa0bde36db))))))⟩,
⟨(b 123
(k 0x4fc6dbbc448bd58bdc2c66e536462f479292b18da5c9494d5d69212363bdcef5ea8451e363ad2f4b9571513f2de4646ca6a5465ac48da8dd2818aecfc3a6364fc6f96646b16dc148d88dbad4230c438c34aae48d91d5e94646c61bdd2aa1a684aae42871bbe92ea177b4c25e3630cb17d8d3246c77b95d0b2b17492b1122e455a27326d23645d13710cb83d75dec92463ac39b0ca49df2b63947256ef8195d2066f15625e92a50ab7bc8db727)
(b 112
(b 172
(k 0x1f464df44153a2cd6a5344d9238289b699656240cb5059dec151243ca6d14918f78d84544dd5937118a46c93b4dee316be18ad334cd41e74a296eb49)
(k 0xd33333f0a374c6c8e8ff8d8d31a63a57eb13264234d1b91d9cb0855adc43d841cf163575db1a5d359b8fb0b718aa55f96764cfe4251cb8cdcbacfe3a1649fcd65229452a5cc71873f938b11628f1122dc42a7d6adf0f22bac9448c2d14135935d0b7aedd5629b0fa2c7321f458d166a156df09a9f29ab724e8f377510a5649573faeae43d822d46594287b21e9b5887352b1646f70b18e9495a895dc495d743ca72aecd6863bc1f5de4bac4558b3429353c92eb90b22d66a895b83be42f328ab55295b2be9f2b6e918a2d4abac6b6668ab172f39fbde465d49085a5377dde99962a8a4b49fc8eeb7113f909d213f58c8def5d28a2c6ba1635d18cd59317))
(b 124
(b 95
(k 0x292d44b8d30aa54818f32ea6fa18bf0b29b0ea2d4e28f1561cde695918710e24924e5949ac40a91b3ec2dcc2974aae46592727f1d558733357e25c5d994950ab4396732d7575798cd5aa244f92b23a7325c5f676cd2862573a256bb3516796c9d260e77d18e60c9c97379a1544ab87b2f29719366936fba50e64b9619a91dbed14938bef04e62c52e66dd44b8d3438934d8becd4e3dd51739d76461ec30d1cae94543cd41566a971a18e9cd6ea1)
(b 75
(k 0x18483a5c5fc9c75b344f86f206735f8735593b5b96b14ecd49ca89438acd5274b25640e421be460debf2a2ba9e4b3a863a8aabca8849aec9a92753bad7e30549127713273569cbc50e6a26b4b177758e8b71728f26a609234ba84918875bc45a60c1d2cd5e717)
(b 175
(k 0xb52b664e8652f0a58ef2a10f23ccd23a41a5a72f287171438dd2d437d1925962e666221a672326a26148ae7418f2403a975c9a48b8cba5a874a7d19246c69c8e5e5f6966141e765c9e7464a5f7d8bd148a82a1923d2c21569345c5c3c9b122f992ed2d435d)
(k 0x6749792bbed142be425f65f7522e45e8a24e93ba8730b59399164b2d172a221f67be893c8f4a46e8aa1207752ce14528c8a947d6484d1f5825f42ad97bd4490f17e9d5ad4734acd2c8da5ac8ec6c53d2e9fc842fd172d246165a72fbadc49d8f0d2e4e2cb2f09f679592f1d32b348b92847996d50c844e94312b45a4c95add437d2692d14a2869b27bad2449de64acbac8d5e184589c458a7493a2596242a712ef38b845e8630b212cc8c64a776b24695d1c9724632e0695c9d435d))))
(b 114
(k 0x972fa93897b3c1c9a8bd5185a9353ebdd624752a3dc3794faf9dc7fcfca7a5c4decea70de53ca55aadc57c8d7f1b12b2f4c792e24d9aaf22f357fc54838bf16ef35e8eb57a2e20e48d6ef31439bad5ef0f14e2fdee32d0729e41646f75187d162ab246bf0a22154aa1578adc745f86d5893550a4c6f29ab74b88714253a4c5c9bc53c8da6e9)
(b 120
(b 103
(k 0xf70d21277da4a84918a1b287b8c98d94369a86fa6508926b0a069c6cc2a15eef429cda2159216236dc4f229ca496430af5422f5137509369882bdc94b0cf24451224c4ada661126a70d32532fa8b0d4295)
(b 82
(k 0x9d172798bc7b9ad2310390dac658afc78d3b594b9a9ee8b28e4995e24c448b1a6c8dee46d7ab72364aeba4ac59e43852c91d297294ad2a0c2974ad7a2c47bd747ba5479af64667c32d7f830cb5fd2e6aa1)
(k 0xc31964ace71b2ba52de624ca59cd475fc1c5e8c91ef6b1ef17558adbdc399d64d4bd49a857e29651e5a2f5270723af75ba5c22d7e2dc4a86f5fa8449ac57a25705116bf978adcdca3c8479889142c9a6c8cad945508bd5bc75eec71865acaea84a1a569a32c325568312e9320aeb2d22474306d459f5922dc4d5427d8ebdd62092c91924dd2652e468b10781986a15fabc2f89d3c935175231f63edee4ba4d4224ca39672e8af0cb45a1d9225cf312ea74999737ddc5e94727895429297bda5623ac97cdcbec8c48e37c312e30dee48c7312a97e1a8491dae9ad3)))
(k 0x6745fd0ca1b2c9089ac9c93ac5969793530a3526b4525e1dc9acbc9792f9ab1d42317359f9bd7f1b0a1938a56191b28f4b23630d2f2f3dd7e4ac95afd5e2a253e572f63c3c9a8d343d4e29c62cd58f150ba839270a593a86964852b578c712e31d4b2765869a544a8a587caca4949bac9e5f03)))))),
⟨(b 175
(k 0xb1077d2f4a2a83edf466de61a2bc57866e9785d29f4b6d14ec85d0ed75aa05d37c6c7d92e5562a84838d32476b2bf5b25255e4632eb783708ccbec41e3b0315dceadb151d270c6e96435712877d5b65e1e49fd2c9190d8dd6ca397157923698c4bee375d2f2aed7e2e85127b99a14e6da21442b4d8a4fca1d74629233ee9643591e9b8895e2f125af7a5461a49d590f245f7b89189589b6ba4b5292bf172672b3171b0faef1178dd6c9595597c9f333d)
(b 195
(k 0x16b3d232dde67c5fddc76cacaf8195b538932b6af0a5baa84a6bb587231f643d863ecbbc565a50c7098f9ec3e573b0da6a9174e8d2c5d8a3143c91727eaf36ab41655e65a94368a5e4a27221e4d50f25b512ad246a51122c7126dba8af2476b247172da1b70a5af233fac8550493dada1561a9d12e185aa2bd4a1842ea5d3a5920e1eccaa90a5f48c8ac6a26d508e11c26f1c23858ef30ad87c34568e19d9a6db30a4ccda15e454494a59c0d0b212762b7230c590aa491d1d4e16499aa4162fb99e3c99df61a2b7236dc6c3b656ba8db11e4afef03b59c19f8e110bc1077a85e77b2d620c667bb6bb3ab63b6ab031da284ccdaece9ecacc24ac59c0c4e9db55c49672b68520670ab61b27)
(b 85
(b 225
(k 0x311c9ba964b58cb1293a217d27d02a7114e4bd3a5d63646c99a5228417bd237a1beb14686ce49eb65f68a2c4228a12e89d32fb6aa3348519615bac34f68851d27d589291b6852e39d2abed2e83bf7a6566cf4329550ca4f4fa7f24eab2fa57eea4aeabd9128850b29487764659ba9f56249d2b257635144341ea94b3752b32955742ed)
(b 205
(k 0x54436dd4c8ab4209910955a39457c5c8db2cfa32d3b0d246a28718682b91777b2cfaa529a5354a697223bca8c367a651757d92f23664e5ee94991b23a8dbed963949ecec9fc6dc2c51d5909c52d67d2b6da4f4e495b7344bc58691b2fa316421e67a15ba84fedb2fa2a143f90d8ba5a46e56ed)
(b 245
(k 0x1f457831d28ad0c11c3893edd48b213da164b598b9ffb6ea40c949c5baa367d2768dd143cab6da2b472dd67a851753e859abc1f52ecb4befa1f41f793759ea948b96d4e88796672b848bbee763ec618ee0e62ca8cee36c525e5b4216eb2f1a197c5cbacf6c659d8927b75ab93b2eb2f46ea219483b14c9859e6a9462bca50a76ab0d2764ee2a5acb6cfe520ee462673b8da4eed)
(k 0x13f23763207472e641ec74315e41c90a5cae51c42abd03672521cb5109b50d8cd2d7e424bc97d1ca6abf8f2f33fcdb0cb6886c6eee4848dedca29210ad9e1e5f497db4cd0caa1a68bade49c897d38c54e90b6d9f85deeb6793d2ca892f2072125f4d508a56692f2cf27869638bdec9194d2a3290a5c35f7338d90393899c8c18aa18dd4483cfe435b))))
(b 205
(k 0x1570ffe516bb6a1421e43d0b3bb38b3cedda8b83861f3b9ecac8b8db8a91787a0f2d0d6436764f6d627657d76a713b37b6c4e90f4b9c55d8ad15e85668596dc362a3949721b7d276db10acd8d92b13d95e649e8efbe8efa2d8ca2cfc59f2e58e7a4f61b758bcbcba8a2cbd4a515756f5aa546da33f75a6c8cb19895686dbcc9f8546dcf4fa2b42ee7e40f249d8e1caada858696b256c518a1c2c5398c4a594b2ce474a694708ce916ce67696850ef56852d54dedae5665e373da894b0db9ecb4aa97bab96ba5c8cb58dbb38db96cfeeb21)
(b 215
(k 0x3ea8452d42356334248da7d1aa86d21e4509b44b8e1369f42c8af1c26269a6d56916eb2128aba96b515752c83eb566d1c2f31c252e36798d36d8b381dd6428528a2bc89ba89d28a32d639106d9f77a8534aa2a842bcfa40d0b752cb546594b10f3f4281774a9d23a8518697508b11ca9d166851465389d61a84b2c5142175aa3e8a3276af4292730f2b24e5ad139724e29d2e4ac93c75125d483e750b3f127ba8bac0cb4cacc24ec8dd15758e9292671ba8a84daed)
(k 0x55436d3e12dd45d9a10a6a14e91d42df48797921f67ab91bad8b4df68a49c569274eec4628c6aa16285162c5142cdbac3462afa43436e5e93ac6ea46cde92786a144ad0a24f0d0cab4869f6d33d25e4b6ea51491dd4979a1a288ebbeea45ca13ea96fa4bc59c559773b2914312dd455ad249f437d7688510a24e55509f449e365447d50a2f691425d1421df2b56b367a6d)))))),
(b 101
(b 195
(k 0x48c42cdc4f5e76b17e705e7552465a45396759bcf833f29a35459a17820a16abcef65549b8d42d76742c246ce429d819390d3b3dae56610c3918dbb5863382f3aae24aa8ada86d7351721754208750f3d66285861345988f69a346987961ab49e14ef726ab310ead11ac3c989e8b3adc6dca30cc1d6c61cdc69d9d3b0d)
(k 0x2145fb14799b361979a5f55391ca55412a04de88740df58a4ac77aa5da6f46d8b540da67a5544be54bac6c9d86e644ad422858a5f6525ae7a7569a4f4a6c76ea2ae06ad0a877a102a1cc8532b70fb4df48d9821ada7751395998bb486bb18b3a1cb1c3fab4d86af4e688b0a137c84fa5f5da5549489d256a1beb14ab9573fbb73247421436ab4a137c8436d3481bb4a7b56ea9ce14cea7a46c9eb4d8a9c98310a60f7accdf4adde61b35))
(b 164
(k 0x6741ceef7d0956e8d3175ead34badf57a2ace5196d362c7439897126d553853b05be17dabbdd8ef322a5a933d298bde96b90957062a4eaf99be8f70dfabdf6bb3512e35472b15eedb0f24a53a665355a9a51a625d16205522fd7ac5be8db2aa792ea957695717735e646e8d362dd6423746e8c5caa2cd30edaa8f350a744ab06ba31275195baaf69ac3)
(b 191
(b 99
(k 0x2b4950e569a844356aa48874ab043c84be0cc137aa41bd52176933d8d3728d33cc32d2b49cd44fc3582692c255cde4478226f9d9a8a10760eeafb32565cec24af166fae8310f61888b1a6879aa84c1a7615d49d846da5cdea9cc87917295869743d8c34b8db5e5664bcb39ec970b259f92b34e88b1360de9d619ec7b89d61a5c32a8b3784da2db6b3c1937212b54446dacc36c4ecaf4a97698c5d74c492b88df4dd93d2e8db87e667681)
(k 0x1bc69f044a96469a34ba8b34e8ad2a93534a2a6eb213a8a10c33caa5da3b481d74c1b0cb0afc44586d34a82073aad2c276a556add0da4d77a43c30eae9dae86dd5cde879d5eba9d11aad228811de1b5a68d1420b31a8c6ba9d868791a43ca344e859c2975da2fc25374d28d3869744d61a815a8b32749fbbd4d4ecb0afc40b0c4256653495d9d2ed34aae45d642104c4c86ba26ed32ba6d0f3358695d0509dd26d34a93527a4f50ead333a55d4e6a545dc59b0d2a624b1df5999ac34ea34c49ab443a9a7508f69c34d21d49ae9458f4a2858e9521e4851a284d34ad74bac1))
(b 200
(k 0x18a8721a6d165d2895b5484b4f0a951e612eb38190310359ae4cdb06d627c6e8b36ac0cb0cae7e32c4b88dccb4e1b5d09f658ddae94b62aa4728eb5f903598b5256a96588f196530c74b1b6f71aa425b6b33ac6d8c595b4f2e2ec31d2c9d8dbc5accf71b695bae7e1a75d1962e5a6bd8692b18c95bacbbd6dbe6f0b3799ba3958a2d462aa5961972b12ab5698c51ba4ad8abb15d2cba595b2c66656d3b58d33c279b045f692b56f8c510e34d735d86a4c5693d5a8aea1459a55724841a90342999868a10ef3e93ca4c256ab96596b2572f2568f172425364355b43b2d7a21c72a9c95b4c4d8cb096a70c6bb7293d22d67971b634e576b23b3f0b3ccc358a81)
(b 209
(k 0x5acb593f37ca4cbdd49a9751757992695deb543e949b490f2d735296284de55c39dac548f27540e958b7d197ab8a7daca7a3b57cc9c13822574ab934ad5b494fbac849c949206c10ea53cdebdbad34cc94f9a965103c129f355c9356088f1671b13a2b6cb8d95bab9bd7b0d)
(b 218
(k 0xc526ab516a2d4f25d583930c5549a454a74ae97723b1b3072bb0865cdeea6849ab165e5761e454a792fbbafcbacdcba8e53dc6c61c3fdea116612a665965f1a6c795dac2758e31d6a34c59cd4aea55820a37d2558b0d12bb0a4230d2a5f56a6667a18e851a69529a6664227b35de93fae94d27f5d4a8b0893c9b1e1a355c90f1ca2acf469a14b51864fe9a954357a1bc1b9fcb1a5c22cf643d2ec31662cd2e731665c90f399758de4cb08a91772b36cf669161436fa30eba9d21e2866e32eb30f6a78db958a81)
(k 0x5ae565aeef61152316ba5af0a18b5d9ec3c6191b2c72f9a96186935574c9cf6577318a8a8c78495315dd3c26ee18b0d8d886daeaf5b11b62a3a58d6a5a5633a75d2d263eba2bb91b18a69654ea3c2e95d43b2ef7ef508b912ac12c6b56f85d0c5b1cd44ed761b37)))))))⟩⟩⟩⟩,
⟨⟨⟨(b 107
(k 0x12736c9792791a120cf97c6d7ef7084c9de649cabd35c2504506177d1df6d267d52a2ad24e3be9e88e36a65f4609518de74e722f43b091b2063ad7e50d635b0ba2871b49bbc546374d25a5063731a2a6c38b5a094891a889071c29d944864b84a3ad8c0a269a87122246e14494d388f7182a12eafc22682b1a287133a3ad097b8cb70a843dd7ebd328b31435992314359e7792311d60e5c2a13ebd4848b0afe364544fec31bce8ad3ca31648af19a2bdef1ba18e492f9b8a1a86fb1b05d60c5662ff)
(b 187
(b 153
(k 0x32c77e247f89bb2ccebd5c23fc65cdd9f1b1b626ea64bc97b844edc2db9b8ab959aab85eb27)
(k 0x53def6327f1b262176c31535a36f0ab892fb08cf8d8db8aec4919279996d8d9050ba9b2c2f52c2bd20a225eaa1de84170f2f26e3060a675eb271317f8c15e8ff679931b182384c17ac8cfa33c414b1e77caa1b04708cf25f1582bac2cd3246c8db05be2059af54ae049b92f9892f29ea91ca5cd9e7269f05103ad957a7bd43850972a7f37938ad13f678e5d1cdc4b86fab58221d6f17f6372bd6462f5ad8e9ad1c24ff5e771d639dc2725ff5726e36e0a58dfecf8de345e99d9792f98870d6c7086db959f378d9591cb3736a2fca2f591d44588a39998157cc0df69e33c4bdff9b0a1c0ab35f1c2d797b67cdc9bd2e362cc6593fd6a263b45))
(b 211
(k 0x3dd970910965923392e77a899186710cb549e538bd6b60622f4a2b9c16f513217a515cef505ddf7a3d491e94ab91b236931c3237ad170abf19221d854c87160ac2ef0fa3bc83b3c67b6ce2195454c8df2be53d5ee136deb0b067c6e8a26f1b6948dec532344a497a351424bd7a7d1439ba5658cb1c1e474560cc45e88483973a84cacd)
(b 203
(k 0x51442dc26685fabc65c6db6f5112384ded068a4ad84859416789522e1c27da9846e35fe46e0a5dc4875aac88b0ca294197b855a45c73cbc659d6515b6e1b08335caeb1cac319654b9c858594ab85ea1512f1c2f5c096127f1b1cf054455a13381193c529211702f528253cb9a24e4d064761a2eb4d8945658cb38949568cf19f2f1d6cbb092310f1b236df141a2b2ccd7aa84ce9d53293f2c31b568db236eb2a646dff2f13f8bbd71a4bcf52562359)
(b 227
(b 127
(k 0x46c8d91b75b2c739455f9230e791c24849d62057a956690964b947b85e8e5acc8d8e18363af62adf12b638c98d91115ac12831b9388909944e14609757e24e932ee46e4e15150d5eb630491abca8c6e7ec74a8b385b8470959b88b3392812c55e324a2ac458afe36db)
(k 0x5047fc6c45c4abbdbec10e27f8af2c31b7284c6367f7096117a48e0acf7789393782b3c38833e6e71988cf5fb947b8a33fbbca2b84708c0b8662ff6089893122327cd93f22327136ef2b8c75fb855b2f0c1aa941188e120a32d532326e5691b3ecc6b23fca2c8ca2cb49392724a2f370fe51582182cf82cc449e6f559783102be511b848b357d66863fc7387d67b2c40abd17102564ca30d5a48cfae1b0b6c6899a49d5e3bcb0c148a8db82a8b6b608c133353103614147250345a0905729553fc4a9de2b32f4b64f0551482aaa255cf61678abd6449d44a1aa4ad957a1d14205fe15281de8cf4ad8636eb1ee21db63447789998b3c43b6e8a344db4d8ef2f467d2c6db2d5307))
(k 0xe724f3726f5520ea4eb4292656dd64a18e4b2c8a6b44a6b52a48e167117a33c9fa631b3be5e52498d14a1985167312460766225e2d65b662446d6646d972f2621448ac4d65d619f492a636e6e5268bad83a642bdd61b6a970931d69231b636c4bc5ac9991c249dd7712d7ad5669e414d8bfca5d15ad2623848ac4d6636ad246225890ba33d2a45b892f714e2e046168a49f02451891b1ef0714598909a4cbf5a614456636512aded257a4fc91955196711c2ad2e9572afed988cf4a916b2c122e30dca48dc250e8a3dcf3256aa60470dc49196bada8a0d6abbd1890711db2ef75a246cd18edf085e2d02e15e89fb84971c2b3157938b156d2791b942ec4493b06b2f5)))))),
(b 122
(b 152
(k 0x3645a94f73b3c4e65edb1ee33db6a712e1ddb653c6db654e29e3b4a5df65f254e46b8e525f6368cf541b0899c9436d6b3d506dea91aa6356a57df2a386ca9da5142fd98c7c9e8d70c72c6c16fcf6be2fdfa266bf7385acf497d05b6f5)
(k 0x62c7e8dcc32bc9a8a7b1896ad56627ad11ceb5358e750aa47b94fc489c8cb60ad5cf1f2aa54c8fd254f58dce354c59ac9ea85fa6644f666e309f34f6f2f86f5f8d553d8e6ad32429e8d91a26c9075ad8552484b52ce559555aabced8f8b515f5fbdc9ebb5ea27f212ce678c1539664c5864c46aa955f1f1da30642a918e556e2af8850b7552358219e8323e8d57ad4579297aafca4a7a306024e63e5bc9ea9c406821ae7a6906ba0bb6c6d397b6c7e8fda7a7e39c6f9cef52626ac5accebed35f8b51a6d1262e7639410b4d9ebe34edf3d15357cfdb71b))
(b 118
(b 152
(k 0x1250c8b0662a130c65d8a574a7b14628c5ae94fbacc47bc84294aeb152f3d50bf4315fad11c632447e8e1dd1f5f618c50a1529752a64962b248f895142c5bab65fa28c31492c968abc679a232dce27b372764c492c57e8c31dc619fc4b5ea4eec34727adfaf864bdcafa6467b449b8c592b9e9e4c461ce462d0646bf1be27af5648c91431f0a1193879ebd58623ec9689472ab3748462cc4aece5cec709bb1e4a18b25618e318e4dc2e47ceea5484b18c771cf44b89ce04eec5648c71ea51d8a65e6e4f65b5f48d7edb)
(k 0xa510f2d17e15f6f4b98ec318acf1963dccb94862d65c62bea17a8d3252c10f64dd86e3272316823166af50e352b2d7e32c608d3c4ca4e3678a5192c50c564867b8862b6582cb2ae576eaf73b5b723094bd64623f376385d662e717f29678628f59eb25b71b))
(b 130
(b 112
(k 0xc523e47d82b5106598c347b4c8f98a21d6a23c506c6a769d9c648c9629978f8c523eb5b3cfc6a89ebc56a2c72f30ec1117290c5c0d75922b7072535f10e5c6273f5599d5844bdfc27b1c55632506c72f1923164e70741d6cfcb1aba17f8394d7d8611ed32c211ed34bdbc61b1c629415a8c30834bd8da72f15e4d56a1dc4babc94a1d933f67cdc4d9831935b2bb47cf8bf2b69729efe4dca9ca4aa96918b5d64cf6be51cbace453941a3d8e5e32acf13db1d049b95d988cf9e96318afda0b26df0f26a2d6822a6c31572fb69a0ad44db4d661ab39192183616ad06ea35494b246aad60232cb52822bc53a2d935d175a0abb396299526b4115e252c53d89bd750e4a586c9182574d3dde6e7aaae7f23)
(k 0x3549c98b2f9773a763438a12c232d86c5149cac7c55672d354ee64d4f19b95532e3559a58eab8d2fb75a7b9ca09a616b61272f52ba4c6673734dce28447b4dbe51c9ad3cb7aef572ae556332f2ba62ce497bb499935a788da9b7d9f231566645569e59467d766f2518a33c5d542638c55fece9e695530c150b16bb3116a33ebb397393d27253da2afc7dbf0f))
(k 0x16729e5fc50941b39679ed3da661cac6a8ed6389f2fcb1959a7b3da72327a554b5539675fc3c9e91fa49352d73d0ed97d06e63149eb4d1f0a9738c6d263f2f678e714ebf1739eb1e365844e5cec5272d326a3f4a0b0d7ef591850b9c73b1c76aa49d9419593d143290c9b7a5741538a0cac57d2ec35fbd61ed715e4f57fb38c5282d36b8a4b4cc1ade1a77f67dcc4b96f67d9e564f4af8b354d8432d929c96fa38cba0b161e4b49594761a5c5987b538d323ecb25a976788fb3d0e324c895d928c99ea5d876f18a598cf8f8ed61b1c9692d558ed698f161d7e6e2aec5167372ead30b35a98a9a8c59c95b2bac39bb2c55d66baa3257662ed9191f26f232de1979b9bb0c9ecb67edb))))⟩,
⟨(b 172
(b 106
(k 0xd50ae9727af10d58dcdc6a8c92866d998db78a7c5555a5662e315e22ec2bf1c31526a998b9ecddf6c32660617798789ebe862c49e9352895f4bccc9ebc6fe22733b3b5c3b7165be7a4cc8d873998ff5e534769dc6ae54c5cf6ce33499ae4a30e6bf1e2c3bf96719b3319af14fbac508cd568cd3291725624d873d1874d4a899768b10c32b2569915ae714266b0daa22c7e8dc6acac56c5c73b0d8acf)
(b 122
(k 0x2a4619395b91b5f85b1175ba5c4aa3410b4126849226852cafea21f2cf226bfb189eadc97236bf7185fc4c58a2c678d551b0d42cd12e3357e335aef519e5af5e17eee1af49b3487ddce64cccf19ef961b1c4f59a5bc35dd43571751283634b963141429ad7edb)
(k 0x44c68a4c6489f9b8d14acaf5bd0c52941a5c3c66849d06d7172ce22e2e45c2862f7b49b3c2262e2edde5fcef286bba58bfcd4a8c6c6d8d55784bb36cf4189b5ccf913579619588d4f8b7266d1266d5878cd2577b2e64aecf136b9732ce26ba1b18a9dcca4d9e577b67a8c648b7116a52eaed6d8c54e450ab59a325aa38c5095e142d7a6aecac8a1d649d2e6afca959afb34fd9997b13eaf0dec72f6bb13345dcc6397b5dcddf63e4db788e33f49eb1ca6aed9ec3)))
(b 165
(k 0xcd2d60a39c92bb5b1ebe0f2a3a388f3ada639c69b146db243bd46d5aea5ca9a8e54cadb6eba286d128616edba3a8c35546287c175b1c325b6bbb5a94688f518753578d119ac316e6e587475d94326a3ac9eb0e875f2b67595f61d1d8e50ca1b55de15ec95ac559471db43afb0db62a653ebf3d2a6d569bec4496b5d8b5b1d164d418a9171d4da628f2b77b3c66975649b65acc5cf5c6334b5b25ea30c68bcc30d4ae31864f4bad4c5bd7d9257df2c59c8df0c961cf53787b94ad858656d71aec5bae7a2eb4f9895b1a7619b836d0a4f5eac914777877a8efad5157371be5d8b1698beb5546d706b519beb71b62254f639591b73d66bae871b)
(b 173
(k 0xd32b6db1a6551357d9476db24ba9758db34ba951a68d3629991cb0f334728737d96b9cb16b260cef1d71b9e8cd26aef6aa4c326b23958e77861b4c698d32bb4d7e8d3a18aea666ac91863f55acd7d93d759411a6cd156ef12e5f59a51ddf676aa842ddfa5d461bec51eead5a18fb13e50dded5a68c52cb132274d51e72af1b630c56b4eea51cbab6df62eac72ec8d8baaae82dba18db878bb356c71ca7398d68dec75c4c3458e5f5a74307955b6e9aed)
(b 175
(k 0x7ca4c31ae349d35923ec7d96b2bea372a4c7dabd8b232a652c3e673535d95d2d65adaa355d69712a48daa4e6a6cf698d51ab411c6cf778ef10a6a98b416d8c536c5acb5b1592f5272272c962b8dcb17)
(b 168
(k 0xc559469d874759ca196b3545dc3d4219ab718adb16b778b2ce5a6d58b8b70fb611861ab99508db62d0ddb412c25f466c3ca0b6ebe56c36eb76119a71d0e36574bdce4ad95d5195b8dd0e8f3d)
(k 0xdb287410eda68c36a8d51b73d7d9171873d71c64ba98b32f4b5668643ca1b4e2e286ca9611a759347171b9e8bab2446f0e5d5a6eb1751daaf63b5457856d669a50e7ae38cccc6993d2ab4d7194d798c70e357d345d6a73d1aa3f462b4eb22ee8f1799ce4a688f354acb8e6621ecd142d50c7296ef6a8d5146cd22ed345d0c3ed4d64867b4c5b592e562bf457961728afa38e5879476ab0c3dc4c628d5ba8d52eac58b8b111375315dadba0877d44a68e3b596b23cbab34a68a561b8c699cac5aca4cb3871b2472b16b23bca5c4e9a112cd18a30dc7592badbaf8a32b6c32eb131c6506eb4ba3abc3bdaa56db61c6e52b6dbac8832b6c3a3c5e7323)))))),
⟨(b 85
(k 0x1749aa9253672b51498d939639e4c88b33c862cec63d356a3310261876b0c2eb2d1a36c909679ee5cca2937d0f33d35b4d5a97c706f24e4f25e51a293e15acfc5f74a2d45f75b799a8aeafe425e69a2d67a31488ad46383cc458ba5a4a846595f628cba789d0a161b1c4e97ecb186277a53db16661b4b526a951024d484a04f2c5598beb144a93b62cd44ad362355)
(b 73
(k 0xd516a952f4b293bc48a10df7db093729b3fb48951429fd744ad36f25f49fd745ed36472930aa694f169c2cceaa40d3b3225fed33faec84b4969408c5886aceab89aecf4aa8452be816d94d1a6adb38db12b6718b7921a4eeae5366f5d5990d195aad749bd3666123c8d749594ce4d69a1aa955d294d6a5d1ae94d2ba574be46e1b8b2bae718a4ac88b6c59c25a635b119d911a6d57121e4628c5999adaed567234c9f2fca68cb6995b0921a9f862aceaadb2ba34ec69fc6ef335)
(b 61
(b 185
(k 0x35459b4c908c34a98a34dab791666356a30c1aacd8e2d73b698a6c4462d75b629a952fa852fac5bc8b51899e966d3b3a04698d30d54be046625c3dad4629a4d5508976fa4c34884a5461a356653462cd6665344a94d5af2623552ba9a8db1a15ab1622e7)
(k 0x61a5449933c293f30ac0881b4cceaa55c34dc72b4eca6ba33faec84b487d31b4d3696534270527694a94d1925f2cea10c39bcccbc96b64cec57ef20c5933faeca44a96730a81bc8b3c366631652247a729b372aa10ab3e1a1cc59a59ba524dd676316625e7ed5aece432566438da36cc4e47a25a443b146df45033d31a9e864c369a48c37dcf7d166237ade6b26ba55cb1d3cd2ccc4af1a60d8b1113759869307c74bd76aa4f4226cb4f23723193293175d0b3f495f99869a56bb55c08d6d7484963aed567232464c6c4793f5f8c38495d8db1c8d86f84b4c574669f8b3aab6ef335))
(b 49
(k 0x36caa90f9e9394abbc1dd8e2adb73b2ced32746a8a14294d6389c9819acdda64e8c30ad9b8cf4d17a24daa32d92ef0c4cd66e4d656d316769a429d4bd746394d2cf494b9611922ceaeaf95d69e04d093f9bd366a2d34d1a72b1894bd9e7b4f1760bdded5d2e55cb4c255f3390f15709272b52aa3132118b1e766654d2575d1c7394e9671673726a4e52f2b1670969ccc205a62fa81c592b2ba2fed32fe246dda59231c69df4598bee2fa2b50da57702c99ac6caa985167ae81ad6a93bee869228418949f0ad49bb164fecf691a755a6c44255422545edf4cc8db1bf8932da469a86ce1445f6c2a191935085ae97ca695f3d3a126f89ae8c4a166b8126e2157a4ccae97a5fc4da49ece59329)
(k 0x1147d17a812ce444be0e722952ba2eefa1bf67b489724232a56aa2ec4a484cf532d3649b44b8951c8a72ec5e8cb40a5efa2cf293333db484367a34e725e66a972766067a5766a4f4be9964a142c894904ca4ec99c84c2ce5929d10daaa7a4ee6a25e9e0975990e661270d5249ecd63653622b50c9359564a4fe23440a6c6aa7c94a5421592b35d81ea6d8e23d111025f10a216364d6224cc19ca4da9b10d46acda61f44ac24a48c99ac6c2e93542893408353e8d34aacc6298d4aaca2069b115a8b511a434f73318e23567211922bac92fca53a31))))),
(b 112
(k 0x21f2d24e46ef6296eb1925a51d37938d98dd748cd5c5a9272ec98df58a2dc5bdbde72b242576b64ac4b6236f25a75e575d879532375d988d711e8726ec713159c0e4e206d30d35a8c481aa6328525649e7e4fe063549f9675d919451b27d2068f1d6b346885162b51661f4b3b3b5536214326263261a4646bdbe42ad295522d454b656e14eeb2dd8aaf13a31d4a11aa55f91927e295173721a1f4479c54a21b0342aa592325b216277058c366ef15a8f16998acb1a64fd312ea3eec6326de2de7f378d91b28b370c59acfe5255c619378d8a91935d87dbc54bbc9bcfe4e27ec928a26ebaa504d68a25ebaf34d8b369b54be98537ad50a5cedf68ab50f36ab1646f7)
(b 114
(k 0x25c4bb3cd917e1af1b1e70f3fd149f8afcf54e46d7e43c8792b93dbd9e43c5ecac30d07276393d26abec444f61e9f93d5fca6062b2bf17f7d135ac959d68cf1aabfbe9c647371ee2435927a854a8850fa955e8cf12a4ff0e2544ac66ceef43c87cdc3dd2a43d7b2321e4d437aec4aa157b2b798b31de4ac42c869231256214ea5adaa43e7abd161b288526f59ae96f90a7a956c92b26b3715e5f57b6721e8ccf4a2a3232636f75a97d07352d64becf48dbdd7eb724648d8e4dc8cd3c4d6632317b2b5b89ad3c9a872d4de72327a2dd7b2b678b153cafc8c98cdc5e931bb8955fcae06d3)
(b 118
(k 0x10d2232d17330d53190cf9490d9792fa39471f34596bbc9b8c38c8b3cb642fb28e15e8357d8608564cb5e70f26e215475a8d74bcd08ebacb1c2bb377c92f6bade2652c9eb4ca7adc4f65ed7868c917e34e62cf25eeb0b39b8f9a7adc628979bd7ed79ac6c6c96a2858651c30ad657552c73bca28d7ac8a2b5d52bf898ced14566635d30e2f706f919e33da635d7ec59a97d0d36789519e5d5935d50d64638b3878d367af5e723)
(b 111
(k 0x11313f898a995adc08537aa6570f08e0958ccf62234c54abc4a632b75089eaa5670313630e7a29eeb2cf3f579470fb672534b2ceb3126484faa93a251c2aaec55a5d3620d5ebd5b893a6c2f53669a9c9f89e9f44dd2e1eb71362ed522570f5babe064645ec8d2b63bcc598b3cac59c8c7c8c76a8712476b0dea15ed853648c9fbe4d512eb5a28b3242484634916f1c8bb49841c0c2eecf2b3cd5e952325f65251c89abe460fb671122ecfaf395af56e49c57c4c79cac93cf4ba92bae92b9ea5552ef)
(k 0x5145d8cf499eef312633e4ea1129cba8abf121137354f8f31e693246f74a89b12a12ea13e90f28b230df2b4dbcd7ab7166578bf508a11f361978b57b92b26af921ebf296f3628c312794cd493854a865e49c63a84be8c593cbd9f2b0f13b8a10a15acbd7e3145aa858e2fc8cad56f1b23226c93cf4bb96793a56937993112a7f094dde3224e4e9f0d59489393afc0e7a593cad430369bac9e93d9782de7ad3142978b79e9be562a47c8a128a1cd8a455fc6e26584a91275f92795a22d3818c52bc4359ef91427d92f2ce3165f2b67b4c9f8fb17da5c6c8dcae1abf788bd27a13b5d2fa286ba5ee1b6f93893c34515732b7caa457addded7)))))⟩⟩⟩,
⟨⟨(b 118
(k 0x52431647392aa909259690d0f791d76721db2fa4e54ad9379693715b10e799eb261e4dc66b74918772a9c6c94f8588815ab149e93d8786b97afdd62fc968bf8793d849dc324f217e9762bdc5546fcf56aed619353b4758a51f4518c93bb161f3d13d64cbdaf5f1c62fdce55c2a54abf66877246cb3ac9ebb432e6ae75a8a92465fbdc9bb2d934d17e212c9638c98a8c99692d0f787a1c5a95b84b1d86324c7064aee7b156bcec31d922366e2fdd649451cf5ae4d6471b)
(b 160
(k 0x5bca38c99daac6493b15dbf9bb3d7bc3c9493f2af8327ef79ac8c334c99e8b31933b65b5c2967a51ca396717ed79ee7d0e17f49292ed0efb3cf656eb)
(b 167
(k 0x584626b6426b33d18a4e46ed9cb4b261225dda2770f1932331a4169b091325cbb4db852cea698a3149fda5da55cb2cfc27709adcf7328127e666ca326b232cc59c8b0e650518ac99e8ed18982f569aa921231cadb0cef2d631dee77c3cb496b0bbead16c984c0e76246ec8a52f903b5c26720d55298164bde6e3ac20ad518ac981c24a699112369afbb461b2e7e5a4c89a364d64b388797c42c2593899ed7440d6232c9ec2586212c31096a8eb629bef22b321162c51eed5918d2cbdae1dc31646f727240c4b6f28730ebb092133d3322069b10a8dae87b62d659335)
(b 153
(k 0x3b49690f2bb2d5568f2516a4ecaac261e16ac37392f14b5d25ec5162ed758ef3b5ae6ad246b88ec8cb38ab76bae7e2d65f4d23a536aa6b94996cd537)
(b 90
(k 0x558b7031daeb0ef65b5c459491af3d4293d76d8c96a6c55492b9c9fd9e064fc3b60b036bcec969099e9099a8d740e7e2948527ef727aedb18a393b03212436072d4d8dd2ce5bc6e9ab67849db030ab81b5e7643d052129726f3f0a555aab0361d7484837bde7e3ae5e1e49aa5e8511d9fbdec64bc96935848d597c0c9792542b5d3635452855b56130319a3350a65b5e7649497c0c1ae7ef7206cb0c52073b20b4d17e7918c258779)
(k 0x23a32c2ad97ad9c8c52b3c19eaa49e8ef65a5e84d24b1895e367222c64d7e7a3cc6bc0e772511a17e87568d7588e726e3ae7ef71d73d186ed5c843b9c69946215e6d70813b865c161243c58c8deec3628f724630e13392ae426fb350794e87962c95aa21c4d88765c0c65869a8c45cb53632d3d61c249a98658e1e3166e173239fbdd921843265a40e762d33f4ed87092ce9dbdca39691dec99fd64a68ab778a30a364c0c206c99fcb432d56aab0e13392be69e8e1d6f30bbafc0e72324afa766e30c64c0e772518649432aa42a57f550f2c9ca9691ae2b5165ae762b5dec9accf54b5d)))))),
⟨(b 172
(b 112
(k 0x8dd7c536be9b29a8dad4ac94d23355549799a955a4853457d46bed327eeb8d8a8cd460cfca8d3652ad11bac95540863d7e1653552a51191533faf93f9488127ea91a70baaa62554c696d1878dafcfe92d9)
(b 116
(k 0x2a47198757cbccd475cad829526a2cd8246d764d44ad4d5e232af2db1b538af2a29595b54a494b1935fa891b2a2af538d72c74d1933f819531334fddc9fc6e6a545491af5595ab44d8b36391b236b36a91b658cb38eb367898cd459a5582b5)
(k 0x1739fb546ad7c56bac8cb4cb98cd578d5658acd443252f2b131c585157a64a694b98bf414dc4d8c3bd469e4adb2a769949364d3638af2aa7d18efd236a74adaf091862cca8b1daa23cb5dcd5f4adae263091822b6aa9f1aa5993594d44524aaab59b2b69c0c5a9654a99b9a931544a8d24d32922856a52587877c929175a7d64b3d346b869d9e57494c6e63f459ad41771230e9aeb19a3e84acbaa14ab045292b4ab8eaa544b6aa2a914f4c8b5b6a546098198d243052a38d9238dae6c44ae358198cd696cf)))
(b 167
(k 0x2b46dbb22768f0c2db56b8454eba4ec98d4c6fee619ad78ecfc9ad3caed0d96364a8cc535173aed0eb24fc5693526b3f6aafdee504a8cc43ecd49f92656c43cfdae4d662ad70c6c8d93f1821bf3f56b5dc32b26624cd9146cdac8a112b50b5c2e887b99269893f2bf3b6bab5c303)
(b 182
(k 0xc11964d46d95165a9c355ef3f5f95f17799b2cc3919b9893afa835963c6ca793f6dcac608db34d75578d326ac136eb303)
(b 187
(k 0x2a4539336995f19acf7195d29f332773f658c72624c569d6a5499882b1e5a989672d2c79fd74b4d25aa574a0dbc98d1c56aff2d0815a896d754b3f6dc24505b622e662b4b4ad5511971d2d75f182db9fb849f8aeb1e5a5a6764cd5e2bb3b7094725ad3758b4aab09277310ad52cfc5fcb5b7030ee36ef65ecb4db51d213519d8aed4531998eb2f36d53c2b58e425b6152ad65c767f1b)
(k 0x13514b1d1961e73b6795f6b94f13bafa5da7092622775f848bb32e7edb182545352d33b1356acce361665db546db067ee126631e6232e7e25465c4d3526333236408b35a9961271b6a9316786dcc5833f708e129e3350234c69b36ab354b432e366dcfe1234c9fb84af8193315f698998b90396c24a78d32be07471ee708c163867c5c40e12c16dcfc639514c9798e91729e36e2f7914fa0e2e7e544387173f1c2545325a5fb4f98c6eeaeb))))),
(b 185
(k 0x157306cb1df4b14b778e12bebf2d3672cedb51df659cf4b84708e1c1d446bda42ded74b8dcec6d8db15ee15994b21b170b766bdc6b8ad718796a8a973b86362146baa4e3117236cb6b93b70b144ab54c77d8e11f6666cf6d2d39518b8da7cfcb39c237d4a56c7f9de37e9f6715a2fd8a54b86372b)
(b 187
(k 0x6ddd494b24668e7c8a9652ca50da59ef29691b828e10e1d08efb3cfd2db4b549d8ef3ae7ecd4aeb4c4a5a46e7e196cdd891b2c4c9c6866b94bc92319b798d9b97dcfeeb851ee39dc246dde55df6818db1decd1ded5102165aa27d9236dcecb1ce16faf6d8db7dbdcbc9514e932255222a5ce0db7564b867e354db1b6a927e226eacd52e5b71)
(b 191
(k 0x52c72d5ca5d1cb3c0c548b11646baa4e1a55ba60dc652ca8dc470aa58afb0db628a91decd75864b858e51c54b9c6db14549c6285ae315b6b11eec77d8e117570c4c6e8df66bbc336af3b0c970bde9f3f4ac70dba685c6624ba9c3c4b148196774b375a1c36713fba9756293b20ed5a853f12ec50e9a9dd75e772469586bd9dd2a32ea5a6ce314afdd5d240e8f833d25d7125d507d0d5f0a5d46119a810da2b4cd24e846e9621b59a3340c9658b89cc97527ebab5cc497f829672f2e9baeb45f93b2bda16b8e7276d72eae19fe655333)
(k 0x9fe74a5881d0e64be89512a6f50addf494bc4e144892928ea5b38e97b9752eb33708ca9d9bacccbfe44b6894e0f1a2b473f472abacfc9d8af266e16b8f7267671c39132b75bb9672f39131b9d196326cf953161d72b759ff055233470b8c588cd30ee4c18e70dadd0e19db5c62ac6ee1c38d2f2b6b147b8bf58b767e2cf3310399e4cb6cfd9aa9cc8cd0db598dd7d8fb09742adc6aafc64b86373f1ee5dcc6d5dc2316e1634cedb67f8325650d6b5b4b5e747be367f6719a6c48de74a1e367f4b169c799662c6dacc4b57e6286dafdbafb33a5deff1b18f296cd7791b7b8ef13dc34f9fdd6e351))))⟩⟩,
⟨(b 105
(k 0x15b330ba15aaf1c3530e18fc6e7e13aaf9de54d6df49d8da4e9751c254e0b3f19633def3bca94f54d132ea336274320643def3bbeda44c8310b37099918da53b4520640c46b84386f296d2c70cde4e19b378992b40e76274ba975a59059fde65f65)
(b 85
(k 0x564678db126d7aca6c7795e083ad2839514197d94748b342d659e17e856bac4429a1ba951cab24cc903618af1872f1d22fd5e25e7b65b5c26ea240d66d35895d16747963c4885b6d04ca94142d45929d24615f07648eb1eec369897d459532a62c50eb6da32ec3410c77589d3435d283a5237953ad65aead)
(b 195
(k 0x4dd5329ea588cb854f9bc9cd69ad5688cb553b1b0da35c2cb253b3b28a31e6e52c60cdf5a33c74ac50a1c31938c40da63a5aeb14e9371c235fe6850fe265a69d1a634d86236d36b8a9c9dc26d56d64386362c71b1c713648f71af451d34341c50ef3132963bdef3b6adf49ba7635e26608cf18f53162e9529432ee59e6f2725a9bc4cb38f7b4cedab65)
(b 65
(k 0x1511af9523e4b5d2cd25e5d42ad0431c63652ce4bdae1d2d765a75622146b8cb4ed0459daf955699517e21472b2ece5065e7ba759246c1de8d75d4d372ca23775a1975a09511df4197ba59b99)
(k 0x27f512363a6d37d1679ba77651222c55e236d7508cf1d2c942b34c4839b4aa254cbecdcbeceeb258470d443867f95126237456b91b2334570d655a2d31b153a8e2489d94be8618996593b84a28e917ee1166cfb39332365a7173751477ced26f76a852afc87bac8399acf24687923162d7748a56798e34c9192363a1ed720e66b3c6ba0e334a0b5e36e950d6453d0f18ee921ea1bbdaa24c5894f49b344dc9fc3e36586762cddea567bdc19b8b748e916750a4c336ea3a6ca3a6b2a56783dd6233ddf4109d748cf77d95aa1df412a2256b1a0ba45e6e7456bcbc5154169815186751a67110e3ab0469a655a166692b499282c16ab87326d))))),
⟨(b 142
(k 0x14f19f2b2832324619f7793a5703073d3e36506477d2ae36c5fe969b878db9f860a365653e3650479d6459df45e8f3acb8c76a066759ed391d4ca78d381887b7d13958db11bdb1b7411caa7b3e362b4a0d9c6dbb4d6bdcbf9ed55d8233c679ff3b5991cdc4c9410a0bb75bd956953045a0c8c33e6f1b6093719ea0c6dab4523232d324b5c600db12837517ae36485ecac53c6d5a21f2d1435325b1314ea7c6daae9)
(b 152
(k 0xe11959391b10342c9fb2c115e61a36e32d68c871b84f32f630f4f034ac6d8d577bf64e2a2ef2a2eb8da6c30dfa4667639470b0c6194f7ebdcb297160b7c40dc33b938df038b9e76e112e3f6eef78dcdcba8d5a98ad15aa52567bb568239470daca8b7c65bde36e91825edb62f450b04db182cf2cad98188519e5952ac132ad5799ce5d457b554336c70b9e3705)
(k 0x4ac67c0c918af81b4c2cdc27f863c8dd3132fa385b634e563fe271b22a34cb3d0465cb62628467a83952822559e39e9e30e078b2ce3060705939510e767d3c7e94f8993fa0bfe362de36e0b2715913f2769c5459e4f2b1fe60f5e3f6323fc57d4cb3cad9f1bb5baca08cb7ea163bc8d1c2718cb166e16dcdc355b626e65612d579c164e504758ff9d9bf7b20ae715a19eff759776abf4a099571cae37570beb4cef4ee2a356164fc699957f8d3778ff6a92d75850a95d230db715899091d30b2e232efa768e984b1c858c11decb36fb68d2fa5f4dfd658ea9c644258e9d975ac8c72e6a72e6efa9d5c748e98a8a9ab46aba5de1fe32dd3751ff0963d063743))),
(b 95
(k 0x13d127cea870714249e0e335fe3dc638f7a1a7cab1ee112b5668cd9abfd7e4fc9fa8c69afd6f1b26a5d59a3cc5097d8dbfd8e4fd6e1779abfd7e93c54518a6c7453afd8e4d45395186a2f1b66837cad0d69986e90a7668c7998a8d36522ed3b958bf968a731e4f0f22e9c93b11b59d0e5241c5f96b3093b5dade5627ab5968a1cf49ecb48d943be9438ac5e6a5d4b3cb49592bce8cdb3c3e4eef37a2a2f74a9591eea1a29512cfbd267a516783d146f5961caa1d290f20ebf3be8a54466c7599baa96fa3dc61c9c14335ac8af618a108af3609a6952ea395962fda685ae873095a88e71b18ec48c8b1e3b2704dd8ea18e8438b14fb1de6163455abde9a20e09f50c75eec70c372c9ddb23)
(k 0x14ac718ec31055b9051b71d4552b095cec9d2363852c9d86b118e20442ac48da95b614ab312b93bb46dafc2d57e2d5decb7593d1b70510a485eef332c1666e9e996bf11a28cbf429354ab4d6e25c8792776b1c659dadb61ae4558bf63857a95358a93f16ab11759b881cca95b62d4baabc5ac5c5293d2e48a2956a2bdb6bf27a4d4b3a8637151028e91b9a93d959b727758cb1972b26ae92770f24f2361b342fc4aa96364f49ec1cbf236af0a18a966ef16a0b55f9d5262d52b52b1dd65649e93d63c3d862347b87d1eeb518d245f91b3529a4351257479abc79c5dde5356a95a556ec1))⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker1 : (((((ClosedState 279 (0x80000060800202000800000000000000000000000000, 0x40000000000000000000000000000800080c0900000000080000000000000000000000) ∧
ClosedState 279 (0x2000000060800202000000000000000000000000000000, 0x40000000000000000000000000b09800000c0100000000000000000000000000000000)) ∧
(ClosedState 279 (0x60c00200000080000000000000000000000000, 0x40000000000000000000000000000000020c2182000000000000000000000000000000) ∧
(ClosedState 279 (0x60800280100000000000000000000000000000, 0x40000000000000000002000021004210022c2142000000000000000000000000000000) ∧
ClosedState 279 (0x2000000060800280004000000000000000000000000000, 0x40000000000000000000000000000000020c2102000020800000000000000000000000)))) ∧
((ClosedState 279 (0x20060800280000000000000000000000000000000, 0x40000000000000000000000020804800020c2102000000000000000000000000000000) ∧
ClosedState 279 (0x62800200100002000000000000000000000000, 0x40000000000000000000000000000000000c0102000000080000000000000000000000)) ∧
(ClosedState 279 (0x62800200100008000000000000000000000000, 0x40000000000000000000000000000000000c0102000802080000000000000000000000) ∧
(ClosedState 279 (0x800060800202000000000000000000000000000000, 0x40000000000000000000000000800800080c0108000800000000000000000000000000) ∧
ClosedState 279 (0x100000060800280000000000000000000000000000000, 0x40000000000000000000000020004210022c2142000000000000000000000000000000))))) ∧
(((ClosedState 279 (0x62800200100000080000000000000000000000, 0x40000000000000000000000000000100000c0102000000000000000000000000000000) ∧
ClosedState 279 (0x60a00280000000000000000000000000000000, 0x40000000000000000000000020004210020c2142000000000000000000000000000000)) ∧
(ClosedState 279 (0x2010000060800202000000000000000000000000000000, 0x40000000000000000000000000a09800000c0100000000000000000000000000000000) ∧
(ClosedState 279 (0x60802200000000000000000000000000000000, 0x40000000000000000000000001004210020c0142008400000000000000000000000000) ∧
ClosedState 279 (0x62800240000000000000000000000000000000, 0x40000000000000000000000000000010000c0102100000000000000000000000000000)))) ∧
((ClosedState 279 (0x62800200000400000000000000000000000000, 0x40000000000000000000000001004010000c0942108000000000000000000000000000) ∧
ClosedState 279 (0x60c00200000000002000000000000000000000, 0x40000000000000000000000000000800020c2182000082080000000000000000000000)) ∧
(ClosedState 279 (0x2000000060800280100000000000000000000000000000, 0x40000000000000000000000000004000020c2102004000000000000000000000000000) ∧
(ClosedState 279 (0x60800280000000000000000000000000000000, 0x40000000000000000000000021004210022c2142100000000000000000000000000000) ∧
ClosedState 279 (0x8060800202000000000000000000000000000000, 0x400000000000000000000000a0a08800000c0100000000000000000000000000000000)))))) ∧
((((ClosedState 279 (0x80060800203000000000000000000000000000000, 0x40000000000000000000000000000000000c0100000000000000000000000000000000) ∧
ClosedState 279 (0x800060800202000800000000000000000000000000, 0x40000000000000000000000000800800080c0108000000000000000000000000000000)) ∧
(ClosedState 279 (0x2000000060800280020000000000000000000000000000, 0x40000000000000000000000000000000020c2102104000000000000000000000000000) ∧
(ClosedState 279 (0xc0060800202000000000000000000000000000000, 0x40000000000000000000000000000000000c0101000000000000000000000000000000) ∧
ClosedState 279 (0x2000000060800280010000000000000000000000000000, 0x40000000000000000000000000000000020c2102164800000000000000000000000000)))) ∧
((ClosedState 279 (0x2000100060800202000000000000000000000000000000, 0x40000000000000000000000000a08800000c0100000000000000000000000000000000) ∧
ClosedState 279 (0x60c00200000000000000000000000000000000, 0x40000000000000000000000000000800020c2182000082082000000000000000000000)) ∧
(ClosedState 279 (0x80020060800280000000000000000000000000000000, 0x40000000000000000000000020004000020c2102000000000000000000000000000000) ∧
(ClosedState 279 (0x60802200000400000000000000000000000000, 0x40000000000000000000000001004210020c0142008000000000000000000000000000) ∧
ClosedState 279 (0x80000068800202000000000000000000000000000000, 0x40000000000000000000000000000800000c0100000000000000000000000000000000))))) ∧
(((ClosedState 279 (0x400060800280100002000000000000000000000000, 0x40000000000000000000000020000000020c2102000000000000000000000000000000) ∧
ClosedState 279 (0x80060800282000000000000000000000000000000, 0x40000000000000000000000000000400000c0101000000000000000000000000000000)) ∧
(ClosedState 279 (0x400060800290000000000000000000000000000000, 0x40000000000000000000000020000000020c2102110000000000000000000000000000) ∧
(ClosedState 279 (0x80020000060800202000000000000000000000000000000, 0x40000000000000000000000000808800000c0100000000000000000000000000000000) ∧
ClosedState 279 (0x2000000060800280004000800000000000000000000000, 0x40000000000000000000000000000000020c2102000000000000000000000000000000)))) ∧
((ClosedState 279 (0x80060802200008000000000000000000000000000, 0x40000000000000000000000000000000020c0102000000000000000000000000000000) ∧
ClosedState 279 (0x10062800200100000080000000000000000000000, 0x40000000000000000000000000000000000c0102000000000000000000000000000000)) ∧
(ClosedState 279 (0x80060c00200000000002000000000000000000000, 0x40000000000000000000000000000000020c2182000082080000000000000000000000) ∧
(ClosedState 279 (0x200000000000060800280100000000000000000000000000000, 0x40000000000000000000000021004210022c2142000000000000000000000000000000) ∧
ClosedState 279 (0x80000060800a02000000000000000000000000000000, 0x40000000000000000000000000000800080c0100000000000000000000000000000000))))))) :=
⟨⟨⟨⟨⟨(b 235
(b 183
(k 0x13f2bb8127e35e924743bd36d72373175daca08ef918e735d2323634e47314ff0646e970733224733c085d2fb99a0973247632576598cbcb9874a853714f84d7f034d23646dde05d5fc6f3a5049fc6c69c5c48c75ae4dd2b1131d7392f23a2fe6f1b212a6d748ed3c74d064761)
(b 195
(b 127
(k 0x624c492358448de47b4d0d2b129e42ef242ec242c726978909125aa1a6de652553124498917e1c28744de4f25ac848d7a5e25626d24653c96d2c36cdf124b4a7a364265a91dfef24fcc1c54708b384c9ec295)
(k 0x2a71d48d3112b98895cc53646dfeeb282a58d3a98cf52e6e35cc1cb4b1d6c8dd3c95cc5d30731634d6246ca5bbc54c77d3da67966ec91ef2322ad7c48e124e7924e49e2b4b2173fbc8f752ca5d3ca5cfc6787bb3f533798ca4ce8eee34bfcdca99c7524c493d3ca785092d1c24748dfc84b2f1619f27a9b4c1c90b389092175f142f72aba48da2affbc88eb84a9d2c67cdc3a52249ea64266e71c48d32a631e4e49ce3e5c0d3495a2a2463a53ca7a6e4e3a475c544ac6ca6c25374994727ee1127a6c25ae424718752e693a87061e74d7b92784b4c7094f7ba12e99188ad34a6c2434e9b372560eb4d93a6dcf61))
(b 87
(k 0x18b252e92d66243b492524b44be8271b1941b58f3282550e245b790714953f172f28329748b1cbdff792a6b9899ca531a6985a09d50da257294895325b4b3634f38b4cffbcc4446f1209440d09a59299f9dca5bcef2264978a59de3655a4e345592f12aa64469641cb6cbe925fc3fe3691dac8d93391cbcc595ba088da6e9729bce64d7929b1a663ccbd839bcd8e824cc8bcfc9991b9fdcc216d338d0495cdf3361)
(b 75
(k 0x14925f812a6605c653c67d4e5f7925e54d3620f3374db488a9a01997de4bc8cf74d2caffb702624a7de40c989a6979a4e3457857945a62bdd38122ed4b2a82094bc941c5981a9b4c67bfc57ba6d629e53cee7562228449ec61df4fa091ba5e2c22dbf4b79147968e9a7927a9896de6ca54ce2bfcb2ba6db819797914bbce347b869c0c57ba4e2bbe5f81a69c4b696d228e72466c69e4fe236d0c191d37023047396324f6bc0f7692247811d246dc28492357dac5e9237b89f9ddc2636137f1339196396cbef2f51e61be5699891d3c97891bcd06c64ad3f093167238aa7f6b1e6b793719f27b1a7f4f15e51d6626c67abdc69fccf0361)
(k 0x3fc66bd43fd9b2f27e54e22e296320f4f24e66d4d9e425e6910b252c2a93f67de5224c46a662554c93f2478144d34368bf1ce594c92f44d241e4be93f9bca495c9c70c56623fcc119a7915f9493125f4f19f4b698afcbdd253dea91bc9313d69235)))))
(b 81
(b 195
(k 0x12ef50937a8994db1c59abcb0923a6b4c4cdd249dde38c7491b7fa4c8d9278192d7489b77b5c618955f9ae2c34d698519edd3230ef798d34d941255d3315e91b09b779317fb1c39d370b1fe74c4c49e9a39d2a48d5ef570e0c989c29389b44cb0879bcbd44a9c998d063615383b3c3b8c147b1c939de9b9c4858b15e92a2bdc2f514d5e8cf638cf588a32177b112c76195ee991bdc34c63897afbd64650e361eb3729b3127f790c74d865255eb6193c242c6366a529a88a6cb48d91b24f036bca49fd0ef2c09290efbfc56634b)
(b 211
(k 0x1992a317213232f28b90991b3c7aa926fc05bd4afa8c6c749871aed3282cf0ee29d9a58497d0498b3d22bf133a19096babe365848db5e2e584ad8eba5de4bc86fa7cc6523cc94979067413d8f767ba4978bd4bb4e47a51826d66642f32534858d6a25362223799332ef30246ea2e3151a0c2c5aea331f68d742c19ee38d90b4c6825065288ba4586524c494b8e364c45792f4bb5e56ff24631e361892985bd74a7d1eaa8923c0897c8ef252cabafca5b5d17151abc8f0a3877946e9a58cbcd352b2c6a0c6e6345)
(b 187
(k 0x4a44abd4c2cc47a9a956985b08452224bf16ad2c29533a777aa9b18e297295698b5dd2ae919a5dd2e197ba46c919e52af5bc95fcad44afa2a1ee4e2bc91d859e264609c491bd4fa08a612164dc93b4e5e7122a25cceb0646f54ae04b997399874eaef296844d7e3745)
(k 0x1432977929242ec25e6525852922e52ef3ed3e91707246e93732374b56e648a93f998795849fbd43be9e2246a52ef288fb4fa4bc88ba4b091197b4c8a91195bd52b81133c09498d899e06e62f31ba5a83451ea4bc85d859e57cc18cf34de4c5923c2979a88ccd5ec34112657ea311d29792f2ff2f31130a176f3990623fef38125e50424bfc74b1c8b5120e0e4ba33dc7610e1458b157bd4fa62cabd84bc848eaf85a0e648b979598c78dd44155a711569b12ca3a6f3a525e34ef3812122bed61a7792f2af97d44696821946c622490d25dbc88d926a2f526e0e351bc981609b1a0d852a3bc97d04678abe14e4d86832330a5cef28bc449b889af8bdd5c59b0b61a0c6e8b9d))))
(b 95
(b 195
(k 0x27e910e27aa544db8c7492d77896ba48dbff06236e97b8a6e04b5cb6129311b748e91d2efa591b84d0c08269183209c53a304849a434bd477857ba706849c52a3bc77c0c3a6b63d6538323b0958903137831a7090b1257072b1c2cb48b5cc18bf3a8d39b88f0f6b5d6c89b8c7bd35d22fc5fa4469ac44ba55eb2317e46c95d4c70cdd361832952cb5b84919418dbdd09699e912a490bee19d4457176b605d331)
(b 211
(k 0xe303369cc4bc8e966951858e998a44a691b989130d7b5c6d2345d3a2d74d29b3148d143585f31af745d1e4c6a24a43a6638d719947b9171bc63d0c4aea731236604245c2305dfa5b0b5d3646c9592b148ee25d22d77f8991c61576b988696ba5c50526505aeaf09b8da443a94db5933c0a8dd27d)
(b 187
(k 0x4c488e1401ac4ce9819b88dcbdfe46cb5ca5d27d22a636224b523a890b1668882dd48cfe2cbf02474bc923c2e34246f3510c191e05ea4bcce8e934e4626e4f81b0a54999959492f8d824ac494a64bca45b50ece2c5fbde5271c688dec622ad2f2606465e6221663b45)
(k 0x6c4b0b3d110aa710ffc099933385b095fa88c112e1c68257e22e91aeffd29f4a8869a0911bc867965a08a1daef3a52be33ea78119e2be364bc97d04c21a7414ed44e22822831777d8c5adaf2b1a63059e352616c6d62cef3812f351b0a543888de0c8db8d2fa8849bc8611c71b12b41b0ab4a0913968a0e16365e497d06468bd1491931c29432ae4a68789604958718a8e91d2d89c65331b288dba446f075711b91bd424e6e48ebf2f1a6558a5a0dee3a45fe5ed737323afca6a22372f20e1b65ea2cc497b5c60d0e922bc67a6c94bfc591fe38dd24a9a43eb04569af212ad3b8c1425e63fd9e7119797b8a1f4a2895464a5e612b2f67a46f38d))))
(b 53
(b 195
(k 0xeb3a4358912562244c55dadc644e7e2369b5993f13238d36bb12771abc1b53634d3a5852ab3c1b8449874d8ca08e17acfe3633c4dd664591bdc4a5c2749ab14fc4b2e374b0d32bef591a365aca997f9be044e93bb59379fd864f09)
(b 183
(k 0x12f4b4be97dcca62676c265c77daef25b49fd86831b2be9994f9899db089d1177dbc845e76832314f5af0235e92614a0e76c317)
(b 75
(k 0x14f22e25f15c0db4a18ff0af67916f2504a4b125e48b8d16625749c58cd7492b7f90ba9e06da5e511a6ed45062239cd8b1b6d5371263488d342cf1b2fbc92f1de4bd9ebb19eb31574b92f67abf02712365e46396dbcc6f1a5b4bf92d0cde62248c894cc95c4702f50cfb1941d588bd065667495e0c2f315678cec55672f33a2ce46f72becec5f0361)
(k 0xb119a89132cf1ee42d321338958e646153a5847484585a740cb0ac113fa0ac7321e465a7467ac4608b1b68c1b0e7438d3a98df7022f29d13a775625873a42efb992924c73a2229db68609c499bd69b81ea9f433ec261c2ede4749797fd044e88bbbd83613e9612c2af2ecb185f246cf5186f28731146d75d93326257daf2b57a44658b32feff146e94e8ff3bd827dbee946769a53cc2a6491923a7ac6da2af4322f9d33a94d348b8651ce991eeb1b98efa5db712117370e58122bb122252c1959f7ddc884a47634d988d725f1525f2b2621f58232f2f116f55888966c6d17a488dbfc4d86a26235e56ff3eb04a68f58493f7b93f136bb2faa327eaf9792717e4c59f2915f1ba5a46f38d))))
(b 249
(b 25
(b 75
(k 0x3fcfd3dcf348d5344c49d664b6d624e866d1129b8b1748b369f443995d9b92f698bf60877a4c77bdc97c257625ef725f09599812f30b18234ef32f2bb41579c43a6e6305c25768250c70911b6e4f022bc608b3579c45f822a7d66792123a5ee2edc289bcbd40c8d3288f73891515e33d6645c6c67fdd60e744565f4dc089b09f8d8b391bdc93c26bb61)
(k 0x52c8894d99981b09430f37930b61f69790f37dd28292365920644c49cbd7e26dde7111da6a24619175f91d25f7123779599e68a46cbcdf4778ef658e90deef7b9c45f9432589b73a26ba9d0410d4ba3fcae9b4ae9c4aea6c521b47ade43adf4350ea28e1239fb23d69b5d1661cd7e3bd3745448a326e225eab329a536e29b3eb04448752966dee85f1568719b6d1a8f55044dd31c68a7e3703dd3e89d1666d2364fe839da2859a4c498f29d1d226c91dae122fc45a6dee6d1314d85b659d6bab1))
(k 0xc10f3791a245d837d2234d282306c21c711befb47a8334d89b2f2e1335120f70926e7d0954d588a9cbc67d2c33e3771286426ae46e96a690952ef2ab1365d90953b9d238d26e2ac8a45efa474a094155e741e63a50e2f7d4e94f534c5e7563452865ae8a144a59c43b9e6f2514a0d873a4fc2fa6c748e94991b70d2c66c24a1c5d565c469914b5d35ce5e666ad3ba19f53979817a877d2c79d0c52ce32f097d8cdad5ee646e9771c68779c511246454699794995357cbce381a692f30e9788970841224579c5679db0a5458891568e94e840dae731d23a5de931d2cba589d3044a89b4ea24ab89db5a7e91709430f249d1222562274bf810c78e96193dac9bcfe135d))
(k 0x1711639d1638127e5e696c0999be9611837933b4d2c266497c453b7dea9f4b8963a089bb08ca52c289617f8ab74a76fba52d61969a4bca5961a0e74709377b999a585f9792f8bdf53a0641ca240c9f438855448513edf582595634524e1272f389b97a981889711ebb128250ef20f3797a941b0e94a6879bc9632a63ae977917997d34e247493de6c381cea543a8e71c26d648e91de136ef498a357d2c478b37f8ab748894db847492777a362ce46f74e9331963a474bbd274b1436988f74bdd623a45e5de71126af0e928671113618e8d38dbdca68c1b0b852b5d)))))),
(b 166
(b 187
(b 141
(k 0x14b53c3c4255a35484b5de64dd878923635e1236e6f7b1ae59e1e59dd622c5aabc57d2ced6a8ad27f671af0919e30daeed6dc0cb08db182cfc58d6d85ae2d4658b4c0c54bbdae52d9fb5b38cd2cededc6f30d)
(b 176
(k 0x59cb399dbdb84638e5849112aac30cbd6c74c8c35c281857acc8197b70b0db79f2e2386ae2cfd7ae8ebd9ede584c4ed464f4ed33b21a5c63ad7985aad3c879b62d2db819333576f1665c6235d35643ea634db634cd5ded977517b50da4152b347cfdc38b)
(b 127
(k 0x674b391d2f6a9b0f549f91dd8e14bc881d9d7a59caa84faf481a544b9f3638b2074fc298935632f13b13f795a4dd4d0903d990f3ab0333ab52ce1ee0653fd3895eda4b0961b3c348a89512a8bc49914b470d84878ad70d9e1a34c87b5c76b6cc49c944989b4d9e075d)
(k 0x2ceef0db77c3c6d91b8e864a561ae12df032d6436d34f2063b62a4246dc0ccac3cc18db81e2ede43c35e36ef1638db84b1c545e8d76d98b6ac0ece4469f6121e13f8eb2dc22d4eb2070f678eb2cf112b6c36d9d51afb51b64279b5b21a19f0dd6d3c439032e30d35a1af4b86e276b672ea5d4bdec6e3551966daeb79b78db2c66248bdd2371d196476365bcb7bce1ea78c5b2e7f1121e43dde3be366d852d672eb3d6b0db0aa46b883b3c84b6c41ec636ed367819631c38b14e1d70d778db70d9e365bc79961869d7678a877c7467c0e9ed3))))
(b 147
(b 195
(k 0x4dc59b4c59d96276aa3e459a7502e118e31c3cceb6154883cec9d7a8b369b5c638c36d9051ef37678819bda659c76adea9206f5051d9d42d36bac465870b5eb63dc6789d70a4e6e11a4154acf1f2285a6829ead726e21deae1b38d32cf952c69d2061a5c2f5aab041b5ae3cece296a60db61236931264ac60bbc37c0f1613b87b0d9da640c81d848a8af81d9e0a36c8789b2efd309dced8dc2931eea59bb546792b22ae116703699731c35ba99071c255103839c2851c29d9b8d736cb4845569634eb85eac9)
(b 191
(k 0x13f50a6ecf20f6f1426d33a58f129d2ca306e19b8c17a8e534259477ad7224ff2abadbc6dd4c6dcdd53c12a62745ab866e306e17a867a849b8815687ccdd82e1369372cf2b1ca2bedf0f0ad6b99f030ad6b8b567bbd539925664519b78a91e76fab8cf153539faeb71)
(k 0x1a72ce56ee2a9147b8a3ad322acc8699d767a98959be747b8c3608eb1def7668850f56fac47ab350233459f16d311b83cdcb187b612ce58f1638481b4ea63866e40cbbb85ebc14a8d31c23351a3044ab25a63560b6719a3e6a74f09b4ad86e24b47c8b1b5d6243d036496f67d9c3b5b737093799cb4f58553753163ace17a9033866e0b177d9e0a52c5bd625bd9f6753c6dcdd5260c529b6ef1ae69ac49bac21ab61778b3d2d61698d383a575a35cb38f570ad4cd0f7182e19b8b1699b4658b38a577ad59e30cc16b9a6a9cc8cb2ced31e9b3c144884fd96a95ad86e365)))
(b 195
(b 127
(k 0x189167759832d6bb2aa9fa750970cac6f8df8a91563bcc568d7136c9429aa52b6c286ce17655106142a75dc1c368c75eb04aa85950959b5a75ae4244eb5c42b2464b55c22cf070926ab05a621458bb4b5a95b703)
(b 197
(k 0x16746c6bbbc6c9ad679676bc0c4e89dbbc59e76e1958bd37c305ded710acf79867c5537276d77e8cf276276754db5e070f1522ced34e92b528cb1873ab5c8d11b4571646eced35691d2cf031532b6cbac30dc232d3a384b39bc224ea3053ad7428d7365da1c4ed1af0952b6c678b313707819c2758e11c38b1d7674dd261de9b528e113aa11c29b0af75c15aed5)
(k 0x414b38c169c0c69c54205c32b25a36ece2cf032963becf152cf47699ada99031ab6782dd4656b65cce1d9dd6a98db828c33566f5736230452b6f4a30567958adf37126744af5a2771355a9895aaa53dbcaab84adc0e6e1b6655ae59dab030d7609aaf382c3c658ad8ebb3abdb61df2d1df676792b09db3e2c5ae076f6990f196db0c96da9c61cfc6d8a169c0e6f07)))
(k 0xf715acb0bae126c75d4c839072c70fcccdc70bd4878e12573705dccaa6c224c87d9cded860a2f4709f460a55eb651a62859d7a8abef4838a1b0b4c608bd2570bcebd74a52ca5c3c9bd5cd2d860a20c508e29520a28f677a98bb0e14585a69bdc489c2cda8cda9881a14aba86c22145e8e42f50b6169881d260a40c2f6078542debbd0fdb38dbb0903187498b1d2c57ab6ceeb15a36d2250d85a63dc7bc1e6e2bc61c3cdb82eb6ea59ca7e2c6dd4c6dcde32d5136384d730c6b8818699b5aeadba8b5aad85b60b5b3999aa88bbab842b5c2db2d64edae58461dd5b7037a9551af6f1aeef2ea2eb67256a77a961778d76dc0e0eed1de474e11531b2ab2b7594f2eaef83975136b2cae1ef9))))
(b 170
(k 0x72c5495a1e84b1ca6a2e32612db22e59e86215378790f1a63a6cb17868a5ba432d7a4249fb2ebb1da6bf4758d32eaf50d577d0c69d362a36d6f4de1f0b2d659c456cf755090317e456ceef1965b4af91577dd477d9daae9a1863a8466858a7435d135f7693765ba61b131d61ab11698d323b2b6792b0c354a233f0a9187379fa22ed6d95b12ed72224dd7a44d9244ca8cadaf5f19e52daa33e1b032b688d3d4d748c15b488dd45e9676793f6b9ab451da6591350ba5de354748e959706bd2a23a6bacb151ba8bd19f370bd6aba44b8c36bbd6bab6c461f07)
(b 168
(b 195
(k 0xa12f4838ad70e0c8387ac3eda41c83c3c639992d73fc8b2c4aa1637e3689b84edb090f32c7bf06e123aeda4a12d72c235c7ed861e52483cddda3ac9dc3e12a520e32c9dc3d079bb2456812f2fad708e120707768fd84d5475969898e922633dd2ef2230383875b4d871c3630cfb791377c1f121971b1af0d27e44dde4459e37d1d81c1c6a8c1678ad226c16b860c4dc2db0b9bbe3635c77afc77b2e26ebb093b1df1322a2fc75bbe26a120e3f30775c443ad3af3ab860c4c83be40cbb0bbe27a120f771eb3f42ed635d0b28c2957a7ab7c4d8af5f9faeb1ae36c6fb85eb3b87d9c8191b50877c6f762778f2d703146748c169bbece4ecb5b5e1343)
(b 203
(k 0x43c87b848e861b861e7b22e4ece5badae1aed33a469b844fef252587b3bae1a1deeb1deed028a3da6a7c5d09a1c6c5c68a3546da06c219632dd76714252447a548156992e186c4c20ed633dbe33dd6698ef1574f16754cfd963bc749de3bfd2d740ddb0722a46e0e21470b5430dc2f58786aa84ed03dd45d317a18c31b2d750ec30b)
(b 191
(k 0x4aabe0f674249fb84a28838d987d9d4b7d2d62b59683be425e2643d5e0976bc4d962d45688760d9dc23a62f0d19232c4fba47789570c346bb6e26385eaed)
(b 183
(k 0x53c35e276709fc4ecf9d07ad96ce306f36b2a25cd7733a44eceef1aaf9cc91785876c4ee3571aa285c25e62e17f67236e1408d71af655496729f3fb8c3444f3244cd69b465dc5aa1c2b5102a122e44dc33f868d08e19fc4dda4fc8b8a94fe262f60f997c9173e483bb61761)
(b 211
(k 0x35deabd0df6dad446d9ab0864b6d6a45c50d248b8d750c2c6b86150af5aa30455850b8450af4ded505ebf58242daaa526ef4838e1b48c1778c9858db17b61192f5332c1529077c93b2d62ad4261ed228717a8c2c5e967236bdb4889e6474dae17bd6a9f47a8cfb08e1182ef1eb0b3e96134220ecf26b046d8690eabd32bd54a43c269145287d60879da543492ce46c7d6b969a1af43e87d488af528e122669d9d430b6ae945e91ba18eb1b641dd68517a2a61671528d35c4286d2bd1df0b6ab648d8d318f0b0ff89d5daa35db635c6bbbe0e2c33b2d2a322f0b7abb4779be34ca18cd6bd2470a0464aa48394f10254bbd91658a98b8c9768c970e651e3246bc5c60b86c6334336861aa596bd246baa466a05430d)
(k 0x41c83d9d431135e9134a8a50a174934d91a695858d729e286c3831d642eae2d6e9176f58380fad7ccc4ec3672c22961717de96b1d3071e641ef69fd875ad50bd8385ec1c9a1ab514abe46d8a1b56162dee98390b222d77abb49f8ef1d7874fc83abc27c8a8cd74b5e26a1b38d7455da3a44ab4e2e59cb5305c30d))))))
(b 174
(b 158
(k 0x5d55721a774242c36d28b0d23747759612dabf7bcfc4aa8e435ca28dfe74c546b8c120487b24ab869ab4aba6e1ad78d89fc35eee1)
(b 159
(k 0x15f2cecf1d6c71ff430c71675fb4dd7150c772c3ca691b6a8958795f83ba4b39579f97534cadd141f727371452fb3786ad636e1)
(k 0x3a4cad0c819137095f84bad0d0bf9f96d4545f98e55dc3039dbd43a607071ae1faaf1d70d678fd749070afb3a12eb0bad9d0975a5ebe3dc32daaff0f55fbac60dd6d71d612eee9db3e7e64c6fbfc6b8c17fd0c4d90d21b611a634d6150d6469d2d7eeb8a8cb23a3fe6e5d5aef54345596d5dcd7e2c2cdaaed565fe35e134335e74c3c568b1868ad16aff21ad3ac8f521b7933f4365bad8e5347c98b5f98b6bc346f833eb3c597e1a7b23a4fdaa12af50add85669b86d5c5a89b8693b6bb2c729798e8f98690d21a9520486d9d6aeb31612ac9276d52d6a217c31deaaf3945d6969b86c3dc31b)))
(b 176
(b 159
(k 0x36c859577b91b3f59642c3fe3767216c96dd34659e6192ed0c134e6732d261975d64b8636182e119e525c3571d2cb7bc342d45ab25c232c2d5cac322f3b7e97d2fb8b182435862d59f557bc3c3050f0f6e9332db7e8cb2eaed2ce57eeaff8d8e95bc6ab1def43)
(b 160
(k 0xff2162fefaae8b323adf19ad333a8eb2c5fb6eeaf518e31dbe2f5d2126df708ed3dcd69ad33b8469ba5aa444d7b3ab3c74ce8e1b3d4596276ff2cee16dd346799618edf36cb7b2dd21eccb166339038b1b6175976710236d0e6b52ac970c34698872f44a8a158b552637c325be0b5509abb1b55ef5f5f8c96d8df35eb390dc5dbd9f072a236c65b94a890d10d5d9cd92e1ad9750cb74d4465c345a8ad64b85be5d49fd74679ad6481ae2dc30d10e17f3f64d7cafb5e45f3b517bc3c659695347bd747f8b4ba6eaa7af975126af85f756931435dcfba58e3562b43)
(k 0x5bca29fb4d143748e918f437bb5432eae15b43abdfadb2be5359670c34868c8d469a2b70a6168a2fca1ba5eef51861976f1ee952ea1976fa6ac4a8afdd22c46994d6faf60707)))
(k 0x15519588d3454b2ca2b54578ed2cf4d2a5c2535fedb21a2aa52d57071ef0da790712ad520ebd1568d19689aa6aeef28a35455df6ae27ee128ad52f2b3b2ca2b6e9a3be861ded52cecf1a6d786c6c6988db85b6868f312ae17ac54b08bd7e88928b4d1136b1135714d448b3578d72c5dadb7a94d2da4469b67838f30af769a6162bb6dbd61b03))))))⟩,
⟨(b 176
(b 187
(b 120
(k 0x1111435116e1aa933b90d67c6c5a6532d0a12591f4b50e44440d96bd226d5196e74994b12bc529e12f764a5271f17b2d4f8aa8ad49a9d9ed32961cb51678c72a3113db392a33d8f98d322b9116cf3136930a2159f519491f055c08a9a8ca65ac90c9b496e61d9e62c68da65257c67969d78b7c5dd5ca316c903910b7dded9c508c5a6f7a3e2bd63dd62260c50bdc25c65df75e2d3af64dd69f1d)
(k 0x23f1118630da6fb16a29f1f67897b3da633cc8ad5f6e72fa33d6a5c5924a45bafc9698b8fad4ee47c94d4c2a6a626d564a491b3da66d2ea5f95330e9f69853649571316e26eceb5578cf17e2a443b3da62a5926d0a8b2652c723e48f46c391f7d85babca8a6e36b57b8c32fc888b12d91148b4c2238d7891161ad596db16a2d5b648d9e46c64c0c2d646cf2a91b246db29e09fbbe0e530317791a9ecf69b7c47db630d7e5b8fb1862d58f1f0db59adc6a1f617a9b6397f23ab8cb1662b7398fbed0f968e70b5788d25c5262544af55435111b888e725e95a8cd4de8bdbac759ee5))
(b 175
(k 0x952cc2d4a7c9d9ef71923265a34e363564a26e46fb22216a2d56f1b7b9230672f1aac97db9c628c1c38d5a78c3186bf206d37db8ccf93f49a4612f631f32b48d9e27b112ca57d1b2981894cf464c358edf1ce6193f28658ea31b4a5ee34cd2c36b2594694a8e35aa5c55ab512257d6ac5929113168116ab72522156a21a8563b267adb2524c57a4c459542936a91b7390d10d53cc488b9d9e5f4ad92dafb7a9b0a8a4e364c6536517a4b50ec75f8952b654d2b3d10a9ec35922cad58eba42e8e9698695f8a14a8c32aabf09545b267a4945b8cf628a5b142563751cea156a6f4c49748db05f2e5)
(b 205
(k 0x49eea225ab7d1ca47eaa595aa2aac52d73a072d5197c8dd71a1c68d1ca4295371a94636a6d51b6b5be9f3310d9ac9597c8ee9a9baa94728c5718896a8db5acc46e9cdba8796a8a571d46fa1cb751c6395837d3e6aa2d446d6ad5b2c945f5aa314d52225f63775a885ba9e2ce36d5b2c74d89b16c9515d432676e37d93b16b2f1878916a3ecb2e268edb3264bdb3038f85a95f0ad5aec5e2db938f11b72795866d0ac923e9fadc9f871e2ed2bad7cbe8956494f5ad46373d)
(b 193
(k 0xb71bec31e2db24eab0cf9c881ba463b6c6db96eac9364989ad508db6c8e7246c68b3f175b391b666452c6c96aa66472a846eb6652c514378929988e92a6db1bae5928b71be98b2464b64448c99894330c72b6c97c0e4ae31be325b62fdcac13327286d6f81a831e0b25b6628db6cca54b7d0bdafa26395b2495bef91be33e3e34e4e9c8a112a67afc4999e24d622dc35af4cf5fba42c92754b6c4a8915e8b111abd69b7e530d18e46dca1e2e9064ba55a2b6368ba88e5312cf0c994bed862b48d95194aa452965939b2f11c7496d96718ed933b2d1a7271b329818b2afd1f3261bf935fca46dc9e1b3d)
(k 0x3a52b167a3b1a7cc7c6cc9c60927be92761495af4d6a55aa35ad55a92b7ccc41873233b1bc28a8f44e8c34d2e2575a48e59cc743c9b22eb1d366fa664cc9646b6ea285be185babd31a475ba956a8cf19ed31427db74ad8adaadee29596db17edf86ca47b8c8ca461b8d7e2cc6e9756a33db12a72919e47742e317ec12d6fa63434dd2b3a4c6d8a174a945aa1eb701cafdb7316ac948790f1d2495caa7252c3af8bf49c6cca60646ca490f92ef45f9342957f752aa2ad024fd6e52492f454ad96d94f4ee563a474eb48d8e914adb36e648fd261b3d)))))
(b 166
(b 162
(k 0x4ac6f94d7394f60ca7cf49eb5e56166e729a4c69e29cbaa86926ebde5ecf2ce59ccf8da7edb187718a30856ccf41265fc394913ee7b8cef2f67849cbcdd579672934f1b33d958ab2432b13b67b75ae494a6cc4ad8679a6cf3d4fdb703)
(b 106
(k 0x16a9348c26a87b78b7b9e9e25cb28bd6fd3e563ac24f0e3bb9c43b0c3b9391537d14f6286bb1a1dd72b29e5e4e49ad3c6fd347bd1e46cf26a28f6fb28eb1d73d13d90d9e5628ef791b6c51d66564afcf51927b692eb4f26a5369e59d5f9ed8cc38eb57897a4d7e2d4a788dcbcbcacddd9f4b25e239311cfe73b83ae5f31c394f47262aa965a38e3a4caefa1c74d12975d2ca797da58e3b389b1265f126bf29c2e9de5ecf1251bb4b97abc6795525f35a78a1a4cacdbc5859d3c216e2c52524d69e59eaa8696729f2b9ecbcaf93daa8c4d8e921d69f1d72ba7c84468ad408b342ad73219c9b1c69329c5aa42af26a24ac59eb6edf03)
(b 99
(k 0xa116a77135a7a1ea716ac71421ad6a578cf63b74598b34f8d95793d18b2597d3174b2d95551c0d7e4ccacc3c43c6c4f4f72b63850b9c6ccbd9eeb1598da1e23e0643450b9caca9d9ed726a187215f892cf4c76c97d2435515fb8cf56adb)
(k 0xb30ba2ad8e2852278b5c2bc0eb1dae67bac6392129aa167b9c909259a8c91eeb5a69472f68f16ab39eb6c9c8359aafa4e52a296bf24629eef5097e4be535917eb2ce4978d729eefa588d1aea1accd61a285250bf7594f67a47356a96729648cafcfed32920640c6ddd4b3c367f5933234b4fb899929fa5ac8d2d3ef33525e2cf164bc97926ea35c6cbbcccafcdb11e4bede40cddcbf32cf568df1e2ef36dc7559090f0ab8db1ca7a5e37e56cf11633c036cfb8ab56a18ba7b3e1aef166ce8f1aa8b39224fde293778cf6bc0c67955408b36b8cf64b6e7add))))
(b 131
(b 124
(k 0xacb646cc74918e5878e54f88b678d912f287256cdd4a389f6fc351a495535311320cc244ca7be81d1653526abd277256a86785b4f92f47a6c91afdca494899ac95cfdb222d66b7)
(k 0x9cb4c90b0c5392511fa393d8da9c92b0df64bc9cdcc97cb5512cb2b67b5c538a7479425cc9ab164a29cb3885beb0e9729f4b8f91f1169b13554b14b992569a9c4b93ec716e62c3054ed3beafe4630c6196f2514e30d1e59d3f1f1a647d3f237d90d31c5f8d39ac8c11d2626ac509354a9da634e3ecf17e59dae17f4d9193d2df4ba7ade362143171ab516e3164ac387b94a8a6a909214bc62b1e5623cacb1472aa66993562b3c50aa64d58ac71a223c4795962dbd0e23d3a34566b78d89b1a2a93161eeb24627cb3886cc5359189f95b3da65b4b78bdb2cac98c8e3edf))
(b 161
(b 187
(k 0x2073b057d3c55b6c91b3dde8d89dbbd53532dea789ddbe064e6464d636b725a4e6464d636d31b617ae530e3959e6dce6471f3425e494c0cafd1c659a1bad3e5a9a9471ca4b52e1531f64d3e72e9)
(k 0x8fd9c95d0d2d29614fbed9e922b6aa40e4b3b2964a69e24b3b25a37453ade774f1aa3a65a37673477794716a6a957b38e3a5cee0619eaf32cbec94658b717da4b3ece5f64b5351e56287671ab2505bbde1b298dd942eb51949532ea2bda2252a9ccd44b7a06136a10d3c9d3dd233e5755998f72cf2b40e762ef5146c55e76efa594b2073b29e33cc4d3ecf2ba4c84be874d3c38e4225d8b576596f0d5a3ba458f271b273237b95355438ef37d142d6b54aaa761c66c58b571c753918d78ddb64a18b5be14909422e31b62ba4326da54c74db70a5b6b70319d29f6d4a98990bbe9735))
(b 111
(b 186
(k 0x1492db2510f929438dcf49293914f2546871c94779896eca52a4e494df54a4bc92a3f395a9472070f4b4afca481c7ca1c6e7b651de2dc5b91b6bbc45bbbd4e8996d12fb6c94698bbdb55e3c59f2981d649f8eb2dca186b5babdde21cfb28653e7eb78d877adca76798916ea73461f21)
(b 191
(k 0x12b14a2965f1925659e3e0db67c7eb33927227250c81ccd2b59b69531c775306fb25266b8975928b3c0c5d606db8f91f1ba33e3f6595cf45fd8a4cc69cbf324be3e4f469afca1c3c92b6ca18a357a1e30d9e152c56d926ea54c6dc7c3cb4c6d8815b93f8f92f69e6464aa44a903958b562d7e0d430a559edd568d30dae086b68a34698eb548eb2fec946914548eb0c2b746a54255d6c5608fb187431872b0a54d8a562b6dc721)
(k 0x12d095d3c6ecfe5f2913f47e424fece38c3054230dc72192d2487ce48d8fb24b036990f256c7126bf6e92525a6bf262d61e4aed3111d73f5b8e315a5f582305c664cdcc3eeb251c64acbdc3c5bb6d8b89236665bb699085bbec9fb6c71c646d989a3a1f2527e71892b6eeb1b31a38ed32bb8cf49e8b716eef1264f58a2a5ba2a5a70318a316fb235f8eb12963c4c6b8f15ba9e362dc316427718a90c95b759)))
(b 186
(b 106
(k 0x27ce3252dd12a242c15087762966e713e54dce27daea70932334f10b7372835c85d6b51265f497a7e86126e563c94cbceb16b671ca6be6b4f67951267671ee2d5d74330b4f5bc6c8f91f9692926b6f3ac6bd0e363c4bbccd2d13e14329bfb5c94bac72973298e51af7f4b54ecf9789715233c67a7d76e70cf4288da1702a7a7ba4748e35594f25a4b6d2dd5b92d16f211bb0d096a76791f21a51d4ee90a6a9ee71b14ecf6bbec5569a5f459dc66253439e632f29b3d8f88ccbc8fd365a6166a4b4b2a325f6625f4b2b3eef2f262bb93db7d1e4a44cb2c7c97895a6a849ab1462bc46ac4bf57434993d35bae5303)
(k 0xa1206e316a25556dd16e4be3e15ab56ebdc12a936a889db49aad46788b94c85baef146375ded713e4d56e53c2f819c7d372f16aef67b94216fa103c8ca454ce69a4c414b1a256db592633523e8d95194d365e5444dc0c1370349b3ea62a4b722dca1ae8d93581ca6262dd2925b7f2534355cadc6c6792f4a5164a54f0f16e2157612ecf0b2b78685b6a3e953d3e42e9))
(k 0x47c9ec9447d9f4f0b2d9e7a4ce32494b3cce4227b4f29f478fbec659478c8b5242bbd0e4a1276719f4d2cf532ce2d767a7cf63f032723c4e324b4719b6091f7892575a7c3c5d6bf8193314f78c0c589f629dcad712578badd25645acc4b2cf481d34b294da78e70f3034d6c6998694c6a32114e30f122a4a6a55ce2a4b1a56071918626e072567cbcb88eb1822fecf9ab1460df64a5f4b58ad4c448b8e23352e32f9e8979c6f10a2368f24f4ba4bdc6cf2ee5de064f5b6c190cac998bfb8e6a4ce9a314c6cd4bc96998c846dd36a64c436e724e6db591ce36e7236e634d8f89b2321cf3162b04ba92f8cd36fb23))))))),
⟨(b 191
(b 163
(b 97
(k 0xad27f5d267251fe950c53c93f2770327f13bcaa4ab8b39795792897e1c9dd5ee33512b87886d2e5e52e765c486d667e4aca6cbcc79792ff5d5d88daccfccc90faececdf910f4e3ce239c97c34b5cadc6565de4bc62accafb7c739579acec9fc4d7e44d0da6d3c359599f9662645fcd42962bac2fb57a492f9ea762d64bd5e6656418d7c4bc367e314d9aa456e676b9585fccc1df8b97a775712a55f8a605724ef332b33264957e4cfe6ac7)
(b 118
(k 0x6845fef4639145095b4a8ac9d49d77b749a8da2cc4fafc9dc3d1a43c32cbd3ac91357d957ad9230df67152db12e275b626d53576b897cf4aecee1ec5)
(b 132
(k 0x30cd709961840b0ccadb1862fc5fb2d5ae715e275a636cc8abccb9f93f152db5fb74534618a99dafdb60c54d69ae45793bbb9992db714f45dccc1e971aecd4698495d9516dcedc626cbb0ded3102db1373b6b8c32bc62612bb4f61e644afaec5dabc64586db0c35f8afc88bfa7bdcb8aba2efbda8cee7ec5)
(b 174
(k 0x2a431dae9d2264258f832125ff133b1679f96b71abd4d0c75693f0959fb1c63952bf6e8bb30cb59519fb1c9ab4d7231c2a6baad15375649b49f89ab8c3af2e2a5733f578e1bdcac9999fb0e666cf2f5f854cbc63a2c6eabcc1bdeae5ae12b315e624e718ec96b975246626576b15b63d7c5ccbdc60f7bcd5cb3abe7e6069a97)
(k 0x2bec72eead971718b977cd4c18c910edbb89538788d2e2c5ba8efabcfc1732f718cb2cec53267f4f0db8f8a7c24848db77d5c628c50bf830f9d8c70b9cac3cab93526ab977957a686496b5cd461f7929a59dde534ef5fd3e5e153834ec878ef36efe666ea666af7113a122292a4549e5ba0c4279e58a2045497137e445dc2436b1d922449508d269812a70d3c93d737915e314c7afdee19297898ababe76374c977d3e7eb3)))))
(b 175
(b 165
(k 0xad0abef582751a637446b075e3beae9533a5dc97b057e39488b741a8b34ab05deb50e91832b6b8d3256d72577730a4adae305c75f3b92f15bb59cb710bfccd7eaec5)
(k 0x33b87c9b04ae8c15a85cb058bad2be3167635c5abbd7154471e66d63133babc448492b1835318b3b266a786d84b4c34e56af186305a64cd672f15f9db6dc62ccc9bdc4e592af060abe733b33a1e45acedf638d6660e22db9f9632673957c306ef3f1b64cda72b6b869ae45ab244f886abeee25656c177c5c31d725349fc35823056a17ee50e4b1c86ce526c1628dd18eb9196b518e54cd62551e71b046b8bf72b14b63045091b0d1824357eb51363957ec5be8a127e8d0cb4d17e574f2c52d5926043dd862bf7255ee26996ba6bec84b95b62d45acbcb5c36a323))
(b 154
(k 0x14f12a4e5af2f057acf0e1b74d88cfc7794f307119f94d0c54ab94c98c554b04b5d7673232ba4be9eb59330bb4ab044ad767259e232b)
(k 0x2b70914561c3cd78c56d9036b8c518eb50a7bf9da5256ab8877acd1456732666e33d878db2db450dbacce67e5ec616238d29e36ecf39a6c7ccca8a5ac576c2a2c3d8225454b6c628c5bfdf6232b2666667a15399257712e21929bd09de1f6db9f9332f36d266b987d14869774acb6a575a34ac51af0da4ce62e333450c2c11829ce8455e8a5c44ace5796082ed5f391865258adb7dcfc569499cb8cb68a917295d6a7b4d8f83061ad72670f18a5352a4378339918c12aeb32fc599ce31d830f33a9529e31703599ae36c63b261eed1662cccaee454d7c22b061e1b6e533ac11aebf166e3abb164b2f))))
(b 186
(b 175
(b 167
(k 0xc518aa114d5086297f4ae048d30ba5d7adcb696da691a34c3cb1477942d5d28a6d74c538c3a8c16abbefb7918a5fdaa30428b54adb16fa32ca8cf43c9a660dfd42d70fa29a5af72c69f67a4fc5467b2131a604fb4d32865172791f5aa4fc59bbc650f2bed750a5dc3cb8cafb5c3ccfd8ac9)
(k 0x17f18377142a497725ec9a7b8cd7059b269eef56c17ec9a7cfc5a8e3659732fb8b7798b4fc6496dc5d367a32486e141ad6660c59c4d96e317e5ad6634f162db6bbc8b6cbd92ef2e260464de6d73fa78d71925f19632f9a11b89be8b9a8860b2d930d0cb5cd34c49891aeb33278757adc6c509de5e4abe144874a4f592e30c262eae2fc72d5d92efa795718b599897dc6eb7252be3245bb4e1234c69b2e3638eb61f50d10aafbedae1af1b0b78ddf46d69ec9778c95fcbcce67f17))
(b 163
(k 0xbebec71dac6bc3cb3929c29575adc646dae4a5de2cf8987d74a7854bed4987d44a8d349490f1cf4fbb971333292d632454b9eef4fa896b23662fcb7da48b8db69b2f2fa4245fe9438d977dc4857d9cd72fae32bf5ba88a7cbc848dd5f8ddbe90964e155bac95d2b2a1a6cccb6ae22bc89b0456f4eb68e7176235830d5b72371ae8c57fc7387962aa5b93b2577aa53ee2c9a88cb322c529ec12ba3be9ec9aca933f18a5c5923ed860a7b8e44608c5addf4236e2c9af8beb74beb14a694fb890f92b26a33d)
(b 172
(k 0x149191949c7652fa62cbec46926343cd264a2db591c6932b2c92fed794ddc4ceda1677d1af498d8b55f64a374cc8a1b6d64b6df6530f04adb6533f2da32cbe8b9a8a6cb6961d38bd19371c8d14c7ce646284228c9eaaa4a886f2fed75091364af6534d)
(k 0xcbcfc60985c4a9a4e67f232ce516eea78cb2b33991a9b290bb8798535c84d34b2cfca496d2daaf0eebba28b6aee7b0f8f88496d87a9cab93f7f86f818afadc6eb0e1f792c21e446bbf126469a2ef5f2070fbed9c878fb30b0fc495da695d1de5fe1fd3acb24ab8b5d9e065967e6acbb182ef87b5e5234c2af775fbec5fa064f6aeef92cec8f85f59733a68d72f2a6cce8a5447195177cee4a4ec29e8b5f2ce56e8b1354652434ef3122acd7b58dd2bec97bc3cb2d6d3f10235cc0b257a325534d1335f9ae0f3d9cf2c52bec9082d787971a6df67b1b))))
(b 175
(b 101
(k 0x3dcc3277851262764a5276b5d8ad18a26d5a7722ee8851d0ae48d6992935f3d61b8c5aefe30b6b91a2e5b6762b3d3236c733246ea271ebe7ad71ca48d7b49860dac84b95a622f4f4a676ef2a25465e28461cbcb1eb45ad66461c6d38dd34949179d841ca5ee45d873f3324a67213de89993698394d44b6ce4c23325f6a33d27f2127f0d46830d45735b)
(b 91
(k 0x34cb5d6c7b961758e7bb93d5469a62eb63738b9fc6ca78c2d3d7e6bc8dadc944456e1cf2f9fc5c58cb6ad8df5f829edf2db05df23)
(b 211
(k 0xb5de449ca4486a22b77f998a110ab927ac512b6a89f62b052630ac15b8e54845dcadce37c72d6e46bf22244442ca572222a16a894b4d7a317210df790af3aadc6f8d350c8d82ef10a0fb21102855c90d608b75e8812b69f10221522fb122972f2245ce4f411ed448ccd02511815c96e4a6f27962b8c237632766997e6858ea16a8b19d4354f27d608a9292e314da2a1aa15e863b049ddfcada7c3ccf58ad7)
(k 0xbd0c1c58eb29ed3d7bbc90939b6d6c8691bc596f3f0aed3ef257492d648dd24b593329b1bbf8ccd3e5f794389ec94bcc867648caec96522568728a566a39d10e56ea24fc92a54616c345d6b54606364fc9fc6d0e9d98194db4c0929a8c8427ec5cccf45e63610f1ba8c34b6923a895194d3772a124227dc65e48494971c8471c358227625ea25e65224d82955c8d70fab71f6bf212c116e3bcd2b96a8a91176b974c287f9a5c6ad9576bcad8a4ad51246612764a5264ac49c6c62ca70a356b654646bf1296a93b0c32f1a71bbf8972bb2928a31676c195b5cbc9815644ab064221e1ae324245d0e1cb219dbbd42126dd06ea56ba64c9db4d82ef0bf6e8c186d6c918c186b8d1ba5))))
(b 163
(k 0x14f2ae59cc8db61e59ed61df8f0a9508ef84de6533b3b264494e3ef33f2fa5f5c6496b65ac69ad65ddd7671d72916b71d3e5e53e763ed5b0c554ca67f51252a794f17e256a2dd998c8d9c35ecec11863bd82c99fd64a88bc8c364ca4b6d667e17453cbac999d346b93bbc8ef18238d3e77cbc60caf4a5746ba1e778b971cbcc495ba78d3152d78d86b9678f8c7ada5d832bbed24508a11c6ad6e9993335139b495c97513224ca37d2eaa123582494549944bab60cab73128171957102656bdf4c89493ca858a3ab510c1c6dc43e8d3237c53b90f468c3abc95933d)
(b 178
(k 0x43f9f452af3315d9e82e716b3df6232b2fa38e7220443ed6fb0bb11a2c7cb2879be8abb6f0a27abb27b4f12f5dc446bd1ee527b5736dde2af5d17660cf5c6514a4df55d55c958db7d96bd7cf5ae2d73d27b992fa3267a8dadc94616fe5661e1b6e32c33f222616c30fd78457758d34b6d2cad2d74628c4a16bb7dbc8bb17e2553f5be8cb08b0c3f5e5f6ee4470a931ad2ad6ece18b592cbaf1a5ca9e42a4ea6bd7b7d161be90f18757aca85ae654424c5aee24ae98561d659329)
(b 154
(k 0x47c5096de28d5316fb2b12397d349f87bafcd78d8bf2dad791961998c10d797a5c99aec998d78ddf46bdae57450e557897152c117ee5326395935d9195d2bac1267c52bb6b95ce4a6959a88d72bb4f29f4d998f718ac099188e857d0ef59a28645aa95173d0d767329)
(b 160
(k 0x34cd6ccc5fdd636cc5df657491ee7569a17e26d4ef7878b3c7dae1d665def6d9f97d0bf7be04d0d86661e46fafcd995bc1ad6d795d1456d2ea29651af452a23ae937d97871df55399c946754da89251b66ae1e47dafa10c1c0d368a36c7badc958dbc8b5caeb267f2919230494b1c92b149795b72b261e5469a29279316812e2c99f82b56e24ba364b4dc619462df45f656a12b6498db69b25af3d)
(k 0xdb18a4ad1f5adb4bd8efc58c5bbe2e30e3f7d2d65ae3e5f92b7791723f119f96d18a3758639e2f1187d14b693f27f6d8fce45a9496a8629672b25addf455ae671a2d54576877d5c769042a45ab04769846bd5e93a138efb2518630d0f4fcb58e561b5e2f3d2a25975a3b44689561b74beb04a8b2454706c5548d71ded321ef71aec35e88d55e4b291ee2865259e3e30c64ca49fc7d521878317a4452b292221cb39b38b9a7c7f5a446934d)))))))),
(b 113
(b 123
(k 0x23b270fa4ee2a0db278191b49c4f9274ac758e1b586a1166166efbe8b3ae888b1cb34a8369855a29c7db0d42d3)
(b 75
(k 0x31c46ea24be2259b4c1e86f4295a1a41d4f2af54afcf30d3a89513ca76564b3c6f0a4ec2fe5fd554a6aa11a646c5fa169640c46c8ebf1a6f3578baafca59a5b492d1df1dbae14bc95152f4b3550a2f211e62bd8e2dc42abc77c5c618c31590aa1698930a2af042d2cf22b246eca3954a857f5d)
(k 0x28444dc4978ad9ccd45095a1e64be7e1e542bfa2aa5750a8b2d522845f8a5afea2a9ea8791e65645fe6542a9d291d089578af54afc52df6d317ef323a408bf9a81154a855a1a428a0469b341aac4cc88523b9936a8420942228a13aaa6eb2111b698ef08169943690fab11a6bab34da34c8ab343eac6e2284676421ded323727ccab66a3aa56afc10abf32e64b8a4f7554cf436ad21ec69c6cca564939e6a115e1957e1a63550ab6422b429da6ab15e589ed27e7954afc54bcca59438a935958939a735818a91a68dcd54e79a850b5d)))
(b 97
(b 175
(b 179
(k 0x1b11624acfa2ae0fb932e9626f62e645f959ce895d5712b8c343786d11bc9883959a55b5d)
(k 0x1572c32f12b8ac5c79abc8d8ad77b843eb2c2897920b7d06b213a97920b891c3214a89533a7d6a8e11630d0bad50fac52f297a2e58454d5477d6d392f32770a57923114be48bca56423848b95da5961979bd8a1f43ec34708870eb4382cde38b14bc8c2c873a3bc45f6b6586883aea54a23848b879979ca4ad0e6f2f22ff332120a06d3cd54d0d245fd6efa58c46f4a79bcc34ea297a5095c6f4a90a544a9f470d141c81645d654ad75aaa11c24b62a13ee115aef8b94324f5b8d955958455f917456ba17f7d17e2b5e7a521b9910f5d908bf01d50d74da9f5aa31c27e96bf3621bd3e4ce56e1629a4ab8f34f9155f86f1a1a1a56ba0e55d24799909272ae5fc848ac5e1b59))
(b 75
(k 0x13facbbc90cec8a839bbd4259dc3271c290c8c91882c84fb43123ba927c2b3a49c22a269a0c2a124f23ae96717fab2ea286ce931e6af24ee190c0c938fb15f03384e6c3155e0975968e11a6ef4ee2e3ece13be421df2f8d95d1272f1752f6a5e0a84e193c34aa96137b656a8a1127c893fb8d561a2fc50d9e4238449dc39134a1741ca942a50e23b3a86bb2b)
(b 85
(k 0xcb15a3ccfa1f5420d21558c3450891ab6ea284b3dd4fa224ea98456e24599965e549509f69a61c79dd4b89bd8291549eea7d9e8cb156b324ef3112bf3425f472559212f7152185de771563881afccce5477a7e4ea1869d4658f3349113c8cb17e690d3a5e6847a6ce23ea941d57e4acfa25c8ab1c1b86997afe1a31c93b85e6c5)
(b 185
(k 0x266e113b29497b16fa5f67b2b0bfbea861f469e84cd86c6c2b4da2ecacc0d7e665c24ac77d654779c843095d1bdde0fb337092b6184f8ad4dbbd3f7987d063a529658e7b7514a14a6136d760727)
(k 0x1f43edf466d342e897d1efa5169a1f6423114d708709f4e22b47226c798ab709f4f2514a6c35139110307944c365e48c709f425cf28990dd48a91596963909b10fbbd14ac595cf4a293d24721ba8a2c14fa5d452b361a1f43eb54618b13ec8466aea3ecf43a9270a193d57422845094450a959a2acbf58c37322eb2708a2cee16c55a3bcd5c0eeb211c23ceead5c29b4909211a870a25aa3cc799a1509854a0a2a10a1938af24e153489358ab45f8ad7994d50a961a12470a0627a8f868af799a490a2422e315c27322f2b17ecb34a7440d564fc49c0d7e2bd2779a948b5d)))))
(b 103
(b 106
(k 0x5244d85452f353493542ab44f84f9a65e3a453bbe2e498c32eb0357a545796621459c8497d34665f73d5689ebed8a810ea1ae1a1b4869040386a4f549869654e1042c8d497c35664340b0559e935869b4b692136a1442a055a10aa708574b6c25e5efb62ac48d8b3a8d4e46e460daa730e5e2be2a4ac5886d97a9c588a1c6c59d24da4a91b9ac35de12a8727a5586d58a9ca38e991b0df62cc9ed1c28f217dba419652af4ae06a1)
(b 141
(k 0x434a4a14ba9b4778efaca2e166ef658ef57aa4728b31670315edb4ba249d91bba893c0c868b349bbe96454baba62e790a78d9ca4d430cac2a64e5b6570d7782ad5e25dde3bebf213325f676a6c9e06a1)
(k 0x45cb6cb55b59c5295b15f6740857ecd8954914b3a1ea740c8d9719795edb2063bc77d9c56dd55e46c9cbbe2e2b4349943bc82811028965c74a68a5a9e363fd7563921243a514b7505321a5452e770d778ef4eccb52c77dd6065d44a984548d54aa9c5288109b97f55523bc28e571b0c33bccc35032facc89ed961b358a90d14ee50ca52cc22eb675393d0ad30d9e5656cada0440f0434aa53586bbc61967256872cdde23cbcc3e766169b0393a841defb9a875cd6361148d95f75093136a177d2c9c9399fc5e3a534ab94b1433d868876dbbca593b9ec0e4eab)))
(b 107
(b 81
(b 175
(k 0x1a557c2cdc21ce962ce5f1b0795fc1cef17e28a059514ae765ec722a3a7061e6b78ba8ccf96b1df438b8a39ce9640c3cb0e5ed30f20f2bfbe8a8b84a58c770e94fa6141ca14b69ab189e68a156ba2a2544f290e943cd752aaf)
(k 0x2dc70891c0c58491d5f072bbe9cc5d64295d1c308c7518ed4ec9c5f921578bf9587b538c579a148e9a59088dccd2f25e45ed242caefa2571b48496dd68e3bca3236d32ea3b476aea3152b1e4e1a5b7c7490bccbecad2f492069592b6992b578d30e181891b0c70caefa730c390a57471a640e5614b2b539e6851c2386f65cc70d2477d9e5628cc781c9cb35d2064bd8e2cc52b1cc21e48da8c6391d5781b1f6c3698599642c8d53a731862dda6639868e1cc538928707369a743ea8cc7b1c3795114f292f86f59abd0a2bb211a62bb21d59cc2db8590da49f162ef25e30b1bc7985b5cad2e384ef0de1cd7f032eb1d206c330a17f67aecae4e95))
(b 69
(k 0x4842ea746d8da51459bb45b9653b850ca2948a4bc95b868a475da27ec71648e8b2b1badc4368bb0c259528cb196291c21462e1e4b28524eed4ed7442abb3517e3ccbf22e49dc240ddab34b861518a75d48ec445bbcd8e28f1d13b70cac53afd7695)
(k 0xa31f636d663116e40d6610a40dc2b30e113e853eadd2e2d65bb858e5a461bb5464d44d56f1b1b40d6df5ba5c7083a9cef2b357a54a28b3428da0d436d1490f246168a1f48a85b880aacc97b14289c9f6da6925c45798530b27f28c4909a5c29a45aee29c917b4a152a2fc2ce7ee13934b25717ae8af0db70acdda9d24225eca2bc57a5eea2ea5d52f1d296bf3cee24545bd2c2fe06af1df17ae95d2fa34e948ea4f75a4a942a8551da7534a694b87d3b493d750a0d48db147991b829f46234c6990557d1c768edaec9c5fa2e11ebf579dadb2c99d2a22be3b752ea52c53c5f135d15e7d3687324ec70e6d31a646d0aaf206bb0d2117a3d7d4e974a8931deaf32c2fee32f0854b88579c5e6ab1)))
(b 99
(b 85
(k 0x10d97a4cd585b8b9072eb1b65c749a8fb21ae521e9737869539a10cb399a4ce86faa9a5b698e2971b749763a93a844b91722ecb455f6ab18e43dcb050856d98ef31d64acde4f5b646e1a06443895399ec3aacc36ca2c34eae54289eb94379cc758eb12dca3ad363cc455ca6f399743986f3d9a5729a41c5cac350afcaf85c72b2f12f61b94cac9cf21c4959559395d90f2472a84598f339974499a53a2ab2b1670badb9f8c38789e83a9777b99959ec2e8735dbec47accde99914fab2e90f9eb9676394939cc4f89ee6cde2faa18e94e6dd6c9fa563954e0c73f6dcec399350bb1d8b8739face36e1)
(b 81
(b 175
(k 0x7db1c638c33ec8ab94ab5f12b5fc1c8b959d5893afe7a25d3e30e56d318e38443b1ca496356ef2342ebb08de1a3ac63b94ada5ca5a8cde3954f1b)
(k 0xfea30a24a42e8c45ba763a6f32a7a50ea7146f31a61d52e3ed3ac31c23ec4295752ce71b0f21cd3a6f8e8e5539e62ec70a5d8631c4e9fc9d91b698618355bdf53a730737d90d72a148e85d8690f61a56bb0aa3954e49de612437a758697cca044fe3a21f3b18f3f90917978d31c2bb25e979588e99995b864e3ac4aefa5b4214a37d37c744ba4ea73430d8dd24938c79d90705d72c8452cad275386989d93a5de612eb112e9d09713b2770a05875d13a4b90d72897528e12db3b21e30d1e1bc69b0d7e48dd261637ab398c320f5f12ed312f1b4f9c520fc11c38522e12ee1d2d765695))
(b 61
(k 0x1b7851639391b9f8ff9db8448dc26f5ca55e371712e26c53b950a34c9ab6e2e1656b49cc2a5c59b6dc230a5976874964cb8935f8bf5bd2c46d6e46db71727e36e76296b38db84e7ab2724e4b248469cbc9190d97966e2294769746d85db389736e2e81ae9271b7172db2fa4e548d8eb1a18db4e5e25dda46c5bb1cd30c353a5dc32b24e2370d2435156ee2257899a893a5c93ac46da948d8db40ab6bb3d)
(k 0x2fc3967a768a797b1c4bd7edb0b2155e6a30833a8c74a89ecd44a9cd0ad30552c8379542c82ce24a93542a5c5992f638e15d8931a7171a12cb8490b2d2e25c176425564e48656e1127242db70b2c8b94b3b87324ec301339eac87cadc22ad96194e8e119359b4c558b76d8db12a51b88cb292e114a749792f167274adc2bb1882ab8463b6c4adc2bb22e729ab7db4c36c399ece5708e5092fb69a74d230c4ba7c8d91b699cc638c33ccca91c49e3a9f4b9055d95434e2e3110763b2eea31c79b6c6da5c36dc2d321a1a6e17d91b5986f4ba1c9f8bb236ab86834a74de4bc1c566e16d8b3799cc4b836cbab3126a77088b8e12ea9da6e54286f23649cfedb1e63960ac713b70aec70a4e971c210aa7c9b4e7a81))))
(k 0x2ec63a371d25e2ed1b8e89725625606bb1238ea06206eb95b1e4ea123a40c5db6e4eab1b64a65625c95b1c52676db2ceef938c78da4705))))))⟩⟩⟩,
⟨⟨(b 178
(b 187
(b 95
(k 0x4dcb39918ddacb5df46b89fbbf6f471c2f75245d8cd4aa5a225e638c3fd9cc889551c6cc3b92062d38bc7967be8e51ded52d2d7a38fb1e6e17b8abd3d0366e24b3855bbe3653c478ef8ddace61f6d715eef5d8fb1cad30b3818957d8ab77b5e8e39486830b552aef6698331646ce76b2edc29122a4dd96142b7648ef1df8b1425f9fd492adae32c55d96ef11b30b5dc2a9)
(k 0x31c69870b4ddab5312e3236308ed26ee15d8ef2bc50d2c5a5deeda38fb0c23cb85eed50d78194b77b34c48651c2952c440b9d5a36c40b846e6c258f12ed5a886e24652a2ed6490d0e5869b44e6ce9566e14b48cd5791b7b98370861e896f237631f739c4d246d8ef6a8ef6691b1deafa58ef1de545ce73102cd0c97db6d965b43fd6d8db6c36e6efb7b8ad06d4884d4c91b112f74ab5432b25c236c81b5c6daac8d87db0db62dda6255c2b514f778b3818917d899255c2d5236be94f5d8d6b5c77b968e2c5eec976dc461859e7ef76d850bbdae1cb0d2f22d5adc6dc592284c1b6c4487d166db3a957356d74ab85cea9))
(b 211
(b 124
(k 0xc714940b845aa946390a245426156add0b5408a4a95aecd3d2664da5a5022d545929bd17f3763f76d46e2c918e60ee2544532ae55e22ab57e4a14a79a4b543b64a18949143451ae384b0e0fa351308a5494598a579d145b8b770830bb5aea1d4522bd1ae3877a1b6a5648c721bd96e8db2d4a4c359aa9)
(b 117
(k 0x52481af4a4db4aa95524b112aafb18842de42cd54a9925bf9119598dc4d24f2c517e16ed7186dba890240e92a5)
(b 103
(k 0xa711172adc62b1c5a692a89491ef519ba56db22f1512b929ba4a5b703)
(k 0x4546195f6e883738c36dbec768c96dc0cb38d536971a4902515895eda4618fb192db7fa061e437a44a4a1424e22b525230c166f4825b4f2c5708c7236db0bd1cef761bed151b703122b692b79893017992c371abb86b62a2bd1c2435456e94573ad42dce59292907f77293110bd48d85c2c5c28295ef492fe384c1bdea3710e17b886e0fd2c4af6d2bf185a29ba142dd22ec91f632ea23ee92bd869252843ed0ac92921bd225a5491235130af5da40c6105917e415eaa4549699498320725a8879aab254a2364ce8a911c3712c22249993320a477a56cc88abbcd1439d44f3252063ec39f4543496a9172aee122a52637ab176948a18d82a486e18887952cac70917292ff8d86f152e17db2d8ad7))))
(b 205
(k 0x2d46eddaa5a142dcd742d245d851b6ca5738451f6953062cc6dbed1b92ef436e4b8d6a8cd1ef5186d94c986bbb53fd88b1c68ff2eee11c23ef0a3877a2a465ec773830bfbfd2c8d98b1a8c9bc98b236c9236d7dd91ba5bb6a36d12bbd8665f6db152e19f89fb16da6f4adb9465d3e1a22f5718e2c52abb0956e9af472b6f727e3bd362d58e186fb58b6ddb55)
(b 199
(k 0x1e6bd186e31c24ad7609477b1c77b2ed63745fcdc5fc6dee4943cb9db6b53721e4d5c6e8a1e4ad9470a5d2a472261ef32516739273694a9676b4c48cd30894a5522bd19a544a3de4f214b6129e19b8b2ee95f4de5222646ba471325de8bd2d3b30ca0e194af52a2bc62eb67392dac5f95b8dbdc3c8f7489e9a4b6f1ad51ada28f76b458b8c6e91b6bb352a2556a3dc2ccf3496adb49c8599f7394a845ed2c4b369252c6b8ef72b34a89ad44b75530d)
(b 217
(k 0x454b1bec99a362d5f7491c259c77d1d6634c8d7d862de59330f4b7555259c70ccca3b94b19c61656a58d8a434a5a0592fbc2871d3c71c5c9c91ba5e2c45f5e46e96d73861c638c8b8ef6bac463b1d7d9e936d2063ec95d6c54d3eda35cdd0c2694dea552259d32d51aec5b08953322457b8d3322059246c28f9abb3dd7aed10a1f466a570b6db4ca46e999e49fbd687edbbadb694b1aecb1f61f6955d9856d8d756d52e1628a91f6db30b4b29ecb193173de1a35c64ac4b185abbc7dac732810fb58d24709476e8fb58a55db55)
(k 0x6e47d891f4da42457b512721e6d2184329b5aa1debd122491236976ca46e8ddd6b7235a32aa54a244e72b4b56648b8f727f67ccaa61a162a4849cca05db5516a9489fab459c2969a48cd3326e8cb66c35536d))))))
(b 160
(b 167
(k 0x35471d843134f5eda5512a2686d2544c5da4ef4d1aa2f4cce845ee2442df6d21aa52f1abdb29a11ee52fd3af3aaa9a6d0c6a8bd5a5da1ef0538257d7b69d08d50c9a8e1428f1a7baf4f4aa69b3f070e14ccb76da664dd061ccb24708f79faf5da1845e67ebd2a7256a9612be6afbaed0a6b0e34499036d13f708a3929e4b6aa58a2a454b2492857f56d75ea9435d426acadd8e4a49732d51562f4abab7255f94359cafd6daec5be8c712e3bcd0b5cc20c2d305352b5d46546aebd07094d2e7bb569b45)
(b 176
(k 0x39d891ee0eed52d2db1eecdb8ac23dc6698d7bddc768f7c6d3ea375191869693b98529f5bc183a6eabd302f72ef25669257198530b2538ec25dc428f71a97b6921a5d69ecd0c53cb8e937d1c638c929251a85bc96eacdbe8d781ad471a3dd2abf33acd5a9c10e766d261a5249297538b51b49dcc58cbbbe0dab650ee5a4bb9dd7e2d2e92d22c6efc538a610e1bb8cb528b115fa4afdaa32c658d58b83d08b490d48af46485eda61a5fd6a4b1d2c2824e8448af6d277bed1434dda3342959687196b7748b76f8876d9432468715eb7066a05ef8b1a65dd967d8d37b866d3dbe931b62df1357bfcef4d)
(b 174
(b 183
(k 0x3ecf49e42bdca2add35b332524f217b6b4890d196a5146c554b5c18ee1a48bada4bfe1522199baddd52bf17a3a5aa156e9ad863d7c34df77716da48b376da56231c63b7e7e5ac58eb44b8fb51af4b58c5d6a92791923ec76ba4beb1d7a61175528c5b6aa5ae6b4629e442aa43c8794b8d57b96d54cfdc2314cc9b4b3d243b8a16a8698e951a1522bd0d7868e1b6aa57fa1)
(k 0x28c52b5ca9b1430b8ca9dd435ed62eed7d082a68363dad95ba96b1aa66e2c70d9cab8c5b1ed6d7b68e91af6f0eb8b94319aebbfadc6a8d5142bd18aa96bbec1aeeb628cbc18d7626ea2f4a376b1c62957157adb1dae71b86fb4928e37235d530dba94921aa9b695b30aed14975e0c48dd471985d9848e1463d6e563fc7bc8ce1197ad8c7b5b5eef25256496b6146c538375bbaa6fb51))
(b 168
(k 0xc541438d8a2d477b56cb471a639dd6256866567f5116e56dae335d6315c21aadb0e966c36ca50cff22e55dc255cb63bc77d5f06d70d777a8c5a8a16a8615e90d66b7c508e3868d77698ad30bf6a90d668d719a5116ee162baefa45cc1b5c668d77686abadc38b1c2335bf67b6d24c2861dc90d19261d08eb5486be3c1c2d524ac73cdf43085ea8cd7e15da376dba10b1769a130953995094317b6b29e35eb6496877da895b2b6746925ad2254b5c5f8d356cadd7d6b6b9571376b2fdc3a1628971daeb2a63acdfb5b867f45)
(k 0x1851537517753eeb712ee56dc27bd14a58d72eea3778a7b2dc231ca7bbdbe384b99db51b6def4d2a25ac6db171a177a8dc5aa3b474b543cb14ba98acd38cd98d3383753deef510a36a8d53144a3bc51a948271d86fa5dcceb14ed2be3bed78d0bd748df5f92357c52984918fbadd5dae0f21e542d577df68b25)))))
(b 154
(b 167
(k 0xeda6cb4bed0c408b5b545ae8b4d5e85ed0d2a332e554d3ca898d2a6e19c939a5876da4a5d96863a42f6a32da6c545459647c708d3a98d7afe84768d35e8d76ad368a53cd6d2e7219a336bee915e544bed16bed799c0c5a712514a2df46ac0c71b86be634bb9775eb56ca3dc649d566e14818d316e9712acd7496770af466aa69b37)
(b 174
(k 0x554a8adceb2aa12f6733e2db6957d7cca8edf7d1daf032fe8a96909e26d2e5555ecd8194b0edcaabca5b4e8e684b4d149cdb4aaaef7dafba43c96d718a2afc75cfebe3aed6e1)
(b 176
(k 0x1712be336937d31a3856b6517f4506a334af8cd91af491b25d230db667e2a5d46de2d6e32dc34d17b66aea2e37da88d517ee151e8a50cafa4c37b0c4badc66c8c669dadb3869b112ea16f4d72a065f46ad342deeabe8cb1a78b27ec9a6e0dc34f)
(k 0xd50bdc8d34708b1aa8d534ee1a6c44d096b556e21be5c5aaef1be2a596e1a6d3ca28b717f2330aef192e9a69491aa5af43450b717f15728cd12eb32ae2ccabaff42e5145b3dadde55c285dfa151dd34d5e9652d73f2d74920653ecb451b6598db2aeef728d3152bf17f231a703a7d35964fc9fdd4a3d14818b3778e56dd35db2d0cb6b8df2aecb778a935acb6d84fdb74d207470cb196db818a6cfdde61d1570dad6655c52eda686be2a4b18cdd09ee2bed6bda6c8ca6d1dca554ba95f5175ad50c5ba975b5e34b5db466a2a524b58c966af465aa5de34e0661cb5af4a970d369f39))))
(b 187
(k 0x1671ae5adc70316e1aebd7d8bd778e381d1cc28e52d6e35d46b9a7675e8bd2af6b396a9659ef231d2395de5a5f62aee528e12ebf51dae25dc6fb1f62cdae29ecd71859a7c66afdcaef1ae2aee5167bad3f425d4e56691fa3ba57a3bc77acc50bee962a4c3c8c74d3c54d5c3a69ecd0b77296777dad972d2065dc778a97dd9e5a3dc54bee872904bb557a5a59a12ed51626f17565b1e220c74992d5b9afa3af5ca334c1adc55865ebd7a3dd6f8b12ee7171bab269e35474d3e0630c65b1e4617a9331c285aad3192255aae716a12ecb5eb94e1b8df737)
(k 0x15566ccc92cac9594b75c0cad98b6691f948df2731f312515aa25eda19b75becce9e3ac5f6d34f1d733958a7b54b4ca45d692446a271df66ee925228cdf3ae56ef2462969237491b5499df68a4e4968dd17a71a1da6fb1c679c0c2be062f65ae925aef35ece30a376cb3927333a58bd2a2c91d2cd1de17efbbead48185bb95d2c52663a6923eeca0f25e7432da2b564a4dcadc8c699336aba5ef47))))),
(b 131
(b 175
(k 0x8d3ad811a7391224dd3a34c69de51ba52c63eeca4bef22c72fb091511b57246fbc08ff12b5bd86729526e2aeeb93a562de2e5353991d74a086bcbe2f4512e5ac37c8df6257492af6104d09ad7b08751168dbce6545979611271516f1748e72c5)
(b 168
(k 0x50477945adad62b6cb938932ae762dc49c9d870f26218aa9524d280f732d362df67a0d362df68b2f34a5498d0df679388de04a9b7a364b59c71a59f4b659897910ba12cb6b2f25e65e1579b8d89769df68b1f18a47eca48d1f23ed3b593f31462b4c4bc7e4f39)
(k 0x49c9ec8462d14b58c593ce48f923558a9c7dd6365ca25ec52731f698d91cb3993a9c6b8cf8a92f25f7b26f5f8f9632fb5f9082859f2f15b46c3cc4858f133949a633793b0c9b88faac47da7979891b9e977247572424c68a60e7b1bb591f25f3925e596724f6435f4b89518b3d25f455493f3648f8b5aab1fcbcc47596387cf4b5ce64ed12de9894f2bc87b944e67f3b8f953282eb0cf526431f454b3a3f3718a9b9559c95d32ac59ec3e4ef324e4fcb1e665e5d4cc8a0eb6eb2f167a58b5eb69e2bca9c6ca7cdeca49cb3daeab1f31b4d988baa14eb2ce52e363645c5b31b31f4f9bc7e8b13)))
(b 99
(b 181
(k 0xbcca52313d94bdc6b8d78b8b78d8d50df7d94842de64e25ccadde626742cf2f7510b5d3837d91b6c4ddea9c8734f4cad761e43e625f45b96393a970f2eb3f94bcc91a726942375a8524f951614fd165e58e531310a2873a39ba51130e21ccba62d1ba5b0eb68a154d2e667a343392260bba113b27d2d84cc855d2daeba59cb0a2c60f322cf0f49dacbb9a534b779788db0b4efb2b139246354f357ce8bd8d7317991ccacbdc8c45c1c89345caf164ae47bd1aa6659b2ee74bd92716e39cccf6c210a5116b8a917d2eb6f2142792d63e9442c72f37a346a82684df68931421d948e4ea3e9572f32f19b2468b1cca51b99516fa3ec4f62b574e414323d8d86bb35)
(b 111
(k 0x2969cd745766257e7257d5da2f74def14d0885ba95d928552262370f1ea849b8778d95f95a148f8e79787395a368bad0a99c854ce6bb952c259d5d14f2f9499d1e7292bf2f181afcae8a57c97cdceccae921e487b82851aa7d21e6d9277989795a36637d1e64fcc496b73ceeba3545495d42b9c288e7d29f45dce61672fa5a369321)
(b 81
(k 0x17d2fb4b39a4df224df0254c7b9a12977d87b9c93cad1398d749795d1337d94d8447e4e47c73cbefa6948f91f7391f95df663490e78d93bae8f3b991b2272f1eb5da59dd29e8d92f9294f2a4b0dae57adaf89326487bcc8f8a79ce5ee7063b5c63b4ebf2bbed14b08dcd85324949fca4696fb0f7984c5337d07a5f4861cd336195cf4dc9951a19486a6a729bed766229f2912f8bd17022d72f14597927abdf6924ac6bc9c9196b959156a8a28e73a4be7bb915249da524e60e47811c8514cdf6c335)
(b 71
(k 0x16752d252be57ee20f6ea2d74b2571bb0d14496f23335fb0cd52126a497122c2dbb88a5c86eb3d26246cb090caf9a3b0ce68a4c494decafce4cac9eba237896567a4c48b92f8a9bcb0ce498c9e6a29735296a49498795d526572790e947d9ee799e25c90f3dcf33c497738971e9392bfdd42898cef5a36c5bb82859e93d276a5d764391296584c0925b0ca66e4ac94d4c979a24dde74b989a52bb2b296577b246eeb31a48b70e79baeb2f2f2e6ca4766bf2ba28af15e2e457a2cdf670d7311ee5ecd6496c234696b79e8ab22a52e5e919bc3b8abd757e1dc91acc57a7f020ec2bee66f6527345a148a87bd757e48f034f1264de5223c47ace5eabc9e6b7d)
(b 61
(k 0x4dc958e79bc947dc84116bb3133a03c959ab4b86f91e26bb3915f53879dd6e203c4be26bb3d2ce3d65252e621bce4c9c90cc6924bcaf8f593d76724dd2f2d72b2bf392726b5ea4da2895b55452535d25e5ae57799a8f1313ad1899d9ad97855938f493c846a6bb359ee94a98e72574f1324bee3539895f1818fcac47db64be5731a495f129afeac5c6bf7f14fafd4c6d983638f3a994f979838dcae8a53c45a1d952962fe9e9b893d26ae73179ae86f928cf16757cd89124a730eaaf45893d2703532ae516d61732f69cae6a52c878dfa9ebe22e5662e6a932ae78b5c9a9891c8639f4a59cc8f4cadc9a96b28cc67b7d)
(k 0x13d22ea72621d4de55d4f3522ee70722cc4f893c0e0d17378930ee395393123f452af3573a14738c0931fc9dd4e24d5e31c515ce46e567713d68927958d79ad5d567d2562ad264d6465743ed25ce122770ab3bdae6299))))))
(b 107
(b 181
(k 0x4dc9be3c59d5e8d92f4a5fe24e9f699295766f1308e29cb93588547885598a70a759adcfadb12a1eb6b34b7912a614fb61de8d92c65ad43a51f6ca37c508b76f87d26ef4268df3ee96fa43c93997d2d84d2daebb2b127ab957989ad16ea1b092b2e74a61d391b11cd752a4c4e096b95e94fb35)
(k 0x49492a9b2f25f4907d7acd44a847d7c9cc7dbe30f35599355c87aa449ca62df1b6b32f2b9c887fa3c9ab7c3e87d9aacc9892729b296d95d9aae6fa7923224e925249de3ca4df434e6f27539814849b965b093baec94d2d24ae8738f8975b95d69cc5ce584c19995ccc626494c0d74bea53612fb3123f49958b749455cbec8599f69f4b09613ee94b1894cdf32929314a702456c35d9aa845084bcc4c623e9d29aa1698a17a88511e9d031989819aa849ca6a9539975578ba937becc4af8555b8a72597d166f5aba334d3eb243b8db0fae7599195d94b13e2cc97831be6392b5792b4b87d6dd5c738b36dc663e1424b129358f244c97b9d427317636caa5877a4a4a5cc6fa2934b909f56e0c7c654f5f4ac53b6dfed9))
(b 75
(b 179
(k 0xd313945a4c6f8554cadcaecc47892b30f169896f9115237c30e4a2ee57652bf21312dccd56e59443dd4a4aea1a387b28551a365b0e96ce49e628d175d496b5d6925d47596b2a92b2cf27b29370ba939ae96c230cd295fced842e9613eadd31c8a846f937618d2c3de65955d959612bb9d9ad04699532bca9c3caf89393cdd8643cb5c9d37799252c3a524375323396894125f612bb899ad54d298924f394c837c3c42cdc54c9de65765618946d4c9c8c7a6cdd8663426f29aee266ac9)
(b 163
(k 0x12f25e4c4366a755cbb4447c9294b8fc9e625aca9d2c65ea755152303558fc9e7ef30c3bc88529a54eab3fc793fb582ec7d5393d7caf92711ad9a4cac469572932bd292764897dbcc0d4eab35)
(b 195
(k 0x1271433711e4dd4253d7c4de4a4c498e4652f326257e523667235b39a0cac93923283372475f61891ce62605b25799573433995f749b8a93a93b2f329227394690f26f2926f396c893bd6aa4dc5b9539dca49588d61ce5938918643e824dcd5cee4a4e4b3cde524dcf3988b0a533b24f391677a96bb0d0657a512b989611432535b392cb31d2894eb4d6ce49cd35924642ace6aa99132988ef16e236c32b26337d28ef5fda11f77922e54e478924739132509ad24fa546d86aa2ae3926fb12afa119d1cd8682494a9c8cd0955c4af2e32ded096fbc855c0ca4c498b6992b7fce59335)
(k 0x43c47d77370f78f9378c8450c93eece52f33023dcc99891f9ca83131ee08b8194975a0899191aac7e735f2724e5e24ec2291f63cf339aa9811ef3964e244c96522b445ceaa636624dc37be5c0d546494faaa864667464a865335))))
(b 163
(k 0x344688cbae8d12ae94798b3d26562bbb19aa849a8e3302a1aeb245390f619a53131934a29689274ede61a597a7d579ad54598a13e931aeaae604c0fb65e193790b397dbd52276e32ab2f1926e6be12f879f6ab5326252e5f7d5b92b09a49e332f6993111a09aa1229a503b8dbed244c6974d2969d87d0aa55cfba50c3bcc665e302c39fd563ee724a664da1b48a3cc8fcacaa24c64a5c988a721e93aa92ba48d455957508d11b7993cd2f1f156ff3e91b2625265f7d1a20a5561ad3e3cd669715621f312beaf4aea7270e7a58f3aa830d435322aec3989f15d167554f9cc68aae7e25f552ae92db4695f2a75d21e4fdb6575cf3112bbed250a4ec9dd74c491f9d893277892ad547992f7389395d2552d9)
(b 179
(k 0x3cc64927619899ad74ba88dc89752c39150893dd47bdc592a09f46face514baa356e6b92524b452eb99293cd508df142b71e65d418d8542d7c89912ce4d5d6824d4e0a6b251865d46b27aa9d4ba8b72ea85148d137c9a839b7caa2650ab728aba90b314692b0c7549bc3eadc95895adefa30cbecad2e0ead7548d793a6a555087d11a29cb34c935508231bf6712bc3e2479dd54d3e95592bd)
(b 67
(k 0x1742a8bcc4e8ac90b8c4e8b410293e8a7af9197981ad144c9f592bd2725f46d4ab393e95323f31ba937296325424c6fb1fa289be74b0a84a58c3e766f7d8cb9c9a9c922649c53dd1619ccd6822842257e509cc9ba1d9226f812568c94b5366212359b6e6b7d14b87e4539738a711c95a849c94b94bccb095fa28afe867248c9ccdd61a093751495cc4ccaf32913189ce48bdd1928c9379ce24b0a568c873989279cb9db35d)
(k 0x4e48c9ea2473512f8cb9cf37d1fba294525ee724735be9bdc8a84ab86f1eb8d9193530e5d6466363e3d9c82513b152c75ef7a0971272af25f69ee78cd547a975ee8bcef49ce44fb411395c84526f89173351e9422e463cd6821bc3cc94e6a849289d3923d9c83d2c2db9ad54a28b39adf5ce3fc46945509543b8ff4492750f743683da2a72e70ee4f93759e25b35d))))))))⟩,
⟨(b 127
(b 181
(k 0x62c9d9ae7b12a36e1eb32ee5b5862bcd5a5cb36d8a7af8e91e454ec2af0f2d357e6b17156978750a36d4d4a97b8a70a139b0ca9cd5a6136f76d89d31c63bdc54e1e0f3517babcb891657b6cf62bca715e54d8751079ca9a6db4d4a9d7d2e29c5d6a29cb0c378af428f70eac354b6c2a4aba87073572c8c5f9152fb570b345c3de61668b6d8792f259e0e6b271923255e1c5a63c93f26e0f335abe94383859bd173a21fab2976315387d144fce4b38c3648cae9e733fb68db9eca4918bdbe82edb450df445d964edf648dca20566a913f94abe286a29749d4e43c527179b17249d035b06229cf2d36dc6c5d845cbc4eaec4ec9d8622ed659c5ddae762a63617b532c32f1b75f0f223cb0f65421e62ed32be69dad2f2b)
(b 101
(k 0x16b1ca2cde7372bb59181c18d34befa55d3bb695f5643ceb239713374febb291665b4b6ca6961f72f2e32b30329af95f57525383712bb599bd143cf721335f2571bbe8cad7c949758d95faea2c9d897af87f8dadf12257252571bb893722b2f18727accf4f493d13be6d745992f6d2a9892e4fa2047296d3ea2c43abd5236c94a2c59cec9595fb6abd0a4dcb6cbd3b191aec9c4a7124a5f62ddcb5f3c8f734b5f1cbad29627d737b895e26bf6d4ece41ee523c93762c7f26ef7578b91f613f832aa049488f729157da8427b4b4b9e5a61435957493de49bca6766a4bfb9427ef2c0beebf35)
(b 81
(k 0x57cbac94b69b1becd469cf4bea7a48e6a2af5f9293593d749b925a28afd5d279e92715f152af239ab949795daf8a8ae66e4dd57928538974cd7cb584cadefb519ec6c8a9239abecaf985a2935ae872d7c9793dafb5c696fb2334b67b095f704148d0d7cbb6d1a52ecd7022af7d0f3288bba5055afa6491db44ccd6b329)
(k 0x12f0778dcdd2b1237292311727aece44eebb292ba4bef24a78295cd473923548a99283a953613135d94872a446baa67a4dca58b32564ae4e5daece425ebe4eebb292d6394ea2d6754988525e755bcf4f39115e2e6364d4899813389169d3c4897a4cca4d795bab9175cc6d2e4dc5c9b729247357d95d2bf250cb9bd1448f062a6bf3514e2f552236934c9271232540cf5ca4a5512ba4de5e4965218f5f95d149ba57492522f2b34a6a625cb3bfa57351f67284bd5e3646c7164b89409254c89931b8994cf4f2126af15e712ea57e8a46e4a34cababe6a8117139c73c6d66394b69239a9d51757a44b588bd2eda46c8dacc4b925173ba64a37d))))
(b 112
(b 181
(k 0x7244d8f4a481ecbc5bc8d1a4925e25e622be46712da1bc9a2347a9ace4ba8f723775be97329127988b3918ea45cbecc42a6af37c8c5f65f27249232eb273fc89c6c469c6c248c3d317353fe721bc3789f249575b8a213f3114475166b707df4d2a633594a4494a6a4a4f25841c5879507b7d093353a89ea448d91bbe9c49ace50224638e54baa91759889f246a9102b3458b71668b31624731ba9e6e21cc3c983919530493f98acc4f93f59c4c4fe524fe4e5f4aee5e46f7578918ff94bdebe5b4299493c89fe2cc5d8e1eb318e94881b0c4e3685)
(b 111
(k 0x1492735d14e2bc94acc4b7d11f5b95e2dd662cce22bc5da7d92851061368b598ca974afce54e2db393c839c7c972b69f0e6b327257e8a9b42a049f8e5738a2cdcca92342ce5925144592fb696d42ce502a9)
(b 101
(k 0x971f655e36a712e99181af96e2044badcaea524d672b94d84d536f72e49e95d9ca055e4d48ddd42ace45cca54e1dc552a62de7a6a68b7d16f354c9e43e93d26b892e95d23622ebb891f7594c93d32f374fe523944c954696bb352ba23ea61e5022bccb959caa45b93220d52b88e5458e516e97af89f1279e93765ea6f725313579371073d5163685)
(b 71
(k 0x2dc7d8b77285904b3159a2c988a77d92759b4c51491ce44a4e4adca66a7f9272fb2998abca293dca8a9cc437cf545bea431b2ba2dcafc8e722635d14f3d0adb96722bb679e9a5a2eb47a2dd4516f3d15197cc4988b7a29312632707ca6fa6545b94959b8d392ba48ebf299a9e4598f72cd3627cdcacd162dcaea2c989e6e222c938f32bb273cbdc9193f98acc938e52cefa815789b4a4fb08157b96be4dc59cf4948b79ea8a98df63685)
(k 0x2533f12e0f4ea485539509128a144d89b578c74c89ec6caf2627109299429370afa8cd42ce2e59cdf3d2d731488e326492a5e544adc966a2dc93b8c69d845bca67a2668a910a226a4dc72e546d022dcaf99c5bc6c7ba2d32852524a53e3dd323b49ea647ba1502a932df4af923488b33a891929759892724e5d4c459ade7a5b425087afa1652099c4cf4e68a33916e9885ba667a6368a5505d0ff409567a57c8fa0673952bea48b3c495f9c9834c8aca665335d2931604afd14739c438e2421f259e92f98dd4599359285124eb39eb8c1cd4e4f62e16662e92814c4feadc6a5d6ba9927a03e8a5e66a1d4a24dd314cca6fa79)))))
(b 106
(b 117
(k 0x951321cd92b327a47d2e4ddf61ce36678775d913598951e28d57861a5d72792d63234f5d8991ce8d59a4452cde4a5356e51a2e5929d)
(k 0x33ca5db49c931d5898c6ce65b6563d1924e6da5b6529d19e52e3695c8430c4886e5e4c498ba4c1cdce645d3e2375f95df4ac86195e9b9ce5e2839d123a70504aaa7979749b8559ea62998d92f2ff3719229ecf392a3318f8992a3752da97ce4ba94e52cb0d4d87419189926e731867926e30e82a915361b2a2528257d864bd6d1335fbe954566da286be5b6829d948266a32f2ce5d4ba27b292ce99d3838ba69f4b9094115d64cdd2125f1529e1cf821749ba66a7239abeca98fbb391759cbba7c78ba65e4bd2949c2536753d06365744cdf49c85594c4c52e5335272e79b92725f4146c9094128abd2abc454ca656cb))
(b 100
(k 0x524b5df43c8aaa11ce1ee5648ca11668128225cde285172b13954b9d0a6b4c5dacaf98328df446ea2a11caf94cc3c899293c8bb0915dcbc95c3c53cf329a092f21ef71d24e4a0ca6564ae1e57e376b1e61e75f3cc7c8790f7c929a0ced2e4dc2666f290499dd330f0799bc7dca46c408a49a91323e6e5ae1e7921ef9598e5214428f91c92b2e895739e44b8733c8f342a05b2b7116be9135084913572a8457502d99b93b13b0f2572f7c891103352d632e6f9dcac9196b317619795b94c4e82cb2362cd22155324dc799724ad561bd769727a4dd3dbec6ccf22a799398992f26e55e5fa59aaccf222c929545792b4d9e5b2e3)
(b 94
(b 132
(k 0x297292524a6831b27b211412637d9b85d6631b8a97d26ea78f96706b3d2779115f4f90d448f890d2c94a433b8784eca66ec322a53d411ee9dcde5335)
(b 117
(k 0x12f4543b92b2ba9dc5c9d370e24885d2cc289214abc5293ce44288af1e2654292f15eb327b1b4a4f37d08dae52e2e457acc89c6cf25b495a6a7b4eb24a48819c82be4f2116d42ce4f2d9)
(b 102
(k 0x8124e9b9179f9838795b2274195a2c9f94b2435123ee7878d925243ec3419593505e4a4fe859bcec7498b9594114142d4493cae1e9d23e1fe26215ce4ec9e9cf0f2432f4a6964ec9dc4d0f22643ce729a0a4f1b)
(k 0x12b253371d21e4cf712573b2969ba74325ce484a5dd43c4f37d469294fcf9b69895cc6cbe929459219d89b8d94b35b392bb271f36d4e8af25e8acecbcc6c9cd040ba8b59a3646e8351272486da4870648636e72620afa5d4e525f63e504adabe4ef32fa8f983b59270b69bec3419dcad0b0f2625f6424dd6b8d9219d897199a0cee564ac3c4e61e5b36d29e22d0a52d2e515e24844d9e5b28d2a21cf3a1c438a14d2a46c207389c6eeb419792b262c3be49f88d978a2cee374b33b378f9875744d62ae526ef110215e853cb646c92f9a89d9be57419c92b0af9f8cbb0e1e59cb3c4e374b2763dece5f6c33716d788af14fb6b250a1ed2243c87d4ca2d64a7dac1f50b6710b753cd0652b7))))
(b 118
(b 132
(k 0x854d4619a74e8c3af84eb0e1e2dccad7c4dd6f359dca4c595731367a5c84a99839c94b2725c50a5b53b51a089be6e6b231f230cf987807578b79bc7c4989ea4c9e9419ddb54e1e44dab273131bea8285282a9a89a31b)
(k 0x80eb4b8df49bc8c4dd3153c6c9aa6e5accad642fce75f29f359194b2275f061d2e83231eeae8aa2baf342857bcc7bd7efa2bb3b1275f9acde5255ca5c6caf983ac98d949452ae73becde3eb70fe47c9a89dc1ca66e49ca587f89ca636cb11f23e795b8b726eaf9579395676264ca95f7b89bbeadcb595f7b97a4ed6632d4255458cb0998dacc47a849b9534586faf9618d8979dadd221539bbcc2bf2761a3d5e276e712727ac9d69372373dbea644594161b2d522b3292c2676533726e9d95da99372db1f13323afce44cc9c5b587414e88d2fc57efa48454e832345d44a295f9cb9c68e5234eaf938af8fbcd0b0f))
(k 0x13b24e33f06324aec9ca8d0676276a735a47a5ebf0f2a254491a2f062434b9d893126c91571fafbec8b8c90c34c8a73dca44cbc44cace1e26cc18047994f749234da5cd2861a86524be42f125e17497e951ab35b89926f2319230cc1cec61d769667461b26bf293723133bd38a1a7c85f69d1d23a4619e65248c9ba47294b939788972a6f124e3c6be546828f246af941a88aec9c57e4e65ea7290a2cdcb6d2e534179a161e30c4d6c33f2bf3b10a22eda55e6a50697232be53c7c3c885ba93516f6d94c85f6af))))))),
⟨(b 83
(b 195
(b 193
(k 0x3a45f90b44dd2e3162326d23fc49b244ee1ec318915246c72763ce6f0f40c8dba4ef5eb7c5f91b6390781879d15ded925a1de45146e98990f1d323619233bde61435749ca2c1ce0cee06d724e3bc919659bc1c9bc2de62635349e065348aa6f1ba8b3c2360e43dea2cc9beb616db)
(k 0x11b2373f13e2f62628637671bef719233dee46d5fd6c2c8794b9897954e1635ca5d9cf717e4adae57dc6515debd899692a73111dbacdc5e9ef431ae67d2e362076919e8191377d9c5a60635e1f4b1def79ddf433d822ae38e6ebd52e26296f51ef379394b8590f59c67d2cf79dd949d977838f524ecf1d62c4c16b8748c59267abc678e9238cf4f899b4867c1ddebdb38f33948a907879078190b77a36d72065ae0ecfa59231d2c9192e523aa8b3def4d))
(b 187
(b 145
(k 0x53c6dcdc9bc3c3461f3f0e9688f3678f763a5e6ddec30dae2b59217bc36892f12f6dcff1a1ae59f3b6927f8da2d7c6d8e91d2d136ed343)
(b 105
(k 0x594b4c9c75903146e9839059386bc9d5f4b0a36f881d14e9c6a3647e4ebd19e5461e395d263bdcaf88f3a9055e59a514afe35ad35f619f89f93f15acdc8fa6a32f)
(k 0x4bc3d6771d44450e760d5bd1d2ad3093b3eda47aa820cacd97d44b596b7792346cef6f92f25f031beef065af452c23a438c0ef21c438e74a0e56a252d3b0fb2712779d848dbd6d252c8dbdc79c9c9f9cb6109bdedbe710e24fd511a8af334ca3a4c2f527e5459b2fc69412648dda497941b4e74818cf9f9035093f23b1b6fde68bd525e5e55a584988740e92241cd21c44890734877ba452064fec2991d25698493c771a5ec649af5f32233e5f030c8ace0f1da2eb4d087dbc8ad0727d18699b492fa88f724e2865ed71eacdeaa0435ed62cc678cf748ebc314636c8eb3d7f3fea91d1338d1ae8ed175aa9)))
(b 211
(b 145
(k 0x12b37a7d296d90d95eaf365287591a236491923ab8a1f6d0eb250c6dd5c6cd2c286c72ba0e94959ad0d71a3d9a5cbec38d0f5a0899d4c50d06ce3246db648de96b233487b45ee31ae93be97691ee3bd7a3a46dace5e3bcd6b5c95b3ca9b446cb6cbe4dc63c6c6dd7c67bbd1630d4345)
(k 0xcd50c6cb49a16099af719251742565c61859b2f2ca41db246c9dd94bad059a8120e40cd631d4641d7e2b307257418788db05de2fd0f246c9728f30f7799acbf095cde0e97c3c74a8cb590759bbd9e43c7989b77c1c7792f4ca8db220fc11b22feb41f5de26dd241db240d6679dac47e0e41cc78db7c4edea40d82a16b969143412364c6cb8d042829409078228cc3756690326ee93bc6bcec3b89b7799f1b2865d66254c3ee6477e96b2b0cbdc6bd13625e9b778c15f8c97289b6d897a6c4bd3741283ad17a756b8d71b6ef18e3bd7a330cf779136b97c51a2db2a921e40d8d989039d8e917e10dd2bd3de262654b26f612d3452ce3a57a33def318d9535dca2de4d4963a294bbacc65ed1))
(k 0x46d991c631d7b612a6716964fc718d119ebd36f145e9379795fa7877b66960f31ed7e7fadb08cd26e4edebb91de3366e1b67fc5b4c2c939677550b2163d4ad5e98457999a19059db46d22f467bdc8e8691debdb38cf7bceec22b48d93ff2bdca18ad1ef3f8daf6a39527641da23be1626e8141c688d1b3cec77937b3c2d5e26f3127e57e6f270df819317494377c4c4de1f0b14b8ead231e5652e1e77ced7a44c2f59f0f19eef7b93726e50cb9d4f52d1263111021d2af5e883d7da35134236e1e30466544a5eb4be4adad1fed19fd865f65))))
(b 187
(b 67
(k 0x36c6db2c45b4ca284c916bac11ca39472966ba26d85408e185879189d693417e8b729647d54b24639ad489531c2c73a98924f832066bd2c698d7538d78e9b785408db27fd51b621dc22db190bf516b9d45b75a3851626db635cfac9548df1b6bf312cb11632c30d15b6c985ab4698e55f9111827d6f8c71ded75390f0cf4d851c8da7271a637d9f0742de64fc6796369d745de8a37da626c8fb7c459f59f071a64fe8b2f81881dac4591bb5b4c34e0e3bca0ba5ee42eb2dfa1893eb4b5859c2985b0af24ff23451c21d60f5d8e93f317232f34519e6cd36578e96f96b0bed31d2504f6df21ecfbb941b1867bddcb1b18bbccbea2bd15a1848eeb48e96932df57acd)
(b 59
(b 95
(b 195
(k 0x54cc3b4c30e473724f3b35f1b1ae40da707)
(k 0x1dd1424bf62ad0e1938d79782539385153a11c209547893ef548e91d6b6c216fc1b0f13bd13f9394b978c5cfebe444d7bd93b799232975f26f7bc899120465d9e3a43c28ec72f29737c48b3c0d2f1c22a6063863b3fbc96f2c674deca59ad97c0e6258c4bf52bcf56878d15239b43153ab26e28dd37f0452a923d6d4c9791b8fb2cef6f712385531a2d347c3465ee9bc8e52c65febe4def6c3282f30e2d11271dc88e13bc7991d7185f9df89b1fa6fb191461ec879f49190b3ed7ce1937c5a47896192321ed7798392fb07266f535249ec259c617af560659c7af550ba19071e7e921f0b68da44dfaa31c989dc98d5c75552b1b2b418d8c8f0c9b9a9e1e349f8d134ccdc48cdbcf565f51))
(k 0x42c32faaa931ac118919655ae95d549270c488aa5821527d3d2054fbc90b2166f3ad68a744179259c9383fb0ea6564f763916ba15eeb25e75b4c32db631c9313f93926c3bc893b0e46e11b66b682284ace24508c35be23ad97b5d5236c36e5ec70f72332f7492f6db0e1630483b2c2a30f61bdc4993f618cb6bcbc4bea64ecd6cbcde54c9fcbece4be4632daee168ab40f78cdf47592f82ab5a2cd))
(b 103
(k 0x1643086797df4da4ea914818f5ded45422fc395d2c30322a38df4c0d02bd0d25f57ad1)
(b 95
(k 0x11b1cac9136cf1e6d132c918e58791b45479c8d9e34e0644464b8dc234ddfc32a23a5ca38456c0dae26d03698e320e9b679432371d658a1e3481d15a36b1c23dea22fc61b848dba4978978384351c0dae48c4cba46bb84b583fc1d2e28cbf03699152f32f11627f66f31461467d83a5f031ee3de826465f5167a841fe22077839bc74a22431d221d4e2653e5f3957623f0742c918e1bd8df1b1c22659f273bd163a4699d32319f033bd461a27d11e8126491c441c48ee50a33eb3d5edf20e35eba32c70b8c1fdc2d10a17ab5cbe3847f9d55491b7ab5d2e15f1b3cc32e371d40d9f3f)
(k 0x2a4508d7aea165ad524fcb493fbc89be5312b5d647ae14acc2d923d2512f2386d2ff9512d65467fe5de935a29d2a654ca232ca11ae4fd8650e150232c51b248c8c33792e3851635c3da0543d5548cb1bed71e66da8a36d52c9859452d7510bf692c2626d23aea3ff0a2064c93087d2a2c95488748e45a2ad)))))
(b 195
(b 67
(b 145
(k 0x3ac3fcea3fd8ed71b6638d765ac4548a1658d763b646d8a946b3c728cb708e51c28f2cc6dbcd3f7a8df36d5ac9)
(b 178
(k 0x35cc12f25a5eac93a61eb03599793bec635cb3bbde6bd0c94e9135ee84bc93715f88e44d194bc58f5c2b236910237d2240c81b7c81cfc2b795e963651058190324eefb38b3222ef6590f21eefa58ef7b8bd16649d9cb5b5c4464e59b25c38929633c98b866e36e1e3d43266e667ae44f5673263531eb698189b11b4514b8db4cafaa5df59)
(b 166
(k 0x5f96777b4ca98f32978b20648de753accc43862635e07331964c6ca34cba8c970d4f124b4db192325c31318e37d9267bcc5e94303accdc649690db82de6cb3f)
(k 0xd9296c914637dde4c61ebd2062f7a67ae84286ef2630f5ed94778c126637e86bd266c981931878a9cc437d7b45918bf0df87b246cb3e6f591d240d92ad8d915ae118e2bec292dbba7da634d96bd1c21ca8bacb257e2fc65989b48a1bbb4cdb58870af440d7b7d2a627e2a2f46cf6e0638463bce6f59989592bf331073fd2cb48e9a5c5457e8b234adae6b44dd4ca9d2c6c887698bd74d0caf94b1bf2322235de757acd15df130c927ebdb48bf1695eb3345232b4d0c5093a44d7b31be8c91bebf19399162cf464f288cdf69743c495f0ad648b14699f373066d937a8cc4cc99d1af99333a1898bd3bea65a452d7b19c4d0eb31b))))
(k 0x30c9db8461c2c6191b7f87369891b0e6f592a24defe31d3e28c89ab5a628ca18a369904588d34de4e4edde1d35f6bab712bd26e54e0e34cbaccc91cde4e3863644c91a5b4b2261555b311626651a24e5b37ac8b1296c326ed985eb4d6953277c9619620824560911658bf2869db5c4793b88b2d7a2f55115a28d7a8f0f230606a1206e31c2db1135e931258ef29ee94986993789af646cb2264cea244e869db5eb24ecc30c356b4e169d18e3ad5e6084a1046bb8d3a50d370e9518cb87d4c798ef17ea1659534cc69d0d4660c9bd7cef71c4c8c913988cb1dec138e871b12b878df818e335c65b4dde70ced7b7d))
(k 0x651fed920e6686bc6c9f9f5eac922652e361a6ad116cdb3834e82ad226cd6b9692a34128345648d31ee5f63697b3446d5ad732a54e0e5463635e765465eb127e52e262a2ad8d8ad9da5ec9cca04a28d6e845067e7d64834994a28acc64ca704fac94e87508970bac5ae82544d0d04ead71c235c550d783924be384f638566c95693f1debf196ab1422cc65b1cbad727e27eeb3be5e5060ecf6caa4659456487d1663a44fed2e1a2b25ea35c5fbac57b3c67a85b23d48dbfc8c941baba59b0b)))),
(b 116
(b 160
(b 93
(k 0x2d5a117bc5d34c59515f9819f98bb48db21f5d314b0c37425fd0dbe95d0f2c795bbea5c574f2f713faeb6c65aa69b45312624aee852e38efa548b76dca49f8dbb495d2bb891b769c5830af5921b6e3b3cf4a58b5a885ab2eee58c6ee2ce748caeb25c627ae3586b62c35d18f51a696114ddce067f35)
(k 0x49ddc6da1cb29699d8e7bb9cc4997b2978b5b8f76496573c3c1f58a62c43b267ae329227adbb8aca545619acfc2fd6a49622256521b6b7183c12fb672ea0b325b89ad2a256db771b4b267a4f4b2cfe6a5d4a88db71cf45f9292d33dc78a96dd945e93d649292a33d5f86dcf5c77d1116590d27a19c60b2ebb9371961ad8db9fcd7b68d1ce39c5fee2792b62cab52fa774282456f7f7b8776d952bfa294512b695465237cbdad4dc8f764b12362b7bed450d2ce2fd92db9e88b2e20b5c2b9ea22ff85b1afc6f86fadea2e31b9a8cfe6b83))
(b 154
(k 0x5fc608b960e9e60e23352ba53e7f45165c38c1aece4316aa30583a6a8a60c6d9734d88c7ca6a6a4e49cb06ba4e5ca1739188c8c62862a74be895c19dc4aa34648c96aae57e5f45cd75c62f7670a9c8b249a8c95e9da21daa4aae69b29)
(k 0x39472c8c62ca4468f70e560e16ae958c90c564e765218ee591afcab98357c86abc31622d336e2e23557928bbd764634c62add23342c994b8c53ea63077f7ba561f6db9188d2ba57ea2c994cfc728e58497d2fb23151bdb26534d2964f45c622446922ae30eaae59ec3c87850beca4ae67a5eca7d56234d8f90f2ff350bb4d622c1958c72fe39c39dab85abafcc6895ae98b56e7ae39295d2b2e30c3acc3c5e9594ada426b85ac8bdb495d2fb592b369e9b246d8bbd7d7ea695fadd9e533b186928c5948598cbd092925335c1894cd572c526a47ee33d718e5222c71cb390879ea2217b43bec5eebf4f5c864af6af1f1d533b355095764ca69a444be8bdce8b964ca61f2f)))
(b 106
(b 187
(k 0x14f1b71112636e76fb0730e62c59a93749337d96e6d8df276db7fc6caf897a2913888fb9ac8c4c8950e6bd12acd749c6768816d850ba66b290bd7da2231c32d0e1968755ba443b6cb78d95d4d4aece484c46463343b542256d2d5089a85d2bd0bd749c62859ac994984749558890333a4f6aac37d87dd1489a6ae522711918cd20476eb4425cabd0bdc8a5464cd6538326a4d42f6261e66a9326ac3748ed6d9671aa445d2932ac195d2285dac90956f9b6b78d84aba474aacaab0e3e7a47d9298de14be929c8d74a88a1aecd646b92ce19b399798926b5131369948c91872f0cb74c0c94b6e272d)
(b 117
(k 0x2b224b11aacd44beaa2225664b559ae34599294f86a1031113eff256e724ac93b9355cdf46497d22ec9929cd02a45fe6c99a9250ad92e257111bd7e849dd645c92335eb746961565cd5091734325aacd52a4ec64c6c459c9496ab3511764cb49494b9aae58b5d1d30d2ba57d49be892c1c648db46c6ee2576b2634c4b248bd566a46c54df651e378927654636a4df49d87fb6e377118bc6aaa58c60dc4306378964cd75e4a436f121fedbb8c6ed33d)
(b 103
(k 0x12ae50ef1b206494929259ab75f62dc9ac25ca61492cd6363949ad56238d0ca3ecd7c6c72c466a0ca6dbecc1b964b7d1ce093b51892c8d549193751cebbd964a9c8a1895c2d9449989c2da6525f4748a128a22cee944897117b513b8b12fa91c18bd969515ce348d99d50a566ad5102555623ecb1748e9728e92eb2509774a3629f7fc1a5b352eb3973b1412fa8c6e6b0d0fb383299d9492be15ab5d791b718d93318641e4afb24a30e3ee51892a335c6ca436eea6066a6bc8db8c6f273d)
(k 0x39559444a9ca447e7a0b3c4d76533b0e9aec4c1b6c99e8fb10ee90b5a2b6cee4a4c4b54c4cf5731b07f7b9ca56496b958e5660647c57627391ab112a31b12aae95d6295dacca4ceaaa21472b1593357491f1f75d18b2916b116dddc363517d955888e591a521f7352232b2fa375ab291a94f2ff3b10774cac24dd32920f2328ea8883a4ca7adf5f1b3b923143292ce52d6f1b5c8e912981c4c5bcec5654335968a3ab23966a22db7231b64bdce8689ac8d6a4b0cb74a561aae994a4614e731ee32dd3af8d9dc41c83ebd2a48e1a0e59ac8c4ac95115aa3489849b5652374ff8d8bd25f3591ae4978cbc5ace4bdcf2dbb92d25b132062562616edd2f6772927a1cab75e8af1d3af2f47fb74ee1be9316f3d5cc6ed2bf))))
(b 101
(b 118
(k 0x4ecb193bdce0d5714b7520e41eaebad6452f063b60f5521e43cc241eaf5d11b4b6ee3157e4b48fcec6db431b87d14c48b1a28a5b48c5a89131c6494898573ac535a58bb4a896f9d8e389d76b329226556b25a9136b58a3a45fc1ebb3924a495f643d53a892d2a725af8c73125a91fa8929afbecc48c38fc3c5b8e38b8bf87b6e7625b59978cb16b5f2ba0c2bdbe88b21f83b8d4443deeadb6e373d1b63a459bee3e51443e7b1f17b291a91305eba62729ab92f3124bea32914550c4e5b4d2ee4b5c6be9af31acd1f6566535b9e96a2a3292be48d7f571d25fcb58a38c89cb69b35)
(b 112
(k 0x5353924b3b28a44c4fe46f79aa5c7b879929558b8b11eecd27ae32734d9785dc5e76fb2062255e54474cf49ac94af619255588b6591f13bbfafc9d8af9ab15ef291ce2e55657c92aadfe544aeca4e8969d088960ee34513ba888fa06d24eeb656e7f3d17e2e6b662ca1e067f352522de833b95d2a3355cd35ef1b)
(k 0x4fc4bdc6cb0b15d92517ed526a4959ac32369f97ecb738cd27ecb1424359a2157ec76e93d14b070cabb1322b5864f50ac771bec9495d16b4d21219b357db0cc71aa32c66cd636bf7390927efb12987b1c8db2dbaf72e25c64a32e9a24b5f1774d7d8e39494d2573d28e38df614bacb8ebb2517229b8d66ca60e2fc4bd7438e4afb1b9718719969b299a939294a68cb0cb15ec3a68f716535ee3345db8ebf290e3948cd2b32da6cce264d49aa7acd24a24d7e22cb716eaf66bdcad9532e3696aaaca6858a75aa26aaf71b2e36e9)))
(b 91
(b 118
(k 0x4d4aa8a5a493b16f1b9a93514e1443b8d9eb34af8c38f8e71516fade370f20e33466ade3631c255861744aa853ecd7d93525e638cd4b92f4f8d61232c61acc66a1c65ac5b6315110a1669bf25878a2c4ca2cd45e97da48a8ade6a27e7b1b05e99427ccbbd187117d850b9c6dade369192d7f8322631e1e3ec9da7acd1862566b5b43e4a4962e4bcc297e2fc5fe0eb7352264266b4d91d5c8d92f9c8c345c5ec6e7a2c4ac8b75eb347d2463377a959aa349d8c797866ced4d17f357d9253b473b2db72d)
(b 112
(k 0x4fca2ceca1cd465d347b8c3929838b93d0b13bddc19ac38fd365e45c30d9b1f18629e2f259dbec45d666344f8cb43cd45fd14dd0ee28677a2891ae66ad52c44fdbe25d7eb77b8df0cd528a59fbdc58d245caadff1b)
(k 0xab25e23d42c318a4958e5f8a90b73ccd636f725e2fe3646c9ad3461a0e49676172ab8db346364a24e36bf7db2c23771a2832b364a29b2f09dafd16cb28ac79a91b4e4658c1d145bb2e373519646d575fc95eed51358d93d26b7727a4d64659449afe4b071662fe0e3367639e5a41c66cbe3e59459d1449cf49dcd636c77d850b349dc5c4d6b7234cc3351f7db1deedd1534d53b6393b17e4bc1c428c70ee48ce62dd2ebf83df46094d1830f4fd6e28ad528a5712697183a2add7ef72ca41e223fe7acd1722be9348d7e4fdc55bcd636df)))
(b 160
(k 0x1672a22de8b1316f350cd74c34529355bb6ca4b9c645ce36ca2b9efa1949916f3516edb9e8db4f42f5d3358692ccf873bb95e32c50f8adf7f89a935a1b540dec16a8a166b9dee24c498e766bdc71b2c5e8e766b7dd23a474c3ccfbfdb67718e6d9512ac898e749b2dd250dfe334738e7c8b2c538cd83d9c9acf5be3546ab7c4a86ab068ae70aba28595bb6deeb924a446e2496fa39c48b7c72b746be4adbae8e320edd869511cacb16edf37472b6e7a8d)
(b 164
(k 0x39c45b2c86c1c45911659299a911196c389ba4658c39a8cb1970389b6c57abe4a4a6c4c4695dabd64accd60edf26a273134d46a4bc5f653132fb3526a5fc73b2c48af46b4dab8aeca51ae5)
(k 0x25c49d7c65cbc73c0c65b6cae8e744e8a3166b111516a8a16f8fb196e916edf1f6ddac8b72ae356ce37eb35f2b238d9703152db899590b761b945bb7c2df225a6b2c294516f5d54b6e76564acd44e314a2558632d6ee517ad52fadd11adb97866ba46e46ac1c9ed7dd38b15f748fb728beb15b6b7181a695dacd0e6b291b63fcdb9d98f28b5f36e272b0fb618b738c61b9457d7adf1caddac9555f46db1452cbbbddd25edb6772ba5774a41c72adefa25472b16ab5712a5567a8d9a8c30f2e71cecb1d2e336c668e5718c36ddf461b147baae3a65ad59795d1b65487db2ee21aadbc48b2dfcb2cf4f3910f76a9859a9a5aca847386ed6eba36ce6b8e7a8d0d57d8b719aa56d8fb14ac372df67725)))))))⟩⟩⟩⟩,
⟨⟨⟨(b 132
(b 164
(k 0xc30b39ab04498956189326ab326ac360cbca79199b9519f94b1aa47f1252ea34d9c8cf1614ea9b379a9191362738362a2cb69514e58aaf2fac153682f7156304a695e7b7b94106b3913937d8c62abd662cc62bdd363dc62abc54d66c10de4de724dd3586db23252ca8951aac94a6c665e1738faef5533a26edb591a2466db4d9c93926e25ec347decaab6c6286fa6d46825cc92d4c317034f136546f7372ee9bd8e6ad3)
(b 162
(k 0x35696f72bedb14b7b8b3bdcb69b73f1ef4fa68b1c3c6dd9ea623c3254f0f06b498f7a9abc35b4c59da61ad86dbafce44999732e9f1762ef2ecf13626d6615d86182b30e6c3c59fedbaa8ff19ef719e5cec624d3657b4c6d8cf7caeecf2f272555ee5ec69ef6f7a695933a5eecf451679cd34b798bb3983b1a9f55978c5aac7fcbc26cab49bdcc989bb9955558aca4d86d3afcdc5d9875782dedaaabdc52eda366aabb8798b293193174d177559b8678875396d1a35528b5f498af4dbdc258d0a3cc698457fcef756526d309387aeecf3b)
(k 0x1632735565c36d83732b25568234c59b6e7b8b19969d9c7b84daed3915369cd62a69d7734f590b7b88d3be97baad4ca884da3da75f9b9452da545278b3247594569d9cb584db4f0e3dc46b0566508d3a8d565e53c55d16a2adb8b336c90bb9ed9e77252ce4e53b8a9814f46da2aafe2c6da2a29ebf672da306be2cdb67bd565e554be8c19794d0fe7d5d8c12ced57bdecbe98262cd37bd7c468ed2e992db9bc645b8c514ba4a4c928d37cd9c29e997893534d8355978d11b2bb0c5a5bdc61b6d5f9f8ff21e2be9faf0f7b6951c394db4abf8b2be5a6923469b6713560d567721)))
(b 181
(b 159
(k 0x13716ed5049e7ac16dd844f6f63b50a2aadb16616ea1bddf5826f5ab2f4e4d687bc89ad30eb79797b79897e56bf4d)
(b 166
(k 0x1852e2554e39d095cf59613db7610fe6c92f1312562d97df58ac119225ce2cd43adf58a13b7b76bd46ac04a49592ab614aede43c75d849a9619e967beb04b0b5406efaf5b1813e5f7da59370e6f52aa9dabe94675ea1a7611daf5beda4ad8c137b23b08c13e6ab39)
(b 164
(k 0xb8df443f4a712ae2db5f879a5665b7611be1df573d9b25f66e2ccaf92f80bdd3669b545b8b7de9b24ac97cd58ac12ae5f69645497d2cf66755529616e89ab90f95df73230ca90bab90c5878efb59eea2f526e2eec518b619a85bf34d30896cd849792f3d912f5b6ce47a8db1936d2035fb48ed167ce967de8f912ef52ceb7c8e2c36cc5df5db951a61edea37aed1eb93c8ddea34d)
(k 0x10f534aa96354430d6f6d8793b2637b2faaad8e6e34c69baece1cc7ad6460cd45447adb566698d46d9a6b7c5cbc5b96d9c8bb6a88926ac17a8d36d8b718aca961b6949be89fb2cb0e74b8b068b2f18a3168a62edb39898ab27ab0961e398bb3aec226c21eb6da296b9ecec778efbe81f6ceb75db7cb692fbe8b75d9316db0e1f2b27615e856d8d97589793559b15ea3bcb6d4c6fd7d6b27a1619db168a5ac97a8cbcaf93fb0951b5cd56e43cd090a2cf4b2f13525f45b6ce592584b08c1e968a4d672a8cbeab17))))
(b 125
(b 163
(k 0x15f34b592a3551973b19969cf44be96289b1a499d18a18b4bd2cbeb20d32574a62cbe7a9927e316a262551a48c59ea144ff025ac739814692f6996762c9c9fb6cbea16923167ac112a196a214f8fcff1b4d)
(k 0xdb159698b76da571527eb39d658c555b65c5839997c9cac8dbb68e78b8db9592b14960e2c698c162d9c6d8c6e56a64fc60efe6f559396325f37177c699db0d564624e1f4638d2be7c8a9c6e4443e4e9d861e36bfad10fc18d31a6bbc6d649f89d14faab4e5e15597d9ce29ef0f9d8c525ed3afdb454865d67aa56443889538d44d994b9c69372cedf186cf4ad363f392c24ddce57c4c98ba68c1b4ebf3729e34d322dabb9c8a7eae9a33cbeb6d832f37e6fe1e3066f3b8f8d3182971a76b2d2bb0c3afb6e5745))
(b 111
(b 177
(k 0xf32d31f15257d6f592b29beb44095f61e6e226a657e3e6b49fd4c6d9ad60cdc5d8dbaf85d60c7f1b55182314b5bcc6d95fb5c7f1a2ab83ced145578a204b3adc8fe3e7630662f0f1f23f8faf95f316c5257450dbc1c7ed62dc62e2c638796dc7eb36d)
(k 0x57c57e7f2f277892ae47f4631b3f1b737b08750db0e7a3c4e3583550f25f45b6972f1ab3bb097d18361aac942e94b23e711b64ecbac1aac84656c255cc1c7e6e5b46acde7639cafe24b388773b04285262856ed590d24c091fb8ab221467b54674a217b8da4b06fa1749b8718f9210e79d2eb06ab312b24aed64bc98dad0a2dc778efac8c7186dbaf95f2ab1f9de8c9da2e57e4a57e576bb089725f7d1256d93b899ad16e1cd277d97e8c9891f9795f95dad8345))
(b 188
(b 97
(k 0xf72fc4e5be5f63e8912e4e67e79b448f88957acc2ce3eb90f75383cb1d6623c5fa4c699854b9c46f8c949a24aba64e62244f9e57225f392ab7d05a9cd3561488d490898a6b8d31b39aa92f11b399e93512e9ae348fce69a953729a8c4d564255c59cbd8d6652123e2571feccc6fa2735525f711eb7d9e9352428fe348fce69a7d24eb89c926371909812faf526ebe98197d866a494c6cbe7a58672c527a23f5f4b92f27b7125f61be9492fb6193c64b08b8c4caa91331b1fafe852e15f4bcbc69caed6635172be4dd5fc6c7dee227374669a2bf2b9a8eb0b397c5c7987338626543a11a79797c7efb45)
(k 0x791015989b57bdcb08971e8c98095723337a6b1c388a2a755f4bb144fd76516e218e87584d6a5e7657b3c9b8e7388df2ab612566b2ab2367b4c6f9a22ed8a1a2df2ec4d96b2aa76c78f92b9787bb1c73919d892f19337a6c7c809ce47c7ba6d924bcc768ce512b70b3979a617e2e96f2f68bac5d94d5c87d4d82ad7d8e19ca2a74899237babd8a4bc7692763d544098a4dda6e724e26ac5517024be9ac95987f29a3ded2a71ee9b08f9bacc47f0a49e6a4567a0a3359295f4968ac744bd498850b4e6a2fb310791acd71a61cc3a7c7a9237bd5cc594d98cdcfa2ee32344488d457985b6a9a6524231b859a923a6923b69727d14db69239ac04afc652e3dca68b95d92757c7c5c86548880cd542d33fd9ed5))
(b 104
(b 202
(k 0x11f23edb1decb1a6eb24e4ac938cb959138b499211e7457392727315125516c228b7f9ccbeaa0371f1558f8d4c699443e3e95182c523f45988aacc46acd49ad34536c73991a44609679d92f2ab3b8f88fb0447b4e4e4e469cc62a5562e4f44bd9cbecc6564c497cd5391a74d91ae44a8b362893915d688f7ccbda62ab257f92b1f245eab2f14d79cfe3e2735525f1f25f174ae8a87)
(b 223
(k 0x47c1abdc9dc9c7f93b8f8a977b2c9a8d39e93d2ab9d388d327a71b08c525f1f1ce3267b539c891d541c5cf1fa6b6c9785d23f4d68bac2263e4942454ed329a176ab1f1a84f51b278c93d073610f22bd1b4962b04246724664e2e47129a9124ea1699fed5)
(k 0x47c9f98d98d348bcd4ab8c56194d2476369ddc29a536431f9f8c123e2f719a6eb66ef73bc32d762ec6de6c5ce2c6dabd660ff60d55d631cbb61861d341e5ce34583557b8951aaa1132509ac6a86f6daccaa9732f8a1619512b2358ba3da72f2424be328f9351399ad562e34e5618355182bb92caa91f9897d171a72b48875b6c6db4dda12c6d9833112e272dbc9b9d8630434c9bbdcd6db12faac7c9fbad5f532a634e5e2ed9634ca6cddaa59cb3be48ccdc25e9a6589760d563e39c22673551558fcc61f3b)))
(b 97
(b 202
(k 0x12b0915bb449fb2c87acc263558fae432d32265662cc599dd2613c2658e8f3444b92b49b2c38a7cc5acce64fcd121eb3438b308a31cf2930f29f27a995c8d46f94d246f52aeff63847ddd2b6982eb7d6e9527a664a4ef6fa4e495a4b7d2ab212734d8f864df4b3cf5ea23d3f7f88a9fc879ccb392187cec6dc5c3173dafcad6e7d3324fd25b0927696929c92121f2724f2526259d272b9eb142af559796718f574fc31e770f8f8aacbe2e34c89bccb98a1c5b3ab3d7e5745)
(k 0x13d1b58cd34a484ce36aa26f3b0eb68cbc9ea735f44f1e971536192f6389bdecbbb1c57e3e55ca49bf7a2def60fac775cbce6604c09f49ec650b7d24631e6e4dc4ed8f55979672bf232be6369a9794d91d544bf5a6269b199c9712bf559292f26f172ab259ebdc2e4a6a26622e45cd36724fc8a82eace3f551a88d1561913155ae44bb2c558a9cf51a23662b33e91f0c71729f1868faa91f59cbcabaa631d7ba6cde32484afcf58adb14dd68b90df69a649c92f98a445ba246a55423da657d6f8d07a9773aa48f524715a6e044bda64956e67647614a9550ab611d67f29a64bd4a6879af819b0adcfa45d3d16e3d647614e58b35))
(k 0x12323e8bcbc7792f136c74ecef47d5c7385d1de812ab312aae7978e79f92f2ab311a739135aad3646db18a4c47acf497d16e22dad531d3a325de4c69a48431e8b1f49e770f)))))))),
(b 160
(b 175
(b 110
(k 0x151192ef2a21bddebd15a55cc4db50a60c48ab5ce183aba54ab9d58225c8992d575e8932a2912922858e5253f0fdb417f5b39d5d8ae10db648c3b052a56e4256d8b2516e4a42f5475b163398cd4dd0dde2dc4db2dc34b)
(k 0x14f2f46487bd8ca7d456ecd1de4953e4942b68751c2466a7ef7918b1a7e6e3dc69d8cdd89fbdc9faccd7cee121ef3f9795d92d0c2e69a74cdd6edb10d6685c9855f9c99fbdd6edf13e334c18afb365e4de4a2ce974f5bb9455828eb669d8e4616dada1465d35d25345b88d5fcddcae71662cd8a32464b2ca892a58c89d3c49d5d8b851ce58464dfcf6ab8e56d9210eb0965d6d7e5fc91b6c5fb24a7971c58c77395b2e28764acc7389f62aac60b7e7e2b4166c717fd7c5ae4c598b49b04adb269a624b694fd789336cc4895b0b4f1634e46b929e1434f3175b4989591b04568ca39b71167891a1aec84cc9a1c08a5acf136d42b25dee1))
(b 163
(k 0x19930b3f0db8b96b7090d6b8db948e121ad7998b31eed510264646db12edf15e36c5a77b5e7e4943a592efa1d74ad9239f8955b816cfce56b859152e9252e514b7493fb8b5d9a6449195b7493f7094b14ee16baa4629431096dcfccecbd0a5dd3fbadc5922764ef135d2ea1b4063a42767ee13c93f58dc5ab5112f7295b558991ee952a2142cbd7971b6b2499b0444e769fae5c24fc9dd6cb6d9dae3a474d7451dc6874d)
(b 167
(k 0x31ed510b7d12a384bcd2d533b06aa5dc33f1a64fdc228a85729634dd3f6f94d30284d1472cdc6bcfd4f5f21e3154e5ec87a2e5e4bc3cb56ca4fc7be14eaaa69a5dc30bdf13512d27b9a62dc5ba2d9a24dda265de2fcbeaf4b38c17baddbe29c4294b668faef6bd0c5b4b58bdb2bb5ae56cb7749450a96bcecb5cfdc32b18e2ccaeadd726359a2a4c0943c48c4d76da85648beda49f9a1a28b38516e919d25849fc8dc248c2cade135d2862cc84e868b256a93f2a62b73bc4d749fd458adb)
(b 183
(k 0x2fc2857e50d56256b748d46d522ed31d228cb1a2c9bc4c5bbb5aaf727e193098b8bf4fe4648c5fadca6b242ff06e99ba1edb2665c8db589335e8c1146525620b75acdd7ed517ebd7bb7c9282f686ed698d329ac96dbbc9b8a8bb4c15b91715f87cbd3764b94999716493326eb9ae8599e4b8ab45fb2477849beaf49f923b8b061a34c2932f77ae4d0856bbee254b25da2cc599e457923be9137b9616dafc216a22cd2e6dc3daa1735b4bcc0cde9ae114e779439d95b4fe46384738e71cee950ead3f54666292e90bdad95b70d446dcfe56d7)
(k 0x14318228f5b1d343deb0b7d31a2a46b862afcd76a9e4a18a1e88d754b36fb4917a56c66b3ae5738df4a89bba487b849ba76db1c2d76a86bb55db652ea6bc54977c4ccc728e16bcedce18ad76d8bf43cd70d34297d64bbe875d)))))
(b 163
(b 107
(k 0x1b4c4b4a7270a9519d3c92f29e2127942acca79d542a96e3510d2ba9c929fd52d650e9f75b8852b0cb3c0c31329d6ba46b67e99b852b4d133659132cf3b2cf476b8d79194728e7bcfe122fd092133304bc4f425ad833f709a11ef3329b472b62be8f437488496759cec94889b8cfdb75d)
(b 103
(k 0xd316eb15e4535524266b291466992906b33246f7252d36488b12f4f095a8cccaf895a6ca56e2a45365e951523d92552ccd86e91d28b8a89e44d65e96bbd6e45c57e668bc2586e537c94913999357290d30496b9452d4f297793f276c10b3a19599fa776b15e51d2e2d359afccc65ca606d7)
(b 97
(k 0x5dcbb903a6c24a393e4d52a424d6ef24a4ccacd9c4d58e4d67725226cb0abb1ed73d27e57676226beaf1662aa9ac954231e7a1dc37a8d5f478193b48c4bd5c576b33f24a284819f6f347143354added729a4d4c3adca5b5ddee516635eae5649ecd67e4d646df17e2ee765acb5e0486de67e35d2f15d55e064ce573b31e645773faa94b2b7331de31e1a35cbad3e261ae9fafcfeb255c81c2463967af8a7d66273f07dc8cec566e32fa69590ba56d2634ece6bc0cc096bb8cae7a2575522648eee5fd57adafc4a8d32b4c09f58e254b18b3b8b32bfa78b375a12ef2ba3aeaa134b5cf6e2324ccd56b33f2ee55d993033f63b5e6ae1)
(b 99
(k 0xb1276bf26a51c51cfeba9712e2dd462dc97b0d7eb32eed3059d566a59caf079a8ca4618b8944aaa052a2bcf29709d92d5e2e440abd2a2bcf2b39f93b1359dcccaea9e44e6630e7612e5eb35fb846d9135c4479594f52f5f2ce5c67b3b27ad38192b4a49f93f948d399a5c9d8db9facdc2d7053b0c9ab8461afe12e5)
(k 0x58c848ef13b094b97d2973594bac2cdde5348486d5f8c0e4e7f3326a145872927eb36392f27a6266aef69b844b58e53dd23be7e50d3591b7c3e969303359493b08d61cfebadb2522769a21497778b92b7351899a8f727709ae86554ca5b63a4d6cbc35832ca5862e5763736d59cfc5d8af3072f59afc6266a4a52e52c2eeff3f29f2f59bbdc24d496d1c276b161c245fcbc55c659a95726b2f7095129f132b21f6a33596bbdca44c5d954a3abc42b4c508a1a6a762cda64a424ebc65e0c568fb6d28d5f032b219552574970afa8ccc9facd0a34c9fb1cb356b8457b945395d599ca0fb8194bbdaec9)))))
(b 175
(b 167
(k 0x384c0b245485964ef4245be4ecef6b99917e4eeb64ed7d52ddf8909fa2f064febe4fddfa16483267ee15cd74708a96b9727a4576a3991de2343eb5cc381649813164ff3a7d37a7560cf42493d2e4508a9a8869c4b34ca544f48d2650d73eb04eb4d0695b8b1212eb1dee1698ef6f9610bfe75c3812126f9371deb70ef6fc8dc228428b85af5d608ef18e5bb846fb4c4ece6305ded75e8c0b0c7b8c384db59a9527650cafa4a3dc8d862a59258484e04abe156e4fdd62475b2b6952765fcf25858264a473f7088116edb2b6e17289eb6c6d9779dc0c70c8c60a764f497afcadaec5)
(k 0x2e4aac34ef2aa5f5d3330efc1d3c75864b95d24bddf2d13f43461983adb15b64fdc22d78117b036b8b910ec9778acb7c65b84325c297a789539c57b84d3abedf256d71aed3998ef17a31cab8afb5abaefacb5c63832c7b87779875fa7e236ba37c5c85b86e4d2a35c6b8d7d496d7d62b8583231ca50dde3046fd3c53e5ee5c68eb396fa324276e16093b72bbcde98d20637a7d779d582d79e8e730aadb849982eb1c69e1cb5accaf93d9dcce0648cb592c4bd5dc2d71aedb1d64ddb670b958a6746bf3430b3a5d11b3d1b6e712a4ccc1acdaebd2ae385a63bdbe64cb7acdae1c2ad859c0dae952ab04708e1306dbad93b27b4712f236bb16bb25))
(b 154
(k 0x13f2b29bd7470d3c34dd656472dc481d35d22fc4bb2cdf175abb5cacb4ddf2d1c22e2a5b597d2fae199cac738e76992f1977719757778bd2bb5929b2f7497517e37ddf4f18a435de2fdbe354b5c35c2c11de196ef15ee1342e9b5a8e35c5296360bbc36c8b3facd764634cbbb5ca78c3ae55e5366ee129a4fd66db8f8eb3a4b58c560b865739)
(b 172
(k 0x1d2cd35ac5354caa9247f5b5527e3962f652661b6d52e26db946acfe2e3be4745192b59338b85dcccaa8e5649b71787cf4325c23b5b6424db1b6e50b94ab86734d18da78e1729672d74912ee9060b1732e128a185c2e50aab0d8a314d559b6e1e43cb2b5474b9cbcb6c738e72aac521eb5c68c3beb959a39475d9472df4a78c972bb5df25125afaf2342eb296fa2c4bd254af9a15e8a5c3e4ad5b28bd9e94f17b0f17234d7aef0956acfec22f45eb54248ceb1458bb5521d2a95ee56a22e464d445c8c09860654eb69b29)
(b 167
(k 0x31c9b8c71535f87b949eb5c629578f99b57cbed2d462fc518abb58c9bea14a9296cd5785dece8327f5f27ebf5d8bbd9d2b69c0c728c121ebd6f93f1366651e20c64d9d662f67f030edb1965c3987becadaeef12a32552324b3d845eda416e635d8a96ba9ebe34c5dd9c5ac49c3f12b495da6b24bb97dc78a12bed62849f955765dc77d2d52d7819891922fea76b967142d72aaecad925b0df4adaa65643c5e8bd54de45761ec917a142bd5d8bd54b5d86e10d5769020ed81ae4b2ba2d53145b90911aed58887acd721370964887a2d8b89ae95d192adb5472ab6c59287518964a14ae8c35cbb49e8c3aeb1552db)
(k 0x4cc99987779b62ec62df4c170cf45a5457294f4245161ee199c5c53dca2dad7818d516759b5c40ecf4d7085458e5a464c3d86e5182545ca3069ae10e1728c530606d79ec7c5f462d75c22fc81b6cab9575fb86b61b6e535472df59a2ae4f666e132651d824f4c9acc4f726a5b592b27b939994708f51e4d7755ebb036b96517a40d6b7d2d61ae75608c972cf4598b35e9031ae5560d75df25)))))))⟩,
⟨(b 203
(b 168
(k 0x30c54dbc678a9de870c6f0ed321e358ad102cdf48ad2e2c3deba45091bc58d3b7835e92e13adea217777f8d72870bb08cf1c243742d72de33dd2356c2ef0e94a96154c3c76834ba5616a8c3192e17ac2ec646e13a50afd9e274516f42971ce8956a8d521ef51ea25762255db7119e5155a10b0f7aaa7d251438ec46bbd44ab561751197698e91a6f50c9428c37aaa7822b42b6c2a9d6842a04d52c26c8d36ab5ee311)
(b 156
(k 0x15127e4369a434c9dd692544285a7753848bba6169f1d636c4a9c29f698d70b5b3b843554eeb7a89d112b10a8c35aead29233c40b5d2acd2be44b55d23d4d57ff043ad8e23c5f36486b3c4aacda66b44e8ad6c8a95a87d6ae96c20f6cd32442daed519a7eb3dd2ef)
(b 158
(k 0x3e49fd24a28d5a8c2c70854c36fa3249fb6dea36dfe3f417771868956990f7e86ac3d8763163868af10a9d17786b4d3f5174f046d93b1fb49998ad1ffc13161ff7742dc46ac2ea2316e19fb2c99a22171b3b3ea272485b2e8ab50dbd09635490d12b51698db19f0d1b6d519e5c5ab517490d0715aeb4b08b522dc45ac2e8aef)
(k 0x40c36e8aef171a896377ba47489d1d3ade08d71dac928acb10f1ead70c956bbedfc1548e927ef5516e3110c986875a86164fe922b4a4b5443eebad2a33f216d28a7a8b34648d72c689748b1698cf1d2d754c37823fc7fbdc649625459a5914519b513f93fe4a04d29a51aecd99a7f491ae508d7869619faa4898e9a88ff9fc2d9615bad15a5472e35c6ac4d422561ad30b16bba4b3a174513a50a7e2cc9f2c61aa919e29c67c35a6cd778eb34a44553611b61aaa170bd4bbb4aff1715498b85d156b1b))))
(b 187
(k 0x58cc88c8d154f5f27edb2c7432ce2f2cda1d44b9989b38dad9f5a2ccd5885a8af25e723671af43b88ded5e930d1c2676be5edb659ea217aa1a1c446255a6269259f7a4dc699b1f4aef671d34327e59f7b49869ab2e343322bbd9c96de6ea31219b71b3d8d79a8c5458ee258ef6c48c32c70318789de9632c70312a9bbf6ea4dc6dd9c9b83ae2ec38988937392e6937c8baaa92df7186c9caf8bd7e8e98697b189d6b6c698ffb88d31ff795ebf44a895549923a459e2cb8cedae12ad370c36ce62cb7b0cbad7cb8bf4db1923a5530d9b85adf42d7124aeb4c496f86dc50baa9e11d21aeef54f54bac2e8719)
(b 211
(b 159
(k 0xcb1a74305ed0d96ed2f650c549c712624626aa6d60ad44e99a3856a1d2c940885274c12eacd16636f22b5b88499671cb3cc119e275d2c909d748f960b5d530d)
(b 156
(k 0x30c49b84a4bac5a90d16ac3728c175c3c6099913e66657496a8c186b5c435d23546bc36925dece2e2e9a1b342d5aa2bccd7491b142d375c2c5e8db216b50d6c235cb56083edd44894350b4c44daee96a8cd15266b5c60b561aef)
(b 158
(k 0x3ac758d51ef0d8dafc528cd5456a3fe562fc54b961acf17e306f22d6aa43d9230c525830d6bb84355a6324c18a169b55862bc578d75d84561b34578bfb8b246b8d37caa61ae91d2357422feee3ac20d461e5d452e0c75c6cd385b6cb98b5bd9431a62d5d6dbb1888d84b1a8ceb1da285aad3958d3a897117ee9182d32a61aef)
(k 0x3242a75b612c658d063bd4675d9c59dd24ec6ab5dc22a42a6ced71aaeb77c4c6a8e9528e96b963518e11c2d71ab055867658c83d54b1d858629466994548d532e94b1b65d70f1fe3de1e545d62a2d32c3136b8b525617ad3b19bc6da944ada6d72c60def91b6a5898eb9597f5a52c6a8b57597c2f881708b375c2ca8c3c728c1698c175be4245aa32d7a52d4e2cf2b54453d2cead7cb8812c2d729258e8630657a11ea58ccf999a7c4c89caca7d45aa33c7fb556b0b50850b545ea9634e563d4bab56a2a70ef1aee96ac4cd2865428d57aad59a4dcf910f74b24778b3be436b352659d92cf21e2d5de305f2e109bb1a924ec58d3ed3b3b5e1b1b))))
(b 191
(k 0xb1d84708c1d8e4f9954477a574515a31e7e585de4ac58ba42c53adb2c22d55aef8b8c31b69b2ce2b5c24ddbd37256d320ef5938db8cbb41a6e9618a90ad61d7d438c96393a2658435ec2ad08f56b4c12ed356d44ccd1656f91c24ece17a9d2196ef1d23e5a6e18993f16abf1a6e50c1cc89fd16e25dda6e11923f5067b8fd5c5862c5a6e919e305a62b46baa45adc68aef8b85ad147b9651a6a9b7f04749bd316b3a2dc43229f1c255568db1f2ef182e14e85c59e60dc3455ae663230cba8b3dbc36cac38d8f32d320e41c70b4f32f516370cde4f0d)
(b 183
(b 147
(k 0x45c45f578b1eea5117b28b535477b4c2eb8458b6f23672cad725a33f1633d4a2c4233915ab3ece5dc8bdd5923331b0ad77c5cf6cb5aea9192b2a047c8d738ae10f9e6b048db54db791d245e5a33c3be378b2323a5f2c9a79170b57cef4d68cf5ac64e489fad4ba45df21fc2ebde3391b38e2902e135cd511942b244eb06f371)
(k 0x664d6e445cddf592ee3325d77d84b98b9c5ec30b2ea5867e136ef4fc7e84bd91deb1ce88be748c8ef1ded7dee648c8ef49967257616beb57a20b3f22e5908a305ae46e7e3dc7b91633adb8b54a7979b39675d43a65bcd3425e6169fe749fd862635ccf186e91d2db0c21b5b62b56aef8ba32ed1863ad3f4b626676a23a62e5aca8c5ce2e4460d94ee9995e93f858bd54d86561837122f911998dd84356268be756af9))
(b 207
(b 147
(k 0x4dc74aa4a792decdc4c9a261c3138dd2472967b786bc6dea1998cbde6e1775f44cb3c65d29f13e35c67a352a2a54a2a4b3ba42549f74b5c6bb4c52b6d6227c8bb5a15f1742ba44acdcb19634fb4c4b552f5648b10ead30b3712ca956a8c9193d91d2174b34911a528e964a54648896187b07aa53d5ae60dca8166f049b89b415aa0ba45c365de36f7698b11a659c8aa9562cf2ca5952a36b5430e2a13ed3b389517592cd748d319ec111910fd6a54c3b35d261deac972869a54368894ab0461d2ac9708c124ea5102c96deac64933a48a8b35022c4f91aef554b2c698e936c4ab5cd3589491626d12a15f15a48b136ba5aa5241ef678b8bb8aba45088fa48d54ab4d9aef)
(b 131
(k 0x3a46ba1435c8cb4ebe2146a9dd42943b2e5c70eb4be9f8e0c6d9aa71ae58460b4dde59d6b749370d3d6c6dc215ae966c4c8c8e18b846b2c3864e3a62e55d68a511a22fc138af6ca45d9ac3)
(k 0x59c969037aa544f9cb778ad14a2944a7bd9a6122efd1de7d36e64588af4293f21ead2c49bf64ecb34da4adc43fd8636c8b9b7ba30deb0b10a2447224e0a40dea4a891256e221459b34dad8505a48c311374a146dbd617bd2c64669e3ac7f96343b84d08b3a1da6ef3164b6c6e9899371d35f19f61618b1b4c64cb6062149f9632c2efcc9b452d25b645c8b8cd93b4c8bbfdfbad1c21f6861a6e1898a161a0640e0e384d32c2186a1749c169b5d5a384818c34fb5c53b4dea187151671b13ed36d8c92cf1350c56b6d961dcc59771df33dd2a235c5eba45eb4d071a6d514adbee9b496874cb626586062a4569b5b7ad17a0fb996a979e78d552d95deed)))
(b 199
(b 147
(k 0x13727f672ced7167c8905bca54828e99b9a61259a305c23a4a1c15aa1c458ba44b562f56b8cd40872b0c9d93bf48b5498e952b3c529032a2e958b5d53c11d262ca7fa47498379de8e9d8aa37135a389070bae11823053a3354267562d31ab0507eb3d426ad2b14a14aa1b3e4562e9368cb1ea35db6b10b10ef589ec50a94256696bfb5d2cd408e51de3a54acf0e25bc295d27d58b5d53991de1a78bda98bb3a965ec35e2634f5668459e2b99bda8469e1e563d67f49)
(k 0x4fc6d92af51bdccae636e8705199b1cdc6792b1fe1f59e5dccd84f49632c33fbc9636f495979b1eb4b392be094b2f363d6af4bcdc43497b5092bb7905d6d274a5e47057a398c9493b30f0ef8ab645ac646c97a4fe261f62e21ebd958db286bd8ce744289d2c8ef1a63e9425edd32b20b3fa48bf27e4ad43671fa3be269322621e6595b5d7bbdcc86534a7d0ee4dd625c7d3bda8b546a94b259a127e464b0cff9f790b127ebd659271b7196ad9cde775a31aa22f8b7a95cce9b21c469c1c9dbd57a0a1c3e945d92b5e94958e65ab676b9611d235db6f512aa8845ccb554aed2c2257622ced322f7b09d5ec4c18513429945aa0e44daaedcc8b51875f333438c9cd167dee76a2f9))
(k 0x7186d8cb1bfcb18fdb9886d8ece58e6f71)))))))),
⟨(b 181
(b 101
(b 118
(b 164
(k 0x2964c4a2c3d0b752f264eea5170b390e26095b28dea3d42cdc54a55cab97b890b75edd4459956b8add661e2dc24a157af562df4509757a989147395c43d68b35629395a98b41cc28b3b4add2b6d175628b4aa3890a9add2b7587975839715445f94bc2dd5eb211667a8f55285bad43e97e16566855e9ab21e4dd4c2be855bba52b4d)
(k 0x31cadba49ebec53df630cbaccc86cee1f3129a5545c6df3d878dd2d6e9a7cbc97886a4ee6262b311397d9dae434314c59bd7eb7a78872befb2675729652e6b0dad94717616e8142e2ca88baba45bb1662f729e4ce7b3b0bf7dd6e1f1b16f31e3651dde425863159e5b89ac6ccfa79530e9ba8812b7719ec6cbe971ab953b493da89311df67aecee1f211de52c86d1cae96312b699e96f65c3e432d2ae1de362fe1e2fd39162f535a2567a8dc3e9e3a45c52a17f839d93b8d862d7e5b0f5b842a845186ba1542f53369e9754aba418871214cea76ba574d6dd52ac51d25758b3915faecb49c8a315f86b1495adcd5f64b4fb09da96baf54e5de3742167ac51ae2fe1ab6ddcc5aaa5c67b0f3bcb5c665f17))
(b 114
(k 0x50c6da9eef28650d97032066dcfc748c181a5b131d250e4232e664867f1927a3a59689cacbe9fe3fdb62de0e29ee98695f1d2ef27ac727a3dcaed64aecf6625a6564c66ab7a1c6c508db0db6a9015a98b4aadc43ba5ef232464e5fe2dca1a94cd0a591b6dd237412b535b8cd74d0ddf17)
(b 120
(k 0x4842b491b157eaf242c721e41c62c3cf6bb0fb8b93a2f452e671b11707337d2e363165621f2b96a5dea25c4aed68512f0d2d60f681909478bbd459e5653a070722e4cd5b8dbed7627490c1c52975908938dbd4af84bdae5f0d57b5c5684509b2490d50af5762b456a958ecf11e1957a19497ab491a5e176857da56da2541ee858bbec2e95142c3cf59e92f35c216e656bdd2d2eb19a696d29e25c1959ef797c5c4796b98c64ad93d7b867bde5f1b2a72b86b348c94390a4610d9ac6d23123579238b9ceb650c16f577f95b87c6c9a85fb34c597c5c9099a528af62c8dee4841fe6f97c5ca687b62c8d864f4bbc245296d97c5e5adb)
(b 113
(k 0x2d462b2c63a0628d9640dea33c27542af31e0ed70f628e3648490c25863342d642406470f6798ef716a576722dca116a9cace1e574cead4b9c855a45c4695b2117ab57abbc22d5a46c6a4f4ca334cb2fc519218dab50a45c3dc6c215eecf62b6c4a8baaf67a2147bcceba3defa664d6ce49fd766a4f4274aea8d961474b6bccc9e95da1cd63655442dd4409459a851bbd2b6d3637d918aea5632fb)
(b 112
(b 99
(k 0x4e4848af91a144e9212ea3d062a509a9d13b518f75fa14b37121e4fe563dd2b8d84be1442966435d2363ec4bb5ebe4f64227eff286b727f212b64bca9ce67f17145588979fc8def3526a0739f9e6464e4618797b89d6bc8cbac6e1301)
(k 0x10d14a30e1aad242a70c78491b7d93b81975332216a2f714b0991a6c9792bae8f723265a68fb86860bddab4520e2b64245cbe9233ebddaa28c84a6c7bafc4bab50ab727a77983065bbebb2d1af2f13f4293f86cd62e294adabc8b93f65bbc5a79a2ac9fa8d2e5a54b099095b1dea5206851df172fa2e35190c264622eef1f6486135b2433b8dbd49692bc788117f359f97564c4ed4f3f979092123dc52b2e1a59e9a296eb3f9089acc4babd463d0c9ecbe3613b3f29a2948a36cbe32ff))
(k 0x146bf2eacb15a2e4f2197013e93a323174aadc9d93f14e63cac2b7355fc6c5797b15ec35fc8e0e2ae7f25cb3aec9d8732bb9918abd9991727a6f62f5b9ac6c8d8c3274a362c8df64ec2bdaaa6c8c8395e2beea65c86061f425ee2a52b29d2364f65629642a726a3294330a7d9097d25a4af4b5d52a84a58a58dacc6ad15ded7))))))
(b 113
(b 163
(k 0x3ac7f8eb8d8fb9da8c4fdd6af0eb2470f4ab94408c542df4b489fe9eea2cf75233d14af0a1d635d0aaf1eae5aed1c568adb88ad40aec428baa350245c2ae2e45194da4ecb17a8b36a88562b6ca5983ab8ad5768735)
(k 0xaebec3eebe3567f352a226b3f2aa5de6b9d628936a8cd9ecbcd88d5b290f9e8d743d591aadba2850e6462df4b0cf43b98e43cbe9ab42f0cacc5df69fd76662b55d2ba953b20e33d2bb43ce95d3173f2baa127eb7b0b149788bcbd265ba86d59ac6c335d62148bcd445e6b9d62836f5b6706b669016dd948bcd5aa2145a97ad517ac5be9671df173149aa547598f1d6dbb3a8685ae8ef1ae62dde586d31b2770f9ecac5752b1910256450a15351f6cd4a8d7092748c366897b0d46fb2b225461cd5f62556e10b7d87b947d857b0dca24566db628bd14536eb4186fb10ae54adb4b88855edf56a25e77cbda399efb19a5466aef175578af59b6dab23))
(b 107
(k 0x4ac9797d8ba46ef1ae5d646db15f758ef9592f91d143066a0e6ab089beb2ca392b122bdbec5ca197da7a2e2d642f777917242f76dadc6b87961a0e56c5bc5dee43436def8b29e26a73c5857cd61b1b25f2b135b089f2bc1ba8dee4fdb71775b144d55e4fd437b87b9314b9579ac6dd62ea4862e4fe36f76dbfc759352dc225662949ab5e7eeb25eef25665b7cdb8d8bb24c9f92b20f3fb38efa5abc44b2e424fcdb296ef37e46f5)
(b 112
(k 0xb727a52613211872310a35ec2425fe46c8d2756e35c0a602b70f79fbfd4ac11d64bc91b0dd222f0d256a57f88d0d2408949a90d4688bdf502852024f57d40a956ecd2362ce7e46e5e4849ecac9ecbcff5288503cc5d3a872121d6c18ba95ae0e49d1364e9a414a94275668d22e3dc7a4d491c051a4054a91101979359e8eb95895a6b8b8ba46795b9352fb1714a27f358b84d116af91a45862152b27e9595727f211d72b18d242ddd69090d1d32f8b9459191795cd562c5)
(b 114
(k 0x778c78dbac9a8ff8188d29ef512eff14a4aade363ac4aadc8dbfe563d646c10afc6dd62ea53e871b7f92b2eaff48deacd)
(b 110
(k 0x8551444d4ab725e2956eeb0d6574e2284da4e92b0a2694baa14abd44dae4484a1c5df60a1acc6c1cc9aa863662c7f8bb05d621f8b21e4f65e2161a4f44a9ccc5887adcd5431b2be23759297357d93597c5c6ad424be26ad989a5c8dca4f4e92970f06913a794295d1c59ecd5431b27b2b09761a97237ab144290d123509ec3ee2e46e1a8510f8d91391addca4342566a8906d9aa852b0655869750c8deabd)
(k 0x1669f1b19631448a8546bd10a2149a0ebb391b7fa95125f4f21f64bcb317b190d15a5354a5352a5c61a810b24aae6a24d45461b2f08121a93332a5758a567c6c3ae1a3acbb2b187235090d0b3850938d92f67cd48d88d9a8a545cc314ab73994916e45dd7352e917959e58acd10f21f1b26b175e848d6f01177978b71ee9acbe3643e4252e46c52fa1ef2f16e858d8b78b94b91af59ee5)))))))
(b 118
(k 0x15318b310d64b4fa2f543190cf23eb79087b41c4bbd4afc7c13d8fd365ab7a397319f4f2332d97ba4a7a622dca7cbe4258c7ac865a5ac9cd3e2eef2722d317908d727b178fc24cb89e93db68b396d1dae25b4761859d1d6e4e484884dfeef358bbec7d94f9d9331f6d733c8fade7a22f5b30b0716f579a919242cf97c6cac8acadc97d1e9a5353302550ae9a6cbe424bc97c345b4d6e457997d368a2e218b75c6a432f0b8cbd6f4d2421cc97a171eb59451a22fd7b7da3c36622b2e92b26b6332f30a5a713471de51e8a26dea8fd367323)
(b 120
(k 0x5dc40e9b1f24648d3d1f6a58fd1c3d5f7351ea32d191eb3d9987dd0c12daef59ac6cbb923878af9890d8c861bee9b2f2371315e21ed62edae4bc43c5daddee14ad165d3c9ad752e5b435ee3350cb6b90f5b8ef7acf6362b4a794d97b2c9192e65bd6664bc22e5ef708754a5c87aed9f21)
(k 0x29c12e36bf183032724ee7a8ba4650c62d141ce6645d473d8dbec658970c6f722ca9a556e29b1929a46cff452424d6362373526a27f51aec854214b21539131072159bd5aeef097afe0e4660632dfe24257442a1d6f1b13d8792f8d93991b3dee17eab1af0f146b716e21e4865e95569217aacc668b356b3dde2671b2466348fdb6b248f5b392d232e373d17e2dc65c5c7a95b51b5e37357db744b90f8d98651462c857e2ba575530f21f1b2424bcbe2a50f23678bf29b2326b1b47df6e7)))),
(b 124
(b 110
(k 0xb7adc92ce429536db2825f55d92bd45e8b5d2c9e83fb0696851826f9675babcb088f7a8a1a3d6ebd94851accbd252d91361f4bd9eb064a4a6435728251efa214a0af458682c19c8bd17aa327a4f5a6c109eaf6ceb7948ad0a54db05b627aad25222e9b52af4b38a13a941282a152b05eb2b0bd9e82a9f442b24a3b64afaf64a534648c91378115eb7be8bd17b9f17fa2d8ed74b9496718293136a33162e4eb5d25a2c2c1152bdb5cf45c90a5ad4a37ca097228d922dd7b6b9ed7e562de430f)
(b 104
(k 0x584718d929abd5ad4194d3c53e4b4715315edb14ad994cfc7bc3c9286cca52617b29699299dcaca7893b092b9c94787c5c6d93d27b295056e3245eb945056ad9a29290b56dcada72d)
(b 112
(k 0x30495860ad64a7bd0d2d0f760c5c549217b83de53574f8af24b2b5b9252434724a10b6b9ecae1e1dd259687b16ac110ad92b69094596a962ec9)
(b 111
(k 0x12111b292f495860c9460ca47ccae86ab107a2cb4929570bd9d8bdbeabe5244c5f653672d7259588516b4f2fb472bb193bab2ada55efb2913e566ae38e8f210a9a9b0e496cf2ba198d10b6d28f2196adc95895d147cb06722fab771c5ca09670c645d9263454d94516d77d5eadca097d16f53b3aee5654ca589560adcaf8a9152b5beaf410b537cb264a51457852df696b715628d365f71abd9494b1465f5825d5535dade430f)
(k 0x5ac2fe533b12b1326ab3a0e4a68a5343fca5257acb45095e3a6731716e1ee4a4962e5a4b796c3c5087912aa129eaf12abd5b90f2564f455a96523943e90b3d92a2ef5252287295594b878bf296af8bba49685eb943e8b35e95a559e93515ead9089d189b7cd4bb4aadd92e317d948bd7193d495ea54c39bd4236022bc7b98d6a10a8d025abd0ab55e8a1cd45a9294b8ababce6cae6b5f25a57657414aadd824a45692942c3c21652a9a349c92b2fb4f4487b10ea310abb9490f5996725b0f2fb2b12afd6089525b5725b0f72add92df17a25e2e25c609174bb7d6e30471cb44ac5cf90f54f9cabd1ca30494b943051e9fb38b938c5eb957e25c9a92edf95ade9ed3)))))
(b 120
(b 168
(k 0x94b5c25e52d325254cc5d056e3469e1b729afabc18f29ad8bb1ae1cd920e6c942b6ca195f94b1ed653ca0856b5ebf2969cf46197633d8e4a45899250d6f6b6d862ca5a7251a717)
(b 188
(k 0x27aad20e5f4949398fd4cb75d93d6390f23e47d0e5fc5ca38bb3189cd1e3e52c9cc5d26b772b248b8e71462955e4baddee3e4297075ba5d7616c8fabc9491f5bbdd8e72b44908f78387bcdca68c583c7dca4a43b85f3c92128ea583c7d7641c92d1c7b8f75c4f226f6914b59a6c7d8ecf1ca1e3434f89326b437592918b07062cc6b2245ef1f678ad2d6eb15ee33d62ed3)
(k 0x5ac3ddb7211774b18f5b8b77296b2d6f716ee5afc7c6d92172c5c648a56d8c70b4d3592b71cacf3c63e14f1f16ef736e2e31c9e8c9adb475f15f6495f52d745b98ecf928cf1923277ee50a5addcb0710e1eeb764abc838f7a6b6c8384ab254ed3186535ee33e0e32626c715e44d6e26ac7718c718eb768839492c96d9b327c29d9250d26c369d7e53371b63dcb4a6ae33ae4239457ce63e25cc71a2b71ae3146db5c6db8d4b5d26e30d6ee51ca3158ecf9287e8c9c7b6c7b9416d8bfbdc63e4a8fb25cab717f6da5e2f47)))
(b 152
(b 112
(b 165
(k 0x147106cf043b164e9ba9c6088ba958a36428aa752b05d625b2918222f7d2b7873956b4f9dc4a67a4a66e4a68a8764d7cac851dec83859cf6fb6ba394728e182f7a1df4a9cdf1e2fc60a944dad4be88d608f722ea372b1418e3e0ab6b519436fb66beb7)
(k 0x1835f2be3266e5a67f291d629dae5bd932718a57d0e9f8576d7411466fd7d6f2b0c5a895f16f373173f9486bb244bdfc71887aedbe4e314b7b24bfb3c64a8ca087fafcb4c1d6e56770c5d4e7e0b7afa34adb1459cde523ac4d9415498ab4dbe4e37cc5cf65659c2a76798dbc729530c5b3d16535f121ba8eb9498367cfe3eaf18b679399b85cea76f988a754c54d6f370b7688afa94b3d359233d8b3f948a3cc456894ab59262cfe4229c53a425766218aa7a0dbc21d935f93bdc5b95fa094712f7f4fcb689bb267b5f9693f2d7458f8ac8f71835f9fc7e4317))
(b 118
(k 0x51cdf29e4b4619dd926fd7c8ba5c9388fcdc9bc9d0e294df344d59276187bcdca2c7d0ec9af8bb23ebd37c93b44c1917ad95b24f472431728e4e6b71f3bb269eaf23e20f599689ebf64e1fb2723f2d22e4c449cf64e18b3d14abd96dbd2e26c4f64e9331a0cec146860c955225c42abd8af737ca99773b8a5b88a50f731578262954cbdc98af69b1fa7b3c57d922fac92a627592c3a386fcf45f67b478b8df2df4f2d267a6347909d31878b1832a99ef7949391ce51d8229b4f5eb3c10abd26295a69f2c9139af939a3b64c58f9590a6daed2abe3c19359b4dbc242c9b4d1ca0921a394d10b3d18747648c96fd7e5ab7)
(b 110
(k 0xa10bc9ebd4186b792a3eaf152628cf1424f55f6f2c247d5f5f6083ba4c5e897a0a9deb27)
(b 114
(k 0x5ad45256c13d4948b3ade5653e42bb18257e2e2bcf59497d9095f16ed12724e4b7a6b04306eeab9559fb3e3ef72be2fd86182a4d3e3f27)
(k 0x49c60b3c5d8a560921093a7a8caab0460aed6e53d072ee21e624de4a53642272972634f93bdc939274994f485ee4de4abb67b9c9493a17ea56092920f4f29e25582b75d91f41c9593da7c9ca79559fa6e47d362bd6ebb67b8c59caa99bb0c956e2cf077e8952cc989259092b29f2112ea3c960eb76092527247cc1af65690849adcb592862df6535328a4dd823062e254b5928b724ac190d1c988a72976f6199f275797f2f449df23f461b054224efd5e8c10c09cd837f92a9c9592b5e98f9291fa58c52da95d060e4842ab6b4dc968eb71925d56649e9617e3e3254e186a7d4c8fd1d6e1699095b2f70662e975323f479fabd76d9)))))
(b 112
(b 180
(k 0x56cc3dac33dc63acfa39e2c33ed65ad2996cac649511835f5a64262d61193699489f10ecf14aeb9387fce4b4c852795a149b8ab22655cdd922ec60b7d375b967127b3c7d9e14a90b64528a9cf51a59e3e2e56ec175abc438f19b8a74dd6e58c468d15294162ca443973b38ad9bc7c4391f12ec5b3c9c47d5a62c859ef71698f92d47e8e4ad1faf92b2eb2da0857583612be58682c59a98b18a56592789775258237cab32a8b67c7e4317)
(b 176
(k 0x33d3d232f725234c69efd3e5749488bcb5cac93c50f5f1fe324789932919f279e8c92ab8f25b5f92869ddd7f1a75f8ba9c67852b250a23ec91c6f52bad919ec5302b5928a5155bbb3deec716657d191cab34292909618b29acc7c8f967cfc4d5e3945689b6895f26c2babd8b2916a61da3197b95f18330fc78fa6ca195f8fabd2b25a315eee5928a0e0c5fa5a67e3f4711fc1d7e2eb7)
(k 0x524345ae9729244efa63e82b72b75f2b634ed649d0a49c93b5c5ae4287b78c931690bfc1d652788c910697079528d36489f609ded6d7af83150ed70f23d5924b59e85638a19dc55e8259cc5bfcd590b2dafca56f3d2e67f8d36b860b5d8e37cb3dac20d7fb5d0d6e18a0e383528a5adb5ebf251ae2d6a3147352fa5ad47475b8d318b6fd5c2ddbf610b7528648095ba8e8e516b76b087ad96bdfc7ebf17)))
(k 0x1872762ddbeaf29e2f63f273f4bf8b79c93b126b7719531c6bd8faec9e94fb594f9c96b21c59ed69794853ea6978f925253670b5b3d4c9e929c788ba44fe1c73d4bdad6ed312e21efe15f3da78b71a64a52e5bd9c69c95b25fcb7a1c4393d4b98b57d3c4b8bda7addbe73c1c5f56e33c52b0ca096ba7addb27191318b296b8cf26e57e52584b7286c36089bced4383b646996e575eadf16e67e8616f5f9496b1422a50b5d25229542c57ab5c25442b243ab66ba5f6422dc4dcf2d916f7d62b8e4a33c5ebd45a6524a69e4ee86b71022d32117a5bd2aa15b85c55a550cf69a5592e324e4868618acf7196b2d75f2d6306ff277a96916e2de766997d60dacb5ae65a65a28eb75f94b5e7ac7)))))⟩⟩⟩,
⟨⟨(b 191
(b 164
(k 0x38c9aab44d5b6e71c6de897232fb33d5a30468ab4a0bd436deee73ad3489931a98f5a08e94946f9d2f79a92f25e53eb24bed647deb392ba70dea496df3527341b68af2829c941d9aa56b13964d64678c9748cf73bdc3a5ee566c638e7335a6a54a88d119b757da9a38c3970e33dcf070f76189971bee6658c38f0f070db83dae6a574c39d333a1919182cd0cf7b9516d9cb1c6cf74dbcbc96338f0217961ba6eb531c63a461b8d5b9997c844f88fd3c6196fd696f2f678bf23e35a4b83b3dbe19f071864c4a9b3c43bc63e3c6a233d66f71437dabccb6dad4ac868beccf97951998c4d3436d67430fb50cce321f6d119eb52274d9894d3d4c38f5a8ad682ed)
(b 132
(k 0xfd29e14f57eaf2f5f16b6715a382c11ae36d9e1558650dd6cd9e9754a8a2bad6a3acb976cbcaf96b57e7a4f456686e91c6678d174d3c23c3bd45d671d9e661af679d8ad15a4f5d258db67fb0c5c8b56d828ab5c6cf19a5d457d2dc629c74967cca4ec62c73d35e335ef8b5f6a2eb18234432b6d5a1a47366b5e5f212fe33e9e1d75fb38ed2d6e95dcbe866ba51e3a5421b7af15b9971d7e8635c9ab0461b8c61a74678e375b3471a54679d6b51ae33c67bad6aed97c94bb8e91db7daf9ab18d75ad4af8b5a7d367254e6253c67d9e765cc335b65d2e653ddab51dac3093b385d6795e186cf5abac90b5e5f1f)
(b 172
(b 120
(k 0x2b423d93175f471d348b9516197575c844a9ce17da8c84a8c5c908ed5381b1cea7d589317ee799d3c66d05d60de77505ae971c62563e2c466bac1259ac390bc47184fab465738550adba89171c859a38c37c5c47c64618cda8c7d2a2e5dacf)
(k 0x62c58a7cc345c484d65a919a085ac85e2eb30e3a88f9088f5a919a0bfc718ad1b62b582558c919a68eb136db162335ee1add630dc6ad192302f7a9b9e4230c418cda883062f879abac9c8a175a9ae74a94f26438b042aadc3c94548ab4418b7568830e792a325f508b1bdc8ba857e23473a4caf2854eeb15a23c87538a749447c5cb630cc0c5cff3b95edb5a94f22ead13e23e95232a15a9195cbaddacf1437185084c9cf0e3dece24af71638bcd57e6dbac1d67ad7608c11b6b5465e24644da9a2e6c190ab49a8c1545d69522e4d4f175ad4a8bb59eef))
(k 0xeb14360e1c9cb3d1916650c71cd62f2514371c84ba8e32a6eb8c8e7316ab1a2eb9092131f253c6864d476b3c4cdd6f519ee38b8cf0ad73cc63ee9))))
(b 181
(b 168
(k 0x2fc5b99edf2c232ede1625cb5422e534b982c597b6c5ba46307356782fd8ef50e2ed6b86aabc25daaed6dc1c608d75e9bd7a894b5d5a306ba4a4aebd52a4e46db7d6a5ac6081860329b3af491b2c4a845a86c25949ad467228456c6e87171a59490114377be9179acbdaa24d6116e67cbc56d0ddaef0939e86dc5cb219a335ea3355b3d2ce8d897b359e2d6cf25f174bb554235c8b96797a86d5a8897b5c44ece1336acbe2e9724641ce2f12524bd46838ed6ab3d8ae9)
(b 164
(b 99
(k 0x5f46382fd87957dbd45d4a715e2bea6c32d5f6ed0c70bacf1fb538385ee545fb0cbbd4df665b94a58c3568a3186517a8516a94f29e1872f116f723e54a79751fbaba58fdb59cc6795d5d587537d866a2d96e92fa135aa45ca1df4f515acdba8f73a7531835fae8afbde72db)
(k 0x274c88a11cb515e8b90fd16f5172af4eb4d16e5c894b95923947493e396a62876b77dd43f593692ef51a69071d2fb1d2b91cac1aea544bd865460e5ac539537bc1dbe46c4b8cfb58cf7bd44568bf35897272f747bf4a5c4c50ebb35778a1bec3365e30dee50e2e8f2faff9432db2f22f6b348ad17d66a44b1bad44668930438d5eec37d92f2a6c367a85d22bc58bdc5795acca3c62df627d5e33c4dac497ae5ee25e2f5125e1e5722c55ab36db54cc9695085cb3ea210767bddbe2cc7bd45b6b5286174568bb51a691b7a8b9116911169715174dac5c867ded4226cb9ded16f72a27a8793a95a2fab948b6daa33c47beca18bebbc8dbeea28b1df135e94d08f5e8fb67a8467acc618510bb91a6d456aed))
(b 160
(k 0x1df1722f3303fb34ed7d8d5bac75cbdd2252d51aba117a244cb9cdab7d1db5977d0c2de9e59cb3d3eda5f4ac866b7e7b6958c77d2e862dc5bbb467ba4545f64f9519e8bb77b5cff979590ed77d8e62a70b76f8b7a190725e4be86e925eef6b9fe12ac10bf99b546ab35d7130cd7f82a56eed4c5de50ca91db592facd31618d6e3b6b2548a117b56d459b2f2873175ad456ac650ea615eff1aa5a67b439497b316bdd0c8b8c5c5967b798bafd14138eb579678bd446ba9a768ff2a2ef8bd8e5edb)
(b 132
(k 0xccba475d9c7f8afdcec21dacf0ef60bf4b1b6ece3ae9e654babb4bae745e9952becdbacf478d34668eb5adf6872f0e9759672cf3b2eb2f1d23a69e3becf432d25dec6356ea27ad762d7d4e3a4a1d7ca1963cccbe6a3acb1e5433dd33d0cba56da65ccbba67a65d8b5f618baabd6727a3fdaa62cbdb729)
(k 0x14d2725d65b172ee1be6a3562729297191aa29cde8c8d58bba4b79fe778c31ab350eb9e92d0d2cd75b636abbc0ab999e96d143636a87893567d8d8ae918a4f4778ad80b54669ab6a8cf62bdec6db948cd13d5adec5859e3ddfa1eec1a1bbc668c36a8fd286c347ba46b85acf5fe5ec4be2c7bd8ece58460dd4669db63a1b6e323c49a8cda88d516f3d0bab550bac668b1cf4cb9fcb396737b3dee23c2e9a36493940b15fedb28a1ab75478eb1fa2fad547b049a8ad6db3ec62fad53c6a2ef16b1928f0f5ccd8c6659b519e9631b6d73c47e93d9ab3d8a5844bd8c30cab516aba62f2f)))))
(b 120
(k 0x1293ac57969508b162a3e4f4aca86422864b4325254e3e47c175fb216bd9c538bb7d92977887136ef27b736b8d149473ccca1cf5d64f453d0e2f1b0a194861dfee632c948a165e2d7f7597f0ee5f596bfbac788d5ca48ec3162484beca4da19b2178a7e872f23228652335e25ad4324b1f8b89926ad518a26ad513a95da84bb1702c939c9a95983929192fbafccd564cc3b543b90e74ba7c2864a236437f12199da45f6a24d5433d75d3ca68cda18d7978a129ae325f1b2d65363e2545cd3543293695d272c51434d04c9e445a86a2d533e14f75b1b5cc8939e08b935ec535ea6a85ee3444c5fbd725397a9b0df65d5291871f1a26497f3062bea6fb61ccc30d8b39728e34bd191c65744cfb75962ca446ce5e323)
(b 124
(k 0x16b0eb23d3c4d8b5a6ca1dfec638eee20c3ad076f1d62d70e5f1aaa7a78a7cbc4d8f759d0c3bd9e469f1d662e5a4b6ce25ad512a29daa5aadc26e863554e7e9355abae9e4a460adc5bb8c6a8a1609522fb299abae5e2f4acb8cbeb5646bf29e4f490cbea22472f5a92f516265f476d14bec84356da566ba3b4d5bec9462eba566422f480b56fb291c638e4a90cf6871b)
(k 0x139186a325253672b7242cb2861dc5acbc50e5fab2862c3252873dafccdd64bc4f59a4f4a1ca4a6cbf564bc979af2e4f6de25caf16b8b15f4bc5e66eb29e1ceeb14f3d14f2954891cceb24f59ae55bc6c61953758b92ee5e72eeb090d95c743af8ac8999ab8c5abae9e382e325e4c6a797918ed2864851fe9baece3ac4992d7293d758d3a4daf5f0f719b3dafd9d2f16e24d8632ca7bdd5f16b2f758c3728e36bc84a89ae59dca57c57d5b3d71c94ac8d797c8d7e2dca1c8c4f7563349ebb5a2d72ee4f6a24f454d0d3247d3d68859e43515abae36fb))))),
(b 175
(b 131
(k 0x254a09f45c8cf3e8fb10ecf50af49e85d6989368bacb1a263ee4a53cb1b5e3632c38a850d918a1142bd25b2f2b6e295da6d64639df132b612b899195d9bc94508b35b94b12b5d9bc6d92174fb1261759e1d6c76bc6ca789963c8d8ae5)
(b 119
(k 0x49caea841431b56e3a93d2c6395535da65f64f2f)
(b 99
(k 0x638a149b3c4392f19f1169895d0421d9fa12edd2d70a62c45892b6be0d96061afe4f8b9e8557432792b6c174b9cf68225b41d08bf27ad71b64dd2e1af4b7d8db91b26b6e5)
(k 0x35cad2970d21a52e3a9523a5046bc7475ae92727af327a2470d5f9a68d0ef5461aa11af1d5692717e49c7b550ab77a3493a9611abfb68ad4a67b41252494919278692794d673a4a4d48f39ed76c2a110a31e4b1d4ab749492f26911509d52bae5ac9d5141eadb48e889b6ca6b94635d428cb14b6bb961a35c74865e85b633c9e99493a15de53093b2db67f4cd5a23a851ae35d8e1ac79a14aca85dedd282226efa59374446bc6e7a34c69b5e5ee90ef42a2654541313379495b296d78d93714359918ef92b952ac923a21d4224c24e6f4d6797d1f64f48ea15df5d1a70d6e8d30ca285bb271de216ba46e1b413071d6b94b0ea685ae23af377d746857e4b5e70d1e6be94b246f36497922248de61d543838ed35cabd))))
(b 187
(b 119
(k 0x54c69c64a59e63cc54eaad38c9e48d9e61e6f724e33e06d38ca84688951663a696851caed8cb24918e96991f49c67cec679773f8fb19f5d638e9a9cddee33c5bc6c6b8ab67bee971d)
(b 105
(k 0x11f1ca3a5e7191ca2553713b5569a4e64456ce5e66513a4e4ad328c715e4dd96e5272db529392a6934a927191356fdd46972976b247d9ab728c715a1d489a96cedb2464eb955e19ea53ac948cf9bba5ee1d43a89131c6bc4d4adb19e4eb95971d1d6f9)
(b 101
(k 0x77cb42f98f1f23a1a34aadcfa0f74b16f3743bdc8d8954349bb0df65acb5a1467c34ed2c463863cf52654e0613d9e9525a2857a1b5da6ac9ecb52a8774b4c939278e8c724e2bd1b63dbc63c7dda283293172d21b2f74b5c868bac8cfa464504fa7c88da3b511d33932f54a588ea159625a59e835150d74968b7a594197c353a32c6591d04d54176ea208cb3284115f713ea2c4bd9e35e3691c354a32c31d371d3cc5763aa10e9a39197d93d8d91d91c357a3a51b23f2d2a3231873743dda48c399de46e7aa9d04435ae4bd9f4b25a2163ef3222a985bd467b374ab947287f21ee565836d75ee1f441883ea90e43d3661bdc868939f4fecb22610af736abd5a26f7123eaf28248d8e5fbdc728ab89b2d4adb)
(k 0x137246f91416d84badc816987da245bc6c7db4df234c9384ab4cd679e444799e2adae2a32f13a0db0d4a855a741039b5c1d351c8a5429ce6ed69a848688569be5e2b923e4dca49bb7bade3a11511246f91a1968b79b851a86471d11f8d90d5f91f1bf96c8de64b4a396796bbd371bf969378fc8e3acf7294110ef71236799616e6b16ef35f8a308abf50b94869131d458dac8fc34ca43479a1d421bc51a4cd6a144b6cf0d8eba5a65f4e91422370da0b4c819411dea176c9c4f64e4f63644e46f923614f23ca844b95d223d7524e6ae76a177c75aebd))))
(b 111
(b 211
(k 0x35c7cc8c6dc9c6d9891db119592f8ca476112777911247ad2224ecfa2975a41ec9f236e3236c325b72705bb25db2b1db19c48db3927b4ed3dac5ec889bbdf3231de3bde61e5b727ba9c4ae98e207272bb23f69432bb232eb274ac6b8d3a18d3818d79592b18b236d83f8235c44dcb231b7274acfa58d11b6a14d0a7a40cecd2c1acab631dea18d7899b6b31f54a3ad8b29)
(b 67
(k 0x1231b60d77283eea17ae5a2e74b19231b73f49eea35c918119ff7495f068a11632ed33a1e6ad2b39da28a71d691c4cf32471dbabe4948c7233032067db0919b892914fb1c9d95bacf4a1a2631e562bc59a95b62f72726e4df824ffbb1b18e6dc8c759d979cac8a46c2fdcb23366fb196db8ed74ae92bc98d7bb9757c88d93f95b5c95bcd7635c4fdaedd3cd8e3743157f23246cbc6d0f7295b1759ec3db76d)
(b 55
(k 0x644bac758915e5d63bad246476324fcc4eb6ba1c68af9179568718c84af22adae923226ef1b727babb4cc99930895ce856d74ccaccaac471249cd8caec21049692776f76eb3d)
(k 0x8915e711de1cb752ebe42e9a5b68c79e91127323127a5e96ea31c22db4b1cf652950f24f4ba27eed94a94475ca3893d6db1495939a2a525148e877c8fbb7533a32c3ae3666647edba975f255477f74779c4d0987d2945ceca5da624729c44e73a694e0dd526273595d55e9514ec5b688790f77ce448de648e3a34e564fc67a4ca593994a56afb6a54256f3c492726f1dbabe467a1e35e56c52ce32c6baec6bb1e0632c5dc0c6bb1e56edd695444493bcc2a2deef1e67123a475e63ce576105ebce462f63b752563cc2aad7c95d24e8edd4b093d23b75129c49fce54a0aae518ef32363ac7adb6292b22211ba52232bb0896956ea492861a74212ab5db95))))
(b 113
(k 0x9fb24799a1649111b7bd6857ead1e6ba9a19c8b94e8f311d7db4c57afd5a59c64a2c6b9a12fd5adb24e4fe5619ead91bcc568a16b8fb17f23ad92393c750b5d2561d494dd4924286534c93bcc329049388dd479a49cea32481afc4142ef4ac8d32ac655b3d0c9798c78e8216c43bd5b9115eace24799678eeb4da52c9cd653a1e6e51ca4518e49def1d428c94a44e5923cf5a5512f6b8ad64a743cdee5dda61e6e55fa16da32479903699b5290c76490fc9929ada4e859ea5431e4695923618af0d795b1cb096181bbd422fa7d09516e7d2a99936ca46192b6544a9b5dead1d231dae85648618c795b5c9192b11f236b8498cb6da6ed)
(b 112
(k 0x56bdc56cf4b39675789b0ab7db2d0a1b47bc348790e5761a33eda2de879ea155a5bc5fabc9197ef717d2d9753885742b2d4ac907a2fcc9428cf43cfb0bf75cfc648f234d6323578fb14a3252ed713f0f658c919e4fe1b2715f1b087a6d93237bb14465ae48cb0cfd7211ed7315a6ed)
(b 118
(k 0x8521a4ed5d508216261c586d71a11e8a1bac357e46cb1a9cd723a48d0a5f70ecb7c8869ac1bcd6bf23a2761aa16992325a91b3de6bd1f230c5eafc30df6f9698bf21a8e96b91be59e4a4a3ba4cacbcad99597c6c678bd5fc8dae0cf5fb0e1ec523a3b48db1495176ea57491eb4ca91dae95448d8b7d18a315e6315863163b7538843e46c59c88b1873d195a8bb4a899d4e8c3cab148edf65243c96cbc5fc8ca382de1f7591bcc2de471318e315d2575f6466471d428adc7494ba49695553e332f29e5b9732b7296bc6e1ac9)
(k 0x46443e5af314ab91de3bca625aef4990f7bb24c521a4be5631444e3614ab995be442b25da4bcc510393bb43ece64a6063ee3a10a455fba57611ebd21a59cd0d857aa1232435e221b192cf27342a2987becad7af92fa4ee1a665f23433b50c7497a5a254ed142ad9589517493dd495a4ead27f29b7b25ded721a3ed3a6d495d9d0a48c50b3c21cbafb628bd0cf62ac423c42a55920e64ad0f0d5e92f25e4510ea712f2b62b5c50e1a25450d1f0d64c65d235c5092993a54f923628497afde237f2723b1b0876bcbd9ec575839beca18b3c365f1b1e25c99338897b3cac95c8c758eb638b748df6f929e50e360a6d7978b799a471949ddad3)))))))⟩,
⟨(b 124
(b 163
(k 0x4ab1c9d2b4498cb46897569353e840b2c9ab1c6a36c32d2f3586818e6f94cd52ab92ae4d4f21e53a2eb7d508db40c9aa5572d512a524355e6869cefa25576ac8d52ae9516648eb6a5afcabbae6ac10cb296bb3e9aa2b46ae949fdd70a4ac6dced232b34bae94b4a66ac9)
(b 175
(k 0x11b2aead37a1f73275192564439653c8c944d14126dd639927dce8a8a842b6c750e9491ad648e5f45be9512a2ad9ead4aa9232375bd2923a893f19f8297e445a6b9b695b2c32b16f1717a4558323aea54aaa562043ad8e58da6b929e0f79e2cd7ec18d8d309765ae45e8b7dab062f0d0ea4446fcfd12154a897443db497df542073aba84648f39dd286f8c422dbe63a84c13e82a96b584baa1ae929093247f5d2e7491d752ad5)
(k 0x9ec3c59e237d1c58893de08cbaa8cbb3dac88b6c9c8bd5a864b1cbeaf5da1b444af5aa1ab6d1cdb5e3d2b1d3322c8c95e94b5489337ab74aca417ad58e961958bd8697d17b1d1beb517a326a32921a6fcad2e3244ac7465cac91b1eb554891ae4d5325b71b2563a96d6a88bb4e1a48c2ddab2b1830d3d22f52aa48ed246b51970dcc986d66845a96d6ea56b25b4bdd9ccc826f0f0f9d98b6986d222811aa9549cac769c14aca46989595c5d764f4958e52cd92ed18e9519618e9632d2675966b55490d176dd196205a6b5276c90b936b55b72f)))
(b 152
(b 160
(k 0xa931c5a52a3757ad517a704f217450a4d52c527656d6631491926857bb244e8afa88b34b951548c10e62bd0a25d36c57ba9c193374f5ee5c59d1534d19274eb6396477d4f6a22a491b1c4bee2d52fa205529789b91b16dab518e2f42f6677d34252d5697149cc8af90bdd8a31c63eb6972fae50b1d9e5e574baa166ef764c34569ee4fdd632706136c91933f1ef3b0b26aacd4e59cb3a0435853c85eec9ad93f56e46db)
(b 163
(k 0xbb08d56aa45d8755095d4e917548a914b54bdd2ac312a4e8e550b1c6d827676db619571b61e5873f16b3dcac1bc3ee64f73b63ae436d72186790ba275723dd4259ae869276a12ba79a4869174a8a1b534ad2a25693015cc94b919d4e09b33793bcca965d548f313ac32b6db10da9857acdee25c59a2db73f2973d17657d4e66472d75b73b2d65acc39d92f2b40b14598b58af7b88562a2cf229c95a5c42b6d7215eb312a9750b549f8bacfcd2cecde57e96154a5dd50d0fa43566852769d16625deeadb88bb15a31e46f72b64ad762ddee9718e535eeb31b628586e527f3bae9b32a2e69bc5379245f664516648eba8512e42d2d52c93321741be1b535d8432ba0fa4537a12bb9d8c37295d4fcb5cad8ec1)
(b 164
(k 0x5bcafa96c30a1458c50c95a881629aca8a555e30d821d4ae9bcdb304a6b24af8792555e394c1b0c574f21cd2aaf37b172236c459cc50b942d58a315b6af428db16ec91b65456ad532a30f0657472e46bec54d92928a2bc5ed36a2b536d8ef7)
(k 0x26c62db45394b1b456a96b3116eb2eee5a88bb0c9b5acd4b8687b276e52deb3102eb6d9770c9868d5b6cfc758dbb58ddafd14b88bd629836d8d1aec9eb0ebeb6d8cb58d5b6cce2f2f167cc8aae644ddc5065b462aecc1b6c5c6c77d618c51ba366a962abc24ed6c72dedb759875f46156e2b78258cebd77a626c9ba15af03da156f672bac9d18b68a1aea14d52221525d3db14aea57163542ab24666d6c549aec6295258576315b6c39dcac30d8a614da5847518667526b395f544c364b1552514c518ab710ac95e8b71ef9d1865e5c1628b76adb4b4d352b29))))
(b 96
(b 164
(k 0x64ca58ada6c4d95bbd93fa59cd96316ba9cdbf1b2f6314bea9a8b61cbc648854870a5f5552423066a31e8b31a86b612b3517797aa586e518a4855246c9ad548dcfeb6db)
(b 160
(k 0xe514bc296dad8af13ac9a8a2c49a9c2cd930d1be1cd6e25526b521a27457542d51d6c52d52632d921966cd8a9d17ab55b90d10db0d9c31516931aa3170ab7296c942df4458a1358b7628d53255e4bd822cec518ab75abdc546e64ff162ef29182cbad83aa8450b146a98aaf316255be52c65ddc65d6d162ce1ac11d6af985a286fa14174e6a1cead52653c429615ae156e3145792f45a149f84fb97db0d64cd4a89355091d243359f8cbb388b14321142c5648c90736ecfd6ea91fe2b486cd6b6b395b15e6b2b6ad6485cbdc9faa56edb)
(k 0x5dcb3aecc1acc63bac97862df46dd5cbbcbe232b27e315ca4febe3553315e5e88564cfdee30b392dad534a30a8b62df43dd7b4d9dc746f8b9153454287baf5356a8c90c12e87464a1464b0a59192bd25eb38bb64aa58a3dc2853e95e7469ef23956f6d1ab4d4aca47b8ebaf98b0eb63d7c284de2bd8a16eb364bde7e9584eb6ca6aaa3dd923f15b57b123269aad1b62a58a56d92c31677dd2e7721)))
(b 75
(b 187
(k 0xdf212cf0d176c330ab525e26ec78e951948c32a6d391af42d50d8d8c30eb0d908c32eaf391b04c28b3cfe423dcd0a9e36277718e8d35ac798c7a8bde46d5)
(b 180
(k 0x13b2da4e5591659daa55e48c37aa4949ff9093991abdeedd16647446ebb350f2c3508c316f61548b32aaed5a929246485023ad6f8318390a746f966af25295cec5ac6d72574ae9bc7b9599dadc7bc8d7ac70aacd4b5caeba4ac91e745b87561c8461c358ec12962ccb5bad8e30a815d951102b30c1758af59b1c40aee6a6acb6ad494cae5e64ca8abc3feee48d5f170b357c84ce8afb6ca5ee2a31d20b2948495d7676257a12ea21bab10eeb37de425cfab748e36c525e4bc8e88ec6d2f8f4d46395ef759cde5ac9aa2c639358da5c4b956af0c7a891d57bdcbb5b8abc6c31e6a0db5157bde46d5)
(k 0x53cafcccb68d59dc748493babc84bcacf291122a26f127356a96d574bcca44fcd58a24c37e858f1b2965aca8b966a64c6395757e0c6195762dc4b5d7caeb05ee544b0d748bd5e3723)))
(b 180
(b 61
(b 112
(k 0xdd0ed97ae47691b4a5235cb1c7988b2e486a9dee2e586c90ab2469f5cb547992314f1712f1b7b8a74444ec6dd648c97a466f26b0d619712524be2e6f14ebc9375bc6d66c5)
(k 0x27497a2c6f8b31e6c940abc9791d9db1cbb8c9166c58d8c3978c132459b14ae90da9c852fd0a5c57861a9c579518dacd924845792961cbc5588159c6d8a6cc2de3ab3236eb242c363aa495881578325e61565686b1e424a65f6b145307bdc2917bc875e0cb6957c2af24a5d75318bcedad8e414b89bdc2d5c6297964c36361d71797cd4638c54091d18b21aa951252c39194f12ec721b1726b29326a89719ac8eae2768f182a72cece4e416aad64c746e8b76a8ad29d9264d8b21192326da4e66a2d46298b6af76a3231455498562ca55e54486c5c5d5ab1d18b299b85aadcc105bd44d0a9ce66156ac515a20d5e4750d12f355999153b2636f7))
(k 0x4848d88590ae486af44ee2e4ec6ddd642276b315aeb8db148b8bbaf86eabdee32b7319717978cb66cc79179abac6abde360c554db4abc86766f17614eeb97897aec1ed8adb9d8db7bd9c31e4229b215c91d32d6a57d821a4afc84cd8db75a2b2f2433b62d545d883ad899c6d6636c90bcc9086356acc90aee7612e1fc6b568429ed42af086bec8eb31396da9dee56c9793986c5c76ca48b8dbb7c8586c9))
(k 0x59c6ac74649524ef0b2930a193032bb679dc846095b6491d1935118e4dd93ef508d32ba25ef75eb261b1b)))))),
⟨(b 186
(b 106
(b 201
(k 0x13b29a9e9679dc0c81c2499c5c74cb42fe2616753afca7c1df60c9acba41969a4ac4cbe95dbbcee063745bb0d0384ca499933a78ff12ec3252a717f99b9e1257496d3c89ca5de5444c90d6ebfca3cb451cdd7fb0c4b57e5568ed77dc843a69e2ced70eb4c96d6bcf6423ac971d6b716efb9998b08153adceb2dad71f638eba1ef89ccd0e531b)
(b 187
(k 0x27c5466ae9286b3bec7492fc389aee6a257450a55c7032062f65e6066b092ba26b5197cb4979f62d73917dc692b2981c7c96955978b928e79143c0a84b3d55f6574b39ce79284c0d5613211d2948b5143293726e4922852251d82acaf41b58288dc65e51c71bec66bbc72971978c39995994ba4a8bdc556670990c8c5b64229c51bbee64f49ee2d67758a713ebf0a175adc6bbec948ab2c789193719abbe861d2a12d463f5f2f2a2a295da1ca6471b)
(b 208
(k 0xa724a27ca19256bdfe532f24a39e4219ac9287299ad3c8f92d2d6bfc5e6a53ca729e97908948f75fbac4b89794bfe5f0926a304bfc454f1aa5fd93091932d8b93b2872f9292d15d6ab064227c5f8a74fcbc205d70994bbc4965e4bc628c5be93baec95823a45668a66c4c92895accbc335df3b2a2172c9848951af5d508a1719a50d797a5d8b3594c0c15d9a7f94755943618bf28f031dea76b8d728b7d12b590d797c1c5f5fe59daf3b1fe18b7da18c3649af359489c92f74c0c3fb5e3e53c2fd16265c6ff35ea1b0c588b117edd5385fd7d86d790bec4d4be3757e4d4659212c73577d0d5632cbe9899d965a1bbe2e2fc668cb5f9dc949ab9aa5ca1894c25512a254572279abbdd659c7deac56935508cd53bbdaf1b)
(b 215
(k 0x45c27ebee522e1cf3390d3c9d935929359085fcec9ac84b3c4e9eef2425fdae3bc839a79aafe5a25abf17f3b26b21a792921b21b3861ced1f2772124b2da3bec5e67625b078f91332f350ef6bcee530323e53ca7bbe52304bfb94e32faef2fa96c446374a5fd8b299a9554a4a7989bfccd2d2e24b6b253f12336d694cd643092b22dae52db899c96b1d3594a461cb6432322e3be9e524a88d7a2df491c866653d45949291de1be52eb16e2dc77efaefb5c5cb68e7b5d3e6b1b)
(k 0x4d491afc4b8b729971978c372c244f9355f897ae8a3c9566314c8d9653033565b9211ae48587355f9292073518630d2b21578b78dbec9291b9e89728ed71ca53d2ec91cac390890e949092d4b9178db266a40e52e921259f129292528e8899194d965e4a626514a8c94a1cf4a1ca63653ca1a261aee553a1acd2bb47908eb0bf4f34e24b8711b29978d3c943cca69ebf24294ba4a7971978a7883b1e0e5a1936b8bc24aa93b182c98bd1cc59ae4ecc94362e5c4b2ca56ba78c918259752a116eb3a1c6e6aef)))))
(b 118
(k 0x135187472265ceaa5c44995990d365a5de9f2f46cbda1a56d864a52f2bf35969334ec38e9f358bbec8f94f0af9abec9aa5e2f091d257c97c94d3c853e57c38d461bd97358b9291661bd43356bbbc9296794890d1c96cd44b69f8525b6912161d35d26bc89ca42fe6b212da4d6432d35f177796918248490cd5de0bfc4cd70ab4d3e36b72a256462ce6269795d2aa51ebae32122fe5b5b10aaca5230e5b859085b6e32f1d221b71978e92fe5b21159a2aa32917a2a75a17e3589ce69b23)
(b 110
(k 0x4a494d4497d0c9a893879febf14e29e8e4e490abe4654471d64718bda8d3452dac2bcfa6be273397865cd52f15f2322ea78dba4a3929187232ee5e43c879fc53aee7629c4ed4f2528f1f8392330a7d19a4f52e33546a72b628c8bf4d0b358dbec9c9458993b16d57ce63e4d4316ab2f2bb3b9283f8c1bbd34bbd7c4d5d25fc1c2166a5b557152bfa698387cbcc18c5878a3539075fcec289126bed26bd9643c8932cacda50aaf94c0c9492583a4227e3620c7d8a38da849e842cbe52216367d9a8b31962bc87a15672981873167290b394c6c2be7f218993d14b2115e2f8a89659a9fca43356251c6d4eef)
(b 120
(k 0x11caca848392f7b96222c39c1c5c65ef75f8cb0e6ab779071143cc941567d77cd52e08524d441b712b895310acb9aac48393555bbd5ed513644c3ea24aca95963bc94c6d5624c5b92925f2581b2ca793577899c3e36ab4b89f0f62256e2529781b2ca1921839252873d8d85c9f446e9e859aaad5e2532f4d58657486d3c45bbc90c1c9490725aefa7cd4619afa794d968b8c861f2f44d76e315e4a5510bf095b8f7236932bc428893dcb2b7839250db2106a1d14dc6853c96422866a652437526b0d5d857ab43da84a682953f5fc6ca45dbed86cd)
(k 0x1132ef251359f8a95f8b17689f738a9c5c8b97638c4a61edd57cec73832a94bb2a69771cbd86fb16e2872130d9a212096fb0b7a192587c6d7ee76a92909b9092959c3c5abeccb6ebdc9a91bb6a7a27e4224c8d8b510b3551bec4593590a256e4848485f53ca57650cacca42acf44d64ab511b21598fb34f2907d9a9712898939b352acf49d91b45d7d9aada2cc59c6e7a850aed6652a51354b8b78d8b71323eaed3e4d43c8a5acca465c6d162c496a145b8854cd3d67217188929e225469f26a1b55626449c1c39aad3e2bb0745afc8792f17321173354faec8b88b81b2daaef)))))
(b 163
(b 97
(k 0xb3ccc619437196728ec36bbec9792512fb1afdce4bcb39fc50d1daf0326a48c9acbec626b2f1d74392bbc495d633462bacb3b5e0661ddf2b)
(b 118
(k 0x30c9a935a3bbc6696726b476b92561bec9a9d647d87091860f5ba235922c4bfe8461b8d8a3142554f7f1d39966cbc58d924d65e3ec6ad86e925e68542666b2bf15f61c266723)
(k 0x2fc24775146e325eb9618b90b13bab59273ba457d867b8dd7f92f75c245fe2e24b35958e92a36b26b2b1de666d33d12519b51bbcbe9e12f6b8e775ba422dfe5a5d70999a5ca78ef9794327b3b30e5e5de5e5b72f2ba5a477c97864d6df478195119b0312f81b9c81b6c97bbe12b328e3146db8d622c446b3418ae4bb923333436693d5cba49e8b9171dee665e28428a544bd3b84a0451e66b17f93391b8d860f29928ec35b8c3147248de195b6ad2b25c65e2067ac515a5ed02588b11030311ec350b35ae333a52c6928b1a8cbcb48ada8cf4bd89512b891b771b48dbae95da8cec8692f286285af4761ccc2559a508a126695accd5bafb)))
(b 165
(k 0xa1b0c5de87232baacc0c6bcacb88ca3071a304b88c1cce4d5a196ba684245c6ad17e35ca25dd1ac14a8c10516ee14598db7d94388b342b4a3a55ba3ad82ef5a8c3246305d7850f239586445d6cd097749097f8c1286b381b8ca38c727297206c195b5d8b35206336ee40cc91cab7182eb7786119a2cdaf77e352a30c5fddc598af64986e328639c8ebf93e30656d7628a1a7c59b5ddb2f)
(k 0x3fc36d2e1cee3a78652bb6f2fa64dd74f778eb2d6b194f9c95f99b34444eee33be13352664e49aac5ca6d935272e577cbc60935998c10b1bb909998d760cd62e624afdfc5c58b172134988caca7861bec30b4f9cc0e0e53cb38ed61bec59884ce5f7039d9710c3d6ddc409499cb8cd6895b6895b168a71474ebe7ad718640e929ed365f1f226434868c5d6ddcb8bbe5e889852ce47d2b592b31329a6b7832f9c8509d4c6ad472b14868e55a884b8d8ac918a425637db6cae9ee1f76397d466b23)))),
(b 185
(k 0x54c534355c22d59f0f7b94330b4b8dc7c52ede3acbabfd8e33c56686ff1cb0b8a9532a71b878d134cb4967a5d4ca6cedc250ca6a871b41dd3330d58a86bbbc679ca534a6de69ee983cb4bdb1a6a8a6b3d438786acecaed5caed0c718a11c2556a996395b74d858ab23e33c5ae261a9329a36c70c7f125344d9a7c4b861b6710a8f95f167dea14afd3c65b949dbde9ae706dc686abb47f8c758dd69b438dcdc8a915c58b1b84b38e75e4cb9678ed3c39d6b1b70cfe3e1cf1ba98d555460b9c6ad5cd88d6b9e9f1f1ce62cbab9e3f1b1da2d43969ae770b6e6f27)
(b 193
(b 172
(b 187
(k 0x1812877d10bb5183a90fd66de421b89e684ab06aa1d4b6cfef2a9123d58c932230532efc58c9246c73ae1d6b52ab3e3e5b4fd192991630d749110db222c356e243abf453efe5be236d2db0d1c25b6de33dfeb519e2ff8db79871b7ab8fb9d525cd2d2f21ca9f539335f2beb53ba215822a4baa16f2fd5eeb4428e7186555cf87679632bf671ff438d8e918174d0e662bf1f1ced3a7c2caaa9e27fd5bc9676442a5cb5523e08aade7de61a53ef64fcda987bef26db71)
(k 0x774a1f14a191faae246d9437f85e8e26d2361c79a6c96788aa7123fcaffb46d8d9c49b5837d2fa3668636eaa57cafd9c35d7b431b355c4861b245ed0eeaed1a631ca78c1aab4d325ed6a4ed2d1a75561877b4c3bda64cdd399a1be4428b516a6caa49d8e9d3a570e52ca18d9a5aa62242c2b4e742a162c442ab467a6442bf42ab9d2bad1facdba8afb6dc76d2ce7369ea18d31a6ad19eb5aa8a7e34a79b4618cf289cecd19eb51a634ef247ca7b86aac1b88e93a2305a6e119a2c47288db2ad63e74b3ca59d25563ed74a8d31cac31627c86d5ab3c8d9ad23e226fae5679b6e71d21dec1c39435b636728c199b5d530d))
(k 0x41caa88dc351b5347c31ccf7b9678d91b2174d70cec196b5868e5838f712e8ac3caebac43ef655e76e1a98e51c70b20f1b28715276e1698cfd0ce10afa1c55fe32c5d69f0714d85b8dd3331b657474d368e2e6cf2970f0feef12a3cc42b8eba53c64d7e9a325dae9839070db91d36172d1b641eae32c9fb6e9a2763dececf266d78690d0a6b96473329b2d1df4769848dc30d32e2aadb869533fa985ae24a7b84759c2aa8c71d71ba7cfe3f27))
(b 191
(b 172
(b 205
(k 0x3b42cede6746389567c34b7b6e3e1db37ba9992965bf177538c618d1cb94d6d93baf98186c7f62e50edc48e91c31f0c773aa4beb243252ab5869c65f4a6a5461be447f125b532b513223e95548e52a56b0d678d6e24af98968be454868cfc9a536eb0d6097d6ce1c5696d4a871768cf1675317dcf991c5d2e1a47c724aa7ef3c8f9d5c5e24a9db69b7933238f3e1d717a3a776b102af93b3471fab96d30f0da58ed17dafbe4be8ed8fc36eb4f)
(k 0x4abe4cc8cf4689560999d08c10ea38470bb51a665c94eb46fb0d37a8593a42c62c70d4e66ad1d2cd0dbd6b9cea19fad23e39d1e454a98d23fd586d34778e0c36f22644ed7657a5429a5d4aaa44aac4cd1de54c6dcdc39e9b1fc3ad59e3e44690da69f2384c3eb56ad135a61e1a7caa42a49a3af5a956095316bad1c2749639b833ec787a98c5d2cabf3c91d34a6bae3ed119618bd1c7e9662c87d4cd1cdec66b6eaa921a7a5da54d6b9972877d8cb6a547fbb5b238456e645b61e4edc3530af5a860ad59eff0e3a6ba6678921a434e24dd1fc489919f0d1925a872ad61a81cc84ad3467829c4ad61781))
(k 0x11f15d85d4c7483b55f0fa98e9a390785ccc3a8cf868e333b1f19e3b5966dd3617371a6708bcd34759535329a2be9e1cec76785ab85b71f9f8f71f2304afe256a3e4e3ab8afc44e31ca102b5c497173b2e9a316aee261ae11ca2baa936253622b5708b576b6e6f27216385b6778d118ee73d25ee9acf13fa6a67538792731231d8631d9e61ce57ec3c5a862623278f8b5878e71cfb32e37ba6b866f3b))
(b 187
(b 176
(b 145
(k 0x8b2ba3a8e19fecc285c222c6aa86f61431bafa8769169e698b23e52e3638ebbc3458f31ca17d9f1f0beb3d6e24a19ce71867bdc7485db9dc2716a838ad5b781)
(b 172
(k 0x6b466b04f49672eb8bd6c6c8f8bae2f5ae51d2334ea1cabdd6c44af8e5f4e44919ce16ae72bec9389ad1877b123e68e188d7cf4bf5435ee04c39b10eb1b61cc5c47121d45f8c974b36f771)
(k 0xc70e787b843961e2bac119ef717ae5a3bf4b398b7b9ca6246256b8b2a6304fe4ed8f5d12662d920d18fb1dcf4f196312936396915389317715ac44508b5888e78fb95c22ce1febae10e76fb95b7271678f9675e8b7eeca1d2c386f767ea8e167488c8c7f97b70d9c6a8f768b9f5a3fd5f1c2db434e6b9eba59cbb97bb3fa4c5d7722223671caa191faffa4868c5b8470d9e3e28777bab449199dbd9112cf1faf87bd9e1bad10d70d76d2324e71ce551924e89573d74c8881bd8f7a1af7021b6b32ce5bcb3dd5a25d5cf8919ece8db6487d73deee31b)))
(b 172
(b 205
(k 0x3bce527f7953c74963163b9ed591918e12c6cf39f1bb38e9317cfbc8cf5ce9f0d179ab8d318bbcd2cabdce4658c3062b870eb11b3e24748cf1cecd644748cf8fde69f7b19e32efa5fce3445d27f91152ea76d)
(b 213
(k 0x176e738a34dcec93cac119eb530e34d2d2f34faf8f4dee86bd2861cf736a91f5ac2c8f91fb1943a999123fcd25b9daf893312132e9afc8cb68bdbc8b6b3e465fdae31dce95d692d133618e75adcc8dd7e16552865ecb1d0fd253ca1ad6177d)
(k 0x4aacca10ea2971f868a1bfe7ed119a214328e5fa50c3ca85525f5a25ecbdc7e1bd52bf0b2a653ca5967b7ecdfa2a74fbd88fbf460e7d8b0e1bd8e573d3ebe48ca7a746991f679ae38592958696f54ca9d7c62e5a48ea74bb6eb44a8ff9f97a5ec71ba49fbfcd5c7f5a5ee17911822f5c642e3e2f62230c57ef32d2222236f58d525ce3f23111a9ade5cec76723e35363c39635b469c8e3657c8fc8c42db5ca999735b4afd9e2275d6869154bc888ba64657ece4442cd11b9f5686bd22a47dd2d166858b4c73c7c245ce34d364b5678f872c7dd2d12c66c6da3a65ab3aa61b89)))
(k 0x10b2375319f1f0e16586dc76de38470c7431d67d6a374f8fc9c41e1e43c91e24879c2386f36f548658c37ba0f23698c4b4463d0c9fab70b7f8d529f752ea48d335f246c318e1f4a7dd4bab8e174321e51eeafd74ccc6794f779071cadb8f8bd1c6ef2d27690d65d3c8fa8efd749ff2d1b5b38cb1c2db8e94f20f1da9877d3d1b6986fc6c8de2c6fc3d432374f8f82f7678fc6dff3b)))
(k 0xe93127ed1ca9a5a3be7e5c470c366f27)))))⟩⟩⟩⟩⟩,
⟨⟨⟨⟨(b 107
(b 83
(k 0x47458d443487d58d042bce24ccf29896911375a085a4c32d22731175a6d075a952d21f4baa56a21432fabe6252cbadac5d60b8115e8ba6b44a897d5365e3225f66351a594b51ed30b2d22972f07997de4434ab69d292f25e03b29ad2626912f639f6faa6d2422e3622c85285de28ece475671874b5790f48c31d9e8f22631d86a114f18f2398bcdee23ac74cc6dcc6135d)
(b 88
(k 0x1f42c90b3eac4308793a87149ab44d68630c97d2c61bde46a11561635164839aae461cdae20ca1aace11ee70c8c39b5c3de461f5c2932fc6ca8a5e9a8e1958c32b6bf15d91d2c7bb8666164189f4850fa3cab44c696a194848a3c45a6a7d1312695d429233e986a1a09ec4d5fe644aea159247c509cc5394781b4dae2af1b47c4fcbd2697)
(b 89
(k 0x42437a4c424de790afcbcd63261250a5c33da6a30a1975428ba2c4b8cf51891c75a68186d25c67a8ca1b4cde28d4e4c4a5c6c4a95136d0450dee0da93a5ca4cf459b6871693a889a490d9a91b8588697553e64dacd2ea1ee6dae8c4cd76a4d436d75ea912464a596488ef19ecb519690f63dd0787332ab25f5f639b67d)
(b 87
(k 0x1d485a8471216790f24258e21d9a488c7142731c28b0f24d0953c9d42ad966106f4581bc8ecb48a4cbf1b07989873196ef488e11861debf21dec619bd16415464243abdccb09b8d916e1639ecba8d121775a893329729b48f718ee1426ba17e7107dbab26826d19624485a84284af79196c73789aa8429f4ba8b2ca8b866232c3ea6c47e366f6b90b0ef659a74f141509bd094987d1ed3e8e44995f3e954a88d13e95d849c592970fa666d24a90914d50da47996750d06ba50422a866a5a4e8874458459ae669289)
(b 81
(k 0x1ccafcbca49572570b29652d9e1768349d29031170bba869cac66914abaa2546973586869097293a5189e422a2426d460c52e52c71489d48d8d791822a44de85ae8931467b21e6ba5c8292f69b3d2abf21a4d6360f6ef1ee8b1eea35f9231ee891eecf639a6ab2baaf92f699330de8b3d94b14d7bd7451d2512246f70f2c717b91b4d9ec3)
(k 0xf711657d86a310aa71266144dd755622c5a4bad070a216baab0cda5a9d12c921a42cea25e6d3d42e875988d3499ea5d4d690b5dbe8452ba85daa7d7e4bc25ea253de6bf30d4e3bc6dc5cf71ee24c99c26fac730cb490da08c7a69a6435decb55a44668e13898e28c8d8971a6a728c8f51091891d3d2d3ef35f87bbbc3dc6c3e8a7212970dad338b24918ef7b87584b1d5695))))))
(b 87
(b 83
(k 0xb10f2286362155e4bc435de2bebe5565f91126b125a5565f095db5c57913126bb2bdae45db6c325e3fdbec71ae24c6dc24f71c6afae95d2ae4c5e6552ba8d85b240c8c20c31b5098d5a494d0431d550241464eb52a2f3a56369254444e6616cd22e35e1230dee424a7bcd5ed1)
(b 160
(k 0x31c6d94365ac4698d155be4af865a5e9e34c49aac872bc84b2e464c46fd061e505358b84bb8d434bdfec92be17f692675fac9418b8a8c8ca09de4cefe9765891b4e5e1f4a19238e887898d353a147787d65a6e962d6db47d2f84b5c9892f4d895e4457afdae2ac69a265e65681638476890d0fb291a6e343d2f47d9223e8121e4adae7d21e9b14b3fa1d96e1)
(b 167
(k 0x15f19a22dfeb11de44c81b4d423be9636d963bc42d7d5e53468d44398cb4d88557d2e5ed714f698d3a582ad459650ca0c8dee34c4995169d7e5e48c42b5d0357b24ba969aca9634dee0d350c8c69d2ebe34c68d3458951a6d2c6b5435f97b0c9992f192c7af897aa69a18ec335d5e2bc6b9e4ccb8da6e1)
(k 0x14710f6b87364cb457ecf2b0b1668af6492f262ab0cd81ac46584569b84a388fbf6625666a14d70bfc45f5e5dea2d397b252f4f186196c36f8bb08165bbdae335921963255e7d193096d8c318ec9135a8b3477b5c60e1e43e9ae13d8d71a6c91c223d930d256cb20632daedb084b6c6bbbe5b0f4bd04a88d18487ba198718664a3ca11232466d6193564850cadaf51425ea0c336a3c34f3235dfe1f2d16495f85de4b6955bccd43e8d361d64668d15d56dbb862eaad7859f351061eb6ea23da250ea34d9785797ed725ec9156c72164bce136b4c9192b709590fa8997b0dc733))))
(b 103
(k 0x29b410c397d7c8194153a14578c31debb2bca08af61e1d064bc57b5d2e30c61a857e53c97d342ed9f1b23eafa5850afc9792f4b929a5b5c664dab130ac9428a1e6446cd46188fad6d7afcbd1f0d11630e9a53c6997457a1444d363e57c5db5c97903a0b0ca68c369b3e1a4bc97dd48b5344690d50b4c6192f32abe52a312e698430a60d54eb1282434a634e0626a8953abdae2c4a0a142ceb432cd5921b43dd045888d50b94c6ca4a4a9586f529a52dae1ed625bc94cbc45e0c97abd86cb1161b49513ebf2bc85a95921148b0934f92208b0d5092abb23a6657ea5678cf0ee57d464a55e8912932a8497a9586e3)
(b 105
(k 0x28c44b2c8d19e4bc67a8e1e324649ac326be9aa3e1a951ee0c351c3ce208b61a8e5250caa92da692db4c7ca6a3e1aa5)
(b 101
(k 0x29a53552cb2a225ea9659c68514122887917aa1970a2266a29c61935729a6b146975282592047188b5f88b589331c74357d74a090d10f3ef06a235ebaa942bd4878db07235db7c123e8f3e959634ca5d49792fe0d461a5343ce970d15e48d2d72bd438b6c778bba592d8492957b8eba21442c3ca195597b8e16a52625ae5e50ca8cbc5364741428a6cbc5d8bb8b94d979ee4bdc27b29652e5ea0a161a1f44b91b7087797a6c8487749a944d8ef3e91b12ea5e888bc6c8bbbce2ab0ba12f5dd7c43b4ca63e8d31a6cf45ac5c695)
(k 0xafcbcafafc948950ce83978170fb914b9472be97087231b72f5f8af12921cbd86d71ca1bd4643450a5c87bbc77cbd762ed86cf29a29c4ad162a4facb4294915e25ae56399e7d7194d0c36bca420d9e4a5462ba20cfacf42c3c5487b5f86d6f8438a994a159f0d0a62ba77618a307da8d24459b59ee318e6192f5fb6d4a35c5fa148d81912f4b4f75121d9e33da70d0a66392d1174b678af1266f22e8b69b8d2a5744bece9717edb07712aafaf82569aa712aaf5f86d26629dca0d6527509794ea2956991b65b5c6d83ac8c49cbdca574ae9b66634c9a95f269d44bebe7d9495d06d6bd44db52b0deab1)))))),
(b 145
(b 120
(k 0x91da45a69f5f2bf4d2becc989ae8b3ee51b2af5fb495f2c2a5b28afda69b3711e576ca59452ebe55ca1badf4a988dd2cbf6db48f75ac51a869b4326e14bbed4eba32e9abacc453c3e8cb246c350d2ec2624c49633ae369b2f19617cabe651e13bad163bd2b6c616285ba895ef45ad7b2c713dee64ab865539236187d25f7da19630ef6795e94979578991ba1dd54341)
(k 0x48c5fc3c6391b678a7296f518f1f87bac7a9232464bda6c36798918e9b27e2849bafd86f52bf1f87bdc4fd9650ca1af4abcbc68a86cb638af257311eea567bfca0a7e4fece504a095f9f93fa6bfe5edb1662ec9b94dc4b242bd164dda7232ca44eba4feeb314c92b137389314d9f49f8d39192b98a657a4ec7acfc95975a0a7f7915e4bd3fbca4c9d96ba0b5c8f8cb7a8a769c8c1a3374feca34eba44eeb3148969282504fa344b68ab689f6d3bd1fe52ec24ef7a0d36d3ee94af87168c64af93b9595f9fd753a0decb27eb492ba0c8c5794195b5c46eea95cc542e107d898bad046bd2e5e38e7616da09bd3150ea617ebd2977529e2c653eea91a094f9d85fa1a3c95969a1b8da6ef))
(b 105
(k 0x1c518526a7497eb45795105a6f3777fcfcba969a9cc6364c6264c44e8baeb63f3f9389d0838d20a0d48d8f77b693236d9de548788b518f79d9455dc48afc9dc3ca7943ba891a2aa7318d93b1ae35e3b452d654e8b31898b1aeb3197df45f9370e951d4e0e24cd712bc6cc62635b3737a36e0b3f938bf2766f5512a3752fcc4245fef693138943ccc643e8c127463a95ff3f97d947588fb85221f43ee458e26cff18ef79d90f2069b1031974f29eaf2dba60e54c38cdcb4c7c28e9705939d530e61d1e14761b18ebad2a251551147617fcfe5f4d)
(b 195
(b 187
(k 0x1422ceb3b4c0c79bdc709671c3374d8c7122cf2a661d8e4569881d2e0a29cc321ef31662ce615098370c0cdb7ac9c52e1e26e6e59c59e06456993717a91afc9f92d79c3dea3dc87aca5b2062f5e6f5132a374c1c7794b2a2e12d94b2a2bd1de711af5d99e5eb4d22474a8e458e544545d26155deb1b)
(k 0x1032bf1306bd16d22bee19fc6c598a19b9832cf5f9fc9c3a6665acb5d0d3789865ea27746452ed7438d88b2a7379394b4acb0bbc818d7709eea58ff297ab4ac70b2cafbbfba8521e52e062cdc22f5de9d059648c72970319164b85162569bb5bd677890f240d461ef3787943778d72f34534343307314de262fc2ce3a50d14a9a27312ea5a73252eaf438d92b2ce2be970325632495b5dea89b8487bdc518af9d536ef9ddf443e6e3a6622cf933432d25b370efa7a6f31899373174b2065ddea5e6d33f93931081d7ef25f12b708a581a2c9596981dac3de1ea11fe29440cdf797acfe7765))
(b 95
(b 187
(k 0x6f2a25471b9b237891225e75270f135326e4dd1649d423fe7f612a6d490323b1bbcd14388913a881da4b4d149a0e55116950a64caf52be35351c687acfef2447132f266504e1e24e4991e29563264497e2579c69432cfbd31a2b463e34c2464bee34fa70f125506581bd6d26f4c89417bc6ca09d5afcbea262ce1d9c988b3deed2186837d1518d96791de4a8951b5e34be88d9bd179117dc8cbe8be924e49d5a646a248cafc44a5de4bdcc498d471a48d7b2a641deb032835f1ef51a2e144c9ea0ab035697925f611667124641e7e31e620be99161b1c0e5e1dc688ede46c68230e5f8924e8da5e6271a5072231b5fbc956325ec5ee0e283a130d84af8c330e448dc768bad)
(b 211
(k 0x58c989312ea68733438998d287995d65e6c4a18a59f6f399262489313ee3677650ef9d96752f5b610a3748cf879437791f10fb39c2f53dcef9d92b2ea704c3438dda43bc91d089d0d2287d3a12763bcfb85bc86bc0c9dc1c5fc6ed23bca9c1c89c6c89bd32f98d14379821168f304b59c74a1de6f304779c68a364659bdc4994c1226714289b2d21ae1e3a546779a4d29c4fa1e7a51a77528a659f522384e7ba4709cf749ac35c3c7b89d74a8c34c0fd29222cc2fd14438d53abf1ea34e263060e44e362fd1b63b5c3086120655bab354341)
(b 235
(k 0xe312fb3d3c9b84197d2cc68adcacfc54ec3752b624f2da59532f3619f84ad19c6d4e636515ad8877a7428606d92b7323bcb3cac6af0b4b04a1a426cc6f363d28713629d15f6995f7fde4ccd96322c7032bf2d1c211e0634dd234ddf67186798a99c5d22b5de9313fb08efb1b5c9b9863a62731bad048d93f97b0a214ece849f9a57791d6bd846bdd68345)
(k 0x61412da491967a19431a7679d8f486bd7e5eb1a892f2764ecdbd5b0e24a893b369131626d568afd45239525e1973213b70e5c9ba4c89a5f432d232671c2cc5327052238470a6e711169b286ff20ee93ed94b5927b49752573b1539dd844be6f51c49274fc35e573b4c493a9e386275426f9d831dea619fd84a9a2751ca8910d7cca84b0865e67ba22f2a586eaa2a142c448dd26934a3a4c361268a10d39199922934709992f964749868a9d1c120b8532b34918f33053a2d24d589692d2686f24d1161bcbe1852e6550bd6822849692f50d053f0efa08e93bc24cbc77cef2e3a489b854240e7f6722a3a5de9d98b9b94126f5197a7e9325641d42285519795721ea19d832bd67ed73d220f85f692f82cc6cbbd))))
(k 0x54483d04598f35f9072c5d21d2db236eb3bd5f67186514a2b5cff5f90324eeb578f3678a0a2c6495f5f90357c1c6185f5094542c4dd244c5fa6ddf4b03f7f8b124713748d777b2c8789fda453d7c274215428ba0d44db8d859b6e4e2fc4eace26e1276747221f79218545d696b2d67d085c495a5f68bad0cb8d499411415175adb5447aceca0965c6c9c6098d309ada0c4dc25f45175ac335a9d8e95f682f30749f68b13545ee59477969badf49d8b2ac75a5d4a2c4efa9319e4fc91bbc9194377df6823be264742fe878d28a2fed37d8d91b9dbdcd68d7a28d0b6c4edf6821af451338d9d8bf2d6d72cae389b8464469b289fd946d93f56d04b0d175a6242944b4134345becbf326d)))))⟩,
⟨(b 195
(b 96
(k 0x4546dc6cb0c9c449033126521245368d2f35522844f9599a8a8a84da350af64914ec975849550d2624bbed32aa51b2120e14311f68eb2770320f2b27f271431b3792d0dfecc6e8645446dfe7da2d26146c70d6db21e15e4544bcc8ab94fb6489dc448390f54c8445943539b71b5b8af206d3342df112f3142116a17995b53b9451909969a6db91a14448cb42842934a59b5622bd7a079269352e8c48550b54c4839c8c621e7231864fa394b247599a8df424ac9591e74aa19393522248de7c32462fe5cdf2473f1a63cadca894b5c859623511ca850a3cc95a46af27eaa96f0926a4590f798ac927b28e54e61a855295)
(k 0xaa8c391b6c848ef18eeb959233be6a2ec63bae06a11d65591b40cab639b7150f288885508a1af49685db3aaa5ac53916fb36e477758872cd452e6b1b287217791b1d72b246db142426ab0393b4c908ef51881ace4e4f42ced69558903246ef5e893a54a192d5bc3c93967031cb236196714f0f22a1469587adc4d56e43d76ef24626ab98bb6daaf32d25661e3ce4e36cef1b727328a7081d2a8430e1e24643c4b916d8a71a6a1212b377a34619a643dee225b62bc24a8459d65dead9091718e4d5f6486075b1e645c91bdc8dab5b640c4d5f6a365cfc39496adde646c408f791a6c3686b8dab5b70f2d64f8a16386d81c9d0a4ac3de473f49c9592b93bbddac9))
(b 75
(b 163
(k 0x40cab1f645dde18f8550c748b8f742443d66af61bcc9a93577963252ef212b58b3a1b3477c9f4a30acd49eea4a4334f2855644265b752520e74aa1b4b4c508a1b38f32b259f0aa1a5861d8c94d2e123943955fc118fa5dc4bc8b7a5cd6a27fc616968556461a86d241c50d647dabc378ff61c24849477d98577d2c449c1549b5b8c8eeabf)
(k 0x1c130ba5544b4a5e1a71b958e0e949bda64f6522e18917de8f752c77c5c8a93391d674a46d23a8cd4939271df67c292724f67236f745d2fb28b39bc5987d0f63d2154259c83accf247513c125f71ba895d44d2c9c8e8f79190393dd47b95ba58d38b937a8cd73ad516e6a8fb6198e4d42bc50acdde72b342ef5197b1e2a4ec41e1ec379834b1c97c244bf82fb1664e5f68db343365e4beb22866aef10a2cf3b2531bc2da5a659ca88d3e0cbcc2885223c197d1c21676cd36636707579423bc6190f5b8c391b940de7ba88a788bae5ea925a4be525450791d64c492f9ccd57f6d0df7791d1ee2eb1d93a849b9a5aaadab56396526e91a8f1d1ef27619292b2a3bbc7592377c9da6ed))
(b 123
(k 0x1e43c8b32ed92ef1423be3a13f2f28da631e4e31c55927599514ad76ef648ef126ab081c9d26a113f7d895cb5dec9c28ab14623a8977b26e26d18e0b595b1c9196adb9387fa862a46c519fe5b5ef3f49c518a15d9560fb2959bbd92a91924746993f8ebed03518c7939231f6a11ab152d5622dc4751228556c7112155290c2895d91d49d66c92527d94359b4ddebd)
(b 163
(b 207
(k 0x12319a4483542b2432512ad093669231b789588ef23bdd508bf126cd0f20d63ab11f6a115ac9c2866acc64ab45991d5fac6e26d0da1f636ca2ad186ab669a561542214568d42140f1df891adc592811961040e568ad17e64e259a31c878f6d2cdebf3250a6843394b14679379075b95a44afc63a84eaa9)
(k 0x2844e99ad313af308b7104f586bf3a87508abfccaa44f712284549d4b8a145f942cdcccd4648b91a62bd9b994093f1867519a41c84b0d7f9954885334cce144edc461712cca04669595f8f31ca2cf0f3aafc0891bceb36a2a9ea994649c1548ef2b39d9a8db19b1d21ef31f60db40bed9a46ca1bedded310a05943228eb10fb38efa19bc45a4c58c8cda48c7d93b6d9a1759bc6dadd52bfcc8891f61f69337ae2c29b4335f693992665e681b4ab4c88650ca56b4c56bccc90ea2e732a1409631ef510f67dd642aa843c8a1588bf1beb946855568811d59a4d9a866afc08ab46685b9579191b2f86f7d90959afc9a751ca36cf38788f0d2af0e587c24be8c3cca857e2067b9399553a5))
(b 179
(k 0x1bd0837d32a6e464e448ddf61ea91e68a95b25f0f8ddc477cd4ce8b5878bf1f68643c8bd555a3246dafcb0c9c9388114327329713ead464872afe1e236db4d5de43d6520755938977a4d48526a7d1a693ab56208a8528661971424a14099464a5664487dc6365664ead66e64a891510ab93e92b1df275690f1a63bc5ab6e4e2e49bbd23643e4ead1923bd6a7d4092724e49e577d20f9d24e072a12c661f4927cc8ccbdf121d49bbd24e46f12ad5e9c545d2b2a31bb8da4778c93de2e1d4618ef818d36de664f75)
(b 107
(k 0x3c879c8ad458b0a66466a26ea1f4a2ae6fa6d1175f7321e477ae477a84558ef50e774a1e448edab12462dd0ab52f21a6310ef49ad47b9f45b8390ea173a48c778c6faa1a2cd4939272689b9355fc6d23a28588a4e0c9eea1c4d09d430a743ed426517e2adde2de1e3ce47452d375be84d035589d4538d28528ab916a2d45219a3d274d23bc77b4c91b34caa10ef8e8bb79a277abd)
(b 91
(b 203
(k 0x11b12f1a83cafd0b710c2429455c8c93e848e5f45091cbe8bc150aa4626721df2f1237ba168b35)
(k 0x19924e664cca877a2855aa919a40e4e21461aa48b8ef9590393af77a4acccaa4fb650cd15b66e649bd450a46d4b2c32f45caf92377d64fb3522e48f321e487cbc95c1cef1775fc6d523bc8dafc6184940a84715e9112c31b2c3171cb239ad145092b0c74a19a85cc881b890f0d6c92a2756b20e542cd3222b2395083942afd5243c870b74d8e550b3497a4e37e46ef1ca39492388f339552bf5e8791424bccca877a8114e5f91b544a1967c2925422044096920f8524a877abd1a8fb5a44aed66865e34e46ef256092b78d8de9fcb3e8646bf23659e56152e591c3e8a30c63a8454472a1592246c9ad8c99390977aa463cd4fb7d))
(k 0xf3324448cd649037115a2ffaa3ecad9c8a1246f723b4b4be8b3522a658a10fb65cfd9241c23622ad14241ece4eceb9790fa5d1496dd57ea9)))))))),
⟨(b 116
(b 173
(k 0x214719035988f53a54228a58a161b9e9249c2ea5c81a37134ab04a597d52482a56a225db689b5432b49a8885232d59d8bed44a8da63640e9a1194c8d4599b49560ad4ba91bb4913408b4acd5110f134a913079bc9096995eb334a30713b4c6ca58bcd9f4ac1a4ab4305ce0aa9712ec127e916a88dbe51a29c266a6af4a8712d3c95a97913f8dda4a8995aa953578af1ad9fc6ed24d27e4ff06a6dd55ad1)
(b 172
(k 0x1672362beaf4f1ae82967bc8bec2e9f51179d68c4b043461b79b3d345791969957a688f2f2af176db598e7332b514e5356ad172854b9c35a9964a54217cda6ad59e1b6b31ea23dce4649592bd6de4a6a338956aa4599ad23389568af7cb44c892b1c63ae3387c4868e1ef2c0a5583552f26dece54d670cbbcd5cbcb6d6634460e9ab5728c729a2b5ab791c67cd9c42ee6e715f95b5e3649caa9c655e9a30e4e332d17c9bc4694d8d987aba4cc6983a6b9c95b5d8230ef912b7916a930994ad54c68a98593f93b9d9f49)
(b 180
(k 0x53464abc9d94d29a556765369e6fab9552f34d6d86bd24545aa1c5a34f18e648f968850d25ab7957acca683692b85b542b55ed1b487932aafa8ca4548db1cf4f0b563a1c5ab0e9a5e4abd44bce9cb4b6ca4b1e7625459926d52ce7c9a2b557b3c688ad4999b6b99b6499915ad11a35b2f34fa88b4c369a5a42bf9f5bac95f21a931021bdab790ad63b5cc694f43b9e931b2ca30ebecaa9a2a41755b5f0eb54e0caf981a9a54286ab6512a12b0d68d36f2214c6b9cadaf2666aa21ece6d21a2d6be95ac979073bc95fcac6457ef25e4bc92c43b9c3eb5f36464bce56cf9929a6f49a57e325552b8135a1b7afb38b5499956b95f73e3692c1)
(k 0x16730e49d551a649d5f67379ce55daec118259e4e49f06cf18238c6fbe6ce38d02739996bc6c688c9cd8adb3aca40cab9696fe269a3e6a266466712e533257ef2c121e33eaf0305ae66af0929b4f0e2c499967cacca9193076915ba521ec1c4d9eaa5ac8db55cf11ba594b60ed4c398733ecf958d78de6cb4d3467ade626c66269615ae3cca321a71a2d44ae36adb4d9e933b))))
(b 140
(b 172
(k 0x1fe53576db29ad3155578e6bf836eab3f1ae24fa5568d51aea561d2469d3583791825998e555496b95369dacab8dbac9c1989570db9fe649fe3692d92624fcbcceeaa34ea254e9a61ca6f3cb3983b9e34aab0e92cf29a61d8e2bdd654cbba5cbf9fcbaabd2b12e6364ebbb3da74f)
(k 0x14ad1b4ca4f18cfa9d54ccd0c9f8db344e73117629c4bb5489b043652ebb6b94369836cc4f2d259e4fcd51fe295764a546db276276770ef4944a56d7051b45b65245267edb93b3ca48cf28631a993b19f4995b4d5f671863658e1833f6b8a9cc59e29ca4b3da629ad72bedf12779b3ca99693fb4d261d69550c428f3678d96dcfd5f5919e34ea634d499684ab3d2d36c305a62acdb67d4c61e9254cb3d259f27989492aac7169a4859dac67b66aadb2d25a6626ed69a48c9aab4e7709))
(b 144
(k 0x6bb64678ff33db629c69d7dd649c3671b5f6bd246c94d5cd9e34d4d6b8d92a2cf7f94d2be33d4a52f020b6c749cd33036bb9b5c718c17c98da6bac33eaa57daeffa49511965354e1a75157bac7f92b6997ba6b3e9f2f29a33ca68abd7d558f2ab5f878d119f0f19625d565344cd5453d2d9ef7a795116967b962e53d4d18e2559f551c6555b659d9f497fcec75a8e29da65a45a69ad76394731f4d18f4be9b736dcb454c6bb46f256dca35c75b9467c6efe19f511fe46dee25dca5246b97b55b45b687b792d1ce29ef65e6a2eb29ad72a2ff978db1ca2a69b6db3c4be92d72e65475e4ed9eff6385ee92cb1d6d32a239d665dcb54ab3caa8977594d67b469f31)
(b 112
(k 0x9dcc498c3ca4cac678cf1a2d7ba95928f49292d510ec30a9b3b3dd73f16713bb7c6c9d967b4977b9cfdfecb2a261e5a5645255a59de4af979aa887acb64758af45949608d19db3e7f172be2d59e35e2e5365a2cc609fc938c1aad1c57843b06f210ec172a9c93b7254cb5a68d96989b8db3dd62cf5f2cf512bf4d1b24ed9e232ad1b5835518229acfb991b31ad9afd25ff2f)
(b 152
(k 0x1311b25a47edccbad7e36a3cfc295b2365d6648c16bbcc75bdccba8e53e62e513b729531433b7b8a5cc4394f398a5ede2160afd3bcd2a46da33121a5dc68a5c55d2def3ba7845c6ca594b5d979a3bccaa969c68d1143731555ac3457bcd2e544e732c64a54d1a5bde7ecf24e35c98b3d5e1fc988255ab3fa98cfa3abdd629a73b7c73a36cb15e5469a9494b126b9abe7e53ca7c9cbfd2e76cf7ba9c6195e6593113156855cfeb2af056e0ca89566246e7ecb758e519f571fb4f4a4a68afa88877396b7ecfc6a873c2e9a1261ed2e555297b26357938d113254b3eab3b50deec7)
(k 0x14f32cbf898dcc9fd6456eea4ff06b4b2c9f973d5cbdd62d33f50c98d3cbaabc57dbf59077afcbdff1b29253ece546fa53ca7b9696664d1948ff12a53e175114f7bb466265d0d4145794f2a3777bdccac94975d2e7e2cc61e1c8349c41a363454d939fca8a5ca9abc61b4c869496394d2a2f929b4b07729aa773c9d520bbc10bb4b14eb52a7514a8b529a9730f051974b15e59e9b2768b944c93f86977a59491a379316eb2f221cc4a5f0f6731a3452f4fa684bd34b9c154b8d866975a6f711b5a94fa598961bfe5e3fcb4aaa4ee3675d9cc391bb9aa218295aa8a4b0425692d375cbe56cf)))))),
(b 101
(b 175
(k 0x8f2f33f2f2152426524e56f3a5f61ab515b8b95b8d87bac49ffb49391b659277bc37fe4d0d3298cfd0c93a373724e49d8a5dea22d75d9fc8dee2d76d2db291fe1135d2736d91d6c8d95d91d0c335a72d8499d24f7d5b65e2475d21acd2be576475b2ba5e486d7457db5ef3f8ba149f9175a95bb68a912dc1a16ba34b513435d90d6446f325ac45f332d779213332918baec6eb64b64f3d)
(b 195
(k 0x3dc248a83162a813633f8bcb432eb622f5b91c6c536a29f8c318723ba8ef4feb2177a8c8cbabbc2ee073f659232767fcfc4b6eaef8b93b3935b27e3be5b750a3ad843b2e7f6b10648eb621456d9e7669e5a14aa361c3e13211e643cee18621e7f036596b2d70f0cb4bc0c5f53622d0f232eac384c9c2b6c643d8a2b67e46c63c3c3691b25f9e3feee326a561cfe424248d91b2294d32ab4448b1bb843ab4baa6e1e1b48dae446d72879fa14368589e5e62a683848799867ea532243c45ac4e22c445c3d0a43ca9df4adba4f2c59185dedf0f0f318b8945c8e4ef7)
(b 215
(k 0x51456d44310ca0da7db4861212cd2362b5027d2362b51245bac8408af7a2aea20474984de9f4ad24e2be7e96dd6428524e59c56a150232c56a14b8915eeb524648dca49d2e4f9d249c8a1ef450cb9f99d87dd502c5)
(b 205
(k 0xbb85466ad2644a2a6e1e4ac3a6372f10f7bc8d4a2fd8b7d17dad83c99b172f226ece4feab0f9790f5165b0d1c9979916296b25e4bd535142845e771d13f8bcbe1b6d15e5d6365bc9bc74a887dbac8dee51452dd65f4d15a8b90f13b72c565e5d52f8d91b2a30f95cf4de89b7374a424c55a4b3c344fe1a31e48cd0152ed4433b73e6da50a0556b14d0b3bd9fc37220ca674fb0f15a62553519e8ef54ca181a96485a8c8cc5891bdecf3f109458cb77cb6eb21)
(b 225
(k 0x145096e0e5e5d63624f7924e4b5637540b149387d8d8853427d408cd5d4779f4188a2e84b2184fa4ace2a95291b49c5f9bd1471b87aa58b7d12bb3a8a3dc618f787cbc7bc9eaa556ea21f6724f5b2f3452764fd2718d544b65f7540c343291b4ee1e4edde4a6b61df63939272772b5f493dd44ee524356393da5020c2a52c48bda456f54b49f49392742dd4db3d)
(k 0x49cb6c8c9089b65a2e2ac4fd1ba8c85075b13f65975849173570f97a4ec313d949292eb2727f23c19232465465f95246316535f1952ecfd16484b6c8c8690d90cfd5e4dcb7c9cbac8cb38a5ba97591cfe9a56cad95bd5d448bcfc4b9174590f4dd8e36f714e2fcd6478ab849212436d25ece89dc5e1a314a8a9642b114a3dcaf86b36ee4b486b0c28ea32124248e52f721a4a68a486a33b27662ec654506395471b8784d28b9102b7510d97e740aa1a46eeb2125a45e766189cc5d237bdb67e43c7bd553919622f2a28e37759388bb2c9e9944ba95dfc1))))))
(b 99
(b 92
(k 0x31c91a14ba9c988d24669859fcd4518a33d89b599355a8594e9350f79f9649d4b9743d9a48d90fa4a94598de4fde627d6a26c59a2d7e4b4c2cd45793f3c9652eb108559a2a3dc4d6133f79ae44b8f7166f32d43ce12979f92b454329237bbcc7bad61e81)
(k 0x3cc3dd2e3dcf2bf15e4dd6a45de63dd7e116a72ce22c53a06ee9769ac45a8f35c82d65f0f335022d45a8bf549d48ba4e7950c1e6aa5557e69974939a63956a815890f15f3f49c4f6921e5621e4f6cad3d54afd4aeb097a756691841566795c8f72b43b90f4b85fb94c18f3553783dafe8628c1db3646a93a84dcbc979bc458e2474f21d4a94b8b524e4be2e7913612e3b549d4df55097698d326a974590525d53235892f12b41aa4a3a3a975291724e1de7e3de4609ab125f0f4bc14958aac5c18c8c4ec9f92b51166159a93b4d02c3))
(b 103
(b 83
(k 0x970caab2d46d2223690d0eb752c975454b5408594485958dc42257e0895bafc3a2d465904598688d1863a9093fafc658d7afcb254434ebe125551fe9444caa911e4f55a23b6523b4d868a6c9eeb49)
(k 0x69469a0450d6a17454c8454e94a1dd50d469210ad9ed0d562b43499442db4598b969c8455c345cad502eb2424bc93c85d634c9ac54ffa18ff207a512181c34ba34c5491d2d2d390a7a4d2da136ea3ad5a851570d2d50269444dd646b11235a85f99432e42426861963b919d55248490859aa9219192d62194918f729acb93aac2691156b4c93ad502c31661a6ad5888d09a791ee8921a2b4d24f49fc35622ccc2bdd121d9a97511a5d513212da8526a2260a69c34194f2b52c8b31ca1dd67151094b8ad2128559b4cb5408e525e97156b30494bab48488490934f569a1ae7a65112415ca2b52e1ad7e055670d11256ad552b7))
(k 0x4fc8909b6191aa924e1bc2cd6e971d6b52ad8e49c3a8fb490cb3791d4b94924f5548c7bb2c9b5a9649187d252b38289b5aaa586b107a59e124849390969a049fabb2342881869da32d4a2fc699178696742ac4cc89ecec8dbdd7ea57f8ed12eb112f8aa94979219f884a36aa59e1a2149fcbc8dbdc5269b0952afc848ef11f2746885588aea42b12d502d37598b21f091db1527e485eef30ef4e84ba0440a8d0ad31e62a65e22491c0ca693b52aa61225c2a512569094693752c6deebf5b8b4a34cc9f43e8368c51a2fd3a3509df289da686b3327d9e9948b8bf103277b88165c349e854c2493bdd7ea524e14b273b9960c58b1024b0f2a57b8a932c69bde4643e2eb50a9828b51461e556a52132393bb586b9))))⟩⟩⟩,
⟨⟨(b 187
(b 183
(k 0xa15f4d5d8460de4bced4afe848ead234c6fc747ad46f22a2cb20e73596a10f7a8b7f225a4838f5a8de4286f25473b7d2fa63ec3a1eaaf42e7c9ce99d1a6d5d08ad76479fdc5f5971dc8d74a58d5bc9c3a88a89515e8fd6ade73a5b45bf66bd1b634e0e59d08b5196bd17a167422d76b1d0b584b43d9c8e147b87bef43f6db919f8cb6fdc4838d5d08b51eed516d3f916e223af7ae9c93e3a10b2476c3851a697997915a57a41c6dad483c74142cb5adb553ad)
(b 127
(k 0x14b2964fcb0e257bd52961dabd23a3cd3e95d8e147b96d627937131234e7117aa1da89f065d6f0b771978b0ed6adb7620cb792f3d542cce9ff18dc77a57c4f9ab4aec42f8bd858bd256efb5173618bd50ef7225e456aa4285db8537a6c776032adc8c2f2b512fa62f42444cfe44685e662f23dd228bd19235543a119f4395f61e44c23dc5e9e65de128bc485efa4d8f5442d43b53139d153f4e46a35d)
(b 85
(k 0xa5e2456db5e916fd69434adc42b6e22b6dbb128630f0e54e7e6257d2c39f34f6da5f546188ef54459b1d6e26de474d8e2e96ab8b7b867f1928657cdad0fba32c4464e58479e2cbfad2865bf2a32c6dc4716766ee8bc48ad0e5c5a362b5eecb1e7078ed74c497136bb13ab891da2b61791bb9d5646da5c457597b1117890955897a41c87b2ebb91c5884de4a9e472b51)
(k 0x36c358db859678b19f67bdc36e4eea99127f718c907286cb27edbae919356c3d99911fadf1faf7bb8cb1aa4fd9719356c48f7b88cbc8d746c50a2f46dc2f2351c59c4978ad6d96f998cb2d79f17f8b1ab6da59ad3178923b7130f331b1c5d2e322c450af4b88b308bc4fa57a85b54cb216dbb490331636fa7ab207871aa36c6db2fa7111b62f60ef3426ba1cabd1972f1930710940b6cb3888af55a2847e8a1da8752a4bc97ed77a33ddad5a8b4ca88e535c385bec718e62d16c90f7a8b345e8a352b0e1e1f4c31ef1d0ad8d83ec2d6262d7b5165856d45b650cafda43e96d61e1c5e92f8dc445775af337aa58a197d45aae9))))
(b 127
(b 195
(k 0xd71076baf493b2436d1a32d3ab120e7091b588df17ed3236d7286cb5e903163514246bcfcf364a14639272c5a634dc23cd2b6ba54839075f9036092715ea16198e27f073959268463b0495b5cc36f8af425b6a51a640cd38394b2a246d430b748bf1436717a2fd432779857bb4b5b4dc227c386a28b0a563b0deed5)
(k 0xe11865a8db18ed75885964bb4588e15e907c28bd2ae40e0f8514228459c293fb8ef5aa6ad3f1ca2770ab176d142a5ae35d822fca2b5d7a1f616544f6e959a37ca31c2bf04f09fa570c2c7bb356a5146be142fc449677b7112e6853a25cca304958cd343991a89732a877a46e8abd2f63a70e29495a87326f47b9c6a30b6a90710750af4bd8a117ad51c2b5cc863af4a9a8c2ddb7d10a514b25147094558f24a88453e92fa2a1458b56e2384589d5a2a142c65eeabb55252c50865d2cfb8710a6a91bc89713574a0d574ac5db518586f95ae117e2c55a66b5c669516394b2072f5fb552b6d))
(b 107
(k 0x4bc6191759b6c83bcc979c2f70b37096b12ef31b6b310a25e065ed7ea1839111db7d1df6d1ef5da18c16745452b6d09d50d165ed30c3aba4e52c5ec4de6545137084ad75437ba5f052f22844ea170a8c89d1da67cb38510b7111b89af4a8c2efa2228b1c162c61e1626a1ae9bd0a110a9d89d740938789df4dbb08bd1da5a47cbb57a0fb870ed3da86177d3925c78217c545967b85db4698f367dee162a1a5d76863bc39c6ca79e661bde1e30dab2afbd14399444a790bc5d4455efb9d0a32fd1488895a8db65ee9)
(b 97
(k 0x6643f92f5ed14cc8b58c8a727f07a2be46f54a3e4c9f168a37c51632b53e4da294414fb9916b1919e97d157a54df46264e35c6ba14a5b08f71e76f18646d4c93c161e19ea10ea36d0a36c6ba1722cb10a03f820db43a14dea9732c4d9c428c2e65a73df6b677da3cf13593de0e43d4b1def7426875d)
(b 142
(k 0xc30c356b6ca896bae895c4b3cb686dacf12197891e6232b5c4b3d53531f2a88bf31271be8d9312df1b303196db10acfaecdc6b8bd9f85eb5c45b3d521963be062957ed90cb76b6d5b450b3ae95d14b456b8ed618a29c4d28a1a2b3d6a35c3fe746787166542215663667e79d749b8f3575537d5ed84a28a1186ad0b31bef35e96b64a16ba5a4ced446c9611e6855e90356d752a29c37d1ebf7c9dad3)
(k 0x15d0f70b17b1b4245e96a5f5f246ebaef1615e8d3aebdcb696d232bd28a4145ed156b9d389516c45ae74a8db45ad150a2747085ed15deb5b09134ccced45190da2f73a34df3452de40cc5bbda65c5a5749ad1f2115df71a2db55b2f06d569511c3612a32f1a6585c26c8ad5887364d750a34c6bb8436b0cd90a942ac5da364bebb4ac856bb6ae426c35d52989087ce91bbed5c5566e5dcceab68b2f0b3778bf0a6b370d856adb2ba3847bb2f1236d5a1ef7d2a36d2a26755a3dc649c7135d07165872b2d0a56dbcd294a5f6aa52c6ba5452e5f11b6879af4c3aed8552584568cf4adb45687bab54a39445bdc6dc6d0b5d15a8dbe5d217a97df4708f393d760b0f)))))),
(b 79
(b 181
(b 112
(k 0xe9192dd192c5169698852bad76e8d71a71d166bf6a89f2058a2046b94c9dc3d936710a4d443ea23767f5d2fb4d1d2a51030d6489f9236b8c19ce1ec962b2c9b8b3589370db236e83ccc475a632b1af27166172d7ae8b33695178c8da6ed)
(b 118
(k 0x16716e8ed1489ba44b8f95987f16ebf50b2c4a54243499c75f644c39b5e36474af98ef391b4c69ac430d7e31c5391b74b4ca59298da4630e5ebf0e71d6b8f965b149a8c3799191f69569b744a85fc8d8a624ba284beaf49717e35dd3352945bada959494b12a97a68becdcb68aecde272d18a5f6ba4766afb0c7509134dd6f1b226575f62858e2b7375fc8cae92379c3d0a2fb290d794ba4a5c6e1ac9)
(b 106
(k 0x8dca491afc5b9297dae4918618c84531e4e474b3c9c6bdb50a40ca8d64bbcbc15eb3818a5b5c8cd65f75d4a837c9cf30c2fb6ab74939590df2f1ba1be5ec72966eade362fc4ab742852ed581bac599d644c9897393cac12f2f8db5d8e25462e6e35e330d17a25646c37dbb4c492f6a9613b65640cc597ca3a1c59ed257c97a5daf2b898a7d0c7d861b58b7cb489c0c43b5d2e35c4ac0d77671f61c6fa628c564d644a895d6935136bd868c51aeb978cbe52142bd296ab2964c5da97bac76935a592b97b5e3643632e9)
(k 0x934bc74bac7cbb48caec5e927659035d84d4d3031121bd43615f8972cea12462f51244d2ef918e4ab245087b25a895ebcc52e6a2f4e6bf5b92926b2d16e2f7064b696f31424a6964d5966665ec974bbc508cb2cebd2fa18495bb57af92fd6e2fc958a776b1d8a43440ce61ee564b4285ab2b77b25d2d71d61db2b0da31d76d7166639aaef508c712aef176ab8e8e92ba5752ac72b22f6baef648851e2b729e64ba46ac0c08cadd12bd6abbde6dd))))
(b 131
(k 0xbf4ac62bec9591b69b5c629591ab2b63bac9b98a4dc5bb264a31c658bf69af42e8b77d97ec9272579395fb1646234e326e4dd6ec918e5bb1636e51236b92306144addaaef)
(b 161
(k 0xd363b7450945a6b94a2895aebbc429874de9a34cef6a86bb6d8acb2b655488bcca38d32773763bedc62bc46d0add6b893b54a998e46d22c56d824636c57284aaf4aeb74918a35bb55df2516e34ccca9ae57d8e3818d72badd0fb5356ed577d2c7d9d626ec72bb276e8d5137c4d35b6214c3b1cdb14f5bb55def7)
(b 166
(k 0xeb48c48c75cada635d8a2ac2e5eea1325bac72b25d8c526e4dd8f5d25e9b95d578d75facd2969c0c6491b16faecdc9f848e7ebb237b94d0c97bb16b22449bb564adb050b1eba376c2ef)
(k 0x1c7431c65f8dd27cbfc395da39256dc8c88caca3898a53878195515953e6329748bf30baf536365b46e8dd15ed5778566632f1cb4f74ca46b8b7778ef81c94748d36bc6d934b2ca4b58e6895d718911eed56d8beaf439b15ca3546a97d2bb0318a44d42d5748d57397d72cc4255ba285aa86b8c3c8beaf46ab9d42aad35a62baf737496925142fb69b8c928fb6994d979598990d2a34d5758ee9222576b216291d4dee3164adb2b2be8acb16ba2569ae564cdc8195d44eb25352d1df8740cad94dac95ba5a06535b7371b73f948c70a10e6c972afc17ee5648c2af5a66dd64779c76dbde46686563a491b94888e972d6ca18c7818a191b8c638e56485f647296abbe4af3)))))
(b 131
(k 0x13724b2315ed724a0b7acb4e362544ac9646df24a6a65e316363144f58b1b1c72f63bacfb2463ec698b76793d6bc6c679a99795392c8d8a3ec33e6e2ddaf1b2ba116cf388dfc98df598bfacc8d7ae5)
(b 161
(k 0x35c6b8f76ea544a989296ad738a112adf49c69b5d7b5d2b6375ae35d9655cb0d1c48dca2c5b75b1b72724628636d7928e91caad8e56be1527a5b14c68d3c98dd10f832ec7d88774bdc92b6eb62971b1b72393b547385b9453ab946b98b5bba57a3a48d8e973b4c74b96974d)
(b 181
(k 0xb316268493ce6ba8517e4a456e967a24eadaea5494a2248cc9ec4686473924e48f27611ae37e4f89ae8df86af46386eb1c46dae37646e52be4f6b22ddeedb5f893b3de6434e9186db12f958bfc292f98bac60e562378b9eb5da6c51ee388e91d2bd1a6938f391bdcb6cbf264ac7bd8cc2a550d9495ba893f1d71b263231a591c9db6d5)
(b 191
(k 0x7193162cbcf312a1b69b262e562cdcae836e22d362931978e3363119ecac728951b7591b6f77986eaa295073b8d66c569c8c38d5a5746392f56c35ba40ccf55c8199325ec767cad3722262d6667b6d8b27)
(k 0x24ead1b636e6e3acd724ecf6992979b14989511ee5464abf9b86eafe4e4a467c8d4b1d24dd9f2579b543958a434e36990d0bd91b15e637c9ba7aad06de25a6c5939292620f76d93172b157f3727e4a46dc8f1a316da48e1af31b617e8bd6871b4cdb869319ec9f728d25e4975e4a69a5446eca70a57c94c0c98925c1cac535a62fcf717ae51c6c7b9c8de64c4ac9596eadfcd2b6697436117e24ba56ad94b08dd868c7a6e166e34c75b145858b251c65e5bb0d1c6255ba35c63b758a4c5651a7792bb616ae964ea1))))))⟩,
⟨(b 187
(k 0x2ccd5d149bc44b69a1d88d5bcae33f2f23ed79363859c8446de53e7e3946fba6c7a135e91e271a2b6fb166c6d3c88ea4c2d84d0de68abd0b77494518f3f3b8d5b68a2af472b244bb55e611b59e2d5b2736b31a63672b8ceeae184a78955498d5ab9c50b24b0945c287669e57e7fa1c6891e37124e6f2bd17988b1a167a1a2b57064ecdec545b5aa5571b3f0bd4ace4115aa9c889b0d175ae11c23a59a51d1bb18c92e3111f628e3658db6b8879bce367e28efb1f6685b73f193239c9b913f7d87917b8da79638dadba10a3610f21e5ab79a2bdcb88eb1aafb15b6bbbc5e8956ab86225ecbb89571903b1e2571c691ba294712b7912a39d6a2e78d123796abec5eb96734b)
(b 99
(b 116
(k 0x31c91db4a9bcc8dd5c5c6aa2377fb197136c1cd6f1b189b1885b8ceeae1d71b2ff3baf8b51f64eeafc10c39ddfc9dd2eee0d4b6fb48da7c8ddfeb6bf2aa1049da1cc6a56f20df79d0895155b6e84de9b1d6d84af8959d9831976d8dde5226f4cef94b696d8899dcc911c096d33f57dea16e22db7f4e58116f7117fd6b3b793ccfc9f98bab8d315babc6d3e4ec4889115245eb652d221fb6839bfeaf1b65b5c4a9b14c89f13fe92db1106a34d2ab3189552535712e1b78346d662dadb56dfc9498159d4cf2e3)
(b 186
(k 0x13f1cab72362fc5faddcb1517e32dce625c627c489074fa14afce5aefb15314f69e25c66bc0ca98bcb27125fc7db5c6befc34eff152fe1e6f2c91ae3aef329bb8791ae5b27315324c0ca70a35c6befcc498dbcb2466ca6b6e9)
(k 0x6aa446385bb26fe2c6a6e5292d728a48eae246db1b636dcb77588eb206db12ee9668abc1c9d923abc6dae325c6276fb2e239d2edb9fb2c1421e6fae96a91b6d92a62cf32feeb1ce3af0ad3276bb955adb6c5ab957e2475b2f3551ca51dd77d668e528f032771548c2454216f631435b5189b1cc91b2eaf1b6b8b5de453c39eac6496f7f1d353bc9e5c7251ca4fc54e72e56d9634fc75ade36444445a74f29e4cefee51613bc6dd230c9db9c39db646dcb5b342e30a32d6978d8bbafb5df717)))
(b 163
(k 0x554508ef599c75711bbf8b706b55abcfcad999718c9236bf2763563783b18ade84635cf7937b7115b559f9712b6931aadf2b73b1ce555ba6a99383abb84aa91bad853d9a60eb71bb18a7e85551ce255ab7906ed8e862fe9f719fbdcd2a363eca199966c6ec636c64af31b0e18d8c97791b6ddfe7f1734ac093fcc98d0fa19a6156e6464879317b99fe06da3bc71bec2b5c666c6e9232456ec71b15afb0d57d8b78dcfee34b)
(b 107
(b 180
(k 0x674d8b424e4b1e74e4e34f260d23792723c98d2367d2f2385ae6059a95dc87bdfcc6a57436d12a4c895309add08d0ce523611f660622217cb71)
(b 124
(k 0x1a111229f710cc94a7957928a5a144cc945ba54fb8712a61cc0f44f255cab861a2c6c92bef42a116dab8b1284a2af494aae5e4bce364a95a7bccab8e11c357c5889bc8b112a892856e2c450d1c50d5daf11)
(k 0x28459543a51d6285d29511bb18a1c94a19775645c50943bcc953e584c1d5d9657c58757473835712b8311b74c5cabb8448d5ecbc9b5c5e89153891659650f345508a107992df44c9115a865488915ee344c9111d71b509d115f88e852258cf3455f85e8d446def45588a1669a560457981302af50e1c7d8b1c6d8c55dc31112e88bcd2b772f25e492bcf4a684d0d968a28cb1e643dc79c952252492de543a5286664d08a1eac95ae7d0cb1835092458d4691d08bf3ccf345be82c73285332286f25874345085b2a56da094588b53c8c4267326b92316b1b518f32f2654ac94a2945beeb4a1849449295884148af71b5b)))
(b 91
(k 0x374ab957c397d5099d28f552e2e7598bd296fb0e76ec6ec648c70e1c6ea8438470c6dbb630a5bfdf624dc311bbafc5f873a8c63b25ca2849539475c0c4ab1c2571abf6e8c71ba63c6dbe5b47398dab923b6afdc246c385ca45e368f17eb36dd6cce9630e5929116ddf77a37c3de379d4a91114bccdb55acd1922b71b53cabb848b8a7b2e4b874785e995455094f0ddced0c495bb8319d6ed2c5ad9255e9e32636e15991b2ae5b69eb731b5512acd88bbccc981a29572c6666d685b89a1b09452aedd273ad302bdc68c70c35bb845fd2c6db346c55ad6b26db3f)
(k 0x11331d4b1aecb14ba2ac4cc999de85b9668aa116248d7e3edaead2f20d715267ddeb30b2e9e6867325e4bce267260455dde21c59abe7ee12c636e7ef727e53e731718970a2e7dde9bd0b1296d727e03d8e64d8ce55a4e4d70631729fa12244fcf379a2b2460c7dc5d922c467c2bef34b64fb4fa324d713ea99bae11931756b8c998db29ee97b8d70922ce07991673956b34a5888b4ce4b1d5a44c1df3954afc54b1cd318ef72ee2de36444aaf2c54d8ca15f91161d2dba46c5bba46e91b758c0b75de3bc57c0c82c6dae74d2c77c5d9a95)))))),
⟨(b 181
(b 164
(b 187
(k 0x37c50ba509166296cd20466a56a212b513041c92acd1ded5ba8c92a2d5a2e14b48f7d5b0e2544a8db42b24648e942b3437e8ad5ba8cd0df52d9285167dadd6a233613712ea246a233c23ddef56b8491667531e9517e730b759a15ca0a14abedd2bd)
(k 0x5c46b8ad5c93966e15691d24d5de5c9af2eb771426b783696e8b31ae143696ebed9a951825dcb4d14d69692cd2b6d0bd32df5196e9773242cd7a5a52b9d2677d72ad4cc9892e36910319568c4da450dd52a3ed825d4af2d24ccbad4e32375bef783877bdca8dd5b621351193853bdeb212565ddf62da95183351ea2fe0e186bf7de14a3ad64ce0e5165f317285d25ead2ea324e6a982eb95eb8574858e64a8dc4589176be15316db142dd7e11ebf2965f57a1b52a12acd59da5ba1a4818b959abd173665a5625a662f76d8b3262f76f836ab40aaf45868a4af0e2544aab4bdbaa3cb8858cd4d23eeea122fb5ed45ded5))
(b 159
(k 0x16b1d62f4575d6c18193da7d0c17b752e2c19e864dc61b4719ea793d81931a3c846b8a1d768e33cae89547baece28ebd19aa3a3dd3332e23051a37477b052a36c4add4b8b059a58cc4d6442dd57a3956a3a4669b474a546b8c974af61a3acb8ba4b9901759d38f20274bdc568c180b6e9b2f)
(b 158
(k 0x6292eeb29ea731e315b653dd32b29e162e57a95f19ab76dc24ba9439a9359c8b997d50886e9d7db18bda8cd68e4d4b0b6c96ce6125cc86a5c5a8b3a55821ab674352e8f12a3d6ba1674bb5e1aa11aa2d59f5142656ef1ca2b4c59fedb10a36ba59a0c5b6bac62b9464951b68cf2cecd26abd12ec986ba464ada2c5aa25635d2e35d833562b6eee2544d582bace4758db47850c3447b559f6317a28e1fe6ba767d45df2f)
(k 0x51cef25e4be8ee912d25aef4bcaca19d657db63261a33c65b269e4b4bad0c6bb6ca18d726223dae3759e85b58e95d86299f337b8d76dd9c3967675d3c9e93d5889509586b145f5d6d59893d2cea16bd1df636ca1bdc9ad7c9a8cf7bd3c4c5aa43543477796f1ea30663671833d26375818dd147775d49d9ca05ba5563896e8c56bbed4d848ef12e30a975d9b635ed7672a241ed33d4265721))))
(b 191
(b 159
(k 0xb79ad36cbc4bfba2e2c9a686dcbc3ee6632464b765e8f0556eacccca8642ad059eb69a2473315354cbe42e725e2358235b5341e722f21433d2a875195532fa6b34b886d6e901758a17292118233472aa59f2f778b337467b7c6fbbc3594750b96462bc285cf4f0a197b3c80b0606102567326d05967942a928ee512f6ebadf6b5)
(b 163
(k 0x6945e66a58b7459975648b3608b1bb971b4a34368b16892b2121e662e91621ad2edb25eef6486da358233c3ed4251da43eeeebf058b3cdaef6eab4328c96e952197036092f26aa318b97afd5ae71ca7db7a33f4a5a436e455a4bc97becef86ad49d8c13ec73b3c3ed9e16f97b3db612f9ab3dd6b1bb8db25e24dd4d28513a8fb3c8e950c345884f7633550bd4488315e542c16b96b1a24bc7596533b112fccb049195197c3446dd662c5)
(k 0x972672f0ad1521caefbbad435dcac5979071a251df636cd6dc65ec50b22d5a30d98893227071de868d162cbe7263539a6981272566c67511a36d5b0d0db8486b9f6db2a2e5bb8c198b166b23097a38e910167bbe5e3a475ddc5ddd6d70b567bbc3159e99cee72334669d47a98519eef56c349c92f5892f6b8e75f8eb19366cbd236d8cf848d727219aad97b3dd21d32f21b772465de5ebf72b166b17)))
(b 164
(k 0x5a4748e51cb8523e47f0b89a38cf97ce4b08ef0bdacc34678bf72ad65f1917e5c460df68e39545192ac8c517ee9d6dd65f3116b8192f6b9892a72f1433312fa3b3dd258cc12c62d68ecf2cdde28467b2484ad45c5ce19eb517ea15ed64bec4c47d2a33c50add6a35c5fadd895ed1dcb4d2664bc68cce9a4bc3befb0d17da3bee6321)
(b 159
(k 0x17173ad45ab745356b0125aa38e729e2159f6d2c34d97c0c1d731a38e51cabf0d62d6024c486de542598ad64b3e5eef25ee9)
(k 0x1491d635dcb312664f6d259dca2a3775a46acc42fe6651e62c5758bf97db3afc256cf476bbec9796916ebf6e9ca4bdaf091f64bdd63eccf12eebb392fa18c4ccc67cc475da69ee928e12b476b9357581e612bfbec5bcbe9e1d6bfa1bbc4bccf9a8ef1df2f849512a2e92baef1f709a3cb4978b7b393d27aeb27a325af670b39e945c284acf69b2da38d70fb6eabe0648496b348190360b9c4e5f6d72ce61b96124849894d29eab2eed7839672cf392432da394d97bec51d8612ac90bac56bb95d31f2d62d6eb9a8d71cb5d2decf1d733a38e526b3913d72c7e121b460b942cbd4a1d3c72c24a3cb4a790da3c85df17))))),
(b 158
(k 0x14f3cc9f9a67e8a2c6dca32475b4dee79afc9f9fa34dca4fc5dda72f7b9e6cf27e4dd154fdfa979eadb13f5f8f79b94525ef938d1a1f2506b71b4d91b25ef92ca8db5da61b67908764d6c5d856cea6f0a2956089b64b5c598b31f46ba5582e37ab84978c957897b252e3f4e11ef4f2c63259a545f225daf2fa08d50d569cbd9e1ae5452ac917ecd729414ac56891a2d6225ef95d858ddd9f63177509779b94f2ef2fa0d44a786bdbcb7b8d974b8dba4668d5448df36c5db5c6b8bf74b546b8eba9b3435e56d3a08d31a61a74b36ddcb9cbcb51ae24daa35d9a54458d8da7418d8e11424db54595425bd5257e8ad7608e925e2a6de1eeb1748e3b0a545f9412e72f234b111a9569b343f87d54ad59eef)
(b 130
(k 0x3346395ba796315169dde5ee92f2e119eceaf2a1bbc2ccb1d5e6e5dc5a8b3de98b19f55302c9b1cdcb08c1325eb3f7085fb845a9a6cf77c9c5f93f4a45f9d75b25e7088f27f6367cdc758abacc77d8d3f708912c6b5137b1b359f8b498d1126d52b63a5aa2cda2e11736989537b3ef22fc5fbd4e929f292ae5e69f5b0fac4989a0895a8cdd921ded3324a5bae871b)
(b 116
(b 164
(k 0xc31f31330632ef6182ad61cdc598b36d99e25439be5a20afa9acd92514a2bbd9624e4fcd6ad61a344a846acc9d609591962fd8e912d6af30d5b05039aac39b2e36e90c3638d76585fb1d6a61c9f9c64fc4fb8c8b9317f7d1af156082375ac364bd4608f571857cbdf260e9a355de3056f2373318636d67639399ed3)
(b 167
(k 0xd12a2acab47489b1a65d5694125e305df5356c56cfcdf79182182d34e8e92a2d31370556b5c0582364f53bc979a0aa2c9)
(k 0x62c778e3498d3bc8e96bd24408d3978f90a156a04ad98ba0b5ca7b246093369d56272b1662fd6a6893f2b2f92a3611aa2fd375b2b62870e2fc4dbe4ef1a35b599831835bb19059fe2d263a4d30954da4c2fd96514599bd8e69ab459b447a94f49b06f230456d82732ae44ec260eb7bd0a1a08b356a6c2b5a6224d5b0b1dae2fc71ba45a85fe0deb5b3024fe82a8cdd931b1ae5bd57499336193329f6355d6624c99b0c97acc658958476dd558213f4f64a36a6584932bf551332cf0631e36ad18e4aeaac13022cc9a5e75ac97a856d0467867d8e5e4ce5755699412ae13a7fa08ccd7411ec741c5a4c898ab88bb1e0e82626bb552baa0b266f27)))
(b 172
(k 0x25447b3434e36bf0e39494525a5e4c3b3ec72735e56467de6c664c0bfc1c5ddea3294ada662c39c8cbfca469cadaf0311258eee5c43de4e2634c4dda715678a3a78d11f2d548c648cd49b3c61c69dfe92d78d9512aeb195fa8b346b965be8d7ac94bbc8c5a4cc5b5ea3772b23246bd7ef2e394ba41a751949f234c4dc0ca2c8daa2374f183792df5517b51945598cd69c8d9e33c91d1489811b365267ba4958ad1266bb1893a8891b32c15094b2476359b4daeef1d213ee91d234d8e5fc8d920a166ba499c8d864a4aa9157c8c96691b5adcc34e4f2d28a7489f69c8d9e1532d16648cd648c96ba7ae8924e49e469f182305522fc4db04ee33ce950dfdaee5)
(b 186
(k 0x39469a846994f748bf898b133ca1b54699b574b5ddf292fe758eb35c27d26d310549b3e062a6e32aed72aacf77c9c33dca32c65aaca7b3cb195b58b5dd233c69d0c50686d7778a0b4c50542bf28acf2bdd71b)
(k 0x2524a66edb12d40896c1daf2b19e758eb56daf1b27e33d3f778cf728e374c8c276063ae2a3a66e53cc598ba79572e65e69ecf7797716acf818b19ba4c6d867d8e075527e5062a2c469a74cd81b5e4e32c699f21d2cd29eeb0a7b3717734dd9e93141698eb7cd0cb0858bae826796118f991135f8eb63d5c5f854b1dd7412e6cf5099750c74d6d5e266ad65b5e3631c39b4c778e574be4938e963b0c568b1749775f8e563b5c7289126e89668e510eef5ab3c668731d225d7ec3698cd162e915a3d562bf1ca255a6c76b882b0460be458da63be0acd0a377ad59ea11b634df240ce5619051dec712ab16b8c120acd142b567abc6d945778cf728cf74b2e4759))))))⟩⟩⟩⟩,
⟨⟨⟨(b 101
(k 0xcb1e6b3132bd0b39a9f44d4f2ad29a2eb3f1a95915a1acfb3d92975548bc9f4bc9166a26ab306aa106ae7092cec8250a741a92b61ab6bb211ca32b819e879267211663234d22ce6ba1664508abd10ead1539e9f66b0d27a1f43eab66a4f46067a53eab8d30aad92ad44d64a12e4cacc9aa844fd4e26b81509cebad5)
(b 191
(b 75
(k 0x15714e3d0f228450ace6b0d26e605379ad34358914f94926b810729ade5432108753a9a29cabcd6ba3023906dc0b435d24a6066b2126f4d508191ca0e6e5498b326ed343cd45c9599ae346166b4d5a9742e993ab813cbaa13b8639dcf335e4ade64f39895d75864d49d9dc398c32cd8f573cdca0e443ac25d0fe4d5ca64598c35a937256586ae5866f35ae88f9bc6b909254d48ac349582cf8739c4d744798995c85a68d)
(b 99
(k 0x5d0baa1096154bab52ae7926ad70fe104ee9924a1c845b9cf239ce213e7a62b3504d34b9c55e6a8a9499d9d4929574ee6a5d5082ecd41bd267954925052694e8b306b92bcc2284fcd4a5c94ba774c9cc4d5422cc3a8a19a8d706342a90ea71032285525d11649535509a45aa644ae2223e6a793b95d256285cf492fa5ec3ab9f2a3aebf251321d6393a8e73c93b34cd6ae8708a2565857e931429f059aff0613f89ab9ccacaae8f9a95726a450f21e66a1dd6a750ee9992a441143caa4548990d47b35349390799cd74264d206a8750cd4bab9)
(k 0x176df32aa12b4228cb468b91bd65fb4c4a74699574a7b4ca8d47392b293950d38914a749592b256d3bf89faba1e8dae89fba89124a79049b5d0e2a873a1c8a692ea1166a2ce4a54a355b213921e4c6c46922237d2df379a899c94998c35492fa4859a866ba50f20eea143ab43693392dd6426644846b2526e56937c6cd67a7527e133c2c87322ac6591465e0495a7f2108b39ae8d711e4fcf2665427520634d164f95759a366b0d06a4f44fab20b06a1d0cb3ac345087730cea46ab66a2243c9ce2ccba350c743ab64ab5)))
(b 91
(k 0x39c287437d27e59d265ed34b3aca59e9aa49675ece4686924bc3ed9d59133c5d852637c32c88df46a6f16bc681aa871a8fb8db3b3a930f26f40e0d43ae7b2c94ac9599b85d34a9534a7db083c9f5cd2c24948dd8f2664f9a35276bed7c8db945f6b709c59e12fa1d2c2ad0f2c57395937a30357a6915acf84b0df6473524a07dbec9716316cf3d)
(b 71
(k 0x32c931c662d26751a6176b256484de66a37c37efb351973b2ce6fcfeba2ba417346f92b73acfa5a4c84cc8939e8bd9c95b1a78b2fb239ac3459935434a9c86f230e464242e89fbca4c9494990d9c90c8da695)
(b 81
(k 0x254d2b14628951cb422549be849dd6722356fb5d1aa4dc59b549bac253ef35dd28bc9f45e742585221445c82c9a584ea5fcf2c5be8990ccafe9f7986cd4b0965ce93537b6126ac5be9352ca4defa5f66ad526a4df42c8a56bb252ae6665e59ccc9b5919f9250dad2ccc91887b3cfeba49494d649f9a5bb95b84de66b2111112ac8e17020c4308c34a8e790e46ba6161a4349b9ab81111dea1b7d9ad34d09aa6be4a4acaeb5c95b9c4ad9cb1aaf79909351573c87da69d4ba979256d72bae73997218e93256d73eb549a9352ae72839439d70a35c26b9ce509ab91ce873cb16fb490fa2f45ddc84864ac7152174f2c50fa2a4badf716754983ec94c897461b95af3d)
(k 0x24a7507537b1462ae49a8499ac237799a86566494bc97948c65b5c3335559f4495aa24b6b62a6494985a4861d5e4a9d27622c4aa672112b25ae8abc944a8df6ad7672354ad892a55275d172576523ce9f799a8d51a14e52b5d2f25fd679d9579796795c86924a44fdaa55d3b9296b2cf3f90d74ba88b2b461a5481b56bb392724ec951124fd72d5aed346058b3dc89792924f495d24fb210da2e6421a66a27e4ad50c4ef45fde66a2ce927514fbf9350bccd4e68b13381ae8e510e4726a29dce734acb5ae692149e29e6999eb16fa79)))))),
(b 116
(b 97
(k 0xad21a49eae99d654125e59e7e4fc30ab6aa096839927e265aa10ee72764fc51619b55a167090796484565cfd0f46d7439cda664fa2854d564508d73ed04eaa92ba557022ab590adc2de50e23cae923acd5cc0cacc6a47099382b6c73aa841b6b2ad5f8de9d4a90dead18e7d6b95d71cd4568569d64e4fdd621b3f0d33cd9c6199956d54de46c87cec71cbd2631c559e4d8d341d5421d55abf0fa4ff1a4febb277393f2ba2a67ec703ae954211f3f3ec9daf4911a394699573993f4f8d395e1c6f8aa9d706898c35337935282536764365e4266b531aa9f4986f26b592074d2cf4122655e6a60657552e8a114d81837d566a416825d6b8af21b2f1bf355064695)
(b 107
(k 0x7d17e252af2cd744d8ba9b443c9d6621d7e9915e598b4afcb32bb852c8c70161cf4bae8fab3a480e9f66aa126a1b40f88b36afeba911561165fe6b1b5f8935d94d0af37cfca8cbcb3cec81d04bccd56695)
(k 0xe504d3a976d731a2a3bd2767d2153621566c70fa31c5fb94eac3081958b32361455ed75f94d29b5d0f7410a69ecfb3325655887759492bdbf1b0fa106d78dcec738af40acd8e25c97acc4b93b639092f2d759a6c4092f59abda635c6b6563268f35b2b36ccc1bd8e22db61155e55e0697acd862cc1c9c448cd47588b59a044b88127ea9102918db5cbf65ab4ac8b3a08854c9415686dd684ee1ea715e1de4eb3045d6a64719235f93f283cf2769fd2d66851794daea35c57b0c8a5049fb0cdaadae8e71662ce4e8d13e27e55bc8552ba6dacab66a23461ab435f4a7d16617456f06a222c56cec57cfeba851c1c893f11b91ae917ac99552c9)))
(b 140
(k 0x59cbc4ee1229b7331c97c244aa862554aaf758b325657e6a5ae9a5ae76c7192254338754abb79b545f8c1147474b847ced762bf332832724e30e8e57caa24f7f2aec70bb4760a86b231cafdacbb859d9d7744a57470b35fced5e304a8abcb9d5c9a979aa857d6782891824fe5259e662ced631e777f2a32b97b5c9792f15d58a84be5ac89a133551c336d62feb32d2cf2b2a257d4da7cbd2e26a9f1aabf12b5d3272b12af3093a7e6a48d2a9594d0b1b59cebb096094f17f672d651e4e9dc249dabc82850afec72f59b4c5f844ab6ce2b6ea2fd6632452d049f8c9a0822b254aad29a25b75a0afc26e4e354b3ac676b3848a6ab56b2f2a8ca65edb)
(b 112
(k 0x27695d9c64829daebf75cfca8c8c7191b9fc5ca08bf8d863cecb3cac33864e46373f7fb2c4398e3ac21d2ee75692d10f73afd4a554ae897a08bf52bfd6217ea50af75acdaa2830f0ca39516a32832d1feab9851cb5d87cecd364c24408eb26a325ca55af8a4b969a21b559d9a6544a8cd4afd26372f)
(b 144
(k 0x39c538d56389769c8caec3c2642d2c94cb1daa57c9a9bc39abe994ac9d94d97a9da6ff18e39da63049d90f7b92369afc7f96b9693f87aec21d4a295fe53646c76abcc18335918a8ced172832317e8bcd592e525e5ccc1738a8c6c5fb959a2cc73c6c5294b59a8c9f86f14ae75fbdc4d526af6a8c12562569fa79dc4ca5ca7162a6cbda6eb)
(k 0x6aa8c61b4c35d2669d64ab95e2bece34c61d5e9613ee76592d2b34b1c75197b94a592f296c925ed7918d519219e86ab7b9750976abdc3789fb5d4ecb7f8cb2cea5d7c52e6b4f15e26a91335ee3547fa1d973f27e59ea32f75c6c6b9516f95b1418eebe6629cb9b5c8e95b9f93f53e6aeb19ae56593f2a35f394afbfe5e30cbf850b0c50cb6ae6596b333572a6aad465ee52ae54430e835da682cb555e535a6f79195132e56c71ae28ed5a5893b554e1af4757857ab4c137ca594e3055ed51ce4ad5ecd0ad6f893ac854d465ec77591b14230c61a6d8e3ccdc9ac39e7e9715d94b0d7ed518edf7b92f276c9066b0d4230e464ecbfd7d6397afc61951186a1968c99d8970624faa75f97b1dcb0f)))))⟩,
⟨(b 110
(b 126
(k 0xc725214aa959b249690d9c957a595925b114d5421cc56cac3255a5754a7725629454c3f0eaea867a5749e9d45265623e764fb5496a6a1be769592b045feba58d3b1a6536c6968c19e8b39dd9cb1d1d1e26cde23caeb04608979edae564b45089b60cf49eca61ebd)
(b 192
(k 0x3049a949222556bb35898ed2f45eaa44865ab38e872acc90a94908cac862686b0460b549a8b0c6e3abd308dd24a5666ac13e895c7466c4466acc3ad8ee553a8444c87939b3a9d9a52c4b66b1314988cad823049a8b38e9842862659a9d7a971424b566b78b31672d26b6fcf859c4cadcd5364d6c61f4cbd6d0f9daacac93f26aa125a4872e6dca6b38e9351439f1422853e4d51ee589a562775d2cd4ec9)
(b 170
(k 0xa3a2767)
(b 60
(k 0x15f2fe9b166e5115c590e4e5ca324698bb47c0e776713630460987afe2c5eb967a2972929c163699ec36770f2bae39c5538b38ed1c9e93d2921435f9ee1d82324b29999e8c19aa84b3cfeba4d4978c1b3d26232b)
(k 0x1232c72f1632c73b8192f4fd9c25ec6979639d903538c4cf61b0f13b142c181d1c509478e85f67b5b9ac6ca48a19e8c933a4f6c2a1ae8cb8d95525f4988cac769359e89734c89b26ce4f476c361e2f4aeb2656243552435d10f9dd2c94cfc60d248dcd49a8c111f03b38c130f5f182575430d878a18d90546cc4d76573d30e64b182fbacc2277032c73f27ece26e8e4fcb09f452e524fe931d2ba2867b0d8d86089b4bcf4178972fc0e1e26c8293db19f4a38912c2c19e95da495d2362c28360cf48dd24c2a10cbb3cfcae90fa4c465783)))))
(b 122
(k 0x46c86850cf4c5ad5662371d658452957ecd2564fc86ce53d2ab352ce32d4b2b66887155a7cd4929674acad82df1563956a2c5964555a122455f91126a4f48dcd49ecad26a1608bf27a8f182a125f115cb4c5089516b1516a4d61aa1598a127adf558b3126ab17d97a7aa1638b511eb9222a169929142284df67167550c75392a435664d56a935fb745c9474394f179a7957b1cd45265f2b49897142d322640e56bf2d6ce57497d24a6a854ad5)
(b 107
(k 0x4d464d5c31d262eece53cde254bccd6121bc5ed3c69c8ed9e9e935f8a50e7b30a5ce4c4d3449cd74f6328e4994a2fd9234c5eb7ecf4f4fcb450a9e2fd825754f2132927e31d4232d2e4fc9fc26525f463a85837937887272b91134f2126366a2126daeca45f93550b05924a45feb45a67e28642636735d34260d254b032764ed565342e65b2916b495d93b6fc3c4a8bd14b2d8eac229b2dae9295767258c2ff0e9793f65e0e6b23)
(b 113
(k 0x51c9ee64aa8bf49a345fae49a93564d5c8e9691999ad664208564a7c5fcd6ba16709167679ecb46498e4ed7e32469d9cae8a190d1c9ca7a57643091674a93927721bc84865e35a7afd67030b59e97963925277211ca1ed673d64c3c554a5d76429c8a10bfabb945ee0cabcbe6b23)
(k 0xab0a55fb2c5ad2e25652d323a2d48e8bf5acb450c8d9a4f4bb14aab0a555afc8e86f25697126bf818a19185fd3c50c8d56cb03daad0222486b9472c7526c77193529a24f3a4754a24d7e306cf2d276584ac8b549e74bed9e7aa4c3c969059c8c117ee59ac8dbe1262cc53dbe931becf2d049d8dcb2369af49182ed7b2926a206b339a149a92d5585587cf44b66a4a42169e879cebb2113dac865f06baa5718a126acb0f6bf1961a64925d1e3b459b2c20566931664d5268f142534aecd5669fab9592af4d11f5da397523c509ed7f2d1e620dc620cb563856c7ed19810b54995d42e25033d59c3dcac9))))),
⟨(b 166
(b 141
(k 0x35542cf19a255a2e50ad6bc246394f879def31b630d9e2fef30e543c254e1430f19e335cb09638f70cd67b965e1cea18a8cf77dec43dae35c8fb3c59c2856b5ca0b6c6db3e925244ab06ba59c67c24b1cbda303)
(k 0x15d10f849de70eccbf8efc38efab8e18d887c465f7b05ede70f6795d6dc0c978c72674fd991b0efb1cbef6594978c74ab044ab3e06504c69bf639ca103e4dd683b318ea09ca4465f7bb795d24633e13b32e77b2ba2559f03a9b4c728cbba8abe342cd967e87bc8de75dd98db212a707f879966db1c6195788cbcb78c3aeb0657682223b30c350b96aee1bd8db4ce073721230b6f19f0919f1b2df3717567cbc33c4a94963e35cf4f142e1d99092cea72e63961e3966ec7072cdd9f2f18612fb8ad62214f8d142c32afaf72981143578d8e718bc0ad45ab0d9ee1bd94f2cb673da36c76b3f1ab519e33caa28ca5187d7a9ecfc6d4e071f))
(b 160
(b 182
(k 0x5cc2aee6ef1bb7f9731d337baa12c74bc7595d7fc548888ad9eea05d7b2617797563e84fbec6bb41)
(b 189
(k 0x59c6cee6c73739b2e6246ba4dc15753e968ddc82d4c70c2d2f167b9933f493b26777266e5177b9d4f0a5dc9bc54658db70953bedce164ec9dd4c54dd25cdc275ddc54ee6e5175b9973b3c2d2fd79dcc896b68868cbe2a4ecaeddd7b2de2efb1bdd9d539b8cb2d457b1cb1efcb18954d8b557c2c9bddc65b94b397f1d6e536f77c8d4ee6cf2de21693748e11c2b58f82ac2cc8e16a63462a21e952d6ad16b810c756de4bc9796fe160b57)
(k 0x424698d582b841be5e69a2a23fab9b8b52560acf31a31cfe394fdb460b571c24248490960b1c60b85a23bce15a8b52d6ad1928890c22dc2c1212a56d8c723ee126e2b5c2db26e709117fad4ee2942c9074ab9c9b8bd14fc6dccb7cde3e59e8a6160ab5097e8e3e58ce1d9d165d6d66fb459e3fc738b51c387c294530e726ebfb68c144989ba987598167954e18f88b2dedb302c77f8b525ed182dcd15ab90915ae11d4df1c9a2ad6837b)))
(b 156
(k 0x354bd28e75dbcba9cb3719a6dba4a0bfc345d69b96f142e7dd5fa3a49b8e9186a167e1c82d047490f398e95befe58d6ae5bd9af20b41a18e510f67f5417be9c0b46a32f0ef6a92f19eeb19edbb78b125ed121ead14611d8626751bd8a3a1b5476b6dd239474cbc59b5459b6e6f0b)
(b 164
(k 0xa2a84d58cb698e51978d8fc2c345cb2f18e5745ed147bcdca7c7e0ef32ba26f5d69a3e2e34b5151f97c0c395d247e0e29f070d5b8d045e9c36ade68afd1b6644cb21ef72aeed1ca5cde62cee59be14bb842d666f5d838cf1a6303e972a22bcaf65e4ccc3acc65b945eb3c33c3deef6bb9c7c18f735299167ba43566647d5772cde1751)
(k 0x6347f951678c78790f70bdc6894f5395522252d9eb529652d9f5381c1c5e99e31c70d4c70dac709519bb961e50ca9b3c637663dd9f0f3869f0b2921a2c1708859a34aad470d4d9e1d2cd1b7cf7e8eb29ee926edb1ca2aec150b84618955a865aa65adcc662f45175ab55095366b3ef64dd115e6a253c88d9ca78d167f5c59c66de60b5381cbc66c5ae1c72d2cbd8cbbcdce5f2d))))),
(b 160
(b 147
(k 0x25f7957497dd472cf48b9638e8bf99949978e13432f25e29dc2811ca2cc6a8942df49992fddb36a58fbada5c2fca5bee663bdb311252df62addf7d9daa46465e4cc69cbc77caefa34eea9eb346394b3ab6120a6f21e23eb6ab16697142d37789b1bf572c75b70c9cad96339373ce949163aed6f125243be9632dc35bbe8a11a6c7454c4acc1438770df6c2357a534b63546f335)
(k 0x1451de952b6c51a12ef9dad8cbb0d74c5cf42867631cb3bbcb76984bb4dc2444a1eac70b7c70cecdf2b28a0d4baa2782694abd149996393dd5da59c62861b1d5c194b251432a9454b142a1bddba51db5116124f6799dd6fa5f4a29845f596616a3292ee56d3629c8c1670a5d62327a6c747290f1cae1b18334af35c58cd2cfbb11749c8d272bb353173dad842acd2719aab1cac51cb23a59351c2af335be334938ed708e1dd90c72b1477aae76a7))
(b 166
(b 124
(k 0x4349da3c8686990dbc93ab38192f5397bab97b56434e2c818f3abcec5989734e1a2a49779d8d1f6720658de747296599951433d0e5ae8ab9dd861a25cb09cc5871634a6de70f09ded6c22944bc3469d76ce4f450f8431cecd3349610b09ed429334d3b2b)
(k 0x1530713aa72aef34545de0e225e63ce2a55d3f95b1c868a78396f79c3c518a1146b34b9a70ff2f41e8e274c1ed4b2c7426da7671a64ed073d958a3276691669d0ca5a486eaec25a6ce5ae7a59e56970c141b1e1e51caeb0507167bde54ada1e2cecf632c220ecf8b2ce27a5aecea18391d2d7674ecac1e739b3ced1e53441c1cc72b6126a11673f83a5ca6aba2cf5d2fa1986a7459b4d7f032ae3961e30c34aa487aece59d87f21a890d2970e68f0e550a55824fcab9fc30d2e8f1cabf1e686c3c63cad3a4bc97ddc4789b97cada6e1))
(b 175
(k 0x256d330a628b0c8e8a0b191e952ad51de6868a4ac39b4d8b7d25a34c9fac38334359918e91c2d312a5876aef8bd749692da18ef1deaf28697ba4b0cae2f0d2a26f58a50c4ac96d8f33938a92b2570d15fc9d762f3d)
(b 172
(k 0x3bcbe9e9a6d2cb3acc50e2b3b1f611ea17490f1cacbc8d7e22e734f5c2c32d65357e535a658cd28e176e64779799fd14bd94dbc8edbb93db594dc5d4653031a6163a2de5c25d4baa24b3987baa9a38e54878d3b3bbca69b9bacf62b0d3225be7a2cf29b08a28651dea1deb54685c2edb29492ae277651a76b50e64d297bec8b3cec60b4f323bf43631073db14a1d46fb2b)
(k 0x3249fc3c599677dd0c88cb4b3a52699292a57f2b2562bca70ed50cad925ec588a154b0d7f232725365a284bad36462cea51be6aef43d96b4ba8b0d95c74878e586887c365a2eca2b550d16bbb8efab9032d6fb31eefb3d349987f1e6efab8abbb477d9e065862b7d8e8bb14e3ceaeef15f5395f61bec286d2113675f5aa5a69a2ec54d5dda3b67b0306aef53d81c3e5259c5f961b3ca442d14819611c3655d9bd54bb50d21f5d2526aec2a190f1e670ddc5fc1ecf7d16177993948bec54bf18ae187823ca15d99b99b4cf6573b)))))⟩⟩⟩,
⟨⟨(b 162
(k 0x1091b6f321239df74b18929f71879092630f3ee965f4729b635e1281dc436e1e81e264e22442b24bea64c48c9e0899469ba95346d33d27e4fcba79931a58becc64e43ce790fd6d7c87d2c6d8d784a0727d292721e9927e938d2ad0823ee9635e4ec1c68d11b7c51b636d12424553cb54468db6aa66d349)
(b 134
(k 0xdf31c63c0cba95f9eb6c9e98d3173d0ad28c30676c39fd55b72f)
(b 113
(k 0x1091532f11a1b54205dcfebaa124e9513f7d831aaaa4bb751ca5f5de5045abbcaeb952f5b8a165887d0479e260e28462e25f67121e208c9ea94b2e295b49990da452e281192326ea95a094b15f3f2974327e4fd970719628c9fccdf687dd44ee123be96658a3296a97de26ba852d22beea3ec59dbf993697910b714090f186fb4a9275c477975b8a0435b449793f7daa6aa40c6fb2c5d943177b1cdc3c5dbbc65947698cb54beebaad2ea5c48a18aaf4a9092bc57a147db14579754a92736ab6bad5)
(b 190
(k 0x1491b78d0ef7d854cfe1e52e325aed3551a230f322570252ca5e0692554175977914b87cc6ba186d112f2fb0feadc4989495b86da35879912a10979dc6622fab7a4e3452c6db0e7b81ecb047d9716784bec6db27af33bd365a497d5487971c69811e7718ccf4666aab48efa5cc56e635539d1b63cd8a52d6e998c3a181530f798df316b7342c36dcfd33aa94b3aad12c630ef3a594b93dc67a14a36d0ac914b87914649b4ccd7430e7e1b68d57592810bb3bc93b961e3bdf695a0dd49f94b988ef17d3c931689414aadcd3b492fc08ef15e95ba86ddd54b2771750ebad5)
(b 106
(k 0xa0b6d2327b2b1754f606254a39b6b7355df431479898651c49c25ae5f435dd467a84a3c25de33cbab0db6fb1b65264e49e9624ee72eadb149b9dbc5b9de6de66ab2f)
(b 99
(k 0xa32946da14356629905d5b8bf6485d509893c8a31076b98987b94659311963d196854cb6cb35d2fa165aa39442b6c7d8d56d96532174851ca8d0f35b97d6b8c583491ca305e643ce727ecf6d8c5d7df61af7134a3959236d9e6be2c3cdf46d8db679bd1ca5d6be66aa3cc4bdb6e71f65af12d7a48db20e4fdb6cf1cad79eaa42bf3d87857c3ede262fb27a576830f1317d95d16f4187dbdca95)
(k 0xc721e4fcc4cf5b6c90b3938db1199ec1de6cf0ba1f79b60b5c2b6aa52cb8a5464a0472d74ae8aba1cc4cedf62cc9ecb61e97c78d720edf0af87bcc7d89787b96d62132d25b0f1ca1672d778d579d24a4b468e21463bec43ebee50a5c1e7af3549752922050b3d4bc558b387c25b65248c85ae26aa52e9252ed33b2d22d5123beba356922328540d04528b5bcc46904a49e61e52c42d25de50563189549def38c8ba94f4cdc6d33d2ba48d47a594710b3b1491325d50a8177d2e1e4f4f330f4ba1cc6fab7))))))),
(b 183
(b 97
(k 0x26f810b39bd845865e44dce496be9716197869b1c9eaac95b7ebf6b11faf9f24be9652c95e34af9f43fe5e4dc8fd3ef657e5693296c925e5c66ee72c64bdf3313994b27b5f23f2b4bdf4559d657c59d8c58dcf619b95b2fa6b58682db)
(k 0x87b14599679795b87cdc5b65f4b2a36915b98859ea32faf9830b3be96357eb31f15f3bbec6795bac8e30f9b91f0b319f1f9ba16d25b5571b70f21e59c87db65e85a0e74c190fa58dbaf9371b35f17b9b8d1afa4f3a1a72f06cdacdb63d7d6934a95d0716307411b73718b5fb392f1ad6ccdc65d2dcf612d257caf8c9a0d9ca0d3e5e33c65c4c47d777b1f75f2ce4edcf51119738ac9cf16db9b8eb2b7372fb4198d3434e9e39e925ae766667a1d72f18a37c6fdf58e972a4e6b6ebe5ac65c7ed24ecb3df431dce325fe0e6e765e0c6996964ae66e314ceaa4598b39bb6c3578b97df682f5))
(b 179
(k 0x52c4d8db5d85d975967311a182d15bbac4c5d65adeadf24aac94db498b666c23d6da3aca58f5b4b4ebe584debd656a11a236ed2a5accb0961bd95f127611a6f5958735ad5b2833b2dab3ab967242fb0d3bdbd696c51d624cdf3aebe6c4585d72fb689395a633f32a3ad5e9583514fbe90bb118af517d2f8f1b08df4ba97af0be3ad5e4de756e34caf869d7f669b1b6af1eb4f2d72bb3a6351)
(b 173
(k 0x60d8ca4dacbdc3ca9ab231b81a4c7c604b78fa2b51484be9ce6045ae3f8dbd8bb9dcbec56a34d)
(k 0xbb53c97cfcc4cec69a2a59cb0899acb4ebe4be7e5a67660473e2469d7c6d981176b78f9437b9bd34b0961c59592dae79d8b1b9e6f491f237eae48d4f3034d23e62cc5e0460e369749123698acb4ebf519785c50b6d0854cb3b512be6778b5929e57e3e7fd367e6245b8d3a7d446cd24f929b699dc84625a65f4b5db4bee5ec25869e57d7d2468adb6a252c7dd64c5a2b619d9232bf5916191d44bec666f252c2584abac7a533293923b08f51a78b16369b065f7b44c9b8f591d4460983b0caefa3d4a594b7a94bd887adf6a32f2965f6564064761b697d233b12be57e0244ed33713644db68cc8c9b89b1a77791d469b41))))⟩,
⟨(b 111
(k 0x4ac27f435bc6c5bc3c95857954a0a15bb0319e47de2fb27e49d2b6798b10b7d87bcc9793f23a283751cf3f42b5dba49d234ade6c71ce24cb1a329b14392abc8c92fb1afe0633c3157ef17d9031e2af918a595fa1d6453d053d8d8bf206a124ec5103aac7c928c77cbce56d30de35d5e4cd7e4643f8c55fb5df618ea11d64bdaeb78d82dd335f3ce1ee50316475da09539f93f9587d4ec87d2440edf3f6592b16e7985ba66ab432073b9288f8aab4c5559f6f93c0c75cac54ec6494b3b7c3c2576fb8cfe7adb)
(b 131
(k 0x2148d92534da2eb2a22de364bc61d4e1e28297d44a8cd646e5)
(b 101
(k 0x17510af30c78792767bdc8c8c74a95a2bc99d2da224c498934aaeca6a1ef767903206872eeb1133aac65a6e919e5f8c76993a5692f15a21d0ad374b5c18acf6992f428f329ad35085bc8d0f2aa4be4ecf7bb9c506a249e4a49ca9c0c546b3231a656e3b1b12e54e833f5793b46c21d5a4a687230a7a0cfdee1f43ea9c2ab51a0c8c546830312e12f6fa0cfd96db29a284a5b3ca7ade363a496d2e5e2671d16e535755791965d052f918b3989acc8c62b0c6295165b6c91bce1ee5)
(b 161
(k 0xfb1b61631b6babc35db6cb1d2f70c36d8db7587dd2daec504d94989ae9410a65d55ea5b4cadbdd2a36c5fd6ca59a150b5c32e465d6072756b7449da646e9649deee7)
(k 0x394cf27adb172f1226284de11685728e911e2bd1adb56b7439eee33d19536360cf97dddd235df61f72f2864be6a33e57a11ae2c5e217456b759e2c68639e577727a4365e30e664cda233d3373c641e9332a71973d36aa52c4adae9525a5d7422fc5f9ac8f286ee1865e6062cf12ad8cb7491891ddd2b6bb1682d31a634453d2f19ef169b15d60d36bb3c508a14ab1c56859ab456d05a7036e8cf059a365e1e53e52656d31a652453b5c4365ef767a85ce39c69b145289eb3d8a652925666a2fe7a2ae7e8d1a62355a5c98b416dc9c6d8e934c9292367b6d8a20725688cf27ef752dce1ee2feea282f742a5491c343d887aed6649cbf67ab5baf3))))),
⟨(b 163
(b 101
(k 0x1292527910b592aa57e9e26499d667e9d9b49fa0410b298483121566226b32d7093c8b318395b8c5d97f09998ef323a75acf8d34b58c37b94d187a7279e455e9f599fd74a8842a6dca215665554f157aeacca6c6e7e1271b237832367b71)
(k 0xc3196814ac6588159cec4288b331b6618c32a31b6394995863dac8d8857db6e7610236c97719e8c32dad3061aa8973cb1e66e316622879408878a70cb0d2a6e434cb29113fae9e4aea7a2566759508d3176bf06d489033f17140cf43dd862bd7f3356b745571216448ca70a4ec99cf5854094d1999590ae32fa52ca5b8fd261ce311ab3c4ceca68cb19630db7a7f494d5af433fae8c74ac408c39f9e6926e4512567917edd27612f3395b4c4090f7bb0d2ab90f25756b3dcd0a5c508af4c8bb488aea45725116657d2e686d6264e77b9e67e1ce511ae2fcf23d35d50ddc3edce526a34b9d89f86150d74d08d7288d0dac973ca5666d5))
(b 160
(k 0x1a123f3b2da356fa5c67668667492da5c45ee845fd7c2e4f3499586aafdb91ae915349596789e86674529225659495df7d2bd4892b1ae8123ebddc92b25636d725aa041231ff48649af6b4292b39886c7d2e7baf55dc48af11aa7192ad28a4fdbab50ed5a9932bb8cf4a28e4df4d093dc4e64da2e4b28c918fa4bb82cd867fa129789ae96b256c2cfd2a2441968b671324f4c2285224ef12d0adc95b5ca893fd0b257b29)
(k 0x5dc244267b0f0e3b6a925b4bed9e8a2da5b77bad2234f5269a5345d89b2ce8784b9430e1e43ecefb2cf4f9ec7c5d8c79e97d88cac6d9bd4297b1af8931a635db85368b91656a81650b7d3cfa44445b9e5aa5ac42c2593890da74d8659dbb59ae959312b929a59c79c4b552a264bd967819845d91a9116e2e4ca22d938922237d865ae07595eca46da8a30f4f9c8b58b9d0d74b5a67452e2bec465659c76b244a8d35e96b17e8564c0c9d8ed999a14acae5313))),
(b 142
(k 0xe512f58b4c2a5ae515d62f466cbda71b1be49c72cdeb235e96958e52d66baf44ddbe29da6a2d664638c5564f610cd8d8d73ee65512f34597b3c6092d678b526ec211b23a98c137c97a3acf3568aef)
(b 117
(k 0x4bd0937c48ed63065ecf1c24bc67bac97b94978de46daae1b0a6c48d9e6a88d609be2af2319ea8cbdcb371178d82fe472f7292f25eeb8489f0c29d10e9515e2cd322cd3a25f614ab55c2d317a15f17192cf97870d742f59e174db771c31317e911ae55f4b2f8dbfc6a94b588e55e91722f7936b897545eef4729b5bca545e9bd3295f1caaf3ee6445457d7b2345dcba59794b0df1317ed51561dd764bd5ec9156c733c578af6494358b4e36e9)
(b 122
(k 0x45d1b2a32f2d435c9ac10b38db44708679f5a242470d758219ec11947d0e193d76c2a924e49c65c5dde45e5e49e5684d4c33e2a25f2b898d50fac723c50eac566aeb315768c242d5c21a27dcccfc425ab5d8dbfc70917978cf959598d8c12ee48a825265f1b84b4c152e168849b051a5348d84fdc31bc5a4c50cc46fd0d6a16ad1392310b38d9a4155822fb1b7fa85ab45)
(k 0x113166ef1a62d471c4ac21d27ba798b0e3276794531351728992c29d99cbc9f90b3ab511df5d27f45918ef2749be064f4d1de4e8ef918b0af45eb5c4e9091ae8f6988f1aea17f8d71ae4dd8445d1ed30baff4ae94b5923b18e5384ccb5d4245e7e84d165e46c68c245751e26c5e9bdaeefa1b049792fb092f698bf32c9529e55cb9cbdae474d7a18d323646e8b438ba6dde32c33e4e5b6362bb2746eae22f995465e9b7091d2bb1b0a130f23c18a12ae37570d38da13430ef8dc5c999331464ce2fed3e8d7292cf2be30ec333d297916b3eaf6a246c99c5e8b2f748c3143330c197c4ca693fc1957157a2abb7d848c713f63c4cd397c6c49c5dfed5))))⟩⟩⟩⟩⟩⟩

private theorem closedAll :
    ClosedState 279 (0x60800202000000000000000000000000000000, 0x40000000000000000000000000000000000c0100000000000000000000000000000000) ∧
    ClosedState 279 (0x62800200000000000000000000000000000000, 0x40000000000000000000000000000000000c0102000000000000000000000000000000) ∧
    ClosedState 279 (0x60802200000000000000000000000000000000, 0x40000000000000000000000000000000020c0102000000000000000000000000000000) ∧
    ClosedState 279 (0x60800280000000000000000000000000000000, 0x40000000000000000000000000000000020c2102000000000000000000000000000000) ∧
    ClosedState 279 (0x60c00200000000000000000000000000000000, 0x40000000000000000000000000000000020c2182000000000000000000000000000000) :=
⟨(b 163
(b 120
worker1.2.1.1.1.1
(b 162
worker1.2.1.1.2.2.1
(b 127
worker1.2.2.1.1.2
(b 134
worker0.2.2.2.1.2.1
worker0.1.1.2.2.1))))
(b 175
(b 147
worker1.2.1.2.2.2.2
(b 131
worker1.2.2.2.2.2.2
(b 91
worker0.2.2.1.1.1
(b 107
worker1.1.1.1.1.1
worker0.2.1.1.2.1))))
(b 167
(b 123
worker0.2.1.1.2.2.1
(b 147
worker0.2.2.2.2.1
(b 107
worker1.2.1.1.1.2
worker1.1.1.2.2.2.1)))
(b 173
(b 187
worker1.2.2.1.2.2.1
(b 195
worker0.2.2.2.2.2.1
worker0.1.1.2.1.2))
(b 181
(b 164
worker1.2.1.2.1.1
(b 172
worker1.1.2.1.2.1
worker1.1.1.1.1.2))
(b 183
worker0.1.2.2.1.1
(b 159
worker1.1.2.2.2.2.2
worker0.2.1.1.1.2))))))),
(b 116
(b 91
(b 160
worker1.2.2.2.1.2
worker1.1.2.1.1.1)
(b 97
worker1.1.1.2.1.2
(b 107
worker0.2.1.1.2.2.2
(b 99
worker1.1.1.2.2.1
worker0.1.2.1.2.2.1))))
(b 156
(b 120
worker0.2.2.1.2.1
worker0.1.1.1.2.1)
(b 126
worker1.1.2.1.2.2.2
(b 166
worker0.2.2.1.1.2
(b 131
worker0.1.2.2.2.2.1
(b 176
worker0.1.1.2.2.2.1
(b 111
worker0.1.2.2.2.1
(b 106
worker1.1.2.2.1.1
worker0.2.1.1.1.1)))))))),
(b 111
(b 163
worker1.2.2.2.1.1
worker0.1.2.1.2.2.2)
(b 161
worker0.1.1.2.1.1
(b 156
worker0.1.2.1.1.1
(b 126
worker0.1.2.2.2.2.2
(b 166
worker0.1.2.1.1.2
(b 176
worker0.2.1.2.1.2
(b 106
worker1.2.1.2.2.2.1
worker1.1.2.1.2.2.1))))))),
(b 181
(b 110
(b 95
worker1.2.2.1.2.2.2
(b 101
worker0.2.1.2.2.2.1
worker1.1.1.1.2.2.2))
(b 116
(b 166
worker0.2.1.2.2.2.2
worker1.1.2.2.2.1)
(b 113
worker1.2.1.1.2.1
(b 107
worker0.2.1.2.2.1
(b 114
worker0.2.2.2.2.2.2
(b 112
worker1.2.1.1.2.2.2
worker0.2.1.2.1.1))))))
(b 166
(b 116
(b 97
worker1.2.2.1.1.1
(b 93
worker0.2.2.1.2.2.1
worker0.1.1.2.2.2.2))
(b 112
worker0.2.2.2.1.1
(b 124
worker1.2.2.1.2.1
worker0.1.2.2.1.2)))
(b 161
(b 175
worker1.2.1.2.2.1
(b 163
worker0.2.2.2.1.2.2
worker1.1.1.2.1.1))
(b 156
worker0.1.1.1.1.1
(b 126
worker0.1.1.1.1.2
(b 141
worker1.1.2.1.1.2
(b 176
worker1.1.1.2.2.2.2
(b 116
(b 201
worker1.2.2.2.2.2.1
worker1.1.1.1.2.2.1)
worker1.1.2.2.2.2.1)))))))),
(b 103
worker1.1.1.1.2.1
(b 97
(b 181
worker0.2.2.1.2.2.2
worker0.1.2.1.2.1)
(b 91
worker0.1.1.1.2.2.1
(b 163
(b 85
worker1.2.2.2.2.1
worker0.1.1.1.2.2.2)
(b 85
worker1.1.2.2.1.2
worker1.2.1.2.1.2)))))⟩

theorem result : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  · exact close_prescribed hq (not_goal ha) closedAll.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2.2.2

end OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 :=
  OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1.result

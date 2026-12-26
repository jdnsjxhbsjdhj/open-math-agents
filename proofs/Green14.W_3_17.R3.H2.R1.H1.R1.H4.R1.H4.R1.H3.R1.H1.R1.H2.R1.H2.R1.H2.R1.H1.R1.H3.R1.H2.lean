import OMAReductions.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2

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
def two15At (M u b d : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d8 := 8 * d
  let d16 := 16 * d
  let b2 := Nat.land b (shR1 M d b)
  let u2 := Nat.lor (Nat.land u (shR1 M d b)) (Nat.land b (shR1 M d u))
  let t2 := Nat.land u (shR1 M d u)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let u4 := Nat.lor (Nat.land u2 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 u2))
  let t4 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 t2))) (Nat.land u2 (shR1 M d2 u2))
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let u8 := Nat.lor (Nat.land u4 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 u4))
  let t8 := Nat.lor (Nat.lor (Nat.land t4 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 t4))) (Nat.land u4 (shR1 M d4 u4))
  let u16 := Nat.lor (Nat.land u8 (shR1 M d8 b8)) (Nat.land b8 (shR1 M d8 u8))
  let t16 := Nat.lor (Nat.lor (Nat.land t8 (shR1 M d8 b8)) (Nat.land b8 (shR1 M d8 t8))) (Nat.land u8 (shR1 M d8 u8))
  let r := Nat.lor (Nat.land t16 (shR1 M d16 b)) (Nat.land u16 (shR1 M d16 u))
  let m1 := Nat.lor r (shL1 M d r)
  let m2 := Nat.lor m1 (shL1 M d2 m1)
  let m4 := Nat.lor m2 (shL1 M d4 m2)
  let m8 := Nat.lor m4 (shL1 M d8 m4)
  Nat.land u (Nat.lor m8 (shL1 M d16 r))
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
  (bit_and.mp h).1
lemma gatherAcc_two15_sub {M u b n acc i} (hacc : Bit acc i → Bit u i)
    (h : Bit (gatherAcc (fun d => two15At M u b d) n acc) i) : Bit u i := by
  induction n generalizing acc with
  | zero => exact hacc h
  | succ n ih =>
    apply ih (fun h' => (bit_or.mp h').elim hacc two15At_sub) h
def step (M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 139 s.2) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 17 s.1) M
  (r, b)
def advance (M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advance M n (step M s)
def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (560 * 2 ^ g) ∧ s.2 < 2 ^ (560 * 2 ^ g)
lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb
lemma step_sound {N g j : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, hmr, _, _, _⟩
  let M := tiles g (low N)
  have hMlt : M < 2 ^ (560 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 139 s.2) M
  have fb' : Fact N c false j b := fact_and_left <| gatherAcc_fact 139 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr fr) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 17 s.1) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 17 s.1
    (fun d hd1 hd15 => force15_sound hN hj hn hd1 hd15 hmb' fb') fr
  exact ⟨fr', fb', masked_and_M hN, hmb', land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩
lemma advance_sound {N g j : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) : ∀ k s, StateOk N g j c s → StateOk N g j c (advance (tiles g (low N)) k s)
  | 0, _, hs => hs
  | k + 1, s, hs => advance_sound hN hj hn k (step (tiles g (low N)) s) (step_sound hN hj hn hs)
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
def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 17 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 9 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 279) has2
  Nat.lor m2 (Nat.land mu (Nat.xor M full2))
lemma pickMask_sub_M {N g : Nat} (s : Nat × Nat) {i : Nat}
    (h : Bit (pickMask g (tiles g (low N)) s) i) : Bit (tiles g (low N)) i := by
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 17 0
  have hu_sub : ∀ k, Bit u k → Bit M k := fun _ hk => (bit_and.mp hk).1
  have hp_sub : ∀ k, Bit pool2 k → Bit M k := fun k hk =>
    hu_sub k (gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) hk)
  rcases bit_or.mp h with hm2 | hmu
  · exact hp_sub i (firstPerLane_sub hm2)
  · exact hu_sub i (firstPerLane_sub (bit_and.mp hmu).1)
lemma pickMask_props {N g : Nat} (hN : N ≤ 279) (s : Nat × Nat) :
    let M := tiles g (low N)
    let mask := pickMask g M s
    Masked N g mask ∧ mask < 2 ^ (560 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 17 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 9 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 279) has2
  have hMlt : M < 2 ^ (560 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  have hu_lt : u < 2 ^ (560 * 2 ^ g) := lt_of_le_of_lt Nat.and_le_left hMlt
  have hp_le : pool2 ≤ u := le_of_sub_bits (fun _ h => gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) h)
  have hp_lt : pool2 < 2 ^ (560 * 2 ^ g) := lt_of_le_of_lt hp_le hu_lt
  have hmask_le : pickMask g M s ≤ M := le_of_sub_bits (fun _ h => pickMask_sub_M s h)
  have hmask_lt : pickMask g M s < 2 ^ (560 * 2 ^ g) := lt_of_le_of_lt hmask_le hMlt
  have hmasked : Masked N g (pickMask g M s) :=
    fun j x hj hxlo hxhi h => masked_M N g hN j x hj hxlo hxhi (pickMask_sub_M s h)
  refine ⟨hmasked, hmask_lt, fun j y z hj hy hz hby hbz => ?_⟩
  have has2_sub : ∀ i, Bit has2 i → Bit (tiles g 1) i := fun _ hi => (bit_and.mp hi).2
  by_cases hhas : Bit has2 (560 * j)
  · have hf_y : Bit full2 (560 * j + y) :=
      (bit_shl_sub_self g has2 j y has2_sub hj (by omega)).mpr hhas
    have hf_z : Bit full2 (560 * j + z) :=
      (bit_shl_sub_self g has2 j z has2_sub hj (by omega)).mpr hhas
    have hmy : AtBit j M y := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hy)
    have hmz : AtBit j M z := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hz)
    have hxory : ¬ Bit (Nat.xor M full2) (560 * j + y) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (560 * j + y) = true from hmy, show full2.testBit (560 * j + y) = true from hf_y]
      decide
    have hxorz : ¬ Bit (Nat.xor M full2) (560 * j + z) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (560 * j + z) = true from hmz, show full2.testBit (560 * j + z) = true from hf_z]
      decide
    have hm2y : AtBit j m2 y := (bit_or.mp hby).elim id (fun h => False.elim (hxory (bit_and.mp h).2))
    have hm2z : AtBit j m2 z := (bit_or.mp hbz).elim id (fun h => False.elim (hxorz (bit_and.mp h).2))
    exact firstPerLane_uniq (by omega) hp_lt hj hy hz hm2y hm2z
  · have hno_m2 : ∀ w < 512, ¬ Bit m2 (560 * j + w) := by
      intro w hw hm2w
      apply hhas
      apply bit_and.mpr
      refine ⟨(diffuse_bit 9 m2 (560 * j)).mpr ⟨w, by simpa using hw, hm2w⟩, ?_⟩
      exact (tile_bit g (Nat.one_lt_two_pow (by decide)) hj (by decide : 0 < 560)).mpr (by simp [Bit] : Bit 1 0)
    have hmuy : AtBit j mu y :=
      (bit_or.mp hby).elim (fun h => False.elim (hno_m2 y (by omega) h)) (fun h => (bit_and.mp h).1)
    have hmuz : AtBit j mu z :=
      (bit_or.mp hbz).elim (fun h => False.elim (hno_m2 z (by omega) h)) (fun h => (bit_and.mp h).1)
    exact firstPerLane_uniq (by omega) hu_lt hj hy hz hmuy hmuz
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
def collect : Nat → Nat → (Nat × Nat) → Block
  | 0, code, s => leaf s code
  | h + 1, code, s =>
    match Nat.beq (Nat.land code 1) 0 with
    | true => leaf s (Nat.shiftRight code 1)
    | false =>
      let p := Nat.land (Nat.shiftRight code 1) 511
      let bit := Nat.shiftLeft 1 p
      let l := collect h (Nat.shiftRight code 10) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      let off := Nat.mul 560 l.size
      ⟨Nat.add l.size r.size, joinBits off l.red r.red,
        joinBits off l.blue r.blue, r.tailCode⟩
lemma collect_cover {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} :
    ∀ h code (s : Nat × Nat), Fact N c true 0 s.1 → Fact N c false 0 s.2 →
      0 < (collect h code s).size ∧
      ∃ j < (collect h code s).size, Fact N c true j (collect h code s).red ∧ Fact N c false j (collect h code s).blue
  | 0, code, s, fr, fb => by
    simp only [collect, leaf]
    exact ⟨by decide, 0, by decide, fr, fb⟩
  | h + 1, code, s, fr, fb => by
    rw [collect]
    cases hb0 : Nat.beq (Nat.land code 1) 0
    · dsimp only
      let p := Nat.land (Nat.shiftRight code 1) 511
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
      let l := collect h (Nat.shiftRight code 10) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      cases hcp : c p with
      | true =>
        have fr' : Fact N c true 0 (Nat.lor s.1 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fr x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h (Nat.shiftRight code 10) (Nat.lor s.1 bit, s.2) fr' fb with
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
        rcases collect_cover hN h l.tailCode (s.1, Nat.lor s.2 bit) fr fb' with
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


lemma br {s : Nat × Nat} (p : Nat)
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

private def unresolved (a : Nat) (s : Nat × Nat) : Nat :=
  Nat.land a (Nat.xor a (diffuse 9 (Nat.land s.1 s.2)))

private lemma unresolved_bit {g j c a s} (hj : j < 2 ^ g) (hs : StateOk 279 g j c s)
    (ha : Bit a (560 * j)) : Bit (unresolved a s) (560 * j) := by
  apply bit_and.mpr
  refine ⟨ha, ?_⟩
  unfold Bit
  rw [testBit_xor', show a.testBit (560 * j) = true from ha]
  cases eq : (diffuse 9 (Nat.land s.1 s.2)).testBit (560 * j) with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨x, hx, hb⟩ := (diffuse_bit 9 (Nat.land s.1 s.2) (560 * j)).mp eq
    obtain ⟨hr, hb⟩ := bit_and.mp hb
    have hlt : x < 279 := by
      by_contra! h
      exact hs.2.2.1 j x hj h (by omega) hr
    exact Bool.noConfusion ((hs.1 x hlt hr).symm.trans (hs.2.1 x hlt hb))

private def clipped (g : Nat) (r b : Nat) : Nat × Nat :=
  let M := tiles g (low 279)
  (Nat.land r M, Nat.land b M)

private lemma clip_sound {c : Nat → Bool} {g j r b : Nat}
    (hr : Fact 279 c true j r) (hb : Fact 279 c false j b) :
    StateOk 279 g j c (clipped g r b) := by
  have hM := tiles_bound g (low_lt_512 (by decide : 279 ≤ 279))
  exact ⟨fact_and_left hr, fact_and_left hb, masked_and_M (by decide),
    masked_and_M (by decide), land_lt_of_lt hM, land_lt_of_lt hM⟩

private def trail : List Nat → Nat → Nat → (Nat × Nat) → Bool
  | [], _, _, _ => false
  | fuel :: tail, g, a, s =>
    let t := advance (tiles g (low 279)) fuel s
    let a' := unresolved a t
    match Nat.beq a' 0 with
    | true => true
    | false =>
      let z := compact g a' t
      let g' := width z.count
      let u := active g' z.count
      trail tail (Nat.add g' 1) (Nat.lor u (Nat.shiftLeft u (Nat.shiftLeft 560 g')))
        (splitLanes g' (tiles g' (low 279)) (clipped g' z.red z.blue))

private lemma trail_sound {c : Nat → Bool} (hn : ¬ Goal 279 c) :
    ∀ (rounds : List Nat) (g a : Nat) (s : Nat × Nat) (j : Nat),
      j < 2 ^ g → StateOk 279 g j c s → Bit a (560 * j) →
      trail rounds g a s = true → False := by
  intro rounds
  induction rounds with
  | nil =>
    intro g a s j hj hs ha h
    simp [trail] at h
  | cons fuel rounds ih =>
    intro g a s j hj hs ha h
    let t := advance (tiles g (low 279)) fuel s
    let a' := unresolved a t
    let z := compact g a' t
    let g' := width z.count
    let u := active g' z.count
    have ht : StateOk 279 g j c t := advance_sound (by decide) hj hn fuel s hs
    have ha' : Bit a' (560 * j) := unresolved_bit hj ht ha
    obtain ⟨k, hk, hfr, hfb⟩ := compact_cover g a' t j hj ha' ht.1 ht.2.1
    change k < z.count at hk
    have hk' : k < 2 ^ g' := lt_of_lt_of_le hk (width_ge z.count)
    have hclip : StateOk 279 g' k c (clipped g' z.red z.blue) := clip_sound hfr hfb
    obtain ⟨k', hk'', hbound, hst⟩ :=
      splitLanes_sound (by decide) hk' hclip hclip.2.2.1 hclip.2.2.2.1
        hclip.2.2.2.2.1 hclip.2.2.2.2.2
    have hact := active_step hk'' (active_bit hk' hk)
    rw [← tiles_shift_eq] at hact
    change (match Nat.beq a' 0 with | true => true | false => _) = true at h
    rw [nonzero_mask ha'] at h
    exact ih _ _ _ _ hbound hst hact h

private def rejectFast (g h code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add h 1) code s
  (Nat.ble z.size (Nat.shiftLeft 1 g)) &&
    trail [3, 2, 2, 5] g (active g z.size) (clipped g z.red z.blue)

private lemma rejectFast_sound {g h code : Nat} {s : Nat × Nat}
    (hchk : rejectFast g h code s = true) : ClosedState 279 s := by
  intro c hn fr fb
  obtain ⟨hz, htrail⟩ := Bool.and_eq_true_iff.mp hchk
  let z := collect (h + 1) code s
  have hsize : z.size ≤ 2 ^ g := by
    have hshift : z.size ≤ Nat.shiftLeft 1 g := Nat.ble_eq.mp hz
    simpa [Nat.shiftLeft_eq] using hshift
  obtain ⟨_, j, hj, hfr, hfb⟩ :=
    collect_cover (by decide : 279 ≤ 279) (h+1) code s fr fb
  change j < z.size at hj
  have hj' : j < 2 ^ g := lt_of_lt_of_le hj hsize
  exact trail_sound hn [3, 2, 2, 5] _ _ _ j hj' (clip_sound hfr hfb) (active_bit hj' hj) htrail

private def readCell (table : Nat) : Nat → Nat → Nat → Nat × Nat
  | 0, _, bits => (0, bits)
  | fuel + 1, node, bits =>
    let entry := (table >>> (21 * node)) &&& 2097151
    if entry.testBit 20 then
      (entry &&& 511, bits)
    else
      let child := (entry >>> (if bits.testBit 0 then 10 else 0)) &&& 1023
      readCell table fuel child (bits >>> 1)

-- Reconstruct the branch code used by the kernel-checked propagation test.
private def unpack (table : Nat) : Nat → Nat → Nat × Nat × Nat
  | 0, bits => (0, 0, bits)
  | height + 1, bits =>
    if bits.testBit 0 then
      let (cell, next) := readCell table 24 0 (bits >>> 1)
      let (left, leftLen, afterLeft) := unpack table height next
      let (right, rightLen, rest) := unpack table height afterLeft
      (1 ||| (cell <<< 1) ||| (left <<< 10) ||| (right <<< (10 + leftLen)),
        10 + leftLen + rightLen, rest)
    else
      (0, 1, bits >>> 1)

private def cellTable : Nat := 0x1000568007cc00074f5bd5000213d2f4400056000290000d80089c00438f1bc50010c800009e077cf0bbc791dd3caee1e676e00044769d93ceec1ec75e00134759d5800311d474e00193000e48006f1d073e0013a739cd3a2e61d272e00163000ba392e44000be001ca719c5800739c470e000a4709c18002ac002bcdfb7c701bd38ede1ca6ee001b30001b800771b86de0004d00109800061b46ccdab6500103362d81b66be0005c6b9ad8004e4000ca00059001018007c1a869cd4b4c6a9a5356d21ac68cdcb4500066342d040029a0019e6799d33ece4001ea0009866999800444000e6000766599532eca19864e000d5000be322c819263ccdb1c6e98d80023c0026e001e262989316c44001260016a6198530ec24002ee000dc60981306c040015e000e05f97d80066c000ae001e7000208000b9785de001e85d9752f2ba17a5ccbdae50005e2e2b817c5bcbfadd000df8006896c5ae001a1000922d2b416a59e000f1000418007840008e0004a589612c6b016457cb2abd000c72baae16656e000b5000c68004b95855cacaad000a48006d15454e001c50002a2a2a8400118a7a9c5494d8006114c52caaa94569492daa418c51e000b7000718002014450ca2a85000b8800629404fca0a7d000658005c93c4ee000fb000a28001e1384dc9ca6d000c026a9a13a4cc9ea65000a7800504003ae001cc4b92d25e961304ae000b10005c2529412a49e000ed000128000b12448e00204489218000840003c8fa3c4811d80085c0003a00014469198008891845c8da2c471158007b91444e001e4449118007091043e0006b000ea21a8610e42c92a15000d38002e90841c84a0c4990526282400166001db000e3202804000ea0003e3f8fd800220fc3ec7f9f4408f98006ec0004e0021f001141ea7a0f63ce000483c8f18007e0f03be001de3b8ed8004fc003a0759d43b0e91ee74400180739cc3e0e58003ac002d8719c5000c88001bc0035c6f9bc380dd1c26e0e436e000d30004a800690d835c6c9ad000dc8007ac0007a00032348d11a6684000b46799c350cd8001e8cc32e00194328c9800624001bc6398c320c51aa620da30c81984518c18006dc003a6001fb000f617a5e4003e85d9742f8b917e5c40028c5b96d00079800258b42cc5a965000858001f8b02be0009e2b8ad8006b4001dc5595500073152540ac29c5894d000b280047c000d851945000d4142504002b44f93c2909d800584001144d935000c31324c09c25c5292d000b780018c004420021b000041224840000a000002388d11e4640045a00224228891164409221e00030218858007f88420e0001300007102404000443f8fd0010a0fa3e4004183d8f50001a0f23c0821dc498ed000290ea3a4000f8398e425071800308701be00091000cc0da3640009e001f61a8698007f4000a0338cd000ec8008ac00410318c50000b8000186017c308bc1905d8008385c16c328b41a0598006c05815c358ad000640aa2a06e14e000bf0006d8006705013c2889d000548002884c12e0015c1284909a2405211c4a88d000a18002804410e0010d000e0082204001341f87c1083d800394001d2000860e8390761c03c0de0014b0003406a1a40010819865000bd0621840032e0009d00038800844000701585500100052144004141384c0b0258001802408c168440b82105e1040018e001530009803a0e01e06c0f8340d81980029c002f00b82d000338004f01404e000f6048118005a01003c0a81d000bf80055c00354058140300980059c003040380c0200501a0201800c2280430001

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunk0 : ClosedState 279 (0x200008032000140010000000000000000000000000000, 0x802249789e04200000000000000000000000000000) :=
(br 118
(pk 5 24 0x4ecea6b07de745ba2fbadc1921754eb6ce6d29268aaeea7aa542bdcdedb6349)
(br 146
(br 101
(pk 0 0 0x0)
(br 171
(pk 1 0 0x53)
(br 105
(pk 1 0 0x79)
(br 100
(pk 3 5 0x23f5b7354158ef3)
(br 87
(pk 2 1 0x4e21)
(br 175
(pk 1 0 0x5b)
(br 165
(pk 2 2 0x654917)
(br 197
(pk 1 0 0x6f)
(br 95
(br 99
(pk 0 0 0x0)
(br 109
(pk 1 0 0x71)
(br 85
(pk 5 12 0x16c28d62d9eeab30df76cd4427bbb88ee4d01)
(pk 5 10 0x625d86171dde19bb9b5dccdbc82e2de6c323b935ad0a3ef270b6a2e2fb39))))
(pk 5 20 0x9ce485d131bbce9619b5add163b80bff05f6b270d56ff30382e145bc724aeff6a22b))))))))))
(br 125
(br 175
(pk 2 1 0xa627)
(br 89
(pk 5 16 0x3e6829e48aa789f17714a5ae3c89c3ae36b05d94dda51bb8e27cdca38f15975)
(br 95
(br 143
(pk 3 3 0x3eeb733e5b)
(br 181
(pk 1 0 0x11f)
(br 71
(pk 2 2 0x1476e27)
(br 199
(pk 3 3 0x1fd459efc245)
(br 220
(pk 3 4 0xea8d642e07)
(br 63
(pk 5 13 0x458e9863a8b119084f2693ec7774cffeb83bc5ea45)
(br 239
(pk 3 4 0x2299f5b4d68b)
(br 250
(pk 5 10 0x17dea2d730adbba457a96e57fbc84285b2269184b4ef7ab354727ca76b)
(br 196
(pk 4 8 0x2d2e16ce21ff7de9de8f9154af5)
(pk 5 11 0xafb3b340e535790fde9def53de7bd456ce31f23e2145))))))))))
(pk 5 12 0xf21d2b37dd7b8eeb775b7bd7d1ac829753d2b71ddd68b8ad8e8f))))
(br 133
(br 181
(pk 5 15 0x1c5d69734d60a7a4436880a2d94433476dfd1d89d3223)
(br 143
(pk 5 11 0xc7a163875b66a8bcc5650ce20262074d2bcaa27)
(br 171
(pk 3 5 0x8d59b124ebdb699)
(br 199
(pk 2 1 0x86a3)
(br 85
(pk 4 8 0x14f052e661dfd5bacb1d6b)
(br 90
(pk 4 7 0x1f5c98804ed04296faec245)
(br 136
(pk 5 13 0x7454288e4bee5c8ecacc44c789c53eb23a8acf6c1f)
(br 217
(pk 5 16 0x6e40e9366972a949609b5c7561414cbeef0d5ea5)
(br 160
(pk 5 9 0xdb65211faa94171334c4835e25965730ed4c9f)
(pk 5 8 0x761648868cc4e2acc210f81f07e85d703e0a751c68d73))))))))))
(br 123
(br 171
(pk 2 2 0x2950c77)
(br 181
(pk 5 17 0x59d5ef3adc7bbc34d62f22934486b2fe88cf2579d56b05)
(br 143
(pk 5 18 0xc7625de69de62f537972ce9aa5349594320fe92bcea31f1899ad10e97)
(br 213
(pk 4 7 0x147e60b8e85dadb5b1cca767bc9c17a5)
(br 188
(pk 4 12 0x2fc0e3b52b66c2a3a2de190ca60283)
(br 115
(br 61
(pk 2 1 0x7165)
(br 160
(pk 4 8 0xa3f30e426e2bf5773ca8e99)
(pk 5 11 0x18971cf9e0c07af59cc7ca2b5e43bbb8260279b1a09c64f1bb771383f7fac4ba187313)))
(br 185
(br 191
(pk 3 6 0x6abe67952ace0771)
(br 217
(pk 2 2 0x14b5eb7)
(br 80
(pk 4 8 0x16d689b2aa93139a22207)
(pk 5 13 0x127f76b2df34b584ca692bb89d4a13c3b09ee292099d532f338b3a2717))))
(pk 2 1 0x276b))))))))
(br 85
(pk 0 0 0x0)
(br 239
(pk 0 0 0x0)
(br 181
(pk 0 0 0x0)
(br 188
(pk 0 0 0x0)
(br 105
(pk 5 15 0x3446ea141f35ed6531bbcf8912e3ad38fdb6d423a5ae4bb752583f6ee5b913eda552f5)
(br 81
(pk 0 0 0x0)
(br 115
(br 114
(pk 4 6 0x2bcb5b74897f35dd25042846d1)
(br 101
(pk 2 1 0x3fb89707)
(br 63
(pk 3 3 0x19532bbbad)
(br 100
(pk 0 0 0x0)
(br 143
(pk 1 0 0xc7)
(br 216
(pk 3 5 0xe3e6ca99109e9)
(br 52
(pk 3 5 0x16b0562a48ea99)
(br 202
(pk 4 5 0x432409e7c4a3829debf)
(pk 5 8 0x12492042d197fc27b880a7238ebd1884e3774a63cfba3c7f302dcc425ff7150e5)))))))))
(pk 0 0 0x0)))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunk1 : ClosedState 279 (0x80040008032000140010000000000000000000000000000, 0x200802249789e04200000000000000000000000000000) :=
(br 115
(br 195
(pk 4 9 0xa36bbe971458d131c6cd8bd7aa1)
(br 74
(br 171
(pk 2 1 0x17b1)
(br 54
(pk 3 3 0xcac54963)
(br 110
(pk 3 3 0x6b93692c5)
(br 64
(pk 2 1 0xbae3)
(br 87
(pk 5 10 0xba3ce276bf17a4b310e73679c1248e6715ee3)
(br 90
(pk 2 2 0x1c9bfefb)
(pk 5 14 0xa38add59717d98aef95dd1c8b3e571ce851c5f302312fbaafcfbcee31e457245fe317)))))))
(br 146
(br 72
(pk 3 6 0x6bee59b711ede63b)
(br 197
(pk 1 0 0xdd)
(br 41
(pk 4 10 0x1ef63aac2e02f37fe7a5c44396751)
(pk 5 15 0x3ffcdd721d24b3b17d9ae6b49bcae2fa4d15599bc735d7b04ce86ee764b6cc42ef2f3))))
(br 54
(pk 4 10 0xf2ab1e4add579bff15374a2c6c5)
(br 63
(pk 5 10 0x38963a58cec39b221daceeaf64276618e4b6bd1d71c11c76232e5e43a1)
(br 99
(pk 4 7 0xe9d70b8e58e0a4793a875c5)
(br 52
(pk 5 12 0xe367723a48a09e59ccb36b62af47514428e5dcd7f9b1b8e367db)
(br 114
(pk 2 1 0x6365)
(pk 5 12 0xea85faecdbff0c8f63711838f6633b31ee59b09e63f33ccdc17ca2bef339856e943175c5)))))))))
(br 155
(pk 5 13 0x1ef6d99a25ff1c31c914926e504ce8f2ff2d8f7afb8edc58d9b)
(br 125
(br 201
(pk 0 0 0x0)
(br 110
(pk 0 0 0x0)
(br 45
(pk 0 0 0x0)
(br 85
(pk 2 1 0xe8b73)
(br 195
(pk 0 0 0x0)
(br 95
(br 261
(pk 5 14 0x33f2b59d4b8ecd6baaacd1b2c838a51f5443b5bde0fb73)
(br 213
(br 59
(pk 2 1 0x717)
(br 185
(pk 2 1 0x6151)
(br 118
(pk 2 2 0xbb1c1f)
(pk 5 13 0x19fa8b1c1f16544c325c9e7af9925ebaf4a36888bdd2f4a2fa63ab47a4adbb8a37b))))
(pk 5 12 0xfb8968ad98bd84eec10bfa2344a3c1615cce7147c56d645dd1545ef)))
(pk 0 0 0x0)))))))
(br 123
(br 105
(pk 1 0 0x31)
(br 89
(br 165
(pk 0 0 0x0)
(br 114
(pk 1 0 0x167)
(pk 5 11 0x2ef2454b951bd47642de2dab305f3f0ae3e5dcf2f5ce67aace83158a81d4bf7fc176545)))
(br 113
(pk 4 6 0x49172e6828f96b7971)
(br 213
(pk 4 10 0xfbdfa628ab58ea696f7a8476c7)
(br 227
(pk 4 8 0x653937872c71730d1311b6619)
(br 71
(pk 1 0 0x197)
(br 185
(br 191
(pk 1 0 0x7)
(br 66
(pk 4 7 0x167590390f28a99f9d8ceb123)
(pk 5 11 0x114b11da261ff328f2c4e72e559877c463258734208b1826f15)))
(pk 2 1 0x3139))))))))
(br 114
(pk 1 0 0x14f)
(br 91
(br 197
(pk 0 0 0x0)
(br 175
(pk 1 0 0x19d)
(br 106
(pk 1 0 0xa1)
(pk 5 15 0x496a78096ea7a4015b51bff12d563716dbc5bca93c5b210ceca820a57b53f6d8cca2ea1))))
(br 197
(pk 1 0 0x17b)
(br 179
(pk 4 10 0x2ce12cb996dfda783e3dc2e33be9)
(br 83
(pk 5 14 0x1dd62073451f3371b6c1f55c90b8cec4b8f77d263a1)
(br 94
(pk 4 7 0x615ed8b5c8a423396d4f)
(br 165
(pk 3 2 0x31a7989707)
(br 133
(pk 5 18 0x1b64183b298808f28a1141c8473852cd10f169ebf1d51f1555c9379271967a1)
(br 193
(pk 5 12 0x3a25b47d138f21a77afcc7a78e51f922db5ac2197f41f)
(br 81
(pk 2 1 0x3c95b)
(br 158
(pk 5 14 0xd7efd72d8651f1cb6cdb33a262d9d584b9b72c563)
(br 105
(pk 4 8 0x89d0afc7b2dd59a5ccdea3)
(br 201
(pk 2 1 0xad7b)
(br 45
(pk 0 0 0x0)
(br 136
(pk 4 9 0x63a486b28d275cba8291b8ab6c75)
(br 227
(pk 2 1 0x37221)
(br 67
(pk 2 1 0x49db)
(br 99
(pk 5 11 0x6d99cf2cb21a3c50ded1b1c13d7b312b344df72f76f5c530fa3e39)
(pk 4 11 0x47b16e684728f85f9fb35e6076745ff5b)))))))))))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunk2 : ClosedState 279 (0x80000008032000140010000000000000000000000000000, 0x240802249789e04200000000000000000000000000000) :=
(br 176
(br 146
(br 179
(pk 2 1 0x36d9d)
(br 197
(pk 2 1 0x1f61d)
(br 156
(pk 3 3 0xdeffcb651)
(br 183
(pk 2 1 0x9c55)
(br 158
(pk 2 2 0x32e6d9d)
(pk 5 13 0x3722ea16d96dbce95fa2d954231d228d2d442367589b9bf19d28915062de2b2c8c357f9b))))))
(br 158
(br 101
(pk 0 0 0x0)
(pk 5 11 0x432d8b6638e997363b89d32468f62d3db779e90968f9ad24ee51e9f98aa323c6b3b9f94fcb))
(br 179
(pk 4 9 0x14f27e1d21b6cde225b63987)
(br 118
(pk 2 1 0xca6f)
(br 156
(pk 3 3 0x3796d3251)
(br 216
(pk 5 14 0x18afa4fc7dc51eceef7fee910bd4d559ccad5fb3a5b)
(br 116
(pk 1 0 0x17)
(br 182
(br 123
(pk 4 9 0x1c6b59c8df261d9d1d5e611a182f6b)
(pk 5 8 0x17b0dbdb799dbd08e7e65b591493de75edef0d5fe6c931d))
(pk 5 15 0x7488cee79f5ef3663896433109c86d6621909ea341c457e6f1d56b)))))))))
(br 194
(pk 2 1 0x1f53)
(br 165
(pk 2 1 0x33b1)
(br 158
(pk 5 19 0x41bea3d16bf659e4672b59d0969def549a8ef953c863b9dddb)
(br 161
(pk 5 15 0x1271cb6190e9e6a262028fb2deacd8ee454153)
(br 114
(pk 2 1 0x5141)
(br 74
(pk 5 13 0x114355a6467dc8460afdea0f94425b3a50cef)
(br 160
(pk 4 8 0x1048506a633bfaf51557e3b)
(br 182
(br 179
(pk 3 3 0x786eb4d2bf)
(br 81
(pk 0 0 0x0)
(br 197
(pk 2 2 0x16c3a51)
(br 125
(pk 1 0 0x24f)
(br 133
(pk 2 2 0x43c771)
(br 118
(pk 3 3 0xbd09f4b9)
(br 121
(pk 2 1 0xa1d7)
(br 143
(pk 1 0 0x8f)
(br 181
(pk 2 1 0x329ad)
(br 195
(pk 3 5 0xfb4180c90e86b)
(br 85
(pk 1 0 0x51)
(br 228
(pk 1 0 0xa1)
(br 217
(pk 5 16 0x5d4735442794ef5f9b33ec91501339459d30e8f1163)
(pk 5 14 0xbd99ca20872d0dec7530e7d3128b1d8dba8f23cdd22f3))))))))))))))
(pk 5 22 0x145ae2149e2ac64555b2c05261ad1f47987626f7aa0942c728b2e8ece905f477))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunk3 : ClosedState 279 (0x4000008032000140010000000000000000000000000000, 0x80200802249789e04200000000000000000000000000000) :=
(br 146
(br 160
(pk 5 14 0x5f36a2696c6921adcb5df66e4741d3b3d76f34b9)
(br 115
(pk 5 11 0xf35095986a0ca1b3aac7d0a93068ee0816fc9deb381)
(br 125
(pk 4 8 0xfa2ea20b8579d521a822ad7)
(br 171
(pk 4 6 0xa20afb653c8fb4a5b)
(br 179
(pk 0 0 0x0)
(br 43
(pk 3 6 0x335065c98be454c3)
(pk 5 10 0x313bde9f4bd7a5c47d271d956a2bdab0d1549b1bc31dbcbe45117)))))))
(br 106
(br 85
(pk 5 13 0x57bcccd5114428685ddd71137ecca768263947360f862a37b)
(br 41
(br 175
(pk 1 0 0xfb)
(br 217
(pk 5 16 0x16f724e69de5b798bc4d6888c75058df2af139c7ad0154505f59b)
(br 228
(pk 5 8 0x5b716e75c7572e2cd510e8528b19d9afd69d682c100a0df59b)
(br 57
(pk 0 0 0x0)
(br 163
(pk 3 2 0x2e604685)
(br 161
(pk 2 1 0x43af)
(br 160
(pk 2 1 0xbd3b1d)
(br 199
(pk 1 0 0x1d)
(pk 5 16 0x277811a1446eeb1ace4502a885cde388ea09bcb983ab75ecd8ee490eed8a2c766fad)))))))))
(br 125
(pk 4 7 0x5b7a7aa820fb1dd6bcc511d)
(br 52
(br 110
(pk 2 2 0x66a0d29)
(br 48
(pk 2 2 0xba52555)
(br 69
(br 195
(pk 3 3 0x1a324defb)
(br 50
(pk 1 0 0x1b9)
(br 217
(pk 4 6 0x1dd0a170a2f4a48ca5de41f)
(pk 5 13 0xa170732b08c7e90d290a5c2f75e5b6eaa0574af64ef65119dc119ddbc510ef1))))
(pk 4 8 0x159479dcf1754aaa8ef1363c83e75))))
(br 175
(pk 2 2 0x2f62f63)
(br 81
(pk 1 0 0xbd)
(pk 5 13 0xfb4d0b8ef9f7ddc5044dc9052237a835b785b1afcc558775ef449d7eb45b2d6145bfb3b)))))))
(br 90
(br 171
(pk 4 11 0x3ba3dc297b0fbe47b75a5e5ec16288d9651)
(br 179
(pk 4 11 0x28e9d85c045ce77bc37a9bd163bbe41f)
(br 143
(pk 1 0 0x51)
(br 161
(pk 1 0 0x1dd)
(br 85
(pk 2 1 0x6349)
(br 118
(pk 1 0 0x49)
(br 199
(pk 4 7 0x1ef3b6be6808bc1f1ec77)
(br 175
(pk 2 2 0x859b63)
(pk 5 11 0xb6a2834920c6b635eddd308aae4098bcc515d4b9b358cd266c236e67617017d1d)))))))))
(br 82
(br 118
(pk 3 3 0x5c8ed679)
(br 195
(pk 5 18 0xba094b06390d63b47c0456689140e27155596d9b5ebad)
(br 171
(pk 4 12 0xdf2447dd7d85c559472db5e944aba5)
(br 175
(pk 3 2 0x3bbc48fc9)
(br 179
(pk 3 4 0xeb4a2cdad6a5)
(br 181
(pk 3 3 0x1dd6ea3e83)
(pk 5 12 0x19736bd5ecc5aefb1f46247f36462e6b8a2b7c4ba9c76c8335f37d68af93dd)))))))
(br 66
(br 118
(pk 4 9 0x623b11736f389b0b8abad59d6b)
(br 175
(pk 2 1 0x7727)
(br 88
(pk 2 2 0x3348bc3)
(br 195
(pk 5 13 0x20d26bd8bc77af05509f44e025edacd69dda5)
(br 202
(br 109
(pk 4 5 0x1044ea1051456c0b9b)
(br 125
(pk 4 6 0x65d766a0f147b1bbad)
(br 181
(pk 2 1 0xbdd)
(br 99
(pk 4 6 0x8214c4636b47c8a51)
(pk 5 9 0xc563628edec59e0ed8768a62acf7a22f748fb783aeeb1c3bc01e27b)))))
(pk 5 7 0x74b38503a160d9dcec193b6d5e4534e690677))))))
(pk 0 0 0x0))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunk4 : ClosedState 279 (0x8032000140010000000000000000000000000000, 0x84200802249789e04200000000000000000000000000000) :=
(br 115
(br 174
(br 110
(pk 3 4 0x20e5f3fb15c25b)
(br 105
(pk 4 13 0x79fb820990c543446cb905f5165cd6b11)
(br 84
(br 91
(pk 0 0 0x0)
(br 41
(pk 0 0 0x0)
(br 185
(pk 1 0 0xe9)
(br 31
(pk 0 0 0x0)
(pk 5 19 0x209f405f4acb1c3252fe6b3907dd085e6c7614dca638b99b2b186f4aee390d5f8e963f1)))))
(br 114
(pk 5 15 0x30e0afcbabecc4b651aaa9ceffc2e2b0d3a4cdb75dd)
(br 94
(pk 4 9 0x59d1663dade65b5fabc74c78ac67)
(br 64
(pk 1 0 0x1)
(br 54
(pk 1 0 0xd7)
(br 195
(pk 2 2 0x1f6faaf)
(pk 5 15 0xc328947098f4461f55a335de9712731afe6ba987725b31fec51bf1515672ca514d)))))))))
(br 161
(pk 1 0 0x3e9)
(br 146
(pk 4 6 0x3e9b5c101419aaa3829)
(br 90
(pk 4 9 0xfae7fa5b99aabf410151cc56b)
(br 114
(pk 2 1 0x16b3a91)
(br 58
(pk 2 1 0x11ed1)
(pk 5 11 0xbf62e699b070a3dfd1e566ca25af1ba4bf1a11fd23a716bc41d795e86c48f689f495)))))))
(br 123
(br 158
(pk 5 15 0x1f6793e9ce33af6c6a5617cbd505f482864c3)
(br 143
(pk 5 15 0x2febd059d637d2112339c2303bd4d530d0ccd62bcf4752eb23a8658ef9)
(br 67
(pk 3 4 0xcdce8521a0c77)
(br 165
(pk 3 2 0x194566727)
(br 161
(pk 0 0 0x0)
(br 80
(pk 3 2 0x2244775b)
(br 220
(pk 3 3 0xce8b8c307cd)
(br 199
(pk 4 7 0x8a6bc672de75068f3df5e43cd)
(br 227
(pk 2 1 0x715b)
(br 211
(pk 1 0 0xcd)
(br 247
(pk 2 1 0xc7fb)
(pk 5 15 0xcfc559d21fd855b79f65629945cab6f10e05a5c55e6a55b3eac8217dcdd78b667))))))))))))
(br 91
(pk 2 1 0x63e5)
(br 203
(pk 0 0 0x0)
(br 185
(pk 4 13 0x15e7d2e6d779c141f378e5f2bf7986af7)
(br 195
(pk 2 1 0xbdd9b)
(br 155
(pk 3 5 0x1fc7051dd97bacb)
(br 89
(pk 1 0 0x1)
(br 213
(pk 1 0 0x61)
(br 71
(pk 4 7 0x345cf4f1126ad795c57b)
(br 105
(pk 2 1 0x13bad)
(br 133
(pk 2 2 0x2752bad)
(br 113
(pk 2 2 0x6b9f477)
(br 102
(pk 0 0 0x0)
(br 125
(br 201
(pk 0 0 0x0)
(pk 5 11 0x4189ccd29fea62faa3919a445647741d783bf47ad10ed794273ea0bad19d47f0ca78ee1f))
(pk 0 0 0x0))))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunk5 : ClosedState 279 (0x200008032000140000040000000000000000000000000, 0x802249789e04210000000000000000000000000000) :=
(br 118
(pk 0 0 0x0)
(br 87
(pk 5 17 0x79a571798ed858d9542275b96cba93467415eefb)
(br 116
(pk 5 14 0x2d885b95d93ec76b344fe33b6914dae96dbad)
(br 69
(pk 4 11 0xd382808856b0bbad51cbec22765)
(br 90
(pk 5 13 0x1d6bca889c8aa7aed465ac5db65adf63b07d3bd9a45633762b28cef3)
(br 120
(pk 4 7 0x3af5bc44e5b79af77dd6b)
(br 41
(br 146
(pk 0 0 0x0)
(br 89
(pk 0 0 0x0)
(br 82
(pk 1 0 0x49)
(br 105
(pk 2 1 0x1d6c151)
(pk 5 19 0x6d9863b611dc8a82bdc425b13a854f10eab0bbaa9bafb8513a972c5413fbff4963d915f7fb)))))
(br 181
(pk 4 9 0x28ce2feed2295633753c2e6cf3467)
(br 95
(pk 4 6 0x1ffa3d44c2b7c4674962f)
(br 123
(br 143
(pk 3 3 0x38c7fd85)
(br 73
(pk 3 5 0x15fb63508ce17)
(br 89
(br 160
(pk 5 10 0x19d2653daa36345bcec2865f29b697292a5cf2275b)
(pk 4 11 0x1ff79d1f5599a4e2dd09c45e9466a310eb7))
(br 109
(br 179
(pk 2 2 0xe3f6a1)
(pk 5 12 0xf3b4ceab3d2509d2c3f7518f3c57e85c173b1b42c782eda3ddd16696df6c36b))
(pk 4 5 0x636d7dc8f3919c1779)))))
(br 133
(br 171
(pk 1 0 0x7f)
(br 199
(pk 0 0 0x0)
(br 175
(pk 0 0 0x0)
(br 105
(pk 2 1 0x3ba5)
(pk 5 10 0xff246db769e5f7872461fbda711700f9e94e3d68c8dc2ec261a3bc43aa747c7fc798f)))))
(pk 0 0 0x0))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunk6 : ClosedState 279 (0x4000008032000140800040000000000000000000000000, 0x200802249789e04210000000000000000000000000000) :=
(br 166
(br 118
(pk 2 1 0x2ec5)
(br 101
(pk 2 1 0x16b6d)
(br 94
(pk 4 7 0x75a4549652d643bfec1f5b39d7b63)
(br 234
(pk 2 1 0x10d6b)
(pk 5 9 0x16b1ff691e76f933bd68ee317684b96b6d5ca96d62a74825dc51e228f6a58779c7ad43)))))
(br 67
(br 178
(pk 3 5 0x5bad65119c1f0d)
(br 82
(pk 4 10 0x339fca5cb07dc47703ef25cbe54bbad)
(br 143
(pk 2 1 0x1e979cb)
(br 94
(pk 4 12 0x452b56b559d2cd43bc25f97128730ece6cb)
(br 175
(pk 2 1 0x156b7)
(br 161
(pk 0 0 0x0)
(br 206
(pk 5 10 0x2d77afe3d2f2219569cce99cb59185388ef9a65cb)
(pk 4 11 0x3fe58552b5ccbbf4859a5f7daac77))))))))
(br 100
(br 118
(pk 1 0 0xe9)
(br 175
(pk 3 3 0x1dcce6de22b)
(br 161
(pk 2 2 0x33ed49)
(br 178
(pk 1 0 0x77)
(br 105
(pk 2 1 0xeb467)
(br 83
(pk 4 12 0x1954a73bff2515934877c96053a9e5f6bbbad)
(br 143
(pk 2 1 0x92d7)
(br 176
(pk 2 2 0xacec67)
(pk 5 17 0xf3ae6b99cb9478cc25210e6ad8a4960ff99fee2b2fceca22ed6fec33e50f4a34a2f8b85)))))))))
(br 91
(pk 0 0 0x0)
(br 143
(pk 4 6 0x710ff95c7a485c9f6d)
(br 80
(pk 0 0 0x0)
(br 34
(br 118
(pk 2 1 0x237fdb)
(br 98
(pk 2 1 0x65d7)
(pk 5 14 0x5eccead9ae14471ecaffc864faecab172531a97e417477ed2a711b2de94a7dd571eb9)))
(pk 5 9 0x5ac84ce2e4365875294283eb6bd295fcf9dadb))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunk7 : ClosedState 279 (0x4000008032000140000040000000000000000000000000, 0x200802249789e04a10000000000000000000000000000) :=
(br 175
(br 185
(pk 0 0 0x0)
(br 91
(pk 0 0 0x0)
(br 110
(pk 4 8 0xaa3e793faadaec6daa5)
(br 105
(pk 3 5 0x49888ac32da17)
(br 83
(pk 4 12 0x5f49d0bba15ed13b6ceee9c76dcc554a19)
(br 69
(pk 5 12 0x11ecb1ddd10bdec7719d97244e8f91fe6dcc761915)
(pk 5 17 0x6d82e2e5d1155a8e93529f2256e48cf3255e32e3f744e19f6dec54529d57b8f29773)))))))
(br 123
(br 109
(br 146
(pk 4 9 0x79d47a17ced3e808281542b62e9199b6b)
(pk 5 13 0x2d6096d671f3172e4761ac8f797cba6ef6b3444760282af7558a860bbe9c4fa4e05a1))
(br 178
(pk 1 0 0x19)
(br 146
(pk 5 11 0x6392d0e69f49c17d0e7490d9d5ac752e5f37b)
(br 110
(pk 3 4 0xc71daa77105)
(br 160
(pk 5 14 0x2b087fd7cd661ad8e2a63f98bb1576a9d0432af)
(br 100
(pk 3 6 0xbb438d2595e617)
(br 91
(pk 0 0 0x0)
(br 166
(pk 4 7 0x8f7cbcc4d9ddd6b3abd)
(br 67
(pk 0 0 0x0)
(br 89
(pk 2 1 0x16e17)
(pk 5 13 0x5c562e3fe65eb57a014d1391f5b05e09e46cc2895f43b13e294b91e3ff24395ecf275)))))))))))
(br 133
(br 161
(pk 4 10 0x3baf6d72f756171522e951ef389c93a7)
(br 120
(br 105
(pk 1 0 0xa1)
(br 199
(pk 0 0 0x0)
(br 160
(pk 0 0 0x0)
(br 109
(pk 1 0 0x71)
(br 166
(pk 1 0 0x71)
(pk 5 16 0x39f24b88f57263896d71105217618f052c21ba87fca1d1de5d3f935ae17113ad5f5ec297bbb))))))
(br 143
(pk 3 4 0xa4d0493b6af)
(br 199
(pk 0 0 0x0)
(br 105
(pk 2 1 0x8fa1a5)
(br 95
(pk 3 3 0x5ba4b5cbded)
(br 87
(pk 4 11 0x5ae493e50e387fc9aaf2963cd54767f61)
(br 90
(pk 2 1 0xfe5f)
(br 94
(pk 3 4 0x548f4f36ba5)
(br 106
(pk 1 0 0xfb)
(br 73
(pk 4 6 0xd67b7f59cbef3ec23b)
(pk 5 8 0x6b43588afedbbdb6a9ca3aed9a25b59aa83b4e3434a3b38ad66d855f))))))))))))
(br 83
(br 91
(pk 0 0 0x0)
(br 100
(pk 0 0 0x0)
(br 67
(pk 0 0 0x0)
(br 77
(pk 0 0 0x0)
(br 110
(pk 0 0 0x0)
(pk 5 13 0x31d4acadb5bb19dd6b159e58e931e49159a3965b3667605ef64e528944ec7a72297bf3))))))
(br 121
(br 143
(br 166
(pk 1 0 0xcb)
(br 91
(pk 4 7 0xab371dc9f4997cbaa1)
(br 105
(pk 4 7 0x2dc4e9335a5d416d15)
(br 69
(pk 2 2 0x166bacb)
(br 64
(pk 4 12 0x19d21856ba84774988a0db89cfaf3829)
(br 54
(pk 1 0 0x11f)
(br 163
(pk 2 1 0x32d9d)
(br 84
(pk 3 3 0x32bcd9ad7)
(br 95
(pk 3 3 0x5df2c6e151ff)
(br 48
(pk 1 0 0x24f)
(br 178
(pk 2 1 0x3559d)
(br 199
(pk 1 0 0x1b9)
(br 187
(pk 5 22 0xcb39def0ab386a2cbebbafce76e4d39d17c0aa5ff8bd4293174ee2ec7ccdf91141)
(pk 3 4 0x176848205528b))))))))))))))
(br 99
(br 118
(pk 5 12 0x1d504b9b35e6c5478fea141b73cf829c755b287de93cdbf924faf)
(br 166
(pk 3 2 0xdb6b2d77b)
(br 113
(pk 5 9 0x1585508478e2b1ff1b497cc2b4d36ed611bd279)
(br 171
(pk 3 3 0x2ddb432c7)
(br 120
(pk 3 4 0x15e65ccfef9)
(br 178
(pk 2 1 0xa5cd)
(br 161
(pk 1 0 0x8f)
(br 67
(pk 1 0 0x21)
(pk 5 15 0xf35dcd293cf31e79b2ebaec0a773cdf71a47c58060aa48f08f6c677d35d7323d07c3)))))))))
(br 79
(pk 5 18 0x16db65cd279eaeebf1ddf2396d0d5499742654532e33749ad7)
(br 118
(pk 2 1 0x41a1)
(br 106
(pk 2 1 0x23f6b)
(br 199
(pk 2 1 0x19ac7)
(br 61
(pk 1 0 0x24f)
(br 166
(pk 2 2 0x528f6ab)
(br 109
(pk 3 3 0x6bdad5639)
(pk 5 15 0xf317fef19f5d12e63d27d7b17ed9b63efdeb9e43ffdd08d7fb354d6a0aa5f3b5a7))))))))))
(br 113
(br 88
(pk 3 4 0x57829f5f25ac6717)
(br 89
(pk 5 12 0x17a1cb69c7b47c764e66593e3dbc89dae377fea5)
(br 85
(pk 2 1 0x6e8ffc1)
(br 178
(pk 3 6 0x214f6b19d8e68c9)
(br 87
(pk 4 5 0x19c56679257a7d8e27)
(br 197
(pk 2 2 0x3a22117)
(br 199
(pk 2 1 0x1e5f7)
(br 80
(pk 2 1 0x49e8f)
(pk 5 13 0xe8f545c7b7bd77ef24750e67a4922eeae58cc9256a5174f95cd6f8affccb47a4f3d)))))))))
(pk 0 0 0x0)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunk8 : ClosedState 279 (0x8032000142000040000000000000000000000000, 0x4200802249789e04210000000000000000000000000000) :=
(br 146
(br 179
(pk 1 0 0x19)
(br 118
(pk 2 2 0x13bcfa79)
(br 120
(pk 1 0 0xdb)
(br 176
(pk 2 1 0x1764fef)
(br 163
(pk 2 2 0x12b44eef)
(br 160
(pk 0 0 0x0)
(pk 5 16 0x4e8cbcf6b5ce70f70a8f893db94fa5e455f65ef08befea89949d3b81a9dbdc222ab627)))))))
(br 118
(br 198
(pk 4 8 0x1256d6b7d22754af77c86b)
(br 171
(pk 2 2 0x3ad6163)
(br 181
(pk 4 9 0x650a6e6b608ecf4f2e6f0c439de6ddac4ef9)
(br 199
(pk 2 1 0x31fad)
(br 161
(pk 1 0 0x43)
(br 183
(pk 2 2 0x5255f)
(br 155
(pk 2 2 0x3f93acd)
(br 119
(pk 2 1 0x2fbad)
(br 160
(pk 1 0 0x49)
(br 100
(pk 3 2 0x5b0a75ae9)
(br 176
(pk 5 7 0x1076efcd221695f86977ad02bcd6d8c238ef)
(pk 5 8 0x12d3dd69e6b682790b255a46fa4359f45cee61aa919))))))))))))
(br 160
(br 155
(pk 4 7 0x66a08bc05265f69d47)
(br 185
(pk 4 9 0x436d639fd04771151d26cd)
(br 213
(pk 4 8 0xdc9edb42ba2bf4db8e2f54be9)
(br 163
(pk 2 1 0x953a75)
(br 48
(pk 5 18 0x6e22a388ce7da4eb147b51b7212cb9b4e12e686b5485f262e7c3)
(pk 5 12 0x89288614e92e4f21d4a2fa709271c79f0cdba906608fb0be61d46e4e95))))))
(br 119
(br 161
(pk 0 0 0x0)
(br 200
(pk 0 0 0x0)
(br 203
(pk 0 0 0x0)
(pk 5 13 0x16c87432a4a69647ae57b2285648524bc8677b886fe059de056da779737867f3cbad0df5))))
(br 165
(pk 3 6 0x92c753c4e9de9311)
(br 95
(pk 5 10 0x3f484cd3b809a50421fde6e7185d5f7398ab68f)
(br 90
(br 98
(pk 4 5 0x37d7dbf6bb79a485)
(br 91
(pk 2 1 0x52e37)
(br 155
(pk 1 0 0x5f)
(br 110
(pk 4 12 0x15b96286b3ebc34ef39d5268aed9aa1)
(br 67
(pk 1 0 0x5f)
(br 199
(pk 2 1 0x176a1)
(pk 5 13 0x41bdc96ddec75518a8e48c8ac6fe9e48f669f47b518f7ad10c15f2a1f32ed84b7a7)))))))
(br 184
(pk 2 2 0x30b5cd1)
(br 120
(pk 4 12 0x11e425ff78656a85279a4b97c8dcfe93)
(br 98
(pk 4 12 0x36d7b85109a527bd55282f966a847b)
(br 178
(pk 4 11 0x16f5cbedcaf7491aa35f2056e7faf0d26cd)
(br 161
(pk 0 0 0x0)
(br 158
(pk 3 6 0x2a147b0ff9ad925f)
(br 156
(pk 0 0 0x0)
(br 200
(pk 1 0 0x5ff)
(br 91
(pk 2 1 0xd7a3)
(br 155
(pk 0 0 0x0)
(br 179
(pk 1 0 0x5)
(br 203
(pk 0 0 0x0)
(br 110
(pk 1 0 0x43)
(pk 5 20 0x8619139a43412e4fd1df9a3db14d5156e42392a3bc33c972569d6b3455b92b5e1ace5ce1)))))))))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunk9 : ClosedState 279 (0x8032000140000040000000000000000000000000, 0x4200802249789e06210000000000000000000000000000) :=
(br 133
(br 116
(pk 1 0 0x77)
(br 161
(pk 4 10 0x17e77bdb5c2ecff8a83e5ff22b4e8f)
(br 105
(pk 4 8 0xe2bdc8aa16e46ebb1eca3fb)
(br 91
(pk 1 0 0x7f)
(br 143
(pk 1 0 0x71)
(br 113
(pk 5 16 0x19a7ffc4eea9412182886482938b9c4389d1e8f9b993f946b856d9863d41713754275)
(pk 4 12 0x1a7bdd9a777a9ed75585ce70a5f63c965)))))))
(br 136
(pk 0 0 0x0)
(br 110
(pk 3 3 0x74fda4ed)
(br 143
(pk 5 23 0x1aeb62bc4ba15f69ded386552934113ac671db9aa3be48a8fa85322736e536e3b72f3)
(br 91
(br 105
(pk 0 0 0x0)
(br 175
(pk 0 0 0x0)
(pk 5 20 0xbb95338eef0db4eabf4ba9721f4ea5b8f05c64cd9910a74fe2ff987251e282c747d42db)))
(br 123
(br 119
(pk 4 10 0x194462eb58ffbff389531d59e4323a84dc9)
(br 67
(pk 2 2 0xb8cea1)
(br 89
(br 202
(pk 0 0 0x0)
(br 62
(pk 0 0 0x0)
(br 66
(pk 2 1 0x18f7b)
(pk 5 16 0xf215f4b19a22702ed0a4245529351c7763417c9a2db29c5dab02f105cf5ff96b5b))))
(br 99
(pk 3 3 0x93bd8731e79)
(br 88
(pk 4 8 0x289c7b3cecc54b6ffc67)
(br 80
(pk 2 1 0x4795)
(br 62
(pk 0 0 0x0)
(br 100
(pk 2 1 0x4ce3)
(br 85
(pk 4 9 0x339992a08ba4f1cbff2e4b61dd6b99)
(br 185
(pk 1 0 0x8f)
(br 82
(pk 3 5 0x1f28f344674cbff)
(pk 5 13 0x9dd5416390e1de3173d22131c4db168421e642536cc9327682717a41ffc5caffc7b))))))))))))
(br 85
(pk 5 16 0xeb7b97e1556db13bcdf20fb2c27fa58c7ae2a97fe7d)
(br 100
(br 213
(pk 0 0 0x0)
(br 118
(pk 0 0 0x0)
(br 94
(pk 4 7 0xe324292530c56f96cc375)
(pk 5 18 0x68bea4af76aa8f767eab250877eb6c2ca14d2cd7d20fbe41f4ea877eb9e41f7d2fbf1))))
(br 199
(pk 4 5 0x1d1c7d7658fa2e1aab)
(br 120
(pk 5 15 0x424e9e432c67f6b814e49f2197bada848396f319cd1)
(br 116
(pk 4 9 0x66af796c74ef1e1afa8f6b3c96c33daf3)
(br 99
(br 89
(pk 0 0 0x0)
(br 88
(pk 2 1 0x18f7b)
(br 60
(pk 4 13 0x2f6f0d6b414988b34f2a16d6ba4f5ee39)
(pk 5 15 0x17b9a2cd7c9b6f6433fb5cb63e45c8d1e55563a840be28ff9967f2b))))
(br 106
(br 89
(pk 2 1 0x196a1)
(br 90
(pk 1 0 0xd)
(br 118
(pk 2 1 0x2f6db)
(br 203
(pk 0 0 0x0)
(pk 5 13 0x9b3a85c95f29d636e4baa13c893e85f4b696cf24563ca1d76c27543943badd5b5f774429)))))
(br 185
(pk 3 3 0xfaa5d56d7)
(br 155
(pk 5 17 0x2ecd49b2d7d847661c4467252e5b91d4d75eeac5d82a5cbd87dc4867f)
(br 88
(pk 2 1 0x3fedb)
(br 83
(pk 4 7 0x2776894f2c6db7fef3)
(br 62
(pk 0 0 0x0)
(br 43
(pk 0 0 0x0)
(br 90
(pk 3 3 0x66b5c763d)
(br 178
(pk 3 5 0xdb4eb72825d63)
(br 105
(pk 2 2 0x8b96a1)
(br 87
(pk 3 3 0x1e9f53af3)
(br 101
(pk 5 13 0x13ef91cbff095e42fbcf86dcb15046ed0bccbaba25d)
(pk 5 11 0x1d1274ba92c1421b5e554aee83278647a3917)))))))))))))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunk10 : ClosedState 279 (0x8032000140000000000000000000000000000000, 0x802249789e04210040000000000000000000000000) :=
(br 69
(pk 5 17 0x3ba2a13d7bbfa8fbcd8d9aa1653a58afa415c5ae8f)
(br 146
(pk 1 0 0x19b)
(br 101
(br 181
(pk 1 0 0x59)
(br 87
(pk 0 0 0x0)
(br 81
(pk 0 0 0x0)
(br 175
(pk 0 0 0x0)
(br 106
(pk 0 0 0x0)
(br 115
(br 96
(pk 3 3 0x327992c5)
(br 193
(pk 2 1 0x5bb)
(br 133
(pk 0 0 0x0)
(br 223
(pk 3 6 0x6ebedf489d0662f3)
(br 243
(pk 4 7 0x32d25f6277d262c693)
(pk 5 13 0xd54e96d625d27d6adc197f1cc914b75acb79f41898bfc78b2eefd31f1975))))))
(pk 0 0 0x0)))))))
(br 165
(br 81
(pk 0 0 0x0)
(br 116
(pk 2 1 0x331d)
(br 118
(pk 2 2 0x744fe8f)
(br 89
(pk 4 8 0x459fc2aec551f3758df7)
(br 62
(pk 0 0 0x0)
(br 179
(pk 1 0 0x51)
(br 55
(pk 1 0 0x1d)
(br 85
(pk 0 0 0x0)
(br 65
(pk 0 0 0x0)
(br 95
(pk 3 3 0x518f4959)
(br 143
(pk 4 9 0x2e63af38cc5513dfaa4e5f7)
(pk 5 14 0x458ed4419637e930174584741df0c05631dbb93e637153c5c4227))))))))))))
(br 175
(pk 3 4 0x7becbecf2cb)
(br 115
(br 174
(br 73
(pk 4 10 0x24df9e594f4a3c93f6c6ffc66cb)
(br 105
(pk 5 12 0x1c6dc1ca3832986489998a3767dd5976c45e31da5bb44196e4fed7c7)
(br 96
(pk 3 3 0x515f88741)
(br 217
(br 100
(pk 3 5 0xf31d4619caacf2fb)
(br 70
(pk 1 0 0xd7)
(br 179
(pk 3 3 0x19b218265b)
(pk 5 17 0x2fa8a8fcfbcdb64b29a2ab0720ef25b0e7ed85d51e7b3d771248b97bbec2f797f))))
(br 91
(pk 4 10 0x92bb2eac2bdd0443a3dc58a39)
(br 98
(pk 4 8 0x20e6de6be321cd1b5c42ab)
(br 114
(pk 3 4 0x28f1d56ca17)
(pk 5 15 0x312e7166ef9f0baacba85da8e6c05577e659500c192377887215d9eba3d85d5))))))))
(br 188
(pk 4 8 0xffca65f6e4b6022fed114ef)
(br 171
(pk 4 8 0x3cfa0afd8c82cacbe2af3a53bddd)
(br 91
(pk 2 1 0xf67f)
(br 51
(pk 4 11 0x475ec2feadd765f62b6e6d8e33)
(br 21
(pk 4 6 0x8fcd9457e49e557763)
(br 80
(pk 3 6 0x9dec6f30ba8d8acb)
(br 105
(pk 2 1 0xe251)
(br 106
(pk 3 3 0x79b5d8ecb)
(br 156
(pk 3 3 0x20ccf939b)
(br 89
(pk 3 4 0x22e4aec667f)
(br 95
(pk 2 1 0x24f9f)
(pk 5 11 0x147899a30e496f8a82ff7e4778b8dd2a2ff16ec5f5d8539b1998f773144db08a829cb)))))))))))))
(br 84
(pk 0 0 0x0)
(br 133
(pk 4 13 0x83cdb5cafc6749e51f7ab3455951ee2c7)
(br 87
(pk 0 0 0x0)
(br 83
(pk 0 0 0x0)
(br 80
(pk 5 16 0x1ea4199e436d3a472ab630b1e331d52445e6c751)
(br 136
(pk 0 0 0x0)
(br 98
(pk 1 0 0x17)
(br 118
(pk 2 1 0x1068f)
(br 99
(pk 3 5 0x4efda5444667a577)
(br 116
(pk 3 6 0x79bec4dbaa9deb233)
(br 123
(br 89
(pk 0 0 0x0)
(br 64
(pk 0 0 0x0)
(br 90
(pk 0 0 0x0)
(br 105
(pk 3 3 0x79f410aa1)
(pk 5 15 0x5baf09eb23309e466eaacad4166c438516c2e82fb0cbee13def37477f3e394a44ea1)))))
(pk 0 0 0x0))))))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState 279 (0x8032000140000000000000000000000000000000, 0x802249789e04200000000000000000000000000000) :=
(br 112
(br 177
chunk0
(br 187
(br 174
chunk1
chunk2)
(br 182
chunk3
chunk4)))
(br 102
(br 177
chunk5
(br 182
(br 119
chunk6
chunk7)
(br 121
chunk8
chunk9)))
chunk10))

theorem result : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  · exact close_prescribed hq (not_goal ha) closedAll

end OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 :=
  OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2.result

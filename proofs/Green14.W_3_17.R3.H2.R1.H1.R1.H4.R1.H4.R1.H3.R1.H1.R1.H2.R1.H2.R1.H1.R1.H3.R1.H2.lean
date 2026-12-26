import OMAReductions.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2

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

private def cellTable : Nat := 0x40016a001e1000e13daf64000f8f5bd47b9e98002c1e879e0014d000b58006d40007e001fc789e1800711e077cf1bbc791dd3caee1e676e000c500047800491d875cecbad000d480078c0044a00022749d1800839d073e0020b000ff39ae61ce72e0003d0000d80000c00426002270010f38ae21c670ce3b84721c1392e04003f60002e6f9bd37ede1ca6ece9b74751b9800519b86de001a500033800184000acd9b646d1b136ad81b66bceab5c769ad80063c002ecd5b55000ca8004f4001c0d3b4c6a1a58004b9a468cd4b45000ba800391a067e001ab0009c800734003b2000406699980009c00054cbb2d000fb32aca19864ccdb246719133ac8400194c7b1c6798d342c61ac62e00157000c9312c44002ba0008b0003f30ac218660cc3b05000ad8005b9805fe000a1000748001797c5ee001a05e9792fabc17e5dcc0aed000a180069c001d8b9ae45d17180054c00308b7adc5c16d8005240022200053000ef8001c16859cb4acd000dd2cab216a58cb5ac50004a8001ec00108afabc5815d2c2ae16c56cbaab46295980061c00304abaad00066800234001f4a9aa4551512aaa840023e00059000248008240042a0021900000292a4400438a3a8c52945296a2400038a1a85000ee282a014c4fca6a7d0002a27a9e4000d20010d000188007b1384dc9ca6c4e9352769a14e4ce000a50004e800219304bc98a5c4c92d29e964002c6001804a92980053c003aa000630002524a9212648e000984892124e9012847e000f70005423a8e400182001b10002e2328c4001d6000744591522e8a11a44c8da2447911256884002fe000f24390d8006640022e00045001038000b10841e00202419058007c10440e00046409012128010a3fc859fd000af1fa7e10c3ee000b7000cf1f27c4001c60013b000f41ea7a0f63ce000883c8f180067400120779dc3c0ed1ee760fa3ae00165000691d27440036e001e5000ed1ca720e638e00188388e1800248e037e00081000d9800208dc36c6e9b4378d91ce6c0ea35c879ac560d580039c0027e0004e348d1800094004086799d000f719a6640028a00012328c9800034000086398c320c58008a40044461984310c18008840002c5f97d0000a800040bc2ec5e974300b980085c004005b96c2e0b51965a4003a059964340b18001b0b02bc6995d0004b800298ac2ac569550005c800288a829e001c900021800190a428c529450003c142504002c2001c02789d13e4e0a626c54935000bc8006f4000d44b92c260958003209424e001910009b8006309023c4891d000b680074c0037045915000288007d08821e0003b0000f10a424000320000700115102400821fe0020c1f87d1063e400066001eb0001c0f23c07a1dc3d8ec218751123a08c1cc468e4248711323840017e000d41b86d80037c0035e001ac1a8698002a86819c358cc1b06580030c002d0318c5000b98005c06017e0009b000378006585c16c2e8b4178590c22c06415c378ad0006d8002c85414e001230003980073c003f2001e61384d8001340006c258941304909e2405011c2888d0006308a2205210e000af000a08001dc003341f87c1003d0821e4001de000f00e839800598380dc1d86c1083580042c003ae001f3000140621840038c1785c0c82d0661640017815855000be0521440031600134098258003702408c13845000d18003d02007e0014a0781d8002e81c06e000ad000bd0320c40013e001cb0002d800844000420000f000050220801203c0981d0001a01a0601402c0a815000df0120401601c0b80c068050420203400c2a80435001

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunk0 : ClosedState 279 (0x8030110140200000000000000000000000000000, 0x40249609e00000000000000000000000000000000) :=
(br 166
(br 115
(br 110
(pk 2 2 0x35e3fce1)
(br 118
(pk 4 12 0x15a3697554dd6d04c8c1e56c675cf80b)
(br 95
(pk 3 6 0x1baf69da36720f2d)
(pk 5 11 0x3ce9abaf3852c7f0f22e3f1c29d23236640f8f8f47f8708b992304d160f47d9e97dd))))
(br 214
(pk 5 13 0x44c2d137a3eea8ecdc134ed6ecf3fa5eed1b2df742b1bd0f165a27)
(br 187
(pk 5 12 0x1181d1f751752ccd2de1d8f764389ccef6028f41e63cb8c92b6c3bcf10f24a661)
(br 177
(pk 4 7 0x1dfdaf35ee155669851f)
(br 171
(pk 2 1 0xe1d9)
(pk 5 11 0x1e528a63a7fd7b9f68801002c57f73eefd3204ce9566ce989e6c4b3b12da6e11a24e3d33))))))
(br 174
(br 184
(pk 5 15 0x10ed3bb1ffbb5a4479028ffca0c2b2b661a7696c87dd10fba4691e15f41e4afea264191)
(br 175
(br 102
(pk 4 10 0x34555d6cad23cb45f5ceb1de513)
(pk 5 22 0x3780bb861f9e8995b47ec5963b140997d30a5b40da2872d19117933cff03f))
(br 187
(br 56
(pk 0 0 0x0)
(br 145
(pk 5 9 0xfd8b19cfe4bcb643ee9845a7f92e2be83f8cfb7ff1b3d1871907513bb)
(br 165
(pk 0 0 0x0)
(br 207
(pk 2 1 0xeacf)
(pk 5 13 0x8fb5edd628e7eeedba3d81dd62ed1b0d338f6ffe288349ccf4f33cff3acecd7a5d3)))))
(br 62
(pk 5 10 0x17793af6eb485267fea1c7b229d82fbe4c29e81)
(br 114
(pk 3 5 0x268b791125a5b)
(br 92
(pk 5 14 0x1d75ef614a5c8d1d308ce92a8119d7630e1dff)
(pk 5 11 0xeb0791a7603bfe89aa8ca5b11116130474d0e67ecdd8fec321e7625b22cf2dfd7b)))))))
(br 167
(pk 0 0 0x0)
(br 202
(pk 5 14 0x2aedda69b7413254c39b790edfa2299c9eab9ecae3ae73d9765ee744d)
(br 118
(pk 5 15 0x4eeeeed2cc301cae269edbd54e7ff4f72f23be48eb0977aeed593)
(br 188
(pk 4 9 0x64bbca68fa264a9866f73e45)
(br 109
(pk 3 4 0x1c35745d653)
(br 100
(pk 5 10 0x63cdbef3c05a765507ec923ab2607e6117bf476c523a9523b13)
(br 125
(pk 2 1 0x9b23)
(br 206
(pk 2 1 0x11d55)
(pk 5 9 0x4e2f3799bad546f09f474c5fff22c8ec982357f4ff9bc4afd9548ac994f1cff9a7f62b)))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunk1 : ClosedState 279 (0x8030100140600000000000000000000000000000, 0x40249619e00000000000000000000000000000000) :=
(br 166
(br 98
(br 177
(br 151
(pk 2 1 0x5b70dcf)
(pk 5 16 0x7e84edd063203ad6cc780fe497ea09eaa74806a48134da592ec26beda8e81b69804a9bb))
(br 202
(pk 4 9 0xf34758a41769bc012df4dde2f)
(br 222
(pk 2 1 0x31d1d)
(pk 5 21 0x7eb7db9eca6ef2083cbbc7cf34fa806f28eaacfde7232e91d7bec8df8a68b08666f2f))))
(br 50
(pk 1 0 0x9b)
(br 92
(pk 5 16 0x3daecba19434683a1589c33d537726831eaab4cb4270f)
(br 42
(pk 2 1 0x5a87)
(br 196
(pk 0 0 0x0)
(br 101
(pk 1 0 0x2d)
(br 194
(pk 5 18 0x8d2d4b47e9660ebb48c0b6c5965626add85b3c5f5cf8269b)
(br 105
(pk 3 4 0x18af2ea32fd)
(pk 5 14 0x1e71e05b2f20998fa7765debcebde40eda3601eabf44b63ad2dc3a2d83)))))))))
(br 174
(br 145
(br 109
(pk 3 3 0x46aec9ef3)
(br 81
(pk 3 2 0x1d48c430f)
(br 185
(pk 1 0 0xbb)
(br 206
(pk 3 6 0x1fbbe9d8567a4f2d)
(br 165
(pk 2 1 0x102fb)
(br 101
(pk 3 4 0x5de7bf4f5ba4f)
(br 113
(pk 1 0 0x195)
(br 102
(pk 5 15 0x6be3f1d647075bef3db21852c7a9a9b8c91466a9)
(pk 4 12 0x20edf6e8f53704cdbc8e87dff57dee4f3aa3)))))))))
(br 165
(pk 2 1 0x63f9)
(br 81
(pk 5 14 0xf2434b95b4b6e7cf3c56bcc3005542959c1edb)
(br 92
(pk 5 13 0x8772c519324ca63d4096917fd5daa9021edb)
(br 109
(pk 5 15 0x13c0e1bb4cfdacabe46ea15813971961bbe8d37f1cc7bb)
(br 205
(pk 4 8 0x37ff4a65a21ff4261ea37fd8abb)
(br 102
(pk 4 9 0x1a23344cd1cf3175e973dea86665bedb)
(br 42
(pk 3 3 0x7687dffd)
(br 100
(pk 2 1 0xd7f5)
(br 79
(pk 2 1 0xcffff5)
(br 105
(pk 4 7 0x7ef8779ec50048a8d)
(br 101
(pk 4 11 0x9f2f0633548c9279effaac5f51ac5)
(pk 5 16 0x37c72d78f7f4979f67133e326ab24c7b5339feaffa3435ffbd6a9d793)))))))))))))
(br 182
(br 92
(pk 4 11 0x816dac9adad37eb9d679ff271781f364199d)
(br 102
(br 42
(pk 4 10 0x17a4c7af36bd2cc8a5a277b5a2db)
(pk 5 11 0x7ba9b3d64f14e52eb26953b5ecb27d68dd4b595aa52e53c734f5cc7999a7e4c3f2f))
(br 109
(pk 0 0 0x0)
(br 101
(pk 3 3 0x124679e5d)
(br 82
(pk 2 1 0xf72f)
(br 83
(pk 3 2 0x1dffcff99)
(br 81
(pk 3 3 0x34fa8bc1b)
(br 185
(pk 0 0 0x0)
(br 105
(pk 1 0 0xd3)
(br 60
(pk 3 4 0xe4d0297aa83)
(br 113
(pk 3 2 0xffaaa5f5)
(pk 5 15 0xaa816997cdda601cc90d55065e2e42feff19d0bffe25a23caeb4ffc7e2d56cc3))))))))))))
(br 171
(pk 4 11 0x193bb94bcc920bacecac5ed919b74dd45cf)
(br 206
(pk 5 14 0x26c9d86d7b0107ac99faa6838e80726a3f23ac202cadb145f)
(br 146
(br 157
(pk 2 2 0x5b1d55)
(pk 5 18 0x26c3c73ca6ef62bc9d6ee3a787567b2ee5c8ea59248ed57388ef9d73155caac22f))
(br 167
(pk 0 0 0x0)
(br 202
(pk 3 6 0x69bc9860089aeabb)
(br 173
(pk 4 8 0x3f5a67b62b66ed04c5ecf)
(br 185
(pk 3 4 0x66fd378beb9f)
(br 157
(pk 1 0 0x11d)
(br 212
(pk 4 10 0x136eb679244d6eaec9573a3eed)
(br 92
(pk 2 2 0x36c4efd)
(br 198
(pk 3 3 0x67b0e3aa917d)
(br 175
(pk 4 9 0xdf8ea94ec7fb1e4aaedd6fd)
(br 184
(pk 2 2 0x2ee3a61)
(br 214
(pk 2 2 0x19ebb6f)
(pk 5 14 0x1fa8fd8f2094ff5676980eaabb4ec01eb2b985b3d52c3739dec2186cac9f9fb22f))))))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunk2 : ClosedState 279 (0x40008030100140280000000000000000000000000000, 0x40249619e00400000000000000000000000000000) :=
(br 109
(br 105
(pk 1 0 0xd3)
(br 182
(pk 2 2 0xcf01c5f)
(br 185
(pk 4 8 0x3ade68bd921bb4e5a219cb)
(br 202
(pk 5 17 0x13eb37ded07691eeaa5c96b3e8988a7f92995e78e5244ab3b3d3cb5e6798f1)
(br 180
(pk 0 0 0x0)
(br 48
(pk 4 7 0xe7fb62d528e92c8a7b19)
(br 37
(pk 3 5 0x7983a337da263d)
(br 100
(pk 2 1 0x37cff)
(br 89
(pk 3 2 0x2fbdaeb4f)
(br 73
(pk 2 1 0x59d07)
(br 65
(pk 2 2 0x7fe7c13)
(pk 5 11 0x67889a7be00fbe69f54f3cc0ff1e6d19aced765f3e52baa3dbacc83c4f46ff9e47))))))))))))
(br 123
(br 182
(pk 4 8 0x35eb54c0b6328517dba4a27)
(br 146
(pk 4 7 0x1bf75da96c0fc8cf6d1)
(br 186
(pk 4 13 0xeb238b4181f83cb4969b8cea521d9169eed)
(br 100
(pk 4 14 0x30b754749d6b68b6cd024b1fe838cebdc8aed)
(br 101
(pk 1 0 0x1af)
(br 114
(pk 4 6 0x117a6a922dc8f5d4d3dd)
(pk 5 14 0x21c33cf886d3229edbd1d62b4556f38732bea9dee87f93bdd8b21ccea0e5ffb80b)))))))
(br 95
(br 89
(pk 4 6 0x1e355483e130a5b6f7)
(br 212
(pk 5 22 0xde03ea922a3466cf8066be8a780b9d0d6cdbbc48d07e5ad7a066da54ab149b36719895a56d7)
(br 193
(br 226
(pk 3 4 0x8b17c5f49edf)
(pk 5 16 0x35e36bf836851eb6d134df6442e2d028d2348959aa491939d6bd690ed3dd))
(pk 5 17 0xda806b5eab4090700b0fdb0a407c7a9bbccddf7d9698cc4a8dfb6cf8183707ed7))))
(br 88
(br 92
(pk 4 7 0x25f677d299d303dc803e984cd9465a81)
(br 182
(pk 2 1 0xf407)
(br 98
(pk 5 7 0xd307e5a81ebcd923f7bf3311e6bfccf3d1cf20694aa3b)
(pk 5 16 0x43d7a1496898f47d4ed547f969af0399f168fc132311))))
(br 182
(pk 1 0 0x2d)
(br 100
(pk 2 1 0x8697af)
(br 110
(pk 3 2 0x43f164bd3)
(br 111
(pk 0 0 0x0)
(br 98
(br 244
(pk 0 0 0x0)
(br 101
(pk 2 1 0x27d9)
(br 171
(pk 1 0 0xd9)
(br 255
(pk 2 2 0x34c0fd03)
(br 53
(pk 3 2 0x1b2f665767)
(pk 5 14 0x6c9cf84f11faf76b17673d0fb7403b968919e7a4721be99a63dab364d3b3b7d))))))
(pk 5 11 0x39fbf875582b67ebc5f375199e920161e32607ed1))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunk3 : ClosedState 279 (0x8030100140280000000000000000000000000000, 0x40040249619e00400000000000000000000000000000) :=
(br 120
(br 182
(pk 5 17 0x49b6da236aaac9a06072accbfbca14d7cba47856ea2f8ff)
(br 96
(pk 1 0 0x27)
(br 167
(pk 0 0 0x0)
(br 76
(pk 0 0 0x0)
(br 146
(pk 1 0 0x1af)
(br 164
(pk 1 0 0x7b)
(pk 5 16 0x4a92bde320b8042bedf92d9c3ae75b79ae8a384ccaa7f8efeb73a8fadb00d1d6ffdd95ac9b9f)))))))
(br 111
(br 109
(br 95
(pk 4 9 0x6faac5f25bd80f8f5ae8d39)
(br 182
(pk 2 1 0xd2d3)
(br 146
(pk 1 0 0xe7)
(br 198
(pk 0 0 0x0)
(pk 5 20 0x3ac650f986d155ac992e4ee99562b01f1ea0e0d80e7384c031c880ef969ceaca0f99d3ac940b)))))
(br 151
(br 229
(pk 3 3 0xcdd6f6f7)
(br 100
(pk 2 1 0x17e8d)
(br 161
(pk 1 0 0xeb)
(br 213
(pk 2 2 0x17fd633)
(pk 5 10 0x2357ecf337bb1c83eb77ace9be2530625df4edcbc2c7d734d065489d7eb6ef836aca7617)))))
(br 146
(pk 1 0 0x39)
(br 229
(pk 3 4 0x755fbd94afac03)
(br 161
(pk 3 2 0x8ec757e1b)
(br 65
(pk 4 8 0x324b47ecd385027222dd)
(br 100
(pk 3 3 0xdbeb7f83)
(br 92
(pk 4 9 0xc81dfc6bbdefac983d2905d024b)
(br 122
(pk 5 11 0x1fd7fbe97197b0ff9e8d81b351b33d2c4417)
(pk 5 14 0x1e92efce4bf3fd1d55ac999fcfbf86d39ebbe269a4ce8bfdf03a3427cd))))))))))
(br 84
(br 185
(br 92
(pk 0 0 0x0)
(br 157
(pk 1 0 0x11d)
(pk 5 19 0x12bf96dff6b5c8ac7475e5d64f44cfb68e7a35526b9e7ceebced7dc7c5fefc39ce3b)))
(br 161
(pk 2 1 0x19e97)
(br 73
(pk 3 5 0x235af5593de4cfa9)
(br 237
(pk 4 12 0x1bfeeab17bcc3744c4ed7b1ccd336bb01)
(br 160
(pk 4 6 0xdfbf16e791adf83134bf22d7)
(br 188
(pk 3 5 0xf77983da6322f)
(br 167
(pk 4 13 0x20da502268ca2dbaf0b4c9eea8747e7f)
(pk 5 14 0x8d6bdba278327b750eea2f228edee7b0cc56d70778e393c22bbf))))))))
(br 210
(br 114
(pk 4 11 0x157bb2da541f3976aa5d68b0ad9ec7)
(br 110
(pk 3 2 0x1cf559bfab)
(br 58
(pk 5 16 0x1e0e359e099b38b3947ec530d0ee763807bf17fbe94bfeb41f)
(br 96
(pk 1 0 0x5f)
(br 226
(pk 4 9 0xbe4519d135dac76ba1d9e8d)
(br 109
(pk 4 12 0x83d7a5b73b1dd60989acf46afc2b41f)
(br 151
(pk 2 1 0x76cb607)
(br 48
(pk 4 9 0x4a8e82b33ba5fa307a5d527081c1b)
(br 122
(pk 2 1 0x21c95)
(br 105
(pk 3 4 0x6fdcf6addaa9cb)
(pk 5 10 0x97830ace5a60f1e83661615ad6c1ed989c0e098134a8eb1d56ef69c3b4968f703f5df)))))))))))
(br 114
(pk 3 3 0x1ee8ea760f)
(pk 5 14 0x6eb7cf427ed1fe1d91d2f9af26bddb337427708ff17d2894c98d79e9135ef70e81da9))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunk4 : ClosedState 279 (0x8030100140200010000000000000000000000000, 0x40249619e00480000000000000000000000000000) :=
(br 174
(br 145
(br 160
(pk 4 8 0x6bf480edf1979c50799f1f)
(br 98
(pk 2 2 0x69b5edd)
(br 186
(pk 4 5 0x12e8ac37491d33a44c3c6ff7)
(pk 5 12 0x8e97dbc676de5d46f2262fe281c6fd27fdfc11c5217fdc0187862ee93df91333))))
(br 143
(pk 0 0 0x0)
(br 171
(pk 2 1 0xdfddcf)
(br 211
(pk 1 0 0x7b)
(br 101
(pk 4 12 0xcd9fa622966aaff8beed4a4ad852df)
(br 146
(pk 3 5 0xc56f751906c29)
(br 90
(pk 4 8 0x6f2592633d31965852dd)
(br 175
(pk 1 0 0x193)
(br 98
(pk 2 1 0xd3c5)
(br 164
(pk 3 5 0xe7cf6ab39f6f4b317d)
(br 111
(pk 0 0 0x0)
(br 187
(pk 4 10 0x6589d1d08e4abed9ea6baa0abb)
(pk 5 16 0x103e7a6272b65d19d6794c5f51a9722bb5ed3b1ee0e11d5f)))))))))))))
(br 166
(br 175
(pk 4 10 0x30bed754bb45769b6fb74c51db9d)
(br 125
(pk 2 1 0x1927)
(br 216
(pk 2 2 0x6f9c227)
(br 188
(pk 3 3 0x4b7bb3c1d)
(br 96
(pk 1 0 0xab)
(br 171
(pk 4 11 0x3ecbd0729b2d767f4091b15b2ab)
(pk 5 15 0xc96dc7ce163a5b1470a1f9521d2549b07417681b95aab7ceb7d938e146c2d96b654a59c2c7cf)))))))
(br 146
(br 165
(pk 2 1 0x33d1d)
(br 194
(pk 2 1 0x19e53)
(br 171
(pk 4 7 0x1a776de9d8bc6fc9550a414f5)
(br 161
(pk 0 0 0x0)
(br 204
(pk 5 17 0x346a4d7f68529d92acd2a6acf60f5540ac9b25d48df267d3513)
(br 151
(pk 3 3 0x46bacde37d93)
(br 70
(pk 1 0 0x1af)
(br 95
(pk 1 0 0x4b)
(br 160
(pk 5 12 0xe15d77aaf4c6592d75544d64cc57b12cd7cba16d2cc0724c95bb)
(pk 4 11 0x115771d4b41a59aa852ef55bc99fd67b))))))))))
(br 157
(pk 5 14 0x20f4daf0edf6db8d229f7809b6a623c934eec33aa6dd59fff779)
(br 91
(br 70
(pk 0 0 0x0)
(br 167
(pk 1 0 0xed)
(br 111
(pk 2 1 0x5d7b)
(br 195
(pk 4 7 0x671a8eb7db313b1c95)
(br 194
(pk 1 0 0xc7)
(br 98
(pk 3 4 0xe119bddbac7)
(pk 5 9 0x1da35b8d4ad48e1f754c68cdb307e6bf3a01633c2c8d6cebc42ffe3a1bd164a95d8bdb13)))))))
(br 171
(pk 5 20 0x96deffbbd2ccefcf79a063ef0d76dd8d199068ff56aa1ad84b45678bd541fb7d3b)
(br 167
(pk 2 2 0x30d6d99)
(br 165
(pk 3 5 0xe154b1470e59bd4d)
(br 123
(pk 4 9 0x1b227779ec5e971374bd4e783dcec7)
(br 155
(pk 4 9 0x668eb44cf6f6b9dfe6b3b251355)
(br 203
(pk 3 3 0x44ccdced7)
(br 111
(pk 4 7 0x68b24652975b6c4e0f)
(br 59
(pk 3 5 0x1539f1d6289daec7)
(br 211
(pk 3 5 0x3acde272f3bccd1d)
(br 183
(pk 4 10 0xc07cf5b15de8eb641edb750ce4bc3)
(pk 5 10 0x11d078ec99fae64f2e7fb33ccc2feb6ca59ecd9f0daf79565dac527))))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunk5 : ClosedState 279 (0x8030100140200000000000000000000000000000, 0x40249619e00480010000000000000000000000000) :=
(br 122
(br 146
(pk 4 9 0x468c89d0e4a4941b48569b)
(br 114
(pk 2 1 0x1af25)
(br 76
(pk 4 11 0xa95fb25a5075589a2f40924668d)
(br 167
(pk 3 3 0x4b759db1ae7)
(br 110
(pk 2 1 0x7f3d)
(br 105
(pk 2 2 0x456fa5b)
(br 82
(pk 2 1 0x406a5df)
(br 58
(pk 2 2 0xf5bed3)
(br 164
(pk 4 6 0x7593df89a49a349287)
(br 52
(pk 3 2 0x75b5c2733)
(br 120
(pk 2 2 0x39d7ebb)
(br 62
(pk 4 5 0x8a9530c383b7efed7593)
(br 64
(pk 3 2 0x3b7c7f33)
(pk 5 11 0x1851a64d7df73bf8fe03a59d4842c4f56fc454b3c1a6f99d2359e5d3ea1c6f994b))))))))))))))
(br 157
(pk 5 12 0x1be5f4a4b46aed1639811791405d309cccfbc7)
(br 164
(br 151
(pk 1 0 0x4f)
(br 111
(pk 3 6 0x2ef5ef9cb9d1a49)
(pk 5 13 0x236359e8fc9e26d49868c99eedcc35b5051ec05537acbb11cb32cf4026c373f6e8dab)))
(br 98
(pk 5 19 0xacbdacfbad2e9ebd1d75eca1f1efcca6e7c521836326b690b556755abeea2f)
(br 114
(pk 2 2 0x2dc968b)
(br 95
(pk 3 6 0xeb11191e806467b)
(br 167
(pk 2 1 0x55538b)
(br 177
(pk 5 9 0x3da9ef248898669995baa87aa6bb56e432e8ca3)
(br 166
(pk 4 7 0xf7cedc6424e2f6aa444d7a355)
(br 175
(pk 2 1 0xa9efcf)
(pk 5 16 0x14db7d7b4990ce9bb4c3c53968889dbc598a8cbbef18b768b63d6717aaebb9cef61)))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunk6 : ClosedState 279 (0x8030100144080000000000000000000000000000, 0x40249609e00200000000000000000000000000000) :=
(br 166
(br 111
(br 110
(pk 2 1 0x397f)
(br 164
(pk 2 1 0x9fdf)
(br 44
(pk 5 13 0x2568ef894cdee8d691c97895b6d5e115beb3b6a5cecb)
(br 53
(pk 2 1 0x233ef9)
(br 229
(pk 3 3 0x32dd6dd4b)
(br 42
(pk 4 7 0x6eb3d2ebd374fa75efaac4d)
(pk 5 8 0x3b87f5bc27a731aeb019fd17b12f6cddcb1dd3e759d64e5eeea3)))))))
(br 180
(br 74
(pk 3 5 0x95d1711fe2232dd)
(br 44
(pk 3 5 0x1967b7f1973a2337)
(br 62
(pk 4 7 0x6f897264aa5da67f35)
(pk 5 11 0x7165a4bfb8b3dafed2f7c80e07a1f800bf84b93698c919a874cb0f7c84a6f5625c1f))))
(br 175
(pk 3 6 0x1cbc324bc89aeb19)
(br 171
(pk 5 20 0x712594d8f64a5b14dee4d2cdd6cd4648c8fcfacad0e1593726f6829c732eaced49)
(br 188
(br 106
(pk 4 8 0x55b88fa03db44ec567a1cf24d)
(br 101
(pk 3 6 0x1370b35e969caadaf)
(br 77
(pk 2 1 0x12a49)
(br 198
(pk 2 1 0x7719)
(br 185
(pk 1 0 0xcf)
(pk 5 15 0x1e47be6342b13a1cf3859048d9b84e8c8672df2da4a89f5e23d10976d1390df6ab6f))))))
(br 160
(pk 5 21 0x46de8ad2aab378ff05daf11353fa1c3f89cd30b85b274712309864fad07dbe46e380e47e1d)
(br 164
(pk 1 0 0x8d)
(br 177
(pk 5 16 0xab4b233975b138917b7f8ff6da5f14651a872b67130bcac3df0b9f1ae7bc3)
(br 209
(pk 1 0 0x2b)
(br 167
(pk 3 3 0x79469041d)
(br 197
(pk 2 1 0x6178b24d)
(br 198
(pk 1 0 0xfb)
(pk 5 11 0xf0f0b37b9f29b7f8520939cd679a70ecaf93921b7c8cdfe8d3d86d0a3267b7fd9af73f6d)))))))))))))
(br 182
(br 101
(br 92
(pk 0 0 0x0)
(br 167
(pk 2 1 0x6cb)
(br 164
(pk 0 0 0x0)
(br 206
(pk 3 4 0xed1993eaa7b)
(pk 5 13 0x20acf19b2392c859bbacd79e9d6ce4364fbcc4ac79cfb97a4fe58ed7f41d020d8064f91d5)))))
(br 109
(br 164
(pk 0 0 0x0)
(br 175
(pk 2 1 0x4acf)
(br 197
(pk 0 0 0x0)
(br 206
(pk 1 0 0x25)
(pk 5 16 0x773217d6b93113bdc58a23f57ace477768acef3d0275254978979e5934a61a9f2a49ff3)))))
(br 111
(br 191
(pk 0 0 0x0)
(br 163
(pk 0 0 0x0)
(br 67
(pk 1 0 0x9)
(pk 5 21 0x675da5a2eb216224aa92b266a56b2683b1d02e405806ef0ac39d7602a9558cda6c76acb))))
(br 167
(pk 2 1 0x1baf7)
(br 160
(pk 4 7 0x1c58e2f799158e236b77a33)
(br 164
(pk 0 0 0x0)
(br 175
(pk 3 2 0x978f6a3949)
(br 177
(pk 4 8 0x1b27b257990c7acbed23)
(pk 5 10 0x64d786d2f5e7a7265f7f35c561ee58d925bfc28f712d7460bfaf9e35fb5ee5e0adc991)))))))))
(br 167
(pk 3 6 0x5eb88c83cee6f2d)
(br 188
(br 184
(pk 0 0 0x0)
(br 187
(pk 1 0 0x5f)
(br 198
(pk 0 0 0x0)
(br 171
(pk 0 0 0x0)
(br 212
(pk 1 0 0x7f)
(br 161
(pk 1 0 0x33)
(pk 5 13 0x67ebb664938a3f13e4e27e3e3664f609244f9fd6759999e9612a7c920da3f132da5f433d1)))))))
(br 76
(pk 5 18 0x79f9b3dc9e3b14fb4531da9c4de5526bdd0e89b345f659fccf12dd)
(br 206
(pk 5 16 0x2577b66fb72e4d8af7178a79edb73e7b6bc0f299dcf62f7ba7d96e7)
(br 146
(pk 5 18 0x3371465930f4b2f303f3d1f89a8fa53bfdc12b44a7f83a6169f35f9f12b79efa2e7)
(br 171
(pk 2 1 0x75d5)
(br 161
(pk 1 0 0x25)
(br 198
(pk 3 6 0x31fcd538b9d47d37)
(br 173
(pk 4 11 0x7bcf799ddcfb1c4bd7558a4372653)
(br 210
(pk 4 11 0x11f914964b9fd6cd6e92a02ce2fb)
(br 228
(pk 2 2 0x3930927)
(br 163
(pk 3 2 0xf4a25f3)
(br 214
(pk 1 0 0xc7)
(br 180
(pk 1 0 0x55)
(br 179
(pk 2 2 0xf319af1)
(br 195
(pk 1 0 0x27)
(br 120
(pk 0 0 0x0)
(br 186
(pk 5 15 0x3bb1d1fd489ec537fcd70d8e6f138d6dafcd0a58a453789dcf94ce18da62cbb45b64b03f)
(pk 1 0 0x23f)))))))))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunk7 : ClosedState 279 (0x8030100144000000000000000000000000000000, 0x40249609e00280000000000000000000000000000) :=
(br 123
(br 109
(br 166
(br 94
(pk 3 4 0x527f724ad1bd23)
(br 151
(pk 3 5 0x5df596b9da2ed)
(br 99
(pk 3 5 0x11b566159c9f11)
(br 82
(pk 2 1 0x13f4b)
(br 76
(pk 4 13 0xcec69f47fb2aeda94389c4d274fe09a0e4b)
(br 74
(pk 1 0 0xbb)
(br 105
(pk 4 10 0x30baca6d16bd2cc4d138880b25)
(br 64
(pk 2 2 0x68a7e7f)
(br 194
(pk 1 0 0x55)
(br 54
(pk 3 3 0x750772eb)
(pk 5 16 0x1ca14f47faa03aad0500b0f75a3464c5f52c25d5d303d814b75b9f01c8b2b63842eec95a9)))))))))))
(br 205
(pk 4 9 0x2af668a9fb9dcf82ec52b93ecf)
(br 180
(pk 4 8 0x11313aac659e8d2549f23)
(br 194
(pk 3 4 0x4684bacfe4f)
(br 198
(pk 1 0 0x8d)
(br 165
(pk 2 1 0xa9cf)
(br 161
(pk 0 0 0x0)
(br 164
(pk 3 4 0xbd8d6892aab)
(br 197
(pk 1 0 0x53)
(br 163
(pk 2 1 0x538d)
(br 79
(pk 0 0 0x0)
(br 206
(pk 0 0 0x0)
(br 214
(pk 1 0 0x7b)
(br 232
(pk 2 1 0xc3595)
(br 184
(pk 3 5 0x328d5ad95c96cf)
(pk 5 13 0x11af33644ae18c99ffad762fbbfb446a5672359ec5096be7e832792c1d))))))))))))))))
(br 111
(pk 0 0 0x0)
(br 114
(pk 0 0 0x0)
(br 101
(pk 3 3 0x54b3d3f11)
(br 88
(pk 2 1 0x156bf)
(br 82
(pk 2 1 0x54ad)
(br 113
(pk 4 8 0xbeffb44244eed2eefd5261)
(br 105
(br 180
(pk 2 1 0x4dc525f)
(br 92
(pk 2 1 0x9f6f)
(br 91
(pk 4 11 0xef7ed989a2fb3dee7871c5f49555a5b)
(br 187
(pk 4 6 0x1c57eeb3dd3e0e89aab)
(br 167
(pk 0 0 0x0)
(br 164
(pk 0 0 0x0)
(br 86
(pk 0 0 0x0)
(br 110
(pk 0 0 0x0)
(br 202
(pk 1 0 0x3d)
(pk 5 18 0x4f974ef1a8d8be97139149f01f678f5ff2bec9848f82e4177b66875d8f4e59fd6d13fe1d))))))))))
(br 163
(pk 0 0 0x0)
(br 92
(pk 0 0 0x0)
(br 90
(pk 0 0 0x0)
(br 180
(pk 0 0 0x0)
(br 186
(pk 0 0 0x0)
(br 188
(pk 0 0 0x0)
(pk 5 20 0x2feec965e9bb458094d055e85e2f6fdcb447fb674d82e730bdc8a14d3f08af02ab17c4d)))))))))))))))
(br 99
(pk 5 15 0x5575b1d366f2a5a61eab92d4448c5ef23d2d7fc5f40b93)
(br 146
(br 92
(pk 0 0 0x0)
(br 79
(pk 1 0 0x71)
(br 90
(pk 0 0 0x0)
(br 89
(pk 0 0 0x0)
(br 119
(br 171
(pk 0 0 0x0)
(br 163
(pk 0 0 0x0)
(br 186
(pk 2 1 0x2533)
(pk 5 13 0x1bd29991a7e0a6ac4d15f5e2f2ad2a1993897044a9e5dd50cc5d3bb141e46edf22f8d))))
(pk 2 1 0x1a6a9))))))
(br 160
(br 206
(pk 3 6 0x2299e783a9d975af)
(br 98
(pk 0 0 0x0)
(br 89
(pk 0 0 0x0)
(br 90
(pk 0 0 0x0)
(br 91
(pk 5 19 0x27db76e4db33c99856833930f22b04337f27daf3b75dd64f1109232d)
(pk 5 18 0x254e2cf17b0b4fd0e4f30b66c7107e5dda9fdf97e33ca91724e4ea83a1281))))))
(br 109
(br 79
(pk 0 0 0x0)
(br 119
(br 62
(pk 5 17 0x1c99eceeb26c5344cc4a9934b62f1fd849f6cccfc72bb5cc7450ce26c1)
(br 164
(pk 4 11 0xfb71d12d64741f1adda0a0f1eaac1d)
(br 151
(pk 3 5 0xcc9f4fdae6155)
(br 206
(pk 4 11 0x46aa8ccf570d8f3b9ec2973ed1308569f)
(br 215
(pk 2 1 0x34e7e2b)
(br 224
(pk 4 7 0x3ff5b6a5afb6095c8a61)
(br 106
(pk 5 11 0x9743abe9b1e9fcb4d35f938b4560f27e46f6b45c44f984edd745)
(br 223
(pk 3 4 0x3d5593e4661)
(pk 5 11 0x7afe0f44e82bff69af76a568a0f8ff54abab29b9362f6856460f1db1ab5a2b8695)))))))))
(pk 0 0 0x0)))
(br 101
(pk 5 18 0x9f69f69c4865d309bc43ab59319e4b9dbe72c740bfe3d)
(br 98
(pk 2 2 0x12e9b9)
(br 89
(pk 4 7 0x69b572661198bd8e71)
(br 111
(pk 5 19 0x2ef4d56335935d85dd3eb61ae9a54bd4d6c7f9665933e8bb8e15b4e4a049e8325b05ff)
(br 110
(pk 0 0 0x0)
(br 114
(pk 0 0 0x0)
(br 90
(pk 0 0 0x0)
(br 119
(br 167
(pk 4 13 0x5fa6c7fb444ba645074a67b30b1d472d593)
(br 164
(pk 2 2 0x34d741d)
(br 136
(pk 1 0 0x23)
(br 62
(pk 3 5 0x4aaf0ed991496c1)
(br 106
(br 175
(pk 2 1 0x1ee9)
(pk 5 16 0xd9d37e3dd79ec1b0bb7fa6236f2b89fd76894d64cdd2d2b8acbf2f229a7ee2561))
(pk 3 3 0x2d238dd9))))))
(pk 3 3 0x1a47a468d))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunk8 : ClosedState 279 (0xa030100140000040000000000000000000000000, 0x40249609e04200000000000000000000000000000) :=
(br 98
(pk 0 0 0x0)
(br 90
(pk 0 0 0x0)
(br 109
(pk 5 15 0x1e6c7c691a7a4b8146659f5cc517d2e4a1c5e3bb674df6721281)
(br 110
(pk 0 0 0x0)
(br 136
(pk 0 0 0x0)
(br 151
(pk 0 0 0x0)
(br 120
(pk 1 0 0x137)
(br 74
(pk 2 2 0xd2d3c9)
(br 198
(pk 4 6 0x8e7b8d2587ae2c7c9)
(br 184
(pk 4 14 0x6ad144d831a5ad96992f250271253909)
(br 160
(pk 5 13 0x3658fc98d0f79303f19b5dd6c7356bc24e5b3)
(pk 5 11 0x556383d8ed38d31d6928ab6bb24758f2cc96726350f259b10a5f4ec8c855ac771c9))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunk9 : ClosedState 279 (0xa030100140000000000000000000000000000000, 0x40249609e04200040000000000000000000000000) :=
(br 146
(br 115
(br 160
(pk 5 15 0x16c748ee938a362f3d89d8d0935e41adaa83e3319c8d0989a4f)
(br 176
(br 200
(pk 3 3 0x3f80f97fb8c681f37)
(br 182
(pk 2 2 0x765a8b)
(br 111
(pk 3 2 0x1fc9d11f9)
(pk 5 12 0x11fa144a97d1bfddf5e4112d7b743b458ff784b6f2609a99e4fe4d3750e1204c9f9d16bcc1f))))
(br 74
(pk 3 2 0x35faf13a3)
(br 184
(pk 4 6 0x47dae0f2d7f6160d9dfc9bc4d)
(br 167
(pk 3 2 0x554a6e89)
(br 201
(pk 2 1 0x9f0d)
(br 210
(pk 5 23 0x6fa507acee7c2b46c1b391fe09852d12d7da2deef089a4137b759a7b)
(br 193
(pk 3 6 0x2aa567889ac790559)
(br 163
(pk 2 1 0x6909)
(br 200
(pk 2 2 0xff5579)
(pk 5 22 0x1aff227d56f83de614ae1a59784de95cf807d988e14828fd13134392f09a27dc834925413)))))))))))
(br 92
(pk 1 0 0x45)
(br 151
(pk 2 1 0x12e2e9)
(br 118
(pk 1 0 0x9b)
(br 72
(pk 1 0 0xc9)
(br 179
(pk 4 14 0x1a48c2937986df44c4e4a89a4affa2c9271)
(pk 5 13 0x2dcd3d91d2375e96d1a8b54c77247f4a64a49577d03e4f29e27d1d5d)))))))
(br 182
(br 151
(br 90
(pk 1 0 0x85)
(br 202
(pk 3 3 0xaaa964b5)
(br 177
(pk 2 1 0x54a3f)
(br 171
(pk 2 1 0x72c9)
(br 173
(pk 3 5 0x129fd254fcba9b)
(pk 5 13 0xe4e5af0aa8669f97a3b6a0edc9c5936671a8166484c9ba93ee3e2285))))))
(br 81
(pk 5 16 0x13ed76d0233a14967b04c1e224a8b4d9c4724ff96cb93)
(br 82
(pk 5 18 0x357f0ef491f7146c1ee4d17921281394ddb6dd7fcf244923db6dba67)
(br 90
(pk 3 2 0x463b34f93)
(br 72
(pk 5 21 0x9dc7c8ec40d6df3ab6a3f46c67259bb551f3d84e1ec76cd826569233a4e92a8b)
(br 118
(pk 0 0 0x0)
(br 106
(br 143
(pk 4 9 0x56496cdd6123d27d56fedd)
(br 179
(pk 4 10 0x1e7493e714dc1b55aa4ae9f9e63b)
(br 92
(pk 3 2 0x234b7a1593d5)
(br 69
(pk 3 3 0x346151649)
(br 89
(pk 4 9 0xd3afe4f7fa1d90c057263d)
(br 94
(pk 4 7 0x22c76af9ec1ea9726d3)
(br 59
(pk 1 0 0x69)
(br 96
(pk 2 1 0xd27b)
(br 101
(pk 0 0 0x0)
(pk 5 14 0x4689e4e8d57db1e3fd4a7eabf21ffc9a0f8cd21925021501fcbf4766496bd8fe2b0771b))))))))))
(br 214
(pk 0 0 0x0)
(br 96
(pk 0 0 0x0)
(br 120
(pk 1 0 0x69)
(br 66
(br 92
(pk 4 7 0x3fa3272292ff4b51f)
(br 60
(pk 1 0 0xfd)
(pk 5 15 0xaa3fe4b6cde7b25d79868f5e3b12e14859cad6c2a4a3d609ec1ffa8fdc984f1d23d71)))
(pk 0 0 0x0))))))))))))
(br 164
(br 143
(pk 1 0 0x5d)
(br 81
(pk 2 2 0xd67eeb)
(br 222
(pk 4 7 0x1fb1dc975904def0bfefb)
(br 176
(pk 2 1 0x192fd)
(br 173
(pk 2 1 0x3f70d)
(br 193
(pk 0 0 0x0)
(br 214
(pk 1 0 0x13)
(pk 5 19 0x26cd67ec562ca0a268bea07c88b7c1eaafd27ec92309882a67ea285f0a7ef59faeb87))))))))
(br 212
(pk 0 0 0x0)
(br 151
(pk 4 7 0x1faf2ff9c98edf6b6b5e57)
(br 177
(br 185
(pk 0 0 0x0)
(br 193
(pk 0 0 0x0)
(br 82
(pk 0 0 0x0)
(br 175
(pk 0 0 0x0)
(br 207
(pk 4 9 0xb83db6857268f856af975ff)
(br 179
(pk 3 5 0x1bc08f8eebdbad9b0b)
(pk 5 16 0x35e6688e61a76ff8ceef4584cad8feb87badb8ea14d7a291fb793f96c05)))))))
(br 173
(pk 5 14 0x6df98ed519f5e0995b04cb6c529bfe9b72655077242b)
(br 179
(br 185
(pk 0 0 0x0)
(br 207
(pk 4 9 0x1e188bc915ff7da6c8b25a5d)
(pk 5 15 0xdd6bd2b932d21a57104ae8db208f4fcba63f4cd7827b71d1a6aa943603baa953f4f8c39b)))
(br 207
(pk 4 7 0x471d13e3b3f4ccba158cec5)
(br 81
(pk 4 6 0x7754de793dcfc8a33b93)
(br 176
(br 187
(pk 0 0 0x0)
(br 189
(pk 0 0 0x0)
(br 74
(pk 2 1 0xf2fd)
(br 82
(pk 4 7 0xc9d3e445bef09c8cedb)
(pk 5 16 0x6bda7a586864ccd0adb17dcd12a7196c67516098956bd3fdf19c9e47fff)))))
(pk 5 9 0x35e6bded553ff3a536ffb6cd78ec5c37bdd214fe08faf19a1dff06c29c59))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunk10 : ClosedState 279 (0x808030100140000000000000000000000000000000, 0x42249609e04200000000000000000000000000000) :=
(br 146
(br 82
(pk 2 2 0x1cf97af)
(br 118
(pk 2 2 0x324e2fd)
(br 81
(pk 4 7 0xbb07aa84b7c9e4681)
(br 145
(br 101
(pk 1 0 0xfd)
(br 109
(pk 4 13 0x187a63ab706dd68d77ab23fd0a320286e7b)
(pk 5 20 0x1eb24b4de6175195650700cae0287bba3afea193cf69faa47bef4dd8f)))
(br 187
(pk 0 0 0x0)
(br 87
(pk 5 18 0x7700a3433e4594dd0af3689e75d80feb1e81755dbadce0f)
(pk 5 14 0x4ba33bb9c24e7ef46aaea83fd03d3c92c902635ecebb711ad1ee0403f2def773f)))))))
(br 166
(br 82
(pk 5 12 0x658ec7ad90769fe4997da23427c993dd281e976f8492e99bc4502db)
(br 123
(pk 3 3 0x1a70e5a71)
(br 109
(pk 5 12 0x14bf4d2773fc384fea358f40c3b6a7ef59933f59cb7f51a717783c1363c3b01764f6df)
(br 102
(pk 2 1 0x192d9)
(br 111
(pk 3 3 0xd43c8ff4fd81)
(br 110
(pk 0 0 0x0)
(br 143
(pk 5 13 0x257592d1f77fe9ec718d769fade7ead079753f)
(pk 5 14 0x7ab7d7a341d371bf8f1d92d1f03bea8646bdfea7e6fb9c371e9243c1d99cc95d))))))))
(br 123
(pk 5 20 0x766f8781852eaf7459c4059681f9ec1f6e5d0765a61cd9764481a7b1dff)
(br 109
(br 161
(pk 0 0 0x0)
(br 98
(pk 0 0 0x0)
(br 74
(pk 4 11 0x881632eaaf9743b026e2c75dace7b)
(br 119
(pk 5 18 0x12ed9b4bf6349b8fb5e26852464bda8ea7ec726c760eb4547)
(br 181
(pk 0 0 0x0)
(br 193
(pk 0 0 0x0)
(br 82
(pk 2 1 0x176078f)
(pk 5 13 0x4b55be927b2380214886bbd5f63a3078063bae98f2ba8e3d38aa48a0283f6567))))))))
(br 82
(pk 2 1 0xf0fd9)
(br 102
(pk 4 9 0x27edf41c8aa90a41eefaad9)
(br 72
(pk 5 13 0xde49554ed9aeffd4583cb7049bd1a3391af7faef7ff75474fd52c7)
(br 101
(pk 4 10 0x1d7f5beafb9dde46ff9853f55)
(br 193
(pk 4 9 0x7f3566916dd92e7c8ae74fc2502baef)
(br 165
(pk 0 0 0x0)
(br 81
(pk 3 4 0x46e4aaa7ec7)
(br 145
(br 110
(pk 1 0 0xb7)
(br 118
(pk 1 0 0x77)
(pk 5 20 0x1dbfb1ef303f47e9b852ed22cb0d0fe9bdb804467a27934df4521a3ecd23ed4ebdea9fd)))
(pk 5 18 0xc8e8f5e80d51c026f59ddac7852a9228911e69bf0a236a46f853721a3eebfae7)))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunk11 : ClosedState 279 (0x8030100140002000000000000000000000000000, 0x842249609e04200000000000000000000000000000) :=
(br 98
(pk 0 0 0x0)
(br 136
(pk 0 0 0x0)
(br 106
(pk 5 17 0xc925d26bf14e2eb6b98f5227fb41eef2ab671e64c1f126673919098d)
(br 79
(pk 5 14 0x18eac97f14afa37d84bb58f3bc2fe2d4807d319d54bad20f)
(br 205
(pk 0 0 0x0)
(br 182
(br 123
(br 179
(pk 0 0 0x0)
(br 164
(pk 1 0 0xd1)
(br 94
(pk 3 6 0xeb255b80e4a8262f)
(pk 5 17 0x5f3debc9beb4fddb524bc7d1f81f96f9ef312d280b01f97d6cc474be953acbcc5bf))))
(br 179
(pk 0 0 0x0)
(br 89
(pk 0 0 0x0)
(br 199
(pk 0 0 0x0)
(br 99
(pk 1 0 0x97)
(br 119
(br 101
(pk 3 5 0x1bed550f14f8ced3)
(br 164
(pk 3 3 0x2f4daebcd8fa9)
(br 151
(pk 2 1 0x1aebf)
(br 67
(pk 2 1 0x152f3)
(pk 5 13 0x18a9f63d54d133abf00fde98fb39531f69a3f0bfaf13e715f81c8fa26bf19a0f929dbb39b)))))
(pk 0 0 0x0)))))))
(br 87
(pk 0 0 0x0)
(br 164
(pk 0 0 0x0)
(pk 5 11 0x18f6285fde9bd9e7e2cb67f4fedea45bbfaac7e6781654907d0efcc507c7c01c1c3d71cb)))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunk12 : ClosedState 279 (0x8030100148000000000000000000000000000000, 0x842249609e04202000000000000000000000000000) :=
(br 110
(pk 3 5 0xd16d92d55eec7)
(br 82
(pk 5 16 0x46f26ef76876ff974e5a6db62b5ecf139fc1e4f)
(br 177
(br 181
(pk 0 0 0x0)
(br 151
(pk 1 0 0xdd)
(br 160
(pk 0 0 0x0)
(br 72
(pk 5 20 0x41d54ba767b37aef741e8772602c9e3fc868b0ac5f7fddac7)
(br 100
(pk 3 4 0x30b32aa71dd)
(br 90
(pk 0 0 0x0)
(br 146
(pk 0 0 0x0)
(br 188
(pk 0 0 0x0)
(br 92
(br 102
(pk 0 0 0x0)
(br 115
(br 182
(pk 4 6 0x4f6e9645459c42b25)
(br 180
(pk 2 1 0xbf55)
(br 101
(pk 1 0 0xb7)
(br 114
(pk 3 3 0x1592f5e71)
(br 111
(pk 2 1 0x72b7)
(br 78
(pk 0 0 0x0)
(br 83
(pk 1 0 0x1af)
(br 199
(pk 0 0 0x0)
(br 50
(pk 1 0 0x4b)
(br 113
(pk 4 8 0x30c3b05cf64567bddcf03)
(pk 5 13 0x562bc2e0fc3bddce3ba322a3af0c2172b0e101d321cff076961575)))))))))))
(pk 0 0 0x0)))
(pk 0 0 0x0))))))))))
(br 101
(pk 0 0 0x0)
(br 151
(pk 0 0 0x0)
(br 186
(pk 0 0 0x0)
(br 202
(pk 1 0 0x9)
(br 111
(pk 0 0 0x0)
(br 166
(pk 0 0 0x0)
(br 164
(pk 0 0 0x0)
(br 91
(pk 0 0 0x0)
(br 197
(pk 5 13 0x44d3b1bd2836bd754291a8dc44d4bb15eeed)
(pk 5 16 0x44c2f1a46a947595738497c05bffb2e203e269fc03)))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunk13 : ClosedState 279 (0x8030100140000000000000000000000000000000, 0x842249609e0c202000000000000000000000000000) :=
(br 177
(br 82
(pk 1 0 0x4f)
(br 113
(br 164
(pk 0 0 0x0)
(br 151
(pk 0 0 0x0)
(br 181
(pk 0 0 0x0)
(br 101
(pk 0 0 0x0)
(br 92
(br 111
(pk 0 0 0x0)
(br 102
(pk 0 0 0x0)
(br 165
(pk 0 0 0x0)
(br 81
(pk 0 0 0x0)
(br 171
(pk 1 0 0x19)
(br 106
(pk 1 0 0x3b)
(br 90
(pk 0 0 0x0)
(br 146
(pk 0 0 0x0)
(br 114
(pk 0 0 0x0)
(pk 5 18 0x2dcce935e2452082ecd250c8ee1c774ec7fb34f68d434e27f1e90e070876e8c47dffa33))))))))))
(pk 0 0 0x0))))))
(br 120
(pk 0 0 0x0)
(br 110
(pk 0 0 0x0)
(br 102
(pk 2 2 0x13b35d3)
(br 151
(pk 5 16 0x1cebd7e8d22e3d3560d52fccec78650de10ddd4e28b2d)
(br 165
(pk 0 0 0x0)
(br 207
(br 81
(pk 0 0 0x0)
(br 181
(pk 1 0 0x15)
(br 146
(pk 1 0 0x71)
(br 69
(pk 0 0 0x0)
(br 99
(pk 4 7 0xb7228ecf60f198f5ff)
(pk 5 14 0x4060ed92b22bbe45d5f079ec1de79867b7722e46714f37ccdff11c59683bea7eb491b5))))))
(br 115
(br 179
(br 118
(pk 4 7 0xab930cc9151a717535)
(br 95
(pk 2 1 0x26d515)
(br 193
(pk 3 2 0x2357e2ffb7)
(br 85
(pk 3 4 0x7adb2df3d1ad7)
(br 173
(pk 2 2 0x4561b9)
(pk 5 19 0x9cf58acaa2d0edf2d41c3bb76792b34171bd2c8a5fbb8e70d08ce494825a7b54ab8f))))))
(br 88
(pk 5 12 0x3bdd5df7232393fc2b1171d861d56aea0764edf77b8985c38d65c3349eaa5)
(br 91
(pk 4 11 0x42ecdbab24a8d258070f55668f415b9)
(br 223
(pk 1 0 0x27)
(br 111
(pk 4 11 0x154b91719d0d6d7e56cd73c8ce58f)
(br 105
(pk 1 0 0x1b)
(br 63
(pk 4 8 0x3c3b1ea34075bb1ed72d)
(br 80
(pk 4 13 0x16e7a850a8268da2dae0f2d0add73cd467)
(pk 5 14 0x3d3266fcdfb7727101c1dc28559a4a8d2b2d4770f2d75)))))))))
(pk 5 16 0x2df65ee7b35397b3545babbc7d66a1c9671279bc976c860f))))))))))
(br 136
(pk 0 0 0x0)
(br 110
(pk 0 0 0x0)
(br 145
(br 143
(pk 4 5 0xde715fc683d0ed9b5)
(br 100
(pk 5 13 0x3452e0e8f5e76e9bb5e17f14e28fc4d36bf308cd8f35)
(br 91
(pk 2 1 0x57d4d)
(br 120
(pk 4 8 0x1e71a3383c8dc4feb735)
(br 202
(pk 3 4 0x5b99efd6e0992f93)
(br 166
(pk 2 2 0xc97119)
(br 88
(pk 4 9 0x35018ff234db152ecab4537c9)
(br 199
(pk 3 2 0x19ef44a9f)
(br 85
(pk 2 2 0x1377135)
(br 185
(pk 2 1 0xd135)
(br 155
(pk 3 2 0x4b13b771)
(br 89
(pk 3 4 0x40addbce3ee3d)
(br 87
(pk 4 8 0x36deff9a8cd3f4ed020f)
(pk 5 13 0x671609a6e272cdceca99e2496793c98e30a0d9740f237dd18df2e4ddffd1))))))))))))))
(br 79
(pk 0 0 0x0)
(br 120
(pk 2 1 0x1b69f)
(br 207
(pk 1 0 0x393)
(br 212
(pk 5 17 0x9bcf9704d3b234bed78c9696fbb92d28532519ca2c2a7f)
(br 174
(pk 5 18 0x19c5dd35358a71c9438cb4919ca147f9fc2adeff8bedf)
(br 105
(pk 5 15 0x2350ad5a2d79dc86aa4676fbfe2fa54253ed3)
(br 89
(pk 1 0 0x35)
(br 106
(br 85
(pk 1 0 0x7b)
(br 163
(br 74
(pk 0 0 0x0)
(br 118
(pk 3 4 0x10706d03317447d)
(br 90
(pk 0 0 0x0)
(br 77
(pk 4 13 0x2547abc45e456cf258a81c69dcc203e43)
(pk 5 9 0x1ed3137fc79707807c99a714abb71b925499)))))
(br 181
(pk 4 11 0x3b6352e4af75f8cd3755c972687)
(br 199
(pk 0 0 0x0)
(br 100
(pk 0 0 0x0)
(br 119
(br 111
(pk 1 0 0x5d)
(br 77
(pk 2 1 0x753d)
(br 82
(pk 4 8 0xd29b975163d438672e7277edb)
(pk 5 20 0x5eed1feafb14034ddf645da28b6e9fd0fb4a9a7843632d78dfa623a8633b5d4d5d))))
(pk 0 0 0x0)))))))
(br 85
(pk 0 0 0x0)
(br 77
(pk 0 0 0x0)
(br 87
(pk 0 0 0x0)
(br 88
(pk 0 0 0x0)
(br 119
(br 118
(br 70
(pk 1 0 0x4d)
(br 205
(pk 2 1 0x2b25d)
(br 202
(pk 1 0 0x11d)
(br 198
(pk 3 5 0x1e5d38b1cc2bf)
(pk 5 10 0x671ad9d48325fee19e399f1d17470f4c2f85f37a233f1d9519b6dee0f076fcbf87)))))
(pk 0 0 0x0))
(pk 0 0 0x0))))))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState 279 (0x8030100140000000000000000000000000000000, 0x40249609e00000000000000000000000000000000) :=
(br 117
(br 136
chunk0
(br 118
chunk1
(br 115
(br 174
chunk2
chunk3)
(br 100
chunk4
chunk5))))
(br 122
(br 115
chunk6
chunk7)
(br 157
(br 102
chunk8
chunk9)
(br 167
chunk10
(br 109
chunk11
(br 123
chunk12
chunk13))))))

theorem result : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  · exact close_prescribed hq (not_goal ha) closedAll

end OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 :=
  OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2.result

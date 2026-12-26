import OMAReductions.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1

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
private theorem chunk0 : ClosedState 279 (0x200008032000140600000000000000000000000000000, 0x802249789e04000000000000000000000000000000) :=
(br 81
(pk 5 19 0xaea5f8bad5dc42a798a836b5e732e3775269fddb1ed359c62d64554aa9)
(br 115
(br 165
(pk 5 10 0x712b02eda2c12d7215b0e3cb4584156bc0e9fbcecd)
(br 73
(pk 4 6 0x51eda48ac29c5a2c54ef)
(br 105
(pk 2 1 0x17cd1)
(br 171
(pk 3 2 0x9bc45fa5)
(br 101
(pk 4 6 0x328f29a14d15f5949)
(br 191
(pk 1 0 0xad)
(br 83
(pk 5 16 0x2fb154aaf0ba0ef27e94ab92731e429d4f3480887344662b)
(pk 4 10 0x15a6e2bce21dd561ba2948a8f496de479a5))))))))
(br 158
(pk 3 5 0x29f9d10e5b16f3679)
(br 70
(pk 4 11 0x2cade2aec7b51a9ebb9d6b7b1a2d52a1)
(br 171
(pk 3 2 0x1960cbb5f)
(br 109
(pk 3 4 0x5ee5bcac627)
(br 155
(pk 4 8 0x9a2e6f2183ebbbee8321)
(br 203
(pk 1 0 0xaf)
(br 219
(pk 4 10 0xdb65e2f3925c593553ad6eeabba97)
(br 143
(pk 4 10 0x1060b9a5b0151c5564f2626507b7)
(pk 5 17 0xcd90a0c9a5b7dccea78299ec53ee42a33794dc4d3ae417cd9733f862c35b9253e9729727)))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunk1 : ClosedState 279 (0x200008032000140200001000000000000000000000000, 0x802249789e04400000000000000000000000000000) :=
(br 166
(pk 5 14 0x3b2f9870b8a8a5a38a3b4b6ad0eece1d95a48ff9a14d127d5253)
(br 146
(pk 4 8 0x61548bc7654ad89f54b36ddf494a4e6d81)
(br 171
(pk 3 6 0x1471528acb1d4a99)
(br 91
(br 218
(pk 4 11 0x3a26cda6e22f0c1dc779c568366a65f7)
(pk 5 12 0x7c571d8ca798769bb29470b37929f061bb88e825e683a562fa9892ebe6f7abf85))
(br 94
(pk 5 11 0x56c90faecdefa49f6e444a3ed4c92734939b)
(br 82
(pk 3 2 0xf3d287c934f)
(br 92
(pk 2 1 0x2ed)
(br 174
(br 123
(pk 4 7 0x1b4bf2472fbd2b884746b26f)
(br 102
(pk 0 0 0x0)
(br 136
(pk 4 10 0x3ad0653477aab239518ddf74915)
(br 109
(pk 3 5 0x37405e77dcdbea45)
(br 182
(pk 4 6 0x97065ccb63fdd83e23)
(pk 5 12 0xab345aefa4cf23bcf4e51b707c4e38a269522f18e906da025deb2ca68a8f241d5b))))))
(pk 4 12 0xeaed4f2db723b34516c241e694dea6f)))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunk2 : ClosedState 279 (0x2000000000200008032000140200000000000000000000000000000, 0x802249789e04400001000000000000000000000000) :=
(br 146
(br 165
(pk 3 3 0x1f66139ee8b)
(br 120
(pk 1 0 0xa1)
(br 94
(pk 5 11 0x896c5ee2f397cc24e61a1050083927b493a9)
(br 174
(pk 2 1 0xfb6d)
(pk 5 15 0x126436134a8e2f03aed525d9b4aa7788d6f428b2d7060237a896b0279aae5aca2cd27)))))
(br 125
(br 156
(pk 1 0 0x51)
(br 120
(pk 1 0 0x71)
(br 41
(pk 3 2 0xab618ec9)
(br 110
(pk 0 0 0x0)
(br 112
(pk 5 10 0xe8283aa25b53dd68b394140e2e45e2814ac9cdf7)
(br 136
(pk 1 0 0x49)
(br 87
(pk 3 3 0x7161745fd)
(pk 5 18 0x315e730e483eaf34ba4f2ab02f45b44e15fe96c92cf88b2339273548bfc4fbe1))))))))
(br 160
(br 123
(pk 5 8 0x1323dc266f4ce10bf66c66d5317c4e9957c5875cd)
(br 71
(pk 3 4 0x149a2d9a53)
(br 51
(pk 4 6 0xd39bc795724d28dea6d771)
(br 91
(pk 4 9 0x3fac2214efce9940a4c71bf57cde99)
(br 116
(pk 1 0 0x65)
(br 215
(pk 1 0 0x1e7)
(br 41
(pk 2 1 0x1ce1)
(br 223
(pk 1 0 0x1d)
(br 87
(pk 2 1 0x611d)
(pk 5 17 0x1b9bf5f497cb6cff80a4d56b23a4f972371baae2fd1d2ba496ce45467c56bf9bd24b9a563))))))))))
(br 165
(pk 2 2 0x16fb307)
(br 120
(pk 4 8 0x24f5a5b5799f637dc4ea1)
(br 156
(br 116
(pk 0 0 0x0)
(pk 5 13 0xe30621db444fe711d04d9a67acecc1300c1add7bb08fead344c2de3456d8c838b6685))
(br 174
(br 204
(pk 3 3 0x29e03f6bde0c5f5b)
(br 84
(pk 5 8 0x13535fc76afadf3bec13335bc1ade4b7bb3ed675b)
(br 72
(pk 5 11 0x3a5f00d29bc5ee0f6775ac6fba2c43532df34c783)
(br 102
(pk 2 1 0x19a14e1)
(br 182
(pk 2 1 0x3081)
(br 80
(pk 4 9 0x297f15458bc0ea3e12facebb)
(br 112
(pk 2 1 0x6fb9)
(br 185
(pk 4 13 0x5f568598acb95dace073ad2a944d155b722f)
(pk 5 12 0x1078446a51d404542305256bb01ece1553c3aeb5e710a18c2552f17d8402138b)))))))))
(pk 5 10 0x2e542db4ab23694dfc744386f74b1d5cbb3f952bce3420a534eb55ecf))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunk3 : ClosedState 279 (0x200008032000140200000000000000000000000000000, 0x2000000000000802249789e04400001000000000000000000000000) :=
(br 184
(br 115
(br 171
(pk 2 1 0x8323)
(br 125
(pk 2 1 0x18a51)
(br 231
(pk 2 1 0x11be9)
(br 143
(pk 2 2 0x494d6b7)
(br 165
(pk 3 2 0x1fcbd8afd)
(br 80
(pk 3 3 0xa39a2da5f)
(br 197
(pk 4 9 0x8b2fb19fd9a27289752e607)
(pk 5 13 0x2850268b690c0e5f02623bbb4e15518f1014ad44cd2f90ca2cb7e8c575))))))))
(br 120
(pk 3 2 0x3ad2b4227)
(br 196
(pk 4 11 0x2dc945a856e5175aa929b1db62b)
(br 136
(pk 4 10 0x54fda84636e071793e170ae6df4bad)
(br 143
(pk 2 1 0x50a185)
(br 165
(pk 0 0 0x0)
(br 183
(pk 2 2 0x147627)
(pk 5 14 0x5b5ba2c0b10a1573ab70cf26222e0771027b4cd652709d7d523787c39f23a1))))))))
(br 74
(br 239
(br 187
(pk 5 11 0xb6c5476e4a3f5a2b914c97c0b9b029b845a27f)
(br 146
(pk 1 0 0x83)
(br 109
(pk 2 1 0x53c8b1)
(br 196
(pk 3 6 0x57dc98b1cfe5f05)
(pk 5 17 0x22ab57052b5e18bd16696133c43d782ea9025910eaba78dcfec6a1)))))
(br 261
(br 88
(pk 5 16 0x311d7fc262dc32fa941f01d5c0fad80bad53c2bc349888b6d1)
(br 115
(pk 5 11 0x2f3b02b766842dc3c25f53ccbd68265b0aa1)
(br 125
(pk 2 1 0x4eaf)
(br 143
(pk 2 1 0x18657)
(pk 5 17 0x298a1a77e57abe969cc76f2fa64a7d933c629f3fb1a8457053394f19daea1a50ce1727)))))
(br 88
(pk 4 10 0x7559a5f3449f0bbc32b526227f)
(br 175
(pk 2 2 0xcda9e5b)
(br 171
(pk 3 2 0x19c2598bb9)
(br 146
(pk 2 1 0x19a83)
(br 94
(pk 2 1 0xc385)
(br 82
(pk 1 0 0xcd)
(br 193
(pk 2 1 0x14a43)
(br 180
(pk 4 14 0x3368359158858e1d3540e2f6169df4aceb7)
(pk 5 12 0x61830ab3bd56e09a641ddc8fe0737f5a0557af8140fe703b956e939b3156e0ad1)))))))))))
(br 90
(pk 0 0 0x0)
(br 63
(br 199
(pk 0 0 0x0)
(br 175
(pk 4 8 0x18855b1daf7548143f48453f0d9b6d)
(br 239
(br 160
(pk 5 16 0x28ec32db1975ea9bd649ad73a5dd58d241349745add77fb7dcabdb)
(pk 5 13 0x21bade2b70aabd7ccb9b55816c99ac45f7f17fe92499a2ab66716e941d8517))
(br 160
(br 123
(pk 4 8 0xcab2379d43dde7dab7637dd3217)
(br 109
(pk 4 8 0x41faff59fa7f7ce14aafd90a4a65f7)
(br 165
(pk 1 0 0x6d)
(br 116
(pk 1 0 0x21)
(br 207
(pk 4 6 0x8b5eeb732852fbfa23)
(pk 5 9 0x77fab6d982815bccbb61d2e4f68df6e28e136d49b363ff11daf8b7e7))))))
(br 94
(pk 3 4 0xa9359d5ecd)
(br 165
(pk 3 4 0xebce7f27c33ed)
(br 187
(pk 5 14 0x52e4abeb4be0eed33d8c9f7d8be54cdf517dbc44fe99)
(br 146
(pk 0 0 0x0)
(br 203
(pk 2 1 0xe3e7)
(br 208
(pk 1 0 0x57)
(br 155
(pk 2 2 0x610385)
(br 183
(pk 2 1 0x3459d)
(br 102
(pk 2 1 0x22f685)
(br 176
(pk 3 3 0x20fce234ef43)
(br 214
(pk 4 9 0x2198779c358ea0a5f268267f)
(pk 5 8 0x368bd9baf612b50ccdf860a85924ef098a2dbe715e865f8b))))))))))))))))
(br 136
(pk 4 7 0xc49f592b8dd56eb59b)
(br 143
(pk 3 5 0x7f2f8779b27d0643)
(br 196
(pk 3 6 0x1b66757b36fa4149f)
(br 193
(pk 3 5 0x28a48290d4ad7)
(pk 5 12 0x57d1c173b5490c879d348bd7733c9fd70287c17ab077e1a2d7c6342a5)))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunk4 : ClosedState 279 (0x80040008032000140210000000000000000000000000000, 0x200802249789e04000000000000000000000000000000) :=
(br 125
(pk 5 18 0x791cb1c1f52e108c9fdc219f8947ae1e91745ca07ef6ab308aab65d4357bbee37)
(br 118
(pk 5 13 0x76fb9554a35ec871563228adb6a15dcc75c906f2347e9)
(br 94
(pk 5 10 0x214efc70ecce65c5663a216218e5c232fdb39b34df4f32d90cfb60da118e776b)
(br 101
(pk 5 11 0x32b16e977ad63718bc87b192298a540734575172deab)
(br 102
(pk 4 8 0x1b963d3c32761ddee515acdc99c4379)
(br 100
(pk 4 7 0x74f2cafa48a62a7b3f)
(br 197
(pk 5 22 0xce87fc14bcece6217750d35a451edb9595ddae6562d3c56bdbee5d56b1d467)
(br 110
(pk 2 1 0x4379)
(br 90
(pk 3 4 0x1f72e75ca1a5c75)
(br 88
(pk 3 4 0x6503bee7963)
(br 160
(pk 1 0 0x1f7)
(br 105
(pk 1 0 0x1b9)
(br 62
(pk 2 1 0x1f62b)
(br 95
(pk 5 14 0xa10c8745eef3b92f656087dc91e2afd2d914c383e2243596e484dc8ff88614947f7086f34f)
(pk 3 3 0x6e4740e23)))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunk5 : ClosedState 279 (0x80040008032000160200000000000000000000000000000, 0x200802249789e04010000000000000000000000000000) :=
(br 113
(pk 4 11 0x25298ea43754438ed846efbaeed7)
(br 83
(pk 2 2 0x3a58645)
(br 110
(pk 1 0 0xab)
(br 136
(pk 2 1 0x7579)
(br 115
(pk 5 14 0x3cf5a7d10e33288a85574d1558a3849ccbaaeed7)
(pk 5 11 0x2ef5baef55dcdabe6d338ad19db4f4baa2ea3054ad4410ca92b448997524cc515b))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunk6 : ClosedState 279 (0x80040008032000140200000000002000000000000000000, 0x200802249789e24010000000000000000000000000000) :=
(br 113
(pk 4 11 0x7917a132c95b6dafa4abea8ea433446e6f)
(br 102
(br 134
(pk 3 2 0xdd5663c9)
(br 118
(pk 2 1 0x5d71)
(br 98
(pk 2 1 0xc7fbc9)
(pk 5 12 0x2bf64aa35e9b57253de48a63e330a75b624b338b833d68fbc73caf721ad637632e54bf1))))
(br 146
(br 123
(pk 0 0 0x0)
(br 119
(pk 2 1 0x7495)
(pk 5 16 0xa392fb6b9e968a4b6283bd536958871a3645cd741d495de1712477e936cbfc45d45)))
(br 212
(br 118
(pk 3 5 0x688e914565be2a3)
(br 83
(pk 4 12 0xa36d8dde7d38d7b8dc8a5107c9d5fa5b49)
(br 115
(pk 5 10 0x1cc9db73b6afa4b310e46e765b097e96331a8bad)
(br 165
(pk 1 0 0x49)
(pk 5 14 0x35522955596c7568a8c6ea1fb75a0a4eb544ab638b8421d5cfb628dac515d4931331d9)))))
(br 165
(pk 2 2 0x12db4a29)
(br 91
(br 188
(pk 3 6 0xab28b398875ee2aa3)
(br 213
(pk 3 4 0x1489628a53a13c75)
(br 155
(pk 2 2 0x1c4b61d)
(br 72
(pk 1 0 0x59)
(br 83
(pk 4 7 0x1d629c33acc752db6d4f)
(pk 5 13 0x1c321bee2a7dd44b5a75b6ce91514e13c2b5d450ed116c7f3726650e39bae716cecda4a75))))))
(br 234
(pk 5 17 0x1d2ee3b8a9ecb156b93a1705cb77b12e347aa2b13a5d4531f7207e8c2bab)
(pk 4 6 0x14f6a8a1b3f835fbd2c3ad183e45))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunk7 : ClosedState 279 (0x80040008032000140200000000000000000000000000000, 0x200802249789e24010000000002000000000000000000) :=
(br 216
(br 113
(pk 4 9 0x12ed88456c46e5cb72fb8ea43)
(br 146
(pk 5 14 0x77ee67c7e9274c3aefb36e50aa292484cab622bd2b24967f170ccc7192285faa51)
(br 58
(br 212
(pk 5 11 0x9376be2ada495b30978b9fd20fa0c15bb6265cb076f7)
(pk 5 15 0x12f1b6de769d56dcb096faa69cea65fa46e925115))
(br 118
(pk 2 2 0xdb5f59)
(br 165
(pk 2 1 0x76d)
(br 91
(br 155
(pk 2 1 0xb2d7)
(br 212
(pk 5 12 0x1d8ebaae2452d6e22eab38adbeed73fb6c1f)
(pk 5 10 0x1ef023a98d7c4ab259ea9d5558e854c56c1d31cab1a88563861917)))
(pk 4 8 0x17b1e5491b975c4753addb)))))))
(br 99
(br 134
(pk 5 14 0x1ff294cde2b53c66fb5596b2cd5b1fdcbd13cb98bef5bdd7b71)
(br 136
(pk 3 4 0x56ab3d2156f59)
(br 98
(pk 5 15 0x652995ac71eca1d56fb2f76c29a1af8adb22f9d4ab2b1b8dd0171fa4db6f)
(br 118
(pk 2 1 0x1b7f7)
(br 94
(pk 5 15 0x3e9a3b10d6d3b35c4c38f38e235ac44fa468f204beb26f)
(br 83
(pk 0 0 0x0)
(br 114
(pk 1 0 0x2f7)
(br 74
(pk 4 7 0x563a5de373790df73ee3725)
(br 121
(pk 4 6 0xcf639d261e51bc4a2ac7f7329bef7)
(pk 5 9 0x62c31e7ee5d2d9977df28f3b67dc2a4ea8b6fec1dab24f6f))))))))))
(br 202
(br 235
(pk 3 3 0x63c71d4b9)
(br 213
(pk 3 3 0xab1f5d7b)
(br 155
(pk 2 1 0xda25)
(br 118
(pk 2 1 0x3ce5)
(pk 5 11 0x1d75ada5316b53344959a0703fe753b512f9bd7b15b3f63655d1e69e038df89e7c7)))))
(br 34
(br 113
(pk 4 11 0x146420b92e52756556d72e4756e5f7)
(br 242
(br 123
(pk 3 3 0x63379579467)
(br 146
(pk 5 9 0x1d7f1d8438fe3bae6b9ed65a7064be6f1cbced3dee155d71)
(br 119
(pk 4 9 0x1d6f558ca66f15b5c7553df7)
(br 114
(pk 4 8 0xa38eb1d6b7dd4f1d5962b)
(br 194
(pk 4 9 0xbddd6b68a9d5caad7b7515a9ecd)
(br 98
(pk 4 9 0x6dce79d6d568a8884b0b94cde2b)
(br 223
(pk 2 2 0x1b506a3)
(br 110
(pk 2 1 0xad0fed)
(br 74
(pk 4 8 0x2b59ad38eabddae1d67331)
(pk 5 10 0xaed10ab5d69958ede5365b79975f1d42597262dc8948c5f2b))))))))))
(br 155
(pk 3 3 0xf5ca6f71)
(br 87
(pk 3 5 0x65299ef1d53c2e2b)
(br 92
(pk 4 9 0x716d83e679fd8eab6375a6351)
(br 95
(pk 5 12 0x2e461d237f62931633ab646726ba1312fb636ab6ac13ca86707)
(pk 4 6 0xe225ed80ff4bee33944bd6f)))))))
(br 155
(pk 3 5 0x17b631b85655961d)
(br 123
(pk 4 8 0xb585d135ecb5ff476fbb28de67)
(br 118
(pk 4 5 0x2ebf8ed1946bb957b59)
(br 143
(pk 4 9 0x6475aebd1d9758c55566f)
(br 113
(pk 1 0 0x65)
(br 121
(pk 4 10 0x279b9d4a9ed958aa366989754207)
(br 55
(pk 5 7 0x63651d1bfe65df76d7e84bea633ce3a17a783a5337)
(br 95
(pk 2 1 0x2f5)
(br 105
(pk 1 0 0x19)
(br 81
(pk 1 0 0x19)
(br 102
(pk 3 2 0x36f6d3d6b)
(br 94
(pk 2 1 0x1f4975)
(br 119
(pk 4 14 0x11953ab14a6ea8ac0e7f0965cd46b2fa56b)
(pk 5 10 0xfbfbb6cfe3ee13a8755d0744f17be90dd751f573))))))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunk8 : ClosedState 279 (0x80100008032000140200000000000000000000000000000, 0x240802249789e04000000000000000000000000000000) :=
(br 119
(br 105
(pk 1 0 0x16b)
(br 136
(pk 1 0 0xd1)
(br 143
(pk 0 0 0x0)
(br 83
(pk 1 0 0x6f)
(br 113
(pk 0 0 0x0)
(br 55
(pk 1 0 0xdb)
(pk 5 21 0x1246713e4a21344a29496de75ddaefbe6c5f7f7cb6cc5322b2a19e778676f1d675619d75)))))))
(br 146
(br 134
(pk 4 10 0x329bc66bda48893e3da4cae83)
(br 102
(pk 2 2 0x142da5b)
(br 101
(pk 1 0 0x7f)
(br 200
(pk 3 5 0x2ec5e4bed469def5)
(br 156
(pk 1 0 0x7f)
(br 183
(pk 1 0 0x27)
(br 98
(pk 2 1 0x23235f)
(br 71
(pk 1 0 0x15)
(br 99
(pk 4 10 0x1dcdb5c34d2bf4beda30c5df6a1)
(pk 5 11 0xbf94be0e9dbce8330e460bb171518d1bd8c5235e8f65d51))))))))))
(br 102
(br 134
(pk 3 4 0x18efafb5acc75b)
(br 155
(pk 3 5 0x1b532a313b2cd1)
(br 160
(pk 3 3 0x2fc964a7da5b)
(br 100
(pk 3 3 0x1771c7b49)
(br 64
(pk 4 14 0x15d4f6d0b9ba5d453a3bc438e48ac62775afb)
(br 185
(pk 3 3 0x6e5e39a2fb)
(br 94
(pk 4 10 0x17cec354d2532da9312b1887)
(pk 5 11 0x92f1c4fbe88755945f78e5f0964349945f6a3e230eae3eced77129972da233ac3ed))))))))
(br 113
(pk 5 11 0xfb9556feb2c8663af8a61492714dbf6688cac62ec73a53bc868351)
(br 91
(br 116
(pk 3 3 0x172b8ac75)
(br 188
(pk 2 2 0x30e516d)
(pk 5 14 0x636e58e51ab97cc62e331d42b9263ed8763719e29c6778c7ceb6d3bdfc7fbdcda073e95)))
(br 194
(pk 2 1 0x13251)
(br 186
(pk 4 8 0x10cc3baccd2467aff4352694edb)
(br 98
(pk 2 1 0x19fe5)
(pk 5 10 0x17da6cc8db64cd15189fcfd5a04be283448c2e2529b6ab77210c46eb3ce82a759ed99)))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunk9 : ClosedState 279 (0x80000008032000140200000000000000000000000000000, 0x340802249789e04000000000000000000000000000000) :=
(br 160
(br 118
(pk 0 0 0x0)
(br 185
(pk 0 0 0x0)
(br 112
(pk 1 0 0x53)
(br 202
(pk 1 0 0x83)
(br 183
(pk 1 0 0x7d)
(br 91
(pk 2 1 0x25255f)
(br 213
(pk 1 0 0x23)
(br 121
(pk 2 1 0x53d3b1)
(br 87
(pk 1 0 0x49)
(br 200
(pk 1 0 0x15)
(pk 5 17 0x2eda7d5d93ec2f79a5766a91251d9f48e8de928b55ee423ea85995a8339c256da9af7)))))))))))
(br 171
(br 116
(pk 3 4 0x6d33d765f17)
(br 118
(pk 5 14 0x1958b94fe796d98bd6b4e5e3fdddc47d1d10c43eb456c2bea6b2a3)
(br 146
(br 120
(pk 1 0 0x71)
(br 74
(pk 3 6 0x74a77a4b3e8cd8a6f)
(br 112
(pk 2 2 0xcaa651)
(br 123
(pk 3 5 0xf96f3c87565f7)
(pk 5 15 0x6f5f0ae55330e10ed2c5f1d51c21fe8dff25b3117f68559525c982f3bcb75)))))
(br 156
(pk 2 2 0x51316d)
(br 90
(br 112
(pk 1 0 0x1f)
(br 219
(pk 1 0 0x43)
(br 255
(pk 1 0 0xbb)
(br 123
(pk 3 4 0xa667b6bde33)
(br 188
(pk 1 0 0x53)
(br 95
(pk 3 3 0x11d70d56fb53)
(pk 5 11 0x2f536f0c3b9c8621ab423da835dafa0c687584d2cb95666a3b73771cf465b)))))))
(pk 5 13 0x194a25b2362feac9fc1d5f08cbc43a30d10f4e7131ab16722436d6f))))))
(br 163
(br 194
(pk 0 0 0x0)
(br 146
(pk 0 0 0x0)
(br 118
(pk 0 0 0x0)
(br 76
(pk 0 0 0x0)
(br 197
(pk 0 0 0x0)
(br 216
(pk 0 0 0x0)
(br 188
(pk 2 1 0xca53)
(br 212
(pk 0 0 0x0)
(pk 5 19 0x1868379d658cde298d2229b5453a908af78453689c4eadb097edea29abaf443a799bbb)))))))))
(br 118
(br 115
(pk 0 0 0x0)
(br 143
(pk 0 0 0x0)
(br 199
(pk 0 0 0x0)
(br 81
(pk 0 0 0x0)
(br 155
(pk 0 0 0x0)
(br 59
(pk 0 0 0x0)
(br 175
(br 156
(pk 0 0 0x0)
(br 188
(pk 0 0 0x0)
(pk 5 17 0x94ff2baa3654181cfe2acd9e992652e8b833db1d9fcf29486457c443a9704abf4f15547)))
(pk 0 0 0x0))))))))
(br 112
(pk 4 9 0x2e1f2dbe4f4a8d64f966c890c67)
(br 183
(br 121
(pk 0 0 0x0)
(br 202
(pk 2 1 0xd725)
(br 188
(pk 1 0 0x1f)
(pk 5 17 0xdb35e4b18edc7e5953a6d0aa54cf51cbe674e943a4b1d89d760ffd25d13bf67d38e83))))
(br 165
(br 178
(br 90
(pk 2 1 0x37de67)
(br 64
(pk 4 7 0x1e4ce7f1d15635d9154f)
(br 194
(pk 2 1 0x9371)
(br 121
(pk 2 2 0x496db65)
(pk 5 13 0x4a4abb159e72e0b8cf526913a8e11378ac2588d475d97e4c2bab17da233e9e150e8d)))))
(pk 5 17 0xecac74cec7630cf7abdb3aa38aa05c95060b955f095bc512755a9e457607))
(br 156
(pk 4 9 0xc769a2a38c474675e90d0607)
(br 175
(br 188
(pk 4 5 0x3fbb5f3324726dadcd4d06a3)
(br 101
(pk 0 0 0x0)
(br 216
(pk 3 3 0x2b569b71da7)
(br 120
(pk 3 3 0x5d4dc4d1)
(br 185
(pk 2 1 0xe39b)
(br 76
(pk 4 6 0x318aa9e6574a8d3283)
(br 182
(pk 3 5 0xc6deca5f7d9571)
(pk 5 9 0x63aef1df34f1945f36491eca9f7163460cfbb8bed8cde9d0479b62becbe83d7))))))))
(br 102
(pk 3 4 0x2ebd3393a43)
(br 146
(pk 3 3 0x4e9a38a1d)
(br 113
(pk 2 2 0xc692c9d)
(br 202
(pk 3 4 0x64c58e4501)
(br 119
(pk 2 1 0x19b71)
(br 80
(pk 2 1 0x1915)
(br 234
(pk 4 6 0x366e9cd9a4e719a8e5f)
(pk 5 12 0xe93a5d3241de22b6b93ea7af48d5ac51ff731d22e5266e894097bb312312737b9e73)))))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunk10 : ClosedState 279 (0x4000008032000140280000000000000000000000000000, 0x80200802249789e04000000000000000000000000000000) :=
(br 174
(br 193
(br 195
(pk 3 3 0x373454abd)
(br 180
(pk 2 1 0x6683)
(br 158
(pk 3 3 0x1065f612ec4b)
(br 185
(pk 3 4 0x5f5d88de74ef)
(br 202
(pk 3 5 0x46be2a25859ace21)
(br 223
(pk 2 1 0x56a5)
(br 186
(pk 2 1 0x9625)
(pk 5 17 0x79112e65c2bbbf8dd5d56395d676ba0d4769c25b6cce3ff10d619cacc7511fc46cbd696707))))))))
(br 209
(pk 3 5 0x3085985f06a16ccd1)
(br 185
(pk 4 11 0x359b711da8f7615512facedb30ea5)
(br 208
(pk 1 0 0x173)
(br 191
(br 101
(pk 0 0 0x0)
(br 112
(pk 2 1 0x2d683)
(pk 5 13 0x288bfde3f92a94caa5338a3474975ddd69883bc70c397bf9f74a5d03a2c84435f054ced1)))
(br 101
(pk 0 0 0x0)
(br 67
(pk 0 0 0x0)
(br 121
(pk 0 0 0x0)
(pk 5 19 0x194a5a0db93c95a22a17dd997c0eb5a8e62389dfd8a5657da84a2fa429ac74542fa5e8b)))))))))
(br 156
(br 90
(pk 1 0 0xd1)
(br 194
(pk 2 2 0xb6e269)
(br 189
(pk 3 3 0x1b6bc0a84d1)
(br 207
(pk 4 6 0xcf56fe57e575acdbde25)
(pk 5 15 0x5110d295c56db113550784b6ce8875e2188947e4cd688e945c987fcb1281)))))
(br 120
(br 146
(pk 2 1 0x142a5)
(br 158
(pk 1 0 0xc7)
(br 59
(pk 0 0 0x0)
(pk 5 14 0xaf7f717d5de3be6ac1abbcaf1ac03e7389369317e94cf2972c3f88d5aec4af3daca543))))
(br 84
(br 178
(pk 4 5 0x1448d5eb67908cf683)
(br 237
(br 161
(pk 2 1 0xafa57f)
(br 143
(pk 0 0 0x0)
(br 227
(pk 1 0 0x8b)
(br 95
(pk 4 9 0x1f4a2967fccf66d6b1da2d7adc3)
(pk 5 12 0x2d86aac0e3b10d4bf6bd45956a1691a31de0d192854492e2dbc7)))))
(br 255
(pk 3 3 0xcfd5ea1273)
(br 90
(pk 4 10 0x312888be455e73ded16d868647b)
(br 80
(pk 5 14 0x2b96e2228ef2731ec34bf4767f11a5344e2aecd8aca2f9)
(br 171
(pk 4 7 0x7f617d8ac4221ba4bb6251)
(pk 5 14 0xf3b88cd94568ef5e997ecfb5f6db70d6b31156cb5ea53ebf9e7f9)))))))
(br 66
(br 180
(pk 4 7 0x19cd11296bfb57bce9301)
(pk 5 16 0x22f6ca2b628bebe4c38649ccca5e1a136d11ecea8ad284ed52968451344acaf6581))
(br 180
(pk 3 6 0x2d643017ca855e25)
(br 193
(pk 2 1 0xdacb)
(br 207
(pk 1 0 0x7f)
(br 197
(pk 2 1 0xcfd7e1)
(br 211
(pk 1 0 0x187)
(pk 5 18 0x194fefaa5355475d894c4f7dadb46d5b67cc335a4cd10cff257b9cf7b9f1a40eb5a4d5fe7)))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunk11 : ClosedState 279 (0x4000018032000140200000000000000000000000000000, 0x80200802249789e04080000000000000000000000000000) :=
(br 195
(br 199
(pk 0 0 0x0)
(br 178
(pk 2 1 0x19a23)
(br 87
(pk 5 9 0x1f6a5025ff562846489d5cc37f0c172317ebc0ba7)
(pk 5 14 0x94898735566699def5d97357aedbd249d3eaa70ef35133ed75d13cfc42e355455b16c4f))))
(br 178
(pk 4 7 0x1a53596d26f513a8e25)
(br 199
(pk 5 13 0x14433912f8bc6ec6dd65b6d5c32ead3aedf451af)
(br 183
(pk 4 8 0x31cfe63c18cf9d288b6be9301)
(br 211
(pk 5 10 0x5256333e7de7ecb02cbb66dc94994423af2bdb7e184e90b4e7d69)
(br 197
(pk 4 9 0xac38b8ce8327e5f348bda77d)
(br 163
(pk 5 12 0x23c28327c95766de9cdb4366cc45f6925237afadb2c5fcd)
(br 67
(pk 3 5 0x1725375c5e18f7)
(br 101
(pk 4 13 0x92fe26de1b7262932f895966b09e4561)
(pk 5 15 0x24e502bb3749d09ecd5b6cdf722b0b8a4b99a056397c456df72e4c417af5126b01d7))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunk12 : ClosedState 279 (0x4000008032000140200000000000000000000000000000, 0x80200812249789e04080000000000000000000000000000) :=
(br 178
(br 121
(pk 4 8 0x366f913808f9c751549884f42af)
(br 109
(br 183
(pk 2 1 0xa2f9)
(br 94
(pk 3 2 0x6237894267)
(pk 5 16 0x153c9c5bc67bfb133c14baa4f93f4de7908d3f10a8e9de3f99c512ae91beac6f33)))
(br 98
(pk 2 1 0x5495)
(br 110
(pk 1 0 0x19b)
(br 102
(pk 4 9 0x5499c251aa5cd17d90ca2930ced5)
(pk 5 12 0x49e30d9351f966aa423a1189ee54ca68b54f950b89887c920fed8dbf5ab1468e63cef))))))
(br 79
(br 118
(br 109
(pk 1 0 0x65)
(br 158
(pk 2 2 0x3e4f23b)
(br 223
(pk 2 1 0x7ad)
(br 175
(pk 3 2 0x32bfb6a1)
(br 166
(pk 2 1 0x20da7)
(br 203
(pk 1 0 0x6f)
(pk 5 13 0x1c44b9b129cee25b34acf9a1af9418bf422da9ff4ef1367969d3586b1be4049c63852f)))))))
(br 121
(pk 5 11 0x31dd685a1c7831d24a4f81d9a5299c0add06938a3f2af)
(br 90
(pk 5 9 0x67f65557f6353bdf215a10166345d95761fbdb291456f390cd13dc6e83)
(br 109
(pk 5 12 0x1e64950ce6645615b10b18664e37fd8c3d58e9ca49d7)
(br 196
(pk 0 0 0x0)
(br 88
(pk 3 2 0xd0534e9f)
(br 58
(pk 2 1 0xbe6f)
(br 110
(pk 2 2 0x9f1d59b)
(br 194
(pk 3 4 0x4528985a2cabb)
(br 105
(pk 4 6 0x55f433dd98abc1f71)
(br 101
(pk 4 4 0x1727cfafb0ce150b9d)
(br 218
(pk 1 0 0x9f)
(br 100
(br 92
(pk 3 6 0x1d4ce6ebad27d5ed7)
(br 87
(pk 1 0 0x49)
(br 143
(pk 1 0 0x43)
(pk 5 15 0x3c8edf262678642e1e534c729273649059d0a7caf45252398bff73740579510ce3327))))
(pk 4 9 0x64ce22fb795788ce979da7))))))))))))))
(br 88
(br 98
(br 125
(pk 1 0 0x15)
(br 76
(pk 2 1 0x2e45)
(br 109
(pk 4 6 0x5e211f387fc4e6237)
(pk 5 12 0x57ed248bed242b18baa28ac02c457a6a75942e4963899d6f1))))
(br 109
(pk 3 4 0x5dbd953e210a85)
(br 90
(br 100
(pk 1 0 0xfb)
(br 125
(pk 1 0 0x49)
(br 91
(pk 2 2 0xc4aedb)
(br 123
(pk 2 1 0x37ab85)
(br 175
(pk 4 5 0xe7176205bb2f81cd1)
(pk 5 16 0x29662fa9de8b1f7354bbeee2f0cc2211b8d7c83684e732c181402355c7d27))))))
(pk 5 13 0x34ca5d736e90baec359d5783a84751e59cdb6bdb1b3a6f055f2f6cf))))
(br 123
(pk 5 12 0x2bd5bdbeccf27d4a5761b0be4b630ebca5a1)
(br 119
(pk 5 13 0x669f49428cfad9a5f20f8fb9b03f523379daf33c9f75ac3)
(br 61
(br 223
(pk 5 13 0x659bdf5165cdb6171f5155e13c7d07df2cd9733a5a2eb54227)
(br 196
(pk 5 11 0xbd3f93ec7277a972fec04155292a1571955e4c27bd866db68915a7)
(br 99
(pk 5 10 0x19b0f894159a49ae6158b16ebc6f211d3290a95fad)
(br 87
(pk 2 1 0x1f6db)
(br 71
(pk 1 0 0xfb)
(br 163
(pk 5 16 0x36c28ecd22766c8666e58f6bba940fad9c7ad1d35ebdaf5a7)
(pk 4 9 0xdb198554a53fd9f6b6eb44e2f)))))))
(pk 5 14 0xa5949b9357b66d8e3360b955ccf2957a8a75b965f16c4f2974ebb876d1)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunk13 : ClosedState 279 (0x20000040008032000140200000000000000000000000000000, 0x84200802249789e04000000000000000000000000000000) :=
(br 136
(br 114
(pk 3 2 0x6eaf949d)
(br 115
(pk 5 7 0x294ea2bfb19b88866e611378b5c6eae2fe3)
(br 163
(br 119
(pk 2 1 0x865f)
(br 112
(pk 3 3 0x20c4b7de5)
(br 118
(pk 3 3 0x2cf2bce2b)
(pk 5 15 0x1cd7aefd88765d9cc5dab18d77ad18838bbd53adc535a2fee46f1b9ec2b378b8defba3))))
(br 205
(pk 1 0 0x9d)
(br 79
(pk 2 2 0x1583e6f)
(br 195
(pk 2 1 0x11e7e1f)
(pk 5 15 0x75a6f79d4a619728b0ac8c0e170ea4390c0ace3aa06bfecfbd72ad4a9d20eec1f22d73)))))))
(br 71
(pk 4 10 0xd07df62b2eb2d166f7d20251)
(br 175
(pk 5 14 0xd101fb11b1c8b2dcef2e65efb3633ec69f423e20d2dd782eba34b83)
(br 196
(br 81
(pk 1 0 0x3ad)
(br 183
(pk 1 0 0x25)
(br 112
(pk 3 4 0x9abdcc728c44b)
(br 105
(pk 1 0 0xfb)
(br 113
(pk 0 0 0x0)
(br 115
(br 227
(pk 1 0 0x2b)
(br 92
(pk 2 2 0x2adf4bad)
(br 143
(pk 2 1 0x617f)
(pk 5 17 0x30bf842059f82910e613381c866898f9abb28be915a21015eebb372f888443fab70d9))))
(pk 2 1 0x71a5)))))))
(br 143
(br 105
(pk 4 9 0x21df446225f452187556f5)
(pk 5 15 0xe9862b65118872e82fd1e20b999c514a2b22d9b994a803b36159d7))
(br 115
(br 191
(br 112
(pk 0 0 0x0)
(br 166
(pk 0 0 0x0)
(pk 5 15 0x10a76ea65cd0eb90dcc3ddab5ef56aad8ea3acb666b33caf731ea8677778d7a55cc5590958b943)))
(br 165
(pk 4 7 0xbb3eaee39012f9b32563)
(br 227
(pk 1 0 0x67)
(br 41
(pk 3 4 0x1f634befbfd17af7)
(br 31
(pk 5 8 0x1e5c4fe192e833fb0b9874ad77d79d6b57af70c8bcf763)
(br 195
(pk 3 2 0xdcb7b31bf9f)
(br 207
(pk 3 3 0x15d8cbad7)
(pk 5 9 0x1d17d894af5b1179c5f316cc2bff4889408be5b3dd161b3cd1b84cb6c6e225bb))))))))
(br 118
(pk 3 2 0x3379a425b)
(br 224
(pk 4 6 0xcb64de6352bf95d8e8b)
(br 206
(pk 5 11 0x6ccc203efc66f3d55ace8b8bf9a5130bcace2245dd9ef5b)
(br 205
(pk 0 0 0x0)
(br 227
(pk 4 10 0xb6c2432ba970d52b5c328b71)
(br 88
(pk 4 10 0x2f68b79df4bd4259acdc5f615027d)
(br 80
(pk 1 0 0x15)
(br 91
(br 241
(pk 4 11 0x2ac6caa39ce372184b34b6b9a25f)
(br 79
(pk 3 3 0xb5adbced7)
(br 109
(pk 2 1 0x655b)
(pk 5 18 0x18e4207173105ebdb90a9d470c2de748ccb4b96b7a42abf9e76b315f5c21ecaf63763))))
(pk 5 16 0x1449d0d59d475dd761665af34e7210d5eca2c6391f575e77117)))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunk14 : ClosedState 279 (0x20000000008032000140200000000000000000000000000000, 0x84240802249789e04000000000000000000000000000000) :=
(br 176
(br 115
(br 161
(pk 3 4 0x4b21b1cbebb)
(br 105
(pk 2 1 0x717d)
(br 165
(pk 5 17 0x1157b2d4afe0779f638eac52e9398cc562a3731fa257)
(br 186
(pk 3 5 0x252d9a4cf9f78a33)
(br 194
(pk 2 1 0x18a23)
(br 184
(pk 0 0 0x0)
(br 198
(pk 2 1 0xaf43)
(br 228
(pk 4 9 0xa5344ae376e556cab5895fd)
(br 134
(pk 3 5 0x653f98868ceab)
(br 195
(pk 1 0 0xaf)
(br 202
(pk 2 2 0xc2fa5b)
(br 206
(pk 0 0 0x0)
(br 57
(pk 5 16 0x72cdb887fcc44385ce71134a4d5e46b5aad94cbc7)
(pk 4 9 0x1565231d35e2219e4c66ab288d1c7))))))))))))))
(br 118
(pk 5 17 0x1a2dee221d6b7d3fbee83150d2ba9547579941de75ec67)
(br 123
(pk 4 9 0x3337b1bec6e2dab86e7dab3ad8305e94e7)
(br 146
(pk 5 14 0x1bdaa99f2e6b6fa59741867c9ba57dcba1945af6c627)
(br 109
(pk 5 13 0x2ae9e8355e55ad977c99f2e6b62fa74b59d5e7038ae2a3327c35f7ae21)
(br 98
(pk 2 2 0x18daefb)
(br 100
(pk 4 7 0x3ef1c93cdabc5fb58946f4f9f6d1)
(br 119
(pk 2 1 0xab6f)
(br 125
(pk 3 6 0xae072ea64be1a37)
(br 96
(pk 1 0 0x25)
(br 113
(pk 1 0 0x57)
(br 160
(pk 2 1 0x43b957)
(br 62
(pk 2 1 0x10e57)
(br 110
(pk 4 6 0x10d8e0743a7aadae99)
(br 116
(pk 1 0 0x57)
(br 87
(pk 3 5 0x18794ba4fbcefb)
(pk 5 12 0x1143038deb6a795a6b45528f724dcaab571cebe0d71171f78cbef38849f2db1)))))))))))))))))
(br 184
(pk 2 1 0x1f68b)
(br 118
(pk 1 0 0xaf)
(br 163
(pk 2 2 0x11d7be9)
(br 185
(br 183
(pk 0 0 0x0)
(pk 5 20 0x5f21bfa6f0d35425b72371870e9aaa86377f5917f36cfd9d08b5e46016789422d1638ce07))
(br 180
(br 206
(pk 4 5 0xa3f6346fb5be4865f)
(br 146
(pk 3 2 0xa513bff1)
(br 158
(pk 0 0 0x0)
(br 69
(pk 5 14 0x6933ecfc5ecd97bdac7b94547615ec436f2afe58e07)
(br 161
(pk 3 4 0xc41f59c4643)
(br 113
(pk 2 1 0x1751)
(br 125
(pk 1 0 0x5f)
(br 90
(pk 4 11 0xbefeaa57b8ab5c8a2abec5f621a43)
(pk 5 13 0x16b4188d7bdacdd7f1d51aa4a2333fa344671fbaf2bec81c621f)))))))))
(pk 4 8 0x29ed70d13b163895ea1f)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunk15 : ClosedState 279 (0x8008032000140200000000000000000000000000000, 0x20084200802249789e04000000000000000000000000000000) :=
(br 123
(br 112
(pk 2 2 0x19a0aa5)
(br 114
(pk 2 1 0x56fb)
(br 188
(pk 3 5 0x19d3bcd55ec4aa5)
(pk 5 16 0x98ac90ea958c44542b3f0d693128de670ceb9368a96d9bf22dcef126ec57c45baf))))
(br 109
(br 161
(pk 2 2 0x19ea5e7)
(br 188
(pk 2 1 0x5fbb2f)
(br 71
(pk 5 16 0x1f752cd7a525cc365fded749bce272e88454bde9765)
(br 203
(pk 3 3 0x4afbb2bb22af)
(br 213
(pk 3 5 0xfb5b92db526cd)
(pk 5 12 0x19489f59fafaec5b73f25c5efe2a13f9c253eeb9bcae6d17d6d9fb24cbbce13))))))
(br 112
(pk 3 4 0x1af9735e0c35e7)
(br 102
(pk 5 14 0x7d39c42335f72af649e2f93356c0bd6967af2ec45d68bb84bc2acb90e66f9c1672627)
(br 223
(pk 0 0 0x0)
(br 200
(pk 3 5 0x17d52e2bd8dda7)
(br 110
(pk 0 0 0x0)
(br 113
(pk 1 0 0x83)
(br 146
(pk 3 2 0x5fbbcd4ef)
(br 100
(pk 3 6 0xea2369d8afb67e2b)
(br 178
(pk 4 7 0x668ebe5b625310962b)
(pk 5 13 0x676da7cfdf4f2fe888144b5f1d27ca3c504bb20b33ffd9d690e08ad884c752c2cd83))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunk16 : ClosedState 279 (0x100008032000140200000000000000000000000000000, 0x20084208802249789e04020000000000000000000000000000) :=
(br 183
(br 143
(pk 3 3 0x20caa88a37acb)
(br 123
(pk 2 2 0x3a576a5)
(br 161
(pk 1 0 0x49)
(br 209
(pk 2 1 0xbddbb6b)
(br 118
(pk 2 1 0x29edb)
(br 186
(pk 3 5 0x1973795235284b)
(pk 5 10 0x2193dcb3662253fad610a0f3a66d3a2b454d66ce894d7f3e5c7f0ffc694aeb3b6d9f)))))))
(br 156
(pk 2 1 0xb79d23)
(br 223
(br 194
(pk 0 0 0x0)
(br 219
(pk 0 0 0x0)
(br 188
(pk 1 0 0xe9)
(br 174
(pk 4 10 0x13128aac56da2cd66cb9a59a283)
(pk 5 19 0x2e6fb3eb6c2b3ce84c7dcb4975ee1fa1a463fee4dce2ad9a5b666cf2e3fb9d165ee1a5127)))))
(br 237
(br 199
(pk 0 0 0x0)
(br 209
(pk 1 0 0xfb)
(br 211
(pk 1 0 0x197)
(br 205
(pk 2 2 0xb9bfa74b)
(br 221
(pk 0 0 0x0)
(br 219
(pk 1 0 0x7d)
(pk 5 20 0x8c3594452fa2dde9b6cfbad49828aa7bd45f727e4973ddf2bdc5b5cc445d0d33ef9499094b)))))))
(br 161
(pk 4 11 0x4ebb09f693a4637afb36226273a2dfd)
(br 219
(pk 4 12 0x1a384dabe27096255fa2262a52888597)
(br 146
(pk 5 13 0x2ddd8e9270961ac57dc6f0764fdc99b51230384644c4a3ed)
(br 199
(pk 4 11 0x2b58516696dcaeca5918688b6621)
(br 196
(pk 3 5 0x56e133ab69339d97)
(br 205
(pk 5 12 0x1d6e102614a56f236282a8e5cca2bb109a2b693)
(br 213
(pk 4 8 0x55b6bad68b3f9a5b662e79d)
(br 211
(pk 1 0 0x1ef)
(br 195
(pk 4 5 0x6fd5568929a214a5a4c5b4fd)
(br 180
(pk 1 0 0x6f)
(br 194
(pk 0 0 0x0)
(pk 5 11 0x2d919f4a5b3aa385b674a246055ffb16c2918e0a1312cdce280ab673985fdb912bad6f31))))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunk17 : ClosedState 279 (0x8032000140200000000000000000000000000000, 0x20084308802249789e04020000000000000000000000000000) :=
(br 174
(br 185
(br 238
(pk 4 10 0x68b3f5da8d9d6e454de28e175a5f)
(br 101
(pk 3 2 0x26b658d11d)
(br 217
(br 227
(pk 0 0 0x0)
(br 207
(pk 5 13 0x39bd57996d63cd3c92bab2d64bd5708fa230f4a11b0cbd1a6f)
(pk 5 13 0x1359fc721d24dee5287468a2278075c2aa56884529d75ae22fe561)))
(br 155
(pk 5 13 0x2944a3fdad739f88435e73793a2e7edb9519a25f)
(br 227
(pk 2 1 0x1551)
(br 119
(pk 1 0 0x51)
(br 81
(pk 2 1 0xa5affb)
(br 61
(pk 2 1 0x2b5e7)
(br 102
(pk 4 6 0x69d8426dc9198712bad)
(pk 5 9 0x1e756ab4274a12fa8a3e730d797a5e7db457252af4699701ebc4b))))))))))
(br 238
(pk 5 12 0xcde13f8e3efda738debe2f5fa2212de775a21)
(br 155
(pk 5 14 0x73d2fbf89cebbe167e7bf667aafa2cc23483212e612896222f)
(br 234
(pk 2 1 0x128fd07)
(br 213
(pk 2 1 0x1107)
(br 143
(pk 4 6 0x7bd7f08698409bde7)
(br 158
(pk 5 12 0x35f097da71559cb936ab492359b3781ade4a61bb)
(br 195
(pk 2 2 0x5f7ae1)
(br 163
(pk 3 6 0xf7af4b69f0944be6f)
(br 99
(pk 2 1 0xb92ef)
(br 206
(pk 3 5 0x3fb85ea5f6cdef)
(br 209
(pk 3 3 0x1b4be22f5)
(br 183
(pk 2 2 0x77b2e51)
(br 207
(pk 1 0 0x14f)
(br 248
(pk 4 8 0x2aed2333f835d9bd7ebce225f)
(pk 5 13 0x4970145afd79df74a02cfd9d0aafaec5cdbca5f388afd49745b2fef))))))))))))))))
(br 118
(pk 0 0 0x0)
(br 184
(br 194
(pk 0 0 0x0)
(br 160
(pk 0 0 0x0)
(br 91
(pk 0 0 0x0)
(br 120
(pk 0 0 0x0)
(br 228
(pk 0 0 0x0)
(br 196
(pk 0 0 0x0)
(br 205
(pk 0 0 0x0)
(br 115
(pk 1 0 0x6d)
(br 70
(pk 0 0 0x0)
(br 136
(pk 2 2 0x2a6f65)
(br 52
(pk 4 9 0x1b4de2f159a22775acadb31)
(pk 5 16 0x49aa752b5f6b2b6dc56cc5471b5bef45e271746a2c51c21ae576af584d22f5f))))))))))))
(br 194
(pk 5 18 0x2a9166e0c234f314589526d399e5684b19d84d16d4ef0d)
(br 183
(pk 5 21 0x6e8ab1b6c56c713ed07e99c6f9de21cacd9fa8d475eb2e832bbecc56b)
(br 120
(pk 2 2 0x337aa5)
(br 66
(br 188
(pk 4 10 0x659dece9aa272222941b0a8e23)
(br 163
(pk 0 0 0x0)
(br 204
(pk 1 0 0x1ef)
(br 160
(pk 2 1 0x3f987)
(pk 5 18 0x1e730fb493a361295bc9309767e2bd1c6ffb19b01233bccf19c6925590f6ad3e44b1a5a2c7)))))
(br 163
(pk 5 13 0xc76f67d6b30efe8bc359b2e78a65ea45541bce25)
(br 195
(pk 3 4 0xf9378ad8efb)
(br 206
(pk 1 0 0x49)
(br 189
(pk 4 7 0x67e1d2d84b1fdbccfaf15)
(br 188
(pk 2 1 0x2b3a3)
(br 74
(pk 3 2 0xc5fb6f4ef)
(br 239
(pk 3 2 0x76ed6f9)
(br 199
(pk 4 7 0xdab5a2d85525117987)
(br 196
(pk 3 3 0x66cfea961)
(br 90
(pk 2 1 0x6f15)
(br 161
(pk 4 8 0xf3af9aa93c5f11fbc7a40a8e7111b7aced)
(pk 5 12 0x17bacbfa46f798736f6ea02229da66c8466cde8e1bf0b36be8b1bcbc63e2a51559a9)))))))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState 279 (0x8032000140200000000000000000000000000000, 0x802249789e04000000000000000000000000000000) :=
(br 177
(br 118
chunk0
(br 96
chunk1
(br 217
chunk2
chunk3)))
(br 187
(br 174
(br 112
chunk4
(br 125
chunk5
(br 73
chunk6
chunk7)))
(br 176
chunk8
chunk9))
(br 182
(br 115
chunk10
(br 160
chunk11
chunk12))
(br 197
(br 174
chunk13
chunk14)
(br 171
chunk15
(br 113
(pk 2 1 0x5727d7)
(br 176
chunk16
chunk17)))))))

theorem result : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  · exact close_prescribed hq (not_goal ha) closedAll

end OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 :=
  OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1.result

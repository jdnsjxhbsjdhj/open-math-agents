import OMAReductions.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_17.R2.H3.R1.H1.R1.H4.R1.H4.R1.H1.R1.H2.R1.H2`.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 279 cells and 17 blue terms.
-/

namespace OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2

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
def reject3 (N g r0 r1 r2 r3 height code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add height 1) code s
  let M0 := tiles g (low N)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true =>
    let s0 := advance M0 r0 (Nat.land z.red M0, Nat.land z.blue M0)
    let M1 := tiles (Nat.add g 1) (low N)
    let s1 := advance M1 r1 (splitLanes g M0 s0)
    let M2 := tiles (Nat.add g 2) (low N)
    let s2 := advance M2 r2 (splitLanes (Nat.add g 1) M1 s1)
    let M3 := tiles (Nat.add g 3) (low N)
    let s3 := advance M3 r3 (splitLanes (Nat.add g 2) M2 s2)
    let clashes := Nat.land (Nat.land s3.1 s3.2) M3
    let active0 := Nat.land (tiles g 1) (low (Nat.mul 560 z.size))
    let off0 := Nat.shiftLeft 560 g
    let active1 := Nat.lor active0 (Nat.shiftLeft active0 off0)
    let off1 := Nat.shiftLeft 560 (Nat.add g 1)
    let active2 := Nat.lor active1 (Nat.shiftLeft active1 off1)
    let off2 := Nat.shiftLeft 560 (Nat.add g 2)
    let active3 := Nat.lor active2 (Nat.shiftLeft active2 off2)
    Nat.beq (Nat.land (diffuse 9 clashes) active3) active3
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
lemma reject3_sound {N : Nat} (hN : N ≤ 279) {g r0 r1 r2 r3 height code : Nat}
    {s : Nat × Nat} (hchk : reject3 N g r0 r1 r2 r3 height code s = true) :
    ClosedState N s := by
  intro c hn fr fb
  unfold reject3 at hchk
  dsimp only at hchk
  let z := collect (height + 1) code s
  have hle_b : Nat.ble z.size (Nat.shiftLeft 1 g) = true := by
    by_contra hne
    have hbf : Nat.ble z.size (Nat.shiftLeft 1 g) = false := Bool.eq_false_iff.mpr hne
    change (match Nat.ble z.size (Nat.shiftLeft 1 g) with | false => false | true => _) = true at hchk
    rw [hbf] at hchk
    exact Bool.noConfusion hchk
  change (match Nat.ble z.size (Nat.shiftLeft 1 g) with | false => false | true => _) = true at hchk
  rw [hle_b] at hchk
  dsimp only at hchk
  have hz_le : z.size ≤ 2 ^ g := by
    have h1 : z.size ≤ Nat.shiftLeft 1 g := Nat.ble_eq.mp hle_b
    simpa [Nat.shiftLeft_eq] using h1
  rcases collect_cover hN (height + 1) code s fr fb with ⟨hzpos, j0, hj0, hfr0, hfb0⟩
  have hj0' : j0 < z.size := hj0
  have hj0g : j0 < 2 ^ g := lt_of_lt_of_le hj0' hz_le
  let M0 := tiles g (low N)
  have hM0lt : M0 < 2 ^ (560 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let init0 : Nat × Nat := (Nat.land z.red M0, Nat.land z.blue M0)
  have hs0_init : StateOk N g j0 c init0 :=
    ⟨fact_and_left hfr0, fact_and_left hfb0, masked_and_M hN, masked_and_M hN,
      land_lt_of_lt hM0lt, land_lt_of_lt hM0lt⟩
  let s0 := advance M0 r0 init0
  have hs0 : StateOk N g j0 c s0 := advance_sound hN hj0g hn r0 init0 hs0_init
  rcases hs0 with ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩
  obtain ⟨j1, hj1_eq, hj1g, hs1_init⟩ :=
    splitLanes_sound hN hj0g ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩ hm0r hm0b hl0r hl0b
  let s1 := advance (tiles (g + 1) (low N)) r1 (splitLanes g M0 s0)
  have hs1 : StateOk N (g + 1) j1 c s1 := advance_sound hN hj1g hn r1 _ hs1_init
  rcases hs1 with ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩
  obtain ⟨j2, hj2_eq, hj2g, hs2_init⟩ :=
    splitLanes_sound hN hj1g ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩ hm1r hm1b hl1r hl1b
  let s2 := advance (tiles (g + 2) (low N)) r2 (splitLanes (g + 1) (tiles (g + 1) (low N)) s1)
  have hs2 : StateOk N (g + 2) j2 c s2 := advance_sound hN hj2g hn r2 _ hs2_init
  rcases hs2 with ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩
  obtain ⟨j3, hj3_eq, hj3g, hs3_init⟩ :=
    splitLanes_sound hN hj2g ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩ hm2r hm2b hl2r hl2b
  let s3 := advance (tiles (g + 3) (low N)) r3 (splitLanes (g + 2) (tiles (g + 2) (low N)) s2)
  have hs3 : StateOk N (g + 3) j3 c s3 := advance_sound hN hj3g hn r3 _ hs3_init
  rcases hs3 with ⟨fr3', fb3', _, _, _, _⟩
  let clashes := Nat.land (Nat.land s3.1 s3.2) (tiles (g + 3) (low N))
  let active0 := Nat.land (tiles g 1) (low (560 * z.size))
  let active1 := Nat.lor active0 (Nat.shiftLeft active0 (Nat.shiftLeft 560 g))
  let active2 := Nat.lor active1 (Nat.shiftLeft active1 (Nat.shiftLeft 560 (g + 1)))
  let active3 := Nat.lor active2 (Nat.shiftLeft active2 (Nat.shiftLeft 560 (g + 2)))
  have ha0 : Bit active0 (560 * j0) := by
    apply bit_and.mpr
    refine ⟨(tile_bit g (Nat.one_lt_two_pow (by decide)) hj0g (by decide : 0 < 560)).mpr (by simp [Bit] : Bit 1 0), bit_low.mpr ?_⟩
    omega
  have ha1 : Bit active1 (560 * j1) := by
    dsimp only [active1]; rw [tiles_shift_eq]; exact active_step hj1_eq ha0
  have ha2 : Bit active2 (560 * j2) := by
    dsimp only [active2]; rw [tiles_shift_eq]; exact active_step hj2_eq ha1
  have ha3 : Bit active3 (560 * j3) := by
    dsimp only [active3]; rw [tiles_shift_eq]; exact active_step hj3_eq ha2
  have heq : Nat.land (diffuse 9 clashes) active3 = active3 := Nat.beq_eq.mp hchk
  have hdiff : Bit (diffuse 9 clashes) (560 * j3) := by
    have := ha3
    rw [← heq] at this
    exact (bit_and.mp this).1
  rcases (diffuse_bit 9 clashes (560 * j3)).mp hdiff with ⟨x, hx512, hcx⟩
  have hxpow : x < 560 := lt_of_lt_of_le (by simpa using hx512 : x < 512) (by decide)
  obtain ⟨hx12, hxm⟩ := bit_and.mp hcx
  obtain ⟨hxr, hxb⟩ := bit_and.mp hx12
  have hxN : x < N := bit_low.mp ((tile_bit (g + 3) (low_lt_512 hN) hj3g hxpow).mp hxm)
  have hct : c x = true := fr3' x hxN hxr
  have hcf : c x = false := fb3' x hxN hxb
  rw [hct] at hcf
  exact Bool.noConfusion hcf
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


lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 279 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 279 s :=
  reject3_sound (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 279 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 279 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 279 s :=
  branch p h1 h2

/-- Closed for colourings with the prescribed cells `l` whose first `m` reflected pairs disagree. -/
def ClosedP (m : Nat) (l : List (Nat × Bool)) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal 279 c → (∀ q ∈ l, c q.1 = q.2) →
    (∀ j : Nat, j < m → c (128 + j) ≠ c (150 - j)) →
    Fact 279 c true 0 s.1 → Fact 279 c false 0 s.2 → False
lemma up {m : Nat} {l : List (Nat × Bool)} {s : Nat × Nat} (h : ClosedState 279 s) : ClosedP m l s :=
  fun c hn _ _ fr fb => h c hn fr fb
lemma vacT {m : Nat} {l : List (Nat × Bool)} {s : Nat × Nat} (p : Nat)
    (hq : (p, true) ∈ l := by decide) (hp : p < 279 := by decide)
    (hb : s.2.testBit p = true := by decide +kernel) : ClosedP m l s := by
  intro c _ hl _ _ fb
  have h1 : c p = true := hl _ hq
  have h2 : c p = false := fb p hp (by simpa [AtBit, Bit] using hb)
  simp [h1] at h2
lemma vacF {m : Nat} {l : List (Nat × Bool)} {s : Nat × Nat} (p : Nat)
    (hq : (p, false) ∈ l := by decide) (hp : p < 279 := by decide)
    (hb : s.1.testBit p = true := by decide +kernel) : ClosedP m l s := by
  intro c _ hl _ fr _
  have h1 : c p = false := hl _ hq
  have h2 : c p = true := fr p hp (by simpa [AtBit, Bit] using hb)
  simp [h1] at h2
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
lemma pb {m : Nat} {l : List (Nat × Bool)} {s : Nat × Nat} (j : Nat)
    (h1 : ClosedP m l (Nat.lor s.1 (Nat.shiftLeft 1 (128 + j)), Nat.lor s.2 (Nat.shiftLeft 1 (150 - j))))
    (h2 : ClosedP m l (Nat.lor s.1 (Nat.shiftLeft 1 (150 - j)), Nat.lor s.2 (Nat.shiftLeft 1 (128 + j))))
    (hj : j < m := by decide) : ClosedP m l s := by
  intro c hn hq hne fr fb
  have hd := hne j hj
  cases hl : c (128 + j) with
  | true =>
    have hr : c (150 - j) = false := by cases hr : c (150 - j) <;> simp_all
    exact h1 c hn hq hne (fact_bit fr hl) (fact_bit fb hr)
  | false =>
    have hr : c (150 - j) = true := by cases hr : c (150 - j) <;> simp_all
    exact h2 c hn hq hne (fact_bit fr hr) (fact_bit fb hl)
lemma brp {m : Nat} {l : List (Nat × Bool)} {s : Nat × Nat} (p : Nat)
    (h1 : ClosedP m l (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedP m l (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) : ClosedP m l s := by
  intro c hn hq hne fr fb
  cases hl : c p with
  | true => exact h1 c hn hq hne (fact_bit fr hl) fb
  | false => exact h2 c hn hq hne fr (fact_bit fb hl)
lemma fact_zero {c : Nat → Bool} {v : Bool} : Fact 279 c v 0 0 := by
  intro x _ h
  simp [AtBit, Bit] at h
lemma not_goal {c : Nat → Bool}
    (havoid : ∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) : ¬ Goal 279 c := by
  rintro ⟨b, a, d, hd, hbd, hap⟩
  refine havoid b a d hd hbd fun t ht => hap ⟨t, ?_⟩ ht
  cases b <;> simp at ht <;> omega

/-- Root state for a red first agreement at pair `k` with `c 128` red. -/
def rootT (k : Nat) : Nat × Nat :=
  (Nat.lor (Nat.lor (Nat.lor 0 (Nat.shiftLeft 1 128)) (Nat.shiftLeft 1 (128 + k))) (Nat.shiftLeft 1 (150 - k)),
    Nat.lor 0 (Nat.shiftLeft 1 150))
/-- Root state for a blue first agreement at pair `k` with `c 128` red. -/
def rootF (k : Nat) : Nat × Nat :=
  (Nat.lor 0 (Nat.shiftLeft 1 128),
    Nat.lor (Nat.lor (Nat.lor 0 (Nat.shiftLeft 1 150)) (Nat.shiftLeft 1 (128 + k))) (Nat.shiftLeft 1 (150 - k)))
lemma right_blue {c : Nat → Bool} {k : Nat} (hk : 0 < k) (h0 : c 128 = true)
    (hne : ∀ j : ℕ, j < k → c (128 + j) ≠ c (150 - j)) : c 150 = false := by
  have h := hne 0 hk
  simp only [Nat.add_zero, Nat.sub_zero, h0] at h
  cases hr : c 150 <;> simp_all
lemma useT {k : Nat} {l : List (Nat × Bool)} (hk : 0 < k) (hcl : ClosedP k l (rootT k)) {c : Nat → Bool}
    (hq : ∀ q ∈ l, c q.1 = q.2)
    (hl : c (128 + k) = true) (hs : c (128 + k) = c (150 - k)) (h0 : c 128 = true)
    (hne : ∀ j : ℕ, j < k → c (128 + j) ≠ c (150 - j)) (hn : ¬ Goal 279 c) : False := by
  have f1 : Fact 279 c true 0 (rootT k).1 := by
    dsimp only [rootT]
    exact fact_bit (fact_bit (fact_bit fact_zero h0) hl) (hs ▸ hl)
  have f2 : Fact 279 c false 0 (rootT k).2 := by
    dsimp only [rootT]
    exact fact_bit fact_zero (right_blue hk h0 hne)
  exact hcl c hn hq hne f1 f2
lemma useF {k : Nat} {l : List (Nat × Bool)} (hk : 0 < k) (hcl : ClosedP k l (rootF k)) {c : Nat → Bool}
    (hq : ∀ q ∈ l, c q.1 = q.2)
    (hl : c (128 + k) = false) (hs : c (128 + k) = c (150 - k)) (h0 : c 128 = true)
    (hne : ∀ j : ℕ, j < k → c (128 + j) ≠ c (150 - j)) (hn : ¬ Goal 279 c) : False := by
  have f1 : Fact 279 c true 0 (rootF k).1 := by
    dsimp only [rootF]
    exact fact_bit fact_zero h0
  have f2 : Fact 279 c false 0 (rootF k).2 := by
    dsimp only [rootF]
    exact fact_bit (fact_bit (fact_bit fact_zero (right_blue hk h0 hne)) hl) (hs ▸ hl)
  exact hcl c hn hq hne f1 f2

set_option maxHeartbeats 0 in
theorem cubeAll :
    ClosedP 4 [(129, false), (130, true), (131, true), (141, false), (144, false), (156, false), (138, false), (135, true), (152, true), (162, true)] (rootF 4) ∧
    ClosedP 4 [(129, false), (130, true), (131, true), (141, false), (144, false), (156, false), (138, false), (135, true), (152, false), (154, false)] (rootF 4) ∧
    ClosedP 4 [(129, false), (130, true), (131, true), (141, false), (144, false), (156, false), (138, false), (135, false)] (rootF 4) :=
  ⟨(pb 1
(vacF 129)
(pb 2
(pb 3
(brp 141
(vacF 141)
(brp 144
(vacF 144)
(brp 156
(vacF 156)
(brp 138
(vacF 138)
(brp 135
(brp 152
(brp 162
(up (br 181
(br 182
(k 8 16 0x1521866689985c8db19633263b2633a19d58ccb2ae5cc71461d9d199342724ad19ea49521a629c65834ca733c29254a6611219654986669c20c764c2d4f90468893845c99a2ecd50ab9722143846594a0a934c5d8c71965a8b29823266a832d332c60af2245494930c6d99a778384604cb19e5a8ad0a7136196b184cc4cc8d32c568a68cb11a5384698618634c658ad2c6679c25485a85ab022c6724c385d1992b4c09522f27246590a5c8724bc90a6a86a8cb15a0ba0ba2d4429aa534b92ec26437232cbb2e4549827386a8d89a1524cc8cdaf229ac08d89c930266464d792b4608c79570cb0ad34d812e415734ca48ab99633cad3023422f256b3a3925e54d182548b2816e6994e15615a53acaa482dcd3156578559962922ee2accb4cccd394196392126b19ce30c116dc96333cb90234ab152658cf5e41566585a99e37233ccd524f1)
(br 161
(k 8 14 0x1822ec2ea1e2578fa182354a68c69d2458a68cf9762fa152a698f3c4ab0439d23d43d4ab5bccf0af0bb33ccd0a90cc97d2d215ec39de3e4cd0609762bc5e4f135463cb196f05cd4d0872b4a922c2a42a4f514d5cc5a4bea924e8a6845b6e578548c695e669c231a31eb19871823c4304bb39cc31490b953465c39c39c2ed491eacb854b42be8b386559d2e654af22ce0ee7a87a8bb5cd8d76c176cb98b17967c5cd8d72467432e55a922925b85bae630e2bcb99866686698d5942ca7a85b9656e41cab2b3a0cf99ecb867afaa48b28ba987524c35bcd3)
(br 154
(k 7 10 0xba8ceb2e33a1b6cb85bce12757d0e10c09cab795a1c2193384ad0e515209d394b11b92b464c30c6995a70b3a2e6b3af23725cc2f2468bc8bc9ea152728549c256ace1a62ae6d8e52758d0e10d4872af22f2e4b1a5485e4e560419e54b2e17339cbb1b93c54d)
(br 119
(k 8 14 0x3357530cbf8be9db2ee67cc69a635ec99a305fcb73265799f2ee68c2debb8a4b3e698524cd152304a6986ce8c08d30f516930d65266c58a48c58bb98b2ec58c62d575e5d3149302302bc8c98bc9761a666acadf8a4858d7f32c31a6057f1871c2a4866996618e74cdb30ab9722ca7486697f5a416e2344e8d319a326559cabc8bf98d2d21636757930255ca90b117d2a42ec9d1331a615e58ccc97530ccd525dd0668b286a9ea274ab64c6344e8558b116a5d96f1570e7534a919a698498548cd34cdb05a976998c98669b6b185d85db1a1764e8304bb5f4274c697d2a430e70861d571765ca9a1aa7884486654930e7a96316363cab82bc8959430eeb97f2841ea449655a4cd30d97)
(br 203
(k 8 15 0x29231a73855cdb03e5790f9535bd39ca4874aca2d2304679ea0a73d46787a9ce5a9760e9524394ab0b51492b4f52ae2926d8b487a9f21eaa4986b783d4c30f52ac0f926cf514e678579ca6682ed7530e3942de7a99d31eb1834cf533464c5d85a8e934c738669ca19a6da921aa1f25a8b78c7976748c106d9f266829ccd2de72aca5b8a4889874ae658ccf09339466824d7305baee3a5492ae1565a41565a91a7a9a62e25a4468b51633c4c305f4c687d29a238618b90c329c4d8ba15a292be9712d4d314d17128229ab9b1a29abe8698c32c65699e738508a69ce55c13274a9218261839d6958cdb2a42925485249d64c2e49989993a116a684e88b5bc534392a0b1a5bc5a8c758cc30548a69166199e0a130c20c6194931ccd08d1725a45f45259d0ad594abade29a33aee8535dd6341b464c9d5f430cad2821ce24c53855d4d33c8b2a429c2665595e30c5b99a698548c71a62de618cd36ce1)
(br 112
(k 7 12 0xb39569998d64c3a4524ad1996745f56929a0ceafe392b9a9a19eabb1a548a486754d63463463d87594549990ad2ca152cead26685958b0ad2ca5c415269afaa4ade2fe634635c90c68a49631776659d76c1a6b98cf55d790cca9218e2dc5f861afecea6633a6fc55c538935e4149274c717932d3364c2146d8c30cb19e1ce99855c8b30e61952db80ee6994e32c16ece82accb0ad33a69a92998db05594e678658cf0cb4ccc3335b3)
(k 8 15 0x5d4ab0ab6341f565334548a4856acab78558ad29ac08398a924c2ee66856aca534b718b2e6604a496536c33a5f5e70ad0ad635bb072b1a172c0a9a738524beade15a2758d0ad594634548b2b02a69d217d2d42d48d0d52742441ac8119e30c2044896e668594bea925a4ad0bb17d5bcc093215a132c69710c69562ee5b99a5a4a91691692a4c13d42a42e4bb05d8c6b26468548bb1723557d17917331a5d95a7382ae499332a4634bb18d60464cc0aca748cd01f4cb2ac5386596e33c6340cb3359d5e4a914972419e66832ccd29d8114904995ac0861d4d29c1965399a398498b2b7ec99ca1266fc2d4a697d0d5274254ad179304c697617d2d45a4a495ac08ce856afa11ac69521f214e5b8c30ab94e204cf0b72a4cd3d5b3)))))))
(br 178
(br 109
(k 5 9 0x16f524cd1323e434cd5079384c3034d6f2da728e109115a0932456d35541)
(br 199
(k 7 13 0xb30e51de658738cb2ec2c63e4b51691f26a8e90b79967296e3265bc32cbc969354e10728e132c6a97e2f26081c23bd491f25a99a0a0ac65b85385196a334e12f22c66942d56f50ccf04b8bb39c5bc61c65d6315e668bb182778334ef0b53e4d50f90b72f25a4cd384c3)
(k 8 17 0x1135bc3a58117d65c342b7b161135bcd9ae62825e56709355c2f216eb49c21c25a8c108105bd492f25b9d6668176b99631c2b49aa0a0ad25b85b96a7285b8e11821a52c65bcd997d31cb53a52f061b42286d58d3ac634ab986a869875c931565bb4ec98618b996ecd87c864cb55e4608b1b0ebe83a43e461cb99572ce3996a2b4d304c8f92da5a81f2b396a698a115a384cb19e1222d4d50d31f2604b48b6af21964b9ca1865e4c10e91491f23a44096a3045cc5e4991d26a976d99ce16a64c668698b50ee8d8ada5a8e55e41932d5632dc3945ba82d984c8b6af2d08b18b1879122d09861ab3344c96312a2922ea6185aac6d18a496d0c12645ab0e0b53e5795f577)))
(br 151
(k 8 13 0x654c385b8bea86bc8c30c782a573654d695a67430ccd38569179066ae6a68524cf1965cc5e4d51ca3ac64cbc9cea58b9986b685b8d50b533c3341ee5b9aa2825e4cf694264788eb1ce1ce549860cd3ac6e41722a4cb504e517131e354c38b8af2738c35b40f528cc7a822f24c8504cf3565bccb1792e25a85b98f30ce158c2545f4a926a26a17633d430c3385950bb1963565b45b49316d2fa6a96a1d6668c70cb384384384cb1ea1c26a8e730d8719735a152a68684cb0bb39d6d50439c3543c4cf0cf176304619cea1839c679ea1d660a6a1960bb39d8f302b68b7857a86342b19930ad16f30d7319a63ce15e567)
(br 154
(k 8 15 0x61c19ecb99b0659935e577064cb7996a08c136d4b5b41ce2b5410c361c384372b698f50460595061b1ec39f21ca2fa5ab521c2069956708559cabb82e670aee16f3858f30c0a914215258916658be85cada5a85a976162176568658b918d2b4be96a6985a85a8d3b72b697d3041e46084686795a15a5a952619ce04e95a13ab99c23942ea619826daf2b3863d6d2e21772b5950cb87915e2d44e8c09963c4152568f11ea3e4cf63c34c534384d32a47c8b79de3c57730c2ee548b98b89751a52d4d318215a1221727cada372a6986c382b58d654e70e10e12745dcc136d57)
(br 166
(br 187
(k 7 12 0x70836d6734c2a56d1b9054ac6d182eacbac62c659cd58b1b2e5b5b13e433434cf91ab2ae54af2618b68bab2e644b898d02a57165cce8cb87259763d8d054b2ec8ac6034cdb36eb38c36ccd1af2a0858c992da5e458cc361c1865f4e10e70ab32c384c35b4384be9a61a632c2e27c9793847385497939434ce92dd33)
(k 8 17 0x2f216d504698a095232e50cb99131a61e261af2b387caae1970932dc998d0986b18bf8d5b22635670c332eb982ae59cbf95261b361524cd7d16d1435c4b9818654acecdb0e1b961c34e7285cc34d9b24c356d3afa54ace55d7939c2f22f230c548e10a934d672e61f2abb3617f0cd2f231a5e4a959cc369cdb06785c4c09f21c20a719724ce11b635667952bc87caea61aae1aa30c1975c4b6a82d28a09e233464419719ec6b92684d4819ecbb92b896d504a91756c432c1f2709861f26686196e998658c319ac3ac616d4cc2e4d519e36c0f933c1cec89712e5631e2619795cc38434a3c56d50433c65cbc8e1196a08b6872af26d95234ac38669430338cf2a4d29c23c4c359d8f))
(k 8 13 0x2f2cdafe16d0cbafe6db36b4867ade0e71aa33d6d19336cceaee0549c235433ce518f1935dcaf0e118f1ca558729b634e66ccf32c2d45a4bc9520e52a4b307f0ba0bb6ccd32e4e75b45d439c708db17963c34ebc952de8708de9a13941c25485ddb13941b663dab6b5690e534edcada56ace0664b7152d9b3a36c0a95b57916d634b881a6bc8a92b424c568d5059dab24ccb0b930c5c461b2eb68d08a933da702a5992b57739c6b41aacbb3a6341b6cbaea1c21692a45c9ce0f930cd50569ca2a4db0b90f9354394ad33d6d63d63)))))))
(vacT 162))
(vacT 152))
(vacT 135))))))
(vacT 131))
(vacT 130))),
(pb 1
(vacF 129)
(pb 2
(pb 3
(brp 141
(vacF 141)
(brp 144
(vacF 144)
(brp 156
(vacF 156)
(brp 138
(vacF 138)
(brp 135
(brp 152
(vacF 152)
(brp 154
(vacF 154)
(up (br 158
(br 162
(br 172
(k 8 14 0xc312250cdd1d22fe30c65c910c35bcd51e20bb8d564c9d98b65c3956f0bbb3a694132354ceb2e34a74b4eb18bb8c31af1572fe18626577122cd9aa0ab9aa3a59b2e45dd5334c1af58cd51771b6c98d7aa615e3265c9533a4ef0cbae2a1aba18654c39c214dd69419d31c284e91863540a116672aee6596e16e176bb9cecb8788176be98f59c304c331673a8602547904aaeeae865ade244d51ca1760992ed773059d34d330dd0d28d2aee5bc593046783057731c33c609ca18e19336c4ec739d2608e53bc182b88e550ced)
(br 157
(k 7 14 0x618196cb8b50e93b57d56cb18bb97f199604604e90c33bca1aca0618ef33aa48548dd172675a15dcc699131616a5dcc0b0eae81cac58dd08f305810394609b6769871aa574b35b464c598c597730c5dc58c8f1d27783a4b71860996647c98216665b4a1baa1ac21ab3465dccf943316346c786ad7f3465dd6330e6186d8bb96e0dd5dda157569)
(br 151
(k 6 8 0x694b08c99975bcb48b48dd1d2b185a419eb3986cb9521ca2c6618b796361c31c3acc30b5354b30cc96a0f52a46e986b38604b32c262cb39dab68b286a96a15e5942ed8f584354b099930c18739cc35a543)
(k 8 16 0x19931e16abf8ce8c98ef05ab2667587704346699876cc64c59adabe854b2a2921bad88d498206ccf531e4c96a37430cc10992c409b5f4b536674812a428e56ccb934c16d0d33d46193212658afa1265b4644d896d63c6db72548ce863cbe9a6304e91b630cef6043a45f4d99ea366c08e70f51ce316bf87393359d6d0748d50f5305c12fe1a639daf3bc3d439c3d4d361d435c41da60818f3056f30cf916a18213639cb505aaba579d20b516d3b416abb869932c3b3234a61826436cc161c50cd296f30cf907396a50ce95845845b8b6b520af65cc99d216a778a98e72ba24454cb10dd1a93942bc739d236c6c46e9864c8664c31ce3a4c134d8105a8e52cc12274b4a15b1a558c6757706e986b78bbb265bb2e0b131c6586396a30cef1873261ba2d4850db2b65dcbb17d31eb78ce98616aae9a6a48c39770608d530d8f0d32ee50d5d5a565))))
(br 174
(br 157
(br 195
(k 7 16 0xbb98319926eb181962e4e50b33646486d8b93a5990a91b23246da6e1d24dcd50c90c9444b2aa6c48137675a10f1332c1ac6332c4b2e0b305db12619914dc6a8f116962d7b06ca22352e28e0999354382ccb12b68c4824659996324f10f116e6a8ceaa61e2346d39c32a6e08498b309354ce909b1b62ec5a46a986c5abe05cb12bd8444d91926a41cad3b121aa625995b41aac586a8f130c62cc91891aa0f5354c30c3325995a543)
(br 187
(k 8 15 0xb71760eb1f4c903ad89324b5111312354c30d53126583249ba921762dc2ecef5843525a4bb62cc1877ab634e62d970a98bb74c30dbf32e152c1891ab6c4b9e1b21ba30d3713735474cc9855864b3ac1ac216e30d8b2bc6a469d9706a53765d49054a6e3c5a102e5976bc68464a6ec086757b1833bd6158c36416e559aa1462cc2a4ab0a90b326cb917e166306d399726e306c596e6d82e43125c966d38d51d16742cd6132ce51af3163260e52e426cd948d890d93c41de6486db3a1b61b25bb16b085a5232c66a9533dc1532ac2a45a85495e0fa2eccb93a758ed32467413a5b9667281665497209d2a45d9d20b716609a748c48e9284b90b92a45f9ca09d2a42a4f7324db15f1cb0f2176cb8ceb2616a2bd632dc15e3c89d1631565a8c9b2e779aa16636c5d9932be5b426448d8909d444a91970f76246255b15b58cc996e11165c9536599)
(k 8 16 0x312312b486a9435b4192c09850c35b59b0e706eb4259437464b125d8db06497628cf762c1ce5846193a1b230cb90cb3c444c658bb3542ec3c44e98664af60c4ada60d8b0c09ca1926041ca4c8e9564f10c6b5e644d518116637a61b16bd8354c92dacc836d9503b2565af604d09721af2e57b0605591d25cb06d38d0983664564d6995342186bd839da7604f158d971a3386664c5b3e2b664c69d6334a06ab3a6182bc6c4b758cab98b595970abaca56d890619b2354c4861b421890bb2bccb96330c59992bda6e3425a436c30cbb62c1d26758516d62c1923658b1aa66c675a35a5991852da634c586aaf6728bd99758d5f)))
(br 97
(br 78
(k 8 14 0x66c62c62d8918b1c55f06ca82584c5b0632a2dec4aa61b230e57cbdb0655c32c88ade1ad5bd49176222cbaee30e2be33ea18bb9a6a08b78c48d512a1b2ceabe5b95305c8dd1ad36423cd50d52ed892a6292bba460ccade91834d772dea08bbb0631262d53444f50ab9aa1a13559d1992fe62c39d77034d5f3067a96e36d410c5abe9195344c65c132ceabe6845858324654c39c36460cbb9cecb86759734c354739a157c1b2c19b650d4158c634779950ef65c3bd890b3b1a65d430e998373d5f18918b2dcaf85e9a62a673865c8f3bc5ed437240b73751117a32455c889b20b498d32a389ea6a92a1a63bc738c92ac2345b85b9ea36c364bb89b33254ce71de0bd1744c9a6143364779e20d32644d9921b217765c2bc8f3bc634c1a860a757c57ca132e3bc8d15f2ee33e7798534cd567559)
(br 108
(k 7 13 0xb6b3234cc395954c54d630db0ba12a2cc2d461c8d0548fa5985492ab1a225c8192b6aa62e2324b1abe15f58d230711aa5c450d9d16326d593c454cdd18708b2be116a997715e54811eb1a221c4a996126e468458b095e58c11a58d8d565430af9165b82b24a94e05d2a44a972699d62c60ce92a2bd59153264d30b313e564a9a8612a50c33a539a69185084789f2649b0a985ca46c495215e152b188b2dcf5)
(k 8 18 0xef05c8ab5bc2e55334c2f4508cf3b4284dd054c4a9a6648649d639c1233bca99a622234ceb1370a12e4db15339cbd0cc99e0509b630673aa6398a49534dc66458ccca225c86742e459a22b198e7695211e2e40af2ac0ba6489531c12326488b322223c8af8abaa66491e08f444b934c658cf3d42ee578c3830ec0b7ea995f1632a6bb87a8cc8b944464ade2eeb09a632cef0a08b1ae22ad112a6584e70174b92c21112a4b6b32678c93b4b50ac85e89334cbb8ab95e1232bd630889265b40d4aca49ac6478b1aee5a9de6a8738a48a48549963897a2465a8b90ab97239c2e4cb584675590712c2648ac9322b22b22bcef16350c15e28650ab27a8acaae1872f5690af1ea55cc9354f1)))
(br 122
(br 169
(k 7 13 0x2cc2ac2acd509d2f423c428bd2a42dec48c488f3324c85dc870adb324c8c5956888c097f24cb534c6e82e49f3642be6c8a19721b22d476b122865b469ab26783bc2acd3564444a931c3bc6782d46cb12166b68c3a867b8598af99eb18ce98b0cf2cc10ab89a933233a55d810558ba1c41cc9962433c604871892ad772d413623cb7b12312bb8888715c4a934cc9)
(br 145
(k 7 10 0xb78b796e2e4d9027d5f0b32dcd932c13ac485b9966a85c8cb1927785956f15613e5c8156aca866a8578d90b92d5890f11aa58d5f33c57c2a56718d1bab782659918933ab7864d6f193664ab5dc1872de5dd9918930223d8b2d5650ac92a2644882544894eaf848aee1322cd891890af0ae24d9f19f57c316ac969312bb8255592049d354d3)
(br 175
(k 7 12 0x16a2ec32465972306638d50bb05b8fa6593a3320cb274d90f116a678c70cf16e31cd52cc16e6c85d9921766a85998e9f85d82ce5db12176ce8cb60c1d65b89b50c3646a84f99639cb30ce98e3c4664d534e49b0e18e16f36413a6c98e5b8e70b3059859ade4e96e65833a6c8b51aa5999eb183328897216632e13a53b1631c37688821d9b624a19b15bcb709104096e4e8cd90e6a82544898e14e6a84896716a5c99e2ce172a196324cd3)
(k 8 13 0x665892863325bcd316935416a5b9b2b2859cb79a626c62cb7286a08ce84989b16644ca19b2ac818e6c8d55942bc31d630d91aaa18ef50427e5b8f10d92755919f1591b216a364578d56642b2b193a5b92613f56431d6527c14333caf2ad8305a8cb19d15e33ab19b226e6e96e1412b25582dd9d159222c4ade0b91b22225a96e13264b326982155901b2409a6488cb869ac62cc9d2dcd509b96e3549f06cb122ceb68488579b25b8c584a8b531c2556f15607d244599aa6999ebb86982dd8b17a4e817134d110d3624b52e45c4cc8cb2a432c4c9e209d2cc558579de2b2698b7354e7))))
(br 137
(br 206
(k 7 13 0x4d8488691324e8a936c2a4a48b188b564f12f42fc6787886d9525e8c496a768698b515f2b2789aa312166a98284db0b51591aa5099633d5f0db16f48c2f55f0478d52442f49913aac9a63420bf54d892a4e50bb86a96139cb72a63522dc2dd9557c39c678274b319e6984e8e72dd590d304c9a6598a99521a626423c9b1422a4678cb176af8b093727e1aaaf96e6d8265770f15ec26d890d319eaf8b748cd9)
(k 8 13 0x1772be1875dc768bb9ca0729b6548ed5bd8915360457d7b0db0ed1ca5f8c70bd34c39c57d573545645485d87899633d5f06ca6e1ca39c8f0e52ac63b1211a6a8cc8d52dca1704624bb86796d16d36d530d88c4a6e5e85a9da26e54c559ca1a6624d559433c312cc8f15dc918c4abe585490ab0993c45fcc4aa6354b09ce5985fcc19b62de5ecc199e39c624a49651ce55d77069ade918ab8c3acaa9b5e1b62be5b85399e33660c625536041da34c57ce562457cd5326b281b65d8a757c6985daeeab86c8599aa1972a4db045abe2d457c9d0c1abeb196e1722accf067abe1aa53829d5f2e465d571335dcd339d8b))
(br 117
(br 109
(k 8 13 0xc39632b29b9530a9aae16627d112e411111a599727682e4b7088972af942374172af8d309b9425b858cb72342442cc9b12e5e865cb31724a85985cabe26c6981fcb91631ee4d97a2ec3dc6996e3e9b205b97e2cca10b6aa662c408518b3142b797a189284565812ae5c9ca0c0b069f8d32c61a658c332b18cc9a65caee30611e6987389f849ac634d112ae5cabe4dc34c2beb88abada478738c96243243dd890931ee698c4adac0aa60d319d2925f8699724785c8b331673847a6e1ee60cbb504a90a49d23645dc26c599632dc69844abe5e8624d91ce5c82842cd591952b27497a14234ca915f18b306ac96e1422a6549922220d30d34448f62c2fe60d112cc55caf8cba2274972378c585bb060b336465cb91112ec34cc95dc34c64aa609f2cc3a4b91922ed5f1f49d)
(k 8 15 0x4e9920bdb3a9b83653765c4446e8319b232d6f0c9196b0ac62c61220fecb8674b2b2647ade11e6044aac2698cb81fcd94dc594648d91962b2cbade598729ad1762de177665112824e833256d112e26c86cb025c8274d919d32cc0ac2c186c85c96619d60c4e99233a2e4cb0df8a762cd1865cb950c5dd630d9172c18524888bd17269850c9d3062142756316a648cc8e5a861a6d18d6ac630e58d833642cc5659d32d6f2dc3c4b18364f160c9357c0b3364444d30dd1a6ac97a0af96d2ee599b22da5f93e0b90a30932da47847887604b509b087604a934c3dc498d32cc3dc9f325530b080fac5959274b7364302888cb2d43c4564cb2f428660cb1ab21062be15ec1a8624c1bc4d96634e60d6344424c598c3a862e2286c3b065b82a4b332cb916137412659aa633614e66c20466c8d16724d992e415b5dcd958456d5334ce7))
(br 172
(k 8 13 0xf1070c852ccd515717b50c638a19e24dccf064cf133c9f16716750cab17f2dc1b22f6364b31ba738c71960b7354658c92ac0deb3878a8667b0632660c62431c7b8d3675331833c42dcb189995618e2acb8b26326cd8ceb06cc85b8ef055b2667a6ebb81aabbac61aa3c56748c10aa18e91360e965c9f8698b71f4db0e92ec0bbaf67496e34c1f4244e91da1e562cb39cac484c8c19d254cef604604b39962be1969996709b16e598214599b2a182cd7f54c2cc6dac6336336c5989163336bf97717f54cd30b19ca34c0fac49b2c09ce2a62a64d8a9aee1cea18bb82649539c2555334d570d50ab2e26042448507f08d5c4d93a408d2ec598b8853966698599361b64e84d92a6c9ce19e36ced444b9)
(k 7 13 0x19736c91891aee2eec08c196d54c3a55f0a0b4e0d0abecbae21662be6db06282585772a6604e717703395234c34e24cb318b57ca9869ca930ec19b232ce704d9b234c2cc2a65dc4491e332599da1f4a936c2ee6983e9b650cef0cf1b616e5ec77b061ce16e698cf16134e664db5dc6842d57157c57d533a511)))))))
(br 180
(br 153
(k 8 15 0x63c5baee06aac66c98615b44c16ec18cb878b3ac7ac6332625770d92c630d8b39c44c364c1ac60e51e2898c197707395261ac60e71ba549eabe889873ac61521ce788324c33643c4be9eabbb6aa68788dd197364c08c496363c1ea3bc6358963d6f13f31e186b796e1ca34c3a4214e52bc7a81d25c84db166c99d0d91ba0e67281ccc73a4af2dc4f86a84e8b79b2698dd1993c4c35dc1432f66a9763741026a8dd2bc728354bd3c4274d904a8613d4c102757734c274b70d51e2c7a260612ac364374bb2747898633665c364372a1b2e32ec586e5976bd830c1b66625671890d359d8f07498b2dc624d35dcb939d59)
(br 160
(br 84
(k 7 11 0xa185d312365991713a4b913b06993a5e8d918e17a22652cb18cf39c34aaf874ac663cd91a54ecb962c31c166659ce1722266cb1e33c33a6c98615659c6c86597a14d364c318e14d30ccf1bc2be619430c798617232ce758c2ed3b0d944c933c41b61b62ec619b22f4659d663d6f)
(br 108
(k 8 14 0x2da0ac95e3ac6197aa18578bd34c4d8244618f5354b70898f51bd31a579aa468ac839cd344c564c30f10d331c234d53d4950659360e7564af0b7ab20bd5658b3ac15962cb72be898d296f1e26186a85bc592dc354c30b7624f52740facc89d17a12e52ce529a16e428e9030c59b32a18cc8972dc66436d9334cd50d9abe1ceb198f143564b69e232660c8985991363cb19770b35b5610db1972da5b85d9970e5625595bc36630c678db34c10a4493631a2749f18531a4685c56f1d364c4f96e366d29bd62cb9)
(k 8 14 0xab050cab354910399ce62cc98c7ade069ace658a59ceb183dcb732636c65a765c831c6aab22c439c6983e9965c95e2c22b40e673972172658b797a7582de5b8c30c49ce2f4b936c2c2599961ca3a4c70658b791336cb7186cb816f2cce532c32cbd0f51d25d8759861ea63abe27644c618da99d19d65cc49ea6a82b27395e3d42ecc350c1d215e73ab20e73559906cd992be332bb993354f50e72be5dcb90d2aeeb08bb95f31e31e5dc39c30cf557cbb62c3ac1aabb9eab79a64e8638224b10b131e7a87a9632e4ac99e0bd63c779590c359c234b90ad0afa763f827d5f19e4696665832c5e84e966126234bb3d43bc565432bc57d1309109d224c3354f1)))
(br 97
(br 216
(k 8 16 0x62c234b907c9b2d4857cc13d43bc389e22263d457d3b1a9534a90930cf0f531ca90a9365631630ef55d810b2ade3c42cc3c48f6cc1ea17d3d46cbb61ea2f4f106db0a75abec58b08589e29d8beac61f25bc5e8b884aade6c857ca698e5485485897a1aab89e2f680b11f54d3c4b08c1604550b89e25bc3c54916f55c067b1e0ad59c931631b29195278a9ade831cb79613642ac4bc579e25481bca90b09f2478ab18e6080ea0ea7cabe6087ca9a5cb4a312060952694789a158c14915234b523e513034d1339c39d631b25c8d08349821521c4b106eafa7c87c9aa18267c54b127aabe18358cbe8549e21e275a9a19d08f2ed5f34a16ebd86648f62425c548af9e2598918b715f36d8b0c49b239d434ec9d)
(br 195
(k 8 15 0xc782fad48d24e87d18908f28655cc13d459c2747a91e50c3e9721de1b67592211e2e4c584a83e94e2e4d518e6c833abb8e2b1617a36448adaafade17d304b796160450c76d891c91922ce58cb697734c2e4db0b939c55d815f41a957c7a93ac58739562c657cc70675c557cc49435bca90a9166234b383e89d3242be7796d1524985c4c115a30a4e8c28592342bc911432be5e86e58d5b4d51ce2ae09371464abe584b882a446af657c2a5433025b54d364f1)
(k 8 13 0x4eb12594136bf8ab9aa382725890f56755f0beabeb08afac60ccaae3c4c59834ecb199706daaeb784b8739821b6192758609ea5d8b085cba66c8715575bc304c58c93c43c46cb3aaf91e16367463c63d3b0b19e2bba9a33a0b75ed3b5846642a43247a97615ad28f162c34a7a84e9e2ceabe06cb3aafade09d6246259b0ceabe3c58f1b90bb625771815343556555c7d062d3b55cb199f3065bc34c3d4a905bcd31767a9823c4274609ce18d3127a83cb166c8c587ab3e39c5b4d93ac624625990bb62c3057d4ec2e24997d0f133d6357d43)))
(k 6 12 0xc196f2ae3ca674c5862c7d0919761266991e33e62cb33d438a5f4c4873a26e0891b16b68738f52e55f28629a032db35b49f16f2dc2dd8b57c62c6cd4339ceb0dd156143364b915f0e750cd515f62d3b))))
(br 120
(br 182
(k 8 17 0x1923647593b186192ab8b7899a9a52c6555f0bba965bd410cf1ce3ac9d86656165419e769b15246ac292bfac60d56f4e48cf63c4ed8d2dea083b56f0b95055915305c952564e74cde513b13b5243ac9da9a0eb18e9f873ac6afb0e1710535712a5b91b266411aa6961525631612b2364a4ade0d90e718e49ac60ba584cf26c2de6055329ae09865985041ceb1872aa6dc833c85182b895256417a614d2ab22b26c91a0d95845c4d51b12a599055cb933c54c67992171714d896136455cb095f0c94ed991a53324cd5926d8b1b9266654c398d0d51a72de69437a34a61952b1b720c31ce5486187a99e2c6739721262a4d96c54116f26655c6558d56461c3b499ab26c5990768c354d8159c1412ae093136b1ae25c8a68c32a4ac99e0c3276cc899ab26a85a89db4a33cc90a90a930c5e9990b18bb16330c935c46495936543)
(br 161
(k 7 14 0x30ca097d0585412cc0f5146a08ed33c19e3b49997273ae21995841ea5c85a9662f439c6a45cb1e548d509706d0f239c479266c8c95c4c358c5c45c46c986758be8d4859af6b1a760bd8b92cd3319e0c697b2f43546cb329998650559)
(br 119
(k 6 10 0x58cac9aa32a648638c08b1ae2564c31b31495f430c6aae232a186c09713242f46a8c9186395596747d04f8b798719530eb1986648e705e95730c5dcb797d2e27a8cc9574ecd523c58c7595915931ce9)
(br 175
(k 8 11 0x2cc5bc3ac950cb27672ac216f3ad851955f4674c5b22065a26c28b198630a352b1b4a1ea68d7d0898b19d6c28beb4acaa9208516a598679490cf364f50851b2355130cb0cb61c60859ac67582a5ab2c6618659130b93ac2e4c31633d58d5c44fc33ced0c132a618b1b1a18d0c1b4aceac6a0ab2056986ce8e91856541aa898f50cb0eb58c3ad951ea5a8548b18f530458cd530d710b30e7196898324eb196ca93b15730d610b79860c333c639da0c318e76b7eac852d6116f634c28c6ac62c66755950599)
(k 8 13 0x56d6f2e22b6a69570618e72eec0817261b1a16219d5c4738cf30a619776054d58c18f30aa68c0aeeb197d2de12358d7152417132c5c4cf2762e2534c358d410619832ee4ed6130a53433c5c8d91961967585256330c74ae218629c66c30ccda666a8999962c6678ed5641d65c55b0cf196b1876aae19e32430cd91d20c319e325630c93b5815345f4ab8ca8c7986b1835e674c31ceb1ae2a4952246186ab8b8a9a2e21dabb832cb51da739230a69b229aa49710c78ae739861491daa699533d6303b5134bc58d232762ae61ac21da067ac6304ed30c171364c34cd5926d7b)))))
(br 114
(br 153
(k 6 10 0xd2873a26a6834da50d30578664a132c9b05cade69956bb8b18316429cebd8c5ade1b2193664cb1a539c14acc8294cb18434c65b4a57aee5bab22de56553)
(br 118
(k 7 12 0xb68595593043622ae4d97ac48528564b6aae4d97e0b2ade142305635644c96e1612dcc483fada0e652c9b2e4504504624b95b4166b6a92548b18625932c64d81cc509725b8c49520e72e54b0a1172b7b3218952c57d6f1892a4cf06085347f2e56d0c4aa6172a68b19774eca90509592da56cb096f2e4b705496f2accf6040932dc24c9b604c7)
(br 160
(k 8 13 0x599960fe34cd90af97714916557cac9a660cb70c196e2b2524d319157c2cc6cada3122dad897a15ab29b615914a599967581525cada326b09650cbb260b954ca918b18b2e56d6341613645497216d2dcaf8b6972d8ade0d365ca189702dd972e4afade2a59905baee39c16e584294bf36c65a762b216139cd30b2a6e2cab78c5ab234eb096e13a658b086bcc596136591137316b29b675857c9dada2da738b69b136c60cb7b326343226c859996a6834cdb0b6a762b6bb8cb2dc56ce7584b9695630db17715b39c2be2a58d58cb90316c6b662acb95b54b)
(k 8 14 0x30205bac26255f2ee2c273824cb74bc1a6c0aa6758b085f8b962454c62565063b12a4833d8f14ab08cc9aa3e86a8bf18e2466991e3022beb2942898b0963302181674cb4ec57ccc8af8b29a6166b6ade2ca2c25956f17d2c231d6d69406daeea6953585630b7b120d3a9a4bc48cef2a65cac622654c2b6b1889adebb9a62ca48d6d60413658c2ac7f0e72dcdb18132d3b1532c21652ee5b8b196539c5f4b08bbb12af85f4d354ceb1530d357c584c09ce16f34cab44c0b9605574ecb51650b2aae34aafa2615f29a7392f5b46053b0c5abe54d6f29d87))))
(br 108
(br 210
(br 153
(k 6 9 0x50563031caf5dc9b83a5772e4b7ab22c6099254ceab2534c306189556416e5dc2ec8d08534d590855b458d4d2e4e7)
(br 183
(k 7 14 0x2be196979ea48c32452858c698b0a867596e2269185299e5a8c39951135645c862ccaabe564eb29c31eb0874ab2097b2a25ec59590b0a5e69d630b2966bb869b362ca565832dc2e458c3a4d32dc5d84797e08f14c594b71831bcb336ceb0525c52dc32c69932624714ac98933cf5504624445650b766cc198f2465dc614c484a84b9f263d6157c312759630a51875b4bb9635847aa820d3254ce8c1564c3)
(k 8 13 0xb6b32564b918f0ccb16af83e4c35dc2247c9954ecacac21862f6b2a6e0b74dcb08c71ce073ac2ca8caa5e26ec195f0b9195585772ca5a83989d1872c212a0b254873444564c12e4594aca6e182639860f55941d2bbab21a7152c8874ab25c9990d39832ee5b8cb983565370ceacac58f498b18eb68d598b0990cf63c63ce7186698c3a861664bc2cd8f0d79023e57717769cc58eb98f61c69c2058f5b4b75854158c3ac678af9ce48c5b458d5f1115dc4f8b698b0b9584e709d2c65b4db5054b)))
(br 204
(br 153
(k 6 12 0x28216f302b1ae21632f659cb79860b78bb65cb70f91ee1f261b125b46742ecc334c64cc093ebb85c981176302bb89d39d590738b19ea6986045a9a63025c4a90a92de6456d30d53)
(br 160
(k 7 11 0x5646cc1365dd9718e5bb2631630c5dc65d591772beb196e0c196e16e619d618e7ab1218f18f624f5197186ac8c486dabe759a6b78c982dc619d6b795950c5c40bb6242a6c4943294eb186b79521ce196758bb8afa2658cb90cf3d54b)
(br 195
(k 7 12 0xb096d113366c49833022beb889b86cc6d976898c09eab28b8952195366226c79771434ecbb0c48b3b6663d530d35dd8155c5b47a84ed5729c16d4ed570eb27cb564c5845b5650699261264bca91652dc2e4e72d42dad98b2b2ec0857d9730661ac61652dca186587a96e44c2dceb57c1652dd5f60c31d530a71713d4c097715f58c528af9432e52316136c54c54cd316e2ee58cca87ab16af862d5f65cb6845b1e14e23d4330d6f)
(k 8 14 0x5c563302226bb85855f18115f25eb1ae22ae2deafaee19216e9baca28634d533ac2cab18b1b029d83acc95b46041965285d99e2dd7118126433cabb120bb55c9f3d41ceac8ac9131d6b78c5862d8d13ab7abe1592be2beb6a7ea18b798b286392afaae0a995f3d5710afadeb08c496f16f5856d19b16f57d7b1571572c269b021b72c2604eb4fc524b68d783a4a9724b7ae22deb08bdb02b196aca8888ca888952e4834d95604d88b68ca93631e5dcca8ac96157cbb1892a412ab293b2ee2a658595605570979232a65648b1b609529c488b90a723c5649d0a7264d3097ada32ab8963292548ac96e3460953746c472da330a5387a972c5831d7118d18ece95928458c648f52b2478c28a92cc565c157c62458c7aae2585435bcc3))))
(br 192
(k 8 14 0x931631265b9d609f26c1d2528932a424cd32e43ac738a516e27c730bb16f2dc54cd31532c27391e059d6334d530eb1592a6698ac8a99d67b9635bc6b5616545b42dd6f16555cb08b18f516f34cb68a98e72c2899321774dc48d6f0324d313e5489b0d339d531372dc62d6d2c25ab0e152306638a69720cf54cc596134c59cc5ada1654dc30424c538cf34cc4aa6585570c70d8a9a584b91574dd7b054cac92a6996d0b6aa654ade618b68d30f73065b89f0d3ab254c899ce17b2eea68d99891915b5530a99a66255930d33)
(k 8 11 0xc48705895b42de7a8678e71ea295631635b5711ad2da2ae5843ad6f1570c75ecb78f9564a703ad5f72457ca7054ca734c7b8afac6b7ae2ca8758bb8abada5bd890f9163654b6ac22c6316af95315f2ec15f3aca51532467aadeb8b0e2da392ac9610b695965d63033c535975c56316d624a903d55f2a6b88a995762444cca96d2c6b0869ab2b79860579ce8987b8af5dc2da618528b0b166542946d8b35b4ac9d6b78b88b897256432eb79932dc65cb79a614a32e534b92a45bc31eb7972a185e8888dc9526c5e91c9326585710d53e56d58d41))))
(br 96
(br 192
(k 8 15 0x7585cac608f172c4aae2a66242a65c89b1d65a82de699573d455cb193b3bc2dc39cd33ac34c3242645c8c934c324b79895dd572c66191e15250811e7599234ce968c1d6b28898748db0ab186186759a6a99615bc5dcb2877aa62a66d8e90a9932738c358c192618be9b631e4ed370c4a765c832437e619ea698699d36255355d870b296e0748a11955326c16e5b4db23c04cac66d91e77824c5eac63d4c70312e42de6d8b79572965c8b6847b12a9830d6f2ce2a6a59560b19265c8f531ca93b456c0f534c769860d32ee5586997273ab20c49ce2fe59cce8ceab2152c49ea6982e459c2559d3d42ac7391e3bcd309b374c354d33)
(k 8 14 0xa992e2ce1531aac4adaab8498a1952b887c89d96d2ed6112f0be863d71664f557c5dd532ae312b69615bc5b4758c49ea25c6646a57d16162450cb09995b41aaa596f14b18b2c6b79726257168c7496a1635f42ee4ecb6aaec48ab96358430c57cbb5c42a6b88528cc9ea6a55f1776246256d2c2b7b0e56439c58cbb83d5895b5531635c40ab5ece72a62263065ecb39ce54cbbb6e0d30d330cf51ba3a56f06164c3d43545dc5dcf55f4c58d996d286438a50951722acaf39c5b84a8c79a613a4dcdd30cbb56533))
(k 8 15 0x306478ad85bac29785f48f4ec11e55d3b4dc62423cb09dea98a9972649d6047aa611e7799215719d17aa99de618bb9722ae59456d230b795770455d8b0dc93231ec3ace16f17759c8f0c391e4c81529995659899b16c485582e843952254c91b3214488648f211e2f499675533d4d30559962f46182a5572922ac156167624ab91e7aaa6111312a9972584d339c0b72c254ceb3241632a4cf1425c8558c930c166b198e7680872a669869926294b90c709334c5b992b185dc979924ec325533ace9))))))))
(br 160
(br 162
(br 182
(br 188
(br 84
(k 8 14 0x2ee69c6ad530e55ac9d8dc98d0da5a58f068ad61a25b8db1e21c23448d0c39631a6f48698e13e4788ba1e916b1cdbd11e3c463cd12b59d0c796b3846d8709f2344729320e719c674dc8e72761b632cad86186199636d670d154c9db563c8758519c21ce618739a21ce674cf22c39c688b91b32ee0b917424c8d15ab3873ad6709a616738459cad2d6578698cb13216b6e43b95a72b8a1bd19f394cb30e33e70c34c176cfb7a65865b0e33e6dc7895ec7830ce11b639c214d3021d8f724e50e161d1f0db1c230e72a7604288d67cc39c2ce8724c31b618e768618ed33c724d314b392658eb0b939c2e4f90cf3c42bc9d8e71b6384658478e721ce56ad4d)
(k 8 13 0x2cc3e8e51e20da176699aa1f20ab1e430c559e2688689c215e7291a0eb1ea408698638f2348990cb1935940c24d824c578c2708d21c2b48678e731e4ecb283bc9b32c7939439c1e4d50991aa2fc639ca78827632cf1176618674c7b92579a2568264d115a0568d22eadcad2372308f139432c7a94d0e50ab345750f5354dc9711e439c2ac33cf15c46885d214b90d51ca1a2f08ba9e20f55d4b8821cad394714ba9a22e2226688e53541963d4d593b7143bc729aa38237272aea418f20c796b3946d0b29ca6a81ce788da2d672b8a4c8408708d526415e40aea7c85d9c907d3e478899674b5))
(br 124
(k 8 14 0x5946ab0e5d4b78c9aee16a23454b1a15216e34c36ca91f42e48d0e5294234489a20ba5a83c8e5354b30bb05d9a6738c319e17f25c469a204796ac99c21123263c85a9761a62349906db2611a4b86988d2ec91354344a502e869aa67382e9c254b3a0d5987197356c79525bc6f0b50d318f2e46a97631e31ed59520cb63d6f0bb31eba85496f176cbb721a6c986d8cf1ab1b6bf99752c1aa3943b65d9a6176548c36cca985c8f505d9a6578d587f17633ccb64d7759c39463ce10b79a62ec618234d533cf505d9b635661a761ca1ea2bcd5594344618b50a734c14e6995216a5d8cf39d8b)
(br 180
(k 8 13 0x18f27616e7a89d877877a76688db05d9aa738689ea488489ca0429b62dcd13840db39cc788d674534398a688d32ce507299678823e658688da2dc850db08f24c8d08d0bf196448ba709521c20af0d339c659a23ac7a8f223e1cc64d3b0598f2658e109763ce51ad10244854c47d9d3840db23ce14ec658d09ce16e32c738cf18b684e50e727616e36d9d34430c4fcce8cb93f6e4e119d34432ce563ca92b43564eccb95319766cb31770a599659b26166c38b18385335dca98f5276c5858cd993331654cb79660a6aa65997515ae0b1e2ee6e4394468d31c2c784f8cb1976e42a58f1b331e709ce1a2574f559c152788549ce1ee32ce50dc95263ce147cb9)
(br 212
(k 8 12 0xda698369ce2d6ae81b4f51ce2ba36c8d3541b46a9ca01f49b31ce52940c72cab38b31b41ea594b30c310a3d5672341ea3c48d6744ec738b3aca1e2ce8fa688738cf09908d534e50e517e15631e30cf132d6708519e59c8f81c4a69ce618a998e76865b3a0c718f59dc50b711a2946d8a59cece9a2548bf8ed14b2761aac6859b2661c3558f2345fcb799330e3e8b89b917119154dab08505495e4682a48534d8f59c296bf8729b630c73872b662fe9d8c987bafe29a72aa61611e4488f12e2c780d276a9a214a947cb9)
(k 8 13 0x76833c6a8d3244810c2362b883e863dad2445c4612d42ea5c51f0b795363dc106ccbb63d670bb0592e2385cd62c7908f869aa6b7839d8b31aa59ca31e07d39c2345999eb88659ca7887395315e15362cc3b822961ceb19532cc15a19e599ce2d6578768e55358f0c7ac652ccb0c79911d6658e50578ad33c6acc30db1a65c8cb99673ace0d09a762c6ad771b363d6729636262cc7aa608b33c196c79ca366395870e539d4d47c39c679630d31536f42bd772c637a79c19669956c79c23464ccbb861ad62d6b18f161d9d2a5b9)))))
(br 112
(br 174
(k 7 15 0x1c962d8d3821a61975fc2bd8b7245fc2c6e4b2e4eb3a122c8ab21421593543556b3d4382b5a761aab286d96b16562c2444e8991522b6e786a86193a44aee2b6b384c8658af2257f09931661c5ad670af2242257f1c513a5acd3952cbb3a31ab0b322b2382b58428a933c27413a5b8b90ce92a5a85b952699ce4ec2d5653a427470413a13ae79a54cd776740d3266c5b3acb85acbb81ce5b93a2a4e96757f036c61b2eceace58569)
(br 118
(k 6 13 0xbc9711cab79990a69972d6bc9520cc8b5952bc97e0855e45e4a936c15a549869d85c4bc96f31c0ccb6aa98ad2a4488bc93a2de1532757931cdb0a92ce18e2a56f30d1f0689995e4f50c71ca2d565)
(br 166
(k 8 13 0xcf18e09995628c57b3a4a8b91f233a11f33a163675975a57f074873ccbb3ab1b92034d975dc7056b7255b63433ab38e4ac65c5911b30db59c6cd530d30e756ca999763c6d4ce865b6633acbad218d63ccead61bd1b3634ceab627667ccead638254cd99976ac66c5ad8f32e15acead2e4836d530db59c30d6b146dbaf2548322bb96b2ce12ab89520e4ac6ce9652c25c4f90cb96163c13a2e49504ab3a7a4215c12a42d6ce899b8256afeb4b4a14a2fe5dc58ccb36d4b)
(br 86
(k 8 16 0xe08ca999564664382c5ad23a5653220695a459ca998f326372b59521a72a4b58549a25a46d0a90d27284ec1958f2a436b32bc85bc09d47dc15fc36d67072adec7ad231652d99044b32c8b5a0b199534e52c69d6716763c6cd53197326b5952185790890b39632a61672a4b50a99524e94b17430af2cc834c4e92a34424c4787396e2b66956b0db34423c618d12d66cc6f0d128c23c688adad6275c10372c7acefe85b96b1b92c6c7b322ce23dc165ca95a434c428d10b396b2eecc93aacb3a0c21ca1c11d2368c2bc8bcb3231e33ab18d9aa65aca90e95958d)
(k 8 16 0x12a05099e294af1792d4f90d33446d8428bc96a10a57b6e0b5664332bbab25e4b4b4a1a232d4b1931935640c2c9af26942bc2bccb1b6a5b1a2b25e56f179069ad61bc6d8f48478a116b2fc5d6f40ef63cb59961561066d8cf186cb8d10d123d6914a2b658d8d674a90cb1972d6332bb96125434cf915218e11f2ac588b595e089214b71b64a8449963e41365888f99631ca904495261ad231e1ca3e4ccafe0c33e4c89995dcb78d2ac2c6821464d9d1526983a4b09726d82d254b3a638ce96f30c1b46759915265af209569461d690f90950b59a6bfad2428b4a960955856f6b49d)))))
(br 119
(br 86
(k 8 17 0x578d10c339c3459d2a416f63cc30bb4ec2ecaf0518d3204f50d1674790a90d173c3d46896b704728d231616962cccaea316ac82a432c579a2b481e4489a2acb3a0796740af3459d2a4e681ce728f26646884297216f394690af6741a2ce952de85ac791872a54d5e4122ac8cc912b28fa2c6664ac9690e709312a618d313b1a654b721ce2a669d796ac39caf0619993545bcc59a67a83c56909dad2079564af344344a967462c5dcc596f56416a44b325e56523c3941b632c618f21ca34af20da2b272b322f2394a92842a410a738499b65c8b70ad92636c9d9652ec2c634c499b65f8579aa31ce9)
(k 8 15 0xd52d4344f90910d13c55907c92213b244619a219658ad216a2d6146619a2bc8689521a62d65843946aaf29d96519d2c25ac1f23459d0d4cb0e52858d234142b598716319956d7713b584284738d1acabf8b29531b10d31866a9ea36c5dd3b62c244ac83e88d5a45a44485791a18e30c564af244d5048ab2508a905496e0354c31a232d992242a5975acb56745ac15eb5aca36c1766d84d83c8a92e4d339c5dd3b3a55d0cb0d318e32c619521690619e2bc9963a47282a4e934cb10ab0d30e92c4af0af284619aa1d25287a93b02e8cb5a4788b88f219630c6991a09a728a95e42c634c6a9ce3229d9d206d92a234619792a4a117f2ea1522d663ccb276bc8fa5ca9a17628c7282fc61861af254827cc30bc8fa549720b963ca336c10a7a8c331ced))
(br 105
(br 203
(k 8 14 0x17232c2d2569ea16b2b46d86591f534ce85acaf0b595e674cf126748ce8b3a9a2d22b4a698d2e2b186454d33aad831e6756931a568dc867b3a2e54d5ace72a43a4634748db2e41722a49d0b95343a417cb92b4e714d2442a45c8b526c33c5642d6d28b5b26de8b5163326b29ce5786794d16e13a5c8d116a2b4f521405395611a5a48f5ac5ac23d5910616923cab5dc11e619261695dcb709515a2e45a99e7a8594cf16b19e5785796e748a69651866d85c8275b359c2cab595e62c59cc31652f25349b1b35fc1d2bf8b5b1aad85694d1b326664c835dce72ec5bc2d27a8c31ca1561cd0f51d2ce9566aab20b9564cf0d50f52e42bce91ca5baee0b492a112488990992d4674d11672e4f51ca1362ca2d4af3a56b11f36c1a762c2bd935dcad82d5a71522b25cac604a8f22d45dc913544c8e51693445a4a90b52e56b39d5d)
(br 217
(k 8 13 0xab1a20f56742d56519d3a56b09330c6d8c69ce1656fc1ce5fcbb8db54c39d6747cadb2619d5ac5ace904e8ad3d47596e1712e4689b613a172569ce2d235a35a748bc9a25682549d09d16a7c84a95ace87c8e915ac6b2642856c4991f2742d609339cb59d2bc849b3a568b187cb3a5c41f2cead6c687291f09b2ee2bce9534a902bc3b9d215a174f50f52dc2dcac986bb82cac5830d7710eb38b71775e41f23459d5fcf51653a56b074aee594db11f2b25dcb5826d9d56c2d2594951792045a43a5ad1b45a4a92b4172ac8ac95a5958d39cbb)
(br 210
(k 8 13 0x912de2b4214b79721ea5a8a9058d7f054af25fd6739cb7b4e10a2a435468aca6d87c94d15a2ce5a96f0c30b3afe56c30d6f2ec9d0ad16536c0b933cad3a42feb28a6ace5c45fd6939c8519d074ace58cada9a54b1e0429d21221022dc9d15a7a87a9866a821449042a9a575693321f23d4912e439cc785b9765a815e5b8408b739ce911f36ca915d1b60994ccad9ce634569a2bb82d415215233c892bd9d05aacac79d232c0bb1f45a85495e274e909515e244d50b49d22f22bca92b4132ae85495a688a68ad13a5c9ce048aca5a4ad06ab16ae856c4c93a1325a8469a22b25a4ad6742b5793d56b)
(k 8 15 0xa682bc6597163c7d0bf9773a4a6b3a2ce5ac1d2cead22d62a6e4873ab629ab3af2568b48ad8bcace2f2b58adad2564ad1992b22eeb48b395b5ac54b3a0e754cb5b1ac98bf81262bce71863266dace2ceac859cad59444c568568cf26d5b63c2b2b39931b6156adaee199175332d0ace5fc6755b0738eda9ac78f55e415a2745c9cec6863cccbb6332c59875956b2ec0b73ac3951f2b46580f2bc9592d2569eab783559d02ac26ce70892bc9d674b29d215e2ca7489319631616abf96539c7d1991225a4448665772de54c62d6b274664b503c9322d6ce9a2085274b93d55d))))
(br 203
(br 84
(k 8 14 0x7d1ab15e58d8f5348f95d1632f22bd9d16b05a4c30c35e46f674529a21ab17147ccc8a6ac6678c73b42bc2c6b58578b58af58c2bc9363c8f99e748284a318f2cc4985e54d2d216e5ac26ca12b4ae996196689ca07d0d596b44c26c63cb358c61a9a1676d427c7d0c35e4ed11316630cb495a6783e8bc9da1660deb495a6883e89d0f137a0c3675792b42d25e4f12d63954d32ce714d23e17926ca69962f21795a4b8a9a11a53472b1a574b905734411f1f54d14d5e42c6535792b4ed14d2ce136b185a44f8b3963644b939c1265ca3e2ba2d6bca7629a529d21795ac30d690e957432d63674db)
(k 7 15 0x1ee5c89d15a1332bc5756305749d1222c87b9127a82acf72e415e32cf71767c8b195d30c3dcdb3543543e46a95d1a25a8254ab1a215a5d8c32bce70c70c70f2688b53b435419e294792ec294db0508af15ab291f31c16b26cc72d4e9028d3b594bb96b19356c1791667389d9b64bac61ce2bc2765099647c1d24d87495eb2aba17247c58ccb5bce5))
(k 7 12 0xdb036d5d1ee3e87ca9a2b2569aa1a276847c2bcb199e15e639d20ad2e4e70b595a688ad8a697958c58cad3b4a90d10d10b92b4e7095122134134af0b929a3dc7d0ac9ea469aa3ac15a549da428568569d21d6468679da5a828caf1590569da2e53b0e947cdb16b2c67388f8e730c3d43dc3d4495644487a9f20e62ec2ecaf0af574e93541aa7a8b932c9d))))))
(br 120
(br 182
(br 101
(br 172
(k 6 8 0x2f42b4ce8b795d234b304696f2cd8f0e52de156ba82b5752961d6b7a92bc8574b91368f8ae8f71ca19e2ba4695e5bd67)
(br 181
(k 6 7 0x61861abe17930d491f33268987a989292ae87a8e7045b7a61a663be392af97f09b0baaf24998a17a39c136bf8c530d9d0a91c95e42a4c533d63)
(k 8 16 0x61822ce716130c55ad230e2ac75ade17a2e26742e2c696637ab3986b183bcd10ab525750c31b32ce16758caeb3a56d8304b8a930d5f0c1ace57c9f0ad08b2f4548ad8b1b665c9ce30630cab16311f18aae8728cbac6bfa762ea6346cc59cd08570af16667451b2e6186c85795212e73b064ec30ccf58c156584c35bc2e462830872afe1ab57c22d676ccb186a95e33ddf1565bd6963c6f1130eb1ea60c61c525750baa9659d130c558db339c2f27a9562fe61c2cc62ac65753b17933c1ce315632665bc44c9d8ab5a58f204226a59873361d6c195b19d19d2cec1ac616961c17a758b90bd30d7522618a2cd6357c5a4c38d395f58d3b0b1ace32e0f265cc31752ec5a51357c58d3b0baabe56c3ad4b14b26c2d2b395f44c2cc75ac617158cc30a92e4e76cc1c10bd3acc4abeba95b0bd0e719e19e469663123645c98a3722a433dbd59d63030eafa2635630e5d55f30c9d95b061b2e44d6377d6963c93)))
(br 222
(br 103
(k 7 14 0x15d17a31eb88468bb96b3065e8a19a207f2ccb90bab1e4dab218f2d416a4089323416458cb497563c4097a2bab58388a5b125342cc4dac617aba94a7a8a982d5491432f57517716765d5d06908b2f47aade0a30389a23545c8bd2445ab1e0b32448d0d9059b1e738bd0a52bc2cccb926548c59975ac2f49b58cc3)
(k 8 16 0xb931c5a49d83caf217a6182fc5da7608b2f4c307915a57ab22ba31eb48812e2449aa1ea0bb2bc5f8b34ec1469d8b327c27e9d8c70459de0b58ba31ea99deba9ea18e579560b53d43d4b30b32945a4599632b2578a183f9562b4b90b198f54cb4a26738c197715306b58cc18225b35a4b78a185696922c4687a8bd292518bb06b1ce548bac78235490a939c244bd3b431aa98548b91491ac0d239c5d15e44ac6292ba94a3065dcb78af56454c224b90a72345d8a915eb59866882cceb0b34ec07f54cb327c1f40fa294a90b91124db120bd26d7504d8da14a54a9a1226a863ca994d2a461d492ba0a9356b195d5c45d057ad209f534b4b0e11e26c57ac62c6ae96f234c30bb18f2ce61cb30bd30c2f4b395e2c617158cb91a1574215692a444c5d8fe0bd16a2483ea9a2149b39cd9))
(br 123
(k 6 12 0xc531c564528c50bb9a24f9660ba9ea5982ea5288d2cd590d12b22bc564a528c2b6c793667850cb385cac66782bccf1366c8d524cb5829415242972678448af18a6a95617e18f5a43555d2ed3b)
(br 211
(k 8 14 0x30e1aa39ce49494fc2e4e50e530ec68638152ce8f3ae26c89d98f1b268986306172498c78bd1a2312b89867385c830db939c126738d08c1a9a618af98e2d65f9b233a5bd4917133abcb4a0852e414ac684983d9525a98634a5199eb186791306ca267386a854859ae2738b899e3425e8cba92b183145e9ce2fc6389d9aa9f8b18c193e18a738a696330a6ab0e2c6b78e56c4186738d0861b52ce8d09ea352352cb8395896853b1b21635bd490e51831ca735891836746aab2ae824ceb0519ea678ae9592921d6bc8e207d0b530c30c3d8852f4d91ca0bd30c5c99e4d862417673ab22f58b2921a25246ab3a1aa17a2e4d15e4ef02cc4598635412e3e8930fe5e8688b197a1764082e9267386195327cd90f517213e39c618bd3657931575)
(br 90
(k 8 12 0x6e45c9494fc6a4999492c2c398d29635661d6f0afaa6394b586294333ac785c86c986b88c793b30657c5846a98618665d6b6942e25c82257129231254862ad66199eb18578a587591357cc186ca769f96f0931dab1830d635adb10c48ba09a4c85c9da1da65d491890e71aa33c890739864c8d48f52e458cd91975256b5741b3048890f50fa0529663e9b20d12e4b1b1e2ba44b1203e9366c8e50cf1262cb920fa0bd2d663c40bea6caf21772d66c83657932e738c71433441fccf52575)
(k 8 13 0x39c18d5c56307d574b90a505c9662d22c6c6852aea619ce214294738b319e2acf5059ac69d8b5885085294af34414a2ec15249972738294b1966678b48535a52ba11ac6ac65bcba9862fcd90619662b45f8469766a859c57c1cec7aa62bdab5a4ae8bba961865dc39c67a96076b1e24dab18f33c8f86acc359d530bb0f519e364c30c518689abeba857cc79ce3ac9da7e0bb39c30eaf9661669d8bf15d2ea619530b4b0e4fc2bd5d1792ce54d753442be6c98e27e574579aa2a619359caf16730ccf8549f))))))
(br 174
(br 118
(k 6 8 0xcf0234549a2a498647c5640b3674a90cbac661d4330c58cd48548bfb5258c48b12629ce177314674b09a260d3b)
(br 181
(k 8 14 0x5da8660c33a4889913a33a5e98615e2f49b0a18c682a4cf684c18acb2e34265da967462986b18a19721362a4628c70a49a2314ab17e32e1332d4deb3a61865d492ce65a260bd07795e689562fc3646a97618933a3e9961431de314ab17e1a25d8b18c99631f4cb6a4176d08d0b0e15e33acc96330ecb98330c0d16758d196ac865cab1860bb16a7398a32cb94ec15e6785c873976628a18cf18618a18a618cf65c65ccb0c318a2d25d8cf16332d8968c2ec61abe1562bd7705aabe2acc70689563142ecb514e1565785d8af16a618bb996186639de19e15b19e5e99608b30cd926cf5)
(k 8 14 0x44c2e444d9557c61d3b1772be2be488cb15f2c61636a4312b18b19953649167409b39c915dcc30619b20c5244e73ac2d2688628b19a2364910ce9220816a4624b092262aee9d8898c586295f44ce715f30eb182cce718632d770c3ad2316bb8a69892c2196bb98a9d8c197747cb90a18cf0c3314d914d2ea5c8b7b5205d24415e5e8b18ea24c4e9722c659c9905d13a44b1219f59cd498b089675690d90fe1467786c8b90f2628af902bb9ead08bb9532c632e6357f07d07d2ee58c174911325e89d67477c2eacba2658c5fc9530616f6a4c30bb1c32ea5982758d32e618c699758c30c2f4eb60d9d57c2eac581664889d67583067b3ab3a8618e0c19764f8a99432ac2acce8ceaee2c6bf8af30cd1060cbd6745c99604c98629d9d1530f5296c19432acd53bd59)))
(br 166
(k 8 15 0xaf2d261c2be6c87398aba850c2ad7930eb58b5ae2143312baace0408c55e575312af833d431b32d619ea192630eaf98f5a40d9314c49971b360d7526661cb496b5dcf502e8cf0a917139c679b2069c93314e73acb30e70ef0e719e628679525c8738cf26ccb0b895218a9796b0c79667395e29219e52575063a92c4867867839c67b1ec496219e5c8c55c4f50de96931a36859d8934a172c69520679ce2d6294629a53646f4cb2a59d1a558418f5a4b10d59b21b26794a34a50c6d5672e467460d672a42a4224a50892e45d4cb65d7117f1ab5c46f5971ab32ec48152294d963da51435d54930d630baabe1692d6548baabe1ab5a4a582958d0cb5c56305cae2ba98a738548af31c5e457d693126aa260c6986354658c698a312ce8528c5172b0ac65e460c60c5ad7963c63d771492f26cc172bc98ac38628c30c53d40a9314b932d7f5a53b)
(br 186
(br 118
(k 5 8 0x345491723ac33c9b0c70bd17268ab21a22b267abe05e8244b344ce72e40e72e5d158cc5)
(br 94
(k 8 18 0xa99132d632e62c6557958c2f26585c8a996b1a4cf3d41b37348fa922d6bc8a9b0a19ec598d5642e418f29c49b66899771a73ac1cecb849b661d611623cc313624c748b91a15e5a70cf3dc33ab49892f265ac6172a582e5635acc509316917f18f5e4eb1692f2ceb2a0eb54d7703ad9d2cd590acb3a0eb6757958c14e27ce704597233aac9961965da2616a724c48ca8cb5a43645ac7d5e45e5591791c4c357c54c0fa24569164525631d22c630cb90c33ac1d6408a491e1492ac6f45caf23e855b160d11659d1d2ac9de0e71766745585987bb3a67ab21161364b8a317617654cc18d782eb2e31eb786256f31e48ac6de8b530c186deb160b1986688b58b19ee67867b161eeac86896a7a86c9593ad43)
(k 7 12 0x1d2628689720af9022f2a499631cf502055f32ceb073a92177524d130cad024c52881365430d29b2af83d5433543ac2e5131861864d9961d61861866a84989f32c5905ac499b25a4f5172c28a50ca9d24098a4e836450cd514930c9d0ab0d1156618cb0a19ce3f8a48778793459d2b559)))
(br 198
(k 8 18 0xa50a55dc394779432beac82f2c4ab2312b08738ccab2af9720af2b26c85798a75863c176658e71860ad63cb09a21861cab0ad636a13ab098a5c9bd4ec57ca9aee18a2f2af873ab62c254cc795f068b8abc98b4ed9506c8c39962bc8d0ca8d22be0ba629724ea260b965c3dd7f1436a43441964e8af11a3dcbd6746745c95a04eb3aaf97f31e2becbb0aacad22ee0c539d5b06897232d5904e8e7564659869986c8afab2b78c48344895844c8629d21a21d60cf674c35c4d918f18f29431252ac25e59519d2d61d25288d0a533a2865486f59d235890c7b5262d6914308d34450cc50a19a2314b8b12b08d20e7276618cf0c532c39c3648d06791ab58cb96b2f456926143584778b098ad08da8e908d584a5073ac22f4ed02f5435c43444d8c49a531477ac2c797218662cbc8364c3674678bc99607b97a6c8cb15f33c9b06a8d130c674cb3bc1cecb98f18f2f54356563)
(k 7 13 0xc53ac2345ac5a454c679b2469eace8ce8cab123145a4cb0738b499ec48d53d4bd0cb1aa1ce32a498a53acad0af96f5a45ac54c4996b5a4b782756957cf530c296cc8a5b7a61c3ad6f5dc1cead93f0cb8b397a73a96356a99612d60a59aaccabe0c508d354274cb675690c70b498a2a4e719633aaf95a8989f8cca267686653313f3bc5dc3bd9952c5dc9fb4a19d2f42b45e9deb486382b59d52c30d6957d59))))))
(br 114
(br 157
(br 174
(k 8 13 0x5096b0b718318750c9b8871665582e4cc96e519a22f40932e424cb33ac2cc2c65dcc19d65c96e1422ccbf3643065b4c39970c9926316614b699760c635435ac5ad772acd505e93716d54c9b09d18b2f49b9662a64dc4dcb72842f49b9521365585b9aa09b1225b850b122a4284549c25f8614a116130a2ccc59363125487b8bb8fecb8c18f718762460ce116b65c56d630732ccb70b357c1cc7bada5c9b630a32e56c7d16d0a130a58d992e42bc614b90fa172b69aa18347d6105b87f2e45dd612cccb)
(k 8 14 0xcc9950d55b464c64cb096d2cca18a918915264c5c9610adb266aaf2c680a65b8b336431a2ccb69b22f22ccdb5845842e57932c2ee5fd612f24e99905bb1a17a6345f8b32f26da6e0a15946357918d36c36d4d0b72ccb69aad28d29ad0c39776d4d529a14d6dcc985fd4d694caac21c204293a254e11a2b086942be5994327450d93584b90ad1436dd9963425c344a90db9722fd4d30a31ac9aa601ccb91c226ce71b6c696562c32c5586b4bd166a982cc915841b6354658f21b232c1f47958454c708d2993584e70db07339d8b03995632c599a25cadab485c85f8c6839b0a584b68e9354ab047c7496e16b47cbf64c284214b9354db0db28c57c6a8af9612e4b30b685f9b628d8316d2ccaf96162d3f))
(br 117
(br 109
(k 8 14 0x4eade1fc58c0c693a6c9662ca5682ccc4ac650ade163364b289b05287d2da6c966b0859a6e5b84283856f2a6508811651532848d1220c24e89f96f0c1a7eae8b7ada548a494a5f811e2e9360ba5b83f8e6152598a98d31a52baaf8569532a454d6d24c1743dc62d851c729621414ca963424d5d27454cb1a9a1795356d05b8b35b42cd5d1f4d90ad8f71264296f0771465b8518930de5b4a6952c7972059b22c19650a117e20cb685b96d28c5b4b30b3172698508b9166afade1662ba312de8aeb224d88d0e72a45bcae873b7a698ba95d57d5315b4dcbd)
(br 105
(k 7 11 0x47ac60d9972539610b92ba3f95b57c35ac88d0985734b2815a47b9261cadaeeb7827e23da52ba5c92614d31a24cb10bf13624cbd54c634a687d2da2ea2ea499690d2b0eb18ba9592c6d98b0ab65c86fd6157430e634a716d2c6322ba8a96acad95d54c29ca99b362ce7)
(k 8 16 0x2922de978a496e3064bd650b316d60c31a5096d166978a696d2b234aaf857d8d52cae859d7531a5759915b0b74bc2cd5f5bcb90b90c4aba5b47d14a16f0fe5c95f2cc57d67584cb057c3f98729cb90bd2cc2b6ae96f04dd772de318c3b066cc60d5f18b5b5630c1ac65bc5bcb19b35dc1fcae9613165bd5f058db32e4b788f5b4b31832be30eb08c3b1663c0b95b55f5bd432dc0b7584b4a9a09d3161725e96eba8b79611612cc2dc2cd5f62c32c5985f85994a4785b972b185c8ba8b0ac6163294caade5ba86c681ed430e632c1725b82e4b75bcb316f2fd6d4bc0e139cb90d3ac657434eb18c4b06b08c1ab25b816e16697b4e5cada163694cc94b2ba5855f24c29c274a695d24c24c2da499665e8bf54cd9)))
(br 112
(br 182
(k 8 14 0x47cb91aa57cb098b4fc4fd9318b1532a5630ed1b232d6f0e718f4fc2ac47d3f28662d931332a41b2c5854dab5e5630568b936c6c8bc855b1e65ade0b09b66386a99615a594659792ad4b6346c42ce47cd316758c32d4b1792ada71590a352c2ad332c6c582be9f95b34c27eb39792ac62c63d6758ca59aa1c96ac2e4a5a3eb0847cb70ad19e6982e4990bf172569b608f524a318b29232cab5bda50ab0558a31f42aca68f218f5843e832c7d2ac1f4db214b90b71726888d0bf1493165586d842b165c8d511f292156c7ade5685b8db05b8d1714c486d8cb2b56f00fa5c91e6daa654ad20b762c6d85594339c1b6b79615255d)
(k 8 15 0x52d852de2962fed782158f296bc8508cfaf2b78c7a86c68b296f31a76858585076acaa58769bd0db14634d855bc286b2ad20b757c6985ac2b55934ce702c2b496f34c9d3641b25656f1da30ab4acac6b1630616e698e70c5b2e5fcc68625495bcc1850949615590990c5895354c2ab2b2aba29654c362a994b0a9ade519da61c52c76aca15f62c3165acd314632ec9ade2d247c73aa60d319636ac7ab21cea9a662ca0a5284cb1b61965195352d8d1a52660cb1ce99b1a196a5a9a0284c765c68946382c98d305b9972926d9b21565781423ea926586145b9492ac284cb39c64c6994d1696c565575770569b601245f95ad29b136d3718e354172b09490d52c24a8d8aca1a72ee525bd2cae6aba1b50b5ac24a86a98b2b415256af269831eb09b2594db0275ab5e4284ad32d8d0a12ce1531d3694ae94215257567644356b3ac21aa33d4353563))
(br 172
(k 8 13 0x6649b8b586aa6618b2dd3f296132296689561aa62d695b42ea63834b7a1ee10a52d652acbd0569a632c5a41856329667830865932344234a59425585e8ad0d5274b09cec684a98b2d626e386cd8b2ad66785bb0612a274e714318362cbf967039b1634ab2865d65664a4ad6292326b2aee4dcab5746340f259ada04a9b6ae8ae96e0cb2dc6985849d09d2f4db6341965b8db0b7039b666d966b69b20b31b6ba82acba8ed1cd6d03b4735b4cc995097296c2b7a0e60c493a399b607323cd319750c3b44e8d30f259b1a2be6443bcc894360ca9850c3f95626c2acd369d5d19918d614ba8bf985574b6996738428d293a2b4312c68579b3286615756f4768bc9a50cb64c32c59b1a1ee32d6f0f75a56d63cb9)
(k 8 14 0xa682a52f5b417aba8ad29a5b45b56f2dc54c598c48b72be1eeb69b62a62ea2e9a62ee1661b6bcabe36a664308a918364cb796e4bccb6ac4bc6586a9a62be0ba1423281958d6d49d16f2ba3e82e87b9665e8306e6b4aa68af86e52f2be6ccb32d62d6a198b5b4b702da598de3f8a686f2ba4d8ae8b68de534a91870598de3f8c5ada0feae95b2dc2a45b85498b5b47d36cd91b30972ba1ccb712f3663b56d017493364a9059b423665b86953332e64d6b1671675d4c696d16d326bc926342ae9a609323ca18b326c2b4b49892c21536242dd615343b4a5839b4aba8c5aba0e6b69b614236652c6cda55d459d4d1792d2b68a69522b6ae99673850d750c4aeab78598a69a6142042b665b96659ccb0b7966146418d30f726cdb69463459ca1b4a2dec59695b418436465953534c69692a58f)))))
(br 108
(br 174
(br 122
(br 181
(k 7 13 0x639260932c66280fa65b3262d132dc2c64985b88f9724d99e2ee11e4e89318b29c5785b97254c2e429c1f4b395e4a8b533cd306396e3549d87b13b15e2dc930d3264bb01b424c7d384af9420ea1f49b0a182e86d384a10379422dc5798a458678af16e26cb5062a3e0e1174c7063b3a5b93a23e4c8578a734411e33ca114e2bcbb81266a91e32e2e89934c2649b1870af62d43254c3)
(k 8 14 0x58d771874ec2c6b2abe2ee57c66d8715f18b34e30d635c59702049d27e6a98b18e31661d6360c60d5b19b30e62cbf96308508523e6a8b193a15e2758b1132c63dc58caf2b6274c760c58c6399919d2e2c5abef4818a57c9d0d3254c193b1bc4c8a186598a30c9f16305c90a2699e0eb33e58da719e30e6185b4b94ec18e62b064985c869cccb0618eaf8d3aee2c65dd6f26e2e830d370ca932b789a18358cb785258733a56d772746c4b18af84eaeece98710ac596ed082744c93616f1a75dd8b19509b16ec4afe1aa54d6d06993a2dd7572426e5b8cf0852e4a98fe34264434d8525432c5d831d992a649850826c990a15dc7d0639c257c6989b2745fc18e70b065dc9530c284384509aa67863844b0613e2257709d2640ba274c7284b767559))
(br 117
(k 8 15 0xbfb1a5dc57ccd94e32a2dc2dd5f18a50c70b061a757c0fed3ac65dc644b6ae2276665871632ee59cc3b422be6845db1631616eb8859d9961d83071d832ee18a9db12ad9722765dc624a1b0615b276c48d28c55dcb684e862ada3858336c69456c5dca1b0e5c8c39a5654b6b42b08ca860d773162beb18ceada8895b0bb97f6246fc33ab198760d5f17719d5fd6d0e1177624b6ab66d8ce8dbaee33ac1ab2a989d9530b731256d770932ca30c5b9c29b860c599632dc34c4e963166af95302344e9a65b8bf1862cc629b613a1b6c38c39a62be1a657cdb5d42dc6d8478b7166c195358dc306996e2cc384634b0b125b5830b1a22a985b8d19b6afb5a2ed6f)
(br 112
(br 109
(k 7 13 0x4a91e548a113a01a90a13620c7d12a5483789f1325098e07927c0e6b183c98e5084f93a6181ccbf3141f40898736647b93f31c1cd631f4a11612de0e658cc593615b44c6186755b32ab19424e82e89114d2641cc48ac20e662cb093a6296e0ba2146bc60d611f460d8b05089d62458d4d3140fad78a98c2b32508a698a18ab098b4ecb9)
(k 8 17 0xcbabe4dcd393b09f03e9525c861a6e1772c6618d319626c9d0d31dc336ad96317157c2763e9723164e8b1ade458478a10b91851265093a19e2ee4d8fa2ee196c198a6396e1770e6b16c497f2dae4822c9905398615f26cb727419e2c66195f31c5fcbbaa650830c8d13a4fb3a18e34c578539371772642be60cbf8cbaeece8cbb2232ec29aa6192a1993224a972ac8cc93730a26ec48658c35bcb0819e538bf19730c1f4b715e6a8a90c354c15e61a6e0a93165b8998a930c9d0bf19e34a2eec698318d57c3559730c950cba6e16e4e83e8284c31362bc9d56434aacb3e152b686944cd3715e618d29a6c58658c30f654c254cf5dc1a72dcc68d3b2ebf82847d33d6331d9d0af0c3986538c509330629c579721865b84a97e32c61cb095b0cc9aacb98b22d3b0b1b3219e12a61a6e5bc31d8b1691c1664d55956b))
(br 123
(k 6 9 0x36c5b854d590c1ac66d8d39612b25b8acaee15b2c661cb70ccac618ab08c496160ca99b69d9722ee0b35dc2dd6b26eac8b08d54ecaf)
(br 115
(k 8 15 0x62c5b8c596b34c2c25985997a13a58c5996e2b2578b486a8629612dcaf2ed3b0a19631661b6a9a764d858cb71661876756d18b16a14e5e8c596e3149d05b8c52759919504e8e62be5dccb97f2c23e8af2dc3156d0b516e2b25aca70678c5a66bb966699aa31a306b695b54d131952b222c698bb869ab2998c193358c69c2cd6d18358c2ccb51432756102a56360c60d591774cc5658d0b1afeb6aa66185984e95309d0feef83a4d316b50c955642d4d085c4c3b1a5b4930c892a61cb88c8b3262d971774cc6846d83398630e5b8598c3315830d356d6318b19922462dbd16a2bec88c1aa61a6b0a262d62d661d8d30a23ebb8c38c3a86c18c495f2865d85998715eb68b583eb325dd971832dab184f8bb16e58d5b4ecb9)
(k 7 13 0x1612a613631669ab216313e678b184e9631cc58d9113e2c6bb95936c56467857d632dc5657734cb9058466cb598331c7d13707d62d590c72e4b70ac85bb1231454ad64985b81ccb70b725c2dcbb0732cd8b18b2e465cac8b94dc2e56105c98a2a44daa66d85785796e26c548b933d13))))))
(br 198
(br 182
(br 94
(k 6 13 0x14311a30c21446864cb89a558cac97569c13f3ac73b4ea58ac875a961ceb1b165c8c78930f752c6c4ce8ceafe64c2cd8f58c294db84bb261362c652a961d642aeaa9836cb90979723dcb194a1723e4c35bc58cc7)
(k 8 13 0x598b508529622424c3ad3f2c65cae226463c2e4c7864cc758d710b92c2172b88c72cca50b515326458c4783996f2cca50b5354f90e716e14a9d8314a516e8989916f30cd116f16f2e49f95b0f752c3125c8674e131d6309f1ee2143ad6f0f752c2ccc59710c9afeceac6a995216f3842de70969694384b096f2a67c87c870853a266a8b098b2e4172a5aa61c23ad6f1133445b0a99115a436cb49aa1a2b7af20a536c548708a19112f2548c59b65c86296f0cb584f90b93456323431458d7130a3442bcb78c316f14a2bc5f8b61c2bc8b089914a5996323c2fc30ca90b191e5a8618a708f2d458ca90c327cc50c31261cc23ca50d12e2b1966a9827ce109f16a578708b3264384c33542643845848998a2cca531c6d))
(br 78
(br 112
(k 6 10 0xb087c8578c325442ac6163254286b1b6a5e4c295218e3162142256169429c5bb2616331ccc861aa654ad21d61f22a56308f30c56430cb729c30cc70b912a698ac96332d6f05c8a118a6d8978db32d4b)
(k 8 14 0x1ceca9521f2d296f0d30b7142694f717936c2a4585a539c694c32e46942c2d297217226c59b16528618619521727395e05e9720a630d630f91ccb7039986a184a8c330a6982247b97a6143a4950c7ac6619360449f26194a28634c25cb72bd590c985cac66d818ab1986294f90ac8b72cc4d82e4db58c62454d63169584c339c2cc54a7e9d8674564d558c35416eacb3ab483e5a558425cc9854c9710a73aea09715964d750acb4a2a5630b92b2b49d21b314a564e7196a5a262c62c6b094b04b94b31662943312ba858cc5286222c5ade1535a42dea198958c2a65bd8956cc2b7a15b52cb096f0a68bab82584c513e2c84b84fa961d2b496f614326695632d257c3155b053abea597a17958c62d692de5497216133235ab78b26d418b5d4b492e214bd1692a595050cafaea4b860d8b21469585050cbd2e465a960a52f56f564eb))
(br 166
(k 7 11 0x5d4a9816675aa6a586396105b94b674da852ac218a52cc738458418f5857136a2862d2b08c31c214ac892ad297218612a30cc705d36a52c11adab4a5c952b18a99610a99615a4b91911b51a5254b90b93541c2d28a512ab0ac66153b)
(br 94
(k 7 13 0xa98a9a964ec578c313f15b44ca597214a1b61663224d82cc8934ce70852962a4f72e42e4af0c71aa14aaf8ba8e92e433a749796251305c9526185c85c9b6b7ac6053893136ca8625532946502249710aba8a9ad228634ac887baf262d630a917552cb7abe2de222bcab65c9d61725d44fc2cc7499d2beb197526c27e9b8d28d558c638ba83099358cb90b95bcb70b931631ca996f34c2bc254c89792e45d55350d59)
(k 8 14 0x2e46d4c5ab217218a7585fa2630d531130d297275ac20b71871a66d9d630d6f1610c595ec9834c65ad61426d8a7161294acade1712e45bcbf21418636d6f16f54ca93842e4ac9610b92ec2dd370acad6594b0b269f813e5c8cf196708af057cb927c499530b936ceb0cf44d4b03a4b95e45e4ceaa62b20e6708b085a9d21b6345792e43ac6d8c32b29b8b0b1617218a7c85c92a6ab4a0b596e152679a616e7586a9960bf54c5c9b6c9857826cb936c2e4bc96132d4b034cf72e430cdb0c329430c659b52f2584e10db0c329422cb71792a4eb5bd63)))))
(br 186
(br 166
(k 6 11 0x408c8ae22a60913544e9f25dcc314b2ee14ab68614b697969c60d712e49b9d616d2eedb8b18af8b72ee5d8bbb6e6384bca519ea582dc8114b614b89aa4dc0932cd4b54cf5)
(br 182
(k 8 13 0x2a631c5bca996a0a5b725a4c5169372b38c38c3b72c5b0a05b94a7a8e71b61ea4f8bb0bb30cd10a50cb3d43d4b512205325c5a8bb112244c33e444c1665c8c30c354cd1040972e08a9a9214b316316b0b5a0c318ad6aa62a6a4858c8112f2925282cd4930c6dade758759491a53446a9ee3e8578b50b5166344c30cf1262cc24cb50bb2bcd31612a6528b78498a554c7f1ab0bf54c3d4c726c3ac7c8704d514a3ad2f069ceb54ce71b61632a611eb7b4e2d4c30c327cc51b410a898c31c132625caf81fda558cb917617236c75a960853ac17f1fc4d8c786930c977241fdb70eb52d5301765b902759590f72e56f16331cbd)
(k 8 17 0x1ee5b8db04b9f26180fa69cc185298a316c4ac64b84baa61632dc850b0a5e36c699895bc34a5bcb0b2aaf8b1a96758598af8c51a66189313e17958cb7897b165b9ea1b6097326b18c7ac25b8b0abe52c54ca598a898cb9432922c25ac13e75aa610ab1842ab2c984287cac610a16e2157728657d590850699f2b19593d5a501f2b1953294ca98a18a7a861ab21991f231d6307cac650d591a5584b70b1b4aaf92e31658cbb8db2b2a5b3a0599aaa18b71a61ce3dc6d8af85996e1a56d4a59361ee62ac61b50e773485085564d303a5932de52dcd5dcb90b89a558caf8c185b94ec593714318928657c9717952d531890b750c6b55f1a607d2dc488a531453ade26e5d9d60a50fa629a50c53ac50d5917606292e759595bcc307590a25c326cb82e49708b21463b4ab185dd592ec2b24e8bb34c58c58cb926e4d84d897314a982ecd52a6af8294e73425654b44cbd)))
(br 204
(k 6 11 0x2b26a87089f1612be528529b6a58a99832d6c98528f525c3ac174b49c254860cb4b162963ac57c52d533d46945d9930c34cca5ab2c28a98db2660b552d655dc12e64c5a9aa52d632359d)
(br 180
(k 8 15 0x62d710c32f59d354b786541cce1584b782fc61aa62f46942bcbd62c366898af94b62c354e114b18e2966aab2193655612759d0c4aa65bdbd61463c5995305db1eb0875ade1c5174f51b52a6059b26d99870f5624354b7b1ef69111ad5846d0c298a63c344b90b92965845e92f0f93d2b195b3541863e4d518ece9116942a4152b38c7aeea98bd19d2c654cd518f18f58c12eb19aac58da86c4a954cb9059b1214e2ccd55bdbd0b09a209f31cf50e72e42e4a915302e9b65c85496e1726589f3ac54c7382cc2c6c58d539c892e4bd0a90d29632a4c70a92fc5c86d384855b434a3e56d1a5296708254f50d358410a70ada04996b6d4e116eb185498663858c952ee2ee18958dad2dab08b68e12a45dd712e42e4186488af98918a2dcb89ea2c62c6b89722fe214b89c21f23842dd715ddb51a5122b69aa13b2a4c48d6ada0855b42a4d9b0ebc8b19892dac184b84bada2a58f54d4d)
(br 165
(k 7 13 0x17636cd5075aca30aac97a0c70d51c231ccf2c2578384d50d51c2d58b939c6d857ccf1a739cd98db18b33a36d8358c23c584c70852e4584b79b61b62bcd53dd6d0b09d62c22fe584b8972b1a9a089abe1cebb83857736c675596149d)
(k 8 15 0xc59610ca9773acbd1371375c46885b8215131866a97a18663875ade2d630c10a7344e8678d31ce30c95644c497217f2ce708b38d598f25431c39c50d8f214dcae212abf8488c52e2c4972da8708708f9644c48ad9970b7644708c35c4d50bf8eb2442e2628cf18e10a5b94a1ab294c30d59896b4b89722ee0bf63c8538561535631ab0c556c2a4dc8a68c7a8659c852222feb09792e434e59cbc9724787081a72a4e10e12959d1f43696117a63868561172c58468b509312e5c85acbf07d18a5783e96e2ccf909710a2ccbd3542c61325858730c294234d50c3264f50cb0d336c458b0ac62c2264c33841b65d96305996e4581b6d696e6985b9110f65c82cd49097966d6ac230e6185b85bac22c26d8c30db2c24c8c39634448f3ad6f5b40d50e12d65b82a4b939d630c35bd6d0e756c2dc16e39d935b559039d71186b18bf9912ee2c6b88c38d55b4e153533)))))))
(br 174
(br 72
(br 117
(k 7 11 0x498b08b096e628ed0cd96e54c498768b7314b905c8bbade54cd32f42c2738889723b4c309d88f0651894449d9425c85c86255b166a98bb97f2ea9b8225495bc5fcba96f594bd0cca76132b298a6d860c4798616e5a8509591b65f8284c32742764c965314e1)
(br 115
(k 8 17 0x13f11658c61c55861ac6d38618b91c23159905fcbb9b633d890c19a233c62b324ccad88b1912b6c3aa618614b332688bd2ac3141a255b165c850c778b72ac499aa0d160c708c5584af02a4d1384314c30ab33c30caf0c30c354c8b2223b4344584c32dc132629261720a9116b59a21566785c986315130c326c172314ed2ccb50bd0c310a564cf1a73162dc265613144ec224b70f550cac8b9354bb1671135ac254bf9590f5222cc96b2b65c82745c8ac8b969d9716b11f2e5bf0b593a2d655a661720b92149518a17a3149d6841c2b59675958b0c48b5ad22d64c9ea2bc68462d6b44c2d653ab20ba156254b3b2e4cc2551f2b65c9aa3421c258d6b584172ac8cead61c20ba56cd1159132224629aa2ce2b688972cc85b8254af354438b313623e4cc8f08f97a3d45a8479aa266709561332acc3972c585c95b16b2d470ac2bb86c4664cab6e674d18bbb4e9995b54cd3)
(br 119
(k 8 11 0x2765e8889722765d858cc72a62d65dca99561125c86642d5532ee5582e94317a5c9ea6986984caca6282dcb595e15917ace8bb961524c31633062d636ca916a26e5da761462ec5dcab099183176558664ab172264d35ac2eced3d4d105a96b0b560cac8499ea1ea639562762bcac8ac8b5a22594bb98e2b24445e8c195e0896748896ab19861261125e8f50bd2642ac5eab207d2ac4a8bd2e42acbb95e699aa1832bc5f82a59705ab2e5bd491832bc58d6530c1492845798626658cc195324c15e618932dcc70f50ed2b2bb95328c4ec5bcc336ce1)
(br 122
(k 7 12 0x62431c5d9722d609d15e624a4ad66385786254931cb73841432ac5d95e0f20f25598e6a82de2e4cf12c2de5b85b9aa318c59653325581c4428d533c10eb79772b65bb360cd98e5b85b97217233da11871a1254d50b9332354930b719b6856f57c10e5e8bf956a98678a49022de0d12658b2ac264c4aa62a62dc5593a05d2d4678224b52dc4c86384c8448ba559a23159917731233e15ec58694e0b16bbad21564c9aa3321121432545d78cb95acd3)
(k 8 17 0x11f30c9d858c8995218eac82d51117a5c99e2ee146cb85acab0c593b65c5ad8309d564c32bc5acac98e0ab5ac2d6ccb2e584b78cb95e2de07d2ac50858ca109361c57986b582b2619422acb5aee638564c73442acb78c72fc2d616a9b89b95e16b284c765c5acacade67a921322bc674cc98b0996a4b498e3b42bc558a689931cb496e19967559594e109d161099664b7ad619d0ceb32cbad65782754956431c55aca698c58992762dc2349dab20c32bc255590c2ab25a4c70ac94e254d3594d50ac97a3141768893b2e42ac19962549058d9910aa4879674a118a7084289d34c58c2a62e49530a3153b1636246256d08f0bf4ec524851262ee18eb193b284e12a4db)))))
(br 90
(br 118
(k 6 12 0x5b41e45096d3aa47cb193b2e4624f531444c44d6d054a2244cb697216e156c49491892865c9ea678c48e904dcc32a59d0cc99730cb08bbade33c3a46198ea482fce9594e1)
(br 136
(k 7 14 0xc30d51729d856cb939c7242eeb79c934c15619f2ac8109d1911342ac6d26461cad8ab2e4d302e47934ccf0a195627c0e4b73459906993a02bc519a277912248711422e4156688a1665893d44ece907d1960d3186b79ea2e4eb)
(br 181
(k 8 13 0xcb18b0d5664a984cd8b2c2d4a261522f4c339c1265782f457965196b1949276619de0b731c698cea760c744c698fa7482653b0ab276748619520d53a419d2ad992a4585630791324e9ce0e96a4614615a96c41b5995942c62bcc31a51894dc30c55932cc89d0bba6e17f69d63050a2658d9931c2ad6f1992b6b0a92708196738b69aa1891f4e11d29d97236236232ee4aea18631654cd31964c82ac992e432c6789908926e5bc63b622e25cb120d31e42ee5b8c31ce4486245d2e408962c2e4e70d35dd7516e0bb91255b126881365dd33336698cb2645241b49933a7082482e4d35d4cf664f5)
(k 7 14 0xc539c39d6d0d3ada708c399d2b67593b04dd3b3841aa898c31d62de7a912061ac62a4e70d51ce9d8f51d627670b321ce18644da92da276708f2030c9d654e70e72ca0ab13a51a767096d19726e7a9321612de22615ecbaee708bb98e34c678e70b09c2688a19772ca56cb79eaa4862ce71771ce34cafa261615dcaf98358c60cbb95e2c20fa6a8e14ec584eb3a4b7))))
(br 84
(br 112
(k 8 15 0x18b5ac2dc174ab13a61805dcab36d990bbb3258d6b13ace8fa658b584eb3a428214e733254c9b9262d61561264e8b70bb8ba658b198ece94205dcc58cb2756b1974dd9d0266698c36746593a5b95e16e30c2fc8f0b5b3269c0facc8ccba21964eaee55858d970bf1631994ccc35dc2eeb5ade9b8b185b8cb9b6bb96b31d491692da30a29ac892a624cc876830e58cdb23d77163306b582e48512a5b97e13a2d2316bb8ccad6322b1b0617260c9305cac6cb9863322c6a983e9723129b9a20fa0fa4e8b932d3b)
(br 117
(k 6 11 0x16f17a5dcb70174b931434e6298354ce7024cb92a6739860bf61cb18b684e972768ca8ed1ce2e58b17714d39c7b98a1874ed3707d30a5b4a4ade0a360c5dd371115bc44d532f4db02dd6f2f4cb)
(k 8 14 0x2220c49ce5c85c9dac58c70889a6b7869aa617a2226385e9ce31233a31c274e717ad482f4c75b4ed09d31419e7683b5912da6d8e69d20db64473469d6d16d2e2c5b12342112678b89774ccad98b6a41a62e989664e70cc9ce6597219939c6195eb1854c9b9861532c6214ef2e42ac1da55986136a98a68d12e4e70cb9862be58cc3aa61875dc5dd634dc2ee768d16641d26246113f074b22c38f725412ad4ac61914459918b312b69726d8c485c8c5664cb4ec3522ee5b45e999674534b936c678de8c599717730e9ba760fa654c70af33c699d219716b32a74a6ea48bb96b16b34c344175951dacc8578c1ac634c429992e42f4658749a609f62c5c98a4e858d833461c30db58d835fc58d772b661d5339d13)))
(br 112
(k 8 14 0xe704f8b591626c614eb314266579ce5b84f828c1464cc795a4a4889254af30c1125b8a72923d41613a43a58b2dc0c274ab22ee2865b85bcc3564f50b75249505856b2ee5b95e1331263d4952e4d31690f22d25b8b093231232e9b84aac26642dca13165c85dc7913255949050a76619b61260c522cb716f5646d9960b5956d78185852d2748c29420b7099956b58933a4658b48d22ee2ee2eeb59535a40fa65ab226660c30d6b62c790b1989332564cb2641e47494231256c4cd771772c62c6d399965c664a15259d0ab024c61b3a2ad59124a485ad690b5ad216b30d972bece8f20ba214b93d4c7)
(k 8 16 0x7396665831608926d8918b57ceb0f72e4db1673d43165b9ce5e8738c59d62e4c282e4e72545242ee62db12d230c674612a64489904a9860b757d9b15f28659c9315954c12a479435acb93d4d305b93b6144a84d8b90b957cbd18e768af9951365642ed1313b19157c4d8889a608715924cd30bd2dc34cb31767385b93e5c82e55914944cc73a41ea3c830c899a64c861860ca9851ac66d89f13b2c25b9ee5c8618b796e36c1326d8d21262b65b8ad9b65c9d60eb18962ca98618eb1eacc9320f2b48196584db61c5e85b89369c69c9509327cad972738d384fa260bb65405d39c4f9765ca76276759d2628079112bb85ead6739a632c2d639ce90e90e72dc7bab25785787b98556418a579d29d8c305585d986a18448e72be2ee6195312619d316d182ac895dc63ad61322248104a9562cc7934c684c496931416b2deb49631972c6cc9120c724c2548117715644830ca11125dd63564b73d4d5)))))
(br 180
(br 84
(br 166
(k 6 13 0x2261b69d8eb06d5b4c50a99d26382d68f89305589363ce730c24ccf16b1b65f811ec3a921532be60cdb0db5dc3066dac61b6d98cb93f226498bb94914958d6b6d4c738422658db52f22f29d8a98855b4b9)
(k 8 14 0x1990bc9c2a98de81b5532de7095a276276a9832e618c73858b0c7aa611354cdb18eca87096f31615aa98b96f49d054dbd62c39cb906daa69d97a2a611162d631533acb78222b1b165bca9b2a06db162a68898a18a4ec7597a0ceb1654d133a5a9068a7615f47ca18a197958cad1b5624314eb057c2b55339d1305d58ce92e436c6758b06755336d3b11f63c5788f96f32c54c930a1b6a18e136248b1b6a16ec5863aa6ce8ceb1218e1a65b8db3a42a631d9d16b62d8527436a615990bb98f19c30d871a658d530c30d362c9d11f316b795a70b1a0c33bc2be33ab190a708708429a51b652c36ceb14b38463c4bce758cb9156c586288f8c98c99966d836dc5524c79c223e524c35bc0db31eb19de33c2e4d313b3dc2c65c8c30d12b41744f98a1bd30cbd39c2f4eb0c70bca3e6d836d5f58c624558b963ce154d6d))
(br 166
(k 6 9 0xb08244b0a2612a30ea1a766a83e4b1ac26283e436c9513b315612e458436d7f0d506997232c63ac24294b384296628a59c22e553)
(k 8 14 0x7a9622c23d4c50e72c62a67a9722a61f26a87cb16de8628de9ea37a089354699ea565b52f4654ac87c9aa1d65e81a62dc597041c1224d52a65e85e9627a81647c9ea3a4c56740f56655b199564a986da9627615b44d6b13b0c99c2b5ab21791c265cf50cb9aaacabe11f5ac36d4b11f57d8b0e914b385610e10c752c44c9d8a59ea62aa6ce8a99590e71b634cac8eb62c5ad6f2f41952e5611a52967089d94b54c6556f6b5850618b089d9f22965e9726d8578ac9aa079196d498a1121cc628db18632c5d97273819d2258b36a5bcbd15a6140e71b6b098a5c9d60af18534d5905c8699aa314e744c759d20d362c658c70e754c674b098b0bb9a636d930b719336c6aa761a68f8cb1cc332628af0db47c73a961a60b75846a88f98e1726d92a32c850bb98347d6f3858d)))
(br 122
(k 8 13 0xb794b2ac5d9de31c5ac2f5632ce658cf05ac6cd53524ad2ca1632f421d5316b5956f34c172738c719e153122a487914918b54cab0812e4d30af83c98a738b195f2a60c730c58cb75bcd327452c4dcb59532dea48b79f25eb5a0b727464d5301e4c52741a656912cc83caf2ce87c8d1040b4aaf855a965243e45c8cf073b666886dcb90cf5248507c98a10a688408d992610a5588734d9354c2ac5ac2ac791726998e0d117233c55b1eb7ada15f286a98205490a196644ade4dc638679431de5c8c30b1b9219e5c989314ed)
(k 7 13 0x14917a354658a495339c768b7824cef0ef63cb906293a0931865c95a2f4584344b95b4e709d15a74819e3327398a5c9dab185b84085c96d1e4699ce2de5e85bcd330c05d634b917a17ab6996758658af8d517a112c48b91362be58cb59a609d2e4c539c31463d5f0638fa5b85cad629418e5b97a7481aac487c87c99d31ee4aa62963c9ce2a61e579292b6857c408a12e433d6d3b513))))))))
(br 164
(br 162
(br 169
(br 161
(k 7 11 0xc38f70ab39c63c63d792d62ae5e45e58f64c2a5870d190e3463ad8f2d6b79a610e0b10f6538294a70a5166c38b527ceb0b12d62d4d315666863cbc8c79da5ac9b1932f22cc5f4bcaae1e228d8f1a643816ac9afa1a6c7ade678c78f10d10a91a278b560b9b1e54b6e2f23c5870789a24b86dd8f30e08f1745d4ed0c7aea5c4a56ac63d1f3345d4be8275a330e5d4bc96b67434c6acd1afa2e6ba8708dd1a6dc8be97561d8f5bcc3)
(br 119
(k 8 15 0xbe8b11862b415a5d4c30ad27ccd0ad15624cc705697530c5bcab34430e0b79a6beb5e5a85699a31c35ebb85a8d499ac396f30c8f05197e2ac6d8c086e4d4aea37235ed8b1e604cc8d5b2a2de4ccad334c30668bab0e618ab31ca116b09f5d41422c57530c6d8638639363346c431d7530ced0d132a18ec9afa1a26c4baada1b6152698c71bd30c14e6199a1ab55c6ed8f2fe2fe55d9530ebe8c79591995ac19acc9ab5f43c470b7a18631ced704384698d1159335cf1570dcb56c78745935dcbf861b4e1bb5f5995b4ad5e434c04d926be8ab34cb51b61363262b6bf826ced61cb7956639d20b514a5584689d15a4cc2fcb53846d856cc096a5bc2c4a934c133174b78ad38461d811e2618468a50e10c7294ad0a90c72b4c334413e2d4589d631c4d8a513333231eb19ab2de142294c7b0e618224c334c3562ee2856f30c2b4a5885344db3359d)
(br 112
(br 116
(k 6 10 0x9d1ba4983b434d6b2a4c705a49d31cab15a1a61a6428ad0999ba0b6be8ed2c62fa5ac8b2a4bf0c398e0a96cc152738ab2b44e9a65a81da4595234ccf)
(br 206
(k 7 13 0x5bd8f09d0b51ab2a434c9d2b57d0db73c17e998c70c75ac58cd119930d591771b62d63448fb1e0db2757d5a4564b5821cad5f581019e6895a6d9595e4564c78a58cc96964c24c6d9a72a45a4cd2b2bc8b1899b26bf88f88f90e63c5ddab09d1692b5795f45a421d770cd2b2bcb02d9811e43afa1a631c63c4397e9986048b2c66184797d08f36cd11932eeb581861a63a9521846695a0ba5a8549992d2468c09322d2429a75e56d)
(k 8 11 0xd7b0e5b42d6e0afa3320a91b5cd1931990d364c6d5f431ec98c99bb5dc7057f1b969d6d5e437a5f466dad5fc6645b4b1afe5bd8f0cd6545e434d6d64d1f0ccaca5e4d69421872e6c088f9c15f447cc9ada11f64c5f5871a323ec08d7b2a3026b4a12b5ed056b322f25fd7d30e65417d5e49908fafa0db1993b5d11bd654654e0afabc95a548d997f2e25f4678beb820d116a69a3e1526642a4ed1991951c15f4a92b57964c32a508bea3e33232ae69875e447cdd605d9)))
(br 182
(k 8 12 0x17d34c7686ad931775d45d59933466c66da719b5fc2b4bab320e5152334ed1a2c996631e1a216a30cc7b46b78be9776ac3ac619771771932ee529a2169344ccb1edf8c7ad61e21a6728e74cd9d02a4db2fc09b15258ca51b1334ed33c0ed2ccb1afe638d30ed30d1f07c99d0ab3444c91a079102678c70811f2264d30738e2214d12d4214d8899034d93715bd1bd67431ed59931b16649f1ab33637269b4e5486d82a4db30c2fe4d98e0b53d44d8cd152678d10e51ea334d32b579)
(k 8 12 0x569b62d46199a2de0e65684990a2fac0823cc305a9025684084885a933205752accd18126415abe8cd2a4f50b28732b4356c085595a5a81b57d2a42a49d3a426433ca90a31325886795a0ceade4c9866e829d93053b268f8538990ad2d46886eb024280f56f5792b42d6ce93a1320cf394ad0b53d42c4e95f436c679ba5481624d8538db1863e91f5d41c429c852cc2ac5dc871b6478bc8428d5966438d391e2f2abb3a0599ea5583e9b630cad335b3)))))
(br 151
(br 161
(k 7 13 0xb730e3dc2dc2ac2965595e739a21872d6669762de2ca2c2c3821c5796e6884985bb0e16eca8bab2e0d121cb116539d6b1653b4bb1873acdd1710d5b5e13ad38d596961d952f21c2374b2b2e2e2b78c38c39babe82ed871ab2c2b7b1e06b1a2458bb0bb3756b30c35667d95010e5db320a92ed9f5aca59ab5f430c5f4ed8bc8bcb3e5dad6cb8ba8162788dd30c176b5b3ebeade33e5bc5797564ccf)
(k 8 13 0x6e83b5130892ec5aad62d6688b599a2f22261ce3948b5ac3ad6f32c2b433d6b16b5bcc304eae60e95cd690c35bc2de568d11ba3356504e98e18e568e71a21766e8c319ab5868977186226176c38558bb64c61ad65bc6cc2ed6b0cf64cbb8658cd32637461ae61d2b7acacb96e0b718666852ca90c32d4e7063b0e23c334b306f0a31665b8a5344334549935ace516f0b799a30c6785498e599da2963ac6780f26796a19e549da14b39c3b4c33442a461ced335791a316564c64d6b1866eada2ee5bcb28c30c35ac30c32e619935dc13a618638c31da51ade479730334c3177664664d2ae618f664ceb26b29712842ace91992d25b42fc7698f64c64d6b0b9ad215222d6b16b5bcc35e4e1))
(br 157
(br 182
(k 7 13 0x1a31875ac32eae85cced36c1326584c9b6c38b19862c25dcb19a2598344595a35fc6ad7d036d931d168d6561c5fd9718763c61cd097f1a565c65d8f5ac2cac3ac6ce8618688c3b56c7a860cb61c5fcc331e0e130cc3ac618663c61c5ab26bba3e0dc8d1b4acbad60cd64c688c307095e1f2688e568c695635fc31ece8ceac633abf81f2c9acad8b0e186186665db1d7362c3815a668a936c15e6697617636cd119732d935dd79)
(br 161
(k 6 11 0xb98b584cabac398f057b0e2ba5accb98f0b289d31ecaae65d9ba0eb18658cb5b2e2e6c797d0ceaba2fa619630c35ad873340bb19530d7365c5ad7d02dce75a4619792fa0a730d6b176c38be97963cd1)
(br 119
(k 8 14 0x2fa17d32d5b0665971973941b6cb926b585a96b63d791b92d2704332b596505b9cabeb2ebb8c0977045ad6176e1af22eecb8b4b5661836c64ccb24d7f18f056ad6cf8619951ca2eda708515ac985e4ad1a236221456c2b2bcb2e332b295a2eeae99619a6d811adeb2e1696c4e2af2618fa19a32ec09650db196bc85acbc99636c2c45a99a568665792ca619420569766d9d2b98ca8ad8b2b56bf830cd8b2a5fd971af1d26758f05f9b626c618509960b7575975dc1b92fe33acab2e1972dd7732c5f86885b8ad3345f9b632e6acc35e563)
(br 112
(k 7 14 0x1932c62ba61c2d57914e3b45cc9328c5acab2fc28c1791cceb0b29422bad29465f96e05099a1732c65f95276858ca9264db1732c62f2519a216361c3325ad6516b604a106f4ad2a42fa5493a05d2a4429a50a9142694ad1a52759d0ad3357918719d5dc6045ac61d631975dd9d2855d32c2f2b58b5b1e302cb828ccfb2ebb8b0b562d6c384e86695e33a54afe23e65c65ca958cc3)
(k 8 14 0x23cce8e95ac1ce58ccb1b61ea3447698633a66af217d6755b177342132688ce99a3365ac36d7732c5acbb89930c5dc6e8e95f55d08f9ca3b4344db0eb3346e8e91790cb24c5e420cdb1eeb98ae9651d2518c996b0dd5cd592265d8574ac8c3ad65d9861963d44d8c095a16a264548b21935dc3956347c2c62c6619b647866864cab394b31d22c63a4dd7642b4564618ae93a6e86e9d23942a44e85285656326ce532ca10b18eb0812d4538c33345e4e704eb3a146274a103e91266827489132618cd8e72a48f9ba16b2ec1ce549b62d4e9694b7)))))
(br 172
(br 105
(k 8 13 0x16f0e95740e9254910b718644b3a1770709f25dc3e4af5acb71810bb96e6d83d45796eb59320e61323c891176619ba2f219e122395651c21ca4685b8a191a6ead60e56745bc5e5811764c8385814cd770bb39c384c32b42ac57865c99112618a315d244132ae85dcbf922ce91a2ee39c244c32b42c273855aee72828cdb0db2342dd77214d115d0b718116ed385baea99866c42b2a574db0ce9612745dcad14e13632cbb87d0911ca538489a21365dcad2ac16e2ac68b3a1a2bc9b6b58708ad0ad1e45d45197f2242742b4a316b2ba44aee32a15a3492216b5848d30c5e43e426c538bb8692b47d5ac6195d33ccd)
(br 161
(k 7 11 0xb30b32bc3ac2ecaf3741995ccb1b1e1995cd7d0cd5e40bb3746546556333478b1eba98605db661ca06895d28d572bd9b1a758d971731935e45d861ac6c799e0bb0ba9766786685d4bb374c365c0cd19f374bb1162bcb18669e2618cf63d6b)
(br 119
(k 7 11 0x1792fe5cccd03c4ad1992c62c64d99a584c31613458f07097e32c384c316134458c2b4c331c1365d82ed9917f58c4cc638b2b72ba9860c32b4db2c266ad609b0b19362744ccb594a729962bc32e458af30c32cbb39c1632dc5d8db5ac768b58ed1932acc716b0b1ad6ce8519da668b1846af235e2b4a304699628c5f593674d10d99752ec5d56f0cfb2eb996330d77)
(k 8 15 0x2ee738ce8ad19d58c7599a1753341772ecad0893348f9b633c15a29479132639da0a52143459d0c333a4c82ec9b18610a758af18e508cd0a3175284ca93a15e30d1f3746fc2d6b19bf1460cb3353367458c8f0b19363ac4ccaeaee5982b4eb056ac64d84c9a2bc86783795a2ba4d8dd18e509ca12204e9424daee122574db1ba142244cf3a41ee1ee689630c3274569b639c31e64d6f199142b982849990a2658137431c2d66e93a74b4a2f247c08f265772d66381d62bd772fc16e5799609993a5596b31c07bb024c98e6d8568574a3156578c733c850bf1813444e85f8d123c33a5694215a19d15ac0932bc9ca2ba2ee5fd992de6182b4db31e26615abc95d19934577099956156568db5ac28c2ac31d773029999917758c224d16740a16756316b15acc98623e302ceac26685785b99a2ee5f8ae8ce8d164cb199e09d2ba5bcbf95636c2acb2ad6638585992c62bcc3244e1))))
(br 178
(br 181
(br 102
(k 8 14 0x3265583bc374f72dcbb0b189b14e224b71c2284cb0bb04491e568728f90811c25a846961344ab1b30c79ca5585b9c25385385d96e589a628644c3dcd296f58c7b0344729566985595e2fc778699360f72dca197643844c58cceada6946b05b94e1a64d8bcada2ec7d02d48134c55a860bb50ca133c2ea688ce9612ea2b4509ba2867681c4af1a658ce116d16e638c785095e08f61cd309b1a70ae478bfadeb19de6182259d0478348d31f59d2b42b57918611e5d82449b08d3442f23e95a5585d8c3284db)
(k 8 15 0x64c9b15d0c3374af0d10b10c33446e8e915ecb863cdd50cbb0469a21a2b786897617623430c993742de6e9626983b434ce92b42ac0b73456934ce10e12c434cf70e10ad34c16e699ba15a7495e1ba2bc2dcd12ec8504c846b3a286b687b8e72b4d10c3068b3a08f694ad34c34d5d18e7082bcad05b95a638132d296f176569a6748578ba97616f33c619a66e92215a5742b42fd5d15d142638d326c898574ab2bc030956578d9936c9b6e0e12f25b5931cc6742c42adc144ca1ade7285b819d61cbf8e6d287484c8e92dd5d1635bcd307a8ad34c4984295e384cf02bcb19ca5b83983995d15d58c9b39c19ec996f2ba7a99622650c362b79a50b79c2429a62da196344ef19d10a698e11d209b32c5786990abcb261d23843a4b78872f22de7a9a63a6738578e73443d4bc99650c732ac1cc698870d35dc1a6739365d8b685fcd32de33cf50b79a6778ed0932de574e130cb5))
(br 187
(k 8 14 0x28d5d35664c5e475cd7aba2f26d875de364c61ac6163574d18c9b622ea6acc35bc1ea618c78bb2d430ccd0b55742c6668d8ade2f25f59304c8853445a99d1d2aeb2e69833d930689b62accd0ed30e17558c67593334db8bb2ddb30b70d9b4e15d34d9d2d4b0833accaba32eb79322fe06dac6518ae96f34d9d0ab17928c2dcb79a65696134416a2dd9719736c1322d5796cd93074b26584ed0b504f8db2b4cd2c2619c21631566cc7396a18e334ed1a60a32b4d88d99636bc58c6991e1a62c6518ab0518ad334db674d10e9ade5cc5bd6330cef1a330e30ed88d1b363a26c59306cd9932e0a35e5936c45e59d52d6d)
(br 115
(k 7 11 0x2bc32e5998f156688c30d125c34ec995d34c136374a194b1433b46195a1da589760ab1a629c15e5b9a23b593067942ae8d3a967285f4c7a8629633d6d1132dc33ce10d384bb1eb195d296658bb16316330ed98bb31e5f45f55d34c31e5756330cb5)
(k 8 13 0xa30ed33a2b43bd7558c58d433341de9b9761c13461ded88d1a8647dad2c21bd674a1bca1a62e6a18b09debaade1375cc34abf97956c5b4be85f4d344c5d4c35bc50c334c98d356c2145a8cd05999a768c358c56c699432ec30c5b868d9d5b4176de9ab17d5d472a860a196ad19a6b7b1e6782dcdd0a11227085f8899da1a67095a33a0b3224509da6689b9872962f2b98214b70ba99a598ba95ab19a21d615ab68638e53841da5999a1326982ea558b315a6685b8d344cd166c5fcb186e8e115a48834d6f2ea15a28563334c30ad0ad1ba3949917614215a2856f334bc81e4bb0a1334ed0695632265b8a31762ac30d1f15b5e411a5b4cd2ccd163cdb))))
(br 161
(k 8 13 0x16f15e07c99e13633cb13742c4e90579a131e6e86eb2e7397633e2bc32a1cc4396e5d85d99e68815e5b87b97515e679766683c4b897922c67caf0b69523359905da66ba8d2ac61c23740da374af33439da50d13c40f2274bb0e11ea3b4739520e12bccd68587022ccf08b384a907095257826c8b1a27885484e8af4cccd04d8ad33c6897607a97658c791221764e88b0e12bcdd65c22ccb867aea2e258433d7563c5d5875bcc318f16f13361c5bc66b1e5e4cbb3e33e1f234ac7ade2c62c42f258b3e2bd9733c2de34a334f91712c5632dc2fa2ed970b561c2a42a5872bab19ce2da5d41b45a891152695870bab1eca8d286e89d2ba33456b0ed0866d9f5e43d431e549c21ea5d87099a176334dd65c5f4c38be9ea19ec78539f2162584ef0953756f30cd3)
(br 188
(br 182
(k 7 14 0xbb069da11a7674cd1e24684c8e10993e46f4b8b623ea66d75099b2e5fc65da317563c60478b3664c604c9932362604f91935ddc52d46f46859d1630993946c5bd6e430c39cd33361a6bb8e5714a90578d366c7397d0d2bea6f468cdeafa618664e09e137abeaee2ee1c23959b68433cba8bb9a63362ee69867986d19636e4ad)
(br 203
(k 8 13 0x3c43c49b1ea395b90b71a6588dc9862de2a4e10f51c2d082a5631a15bc6542a4e2936774344c334232a684e176c0af6e4cb1a233c2c4c33c59d0368e52a43c45499d0739a67496a0fa3949905dce15bc2d4bb0e11ca5484d8bb19331ce92743a42a4e518619e7a85488b38426c619e256afa0a90b12ec5a9861866785498e19e7a85d8c316a4d8cc861952709da39a6842ee7d41ca389f21cad0b9ad8858dcd654be8b18d31ca68433e72464c34ddb665775f434c2c661b9aca95a0e10f130c678db76c76d8f1631b9694ccb4ece8cd8f95d4cd)
(k 8 13 0x2c67685d8698c36748d0b19520bb30cb9aee4e8ba8ccb7e1865ccb1aee668558c30332be9ce5699636c15a619da3622fa568caaea6683322b4a90ad13ac9afa0ad39464d993b41995f4ad334e10e71955dc152bb957067aeec98cdadebe8be9d93625d4cd34dc105d9b6326bb8548bb15e26c6d9ce13a31c5a84597632a788cc99a5d4c30ed33a3a4266bb95a58c2bc7b8a92143b5811330ad30c30d63334334638bb9961566785f95b36d933841cec981f4e92ec5fd9d0bb3362fe6195a17d69ccd0e699a13372476cbb0bb67c162cc99abe8678bb19ace9810cf64d7734db30dc9ce1c2274f904d9ce6fcceb7a1e23a433a4e9c216a6883a47d2a426c785bf33656afa3361a1774214f96c43859d335a5)))
(br 116
(k 7 16 0xbb0db17715e5d96e17736c578558558f6169274b131ce10b70709ba54873aba2ba55856b4a0e709b2c4c797719f2ee162cc9c23325a8cf977136bfb8217664cc0b660b539c13673afed2ab613ada815a55b822ee5bade698d28e10569a66956f33c2dc384156bb936638548bb0bb2dcdb049936152898af2c615e7099e0bb39c2b45899e2dc2c45f51315ad3847863c9b2ac5b8ae9265a85a95d1525782c48517d2a466c73aba5c4e134d97)
(br 80
(k 7 12 0x654bb86e8cd6746186e96e2ee3b461cdd19ad08274f91daba8768cd0dd6bd710c09f239c788cd69434a1bb74d957b4ee85cced714715ad0b990a1812d4995746942acc98c32c6cb8438d69c14dcd2b02ce87c88d35a7157138432c16a4d96319716a274c339c17f674bbaba15a32d81384394c70b18bb30cdb083175058aeaca8bab0219d605a11635c4c31632de36c87334ef)
(br 71
(k 8 14 0xbb18630e998baafa1a2186668e10bb19a5dcd36cc234384f90931ea3c45bce130c2267c8b79865b8e769439c0ba15e344569122d4ef1ce116708335752ecc316911a3942dce10e524c15cdc85a4f55dcab1ce69b2e1b630cbb839d750f726656d7734c1a63857d169605a518126658c654c33265bc56ceeaea1bf334d99930a934cd2afa1a630c685b35dcef17d0e74cc4cd775b41c26183353361c36d930e71a76e4639a616231d750ba98639d631930e758c344619b62ec3b6ca870ad2394d35dd976740af30c639c239c1871975d4224af3bc7098644c3dcab33418ec98cd0b744c334c336c2b45b83e4ab177136738469773d46196a13216a244ad08d21439cbb9522fa2b49d38416a7a82a4f51c210a7c96e15a2ea7a8e130c30c30cad36ccd34dc1)
(br 62
(k 8 15 0x6884d99a0c32c4e70d131c30d6f3bc186394871761767396f17d10a5d4ef0b519a4cda516f1c12dcdd07a99e1eabb8b716f72430c73b66694ad0ad0cd0f52b5ad6d4d30704b15f46e5ad1b96545f49901865d9777041c12ed7d0f16b569078b72705952b6011bd15d6dc5f59f0e564cd2b8a0cd1ba5759534a665b10224ed6c5710c306884d99a588e73bc3b426ccd1bab88669771ba1ba589a6bab2e1ba3dc344e71770e521c5d82d46e936177366dc8b11f266ab615b3e5a536a1ca1ba694f9186b79a60cb372738c71621626884686596266836cd3326bb82bc3499a169334b1063a66689863025f4f93bc3946e9771561de618658e516a344e75b43726d8898bbac616e6982a4c9b72658bb98e112669ca15e2ac334e53e458c5b4f92d430c7c96216230c3e4589560892ac9918e68813a4d96e30c2dcaf1622ec2dc738b12a4dd0d10cf2a4668728659ce33db90ef2c4f165d9d)
(k 7 14 0xf113a18666861db93020af3e57d0d11c2738385e91f20b79c2be9812b44c9b930da506d932186264274e516a2ee1ba4299a6985dc7286916230c739a63c45495a18677855863a6615a1cc63d7718e15a4e9a6067274c3385c119b0ddb0edf9a716364c19a4391313630c372999563c58f06fd8f4cd770c78dfb4a999635fd6d))))))))))))
(br 120
(br 182
(br 143
(k 6 11 0x2f65ac1665eb36364bb8598a317621c0e21596748d2cc2eea99462d617a2cc519da24627ca726ccf1960bb9365ac6648d33cab334193574b199617632a64ccb39d3b)
(br 161
(k 7 12 0x1662ec55c58d5f33c33d532763ac61c61d750d1b1eb186883452361cc4868b1eab84b9712765357b30c3129195317d246246c48e761c1ce9db4e67c3ac7386699e3923925a986af819e30dbd246372624b55d58f5e4694cc84dad62ac2ac619ce998598688cd1d6a98af837a68b7257d8f0e29896f57d30d6f)
(br 188
(br 70
(k 7 12 0x8981025a9ea11639424cb544c619ce6584d8bb19631263c6c5711715acac9866c82baac96b2c6578d896a2ba1162ccb530ccf0c30e8a266255f2a65c458d6b0dc986ac8b48c34ec214f53443b458cb8ad62d6a68b494d2041b2d294d564cd)
(br 84
(k 7 14 0x3896a33c40ba20d8ad29d839d635ac336d8aa6dc8d88ceb7ab8822c579022ac618cf1f52d231edeb7231e3dc4ecb595e648a988b3b46f57103917a72b8a067a46ae8618b1a7629664cb1aa65adbd6240c32a664ad219e728c38e54cd4d)
(k 8 15 0xc383ac7f0ed26cb30f713651826ccf2ac344af0a98ba1535d4324778ba0fe324bab123e86c8559de153784c09c53620b354d75324850d915313e4293615e3345d5d13621bd3622a6ba872dc8344ab2763ac4f8c31dac487593b0d930cc9189362af8e25a8ba8b5b7219a26cc913b62426d5f0335b954c5d4d9049936b88d10b3226136ba93b0b53ac5799242833ab88a219d362b89a22ea345590a5b7a2b2ae8b5aeac481a83dcb184daea668ba19e32c2cceb1562bc853242d6ba8579922a6ac8738eb18613e57b8a0da37a5a855aba5d457cbabeac48ba865d755642d654d756e454cc4992189364678758fe324558ed714324c4b624d8e23e8336ba8f60eb5d4deaa61535d4b1854d7522c579ce2a61d65ad7516b2a6de87395ee29025e84f8e71ea32c6487386596357ca99d603c8fe4f8c93341925dc63845956779861ca33432cc916339c3b4c326cad)))
(br 206
(k 8 15 0x57c2764992314a27c27cca9925a89d92361c226a984688717127c89a464ecd119e08d1462be4d99e04faa6649d64eced13b1a332a6055f2f633654d571695dc3245355761c54d7530c5dc624e29592fa63cc30669560ef334ba8b530c758345bf18659aa6b783245a5b32ee534c3177276126b5b2618e18e688eb05b1952d26494d32c18f32ce511a5a4e744c18632a61cb59de6685a48d3442d64d8c333d230739363445682f523073b72b5863c24d6b6e4c332c2466194618f30caf04d96b30caf98e09b2be2a4dc8d130ccf58c5645757716330c6c4618d89da58cca8e196361c70c325635755f026cc358cbb868a9691864d5d2c69d9661ce04f8b531d5f30c61d3b15d186bb86f5635ac2c6618559ca1de68a4647b2e0d139c5dc53473ad62d6c799603c9362d6469566685989f156a9818eb18688b199adcad61875357706656b2dedeab231e2dede97f1995dd5330d33)
(k 7 13 0xc748dab2be0b55acaf9862fa3b56f14d15939c335531772a638654d6330c2ea63d532be186c39330c3030d8958d230ed1d66541a4534ed30c48d8757c195312b19869d8c48a5aee4ccc78b19daa9bcad58a986699e1da38aaf8afb1230ebe8665532eabb98619eacade65cb3)))))
(br 161
(k 8 16 0x5586c8d130c2fa1975d49b5ac31257c9b5745acaea9a67832e68afa4cc19e3357d5e4664c3179054d7933c738dc986c78625792d615e738bc96b30d975d42f22d6c48c4b2e0ba936cbb36678579ce32e5f4ba97930d5d56415957cc31ce54ceb0534b339c3ad5f2d62b20b89a56acba8598ba946cba9ac78c38478549a215d02e9362d57533c568d122c57b2e2eab7ad63125e55f30d6302ece718717d5ac30d892e63ae5f57b65c1466885e99a32432ebd98630e55af2ae830d7d061cc953430e57ccd5f5795a53b)
(br 119
(br 102
(k 8 16 0x5d8c99732664f84f8bc9d6a980a126c2c4b191eb58ca8b1942a995f2eec386156b0b4b2e60428585534b08d20b5b2eba8c39635357115f31e35607b5ed6b2a6bb93b0b5aeaac93308d32a0ae4d8ac9462bc564c79060a3534a997118f5653318f1a55646b0bab2eda864b56b18af8afafa2ee5f4b89815ac57454d755656f6742eece8275751532b4c90b19755ac325872c45d42b45dca107927446b3aac8ac85d29ab8af2618ae8b514e28c2ba3e8b50b19755acb132c046942d8850b3a13628d4d58cd586b0b185c56323d975d465ca730d23)
(k 8 16 0x2ea01bc4db3a24c654a12f223d6b65c32ab5a6673815d675992c615a2ee2ecbd5d4d15642eecb8930c99a248c08d64cab5ac7385685ed7718ecb986ac95e0bbad654c2a66385d4c39891f5775f4156b58cbaeeae861ccb04d99658c19cb197711e61b2e73b5e0175bd0a9575890bd2d6ba9a229a6645f5870bb95a4e96316b29aba85d47d07d5f4d132d793d45a42ecc90c9ad6be85585596a1422ee2b25cc49b2e3e97a3255d0ceaba15ebc9a22f2674b49ab2c661a762c62f22eeaea7617d07d1bd972b2163604932de0cb274674890bbac655c58d5f2de47824d7911e569926185f97954ceb))
(br 175
(br 166
(k 6 11 0x589d60ed14e7584f99a5d852829c9f3343b4c92cc61c574b33566587a98e2b267822d690bb9d63d58730c67476859833cb330c7482ccc30599866783b49b31d9d65d63)
(k 8 15 0x6182de65d632341792de469968985a8a7196758654cb1864e829ceb1865684d8cb061d9726cb79862b42b4a73359d18718722c2cc63a7e0e718e5a85a99eb180b565d9d15ab18b1ade61b5a19e1866687381c4cd33cb305999a6386686696630ceb3b461c32ac38cd5a430e335772b215ae0866a3e15abc8639d2cc82947918722c67599604196669ca0eb22c3442cceb093116658c761c18675865b564e832ccd0cb44ce50e7166196648d118e33c6245696f30d9911c1b355d99356b9afa2ee4ec3b4d8876b12312c3858d590549962b2364bd159344638bf98633c64ba21c35646199aceaf20649d649867ac62c670cc39661993be61ccb44c61c3b45997958cc30c30d39865dc30d8935ab18738c316b163564cb2ee89b3acb8ce8cf0488a930d635bd5d))
(br 189
(br 70
(k 7 11 0x5dcc302bc539b233cc31eab58978678c35accd0de97a30c678ed19aac830d130cb986ca92305798619d5accd5dc3a42bd895645642b265a3e18765476874ab2cba76ae866826cac9b22cc538ad30c564bb84589b0c32cd6333c5ac898b5a7630c2d2de8364c34cc3d57963c6685086199a2b55932d4d)
(br 77
(k 8 15 0x29c768cf16330c18639d631da2c6668f50c344d6b16b0c358c33c618cd565231134bc2842cced0cd47c5ad3313319e6acc31d2bb85a8638cf3b447d6b1571ab674c30cf3a4599335f458c3b5770f533c2ee18e89ab6978898cbac65dcc31231860c730cc4ac61ce2fa2f26699e7a865ce70c730d135ac3a647ced0cf1ca18639c769423a448d1f5ac48c4f8c30c333c15e3e88b1da1da4e8c315a738cd99abcab2ba867833d630e744c538b19da2cd970cf159284b498735619722c6386b045b2e32e63942b1833d972ccc30b199ead81ceb59ea33444cc308b1869d830d5760465ccdab2bc81ca66ad616b3643657730d335340e965ca69ce266564324ac8a6afacbaee186195564564e5192cba7617756c56ccf18716333cc348c5645dc9d9590c31bd6556305e9ce31d1365c3a5335ad5d)
(k 7 12 0x2b6898c30bd48c768618ad1da3d56b0f52d61a29dafa1921869186753b65432491aee276be8738b198619630d3b1eab5aba1b232c32c6c8659ce3b8c3025d8130c4bc918ab1ce7a93b5fc32e618c7af2177324488ceb022e27a9b23a42c6659ceb48e508b33d4d)))
(br 84
(k 8 14 0x2fa30c3ac44d694bc18e898f50ad5f56b0508c930c32d1357432a5ac34ecaaee5f55d4ec2e229c578eb36430cb30b31b21b2619761636f45a4599ea2d2bb864aba2ba55cb1b02658b598e2ba604b899ea68528f5089ad62d62b5796f46bc30e758688c32d6deaee2a656cb5b024ed7d0a992358d951131533aced1a50ed1bd332b5a2616354ceb1815f49db3a1331331871dae999d1b165cc358c9f8b19a52ee6055753416b39cb7a261955acf5033d9d2de618e758cbe82269b8f55acbe8534c33b5771630cb99630c2351f5acbc8ad8f55f53b08f9962761967a9635e461cc318e33d2357589)
(k 8 16 0xab94e2c66649fad624618ea98b1ad62a67596a2d69985acd88caaf2b19ab3324ccc30cf163324ed15919955c3b58130e5ac99afa0d8b2e619332f21634cd8727e1ca605575340b53242f47a98ea98cf067aa661876aee18654c74ac624656422650ad62b20e519e6388b5adaf0c358c33cb3067ad674b2e1812b2ab889ad62cc5ad772c62b274b6a47c2ee27cc70cb3ac7aab61da32a32aa99d617a898d995b30a2c65acad86195ade94d0cf3b55907d1927aaf2ba864c58c5d85e96332ce75642f27a99e2b26188982f5970b1b2e459860cf6bcf55ac3945e4d919e324ada460b599658cbd1661ce5a8bb17e1b2618c94ed5d)))))))
(br 174
(br 155
(br 157
(k 8 11 0xca9ad5ac1d2708ef5cc2e65daee18639e58dad33605dba677aeebc83ac5dcbb0ca9772ecc36847baf62d62445aca918758c2ed770c391a6c8bd9930f761cb1af2c487796b312186625870e91deb9830c778709ca61d735e5bf0b99de1a73bd632ee16b7cd870d3ae658c61433ae0b0eb59c230ec48364a71d60af30e619763dd7b5942cc37a6557b30cc98b59a3326c38648519ba1d67484f85096e6d8d186db9ebc8c3166b98624db0b29d66246d96e3125e4375af0d39466559d30c3ac61966b1823cc30eb2bc30c3ad632dc27c548bb16e6d8654c30db1cf2ed73326394ef5dd97)
(br 181
(k 8 13 0x479ea19e6687a817e31d773845dccd0cbaee57b260cd1ea63860480c7b31c285770bbb3a5f9c2999560e15dcdb1890b2b4a2fe33d892dc18e5b8ce99acbac60af384d28708d0ac6bd8bb8d0ac65485a870952334ef0e11892a45b8ef0af2c6c384e8ef15e5585385398e152334ef09b36c6eb3a3e819d654ef3346c8c49633425bc58d973842b25dccd0579c331ce11773026cb8247831c5bd7713358cef0c719a6d8d91ba0cd2bc4e8cc9db2de19ebd9875dc15e2ee6659d4cd8119717f2666546a5976746789958ce1284c30d918e13a1332f66198e7086184e9c25b818e708e5674bf0ed1523840852ace1165342bd9ca1567499e0669561b22a4bf3842c663b2e19e1ccb736d13)
(k 8 14 0x30caf3842f672a260e532abd8e15942265b830d7338559061861ab2594e1028d65384152cb9862b2c4ac619e1c2cb8ab8b30709463ad735645656514d2ca89b366d8385a30c707099f68ca31662ea61b2e0e515ecb830d9767cc3ae634619e2dd135ec3746c8668e52ac31ce10709865ba663263646ec3ac58cc316344c73cccae61da3a53365c0ab33c75b2e1d6ceb265b816ec9b7e186998275895bc578186ceac6678b187299e2e658cdb09f31c1466795e19a58c334af30d9738428c2bcc30e95cc1a255b260d12ace53bd59013676a26678bb1d62ea5ec1b2758db2de32e67ac60d919acb9ca2bcb716f0eb1dabd9861421ca33ab196e2d46387595e19d44cab0d197b15e14636d636747499e2c661c6757b30ce10b716f19758cc30cb9862ed7b1875ccef59577)))
(br 176
(k 8 17 0x7098748c2dc8987457b3340bf48ccd8e91ce5a874848ccdb3a146d48cdb5ae796e1a61469195670aee31234a898385895dd6b0cdb3a30ad28bbb129d830ab18d79734ece13522e6ca89d9952fa5eccd0c48b59ceb186756b44d8718733664c33c77ac612322634c6193a58c30c70992bd9890cd9930e158c344cd73c19938448b5ec491e1631ee3957b1a659816b31c9d199324e13a57719d193336bbadad085b4ed0e51221b62f65dca18c9ada6249b364364c34ec3947495e1861cabb830d6d36c5ec5ad6d3b4cd47c6a46b430d8958c74438466b4219a30d6d1af18644d895dd6f)
(br 183
(br 181
(k 8 12 0xbd1da58c35a6d8c31332c630c4444799d34c186699633bd770d6aee32ebeb3e332030c9d66d7767419734d771861decdaeaac99a1560c497f284c70d934cc30db1a530e1ecc496e18e61ac615616a1d25587496e1564e9a61426588899930e2ae699861e36bd635dce10c317612a5b8cf834d895dcab0c48e08549692ad7734c2d41a64eb822ea668d930c8f068d7d30e6186eb12a19ea1c231238468823cbbb827a8e934c5f834c8f19d0d32ac284c730e708669da61834c1bcbb9c2559960a11a25581ca509c25f8558a932c618618a91a6639b60a114e638548539a6558e933d13)
(br 175
(k 7 14 0x1eceb0eb5640e4b62675a307ab62f18d89c912add97b34d7719f18e166bb99e0f50b29c22ca7a9a63465dcdd9d65b8274639ca3d43d4cf2cd63050ac618758d9d19b70c285a31650b734ceb0eb5cc5dc1d6bbac65985dcb70cb0d6aca33a32ed398935abb96eb19c26d8cc866c66d772cc2cccb1766da261a609934da31690d333cc730e3323324696917761c9d0ed0ed19e61ded58cc3)
(k 8 15 0x362674c48768db6f437434cab1661a6678698db31c5b8cb8ba98e61ab218667c2e638418eb998618e3759356434a34a7098759418e709876256336da70d31ea08734c28c4789d2f666875ac61d64885e466c8f34cc98d7ac67a96e14633c28c548c713a23cd30b713a659c232e19328c23cd33ac2dc5f8cb8d111e5199338461d6336c68cb18d7af61da5ed7d0a30ce9a64797566c2c6cb92a14623d871a32f65f9860f508f385a70f55d468d9d06d9662c634cc319b2ea2c6ce9b13265b8648ba9ea55b2e3263c6b19de16e1a655af6b2861823c4e9865186197e1b62da699972cc58c1e323ca3382619892f6d784a8c733c58c64cba8ba9a2674146998de9c934d9766cb70428e49c119ece8e91975d59b2ac1c12759b0e11d216672af632ec9864d753357d56577)))
(br 190
(br 78
(br 187
(k 8 14 0x748ed074b42e485acd31d2c38748758e91f48982d5573846eab615b55cba9931793d4ef0ef0ef132e2877a9a192ba8779d2ee868d793421da998d1ab6332332ad9c224652cad8b31a668c3853317964ca96246fcc3868d872ec68d1f57c30a6a42ac70b5e18676a6672439466b420739c2d09d21d2adaf62e61762d656cd31990b5b5e1d6748b3725731bd68ddb02ac8996e625bd1c2998b98548eb332618a316b34c535130ab4cd9f11f1d214d4ccb314d1d289859986bd847866a3e1da598759d2226e48ef5d43d43b4570ab1da3897564d97)
(k 8 12 0x4794365d6b027d8762461abe2ea34ce71732fe13636d9706db2e392abb3639232e728cb9736655f56457c738c30cd18632eb58cbb361522646998739c61d5f1975d4f5654296ac86a4d299f564286cbb2a1d267da357ceb0c3a4618661c3a4668c30c331d975ac2ccbc8e957d1319919968c2f21935e58926c5e45e5891d2d1826dc11896955b1891af1d2d09bac3861d9b1ce2f21923354368c74830c5da862a42bce93743758965c32c6d8e70dd30cbd8cd47d3b))
(br 85
(k 7 14 0x7b88105dc5dce7186b59c21975ac65ce49811972ee99b5e2ccbc867d9750cf50cbab6382384cb8cbb123a56b44c32c624e71de3dd3b2d4624625130ac913344990bc8992ee3e88938434a6892a1125e8cd39465c26634ce1072a6664d6b0adb12918af16b30d770a591e29a62465cbb91eb5856d4d5e4598cba867a8c98bb9761895e4f71a507ab0ec499356c326bb8bc85da863a5a365c1a2738e91b63351f4eca9)
(k 8 13 0x5e8254d317e708af05f9c212a648ed3ac5dc4486999238432a3e9a27a83ad3b1a239c32e32ebb9572be7a8cd9d66981f45eb0e1ea4a84a992222738ed30c65c65cccabe32e27c65cc317939d871975dc4ec3a5775942fc5dc919a6ad9c25a85f8b50b538434cac9a218144cbd3942041a6708bb9d65a875865cd35dca91970ef1a6bb87ab4a16e36c6183d477aeeb5b822d6a1aea17761c5dd970bf56c4ec34d772a54d0e50bbb0ea68a69a6af99a05bad630e19e69abe7a85b86e8918fa1791f4db2a44a891891aee5a9c217a25427cb544c0e12d41c2479eab5854abe6181c25aa221875dc889521022d575334c7)))
(br 99
(br 211
(k 8 16 0x1baac95f16a2a42f4548b51a25dcef02f5633b45a8d91bab685987296d0bb96d394ab2be61c5dc2cd5f0ceb2eb183c8815b4ed26c30c4443b488b2ebb85dced534a91c70559cabb82cc5330eb181e49b166768b19865b899963146051b2eb18b99635acc30c348cef3346245ecd19732c6af8748918ab28447aee0a958cc389d30c6fd6b15f1865ecb986196d5ac36c53433a50abe6196b58c06d94223cc358cc98d314b28c55aeecb8284336a69561562856b5dc2ee30d6b6045dd634cc34c565731861d216ece85b9420cd2841f4d930c30cb558d650e19a357c30d7b1775cc2eed68508a96246b565186b1af2708af8c3099aee58c12a5b8b295623d6b15911e58c11e4e85a8d924c54ad661b5e16e2ee678bb9861a63b55f2cc66caf97b2e618657d635e4f5)
(k 8 13 0x33c27c27cad9632dc66c1d25b8e15cc7b15b0cb942b19b61931972664d8a91dea595b2ac65c9997330d770384f72c6bb819f39ece8c4b827087799abbab65cc59409f382ceab664d7761d230c31ea2ee1867ab461865e5731771ea59447c67986b18cb8e933a5947145dd9d5e4624ce97930ce157c15e58c898a12dc4c8334ef30c2643d4b513a698bb8df9862c6b28a13840b765cb6aee3842c6d28e11a6b29022ee0f6274e10cb1c2b18f504e9d28982d4951220de4e81bce12842d4992e647cc36b4284548b29c22c666814249997384c336d6b))
(k 8 16 0xc499b44d6556c1c250c4459b0e159459456ce56258732e9d837ec4a4666d7f0898f51330cb48ce11d31ea33a5e4749c25b4c48898e165d930e13354b3461d25d59b1973121a61a362434c4eb3a918e93847aab61b730ead9af0d4b26e98674e11d2342c4b4666ccba76bb8c396506193a30e548708c32d42a4c926c382adb3e1861c23d49b5fc5b47a91318667da309d16a19633cf50a93242a4c316d68d970acb3a2fe2fed1a222caba99a2761b632436d131a64386498602d5af624648e921ce10d31de3424cce10ac9923a4284e165c9d0bab2e668548cd1c132e266c4b5e7aaee15e1da324c347d6b))))))
(br 186
(br 102
(br 119
(k 8 14 0x2bc6584dcb7b3a58d772f250c5196e1734dc23cdc86548f2b258d371631972ec69d3330e266b898eb58b5ade2b2b08d793707b26e5f56b1766ac58cd89872d6b7aee618c99632b22fa382b78b1936b585ac51aee5cc5ad633b432e9b8705775bcb0986076ac69b8b7986bc9b62861615dc8f1975ac29c768cb9864e82842eecb936b58ed14e1ab58cc331d230bb94631c0a529d950a75e4eb0a70b121c26cbd34c2661874cc8f1995bdaf2861da61d790b13725bcbb84198e5e85dc2ee479da63dab18f2b2998dc8c75bca130c26c56cd109b097136768594a3344bd1770a15bcc336d53)
(br 161
(k 6 10 0xc7872956ac83b559584b784d8ab2b22de63cac8b79ba6186788718669aa62a61da5accf1972ae356a99861a60d22c4ac9864e863cd32d6664a99562d6b79ea2c21a6b5ac6027ca763cc396f54c5b454d954bceb)
(br 105
(k 8 13 0x2ee1ea11ebb8b11771a272ad62ee186ca95b05dd592ad3319d1c903e93aceaeeb5856c2b261a66bb8cb8deaca382326cb8689cabbad647afa186382156705591595b5771775c468cc3868aee15661aca03948f2b4db06749d11ebb96e1f211ebb8478479b93947057744cab0cf04e9eae0986b5ade2b21b6b2853a46b0829c8513a0cf10ebc84d95629c7d099aee30ebc91e2d65e42ad336bc31e61d792cc5dd1f08f2f226c48ca314e1025a85dd6f266558204b52464ccb30ab47d6d0f70678bc9563e82ccab29c2f4c33d47586187c85995605723c4497a16623c813d4b570553)
(br 91
(k 8 17 0x4fc30c899954dd6512358c5dc91ab62ee565330c324613326ebb84dd6558d9d5ac44c759632b2bc8ac92317715663d6b16b31eb1a3e15b2d616b30d6f5645ac6d85c5612d67cac61865bc5bc8f1665e4f516326629c564d139413a618b78c34bceb6940dd18e4d8db1cab58bb96b3442d64d9da226c385acbba6e5bc6e86e98e61813aadafa2fab596309d5bc2f4728b59b69b8b58b12e21332ee3d8c99235944f8c3564c76742ec5586ad6f2c61335dcb196b3b4c30d11866d8eb23c5ccb79630bbac66889bb2a29c5bcc316f61c5dc30c30cc7565332cc5ac2d69bab21a526e6656b58c5656f5e45ac4cc55aee2ca266acade2deb1a3ecb8978918d68c35acbb92f31c66c5658f2eeb7868d775856d)
(k 7 13 0x1112b2b786ad9d266a986da3e0db19ea9af232e5e56b1590a15ac97872a4614e17944c156b59771f4e533c2c453933374618eb15b04f8bb2662ccbca6e274c30c30bd07d67459aee1669798e142214728890e56642ac58cc72fa3c99e7687689199b13e266bb847d6b2ee618b5a5e63829c618cf5e430c728ac84490276a3e2ee30d3354c54c0813b55347d615b49b)))))
(br 108
(k 7 13 0x2d64cc54c5e537534624528c927444c5acac8a5aa629675b121d69b97a15717158c971766185653709b0b598e898ac9d65e8d2ac21ea14e274eb5bc5bc5649b95e2d618e6189d3d430ceb3743d430cbba6e2754d2dc186326a986d8a9986b793a2a6a68b28c32a65bcbd34c16a30d531ea2c6b7a862ee66c9796107594e0db26c5e4eb2f426cbf0a596a6c49996f2cc604b7986a985b87a9922265e833a99936528c331d6d)
(br 114
(k 7 13 0x5a92f0cb2c273816a29cb134c2de6997aa98b68bd36c19731c9b8a70c71ce9983756b3443457956432626e4cc7d5645a85b8ab345770998d11995acbcab2b695e0cf0ad32c68b3a5e412ec48558b29232f4a98db31c54c624db2fc5e4bb9890ab284cb1890c9b12b599e4d85e4b299e16b2f4c75ec2d45f45f56b1a22d6b795627433c0890e4115590d255ad61592ace70b5956918db2b459412255ade5f4bd34d13)
(k 8 15 0xd30b5a866e9ea18e1a664a2614e2ee54cc33ac17ab68648bd16b2a6b69de3b41662dccf0b596e2ee0e652d532acd105999616650cab0b354c618a199e7385bd6b2a62ee2ee30cb298e0ab19eb58c35bc192428705775bc324bcb02a995a2a62d654c5dcab186b797a0c75ac6e423c7f156192b7855a86a9ada32e156b79570bb8f232a5dc5dd6f665af0186648fab58389a354d8116f2cc2a6caa86be9a67a8688cf2a609f31c31d530c72dce90ab2d65945845acc0afa739a6186156739530b785dd332deb59a647858cd32cc54c4eaf27a82ad6b2a6b68679da898325630c089b2866496f0c9584b6a5e1365bd531ce25e302bb95307796d13a64ade61809d21cc09922f473aa62ee5b854d6f30cd33acb5))))
(br 180
(br 190
(br 114
(k 8 14 0x4a83344e9c213a5b8bd0db1a632c334ab2a434c9195ebb86d85dd9332c5ea7619631c2accd15e8981561f5811812a4e10e15b438465a7616216263a2645854ca908917a2a56d1531ce5e439c2a553654eb15313a2fc558559969d8668e106d08f2b4669628994e15a16634c2a4ab5dc5b8334b691222263ca995205dd7910e34956569c216654c74c6cd5b2ad3b05b4ab2b42256144cd10739c210e2d60fa7094d2ac0bd5accd0e121cb75dc1c239d6b44d33)
(br 78
(k 8 14 0x1761233bc6d99a1ba3346da760648875dc704ab16e2c4cd34c15636ca916e0b7aee549a619636c6999a15264cc73842c43a4c919616e6d8c70588ad384cd44c1a69186e8e72a6ca8654d31c2758738e11ba9d831ce10e734d1322c5ac2f4a98bc9eaca85846e8bd334658c9153384334ef0dd39d3b032d9d14d5e4649c28994e2d61a60cd2dc28c5598e10e699c21c21c2699cebb85acd31ce89a660e99a65ec61c325793bc2f2779f2668334b71bd34cdd0cb99a4cc5d96f6a42a413c2b4a91f42a51f0a95e42a47311f11e35a65c7d2d615a1c579334e10ef17b2be19acb9c217a55c1c2afa86356a99d6ca8d58bb1433a63a6bc8a185d96e3bc54b56758d08bd39c146bc9c29d84f86698e36c384d31ce8987080c734c69704334711c21c25495a33e6bc50ccb8e11f438450ca965439cb30e15e5113d4c3)
(br 84
(k 8 16 0x2a62ac7383e99212312360461c69ad6cd8b10ab39c1d2c39790ad345530558fa2b4c316f0c357cb5b3e0fa3a456b2a133534222998569a230c30d4d0e0a9abc8e91b429a3e861af217954cd16f57738408f3242eebc9c2162324710655bd2ac166688bb19247a226947d15311e56850d110bb9a6478ad2f46e9ea1935ac5382a86d1ea3745685595e6888f8c3aa66acc34ec1873566183c8e75e5530a723ceb09b19336c3d4ab0b7855b2ebb9a61962dc06976c4491e6d86d9660af1a6709561b62ee9192f06990e5dd53276519a218e10621c4d8a3112156699c21a67a83c9d66184ecef0c73d41a6605533843bc8f15f2a67594e0e11eebb855aa60f22bcc30ab16e30cd34cccd)
(k 8 13 0xa98ab07082ec8f3bc7d5ac26c558970a69613bc8f03c8713bcc708f2ccc30338a3222a987b8d32ac29a7098e0693ac8f0f91de3d47129c1e43bc21ce1584888778e26880db3dc1f4d326c578a75ac14d1de479860fab08598b093e53b0e35e2ee54d9d16150c0b6bb96105d0af5856d23c7a8b30d59c2389a22d61c2166b6aa6999120d336c2dc5d8d33bc1ee5587b8d323ce10ef0eb1a6478a993e2ac6394e1a666427d870c90d31a461c7923c1b63bc8f22463827ce12acc30c31533bc708559ee15669a661b60ef5b4791c22bc698778ce88f2f250ce128cd12b43442ee778ab1f4638b10478ab34c408db444bd))))
(br 169
(br 182
(k 7 13 0x11f0cd63c3622de5595230a68c6c57731e66819d6acd32c666b2a618b79bf044464b32192caaee63d9d2866881b64448d061b1e186758649a60d3344db1631a65195a668668669ee5e8384ad0e13445e9ca1ce3944083adc532466c6f4ceb1e654e119b31edc952bc8558384ab0559a666b1e0ab63cc30c309f1ee39c709523941a6c786998664ccd5dd33)
(k 8 13 0xc996f1b71b364d870674d1abe5ad793262225e469870b3a32a77858d9d57d8733419a64ceb2c61c289b1e23e57c275870bd2cc44c758f50a935a0a72759d3843acbd5e43856b26611a2742746f48f97a1b36f4ad2a4c306ccc791f29ce10a73bc31eca830d1f68c6758705eb3abcabe366b5877a6666b0a2be0a90d33353308f8ab3344cc9d19d2a4c30e10c9061aee356899c25482aca93d44ec1debbb5a5ac8999abcb1e266276bc86cd7930c6ac50ca72d64cccd061a762f2d9b6ec38bc8d9aee61c2f22adbd63c12f675b3061aaecd8b5aee09795a2c434cab5e4d6b1e33ac39c218f5e46cd873bc0cd6acc318f0cd6ac729875e55f6054d))
(br 176
(k 7 13 0x3361bf1cebd9132c65dcc0ad61ab5ec47d7f0cd61c3566c8b16045fc5ad632ee356bd866b0e4e9860e119a64c335812c6b58708c795f334c36145acafb2a2be2be4bc91b2a63c64863c5b8b33946753b0db0b327657cca8bbb4263c55b3a668afa8668850c2ee47b562beb78b318747ccd30d6d)
(k 8 16 0x1cabd8f5334c7844ccd07099a9db0e0c34ec7a8e10e16744ecb599ac28186668d11ca9dada0ee8c32b4384d1334748d8ada068aca192b599aceaee2661c23355f070ada97858ad60408c91562c453ad616e1de589a26685b8d344c334e15942ca728b5a9a026d975ad65226162af99a6042f6a681ca10648cef5ac7d0e51de6899abb84bccd29a57d6d0b6abe2bea6868aee11e5e42f5655acf50b58a75945dc5e52f5b45dc5dd970ab2d6998b197761c2d6548b599abca9a16b30ea685ac7d2f2bb93a70b6a0549c236819c579c266829c54a9a4e854830eb2b6230ea699d334ef08899a1c2588b695227456b326198e32e15630c44430d3303359d444d10689ca2a5c55dd6d2e21430a71a269ada1b6898675a30ad0e131d6d30d5f0c398633a3b6dea26b5872837a56a2670889b523ac7a81b659aee156c7853b0e1a644c1a2705772ac53ad66686c856834cbd8ef335b10e11de34d9d5dcc35956f))))
(br 114
(br 204
(br 178
(k 8 13 0xaf84c9b663821c5b95a2bc508c393734416e6898e1422fc5b8c73b4cd05dcdb31cc787b8334b731d8764c21c32ec9aee1113b5632d62fa2eec38b696332e768bb865ac668836d631a6704d4ad6708b69d62a616e2cc509da0d35dc6bcdcac6b5ab2193336558ce8c79961591b66f4ad0cf3b4a138436c65abe18f2da558569b6334d344d6f16b1772ac33cb596f1569b8b798ebd85bd592ee1c2d18cea2619a5985f4e1226346b696a16d3846682b4e11bd5b4898cd675790db0e10ab334cf03e979384c73b54b)
(br 194
(k 7 13 0xb18c395754ca58b59535bc5dcb58a5b121562d6b795a0bcb661a6afb3a2d6356ceb12a985e4ad13a6a43851315f65452afa23eb696a2be55c1c2b7ad63025bc66aa615f2fabca96538638528b108f19d58c5dca9ade47c2a5792fc31c5ad6f2dce10a91111e42aca11622c60e136d770e154cbe95f046b2eacb3a166b099a08d2844d84389b2a4284a514b15347c54c5594226e54850af27099e768bb8658e744d33)
(k 8 15 0xdb5dc9786fc7399b16b63c63cbc8cdab2bba66266166c48bcaeea59561770b35642cd895bc5bd430b519a8f8344234ed2cda1584294bb8911232642d65289936c9798e0db3346981633849334c6796a11f58cb79792fc5e447876ade598708709321665298e1b95bcab0c717e99aa62260e76dcc9aee5642a42fceb22660422247cad335531534dc2fc2fcdb0b50b539c65475952334d323c2b42a51115f08754ce11533ac2a676ab20658ab3859306d8ab385530344e121cd314a16b44432cd1335770659895ac5e43b9c25b42c55f44d6f0b31961ce698cf18e2865589b85693a2ac275113357b06789197716f54cab0a32f22a65598e36c2945589d32ce11d61a22a6638bc8b513657ccf44c32c598ab1535e42cc559da66a962ee0c7956b68e70e71592dc32c638559ce34d6b0689cea9aee708738d30bc9962fc698c75ad134cd7d)))
(br 216
(k 8 15 0x16d3445ecb69731665f86885eaa613a54cbf11f32c36d3758c17b2de9984dcb79da2bea9ac629d851635843b43b5530ed5acb08b1a9ac08bb82dc6dabeb7858d6b1953b4bc9330db5bd5316b1dab08b79532ad6d1770b70d318eb586d8c71667696f05996e36d3758d653344dcb08534669435853b0558cd5856d2bc0db58d9309198e19a9baf631e08734d6b1dab784dca991a5842a65bcad6f433a4893a2a61a64784d98e5e8cd0bd0a93345eccf3b5850b2826cad17a3356b31c5955319d585951372f254cb0a9a2de54c63836d6f16f2ac5dc3498e54d9d0b2adee0855cc0aa632ed38ab1535bd795b5131812c6312b796532a0ed5bd6d069ade2a66d86d8b73348f0b514d0b7374990d32c47685899ab08c48b78a999ac299514d5849d0a69b2162668db4dceb)
(br 192
(k 8 15 0x12f0d5abe4ecb5ac22ac5ac3355f1a14bcc7031e89af23adc523e0ed3565bc3e44caf2e896b67447d8954c1135ac34d7704c98e0e121c4bcd1b4a5593767418ea98ab2cd6f05bcd344c31c2a4b79a6708b79d62c21a25699a478376919c25aca993b47c5bc3acb5069a26b59d20b315e44cd10638ab23e23cd13841c2558cd0b331c57ca98cd1668f9daa5afa14b2de654bd0bd5ac0cd0cd152e8b3a2f4a716a2e8a98a9b3a33a639da19e19a708bcb3a3bc674d32da0b72a6af92f5bc54cab05b88b5e4384b54dc44c3b5592a66395a32a5ac5a8dd1dab08568c716a374e961458cd08284c716118eb5826ce11a15acd3055b0e659323a66746756b23e5385f84d8589c26385fafa0bf2c5610ad18e2accf3b41132fd535e54d)
(k 8 14 0x1590c4ab25b47b16334e2b22266d466ac6b5aca14d58c58ccd57c3852f0b28cd61c264594b55b416347cce9c20b558d3b2262ca2ac2aca73356b1a118f2d6ac8cea2658cd106886e8cd2453f2c6caac216b16a4cd852c230e30e2feb5ac6b28b185ad632459516b1b64ec1b2b197b595794dc2c65b8b29b62dacd8b2b1263c594594c7ada61d2f19b1132f2df9335642b26a4c28de874d59352b2b3a89838466acab1ad6b78898bf8758e1226afaf20d15b5a30891c23925949795f44c2dc6d9d619b5e5595bc52ca91872d65b436ca91b35643ad9555c3848981a66251315255834d1339d6b4cd7d))))
(br 108
(br 210
(k 8 13 0x15b2be17f2dd6b04c986625631331331635acc35345e469c3a66bd875ac32c6dafe1a2af866986b1aca16d2ae605a317f18f68d631592ae58cd1050d5f55d9517f067cc7b5a39dc947c63db55ac24623eb5ac6604ca8b59655b58758416b13a61834cbd0c76f56544c33c30d6b60419e1d2675655ac6155f16519ec7ac633aac835a3e579186614c3abe33a61d9b16563c324af99b34263d2f5b56f18905b8d39b6b189db0e2c6b7aca16330abcab2362624bc8709611136259d16316f624674e130e2c633a61af6b2ad62d65646053353537)
(br 204
(k 8 12 0x508c31d21d63a21d6c48659c24e81ce30cdd5ad5967416b5bc998b55dc9d8f50bb186ac91a05a8a73856115f061aa648ce12b232eb5b3a668384a198558458c5dcb185099266858cb7ad6acb3a26e33450cf51d62c6619bab286184c9b666cc78ceaee624ac8cd9a131263c61a5e2860990da3e8ac8d1186669662d6b18b58399861b4c9059897902649632d62cac796ab0826cb50eb29c58cc32f216a1a630cc96745ccbf033abca96df9332cd53061a3e2ccbc8186669c2ce852ac21793849931d6d)
(k 8 14 0x638639376c4335531ba1d63742f4490758618a71361b6479c2a98a9858cc3384c70cbab254d373359d1533a42d4bd866abeb08af8af96b58447cb59330c938abc8a5861ade2f2af91e19b5bc6fd5f675531531b65ccc399b1875ac384bc8c357c7042151f33a30d7131d6d033d9730c33d792d64cc61c17b30d6b4cc5ac678669b130d6331c0e14cc1c26185baee36caf92f31d7f1cc2c6d591e1ee1c2c3831dab58c186c496d4cc1ea6387597e0da29c4a9862ccd354c346b19875854d)))
(br 102
(br 204
(br 178
(k 8 14 0x1c22ee2a6758889c236d7905b4bb9de4f8659c236c5dcbd95656c5b4adaf2688ac850aee1d644cbbbee18ead9613b43b4b5850cd10c3143345a319d166768618db61c5858f5b40b357ca992f16163d6d3ac5b428c638d498f36c7798619d32e51b261da598ce9a32d6156c39a6bb85ac7698f1d636d9d1a60bbad6284e12b41a659ac289ade2d60b35ec4bd7330e57c5cd6b31c0d33856b1da5584ed7b32657c50d6b16d63c2da59ae616644d875853f01b6478c73842a6478c72c469476ab21a731eb78c395f54c5d06d858986b585acef2d4284bd8d4b2e76a6ece831cb70b73846786d8d30b731c34cb50db54c36ccf5ac0ae5b8db15f30ea998f2b66888f8bf31e6195a0b32d454c6d9a22de61cc30b116e2cced0619c20cf69cb74dc384c744563)
(br 182
(k 8 16 0x31c7056f23c2dea1aa61433846d95630e59827cb51535ac61a3e18e0db52d5315661cbd82ad5318f4bd6f5e46e430d1f2d6192385790d197954cb586b56f5dc5bdb90a59c229464848cb59532eeab8d1a9644afa478b78a9a5e30c6d8bea461c2af8708b7992bb96b31c192768a996b384ab0a9ade2de54ced2d6acb3a063abe5dc30d530c336cb58ab2b5b11ad32a08911a324ed2de564b3055a8612f31ea19a20679124088d3b4156a1986d086b56f372ce81365a8b19860b25388938423436c893b51f58461c2a454d5716f61c54d6330c1c261af21792c670ad61560c72a4e11665e4d10598ce0ceb783391a0c3235630b30a923ca5063952152478a514b2ac793b511)
(br 194
(k 8 16 0x13e33c5f8a10385775bcb08ab1111362b47a8ab54cd31530d9aa6699ee1614bcbe93b2a632a2e6beabe758b193b19d48ca989f3bc65caf95311116f16b65cafb0e37265cd98cbad657cacb3ab18cb8c70a15bcaf9595ec5bc6757b58461c47ce11de2ee57d9d1975655730c181226b591f2b4888caac248c2f270a5e2d69d8ab8ef2be5bd530b0b2aac94e065d632de70aee6e4b597d1975645dc55cb196f54cb5850ab27784787097773d6112f2765ac47d612b2bd84e8acb3a10259abe11a585b117b17b4fccb95f15f5bc30c32e618c72c563444ed)
(k 7 11 0x48caf8afade2dea9852ad62eeab82bed19871da5ad7715f15361cb5aae44852c890890f268ab232a5aca991308f1c1675772b20e144c7045ad5319d57d810e11de346afaee5656f03e91f286b58c35ec57c4bca99a20ef54cafaf2a595a1da5e45e457ced5dc5dd6f08f2dead8a19775ac57d870b5adebd8b7ab21a60b5186e095f5dc30c57d533ac2755955d11))))
(br 166
(k 7 12 0x2d63b51f1a36ac34d791b32c6c3869cd31b361d3315f15f1ab0ed65d632d65e426c09b2ac61afeb59534cda731c23c3845dd6b2a6998a70b9a66266b59ab30c7685dd3314654d875f416e5dca98ef4cc538142709874ccc33560c3986ab87bad6bca6e0649dad582f6589da61cb316347d61)
(br 182
(k 7 12 0x2de25ebe84f9531c930d1f0b1876adeaf9711b55ac47c6acb791f3243b4b30ad7447457954db117d1ab382af8e0ad63a229657d6306da967b8af92334cb8855d935f5531a12fa5c43256b0549daa98769b6034abe5f4b895330cef14b15358caf854d635ace131c5ac4ccb7aa655b3a0ed57cc79532d65f561)
(k 8 15 0x2de2465adaf2f234c5e5530b315330c5b9d626e5bca991f36c2be5e5531632a657c54caf91e639da1592be638b58cbab29b82acf71ab58c58db30b7ac6afaa62be2b29b8a9aae2be2be6dade1de48c5bd6b16f16f5ac919c25a854cef4cc2beb7861ce10c31e4afaa676892ce823ed98b1abea98b18b1b2e5bd370cb96f2a67798e2ac2a66b4e11b532458cad8af2de47c2ad8f0c748c5bba25a830cdd2a6186186a99de998639531372a62ae478b595f5645aca9adece8a98e147ca72b42a632a5a8c32d614a7696f2b2ce8bd9a52be34c6da3e2f657cb35845ac5ac5dcabb5e2d661c5aab657c8f1c10e15ac518b7b4e8f8b79332cc14616e2f454ca923cd315f2a6d585bda30a965434c5489b5ac54caca667b86956b2764bcbb9532be1771d644d5f34ab7b0e26655ca98c3ade1dd34e7797b34a30e30e708d37056b0d306995318ee0b0eaf868ab256b3a16661c6991f1c430e8f9ab5857d))))
(br 182
(k 7 13 0x5f4b78346618ab1792fce11ce17939cd10c333c5bc5bcab04c9c28f9a6a9834d1f16f2ac59ac22a6186778ed0af8cd8c35aca984f97e8f9890b595358c57d79674e131c336ab96325e2fab886cccd9a66ac688b198e0769b131d6330d5f15f4ec4cc30d1f5ac1865e5572be69c30c34dc50c93ac68d7d0e13b56f54c8f)
(k 8 15 0x12f1951f22de70ad632a34c384649dea98758e91f216b4dcb78b1aa67083a457ceb3242a6b794b385d167411e1d6bc8e267431ce92f43a43bc9b8679130cf30cc795f5bc36670870abe1c269aa6569616b42a6758c70bf15f2ae2beb791e2ac4fcb189f9633a4c7095061a3e38ac2708618ab1c2679da1533acaf8759363bc44c679ce16e26c639d216b39c758b7aa66986594a1d65785bceb30c9d815a156c49a6b586895f18e1af5accb9711c15bc346b7aa657cd323c5bcb33d452cb782fd5b2962d615630d535bc8f0b791ed78638c310e3241241dcad34c738478478699922acad0e2e0830c458cf30e3dc19eb79a6b58c76bc52d611f41262acd31ce2bc6485798e74855cc30c32de558ad96f34c30d611c10c35bcc795f54d1f3857d))))))))))
(br 162
(br 172
(br 161
(br 181
(k 8 15 0x1e233c2dc22ccf04599e708c69a2578c795d18d34431a1166eaba19e7895e61831a688c68d11ca559e26084ccc314e16e186c795e0f52accf0c316e4d99a05a59d65cb996562c73476d976341bab999d31e0d51a25a45796e09d254b497212a344ad21439c15e42ae64887a8e730431648885595a505590e2ca57829d8f0e5634b709b14e31eb299e19e2bcc3334d30e72e61db5cd950e0b4a6dc305b95e433237436eb29a57fc1ecf7372cbb16197694dbb1a34a634704ae99965cb9b4e1bf0689ea448cf024ccf354f70dd3e59767c2cad28cfaf23b6cc8b284ab72c6ace2ea186cc8374c319f33c2bc9d86e9866a8579a2de903b4e0b734c664778579a23e4c3068b3e6791231630d6563cbb)
(br 169
(k 6 11 0x61b220cd2f261ae62ea36ebcb162f22e46fcbc982c986358b69c394386678c99ce0e529ceb5e4698678cd65439c598634f133c10e669a66885d4f10d11a666986c7834d791d630d67)
(br 157
(k 7 12 0x1e261b2e344668c1176322c69630759931761aa39d8b1a52c661aae1ce355a733ebc85d8bc986c780d5574bb15d39c13e5d9a22cc334cc8af0cd304c347c63c63cc30bb1ce63c67cc369d790f707b95d2ecd51721d6668c108d07d2ec739a237a39eae866ac6664c365d73)
(br 115
(k 8 13 0xb39660b315ecbb162ae4cc688b98cbb16ae9a62ae4d818b354b30c5ae65da660e533ced13315e62c69859b2a2acd163c1c2c589b0e1ace578db8cd8ab64cc58eb63d7919b19b55c0b4a9663caf66d8b6fc176172698eb2c612a3449763cc30578f11826783ad731a25381f24eb2a6185c4c79862ec0dd2ed7d59d330c10f10ab304d10634d13c4c30cf2eced1932e263c33ab9b6e1d62ed570ab18615e678bb59d796cc1e20b3214d30cf30465499afab1979061a6626669465d5d2cabe85c5332ba6558d0b30d130c6786097615a69af2b389982ec93304618678c158c30c6093a0e6728619d619911f336598b7574569931862ecd35cda7)
(k 8 12 0x634316ba8dbaf2ab847c6eb3e19d665b75ccbb0665730ed2443b4c12eda50bb1751755c4cf93e26659826cf53e43e5633320c11a47a8ca95e2b4559a26686688d1721ea2bcd13c415d2bc34ddb186b38b9b3e0af186b9b2e03c460b4a1467bb9e057b3aaea96cb99f62c0af1e26894634aca81d25799d28c4d8b9574574619a6ab864d7307c986694c9861976ca85d84685d93e2e26196530430d631711cd1e268aea394ed1c32ea394c683c8669dac98d1076b921dac99763361a2618d53c57963ccf)))))
(br 119
(br 188
(br 96
(k 6 11 0x23ccd0559ca30c0d2479a256815e21c479a2569710cd08f1ca56b823c816330d713343b46d0e52b4a1032d711a22685cb6a2661367c8669a2ce8558b93b42acad2342b45f46685dc9f3d428c09a66bba2359d3e49d)
(k 8 16 0xcd1aa1e229a728729da13e13e4799a3a89994d204354ba8d30e71aa728e08574668af704d51e41cea69e23e835413e668bb30c790438d20d24f86d8cb1864ec738618e70a327caf13b2ac790a32a60fa5c8ab3c4d1054c9d91e27ccd08b17d344792045dc5943c9772dc604355934ec1164cccb1a234ce70e70e124d53394ad06a8f21a2354f113b1762dcb285189f32c7a8b19862761f44f8998bb2dcaf0f11a2ce99a0811a6136728f20b9344f12b48d0a69720c33c42a6ae98e18615d1f4792bcd51da05756330cd516b0faa689d9536740fae0aea668a69bd079204ad16b06a9969d85acc7146558568d519aa98568b7172739ca5082c8e515d2e41c4708b93e430c2a666aba19a3d4ae9721aa334e512464454c7c8db1866686689d9ca3d58d1a50fa3d55d0659ca2ee3a4a9aba3859d18429a3543859d57454c7388d3943b43e8710e75d41772bc7d3542fa6a9eae08b78e0871574c31e49d))
(br 197
(k 8 15 0x2bca318634c5dcb2aa6066b2e29c55cbb0c35bc68b1e17634cb19ce2e69d866aa6ca82b4cc89d2c66195316f08d15a344bb34c1761769b98664cb187285d91a6981f26096330c274d36958d0698af2c6618cb9360a11360693044e850aea4785848f2bcc32ec05d112cb85086395e58d6530c5dc4d9b61865b8fa050b4a619930d35cc55d5316e5399ab583a5732c634ca98698bb95e6185f854da90b72fccd0e7394284e91a2ce858c65dcf18e2d65797730c334db0f50b92ac5acaf1ce699aaae8538a99460c15bcdb0ba9633345bc2a65196f2c66698261828c5ad755cc664b897505bdb931a5dcc1284304d12c22b4c32eced0dc830d736758f0c7ae6d385d8478c797229c254ad18f1c1334a10a15cc634e718d2bcc35ac09b334c30c3604284a354d33)
(br 116
(k 6 10 0xa99560fa5d85d8c09722bcd3054cc72845fc27d970d31f4b79721932ac699aaae84986645ad5b32e5c4b79b6608b98cc95d244638b99825d9da1ce54d33)
(br 80
(k 8 13 0x2ca3b57f2662d62de58cd9afe618b28728bbaba18eb599565c63d335cc2e2654c315357499b221733e4ae8ba8d397565d9901b630d3734ac6ad629a3b465d5d5cc65d6f6a439c34eb995730c5cd8f2a65bcbbb22e9814e32a61aea1869999a1772fe5cd5d0cd15d18eb98fa6a8668c339a17730cf53b416b5d5972ee2eac78ad8b98c3266cbb026454d0c88b9b9a6d83d430dcd3b430ca9a66669821a75cc5fc65cbb8c75cd6b3226547695ae08b98a32a60f132c63864c78ad66a8cd1f428cb191609d3e4334c0b326184ed731632e6b585faee54d5d0cb1ce17363cb78578c719638466ad6619534cd9d)
(k 8 16 0x52d7f234bb833261ba654c5bd6308d1a529c4eb26b583849d16134446b2a3025dc58ce0afe3455d0c798639d3304ec4fae62fa604ba9860b932c618b715e2ece765c34e64cbaae626d8f0cbae62e66656b5dc3026a56518f1535bdc10ed6d57f029c6648d1222745dcaf30c6d8dc83c93631c1e45ac895dc26c3b9225b99a19a728274ab19614e2444e986031c7932cbb99a1226196e197122688659655ac63d332bcd50e529418f2ee2eeb58f268858cb99961462acd132a2a6999ca56b3a3e8ab8c9b225bc64cb58c89da575770699ce4ed5b0b1a7654c5d56b0af0ed644b5aee2ee302b58c3585af05dd932c6688bb96f30c5bcb1aba4cc36c689330c158c334d3046b2e584b79750bb5dcc35ac56d536748f)))))
(br 112
(br 203
(br 102
(k 6 13 0x678b714e2e658c998a30a734c2dc6989f19e5785ad332ac8504eb9e34cc3050a665ac6455d2f2a68479aa1561120f2224af30c31cd111e26611eae97926c4ec4794e0bba66558ae98650b3a0c3224ad)
(k 8 14 0x33a27416e61a3e0f559c74858cd109914e0f24a9aa09b18e7493ace866d67276c88c09c95e55d05383d4b71ce4e9a613a2bab1858cbb96e9985b98115a699ca09d36c27ccb1a633ca30bb9b61a6cd8658935acc70b198e2745187a96f3026998616330c31ca32444f0eb057aba65831ccb15d2e4568af58c2f25b8578cb2ac32ce74cc0c72755d28c0af244b184d8738af23c9d574c30a526626628cb915a12261b0215e3ac3945789d32c2dcdb0e533c2ac6a8db13e594c764c610594ed2ba5e4db0d11b61b6638ae93332c28c998508ae9ca658999932bcab5dc2f2728284cb2744ccaf39d4b0cf1330e188b5cc33c9dac613e2d65ba666595e08f15e688c98bbac66784ed7932ca30a305cc7b28c28cc995658d7709332658d6b07bae658cdb31c1b65c85e4cb2dceb0b90b722cbc8b58b71ce13a2e44a8de1ce45aba1362e44a9321ce23ca70e716e68829c81169344ad34c85))
(br 217
(k 8 14 0xed6042b411a5789987f2b432cc764ce504dd8129a2359d1da488658c714e4e85dc3dd8b1a56356b0e515a244d1065aee54c2bce74cc36c639da18b34c5dcab97323e4e98607909d1dae4b26bc8244734489421224c9ba3942a6728689335dc6195a0e55ac5acc32f2a68729dac08e61b633a2eebc813a8f9da6d98e15a2accf1930638af5dd3319d5cccb52c34c5683755306e9a66885395a6359508b0f927429cad132345790ab16312657862cbc916264234569a2698a686e9a664cce8b8b1a2e64e96331d6b05dd792ce658bf1ee2ee2d2534ab31c6046058b177644b397934d330b198e7690a14e2b430d9d0a70c362d6b0b89421711e47c94e6043e59d15abc832c8505390a698ad15630cd1072963186a69da04eaf227ccb0cb15347c59d8f1795acab0cb2ce47c509861961967c8659423459d4cccd)
(br 231
(k 8 15 0x4f8c59462ee28c6db263165dd5304295a316669a609160434c5799a618c98c9ace31eb1815a429a2b986759354c64cb39730ad54d810429a233aa999a07113a1a2488cc94266986ca82a6db90a18618629c7933467d4b0a115a19a1a256b1a336a699d7241e4724d118f29d930b90659320ba1b4d318622c6895a14266b02bc831e69ae65c4bc96729603459d2f24282bd8b2f26696e15b214284cd99a34a1a2284cd62ca5956bb8638cd54c0d163c28577334c3032c32caf0e52fcab16ebb81eabb95663b2699854cbf0dfafe638c7872ae61cab29630639323a456aa66d8c79631655cc3355333c1a2b199906794272aee0e611f584cd30ced0c30674a994634c16e39c5fb3a998c35dd8b1c133ac08abb2239a17730cb2b3ab98594674c9b42634c0aeeb38c898d37e0bf5959d5fc644d29cd39214d73474b020e191a6689913a72410a394a16059d05ca9a354f55e55d)
(br 210
(k 8 19 0x654bc99d3e4ae8ae8920bb98e5b8e71720f92e4db09b3c23e4c311f32c6115d0c59937056b15d6756909999615d36cb91770d55acc71772ba698be86391f5cc5ad7730d990688d32bc0d32b59d29a3b45ccc5aba5b8b5869a662bcae97e0af5ac266264af5dc34d810a319e5ac264db5ccc7034d8b1cc5dc2eeceb16ae834cd1142b79864884e829c5a49d055916568e68952e42757913212ab89a609934d930f92e2b18e08b1ae263ad61ba069b161a6e09ba11656ad6ca85947a8244d37343dcb1b3ac58c999d172b38d3973644bcaba16b3026985597e16b2f215a5dd8b34c58c579ce5b82b4e730216e579960bbb363556b31d3313f0a513a639da04d19e7b85dcb734c34c568479466d834cdd15a579a2428689330d55ac618618d1584da8164d307c986b1816e6990a1b630cbbac6688618d12baccb3a2d615e664b198613e15e47cb74cc5ac6d8c30c32bcd13741b4408d12b4cd)
(br 201
(k 7 10 0x5fc4c86d9531ce2f26fd7734424423468b3a1324e8cd8142fa4c82ee469aa2759d19d2b4e515d19516f674d12d604e8f2658b998e9997913b3b5bd13318156d3f17d17d2bae281a66eaba5dcbe9aa2661a24cdbf67426431d333a599)
(k 8 14 0x1322f2538428ad0ad5dc5f4e73442debb8b28b2aae5bcbcb36ae83d4d79bd5bccf8c78cf96f675690b2abacc8668ad1773162def1932c08664d518f2f22dece99966c7398170d6b0c0a7615a1a27b9b62f27385b8e734c34c768b7aba34ebc80d3344db5bd957cc2de69d5d1da0f2bcb7a15d6f47257932a6056b0ad15d674574e915d355995cc17933a5f8bc8d12b4f71771366384e95d19acc8214a719a2e422cad0a715a688428489815bc9934d530d30a134e14260468b3a51832c791a219a29a42b0233662da72ac33a6987a86ec99604c754c32c2e44689d15a699ce0bbaba5b96f0b9604334c08428cd34c15ec597731cab0ae8b915a699ce08519ac7842b2a67459d9932d6b4cc1b4a68ed0a68d506e9a66649913a2ae458f217727446b3aae84c86e89929aae8a684493a2359d15a488354a699d2bc6759915a6685682744c9ea2b4d35bcc3))))))
(br 105
(br 210
(k 8 16 0x64cbc82bce90a3172674f54cc68809d2244c9aa2e4568c107d08d344cd3d42bcb29d2b58c583758b0f92bd973022cab78c583e58b04690a8996365c594b1ade7a8bc87c8adb321d2488b91322e66755d5ac2143a4910dd3353316b16b11a304f5345770cea6632e19a1827ab3a0cd2de7a86eaca2bd8b1653a56b63cb709d1221a215d2243893a2642ec669827a8eb30c5e43d4c303b95a15e2b4669ba1122046089515a2e4f50bb10a22ce95ac19a7a8b90bb85c8fa489d2ae99e0930f91772e46a90a1561d256aca1724cad60b95dc6a96502e56f354915740f9244468b9214214a313210a569a21265acab9866d84e84aa9a2d2ae82554d2442ca488852b42ee534c59711996745c58d5ac2d2428914ccbc8594bb9221642342147d2e424499574d508505c90a4684295a6882e4ad10a13230c675792342149d304e7)
(br 224
(br 174
(k 7 13 0x6057f0bb9531866e9322442ee5acb719d3d49d05793a2d2664428bc89d1f4b93a42641f46054d2e4e50ce91a10a488bb8d4b165fc1bac5b425e4be87a8739653942dc6e8db2143d46d604395990e7244993440f52cc1f47a9561ce578f20ca8af1f4b4972428738dd079674204a999f2d67a8c32741ca3a59d05c9ce2bcbb9651f46e9226a86a8b58ab07d3542ad9d5dc355530b290a6d8598b293629c5c99e30ccd)
(k 8 16 0x669ea558b702b4cd47c15a3991310e4297d36c738568d10d13344e86886895a08736c3e4cf16e6692233a5f49965455cb7811a7a8ad5bcd10489bac08608ad0f9654cd30c5342641a25c99ac08728345cd186668568e56f464d7d1e41862ee6899a2fac984e86895ade982bc8689670893e42ea1f25d9813d4334af06ccf52ea668cb15e0f5334850c899ac083d4892ecab5dc2ee668bbade604b70dd1a75bc18b5d4ce9913d4cd54c21413ac88cb2ece74cc1f4688738e92ec5956f04e8ad1362bc850c31cc112304679ea122304c32ec2dc2dcad18213261b026e8568b91732443a4bfad21720e55e4ad6054d0dd07a93a3956f08d2de6885bc8d3043943956f2b41ea6886e8b20695a4468234d5244274c13e4bb0991bb2b46094d6059d07284683e87ab164e9ba0cb1ea4e8af5dcb704289b32c5dc2047d1a27a867599594ab1650ab15e2b47d33c1f44e8ab0ab26cdb04e8893d4c33356b))
(br 203
(k 8 15 0x63c56d9b2ee0cf1cacd9772d62f23943956b63c1ea618ab16e68860ae2b786e9930db08d39cd10e76045ac5ac63d9d5bc2e5951c95e45346eb027c90a122169274c10910b7274dd0a713a30cb90e99860f51862bcdd15a2e6bfad615a5cb321aa29a5cae21560c13745698636cd10e708b1822d6538d13e41f49989b1a2cc822cf51a26191a5d82342bc5b9f25c4196559ca9985787c8e52dc2bc3d46e8e52dc7d0ab29c2ac579a2b58568ab11f23c55d6b36c1ca1ea1362bcf91ca5c56b1f4cf05b8d114e11a479ea47c3e4af30ccd157066aca1726ab4e6fc61870c3d56f2aecd99e0b955cbf85cace06049559cbf9720b92dc4d8b3186b1b4e09969cd139c3a4678e49b6336122748cf09136dcd0b709533d9d16f19b4ccc995633a1d2ee9ce1ea61aee0ccb5e5a4f51af55c6a43d58b1a96f4caae62ca7486e8891992644884e9d21362bce50992c6688345a93359d5ad5d)
(k 8 13 0x19529cb5824c795e45fcb5ab60dd264534b90712b42b49160456c62cb594e15abc8ad8e70b729cd105b9ba0db374d116b1a25687ca9ac090a18603bb1eb3a660c8ad213a534b94cd770c309d39d9505c82e4bf93a609f22b4b88569a2bc86854d09515a344ccb3a0c59ea5b8cf19d09d59cc337462cbcb1ab585fd6b2e2326326b4b161a230c99aee2d6b9860af2469762fe63c678b707930233c5baf21ca3161f2bc87c8bb96e0cb56c679cace8fab580cb2acf92e219672aee156a9a6612236c2d64e8893d48f98616e1865388d05948f5dc5d51f2ac47cdb344cd))))
(br 203
(br 181
(k 7 13 0x5d839c7a93b2ec578678c715e4989d9b60dc9cabc996c980fec99b624c20c5786ea7662cbb0d11ba31c45986b9864ce904db26578de9828981da61ae637a2ece70c31ce578bb8729f239ccb0d53dd3316f0c71eeb8839565574304579861ea2766d99a32d63)
(k 8 14 0x998c59130dd0dd2ecc35ccbf95b0618d11ca7683e4c365563051ab60af22667ae61662ea61adecd81ee68ae65745bc89af22b61dab788995d0ed3ad731131d626d792846581eeca8cb344bc95d58c2ea3056f0f9196316c7ac6618146304c35bd1f36c2b6608af1d662c266adb262f20c169da53261733955d58c56cbb0e92c65e4aeafe73819abc8d1181394ccae61ca30268876b262e6ccafe33230cc799558c3342e472b5e724749a10e50729421eec59ba1baa684e9cf1a2ce87b9aa3a4334354f747d735753b0c3072ae6132c99635e464c64d731cd2e25e5630cf1ce729da15e15e518418a35cc5ccb796630c1e36bc392b9af2d3836cfbb4ece8ceb76b1aba07c98626cdd0c3344668508af31c5cc739ca19a3746a9ee19a142728a50c72bc618284e526ccb4cd77))
(k 8 15 0x6885ccdd16b2ee7395e0c997662d6b4fc32d631da28c3d45c98e0dd574769d61aa1772d66e8ad0b19ba2b4d103e9726ab920dd2d668b027b85ac33ce91a2578ed0594574af5ace916323e6d98e0ad36cf72441eec586551f5ccb483e430d8b5ac5ac30d330bb47d7363c58cadafa34e5ad791730b99d217673a665e432c3a47a9633546eaba3327685cdbf0dd4cc8f986bb8674b09693743dcd51d2b793a1a23d4584ed2d615d186b18adb325ac7c93a16b14eb98aeac6063d63214db1635acd11774ccf715d0f95ac618b59a2578c58c98ceac6b5a7e668b88739a208d62c748595990c33e468b3ab58b599a1162d6688b5986264dd0c7ad662c47d5b18f5cc30d6f17319131eb196b16564d7717304ea3e595611655ad993b4c1))))))
(br 180
(br 181
(br 161
(k 8 16 0x2ca4ecd506a9874ec689621ba1a230e6e95e1167a89d8335872bcef2dc594cb87ab1667c316b2ade6784fcd50d562c685871821aacb86553f32e1a11cd872ea6e9ce0e72761a23546e8789a13d42a4999c21c273b3a352b9b0e33ebc8344174e708b3859d0a90cd58c3c48b0dd3c65d85db727a8dc8dd5cd970cb8458c1374bb15e32e58ccd594304c38a913ab79862663bc32e33ac39867a93b0c35944fccb9870c34cc5d9ce1ea5bccf2ac5cc6fd8b0e503798612a6786195e3b65b854b727a86e5bd176574709ce33e62d7365c76c39c7ab723b6b986745bbb65485797333435a7a8d6b42aeb0e1a504d9761865385d8852b42ecb176d9759430c62d655bcd3)
(br 112
(k 8 15 0x26c1965891a0b732c32cc3274344ad05f89b116a681948b21412658cc305b8c365c8b0c3116e095a15a689522c60af30d9708b29c1a67aade0a92ac2a4568a734c34c8b1972de61af233a39cc08b7986b0861d6527632e73ab6478d295b05f4f507a8af34c3545749d30cdd17d2b5c116f5858b0890c32a4c98548bb97f31e6996304e9122b4224910ad2a5996943743546999327430c8d08933434c5889d21415e669a21ca224ad05696f0855fcbb9a62fea6952e0b3a34a181535c11a21a21a653857986668215bd2b42fe63d4d1a567415334c61b8256952bc8d60af4cc6d8275331165486e45f4e72a42bc274e70e6ce96508b09d694853265bc374568488a910a45b0219733ab986eb025955d34ce9)
(br 119
(k 8 16 0x56c225931335fc68433565073a66342df85d8cd14eb2b3a2c60af775330c7aa6e082edb70d364cb1aca35830d655bc59426cb9b3acbb1631e19730d732de5945cccb8b9acae082ec774c34ccd986e533704cb85d4cd0892b56562c15ab2877597535b50659520a92b4f10891960b2618db0d211232ca909b14e274f933413a618349563725683c95e13a244669f26a8568a915e688164cd0951966a8658d33e41e4668af3441a6a695258b3a3e830e5dcb7b3ac593b3020d362c1ee2ed8b61cb7aca055b161ea6196359439cb2963675970f75848f031d652ac0de9722e9ce2ac2bc58aca6982ec7d07d2e4db3a465c548ccb4a7043945887a9a22741a2bb9a52b4cbb3a0e523454bba32e3d49d87b8a96745dccb2cabe8c08748b92ec788789ca1bd34c728618e532ca95342e65b89d856aca6d8b298616e1632dcce91a09d4ccc309b36ccb33579)
(br 105
(br 224
(k 8 15 0x15e2a4b78f50bb2ba15a54ae614d2a458b3a0e95cc17165c7d11e3d2c59ea4482fe49b022fece8c095e2fe3a6bcae633a738e63660f53343555d302c38574a71761ba102748e52b42b4d10ad2142b42ecdd3026085d8429d25883748507d3942dcf533409330c304f52ecae8558244f93d4cd65ddb1a50e962cc78122539aa30462cad3d56f59409d2dc559ea13667cbc9267b87a829d1315e11abb89d1711ca3e4ab1622261f216e729562bc2dd7735410a5587c952378fa2f226ccf9261972f28997704e9b32ee3e9721622e49b39ccb)
(k 8 15 0xc135e2fe2ca2de5dc6fcbbb1edcb3a7a87a8dcacac587aaf2352584bc85cccd08d3444e84e88d3041b666952ce8594f562c16e5958b05b952ce8b299e24c274489866e9f20e60e6ce8ce9961a22b5652f273831ede8ad39c2e5731332bc5746e8ad594e90749b5594dc98f05799a1761d2c7aca3c6aeb161a12ba3d5bd0c7ade342ae84d83e9ea5d8cd5940b72a4f932c63c23da10e92c4896743b6c786f4a967476d650ad165674c7b32bc86f5db18f654d69dd372089bb6de9d21651eeceb7e0ad20c7386f476dc944cb70c72bc498b2986d7861ba60f533aaeb1637a594ccaf2b9b2e1bf18167d9d16515b34a35aeeb3a2ca604e95fc33ece8e932eb98c08cbb3a39d8b05fb3265c17ecc8edb2e335653025cccf97f5e5b3))
(k 8 14 0x2c65791239c39c4498617333c5d86898636c2ec2ecc308b44c674ccac673b7a2c62c6bc99615e15e5489d09d1821ba2746096f6f49f8bcac67a813a24460976b985e4cb4cc335633dc4ec5e4cb36c1a2374659521524e8244d52ec609ce056952de89d1820db0af354204c7245653a430c2ecaf1630dd30c174bb3d42ec99845a2630c18654ac673830ca91761ba57963163394534dc858ca91623459d0a91a27aaf26582bce90a919a344c308b32c6d9120cb4cc49865ac67b8688ae8a71a24886895a176588428c70578f25d9ba1ba608e50a722623c36c32ce520c6196333426c64c2c456976578c13a56565cb7)))))
(br 157
(br 104
(k 7 11 0x18b6846d82cccb1b6408d19775f464c5188f99630c2b4db38410a36c569c25486856d1ee2ec5882b4669c22ec812dc39c598ad9962ec63c30e479c26db66030d7954d8f0c358cc585b9792cab98a98b9860b266d9631631ee658d59861b62f240976bb8b99635fcef0beac65cc6acbc9a161d43)
(k 8 17 0x23e5b42ec6a8cd1a13ad4361c1d63bca70f719a5b82dca19aa5d8758ef1165f8c38b2afe1dec788b3042dc2fca717216e5485199a708c091f31e33ed28a71733bc64cb1ada658db5e435a66ccaae664cc597d0db1733265b8ceada5f45e4bea86c380e73754361da11650db5b4346b68b71c2bc9a15dd5d1a11776e4b1861c8d0469821b6668d5664334608da5747cada16d3749b05d9d62da7395208f2f234263cbe9ad37e6acb2afed186acbb2fec58605ab1ab19ac7aa62ee63d730bb98f6ad633bc5cc3e4758e71b93566ab0ea184e8be863d4d1c15f4b68f216e5f4e70a6b0e29ad5b02548548479b61525b99a342342df9772e667d5d384c3))
(br 151
(k 7 12 0x17239c7585f4cf3a45cc2b45ca865b4d50a919e31c6cccb3845bc5cc182738d55e5970a9af2b682e4e71ba33d4306aa86394668a19ba286cbb2a0af28c659c25386682dec79962dce11aa15a50cf10b899530e2ec9f12a6e8708569522da608dd39cc30dd061a86738cb07098614e2cc2cca91c273859ce12da658de0b295e39d430a33843845b57932c810c78852cab985d96f32c2cab99ce18639c678cb0cb3dd632dcd1)
(br 169
(br 109
(k 6 10 0x39ca90d3604932ee5bc1361e4e10cd15269a3e2f25bc778e12daae839d930b36741a6384384a924cb7986c38ad8738ef1c217139ca92143842b4d35942b4384d347cd1)
(br 190
(k 8 15 0xcd0669ea39c3dd812ba64c3d56f7045bcae8675c1335651ab2b6344448152ce9ce3267aaf218b3747487a9aa1a218724ca92b463c186bcacea68548d1675c138463c19d3d58b6cc1523358f18f0d30a930cc99ce1cec3b66bc80e12a4668d163cb7af264c5e58733a03457533a7ab0e0e76ad8f62dc13bc156638549a618e1526995a1a66a8cd0cd0a93d4738664ad0ad6c439cd52e5791ad0e12a42e4f90cd152cc9860cca665e47c9ea2f27398231e3d4409a2b681e2618498ab5e4674689875bcf51ab39c8f8bc8c3878b567396f59d43)
(k 8 14 0x1a219e326699ce1ce4cd771b7326b282ac0bace9ce5496f19a2f21ba2c5916042ac739a20ce9ea548549ce6181ce698cd05c9ce6aa66054b723e4f50dc9822e46a9cebc87a8f93456d14d0739a6998bc8a6a3e538519a230c19947cc3674e106058b0f50b29a673af2538c08999ab39cc3081186689dec787784cc5395230ec095d34c5e56d059ce72a48f8c3b02286286c39b75ccc30f10c30c31a6b9861861b3a372b69ce64c384b6b02bc8638d3186998618789b76f450c698c09c2d68186b99526054d61db3029c39cc31bd15abc9812a4604853266985e45e4a922c5e45491f29c39c568bcb02619c20c30b934c15a618bf17270839cb93547a4dc8f932660af21ba34c2ccd54cd6d63c93)))
(br 178
(k 8 13 0xb18c5ade5e42b4c785cdb31b361ca72ba1560ad2bc5b85b98234db3344e7015a47c7799d334146668ad34c214569c2c79a26d819d34c60ade163316ce9791cf5fc58cbaae666b1e618cb8ae8d14fc1d6cbade1ce5e45bc166b79aa19a6daba10a39cd134c6e4699860a31b115a674d33442c468af22de52ca70db30ce10b70bc8d12ba678b762c61a86cd87c8c899d6943357919d5bc2de618619a60c79c2568cd2042fe709795f45bc2b463ccd384db0c30cd36cef0ceac65e42b415ab197d334ba9022c66796e688e099d57577)
(k 8 14 0xd31791a130d6716e5fc30d870c30b134c2ce618d350cbfafa09307ab42ae8709431861136aca91a6bcace67832c8f8e730cdb66c152698e10a933cc39630126b18872a4c09a615258ccb1762ac5ccaf4cc34c6e85b8bc9de668549e21912a4e1197070b5a65c65ca96743c4b30708b99db34a7395237466a3eb185c47cb2e34a334e11ab61c3347c8ed8bb1db384a91e2bcace61b1e17d6acd985d8d5b1ecb83e4d305d0f936ca95e469463d1f0788e1322c78db65d630604619c25b4754385c1186cbafa39c15e698bb17e1ea0de579861566585593e1a62ec619cec7808132ccd3dc34c6182a4811f2bc87cb3a70866854996728c08708c895e699d20ab2bc708c339cb74cc0b76cc6cd6d4cd87070af2070bba68cdb65c65c382beb366753357577))))))
(br 176
(br 161
(k 8 13 0x1ab2f2b3ae62e266cb3861ae62c666d8d0c32e6336b3af2738698cf0cf5e41e25c8f92f261b1e2ce1da738b705d9ce6185cc619322da1766e86199a26cf91d21733357963d651793320d36fcdb85798730c70ccf0bb19ebcae617633c34c3347899e1e26187497657b1e1766dc66474b1a18b6dcccb1e31eb7aca31e2ec36ec7b16176342c5b0e1a51e2c38bb30c61c3c58f58ce75ac1723442bcdd2ec598688ed2ca2e63b5792d62e659cbc95e678669d60eb1c25796530c1726a8b29a230e2ca6896616667868986186d58768409322d65c8b51863e4bb0b318230c2d4cf1a2bc9ce978bc8d0ac65ac1a23567c9990c35ad6d0bb5e58f1a531e17663ccf9861f266430d8f5b455d7962c6346186951f33264c6657969c3b4b5b3e0a31e2618bb1793ad8f5cd3b)
(br 182
(k 8 13 0x30e6e46daca0cd3bc72ad62d619ab298f3845945dc66d7f2e69d9662ca0d136c694c31669d89db1e34215eb2ad6c587286785cd65334ed47c31e4bc6fd653441a246ad647c30e2c6b594d6745ac8faca728688c797f4ec18f5ccbfa7672872a9a30e9796631634267462cc7b729d8395a11b96756b1770db1b962c6dcdfad6d28c396b1bf62d8f594594b18b2b1e8f861d6513b684bb98f0e71aa3952f2cd992642e6c58c7977061b560bb30cc9b422cd8b4ec62d710ed5343b4bb8c30489ce334664c30c9aeeaea765c51f0dc98f6856b2e458c31eb28c39ce37263cc08538b29766fce70cd6856b0b5b6e68c36eb5aca0c3695a11a56ac30cb34ed8b1a33422ae5dd9b03eb46c78ab96f0b55dc305a51a363d650db0b338a7457716f09b186b297763d871770c361d4d0468bb2d42d593302394294a68d291a15e11a538a5136c796333433423c8d3056b674f9)
(br 119
(k 8 15 0x4ec1869db163262765ad8b594326bb86d8274c34ed8b29a31a18b326eb8dc91acead67c8738d59734ecb90e72762de34c2e5630ed6ad7713b16b19ab281a2bba765bcc3866ad6186a69f2ce83e56562c8f18f29a18664d7706dac63265fc9316330c63c655632fed184e85c93e31e49ae69d8b9830d8f19964cb197319365458d7f4ec58c58ccebe61955cdcb31668cc987b973186534b95dc5342dc6d99ab2bba162234204689b52e56b18d27667432c3b46855d4ecb91735c42d5656957917727611611669ad616b24c2dcb5aba5a82ca5acc136c5acc73b4e9)
(br 210
(br 112
(k 7 14 0x14a2ba5a86393a0c698b4ed5d1da534b9112264bc82348513a5bc8f96702156737413234485674634b53e413a3756b1da2d4e90ed33abc82745ac891027c99ad886e8cd60413ad695d244132234b512f15e30cb59ba25e1729d93a17709d5e53b33aae8674b295d1da4497933599)
(k 8 13 0xd09650d115d534618b984caca29a6197969c30468ae26d82e4db14d264558a69ce0db3e4c35dc11ace8619ba3341f2618738c32654d63c0469a2304e7264bc8b38c59795ccdc9812e4274a685ab3a30436ccd3e43e4678c33742e40e62d4b95cc2e4634b51827386785a9ce5786eaca74ad62765acd08c38b52ba758c59ba2766e48f9da2ba3b5710d693a25410a304e73440af214d15e45a86887b96f2765acb2b16092604cc8fa6e9321795ac2d63e9aa3ac76862cbcad67382b66d9da5ac56cd0aba332575794ec334b5ae25c8574910ae96b534b914a13a5746996a3321ce409ba2e2609d204d8a515eb5b3a1735ac57965334334594ce9ad5ac7d06d8c315eb582e56b39c9d0c38e92e433418666b3a3a56b5341a24285acaf2cac58b599d1864e85ad652de132344b582bc892ca668b593ace8b296f62c7d16b3a4dd3e4b7))
(k 8 13 0x9b832c6d8b73445cc518c33b430d372240c33353b2744ecbb9710c091eae88fa9a5c81ca5c9713b4668c7b3adc832ccd15e31e698535810c09a642932316538ce826c51b1e4eccd13a5a8c088f0cd62cb39867c82ca5358732a4c8639713b4604adaba748a68b98d08b99775355d0db0b19621a4409f2668cda96d88b98684d16744ed8d0cd5344ec734ceaeeae8f22961022ca3c99a674aeb320996642e4e51775742ba5c85c9caa683e58f14d2c4cd60579)))))
(br 184
(br 181
(br 188
(k 8 14 0xf7332cd9cd3266bc1a66f54d70c3b464cd31936f42da698c30b6b2e67ac6392197335630b18d55b4f11b10d33546c5636943556f0cf9975b4c117d31ac999638669459d930d365cb781f2d8b2e1e26a8c10c15bd633d45b40f16f56d67cb799363db90c11cb5f4c68e5b7a72431ab3997326ec807a87d705c936669b3ea69cd5cc2bc618619de32a6945cccd31a698cc8dfb1a31ac986fcef8bb6346346799a65419ec6b2669b6614d2fa69433ccd34c7bc679b36647b86e58d58d971b131a66465da531e1f2182738214b5355935b557)
(br 116
(k 7 12 0x1c2638bf9a6c08a68a6b025782bcd35cc29a6a8609ba34ce70da9875cc34c63ccf50c39ab99676942942845289f8aeb0e6f4a91826e8de8e13b45ab82c68abade1630ccb72372b19ced38c796a1ce70822d8b226b98698b99c22d45358f2bc2d436ce155d97)
(br 92
(k 8 12 0x5b45095d0a15342da7a9570ef284cd1bd1825d4ed0579aa5b44fd4d1a65d47d01aa765b965cc7ac61731aae096d5758b17f0f5316b79730739da1daab8b9aba2e6a6b2ed78da8dc861b861aa37273a661ee4ccd35b46644cdb91a61a6e0b1a1a663cb98999e21a666834dd7396d28b68609ce3d4668ed29a548c696d64d9714d32670ace15e34c6186a8c30c31da608534a910a574d318f2ece70b3b1a62cc38a68b6b1a19eb1b1e3926d4c3b2e5bcf50bb073976534af187187634c35cd43)
(k 8 14 0x3d46695d65cda8608cd0c16c56d0768e70ed1ce3b87a8dd54c3b4cf1c41c2c68678659ce6e8679633b40bb37432cf559c36c658dd58c8d061d8b634b6aa6428368c691a16769ced0f53346e8c59672dede8b399660834d671a531a65dc10cf1a6a1a9a0d359c575432c61ea18631673ac6196c38c396364d971631435b458d973043b47385d8b737439cd30dd14265a661ea186c7aded486f4d78cb865adab386ea8660b32548a680e670b1a6e8a6b2e29abf830c61d4d2c6cb96f6bc1ba6356362c372c69810c162d6d0dd07a98f65c375b531a32615e23ccd302e09a61ba3421862bd971b5634d369432633454b1a6d44cc23cd365ce10a515211a2d4608a5152c68679d765d6d59c30c29a5d8304c3694e70669a565c62d6f3d465d7350cf9))))
(br 169
(br 161
(k 7 10 0xcf19a3dc758ab0ab61c2e6ab96730e1ab26c33cc38dd6cd9324c33c688dd157334a50b99860f16ad670688e75e42f2c9b56c391f069b1a16a14668b560cd3ad791912ce3327259b0d5ae6bc98730d570cf0d31d6ab87a98647d6f5f416a14a344a930c19a619822f22e429cc33ac30ce71ab14664c30d570d5986b396f33ced)
(br 182
(k 7 12 0x1823d42d51f0d5859ae63d5772fe336ab8d59b91814cd670468d49da6084d8856c434d4d0c115d34c5a9aa8f97229a29a8f9b108f9a658cb39ab6a4186d89336e4356d4933304344998dcb62cc9523162ae1866d8936c42ee47849986d19f21ab0b964d671b95dcbf8548c11ab7142ced59aa7a86cd672ee5fc3842e4d5182c9a3e362366c98c9b4e5fd65052cc16642eed1b221a61f2d88e19823559355d79)
(k 8 15 0x19331a172ae8738f51aa3745a85487496ac08c10bc9ea66afa1721815f4b50e71d22fa8f8931ea1ea3a54d1ba5483d4c0a9a374850cf1022f27a99ad98334d10e90b9344548fa14626cc30c36ccdb1870549ba3357d0764a6b5661d791873a4ed17930e344619b610a2d46a863a9a09b14261d4d3342d4294cd3e4535810ed042b02a697219acc83b5b118d1676ac2aebcb22604c3a9a54861c8b0db18e7686996a74b6629a34429ad98bc99a4087496715d5e4930dd19a534a50172a68f2bc83d57936254999031dcd36a548b53a4ed73ce1093058ced61c6a4f562cd78d49335fc5cc5cc6d8f75dc39d7f1d71933b5875e41ee7a876b4e2ae0c317eabae60db6359337e326d3876aeebc8df8f7266bf86986999324daf13316a74b661b5234284c597933424c13e30ccd5f4f518b2ea61c5e4c10b90c15e4f53b41a6bf87ab0e6ac6acc3ae62de2de1d2aeb0e2ae1b673b262fa61dab5e47d704ef)))
(br 151
(k 7 13 0x3a47c866af2d28665a52f2b28be861a9a3745f4a68d11d23346eb4a5486885ab1a2f259c345633342a4669862e658d4d38406aafa19e63ccd2d42cc679a212609314ad38a933c5f4c79ab5bcc358c16a39c6696619e3543d4cd1c2356738dd30c39cbb0cd3ad670e918629abcacaa1861ccb9652d430ea19730cf58cc314b32e58cb29a20cd3922c6a5b7264c59d8f5e56d)
(br 166
(br 187
(k 7 11 0xb99a31c931a2e6bc99736c0cb23e548cd36cbc8bc83357934c2e58705b976d587c828ce6b2e5cac6c78c394a6183a46d4c8ac654828c618f22da6cd871c90e4952da866b22b19720e10f130dab5e4ed1910769861a65b8c89ce5c831c2a4d32dce919b5e43847885c99a39c528694d31b961c1da618e76aca95b533)
(br 115
(k 7 12 0xb98b1b2e15d65ce918d59c5757f0a961c286c385ba667c85757f32e186635670d5adac38cb8634c36c465d5d0d34cc4cd8758cb91a92ce1522e5731732c62e42ece93b415eb182c6709a630c65952998b682a5cb356d298161c32c4ccb91d278b1e0b69433c4a5b5661c0d369ca91aa2c434cb95cd790ae9d2162bc8578384af1b6429722ba1f22dc6d90a698384c31a62e6ae86d8cf3b4c38c79874cca916d0ed0cb30ca93c59b)
(k 8 14 0x708b199a0a9284b99630bb50c176d8ace7c834c724e12a4385811765c838469aae09b34c44c3cb56668bb5e42f25c82e952354f10b39da186a187699f5cc352548788ed352d8ac614230c8f85c8f950c74b462fe1d2ab85f4cd17212a174a90a93c4529862ba186ab94e1d22ea5c86ad732ae59c8b3b59b1730a1a96b38ab86cd572ec2bc55cd31ee668d985cada78b1ebc99e2ce47cae865cb2abab99a30c361c2ce4f8b3986768ab869ace17232e74aba18e30c6689f9872ba152c094b0933ac518cd2e4ed66c5cc59ca5b36bc86c466986186362d59632a414261b4634a2ecc0b0e0c37257963cdb)))
(k 7 12 0x1866695d12e2ec5dcb535432652ced0ed296bb86899a35263cc3059ced1b6b699e608d8aea3322dacd9a51b10d896ab681b64d9da234c164c1a239a5ab623555d03b46d8692dad890a39a6a8c78ed1b66099abc81621f43443e8c78f25a8bb9125b99a1866d82bcd11aa0b73448518130c3446199a6e836db1067977354b505d3056d3e4374768768b71762ba6a8f20699772dd5d2d4143194ed304e9)))))
(br 192
(br 112
(br 116
(k 7 12 0x8b0ed1465499e0cdaba5ad4d1772d6b292f15d29a12651aa6638578850ad2ba5a9d604197e54ca91460ad2a4b90a99522a629aad96515b24c990dd16b17954d8727eae98e6d82f273bb215a33c6d0cf3745ac6ec5acc684cafac783699d5e4ad09910e6eaa616e5ac5ac5a9792b5650951772a438233c5cab6152bfad60da26579534197534e716b2ae61d531bb5dcb2979574d3)
(br 124
(k 7 11 0x48ad61b6a999a11e5f46886997e32c16b2d56d30c28c2cac596734c1ccaf0d316b59ca9374990594b734c284cb15318b23cb38479572ce54d9d16b5e4cd2141864c8a98c35b45b41a6b6ad6e28cd16b5f42da9d9771575acb385b57d54d9d17461cb595b0b69862b6998d29371c35fc47ad6ce839ab9952152b58e528434c152356509961a65c8db05c9166790a132196174a906d284e50851525b4cd5e54d)
(br 188
(k 8 15 0x1a2d8b9a388a90792145942ae9db1a0d11326daa61532a43dc728728da2a58d5acad1cd13b7143444edc512f27654b562ee36a2b4d9aa65acb29c5394734ee8b3b562a6595876c418e1526d932cc9da19b5ac59d2f099594a9ada1a14ec3cae2aee54d5d024d9b56cae8728a9332b5855c66d6b2a4ae8b5aeed085ad674bc2a4152395d936cb5aa6ce8428a115a2fe55c336336c7ab65cc24c6daae15ab59a60264ad34c2b48b1daad9e90d31da5dc6d8b9bd2a9b560cb9bb7555719f5b5872a436cc38a11871ea3b4a95741a64c8e68ba0b5b9a2e865b3a126b69521da17e2ac6d28418e5ac678d31b4b10650ba1d6348398499964c822cd311e5c95a7283c8ab86db3a33ab5834d6b1b6569520d315e394c3952b695d3354d)
(k 8 14 0x5b56b2a6568729da16b2a647aba3225b4ada9a0be95a3b5530c31da294428ab92a3954d47c6b4534c8aba2ba728ed0c8aba2e94231656cb9861c61d6709908f2b4d370411e569cab583b5672da978b795b2d61eab98b5b162fab382b4e55b5530db0ed17439436c39cd31861caa991e0a954d1f2b4b96e410e764528ba05d54cdd11f16b2d454c7356b06daa65ac5aca9aface96d2a4ad15717d6742ce498bb9672aebe86ed9d36c7698f54c6752f069cc996abeaca167374d28375675f4e68152394d6ab6568e09bace8ad8dd5b56b15b2e6030ca94cd670e70a97055b5ac32e6753b575c526599))))
(br 119
(br 169
(k 8 12 0x36c6099a1822c4e516b1da24c30cdb0689625586d8e56e4790a68fa1795dcb782ad7961c8f0c3284304294b130ec58c584f99a30ea696d0ab5e5b92e46e4bc8618d59b63c82b61c95acc8559ca31e16a5581c98610a588bc8c31624981a4d136cd31330ee3b4618618ed2acc12a40b12d4558498db0dcab65bcab1332c4b934c3b4bf1333041da4d98e7481d23e96d0ba9566896a023c85534d32da5c8bf0d33046685585c8a5344db0ba9821f42e54d1651b62ca11e5aafa294cd30cf9)
(k 8 15 0xe732c2ee6d9a60931566985282b59f24ccb0d321c1b631c930e71b303e9267c8bc9625a9a62667b93605c9ea559730559a665aeead8b78cb30c2dad0aba2ba1a6568ed1771d25ad7916b0fa0c136c5b99a7c83345b4c12d67c986b28ab85b4654d1af2ab8d5aee2cab598656c3a55d1572d633236c930932eeaeb2617f06d8b75dd9d56cbe96d049ab6b5ae69d8d786db9e4fc698bb9ca1961b666856db93526bc7d15b2ee5b4b591e5c8568668af1a65895d1772e434c5dc55b0e548b28659ce5dce55e415d39cb59a615236cbb0a92c45f85598e7480fa32c6d9724289514217f5ac31e5dcb5b0e658db2a416eb582dcb130ccd3e54d))
(br 105
(br 166
(k 8 12 0x15d1ea1627287a8b599a2b6336ae9532d6729521523224a8549ce2a6574b316d12a478739532d67287d2e457416e24ca996b3d4a90ab96b09354ca90a71165c85dd6b1b61c15acab9ce5946cd53264e50499531b32cab5957394b15e41362e85b48f1b30fa16b1f4a91cabc8d996d2ccb916b09907316b2a47d674dd0215795ac6d85399e07d5acb71866686686b15b2d6594bc8fa2ccb13e41e42a6574b59ca1f4b903e8dd264910951ca3822ee54cb59ca4c8912b41f42642656b3941cab592a0e63696217f31e5dc73ab631eab8ad95361c24d3302658d1ccd39a55ac54d5d2a4e9)
(br 169
(k 8 13 0x568dd030ca9634ae8c78f91866e9262ae1ea6787a96519e7c8758f530c5943167c9ea5583a44c9651f42a4ad39c3cec3821dab59c3e454b1e49afa34e3e4374bcaca3dc5746e82a4bc936569d204296a7c8c10c11f25486e8c116a4c8559723322a4ad3d56b07d0993746686e8b92d65685688513268824ca31522b4c336c2d456830cad47cce95b2f22143a41d24295a3e58d02c47310e23e619326e8356b38f5126316e4afa39a14e56b1a37415763c7aafa19e6eb22548548c30a70b314e679f22d65887c8b39795acab179152156689b666b661823442e5913926a42e5990e52a4664bc85c9ca1b624c729992a5b91a915d1866d866da71b6bc8d4855cb3b22bcb661792aec8b1e2ce5e4c7ad616f31ed4afa0da35a2a4c11ba172374e56e43745f59d664990b5826dc52d4b2b360cd132bc84cad62f259db10b396a60b722de59d7d3e56d)
(k 8 14 0x1bb19d3426d4f38bf8669721f2679eab398d167173334c6af219a3a46b45ddbb17967d9d2cead82e58b2f20cd332bc8738be9f2ceab618d39c366ccaee6b45f411e5599a374f959da52ba2de0f736c2b58d5e43e4368ad07495ac6823d8d33411e66af2b3830d673741723a47d0b11d21d22657707493632c2ad1339cad0e7136ce84d9ba0f9162428cb3355b0618f51724c9990993a55d7041722a5670abb72cd8c6854857acedc84cb320d391e5687d2e4e71c109333a33ac398f56c264d08579ba372c6ace3726847bb167c8e2872b7237263cd39931a770ce7336bcada16b07936ccd18215ab68ec8b59ba095375b116b3945ad5d0ec8e55f459cdd16b57459d6d6641a2ae8c115abc9320b58c16b4ad0c15f4264dd2ba7481ea6956b07d36c5a8c33343a45ad8b16b07d6c5675f45d4c58b398b264264e934a6e858af20c17b4265b102d6b3932f68c12d56d3e565)))
(br 182
(br 84
(k 8 13 0x1f22f259ccb0cb2fe30e5c9990d115b32ce5065ace6084999933ce719930c296bc85f4d13a2d58d4899024cab305793946acf91a716b3943e472b56dc8be9a70dcb222f2d3982ccaa62ba336c384f8f963cbf8738c35ac1f26d8899ce2f227c7399b32c61cc319d66557072b4e5fc30d8f33232260aa69d8728d9872b1e186b599359c5e4634e5332a9a5e27e073b3e63db96ac23e4cd3f7a45fc54d8f0e72bcf4af20ed3341136457916667839ad632ce505ace72f26fc978c37a58706d8fa394668dd3e54d)
(k 8 14 0x5a8d119a0d2394ad0dc9ce2d6d085e56b166cd8b5afa4bc0ed36cc119e3ac395b954c2a65acdb534b90659a23ac14a558b59962d45d85ac6d0ba609ce1ce6e830454ce513e5c85c8c132c344bb0872fcdb26433c304d10e50992ce5a87d32c066ad63e9720a53049d9a26d8b389937433c6d9667c87886d99a0e719e1a4ad394664729820e70a6af2a9847ad6187534b33941b95ad75052aea2b5536646855d2e4052c935fd530ab32ce511339c6187681ccb91661651b4c1196729b62ba664c59ba4c8728cf0c10c130cdb099374f926c073ab64c8b94ec664bcaca11f1872cc998c32e456d7953409934472b526e4265990d11cabcad62b619d56cbcad64bc5343446e932305653e4b7))
(k 8 15 0x15d15739c1ca67ab61961ba3ac738ca986ab84c8619995f55d4ec13e2f21866599155c27d73195342aea762b65759b14d69cdb1992b65bcb3b1e0e95cc99872aba5bcb3aee18d0c35f4668679913b5674bc26644d6b17f18756c3dcad9f2a68bf96b5e40af1eea6a66bb8276655911f2adae65bc2d4664749325e4734f95943a43b499a9a06cdc123ebfb52664bc8ad8e51f274aca0e90d11cabc8f959499aee074b229d874aeeb98619775bd9713b13b39c619a11c12e64ccc98d08e55e474aee2ee68565574b7)))))
(br 166
(br 84
(br 105
(k 8 13 0x31ab58db19e19e5386d98618754c67c6ad535dc24c5588f9b62a666cbf9ce11f2e4c30ad33d670bbb5661ccf8a98b719ed985d8c69ab39c89b1ead85dd9d059db96758d19733e366b3ae637ac7ad6ed847cc355c2fe2eecf8bb91306db3e73b1ead8bf873b1e31e36d7754c69c6e58d1b30c765c68d9f5cc69c2e6cfb7ac7ad618f54c5b577073aa666cbf8d9aeeadb561ce1cebe8378c3126126d98d9aa633d8f0c7986bb8d99532ee6d8c698f32eb5aaee48b98db1672ae10a69d732fe73832d8d33665c5f4f533abb8c388fb4e55c6757754d5d)
(br 114
(k 6 12 0x2b414347ca31264d8b315e44ccf0509c215ab68569726d829ceb05094e6796b15636ccd15b2ce2e665ce70e11976356b0cd99e4ed6d05b8e74cc16e99942bb844ce719e5dd570933bccb)
(br 195
(k 7 16 0xc3286b39731cf1b6bb8bb8bb9b639d6d173286a98b9832e73972658cb8a32e60e622c469862865cce715b2ac4ec234c30c339cb915b2dc63826cc311e2fa738b954ce109b1c230c558619f26d87683391e2e614ed9861a865b47912f276cb99aed839cb69967883366d8bb8e730dcf06d9dea99970cd50d5d)
(k 8 14 0xcd1573ac73836cef1d639cc30db15723e24c73856ace116ae9862dce10499862fcaf1772661c25798e31e116b995d2ae6787087089330c5dcc707d14e30ccf0ed0db3a43e42e45698633a639c216b30ccb2740ed24c598af0ed26c2bc519c2678eb1ce0e75ac63ce10c79c2a98a987699eb386cd730e15acc78384cf65d5730c25e758e70d9b1e5ccad8c7ace0a13e56b384cb22dbd02eccf59c3ac67ada31c658b384ccb90c333d6d39c3ac2dccb19e19e73849826c9339e2fad9aae12622d670fe8f2b698617e479c21bd34e768d19732a631e619c26d8bb94b0c317736c738f919eb387d4c30c34ed5765dab))))
(br 124
(k 7 14 0xe71c21162dccf2bc2e67b93a2a672855ca70579a61aa39429ce1286558698cb2dc6dad60e26199a0519c25789d1ca2a62a653869975286366c6ad613a6199af086a9430214d31b65c85c89d355b10a7186669761aa1ca658cf1763354b0cf0e70739de1b66990a5c84e84eb2e16b2bcef2866a82e4d50d336c30c30c5396231a2aecb9727799a19a7286d8ab9961b64e8d31ca09d2ae5399a708346cb85accd63cb95b5c9)
(br 114
(k 7 15 0x1770b59965595316d0b9162284793b41c22a64ecab11a0678ee4ed6b2c45acb71e4a70b6a761326d86387699aa98ad96e1aaa192e16e10239cd084e9c25c8d50b9334468990ef1576840f2269c250ca12ca11a26416e19a508f22342a6639327085ba86ceaba1332a655866ccb39c3b429cb119a2b4cf0b284e9722b4e109b2645dd9736d4b0cd05c9562642e4e732c2acc716d33cf1)
(br 174
(k 7 11 0x1f49d03e86d91a288813421da34c6933439ca18db2642bca18b73a42fed38d39de50c69ca1b0e5dccd834c9965c4ec30ea18d366da12e41845dc65cdb2a639db10d23624c86582844d98631c690ce98e748c88cb8db6c4b92741a631c6593a16e32e638c32845cc9d8f52e4790b7334e1)
(k 8 14 0x19a2b47486a8e119a308709320679d25686987792e1de2edc93541deb58db0ef3b4cd06596252c4e8a58f5284e11e407d3bcb11aa0de568589d21aa4c9e215e15a668990e49c22666697207d1a49d04e8d308516b2e4e17241a63bd331da668e90c411a7a8e10e12b43844e8cf1a61c2768d51a41ea3bc691530e12e6b5a662ea7699a0e1214996c454c6aced0559daba874850dab3b4bb0ed2861d25b8ef05cada3bcdb0b9133334e16dc13a708cb0e11da6782844d9da668709b6a58cd87095363c2ea34d8f17366d6b0cd5b4334778d355c5d45d8699bf55d97724790568ef32c5d8bf0ef31c1ea59cb59625b4cf133334f1205c1)))))
(br 157
(br 112
(k 8 20 0x1f22e46d4234f92d40da4c8b91f24e8cb84698f0c32759d18f3b43458d2ee186be819d2b4cb684be8bb9b62ee5f4c358c58c24d8f5b436cbeae62c6b5861861afa2ac688db54c634be8469636742c6be8770cb5acad1635b5a50685571a3332bb97f31e33acf96b16b132d299636c68ab61320dabe99d19d5b454c7a96d3b5c92a41b6568ed14e1a26185acc319636cf90816642ac6644f98610a688a994e3c83b8812d609d136618ba5499a1532a47282b4e504691e2c6768b1ad629ca90932d4bf0398e72d4428af3545940368c2569ca28c2b44696d2a447caf0548da4e9326582d4eb0eb29c658db3342bc5b86687396a2bcab0a32a4334db3459305f8db19642858da1061b423425faee342b297d2646a8d889939a32e326bbada1975b5a17145dc6d8d53a436ce299b2ca1a2334d8850d872ee6bca9684685976755d)
(br 119
(k 8 14 0xe71b61ca15e395770db55d6515b2d618d0b564d570e51e2ad9aa3266d92631e595430cfb265945dccf9655ad7303446d9a365cd58b58d19b65d8578a93c414e1e59915e3045d84d8bb14e2ee47b5666aae5ccc31930a9684234395935dc3a2bb97d5cc684b95742ba2a42dcbf83eb2a669860de39c56c7baee1eed399f06896e24d7f0931955ac68ceab42cb99632a32a2dccd0a9356618548cb99a304644d15fc24c618beaba5c9b6b1829c5a8729a21a260956334356668d5afa1b13344e8c13b44998619a2fc2a4c30ad12e2a4d10cd18664cc136d53)
(br 161
(k 6 11 0xb99aa2fa24d572d65d8cb8aeb0e19758cae8ae95330e1a165d63344b316b2ae5d9ce1aa2dccd0b316227c3b4a716e758304a90559da654b59a216e758788b71635acd50d53e4c3)
(br 182
(k 8 14 0x1b608d26439c264db1b4c10991826a8664e719916e6a96a0eb664664db1021a46855d33415a09939d5732c25cc10dc91a264d50ad0d2304cd3942342b42b479204b58578e49ee1967284096b3c45ac44c8d304990b308132c5d8ab2d4d10ad38a1ca1cab5982132204ae96e0c1395b91b92ba468ab9631b1575a10569ca1b6cc8d8aba4d97204689b304db0c1172334e51632a66643dcc1354f90898ad8bbaae72865ce758c394f10e19631dceb32c15e304b199a0ae29ce730c1872c65f8c13b4658ad0c12e42b4cd0ad3941ca4c9f26d87256b344a9)
(k 8 12 0x6d9a11d565433419a75b1e18676863dbd31a674db0ad0e5146ceb420c339d7d55cb985cdc50d1855b26e2aee0cd675a15740e758ccb1761766d8b1986b58548b90b52043accd0c33042fead83355b182bb866aba594db15d354354609d22fe69434a3aaca952372655c958c394594d08db58c44cd164c724326688e5595730ea9991a132a54ac61cab999a1465ccb2864d7717371422668aca4c96319d19d5dda1574334395931c90cd6646e4a958d6b65cb7)))))
(br 151
(k 8 14 0x618fa2fa6586195a18632d9d0e71da30cd10ed335670c11a23340a939c74b5634433cf907a9a2b787c9eeb18608ed1a21d6c98cd1d2cb96e13e63c594bb16e3dc39c39caf1562ecd10a90f13447398616608b3c4c30ab1865acaf05995e2ec618cd5945acf73540b321c76c655ab30c57876b26b396f0a90a939c2bcd12d6b1830ca9326356b789b54c39c3d4d10bb1827687699a3a56533d430549ea1822d633ca939c304304e73e439ccc8689521aa7cb3a1da3dc758cb0c9aa673b1e13210a6881e4ad3b42bc234f50bb3dcd50eb1da66852c57993186738689da19a75982b2ada0ca8b7b1e61861b660e630c66861b4a5bd731432ac758b598f64d670cd2fe5bcce9770ca99633db30d10d12da658c3684768d085bca96e56b58c1955cced0e763c6e437254986b5aa61a22b415ab6b32382664cd03c94630ced594e1)
(br 169
(br 161
(k 8 13 0x66466ace69c5199e08763cc99670e761c11a5c8f70791523c4cf2cc63cb396b1ee3bccd6cc1673d4669935f4d38cdad66983458f18f2ac61ce7039c68b92c796b34c34c3344399e0d363ce72cd8b0c598f2ae678ae97d31e5acd326c0ba6aca936e3341f2f7ade152344f10e119a3445bc55dd90c1344f50d30cd3851f03c58f6acc38ab9872ba699cebe82adb11521a256868aea304ed0f10793542a4e1063ca912ed59ce30e59cae98f34c930548cf59cb7ad66182fa738c334c60830ced04f98f2cc81334eb)
(br 119
(k 8 14 0x13e195344db5dc618618ed0db6cd871263865d476d6b0cd1c32d66d8548665335acc328434cd163c3544f87696b2fc28463c3723496b29ccd0f124cae8b68a15bcc30b795d2e424cb79860f223cc10f75ac2a4668c105cb2a429a26daae1821565acc719a0c79752aca33447587c8668c12a4152609a20f22a4f117d5743b463d6b5bcc30398b790a0fa548d12ba558558a73541bc6082d56b3344986356b2dab795d30cd33d431e7c96b0eb0c136c55861c9f0db6fc6898f28c1a2c3b4ec986da9614218e74abab283d4b5068b1e5c819c56952618dc8689ea1e2619821524d81fc4989b2a4619b60592e4438ad9562ee4781ccc329c1723b658c932d4688d998b29d930730be8e60e67c96a0f92d48526c2e55d34ce7)
(br 112
(br 217
(k 8 16 0x1561b6759b10ecb4e15abf85f4ad55c5f4634ad19911658ced3a431a56b620ba6f44e81cd9d0933ac39c679a61266d95a13a12623e6184999e36cad0e8b3a65455cccafa4cbb21bd7646559d2142d655d7d19e1ab7659d05599536ced3a45b4ce9b90ad5f4274f96c5db0688bf36c26456856916618cf0ed2da6742d69993a63b6e548688eb0a70932b439c8f8cc87924cb50ad344d30ab31c2b447c9d36c1ca688bf19e36c36cc71840ad2dae49a63acd890a11f02f86731e5a85a90e498c794e6986997e31c2accf0ad11f264b58d136ca964c29c1a28f95a55c354850a967423c3b8853ea285b13343446c4bb99d2ac7585597731d4b)
(k 8 13 0x264db16b274d881b4d8932be8548f50a5acad89da1653b4e68698ed16abe9d2574594cd0d335472419e5a85a9a66f48114b664668668ca90a688de87a86d0c318f59dbd35661d7d0d32fadc863557067aaedeb2a5495a16a26463cbe9520678ee548dcb92568674b295acc8618793320f2699aa03896a2b4548856f5b15b42142b42e9523ac1e445986386344cd0791571865948f2ba152264429a26d8db9c9326085344db0db335950c30699ce15a61b1e2caae9261735dc5cda71ea362132cc8e959434466b1e386765953b5cf))
(br 182
(br 178
(k 5 9 0x1326c46647295a0559cac98f93046a8d10c98d11d6b3a9606d1e4608e51a23e4cd)
(k 8 15 0x31a665ab3263621726f45a9996ac6ad911c564d671d11ab2ee66cc5b72d397f09b1e21c5634d59523566e48504d8eb2d4beb26c7826cd30993946a86e48d3046886195ace8688d39522ea69c3c59d2fed9864dc133ae286659d19d3e4674a95f4336e083458d7a47c8568cf1a215a69869952e8864c9b1990ad2a4d35f58f1751aa3047c8609a619a304618c71ce54b727a8264db05499e1991527a8d9956698409b91b91e4db7bc1ca13658ced33c394d98729366d8dc9aa0cf1b6d98bf98f26cd370c24cbe8549da6182a49b1722ba2e45683695269864cd33541b92e4a93043925498673a3e1d61822e4db0991021a6688a9113102728608c78c12a426c7a99d265d16443ac2a4f11ab39c44c44c5c8a96f4e50cd0bf2a468c2a58f2e4f96e42c61f2deb2636e19e64c7bb66c5869b1e31e1c536254b7a37ac887c9bd64dab099362355990c119a182728d10a93e59d5f557))
(k 8 14 0x3e4759932de16b1d25493a1265acf516b37a18f3d46d8c69863ad6f054936126759bd18d3d5932b43ac7a864c9d1b13323e87a86db26568e60f51d24e85fcc99576443995a1f41f47a96a54afa0b53a4264b90b93541aa4e9eaae823d7d0c336c1026d9a21750a9634cc9ea5956b33429c8f8559ea1322c4538d38872d49311f31a7383e46891a1f24e8408d12b48504d8ad17f56c30c4d99e18d2e53314e738dc8419866744da3e3326ac2d64eb1a1912757d0932b4f50ad32215aab8569576f40d2568569eac6b9210e0b924c16a49936738478873d413249a3e0fa678ca8f918d17433d6b29d932a45f45947a95614e67815a7a95633c8107baae11e26c539eab582acd10f52a4c31731a230cdb335b3)))))
(br 178
(br 96
(k 7 13 0x50c698591e41a6469325f41a636c990ed1656d15a0d32b433c52ce71b37046656b5b430cdb1433b46d0e71863d4d10ed1b633236c6d0ab344cd14b1d616d26436c67a964d8970db16e669ca10a1de50c6d036d4b176368cd5b4f9)
(br 60
(k 7 12 0x15e30c26c72b26b587056b33464cccac62c65cd5d0ad19d0e71da56b321a16c444c579ce6885a99d19319a569ca33216a4085a8ab3445b8669ca6aada11a0db2b4e510a1ea3a4689761861025a8d10e529ccd19716769c7059b574d30e71932ba698559a233415e26c66b2e16a66c57ace19a2ada72d663ccf0ab30d430ed0991aaae8156c991ace87386899e3546da9611a3b48507113629c5099d0d1214cd0ed3a4e1)
(k 8 14 0x5699e36c658f908990a688354995745b42b4d10e912e7281aab69ca15a688ed2641ca508688e11ca4caba3e5b10134995740d3394991a22483547494b1f44c8344495b4f92d45ac7343e8e20856c59d0c35d42d6ce8408d50ef215b11c25a8205d91f216b33c28cef0d11f2618d891a1865acd32da248d2668468ae96a0af2b46d8c739415a729c20ae942728e10638cf394ad05690a688a18ef06d8c32b4b586890a7086d942668d2031cb72d55d17d2ba729d20428e13343e8408e10fad885dcd5132b696a7c8c22da0cb0b695e689aa16d1de34d77674588fa28434c708354204e15f4ad0b58bb34c708709aa0d31dc6a9ceb6806d5b57d16d2b42e6568d991aceb2633a2dabba96728698e11ca36d5d05acc7394ed2640fabe8132284b72d55d1da7481a23e96a07d3548133599)))
(br 171
(k 8 13 0x2c6b68e10af15210a538549166986993619934c34cd1152152788b69da3322a4688b79960b52ec65aee778458d119a2a4284cf3845bc5d8a908f3342656d04e94e33ce13e4c30d516d33c15a458cb3841a5384c334c930b18b18c6a26cb8cb936658116cb9522ecc30394a944c5d9c32c60cb26d935b42b4538cf0a969408b30c635632a4cb384674cb9950b932acc8be8bb70462c2a5972e62eee0832a68b967058d6943e43e5b91a23946f444d7d1d334abb8beb1a31adcb822ee62d7364cd339c2e4898cb18619a2de32cc33bc15a668334ad304264bb0c333239465d632a56d04291e24c6885c93a1764c87c8479ce24ca90cd26c1cc5d96f30cd30b18569a65cd7705497e7c8c3384db)
(br 185
(k 7 13 0x332d99a30cb176db86ccd367d7737e0cd0ad19f334d3226e08cf9c2c78c699936633e19d1eaccb665d82bd8d64c32a548cf18d0ad2a4b90cf172608ce87395accb4a19e36ccd0cd0c99db39cbb15e0cb116738d30b90ad30cbb0c331c30c4599e19633caf2a59702eddb0bb67ccf05499e1daca8f930d430db0f930cde81ce6995236c61bb61b66683e4d337a2eecc834c9319e15a61952d2824ccf19936d9338567)
(br 220
(k 7 14 0x18d5b467cb685aa2664d8f19f2eed2833e266d2b96bb8bbb6ed987098f14218d2dacf82a4d3182bb996e08ba86998218d214609f21860469827c8af34c3e461a865d834cf9186668ba9433c405591a6599a7282bce09a632e34ce564c33ad986586585698d34ce77cc0e92ac498c99ce33cd32bc30c70ce73d20fa7c9936f42842e4659ce2bce52a5670f516f0cb65cf91ce18d4cc7b8cf0fb9a33e5a50e577432d975dd63)
(k 8 14 0x19e1e2618c69f21863945fc1a71f57d58cf93361a669470809b3dcb79debe9a558d7732c0d3694ccaee67c3961a23c44cca9332eeaee65d6339c34c3261bce50a934ce119e1e2898378cf1331a6bb8c69f2578c99b60cf32c2a42a4af384c30cb18d64c618558a91c22bc618bb5b42347082bd3322654b2e0c3345430d11521f215b5dcc68cf2a5a534ce759c36e70d6d2ea6f4e68b3b3a113069bb6b3b36186e19af7146bccbb2ac7834d7719e5fc5dd9931e2da15250c68b3a199674e10cd3260c13e4d08cf674d30e29c36657d59c1dd5dd7d58cf5))))))))))))))
(br 174
(br 169
(k 7 15 0x36c3225c98e18e778d30c930c58457d910b484a8ab3a4bc98e15264812a749525cb0230e5f8b18c198161cc338430c63826656cc92a45c9a605595269963334f515f0bf952152779870cd0b33245cabec09d617231c56c5f8548d92e463860d9d3825e4c33842e2675c10ceb9ebc85e4e1634d318531a68c1d659b3aafaee1695dcbc82fd79302675870a93bc2f26458750d3b)
(br 176
(k 7 11 0x3a42dc74aee30ec1834c518c35dc1ce30dcf286cf89d5e4e11833ac0c19c2e78729de695771a51de9fa7611f6942e4678c73a439c50ce12ee69438436cb918e7493a334172b59830d6b06bb860cce9a5274d09866485b8b30e139c2f6c1aee1c20fa694e72e461cc68cf23e60cc336563)
(k 8 16 0x3343355905b8db3344faee2ee1d224660c8f2f2c082665baeeac85dd9d58ce10ac8c89673849d09d1853349104eab24c8708d313a548479673642757930c1a661c66b2259cc287a87d1223346c8759d213e30dd91d961581187050d87645732f69d86981bc33ced644a919112a6c88d04e84e92ac8811e4ab225c4d930d631cd2fe2fe61461597605771cd1736043b466b0a0e74fcb18cd095275911856355907699a1cd2feac9b218757d810bb28613a335cf4ed792e409b5dc2bc9f0fa5c8951321d6648b18b98ad8e9705810f50952763d42e41da5c9ceb1b92c89692a42e4cf8d89c214367dbd0bd85c9ceb1b222eeb4860ce6b363823ca735c965c37ae4af2645592757d)))
(br 114
(k 8 13 0x19e538992660ad5e44dc5b463aa658485099aee2ee9b876afa16b365611615a5a50329772c6be9532a41964c86584c98e2ac31c8f5ac564ed0995e58138409958458569152c385f8b354c2c42fcbb96d2b4b08991592742c57d5e4eb0ed2d65e46c8db16132d3b05baee0f2b68b0b0205b5611e4a707930e4ccb5aa6b485d57911a09b97d5dcb74cd5905ba6614ea99520a5674488a1181181675790a12ee162bc8245592dd8502c248b4aacada26e54ca93b4cd)
(br 108
(k 8 13 0x1912ea1635d57116318a2c63eb026185b4c0ac62c6c6873aeab586155930206192a34a549ce1ce5bac69985b5755e460419eb19430d2ac6604c2b0e618a708f98158c36c614d6ac6c69695ac102b4af2b08b181525fad2186b19c22d25d4b19d614330c5a5794ec35ab48b4986b686285489f30c57cb3070986538254459c25f8628d9986186b6875abe47830ca934c3ac6186d8c312a708c3abe1b630cd32e58154c2665c8b1854cb2ac6b5854cb5b02539330489362745c847ca9b024a9862d252d79384c7030a5e499b0e4fc314af13670b021c2bb85e4e156537)
(k 8 16 0xc31632b2638ac8e15f413a7082da73a661eab5afa0cb8ce4e96d0c70b39c2bb96d6d43024ecb6afa559861d60d33d419c6449b30270858ce72da629862da998c39772c6b5aa65481f4bcb5234a52ce1585690d30ab4cc1872acd315233c6394e2a61566984d98e6184cd590c32662ee63af21a608f2b4c326617d704b08fa26629c2a64dc4795229c4f8fad48c2ab215a615796045c44cca90a930c2ac136368c095261854ad62da5c4a754c0c3194538cbada11e5684d9332d661c7d2a4bcafa102b0ad27082e450d5327c30a0c2b0ec0aa64f93b16ebc858c16454ad25d5530a927458cbcac2619d62e213f5c42fadcac615358da92a4392b88b8b525b57514b0c52dabaaf20b9061ad64884f8639863c9636142dcb19755c55909fb0a16354c4fc11e26da918ab198e2aca92c20db6141d4b30a9b0a23eb69522be5b47d036c7d5c433ca9314b91855e5813b4cd)))))))))))
(vacT 135))))))
(vacT 131))
(vacT 130))),
(pb 1
(vacF 129)
(pb 2
(pb 3
(brp 141
(vacF 141)
(brp 144
(vacF 144)
(brp 156
(vacF 156)
(brp 138
(vacF 138)
(brp 135
(vacF 135)
(up (br 153
(br 154
(br 120
(br 117
(k 1 0 0x0)
(br 127
(k 7 14 0x1890c38c3976ad96d5046645089d564a998a0ac97a574524e51c43945cd5d6947a8132ae9ca598524e9534c70c70c4ab652431d4d61c1ea2f56d29a394ac88fa925d8ac8a59766085656f0ab2de156b897d56ca99162a6798c386259d18724d5b0adb0e5b5491825645e98632654ca687282fce56245bc8b16f5655d2ccd1)
(br 122
(br 115
(k 7 14 0x23e1ab67cc598722c4f96618722c624b92ac30e5499909d14d22d8918d19d665593140b919c4eb12332ac97617a061634b698905489f6245ac2e59f5655d314c10b38a0b3e2da5758916d3025ccbdab22e654c564a9ace34eaeb160c12ac5e819cab2e4548b396618253aee8f81915acbeaaecf867cb918928243ace28255d8b04e9722a42344396615921cc11492b25eaee479a60c53bc12e55cb693ec799613a2ce5dc8f116304c3)
(k 8 13 0x27c85b0e304bb16613e15627d5d055aba3e855c62d7f27d4d052ade2ac2ad7f5dcc70c3aee21c4f85e982658b78be9413023c8a09493021bd31ac49495358709f0a52f4c130c664c0814629d7f15923d8b0b31671fc5743e91ebb810ea9b1217c322c494123c5f5492f42e4312b38448df96731ec8aae08b67c63c4eace132b7ad61822e45e8a713abb91e0a91bd7f30d0b043843b12a99590c8ab2574b7947316478b78a9b12b38c58ac85c8c117c515672b633a17c604c6b12a9aee18905f564c0aee4da3e11e1595dd1f2fa17747c6755959d8f1472a62baa094d1452821815dc5dd895751f14d5257f2acd3))
(br 162
(k 7 16 0x34c6182da6586e47d2ba17f1f54d34c3b4c1604b90990bf972172ae8b68b9604d3059caea3e4c9a231e2da5c85c90e65859d8130da90c33a426c2da16d59c850851b91f54d34c68859cc129a659720a6972699d214239c65986b886988f9960d30c698f39c659824684d1a91f416631c366c8996609da2ee63d4d2e4344a5173196618234c307b8c1344a50a53959d5643b414ab6b3a1ca2957d0e930d49)
(br 172
(k 8 18 0xe939d99192344214459962ba2342ce1fc4991a25409f64cb38a1634ae98a214e718e2da1dade822cb391a2ce5ddaf296c693d2ba214cb30412621d1f13e17610a658c98a10c559cc129a738c92741566582fcab39ce515705f8b996b1162fd8b45cbd873aeecf8b69533023526fd6b2e611ebb8cb2f6c786448f0bd2fd671571772f56f04aaba1d2624b68fa1a51a517cab23462c59cc919f2ccbd0931ce4ea3e6985c85bc4791a2f611e469722ae4c8c934c1266998a196126688499722648b1992841de2fcd32f627cbd011e6891a1dc27c9355c73827d6732c264bd04f9965098217a1a66082e98a1de32cc905fae659c6097b39c9d30c3446385bc2f463493304d1332274c303cb3233a4e8688c32da609ce17a5b4e529430c54cb588faf630c30c2f51f5dcd303244389d47cb9069972c79963949b)
(k 6 12 0xe4972069aaedcb022ba1825e8b3aae1122865e9570bd644d30a916a34c459cec48c38bd8c534cc915d2a62ba73b522aecc850cd314a2f45a8c91bd3454915715759ccb))))))
(br 123
(k 6 13 0x9f274bb9baae8156a4b023022ad53384534564dd15e2cc1e66896e13a344cb18b31c344c11a63940d12157705faa659c33aa9ab2c09c2a2862cd32ba21c4f8a28a99822ba2a4dd2acf5)
(br 114
(br 127
(br 104
(k 7 12 0x63553031abca9652459a26b68a48bf56c1cebc82fd1f0bcaee7383e9792da8885dd795ccb357456c17961d4b0bc95230ea5ab6738888c49ceae82254b2ba578ada920935cc2f2a5a22524c72ac5cc19d2eab6b121115b579292a58bc8d4a221bd28acea9204c8f6b98b996230e498bf47cb6ab614b444675790bc8bc932b9a3eae97617e17e0ea1f4af2922ee52ce72ac5cc5dd492ec34aa48af2cd59)
(k 8 14 0x1490bd95208b226b788517964c5e4374ab1d654ab630e166b78dd0e128d53054af22e4c4aba0cc90a508674c9aee5bcad1772de6eab25f8bb0a582b51129a5dc5eaf22962ecb7a92b68cb8bd1892eea48cc8c9b2e13a2f4598a15bd735641f42bc5e5112745cc8896a2e41a4bc97a1735045c9793128faba1d224c2b5491492eebc852d7909120c5597a2e6199625871492f2bf82c4ab5bc2925ccab136bb94210624c2fd8747d5b0498a714614a4daf23a4508ae96605520c2fca347d5331c0932dabca960b6af263ab62e66247398f0b35dd590b6af2126c495954cc1))
(br 117
(k 7 13 0xad9672de31e0a963cbf0708a52fc5e85f96e30454ccb5dc871260b7264b69732ea5f432c3f8b79412bc664898a52fca916f2ba7485b55352428a54cb79a6304274b71532f42debb95332d79172a382e4be8b68b71662e58f23c5745488f054aa65e4acb162a64e94508f2e4bf15717d18b5749d28a2e4ac8c495928a2e5672bce7)
(br 137
(br 115
(k 7 13 0x2a4564a595d152a28ae94d2e42e42ad495f4d115d2f2152b69592ce698ac945304af16b17d5745ad45179179575470bc8735f42a5455245e55b0156bb942cc80ce55aeec5ab25f8534a92b6564b38564852e40b35b59f2b22f2b3a960c5af2a39775748f)
(br 105
(k 7 12 0x18f0cb17d6f05e8cb5bc7f0be9995248f055b222bacc8b785dcab59caeaf2a38c485e9495bc0fab791e08f5245e8c216f564332b7a92428b78b3aba63caf14d2f26246a457a92548cc8ab0ab5bc5890eb58a385bd8952ca2874a9a16752c2e458a9a1562e55d0b7a965eaf21562bc5bc63d772f55945c5bc588588b798e23d490c4aba2deac8b7a92558a39492f50b)
(k 8 13 0x1451fc5242923785dc6f5e5471472eea5ade28e09d28a6654716f2b28594a578a694514915d5e5472fc1795747f0bcafe10b5fd5d0bf9f26256b2bc2d6c497e0fe2ba292cc97ebb857ace3322ce54b1e0f9322b58aeb12145575792ce28ea58378850852fc5dc428fe31e57857a96acade5585e5912ee56452d890ae99145cbf8d78a4834a2eb78a6afec48b99791792fca48a583483f8692ccbca92b7aee55805f966b5a922eea594d2acb105256b62445cb124c61c32c22d731592ac35e378bd2e62ac6bd775256f14d5fd0b31c0fe14a57a1605bd495dcab0a4ade8589331cbb)))
(br 162
(k 8 17 0xc5aa67045d4c7832d752e56d3520cb54d991b10b6952ba8d497559d911912fe352b696b2b6c6832cb99323a55d03490b2bc5bca9a3e0b339ce111f07f15e558a99662ecd1062c56cb39767395347c4d87382e4a947c54c9b7245dcb595e1cea5857ade21639c39d1f054a16b9aba6985f8bb8e747c07314a4989b0e75dd1f17e548b3861c5cace7396b0c394abb8858a521c42c9b2ec61d4b0d8aee05290e52d776756f0bb19359ca595e2ee26c7088595eae996bc863c3226398f5dc18e5bc5d8c16750b2bc17ebb96717763c182858bc99163c182644a529621657b3ab79961de16f34caf18f2ee65ae61772fc1a2558d3166cf85c9761772fc4399363c53460869a96199284608b92ec5695e73ab20ef05496f54d1f32c152659a22ee2ee5598e2de5b4e1069aa642c9b06bccf98f34c5bccb5ac32d592bd49)
(k 8 16 0x33a698244449a22fc6086e8c16646bcc7996558ce9730a506f42c33262daf2ac5baee0a142d572ce6381462cca531c5d8bf15622e2f4d30a51c93325599618e608725890d11965596b0f95d431c65b3a304b75bc2dc2dc598309567382b4479ce19939c1123e95657842d732aeb78b78e72f4d317e0a59ce2bd8d2da608142ab94a2f40e6b796e638cc95731e076a164397716e06f214ab5bc304bf05b90b5bc2ad992bccb2e42fc57421c2a4b796e4e8535792e45bc5f91f54cd315603d8ab16b1324eafacc94d0634a12a431a5f4c3aa6c99a52962b617e34c6bc7b156a994b5bd791410991726946c4a699d15639ca15e55d32c5242dc55af2638a982b553031d9354db118d2a6b795d5e45e4a99522f25c9490ce90a1cea4865865aa615a5f8c7445995b4664a694105fa22ae85b54d0ab1ce5cd5d0ad23ea9af2c5863862d5731e5bc2bd9d34c5045dd6f32c2e4e7564e1)))))
(br 99
(br 162
(k 6 13 0x1672fe42c2feb5a2e18b18b0f50a93024dafe558c0ace2fe5745fd8130d5316e8f8588504af45c37e2bd6b30c798608619ba85866cc354d6f0bc9c23a4578f55dcd3)
(br 117
(k 7 15 0xb6aa655cac8ab85e55317930c5bade2a6bb96709f2a63fd4b2b217954c55d7714b59ca496ac08a48e91920bd2a6274a696d3ccbb8579862dc2a655daf27c7f95216d2a4ab9811575bc54cb797759c5dc7fa9656cac982ba84785f82f4e92f21d25a87093a304ff179186312664bc9fe6a42f2a9afad785796ebb85b8c318327d671670c323c34a32595316173664913a4bc9135bd5d)
(k 8 14 0x54d790ab564499ea16d1172d6ac9535bcc30b79eabb9131590bfa162da5e48f96f54c5bd4b085b3a47d5917f5dcf51dec080c32eeab824d1f1865dc42aa6708ef604385132d42d6899771593cc6e8ef5d42ae47c3ccb92ce2de57ab215717f5051716e16b5bc5acaf30c5bd533842de2fce116e1c261845c559c25787495937577024d8b54c47cb396f2ac166bf8af5ac25447ca90bfaa65ac9d30c2a464861ade2ae5fcaf42c2ac30caf0bc98b42d6f5dcf510b1c21ea5f4c59890e15e45faee2e6748bbace3123856f44d5d)))
(br 105
(br 162
(br 143
(br 115
(k 8 13 0x2ac688ad0b69592bac597b04a99957412acf89d5657319f0bb12a2a5a756c62c634c892a5d45b5b359cb90ae86097615a574851a72a42146049553423d7513a5caee15d177534b69752e42ea5c85ca9ac0922048ab22b22e58104a972a690a2da16e24ca995a1772b6cfa9a5482d4cfb0217254ca9274e1054c174bb13a6058f18f2d4d789e32257567056ab211a1723b88f59c20c304a715616a47aee08d2a45347711e152baab6cf805d2a59f08d3043049d644970bc8e959c6955b61cc3)
(k 8 13 0xea0af695670ac94d2ba5796e2f253459c15a4797612a4b8a91595358f179574c3047ade25c5e55d54c5640af2dc5590a172b7aee0770772545c9172eeb79862ce186b7aa616e5345041792b58f13a618c0aeeb3853aa6549c23023161812143445c97611a2bca95dcab0c12b22de0a7304bb19125d8f0b916f63c9d0e1177604a9181152a99867a859c5e56f1670bedf8ac94d30262d9b2e415d11ab3b7e5782e460ab62a49b099097302558549a717f6046058f26d530ad1913444e827497304302345912a42e2548378b70a963c6089d25c89045ade2a4b530cf3))
(br 191
(k 5 9 0xf50bc8ae96b504f517331e749563023a4b70b58ae9d2579861620b12ee6056b09359ce114937517)
(br 119
(k 4 5 0x30e2c417273ad65bc5bcc3)
(br 183
(k 6 9 0xa49791d216b1822e4f51493a4c30469562c5471491ba182153304ab3d41dc254569ea6184a9720ac95a748b91ea57a1615e2b2ce8c798133abc85dd6b52517)
(k 8 16 0xc1187095296b38872ee5c8c339ca48b58608b92b2182366c8af2b38b3b0e172bb9ea12e29a548b6873a9a428e91490f52e4ad1a2159274c10b59ea5db1e1671b93025c8c302b58159cadb1e739492d48f17b2ee5cc18b51ca9172b68cc9815ac6755914b61c5c4c89592d6172c08ca9812b2ceace1495ac0708eaae97562c62d6b51c0ad152599c28b82cce11ba3e4749755dc2e4375175642346185659d08539d1716b08951c8b9772ac79acecf8be83e59517262d811812fabc85f4b5a8e5dd5d01d4e145d590d4b3a31a675592ea372565910bbb1a5f45dd5d15abcaced78ce8a4ad62b2a68122748f91a2ac8b92ec4b8569710b7524a9015ad6a9262d6b16b535810535c92a4535815b42a4215590bb8f51bab587c8dc9c2d88ad6043d41dce92ed6763caf0e91732e4608dd1d63022ce5495d384bf)))))
(br 174
(br 78
(k 8 16 0xd48cd9535e462c5dd795bc33e738f31c2ac8b78e71a91ce564a09c2282564bc8ab1cebb95e0952bcb78cf83bc458e155d8b2f637eb3870ade2aeb595356412a70aee618bf8bfaa618967423c8fb22b785642cc47b16608c49723a82e88166454c30c305595bcc085bd9f2d6cc8a38ccadec59161323042a44c8cf98b3041e6d3972c4ace0992ac624c11896457d08f97f15e37499172d4873857b3628ebb8c311f17735262d7f54d793d430262cb9b32332bb84c88f5bc5dc62d670b75bc64b122de17751c73b3ebc9d62ce2fc1ce30c8f332cf8708cfaf26657d060af22f2c581fce16657f0619473d45e4e15bd13)
(br 92
(k 7 14 0xcf9ce8984291108514d1f46f17e2bce11e62ae59cbb96f0e723ceb0ab1112f4429ea2a60be95e89889b027384a98113244cc308890e2acbc98122630c47ce75dc3856d0e70a93cc619d65a810a55ab22ce05f67cb3ab20ab59caf2da738ac9e63bc24c5b8e730275839d890e73122e83a8b38bf91f6a45d2ac0de5acbb8d39ce54d891325e9ea4883bc8d054d1f39c798ef56439d1308d16e16eb79d61862de2a68f88f8be5f45d3d4c1)
(k 8 15 0x3225640a32645f4a73045fc8f9527a8549d60a9384648759e62b25b85485e4a93d4ac8eb54c222709532265a83d5795f4810bd05b8c95bceb0254e72a4648624be8859125497a2165f4c13d45bc2d4e744c3042d455d0b1135acbb8459eab798616a182182b78a93d475aa6478b79670c4854b16cf9990af17f17c67c8f3327496f44c67c59c57a3e1d2b7ab20bfade54d891ba6645e85bcbe8beafe1a71b599224674d085dd4b624bf9791d4332459326083a992332182488f22de54c6499915e4284b839d672fa5dccc95e14767ca997723c4f430ca9a226c4d09992f2b78a9a3e549ea0bbade3785a8fe1522d4af384ab)))
(br 96
(k 8 15 0x11ead9ce08f9ce1a2b78ef5b4c3047ada2a6152ab94b2e4eb19933e644c586242b4b955ca58c48ccb22a98c4aceb68b68bbab65f456d6f06457754d671532eea5af27a84b88f95715734e4b97223e25c25d5762c3d4779763221ea9e842d570ad3d48f972b788f86192e10e30d6f54ca5ab20758b951d67055a96b685ca7a33262c13a3d53d5bd590538ef11e4f56f2da2b207c89d30cbeb22479ea3ac04e986b7b1a186b697d0738b559c42c8f4f4b955c47c322b6b162de7587aaee1d648863cbf96f16f2ac4e9ea438ce98d1d618f3d56d16b275790bf91f1567a93627a0bab685595a3acb905bc8f2fe2da8fb222d4c311f2ce5bd5954d810bd1812745c84e91e09313a2dcb90569562f56f5642de2de4e84e972ab859d6d15913a8faa661839d4744d75)
(k 7 10 0xab0c0ade274479d61533ac9b04493a2acaf0bd1ce1812f46056d3acb90b90579566e874ade17a2dceb023d4d296c58cf95b2ce2bcb939d130ab0b791e274eb0ef1d65c82b4e917756c52c549ce89855862d6751c5b54b0b91ceab9530b39720ad5bd4914913d2e55705c8fe1268faa62920be2fe47c7f54c5dd4b2ace104ea9613aab8b7aa62e4eb604b5))))
(k 8 16 0x54d6d32c2e465ae21961cea5af2196ac8324c5aae1795bd53064aae54d670cb05e56f54c5cada1ce2dea9ace2ce33ab6a8e1862dac5864aceab85bab260b0217215718f54cadafa5bcc90b913a54ccb1530b92a65b56714d1535f45696d1535bc5f49d3242e4c51ba548548a9a962e454d8114b5b45e432d6d0c359d6f2861921baa98b78ff5b432cb951c3fc5dd5356c1926eaae564c15d42a613a6e80c15f5af274cb19f3249f08b2ea302608bc8bb8c92aec585e4c954c9d2fc1c2c58c92bc32433e64afa54c8f055c77859d472a63fb5e2bccb05a9c25f8a398a03f99f2749f1992fc2fc8515e648658b38d79664f8c3304b90b51162bc13acc9ba7f86645a8a91762bcc90649ba6086086646092a6498615e186cc9c22ce5e4bb99644d6f5740b756d8f0c79b327c60ace16e1812f2d797332cb78bf51d45))))))
(br 158
(br 133
(br 120
(br 105
(k 8 13 0x8732d310a316b29c17cab0a9166439ea16621c55a260c13d44c4c094d2ae5c8aba263f85384998e61afe07aab26445654d5dc37abb9915ac0b95c4beac6186ac8899630c8ab25c8c35ac1eaac844a92bbb1e177564634be981112c78565770f51862b25cb1ec8aae478c88c5a9a2ce2c6a6b0261c3d57f07aab2bd8ab82e5595359b19d6546758f0c2ab20a76e4478c73d4352478c758c1ea5e9223163165c858b22438aca62b582c6739725245eae29f82c54910e32c44c2d6b19725e85e94930cbf)
(k 8 14 0x1592e25c8565130bd2e4c71ce1772fc4d8b59725642c61725faa653454cac94d17abba6216b44c17eb19594c42849b63c2aec78c38c095d2e22c6b4959674ef1f4598302a994d4c4728988ab2cd7f1590c7a8a67cbb860ab217eb18e52e42b2cf9eab39962ae0c127c3045e92e13e5999631cc30a697e32c17aab94d2ba7a971061cc7ad62c6be9775a54517f2e217ab194d2ae61844d716645ac534b8a2628a13a5faee2ee664c30c30c32e2b4ac617d23c2d6b4b5e7aa9219954c6656d2d2535310399ce1760e6598c58b48e663a7e12e2ed8f0508b363c399863bc30c7397e18622673b7a1af332a48779ea39d7b0a12ce3bccb564d5))
(br 105
(br 162
(k 8 14 0x62cc3870aceb88be95d0af34a5742ec5dc60ac6b48d79a559c27460afa19f5dd815659d18f0bf6055307093215e748b9047ab216a4983d459cb94fce71961d218f5a4acaee2c4af0d7aee37458a925d82b2302b49ea10e2e4e72929f8bf18108f3d58f074ab25247c95e1ba2e42bce91693e5a52145240e16053f18b6fccb97766c5dd695745c43a47a8e115ec08c0aba0ceb1e5785797e0d2b1ec5a7eb4835ebda7e302cf8b498163c67d770af5f5492a56b)
(br 114
(k 7 10 0x5dc2d2ab96b44c62c89aba10a1c2aeada2d6385630bb18b2f69f8e15642ec282c59775742bac585698e2ba55cc797b35559056ab2be82ace12a4af16b18b55cb39532da0a929ab4ac6049b169f8498ab2bd5914d16d34a2ee63cabad2316ccab22b232d41214b9)
(k 8 14 0xac8a48bd17e63d7d18517ac58a689f9812aeac8564b91eac792e10e2bc564749720d55acf5302428578b584995e7a82ad59172748b59771d2478ac97e5d862cbbad22d6c097d0988bf9eac089754c1d2c0831a9f97673831a438bb91e5d9ea19639c59cf50614b930231d3f0f511ec7aae4b8658bd9ea3166358f1696640b963d6955c3d5812155930460429a1c2ab82dd6b58cc705f9575dc578f526207ab3aa6ac6be8b18e70479727a86042acf51cea69c21ea2d69f87095e32247aaec5ad217d3d5532a41d22fea487a97d2a42ecc597d55d692a62ae62cbb9711570d7a92b5afa0c158c3cc7487f5fc2e4bf54d812d455cb18b58af5642bc2f4c305c57f24c274548ce8d51d4275812bc2bd573845a45fd411bf16b59d892ee15e18e2753f564f562c3a4898c3060aae59cbb97f3d5990f554d5d)))
(k 8 16 0xc987715d2b258c930ac84dad69f97f2c65dd49159292428ac858d495ac58d7f284c71132f431cb7044d6b2c6514bba92050b4a0a15ad9d4fc0996bda55dc24c42aaeac826e6a8c7564ef1522b23041bc9b8ab9375645597731d5d2bc2b29f8ef31e18eab8af2ec17217b27e17b2bd8f564292564af514bb1592d215ebbaba6a9ce2fa2262d6a2ad22d214abeab215d5dcac98f187156bf9662fe5dc156ac9571c328ab595e19d2bcbfac65082ac7f59ccb)))
(br 139
(br 114
(br 172
(k 8 13 0x5b90a534b3831d8928615e5bcd30d317e624b73642dc7084d97a3222241c2bb96f2bcd305e9a60a75bc5f8af3845b9b20af13a1bce10af2dc2ac274af34c1c2bb9672a65f8a99de65b3a037b86658b58d919d32c5e9a60b7156658bf64c32c5dc15eceade6990a18932c624d30d33e4156698ff5dcbb63c384578518bb2fc5742fa5f9365bc2fcef32c2ec15eb79c20f9226ce8579765e9a6ab831e2acaf50c778e1024c8915a1992e485099574af34ce7)
(k 8 14 0x34a16eae8c5b1a0ad9766c85daba7f8b38a98b598f5bd770d29a634a6596d5f452c2dcb5aba5bd8b0a68bd6742dcb696f364364b697616d2ed8f3fc296bb8abade18e0c76957706caee7f82e4d35bd5d0bf09b31c73ab62b6a685358b2ae63d6d44d8916f1aa09315e698e72e45b8bf19d31663863cb3aee6581aabe93a3642bc6c57d39c36473ad61772bcb39962de5dcb5b1ea28b58be9a615616b55cb10af39c5d85798e35831c658bb156bf8698c7996b7862d6b2bc7d11e89831c674bf29a578534a33645d85b95b63cff5a405eb5615273aa6153312d89a5332abada031d87644bd85c855ca934c63b1ab58dc9895b54d062d6b1895bd5734a14532d8f5a531))
(br 108
(br 112
(k 8 15 0x9f1feb49a532a2deac8618b498e3fd5d0c30b59665f98f30217e378c79fe17e638538b316e30d6f07f82493ec08638e717f1bc28cff57418628c5998e32d6f275bd0c71fe5c4574b68a5ae25a49f09f1fe63c316b4b1213e222bb8ff574186bbb024e8bf0c31fe2ce5f8c0aa645b561422fc2a41aab396b5745bc35ebbab20f6354bbad66385bcc752c2546a8a2ace5f96611109d26eacaee26eb798618e5dcb78cb8354a163cb38de1aa5f85dd4507b5bd4b32caf16b28205bdad35569524ca9911776240cb64d45296b88b685bc7fb12a4b4a2d662427c28cbf54c0c6518b3366bbb02c3840840831b162b26194e33a5b96705aca75bc14eb7aee0b32dc5bcc795729d8b1bc2ba5c96f0f91ac5bcac95d0c0ad6b38cda965995e1a559c11a255a562c5dc549662a659d812fcd3)
(k 8 15 0x5c813e59c5084f85dcbb2bd4339cb916e18e1f2b78739722fc489a606e93a1a65cb4a2ec374a9937574c086eade2de34cc730d591591375740fa578674a70812bd6f02bd6f3e4b334cb6815e5c93739c1727391e548ad96e898b88b88a532c2eeb498619630d5901ccbb2942fc50cb32e423cc31a60a91a65ed6b2b216b1a55657731ea195e73a8a1592bc3e8a68479675b4c30af2ec5b429464b0213eb485b4c75341924fb12192619523125a461d772baa19ea28229aad84b8c7146c496b05d85d8e95743a56f1815c4b583d58b0c35dc275815a5892a42bc638c3841861916ad8a32d65b8bb976cb85b8bb18b23d6d17750cff))
(br 162
(k 7 12 0x59c2fc13a43ade6585a5671b16058f17f2ee5bcc78bf843ade0de2dca92cd4938431eb38b786aa9618f1e4c0ae21f25c4a906319d2ba40aee2ba1812cc2c4a95256b0619322b41e59d564e12bc2c40b932d7d17d2bcb59aa778169274e10a595a2ccb51522e25dc5f4bbace302b598f2e42e5592bc56465d530a715e21d6b3bce7)
(k 8 14 0x2ee16b3bcb7aa644c1575f4a99de1d2b7ab22e20888af31c59cb916f52c2de4e953524e10312a9a625c9de17f2dea98a9ad61b355cb59535dce9604b51310e91de39d592961de3a425433a3556f524e117d52cb513117109331c2fc5796f2e4e12a40b93bcb78bb88d1f2578dd05e95e73877986ac87ca26057b3a55d6f0c798116b5dd6f16f5f5490d49413025bcaf52c18f5f463d8b2bc55ca4ade549c24ead20ab2746756f1822a6064b025dcd7aa6bf84e8cfa22604ab82d51109555c354af1112a4bf62c444624444564af27454b3a32c152c4a922b255c5dd4925419288ae2b79c20e962c3a4ab0b509d384d539c2de54d593bd5d))))
(br 136
(br 108
(br 174
(k 8 18 0x66c5c8bb8579832e4694624b699766d6f3acb7063ace19d694d7aee34a6bc5b9775bc5bcbbb4e1773ad9b0d315e58d6b30c1935fc27cbf2de75aa62de16eb895316f5b45b4b89722e254d8104d8d316e75aee1862e45dcaf0af26c4f8cd99127e5bab2798b88d51831aab385caee14316e758c369c4fc5ddbf11615e6956705ddbf2ce5c9522ee2bc9f96ec595339c2ee17a2755967458c2eecc84eb2a60cc0858d9d564325713225b86389f96e16e578a36fc2bc5dcb71772749b0e916ec9b2e1d209d2fc274a909b2bc5ac8b6fc26d9309d0c74fcb88d289d5dcb76240c92c66457162d6d0c4ad65b4c197150cff05a8c93fc3fd911710ff6456b17f35e6455319b33a6bcd2aee1ce0e7274d7aee15e5c4ff0738c762c6fd6f1feb5845aa6c480ff13e6949d5dc2756f674b885c8bf16659c95564e1)
(br 210
(k 7 12 0x5bac659d41332b696b3121720e96fcb3aaec081c2b597b60460cd385b9fe6156318b5b42c6c397f0d6ac6c08b5b0a5ecab9772dac8a9a17e1372bcb70e70c726e5782dc79972c78b59fe16eb78a611a09d5dcb396f16f295990a56145bc2ee5bac634cbd67426c15e61967063ace599c208f2e42e49f16b3fd4325559)
(k 8 16 0x18f0deb16bb94315359c54cb307f9d21663fd532da50cb38649131433fc59a962862a450d6f58d711530a95dd8517b312322624c29832c616669d776dc2ee5b4bd8b326c1e69f98f17e2ee9b96ec982542146989f11a5c93739c7f89b96e5d86982daf6874b7a274ce9025badeac8bb94d0ff54c73854c31c4e98639da958c5c432c4fab204eac654a9a5b85497759c4dcbb89d17a2e219956c4eaee59c39d4b0eb33aa995217aacb1219b2dc564e75ec17e2e454ca69d65485b966b68bb85b4b93cca983cc8f30c54cb693e2b62b6624a58c4aa6b896b2da7f9361e618e19d2dd6f5dc24d5307d11e2d45bc9d18e1166455330c2cc2142a49d166c595339cd309315307d22cb50b527c2c8ea9520eb13631c6585c966b88a92942d431cb31b46541f54d0a59532cc4d8da4e85f84589b2ee6185f89d16a2bd9d1d509b1acc70a9916598738c359c9538581)))
(br 105
(k 8 15 0x2fecc9530f50a92e41b5a95f42e4a994b152b8867d7d0a95dc2e5711771675b553624132368850e76145bd710970658c2b797a1ce63cbb976ac8798324798649891527aafe05490e7a8eb5bc2f454b1ea982fa5491e738798e72e411eb58ce96756c22c382b7b22a99861861866386197a08523ce70429ce59ab215b39cb185e8739522e4b78ab98ebb838423cf530c798be9ce58d6b02f4f50b939c558c31c2c78798ab0f521c5c8c30b33ac748e117ebf8438479e63326245e8559527a85496738461ce95bd532d58113f1992ce56430c2dcdf8b95056f0c1192b89e605a95e738639860b52dc31d673cc66c7397f18633a2fcbf9e6c5833acd9a530c3a8ac9890e966cb75bd770e71160738d79c29fb7e312bfb161c230c274458316c4860ab27a956df8df9e6b780b9624ab17f33aa0b166bd675ac1d65b4564c35bc674b68e95fc5bd6317f62c5bc332a0afe6bd7754d5d)
(k 8 12 0x52c638bfaa65bd6d2862dc1635f4cb1535c4a915309b0b7952a9b120b3afe5bd531ceb68b76040c356cb88abb122ee0beb0ecb87fac654aa617730c30e7f89f16f30c2ccbf54ce116f2dd812d43124e8b91892d431ca918918b3125fccc830d990f36256f6441893253f2de31260818e60b12ccb36b882de4e9ba2e4608b399613a0ff2756f3855906595215b274609921a52de5f8acb365b816e6497216e6386e84e992152d79fe5bd970a933233660ada1861971812bcc70952fcff0af62c30c65caf5bc69563385770b796d32c648325af064942bf854adec48624b793a58ce154d5d)))
(br 166
(k 7 11 0x4fcbb8e70a9062cf52a56b07a95261863c9d39cd30c79a62d66582e457b162966a8cb0e116926e5497e738694bf1762926385f9892da5a4a93fce50c91bd3546185b4a916d5fccb1490b49960feb5afe4fc23cb5b1e31e6182cc5cb1e739a60cb0a939cbf0459aa39c9f5ecf1)
(br 160
(k 7 12 0x9d0c5afe69aee3161aa62c578bf0cb0ab3d4c5afe6985ad7f31d6917f31e16e15d30c8f06983993a5b9932fd770384c4aee5f8ac8b68bf58cadb1e31e579ce32634e62da50b75756b0aea965a45b8ceac60a531c6184d98b2c65b8d60e109b5dcc71521c22c6c596e5b47d0b71892da5491e34a2e2c49427f9b205245e9366aada17e2cc116619526c85a53118f2a4cb023cc5ad6cf831a366ccab2bb830c8f156ad96363c63d7f34cf1)
(br 181
(br 114
(k 7 14 0x14915d624548152aea92708564e10285a5365890b79a5384c38d2b12a498e0ae9a62d22deac8a932d9d05799615e69b1e0509964d8574b498e2ba284bf3842ee658bd2a41db65ccd99f2ccd288f35e1a51bd8f15e69a925582cc5f8cb2a4316316548c5aba2ba9b97d2fce105a98918933e5c8d490e479a61892a4574d32bce7)
(k 8 15 0x615a4ae95655c574cb38431e4795d0c489923c23c9d18b2e4304c58ab9452925748f29d6f0950d52745a95e2de62c5795215b181514acade15e03795215ed7b12644305595bd5d0478af56416ab7a92429567a87096e2d22b22ae2bd7d187515811452a4ae9ce0c386084a91661cc75bc5b48f30c1526195e1161362a4c316e7f8578b732c0694ff2845991618128587384bf1453166044795d0a70af1c13124788b3d42ee539f23756f14517f62cb734c10a5b816ac7a8a186c582a440b522dcb934c1cc62c63cbda8a4dc8b0a90732dcb32fc1862dc29c11e5b97ec39167f81bd810abb725489baba1426e95e739b20d90549b273ada0c3ada45986152658bf8d931c15ab78870f529c22c9897e159159644bd23c2c4214890192a4b1e478b49812b2644525c15bcf50c795d644bd0564c78face93132cab0428beaee0fa30c565bf0c1172d4b1e479ce6985f8599ce2de2fcd35ecf1))
(k 8 14 0x3645dc4dc9f9b25f8ce9a61a6c7817a1975bc624284ce97e3f996728729820f51e2db87a8cb091384d2989316b79a6bb9560ce9c2b782d2ab837ade2bcd91693025ec17ace9e204a9ea3e470b3a33ac48dd5bcd363c3641a628cd90f508f364c10d32756f034cf91da4789f2ec13a0d3384d95bcc70b798f674b69a72f678aee618c785e89b0bf3842746e96e6c85f833ac19362eead98f2dec48a48c70bf364e1394ff070b1e1d61d63c49d0bf39460aee5b4182bb862d5d395891a75ec5dcc7aae2d21690ccaee789a531258c8f0c106c91ec08f155d8f34ce7)))))))
(br 160
(br 120
(br 182
(br 179
(k 8 15 0x61d6f27e1636957f1bd1eed889f04996b30cbf0bf514624d88c49b12fc3453f39c0c7294d903b99567ce71d604f98a2ccd91ce6186f45a986294bf6745dcb78b796a14a51c30c6245c9a6cfb7a3dc39c5acd34fc33a9f98727c156698c71eebf9ea17209331c4b8b590b3723f85c97ebf89f072b7258cc3ade658e785e59d0bd1a939c6cb62cf82fd0b1e616673a7e1e62cc24cd317730d7f05dc9f2f2cf8548d309730c85afe65b5639e1a56745f97f6e470cdab1213e2fd9305f8d36f465ade33a1723726cb7a1cac4b0e0b3364344549862fc364d3072a162a4cb069869b3a598729aa2e4658bf6e5450b186ab0e6184b98739c1d65a97e18730c30e618e76745fb7a372312478bf34c364d598727c5fc30cbf13e658f75a58f1892b210ed89690a551431c39cbf9961ca365b10d0b626996b0d31cac497217734c5d85d8d99a6738c73d51f)
(br 69
(k 8 15 0xcf8b5b660bb6ccb59fec38b58b58d36f43fc6f48f2f23155b0ad9ce5acb51731ce4f8b9996069c0273ac6c78b5a8e30e13e1a6394b1b1e2c65ac5a58f61dff0b18778c6986c793f1c5312b79a21132b4618619622e45e9a60c72945189f1762e25c8c317e189174bd365bd19317933a6245c913344728d91865aa160ef61c1767f9aa36435461cd927ca3861c30d737fd9f0d95bc36469b1e0b79b26382ecf51ce2f4bc8891b26a8c7889844986588bd2de2e4d36f41b231e619ce3942145e8d9354b545c61c66c799361964384db1e136b5811269a2e3ccb58cb67c3646382c48934d8b04c97639c5f8e53fd1f)
(br 201
(k 7 13 0x18e47c5dccb0cb5fc13ea98d563c63c56c2ecff3443aead9b331e6c8c784d9fe6a8c799631231e47d495ac47c156688d89b27f8cb52d870c4ab6312ae8deab29f8638639fe17a47c31c429fe39c6ab7a07255328a438b947ccb3945acf7)
(br 212
(k 8 17 0x1eae2873b1208534c3d4c7846a926a8a9030c8d14a355490892925a88505a9775a46195339c5dc5d8b31691745a9ea68b3a1a61fc4f87d19f17135abf868ade187344b8b1e3957932c2266a8c30c33442ba618c7187354790c717e2c53f0c31ea0fa588d534c6746a844b12de8688449a65c873852ce71ea68868a7e5a87f9ca3dc1863e91316665b821871a6658d5058ce71965496a3dcc501127a96a688738ab2e45d8c51a631e61c2e4688d56f45a97730c3456f50c16a7f863cb134c26c394bb19d1a15fcc7a8a5642ecae9ea6a8574b895934cb90d5314152394b932d1f)
(k 8 16 0x30e3125a8d30d30c385f946688364d32f5bd0c727c5a4a496a2d65cc63a7ece87599618735415ab99a60b934c729969886982e5890b939c574d90d11ca2f4c298f5a5bd18727c4fcb562c2b269a863dc136364bb09b1522c4568739ea698bb9532d661c2a4b932c30e4d8f51a663a3e17630e4fcd10a917228c39cb336461c61c5f8b93642ed3f1873449f13f09b61cc70d6b122a4688b934c1726c8bf0d931c3d4a98a31892e4d11590d50ad3fcc7172344e50ac95a3645e8b102f589174b934dbd1c919d2d25ad4927e1ea50c5993127ec486a85c98e7296a1720f2c38b495934c26c5ca3e262729961362e4ac8f53dc49)))))
(br 166
(k 8 15 0x354574d11a62ba3d5890d33125c8a28689eab485c8a93645fcc38adaf25cc5cd690899a6c785487ab1250d770c6949312688d50e71732e42e4f534c51439d8b5a5bf10b0e714a31c4f9792e45fccf98628a294b19762165f9b21632f28589897961cbb98f32c5f15b0a2ae2b595d076abac48a28ff0d11a67aad23062e261cbfa9232e5fc37ab1ae25dd890bb9ce172aeb0a37ab48bb8bfad2614f518716b1feb49b13425744c476b12615737ac0932e4519a613e30e7f97f30c3fc2e49f1a5294c71452fcd907a91328abf9790c55dcc78bca626587a8bf98f30e5c4b9a8a2d20de69a2605e4b92a5973120de69aee4c41a2b894aea8ea0c4b2eb184c4c4a2e4fd7308bae654c3d47fad258d8b1716141feb495b33ebc8ad83fd455a42fc7fac6c38bc96918b28a67d73062dbd5c4d28b8b3a2e6c68a4ad232d6363c61c4c4ef33e3fc9f862cdf9a665d8f5ac8b)
(br 162
(k 7 17 0x24c574cb0e72ec21447d5d18d5e4b49a211a6c86ad5d30c2d22b26888f9622b2c682a430cd1675792346f45c8de85dd1f22463ccb07996b2fe448cb08963dad5a4214b4b2a1d2c68c59731a51a2ceab25e4ad0c5ade23eb386aae215624d7f18b2ce5fd772e631ab5aba698c69792fe1a65e4bfb3a7785e42b59d2ba634d30b9b1a2b40e564cad5e42f2c3b3a65864c2fc9fb3aae9793650b)
(br 174
(br 137
(k 7 11 0x2926a98e27e5e85f8c3364658364c714934430ce716b0c33645acbd16339d8909f16b624cb2a439c674738ce9aa4f8f48f49ce58d890d51b20c33658916b2f5d30ce8e939c7a8498459866c96a1592ee4f82ad7f51cb5996628688bf9860ba2e66897f0c3364bf07f17f27c5f99627e59c5ad7f31d0b037abbad62eea3b3e18b51d3f0f55fc0f55acab32cd3)
(k 8 16 0x19d0c322cb38a48cb1ced483bc990ab34c5dc8d03c963674b998a0bd34c738cb19d3649d1a10c31a71a673b5223e5cc99312614b90768cfb3a6192217a32c364b926d5905fc9f42c31cd91592ac6a8ac9962ce564d30a1a3e59c59d832d22cec4963058c4eb3a628629aa2e6698cb564e70306cfb3aac9860c9989315591a10c49a5564ab34d770cb1a6a3833e7398a1566388f9365dd6b3d415b30c264bb354628e50619522c65d85d98a6c8312694bb2a46243c89d31405db2eb99a259827c4c9766c839426c9d624538b51932ccd50729522740d24e98a5f84d854b2e03cb26cc98a63a3e7f8eb))
(br 198
(k 8 15 0x32e5fcbb8bbb1e35e898a59feb4823e7faa6b8863d5305faa67fade18e23e32c628c31a698861d3162c315775ac0cead2624910e72951318f2d618a0d53151f1ce7fb5222618e1d289b525c8c786a9feca867c5ac7498933ac785eaf2352bfa2632cc308fb5217a35273a26bb8eb56c17ed58b4b1e3ae1dec7ae62f24c4e70c793a31e11a7f8c7a163b5736a433a2d6bcb5265ac609d5e415ac7ad214363d6b0c55dc31e569a616f34c50c31ea1af25bc65ca1813269b3ac4aee2e89f1ee5e8216c7af231ecb96f32c32c26cbb8ad98b1895e4b934c664698b59166285d8bb98b34d4347d59)
(k 8 17 0x2d659c2642ec618b335465b322163542d4cb0b316269b7a2ce5dc32d6b0d5565a502fcd93a41363ace934c62434c5f94b44c988ff2922cea98628d35ac18accab26a93a159314858196899aa698b59520c51966c87789135444cb595934c8d5a4189264262b383acd36f4e915b6940d2628d95a49d6b43a4ce8cea9207934c54b322d411339c8fab652434d596942d454898b5ab48564f51d66545a47a95944c2a65659d34a33ab4a622e4cb0d51590c31ce3ac4734c1862e4d324c12269a3e05ad49172559a60ef2de69986354f5044d675647a8b310b4c45c84da3e65b7a56844d5b2ee22e5dca39532ded88898a49131eed89775ac16a33a65a6232a674f55a409f5a47bb3aac8898eb16b11356c5aca38699ea62c75ad22d2ac8be15b44c54c9b16942c44d6b22c2a685b2615911332c32cad34d676f4bd02a4a98b92b2629ce1132b2858989596242b4b932ced))))))
(br 114
(br 133
(k 8 13 0xc72dc5cc6c8e62ec31c5695d31a688b79a62da574c6b220ad1566342956d5bccb0b69ce2da638c89a63641da5b57518f634cb1cd0d317a1426596f63450c3563faea56839c6bccb5d4ed06c8af39c284c70e934c2a4cb5341ced2863ade322698b79960e759cbb5b5632e42ba2bc568b939c3164e95d0af2b2559a62f216659d5d32c15e59c0de6c8af62c2aca1574c715318e05092a638e72e6c5a9a0ad32c32cd10ae88539d8b057ade0b336464caf62c5aca6af2156b398e1961963f8ef54c32c29ad890a3161b2b7b4a0a71564294d5a42bc73b265cada70857461cbb15d2bc2ed73163175142c58565732bd6f31c2a42dc479b22ba579ce27e2bc2e6578644af63cbb0b595e5cd5d0c797515a5785745695eb9ade698b68d7ade2846bc77857b1e2d2284574b35bd73056b1a153635931935b4a6af22da35a7083794a63d6732d45)
(br 139
(br 101
(k 7 11 0x51ca985b4a55dc54d952ba1363265bce10ae8a12e4ef06917909b284625672acaf5642bc6b5692da15a1935dd8d0b794a2e56d5646342fc54855adeb6aa65353109b2de056b1abcab214d5e5691790bc97ebf9772dead85a4e106995e6e8bf9756b5670a12ee2eeb396f5742fecf8c8ade33e645771791b347d971776345dd870ef1765bd8f0a516e2ad935b545)
(k 8 16 0xb784a9fe0e6508a515e2da5f8d118d17309d6345098e18eae85b4c72dce1058d732da689de2da2861ba549ce31c0c4ab25b5732b6574c72dcab065cbb97f2c6888ada3e6393632e15931d3111f26c39cb90c8a862a4af1de16e3542b2558b694d2dcd10d16245dc9b16d0fa5484c831d4b15b2fd6d1522dd1f08f88fadaad9592c6c7861d6d11f56cbf98f2c64988f856b2257817e46ada30e5b9b229a509fe5d8bc96f09516e24d5d0b99d2a683a54d63c5bc5aada11121c21c5f8ad2145d8a689d15654858d4d163173534a92da2ec5cd6f2e53105c8ad3bc5f855adeac8a182fd1115347d312b24d8b78c888898f5bd63199564af09b1522e45b95d0b69772ce52cb92ba738a69b20ad2a45d8b51915bcaf51458c15ab798d514515590c3b1609b61cd52a631c5fd455b4364b78b995e2fd5d384d3))
(br 143
(k 8 14 0xa28c714b31a708b317e13162c5149b16d3167095d34c1362da366c69c265865966438a693105c99629a56c5795d2de698b7869aba2de392d9996a2aee0bb2da638b78c4a625b4cb5acb70d31aa00e65dada54a8a528354bb05ba8a31a534ae96d0e654996126176c78a28a9adad98b395d2dac58a2aee699722a652c2d6a68b5ada2dc731772b61535dd4d0c7ad259d451452a6b69961b32dc54c5e55b18f5a4b392616ebb9a6709ce19734a548c4aba50c15ab682fd6b2d2a69c2073534ae9aa28c2d62fd6f16e16d575730aeae6518b594b26cc714d15d344136ad8ada9a1362e446abac4831ad2ab62d6174515695342ee73868ae6ae96e1b229a1362dcad16236454899724574b515b65429a6c88d6456d2ecff)
(br 127
(k 7 14 0x2ec6b42946a8d1634aeb120ae8f62e669c932ec4d8639461876345fcbba9a5bc6355916f2eeaeb4a31a32aaeab632e09d5bcc72ac0ad2ea5dac60bb58d4d2b6d984e95916f2ee56c344ab57456b125b85998d2ba2dd4305297e31c598a596218e558568d11625d85e4c70c9936294d91a21a22eca9644146bb8bf176156cf85fa8e2f2bf8559661562cd871cd6d)
(k 8 13 0x4d81a255b226982ad910ab1fc2acd339c12abb864cc73325bd912dc5b42ac6396e398509471831565b9961a6069aee318a38f634acd9832dc5dc47865a8eb686c84e8e734c1da4e9872dd8b0bf0c8ada6583f96f11e152739a6a983f8bf8bb30630e9f82c6c3b062bacdade5b98e7582da55810a2ed3f13f1cc64caf60c634b6ade5b98e2a60c72ad6d16e2a4bf0acb2652c54854aa631a2a56f0a38c6ade59cb194d2dda50a38578872ad6f1aa07f2ac2aca954d6d32c61cb785e9850ab2deb6a8e11e738738ab0ab2a4b79675ac5b45f8a90ab5bd5334d31)))))
(br 123
(k 7 10 0x1521ea5a82ee699ea1561a67a8b53545caba16e16e3ccbbaba2e47a86387aaa6b69b216e5dc2a55316d364e105f9c20bf956d98872eea982157713612e499a61aa3645583455b2ce34aac90a16d364698dd1a2ae96e2b65dc534d109b02dd7f0855dcb9694d30bf9772dd6d3cd45)
(br 117
(br 137
(k 8 15 0x29a33a364aeac61c21c2ae8639ba0c5aba5c9b29f862cbf63c5a58718759c2a45d45d5a50ba972b39b205c8d32dc628e16642dc13a5b9a6c5aba5b4352bf8bf05b55d3646596e16e16d66d5d34d450b686c8d28d35fc6e96ea2ad2a385f85c8b4869aba6383fa6e26e574574509725f85491e1992e49bb1e5baee28a374638658bb98e7093e1525a43155d15d364574e108f34c09d2dcd91c231e2fc5798a15e69b161b20c797e6c8b3996b68579a6a28708c5070aee2bd5d4dce7)
(k 8 14 0xbc99931254c6756313629a17a634a69a631a3b589196548294cb1dab6854c2d454ade6982b4e909d2c45498e31213a62cb79a60a954ccb2f452ca19bab48658659721722a4b784fca909d2dcc7624132cc8910891325a85a9d23325c859c4fcb762c6396f2a65e862cb7b2a27e5e9526985bcd31720dd5bcc350c2a431c5497ab6aba1775642eeceaba33ab19870ce93ab396f0a9b3a2a62ea5c97a17a13ace86547fb3a5b8b1ab6aeb122ee17a2b25b8a711e798c30bd14d2b26549d08119d1c13125b89308b30c9d5758b16f34a5345dcb39851775fcc5aba5c85bc8f0a92fd5334c574b7a862fe34a5c95b17761c2cea991e35a704ce8a92b661cff16317956d6f5b4d9))
(br 108
(br 174
(br 112
(k 8 15 0x5acc71a66bccf96f10b1a639d3f0c73fc1aae484fd9556c5a5713140a131c6ab92514f51b10699327a8b592a1835642556b1ea3fd8919f535910c5b627a425462c2eb8a28a5fc285710c556c2fc95355990d51522fe508ac96b3162fe7f92a16e5ac7fae233e5dd5b62411a2758929ac8b9a2fe5dc3559507fb12142cc8599aa4a95b52464c6b4d59932fc7146a9662de17e0fa354b362db1085ae2216c98ac96b2cd890b32dca184c8b89aa628d898959d6d0c30549b72dc30c3393e22e2c630d6b16b1a65b98ebf8ac8e767c4dcb19530b1ad62ce459aa0b3354b59a62d658cc72fc0c3274a3b1617e9b8b7062d7f2ce5dc5b93a63860d47354af05197732e26cc704198e5b8af028d6344cbf3fd9d)
(br 122
(k 7 14 0x2d65d8cb1e61fe08b20c4ba3e618638c327c5b45d5b10c498e1662d65d8ba13e2bccb03e9161d4509860f43cc2bccb1861e65093ace84f8f30991426184f9fee487fab66284f8c196f11f5ccb396b1366184d9662e65da8609f31c33a624baab206f2bc624baadeb59868585a8d501d57708b54d1f0d3ab25dd6f15959c132b7ad62cebf9861e6a3831caf24cd3)
(br 121
(k 7 13 0x10b0cb14330c146274579862f4d30c313e2f49b032caf13e1424ea3e62862c9bb3a5b8ca8c492a2dcb956404e986ac9a6316858bf8b7b1626c27469aee5b864d772fe16f42d8b2bd450a193e2d42da3a82bd6b2de4598627e2e2392cdade106bb9372dc1bcc509d31cff)
(k 8 14 0x19718a2de0fa50cb705bb2e468cb98a6186285ad632dc61ada22e0d32dd5905b9aa27e45cbb96b31d1305acbb9a65b90b5142e4136478af17e15b5bcbf96eb185fc2e56f58ca9b2a0b958d7719f16b2fc2551f0955bd590b596f42d4530c2c61725148b30c30c9b0578fa116514b50ca8fa5483e91a2e444c9d2dc16a69c5c96e34e694c4895564c51632e65bd433fce90b305992a2bcc509d1726982759d2dc62c62da342c2e4b68b721632a5b45a8cfb222bcd351431427e5997211e2bcd316e16ea2ac60bbad66984998a17216a62862b125b4858b596734c62cb396e57851c5ad3742c5156d0b5314bb8b72fd13069aee2fc314af1a72ea1726994547c2a662ada172a1859c6f2ee47ca904b94547c9b88f93a2bcb730c58cb597708f97730c30c4b85c95ecb95216eb68b18448bb94e5b854ada5d9431131752ecc53fce7))))
(br 162
(br 166
(k 7 14 0x2d20e709f30d692f21cec8839c6ead23e4b596e234658b4936cb82a579179097152e494b65c5a5a534c5cc255690ff5c42a4b7384061d9d2a4d28f935ac5ad65c45c5911535e430e5f8af5cd0b0a511f11f1fe30e5dd9d644a90b317617e34c5d87396654b7e1722b65ccb19772d65496e05b9c252b5a0e76fcbc8b73456d)
(br 110
(k 7 14 0x1d213224cd30d35c40bb18e548cb65c61aea1a65c48d1362ea2bc6182a59d1d259cb585d9633326dc5d5930d15bd590b79022a43fc8d5a45d59165c2a4cbae25b8528ba97634cb785b8bb27c5ccc71692e216f2957530c5fa162ce193704990d10bf15e58cc79521ce5d88598f2c62ecb70b708d3447a4c7952c9b3a18b17663cb1952295751935c56d)
(br 182
(k 7 15 0xd111a14a234166738d699d2dc32c5b8bb17e1e6b891a2c82e4f32043cc739a205296a7385b9e65490a1691792a5c10e70d33d414e708bf2c62cc1663162ecbf5a4e72a427e7394ace879ae22e865816652b3a2e85987f9021c2468658fae09ad08d3449909b1720bb674b88738fa0bac9b820cb1ea4091a6a8c78a58f315216e3265c85d8f32a45d70416a73b5a34575)
(k 8 15 0x1b51d216e3b665cd3069ace5ac4d83b869cf95fc5196ed2832ca59a510acc8a938432c31c659c21aa24c619a60c317e17eb3b1664c64d7342c25c5ac852ee08542cd28858e6385b70e09021ce384d6b323e5931525bad20d3b4a38599152c882dcbbb4a26c708598134509023e4b71a52fc851c1163694970699661c257a96acb3a12e2de6983cc63b165bd0b1691f264ca58a12a575034cf307095229657857a166585498604dafe7c96e2fc2167c97616e226699a229630c2a4cb0d31f25d87095e2fc1135fccb10b3cc6896eb48708d30950952ecc317e2dd596748d))))
(br 186
(br 184
(k 5 9 0xa18a18cb93631462cb7534152b4b2a44c374374ff2de2e5631670e758cbd)
(k 8 15 0x354f517a44c7f8ac8c717710a58c3145b9fe4eb4a1fe2263d47f95364d6d0c70c71ce375590c31ea9b96d0b73fcbb0cb0a53d42bd1305aada7fa96316296a6854cc53fc2d62163cc4fb267a8c49fe1fe5b9675b4216a9b2a0b698a34cf50a699d314548b709b5b4ff5dc18eb5873a9689b0e04f98a65814a8b98a2ee4f84fcc996729461d6f42cc71a613e0f327c2249d0e618e5bdbd0d532d590b758caf1592da3d4c39721763262ec2eca131429451862ada2746e8b78973ccb73fc17a7386995e15239cb71761aa6582ce8589b294498bd1632dcc716d0e7314374b73fd1314c59c5e8ff0c32c63fca909d3e4314688ac97a14a14a44cbd2b2ea8b18ea9fe548f97245a4374b6aa61f217ee08858c53741e639dc15b55905dab25eb262fe2bc7f85785d9fe4f8ac97aa5852885ada3cc7f86b450cdd58c375591675b4c35bc69))
(br 166
(k 7 13 0x3222d6645772e232231c2dcff18b0d598f3a5912e41467f85b8e72e452ae2b18c58f30e4b0e7fada18e5acb89771871aa62c7fada7083147098e2dc31cc317263c31e6aac62daa98a98f51c2bb85c9bd054ad62e25b9c21863856d09f19d3e46d4953d58b1870b68bb16d30ca922465c6cd7f31e61c61d7727c314f51712e40fa2f25c96e26c5d868adade8e13fd69)
(br 182
(k 8 15 0x27c598a91b4d68468b561439cbd05d9ed0b5176549fe2262ec810b19fe22640b1637a638708b198f3fc2d4c284f9a27ab122e834454854b1e58cff44411a6f43cc8115427d490a71763146d0a49c25a8bd3542dc7983551339c18e4f8639aa7a8354b515231ce105d0ff344549722f4851110f30f361cad8e15bc292658e714934c5fd630f308538440b3a0daad856dc161c3d42d2565b31b4adb0a1c3385710899ce30cbd3543845289913e3cc2c6bf8b5a3e5bc7d17a63823433aac94b1d4af16f19d56c8b11f079b26ad8738c998ea5b0e1162b252caf0bb39c3143e98e2fdbf045ab62b6c38234af564b70c516e28d633fda5)
(k 7 12 0x3549117215b2ce7a85ad872967f91a051d4b3d5671bd11367d5b0a5b3abb93a0b397773d9d08d09b2f5bd5642b67a8ad889ace1eab593a16b13a294ff09f2967aaee3825ac17630c659ea4687c89d5dc18646aceac8a585ad973fc6744c9ea12e18e5d8ce8c564c88ab21feb79bacc832a7f82a4ff2742263a49d09d3fc6aab20b506398b25ca593a2e83149d354f56745e8639130a913a7f8f537569))))))
(br 162
(br 143
(k 8 14 0x2d2c597f1675d4ae8c32de0951a213a344970952d4c363c2d45c82e55d16a428ac8d130c2b255976bb8565171262b22f25fd5352c31aacade2a659c1bc54c9363ca938405489d30d8f5bcbb8578688b55dc852dc2e4ac85c8b789715261b1e1a52bc2755d2de0b512a2de54986c796e0c695212a5dd6f63cac84b95d08f2a49354ce915d068af25a4b68a956c15a5b57f1526742a5a72ba2da2b2d2b16b38d095915d19d5645bb4a2a5770bcb4e2ba66cb72ee0c892ad38569a2ac8d0adab79e615a31ebc95d2b629656d6d15b56432ea995b17530e15a15a5cb4a3224b8bb152b3b660960962ba2a4b924d7314b14b2d40951754b14b2acb90b91025d95d05d102244172499c2548709732dd8b05499d2041025d9a530ec782acbb5642b25caba2dd7703e9521161e4368b3b4a56817cb91525a8cf9672e65dd5d16725c2a49d30ce7)
(br 122
(k 6 11 0x6b4b68dd1720cead26446757921416a2b485172b6b4a0c337451cd11724b8bf8cf9ce16933ea3956a585342cece96d2d4214ad1ba858688b915aac9763366445fd672e62de2dea38dfafe3562e4cc97f2d2b3b165dd5d)
(k 8 15 0x1562de858c33a4574b79c23bc0b493a748d12bade8dd1632ce5fcbb96b38416f2ee574e92dc52cb7a8e1765756b5cc2ba674e106755d2a4e96441770e92dd5d15d5ac45d4b674b52bc1d23bc850dd0ab0a695274874b3a5b4893222d4354ef0b196b2a45ad6f3841527096d0baade6eace57b1e1722c41bc3f8af0af2a41a2ce94d2ba2f21a22a5675b4850bf15e2342a4ab1b416e5495a1792d6b78b396b16e5793a7087085e4ef52c4b8bb2de1c2ae85343e90a2d4ce9f26a84285bce10ab2bd673742bcf332c0af09d3a42d25796a384534b9215a516732216a2e48f2a411cbb0ca8b90d115d2d25a85c9c2428bb15d2ce5aca90ceace5dd912bdbf0ca8b912e1725494b23c1916956319559c215591912ec5b4aca96578b896b2e65dd5d67c5b4bc85495d296cb98731e778b885c96962cb69674fce7)))
(br 174
(br 84
(k 6 8 0xf31de18e0b73a4b958c2e45782dcaf2fe4994705796331d6b38416e70870ace31432cdd0a39ce3223a4af0ab3745cce162d13)
(br 72
(k 7 13 0x5e98618a54ce7073986688628254c32ee799aa0b52bc10aaca3e2b2799112e43544e8c895e6e85cd1f10b34e216ccace0ab42d6f02ce5c9563cd1f5dc3162ce7999b2d439d7718954c54c54cab2e5111670af1a962c31c2acaf59d7f17717767c8f0c71729f8bb99f08b62cd4adeb585a8af2d217a6a9491a92e5473d4778ce8ce8b3857986b598e1ea5256f0e754c2fcd513f17e2bcb785993a5b8b797f2ce5ac5b8af2ace1)
(k 8 13 0xb90e70739866284a9722d2748dd56467c15e5fcd53a42e599057b166ea2616b31c31c7496e0de5996731633237e59c5bb1657873a7e292b79c21021125e82ac4a8f214e409aa0b31e4b48991d4628638b33841d44a9721853165cd3f18b186b78738b7aa68f91630a6742d6d885fc793545cb522de62cc2ad2316c482d67047916b224d50d52645acc51c21865cb32b39ea04994716e57831c859265ad73292708b68ef0d53a45c85f8b7384c31491670479aa62d9f39c15ec58c5a8e5ac33ac58b75fce944c2920f2205995acc486256b224332b597219d1e45bcbb8af664990c5ad2116a485dd991e42de59c55b324c8664ab2e5113d4b5)))
(k 8 16 0x7a8bb0b9332b38638619aa15a5b4b958c0e747d6752c47d530f90f52b42d67a97a35ab18b1b1a1673d56d5bc0f9634a697237431ca98b38b72e56d05c96f22c3cc7797a29a1d2b196e0b958cf90e759d3108f16b2ce7485797a14d39c5e9f218e6ea265487a8988b90851761767ab3a226a685e8c318b3d45c912316a5ba61721ba898f513f31e4b8c5b0a1ce42cc796b2ee29ac59763162bd4b0e09aa62ca6985695bd1591ce15e7a9960f56141bd3d58530d6f11f02dc8547db708f92a5bda50af15947cbfa9611311f1f2c59772154d3843d42a62dcad6345e8558739aa0f5674b598d62cbb0ab0f32ee54cc70bd3545d8688bb2e56d16b31228e63d6d3165dcca8988e16356f0af11f65ca397f0af5dcb7a965a873839cb958c32c47c9f9ce3bc54c10ea9b1a74a623160b523ce744c2aca996f0b731c63c63d530c7ac6b5831d632dd8d1770e72e62ee8fb161562fd53534e12a569))))))))
(br 152
(br 114
(br 166
(br 101
(k 7 13 0x63d590cd5ac5ac5ad171632dc5ada70b761cd508b8b769c9d11731c69cab18d1de2eec8855c5ad8d6cd790b95b4c4aa6187204c68498a50b6aa6738b72e454c9d1532aca90bd97531ab583c8c79872a4448a98bcaee5cadaa282ad7f31e39cf1)
(k 8 14 0x2ac2e65658d16d61c5ecb6b4a7f854aa65143fcc4852a2e2c45585b8529fe2da2dce115929255aee1773c56b0e11e261c5594b54cc70bbb16514a396b05b97e8b85f8b354c31c578bf2accd02da7f94a1775ccc396e16e5898e0693fcab1ce14a1772951711a2c4558e72fcbb0c70c72cc5ec093565a53843c4d293634a3c4bd9665f826c2bd7b3fc739760e62e65d9872dc2bc384e72acd50b1a3e1572e45ec638b916d514b1046afe18eb996e08947c6857315e6aa2e0b6a2e5797f2ac2eec595906aaaeba862caf17eb98334ab1722b2524d50d528a2e4b15b45ecb751c5d45146a854b522ae668a28d52bc3545c9f28b862c2e57528a5785ccf11fc4448f2ac5bad61aa2c610e24caf16e5c8ab05b9522b45c91e1632e51f39c47c2feb196d24cbb96b0871ce10a334549622ad1154cd3))
(br 172
(br 182
(k 8 17 0x1feb798933e0ff35473b262de0cd9532142dcd32fc5d95a1e22962965295615aa9996166294c70448912acd515311a39c5b8d53045ccb96642ae1fe888cb54c0ff6746ccbf6457705c9a632ce7069adecd98f63417ea39531fe2dc2dca30b79fe51c354e72bc10a408b90f12a6658ce9aa3358f063d5332c0d2658659125e85585eaa666826cbd15e2ec5b8ad156654d50e72e432cc121c51cbb9530d53fcb7866b1e59ad2063b265bd890cd354bb94b0b716f34c66b36ba863807391a559aa5f9221ce156bb9961ce1020812fcab3843c42ad771ce658698559965b8449aa31cad0c708f1aa2ad4722e22e2dc558d55dccd1772e5a5)
(k 8 16 0x2a688817658c8d6bca588b8ad1a716eb9856aee5e5a517a1532963c4cb274354cd06cd3f37e63d8b3321dea9ad2ce85085b8d32961566395a2e65acb18c78d298f184ad2f26a834c4d9e252cbd0558ff3545b93a15645c31cb7335bd1631965ec31cb71de76828e65cb71de34ce09aa10a31c3547f8c72ec2e65b8d35bc6747fa965e8638cb08bade698b72b434c8b822ece9a6bb863cd52de66c695772dccd5d42b4668384c714a14b2a6638bb2ac5bcb70a115a5f8a998222e2a6558bb96e66a2218e22e54cd311217b31c224559a68897a1c215334d1755c3358f05097e2a627e6995a2f4609ce0bf2dea989305bcd35dc77a2e2dc54cab32d8d))
(br 163
(br 182
(k 8 14 0x5a45a4d516932c32c32d692a45c86598217219b5bc658cd97eb483c4d51855bd491a50589a62d26a869b36b78f1179196a5c02458214214cb33a07f32c39c4697e888c10659aa44b3219b0e1664bf0d5695490d32e41ce5585e8bf2cc5bc5f85f94b152889a60f263c73996b4b7e0579aa738578dc9112cc5c9a60fe156b78a595e644c799619969415673ad25face055a2232c2a6ce952bc83c4ab0ab5bc32c3225ea22a98bb85faa6514e10b79a6514b10cb17e29c598ab15e6aad210a354b9065aa62c4788559aaa499a1521521826a8b90cb515690cd9775a41e4cb5bcb7)
(k 7 10 0xb381526995e33a668e70a98e7674d6996b48b58a98b787faf619677b7a2a635438a6ab32ce8355b5196d6ad22de54cd287885596f3345bd530b7aa6ce8a9b5ab49a6c285b9431de35a3547785696e65859c56b4a15ea5866d9d5bcd304d8ef35469862cd32a43bcd09435bcbd0b91573e4745491561116b56905ecd35e4b133575))
(br 169
(k 8 15 0x638cb6242a4b78cd34c77863c31d9726c77845c4399a32e8f865c875bcd31891de22219a19a888789265e9a61a6738335b91116b45e4ee95a32ec49c20bf444c7956c687787896f34c3845acd3196c68b798d625955a405accb2b432d9d384778b589334d790d313a1c235acb95a3346cccb5a5450ad19a1c25185185fd4b1262fc9b31c39c1fe2ce3996f2fce1093296638cd2cc59cdf88f8b39261265f97f6cc2fe2cc43a962fcb78cd15217a33454b22888dfad669888888afe5bcc79561365a455855b221772ad6f1572ee294bf96f2d6ca87399516f2ad8f32d6d)
(k 8 20 0x322a29b334c514e716e0e11915b4cb16d0ab684d3286b380cb714cc85e8cd6e56d5a5490d69fe1ce32c63adaa588baae1735e4b6834c1e2bd8d8b2617b6c56f2f42f569332c281fe5d96f1525eaea08d18e32d7b16e3bc7081972ad855bcba9a609d665896743bc31d893b4664698a29962e66a85d8ff0bb3545582acc49aa32dbf1c90d5156c4b26c382cd8731c5bada069b2e3bcbdb0a5b4ba99aa48c7854854a8a28a5d9ce28a5bac60b31763122dcc70cd34cb6a9258d3f0ef0b1ada5a4ba94934d430e71a632d575ac32c3fca4ad259cb182de658ed1853343b59533a018ec9b12d8b0eb6a9209b16e384b698e58d3f5ad83)))))
(br 120
(br 166
(k 8 16 0x9334dd51b331a66861d8904097e69aee1895dc645a55fc5dd8107395234d731852923ac738ab8669de2eebe8548cd30a524beafe1aa51c498499865f9a63dc5cccb8bc94951c8b0ad0d2a926a8b90d3324524524c910a32ccd14915a314528992f21a664b5a1a654b0eb68ab86cd571873357931e302bf8bfafa2ae604c6aeea987b85f9a66f5590748cd614335b91857a41d2c098d19ad69490e90bcb5a2e48b0ad0ef335496f4292bd8a4b0e32c3358d274524e0854cd517230cbf08531a26c549de0855cc5f4cb1ea5257f34d6b0d51d62846157d01726399614aa4a1630c2926a8be9a68b8629ce19239ca92fc61c73873b3e4786a8cd2fac78618629ce31213a5f9aa324564648b9149294cd0bfb0a63d7d3bd63)
(br 172
(br 198
(k 7 15 0x1bd182628738930ad15359cbd93269838a4598a2ae5bcd396b2ee2ee2facb96f2d6a9869ccbaa6b39a61827545c99a19a2749f2f6060a96b69632f63bc54cd332cbd060b1218a274469d20c484db4ea9a3e1ee6455734c116b68c4ace65b320bf034d776cd1f21609119a31c5989b0d31d262a3ecb8ff0e72ae778658cd1d23dd8f54d85)
(br 182
(k 7 13 0xc49a66746083129f8c15bc6759f0cf99d5bd492f629232c7398f2e6c9b7a14b67cb49571cf0d56f593060ad264ccd61455c1a65699d14a32a6a8ce99aa4b4a1a60558c994e27c5924427c428f7264d514a07390a699723141ce5687910a3541b4d28852647b4b932c1323681264f873916df8dcace64c8530599)
(k 8 14 0x34a132274d29967685e86648d3542e65a4ad7542a65a4d50b19166993a06993ab4b4ace855c54d1f31eb485a4d32b46a8a98ef13f19685b3a6682355309d1694fcd506189f30451ccb2922a68f99a1892cec996b2e652c27ec4ad215362465ac622e18e7488f9aa3057b2f41533351f18f2f25acb193623e1a6a4af614223ea98bd3145242e4e72e68595a16b30463cdc9730c15ad0b0b19ce2ce65b121132d6659895ec3359d3b5bd1e12c62f60a13542e6659820d532c56b3a859431c531432c32cb96246943c8c48ab33a4c8264ad254264ce989274628a19892e43bcb798269b3216f54ca483145bd0b2b4c48d564c5cc2a6c299632e624e717a608355470d3525a70c79cea1b7a1ce1821826658f6242c65e85e9aa2b42f4cd6743bd435a57d)))
(br 169
(br 162
(k 7 14 0x2fa3341025f46195a2f24689905bd495f4b49aa2e42e58d0439aa30c47cab334d30d698231c1825257d1495e4d50638cb5a4cd055855afab79a68586b4be98f5a4bc8e88910698cd17f32c810cd63cad14a3a25aa9214933a2924096b3344c8a51492d4608b96e56d05b4e72d665826c6908f9264c9470995ac2b48134ca9)
(br 182
(k 8 14 0x2e464b22332be98904d8b31963261eebeb3acc87b9560b596abe8b358c26c619820b55248b3547585a9bd08b35463c47d992ac1526297e0691852e45498a6085f9861b32ce58cbba3e1525f88b17d3bccb39c1de1496f4ceadebe85fdbd1aa59d1f19728e37a51d6f22c2d25bcc697a55c182215b960426c598c947dbf34c17d19d6b5690f22c66f469a924088f8d6ad235ac08644d31825e8224d3524c901911fcd32f48530a354292648bd09f17a2ac6490a1566ab6216916958c8111219758d49674324c16e4cd)
(k 8 15 0x1d209d3559d0ccb1211f22cd31bd42cad06256b302658b52f4196859da18634ccd0cb9a607799621616ac49aa34d991bd61d6b19d19d5ad815f45dc372cc9875ad951b90d520413a608c51d20cb274d508f99a468d888f98f32c2749f2f434cad09d625ad1b11821a64e86099a3542d663c6497ac48324d331256b7a30e18e1de658d35acd986a9fe09b42d8f18f10b1a6b599ace822c348ad39c2c622ce76246246456b1ee698b5885b1e6583bd6b11266b1a15237a2c65dcc4a3e698c498a0c294935430a658b52f4bf1ce3164f96f42c1d76cce08e9ad6c398933a18e32c69b7e0b535466b1e186b78698e765cef5f569)))
(br 163
(k 8 17 0xd519a1b9664cb17d089afa5685599a69ad60cb1922f4668859996e5bd0e909d19a2b460bdad680953d4569a66a86a97e3ac668d58eb2f444cbb9960a4a26698f72ac42cc08f51772f4c10d537a2ce65ca1b5634ce75f5690c91a6664355490609aa35a698cb5a434c34c15ab5996cc8302d88f72ac2acad0b5354324c15a57d17309317b2f42f54934c5a4e71961aab591637a6647581b9645812d25e8b785fafe5accb34c63cd50b319f2e45a4c519663c5f9ceb3834c608214c13246c4b92f42f5570d68815a4cb0a71665dc34cab15a27c6aa9266ada2ce06ab52b3afa5e4b68658a90a935a6e56d0d50d534c32cc15f4204cd5a545)
(k 8 15 0x7798f169058d692f26a83551f16739cd35f5450d51a63320d55b58717d34d7717d60c6156352430c738d331aab8c6873ada0e97041d258c990e75a465b5a2da16934d7d2a54506756918ea2a7e0b518632d691871a6ca8654d68ce9a6b495a055ad2698778cb6b4cd0ad60404eb12658c96f4668d505faee61c778bb8bbad2b78a29bd5fcd307395a1892d44e88589d2863bc813541aa624ad34d995f461c324d88658d36f4ccb2a1bf6f42d59d2fa2f6568324d527434ccd5a4654235bd62431c69cbd8b53546bccc8cc89d3b4c39962fa698cd5fd850cb1aa34c372cd99a1a66042b45fcd5089625995f40ab5ecd50469ce5a86a9862fa698c90c90d545c798c33342ac61996c3adaa486445a8cb5b4196b68d3654b498d55d6b)))))
(br 123
(k 7 12 0xa92ee05a4813357756402e4d3564f313f0ab534b75d45dd453540b8a8a604b49260f524d7d081334514b48cd2acd30be8ab19224cd35b55306282a4ab31c2ccac859a8a19d21c55ad26682accd2fc2a4559a6a98a29592dce1)
(br 117
(br 162
(k 5 8 0xe719b2bc2dc2849f33434c3566cd7f31eb696f32d47)
(br 180
(k 8 14 0x60c4f8c314b5f4b78ff16731e1a6cb8774be8d365d850324bd65cc58b78a9615890b88a93846d58909f0cd63d976342ae2a4bf0c1192b798f06746097ec783058f27c31e43ade66adaa9a2206997a32c70895634c284456731ebe89f85eaa627c798b798663ccd0ef37e3fc54daf0cd65c39d3f0cd63c2f45bade60ab232e0c931e5fada0b53245e9fe066d952a4588c517a16254cc198f33460adab78c29720b52e460afa1b1182be8d697d6943859d17d5d45f59527547)
(k 8 12 0xc4ace58c9f85ca862a6ab85bd53069aa6ab8a98ff306a5ada15364c54d6f17652d5905cb722da2a6c2ab22b23cc61854aa6b88acafa2c62f2a98a92b2a699ac682e2ab9e639c7f830d5960c19b565a70b11ad32427ccd1cec58ff16d16d1922dd9b5bd471475f4186638a38f317130e4f8c33347f83f9871524ea9aba863426c2fccd152b68beb120c32dab797f34d530d32a61fe0ff13e5bcc154d6d52ca48638ff0a990e1526185b55327c58cb733454cab93aa68ba8be89d59ca994d1791922a42a462cb88bd2f2669723fd6d51d81)))
(br 102
(br 119
(br 133
(k 8 12 0x2d2a18a1b0e4fc5d461cc78b951463d695f45a432d450a2b1ec3ae22ea18227e112b7b3a578cb17563d59065ad209b5a4bf0354ceafab48674d55b42e2b48b4afa62d75171514af51c159634bf04e97eb48284bf6041eaa2813e5f97a63d690a517ec0b0e17d2b24e84b87f0e6608b484fb66c38b7851b1e5fd6332d531591122e21522e42e5632bc29553604366c3830e5cb026356b0c897d67cc38a3af631abf95e30eba816e5cb0e30254ac6658ba8c69812eac38634c0b0eb19593d54d)
(k 8 13 0xc089b54c30e5bac63362fca295e0b9302a6827d4d5f4a482c56b2d21f22c45ac5796eb1a8a14d3e5570b1ae25acab9595bcbb14729a17e0d52fcaf03554d28a4db0eb58b5ab216b3544faae0e628c4384b84fb0e4daa6658ab96f0b486b4f531ea28a6a92b186aaaec38be850a8a5f8b1aa6564c309b28e13a25c196a28b5ad2589021455acc686594915e6a95923452422451caf2c42d233e58ad65bccb21c112a482d54926c55caf153604c917d2b2618b686154719730a196b599d54c51ca9afab48cbab2153172b5b1a2fa13a21d4709d565752f4d3))
(br 112
(k 8 13 0x444192dcaa62ce0d354d776b433aa9b1e2a6c18524d351c6755906ad531532045aca92966598f0810a32a4ac94b444081675531565651f18713e20c61cab15330e2acb598e08b61c5797e1566ac22c2a4bf112c3855844ad6579860b71864e88117721c2bc449aa2a65dcab34d495f43e41867cad65e4b495913f08f87f0a92bd6b534a59565bc5bc558ac8568ab152889a627c22c698b8ad66b4bf0f90f91fc61cab07f2a42ac4597e27ccb54c2f2548ab854aa6b48b18af27eac98ec687c85485ba3ebc8408a9a3eb482bc538bf42c558b75cc16b2a4a104d95219d54d6947cc31872c62bcb5815e33ab7ad62d6bea2e1565ac5388754c5c4b596e698bb8ce8d354cb597ea485c5690ce97d54cb59695245498e0816b4a482246129458cf91522c65b45c56917d54c35ab4b3a2f2a68f21492bc75d790bc97ed785f5495bc2fd7f0af63d6b32d45)
(br 118
(k 7 12 0x2c63922223c865982b896d0b197b2c45356d14d14d10a274c73245b4a4aa61360b6afa54c9b17d2dd491e416362d4d2ee51ca98444c70b6a8e534a9996b88b697a5cb0211231ca98b91530cb93e23c5f9821965c93f07917263b0a11630442d9f17d63cb793f5c55905dcb5adaa497d29a0bf8c132cb95c545)
(k 8 15 0xb189d15e7cafa524286be84f93631c31d85044a1665ad231e11731c5649f186bd8ac93f15919657a16ba85bd531591535a4be9aa30a0af5d4c6ad65f4a68bf96f11f5a55314d1812d2a9aee5585a4d515904396f2ac6aad2a385a5475142ad4d07f2fea9a16055ad6514af15347c222224be8c954cb591e619a6063a165f8859690c113a21630ab2578b8862d6b5342ac5f4b95b41928f85497ea98182a388f5f45aca39592ac5c8675473542f430d850df97d65cbba3ea985f54711118b1928faa623e4fd595b56902bd4b16b5358b0a1ab252d7d05c8a944447d7d04497a2fd592fea9b1a2b22d252cac8bfa922928fafa0bd2fc478bba3ec589f851cac957136524812fc1026595e23cd55d4d30699961af2eeb59870d55a4af0a916d54d1f514f3))))
(br 162
(br 166
(k 6 11 0x1ceb88b89de5d4488991715e41813bc2d65486056b214e72e65c9f210a7a861cbb9ce5cc5acc095e2ee302a9a3e7485dcb18beaa68f8af17e5ac152858e70855b5a50e752ce1)
(k 8 16 0x1a52ea59c549812de5696d05c4e10ad39d630af0b7ae20e75b4a93856745c3a4c696d0ad45cb70c096f69c2c62de6a9de2ce23e5256f054a3eb19c28b85a4e13025bc7caeebe86081672b5c12fed397b3a4382ca97d31a5b4b516d2fa5c8b38c08f52c6be874a92548c0b920e11522f2568e95242925a45f5c1384524e96745f4f55bc0ee5a4f509d182778a49d21eab3976b58cb97d2fe18e1d23d49362c32ec597d2ce7383a51f25c5a447cbf9265b447c7a99d5f4a90cb97d34e5dd1f1de366bfb020ef6056b0cea920cea3e6c4e11963e57d17d10e30cf55bd531a50b11f2c0866567099604bc9692b435a1ad3546091a32a548469c216e56ad22f22dec0aa6ce8708569ea1ea4b8304f31de3d5810af52c384578ef1ce54afa30227e2cecf8a939c2145a56f152708ef5b547))
(br 180
(br 84
(k 7 16 0x16b524a580ab3d48d2d45eaa62a6a3863aea1955aca993a35e1752bc8faee17732c36eb59c2bf87a85dd6b3856f17752cb181c2ceb2e62411f30ce15bc0da708bd2fc5bcef54c37e578d7aee5bd4317717e26c7785d4f31de384738ad2bd475f40186ddae2cb8bf167625112d63bc6a421d115bc5bc47c77b12beaa62225ad430e117716f54d1152d8d15315339ca381728f9ce51d7d1533bc51cbe8a397231c6355318909b444ab3856d)
(k 8 15 0x624065b326ab3aac87994b1595ac665470ce94b625536145246155928e1dea98b5874a8e1aaac9531c2ceb2a17651cc2879a96176b59536b45ac2d642cbbb3237ec28bd564a5865c7494b2deac82c5815ac3a47096f17a88aa6c685ac29d9b5241c25bd492b27a94b0c59c210e38461ade2fd530bb94b16f2bce151c50cbf8a3b0252cf316f30277afa3022aeb58372b5a92b78a4aee19747c274ef0e121410ec686243858d17a888c930d6f0ef5b55302b4ce96d2bc899775bc1562e4a98d51deb68bd2154703856b2ee3d56f070870b3ab78ef1cea3943043ade2de7785dc61ade39c6154d7d03559d2da5c43d57d524bb0ce97d54cbb8bea8ea596a16b634bb8bd9432ae4b8ba8798ef5b54730216d47c1851bc7496d47c172cb9ce3bc9704458d47cb68ef605530975f416ec68c3054cab634619ea186be96d1deb784fd6b2ee5f4ab9760e90b939c778872dea99471e65f439d7752cc1))
(k 8 14 0x2e4a495313a2e25e8a994b6343d47787797151c5c54b5f45f4558b91deb685c439c7783e85bd7d2f4f509d3a56b5243bd4319d16f2f42dd6d07aafa39d6751c51c2ce5f4af3cc73a960f92e43d45b85baf632cc70bf9923147aafa2d63bda707c99f2fa5797f23e55a9a3025b4be83bd7d077afa1de63b021aa5d8778f50f54456f5245dd6328616f1aa8b9470d539d5714752cb55d43cc3a439d7d2b45e85f54717f1cea98ef5b4054b7ea994b3cc54ce70e75dc55c33e73a9609339cb7aa630255ca194b3a477ae21992e45e8c7085a7e58cb392e5f4b788f8b79d223e7984b9ce3bd5309f9ce5f439c779725d82ac73a3e5bc5bd771e6a5ab2c6842c2f4e72deac82f4c09161deb78b71ad2dab3a8e50c1ea564b7a8ebe823e73ab25dc59cbe8ef51d4b5d4c1))))))))
(br 162
(br 143
(br 166
(br 105
(br 172
(k 7 14 0x5c8cf8ee5d86899a2c64b98623430cab08d2c65b8619aac785d85d4bb2bc1d48502359f2ecae8cf9a261823c810e1344cd1a519a0688af204cd2ac344c33cc2146695d15d2bc694d115d254b75dc8b85c95b0b9010a2f9a25c417d5d2e45db3eb984a867cbb2bab99860c897d2542dcd163d6305c92a15645c5f4b30b92559f5dce7)
(br 180
(k 7 12 0x1d72ad5322e1975f4e70b15dc2ee61cbfafa618a58f31631ce2ad17186d086accd8559633366ac6958b2bd7702bdd75dd972dc1520a962c5d9ce3165bae62e232e5d9a51c2186d68b10c32dc186392c8952186d28644b92ece758c31673ca909525c2accd54c0ab334f75dd8f)
(k 8 14 0x33669c3344d8549862ed8f56c66c6ad8f5fc56d4b0e75cc2dc2dd5b0d10791cab68ad8e12a4cd5dc30c1c23698b2a4102c799a0d5724c6afa31665d4b54c3dc24da717f1525dc724548e765d7d342ae8618bcb66366bf8d9b3e3662dd770a98a997d18b63dc12a454cd15d45dd730c332e34ea985baeeae87082c4f31ce0de24ce116e549ad5b58105dccf96339c724f33025c8890b93027082cc689ce2a65dcbf9e62ee604bc8a9a96708dd0b718131e4a9d23c82ac9b0c79d21d25b98618632232ce716e5c8f308d3745dc24ce70bb9d25b8beaa6709521c21e61e63025baee54c2dce72e42a41522e8548de5c98610263c9536571)))
(br 114
(k 6 10 0x1530bb1171fe6386c9ce1aa39ca9996b6873a861263fc2a4e738432eb98bbada5b863ce10b90e132ce71fe19717ebb8bbae62ee7399b2dd69)
(br 123
(k 6 13 0xb95dc5c56d3cc334e10c7ab61ad1a55c465d5d1226c8cb1c21962ac204b33346a820569345772dc3645e45f8b338553)
(k 8 16 0x5759702ea2bc9fb72c89e91962a64fcf32a56d1c215d30c4085498e2dc6585585b98616d63cc5aa60cb2057738450c3565b8af2dabb9e6b48708c79771c21a2b1986186354bb8ae9da5b8bb9e6ac83cc5d56d16e6a82acc38c35dc2fcff061b56a99c2bc827463c8b15eb9839d8f2e2b18ae8771732bd7704f9522ee58c6840de4a8a53a4a930c658b18b98a992e619cecb8bb9632a6334604cb0cb2dc5e45ccbbab215263d69095302b8986708b1832e7fae619a2a57716363cc398616330c32228c459862bd732dc1862bd7716e79a861fe19630d8f18b5e44fd810529663cc638cb04b94a14a549810e7302c3986b88708b891a265ad0c71e632c8113f0ad97322c3cca363c5cd7f1715dcb75b4d90c38c7ae61752c67f9521fe17112a30d591632954339c17365cc78b9aee186528d53a465ce72dc5c427e5497139d6d364bb))))
(br 169
(br 112
(k 8 15 0x19ac58b79a72fe3989b31c334bf01febc844ada7297e1262ac36264c5fade65cff31c39cd908715610ea59ee5984386ccbb96d5f4c896964c5e4b4a9617e1162963f90e2accd0bc8bc9265b4b49ca58ca90b693634e5fcb3b6658c4f98e3665dc4f9b2658ac8c785f9635f4ac99a618cd859c932a4302b397152c668538b7986152738c0926c78bb8d899a5fc316cb8c5afea582c64c98e19ca90c35bd7d1ed31a52c59c2b597296ce86e4d3986b78558a70a72b4cd564d3)
(br 182
(k 7 11 0x3262ac3347f2fc5981e45599a0b93b421ce51fc529961da394c70d92fe6185f8c717530c6e8789963045d43cc659ba3b46099a16632ce52a4524524cd0639493c4d5063986186799b232e63c294cb0bb97e599ca4d865d792fe19ac88c08b499a2d26659d1bf6446057f63c362136e2b2e31edf8d985cb1630d671b337e63d7f24c6fc26d713161796c4cc9aa362618618cc9aa62d9d5f4d3)
(k 8 13 0x338634be9ce294cb1b233426c28cff07f9464f876926638638cd196558ae8cd30c574604ae9863165e4b49ea2fe6049b1791ab59c1bac8aea0ad26c5d4c333a33a3358b5a4354bbadec78ae85598e5dc5c8c797726c25c3a56f2ba6181eec59563025d57719130c6a99aac83d56f2fe37e2ced58babce6bc5e57f62c17968cd5bfe1aab7aeebe862d690c35bc64418b59c93604b8b8a177136ce8ce986be84d87bb1630c30c6058b1915dda7565970be98d2e4564b89562b265c5e56752c62c24c559e24d83c44eafa0de4d92e18d5e43d57d0b95c4a907657d2e417c54852cad2fa4d89117d2e4ab162c08c69c93025f4c308bafa0ab5d4811aa30ccd6ccd3)))
(br 172
(br 161
(k 8 15 0x39c2bcdd2dc2045c9761d267431e5dcdd2ec5d49730c057ae639d9730c79aba0d11cf63c344baaee1ba33ebb95e18f5cc345770f525d6330c5dc292bb95e7999a0c12ec1766a9663ccf10524cd1a50cd20428cd119b26cb70cd2cd773dc172126d39ce1ce1ce5f45b8c5ae6498ab63c5f59b0e731e15e6a9e60970975f58f33e176b98cd30c0cd14e7887891e2bcab05c8d1334f31ce30c2bcb70cd0cd345a50ab0ab65c478d1066956798e716e4283b8579752acbb5dcd3)
(br 186
(k 6 11 0x17317366cbb8cd9ee39c3645dc5dcb714966c2ac799aa66af62f60f51a23a4ab22e0e6b8216e6899a79aee12e5bc345770e92ec0895dcd1334c30be95a17208b67cad12e619ce19a31c5c8b3354d3)
(br 206
(k 8 15 0x619770d13cc17365cc30ae9867499b1e62ce63c59d972c673848839c81274b786895ebb9b20ad1ba35466c55b2ebb9ee1663642bc738b71363dc5dccb2741567b8bbac6668c73842bc1a2b49c21ea384694cf99a1ea3c470966122384d10e12bcab18f02bcbb5dcb792a574304d10cd2de708bb8ad182748bb84a9775bd9b30c59c62d6f0c30af19ae08e0866b16688e0b66bb8b78e0aeecd8409aa798bb8df8b788519a27461aee70a2e15a095174c11861863e8598c32341ea6093a2ba25c9105b90a52ce139cd3)
(k 8 15 0x65863a2e13e31cff03f982354598cb176738f306c8e91ce458a30409ba102738e92741166c9764fc0c33745cccd65cc10b99062accd98e2ee2f6cd9ee5b87482b4f117226c2ba429c108128c609ea3a4ab0ab3546042556f0ad3a43d433e479a2bb98614623517181047afa5e4d50d55bcbd85b84797209d2e49505594633e618b7345771770e0aeed28618b95bcbdb367985dd5d15a0950f51665e59f57424c9d05692a2f65dc8d13ac697218d2b45cd5d30c1e47a89d0b930d7d39cd30cb0ab22e2f216ec69810be972a59ce0f2274c30d5186669a616e7b87f98e364e1))))
(k 8 16 0x1a559c50c334e12b63322ce72adabc8bc8d0b4aae85e4204c7b22b38bcaba6986e8e106996208134cbf13e1a67383d9962ac61b4230ec7ad20e7364196668c338461cf10669c26ccc79a619639c39cd916934cc3adaa482f26596938411661c579c261861ac6186ba8d50b189b30c549ea292768b396905b4e752c264b482b4a95e5670c35bc15a2757958ce11991ce6a9a62923b4b48ad9c235452cd30d358cc70b68c75e473856d7716765c7256d2d2658bb9460d558c6754b2ba12666d6934ce505a57b344668639aa0b33445c9ce1322ac39cad1493542accd34cf15f45d42dcc10bb0bb29461858cc695d0c124cb904b9aabe9a6738ed1672c61722f2574c104697216d2e4b12b4d318e14a6c85b4b19366a9e21aa2de2a4b48f185489315ad2ace10ac08b696752cd338571))))
(br 139
(br 108
(br 105
(k 7 12 0x354c7831c6e9862e5590a71c2b586196e17f2cc5acc716a2e25b82d653ade2962ee1aa5dd6f574b6966708539220d55fcb91bc5e478816b675a52345fc674c0b3e2ceb5aba708b71772b26197e2d604c9ceb685b4e75d47d14323418e5dd6b5743025746f18e040ade4680fa4cb42ae87c9790d55a4c093abb8b38355671bca5a8e1962243e88d5659d06a8933e46183799139c5ba9a16b3e44c8c3374af)
(br 97
(k 8 14 0x1fe2dab88dc8574a954c5c432eceb72b68b6b1e2c8a996d1c26386ad7931e1f2ce8c79795b43fd690e70e75c59108d17b2541e2469435c424c5c4ff2a5b90a504bb0e7f98e2dd4d08d06bd0b674674e131cba863a9aac850d69052aea30e5fcb1a9a29a508b68b759c60ae22c626eb79970ceade858b3a8635e31ea194d14339cba8bf5ed592a66e816d42c58cb3a86c791e2da4f85ec708c76bc7396f5642d2ac85d8e111a2a4e70ce8a3565372bc174bf06059d0a315ecb95230eb69433fd77)
(br 115
(k 7 13 0x5486054d17e18250a165782e50b23c24c9703050b2842dab5858ce11222ba5795316d59d0b2fc8b057af65aca70b58e102e9c23997e29a0ce25c8f63c13a42c54aee14a63d6d03993a5756b0e15641cc5ca9a579660bba86159274e12cc42ca515324c9f1592961593757b19f2e214aa68ac94d2bc9f0b69af1cd6b14d0810992a45648d09511a858a196d1af5ed6b2bc0e66544695e52aee2f6c78a68bd95e1672e56d2fcbb)
(k 8 13 0x8d09f0b8942604bc9c25189314d13e29a1aabc852c5fada5ed772b2469761462ecb596e0ff12619d872ea28c3c4a516d264394b70bbada14e2fd9d1532845fc578ac8b58de5fc9d16b5b4574bf2cc2fc5199a708508709660a33841bcaf0dd172528b70af06f384b35bc2bc2bd7723c61cb18b59c25f8a993e8598e32259c5b54b2ee0a919d385776bc1f2548b68a927c61cb715d35e13ec39c25dd7f09763c31c4b85288d1873846f16eb782947b2d629ab68258bb8a1039aeeb381ed4b5659d06f0468ded7837aee61d6b3841f2b588d0e114a3d85294d28e4f9520de61c644c39af5ec11a335592bab78c7846b5e0fa274468a520cc3ad68583e55928e2f22856b18f59cb72bc3665acb38732ee0de579c219a11a28e54cbbabace8e50e52dca12fccb))))
(br 114
(br 172
(k 7 13 0x374bb9760bb5ec6756f02842d99a15663b3a15a69a1633a7c8b78cd3261a61a6344e1674264c75dcaf0bd98f17d5dcba9420bbb1ea68c7aea31e3bcc10baa1656af216e63c5face0bba1650869ace10e0c129464c378af2ad0b0a110e70ade2de3e4b7070aee5f8b79dece99619f32c558d30b92ec1a6788bb63c18f2acd114b34c0a1234dd2ecaf050982534778e12fce7)
(br 188
(k 8 13 0x2fc778ce9670ef0bd967674d351c1b93357b30e52c61cc7ad25754d03e58f3366bd7b085b3a70ad6176216264c70e12d669819aa6b22c7aee578be8a6a96052b5e5785297ebb877aa619a19a2ed6917759c2fd5b1472eeb78535695ad8f16b0ef54c65c37aee06aada15270aee5f85086a8fa234b595e15e08d2eeb78de7c8bb8cb90e15226cc39de2ba57a16ce865c6cd8754cb385fad62dabb864d6767c17e668a9176c78b596918d19d52c6359359caf05f4a5b2ebb8295775b451c42d7d44c42c52d472ee5acaf5bdb932c63c344ab0b69565f8548549c22a65aca59de5dccb09307f1627894b2ba698528bf2ec2c652d7d31e0a934ca59931560e65daee15264d6b2bce7)
(k 7 13 0x35e3925ad8b066b1e31ea396f0c7a9a1a62fcc7a8e0b1534c7aeeb682fd5d2965bc5ac7d62c224778b71772fc6391e1a661cbba86ce8be98f2eeb382fa89977674bf842ca9b3a778c790b2bc6e45bc6f2ee13a57855b1e15e5b8439772fd6732c0ad1627792629c558bb11e16d2a47097e1af5f4b194d1af5acc385597d59c64d8f2bce7)))
(br 120
(k 8 14 0x3d461c9f1872c61622b24f9ea669760ef334bf0b497d15315324c5dd7d1775a4d108d19aac9ea2ba5c4c394261861c534b584f926549a2284c70608a98b4afa458be92e61826cb6846af27f9760c15a48596d31c15d30c5f8c75e4a13546441b43e9626982ec17eb198677830cbe8be93e17ea996b3bd870bc8b8952638b317e3bc33abb986688b1861a8616330cef0a984dafa77b0e2a65dc31d6b0b55f454cbb93eb69aa15a2de19a5885bcad30da70bf92663c2b4214cd5ac30d7d2241bc7787797d0b11bc2d65997e449aa69a920c12ac598bb02ac4ba862a48f0c112e61815324ca9634609de6880ba53424c8509710a3e97214d2e4b118f049ae23e858986244ad3bcd3061cab3449f05e48b58cc38a51822da5c8c32fce7)
(br 105
(br 115
(k 7 12 0x3e90a12e102a58a93222f6429a22f21025c9aa1aa2da5748513a6042e459a9605cab2428912b42fa569672a4e11772e26045c4b4a9610a2655d2d4af061af661c186b8857afa1b319f5f57929a63cb90b90bb3055958c2a4564be9872e55318b1af15e302c5b3e63c605875acef)
(br 119
(k 7 11 0xc0b3a3025c8214b52bc0cd26d491712a609b5256b20418c4095e196378b78af51c274688a69724996218124c525591432bcc31692d61f2ce8a9829c5f99ab585aafa2de5c4be95ea4857af21721623e8ad13a2f24585c92e1721365a8bc962438af32cd5)
(k 8 17 0x2c65bc5648919d1123e8b89811591af6059d59caf0b496f6741bc264af59ccb1430b70fe30c1323f9360d657b3aa4859ca98fe2fe54c59d6b2f25f8a98bf6745ac316b5ade16d19ab5b1e1c15a4bc85c9472eec0838ac09a563caead6b38468d503344e8a95f42fcc7aee5ad6909d15a63d790cd0b7b1e4eab235b3a2d62b2ce82757909d18f2056919d564cd0ae9325ac66b0206308d1bcad2a4b3066ab22d6e18564cd63d432bc5acc88438b79772bc2bd6b0a99525746697ebc82fd53166166b4afe10e1322a4598b709d2de2595e2ee21c5797eb39962d616b2eeee97d5fc2c66957f30e5f86956b63c2b42d2c78b1b4ab58c79a210ec0ade2de11a2748505b90a5695d15d60415a5ac5dd7f5a4c099a10a13ace8204cd2b45b856afa54af216d1775749913a13a6a816eae93a2faa5857952ce815e54aee52cad0ad0ad2bc2b4bf04497e6a99a598cf866ad661c5642a56b63d43524e1)))
(br 119
(k 8 16 0x17eb1b1eb88c085358130ca915b30230d790c12ea6755905e55b27cac861d6b2c4304ba98130e54c58c9b8224f91524ddb91876357d30cf51812ba2f2b18588bf5a4635591630bf63cac89b8bf51c9b16d2ba296b4963163296ac85297e51813eaca96296b79692ba2b2b1861d690a530ec0a9a5c418d8f0b11372dd6b2ec2bab786e55958cc32bc61c5f83187b2bc2bc4fafa16361d530b485888d58d712ea09f5d427d4b5f406361c3d8b7187235ad15e3e56b2ec5c4ba97d31e2e20baad2beb7254d871792b62b6c797f0a354cbf0b88b196ec396261a920c363c27460afe67c17d30d5b2a6c38cf8b61876cd4b16f18752ca992e2ba604548bf9595c428e548ac902356b88609755ac67d5d5e46ac6a96b16b5d4b795d2e256412e4eaa6a494208e5345084f86aaf254c971791492a6c39811872d630ea9ad25659d04baa65acacb5e1971ecb78b7aa661d4b1f4cb)
(k 8 14 0x2fa61c5f543027c9b5f4bb84b8bb9767fad213e2bccb16b29263827c5b4af0af42ccb03c93625c468a130c5fc2850b31d79026c9f1525245798e18e054ad2564c72bcab0c72dc5f83169b96e31ea185dcff2fa1fe15a4fab22bcf50b198750c1ac3b96ea48b88af292509860bf93e2bd9d0a91750a916e4f85b95e7c857ab2b38a132cdd0bc94630256454cb5a9245856467451a925098e0711591125f9660bb8f65f9465784e96304ea9263ca12b21634dc5b95e6182ce5f85fb3e63cb79160bf2b2b38b38a5ab25aca12bc16e5f85c48b2ee4f8b395ec39967080ab2a4c76040b35b4851432dabaa922925d55905ba9a304644305675645b54932ced))))))
(br 133
(br 108
(br 166
(k 8 15 0x17317651d9f1692a65c5870b59712c62b21ca34d795dd9f0b5b3e322bbb0247851d8b1771771d2bd8bbae6c88c898b0cd1716941c2b49a55757765c2e416e66ad22e2b6b0e2ba5dcb58c88bdb1658cb597319d322bbab21022e661cbb98b2545ccb69791523e8bc98b2343847999ab8b3e0e71e632d470cfad6c38b9979322bbb020cd2ee2e6a3ad22f2b58b997b19719a695775642b25acf9605af2bc5ac6457b0af16e2c62bcb939c2ba604af1692e2604c89726985b8af18b2c62bce72ec302384b1b161725b4508c5b22674598548cd2bd7b31d3f06bd8b5acb18c0ae65ec2745797b2ea2b258c5ba7ec8816e2044ab16b4833ac5ad26b56b0815b41d2d99a12d62dd7161c046ae6cfa6ebc8152378d19c25789b51c2d26055d191191384a92b228eb88b49792e2384810b59aa638575592d24a8b75dcbf)
(br 181
(k 8 17 0x9b9862e43b8cb0f620cb717609d2dcd30619ba2e42746e8b731c6583162d27098e4e9663785a8b30c70dfaee34cb18b198e7086988b30c3849b57438433a709522ba214284899ce4583393646831c8b3341167393a374bf0564bb2da604a51722dc2ccd30b69c25f8d38e10a12ce2f8d7ac65b4c70bf26d3f0b31690a9234899a62921ccc088d30c234bf0f534e6382eeb48a48279f21cd8118e4e9716b463c598c717e1ca31d9b5b42dc7997713618b5bccf9863164fc5f98eae91e16f5a43a5811a51420731bc4d8705a55dd590f30cb565931a50cb5bcc98c15a42d2b78b48b48e6c98b4b0207360431c618bb9123cc658735bd592759d1791751e62ee7cab22ea18e3ccd55c4cd0df99f5dc5a431d9b1714dd7b1376040bf5a4e185dd6966cd2b3a5c43858162c604c98cab3eb9aba17731ed28bb15d64c574cd5b4af)
(br 172
(k 8 17 0x17509b17532cf92e20bb18ec98665933041cebd98118e9f85ed3f0e713e3046382258f2dd8b5d414a30d750c32ec5d4c75bc5f9ba062d3715e51cbb97e1ce2fd9f06395e3cc2fce10e52dd6f16f4fd9357467c6946945cccf873b4a3e95ebb8df9470c09c2bb86fce159c32a4ab3e5f8c0a7e18e0e91963e96e3cc316df98637a32c61aee15e70ade0b495e15e1ce408991c26989f2cc15e448b31423164d96e0578de384b30e12844f897136638c78605772ba5781bdbf0f363c66d775bc5cc9f30c31c284b995e2e64f99608539cbf27427e5d858c9f94a26cb709f94a6384a8b705096e3b8c730c186c58574c333eb98c5aea4f86197e6e8284b70af2ec2dcd305d8770b797717650902578b993e6580a13848b1772bc5d9ce5f8ae89516762c5cd8f2f20de0de4aade176bb9864686396303e8b332c574a12bc2bc5d5532ce4f8508f34fc58cbf3359d)
(k 8 13 0x1722eab189b031e70b3a39cba902bb85c89b18e478a518b2f259c32d8f27c5dd6f06ab1e1672dcb789b19a06f5bc142b396363cc317e6e859c7996ed6861d671821ab33eb398f64d6d0e2ae6342bb93f1a15bd5d5c459c2e6c99915a41662dc658bf59c39c5783856f15e6982bc9d09d27ccb04d93a5fad2ce84f89f96f2dc5f9ba0cb25c6745995e1e65b8bf3342dc2bc9b05799d2cc62c9f96e7384b96f32c27e4b8b798b2ee478af0af2dcd3039caf5dc4d8ce979384bf5742f24084d8bf0ae9ce3327096615e4f83843cccd5a4816742bc34d6f2ea729715b547))))
(br 114
(br 164
(k 7 17 0x5bb3a2debe86756f19d5dc245750bd97d2e6c99772b4c70bd98e15ebb97616f31cdd15d0892f63856f34c32663d7719d35eb782b4af5cccb0538bb95d2bce71370d79971bc2957727e5989b93624c5dc37849b26336ae95e5ccc709f98e15eb78dd2dc1bc64cae8baadebb8b7b1e6581cd3f0af136658bb8cb27e23cd513731cbb0b51522b4588ce8ad3844798f27e1752742757d15a574574a917d1625d95e69ad60ef18e2fa558d35bd53)
(br 172
(k 8 14 0xbb19d5bcc71a60ab31c0de2acc75bc644b70ad3045bcb58c7112668bb0708ad5bc224cd1772ecd30b71a32de6a86756f34c226df8b7b2e638668c73262ed775ccaf0a106a8ab0d32dccd0c899a5cc166468b4b22698b9982b782eabb9a65d95ec7828ebc8ce855b1e64d77066b1e5dcc98c7b3eb995e0d7af25cd8f3bc176ce9a914a33ae18674af63c182c7ae65ac5e45cdc15d56f32c31a3c4b91c209515a1c22bd9d2fa11ebbb2618d2bcbbaba27e5d9aa31e1fccb13f374e7)
(k 8 12 0xb586a80e6478a71766a85c9a6cf9ce0e751cb98beac628e326bb8e1ad65cd6f0d7a8e5359f32c35e67cb68bb8d799f2f6b5b92a699317728eae8386a39776756f2bc2ce738779962bd8f0c714d17351c33ab78b79520fa29ccd0bb8b76755d34c5ac5c98e0ceade698bb63caf044d9d2e6a396b0dcade35ab98b9ad65340fa668b5adebb95e0d517657b1e054926bc851c9b2dcef32c2cc2a4d316d2e4608c995d2bc0fa779961932ba578c1196bb8dd39d69)))
(br 120
(br 105
(k 7 16 0x3e8cd05999a488429823a4245591592b41f45f46195aa485693219615931cad1720b321c638a74fc3345c9491865f818e6195a47bce1820c79eabc81163cad616d3d48116f0f2be89152430ce92b432cc78bf1d25883f865ab26685f47d15a234a995213f2deb8972e682042ec608b963c8f1590ab162c09491729f89f8c8979534be8beb1e548a48549965fb661ce1662f6ac8c119d2b4f5059afa674568b15246345c4ad2e495)
(k 8 14 0x2ce33e33e5c5672d6609770a99692d677b0e2fc2e4c38030ace4bae25cb3e5dc89b1e04f8c72e56716b564a49da0b93bc5c5792ce152284bf58ccb06598217128465ab214d284a1865ad20f22c4102a9b0e58d7914d0a15c4c30c119d27d5914a7799a0c151c6f56b0c709b3bc5faa616f1ce33eb985fb56bc82b4e963d7109316b0b51225f9ce17b0c3225ad16f27eae9ea17e3bcb19961965cd71060aba2eece92ab4827e638c33d458c234c139c2fc63ae618e15d30c639421732fce76f44fc778bf31e39d7b19d32d5919d18f5c463c5b53f5ac58d53063ac6bb97d524d5))
(br 105
(br 87
(k 8 14 0xbc84296a2de2eeae83e96f0be96a4790214e2e4e705757b39c9503c8bb12ebd8b51692faae9662f25bcf93540c6c58ac8811525ad79334181534b308d159274b484e97b09d32c7917b244176a69726a85f5592d6568479521722cc448a395208d1f444991204cd02656f1692156b19a574b53d42d442811a278a48ceab24eade2d2564b58ac932ae8a689915a5485242793a15a5a843952be9660810ac90618d772cc2b4a93342d427e4eaba1492745a8b48b49aa4a8995bc0b3274992a41025f8a72da274850852926045aca92b42cc2b481152668d67082dcad2ba035ab7ad233ac0a924e82dd8b2e6ae8a495ab582a4322ceade5756951c2dcc695d0c08e12742b491675590df9915ecb58b484e8a96044b854abaa38d298161c6442a581169302644bb0a957577534e9)
(br 95
(k 6 12 0x16708133461824c61ae674874a9210a18f28e66430eb4ad62e22dea396b5e418eb5ab210ec090ab985f58f085152bb8c79eb1775f56b52459c59ca932ce1)
(k 8 14 0x3cc3022356b0b95643025a8ac972a39ea1aa2d65a84695230460451c971525c9ce1493a42142dacc8952e413a60952738a49860b960454969060b3aac82a58b54c13a2e44f152172cfad67ab1e4785649d0379c2598ac8b59c22dc7995a19d3857d06f1c25dc5b9ba0379661321bcc7ace70810ebc99a59cf332c3a470833a7090ea38b731e1c2beae60a951c675590b49662ac5684398f54c32c2b460b3aac88e09913aa486b48f2fa675e70ad5e56b0478b32a6a48674cb18215a7099156408f5acad0ad54d7916b2a654859972e686bcb4ad63161c2ceab2644953d56f0a918e59c5b4b90ae966302b382cd695b45ac366b6ace5646454d2e4e70b390e5a4c58b38b915d5a56b16d0cd18b2e5691636454d0674cc9121762cd69172c598116738462d7b322ac9ea19d56435ec0870b1e6556b5253f)))
(br 101
(k 7 13 0x147384b59592bc2eaac9da28e604b8815e40877abaac8a91593e4b8875cac96b3bcb7857b1eb4ae63e8b88b8b221c231e7799d564384a928414a548e100fe609da1da5f972b884b87f0c127cf914731e18f51cb88e127c384bf5a41ba6096356567025c812ba5783f89f17e079564a38810f9294b58a92bce104095e1e4f30acade17ea39ab16b2e631ea98a396b2e6b7aea1b354d870d9aa651cc11872b25ad633bd79)
(k 8 15 0xed14d2e25e45e5631712c6b49de1c2ac830c3c9635e429a9fab215227ced1a92f21635c4a396b5cc5cc57439eb9ae260ab22e228eae8acad609f29ab89722a66acc3af2c09de508b583c826d6b5a45498e16630cc799d17eac862ca1b1e2f2a38a3979302a68b898f15d6056b18706748161d4d2fa63c2fc3e9af15d5e54718b31eb8ad216f2d626dc115d0a13045ac896745d57117b2de316b5b02142674704a396b31e1126188631d73564ef0b30c099d4dc5ad7902dd635e45cc366bca8eb484d84fb3aac8fa779f228e5dcc78c08c096b5e47d18f2b2a19e657825cc30b996730c9f1771e62d65ec1e450986bc87c83c966b495e0d55a45c8c889f16916727cc8a7e2d257ab2102bc98e0f91725e56b029d6b61cc7ad22d26445ad79316a38bcaa617920c5acb7a6e2f65bc970c318b18631ecf93e29c63ae606111a644af1460f24f90215e2d66189f575593bcf5))))))
(br 163
(br 105
(k 8 13 0x336b985495d364214b109f8fa2fe16ab49b20fe659f20f92346e86e962578c08b13a42f232259ce92bcc083f99617f1c117263c8f3d4588448b496257b3617f1ca6584782a48f5a4f516908f394af234ab05c8b7ad24785a4bf9ea3786c96e12a1b43583596e579aa0e52c47c85a9aa2de574e905b45f9e2b98ae9d23e4850a69e215e74b020bf16d5bcf11ca2de2fc579aa2de7c9962fa5bc16a2a45791a5582cc5ca7e1792cc5c96d5bc32caf354f521c39e0d9aceb697118b16aae8dcad60b559d4b67c8f0b10971692a42a5a52bac88ae97518f2eab496a1692d56b2bce7)
(k 7 14 0x5a58f09d5fc33ac797f2bcd90eb2fe658b99671962bccd03945a9a25485b9b213e3345a4b38bfaba1ba15e7389f304364cd2dceb075ace0fe2d24fafe63c5fcb70ab2bccb65c2bc304eb0b99d6668376758e51aabc852d7f2ccb98c086aaf2b78b497363c2f2cf96f31eb39960b70b997f2dc7b3ac6585784d97e2cc5b9aa6c831e658d517e18f5e45aca9304f1169152728578b71692fcd939d6d))
(br 181
(br 105
(k 8 15 0x2145495d1bccb1eabf8bc98733e6bc3a59734e0de1a55248f3d42f25fc6f32d6f0b49677042342d4cd5243d56d14ec78c781d242b1ed285ab022b2b782fe379aa59c46aba0b98ee2d58f334af063cbc835b1631ecb8c7ace19a469f2578bf0b9857b0232c2bcd93e57f2dc0be9aa09565cb15256f032cf11fc748f52debf8b7885152578b721c3c459c3c43e4cd63cf50f12ba6c82b4e919d06391ee08b4b2e2b2c586697d5e45e57b3d41bcae8c71ba6cade0f51bd7f17e18f0de5bc7c97f1ba3585495d3a4af30c2f22e211a5a8beb4edc8d2987634382428b684696d2a5b9054b4e2d4dcb4a1876958d63c8f05ed8f18159c8518157420ca92bce7)
(k 8 13 0x2de6198e19a364ff15e0e53e4cb0e50c3364579ce0cb31659cdd08b15e0e62fc5793a334ae8398bf0df8e632caf3745746e98e6c96e17e031cd92dc3a4a92bcb787897e618bc83946c9424d82fc8b30c2fc22ce519a5983744d9aa3642a4c32bc26c26d8731c364b73fc152538bf06a9662ba5f85f952728bc861952116538b33641fe4596e1e232c7f15d059d5d326469b22f211a374ae9b25495e73af61e22fe2a58104d8a930c5b8b89ce6c8c0b321b20b530ccd1873946381aa5d4cd1b2e086fd87336729972cc39461cdc9e2cea9233633eb398f5e56d))
(k 8 16 0x16e2f233426e1e2b99162757b1522ec57a9a0dd0d13d45ccbb1e22de57b3a2deba97b0af2b2a687aab611e32257ace6987887a8ac95e69afa14d5ccb3869adeb884684d9aa11a6183a4dd197674b70b998617330cf116917b27e58c549e23a4bb06a8a12fc2f257ada728b717f15263a9a7f82bcb72f619608b214d90b75ec2bc7898134d8f0395790c89a639434cf15cc34c394788479a6b4ac6c785648530231e72830d8f1a669ccd9e2bda9a2f25a434d595f40d3534c982a4699b1695631635b43657b63cc39675c4e7))))))
(br 164
(br 174
(br 181
(br 143
(k 7 13 0x6246a85ecd516e668254d930c17b6bc2a57d0beb2e5b99a30d7705b99a0c7694c358c64cc197f1866656d0ba8f12ac354be9850c3624c197f0dd2ada50ce96d67cbd97e34e1cabe8cf9b233e5f4bb39c5fc39d972eeb48598bb1361862eca905490626c5d8bf2bc26c26cbd97e7285498e15617ebd8798c32a4cd6bcff)
(br 137
(k 8 12 0x1aa1fe26e5f9b21372fc1664d9fe7285f8ff3341fe6c88506a9964d95e11e1aa5782ac8f67cd301c2d79863125ecd697d336698cd7956f17d02cc729c2cc97d1af3c4bf17d0bf6bcd307095630c6746197e0e2ad2d48bd99766c6dcd78e09562cd7d0c3334d35bc0d50e5384bf2cc619febb8728af0749861861a630cc19bf1bce10694e538465ccd97d34cab07096634a66c38569059a6e34ce56750b5bc1ca2fa5dcd32ac2acd506f16f2ace11260ab15e2a56f1c261b5e1775b4548b709d0b3354e13fcc7)
(br 127
(k 6 10 0x35417a6e8d10469aa5d8624ab31ce50b73641aa5d8bf1ba176bb8069274ab674c714330c2acf33341c26687885f9c26386897718e1a25dc638ea18e6688b04aaee31d7d394b3)
(br 112
(k 8 16 0x6c9962fc65c5dd7b2fe19d2bc858b32745b9a619a618728b793f0b7aee579662ee5f8b717730c5dcb51ee3523525dd9934e17e2cd6f16e6982fd770af26ccd35434cc086a8cd1ee13a0952ccd534d775f416630cd90e52bc668f74dc3542bcc32ee0af1860d945c4e9666a8de15e30c4d8cb1ec30c9319b17f336ce83959d4dc15e9b870cbbade142142cc8e55fc6f27e59850ae63865bc1d4bb9666981a6bf96f674bf42c354b731c32c698b798e334ab)
(k 8 16 0xf334cbdaee2dc558ac9aa0d35dda9117156cf86bd77654c087985b8cd85b99b1e6ce9af5bc664ab0ceaae5dc5ed6f35418e85a6eac8acb02578648e19aa33478ada1a62dc10b34d6f26e16e39cbf93770caf35eb18768789995b46642542744a99b5bcd90f131c5bcd30d33355909535e4dd6330c4fc32a1a6668f72acaf1de0b517a6bcd31af31c254af0d32ec0d2699861a65591e1115dc0ea69afe18e12a6a95e1aa9f8858d315630d6f2cc4fc34d6f50cf5)))))
(br 163
(k 8 17 0x6045e4d53320b31567282cce53aa1ca708eb3fc0af2fc778e13fc3fcab334d385bb3219a78b060ab3543068999f5e460d69302c98d78d19af60c136c18f31bacbafa05f956166669fe69c9b97d5ec19b354e10b30af1ee5586a8beaf269877b5e7a85e4bf0bf2bc599fe1c275afe2f21a2cd9830e117b2fa69ab210e111156ac8f32bc342b6b3e66821c579a635e658b33d41a2334ab0bf3cc599fe0d2b265597d3066bc336bc98534c66c698cd9c242cbf44c16d66c5b8f675ade1c217ecd8cb9d63a235e699e20d31c2156578ff1d6cdb320674e134c384d69d6cd870b0664cbdade22617e7882dacc97e33a578cd3546b4714d6b3a5ecc1870b26b786756d0eb15ecb97b3fd69066b2e1ea1ce72a1610b67cb787aafe69870af6be87084a95e1662fc578b73942cc5f9e23342fceb4dd77)
(br 166
(k 8 15 0xc1b2e6256308b902cf855ce52e6ac864afe2ee364604bb9c21b27a866cb9aee1da3bd17335a70bb89d054afe709a609d5dceb17f19f2fedf8cf98169c1de8bb3660c1af6a46adc137acb86e9c230a7057b5dccd07585fa262f66684a9c2bb9cabe865d171de42c18e4f8bf02fce767ce51891ca5f4668c916e384af5dc18e85861b3e605570e51d63d4385815fc2ee335135ed370768cfafa898eb1ea0c33646a8e50c30c1986ce91aac87a9920ef2c634d1730632ebb99a7886253f0e11590dd605730b36a59706acc75cda713f17d50d9f17333ead86a5a519f5cc69d815fc65cbf8bfb121c2c1870b5e17f30c5ccd798e16e5db4eb18d49372fa26e2242ec9f1bf26ec48ba8669ca37ed5afa0fe6245f4c769ca91370d599a3957d2dc1892fa5f9ca13a3946a98e3645e4ce9d670aee0b33023a24dd853120cd6bd9d19d5a430a59afabb97f5ecff)
(br 172
(br 102
(k 7 12 0x9f0ca9e62dc3ccab3545bcc31a71a335ebaaee306654d38852ee8b81e69f88ba96c1878b261a545d630d3986b799b09bb2e26ee096d5dd9d0bbb7a0deb2ebe8558a15d5e10a12eec299516f67422e1c2bb8f3285c905b8469fe7286e9862fa768f31e42e65d5a730a3061febbb3a33a6a8ce85b8d35d56f24511)
(br 120
(k 7 13 0x1b21432166c86c98e34d9d0bd3942265dd9d3443acc90b18b79633644e8d1674768ce95661847cbb91a0f7116ce97a11a2f46992a27432ca103fd772de559ca0a31421364f8fa1365e89d0bd13e4a9b21da64b121662ac61826d891775ecbd19274842c3fc8d1a627cbd92a11a558bb9851fe6559d0398cb0bf5ed13394d5)
(br 114
(k 7 14 0xe115e2f662413a364688b366c5f8c497a3366248d0b71666aade7f8b195726e7385bccb0d10b33545e8599bf31c26c469762f63857d3fc66cd30559c21667f8af1a60953857d39c68c3559b17e5ccb75dc336638e10bba6e26e63855ccb2f66a8508955f4af0af16e0952dc558f48d544cc70558af44ccb00fa508952acc71772cc698674ab32ce15bd0b)
(k 8 14 0x3745dc509c209f31c2de5b99630c2de3fc1ed77186639c24e8c90cd9aa16ebb8bd8559c21c22f4b75bc354336ceade1752ac1c2cdb3abb93a3522dc4e8f509d385a707a9563857d34c7b85dcc71773fcb799b0ff69c32a69dc135462442ccd9aa32e27e6ab0669c1c2624d7a2e0bf3850b0b766c15ecd9e6b7819731ce111a34daf034dc15bd9b5dc1c2bb94b1bf1361a2a18e11973365bb0616eb19fe2c65bc384385c15dc30c8d0e7aee5b8708bb8c72bc5dcc342d3767421650d7332619911e2fd0b0e132669d975dc5ccbbb0a33258c60d9d62418e3fce11a6c08d3af617e2cc31cbb9861d234a66d9d42c2f6618e123469c66d7734d6f254d9))))
(k 8 16 0x4e873b323322bc15e3857d274478638c91c27f8cdadecb84f85b9fe5bc2a470afac485e8ce952b684f8ba8bf1e615e274b75bc6a830cdd0d1152798b69d61d62cc5f9c27f86186aceb1da548758ed2dc70afa66865c479d60bf384e719b2e6638be8a9068b7a69cb70b313611a5d8cd19b2dd7b19d2f22cd6d05997e31c6fcd119f1366a9c27f9ca1aa69c618619af19d19a1d6384b766d6f0eb1c211e3ac70986152c497b5f41af33e47afa73823d7d0b508f3346756918932ebe97b5bcf334c15b1926cb320674d09c2324d4b3669ade1869b82fca30c32bc5d9fe1521767f96d1a60b7b3a27c5f8d36842bc4e8409a6e2861a223fce11da6387a81866c9523246a96d3fc698ed3c433e5dcca99935439c5dc274d5384c09a6be83fcdd0b31755b4ed1a602849d674c716335417e7f95e1aa699c232e384384d50ff50c26cc09de34c1aa34ce15dd7d33517)))))
(br 186
(br 102
(br 143
(k 8 16 0x72ad65b9aa2d6394888b58799a60a32ac6996e0ab704699576cc66c30c7bad667cc995750c16e3cd6b5ed7d05b9a632e2ad6b69c7045f5435bd7701da5ed775f43e466cc35bcb70ca85f5953dcb71e66a8ca85b8f715719b5dcc35f5430b78b7aee32a6a9e669ab218f1b35f5771561773cd5954c39430cbd9da17b5dcf30bfab634a66d6f0bf1aa2c56b1d75dc66d7b2dc6bccd8971561955ac5ad772de15e30cbbab279a867f8b585fcb59e6564729aa222395771595bc5fcc98798d366c66d6f2ee10e3558f54c13e6e8bbaf62b26c85897b39421ced3fd6d)
(br 137
(k 6 9 0x758658eb0a930c6389b65c30c5b83b54d2fa5c42fd6b3fd7b0675770bf176769fe2eeb78729aab680d2479862dc5bc2bc47ad62fa729561ca1863948f354d3)
(br 139
(k 8 17 0x7d1f26e82acc71861da58cb707b1962dcdd65c3b49b04f82fc7f96f2ccc719676864af23542acdd5b40ff2c42967f93727cbb1960ff61c58986296b684f84faa61f25d87c89f2a6355b90b597625cb10ac95ea58cd8d99761f2b59162c64d8296a9ab26589b87fae226cbe84ddb95644dca996261b3a1fe1fe55cb79762a6ac8565531aa284cb1572de61b5e34e54c5d8d39622b24dca993e0b154cac9860c354c9b09730e0e6d98b69aa5bccb5e4ef0ab1aa3bc0dd67cc33fd4314302055308916b5b4d52fa5659d09d1aabc9433bcd3)
(k 8 13 0x654758758e53fc54d630f30c31d6142638cb65c3b4b35dc54c1aabd8c72ac758f3076af6374c326c10ea994713e32e7f8cd9475bc1fee888f1532cd770d506589f63c674bcafea99360c79776749f15332c59952b687586196f2b6e09632da1c12cd770c198f2b6ac8d297158ca387f86a848adecd8b196f4dc4dd7b30e2fd770b7aeeb6b3a28e1aa3ad595e4b71471e60f35bc0916756f2dd7705a91e61861861ab25b4ab09110e2ac2bc2ad473d4619aa0ab32c2d4558fe2ee478bf54cd3))))
(br 114
(k 8 16 0x509aa624ab2ee1965b81765089d1225b9ce1a63646a81a4ad0852de488893442244e99685866c6245d96f5ac2dd770ef54cc70bb2fc6c8599a20ab2a4624559661aa4d8c71de18f336ac85daee5bba62b21ce176564d296f2dc2ec9b65c565891ded385f46f4ca9a95aca696d0a1564bb05d9aa2225659b312d285da96bd9fe1fe0a598e2ecb682ac5e98ec49fe4d8624bb94726ccb1ce0fe13a1125595e27e0ad5645e97d5bc498ab31c2bce70bb8cb564bb42c14b39c3fd773442accb17a54868d6f31e2deb582ecd51590ab5dd6f17a8586a85f4b6b36b7a8e39cd344c2dc588b6aa616f54c7fb1217d18e5b85d9fe54d770b71a62ec54ca939ceb)
(br 108
(k 8 16 0x5bd175dc18e3cc5dad67f826c5b9fe3acc0a9a54c44c5ad1729a1367f9530ab8a3adae8889ad6216a981228997a274f905ada526e34a66d6f2dc34c9d0b796eb685e96d26c3fd4316f16f2745bcdd42d596742704798e14a5985993e50c18e32a6aab20d356479ade578a18518972de2ecb73fc758b48ce8bd5dc704694858d36755919d17a1d263ad616f5e47f99d0d539d6d44c53027c8b3fc3e4ac9863ac6743ac5d112898cb9431365ec1a53fcb7986b1861861a6e16e0e73365b9427fab23acdd1a5074da96945d9812867f8eb06a4a13fc9bab2a6ae215945c19b17aac8cb959374c496e7f8ce8dd17abb82fd131ea30c3fc9b16f34d6b11f0c313623e61cb996e7fa9a54d5b)
(k 8 13 0x5ecc944c32a6a8a597a7a8a5aee09d28e3022b56b3a42bd7d0639532fac085dd635bcc30bd15644d6d08f2ee2043cc61ade09342c5acc331c5bcab023cbd156b7a8e0c31772ad6f302a99ea5a84e858cbd98654d4d17a37430d6d2fa16d1bab594729a1665e447aa61a363c156bbade30e06942c8f1692de5582d48f54daf05a90e599435f4f52a4d31532fa2de0bd5bd532da50c5baee2a6a3828ebe93a3fca9ad217d17a31c0d7b2ebbafa54c6954d3242ee3e89d29a2f4d31535b5112a4eb))))
(br 182
(br 120
(br 143
(k 7 13 0x5d86a98e18e6c86c8729aa5f84d8c3afa6486a85885fcab35432c8d5ac34a558ff22eca8b588b9aac788b87b95627d830325872fab59695dc19646832c9f1e64d8ab065902112649a6a999a17e39c39454c5699a6394a1b233a08d355a51532ee6999a66559)
(br 161
(k 5 9 0x31e1ce31e5bcc36f430cb5030cb537a3358f1a617608934ccd0649625f4c33bc30ccc8ab3fd17)
(br 188
(k 7 14 0x2a644c6956b1bd5647581a65e8ad29a31e5fd896f430c5bdbd1aa37a69b4a37ac39991eebe85bd7d1592fac78589fe728be85ac8b1cae2864d13354c496a0d35dc2c4b88ab51ca98cdad630e5a451cb597d2c421423cd33246f4a55341e4b888b94d20430c55ad60791741e485294ac834d1731e5f4b5962ce8136c3b7a58c2c4619a6568102cead22ac45cbbb0e17151da5354cd)
(k 8 14 0x1875acc48c994b0d2aaebe8c7a9a39230e5aad619316b61db15ddff061c64d8f5c461d892fab58bba9ade8f70ff2fe3622ee3543fdb15aca999a37a394302c799a2fe335a517767d4d1bd62426c668eb64c3343359f0dfad663cbd96f28e898eb16b2de6186f5872de2d6bd9fe4587f98f2fe624ac8729871471695dcc3a9a5fd7d1893362fac38a9b1e2f661cc7a9a4585f5131891aaacb2628e29abb83f8c3a9a26c69a2e66bca598565991a634a58cb7916032d6f695591632f655cbb8bbafaa68cc83548f18634d9f0e50c25f85998f0dfb7ac39feb5a2605f90a7f877863d6330ccd0c3026d4d335870ac90acc861ccd6949f18f17e31c364c3136171174a50c31873bccd2d46983fc5acbb99a5d854ccd2fc334c397730c2cc4d885885344c71ce0bb234d90c318f2d6564cd34dbd45d9d))))
(br 114
(br 204
(k 8 13 0x708a19731ce38250c52d9d5dc2cc312e0a1637242d9d5bd590bf91319f2fe5f85791363cab0e711f61c5b8bf10a33e214ab1766a8d298eb581666585797f10a34a559aa0b32acbf6fc6fd6f055b4a5bcb706aade2a57d51c0bf2cce11bd0a5ade3bc1f57d17e70b3a0cb21c73a3ea98b98a1ab23742f21243c82a962214d16f45ecd915313263831c5d94b264d50ad08d2a4132ac9a221410a5f96e36454cc7099354e105ad1f2fc6e8d91a20d95acbb224ff)
(k 8 17 0xbdb36147334d56d466cff0d50d504699d3821668fb7eb59892ee7fb0e28eb785585788f39c638a68ad13f2fe63a161a60ab51c2ac2ac6585798ecea16acade122264564ce98f2fa39cb58b7a8e8980ab30e598a6959674491cca584c9b221423eb594716e489c215e1225b8b5956669aa28e15661d6b029ac397e2b25b8a596b16b47cbb235bf04697608d2ec5689b67414cb30598bb5acca97d61cd513f0b3156bd854b0e2ec6e859a3e52ce73fda50eb54c654714dcade1b95e5b504d96e14626cff5f41523645dcd13fc5d85dcff3342c4c70bb19a1fed29aaa68226cd98f2ee32cab19b6746744296f15611689855855b3a669aa1792fc2f25f99a0b7b3a5f8ce8ab334b33fc0e66a8cd0bd15a2c454b3abea8e0e12fc3856f05597e3ad8f09347c4445594731e66828d9d16f2ccff54d69))
(br 108
(k 8 15 0x31eb18cead61cf63d5928e2c6b886fd5730e33a2aeb88a6b0e6a870839d631975ec30c70ae23665ad873551f15915929a6ccc391a6ac30c708cd5c58f6d461c63ca397f16b61d9d0cd5e4a18535630891c2b594b0c3ad6bda3e7f84fc8fad60bfad68f85d8cd9875acc4b8229abc9fec08d281a3564b1b1e2b2cd842c6a95ec1b4a22ea5b3a61d6f0ff0b891634d9b54c0b52bcd519d5bc2ecff0bfb3a1d63856f0bc97e7fa8e33a3246688f8c915263847d871870a31764099a30e549fea6851d9d19d3fc384738b333ac7864cbb97e63db3179325535a42eed59952fe2e6f686aaa61c26945aca59537b5b317706a96f69559070ad2d6b3a28e2f6b595315352cceb622863368f99d19d2d5890d519308d23eb5b5a1fe16647c2d51735595047cc7059a3ec98ff5ad8961d99)
(br 102
(k 8 15 0x7686d4b7b6254dc117d0e0afa59a9a2a6535790a98778f75f48f16f2ac1da5f5172d6638e097f0a90852c5ed0af10a708beb3e7fb3a15a1dace8c399b5ac15a28d9d5f42d6be99b197336385535351f03adb961c3fc7995e1c26a82047097b5bc6a9a60b79aa6d4f516f08134c7f9c21572866a82acad3742866a9de1de61c2962ee5f95e70b3a1565dc286449aa69afa8b83bc798c3b0617e1bf2bcc75ddb508baae15e2fc3cc8f5dc5dcd50bb94655afa0d508930d6332e60cbd9730af17d6e57727e19d102bb8b30dd47d873fd4d06b434c70b362ad792861d638479870956ce8cd99d15ebbade057af25f8eb0f32ac2bc759667f832c698b3384558699de3cc7b9aaa38bb87b86b2fc34cef0cd821d11674d35bc58c698ce870b7abcb1e1862ac27ceb1a6478bb8bf2de63cb317d31e32432c69845986116559c217e33ac7ac61927b87f977186186b18c93751f54d69)
(k 7 11 0x1c230c2de709560e151ceb1fe0e15344f91731c2ee0811b4559c269afa0bc91f214e154c54cf70a38a39aa1131eaa3ade2fe3543859d1472b57d07f156a99a60bfad623c23cb5afa16623d8919d1c2a98ce9890e154cb595669b023acb5)))))
(br 166
(br 120
(k 8 15 0xc097e15263839c63b0e7a82ecff18731d772b218e1fe59ac62d22fe5ccb899d1975a4c286f57f30ed2ac60c4b0e58c4e9523bd8104dac6ac986077916b19a618730c2fcd3065d8730a675632f25f430ece98f5a4ac9de17e1872c4ef604cd16917967c5c430d6930a295630d117d6245885ac76afe2742fcd330d811bd0b1946c0ab285822c4f89730c5984f97632c17e6a8cd07faf62acc70b5916618cb26c1712c69f98e1ca5d8b497e356618cf8bf32d0b09f98e1a2618c916930258ccb1ca5482fa3358f0beb4e2257723c30c5997e2c651d3f34d13)
(br 180
(k 8 17 0x13e549c22ee3ad131773d427c558bb9c22ee618b71de669a911718342cbbac619a18f2f65dccd1ca89845d7f2ee2eecb877b0e1a16bcd48cd60c30d8f58cd50a908f952708eb18f1a6898478eb0c715e1d61ba57a8631e2fd7b0af38417e6a88f946224479a6668f75dc18f44ce10db9810d315e2f26599a2f2639c239c6acf71971c1384eb5dc9d0558bb5dc1a25b8ab226669cabe8605972fa2c6c183bd8161c0cb9a6c09c2c7866865c32c6199a7086059734d1f0ce9c242cbf0a911f0cd27ce163d7754c37a488f50c316ed48e104e96e385810a19ba1565b8c38ab0b35dc2ac598b591661cbf38416e4f8a31562a4c38bf1772bcf30dd34a32ea19860bf5dc798d55ec2c6619de66866976152152324e10408a9674bc8bba86669d61566f46a8de9772dc3357b0bbb3a6843346ab52152be8738d5694e1394ff)
(k 8 16 0x5b89f30e30e619732ee708ef2c62e62d68f863d5b1a65cc55d771572eeb58bb9eee084e87a9a637abb8ce9572bc5dd8728c17e47c9b6ad7d0b59c263cc38bb9971a663d7d1dea9861ca92e654c3cc284dd6945dce10e15ec779fe0b13bc5acb72f62d670a6e1892f6ac83dd591d6b8819ab89aa0b7355851870e1355890c30cd6ad8f1855fc0e95fc7311250c224a92f6384ff05b9fed3ac605189f624a91892e60eed296e5ec70861c4d9860e958c38469ad61c28598ed385b87f851ab21feb1b4e4e86cd871a61867090b54c1463d46184e8af3850b1572d65497b0a33565ba6ec083fd631d62a64dc7f8b1b56c0b626c8615131fe2a60d55ecff1371633fc34d535dccd1131733fd890d4ad61aa0e169c17e2dca91767fb12b1889afa1633fc9b81633553f26e398cb34ec29731a75ec5ed8917b5f559694e5)))
(br 190
(br 180
(br 137
(k 7 11 0x698708cb8e9aeeb7af20d5222bc842d7964d8f07882b434cd53c42b46a9cab7870870ade66ad62dec99660e50ca9ca6aa163ac6685f84e9d6187334c716a17e2222b465ade1fe669ca708568d52221111aab78b788f2b4354568bf3c42fc5799ab59a6d7863c729c23027885bce119531e6cce51e256851d6f16f5acbb8ff0af30ec799a16b3c4b78669ca2de1ca352698cd5dce10f11c27f8d99951e1326382775b75dd8f2759d)
(br 187
(k 8 14 0x1af34c3959d1d614b34c0b734c34ccb0ba4e8f707d1a2174b56746746749d394e10cb9873c2b582bc30d87384698f145cc799a0b534c2966993a3fc384e51863ac7a87981ee64b2e5497b16e0b593a658c31ca3dc28cbf1567082ae708ab45c5b9a66695a2de2de708ff1862ec68ceb079b0e336e499a64c6f4e48384e5069b9266ad61a6bf8728395db6543344e9bf3859d0e119ac9b2e15264ca18a585f9527087086e8e12bc13a7099d6acc399a19a31e709ca1522fcbf86699d63cd36cc176334ff06199a4e8d7859b3a6382dc9d34d7b44417f0b3156b794b39412a382d69975bcd33847887098614b34c5d87b8d33c4f51431a617a5b82bc9b08127c5e43e93a224e1334d5)
(k 7 12 0x34c2ac174b516266823e6982499ace93a19a34cad05498134c604698694c3b5e6a9e20c39deca99a7a83458713a3543cc1ab674519ba5b8a59de0fa17e598ab38451c6f56f50ccd19d0e11121764e8b11aab58bd98f30eca8c3b66729fe13a654eb)))
(br 120
(k 8 14 0x728f55ac55c75b2a2d62ae69834d6b61cb7a260ca96b61cff1ea13689ab61a6624274d50859aa34469aee2b634e5ed6b3fc56c2eeab96b2b67a9863ac0f50ad2950b55c34c728d78bcb3ecaad61a65ad8944d9909d15b784b781a6d28ce8f21a2143785a50e4ad0d108f992568a162454cd56647b815a3c8a13541e41e4ad13a29450b3272ab22a617a17a6985dcd33241da508bd3944eab216f0c726c69a260d3704f55ac0712f43246892aac8899890e53fd6b71435e51cc78858729af625771935e48f8618cd1caa1ab22b230c30d0b5bc42c5647fb12a98698bb99a17e0c334d6f44c26cff5acad6f433a548ef1ab42c1c45ecce97a2a45889d19a698ce8c3ade5cc54c7aab60ce97a254d30a312a116529a2ac8898a99eab58b9b56c481ea738a99a26ad0b152113089aeed799d1f47589b19a0fa2d64798669854cd10d33351f2b581)
(br 114
(k 8 16 0x6989b069ade0cb1a63eb720d52fc9b0d516f42cc70d33356b44c15a3446e8c498e334624bb039850c49724b31362ec3c9aab59fe0354c49c21ba5bade7f94707f8f22f667ca5b927386a831cd53845284d8c72b42b418e568d5784af42d5901bc54cc70b7a163f859a3e11f254bf3841aa1562b4cb384698b70d31ce8590e0a95ac9b0c72940cb1aa1b45bcad5ace12bd770c71962ee3545ec5b9ce578579a62ee54c9b17716e31e739c209d142708d50af2de2ec3985d90e5689b42c2b4a5564564548549660d16f423e569c25f8ac8b7aa66382fd6f2b26a8344625595dc16ebb8ca9aab59767f83854705dd6f34cbd8698cb0d515a5f8c73855906745697e32c698c738464c9b5ac564196acade31c31c658d35ad0b44d99)
(k 6 11 0x15603e9c2ab8f504eaee31c2747388f44c32ad78478ab704f55ac6747a91f54cd31d62ae2eed3854d571535bc32e1c2c38ef45d5b0bb9eeacb3a04e9c2c38709ee1ba13a186458559ee7095a3bc6545695334d6b33581))))
(br 180
(k 7 12 0x31e22e668eb226226b78334ef15265cff06f5af6543c4b7b5a0bb3541ead69e218e3c4cd58c6f4778dc9c519730ecaaf67f86b5b51fe216372de8859976b56f0b7b4a65d8f44d6b0ca963226ee9711130858cd70d631fe5bdad60c6b4b785bccb0372cead635ad1ade69a2615acc8b79d61de5ecff51c674ca830c6599a77830cc78ef58cd30ef0cd34db31ad42d53)
(br 114
(k 8 15 0x1630caaf61baccad61dea98364bb6f42dea387f8ce8638cb6f4df8ce97b6a4f10d518e32d930699896f56f0ed1a6ccad68983fca9aee51ceb0c719611a0af234a593233a52c31c5f8d31965edaf2b59917a2166e8ed56417b5ddb10559a63bc1767f8b7156bdad60ab1ded88d354cac99a08899a37416e6a8e731242d630e716f1f2698cb1bf1fe638558ff334234b78cd6a5135ac364658489aa1221e4216638c256858d9d2745e86a99a1fe3357b10b0568e62356b2646246689bb3abc84887913242cdd565a5)
(br 120
(k 8 14 0x658d317719962458cd345c3bc35446876b12b18b194734c3b4c786956344d0b5c41a6898ff23e1a63bc6b48f8cd1c3675b10ff16a1a666834ccd2b476b921ea64c63d131fe2845eccd0bd9fe8fb7a1893b44eb32ca810e61ac61de5ecff1eabfad61863a4658d29aa1953549d05c4b18898c334c32c8d695ed19527432c3acc90cf9863acd30d3235bd2b434cc48deaf67243bc47cd311f5eded2f415a649da1de34c5ecd5335590c30b333411f6649b1636f58909f2a419c58ca31a6778c98b342d53)
(k 8 13 0xbb96b44c5acf50c354cd31da3ac1633bc6e8d35c4a387b4caaf616277ad61a6ac88f8589970ef34d9d54c0b73756b2b23bca995a66b0228e1d63fd532d66246bcb59775642b2cb8b5af61ea859ba2a62a62a62a6acb2e2a654b3a5ec3d474a161772dc698b5af6186859532f454c1a674b2e5ec28474a162a4dd60451cac9532f6668898eb14a3347f86747f8dd6043fda907fb526057f17f1fe374f51812265fccd5ac5bc5bc7fad6a38f687f91f1466e87b8a71465e8cd0e90bd3542dc7f87b9993559d23559694d9)))))))))
(br 114
(br 172
(k 7 11 0x13f18e2bc5f9561d651cb70615a55ec5ccbdb162d6c6863cbf0cd1762fd8b17b2dd6905ad3f2ad9b26e468639372fa26e5f463823cd326e5796e19a0a31732cce12da2e65b98e2b65744a8b72f65f8724b72ecff5dc34c2acbb0ab2dc2dc574c6969384bf0bf1564785085f9b21562dcd10d12cc5d9fe1961561767f96ed382bcb9b4a385370b49a21c25f84e8ad34c2bcbb5f4e7)
(br 200
(k 8 13 0xbe869aa6d48a505faa6b68b495331c0e72a4ab2fa1669b85dcb731c5a45a4b698d2a55316918e5f4a9aba708709370b48709a6c58b4ada558b68b59566397d44c31a36e15ad2ad25495d2f22da6e80ee5b8af694ae8a914614a5b4bb36429c568af0732ac1667385a4d497e558af2a4156b697615614a5496e68862dbf1696a42d270aee09514a3d96e1c2a998e7f8708b70bb9021562048d3fc588708ab54c5a4a98a98b4ada5582dd691567f9522da11f5b450952d48c588b854ce121c2a67095611a384569fe348558b11691693fc2c5b11a56d5e4cd)
(k 8 16 0x27432cdd12a1561a231c952a6708bf86cd7f32ed68b99ce63cbd8899635f41fe5b85f4638cd1a27f9c2bb811332e344ff5dcb59c20cd5dcb13361a63847f95615627415269922156274e10e12f6be9cec58334638d997e70aa6ce82dc2dcb131c316708c599a55831c348890e75f4ad0e71b2344a90e108d2accd3fc3342ccc585f4ad674e1156a9ada1532ac31cb117f2d262cb70c70872daa9866b167586384c8d396269863af6898568d495628462cb715309d2a631c558f231610ea9ad2668738c5aa6a585785097e67d5d3845a42da689762ee2f6a598e1c2ae82ac8d0c717e2b4519c21771e4b70a32eeb685f96d54ccd3fd79)))
(br 108
(br 192
(k 8 15 0x11f30ce113e2ee12a1f45fceb17f0fa7098609765c5b97b39c3ac9f2e4694628549a66ccbd8a589b14e314548953842da4f8699e613e7084786f16e2e64f8bf2f6618bd9bf0855b42e270b5230e5b9ce5c86189f96b3847998ec5830c798d28af39cc50c70c327c334af0579865f8619ce708bb8ac986384b70e15ed370c32ee2f64f85ed850738ba1cebd85798709d58c459864a82e97b0bf27466b3a31630cce88f9ceb695211e26c15ebb8912e656c9f0d38ee0eeb987499d5dda51710d9983374bb89b674294e91ab5e57b0a32e6b696e1324fc61ca915e0da0da27e4abda2e41746949513224b5215e13e518ea122344b719a13e254334a9274c50c716d29c334bf11f2e428c95095314e13fc3fc18e7f8c39520ff61c19ac2b22b1b2e32e17e759a62fe09f65d1f1fe1165f9c21ce3845f8b19fe19a17edf8d9972c797f5b553)
(br 180
(k 7 12 0x1590c52b25ace10a95b42f66197704a97730ce117727c1c2ea87087d2a42a4cd0b59c23ac5ecd28e15dd5d2758b0cb9d623e316c78bf04e93e2fd77384102668d1152b6aa609f22448828cbf18616e2fcd117646827c25cb72046898a04f85d9ce30c7d09f1a5a904f94e1862dcf318a668738f6b0eb685f9c25486484d96e28c384c717b16e26cc30ce8b7574a709b1772dcbf07d2a42dcc5274ff)
(br 174
(k 7 13 0x1720e15e5771cd095322d297933a61559050d791c26859f1430bdb7e1166fc8d16e5c8cf8a933470b220cd674bcaee0bab2ed28b1973644bd8de99d5e419d2dda5615593fc5e4c8aa60cd65cbd8e118317333a172b8a86334d297b64466c709916842864a8a19cf674bd97519d5c4255a50d36155909d0e12f666cd7baa2dc669855e58b)
(k 8 14 0x19a52d8b2fe18a3358509717e18669af21d6c8834eb1b921a21feb88c8ac6d49790ad98a16e39266b0a35219adaae2acb2e2c656431c7fb0a1633a5910ff5e4366ac97162d7b0a91855643346b54b5e56d061c2e466af67f8e15ac2aed797b62c1bf61cff5b419d1c2b698e2e45b45dc23cb689f2eec398a33abd9feb882e4e734e5c41cec7861bbe69cbb8d685b9d62ee5d8e70d117211a6e89d1a925466986c89feb185d44dc7fb92254254c5ac6c296d1630c2af61ce615632559107fac6ea8254bd8d3644ba9a205d8c5986b192a1fec287f9a2ce8de8cbaea17e47cc718f23e2ea4fb4e13e1975d4b1aee12a2e4c33fd71565a5))))
(br 102
(br 112
(k 8 14 0x853446755d0c695e2ba4e8d330ed88b88ad2bae48c59771fe2d616e27c4eaee3fd8d08d0ff574674ae942d896d1e41a6568368f2275810be9862e27f9771710a53458118b0fa0bf5dd9d2faaeab20da13aae82cd815c4c91e513626e07d1259d07d5f432c9d6a45f4a99912b41a6a9ada36ac695d2a418627c27d5d62c60ca384397d18730c62caf5acab0558f65dc6189f31c5cc18eb5afe1562bc598a92340f61d6d98628bf2ac8127c2045f85f8b33ac51aee7f8156c787927c31c618d347c3acff0d996d1872a48b08134cbf54d69)
(br 118
(k 7 12 0xbbac616e62d7b09f0a993ec098a50c0f24f8b135230abaada2ee6145ed810750bac896318b2c631abb85b461aeac88c29911875b417e5584d98e15627c8f62d816e42ee629972da32e50d8d18b1875f422d531a532e54cb6aea186b193f13ac0b52548758be98b26e0f32e49b8ab22c9f89d27c2f6136c593e6389b82fd752e4638639632dc4eaee1420f218a50aea18a26e4592258c5dc9d30d59)
(br 117
(k 8 14 0xb99696742a56304eae611e5f9875dc3246457715d2c6bf96627e5cc2457728e61d8b0a72d213e3e8b9af217231c4f91e0c33fc648b1840ad2bf96627e58cae8cdaea61c54c23dc11a962cceb020ff2cc4784eb82c883fc27d8b1f447861966b495228e27e5b84faa64db2e0a9b565d5c10b18a995240987302ce85c4c3b023025c8c3ad2c58baab23821361e45c987604b4af2b68bb88f0b718b2a4f315321c16ebb95332462ca9962152619a62ba27c177204ff5a543)
(k 8 16 0xa915330c11f604c398b54c32ea991e1531535a48f63c61ccfad611e618af2ac5dc15962c811693166a4c89524e83c8bc9020af62ca90c3564ab15d0c8b165488b1625c8408791922e432eb68549975dd910a932d530d31725ec5dd7515b0a95ada918b5b45b42ea54b166a42ea549a95dd7116d0c3ada34c03ab824f98aba84391f11ec884599708b5b423cd36a49f952c08bd95d2da31a2e454d8134c50c5dcd316e604790619a63626056d5d5790b704f8ff234ab08f2a62eebe9620795dcad18d0c508762cc8aea1fe458bb9a64fca91790a322c23cd35b56905ed3f0f24f8b71a61a6bb856986ac9a27982058b0bbaf630c204bb93e7f95305ec3c91a68827cff205b502ac2c91a68850cff2059119d1fe11ac5840b5ab68508bb969204122605e92eac282bd4314330c6986191a33a204b75741fe469810c311a27c7934559048840854cd3345691a5a916d03e93e5b943324dd))))
(k 8 15 0x74943102286d682a66392a30ce1062cbf2fa08b2fd5304d8bf62c5989531c095384c70bf54ce9196b485a46182e2c5ad2bb98e18b5a4ff1693164e8c58d4aeaa99925483747493a1913a4619521a709b3fca91775f4c59922b25a448874952325a504a97267430c2a5810956442a6c88b7274e90b993a19d2458b5640ff2759109d62d690c31fe5fd79384179274b1992a1aba0bb953205ad03156308f44ce70558d4aa6d3854da9644f50b30c962ceb18132254ce9047cc316e6383857d2ac18e2dc739c209b38415e70986558274e10fa748f30c909d384eb0c318f2acbb88f3d58b0ce8bf38423ccb8f564432e55adaa9ad254866c2dd7709f952739721ea5585c8748b72f2bf98633a0e967415e5b88b3846493a1525e4b92e208d1ce4e87a8b49c25484598655b160b95fc2a4192c09795fcf52c617e22ce154c1f4b48b91772742f24e9c23757d574d3))))))))))
(br 123
(br 142
(br 162
(br 119
(k 8 14 0x3165197329cdb09d5e407d214a30ab24c24cbb2d41811f4b532c05ccab5ac53af24282ec2444090a5594710e0796042156b1764996a2ae2d49d1790fa589a634a25c25cb51af159284664acb3a5cd410b1ac25c56b0b50f20b96646dd4921413a3c8ad1420f25cb4abc8cb854c2ad6b524d30cf156b98488245732dcdb5bc1730892d42e6558d32e5af04eab2c585b8b916abc8fa1a662c9515917968c32c36d4958c1f57312a50aba6a85e4a10a313a5c8489aa31c2e425428cb921431c2e46392a4eaba33a172bc8bc942a085082e467942b98b9af20852fc284cf28c8b0a393b2e6559630be93b2ad53054c4996323ccf1725196a7085f8439a62f2b98524a10cb08333c1964196eb19530cf34cb50a98a98a136c6994ec384382857309b10e6994eb5854ca7574276276508e6147284631795ac16450b3a62c33cd322ccd)
(br 112
(br 174
(k 6 11 0x22cb309d5a4214c896113b1664e972524724d894217236428459a924c89a1aa22458411e4ed61724b913b0b35cd690c09422cd4925408f2142148b0b91664e8cd0851165084e86d1472149913579)
(br 160
(k 6 12 0x19d2ce63c8f90accac228e5dd690b92d2d2836db3167142d2ae20b4ae2254b91b2b7817ece86d199694852e25bd79)
(br 90
(k 8 15 0x518ce8ad1f2bc85e493146a48a49650b92b5a50a4ae62f2142678b90cf28e5f94632ea98be85256b23e1b25245a51f5dcb728e12a438bb8872acd30871562fa679472cd6f02b5792e255820cab5bc4d86c94630823ca71562d62fcd30a39a64d8a116b1791c45947c969292b09660d3124558b32b4cd1872c25c4a38c39715f454d6952c02ee5ac5d10aec92a3b2734592659902159d165791615a4b88bb869afa15a2655317f27649854ca31a6c78c797d2cc2cc638598d32ad6b52433c5f84c96b2cc1321a83b92a2a652c93095214d33e581)
(br 83
(k 8 13 0x31c5c969066a5e181292429b6b28b998f19d366b486685c90a6d83e44499a5bd7d54c63c5bd2f2eeb081715bcb91622e62a651942428699aa16e4e834d812b41562e8c784795a6d8b78792dccd5e45cc0a12ad731735bcb70ab34c334364b798f34c2e4a336c63c5a53b24c24c2fd7d0d363c1b2638b79726daa6c385089798e0a133454c912fc5ccdb0bf1812a66392617e5fcb78e18bf31e67c5fd6f5e416e5f93f2de085164d962c60465d6f0b73348f34c2926685093a2bc274d92cd6b)
(k 8 13 0x1c32dc594585492acb30978bf2ad5304392f3345b8d28b310a1566697eb982fd8b2de10e5988f34c15e27c4d8558a4962204b30cf0ba5099a0d92cc23cd318e2849d16f2e41725589d136284d50a48a31f2508284bf19428c9b1b72de5c850b3a4286685c9a656af216e3642ca5b8c0b1e18e302698275812cd6b0b35f5490bf16e2cc5ac2dc2dc63ad62d65fbb22a6ceb02cc85bb220d35ac524b596e3325c8c0966b0815a4eb0215e14631ca10a334a16706ad2b320b72d6a4b025f8b921451c5584e8ad2dd6f5e499)))))
(br 105
(br 188
(k 8 12 0xfa42b4a2feb782ae47cb936c2ac47cb719e45823cab0eb2dc8133411f22ccd2c4214265810ab08f1564084d8a72c4cd1265a84c8588b508b2e5710668b9132d89691a51e48116f0812d45f4a713233e5bc6791616b16f5dc810f25ba920fa17f26c7957415a3c83348115a19a58a920f22143e9721762ee51da52ba4cb326a849842842842afe398d28b794e2cc7d2dc2fc1021163997e29c2d65394d1f4b708b0fa0fa4c9664e85b8675810479f23e90a0fab7849aba5a85c45c41f481355a52de085694b78b78fa5b8ec8bf9aa5355d2e4d9)
(br 89
(k 6 13 0xc10604b78fa10a4c8b79631cd6b1772d65bc5bd635042fea384e87d5ac11ebb932ae9b25b8ab0d910a1720855accd29c0cba9a3e9b23055d16313aa09b6091504cf)
(br 143
(k 7 11 0x24c654a0b661635759754c302ab8ca97b5bc2b6d296f504354668c15743344598f1265a8b788b2ba4c85a8c11724a9e616f5dc5dc5ca821b20cd5dcf3574132aeac622c638ae92a5b818f1e4cd0ac9226a85b89d364a70a6b2e2b25847d1692e2296b094e0a72341e4d50b0b325747d12a275412e4db)
(br 197
(k 7 12 0x5f55d14eac98107cb0265454d8715909f97f3745ab0211e5dad617212a60aba4987c97106e92a14e374f904d9f25a95d60411eb097207caaecd88b2e61f2305810b95741226a8d295d2e47d19917e2e4ae932ac90a1f21532dec394e08f56417e5b8798db16e53b020d296e53adeb5816e4b9720fa4e86093613a14d2e47d29c2dc995741722d23e91614e1f43ccb920422c9b2d4d9)
(k 8 16 0x5c8c105a95a5accd594302b59b2302ab861c136c799f5acd919a30e5c4be9aa1021a44c95aa486a8c11b21721bc4aaba2d65745dc05912a4296eb58bb0792c4dd0a4ad6568564f92e41a55fccb1726c8fa2fa204214f90c78b7126a49570ee478409b25ab5e0f96043e491149334264d90db1a55dca686a8b11823357d19754c334d2b1ec38668558bb17e4886683c9165687c9821366c8568c11764c8a48a49aa3040e65389b3648f031d7f14e0e631c40895374b716f16e6a805bb4a429326e9562de5884c8dd1625d82ec912b47d5ac17616e6c92205b9026c8bb26458a8216220433433c7719630249ad21824c861cc790a15623d812de7c84d8990a39367c8b787d204d92d59d)))))
(br 91
(br 210
(br 110
(k 6 10 0x5a4508264f904bd732645956f524b197161c0af264509f227e5cc79ab215a2047cad25c40fa7984cae6a485089958d6b)
(k 8 16 0xb3215730bc90a29a66972304568b597f0196d78fa62ccead22ce5ad9908112f5243caf215a2f245ae20af5ad595cc16ab48792b22e409d5dccb2e64ecb5af233a5e4db15d16aa484bc8329261cc758cd502e5732c66a94133c0f22245399a10a204b18cb2d416a668a1132638db3ac1771475945fcceade5a42845fab6574a32d6d184294714d2dea08a70bf5acae8bc9670bf5acbb96f2ba4c9662ee35e65470cbf99d5e46bd5d59c5dc25ccda3e63d5b06f2fe386c7ad60cb11eb38b39af3165fd6b19d5e4674bcab6c38b58b9182264ce87598b3362f2c394eb79e62f217ece95d0cc8f9674b50acb3a53812f1cd9d3e41cc9f0e6af2408bc8732d6574b32642926056b16761cbcb6a167604b495919d07cb3a4caf232eae8bc9aa13225e42ad62d65754d1f57316b29a0ce90ab594d1f41aa4096a0bf9aa5348119d36c534b350431c284631f20979362848118e518ae96b2cc9958cd9))
(k 8 14 0xb581d66cade574b596608b2ac16f22cab20c57422cbb24c33457897916658428318792ec608cd37422c499b2116574bb96b2cc3642755d182166488bc99a6045e4c5ade06ea82419766d86d9d6b984a8525732f29d8b3016a6a9765bc831663b6b98254d50b3364b9ababb85bdc30bb2de5757330e2debc9b635eb5ac60a710a33ac095d3646084d98e37429c574574a728c5d89d8af32c176c39ba1ba75ae605e4bb2de6a89dabab985185bd735e45cd5d3648316b0cd1aa2feae8dd20420cc704096a12aae86ead65d86c8cd2ba31ceb0ae8973646e946b185a8dd0dd2d6658cf0b38a52de605791811365a8a70cd08b136c096f5acd9029d81364b5aba79866870d472de1d6b99631772c6ae8a71775acd92cd7b))
(k 7 13 0x5acb90a7176304eb0cd0c796b22c2bcf9097af2529b2658538ab0a32ec3cd6b3742f229a5c8b322c5a99e1e62c60a532c579e61824c8c70f32cc2ccae93e6c82ac588529763e8b19426e82cc529b2679361794bc378cf0970ab5ac6695d3ccd5)))))
(br 159
(br 160
(k 8 17 0xab17e2dc58c36d672f447cc72a417a549a62c66a82dd3b16a18a7a8a597a16a1aa2922d4ab6dc1266d94752c29234cb51c22e462b4a312149276558699ea254d511f2766293acc8a396b1b62fe75875b123556f5a42dc47c6245c9b65e82de6da3e5cc9d8b99d66284ec6398a26c31cb70c52deb49aa0db2765c89d9733145acc198e7082acd30d32e46244c98a16e3ccc70b9b825b4d52d42dcb985ca761892f45cc6254923eb789db326d8598bd34c16f47c9d9b6132624bd314a957413a152ce8b32dc52cb18c18b495d2e434d6b19d58c2dd6716609d624c5664284538699723262e45084196e4d85089b314d50971632a4aea6e17558ccb83156319963d895bcdb023cb934c5a8c71522dc7585494216e6287596605b92e2fec9ab2534ae8a695d60c2dd5b26cf316d0b75d436cd52dea385b4a30db3541065b8bf15d2e5994ecd9)
(br 174
(br 197
(k 8 14 0xb75cc6045f85ccab3546c926156364b99661a32d21812dcc72aed083d4b71bf16eb9b1a69ad630653460c55b123326a46a5690ab5642d2c091f6249d0cd96b34c3144db066c8364c0b7e1ea1366c98169c302b596e1ea34e6c851b02b1826c9d17a1421812854b2a46fc5d4a128c302df83984d926d7982146296c0956c18c683056960c5ad715cc6f06c91f52c1eab8b36296365812ae29ab980be638ab9811b2c69a626d6b0b8ae62ac2cd4b60ca736c60434c2ac608698ab52d817046059115769468d6d51c1a138460cd517336d690d50b49c2648182b9ad26d8d924c0b92ad6d0c1ad20bf2ad73384a30d91a328c0bb3540deb49b61466cb5e66d836253b)
(br 155
(k 5 9 0x17e7986296b2cc166708b5ae6558b88624c08fa2e659b3669c34a624cb8deb18799635acdb)
(k 8 15 0xd930658cdb11f5ac16a2c66ca7632659c4ed8316758cdb62467c36ca304d9b62dc698b3364645635642ac0b76bd630e62fe18ab18a734c34ccd95b326519b609b27c558cbac63ad8302e275952c09ab292364f331c18247c3d46098eac831d7f524306a496a29232660d1f276c4869834c9b3cc9d869ac66c9aa0c91723843646d8e119ab890a181324336cf9572e25caea15605fa76559833846c93218a34c174b919207d724b89b22d65a8346ab870956c297f2ce4eb1216634c55c4ecc52c659cdb0d32e64ec66956608b187095660c364f30d919214e26c60c952e2548cd11f2ce5c8c51826d98e2fe09b276558c9a3eb596311f60c3d4609572761826c98a306315730ab59c2d2cb8448c16249511f1635b4b98b698ab89aacc86986bc59b8e55871cd32c63261916bd6369cb99b60a72e675b361730de58cdb60c1a6e396916d3ad470b28b6b06564eb3cd6f)))
(br 181
(k 8 13 0x6447a40e62ecab1a6e0b1606962cb88558c726ec099a0e0ad208b5a4699562d2b8b162ea16eb498e4dca90cd0c76046057b0b8b16b49b214e0559a61324998e6e84c9aa36c2ac63cc08609ea6986947d36c9d08b08b2dc2e453853aae2f4d333429c7987996e0bd26c604a70852e4b79a60b731c34cb926e5bcb3365590d50ac9326985bcd31561a63ccc71b6c083125bcd30c59a664b025a84dd8116f0db4dcb30c598e16e6458d2de699b20bb0bb29a16e2ad812ae699630f517a1526c966c58798694d362d6f5a53d06c85a8bf0b72cc66b5e0a76d45ab4a5cd990799b22cc2de698d905596a16e2645a9a663b5e26e668b79370708d31e65a98ed289bae6c0834ccd1b734a33434a478b533a334d56643cd6f5a549)
(k 7 11 0x199594cd524183355495a45b434d470b685584e9b22de70b02a39894f43cc9d8c099951d650b7ad26642b45bcd916f5a56518360431c6ab12a483cd3d0b48d516934d312ca2dec0a8e26e5a45ecb99571731b2b296366549654b5))))
(br 165
(br 160
(k 8 15 0x9b2e4664638698b388fadac497a548d986a867b5a23d471530b1b3259cdb1535dc34ad886db12b78b788f51ca90bd11f34c17218eb38b336ce10e13542c65dd67057b66c298a4ead21b618e3326d9691d6628d30d30a11972f4db2a424c152cc96136ce1153069b5aa396aae87985994a27c294498bb9872ce2eeb89b30cf58cdb05d27d990b39b3664b6a8e07b2ce598294b35dc26c19e69aee1c22a462b06326b18a117759cdb1b306791ebb859c5095213e6295e7998e09d14222c5398a51c4f8bf86293e6d86999e6a8b6859ab20b923c628a114e2ccdb023cdb58c598af33c5b5475bc0a114e534db19631a664d896f08f1b651ccf2cd7709f0b32deb69d62fe33a2cccf58c64db354cd9)
(br 174
(br 143
(k 7 13 0x156cb9a61923556d05ecbb3545481a6be9aa5a864cd33043126289b31c62c34cd532466a4615626d8304d89f0d329c578a99a72cd230c713ec19b20c119a5b4302a9952438bf97d18960cc9861d230c738ec199369c69d9726c24c2faa9b2e32e15231c6c8fa29cc51691a70609b291b1265c9b0548539b2df9675b423c0fa498a7156a98624b89813641f4c769cd362cdb)
(br 103
(k 7 12 0x8f0b3149284628b487f2f4db157142214e103f93e2842f49b07f15226cb31992bcd90a10e12a42a49b0d52bc2cc2cc564a39725c58b1472bcd922c11e5c87089b2843145e8628c192326ca112a6085c9631533025248f1535dc2ae5c90e2fa4dc9b2a40632a469aee5586c89b952578de1ea0c9172c592a156598234af0b958cc59b23146a82e4950b098e0ba5c9660508932ccc760462cb197723c3d4428931672bcab384b5)
(k 8 16 0xb396d15651c664b69e616d314d50c51d651c51ce15845dc26c6c8599c29182bcd905cd6569cdb0419b61b67982747d16a59aee0b95dc2cd8b181585830c52c262cbda464f8578b334a34d476bc1b69189195654c14eab9e60d5a46bb83e9b654c7996613235a5a8ab51c246c49a90c5564a49420bd156698ac98e1e6152a39d61b23044e8a936c2a6658cb95336c32e6db020db3cc4998e508cb8f315336c9181c25597d1b654d971816357715916a5a4cca8e59b8231a34a0b3604e151c48d890c4b7e69d776bc2acb1ace1662fa798930991b2355230f32acaf01c250aa675862cd90a73acf304d9b233462ca998a28e709663022cc3143145c879364c08a91f4db27d7f)))
(k 8 14 0x3840b09a6bfa8e27c2926aa5e4d823c65d5319e2dea3867afe69989047ade33ce121c10e0de22c4399e10e478b69652c2a39a626c5db1612f2fa49ac604988331c4d8499612bd2f0499534bc9f3ac5dc2a41365498e2bd4d0af59431c2f4d3196a484f42ee9e9a61d6b0b02608b2827a91b125f4b2869a6260b1a23e4c45844d82465d9366a82c2d4a463ccbb97d34c3cceb304584cc854d4d4c42e4ccae2192b287588f9b6246bd86d9a6a499a0c0adea48c1ada2ee30aa996d534624192cca92b285b52f2de0db5351f1492845ed8b5c4d929c5c448c635534f43557516d069a460c748ce113e246bba7ac08c49995943cc918bb8a99d624634c499c23cd811531a63cc34d233654906a9261c22ed2318134c34d530c53cd612d587)))
(br 174
(br 157
(br 119
(k 8 19 0xbe8578bb4dc29a3e89510a156b48759572d26285597a0ab5dc3155754cdb0a6af2624b90a10a70b491e5585592a6485c96e2d65f9c218a2aea98b932c2245a4bd8bb8bb96e1771f4af3acc90b59aa5f8b917a2f65a418c5f9d62ecc507905ec5cd691e4ab0c69564c98a2e40731fcab0ab18c3d81ccab1bc1bc8311e17b2ac9f15e2d254ca70b724cc93842f41f4ab16e10a5d8ab8c48fa5c87586f2ae2461bcb9ad26289188329cdb02c8c52645082dcd519317b354ab1722aea98fa6593a02d97b32624ca995613e5d9922da0c9a9232ebc8fa1795dd6d2acd50de9692ac5d98a07d2ac629965a829dc91571163f95b0c52d4cd)
(br 95
(k 7 11 0x2c22dc3257d62455cb48b496e13a2644598a2d4d50ad8c135464ada1aa6685c828c4597262cb70c296d316d293634a5484f8bd1aa146c593762426c146c484f9369b8d52a6629b23262d4b18eb0b50b512a22c8f08111611e4a90a5184599a1461d628c952da548548468a922c604a32ace1)
(br 143
(k 7 11 0x2ec2ecc516e1891365d8b75ec16e2e49b2d435428c0f2518ad936d38bd8798a317a60b165b9b233254c25cb719218a0c99064096e6a9961aa2dccd0c11a764c2f25c97d060ae65b85495654d970c59992e42f45b85b9b22462dcb927426cc39821565f45c952c48b48c10b3b4e614c585c85198d2a57d6245cca9b2e0a332460ac2628b995317336426c548a31b11b2429723323646ab0e35661cc15b4db)
(k 8 16 0x18a2ce3843ccb098acc855d2330e3842c29198a6a8cc9560b91062844789b0b928cd90c50bb2dcd51d62ac11e1b22ae28c8f2e423c5c9922ac3145c952142254b718718155cc11bc1aa6c8c904e87323c694792e42e43248f2a4152c49763e8b98abb26cb9b60c109b2d4d509d1aa304cb0519923041f4d5314668284c90eb05c92a5198a354e103eb1218a9b89b89f354d92bdaf03e8b936c10a5d864cb1b2e29cdb23c6644dceb2bc3543642bcd53425f5792d215e12327c5856b0bb156479aa11e75856c4b93a1e63645d84e9464f8a91821e65847f36d890b988f13e79b2e6284f9611b215e3ccd55ec10a3e8a918a2ac36ca70478c507d28c428628c919ab09b64f8af3859f))))
(br 160
(br 108
(k 7 15 0x16b173346bf96e16e59c166b9ad6798685772ce6785645b99eb18c98b30cf34d4705bafe64c2dcc983cd1f61d6b0b75cc33c2febb96eb18b198759c645716640c6698a31712cc2f428c479723362b6614b6aee5b8478b714625cc51712ccdb1850c2aeedd96d0759772dc264c514923cb5b4a19b2bc6bd7765c3145b8af2ccf306951c1972c62bcb72842e4a911e67ade1733cc3cd6b0c551d37064d6d193705770315ad5fceb16d58d53)
(k 8 14 0x36c64d471732dc2a65fad631c32c142b797507d6240fac4a6e6d8d32f459c33c6d9695cc659721771a65ad6f2a68f815e558bf0cf2cce10a48b3384c71d632c3d451c23cab19e5991f34cb51971772dca387054923eb582e51f5b4d50659320a15acb911f15316b5a4c48e21d64c94d2a43d48f8f2628c487a85598a2ee8f9a611f2e40b61bc3c98a5b8a10c4ade1895bc8916f10a5c9532c25e8c485098a549b60a9a3e6984c847cc71e4c50c716b58c5a83cad2224b73541426d84786d942638d79730c7284b717359c31c699661693d4c53849d))
(br 155
(br 112
(k 7 12 0x2d4cf16616a2bc5ac668b505092a5497e17b316378cf0cf26cc718929a59a462e618e2d69199f524ab17911e292c98cf8e0afe62c2ac57af6c084d9612cc24d6b51c312b78adb3e136bf8a3b162c2172315ad32e5ad730b59476c4275610605572d65489d146c4b462cc6256336c65c65c4c8356d49976fcbf98e1b2e7b02132cc835ae09976c4364abbca2ae29ac08c0afe6386db9ebc873d7958553)
(k 8 15 0x1813646099e5fc9b48c060b0267936a396b0d919e09f3645c4cf0f35ac534b58b1aa60deb89b6cb9520578b53545acc11230de3024f89309f2b679879ad66c84e8bd1826d93609f1263ccd90f35ac2ae4f8ab99e5bcb196b36ca962431c15e919763cc142ab8f51521524f82ae4eade378b79826d8b508f1e654ca39d63345641365f8af1592cd230f35aca984fa8e11e16b5bc6f09f11e58d8936cd90b915226c3e8cd1aa6798a0378a1312564a32c26285c8ba989284bd0379b62acc90ba9892f45c854ceb1766482f2ba9892f455c379920de534c536ca90cf28e19ea986798a5a816ab985aa925585a87926cd51653023ac5d8db334ef))
(br 164
(br 183
(k 7 12 0x2fa55869879947694694bf0d19935dd695e43cc50ae62fa1b63cd892f2c386d8bb9a61895dd8747c61c0d26d8f32843122dd871e6478c397e0cf1aa508508a93845a4624a323c6682ee478d33bcb517e558d68c9854b0616a79b122d6bd834d771e65ad97255af0bd1c21b634c7984c96ee4823ce11b6558558c70950e12acb533cb3)
(k 8 15 0x65cb71763921763c8b996b6c46d1770bcadaa396b2d45fcb59630bd1a52dc5fab66bc285731231b62dcb5b0e6c8bf98317b48c67d871790f30ef48ca15dc47cd797f091a3ed289197733ec3ad618948c5f97f1b635e5b86db4a1b61de91b0eb198e0b50812a4558ac99a2d62d65a8b58ab306638950b761cc91c2428a38e115912358c3846bcc39b2b598e4c8cf8c197705aa8ec99732ac55c65c6bda123e2dd6b61c4a9aa2c612355c3646387996a2dd6b61c23ec3956c4b3217e31c3d43d4d32d42543849d0e11d65dcc1952648ab870ad62f22fead8f52a40c756c67d6b3849d0c9ab664b12334142458b585091f5ec3859f11f0bf26cbbaae4e81bc1f5c12745dd795a416e26c9184d9a63cc2b6408e13123cd771f4b53557d0d305baf66a8bd1c233428e708cd2cc30259859af6306c496d05b8d35b51f2d561))
(br 163
(k 8 17 0xcb1aa3343166c96e1826281b2c28f233e594595850e0b16ab91e332bf9a65ec3656d06c5932d4758d398b2a66c97b1931b20d569467c33cb516f35e66cd923c60cc5993764bdbc67a86956f0d1b4acc98b1a532667d7d1a3326d7aae36267c66d7b6b5791a73260d3305d905bceb3165eccf9653d5796445f4a9855d792ce0de156bb85595e628354c52f24d82bd6f2a6598f23265bc1127a8c50d33643d4cc9363565a9aa5341925a982d6861467d7955c1eabc96d5dc5784d9773643056523d690ef0c92da5e8cf9af15e66c64c6bcc5b4666cef08f5b5575841a62a6e38cfab65fcb0ad2364585990479b2c8ad611e59cc88182e093a5ed8b0d31de0ef5ec51b161b162c5a9a72d2708714e1664ab1bf2fe2fed18bc9a319121434c55932778c5ada1695ddcf54c166314af0e11921c24c862c950af314b53bc3056d58581)
(k 8 15 0x56cbf862469b3e302c397b1792d6bfa4630e5ad770b59b223eea8c0b7e32266b062f6306bc989322b382cee7869a3ecf8eb1593625c4c0aeeb9861cb73225fcb3ac616e2a456433ee0b021ea47c47c9d5a56b1731690e0ad27a952b385496b55c2148f99a0b917e2cd6718758cb88b8ad66cb162f61813bcc911f302c48c49721262ce579c223e59c58cb39962f6b998a14e0c55cd7b3356106499a18b1817057f1661b25f9c219a302648ab9871a95fce12a431abb8cdaae336bf84f8bf61cc5163187352704e7b162c61d6bcb4e0b9af2c3aee55cef0a90698cf19654ae63162f2b986ad735c4b9075ae6598bfb3623ec88b198b61c61cab65d53))))))
(br 90
(br 158
(k 7 13 0xef19631c324cf18f28e5f41f449887324d30bbaa6708cb8b096f23cc58bb064aa61e6699470a991e3bccf0930a94ecbb953385810c90758d33258128eccb460a938432c69865a76c0b0e30231eb485298f624beb1a1e61922f423d69060b02498b49e6634c49a6b58b48b4ade5245242a56966426c5487589b1a64789d604d9)
(k 8 15 0x6ccc49952dab48709990e112aa38bd070a8e7cb02146b787789d9c234ccd0d52ec54c9d98913b5ec2a67598a1923e4334ceb3270a6e1bf19a654382cab26bc9892da15abe84dcb78798d52deb88b5a8e624d969438448cbb96b31c0e148cc7664b788f99d58431cc399d19d5f55309196b6741c2ca96b5e5370b18bf2ee518519de2a651cd90bf3ac19f21c5e87a932918918bcb1e136a39262c635ebb99e6991ec0837844b2e0d31c2c3b82584704d51b30ad5e4cb91f6542c269864c9319a31e679472d677823cd316b26c5d9aa1b30de152518bbb8247891b2e382b59c2ce82deb58bc879ad6be95a2f25bcb58bb355a504991e075aa6479520d9b46a9b020cf23d6f1aa31e48cbb5b56952454c5bc6399e0c924c2e4638c0aa6679de2de19a11e31cc913ea99d60c92de2e23c8184ad2e41e463c4982b55348c9d94723ca95a4e1069b2e2765d97535531))
(br 181
(k 8 14 0x355713643825c4d52f266866aa60cd5e5690d91522ec34ccd2f2c581772fdbf1b163d536054d0bf1e66043cd5916f36c564bb4dc605470d51b634c1a6ac836d590f35bda53626c84e85d97d30ae18a90bf1a6c5829cdb0a73cd6f5a418e274c90d30479a64c9821c21965485f9a66c85484e9821b617e699b25eb029e8708db0db1a6a999906497d36c324e127436c698549c2638698bb35413a698f35bc136918639e61cc33acc91a13634c34c4d97336c34c9190e5399a18e1365786a8a932c32c26c8b09334cbf0639e617e498db1a6334a736549)
(br 76
(k 6 11 0xa49810a694969427ac4b32246534a986993b4f58161c3147985f8638c497e918f31b3123625a55242943e491b02a6854d814ec354a996f51d7904ed814f4c1)
(br 83
(k 8 13 0x32e5f4a9054854adea9a621612753b5a43845a4b98439a611e2ee5ed1f14291a923669d99a34a2a6a4819a2854931c4f5536049d9b227a31a2a636d3d2922a64dd752a43541495f56936c48d3b2ec34c1e64e9612a6b489e93b26e32ea9952c08c48a90f34dc534c5b0236618e918db31e5dd4913d11e27ac099754c30a6298b4ecd903acc5aa629247c5dc8f34cdb27611626c1a6a49611366da4666b0e0db5341520ad3025496f54d310ad0ad2fa4e8d29aaa4835613ac099d1c965d5318e54a9ab4814963cd326e4ecdb020c70c8f36ce10c39b620cef0c39c336c45863106cb8cb08d10e69aa66680851422758154c48cd52de335490edaa61f2c08c0a7617e5cccd53426c62c7589b36c62d531812de2a4f31814ed3736579)
(k 7 11 0xa68678549c21b35845f54907319d2925496f54c54c302a9952a69a60692fcd296f3556914715327c0a951cd32a6678a9a7609b33c638af3cccd0c51e633c31c578234b933c33cc08c7aa65f8314f30cf5cccd5342e46a9530d35bd470d518e32c35448d372f43546787b18f6cc4f8932a651cbf524d9)))))))))
(br 145
(br 165
(br 152
(k 8 13 0x2ea1361366985595e2ed6d03d58b10e55cd31c2b88336698bb21c3bc6a9360588d55bc6fd472acaf0c5afec4ad21921532ac5b4d516f2ae5b42bcd5324f105697d2ae6998238454c3c4dc98d0a5664c0ada13eab99a1c2354394b30a49c2354524e530255827c9b16d5dcb19761ea47c5d45711f6345248f8de1772ac64b022c6499a65a81534f58129a1993c56d34c3058d1993549961c15616d33cb93c41527898a152708a485f49d15eb49aa1662ec18b1a45599e578624af136639ca2de1920ad634ab97734c354c73c460cbb8708789aabe85887a9b6384a95a4a70a12fa608c68cc985199354f12642ee729811c55a49a8c18698d52b5751772a62ae33d892e2c687284d8af55c60c6997147c0f12d24d9aa2d2a9977332a48788e51a6c0ada2923845a4d516934d7d2d579)
(br 154
(k 7 12 0x55c5dc55d5d3945bc4f99e2de2ee2ccf13442cc54d492ae24c2ac9e95e16a292292c382cd79136284264b5604c7149344e50579872a615ebbb0233256557574e10624d117f5645b46999208d2cccf3c46245ed8b0698db192c4aee2fe31a305775655d0678bb95e0f65d9e229a548b386258d5fcababa1e22a662d5d68c1a23c4bbb62c3b02060afa5ecc5aba13a13abf8cf054cbd19e698d13058d5e4f5)
(br 166
(k 3 4 0x385810af364364f5)
(br 164
(k 8 16 0xdf833ce564d790ae8ae98e728ae9b2bb8e197b1b2bf8bb9a215e34433a68afe11e2bc27c47cdf92f6cc25e388558b64d8af29c2cc27c9b1565ab0e1362bd5d1b10b318ece8ceafa15e6bc36cef19d1995b4d161c674cc96d0d518e779a72faaeaee18e2eebd9571835fc2f4568c715e2ccd1564cd0ef0d11a52daae99ab186982cca70d32d5870bbada3545ecb4afa688c398918960c382bb8bbb5ecc9a71775f4ab85dcb330615e2cd892fabfaba0cf1935b4f12fa2fa6d854d872fe16a5a57734c2da22cf12d26a8d95e4f5023cb35dc16ab68af68c2b6bb8664e55b44f42eeceaa634eb6847cc72aebeb02c382eecc8355995b4e516d2fa2fabbad22a65b5815e40b497d5dcab3bc5a41aabbafa584af17755c2ac2cd610b55f57f574e1)
(k 7 12 0x2ca5746c8b2b6216a1b12a46389d0932d55d053ade2ee598153312c0b16ae99e6c85a8bbb0230217731c7b18926431c8f059d892745aac23555d2bce1034d7162c1b2b8862577635870d916f54cbb8362b79a62bc1772acd33bc62ccf0cf1666c96ac08c498b5a45dc33c2d4ef54cb48c5aca6643bc352479af5dc67862d7b5fd7117f06ab16578778af5dd89574f5)))))
(br 174
(br 154
(k 8 14 0x2da604c11522f25e84f9ba1b67282746a57d09d5849b9ba5e4af1612f213ec49a21520a33c4d11a927cc905dd57276648bb85dc9d13d6a4c918b13b29ad495216a1ab2d4c9152a9b022761615dd5713b604a9b3233a0a366c28cd58ceb3ebba760a6b0ec597754d7938414e4e8bb8ceaa6c0866c66d8d16f31d9d302336ab82ac9d0c73943c4cf0f134589068ace1e2ab8bfa6e4f8ce9575dcaf0ab95e15e9b89bafe2aebb9361e21e2b39372ae9dab21592a65e8bc8bc9322b25e98936c31431499384624dd04dc992a6c0868af213766ca9a9a07d2ac698c503e95611e6999208f54cbe8c58c54dc1b44eca32ac4e9b6c4952034c7d3246d95233c4dca99a24284c8c518913e2f4cf01662b95b2a64c8a334cc917135212e55c2ec9f0c928c224cf624264ab84c946ac9a2788634be84515b1a4d313e0a327cd10870a3344cf304f5)
(br 164
(br 122
(k 7 13 0x2763359f2fe04c9a6384b517a31230e5a85aaae0bd2a414654b12bb91e1522d44494d33437436c50cdd1a6ba82ecdd6249d5f415e0ab14e5e4d35dc599920d35d4bd04dafe67826ccf1664f9e234611e27c6857b0c916a1ba3c44e8b52ed896bd370b4aee17a30e6689d67c2ec55c8f0bd9764f8bd9562dc55c16ec3af6578d96bc2ec5b85dcbd3c429cd910abc82555704789b2ec27caf1692dd8750cd5)
(br 112
(k 8 14 0xbf16b2ac5e45b4b1afe26ec3b5a2c6664bf9611875f4584beaae1ab6045eca90c758c31c2cd81274604b19b29bb121de23c598bf1a65a4c98a30d32d46245f8b35f42cc365ad30e6043bd6b07b23cb99af1ad1ab2d658c7b0d0b5ec4b3216656cbcafa6383346c8bf67428c23c5a4ef17ece96a0d92fc2046689513a57966b0aee0de142638ce83788b284bc97e17e698b48cd04918e4e84e8a1364b70c39772fe4d8ca9832b634d6b0ad936478d12d431c1a12157b19a1425dcc75ac5acb50895a42d48f2acd5)
(br 102
(k 8 14 0xca9ad157684192c399f0c9342d39d160c2cc2ac539a60af2042fa5857b6849b17d2a41695842cd7d5ecb71bb0dd14e648789a72cc55dd10b4a3ed0ada0509af2c2675a126c29cc91b677aee0b351c34cd08698699de64aeec085796d15609f50cbb17735664cc396e0ab5b4bf1871b6cf85dcad936778538af13e2dc0459aa40b3a16ec384093e4d84f8bf2ad7b4ec55cb98dfaf62f65acb99aa33a47d7f19f28e5fd831375940fa6a8c98e09af664d3aea6757756467c638bb85fb4e33c23e4d861c9b2ecd55ec0ce9363e9aa17b4dd6569467c47cd55b563)
(k 8 14 0x2ed5727426c2dc9d31c142789c95ecd519216e31cdd0ab855af6508bd1122ae4c82cd7709b55cc73946886049b8675895ac9b0d52dcbd9b21b63bc2dcd917b1b22f44f8990b72ac4588f94e6a826427c8f96e6a96a1952da5a9691372f66c86a9ca13a6e97e19f17e6a84a9e21e24f88f9ca5d81772ed7b5f4b0829c5ec9b2ec284b7026d432ed9f05089bad64d83e91e1325596a6a85a8dd137394bf18717e19561cac9aa2dc9b9b217e16a7789b9ba648b09370b7354d12bd3b))))
(br 122
(br 180
(k 7 10 0xdfab2c58c0b12b383558b61c6b4c5afe1aa2d6c5aee30e2e21aac4b3e2cebf864d67312bbb321aa33e39ec5b1216ab28304d31b6624624d55dc33a304c491e1aa62435469aeeb584a88f2eeb2b7e02d4e1675771776245dd6d6b56f)
(k 8 13 0x1b61524f9651652e43c57706496a6346746099ea9834d9f66427cb29531c233abb9b22de30419e608d56343046e8cf1aacf833d370c12e46aaf615205734cb90d33746083044caf66a93a08f08f33c5c9c23322eeb789d1772e4a99a65a8bd96b16b61c62d67153172bb8698b7166166b5ade2862cdd919931619e9b953604d96243245c8a91b2182b28b7862d6f2d6d8850af62d6cfb121472d64d966c886a8dd07f16f5ecd319d1aa788bf96f2ee67cbd9460dd2741164e9aa1a61a64e97ac68cf869b1a5ec4f8c499e1436a4bd99f1766a9820b3302ce8b3b1205b936ce8b35ac3024f9826cab21922a43246990a19e10a5c8af16e6c85b8d915334c679821de189324e116f0b96245dd9918d54cd30c49c250c2d6409a62dcd92d571))
(br 112
(k 8 15 0xc48bb8c91325a83549d11aac8638c485c8c954c54cc49325a82e40ba5c96ac49420bb98754c67c5ed8b4dd892a45fc508c49533bc9d0c913728ecd8b38b3b1661c33d376241565aaee57b0218b5c419d5ed892ce312b88a9ac6d68ce97f2e2ac85b834d6f29c578579662c20d5224e4b3a14262cce8db1362cc5bccfb56c48b7ad2d6aee17f24c5f8b794e2ee19e9b97f26c34ab789b0cf2cc4dc1025a96658cbf1611aa4dc5995ecead62c22645fc7b18b17b4dd890599460b92fda75dc61d53604d906a8b50ab324ef0ab1b216a6495e0a12ce4a85c9ca137624624c09725a4b51370a323ca90bd95267cab2fd3b)
(k 8 13 0xc0831ca13023543026e8d5264e518b1de624754b48b7af6b298216918e6a83e9de0d53bca19cace816ec4ad6302bd8b5a866c8b0850d59171312bb9b22f61b22dc624d307d3bd592dac085bc305a5564564ef2862de5ed89594b905f9b216e1ba5e89b8dd3045d82ad7b2da5f827cd9152648ef0ab394af09f17b19f176a195e2f65f85796e1722d2bb9de6a8779b63165acb199f18b0bf33e189355af19f365375ec5842f65f8b736464cdb1893546bcceac6bb84f86c8d52bd8726d3b)))))
(br 152
(k 7 13 0xbc8b694d09b0c7176a69aa78809b31ce506396f394e102c45c976729aabc8cd22c36c2766d8a98a916f21c31a2b4ba952bb9a6b485bd9535419d31ac99a609f3266a97629a639e21a65e4c108d11f34c286ba88b27ccd29c5bc5f8509e20e12fce50cd26c3543557731c4d426ce509116d4ec13e2c5491262649b09f2ee59543354bb1850668a954c63ad2176334d50bb8cd355751752ee10e66ade6040cd3844c91e2758d34cb5)
(br 164
(k 8 13 0xf117713e638c916b33c2ec3c56b354264c085e49b5ace5143344197354c093623e2ee13e4d976ca8176bb98f5b4db0bb88f36c439a60be9363cc354d35b43cc5d8d35dcb50af0f12ec5b463c67987354bb9361bf2fc5dcaf19ebd8679af0679aa6bc8f34d6b14308f34c34c2facfa86b69a26689b8c71aa19331c5fb322da694a90689870d56542da4dad60d35ac58afacc99a08d64c29ccd29a6c8638bb9a236414e638c92740569a6be91e2ee638c48c498e54d6d17d274b50a716111f54cd30b126ccd6042d6668c78bc97ebb831c6a8d164c0db5dca715e0c72d49b3342f2a6952b6863ccaaa609b6fccf8e0aeebe85aac22a6bcb02b49c21815345acc386996abe97516b0bd0d114e5d8cf3c4ba8708be9a65a86d8538b534c4d99a4781e26897d67c34cb51752fa6786a95ea182a654ad21a633cb51b21b26a86a8b108f33c4d8678bd34cf15e4f5)
(k 7 10 0x2de34427c1f4a319e7885d8bb9a2728b08e50c68c695e394bb3c53b02f4d31a2c08cf02ed6b14d29cc91890bd34c578c696d08d5c4694c6ab25d9a2789ea1a216b564c73842740d33e5813322a4324c75b42b5710bb4ecb5)))))
(br 162
(br 109
(br 160
(k 7 14 0x344bba6a26c6c8e12cc364488534d9234728534d910a70852ce512a4e83cd6d26cb9065d4b6cc6cd35136638b385ca764d4bb07305f0e652c63d6f2ba5c8398574b323c518a71672acb7aee15b296574b926c17cb398e05c8469a247aee5d9a60cd8d35fd3f32e34ab38d9ae663c15d0dca9ac6b6eb998f4ec11ecb8699a369468c204b990a2e6aeb6ebb89d83869db2eb98bb9a65d85b57309166c3cc5d5a35dd6f15b26cb7)
(br 104
(k 8 18 0x16d773cc518564354736ccc58d98b7b16b28dbaee0468814eca3166cbae60594a98e648853854c9123d77132598a308f2ec1692ca2d2a99024795a122534066902b7922b296e13212246866ca691a14e6687d08f11a5685848f0d297d23d572debbab20e615d204a70a70e6598a3175056aeaa5926a98598478a585d54b2b4c38bed9831e5691e1222346694e2dc51b160ce2ae4096f5dd652e4d30668bb0bb3365359f36e5bcc3aee023ca317624c214a734c29c8d2e42ba5c96f2dc2d25654d24405b214b71825283382957716e4785b93e66b162ba2ee66ccd1532ee518bb1535bc62d4b21c342c39792fa2d232edb851b3e61d730b4b6e2d2cfaee9da8616e132598ac9222b4608bb8ac96e304c394a9a80d32b4912dc169534910b711e569661652dc3025c9792b44890a0d61125b8564d32a627c8f08929429a4883495a294469661662b4a7334e1)
(br 174
(k 7 13 0x34cd51322ee31cd91771b25b86a8ac96530461ca1a765dc9b08d0a5a8634d591732869d8508b714eb285cda50449971f44d9a62e6b6aee1a614eb6aa66686ad770205734ec5ccd596f5dda501bd4d165565a70a729a159534b3b4a65d7706aab232ea68fa2ca2f26089d2642ee69d4d1776040fa2658b65d5334c36e69c28d3b33eb996f0bca76c386a58b52d431535b4b9)
(k 8 14 0x336a58bb26a1c253466cbba6ac087285b5a72c2ccaca1762cd490ad14a30e34c4ec8d2e414adb8ad936384664b921454c3946a97629acdb9226a2eea9ade16516d66c5d1ca29a3e8c395319f66c9d0e52b416e72ae6c08728bbadebe821c21ce154c5b4a6b1626c6355918133665d650708b927472afaa5af22da19a6c97116d17150da90cd5a46043844d86699934cb909b524b4aca2de9a81762e5435a45cd654ec2dc4d850cb896d214b91811532e454d6f296728698c73845c4285531814ecd91732ca1c2a1852aa62863f89d94d1564686e45dc7f54c67d435b45b85c87934c50c5293666af216619a5c84ec832ecc396f0235493344c8d90ad13a334b934c214669362c25642e565066acab796e08d13a3359b0cd31eb28c7aee2de604524cd18134d533841325286e92238535654a7))))
(br 121
(br 105
(k 7 13 0x30404c9025f84b9626a8b51b23049b1532ca29a2655d0d2aca1b2a681bc5bb4aa08be96a4a8a99651530b75dd5d2fa1812f2b2824499126ac95a2ee1a51e4489262c42448d534d102e8955345743445055d6944d1530c397f504aea9a5bc8d0aea9a5e45a8911f45683cafa409721722b45889b0ac81cc9711e235652dc2a663ca692e1fcb1344153204ab16eae85b8812d4cd)
(k 8 16 0xa713614a2ee5344594108d29a5749f26c26cb315e6c81f4ae89550c2825345744eac22eebd96e15e574534bb96ea19b208d14d2825b9b2b697214a2ba4682b2ae93e5b8d53045ec5f45f55d26cbf0b69360815ec8d08114d234386b396f504b717d09b574d532c15e468a696e2942864084096e594be8a52d42cc5dc2cd732dc684ac9652fabd96d574cd0bf0c088b2bc668a561c5b9410c10b73355d3740cd5e53b0b490213eac8478bb8e6b284694a14d1cc0ea668a68fab283664bafe5bd41048a9a468214815dc5c4ac95a5c89d89db1e276cd89dafa5c427662c4699a3164ecb959466d770b49612ba9d902bd84eccd2d4b705290e17322cbb96f0e65b8c38b723c4985b92e2ee61c9f0b329d43159056b363042b4be9612644494a52415ac694d2fa2d5794d4d1))
(br 157
(k 8 16 0x18117b2c6ae865d6317d5ecc792e68825d430d12f22babbac66c9460bb8aeac66c9464184083045648534436ebb92f28234a34eae93e6c869d5d394a35cc2862f66c9462ba2ba2e5971814bc728e10851b26e87099ab99160cb9a2b1865cd15cc9305e563364574e51aa4d85b97314a2ba35466829ccd3027095605091670aa658c181385732c64989b2fc0a55ecadb4630e32e5e42bacb9ca5b8d11790d51a263c5a4b714ace9615ed631592daa99961aa27c5298f09f5643342ba5649f37457413eb9ab22fa2f65cd590b911a18d7920432ab98cfaf24985f55d61cd50e52954308d0469ca374930e52956d0e528609f564dd4d4294204102a190e18750c933544f9361462d2375430e558c5a4204cd5cc608264e5102658408728812d45394114114eac9aa065d6314c9712628c355730e60cd25c489022d4d12dcbb)
(br 151
(k 8 15 0x2bc2956d1a258c19a0af344539aa294630f6a189a9732c66385b4728dd1a21a2235632ec9302054305f49950c631265d93618e51829cd52e62865cc669a20d1282b49ba05c9aab98b99ba558a186cae61cab18c108d08d58c58cb9a9a688695632d2504dd28cb70ca97930e1b219a6886894ad284c8c39cab6ac61564d452aa6658c7821c40b1e5a8a514929c638b916319a5b82045299a2b4294b5081234d106693e13ec78334d115322c1ecb51425284d9322e62f2b18bc92e504b73645cc4b8cd0e104399a5b85b92e294469a214a5a8b994b5041b25297709958d87394b3)
(br 169
(k 7 16 0x9a86686c4a732a0e608d2454b34487053af25582054b169334b196a2e4e11822ee5b4d9062c5044cb661ba9a8538dd294732acc70599b251849852a6a2ac2de14e6695658ce12fc2941c9302438dd295351566582f2a5b6665c14b204b962c65caeac61572965c8d1302588d9838979116c58bc8a68ad3458114b2d4b19c263c6fcb78bc8791b3605a70d993229d7f0bcafe2b2d388f06f65d8b2ac2546697d5dcd3)
(k 8 20 0xa08698699aa29a6c8dd21435a5f4d30a72823199b5bc34ccd0d30d30d31aab197b18c36469ae6ae85a94114e374bb0a08b52ba698c10631a66e86995d2926a8419361ba5192a0a72824183cae626432eae8419326586c946728a18b98c61431ac33a5856316a2c6a1ae62c672c810b92fca305a94611a16c318bd97228c258ac95d58c851763663985399a06323c18ca30e6b79a609918c398d332cd10e104294d2e4172b79c2374788cd34c3842d22e56f34c952ac15a294488a32046cc7311a2de5383986c90a4c866b2a16f34cb9a822c65cd5d023cf12f66045ed6f173574d31962ba669565983445bcd90529a22d465cd28ce9612ba534d928c16a419761465fac61b25bc5da865b8b18ab2cc7b17315d0e60b5394830468913444c86a96a5d872936b18574811ca518ab0b72cc871731562862e6d59872cc9f))))))
(br 152
(k 7 15 0x3c4a72f21261b319abc8b534c3948754c39405f34ca73cd7713e043aa62e6bb9ca2ee6689936c0e5354668559c2b696905bcc1aea5a54114129cdb0788c2ad21b6c6a820e5182334638b50e52a4394e16cd790930ab1675e47334c2da0d32ad970a736d7962d5352c4bc34c78af214634c6cc166635b31a6a9897afaa593b16e5aac61b61752a47880db5b4c760ce51596354106aa829d858d3b2d53f)
(br 154
(k 7 14 0xf31566e80bf2758917b146c59ba17728cf119616e7289b0c5152146608ab36d3b0c3a7613a31cdd09d0a32a4ab0ab54c5043165597754c5b9a618a09f28cab0c4b1615b624bcafa17d624bd274274a0ade32660cc705498d2ac6385498b34d5336cf557436ce1)
(br 160
(br 159
(k 7 16 0x2d21565bc2dcb7b1e6d8598d95ac18f26c4b96b2965bd8d09d09d2e5692ba2da574f15640b69366c96e08516d52cb79b2306ae9b67a81b2b096e18916e6882d94d13a6c8d53cc2ba6a95601ccc99065ccd51a531a5c8b997a729991835a4584665735745585c9526d85c8c69ca3c45b47296a28c585692ed3b)
(k 8 15 0x3656d05e9b2c68af02ccc7294ac85b426d8d3666c826d6d5a4db38421c5d52f1692b25585d56d1c75a4db3d431a31caf1ba1aa2ee3ccd33c42d65785c96f2dcd9021d9f5cc355870b59aa1aa5e8658bf3646d9361b232c6896b1b6548ac8355592c2578db31426c6c8ab0b9aee60c624d2b26b096e1e22c26c82d46c9366aada1520c49465b9ca16d2d4d50c38c3ad67989f0c19993265cd5b2dcd902d6a1b0e306b395b664254cc90610e50cb0ae62ac5cd5336cb94ec2da6c86aaee2eeb786a8ac8b716a699560d52ad6b0d10ad9b25b8d54ec31c2acd354c2eea98b31890816644f97213e638bbade073136cc96b07d2debb96e0b998a2e53b0508b4a76628b760c4ed531693122dca9864d6734d770b5b3e5dd6f274db3d55d))
(br 157
(k 7 13 0x6146056119959438569055b6270c3c5835b41e626cbf17628d7b16b06f13e2dd7b0c91aa5843cd7d5dc5f44f84f9aac38548d52ac2eeb0864cb59af2dcc39aa1433557d0cb0f11aa79af60e65599a19617a2acdb0f313e36c5b9873642d42d57d16b61c5dcb59873642dc5f8ab30ebd9aa4daba17e1772dc324f10b505a96e2d64db5e6a98757563)
(k 8 16 0xb59a5364f329606c96e1e255b063cc0d92dc79b5e2ad7757412f2a6538a596ab681b66986d8b55b55355c0d55eccb8a69a6bbaba06a9832ac355875b42f679861cab5b55d5ac50c156aeaf600911ccd52acb0ad69f9690ab17761d5d5b59512f069aaea68a5aa6c086898317b5743065bade55c3446bd5d5dc2dc0c7355c30b367c3557b2ac26c1564d96e50c5ed5d6bcabad61a6a9860d5d2a6a5ab20c1aba5b85bad6b199a0cd5ac354b085856b1cab6b4a15936ca9a9615952cb08d7ad654cbe8c197d2a6b7b022da5dca9ad216b2a659ac6027ccd34410ea994e6d96b55ce1))))))))
(br 120
(br 162
(br 139
(br 105
(br 189
(br 115
(k 7 14 0x5ac5d2a447c3f95a2d22b44c9624d84d84a90a1b22fab49aa08d29c9901ac991023e9a20815e4b495a578778be84dab2568cf30c15a0ab2b47d15d2355915d5dc5e58f26a15a59d6b0992b211f286ac96723411f6e442ab2568b3ad6c68468c996b2ce428b495a2656d0c7baa0fedf8dc8850971744c8fa0fe132578cf59d4d06047d2642649507d23e264ad5f4b9)
(k 8 17 0xa7136428a196229a618991811352fa10a5c44a8a933cb91aa3022e459d6b2c42fc996e4334085534b114d355a132a0d9b7ea6b1e19e618c5a8e136b5af21772e4334c305c99e1366091a2b44cab20d105590a5c86fc852ce5882c4852654d09a8c620459c6f029a5caee3490b1670be5895606f2e43484294d2c4cf1f4136678891566684d8b90b9146588678ab2a42e4992345f4ac9862b256868459c990e55ac26d7128e132c7af212a14e26c7d5a4d52bc2bc5f85484a8489aa5799e17e11aac98615e30c993642bc23451cac94e2b25699a057a8e4d4ac91a42cbb8b89592ee2dac7ac22b242cbb95a5c84693609b17126a51cb95b4172b89472b451ccd2c42bc548458b690a174b9179172588ac8891726681a4a917226a2baac9822c49b33c2e26c8568578a751d793551f))
(br 200
(br 108
(k 5 8 0xa908d2542349912215931e4694d050d4d0a92148d0b3174cf2e429c3454d1aa264c3)
(k 8 16 0x59d872c62c6be96f26a2c659d591752b2bb83445c89511a3544c8ad59c3346a4b495959d630cd1aa264b314d0ab59cb095950d8f05caa65644c8c31472c42c4b39772bcb7b020498c361d712fa29ac78bb8bfb0e1a233c5985c92a2b59f0850812b44c95eb385c9871875fd5317d0ad36663cbe8beaf27784685c92a2cc67c9b33c42c408a69265f4af58c33e13257ace32ea98498bb1362cc2cccf17f2b42144c95eb1ab2738264548b118750cbb95326c2346a95e1791475744c96123426a5c48d1792156d2e42e451d6931e31ebb97d3341ce5c859cb7845ae2182ae9726748d04291a68859c8d2ee33ab79633355947c534568cd0c6b26534b685c85ca9ab385899a15abeb7211a10224c4d88d21426c5d0932b42b57d0ad0c33442a6e193663c3546197e4c8126ec866b8ab8849a9a51cbe972bc84685389b334534b906798f2e470caf39c11a668b91322b4c356557))
(br 211
(k 8 15 0xc11532e40e63e89b2c46185bd610cb9872de5e4b11a2b695d0574d52557d04d84294e2de1fcab5ac146678bb16d0d5224b117e5f48116f564cd171187126a98558930b15bd6b153186ac8b7afa56a920136cfaf23f99735658d7f0cfad60b8a865e4b961c31ac3aa61261365d8b90569861764dafab19de059a9610a296152b38bacf8174b358cb916330c1721b87f26ccf39c0b317150d872fe5dc62d5326c5c4ac85e4ac97d67d670bc889264428428b8ac22eada05d2f25dd6108d3042ccbc932ae816d5e4beb3eb38d2ab2569720bc99f2acb95bc17d524cf2b2177564a58acade61cab1472c4cd47c30c4882da1748533c0bab79860ee25425c85234b9113264d9)
(br 222
(k 8 16 0x2ccd109b2c44a8c10548faa484d867ce730cad0ad07d0ab162568a99aa4da3e3640469823f8534a58bcaa6c38cfac6172bb85f5635fcef39c5f85c86c99d234214468b908d364588fa0fa234d50c32b4af17d2ee33ec9858856af25ad871ab5fd491750ab0b92c48509315626cc108d05c92651cb12b46aa3e3985c85c85ad7502c58f5a45ca9a0932c4851f4024ad258b3a4695e07d11a58a92304226a4863d492c4618af2b41720fa61a9a19eba83e90a6c8d52241532ee4d8c3564bc8176739366a8b684d4a6b1a5f46a55d08d5e45356d39cb90cf12a2cc5a463cb5af20fabe842ada31ea09721362ba5f4b69728f95203b9725585593624c1e42b24a972172bc8d094108d136bc952738549865681265497228c598953645d)
(br 233
(br 57
(k 7 13 0x23e1492ac33ea68bc9596745995ebb86a94914d585870acaf211f67d711595dc5e41cebcb3abeac602bd796fc39d7d61c0be95657af20a72bcc35dd4317d077b420e73bcd7afa2fc2e5595e4093366c3af268c42d935c40ee5781dcaf61c2bdaf1490af5e4c5afa1628f86197ebbaae2c22f2ab99351c2c42645c95712a2cc354bf15a578498c33642fc4cb0219f24cc585794b2acd98bbb268face2ae61d6b)
(k 8 14 0x4999e5c8152619de1312e45e46195267936186354bf0932b557026cef2a460450d8d0cf59c31e7287d11abc85347d5f4b9033972598be8a187f5a4c6826cef186bc95a73811aac9612c65c8bb936172ae8ac99a136136b1b3a15226424c4c972bea3e0932e45bcc317e6c863567316584be850c30e55d4d6e5712d26a46356163c5a4b195d1315acab82c44c95eb0b3a1875746342e55d5c43557d177163674b894710b5f56947c2342ce62c63d612e54d1aa126619b216b19a584ae9955dc6745bd6163c5ac166b78b7a3e6aafa0c35f57152489))
(br 244
(br 68
(k 6 14 0x5f45c4beb724c45842b4a6856a82b48b4aface86fc618d56e459d8d2fa674d48b3ad229a6356163c2fe2fa54d9d5a4c69611692faae83055d5c51f0a699d5a41f4428c31aab89b20e0b1eb797105396b33456afa57549)
(k 8 16 0x11f5c4beac618151c64c6cd4b47c2ad432a62b2534b897d58d8b18b0568d10b13358b1c335e1c562dab5f5790d50b91aa2b5793022f22657d0bf2c59355c5e4b085894d14d1bf5c4ab0af30d431710b89262fa619b35e49a9950ad42c186d997d1b35c54d55c1316ccef08595ebe8bf23eb184985e493093634ef54d870b11b20810bf24d4d0994d46fd5903e9323557d15a51caf1631262ac39ec5aa633ad9a3eb3835a42d872bc2bc85aae1b224c21c858bb28e2ac1aa2e4bb1b21a24983e94e738b12bc39cbc90b1fd9f5ac0b4a3ed1a8e23e59ca6b6614d6cd870b3a3e24d9314128e186be8b3aba5c5ab14715d2fa61d7931aa985c8d514d6cca98b896217d3bcc355c39cc3ad636647c6cdab58d7f))
(k 7 10 0x5b423e59d6d16d4c4b0b720af07d63d6d26228251c2358f33ab0b522ea534b08a0b1a574d915d1571af63c5b57d72465cb685785c9b2b3b720d5365a903e88d2ba2b4b91a926cbea3eb886a86aae215aba8bf9756746758f02cc5399a6a8ad186be85b4b14d46bc67963067b5ecf857b0e19e2bc558ad0cd2c56f5ad49)))))))
(br 99
(br 154
(k 6 9 0x2d62ba5b4305590bb08f9da8597203eac2564d12cc55cad95d1573b4a917d17d34476a92c987a8af2de5646885caae524c3)
(br 182
(k 8 12 0x2ee326394731531ea47c57868926558b78a58d90a52bd771935ac5dc7faa6598524bc8bc93e6886893228254c499b2898518ba99d132504b8b521532cc6844c9a223ea0867ae25ac2cc5c87f8a994a5ac7d3659309912633c5247aaee19ea98c39862a6b18af5f4a90a996b29c394a495a16f2accd9662d2524bf08f17e6c82fa8f99b394b88bf2e41ca5c4ad2d23645986b54d2e25f4b5972c3a162962e4b18b88b90c314a5c427c81524cd03c8ff2d6a48690ad20452579153264d50b918124c2c6a9a3e1322e5573949b)
(k 8 16 0x30cc685a58719ea6860aba19e24c33ca31861a230428d8754d7d0a49462cc15aa4aa624ced15d29a23e76ac61872c62655d187534d90bf10607912f58c7b28c365130af2ac2d26a83d89928c55c5791f58c9b1571693d414a0fa6ca9a574be8ad2a4ac986bd8166aeb2616618255aa62b654c5f4a98995bc3d5690b5b262de2d4578a9b56bea926a822ccf15e15e265130a914e51af623e54c2bd6961c1a429a2b6be9531e45296b5e45d5591726684b99b0af61c2bcc399aab830ebc9692926aac623e2e4ed05dc25571684265590b32c6b5aba18628c30cb92a658c58c8f17e2cd4d0911715642cc578bf13e4099a29a529b21590a52b226581284498a08bc9635f45e4d7aa65a51f0bdaf258cb4855ab22e4af3950b)))
(br 103
(br 93
(br 177
(k 8 16 0x162b88668bd9361722a56d47c4986696d364694b6a9217d26d5710b1435f4b3885b2e216bc8b897923408d5c4b91433456d07ab3e63d7b14119f2b263c6ca165f847cab8c624c17967cf52ae418af26dd709b11f42c1592d2ce9790bcb226757d42c65c6c97d19747c2858f0a511a5795750c55cbc97d25e47c4bcaf5ecb39060a142ca970c1622cc509ea2a40f6548951065c82458d2c204f06e5cb4e49863c8d152142499862ee0baba82ea9a0ceb08458772fa6094a2f62ccaf16b0b49523545c8ba07d2a46aafa2849b39c5c45ad790931591795adb72de778674674b594223cef65c15d674674baa92cb8ceaf654a6e34208d67d7119f26ca697d1772825659717715e2ee5f449b3ea18318ac97d3d45dd493bd4b)
(k 8 13 0xbb9370ab0e51ce4da861ea674ba8d9050aea73845b566185584485748328420c50d9f1dcc3143186519821592840fe348630c120c73a865787a8a11823fc33a574a10b917523c449ea15ea4823cc10cd5d457a6e618bd8728c3182d1856461b46508af20c5ac85966b78ba88b1fe20c15920cc12bc0ff3d4a30f50f53fc830609755dca1137524284598890c15ecaf5bd9302eabbb6626a579661362da65c9368c3fc23c2cc670c11fc3185b57518241aee1353fc9316d16627c11a60af657b2601fdb35d460aee33e33e4db160c62ee3d8b392657a86a581265f8c5a9613641b462eec98564d5b26578106c79361065785d5af5dc2bcc58baaeea5a8615e3042ba6097d20c5f57530d57))
(br 81
(br 177
(k 7 14 0x5ec5c4be96a34431e859822d25e4b1050ab210b64463d435c42a57518f2eab4854afe0babc8a18174c11122d50b152be8508a19795c4978c7ab25f57b70c42c18285a3e136b497918f2eea48669b217d2da8f87f9b2524a9077aee5b46455355cbf09b17734e2eecfa862e25f56d17929277a96182524bd8674d92a537)
(k 8 15 0x2e234428eae9433645345357d5a417712a344ab50d5909b16a33608d564a997926cc10bcaa65f8364b502944d8ded79821ca54cbc9752fd771860beb86378c799b085ab25e57b3264195eab88f8bd93764c0f56749b8d5b2ec987aa865e42aea19690cd1eabc982bb82aebb96d2c25a543054982bc8ce8e5182bdb3e11f5ecbb8bdaae54c2c4a99524d8bc87a94d1971f4509795dc50c7a8b8af211a08d28468a9a286bb9b2197234bbab2bd95e2ee15ec9966a588581f4af2fa15eba8cd0af28467cc168c2cc284565350a111a85855ada578284af244142578b33342fa5795926a7ab2654c5d4668e50cd1ea60829c8d1425f46695e0af524ac8a48ba9ea478ac9421ea2bd7964c5d4b317510b304294ac9de2eab6aa6bb8c98e1854b36538469421de0b6548c154c64c2a5532ccff0ac9351625083d5712ba55ca49de2ae08d304a49420b1285791b4234be9a215d4dca930d6f))
(k 8 17 0x14d16a3343d4499532866081935b575286bb9661263d467c47d8b50c5b5531433fc152c599717119719754ca91976cd63163316a185ca6a598d98cbaa64d91626a046952e196642cb69a310b19731e2cc1ec2b25c5910b95f4bca1641b860a131e418c30b52862a4b309511a4d9ce1669bac60e72cc1424685493508d20cb3216b7b2613516d29a59d4320c282a683d8b517d14a2d57750c225350b18f62d42258b5b42248d046a6a4f96616614107d27cb316ac5926a581424687105dca1564564d11120f518c4697215d2e23c8b91a2bc84695d0a1534a915963d432ac33a5e4be906b18509432ba4d41424695214a1f4534a9344c30409125e45495926d7b2bc2a40e1b22b18c30c32f264cbe861ac6bd95e41893018f70d9158caf26d57)))
(br 97
(br 108
(k 7 13 0x2ae23cb18bf07d0bf3358f15e172574a4ab22942bc2945d05ecb1a9a12eb69fe17715ea694a3e9521611264b8a716306897619aabb1e4784b9fe2d22f6738970e758c295872bd4304f85185193ec3aae1ce27c25c2da294b927c27ca10a13fc2da4991ec397619125c575610a5176688a10c79722943fcbb23c23ca358c2942855915227caf050af615eb196f22c8d)
(k 8 14 0x508bba922b69b95917516918f2faa4b0eb785a4b8b0e4ec4dca10bb97161caca92b184785297d525570b1ab22c65bd492bc1460af1a48b58cbf15b03ea6a12646aae16158c53a8626ab78b196f5ec4d4ac8be93516f61d491974ec11a4793712e2fc930ac9eabd89a8b7ab224c4d424d7961c5faae518528bd86b16d1615ed6f0a324c7d159334126b196f2f65695e0ce23c524ff02b49356cab8478ad15eb182b563564ef15b0af58cb385348d15a499520a913e25c469febd84995715e61d430d49612ea3e95917d525352ecd109910b10b2bcb4842c975256302c6bea164bade15a26c136bd9fe15a286c38ff0ff58d4915e5d84b84d847976be8af55cd5))
(br 119
(k 7 11 0x1761751827a94905b0d261c3041f5753d4bb0ba9eab79562ae58c9314317614a518ad05e5432ac4989f0a695624c58d4117d1eca31f4af14b28658c2045ac524449fe32231ac62923fca32ec0a49425e56318707b52d432ec58c51889163524af2941ea5d85dcbb55c52caf27ccd0a495e1420e65a41cd492bc55ca7156858bc95326cd5)
(k 8 17 0x47c24d9f2ac5bc9a8a599309912ec3ada0fe2a4b489f29614b2ceb691a4981fc5e4974ed7b1672f25ec2824c952b197609915211ab6b0e23e2da5dac652cb31461352f63e83eada052af60fe286a58fa5583e96673824c5d9525695e2da58c2ed7b2fc142166162b48a691a11aa4ada5d99a072af25242dac394b5a411f25d6313b23e2bd8716b5245254b1695ec15a9d861cb1a765dcb594b5b4a4af2469760972cc4c80de468bca164c95e0ad0af5ad7902bc4d9322f62bcad11abc9025d816657ac616d2cc2bc5fac61024bd432ec68426d7d52d6905d4b19760b32d4af50c17961cbb15e1632ec57b2eb6a92739aa07d29a30e2b2bd82857b58c8d09f04f9a2468b796b29c5fada5d807b2e4534bf42caf0c7a860b550d4b2cc16658c5c8a694a858b682bcb32c63e852a9a5482bc534b958c8d04a95e0ee5298f17929a574a10a129c47c5352f08d2bcb950cbb39cd9))))))
(br 137
(br 105
(br 163
(k 8 14 0x29c1965397e13215d2646f073254af15a0bf2141523e8a71571bcaf1791526596217e2c427e548b917eab84c9790b329cf503f83faf2588bf32c14d2c43d0b113432c504891f42a48d2bc870a0a7e29a0a95ccb915d25463ca09a2578688856041410d38b2bcb3e5ac8f0d117f67c7f19f2bc1fc2e5410b92febc8a097923d4b0be96d5e4538d8aba3456f3d4282282cf8a0b262e6468b11fc162538469a22f23795d07f5ad6f31e15215d08d1aabc8ea2c47d1124c42e45888d152225672bccb2ac25c5f458aae3165ac2345584a8ea5c83994e14e608ad23c3444c84a91e0658fa68868982558a7055afe568b11fc1bc53b1e00fa4c9ca5c8ae92a1935aca91cc17229c7312a588b695d14ec882b59114b2acd12bce7)
(br 115
(k 7 11 0x56c1322cd6b1862e8810cfab650467d6b053ad612aadb0e2d6b1b1e2d630d5723c30cdf99718f53435637ae209769cc7a820995e4acafa0fe18732d9733e37ebdad6bf82a473073166bd853899394688568358a72cc4a82b56b3455905c8c7a9a1a2acaae58c2b2d9ace2ae6fcde81cdaf37ebd9635ac6f058ad63440e6b594e31e59c688ad5641cd41204af)
(br 133
(k 7 14 0x9511a37859c952cc5e45756f17917ea698f26456832a5e55955cb994e0d925429c8f09914e5f84f49911a2541f43949914e244468de21caf0578cb564b8822d6f31ea495ab5855ca71575345cd41055cbc94e3a4af16f5242bc3799614e32c29c8316622d8f0b32fd6b16b0c7aae53afa58863d6727e2b22b2aeade558c382bd6b55c1721525688b5ad6f1570b915a2bd6f5f415d6fd6f15eac8264568bf22c1bcaf63cc3)
(k 8 14 0x5345245bcd10bf55d590ad2bc2ae2ae57a9a548538bf9bf1fc3782356f23c234af19f0b92bd41056b1e67c5f8a48458a765c225a50ab15a2a453b1eb782a42a46f224af059ca92255704c8912bc5f83594e26c2fc8b5ecc30ad11e1491bc5c4bc9c106f5241bccb5bcab17e0d630caf3545bc1fc22465865b2eb79562fc2f2b78c32bcb116732e2d25242144697d2c43d4c30549ea0af224344cb234254d5694524458ae8cb13d2ba162bea9255b2eb796302bca92255721d6b))))
(br 133
(br 99
(k 8 15 0x1862844aaba0fa528b88365bf157534af05ec6fd871bcaf5ac54c2d2c38d95acbf1572f62fd590aeae29f9aa2d62944c8bc971171684ca97d2d22d615adfab215934e458458b515637aa66aade0b9ad22f24c8d916b524d54bc4f84c8a985ac6f2bc59c5ad634bc1bc574995bcd513e6582a64094226c2d65389b5a4284619b2294cd0abaf20b15244c9bf0af67c2cc22ca115e32d6f5ac5acab85a96b52465aa62ae0a157455ade2ba9fab21935ac5bd7d0ab18729d690932e4534994bce5)
(k 8 17 0xd55bcb30ae84c9020a75ecb305bd6b524b5354364e92bc0810a48a108b5e56b2b230e5ac8112a26e26e63d6b2cd7b354af009b5ad87354364524a096ac795eb19ce2ec09b2045c8b32bc4f8bf3344bcbe9710d5022d4931e6a8a95ac2e2b095d2b26c863c524390ad1bc8b16b06f574d919ab795e1b24bcac97b2e62de294af1521b22bc54b0e27cbb05095e27d5730c1024bd6f0409931523956f5ac186b79612b20a91ca37ad6c78bc8bcaba5ad470b5ac2c38ae85a8409da26458aa61665e5610ed56430931097ade51caf28c4bc5ecb9b1e61c61c61c971af27d672ec25c6bc4baa65ac09939440872ad6d795e28ecf81325ac5495e15e728de2e261ca7176c784b85d42c5493b4608c36bcc78af27d5702647d162578264af10e508a495a0992bcb505095906f264af3942642bca12fc5bc2fc81162518b792f1ce4b8a958ccb))
(br 182
(br 77
(k 7 11 0xc394d2e229658d4117f54c31d6b0c3a822ae9d96b23c30e0b1165415a410264d410815acd90e7153364729523424eca9aba0af5acc7a92ce831ecb97d524b4a6230e15e15eb59876fc4ecff1572d6cf84f8ff65c19a758394bda765d819a578bb204b88a91caabb1e0e55341ab5f5574ec3047296354c3956b07390a2a46cae20c166d5d5fd79)
(br 63
(k 8 18 0xeb045ad25245a4a496a16251d6f0b50b55e45ad8726427cc38ab3342d6a495a2ea22cc38eb2a42c4af0ab1ce729960ad1969d97613e5a45bc5e41ca438ab5bc5e55751c5e4c3a762feb89965acc105482c962bc8cd1ca39cbf0ff0e554cc70a99662342349915317f5042157159c66c6cc6cd6753461d3b1672dea39530ad5f5690b5b3aa4873866ccb52c66c52c3cd9f27c52ce70e75ed4d187157684cda760c116f2fc9954c31d6b1871532d660ae217f2ea2cecea9661d415e4d10504639fe4c84ca8e54c15e4cad61962642ccb524c5049d9470a754ca50bf39cd9)
(br 84
(k 7 14 0xff52cab8468b108b2fe7389317f14163c9f3acb59960a515359d710852342bcab8468cfacea693b17154c66d6b5e418ebc8d59a952c5e56327e2bd410528995e4b8b922e2a4851c8d046b4230ecda820bb5058f5a4d10bb09715e738739967282e863da1504c8829439cbf1862e8bc84c9865aca98539ce166528fa1792648d714342a08a50b3b4e5accd98f3cc7384594130c58c6e56f54d9d15314a14a30c7d0c363ca396b5d4d9)
(k 8 14 0x19d57430c504bb3447281665d8a715e6a8739ca1764ecab858c9739cd15e414616a4bb520a3176bc9fe1d62ec3055727c5e4af1a918f04caf2645c535aa9ade65819f32d711ca15e6a8658c1265796e4176a0868ae2196342ae8c314e186688bb2e2bc9b214e1e654c4f99630e738bb0cd1ce7286598204f996458205411874ecbb15d2bcd516f30c51ca0825ce704f91628ccb18614131e7f8c3a765d8b2147684a993b18727ea091268830d410c3276c7857a8e16a58d533656913b027ccb186518af176c7865caf0af61d6b1795c549))))
(br 189
(br 70
(k 7 14 0x575690689e61766a99b31e30c22c728af39d791bf0e763c32c9f066ccb2bc284bb0af30cff564524bc86757965434435458d9d0a317668b2a17615257986b486a8c30af5a468a9a1861866a8619962f2538bc9a2b8a5e15d2bc4b87f0b993e2ba1791623f89f59c5e46b497584355593fcbb06896632cf317f0d52bce709709f2ec564af30d3b02cc4594e364354f30d516661822cc33341fecd9871871bccb2bd6b)
(k 8 13 0xe72ba04cb661fec79aa66c79af218e18731ccb17e39c1aa204cb0bc94e798394d51022cc5f9ce57ad616b31cc302b4cb39c7989f8cb66c5e4ae9aa15e39c2bc539aab58ab986ac85f8b484faba5d8cb89f0b12eccb05ac2d46b3545f95e32ce71869d85f4ca8ed2f2a49710d517e39c30cc75aca69634bc2f26885cd6730c658688cb3cc69ce713f1cecd8689bf63c294588e71860a6b7e2b4c30d11867395eb58b1861a9a0cb1a2a6ace1ce2656b14d6341ceb5a7a1ce76a5e06895e738cb8e716227ccb0a51625d82b435835ad6578d592e2ecc34eca9))
(k 8 13 0xa512f2ec2d6578579532d6ab9866c8c116713e0f51b2b78af0a993eab9862cc52c13e3e95e1fe2bd6339cd10930528a6926a98b13fc1262bcff1b22ba55a820d954cc30ff15664cb1ad61823fc2bd4127cc70c68b4b3aa99471755042857114153451cd097157455cc98a10b131d6b054c6f27651cb5afe5bc31cff15e598c088d18f2bab48619413025c4ad046ae2c68c68aead2a6ace34266c715530468ff0fa63d531574eca096b6742c4a097131e5ad8d0c31ce2a651d4b12f3ad4d5e4cb)))))
(br 133
(br 105
(br 97
(k 7 11 0xaf264608b10bea9211eac8992b40ea478ad09713223c56ade5c828c3645acc1172478ad63c2b4bf0bc95ac38568569595249a8a4ad61726cade45811a29c7755c2d63e9b22fa29caf02bd7d1f446ade05f11257808a5f424912578de2d64995a2fca9)
(br 87
(br 76
(k 7 11 0xce8fa2ba9e8ad0b306b13f1cd7b07f32c44ad64d45640d66aaba23456a8e072b1a166b0931302b585684a912a08634a90a953407d5659d29a72af22480fa65ab26042eeaeac2072ab2aeaf22f2604ad065af25acae872ab21cab0a9a14d5e44d4a6abac882556122475)
(k 8 17 0xea2455d16b2c44a8988b3234568534a90a6952468bc94912639cad016c69234489aa15233a4694d2c40cf5acb3334a70c097117d2e2ca8348b95642048955c334bea8e2fa1e44885c4953a42e27494d2a408119e5ec9511aac8930a9534a39b211266aba16220419ea6952152ae8234559522c5475e41622a59d15a0b31ca5c8748d91725ec950e52b45ecbc9520b933c890810e92a4b16fc11a5481cc9502492a51d7b354254749620e94f43944aac25cb5207499e548bd83c8e62a4950ae92a6c8b688d10e5c873831893354ad13d152254b6962c98498951521d22e4cf0950951e4349aa1022a43a4952c57d08911a204cd5ac29a548449622e41629f96328e3985c8a6962658ad5047d))
(br 102
(k 6 9 0x3c8a3a3e2fd79056af2ac8ac96b2e48b1570ab99eb58429692d6a383a97110a16433c795e42e267ab253822c5388d5655d)
(br 122
(k 7 12 0xa71260b591a5488129256854cb59822babc8a92642a44a9722ba0408f2102a495abc8950bc95a4c83695214e504504952e4ab0a715d224292539222de1021bcb315d29c1bc5388f5ac95047af257457591059abaac93206f11eb5823c795e45e4992b4d50951692b2598bb0ac92a558ae97930402e966ae92a6c8234a72e4cf)
(k 8 15 0xa70a72f26085385256b2b4911813525e49907d11a15a4895216d5045e48b0b102590a538870b124c21cab1f41743e93226a29a234534a7055ae624c8b179264851692da2f2a6854afa2da59ca6a6a3ea621ca2c64c48b04c54124ca9132568265352a623eb884c9161591576349e8abafa53b2a09947c2648f15328e24ca90e522c53447cc78cf55c3648b5c579046a3e2f2cf84591219347ccb08d196c785d05d6344fd4d0e52b5410399ce6044995709318e2cc14e499161ce54a7e2fc2cc1a44386f08f55ca911667ad6d9810a5847d4f45681ccb895aa089e82d623ce74f56126439d7d254b9)))))
(br 99
(br 108
(k 7 15 0x12a0ce9421592844a9eaae8ba1612e4b8826c3546795e0de5989f254674564c30d0ad65e46a571354a119d2a55d0564af28254d5d2647d0508813545c8a90a921411659cc32d62e6508685871425ad79027c619262ceb5972285ad04fcb9963564a15745e48116313e2d6619523e85485e4d55749953409f4fd590a15ac2cc5782c6b8942678ac93e458ae848ad66199a0fa0b3534a912a524a5)
(br 106
(k 8 13 0xa68ab8815c4a98bc87ab42b4859cabae22d22e6488ab942a68b4aa6498588b51960a10a115d3d48b17115a618f2bcafa2ae5cc728162254696740de5889112a7a8bb857b0eb9ad2b589784985790254d79055cb195ebc85e4af5856b2645ec9f8729571965cc695715ac22c7a87299a2bc31a72932bc8b995730c1564889b15e33664466858cf527e19722d9d1745f45ed9b26e37ab98fa50854cb19a53d4ce91f0af5cc951912f632c8f9732655d56424c24c2bc45afabc854d7d15e5c4b52ba0ad5c4c317d0ad122ca8488a130d590cf0b12da3265699f5d4bd96f09b4fc1025997b1161e6378931731ccaf1570af5ecc317713d6bd635ad49)
(br 114
(k 8 12 0x5582b255af250855ccf1592ac9b0c12bc16266ad206928424c9116215656a9215a1564d9321426042eaa09612fa8f95713517d2ae58cb7aa617d24c59856942b5a9217d1f423ced1a4146ab9491662ae568499775cc57856942ac81f58103ea3eb68af2b216d47c498af16d1f5791420258598aebc942569325282bd6b26a1bc2f2658c88d214654d8116225eb9854c5993228c5cc7b47ced09518b11e23eab8b39634bc19366d8130e58d3f3b4930b08fa23c4bca98b68fa0e656856afa8f8c884c96aab8a1294b9)
(k 7 15 0x17130c7695d10254c4f9690b58ed5c4b90c3564182ae85c4c307d2bc20421571334ae8668519631b4a515d2e2ac85b57905d57422c95304790b12d6335691752c630c30cc115e548604f305f15e1ec1a42e966b984daa60fa1bcb988b30c5cc61ac65c99e2f25ac2bc61afa1e615e45822c7111e61823d7d5d4b517358d490a108511f2f25a84095a1626694903e92e28c2e2cf93e26c065305352645c44cac65c9da2bccb))))
(br 93
(br 101
(k 8 15 0x9d860ace1732e4e51775d45ccaf0835ac5846cc39ace2bcbb8b4827cda97931ab9ace15e27d5d4ec5cc3989b15e2cd6b61c0e710e63c9364cd59750b119e27d73047c4f9723645cd7924c27ca361c6bc3984390657aae1262c424d412b216a408234498870b12844096ab585aaba1620ad17211a5885c942739de15d2051f05ac81354af0a30af2842c4be9366786782e88139ca91f4584524813b425e0fa579ca17e54932b186a858c8330eb594116b2c410e6784b9aa5a82ccaf264264132b990e19a408b33b56f)
(br 103
(k 8 15 0x2ea574564b595e2e628c4f8b5912ab85cc5dcb32bc15e59ad628d7b0811ca25463c2343a4be94d2857b0cd1425f45d20c39ca917d19333aac8a92d6ae8be94ab18cf8af0c9ab25c56f1370b35ed6b028454902be84198f1ceb585ed6b5645240ba418c15aca558c2bc5f5632d61633d4b9820d6b2b257adeae9160c12844f8770e915d2b25096b26e45863cb98d95c4ae8c7a922a56305aca15ecaf07a94920c284771462ac2b250ae62e22929a89bad6135674b096b564524a522c2d65084d55d0a15f47d2a56f17b060b22508891754dc14241ae62a44faae618b096316356458d670b1912b585196f2954102e57d1525247d1573340ce6191611272867458ad6152ba8669020ba52ac6354b5)
(k 8 13 0x30ea6857ad62d428c9f029ce55e45a94a0992345a85b56b0a512ab08991f4039aee578fa10227c9b07d2d64c8b50b593646aba04dabaac82a44d91ab58a094aa682057132a4ec5f4b8a3e13229c9fab228658cc98c9936b58ac8c9ad6c7824c871021024897e116132728ae8569ca15a264b356423426c45ad64a83e8730732649304a8a71cc2649b1624095e6a9ce12627c16d27c508fa15727cb091ab885848d52416a4f96f5741745284695e5480a16acb18eeb895d1735a45ecb79750ef58d590392ba5785649f364cd0970ad2bc15a2e96b23c58c9b354c3)))
(br 159
(k 7 11 0x5b4b584597e2d414d1f42c25acf3234b92ba2d4af0c39de0ae916ac8748d90b7ad632ab8a925a95e10e2ba1693d56b08b26ce7073ad62c23cd5d2bcb3022c22d6b2cc5659339ca70b896a29c136b18499224589e8a4ad616ab196d29a2d65bcb1aba1265995e5f9aa08904d902798b48f32d4538ac8f313eae95e276364ac96b15e598b18f32fccd)
(br 177
(br 87
(k 8 15 0x5ac0c7906b596a6a8c792629420c5644499a15a2b25082858f364364e92ba458564379773554907d11a549860a1116668a5024d6b2d408f63d712d65748b102254d52fc5c4ac81062b56b0d92925e4364812847d08d30c5ac1f4d92d4d504694d1bca915d2b20fa729321022a45c579292589961522fc1ca204b50beaba5ac5acb522cd539c4bcae833aac8b79775cd5d1f42eeae97d1bc1bc4d88918f17d6bccb19731e2fa31e5f5af77c32c19ac7af655cc697970c0fa335af5bc835ac1d2588951722a444a821022f22baa49421123649504a9065c96a1061062e2379420a11bca930ccf)
(k 7 14 0x2925a9312f22845f4c3824cb947ca08b894163ce70b926425e2ae8f8a12e44d8810991725a84989910e569da09b22c58899126364668ed14a5f92e33c12617d47c9790e132524813b47785c5c32fa08b304668a55e4588b88cb5045046697d14a5a8a095d16a5f99e5181266c836466b1e24c354f55c45bd5d22c0d963c8b52417e6c8659570c3916c786c98f2fd710bf5740d963d710ad5654928c07d25c26ca53641b232cc78bf28ccf2a4c3))
(br 183
(br 101
(k 7 12 0x8705a99e1da2d4cd0670f2304610b30e5152558769625c854ccf1da989460469de4c4a330c30c33d590de1520d51bc67966b584495915d2d654b4605a8ab39433c588b52043949968c5994616619a4689908d0fa549e62ba4bca08ae8c3132ac8bca8eb98a083e8870c6798408cf099394a30972ccc396b64caf)
(k 8 17 0x5991a2d65f42f2166ac9422f654aba3e8c997332217d20ca1854966ae8a18b32248b064d7d5acab85a56b2faae96a6785ccb590616607d5ed6b17d0bd8faac8bdad6ae8574a12d4cf35418c5cc8319108b5ac2842f65aca111245aba2d4cf334354bf0b511a16b2ccd515d36433c166b59aa29256af616b5c45ed5933406ab722c54915d364669615ac1d2ae9615c45753517b19a2b4c8ab24584488d08d364569526182f62242a452966678b91f45246a8b6972468255572b25684a8b30a396b5747d11a2e4d90468812ba5999a7995e05c48b2b2619b22fc3bc3645755930ccd1350a117e458a907299d0c35648d2da335791492ae15967c0da2a4a130d7915ebe83948d06c91666b2a17d5c43d44386c94aa98a4a6a5a857a822821861c367432e748c1322c995eac8386ce98215e74a6a2b21eabc9495f55d33ca3))
(br 171
(k 8 13 0xb10a933c33ce5172364394cd1530728a95e4cf30429cf30bc8bbaba679de0bc8b93945485c93b0a321c9f04f9e664d9f11f61c17276b1e6580b92d55332cef25c304ba81825099e31e9b9de0d91bc33cbaa6e4f86689d9b2c381752e4284c132c5d461ca13641f4e927c9730c0499d2564c316b186a49aa0a69522ba2a4b8942618e73645c8798c330414e6a89913e64c1325746c8bcad640846952798a308d13e142549866582f63785389b054ad6658fa798aea860815e4448cd8a1b565cc47cdfaf6ae8748952e6b59061421bc304a728c2ba5ad490f31061e6b5af212a5196a19627c07d5c4a9224294830bd8fa26e4f89a9061375ec77284c333c3cc102bc8891735655d17129c27c4096a2e2142ac98619e29ce5334af)
(k 8 14 0x19a28ebe96a5341327285353b0a951d692e2bc85f56930c61c61ca50a55e5611370cb19a4dc810b3059b2665862cbc9aa334f351c9a83a4a4b26beaba01ceae9792ccd515d2fc62c7999a17923eae8a732d47186ac82f26e4a498d2c26a8d794932e326bb8585c363ccf0cba6e584cd0508953544c97e19e65966056916dc98131e08b4f42cc8d15aa48458e94d467cdfaba149364748ad2a41aaa48a91167798629215263c74b3a4c42fabb86f2cc5845dd496bca386bdb90cd63cb493133ac39793cd6b))))))))
(br 105
(br 163
(k 8 13 0x14e0598ab67c33d933d4abaee16d14b5745692628c3cc8f0cf22c33c3f8be8bc8995b434655abacf97b0cf55d772e40a75dccf156344cd1791931fc302334a755c3d4568458d11a5574b905594e2b2ae99a19a1ca2f668972bcb160c795a15abc8728bc916b68bc8469616955d2e422c574a71770ab234d13359f12c2ba2ac57449836956609ea5f41567a95a17d34a1715b5791f45048d0ab0911122657f0ab25412a60899166468a599324d5d0d10c998b2fed2a8226424d79162569720d12444b88b1aa1a22ac8d162668e60a72f27989917915a3557d1622d224c8d054a822646a8b116723433ea08d52b56d1411412545ec798a09561566a85c9263e85c84a9aa2648d5741a2558a7334af)
(br 169
(k 8 15 0x2549931e12e2c4539ce07d15ac9859db317d366c9af263c6cccb98f58cab9261ce2ae64c5756324c24ca72340fed996f3165585387d2ba55cb199e5c82f253831a398fea58b783e9a22f25698e5582acb915a2c6598bc94e738bc8beaba679ea2f219eae81fcb79566899a2fe6446055d0e709a84bb1e7399719ea08c78338c72ae5392626a5f55d64c39c5f4acb162fabb98f0264539ce33d936cc62cd9b2ebc8b897903d56d65cae8d9af24995917915d65d7d52c1ce4c99758c9b)
(k 8 15 0x8d16d2ba5c85c95b0b89d2ae9ce2c41f4749495dc0c139d5d2ee678335792ba14e1a73224782fe469a367c7f0cd172b782647d2bcd115733c2cc4a8b7956aeaee0669a2bb95d095354264bc8d52b4f304c88d22c52cca94e1632b409559cdf972c6856afa6882cc2fe4c9820fa1324a972d38bdaeeae9ceac84086ccab26a61c4d5931a15bc634ae8ad2deacaee19e0ab5b4b9136c78c78b924c69c33ebf9791a764d6716d15ac586fc578de96d6cd6761c1021b3344b95e42c4574b95fd5b0af5cc69d6f1672ba33eacaee7981ea59d8f0e6cf8b3b1618f56c9b09b1872fead97316d0b695a634aeb4216d59d3515b63cacb3e32616d684aca964fcb9b16d3817226d792b25683949914b5e456ca92ce1260fa6585d2e56d6cc15a15a2ceb6b6619d59d7367c59dab08f64d7739d41)))
(br 154
(k 8 14 0x61c992b23e85ed612342ed6f16f07fade56c1627faa664ca3056db915b1325c9612ec56d4961ccb054c3cca990e5c996ab85cc7d0ac8ab13e2c47d32c468f32bc2d43b4d11ca5f8769591595bc578d103fcd11ce469766082fc588c11ab6949b0d12945dca98a9162438f50beaee2342eeacaba2fa2343a4acaba2ce978d7aeebd95e2c21495f4d10e72eeae9412eccf0a90b69612ba2a4574e93fd931670a917b564729fe17d2ba7f9d2b9856497ae6678b396f2da152524ac8b93b41af6a59357427d5754cc7)
(br 161
(k 6 14 0x1795f4ac8578be946057956df8558af66cc79775657b12f06887b28d7758c644b9857ab2162beaae2f22c6be95931e5d99e34256461cab0c3ac63425f53b15d564bb15d4fce70bc959159574af17161c2bd6f17b4fcf3)
(br 182
(br 160
(k 7 12 0x9b179193099234ff2ec2045481365d9661765a85d9727385c9e66c89f97e30e18f24d931530ff64ca30710e0b26bc839d932a46cc599721715e45c90e1871ce34e65c72aa6c9936a58a5879ade579961b22e432c518459665482c4a326c3fc4d97619626c598599525799e1671791525a46cb260b32a5733fc2a40e565c7926c2a56f0548f2116394d6936c9854864ce526ca554cc7)
(k 8 17 0x2ccaf33c2ba598678d52bcf30bc8b333c5f9462d25d468c57a9655ccb0b314b32c5e424c59a9628ccf17d55ca90cf0a599e51867ac63cc14a5497e19e2fe3566ccc9ace65ccb09709732d6317f32e32eb19460ff32d6f1b31e633d575e40d92a43fc66ca508b132cb9362ad7931c2c65c8a90a91ca0cf3057119a5f5790c7059a96678cd8b119a658c99575f5493b46c4d48715a96045c4d4b225a55d54c0a333d572de61c5daee0ff574574c7af20b3af228eae9962926a95e1e60d55f45cd8f2ec2eca361c3346ca7e1ce2fa6a8575a12fe6cc645ad09763c5e57d18f61ccb58d3b))
(k 8 16 0x2ba18258d530930ab2ec2a6639662a607f2ad4b39cd10e70e758c518af166282639b20bea8e574136c59b354d4b05f55328d5719d1da5756333c296a389b2a64ec61c31d6f3fc5e43fd532e2b184f8b32c6579960e561c638cf07d2ea264d1059a925e4b88cf0cf28c639da1dac68688cb16339cad05d8e74ec525772e2ae8bc9692c22d231e19ab198d1dabc9610bb19332cb18be9aaaea765c42ccb195d0af2ba4fcf35649b16327616629ccd09956412f25c9914e27cd103dab215d4ecac92e2b24f8a735415e15e519634eccd89db1e5c427c55aee17958c76a5e15e14b27d9351ccb0c992f22cac95717614a51cac851aba5782ba57a8e5989797758ccf0c38c629c4ec33a68a7e3041a29d8bf93b1aaac92e33cb306896658c8b0bb19e4185656306aab2599361162ec27668868ae69f95609758c2c64b966659ce16928e28eae8bcac22bab895e2f2ab8b09474fcf32357b))))))))
(br 159
(br 152
(br 182
(k 8 14 0xac85ecac9a64586386985e9aa31c8b57cc98ca8738c951cc4865467569332182c49aa31c524cd1893255f2d455c42c22ce70e0bda6647393227c3fc858e72d55f61c56457cc91ca11a42cac87993e668c73b439c5d4192625b161cde8b398715f31d993542ac8599a199302af94934cb98638c48a3b32564d50c0ace69b22b581565f8b496633e5a44697631cd50a38a4ab2312524891491ce3c95a08d193165bd2f434ec49322d25485645eb4e1692f45d2e4d3031e4d889524d50d5624b50738ba9722eaacb4e0d2b48b531541)
(br 158
(k 6 10 0x73ad60bd08b354648ce98e2d56b0c7ad6c3838a39d8757ca386aad61b95ac649a653ad22f63b42d2c28c75ad59)
(k 8 14 0x10b2f639ced1632f6de82b26a82ae539aa4e85a97a2be29c4595aca82d55f61d6911f332073b7a3548b33ab48ce96a3b442cb48b53356b069897ad2bd9730c957c324978caabe5a8afb0e0ef19d5ecd517b34c1aa8598eb58ed06496a3b4cd5241da3a4c51ca0d89d2628e52f41a759caf9696b457cb496b67414739c5eace15aac8a3ae615ab5855adede9a61592d61a6afb3a0d9ace5a5596f4d550410b1ceac8cd8d49735a54714755d950ad09f2f4192ceb2aaf8b18744654b7992ceabe51cb5189192564564d09890b53245a4b1989189524ac97ade81aa85ab2324d0b3a1923543245c95a2f4ca86aaf6394354698c95a5ad15905e9673550b31c26c68cd308b3cc5a88598e66ad60ab34c628116498b5839ace559a62fc728c519d16934ca49aa568458c998e0b26a8b48b595964c17454916698c496959cbd50575)))
(br 158
(k 8 15 0x524b69990c75743245d8c596b2cc2cca716b16b2cc60d6331d69354324316a39950c5abed08304c91aab8aba0b35a42cc478ce94e6482cd690c931cc117ab58648bd264d316b1ce324057b5264c7d11e22cd30d32fc5a8b598e15f31ced58cb90a715d2cc5acad0c895e15d2cc62c3a9bf15d22caf5a41c76f45395ebd9aa1bd1bd5ac12ace8f50f52ccb382cc399ea1eac8942ae9aa1aa27cad31c5fcb48c8aae0fa29cae98e14ebd89f0d30c11aa2655d3d4769922ae324254458c914e0e55ac9934cb956461c5b4b485d8bf57d5d0a3ad257cb50bb09b1951da126c3abe7599212f15930e17f564cd983292316b4aba859aa6382fe5b55929a638bf3942da2fd470d505397a758f317eaf85f8afb0e29d2f3640c3aae2be6557b29c1825fd592be2f55d42c19557ca763c2aec59910bd0d52cc4caba2ad4734d13)
(br 160
(br 143
(k 7 11 0xb68af0ae9725d4099574b91d55d4910e715d37a558bd5a4d30d30b393e26cf31666c82e469a1663856c11ec5a8e5e8628ac8628d55745a56d2cc2645c85cada126ac85ead2699ce0931aa13235559056ab25a4c539cbb10b1a62164998e7a82ec599ce14930e17ab49666c860cb90b59b2578bb0c496d60ccb85258364c64c5b4f361c364cbae659aba18759cc998b0c55acc19730d50b33656d2fd3b)
(br 137
(br 105
(k 6 8 0x2cc588b99492ac69c6c46c56d2ea574872f452463ca49623422fe372b3a8e63c28eae8ba5ea162da0ba5e85e90e5cd5f)
(k 8 15 0x2bc5e8ab2a4189234b68b689d936b497615957c26cbb0bb5b4b316d31cd51d62be5f83c82ba4f8408bfab25e98e748bf02764f97622c3d4b698e2bcd55a45a85e9d662804fa763ead25484ed6931427c1eab68b3ad2de8b6b4a2d26255d234312ae84ed6913b2a56d2d42945a8a925e0b524c9788b314574b48b4ada314ab0a495613e2cea696d24c4c8675492950b31c2945a45b4c72be7f9660fa2b413b2a4af92e31c5b47f2cc13e548c55cc25cbd0a6ae611a5a4b6a92559e6063a162a4af9660d22a4c52fcd10af96615d1fc4c8234c52bc1fc579752f418a57ada059d6d19557cbd2cc5a8599724b8574b31121265a9367985e94e2be14a30a37ac496d23426c5b48d264ff15f2f4bb062ada126166b685b4b3314f325e2c209b2f430ede94ab68548bd132aea1663842caf975276574bd2fcd9))
(k 8 15 0x5b4b18c98fe2da6285a56d34c34cbd16d17a534d90479120ad0ad3446cb7a1b234462cc727d5916a578ae85fcc3adab48b502cc49972b49631c30b31873164f8af3062d4c7ad2b68c7b2a18367c5a8598af5a55d3442ce5997f04bada2da579ce29a5f8529762ce5b4c58acb06ae9b29d8264931930e62dab198e18e5785c89934c534699662d2344c50990598695a4c516218a5c8b5069ad2264bd0c51722bc5a8b697a166346baaba05cb42b4a9a689ce05989f53424c5989f5b4c7364f5)))
(br 143
(k 6 10 0x1a6688654d333413e578669a6aeab202ccf317eb58b5b1e60c2f669a8e66ada32e35e60d890f361c61c738bd8b49b22f6364e72cc5dada18362461d6d2fd3b)
(br 137
(k 8 14 0xc19fe4bc2be1a661cafada598cd1593064bc34d5f67450b2a2ea2d25ccb0b2a152a396d2760b68d51d6ca9662da5d8bf57cb50bb1692e265453455952638859a60fa16d1632f6a698e2fd0b0afada18e1f54d2a457ca691a1922acd36741592ace519d5a45b45485e9a616aaf8ad6545ec5b53b0e56fd4d16116d0bdada3f9e634c8d2ccd1057ccd2ec2da4797e0af8fe6688d1ca598b684f8af8fe234bb17e689da0564bd3ccaf0bd13e2d451cac9b21166a8eb2cc57c7599a2761fec186aabe1d6ac97628e57c6a9892b25f8a6827d8342cc702ccd551c51cab34d5d)
(k 7 15 0x2cc5f96ab68c18bf0b4b3a2ad6d176688604b33265b4b1816a64936c1aba33a2c633ab69a25745fc7288d1a305fcc194a39859af6a69a25b41cca70ceb7a5b5951a51831cd5d0638ad3446493eac95e2da2cc30a65431d4d1435b4d519229a6c82b4c717629a5784797a11631cb30c729cd35ac5a8604bf9692e2a696d34450c31cb3574f5))))))
(br 171
(br 152
(br 118
(br 204
(k 7 16 0x1d606149f5655f09f292c48234b511203d8f27289f2b45c8ac98213ec48995b4624608990c127d3532c16d3345a94607928cc10cd182172c4976678c49862a65dc2e4a49364d44d44dab234a58d890b1aa65dc4f932638c289a8b194b634b69725e4c5)
(br 192
(k 6 13 0xa4827c186df96331c5e4e5534caabe196136a4b123149e81825a9922f2728c3a920a55245a8bd6256d0c4872a9a5c81b92156d304619873241427298752535)
(k 8 14 0x6484d8b54d40c12d4c961439ce513530e58c1265c9ca0659325a97ac483c84c85a8e2214bd0c933461c815e56d032c5d8bf624679ca26a6483c9d513a0932e4e55e54d09d1970ad0ea93664af232e668afb3aa68468334568e55355f0e517a09b394a11920a158cb513ac485a89d4d58509d09d61457cc49caca818932d9339422458c812d41962d5933242245dccdba23361ca61d77186dc83c93e66adaa4833472af61b92f2bd98a4d42d6dc84d4c12c61462e4e56241e44caf2b6831ce519e09d5ec9a996196644678659ca39c54c73a9666cc105dd7b645635658d04fb0a394615910c393e5dcc9061af65dc32c4d4c173c255630e7065946bb9caac82ecc282465c9ca4d86398aa683954d0c961c60a6ac48a394d0dc93eac8304cb0dc9965c9cab68a182e5a12b2b69855e5a5)))
(br 97
(br 96
(k 6 14 0x9d5a463c63d232d64ecbcb1a0ccadece84e88d046a2e5ad350d31426fc2b56727632cbd63454d855640a1564bd09d4d456aea1855642f57533416f19eb3aa60b959d3519a4ed6d0c90d35653d)
(br 52
(k 7 13 0x4d45485bccb94326aba8bab021495d465d596744ed692f428414254985624b384e8c28da13a33ca933a1523249a9495d5b11756442a457cb598e0ba9aa2e4c713e13a5d4a96c5970a507d2a46289d6054d0d32eab693d0918b909d1692a5bf0b959cd31960aca465e88d33c6e42a42a54d6242857513517a48d59067a46b498a1632f459cc53a58d)
(br 41
(k 8 17 0x14a3253b16a03e952648b90d59a35d4a5054afe9d8d281f5a518a578549a6dfa9a29a4ed8d0a90fa50869a7a1a64e85c8a11d24ecba97a2b214aa68698bd48c34d6b185324cd14d0d314d6fc508c717a17a9e8cd57c14a24cc70439a6548419766785d8cf1a613657cc723c15f33c5d8cd5d44e93e19a2ecef6cc1d43aa3e9521633a4a50752745a84c97a1929d831c791493245248933413619a468a933ca167434c65c738bb0bd29c3248f19a1a663abe0a52460d6b5835a6a2ec31c936fcaf17527c24c2eccd3bd87)
(br 195
(k 8 14 0x9d92e13623d5f18e15e12eaf88f1de2d6738861464fb2e2f60de2a4d30af2fc34c8f0e627c7587789f14d2bc34d230d31ce9ab5629a57c9a96b31c6b06146d18e2923a4bd23c17a31d5f17c11a3b81f8632a4af0cd04499a528c93bc11a2ea4da464f8648b388f34d352ec5ac669530c70992f413a2345f34d2314d33a4f475142538ba8c49491a51971b44eb0a30abc8dfb0226a2be639495d42747543d2a54d09d15f52413aa48d2952a697509d29a5d5356741aa9d8738eb1a6dfada4f417648cd31171de738cb63493)
(k 7 16 0x1366788f1de1356fc4f4c68264498f5534ba93d754a90379522fd6718d2f4d316d29a2da534bb334398eb1ab1bf19ac69b532a19ab69990cf126ba8b694d4d4c70af09b2b46a86a91a18e5286a94226a2bc7796a16a4ed631bf34c2857513a13201ca92ba94215e34dbf18d13a9d97a15e1520a92bc2a4d3754754acb322f8274a91d42a53b0a916a3025d4c94d42b24c97a1e80e5492f22462443c877b0a5241e4d3564524890ef0ef524c93359d)))))
(br 90
(k 8 18 0x2041963ad533255f054aa6c4b3a16b5ec77813a6a9a53245481a5744492048d674332ceb12a4866866a2e2ee334658cf48c5e4324bd51c39d6b312ba8a498908d13a13e14648d771ceba8b789d6059d4d46e45a46582f4cb39c2a57908d33d89132c68409c52ea0caad2524cc9020cf2245cb72d986799916b0af0d564c66a924082765ad99165b909db2a2a64ec44b72b48659522465ac9d86593b19e549b95e59d1b31b332c6cc658a333c2a49d889675890b19964c832ce50b399628ccf065a26738991fc3ac2ec65aee17ac4899026c4c98e9196b2766a87593e17632c499cec3839c9919e19e5c9822922ec498cf1de19e2bccb1533acc95b45b46495328e0d56655f2d65a53d)
(br 139
(br 105
(k 8 16 0x1722b4e530a09b302b6a6a0bd98a578215351ca5c85dccf2f2604a919d3aa614d295a19e5fa9a0a90932bccf132c686a833c73a9a354324ad684674bd0ad0a99922b45c8d519ea68bd5e454c5eade09317a738604bd33d8d054cbf9921925c84d99e2ee57a9a2f40b9534cf1692b25eb1a0c4b02eeada29a54cbf6fc5f13508f95e6ac4d48fb7e23ebf8ef1355bc5f96b5b411a29cef15e2f20bf644a9ab262464491ad25e82f5592f2322a9932c6b2615e15eac862cd9adaa997502fd59634baa6a0bd95e628bb0a92e42a4cf17ea6ace149324146c28a72da33cc68b698521d5306056d31aa997a16b26c5ac538bb04db3a5799e46851d751772d65d5490ad13661cb5ada1023245249b0a72254d354cd)
(k 8 15 0xc70a69132bc5342d6539aa30a29ace8ce97a1aabc867ada2ee66867b1a91872857d796143358d0cd5b4d5aa6639361352a6534c715326a7284f85f94a31ccd17517528439426cbbaea18a57a9a5b42a65eb1a0e515e3f99a2542bc3242f4a1624668bd88317e2decd8ccae6bb8bc852aee284394cd54d9d1530a6942c4ac633a5d4334a988d634c133ca30524a5334294c719227c534d5057967142418a30a158c27c23589182354534b795e312b1a4614d58cbf33c50c4d8285432c6286b399e31a27cc539cbb))
(br 83
(k 8 16 0x332b699d069aa672854d9d61473c7298d5343245c83695219227c9d05487f5347d1232b4674bd153246c6baa24619235432ce5534368ad14d19d395bf1d42a6ce98d0728d354c5dc6aa46b6b26123674314ce87f53454cac923634a10b68d09752da8993d57ca68534c7049a9a6998d14d1761aa1922bd4d34dbf1892a65dc1496256d354c7b2629a50a46c384d444c438eb524bd13516954ca38b688f96f34d2364c48c50b1a1429e85e872aa627c25ce71921ce32c5d9aa13e6385199e16d54c9a9a61460cf2bc5d9aa1361366798e13a17532446ada18154cad34d230ac99648d8d17d951470d333cc386098727ccd0c712303554d48cc726c1365e8c519231c18ebd99e798548e516d35448c26d5f31ccb06598e6689e84d42a54d6fc5f19a6985dc17cd5142918cd2ed6b)
(k 8 15 0x51c728ba8d5196254354ba97a334f30a689ab3a91891936678ef1ce16d33c6242dadf98912a67a4639cbb0931752ee2dac495316d4d43554d48c33cf331c23c438cf15e2ea5e89a8c0a7a181152b6979535bf13533a4f593047b3e26a4f4af59cd30578d3534192ea9810ce952698c0b0a664d2af24f41aacc8d306cd931824ecbd01a639dc52f4ccb6242af22d6c08ccb4ab68cc8ccaf216d5e49e9a6ca834c34a639aa32d4d05e8d5a6a6d58932e60465da53321897f4ccaf2b68cc9814f58716b1961590a91531365ea46bc85ead639cd363499))))))
(br 154
(br 117
(k 1 0 0x0)
(br 122
(br 105
(k 7 15 0x619520cf1862f442c61932c097210a574a68918b68852ba8589e986c084f5812fa57461b2227a5c437ec0abacc9920da1a230c4c97a05eb4ab8b3a09d30c4cb1a0d16c4c6a9a362344b5afa10b32421c85885ab64c82de548b911223c5b56770c4c98617a7384a8c911267abac4817214660aba6783e992172214324c129c14e739a20c148cbd0bd2a60fa859321a2314574b90519a2468bd0bd274c356414e5f4c91862f549)
(k 8 16 0xc30aeae630cbb17312e6582bab98b58ae9369182b291a2e574bb15913e658ac82f4a7324a318613d2fa5347d524af03698d33a5f42e55d6242bc538c714642b3217a2a642c48cbb09b1232ed8919610e62c2843c8be9922250b2ee11e4f946ae8ccad606d5745e8a53122e40b396d2ec6d6248930cc133c2e22461760bb27c671ab08d2ec8f0ad92e3984f95211e6398617612e3e9961960fa0fabe88f11a61946c485d8c35258714915904888970c4c8705871c589574c696d1671812b2625d5091b12312c0959574c6a9a1060e24f87b0912ec618619325e95e0a50c3264bd0a317632c2f44cab230d5d304d1))
(br 157
(k 7 12 0x15905648f30456c24cc115d6ac9734473986167146dc8c90b9584186858bf946ac863d870b939451b120ed1fc4f8c506194231497664cb17e30e06249f61c2f45b48d304c3344728619ce0ed1729196732cbb06195d5845755904f9760c4b1a31aaca9a03eb862fd89574132305592f4c33442b26889b17616a799ce1467282c2146c49591f4d132caf)
(br 172
(br 97
(k 8 15 0x9e99d1da176176c689b8a35742f4cb0bd27a63811a5db4a17633d5d18eb39821ce4e817a45d670cf2358d13d17a2841825091ad28688a1060942468bd5744e95e0992ba5c8bd17e0bd344648c52bc2fc9d34c31cd098d5d4634316e795d0bd18234d8d0c11dacc975734734c50608a69a6c08609cf13ac682f5235d4ccb3a17a18a2ce1c4c105f2958d34631a4e8ed6d4674535b50c15741a6468c5634635950a331e182689da8586886099d0c13458d18d27413a635170d334a246bab9a5e8b882ed9130468470cc16741d4b39a2ae8ed5bc2fe5dd5d09d6553d75429434411e5e88d14a679461a227cbb0c70c10528bd20ce9123314cf19639c0e25e87d0bd574d12bc2843a4518578c12849f0a131d9913a1361f44c8c905191a2bcd10d10da628438992f417c478af2742f4bf34dbf)
(br 92
(k 7 13 0x1995b49e88f8638e60c733c73af648c31c9f29c0919ca63ad632c2d62550b34c990f319e34c33cc11a10cb5bc11a6099e91aba31a5b41f469a9a29aae8e516d08d574c10aea3eba9a218b34c2ce1b51f4d369472a9a5b4326428e56646d49d1bf2ce09d2ed931460e659c2f57b0bd644d36345b45c439cc134c534234c16455d45c2ea11e7298e1367386099e12e47c1cad9ace23e4d8cc9751ca5085091f28c6149d32ced)
(k 8 16 0xca8a699e2f44693d1ca0cf314304e70cf2f472873b2a19e6494e2d621669932091b7e1a542cba8ea59d4d1232f4d10b791a27cba848cd31ce2f4c885d4bd27c5bc858e51ce34c8d67434437eb9991684b3a9a1925d56d04c9a60bd31c6885e9a62f8c789198a13e31c7397a248698e759d8d45c192798e504e9922645e9a61322f4d117711a65842cd127c22e0c5182c4a464681231f4a1674b88d118a142608c992a12a386ce8c16fd0b0cb2e6bb83e97737e3449f33c37e3449f079982bd84689d17a3459139d5d)))
(k 7 14 0x625990c4b62314d31b462c332d09977b581067b325a8d598d0c72ea18a5d4bb0a918a6986295e2fc65b1205bd7f3445f8cb175182624cf2a58106857560461c698d096f5d4aeb125c8ae97530218a69992b385aa92189634cc8c48c48faae86496a3561cc344bb15e332182aeb3a1a22f4d30cf2d48f06982d4b92ec5799e39c634ae9a2a18c483c8af1a62498a3da5c46c4b8b1a0bb3042fcd315d2bcc08b599b6358959dbf)))))
(br 164
(br 117
(k 7 12 0x1ce15d1924fa8e5dc27d5309717e049aba659522ec2749f0cb3323345e454b0e53abe179534ae85496357d890578d9b0e64ca95b40a12fcf315331e2bcbb93e0cbb0e79829ccb24c5e49f57c29c09f16abcabe658bf39c9b05788f39cd3)
(br 137
(br 188
(k 8 15 0x177574625590e52bac09a50a9ba26e467d892b2ba82d285b560e92943955932ad2842cd51d2cc8588ceb32187355a55b57d0658e22741024e8a7354664b11a50d5664c934c274344564cb3b41cf6cc5ddaf6045d457b2e1ca1b367cd332eaf85d59f6254d0ba9daca87a95957467ccc96f0e530eaf861d5f6242c4d35f5d517d2da1c12ec32c619462da638a697b2ba694b6b563c8738a315f2ec9d189302356c299533a356be8b6b325745f4b6b0e5784386f0bd1fc738564cb2bc32c5197e1620d516257926294c7395bf07a95914a33ec4afa2342fa625a52f42745e99d0d58bd5f50b2f6625951da1da15e918bba8e33e5657d57445c354f31ce63c34c5a91e1e65f96f5b43563c89d0858bd344ae95e4fb262d605791a2c4cb13e22e6387989f2fd6d1710bf30eb698612e13a5d8bf187046b0e5d986af86a8c334ccd)
(br 116
(k 6 11 0x9b09b22e5749f0c716b13e31d5d16b18e5a9e62ba17a5a9ce2ec2bc5bca682b5955f56b0bb574d30ad99923c5745f55b1972fa56d7527c5acccade17710b67cc793ed5847b0e15d29a2ba46af65f4af17d34cc3)
(br 80
(k 8 15 0x534ae9892ea181534605a51815741cecf84db1ebab2e0c3ba265d7530228e5ac65d5f57456cba8ad39aca8d28afb2a9eb8232e63c31c65caf42c1aac385d9caafafa028d0b2bc4d8932de27cc717b2fc2fce717632e6045ad950b787f0d513e51caf07f332af987574a68fa1955f4b517d0e56246055d0b1abeca8cbaea7699612e664c39750d928c1b25495e1755c4c38af31cc36bc6ac6ad5d1525bc30cb789f65c48c63c5faee15eb596f5ec3945e87297639c61831caf06395e619aa19515d564af30227cb799685832e604e518166425d6f30e32eb199615261cc357d9d)
(br 71
(k 7 13 0x2ba2d635691adac997d34c668bf09f12342cc718716d6ac334d330c31227cc710b30c30cb59a62ea534be8cd2b55b0b792322e216bb89f31c09f22e4d98e6a8cd0e72fc5b46fcb798f42c6655f30c42c56d230ad30c30d5d14e69b3a0b59bf32a64d0b13e638bf07530c2b4c995d18669816b394c742caf8c485da16618648c30c32f4c395d34d7d0d3335af)
(k 8 15 0xbab1e216216df98710b37e30d6b13d0c36fd8f12337ed595e18629c5dabe16a0c72d4d12f631e69ade2d219634c2e2df95ea68c0b2616aca876832ced27d751971816fc2b248d8964c625770c4b26ca9875740a312e65ade0639a2ba8ba99626c4e99927c39c3445d5950bab2ad5a1657872832c9b2ed5f0ad0bd1fc32426cd531217a7395e15e618b596269afa13e2be3f8af0c334ccd04b82a4f331e35e25d0b2d6658549170a342cc7176b78d5832eb8aea5dd9f1772b26259917563c4e93e0cb42c6198f34c0bd97d3949710b12627cbb15d2fa5349d19761c3356332c61cc31950b119748c5a4c97545bccd34d5f11716f16f42cdf885b1e3cc73afa33e63c356beb7e9189e8dfb2e5bd5919716d6fc302654cb9bf42d7d0dfb029e8bd8cb5bc66ad62fa334df98f534af6747d)))))
(br 122
(br 161
(k 7 10 0x2ee564b899a19f5d4d588bb3234c6acccaf20c32465d8d361d7d061afa56439c136cf98633d8957430c5d82bc699761866884d8699862bc5f4d133d23067986bd823cc30c497d2e2518c333c73819e91b1263c6257d1b15c4bb2d56d)
(k 8 16 0x1b11976046fd892eaa69a532a32a2e2d2833cbb1712bc6244da2e13669865d711c16cc48dab655750956645dd875f42c6b58c34f45dcbe869b2a246246be9936255d06a9751a6be82257557465c69a9a668a697517757433234c91b26b6861dbf0ea6185b57129a5dcca99a32a0cf48c69adabe834d8134a624755850c357428c61cc36fc4f4aeb2612317734d7532624666469b6633e392bbb56246c3afa0568bd34d2314617157ccb96f30ccd6bc8f19731257468cccaee187181362d9a9a30eb88548699925758967cca8cf95d15d6ac2fed98355956acc3b4a0b11962d4ad6657d0c30364c348ca9936186638c494639c5f4534beb0e5747906aafacc86593a17117d6cd0b0a92166186a868b1230c26ccf48caf6fc332568e2ada6243beb89952b25f456cd5312d28d89892fae68be86a8d32b585067b125f4ac8c39aaaeb261de2ec27c57c9b2da234c333579))
(br 102
(br 182
(k 7 15 0x14611a5d8d32de0d32ec31c4784f88f2ec31cc365c0f2659971fc32c638d329c136638c315edf85ac538c326ccf06488d30c5f4a324614e69a2e18634c5f4a996ab7b3a15f31e918618a3b62b89590d5a2e61c3cda55f54315308d30c4daf20cf05719e2bd2326c29c60444a2e6985a85aa2e0d52d66797715a919761aa2c45e9960810bb9465e9962d65d8bf21c11a658af0769871873252326c9f07689f2fc518234b513e578d33cd1f)
(k 8 15 0xd30d99de535170d319d45d8f0ef19719e69ad623e65d530bb097176658cf14d34c32ec2986af815e79a3e33c6185d85d89b31c5bc5d986af86741865691e29d2312319229c28c5f8a732abe8afaba3451f15d14e1e6688c35ec5f465af269836674caf9865d83a6e0afa294a3026cc91ccd33bc45c2eced30e22e61c1d36cce0b32bcafa5c5435dc45c3bc6797614626c32e4d98e91829c29cad15e2f4574d148cd314309b1a2699e60d10d13ccd311f1422fc5399ebd8798bb0a33bc2f68f9361deba8af27c14e2f52310e1422f4f3026d1f6649f32c332cb97504db2e6996f30d59))
(br 97
(k 8 17 0x3b433e3b4c497b15aba8469a633a4eaf21a69e8baade21650dbf01a276b6a0ed2b4654a565d750b895a698ce8ed2757d0e90ad13a37e2757d67476b320aeb2e4f5991431de18ecbaea5082ec5189191ecc8ccaf234a246ceb561a51772d579068a4647b0e31e11ec399917b04948caf50c6ac698579991b3091b56df8ccad6d28d582250b2bcb530e3562d6d29a6ce8ce848dab3546986ab0e30e34d690b1665790ad1a52f65786a8ad16acc8694bdb562d5871872f669a86beada18134a5e84e8b534ace865d8134a1896c5ab53417a678ed0c72ee6ac9b2863bd751594f563)
(k 8 12 0x1922fa364951232f433ca117e11a354cb0e71e648c27c509237d427c48c79bbe658cd9231436fd9d0cf0cb0cb5b4aeb260e519e66465a46df8534cb17948ca15ac7d0d519223e32abe8d9af2bd86a97b28434c364cf0d319e2ecd50c708d33cbd48c32447c9d0d52842848d32ca703883a9223555d123091b3a5e5935b464cbd0294729752b4aea162f6a18678d348d7d19d2fa19d42dbf534d10d119327c24cc71760ef27c679461769186492334d17))))))
(br 137
(k 8 14 0x21627673b0e1ce1ce698638549a67aad61a157c355771a15ad5d14d064b0e664608649a6af96b2fa61842cc70a90bfa16dc860b322d62859d32c3acc90a39526c8b5872a9a0bf4ed8b5b45745f54d0af0479ce5e857a1610b5dcc907d2c42bc479862fac5ad669b022164ecbe864b3a10b62d5306497a30e728c5b32afac21ca5745edbf16f65c65cc32d61ce57c61b460bd30c39d6b0cb32a1a32ed5d05e9766196315d34cb5abe17615a2be2045794227ccb09f3245fcc718685b3a1ce1a65788598e16b2f4c3181186ca8664579b23945ecd51a6ae8ed6bc17b654a718e1ce10b3547394e698578d35ac7683648d18e2fa699860bb3549f62d59)
(k 8 14 0x6156b2e434c5dc2a4ccafa2fac78c930c29cc9857b0e2fab1862dc130d6b16a2765dd5d3d43321965e98618b6845e8c95745f4b55b45ac284b38ef2d616a678679861722d669b1e1af5acc795eb1858ccf19630ccc8548b917a177324cc932699ea1da574c38af0b915e728284cb3041762ba619d264a76c08ca85f4c35b42bc1f4cb15d0e92f4c34ed610e50b3972394d30c89ca1426bd7b2bc15e172698cb0af31c9961431c699850c7665950a115e6546cd9930c0539a664869899304f504a9aa1aa3a59306a9e6ce862d7b3045b54319d12a6995e0bd98e5099d0c13a470c284bd9826a986ae86444c98e0a11367289f32c28cc33b559)))))
(br 152
(br 118
(br 198
(k 7 14 0x2da0a697233258c45ab27398a2f233acc8304bd1ca64d5908fada23eacb662b2bd93532c2f2b68b69721feac98e2822da182bdab22da448b933c05a9122656d2c65ccb394d2f26582e4c539c5b45c97933c664ea99d56589)
(br 204
(k 7 16 0x7f1d6598b18614608cd1fc4f4b503fb0a2d59d04e95a3041fcb55f55f051c8d28c304448ad1322e47f09913611226410e409163f8b7b125aada2da9a82264f97957c44d592dabd99609b2be2be2ee4c98948c9786693e658e702356d32cc12ec2925a8bc9593122d45d0b6a925e4ac90a2b23125648b304cf1632be15a3044c9895b42b45b485159304564991fc5245b4b94d4c705b5892e4bc850989564c5)
(k 8 15 0x31219229ac48b185a89d19e3255f52457d790508cb57ca699ac28b18c2b12be82e4b504cb0a4d5890dc844c892d4cb19e0d25ea9218e2ec31c7915307130a5a93530431d6332427ca9864abe306325b917217a2a6a4af266ada26a066b0a1967297230a4d4c953426a30ec984d4b56e4669920cb18e4cb121360c726d893956d0e50d09ca2656d5e430a30e648ce8c4b56beabe58c61c18e388b562466adaa4b021813125e5670bfb12534be8c558c17b47d7d26a11f304ce839d1f624bdb0a5bd590c48b9135312192c28e56e411a72af2564cb1890678c7325356042e40d2214c1060af2a999262432d592f41232b422cbd32c638b519e3354908b0bd6c413651b3a146395890bd8b922c5a8918d3aa6504a31c356428c5e8e5624cb0e8aa65046483c93e302c495931d1f02f4eb32c1fc4898a2d4e75b5bd)))
(br 160
(k 8 17 0xb69e60a71852ea5e85693eceabe2e62bcbaa8e16711653427c45b1a628458ac86fcc99671fca916718530eaf9166595a18931a2b4a918918922cbf81fd9d57ccb2d43123149e9525c8ba85498a0cb67c8b2f45345a98d1592d2b695e738ba8af0ad0a953458cbd624634c50f35b4c707f91661c5dcb697f26c5fc5256d28e578c518729214ece83fd9d2ed5f3542ce5b5471472ac39caf16d0b9ada659a70cb0febb8a3b36bf8362a38568c52041fcbd39d5f34c34c5ccaf84ead2ce832db12de1d2b38699895a4bd069ad264c638c999609115e69ace568b7869ab232eb4b1a1a618a2d269869abe19615639cd359cad0ff0ad5658d16908b56431d5f2f57506a95e31c1fe57cbb09b31ce50b3306c385d8c715e54d670af1360e71b326c57b7e598de9675e4d304d8b934c34cb317631c1725599d1a72d4cf16f19b33eb398732c8b0d51fe34c24c4586297616924cd339d935b51f)
(br 188
(br 69
(k 8 16 0x698d8b1232e59cc3b66a98366698b79973bc355435a57d1890c71d167c1a3715991823327a5ab5a4ea9b15f46ac665493aa624d898533ad6abe0bd6246258556454cac92f312c689182e466b42152ce98957c57c5ecafb42a385685c97a674c6ab2ba86cdd11977147146c5d15f44c8e884fafa2be264d548c3346386aa46d086a95f196cd81aac395f524152919ca635891d11ad38a4088fafa0992f4a4b72292c48cbb26089adedf8668d9b7e65d5f6755319d17a33ea4ab20cf1a66e4c0b62a3ada1ab0cf60473abe5645ecaf987152b69730d31ca33c2ace759d4d)
(k 8 15 0x2be3242a415228466b3aafba207115a648cd0cbaa666ca39770bab3aafba22f6315b96146f4bab120af524729990e8aa60e548d8964cdc8ce949153312c99920bd744dc98959c51c58d533356d1536342e4334811693247a43559937aa4989064ac6624a95f40c73542bc918d597d172af95334c57d81534cc817a919a6c6859c8514724624630ebe96a5e86b46a90a19d5f4b566428eb399916ac098d5b49915918d61456464c6e5692b2c2b7a31ad6852834d5f324ac99a2de1de34d590a157d9d0c90508bd6b55f09f0d573447d8d1ce09f1aa5e89d6755906aab22b2ea95a14a32434d5933457d895d454c1fcbd8eb37e1d6508cd18131d5f5340c115e34cef17750ccbad2534366de8c15642842859957d7d0a69592a6de98d0bd30433cb51ca15623ea385a99e27ccd159312246bb88faa6c986b4a4b7a61cf0861cbd152d88ce8996657d5b4a7))
(k 8 18 0x17d147040afa0e2dc9aa19ecda463a22d26645fc9f5f45f467b3615e32c32ce751c9aada58c32eb489aade37232e6e56929215a6746ab32172608cc9321d664ada18e5f467ac6a9858d491d95f47443ac6a86a996176678609cebe84c8cb292c2b321ab13a58c22dc520464ad211332c5d86498ebaabe03546795ebf97548ca996314933a19722d6d57d8903246e40fa2b5b1126635891495dc5348d34c524648a498e6aa46b69730b30d548c354d31e61e639c7f0e71aa3349103f9ce89849b3e1895246a5755ec1265f4e73ad5f09e99731c7596f2e6a98a981ce659815f45f4c9312af9351350c95f53d31a0be9023255f15f62575032ce50638ef524d50d5325230324d524c4f98957c3a2af97d39d6d2d418e5ecd51b134c1eacc8b395f32dd515f39c3bc2de5dd23336698e760447c2be8fb3215f0ad48d8913e39d81032d9930a6a9356e56d0c93126054d06256d16d5dca99a65358d26587))))
(br 154
(br 117
(k 1 0 0x0)
(br 127
(k 8 15 0x15d1e45d85e9730bd564e51ea1caa486749e942c098e1731ea638bd0bd18e574a695e39ca48f315d08d6341164695611a4982e4bf926c086747d15d264af1812b25e973043a4660d492ecd10305773d428c31a5c844aba7a8534f5285891770a3625731a9172152cc8254f512629a50b121675dc588f2c082ecf5146a080a3234bd0bd2ed9d15360428c63851926b9ab21751763f88b183246638bf9832de51858af6a482ba524b69592f6468448c48895cc7b45c112b69620f6688498a35042e4b52bccf03487d1725b4ed2ba2e23123e96a0b9624c51b90c09dac4ace181312b38af16731cd118d564cb)
(k 8 16 0x635bf2ee17a5b56f2bc3065b4754e18ceb1abf95eae83042cc8b33c2deb99a619e1822ec7f0b98bdb16cf95f34ce714d15f24c5cca117a63860c19e6649f5cd9f19f63431c31c698e7176cf85ccc1946678698cf6357719f19f39d7b17714339c2e633cab0cf31a598a327c1424f98ecb8c496d2f6b795e8b82923126042b246b1a5c8b68b96646245ecaf2f5171820bb912564c10ab0c12545e972ae99e18d1891825c55d2e4312cc8c1564a085d82e9260ab50d7b1667398a0a695d146578c145cc919614d604a48564c499e458d5aba63424c28cab0ab146778cb1cec38ae8bd3042f421439d675346a4bbaba2ba635592bcd10a9b025c429a64b1218d54c564324d8b32bb8adae233a2eed58cf8cf6358957408d6349116f2a631a4695b28cd134cf5)))
(br 160
(br 137
(br 175
(k 8 14 0x3446a8ba98a16d61cba8b11b218a6a84f97a2d48b39c52418722c7f36413c62ccf88f31413d8739c2ce6c9d659814e7a9aa09907f59cff08d22cd92ec0a924c8b1cf29c0b95d48b14e338bc84585c952cc845ac6cf87f86294e3321d6ba93e5d829ce71fe16d2d45c8df9d608b29cd924c5db0e2e261438acbaba5b4d08ceb1a5e40c52758519d5e5cf05c916564d4967664744e39592da3d43d4b6856ab2ceaea3f996362292675170a71322f417967ca7166a38ac91e35216630e65aba1b369d6d30a5d48139cd3)
(br 105
(k 6 10 0x204b3a2e2daa38d985e9562bc2ee62d3d0af2e2ae8bcadaa3855a2ecf817527a574ab2da3f8224b695657a8e1a71bf0de51ccb2ac1fce75dd7f)
(br 182
(k 8 12 0x1bd61c3649318745c61ce706cb62a3824c3549f45c34e628d913e10224caf39c61c24caf1bd5e4f3073b561b162caf51c2bc5e54732d9f015e6296a738458af34469c62c1fd873443647aaee2d2365671671b26283d4a48af1264684f98a6a9762f262cbb826cd561c3d5670a9364c70c9aee1d161d790c4aea152d59930bab3664d790cdb56c3ace2ce58c69d752ee61cc998a659fe1fe1a239cc98c76ac3fd7530e28e578ce857b6215ec681665797932dab6fc0fe126d59962ac6acd098e1565d8558a39e666caf59d7f)
(k 8 14 0x2ac598bb0b90fa5d4684a39a95fccb1b22ea27c27c9314a638344e707493e638cb2bc3a431c5797a18e0cb61cff0cb22c5fcaf3542bcbf9ce2fe1167f9b21ce0fa5e4ff0cb17a2bc5298e18e5241f4459ce29a634cb0aea9a634af0ff292ba9a22ea122c68a5364a962456c3d56718d2d231a7385d99631cff0c6b3217632c9d27c33a32d672bc6354d14709f0cb3d46387ab267faea024cff1cecf859cff5fd631ab31a2ba7fb0e33e458ae9870ff37eb395e1ab3d57562439ca38638579cebf864cd48af5fccb09d02e4ac9ceae95e28c19f574ac9ce458bb1790af534c71991a9274ac8af32c2e6675595d49f65cc5))))
(br 117
(k 1 0 0x0)
(br 127
(k 8 15 0x14339c7f0a69de578b98b995e0fe2da5792634e15e59cbb96f0fe448b550ccf1671a22bc6798a14d14ac487a98a2d22bc2d4cf1cab698e55825429c3d4ef11e294b50b518d224b108916a5499e0b517547ccf3142da1749b07313e628ef31ca30678c547c614ba8635a962421c7a8c55b573022d8b15d6a5a31a331436662ae60e547cbf9871a32be69cbf8c511f2f25ccd9b0ed488b2ceb69260a9574ba88f9792e6c68578bc9ea30e69c51b5605c96a678c49aa3651f0c3b96b9ada366634ba87aaba5642ea2d2b3926b686c94662b262da3443446795e3143d49308f1672a4629b2525632ec64cd985489d30a2a6aeb52199624ba95356418722c4397968c21c725d11672e21b2e0af2c98cd96f18959cbf8ba97f64d535b4cb)
(br 122
(k 8 14 0xd108b94a35422c579561a25198a1593549b0d557c2d42f2a682bc44b7a2d56d29418a4586295ea38575992ea5b55933c14a224cf06895e28c2d4c519e17333c8b2acef0a511724c17556449b4e2245a99e5d85b4678fe2d262828e688fe1166296a1691fc9d049b2e5785a88b1691222d4c52cc57cc5862b66294614baab25d9ce1ce0d3aa6574ab2beac8638af9b32f40f2639561592b45c96939c930aeab2678cf839b0a5e467d6d2ea0deada6159f2ea3658b15d2da57a8e698cb)
(k 8 14 0x584b68314af0af34c2f4c719e4985d86394652859da118d2954d0d919e2f55d073877ae66246a45fd892ea8faba19e32cae9da06a4e95cd5d2f21a6c2b7a05eb12de8e50bd5d56d1830688d515a31dbd1cc2e4598d10cf26c22cc51de4f860d4732caf05e98e2ac5d8cf0bb1b30913bc6782747347c17a4389d1fcd339c1666989d11a1cc679b20bb18e8f93e2ee1a247dbd0e71ccaf0e716d54cc18ba99957ccb6343442bce705793e678b68af15f5d4c729559)))))
(br 166
(k 4 6 0xc09fe3d4604a70b09961922da5cb0276969)
(br 164
(br 174
(br 172
(k 7 13 0x2bc50caf870d6d0c71d6af8ef7459d2fa0ef67581067d9d2bc75b121a357c7794366419d334cf1a613e8985b47793e32cbd95ecb86fc4083bcaf943744a16740af284ab0a1675c50cd1892fe33a3ad771d13123a59f2f5bd0c48cd2ac7699d1aa4e8af85e9fe31233e3659d2bc3fccf833cbd2bdbd0d93348d5e42dabf8664cd18eaf826cc760c58c6fc11a7fb12bf95e1562ec6fca319a18ec18c195ebd8bf9831aa0cb60caf65d1f)
(br 175
(k 7 15 0x21da92ec31d8348d9d2fa0d314e918be97624659848c73b0ecf9ea2fa2467ab021aa12361cd8818760c31cbbb56e8a46ce8ed334e2891b12b68674768c19aa3246799a625630a90c717a4d822c4d89d2f41fc6748b2a4cb05f44e8a76acce8d59aa1895f57948c35254ac619ac19767f8eb1852f661c19ae8af22f2d8833ab68cd3b4beb2e30e1cacb872872b2e5d8d362513)
(k 8 16 0x19e35660cff5b4156649de0ba9ea778cd0ff50d7d05f4bc9975dccd34c60c898cf86a9febe8be8cf3d5890e886a9ea6045ecd699acf8d699307fb3a6b42acaf17535ac399a67d6d0a3066b5ab6ac62865ec8987f99a6045fcf55f415e3bcd5055b3e3557f19e0cb3442545499e0c3979344a917b3945ec489aa2f26c9761222f25498e2ea2bc4a89d324ff0459fe69cbf86a4ff61d6306c88d19f2ac2bcd561d1362433a5d8b30ff09f67c3347f15e6585daf60b6b0633aad97926c5498e0d127c7a85595e17936411a5d9aa0d5af2549a213623cc93fd890334af11ed587aaf211ead9a60668cb60caf14e0d526cc70ad99a5186a8ad97a698bc87aab60af3d5832acef5dd23)))
(br 186
(k 8 14 0x16d25e0f51890b560d6d48c226c4aa6c385bd6d3662da60d2312362497af20b7adaa99a22c615a2265e8de8bd3fc1fe4d8f55f589032e5f56933d7750c32e679890ff11f69d530306479fe5d99319d31c0b36cca199e1767f99abbada15b32e22cb79561972acaf19a057a466697d09f19e7f8d128c19a58db31435f45f5832ecef0a98d596f2d2bb99a226be9a68b86386597b44c3fd810a318e50d630c49feb686acb797b16f09b5e5530bb18ec1ada668b79d6768668678c726ca18d78b699d5fccb9935e41cede96d11f3b5a316d2f247cbd9a234e50c7786c9a61775b4cb98e15a60cb78ed09b70d8945d59)
(br 158
(k 5 8 0xaf8afafa0b35b45b4a994e1135f4d885c5b1166674a757d8705bd135b4bd85a8eb57ced)
(br 182
(br 143
(k 7 14 0x33c578c926c0a99cadf91730e4d854c9b22c5598e1165d8558bf8c71b2518bb29c6f4664de9da1813b43655f61ccb1232c235418e918cb60c0fe658cb8cb26c32ecc95622e2ac4f8872cc3662ac174ed26c58ca333c65cd354c13661d231760ed2cc5d99e102744589962fa246d88cf34d5f334664578ed19933559)
(br 139
(k 8 15 0x19e5bc2b4cd0cd60c18e5795f2de2b257cd30cf9ea5bccf0d5067aee57c60d716c467d93334b31bd2be0cfb7ac4ade16f6f4665bf5dc5bd7d3260b4afab78cc869b02af9931990bb1465a44d8d3362d5aee668362d59922cd8717d19f19e5585bc5998e34c34d5f44c5f4ac95e2a657d6365c14a668af033c5791266b62c1b3a1762fad5869abe5dc3342fad595ec3a861a610a6786a98e10a19909b31cb4b3a0f2d88af9162bccd0cd61c9f0cf15932e624c98cc9890cf64d7730edf8d89893265c59f1895f4326b88e895919f5c4a9b3a18e54cd88d32b4cd6f579)
(k 8 13 0x32c335791767faee1da1bd6fd792b20ed54d8915919abb8345531a6beade072b7e6c59d0cb61c34661ccb2d46245d89f0e516a16a4584f99a658d35e42d2cb8cbb6233a27c674b5312bc966af8688d899a3943d431c778cb15e66b0e2be2862865a99d0b52cd8704695f0bb1debb82f4cd15e69b3a09f2cd8715f1fe2bd433443340fe7f832c7f1872cccd674a19dad586c55f06059f2d2df8e89b96c4cd16361d9715f0d56642bc2ed9f64c64d97072dbd5f4d8b0e0d11aa2d4705695f57f0bb9fe11661c639a2362578e299d33c664d50b12b272864ccfb7a1bd6c587625bf5e523)))
(br 190
(k 8 16 0x3c23943bca197b17b625bd0529a245d99051a2e5ec0d3705172d25e445cc086795f0a33bc69b32ce88b831cb4a2e5e59935461d7b3357716103b4689765e52357c5e4ef18718754c3249b07d33ebc861ced1a2192cc858af2af8689de6384d88b9de5180bb2759d45c335795a45bc5dd690a31990d15a4cf67d430ad067a3ec09bd0e533a15ea19a22be6f5875ecff0a18cd19e8b86f5893447058715f0cfa2ec49663122d26aaf27a8eb15b0adb32af8afb0e0cb13619a7583959d67c61d811995a55f15ecb865caf936bd8bc9a61963ac5d8d35bd13)
(k 8 13 0xc495f0d6abec0866ac60cd57d1312f3d457c66ab20f5123334d52c230237aac8324d53357915f15f1aabc9892b24e857d7915947cad29c18748ccd30215b335771d62f62f261c33ac39796b55f3128996a2f623e23559067b021663251318131c758ce80e2d6b0e58db13326695957c2b25dc26d636f489b12768468d91592c63543d55f1da638e708b33c0ad5a4bb1666683d4ac936335970bb07fb3a564a30bb2b42bc669921566a828ccd1232f4334b533cef15f1772bc32ea9859aee0ad67491abe564cd34d17))))))
(k 8 13 0x1eace9436b4c18c18b796d54d810bf8cb1ea44c6acceabe58d695f45f4afac20d92bcaf8214cf18232cf55c43bc3fd671ad58c56d7717f1de1ea698ff2e2a9834d7d2e2b68a9889ae21de7f8e75843525c5130b09ce6acb92da0c11aa539eaafb0e30215334c57cbb9aa2d233aa98d533cf50d6abe60c3557717f1b232d710679dec09fe2ee32e352b6a8e57c0d93542a4ccb3aaf8d4ada246bdae21715fc093304e719d1ea6aabe1b23543659d5dd6944d5d0c90599965c832d5f059996b6b322f62ce2cd6d604ed)))))))))
(br 159
(br 117
(br 160
(br 108
(br 182
(k 6 14 0x5b8c3a8a408548bb1711452ba2cdbf0b728a5d902ce82ec5bac2478c50b3176b38b382a42a547514514bb2ba5bb160b8952ce858ca962c5d8b52ce16e629fe2e430ec58c591e0ba9025b96659d6f)
(br 175
(k 7 11 0x2d216e9b81427989314e5b9fe2e45cc2dd131660a124c645633fc2e25ccb1b1a5d53718d2e4bb05d9611fc2cc264bb23c2f4c69721724f85e8509722cca752c14e418ca9e60b73a430e5bb166985c4b72cd6f069d8d32ac5859d8b1fe5bd9130a0bb3fcc58c5adec3861d911a3614644c2ade0c53fc5c96f5ccb38fe3366bc28e89b1631ab9ae22b22b29b8f51a76542dcff6755d)
(k 8 13 0x5a4ad8b386db3a166d3aba15962c16ea3aba56c52d6727462c654f305bb166dade08d6345fc2dd471953cc738d394762d5d2e458ca685b8c5a964e8499522c656cb3a8a0a92dc8f18b18d2a462d4b29a5cb6615b18b5a462c6759931aa585ccb19fe584bb6cc2e565314474a68b48b1b1a5484c85bb4e07d26e42b62ae94b18f30651d6f38460cb4831a5b9fe4dd5b15b59c4745657531ab7856cff2b21fe63447ac62e46356f0c696eb08ba969534bb0acade5842844d8c53fc5d4b952c16eb78b096658c35656cf31672de62cb19b61a7754d5b0616e9d9722ce11160d8b3325845855b1831e6b793a16f3cc58ce74dc314d185c8c558cff57589)))
(br 114
(k 8 12 0x1852e630658c60cb498d57d8b2c22ca0e631a2fd732c6afade1733fc274b99635bcb0b1205095a7f8b1b0626c17a5089b15a2ba2b4b32dc30658c652e62cc634594ed6d41a568c931b15cc3b5832dec28b38731665a4ad57cc70b798b2d25d8a717e16f2fc5bcb0976c4817a4196357c142af926639ba33621c63cdb15d57c0db5bc5642dd6f51d7501f4b75bd5d0b76349d03185b9b6b791e316312488c6b52565610a718b24cae96f0b7abe24cb731cd3)
(br 162
(k 7 15 0xa95ccc5a8e18b2ba1eabfa8e594548a3ae61a516642b1e5bcb71ce69828e699ba0b9a76429c20579a66e8b48599ce2d2a39c25497e16d2ec708ad1662e41ba3845c89921433663cce90a2e661cb3a7639ca907ab4a4e96e15201ccdd214a911a2243c96e1ba4c82a4b72742ba7a972699b61a51ea5ccdb16d4bc5bc6996d3ccc7)
(br 174
(br 90
(k 6 10 0x14931c2ce5e8478cd94e5b85f88f3cc73847926698709721c218331c6996e748d485b8ff664548b90930b25845cad23a4c5)
(br 72
(k 7 13 0x479426d9762d2276548c49ce264665653142e6332b280c594246b0a76a226d9720c58c5b124e85f8a131cb78225894dc57c7796d18b624b936c6297a2b669cb396f31617e584674c58af9664e8c596731c59cc59725e8b38ad9725487398a698af861d5f0f334cbf15f2ec1a731c9babe5e8639523126296d374724cc8ed1a90c75254d05bcc75249db12584e1)
(k 8 15 0xe92b22c22388936c60ce1070b3213b3a5b12d25cb4a374b70b7147264264bd0c5a8e2f4891593a416e6d94738456ca38f31ce5c9a61731ce70869cf51ce4ecceb4a628ce8498b497e11a2d25b9766e8a38d397a17ab79a60db2f4e91b13323323b4db2d25c8b78b918e7084ecb99c2564748b93155f0709ce5247485bdcd30a5e8ac84d8d308d2ec654b73746c4b94458904e8c762c3cc23a7988eabe0fa7f98e748ed0c70d3444b90a10c197f1f5490ff3168893b0baa6e1634dd890c4b1657cc718319157d6f2f46a462cbd674b68c48285892e4ed36c10a60cc706d8a131d491492fc7393b38436c0b75cd832be51d8b1894dcdd0b68ff2beb98a69a739cce93b314a9)))
(k 8 13 0x2dcbb2de2de2fc4dcbd0b99fe3cc2de88abe2be2dd8331c57c2c6509d259c62cb68c716e76850862d892da769722923bc58d892da57cbd36ca90498b92a45845ca8e15f2ce54ade69863da716a628b08498ad8bd306d28bb31c16e69ade16d31cb096f1727083fc73a961ce5d96f31460c525990db306b991117a1a55243624097a17a88ade12660caf8888bd36c57d6f62c2ce398a698e03e9762cc629d26d8639ba384ff1730c1ae6a69725485a911312292af82e6c58e61ce5a98a36a62cb797a13b2a4444a496e16e57cb7858d8b224bd1720f52763998a6d86384f8812ec548c53745ccc398f18f62c538b086355f62dbf16156c665471470db57c79ade698a48a596f614474c694d2a41b6b998531ce127569)))))
(br 118
(br 136
(k 8 14 0x66b02a695d189054aba9e811eb28c2abe668b1aba2c6baa920e12fc304728cd2dd595bc38436ce5059a922fccd0cd2d561159332624b094319930aaf863571023559574235714f423565304286c68f20b75749d057c2349f565852ca17e0b76055f53431aaca8666862c27ccd53457ca6989574a905c44a9526145aaba709722c6049b36a69521c22dc2dd6508f15216e70926c18a68a92b2798595494bc604534b92626641e64fab2262c48598b7aba2ba29c4f99aa4869d4d2ba664c4865599524a957cc7)
(k 8 14 0xae82ccb90db395656242e4aeac20e12e45bca90c9585810c296f30e60c1b69bb12ae86155f604152b7aea2be2be36c19a979c2b7b3215d384384cd0e557c3359d0c91665bac2a481829b89d1892e4628e15740b9384db2be72ab205d8bd0db2e4e55bc2e4c10b9292668a493a98827c4699a0b699aa38c0a5e548978598bf5942fc10acc87a97266a8e5b828e54b025c462d5914d181564a48c094d0b8a8e4f952cb85cd475b43342846696e2e56536d45))
(br 174
(br 142
(br 127
(k 8 15 0x26460829a3122e95234e608b99a726435660d892e25a4b539c2b273aca62841854ac613a69cb2891314bd09b1712a42cc608a718314ec08535695ccb298a2ec2d26298e176286609d215214326c0e24db062744983156528c598de29cbd36c644352548c396ea48b395e0c560c28c9916616ed1b020b318ac096a07d2d42b6c492a28642aca16e52d7332415e1065d9520f31f4af96e15f62c5b94e1822a45786247d2f4648b896a60d430c5b12093316d1abe50c0bd16a325bf624a1b064d8c58710c10e2a18a18c1b164d9635b45942e6cb8b8881594af0b28de518c48c19365d8b89892dc4c8b98b729c2b6549712d4c53642cc5a85aa8617350c2cd8529c615750b5314cd)
(br 162
(k 6 10 0x2ccd31c22fe6054714727c1a6a38b298231c50c65cc5a8e6c8cd2dc3042e65b8d336450ccd3cc2a4a48d38b89811f4e90cb87d2dc1a63e95234ea19b2336534cd0c0b4e609b63025cd3b)
(br 155
(k 7 12 0x694c48b19732dc5bc29c2dd7f44cb98c68b898958ccbb4e6d86ac66cd7a263026ad8b3465b878cb70e766cd59663243646bd630d919758d8b16568cd59261716357357c3a4594b896e5642cc654b28b29a76042a466a9a5b85b9713145fcd3ab2cb834e549b62de2caad96e15b2dc36ca931c28c2ca6055b2fe5b8d596616e5a9b2c4832ac09ab1815cc365712dc68d5957cf3)
(k 8 15 0x61cdb073b4eac87085f81bd8925412a508cd29cdb0db12a4984a8e127c3026d982c18c099b0c69ceac96e1b239c2cc2d4d324c5a4b7049b8ad58c09ab2d2648acb06af8c0975306302c8a8e1662926998b0cd9a6169594d59492e6af96e60c34c69c6f015965ca766cc1943214608c1b12f28b289d634db149065dab5c4b29b617150ccb96d6842d46289d6245fc5fc99564f35bc06f2f418a5eab21a64c9e632431631664abe4986246ad715bc2855b171302565a71a32c617a1d2625636ac2a4f50b1b16c08b7a92af96e18b182399591e618b57c9360c31469cb196e1a73165b5712a4274336b88b8b4e548fa14232e6246258129254862ada1527089b60c306336c5a26306498548c534ca736cc7))))
(br 136
(br 164
(k 6 9 0x2e69d98928e2be2be2be61d652b2cd8cd96560cc7018ec4abeb18bf8d2866b3ac1879b12acade31216e6e86395237a27cbd0c489f2a45d4c199509d276c48fa6484e8649660ca20ca7334ff)
(br 166
(k 8 13 0x27c6445fcc1b0232239d632765c84685c94327c738364e70e72dd8356466c4681713a5831b2d68ac8cead2cd9b60c966c644db04891a5b874827581364ac824dbf18eb493eaf8274b719233a4f97151c2866c8599a615f364b90911c2b49cec583849d04f93a6386d9523743160de265ad274b29920b7644165244b757c6b4234b72cacb82e5972bc2dcc90b72be5d9b217614e5b8a91692cc648645432be5c99a7f8d68c88c58cfae661dbf50c2e2a1b4e66c5a43849104a93a5c8cd69561)
(br 175
(k 7 13 0x31260d6719519566c34d8b30658c70cc1ace638598bd0c9152624c71760e8b2a274d90b53245c58b2c65b9fe1652ce2cec3b322cec48625975c4654c896330a61cb3b4e06fca970c70cc10c122c6546c5d516e6cae258cc298362cb90c599b5c4744b1b2219d2ca6c8b2b32ca86d99506eb16a182dd8b34c2e5131e6c4816edd99d66c3a5895656f)
(k 8 16 0x36474b025bc0b72d5812dec48c185b99236416e5ca2658c37e30669cb765c3242d4b962581664195664c91633643bccb864891625813fc336c585cb0261c1873166c9631f4c08a1b1215218b65ca71c36259b02a42dcd91bc5397231d8336c67c172d3b021721432e4d9654f3058d430d7b06c59727386c8bd0b32e42bc2cc778c495b26cb519b2dcc90c18b36fc738c48b366ca93fd7116f03056369cdb0b7b227f85f85c8c118e16eb785c9fed7870b8629d830c1070b064e9ce2c6312182b28e760cb3b4a0b33fc539973161c2c18cbafe1a61a653adecdab2062cd35bdc102cce1199324698cdb165c8649fecb85999918b56460cc969547))))
(k 8 13 0xb909b86dadeb2b360e133aac82d5652dd8303d44fb16b898916f332b295702ca6cae29b879adeceabe2e65bc16eb28cd3cc66cc097305a9e6b7abe2b20e12fd5f16ec1a920b32e4c185c85c96d5858b2920bd57c2fcdb0db34c709495bd470a11522c2669835345fccb8364b297e34c34cc0b363362ca69b2e5b86983049f0d9302564a6859842972b29a62e651cac82e48519ab296e0cd5943345c8991d2304b7152d2b3617eb69b62fe2e62cab896d2b251cb73cd45)))
(br 90
(br 202
(k 8 14 0x181292649e61b22ca56cb0a92978665492d26055f13d1810cd5256151c2d2b787b0c918e4986393e2be5b8a4a5e988325691695946757531a1b7594b7823d5b0d330eb3b029e84bd995240c96043645b8c71a6cca7a674c683653d2f56112f2be2d25d561335110799b216e97813e54a5e25e5b854a8e66a8a0a95d417a2be54aea648664c09b21fe1fe2756f0ff605890a3b02302c49929e871457d37332c0a9230655c19b34cb70b73256f0c198e5bd9905e9927fad218152411acead216e284a91811492dca18ce8a95a45d5713643bcbf0b731c51cb78cd2e269830e97a92332364a4b025a4e15151d)
(br 195
(k 8 15 0x625615241e6b7824d894f55f0b7a922be0c957c63a7a498664a498e366b096e16e79aca12f16560d812be2be18eb2a9215f1fea59492cab88605892be5c416ec0aca63466ac28885b4b909331cb784f55f2ea59cb68d3aca0b6992c1ade978306b7a9218e5bd5f2dc73831d5f15f324ff4c45842dc66866a5e1a6c7acaa283cc3ccc760c18e6056d2ea2da6243256f4f45bc5bd695255f0c70c75243cd6f5c416968d5f16f19aa48b4b6616e3cd8f15f3065bcc926eb28498c90931469e9fe070a92102664d9079b3ab4aca0799736bd652ae59c3cd435c5454742d28e8b299d5253b)
(k 8 17 0xd33246bcb71fe2841fed79723a47287f98108522c508b7364b48c486c8b0b02b2a5e1892de694b4aca16e5bcb4ac25b55f0f30668ceb0a16e9eb322ca6b5691615b55f1ce2be5bcb0a5ea487f8b483fd6919ab28b79895d4b6abe39c2eaaf831d5f594b6a5e988c1869431d9d5a45a57557c16eb78ff59436419d5bcc4abe3126fd8b0c91b27f87fb06b486cc5baca0d956cff6053d16933218366467569594c485b52f6054947416f2fc16e669e62d27facaa28365452625853b)))
(br 83
(br 195
(k 8 14 0x50d450d3166665650b8a7ab0831ea2aae58428ab985cd9d18a698b30136668b75158f44d6536c2e6a28b918a2cca18d98b68c7ad2584b29a631eb994336d4d04dc4998f68d6505a462a9a8e8a6ac206c96e499b35957314d2c2599fe05baca1753fccd5241652f6314ff4754b0508c51667fa9ac189e9492c26745358b08f18d0d9534b36cc67cc5b461655249eb061b3534caa860b94f44f44696513d584db04f59d584c596e898b78889721664f86392639c7fa621ce1b2304c192644c31c68d6f34ca1a3aaf8a282dd655253b)
(k 8 11 0x30651c5bc334c58cb8c596e6ca8ea28b089bb3aaf87284eb0208d365455641766d88505cabe2dca90db14509f5d547275311752d22e631caba9233a33a98abe2ea6956103326987fad26682b4cd695495942ea6684a85099b1ec5bd6509d39ce51b2aca2218117b147584b88b79815959b18557c2deaf9766c86355f2a53d07087085e93aa39575a457cd9199594668c08d90ff17b675695240a96756919a4ec14336d575c4334284d9169674334cc8d950d655151d))
(k 7 13 0xc58bd8ff3943625bce5524c483742ec635a9534e55841855355f14d585810e55b458432a2de5b5b1394cca92b285498115f524b78c107fa92b696547429618e2e44eabec0a622de0c7ab6c0a3a16e3846d8d28b6b02199694509492dc5990a0f331c698db1cc63d6f05b9b25daca53545))))))
(br 108
(br 160
(br 105
(br 162
(br 183
(k 6 9 0x4742c25fca3b165acb71e61d215e15ec985b9d2c585baea16e62c62ce15850b0c59a339e65cb683a50b69cb70c78c7b168596b36d63)
(k 8 17 0xb6902738930539726d82a45f15eb586d86d93218c498b70b685aaeab1a165ac4746e86e826c811e624c5b88991ace84e8dd6d5691751976754d06dae65d5910db31e29a675872d258c2dd755b4a976c39c39c9912642c3d444ad6197216ba8ba98b2fe5356917f316b58b494d2c65ad6d2a458cb48e08c597f07d2dc9d1630ba54aea0a962cbfae20f95fc42d630b1a16c5ada4bb9210b1ea2bcb71b319d1ad5857f2e6316b5865c7496e3824085acb709b1ea4090a0fa49aea1265493a2c6374bf86ead6c68738ba97f564b8a3a2d61aab896508592eb091a2b62e2798c79ce07a9325b8af1662d50b2d6b68b688e9ce0dd2343945b4b958d0b16d11a3956b2ed930c998b0f35cc3465b8b319d33628e7a9b639c79afe0f35fda77042fec9893113113316a39a72dd971a11672265945b98b15ec38c89615c50b1a10ceb166454717f69d6d07d07a8e162c2dcaf42c2656d5ad5d))
(br 137
(k 7 12 0x9d16625c274a762c2fc598bb0de2e657ca735429c5d8b9166b085482b93a638df89d07f65c3d55b14e32e3366a9610b8abac585c9522ed5f1932b6316548b0976c78ae8c59720c5b36ae9aa15d3846eb3212e64caeac2a396e31a6645e82fc2f8b30971bc9d0db1c22f48f15e2b258c6755d2dd8b09917a2dcae8b91c2b082e425c62d5d274b71c22a45e89931d0b)
(br 142
(k 8 13 0x3cc15e748b32dc6d8e10574f31ce2f458cae96e16eba972d385b8c489302f8ba6d8429ce30a708b18af2dcb933acc85a8e90b70be4785b85a8fa18a2d4f505996e7093a04296e0b736ce90e92340fa4b86f39c14e7385f24c5d04d9b61b6c985492622c2e24287d2dce12e58b04b874ac63665485c89162c1d2b795e5b89917a0c9b16498b596e708c58ae96f09d64c8117a1bc13a478c59725b9b6638708ad8970992ec26c5d9662bc22ca708b24ce704b9022f4628409592d624cb795e2d4f309b16611626d8b12612657a8e1722cc4e84894e6d83165c85cac64b8b51222c6166c593a04b1f462c5f29c23caf2dcd5)
(k 8 15 0xb50992cc15231659a1624cc709d2dc534ae8c5862c2dd5d2742dcc71653557f0aea162dd6b0c5aba6656710b2d618a79adeac85b8b090235463816a47a162dce15b416e85ac6578468ba96f2f427439cbd58c2ed4d15f0955655d10b04a912ac8b762c2342342dd4d62cae96338457439d0b0d518d2ba468c9926708f30b8a3e23ec596eb697218b296638b69722740ba10224c9d62c09d2dd932966386d8b73557516d15e2e2b1ade10213a31cdd04098b16e4e8799aa5959d66436c2de8595e1aacf859cb758c2dc2bc4786385987d274b742d8b574f5))))
(br 121
(br 99
(k 8 14 0x2bc2ea5a42fe9baba0fac496d44c1f43123e89910aae856d5d274ff0bd0931f45095e16d1832e2ae8fa1664285751d2845b4bd0a127593065cff2be8e9452dab796e142045a265b84b84b93259b2605ba264785f2e4284af0b304c9a22fe66cc19661264a85b9422f513037966284af5742dd6f42c6348e96d15916544c2bd9f2da16e28c4f9feae85c8d98b3b4e595132b20a113a4f95e5b54b16d15eb798a2b65c4c6842c598b905d1f5bd57459caead223a27caf15f0a12ea32e1b55d2d24e8cb98931a614c8a9a7f85c889966b682cd6d514a9)
(br 87
(k 8 15 0x2e47f8ba806f70d5d27c65d4b3542ce5949f09f65cff2c25bc1eaa596f23a574b53142de1020535756714d2a4b79fecb96e2c22962a4b7a3a2ba7f84d8ae98aac844c2e2548b7475990c55bc5bcff0a598aacb763325844b8b098a5bc549660934742a4629fe2dd4d6242fe899591722ba564564f55bc16eb78b2ad6a2a160b35745ad0b16e2ce30e47a8a1267f84f8b51653fcc50b396e16a62ade18a2cc2cc47c973264d9aa28a2c2c982d4810fa23459aba2ba584bd0c552c1aa408bd166b78a92e56d)
(k 8 17 0x458f526c57412e22cb926c3264b9aa5bd1d16d09726c34e4b8c691d2bacc9723553b09b51457c24c42cb697a4b828d5d2da6284b95215f4dc57c9b97f2f47f44cb30c9ac23264ec508be2c25cc585ab04eac2c9859a8a898122ae9020fa1849f0d1214b78a1027cc99063e85b2a4ff089b563325744ec910d5a765b4ac936b096f17f16d16d44c4db56a285bc4db567f832ecd96f0d11426ad5f3fc2745a9362d84d93b16144c44cb6ae209b5c5450a115b5c4ff64c0b88fa418531661581bc574bd6ac9b07d15b4ec4d8b60c20ff5c47d2dac99724b89d8af8aeac2898b907f3fc216c3a8a089ace226c38cbae6ae8a392e298ae8b996764c44c9b15d3267fae232e624b6ade4585755916d1594dc5c885a8a8986655b2c22daa2a760cb9525b5733fca32dc0fa3f89b13b14526e898b09132742849b13b28cb707f93e28cb298a0575135847f11d11d26c4dd130d55b4972f42da548b72e4db)))
(br 115
(br 89
(k 8 13 0x7088e8b5a8a4d82d2d5b1231a52d5f15f5645c56d0d53858b0852e62d6c9a760b73542e26445a9aa4d8c5842c64db362d1d0812b20de5b9365c860cbfb321932ba5cb4e2ba64d8b2c29d82e42e59342c4da8a4b818a0de4da3ac186a88e92623a45b56b181428e9721360f62ba409721725284084d8b9314d54ec13685a8a1b52e4624c513757c3556d0a51024dac65d89b8b927623a549591611594dca28b942c5145c8d55b411d59c9d93e26eb298a0d5172ae8b59471524e94b384af)
(k 8 14 0xb189f2ca07fae64e84992e09b18a4bac6c485cabe1fe58c5cada022cbf0c5a3a5b89b64c2a4ae85b84d8fa2c24cb265792660c0910832947f0932e4b7026c50a8a0a624cb92dc5e84d96a1726292e0c9972b38a1050a8a4585c9525f85c5610a92e424d8b2bd6342c4ec63c57c5b54d3fd1d28a4dc136314d50b73fc112284ff1aa3186ad1d4dc14a858bf0a51022dc9b142a288e87b2da081474ae8408c55b4532e56302e91d1a71f4b915f09b58c23e4dada6a82845c89b475370b096d16d64563326a28c48b69520c69d2285632caaf9fe4186282ceb1a9a5c831642d5d1f4508c55642e56d027c9b16a3e8b90ff0ee2ce2d4b93146343143e8b52e416a30a6e50a3a0578fa14a2fc62cb3972b1a162c64d862d672854524cbb))
(br 109
(br 112
(k 7 12 0x13b2dc2ba5c88f0b9274b0a2629631a7f9612de6285c88996eb182ba4fb160de508a68a12c2296c991e27664ca596f31407d5758b2c65b9462962a450850ac631a172584284991832dd5d16d31a0b72855d2a5130c998a1616fc5bb1632647849899284a331c0fe49863a260992be1325b8feb197e2c629a28c58c518de26c2763fac2ae85bc635451fca907f52cb3)
(br 137
(k 8 18 0x21457d5d0ba86f30e13ab996e2fcb6a8a18a7f8624af97a2fc5bac216e17e7c95204c88d514514a5052b161f49d1ab4dcb700fa275975149b96e1372dc9b2be624a104eb1616e9b97a2be5383a45096e2fca9065cb72daa29372c25989b9651fe6292e10b10b2dadeb260c52da2eaba2da42d910b487a90b575ab15d58c1361ac3f8833d4332aeb06c996e2ce56cae9633125486296d01f50b306ae96d2dd6531c14518e4dc832dc3fc7f18d234306ae98a2ba1932eaa282855d31d672fe2ea12e638b958c514890895850b0c72c214ac6b120d8b2e6755d31aaf84287f8c71aadeada2161425b96d1522945e85b5452359110b2be2dc3e83e97a2345156d594bb)
(k 8 15 0x4195f1651bd63046b1a12aae8c695d58c5749f3a458d6d08310b16623462b065cc21664d8b16e314a31b50b362c9b0c89723123eac68e865c13651a16c9816ecb96d62c5fcb5936598c88d985d8c762d975cc0bf26c528b918e2ce5b45f97685ac6a282dc9116316317a224b28c528c9b09b2a45d85b5452c25284f8748fe09f2a46295f2ecb912e9d8b194d2ea59410618328c59b165b8146b998314d3155d4ec3156304196e13a2e5691935148d09f07d14625cb726d970bb32617231c0be27cc7326cf94613659867464d5d29a518a695d2cd8b02de50946274b70a32de628a297616f1bcb958d0b0ae99d58d5f17518b12e6a85c8b3858c5d2dd750b918aae98e19128c599635bc1320ba5c90a1722ec8d5156d3d41465b40b38fea696d13e5497631c59c5098ab98b685d8a11a2548b91653156316513e31e3149b0b1b122ba5c8c52a43156d64cff)))
(br 99
(br 133
(k 8 15 0x16326c59857942a28c696d2de5c8bd05f15e1362bc9317529a05d5143e844cb18ba18aa6aba508a69721462cc0a158ca31262cc5d13e5b48501ea9a2142d2a69950c5ababa9651f42e424ca11662e9221592ce614b492e2eab7825d7509f2142841bd8b174b1aba4e96e7a8ac8b38b794612eb1a8a10a2262b2518c996f58d753d42de7a8899765994a0c9932598c59132c60b91842fc8564cb38a115f2d2142ae9630a1534b3952498132b7b1a0997142558919f2cd5d5642dec694d294e1)
(k 8 18 0x226326b69891c23125b427c5b85b94d03d96eb1b1232e54854ada336709460c52c61f45096e18958c6254b0d3a96b680b91067a89d2dd972daae8c68624b916e25453aba7084e859d8958c708a12a51324c66c18aad9ea2b64e8a326c11d284574a68fa5b9730ba9ea28cb98d9ac66280fa5bac6c487a8c55b4bb3fc3d416326caea2628c44cb31712262ecd99ea5b83165189b15d44cb75b444c979c205d9ea16d44d5d15e5b8a91c24983d4b727d830c59632dc2dca92da3122c6b68ff2ed6b04d870ac68e81c2548356b8ac6ae85ad715bd1d2dc0911363d4b7166b1858c644ff474932ed5f))
(k 7 13 0x344f50d3ac654aba1162d274a3a05b9d259c50ae61af106284b996eb1a9a2b21f4164f523416e8999326c3a45098b07f16eb98ba98d19d64416e748a12ceb99062ba1ea5b852b1a2351307d1ea49abe2d2234c68ba98d53465d5d31431a5742dcd513223a4f9d2c4823c23d671a22e64f9ea3156d))))))
(br 158
(br 174
(k 8 14 0x598d318e1360f3624afb320b326da72e43cd6f0699ce0bb39c69972c58739832d60b539d5f58c167116578c72cc2e2af8af96e1872e2c59ce6984e8478a30518fa5c89d18ec596336ce104d8a318e6d823c3e9b65c8518c729c578e706495e0af50caf97231cf30625591af5942cacaabe604f32c65b8b19767f8336598cdb162ca62d832dc2caccabe16528eb79710b70599362dd4765cc18a3ada1835658907ab16624316d898d33ae983549b96f675910d4ade2e56557c19b31d6f08d18ec58a3ac2709b61360f557cbb1722d4578b70b71c2316c498e7f8598c89650c1936598b562436c4d8a1045966608b5172af8b282d57f6243267fb0657cb73cd13)
(br 181
(k 8 16 0xff15f0d3abeb185d83fcbb675ed05b9762cc698850d32a434ca7724c9ae217a15f2dc6997b5bc57c57cb715f3fc2ccc4a6e5d8cd8c2af62f6c8b26ac84c98930e384c886399116a18931ce162c2cc79b4e0db152c48bd96e1b670a6e2f631234cf35bc176c485a9e67fb020c18c75ec7987fada0e12de4e8c734c3fc52537316c4b0215269c1aa7385b98e3cd7b18b3025aae2d881ce54af6384b89650b51c209b6a47758132abd83557b1a6b8a9231a50cb88c6af60b35ed81565450d5069a8a13a31cb71fec082e4d318e2f63521f2ce9a6a28ff2a42e41b62dcd32c613659a8a31c58cff2ec1e6bd86755f0e92bcd30b72cd6f5a4302738625812e43165bc234a934c26e2e463b02599c20db3841c2c09ceb18c084d8c736c58cbb3fd11)
(br 195
(k 7 14 0x166226c18931a611d05aa3a5b9a644d5f05ca8651414324cb915e16a4d9a62c2599ce16530231c17659ac2899b60a12ec518afa260b744c1327a8c79ce4996a7f8518d30a311d34d9d0a32845a4b08a69615c424cb4abec58b8860cc08bb3266daca4bc5b8728ce9a633a6dabe0b0ae26d8af9fe4bd8b44c24c698b287aabe6d8e72cc5c4b08b88d30d55b4534db2de8e94550ca7)
(k 8 16 0x7a8b707d1ea28a498e951c5a4b29612da23ac58b0b02739a623a5182da499a657cbf05a4ff44c5a45a55f4742be60cb69893fc2862851d39d652ec16f28ebd95e0a1474a396e2dea1847ada57c699e612a16f3fcaf98e2fc302674c1870b2628d9b0c1abe5858b15f2cca19b60b8a8676d5f39c724c696f15f15f3845bcafaca6d8b28c5abe738c099318b2dd4734c5bcb08d328a50d910ab97b2865b4b396f0cc945594d78a12dc26ca1966798bf0931453ccd305b5996dca28a29612c6c09ce1fe514674a2ade0e1605616442c6738f30f35bd5f2d595))))
(br 164
(br 174
(br 137
(k 7 14 0x35a0d332ea3b3633661cb9b2a0ff1aacb96d4ec19b42cc3ba6c186059d1125ccc196f19d61d5f16f0db1fe44b121734ec354b7a8e16eaf96a28e19d2dcd88a109b9452c65b8af0b726ce91832cd9709bb0a5bcc1a1616f1376c4674ff332c28ceb0661d5f06d98e16e58c5d8bd3fc61d370f30ff57d6f625650bf0d52c2698ac86255936c7f8b70db0a16256531ce1)
(k 8 15 0xc7285811933060feb696618e1665f85fc31d6b4dc2fe5949535431c79ade57ab216b604c1831c7f16f2fe60c952cc1766aa867a863ac60709362bd6b51458cc195f4ec2d2d18cc8e161460cb4b2e26e2d660dc15fc5a459ada2feb78798c184d9263ccc70931b63cc699aa5bc1a226cf308f1d25d8a33fc5b4b78b6936a1b0e1422c6748b31e61ce2cc79a6e15f26ec098513761c8f1630e74dcc393a0c49c23ccc70af18e74b322be07496eaf9e65ac625630e95cc16ec4a867f82c65b9a636c7f8c48af3cd6f1fc69c2c6354c4b4e508d38355a7624e91893fcb7ab616b664595871656a4d0865d7330eca8b5b02a2a3a1e61b62b66a8b5b0e15eb7a3a16b61d3b28a30665c6a96d3351f))
(br 104
(k 8 18 0x66889ade1655b469a8a2bc3cc858b731c15f3ccb709f0f3294c71b62bc5d9fe05954519a5b90231c2167988112f1b6a2a260b731c39d452bc2ea57cc385298e27cf31b62ecff1f4534ba8b78ba9373cc8111d0cd3cc42a8a0bd44c578cd0cd515610930de152264f308ea26334b731cb313b1450528ff28a79b3a8e91e2c21a6a288598e0972265b8c715e2ecff0b70a291307f2e27f96e27cf306d96e5186d9ce2bc36cbb0c087f2941325151d2dc28c5295227cc71750579132dcc72c21cea29a63e88e8812c223a63879a8a1651ea5b95f334b311d11d58c31caf0db3fc8f6bc58c3325b8b695229cff2c22bc58c7fadea184749da8a1e66696f15e31d1f)
(br 181
(k 8 16 0xc382edaf69cad84d8e160c65422cf33fc67469dc12fe9b8bdade2d47141e647863966c487f8b79e61c2639320855b433585354595431853a43065bc8508559432452b7a3541e69b8d52d43cccd6759907982dc7998e598638ff2ed7b0995941e69b96a19d5ec235655bdb11650a92de6986a96f5c40b734dc160434cdf8c094e0b291ad79872ec3fd6f5ed450cd0e119a2ecd51651c216e1aa538bb5ed4517b3fc1e62cc69af6b7ad21816cc6bcbb18e0e717e34c63b5e16ab480a91fdb318e5b86e8c72ec22cbf17c31d9f4740b196e2d4d323c2dc23ca5152638b33d4126638b50a91425f8b338418e6bc2cd3717ec982ccc76045146395217e5a863d4516a31cbb26c584474c08c093aa284185b9a628e5fade132184548bf31c2a45d5453020c72c2698469e6b7b361e651434c9d16f3546056116f31d690931669b95e85816ec0ac22fc302b099a2bc354bb07399335466b3216e638474f35bd1f)
(k 8 15 0x1a6604b28f515f58c6685bc8f16e16d23cf344c584b6a76183302ce86cd375945b4cead28e897824cd319d09b334b696eb2a8a18e60c334c185186da2663860cc73fc5b8b366c66cbf0b31767382fe6db36336739a63021812eca19fe0bda26ce863966b48e49816655f0ff28a10a598a2a8658463ae62d25142be5a4d52cc47426cbb07147d1656751d514e70af9aa1aab294734c4742be598af3cca291e0b325c9d057c9b3cc69ac25ab2a3024ec5a5452e21fe2bc5949b05b936284b518e0f524c5a86aa865d8514af18e3fca31b611e19263c6d95f26cd307f9461b66986991e1fe36ca10d347c36ca2a8653a3a302614302afb3a15f5bc5ed9d5b431c75c34c5b9ea36d9959433a6d92f276a289d8598584b3594db0699665b8b29421427f834c5b4db5942c26dabece94e0b716d23c2ca57c8f102354b33ccb544d87))))
(br 142
(br 172
(br 181
(k 8 14 0x9920c132b19fe5d8b1965176498bf1632be42c4d8e92cc137344af1660af2cc575630b31912bd9322c2ccc98429164d864c8d0af0d526d430d511ab1864cb19069b8b18d55a45a49b84095e3544d9261aa4dcb3047c7d204b92ece70644a750c4d89316635e31cc8ac613631d931af2d229cbb36c0fe274509fe14219f42cb791620cc70b736c2be6392610b2dc9b08f87f26c63966167326302c88c21995947faba1aa6685fd895bcaf3cc2ba4e862c3d48b2742862f85b85b9f20de73b16538c59322e8b78b7b3217631671d6f6342b663823d9d5bd8106a981634b7abac88c88354cc9ce2dcbb28a17f31d812debd8c085c84d98237e10a5cb6667599163136d38ae95b15d5fd450c49912bd6f594d3)
(br 174
(k 8 14 0x2cc0fa5ba1657cd30992be22c4d8a33fc39ac18c09cd1cd664c48fa3165fda9183614c89b62da3162bd0b13632662c57a86216b185e8a715ec18af98b0ff126c18579451832e5430c4b22b19760b92bc2bd7f0b960c42c42dc328660d8b060cc99aa3e8991164d8c1ac6598b28bf9aa1725fda71a758c5fd451bf1af6842da5cb2226d8b34ce70a38c8a166a8498509650a16443049f42cc715f22615e698d3ac63365a4c8860a8e0d33055f62cb709f14e2bc64cb18932865b8b69467f82dd710c5142a68a69720bb3245b8b9322428b68c1b826142e591354db3d430a5959b32e59c65d7f17f69c604c6abe5bc26d8319316631265d9b0c55bc64d832be898b785bcb725c4d89f09f09f2e45b98e28cff0bf849ace31265d6f66c59c5099713642ca196d10b645832bcf3)
(k 6 10 0xb7827cdb1767f8c698e2dea28a68166c6a96739720b75bc0a56350b31ca29461a614a638ce9457047fb02049a166386348d1725d88589334c604699ce16e18e498d313e7980fa23d0b31c55cf328da3)))
(br 162
(k 8 15 0x1735942946446eaea2f6a69a20f31f4df96a2e633465d570cbaaec984994310b2d5671435bd8717f18b2ec634cd16718f50c62dc96d433470ae631ac996f5ac18b6846442cd8b42ce70e75ac3163e850ce08fa749b615e1a6cf9e634e42d9702d4f31b6a19fe39a70aba1760d136cb70b89fe6383ccb5066d952ca4c8b2982674a69a21663cd6b5ec1955ad9916b2a43ccb596a2ceb881f4e71673cd5d42c2ba23cce98b24c3cc3cd7f5ac24c24c9b15e7385947d36c5945951315d62c594c895e5b9a608f1422cd6b0a1574da82ccd32646d4b53858119d18b0a92ca698fa3845bd7b0b30428d517e738b5966ce86749b3e47096a0d33163e8c59ba28e39c2d62cce75ed9d0f965c34ce129c32e5fc7056b7942e2748698e97047d57569)
(br 174
(br 184
(br 127
(k 7 11 0x1f42ec1f4479e6cb8cbb161c156cc593611e36c23cf30e39731f4e907d624a90899732ec62c930b72e679abe31212eb18cb9e65cc65c60d4d1636245357318964c9309f28cc50c51736c4c48c99bf62d6d05e92e1522e45ccc195e22cf31ce29c66c57dab2e65b8538bd28d43)
(br 109
(k 8 12 0x9b99922658c2fe5cd370bb1aa31d9f0c70c767da7069d6365c4dccbb022c6c4b9a2fe6644d9376a458c638d39aab68fa0d0870b06e08859a7382d48fa0b91f4b7a8609b47c1f5ab62466cdf8e113e69d971891aab6b1618932e5c83e9631633065cb160b596e362624a158ce106982856328da70a160c4b051b16316638c592e2f82dd0b07d30225d8344c4dcb59831633549b1bc5b42e4d319728634d8b0c19ea4dc9b16d44c2841425b48518929a3e972334204c50c494d60cc7384a7)
(k 8 13 0x64c9b1a6858638c69a6af8afa262e62e69b9e617f44caf09b9e6eb83165b4499663162e4b79a6af82b66a8b969ce758c03e8851521632dc548d5204c73d418a2a43146f31c5f9c285824c59a8634e6996d0e0b1639ac88645a7306b69aa2169b9ce34e0b765d130b96444d8c896f2bc354d3ada79b420284c742cd50c983e8f534d8b15e316645632dc2161bcb316e0a942c62cb196e699c207d2cc9b96318d26e57847cd562c62ca6857976176b189b0bb2ccb939c2de354af19f24c698b698e2dc2d49b3cd6b)))
(br 180
(k 8 14 0xb99130c291e314749a60af23c629e62fe3222bc6909b3042cec1ada59860c6156b35415f2d660dc161dc53620db16e638c29aa7485b83cd672da60d876240b52e45b4d562465cb3b42324c1664684c1837e708cd60cdb0c19c29d89d96e1661262dcd357c306638c19732ec30a709a134d6b08b2e624cd18a68d08b95acd31a10b924c2e449976c19cec5851d0b306060b16c19b65ac34d5f1e618e1a65b85b96b3cc62cdb6256f1733121e66255f306306648c4ad6173314af989534ff)
(br 196
(br 121
(k 7 12 0x304508b5966c885793e2d45946984f9992cad08db16e5c826c2dd3b09d684b969c15e4f9912ca69cc71ab2b637a89889b02126cf96b4dc1bc61cb7226b78b283156528c5b461d652bc594c71af2be187356b296b4dc4e8d5a9a5b8b396d604ff)
(k 8 14 0x6055f15f62c15e699635acb727627c26c62cd32260c162c63b0613e61c2965c8c726e62dc113713ad48fa6d820c322d5ac65d8594c728c534b19b67f85c81f4c916f26e62827658cad946378b78b1b4e52c7f2e4db15e0c38de3f8d31aa5b8858db2b65f8b184c85993a0fa548499420b31f4c942c28c9f16314e136284538c395b28c7d36c57c56d6b2dcc738434c316d08b198b5ac60cb184e96369c34d8b36c5acc88499822dc349665c859852cafada5fc66cc898b5ac5ac5bac6e48b58b70d336c49b0e17e29c2dcb909f3142dc6295e6086d8bb1a6ad9aa15e2fe598d5ac664c2ed5b4dc14d68c932861b65358305db5660cadac630e56c9b3fce7))
(k 8 13 0x39c698f51c21a366cb5afe1c234ca319b3063064f8b706d8e160d8b0b18d362d5f1871c1322698c5ada38a1a661d8b38460d5f5ac36c5b485b061a6b595f13e31657cb7036cf56456316b3cda731c26c28e60d6d32a28ca90d3b2e2d6595c132a28cc50f332e5b83146893234e548b714e2264d8c70a91972dcf357cff0931663cc1eac88c6865cb72d679b8216e3cc7fb5635664abe1b6709a11970f357c36ce153434ecb88984d9e639c7fb36342708cdabe1663856b59537))))
(k 7 12 0x4987f9812ec31ca30b2b02698c0b222ca57c47cc5aea26e275810a30c6abe6ccd319d355691691262da519fe5383fc50d7533414ac6a960b71b62ecff0ff2949b87f8c71461b53fca95d46dc6d479a960f314ada8b3adaba972c4857c629fe5b42cd8b0b34dc2947993728c69c9bafec09a20c705b842da734cc70f34dd7f1fec087994308b42c31d7b1912fec099a191286e48645c96341912e6dab1a3fded3025d816eb88f962c644ff5a56b))))
(br 162
(br 181
(k 8 15 0x15d06eb263356714d19a0f57055d62c24c4dada31659c36c6e8c71660c71c249b1616a2dab29360fa15d39cb32bd930b905a972c58c59c20e162c9909915d2d4af34c26c34caf0d362da30b91a62cc31cb7136166579e6c08ae8f30f364c6cc385932cc2cc5787998e1726985785796e15e6987098e5ec990c71a62cc31cb70e72bc8b66c1cea186e8e162daf5642cc64c599360bdb025b94a30230245972316184af046b1a3756f0e91662e45344695e08d0fa739365d8458af1b631c5d8419662fccd0af1813855d5843a44d8604e10e163c1f419a57966bdac21ea26c0fabd95ece839d8750c18e2ec578e705d95d6f4b71f58b15d09b56c6698b2d569)
(br 174
(k 8 15 0x9d8ff0bf9b6cd81ab66d131365ccb19b64ec564b89fe5b833635ab4afe5c4c085c4d51ce66d8b17f2bd4706ec59b366daca1655fc6a9713160d6afe5c4c5a8e53466c5a59d594d39b6cb9a63160ceb22346bfb5a62d4734e5c56d0d3ae2a18e116f0e115e2ce59462da732ac0828ec98579936fd6f034d6f6fd8b18b65559062da151c585ad5b591051cb78355472d593073a8ec58378d08b569d63645711911571c2b0836d4716ead870833a89b2218ec5ab2b78166aca26b383055732e584c58b55c59b0798e714324c19aa191336c286c589b2265bae2302685650f34ed8715b3362ce28e28e57857ab2b7b223362bc64565276c382dd4d16f5658b066d8750d715a50b)
(k 8 14 0x10b0815b4a19e65781f24d9e65b82dd652da5d8858316b699d604b78a951cd302557133a1feb48b085dad2159674d329c8d0b505a59d2d43856151c16ac09614ec2de5ed9b2d2ac93a1e6102598bf0459e65b8a70bf384cd1baca82ce7c8c10f95856d16d04da166fd692341a631c5fa1639c7f9ba09b3cc598a73343547389f06d8ff2ec5cd812654d0b78b519a5a4f317e31c1fe5a8c7ac2534bb0b3a1629ab6b02978334b696a0f95b4a68b396d42c70b029d8334b6aca050d6d24cc78b742c2dccd1fe5a94d5c58705d8a396519d5a458d7133458459c8d2e2c6897965374b719727651ca905491a11a6d9a625e33ab285856561c4bd690b391ab8ada29a4ec5b86da8e13b2dc699e628634ce747cd1)))
(k 8 11 0x2f657c1a6c085189f09f604db0b939c29cff38459cb4a760e12a431a549721e66686d9fe2ca6385c86295f3fc6693b2ec59436ce116534c1cec88c29c2af8598c71613cc69af6c0ad627605b9cec09632765c85a4a917606293e79b021722ecdb3fc4ec14a7984194327cff0a336ccd3446143a2c88c7564644638e758c9d8668739c21c217673972172171734c29c2698254e113e63b1618e13e29c384c72e41c25c94328c65caf0f32be5b8234b7165322af9767f862c9d9c20b91c273ac62e6c0862ce10e7604d35855d))))))
(br 160
(br 133
(k 8 15 0x5bc2ba594a131c2442455d2d2634d1062d8d37a0e6b6859aea7382b58d594b48b487f15e2ec2ce176c59ce28cdb1a73166343e98f34c6bc688b79a6b2ac60a10499da15ac69695645e96d594c72e45946345656518b16723e156a4ada58da50af316564b1ade0b352426559574c714d152574498ac8c59262ccab39c29c47c35eb1aca126b49726d8ae864c23eb0b4a5c88f8c9aca638438af23eb7ada58c64c59c2d25c8b115eb094747c5b45658d6e45b58f62cd33841662ba5582dd5d5842bac595e688ae9de1a25da763265bcb29590b18e61ce30e30eba8e65b5931462ca23eba96d31c2c663ade5c839c50850ac66d88f8b38b696364ce718e5c89b15e5d8548b19ce2ca639ba08764c2b2584b92da5a58b17530eb3829a5b42ed752e42e58b59cb4870ade8f85b4a685d95a5bcb959464c2756f29a132ae85bcb95b4564ad1912a4af34d45)
(br 143
(k 8 14 0x18d2d231ea6834d4d1731a6c68c694d5a4db05c96916904c972b0848885354e734c07f2e40fe5c96e2cc730b934cdb04d97229c5b98eb686a81b12d448a92624d539c2ce5a4e762c2ea5a54b091354db1832d6b781c2a596536cb598e9885980732dcc49720e62fce136c5d8d99a2b082741da5b89b2e4172b99692ec2e4a336d8b04896e2b45c8585892da25cae9662da2dcbb3553b06a8e118f0c5b1e5c8c99361522da5cb66699ce0970ba98d6ccd31362ece72dc0e964c5d4a91c95a45b55d34d471692ba2ec32264c8316628cb70bb326b282a57305c8e6d99930b95956d169152708708b68c79760be2da39b26316b784eaba5c85757f26cd336d45)
(k 8 15 0xc68399aa15f1762dc7362c0e6634d53bc136c485ad8d2ba7786458331c30ade8b5b1a644d305698e35ec69695945853b0e718e34d632bc2b2634b315d2be3542a46ab1a5d85d82ed6920c2ec176c5ad22d493047976c686358915f2ec5b96668862c50a9a0a3284ad0a513a3740e65d95a5b82dd6362429a24cb1976af82947f0ad2dcb31690c2966af8264b35ac9b31cff0bd04e8c19662b25d96e25e4982745996e5585b9fe15960cb1936136b595f31c624af9591525a4c697e05497a4d8c4963634634b78c6ac65b876abe16eb29b618b2b4564b497a59456463b1a1895aca382ad6b6356f34d31)))
(br 152
(k 8 16 0x3541365a4d52ec1aaba8baade6986d99a0abb126da3e16d36cc706a97e1453fc5b9761452fc5e84e83fd652f45b8b91fc5b4738a2ae657cbb0a91762e4a336c5bcb486a8b795a2e673aca15a2da5ba8e15aaf9a605b5a5525652b233aaf8b931c3545b5450568a117aa49fe2dc2cc39cbb0e734d5f0afad21aa33463aca9782cd5f4ed870c4a922eaab9591852deb4834c7399b312acb1a362334ab98d59436d1f0b30b33344e8d331d6b29c34c2da675493542eca19fe0b33545b45bcc98b7b4ab28b68b697252454b2a69a8e07331c2926a9cec18738ef17e165524c74bc5b4a49654ec34c3465bca58b48f92925d9aace93d06a9a6b685e98eaf828e698a495629239b262a43bc64cd32c62cd6f0d32de31c7f976b596a2920a4b126356f149594a29b631c334594c70db19b62c2dcc71ce3fd8d5642da609650db3025b46395a2bec49592e4ed)
(br 158
(br 137
(k 8 13 0x149149594b48c7a16624c18ff0c74bc2d2624d357c50831eb285098e8582e466ca731cff0c5ada5a428ace98116d189604639325a56536c36c5bd5f60c2ca638674b298eb095f4bd87031c709fe18e85aca21657c2cab4b362ae1b15bd65624db1690ff2d2b28594db62583062d0b3362165598e09b0a137e8598ec195f0599aa2acd317f2be6fc674af8cbafecd8a4965156304ceb066dab21b60d35bc34c59b0262dbf02bcd3166acb261c3564a11932fd4757415959462d570b2ade5154914d2ae515810970911fc528c107f2e56136ced)
(br 112
(k 8 13 0x2d4c38a695615eae8292b5965149264ac9662b256a8a09960429cb15842d4564275691892d55d354604c381ccc5847a8a11e57b02b58c08a955c132c08c0ac2b28ef16b1520fa2cc5ad67604e72e41460e63b414e69b020fec392609960460473284b936c58c58c5659324c16b604992bc2b226581284306d784cb4a64d4904c98964c11e59c991676258105ac8f604c9a92308a49891492846255f0c09632856518b5a4264704c59aaac855ace2d22d660d81159594b3574c7)
(k 8 16 0xc5942a6b025942ec638c7ac20a11692ae31daf36d810c798158474829b1669ad63025a829413634cb7264598599426384c96935428c594c70bb1b931e366ab96534c634c106458d2f65bb0218b31aab8b2ad22c2c09b61a5594c084995762c34d671662ca5098eb59723861560dee18b331c70cd35755902bcd36041363265796961cbd87486996ac08d49813b4136c3abab28ae97b5642b2604bb039b2658cc7059ce70dcace2c45bb0230261d6508f64c604a934c166c399331e0d3604b4b16634db0d32ae594c72e40e66a83996330264cdb06758130ec98c3b5e2ccb198e4d8302cdb2661cb18b31590b15842a4aead20b72e4568b1604d30733043e4ac8bb17b52457569354af5ad45)))
(br 162
(br 172
(k 8 16 0xb48c5ade1655bd8d0d3604bf8da9a12ba19a575a90dd2bac08668b70cd0c7873354af0b334d6b1692d631e2d6c09bf6bc5a5b92ec3166050b31d9d1f4574336b5b1a063b2618eb7a1650c5acd36746759106d4ce98e2ba6ea1638466cb59a6c093218e3045b8bf1a616e19a31d6b0cd0d55745ac56b3a698fa0b7a16384b598e0bb5acd3265a305096e1aa598bf1721b62d6698ae85b95a638568af2ba668ae87256b16f2459d2d26a8fa0db574574d305993a2b4c71b515a6058d0c0a1615e699ba4cb2a33615d34c635c30b31a6c9ad60e72bac59435a42ba19ace8c5ad26988594250da31816442d6858e716b16b62cbf96f3025ed9b17b64462d6916b50d9529c6881572e4c08c094a2b4608cd6bc2ccdb42c738898b312e31c5194366ced)
(br 164
(k 7 14 0xbdac25cc33a63cbf94e33ac38ce96ab48c3aba5b41a219a768b4b2abd95d1af2163b4c7b261b62da7fade1b309364ce733636d7f1b15cc1362da6ccbb3fc73873b421fec78b716d0b3142899b31c26db0e0b72b4588ed0ed3345a8d15d5650ae95e1936045989b8e658cc71b61af39c9b9760b2aea31eb795e2de2a4264bb5ec16e579af604d35ac1875ecb9aca30eb499b0668dd1a25d8bf63c595952d61735942bd6b31d2f)
(br 176
(k 8 16 0x35eb598e5b5810b598e5793b1ce1ba3446daca34c5ac51cb5aba0d3182ae8bb14e738af0b68e157410b654591c2538d116a9dad20bb2d29d8698b4a165791205da9a31661ca194e181534b68cd5ac59cab93b2ca39c5941fc399ce6d9da859720b69726982bca68e705ca165ad6518151cd30b294d61cdb2645ac3e8ca857ad6c58594d323ca194e2d4f914d28e5ac9d83024ca162d4af3a416e36c36c7d19a31eb69723a42c66385b4b936c36cc78c08bb39d872ba3454d0e12d26cc5a56d1d2a386d876af61725756d4ed1f)
(k 8 17 0x10b2ed9d25e1aa9d85f9b751c346a38a38b71feb2ade04da16b28c5a76276ca8b28b566c67466cd1afe655475742bc8f8e717f276ae92f32a63c0d3675a323e5754716f11f19a5757318f5fca1aca53863ce70934bc09347cc78e734d4717b1de5b53b34462c05b9a6c58d50cd31d9d2bc14e66aca63d6b0ae9a639c644db0e75fcbd86dae61da3366d8b68e1076972738ab6cc09b2e4e72dc13213239c5bb66c385696a0db3a55d0e69b52da6a4b93b50b17b3fd650d796d1915a43b5a90db3a56563c132b68c99ce3bc226c39b61b6535734ec5a4b78a6ada1da35ed49691d2b2a5e1a35a4708c11523a419a5c8b98ceabab4b2a0698b73a55d2646e4172cd9b676832a6c5692ba16e748f934c6096a0cd9a663d69345470bb18e16ecd8c39ce2ced782ecb389bb265a4c70a133464c61c7336cb334618b1662b4e116921c62c1ce55d8b734b28d9ace366b697203e48f3858b2bcd35ad81))))
(br 164
(br 137
(k 8 15 0x166b096f156216ac82da604b568c5855d16d0ab3446155d5bc64d9551c3345089907f3b45955d07d0b12cc2c4a90588febd8c383f8fa30e5a466966469a215d42cd32ec2cc2ba599c20c4abab2936166384aea9a2ca306ae8a518935e66c930b30dfb065eca714d0ad674b695d344574b7942aca1632a38424c2cce134433abd9933065cd6d1651692ca70b0e9798e0b52de4784998e284bf15f0d898eb2857d6d2ea5945859519d55c30e5999d5a460cc398e538b78d50b30ab2ca5396133416f174449611fcab8d32ca5e8ab9611615a4bb0730c18deb79372c25f8385830ff0e16fd6531d5d059ac22de559573b4db)
(br 127
(k 7 11 0x6d85d4d52ec594cd0a90916c4a68a6ad20cd6a5651652d6ba8594cd0a92ec2ea5098eca94e30a2b2534c732a4c82c6091625bf2f4db1aa1d213a5998e14e1611f4b318e66aba1260c760d9d1690690fa498a58c70b491eb18b48fa24d9d2ec31ed896916960ccb96f50c33abd8cd18e2ca655b11655a4ba95d2ccd1)
(k 8 14 0x3b42d2b29a25745acdb06a86a8c75acdb0db594585475b436d810d10b71aaba863aca18e33a31c245853555d17b26e0915ac42d7b584b785b8528b71222da68a16638b6b2a21626e5bc63ad614329a2b50b16e68aea17b2640b34dd4d3458119338605598e85adeae95eac8354b09660bf5ac29cc39aa8f86a95a0d31565399a2da2c6156b6829dc95856b30ea686a8c496a386312d39370c72de4e85b4c29226aab209135442cc7312b1aba2c216a3456d2bab48a38d130e2be47c47d615ac568cd0af98e2fc31d6d3b4ca847d611a61af6a41cca116b0d330eb0a3e63a9a2be4dcb0abac09c21265842d22c6ae9aa5b85b4d50ae8b51cd832e6558bb0574b33445d81b15ac2d55d2b25984e8ce9225b8e616e2cc970b72b25d9aa0972cc6c42dd5d2d2c195673812eae89914e4885cda515f0cd3859f173302519b115d5a56136d3b)))
(k 7 12 0xe118e4cb4a13b2658d0345a93fc708cd6441ce3fc6e8db0b29c23fcc71a934c996041c25744eb0216b385370d49ce7f95205b93b66c66aba13b29d6b0cd9c2688634d113a738598cd0a731c5d9fe07f91a538669a239c2266896218e146234d119a70ac2b48b58cd0b09a66883fd6b2d22f6c19760ab34c6685986997e26e579a22ba5b82fd5d36c2dc6d98ecd82861c22dd832acd107315e34cb31832fc3fcbb39d59))))))))
(br 117
(br 162
(br 142
(br 112
(br 97
(k 8 17 0x9d1b20ba2d22554d2e25482a49557427454ade0b55bc4a8b793a08b2de5a89516f2745d0c09422d244879171364584ceb326682b44a99d5a425465cad5c4bc8328a696925468cad2cec0952c786ad7b18750c6ad7317f09511ec38d315d1875a49d29c36e1165744ab0e2a4638549732bc6b59c594b395d65c65d6305fb0e59c13a9dafe1525e4c0b1ead8c08b48b4ae2c796512f0b5595490993656f2dc2243c85091a2545689d9492741426689d36407961c63d6313a509526d8604a11572e2575990ad1d2bc84aad20c250c604730732742655d05d17f28655cb795a66a920f20ad5e42754928461c4e8b78eec084e9961de1423785093ecb826456b1e578c686f39ca95f45fc2bc504c797d0655e43a5711e4534579ce548585730c3afe30ec7ab608f0a93a4bcb1e3469d82fb365ccc5aae3665cd670d30ef61d5360413454c9557493)
(br 160
(k 7 12 0x1871535fccb18e1967384982a4bf4ec16a2fd5b0bf59ce763c1b358cb4842ac2cc82eecead2356b38a68851772b5792a4326b3ae213aae96e0a114e34cb717e3742a48d0bf96e31c9d15a6d814b6cc990a9b26326b0af216a2b5696641e4166b49ce54873abaa38579730993656f)
(br 174
(k 5 8 0x2dc3642dd4928434c2dcc719606f2dc459664e89d9473344d0284db31c1526996e18e1a6a496a2fc95)
(br 90
(k 8 13 0x5bc2b6146b78af2dd770bf16ec782055327c1612dd6f4bc2dc538bf4ec17d34d5324c6042c834cb4b0215ab895217d5fc50cbeaee0bf54c54ccd63c54d2f0bf15273a92149674cc9692e26cb2a32e1812dc7395216e2a49d8e75a423c6392619d5a4714c79692a45a5992e26c854c8f13b1bc73847869b3a2deb19612dc2a6698c724c2dd43525870a92de1c47058109d88512654dd92d21d91642dcb29532fa4cb320de0b20f442855264214a35259d0a48284d90f240b3a0bf1b4990d414733479302b085b8d30bf16e11e698932a42fc992b579)
(k 8 13 0x2dcd90cb88f2a4b7afa2b61cebe85496e24c6c8ad9732dea4b0208559459581664254ccb2225e52463d99584204194a913a1520a32045490a5f86c89d2cc1422bc1025197e4287913a5b8274569020de17e5b88f15e5496f34c126214b70bf54cc70850a48bf214369620409472fc8518e508a688505f90a093214cb194a906516f34c4bcc71964e817ea688520417e9794d2dc665472c266866839c8116e24ca916f34c28e204a92fcad22d790c08a1ae2ab86c8c5b32b286cade1476746756f316b4851d691436656114d17e0b734c284cb0abb0254cbf0db31c850db28e2dd6f0a918e4e85b89d1a652433a42b3266854ca92860d234cb791e56af21610d65e4508584ab9a64789336c2fce71652f211eb4a7616ea18b7849b1e2fc3341dd8127d5361ca7)))))
(br 108
(br 161
(k 7 14 0x1862d4b795d30e2ea2f658c6bd571af5bcb99862ea0af294c78c30c33fc5bb465a85d96f11e2a630c4d96a2de53b0e15e3fcb7abab882bcb3abaac8618c794e2dc5d84bc991672ee5b8978ff2d42ccc314e1596dd8f39c56463d6770c2bcd31535bc64c6fcaf0619422ee539fe0feb7ae60a51861634bcb72de36ca112f26c538284cd3265bd8f61d79)
(br 105
(k 7 15 0x17e10223c4e96610256cb195d04b8dd2ba0d642902bf865d5d2ca5256f147042a8e102bbaba29a538bcab20fa2baa396f5045fca382157758c5754d2de4c93a5b822c9d30c14e428aea9a2648d18709d574c10a70815bc24caf17e05bade4091e28e5996a1e62b651cb71b624c618538bb96e302619472fc2d4498ad96e47865c65c8f3025b8539b632e61ade16e16e4c8c32bca9)
(br 189
(k 8 19 0x5985985d9024c8598ad9e64f856cac8a130c5bcb314e2c627d5d0ceb025e458c34a4facaa48bf8c12c62bd5d2645742cca716ab88654591955c463c97b0e5e42f2c999d52459c59dbf28e32eb7aba458d18ce97128416ab494e0b567468d7529a2141bc991e63a458c4dd5b28e4d84c96628e538ac97114eb7af2136694284ba96a1ba2b653579264b88b294ec3828ebf94d6ac5bc8b0ff2fe1e657b0e29ab1aba4096e2f21fe5bd5d028eae8a532c574a75e45755927c30e655690b514e66429d9d5e45655d0cb8bb2c65ba9a4086097909f30d7123419d535811a157433a61c51cc7aea5a859aba13b684c30813a4a6ad229a29ac585295d3a5711693360711d2264b714a9d8b493b68438aab96f2b6c78668a50c38c6186738a532e30e5d4bb1f54d0a30631ce59a8e07d535715e4a9)
(br 203
(k 8 14 0x2b60bb3a4b79862925c40fa524811755c4b5149265950990e0aca2e6b48215c159c4ed632045cc5dd632b2a4874ae25bd790204b8b562cd7f09d16a265932de15e2de7f9162b25c4c103a56f69cbfac6ae84f96f2e62ba499631736bc2e2b99636544bd131750499fe58d6529a2ce978749794ec8116f14e6db0e15329a2ea6e4b514d574674535a130d691870bab4661854d2f3562bc2649d19d5d5950bfb9aaeb022a60508cb61cb18fa1060891f5873a41f57530c2d25d4c365432aba96a29a58d5d5c410a294a6c02264265d116915d5347d042902264650852ea534ceb4215d535715e4a9)
(k 8 17 0x2144c8458cc8af14722d652d2292ac8164674851e64084bc8b2a5672e2bc8bf94e1491e65c5792e6b7856d791672b6bf8e1ade33a6557330c6542ee3a4132b2b3abc8c36ac5e55b0ceaf2b7ac61952b6bc8bbad2534132a482ecb5204b7aca31e292bcab21793a4a6ae2d185fc3a469d9d59cac854ab6bc86ad6329a152ad8b1ab2bb96f19d14d2a4b7ad214a535715042bce68a489933229a5dd6327462cb99792de5dc594bb9713a4a68fa2b25c4c15746445ccc9b8207d56cb38e6ae6374e9149322b198b16717f6ccd18b3ae62f25ccd1ab62ce97863d5b58c3a458d9d2e6b78ee2f25243a57117f574b18bf98f56d130a09650c15c5672ba2cabb8b3ae62cab79636bd87)))))
(br 110
(k 8 16 0x610d3604335991492a6142c095219d63cb7ad21532a454c699812c2ce98b16f5a416e0b734cb784fb2e54b021a62de59ca92c2d485b8c1644594b0b3217d2a42a45baf616f5f45bcb734d492645c4264b0a926654361c17633599132564254694bdb025a42555903a5a559cb18cbade14217674af6b88449713341265088d1712245ec5d92a12a4c9821370d5ade5fcb995b6945ed6332e1d21326bda51af5845bcd2b3ac38f2a496e0732b25086684f97665d491495bc2ece716f17657a8612631e579a6618264852de2bd41)
(br 116
(k 8 17 0x18132e3cc49857a8251cb105e4a08f2568b78ae95e548c12dc31e3b8b108f15e568c792612a6098603cd7d13a6993218730cff13e142102524b89411e4b710a12610a778b72c42e2a485ec996045d4ab8af0c3524bcafa2f24082bc992c42bc9f0b195e524b70c31322dd5d0c30c354c4c926504a9025465c932a4c306f15b2de6196e6098e0a10ee5d8c71a61862ba5b87fa8660861cef0792dca506acabb2e4a8a48abae23e8c08391535244984a85d1971d4528218398ff25410c7d19731ca15c45fd3b30ca908516e18f32a9d9520a90619523c9de508d3504db)
(br 96
(k 7 16 0xa92d212623cd30d32dca185a4b31420cb5a45c4b3b7231e5c59918e2cec085096e56597073981171284a92b219646af63325654308f2de69986047b462dec39a6224b50bd9962ca51c1ac59b0223cd32b24c87398104ab024c8a186a4a1ae2548996643227348d0db18e5b8d305999734c950af50d5909d12a1121b631c952cc4eda55a55d)
(br 97
(k 7 14 0xad97e50c7784f85696e3c8b98d18b18c71650e2674b13bd491711a10895c4275811741c8c08ca548779632baac8ac971234a10ef2b20e216f20c524a13bc8916e142468b78a70bc8a1973524ad14a29cb705091630e4785691230e4f8508892945cca73bc2cc5391a3c80e42e9160a7174174b711a3c84494a5485483c95a698ee0509162244388312ecb8284449de2dc2b427ca133a5482fcb759d5b0a929ccb)
(k 8 15 0x1022c43bc4689f14a348638978ff2cc4f8f219d2c45286987914a56a9208d0b22c5991735c410a2b481056ae63ca925b828e658ca06332c18c7996e5684f8c39ab1965b8509fea683294a5485482347905d2a59d0529790b713eb49022a4588b22923883c86a171664a48528b716220454b3a448bc8a928426c5c4a91711490358f2b49021435c4409120ee1166583595b11e50d492a4b72b4b505f98727c5a8524548329124ec8b2dd5d0369fe0779fea9a924ec6654715207317e2f2b99de1fe33a2e8ad05d23ca91662e64ec7fa864f84594914914919954cb88f2bc8a994361ca50691de1de5085d5991871e4548a493aa183c9a66d82c84ed992b218721571159524790b328630e3c91227632ca92dca7)))))))
(br 105
(k 8 16 0x594458cb14e15e5a9410a92ba0a0b1631b260b3504588a906f12a0d9b26a09023f8a08a08b1204af0af2d57f06b3262d437b1e2ca32c22cd916a166d597e5b819ab2afe28eb785e54729a56457417eae912cd83657f0852e4b78bf5949908f15751cc385fae608d2e4234b29b208d594cd5bca7056c9917317e4e8ad152bf85385f8274d923d5b63c5cc3745f8b30bf1365c8ad152bf98f51d4136c16e2046b0b285caf24c83596a5054714e1b33166ad472e65ecc38274b304eaba5c85995d15e254274b9264534a095228e5885f5473665aafe0ab8d5ababfa8ed78de17917f1f41ca4c84295eb39722b4588c11fc55c2ba2a5bf59c8f1790bcaae2ae4798717b2bca90ad8a71822d48f0b92bc8563ce7)
(br 154
(k 8 14 0xb78a993e15e5b8b69612de59d2f0a9a8e0cd8fe739530ed12e57457857af2a3ace0af51c2a55363c304468b919b07b5e5471622f23042947b0a521c58aa6b7836eba821d9b0ed25d6f17961d53187584bd8304990e730e1166083c8c130e76af22fa22c60460497176768bcb0e504b90604c15e4b559d2f32c2de5b461c5cd471530e521c9797d5bd7932cbf0c10ae96732c59caf2642bcc796f56467454d8b0ed59c2bc644b69535d415e5d5675c541057aceae95215e304e937454c10a5bca95cc2b454a922645bc2dea9932638bb1872e62f27a8a39672a6c097204cae65f98227cdb)
(br 182
(br 84
(k 7 13 0x3b466cdb0bc9da73865858d732ce5fcdb045b1e1325786dac62ceba9b2a085383f8bc863b7e498bc99965d7f17959c0c123c4f8204a72fdcf04094e17e3b48f6dc365412aec7810ebcb1e3b42045f866b726dadea98df98b0d5a82304668b51993b57f15d5bc36476b1e16e364376bf98f2ae5bccb0a999b5d42fcc13357951c24cb785a8cd88d364638ba99a19a5f84c982bc85e42956f63cb1b0e0b3334a49da3265e432c2ecd958c62d475052f)
(k 8 14 0x36cbf0c10990995e5531e6182264e70993657f05e4a554c0d9595bf3cd6f0c39320a999aa48993b43b4608cd1b2bca5e0b115a658990b3364264c117e0852c46c8cd182bca8e1571ce36ca997e51c3b42cd470669da2fd530c098264c5d851ca51b666af21ba3645da820c136d8763c5e45a86d8cc93e6685e5533043745f8db09331c991415a436c739b2bf82ed6319b2c61cecbaa6979361ba19a61c3355d0b5395691820792c428e4c8812d409932d532e2608408f509f25e3c99abc829cbc996182578c797631623c4c97e6c91a18707f39c6c86c95eb38bf1870bb58c2e2b1a82c78c38c386caf25fab62e25a42cd990bf6dc2fd5d0d92bd4705dac661c19a5e44c8b532c6086698e3742d464cc3842af2409b25c5674bcb7))
(br 189
(k 7 14 0x2caab8cd9521960de16676aca46832e65afe15d1da564a6af213656ca11662a4bf0b9182579ce2fe2fe29a5fdbf2ce798bfb4e0dfafe73b360a91e6658cd63c9f15b2ca0af2b22c2c38cdaba5c4d916732c574768a7304e72dc61c2fc588b75945f419aa6af21ce2f24c85d96acaace1960cd595793025241b361c72aca525613b41dafdac61613b4235795bd2f)
(br 203
(k 7 14 0x13e1da5e4e7035ebcaae4f824cae98f1dac086d87f07f32d790ed5c43049f5fc2cc29c6f10e1b6c7adea980fe25cdb0cd2cd7f1790ababa2babf93e65835e4faaec7827ccb18213eae95ea385bcc085a4cb182bcaa65c419a14a6caf219a5a8ed59d2f0578604ed1ab5e52f0af5756731e31635662c32d794bc1b2b395e1792bd730af63d4705e4b2b260fe3046acaf575475fc08b1963752f59d8717f2ba61d5b18f58cb7)
(k 8 13 0x4597e61cd7ae6163594a0afe0bf1ced59732b25958f045aca1d261cceb1e0e719d365412cabfab616566c035bb6cd9af6ac9f0e70b561d8f0c71ce2d4af59c1792c649ace2ec12e5dafe17d2f20de504c76644a8534932a4c797102a5792d476863a82b3b5606cb3637437466cd919adf84a8a92e2d5854976b3b0e978bf92f12f35e37abf8fe07f3045943f99a0e61fcd9196cc83346cb3225e4592e31e31eb98b3a5edb8c78b09652f227d7f73c3742bac99b25783364caba6042faaead22bab882e5712ba59c2e5613b409d3657f07936d416ad47)))))))
(br 142
(br 160
(k 8 14 0x332658bb18e3725e8698bd3a4a902c67f996548a99a616a0af24ce131c51c674c6b321a654857cb558c2d4af314584a997a2e62f434c7095eb782c4d30499c23d4c70e116659ccb065abe34cbd0b9b0a6293ab486385e87099613e384c72741fe274e72e66282f4e707393a664c5292548af8739fe1cea396aae8598a71762bc1e629c314db5bc3ccaf1ce18762d5f16f6644f93a0285772ec59ade4782de628a39961665e8fe126af8a70c523c2f49f54c58c5789d0a92942945b49b050ac612629ab98658a158d870932bca90a157cbb05d8a3152c385093a1b62d228cbb58c5384e9962bcc51a52ba63457d69062b4a58d6d065ac62bc4eb125d4b53fcd9)
(br 174
(br 127
(k 7 13 0x19616732c2f459ccb12ac48c594e548d18c098361c3a4d798564c60c182649d2bd824d8962c9b147060936c186c8cd29c59ccb57c51c3248f0c1136c5ada2bea182d44c8c915f3124e8498bd15ede8c1b322b62dac1b0e15f264b6ac6c08c397104698261da118760c324af0bb56d7318313a61c29c204b51524984995e50c32c264bb15eb19ce2b618961cb19b2334254578a7304204b5594c5)
(br 175
(k 7 14 0x3142ccc90b534c31469952292668b481bcbd13eac9830b31a6a384f99232e17530e34670d9965c604c1704182ac9495fc1d2305971a6b4865862843982738930cb2658d18129232d835f49d0c10d4b7e332182beb4630ec19752c64984f8ac85f47f3049917d2ca60c933ccc70c29925f41325e8705973066497d60553)
(k 8 16 0xc539c59cb698e2ce34279983584a381fc2cadf92613ecb9e63165858316151c2d454aa6d784f8579260c56046991e34a1a6c498328665d7d0a48e10a93146c91e18e324314338628c92745256317d34c8f1f4db0ac91e0932bd371a10c9aeecbafa18a5f56118760ce718b15e5854767c39c61c93054afa5dc6d95329c4dc275a70a71a76055365c16169cdb56c664325531610c954cd351c12665cf30384a765cdb2b6638ac8dfafa37ebb8e0aa63125f4e38152628b35f436cc70498648599c26d859ab2c0aa6e08798b9b4e74b2e3120c4969274c5152be84998ead82cd370d309d18234d8154cb49610cb1b22cc73b32a38fe0f30e75f5970c71cedf89b81c2c0a6ee19992c2a395e0c4ac6664c519232c608b095e1493cc6d98ec18ad8bd989274182b0a8e182275831870cc966b6aa63026383a55315331d9727d7f)))
(br 195
(k 8 14 0xbd18a0bd1967f8a19b62f84087f9762a6659423020ff60cafb4a2dec284f83144e952c082ce549fec6a9a2de5356d064a92605652645f46258d2da17154c738a9b029e8634f3264b28634352c68c913a5e9850b1b1a595992fa4cac2608b0854c54c9f57d4916f2c2292b29710d9534db334132b08c68b89492cac49b211e334738be93e073ae2624d94f498864ac2cc85486498e5c40e15f49314a27c54cc9524b284989f4f45b43253d3fc1c212a628cb26413e4d83b92a126629921892be34cc92f415f3259d52561604b50a93121892a457c7f9710771465496a9885e8a758575)
(k 7 14 0x628d323cbf8539832bc0d32c2478d4961316182be98d1615d4c757c4dcaf24c2fa2ea3043249331d5f27c2fa5785258314924cb298e0933665f5812ea335614bc32e63860d6931a5d465c8757c5d460ccb32e978274c7182192ba93e1c234c63adea9857d3d15b18960cb7ad218227acc9635b457d751432d2624c0aca05d936648af996286314cd584ff))))
(br 136
(br 160
(br 108
(k 8 15 0x2e4ff2f2b185e8b95645656f0cb1532cc34a624b689f5745754d2e4750e50a51762f4634cc9725655f0aeaee578c38c187b1b65d85c93e14e5a85c9660f63cc2e49f2bc27cbd50c2bc7285797a32c30ed295d2e409257966b68548b51360b557ca70409722f47f024d8b3cc2e4e72ee578798db18724c8f06d91eb79a6df89789f17718d3fc2e52f50c624a90bd18b2bcd309f15e19d2f25d8b93fc694c497961c2ea5c8bd16697adac98294598af09f1322ea52ada6585784f96d2ccbd18915d69416aaeb325e4b29751a52baa684b84984991e5989f1472bd6d2e567)
(k 8 14 0x4e8bd0b915f3b43b4bb0bb2f4db0c75b4a90ed1491930b9284a90a959cbd32c16a4e8b116f2f4d31ba1620b134c6398d37415ab298d2d4176634db18d31ca90a915f31a34c9d18e13a2ea639765ead215e13a13aaf9762b662411a6d9da0b332c224489b1073664db14327c9d2e43d462d5f2d2316ac8698b90a99126d85d98e4897a33223c6381f4e92ec36cbd08f34c2e4cb2a418e1a65c9ea2f43325c9965aaba0810e7274bb0bb29c5685d9622bc2da5bc5097f08714e5485856557c2b42b4a123cbb1666d8398b69062cc5bc2a65294e2ec2b4830ef2be5b4993fc29cdb1531b64d857caea6a26a47838ada14a3fc479364998e2a651c7782d4e757c2d42d5612bc1e4c70c39264786dade698c482da6394aaf8538932ee438528b48a55b5470afb1a60ca396139c1326396d1425852f32ce5))
(br 118
(k 8 15 0x799592ee30e2a54d28e668bb8bb9872742759957451c3025ca7a608b28b8b1a1e65dca3859aa6aeb5e152ba8608608b50b93349f02e4ba99a1b6728c15b41967284f982c493615d2d4524cd3840de5c860a7a334302a698e19aa495215226251d6d1591472a61771e6b6a92cc99a159334a6b1a31a33261c60b7e1c15f46655365ca38cc8c15e55d1492da5ed751fd7f07284c4c096a65859982a98c69992c25640cb1664faa6a499a0cb19a2a54d19d2f2ae8ae8668c1abacca924e82f24e891196ae832c9f15260816d6649f4c4235593342a5752e416d3058118b2f21265989d574136a98a99dd24c528b3079152294c09e6cc85745f58124c66ac616724c1665f4931bce51795d4c757c5b472804f972668c15b5990e56046645cb1a98872aca2daba8ccac2978cc897b1a05cb32668639cab693d0a90c73941c25b4cb2ea29ccd5256f)
(br 174
(br 164
(k 6 10 0x1c336c4fabe1b6bb857ca93cc1835fc66ab23125645659957c196738c997336c57cf308f56d775f4b0832d5f1762f457ccd16d14e19aacafe13a2f4638bb192334b99635dcff)
(br 154
(k 8 13 0x638548bab16304b918b15734e9e8be85c97d27c336cb84fa8e60d8b18b2be16a57c4eb3aa9992c08c585c952748ad856c6049f2da5cb4e2ce65cdf8dfaee60d8b0579e627cc70ef3063165b44fb2ea98675772b662c32d673fd8919d0c115332411a6097232e136c598733e54ada1822b6548c95c4c18cb95b2da62d7718719762456d9b2a660c5c5470ff31665d7764c2eeadafacc82642659d1721d20d323c5c9923e96a3320e12ccd317607d2e4cb0a71726384c9ca1725a8675810cb3d4bd15330230e5dccfb321813325cb166493a09d67429c4c9ea0ff2656d09913a5c85c86493ecf8b530579)
(br 158
(k 8 17 0x1962f4a93320b32745e9d21966c8698b315e13a23c605532a4c918b30212218b6049d1d45dc365870bb9b634c6c8850af2a4b30c090a274e9286392392de99930ec5b7e5c8599533023322e26258b18b54cbb82e59931654d816fcc116330e62c5fc5785fd8b6f4bbb120c113a5c84e992cc9420bb3245e82ccdb0c5977122c49b118960437a64b324e8852e42f43fc58cdb3325c85c9a6199274c91710d3624196648c99a6ccaa6548479612a62e213a3fd8915ec386485c9a619232c9d664664af96758cd91f42cc2e4e10604a91613025c9c24e8dd0b92f42a45c9823320db34d9319319362cc0b0e1722745e9826c94e1472a61a66c8b29d20d35ec779722a5811bd0d337ac586b58b61c57d6317b6057117730213ec9861c9d182d38c398e30eb08469bd18e2a657cd362c192de9fec4839cd30a132c50caf8d309f3bcc90b185993634cb909f604d9059ce734ca9664b5)
(k 8 17 0x4989f0af3841b26996632c2545087a8a9b3a5499205849536c698bc96134a6c44a9924e84e9421d4468bc8a12141d458c9536409d3a5812a4b902fe57c69972c09d21c12745499205cb0230ed0b160cbaa6c08af674d9057af6b08648648a934c5d8b095eb482bcaf85793e384b90e119f3642ccd30b932c27cc90c91b65d93a17527c27c8f1fe2be5d99abc8fa0cb364364bb04eb022c2698af3242742bea98ff3166caf218e2ed5916318161c489724c8274639c218e6e82f24f8d26684e861c9f334b9034c691ba4e8e55a450c13a66ad25485d865c7d2865c82a650d8727ccd364a7))))
(br 90
(br 195
(k 7 12 0xafaa63fc665650b92a62a64f85c86c91e59cff6053d0499ca1ce3fd811815957d03fc709b2b8b1a2ee4bca9aea0b2b020ff364738c96653d05eb02be9751716356118131a09f1ce3fd814f427c97849b062be7f8e75d5310ce8b95e45f454c54ce71febc9ca0b7b3a17aafaf227a5f5676044f4beae21496743a44497a1962a65e8fa12f6744f86059d5f4c95d535)
(k 8 13 0x1136655f5f460c5a465cb7abe5d57d1536344bca99831532dec6ae29896116f17f32e302b7aa639cc4854d6f60c604ccafa1993655f4f427cb798115f52497aca1991cabe8be93115b6a5751570658d354c97adec0a6a2c61ca5d457cc6a5e19b5d59d2e29885695359439467dbd0bbb3a0cd3cdb325e38419abbab6cc84bc5ead23323345e8d357c13eccae22d260a620ef2beccacabe9610ad18d1992ce13234c63abece95b18272857c57cad021cad54d6f6746756717a0ad57cb7967172c6b0203c8c92759d0bd1f5750ad0fa3057d4d579))
(br 188
(k 8 15 0xc72b45e8408b318e5344d4c117a4e84eaea08f21c26cd48a3aea4f86998703fafe2a6af8d35d4b8a9a09f14a3840aa0f23f93e5896566454c69aeaa499a1fe332c38528811652c4664a116415a6385287f9c2668baaca1ce0de529963c89a982728c397519a394d90599731822f427c5b4bd1ad275356040ff16d07316732d536fcaf9773261eabea6a564c129ac6815a5ed810b33842be5bd5332d350cf97766433270a6abe838465b322a618232cbdb329a8bd8cb6356d2c22faac87097b1a636434c568e12f6c08c0996a68664ad1615356539499)
(k 8 14 0x3165cca915f674b88304baae257c3942a4cd535311810b933298ada16d131316674b6aea548b918116d372ba8a5305350e714a1995b41fe50dbb29a2cd7116d64cd94f41fea685cb32625650af98b2862cc166728c5ae2a68c097a6c84f99ab0854cb293e1de19ab78ff1baba87395308f2ee6d854cc717a2ecff0e12eab29caa485bcc1931292b69612ca0e93fc2a58b0bb5854d0ff057cd318e32ca9b32a48b6ac25341969785986d9761663a4c7196a6b020479a6385490e96056539429c598bb196374cc93163499))))))
(br 160
(k 7 17 0xaf2be2f42bc2bd4734c0658c38a70fe6c966498a90a72f55f0c49b21660ea1b25094e0fedf95b57c2cd7f39c18a4995e34e332c58364b309d32c69afe2beba8699992bd472e428e5a8dd0ae97a6986fd872ce1661265e8ceaceaf8b69e616606f2cc538bd57d47365610364e11fc63436413a3f996df84e86c9bf6645e57529d5f54c17f2f2614c682e55d0e12a599274cb15e1521766eaea4f87989f0af61c27c56c499e6bf86649f5dcc7)
(br 164
(k 6 12 0x33e19a6fd6f0c3adebb89f0cd2ea0394872d53516d10e29c7695216a70adea98cc85aaa62fa192a98a99b2c08be8ce98954cb08bb06597d274bd1a6728bc81a65aaf2bead219919929c9f2c25f4cd0cd5755f)
(br 152
(k 7 12 0x5e89d04e9963847998713e1727382f4668c15e5531690a9996728bc89d0cb5f4c10be93e66abe5385c80972e55f32ce50ac9824e814ebcaa613e5c99a0e521d6f3b459c2e4c097513e126be827d970b95e4e757c5b429c5a4c0926af96f0b498157cb78c921c604b791e18e3049f54c1992044e9752fabc8b951cb5)
(k 8 15 0x6c893312af9772a60b789f605532ca1875f42face98b5845f56957cb50b918954c57d711af18b57da11811525a460462d712e45b56151d5d06496a2a42a45c98130432c32d5f394ed0f31ce5c454c35253abec08c0959189182b787396f16f32d7505c9822b24e93e768739530cb57c13227c9d2da16f54ced1ca608c98a98498c157c57ce7395990af9962de57ca76345ec2be539962be4faeabc8578a9b0228e3cd6f0a38a99e6b789f5d42b62bce70cdadea38a393e5dc1e61bc43ade196baaa6bc8b681965d55317a3945cb0209d2de658e71532f4beb3abcabe5a8a3862cbe99909f624e728ecf861dbf05f5676fce7137172a395e32e5cd5306059d62c19930e658c167432d7554cbeabeaea6a09d1a6ae8395bf17951caf2fe1522eaae85e4cb176728cd57d4d)))))))
(br 162
(br 137
(br 105
(br 115
(k 8 14 0xc38b516b264216b58539472d461d3529a54860439ad65e4ae82fa2e873604991670ae94ea396304c88d42c6f5475acb30c0aba1523023995d5ac42c584bca8eca829ca963c2daa3afa073234548548ad205352d59f23c2d4d584db2e25c52c2e4658ad25d4704b9621622649b07313607d264972e42d651c732d43448b95a3f8a59ab32e51cb35fc1732165745e54b5948110b53455c5757f14b6fc575675642b5350a963c2e425cd10ae9a21a2b29322ba2bac997d654574a70aeb021cc2ad4b2d46443995d2ae2ba264264589355f59318b32637ebe84d8a765c2ad9f52c2d25a99314e5748d5e547149187584be8acace37e5fca38bdace63c5ec26473162cf84caaec083998714707328e574b51496f4bdb3e0e65744d8ad6bcc7b2617b1bc538730cf8e6a3952b595e02ac7d11e26c5682e8ad23453ad614ea682ccb514ea395222e2b45e4b552c0d9254b305d2a42ccb5574cf)
(br 109
(k 7 12 0x19a568b584d99a574b915211e5d88b97e172132564ad0224b3334354a71170aca2eb78b58de29cad07f2de29cc79722fe172b79323baca0ad56429d6501bd6f2cc668448d529c5f8be8cd0de5683490b2a56b0bb03bade598be9652b4995242cc172a3aba28e8b81aa3e8b95bc5bc990bf166a394e04cb2655c2ec538b35bd5d09914e4e88d56417253833c61c6f1f4538b79325985985c91e5488b8a917929cbf5acd9)
(br 103
(k 8 15 0x11a1695bca594e16f2b45d8c79568b9790bb156ae8ae97d0a73e45bc5d95d224bc96a1f23a42c64d898898af66446945c2ca1a51756422e56912162bc8224cd5743344494e1025745388b8a751c29a5395d4d419363c8910b31ebd885b02b595210222452cad2d4af04d4b563c5655d056ade13666864ccd2f61aa2b45f4cd5bca70be8f90892bd6f2d43355d16f0ad66c58952b5a9218110b2d62d6599475749508f10b574a90af17e8b8b58ae8ba12a3e8a918f2f24694e07d51c28e3e90211a23d6b2d4d9)
(br 133
(k 8 12 0x18f1812ae4c8ab23c5642baacaae3265756b10e2baa38ab8de33e0e6df847b1e30e4d4c78c61bf51cab90e12e5746f2642d6538a69d2588cf8b52ba5595e2da37463c5e549056a92b596223c2742745c962578658b29662b48d0871762d621cb31471472b25984c976166b28b91592b48f1612f22f2a385a54721c684a38b094910eb5aca2f2be8b285756b31eb486556951cbe8de04eaba244468fa33a1bc99564af354644b485c9352fa57857ab217d5e4b48bcac228eae8b4aca19345d5932c5e5492ad6f)
(br 139
(k 8 13 0x16f1811fc2e465af22d62da535792fa0de1cd812bc11a2b27cade0a689951d9116714b5f4ac96b3e4584a69591324695e31e5ac15e4682e8b918f2b463c997042656d5bc1325798f64c6045d48717518b534af2f2a5aca558a38b39475bc5bd6b31e31e2fe2f234a8e17e63d4d16f5ad5719d1572c6a68a393529a112b0843ad60de2deb59471c4274991ac21c5341dc3593255866ad6b395e58836436547179176575572fc29cab8675610b3b1eb4853af2658539b2b781ad9b06f16f63ca68b486b5f46319b51c2de379560e09975a4b08bdaf2b795d0ab3356b2bcd5)
(k 8 14 0x5843a457acadfb0e30e2bd8f01cc992bc5388f67c6745e44399616632c61d492f21d2565bf0cb21c61c5fccb31e5e41bd68cd7afa61d491bc2ca2a47723dc1021d651960d22a46f525970548de2ba10e524ddb525e5c126a0a921d750cd63caf5bc2a40e6578cb2d40feab8bf1575bc25ca58a917d1ccaf2c419b52caf16d0b5b82b48b6af2b782d4b6ade2fc584a595eae9aa3465cccd98f2da5a4a5844839889344c783996a2de334ae94b5945945b4b39592ca4c8b2ad63225955d1a4574668733542d48d2bc193234b28fe52c52c4696533e354af0873725a4ac83f8d511abcade0cd2bc5499363ccb2ad47))))))
(br 154
(br 165
(k 7 13 0xb79561795cc2c42d4508b15e5811531622fabca927f858a2e2de2debc86056f2fe19b5bc2ac7c95ebca8e19b5e4ce9870c698168cae86e56f5e4639871bd5332c11a2f2589fe2acbb076865aba2a6bcafe2bc604ac8d58ff116bc85c8a92b2524af344e705e493302a98469811f23022a6ac8be97b5e4a10a92b22debc8f932ca308d16245cbb1171a12fa565791595742a5812bc54c5bd7d524cf)
(br 99
(k 7 13 0x859765ac678858509492c581049ace56c2f2b38bf8b92925e5532d6c08b38b3b0252424d5b2ed870bc90b61c5e55357442c33ca492f15b2c4a115b2ce17e4bd6b1a426465cab21625e3a4cf2bc65b2630231a5cd5905584e962bc90b055a16ac95e2b2173564db153216558858db10b26427450956bc9963362c237ec08dcaeab59791530690ab1b64c8568996e4589815ac2b4d10e95e57d10b17d54d6d5256f)
(k 8 15 0x549492b2688b384b94a6585397e26e13635e5495d5ac2a4aeace6780bf54c5a83b579153524a92ba679420ac9421591ec5650b0e9574a31af5ac2b231eb5a6e5999e19318f1845499e304ab2bc6d88581f59d1667c8a38cea1633d5d0b352433c8bab23562f22f2634de942e697f17d19505295d7446790ebc8e8b222feacb5e08133c7685a95698aa621631e2b25e57333ccd867ad6182182ac8b39525285850b1475e451ccd90e152c7839ad61325095657996b785894906cd5b2e659cae94216745c1ed5d2bccf1ad1629d83e4234574a15e415e85ab267868a920a55e42e6ac9170b9ab2d39426dade17331e5f50b0b7a1618159d2f276bd9962f2584a484bc85ace658a49b657404cb7ea49b663d5b61cbb)))
(br 133
(br 99
(k 8 17 0x2d2a6965204b5849ab2126588a50de2acaf0a10508b92d28b8b15f412ebe8b299b23cdb0cb3022f237eb0865cdf9932cd491b69b9690af66cc3ad62ca558a48668db5e452433acbaf2be96b54c35467460aba2f25582b4ab45c35e8b96b294154990b593a3362642cc50b3aae8528ab3745f4b595ae0ab2b78b597d04dad65082cab78ee2920b3136a4ad6564565652847909b0ac942c08acaca0a12cc4dad619116b524a11593055d1a45ac2bc4d8b3574d933c2942d4378cf1022e655893162b482c56b2e4534585952d64c8b984599b0b364c2c42c5af6056b5252f)
(k 8 16 0xab8675591792a65f452aae14710e584ed050aca11c5593208767421d7917c564132768ab14a156beaa635ea38de518bb31e29233ab08b98584972ce5cccaaf62cec39760ed2ecb4ac69799611a5b4ae8b599f2c60fa254568b315626d9335463c6756f28e0fa408205790398fa21d930bcae661ca10de5742da3782382386f1f48d0870d90c237942b79aa1610731bc7d099284ab0a109d634558b794909929a2a5791bc1931f44bd8767426579584a532c20425ca50a521cbb2bc18f09bb1e5955723cbb0ad0c3b4e1425951707f0285a34dc8f12eac976142658b35bcdb1170b51595e445c0dea9af265ade1535bc3055957464c142b599a16b4dd5d14d2ba548a49172f257432662d1756416a9b86b06f0d52cc1aa575492c241af6b5ade2ba4bc5756f2d6b98668a916b5bc5bcb52f22de5f55d58caf1652de1062ca9b8ae83756f326ac9422deb3850ac68b8c7840afa294b52eccf))
(br 182
(br 77
(k 8 12 0xbd85f8cf18eb594d2a62baa3852d6527614931d6b28e2f6c7873aaee086398f14733c33c5d8c75fc5ac61cc795745c61d5d08d1762b4b523c4eca98c3b1e27654c55d6b5245ad6318f5a432c678b521c7d033d7b2c6b585ed3b2d6c3966ce8a3863aa630245c7fad61daa58b58ff1cec38c7ad298833d4b0bf1653fc3fd7d61ca382fc6db7eab8294a6a2e5ac196a5a8ecf82a4cb1462ae5789d9572ed8f02fc66aae2ae5dafa132638b58c766c55c2ec39d574ed87065a8e1ce51d9b0cf54d4b5fd79)
(br 63
(k 8 14 0x336b399e2d67f89d8a939c21c2fa978cd843956a3898aa6658a98be8438ab51ccb5e43b451c66d5333cb30b31965f8db5bc25eb395b2e6173584524ad132b282f2b28b361d3b12f1fea69763961915352f1795f4644dc97d54cb5ac615a2642fcdb0db29c51c9d9462bc594bb0689520812a4bf1b629c6589739d57058858af2a68658a4962b58326b5956126678c38971267f8db594594b784cace193524c38c3932b58b296f5cd2f1571792d2196beade66c55d7354cc7)
(br 99
(k 1 0 0x0)
(k 8 14 0x3545bc2dea495a658ab1662f25f8558bf1790a9a2e17ea3ade2de2d46f25e6582fd5736c32c5f96f2cc9716f14b04397945c3e5475bc45c535792fc58d2f32c364b4854d6f52451cb294d5e4595931795746699e053996978a585299667947276599461795bc2925a45a5471f445ca3a622d61471bcd55e451cab32c32cb315d16529aa58bf15d2d6609ce2925e497855832d7952c66a8e14ea695d030af6b58b59666795e1fe2923b4c3a5e36c14b5e54d1b231eb4a2e18f5e42f26c9fe36c4c8b197318752d4959417ebd8ad819cb297ebc8b2a92c3a765d81cea397e196a58558296379575fc5e4cd866ca554d6f32c32c7f9662fc2fcb79b64b853463c2ad6f54c2fc37a8e24c29449a5e6585fc63c63ccb5bcb1aa6196a68bc8cd51ccf28c4ec34467ad61a233d470e753433cb30aba8e5f81bd790469026782aebca8e33ca514b2accb2bc1fedf93b14d69c6852f1572762c4534f90cb4bd8f2eca9))))
(br 189
(br 70
(k 8 15 0x14212f524594534a11ec58436565161574354b08b2a9a33ab386aababc86c8d55643642b4bf162b4a765d8588cd07b26459815a3d976132599aa578d386f31e1792ec63cb595e2d6b782fd65565170c6857987685612ca6445954903795eb4a5e6586695d0a5035549574635790c12d266ad619b5bc5255d2f2326b58598813356505399aa68ae8b31932ba30ab25785692f1692f2a695214d45c2f22cd9b59432cb98768ff5945e459ab251a961b22b28b8b79a715eb292f17929a106c7b665d99e09b0a12fc284c106aaba67867966578a48aeab263c2925f95217e304af12eab8b285385995933caf52ce7)
(k 8 15 0xd9b2a678d994d32d2f097b66c7859ccb1674bd9b12f044b3626e5999e2fd6b0bb06f2f2294cb4ec52c4bc972765ac29455cb492f684cd98f0b30a71bcc6ad62f2a68cf2bce7063d652b22ba2e46ead65782bcaeaf22ccbf1652ba0d25fc1aaae8cd0e72a42f29b94e0a72a4342d7aba3795eb585d9da678264a71ce1fc5d8bc9312fc2fa5acd531c32c3f85e54b2fa67c2f240a6e63c33454ad6578bb05e4a11a4c733d170a702055d2b26a97f0af14e5f9ce2ed3b022ea589baba26e142c085759b2a56b2bccf0ae9aa304b317e2962cacd866d7f30eb598e2962b25a4589654ecbb3fc9b))
(k 7 16 0xd129c09314aa993b09751cb598f1bc39cb196b2de3f92f32c39c5194b2cc0fa534d112f156658559121a258c65b225787f92f2ec1fc1bc7f92e2a6b79b60a3aba45cb18bc9692e6a983b46054954c6c98f196b794614d59cb78a3aba196b581ceb5b1e5748bac65786046592f45c5cd8f2eccf))))))
(br 139
(br 105
(br 87
(br 161
(k 7 14 0x1fc2ca3f96e1791cebe8675794d4136bcb1e0cd5dc73ab22fa63c2e464c99564564bca96b29560cf83446914b5956966c5a4e75f439d3519756464cbe85599a19eacaee3262f22244699ac789630e2f29a862dbf56453456871132be858cc5ab25f4b3aca392156c9b1e4982facf97633eae8cbac62bac38c6965169224ac98f3356b)
(br 143
(k 8 12 0x1575348581cd4726a146274b9152318319322ce64c64d570bb52c52ca30891523881b44913a4c9260cd204b28b79792ce9a827446b3a3025a4cd1815b54716915a2657d19315a2645f4a91676049338422452ca70812a42c424ca926c1525ecb2af22fa51c49ad25699e12a0fa4884a853541204a39b20de18c1bd6126432ea38248c62965bc6f5e413a248b95f4d505049336619acd8588d558d670d68d132e2ed4119b4d4beade0e662c15ab49752ca5757b51cb7)
(br 152
(k 7 11 0x68439c684c9aca605670c09770632a4a6b423329aaae18b604c98c0ace12e334cb83e54d6057b0c099d5e56f51c2e4a08b7aca2dc18d7758c6bc092ce94d15a55ca902b4896bcb49760e2535810b932e11a1026791230ec699a302594595695bd6b)
(br 53
(k 8 17 0x1363745bcc7842d935943e45ed8f1a91993e5650378812543849116f2d62dc9d0dd264d90b11f244ac232655c3656f0c7932b1b2217613a5354b0c9b0e5bd6b18f58d690690b59266c8389522dc2ac51c7313a4cb0214d52c6bd5718151cc7855ade2dc6fcb79322deb1ab2c585b8ab0b0ad6588c08e21565ac990d4932364b4858c7324c31e604992ac6046bd9319a5bd593442c4408d50715acbf0b7ab266463d692b5670e712a27413a3e87512a6c84084092a1f41444093a7c828c58cc795a275693023481d4ab16e1244e8811772b4a90499622045185accf2b4559121b2584c083e9ba2742ecad2659d01954b1c93022696204c936588c08493446d0b69a23e83285b8ab1f4a90d10872a44d99a06f3541a4604711524d84c8d529c9d04e8a312e348a916e0e652c5492616f63c992b579)
(br 62
(k 8 14 0x6a8ad5a4b28b596f2f618e5ac49a7a374aeac20b7a7a5ed612eaac8b598165c32663d772fa3360a95d4ab2caa08bb94726ab084cb021612ac56ab20d7932c098f18f5856b1750e22ca4c926b381cc6e5652642dc5956b354568b28b2a96605750b51755954116506c8e62fab29322fabaab23023645b5650b92d442d7b13d56444ac2c58264bb9b20e67c8cc8409b23441b285889265610f92165484689d0813641cc6c96a31e568d10ad2162dca903989215a67912b481022499a1122345b8e72b41a4d10be8924c82656f2966c839cbb932c0ab2ce826c3985b996548d909d0cb1a4d51a20a392e6a9720a333c2745c9aa2dc2a42d654ad2468932b42ba2165659d1cc1476855d2b255cb58ad1932ae5ad6d32c1f20926a996be93216d64c468b90cca96326674b5ad25698119d5742e4cd59579)
(k 7 14 0x32d4710210e086408361122585699e1226cc6f06c92e102548bb2dc12c12d4704b1fc5d9320b95e450473aba296398ae92e0e7574a90b91a239cc7b261322b4449764981c499099254548498ca2e5810931222a44c84c9ba31a4a84c8a932c2ee65912558688499761264c859499604254e7099172224ab5646bcc08499522ca604bb2f2334ae8b29775656b))))))
(br 102
(k 8 15 0x51cb18319aa5ac26c645631de2c6c38fe15659c31ebf9592f22257b03f95a2c56333c5dcc09692c6b78438a31621522e42e4b10972b5790b11f22a45dca3b3216219e2c4ad0b11aa5c96b5e42c45cb023b85c81a4ad33c5fab2ab84688714e03a8bf5e49b08d29c1125f93a136569aa2ac2ac2ac2acb914e43ade1675bcb732c15a5f8a70a30a681c569344811722b49714e1024d9620ad1790fa5c92e2f2539aa0b49121125f94615a2ec2aebc8b49125893629c22c4d8bbb1e146a3840afa5499e0fe2f229a5c9460ea539b618b51c5ecc5ace2cab1863d635a462d6f2dd1f)
(br 152
(k 8 13 0x1572ec2ecab82fcbb594f918d15a0bf2c41e4ad2ed791632ca2a651cb58bb0ad10e6589e96b176b2b26b484484d9760b71e43495a14d47c738ab90e0f22ec58ce72ae4d9624b8ab91f0bbad2658658ad2aebcade0a3534388b290e5a42c44e9f2c085f8bcade19e2c426c5355324d8109e94d14d1749b05d29ce707d0a996326d4d11a2751f09b27a1563e8b691a2daa699619d5a42744688b126bc89105f0b1a3e55ccf26cad2a412e2ec2ed3d065a7ab79aa11f2aeb185bc5d99618d59ca996347c5bd575e425c64cb7ac65e5652b416e2c4ad2ae6049d11f1876c45499118d7242dc5fcf960402e9523289d60579534b9)
(br 112
(k 8 15 0x16a2fa4c8da316172b38994f447cb393a16d2642fd3d1672fe61c9d0932ce14e1622dc2e8ad24c6597e1722c42fcb495a1264e85e4b495a5384e96e8fb2639817458c1022dc49a3e33d932b5790658ba2746753d2fa1ce28254cbea3e56ad211a1532c6b4834a8256ada16d265812a462c2e5670a733c32c5caf215762c255670d958c54854af25faba09b2c45e4cf0b49365a8b90b68b093a8f84e88d5e4a7073af255c13a58d6908314e22d7947cad52c2e4172ab8ee0bc9b95dcb497d08111ac594e22c1ccb196e8f831ec584c8d647c62c2dd1f274a708f94e14e6392a6c85dd790a731c5f48b1462dc29c8732d6f)
(br 77
(k 8 15 0x678bf2a42fc8103f9ce302ab8932c41fc9907912e2a4ad0c095d5e41c42e4d515606739cb117d24c35455852d6d33a604b12fabc9de04eb02588fe1960e24997e2c8c38c3a962a652c9317f316b185f4ccb020bb52c13a58b02bc85dab2ab817d62d572eca984c8ab9622b57b0c5aae61d4b39c6b0b51572a42ac52ca09812d425cad3bc2d6408932ec2d47f05f4ad52cab95d3021aa15a408890692a4bb33c7d052d651622a42ed5733d430a98a6b02b68c08a6ada5c865d531812a6b6b5231e302172aba9ac88ba98131ecc8bd8bb05db1ecc861d4d2fe5dcbd98f2e56114717d61cbd832ea68cfafac5a9654d691690bb6cc126b4b1e126beac628e2865ed5d2a617257454ca955c354bb8c8b66575630bb0491b31e43497d2b415a5f58b2c62aed99721b654c32e7392615a679522a637a5edb32c54b5e51f)
(br 143
(k 8 13 0x4e963574b6ac218169cc3817c65d4b1759f1a158d4d17913a534a985389762cbb96326459cbc88116314b504932b414625c5d8a58bb0f452ca99572eec089d53458c5e4b28c7ad224c5f1792d25b44d4bb1ccad2c45742e80be2e94e2ee5185192aa682e8732742daa0852c935e45bc5daca568c58b682ec7f59cb78e659429a5047f15729d77264db15d14d5b463ca68ae98f2da1f45b54725d6105b47903cada3e8b395a0f2be92e0ba264835e41024b97e17d25c5bca70ee5d9aa28e62c594beac617d6cc1cc3fb2658d6719b073504be9655bcb7)
(k 7 12 0x268cb16b1762a45d0cb2ae5698105486f2b58f07f152132254b1aba5b42ec58c7f2b57f0d91572b56f04caba049b1eb084981fce7126b39329e84c8b72ce4e8274995e4590b1961574548c3b021aa0ee32c8717958c16e6cb160b72c26586a8c596e6c95717d6f0b0afe132bc8bc95a3f82cabc95616921c22d79354499de3e8126ab8c59792ee126c784998f58ce73bd43)))))))
(br 161
(k 8 14 0x25cab8832bc0a516e579a21622945b99a51893025ca599a588931872dc52ca50b7162609761794ec6a86357b29631eb28d52bcab3bc25c2e40e665c3f9a20508febd982558344ab24caf06ea5e2c65851f1821422d21cc691322a42344a8a70b2ab250893364af0930815845ac63c5e57d204d5093304b92ec52c1aa5ecd78bdb1e578bca3e5d9367387f8418be8b18bcaeeb2a962966c9460bc86757b5354b31e51852d650d129a18f19abcaf6348bd9121792d2a695255867c831ce19f32ebba96b195e1162f22f233ebb95952ca355c59438663d6319f5ec1fce726c26c2b56308308355c5715652863c5f5632241b2409ce2ac53463dc31651125583589b39d7b2bc53459424cb295e2fabbad22c629a57ab215726c55d592ca0abb664daee1565285f449aca57af2a59766783043fac655c67c2fab1b1e5dc58c33cabaeea583351f61ca317713b2ee52d1f2c667c52c2acab977294cf2ecdb)
(br 169
(k 8 12 0x1ce31c778b782fc67af25bc8b08b1793e56d16d07792e5e5b31365dd4b04c8a11ccbb85e4bf2965b49b09b65cc732c6bc33ce71562de658c59af19e2acc3865ade63a1614b33c3fcb1ade0a76744c8cf19d1572b5791771775e4bf96f32c2c6c38acaae5f9c22de19e0cf5e56f32c5f56305dd6f5e44791f31d0b0294c747c32d6f0bcade558bb84d98e5f8ff0bbb261feb78296bcaeeab8abac667ada1592f2ab8bc8bf30232d770a5aaec982f232cc8aeeabb0e30235eab867996b785f8bc8cf55d633bca3)
(br 177
(br 133
(k 7 12 0x5a5654bc5e46c57d2d28f96f31c578db0b382caae99ebcbae4189d8af08f9570a92de334a128c26c5195d17920caf33c14247ccf17d15715e67af25d85f4bc9422faab9b6e18bc8594ce92629a5f4b4a3e6386c8a11653bcb70c70c716e518931765785087f36d870cf0584a52d25f51f0bca3e4d826d1f63c2d22a47d2ce1365099e5d85c8d919e2f220c5e4ce8e650849b161aa63c8f2bce7)
(br 109
(k 6 11 0xa30d92765d8e706795a15a5f86393627617e7395215230e3f972b682e42b2569790a9674a11972ca669460a12ca4c98e2fce10bb1b217e9d8152518518fe2ed97284b7)
(br 81
(k 7 14 0x5e4a116e1267085fada06696d2aebc99d14270857852a3e4d8364ae8bb1ed7b31c16e5083d85ba3e24cc765c19a25858864ccbbc6b298f0bb97e2ed5707088d334a118c30e2fcd124cef07794b0b2a96b6b962963642c4bba3e0a094247cbf63c2ee5faae1412d22aebc8c79575ec47cabada5f9970d915e9b8bba96f18c605699d284989c22963349b1522f247cae8a10bf3345daf617e55c47d4b5b47b1971652965f56d24ccf)
(k 8 17 0xa08b2af20af5942853b08f365370af5a42d2cab0e3e41a233d410af19e739521652bc9b94b13732a126568ac9427f8579ce4681065794b12639ccf0c747c9b07c9ba23e4ecff17223e57817e7fa7611ab5af219e988578b756415a578b709708d2b4ff5a42d26a8c718b1694c455c73afe106cf8bea3e6793616933c9887395e3fca95ec14159c2b5793fc47c9b0b731c15a2bc8d05a91a2b4578b924c504a50d526c5497e16e594644ff0bf504970f92ca1366aafa31a3165f4b29121b2d3a962d611f584ff61c2bc26ccf1b23742942a4ad2fc15a6a8a92e4e75b439c2e4669620c65285785799a284565652dc0c6588b714a6085f8bbaae36e18c52ccd0bf2964daca0ad1f426d3109b284e701fce726c9333cef))))
(br 201
(br 65
(k 8 17 0x39c5487f07305f8e6b58b0a765285dd1f0688bb996355970d6558bc95d26e678b49610a12f2ac8b5ace2c29b97657865caf2765183bc5dccf32c2ee679b219e3fd6523e3360c614a4385093533c584b2ad61025ac5291a2d62e45acd93545b8bbab26585e4ac97532cb082a4cb3046a83099e5595e1fe2ca2f26795e2da2f6b59b21b28f857857ad626a4397732cbb02dd8f196594e111f4d4504508d92ec2f251ada2da4b9b6b78528af17e0e126a578be97747c2fc43ab615e72c5859b5bccb0b915225cdb0c895e10e5f5350af2f25485dd792fab68529de5daae0d91de21cbb0cb9de6585582acef1265d83199732caf0518be3fc2cabc8709b255c65aee26a26abc96d08d1467095e678cf85da3e26a384cf12e6da961b62ac5dc5bcbc91f36c28d570a32844988f8bf32ce10519c2bd88f89917224c565570b797265a6a17956c9786c91f5bc2e5372dc102708cf16b2dc498ab2bcc7)
(br 81
(k 8 16 0x2bd0b15d384c72f61773656116d0a717e1972ac4b996bda762b219b5949b8ab2b26689aabaa38688b9042d5967421d610bb98709a90e558be2ee77af24c4cb19d09bb1e25c25ccb564a10509315dc7faca33a2b2bc8ceac20e60e665830559334ab0cf3642163bd9d046996b0ad216e2ac65b0e57825c43996216638b71b68fade2161564389aa76ad8709351613222c2c0a165b442d790c718736c778cf19b1c2294bf5dc66c1af47d0b1c25b4cb21c2fc2fcb697b5e53b08f89361c778258708f918cbf19e57aae0cb5dc3fc5782ba9b856af2bb99e142659c208d2bc8f8ff0ff19f5e41564dc8d2bcbb99ebd85dd812b20cb19ebc95e55d3505dc56af26786c9fe19e19ebc8cb2bc5051f5b433c5dc630872ac2acaf3bd4b)
(k 7 14 0x12f0bf1793fd5b1950ff0ff655350b9594c793b13b1a718f2ca2c2a089d16d5e4bb3fd5b12f1de63d6b61c16d3fc8581f4448a13fc4391f2ed5b28e59c970ab10b18e0e65945948959d872bc2fc196b692e31c2c47396d2ec578b28bb3bc17247ccb17d11e6384b9ce10e5d86395e85aae0bc9cebe92f1a75042f2b691a2fa172a08beaf2302ac8cb4d410e658c73854b)))
(br 209
(br 65
(k 7 13 0x578bc99d1370af6a5650bcac26c8ce8ceaca2ca5b97d5a42bcce8ce8c12ea508ce93d3642e4284e115e65ab2b793b0285770e132d6f17e47d5b28c2f20db644bc99b5bc5644d4a12763e58128c1f2658db25c5dc14277b5e5daae0a132e5e467c7fade11e33d5715e2da5ed1f28d4b)
(br 81
(k 8 13 0xbc97716d2eeb287789da3ead8adac231c276a684dcbb19d0ff2ed79594302b294d5b41af2ed3b5641f5610cf56c594ad85daee63af619a2dacc8679f211eb084b8bd99aac8b6835ebb9de5b4bd99a25d7916d07096d5dd792a41c2bc99b1522ca18ebd84c9c25085fb7e14d5b4ac8cdaf6384cd03a97e9d8679f2c0aae2c2216378b29571966d8d7a3e142778538ab1af10b61c42cab32c58450a6e26e778378ab31caf0970cf51c585950658af2ad590c71b69b842d595f59f10b1f2584274859590cb585af0b08ef61d790c70bc94267823996cd8639651790cd564a10af19e3bccb2ac674b082ac8f2ca2ea50ab25e4142ce9b29baee23e0c11c3674baab25085e4a1364ff5bc2d25659d08d13619ecf8578d93fd791570c72bc7f91e2de14d604d09a9332675652ea32eac81fe3bc67af6b295b2de33eabaf250853443ada5e478d7b47d4b)
(k 6 13 0x4ecef05e4aba76b69692c2c383fc9ab0e08f61cbc91f5b4cbab65acbb15e30255c5d96b31c0c723c61d7918747d6d05799e37e63b1631618ec39c265d4b)))
(k 1 0 0x0)))))))
(br 133
(br 105
(br 87
(br 83
(k 7 14 0x7d031b1ebb8318b331edf8c791e1ac6fd970830e624c20c339661f247b3e1521f224c438b16045accd1792ba13a57466ac22c25ac604aeaf26745858b67d931690cd584ae849b3e0c6b9a3e11e64d8f1611815a4aeb56a38152c79471323e86a8cf98f5ac5ac992cc604334b5b1e67d7915d47d7b0b337e1ac64ce1b1ec385f4c38cd0b119abc8bb12202dad6bc952c98549495745247c85351f2a40ea8f9321262f63e4991f43e48f60557)
(br 90
(k 7 12 0x1bf2f2a382f2bda8e28ebb97d5745e5571732ba2ba9e8aea8236a57549056b3ebcad62ba1c45689915d0b11cc13ac988f056b3e4caee2eec78c595d61d6b2aec0833a63c5bad22683a55d0ad2d2574ba84eafaa4ad62ea5945956b0e9574b4a8209a132b5af217751c9a81c4732dc5591e0712744c8ad6056f)
(br 62
(k 8 15 0x1815945a43a41b2ceaee55d590e95f49a8b48b09591d43a4b719a5f5475742c2c995d0c596e2eade8cb16d0e92b5655bc2cac5ac6a08b795d19a2a42b45956d1632a45b5811592ca166d0aba4caf208163c498bd8d92dcab9872fa5a423421c5baee28e2b25a57735e17739cb4b3e3989109d2da6cb2613a09e1cc9e97d2e40a23995ac08ce8ce9aa2b42b44499e33a0d61ccad2dc2b45cafab782e6326a496935432d6116e6c82644896e5f4e95743542cc8d334106132399ce102678cb0bd90626a398568d65b8892a56b)
(k 7 13 0xb684a93a2b256ade58c3a41525b92a1aa274b3574604548c0b262b20ad67d4d0c6b26ab88d1935b5790bbb26b18b08a3af215aacade2da31eb18468ad13ab7a8212a32c274b311f1472cc755745e4166dfaba08e2cc2dc8f2ec574b0854859ae6cf94119961c2cc4e8bc95a4f5af0930d6c7b260ea23c2cc1cc8f1964e8658da1761ccad60458412216ebcb3a594c095a1521cd8d0da2c25e42cd8d23461c3a8b75756f5ac99))))
(br 112
(k 8 15 0xc0859d9333eae85995214964c5994e678438a717228e5dc59cbb8ad099126b5b023985a8c998b0d95dcb357463c5685e4a0ace5dcad82759d5ac59cbba9a29256b3e15ab185dcad55ca923c2745a8a08c3993264274b9059b265f4b504cb0223cad1cc18151c7329c059a8e2a656b3a63455d7d1b35357930e31a535412a461c15253af266a3e11f67c5c85990e0ee56832c1ccab1fc2ccc70a48d92cc5c91e4c80b59b24aaba2245888d13a598a916b2e45e4b59412b46f04c8bb8b5aca3b8bba3e598950bb9631dcad2d56f)
(k 8 15 0x2cc5585daae19e22cad1652d66585dccf29c2a4b28bc867d475a44494e33e58c8b47c58421c6caf216b2da2647d19a18b2ce3795ab281dcad2542c64b9570a92ae25d8b0bb5dc0e64c8d3ad628e5acb518104c97649aae1aa0fab69b20a08be1cc970265771cd810ad29a549cecf85b456aca132abade4783e8b5aca2f2b6859d652b44a83659f18139c264b7aee59439d630bb2deab91e116668fe15a2dc604635650d0adabc85d98130ea69321655e4534b2b020c08cd594cfaf2584b482c58155d470bcb26a994e05124c5b4990b4afa4096a15a634b685694d2a467c6cc732ec67d6f1870d68fa5b5930b75bc51ca762d4147cb9)))
(br 99
(br 177
(k 7 13 0x6b4564a094614aa996b06f33e2a68f8282365756bcbe9694bc1da295412b27ad6f25c0335792dc5e5532fa8f86f0b6a82594ca97d0b95a52f25dd716105d9b2284584cb33a978b28334cb4bc2ecd90b5675690d792f64c6695e33a2bc3bd655e459c6c9a917d5e56f1650a54bd1f61c076ade979692baca85c8a15e43bc64c654a54bc578ca9a75bd410ed0b9504b495d5345e45daee5f433cbb96f56573)
(br 169
(k 6 11 0x1af62c4d850839849849956c58498ab26d790933023356961c156508a30cd55c32ca4865b0ec9aee02f2d794a2b92e5cd1f17735e5cccf11f1596bcce9490cb193146604a4956028ca532cc0af25a5875dd6f)
(br 185
(k 7 16 0x30e126c995d19a1265d96f08b09e32669c23ec98c249859aba2ec23e4599acf85f1811810fa5c8b30a7166ae8be8a52b22b237ade334af057b26bb82ac52a6e052a820b94d4ae969654beb3e3ae29ad9b0e282c5a3e0ed534ca8b49492fa59d930b38c3ac25297617266a5e25e17d4bd812bc322cf8b082b4a55049ab2a2925e57d0c58f22eca49695941af2f2dfb262baceab2b78508669934bc264c995ebb829297b2625e61d9f5ac73)
(k 8 13 0x1654bc334af0c59695945842e5652f25a5411610af675595bc67d5b13716961c574524ed5bc2bd790ed23d771260b29794dc0a519a2ed2f59d870c0b0ebb859ccd9370a1334c3af6b596655db31870c597235236430ec597297866da767d67025d1f67d5b02d98747c9b02fadfa3e4daae1596fc61d6b2bc12e282398ab59c26455aee039a5eb3b0e0a499eb59770d9584aca6e11615d365370b505aaee33d372bc59457b0e3161cc970a117732cab5bcb30ad86c977564132bbaba9b852a3e4bc1a747ce3ab64bd870aea6ebd82b8af08b14e6785748f15e33d7755c2643855d0973b432c708b914247d410584d95049518b156b288f85c969595871871162ac61c992bd6f28d93))))
(br 93
(br 177
(k 8 17 0xed0ed2c41f43c96e05099112f584ed057ae65bd41149142b5b5e0b48438b76bd6b2e63e8992bace865458452a82978305590a55056f2bab385aa3e35e2dc4b8418a516e16e4ec9747c102468a516e5044c95e1773bd731775bd7932c5e4ac8b983aeac906bc9161650af1361791a4a48e90f23647d6bc12a3ead241ad60fa284294d90835ccb284195e0832942957363d410812d4cf0ed11a24c32c3b8933bc63c0ae6a8a503ea5e47c930a528ccb25c03e8c6408a0899294cb2bc0972943f8bc8bc94a59c508e624ccb0cb15e4d96ec383e88f2e6282c79871492e61726c9655bcdb0b52d62f25dcaf30e0af5ac33d4163c0bb9aa398472bc0fa4d96b33c1325782999e50b3e0ad1f405f26ca117518f30e4d9771f4102bc8bc90630e39839942584a532c609de2ba61c5945f4c385baee4daf21935e4a547ce7)
(br 171
(k 7 12 0x18115e2e59508704199657ad60871d733e5798b5e437ebc8678df90ed9b22a68db9613226bc6f4c88b520d770e1b7e19a778578c0ad614a1425791667876adeacae6161654be8af17931eb293b0bc99e11ec58bc9361aa5e4ae95eac82d463ce75e4585871dabba861de36c23c5709d89b2c27788f24c678518cf21c578be8678af136739af30ea18ac89a90e32a57857ad63162bd775cd93)
(k 8 13 0x2d25942d239ad60b35aca19b2579ce1b62ba14d36d612d2a1864c1bad99655cce759d1f0b5aee0cd14a2bc594a14bcc7ae611f1cd6732c0a518c5e4cb5cca19de1da5ac23c595732e42e5771650b95cc8707f0a10feb99370ed2825ac8314325ca5022ca517c2d57710e6785743a445b22b99431912cc20c890ad1422cd652bc19a51866a8638e67cc5ae67785b8468873b408321ced043932b98d52e426a5045e57358464d5917d0e6b594a106bb82944c94130e64cb30b483eac2a09872bab995e65ade1da11ac38cf0af19ee180ce1ec354735acaf13b47ce71a319e51822ce719e28c28ca50b0a6e6684dcb39ce39b262d219a4bc678af534534654cf4d41de9d8b095ec78655672babe8c3820caf2dcbe98f1dab2833d670ed63d595cd7b)))
(br 171
(k 8 15 0x31e14a33412e29cae91e1812e4c3a3e0ed2e56f07f14e669466d816a4b9aa049916c998130424c5aaba5785c8a48448a933449850cd516112e498a32e4af0b10bc8830bc916575592bcd5304ef01f48332613225c6699358caf18f28c524294a30528810ed1631f4a99724baf214a0de1f4a30a51025a9420831f41f4a52bcef0b906bc97594c39952ee5f5630cbaf264cc0aa60cd0b9604ed19157435ec99772fa70c6bd535e4594bb96361ca347c0a392ec987695d2f2438af28c565735bccb18119a3022a4af13717d0c0a9a588508b13348b16f1522e6c08b28ac94ec995ebc8418d788322c6bc58aa610e3263024195eb9ad62fa1522a6b7af2146146478af604b50b597d0b597d2f24dab2458cd85087d09a89aab25088922c564950ac8fa65ae62b25f5432bc2925794e1352bca19532a45f4b5574cf)
(br 177
(br 75
(k 7 15 0x12f59cbc86aade5c85e4b90ad17d1425c9da8f8af037aa619154ca697d47c585410a12ce47d8f0732bc2daa09952fa61d2f294cb0528b097236ced334142b786bc508a0ace9781cd412b230e29ade0f22d25a8c8aba3224ca3e2ce47c9332cb709310e16a5e46696e169674ae83eb5e504285871a72a62cac3af2659de17b2ba65454cca85cacabc832d795f51f05e4b91365840e6595792c28f996c386589b2b25058f050839936c395e36ce7)
(k 8 14 0x5746f0379c22646b4e19da3f8a515d17d5bc5bdaf1971bc8732c31e2f265a822823e832ca52ba5a99e0c39b232cb2ade2822a466b1e6d85ac2deb58932d4d50732ba2ee5ad6f061c7364cae8b59795bca10b51655e42dcbeaba8f8574d50a90e65b83986849918d871c32de0e62a5af16161d6b19333a2f21cd7516f30eb094a3e99617205a9aa4db2616aae8c139c32ca085cd775745dcb532610611a32e63cbe9063e8ac9411af5ac5e4cb1bc504595492d56f33c30e2f233c26cb72c241ad619eac99a578182c78c799a31e5bcb72bc14163c6f2de20c5e4cd05b1065743a4bc841b5eb795e16f18c19a574a120d7333c1b22858739c8b))
(br 87
(k 8 13 0x182575730ae9592d62ee25c2d2bbabac99aa5985748b06854919a574b0a6e598575730bc9692b2b999a4199e29a594a30cd0cd1473547301f5732ee5accd20cef0c38d7861c6f2a466ad65984eda35742ad9316916a28ebc9872bab99962d6050ad6379aa1592c23789d29405509eb58de2ba318872641723783e855aba2d421c368a1265a328c18c5dd8710e2ccb5b262ca5e415a635af2f2a08a39652d450843abab983855917d26a3860b30dee1b3aacaba1655a4b503196d2bab98c995d28c574b35041af1bc36470ca4961125372cc2c25e4a1b8641ad667816a658cd28c28e458cd18f32d730b50835ad433bd6f)
(k 7 11 0x295792ba2d4cf18219e6686c96e1321ec30e8f9812927682cc1ecb936450a82161504ae92a0c39da5c85c95a3041427699ab29b603647d16a52b2605c8c093276ac25740ab64d612baa0861d8154c6bc3782d5b9292d185a99b64c2f2a9b0ebbb9a19a64c1debb8a116d21cb9594cb)))))))
(br 105
(br 109
(k 8 14 0x59ca90ad2dc32661c730a5b0e478ad1524d81814d4ad15b2962ecb7afa302b6af22f22f22aebbb02a68a581fd8161c604bcb265bc2ee3f88f2ed652e429a2344e9c22964d4ca8b7aa629a30e63cad594b91770b95940fa23565654cd0b28a6a965dd8726c1c24c8274e152c1c2352b2a965c8a9ade1325d8a98a695317c55c9b14d14d2ae234e1136bb9520a91d40ba7091a66af25382ee6a8a917711e4c9661531bcbf0e91aa4d4d086aafa1ce2aea9a9a3225a41f5790d55f5470a3b023023024daa64c862c7d59439a5e4992c25a5772e414e6a81f4d5594a6859aa632e29d773355d0ad0ad5a42ba54c61cc997f52cb317e3263264c839952569360b32745b8ad0b695a634a68b72a4e10990ba1aa2ec4e8fa2a65a464d652da0696f4b2af25681bd4b53451c326cb96d5dd5d2e541)
(br 115
(br 92
(k 8 14 0x28e4d42644aa824e97d1b12ea62cb486aaf22ca0a7354594995e42ec30ebc99f3542658b16563d415b44d4be93a3e8c095318130e52d6518d2daa082ed8f5a461ca093a1265a45d84989b56c20553093594136ad9532ce4b8b39536042cea99472ca5f54b5e45a42eea9af2b195a1662749a8bc8c9ac2a3864d812643025e4995942046049954d5d18114b132ae94109911e58cd11690995e424d412bacf8bb98f18f2c64984cb36c3867ca38cfafaa598729d4d)
(k 8 16 0xb5054a8256856949152538539410930a754c2c4a08a725c1e4a08692b424c265532d59305aa8e2f225d536042b40f21bc498812b57916d17f32e33acf94d5e4b1067d475e4b519733ebe85959b0bcacad9b0ea582044c9630cc0492c4b50b18fe4c9265d8524d513a2345a85f5531264c86a94e1265daba16953451cb489aada5f4b18a3aee0ba24d4d039316a9af20935b464d5350433a2e849a9aae9524d8a38689261472a64d96a32c54cb315329c5b84e85694d3442b4c587319f2757930ec0811656af21671692b57951c26acf8bcb0ead8b69672d2a09630c58672c6bcaa609367c11624d9f5e4b1a9a548b48a98dc9a133a0ced9a8e366be8a6b3ebc8be8b0b66c38a38bc96d6cd4152ce1))
(br 103
(k 7 13 0xad2a4e114b2bcca823c8915232a2a58129653862cb1aa617e26c8d06d11a334b10710ad0c726c791b205d1533845f08111ebb87d15326c204af2a4a70a591a04091e7095a11a3e96abc8594cd17d2bc9a8b48668af5dc2f266aca2f26aa8e09b2cc335792c6a9aba1362f228e4da965dc2ecae84d95215270b3e28e16565d4b2bd41)
(k 8 15 0x7089b03985c92eeb870b1614e4d84d8634c71cdbf063af21fc548c8b02d3b26326ae831c588a726c282a68398d9997355792e42e416a2e47331c534bc94e70a961b3136385792bab185f55d0ba8712d2568dd2fa15e1621f57d0be8af2aec589b2b5792ba1361fc4b84c8b52bcae93ac9812e29d7913a5c85cdb332616a1b32e49714ec58e61935e45c8be94e4d862ca711a16a2f2275411ccae95ea58675792fa59c2e4398af25c336bc8bcad22f2bea9608d5e4a095229a37ebc8c594e1625e4b6b36c085e5972daaeb3ea384d84b84d99b6059f30e58d8f05792e167674cdb021a262cb48af3342bd5d1652f215aa08930569325a43a55d1520a61cd67146578bc96706b2bc3992ec9864d5d17b3345b4688a09322d4bd8a397b574af19b149344ca8b2aba1975a45a56d0b331edca8226abcadebb8be9b31792ba5796f58cb7))))
(br 109
(k 8 15 0x5745f4372a6b16a98aeb4e1792345ccc5aca5042ccc594d1655e43fc4d9970bc936c5b6ea98d3b0eb68b2a862864d44d461c61ca550cb294e1432da2b6bb82e543584b2b0e4c859db32ca65c14ab685291ac387f8bcab69aa825d8c797703790e3fcb98b9a6a2823fcb9b2e2e6a1aa61fe63d8705cae6b2820d412fa5941655b541286c78a09655dcbb1530bb5054b5bc5942ba4398b17d316152cb8c5a86bcaa60b954c7f17619664464cbcada26ab98548cd50c326332b9a6a50cbb5dd57066ca59732655304e932be819754d4b5e4c3a9a13a2f2a696f5043fc38452c66c7254b54c9b0a35f428cc9acabc8d18a58cb946a99735356d04c9812decd8b9824d9b64cb7a823022ba50466c990b39a766c5faf2c98bcadea9a6a0b3b36c99732dcc7)
(br 101
(k 8 15 0xa59462a6b199e24c5bcb39632ae4b825d531761722956339c4bca395e25e24c4d95305c92e0b916326c932ece70b190e10e6689d95326cab9da1631412ec9b1632ee5799e2a666c32e66d5352c19aa5b46a38d18bcaae18e58c504bc952e48c98c9a8261d612956d064c66d5724c598abaa62f25f56313b61c54d6f22c294345632762de4ed7719333ca395e14e17952d8d09b09b52da7052aa658c7b31ce10524cf5dc2a4294972baa9869c599cec389798e17754d6f4d432e1b965cca98d2d25dcbea7663c25cbeb662764bcb2adab18b198e5b84ec3d830e57a5e3798f16e33c59ca59ce2caa39772cc28e6792f68c66c9d9472ee27652ce764c1792ba2f2c3b425f53b12f5946cc5a4d11da1ce585871615757709732a61d8f58d7b)
(br 93
(br 115
(k 7 11 0x29659db30a71af34e5dd5d13b2cc09b24d4152d9306cd4b65c2765957b2345b9350d3a82b6ae616965413b5eda75754317b0469fe319350631792d29da8608d4ecb30535433549361c524b486a9650971b24cb0e14d3fcbe97757433aca98d05b8996cd651655dc5957d5e563)
(k 8 16 0x126528b18fe2ee17750d7d14324c1f49b14a16a5e4a0a6a2f258ca0b1e6793b0b9ade58c1a29782f2b99691b358d650bcac6342ae9611955ccb4a7617930eb09690538c6b2b1e2ca574b4aee46af627665c9b0cd1822d41b2354b5161504a691a16a079504bd91a568364d529c36461d3b14d15a3f93209317952cb28bda76c993607d11a4c8a099e54ada17e132b995b024c9958415b24c991612c4c761c2ce5ccae96628d7b0bc8d15cd6f4d4ff03186a8d10c65957365cb685e57304e92f5045cd6564cc709d8b565c15d4ec3a5775e4a485dd975a44caca16ab6ac60f62ce2e6b18589469d8689634bcbb859cc7af21fe276b9ad231e5e49db5e265655ecb7))
(br 89
(k 8 16 0x1531ccd10c897d29a2d4b284c8b731a48ac62766cc7310e2e41724d8ae8b758c52cbca862c22ca58d795ecd503797252c52c9b36497070870b36578c39b358c2ba504af16161d6d0a315e0d558cd10d55757b2fc5ec51c58d7757451d4b07b17b52cb995315358c8b01bd532a41da66a865b465d5d16319754ca3a961febd94667815e296b199e7082d8790d3a9633c9326c33d3507082d89d1062844d4975e4690a9973282534e115d0a15bd350e12a6b48f20e15bcb1a923025bcae8b7aa63025bce12642fc9b3fc66c5a5650b99691327face2e6b196e28261c54c1cd730ff5bc5241cced52ce10b3b265ec2656f4d42deb996e32a2c25a4e10ed5b5634bcc7)
(k 8 15 0x14a0a158cb72da34e13a4d4a996305bcb73b4c3ada9784c9793225ccc38ae9492f2b7864d5326c5957b050ade58cb73fcc70a90cd0ccae62e6c9a6a50d772f22eea68b6aca1361b92f2528871915f43b49b2a42fd5d17d076912b68bca8666aa61da15331ecb92f2a41652fc549da25e5aada2a6aeac62da4d4c70b9a8e69c978abaee63c5dd635ec292b28cb8ff16551cd39361da448569472d43b44494108715a5a89786e57954c21c52a8226cb1b2e5489797d50c193342bca8e4bd7b52ccf)))))))))
(br 152
(br 118
(br 204
(k 7 13 0x4446cc5dcb7b2e1975dcb7b121febdab2179292146ac99e1495bcbd9732f216aaf99619d5e4c70c755d350794f41de57c285890cb19e31ce11531b633c6395aa48b90ad5e42dec4a821c2acb0a0ab6e432c7f82b48920454cab0cb5659d0c12922b4ac98e18e5245584d8c754c334678c75651105a9162ec1fe44982156658ac98ec481c263889122295892e56d)
(k 8 14 0x62c7f814a8fb1263a9a0cb6e46388fa9a3056d0b3a6a16f67431d1116a2de3fcad0c73345c8bb982b6af20b6b3e558444ceada6256f141312638b90cf3fd59054c63ada274a68658b695317731c9b0528b119a2d5b513a778678a99969a8f2bc86d8c713d0cb1533056d26c31c12632d1f26c1964dabe0c726cdb11f3354d03056f32cef2e433c658c70ad03898e58ada162685855258105bcab0cf18948cc70cb1c233c0cf3847931c23e33cc117f1e49b0c719e2acef54c284608bd17607926cc73fd790cb1531963fd6d22431654ccf0e71b63bc6385595333d7f0cf1112ac2eccb9b6b78ff5641968f85e4c4848a82b69632b24d8ef2e58d))
(br 160
(k 8 15 0x18e2b26a85e415663a923c95a1465486a8c18dfb12de8bd0bd15265ad24d42ec6a8d309d32c37a2c44dada35a5298e2d4244b48b795216a7497aba82c4b7aa61791a626cad0d3274c70e716d3fcbb1a70a934cbd0548a15bcbf9b61a63a4b48a92d41592b455b4e2d4cf056ab211a2da26cad13a3c8a995265b1a2ea5e454d8d5341b334cbaace1362a4bd0bd5a409b1a663aea1622b4708b95a5ad0d32de336312c19531feb4b1a18e18eba9730c72eab39791976354d0ff18e3547c86a96a392146c9af21fe548dc9721960cb2a42e4d32d434c16ac193663aea1535e4152bcb123e42f4658db2e58d0c1a5e30662d7515311160d93031cb31cc708cb625695b51f)
(br 188
(br 69
(br 166
(k 5 7 0x638639fe5ec62d570cf1fe55c126af98ec082955f2ae33d5306cd5723ea9831d673fd8d)
(k 8 14 0x3fc5bccf0abaea2ae67c5bd975b4c686b5752da1873fc2b56f0ff304196b7952c6b129181fe8f9811cd18e2a4bd0ff2b57519a33248cba8baab25bc3843549b31c33c568bd3fd9d0e11ce33c5a82b45e9a62d255c2c4ef35417a4d99e09b3545898931d23187332246b78c732c2ecff5b55f08f8c765c19ecbb1a2b26cc674d9b1a69867b121c566438a6cd9d5a55f1c9366674438b7849a3e638ab11f39c28cff0ff1571669199e0cf5bc6655f32d6d54c18e7f848d890ff66cce8ab5bc3fce70674624ff31c65adea98bd85bd9d16f32cb507fb3a1fe4998e33a5d4bd0c73055f16d08d564b38c6aa667a6a0d53a26659d18219b1d13426ab3a2f575065aea33a678ab33457c33c658ef0b934d696b415334d9d1532f665a6a2f66ccc5997302372dd8a985699b33eb787faf6ce8698b91aa304578ef0c133d570a999b5bc55cb9113354cb5b547))
(k 8 13 0xa51262acc705698e608498ab34c136638ef1a66a8699ce1ce36c29a5dcdb2ec19a3682f8cd55cd30668b936c2046099e518ba0558af98e5285595a3c8a98c730418e9a81f53511aa99421025499618d15eab8674559a6b485bd9d1962e4c39460db156668b68fa2262ac9d31ce115f28e15e28c7f8ab18e67af61a55bc54c6583c98e4e8bd0ccaa65682f45a45a4bd54c4eb3a1f25698961460c2b45eabe15748cafb12ba8dc867a2237217a385771523e52331219e08d17aceade2b42ad674d58d06d4408e2604524ab71464c4d4496744d4c195f5d41f2e482e5b95a4cc9aa1621e45c982246635895b4b5))
(k 8 16 0x5d457cb79756745d4afb121835d581175022c8757cc4b3ab485a5896345bc0cb48d895a53d0c1a9226a09ab12e1ba219d312e8bbacc96918126a5bcd392f1850ccb3ac698154c0c162d691d16655f19712357d8922c18ee28b49825d4304638cb62457ca99832922a6dc891b126a8ea3326259304798934c5d85799e1aa5d42b46aa5e25ec4867956659f2b683fcc18c1865b1231263a5e1933fd775b4126c2855d995b45b58917b5d4524c498eaf862cb91fea68614c0a92535530afaea61425ebab7a1aa30aa489ab026259d0ab8568d5524baba260432ecc9814d41237454960c60db90b7aeabb85246659f48c48d576256d1991b91672aec4b029e82eeccada1fe2da91b1254d8d2d587))))
(br 154
(br 137
(br 99
(k 8 17 0x17ab782858115d0e9926c39792f429ca53fc45cab0c3b1214961c2da4c85e899625793fc0c15e42f24cb127faba2da56c26456cbd11ec482ad892bc624acade8b8d222e29ccf05e5893fc1febcb3230e3fc66d796046785e56d45cb10ac9492acc0832cc0af2918418c495d30229ca316d2b64d8574bd564a48418a31111c22845e8a52b64daf22de2f25e9731875245249b2acff0a715919d5e56f1bc15637afe23c1221f4e909b1422d5792b22b62ad4933d770c08b7a9209b3fd7561c61d7f19e12616722c4d85d5870c159c9317729cff11e2da66437eb6b026356f14917a24c4d99ebc8304b999e2645e86795613230e498bc97f2f4ff57553)
(br 103
(k 8 13 0x13614a31a50850850af2604b50af97f67cbb9367f9370ed0bcada604b514ab782d549302564234a52ac4dc1f4284a911a2b416c9b3fc52af62463023323fd5d2f2cf860832d172f2344ab63430459db35ec2ac7c9492d4af0b796a1892d4664c095916a8b85aaf2559a617745c688bb9172ac2e6bb8bb956768be85a9fe1da2ad8b16628e664be8c6aeebc88b91eb68558768ab1ec26e6259d2b22b2b991a156beaba1776646657911ead8478c1060af23455917956c2b2509da2ee284469371f255ade0a7182bc8ab19d2922da60460af211e11abc9565a8ce95931237e2ad811813055d050b122eea49590c6ab2604534e15e4ed54ca3)
(k 8 14 0x57cbd83e8932d4a48538918bcaa65185e4439465597b0408ab21cb5051821c731466356f54c25ca99470a35bcb916f146558de2da08113aceaf213ac084c97210e25c16abc9592745cb1a2debdabe658bd85bd171172accb28e5786e85c85a8498a705f12e1025396aa98b957ccb15d1825ecaf0bc96a2f21aca70b5156bf82e424d676245ed792b228e5595e16a0fa4dcaf2cc29c59abe689ce0e717a478b905d8a70beabaa391e558b38539ce1728b8bca8e0aeb3ea39565787382f45aaf20a767d49302be873972af8675790b531a2ea5785d5792f5230ce97aaf85a8ab51c6041b451af25645e5750871165d42ad79625175bcd3)))
(br 127
(br 109
(k 7 11 0xb6b32604bb05e8b617929c8b9412ed8d0a1182488608ac94222e568548a129c45c558c114e156bc94133c1741a46045d574bd15d2de5b4bc972518ae81f589175173564a145c6042b473093385790932225245cca1504284568a754cc7)
(k 8 14 0xc686896a558a304cb0256c2de2b8588d60f20f25094e2f2528bd89b187284aeb02518358e12b22fa59d6f05e5235bca113614a2f2a4852ae6ad8c188329cab028474ae62389b3060c98a16049b2b213657d4948c2e4748a128c9331c2862f25a9a25cce715f3025fc5240f65fc23567624bb868962504af09315e5a84d85cd7720c9198e558c58bc9475b4574c4af65fc326c0830511292b6aee0a9112b69795cc3b55318116d5e56f0bbb3a11a2b5730ad6042e646982ac946678498c0a461161368b8509dac68509231265a82f2a4a46bd81776756d2de8b84daba5041f4ed28c3a460d790675235e4a10ac97928c30210658af2565232f413691861c6057748c604a15e5490550e626c748748a120c5247d172498aeae663831c5e43eae62e6bda2204c8895ec5b2bc18148d9d5242e63e8268549411745688d6349307d126604b5344bb))
(br 112
(br 192
(k 8 15 0x1795bca316f2ac1165caae438a732c21cb30cb1661a2558659725782bc559a2738a989794625e9b822da32ba29a28d792ac14d10a559525799e19e2cc5fcb936c2b439c4396a19629c2bcb327434428d7930e18754c7396a2de5791e0b557c55c8f2de5c824ca391e1794456f1472bc574cf2acd319d14d19d5741f4478888af2cca6ada56499057c6914d2ba88bca14ab681ec3496f06954c9d1a2294534a1674674349620fa1626656d0b12ee54cb7b3a4caf2059b0eb68b69da2dabca921ad1f45353d14d5b44f4a68ba29a4292f2e4c7)
(k 7 14 0xc68ae82b58d18d444638c9b4a15aceafa11118ec6aa6052b3ac6adebbaf20cb0ad4443b4888ad2cd6d0b51115ec5b58d18e1495b59f02ac9d31c5bc6795b28c34cb517b5b456cb6b3eceaf21c55dc166bb99f09931d11575990ce8cf06795231d6d0beb9216aae8c68d0aba5b5995e51115d2f2a0b1631a199264568c5b1ab68c695d29abc82ba4089d31c5e4c18b31a6b785e4c766c45d9915d2f2a98e767559))
(k 7 10 0xab0c762c5c862ca9b0231a18eceadebc824cc71722a65bcbb95668821d6f0cb3bc32ce7023d7728cdb0bd98157cbc85eade69834cb688f142b795f31c1ce6885c85d9565bcd31822f62ee4dc891795bccf0b90b79565097932c3123483495633a26c558f6504c72bd17))))
(br 158
(br 137
(br 174
(k 7 11 0xb28c98a49815dccf0b29c27f8bb8365773fd891870ff5dc2ee698cb02ccd5142ce99ebf96548c384b69a116d664584d31933025fd6951c152c08678bf9522ee7fb12316b6aa60b535430465ad2053893674d529259824ccb0ed1aa2e47f94e34d890d30d93fcbb0d333d5f)
(k 8 15 0xa98b299e302594ff17d2ca9182fab09a6316b686788f5a5471532d255cb2b1233a55c6645f48f524c686999d5842ec698cb19eb4abe149384c48a914957ca103124d8d323c37ec495e33a6256f48c316d99ce0b298e70863b127f8c0997312a98458b31261b25d8584508e1674332a49612cccb1232c233e48d8934d5f61c172be8384cfafa1a632d5f17b5945f56f69455c6cada021cd3665656f457cb795733ac68bb9650cf065b12b79525ec312c5ada09931c18eb784c9fec48b91ce18e679c216551c5f56f19e69b021a60fac48e10c71a66c8b782d4e717a304a716f31c558a395e2ec2bc558bb12667b16b08c484e81f4a7384568678ff26c5dca90cb1a6afb3a03e9ce5387f98e2ac1ce698ab33c3fcbb0698fa57b1619e2ee708e718e47ad28b8624181624a92925199e1320679467095f284384b332ced))
(br 127
(k 8 15 0x28615250cd928c738af2e410650cdb11628662436d6528c7387395e5e8cf8ab16a15217f48c9b2bc3125859d169594a48b295d1c229c384b50a93b4142bbb12c08c58ab5b424d430c48e12868b8b2a8257946678c496516528428ca70a7604524c08a10a53022ee48d692cac49362ba0a5525870ab604ef030e4db025946cb16b68498918365992d23e8b49d214a50936af98e0aeb52918a09525842a4c08a10b93026c86c8bb96926c2ee4d95d605232ca17748c30e91b5224654abec486d8d908f26d6d0bd3bcbb)
(k 8 15 0x1523bc69b022daae815ec6b1215e292364c723c1cec6a8615d524b317d2ce50c59ad20724e7584172b09b2698c9836493584c70b298e55c578d315f39c6786386d923364b29571ceaeb123122d409339c2b4cf09d2bcd30cb9a663a2e0a7364db5a58b0cb0cb2463661cebe85f59d32d6915716f5a4db45c32ced032d2362457aba18d19d5a5171da0cf2bc658e7575a12921b6a0aee02bc8f3555d2d2b18658ef1a633c5dc6256f31c62431c8f1dec382de4c8bbafac395e0c723c156c499e19e57aba1962de16f264beb3a2bcb498e19636c69972050ade6385499613a1426395e11e2bcb96243646d829ccf15e698cb58517604e1)))
(br 160
(br 127
(k 8 15 0x5a86256f2ee5ccef0e118d5945948b33c5c82eea19a70ef14a5a8a18b56243b56d0ad18d254e133ca305b45b5532949b16d0a1534569de0a128c4d9c2638b98e123e594b685099e1492940f22ba3e9722ac47c9d03e9261265394a29a509c20e11e4352af97730ea980f22b56d47d930a52849b31cdb0b3a3e316136de83e8a96a4ac8635932349305a51f64ca318d58c5357309711e524b98249a72b4538d9059d696f420c53b4e28ca92ca08d3642b51f2d46f48f8c98b530e69cbf92628c9b5b46a4508d92920e669c5a95259435e45874b5228431a2d4b4b5233e509870d125c0ba1b43eb5263b4649abe18e2d26354d0ad0b13445085dcb28b520ccf58c33c5085dccf594a33bcbb)
(k 8 17 0x6c8b79b631c26d590ae98d32cef16f29a574b28ef0658ef634b28b9aba5bd5923e6986c8d30739a636c639731cc8f8bc9591b2b28c691f32d6d06c9ce5bc50c698e75dc6f4ae855adaa38778d305ead26345d56f0ab58565055aca6385bd6d14265a2e1b21b2564559a631c0ab34d5916931a7785658d5b56516a2b2659725780d915e5c9a636c678cb57462ccc9692b256837a56ad2b28ed0d35343662ac585472b236d690a69893163165c8d52c2b49a608f96a16a59ac215e23e699721a62cc499aa2ada517928d6d030ea182d58b14e8f82d58b23cbf92633c559a628c5bc23cd319e6d828d7723e658978c59ce14334c65ab233c5595ec680c6a3e5cc9362dc50b322e23e23c7155f2a633c931791bc55ada0b6a2e29a31ab6abe49b6616d1262dac694a27423ca31562ba18b5856d29a5c8a69426d85296d3b45e45089d1895755931ce1))
(br 164
(br 137
(br 175
(k 7 13 0x11a1a2152bc854aba7f83657919e1aa3127faba4d9760ae8bcad246976284a70d1199574b30bc8c39792ccd51a233ce702745aafa508274ed2cc34424c7313ace8be8738932cc354246be93aceb0e16614e2ecd55742dacc9810acaba2f4b68bb19a6a8a993a2dab78664b50d52ba6655709d5a57d5e4cb05a91e33217647af21665e42d48f39c2f25a99e17d354354cf574d3)
(k 8 14 0x709652d2b782ec5585d95e69826c57b0e5dcc748c364b48b4848d872da6c93616529c61c91936bd8a90344ab14e16d312bc936bb84d8adafa5b42ec538ab5dc1225e96d1262ac70acac398e7f809b156c39feb297739c2fa09b2f27fb121793fd6d31c21c7098932d5305f4688ed5bcbcaca1dac48b78ed1a2ac833a3b56d0ed6256f029ce131d9754c33abdaba17b26c2355d16d2a43fc5ed371a22ba538ae96a3b43b55315315211e709895e43b4ae937189152bc95651833ebeaba698ae8539361365e83857954cc75dccf))
(br 127
(k 8 14 0xbd96917948c5bd4334428457456c50a46778919652eebc98e1426685bd652462466399e15e09915f294ed1892bebc8c08a55dc31252b0e638b10c730e5583024599e2ac14a919812a66397a4d82f261cef2ba5b438447c9926cc70575c331cc097a26e594bf97704dd7b2a65bc8b5e42ee478fa14a17b285813b45399e5180bd28d7929c2ca538b687096529d7931c29c638af97aae9b619d36419a6897934abd8538bd9a23656d0b69a2b4825d7b14e57d5d0afb4617a264638a760c3125b5a508b19d5b4ba9895e42f44c8342cf9591f434a4cb5217b2656d3555d17718933ced48c9b04598e116c38be96d344ae9de2be3b45ed5d1b62da17948cb9af6688768db28c4bc2bac496d57cd92a4bb)
(br 112
(br 174
(k 6 12 0x5a4d557c1aa59aee17d5dcb51770c19c32cd5f1b6638274e72bc32eac9832ac069d9f24c67966c48af15b5dc33ec48ad8c75dcab0afb0235656d775f43bc678af0b31562bc8f35523)
(k 8 15 0x1532be769870639da0ed47cb7aa6c08a98675532be625635e431c142ccaf261d772b230e30eab953179246246ad8b7aa66042d439cbc8cf15668ad2bb836d990b31610b31a2ce98e1892c2674c761d810adaf25a45858134d5f1970559c91776059d199302599a23c2bcab2be8639592fa0c75dc5dced2f219a18e76ac6cc8675a31775e56959423c28d430af19e598595991992ae162b4afa19eb78ab8d954c54cb7946bc8cf9a316950c5982bd232a65dcb7af2558bb83eb3a302664bb8cc9812642acb15e4c71571b2604b497b39216628cd10cd31c31d2f1565386a8678bc9566884789197d5e4559a609b68c31291af26396a19944422c32c9357c32c6aa5e047afa698cb48c3026652331c29cdb06657948cab61c1812aca317917916613211f2652f604a50b32c4136389992d4c73b56d))
(k 8 12 0x3063446986aaf2738558458a726c6999e2f233cdf85f4d15dc2fabc8364bb5dd5d0aeb325f57f48c594ba821d7d1565d4d10a994631ced15f17d0bb15e6aa461aa31ccf0af2ad5d0db19e5a434d5d5e457c55836d5f17748c306ceb42ae85dcdb2a618eb2af20cb2ac638558c748c529a20c767431d750b1584559dab68a9860d232ee2beb2aba10e688438cf33e19e639dab182ac539751e41a404d99e63b3a918539b62ee55aba0a133ced12311a2acd1564cd))))
(br 172
(k 7 11 0x15e668b30ef2ec2f65b4bb3fc5e4cb05587091328ccf1960d12acd30678c5abe7098e1a648c5746899e57b3605e4ad34d7d066afa5d8af0ef4dc17b33c7693634c204e10cd36cc70678c1936234bb17936c5745d8568bb5e4a3181176579febb86986991e13a33a132558953446c95e1162f26999e2c26585097715d60c5e4ff2ece7)
(br 102
(k 7 12 0x1562a6b69871da1a62ac2accb1fe302678558b10c697631a248bb8e131d9d0ff2b454c62ca98b16056d1e5790a96a415e2c57915633c2c41b633c638ff6745ccbf9563c8a929c2b4674db18b2345487f98b1735b4ab0a99a631cb145c1a6588870af152558ff34569)
(k 8 15 0x152af9962ac196af9661965789b8a90a928ccf17b09b5b4af8cb2ec2f26798e16d302181345a962c2b44c8b15f42fe558b6afabc82c59f1475fc45ccf0b357d6134c61c54c25455ac2045967674d28ceb42c5aba0dfb3a764d15f5691611b21b2638638c3ac25a457d5322c674aeafac080e76758763423c1ccb30af926638ab0a98d32cc478cb0ab3442ac3655329d870d12a5810a99522bc638ab5a5a9055afa33c34c235690458a75a49d08f28cb308b1a20cb604992bc23c678cb36462c24d8116d364116268538ca4e815c498ab54ca50a55dc5098ebc9c22ee5945682da569462957903024c9565a45495e6882bab49520cf285790a70bcb0624c9b3642a4264264a95dc22c8d344bb0509c22ca778c19360c094eaf8ef2daa98748ae8d15a46ccaf96d5e57731cff))))))))))))))))))))
(vacT 131))
(vacT 130)))⟩

theorem cube0 : ClosedP 4 [(129, false), (130, true), (131, true), (141, false), (144, false), (156, false), (138, false), (135, true), (152, true), (162, true)] (rootF 4) := cubeAll.1
theorem cube1 : ClosedP 4 [(129, false), (130, true), (131, true), (141, false), (144, false), (156, false), (138, false), (135, true), (152, false), (154, false)] (rootF 4) := cubeAll.2.1
theorem cube2 : ClosedP 4 [(129, false), (130, true), (131, true), (141, false), (144, false), (156, false), (138, false), (135, false)] (rootF 4) := cubeAll.2.2

end OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2

open OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1.H2 := by
  intro c hl hr h0 hc hne hav
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact useF (by decide) cube0 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useF (by decide) cube1 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useF (by decide) cube2 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)

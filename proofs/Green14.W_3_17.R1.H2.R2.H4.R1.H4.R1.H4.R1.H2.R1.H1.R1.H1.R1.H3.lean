import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H2.R1.H1.R1.H1.R1.H3`.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 279 cells and 17 blue terms.
-/

namespace OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3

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
theorem closedS : ClosedP 4 [(129, true), (131, true), (162, false), (142, false), (126, true)] (rootF 4) :=
(pb 1
(pb 2
(up (k 0 0 0x0))
(pb 3
(brp 162
(vacF 162)
(brp 142
(vacF 142)
(brp 126
(up (br 157
(br 174
(br 179
(br 160
(k 8 13 0x7487519e36c4a9991bc5b9690b72fa73861d5f15e61827e739aeca8cdb362bd7d32a61c60ccaac60a1384d737c3843e9951a132ab699233234266d630e12c6be99519510a68d8709cb0e166c58cdafa316bb961095654af33c2cc6f830cad0af1865999216d32439d8716e30c28c68d6930e709ae2d232e095685cf61c362988d19cf6a57d18765462cc7ada2dac499ee296a0df0b7664e10c916e36d950c9195195324af0cf1c235c598df6657706db561a96743259932ae799f62c2bc648e1064b56362664e12b57d17d06d90a3245ab326558759430e42891850b9e192d185084295e21cb70b710a17621461a464a8db65415e6ad83312b08598cf31e16a2bd6b1832dc5858938416e3c83e95e15e63d950bb0af244950951421be558b7385770590b32142bd775b4d5)
(br 175
(k 8 15 0x78b1e678db1860ed09133cf12cc6f8618cf61435661c9f86298259861c9f9726f9ce0970df30c5d98a5dc1be2ed85214c90469660c55f4df035cc126437cab0d89723526c4e10b9604970cd2ecc90db0c933d230608d718ad485b922116669e2b289182cc6f9c210ad4837d8d604a11990668df3858d09196663da35a4362674b31e709517a334b31810d7334a163408b33cb31561665db461d333d8f3c41e2769235dc1725581e48525c6142e5c519a50859976649aa09533c33cc306a8d730c22c7899e27e7390e1c666c384384e3624312c39ae19e38cd563c1c6e78718d725c6784a9c23546b86199ac686356b312679cf189189715a361c06f6ac8d88b38435c2d6c69772fad599e3f835ce11ce9f9660359667385c88d30c39c971562ec2645599e64823d4708f33c30d8712e2ac2ad3f19930a332be98f0cf3125ad870cd4fcb337cb5)
(br 145
(k 9 17 0x15e116558a305ecaf30e58cb51922ca5e8578913142f4952cc32a2cc6295e15a2cc55ccf91e2bc2c2628f1b9ebe96a5ac73d950b32f6cd98633273c73d876fc1665a8be98ad699e768b18cf0c92bc16a679660c52bc5982ccaf2c6254cf3c4d50c10c115edd84a8b558c0af2856335415e6186799f58cc507518a2ec73c58d871cf0af6fd7b33cb30208b68ea1424395e30c186568f097261ca3324e70b495e12a678a11921332b62c63581ad691a331a47b3e618166478bd98730da10b35f4cd84a98562430e59b5a30e5f4cd98958ccf2d414258c4cc73966578598af33cd53842142b4b299e324db0c51aa3122d4254d519b0b33543558911c3c46b48d0d509516678b12e799ec786185995e18f05690eb28c5304cf0578951567886084a97212a61ad2362598a10cc9856a42bd6d03f95e5c8f26a821c264468f2578234af30cc90d50b291a648bd0af11a254508c930c67822c871925b85f5cf0beb9ecc8af0d516e234618cf22cb3334ef)
(k 9 18 0xc50ab2d4142578cd1c22ec678509aecd8f636a6148d04b9de36c112559be0ea578a13542345782d4df1724b8778d5284c30ac96606f1da5996a0de3b49f9421832bc146b299e684ca9921a16d4c4ac619e6f8618778b196add8b28bb14611e4a88b176b18b18ad21cab9872d4cf0d719e21c6282d5cf1cf31420c6a4e36bd632bc3141de58da9116d78ab845ac61461a973cb561c0b573c8b2bccf2cc046b5eb28b5079314af06b9463145685195e679920c39472d4b197203c99e5a96628e614a11651312d42bccf0a319e708204b52e4ad08b15e0792bc9716326458c5c8af284c537d7d0df95e4fc33ec699e31a6f864830c5c9927785998733c70d9f3760d488b6bcaf58c2b41465c8a12d425c5798a2ccdf5f59b05cb0a304614c901e4b32e4708af35413f324971822bcc504fca3324b50b918261433cb516616a648778c9354870ca9c31c325469c769aa10aad95e0870ca96d51dab2bcb519918218d2bc8f186cf85bb0e0d52bc2dc951422cc214ab4fc16a15e6288a21c5991610a27e635850a12d4a36ec1725a8b304096a15e6795a13f2e42b4af142648458b91422cc2b651c792bcc50a116a2ac5c8b3354df5a4e70254c117a30c594cd0d70cd2d4c9177314af04595e11a6186199a77864b1e1c52d4da85588f3146b49533c33c62cb3067559594c497d0b56a4cab7632ab1832a679892d4b28598599592c6679aac68594af19e6485a833cb56b4315891aac785b8e28e297b2cac499e63da361c2d461d890d70b521c649ce19a3141026299e6187058d35474c6a8d7857a36665b55dd690e70bd96a6785798a0bd9ce5799219e324d70ef0af33cc30d719e3123b42bce71ae0de6196a2b2b285982cde1564d50af186648da8d563d8d0e71bf33c33c649de19ec78438cf30da30b3071b5e6ec30ccf2bc6ed9f0af63d7766cf1))))
(br 158
(br 106
(br 80
(k 8 15 0x1f52c6c09992826a43345a8b7352664890c79831832256318f2be37c57ad60db1be44af6c68d4ae21664d8bd98b16b63424c51c60dad3845c4cd68d690df189634305711891713c57b0b317233437c63c6f8c3384384cd68c0aa708cd6356971421eb883c56b61c30465caf5ec6bc2d6d7b46b1861cc7ae2a0b2a1222d4244af1992e2669691b52e4850708af1beb482e463ce15a4878df68c4298d1d13126a4ccabec28c098919d0c16057b0e721e3026a4f15c535)
(br 107
(k 7 13 0x17236c33c579630b543ce718d2c2b48468c78c5a6a5a8c7ad2af82d57130e32ab685a98f60457c4f9822ec578b563c2cc57ab21122545a96e2beb5b1a2d660c182acb0e18722461cc160457a6a30e2d21264fb1e4d9e213e24c24cb30952bc6d8c6ad61c230e43c9118731e224b52dd41)
(k 9 17 0x11a1be878e70af2d4b908d0bb39c30cf11be30e4dcc78df2d49b0ab18213730e5ecaf254156618af26c5044d8892ec136558bb15ec582bc9b13e5a8d616e25c973bc5b98718737c2ece768c37c7387619e2ec832e45a4c092a060b1aaf815e5baf69b8c7a8213ec39c612360c2bd7b2c618127d571bb15e4dcb1b0e26e6f8578e317637d8f26c60cc38b8b9a1375ec37c4db0e2d6c698131eb4830e4896e12226cbb504136578bb3c59d0459be39c25ce30df14138cab0df13531e7196a26e30e7195e1c6176739411e22bc951870af1b69b98f1be4db163e8608f10c15a45a42ed7b30a9b816ebda6ecb85daae306a08618af17638c6fb0e15f17b48c9b9872344dc305570df57cbd8c2b1eb48c09692f62f69b8bdb1e61cf10bb16e16e579875059d16a09708b244b70b71862acc11832bc61c6684896e28e15630c6d8d624cc10e71631ac1ad830e751c3f86f926224b51572ec9b157163182af8e70a096a63d870c11c2b49c60ed1be4685ed3731e61d6908313611ad49ce19e37c114c08593b426c559ce5a972d7831e6f96a30c5d80f2c391a1371e4c396a31e3566fad25c836c9b30437cbd95e09a96aaf8ddb0e71b1647865c352f08f16bd372d20b726e87876937246d7ac63c25a4674d79e21a76bcb6ac635ec194161c33c6bd630d7ac64dcc396a316b48b6a82c78635870ef07896ec3a4630ea0ad611a1825ec33d8719b63cf106798f61cb516d0b961d0f1872f69b8b5a8216d1e4608da9652e4564b598f3856955c37c4b81f4f1156608c69350fa5a860ada0970ab37c7902798255c5958723409e6087907961cb50d89a96bd632e422c37d8707930e5a85aac67085c88910a2d64a863d9d10a6c4cc9b531ab482b99911663c8d16b2d4cd57cb3)))
(br 90
(k 9 16 0xb32bcaf8af8eb10e31e18b2da4fabe2be7596515e708af8af9da5599a2be61c15e2cc8d0f62aced37c2d2c79870b313e26ac38c6ac6af9ae18f07f57cd719a5b82ccaf1350b1b422058709b30e57cb71af2bea39ae37ce70b70de1232be2be509da478c393e2c68787695b2bc48c25c11ec5b0eaf831ac38c3916af93e0e7abe61c8f58c30a509412d2579c230e28eaf8c38a3abeb185986b2bce715706f57c57d35059b0e58c5ba1e15f61d6b0c2abea39ae09307916d1acc5b56af8afa822beb48d78879633b457c930934d4ad96b61c614508d721ea39be618e797b2821411e239d6365c362326e996b58d5f078a36ab987070a462ae31ee7b3615e8782443e982af83b557089214c68d28b34d43c4c6ad62d6ddb0ec580e1634ad1ac126ab97b29c50478aae63cc394138c37cc30c11ce58c6f90e0df57cc39721da3c4cd0c39ce5046c55f2d27091e08d8fe73c6a4e7b0eab8abad658c2ca8797b08b58c39c3c4708e2c3b2e1875ed8f1b12f626ac98b6aae2dae7abe59858d5f0c598d57ce310228e58c5a48130e73863d632ca5a45a5873841a15ecc39712d64686096b30e605350ba788fad7873c66d632a6c79871a121e342b69812d2ab832edfb0e5056b4c428243d8f10f1bc43cb70b731ec38b496555c63d4714130eb588796b4d45b46358518d5acb28b89874d55f35ccf)
(k 8 16 0x3b58743c9199a2e4112d28468c29ce5c8235952b4cf2141b61d45b8559c2077a466791a668878c38f22d21ce3c891284c30bd8b0ac6bd98766c234c7b062be6199a76861b0a0c3384ad0c399e35c234b482d2469da678c31c60bb33ce70cf38461c879aed29720678b7235a51a536c30a34a2bd7b1bc5ed6139cc10c0ac609199e5c862d7b39c26e609422f64dc3bc46a4666b4a50433c18f5eccf13e2dccd16b35c569e2ca92a18715f48cc315f0e10c09ce6b827c739be67b0e0e7246678678bd9ce468a12bcb906f8e12845eccf2b436c30ebd8bd98757ce717b3022be6d8ef17b39d2308d1ce57c678c30b8abe6b9e260a6a0af8c315e37ce7187246679721af18733cf10f157c61d2326e0cf3c41592343aaae739371a957da515f35e0b35645cb461b64dad2608618b938423434a618db43c18736d0f5a434a4dcdb0d19deafa460b361c0b723ce916630e4d9862acf133565)))
(br 109
(br 155
(k 8 14 0x2d22d26158f18f6055b09754c35ec593e18a13e66af608f1426686059d3155f05699a31228c28c91314df0acbc2324594da8cd56cc28e4b16ca83159d564594e15a469cb4b020e162462c9f5f40c919a4f8b4aa62d2c4b922d2d6871b1ebdb0e12a26abe84f8adafa628708b499ac48629952d2c3839d5b2a657d8509aafa3158102b5692fa668b498930e6146157d31443c244cfb0e316af97a2b662caf992b2b320ad334624478509be21e5e93635e192cf94e1426142848f2c25dac615762c32eddb0e5ec27c13ec48b4aa612eb098a614136565693558f0b184fac22fabd9691472f658c4f96526c8f67c31a39d7b13e18ac48d497d5943244d4a1604605530912a6c28334c0b3a6156957cc1)
(k 9 16 0x35cc13541e4c1a7e55cc38c108137d6931409f244d508531456abe30a0f2d195a3c8de21428c9109fad261c9b0618a22c64889fad2d298a18a6aa1e19a30413e4086258f15f30d691632443c98a09f26cd548c2b439cc2834eb4aa6629360ab1f46293e0df27e4d8c11766a8a70ad1aa6199209f1ae26c5e9aa1361366a992a086957b2c660c6bd5704fc9b13e29c62ad22d2619921be67c9f9ce0a309b58da52d218a64a1e2ae1893158f21e17a738c95f42dc5d826cc92142ec9506a9225ea82b08d28d2a1e0ad39d7d1651651762b50f2be5f4c90708708214c3b063e992b2a8218219ad28852843045d8b596d5045046485b8c1284192508d76ad5f3554909fad2306d28b498658c2ae31a0c54fc9b62d692c67397d18f48c5f5414c42b4594bd09b18616e508bb3544fcb2832ac7aa64b8b2b0e30e618d50655875946aa826482d2629be0a30b2936569bec3830662d6926c25c648a361c5ba7e738254b299a354624b28b70c561ca319216e508708cd1222841164fc9b1424b97a10a2fac281cd692fa628c189fad25f437e6b5cf1c11cf715a361d652b41a3595872ed0f05a4d291e58d9f04d87119f58c8f61c2cac38c533c23c508c50973558f48d5b))
(br 116
(br 155
(k 8 19 0x4a8b08b0af61992c24aaeed28b53346f8bd9992c661c19d0eb64caf30e2e57711a2b4428df73c2bdab3325ecc3b2a172bea6a3320c1172af97d6a56517733262c2e4cab0e5946a57d2d43262bcaf96ac09921763b45382ee7696524caf0c91764c85793e1925582bc519925b98a08d1352ca314595593ac5c9922ca2d4cd2f41222dd5f0b097216a2b657b2a5ec2ee57b161476545cb1216a13248b02116584adafa6284589f09f2b6579be13e58c224bd98b18a5942f6d49612c656cc5b263263157d2bc16a57965604c939c36a60461c61cdf0c5b26578d8af65f53515f594c909f0ab5941535dd992c261c29d632d461cb716515b2d4af334e1)
(k 9 15 0x352385a505bb4ab2833abb95e64847ac62245a8ca98a4d88b1466f8bbb0206f30c5785793f0ef5dce7181064b2ae089a87398ad4b0e78869c2e45dcaf37cc08e139d7d0df32a38437c32657b2a2ec850c325430c648bd2d5410b51263346282d4df0c3aca3145a9924d861439d653246294616a33458c54cc9314b704a9c209b39c5b96a15e5e85b8b5324d705788739c64976878708709860d890aca99234a5e8694b505796a6146ac950793142344a982046b5e5785a9beb19cebe8708d298532a648c799a4fc34e34e5c9ce4fcc517d1c21c265465485302648c085a9ae5c835cb532a668648d396e34e4998ab1a1eb08af82b4cd17d15b30e5f4cd324214669c2b28d28709ae33495056cd09922be7699a1ae264714c915f3b4be83b58561d811990d7604c49a5181312af8cc98134a595871a51a52541c4a15f461c5dd0f01bcc32eeebabe15f1c4c9614e12d54904d57706a5a51ab14e6faee32e6156361c30a0df6c58b1ab6a57730633e70cd4b2ebe9ce19a0c197d39c39cb735cb51972ee5f4b198a2fa1ae5a97a8785f45b8cb98662cb517aa0a621a130a392a084498561caf9922f463c5e82f45b9ce352724b89c5324d6873b2ac3839ce29951772a615e4fb26648bb0e132a6b86bb5a2a65ea1e1c21da604c30e71da2e84f99204f8e2d597a2a6356e28b9199302f28d5b4ad6abe34a316192c798930ee282be3c9da61861b5a10a5e864889655412d41024f82d4c357c146788af93e2bec399209f13664a1e1472bc54c2d53f15e60c4582bdbb66c081654af1720512049169469c6eda558d0f0b70b91922442e4b53b42b65cb8a16a32595195565870489662ac4f8b957ce73156d))
(br 172
(k 8 15 0x1e206f39cc11c219d61c668f12fa30e60aca12a35c6a442992c2835cc90c6abe5ecf10e09a739c57d9d0b2b3a78b0e6a80b937cc90af1726a4e70ca972334cf0599925e90a09f8af204488d29231c55a47939c0d673abe0c33345a46ed9539c2ac498912f617a4f8c798728ccf18f26cf107906f8f2c3826d8703c936b495e28c15e6f89f0c39361e4e70a33ac85324c50b49de2d26f8af0c19bec383c8c90796a41e48b06786f9722cc790973255f1363c8af1823466346091221445ad27384286b8b4972c68b30f210a1ae449928782bce70c58f2678ef48c1562bc4d97b1f416e6b83598a26c913c4d55b426a708bd8ed0cf4d4f10c165458c6b8cf1bec2862cc399733cc50315575a418ab68d1ad2c38c2ac65f4e70c399e30a708e748d310324668e115e18a2bcdf1aac5ad20c9665811995f465c3bd8b18b54c30a62d6918a5f55f3042cc172648d527ca981beb298f674e361c65c37d8558d37)
(br 102
(br 155
(k 8 15 0x7f0e123c15b21ced07b3245e8cb85dc7d56c4596e17a5d89f3bc27cbe8a39aa3b42bcab38c3b4204ab2fa15e29cc9064b565f4c393e6f85785793e2d422d2331e061c9f14e71b1e7084a8ad96a2b57d0d515e3ac6f95615e2b63d95e2ec558a75dc5dc3156158c5dd8719d5a4284628b096abe9da33a22c2d5612c65e86048b1691e42d56330e5bb5a2fa14ec782ca4d8bb8f66486493e19227d7d1770f6768bb8a393e6a8a99772acdf16e199095304b711616e4f80f64dab61361ad7715b22caf3bc1be17a578ab13ebb8d8b1e2eeb4981027cb52857d38dbb)
(k 9 18 0x63c31ee28b31ae62cb530e6548b1662f4618c396e2bc2249b0b32ac63c46c5796333c62d8708b18763daf1e515ab496a19e2ac6549f0af18727cc3314f105ab0e19e30cc5062aee16a655990cf0c365d8770c33261cb532ac783bc5993e23cd543c31e598d50d530c13661857aee768678d53841aac7862aee77a461aa332d28b19990bbb263165dda12e2af82bd0f60479457daf6247d444b0e5a85a9770d51e52d47859563d690b498609b30cb51a517731e3c9de0b32d4e148c33c58c6ac5aabe4582d41125a99ec78c798958cc385aaf63786193609f31e3124889b3145eaee1ae2cc4d84d96963c0fac7aee6a9e2d684fdc331e32a1aac78c7ac64fc6558743c27e648e28f2b26c7ad20b3354354c948d830cf16318b5ec2cc5a9c22f677b1e1de63d770b360c65448ccab06648c78bb9de60c2bcc95f432e6bc6bac62c62c6768e163c15ec7b3e19258c58d8f60c31677a7e87ac21422b46bc70cc0b5a0ed6048b2d460cbb868d472be33670d7735460cbdb4a594f1022cd519e16a76859aca5ac649e2c38d78f104a9e2d2965192be86b8cf96b2fab2830ca11ae5aa1ea4833ce10df0619be678d72d430cc5067c9f8af2d41bc61977314ed0bb97b6b41bc24440aee628c79572ee08f6ed872d4cf3c416a7084f98b157314cf0c78c562cef48d310a30b29be62c9b07909b2bc519ae32a5084d85a95e3b45e8cd9aa0de6186b86b96e1772bcc361c2bcb28234af06f254b533cf10628b194226c43b3e0a15dc0f66a8285773242346a8c963c5e8c32bcef0af28c2bcbb015e3e8c533ebb9de5b8628c396e2bc518ad33d230648b71c22f49b1460a1354b295e16d26c5182d4af3545e9ae1652bcbb0579ae2c64a87095a314cf43d5b))
(k 8 14 0xaf26c1369f9ae15e5d837982738304b712e2ec11a2e5a72bc58c24cef16e919aa1aa39cc304b9ae16a23c6a95e1ce619c20e735c2bc46c35caf2c65a9c21ae5f4c50791411851e46bd692bcd5073a4660ac20b505a96343c5a4af30ce116304db2e6b8c139c30a30ecb97d39cc54c40af384c31e20e1504d50d7182186708c39aa73a921ae3148786bb1e10a19221e21e9f9ae5a8324eb3140c532473b561929f9be0c53245ab0eb6857870a822da73870a1ecb8c286fb5673c70d0f5dcc78b48e721e9f96a1be628c794124643d6162c2826b86b9ce15e618c54c41c2cf873a7e37d491230878e135c71835d0f33e7395e1ce6f8504df057aee11ecf9ce19291835ce71be878ceb1ecc86284d4e11ae37c628b68c5325c10e11ae43c6f8c51350c5594c9675870c91be35c16a69d8b1ae7385c8b516e192e08e70e7192c59c23153f56ca3)))))))
(br 178
(br 160
(br 159
(k 8 13 0x749832ce5a8234e92f40b09873062ceb6b5656c972d211e584b39465e9b619d56cb6861d494bc2ccb68b12b6c18c1858b0e1712cc2ccb12956705b85b9364b84b9626d9aa0d8ac256d9331a59c2c6979952ce6456d1a30cbb326c4caace34a674e0ab61991aeadb223825c4c898d5b5870b324c4b8af2d233a4d86f84d99d2bc4bb8233aca8665671d235ca356c346f68cc99f2adeb3366bde51e13522959d1fd1af3d41d6e8b3ad287846dbca28d8d5242b6d8999644694635e10b312ed58559466556d60cc9)
(k 9 20 0x18b56cc1833ec5b32af89baee3461432b49e9cf68d5f1a9292d78d2ada5f59313d078a92d78648cf5f59f1d765414a3d44dd7d14367c18658b4e5ad99362c882d430caf64d970af0e905a9866b8db43c6f86a8c92da97b060c8b465986a8759924bc4bccf50c2e2649373a464437ce956ca4aeeb180d79c2cea5e6b4cfa861912be5886d86db229b9492da3462ee69c3246db5e35ecfa861926446aa6e97ac6c6833accb160af05d9aa33da315a3841b6d19d216a26cd70b708f33c6d8d9b46d7a7a1ae36c7086653d354648648325bd14a30db13a427ae08b5b5e67a923620b53d470a7a27accb2237668c34edcb5a35eb88d7b2221e37c678d1a5ee0adab18cf87059f0cfbd6de8af9ea6559d0e10bd2c46dac60c337ce91c538267ccab161b143cb49aead96761c05d8d761ccf58c3a4b48b49b6afa360cf5f4162e0b0e05e9d2bb98304f4f1704c8b0e19f61c36cbd5a430e9b961635a30de8f22b67896731a286b4ae20ad30c2b4648bd14a6780f25a99e61c6f9662ec2ee6459d19162c2943acc90cf9bb33c6fafaa1857cc94dc2cc738599aa30c33ce11c63165f4ef18b30e6face58861cdf0c31de15a26cdf56c3253760c15b354bb15a19e35ca19921435a46797a2b6c5829c5699211e5a4bd4dc33d6736c36c2ec529aa2b4294b54f59955c0df19e57d876b437c6d82c46d8518b12f59d1d217a15e37ce9705870c1b322f57756c18335c6785e9ad36c6b4c1b32adb1619e2fa57cdb50c6b45eac21b618633cad0ad38418730c67b5a588c396a15e382c397a02957d33cb11c20912b4518e31772fa678d7097384bd0bb8e7afa678c32d59959d39))
(br 111
(br 159
(k 6 10 0x664654cc902c898a102564b905989f1aa24d5f2d41b67395630a61cad8628d724c5fc30ebf94e1875b5832ce15e37ecc99d61cd88b6b4a4d95f56ce73242c46a8db0c197f26c5184db0e3224b95f32569)
(k 9 17 0x18a3243255f4dc57d5b2ee1591aa3253706695a30658ab61992e2668b94f587153306286d68e099156c19d54d37040b82adb0e37a3245c9875c427a565c51f729cd785c89baa6d5b0a19226ccf9621ea4b8589861025184095aad867d5f2eea193d0b126e32433e60cc3a6e62ab2cc8f20ad0bfab240861cafa322be29d3715914e73962628e105898a564d50db33461c9b853ab25c91619569cac8e095b5fc18a8c95b15b4dc56cc961c192bba86578382c3ab635e24c294c30a49266481c233c6194a9e8e92cc33c64a86af8cd8ac8c31b618aadb0e1b6afa321d2136618ad98a1860de3249b2d419a3149b2b632424ccf2b427a678c32b2598384678b3524a743c2d45684696614e3d8ac8499492b6578538f62863149b3241622bc931832cc24cc93540c926ccd0a7314db4dc18a2e45695b30c26e564c394960c3146ed872fead9362b217f30e4dab6578a483c9b633c5fcc529c2fa6bc9b50c5f430d5917f60cb339d6316716706a452902b39632d44d430ce73a42c4db57c1ceb383a53516a36d5b61c56d6915b15b3150f4e42c45f4b498a3546446446cda35b430d3d43c34662a320c568d370d19910cf6a54317d56cb68645354f4b396a21e6fc644afa864dc0cf645a35b4b39921a331687ad619936c169204ca8993146a8314df99519ecc8cc9aa589ce19e1b6628cc986878b8859cc56645ca324583146aa6e39c1914d53d2d410f295915b45c45b58116d664c91714641a55ec5b49e93768dc10c519219143c315372942953d66435ec89370c9322ce97f4d4465711e4564c893d13d33c4f50f05c9aa315190d54dc8b0c31ce0c339c4599eb3837e6ec9b664b3843da370433a1ce325c126d3556d871870e723243c61861992d18c882b59150c2f6d18d7b0e9e8d99df36e72c465bb5b5990e0826d8768d5b0b114e346628b34dc5ecbea861996456d20439c43d5b1875b57158d57))
(br 181
(k 8 12 0x17b075a5e29d992b6614c396d2ceab93f176cc99eab8b18d7aaebe9062ac28656c8b5a4067aceccaae2acb498627e1ae5b4c90418b355cc999e09f35458ccf52455c9e82cd63524ad986c39e22ce2eeb485656961c3bc719691b6bd861caf35eb1866420c71b0e1624f5af33d5746419a67827c316ac8c3ace679662b219eb395b314f1066ace5a4ad9de16127cb18ef3a523066433c665a3382c8aae4fd6d0cf07795eb48d70b71b635d3f56c6156106096336c2c657865d63564d75250f)
(br 97
(k 9 16 0xc89e225e1532b673afeb18b1a46067afeac891ac6bd891a7219158c58cbf9855650f15916730456c5c5673329189e8c5b32878b8b22ab89e832e1366da1ea48a499713d0b565d8557c57c16aaf85b8db43c91a7abfac658457d671674e448cb186657757c57d8156db10ad97f30aaf8b8b2ab483c5812ce1e26781c4356af9169ead22ce0bb59c91b325a5390af8afb3e5fc87a7ab18bf84797f0db126878bb14e2b267ac6a481b6cc86fc714976ad6957d5b09196a19e7389ead243c4fb1633cdb19e30274a4619e7389e8db43c4f55f0ddb4a43cdcb7a10e8c89ead2608d29812fe19157d6d2b6b180db48c9f2d2bf82da5988f18a7899e8d8564ad8d7ace78873c3d462ace67867ab69190f2be5a41deb3a322be6bc36d0f10f644b49190e92d436ce74f59955da3025d7f13e6d82bc67ab611656d7f15b166b39ce0cf56c05997aac8b133d6d3c435c73aa62da2b674836cf559d5f1bb03898a2be33cf519226d5b06e58b57c66457da3382ada7ab494903244d8b696635d7f564a994943c2fe1bf5a4bd98327d590ac8c53c4cf09b54c59d5f46c15f2dc6d95935c67cbfab61a330a6455b0e752439d7f13d4bc13d68d9757ce90614cbab21ced1a7a09b67c578918cf73cbfab634614a668bf9b63245fd590e73a5492dae08878db1e218326d53149324be9236bd63062ab21660e722c3c4a50de678232678f116add8459662465d91e11e4bace13e1e2678db052ae219ecc8dfb8237e58b222fe2bec89d232e68c69439da370443d9956414a4787391619e5d89759d6d0cd0cfb3233ed193523c4d57f56c4643c5c505c9ce664664f10e743d5905d8c143c4b9b60c139c39ccc91a1cec88589e2332302d29910d76f4b54d53d55d87)
(br 90
(k 9 14 0x31426cc88459d2ad98ab187199e10f56c9f96935c2ae7890f29458cab8b6a7e1635fcb38b390f1ceab96933c21e6796ed98164e30b108735c164589c65b89b94a6a8b891b1992e256cc8ac62e2b48c89712fe5846456d4fc5a58532455c56cc50ad99a4f4cf48c58c61417f35d630d9ac6678679ea9e93754c1c632eb6abe1aec2a7e0b3058b6a644cf0cf2ed6726e0cf2c47386559917a748679673345c433d990cf59d915b40d70e3294cf1cecc86b8c09aa37a6946b9c29aa7aab83541165b9ce1362ec499921921ae5b99a1165fc6cdaf33d630e718332438426ce73a53f0e719e27e64acea48739852ce13959cbb93533c4fc878a49ad16e2aeb3b9e376bb89ea6a6b85b9350af1766286b98526a7086b89f96e2bcc916d0c91aec297a7486156933238a4d5911854e58b56d8704fcab9d2648ad8b317629ccd12f31413eaf9672d20fe376ab8b0a7e12ec195b0da9d2af89face649ae1492da294cd35414a8c8aba6e14a13e59cd713f26a2dcd513d5a411e35cd50499aa2f4b358d5f38c14e57c3046b85d8a713664a92b18b195f0e91ae87ab61ae50d390cc9924d4c483a5372c2cf86485d962c88ad8c130ec1861d354f4b3aae2fe2fe61d4918760c1c697991306b68598b707f325670748d29361925896e0b735ca356c615354fce71432fa43cb495b2ce5ec1aeb1b0e2925b45fcc2a7a2b64f456cb75a4286b1b1a13d58d7b30eaf8c3a361873c4b4861cb12becf85b4a511666414a61c9a91e5891b6440913c47ab321e257d354f4246738f159d5733da3)
(k 9 19 0x3146486d9aa1ea1ea7899e2926b86a95e2ae598e33c46d85653f2ae738738d552439da50f162c2cc30549464354628f5644525851630bb39c182b19b633c2ec6a8b9182aba7a1ea2aeb39921c611e55cdb4ddf70789ae17a2466a8b398a7385689b98a18a8c8738879760bb58c5ea326b88c9d61191ac9b1373d4db0d70abace5e86b9aa2c6578ab9ea3145c99e458478e31ae48c6d95f1630d543d3d0579c62be6d8ab99e8c86b86bace33c578bb3242ae6d8e34dc36c324c11aa33d4929410f304db0eb31436cbb0e92bc36c738f11926b81766d91e2ee39cd755c55c5c8ab95a3d46299e1ce31478a720649b6878d18b116e15e4d9ce0af324f14fd5b07391933c33cc119a17f464db0ac9ce36c668cca6e62cc2ad206ed6d6655711b5842feacac619e2d277a863222feb0a7e648304e707853f39c8dada1ce87862c6696336c58ce14dc25eb18f08db5b4c90bf9b62fe6799d4640749596ed6d16d324e71c238c27e19a2ec9f5b423c3249f4dcdb0106dd99148c64ada39c8c99eab84fc5184fc9b39cc90af384608b199e3354961ca7))))))
(br 154
(k 9 17 0x35c608c30589ce65cdb24667b22cc8644db43c36c32e6da466085a873962c385e9876d4ca8c13240b961ce71e25886f864abe6da8637a19d644f10e719e91ab6b880e74c571039d315c5912c4286b89873065fc262b8af65acdb6342b63a448cdb30e30ec8ae2c4836ca90c89235fcb117f2f4354678d72d4346654b560413d6441ce9e96ade85a9bd694768644c1992ca93a10f6f4c089e96a08d674c09da3061929b92365430c6053d0b93ae4f5a30d1afe6d85fd3d1b6ca89bb3ed2982b08bf9910b117ab098106f59d34a65432476864b7ac0ac219230cca8df5ec9d0ed1be1a337c619315ec325951430649bec897f5c599087887af657c57d7110f26e57d7f3b457c3023a52358462d7b30cc10c11996444c4f12be19e91ad618635c7390f15f1e20cf39d7b50c27abdb160df43c33cf119139d311991915ec43d3124619e16614a6b986788c95fc9bb0eac86f86d58750cb08305613060b539ce91432c26db2abe80b757d5b5ac61c8786b8df0d73c45a826d931da654e756d710bf9da2fe57cdf15f3225a8644c58d2b0a6486da1eb5ac29f88793f0df322322302182beaae739232c434662c59a1ec184fd913a41d20e735c4fc789bd33264b225f491ae2ad81cec8ab660cc08cf8c8ab6b5859af661d590878f1187325590c91772f6739d2a4a6602e4c31cece8d761cc98645872fa0df5f55f50c564678db1ae60c2a41ab39cc30579ce6797217f30cbd64435c6447498539c35d832d43566185c8d73840cf37d7719555ce75f433c16673858b566186d9da0e95f4b557c3b457c57cdb1d2618ca99e2bd2358539)
(br 158
(br 171
(br 204
(k 8 14 0x16215276b4a1ae51c58d0f2ceca98733c21eca98634a30c30ce70f121eca9da5a830c6d8d743c186d2a32528d19d50e728e5a8cd9866d42b661cf1059b4656d0f654d505a8df21e67843cc399eca82fe4096a2c46098739c342d291905ed472d5950a53d4c309328e1b337eaf8878dcabec79be1bec3878b2a1b6619aa14a2b45d8b30d53c4166618f10b321e1e26199e1862cd5f0f12be6a96a09b30c608439aa739dab684656d1ea0df5b4d5035d0f5b595282c4819d6fccd9da528c38b10c3b7217f734c391a599aa2da31646b2a1661666a8c116278876a6e0538c3305951bd1826a9ceac8c785996a0932d4589be3045d81ae37c8d2d41666f9aa5043125a9ea6786086ccb561c6f9ce1ea354db15906691a51cb512a0a92b2469ea1422547ab8a618ac8678c30da91a30ccd2d426cd53b569)
(k 9 15 0x182e29a51a5644ca8c6860b2a695c90b532ab08d293721e0679ceca8ed2d443c5eda530c3c47382d5676558760416a30cd1b6a6342e5c50ed2d631ac78c33543b4d18768604ed68d63182d2ad22323d4c09910cf2d6302b682d56d63c2beb698f6442d4d08c3052adac8af6d285a833c618d743d8107696d2d4e70cf3c59518136a7147a82d478b02cab1a061830c7568c76b6a5a98f38a236236768c11811dab18a0b1ed2ad20e718619a654ed2d4a08f55842d42d42d5a55ec65430c6955f2d48c8ca9ceb6819a59c68c2e99e3b5b531e5a85a9631a31b616a76a36d2ad21e221e528708e70ca98639d632d4186654a50a526476839ccf1861c239c8b0e761cb5695817f4a903b443d9b68cc796a3558118163563039cb561d67087b46604635415841631ea618d51a12d5a30878e7604ed0c89bf695875ec2a4336738618a943caf9da3d46aada0b5322b68c88c89e216ab09520a961d67033cf11ceb6af60e758d8118116a3021ae87ac616ab38564e715943c61cf15ec95655d5058c334d55a46941aa87986c092a0b6986465a506a861a1eda887837d0f30da56045ed37282528162a08c35a4162b4a6e7a8608d50644bd92ac096d43c5ed370b5b0278941655c1))
(br 141
(k 8 13 0x3542d61aab199ec386786792a354ed1592d659c2b26a95319ec386aac6618c08604c315e2dd670cf5b43a56317f5ec2ed6730c19e6157f5ac3842943c4d533c5fcdb61d590db07aafe6184a99eb0a463365ec6555330e2daa4866d63067ac6c3ae219e9196a0c10953c4589475ac6146a9da1722fe33cd50f52c45fc7a8f130a1366aa8e618708cf14735cb55a430207194a12acaaf6ac9530b55a4cf1ae16915328e6193e32a5acaf05a5872cccf1632d231eb5827c9961ce31592ce779aa30a162528ac8c309f5ac2c652837b2ac399a0c31815acb493e6a9b68c833c2958f18f18d16b31eb6852ae2678708d730cb50cf31eca848c3c42ccb561ccf0832bcd558d41)
(br 177
(br 106
(k 9 15 0xb939c1411644591e05938ca12dc21c5b823ce3172284e72bc23cb39432ec16a478b933c306cf8578b32142d45a4b358425e5fce726c67c8c93721e1da73b4633e21e4dc919daca82ec5c85d96633ec19ce0e72e41cea19666785a9aec38ca8cf2e22e216e4d8af0af16a6b8528b52cc60cb492adaa821490709265a9661ce4dcaf0524b34dcc79366f87e16a604c284da863326b8b69850b5282c696630acf868c6f96b614da8de85a8a1665950df704311810768df282f28c08c3adaea8bf8c39195b4cfb2a1cb61ccab0acc8b21913327886f98733e332a0baa1bec28b6878a8218f72cc3b32ca87891921e3023c473a86cc98361c35ec3ad21663d45a4a15040b550d9957db55c41be61db50af96a122a098763469cbfb32a48aa0ed4dca0861caf2d46d85c4c28b357cbb09b093234878614931362bca109b9265ac4395f2d4df0c698518d5ad5f0b316ac39ae10630e599af0ed0b55ac3c58757c294b5a821662950f17b33232ab38afb0a9199e35834eaf9c636c6b85c8d70b93b42c56933c39caf9be2d21ce4d8a10d793626e718d72d41429b9be578b495f5ad47057b0e2b2478c394226c23c6f97f46430633daf1692da0a52d57161d411990bdb6ab8868d995b435c2dcac966126508359b65ad8d08c96635c634a16155f18731a19735ecc9ad57c23d850b904699a2d4b330a678a38c397f2ccaf48c794b885b41e4cbab2cc8cbae2584b30a131a68d850b315914a51cdf2e416a5b8c8ab236cd70af1b635c9543cc3)
(br 194
(k 7 11 0x2a42cc739232e4cf0768e73b4b924638ccf0c11866d8d7254c333ced06536c6b83a4c348c186878ed6441be618609b657ca10db4dc30d1929436214ec39ce2845282958715f5ad233846c46189195e61c978c69b1162af96b30ce110f2be0de768b10c33842ce5fced39cdf0b11ae608738d188f384830d71ac57ce36bc30c0c357daf384739661c2589311871b148d6733cb5)
(br 122
(k 7 12 0x478a13842ce6f824cb357c6b451cdf23cb50af8a13c49199a6185b8af98f50430e5fcb496a16a61d5f30cd705b45c541122254b1042ae24c9e22e408f5c4c691ab4b5a56ca9b0e52424c58ada7885888d04c8b13c4264d75c45c4c79955b5410f11ae6b45fcb8b1a16624c52ada141234254b15a55f2d4cf141141284db)
(br 210
(k 8 14 0xdb16d1623345c99e3321dacd8aca5e15f5b4c31190a943c63d230c325eccb02066a1e3a4c31c2a483b4a9292a094a16d0ca99e35c2e43c4e30c31ce6bada2d270b5a408738604ad95f334604d730c1ad50d812fe67830c73b2a32a58857cc32944c4164e93b56d6641427086f9721be598c68ed5b45b4e12cc385693021873c4e308931a5c99e06f936618ed16e186678708ed66c9799a1ce30c1ceb68b698651cb09816b43858f35ca90b5a820815b4709ce08d634a387096d684b58b68c69be5296110f30e2958130c0de7088d141294cf524b50ed2fe5ac654b58b5873a8668cb0af6ac8b088d1616b4528a08c30d71ce30c8d5258d17f2f62f663db118f5aca08bd97f68d6912f12f6d4162678679ce3346d8d751c1da5a9874c433c1a3304db0b916a284ed43c978d095b5fcc360495)
(k 9 14 0x3725046651919948c6643350f24621e1b68cb62b88a4866ae23858d0650ed14737c9b9872841b661a3218691b021692545a440b5a2a4604c6a9217143c61c40b2e8795f0815fca39ce2be5fc5058f3842927094a6b8af8166c19da2fe61c931410b357d6b14a2bea39866f8378cca5e3363d9531d49b15cee85c47522c3a48d08f2943b48130c26c7696e2c448ca48b4abe7099a1722c45b49168c6b868d6938468cb91be5ac5d0cc9412fe332bdad22be504b0b1a5242e4718d70548fa78ae24685fd9929258430e7390f246c08bd8b69522becc8b6b5a1c2a0ad20cd204548f1172b89da035d9957ca0ada0ed14138c6f1ae635713025299e5a86f97118164433d2310f28436d370878c136d1928233233278839d91282b089b861a3223261ce70a10a1334678d71ce8786d8919da1da73b221323b4f1604951591c60f12cc5b82ccf133c48cbb3b43c4e71be142504db0cf2e48506b4b398f60c39d7f58448c6e57f30ecc848cc394133c5b4c36343a46b90f1da38c28e56cc337c16435c95152304e706ba1e1ce548cc895122122549e21ce9199ec0861c5790f25e6186190f37c30cc685b94735ce70c39e264435d0f1af48c2154133d712d595)))))
(k 9 15 0x618a09c2116669862e466861ab2c38c395e1a330cc1254312634b930e28e305bd06f972acae279437c37c51c7d2842243c92a1da608bf95f15f04499a5b54737c57ca38a130ca0bca1821bef2ab2cc9aa18637c2e4e10b13041626185898237d5b059826d5b2e4df06f8c118725559142619aa0953164d8dcab2254b91426a86a90a76830c609872e459d6d1c235cb50579c23466096b0609ce30c234e12d430c33cb51827684d861b621821c22d4a168cb585a859cd39725b46bb56664df3554705a8c31da5c81865c837cb9355c51aec386b9c53843b410ae4861b725aada2da3b59957d850d504a9da0ed30c7083887690e678cc9ae1526f96a3d20b1346d5b0a1a312ad5b5a12acc8508b50df2e4306664df2c5713554701e4cd2541ae1c2d691635a37c1aed68df5b5870c319ab88166768df3346b8d5664b507085aadac3b0aafb6a0ed1ad15b2a4e12d4384b118f3340b568cb591a0d19864a8ea16a769820669522e4ed16a2be36ce10b537c6b81aec29c10b56b45ac9509568d471ad0bd9c24aabe61830c95305ab0cd0988cd234d696a3044c409530ccd8f22be9799a16a508b685a99a548c13b59969428e2f66b55f30c6b84a9aa03c9aa2be58850ab661833cb10d557d4106f98635cb56645ac1beadb1e1525c4d598b1ab63d671ad1ad1ad68cadb56356b8afe0b51beb38adb1e5fd9922c3345fc789862e41723345898637c2c42ecd55046b4b557c1566685a8e11992e26aabe2e435a5043cabe5899e1b635c2e45a9be2be5b84a8b133d5b61cf5))))
(br 182
(br 106
(br 151
(k 6 10 0xc916a0af3b4c39ce1660c3972655592a673a661673826553f5045c4b7634e32d46482eced39c2f4b8a820b343c504c930c5058358c30c10ac29da16a6159516350569)
(br 109
(k 7 11 0xa09632944b91627455cc343c7386189f32458d4135c35d690ed0bb504e305289143c1924e89730c1868792322c244ed2d21921924b8b1a1e5a4df31413e918971233b42fe61d692c62c630ab4992185324ab0a39568c9be2d2a084b85589737c64c488629be61ce70648c537c2b65894161d694fc9b)
(br 172
(k 8 15 0x34ae4b0a5c97f31a31664d5f05cb4a57ced0c915b39d910c90c298d2e519322d18788588ed19d34e5c97f25d87044a3230e644c965438c2be55857a1e77ad62322d67888c8bf9e260cc346c43c43cdf0dca1e6186490f0cf0c90c957cc368c30c878c91e239d870f10f130d950bb0c92cced14721e28e2be589926fb321820df32430cf123252839dc91825c88c8a39ce3c4b15c45acbd55c10a225990c51ad30e5c8d696205798a738ab6646942ac57b32649be1720f2648c381b4e728e588c38b13240ab4fcb91923148537d85068c2c89b1e42ac4b89b1b4b930c5ead231e089166e098b13f35d0f0cb98f64cc6a322ce43c65cef48c6546186ba1e3c2654e761c46430a3cb4a19ac38c2922091b4a614792bc1e4c12e533)
(k 9 16 0x2be16e0d60bd2248f38cb50ada3225c558df95b39c2d452855992af9be2be11e2f459a7ea0858c649be2c661d410a38e76140fae09925045ead22821ce9f9474cc62cb88e718b16323ce32d5830b4a322be5a44fc6f87d2864d96a4cdad0ed18f2b6c394708d96a162b1abe1474cc6645fd4730e9f8b746435c5996343c664618b59be14a2242c4489576645c53f2955f2d455837d3f2c6648b18488cf2d4ca8b59863b4f11891be3bc61a1ec8823c59aae2b6b18ce88f2b6d6a460ad99210f51dad37c6b4b51ad2f42cc6b45e93661ad258c4196a3b428e6ba660ed15720ccf61c23c529862b62fe18f03cb325296667aae918ab04f9230c793ec3aae30e9f9492c6648c0b0e7196a52afe4d986ab8418ab4fc19ecca8e56c27eb597f524b1826cc38b62acdf46415ead84faae58c2947796630d0f0e30b50cca8e559be2b6c3826c593b40592d45e93661ad2dd8b096316930e4fd5b10f15613661aa62322acc3a92c199a10a4cd492dc294b516627e46d872159909990abd8cc8c32e2ab8c38df2820b3186ccb46b18618c292216e3326193a0df2cc5783bd2328257cc32945914112e1be114ab5a41ab6656917b4cd77048caf1232d48f04291627e479561663245dc598853c41125a9331868c823d9948ca53344fcb18ab8df1af6046553f157634b1a320d199558cf166c2bc769ce07716b6353f57c30c51c649be30a76ad20a558c4e8af2666ac9fa824385042bd234cc39c5b94161c30e99b2a1565056b0af9de2469985c5192d2ca9411f40ab57cab8599234ccef2824582bcab16e5a8b59632826784b8e70664c2ad28c9565045a82e4ab324df2c567))))
(br 98
(br 115
(br 151
(k 6 9 0x27e30a32ab4b2a2ecd28c36fc4dad2c393f05f4b95eccaa66ac8d2861ca709b122654bb6d4c1ac60c8a66de93f2c665553)
(br 109
(k 8 12 0x15a28e4da1e21e0de4e5952745fcb492e30eaf85889d23c2a45588f12e1524884583c8c1695690a958c2a4c3845afe35a60cc8ac64d848a7e768ca9870caab25a41223f98713eab93f5fc4fd6329c1991e4b115b55c2c42c4795a461c1d57f17f0795a4812c6538bf99220460d3908164422c368ea3c8c95a4ad1632a6102bf861d5b28eb49522fe37a5ed571834fc4fd911832ae56d872c49b0a91872c42c497040b225392216915b28e3c91e28e5485a5472ae58c9b0be962152b492e1021025484589c9022ae54c9b1e44895a32a0f2408c9274c3054c6522cc389127cdf)
(k 9 14 0x10a57859cbf95e40832ab4957204999160af27c4285a4df26d3f0af06d6e423c5390a27e37c9b61c54cbe8c3afe099b0a6489f902ca93a13e6083b4bd195204910409854e433c1226794e2e55702eb0e9f876826c816b4cc98510ab49da76aae4fc30d690ed58c4e9392c6618b361c579872c62c6ab9862cc8b1391a35a4c38664be99e5c5571694fcb517d2ae27ec3a660431870a95a48b1390810f65c92e274c30459025986fd6927e5ecb19872bcdf59c37e56c2cd5f37c54d330e29ad6fccb98361c4e4b4853aae768ab8abb8a409be33a172aba662666489f96908155c6496a04596637dc561c0a930c4b9be1be579da17d68c2bced58d676447917a5f4caaae5a456d610c954c5f55f15b58c32a324b1b6656c5ba7e27e664c98bf99330eb48df833d7d2b6c38d615b4fcc3a6630e5fc1692b6c5a7e2fac397f1ad9506fb0e1be655570e6ad26557f0dfb0e6553f6ed5909c93351cc38c98d1a8e9f8b4ac22d213661d3f56c4fd5318732ab1b0630e116ca9330b31be5c85a85bac62b25992216630e55c2ae51c7937c8f0af2b6b18b48df0df4e4ab92e2725a437d4717d55c55ca3ac61669185996e45986b39621532ce6f8d29da172af8adb0e1c95fc2744885a916dd9672a62ce2f4b909f08172412326c61b32dd967322caaae30e0df26d952ce2ec61af60df1da5f4810ed2f42f5871f52facc86f97d61461595185185164b54e414e17a4e93f2e456cac95e15e4582dd5b28e55cac95324533045ace2cc2bcbb0af15f23cc314329c4d8164b51662b64585fced2bc2faa39be1950812e55709b51ca71af2fe61b7609b27e769952fe61d8358ce9)))
(k 9 17 0x589364bcdb0ad95e4bc2b26558736c779860973ac5892f19e5a85652f2a6146bb854d2f30ced1c508165465451858b82c185884b946b386184d8cc9864b861aa627c6558736c1952c599564146cd8ad9952c427e4baa612651cad986c29be0b4ace58c58ce916308f55cb499a618d713e2dc1691623c96337c152669da4bccf0c0a5e052b32ac84f9d21866daae13e2d46f8b34fc3b44f8df0b12d5693240cd33c7596a5582c497855d8736cc327e2d419930eb4858a7e649be4babe2be2be3c8b489f22c5790226c48858c3c8de26ca533435ca30af9573bc5796226608114a4f88f55cb19d21571463a457d6330c186274ef1675fc9f89f4cc2c47496a0af564519ae6485c49f87f16923c30c810812bccd3b413e3b5692ae58c20430e408855a4245632d42d25a9870b5122b1b5a30ebd8458ab93e2ae15727c8124458ca504590232a488c31575acb16444e451d6928c1864f855d875ec61c30ced4e42f4ca9875a5590ed30e15e61cb519515b61d63058966ab85f4c31620af1e4519da9cace679e204094a2441222c9710c32a411e52902768294c30913b4b199e668519ae19e01e5533b59128c09b58ccd04d99a51c7930c56cc937c3bc54c58cc31926f8619aec1828c1a4a99366f81e4649be136a99262ac4f84f97a2dce902b5bf55c55cc88c89632f66f84d9b55a5530cc99155cc0ad609b0652945f4655692a458c9137d890ca8bfaa6b18a388b2beb483c8d192613a5d99709f6ec37ecab22ab9866d85a4db0db58d2f43c1025793317f2be3bc5985a4ad986579da1025d85796e0a3ad258c30d570a318616622d573b4cd08b31255c116ab8af14661ace1392c6ad8478b555cb1023c488af0bd28cc316922cf1564cf15711b27c779d204e91e16e1bc2c48f25c18b25d5f2ae4f84b9472d22feaf96343cc30bfb0e5a409d30e37afe33c4faae0fea386ed5758ca736d23))
(br 122
(k 8 13 0x6f835d912c66689cace19e9796a1661926fcacaae4e4c30e117a3346fcd69621ae59d9104b89f35c61c59d5f2fe19a7798616aca89f8b329cc95a414a9c857cc392e0db57d8725d692f461c6b5692d42f4c909796730c61cc94cc05a55b2be6d92e5e82d4c38a33ac2d4d709714e6d9693253f06796a4bc37cb38c92c46dac6a08162478589362b4cd0ab9593acb38b504fafe2d4b493f35c59d4109b0b51466b98658cc904888f2f45a4b51625ec2c55716705a91e28211630ca091eb3847b2258ac6679e20bfab259c564b391e1991e4cd30c15b335691870c35a5591871414e56702c567505630b1061ace5a88b55ccf0a71c163cd79692c657d8732a4798b2822c630d6736d23)
(br 90
(br 151
(k 7 10 0x1363a42c6648176b49661925cabe758b48b1a8257ce10b4853b6aa1ac6266a98b18d7ad257d4132418b4cd53292306b1986738b482ad3f2d22c660abe718b387695f05eb6a615875a41167382cc8b0e11c652abe1892e26b5b532a6854158ccf)
(br 116
(k 8 14 0x38b020a530c214c966419a248449922c415f35dab0739aebf8a0aa62a657cc31c41c442889184bd05fd3f1ac518a186489f6ec1ace75fd5715f146322bbab6cc8bf86f8d097d5fcb1b3217f6655f30c56c46c5fcc32f5ad0b1abe2be9f8e4ac22c64fd5b1bb0c32e557098aae46c6ecc31a357d7f5c5a50bbb26664c0887b0e18743d632be30e9f860d3f06ba82c38e72fe2fa618b193f57da552431e5fd931a552426ca99b96042f58723630e5245fda52be9f8619ad4e5c5059c911623b5991530af5c4c382249d182ab86657158cc907d09f1be28eb19532b60df24567664c3171186d6b2a0bd0d758ce10bd2c66055f1932be648c098648c1623b4510a311e1ae4888b1642c64e93927e2e8a993f2fe4e4711612fe4fcb397b0c34e4585331e44fc8539d85)
(br 179
(k 9 17 0x17d28221ca395f2d22ccdf172beac69c9692f6146c38488a555c504ed272282b1873aae3c8ab8b922ca917d2c6b88a0a926780cf2a45d39c618af85996339cd1ac64e4ab98733c810872dc33ca51392d22c62cce7051952a09c26b855c5698613f2cc61abe37ccd14130e30eab861953282b18b19995a4c90a095f186598e10488a32cc449ce19e54cb48a338cbd061ccf282b18df2c461c30e48d5727e54856cdf0d719e788c39ce2c6186ab8e75f491b323325ecc38be987246abb9235a14735ac48768c950cabb7235a2aef08334ad665bf0a9725696541922be5a45998619257cb937c0b957cc30c3504e1054ad22d261caf8b4aa6504ed1573c461cdf0a09669c99e1410c35a430d5f37c152b499e2f4282b48b4abe709ae15f1ec2d267a8254ce30df1ad1522f53915f30e9f8bf8c397110e304cf55c27e35661c792a422c9f842b5a35ac38c920421cbd5a4e77142467085a4c337c4e4654adad261cb19ce2322c673aa60df5a4c391b57d85)
(k 9 14 0xdf1861c21644182bce322455c63c529c64799e039cbba666b98f0c49ce30c37d3961c62d690d70c5995324e74fd5b16930e63d4311b1be43c32632ac59929faa651813f2a49b32430ce11c6073aa64fc54cdf09f9be4e4c0ab6c593115b27e39c56c9fad213366c73a8e3361c28789999539d532926b946c18a9ac254c33c8b186b18afa7e2a6186a3ad22a661c8d95f0ed16e9fb162fe1c29f9662d2152b19ae31e1beaf8af89f61d430c7ab657c6b458ac618618622ccf0ed46c5c85c91b0790f146c4599e54dc555c11eaf8b30ab93e54cc94fc2c65e9870c33b438aadb5ab483c55727e5a59564456c33d5718738c55ceb08b0c318f23d5705999e30d1b05991648830d87294cf58c2feb18adb0e5793f3c42bcab8678ab89b30cadb0e4fc0a537daf166b18a98cf35d0f02cc6199e385572b69183b5991472ae4596315e1da9f8c309f9632a45f59937c36a30d5761c22c56caf2c60a93253f655696ec1634c43ac6b8c36bd470df13638cc58d754c2fe4fcf152458d5b60ccd))))
(br 82
(k 9 18 0x3599e6d9190599e219e36d190cf48d6b02bceb325331be10f3b499855d333246b83a4c91626f8f6232232ab92321e0c929c678708cf1b6ab94961c33c13f564c91a343dbf57c1de648e10f135d3318b0b943cdf27c6749c8c892321e3221bedd992ab855cc3b22af9835dc48c48c87ac60f158c6d84d9d208f3350f5243a55f0df06fc773c4e901e267b765986ed7f26c33c8f04f9e257c2cc7899e19e47b22668bf8bfabe6daae2f61be43d3917b51c16678b7e6789719248c3050f3822465caae1721e24e4cf57d5930c19e57d0f2920c3325634bc57c32461c3253f56dc10db3821929798358c37c58cdb0bb0c19de648af96330ce96ac2ec25cbd13f1ae648c328c30e31ec8ac64bccf50430c6781269f9be2be619333241de6482e55930c678748e135c4fc54c97ac66da1e1c23b458cc319291b0a2be2722eea49d221e3c4648879b62c443c2cc3c47919274986ab8af864a1ea987489fabe31aa9a8219227e6686f848ccd624618d5a8224658ac60c33c4464618619925f421e678c961c1864f8cf3c430d23335570df1561be6494154c61c28c4d8cf19a2dc58cc343c504ab15310f58cc915748cdb6ec50461c5791b52417aa09191e29f854daf10f50451d9b14161c91ac6c184fd5f0c954c30c87ac69782c661c25d5730c30d5f0cf1632ae19ac6986cd97707d15730cb13c458c33c59aae2c6324c348c13933c31267a4619e618c91beb193327ea0aceda8d28c595961c2ce6db32186b18204cd05486bae2999921711527699e09f4cc13e6684f9d2ab96306796320591272619e20a30df3a4c90c91be668ab85c8c95643356330c644d70a31631be35ccd25e67854ced18213e6483249b30cdb43c1867482a5631911b659d3f325411410c31927782e259c55d91334c33b411e13eab8ab19258cc33a4624324b1986504db48d95)
(k 7 14 0x1231e23321122cceb1d2cc9331c95c4e70c8ae2a08b888cb326f862d592ceb48598b12ce549921d21362a4b48ad3245882c519169136648b4a46669b6171324b91230af1995a4ad2823c40895acf12c41e225e579da504a906f95a15a579921921beb497267876864428e2b4a95a4ed2d65e829ce10af2f45a4b3876b22568919621ce5c99e1ce2e4df15f0ad2a4564738e915a26c0c2e49872e533064c9b37cb3ac61da15ab38b35a4c961485))))))
(br 194
(br 164
(k 7 14 0x3256b43c5c41926dad68c83d45299211a6a836c74ad66089796aaf8769863050f0e757c305370d79828c8354a13240c93855f0529923050f3a43549bb060618618e135d5f18132438429cdf0b714a6ba1e7496a1aa193324bfabe19230c5acc143c9b86aa32acac61ae2b26a8618b58c3354db16a0a136c6b8508619d2af9928d815b294e90a5564c92321927380a52dd0f3a439c64ab26b85651935533)
(br 172
(k 9 17 0x9b1ae25c8d0df21409b3b4851866286284b8d510a6f962b489b11a1be42825c853142e44d92a1872544d986332095664c332a1bec3962b4833e2bcc537c136bf986b193339c1991992c4325875a4c09860e961d63266918f2864a665ac26c5c9be12e6ba1e2fe18146cb1a46246d286a8bfa46604c903cb7a1ce67cc7ac6be89f89f99764c4cda531a604bd8618619aeb1a1e16b46d5f58412e2757f0e133c74825cc336c67c9f8b1afe2c631abfb0e18a998c19630ed5fc29c29c790c5214df0a7382c3ad273858ce7058cc319ec39c216930cdb0a537d0f4c4186768429be6544fc7688d9861566fabe0955a4186b18b1b1a0b13153961c57cb199105790a34e5c98d5a4ed0d516612e2cc4e422d6330c4898a6f82c5990cf9811c1664c564430cce859a726ed874cce7061b3e186af86195e0e130cb199e16130cb4b2a0ca8b93142bd870af30ce70ef355330d55ad2359c06fcc58c91cecc962628b91bd354df0c918a18a355871827683b429cdf0ed1be7398a1b65fc314df4c41be98966b1a6e27e1820c94cdc961c3044ccd5172c686f5670c346cc3b021864cd7b09506fb0e5c861982b4836cc90cf09f36c618eb1872f630e4fcc09635fce7314a70a70b19aa478244c30912a61635fcc336c37ccf0b19be6a8649d627e58c58cb4afe7398a0c530e738778c33542d6489b612218a619be1333546f8b138c266738b19862c66f8d69c65cace059d333bcd50b937c738cf06face57cc32cddb06f86f9863056313f2d6d28b1b1a18299859cb19bebd86f8b90b3354314c3182b4b0630230c236b5ad21b69f9630589b612e618c919e3541acd7059ad2186b19cec38488e318109b186609aa35d332f519)
(br 176
(k 9 16 0x6045ac63d9504a972654b50ed1af655675a45f431435d7f56d9f36cd7182c18caacea38b3aa6b4861b262cec6836c588b55a5812f61921af54d8304fafe302bbb2235e3a443d5b67c54d674cdbd08799530c2d4df18317d37c1d2ad8a3b0659cb50b5306ca9ce2ce2cea98c7876b3e192b387696719430cdb76c18f54cdb061b2a3b5676bc19f51cc30db3b4b396b2f416a37cd70cabee63cc50ed54cc58ca8ed59d835a4bd851887aee51c3a57f3060e71aa37d0f2facf873ace99b561b637c36cd70c563c2c4618769b606d9864d8e337daf10f3a41ce37d0f030cdb43c3a4df6b432a3b46190f6bc2c4748d737c43d8f60d470ed0db22c1aa4596a0459ce1166f96236c7687697a628e967c30c192618cf9ced888c9230b539c67cc3654464df59c1865e861b0616276cdf0db35c5fccf9230df0d709b37cb543ce956d6316b1da1b6384749861d25a4c90ed54c58c59ca9ad25aa3633617a518a716236c28e6f8e10e11d21beb38b39ae5aabe12218aca8b396b16a2ce6f8db35436cbd0215b1654c94644cc2d4e91da1223b4db16b3850f0b12662d218a2cd33195325670c937c12a28cb93b418a769b60c898abf82c59f58ca702d4c91da37cb91633224895f0df384e939d3f)
(k 9 16 0x362cc97b5f44fd531230c31a31a35f4c89ce61c91ae2b195f2b6061c9b3b436c38cdf2e464b8a6fb7e6286d8df61c2dc25cdb63dab1830bd3b464b323041b6769160c138c6f96a9baa61da0c90cf1727696a30633cd59861ce30c146648f533c71b0ea9861cc913f57cdf59c1da61c61c26ced1af37d370ed19eb386f9af30d5358c37c2c4b91a360418a739950d19c218a09b254c339c6bb0612a2a40df1a49b31430cbd09b30443cb59950a737cb136c39c6f8708e309535d832d5310df0348c91aa6f8ca8d53b4db16a09b39c3546d85cb066f86f8db22c664b18db29cb14dc376738e30cf8af12ed886accfb62e985797f0e767c2c4ef6ec33eddb7e618678b5163172738c90410cf4c48519b0b530ce13b44e4324cd8628d994273b766facea38314df1c13b42d4d718730c3846b82e4df0df3142d4739ae5185fd9915e58cc360c62c51caf98615f0e12fe57d2330cbd0c36544fc61861b2ac185e82467097a3d4c361c2d461ad61aa664c78629996443544fcb960c654c09926f9620c1604ca8e11ea0f530c30ce16646645690a0c937c76b0618615f30c3d4df1c2cc9620e73b42be25c8f17f1bcc32f4db1811723d42c4e10cab561de16a708af9b658857cbd61cc31a73b461c30c2c4619728c8e70429c22e4c937d6756d69))))
(br 122
(k 9 16 0x1a357c25446b32ad8a728216757cb50ac8c395f56c56d6730c5fca396129c61d4119c35c6f9c10df6b456cb0864ace6185a9592b6c38ac8af97f1be0af99261b9aadb3212a2d5411e40d6afe2c4c7a8e05ab46a3acede8d39b733263d5b1613164dc67d430cf13736c48d7f56c2d4e0aced58ad967286c39160cf58459cc78b085a96750ccf0cf0cf30d5b5a42ce56d870f112361c64986ac82f4a109d4bc17a50b1e048c9559c5285a8bb36a4583b976b395b2c4f133c33c09548ccf59c2f4db38433cc90cf1b66ba8200de50ace6185c56733d410629b69b9beb185a459ca4abe564e10ac95f30c649b6030cc95a57f35d1b0c306face38541012e6facecc98756c59d59066a46325614cc306ad8db1994dc61c6f94356466c2d5690cf2d261ace16a16a6fac20102c8ab66f96232427c478ad986186568c902ed692c24797a6d820d432c21766d99e0589e2058b6ac396a678664b30b096a06f2844b962619be0e796a61ccf0b512ec79ae0bb63c6f8cf36d6750557)
(br 98
(k 9 16 0x2ce61ce721eb1819e2a58137c604b50b5695a318106db46d29dab18b8ad62d63b57b0deae23b5571832ce56c30cad99a2ceaba6619133e63c48d6705aaceb8ac633e59d330e70a95c5576556106f833d43665cd0cf0cf2be6186486795b39cc19be2b66a4b0b4ab186f491ace23212f60467d9939c30cf158c50c39d575ed950d39a556c919950b116730c37ab39ce26e4faae2aebdb0e0cf2be5fcc30af986c38789da8d8ab82e4e709d1326482bcc39ce3bccc98635c15e738cc9866face06face73a621ce61d5b4cd590ed30e3ca1cd465bd1b66d9be738db67da32d69885c4cc9be61d575fcc58bbabe25ccf87396a31e2c6da9da14625c459bed195730eb38c59ad3321ce14736cb10c395f33c4f8af9b666b460df1ce5a868c39caf0b561db53b56750c1bee68605a32d46042e45e8c0b5ada9da19ab5ac21672e47345a8ed334346e98e6b7a2d58156c199306332e69ce39a6481e4e761cdf0bf845aced19870d1b0e30e68dcd56cc305c92a76ab23465c459c50ccf1ae3bc73ace3d8a7306a3860d8b09567418660c8159d5916755c16eb398f5845c4b398f56c09530c2c461b76b395b665955a40e939d772d21da1ce31e37db5035d9968c998df6a547133332ab8d49b561d670e70e76a43461cef4b6ab382bea1baac8874b2a5fd630cc9be1cec38d18df04c9862745c8af39c30d8759d5905cbd20e767cac9836547346f4acb461725a8b198f655d558539)
(br 90
(k 9 16 0x2b62c25c8cd1414c44ccb58b0a8216158caba862c64cd5b0a0ac29c93113128656d697944cc7956b524266b38d48e155c6642824ab52286afa723460df664b5bca73460d5b5a40e1182b38438579666497f2e2186b58b39ae99a92e28255410cfad21e55a56751c2e2d499126eab84aab618f2a433439cd719e28239d67254b8ac2ca811666b464e4b883344c57f5a5470a0b1e322b8aae1c233c3626a42c4af4e4c0a8e186ab88d8d888d88b68d4718d55c5c59505892f50d8715715e6fad231e73c30c67962a0ace2e21eb6c43225498938c7094a384d70e1255b1754384c78d59862ae2a47554133c5ca7215e22c5dddd31255c35c678df50569073db12d2a0ae2b39372fe0a93462ce5ead275433c2ec6b8bd0cf15217a5285e9c2eaace16225459cc8baa2f58f50414137c979920a0952b38b125e67868c7916217a74867a5e73ae219a1625a4a099ed6a86b1858cb919a08d8b3ac663cd69c2678d69ae2d20f2d699a4a83c8810792c62045055738439cab972605d51571330cd08b59d696ac334335ad30615735c66ace60439cb958c33c6b99546ca9066baab88b185791b09558ccd04a8cd16258d692ae2a4e10708e2c097ab084bd6b19a46caf81ce578df4cd67525b5)
(k 9 15 0x4ba62d195b1432b6b5826eb19992866686acd199a58d313b42f6a18b1a6256c5a470873972382669da16356cc30adb0e665335646c4ea8999b11b9302564709dad6ac2172565391332b657c30d6b5242ae1b6b19490c797a30d5b38438406f2a4e12c4cf50431e3a5612622d21de19e36d2330c664b19ceb38b391b16158d43030cb3b32b496356c1ceb38b39995a5571614e4186608d70c11866786b8c30ab9ce304cf2e42c65ec30c91ace60833d632e5d50789da1d26192f3342b6b18b38b3a324dcadb0215761dc97043042bccf1ae15b304c319accab20c33a54165459cc38b3aee0c35ad1b18757c2d6a495f5c4ab830d5f0ceb0eac816b0f26199a32549095187675594cc30ea1aae07692aac84aab6b1b4a073d8167419a768db1192c62ac879864a8b1a5eacb2a19256c2b44a8979761766786b8e32bc384718d72a4324df59c9b8362c8b1e19e2eda302f4c96c4eaacea1b6a19e1952555b695630b88e90b89526da8618f6955b0b10a932a1922b4b16f56706798356ca19952ceccaaea08a08ab9637545045c8b12a455c33d6350cac95f4e4a5))))))))))
(br 152
(br 109
(br 160
(k 9 20 0x26c972f55317e09117a1c254b1a31e6c57d332b182fd6359c30659cbca9aab80d593d2fce9246b1957294588b795d18d2ba5a4bcaae2fa294254b117d0b7294a914d27a5f4b4942b19c2d2825c5f85196e3c86388712328e618a52b40529524d85090f21c61aae32e25ed18d1a1e15234d3f58c21c36a32ac6b88438528c758c28eb198f35c21cc359c2555d0a91161572ecbf28e55cb3952de823c55cbf2a52314725c346918c31364a83764d8d71d6cc98f0a9136254664d68956bd6316d12aa391232d6913706f0bf4dc4dd0f31e186254152c898b26c174a54bd6306389d58d6708f0cb91634cc1936a3b5609f936a3891895574a305190e2945499e5e85a4bd2c410e6ac6114613d55c91891ace2aca90d58a332c60cc719ea48518b18cb17ad595716315743c5599e36a14231cc78fab3b322d658c9e8a32d212e1364e8b38879ab274698c218d0de4b89b5a4574a32f45a45a4d32c42b4518a933c51c4bca3a1e15728e698a9146b79862ce32e5cc2852f58c574b194363c58d831635ac5bcc78cf55cc725407f6ac26c2c64db564e8b39ab25c2ac1bc4d9a32462acb39522ae4bad25e84b90f09d2de9185cd631ab43c4ba5e618cf194e15d42aeae9730c359cb786196229446ccc93f16f2ae59c950970c32855d0618a1575690c31525a42554d052b322b418e2549714254aae575753859506d1990490c25f5492b4045664ad22458ca68638ad5a4142b1afa4a8638cc8df58c9f94a0c30d32dd632ae4e830650c33d232e2ab9475d417e1422fcb894a12a274204796b57529a14a2744a8274978952fc19131d2f2842fcb98bb4dca1b3212ab4afab18b18cb4fcb10d31b158c27e3ac69ad217e0c798e31e5dad23f23094217e27ea396f34c34ccf58c3325c45c451d8922c66d6704b88b17647b1eb484599eabaea12e22c4dc2852f171142a384e9b10bb5a52358d7d2f4f5)
(br 145
(k 9 16 0x62969142ab862a8e17f32a2fe182645955d45bc5fccab2eb8aae0bb55c5cc6e41ead19755f418a50b2ab3ade2ae17555d6f5fd4d02958518ab7ac6050aaeca8caad20d3182ca87aad2b7aa618509b5d45d57343c26d6f1750c5614b7ad213e29a59d0f10f18a08b43d8508b27d6968c34c508c52ea55c2b46296f5a59551cc314d062a9a4f56f062ada528cd0a52f4d28a112a0796c4c52fea68528a14f42da4d98551d630c50cd2a6cc86297a2da314255a532aa68b6995604b884e9711829aaae32a08b2f5850a38c126cc5060a8eb18ccaaeb49da1db2d29b8c1833d575ecbf8cf98f5cc2856f11b0a955cb7acea696305b4b898a664c6aae6046456f05bd913726298558c2cec28c2b1e5bd6954cbf9832da62aaede9b134a04d8a55b4c11a6cf8b4b2613655d9918560469434d695ec336cfade16930d750c2816e61ad262a1e17566d6f0a914a67ac6a3af231e62c63d850a14f430d7f0d298a2fe9a85d46098667cbc89a86ed3530c4dafe50aae18328418abe85f56f30d4d59c29a0c166d755bcb1867ce72c6bf8cf97b27c27cbd84db36aba6e15731e30ab7ad235637e55cbf31e1fc724725955bca154d5d)
(br 135
(k 9 16 0x5e458d592d22e6a68b197919b654c1aae19963cd38baaf613ec58cdac6ae858c336b498a4585d45d58558c4f8ba90e08722d695ac32c6284d80d2b493662af609b5d4cd1751570795d4730c55a45a4699365acb10b10b10bc858b0a5b56926cc50cb09b624284b12956337c13ec28a52ea0f2588bea6a1ab1a34f5a71752f4b98b794629a30425460aeaca8ca84aaeab49420792941e5350bd0bd2ae9a86094a509960d89a32f25b5a51b114ac2ac669c5e93d356b19932b22f234e6c4bcac6b4aea0cbb4abd82f57b68cc9aae30a4f4615632eab793630a5b41a4b6ad20b758c45afa0ce0f2478a316e1735a45a57525cb11632ea1755ec2f41e57b6145d56d5a49b314c351c0bcace5bcc309b2e617530d795a5470b4986b585ac356b5986baa920c29755e4614b6b4608b614d19755ad471a34f56302f64eb562f26545bda35d409b2944ab4635662ac661a9a978ba8b132a4d40d7614baad62d25cd5709aad626d9b16b62c182bc8bcb0ab18bc9752da628ab8b5982314b9b2a458ac9792640ad16e509c218512a4d4a12f426cc504f9831bccd5753f)
(br 155
(k 8 15 0x31c6984f98a51d690b10e1284284a698a332b4aae0a509517ab48ad1e4458c127e5ecb1aa6c285e8b99822c65fd852d2ac8b996f53419a304c1a8e62ca185f8628bf565635f4ed0cb8bf18b5bc66d7b55c5ec51c32e628458ad1bf2858b54d8517b5d56906696209b1a6be8d38c2a8eba8ba942628c71592fa5fac66f8528cfb065fcba97304db062eabd86fc9b54d691695bc28434ac485396951cc1aea1ab30aea98a0d18cfa86b498a2957d58c3145ec2c58b2d260c62cc19ce32ac4aeaabaf21ce1ab69c5bd9b5fc2fecdaae1cf39c67c1766359f63c9f1350e131ac58668c51822ec4b8bf3ad9b5cc1d66941bebaafacd838466cc799aba8c127d7b17f1a72febeac617331650858d793166297b0c5a6abf87158b5a418a5ec38a62b16b4b2a2d22b45e8628e12858554d5d)
(k 9 13 0x31e22c54d5705889754cc30768bc83b56308b5e458cc3614c50c5655534bc6541be348793141bc29c1d4df2c4a10f52b42f225cae9422c4bd06f8bcaea2f2b68abb2a6285e55317929cbd2a43144a8ae89322c769829f85ad5716f54c1352657919529d3f0654911c29faba2c6a38c316f16b3360c55e46f868c509be6185699e0bc9366f8a712a33cb151d635f41535bcc304d94e0951c4c30cd03494216d26c81314df0186458458cbaea4d9be0f26798a58a8e19e29c6f95316f0a39366f962a186686695a0d2608136bc9165e826cdf1166283494e32a5acbc9629fad269817a1766285e952a6ac6045af21525a5633145b59554c152a6aea30a5d4305691752f411630d850c360cd195707686ed7d37c0df5a57d5e49b023cdf5f437c22d6926da358cc509f2ae25eb1ae6a384d59118a18ab18b18629beba829cba89f0b79365d4df3144aad2a185d44d4ed32a1855a55d3045d45d5732f428426cdf9beb68c796d5e429c6f96d16d26d950ed022c9b2c4df61417ad389f142aead2628ae9d3037c37ca126cae98ab4b4a0b696932a136ba9be0b15b4caaf2628328c52f5914fce7)))))
(br 115
(br 117
(k 9 17 0x4c97228e2d53f2fe58cababa5f45f54d0a116e5c4b684d8c18c189b69d3f5744cc5bd53534534aeaae5f80b717ab496d54cbf16d15754cb1a9ac8830624d571332aea694319551c6f15718f18317eaba7e50ca3936ba817160cb508b16e5b5535a4a68c297d05e9a55345a4c8b0a15e1024dada7686456d2fabc8b88a3ada0bac29752d5634bc5b45d41832d44dc930a964575655570df18355d470cc9715d45f5430b715e22c60ca716337d475a437c9998532a30a16ebc8df5a5531732ae5bc55d750a9b0eb1a9a588bc8c393f09f97254d911871beb4ada1634dc5fd9117f4fc4ccccae627ec383263c9da37d6961426eb185e56351c58d4330e286332b9a6626e51c6f4cca665a56f5f417e102beb325889110a2de4aa663229f8204c990a30a4aad2ca8ca87305fda71e4b49be162bc85f4b90b1655335d42a660cb797317d58c54d3369d5d564c505bc5897360d47061cc894716f68caca5e6286f92f27a504a496ab18bf8df55c2da0c5b0a97ad2534ae98aa9860c61d530af51c56434ec2a9a54d6f3153330c2ba2deac85a5732fe14e2856f51c2d44aaae1beb1953050a8e54c2d4c2ac62d2baa5e619c212a5e4b194117330a17a2f2b18c8ae64584d98a5045d45cd4729202f44a96e4d9a360cbf97318366d5d1832fe4f5532d53f18328e2e462860ca3aea28e9e96aab82de51d750b1b0e9e96a2b24ca8616e5f42ba4a8b91532ae5a81bcbf315830254c56545caea2de16e264c50c55d42fa1bc9511a608629752f5594ccd7)
(br 197
(k 9 16 0x1726285d48733c9baae14317555cc54cc4bca1ade25e2ee1daaca86b4967062a665bcbaa9a05a9a69baba17d33cc396f185141186ba86196a9781915352f214c518f55c5753758c254629372de4bc0b95d4a198a9984a9852ea1935bd3518a9f897834c8516d2d46284c8b51bec2a7e18f5b45b5774cc9aaa60c54bc2d5531534cd670b79861952bcc5534314ba8af1be1d25aaee16a428bb9c29b9670305750a695e62aee3845d4b505a98a384854cc9a816e5a9a62f42e4c50d34d416e5649a9a670a7eae95605fcc34f4bf6942c5755042c4c5062b0eacac61cf4f45658d14137e53462ace14d59d735742fc30a16262ac6678c7ad2a9a460678c318aa9973282b494d0e30d0a8212a16a2c5415f43b5532b267830d4d14d6acc558d2f0ae98a2ba18a6fac618aa9a6e0c54dc4dd9b31eab8708ca863cb1534a98c7ace186ab98a9985a85898a6142a662ab24d458c6f85898a57829cc11532d45f8bd21c2ae5742c55915d4d438c5689554cd33853f22c2c654cc313f30a5d44dca183aa7e5a9be0952b2ae8ac8ac8d2975505230bd5356316350c2deac86555916ac18d398358d3f02d2ca9724286192a0baa6a7095a175564bd15d26a5aaae27e4d422c951be12637cc196aa99a606541e4b92d25fd5d4dd590baafe01e4df2e4bfa6e5a5590619875345fd6d2ea6152f58c61437c3fac653456491aba61d530458811265657530654c6f54d55c55c63cacaea5bc5f4b49752b21b12e58f58d4305fd7516f306645950df5a4c2ab21260a766cca8bf8b932a49aea60d5719530e16eb4aa62de31ed399b1262fe2e5592a660c565695753f3149b)
(br 205
(br 69
(k 8 14 0x15d564b48baa8e18a9f95e55c2ba15d3f35c5a459cb530c0c35356709b0c32e626d6951c2bc37e33d4d59d5d0cf2ea564b3a1e23c2cccf30c43ccf93618626cbf19519e43aae9184d8614698df26d6909b2f29f83146acbf26d5d1572fe51cb498627e16a315792ba6baa60644d7186574c0971655570564ca98a578e114730c564a39aeb986bcd754d3313d13f5e461c5e86792f3b56d2fa18725431ea98b3a8e5a870833d472d52f067a463854d61429a97860a6e16a9f830c951a333e17333d2f2d54769451c48d5d17954c0b54bd472ba2a6abada2e668c2a4d8ace54caea9a27e25ea3891ab20b3aba91a9ac298a35633c33da3073db151cc30b3a464dd5d067a5e6849193727e565795d563)
(k 9 14 0x25e25e24618a76ac6a693729218a27a17e9b8b194d18ab3a46ae8438c318758c58d3755c13ec3863c59d2f2d44bcc558c21cb1aea1da25e628be96ab4a862ee2ea6b85f49504caee629821955b4ae85dcc5564af4cc1bb2bd691475bc5a5670bf17551d7325e05a95e385734fc2d216ab395e30ebba8614d27e18ab79835742f42eed1ababa82fc62a9a1822fd495b43041822fa5797230cc505798a30c9556533043ad226eae86fa7ea99560c50ed21e5fd7530c31469b2a2fec3a46ab834da52f26ed835a412a3156956432ab4ade1955d469aaea386286b8c398a1955dcd355c32a63c1d4df55d7550c03caae628d348c4dd6f57455c32a5a8a75d4565690d318a1a32ba5e5756845d42e45eb26ac94760d3f16d0b68f21be69ad232ab785f937574126c29591795bc2d5690b91793145e4b55753f54c2e29e8a90ed5b44a851ca9ada5e8c7afa13f28e4dd930ed2f268d891231c2a6b0a09508d2fa4f4b534c34cbb14721e37cc30df2fda51792ba0b4a86beb6a2fa31ea1b4a2f2a98dd98328628e978c9aa6b68be9a52baa685a54717d564a6953614c51470d718634c5db46137564a6957062b2ea18618c551cdf13f0ac98a9baba35a51c564bd5e57558c9b))
(k 9 15 0x17e2eab9aba05eade10a2debb98aa685aa929982fcc50ed186978b127a5244bcbaa822ea9bac61865d4999932c616348d7312360c314c182fcc526d3755c05aaba9bae629a322629410c52ba9b8b558c5a459cc197314d3155d0c399e53462ac6918c18136a698a30c17c6185719e3263f9a69189bac6ab812aa69ae085534c54cc18733d570d9ae25f56f09a85aaeaab8c8adebb84a8c512f2d45d56f16f5dd631570cf5d42ea5c98a0cf5d4b563d430b7a9a56415e3325bcc5182a38614162c295e15ebaa8e505730bb8bab26a3a8616a16a1863b56f6146faa6b485dcb51c232ea9967306ae83144da8e05898aa3ae6027cc521434c9b60d5d0ed0c52655906fd5961cc7a861a637c644c554d3f2adbb1331831751866984f98a2d58318364d691754cc4cd4d51c14117ebba6660c0852bccfb069faba09eade0af5a56751d4308b16a18f2d48716907496aaeaee1a64a8438b48876ccbbb0a2662d2a39861855a4ae98a1375753554c30a5fcb6b063064bc5f82d4bc9ae16f37cbf1710c7b22b698a9faa61a530a9b86fa7e2825c4c7a8612f5f4b698a34231ea192f5d430a7492f3061a630661a7a312b682c4df0df30d7551d6305d52f1a331e629470ed615632a6a68a98a997e1aec181bea997e9baba4d80c89daa697527a97830d2f504282b7a464dd630a086298f1415d54358d671432464dd69058d6f48d5d2edab))))
(br 112
(br 145
(br 101
(k 8 13 0xbb83b5676145a41dab4b0aa9854d8556455c5ad635346654121416256429ca95a45a553054a9a998b5858a821622753d1855e5630a955cf51532a6b59672a54117d6644f44f5416944f476b0a2a6332a0af2b18b695929a54d330b1a9aab94a1462c41f4a3952282568ab8b7a824e83c962624c2a9a29ab19590b1050962bc97751c33233d5709e8cf2a56317aa094a167504ab82d2505672a463ca097aa38c7b5a3aaea0a08f25085c84295aca9855742ea0f2acaae57535)
(br 105
(k 8 12 0xc28b1aea27a30aa9ad22d6ab89b96b16f5345ac6154d58c2c455cb4b2aa394e2c616b30eb1a9a1bb5ad594d4ca85c89a99e654b4aeaab88f8b792a0952b45899ea984a8ab0f512abd84a9852ea17543d7b26d4730c6149e81429e9692556726e12aab86788b54d5d05993a15e2ba8796f163275ad3222c63083c8a1664b4aea2fa2eab49624a8574612ea2fa7a95a1990c22eab492a2ceb797a29a2c4b396d215410ca9410b921c23cb32f2b3830ab399e136b7866d6f5755316716d54c306a0aba2ba5bd3d58c1972cea0aea5b49aaae16d5bca98b18b496d26cab8298c2936bab36035acebe8abada3326145eaea5e57b51cb5)
(k 9 18 0x6aca9aba55cb1855ca9b1e18363d6309e92659cbb95e8d855d4d2c656427ac197714e5bd5d16f23ea9af629a16a5d541135282ab8b1b122c6565770b1906a9ad62b25741691ad7b51c08b5ec5595eb485ed695d54729a2ceae82bd4d58ca988d89b2f6abafe0a758ca385fd4d14d58cb39472bcabb5e2f658ca391e16959c5e5632ae0a766cb58558cd93616926d7b1ab2f6c2a8eba8332baac632ab38b5aaea0862c62d675055d03c93a17b30aba8ba995255475642742ae2f6b9aea654c28c3957644b392a1955d5355350f0b3865535346665752da30e346ba88b332b5aae17566cd5a8e1673d4a38a3aea565631bd33229ab1aa616761419522c22d7566c55a8e19551cb5ab22eaabad28f80cab3baa574cc84f4a9191167505751956645f4a0aba5a44f4a689eabad292a0bea9a51c9561427428d5927a13a61458d995d4534535631675041ad472bc2cea68a6a7a549ea0b6af662c8d95759c59cb19575d4615530aea82136a98bda8e9e96a0caaeaab8baaba0ba8f24e8c7146aca6ab79860b196e9e85a90e14e66858d412b2186ae9530539952f22c5470af0a516b2c430ca958d4d0a7574a9af6358b38619752b25056916d54c2d4668a0aeaae85c95e5584a8a914d2822d5630b70a319a56aa68d82c429ccd0a72a45d42a4b118f2ea316b396aa08162d6b0e5e461ab2b184f4b50b559c5caba07919a598b91352c45cc5896726a5aaae1790f52eab39731672e62f241ac62eaabb36a3858cb92d25755322ccf)))
(br 155
(k 7 11 0x664b19590955344bc7589f1691d65584f82ad595dcdf16eba8a9aba668a9897ac61362c6978b195d5dc306b19532d22a6ae96ebd8bf82d5634bcc79d62de12a54d69066ae654c50aba5598e14e5045358b282c596e5ed5d2d258c2ac6fab2bb8558cd18b4fc5749a96aa9821d6305a956b485a4ab2f237d7b51cd3)
(br 135
(k 9 16 0xba86f8ba9855ad4d14d16b04aa9abbaea618baab219a1872ea66ad62de5acb709530c0af30c9516a0bb9865ad415d55d0c359c2bc2faba9862dc6585dcc319612a2ea6b96a1772faba99ab5a922fa694caab29982f6b196f29c3225d4b792a61816b6ac5acc319ebaac6a08b996f0d58e317330c67aea2eac2ad6a48ba94d32a5e4b5ab29782ac62d5960c57416adf8a0b06564a48c196e2822345894e2b2499a61620bab162bc9f11aac8564a518b4d4ab32c2baa09aeb5a7e11665432c62c9b5dcc798306794a2d4172ac866559645350cf16a16a17ac88cab32619410c35a5755ad571590a0af25b4be8bcb0a5a9a62dc2c4669beb182d56330a1464d45a585356ba98617938c5b89784aad21625a45a495169335750b4aea6155930c23cac9a6bd85d4c309b14232a4eaeab498515e152ca92a4d4c30c32d430c30ca733c0a72545d49b1592ce479861865a9a6bd8d60d30bc8b533c2c4b39a6cd8b385a49b5d4d5986b18bc8508ad30c69ae6458ba86acc31750d898668d85255691671592cebaa660b51855d49a8d314e2dd835bc2f259d6f2b205eacebe8b51996957503355925ed2ada0bd5d42f4c30c3255695ecab06b05894e4385896e14e1acab2ce5cc2145d4cd0cd2d45c8ba97a7182accd0ab2d45c9be25e1792d4be8a4a82ba8baade1522556917555ccf0b497d2545f43764a89d664664a109561461458ae62e413a2bdbb2e65eaea0871523588b17232a5096a0952faba8b14d4c35ac1620b16fc565b914269585214079334b3ada332be99519556437d852942842e6cc9672945a430ca32f4334508504a528d4916b615751832d655d3532d47)
(br 105
(k 8 14 0xae96b2ee0aead69f95609f95d2dcb554c32c4585d56b2ad470a715722cae99e2ae2c6a39860df1993625ac59d7551d631631772d651d7516b5bd432babe8bb830d572c6b982cecd99e2eabb95350c5b45ba7ec882c53f16e33c33c9faa630c58d7d61c2faa1842a7e2864fd6b0f554c33259d7532a5e4b68baafa215470b5ac655ca985ac4daea6949e96d17555d471950b39755756b0ccad6a386555d54d3f2d5410ae812aa096ec1a7e0c297566c254b15ac8fab22fa61c565771952ea2ea55ad6a18b591f14315d46ccf55c1021365e96a3124a8116618d2a824a9676d4d29e916220459c4397a5aafa1670b115ab6b32ca8b396b05e96a3364a84aad6cc82c4bd186bdaea04d986df9890c48c32eabd9620c195626cba9862c458c8b6ac65459c2d4b15e45d4bd9becd8578ee8954f42c5755ad8551c17a5a822c22d4759c5ac655472c419e61ab21422c45a9bec286684fd855655d54d69)
(k 9 16 0x2a56b05bac655c2eab5a36236a998e5742662dc2d23aa8eba8ae90a6585a4978a35d44a8639ea5e8b785f5473d437c04e9bed5ad6575330bd58c51d57236ba85a4b5aea9798616f09b37d634f4ba8eb5bc5a4be96d5ac5bd7351c6545d5490df1991955d56f57428e37d6b59d3316f1be1beaeaa62da2c65ad754bcc3061aae2ba5b5530b196d2de75828441aea5a56b4bcc7022c5a53d0bd13e30d7551caeb3612a5b832acdada16eaeaa636a16e27c1bc875d4664ba9632d2be8a9b1a36a2347145b92a59cbaaba28e9ead66b84a8a903b52f14714aa3aea28e5d57d0a94bd9b22c6d45f57525eb5ac654c3362c454d3d58ca4a3615223624c0f24594a5ac22d475d5571532d65d55d33cb505bace4fcab85b84f8cb63c294df1954fd5325e1692da22c8708b2f4d58b989b356618ab9d61754cc60c54ad254cab996a392e14717a15e2a45eace09f1beb584aa8e2ea28e6face61a660df5b553061a6634a5d5492ce11b5b5535bc15e12acc8a919617d254ba9861675d4bd51d6905bc954cc33c30661861aea99861ace5aaba0a532cba95d4fcab)))))
(br 118
(br 145
(k 9 14 0xbb2da26d57062aa6126c2ac616a9e826cd2ac655d4109b5345a4ab8aeaa62ce10ab58574bf1692ba63aa62c6a3830c4fadaab899830d4d2e22a6b6ac6186a38332a9ada14d2258d55ca56d413e2ac58c4f8b19026183c4c318b5a55d54c10261a8e03cac6c89891421e2aea9a16930c6c54d0795757d3141865b430d6309b93e30d5d5345355717b1632de2feab8578b513d25460ad261a8ed299a0c50f22fc30c5f98558d4d1575742d4a68c34f432e2e2c58ad08b2fd635044f42ba9e8be156ab96f2e25a430d5d314cd06299a2ba5f91617e5a4574cd62c1169e8314a53356354c19f22cbe8d584ab7663cab334ab89eac6a38518af1bb2ac312a68c28a698566c8b1764f5630ab0b18b496a458ab62d5316950418aa699555c234a08af04898a504c35756733c54cb7947063d53615692ba061a6aab8c8a665a464563063d632a65a9575042854d2fc314cf9732de0c516aa982d55314a9981022d5a551cabad218654c694a558d6d0c30c55dcc5963574314ae8694a558d4d3340c3312b1ada3323326556d03cb32c2850ac6b4816a99ada5bc5b5631c530ab4aa618618666cb52c6ab95d0528c32f45bc61563163574c55341b557457852ac62ba58d6d2d54159c30ab797f2ce186057a826546196a615670b513530d6f574604d28644ad61431eae8bf96d664c086199b614b896ab182e22fed2a8e28ec296a0d2971504b558d694f4cb)
(br 155
(k 7 10 0xa6af634abeab255cb18ac8bda8eb482fcab16a15662aba2ae1c55a419927cbf2f25aabaa999a2ba185182b4a5e1732ee9a8bd30a2c652ab20a3ad2be8a9aba669c615d2c65a4bf15d1566687485a99a1332a65a4ab2fc3349f5dc13e2accd51cdf)
(k 9 18 0xa11332aca509f92a18657430a26d1f2ba3c8c10854fcc51a55046953302954158c99afa12f5a43353f5ccbf01363c8b90c3285850b705ba7e66abaa9851d7d19154c5f5692ae30ea48f21c444868479204489c902f459c816c4a3ac6be9570142a38f2bead2da819e51ca190228eb8ad255d3d011228448a5e2556327e5a4a4b6a55d8d0c30c317731e2bcc19969982dac79976d553055860cbf2dccb4fd5d1831790c5a7ab4971097902b6ac6266ae8a3867abaabb4aa096a14a4fc58d2f1531494bcb526a1594fca195728e36a2dc186f289554c55ca3953112b685e5875245a4186a3ac62d2ab8a3ada2d6ae9534f42a6aeb1a102be96a04099912ab4a8e13e17e2dd53186ae82aca989f20427c915b41e4aea9a6280c358c99861aaeda8b198aa68a68b5943524ab8b5a7e0a730d47040b8aa9ada5299a2a650cab834a615632d4528b18b1afa66862ade9798e1690912922b228eb18b485f936a98aca7e5eb0a4280bf5ad3313359d490504875ad3f02dcbf60cb385b55d335532ae27e55d3d05b4b497d59c871b516d694cd0451692053d51cb514d0a699a186b381424099ab4a8e04f99a28d6d16d604bc99504f946c28c2ad2a9847c999571534fccd2ceae8488a9aba10a5eab2628a393f2de2e654d5d4d4cb05aac60b58ae88763d3d0b53355706698aa6a361962fc4a82056d30a0cd5dd5d16962cc514a18a61852ac6a984f42f42f5855342d45f5a5505631635bd2f16916d16a2546bd7d3021635b57b0cdadaab8bead2da85f49516317d254b535ad282accd2fa5342944897a254c526aa18304cd052ada2dad284aa7a16a29c65b0a50429c4a84a98a2957d0a71a522c65ae6b1819ab684a9994f4b50bd90219a25434afa6299509518a305855a54733cf1)))
(br 103
(br 120
(br 98
(k 8 12 0x5d57b61cb5830d691812d21525a5795b55308b12a5b42557d16b1772d57515356563029599114408bd18f5d557167346b4986294b395930d6d1691d50a52a45eadabc85e5696143365ec6f17b5dd75029c69102255692aeca858d6d1673325dd750ef5f56b51c2a45ac564baac64581a4bd1522442f4a5159204a70b39022f4b791b0930af22c548c2840b4a48ac617a2a55730d4d0518116b39022445198627d230813aa04590266b5a35a187245950c32f55954d5d)
(k 9 16 0x5ed4d0c3282b38b3aae2b25342fa5389517e5641875352f2a6c6ac67a96d0b489554c0c34bc91a9a25563097ad258c4aa8e12f09954d630c35a458d475658501a6244c355d594d42542044a8f50af1524394e1ea10e58c9508b14714748c952bc54a8215e28645845a8e0d2a094a0f50ca40840aae12622c1a43891e52986ba8488abaea2824a830d3554d5d05aca55d45a422d3d0b98af5a56708766c8f9775a4b996f0c30c35ccb5acebaa8e0cb2bc654b598f4f55d1912d217e17ac291b30e458c797f11661d5d54c11654c5f5675a45a57550c4f41ea4a82056b316438a50950e22a42d6408a921c435d414321c5e8b5a92ba9910ae9955ac2cc4989f06f21c5fb1e54d3d0408bd5d463d5d2551b55c1745e838c53a5e1525f8978b998b054b6ab3a824aafa2ceae8bc8bf0bd4bcae94961463c4a9670d1b1659d2f0870bd2045489551c2ce4389555c12a54b0a12aae8b59892ee51d4917d31e17a68421cb3b365f541083336b5854aeea1aea17530a5744bc5d282ee8c79411410e316eb58c2b1eb491a08d575534f5632d4044916b489e8a3adab18b697955ca99492d45dc55c8d13d2465a95357438ab694d2145f4b482cd6b14ea68a6aae7a8322b5979149186abb6a2a61762f65ad990a996a5ac61a36ab8c484588130d635b452440afa5282aeae82544bc8f50ca396a16a6190216a08b27c5d22409f25e538f229213eab94328e4484798652aea6682356b0b5ab24c89195757410ea98aeaae51d950538349523e8b592a1525eaea05d027d79174871c43e88912f19930a9e957234574992d45744f42355912321d574d41754bd4917551c52430d6d1491475ac5dd435d5630cdac6a98418bd8b5a8e2d6a998b1ac24d1b0c32ed57294c1))
(k 9 15 0x16b2daa395d045ac655ca51221495ac14aa0ac62c6a68cd8458b6b365aaf22f2bd94158c25eb1ad60b96156905aae62fa162f0ad61622d45eaf25057551d0f0ab97753455c2f56b19a4c8c32f56353458d4148c2820bb5dc3356b5f56350c2822b56316a2ad530b19672d45e46186694ebd8ab1755ad4728655ca39531670bf54d852d450ca39533342d48908d1125685a9412f56902d5630b5ac6bb8bd8cab36aba8606696aaba3616a33e16ab19161412ee2c5751850b55d5695ac43cbe9692eabda8e719a60bba861325ac45a8e11658ac60ab0b7ae2b595350c22c5a8cd08111662845962a3ad21865dccd98b2c618a162335635342d42d56b0a70a7112b5aea1675bc5d5571755a45a48b2e45d430c6594a0f632c5896ab182c4ba9962e2334b3ad65ecc551d0f153051d635f45aca1aea5aa826f80b496366c4f56b13d089102baa8e5a9eaa090f35c4bc0b594eb4a861795f45a56b51ca99a6059c6557b30c5d57951d6929a2d22de618b4b0ea984d4c117a182b38a998a3355d48c2044388d94a0bf55cf5504ef))
(br 97
(br 111
(k 8 11 0x62ad62d6a485fd75052852aea3ca922eaae95916b16b59d414cc18a09d21cb95acc59690509775d53355c59c2fcb58614699622e5595a5530b9026dad2c426d5917b59cc50ba9025a8b38cd0da22c6c57b31459cb558c58d751675ad7d04e8cd0cb13d26d632949a8478f2ccad2568a11692c430acd84d9595ec69d6b2e57516916912ec288b2c57514612e2c6458a359cc50871462c459cb6830aea28ccd17b4f4b543c1672045c4e92d42fa7a87aaea294b150547)
(k 9 18 0x2b255c54c163535672a60628bd59d4d09e936a9ade9188f8b5adea38508bc97a4d4ba85d9475cd570b52a611a1475bc8f97a509592ae28e2d53d5a4d31631570bf2ea99b5e0815d45d4bd13d2ea59c26cb5a8e698b107932d6f25ea0859cc516951c29a9195328e2bcc513a23418aa391e2f44dab208f28e11eba9352f448c9b21c3053d5bc3145e97e16313d08714665adea38314b5a8e043a8eb596aab84f80865a8deb7815d1d4c514aa997e8d8c28ac8cd95954c28c5acbf5342055d3145acab8b6aa6574b54ccd70a117a11e1425e85356f28e469ea314cd25e788a685f4789ea1e26296d0bd2f25ad751ab2ee358b108132c4d9795d42546296b5a50f51c978b58b7987534b38b68beace2da2d6be82c56b5d428c4699626d0f08b3c5474cc246ba8c557421e16b43d7551c5faae2ba2ba9187aad2a9829a5a5670a117a3346283156f59d5d48cab829a4aaf66acb586289503592a5588b19730a3d49b1855ad6909b08f13a0d64a8b4936bd8b4ad6ba81e2caaf65ad5751cd33bc15317555cbf05aa825d56f0c3aa6304cd4cc5a52f0f52ea0755d4a706f0cd3d41bc5796a6585184099a629350b797a0de2bcb5505473ac2ea4f5830a516f61462aa62de54d6b06454d191614a503ca9a628b695d2d5330baaae58d470a6b0e978294b684d98ea98c397f1635bcb3a9a2c65d5470a51712d431461da5534c699516b4d45ac6697f5d55748c51c18ea6a46be81bcb7a6616b17625c458ba93e91aae246b18998a6a4658cbf5cc236ab9630baac6b792f0bf0a996ab785296b1755bd3316f51cd75042d4ab9631412d65f51b16f0952e2162ba96d55c5bd6309550418aab84a8c55bd4d48c5ac5f4a096b58c48cb99635ed4734ce9))
(k 7 11 0xaf0b10af2eab596d534634baab29995314d5744d42b29aaba5d454c8b0b395ea084c854c9953419aa9937282ae9473bc5a8a6ac651c992ae28e5a85f8ac9792645aaa617755cb19590931de5bd535ac2fc5d54d17555c58c51d751a72eab3ad2a09ea69855ca9858d755049b0b515729aba99a314e9)))))))
(br 172
(br 97
(br 163
(br 186
(k 9 16 0x17f2d20de6e45886992309d3c57b064aba5a59d0f13a446cd77ac5ec25c22d9b2f235cf106759b5fd232be17b5e50f32c34cbd86fca99b31795ec575eb5fd230c539c66c65d7943c9b19d09f13a628d73c45e46515d3259b1570af2f2bd8bcafe5dcce8e948c3046b8b9123314e70589e248c738d733ab4b7635a1b92d2d6b3a2d25e8b799d664c28cd8db35c25ce95cc57c314af82c55f5e4ca9a633a1a61e464af23a52317939c1bcbb8b11ae30a15f2742f4b114a90af2788ce8ce97f08f67c9b0cfb3a6fcb11aeb4ab61d232c6b8d30792f20a32a6bc992878538951827387484e8a5196dc8d72ee788528950d36757d5242facd99f1c2336b78ca84f96f2feb99921c22b67788d99b5bcbfa463362fe91862afa56ce70768bd46c2fe8b9cd0b9236bcb5a5c55f19b0d698566c9b19b32d0f5840f27085e49b091ac657d5b15b5cc3851b34c2b666ccb9a61a6b985ccd312356cbf92e1a6c2ad20d35a4ab026c65495384294df1ad2e59b1630a537ccb43d1f)
(br 194
(k 9 21 0x2f659cb4b3e33c2d23a57d47c59cb495b3bc2ce7791f5cc384998adad21d259d7b074af63857339c1a6ae91b2c61a6b4874956af85c8ef16719f2ce4791f3846d82e4d33a52304589b384778e706b2e626cd31b68786d8574d33bd1909709c96925cb18a32c44f81a66f8ed1e49b034d995f4648d29812c6af9192644e48c9692464a8738699de2c634cdf11b2c676811434c458e2b48b4859cdf1157d1e4caa722fa5ec6d0d694d1e436ac65883697a0b16649c8cf8b15a45ec2c6698d23c86da324a857c4e4aeafae685eb4a07947cc90a6aba8c9322c615f39c918f2193574b195b3c429ab1a3248c0a19b2444b84e57d15b58c58d7309506fab658ad27384fabe0e71e48d95613258c57d1b0972bc4f99223658d19068d7b0bd92e265732b69c993236272c0833cb115eb1812ead88b1265891f5a467c5a49c9be4d9a6f38c08654c94843c48c97324647caf8af9beb183c83ca4607939c6988f932be8ca9e29c93a0b92723c4ccafa0ccaf63c5cf192b980af1ad7b0af5cce748c2bc274df4653331411e6d8469c218a78830270a468d85e878a462356309d0c09c28dabe0b925c458af5a45f41e458d7d1675a4b91631672e48d0be9325a44e98a2d2234bd34c08d46cb492e2c65a41ac8d34cc93d41ae314f134a2f259d2305caf2af85eccd9e20f15e5234841e259c5dd0f66c43da50cb2f646c60d1f57d5d0e08b969426d9b4cc3c45dd3303c52173d7b5cc2f4628951320c523e9190f15b66cb989509d32caf0992e44649b58c12aca86485c9be34c9b0d704b9ae4684b92ad1ad26a836d23074aee78836c7686f5ec7491f57c5ec59d2315b2ce5ecf10ccaf6162c9ae69089792317b24678919123196afac61b63c53916316336c59d7b43c4bc778f10df0df32d0f24606f3bd194cca5)
(br 122
(k 8 15 0xb48b4afa578b68b789f23cb697d08f5bc8f9c23549d16f23eb18b199a1693546484a88f06b11ebd9c257a462da2da5f49d19a12e648bcac6af84f44e43851b5b5230c95cc5ec64afa1c22bd692ac09d4f56732a2cebe833458ccf5f57911b0d52756d08d94a6b9e21695b45b4172b6ad232e60c9eb4a11ec08b4973675a31575e45ec1024eada5a595060d69302d197908d2d2caa9a2b61692e5212ae15b6545b57b11f68c2f56946c236d197b0d1a36b39492f25cd6f09b3461be6d8d2ab65ed635f4d3)
(br 106
(k 8 13 0x2f666d6711f57c3c57f0f152423232446c62b4a5cd7b0f134a1965285fcf10cb3249d11e26d6f08f48caf8a4b365cc5dcbd995664a507893a5e8d28872e557048c790c517932c6b9e2488918479e260843c792e42e4c95756d19d055b465dc34c9b17ab681f56d12acaad23825b45247895b1c13258103c5e5604aeaf2192464468b996d695832fe1674847895d12a465950caaceb4a9a11a464af8aeace0af32cf1068d712e4574c112ab48274f135d3d)
(k 9 17 0x292be821eb79462b66797b1727056d0db23eb98cea7a091b469e85bd3d3065f59d0d305a4d31cebe9776755b0ed47c5f48fac20eb47d7325457c4a93d0e758439c32ca55cc39c528df56cd716d1922da33cf10b69b63bd235e4234778db1731575b4c919923e11a9e86d8cb59d0f023c6bbaa11e35d995b4f11711b68c89e97323e2e634c3365597b1b646d671670cd9a639db75842c669ab6be86982c2cd97b34c33669ae656d7d0e11d22e5231732ce2cebda1e2462b67390f2e66091a0ef334698e746456cce834cb959d692559517b17f0f1695232be2e65ed33078a362f6699bd55c5fc2744fae61e22aed29730b9aaecaaf62e65ed336645fc789831991e2bd8918f13065eda519965539034d7b37c705a532a162cc85897ab48cc95730216d6f437d994cc2daf49994e43c57919d1332decd9930e7246cc8d18999926ec68d631935e4771811e26649c9462e666d734e4ad8abaf63ce8d87392358c11eb6ade5e4cf754334788698604d356c1e59937d6905c91b19e3d2b49c15b48c83c56f2c61e258d715e468cb18cc96364c5a51b11b6055b1d51e16b4c09392e2b0b4a1e21a64a8b1b7a2ce56d810954e46746755b2dab484e46b1b62549d066dcd1235fc8108156c0db2056d2b64e8698fa9023245286e4812757311f265996557d1791395f417a2fae0ada585a511917328d830e0ab6585812fe1921ce15e6485bcc958d731213c42557d232ca8382be97330632a46c5e8d35ed6d2fe346654588ca9162f5675a54d0342cd9953c411b5ed236946946957b32ab48c1abeb683c51b46468c8c82325792258c6f1195dc34c8c936bc8bc9810af7546a466491b82be8519921e25e47158133a8c83c59b232ca8b699d11f16f68c68c790d32e5c55a567574c5)))))
(br 158
(k 9 17 0x2f660c336ce86ab76b786fafe13a6142759d61c2c6bf867b0e60d8b09d163304304a51726b85bdbb0b1b2a61d8b59c3c42e4c88305a532a4a8538e9136788354f12fd63059ad631a5c49c86ab321c2c2b162c6bdabe18b32a1a562d871995ed6f09b19136c30e67867b2abdac6878316b197b594254254b96142e44a8c3af66a85c895166b5ad2978af8589690c3ab65c85a4529be3a4cd2fc2caab8abaf654cad8adabe172304950ab972c896939c1beb487386facaaba328b85c8b59572ce698b583558361c2ba4885f8b33544e8c19820bf68d6b55c1f46b835d6f19ec3859d8719a5f8b7b22a9823c748b32ceb28698ea589e20ea2a6306b38c6aae6a8cd16236d1946c64413a3d57f67423d971b91ea1367888f2da65c23647b22b78b797f3a40c15757f0f561d8b1a32d619636c6683c55d2d26a8665690cd34cf50699162444b89d3858b09d02eda3575cb16f0b31c236d5d0d3332b4b1638a3166986955d61d6b67474abe3021a6354392b79813858b19907d11a1d426c5faca5889518212a304d507d2e5691851aa61cdd8b798746c8f0d2b025bc529d22fe2c47484a8d68f561cc29721d252a72ad829c332b7936c395b32e2de3346ab322bc26cd32bd7b34cc287ab3239c950bd96134cb961c16e6d8e1244136878d6ade5fca71650af354608b95742fe6790f0af14e5fdcf069b4a6656f0f1122d386956f65d9562c1ea09930ecc95d354f11ad2ba11ac29c212a73966047b0eb283ab2a294e958c594ca98d3321ea3826f59558c332b285accf176caaba1393d46a9850b799a3545bcb91941a62e4748b361d636e43342c4f530a32c574244cb3540cdb32b79630c111aae9aa1ea589667883055d1723545fd6346438431cab0e12bc5d8c11722342c46748d12a34c2e4e118d3462e4d5171332254cd3d41c26a8dc8d50d331cb96156959d23)
(br 156
(br 173
(k 8 13 0xc195f15f61c68caf84d4b6abec382bcbd162b49a609d146bb8bb8b9024d775b45dc5dd87614c539d330b117206b61c61c9b3bcbd0952ca5c861c951361a359c61d1f2e4f534c08f2f56508f2c4e70c397a6d8e08698e08788dfad2ceb0e30eccaca0b939c61c73ad208b2cecd99e2d261cdb5b43bc2eed29ce1ceb48a69650cf13a28cbd14a78826cbfb0e6db0a1e25fd953142a65fc5199531423c4d8972f44a8c88652e461c5891a294e901ac6595e26a58b4a5a46148d18534a2bcb489b11e5e85e867b0a65430a674794d4b938523)
(k 9 18 0x55c2c45eabe13a87830e778bf9b65e84e97d17f614e1059afe57cb19d291839c2750f2fa708bd4cc4d43a4beb4a24613a7384595f34c39c91afa43d5708d187644645852caa987385ecc293a8787098561cbea662463d5632e454c5ed330d35f46142febeac62a6b299548caf98a17f5ec788d318b1bf5ecbf2fe33c27cbb1a66286297f0c533cb106798a5c85c97f27408125ccc8d313a62b2a19e3845c9ea91836cbf0cca467894a43c1ea3a4c587a9721a632c5d8db3152357c31618a274cb9ce14e6d830e4b98a5d82c4c52ad730db0915ec6fc67b165fa5e14a2f45c8f50ca9e210213a5c8ab987654e7315335b41be3850f2e62e666cbb98334c1c21a332a70916cd84e99633669a4618713ac18cdae6097095664e10ed43c274bf62c2c46946297226a7085b5a33d4d357c978254e11ea04592a26cb115d2ca5c8584f52f42fab984d98b614c534c57c3d46fb162465a49b1963acbf58d1f0264bd64448c99833291baadc82744897a102ea8ed6442ec9798323eb4ada05512a1722546d7a4cc85786ed6d6642bcb31be176b18d37557d17d067a464ccf157427447c235233a43a4a50f112a1c2b48918bb19e2948f84aa5ec3848d7d574bd0c38a52d22ec67a464bcb918732208b1567885d8bd8bb61ce718736d2f0bd08f2c42bc348951626786794a0de4e86d93230e33d970af2ed230df47cc50d70beaf6738df4cd850196328bf1665e8408698e71e4c50e9295b905997a2c4628d493217339d2f033c5d9ce5e87398a36c2c4629d2918a55f42cc528cb0af19e5f4b98ccb462da675872ba628678a984599e62822ccf2cc6597a78aca06999148c812d219e4bcf113208fa9a6996915f0bb33c2651f1ae116978db61cbd08d1a630a4e9c2069b22918c2ad25c9333d567))
(br 164
(k 9 16 0x59cd331a0750adb3a469e22c62350f594ba84882ed1b1224ccf11560f223e48826ce93c4810cea1e3caea2dab299a1756741e56d16d2451929405597b3b47934a2ea8c85f4e934c57cf533495087aea08d43d653844c85f5572a62fa0ca4a9ce1a6af8999560ca5f50f11a4e8bc9571662feb39330cf09f4cc33a27c9b067565244bf54c4ccbd96b4bd8704ea3e2fe8d82f26583c9668d8bf93a78abe266b98266c39751e44c8bf8c6ace57c55cc38f22544ca3616647d6346417eb795f09b47c4a9a66a8be84a9352ca4cc4cc8d25e73833a6a846b0a9984dac60d54cc6597b55c1aacd8d71965cd5306595766c5fcb78cf61d1b25e7882ccd50e725446ca526aaf82d65e44faea2deb297b54c5941a55e57b5d52f11f58c19a33c9f2f632d570cd16b1226ba6687823ec29a558cbd95d09511b355570d722e56c8faea0b31aaba8d74cd193041a61335ccd50d28ca2be9a8d50afb02594be9ea3a93212e1666a897aea25eb28b290e23226a8796526c574af8c09ea10f4cd3511f59499032c7495660aa63e843cdf15e2ec2ac6f83eaf61dc3993214e3d83e83047d43c3c4668df1e48c936136ab9530eac183aab62368f843d534cc47c61d330df1aeba91b1845d83a55729c9704fa6637c56d7d0b195b1dd5f09b43c932942fe26632d6d0b1aa62a665b0a6a86588f9d62f66d8d70c28cb43cdf29443c4bc4cc6b55343c9b0a35cc21e4bc70936ce8879960d55e45e4750eb194bf0b08ea136529aeba83366b8bf54c2e62f654cbba1ebc835d0f6153316b065a1eaba3e9a93a1ae534528c69aa33a46c58d1f1874bd6511f0b5aa68797b0665a96f4d6821eb5b32d298d4cd3511f08fa1eb182cd5f46c3a57b0274df35c2dce94cd8508f9aa5955d234c9)
(k 9 18 0x2da0ca8e74857b59c36c61d6f3021852da90af65d57317b1ad382b98c399559d690b487a995644314bb59c376c691f614b9ac634a34a67c5cc772bc2f6e0b7a14ac38bd8b99873147a9461c961d851872f662d7517b1876b4c28c58a5187315216543c431632a66dbd5bc35ab79a75d5230e92d61c23bc26c479d291b0e1e21e25faee177254382588deaee629cead8d69210af1bd6543346a8e161d230bd16f314e709530a87ac20b58648bd1821e4d5464314e73bd8704e99973d771be4bc5850f1190c6a4637630239eccb162550f0bf32db912361c332adb22b3b0a31a1c29191901de4e84e9e2918bda322decd9aa0d7614a50b78459cec899b315bd0b79e209d48c1aa9194a5f8e7062cbd97e6aa1e2decdb320f135443c9194a60ada2b62ae192c38b6ade918372c5ada8788785e4ef61c674cdaae8caeaa9a6630618760db90ceb0e649770afa425bd230c597533aaf86d8e91165f8c38c097b644b99ce0b933aaf86988b2fc32ccf2fe0873a48f0cb2f659a4617233654c72d8767459867b1687aae2de16662c62d816441820bf5ddcf1835bcc95cc1467086a96f3bc74a462a614e60d8743d330cc8ba93a37c5799f5dccb8708e90dfa46cd878b221232dccc9ce5cd6f0d5054d8533a6a8e93c43bc5f9920e9324709cec386989198723462c6b9e21ae674c94855b048d5d54c192ae96f1a65d55f05dd7554c336a985fd5318237d6b5bd0f17f1962fc6981c2cdafe91865425d7f38454cdf2d6878274e107093a25c608274973ac5d9922fc48c8b09d09f12e708d743c18166c6558b644d35cd5747d35)))))
(br 174
(br 112
(k 9 15 0x9509530a5c8bd0e72464dc1651f4cd12a558bd1722bc4dd853541721a619d0cd62d7530a9b92a2e53f28e4f4316baa6e5bd370915dc4dd7f2bece97905ca6ec289bae66ab9a3c84289e99d2545e56509c92a5c85c8bba4627a7384d8668c70b9214ab0ab36d371e428e5c8ce85cb169b8a3937614bc9733545e80ab1e4954dc2464dc954f4116698852e65c8c297a2be0df3164d8af1772ad372e66a91ad2827a6753759434a6753727a4a8448a382cc4598f34d3d26e4a9aa035c89355471e504a8e2e2ace05390ac5851c9f8d3255a51aa9b8ceaca5e802153f694795b49b84589b31a9e9aa137254674856543024dc9511a70459c27e47b8242b0a3c22a6e0aca5cad226e1d462c62ccd2ce0592358516730a5c89c874b9a32ae089cb0a4cd732924aafa0fa26e27e3e99d19911aa4aca5b4c28cc89bb2a33a594a49961650ab1f53726c54c26cb4a7eb6833ab4b2a5c84f94909b98b1acbc9362f25c8a385a4e4a8e5cace28e74b0a428bc862c9b1662e47d0b9199224225816741f4a74d4c9)
(br 102
(br 106
(k 8 16 0x14924451c24448d8b4dcb913f23e5249b91227a27a156a394957c4fd872e60b317e29255abed286d89b179091674b29569b82e4a3b3a918f228e0df34d4918b382316e682eccd86f95f62c91b4acea6e28e4dc59cb89a133aaf9234f48d0b6ace31e34c13eb689b2fc5b4ab4fc34a605c115331636d9d4dc2fc559470db48c9ba7ab482ac9b07d1d51976746148c5789f0f613e2dcb30d32ac2dc559361c54f57b1e4674590bf0bb31648cbd96e3492a2ce4dcbd167070d832e65eda52caa48c5a6e3520d2c6834b2a9e91a23635c478bf0998d623c6b85b9964584187b11627c950998b754c9193609b2544dc9f09f5b4bd055d1b27cb18919365d89f8830d63324fc7d11e2ce47c95136559227881725b9232344fc2ec6da6e0d71f442835d5f2e644a921692e44cc6d8bb07b4fc890bf27e42ada4f873436c7d4dc3161f5376742e5791375245a4a3ada099b161b6cea6e5b52326cc9)
(k 9 14 0x5b4919731670a9a7eb6ad234a9b851c246b6aa62a69b93626e26e5b55328d4723e2ccb986da6e27e5f89b9d24f99219214e32459c9136d19062c9bb4a48c8ca7a3248d0ed1832465ec8d1972f616635d6b27c27c5f4bd88133c464db52433c4fcaf93ec585255723e48d73074a2e0cd9776758b18b4f42ac8bb82768b996936d3709b91a5a45aca99e226e26e749531373b5170144913b4919562fe11a59d4716348ca99e24653d29a67862d191a62d29b8b9b4a5f4db6549517f2ce03a9e20eab497a24654cc90c92d26d8704ce9b61a931ece8ceaf2648fa9b83259d524234879170598ef33d2315621e34c559b69eaca1b66745244dced1e406933c76a924dcf10db4645e835c47c9b9da4a87691209f13754cb71532ac26e4f9826d8519370f607914644aa6648a39372da3243c5532f4750778539b69b8316d69a54fca3ada13e7489fa3e1d2a485c8bd5e4650c9062dcf324a4b3ab2aea09514726e4f9653c4a9832a48a7e13748c48ca71e4698205470b28cc93e408694dc4fc2d2b2a6e3c9566d809f754ca9227880f29b8f12544295676866cb4ada23e918ca9794641ed6733cc5))
(br 117
(k 8 16 0x4a98217e23c34a5e9d29b82553f4644fcb484d4c1132254f109a9829b9da12a4dcb90272cd8b98cdade16eb1aca9b89f89f9a74655328e6d98a05f5492549a9ae0a99794dcdb2f42646b9721a32c6bf9572a60bb10a4289314e26c8b0b2b16579022d25c82bc45b4e2049506f30410a9f88b1634646657d06f0735dcc12642a6399392ca2ee1bcc10bfb9a1e2c2b3239ab19229b82d240a7e102215475b4c539c2145fcc5039c57cb593e9f90a5d451cc50c5a7eab869d6928e5cd535b410a4f8b9860abe9a85fcc530658d4747c2da8c842af29982feaf90a5d45dc755243169a82ea2159d0853155315366c215470c9912146baaee16e46ba613f6742fe9f84d89958c39caf314182b98bbb0e33ac0842af29a8628df0ea0bd674895d5a706648539cbb95311ac281adbf32e08561d790cdade0b76758762c54d851870cc9322bd8b314304579753325bd731a730a6ec264c558d654dcc9)
(br 107
(k 8 17 0x23467851c265570ca153235353c408d1953514928e174f12346984d93e54c9516b2363a96e6089a866d3523466c951332ec5c9ce0329324d4e72321654647536c1a639d8516d5d42456526a5e851d751751b63a98515f1572a6b9a6a64854ccf0519e234d4715328e5b84d85793e648b28578931466489917a17e3249f4fc3245f9b60c93c53309f93e36c4d89997627e13e4db167398a2da1b6879732be10f36cb995f2fc173316182b493e19b4ccb322c4cca395e18b2d29f93613f304db08d2ece7173048ad6a484fa362d61ce5982549f2bc16645abe9f8b5a6615f04aa7eb59164ccb70cb98716e9e85badaa98af8b704fb3634eb19832bd473c4d5)
(br 92
(k 9 17 0xbc8bc8b1acea3869a3621e21e12e2bc5588d4ddcd03c9474dc3369babed282beb3a7e18b34d3d26eb49aa26e15f33d3508d07932455867abe464595370cf1674fd6921419eb495f2322644649f26e628a39630c5a7a2eeb3ad22a6c3858d4757c08b62c9f1770bb9a6c59569b9aa6f8a994712613512a6997a1923149f062992558b70b38b3a7a919350d351ccf05b56b1a719659d5f4fc919531674cc21c66caf10f246bb8b4936a38b4821da359c48cb34f454c5dd7301f5972ac26d230ab24c1c56747d1363c869c91abe45b16116116c597709326c48ca395ecda6e6a9de26e16534c8d17e2e61a69b97d17e5584dcb287d604429927497515623c74864cbb3153709f4fc5a553272559335b41aac19534f461d7903a462a6e55ae613d60c3155326c0af2eec1956b386293d0e94dd631630cf9c615ea3871a665581c6b1a6e4d815e9e89b674cb9850d315e5d56d2f25cd0f04a81563c95e628559829bafa2c64f49facecd860c4986fa329f9331650a71be6fc9b0d513613624da72a614e91b261be16510a6488d2eda916e06f936264c505d9a64aafa9b821454d6534c4a89b9763553d01e4699aa13e6297510a9b8305374d41a535462bd2195336f4a6a27d3f0628d55dca98d2a7e99816ebb96f4dc9aaca55b1605a56d314bca8e19e15e15e5596351d6714755ca98678d30cf1a64a8d29235945a4d54f49a8e79754cd7b39c4d43369eb2a32ab98112328879223156d0e74f423e9cae6d287058509fb0a4a9a51473156916d13f61c4fd5f16d5a4b982ac2bd473556732459c9cafa2a61665e4d50b49aa4f45e465192c5862cb1b4a5a5850c28f2ba82bcd50c72ec9509507b0e72ac7903cb16b482ac79324c54dced)
(k 9 17 0x1234e4255471ce678ef0b399e718738408895a42549909c96667826ec2b1626eb98a396559c8d34c16733c77a461962ac2ac7b11f27cf133c6f8679a6a393327e4dc1a41363788b5fc6784d86f06f14726c692544dc7d0caa324284d8bf88b17f08b4dd8b24c5ec5a4852ac51ccf1e42d2336bfa8e0d64e451d6959c7045fd8b17f5f45bc31ec5ae666cbeb2a316316b9ad29b834ec5ad29f9027398a0f10caa6e73834873902be98a234e907883c4c551ccf0cf26e7189b9d217616538c651770de4a935177314e73041852dab493705ed475a462d3737c66c32a9fb165ec26c5d97e7389b89bb327490a1373a432a3d8eaba823e59ce0ad65a473a7e48c2ac9185d99b39d375942e611a39cca85dcab3a58b4dc5fd3f4d42d22d2739654fc2dab49190f148c5dc5b48513e59d9b07b091ada4d9cea3827c48c9b6ec2fa73b3613e48c2462dc9b13e73b169b98a64865446ae60c51262ac4f49b62c1c65587393632cb4b0618b43d6b4fc8d8b5a3e1852fe0f23043048d0f12444cace9e93348c5b42ee788648f159d9b06ed830c55ed6d2ee5fc2eecdace1968fa461676144d81d46490ab6862aeeb4a8e1560c51c65593e0e0b36b19930c519d2f23159b5cc176b989f2de34ebf98f1972deb28469692febbb16738b1a8e1475dcb98ceade136bf839d6f2661333bc8b62c0995dd8b2e655839d632ed234dcd5))))))
(br 153
(br 186
(br 140
(k 7 11 0x1953acd69770eb04f9d6c58c554cc91c619a314df17e2dc674e32f235ccd059b0a11e2d6599de5c825cab37c0f25c8166779724a8ce8b95c46117135aca9aa13a3045d8ca829d95254af0c913f08154cca98a7586b8950792e62546149719f302b89aa3525c4c298109f304c52e4e7)
(br 100
(k 9 17 0xb998a48c1f4528ccada14a7a86f98a4f82e26689d3bc51cb59373ac4dcdf2c443c5ec18ab99d637c6ba8e0cd3bd2366c183584b98d748450d992e26a835c7d2b63542b60fa3d95e16224ceb314e705eae648c25c9789795e1762bd870af48c330758ab50c5bb2630a2ec5598f17a18556c558eb1025b85b8df4853713509d2f4c286597916635c791376050f0a197a5c4195215f40d7224bd2e2669721aa0ca3a4629ce5dc5e86a437d2131e664d6b16162316bb9d213a2b662dad315370b99d61732accd0eb1ae738778df25e26e1d6b993ed4a861813a4df21e3a4628b8afa2dcb909a9ce37ce11713343a4d709f1ae1727397a17a7aac20b13369a89a9aa17b4d4758c539c13a4f9ad2f497af20cd27c6b9771ce0a727c598e92ee39c6b8ee3d54975c21e7083a4bca1e314df13e3d45dc4f9da13e6b92f18517214e15b2f4b9194708d739ca318518717e13662a4616f48d790b70bf48d8b3362c213671d6d30a3662fd790669de39c63cdf156c583589709b56cd743c3a466d7904d8ab17ebc869d85314eb1ad1d617e35a6f9365e45586f8eb6158b4dd53)
(k 8 13 0x17235c095102ca98a2e4e708789194a21e4e99616e739c209543c9199a1c238c3ac16ea99ae1aa7089bb1666d61137614b69727386a8274e139d73051a6e0eb39d531725f8354e719609b9dec599a17e748659c29182dd370d548c123354b92f418112e6a8254d5484b939c2f4658cd385a51942e65c8bf16213a254d709d3842cca98b99432da1ec6955b2e4d50eb0eb54c578c29b92e63725cd7b2e4c5075921304315852e4e707398a2945c9be18b07b56c54c8b0650af1ecab2e4d50559da2a62545c9aa6684a8c1953334e14dc17254c16ea98b983daf26e4b6972779aa15b2e4e702c4a315e54ccb385230769461ce0f6674bc98318b5b4d52e4372659c20d56741aa5c8d699d54dcd1665e4cd1530c11aa2e4e735d0f1e43345c8254cc8c535a76a6e0651be558cea1e35ce10b11c2918194d70588816546b98a2f4708bb9731430bd3158f2f6161315710c556cb939d7d)))
(br 194
(k 9 20 0x12a73856ce7324658738ada6e6f826e48cb30951aa3a4c12346f86a9961732ce37c6591a5e45cce93242c46086f8cb32437c7194a254a37b408539c768e93246086f98a1da658950c509b919314b118232c2cc4d8cb0c9a6e629920b995b314bd9ce4a8464559232646f56b26e5b4b99236946957b30e6647909b98a20c4d8cb324d512c38c6f8ee31614e738c199911e332b39aa3b4588bd0d512a60859d992727491ae084dc12a8c84d91a779aa18b4dcdf0d538c324e90469aa17e2ccc91821aa4a8909990b12543486493a244c539d95026e71b3e21e4dc9192e21e232a99230a9af29b9de2f615e6589b9c6a3864cc395e60460ae66a85ccc93a42ec4d42ce9f992ad8c58b392e5cc5cc60af613f2bd5b19f2ecd50bea7219f61c9f8bd98b2bcab19f15e33e4fc7b56c1325f5392ecc539c2b69b95328e0c546431537064a1e2b6738ada6e4eb7a12e51d3f04fa6e28e9f9aa6f9721a50796642bc665733245cd871952a64fc2fd873c45ccbba6e6a9ea19639c17d5dc1724989756ca385f98f1722facaae6738664a39cea998a1d20b6248a39536b46b49b81dcc561cb70b5b0eb98c684296e1d2c3862b02bc97d17328e0ef2dc6f89f196a9b26649d617718754ca39aa0b728e6aae62325e856d17027dbf5cd6b14d5dc12e87aa62325cd473240c5b0eb99676fc5cd0f0c3ab69f866cbb13f3ac60d8b19b56d9f02bcc53ad4739cd7)
(br 154
(k 8 14 0xd499303a59f5dcc795619633e5bcd745c2bc5c85e4653ac6b96e0bf08d2ccd51d618b2f66a82acd550c6955b2e408d17b2e4af0579662e4e1354674d512a654ce95e3acc15cc2ee56d9f0655e46fccd8cdadeb99ae0e108913f25c4097a0af5dcb79732342f45ccb9254d76445ccbd86bab63322ee5ed8703e95eb98f0af2d482bde564c5242f2c3ab61d6a99732dcc939c19250d8702ad43325912e605f96f61cbbab615b325910bf13eb99ae0e73365ccc10b31ae27cc90a99ae6aa9278870865860cb9354648b59c21a55aca998362d610c1ac2292b58c1b166b8bb96b05d88b66cc59ceb98648c3b0227ed2af2878ad8ef17e30415e62d6116f2eece8adaf211a2e5733542e45785786655b5bce132d23)
(br 166
(k 8 13 0xd70a4b4a35ca50d52d64585197d3222fa2b6c8937704c508b08124262b2a2f21c235c6a8ab98a12a34a6286b9aa35a25490b2ab785bd490d5584bcb1a4e97b73c3b439c6697a17a708c08c7a6e48c2e6b695b39cc50a48c891a31e31eb99492f651b4a528c08a4b025ecc91c2b98bd864b02be866a467a85e45b4d2af60cac0b826a85bc9506aa6e39d8f095173645ad05f9cebd8c696f2f646873a4235a484c9654af1831915b4634c1af221eb5a7e2f2234b68708518709911da4a98b3342945e8c935c6a4e69aad2826cc912f3ac31a469aa22e6b8e13d428c28cd71a539cc50d49ad5cc2fd5b173644b08a1a4235a4856d65587)
(k 9 16 0xb13342e6598bf19615e4d8c39912e67599209b3242e66499670830e90992464b9043d993245dca392f0df324a3177064b0eb99720c928cf10a395319b30eb892132428e64864aa62a6b8a1eca9190cb1c29194a19a13e6b84f8f1035d936f454cb9b32c884fb0e6485e9c51912bc27257b4a1026b8192bdae661c4e448b22ca86f59154c272c38911871bd13961dc51e46097273815b7145e972654a99ce335233143842bc66cbd8f2385870d71732bcc9064b4a13a2f59943c385230528b1182b8887973246ccb2a33251cf106ba3206bb36878ab97b0d764d196f466d8d066cd743d990bf48d5305c4af1e44653f0e72e2c389106d3045e9726a86a8c38c8a7e39225ec38cab32b99920664af3845e9963243bc5f9aa919ea03c5873b4cd0b08b939c5e9ae1ae708708a1857b3a146b699a19a5e8bf0bc9965c89b9be35c2f2b699233a1c228ecd8c109f3256d0669c24a8a396219a97b2a528918b89922720478f24083cae2254af079274e70953043ac6f89b9da0c12e42e5873322de6b9ce3b8579c902bd37695e1060a6ec099368c56da715b66cbd95734a26ec0b7a61c1ce7584a9da26e6f89b93635d9970445c668d71da518978162409812bc4e992058b925793909d1824a8c08c15c4e70b109510212a204eb39c264649aeccb2a628918524e79d635c4bc6bb0e0bb9ae52b3264848ccc99637ce13d57d)))))
(br 118
(br 154
(k 8 15 0x2ee055b16739830f119b0bf09566da70c9224e756cb58cb4fc33d390c3a865bca995b041ab62b649a7e079324cf87391f25c25c32c2dc9718b1be45a7e47cbf060a7e67c4b956af85d93f1aa66da507962c64af25dc2742adc918215656c3558b1e57518b2b6b7a6e08b97e4dc73aaeb9862c2eac5aa64589b96f0af9aa324c1a7e11e25d532ac5d8a9af623e2e6a9ad6879720e70df1ce61d5316f0c119b12e3caea9b9724d850c5f8f11754dc50ce755c66c32537038cc123464860cc927d5f056cc967ce74fc31c6d8cb17213e64ae67582a65e92e13e2ae4b8539574dcc90eb1962cc9bae6172192ab93f0c589b324c8aa615336cbd43ce1)
(br 186
(k 9 15 0x384448c167415e1d64d992192708cd0c0887b3a50cc922549047aa6b8831627e5fada6756926e0eb5b43ac608b499a15657912648f12f461419d19d2250f3344dcbf1442d2878970bb39c5f97218e35ab49565386695e2dc31cb913719d16e26e47cab3345c89bb16878e708f23e5f8f215e1561a45249f13f19d4dca4b4e292bd99a7892a14928ec18a3b321490648bf1658513f28eccafe4e82e65a5991e49505242ad372547903c92a788c907904fa926485f92a4499a0c9286b888912a12a17155cc1b3a286d696d1e423c4a83c8d3b065a53717951d852e4d5026ecc95e0cd3c5711f427e34e9b85787339c39d7b1e415eb9875ab60af56d3f0578e65ed430691aa34e758cd4dcf1254254254e719209506326c4b9ce05d4dcab04995e28c4fc6153725c50ca3ae2648f25c98a12f2fc4dc97a1e0b92a62fc55a6e28e1569b84dd992923e8a38a999b5251f055a6ec5a1e3c8cd8cd9994dc4dd772862f656c9ba9221e97afa19e14338c38c7d3046285f9aa1711e427c2ac4f98b1e41e57b0a48d2188510bd3063092a0c15243482fc692f56d0b897b1e46a469314cd3c4a5)
(br 194
(k 8 15 0x5c81e41d626d9932422c5797a4284d88d2e5470c5064cc9214af0bd38425c0f63c8deb066a9729b85c8bd3321c2a392a031d3d1ce3252f67cb99530c88adb7a628c9af262c2bc2ecc50c9384c58d65cd371730d53c43ac5799223ecfa921721ce2be7596e1ce6d85c99e0c9384a71610e6384584709d61ce1c67890f5ec64d692bc5ccaf8f132d4758ca38f11ce4dc67ca3b3618ab4ab6336558c192f19b16922cc6b4e27c55b160a390a648c19e26596b0950b48b4ace2ccef05b48b62c5855b25c1cead8ab51cd50e71566284b8c508d5a4c90c932cb919f0a39e265867cb48a3b4a738428911967898a1792be428af996336314afa8e649d633e25c13e64abe1929b9c29f832c32d631c61c22ce5784a9e2b48628a55f42e55f51c1963845cad261c2e55f4fd1b)
(k 9 16 0x21e6659b10f5b4c8937172292c68a48950f1264af0f115ece82bcf15c43c58116315f335910af12a4887393726d3d064abe6e46657315e1e444a1e3244fcaf12226d870cb10a2cc608a994a2bcf113d6456d0c88a19e2b68956345b4c08b7981674c69720ab93f54c51c5799e7885c85ea727383ad3f32414a7887394358c50c3c4cf0e72e5571574dc28c578b94e57d315d502ccf13343c4d502153f5b4c91b926e5f4a50a50cc9aa468608ea1e2324855c409f922cc821599324593144fc1c2be84e57d2e50f1532ac5f8668b9044b329b8d50d52fc8d08d39c3326a8a5091334f10c535a66569255950cea8e50c7053714335251c675371692c651dc105cb5ab092a0f151cbb89f0e0ad29b8b094326e0b8a863c93712a5c9ce13758ca1a5e3329c98a19e17ab78528e71aa073982b8b8228d3f0bd14a17150ca3972ab862c15e6aa8ecc84297ab4814ae08cf6641647047109d2e4b48892f5395b42544ddc10995c42941f451c9f9692143a8b49aa294595b5950a18304a194ab88afa72b69371612558d0af14a314382878315392ae4fc60d694dc5a41225798a7392a12217b2bccf0a331412a5b50f1ce2729bb82112b497a0510f2e098b3ca0e1255cd2da1e2254bd7554d0678e71c23065a427ec5a1e3165f8644793c4cd254304304cd26e2c6b48e77040793425a49513706b1e4a509515f2fc254a3a1e4499a305994f5a5))))
(br 111
(br 115
(k 9 16 0x910598bba863b84dca75fca993218b4dc60d6d19750c2d25d44dca1aca3c94e2861371e4a75f48114327e13f28e3c94e4e98a1574d4c1a7e56c2c653b3e5349c9530a750c4d8a75fcca89b97d2dab48b4a7226ea9853a86408c39532d24b98a0ba92e26448893058d695f49b1532d22c6be91662a8e5885fcc50c54fc215830c90c504798ab1962cf97e26a2145b41ac5fa7e4dc4fd850c5a6e4fd651791d2a381024dab65ed353240c1b7eb696715b306bfa7e1694fd4d0811d60bdb7eb48d62d2ad8ad99ea18c996910219f5a57d19f1832fa4096f65460cc5afe9b89c8be93926c4e4bf9d62725f4bfab6232bd8286b690256c204790a1b7e56cc996711658ad2a398a0975a49f963045a7ead8b1858856cbd96262ad2a3851d9b19f62c58ca3ab69b9aa578bd8359aa13f26e3c8214a703588b3549a96656c0b492ea1937354a3936699621aa678bd82865a46b13f3a4bc90a579927084fd692420c9ad29b95327e2be34ab18b3ad22d2bda8ec2867d370fa4f4ad9430c9ad230ab184baa64f4851690852d240a7eb29751bf32e55ca9875a7e1934fc4fd631571b3336cb83189729d4319354c9b00be4d9021ed3f56c0be4d87b12115b594810c283c9024d8b4ab6bea6e2da07b2bd5b0c08b1b5a0f2b8afa15b2fade97b0b14e44fc9f614326b497d5d49b0c9936326b481024d8f22744cafa75a8e62832ea1826d4356c9719b316136ada6e0da60c56d8b4fc5d4478730ab25c5788315b1ec2ac5788f1062ea3daf61751b46159326c136bd93ea39aa0eb0972ad4326e326a989f89f92ead90f4d4b9)
(br 100
(k 9 17 0x1172be2ae2ca31431467ac6be8ba852aae314b1abe0428d32dabb842a2e4d85b5752ca5c8518af31453ad2a1825ca5025cb934cc38bb9875d54354c58c32c294a70bcaea614654c295b2949b0d6aea2eac297287856cc29672942e42e5e109913ac0857b3262afa1622e45ed8506696213e32cb95d45d4ab0b958d5f056cb1674b686656d11f0b959d852142bc5f43a9a636c2ea59cb917b2bc6d92e15e498a714616d2bc9f3140b95d5432ce286578e0814326ccd2c5995b427c64caf1aec29aab4a8e0d708f9365caa65acaf9434d419659cb908d2fc2e42e4cd0d559cab02dac8b5a5c459ca3b0a428674b15d42bc538a312627c5c9670af214c514717227c59cab0b925c136ad95e6a8ce8adb7e615655a4654d2826c6b8b93556d0d5614614c52ea8ca7e0b95e42421835245caf26644d7942bc2fca51172e458c5293f1832fc58cb9302bc8c594ec2855dcd50c214528ccaca5d4e90bb8d62ea5949b334db17ed389b2c5172ee0b95d4b4a8ead8adabe306d18c0b3613f56d7915b1d60d655b261361367584dab6a98ab86a86693eba977053aeab48abacaa182fc930bf36c2e4748bf2ac0e11d4d3aea354126528b490ac28909995949b03a9b653b16ce81565ca6a26a578b785dd9d6f4a685bd35654c694a14a0cd36ca394e2b662cb48ab2bc50c418908f662cb95d427c5d45a5870cd54cab02c44099a2949b03a99a539b62bd651f45f426c7b05885897d2ca4d9b615b25cbf1472fa1eca30ab9360da519267585a47b2bc2bc9f31537)
(br 112
(k 8 10 0x27229c598af0c708f166b496223426c538b333414ac19691aa169354ba8a5334ab097062d6960cab2e48d30a54ca389a88914e6daa64e454d752de5dcab224499162e49d0b125c5ac6796611e1aa598b92ad5f07a9721724e83a962be8b28614a71751d4b1036985166589aa26e10a4b859d3f0974dd85059cd510ac2a8e143594812e56934c2ac136588a519a316bba6e19e4dc4f9720cd12e558584790ba9569b9392e46444b89b26a58aa617b2a6528d516d0a50bc8f25a4d5614b903588f14e26d850d5664b151d0f)
(br 106
(k 8 13 0x12e36c2ad5f09fb4e28610e22c55a8e5c85caf627e08f4fcb92c6c88578559672e411626c5597232e59c1626288d56caf51c22462844a8e4d8af12e1364996213633c33a368368f25c4ab2e5435a4d30db15e1225584d8bf1661625584d8369852ac4f97216251caf5a4674b95d4b19695949f96916954c6145dd6562cab0b1abe54c3154724c27e0b960d7518b5a4ab27c60da5594b79750bf58c315690ab334db1e426ca38b4b0650cc58b29851b4459725585597e28e578af96646a6e11e2fc9b8b30558b1a7aa9827d3719d23e5e5534d4b904589f2e42e4ab18523433a4f8ce9672ad6951c24cd743c2c428e5889f3145f8578cf2cc2fcab03d8bd9632c5471b64d833cb305596616d28e36936067aeaa18b4a8eb896227a2248d3342864fca3b5a28eb68af855a7e2f613668cc1b7a16756d3f16958cc0a8ec28a18d29694fc2b62b660d852f6b4a8e605712e519)
(k 9 15 0x13f1ac5c96319927e67d6909b2b64b8a396918a2bc5d4b28c5334d31772a609b2ca6685798a1165fab609b2fc24c4b88d22c6986995606b2de2ea3c9972accd62d3704d98a30a4884889f98a2aeb297233e0a3b0a654b921569464204214af16215b47c9c9433d49a91a0458f2be98a1ea18a2e856d47235691570d69955b45ed851474f569214b914318a2cc06b29d430a751cb108d2bc172b48a391e5599a09e93554cb90ca97530a5ca8e0a9a6a4f4b90a551cb143c2e219b34cb8ad22d22bd473151933c5f41465f40c7294792fab28c897554c4fa6e1a62fd69143464c5026a3a8854dcbf1432d2187594c09572fa5a469d751631a75a5194dc0beab6d3a6e57c4fd692a65f98a1692ea14ec595730630e55d7d31460c56cb198369c294beaca18a23d912be0455f4459651e4594b18ea215371670ea9fad25f8b49567a96209111253826c3bad23a8149024d89108122cc50ba8ea2148934c2c6be89faea51c2242d29b8cea8e54c488bd89baca5398a698f217926c4dd6543cb10750f51961695d41e4f526cb12ac43ca5334db)))))
(br 181
(br 76
(k 8 12 0x5e461d9934a326346d28588d2a32778cc9a557d8517912f59d8d11927ea1835cb99924643243ac6b8a557c47c6ba32c2857c6bb0a30a2bd19355490c929252b4a2c458cbd1636146282bd433541a63c58131a7a86a9bd0bd0ef6158d1c1292d2a7ea6839a78a8633aab8af8559aa1ae8f95b3ac6082ad7f2bcc90d714315b2e55f34d3f11f09f67587192a18d3695213262aecc832478a42c0ae62ae2bd2305ccd747d0f4d426ac6858857b0e5f8b311b35caf9aa7888d92f0f557c5cb4a1e20af11b35c2bdbd3c4d564435c7183bcb934c634c10d52c455ccf1b68c82c67a8ef3543d4cf48d3d)
(br 83
(k 8 13 0x9f33a5dca533ccd1c205299a678e15b417533470870aca67a3e23e48c87870b2262d3503245e575334192a49ea29270aaea68679691e21c291a7a18b3c4a48baa1e978b28cfb362c6c3820ccf19ab48468cd06699eb48e10cd36cc91952d23c45a478aeab9838c758e15a4ab1732c60e30b12ca6699e11a70ad20cf1c23595e698334cf1d638c5a4db2ea8ca8605b99a7782d2b29e21ea64866956698eb1c617532a3ac5e875962315190b134cdb0cb1692dc64812ab4962594d33853f)
(br 139
(k 7 11 0x2fcb136c27c6d8bb95e09f35ccd3245a454d232be7084d44d59526a9e9432c46148d384a98286b49c2b29a60b188734cb111b1ae31c9f13d48cb99d214a31c254254b10b29662e6a499a0b32e6a195e19a254529352fc156a198a678578bf1772ca598678af314d31690c717ea9862aca13f54cb7047cb74fc9f35cf1)
(k 9 18 0x598c11de3d42344a8c10c12bc2eaa4935294f1057a7a3d412ab1a864d4b11191de5c82ea78a866289f87913f3bcb48334778af2544f43353f0af24c52ae2525190cd13543c43caf23427e8788c9de3d4ab02ad4331c2e6a19763140c1524cd16319aa1866a7e59811f2c53f334489960cf50c32d3f13e18a9795e13d46c46d4913d1ac1ad351355ccd73c43d45a49a9de919aa13e35c5289fb4a1a532a634ba92a35d190baa1eb985d51957c156668c518219a58ad26d86382c49f04f93532c9d065879274b707931d0f16523443c2cccd5a4e1049ab610f2becc89f09313eb8ada0db4fcbd85797b1773846649f242baa8621e1934fd9d2da5cc1b440b82485650878ccaca9f8665432e2baaa61995a49f8b993f5952f13f2d219a90a9a0d50ab93f2956d6940c72945b89f35c57973594236a69ea28616e9f90f19e4bc2dc52874956a9aeaa483bc7897354c918609490b9275572860ef2742750f1e22bd3f4d4c905a4ab9634f43bcb1a861433bc5255714d27ab4963334578b19693d443c5e8f535c50c579350f52ca1665899a24420c2ccb129450c9a8a525413e328b194a4d4c10528f550c4a9352f414d484b49752caa1953314f133cb48872c45d8b317533c69833cd310e2864f9722f24f4a49432bc5a4b995609f25e57a1e2ae50c21c49a7e2b62b6919432bc4e82bd3f2ae4884fd192944fc4fd191a648ccd3bc4fc25e4f93f15e5f859cada7e658c50a193f334b33c450c5a4b19e202dcadb468d9e29f8a9a1e6b8524a196325e16232649a7e7889f9a62c64d5233d4d515b09f0b116e9f89f97e8c97313f1622fc4fcd757c2329f95627e6986089d43cdb024d3f0b12dd5f06593a27c27e6996225e5786e41e4354b2b322559131a102d2a7e61cc084fd1f292ba96e878598a1962b4867887943067a86b49a655858cd326a32d233848b))))
(br 139
(br 112
(k 9 16 0x2fa5e93f16e136b48b49626d825d5f0a511a5dd7d26e3322da25cbd5a44bca3b4a2a65a49bb2a0855a45a53f25e2d2a98b99635245a5376144bc9b95f19917ab4865865ad228e524b9a365ec9f5d45dd353242bebd97317558c2e4793225a42d2c2b2a4289b973145a51855a460c4dcb9b0aca92a17a2d24aaea17b0458f25cabe34a645734d4b113712a15f32cbda6a33cb48162a1ad2baaee1a52f632abe92a27e1614fc58d3762c4fd1b1391bf51d7b6148d026ec5a7e2dd851852e4116c296211f5a49505ea6e1854fc5b84d962b4aeaa98a195326e30ab4846cb319616f4dca996926cbd0b4b3a4f4cd08d1732d2d68b4b265e4b9594d30b792a3d44e42d269a8e28eb1b0a2fe2feaba6a19e62c4d84b8c2a8e5784a8b4b0a4d4d3064d852947a97526a3c8b38b3af611f15ea393d32c2b69e99e46867d391362bc9a9371edbf18502e469ad24aa7a1b6b18b4aea4d44dc1629aabe33eb3a72d6832d6d30a4dc31c5cd574d57716916f4f433c6597f61413665aeaa9a460af33c5cc67ab62cc34cb104d4b956cc9051ab65e88b0af1921352fa64ab64d83583288509f9352bc2a660d3f34c5f0c7a86be9360b114e2ccd313533c8b62ce7)
(br 116
(k 8 16 0xb195b2369198e2ac15f2c64fc8b13658848a3611f4e42144aa7e5585944fc9c92ac58b1af65b9a609a88522cd315646cbf0c2b024d4c91632b64dc50d392b64fce709c9ceb989f92e1625f87393f2ac2ac39d5b4dcc505f8499cead858ce72fa4d8ab2366482145ccc512a9c83144aa865bcb393d0b151d7b0b28a191ab1855a7ec5858855ae68d9a65785d4bd0c911b1365297e09b2fc31d5b2dc3165b9a617e46cab3346d8ad82dd5b61c56d7d0b72b63244fabe2b609b56d3513f254e704587b58d730609ce324db0b98a3b0a648d346cd7)
(br 115
(k 8 14 0x6b2d22d25997a0bb16d30a4d90a09b56c61d433265ccb7a6a2864d57b32407b50cbd085324cf15b30433c50c5f428640b2a33d631432c6a6b162ce50d7b01ec1ec9113ebd99e0d2205954e450d5b27e628c98b3b0e18a4fca993f34d932acb78b29a558c18abe93627255cb1b3e30e5bc4e4d35cc2e6b396516d09d0811563cafa62867895025c7b5f45f4bb3142bcb48c78cf58d6550c59d3d064a8655d355ec50c25d7d19f0c509750d7d2ce5d89b9692ac57cb78cf4f41a64d8ab4d434c9a84f98a64d3f62c50cb48629934fd5b2e40952ca5d457cc52ec8133e2ea5a4314314409169f845aa6c59730bd09f9722f4594c5204b497356cd7)
(k 9 17 0xbaaa658c2a64488d8c2ab646ad21475a49f3243255f16506285d8bf8c533e62c975945f4629634bd3707917a1373152f2fc27eb485d8bf0bf2d212a2758b1cc28c25d6926c22c5dac69b85f87915726c26d6913d14d5a58b2c69196207316926cb1962649ea13f4646444dc26d6d0795349ea4618a2e2ba963464b10589360a6ac65889b3144a9a62865cc29c6289f9569b84f4d32e6b489b858d375fccfa46b2851c9f87a8de4d9920b295614326d692c69ba5e669b60b15b46549505592aba85884d8b35b427e588ab29d650ab14e62846c50c9b2c446c27e8f9431432549b08db0a5991a0a3af6254b398b13f26e4d9622ac2343a8853259503a8ba92a10a5f9622362cc5ec2358b26cbd0b1325690b11392ca27e55b2a6295e058ca71942ac8f2945d4b31751a55249515b2da2f65d543143102be8d6a9a62854cc512a535950a1ada2e662aca185214b125e2942daa19791ed7b12322c58c5e54746c2f2a1859d7b059543204ab0caaf625e55ae69c8bd97313ea398a23e2e6c588d9351762acbaa86156b394925451d5b11b16550cb32bc286ba83d8bb55c50caf0bda8662cad9490bb316abb0e2b662d6915b059ae661d430c9525633d4cf0af12a2cc28ca38af13e2a69c98a12a5d8236a4b324d4a398214d234524a512a15b29427c9551c2a6ad8a99872be9f8a9a726288d9651654fc56d4726a6096e2b646c6149a8d3306468c28b68c3aeaad89fb16a982951b27cc935cf1))))
(br 188
(br 69
(k 9 18 0x6a8a49ae0f27084dca38f25c85c93a1e25e8a189baa609baa6b28695375d44dd7d29a5e8694ba97a17aa9a8e28654d710e717554d4955c19e78819e91b0a57c3c57517d64c48d5751c2fe2ea304244d533cf15251b0a48d357c15634a3345d4ab9826d8ca9b86946548c1ae314244d517a329ce0a19a60bf36c2ca6d98a172718d34dc15e34d3748c73b0e0e72bc35439cc51ea5889b94a077a6e26e57cd33540d34dcef48cb95d4791871ea2957d058b0a0588c550ccf61c5e84dc35d47614d506aa8654c9bb1a17a26e50cb114306b8f25289d17a6aaea78a421722b61aea9a1e1a65585c8694c8ab61c6a9a1e033ed2972ad849b16af95334c56cc59534dc57ca9a3217556cbf86babe1aea98a9b16789aa1751e45399a30a162ba98a30a488c29822f5190bfa3254c4658b2ac2a68c88cab65f8ca9531c26980f262a6ec88ad8b10b717a6b85e8c154d0f2be6d86b8d28af0d717aba8244d517a70b161822f467cc528e758c58e115ec999b05b8bf3542fc6b97a1822fc759621622dc6b8264d70f24d8af3142f4589c2ad9ce9f839c39ccf2864bcc50db19e3c466d2325e7a82f4d698a9b823223e9186aa1eb089199b0e75f43c4b997d33d9351c66cdc878b269f8738db4dc1b69ba5ec285fc33e738c569d3719e48c2fe9baa61b6a185f8e74bc34e9b86d8e76953f5944dc36c70a1e0e11e41e4709626987a8db1c29180af314b11e4e717305f9b61d673a6e43c918af92326e43c0f2629ce1725ea8edc8614b11aa2f435c9d0538bd33c9194a789195d563)
(k 9 16 0xaf12f0ba99aa39de14a3341843e972748699ea64823669a861771bc69a868d8b1a5e18a336baa8e236c58528e312150cab33411b50c314c2a8e5888d94a28e7195e28e1a6b18a3aae7a99e0b18b1a7eb2a6e0972c4f505c4a51228c8b29a60679a63c85d563464b133426e589192f43344d826e9f99a19ab194a649b607d324324c516218a5e8a18c5a7e9a82f543055a8e18b4dc79163079485431654fc27e5598216e4898a2863369fa6a5c8588ab8b9a6e4fcd2947079644b921427e51c2bc67d3f17358ca689fa860e6a3962629d67384284e992060cc967cbf9b63ac6958b4dc1969f93728e8789a93f5bc43cbb8b12ca17a73aae2920a519ed2b0a6340a5525e15d4beac614a1ce48c6506543c1943a89d18558c294713258138417a295a50ab982628294f548437a18ac0a8e19e48d6315f48cd7464e6871abe5f54746c46d53064ac65252f078b0209792367d9358d370e1a322b6c38d739c648bd1aa28c3549b9721aa2e4528bd305a51a51a5354f14fd8514913f13f58c5ecb1a921e2a9b0a2fa324f56342920a346d813245e8ea8c897a2364fcaf0c0baa7a9aa654192c0b0a17a62a9a2ae30a2b63acbd4dc784788e0b0e9f836836c73ac655c39d3f50c07a99eb193f50cbd05cb5a1725ea6ed2869473a7e1aa3240fad2982b1a9216735a163644bd50cc289ba5ec0830e9b95725ed28b1afa90aca090a6e48da53223243366d90f0b957d3f4d499))
(br 83
(br 202
(k 9 16 0xd30e958cab93f2860cd3bc34ce951c0d69b9473d415e78887862848d8b4f4f158c19b2945cc950af314f151c1162acd350c51c97833669a86c58873bc58c27ab1a4605895e788cd9a6a389ea5e7a99e0b10448a32c58b4dc62c2c69b93f1f41021d537314c9031cb11910d3ad2b297d315373ac28e1623244aa86b4813e6498f50ca3ae60c95a4ab0c948c664294c90c918a5f4c5a42255373342444dc488813141375a49f9d6588c9464db05591a19e4bc614b0a8e87818419ea18a3a3e5892a16d51c255852c687afa1022864a84288d6156905889d36c5c86d9a62d2668a391a9b8294cb19a2e415ea393d33c55c47d631ec1729e9376b52305299e07535a6da6e534c28ab9374d42865a4db4fc664cd98551cc93841a646809faca3d8fa2a8a193a6486790a13622c5f92a2ca9b9231434bc2dabda8e2d29c93f20417d4e44fd19204255691a42049113f28e4dca197b2c4c507d0992ec2548b0b1314c106991a31627a7489b9432ec50ccf21418c2f89b92f58c66c4094712e4d8cd8f609b51c0c6578978f626d435ec5a49084fa6e12e10ab4936c598a07a1a61a64090a5589f83e88d4dc5ecb9a869a97211612a10ab484291a274d304291a5c8c59927080815d5371635cc2c69bad22e6b78a19992e2ab94d09110250d3902eb0e58ccd8df88162c5fd834fc58c4e89cae65bc5b57b51cc53ace7)
(k 8 14 0x14966d6333c19eaba362ee23e384bf8db17f0d347d3926c584595730b90db334748589c22ca73a7ab1a460eb0baa326d8a48db1d6314e760c30a2c29a8cd9a75d4628ba8c55b4e762d3f0ab18b63cd9b3e3149b1d634ec5aca0314bf69c2fd7f595631692de5a4bfb4e23d630eb1692fd7319d2c6c196218b26c63d7327cdb0c5956bb8c584d96f0b2afeb18b7b166d8af48d370459631c211a57b363165585a53f26a146c78cf18f1924f8448ba9c219a4fb366d833cab1d20ab34cef1c63ac156ba9c2bb89f855a6a08516d1e4ab0ef5f4c504e4632ecaf0628c92bc9b04da6a7082acc51b6759cea189f8ef17318b2c6322a19e208315678af6678a182ed4305f2da4d98a4f422c194c91432f66295e738878609ce12a5d8ab38c12eb989bb1618b5cc2e6b4a6e6687aac66d8b48db17343c13663817d732c6324db4dc62ce73852f))
(k 9 15 0x6b16626cc905597b1769789b93d48cd5123286678254bd1373542c69b8f14bce30ab3a41562ce5bd8b4fcb982ed675ec4f44dac62cead84e4b313d26d230608bd2546aa867382ac5f15e2449315b26c57c919166a8558d33244bc5f464a8667819ea19a613e33d0f26e0d534c9b956718649813a456c55cc0a7a27aa992f17d16721462a7234a18abea867397208b3541aa7899e2326d82ec9739c36d7319d27a4d4a1aa62be13666ce716505e93673ab62b62044596e16e57c738af93e31ab293536d3f0cf0cf3551f0b701766aa7a7899e13f464a98bf2ca6da366b82fc081645652fa62855d7d3053713f4644dd5325ec58d712f47ca18afa7e2c6c58c554ca48595374bc4bc4fa861535953f664314594afa7e604e930617750c628db09354d5732455c15b0d6c8a6e5f4bf12f044a6a2c6c28ce8c55953715315f27d43324bd0315654fc5954917d18aa19ce758ab857a5e16e13eafa7e08f16e2cc57a461365586497269834c534850d31e4c93144bc274931662ac1265f9231664b82acbf2bc236a992316609724cb912111e5589195e698498ab16315e919766a824d5f13f2dcd70bb99b3c4a689cabe17d66c2c65e9e23241a690956a1866d4355c3c5530cc8a197a11ebd9e29785d95b0d319b2ce2ce46841ab65e8c54e412a6a8b19729ea466785d82cac898a4b89b99527a08f18a9b8970c55ccb3b2206b4dc594c51e4bf02feb2a6e4bcbf5f42ec58cb7939314194bd48c19e6283c8c52fc5b8679532f4d308d96525c5584b93e2865d8d313f28cc936cf5))))))))))
(br 122
(br 177
(br 160
(br 158
(k 8 14 0x1712658f08b20457d6b18b4bc5c463cc391a1cf5c4ba961204594d68b491a5858b48c5c4b497551c116316659022e24c862d8f50c9786596d2de5d547654264284b78378992c2b39a6161234ba86c4815c44ca8e4bcc30679be2ea28e678b735ca50eb31e40b1661d992356532a1236656912331e65575022cb520411e5a932214594478b2de9b532a51c8d5c462cba92a37ccf0b8a5e1864a8255690a55c4a10a117e919b6588162b3a465a42fca38788d32644685794ab88b292f18b48c2c4594de932b884bc2c444a462ce2fca56657516431cb48618cf861879294d0aea246b4b32508ba8baa6ea48b08da9990afb6ac598f5a41231e5d511225e31e65d23186cc83c889644186cc942ba92a6a82ea5985a4c3284528da09bb622466c5ad5841b648dad31eb48644d8b360c26daea4a85d537524e1)
(br 182
(k 8 13 0x3846796a354648658b32465286795a1aa1aa17123c37a47ace081215ad0bd5d4cf3c430c37ccb1c212229c48cf128e458bb23ccf03897ab496a1ad3c4b48d5324b106a96e244d50912f45886b99237d171860d59368baa60b556ccf09109d7042f42f56734d232fc2ec1164489106a859d532f48f2742ca368b7050c6f244bd2b4539a613a1232f4b384795a4897e15a0f22eca50c729cc902ce5e9225f969192589b60b118b0c269431c224eb316f0992e09950af33c136759712d52f)
(br 166
(k 7 13 0x10264b5a1ad2c49504897e36a6b4c8a465e8d3224489e26b436c952c4644990951625286d8ba9aa508618d30a115e32d233843162ecaf14a284c90bb08b16134c578b08509625da46196a993f0c70fe2bc6ac8b4bcbd59c0bd645673162ce285ad0d735a35ac585f5b10b10cf2f58959d1756c624baa920a51766787057d1ad5a4b10284bd2c434c955d42bc75a5e0bb09b34cbd0ba995284b136d43)
(br 178
(k 7 12 0x6444bdaf1912dc306644beb826d8644bf0b722e39e4fc16e8bb4e5f85fa46bcab61996449186d8bd36cbf19222e48c6db521922f4b4afa1a636cb74dc48d7962c22e4dc9197e35a2f2489b6362c885faea4bd730cf0bd16217d33c648bb2b4db0d519e3ac26cdb4bc36c2d4b10db2f236a67b2617abeaeaa188b88b05f9b160da90ad64c4fc6d9372dc1926d8b75d549)
(k 9 17 0x35c678d30e12d46d86a8b52fc2dc2ed933240d3254d51b6116528174d31125e82f4db384116678459c219e5296a0c791667810251cb59166796a58852897936648354da8c2654bc83ad2f22e36c3a66d86d8e14bd9566436c6b4b117135457c176af9b65ead250a8612617e324b116e2f416e639c21c2324d30af1362ecc59aa077599644a108b142a185096e0d30b117a5f9160bb23cd68bf16e50b166da6e04595e3c86a85f92a5885893a35a648ca848cc319e116708c90b12ddad2d43842548306d902698c90cf0c20d2b48b72fcbd58409534c254cf48c18617a1be61a8e2ec2942bc5a8bd14a4a99e4bc16a3c4cf1be3545d96212333cbf66c8b05e88b1129189194a13a0f245a8e6583c4658df14734c618bf25e458bb6ac6f417658b6a6e46f9951236b419612a67a46b0b161c20de2dc5d93a246568b10b492a3545e8a99953564e97e0f2528c906b4796d436a5e8dab5ab482ece9b6a35aea854db5775990c795366591284db59c16938448cbf2d438462cdb2f436cc9059a4662cb10df2460db1becc96928436c63cbf35d5b06d99e1b62f5170b89b6a3af21b63329197528eb98618df1962e2678ad8cb0e79612542ec1e42cc8d22c2ec5a4952d4b133c5f84a8bb9cf0cf584b50bf31e5dcad16917e584bd34d230a10bd1420d8962e093a0bf2c4bb48cdb0952d45b856c952bce117a3245d8bf0c3ab62fcd70a136c2d4df45d670a1316324254e11be3122dee0850b5e17e68c6adad62cdb4dc45c0b566c5d92a6782ec23cb391612a7099e37cb105ea2e07092a2948b0b12ecb599e16264aea06991e5bc6797a14a648648c797633cb10e12b4db50c12a2c48b0deb16b3807b2bceb0eb31d432ce6482842854303f942b398e2ce34a2f4a1274db4bd7d)))))
(br 145
(k 9 16 0x6791f0b123e33c7048f95e11a0cf2bca50af26454a9ab38be96730a36c2bc23ccf2debaac21612b62b6c28ba8cd5b45f4b6ace4597b0ba9aa1aa169354b695eb38ad97317558423c53b0a162b69c22ce669862da23cb385399e584db45c2d4b68ad8e11926986794e19a5b8cb069ad22d2584549713342a56d0ad9672546b454ac2102b68b0ae2ba8b0a42618648479862de538cf36d950cf1a6186be86986ab0a90817ab398633cb116136c16e33e4584798629cdb07099630c6a8618a719e6d962b68698294af30c6786a86aac2908708459aa5886795f2de274db5d579023431645aa6678bf2d4594a999a2a629c54c991532e42c2a98a7384d31b63542ce6b454a9a2ceb88678af2de136d7a8e034cdb23d8b19613a59abe18b1b359d6f0b3a9ad78bb23c5bcbf15e33da71af2decb8a6b3e382372b384db5ea38d695316f664b68a75fd9530c56c4585a83c58b22c59d5b33c1aa4596e06192a6a95f2ec23c2cc4d8a130c354af14e2dccd0b395e1861864589b2d457cb30af16a5b86194e708264bb3160a699ec598f19f66c8b0d526c2855b34c19e58823ca12be6185094e6db0e14209314e2a645b162be5999e18666c2d5533846045a5c118b186909aab5a7a13d3845398708f30e6d85391715b61cb70db2ec1366a8d32fd3716706191ec3837b2a30a2a65e9655e415b2a645b0e2ce3165b53d2d42ca4844a96aca8db0b39e2bc99e05eaf26d89e8db654cb0a7165090b0a59c54d3d13d2b6b296a1165399e06933c36c995e42b65a8ad9725b8b684596d5e4594a69325e8ca84689912a12ab099e2ae0bd6156712a8f8c5abe619a62ee4f4a686986154d2da619830a71a6167534a99869e8539b6c38ad8316b08c32d450a7a36d9518518536d7938539)
(br 155
(k 7 10 0xa4834d471922ca17ecdaaeca9b61423243544f42dd6536cbeb0e4c82dc9b19a4bc1a6a994709b0b156cc596e4bce12d431c54cb28bf5f4a997d5a4a131413640aca568a93357d2ca62c9e96913d284b136c2a65f8c2a8e185284628b136cd537c62ca997e3846faca5f45a47086a9beba8a19651435d4db054cbf354a18db5842dca18db52517)
(br 105
(k 9 17 0x13d0930b984aafa3d8242beab649805d2557d1ec57c932ecb50b512112abead62ce0bb57d3d2645e42657d0b363c5f45f4c398f66cb52d64599e0b2afa2cab49be15a4c8af8992842ca4c96b2ecdb0bcaea2ea619210c359c33cdb1850c904792a29ccf2e49b3345789d12a6184e86797a6dac22e22856717135a33e6b4db2ceb6afa19b23c29ccf16b19b2e656cc314e579e216a0d696a458c325453829cdb09e9360b926d610db68cc304a9166791e17a11e254c314e2f26156b2bc089334334b91ad2846d1c115eb38508db6141429e9852b659d7137c11a24cdf11e0cd37c9b16736c5dd9511629d8f5a40c32b4508b736c16e6daf232c4f4a1ad6afa8e1956c49b66d2112aad9862b6bc96d2f6be816a5e5ad56cbdae618612a619936b4255b10c36255b0cf1862ce7084a8bd2d59b17514e2dd7b5a42dc32ac797728e6782cec2a8e619654e4af85d57932a5b45953955c2f4a38508385471aa4a8bf1a3334c353411605aafa908be8cd22d9b05aa42c7890aee18f2ca51c2ed772d57533cafa868f830a196b384d8b55b56951d530c1ad219b0579be6aad2a3824c5bad2a98b3ae62d6af82f45f9162dcb58b48bf37c594a736d3f)
(br 120
(k 9 16 0x16528e17ea48a992a2be2bea38afa7a2fcc30a497e648a392f17e30c5e826cb125e30cb73ac0b14fcb702e65793a22cc351ccb02924d96a468a70b289b4fca39531928b8b1051ca14bcc317a668ad8c915b2ce19a2d5492f22f2be88b2b65886b4955d4a484aacec28669675342f653822caf962cf84596b32a5e575057b36b3adaa38cd82da45b36a3aa60bd1212d5650b551c2fd6d0c49475e5674e43025d445b3657c6bc5b4ba98166cb10578a766ccd4f40c5ad62c53d54c4f5470c3845986b3a9a9780af66cb98f661d7b0830b524d5b1871e32e6c583145e8b567c62c2f2beb4e5781df5b58f29a2da2da58afada82f57d18f2fab6b3ec3b3645867d9b13d1625dd871790da8aa1acb557cb997627a5942cc4aafa2ca2ea5f49504191a5799a10645ad6a199e2a64fc336678cb51c9789e8594bf15e9797926431c598bb022ccb51caf051caf4f451ca191632622c9933c24c9797e28e61cb75ac176ad9572a616d23caf8b295e2da1662bc6f0af5ac30e4594a14ab999e14a2844a89b31d431492be54cb70d38b5acaa497e17e15b2dd734fc2dc08b23c57b362eab999ea3a2e1362be8d852aa616e5ac50a7a292ab89ea9a35e33c47832d9b1bcafa8e14257c22c4da9a51d2f30cd5)
(k 8 19 0x19e08b0a10a159cdf36cc78930ad54cb584985795b35424cdf0a10b12a4db45d3f0b591b1426d8cf1869e845c5b86199aa4845d6d4fc9c830c62cdb4bd3d16b17637c5249e94713d37cc30c596b50c2c54733c2f65accf1be286be86394916237c931ae2926189796e1495ad3d384b513d1b6070aeaa1870a7a37cb52855f0ada7e47c36cc79752d4c296d2ce36d470db29c19a8f986d782a5af14e30d4d0cf13f36d430cd27e14e6d8588578cf3346d82bd1f30c334a751d9b0a396e13267841a2e36c28e19a9f9b65382bd4723e61ae629a35451ccf0c736d2f06b06da7e1b697ae65f86d9492ae54c19e669671b64bd4361c36c52547061a8eb687596d4bc2dc658759662d65fa7e16635c6d86692f09336cc70db2ed4357cc9))))))
(br 182
(br 160
(k 9 16 0x1961926d82b4db2d669b2635654d8b0c5ade37664d5360c2f2b58c595b60c60c6acc1ad62d6ad97e3165acd367c3162fd1725e35656d831c11676ad6b61c1aa16e5297e3843ac294bf3245183c8b71926d860cd518b36c5197a2e207516a36cc920432c60cd51b65e962d2836c354b70488b388f6acdb2f4970b71b63265e9a60bd35478962032c912f4db1832d656cca953354bf06d97e32c30e378b38c2ce8b5830b06598529ae0b72c230869aa6c58a7325c90649b616e04e90e6997a2fc35cc58e12d417ece97931658aa608116aa998b2cecaaea0cf1a670835a5f8da1b61b66b5c12246b4ad324588b5025cd315e4481c4c91670ad136698cf98f22c9f9126d84fcdb28c15e6497e13f35ca1868df10b76e457ca984da8e6d862d3f28e1834fca39b650de12241b631c6fca3116a986da8e568372458a31c46e46d912b3aea28616a0ea57a8e15e3543aa461969f826cab36c33c6d859cdb5d49f8d20db24651c97097116558af16a449625ead231e5dc6bd670c935a0ad30c64c6b967324810b55245e95e19616635cc90d52fd3f12f1aa30c30c4f9ae2921865e9c2c38408b78bc9c161c4bd930bf35cb39920811e4df2c452840a5e5bc58afa294b50af3242c58730c35c35cc92f40c21e4c317a2462c4246c9ace658d73842dee09672a66ab7a162322b082fdab1465e8708c9525a50c91862ce5e9610df0b53846a8d70bd3245faa604096259c6b98615335cc90bd385ad06f8e115335cb515a2ce54cd50d9ace64a92baa66056cc314719b28e67867a462dd6725e4096a36c18624656b5a18e528b538408f2f262cdb4fce08cf8698c59b6d598759c36c5f92f33c36c979330b39b660d3f286518a383895a33a69436dad225692f539)
(br 105
(k 9 17 0x16730eada7291891aae19b33cb5a862f2a985b96b4fc0ab19ab484d9b62d2baaf2a38489531472245f4ab9650915dc2f56930e48c5f92608748cbbaae50d3909354c286af8af90232aa9a7a2d6a484097717aa399e27e0e2b4850cb495721c21d3927e08754d4759c2a6ca8409236b53d38415648c4fc8726c499925a8668c49b619a5a5770a39b69c93d2922e69f94e1362bc09b51cb921c498538a39692b41a455c815f4cf057c272af902678348d55a54302ce5c9aab4a8e5582ad4713f0ab5d42cea3ad2438afa7a28ebe9c20b296950c286b4aa613654d472b41a49d04da8e5385697e6d9be0b4abe9189d16a0b756cb382e58b0cf0bd2fd570bf06d902628438bf2e45dc4d8bf1b6568274c515ab3ab691a725345f4afa9216748caf94954c33e33eaba4657c55d7d02465f48f68cbca36b78ab8b38db2744b89b5ec10259cbc8bd48c6155f5d42ce3c46daf69c808f1d479116324e095a16736d85047c9715ab393d2e42b4bd5a436d7351cc3)
(br 145
(k 9 17 0xb1324614e08f21aa2fe3246a95e16630d870d5322ba99a0792ea274779aa13a116669960ba8f24e86a8ba8f222ccd30d530a30bd2c418b5fc7f54ce105ea660b48af266b3859ccf9752c579384cb0548af5a425cb38b393a11e5a96230a0b95a4479330b491ebdace3c857857ad25bccd1950bd32cad99b2d270ace17abd9ad05ead2c2aea6185a4cb04d8ba99659d330cb22cb10bd156668b707913a619aa2ea59c32aba99a1575d455d9f2ce4599e2ce34666cc0b3e5d433e568cd90e31421c8f16926d1715716926ca709d0bc93e4b84b89f5a410e3cade16219f68c9723cc336d4715f0d1abe274a39861c23346d8d562c316a9b822cc28ec099f33263428ed1ade61c33c619e2b38708d514e0db57c6ab161721662e46aace0ea668384752c4c35a42cc478b498732a384cf2d53d15b15b61c2d456caf84588f59d8730c17a788b55e42a4a387915f17e23c56ca398a28e569860c78f2ab94e6d859c59d3332c55ca709d13d57c08b5a4a9047a8e4eace2ce5798633c18656d670c34f4b538539)
(br 120
(k 8 17 0xa985f8448af90266a7e09f3354709c8cdaa62ae292a9828c814ccb5055c21d75204b551cd709d2c42c41169989b13328e4790266986032d534cc9c9d65e82be1792dd532d432d6b14e9f94d0b550c3ad4715328e15a6184fc4489b33461858a8e187535830cd54c10e19a42ad630ca997e759674cc5248b82fd3f54c1468ba862b61462fd5316b27e54c9f4cc294b38b599aa380f25f8a34ccc335cc919327e32651c2fcab0d754cb3a6613e61c19154d3f1534cc8b058916a3af229227e5989d167294578a9b2a5a4b295f09b54c22d6b4fc4fd4d13f55c2ae9f8b5a9256ca997b4ccbf05fa6617ea49762925a4c70af0872dd4745c274266b585d4792954927a19a11e3ca8e619aa0b55aca98588224cd2f219a21cb5116ba96751c9e8116ad96a51d391872725a433661d211872c42c5691568b845ad61021262a8af0915e4b5823cb161c1534859b2d22c4b998722cb550ccf)
(k 9 13 0x6b8b70d745c1ae27ca332c0e6589b610651c42851c7935c548b10bf1b68baae16136cc586daae27ea494e28e61825cd50bf2d6ab94d2eab5a926693e17e335770eb17e50cab0cb0419ae66a8e0bf25cc314d14d30d2f0cb0c335ca34cc63c6d8355171aead9390b10b116e6a8588d554c13e548bc97317956cca98308b54cb39626da7e1752ce5a8db1171175d5530c2a2e1b635ca90d72d445c29ccd0972ce6195e6b8bd1aa402bc8b3b0a6557551c45c45d8711728ebaaae15e61c28e5eaea1522bc2a57530c5d4a75342e6a9860ca999656c56cb99ae8b8ad8ca9d63065cccb51c19a589b61962e662cdb29d3f325690c325e2ca54c6aa7e29a1aeb49570d55243545b8cd15b35c27a488a90732c4db0b119ab4a7e8b85d56919f2d211232d750c73843553f0398d5186b49b613f2a44f9ae8b9921962b64e48114a55867962a18b393d30c1864e8b39ad30abaa8e17e9f832ca517527c27d8709e93a2d632d3f2dc28eba865a7e274a997a0a54f49c83c97551cc31691674fc55ca993f5d4c935c2044fc2a4832d22149f3349799219258827ca399254c9796e2d219a9f9532724bc5d5432f4eb02a56950ca382ad6718651c97a7205eace4bd392742b6a195727aba82ce3d9ae9f851cc346ce12d55f)))))
(br 187
(br 186
(k 8 14 0x5a8ab57c9b9235845f430c6aa46a382ad67754a089d35523075a8e9b85e94150d6105fb5e5041aa6f8eb4dcbf83326fa82b3aa617a48d5b4cc3ac6f8d4a8617aada9a5acd50d730c67ace2cc5d8b3986a08204cf0c3504b51412fc2fcc99920d79026784085a9c2a083ad993257d14334c50d3752445c48c30cd32d6a395318757d1b1471e22d622e0cd33d6b2fa78834ccf61d4908b976af86993348c6bcbe86597d5846645d8eb50c674a117d62d4155c54c91835c4a96a1836c42f4d330c6f94106549530ca08559be32d670c32cebfa8e06f8b598e2ed4135435cb501ecd70a124cb53842c42f4b50bb0952acf133c2824a8a39aa18b2d49317d33216a5e9c20d56642d4bd5acd305a86a282a98a9a2e0cf45cca94168457c1425ea82758d68bd1b55c58705e9526656b3254319529a0bf3551715337c66454d8b5043bc7585a9a637d430b50d537d474dd69)
(k 9 18 0x4849b8a3a660f11a548d5b0f151c0e130d2330eb0a7213316635cf126e34c708598999ae5a8c952406bac209f5a4eb3246f8d30c70ab59ce11692ae02ecb5235210b391a0e24aad2264d333d430c924246c484d3069a42ab8d79722d45e850dc33343565597b59c2ce3892a698b59211672f61bea1b8657830c30caf59d1b0e69612f25a8df63d6951c1e210259caf96a61855c4ccbf3ac664ab9ae64855c204b53c46499e3845ec67d5702344849933c498ab2d470a864dcd35242fcc8832ce11ae1d635d9f1490c89866b97e4bc35c61ace1493222b6b39866fa6605ea8eb38b3a86b4a82be81a6be8325674cc34d57524b88d696726eb4b1a2e256ca982b6c89235c44e85cd7161c1bea182fc6fae2ad9a6ab8af834c30d234e4b7891a66ad85f4d350ca3af20e108d28e2aec89866982666aaa60bf355571913852302fcdf35469a6e06797e1c291aaebe81d62fd8755cc95841e299a929a80d333c34cc30c51412425e8df96a9182e42bcc348d6712317e61cb74e55b25e12358458469a6a0d34d42fd2356c1232fd5b50557070a729b88d99917d102324b59bb0c95a4cd045d1b335ad0cd8ab4e43c57b59c97a861874bc9ba92b2859c9bad2282be98517d5ec385390cd17e17e8f9392864dcb78758d70c90ab13e758d52fc1ae3ac9f1561e26199a99819ad78bd282a18cf98335a9b89b97b2a657c8fb22b492f61c17e33e8b8a1a3e08751c648bf59d690b3ad2a086a8e116919a6f96f4dc1875cc5cceb32456ca11372ac4dcbf0a498f5bc1c2a4b0ea0a665788f8bf2ce26e18b4dc9517b14219a5e85ecc32554716750d690a70a717d2fd1f55cd3167064aceb49732be286334f146d4d))
(br 207
(br 171
(k 9 15 0x524bb27e4cc2863d91b2d6af85d8df1495ad9b0d52d64cd8f0bf29227eaf93760c10e57cb51bea094311646cad96b34c21ccb0cb08f1362d6439a66a829ccd0a48ca9415848716163cb894935c6593e2c575325470d31491755045ac4fae69987885e4b59e2a4a362822fa5d4971e22d266cb588fab669a8e2ea46d5f30c2e619a6493e176176c5abe1aa2ec3251b14927ab598e13f25c3249f09e92e59ce132c5d431c6184f59962d4130e18b504b5ad26f84d84e9835e49f17609d2ec870871cc1ac8f906192306bc9362d6459aa0df1924d85299622cc32fd1716b17317530eb5a2e0ba9764183c5752e6504af8f6a18b58bf22c1412ec21d9b50cb59a60d35ac28266cd322d4733c27e59d690cf1890995957909f97e22d6b04da866f8b497329c51cc334c09f5ccafa922eaa388b89914e9f8ad93f29a59d6911750cc917317559c584caa7e2b6306bc91711759d6516131659d7d1492b6a386fc51d7575ce08cf17d19b665690ccaeaca8ba85d9a61a91165f4831a6ccacaa1a820c9314478c194266c60c5f4b2b32336285751bf2fcaf8628c197e699be059595675831832b6c7827d836fd871752e660cb2860d657045d4705bf116b48c1999165705950b4b1e60d7d5053736c26c504d302cac1b3aa09b618636d7f06da825ad910cf17e32c6dae617530c26a5f84d4bf30cd505059d2fc8f9a617e30cdb08310e10e6185a861962458a698a67ab60a08a099eb2854a9aad85954134d7905f8c30ca9692ea5f8439766d821cbb1162ea5a99e0c797e33c36c8f68cd350430e594db19633d3959d23)
(br 159
(k 9 16 0x594b589f35c2d4a38cb1751961365096ea0843941021d9b5a4a0a8e2ca5045953d2d62b6504952dcd3594538419622662667593e32c27c35c5b9065f82864fad25048715b34c2fc931652ea56d752e22d2bc84d55b5ac2f22d23e89956d6515b50456c2fc518668fab2a925bb061ae1652d4cd06b2fc3345d4335651625a85a897162a08992dc2c45f926af8b38cd96b04db3657ccd16959c5ad4135c2f2af85aad22c2a09d630a5d459d4134d470a49d6979922ea1615d54119b0bf143325690bd192b0878aca2d616a3dabe173316b0965504d745c26c525832b65ac10e56d6b22c5ac932be05f916b58c19367785058317e57817eb2a2e16eb494718b2b6a0822c5f93e09120cb7020caf3c4648f60f122c935ac19ab5abe6b82bd6b13607b57c990254b75ac8b34c0699165b8b4a8eb59330bf45c09745d7957c16e59d6505e971594b11492cebaa82659aa0b3962a682c561132af84cab62c219a16127c3f8872a44b8fa09f2a45cc0baafb0e4b83f9464c84f858a2e595690cd051ac2b994e648634b99326542dd6b0534a15e56916129cd315b0c294d5a417eb9983594b0a2e09b594c586554d5cc6756129d3715f02f4591364b84d9922f26985e9462b658aca19b6ac51ace19209728cd597a2ca58ac228e594b0ad22c22f2585652ceca8b381925fb5629c29cbd0970fe29cb15cc2d2c59492f2c1829cd35ad4d504db)
(br 153
(k 7 13 0x156d5aea1be0c1986325476b45e8a3acebaa820df45d4317d5ad610d717d51c192b998628219651c55afab38505752ceb786a9731611b93257d0bf4d56b5244d491ab61875245042f2a497d2bc48c3acab4dd6f0c3ad624631eb5aeab981356a46697d2bcc399216b61d415841aa142354af19110e668a08bd2fd2356d4d)
(br 141
(k 8 15 0x17e1a62fc5aa462de0a148c68d6b2fcc30c1986c380bf56cd319629a2fc2d22bd5b30cd50ad98670a46b38b98605670ab61c61c8f05f8c3aca634beb561c25aaf2afa920d766c524bc96b14e08f1a3292614bda9a0e1605615f4c334c15634c2bccb05895e14d384668bd99b34c8f30d67179186ada46185534604698b558408f34d615d4584a69755e55f08b17935413e54ac24f89508f2f4b5116156579c23c4c308335c32a2f4b52f25ac30a8f88faea2cebc85a8950b52f56108f4f430a8fab6619a613e0fe918b09a66dad2a382d569021ce134d7d034ce130e5aabe2be2ce61cb49ae8b8b789f2fa594b495f36d43)
(br 156
(k 8 14 0x619c2919411651c22be9191f5340c51c29ba9ab982fc29a594b498a2d25f9be6d868cc32f23161adcf1654d587085314bc99e11661c17aa69865945954136d23066d652d26792347d5b067a7a28257d4d4bc1990adaca116a6b0e678cc87897a56c2f25085797a312ad98509d57ce130c30e17a61a9a6d830e6d85e99ea6a8291ace16933c1e2504cf594504db50c1b6bc829a91b1261448d7959ca085fc30d3d6f41ad2d53d282655ab0db2ce60ccd8678c31bed5b0ab489bac2183312605ab57d47)
(br 180
(br 161
(k 8 12 0xdf1871675f4cf1670325676b4cc99ea0b3630e648b16b42ec5d4c96642b4c96b4cc8b136c1b6ba9ad2ce5e86784f9752ce648648d32ac18e708cf24cb50499751a6558ba8d336cdf57c5f4ba833dad06dace5e83ac2f4db6b5755041a61d96b57566c758ba88b36d790ba9b62d4a086a8b39ab2ac6d9a66f82acdf0d30d337d755ed4706db6e0af33c3349f18736c7045e8e08bd34cab5ec2be505750871762acd30cf23e458458baabe4fb460d5336af9c52ca0bc96aafafaccad630e5949328e156be8beaced58c59871675f59b0cf17d3257b0b295e22cc3ad62fa22cdb02f4b53846a82f55f36c3c417451ce12d4d70b50b13c4cf0a91b65ec19e6d97a64aea0bb5d46fcdb0db59436d7d66517)
(k 9 15 0x62c17632cd545c34d6b17b3a659c2ad8b09713e658bb16b2f662cd330d3d0c30c362c0bb284588a922e35a1aa4a82bdad2c4372da8dcb823825897aa0a46b3a9a06985a8b10b5504cf095354254c58e2858b3ab387094217e4d9869e98548d5b0708df16a504504ce8d3332c5abe0c385fa2e1a65d4df36c61c8b96ebd836c8baf6af8b798b0bf5ed231612fe37cc597b60c36c45c6ccdb2f60d5b06a0b82508bdb16b9a9a0ccb160d517a91b3a36d4109337d5b4dc60c346b0afa59c5fcbda7a56c1ae9eb1e15b30c5a8df18f60d8517d50423e618cf1b6196b38678df1791be24661b0aad85857d0df37a9ead645875ac25e45fd3d6b44f4bfb8232e27abfae263cbd847c65b365ed670a0923186ce8a08df59c2dcd756c30c918c7b06095654bc8df56d852bc1b618a35d6119b47c66d7960c23ec2af618968c6598508fb0abdace19e26c8f850af22bc484b396a1aa186b38629b61866b9bead8bc9a30c359c12ab3af6a68cd85bb0632c19e6f8b50b914226cc356c26c30da35ed3d037da30a10af3559d1ae9e9791215856b34c6b46b55b06f9624f4b585eab6ce85ecb12e2bf83155b1bec28d697b30abc8678efb5a2f65e86185588b33c30cdb1be58833cc32f237d5b59c6745c4675ad56cbf8ad8ceaf69e80e134c34cd537c5aab6c28d697b5e49b09199b16b2accf1d637c336b398619d59c37d850c35e4d347c66ca08699bd032cbd1ae34dd91d97f583195362505e16b5615d547))
(k 8 14 0x2861961b69b8be9a65ac37c13e2acbe9be32a6da6e17d34cb550d610b0abe02f4bcaeaafac2a396556c2ea2e2176619aabab5e2d634c34cbb59c5accb0ab196c58354ba86a9a6b58b50cd33232c6a817ed1ace69857cd3284c356d230b59830b15ec2ce5a97b6245d57157c18117534cb8986b3a46a3861ccf06fccf2d4c38d33326355f50c1bead8d798b57d374f44f46b98509e86ab0eb598d2be2f6186adb0a2beb29e219e0f104a9e2a199e35cb55f41aa97ae62fc33667859d7d0af5ad470bcaf650d5f147354d30db17b11e6a9434dd49)))))))
(br 197
(br 171
(k 8 13 0xbb504d51be27ab58264bf0d7334b59920cd1ae3249f0eb0a09be26e282999166a97e0a097e9999617a27a60ce119269aa60d32ca9c8afa9a2ce60d3316723e34cafaa62d68d98626a2d65d88b0cd8baa824589e8cd9a65da866782fa65a820875d4c909a9e21e2a099e2fc27a17eb5ad219927e5fabe097294678b382f57563cbf5042fd3509726a649aa0ba94a704be867902a0865abe6fa2e29a5849a943056cb3a7e1cd32e58a7ab497d2fc17e4fd6127aaf861d7d0b295a136be9be27eb5866d7d22c618a734c61c25dc116727a5d59919217615f25cb117d3254318709722c2fc9d28630ea68a98cf5d4bd0b3aea9fa8231a2ea5885d4c518aba8bb28437cd304394e284bf09f2ca6497d6545d4b29690b7abe6f89f68c5d422cb105f9625d8cc99218f5d463c50ad2116b297a08f5a57d50417566c538bb27d874dcdb)
(br 169
(k 9 15 0x6fdb71beb385c543366c398f5d46ac5e987286a6860c36c5f8d35d5411b745c17e3bd7561c30a56845b120a136c5885691664c9337d370c88f15d46457330a064b325d5732bebc85aae216e57c5f8b558419122d6b0cd45c0ad36d8537c9b9be34c384d317e6d9160932fd17066a2e6482fd171a65baea069aea708669922ea5b96ab486d9731bf064b7e6d8d789b0db2dd835d4ad8baac2a0a7e09bb0eba94d5ec17e34c24cdf07909b1bec89b6b281a6669b60bf45c6985fad61372fc699be6a85ad231231a6c384c9e26785d4cf1ae2be69835ccf16134d872d42d419a0d323ccf61c61c69abe919869e85088b2d605fb2233d652c25e5870cf2c234c4795f23e61a6a1be05895a5d4df4dd6948433c69891ac25a46182f4d30af9a617e34cdb30c6b83c499146678172679a62fc17e619b63846b91612f30c61431ab393d594b099e2fc6b96ac38af8509651c29b9be0e6b5a30ec8a463c4a19692e6585790b497aa0a722fe19a7784f97532c354bf0c3af2788c88ba987585410354bf1d614a6faea9b8196918a08df2ad7559d33)
(br 166
(k 8 14 0xcd26e30e1be36d3723e548af88baf65e834c66d7517ad197b50c1b6504c18df4dc8fb820a90bd0d37054114161d231be0bd382918a945d670c9078ad62c25a4c927c60c7589e9961d649abe1e21ae5f89b94137c334c91968b837eb599216b6fd6926e1d632d5f0bcb565e96935428cd71c2a082f44aa826996e0b497a4b8ba86a9415a53714118d2e6af854ad22ce1796ad5f095152b492e5f88b97309f264b485085facea08b094e6485094108b2f4539a66da7e1732f49793f05e9414bc1a6504bd11f0bd33d8748d6702f4c334c9f824618697b221a68f97ac3abe3220c35ec48c6db0e4dca097aad82855f27e02855f4f45a41aca159cc348c2dd370b3ad2a09c29c8069ade5a52330d6716761c2a56b0db22e22e2e6b59923c469a7e1b634d4316757d1b12f1235842c2b7b060ef48d750c7aea5856b19130e2f66b4c32ea1aa19a30cef1812ea6582f4d52fd2356d33)
(k 9 19 0x12a17d5a466c37cdb2d66994150c9a9390b3a829e82de35ab3aeaa0a660db45c6986d96b30ab48698bf22e32412e6d96ea0a7e3262722d6b496f50c9793759430ab09791991a60d35c58d0991a6165334c31aa16230cdb61c22e06db1a664975c4bf06aae26987096a9fa7a46c59c61c30c9706a8479aa5098666b321b6548b506a97e2d53f16505591e31a4a89312e6193f34d3d23647d6913d08b82c4db6653d16ab4a6e0699c21a630e6796a37d3d4e46b433c6d9794d42d4665714f49c88daca0d534cb297d5a54304dcdb66436c67a5e13d34c1372c53d6656905ab6a38acc96561cb793f5055f0c4a720b94fc34d610c30cc86d99161d235e539123322b8a6a27e1aa1b66f89f95f6fc61b060ef4fd9b11f62437d375a42d630609736d9b4fc9b9895a57502f269849b0e36d5f0629e20ad5e45e8af986116c38d1ace698db48d390df30e9b8c7861a462dc6d9435a56516b1261aa5b82a53f36c678d30cf2d445c5b8db2d660c699860932d45a45a45a5872fd170d2ac25a4384b54fd5f16b16b33c5acc33c435405a4b157cbf37cdb0c097516e5a4d519a3842ec116d3858a7e5f9b68ba6e0589e2678588678d69352bce130c2541165a4af32c1865799e09b12e8b88b19930cbf35430c2d2d397e6d8284c319e1425f808b59cbf30cb915e30259461cd526430c5785096e0d6678892d4d348d3d16930e1b619e30cb50b7354332e28e296216ed292a1c52c4508d55c53d2664fc5959550424224269ad20d6b36c3aea17a60cc3858acea091b26a2d2306a0a6e22e48d335f55b))))
(br 192
(br 180
(k 8 15 0x47cb3891ab619d56cb589b3722b633a59cef1be5bcc334c8db460d1a3661864ab68f8ad8b38df2bc8d96212a59c2d44a9624842c5ad167061992d68b52a5610d51ab0d746c6a88d92ab38579672c422cdb12107092a12a5aace05d48456cdb284d361433460c16264b5ab0a9aa382e4cf1621aa16a30ed68d3324cd15f22eb38699b62d636d6550c3561366f9aa2a65fcd59b613650c63c7786d9bea98c2ab62a675b0e0d528656d170b1147354df2bc2f417e354a10d52ac709be08936c594b561c37c8b16529cd34dc4840ab12ea39430bf55d211435c4b106d86d8fa334b11470e68b25c51717128eb58918d1ab655cc306f8c351c6b55b14739a2cbca6a8619c250825c5d8cf18e58851c8b11b11b2851716b35ac39aa24651c5898618e30c354d3384950c688b8b39864a8a3ae2224d5050ab61a6a3b5a5c81f54d1372461b62fc6f9623a8579231867095219e15733c6f9622ca708d32d53d)
(br 171
(k 8 14 0x9f18645c525472a6ba8ba96222e2c2a39b61914d4a9b321b629236c9f46c33c2b632d7551cb58db0c4a8e11f4d4a498628eb5afa698d28699495f4695650c3ac25e45f54960c50cb28a4b065a8b08b2a86ba85ac8ba6a5359157c50c1922945acd55d4c6827cc95f5492ca0cd5245257553426446cb58b5b0e61a7a22e29c47ca3ad627a524b50d761c5acd314730ccf3c41876445e5a516a63438460d875f45f45ab2a2fa2a6baa66b0869aca23e6442a57953459c5a82ce69aca5e8c88b533c70a72918bd8df1a63ac2cabe8cd84db065382846293a2c2595870a15d41624e88b2fc314d337cdb0d30c936c36d870db2ed230db57d37)
(k 9 16 0x3c45a8daafe22462a6ec89792ceb29430bca86af95b0c32f254d471231874dc2ac5d52306da46be86149134d470a39a65a86f86b96a2a61162e4d534d435842ca3122855b2c29b8a9a861b635419ecd9e2a38b39422d4b3ab62b6c38a98bdb2e61cc319d0db54c6a9675bc33c2bcd515b30d6b0b38d354d650b116ab086d8a715b2ce6186796aa3a469e85f4cd02257533c0d3264cf5f41a64c9865a89b828e48b0a294f1137264d55240b2abead9671651b6a186186dabe59d4734c061af2ad96715f17956c2ca614c359cb515b17954c595672f4d30bc9a6658bc8bf95f30cb39b60a12c26d8ada7a30e2fe6198559ce148c2ca29cdb09e96a56c698db3845943855f37d374e41750c29aa9197d0ba9620a95d4cd3254705fa4630e64aa6b08b598731a2c24d4c6ae607b16730c97992be8b0a6ea48ad8c88a1384284d5066ac21bf35ac392f5cc5cca4aea6486485f8b795b284558bb354708eb0b10bf354df4dc22c30d6f0cd1876455b3c54d4cc2de2fa644b798f56c5e461abea6817d32c2fa709861b664a460b930c649a6a3ac21a6112264a196b15356cb386198557c30c59d5f5f4c90f29922a657c2fd4d2d65d4d515f30c5bcb396b13e28e61b4617354c30d5f634f15242bcd78b3851cd55bcc30ab16e045aa66a9672d661b0e19d2d659456d6f05acbf285530ad9866e42bcf159cd51610a159ca99b616e2b6578cb385230b39aa384c3861cb7947284284e10e12545c89930cd34f51b)))
(br 160
(k 8 15 0x1872e6649395945956f06494354cb39611672744fcd896aba8162b09432a60b154c7645aac2162585675a5752b61612861b6b3ad2a692a2ce30e392645575f455d732f21575f45f49504fcb11c210264ac2a69795bc50c2469b97309516aa1aae33a102c8979286a985a87093ab08890921b6588589e24a86a94211216470881274648c8881294322409ad2d5675d5d515719127ab797904fd4d5bcc996530eb9813a34c2fa6992a336c3b92ab93f59dc1019b68cb9a86ab8ee87d13a4f5675d41b69f85e4db2ce18645d83052ace91aaeb28c78ad97505d9e56ec7959b59c588708b115a6daae12ab4afacc861dc91236643325f4c90d32b4db03ad432cecc9621a6c88ad8b3a86b4836d5728e54cb0855cb115a285675d42ea50d572a612334d5b5bc2dcb99754fd71)
(br 155
(k 8 14 0x16f2f62c256cb49652bc2b6a69612ca5a49b0bb05d53f266a99d61d6b49920b5334d3175306306b09915d4bd97354c2de4aa9a56c58491aae2c228e5356f6142a615764499485650c1b5a1475d521069a8ec2ad26a82d45d51725e63854cc72ac5785a96e32411e2f69e9752d4594a734ce115b2ae2ae1beb7a9a29abe8b78b9a7e2861832144e85499ac88abafa6f8c958410232490957645650ada7e50c2c4214bf0a91626681d44b9522b654ca10d351cc518509b2a4ad37d690b79425f4645652645344fd651472e63065853f14d5ed6919b13618abd8648bf09d1a64d8a160cb982857b3ad5729cdb)
(br 145
(k 8 12 0x16136c56dad5bcbd9752d255cb3a9a077aea2fd332d230e5d54d54c2ae38455cdb58455d7302ae699865f82fe509866d98356d391393325c426cb8af659c1b6b8ade0c361cc6ac21aa334698508f130c34c7096aba8b79755342725d59d142ada7a0c517567461b3a5d46996adcab669986c2ace2eab981a6b3b0a242baaf20cd97534c951676151f5a45a42d26192a0509aa4aaea2ce6d830cb4ace56ccd534324372b7b0a19a14ec2877b0616723e5bcc7b0a69ad216966c909575f42e45f4810b49b6548334629526489d0a99023247096abaac215319b2a690aea56c5d5611211525341a65aac2b78b3af62de2d5714f547)
(k 9 15 0x35433436cb756cb3a7e0a136c59cd518633d570b3a7ea6830eab9534d42b62b66d9530db322b0a6a9f899857ade1ad4cd8718701eccd30654b1a29d3f18755d4d0668c19462d660c9f1b629d3f5945343143e83eac25482d4998a704f8fa54ac20faa68896b44fd995d45d42bcc78a19735c4584b3b5aa382a5471ad60c59cc3b32ad8ba8a38cf1b6a1aae0779522cecc83bd435c57554c6641f419ab9b3215250cb0b5aba865d5b0cbaeaa1ae259d3f1612ce31e12e23461acea38c191b27eadb0a0c32c22c29f9432a54d5a4c904e55328e5b8c91392ac55ccf1b336c51c51d390b0a6aab98611a2844c8a39863254d15712114355c2d4484bab36a3ac218625430d575357d05bab616a22d531615ac59c56cc316748459d71030ca136c9086192a5c8852e46491a09530cad0b510a47ca159d850b50a148444850ae2baa8e11f2b64fd851b69c8b9a9a3320cf335710e12545d56b0890a135455a421be6da86b49a60c2b32b29392e25d4b494d030d6f2e6b3833d850bdafa31e1aa33c8b1a6c2aceb4834cd7ace5fcb9aeaa38589392d25e4b286aaea59d570bf02d4549aea99862a6b3817eb89aa55d6b25e2aea68b5a7e35259d474f42dc9982dd3f2666a82bc5b9aaa38b49391835fcb795714d4ccc30d31474e451d5733c2845d4d70d559416a2bc549aea38aba9a4d51756cf1))))))))))
(br 117
(br 109
(br 155
(br 202
(k 9 15 0xa08912ac5d4b193f156152a086f86f8fa529920a51571d40ce668fa6488c91e5886696e12a2acc101ed572c4b189d0214b15a45845a54d089575193345d94e1562740aa4b8bb192588a515d304e9282b795d169282c796306f54c9784fcb490a07b2a575282574c90c9294574b708f0ed4bcbb14d2ea5a429c9501bc8f1a43daba668254a9aba609421423247485489d1423a4690608ea488850c91d20e956cdf1573b458ca7282528608489424a97e05113f46464ac20738a151d6316155cadafa286332ad8614ed54c6246fd5337c50ca709b1160a36acdf2dea39575a42f65cd691c155c5f49d16961c5d56f0b9ad255c63ccdade9fa9a1324646458510214e1162ae5396f2c414ed68d2305690df9322042ec7d325650409ce0c5a9a488e4855902a984d89512260a322a658c6042ece75f49f9320fa16546491091265a507d18714e22c2ad3f2056905d88b39c668398a318222c538bdaae348624692a6488bd9731eca104c9461f4c9574c5)
(k 9 15 0xab9532d21852d2628a50c39321222b6909572d2458c15949a85e8a71422a6abaeabc831d8718756cab97319b67c5ec18250aa6bf80915955b15b284bf0c55ed8f0a11825ec3042d262b1e2855323c65c20d7b0bb5cd5f5742be528a71872d25885399a2b628e336ad9bf1876ad535d42941392ae5759b2be51d5b15350cc522c12e2fca50bf2a69a8c5274df064aca56cab96914d2ea09b534c930a07d19a4d8a75945d4295650b294a6497e0d5aca9c9750c3acaa98af8a9aae5bd4d1a72be2eaa98b29751f4284cd5a4c537c55c645531732ae5ecba8285895bd4d1575f462470870aa60ab54ccd5a4ed15b17e5bc57d4d17555c55c3025f9754d553060aae2aecc97b1914bcd38cd485871575d455ca75946d456d850abafab28a69572a61ab22d653153916517e2a6508b297a29a538335653145957d1811c2c2ad2bc85a4c90a99c21166ac518910e15a5652f42f44fd73157594be8abaea5bca55042a65a4c51c23344fcc90c78c563c73a7e09154cbf19c63d7f0539bf5fca9b4e18237c17aad97e18a5396f66c9b18f060b365d46918769c664594c157c314609a72f6738b2a82d18488c10b290a648244bd254594cd6342fa2fcc107d325355758b0bb07518e0ea588b282457939cbd0b105a57939cbd6141926394a2de39cb726c304668bb23c39c95045b0a5941d45e8489da5b95d1692ca1532dd5d4641524d9812325757d04dafa6498a3123142fa629ce51ca714714718ad2863b0ac4953574615491810ed38569185634a086155d2829e8d18334c55a4ae8daa8228ec2afa14a29c31c629be1533045d84d916ae8574950d195d334c50c1294ed0b714e17a528c7176a0aea5084c8df0c529cae8ae92a2ea3a4284bd0459652f4548ca1624289504297a595851612d25f426d6514e574c51a459459461caeaa662832ea998ac28ae97a488ba97d17d594122b297550415cdf1a729ca52fd63))
(br 151
(k 7 11 0x2da5f9430c11692f651cc528e62c51c9b58d6d19127aa98b28c95245942c6628bd0a12eced1690bb58d8750ce71530bf4f414a5f85f8bb2de5fb16b69da2c64fd6b18b0b4b16a9af20c96054904c9925a54357c2c64d84f5630b18bf2ca5eada328162b184d96d2f5652145bc18e508831362da2dcbe8a12fd6329541)
(br 159
(k 9 15 0xb284f49157c315690ada825297e15d0915e4538ba9425e8c896917f6a4c50933041ec56c6291637653822da95cc18abc9365b9ce0b5a9a122ae98a2f218aae96e19a528c285baba60a320fa0cd5a42954130a5749b1732fcc91530995ccae8185295530ed4f4aeabe5f85889f17127a5f85fb0a0c5324ab5a430ab08b08509da07d4d4baaf2e88c38c28ed5a456cb097a325bd09118a3255d17929a4f4aeb527380df26c5095d335750608bf5749514d30e5acb88e29855e42fe6faea2ea6f56908b1322845584d96128d5d314534bc9752951902dd615d54162c3a4538ed5a5892ba5ccc8aa60c11d4428a527c5e452aca07922cb496216e2d2ba8850bd595412fc1791d4b29822c45045e565141644215692f422c4e8a92d216922cab1260df5a49b1631bec88c399117f5cca7314e703049b14a0de538548a52accd17e17e58a3210a31454cae96516b27c7d0334162b48eaba936594528b498a2ba5f9be10a0a5595a9504c95b41623a85590a132b9826d693145a4ae9420c118a16250ad25f816eb484a942608b10df85cdbf29c37eb695b22d690a91622444cb222b6574a131413a2a4519be1523e899324e70750851523e8ae82855d254c10c12945ccae8518c1ad214648ab61436a4bc9735345ac53848baab098a0a90755749b142106162428ae9565385345855d17329a548de29a574ab31429ca516b0538d22855d0695a457561254cd4640a1214549922c4294bf50595)
(k 8 15 0x7f58d7304d49d2c65d56f2be5e8ab85391ec897d2e6c78b18b297d6556f04d9be5bd5316f5a412eb4abe6284f876abe608c396f15357c55d6518f2d257d6b1812da2842c25b5872ae628508c557c2c4518ba93632a50ad216f31e4dac66f9922c618f58d9514d0589be302afad2628af96959435aca96331eba8b18c918a2c6b282ecc52caba84c982b7a321c210ab29750c72720c7285632942ea5b4651632ca4284f963294c916516f5d45d55f2f5410186ab93eca9630c917a5b458ca50ba96d10a648c36554100b68ea5e4df5d49b0caaea50850b0a16337cc53256902eabf95d186c083156d5a4c90c316eb1abe16d0fe5e8618baada648b698216d2feaf829c4596337c4d9615f407f22c618589be5ed6d5a4c503a93512a5e8c31692ba284c103a94226a4d9922d22f23b55f2de1635a4df2ba62b0209b2da30c751632144a8b704d8b19525a4154a114e6f8beade5ccc509f3059539d47))))
(br 115
(br 100
(k 9 17 0xb35dd3326ed589f93609f96a6b84d84d95230c578ea0ea26e2a47d2cc26c5984d8ea44b2a0a95b41663aa862865a859a6eb482d2a193313f56c2bd372923a94216a2de4fcd7186a985e55d0752f2ba8ba8579692d4d70baad2508b68b906f26c15cb30c196662c330b52ea16a2da306adb2a306c593614d2ba655832cc750ba95b654655852853f1690caa821426f8bc96a2ba59aea9b8a396f042ada6f8508caaea5b53f50ca314304f8fa9a855d430fa428c0a8651d6d19555d352745e53f5b4bcaea3aa8213555c8d13f03c8b2b69472865a85b82a57529a3a8a193f0592d5651574d47d26c10a5c90604086faea3a8b526c4cd3522416d534b0a6650c5d44cc9f0751830fa42a7ea09662c655ca994d0df15e9985785a96e9f8ab8abada50c28e57a664b8398b312e5483c8ab85c8f22042d2a383ca7eb69be28651c37d3f0ce2dc7d26cc500aacaad2ba8ba98a5345a585284b10ba9be1750c530d611750c5142bd963574b9a8e09b60d4d15d15d51ca99655242ea26a0eaba9360ca214b91752da2da4b98a6fa8635209f50c1725e89d35c50d8b16613a62ac254c54d490baaa62cc5dc6455331463c4fa865256d06093e2a6baaba99a420990992dc5097204caf2284b91955746285084489d37c1949915d315814dc13ab085247526a0cac2b020ab90a5cb2a32a62a660855342143ab2a2e427c998b784388914d215831834ccad8d63225957307508528c2149f5753f06b0853b46f973266a9ada5f8a08c0a861693146057553462c60543594166a083154d175504b2a8628250d8b2fe059a86b28a39435d57930ab1854d7552429a50ca3ad20b330d7f18b54c35ab48ed26c5c858d4159442859933614282b4858d792a662d3f15350c093136a0ac612eaf9492cc50c9f9725a84fd5f0930932a45a49b13aa687685ba66a9830d6951cc55b52f)
(br 112
(k 6 12 0x14d05cac2525751492545d55b0ba8b916f2be4a8fa09d172baaf21460de1d4df15e518a695d2555b1954f4a151c1425bd4754c57cb69470a38a09662dec5a7ab19494bcc3)
(br 111
(k 8 13 0x1752da4f47510a0ca2142fcada6a5c82da1697e17e5c96a2da26d7d51c58cb4ab60a151cb4a9a54c56c5f8af9695b53f04caa62a62d2126b6a7e4dca18bea8e58b5a0c295f1635f47056951c5f4a38b1a9aab8b694d1615f5332c59f13714d4e4b7965205632d2a182054329aab953093157302102caafa9b962163048926ca8ca90208163c6a445b66b69629fb222fa2cc3191e26c55caf97d25c5f54d0ccafa2faaba6e26ea9845858c8b29c1d4b693610250a7e1615f426cb68a7126285691bd2da45a8e58aea2f612651cb6aa657ca68a9a6628e5b4b495f0b153543484c5)
(br 98
(k 9 19 0xb196956d3f13f53453429ab0ad217d2f6adabaa383785ed5d51c17f5754756c4dd5306f4cc6545a96915d26d3f0b532aa18c79530b719563d3f04cdad204654a750c1746c46959526655cb50815754717ab083023488c95237828ed4aee3c829c7926d4d5d45f429d631731615f45ccc194330c4585796a6fd6d5a5470b4857b06a3a722daaf82bc4e41fd695e415eb496330d4756c51c5e4caa72286b4a9a0ba8de6194355c2eaa3aa62ae1562862d2a395e28e5d4a705391eabb2a06b24c2c6c296e2d258c58d7551c2e57d5e53705b5572c2116b194e1021662da136ca94e37b1e1322d455c6a5632da60ca71424985a4b51732ac5cca751c0b21361a48b1711f57905b58326c2ea3e9265a8c78b4b1651c51d7314d60ca72dd3f13f11e2ea2dc32a5a96d30aa38a3afab089c8c789f926b69752faad8cf8c78c79772bc9fb561521e2284b6b5a142c2854afacaa9a08f2ac534b696f2dd534ccb11612e60624a1654c0af630a5d563195584af8539631832bab0ad22c2b9a8e05ba6ebc8c30a1574b693354c58431eba96d32a2deb494e2654348416ac28be97555c5e44898153416e48975302a98508349160de54c911532655d16904c922a98a98a9932ae84c88b56c2a64c834afaabb2a2d25e422d750ae9395fda917f2a63062b660d7f2ca31631645aa65b9220a11742646f1532c256c1a456d5357456d832dd950399620b75e48b1732d20592dd9529c1225baba2d22e6459dab6a7e2da2da9f95d045b36ad856cb6a722ae56cb68950b72142dc915342dcbeac20d2aeb2a15b5342dd611915b4ae8a695d1915b58f54d332fc302be85e57d58c1ed9515f2c65a54d0c8b2a5e56506545a976b19691831951691696549b58c17932a6fc9b5a57b51c51d3f1691694fd5f0beafe61c5f5c117d6542f454ad2a683269993f18b58d912d2a9ada1471475e42faa1b2a32aa9ad213216ea9aca1695e54d4dd2f)
(k 8 13 0x18327a254a38be95d2b611a2c290a6a0ba1612548109505d1f49f5d53314326454cc193f1475d417e9f9471461472057556c2a44089f97e28ca3ada13508112e438a35d54307314727e13ea192a17550c9f9465c82c856d954d458cb702c902b682056d19b6542dd6351c2da54d8750c5bc9f93528e5ca7a5a851c4c89a8eabc8ad92a5d46f09f58413e4aa7e31ab281f4469954fd355741323593d09f28c458358b90755d462d3d1472b630e9eb2a0ea21d6d05bb1ac1a7e5a84f4b550c2a6524ab97e2bac182a65fa6a16ac2851d835f5610b0b0e09361d570b728eb9860d615f57517d0b55d454c755b533304254b28c8a6a5d4a385a975175095575471535056104084583a96e5fa7eb68c389a97e25451d811572eebe85aada17e254b6ae62a6604322a9ada2c225444972ba8ba8b7b0267cb6857aeeada6617216ab485aaa616f4cd2150cbd)))))
(br 118
(br 160
(k 8 12 0x16a9f8b6a8e0df4fc30c4fccb294bf010e5999234a5a4c758caf8bf5b4146b6a925aa5e2c61c2574ab84bcc709338451cc3196b196a9e810e648fa1be32ca51530a3192a49372c262c9e9c21862f430ce10bc949384c90a14f43325094a14a5fac60a9a9228cb4992294ae8a98a50c95a45a45f9125e86f8518872cc528bb0979666189798e27e4cc5297e54ada1476ac51d632ba09f2fd530bd5a4050a8eb1b5628c1125faa652814a638c358cc58cb4f40f21a8ae9492da3883887918662d3d0c3284e12d575)
(br 155
(k 8 12 0x31c31d3d10e2f231446826ccd07f2fd532dc2bc1723d94e062b5a5d4cd2a65b850a7aa382fc27a5748d334ab06697531a668a52fc5d5692ad5304699a43854cc9055b120fe11eba83f91626d53334b762c57c5a57b16954cba96f0a99850c295ea3ad26345a57d031daf5d457d8528e9eac6978438c886288f3162ad7513658cdf16321c54cbc96e1695d454d5d2ad4733431c574b7a8e2a62a6ae9829e86489eb322d25597e1995d4b78a38674c754c2a54d30ab4a5eca8a38b706490e55855aa619221cbf0b48a695d2ea4d8b190ea38b4833aba19161d4d0a716f1ec5e84a84a942aeaea5585d47d1662de628ba9631fc2cd5f15d079534bf2dccd0ba8af18b5357b2be5bc51d634bd77)
(br 175
(k 8 16 0x12f0cb4f44a811e558ba9662dc950b1a925b4a53342549f866aa64bcc513928e4fc47ca1865870ad243aea08b5b49f5a4b184faea08713eb6a8e23eae8b6aa60598b4b060f25c93e13ea98b710eb6a7e1632a6b688f93f5754933419a0cd27daf06949f10e2cc5599ac58cb4fc2ea54ccd17613e63a869e805c966668b74fc62ada0d6966b48bb16931d43010adab32c58286d29c62c64fccc966b68669d50dcbaab6aea0599c6b6b0a9e9494bcb50a18b327c4484faea28413f5a57511a4384fc5c858c9f92662ada17521c638b493ea19494bcc91992da5e410ac596d5a4a99492723065241729e8346ae9894f4a6979334b995b62c156a98608b90b5153294cd1926ac9f1533143252f5b53f1631853562d5490b94d42953947cbf)
(k 9 16 0x30c5845e55316d2ac2b6b5865865af2a996e9f89f8a112aa684f8b74f44f52f13327e2d427d5303eaea1465a93d51c28e2449e96a13e2d5752845d4ad851d755b456ca32f41435d466d3d1694bc4bd53304e312f2a62d2a198e16f1bcc51532d216d4fd5d1332fa122204575330ab50c54d3f5b4a698a0c355c51c27c855b56b14758d491431475b56915716951d3d0a18abada4fca55340b74fc58d4713f4f4b5575b50b5aba50c23eae8294a70a318662adaa385a56b2864bc5a5474f46d46296d535a51472b613f55ca984888914aa3ada2b651c51c2d53f5b461d3d57420452a9aca80ab47ca708706f29c418ab1465cd6f0ab1fc55cbf97327a5b41f57927d470a1ad29789783c83c92a5b860ca9a7a5e4a49732da4f82256d2942841d49f16a55a7eba99a78826cb513f27c4fca3aea28c6285b53329213e9f97e29297858cbaada2ea16d574b716d2c2a98a9a5e9f80ab2f25a99a16a9793625e334b905b47526d751852842da4d8548a10b91e4a3315470be94d4bc55897a8e1472ad5302ac4faee28e97b5a13eb8851aa6baa86b48a98ab18605f2149f1471831535b53f28c2da999432a6c889f82dc4fa7ea98b6a8eba84f89f9562864fcb309f5d410a4f97e284cd5ccc9))))
(br 112
(br 155
(k 8 14 0x4aad22ee2855d05945953d30ab1850abaaf92609e8f65a8b78ba95d27aaf87497563d412dc57c58cb72ba37c65497037d5f24c4d82c49323c38c359631ecb507f2ad5309e83783da8207b54ca096e5aac61430c296ea996ab4a5e6389f82ee61cb7a82b28b4b0a97826d6918b0b758d4109b1f45a96e2bc286bb98b2ac4bd5321c26c614b528c1be519721695dca98a325e50aea05ea822a6a4aea1775d4caa9a4d414ab1aca2ea0832f5652c25249a96a26a1423e8578c99562a65090a2ca4684685b8fa5aaba7499216329ca989e8b4aea9784d84bc58d5328e4d84d87b254b517729cb714d0a394e27a5aad22c22d257ca99be2d25a8534a3ad253aea2be142caa7e30e2a69f8508b55d55d2accd)
(k 9 16 0x35a156c382accd6645dd755a45a5470baadaae866866a862cc65cc7186ab8639872ea2ad530b9986b18292b69630f6638ab1631633a42e5351992b69c9860c35d4b1a8e8f82ea2f25acc75a42956550c1661a35d4c717530d6316d5a40e36bd636145a42dc47ac6c5a7a5252f05b45590e045881166b68baaba5596323c57410259871b1e15323ca52d6b694727c2b6479632dccd4fc614615950b50b296e2ac598a13353f16d3162d4b583a8b517aa3aea2daa68ba8ab16a2ea2ad471755ac16a5596b59543057a662ea13e59a6650cab85b49f4fce95ac1ec4f8749834fcb704fa7e2d45baa615e3343a49f51c142a49572a615e3354730c4fca35cc5e4ba8a130a5cc9a9490b497751d43266be82eab5a861472d56d30a9785986f86f8b74fce906396327e748439665a85582d49f2cc294a1334614585352926182ca5d5432d46185aa7e9787494713f5d55d57cc90508524b09731730bd6bd6d0975e5475d4cb16a12e12f524a10524a14bc2923aa8e5484b8a12f4b28be8baad64bca38a385192f5245753d284b530c5bca185d4bc832a54ada1529e96a97ac656cab8b699554cc705e56d3169f85b53f56ca18b684eaf227e5187d06516352412ea997717951c51ada10ea19362665bcb19572be1469f9660a48ca43942ba8d68b69a50b096d54c51aea362b297a17d2d54916516aae9d22ea166b185a82dcb4936295630b515228d755b43565bd435940b32a56d5252f32541))
(br 100
(br 182
(br 151
(k 7 12 0x388d68bd694baa8e2a661809750d69292c389f9722c66189f89f8c55a5792d6af8635a531a28d8330e5a4c5a7e316b780c2dab821af5a4336b78ee51c2f4bd14af08772d2da96a0b31366bdc15940c31aca52fd630548bc96332650cbd316b49495d54119330e53533)
(br 163
(k 8 15 0xb48b489726c3157d1692decd9730c51af504af84f84985792e62ad204fca92d4c2ad24cc9b061ad25c89987d11227e32ab1a821724fd5f16b266b983a9412f2654c2ad2c19621ae18314ace94318f35c196d7af22c657595504af85a86b95261463cbc97ab4862814326cdf1d4bc85e44b96a5bad217219d2745289f32c62ae61ad5a45cabe2d22f2ea85a9796b5412c435ca085a8cb99b37cbc941186548bd1d45e4b75a43c55d28d750b19331ad5742943e885655a90ab855a6627e55d6b2d42664b986b985a85a97358d7d1752fe18527cb957c574214e4b2a0ea1c92f4d695d2d575504e90b493f0a1abe1beb49735d45a45a53f6544293e0b9a6637c9f2941bc4fd731be5185e57517d04393f2a59535a2f4b513f16aae93630ccd)
(k 9 14 0x14a306bfabe186b18b782e42c4ab5a55f16954c25c1125a55f2ac5a49f37c2e4bb95315f27d6b50c57c2d24f8655212eab5a862be61a9a2d22e41f45a95f2dc29410ac1aba2be6f8d5a86af8b5b165cc5245d55f60c1f44d96e5a93e18a5d457c559be16b2dc5a55f2d4b106ac9f12630624cdf57c13e665733221265bad6b284645596a0b55d55d0872ba2ba5d49f16e2b632c4989f37d5f0d78ab6543355d15d19a306ba8ef37d69035ccd2d628cb517531aaeae6a9a7e0ab2be1ad08560d5365432ac199116b30654ce92d42d42c4294bf5acb195b2e635a6455f5953f02dd6f16f5ccc5aa65ac16aca87edaf1af685531ad5a58315f2a6a1aeaa082eab994113f09f28230c4bae6ae8a08c7ae65fc2eab9ade61d4d60c2825249d05fa824d8a68ba8caac2a08ba94157467c5ca86558ca94d16e156535ab21c2ac2bd4124c2bc15e5990e2fcc31751755045cd43175534ab93ebb82cc93187504b99d215d3a48913f3145984e83a9125f9561864642eabb93f50430d951775f4870bcb5214a2f25cd3f33414a669755345d59317716a5357d1755045ccbea864f8c39750c313e5dcbaa9a15b2c53f0e92eaa096eb585dc4fd8b0ab17e27c658b763d7531a0b75d56f09d0c7b5ebab261912dccd85bd9119127d9319533418a295912fcf10bf30633430c32d7909f12e6b8bf8ab336c58bf5d51954d33)))
(br 177
(k 8 16 0x2fe09b37c504bf03a45f850aeabb84d96aa48ca8598bf5941f575504b70ae97d35274aca282ba8c51be498ba849aca07d595412dc37d8557d3704dc6556130a43aa61622beb28afaba0baabe3ea8210219aae8baac2a985d5492c2b596e9f8af84caca619430b90a93343a4a50a50a130d4d0cf9835845cd4d3142bc654851950934dcaf96a1616552109b3355d07497326e5785a96e2d25ccc3061a9a10a2d5692c58501ecb7a6e57d5d0a493a26e4d89b95f24cb517905a936274548549423e835c57a925cca550466c284284bc93624d372fa504af9be169142578508de2d26f95f30d7551c0b75941f41f4664a56d4c683e8a15d54116916ea3a6e53418e2bc59a822ea5a8c50265412ec26e639361b521cb317d28257859ad6b2a862a651c30d4d6152f)
(br 187
(k 9 15 0x17b5252f0a1abe56c30cc2a92c39470c354c54ca1b2a26e51c2c29baa61562a657d7519727d4337c54c286c3a9a2e6a4ad606198a5cc5a8ce9615d5472be2ca0b95f461ccd2d403e93e6696a15e332b5b2aba84d8871870b50faba93e6fa860df51c28e6fa6e5355302eaa1b325c5955056902e5351355ac9f18630ea682c42e57d19a654305652ea4fa8615b1436bd750cd5a456cd7afa0c33a57351c2926197eab817ebaa822fa4d557097ad62d635eab8cb95b6ac504c3aa65fc9baea12f5ac2e6b5afe14aa9b0a2ea54d8d1731d29aa9218a9b9411af54c4dd7f17a19abe8ea8bd2e25caea282d28304c096a2ea62b2a1721624f8bf4d41794dcb761561063d412bc18127caf5cc2fa5ccc517d2945cd3517d2e6c293a0e928260caf08d10a5f8529810792fd910b598b5cca193e4bd870a9a6e524adaeaa6a660ad95e2fe585690c1b2aa0a8e29aaf8c385f982524a3aae54c32aa08c29820449d230caf13e3345fae61d2cca6609356c998605192fa146a3827c5aa325f4c399aa48adaa6ba84485ecaf1669a96530a314c3832644b2a2844d432642b2a2847d195594224b2b022e461c24caf314e90ab1725f8b28c13342e4334628750870b53347d26c314314b51662e49305b8bd67426cb507d2bc2bce91460c11f4ab1662a6c59120b919a3d941285754dd5d)
(br 202
(k 9 15 0xad9792ca5a413eae9655cd3f1614cc0faad96150423e5853555d832860c356c2c4b496550c04f97eb9a6aab856cbc860d7316ed481872e63eab65b8ea284b109f2fc2a42ae5c5791524f99a9fad612617e27c5baca9f8b7957534ae827c5fa7e1465ba6ab982d47945d5615753f46435ea1985050cdf18a2d53f5d4a6ad227e16a1f4a1aeaa085d55b32261c56d4119328210a66ac2998748c7a422ac27e3f8bf93f31649946142574bf17f242182ae8ae97f0c54cc5aaea2ea2e42d43e9622fc1f4cd4fcb70bf13f17e28277aea5942d56930a35e2ac5a8bab162fcc0985574874dd530aeab65e4c28ad8674c55d437c5d4b550c23e5a885614484d68d7aea55c3d65785aaeac1ac2b483029996f0b715627c2044e9861525aaea1462a466a7eb0826a748cd27d5709095e5d430d6f27e55d4d0c30b52c235e61aeab4ae616f5345ec0b7315614cd750a31532dc54cab0386ceaf63d8438b78f6cd95eae81edad3321beba85aaa6b4a6e19d15750d751695cc5755b05d47d2d56150547)
(k 9 17 0x15d2e69f94d2820cd574a69574cd830c393e2c29995d2b617d2ba5d533504504534b116921c534c29751755749f4fc47c47cc355d6b11f0c395d27c59458a6eab8c396b24224255a8634a13e9a95d30a13e574b92d29fabe30e5940b561426ccd574c68464b9ababa813e2accd5d4c2ad29f8ba89f98750d4d03eac217327d434d414abaa821212ea21c2ca6f8b52e4528ae8b5334ab066aba07d4fd751755a4bf96e9b8cc9751750a12954131a2eab8814a16e66a6ebaa9a19ab093530a99aa60b4aa65353715f2d25d45e4b5acaa1a5e30a137614c51532860b51d44bc5ab0a305475a427c4ccc315f4bc5a84856b2be25ea9b0aa485ccbe85bd470c2a8eb592f2bca50b70f61be4ccaf25e09d51c979861376ad853140fa4f82853361424c6192f04bc774cd851211f4c561d4d0b0ae603ea86a680f66193a18664c57c9b9532dc7d585210c336a1f45ac6197eaba6a1472665793709b9d2a9830c9b95e6285ab0a2a62bd3513761d5d0c38c154ca692f15325e5ad4359450c50d6b0df54c286af8a38df54cb5aae0ad9735854729a17351d4914754cc315b2c24dc13561c3f89707d31c2acdf0df2d5372bea9aba0b75fcc798b4dcc39352c2645530931732ac5cd4766c1375fc5ca8e54cb10d7a8e286b59570a554c9f04d5732fab09864bd335d581)))))
(k 8 14 0x459622fa5f9490489622fd6d17d0c52a6b6827c6f16a5dd493340755d452830e598ea1772cca55accd0bf02fca55b4c399a2f217e658aeafebaaa68c8ab94916d2ee5d4cd06299a5dd4d5cc2c6658334cb172bc8b18df3a4584c50df12e12e334c51723a56d0a715b09f29d752da14ebc82056d051b022dc2956d22cc53025dd731cf0b15ccaf2be25c0871f5750af1465a8b1b5e5e5750b55dccd5241d42c4b54f431417ad78c55d41022e657c91314b15b4cb3c5470608528950a51575d4b1a326685d5570a517eb183345fac619a74abe5aa922fa1d22c65fabe9c8b18ba8b5ac68c96953421c4ba8e8f80b12ea5aaf2a38b69750a494aa38998bb9475b4b53a428e1475b57532cbd50405e8a55355f5b458c2d25f82e25a96562c59462c508d191e2ccb558d5f3353d0af99aa4858cb55052f))))))
(br 112
(br 177
(br 186
(br 90
(br 77
(k 8 14 0x18331e2dd3f25e2c2a98372b68da979194bd1432554727a0fa962a38a391f54c9793d6142868b8c325e2b618f4fd5725e15aa19ce1cea9b222d239ca38b0ababe8d78c3049a86c58c5ada0c7adac5aa628e236c795d4f41cea18a196d35ea38a1a5ed59b92d24f4b08d7a92292bca8e2da5f43a5472928b857917054a8e6fa8618e97b36a08618b0866d791ab505492f662d5319b0e763c5ba7e4bc39ab68bd16d5745756115d282a4866cd7aba6c5850dcaf63ba186c28bd0796859b5e54743c10ea38b70a396273816ed6a829786982c9171ce6fb160e762c9796618e2dcbb8d08bd1925f4e71534bc34ccda8ed786f8870f61be4986faee28e2b4e70e333631d2f50d370b684783a97a1bcada3e30a35eb6a1e336b79862bc2a65a59906f6142855d1792f4d30aeb3612ac5854ada332bca82063952c7861b0a31e74cc596f5753d03fb5e34c578698af62c6bcc74dd23)
(k 9 17 0x47b2e2cc10e8788f51c8f8b9a8e6199728647caf14e1ce24c39cb319a718738c32a647cd715324651c51d4307b14930d1f18f2be2928f9232ccd312327a1da5052f16151c11ea3af205d4f4d7091a8255ca980ba6b88f6e458a8eb386ba3e0a092aea8af8daa82cc855d732a440a861021c44a887b022a54933c31e919690ed16e45c33d8f0d318d166678a117a9186798f54d410b71a639d3f04997333c97a86c591613d14745cd311729c598df13d31c12323d470d350ca495333c5b411eafa7a21ea498602eebe98f254cf0e745d432464bca98a9850ad255cae9494dc4bc2dcaf8d0a5e9b8aea465a53d1ed7b14310f19921ea386e59950d6d06f5910bd3326e4b2b6a177665cd50d6914761457c25eaf947246c2a7a31e36acc850a7a5e42f56d50418e9eaba0b754c678c31e137ab28d38d76e40cf35db91bd54c9f94350443cd35256b00bd6e59f15e33d4718e9185891f57c2f245cc71ae1992da2555f33d430cf31e6bca395f1891ad6e56d0cc92a2a5910dc8b12a5790378b133c638b75cc2f41f4a912a31eb4ac21b157433ca94f54106e5472de2a660c30d476bd415251b067a8645c39c9baee16539d3f13760c918c19234f466d490b70e31725846b9aa0df73c59ccf30c3a2cd9a11a117a6a9952fa8f835650aba525770951167387d5853322f4b151d5b))
(br 105
(k 9 16 0x64941224ae95a19aa48aea7a17b2b4bd0a6b0a52429c5096965428e5857d14d2fa3c8c094254d5d0a9ac24dc47cb396151c6b42c56150ca4a2e2ce15b2c2be8611a56054714217d2c25cd471b127aa68f20bd6149e84da3e28ead95709b54ca6ad2142a49861b65242cd3d0bd0db664a38c8ad6a19610dc8db32230ace2fa51c286beac24dc36d7327a1b6b3b620bd1846659517d5858b06d94251c5f5611e44f41b6d6a8636ab39613162ce2cea397ab4a824a85e4db1364795a2844e8b90e719619abc8b29b65382fa4e9be0b29b66f93d2b45eb622ca0b29b639c6795a6fb462f20c2284bd0e71261ec5b95a2f25391615a2fa3345792a15a5e8d59532745a4a108f88f8cd2f29f9432f41fca10cd2bc1021eccd2b49b45c2f466cb2a866149e9495ac0a122d7316d0bd5849b1675ec6c45eab65ac275790ad2e6285490b5a4657d3d30c650d8a8612a655612da14326d4103c92a654b48589611ab2deb3858a6ea995b5a48b9b11695e4a0847cad162a98951696553f14117d0932551711763caf8538af9626da86d682b5692a61432f6b49531611b6184a9a7e1895a427eb4aa6a3a2e0c228e28e4dad22d24a8b689558541153286342b4ad608f1422d24da8e6197a0a392a54ccd1925042ce6495a1ab1e4a15742b415aa08c213ac0854d810db3025699235654ca152434aae8919861492b541162186504a12d29e8ea051c6526cbd0872d21792f46528415360424879285851851425c821c8b0da14722c0aab4942c2962292166534618f24e849845cae97a1435a4a09620f25c9362822823c93ab68c28b595d2e4509494f414750cc5a821a5142ae848cb316ea091619e47c509670a0a465ac5bb168b89e94928e26cc3254d5)
(br 145
(k 8 15 0xc185999e3a42a56f32e31e33c9d1d4a912a0cf63cb36bc31ce95842f4254a915e1e1152d695d5b58b19f05eb5ab79995e415e36c255955bcc7822c599522b45299eb9865d8b16f32c0a92948b33c13a618b719e12a639b6b386386797f0a157cc31855ac6a4e69a557430cae8a965463c6780c763daf25425567754aea829e8b38c78b389533ca955c7541914f4b69522ce5e8b3b5aa08294ed6144f4285855acaea9a04d97a2dcdb08f9613b42f4ccaf2332a09961af6146157908f17a1bd671850951e51f33261847c951aa3244d8348ae9aa2c4a09962f646cad8409966195e11e29c2f42855d32c574b70a733c2f4574ad07925414e26c7917a1bc8f15b27a509866685e45e46f6bc2dd6702dea0ace6586597930caf17901866591632ace2ce4a99e1ce36c8f057ace6145053d284142ad8509360b15e4cb47ca951c19a5b85b8a0ade1b6af98e0cd5bc6394e18e5989e9412bd37)
(br 135
(k 8 16 0x26d6d54c32d670a50e9254504a114e9b82852f5342a630ca11533254905b56b0e729d3f0ed185584b3b626546556d30c5b56b0bd5e54726e1da34a324dcad65e54904d97a13663828e5b8a99864aac20ad12a61ace17ab685b8a989530c36cc752436c5254732d412742921160a55249b2b458aa61862c452a9a1851aa1866594209d26c36cc319e32c4595a29421cb9162a381532b4c936d3737c16231c9b0a51af3165e42555d26cdb14732c6786581e44a9da4d96b2dc27eb585b8cf51c5352f29c16b28454c9552429c5ec8f06517a2549b09b29250a8e6199a2ba5ac5fc194cf5242dd411411415b49fa5e4dc0b4af6618d519211f5ac5399e358668b132c33c33cb90ad30c2c4cb22c32c9b51caf)
(k 9 16 0x45cbc98e3b431d5d16e0a50f6668c737c22e54c9789794e574c715d2dc29c6399a6d812f355b50db25436a4a92f1f4c7036b5a2f5690619cd12a5e949274254b489b9692dc6195e0cb2bc61814acc9372546d5672f24f4c704d98e18e30c956b4ae8f214325416e31c9559c30cd595352406f32cdb026cdb16eb49532f437c9798632830c30c750cadc84ab229e952a083345c8b71f40db4dd5d29256819ab494913713f142b49492825495d1f454ca38b2a865241526fa824bc57b6a0a73344e8a092f2a4734b3854af21b65ead2568c08a9821dd12bea0952282cd8a99415a430c97ae6b68ea1ae0de35c9b2f54101fd4125e4d95209d0a14bcdb29c15232d412dc6784bc6f2be6186188b8c326c5b8cf334286568a115209b2a421cad504152a0906286af8a702a4db26c2a66695a27426c930db13650a6e6f85046f0b3a8e418a3ae64bc126a398622e9b95e328a696516d2ce0c76aca997a14259d9950437c505170d5a826d97f17333c66467aa6a4833d4314151d7d16d152af8638a48df13a2a41f4c736d3712f26ec294a6485352f06795ea188b93a37c28e5785392f0a397aa08af3245041622843ca82579aa06f51c9798605392f2821e4753241d49e86f30c30c952a42d2a381948732419461afa1722c4a39aa6f93609b2a465426d792bc03a90e4d992126679be19f51cc356c25e61856cc30c326c4a8d70952c5471472b65b82cc499472744bca395e13a5b9aa09551ccf22ce7)))))
(br 178
(k 9 16 0xdf12f28211a4bcc30890449d214e978ea15e2dc8509b94e36a5b541294c70db0538a095a6d849abed4829d4364cbe9be08933c21c9b9b603a9be1bcad4dc1122b53729cdb26c6184dc3294e2bc5991a26e1b6a48df294cd3242bc37cb11860979925f4af1223d82fa649be0af63c1e4b73542866f90a16e489360cf63c5e8ad96e5f48b39c2d65b8e902922c56b32cb715d36d3f2ae1ad5245899154ca082c437cad09b294db15e29c31cb74dc29c31c36d6d5052f43c23e3225cc67d4150d8f0ad2821863aafa15a282b6ad60b25b822c5f49b14ea195b0bea2e9b85b96b0a7325490be8cf2d657d4329a54ca4ada668498c328227e102a194163c27e4d86f8a724ca98c332456c4596e0ad50c1d539282be8b69435ace905e4a097a31c648c326c5b8614b116d334a708f16e14e26d371410a7325491370cf136a18a18a1a824dc8f1b408129c678c88a723d431834dc33c63dc156d5709ba7254c37c24ccf14ea1b16569b62ba4dc2c4db06c54163d4316e5ad3d34c43caf8afa7e15aa985ba6e31e5f415a699732d263d170cf57c33d6b50c5b424c14eb685f56d26cdab32cf9ad15b614b108f18518f2fa5e93629c1369f85baa66694960c57c29caf82cd6d14e1225699e5ad432a62a69b8b681654326cc29372c4a0b222b62b69f8b6aa62be39d4326e143282b683284d8c21c46c54127eda83894a5e86d41c56d2f45bb5a0ad56d5d09fa3e16eadb0a12236a64856c912dc528528bd95b2dc66cda992cc8a0ad6a49d209b4dc3165e96b50439c63d7b0e362c6796b50c14abd98b2d6c2a5e1533069b84da5e46c2be408d1ad22bec295d63c3a44589b15f286c791b24c5242d240af6136c28cd91646db314930a5296b4f4b5)
(br 194
(br 90
(k 8 16 0x59cc18619d29185e450ab623e7048fad21ceb097a4d8ca91f5b411b35d690458d766d6111b0b16256d59c5a438d1b1615ac2c24a8b156c2725849188f8a15a4b126d830c795b5841672458966459d81030d2326cb98cdab69c9d2a384a8255610e90e95f55b048db15f422d9b59d475743a424674a8e24608f916b4a8eb3aa61691692d6b697351d2f15b2c21ae2c24d8a9b1616139c6954756d0f15b5cc2b659d9b2e660d5d056cd32c4b38458d70d32859b5a4574b6ad61625a55f4fc584b48358950a393f5e49b316c1818ea9ad29782f24d98b179284b156d370d70bf97b08d5ad5f0b5abec0822d530c951c35d6b35a878bb9475cce9524362c886c5475a4126c59472f60cd9aea3ad6362362b5a5eaf89c867cc79c14e466da916734ad88a15745bcb598f60431c698c36e4b48b49b10c35ad5f1671b90de5684594e2be5999e9185b8c7051d812d26a89798e5084d9661a626d8b4dd3d)
(k 9 19 0xb38a686fafaa39530d71969f949065a8e54c29c63a9a19e3723ca7a9185350f0a6a466591a29a31c9e8a4a1e508a394d0db524c917d2921be9ea6e9e9472926548b9872ba16111f695471a5524aea1e1990c3274574459ce1ce54a8ebe8548a391614e19e578549868791a11629287abe0c351c36c36c61a8e87ad218652428e6195b39c2dc619b65085385349d17f09d47d390b3a8e2cead95e18169457d9119534a644af3725a53d30c51c2bad78c594e9e8ad8a92bab399e918ae8aea7a15d1e4574a15348794931c14e57445d5b31cc5a6e15a1622d62345b08d0a12c46b1365382c44da8e2d29f846a9263d170cfa8e59c59c50a7a27a28ea6b5214247d490b4a3e36c5b89e94d1912d2caa462cebeab6618b08b10b15a46d85a517167574b5a7e0b933c9f85f4e947d390b311aa48a396915f15f30cca95d48d3d22cd32541cec79673065acaf8ae8b096208b1be58ad20b6962b4acea38284b11692cea3aa614230cb39910df2c54d0e729a9786f9470c1af2b095d4dc34c9ba920589beb48af9471864dda30a126eca86181bcc3604b4b0e28e3026e4b4a46b585fd815753d3541be2b56912f19530632a32676ace2b647c63cbd8cb59db10a73626d876a5eb488fad60cb362b38c186faceb48b48c936c74ac20f23241aae086d92f77436cb38b16e4caad21692c5a55e5470e92be196b38af9424dd5d0db22e1ce34d6d14e16934c649be2be5a56b0afb625ad791a51b62d6c886d8d319b59c59ce75a49b85c8cb2ce64ac21b63a4648b9aceaea7e1a617aa982dc8f9a62bc738a999e31d170698cb1b6a38a129c2355d4e41be60c62cdb1ce285a525e324b388f96714225ed2b22a686bc54d7936c31ce952485))
(br 210
(k 9 17 0x48c2e648db52b61d2a48a48faa68bea820a11922a48539aca829c2a4b7504668e90e72829786996203a4e0a9a87887a8e978b10c90db12f43ca9292a082a474a8214128e548a3b3258a4652ada019631d6d63dc13029195f2921429ba7a0e20e72b65055d3a42c22fabca8e6692f18f09b0d69789798646ca92beb492f3562446ace92f47855d50433656d9f55c30c2d26191f12f5e4cd0cf19a186c180e2cf9bb26c5397a4bcb151c09b39d8f2be33456d8304d9a65896b25e9fada0d6986b68d091a0b75b4b58a53a549091b5a06b5049b89babe2be619525243ea918c78c7b3630c73891abed0aba16e1ae60ce72d69f8618a095d1869185752333c142a0ad28d826d5d06b9521aeaeb1e142bd8618e760547062d5f20435e16b33c6189b62d6d2a4c0a5e9e96a10f142da923030c4d96a26e5984d96e3eaba28235a3e9622d657c738c18cc8b497a58a8e2463354d15f52451c2d2cf9472f4c8a82b6839d4729a0bd5b5414bcd5036ca3843d4760dc156c1d262d414dc62cb9a7235a2ae51c8fb3eb08284c717328e28e9b99a332a48ad9370f24e457cb58e71b69f9493a46bc28e5c89f851db143dc1292ad97f60d5d06d949282aeb1a1a651c4fce710f56c645231615fc48c48d5b62c29c9189f9a630d7315b0bfb5a91861a1e8f86995d08d14261854a8239d495342925a8c796f28e4bd410a39a61a6618a094712f28eaf96ab48af869a8e19a34cdb4dc6ec5744d9ad3022c4a0b5e2fe57c35ec7aba2de57467845b1ea096614e116a08d695d08f57cc30af9865b8db0c3046ac2ae94116b2c4d362d230b716920433d4714711632a919860b56c55d14735ce74f495)
(br 218
(br 106
(k 7 16 0x2d422e5e8b55a4b98b3aba2d2b08739624bcbd2ba2bab0973048ca15756751c6053716912f57c73a861671674fd5d2c25a5950ae8b497ab699550416a668af866a8e5ac50583575491231492d4b484892f504524a0abac68c88b492a12a618255c110a12aea8a150437dad0698a130c59cb6991504bd1415242c259c950a13355d5342c2d88619415a46c473850a464dc2854116aae861861cc797f28e5a937575810a118d2442d5815253d)
(k 9 20 0x1390a0a86d88d8850db15f45f58d584c080d2d89392c439ca95340d2548b39b95f5691810a1b5ab489c8b48e750ca69415f4a109cafa3421a69c99930250831ca15055d1231672da152418e71a6b48c8837d67286b49422725fcb9aba1625748d0cc95d51ca694332414228e48cad59c36c508705672a4aea9a06dad2549c11623256d504850d896909b4dc48d67504334b08d68a91675a4cf1692c433d4116913673a861eb1d2754c7ac211b5a56730617a254b3a82a381ecd31861aed69410a905d3a4b10d69365ed830ab9475ec2c4ea98b22d674e4186a395307b4fc62c286679169781ae30d4727e50ca9916122bdace28615a619530668c351ca19624fc19e5389b5041ce48c5a54122c8dace548af8748b10d7136d5a8e5fcab8afa7e0712c56909b13f60c7496754c3a422d675044fc5a54709b18b5a5414bcbd0d599f2a6748ccb5a2bec187394159d495b435ab496b04d99e8da82d696b31635ac18d0af6b499132a16b282b4b1a4a857dad5b430ecd96b2f62be2f67382eb366b5691ad5b458595169644246b08b5ad2c68b686b5b918d28569504a916d2c2a48c89690a94dc2a523292c0a7a13d46cb69812fa2a651c2d69f94916151c9b9d21ce2f25b547292cf861cc5a462f6af9374f42be9e94727e27ab685ad5f5258368451cbd8a394148c8daceae96a1626243a4c88db26e1b662c08348ca932d6750462451c3da4614748cb12a60a4acec493f0b530659d5343c0cf57cb54bc50c51d5315f28e979920c206598b7047910f1926d867962548878cf192368649670db67cc18e9525415b45ccb696732216d2a54117d054996152b6a825fcb98196a0ace5cd9118d5250f123149504a10549be29c5e8c896712f5b5410a0987635493254d0a10a0ada2a6c096a2da1b92a58d153605234f4a5))
(k 9 19 0x12a28589095634635411cd60466457cb9943292dc8a185e8d7136a3866a925a832c6ad4363d9112f2cea08bc858a8291ada1475b42449b8a0ac24a89f895282b3aba30e30ec082552312334cc313718f071684b518d23450aba1e11490a125491635414f43824e4669812f2504b495a0a17047d1432ba19a1d21d22c473b3ea3862491a8eb38738b150c0c351d0f4bd990e94e46646bdad3761624bdcd5a56d050d61644c0863a6e2a639d5d18b0e715331c61952302d698d2da2fe59cc5853ac215ac68b30d31864d8c7142aea460b79676f4c6952575414f40c96c5c12da325732464dd990c919b28eae8dd9ad4dda9039d4317328664adac68b6ac2644bc8748c1ada9c83a436cd89c12b55d33219654a823723066b4b38dcb7654897b32b48ae873ad22d2b6a9a4280b1164b53225056d0cd26e5041f44888d091302508578b5142a0a7a10a2456d574d502d416a2cedca8eccada878b6a465f49b9390604b52a450a7a05899f63497ada4f5412941b6a18a389fab65cc16a668db4dc59ce09395f55d3220b526eaeb020b9b3e60cb3b3231e31e60cc5b62332dd86d8a3b62b3b8215a2bc6385b97d1b660c6646d8c58db6c567112e0aba16726ee0b12644c6a821732462ce9f9372825a88d06da723064e42d543282d89815f56119f30633e60d615a4604284a1a8264451ca0afa0e72bc6691a282b48d7836d4159c59d691421676c4c0b225fc8f8a3ab68786d8cf19a2e6638a0ace9181e97d13923430d690c32841b6a18b7b1627eb98c58db59c2dd5b504d35344bc58430d81644ae8d49b11b118351d610910b56c55d5041b6d78ae9662ba508a9b169b8142a685856f5058d063cb3b425a8d4a822855d0b317f2d4b383f8b92858148d3d25595))))))
(br 197
(br 155
(k 9 14 0x54c574a991a4d84fc64aea2955326c26d652be4f99a29a2eaa98baaba1695dc20565042aa6ae99a19a3069f98557cab177142156749260b324cd5053a2e54c2ea4a88514d1775946a8a9881214df0a09775742b421c9511ea98b321c2f8b70fe23d5f2d4254b282557726a2155d29cab14d14d5745d443c3f96a1026faa62a637c9305d56f043ade9eaba54d2315d1751bea996f45c9b02b96a26c21caf04385d50f26cb512ea9857cb524c1422b5412dc57cdf56cd30a982bce913f15a37c3585a8df2bca356c598a994d0755d4c28a994d4fcab83aaba4d99216e2cc2d44e8af2ac15b45caf0af1692b69f89eaba55cb50b137c9b35437c5396f0b49be5745745749eabe1bea996a2d2574a72ac29ca99752de5942d46f8a755c2de438d0a7a1bea9aba4d8498478d6126438b495e26d5b34ce7165043885274214ad50430a768a69355e455ca6aea2ea25e42ad216925d6509b57412ad286989715729487aa62549b5d442826c9712210a69acaa08b28a6ad255c1364baba5397a22e0ab9be2beb493f25c499a612e34ca70732dcb101f42eaa993f16526a4f95a4b8a3574654ae97d0ad0a90ca4daea13e30e4bacaa08568558a1136a98528ae90a15a26d655042b4614ba9652ba4d93e6f8ae96504d93eab94e6485586fa9a1995d456ad20b495a6faca09b2b427c5b8a302b9365590a08526c8f57426c4f92a1755a413e294df53411e4aaba5085e8b48b492a5954d03a93614242aba0a634c27c9b55ca7334db)
(br 160
(br 174
(k 8 14 0x14643cb76944fc6c59d6542d46aac234a10acaada05b8b7986ad92a2fa2deca8a99c56b5c131219263d955b4da8519ab32ab096a594e916103255b21450b2a594db0bd048d9d354d88c917ab0aea2fa3245b9871b50b73542dcc78c965430c63cab2d6baa6612e6d95f065a2e2cc5acc319e15a6daae2be36ac18ed0ca9ce57cc906490a6d8daad69f8508458ab6d46c45bdcf32615a254648b52bc2159905690ac3b2a0a319699857b7e5bc67aea19d28434c458ab2541864a846966579aa91ace2ca2545a86bd570cf2b6c78508b70b72d56f0d35ad1b2a61a556c54cad16b2de5085a9750ca96a2deba942b3a4615e166142578ab48c34c5098724657c63d532dc63cb5923142634b53553d)
(k 9 18 0x32218f2c29e89f96957c5a49fab6d28b394d6d45344fd6104fc955a499ace27aabb2a09e93e37c67aae4cc97836d6116159d3f0c915733d4314314a254ab89f92359d4d5d431a658c919e16e33da50b396d6d54d1575f49e8b09671911696956d36a1535b4b0b1a0d72dad298d4f4b50d2ab658455c63cd1b4a34abe855d3d2c2c6ad215728659db516f2d2d2a9a4abd214d5b4ad9670648972a6b697d16f0c94fd4d19559c36cb393d55ca502c55b5b41a555d694f4b5030d3356c71459d7d13d695690caade4e44f58d2d22b65bcb4b4aa692a5941621692b49c99e2956509515733da51572a659cc316534a64867858a9a30c5b4b3059aae5a5653546d70437ab696131a4f45bcb68b696aca82d56f16d03eada5a97d56c5b55f6941869c8c959459c69859cc354c678c9051a7e16e3244fd3330ea986f96127eb382d56150c59d4d2a575063d0f59c21e2d46195307934c67aea0b75d56f2722ead2ac21615d58d16f061ac2d28b9b1a5d54d1752b6be92ad68634b39aa2ceb48a984fcb796207163c97ad20975a567354162b493f2de4bc2ceb4b6a5aada2cebe831eabafa644bc9691c119f2de4e46ad3f56c16a7488d9b6af848cb11b64bd695b41d25a84892ab0b4a1ab5b44fd690dfb7a63438cdfb2264c38da71b96b53f18f5dc1ae23dc92d287adaa98b495355c6ac2c4bbad20d31ad36c4ccc343d5359c13e1b69faa60d44fca19532ce2364fd8f5a416ab694618f1a44492ab0aea2722722be6da861b6978afa362ce55d872de5d436c33ed1a864bd69594bd1951b535e33d5319b2a6b496f2d62ae2540b10ab2f50f37e152678c90a537d536d41be3ba72455a1e63d53675670c193956cb795f0db06db765d54355c14aabace0db50d2f59599))
(br 161
(k 9 14 0x16b0ccad24599a46c9aaf22cc2ae166c38ccad24586b08b46c4999e0870754d4b28258e27496927c679166b8df05ead216923c63cbc93e19a6fa7e1166795619e17519ecd8ca85e9995d5770cd19917abaaa64bd69054c54cdf5d497ad22d227ca736c2a633cba8bca5e14e37cdb5a4beaca08d99e598df09f26a594db156af992175654baafa1265cd6519b26d1f126ab95345c1bebb9561162ee498ab08b54c5f4abb366796b067afa1be5885894e6d84984fcab08b33c2c49316536d7902d4874f56b09704a8ad1624b9162cc172499ae8b85b45ab326fabe16a5f44a8678ab2fa192a999a4f46545897d0cd2deb28205651aa9ead619945ca98578a9b32b5aea153136ba8b7aca22e1160c8aca5d45888acc9be5685894e22e29c9536d6934c30eb69752de2c230eba96d56c5e46656d57c4d453ae62c2063d3f644be9462fa31e66d912bd5b1612ad330d313f1be33c931af09f11763c53b225bc63d7d0810e9324df26d57064a5e081645950c95949e86485a97a6cc5dca9b32ba97d5a4e7)
(br 158
(k 9 17 0x19e60c5acc30b78cf30c2da5956f31e8baae095694ba8b584ab12ae85ac5baba6a831e6aabac2a7e1851aa4d48b0d51562dc9aaba1d52ba354ab102584c28951625593534c14223cd324c5a42cd6b0389166a8559be4f8568e32dc2d2116b593e6b96a1526b4528d51350459ae26a69b4ab08d2aca6141165a824cb56342d53557409fb72da96a354b282b4d3615691851852d45886a535574a1024cb122c658b316e1966a855cb491656cc30ad36c9745c30c9f89f97b5a4c2a5eaf89a84984db1eb49530539160b51664599e19e08b4d55b30c28422c6ab222b6c3936ab826a4b8a313526cb515e2cc204498ba8afb1e167584812d45bcad95d04e9875d5612be9a9a61751ae0f22a5612d4ae96e1162ccaf8df13561c4d4c395f2d457d5d35463c0a12d49309530ac79a615d34cb70df0a12d42dc7158f574d55a53f0b74bce71e10c6b7e346c496f16f60cc7aba6e4535690b49aa5d5610584956941a6b696a1861a64a8c7b0ab48d29855bc32c12e4598612a16ac48558b30b32d4d505bc87284d29866984d5bf0509865a8694b56b42ccd561d5d57c16aca9852721a632c5acbd9865fc2c461a72d285bcbfb4ac08478c29954e58702dc956942542d458b1e695855a430a618b1185624b49355d41a64a84aaea4d428460caf3541a6b4b1e17217219a5b92ad28694b698634a69823cd363c26a4a99e5aabaad8ae82d55d604d58afaf62ba5358717f0a163d7554d23)
(br 159
(k 9 14 0x5585a48f54d8f5a43e93e2d25999ab680b35b4ab334b39be2dc0b92a6b69852ba74854d35584b39ae0b55b45c836d9b2beb48bc96d37d9536c284cd5a45b4c2aea0b55a5910ae9b65858754c584669672be4692f3242ac5b49f0b093e2dcd70b58cb27c32cb725e2ac54c4f8a736cc95cc2da5e936584bd5b49b2d4b58ae8bd16b31eba8b922c8708f54cb595f334b383355f584ab1532c22ea2a632ab59791532d657d8f5b4cd27c57c53832ab6ad65849f32c22c2da16ac29d21360f231e21c9b2d57503c9162da4d946a98bc8b59626596e1675745756117514ab68ad8548ae96127ccb1622f22f2b684baba5e9160ca1612accd142769b68785b82e4b75840d5574b760c09b56c56c8b21c23e4595b2dd530ad97a654589b60cda6ab082c4ab5acc1855b1e12e2ad530b5ac2534116dd98354cb703f9161425b8a736d7314d1610d51996156d54c162b698504b8cd8b167c2ad67615610614ab59d5d2e55f14d16a1be2dc5b45b9671625a81acb124d5f15f0b1585170c8ac2b58306b6b6a1aa2d61928b97a2557517516d5759508716b1be2dcb16155308b1532b42b4ab16e1165085089b2c445c9514e6dad26983229a89a8fa1914d4952c414ee98b909b12a38d530bcba65bd8f0bd5a45a5955d42baa999f61463ca698517f2a6ba85fca996a2f42d4b907d324bc9854d4e902e4a996a2a6ba82d57565416a58ad26982dca996a0e92d46ccc7aea459ae16e16e5982c4b726c5745a9266a8748df96f5d49795316960cc95b45d4c38ba8cdb229a8c886fb4a5d4caaf21751a5575796145d43366557519f615872be0bd5d5915846542d4c1b0a192baad2051b2a16e6ab2234a644e919f34ec18c1aeab6ab62ea2beb694d18357428cc959ce7)
(k 9 19 0x2ca64832433c12a5a8d302557f30c678619a68fa1e028d8f22d0f5cc1a687b0ebaaa60a99b616abaa465f55b02d6618cb5d467a1e324654d318719530ec8834c8b3a443d8316f19534c6485a8cf18687aea21e6dac20cf39c39d8756d574d418f5d45aada5e8c916e30c5d422cb92d46a8459ae17f16e3226e57731eba9360b70d690264aeab086a82eeccadaba8baacec68102baada5ecc686bc35db92d5996550f17f021cc309b2dc6e56743c324cb31eb6a46192c380c95d46b98343d614d40c334e2dcbb8325616bd7517563d0f57432c35430c654bdb0e63c6fab633eb08d796d31eb985bade73830d750588b6aea658fe2b65b456cb78b6b1e6586192a57a46a6835c619165cd574cc186ad8a984d4c308724cb38ab16e33d1f22c978c181262d45bab660c5356747d5f11705cc8b45c2345cabe748679b631e33d6755c16eb3aa669833d650594b756c34c61b0626a6e4614b2ad2284db06facab3aa63062a636d6755c9992f43c1d2a98528950b554d5f2ba31e30a30d4d59c59c4d4b68c28b696a7485358559cc309a986518c182d4c359caf0870a697747c2c29aabe618af2f447c22d5f0b526acf8cb30659cb716705792a618c296715e2ce4396a2f22ce6196215e26d8334c59c5a99e32a162d284a89730c186d28f230a14d2be47986654a136d5b48d39))))))
(br 187
(br 141
(k 8 15 0x5d4b28ad8639c61652ea5a99eaf82542d4beaca2d2ba99e2fa57cb295615e33c8b926698ca8b39752d42ae5a8caaea1d231eb3aba2865b41aa654af59c2d5755a4d307f1792bc614ba9960ba996284af2de61867450aea16e2bccd0ad8c308532caf59d5d48d4716d07f48c324af82d55f5b5431af5755302844d986699732bea685d4d78d75b427ce9074aba32e2bd973a4ce8658e36bd7506b8619d25a8659561ae3a4d35b5471532ea2ead199f306ab8ab97516f5b5910aeaaeb983a56d57c2a47499119960d7916f16f2da1d2aeb4a0cf31eae96f6543a56556c2fa0af34d9f1472fa679622fa5bce9021c63c9533c5e8c79c63325796a0b333cc70870a99ae5e9993243326795616f5f416a67b1e36a54d9934d7550d41)
(br 101
(k 8 14 0x1675d42ea0a15746a9755a54717d28eab95334c16d534a994728cb49571a6b986486f86a95e2ad4927487142ba8469620a52aca34cc1612ad750df59cb9aa62da2c42fa528d559c13ad782959d2ac17a354ab59c2bc548a3285752e6a385d42ba579aaa386aab61bea99a6a086991f282af8574302d596d5345d4284cd52533066a665055b16d16d5e4ad8b6aea2822ea5186a8a12ac28c6a986b38b589a9855845055b0559aab38c2986588b79692fa09f15e6aaba2da52450851aceba99aa382926693eaba1e1751fc2ceba8d52ea284cd10f28c354af5742ea2eab0aba5e56f076aea142ae8ae9aab4a8e2ba2ea51a6a043aea0a90fe575753354719102b49d21d754d55715b16d2c42bac1b0a2bab3a722da15d5b45b4a35d428d5b1950a35d4c7ace1612a4ad86a975574af50523)
(br 85
(br 174
(k 8 14 0x719831bb5b45d45b45d5492ce87825430c792d45acd509b1421c6b395ea086a8e7192b9a6657c186dd9ab2c25cc5d55348c2d42cc5a8f237c19c1e42d5753b40f24aafa0fa27c4a8ba94e1aa5098e2ea54cdf3342545a8a71be698508bc8428d5284cd2bc2d42bccd28c0af63cba95333454cdf07915e0df6ad5331c6ecd3031c951a6214a15ece94dc3a40d64d96a748851aa3064a8a12bc26e74b320f205092a57b2a1d25e4b50e3137284d533426e2c2618cf2541e44487d0cd284d50b097f30a7496d0389d2a48bd2d57506692a12a38c214a12bc43c1beb494248ca09aa3565d45796ab384a86f97216b2f6ba9831ac37e428b51bf2541c6b590e7497905798637ca134d47)
(k 9 17 0xa092f16b5245ed370a11d2a3b4629a524b58d62daa98a68a9a92dd8a39610e95245353725e4d8112b5a9257ca68a69494dc376292b69855ac1c617addad6b396151c224a4850443986d7a9238eb686fac24d84d8df4dc2d4769c6282b38b08225875249baf635e2ce71ad626a4dcce8d78749bf37cb5a9259c524684a4bc2b688f94d2dac88326b397a5b430cc4a92a0b76a9aea0bd83557b61c2146a8956ad4d1532f61daceaea9b85b4af1a6254cc8dd8bdafa654b50df0bd2d4cc84a8b56ec2d46f8ed5ed750df35417aba8ba8cd34c5f599594354b285eaea2caccad6a186ed372a650c50c918d559c60d651230af97aa19670c797aa98b3b32ba8b398f4bd410224bd5b4ce8bc8cc84a9a65a84aa9ada84a8af16d34cccb4a30634c214a9332ca82d567076ace6745ed372fe32a73476adacc8a08a0ace2d4a184a9da5acbd5d5475a44dc2daa38a3a9ac18a0abe26aa18b0aa61352be584a68c2a8e30aa99a626e57ca998e0c2ac25354730ce914128e978b28df18e2ca6185a8a1aca254d359d390a10b91665a8508b92bc2c25b4af14d2ce4dc0da43c955845b45853752575334648519750e95843a56b0a31d2b6874aa62826a8a08a09aa282beace0a115326c584a9a6eba8af334df05d4b6ace2ceb9a8e2c25b46ac43d6d26d5307914e26c4d4b31aa136b6a9a08784aa82282508d607d2d49b1412cd752e63554930d33))
(br 77
(br 213
(k 8 15 0x28230a30a50474b0e5046243b5996bd490bd505c93326e56d2b6ba93943cb4aa605d5535b4a48baac20df5d55b43c1a6a48c1ac256cb7a8235e3a412a2d45eac2392b6aea0d33a46b8ad9cebeaba0d32f619ac1ada2ba54d615a5470649be0df1af5d46f30c3347483324e9861af54ca0ac25fd750a6aea0d719930daf54d6d15356d0f4cc5952f0a399a19f66d5b0df31e535530649472d210f284b4aa62a6a0b3a07190f7bc6faa65fca399b0a99be99b5eba8ba8a697f5a4b296f60c183534c74bd37)
(k 9 15 0x286bea2e51c54ca38619a66485a5472c255c28eb48c90c91bebe8b79696454339c15d2bd4748c6bcb09391432a61623345d55327c0bd5d59d51d6906f94713e66aba28e5756f1694bd3707d1372c40ba942a49912c2a98142baaa69b8ba96d51ccd14d4bc32aa38b0aa61be324698c7524e923e878ae8c3045caf61c30e6bb4a5942baa39a6a08ae9bb55cc09be32a67c13acaaaea08bf9435d45f4a1ade19f51da50df64435ca1b0e738a3a6e1415bc0b14e4c347c51cba8cd2bc2ba73afe15e504c748c2daca98529a30a2466145bb0e64451d7d133123505a53a42d4614df2c414734d953340955759d17a33a508a9a921be8f89985aaa66baea1752ba5baca87ab626e0b92d4e705aa3e918a495b23e5a8c22b6638a3972878354a119212a6385099a28e2c2ab89baba5b4b565451ca1839d4337c8791f5a44cc584ad866aba9b85753739c0ea6f85a9ae2d26a89b99aa389b837ad239d4324657864aba48c61a8253456c8791f55c67c61ce750c3346a96d26a2bac2a8e272594a38c88e0943594b6aae14221e748cd5742feb68da96550ca0ad2cc89b8e716908139d4314148c2866484f8df3343242d54135d471692822ba9994d15d10f4d4a0ac215748d1f12356cc35d479043c73ab69c85f55b5044d4c290f0df2eaada8e2b6a485d50f28e39d4d17d2ea0fe51c3554339c1fc5d51f16631d2305898687aae4e81be47d8345cb695b13908fa6a5b4a0aae9185091f0a712310e5a848c6f126568bc9722ba5bcc33a456cba8bab0a5e4b68abb3e0b55e5692c4234ba8cc95d654b499a1952d26f8b6ade47d8351c22e51caf17d1ce24c5a4872ea6f814e4394737c45c6fb3eaba8669850d694bd9b))
(br 61
(k 9 15 0x8797d0638d32dc3a4c89ce9b859b0a4bc4cd6d0c959c64434d5d064864ac25a59d137266c8aea3222858523e5b5530c709f19e2dc61a1e66c43d7d028cc31353253339c16eae9a657d490c70cf09994659caf39c1cebe8ed0ed16a64ad216945cd350c166b091f2921a6a1aae1670b3a82ba8a08e334cb497354c34c43c6e4785bb282a9aeaa482de61aa6574aba46282175142878b30b350443ccfae66185250f16e71a6621e0e343d752e697819e6985e8d35d4ccad25cd435ac18e9b94113534a9982d4919862546ba72141694be8bea6a142c2851acacc8c28ad0e71864686198650c9c95a31ca314333c30c568cd1dc4cc3a55d15d4d45091227248c50d372e4574d72bc1464d5331aa15f4e46149a89a95a5798613930c5c9be07912a9c98e149272879ae162ab93a16d2d4595673020b3a72142a0a464dd5d0af37c5cc4e52330c2d421eae96e30d7b0af14233430c95162b7843c9316221d5734c2fa9990f2a60c714639c698df3a439c699422bd370a123e35d57087afa39d490e70c92bd435d55b)
(k 9 17 0x28221e37c61a6615f21e47c1a687aba4986382855d5fc6b85758737ca3061a7255c6990ec1833251b0e34ccd0c314334d6b0a0ada0a9942a08dda1e35d4916605b94234c57c879ae16e6192a1ae37c51ccf0a134c2465095f30c8709b942142878d728c24c61a3ead81beb48d35ac51a861462cc27c8f8b3254a1af6ba8594baa929784a85391728654c918b495d0b395d65459d692bd4734c6385394333c14d0952eab49425b54710f524524a730c324186a486bd752c2a991f0999c6b6a1e15a2d4578bd15331d371ce4f8c38a68648b398615e5b56951ca986495350c679ce0b0853ad2574e73241be4f99a063284c74dc5b4b7a46518b684fa6e266a492f24650cb313313330c6792f0af0af09f0672bcc31ae17514259cc337d33051d75524a1adea082ca6499950d690654b2a86644665755a4d307193e1626786990e0698b521c4ab5ea496d5d4c8986057975334e319e34c175524a130cb9a8e0ba90e61ace02757516728487149254142bf95e61812a61852575335af27c24cd74cc30c2bcba8c75252f43c5742daba96f1a6a9a46b5813a738baa4657c51cd330c284438a38b52464a84e4aea8e48c254c31126982b5230d312250416a4395a13934c9530c6b8ee2e648d7f050495095141244c32b4cf2bc33c33c17d694b530c694a1504284568bd0509be1911bd6f09112a26a204a128e5798635c504c899e7386fa6e19e19ea9a1e14128473a46518a6869a9216a0d537c639422f443c6b95e1a62fa504af19e56aba1621be28c699421a64a8254b51be0d32845798621e639d221e6ba721be39c73cc34cc9356c6b))))))
(br 192
(br 155
(k 9 14 0x3062d216530ab49be5d553147306b7837d754cc1bea9aba2661beab9791575bc28e50d6112355c21e4cd9d2f2a9aea1ceb28ba9530af3355d66c51c4cd7508713aa982bd4d5bcdd8a1aca57c54d6902fe37dbb54d7515334cc38af5745a40e957d7315f54d5d1ce21e574b0a661612de57cbab061362ea66aa66f843d532e65bcaf8a9859b066f9a6d595615731c55cdf06157957ca996566431c274669bed5823c5b96a0f66f8ae9568796f0d637c37cab0ab29c8bb6604796a1d2beaba11225c4a88f31eb4b3e33e5bc878a39be1692a66f9572de5889526cd3074aba0d6684c296aaea7a05aa8eaea9212a5754d2de19551ca689eaba28ec2ad2117574a1aca57af60a319f19f5748b98e21e4d8519ce13632445cc737d750d51be09b27a5a98e4e8738284732dc2548719f16543caf92618951ca99be1be2ea16a49847b06a392326c31e51d9f16121c27a5e4b526d5d34c39c57467c4f58f48ccd8c7b061792c4574d551cb50ba9ce355330a38a39927398337c5a4ae96f09373cc78c745caf56c14a4d8b11752b407518333e2a98eba89d2841420a155d352c4d316917554c26d650b284da6a5684e952ab99229a1a61be1364f992ab82558730ab494e2d2142af95b45c2b44497d05398e2a65b89f2a628c6f95a0ea508a73242b45097a5f57505bab65cc2b45e8a154d870a995a29cd3574db)
(br 100
(k 8 18 0x57c2be5b54927c9784daa61a551ca980b359d7d4cc13a99b4a02ad674cd7d635490b5b6a2922756d55c2a4695475a4b515b0754cc1c5470faae89793315f37c46c7d53407d57547286294a6b2a1ce2d626cbc95b2c28786199b2fa17a66430d5d0c366c9b09b48d530ae93673ada0cc9d2dcae621e142ae8e759c30c7385eaa616aaeac2a38d68528a95b54d0b9aa614aa6a5e2be17d39c33d9b0db54d5729aa18ad827d1b1614cca18cd9cf51c31d5325eb985ac18eb594226d2f19b16f2ae6fc9b09b6ccb58d9b0ea98b984daa656cb5a8e878d585796f21e6189995727c2b4cf15b39d7d5257509782d50f54c2955f5244bc7489d14a0b514a2a6ad8dcad687843d535757551d850be95f05e99ab4a86b28b08ab8a3a9228c63c35cbca9228cb9aa62aea1aea14910f51caf95321cb9b062f261c2f2a9a8e584584c88ce8275612863e8655432b57555c2255d36d35)
(br 115
(k 9 15 0x4bcb38b4a860b74bc5a459d831692ceb9a8e0b55a54318357428e54c5854316159cd51732ce54cc34cc2c2b49430c1ad24bc5850f54c54ca1ade4db5616f4cc31e878c354c2bd732be16951d2f14715d5fc2d2a3851d9f48ca4b062aeb783a50f0fe5bc6f869834d4943d7507f2de37c9d54c9793633e1861ae998b6a46ab92f061afe1aeb9a8e57c19728e4d9a614737caf98633c31e438a31d24f4d754c8b0ab93a2d255cd305f4df26d751872bd4366c4bc5a4bc95d0b51be5f56751c5353306aa66a482d4cf13512a51cd550c54cb68c297d59cb2861aaecc8b68ab9d20df51d6712a1473a5491911475a54314730a28e5bcb3a4628ed28b7b229e9a604daae6985e9572d426a588b396125457d2f27a618598b09674ccd52757b0cf0ad2d4448a933c6a95e2dc5e8b78a1b1e336a398335c27abf8b497d27a3a4c18bfaeaa396f30c5bc3d82542ba91a7a5a9a62dc2865a8952f448cc3891afe5bc6f9860955a4c89aa30e2feab8619be5bc17aa3a1eba93627a3546949509507496aaeb2a31e48ca3b0a30ab28c18e95f451c254b52465f454aeab08c285257d3422faa19235d45bc51cd706194243848c4f5472d451cc326cd305ab1e246b786a9be5f49d14717a33c11e698cf48c27a51c4a91e33cc322da3099837d3330c30d475d40972546a8964e84e90e10e698c884796a5a42544f4a69865095e32228eb48999472d430c4f4b51aa509161390d317a5a5472865a8b492a2861855a5473549b0af28e4cd7d2c55b)
(br 135
(k 9 18 0xc396d0c296a2dad29890b560ccaab60b5615610b12ceb286955b2caaf92f0c32ca2ce116c38b29a65aaa6022cb531a2fe4dada136ad96154caea6619b2d6ba8438b15846d8508c296a60c3065aac22c21be3626545cd6b47c31e4a9aeba979645534d457cb98b9aa62e6b58a9b0a1a512f22ca5191614ba868d333556d058a6a3226aaf21351aa99ac234a15e2dd3356d4d0baab619a998ba8baad697830d6b0cf55c61409535c43b3661d752cea98668e957c35e59d754bcb509aa660c70ab9861866984d84a9ae21cb51792d663b36ba8b7b0a30a0c331d7526ac3aa635a59c4d55357c2d4638b78b598e59c30d535d52f2841ae59c8fad618633667aae186afafaa485257d2ba5b4574beace30c2e42c4cb0e31b628435895284254a70a123cc30a49615f430ca116d2f4ab08915d284cb0a156c56ca99366682a64d9862e66d8a98c32f437ccb25c33abe8a994259cad9461be2ba678a995717a61813e618df0c333c6b5ac2545e9565aaea19f1620ca618cf9426d92f06aad25b42555d2fa0c36acb559c2a609766d730b55acc3061ae65acb3b661492ceb58c28a117a2d55b67d7522c2e6cd8b69675ec2da30daf045986b9861aceb58718b5ace6a83545e48b21d5b0b10c31aab38b3a5e11f5acb38b595b5e57533c60c518ad8a495d334284a35d4354bcace6595e2ea29c6f85882bca116222d7515d14e2c49566c56cb39612d45d4b585aaba2bacab121be2ea4d821d792e62ba15b26d753a45cd832ce5aaa610e16a5885a88b284574b392a6a8588b097360c524c197325419b54c9b2e62e65b56b5d42d2568a136c2e4574a159cc334d47)
(br 145
(k 9 15 0x17f0b15ad750b10c31a92fa4d861996baac21866daae2fe2f209715ebf8b6ade6197d0d51ad346ba942a6a66175644b08db2ba07f32d3354c64c63d7d32a69416730d752d41b65499922ccc88f30cbd19e5a8669a50cb2c45a94a16a16a669673542d4d2afab685b4cdaea2a6b38b0b4a2858504ab4a12a6a97530aa68b3833ae78cdafeadaea0c356d851531610bcaeaad86855b59cc32d433463d6716a6a8e09671675857d5741aab68ae99556c254254d560c6ad850a136c2ba6a8b697b2d42364a8589aac2aceb4a8e1835a432c2c5831d236d571830a55b4bdabe1d260d610c28c292ad2995061b0a50830cc29d21d2614b12d55b0584e961553061d536142fa6157b2d42a663d8556d674e463c19ebd9832d43a58f694c28cfaea30e2ea50aba0b559cae8e95fd5b2c25340ed32ab386aaba50858b4a0699aaae96a2ba33c56d6719f2ce578c291b053942aeafe34a13a5aaf661a8e18f2fead817f37ef098759cb55756b0cb08f2ce6786785a93621caeb1ea98574d534a2cec296b0b598f6155b5a418619452b4a59c674b3ad21a6a98694b499b34d5b0d50ed614b49420d356cb55bd3d)
(k 9 15 0xa493513ab585749aad650d7517d0c355d7b0d2a72ad8a995b0bc9624bccf0e935c0e95ccc316d2d66b82dab5aea67aae292ae833c6ba862baa3ad24585b54726a524a68a3a8654c186a388b8c34d44d56b07f19e29cdb55c2d55d1492c205bd5b5d54930c12a1be5aa8e3069aaba09558539135061a362b68f92aa68c785a96222eb299b2d6a185886792a292292618438a19b630d351842c24d4955744e4a1aca09533ca384d59133a5859b09529a4d4c365429256cc319b50c65430d5d51c26c4397b45c51d6b2d5575f473c509422e46186197d524b28285475751b033d995b42d65aa9228eae96555ca984a95d5342ea8b82c51759466cdf2d62d5430b12f65acae8db4d41672d5990b52f4534951611b65cd354e55f0a196217951c2c450ca38e2284b529a5e819abe84d85697a6d85ead6a18a1a7ab2859ce284d9aa2cecaa8e2b6b2aba0711625746a833ead98f5759534a23ea6a8e3366b429d4d50c6941aed2a8e16b55ca39aa9e92a0a10c79aa9e8a984398f2546aace0bcab6cf8c9979186b384d8a12d4b151d855a4d3))))))
(br 106
(k 9 16 0x15d0b345d3f08f54ca6ad25245a543015e4796a22c6581564790a4f422cb12e4162ce8baa86382c185e975306bc936b4a8e05ba7eb494361c1622745599613a13ab596616e17932cb117a1621e4b321c2ac51cb15a425c5b8931692baa397230c5748db32b5966524ae8e615d236678df21c10e5591e14946c23c398b34fc5e56911b33eae9c629251cc313d1752bab58b593f21c21c9eab66b96aaf8c886acada7e2ba2bae4a7a4bc99b1e27a2ba0b156d3f63ca994d25e50d690b32865749992605996217956d674fc22d2f2dc56c37c6644d8b3b0a5a85a97a1721165781b57926cb15a44cd7351ce718f2ce1720b535c16a6bab6438cb4fc2ba5c8bd0af0ae9165c8c30ab5a56751c2f451cb505749117aa3865a7e28e479562bc664a53342d4578a3ad628e16aa997297a1e15332c334b30559692e434c65834d1726c664d285e9995a5790d2996999622d21622944596917a658ca96923ccd51c0478b3136d796aae82ba5996f2d56705cabab4a7a91831aa4a3617a17a67cb116b4bd331491792ce5e859a5e9f8e487844927422454c54cb1724bd5d42dc5781f4b390e0f22453d2d463cba97aae8166249621623886590a1b925c67c4297508759cb125e4482c5a50895d426c4bcb397a2cdc11b459d5d5a541)
(br 90
(br 173
(k 9 16 0x738a386f2725d4c316733c2a44284fca399273ace30c39c67a86409460de34c4e5654f430c378a19532146f56506f2a4cd16510e27261a3e0e708f99e438c711f0f2618408872bd670879be07930c59c8539ca30c2ace5953d2e40f273855c51d5d24cd3022c8334cb70505232becf83996225c4e88b95e6381163c9722724f4a391e6185045798e0ea6197a7488795f033d4357ca386996e17512ce767c282678b11ce579c614734c6389f99a2c417a4398351cd324637c638b75e414617a58af24f4e706489f9ce2c8ae84e4ab9264296534c504c709f9ce5e9d21ce59439d8f14117539d4716954d4305059f23c141336146504bd2d2cf91ea389185eb363829eade618a39530b12729189c98e2dc5a4332baa4654cc347c9b1830a926c6245754113f266c89391646149c999594b082045496960c5cd472a613f43cb490e2a64fca397aba82c8b28b289fb4a2cb32614356282a38c31c43a84b8c22eaa997a74819b51c99b7e30c39cb494121c6f1431ad08b1865495d71427e50487655a31c108f0de4396918654cbd13f59439d5718eb384e55f048abaa09694f4d7)
(br 181
(k 7 13 0x1471752a623e33d572861c62dc6ba7e2924fd5d5cc3a4b392f67c618d72ea19a5d5571572c54715d4f4a186b82cce31ab35c35d3d27c2a4b925e2c53f57c58435cba89facea495d04fa9230d3317527e97867d7525e13e9f84faf61d2ae81acad0ad5d4c351c51c9faae1d219e34c8712f18d23e5698616e23e439aea9a1e0c32a6186afa7a55d231872920c254c184dc9a572454ca95d435c6986b9529f8a9821e41aa62cd752f45d43a5c557541)
(br 141
(k 8 14 0x67a8616233eaba8ebe89f826cc317aa39435a410e59d6954c2a62c575045aba39af24f9c62ac5985990e2dccd1a514321c50d5714354c3a443a92162a39a614367cc70d69672ccc357c32a66c574b78aeb5ec18704d7b06b4a8e19eb98166a190e17a5742ccc33a55f14716e34c57c870d72f53f0d70c317ab786b96e16f21cd318e33c10e2dc4f96f35c638cf63d5350411e2de1649b06f0d1ade102cf91e6183a4c32f42b430c9b33419f23cc32dc5781026695a67a8e3061d259c5ec68d671d226cc351c23c6985699e31d534f523)
(k 9 16 0x306b383993f0df0b934c870b930c5046fcbf98f43c5056f26d531732ce54ca3a862e654c54d230bd17954d3f1832a6978a9ace2a62a6ca8bd50d6914114117543d8330e28e60d6f2ce2a6504b48e74fc54d7302bd6730e9e94128e91aba02f5415d4b4aa615f1665fc5756f4f5230c313960cb78a0aba1ce27c918c1ad2568624ad2baa985185489f2bac18c49752baa99721d2b9a8e14759ca998f16938e5d43322f56967d5f1691696ccc7b0e5bd430589be2be504598e360c21d531ce9f837c8792354c73859986998b494116f0879ce5053f0e7282b4aa6069abaa08ba8c7a1ea98ba8548bd17d39c2c4d360d6951c61c63cb4aa6a18a086f90f322a9a664db5629210621cb9868d832e661a8e1d2af96714747c504a3a5e11e1be162618d316920c8754c6fc5d45a4d321c99a8617a55ca495315707d57448c87246a99432aecc8ab95228e50c2f5575a454c43cccaae4eaea2ae15d186999690c336aa0aa60e755d430752ea3a9861bebe90f16908f30ccd0c339c718a09aea38f22d255c5bd2319f1d20872f4caaa62d29e8ae88fad2c1a8e2ae17ab4a86699360ca23ca18b905742ba5e9491d58351c9994326caf0ae8b9a8e28e37659d5327aab8b99474e42b45c8e91669998638c2ce4f4a4aae51ca9821d5f50ccf15709b1ce5cc67a8e14723e618cf54c10267a860c32a650c9b1c62ccbd5a451c21d532be5cc28e6188759c67c43a86698a395d2ae1535a45d54719ea1854ca34ccd722d9b06b1530ab51c73071a8e50d9f08f28e27cc312312f39c51d0f26c186a3961061a1e25e63aa613630d5727430c9e83322ad6929c5c8879c61d261a8e1994e55714733ea18a9873a8604fa1e6f8e751c4bc5e474a8e4ccc326c79073a864bc99827d690568d623c3249b39c11e244ad30d47064a662ce87a92578a985d55305e962b48588c359d470c327a51d5715752459cab8a39535a54334d7b))))
(br 82
(k 9 14 0x2ea59c54ca94fc13f165a50c29c8910549b667d794fc27e6da724f454c5e53f11b57d7513f0bd4cd6732c54cad95f0a9a7e4cc9f010e26c615d5531225e8af35c2be4e5432a64bcc714323613659ca9a7e28e54c998bca7e2cc5d42f53359ccb0a933c4bca198e558a18a9ae61995ac27d7351c998a995b2d61526f83c8a313a0de27ca915e65a821b632c332b29be2d65986588b8a736d7315f2ca4bd8718d0a35d4ca8790b397ae486b8db0c98972ce6d83a946658b32a5414fcc915717d4e49980f29c99618e9e8f623e1bc639622de4f499aa615231d410ad9672be9c8658bc962a395308f2ea5bd4136c03c91658a722f2a993d0a9504cf17913353451d4108b9332c4a0ab657a462be1b6ab95b17b4bc2d697a9204d9bea4aa615319e334ed09f04db72a99be19f5d56b1752bd470458af35c36ced19630653a7e1562bc5e8b916e29251cc915b2d666cd719d1ae59ccb4cc246b78e08bd56ca9859ccb1ae9982a4db0d72ce6586b96e2a659c5197a9f82a6a48e4ace17a6b8c21e5755050f)
(br 66
(k 8 14 0x6344e42f579292d2833ca495a25e1b6a18e92ce6d8e71469f96b2de5ea8213f1416349113f0c25e5e164463c5e4b99a60ad27e6f97957d9909f8abb326f94132419f48cb132212334a0bd7056936c48cb11694bc4fd9123c2e4d29913a40e71be9f9d25a4c913f1920569da1628ba8eb489c93f5741be9f969645676141568792313a2c448c678a19a613f28eb397217297869869b0a5886589796739c39c830ed1165586d96748ca9081147574cd5a42e6152a3aae3926655d02bc9f51c34d535a426d4d03a55b39d330a9ad20c79836bcb3ad26d8b39ce1b6b9a7e64828c1a45a489192192b389136c74aba054cab26cc716e59c54ca390f17948ccb169324a95042d22d264a863929981bea9ad219636d0f1651691b6a98b134c324e74fca084fd691ce1674fca1851936648b793f504a964595)
(br 58
(k 9 14 0x56c08127479152618bd186c3a7a54c9d1532c4524ad17a69830cbd1430a18da569174fc50d572a609b2f258a8e5e9a614730ca95a40ca1023c93a2b45e8a38659472b56943c1962f5b90a91791e4d2a8e1536e53d03b4bd0a95e5470bd54d6948c2cc4d8ad061724971849d06113a69a92574b48b491251c618b396e46c30cd718e4b82bd6718e919520cb2a4246549861235a4d32c42a435ec197964c6b96733ae488d8cb2a5531611931868db92af90ec79d26745497954c725676ac4fc54c8f5ccaf95367412e549ae19b51d7928628e32d675a415e878589a6b597aa08694879222c44e4ad0699627389f89c95aa08d297d12f27e5bd410a31625ac912f5650538a995aa48bf9536b42042c240baae48569c9574352308999477242d6e4a825e855cc309b39c4fd5314748c54d5f282548738afb0650c6192f0ad136a98bca8e392a0ad212f5056532435a286b490215331c27e4b84baa6658d09922a639c784dc99215e91ad254856aba59595)
(k 9 18 0x15a0cb15aa08e71a633464a921ae30c5cca996732c32d4d36c30cb71ce33d410c30292bc8fa658c3504ab05a547282e28eaa9a918b485a49f9b6568cb16926c5254d2ce1b66b992549990196a99b6a08cf18648c29a504c310f2461b6a086da926593a13f2a42f2bf86b89b54cb393a6482ce9f9b61ae5b92319230d6904d9921524499a13f2a427edcad256c1796e4a0ad219248ca954c50454cc9524ad1690c79be9f972d6830d671ae2fe5a57918917954d3f054c9d18454ca90b38a3af21926b952b4a820459a6b4a8613628e21ea9847d6b0d72cea0b924e815351c892759908b186b4830651cb49aea09431411969985c9695e4136205532d22e4c325c38c5c95e438bc8a1a8239c36cc94bc54c30d1f2ce14ea1979334bd03095a10f2926694124434ce0a7217934c0c334cdb25e9c89795e334bd0d32e4524a09920c888a5687d11227e6484bc892f5995942d639c8793a36c9e830cad1ae2d24bcbd23ce0821e2d256aea43a3e0971a630c6f95a2e4488739523224e8c959d85))))))))))
(br 107
(br 177
(br 115
(k 9 15 0x59c6d8204b50b557461a7a18f16e324b50c930c548c517a4d86a8ba97a16e26cb550430c5f4b527a15e26c5b49e99f67d6727a478b38952e66795f22c27a27aca87912a4595e5ab3632a60cb393d02c25a91e6184a93d22c23c9b67c26ccf89e89522caf56c55c3f85042fa2a4b715d3048b23c61b3e1525758f15d28230c0a968c7f26d6f36d470b78b397f2cac3ab6063caf1766a8c78bb1365aab6a093945c1c60fe5b821c66cd597ec592651c8b02daa9aea5e89504e97e126579473546546ad6d1751f4c91612da62825583183324c785b58315d325ab28e5a860d492f217e175325492d416aaea7acd9362ce31e2fdcb3360f62fc5a432a4594163cb70bf66d6116108b2fc930e928222ec88a0b0619560d6928e08727a5a821cb5574b285fb2acd936ad832aae9422ea322b68b9a2e11645d9502dd953545ea824e85d48b04daea8b9412a4db4fc05053d23d8f0c79d24f4af0af5bd5b08f068dbb72d6f11716a9f936102504264254be90224c5cc5a84a9752ca40b1e6788b8b557c2822d4815bcbb06a96f2ec2ecc51692f4264c136d43)
(br 109
(k 8 14 0x17318632c5ccb70ca93a5b4274a52fc31e8b9766a82ea5297e2daa985299e5e8c793f05b5412f4628a118216d2f4654c14fcbf5a454ca48aea7a0c316e2fcd516d2f54157c0499aa609421425f8498b29532fc6394a26c548a39860d52745b4a90bf09b17e63826c5d17d65421d672a4a5504c902dc4dade16e3055f0c518654a8e0fe1e4d50c7324a518a2ea6085e852a825484daca13d3542f56514a2ea50976a181fcbf05b8bf1bca389b30eb797f2bea98418354a130426cb713219a1d4629521360b722c4d99a304a54fd1918516b19b5e5750cd59424c5b85e8a916b136594c116b2dc8b1325753f0609320c5982509869e85289b0524a53245d4cc9aa2a65e93a16d324a95050f)
(br 111
(k 7 12 0x22ca51392e434c27a3d8a09d25aa8e0d351c5f98a28230c2bd4715d14aba8a488a16a4682854130ea9a2e0de0ea2d48751c43c5b54105a9d2a39864d85055327e0af172ba8c50af0cd2d24d96a2954714757c7b0c30a50584b551c30ca114aba90e659921471475055b07b10e15f1ed3d17eb585f8578bf45ca98244bf5046188ca8e43c8b1653065b4a69492d254c21c29517504504c308c94166d4726cd5)
(br 116
(k 7 11 0x644b58c3ab65f423eadae61162a656cb550447cb5abe11e16b14a5a97e57c5f42dd6b176528bf1424e55f47c28256c8f9a657cb9a8e6185ac6184d87b2dc5b5530b6975505472d42a65a8a51865f90f2f45d430a4695f2d40f65a826d8545c51c9366c61424cca96b50c16a6997351d7717530a14926cb5a1e61cafaa614a13226cb530c284b685747d0772a66556d2d42ea5b46196a2bcca94aa08a988f96e2926194d05b9369f943594c9)
(br 113
(k 7 13 0x14ac396b50c57c63caf8de2be3d8b294928231e336c3a7a8d822d435acb533c116102294b52d66789b54c1166785accf2bc282379163d8528b620c57b360f6ad89e8af5accf1365aa8e17328257d4705aa8e50420cb9a7e57cd52dc46487812aaf99e5a833d67504bd)
(br 103
(k 8 16 0xad96730a22ca515225461c106528614a522d9b2d42ec458b515230a4a97e14a14a354b2ada14ab58af96b254cd2ce2ae0bb96a2d64594a2d64aa3ebaa9216a242116336548955d549052916b3aa62ce0bb2365aca516b33454a92a682d4ad8bf47d3902fd5305aaa6c3855cd78decd8548b35ad1b4f4524b68504af1822a432ab596a9e8bcafa15eb38b58cb0b59412bc831672a45f44594aeb85d56d27aaf85a8af08715e3347b05b20c2ea484b394a27a4c8a908367c46c73da72bc8b09095e65b361961412542f25799a45ae6a3845c832822d459c66b0e57cb985e45cdcf1752ca5b459579282cf8d395e0c52045b59f61d9b22c61cc78bc8b5282af8408a515e23c4988766d8b19b30ead83342d4668ee24443b362ec166242528ee23d870d684842a53d61c69caf66c6f0c799ab99168d82443548b083594cd0832bebaad61322cc66cba89516b4f4b519216a6282d49516b2bccd1ed43)
(k 9 15 0x57c5ad650afad69f860c6911a1ed5b0cd5349c847d7351c5d4488871832fd4117f23e5bcafaa61650ea9e810f26d534f49c8b58b711aa496a0baabe5a823c9d5bd47075054d3d29240840a8e242102438bf1d4b52842dea38878454f44c88d0ca17130251d3d06f17e51d751d4a912117e4e4485472942cea398a61826c9f9432a651cb51491535b4a505b93628e6ac43d53087aa614a9f9475b45b4a914750c875d446c4d8a48f6594524c32a62eea1a4215e28e4fca096e30c32c8759c524a08c50b6a9212654c5b5955046194a5f99215d2caad822eb797f56c59ad62fe4d8b597624c5ac8b8b7abe5ba3ea48b69af23e5fd752ca17e5d58552449aa605aaa630d4955c3065fcaf8528b711b2fd532d6a4a9a0c3b065b826c6f05f9875bc8796e24d532be5ad3d08704590e5f85f8bf8c914a4d84a8bf20c22d7345c2cc62c931a35ac65abe2d61960ee4d8b59165a8c198b2d617eada2e292a08a092a04da82c19530cb57c47d6b574b74fc22c5d81766696d2ce3aeba94a2b62ea4d9922ea356b6b1e8b88f95f5dc176668935ad4306696b18624c6f037942658196578de4586188b15e11665b3608f95e5a88f96e4185bccb08b2bd730439423461bc5b9165ad5f51cd5)))))))
(br 182
(br 115
(k 9 16 0x5246555716163c63db3366d586aa7aaf8c795f24d3f15d27e57d411672e657d4d18f36636699aaec59470ab93d2d42d5330c151c2d4438bf3544cc2665f9aa19e204b513f2665b8b08b52a58b13328e5e89f9473155322c356878629171692d463c5aaa61d2c9a7e5dc3568785aa7eb79570cab0657460d9b51c2aec78d5b0e5bd430d5a1e2d2a196f14355c2a46a84598a31e16ea99832d44082d23aa2e1460fe3c96a6485f9269fb164d8524beade2ba5245f54d5dc5756704997e2e5572be31e27a6a85eaca1026285a55f19e19e5bcbe90e5aa865d8182a3aba2ca2726298602f48b186a3aa6ab8a3a8245c27416e2fc91354322ba9521532a413654a2e6285487d14664827d5d3053f0a918a2ec60a866d863c9d15228e63caf0aeb1e59d0f09993a18654ade0ea11254cb49752f43249d0752a431e378b490f13f504c91530f25b97d0b4a7e5f5472d418f16e51cb54f46d8b4848a7e5f9aa2fa43c1e48b16e2725f98a4d8a38c78aba8e5a9410c515f19f2d5474e48b82ea2d4a35bc5fa663061167489b18f136438e59832fc51cc79831a52ea595cb28c2fc324a324d3f68c2f4b28c91522864e42fcca872da32d2c7a7e146a38ea96517aa0872d8f19b50cbeb0e5a84fc72ca996ac789f9920b563d475745a4af98630e16ab48c39b71b763c28d9334672d3f45c5c4d097d33667c645534cd611872862ce2fc50cc294617e16a51afa32249816a518c3325754cc63d3915d2ae5d5475dd5b)
(br 109
(k 8 11 0x4e46a89d15d0a91aa9f8910a95a4bd14116f2d28d85495f1ab5ac5a5170d51531752a4bd5053f2fc5ccc32a57327d692baa38b4aa650c2a44ea822e612e2f42ceca95228d412ba14a355174fcc902f5692dea38b78a928e06394aa98a393e6a8bd46c083224cd04d99a528c90972f4b089b0a520c6499a0faa08a997a54814a4f9160eaae9829fa3217f4fcc595f0529532a48b18d2c24ea7eb586493d2d26189faba17a54c5ac1929f8a4aeaa995f2944fcd55042d6192355410c513a2a46a8b09822a65e9169fab60c117a2a48b0c6a7eb58c355d0f)
(br 106
(k 9 15 0x2ba1470f2aea7a30e51c0f64fa7e28eaeabe15d4f5692d42d28d8b584da8e4f5572a616b4f42d62a657cb527ccd4fc5dc3354709f54c27c874cd190cf05caa649a1e052aa650c8b169282282998a0a8616a13f2d54154c9b0cd15d50460d192bea385742ba5fa7ea089f84597e2d55f1531862e4498af066c9b2d5475a55b15709f19224d3f13f0b55d54113f2825f827e51ccd27a27e4493e27a51c525332744fcb94645050f5acdf0b5a7e116a384e8b208baa69fb0a19b54c66ccf5242be5049f8e2224a989f982ae82be5d94a13a57cb711b0910e24596a17646cb30598de4b85744e96e16b2745b9661331bc22cb72ee266618c72947959c30657c57d6b4fc2dc8b85753f2d2a0ab608309722d3f02d4ae96e9f936a99570cab0aa6833d1b045b562ce6ac24d7f5ad3f05bcb746d535245344485b8c32d42924ead629a27e5ad5d14d5dcab93e06b1ad22c9d06b2946b49f54d332fc0ae94926cb51f445c9b2be19263d5d08b5ad3f29a50c266266cfad622c2a664936a49121532dc18757432d5f4fcab94d19f5249f2442e68b96b2be266a994d1571172d68da921369f94a06585b916448329222bc9f09f2d41bc4188b29547334286678b715d57c274a095d54c2baad94315d54c62d5f14316e57d8715d5058f09d2ae4fd6b15f33609f304306ae9573024889d1bd474f4f1)
(br 100
(k 9 14 0x7d1522745e54d2865044fca389f866a662a64d93e242d386544d84dab69988ba7ec888b9410a34cc892945056515328e50c55ca993315d51c27c3d8a54fccd04da7e13ea38ad94650d750cf16e30d6709b2862865d55348413a4cccb27e2924fcab94326c2ea4e89f11f4fc54ad64396a04d97f2d6a9a661464cd5b2ae09d19161d330faa685fa7e09d28d473141332dea093f10eba8a097e6445d462ad2a989993f16954c5293e0a52d26681d5695d54714d175087b2299aa62a6a4851a8e55cc326c0a54cc8715f3363062948751c64c3a8b4ace10eafaa64845049f9330b4acea38bba1e519962d216714a2fd412be8b89f8bba1e57410e5aa820c525c5a95d5a5531860b3aea16a66ad22baa08b497557d4756c2fc618548b90c30c35d45496a2948702823593a2a65297e4982d451d5f3349f5acdf04cc2eec5a1ea9830d9b17554d411413361025755315330d6f0c2aa62a618d54d4162cb2a7e19b54d57153097295430b7a82a39360ab8f24fc9f03f841a7e4f85792628e54c7b0931826194a0baa8eab816a3d93e54d3f0934cc9d027cb994a9f8935956b0a516a21e2a6bba6617a1774cca553414a57cb9aa69f8574ab96aa385e8a50b5655410b713f54d6517328251cc356ce9)
(k 9 17 0x10e53457c46c4d93e5286648914a5256507b1022be5d84f8910bb136528c218728c52887224b50908f6292a093a10e27c2ed412a427c2d4f11472b61e2af878aa652856cb994a08b57cb52fc5ac3a9a62ba2bac58ad94aa09d21950b2244ae8d209b1a4a514729a54c810afaa65947931417227a56d392924cd210cb08b3c45d90e15222c488d62a651c789465a9023041662923e8713c46093a2ae56c54c4082a64597e02fd4d615392a64e89090278a6613a25c51a8e628a382bea4813e8da82a396a2825f851cb534c5cc913a4750999532924f50f28213d2d4ab93928e0a9a662de8d8f2a09d22420b514154d6f2b68d9571474e443c5f85f94d64454c1167496a2fc6f14d28e9c8b593e999e25298605cc30c5fc9f57c505531c41c4106af93a3085b8a52824496a27e2b60892d452aa6a097e43ce92f430e9e8b995d51c28eabad654c08b50cb513929413ea3aeaaf8524b543ca0828e4499a2a62eaa395b2ae22ea68a997750ca093929428645ccd5942ce5d4a52a4122ab95b16b54c56c2a5534f42a64588f12227a4fa8e23651cad82a6a492146c60aae0bf46d411214e4a508d96b55cad814921d75505531572d654d3d11f4e42364389e9162bcb38458af33420cb9946a39020ba1026684794a0a917452a4223622c870810f6174a350cb50cd9461162bc5199a2be45c5dd8716a5ad4315b4e4c53c4cf)))))
(br 192
(br 115
(k 8 13 0x9e96a524a689ea6a13d116cd98b26a608a9187324629b66189e8c8a6a18f4f4585352d5951850c5534ba86d850aea9aaf227a27a56cb55742925849eb0631e5fc2c290ae64585a4af9862d260d5d13913eb99b61795a43555d0c7afa5a416163d5d4f42fa7493d55cb50b4b0a9cab6a38648bfab60d55a4a9a7a4e5171572e662cad8be8adb4645c36d870b3a7255cad92e2faa3b1e07b2b65a85d98745d5f1470b55cd6f50c55c62d4d18b54c5cd472ce2921352fab0975534292bbaba59c32a2e4bf55cbb0a9ade1612eec29d259c43c325772deba85dd4d64443cc896f16abe89c99b0c95359f56d33)
(br 109
(k 7 12 0x18554caba922dea186189f51c46ca1ad218a30a22ca1315692ca2869e8b5a9227a0de678325495fcb496f54c2c2629495751915d031d532ca4c89f2f245c304304c309aaae4ea8e64abe2be5a45a4173325535251b2fc4d431d4d1491324d57909aaeab58142a498229459cc517a26a6498609e942325755750f)
(br 100
(k 8 13 0x2ea28d5b2e62d2b385a84cababe9850a32d2a18ab94314354d352662ee354999911862d6734ba99150c28ca1af2132c2a9a0d50eabaa2e4cc4cd3522429a6a93527426c26c890e2274b519d1750d4a50a38bf1c454cad96b2be4eb0a2ba28620d9b51cab821d6f2fea998721eba84f8b53345d461ace3ea922b655c26c66cada9257cb4aa62be13e25d6950c43c5245256b21e136a9aea0a5524adafa998b5854ab616a2a62fa2e55b484b38cd34c574b5a320ad96a3d8ad9aa34cc2ad2a39be0c295f2a6528af8b595b614be96a3065dcb589f2ae2e616a87aa6baa922be2b6a49612cebe95f5d45759515b2bec28adae6a3822e5ad7d2a65ccafaeaa1865461d8515e52852427d435dc51c7b15b30c614a4aa6baa9a594e9)
(k 9 16 0x15b524a69391a616b15d56d4726a15d1d49a8b514a2eaa9a922be19aa4a9a788b58afa6a2fa6295b15b2d42ea87a662322b622c629a6a3822d532be528be8b507516aaf8be93928e529d207d07d1474f535304534a398a15d0a34d44d53d2ca60828d473145d49d15317708b574bea8e2ba99860a6a19656c43d534f4b51d428e28e9e96a59451d3526413e13e13ebb84fb1a74822c6f18e26cbe98d2d5492ca1469a94a7898628616b51c27c3354357cb50b5045aea60a1e2ba27ab28b505196a02eaa6519823e84d49e85aaca2e8ae98a4882d47d0d229a242a398a5483055d26a182a4860a7a18a16b6553d1523492a19b1854d454d3d13d2caa196a28e2a69e92a4c8624619530a99575d51f15b2d6bb98d0955f549090a86a68a385d4c155ca1a6a529e2678c18a985ad7550c5d54717eaf85954306faeaa48b5a7a2d64f5474644cc4d42d437d8b19156d3d54d0f11b59ca1ad22d2b285ad5d286af8cd2d22545d58551cb2ab615b2d2a3aae2ca51d530ad9911475cd212ba196c2a9a09d30ea69672e2998af94d28e57462cb58baa86ab8a197354d350b9aa65ac2455b2aecd95b28eadae655ca98332a3ab65355f484668a695323626ad58abb1ac196715311b45c54cad98628eab8a396a19eb5aea2e666c244d78bab0eb595f0b71752d4608af12aa3abaa4830cc1a8e05d5cf18637b36186c1ab616f30c16e8db0e21e63d5d15d186a3aa637251d6b04ca6a24cb5a869e9e26a856d3929a4cc0cd33c7496a46543061460d5d2d55f2d230a3351951cbd))))
(br 115
(k 8 15 0x5d4b496f2ae35635687aa630666d4726c5bc5d4a19691415bc9cac257413a2c2579751355bd335343044ccd51332d5490af266b382048757c26a5f4bf15f17d04396aba902a197f1435e4b98ba85aa6aa4aae5d838616aa099230e9a8c39955f5bf31e1412fa74ade8baba0e92ec3585a86b28c2ecba8254e924c5d4a997d282534a343c30c5d8932fc3a4d294117630e695753222ea28d7d0bf30d6f4cc6545746445fa6a9996518a9c8b78519390b55bc8150c0bf12699a6a17eae9650e95f417e9984ccb55f461aeaab811257870ca099b2bcb557426d5751d5b)
(k 9 19 0x56c5051b33cb5a864cc27c67837936a98a0867caba3267a8e15b46c505332dc15b47c2ea4e55b57c5f98643c195574b297d149294b50b52ea2a65297a1754ccb750452455d730a30d69995317350c1752bcb79a6a386547d14a0fa2945ad492ceba88dacaa085245357556c5745257530aa9a1e1261ed5f324e90b383e8a394aba82ce5d94a2fc46ca3135254294c289565412aa39412864089f135294a4aea3e88d9225a85a85aaea504a904a8f624ca183e946628b581ec51abaa388b9792d6b288b87d5345ac5d4b5524cd33c594ab843921524595410930abad624c5b0f62b64d85d54146ca50a312617556c59d6b6a465a8e16754ca68448c551c56c56d854cd9509f12626c50c5ac65a92438ad8a9936908baace3e8ad851a8617328d4714929454c9b266669921412722ea5f8cd81d45a8a526cbf1911852fa5fb0e998cf2bead856d335cc33eada8e1412b69994759c14a9982d4b58914cd850ab9d22b65fa6a59421ea9aea196196b7a8ea498629232aae855d4915728e50456d4925445cb59412be61d435d450456caba9219f534332bf8bf922a4848aba9997e15756c4d543048a86a68a6a6630e26cb98ab95b66c57cb9976a4866d5b51d210ba96950cab85d54954c16abaa8e2d6057b3665a8eae8ae8c130e9999a17550c13a3f8af51c5053359cd53c426c5c869a8e1721a6a3ad61a6172afab628e2d6a695b1194ccc515b2662b6a982fa5a8a51969995b2a6a4819a484b7afa2b62e57534d470499a6a185a8a49572b6266b394a16aae96550414a4996f1861ec65abe19a2a64d869866ad6142cda8e5056932426650c232cda8e4d8b48b4aea61d6b15d061aea4385ad332fd411332a68795f0aea8243d5b354df)))))
(br 177
(br 102
(br 109
(br 100
(k 7 14 0xf62e62925cc4dc3296d50c7d13762d6518b16525e5a5431d48913f26e26ea486352f16225eb689bacaa194a53848c6190e548b69470baa1ea49372c46a9aab4aeaa395709faeaa996516552454c6a9652ba9b92f5e43549795326ec58a39791372f29f8b6a5e1574dd6513f62c4dc2929baf25294e2ea35463d6509b9a731e5a56506f26e3d8b4a5e53a864d8153195752ba0fe6a9362ec53421c43d495d4528529366185287b29ca1)
(br 145
(k 7 12 0xae861853abab09731612325cd9515b2ba10a2dc23cb15b45a49b01e4b730d6116129cc50654b491ead95d28417543cb7986142ca88b062ada8b95d59c4791eb28a52ba1695958719b186ca95a08f16f2fe3298615d6bc6f26c30e5d4638a50b78810de47b2a32a4398650850826c8f30c23cbb152768b78508b118611eb2b5e0c32858b29d3d076aea1429e96509b18e1364784d8a998a5baba29d37)
(k 9 17 0x17f15318e624d51533144fc54c5d91e37c638a71ad34628e18ea9af2b4aea0d52a6aeb2a0df6b4c495d25ebe8a98d51da32a538a9aba9e84fcad08f12a2ca2c430c0f2629bea384aa9a4dafa069162a1867a8e32a9f8a1845962be94e0b1534b994211767cad14e6fb3608b29da705896533d6b50c61c8ba9a54c0c30c32b430ca123d9f0ba8a126c654b69752b4df07f29d470a72ce45d8f029d4345c2f46b4284bd5d426c53acabc8a1ad614216e4097112acaa7eb485e460d174fc21d6f08f16f10eb28ae850b2a9f8b129c1652a64095a2843065f4a994727a4d9626fa6e6984795d0d69575a4ae93d2ec2f42e6a398631422c5096211628451c37d3723c22d432b4d357c51cb68b8a7a5342f42b44fc956540a751d690a75749f94d31466429ca394d314b166c5f4b693d054a9a106b696209f906538478a166d952942ba69452a8e1a55753f00a769d5d25452a7e2e257450a8ecab1206995f67c162478699366fa8e4f4c30458508c116eaeb2a32a534c5186a9813f5e4cb2944a8534c716915f4f4c328437c9e8a39175b451cc326cd5023cb7aa68d8c48afaa69b8cd97917945cae826cad162698458cd9be658575951aa16b5bd532dc2a4628a116253a7e0b12844d82c4a70bb14e4486a8cc962c8823d8f5ed9b50d754642a6654b28872fa10e5095a13f28e5b837aa62845e93614a18a25e3c8a11752f41fc3045091e5293618b2245d47909b3143149115218a4a96e7684fcb70b096e5e5472922856b08716f26e51c8f04f56f54c14aa985a4a69532ea628a52c54726cdf0c502443c98aa39571474bc9b0c725451ca106f0ca3165082856f26c5945bd75524978ba83582844b68c1b42857514a4db4e1421422da5d57926d7b0a514239a8e478ba86546b2925086457526c525650b38d5284d182845eb4e2549b51c8730d0f)))
(br 118
(br 186
(k 9 18 0xa392f06bd472864d8b694e25e254a993d2fc25e5f942b489f851d6d16950cb50b52a6332978a39869e854992af8116314bf29a508b385a99659ca12f25b4b995e2dd4728628e28eae94d286538979362d219e59d472a6322a192a19b51ca982cea3b364bca986a89557d990a15c53d053a8e28e30c51d3d0a733c4d88b9472542855366d490c48bd867a8e7359b5246286bd4914950ca384daa608951d995b428ecd92a5c4a53c418a528748a105a986d7a92644285790a9895142a493d0284bc91e6181424798638caf09529d475ecc58254cf56c1861ab6bd4954c061b366f8872d411e6194a2f430ca715e0f6718b751c3329ea5e4da1e18a2da2845299614a478b094e1612da65865ace578d491f0a12d2b38658b493629d6d2e60952d454ac261817ecc94a2a6678528f61522d408f574b896a2a49b14e0f2136b894a10223c204b894a26ca10792ce3725092a61826c5289505994a44b3216aae8f28952ba509aa9e859c2853d3525b5d52baa6a461471ec5d8a39170a3b562ed771772fe18ab4b5a3565a5896d428edaa5e13d2fd230d7820cc75ec5f8b76d426d8b54c54c136a996e21c14e2f657a8e31c5d8b722e3d92f15348dcf0a38f648c2c2d68b760ca985da923e82cd170a4a2e45854c9b1169188792f0a537c0f24d91e1be4f4a702e54737c9e95e22e4bcb31c63d8525172be4bcbb08b14e116578b31362ec8766d37)
(br 202
(k 8 16 0x45ae622eb485084a971584ad8549715e4294cb3122a4b496a61a466649b0b2cc94a16a54842ad2878538a53c56d14e32c61ac23125099616a61ace16a3256d0ad92a5b4f117b0af142ad8b693687aba0e31bb30c314cb5b57351c694b49792e697814a5a867a463c4b4adaa9851c51db55742845faa65e4b4a6e07b5b5430cb1c12ce5ac244549912fe4d857ab62b62ce619428784a97e2da574f1192a6851d5d0ad92ac09711af19b51c9798b0b756c25ed2af68788792f2fc0c343c5b8bf54d9111b2a62a687b0e054ac2664b891a18e3d82d55d0c092a5b4aeaf666420452ae26184a85a89b57410aae966332604a135414211e5bc9b30c658458b7936644bf04a97e67aa6918575534dd3d)
(br 218
(k 9 18 0x284c50d696ab09372e61ad5a5791615c547022cb512ab4a862be5a467a465e971294538718629865489b05496a3246a9720b520418662952b4a8e0cf30d5705aabe19f1ec6a9ad3c5430a914a0ccb3687865a4657cb554d6d1530c38bdb36529e233643c1027899e336a996a22eb98312d59532955f52450c50cb88a195254c54c6246a9122a5490f128657c9192f10f4fc22454aa652adac68b5850abe2f216732c61b5e21e09b43cb516d48d9b2fa12aafa8e3361426198a16e1bea3a6e1422463329b96aa98af96b15f32c22c65b36142a9a7eae8a48408a197a33661cc1a926447056d167574f117b16d3c45ed7d0c328430c979366450f0cb186918a499210f0792fc950d5284704c505f98a54ad2a683628795f5c443cdcada15325e508a9b22c08af94717b14acd92f6942e2284a511a4bc8514918721e48d810f11472846450f5c412226cf10c319948caf9424dd5d3540a151d5d15317f3426055d181152b0a4639a14278ae22464bca9b0e6444bc2dd53067aa630ca392f5ec136a9b16878c1a6e3422922a56d2e26455f2d417b28e57ccd92a12ac1bd2246644b598370466c2cc5fca14bc60d47664355715a53d)
(k 8 14 0x95534136634afa921530cb51d2314743c4f55f0cb4fc09b224f1192a4b32b68c485092a0b357c8785789b51ca1ada28e574c6ae212a18357d6d524142879232da3254d050a4616a21e48da1574b682456d2becc82456d64432231d0f5c53d030d0f06199e91ada50c9b98a0b6a462dab8979142a39435f5d503156116ab0895087ac262937574b986282d4b95757905384598a678d51aa578cc94e2f4314a95a42d46a8c92e426c64a5eb6a8e3066a42dd7f0cc9aab686a8c52da4bd790d50578cb16eadabab8865ad228eb082dd5d2d2c6a7e169033d2f2d55f0b89ad33cf15b54312f064b52679613221430cf4bcf121e48dc10b6a5ebf825461b8238262ad2a682867899e24657c302d7a8e61843c604cca466194a059aba9194716930cc8863cc398b66d612340d0abe5a4b517eb686bd476052f4f5a5))))
(br 120
(k 9 18 0xa384bd6517e5745a816eb294e699920b297a9f858864a7e234a70a493663823ec58ad22c2b67488f18a3d89b2dc1621624d9a614334cbd16e57862c2c56b4fc648a69492dc639660a1143224468952bca49760bd16b5953f0538d2a485ba9a11f2dd5314a112214c92fd17016ead8b361cbf96f2be2e25757516a918294b5a36a48294baa92ab8ba8a50ad1362845fa7aa982bca116a29c22cc51752f622cad91e2954713d4bcc30b599566cc78b8847d9b5d414ab6853b368faeab59770af14a11b116c394eb2a9248c1492d4910b323e528950d2a92ababe1234f45dc11ac5a7a538c51ad2462ee8f92aae85f8c512aad823c5b4b329408b18b29d235953d18aa685f97527aa9816a4a8a74f52f08f88f88b2d416242af2538b597923eba8bc94a14e186528ab8a71165a91e2ce27a5392a1162540cdab6459622d48f08b2bc2da5c48b2945398aa3823cb10952bc5e45a94a1222d24a822d6d29a52812a5a8f62c452aea0af94abc8b6a2e2f2b5aca59861c8b0f629a5945a9222542f25ad650de5298a0b31bc5cc7b0d78deb585cc378f6295650378a517b51cb10f65946b05b4b988366c106cdaca5294722ca750ccf046c6f04496e4592a2d42925d8c32942bc22c1ac6f2d65f8af92f2ae54cad83597308f56d47147524c306f1866394200da52ada67a8614a22414a255175d4b2a924fc0bb23c528a145c3ea9a2362d6918b74f457c23e2dc9552457c9e9424dca693f57448c46d4930cb30a38fa2421164392215d29228e9e90e27a575230af04f5471bc8730ca132c23e30e5258311f54cb704dcb727a5b5535742fc1652dac497e26eaea7e14a4dc69856ca991232454ca51795fcbf52456d4d0579a6a1a2e2a650c9e8bf4bc30e45d49035a92a985ba7a61822c2bcb50de11e61a7a5352326cd5)
(k 9 18 0x13d2844484dad25a8538588a394e458528cd8bcad622cc786b56d31630ecd833e45b36b596557d4305ac8b0ae916bcabe2be5e4b3afa2d656d6951ca996a28e0d6b5a1e678574b599e2d24645ac5389b43d470a3af257422ccf57c5753721c5ac4d850d6b16b22ccf4bc2fc17e64a1e57c0b126cb509b5d4175152bc8ca854ad25a936142b38f610e1691423daea538ad80b49425a9a62c48f15d2e47b16d3364f450c5d5795a41b53726c2bc8b3541671ecc92be52a8e34a1366a97509b5945a42848b11e17916a2c48f0f632d0f0628bc8de8c8b085096d162ba85b4b0b2a234b516d23e52a1e4d83595b18a2b4464bc96d26c5895b2f24d8ad0d6ab659ca12dabe84d8b3ab62b65e57508f0b526d6d5a4d316d0a15255f51c34c16f5d4524a526d0f2bea983d8b4843da52d257ca151cb5a7a6185a8de51c5c85fad20f20f2a382cc6f28e449a64dc9b1222a65c4da9ad16b5245254d0d3574a11471475345ac50cd30a109b5d434cb551d690b31162da69abe28e9b96215d16b2ccd52fa166b291a10e28610e16a378a497e2ea9b86335428eb4937169534b11692342d2baaa64d9920f60d526cb287b4dca504daf61362d2adb360b566d4930e2fcaf9868b81ecd30122a3af259c598f68783d9922fa11e29c29d7d51cb5851d6b43c50d5f14328e648d628e2cc29cb122ccf37c24617e5a822cbf24613f2924584a8f66989b2dc5244a8bd2351712329417e0912944588d2d54927a16aa382f214e26d611955b4d351d7d069a8eb98ba8a382d446b2a6956f2fe32a2e2ba97e2e2afa7a32a16a9e85f8792956d16f2feb2823450b2a2cac38bf2d6a6a466182bd470a3891aa64bc618895b417d51c9f936ae88d2d45242eca9ada30ca5149029c6545c93657cdf51c7b05f8df2924daa629226cc35d418e5a89194e2d6978df14930d65324e9))))
(br 92
(br 118
(k 9 17 0x574574bf54c615690b525e61423ead92a0952eada857b0ab3830cb50e71863a49518523632d6709519e2bc952d44587488726c254831963257558418633d0f0cb48c7382a45e90e1b959d855d409b1e46498a2d4e916b19b3464589b4bd6d0af05a9160a110e65a460b525465afab384a84a94230421c4081eccf0e730c95302284b55d40c337c60afa4dc508c916a74abaa381be508d6992b48255ad04a9b56b4db97b2ceb49ce5c416a6552f2ea12a16a3145d46d567254e75857d0d6a5e08109b4bc26d75314b3824cc50b38871eccf2d46a9ce1694bc4bd7517521c6a9673256d50c0955d4e716b2e65f8cb1672b632c62cb5873ab616e65aeab482fcb50bf43c648b49961261ece75b41ec15e1425a9aa5f8e305fa6e6f8af996aea7e1b548c6d4b517e35a2fc32c39cc51672d45f85aa86eaafa1a9254738bf0bf16ab6b4a17e16a738ea8bf5f59505a8be98a7496708d12a5b4da85b4b5654bf575390c88a1302b88302234cf2baca8c72542541224a8cb48c33ce76940ab8f26792a142645715d412a4dca395376c9f89f94ac2830c126264e954c604ba9852d29798e25e5f8e707b1062be33631e54caf971754dc8b2c588782c9b948c2c2cd9b91ec6d4c2ad2b381cd2325e598ba8ad8bb39c39d710e761c57d6950ccf0e709b30c26c6786198ea99be2466596a05a966136684a1574142c09752ba244951ad5a41872be2cb622cc1e4a135209b2d5810a13621477a5a3302b48598a16444fdb96141ce57c87b4e4fd713553d)
(br 116
(k 9 17 0xb995f11f11e2fd23091aca06395f48c992d53d04a91e18a6f89196a0b54f4b6abe5cd470b68c30c7a2e48d6534c22cbf1425f4b10df2941535942ca3289c92a619a62b6638a518a5b84e5231862845f97a0c337c06faa6c79574f45a8952f2ca9852ea5f5471753164f53f13d0b551c9fada2fa20421c49b1e51d4334c264264b52ba30cbb15705aa1e2f42f56116d30a5e57d51c2dac8a7e0fe5d818f5f463d6d2ea40840a8e2f44c9360b52ec26caf24d4331429c45cbe8be94e578b5051c8d2f65a8ae93d264d30b527a5d834d4730c5b459cb6af64f49f9be3d81322344a96a5e428e5aaba16a9f9a63020fe23c9904093f45c5a95e2dc4dcbb3142fcb79860f627e4d8578cd936a38c337d5b39c22e575612be14e574b5aea1b143cc08274c55f426c5f4df18613a5aaea2b626c3146f84396abe95f5754702758151c07b51c9d13662837c57a8e4286194a17551d575b40df51d610a393628e4e8a55b55317359451d2f17d2ba0a3aba5955b1ec5da6e18a654315b50d2b5a0f609b45cbc84996a7384d9be62873b2a2956d0df09d1022f4b69ce5acafaea16a5e4204df2d66056550cc9)
(br 115
(k 9 17 0x5b4be93712a17d17d59ccf31e19e31e53a5ea18da9852ba0c55f45758532ab386192a1696152f1775d437c9797514eb6a8e1a61a62bcb514e31e2cea399e28e6f8919869e85e45e53f1752ccab85e53f54c1be5882dcb14fcc558437cba863c5b8b25f86fa8e1864fd2f5b45b430a9085f5475b4c525e2da5fa722ae18abc96151cb495361454d651530a755c5e5475d41472d5215745746497e1922fcbe94737d37051cb508113f11ec7b1610a1325a942246204b334c0930f6508771665a8df3542d434c8f14261a7a2ca61c34c2bc90862c5f4bcc529c1aa9796545c28e6a89512f3241929798f1746d4872d4284102d6afa2ea2b4871474f4df50c9b0a126e0b348c30ca118359d5d0595372eaaf8b299e0854e4bf27aab8b384aafa1aa5f58f18f59410eba93d1650c93152f29c2e29e897881162b293212a21cb782ea59d612544396f5f42fa2048757c204bea5e067ace4bc7b040abe5f48763c2545685f42f99e4bc8124cb550cbb069aca1361a660d8537c3157d09b5b44e4bb14730c26c18a4dafa30d750bc8a11262bd3f2722ea2ea56a8643847857a8630a9c8b714730c4e4be90e2d2382ae96d32a68d3f162b3859c59cb50b55d42c247986a38ae84daea9f8b0a864a82dc2d4a10b524d3f2ce4e4bf0b88c5b1e04d9a6c5a46246b38b3a8e5a8c1833c9309b34d232ceae826c23d6751cdf18b28e59cc305ab1e51d434f55b)
(k 8 14 0xb585acaf136a3822ca3a7a1715ad4303d843ad629d4304cace90967175255430c3a869e91669822d530af0af2d4b58438995e45d4a751d0f33c5e45742be3fa7a509431662f24bca195e06353d57cb512f18f5acbc8f61aa5d49e91669a8625e1669ea1e6792610e28e097adaaf89ea862a6b396a6793729434c57887843d472bd6b08b0995f45e5470bca8e8799e29cb109b90e15f21d4709c93243ccf14e26e9797a1a65b8af90f05a4af14a588ba8af8a114a6590e2a60a52c47b26c1421625788b1ec0a14dcb1045ad2439366aa8e1a60b2902698614d351c1ec45a6e588a50d52d6294bf04393664a2e04da7a57d5307b0d322c16aba869d7543c870b3a1e5a53d13d57c28422c8793621e478a517957cb151c5f9862da2e21a6adafa574ab9530698b3a1e57d4721c5f422caf8afafaa390f2c428e87a7a15f2d6162be9a63254333cdf))))
(br 163
(br 116
(k 7 13 0x8f17d26ce72b4528a08e7284df0504beab67395e15eb9823d2315b39c5d55f2e660823c26d1f15b2bc950a09620af24c8f95a07537c578b9a3e508a70ad23c0752fa5691e17b1d4df26d750499be23e2fa4d91e2e656caf14e629a60591490a532a2c936a089e9361648f91e19b26d6f48c5b452afa30a30aa493d11b5b55f1412be5f49517a06991e2bd9f23e12a37d410a51955b57d56c4bc2bd5b5ccb5)
(br 109
(k 8 15 0x26c588534ae96956ca10d19615f4aea465b4ca9363466545849b0ad5b56934c1a650a8216215a3049b1228c84d869a46b78c28ba97a34656c2da0ecd326cc5161304b79ce1522f8d18a48314d327ad191e32c17d7357c09b5b45b5850c55e4b39ce0a739c64ae69784a8a11790bd85f5b4c526c18a096508a568cb08b1149036ada274c2961314528b697a4d8d182eaa494a2eab699530a4d98247826cc1050936528950a135426cb088b3143541e4c123cb707d0d515a304548d613ad1815a6486b5793045eaea4d90e87826c738548a494214232d6732458aea0a126c5f411ed18762c24d8615392fa5ed5b39c0b123d6708f152b08b097530a4d84d845952b6a1e0479420675a49b1ab2c55b09c936b082848f59c2b4b4ada698b4abe628a08c0ad23468795f35419627a5b49b43c57cc9294df)
(k 9 16 0x614458a15f4d308b43c22cb68a15a4c5065a1e5285f4c51425a8509412d26a85a856cb39422ce65aea15b136509aa43832cb518a59c508a6831561614655692da8c8b38a1504584122c298a0c5585752ce878ad8ad95a30a10219c4598a4d810219c9b0b524cc55d42b5670beab653422d6730a509a6588136a090f2853d065ada2ea32d7927aaf8b68588beada628162878df11e4d85cd7517308f68d6708f4841be1beb09624d98a08f2bed18caae621e4d92acd8b989793659c5b44bc9b12f59cc55ec30662826cdf08b2bc0af3145b4b52c42c4bd23d9f56ce705791e25e3d8909750af59c9791616715210e2ce4f4b1244b502da45952b3859c59ccb2e656c8b0c2b5259cad9225898a18a5385b4c52ce1164794a6782044988b5d42da59c91067ab64988b3141aca70588c52bcb79422f6479a60b3922274af0ad97319b5bcafa4229a5cc2ea43ad261466d5d59c0ee2f647b465ac1dd9508f15e45a7a2e69794211e33cb985749111e2756725e5b4c5354f10a11ce0cb142d5865b2a0cb142d59952d456cb096d16a615690ad33c2844d9aa0d518548c7914115e508b515b39c955d413a09194a5b48132c6146792215a4695e15a0e7314df0af3542d433d2332c294a122c5d445985091185354a103688b1bcc523c2466781be568bd5d4578ba94233615e919412d25a9961160de66ccb3548708b15b33c282579693549559c2d43c411665a46b38b3a1e2de24657835a1e16a5ecdf284116b38a139c614bdabe0cd91e6ab5e9e85a8b693d1cebd8b6ae63464589b4bced)))
(br 158
(k 9 20 0x5082dcbf3365acf11b63a428413678836d7112aa0808f36d8b0b55acbd942af84d97b2d636c0d65bcdb244bf3545ac5acbf33c01c4b52cc8b62c2d56b15f5ec43ca09b60592825085797e1e212aa09366a9da0953b43b4b50db304e715f2822d4e94bc2ce5f8a106f11e17543c43ca5284af9b60870d6508b70b70bf22d8b0cab5e21ec38bf1a6644a095f2846b15f1a760c5b92f0c893a13a1cca12fd8b36c28461d2f26cd508b1b67385f9be0a0aea5688794a2d431c5f92a06b1bca10f117e1426acb78b543c2d4e726ced15f3a465aa609d1225b85096f2b6578b79360910f26a459b0e59c56cc5ade2848f1671672bc2c4508204b72b42d6509aab79a618b0c72cc62c8f3555f167166284cb0b30589222342040b24893259cb32d41651a9604cc941264b3167244d50b51624785894e6788786aade57cb3812aa093a0a093a489165f82b64795d15d57c5754135443c2824e85b9a62b660ade5fd95284db175056cae8eaba895304304b10b31365a9ce03d92a5089114a14a608c716a0a932a4a84a96d0b3244b50ad17e16a1523796611e6394a6785785996a2ba6149116f2be60857891294cb0ae9420fa1ac4795e02c942b797f26c26c2ea5a94222cbf057942304b301ac6f2844892a6a9da16a2342b4990b528461456cb50b559c31c2b5651820ea50856cc72d42d5855bc8f0cbaea59431c2cd6d2d55f15f294bf8588910912d4bf3a523)
(br 160
(k 9 14 0xc8852ace192a48a516ad79910cab56b386ac9b58575036d6714a33d7562c17e3766dade62c62d675b42fc6f96f16f1aa0b55b4df26c136cf8b099f36c584a496737c5f4cf55c36cc5abe05a992b785f9b616d2fc579aa1ce6783a4b3ada16d2fcd517d1a75b4a50e9594df56d170c917e1522957514e5e8b795a2c452aca2ea4a8b696505f8eaca8b6848aca1d4bd16d16259c5b4bf2d42deb092a738b68caace2ce528b68d30b12ce67aea788b78c595b23c2749b0a5095244bf15d3c4d50aeace2da2fcd50cb09b2fca51672542d2d29b617633cb68b6b2262c54d792e60fa2deb6ac2ba9da16a15a2d56d2ce16556c16ab78a55b45d45d4bb59c8f08b2fce948c0a51962cd6d16d21cb502fcb55b5750bf36c2fcc909b1791b65f89516613a509aa2ea768324bb16a57c2daaf98e2bce946c2ec6a86d4a536c3559518b14a6557505ac5d89b2ce5a85aad2768594bb3242ca648a53a4192e0969087b822fca532a6d8d55b52f)
(k 9 16 0xa1324df1675fc192cd9e20d516a61436c74acaadb0e1d236c5f9655cc2d55f06ecbf09536d0f02b48717e649b619e76a1e61caf8d60e717537c4a86e4d7ade6da1e1b68c98726c65aa60a5324166909750274b30fa908af9960b757ca1153049916508b32fc2dd6735457ce93c40a12fccb167464db46c2ccb58294c909b2d4b58649672ea8c9be196af82dcd317e324529d28f830669afa1527685cd773a408b59cb98b117a6986287499537c738e93157d14a1832fcdb0b51b618abe8a55b40bf6ec6dadab2aae8b8f38658c585097674a3eaf87697356c2ca678bf8bbace2fce71da2ce5fcdb0e719f36d951871655dc2ee8fb2a5fcb69d20a562430ead8738cd97b2fe748db5b5650749215946db2a16a6d5670e911f66c2eccf32a32c59d7b0bb36d7d55c14a2fa11e34248ace6299e1ab2fc61d5b05b96d3157f17f18ab39b60b359459c176b989b67c654bfab6629ce0478f236cc517e7688f861d1f34c639d2a6a4618a0cb33c748db17ec28df039cc5614246c296ab096554d3905f83a42ec4598a78819e78af63a46d97e08f13a2441eccf3b41222f48f36d0f18b03b98a5d85d9923162ecdb39d670cf1b60c5142325672ec69c5daf6b986a8c917336c2de6d86d9aa87830a4e9921831d4a90a909d26cc584e9b6126458288c92ecc539d6d5352f))))))
(br 102
(br 182
(br 159
(br 109
(k 8 13 0x1822c4d509f2b435a2b4df5d450cd694e13e5957302c5836258b45cae8df26c47ad211626c6548f2ca56813658ad2539a60a9aea4f84796518a69abe1563164f8528a91562ba5198a2240de6283c8ad9755a4ed23c574316ae93e6582ca648fa5680fa64aa64da1e2d2192cc8659625c42ba4d85ac9f2a635a54c9b2a40ea4f98209b6b4196a98a993e524752b435a54c9b19658aea0fa22451c56d1718b2b66f93609b2c44f8ab23cd505584f88722ccb15a1164789b29452443842b3a2eabc8a529d19)
(k 9 15 0xad8910a39530185712925b9168c90f2940bf54d191a64d808726cd351c5ac9f05faa609f60d192d65584f8b59472ac62cb30ab2fd5f37c26c32c2e42e5795ac62c2cca519f31616a5cad6afa8e5accc88f09b2cc54cb5af22951927c26d2f05845f0de2bd8f04595f1fc57a1e624ae9732be4fad615e27c2bd7911ea388c98f26c57ca52ace315d0bf2ac2acb514d04d996ae86596a57d8302c4cb17e13332cc593ec78a5045af24cc26d5d2dd5304f9660872ac1062e63e9624f8ae949224cb05993e2ac34a48af216a8f97eb582ac22c9f15e6588f51cf10a996a2a62fd75173594af85685889f09b13e6aa8e15656c2a45a8b904da8e574ab04f956568bf54d690439560ad2ad8b0ab2fd5f37c1aa27ca997e78837cbf1522946981ecaf069b064da8e13362c26d5b2d629cb70a7594979de648a682dc214ab2fd5f1751a66485a85a90e2fc2d58b03795b2c4a389f05496227c5fad62d655a3230656c3064d9aa2ac2d46ab16b4834ca998726c5f8a306458b5a4ab0ab1364f84fabe649be1652142acc59661652ac448a990ab595b01fc9110a224d522c62c2d65896529c6545b9221662b4594a72acd30d316e29456cab8cbaa617a2a6649a6c884486a9a656d6902fe5f9126a8b10c927d8726cf145c1aa5f85c8ef1530cbaa6c58a98ab60c16ea9ab64bcbf5a438c438c184284fb1217e6aad617e17eb4aa65585a8b715e2ac7b03d96e54c718bf56d0f038c2e51b18b22c46cb327c5b854ca532cb518b18b0b91226a8c589112c5c9c6172438a1ad24f9532d4659560b92acc90a506b27c65c8b0793d232cab2b65fabe0b58d64f95b15618b27cb48a71692ac6246a8af8af27d7309f54ccb0af86f15f2d64293e54ce33c4ed))
(br 163
(br 186
(k 9 17 0x27c579de34c6d853986648ab0e92d423c67c8b5e43993e7188716e34c56cc30ed32c27cdf2d42f46586193e5584f992af8768df037cb56542d4449aa22e0df6e46d8cb73465d9519d372bcb5a69826cef19d1ab17750c6555b2f6cc8dcb5a6f82f26b4df09f30c9b14e6d9922b63242d4d32f569026c790796e417b4cda9312655d502bced1be62ad2408998c09691bb2b65ed790bc9b656dcd17b4cdad1b42a62eeb5b5e0ad8e333c224d507930cb51790e9684c90b50b52258166c18a408896955d1770c09896acdcad61ab5ad9b1790448e92d58934e192ceaa61b6b98cd8b59bf33a5e5b909b182649a55ed490628652042f67683a4a57347906f8ed20444ad21126a85e4ad0d522437ca532411e718768e333c618b394a354648294df22427c648769127496acc8448a50e31d25a85ec449dab497a8787687799216b2241f429c892d4cf08f16a32cbd067912588478ad0a715a3298611211222ccb3540ab204ed09f09f08b93e5596b2040ed2056922ccf07795711623c5dcd6b4a5348108116922cb130c11e27c27c4799e408ed574c50524bb94e314cf0ed0895dc589c60d622c3324094923cc30e311e30c539772f4a53c45cc5ed1f1a60590c320430d5d33cc51960b39926182c83c9862c44da2e1a51952fe6493618262aba6d84f83255d09f30cdb1726a83148114a136648a90d28c36741860fa64b3a4d851ace3155d0d5186458a707915d07930da517a13664a667785495d14e23e1365384087923c2a47d2ce6186784f847986d68b49525741bb23cc316f26d993143323c862ad21691e49b09b324ef0791a526c26d6936c2f4204314b503c98a5287d0a52259918917a665670c50cf98ab485e8812d5ad08918a11214ed79672d55d32ced0d68409e23245a83b479664c30c316a698bd3a523)
(br 106
(k 8 13 0x2beb8848c7957457427c55855abab49be07896956c2bcb123c23c41857ad64f8bd94a2462e448c418f12bc8b3bc3bc6f83d8d31162e4b114a4482ae5888c97a4f827d19294574ab09f08b2c5690ab34c2668c8c788b2b6b48d32bc2be478bd88b15f46c9f1a62ba5a4bb9560b927c5a48b11e5796a71843c4581acab116789222bc1e4232bcb32167664af292528bc93319948c878999e234a2f230d191e2ab8448ce9791e45e4f157415eaea3e4f819963d9d08b5e49f08b2bd6932c34c23eae8b93323c8bc8674591e4b16649181a647972ae830cd32f5690b90f2172b49561be48cb50db0db1822bd5d02bc5e4df1646186f8c336d991990752bcbcabab482f26f8b2574919a664854d7917b37c8d9810db5bc2bc604bd9de37c54d794cc1e45a82f4b15e4618bc9ad37d694649b)
(br 98
(k 8 15 0x22ccf16930c6f811615a408d69626fab6b49862ac22c538568a73bccf1a70478589be4dad229cdb01be3f8a726cb108f33c55c26c4595b5a4c35f45a57334c1021025a4af1221365a47908f1366998607930c699561da5b8214ab1be1be55d6b2b6678b797b15726c34c2dc7930c20426ca9186b4830cd3574db43c22e6d8cf06649b36d5d0792d222c1e429a3c91e6d9860a72ac574cf08f30cd319912216a5484d830cab23c664a71e435ad59992ae33eae91614e33c2449f3045ecae80816ed996942ad8f079156549675a4a695e7685a8791de2dc699d291829415e4093e2ba5a42c9160816b4c0852b3232a5e55d244c30245991022b647986186b89620851692bc2057727c28c91032c9f2041e48f05909f204ae922619da08146cab88d8ddaaecc8ccb0234a32ab79575ec66431e578578479866548b205692e211e27cbb85a8a32455d33cf1)
(k 9 17 0x43c1b6cca321a62ba44867972119664b15a41da33c29d57664205690b15c4f10ad1561e22b6b485a4ab37caf06f95d2d24d9a6648748cca1e1868c8618df17936cc91993c43a48c86795715730cf146c1b68c97d1e232581171066cbd9e25cd9919233291aaeca8cc9191993c56f0c119b21e48c6ad7d2e6bd83bc26ced1925e4c10e92bd81171655330abad63b43b5331571de464af8bda1e3c48f0679e2a18aba3e15f55c998ab071aae8caf2d294a2ba2eeb397b1675a4a182f5691c55757916b28617abcaae2be34c0f64d887695691a628c538b48afa864f9921ad1432acbe8aead656c528f26785e49b1a609f1e4ad0d323cc315d0b10ae936186ad992b495e6f84085917221e48c8909195f57456d6915f2d229cdf08f38c1beb49362f26188f95f32c790618b4996918b48896049995722c57cb7a36768448cf2ba17b33c14e67aae5bc2c4b746c14e224cf2bc10e7688b32c32cc33c409b3b461aae5bc5786ad5f15eae827d232be8d826cc910e1925583a986698bd3a4b5))))
(br 158
(k 9 17 0x2f65acae85a83b4bf1c563d5b5a45a4d318b1a62fc2d55b57c294768665753a4698b28a51aa1912945a9da0791992d4c89da1860a5112cc9dadfaea1822decc8ccaeaca82acd50db1d231ec5aeaaea1ea982d6428a996a2aeb299e16a2ae2aeb5aca618c7859ad659cd516b0caaa6166b5b5e186c59674643168c8594b719e30d8756d1b14d0b53b452832a5aabac48b10b5169534c30c785a91e2455d354b28d28d511731eb28b50a52fc659da1e2618b10d336c15eae9aac5861cb2995336618ca8f12d47156959c29417e5c4b79865a86196e74ab630e24216aaeace18130ead9d2b5833c47876b16c78cc86199e15d3c42b4db62d7f06d8c89da47ade1b96046657559c294604ba96f2d4e954c2a4cc8c306d878986c383a5872d52102cced2d55d04398f6bc5999915d754528a95d42ba6a827c549da5aad2afa460ed5d46d8afb161b6bd85aad297876833d5f1aa1e27696a0d513e5a8db61c3c4ab15f1b6698768d55a543)
(br 161
(k 9 15 0x55c3363555761c5f5692d67182d24f9c621c59813eab916116b482a45ea36ba99e1755a4ab11b1725a4bb3b456c5a4ab37c55c76827ce957c5d4cf0ed266266b595f3bc20cdf0a52ca1955ac8bae66d8d59872ea2ec428af8baaee0ab2b5530baaee57c9f37c77829d7536c664ba8cc93656cd55a4c90cf05388b33cb5afa45c18a2ca56afa16215733cb7ae6539b60bb24433cb30910df33cb50db23c2d4ab57c15f36c19ebcaa65f48b0cf0b7aa66d8be956156af855aee6f82c4db29c1bebaa2eb49a616232445ced09b09b45cd517721c5348bb1e1560d52ad6957c4cd6b08715638c2acc754c2c4bb88d88db3657caf98f2ee5897d1aac38ad95e10261cbe98f22cb505a94629c63c9103794e448b988d956528c391e17754ca6847aae59455d7d315170af1462ac204af9572cc336ab94e35a5d42d4bd5a4ed022c912d45f4316e297d314b10c50abae2484b12a6528b49aa199294a4aea0a5604abacabc8538a508b3156b33cf1)
(br 164
(k 9 17 0x1023322e83c8679021d264afa16e324751532e6266b586195359c978b5abe08b136a9aae76819e90abe236a98304ed2be17e8b8db18767d9b46cf10f1236be97316b0b31868d8ed2fc47d1916743ccf0c30db45c3055332557187042ad65dc18687aced58b391954d3329432420464abe0e31d44ccc95f42364cc9f061d6b4cc8f9861e223667818647ccf3c433cc95ac46d5f1b6ab94a2e621e2d56b16f57d2f6942d68d83c8a99822bcbfa6615366c1822cd9b4cc33c6ad3323eb59e217f4cc2942d6cd9e2abb4a14a4cc6d8678d2a66b585d85fa661335acb315726cf125ec38196d5b0655c13e448b516b2fc2d4e30a52cd1b57c2ae13e29457a664bcb3122b99aa19336660d870778e318636d7321e978b996f54d650ed15336c6b4d28ca16b2664bc791b91b930d5334a52854ca5061aa633c354df5ac6da321822a6528b5a32558464c30ef2dc37cd50a53b4bf16b0a50cf0c2112a9813ebb9be5e4438f2204ed43cb506d96b54cd305acef4cca987496b17730c2fc2d63595a0df1d2998a6af24daa61533b4bd96b4bd0f32430c29a8d8cb868d1f2f24f97b16ab599e1b31862aeb58ed66c30c35e529da87aa6788a69891863a4978768e94cc2b4658b58c33a5535cd75)
(k 8 16 0x316af8628d5156b48355690e32bd0f0c905e9da36d0f5d45d43a4a51aa0c50811e4529862ea2ea5e8c39927783025e94a314294a91d55d4ed1ad17a6aa461810b32a4af1873146a837c768ab314791810c92f4324c89021e57543c3145fc8b0cf9166a85e845a42214c59790c30619169098a08b2f4d561cf118f0ed48c13e71a321e25f81fcf11af19159c3c58f22c1fd230bdaee63d0f6ac30c38cab17e13630c9f1b909b3243bd19091ae27894a1e26298213e1de5e4c090e27cdf3242ee4f8a53545b8448c92f41be5a82049b324c30790c7b5a64b7211209b63cbb902c88628bf0f23242a5910b5322658bf99104db1659cc931e186b79de2de08b2f4bf17f2ae619d29180ad26cc90c32a4588a53bc38cd54657554d33))))))
(br 166
(br 98
(k 6 10 0x8c8d330c51c59cad848a86788488539be6999e14329c1a6a389530cef0788d330ce90ab17e2055d15d284b4a1e2ba788d58b4afa6a46ad793223c8654b485baba9b8f10a11691e4ae956c391b1a95d4ed)
(k 9 18 0x17a17a9b9190bd5a419250967524624d8828549604b08de8ae9b927c658524a1325790c95d5d50558c91862dcd3091112186509aa050af66a85e537594b783545ba6e9995d2bc2945e4d546c2665e830cdf2a430cc68d1b121e2dc850850a6e999b1524aeaeaf28698bf1472ea618a382ad4329ce30ba8a3aba37869ad626e0a151cc33bcd50a3986748142142ae95e2ba524c88bf5d4b485f8f22ba292ba8408a12bc2fc792ad370ad85ba665ecb495e17d6bc285a91a956c6a567137645750caac26442854961d0f3b495121077992ae81e4ed076b4a9b91925437c2ba64a6e2ac2dcc3a1eb284f8bb1562542d64f8ab28413e9b8ab2323c49b16e34a136b28f21371e24d88d028e2798737c9b1de648c09692f2484a49421831565092a578bca366a82855d15d32450d191521923b437d190ab98614264a1e1da324f1525751f45a43c55d1432ba2d62a60f2b495726c16642966ae9362ec8916b2c45247927c1565f89b9364882d2909923b4b5838d372d6ae9426a8b998b09b54c2ad5f1435aca561c1beae82f66cd694dc5a52f61cabaca2ce5ec196b48caaf65acb9a8e3561d2ae8b4af62ba2dc37cae956c5a6e0369aa2f4325655a54306aaba17eb0a6657845d370bd51c244b2a42242c38a384d91f147284d518b16e9b9535745245257955cd30645672c2bd9872ba8d864426d8b06f8bd62d694dc8f88785ead2b3857c698f12f4d68a90644bd71cb2ad2a18559672feae859ca19e2102508751371573c4d5059c59b6213678943224c90718f155c0cb5ac26d536bc74a1e528a95257507190f33c29c29ce334c34cc315d14a2dc2d2aea8e16743c5d569322b59aa14730ce9015ed49421e55d2d22d219b52450967322ba8524a123e644b0b0e8783c8574999562eca118715e5d5692fced255b5))
(br 174
(k 9 14 0x15b3040df6bd615d48c85189b13e13676826c790b734cb50609da2d4ab30e489824d8e318e0c921cd316e08738c5f9566a817e4d9da0bf3b4ab3142dc136c599d1426a8ce98b3bc27cdf26c51874956302509920f1142ce850b6a76aea9baa60cf1beca8719792d437cc50ab236354186579ab32ced18a5d46a99678afe34c3565ecab37d1f1ab1ab0cb5ac5f465b36698c18d30d35ac3a49b1c632d9b5d50f1950b538d1906957532c32c7798a91ac2618cb37e34c2d2769421e2919c632c6f8698df32466ccf0a1077b524a8cb30d9505086f902244c3069af66798a14219648caf0cb0af1a62550f246558254ab5a4d50659423bc37cd319b2f6878dd871b6a32cf15d5670bc99566c25433d9b0c518666ca30952dcf10b51366f986508c911a5785a97a3541e25799e2fa5b9a60df324c916a28c870779da578be9a52dc14632d752f42bc659aa14638ccf43c13615e659da19d6543b575061936648ba99d2f42bc619aa314ef01f4af3bc6296e91ab65d4bd93e29c56caf05793e7783d992050992578a717b27c5ec649566f8bd8b514e69856c7b07d26c6996e0ab15e7184a9de5e8558b4855b5250817aba93e2dc1ecaf1be15669b3a2b634d793553751c234ab864ad61dad5845cb5aae2f69bb0e1da4dc6485bad6352a395e0df30c224c934c1a6ab99e0bea8e11210221c5992a788a396a678b59190815f451c438b33c4c30a14cdaf43c35a6fa322f69b8ca26ec3826cef1d4332508b55f4c91470e92ae2f6d7a1e61c2542ccf11922857d05baf60e92d4509569b9daba837c2f67796e15647d5f2d664847d7d56d6513305fa665d428465a8e2bc55d733c45ccd307897622eadb0e17b47d5f09b2f60b75ec7b0e30791825d4ed2ad3735549)
(k 9 16 0x31e768df0b52d6153324a39e23bc2a66482acce992a39be36a6746bd713b45ac7794719d3b4bd50c3766ac30c6f8ce9da6586482bc8937d7b51d670678ed19214737c9b0ed62d4355c5ec6f99d0d79da2f66f8d5b32645531472f45ed5f1470bdb5a76a861be33276b169b80bd2d4ed1beaf85a8d31ad1de64ad21c60bd324ed0618c954cdf15355d330a99be3545e83d8ce9362aca19da9b8768df03a59b1de4d95b0449da65a4609b1be32d6934c0c51c699b5a9b86b4b89361c63a4a31ad2243b43b4b51864a8cb43d4758414733ced18645c13e5eccf5ac7757f09994a2ae6f8b71330c319e6fad68c808951cdf3542dc285533b437c37d5317664a6e2a62b667876a665ad870509021665284084d94a6f8b59e225e14a5ac9f16b21c5ac5295614a55cc31bb0c355c4393716678838c9f16e12a618255532ac356a997b2b64d8f214238c27cbf0892cc1865087926c4dc2acb310e4a96a7685684494a25459ce31666785ecef0ef5ac6982d49b3b41532aca115b29455c2855326cdf055aa656c28452af65ac51cb595727ce93250f5242be16a12a6989b85d569236559da05e9da5a8559be64ac2a188d8c7aae4cc30c30cc50da9793c4b50b504a9de61b2ab48578c56f4d2995182b496f2ae46c59d993b45842c2769332861daadb5a6643b461aceba843d751ab0c56646b5755a4604ab8678c35a4d337d470f10df1da9995f17b1bb186608c90bb33c43dbd55c2ae5ac3257b34c2d6999612bc57c33c618bb2d626d5761cb50409be09b14a2043a49543c789da13356c4cd6b0b5266b099217b37c166879da1be50c999925fd5708f94304aaf6598a190eab8c90b30d355cdf33d755257d0bd8af8b5b0e1c6879734bc30cba91756c16a051b0e559be5e4c94dd490cf15f07899e8d96a05399e78878aae8b8df0baafa2f219937d1f325690bd2ea34d6b50d65))))
(br 163
(br 106
(k 7 12 0x4e88f8ae8fa5c827cb93bc2ac8f0b496a4d8f10a50f110e48821e2c8f24e8458bd23e4b84e8488972ea37971294f12d26281e4559de478488972e5670ef1411be0912ac4e8a53bc8f14116a0f25289d32c1f4b39729e8136b4af65cd2f06998a1a64649b09114a09743c4793a09d2dcc51e40f26289b324db)
(br 98
(k 9 17 0x33d7d4e4cb5d4b7b721568784babe768479a612e6481724b9da34d690b916913a2d24b9a60a525c45a1e16956c1bd6b57cdf0af1522744cc665390e2b42ae8de0af245773c456c578a913a1bf11e358971162fa5a55b1bc274adaee7385d4d3069a464583c8b38da1264085792233c1e48f056ccf2724cd9f1ab5d48b16932406f5a49c916659e21161a624c4b9671752ce4586996ab48356665692eaad8ad96a5ad5f37c5a4376ba89b13960cb3b360af60cb99332ac15e2446b12e2ea2fa6f9365cd7b19916732ad5866423dbf67cb38ca9676ad691ab5d4abab6739620ba9520baaba3c996918348910b78de3c8be848c9159c152b495d162458d48bf91643cb99675d4cf3c4244156b399e77825d830c1996ba88b37c25c25c0f24da1e6f8f1324a30b986e46b2e626cbe826d755a57b39cb5a5e1e22baaf97304b8b98ce6497d16a2459906657d39c7885e575081665230975cc7913916a06f574f10ab5f4af2361791e22b62e57d23c56cbe96b24c2aebe88fa464b8bc91f1be2fab79362d656d5f1395ccd33a41be07d1e44f92f25cafad25cc4e8b48971362ae06f93656ad24780f2b491eb797309711e4e55f34c4e42be9cb0602a4df56dbd0c1b5634d395a42dd53037c9b12eb489d5ecb99ce1693465cc585ab25c4e84dade09115a6984d96f1623c85885ec9b3560e22723c957136d1b3e4b83c93a4784589d2ea3249f48c27c478a996f1ab0d36546ed532ea2eab4af64d85b95704dade3c8664bd9852ced58b9946655390664b71e4c0aea10218532a45952b48b22d222c698b793a5d56143cdb)
(k 9 17 0x788d312339c304479b637214e6486597a0c910f2f4db10f37c9b0649b62f46f8f12b435a6f972bc887a3e05e8db32cc11921b61b65e8c90d33c4ad0c92e5670cb1411231b63046f8f25a4ad0568919367695216932c5a4db2f439c39c6d97a588a084d8a320454887a9213628d5d0d69525ec25e549b61b6a495d1f45ec2a4b4b5a282a4856ababc8204a306d9964e86d92e13a77ace648b984b9232be648bd0c9504e91d575015e2664bace91843cba8f221ea089e8ba96728cab33ced19201723cafa32c274c959d0f1751673254137c29cf1027d7355cbe84b9e20f2305230df504e90ada7232427c4d8a704f99626c972de23c64a464641825d47d0b7aa64d84bace15326c8f43cdb294162bc8488a30872c567179091116b3847c574adace5690e2ea19e91abaa08592bc21ca08cda46b78518975a4aface19b59c25d5f087146b4a3e658568d7a7a28c978b7ace4788f936768245672b62ba4e4879692beb3902658588fa0b147c9b11e11f43cb495f10f2be10e5696959d750bc89996f2ba5a5671e408143d672d2ba9726f8409a60194239021dca3116b38910b125e4d83a89b1f426c408164ed1023c8b123c56c2eaadace1465589b2e4e706556f50446d7d2be0a52be14aa09be09b5d4c9164b98298648d65cc55c9b2364f8bd3a4b5)))
(br 160
(k 8 15 0x354c38bb0ba9da2ec33cbd0bd3555d0ae9b632a5d58b5bc1a65a8d55a42eec19970d519216a5eb561a611e244d515d6556f1771af5bc2b45295d29256992116b3a922fcb506f8db0b515abcade4d86ed672f4574b3b1687aea1160c597abb9675d46aad2a98d68ad067b0e5e8cf94a35a59cb51671aab486f8d545c28c4789b5bc3b438a59cce9226a837c9b1aa648d297aaeab619e54c196ad9da32e5bc2fd5b3542fcdb01d4b517a2956f3a456c5758b1623b43547699617a3544786a97e6d8ba8ed2cc23cae8f5aea74abe8d8ba97306795f4e58b2de5ac36d694bc2ce524ad0e70ad1521d4df3245886f9d22f41d2598b79361935dc2ccaf15b5bc2bcb5ace2924e8a99673163165bc9b5d4df0871753b43b56732cb506f87532474b2a0a317eb38a99493a45dc588b317e2727485dcc5aa6ba8bb8275775d437ace6f94a0bf5742fca50792745e832d670d59672fd5d244524524b38f2ba92f35533)
(br 158
(k 8 18 0x3c445d690e957d5b0a51522c4182b2856b162e45a8d523d8705a8ef61ce90f119b1654e4b505ab12ba8c28d55a4caace3121d25a8d532ab7ab618709159cb51aaae83bd671da08b14a2756735456ce95ac354354c10b30cb13a13a599aa788789a6166172658ae982272528d7aea2d26a9da1622946a9b62ea332b296f14a74abe918788b29ce2deaf867ad643d570db1e21e25f88c9a639c5fc605670b53721e2caade1e762c182bfb5eaea4635e62d9115d1965bc6358b18b55d5f1752be08b62d571915bc6545bc9b06fade0ed1b6b79836ec8f0ed1ac11655ccf62daf1952deb3a1ea986d8e717b1ce36d5305ab16316b796b2eaaf836d5f5a52f)
(br 164
(k 8 12 0x1b604396a788cd96b35432c2fc6d9aaaf8166af8ea294e946c0bf57ced15f1ab2d6649d28f87487497e19646d5f23204d96f36ca52ca2ae2fcb505297e2de33c36c7697b1acad0b518216abc9af5bcc906d9922d5bf26d7543c36c74ae6a9836cba8b597b3b50f05cce929414a90aca2d615343d7b5d4c91aa09b324678d51da5aa5e1672a6ba85696a16b43c2d6b38c917d26cb509b294df05d50f37cb98f132c1deb38599921672a68c97e12625c1ac9116a16a2748b2a630eb39e26a8c39733a533)
(br 156
(k 9 17 0x2ca1b647cc198ad19ad17304eaf660ce703287394eb99b697874861d7b1a75a52f18518561c1e258832cf12f5650c39763366786786796268c5d91f67c2f425ca95a4c548d6704bcc39775ccbf85dce75ecc54cc60c2dcd305497e3a469abe062aee73a6636c17e3a42fcdb1e25282fced1ce3a4b50d18d1b3e1d568dbf2959957ccb867567312c3866434cbb57da70c3acecd8b39872f66154d0c38af39c4e8d35dc5dc36d87654c502c58739c2d42d4d31a514a3c9d22be6d867d5f04d8ad0d3315210ccb7e748b735ac38624df8df99b704d6b0eb39e2b2a46ad85285f85fcbd2ca6d85e8bf94a74a461b65950f0b917a7382f5650a52c44e9e22421b65e85e9720ea589a610f1d23c4a51a6ca814abb833ca55f41d2918db594790e709f12e33c2c48797f19e738cc9d2918af856ca948cbf22c17d0f2919b62b6788879be11659c2446449b12ebd82c52356c56cdb0e92ece761c3c42466dafe2e4ca93a0b98a6af6409676cc59c788bf11f2be74a461993a45f9675f4069654bf0bb43cdb34cc50c39025a46583b4bf0ed0b29ceb3b0e67832c9d3c42becc9be08b0ea3b45eb0e294e91211622b66f83a9d22f4d32d557)
(k 8 15 0xc539c87839c6da42242b9b0e0c52a662cdb5d443c61c3149d39c1b687aeabd82a46d99205f9526d8c59793242a4ed0c1ace54c25c2a49b5ec2a57339cc50db17539cbd1aab485e817f1e4614f1274604d69222f4bf25e6a83a84b9750f22ec5798a7486296f2f618ab59be15b0b12dc614549da2b667c704caade32aaba4615212e58afa62815ead92628c56c9709098a0d65f93a649ce17e3a42ee5bd5b18b2ac62c8b39c3a473873916cd85f8b3b225d45bca30ab97e2f65d56f39c12e3bcc90baab6b79d20b51de116cc84b84e9deb38f26aa4604597e16a3bc5cace6aa321670d62d63c49d1ac558971223764597e6a82dd7f25e17ebbb1626c324c185a85189b5dd7504daeec8816abbb166456737d0f54d33))))))))))))))))
(vacT 126))))
(vacT 131)))
(vacT 129))

end OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3

open OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro c hl hr h0 e129 e131 e162 e142 e126 hne hav
  exact useF (by decide) closedS (by simp [e129, e131, e162, e142, e126]) hl (hl.trans hr.symm) h0 hne (not_goal hav)

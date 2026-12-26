import OMAReductions.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_17.R2.H3.R1.H1.R1.H4.R1.H4.R1.H1.R1.H2.R1.H4`.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 279 cells and 17 blue terms.
-/

namespace OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4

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


lemma k (g c : Nat) {s : Nat × Nat}
    (hk : reject3 279 g 3 2 2 5 20 c s = true := by decide +kernel) : ClosedState 279 s :=
  reject3_sound (by decide) hk
lemma e (c : Nat) {s : Nat × Nat}
    (hk : reject3 279 8 3 2 2 5 20 c s = true := by decide +kernel) : ClosedState 279 s :=
  reject3_sound (by decide) hk
lemma q (c : Nat) {s : Nat × Nat}
    (hk : reject3 279 7 3 2 2 5 20 c s = true := by decide +kernel) : ClosedState 279 s :=
  reject3_sound (by decide) hk
lemma j {s : Nat × Nat} (p : Nat)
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

/-- Root state for a blue first agreement at pair `k` with `c 128` red. -/
def rootF (k : Nat) : Nat × Nat :=
  (Nat.lor 0 (Nat.shiftLeft 1 128),
    Nat.lor (Nat.lor (Nat.lor 0 (Nat.shiftLeft 1 150)) (Nat.shiftLeft 1 (128 + k))) (Nat.shiftLeft 1 (150 - k)))
lemma right_blue {c : Nat → Bool} {k : Nat} (hk : 0 < k) (h0 : c 128 = true)
    (hne : ∀ j : ℕ, j < k → c (128 + j) ≠ c (150 - j)) : c 150 = false := by
  have h := hne 0 hk
  simp only [Nat.add_zero, Nat.sub_zero, h0] at h
  cases hr : c 150 <;> simp_all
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
    ClosedP 4 [(129, true), (130, false), (131, true), (162, false), (142, true), (180, false), (144, false), (174, true), (160, false), (159, false), (157, true)] (rootF 4) ∧
    ClosedP 4 [(129, false), (130, true), (131, true), (141, false), (144, false), (156, true)] (rootF 4) ∧
    ClosedP 4 [(129, false), (130, true), (131, true), (141, false), (144, false), (156, false), (138, true)] (rootF 4) ∧
    ClosedP 4 [(129, false), (130, true), (131, true), (141, false), (144, false), (156, false), (138, false), (135, true), (152, true), (162, false)] (rootF 4) ∧
    ClosedP 4 [(129, false), (130, true), (131, true), (141, false), (144, false), (156, false), (138, false), (135, true), (152, false), (154, true)] (rootF 4) :=
  ⟨(pb 1
(pb 2
(vacF 130)
(pb 3
(brp 162
(vacF 162)
(brp 142
(brp 180
(vacF 180)
(brp 144
(vacF 144)
(brp 174
(brp 160
(vacF 160)
(brp 159
(vacF 159)
(brp 157
(up (j 170
(j 90
(j 179
(q 0x65ce7b0e3da1e66aada32ec1b321bf664bdb2a0abb32cb97b19957d7d0c399706f9ab2156d7143ba3156d16e60b423426bc714ec9a16641be63dc31a16ec31e67b5a6bcca8e18ca98f6eccd8cc867b86d7bca37831ed6b8667c33ce499f684caaee33268411a6b83799e28cc50af3846bc3044c99e5b9e6c48d68718df70c39c6b8c48d68d762c38cbd2dd971bd0bd02adcf62c79684e11ad32e6245f59f03cdc95f5af5ed61)
(j 123
(e 0x30c5386188d2fc1bc798182ab9e64d861abe18b2d6af9772c20c15dc55cb0b1e16d63cafa8e4d97a2ee08d3056d324d70c78379825e857c0924484a982c797a46842842b1e649c60bd1f433e6ed8f324b707d0fe16e5f8a10891425dc5f8d757c18f224afa8e24c5b8bd26cd50c4b425e41ae62ccf95717ac4b323123125e9aa2f2354715992146f4d79b535a39ebeac215e23c4a85ddaf09b12ac7861aae378a30c929c14627c4ab42624be9792d66b8255af33e15e11a1c6478af6bc4bb1e5e95f6c4e1)
(j 137
(q 0x2f6d886c577264609613b4332449611366a83549b187332af8b68c3af630eaf91a17a5b8b08931561564d8b7304e30b715f5e4be8c50d5182b68d5987624274c38b75ece70d8961342182c491a2ae5dc2ee769875ec62466ced63c9b17931227419e71982136ccabe31239c304cf10a629be1895e4bb8cf837b1e4585b5a1362214285790e316635cd51a1584790c33623625dcd71aa2ae62d61274e1)
(e 0x1950e76248d0ed3140a9b9e6ada1584cc98938431eab9870d718a4f8ad95e1a10af51d890c49c2cc84d8991e41e48517b584df28c61c39ecb8e7b3ebb82e2d2aae5dc5dd6b0d7584c50c50c55dc3f83cc6198a518e2b2a33c68428d9f23439c4b8eb2dd890342bbb5ac4ada04db1663cbe9976c426d8933e1ce428d89895dd5f2fc32e16363ca3b12312bd95f0579792f64295f6c59b15f051ce326c62857963384234709e61e65bb120da0e11e4578b7215b11246241dad6abe142708b73545dc1bd8f18b5f45dc58c57b1e15ecfaf605fb9e58d9f1ad63d970af0bd66d89584cd))))
(j 72
(e 0x1c21a24a85ed670af384bd22636c38422cbd3342bc5e8df061cc32546ad67384608db15f15f6246ace11be6686699e378768d10609c66a86a9c215e33c950e11366d9121a219e214e10cf0cf384b728c2f4668bb96e08508d5842dd893342744c8af0af136459aa0de17abb8c5ac22bcd13bc19a618136559126a8629466f8b09b65f8709572f62ee584ab85eb62182c48c4af6898b384ab125b42357b1362dca31bd2f61862f4628d51a1254e11dac186c473d8968465c68589584bf0a30c52145ed6136ce7)
(j 102
(e 0x3161c2cf842837abe33e4f87f0a733c6faf61c257c61caf84d8a737c5786099ebd82747f67dc30b707f57c709161be10a3055f08b182cf9d613e2bc384cf1be518234709970d08f2c7ac20955ec63d5f30416e448951426a86f8ef17b1be584bc82cc6f6c58f2141aa6c4ef56cc905b8f3624235b10c52be608cbac20c90f2284ef1363685842145bb62355771b157c225891fc3bc124be85d10a5846091a17d31246abe0c313e4698a0c914277877b4a6259515f0c90f27799eab85b8c528cbf)
(j 96
(q 0xb38f755c8d1d6b686d89515628cc50c79461ee59d9f2dc17a27c75b3e1eeababe0d10bd38c4a8e49926c48d0db0f72ac57c6796159c3dcc92dc22636ce731438c2acdf26d7b06f1575dc7581bcbb8399e6ab8abac238228d9f0733acc508d18ab684a8eb1ee5b86f8c78ed354654db26cbf)
(e 0x2f6c4868ac217b344584c50b73547089217a3545f4e118407b9de16733e66d855ed6116171436c851aae4992037d7b58451b0a2ae2c251b42342d28314855e479064859c6db1e39cc517a42859cc926417aab9aa1e6c4b32192192bc84a8a31b6c48792841de2f6584953441fc17a4aaf66a8bd9c21895ec15e5089b354f70d50a7324689be16137cdb0db3ac3442bcc528cab0648df1ae1926a9ee2f62acdb0e11aa36ce76c41e62144cad607971418ae286290accaae0deaae628648d13bd611a111218a18a508997241ae44b321d3664d162419555d991575e4724ccb12584d5077aee2dc55c1aa7baee6486aabe0d53bc758db0c93dcbd19f15f1ccd16c4bf)))))
(j 175
(j 179
(e 0x5a8e09855f42fac686a8c293a30430cfd324634b68c7848b1a665790649c63547087088537da92d41a32f670daf0e199eec96a0cf2d4bf033cb52b42d49518a614a1625c50f70d51c5634c91c518b0f7634c39492fada8d5b0235ec48c69af6a4b50c6992c2ad61791e4768608df13abe84a88d2fa5f85f8d504b9aa7e8b68598bb16e2fd6512a608c50c133227585324197634bbb5618116ec68e4afaa48244c0b8a38ad6846d8d33eda8da8d538a7baf216e2fc4e91b0b2b5ef085c9eed48b2b122ca3026a46ad79715992d5a7)
(e 0x31a62c7d18b38a4d8b918b6b4316cc989794604568d5312bc8708d58de33c68d4709f5ac304c935cb50cf09d0b72d4d51a70df16e1bec78cc9da5a85a9c531275b5a5f86084eaf20bc9ee6a827d573142f5652fc714d48d498a312d78d7b4a312cc8d7b0219e6058b070b8a264714332e2bea402d29aa0f7785890e2bb226431ae29a53542458946c60417ad2bca17a214714d51f42dd650c5b4a594cdb9a181355b56c4624e298abc96a898d88d28c95b58507696a2341af3b46b96a2146099e07696a6a85ab4a16abe85a86a8665e52d5790cf11a5fb3e668354bf0d52742dc5f98228419e35e6fb262f27159b32e1aa4e8678d792235eb68d730435cbc868d7933c385af664c396a898594cd0c69926a85098219e1aa385c50d503b9aa106679420e2b52569be2fdaf0d50d538c3243548b6ac678bf5e42f261cc92da182be96b35cb53dd49))
(e 0x2c2648708ccb2e0c95857b0ef1c2c4b0a69406fb82bd9570d4b7ae28bdb0ab395b19f06facebd8deaaeb098a2ae2cab3812a62ac233e33c594df59d7b19f0a31af5ed672dcc10950ad98a6d86f8cf14212a5c8d48ad32467c67856875594c105992e0f2578598af37c55cc1315673f428cab8b08609a55dc315572b65ed130b098a5f8cb8df05995e2fc6fb9e1ab3066bcfd08b15e67c5f9ab65d610af1be35ed49a12c2bd8568de8cb8bf306e799931433d7b0c13f55759c1be0c17146bd6573c315bd2c638accace1c359c4595b2f289b125a8bd86297e1632fd6d1a51b6ad99317744c5247e97b32e5b4adb0659c18a37d6731626213eadb4a05397e17e4789f3144db2e1b659d6d042b8a6946497d0df60ce104784a99eb39833f5571132ce2f259d6516715b5f4b6979714226382122bc97e628e085ab8ab3b4218a2b659d7d15b694db62587))))
(vacT 157))))
(vacT 174))))
(vacT 142)))
(vacT 131)))
(vacT 129)),
(pb 1
(vacF 129)
(pb 2
(pb 3
(brp 141
(vacF 141)
(brp 144
(vacF 144)
(brp 156
(up (j 105
(j 97
(j 183
(j 71
(j 171
(e 0x19e322346ac8ae9a3222b4866888a1e3e4d08db0cd73d9b5dc5a4e7943336b287a8870871eabb89d4d426abb9435f46e4ca97d31a5842f5a30c697d444a1aee346b293563c19e2b59b37e36cc78575595dcbe8e18ce8b51f2cd8cdb165f53542c654cb98f2ee1916acc79976e430287b4615928ac8b861856f4ac98d2ba654bbad216a36c2d51166c674c48d5a8665c5eafaa98cd8b2b4617d6acd1a260bcb7e312898bcbde30a709976ac80d8f17972c3855b185226385a30f566d951a316565c5959b4c466c6fda356474c56cbcb5605ab9a9a95d68d7748c0d2538629320f91b63499a26a5682e55d3644e8988c79ea364b51cd0b5594ac85aa625e83d4b908d314ae848cf52d45e8c690b16a6c86c93a4a8ce93d1a3634be95d3055f)
(j 59
(e 0x1232224d4b296a12a1593d45a89209212a5aaca18a578a295959c5bb1a222608578bb3648d0b50a99232d4f51493a4608ac8b91762d4888b736416a7a9593155d1650eb1e2292748e11652e47d182be836d652fa54caf91133422248c6c88d0b5264f51d212a1ea2e97d1b2234e10f511a11a4a9821676245a4c399150cb907a9321ea4aabe9e80cc7c858c91124669de1465c8d9026248946628c79722bcf10c118e132224225112d448c889352b2248cd3d4bd1a32ca222335532be302ad898a921d2a283a54905a9d6888bd5e4254625852922f56301165a8cd54d111115dc624b38bba86919412b22b29a95f3d4564ad94942cad)
(j 199
(e 0xad05693518a5649524618c334919de57856417644c95634a491a0e157c255594f46149d3640b554caf9590b55249a93a1b218ac68ac9721b64e84a9852925a91a28a66428ace9432ce4a81bc8b12a4d58529256868d590d8aca5a5234f45145945956948ccd3d4614668ad1855943ad990e0b0a181282c2aca31a3d42b4eb0cd3cd9922c9a845a92182274524b50452924d4ad18a77a222861dea98b48911b239a6753356419556c305a32ce62d5960489862c5f59d3bcb386f0ef68c33a6c4ef5dcb0ac61e219a998a993a1e21c4a30a32b25a4c10950e213a2bc89165264b53d4bd)
(j 213
(e 0x16a2464e8d095a3789196e13a9a9ea16e16e4e9b20fa1ea4e8c50691e6668a99352b5110cd09d15a70866aba4d4384384ad1d2a48ae8cd0cd5144e9ea1494f41c22e48d574614c513a6c9b62bc3024c4bb963444222a985250f19abb95f022b0a4d43045ca7a5752316928a6d9ea1115dc5dd232bcef0cd0224a33345a8a98b52be4e9ea26a48caf09d364f910b15d48cbb870a92292b2836d0b06da16ae93d0db274d904e8c16846142b5650b55752309d36c3044ea6a0b3aba379b27a92a01acef6c5231b64d40fa5c8710d60889231ac6d8e242cb19221632441f4f133c33cc1135274a300e2bb96348cef0891f2be8378919320de448918e27a9352d41f26e4d09113d457d311b60ef4c57d5a45dc3044e9ea13a6da1e364bd)
(e 0xad2fa33413a77877922122788f319e5e8388db03ea165b8a9af258c4e9b21b637e197574ccb36372d1ab22b2575410acb365dd3503ca1eaf8af99b2b29189a92354cf51232fa2465f4a09492ba4d59b2ca1b2678f315d0bd565bf056b7218e3659754c3d45e89d5dd1106d89d5747c83bd3116556444cbb8788ef4c59d2f45642f55f0bd216b2b0219a2f49a8d95241f268c62c6699d5745eab2141564c38d1867abacd86396e3366daca15966cbba6a16aaf89aaa62ca1f25a9590d1a1e6355303e96aaea467a84616e2ca4d42b425463b7eaca162220b5444ef0c51b24a8f9043891132888ac9b25e84a842c951f27496e2c2565355dc1deb287087a96aae8df9a3564384c748caf)))))
(j 137
(e 0x19aaea2255cad8575490c78af2ee8baaebe8334f91722ac1722aeb48b49492ad8f30e2e6df8a4b4e15a858de0ad16a524e90e955c5e8a29babe855a2218e2b42fcb936d650f50568ee2ce5c9791e22f263ab610e2fc2f421cf55742fd792d2bb8aeac21795dcc798d19503eb9abbabaab862463d7b55d7d0f515631d6548c1baa280af59d8f514f505dd5b19e7aaba0dd2bd610569d2a4a6a15d2e4172274d93842bcad0ad17e5e82fcbd15e628dd028caf2743745147d364608bd3e4177304304ad17a638609563c44e812a5384e95e372d19952eac786fc4e8de21d2318f06b2bc43b3609d29c43aee15d31c5e99ec587c8bd31433633d5d0af63d673d42b431caf09515a11a578ee08d6342545c977574d93a559)
(j 60
(j 136
(k 6 0x5385596a18e6e82aca73341ea7786e8459ea638ab2b42ca5e48d2fa11aae8678a71f42867a95a5c8708db1523bc9d)
(j 122
(q 0x1f2a286e98d5658f0c70aeb16acaee0952b4aea820952ee379812b2a9813129da11bc5755957c1ba6758113a634bc8c58a0aeeae8ae8e1b3aaca6a2be1722be5649a92ac589aaf228257c22d593150b1531562bc2e4a31352b44e8569321462ac5c8ad22c3044e9f22ae5749e8a994654853857585274558a19724a8c68c6af2372ba93d2ca0ee2bc951d135aae96a9182b4b90a99416149d28a31cdb)
(e 0x15d4d4b28614bc94e14e5d85490ebb86e9352fa14e6689d60463531043d351356059b0b0a6ac784d58154cb28ceafaa286e8cd0cf3143149d15aac8514589ba274568779d23354905c8b70b729ce10b936c54c709810a318eb184a8dd15aa29d23ac674ad8cd0cea46988eb19d0b92ec56ab213d254334c133ac086d9351355f4bc90b51557026a4595a2443e81c97d2ba4a88d08d28a549d206f2b4f11ba335491dc3746286e87096e32e514ac8ac9575ed7d45c0de1f25b959514374c731e18a55aca1573842744684e9ba2b5450ce98aaca6a2c651427559504564254539c215a788ef48caf)))
(j 49
(j 93
(k 6 0xc50bd08d17a608ac98f3341a45793a1722755f3bc274dd1b20ab43c2eeaca1619e5dd3509a9822a42a4b39562e41f4c293ac782e45594563cbba8213aaf9ea08d5145e85d0b913a2f4538ad564f1)
(j 214
(q 0xd91221ea384779561cc7887a98508b91174c3eaee26aa293a0771b2a2821d1126a515531453d5671872ce5f4afac62ee5948881f45e9721ea7885e9852224ea820d95045b82344e9b26d8aea6aa2b161b62b654d1115e15f334b1a920a72344e9b21823346149d3d579)
(j 192
(q 0x2ca4d41f4568558ad2442ac9517a15662ab219aaf87a8222548ca3644a8832fc4f4970a72ac6784c888922778244609ba1222c4cd17a43aa60911526687d0950ee5683b9ba27a3742a4cd2bc264549ea27a12a6e9b2a284a8254488ee25c4388311659cbd0eb27a27a6c8fa0fa2f57d1312ce5697226a31e4d41f2be93545c26a5651722226252462afabbba657c9d)
(e 0x15d15d50455c66d8b19b31ea08c5abe12aa99ea28257ca99d62ba57c15d3654145c445531535f5631530bf0ee2b53517d0ad2fa5e53552443cc78dcaa6504f518f3654515d0ad1f23e813a7c8d21167a91162c316274f509d0fa6c92a156156ce97a2fe25433d1759c156ae84e92a2f4c556457c1c2888beae61de7aaa655c13a54caf97aaca622fa15e8b8b285e8af5f577098afaaf828a5d43d53d1f4b18b1957314c59460de2f212ac5a8a5f5bb63c1ea3790e1b21ea5188715e5b82dd1759c2e422cf505c9ea4a8ae8c5364156274952bc0f5224cd09530429c9d18a7c85c8ab2f5590a70970a92ee378cf2e45585c8ab3bc3bc9d0c51722748744597))))
(j 93
(q 0x564c79de2927484c8c13d40e92446cab21b2b1ac206b0e622453887b0a132579ea0e626ac29de2d49d05753508713559d232b27a8778ee1573d4b28488f558c275592ba888db1573a41eaae9b25c83b8f5099364578ab9de0af314bd3c414126a2a4f563c2a43d46c92a274254cf0e92bc5c86d95a858ab829c870d6282419ea1dc2b4af1b2bb8488f1034aae26aa489a95e778d945d45)
(j 192
(j 16
(e 0x6287d5d45253514905a97a988c50bd18255cac94559d7d17d6b42ac2f46285f4952d47d674156a995b17212a7ab1a05d2222bc8717a1451622ac8729c4587d0ab314cd0710c68ca4c8c50cd1f45e83a54531618b364578e61d22b26c98e4a85e8c12acdd06655717a5257d054a2259c748548bd1d16257d0c3acec7aa62c62d42545c8a93d41727a97a9181acd9199305594f416a29c870bf16a4587c87a8d91ac3d4c588e2d42d5670b54c49513120c3747a8fa1162d42d4873149d)
(e 0x2545189a90656949062aaebe853848a926e812e6d952524cd0e108717ec28ef27436cbe923167564705450cf0db4f46e8cd19d2e6beaae30e5f4ab8cd3bc376ababe2be5f46e8be99aa48ee1b628ab2859cdb54c2c69ea462464e84eabe19d4f4254dd0f9275593641ba1ba558ad1311de488c554c315652c60ad27a5f4c12b6ab83e8cd18aac82d5991524d49d4445941522744ca2236c2e42b4ef14e12a67a46a983bc9d0c517243899091b3a4aaee28a55d350ad0d92546689d56427467abe7a85f5571614d4095594bb96e0d62fa3e9674d54506c8e92549a8f95640953655948caf))
(q 0xa08ae8669f22555903e4695645f55f17d48d5706f16ea485384aa7a314112a29ba0a7514254b934248c2555923416a3793a6c83bc639462dc564af0378fa5384688919c31a918919412be4a92e2462b27c82192a4382a5a10a9952c795920cf503e85491a5c85495627463a2212e2ee1de98afa1311d6be90e0a321c4e8af09d20c21cab0af25d110519de2e4bc854cef5f421d7548cbd)))))))
(j 135
(j 169
(j 103
(k 6 0x56a8a738dd06c98e0ba5c85c9262b424c950459ce63cab3842f463c7c9561564a81e5792ce2fe59c9331cf5)
(j 153
(e 0x5d45d4e75142d2a2832aba9eabcb1e1de1deba98f0ba9bb63cd3af2c080f2322c0b1e36463d115a431e22c639ea31e5e8d95d58b01e5353d417a438c5849a8a126c09debaafe17e39c438708dd5145e4bf987093634c78c68cd6046253d043b5663d8b3d5670bd0c744413a418604bd18f2a44a8c8a6a43859dab23cf518f36410e5c85598a1f2479cebb8172c58ad11e254f517a364645811ce2ea5dc3d45e975302c5b1e15a24c2fd8f0b918d2b4e759d59)
(j 213
(e 0xb9604b390e17217259d8106f274e717e2be3d42d43d5872bec091e06f1cec38bcb1e2d21deba97923c12a3e4b5152b3a8a0bf15a3387a9360a2916569ce0ce438468708f52b45dc5699a15a4a8292c39de51430277aee0452b48b0931773d4952d48f0739ea1ce438bf0569c226a30ac587caee7a8498db26aa286c92a4793a3583c8af91e514524c29ea0f23d43d48f126364950c519a172c784792a0ceafb0206962cc08a198b5140d91bc27b0e57c8f3e46541bb63d8106f39d691875cc2f2c08b957c26c9d2a4a7)
(j 223
(e 0xc67a9110633645e4930c514507d3d46918b44451463cc3a865e4629263c8bc8f50dd0fa888d90ca97a2f23e92612a364dd87a9bb24cc56042c2614e10573ac5383225e493514c0b0e62c30e6049357cbb91e18d30a7589b17f35a07d5e462b0230e4795924c30eb48c5aee30ec08ae96561418f634a730231d730ca94e30e63cbb9de11e4589a98ebc9ea1222ac62dad17723c335591870ab5e43d4c56051104e97e2b223c255810c0b1a274a929c2a4c73646b)
(e 0x13d1692ea31eb9b1a1b730ec7aca145152c7af22e62ea5958f1b2c5824cc7a8a28a738aeab21b263d8b18b3157f0b0b1a5a4b98634d962c3e5650a90e726d7909b11e4aaae08f314bc839d8d3d463c26c19cad0a955d791872f24784788759d452b216723c2f42a4ad5e45d4b3877b0e254c56041752ca7ab0e28a2eac3a8630ec087a89b0c6936348d90c7a2255c7a88f6158b0a92ca2d2594f50a96044a98a1ea302514ef0a961419a7793631d7929de7)))))
(j 171
(e 0xac8cbabaaf8db18563c5753518b0ad38431e48d1327432a4eab208f19ad58628479de39cbb19ebbafa2b26149a830a7092a2b2778629b630e9aafa2be135222c59815f45f5772a40d957d8b2eeae8be8af8ae33c4997a15f63444cbbafa1ce2ee88aba2f2574f507a93a12a59d5d565992e42be4784d46c8db57cc7b1644c5945e55f31ec08318db12a33c5daee18536466ab2b0861c7c845b36738db0e71b65f54d0ce98b594336b28a90e9926c3ace2fa5357963c5f46058b1736cc3564385c9ce302478a766d350cd13a13a2e55d31eac8d5823cef152e985705c89a9ea478e715e5d8cf5dd45)
(j 161
(q 0x2e6156918b9aca0bd956ac9610d5a62be8cda8ab3862d352821c239d7d2ce5858709513a2acb0832eca9a50f95f42e5755658b0d2b2ab284cd595142a45c8c392a5944cd5959d8f0524b985a89b39c5ea62be8beab211e2f465c5d9b2c585e4b9a622f423c6cb1612aac84a8254cf62cf52e55f)
(j 175
(e 0x9b27469524304709ce19a1de23c7393a5e84eab20b50a711e7a8538bd09e9352ba254a710e23cf526c9d62c39c7587cb16356c086c88f13a39d595845341c25489504ab56479b215d565730eb2f42a4c09312b22b25e9ce2ba29a628d585db164a8ae89d0c59592553d1645484797a7a97209d0a70fa1364e9b226229ac089893a499c20e612a498b509e9265485395a0d62e64990616a4e8cb83ea6a26a3c8359264d8cb8a70b50c096a4a8c124c8f3d43d46787a92622c24c8f2f4c7)
(e 0xdcab23925e4334c5839d45135332c58bab0a4e8b95658f2ba05e863a2213a9a9eac597d1695241ea5cd5d1cea287c85792a2e410e4d4f51cea284d8f531d4d08f0e72e4be85789b11e1366084e97a7c8578b908315a2e44784d84e91e609ea3645e98e1c22b41c24e84d98531c56820cc730426cb911e7a83164e9ea23cbd18b11e6c92aacaee0cd9735dc5941562464a9eabbb16ae85684eb3a15a17d5dc8f0e7274664beb1e0bd63c7397299815e63d333d422c5e9ce55817a63b3a2ac2acb95755907a8c698528236631a54af2575a72e4156c68bd9770bb95ed9b62574c3afaa68cd81522fce15dc6e95e0ad24d6508717e1ba57b1e15206f2a49a9161264d46d88311e5c9ce14d24c22c534b292ac7831d331f21825044e92a2eeaeab20ab30418e568952e44ea6a29a156bb8932a4f551567)))))
(j 171
(j 175
(e 0x1724583c4e19612ec26c571dc2faac8f90ac9e22b23499a53831e538ba4d41ce364a75645f17d0c50b55f46706722c27431ee99bb39cc59bf17c9306906c94ec08932fc2625e4a702f82f90ea98f1179302634c71815f597074b0232e32ebe97217a7899e05892e21d970d60be1a43e5810bc8be7a94e116374930be9722f224cc733c7917d2c23c4bb04eb3a5f84a84a9d20d23848b1b62c632eacafa15a788df9ea334334f90bc9e25f47c97a47a460f10b131c4e94e2fa5e43cc7d2e4568548953a42f6ac9970930e15f47c87c8973d58b07907921d770ad2fa5e462ac60c55344e8ad6046f07498b254244c733c5dccd8aeb1618b3857d063b2e62d6323d0b)
(j 119
(q 0x18b2f2c78aeb36316bbbaa15a2f4bb98e182a9861cc10c15e462afa29a17a5657d2742ca458c585d89d5f4a999a29a2f4a98f919ac08c78d58c28bd3c426cb90af274b0afa31e684bea9a17d2e56558c62c459532c215a788a99f218518a7c93a3660f262878b3a31660afa12254c54c9b1851364e99aac83e4a711614e19e2fa538f22f2c08668a1979152be9763b8c781f5ab5f4bc8568cd644690cd2bc2d49351517)
(j 103
(e 0x629d215a70afa1912fa4a8bd5dc12ac788b17ac587085483b8a93345a839ca92b54515c18f28c668a716a47ac22b20ad384254f517a47aa631a28a634a90a99529e8384ad9452a54d0b50ea23c3c85951732a31ec69d23cc7a92a12a3d42555928aae8568514e91e63d495046b1a5484a8a99529e84a85e5452a54d1591ea5155d6fc31a468cd9592a69e8c59455348b0f52f429a5485495a2f445c708f5254ae8b2ab61c2a2ace0691e4093254b53841731dce12221a4a908939c798bd5f4b905f9461975649b16259cbe8468334a72444983b95e28c07d1e4be8cd1dc9b45cf11591bf2b2b98568a32fa2544daee1d2cd845b160ea2ee322bd9612b61d2b985357b2e6bcb7e136c58588b91ba2f43d4b522c2e674afac08cd87531622c604b28c895b5ddbf2fa47891823cf52f217aac8b294d4c423d456fc5e57d65c0ad5e5bf2bab38364a30de1dc2bc5392226c1e4935fcc7)
(j 191
(e 0x5f4b3b0a4e824ccbab27884449a97d12abb98e5141e25155b2a624c99862c655532a4b09451e218f2a654ace31c63c42d652b248ca9899ace4a8be3162a4a994515328a2745905c952274631612a63b8c716118e54c4e945254750a713a2b258436ca72e442cc708714ea9848c63a26788c7a8adf88585e4c589d2ee709591e4cb9450b51c2136274f144c2a45e9cebe81595f4c51ba29c9d18f514f91bc11a514a99522740d90d2a9952274a295b60454ca29f23025e83146308b933605672543e421cf144cbf)
(j 199
(e 0x3020f93324d428d7d25462cbd0f92fa2c6316ac98a5e4b384aac2c28be96a30256462d132fc9d1812262ce1dc4d4a92bc364548de0692a45711315e4ea8a30204aa66c095b59c749132e42265645685f2f42b43bafa17ab38cd1132b2334b397e788674635671536146157d1852746144d99a22829ccd17930a4689d2fa2c8a697d13aa48384ad18213ac58a98c693d66439c9d0ad13aa288a0e71d622afa58416a9e87a93a2c8be8ad5245f5350ad15328a7a8e13348b0c593a0be5a88b05a8b923442c49afa0795f44881dcb5174ad1452faa69d237e6c8eb19d17762c54d853d458c61d13266b392a060baa2f22d5bf54c6142e57d26a2ee62d593c46349a8f159c2467899a364334db099ab27397a29a1ea608bd18a0db29c28cf517a2bccd16117754c5a4be96132a4d4d1b164e8be8f528a334b53e48f)
(e 0xde19a1723c5135dc62c62d9b2ee2ce5ecb197970c898930c395324d8145c13abe822ca6b0e122ce93513a255530712f22546689d5842e5131593c45e489a8a26a36c3651317a318b38770f90b52164a8e60ad24c9a952073b0a2d4708f35f49d099049a8a5dc384748d95648584ea262ec9505d8aca16398ee18a5eac2093564be85e9771761bc770bd48c2f5353c40f55dc6b06c94e2b46e8fa123255311d259cc72bdbf0f91b61c2a98274668d224c5ea4604d45656142d9b185322444acaee2fa0e2788c748dbf2bc8f))))))
(j 195
(j 119
(j 162
(k 6 0x2fa54c2744888b09aab64d8b189d23ce715326ab985f4cd0459823e423ccd1635f47708d39d651632bc7a87887a9722a44e854c7d09d45cb51bf1162b69a97d2b493)
(j 152
(q 0xb92221269197d073ac6a18b1aee2fa3d42fa5a97a1e2a48a498eaf858d7d29ab28b485a4bd2ca29c595116fc2fc604bc95f6a49307d12a1462a4448549265e8889650a92f4c51ab2926048893abe849848aca7c8b281ac8f2f4be87733553)
(e 0x13314d1435f45f488aa68b874cadbde0decba462ba50430249a9a35288965047a22beb4e29a59436d531b365c5a45dafa56c999ce1d2534614f12c25f44cd530b518a5848f14d19a5f4b09536745f54363c39cd485aafa16226c47976126cbabe09d2baaf888aa66382bc35647aa66681e2585631dc58c4456923cbb0bc9650eea48af29c5ec8885eb1aadaee14d58caf96516326a17956d7728252456d4d0cab7e29ad3977574b285d5812c61f2c6977177302df8bb99aa994617232e1e43e4c154c56cd488b3c462c3e43e58554c26d7727462c50c8f0a914e28c23d6554ccd5a4172bb847889035b0211ebbb7ea98ad9161262b60d6c09972acc585755b2e457c3589323d232d499823d5331cf5)))
(j 175
(e 0xa48bd2a617216a35ab49265242e4479b27486c8ae97d2f4f105a95d3a4c70be8b91365d84797d136499ce0b491e2d46397a2c25f463aca36473aee11e13a6383c8b198e23ca485a8c711ec08ee0b5332575630c75242745a84a91e2445f43a54d31d8124c5e4b38c5b2e13ac084a91e6c84d8ad0932e4479ce7086384e8c719a2d57d0708cd5247caca0a99d2b484796a1d26382d54938493079afa5e82e57d2d273a6217208f26c2dc479720d61f22f48f54c25cf15a429c274ae8952e4a98f111e6c84a84a94e0fa4b98e05eb5233454c4c9f24784792612a5b8c72d4f5)
(j 191
(k 6 0x3164c55315351456d132fc18169c579b3534515652fa48ca9ac60a9a2e498af1ceb3858c366b1a9a8585946d94d69c16e85b9629adfab659c28a74873a22a987a885ac63de2dcc0ab616e2bd6748c6f)
(e 0x2eeadb8e15b69d7317726a578ada2218b445531a71a7604604b1aa62a64792602453118ea68374b2a2e5354559c12ab08708f5575431771131615dc7886ca8aad88b96529ab397e18124c6d87088f44424c5e5114d5536fc514514126a29d2314bcab628a578adae613d514b08f10f11a51727497e1e22bcc558c2fab1a861d258c3a4df8c6604bcaa6226035a261ba5595ea2857ac6b38282bc9352ce15b665650d4ab6b0a262caa9859c16abca461c29eaa6524b08568cd0d92c29e94d332adb0215a0df95aad83e5672ec3653d594a68b397d2ea5853513d54d452861e2524356919bf27aa994515b0f954d4d04aa8a3656502759d17a3355b584a1aee0e92ec615651a51d250cb3a7a312514515a556c5f4a99774cd6323d8f))))
(j 177
(j 175
(e 0x588eb18f09362c9b09b13abd89196a0cf5fcbc8989430bd5cc54d7969c09d3645e97e2dc16a7a8d91d509e4991e16eaeb16e78cc8a92ba2f46cc654d68c5b1e5ddab047a4667824d2365d5319c364ae82759d06cb9eae85ea7ad485e99a7884d82f5ad1651655a53d095534ae82a4932dcb91230e924d5315d09b2f43d4cd3c4970e706e97a24c5fc3758b45c62d951ce1766ac85b4617abcad22ee2ee4785e8e7162f396a08f24ceb5f43d45e86c82e4973d50b19d3161622a423cbd27a57423c9e96a275a90ef22c23cb70c0ae62f447afa498588bc93620c4984991e17a5cd7d33cc7)
(j 191
(e 0x3197a17ac087c87cb022545645b8c61cc16e99891ab64b89b36402c8dd274f90dc9304ba462ce31e758db09192e62cf52e45e5611313165e54507cb2ea981465f9c23d50b1973c418a25cb3ab665ce71bc10e3147481dd2334e51ab617a1dc2f4b28b0b02d59111ac12326c378aecb88ba660f173c26c671b65d8a992322e1722d4574c515a15abe94517a3385a94514519cf924cef0ad07a9462750b09e8f542c931de6381bc4381dc889362789895309e12354d7904f39ec59260a921c54c9319c5a4a2afa12613c43ace5c8278b117a7883d40dcbd3c4a305ea220bd564be94617229a548b524cc733c2a45dc5d90b1cc59cbc85193316a42d7d3165149d1233c42442b50b31caf)
(j 199
(j 87
(k 6 0x564a086159d16a26662afa59c5347c8d58a306f1ea68d59614b09432822d58b07496709d62c951de524504be9f229a54a8a08a5245945855929a18a3857d2464a8739612f48f1490ee2ea4f4be97a514f1)
(j 71
(e 0x17d25432aac85aaa65043044e8cd16ad18b21b62a65e84f26c5646cd53282b0bce31660415a1b24eb3a2b254d3d29ac28c293359c668585850952a65853d09b5340dea98952b466baa0c2aa63c59d19d254675612862c2b3b5a1ea1e22ca24b521611e2ce98b17c6689994159cbd0930b918b274b08f15a4255450954cc2c24984a8ee5a89ee785a8ce8b21e254cbd0ceaa6dc8a9aee0ceb16ac97729ac2834ac5a6661429ae9aeebe8c295b2fa4d8a9ac2db85c899afa17a4686c93a3343045e83e88d0f5254b913a3789190b5842745e8db26c97)
(e 0x2a4630e92ce5c8ad93a6c84cc9515b1a581073d450e92e456d810dc930ad93a5e84d84d8568caa7aa18be98a12616226c7713d22c26ca93a424c534d91ceb38f517a5c99e13d2a65346685f97d6b439d990cd15aa49160a326c674bf2ce5f4bd3c413628ccf0a365c1bd332b617a0f12f45a8d60e7234569d2172a185c96131456c628564bd222c5943274370a90e92a62a6be98b2c23282c4b0b0a3142c84d952093314bd2e46142b4a49166a45e8cd0e75f4f119cef)))
(q 0x6b5842f488aa6515ab73c73cbb0af2a6cb8c70870b936633819c9354c3c424d5373cbb87886ac6b5dcaf45c62c56c56d612fabbb6e1ab088ab6106cb8bb73c63aeed38ad811a6d8951232f457b5a2a656d8173c3645791e5f85885897209e4d84449b14620c5749331c56463a8a0c773c6a423cc70c766511028aa0936e78af18e2e6aeab236e31c57afabb99e0bd1522546addf2e4a284589515a638d5973153604bf067a46478679232bd67))))
(j 153
(j 191
(q 0x1412e4788a0a8aad8b98bf5345f55d14531616ead862c9114d254c705ea6a13a31d115742faae95b28a254bf5dc222bb8c797eb385f93504b97a31c384bf4441c25fafaa9828aadb1e2eaa99de0d99ab59d452ba53431c55874a8a316ae9675dcaf)
(j 119
(k 5 0x5a439ea9ab2316be97b1911455ccbe97b2ea2a62a6a297d5a45f44d4e7873a8ab985eab6316a98af5658f)
(e 0x73dab18b24d53031c45d8b28a1c239c79afab3859d5928ab9b7e578564a997a1526c8564d925411ea295e2a62746c945011ece9e2ac8beaa61e2ad97a1b24a8be84458b5a4b3862ccc9852743e43846e8e92545e9560e92446c89d31d59065da5564c88acae616e1f2575595a42ad67514af6fd77078ab62d2a2822d5b15b3165eab22b65145e46b5692ea4583357719d564bd0c5255530e90bd3c42f5135cc254a995b0d951567067549316b483d4bb97d5a4ab01523e5ab5f43744ea82b39432f60e9316b3ae63225cd4d514314274b3855af627ac092a0dd2acbd05cc9d2ce4ab320bd17730a7c93abe82ac6c89d2547ca8aac95e1352bc2cec68be977664322b398b2fac08c5aeaac9490baab2a194d04aa9a3c4b382f5595f473cb3a8ab485e4bbb3231a664f117912aa2ab60b3916bc83e45eab2254a286758512a3e58b5a4564254eb5f421c3d58b5d46ccdb8955dd5323d8f)))
(j 189
(j 175
(q 0x1b209562ca70d9314bc89704aa625742b6ac8eb2f42dc2545dab26c8cc9793167a9722ba0c62ec5697a52425cf53c43c44b8ef0975244f43858136414e4d9ea4e829a42c954c42b2c097a17ab986046917d2f5491b23d4c71810c5564e7)
(e 0x73c4456502ed596fc1bf254ab17ab295e17d5a45786fce719e39e5dab213ab09de2ee0bb2543845dcc59ea55aca2ca0d4afab2a2ea28738339760bd39c3c4ca9765782ace717673cca85e95e67ab2c78c79591770bd2e4789451655f42545eab239eae99ecb87382ca29a2acaeb1613a39d7d0952b2b08f118e0dd45cbba8adf8d60514d95641b239a46df976578a28c0b565f82ac2e53150c6385dc4895608b2a44a9722ba2547a8488af5dc4598ea68558af56439e8b8af514cf59c48c738739235e465444ccc9610d9514bf63c564738c71132fda70d3aca18eacb2e34e6fc91ace0d917a59dbf39ebb84d98132a56417369cb0af2c78ca9e21cf63d4518e28ab3859cc75dccf17729a246b28cca22177315593bd5b))
(e 0x53997029c4989523d8f32ea98479730cc91e2f2a9b1e0b963c788c791e5f99756c0cd2fa478254932e4c0abe2c2bb8e782f4870458bd24d7912aaf8af91112677819cef14622c438a28952fc57c93045a9a15abe822d113348f18b25d8f54c0e757c77b2a2be15363cef6043bce798f2bebb83bcafaee28a654bb85694d19abc8bb92ac791ead8be8255532b632aafb1e2d25f4af9773bd976ac17231dbf04591ec7ace1b32e463839c21d9737e56c6f54cb382eead9723c4a29676ad7f))))))))
(j 160
(j 137
(j 103
(e 0x1d2584ccafe6242345eaf20f551597056b1e31c514db0a2856b16c795614d63c6d856ab22f59b59c2c21ea332db956ad8aeb16bb8584704c7a8abf8468bd5e4cb8bcb4e14517a2b255b3a2c2152a29ba1773d45dd6519b6ac584af0ab39c2cc584a295e8baba1bd564ba87aa8a28a5a9172b56764c10e1fc57ace2ce6386e8584a2b1ece98d167574ab5cc5dcc78332bbaba15ac59a731e12a69d4d17a5c8bf856856b4a3758f0a68b1136c795d199152568dd65d450314a315a8589b026cdd17abfa2e59c574445cb1b62f57731d630c298914565ccd973197156c5a2e2ce614b98b3956d385159b0ad11aacafe31a3745345e97212a23c3d4ab62c30a56854935374635990912f4c75dd4b)
(j 109
(q 0x21cbf42c5dafe21631647847976c785746acbd58463aee2ee5e4628574ccaee2f50f17928a31a1b2a291e1b20e92e49d17a3756163c1b24a8dd0f5314a282b54518ece84e8b918a28a468bd5e57f56c13a3641ea4e8952e42ba5c9562ec598c50dd2f47f0cc9451452345154d1872745e91ec78b28c50b33645d8bd43d671630b918ebf8a687a859d85594ba87aafe5cd9915d2cec5b362c656d8f165046b3a13ac695d36463cbd5853f)
(j 133
(q 0x1992bc468ad63cbf95d1a10c5b5a0b0902274af11e16e2b5756745d4b097ac783c59d16e5e472d8b34e18e534aebae0b75d58f09d2baacafeb18378c70b913561cab0e92dc30a11a2f57923d8f0f108f384bf56c0bd5d409d3d59d63d63064da76145858f30eb28748ac8e11f2b28d919d0b91b2b296e33a6358f0ae9e22dcbd0c516e0b731d9d15d62cf55fd3f)
(e 0x1612e44e8fe2c66ccc731611e31acc8479b762cc3b1e0d962cad8adb3287837ea5899ab66386fd4b1fc2e6cc8aca96e78665336dcc9817a7899323cc3b1e199196708b38ae9672b62b256b327a808f4ccf55758b2c2879562f20d956d610e162cbf04b95b72c19d773661e258459db315b2ce366b097a2b66fcab1fc5cc6fc55ace578574ab1971cb6ac179275456cd6716761cbf8204b90ad514b0ab68784d4588ad29ab38664c9aceac82ac26c568b95150f0a69722ac664a295a2f48f56c13a17aceab6b08578ab5cc19115e9985b94d56c5eb4a624cbac6c79ce05654b65cc7861c61d9931615652cc5a8adf993145145316c7a660b766dab59cb195e32e14559cb99634cc6cc3c6cb8b758cc98375450bd3c5ab2e617a998febf8684c78b758c31ce12fd17))))
(j 122
(j 133
(e 0xada7e5cc27ebf98f6ccaf859ade32628a2ba5e9595bc3155b16f4fc5bd730b7b2aaf90e2b218ab998f16f61c5657f2bc5fcb78bd15ebc8c38d2afe2b4ba8ba82bd7f574c50cf15e2be31d9d5ccc88c791e0b72b4d686397abcac61751690f95d5632ca0cf58d5363c2ea5356316316eaeafe0c50af6fc23cb71c22d55d1632b256828c57aba2ba5948f2f56f05d8b7966ae85748f2f47cabe2c618f58cb729a2eab49850c99b616618e5e8b52dd5d4fd8b)
(j 94
(e 0xc5654bb8ad95d2c650c57cb196634eb39722de30a5757723c5bcab047aee56cb1847abe59cc718518565421e9996f17f6557508f32e2decaaba2bab1aa61662543cc8f1852ca574b913332ea981acf31b611e6789315f4fcc717510f57454d972de594ab62c1675fc9f813643aa662d0f15357c2be879ad5bd7515f2a62cebf8a19672a6878439775bc1568785c96e2bc1a48f62d5d0df86288f21d5315359c21c5bb1631eb7b0a4e823c811972c61635d5ad197575530bbaba63d6f08113a54c16e33c49aea59415e88aba47865d532ba55b165a8f1)
(j 110
(k 3 0x2dc488c72742dc99)
(j 166
(k 6 0x17725461c5d4c286d8b199e21ea98baabe5985d58b1855dcb191e408445773162c6352bb8e0b1642aba2ee4a9723641535d4d3aee62cc5)
(j 174
(e 0x3166a459c2acb3644342c88c5b524085dcb311e156b38684889563cd8b18b24c2bc5dc912dc7517f2ee21428659c811667382ad8b2ce798598ccace6d84296e2e86785c98b24c5fcad9730458813cd8b2a655867ac60810b32e4e75dc2443163e977204b72d462c2e5770b397267811e5caee54cab25408f5dc2555f19b2d47996e17249862d112ac5fcdb2742be54cb328628a58caface0853cc4e8b39b657d8b030ab79e657ca9873ac68896a0879661666a4c289a09a479721f46c4ce90f275772642ee638b39592e45a8bb95b18b5bcb73842de62cb72a612a2e4cf3644d454ce72ee3161671e5a12acc5)
(q 0x59cba822c3d07950d652045a4c292a0bfb66af8a9ad256c54d4515b2d22eaaf8af8b7a86b29452ce5684eac617554c2f2a985aaca568b2abec586c858c2ad651652a6a29025a8fa15f62c57d95185274b28a9a8a46b5a1772be1e42b48512226457c5692a7088d030abb89943c9d09d244274810c293a3c48d31416e4e9b2040abe54cc70cf15630a445535dc31d63067a9658caf9533125a454d8562c54c6cc65cbcb1eb38bb97956d452d59d))))))
(j 117
(e 0x2dc1666d89307d1e654cb908f0c994e6d85792629a5bb1611a163574b71b6b79b22a6588564b72a60d26d95a09931c5b8b137418b634910af8fe126c595b2e42e4674ef15f2ee3f8acab6a986b4ae90218b6b4b927eb797a32a5842ba268b50e91852e48d15f2de3e8ad06303fabe56cb92f4b7057449843b5a4097a365530b333a534574549653142a42a4889723148d15a2be2de5c826aa65e9b687858ca295228a3e8b518a0c52ce878b1abe4fc14e598ad98abfaba21e152a28a29723c4ad1532f4e7)
(j 112
(j 172
(q 0xb99650bb93ac283a49517750c3e4b2b1613a5dc4fd8b6158d0658c218e748c2935264614ad0b31e426a569221352b4851351f42144cc2b597177634af2ca364950664912b42cc9d2359d0a293213632c739730e73a459d852742e64a9451565caba13a2442742bcc765cdd)
(j 177
(k 6 0x595450d91265955d05c89d15a57d953125dc2b45b856972b284e859d9d574d936c534b297911e4fdb30519692e42ca5684e8bf98b6b465d676746ea8a5358f)
(e 0x1651990cb2e69abde1b2594db04eb3254c6e8a995a535d90b095376447b1e15663cb7b2e055aba21eb08ad4d45b9ce1976345f85faba5349f85b8859722acd9aca2cac78558b911e31c57d7327e63c93032eb9aba584b2a2e12a31c5599e63c5750b2bc61cb395f27e09f9265c89d15d11a2748f36c29c49b662dec784e8614b9166ae94d2dcd962c065b662bd9d59cc582fd6715343d870cb1533645e45b8b497931ad99ce1b656d655fcb98c685b96562c5cc635650c59b218b365ad11eca9b65e56f0bc9965cc2bc6596e1222a4568b729a21e4e9ce2ca6daee0e5594584585672d2d68bb9671ca62d7902a5bd59cad8568c98ad59d65046aceb085f8cb0af2cc588748749524e84ccc391a2a4b505793a23c950a92b56967433aad887aa635a5bd616342cebb81a8ad5e45a4b292aa68dd63d45)))
(j 162
(e 0x5645742b4bcad2bb8bb8e716e65c5dccf0c5a9a1ce33a7493a10b2dc7495ac7ac6366574c7afe07295abc8778ad0a715adfb162f2c3a961661265681266c8b53e4568599ce16278a2e18f3a47295635652cb987299d0b3575932c6678f359c15d62c264ad2f2728f10ad09d05cc952dd5d1912b4e90d095936456856aca35ac7b165e50b5bc2ceb48e917f2de3a5610cb2e60815e4e71c12f2b284a8e0ae6102548e70e72cad69d25688d1731662b4479790a99592b44a9d25958d1870e72c6bf96f0d915b2ce73aee16659cb1aca5cd5d0cb0af2fe30eb18d5aee73843d67072b22b1b1e5cc59d65534b907ca2e2ac6d8879ce1535e456d8718b58d8f0b2a9656ca98b298f5e59702f272ac68b86755b15b1f4a5833cb333ab18ad9632b4e75fc3a4c783e8ad2f20b543c3a4a9674e70bc9ca2d56517932c6caee4d8c580fa559760ce862d6f63cab1f5972bcdd)
(e 0x10a2d4951b12d25e4e50c88c8ae674872ace31463cb98395a95958b0b2b161675fcc5b6ab484a873952c4a9a3ca1b22cc62b4e50c3958b2f43665e8d998b2b43154d5d4734ef8748db18b2ce3645bd73684685652545bcb2b0e39a88aba0cf31c1e2468584e91e24eb3a1973c44eaba2c64cc468752ce13a3e8b395a0ab1e659d8b574c5062afe62c2b462aeec68cb98d04db16314ab0f11976149d11e0fa4fc4798e31ab097a0e92b42dc55aba2f56f065d1716e4e96f08bb2e6389984484e8e22ce4c89165c5d93f2acdd02ee99aeac29652c65bc5945cd750b99532cc74b0a17ab7854d8515a595676f42b446850cad2f42a65e88d09d3a45dd8b614264458788b28f23648d08b274c50578c2aeec78c797a0679b2468bd594956342a6c28166b7ae64442deb4aca558bf96f3145cc998cb9b22e6b790f2555d2e559))))))
(j 139
(j 112
(j 162
(j 87
(e 0xb383a9671672653d09b27459cdd15a2ce13359c63216c78675571b331e3429ead21c5674bcace17918c655973341ce9eac20cd66c2cd0b5748109e85c93a4c82748113256855d9b0a32042b46f1263482cd692c616a275673e45745e5632ae85afa30e16a2e46688595a132b78bf5f44f42fcdd19a1ce56b4212a0ad3944a97206f4f4b313d2ce13273839cad5f459c8d1973348163d6502cd6f6746e862d772deae8bd97755c13a58833c635dc1fc5756f66c39cad59d350b915a2641af302b7b16316a596316f59cb317707914b6058b0cd13a2b473ace35839c9350d59)
(e 0x935944cd77073aaebe84c55729ccb8539791720cd162ce9362d25f416e66aca98834a98ac655c3595a163524a98b19b25984f44689d2e45686c966b38febf814ed68bcb02262cbaee1965b82e4870e62fa21c7f2cc2dc55c2158f05bb366c94e2ee59b16316b1ade2ae336b39530b2ac62faa985dcd92cab385687f18b26253aae3185a436d675dcc397b1a118b59462d8f2fab19536b4594bc97706daca5dd672a6c097e14e085126c5866ca75dcb196a2c4157286539672de2f8538d61dcb195218e4a85f5532ce2ee3354b08d5bc2445f4a958c163574d9254b303b8853349b0b118e6e84984982cd3d3649510a2b239c5656516324c2cc9eb1e4697206daee5f4c7859adeb4852c695635dc65d7b2fe5bc2cd67316b28b297d2ceab8bb9692f659cbe9ce2ee55c4d8e710618f2a48d1262ca55c668fe2ee63c9a965215792b4cf))
(j 99
(j 174
(q 0x57cb7859b162fa2aeb28beaa615344429d575dc5bcaf09d1662bd5915358c791771233162ee579955bc246ce97958c13288aa6d68444658ac8b51592164e899152ce9495bcb18b7af60b35bc85b0e2debf8bfae60bca4636cb290b5bc10abc97eaba262e610b5656f18b57c694ac95f58c4f433d8b54d97)
(e 0x52cab9591575fca98c28a49575dcac8ab9594d56f19d1810b12eecea6aaf89a9591692b2bb9530b31773a55f6349d09d15e31a5496537415e58c2c691ade0d2af85c8cb16685874aae14ea993a13a29c4d84e89b2d42d4931f413a3484ea9214613a3495e4a86e8ab898abe4e8bf065a4655d6f15e4c8a994b2be2a615eab95f2c63c833c7d09b275812a57d15906daca336be82cd772caacade5842debb9612fa2ee1b6b78af5954b15909919e36d770990e52e45aaca12658833c7d42d5716f2d2292564408ae24c18724d8b19b1b6bbaca31685849962af85990b0991263f842d7d17d6355f17733c196be9110b35656f54d3d))
(j 92
(j 174
(q 0x16939a0fe55c1fd6f0cf58c7d0bb9669e8e685a89d1d22466fd792ce3fbea2e655c5981fd1117717744d570bb8feb98ae2ae58ce701f4875dcca8abb160fab183e90a1691f47493a13ac28d2e48a9819cb31462fcd916324c57cd483f9b21b2b78bf5942fab28ac97d65caf1771c362c2fd1355c950bf15744c2fd771775bc364bb95e58d87)
(j 158
(q 0x2be27433c56463cbea862ca63cb32bc594c08c0aae4985f8b315e6c92a1692cebe885ac22ee2eea98bbace678be97b18d55d5f17d2b2152ab95ed98bb8a9a6257c364988af5bc614e91590b35dc54cafb662de57ace3f862cbbaae1ce5948585fb16af8afade16542c59aa61ca5bc3950b58587)
(e 0x564b38ac93a1576642543f87d0d272aca2ee0c398f5958555c66455d8b57c2aebc9652b42f25682b58b57d430cf08d4455306cd8512a4686147f1e442ab22f22a42a55f1592545653516f13155ca9b0a4eb1a2de5a45a4a9aca58cb08c6abe15a4d4b28598cf2dec6a96d685a47f26626a58424d7955c55c55c7f08b12a24d6903f92621c4a8a72d55f0498e721637b1e16e0a94446590e55d6f06912a16a4999e2ae2961461fce52aebc84a8b28af3942bc4d9ce29626ca958c5641f55742cad034858d432c25658f15742caf1571591fc564e7131166a9afe2ae2ae348499ce2ae4d47f07f16ec3abe2ae2bd6f2757d)))
(j 78
(e 0x222136598d93025cd531735847f1692c258d490a9b2658d5905a9261463f85a8b126c4c4a755d7f035aee3a4ac8b30cb84ab5eac858a6a32e0c699891b7e2ae85aee2c650c5ed612ae59d8f62c2eeac9672c258c3a54b2ae29631ea19571a4266598990b32b4e71772c655d0b5f4af055c8715729cb5024d5721cb10be8be29cad1662f612658849b0e5b82d49b0a493658c4696616a2cca70b3126588b096e3fabe16a22630abb9492cc4389a9960898d64c44396a0d221ccb06c8de5994e33a4f45655d2fa4d452cae8bb90b5659705255d2c23a5772c6d68134b31d2c095e292123675592dd6f)
(e 0x7c8b289eaee14e2dc4990b57cb106cade1fcb309511a5f86c846885a7a5895e07f26c22cbf12a5bc234b315d27a538b18beaca302af9265a8bb83e4b2a7a29227a6c86c9322447d11a598b715e17d44c33a89aca226ae8a497d2ba5996a1522bccd18b06755913d524cf1572925647f44cad0b714909e8a91bcd919a5984286c9665a85984690611a5395e16a085aba6c9664a84f4316d0a96b295f2b22eebe95acb81f41f2598af2553d0738fa2ee39d3d2d41662d45785aadebbabab09021521fc21c4996207f2c44d85894e1ce2ae5396a2b461cb30588fe2cc49afe3982b2bfb262226b4919595dc2a4588950e6c08afac6111126989590ad62cb18bcb02ab824cbca22c397e16605a90e538b35dcb1ade33c1522d42d4a757c24418c95066966568364b32d42d49894e3f85dcc59660cba96b198b1852fabb95a29c1fc5995726ccf0ad1522222c6acb865f4bf20553)))))
(j 162
(j 119
(e 0x8d04093d26a3a8a692a17963c4991a4d8910fa049a9a19e54c55afa4d95214d19d27a409351351f4b12bc152738ab0b12bc9d02fa6788d1f4e70be936498ab162058936244e71567895a1265f4b2824cb1156163156be96516363cf926c6cc5753509e902b281f4499f2be95e5a86d8bea6260852c5956f16f63cab2a61b6468b29262ca4c43e99e2fa2fe0815f4a6af22f2bb8fa18f58c2f2be95361c21c2b5795dd431692ca534bea62738379532ca0faa69352c4b919d2ae36c15e588abb662f217629d5736d770cf54c0a32c457b2e0812e4569b6b282c6319620bcaae5bc815dc61c2056536c33c33d571b6a6b1e17728c458a493636c43afa1b633a176a1867b16ab8af564cd)
(j 120
(q 0x26d350ad1620ee5c8b339c558394b909a9622b55724c26c5e4b119aa485c9b2162b782ac608635572c46f63c2ba4d4e731e36463cbc8a191a29a3e9620fa39d7d0b1334394564812b4af09a90a2b4bf18d2fa1571f55d046b1a4284d85f577524428448ae84d9024695e668534b9157574a49222ba4a8ae82049504a91aac94d2bcd909b19a608668a68de167535352c4cf)
(j 124
(e 0x1b229c488cd33c33c7393616326c6581cebb9532ca3e87393a5a8c11573346cafe159364594438cd16e6597d5bc24cbf0d909e8ceb82b496113d68459d6507d3348116953459c9316f2dc1b29e8ab04c93a0b1b2e408fa0e7204b3156bb8b1a9a0b766c3944b12626655acec7833cd91ca1362cc9d5640abb1659ca939439cb55f4af16f15317d0cd5fd572c65bc2fc588429562de5b857926c58d619a2a41bcb11612ca5f4ac95e0af2c58b17d163594b71f42645b98f087162b785bccb0991fcab0ab33c5f829ad98e60bb2de3988d06798f1bd772acac95e11a2746fc7324d6718f50cdd)
(j 87
(e 0x2ca0dd4d4ac86eaca2ca56ade19163d6308106f26a5889309d2642fabc9ceab832eb297d2b2a598f08907319d574ab18f234234990a91725bade18f2045f42057939c49aae3e8535571a15bd3109e9560e22643e82ec6b63d8b0811ce264558564ab0bb156408569ce2647d6742045486795a102136234cf0a92ac7d02b5a11f4995e458d315dc2c662cc39262ca55c9ab360cf12d771771ce2d233aacb2e0b9564beaca55811255af6156156bdab21ceab8d6ac2126b1b1ea18b285c9621592341ccc59352c4930cf5dc33c5bb361322e4e70a90932e41a45c87d26444865c4331e2ca66d6f32c234952ad673940dd2dd651591632e4599ce0b939d4d05c89905f29ce75dcd9)
(e 0x1261725385c966678ac85986795227a409720812e4b55fc07f16a16a4e97229c5985c95abf858c549726798217b17d2ce126b18abaeed58b1b2e1965dd33058d6524c2e44d89a8692c42c49355c09326c9a9672c45a83e84b85697626a49ace2f2535c114d4c4b915729ce70b38b72e4d91fd7f0c71762c456814e21663cab16289aca0b51723756521c55c2ed795dc7706856505f4d4be98f2ee05caca565c10b94d4872accb0b296e6cade0568d22c55719615a2c4931652dcbf029c2c4cd0b3a2652cad18f2964d85dac63baca03f936568a739c498538a305d8be8f2408568a32c46683487387d204a926d5733ce5)))))
(j 152
(j 120
(e 0x11a19a0cd6154d31aab8ab0a99591fc578a698d15933455d7733c2bc5bcab5f57305348133cbe8b795aa48bb865c6756f624266ce97531abbab216f5dcb1a922e61b95a4b3a460d5a46b1979021cef65cb3ad25bd851635645a4cb87796761c312bc9ab58c6ad8d1975bd7d54c5645dcbb0ac97744d8d55c2facb8bd9752ec2ed9517d2f6d6abe5e858c9311a1b354d8d18d29a56840aee05cb0a46862a9a2ae56ab22a632659cab963564ba97a1595345eabe1323145a47d0af2b4b195f5f4e7)
(j 115
(q 0x2faac9335dc61d7315929ab385e5570ab9674f45e8abb1a30ac9ab2594386af899ab258d7d13330e5f454a9a5c84895715757c57c2c6af8d22fa2f4c1156438cb8538c3b2e2f93614e57c14ebf85e95f2e4870812fe2be9e9570bd21c9b1fc3265dc5f56321c32e5e85e96211a5a9361362eec99562f216abe8c997d21c16abeac62faa6972778bb85cac608b55c9b33d53)
(j 119
(e 0xc2a921975256515f5f42bd570bb56458c55c55d5f0875bc2ed592f45f4af9592642fab196f36c5245dd570af222a69624e85ed5915958c222b1a9a0bd16f4f5771692f2c68b798d56433645a9aab82ae3358b0cd58cbf1435f42be55cb12fa4596f594b916f17d2b2b494d17d1771762eea4adeb295635a3029e8ab8bbb025658d18b594204d6ac60594b164d972ee0c524c2d55f1335fcbbac630231265d635bc5bcab21c16a35a5e46249d0bd5f56917d595870bc8beb5665c146cb97d674b297a13a6084e8bd2d5632ae4d8b18c3b7e30eb285e96f09d61c2f4c392613a4c8ab5f424d570c69855e4b485598d59465d59065956be865d692ca31abe926c9972179534b4985058aca30a136cb98d2f4b7a4608913a204bd5f42f55933553)
(e 0x54cb797719710aac95f1635f42fa29ab1926126afb022be29a5f857d6330e565530b91262d57d0cf2ac54caf98e0ce95aac93d5bd650bf97219d29a634cf54c0792b43e94d33cc71bf1f2af84985888521c535812fc48cac8db5bd57056ac6332bf858ccf54c54cbf0f916eaf8afafa0b721c5697d5bd49016abea86b28b184997d59d4d2ae1692ce58d7d5dc55cbeade1775ccce95719d156cb855adeac95e748594af0b7aee33a0bd62cb90cf0af5bcc75955705a53d09e972abb1610e55d6f13d31d5f0ad2f616e2ac2dd631632f41a49531c2f42b4af10eb7836d770ce9125e96f2745945bd3d2ee5c8235852ca15614e2b56f674cd5641652e5632ce2c619e1bf2bd670c757d7b1634cc3121025c85c92631cb119eabb16a685e5330930f932a588fe1362e64983f8872f5971812fc3025e8ce93d2ca3e5870caaae604c3962af89e8cd0ac9725eade18765c998bbade55859431d5726ccf54ce5))))
(j 137
(j 183
(e 0x2ee2ee5f5570ab8fab2b3a2ee1b614e0fa568b952d6562c55cbeaf22fa055afaa5b121562e56559c48cc4ac658410e658a70db2e455aba042c8133cad1322e40812b465b3a2e4bd08598f2b44e8bd03c8be659670bd2bc2e69987f15e5c956ac85f5491492ac2b448cab0b95f56505792a3042bc2b5652ad590af2ca5248714916533c31a558578ab1822759d5648d0b290a3642b5490c755cdb15726a2f6b29627485a4b085e8e95257709e9322f5652b213abe83749e98d564564628acb12be8be9732b2b385e8ac9ba4f5652c2524ab3e4123634a496210b5f417631c4386f55d7717d524bd042caf19d624ab564f1)
(j 103
(k 6 0x1b30558ad64c39c39caf2e55914d0ad29a32e1d2bfab26398b0bf98ebe868559585630bb9630835ccc70ceaca565990a762c39c17a7298ebe82bc39cbeaeeb28c58dfae6ac9565842225cc739562bcb097d59d4b)
(e 0x15716e2ae2faa68589e22ae85b560b10f95f4bbaae57455a660ab31d9714d14d18e216beac6193564d5ace09b09b39c574a69d25c8bb9612ca534810b11592f2b093a1723a47c8694d9b561724b9cebe87398929a2462fa6cc9b17d2ed770c697aac9e217a1726d98eab8febf82b211a574ab4cd7330e2b2bd8558c58ab5a4b2878acea5862c631b35f41ad230d09020c72057d2b285aae18b4cc2fa316aeae6cb85583198b14d2ad670ab5654b0be8be9560712ad650815854b61c0c75cd0b2b2216be8594b118c18c2fa31965204e755dbf0b118b58c5f42fa85ac6ac8bc8ac9e21362f44cafa1f22ca58b16ab82fa3e98b17d5e474aaeb08316d9aae584acace29a1734cd592ad8f2bc58c2a44c872962ab8bc8be98b1623c462cbe9b6ab8b21e25983c557314bf)))
(j 102
(j 172
(q 0x1761532059d07d176778a98bb9767883bc9d6042ee1fcc5ade17232e4d95e1222bcdd19d2de31e1026289b2bcf12ac2fc578ef0a310a18a11a5395e2a64d854cb31365e9e2122136788286bd9367295610a2f4778789365c99e13a15a27415a428bf2045c9ca5b8635772160ef2e5650b28cf0fe5c96f55cdb)
(e 0x5f89b2740812f23f97a17a678ad17ea98d084d8bd0bd19767462a46a998f0812464e9de2a62de5b9ba15f5bcdb02f4f92741812f4ef54d7d0be97a0bd5f5531651466d866565246614a696215d2fa5e850cbd594588b7394b91570b157c0bd65d532ae2bd230675492c4342c2aae19e57a9a19130a6b54d63c09b55d535f4f103f95623467855d5f07f15e2a621c579362ae5f97a0af2f56f09b14e5885699e14b316152be95e54c54d7f14d63c5e4a99652bab7956728ab8af0595572bacc8b2a862ae2bc5eb165c82f52332ea982bc8913a1023f828c9d08126cdb0b933c43afa14e21c65c8119e5f42ecc09b62aec7ade77855c5ea460cb8bb2f465d4948c8706149d1fc43afa166185244bd0b126c5f8a30bd2bc810cb8bb162918c29024682bc5f49b14640840a92102ab8b496308155caeb4216958c136beaae13628d4d63ccf0812e62e65bcbd0cf2de2bd4914d63cab3c577))
(j 172
(j 92
(j 115
(q 0x32ebb81749305d21c4c88109715e5e98a17d58c21c9d50c33c5796634630a58c99aee63cbf9670a9b1ac9bea1574f45f42fa4eb0a62865d7d09d1776153d3a45f46c9660fe33c27a3995eb385fccc9d22f454ca5b0a2cd8d6cc0748be4b91a087126c293a11a16364d5d08713abe98a03b9267495a0fe33c4cc9759c599822ee2d2a997b18d32e29a6785dd8d2bd4b17b19eb385f4af4ccab)
(e 0xae8cb97a1654f4604bd164366b38af16517a2bd8b18b0c5ade378518bba665787f2ac7d0b28bb2bcafa860ab26633d812de1262ac8d1731b2022b025782663095ec78578d933d7765c5ccaf8c2ac60fe33d570c0aaebe8c0ade858ab9970cf605530bf0568cb91a4a8cb9826782bc952dc2143eb022f617b2bca596f65c4f5812ad653a444458c2b45d9b6b285954b1655bcab1812f43022f4cbb1615762cb998532e62943624594538beb2e30265d8d2ae1565d85589eb02b78b199e3025eaee0872de5583e862b025eaa67780fac78c691a578850b394d14d55c8d14d1f43655d33c2f6c79732f4f1))
(e 0x16e4e8315672ee558f107c93a18a488679b21563e4bd0558693745e932c08b396f0b79de31e5bc8599e16f2acf9314568f20b797a4087293a13a314f916f19e264f10bd18a5597611a274216ce98e216c596718b50c274ef05dc7d11a4c9430bd2242f6629de558274b70b731c13a234c52ace902ee5593a2f57d0629262ee234ab0b736426c4e97a1b240b161b213a628bd102b79f219e19e558e50ab5a45745ecc51672f4b78634c52ac8d17331e16931a34899674b7862956c483156f42cf165c2ae314bd98d1b2264b39e2067b667897a0c698a2f5612ce4e8730409e232a4444b89b10e13a4995d3144c8b397abe84687d0712745f4bd050cbd5ec9b2ace7))
(e 0x316b286ed6555c246caaa62a62ee0bcb2a5eaa6c2855ce918b2f41de5eaa631e2f543595bd0c5aca1de302365232ca445530c78c597ab2a86d686b43bd812f4b291117918a16aaf97f39c3bd6f1890fa1262ca39c40b4a748b097a1ca614748269852f45dcad0a91773945e8fabc85fce759c33c1ce7897a19e2f4ef07f1de33cdb315570b99873bc31cc5abe1812f56f52c1de5e8d38c3abe31e3043fb9673849849b1e6785d85e8fe1767798f36d435f405e4c5abe5e97d54dab153444b982d499afa738cb96f5955d0728c39ceb38739660a924c2b41a4bb89b1264a8b49853224699e2ee594594930a342c2fa4d9ce6d833cc711a5b824ce52d209524d65093604684c0b0a15e1dcb71021262047d2c4e917d1a918b2fa2a89d6143021a4cf2a41776944eb0ab38b28c396739d5d3154d)))))))
(j 153
(j 169
(j 135
(j 115
(k 6 0x5e8b50c5332558409667a82acbb95a29c11ebb98f13d13d5dd673d5b319936616a2cc628bd63c1822f45a9b323c23cd98b32ad771c24381855a46cd672ea31aacb1e439871890812ac30a2a44091e438b35dcb9)
(e 0xc784aaee7095919a28a1c2bb95931e4d8102539c2c589a97f2ce26c4d4d69d9302182302668cca6a2548f5dc18aba9792ce07d17c6283e936bb85dc9b23cc5b6609b1b35a4a70be1a30ed7763cf508f18f5e43667a85a4f563c34eba98f0ef5e5812b24d831ec08749796cd45071d7526cf55fc27a7a8e131eb39260e90ab1352c549514ac82c4e92e463c5e581316312b784085fa22bb849ace708bd1b30ab1812f575195316ae85fdb32b217a635811814d46058918d356c5ace0ab17a9a9891c126ac08479815656f1852f264460462ab6564366559ad1c22f42f2d9b1ab48605350792cc12ac0b1ab38d985e9261e76cc22ca487970cab07962d7563c35a23cc098f189564bd18f3125585c84797a9a8d685eb0212a5585e8ab23db30b9385773d487))
(j 133
(q 0xc09721e6668be9c226226a7a85e49a9ea3847f17716338498afa2fa5fafe05f53d3842f58b2fc66b1e1e61722f43d42f5751595f58b0b49ea73c39c5eaae5157715731617a6a4f558d8f23c51468c5caee021d976457756468d8f1571973b643afa58d6f)
(j 136
(e 0xce8cd087087394379d637458c2046095b21c4c4302438b397d58ceb09b1632ce499753d47f2f42b424cb91667081b36048718126cf5316384ab0f515616275879859d632e42f43167999aac8558c49b321c2ce73aee1752ac9b1672eac589e96758c366b49772c6366b397a7a82b4608b3172739d647b1e06593a33a478eb1725e8274bd3946044788702f4f523c638a710e11e5c84799abb9e616a0fe5c9c20f5564728e12ad6f1310ce935204479d613a17a758870ac97a4d8ac972334f30810a92e4e10e10b9262c588724cbf)
(q 0x26ccb2ee2ac6c8ac8b79d62ac2b27999a5e84f4b90bd3ac12e2b24797ac58668acb16558e163c4d44c475872aeebe9590c2ab22b22b2669de17e254eb63c3ac65c2c58f3bc708b309d39455863cbe9ca564564ef2f4cb0b11350ef5f4bd1e63a470b020cd0eb2f58f26aa490e04d9de9884b97517a1d65c82f4b95658f18f1872fa77ac617eb3829ceb262bf85f8c7b025fce124c3ace7))))
(j 133
(j 166
(q 0xb18709490e132c6caee2c61691915642c45646295612a2ac32ece9ab292408873857d15962daf1693225f439ca281f4604e951463ae6ac8ac83aa70ab21d25b97d5a58b6fd770f919a31c39c70afaab95e15e1e216e5758b15d15d39467465d492ba5cce15f5771a7070972be8f10d997d384c70579d25bac61133c41c2be9721721027089331c3658b55d7f)
(e 0x5e818ab79ea16a55caf5740ab2746fcad2bc668394b71c23358b0af5f423c3029e97203849d15aa2b3a30a9e95e1c2668478af5f5630af2ea15e9e98d2fabd8645991cf51415a7ab162d26745a55d31a18e384628708990e92dcb966411a62863c9d1cac58b92ac0f9274ae9b22e41cac795a19d2b4708b90b90ad2dce96fd450574bab1640985334af14511a2645b97e33a17223d8f06295e5582b4c599d2bce109d0b909d314af39d7d5dc1ca5f4b91320953a43345cb1613a62c19d39d771e640afa23c6395eab8634f504e9ea2b4ab86c84698a0579f2cd8579691c24093a16e56b3a0811565798d3340e92bc5b8cd0cd3d59d0f519a2dc384d95a4ababac597d0ba99a0af17ef7856856956df8708ab63d9d0e51d25b844cab0669c2578b757415e70afab982e4ab05b9d24e86c8990af2ac8d0b72b5915bd59))
(j 121
(e 0x604c782bd6f66c2de6c85788709d5bd8109e95e15e4a8b788f2f58f5dc5dc2f58f39c66c17a275895bc2ce579ce17d2ba59cac8be8beaae564ae93a5781fc6290229c29cb9065902314204b90632f4af5bc1ea5a8bd062ade668668bd5f417aac95b2e48f0f50bd09d2c4af31c35ac588f18b31c23c5c8cd5bc55cac9a55f4bf5dd1115d2ae302b394515d3d45bd59073ab2524172ac8f528aad95763d35058b1663cad97b15761c10255cae9592bc2bc2b2579022a5450668ab0cd2c4af5f42a4bf5dd4d)
(j 115
(j 172
(e 0x1672ee1b959c13a33647b5ebbafa2eea28bd862aee558ba85c8ab145172172beb662bd67336336b98d9af60873047084e9720810812ac2acb32e5a704e97226a56a8a0c11d24e84095a08d2ccb96657743c172cb9de0ad59c21d732ee1025c85cafa1726cc664b31775ec2e55b06089a95a2e5b359cab0b30871565c97a0b90f93145eafa0fa314be95615a2e413a379662ac72a8a5785c8af3bc5a42cc5eaee5142b415ad9a26be817ad997d18cb90a282b4e517abe8c6578ad86157d15b664a2aeecd8930e7ace02b513172db8af664a297d5dcab23d8f)
(q 0x9e843d9957437e4e8d791e29287823c23d8555c5a447a92c7afa30e55c18abe82a545062ababea1ebb86a56309d0e52e4274e15f4558ad8ab3c4336bc8879135ccbb82a5732bc1cac8ac6a2b1ea682b457b661af0af1916cd0f59d7730e11e05f4ad6cd6717d2b6635790af366ba97b08f5dc15eb3ae6a29431455245154d63c05ca8a87aeeae82bd7d55d35))
(j 85
(e 0x346bf9490e12bc2fe5b97d5147898b10f56c32c5781667aa1e06b73caf5147887491311ec5b1e15e5f55d0e79e236e7a8f70f11ca226c78c899d19d65ccb13d31a7aade0cd0613a46284e9c21766eb1e34a5f57318f2f433274b025784283c96616931a46881334254ad0812746147c9820c162c62cb793a5e81858f3a408d13a6585c95eb38ce8f562ce143d590bd15b5fc1fc6648f3d4564604e12bc2b65251318b19d1eac8ab2b783d56702b9a93d55d0c89853162b45e8c13d55943d35)
(e 0x69c63ab611e2e63645f86c91e11e234674f92bd8b0ce95e15ec598e05c9666cb4eac8758cb1592bcae9495f432c5796710f06388f1147c95eaca8a2922ba1d65e8599962bd595bc5bc2fa4784088f5bccd15915a578366479722fe3f8af040af250cc587291eb78ac98e75815eb79d66c83165f4cd274dd02759b5f45645744e8ad2e599057ab2c581029e8c631615d2fa40a7acdade2922deac98e70a2211e11e6c84a9872fc5ec7c95e0e92e4574d9afed3811166c4c5b31fd7f0dd1792e50f09d2fc5ec5c8f92bc5fc7086ea1e6382bccd23d7d0e105ece91143a4b11693e4af13132c204d95154d))))))
(j 174
(j 133
(j 112
(e 0x54827e1f45788f29c9d0af93f0b223ca70a727408f20455ccf27e538fa5498e15617d1f4a915e65806a429522542342c65bc953645791e5f83a81bcc70fe3e83e91e0de39815e4fca32041dc1d46f31c4783a8e64c84c9161022644592230e2bebf93f1235bc246b795e4e848d6f2fa30e5bcbe847b16af93f15e549660bf94e65857ccb2cc5f8af33411e28a378ee166738af16f08754c11e5fac61b223d8b1495f457a462fa558be88997d1a72fad69c55dc55cbeaa6594811450bf58c62d7d24cb5)
(j 122
(e 0x1e22bc2f55f0ab1352f45b8b5152b785bcb705199e3e8359520ab1f44e85b9021e24c97a16f1f4176b7a4654caf96a4a8ab95f27e1f4a707d0b72d433c3269a8b72460cf305595bc1f46cafe16a1d55f25416eac85eabe9f8548579b22f448cb519a44b160b78fa548548bd2641f4af0a957c57ca7053a465aaf20c5a6a57c15ebb93f2be1320fa5bade488ab96322cbd1852742dc4d4a995f2f4a902dcbd5bc9f891abe608b788b16e5a91e18b0ea3355f062c6f36c9183e89d56419eac99a0b71bcc10992f421c899162d56f17f3162beb7a7e5986d8c395f0c5b125dc2cd5f1d4458de24636c9a8b187557c8f16534257d3f0a716a11623c48c9a88f5bc22cc728c0fa539021165599e2462ae9a95e0db27457c9319e16f274990b9ade5fcab564c5)
(q 0xe916a08f1d25aade16a534d9062ade05bc7511a62899674f10c539c5bce5065ccf1f44e8ce98a74ab20a70b52cce515916e6c8be8b317d3c4bd0bc9962cce70bd1ce1cebe98a1662bc2bc5bca933c55854862ca91f4b71162ae5bd7d08f2d4e944c564598cf14e1462de558204196bb9563e95e7881f57d03f8b348c1f57d3c4bd02056f1663e8a72dc15e2d4cb057ab2629e636ccd)))
(j 169
(j 135
(e 0x1722f43157f31a17333a23d6f4d45fcb521c30eb28df9355fcad93616f4d411ecd9b62aebe8538b339ceb04385399e7a8e11b6668438384db17a2ac2acbf9353d4f702ac6b4a7444b9843aca708af855b0e7ab7e35a39e57c635353d4cf62c6445fd9d0bfb7ed79a716531acd97307911ec581e4b30eb23d6f0e1b7e5bcab56414ebf8bc9ea19a2d5650eb0e73864398b5cc63462d7d2ca2fabcaae1d61ba2e65c8cd0852d4875bd4509139e0f523c1fc4a90e3e891ab61ea2e4ac97d33c112438cf2d4534db03e95b23c6785a9116b4e114d0b51721722d48f3843acbd2642b231431448c8f1f44c87b8cf4d41f4b53d4ab09113656c56cab39d77)
(e 0x2ae32c558b285e9653343355756436457cbd04597a2d4cd0b907b972bf96f30eb2ac62c62eeb785fd932c661c0952cd9d5bcd90cb2eed58bbaae0bf5dc8f38462c07d26ccf6fc62cf71bf01bcbd1262acef18b23d9561c32a4d97f55c0c8b2adf823d8b6a58757c18d70c6446a5c30b318a3188f654875bc2cabf9790bfaf2c48c485199e23d6f09b3562f26456f57d6316931a31a2d23e95723c6582f5d916f32655c8f18c2d45e8811b62adad5dcf50dfb0e1893d4c39de0abb56758cd0f565c55c6fcbeb0e70abe37ebf8c482cd91316af82d45e8b7972af8ef5e46259702e59165c59afe0db5bc66b0eb187796f0a92fa3045a8bd17d2e4c99d60ce91e5e8871872d2c9856cb936c1d4993d436c1f4bd3345e4cc86d8c291e0fe5bc5f90ef78bc8ccade5fdad08f56c64cb7b2e39ce15dc64c65d5717e14e156cbafe38617a3e8c899723d6f56511))
(j 145
(j 178
(q 0xac87aaee2ae56455d772e421ec3a2658c5fc2e5670abab2668b3a2658d7d03dd0f0f564cbdace1ea3dd870bd9eaaf85fcaf9725ec61cc758d8b035ec591e2ec18b33466cb4972e090e31659ab22f621c5ecb344c2f42f46c4992e46785a95616a2e450cab1e40b5674c390218b50cab6b415e558cf0d79564385a96e264bb9761935dca18cdace6143145c8b497a2d25a8c131ac591e7a8c495f58d6f)
(j 70
(q 0x3126c9722222225c85c89b55d590b386fcbb5bcabab2578b78ab05bb562c6889572e40f317ad08ab1f4c6862c7d5bc19655ab60bd1dead8b79565a99abb8b38ac8d91a1312655575bc2f4578bd9895bcf144c33221e69d7717f332d5823d7755cb90578878b52e455a2209333c538bf15e6cb161bf674a49ab17955c6755b0cb2cd6102cd132c627444cb18af23c6eb121792fc2e423cbf55c658ab15e15e59aee09d2cd595bce1)
(j 52
(e 0x5bd130f115b15f6acb90c717234eb79c218a2c656cb917f384614e38ceac62bd6f654654375d12fa2ae2ae3d56f2e478a26c486ac6acf50f511eb783d55f58c89b12c5857cbf9e262cbe8b199b1a959c2746e87a88766d9105c8c11567a8bd09d33688b1601e4f562d9b0bd19e625136741666789905d99ec495eb7ab20bd2f25bce50bd32c32cab15b59c2fa334bc847ade5e843cf519d19d32ae09792f55b0439722ac599c23e85bc8115709d15766d6f0abade669b62aca70bd0e10f55e459d852faf7831c55ade1ea479611e22debe8b7a1e2fa5fa2608f3d4bb11115b3d43142ed7909523d572e4564af26577)
(j 43
(e 0x1722be274478b90b95bd630cc9631635fcb91633c417621dc71c358d6f3d43646746b447a22708b789d33a0f1b86b790f0cf16ab39562de479eac5871cce82a4f51b24cade2dead96304cadec3861c659521ea5c82a4f526478afe17f2646daae898898b08ceade7085b98b0b743cb385e4ceadecd9cf19d5ec664b7ac60cc96eceb0e0c4a7a5e4c28b52f6b79567a8b38bcac627a614ccade88859df10bf956265d505b9ea2d44cb3aad8b7853b3a16f0898fa3f93a29cb710e2b62dec995616f44c9932c15f275ad2263d42d45399aa482fc9917621c2f25c91e1ca29cdb55d77)
(q 0x2bc62cceade16f0ef56cb958c2ae63487b322cec58156ad97620443c2d53d2f26148f0bd0bd23c55b5ab78578b3956047ace5e932789ea0bd05c97a4784c9ca15b3d4ab5bc2e455afe166264559e28981fda115629c11123d8b5bc5a85599956ccd0ceab62de5795705383f8c292a59ade2de558b78e694ec58c5afe8980fa6c8cb14e4e81bc9d2bc364950a493a5585989d2d456cb96b45bc578ada225245bd5723ce1)))))
(j 187
(j 136
(e 0xc28c389d56d9923c326cc8cc8fa33621ec3ab6bc8bf97930a2c6cc9661653323f86798256d671bf0b30fecb8b18b90e5664479670b52aecd99e13233c478a736c59cf331c33c57c7994e65c3043e88f0a736c5b8539973cc29c5db0e59cb906db563cc57d9715729c2dcbb2758b16304caf22c65bb9216e09d1326d9c2c38548cd11e678708b51727383f9873cc13aac8cd3057d1871e60af66caf8c10c14f4c3b16614244334810438a717e408c72dc31c4e9b60a72044e9e6ce8e599b2c65f466ccd0990d929c5c89d19a3d4b19b60f572c334db21c33acd8ad9c233a30ec58ce99b68cc29ea1eab18c29ca5b85a82e47d334274d917a7991e1320f52645199607096e6593a1c233433c5b8f33d48f0f51c2332668d9182538678cc91e1f4b95e56f)
(e 0x2b2cc97d15b2fcb08ad91e1796fc265ab1762c2ad8c589a93a2a43124d5af19d594c397d2656f055d7d2c23f85f9762c2adafe0e51721b2172b2b3633a668cd98a5f4c3ade539b60b713a1b65f4b19363f9972b673836c9a97d0b498d595595bc595872ac664c59610539b614618232e5a4d929d5926a5f56f0c5873d6f64d651ce5ccab33c5bc13a2a4e71c22ad7d0d90b93845e85c9ceac832c62d595bc578cb866adea487a97a19d5bcd91ce0c599ab7aca332b995b2dc61cbe8b7844ca28b962c44ccbae667896396738488a913a56c65cad9ce18a678c63c617ace8af1965243d462aca558534a90e91b25b8548ab3145987597a1c2b38ab9726d8de2ca2be33c738ab5f428a73a6a5a85bd3504d4f55bcb72fa156ac87a8479d6af82d4f51c23745c90e0bf3842dcdd0eb3145e8b99726d83f8c50ccb7ed48bb1b256ce72650f))
(j 175
(e 0x19943c6646798e3c433643ade16a16a4396e173664498c70469652dc2dcbd16521c5ccce9b6b78f13ac5fc9e9731990db594c719b1b6b79c216abe82e56533411a11a5ca220b9304930c72f46744696e17267431c5484459b2e4598d20bf1726d893234e10990479c25a87597b2de61cb907096e87aca1e65945b8db33433c5b999126342444498639e636d650c10b91366786392636c693d58b18d18d09113a87818ecea1ecb8cc97d55c2ed7b62417ac586d85399e34ade095199304b91e2066b163ad9d5bc8d0bfb4e18243d990b95ec3057d39d590c71666243d43d42d4e1594b71655f4668e68b78d919e1b270aca2ca264db2e416e5c8cd23469c5e57d39d63)
(j 121
(k 6 0xc58cd9955bc312c586385a932122668c11671875bcb9594a69ea17d55cbd865cc162c2bd6702e4409d62bd9b5bd59)
(e 0x2de5fd5918b2c6a68ca8cd05b8b958ce10b93d464cbf9732c6ac94518762d650eb16f564c59636242b6b297b2e62ceac8bf9d62ce61d450b39592f25f456d652e56339c4445646384691e758c59c23d43754510f27e0f511aacade0a2ade59cbfa6aada261ad62c66447ab22ce17e21d6f2b6898b390f11ea2aca1133165653f07591e16523c598ac98a5f51326ab787589b5fca70ab8af51421c17a304668c6972c58d20872e45591a06094555d9726c65c4695eac824412a2e47d1a446ade095156acace89821e55d8b384664b78b9815c8b0b52ac578a710e23d6f62cf50889a131614eacade664be8376acade2de5c97d65c664b798b59d1305c8fa0fa6687a9972fe55ca71822fa5aa8ab299e2fe172b28bf97b1731e2ab867ace31abeab216526aada2617f0b521eb293556c6fcbf8cf1652d42e45aa1eb382e4af1352fa548b555d4539d9b)))))))
(j 188
(j 69
(j 175
(j 152
(q 0xc08b287d0e50b117217279aca39c5945c9d6e68e6aea5e822248c639365e84d93a1532f4eb1e2ce85e8728e726c16a5b8e73ac6b4e12b444408744553594ba90b3346643345e90f6ac2c56f07f16a3ac63ac62d239c639b152c2ca136335491e63b8c50f32f426ce761d7d0878c71b355c31d7b384384cd065d5709361d5339478831ce562c5ec728c53ad4d)
(e 0x55d532160fe5b8f10788e55f46b4b70f133439a42ce50e55f4d697a5c8918cd09d63426a63466b66ce824c4384c99719e2c49b54d4d15312326cad16517b18d43cb7a2218e498c096561c09a1f54d3642a6be98d55d8b19d165334356a99ad16242c73afab19c22ae1264d46ade354c478bd98e17ab08315535bc16e39cce8ceb5a46810e87957126a98c70935847896f2f431c4996f1e20a743d5315339cad0ab9ce0bd5a4cc95754cb7afa0813cc1624096e66b2a17b2a610e24d576cc14ed58588bd3cc498d217a2dc49982c58499ad16e2a6cb83f8935f42dd6f58ceb))
(j 169
(e 0x13117d17a335631ea678eb028a6345eb665f5972e62fdbf0b187ab666798b6bd5704d4e162d8704399e2aea289b15762c17a26c55b6610e26cab99e1eec59ea1812f4ab855ce723ceb63c2f48881562f52326aca98d3d458d450be90e988b199a065563615231814d458d111635f4e10cd2fa2f42345e9e675ade09b05c8fa274873a4302538c09721570be4985a9ce30255855cb921c0b91f58133db315706cce75158f26ce114504e90e538f70f72ac67b16181534654654932342c42ce55d4532a7395a04096f654871ce5e853b16758a28cf09d0b95142344eb1a14563c9b1352f4870c79ce758df8498e704290e5384399e1562f4f763c21d6719555db30264ad1112f42f4ab70431ac78c795a1325e8635bb55cb3b663669ab020c7956568bd19e6358b3d50f)
(e 0x172a28871eab399e1452ce67b1e3663cd571571e204db1e33ca9514e7021ea2aced989b31628a2aec58e79eac796314b17d2ac11a70ac20eb13656863cd3b3a4694d514e71670cd3bc59cab99e79aca053870952a696355c2fa89b1e5bd0b03ac89ab6c78226adb2a31a5f545316b7833c43c7a9cea2839db33ac89ace9a852ca6b0235a2aebe8abaca385630b798956ca68c5aca2cab19ea1b3302b39652c6332ab8a59575bd3110f2b605f49d2c50f17aab83958f2fc3d4a595708d6256f44d23)))
(j 83
(j 166
(e 0x1771b3336c58bbafa2eedf8205772465f5970dfb0e31ca2aca1b328a75875afe1b73ac6057f62c37e759ab69c0ab2e58f17f26a2054543c5145158b65c4c443cdf8c2b167a85f90f3841f4a28629ea4c49b0db335870eb05fad2d58679bf1dea585f98f61d7754c5ec3958b18a17221ea983647d2f62f6638b2b0ec584088f23431a21472b025689d38431ce78c597d0a9b7e62d8718e70aee1b21b2638f10a5966316bd9872e4629ea063af6548204e102f98e2e42e50f2a48518a3c42043854927431ce54c436c42ce519e2a42c4b73355f0a290218e5883855328a33c739521622e4628ea1b31d6a9a1e22617728a549c2be86d94910b2a4cd05f45d38436ccd0e744c30ea9a6208f42d4539557)
(j 102
(k 6 0x2e6c78b288899ebb8222bba965bc44436667847acac7aae6d90b1490f133c234428a914b2ae5c84693a6d8789621b685abe1ca2ac2ae5f45d384172288d68791a4478e136c588588878589ca5585589b177614db44553)
(j 86
(e 0x18157c605570bf1570931562758118123c5f0d9b02398c090f26d5308f30217223c1e2ab855d0f54d9539c524b70693026d9d616e36c23c524a5ad22fab285587f2fe57c39c8f0852fc67aa670827433c8f385570cf1ce578888738634e123d570eb52c38463475b1ea1972bb82ee91aae18eb285fc5f18f26c758ea9351696b42a42fb1abb83ab161365dccf1810ab1cc4d4605b331e4d8eb0c795633d8b43d5307515318e878408db3ac2043a8102a99ce31c67a1ed9887b165dc5babe7a822239d7d12355d771575941d6b78cc9495f4205ad1e20b7674e557c0b557d7d2de2fc2c46d8811652fabf8beabe1b648d6f17c2de2f95733d534c459442d570beaee21e5dce10879c2126beb1608143c5dd8f3d42fa738db3ac0a963d0f26a5f49b54d45)
(e 0xa59ce594788638a32d20cb54ca90a59ce444b50b5524204204b529229257ca94c43955738452caf0c78c3a2270854aae2bd8b05c8b124c54c6555f2ee55c5a9ce3cc524b73ac394a48abae62ae5bd4b44c2ca728b496a2a5450624e157c2ac385490e11b62dc2d270afa6355f28abb8384af8d2b085f55f28a584e717d1770c2aeebea462faafaae1b60438beb7831d7d16aaf88f21e708739111b61ce4c972087135675930a917c2ac4c98b43cf5073a1e2d440a8aa993a26a2c252d851772ae3660b33842a4f562c1527aaeeaf875a6a16a1b23848895762c30a36ce10e12e57719939a64c64ca90be316879ea0a917d3154d8d0e50664c2aeea99572c257c5dd65153654e1161262578b295f0e1102136628d9152a98ca8c2aeeab9ea32a3145bc812c23c4eb0abac289b3a0e12a47a9350f55dc43c44d8f15742c162abaee4d59d5148d))))
(j 90
(j 190
(e 0x992e41572ca54c8f1ce11e8590229649829240aee558a99231ce4c852c23d675dcb18a91d4e10e108585691e70823d773cc810812a4cd042c2b5532ca1a52b549204e11de0f214b3845790273a621022a62ae8595a15a665655143847785b84d9563844995a1c24c89a28a3349891307287390255c5495a708ba2a6156918258570ea7386f1e61ca33a2e4559452a487153156162408b7840aae58d0b28c5a43855f0e155c3842cc7288115d110e116e1021c272956b28385570e1226a4a162bc2e415ceb06f153454859c2152524afa62102a29ce47861d8b0811cab18409494c43954524c7d072a2613544ce702be889ce222a99ca1ce4094938429270a623322a61827396f4d4a4a8a4e811e17e5490e98829639d5f4c42c47d26c3cc9895e0e72a6778cd58c1f5130499022a63887d3acbd)
(j 198
(q 0x2de6cc639ea126162548bd3ac162498f5216c582f54b11118eab88899956ca2aee1d60f52f5776243d457c70966262384c70c711a54815f2648f3d4bd48c3ac5489d0a951413231211e4ca4615249911234f50ab08f31e2fc3d455a462cc21d11234e10e71de0ef234f509310a33c514709ce548eb2b41367784c9ea3acbd11117a66aa61533ac3acb909d0eb2b54509915f1664e9c22f535)
(j 206
(e 0xbd126759812c64c466a2a1d631c33c66c2bc7a9e6b7aee888708f50812922167285b870a92394ad51444c6cce128ab088895f21633cc70791770ab58442d45204cd0f51131d6b097ab2869cb7aee2eec78bb96f6541632756f6246656548c162235451c25dc226bb8b7b2a2ee385451773ad5b0ca9771c2ad8304e711aa2ac211a1235bd770639c2c0abe9a81f4ef0791622a4e50b197e222598599352746cc9a8558815dcad3841b32b4e126aa287384c90f514274d595b111166469c20a3385970991521de4e97a4d8275851b309b2cc8d17a10f24c4d95215717c810b31022a42644097a4386644eb0a2057705e84099e918408bd445633d420408f16643a22468f3054a1e4982cc812f4eb0f3040a22558204479975dc664548b15158f33553)
(e 0xe1102a9b1e2dc0a3156898bb0ab31e2dc8f204204bd594102a9a222ea2be8889897716f5d455cadb0a584bd08109907d204f50479022ac4c8b7a62ca8eb04799720411e40b2a44423c8883d4ab63d85335530ada269a84094b0ab0f52c61f4811d6a983e8f531c56c89ac211e17aa990b1e60a99022e4889ea31e709562dccd0c7a922dd45033c8f2045b95ab2b9a2ee4d4312b196f524b0869cb0b0a6245dc5dcad4d55b14b0cd56c1ea4081eaccaee38452d8b2b452cbd2ac34ead94b31c16e66ac2b281025c8c73d44d89d0e73ac1264e9c21ea5e85b99aaf888873ac619a1325e8812c608795a408cd07d2f575032c9d204204ad0478cb204bd167264222b491ac29ea21e162668bd3ac26a4781ea91adec290f10f29610239cc08994d443d652b45942ad11334e154dad))))
(j 166
(e 0x15315a2a50f18718d59c2e454cc743c6357d0b918eabaee18d18ea5861553604055b7ebbaa6c3b5217d08754ce114b2e439d570b90e518aa9b022a65f4c0b527586d8b70d92fa5ccb28c396e70870aaec58b398b0b30a93145c8d90b3215530813c4f503957d316ab9811231575fd4b0f156d1301348115f2a655ca9149177204c293a708274a9314614f14c40b3a6a5c9ea1522342dcad0852164082056713543c9d3840fa42ca93641965797f11e2cc4d8ad39545)
(j 190
(e 0x2462de146d596554c2fe918394bd1e2afaae13a738755772ae3168a8b98d08a9b0abb9572740febb9572b42b457c9d18e2beabac670848ce104e9c27395e32a1e254d970d21bf54cd68a987f65cb91ce1ca15f52c7385e8b9152a9a2a3e80fe729c258c57d952b4eb15f0ad39cb9861d5f2f41d6afade2beb385e85bc79aee888638eb57c1d6af96f674b98e752c2f56503c4bd28c28c146778e72f5150e10bd28c9d05ea2a2b43849d31c1022be59cbd454569d61de5bd8d54c2be4e8bd525311490a59c24e8a49ce1ce274e505bd2352cbd0588e109b1b32e4e548c2745e9ceaba262ee59438456aa639545)
(j 198
(q 0x559ea3c8f108f0758d2628479ea5489a8b92ae0852e478aee10a6642e5351522ce55c5dcd4aa6c29ea26a1e2364549eaca854d8538435255cb3b3261455ca94c40f5664db1731ea59d355148d13105caee32ecc9ea4d443855ca99eac285bd85384614af27431c2a855ca995f2a4136608ca0c2adebb847b164e817665d7732a919e27a83b8778db1fc8893509b57c428789ea5c80f55dd6f54c54c3c4a9a46625574c4bd)
(e 0x2ca5c8395131f410ab2a623d42e426a75856ceb594709ca1e47895a0594b9454bd14b16717aa99cac28ad857ce10e114931d7715f3d5352a616354ca48a9b1ec293a1ca454384c293a2be5bcb085bd5b2c2c281fd951950c7b2ac98d5b5230ac090f3ac30e8aa623d553063a2643c4c4352a5972c5848cd4ac63523acc7b023269890f1eaa98246bf9771bf61c55d8f44d615943ac57c89889adeca8f54d4bd28ae685149a9823146c8339522a658585070961614a29ca3c406936cc71151caa980fea99570bb8feb79ca708b2a8a4c4514f50e53c4ad0584b7aee54c2cd15384b193117708154d45016eb79c2bb89a95e1675dcf51b30b79c2bb96354d850a5887ab655d770bf36c7389ab1e8993a0fa0fa639610a98bbade40961654c08f11a50abaee4e9ea1ea13a3ad5358c3d4789612bc23cb789d07d31c5bcf144c48caf8b791554c08554c81595312f59d)))))))
(j 195
(j 76
(j 112
(j 133
(k 6 0x56c1454f4514ad595632ae2ca17e9eaa627aaf98d0b916318157da915f3e49f8b19772fc3e4af16322d4d0af0e54f42cc9d0f963561)
(j 145
(q 0x2b658caf85795331e57c2357758434a548e503959d52cc28bba92065962d0aae08f15451aa614e7c93a2c62be58cab8afaee3795abe8585a50f95f42ee7b5610a9a6a3e4a19492cebe8b3b0a4e9ba3122c6be824cb50fea988894957c5dc478af302b0a7a2eec6862c23caf59c0b16358b18b604c4abe19754c6257d58d4d)
(e 0x5f49b43c4798b17e1654c4be85f4b2a624d8b38ce936c08588a99652fc54c4d91ec5abe2bc57cbeac62a658d8f1452c25244456f02b48f56d652c61623e43e58b062cad27a398dd5942b6b29492c26057713d58d5f0292beaee0c75958b57c5dd63534b70be8c5acab793f1652a66345dd7d1bf2eea6a1e2de5785dd5305b88f2debbaca59d8f2ac1dc3f85c859c77374b70aba26538c593609d2e45948d23c23ca281acb743cad0a697723cb28aface6387b8b291329c4f56f2cc11e358b31362ca899631672141ac4283594e24d8b2fcdb17d0be98d27a5589eac21672b49ea8a27a5f46158f2e5650bea1e63c63d3d54c2bc5f49b17d58d4d0b29726042d4c097731abe867577166b096357ce7)))
(j 137
(q 0x36d5b0db585351ce2aebe85b8e5055c693945c872a8a2de7a8395451453d428a47aae1ca5cb1e6d8ab8be9721815f463cb9664166bb995366b08989af1576cc2b629d8f1b6ce8d9872b1e5685cafaa29ceb284f45c8c5062cb94f4e5145037b1e5a8e52b45845c8c716e5eaca5dd0b17706745ea967a8b79ca2de6eaca18ea48788b39bab08b09632cebe8be8d9ac263cbb8bbb2a17231d6555d23)
(j 152
(q 0xf305e82e4e71f24d8f11e6be8799156055f21618919d26cb18afaee2beb7afa59cab94948c32a5e89e89eb2a6b58111513a13a63824c5c9de5aafa51426d8d54c25454cc51f22a648c7397a2a60e25a88b15608b54c5eb1a18d2d5453d454cc6860a8a7987394928a1dea98f35f5650ef02a553634f51853c54d)
(e 0x1ad54c395651532cabe812ab29e65dc394595572c28595e10b2bc2e577316a687388595e15ea6922059a1e2fcc794d36c798a994d39c9b0af16542c3bc50c788e557c444b295f29a59c729b61ca302316b297a1263dc3dd651765bd7d0e52caa6a4611e2be7296e1610b2b16728fa3150b16529a2fe57c57a1673972b18bb8bb885091aee39c7058f2d553085316316214214b960454c478a98d488b12a59cb962c78b1aa68788b931ac286b44f59554ca6859b0a2eeb7a920b396f2ee63d8154c59cb19771676354d5142e4cc86c88d29a1635bca997a2a8b398b18b2dc2eeb7846b1632a62d536742e454c8f2de62c26cd997731655a7a11e5e96a17716e59cb92de366a98ce9851851f22a65e8dd704535a10469e6ccb16c6840845a1e16f42da1073a1e2bd8f0d909530423423d3d2d46e96e36d45594f5))))
(j 90
(j 169
(e 0xb3a7a07c9264d843c9b09b63cab08107796243cc793631a489cea28136588b79569190b0bf09b3942742becbac67792617a738738499653bc7cb1a0594ab15f24c9b3bc26ce75f5310bf17723c7799a22223c2341364e98f674931021494442cd6513d13618d3bc9e9676cc1de88ac64986cd7516359424c9d16567429d3d204e71770ae08130216f6048f18d2ead7a463790b02f881254448c591e0a923c9b24c23ce72f443cdf82d288b7e42ccbb160ef59462d752d239ac0a4631e37e5a4ad99748c9b05eb7e22248c5cdbf63463cdfa7a42c2d259c5f65db32acf510f0f531e4f4c5855d0f274b192631e1813167a89d24cbb9634442ee5f4b195a55c55d8d0b1b1e352afa7a7385253d1cd13d24d8115b2de65c55863cab44443cc792669d8518b2eec68ab9490d791e88afa918be8c09651632ee62d7d57c5f4bf42ce1)
(j 175
(q 0x5f405b23c48c9b3cccd0b918e0bd31c674b718166448c23ca196eb7b9a2eac8849823cf35958b3d40bbaea7a96e3e412317eb796eb284e96218e18e5e8c5a7a498588e95f4858498b939d3118d1a73165849318b165584b71650a714948d611651491f291afa3025f45953116562c4f4beac6498498b92c6604b09cee68b083991e302499632fc62c9e9650bb9ce2fd7d42ce1)
(e 0x2dd630be9ceab86356f56c7042e831ead84f58f2ace115b28a7a9632dc39463a2214b2ad7d366292226ad8b3889aae2eead96323c11e5f4d98b344d61087a7a6346cc8788f08f2bcb70ad91a1025693d2ee55cb18568ab5cd8f1972fe366b39635f5451110ab9455f49e9025c9ce08d19a578b91493d4f318b17d2feab98f03a4b72bc2bd7d17f55c5f8a2b1eb193f13f0b92fd5b42d651572b62b6bb831e66d4559c2fe73ab6898524b716117d55c5855b39ce11e60af2b6a2a169a8b48a59495dcb39572c62ee33470ac2113199382bb9312ac5bd8b0ab2e444d615940f9302b0a961635854905bcab0f33345bcbb9eaa58a5ac2292b1aca21e5f45857f04991ec7aae1de13689863c9b384312b79ea16f3848f0b29ea628b7ac6adb9a17750c0f95dcc098b594594bbade5854b161292b1844c5dce15f4b08c707c8f35f458d612bd576bd23)))
(j 137
(k 5 0x584b785f96f5dc9a8a584f418f514cd704629895bc674c5aae6d8c790f39c62c55cdb1629189fa162dd65)
(j 152
(q 0x59459577091aeeab848d572eea68126b285690b5f45342057d48ce108d3cc3c41262ea40a1e5c9ce1362cc4f50b29a334b118b0f52042047c8e75f4444b28f31ce29a409725babe1ce4444684457f0b92fa7795615657c274ef1f22ae3bc4d962918b49650f542c798919c227a2b4e70b915f17e70afa4085f97d16535222abeabe0e157c1c2c597e26dbf0f92fa57cef24d53)
(j 162
(k 6 0xe116ece98b5dc374f359462d4d0cd13d316708b2936a98a99ce11e50c1ea499b309326cc5aa62dd0f0798c9b1e62caf18b2fd0b)
(e 0x2d255c46863cdb1571627c8ef48c36d0b1652be5eca68af94950cb716f2ac534ab8beac210b6745849b31ea9874c4d8e627459abe2a657c8f1491662ae54d8517d19a5bd6106050b58427aaf8afac24e868d5f31e2fd530b7aa648cc70a49535bcab0cd0c715a6d8e714929a5b8ab23d9d055d7d57ca98afac22aec78a48d95bd435dc2fab082758d2226055f11106cabeb48afb025cd4d09355c36c23c49abe2dd650919810c70d923c9357c24cbf0ab43d530ababe5945f8afa7e2bd0b62ce10638cd16631447aa62be54d4916533aab86388f0f915a6284d9b605f136a994b2ac524a696ec08335533322a63e8ab8f113d31aa991e0c71e2af9532cc2ccce9855bc6141b6c28ab534c55dc16e1f29ead25942463cc55acaa58bb90b10b595571692ca1e62acef1755fc2d22055f2ee5d48f09a9561bd0f54c3142e46280ea5cabe6db5222c23ccd1c22be5b8779563e54d62cf5))))))
(j 202
(j 90
(j 169
(j 145
(q 0xbf95f0bd156b7a62021d6f2f4cba62bb823c67ac6668b18c79931655bcbb8878bbadeba8c79775a4ab1573161021bc4290e1892e440ac631621d8d33c59499091152112302e895611e2487c93a26465cbf98b08f5d423d85204bd3d45dc33ab1b0218f604b18adaeeb085dd495f432eb1ad232e2c65f4bb91e604214cd197635570ab0dab1ab497d5bce1)
(e 0x1915fd632ae3165fc810dbb5a10b5a4bbb260e128abb8cd55c42c5e83850b67433c7090b334614c0a7ab18759451565dcb1adec7866865ccd31ac7b8a2c61cebb855ce11570b95fd6342c19ab18eb36e55c6dc859573858f049843aae708eb57c1c2abb2e0872f421d0b0bb996cbadebe8c094517255c274e12de9a843843a6a31e378ab13516108719ebb8b2ade19ebab1ed68384a48bd4d48f0e10b7aae478cf17abe8478479d62ea5fcf524c5f45e8cf0f52ac385350758e121caf8635c53d456c3a4ab63c936042b421c21d9d2b67583857d5dc3acb91752ee31e9e84398f5946755b3d463c2b5752fa55c33ad595b5dd4539d0f))
(j 154
(k 6 0x52475b561c2ab945145286c683ac70aaeb786ac32c57ade13aabb3a0e12eea1870aaebe87597ab08b09450bf96111e739770bd5bd131613855b)
(j 145
(q 0x149062cb0aee65c0ab6647c82497a10e23c813d45c87a8558813e4cd5bd435941f2be8c718d10b5f4e117d1c21654c53d5bc384b919d09eade4e87349e99d5bc8f09eade5c9ea0f55bc7099aaf87a9490e15856317513d19acc8695772beb0839a669615dc314675773d4625635bd5b18d18d2c2b7823c23cf52f4668b9332585650f308f13a334f9023c873850b5f557)
(e 0xb7a7aab9490b956c21643cbbab6074a16bbac60c742d3f085b36b78bf866d9928a28a87ab65cc42cc588155c13d2e50b28ab1b662b62ae6944fd731262aed98f358455d8b2de047a165bcb70708e512c55db30e542ccf10b24c6bcce8bd9634f458d6919d5cce71e6a2843d5b2d25cc2d2b799321ea28d297350c44d3f2ad8f0c70c70816cc205432b62ac2ad49089394cf0408ab664e71493cd11594316e4839d6350ca4afa0c705e91ecd8b14442e4b0863a6218e7ab660cd4456301d6ad93d31621c4f4ad9eacdade33633475ac21d63362ca479ea638988e91c258c274b13161d6b0b665b89e856ceb584e70409ce3acb18708759492c61c2ab9ced98738b91d63357707093a7cafa33a27a3666756118e7589ea6227a21e639ea27ab189fb160e74c4ab855ce73ac34673ac6be9261020fa638639ea5844e8469721026682f44a9d6be9e613d33a2cac5b1e13d177524e1262be8cd42d5f))))
(j 169
(e 0x1bf0e76ac6acc58c52625f87a99e2ea5dc11e439ee326e087a98a50c23d8b0ad19a5f4eb63c5f42d2c59770873ad8f65c39c6e4c897d0b990ee19ee2ea18ab0819a3652318cc0aca196be8859cec9afe2c2614314c58588ad6756916531abf8c5ae62464f57705498b286274e118a3ad7d0788a2972678439b623c5899aab84f4ce9c24c439c4b9d611e62c75afa0cf55c5f4e116266abe19a564a28c79d60eb32d7d1235dc0fa274e10bea7a5984e84eb3a7a9310d93142ac152ce8c521c5899ac08438bb8bb9c21c22e4870e12ee66a463186687a87a98a2ae3d4cd21c6c8eb23d6f0668234c51572b4e73aca28ce8a911a28631ece95a1522accd08f27423d8b38462c6c85997209113a5698a0b32accd3d50f)
(j 175
(e 0x1366d8bb91e3c4189216e48ccb66332739351caac9721613345bd3d17b5f45f4ab8c0ade2ee604c717723d9d1732ee5f5430b791e2de5cd3f09d222b48b793d59419e42c8f55c4457d62ce105c8f12b46b49d17b15a274b7afa16f2fa70a7a988c582b47f0ad13a4ab1a0d92545ca7a19e2923f99a18d2ca5a58b03e58d62ccd1e235a63b6613a27a594ba9775bc4d4f1674f50c58db0ce9025b85c9ce5682c455ce71f57d0409722a4588ad4f450c628f115a2c25953d33a4682e4b7334eb)
(e 0xe7073a1e2bd97564b287385650f65d73069cab33219aa2aca2466dd615dc2eaac863cf52ca15673af65ccb4866842c62ab2bfac29f85794517319a5f407c95e34862a266787a86c8f536c8d08d26408536d132ac32c7a90e08733cb766c6642349508d4d42546453562465cbe833a4093a708cb98a7ca462261b27c8395131f267b1e09d6247c9e6ac8a1aee19d156ac85659b51405686ca7a89b362e6c7ab20cd5cccda8a50cdb1435dc798628ac9b20f9564cd48d655bc5bcc78d998f5942b2b09351e22caa283155918f50d7d39c08d18a2b466b36ac8a2aca19731e39d590c7595b333c2fa888445931435f4669b62fa67aee18a798c28c51616741f2b28cd62c31ac584795a1c2ce84e98a0b933ccd56428a9a8c5b1ebb821c4995e33cc597f5f50b1650b098a50ccd1971e25858d0898e127450ccd5f42b436ccd16f274638234cf2ee7886286d99a07d274e15f59d48d57))))
(j 169
(e 0xb129c6ac43cab3842aeaf98f24c2ac4998f2ae57c23d693d485855d8f19d5bc674246ce97a3e863d8d31443cabb162ae5bc23d8f19d1d22fa2de4e89523c873842ac628c78559c2478abb166681f45e90e24c9a8b7afa11ec79d6c082f50f0d59b721c739d655c5d4be832ccb88f21ceb5bc2ac21c23ce73ad810e72e464c48d6f2ae2ae7383f90f2ae5bc2debea6a21ed6847b0a438b795670821ed596f16f2ad751814f4f55dc2ee3cd8f26a156be90b0e931e23ccb95724c24c85b162de1d6162748b28cd3e4594c09c20fa7aa1e43a8a2fa1fc0fec99815945a4b2863afaaf8be9975dc594bb8ef2beab83023051117723ce290e2ac22c478ab1850cb5f48748d6f4c41e713c6397f2ae65c930fe2ea02e57f21ce715f3857d17e1c213cc5b1e858cb90b5bd63)
(j 175
(q 0x23c5a4b79e62ca2ae4990b3843857d0479e6047a1e5b85b87991eb78e710e7584c8e72e46ac16e365ad1cebd8d69652fab7957385770e10e15f427a5ca1616e66ac62d219931c19d48d775bd6531a08d29c4388591e0d7aca4796e18e49b162de58d753d416f5a462c63acace8c499d5d416ece8b7aea668bf8b4b1617748d6f3326445945bb129e8748e129235658c931652925b84796f3e42de7797a1c2858b184f59943ce75f531)
(e 0x56c55cb19610335235d4332ba9616755b123316222b7a7a5157715b19d2ea50d6f07488f31ead8a2ade50cb70eb15744c55c2ad77664204b939c23463d4527a2f4669e60409ea6385bcaf17ea28639456cc2d2744d8a8a316b7b1e13f58cbbab68585e8ef1435bc2ee558478538b710e29647b160e0b3a7354327abbade7a8ab874ac262c1573d4bd1ef37e55ade8983164798d087316558b932ea185eaae98a46b28ab8898a28ce8e71ad1cebb9c24e8bd5853516f0514668febb821c4c52350c172a19e62eea28a28e142d6f5945dd610af1ce0858af515651cebb8445435bd630b48988e15bd2352d7d)))))))))))
(j 123
(j 145
(j 174
(j 93
(k 6 0xdd0e51a90ab564dd2bc27650cdb2e42ee5e8b9055ade33e9b9ba13e5bcc53d422cb28beaae5bcc399a0c762563)
(j 214
(q 0x1891650fa778cd58c27412a284cf96331c598bf5dc2745dc4599a524285632bc31cb796116f0db2e45f85c93629c59aee17ea982dca316626d8b364e10428db13a5c8dd0cf3642e46c96613a1892742756f364b70f10b78de4e97a17f2ee4d8b3156668538cf304f504f9b614e182778af5dc61c62cc399a169334e106caee2ee879725b83346c94e384bf07d67c36c2fcab59d3b)
(e 0xbf8ab97f2ce19ea9ab21ba36457aee13e3b626a5185c95664d772ce1e215e5cb0e9d8146bbb4ab1830e45a86668ab867aca18a1de314b94ec314314ac8c7374af14307f1772de25c6f1362de5398a2cc5942ca629162bccf182374f50a118e33a578b302bd773d428c558b715e9d88d0adaeeab8abaa66282acf515955ccf38427c678ab16e15e2cc559162762bce10b79b650c55c9d9c22aca7334790608bd0a1aae13a2a460a7616f5949dac65c9b61460b79725dca30b798a5385c95606d314a90c52cc6785c96e6d8788a98a993a2a6548a996f5dcdb2f4609ea0b48d7ac6b29572e4e50ad9de1de5dc5594e22ccd0f52ce56cab93b13b2ae46828d3b2ae2bc6a4ad9572e41565399a292598a498e2765faee316156bbaa615361c9d89d8c518e2bcd58bf5dc16e2fd3b56c31d630f5276b38678bf55c314678b48a32bc33cb4b5615b5dd575be053848f)))
(j 83
(e 0x16e2762de1deb2b162ae54c9daee6d83d45bb020f56157714a0c5594b09362bcdd0bb8d931450cb718f2866d99709b0b296936d771167799a2d21696cc31c6d8b35dc5a4be97762d530cd19d27a3358117d50c5cc54cd962d6117718eab9c215e2a64e8b797e0af275612ae165051aa65bcf50beaeeab98a09d54cab98b2f428cb09692ca2eeab97217d55cb0a766d8604275492de2a625ea6ae615e5bd57384c70db16e3165853b14d294097b02a6952524ce9ad0bbaae584a994d614e1365790a19572de32e2dea199a16e7a85849d1652e53b3645bc634b28c4ad22a6ac81722faa6b7821ca155cf505cd592ca62862aae9885c98f4ec63c50c6346357754c5bd593bc50d57334db0f515e5cc2ee6c97350cb48b0a9210a08f2ac5bc47966668142479b6364364b33145bcc582acef5dcc7055aee5faa62fa09d1fc4798a31c36ccd15e2fd5738595)
(j 76
(e 0x13629a2cab18d293b3025e97227652854d8130a2aeb2862a9a18a0bb23d65634f536c0c09de5c863b12b19ca13e36c5b93b364136534be85f47d3166e825e4d8fa59d8111e0e55f4c69426386c8c689d5f436c638ab534c505344f58131d2f16e23cb30db27a2ee5cc4f44285993ac098e5c9c21662dc5787a82a64e854d85634569ea534b198a16f2a67a9810b79ea54cb191e5e8274c51ea26c56a6211e276c694d0fe528ab8be97a214a69726d813a989b66382e477ac67282ccc718a2fc2dc26a4e98a2a65fb1a1ca31c9b9570b918a2cc5faa662d4d0c70bf2ac2fc5695e292598b70e52e42e4db13b3157d38579)
(q 0x5cc1625344d99e2dc5f9ca315310c6840989534f117a7a82f46295e2ce5b85b84e9667a82bc678a696e7a94a6c85ccc70c756c674adade2fa4ed610cb98ea98ad96f15b59c56c56d6f2cec69612fa52467c31d7330e52cc589dab6a6863aa6558ab8ab98e34e31d5b07d0b12756126c63c54d730af59ca58a9ade15e365612cce1))))
(j 135
(j 153
(k 6 0x18b0c72bd772dc0af574a4aee2e665cc7ab210a2855b0bf54ce102e4b75dcb30332ac9ba5157732c1b31672fac098ea98a98ae9452fa5a4c08ce98b564af0a689d2bc529ea1592fd8f04a8bf54d495dcab)
(j 160
(e 0xb72e47899616f2a62a6598b78ceaa6ac93b36cbd18e0b715d17a6d85eaa6758b085185caba31e0f2b48a6aeea996136d3b3142cc5c864cc19532f42f54314a33e136ae98a7a8db0534ae98a2e45bc51851aa65e9e2bb94533c3145b86296116132d3b0bb95b2e4b096f025cdb315533ac5dc56cb796e276cbab21592cc5bccf50cd916113b046ab2a98a694a1565b8a99265f854c9316e2fcae8ab2e454c5598a2ee2ca2ee7ab0626a6cd5331c5dc2eeaeb2614aa999e0af2ac4dc9b04eb2a1533d457aee31eb285b95d2d25942dd614ecc50bc96f0c1ab6bb9ea2b2b281f5772f2a998e16557460d3b18f54ca697e518ae842af218318529abba76478c7ace0b0a764e8518b09772758d1775342ca51953574c50b933c18ab289d31c28c5758313b0951425193a5bcb736ce1)
(j 174
(e 0x14529a19b3acc5aca336ac8b285d8a364c364b32b628a3845c8ac8e164c599b60e136d7316515964cab5dc3d43ac3658b13f1561d6b7ab21c2bb96e0c5942364e117a2ee62cc51592e4669b6c185cca1b36026e62d7322d9766d591730d92cc64cbb0e12e651aee1ea176ac8e10dec199e04d4cf3d4a30bf30e156be82ca23c5cb16558bf564499c21ea334b309f16626a5e9d60519c22ae7598a1325c9b6a985b8b997d09f3ac3aca71566685b8a318716e16ecb84faeea284f8a9132be84f899584a98bd37418a1262e654c8528423ca92fc152558932e43062e4c390a13a27cc52dc1565399a70827cc506f16e24cb91e262ca99b216107313f2ac2744fc9928ce10519c2a989b3145e8cb17633462c5cca11321de11e70af22a62744c8a33142b6cc979624b936d3b)
(j 83
(q 0x9d93e2dcef0eb0a54ec60cb750c6587592f0acade5b8a99614ecd90594c510a2848718f2fc498c7159146c18335652de558519534bce11831732ca9d9530595532765585196e1532ac5b9267089d953365870b70cd16e7585853b25e126a99b217e314668a314d17e31c9307b4bc18a5196e0c598e334c7aa64ecab38579)
(e 0x2753b2a62ac1462fa63d532e69d97e0ab38428ca998a2f4cf1730c5956a98284e133cc70a31532fceb05ea7633ccb0e12ca5349d9533642fa4e82dd3519624ca18bb94326d451ea14a5941ba528b75144d8a69726d84f8b72766c8c186349518aa98bf0a98a28ab4ecbf1772b62b6a6837881126b298e2e4a315b15b0dd594a69465b8b289f15b2c2c18930c7156a98594c516e284a309d2e4db3842ac498ad0534a32acc515e1025c8274c529a5b8b2828459aa60d20ca5e94d079234c508f304eb0be8a997a534c52e42ae56cbd26c5344e89a98a709b61812925945cc60553534e131c2dc5844098a2f42f45c9b6658314638b316ea687597a0bd3ac7a8e1634d95e499)))))
(j 83
(e 0xb733465aee28616e669ba2861535dc51543334db1652a6988a18a196955c36d530e51b6b99654ec2bc3349f17d29a5a4b089d8cd594ab16e26c31c9316513b316a98639262ccdb38414a6049d8a19726d818f1bc55cdb54ceb18f1d69d98a09f3ac54c55cb7a860b28d22f5533bcdb13b2dccd1352ca2d217eaba761d62e42fca194a4ec66aa6728a69570c529a2fcb9a7625eb084ec9d185276284c5185156668b31732ae638548c724c14a428931425faa60fa234508cd594e15e43142a5530a9a761534ecbeaae1d62a6529592f41895644ec8d2f4bb823cc50bd0bd3bd8154c50d652e4db0bd05f5532b27793e2945589d96e1522dea185eab21872eea1a76286b29b6668a195709a98e1d6658a1972a985b94333415a6d8cd16e2acc7ab22ae17ea99434ece50acae65dc10ac08ac98f0c70a914a66ae650aa618e0c55f4db17e15236ccd55c2846148d33a1f56538595)
(e 0x2a64bd9713e50c14a4bc56cb7314cb13b25e19726a624cb54cbd1de33c3342bc2acbf4ec54ccf39431c5f4c797e0c795eb396f2ae678334a5ae62e62e6b2a9a56c19a594b319ea9a5e15308d63cad82855359c5f5572fd3b38429a5c8c0997059d813ccbb8b097726d353749882acbf1452dc5944e8dd36c2e4bd05348f2a627cdb3142bc6d9969d81fd3b0b955c639ca13a2ae628c08bbaa62cc498a989336cc705cd772ac9d97e708778b72ee1574ec31c4bca698a0a5315530b729a5c8978930f30a54bc3bc9316e5c97a7599609b3ac7282f4eb262514ad13b26260825c468ad54ca693b0a991e528a9a6262850d7d17a18a18a5e858cbd3bc56aa60ef73423d7d59408554cabb1a2f48d29a5c9b61520be942594ab0ef24cc705297e5184e94d11a5784689d2e44bcb3063a9a274b715709d2e4db051a761b64e957314e15e499))))
(j 120
(j 108
(j 161
(e 0x1690cf2542ec2b2578f31d619e5d92a19ac389d6342044aa7a1d167549015e7385795f30d3b1d613a2bcff634b182f68b941635592f427457ca08ceaee524810de8fa2b2e682ed1729c5dc2b258dcd1a4c307f5e4564b1a822b2628a0861ab20cf19a3fd4b0c5342b1a2e2be2a67faf2ce9872f575043c579869d82be61ac609357cf528a14539c39caf1e624c61c479869db4218317b39d8d057d7533c4fcba9ce4d8f30f310f26cc3564159674c39861162bccf48c2bc58cc33fd5d)
(j 133
(j 174
(e 0x11327613b55caf27e57c4fcbb8b19861ce1732bc2bce73145d8cb15f30d3b1a90dfb0e4fd132ee17a2bc2bcc517e2b66185e92a9d9220bd4ecbb8cf13e6682e84f85095e6188112a2640de5799e7a8458ab8468bd8fa9d95e30eb196f12a06f2bcb1aeea2b422ea5cc37ab99752c64fda916f09d15e2beb193f74c2344e9d2c886fda9322352285e55fc18e618bf05dade5ecb99632bc2fcb193a5d49fb160f319e4ab0a33e2ae2666193a2ae326b995e2fe9f832e6795e022c7d18a1d5bd2844689d30c9fade13f3426289d2deba8af8c318e2e65786197e17e73ac6ceab218718e4f82545a88b3d42ec57ac667819d2bd592ee898348ceade2de5dc57b0e5d8bc8c51872856330d23)
(e 0x2a6bc9912b24085846b5634bc56d4104099aa98578815659d0f52a65dc15739c52a262b2618ac9eace822cc31ceb188985c8a554c58d772f432c2e56314130c30ca09533d42bc32c284c358c9fab246862c5285e4cf58d532c25dc55cb18b18b194233aab98609d27d33564cd6145242465eab608b31d531ea5142e45049795f091aeed498628228c5782f4c32fc6593ab1833d1714a22e5e8528ad8c5aa640af22b66199a0b19865049d5657502644ecaf312abaf25d42be5dc2f53b55d6906ad574ed610bd17718ec393b15727431c8b56c19e5186688b31d530955142ae11a4a95e5d55963417955c33c70cc30b919a0de618cf295631732ea19eb1b16099294b1aee2ae0b91428b88b99ab193327eacb0a0ba8fa6194508133462cb186192620430c993d45ecb1a7617956c1b42658558c58d5f29418e2bca5266102b1aeed687a89d86cd8958cc35254d))
(j 175
(e 0xc306189363414e0935fd412f25e8a09792046855d5d4126575954fceb0cb13a16632a14ac684d96631d872ba618b495d4fc24c31c6790257452aea7a861cae96632c1b45e5870c52f46855d30d3b09fb2a19d30d5d1952babaab21790c314b624bb2de7f84f8f3052b5655cc32742ba5c819c575893fc4ec9f13d2babb9762cc32cf3045b2e13e22ca518d25c1b49e9490a717926cbd0ff534bb0bb574c302854914d674ff31d870810c717a7f85d8cb14ebb82759d0ff2f4c3177574754674bd5657501764d8bd25cc30bb2f2136ae99e1361362f4ae986314c758d230c70c49873fcac87faea18ab19761fe2925d45dd5d58c58cc717515d58d5930d17)
(j 98
(j 174
(e 0x5e4c48eb18728262461d5344c27e798c332a58c43c9f87f05797a3cc30c9f0f303e95e7390216615e49857b2e60cb18dec38146cb8933cc954ec13e30d3b5341ce378c3986bb8b189d96339c55cc345da119731a2eed0866d7f169336695672c6d48618cbaa65dc60c998c1ac61632bd9739c13e578579ce09d15ebb9868bb3a0578b945c9d89f9e65e89f25559049a7659cbb96f1962de2bcc70cb27c2b21169d93e5d8878ba93e33a2ec44d872ee5796330d23)
(e 0xa999a56c5847589d0dcb82624295790a55046d2b2c694d0a08a093a11a116618b79752955344ca6891845aa6246186a993a19f0da61a9a7a857856cab9864e94d5dc18627c30d7748c342bc94a66861861a4609d17eceaa617e39c668685172954d58c22e30caf37a4fc504998458b345c6193a22e2fe61a9a22e08a6199aacb0a24630c29c61a5e2b2bb8b196f0a552d170758c75e4226e0979625531630aca26ce88996322c30d0f2cea084ccc305d5171864cd592ae56c61d531772a6bc8ad845ae65d456567505130baaa615e4fcac975504eb0e712330c2fd531a95dd6361411a2a65285c95b505790b95a4b08226a092215b4bca0967045a26625531675dca55d432a45dbd16114b5045ecc306394a8baea2ee2345ec4697745c539412bd59634bd))
(j 77
(e 0x5742c2c687faba9d8cf13e015ec3b2ed0aba09d57459ab258cc789db0673873a9a2b2116294ac9634ecc315d0a5534ba899ab219e579635dc4fc585451615d4a594d18f1135e461ab631eb1a5e2c256ca695d13a13e1592f45298eba8b30ae976578ab9e62ea654ac99e19eb18898b197617a43c5516314d56c27d3b2b24584593a61a461575e4ac807d5d57933aa981f57956cb19690e6aea675592f458cbca9a2f63565e417a3d57956d752ae246b1a9217b1535d4b49572f4b182f57956c2825e8619422759d1772c6a6b0a1692c633c6b18d2cc9515318308b13e2f43ea76276bb8956842ae4ecaf0c3274274ab9832eece97517f4fc39d63564159674bd12a32e5fcce8fa5e4ff03e98e18e22cc316608b30c468c384c8fa13b61c8d27cbb15733c2b65fccf58d2357589)
(e 0x63413227d5b14d59cb18c2ab25083d97225e3fc4f9d628c03d95e22c9f9fe5d94e19512362448d832ee2ce55c3fa76534af3cc0f327cb91592c62bc2e49f28422c758bb29ce70bb02ee5095745cbb58c5cc60c5852328c45d631e65799e12e1724f8524a6a4651417a5c9494bc5153b22c29a176ab8a6ab6574a10971165c85190f29d87048d5d29a2baa29423a4af14d14d6140a1534a2b5a459491235742e4bd58c2ba3a4af2c6ac98632a5241bc2bc8113e9d97708153415eb3ab258ccb))))))
(j 103
(j 135
(j 172
(q 0x6186191a18613530c336ceabeba829d572bcbd15f0ba97a6199a0cbaea2ea2bce777c2861f5750692bc60c22c32ea1aea61922ce85784aa6a1662bc54d771fc2e63c83795e26a4591a15e22c9b2e423457c9b0a731a32e4da8666aba1752e44a8a51732de19d1f426dcd1cd50d752f42f45c98216622c6083e9222e64a8a519acc9da19622c3b5751432bc33ac988b18350c26ace8af98f50c32ea1b16615752f541)
(e 0x5989b54d430664ba8a1136af8c5335770a0a6a2344d49b2ba2ae2f4cd2e405aaba9aa8a578b783eaea0ceabeba99a18f2eeab95eca82853515f33426aa2aae135282a295ec5850432cb115e28535057a6a5a89a98217b14217a2855f5dc5799a61845859a920c3356af9892b6525750468cd1722f4c316ad88a98e8a461832a65e9025dc17abaabe2bed082be5c8c56845088153454ca68af2ea305895e457c316a189b18a3124584f95e9182e857850cab6643322eb3a6285797a9a84d8afb425dd7557411aa68c2849857902ae9750932eea698a2ba2ce578ae8b395e9a857d8f5d4bd18f2d4116c481a4bd5d4a5504f5157046aae08d59d4d30c332ca97557c1a13154b29250c19a3325a8c15f435aba99d1165eabe55c30a5c84098aa6857cbd0a1525895e531))
(j 93
(j 139
(e 0x15729618f28461af60b4b3aa595750c2ba2857b0af59c5a416657ace5254b0a19360e550d7717d1ce6185298f31657aae1c326e618ab89a95ec9adea2830ca18a6a46aba6216f28426cbd2927f8c9983050ccd29a50af616f08d3046695ece815e60af62ce52cb939c1422cd9d26e26ab798f0c359ca1850d8f5ecbd0af09b48c42c13641b1e2bd4305098261aaeac863cae9422f4534bcaae106578ae830531394588b90aba625e85f84c455d9d28a5098b63c48caf1ce31e2faab95d2f57b26c2fc564a597a24c15930ca112215d2f49b39c146bb9b331ea485f4c79062fc66aae7785f4a109b2042e4e70739421ce5c8cd564102509492fc1795f48317e2b2136be94d284a542c63c39d7b15d5045758918f2ae39d7d073a8a5f57750d63)
(e 0x1ea2b67fabe58c9a809b5f47d2c431aaf97b2341f45a84d8afa5e5e8c68b493646a621167a846ac6bc8b98c4b3a2f64584d41f49b27cf516f08d15ebd9fe0d22c22d4c489b235635740bea96af89b17d58cb78a6aae9885bccb0cb624ff3b418d182bd8b128455cb90c11793123125e5972ae312c7ac62c6bf83058956c1b43354908b3d4608b182e97557c609592f4304b1aaebd9362f617aab82855b3fc5ed594d4624989572b2a19862c62aebe94d16f4c49a85f5630b19eaa494509eabe12358d5728a61826a469421f452ab2ca83d4bb8beac65255f0cd1772fa14ab1986ab8b1a8a2ae22d4d5e43d455c56455c9b5147a8c32844882bc619424686092a18326a7a97a1ea5a8af8afafa48c1161f4f508b0a131d7356426c332ac942ab99aae83d56f0a517ab19595050b))
(j 99
(j 171
(q 0x1312c64d88310b10b06f2bca30af1824d963186cb85782468595e2464d84d99a5386284c4c51724d8cd45c26c4c4a33b4334b18c1162618f20b92623d457ccd6642e40daa29862ba7a9822be31245c9b2ee17d30d0b58c8f09511e22e2f65643b56348c9b0a33cc2624d9261630fa858478bc8f24d93530ca5)
(j 122
(k 6 0x1595bc5ecb309a8459415656f15956d93057ade22d7303cb2630429575116a98bd8ac8a522c47986282136294c306f28c294b786f22d63)
(e 0x26d0b06257954caf9fe04d9462be2ba50a1666ac619aac852c57d5326c57d0b4c45ec858918488a110624cef58c9a84881f56322c9b30c59cb785854b197564ae936246b18b1845d890f627c5bd95282ac98a2b258c64cb18c98a55656f42caf085b1658c0a12cc628a73342cc4984f8a7166859721262163bccd066942b19862b24d4a6862aba29a574b1a16578f229a2f415d314b30b18bd22c3da165c82c62e4ac8b1aba458ab1662b253a162c628cc50a35dccd01166647d564a10ac94220d6312661849828d5d15d2cd5915d08b564b1a1614d565352bd971592c61595dc5348b9794c45dd63282629350ab166262515790a9a8a5648b0b345c28abc99529a2e462ac617aa0a1614d4d46143e8bd42cc329573026d752f45a8b7826c50a463b563162618b195e2be58c26c57d315dca50a517a2c4ff018685adebe95d5143bc5755f33549)))
(j 81
(j 183
(e 0x4dcaf0acaee4d4f50f5177334989632d44d45657d1595745e9862a668419a58d532aebe98f5e45743d4bd5042f454c8b052afa1cab48af2c21535d4b0857ab22b22b25e8cbaa64598655c5d4ac84d5532f43bcac99a584ab94e32e625636545f454c52854cbd50cff0c4a96634aba6231a7aaf20a197a7f9572c67685e86585eb56189234af3fc54c4d59510b5642545ab1235a0d21e4c1634f50a99893d45e95930c625635752306758f5dc2a65f431ebbab2669de0a9b2e5e852cbd5eca49fe18f29255cb99de6183bcc78a13fc2345e9861ca305596242ae668ab94a2b261a161d2284564514ac9428595e0cb97a7f9450b329418d294cbab2326a295e9a82467f8b998612365cc7959334be9de0a597a7f8509862bd8958c11a61833461ab25084d465d5d17aac95e15e4c55731517)
(j 165
(q 0x16305859f1695dcbd0bb8cf9de5eac65145cc2f5590bb99f32e778bba86b18c297d524cd17728aab8ab8b99832f637e1425357765c63557564166a199751450c62ac657a2e2ee29a7782bd5751432e5fcef4c454cb197328655ccd0aba626287faf62ae33eb1b12306142c49eabc85dcb195e2f541)
(j 171
(q 0x668e50632f2578c105e9ea21665c0deac9ea608305593345f4bd89b95ea2847aeeae8312919ea4c4b505793e1623c8bd098a46609860c548c2fa91986b18be9313b41422f2588468952f223cc126c2f454cbbaf214aa698d4c45f42fc6306326c394b1aee17e314a511e668b18b194a5145cc528f211223cc130c35e5cc314795645353128a58cc78a52bd17)
(e 0x515735345dd612b217318f585171595dcaea861ad23433e2f49b30c5352f0608c315d2bc9b16a18658b1231203e9314f4cbaa65a8b11890da32eca8655972f463ccf91e2feae98617a312ae99507d5f5793bc0cd655852f22547686197a2bc0f2bfaba628668a51232b2524c30cfb1e458be861a4663db1091b3a1532f57d1536aca4af209b186918cd2ee5f55d0f531e2f54112331e6bc1895752331ec595e858b08a190a17d0b1534234be8b15158f06d2ba618a699728a2eeb9943334a10b12fe4bcbb8a0997197565b71970ce5058f1772822945cd4367cbd016266a9a779430bd62452a920418a12357b21626c9b8b9937314af45d63))))
(j 87
(j 189
(q 0x2ae2ee2e69aaba2ae29d591572d45756312f2ae58d791592ae0c5162a682c48d6345eaf22965a8558f31632b260aba2922ae58ca6af252a462fa1735655d0de15d2b2b9a6a182528bd0b50bd0dc334791829198629a1595cc831450bcb3a19ac7a8614d63d2317d2c252c5d54d2bab995611a2945389a8c2935234ae9422ee2baac98a08d314bd30c234234bd0c310685ac618f50cab96326d17)
(e 0x1431e61bc50c7994e2d4bc91715922e3565e9861594dc52a4602f55930c910915345a861aae31e39d43091a2e4d817345c5a94232c5e89b18631e31ebe8a295d56467d2f22c5752307cc5a16b1856597055a8a1561eca084698632e5eab29a866866a8a0f35644d4575592fab98c7ac6cb83cd452c6d68585452c616319a8b88bb1a5f55928252a162c626aae8b08624f55752350d6f04d8b9a9a17750c4d99a1367f9452c616958c0fe5a59d2e6ac866a8a59a2e0b345ca702cd452c68b86698a5a82cd772c60b35142c6514ab8f6be983246505431571ea58d895e54b))
(q 0x19662c1ab1963f8b55f4c6a6258c4c5492ae31a3123053117505e96a609fe2be19f57cb799616254c17a6ad5f32cff04db3a2fa5eac606d624f50cfabea4916bc85248b1770a2a92458335595ccab19917358ca28ac87f334b345d4b))))))
(j 102
(j 119
(j 97
(j 145
(k 6 0x5394235604313e6ad5f65c3d4ac94e878a995918eb784dac622c50cad97b0a6ac60c55bcb496354c2f55919556d9728c2163c8a72de5784ecd58afb0e5bd0f15e3562bd630af31c8f)
(e 0x8b1362664f85ed771491422bc712c6d685195714e2ae998afade318a19632de57c8f05eafa31a11e13a62afa3482f57d2ba1495f469744175674a6a920d22c650afa0a15f44897adc82f461c55c2ed3b2f41f4aeabe50850b32beb422e8c29570bd58c58cc299923c5dc57cb996331a4cdd957458c1646293a2b46149b8b797b2c628ab995f2b6ca8b99462bebf94216f284b189d97322c4e92230a1822295d33226e5cd63234bb17d3165fcc68e997f11a6742ae56dd72fe5db0a17f2ec468ceaba56d991e43144699d142142be8468de857a8a2ea5cd9d1d3304a119d23c26e3498a2c6352609991772bcbab16ae8be95d05913323c2ee879424e96319d5d4bd1632ae43d8565d5908f16f16f18758ca363c61c5e8c7abe5d858d532de57c2ecb7aeea485ed372bcff))
(e 0x30e3fc2bc5dca318e919590ba8b795911e57a465387f87f94ebc8a9865a462a6136ba8be897146b18bb15e4fd0b2d426262c5f5632b2a9a662661224cca197629c0f65d946053946468258d242c3d83d97657a2e1ad42c2a658d0b14d2be4ec8b16a047aee518a69770570abb4263c6358c58d3b2ed172042bcaf9fe10e31c21caf051aee538a6a2e919621332ec5f4a31970c2aae54d3322e22c53ab214e22e3c8aca6623c4b0ac9767f854caca661332ed1709997628c5796a408858cb48c9f))
(j 133
(e 0x26cbd16214e2f229c5994ab982b63f8aeade4bd7304fd5d204be97a1452fab996210a2b25e499ae629ca5284136ae84dafa15f26c9994a14a538b155c2de0fe918815742fe246b7aba5583fa666585e8ad98605fac661a7613e2ed570af90214a5f8a72e62c615f29cac9635cc394b3136428728729362b23159917d58c9faae6385dcacaae12eb18b198e2662bebd8afb0e17f5e5571fc29d8f0b1a9a2c6ada5e09758c4bd452ee2a657c988fe21c2344e85d966acade17a1764097e15f2ec5cd3315955c9f32ced)
(e 0x769021dac697570422e366ab96304f996285535f456d752c2565990a51e630d850349da684acaba17a2ac48c7b1634bc55c9f19607b2d43b5793ac27cf309f21e618524690614a115e292328f50591ac564a70fa2245dc3b5232ccbb3fc2ba9d8609867583f8af3cc4bc768ff276564cb23448c8b8618ed534584aea76564c55ec2a64f81a45091a5644d8508a72f4c30bd0a48b527c21ca70c13325d4c313f2eaae9d659826cc316615d1da29c6189b3ac9f2ec27cc709f15d204cb05748d3b40fa23cbd30c30ca71e60a59772ea2eec38a5ade768fe2ba30d631631635bc8b21e0be93e136bb8b11492c2469da5d99605e9991cabe872a9a5d426d633b4ae8c331d230b311a1232ec30ebea921532c64daae5ccc71572fc61a2eaf82f48f05ed0f2be6192329c57418676875abaaf876ab2186a992322e598ab15e0a72f414e6195f3acbb1fe3cd43)))
(j 101
(j 117
(e 0x568f2304304630810b32e46085984f88b17d205792c4304bd4ec57c7b1831351464f8c197a978504ae8b56645ccc1aea26a29caf8628ce14e3c9663041b329cb322ce715d2ae11625d5f15715d2cc2cd5f18331460d674d41462ce4fb2e2b8af93529c25c4d48b5bc3045e4ef05c8fa0b1654b34d417a4b98abe8614ad1752f460ab26184ed732ce2962bec195b1834bcc78c9aceba89885688d16aaf8af983296574ab95b1f4116588ae902628afacecc85cc8b0ae9ce30d75306398c124c63c58d4d2b22ea52cbb95d15355cb18a6af62f62855926c1fc2bcf30b78f322cbd05757f54c9310f0fe7382ea58cb7af24594d1675052f31513)
(j 115
(e 0x13a4d4beab253410e8589f5dca995b2ce099ab22be7aaf65d80ac97b27d7744d331fc63c8b099af64b8d18f52765cc54d33226c38898b49735649885faee0b95149d8f50bfa762fea986cd332feaca261e6af92e0b4a665cd591353d49d976ab85fcc52f6a5889840a7619935e27ab3a6657559045a2617d4ed7b050af6ac8c31264d8a685cd4d51426650ab215955cc32622e630d3b0c35dcef0c190204096a0812d49d15a7a8989722626192628217aaeab215d564b357c2825343d55f1cc22c5353130c4c49b08126230cbeaee29a14d504aeace55d1314d08b5742babc9029d98a1752e46141f461972142ce89b274608c38b317259c13abb98a13a609ea1361865a83e89f0b52ccb9182a285d825c5ccbd916618ae966cba769aa1e12f25c60c9798a306bd81265c84993617a2e49715716a43abe07304c45f2e4bb24c0cecf936093684c785a902142ac8114935f42f49b25c564873bc2ecbf42d63)
(e 0x2fa63d5718f03f8c75bd0b54c978be95d10e0c4af232ecaafa0ef1f55d55d3b0a983fa168997212615d3bd23085aa689842cb94bcaf8aea76b189193b5645ecafa621420c78faa98b7ab20a354cb7b0e2de9985653326d13085a265c815a574beade8589b02847d42caf5142a6535892f69883e8a14ecab0b384dab66385d53552c654b0ade30e1876a461d952ec22d4b57c0971bc4398a3fc3149b58c0b357c32e4b98ab19860c528c3fc2c455d7757cbb0c558d3b15717931215a5d93d32a30e15a3044e8b552cb1840826c9316f21d2f31230e4f976beabe0ccabebe94d315310e52f20fa5e84b8873141752e4172d7ac23e827c9798f26d795140bf9616bcce9ca3e89a98aac8136534bb97961cbb17913d664a4857c43afa5eac6176b984d8b9564172acade988af8ae9572ec51825cbb5ec5e4bf8bb2be17a2faaf92e17a5fac69d85bcb1a6609f2f55704faae58c58d6f28cc342ced)))
(j 114
(e 0x1591630a124d5f026d5316c2be6247d14abc84d95d1a424d633fc2b230ea988bac6c48c48d22b6246ae82fa50adea9a1689865c3da2e48c58d8914d4d45bcef0a52c25342c68bab2142aea1657825e2b215ab195e8594a0fe18b24c58c7d1592c6528ac96628424cbd42cb914d4c45344997d17d29a2fa4994a15b22c4997a2b229a56457456ade3f8a6a5e2ba5789514e55a26b982ee2bc9b48c5142f42f4b18931315e447b122f2529368b86242ec4c47f2e52306253126c9357c17d2f4768afa7a1da284c5a9a3162fa534a5142ac972049a9a5c8136be8fa07d5f4b92f423c126bf96f0932bd7d17911e4cd4d295130578b92c42bc28d6f2954542d5705e55f26c5e46246257957cae9fe2bc16676852af24c5770bd10b295630a50a55f457a8a15648c3fd5306904d8fa2857d1952f229ca69332942f2574a1050aba3495614d2946257d2c50b44d49)
(j 99
(e 0x1530ce26a4586927e7f85745f4a98fa62a261860a130c9b049a2662ac607d30c77858cb793f44cc51a54d5590ef05b16357c9b4c41232d49f1132c415f58c9b1de4d4c304f8c35645ed132c68baae2ae2b25e8ab827c55a2eac840a9a13e45cac8aca825dd5d3147785bcabab29a95e1fe30c0bd22cb1a460c33fc2d53115d58d5f26c2f428424cbd30cef0ef2c417d2f4ff28a5dd355241fc6184f83cc9f14d2ba5595e1132b2368ba98553454d5d0eb2c6af9261411751532b2ae8fa0acaba4a8a31a51317515e988eb15d0b62ba4a9725e98a24632e619de0c115eac9454d573)
(j 174
(e 0x17d30e1a95f5970bc9e6ab95e0ef5f44f8af17d2be5cd350af0af136c3957204bb27e08b30c6847685cb1a2865e4b9afa5d82e4204b35e430d7365cad83b49115e1da618cbafac1a1e059b3e2ecb90ab33a2ec4b9862ce5785c87995e30d5727eac82ad3b0c330637832eca8d399b67d732be59c6557f4d40c32ec23c4fa663053515ebb82becaa1e33e5fd3524c55c9f8af10227ebfab27a810233b321269f860d9532eba89d9832bc32ebaaee56ceb0619763045786f0af204187245a124c26660d9d5642cced58c08b655732ae60c3ad53157066caf65c2bdbf0af60daf1772c65f8ab8cb9d632ebdafeac83be9d8df93b55c6345ec6f59c61d632bc66cc19773ac50465cada7687b4218743c43cbb9872ac2ac55d872bc6ac858abb2ebf84cc9f15922cc15f513)
(j 154
(q 0x30d995cd331332fe59d8d04e95e2846196731aab97509d0731662bc4d8c36342bd755ec30eaf85ed67534ad85d8be986ab859d570bda2ea6b122f6ac8bb84eaf632abeac29d85dcbdab205daee99859c8b30c30caf534f50abae659c33e45a9a0b32d5610caac20a76ad535d4eb)
(j 194
(j 166
(k 6 0x167116116282624bb8da5297544c634368b392615ebb9ea18d54c5e461ace98829461b4222e61d8f58c30e55d9f11713a61c99ac630ebbafa09d15e5d45ca2e4cd59)
(e 0x8798726214ab18eb54c2968b8528c32d299ab22c65655715734211654ca5a8216932a34977312504f52c60f226633a8bace28459ca589f9636748b5640ceac833852d3322cb3a26408538af1570c14cd170bb15eb18ac95730c13359cab8bbac6ac94b19754d135f49d14b2c210234661cca8c6af2898dca6258d531615dc3322ceb4a661a559d1713313345c61b3aac91a08bafe5a4ca8cab3a22e4cd8d5645654b2b62b6978b48999175645883acacb7a40855d5965418f2b299b7a2958954c5d46547a9595cc5647a9955a456d770ac8af44d6750455c2ae53899aeeac85295926212eb18459d6a9afa56845d670a098714122cbaa2613abbab62faab96113316908144cbb89143c2ac528fe2624b8c3afa21e5d44b9d6a98de8898c795322d331572f6584af0eb5d49fab209715e8b88b9164bc1d65f8c354c30c45cbb26622d7d58cbd))
(j 94
(e 0x29489917186564910a5a262b261af6102b48bc858c8b2ce25d413ac7685cc7a9312eeaf8bbace14e60d532b6878584ab85d57b2aeac95e15e879331d62624ec4ed57133564bb17513157c276c3aae584ac92e14325c5d84d8bb18657ac62ea19754d6713b5a4b095f133564b1916be83f85d8ce2ea4882ea898de0d22ae9dafa29643c5d94126630ca51752f27a93a2fa52cba96913b57c2947aab65848b1330bba66de85daeaac8be9590bdab2b39411672b2a58bd9951574ed612bd8d)
(e 0x634d2ae61dab39771132621ea4c58f1026f4cead265429a5288118d3d4caaf219d52c7695f0ed56d75704166bb9632b20c321eaf8eb10f4ecb38654bc8ca9023e84e8588da52844c9f2e5571132c62f298a962ae52c5dd0f0368816accb9d64cc25ca59330c1a76878369d6bcaa614b45c55ced3062262e41b440a629983c8810a11b5a95657d0568d9a263ac2a6899635f455d3b0cfa824cd592059d0b388b5647689d91a1eabc8acafa3421622765f5a12e4266468a1342ac8f515329659caba6222845cbb97b1175fc59ced564564625672ae57d7d1595046d63599)))))))))))
(j 117
(j 174
(j 137
(j 169
(q 0x4597f2de0875f4bf86597d39c58cb79c21af55c9f65c386142c1ac6304ad86bc60aae4f8db9792ae306bf97e2225f4394314970c52fc166728c16bccd9b635e66c2d57d3856f0db08b3145dd7543d890cb0598c7196c89790538c521c6d86594631d735bc6fcbe818ab990eb797e06290eb78c7182cb836d6f43d35)
(e 0x2ee6bc9b806b31c31d732bd8359c5f42fc1bd8326e31d630952bc564c15fc334332505a502a46b70c6f18b5ccc74fc4fc254c58c1159282594c72fad281676653f31d890675656256f16f4d458c5d45bd630c494226c26ab796631ce51bc608b38c10bf11eb183f9ca33e9b84d4e55bc991371375bca75dc5fc5644dd654fc5649f982182bb86393510e5dd6f0c48c74fc60cb9977724a285c96156d410c1a7e2ca2cac49355bc11e72aee53b366d8628be81fc1f4e11b614e1323f88f3159909f17e23cc15dcb90bfaee2fe1595dc60b7e5f8bd9592bd3717b15e1672f6ac982a281822b662b325cb0619f4d56139c31210ecd82bd9b4d56f1672de60c59d3567c2c2b39893065bc4dcc18c765d3f0b2aae60c2c29f9975cc55caf049863a8a5785c9614fd671675ec5ec9aade0875bcc16fc67c3144f8bf5d43156f0c70a7564c15dcf3))
(j 135
(e 0x618a708f13b2fcc196a708619ba0a13844c8598a720430c4edc30db23ccb8599ce4898a18a658498126489ce30cc508d32c2b6629b65c84f870a7614eaf8db13b2a65dcc19866687385cd9b55cad86259b54cc59670439c2b78a9862dbf0e15bccb98632e57ca998a3465cca99ce2ae66cb98cbabe5bccb6648b0c99432e67385d89b8ca23cc30b92c2c18628cd97758418acc9721935dcb9a8a9d95e1ce17f54c50cc48cea6ab79976542de5f45bd536555f16f26e2dea98a19732e5590b796e36c60d9b2a6c5836c61b4664c30cc9ade60ca9aeeba8306b38c1afed382be7385b99a5c857cac9726d87399b4ed990b98b357c60cdb62c19b5cd3b5853f)
(j 169
(e 0x65d7f624664cb9c232e7796f0ec93e65c778538668be982d5860b2eaf8c4afec5847866c8f55c17d6ad5f65d3b0cb98319726d891c26bc6bcef09732eb78d38bd09318e182479b63565bcc1824d8365ccb18b06f60ccb86d8c1087335a71a731cb357d630c5a6a35a5e5891351de2c65bd9719731c1c2998708c65f86c8729352fc7099723daf053aae17e2cdab05aaf2b78668e50b33046256365d5f07f06727d7317f1421736acc1abe07f284999836bc5e46246bd856ad7d3260fe3059739d77)
(j 99
(e 0x16735e6542644ccb392a35e5089b5dc1fed78bdaeeb185fc57a6609b132bc84cace7f87f92616e24c2857557c4cc9f15f1522ea669e60de24caf8b72cc24c4b8830952bc60986cb822c36ce566c65c5baca27c2dcc1060b32386728e1aeaaf85bc2dc7fb2eb2ac60e213eba8cb99919c284e5197305771342c66d89318613209357ca119c2dc508409b60bd56493132729762c62de618f319f0e15bc304b760c3cc24da309360c24c6dac612660abe4781b6d3ac65cc17324c334b32dc624a917316e708c49fec18c19893cc1955bcf3050b2a32ace96733ec183fd83386598508705952ceccae61b62dc3fcb3183141306b9926c58b28ce96560c0b760d9d6256357d3f)
(j 92
(j 112
(k 6 0x12a5f823d772be2ee3fac61734ecaf85196a9f89f8b52be4585f95e1fe57c5fc2555f3162beb7ac608f234b795e13b2be3e8950b3614b9a7e6c83e836ca109562cbc87d73485)
(j 108
(q 0x34a65c6455f23c624b7860b4a2deb195f59c59857d7715f4ecb1af234a32ab786096f644b997916f58d431672be2be2342ce23d912a436c9b15f2dd6307d2ce5e4c2aea12a1fc27ca188f234c10c19672cc2cd5f29a286625634fda702f4ff1e62be498a19b64d836c6192a5484fc9509f11e608af2c6468234c12dd8b)
(e 0x58cbd16756ca904f9671d41fcc291a11a5083fc8d2ccc103fcbd65c4ec4ed4327c4fc2feb98c5ade1469f8d791acb8cb92e5b83fc9d9161feba9635ec1163b41fc45b565d49f09f4fc22c7691a07f27c3ccb3116608458c12dc2dd6357ccd15f05bc852846245bace1525994308562d3f0a91daba83f8b711e28657cbc8b78ad96e3790a2be2be54aee0de23c42936b182857317314e598509437244a823c6f0feb18b38a156c62c12aaf91e50ced2445cc136234ba9da58d5f3344f432816e7389a5949e90a3342b624dcd2ce2ccb18bb8b34f40dec48479dec291a07f694af8468c323c30d6707f3062ed430f32cc95304db)))
(j 127
(e 0x2de3497e19d12aac85992230c2c62b6548fa564cb2f409524427c598955642ccbf15f26cdb023567564cb3041d169459caf93b1d15dccab5631250c29d5f4fcba963244254624a91a509565c9116f50dbd0e88cb16e2ed5f15f5346bd6305b95f29c57c9b5e47d15f15f34a58d9d32e5ec0a757c9b17e13614e608bf2dd8b2ce136a1ab26c862c26ae884fcb757cbb97a17a6585e9863e8a1982046982316d296e31660d5f0b70b7264578c359c59d970b18234c32c6b3982bd826cbd18227c518a704cace182c195e30d435640de4f8a30c127e39caf0e729c57c4cce72fc50cc3244dd0b509b2ee58c7d02cd8357c2645a89511ebb85aace33a2556f0832d2ad97e1b21a358ca932ce10b396609165c65c811825b832ebb9662b65f9c22ee3362c6bbb2e50c65cc12a439425d752c617e60af616516a598b294e0a72cd7757ccd)
(q 0xa19830cb58d5f2824d433aca98b66c15f284bd053abe5d8d197e6d89a97b32e0bcac65babebb822ccb08b3349f86c95e798af8e10bb9c26185dcb72be6682dccd1867981067287292e5d8519820ed60c6097e30c16e3055f58cdb022c579632d4e10bf394185264349b6608a185aabe1da548a195f304cd5f48f)))))))
(j 160
(j 135
(e 0x28acc8c6ac20b095b152c698a5c84597a15f16753433a655750b363432aba916a9808157d7517554cb29dacc85dced584c51532f4e702c29f8528f2c69750baaa6a698a09d98aa697209131426a5c89b1e42445ca7e172ba8ba93b294172cc86290256818abc8f2549da14621448857c815bc54cb7a6e12224c2147f2e44dd3f2f4db042a762ce0afaf259c932cacc8af17f2d25dc59cb48b3b0aa9847ac215239c59ca12e5ab08f3322bd831655bcc305853f4ec54cb79161b659c9f8c79160da76aca3065797e31a2f25bc3b5991b49a854ccc8b0a7ec68ccb3ac28a695e628bc8ad29a08d1352b5792dea282958d584cb38417957c384b4aa659c54d6f1614fc4dcaf23457c63430aacaea2d2564c2b165c8bba6e049af25bd8d0b31860a649aeaa997a26e4ec61577534d9)
(j 137
(e 0x2dd3f15b18b634bd29a2fe4bc1261bcdb4fcc70c76645dca58a6ace56c8f1772e69b86ad8f54c36c27e2e4639b65e8cb18d13711626e5797a6c8bb8bba9659cb18c2a9a56c2a42946d0912f4c705eac6565370a9664c569431a6c82dd672c669c2c6da952638ba94d17559c4bd6362c2e4c68dd66463463c565735d4a6a6e0c797eba9991691b35d4ccb5631eb197f54d8906ad5363c63d5b1992ea2eaac85eac2bb8ce8af0bd32c2b4db18a0cb18e4598f063a8a579bab3a6a1ce11a6d8cc99631c664b08ccaa6332b38ce15b2c2979730db97ea991614d5cc2e42b6c796eb285fd652e656cb396136d3f02a55318ec496558ce1)
(e 0x15f5d4569b66342a4659da2be6c8dd1860d295ab298531a5d42b54d18d1025349a98523430aba93f2f45d4a90d6999594ba9850a96342a4ad1e42f45690a16f16f5d44bd8b2f42be54a9a17a5358536418d1995d55f26a3c87696a2c6549965c818d5e456d853648d1853163941762fc5c9b2afa9a2b450c9a95f0850bf394b7374ff09a95f2de5f975062d3522cc31ca17e2a42fcad18d15f2c6a68c695a2a4b91ad1ad58cbd36c63462d892ea2eab194336435e59d892be31acc8768f20fa294ac9ca1cf2de1e5771deba8a68c197957d6332d53062d752b227eaf8ceac65e85e8acaca2b2c29ca1622be528b95341225342f5592dc2b4728911622d45d4bd16319d5d4a557c58ca93b458c2f44c8ba94a2de60c5d8a52855f0a12dc5d535374c7)))
(j 153
(j 154
(e 0xbc8bca8a3fc515590b95d4be8ea9930975f45d5792b2a98186bcb3269ca28c70c88d4b5ebaaa60b92fca988f13e0b92dcaf1fe31d590c75f5771950c35d466d77181195302baaa622260465afa50ca287285f98154d490bb98154d4b0bd3023d4658579835ccceab2b78644ceafa0c35f58b063aeec495918b2a6c298102bccb3ccbb8cd986b7873ae6ab82b2659e62fabb82bcb90bf1af32c60a8a738c30e717d2ea5f96f0ba98e28a1fccb1452fdaf54d67)
(j 166
(e 0x18156c3fc18960cb707f8c760cd3986b18c08d3ac6a9afe3161e6be862cbf2fe58d5355c67c4dc66cb9a8a3fd5b0c8b165f5570b91455cd690b75d416e5c82fcb917d3167785b91e61865cc33fcc4ac607393e17d22cbf38462d890b31962fd631633bc6cd7554c58c2a6c5ad25cc614bf9814dc61454afa382ba98ac784f8a9afe1865799f18e1ce7f8549493821fcc28ac873ad21bad28f22b217262ca2ad2728a28694ba9ca255592bc3fc478bf2e6b196e0ff5a41fc5f8a993e3fdab0e91661c1564a12bc2dc3165c857a8a54c7fb56bc85786acaf2a467563292be81667fad25e42fc17250af25f4659ce17358c255692dce5384384364af0d93943945799616e63b1217e172578579532ea2ea5bb8225439d8531577)
(j 169
(e 0x17e2ee17ec7b5e2c6bf89e85f97a6c85f8cb0ff31ce505bc7732a6bccb0c131c2f4d90c799630c32c1bcc358c27c8b0dd66410e6686696632ce50c2ac663831eb49af63463c59859b5ebe982cb9520e5334334b30c793e08b17d6649f6bccb0ff2de3324f98e2de618bc97d0ac9815bc635690cea22bc97d22c27a2b2beb12728c798958cbf3841b322c54afa39a599af1754dc4b85e86cd7f32ebe8de1862c65d46f5bc32cbf8fe0bd624529750e717a58d592fa5f98a16310e2f57d1815642de25c8763c5d49f15731e25c5d53724cef)
(e 0x2f22ea7f84f8c49fea58cd94b1c2b78be865d692ea7f85b8e1312b7a92023ca95f463a96b385c96f2fa1c256cff58c384b7830ce15f5570b907f99a58c58cdd0e72e661afa15e14e2ed4b5bd4306385f8638952bc4faee708c51de15e1422bc5c9c23145f4669de18a4793763c1bcc68514953745cc5ccb397e18d6256f60c66c1fc3b4309ca31eb18c12fc6389f0bf3124dd6f09bade57aee5b8b78b393e3365bcc50790bf3142dd970dd0c52f4af5dc67cc78af50c1362dcd918e17a63cc5624f3063d972eea28a286759934ebb9c215e2fd3707085c88f395a5047b1e59c70b2ebe8614709724dd8928618f19b31e5fa6e15e5c98a73836430c668e731aa1836461a86335970ce9b239c668c2873afa7281fd9b304304bf2dc25472999385770c498f5dd5b0cb9863840dd63ce72dd6305089765c33a638bf3856f3fd59))))
(j 118
(j 136
(j 99
(e 0x15255cac96509b09b4bc60d7f2dea984f84fcf32a461b2e25e3cd7b016624d6560c60d4d4fc0d6c193f25eb18acace2ce1e6b28c32c6b796e0c4ab26d85bcb75944fc9f0b91522c6c198616e394b18b7986bb85954b4bc1660a50f2c697d5e5990a53942fa4faee1ca22d6f14b58d5338420ca980f2538ba9795bd5309b60c136b297720cdb0b2a7e17665d991795d45e45e5992eaa993e0d613129c7f2ce1834fcb791e2ea665791671c4f308308318b2f2b78db1bd6308f27e2942c4388a93ccb30750c116a3943cafa23c5e44c4b916326c4fc6055359c478294e52cc7f01e4b529c6345a972199634b194a7085d4b38e5294be8c097d31a5d4b11c45d4634baa7e172608c4ac6549260f258c59c9897224c5a8458e52b458c728729262d49512f1e624c2d56323c17665d633064d8499831971bcb32dd5f)
(j 169
(e 0x18617a2fc17e23cf31771c16046046658d5e42a54d0c1332be93e668728d5af2664ce8ccb1a1821825c8cd5942f460866972352334a95f4704a6b026d85f427d8d6ac5941fcc1afa5e5632de604cb57c1793050f2fa072b225399755c15f3358d18f5942e6c6af2d5887b261b630d6f50c1025989f0ad32c1e46597208f2fa8784fae6618c697d05aaf2604be91630257ce52fce10e118118109b66447aca6085e860b322a57d06d0db2ae608bd152c687085497e136608cb22c55c5e84d98232ce515f11e5f5636245e45f4ce8658bc966b18bcb5216659cceb02af84d8dd62d75)
(e 0x2caa18e1052abe668468f31c26582dccd05bb065f85f9e6336254c30a90a92fc618548a733457cc136c65416e7295a30c33215a729b60351a42a9526085989b0b115260cb1abe0a96acb1881182395433342be5a8c195215266866ac670afa4784097d09f0b2081116af89e8bcb1a4684584589b57cb71e42344096acc85f84693e1fc27ca91672f211a2f55929a5b8ac879acaa18798665652b2468548548b9acacc83eaea332be93e13e5d4bd0b30fa0f22349b04f8fa5e8a92dd5f33456427cb796e61856426d652ea4882b25b98b15959c910f2d28c48c4afa548c097932a12ab283c8c15f429a5493f63459c166c6ab25e42a5950beb4a9e862c4793658c40866966b2b321665e4b38bd5d55f0b78c1594be8b793d2f22be352c7acab1a866d8478c0a7e1b62a4534b18a330c790618a963c978659a51266355f22c594ad827d5f2fcb5384b9)))
(j 109
(e 0x5dcc0826ea698abc85c859cb954cab96f4d40a954cc55f42dd650bb98b5f431a24cc515abc8a9b02af828ca98594912ccc515a122618bf09a9225c8c69590b71762b5650b957c2a614aab98a2be70afa0b95e4aca6a3cb3219a2ca24cc50c52f45685682b4913148109106f314b90739862e4594c516e18a5e55f1e5750af856a6ab385198a07511a564e72762763f9662be26c314a98a9b121992cc49abe22857d3d0c4aa6628da09357ca91530bcaa6af9572ce5bd3523c2ee5bcab91e9b84789b2fa136b284d97a2dc2f25c826d7954c6045bd79514215614d428cc5194c11732ce4dc5658b02e55f195595735853f)
(e 0x2be5497d17a17aba82aebe9524785f4b9204296ba95b15f5f4b2b320c094e3c8c10afaf26045cd7d1ab30c8b08b19529d750bcb322cad5824cb92ca6082e6ca9025e5752cd5308b0c15d42d4d49810815d46558d26accac21532a45b8c317d1572e4a993e0872cc618bd029d5f6649f19c50c50d531532f430c16cb706d2342dc3d4aba864f8ab93b2a48f1590772dcb930409f634b9059abeb0a7e05c966af94318a1ea292428ac8ee1725e96e28657d5308917a524c35d4cd0cca761162ca534be9811e4930ad8f25b80eecc94e66855cb9093254548478b9153172499166184ec1ec594c093e5bcbeaa62de618c093b5cc8b2fc19a2fd8d0b098ab2a7e7085e8c50f21862ce50c9f3041769f8c52a62a6ba8e60a70c12f4618bf199314baaa6be829d535bc22c9a82c535286618b70cc8b11e4bb04f98b4d4a1982176304a951417a619590c35dc30d534dcdd)))
(j 188
(j 97
(j 135
(e 0x11a3343643347904998a45839cc51c2079664cd1b22ea5e8ce1b238473c45853b66d58588468ad3859918f302bab0a19a364738569265a8438ad11629cc154c5345bd490d9070b3233460afaaf8ca96f3162fabbaae1160f26d8cc88b0ccafa5a9c21166c83851108d36ccd0c299a60aa60b51823648d0693356123c54cba8a991613507909354c24c8b6cc126a9a5e46b1a02d5ab4d47d5f41c24595a1165e8126c691a584c12e42342a64d41164d4932d4e116e36cad0ad3041426d8c11522dccd18d19ab0a8a1990c55d55329228a302a9ae62cabb8baa9a5bcb08c59652fa53436db355d37)
(j 136
(q 0xcd85dc5dd9b56c11ead95a33e6154d0fa2de5e9722865358b1490b533e2e5432de1c23345c8bd55d7d0971ce17b1de3369a98226a5e8cd56c50d631692b658d4915b534ff07099a2eaa698e3362deb98e708b2fc4b8608c697d17317333a5f48b664b19c21c231c5f9de2f433a2b4e14d4b518f08b39c39d7d18f5cc4b87097e3384bcab97773cb196f1dd17373cef0b99ded98b19752dec48cdb2e2e65f53561553)
(e 0x2a4468b514a36a1162bcc684dcaf19454d852341169a83c9532a4de8b088b5f40a9675536647d3840f211a349b60d231d352b41532de2a69791657c8d05491a15257c578faa69b215f2b42769a84d439ca95f47d54c55cc68724ccafa5d5531b430a4d44d4348f22b6ccb1a2bc8d0a911608b57cbaa6a11e57a9a628368508f21a40ee3c96e5d41520d2468f26d857c390a215218a458d228a54c9b8f25299a2a61813148b0a115215b27caf8bf22cb918e2bcbd0c509b9532a59d0af95ad68314d91b60a936c499725e89b9532be14a4789b96e6685dc529521c22a6628da0a157ccd1772f44bd615f563)))
(j 69
(j 102
(e 0x7793e4bc798b10871ab27ce10af9e628a9d82be4f9c231e13eafb6613e5bc7b54c54c31c7f19b2beb795b4bca504f8bf0bf13eafaa617b2beb79ab097166cb8ca91356d2f05f8b29d8b788f19625e32c7f14615f1fcc715f27cf32041375255f2b6292b785156563c57d7d15f53429abd9672de524af89bab69789798f0b957d3b2dc1729d85f856c9f63ca1aa65bc17ea995b2de5ed2f0b705fb5605e8b115a2948117e23dab1fd5304d8c0aaea999f29c13ed585e94e0fe5b9722a629cb198e1635f45b9950bd6356f09f2de54d5b57d110c695b63c2faa9ade2a6b396316529abd9430be98d5bc31a58829c7087f35ec68d7afa535530a70811fd656ac2fd5b57cff)
(j 99
(k 6 0x1570ba8c15cc9f1e6af8b795f2dc7f85156f2be56d2f16f12f07d17ab7a6a18acb89b07d3842faab96357c3fcad54c2a61e6b9ace55c54d9705bb7e65d5f11356d4d)
(j 101
(e 0x4bc63d6156ca68729732c6be89d89dac2ab805cd5b2358d2e5992fa58d5f15b2c63cc5bade1ab09312e17ae7b1e136384d7aae4f856ce126a1fc1fd672fc0c796725cc51674d41c24d5671fdab1951956dd5b07f36e25c3665f5ab5a5974bc06f3158f22206acbd1bc4098abe829458b2a2f53505697e4bce15bc17a665313022deb1abea98b3856aca3cc63d4d1670ad15b66d8f4ec32e2d5674bc2d29782fd8f25e9a8469c2a98b18708ef55c385675f42a67992f5bd451632be18d234568c79361ab59cb7a6a39e6bc634d7adeafaa619f57cbda9a0cfabe59c9318f64cb796356cff)
(e 0x9babe25e57c87823d8f135102af94e15a5f85f88794ebeaa62a6ad86153715230a4d46057554d4d07d5844d45c94516f31e0b28884f92f2be39c811fe4682854d1fe3697d0528936345f439d351f46149a854c54d814d4bea2aa684985f8ab95ebe8bea9a28c6d314102b794518a3fc31e31a88887a6a5f85494e2cd5316e152214b92b4e10b293b2be468ad95a2be2f6b386ad8f2bea9957534e501b48114ea98295532b69b97a15a5f4c10978ab85493b56c614294c51821fe5faa6c68584b51cab285f8b757c28c58cbf03fce12fd536b48d0afab625ec582055f27610297ac216e4bd6f0b1abe3cc58cafa5e9b821e5398a0feaf88797210f29c9b12f0de0de3f96627c6248897ea98a99fe5e8c58bda8a13e2941e6578b72342ccdaabe0d3b5acd8a9a6e5cc5d55f1f4b90850da1fe5148d2fc54cc5534d9))))
(j 76
(j 166
(k 6 0x6d8c70af99609b0fecf9572f65694a19631d810cb5140f4b9394578b9857c7f94515e6585997ed58af81e9722cc5b9ca0ff194368af1532943e98e7082dd370ff394a29b21534d41ce3e98d2a4c5)
(e 0x7d14517e29431c7d6642fc2a47d58c31caf0c714a6081a4ff1b61c2658a528a0fe4eca283faa657c57cc70cb2ec5b8fa0ca609ca0a90a954c54d351e422a73ac662afa12f2a6548a28db664664b0b0a1534445b9ca3fc11e608e54d42e436c7f8a9a621b65c86da8a6085c8368af2fce10c29826c83c8c10c14d4c56348d0c515b36c1021766db323846704098ab187095e1722a62a6b999672826c7f8b7394c72b42a6408a913b2be30aa99962be4bc4bd371fe54cd69b20b74dcc59535941fec48ef34a2ae54ce70cb57ca1afa1614ec6cc778c28fea995f05c87f45454afa15b2e49baca6d81fca72de32c2dcafa6e16630a2be1deb7902658658fea981fc77aa65c8ff16f1720d22e46f0a51723f8ff36ce50db052abe3fc5b9ca63821c4faa632c0fe5293131c5f454c5514a7f98229655cb0863897a6e5f5652bcbd))
(j 83
(j 96
(k 6 0xfecb8caa993709326a594af98e18a0fe4d45489b18a65afa1265681721cc4793e2a6a1a223fc3fc0e6af93e528445432dccd)
(j 114
(e 0xbd0613844686688d1025081964091a142668b20812343fc2155f2f4d91620b7162668444cd23436cad09331c790a996f32c6c8e68a9b0a02c9131545290218463b3a5e86ca9a0812f457ca1185294588da08f36c7f8468469b621d5f16e19f57d3b334530d919d1025e83855332c2ae4995f31c3fc5b99a1e8589652c206db3e2f46ca862864182c4cd17a234b357c66c0a56256f2fc738778df8875bd7316f65c39c39d9b5fc385370bd05eafa2ea66b56afaa62be15f31265dab54cbf85cd5f67c57d7b5347f0659ce36d45)
(j 186
(q 0xa9a9a2a62b4e731418eaf857c81142314548c754cbd056aca040b5264c31ca10b7a265497aa985eabe534db14b29a50cb788797f06b58b2f589286a9843cbd0bd29a36abe6c863d6530616e27c3fd832e650c3fc6397aaf850c50cafba26d8b10c51625291154ccd)
(e 0x23470854ce11535bcaf99615723423c4d45cb1aa9843d5326e10236a9a043d5339c6d8da0b12a47d5f41cea995a62850c529612be9d89d8bea92514b715f31e2cc57ca554c55c2c25997357c57d3728a13e2be4787f2de0b323ce11dea99b62be524ff3340b936c36ccd0cd6748d031c9f1b63cd5f0cb276b085686d99ab28fe16211a334e15140cb3848d13b0479c2c698a22206d8ff50c2eea1a22af95707f15f4447faa6c68deaca2ca2dc7f854d4b44454c54c67d8d2ca88abece99a0fe13e384384ff0e11526d857d432dc5299a1ce0cb204668658e71fcce83f8faa995715f594c55f41fc1fcc52b438454c5f565335451e59905a54d0e7102b2847a7662817ea29614ece11651e61e6a68a2a766c8c70d93fcaf))))
(j 102
(e 0x3cc614889452fa4f85985d90e5285bc7316f2b647943149514b70813fc1422042ec8d27c1664389f38413e6396211a50cff05711a0e44094a31e6142044f84f94a4459d15f18e09f2cc63a222867fb1a13b6144449db1a2b6a296e0f5634a18b70a116670b5a08105b9c24f88d1fe2ee31d11675650ef18a50c13e599c22945141dd432dd7d1e5990a1aa614a2c456cb74bc5ed1108893e1e650cb71112f452abeba831c439c22fa204bd0bd28625e4d88d0ff385110ff17b4bc9d95f0a95f4a5026d5f14c898a32dd63)
(e 0x4f85f85fb3258ce104998e728cb0af2c61ce2dce5173292708fa18e608588588da0599c29a8708979ce368f21ce52ca195e1021ce3692f58c6098abe8529452c62bc06b3065bd9d0e556ca297e708a29821021023bd5319915e3058d0b33fc3949a8b1514cb0f51c21c22e58d3148d0729262dc1022b6438a99ce1ece113e2dcbf1890a99ce408579c26285b98e1ce6095a0a98fa3120b7594af4dcd9062537364beac61fe1426397d394142639023042be4d5752c25f43947789354c638294813fc31cb7840aa629657c469feb184d81dc933fcc132cbd))))))
(j 97
(j 135
(j 216
(e 0x1655f42faabad228a5f56716525eb786c863dbf2de708594b9b7e5bcc554c3747085399a17d4d44d4ef514374951532a41b6254a698a2d42dca48db33453455ccd3848f13d062952a68b4b0a152be97231631e57d8111e2d25cd450e711e2a649afa11e24d610932e416e6e9611452a65c88f5bc8b6ac2ce33aabafa57c5dc5dd9d594334c7ac21c23352f0cd514314b394313d5845f5531532c2a484dc70b5263d650b3afa5944d5615147906e92a12aa984aac24bc584b3a8a45b3213e2fa3842dcd923c29a55cb985daeeb29614dcaf)
(e 0x2ca55c4d4beade2ae302b7aa62e665c54d6f19f57d990af9732e4478af97d2cab7823cc2adea9b561652ee9b9690c558455c5a4ab9615dc8f2bc23c9b8594ab89aade26a38462aa6de9162fa2d25dd5318f26ac286d95f15f2fa534e109f0bb36ccd23c614615691692a6be8beac25cb562e60f554d6f1970d4a6e7097b286b2811e43afa10eb2abe286b0b323c8c58b29422d22a6b295f2fa19ab091e2c25bd4507788f16eb29612a69b8b49612fa2b4b93042caa296118350c4dd4d05bcdb3bc3025dcc562462cbb9830c55bd35286a98a9abeba8668b325e584356b99775144dcab969070b7ea9854cab849abedfb3225e6646c8508a19b2a9ade18157cb99611652e65a439d7d54ca283591e2be55ca99455bdab22c584bb9451594dcaf05c97a26a18a5e9222d41532b2509de31460c57d5331ea199a19a097314565432f4d95d595))
(j 136
(e 0xcbab22dea18acab635616a2fd6f5dc66d571430e15bc77ac617ec582b2ba97d5bc5bd6915b594a494d14d3ca2ee3e8acafa23cc5ac60e75dcb7a867f819955d8517aac94d14d106152738972e6b18535c156c594bea865c89a85cd351731735bce16ac3d45cce16642a4c118f26a5bd751971c2b1838479173304b19de2de39d4354c5dc2c6b795370c55c33a41adecd85b92e33a306988b1adeb998e17d2d2a183fd43594364664cd1432f55902bd9b564b99752fa5a4254a1acab78c58c5afa2ee638b9adeab8508ceaea1c2479990a10fa5cab6ca8312a4ade2ae2a6b7ad22de5cd650b7afa336b38cd8c79c2b287f8a6afa0e7385535a454d731432e655c31eab9810e15a4b9aa614359423d5713131ea9ade45b56095292b28374ff5343855716f2ae6395e0b996f384335575f450cca8a1aee33ab9acacc8b29911435f45344b8bba927f8a494d31c38477aa62fab78b297d18e5bd7358db1)
(j 216
(q 0x2e6a983bd735940988da50afa4eca4897926af8cd8346a28bea86c78beaaeb294d0379355bd530b7aa61ceabad21572ded5ac215365d7316f0b90b765c5348f26a11ebe8be9ce26a2fab794d605ab57c2e430239d5f18163d532e655c9322c5dcb4855d7731c5cca1863aaeb2863ac21660b7594be9351956f0708b72c25256f18f55c55d4d4dc2aebe96f0e15944dd6123caf)
(j 202
(e 0x56c5f470d8f26eb78b7ae625e2be0bf5a4af8708cd21c6554c1525f8ef1534bc9aa8a18563cd6865a6ab7854cab862ab6c78adabe06f2f45997d26ab797230a2fac795f2921ce9a91ed582a45248b2b411612e628a12e44bcad8c75bc54d372f42a418b4d55318a2a4a197abe84dcbd1532a454d49335750be97354c19ac799f564334c28ad59431c978e712f24d5f18d1730a14dcaf99a1162c26291a4f55b063ca156d6f6642cc1523648d15aa28b798e4dcaf08d0971524bc5f99a1525682be668afafa32aa61b62be668b7afa1c23352f0931b6a9a6e1590b26693d0af99acc85b8669dea48ad0455f48f0a517d1f45648d06f25e3bcaf94317e5e8ad2e563)
(e 0x15f1722c22c29a8af9b62d2d08afafa2fa2e4af8be84b99a47b1e228b498b2fa5cc67d5f53425e54d3716526eaf8b08afaca5f4acb4acc897897af657cab8a99592ca66457d375bc56c4ecc5abe55cb78b79692c228a5bd5b16955c17e23d8b262afb1e28a5ccbe98b535ab22c55c63c525372ae50d6518b5644dd4d0c5286b08a195726e2fa5656f23c5bcab98e578ce8dd0b7a6e6689b95a33a17a564c508f2e657c3bc5388f4dccd11426e1ab60553314da89bb162b54d047b1e11e11e57d8f3346e81a58f2f43165eb4a2be54d371372b6568d48ad2b2a6b9a2ca54c25d431375345dc9bab657c7d5d42ecbf8675733bc5f96f25e12f24c779972de17eafaa60b7364534e116f57c2dcad0e10e15bd7d05d96f5f45694d31425c5f8ef0b557ccd23c5fc56d2f0af2debb8498ef54cafa6e12a11a08b3841bc5f9b24a83e952a6854d5715f16e6ca7a0ee56856cb78de2fcbd2e563)))))
(j 202
(j 90
(j 102
(q 0x5b83cc810b123d5f15f4ec56ca293e0bf21c57c9f54c7f85156f2a6584afa5e0d59835f55f15f5bc5f55712f58457c4dc7f98f25e31eabb66b281c2b9aa636ab2a8a1de3842e64f8b2abe2ddc118aadb3225e514b084bcc196e3cc7fab650c2dd5f0ef14a2f458aa60ff56c3cd5f4457515b0a290e2953b09796f14357c8b2dc32e43aa63fd630ad863b065b8a49691b35852f1fe1623cc9781cca196e2c4798bd5944bc5855b27d5f1614ed3f)
(e 0x1442f4af0af2dc4dc389622ca54d752c62a6584c682a64c9ce2a6409352b455c2be40825ed59992c640aa673afa6285287d15a728b096311a16f44463c8d08d56d65059a7aaf87f93554c54c7389f0b94447f88996e4d4ad13515e58c2358d31455ca9854c40b56664c515358d7d0bb84992f58c2b6978b2abe9fa7a126a998d31ce10b29530b09692558d0a9b3aa291a1572b657ca99636cc2ca50cb944450cff16328a584b74f43cc978ad9fe15f204a1aa6102b097a6c8116a98a98a9acace9612b61caa291a0c72dca28ff2b41ce3e83e8813157d1630baa5e31d6f163175205530b35840ce509633fcbd07faca2c6978b1aa619d58d5f0816645bcaf4f4cb))
(j 159
(q 0x6cd975d55f0ff18d19aaf97560c332b28afa92b9867440abeb7831c2862ccff3355f1655bd690e717357d5715f27a2f4594cd15f315610c182dc41b06cd88999b2fc9b8cd36c2f4669fe143634c193d33aaf8ce870a7a2f4e75645647f8ceac23153b)
(j 114
(q 0x63826cdb1962dcaf8af98e988548c723c2ed4305f55328a6584998e3e86256f2ca58465c4d56f1dea982a49a8ef675570a98fe06daa64083e98eceabe1fe39c674db50cbd01659d2fc364bd14532c8d0b2a861fe36d590b330616e3fd4357c162a1a7610e3fc21ce11b61c25294354ccd)
(e 0x8d1773645bcff2761612fa6294313d364584a197a18a5485e8c52cce70ab9e64ec1b66693d0b0aee14327c798669b6af8fe2541c2b986697355c4ed7f2eea2b32338548244c52b42a45bc39d5f2860b79528a8ce90aa99b618f2bea996f32c2a65498e31221eaf84b90f1fea18b29532b2b79b25e8b28cbade50c3323fcd6a862a55f143043d8f6ac36d6f3bc524a517d1fe2942a458b3aafaa666aea0b09370b29ab2eace98d0b9952be8afb2ea99ce628408ff09b9ce17e1028796f54cc52f454c2b411a2b4e755cbf0ff5bc32d5f08d1612a64898a708594b9843cbd54d8f18f14539c17ac7aa62c29daae1653cca9ade09563462cba8524a550c5997a4f55f3643ccaf87faa663811ea1abe1435bc54d5f21c1432a6d5abe9d8b79372dc57cff3348b))))
(j 102
(e 0x50d3b2be5d85d90e1fe1735149f0f653857d490f356c515432dc18b1fece95b57c2beb795b4bc5953b0ff2be10e5f857ca72b64faa64589d8b2a5e2caaf8a49435f43d4af93717d30243aa60a194a2ca50d111fe1c12ee88abece81e6af9431fe3856563431414ed9aa627ca185282990e4bd5f5f410eb296114910e50d5f15b4dcb71e5990c1ab6089943204b75942dd5f04f9de2042f4b154c594ad8ceabe2eea9a22ba8af857c5196e2fd3b0b74bc5bd5315321c52cad9433fd6318318f16e2867f8a19e6b28445752d22222c65b8ff5955f1654ed3f)
(e 0x157595371992d2604ba98d54cb08a595333a4bd7d04d58d1995f49f94e2c656c9f96e31a286be95e16f5942bd6112f4fc4ed572be0871feb798f54c22c4ec3148b2b422d3d56c5bd632fce10ad91e5f4509ca2f43fc25e57c9aade102b28a495f5f42f5611f43fd3107f9161263bc439ca3021fe5e94217a988408ef3d5531312e422cb084bd532045c98a1022c4988a1514cb08f05c9162627f9962625e857c73394c105dc39470b161c2b18f5594295610af0d493b1fed5aca2c26089da7e0ff38569634594cea8a4688882b69b96f28a60cb712657c22cf31632867f87f93eb28b296f16f5245956316557cb0a5e2be62458ce11b339457cc1286a9a7a1e624c58c595772b65b95f1753fcb0853aa650c14aa184a8fa4097a6c8c18ff1773cc18a2ea779265bcb18b19fe27d530b2aa652c52ca9b065844f5630b75bcada5e03853d445652ea332394ba870ac6be98d57cc7)))))))))
(j 135
(j 112
(j 87
(j 101
(q 0x314ae8ae86198a56452caca624e8564ab59c60c604c50c561c565675842f2be8beaba4ccb9057533306be899ace2ceb098e05199365cc1a7659c5fcb98c195d05593a99aceac8bba922ee4cca0a960cd18a55aca2ba14e4eaae0cd2babc86293a2b2b3ac2cc8b989785cd652ae9daf259c1932853b040946978fe2ba504cf1971166185089dae630ca70a093559c57419d4d5672ac14255ab22dd774cd45)
(j 97
(j 176
(k 6 0xb99872f2358ab91e1a33025dd573142744ec6b11ec596716731e12a538c797d61d4314314329c469595ec314cf1412b219963cc3a86c18a085388f55c5056718318f62d4308b0ef2744a8ca14e254274dd515ab)
(e 0x1430cab1613acc8caa6e515731970c6b3233a19d28ca1515335dc1995cc675774cd7d0bf89989997911ea4aeebe85357351423c98ab217d61d4318112a286cb88f62d690c509db2e2764ab1604aa76c5b0e06b25462cc50954cd77028c62d33284254c55dc61c60cc3b16a1862afa558c585dca165cc70508951331ac67850b2ebb89d99750d451ad17765c5cd594dc4d4c18c1aee47aba156185292306c085dd4d65caeaf628caca6e2fa1832b2318ac8f25ed375cc32e55a861375dc8f59463c1bc9a95929c66c1f2d9aca63cac9732ee33d4508f14309d5e465c8f24c31e4a8a929c67afa31e5653755c5642f632ebba9a55cac856a662b2ae86388f61d7d0b2a8655c2b42555d11e09527456a82acb3209aa661f2beab223c11ecb9831834cd5d62c5a45f41ac634bc97d23d356ac13a1ab604be9ba12256a6a9982fc234a115a9995d56463c479260dd22ccf51567))
(e 0x638a595733c59c5752309304096a73a861262058317d29a575331232fc4fc65c33a2695909aaba2d2ac93a17e3157d19719d56431569535331411594cc5655d159535835dc498534b0b06978b3a46638a685ed432465dc316b3b06ae8a095d1612942845288b56422d23234cf050ab22d4918cf334ab05a54d60c00d250a664eb2e2944ccc52ad7724615a18e14abb9435044bcc795722c5e46394e2ae2e6cb923306102bbaba678b915d13f13227eae8ac81acac87b2746e85587b535774ccc72dc20419e5398e668979232fc2ac9198f3bca3)))
(j 159
(q 0x13b0e7594b5314ab0ab19a28cb717e15d28c6cc53831653ad2584b29462b64da5e113594524b2a5e0ed594ae9265595f31c5ccc589db062ba5645754d0c198eb2932173574b2b2a1720b9584c59b2142364a689d31c51a822c259cb98c1aba1b331d653b4db)
(j 195
(j 99
(j 78
(q 0xb095344c54cc6b160a354cad95f3d45140aeb2a899b322c4d47798928d531450a35dd4d5cc3d4998ae95b44c26c61a462b65189195f24c1464cd772266584a8479790ab1869a84d8c324c529eaa98a28c5851aee2461269aa26a9829577262a6ae6ce830c4589315631651aa62a624d5f444049a62af98636c57c5ecc348c2f24d8a2986a98ad823d5b14a518918a32ac14a51ade14614655a6611e61aee2a64d45a52f44d49)
(j 51
(q 0x9996f14d5ccc312625e28c619562de6d8508d9a921367a8a4926af832ea4abe918b38c0abe1b5535652c25758317713e1425598b11614e89855855aee2ca8982d93e22d8d1332ca33a5958d05713e53936266142e388b30c2caa291324c36c16ce3bd613e498619de0ae4d84d8a7334a304889a8fa618db09f22c574935cd53)
(e 0x16f0ab12634e2ba5f5bf2de89aa6173113142604931814cd5307a89a942a9ade61876ab614930c5e4a6b02302a9abe0c5b2eaf9612ce31aa98bcade17344d5d0c49bf44d5b48c5bc2deaeaee051adeb29671655cd450f50db0ab22628d775945dcc0a46ad8604db19624c3d4c357c634b29350c6acad980ab4445b29c5a53305393eb9b162f20db73c24db3594508bcb3aa284f86dae628c55aee15d44c222ae9652ac2ac9f1651733165e55d30a1265cd8d30cf50518768cd665650e92ce2cac59796b4ce8669ad61428c76a6a146beb02a9857cf519f5cc54c518bc9862e699aee1835dcd998559435aafa622a6306b98d6ab657c9a8b295b6158153479)))
(j 102
(q 0x5b9b62462fc2447784e84eb1e5084d84889b19c399525384e8488e65b8338284671f418c8d0359422222dca71363c93e15f70cab83483c8670791422193e36c1ac4f8431b47cb5614215360d3b2de0d20d23c8a129c7323cc30b70479222a411a4784f93a348538575233bca130c284db28c0670f2889862763f85191e18f27ca716e11a5f9560ef13e468595311452a430c9f29c17756ca695613a13e29c55146be8be95d5847d14d4cccb)
(j 108
(e 0x4084c82741ccbf2baa993e039a824f9726d82825c9b64986d8274379b65c8b50992fc9b06d0fa11e09524c5849f1ce39818c10cb091e4f8ce468338a70508ce4f8a907311e14e0e650839952c0a6e13e25454972a684f83997e23cb7847972458185244f90a695d1c4574a685d1bc9529c498499111f216f1ccdb23c23c8b063049886478318b391e3797708f5849f274c30db0306ae8de2ba27639a826d89306d89f574b095f137534c327462cb094d22cb70a71162ee4e8ae98d584cb)
(j 90
(e 0x1262dc54c4992304089354ce715b0adaa6739610c286d39d5d0d9aa65f47795b0e7575652acc509a856b1e14923c9d54c274c6abe1352becbaae15ab284dcb711e16e4e88b16f48d5d15f3021672cac7a8a0aeb081e49f54c0ed5e5810f23984581e4b72544f93a1572be4e89d96530230277af213e6056723c17d605534dc93047aca17e0f24f8595ab23d5319755c54c32e509834ec2fd775742e46055315d2749b926888498ae8abaee1955755f1495949515d1535bcbb957049abaaf888826c7112a7698f594ef0b395723c5bd6522c5e454d8511159455caf847acac683c8c0aca0795948f165514ed177183126768c1b2eae93e11e1f44e88b2dcf505849d23c5689b2fa11a2ac6348f2fa11e56857c4f2c24e8fa9852eeae9de024d655158d2ba15d23c4dafa2ac6d0930b91cc559521572ce4e85e5570c695ab3965514b08a9afa5748b39cc3)
(e 0x2a613218c23c308e60732fc1da558fe5c819d3b31e604930a117e24c9b0c195b1cc6049327c5e44ed4108f574a336c7383b4a09b65b84a84a94e2345095309511a5c8a69571532eeae8ae9269b82ac9503e8e60baa294e0a329c2f9721464d8f213e0a71f4508e61ac5583992626c9d017c9302344eaa6499422b4e703c8d624c1e4b927c1423e88d098a9a63465135274a708d2fc1f43d4998f239c4cc9326c6704a88e2845f87393b2461532845c9262a628ab3a661deb78be459862ce30aa09572be2264ec60d7757457c4ecafa9233a13abcaae1794ed5d14d59d7d15f29257489ade15667c5f5b3016e3b8ab2154d09318f4ecbb86f1024683b93a08e56af229a988674a6af21bac099519b574a1514cb)))))
(j 204
(j 99
(j 51
(e 0x2f228249b0628204cd35674a49835746cc4097d59414a6584087694a7a8ae8cd0a319ea0942acaee558ac95d17759450449ace282b79b611e16709f5cd592845649309996f2ce5ecf50a15cc5ed65165524172285592ba88aee6185dcacace918b394b2e65bc1dd614bc2467687a92365422c30dc35e4498bc8c360c386bc9595cc30629261b86ae8d984eb065954157c5bc57d792ca2be594b395d0811326cc4eaf213a23cb3ab22be5e4aeb168889b89d2ca31abc888aba508614bc83b57759c14a4db1614ebf9562ca5e4a32de2ee57cb397f2de619ea0c32b244d7f36664caf9261262d45383e86685188b274a130c5dd5d5cd53)
(j 60
(e 0x899361b344c265832ac5184dd59173306b28a9afe14554cac96559caf859ced17957c65d7d604931652b20935cc6699d5e45cc5cd530db5dc5dc186518c5aa6b2a6e28abc85dcc1986306a98565375959d2beae84cd372f2c094204eaee2ce16f2ce4eb8257c27c61b2eacaba09d3b4ae8acaeec68acb0a60454c4795f1594c4b3afa59409b5dc22d8b54c22d5f2babca222a605dced5e4c0aa617261450ab214159c27559514c307b59454c54cb7967050a82c18175335dc2e621abe2a645986ae87685655332e60d5d05ec6b2624a862c2caa656c9b1ecab15318d1771da635975642a64eaf21795fc66c4cd7770430d9719760d5d0a1036942e0aca519ea2c2574ad85dd6707aaee99ab2050ababbaca2b69785cc9d19a5755f0ce8bb98a284af93a0b75747d504cb)
(e 0x1866e8575a50a53d43d4dd24418648abe0499dad2854d5d5e4574f517d1f4b512f1a548c6ed530cb186af85a8990cb2c4574a15e431a5bd5325e7a8da0775dc9794113e0ee4988b0f62ba5042655925e57c7d123093146268a50931a754d131972a661ae619728a08b30d590ca95d54c30d5925e89ae6508af8afaf22bebb8afade56c514caac2246aea922b65043b405d30c4fa669a8a0b06ae84d44d0b7a6a898b396f23c52aa6089956bb89f08f17f5dc5c9861562e5535642f661abe7a8bb95f065c478c35dd5d52462c5dd7908f5f5531c309b11eae8988bb8c328447b2e295594449d)))
(j 84
(j 69
(k 6 0x2fa0933566156754c2264e85f57915d570568ed12a49abe11354caf8c0afab785cd972ce57c65c89adeae98637430c2223e972204181316b3aa656cae9566784bc9193b56c5cd4513b17d5e55717913aaf89d95f574cb)
(j 51
(q 0x24c514a097d30c2a65097e36c28aa09960bf17d30c186498a7146334284bf1b6bcaa6b98284c3050aa6678db196b78a28675b119d3b57d091aee0c34ed7d02e9951da6186199e1866d87697ea9af2ab8768a9849afa2f239d8d0933b4c319a0e730c4999e14e30ccb57c5cc9193b0c357c54ca0855a464ed13055996c186d8cd23c276514c199613b5dcab1330cf5dcc365c13a0fe3e9963065fcab39d5d)
(e 0x39a15639c6d8cb26628657cb3986be82a66199a0cb67423c5cb1a4686d8a298633ced07398633455ccb5f5790ed15f6354108d19d226514615a913b1465594130c30cb711313630c3b8930c339cce9110e72accf0db186668b38dd19a2f2468a109d9560fe33d772fa3e996ae82e42e55d2826d839d5f1575ecb79672ba2a655d8515d4cc1e454cae96744414e3194224c4bca29ce276a08e6618be95d03eab612326a3eaba0faafaf222630c3987f59c514afa621261025b8a08fe29ca132c9d)))
(j 90
(j 97
(j 69
(q 0x8f17216454cbe96524665c58459cb9aa65958f0731812fa5c89d55c2745cabe498b29492ba2aeb38c088f54d110bc94927465c5bc65d732555d0a493a9794504d4c7b02a28a293a2de4795a5085e4be95d274275610a103697d54cad5142b4ab19723ce7)
(e 0x1532c2574ef0da1da4f85ca8a08f2ae778ae972888c792a13e02189523ced31ab298504f9daa2827df518318a18a5589b08f2546d30aae9ea0fa57423c6d39c5744dca28da28a669421421ea142a483c8a111e369de30a079574f52924a85f55706d5744aa221221e41e45e4ae9851842dc413d49f07309f11ea98c19490795cd6117f17365cafaba0e611e4f89d98f28d5704a87323c0e64793eb39260f91535f42b54525e278a295d1b4e72742c2368c7aca276ae8c79571335fcb996f54c39c368369ea2855f023d7939c6347695d3d4514a116426e2924e9261263781e49d2ba9a8c09673b42e6499572ca2ca768b2abe574f50beace12665d571732ee54d5d1792fa2faae8f28893e093594b08b28caaaebe9453e467))
(q 0xc7aa6be853aba13527c2c24eb1a2cabe836aba31e5ecb38c7aa64595613e22c9b15d0811420a19ea4a82055d2847928c3d4409161ea08b5e4a0ace08d39ca4ac218aad8ca9792ee2f2898204f562d651672a633ea188b57416531a7ab1e2f2574e711324c22c771e4ab33c1dccd050ca583d55d54c54d6f0c09262ba91828d7754d5b2ca5598a77826c33ca319cbf))
(q 0x13e28c5dc6595609f2445685649f08726eae97928408f36ca113e4e836c4dc9f1375642992f0db2b2a29420a12b24f93b2ac790a29420793bc9d0bf13e46996618444508a50509863c93e0ac9863c8a33bc13e3c99613e3bc3b8cb274a703c9562fc0c51e4ab0be98a529b62ba234c307d274ed))))
(j 213
(j 78
(e 0x5182e64597d314e716f30a634635772fa0cd97d23d6f1732a649aae1ea4d4a48ce9495f55f07cb6235a5f5791576142854559c61439c3158567467495292b084388f0a9b0a179285493bc4449f334634b094d08891e11e3792a1ce2dc8b024c3789510c8f27cd909b29253424d570a707926d5f08759c28a5684cc8715f0a11e4a71ce3d8bb9572a6126af936338c28514e71423d9165498604f9525c8ed0d92dc2dc24ca914661828c218bb95f5bcc3334db17d17d30c55d1307f2de5057701cee0a9a102979355e45e4b794259d45177584cb)
(e 0x5045e4be94136c36cb7026d4d514be9961ce33cb5038afa2fa604ab97208d6746345948f3b423c76afa071594be92aa985cac21721ea76a8a2fa29abc9690bea9a3398504991a25476b1a0ce614c68ca1da0951954d514a91226182ca5144f9420db2848891e6186199666850c11e778950ce27d5317d1da24d572c20fa549860ed2e4db0b533c5f4cb28c0a9a266296a2fc44ccb03595a22276873afa28a548615570a6ace14533d572a42a42fa5a98559c2a56f11ea9819ec694d2a4beabe584b930c136678cb0950fa618ab96f0de27c8f28c0ab95330d8d23454d4d3648b))
(j 222
(j 78
(j 99
(e 0x2ad7f19d60cbcabaa98a99972feb481d7674ab13e3163d844d8b2925e4c34ccc189999d0f55e55317d183266a9ad233a222998ceb0aacaee19d54c6585057725e7a94956c28c524ab25e2b25dd231b62bac58bb8b144c33aac94930c524898c2aeea9ade196574c28c30a99162f25a4282a995d614ab0c324cf559c56c2ee5196e0fa4c4c18ae942172b398631632e32d771790a3574ac8933b45dd3314e2b214d2b22eeaeb8265ca30bbaba999863c84cd8307d142a682baa62a658812a99b064f84f8db08330d772b62f230d2f44c2e45393329573)
(e 0x12676823d57222ae84dd5d2d20d6bb839c5755c4bc24cbeaae1265cd5322c60c0e673926b38538ab8f21de2dc8b5bcc30ab9775e4ae9672621732f24584998614253a8a15622c4bca70a730ca0ade6582fa7c81a5692aea485dc69574524a10a12a4c315d1860c52ce186bcb2e292998a4b66be85494e658444b78c196f1a45bc47942619b666855cbf873ae6316b38c1aee2ce25406f31ab992a53812a5c91e4f8862ee575330538de23d6f0b3b161264cd532de459860c191e618b7a822b65bcb736c634ac97732cd9))
(q 0x316ae95929a5c812a509862e42e4cf54c33c15d2f2918c5aa6679721566048997e2ba15d32ab9a8a17948c575135bccb05c8c6a8a28a67ace32e5cd5d18d17228abeaae31e31a19ebcaae31ab3aa61da16e33d791111423024a8ad21c54c979353d56f30ca906785e59748c09533ca99422e4c359cad8ac9730c309a9ea5e4a154c3025e55348d6f0a6ad22a65cd650619dab7876ace1da5bd5b4bcc7))
(j 99
(e 0x142c68af899aee2a6adaba15f1335dccb15b48ca985b8cb2a656d130a730c5fcaf91324c2a62660eaa9aeeae95b2ce2a6af942ce8ae8bd986186e1860d592eecb8ca94a0a53b4619b618632aac8c1aba4bcad845aa689ae60c2ab2618c18ae9594cc28a9a9591595a423d6730c5155b5dc9785658d1932e6bc8bb8bf9772ad5d0b3ab2b4aa617b30c4985ecd097930d5d57cf517709506756730d5d5646344cd772f2a9a220bba9aae9612b62e6af8bc97754d49)
(e 0x1792ce9a89d92628257455c6f14132c5746593e6d82d254d732ae57c6594e27c18b5cca760c7387392616751417460c6757431e59d8d2baa9a66137534af82bec58ceaeaf617913354ce70de27c8b30c5746595f13730cb70b70e72c255854ca285cd532be9aaf213e0fa2842acc51b467424da925445aba15d126a98aeaaec2822c4ab3ab09865a85b84798515329a2c254d8d3e423c6d0a70e6548ac86925e4581cc38865185284a718507360cbb91e4a98605089f11e5c8c2839b065ba8209f09f1bcb916126e62cb757408f24c7330cdb19d2ba634cb36432c13b574a293332cb70731851967783c83b48894e339521b27c9861360d610cc336ccd))))))))
(j 115
(j 162
(e 0x1720b92a44db2e50c55c50455d352ba5485a8c350c2a4916644d461aea15230c8b0595433b44d5411431f26184d57322c30c9a8ad136ba976172574528b515a172574a91932ac63d432bc5e42a655845af29a83b4b92a4c10f913511a3c8468b52e42625a9322844d4a50b92b45f4b113a0bcab626ab39691a1574f52a44ec778c7a6630e15a0b92b53311a2745aace366674bf8d9a9631eb98b0aeebca6a609960a51671672ecc33b459c598b98c33bc19c5e47913a15a9a9525c85c82cced2f25b8779861772ce5ccba9721532ced58bb9792ecc34d4c136c2845787493a2b6548c104eccb2a432cc1076ae6574999761772a49b186cb85cca119e1965484cc11a99b3ab98c3ac232e5fcbbaba5d85d4a13045cc1770c25297617660a66196ae8568a10911422746084595a5d98617613a0e645986574af59d350c797d2d25945745757d186b3976176ba818626d8f2ec2ce5dafa54d8750cdd)
(j 169
(j 172
(k 4 0x1774d4999430c309d26cd9)
(j 137
(e 0x18d0c7ad22b6cc8b4b1a61d8530218d61cca8c6a8230456c2758d1025aaea14e156204b559422c2741a4c29522f59d0bd141274274a0926c6af2346356ca9872f2be827cc797d15d2ccc50c31b60ce1b6bc98f26c61cb33640d963cb99672b66286c89330c8b17d2f2608bc86095d19c06736c9b156182538b361c14ec78d5ae631eb38c7ab62948b2a5890a72ba33c608284c396714e60b5618233c634458c130e35629c22cc1274ba8c3aba62af218131a574c50b90ceaea604605791792e66057d315ab2d535)
(e 0x1662ea30a5998d18d21c6047308724c21c8b1775741e40da19c932ee574b326cc506349a956438998ab062956bcaee60830ec2975177634ae98a0713148b04c8ed3143b4c691630a4db02304c302ac87045a9a356c2845b1a6182cc9d16922d9515f2ba5a49b04396660c4ccc32b626d77314a90ad8de9995fcc3983052b065986acc396a0b92ac52982274a71ab156458558a726c13a3981165aaae16a22d5f09a96ac3b562fac19866284c8769721796ac60820dab326ad8628b960c599523061cc5984b9824e811e6089713ad59866d8a6852b662ba274136c397a2ba5c8c118330cdb3653b)))
(j 176
(e 0x1753b4b913a09d30cc29b20c3664c115e19607695d2fa628ae9ba5e4bb0b932d730db1732ba629662e62ccae9b21662e6172599da6085f46357b17d57cb9976a18332469691822e4d58574c5274bc8b35ec32ab28665796346ad7d57c39e2ec9d332b98bcafe619834ec30c4d4c697d1ba9db0209d196315990c52bc2bcb335618ac18c109a9daac86286082dc9d2ecdb0c55ec778b330d770d2822c9d30e2e55b2dc2dcc10b505649b30c116ad96e6c85997209d5e4c15ed13)
(j 190
(e 0x3060b93057752c17232cb51821b616a5c8c15e41825c986196c3abe17930eb38af972a6830d435942be61c2e55d08b55cc506659757450d870c530e172cb9ab57c14e6194355ca914315d0db0d590e25c528ae902629723c88b0c394357c30e618cca86ab8b483498630aca830d872e55d274bb0ae9831a950cb996514355cc52bc30c186afa8660a7618a2ce5a862aba14b1ab2d4ae857aae6291e16a26a2d55d2e42ba5ccc50c359c5a862aae4e8598cb1162d4ab9828986785684d9ba2f45c97626626623cc330559)
(e 0x3046da76c6af2af8a095f5d45d46293b0d598657cc39523654d06293567c2ed770b98b983faf25db0e65c30e4eb064fd3b5742046d8c29b217a5746da7e0692ba598db05e9b26193a0db4d4c15644ec3d460c17662aee9daba060d7757454a82b38b38b3aee4c489a9604ccb532cf51831774cc31ab295d44cc505dc9d18289a76ad85d8ad0ed305591ad0991772ce56cab8469de57cc10b32d454b1a2b29e834220461abeba93b056d7726a4ed7904eab6a0b1a6282b6a0861aee1a15cc6842d4ed5e432c5b8b9902c2a7604e8a9685792ae5fc4ed734d44ecbba266295957430c504ad8c097713d30d5f2ae5a9590af96aae8315672ae564af1521da6099e1412a43b5572b656415262aba0b39765d4ed15a48830abc8b995b5753b08d5649d13b26a5d44d559304db2e599)))))
(j 119
(j 109
(e 0x9b08f0574a0b323c9ab4ecb90bc9da314c30ed28a28a61b0207930d311734fc17723c5ccb93b428c275730c597a2e4c356413a618b94c41da08f282768992e4930c509f15f23c9d30c30c3b427cc32745753f5cd3b2ec274be9592620a110623c585795bc17755caf96123cbb30c214ab847847a222f4c30acaae5c8bb8a2823c9b634beaa60ab54d650bb5cc1acc34eced3042ec1fc28c2baee2a6674274a356c28cbb1652a6b791e13e2dc5d8d60bd172a98a30a32a64ec8f5e428c55c9f3146ac61c27447b565082344e8c515f2b46908f2245ccab95f284bb050aa62c2ac857ca11492ae478cb5dd6f30ccd)
(j 102
(j 97
(e 0x24608f5bc0a15d56f0bb1469bb1eb28c681767a95723c1da2dc9d63458ade0c12f57d2c21ea2745098eaf855c9d182292c38a10bc9da18214e2d2998c2b563cb1635aca814ebab163167691e7a8654629ea2858154c14957cab8218a30c29816ac6905d5ab48ca154c578d608d2caa682f57d1823b55f0ed55cbb0d5abe575970c132e30e304baabe31ea98c2a46b7aee2e6356bb97f0b2a8a1971695ec9d5758b1ab13a2f62ed695f417b1ac6ac5794e2ec9d5842be4e8348bb5f411257ac2398182afafa19f57d6117d65cc58448ca88d3b55723c63c3c88f019c6917a539daa9a7608908966423cc118f19d6649d3d45bccb15e614274ba88f16f18154d332f42f411e65c9d15e38b2a2de5ec31a4eb2a1534cd753325085d99717515e47813a539ea32c578f22ae2f4910a9aea17765c691535145cc5d59d31ca157559)
(q 0x14e50c053ac25658f50c2ea398ac8ac8fa2d5431432041cc18d433b55f2664f85ccd98e604e8c157d434ec2d476aee4ccb703f83058b30e30e9894e14ecb863ab60d623ced48c9993632a2dc5a8acaba3b42dc2b25b9da2b648c5796abb83b49f18ea99460831771ccb704ec7d173564b70b928a4faba4cccb))
(k 5 0x5641465cce9056465906c995648d77131196af83b4ad8932b24daa6638c3)))
(j 116
(e 0x548b91f429a57854a8a1b2177286579720ab5dcbb5655d0a99523041725dab2768176baab229656460d432ee57854863cbb95257a8aa08574a0a26514262bd85a9312b291889a5e0ed5eccf2a64d84bc6c83b55960409d565735dcb90a0a6630607b0bd2ad772f699ab25782d52f0aeb062ca65d414fc60c9794130ead89198319556ca695919b5757b15d2820b9ab24ea663042755b5dd13149057973565334c4b70a685aaa62a6ad9411535746c8ad95d2ca5ea2615d2826792f2bc13a5e9315dcc509b09b4c55f31c172678ae931276bd97e2ca13a2a53b28a2eeac82a53b57c2749f95b18309d5dd5928a30e0bb5dcad9832753b06caa6594674a695d4ec584a531463c9dabea082f4ab9722ca2ca2ca564b73045dca906656523c54ca91762ba5c89d57d3b3b4db)
(j 118
(j 109
(e 0x2ed653022a65957d29a5d4534152a484ea225984d90209b444478b33025ccab972081152235112e629ab298aaf84785698e28c11a568b72ec5dccd0499864d8b386096623c304af93617655c5d5814d4222478b32dcb95645941862a661d8124c3366198b55c5e5494d54504898a11a30c60c55aca608c19732fa56cbc94529a55ca9165153314b98628a9aae19ab2af2d98d69771862f225cc0aa609b12247aca18154c5e45caba32a2eed5afa548cc82cd531535842ccb963418654dab5f4356598b759454d5b33425c5dd7d0c158418a28230c8708f2358d17d1fc5ccbcaba5c976af84886e8ad2745142f45f8c354c30c9d2a41e41e48d15f187574a908f274b9177161302a98c0aae2f2af8af973564c14d53b)
(j 103
(e 0x17b0f2166af8598d98c32a64d8b75d42cc3c8a31115d4c518218e2a6628b90598ab19714a4096a0c70c75ecc315618631cc51e42ac6392210217726a638f251857c9a8f25d818a3c84d8b32056515f1972055d3359905988b5942ec458b52e42e55326ed5859865cbbade294b526e0712d43344d90228648956102286314b51361363c8a19162862dc6289b244b90c50912cc26cc316e6384f86298e204a305c9361e4a1863abe5daea0c726abc85e5532ac2be5dd5b0c5b12a9aea0c514326cbb9562f565304f50ab0cc8f22f4c703c98e5284689516622c63972143153146639360ad31c2ac9b30c11a9a972608638ab0b32dc1765cabe17aa199aac8548b385a83c99ac78c118d2de6ac14640aea305532b2a181f4c714d2ee504a9045952598ad95726c2d4668c12b2a1b2e18e1822043044d8609866395a13e10222cbb16631cb904d2d424c4d8c097330ca94d545)
(e 0x5b8a28b71f4629462be2f44d9451592ba2ba24ca49734d4605670710bd9ea4dabe2dc790b72862b2514a196127462c50d450888c64e93e2f42b2c598e04d5333324f8bd5644d449a8ab3982618bf0b71772a458458457cc75649b89aa8a18b26c2b24e96e18b274baa6a15ab384ea863147909d28a5881a54513a609865d813a5dcb32dc0b29561ed7b0a30f25baee4bc56d232a64d85dcb3177246cb95f2a41225dcb70519ea4f8bb87a9025598a2862dc4484f84f8bb9574dc4e8b295931d7b0274bb2f463abe1762f54326c11e2be3c8c118e7a831d5f1a44454307d15318e10647abe15919d432f4a705585649d96e4eaf60d22f55f04eabe5ec6091a08d27419cab0a72de4cc8f50cb309113e1e4c50970ce21c4447a98e2a6153634ae9ea18ec094529c5e45dd5d17f57ca993609754ca695d314a930c48c558549861572a53b2fccd)))
(j 122
(j 108
(j 101
(k 5 0xa50a548c0b35dc9d2dc6782cc9d12f22cc309313e2dcc7)
(e 0x634a689f15214a4d8634baabe524ae84d88d5642a46249d09d315530a91cc26c628a94dc574ac8ba83393304491a2193a13a458529371cd8b05649d18c18c730c398d1cc5d49d13322ca554c9f0468ae8ce1cc9f08d2543048b0a506729ca92e42cabd86355f12357418565cae93a5d55962c136458951852342ae57c9d2a4b908b0c6a4657c9793a286609595bc9709b0afaa64985d49b294126c2852aae1f2a686154d1b422d5d3141cc5c8a550c5d457c608bbaea4d9435648f0acaa617b5657704daea2f64e838982af84e952639860ae8a1ab2c588f30c5c82a4294c530c49a6e5785982be9f966ae88b09baca5bc5bc5a4a493a31cba8c157c2de304f956462c9b96f18722c57aba6196e09357c594ba89b8b722c2dcaf18218e479862ca5644784796e31d6f09f05d047b0e469865c9761161026145658d27a53422c26caf574b909b08b2dd371430ba9724d84d916a985b8c10619363895f31ccf))
(e 0x276a284998e18e5d85396ec385d4459762bc54c54d351520f6af82a47d1165b98e2de26a2dd4532d5d0bd87d26c2b26383057309d57545063982a9a6a26e15d5ec2b2bd98e4d8645451452a62755905bd5331d5d4d4a10a109b96f5749d2dc31e1ed63cbb96f18e9aab25d4565651371994d45dc60cb797b4d49d04a942264b757463cbb96502ed772de9aab2a2831d3554d8b03e44a9762849d09d1871992b29a8c38e23c85095d5d4c717b17b274a9982af8639871822ba0f22bc63c8b15d274604c15145156f2a615e27454d8718930a38824d45304c74d413e4e9452356715d15d5144eca295f5a45cd6515928aba8b285749d564afb3224633eaf9832cab795350cc3))
(e 0x16e19530a2f64d8bdb1a4e8bb9822eebab1616eb782749b54c19550c9d584c30ac98618654861af62ca09327445aa6628b089d2dd130ac985062b1ab08c6aa6534c34ec16e8989a97d5145348998a13a5345345349d2fa54826c5093a4f42744795a60829a6293a2dcaf9b2618564b70d92b65942c257d8d4eca68a98b0a766198aa09b60812d45384e81cc4785388f2747157c534274db2a416f29a585772b26c96e0fa11e25c1a47936cc52866199a28a6546199e1962ce13aab84e98926aa9827c5b9b22ec57aee03356155cb493a19aa9a76564c30286b093a0f2a9a765382bc9d8db061c57b020e6ba94219d584ba8b3afa5bc9d30d3516f2dc62cbe975024d614d4be95361d4351467415e15ebe94d5141b29b857a6a01acaf1b2ce8a12dc9d0d95ec4d86c850a8aa1ab2619534ccdd)))))))
(j 138
(j 112
(j 153
(j 97
(q 0xbcab6514b484a862ccb92a57863d7331accab212a5dd5709d14358c675450af2aebb85dcaf09518ecc84a93aacafa13e5a422c19ac6af25a5110ab9633bcbf8cbadebe8458334be9165f8ef05a9164f820c738ab26e302c396a33b1e332acaa630e1452ee1e4732a45184a8cd1892a56305c8ab63c8b13a1732c6a285dcacb16558589775f49b95e0af5dcc753417718eceafa54c5f4275795bc29a6b49d31aad863831e274dd2bd7356535)
(e 0x565171175bc2b23d95e24c5589f057857ab22faab8ac96e15e4f94615e18b2bcb9a9a2e61a529ab989e94a57ab255aee2fe1262225597e09d2ad6f54c58c564cd0c0aa627cbf18e2dcef1590ad9672ac2a45585789e9caacafa15917e5597f0ab2a459c6655927d451871592ad6f5dc04eacebe85cc7b09f6cd575dc06acaf27d7d59c4d452aeea28b9945565171b317951424d691455f41352ad6f31e07f3948708707294a5597e30e1e49f5dc13e26d876042fa4f4e509d6655904997eb1aa66585f4528468a12acbf1621565b8b30598a99165f8be9532acb515336426a4089d26e2ce0c559c31577564ab2bce7))
(j 99
(j 195
(e 0x2b664caf9b61170a695b604ab1cc2649f89336c5e4b095b29abbb0629a45c594a68a694e5dcab14d36d7309f19d17d6044d4d99775cc5f5650294a732ec5a220bf62c8b2ac2fc7795f11e4983f86715f24c2189d1812ee62c4794e6daa61771bf2de53aa60991795bd530a7594db16e09f95622d614bd1319b1656cc2be5b94d14d5958314513d57c2bd612ca5352f16528a8b88998b54c594a6897aa657c4994e598c186692213e26ac09131f42841bc509b2478399260de2b62b6ab837ae650847a222b64993a09912a19a478e65783161a46cb2e24c5358157cb996f11154c57d5b22cc3)
(j 188
(e 0x35a26a334a598d58451497ace088942a5aca2ca6755f1732ca2e6142b2b3213a72833a4ea6a18619d5dc9d4456f0b2b7a6342759d64d530af99a33a5dc9d1ca09d4bcaf9775cc2856556c2e6ca8b98d9aa6ce98d3125942755f55c1ca332b98b7a22a99651730cb2e6222b3b32116b28595172bc62c32c559655dc5dd733954b04eaa62a6728898a994abbaae0a516672abebe8ab8548a98db186ab97b3024e8ab95e2260a733cafaf62be2a66daae0db55d773954d)
(e 0xab2e6a99615bc3065099957c18166c9d15e2e6bb8c0abeab84e8af01bd572be23c9d15e26e11154cac95f2756f30c2e6979834fda308116a0e50499caab8b9b32be93f1f42bc594a996617d54cb29590cf55c2a4db0db4fc27e59abe5399a26a56c5bd590bb8db5bd531770a72dea9aae2e62cd5f2745645955b1990af942142ce850ae64e84e88b1f56f09a8a99776149d55c55c6695e61b2a17352cab8564b35bc2faa9865d732ca32d4b05994aaf8b985959354c54d6f2be45b321592e6b78aca9614e5dc28c61adea98c097357c20c5bca312611e61aae4e8b79612b219328c14a51b3630d5715919b62c30651aeea58ac8beaaeb995e14e2742942a69e9321064e996296498a59361612cac083356516f55c5f5532c2bb827495564a339517)))
(j 87
(e 0x5f4b095917d58c2b25081eca1204cd1572fd17061cb989aaf22f2b1b2ea282749907b3068bafa22eb085e5450c9a8a2e6ab95945c5bade2c25bc274598abae68b93b29ccb017952d7314b28ccb2645a95614b2d4584a58498be98ab196673858c4f5610a5a8a55d7d13d2e44f4146668c1a7a166be902b78c594516328d3745c558528b284d8a29668b99a25e45c8d1720cd11aa59432ac29c5cd452aea6af214213502d8f6be83688d594812cc5596a67813abeab217d197564ab04aab2b49635bc62cbc8c78378b72541b4ccac6b282558b2c65cd595145bc3753516f50c58c66cb192a2c6cfab2b08c5a9a29a5145956f0b1a8ab0b0e04aac20a329cc589363c9d0ceb36b78534a904c8a1375350b9b2e1ccc092a0da2a49a93aa28498a28c2afa7385384a926c384997e478cd828d6563d3755cc3)
(j 81
(e 0x1ad06791617e61aa650c50d6106191636cbcab60bc9165f55305f58522d652b2de8ca867855845af2668cd8bc866b1eb9986a9866ab6196b0853855986acb320c32e4534a991e4ec6345e57d1e45e423ccd0bf2e64dcc36f55709a9570b9aa62faab94224cc319a4e84d4beaa60bf1af5dc264ab54d7917756cac86786794d33abcaae2b22a62744784e972aba2e2f245d7b39402caccafa5a99e1166c825e54c8b06929c6651133ccd09d0ab19e7299614e334db5e42cc16566472aee2eea2866936678bb89d28a65a2ea5854c8897d33c5b84e89794313b65ccd0bf96f54c32d775f579066a5e2d42d4bf68c25e5bda30b2a5e5dc65d534dc5dc979a35cc12a6c96f2f232c23cbc9265f83345d0fa32e5488d13aca9860b718a4e8254b51b6314778b713730c2f27297ebe8b98a2a6e33a51477a962faa199a8bac632a36d3f)
(e 0x1b23bc2a66c97d57d970af9de16a12a2d5812fc9318f56c1424e8d92fa2be54ade16f15c514a918f56ccd30c5382be5f4b505a89d65c4d55b23c54986089b0ea99452b65f9ce28a31e2fd5319a5bc3bcb78498b92fce532c2e42a42544f4b52e42c6be94d23c23ccd30ccf01426699e5982f261cdb3345994e1023bc5dc498899662f25f56333cb502acb329c6149d0a72a4cb05152f09f0cd4bd7915945ccb15608f25e598cb39c18558cbe89b0d90a9ac6b38514a999a97823d8b57d790cb2c62c66cade5985bd8b2accf22d4b02fce72ac274c39660fe1665cca70a70cd5959536d3f)))))
(j 119
(j 102
(j 172
(q 0x18f27c27c27caf3cc5b833c2f4db654a713322c2deab8bbb1e2eec085dd4b14b2feb196f32e17a36d8b0b9615650539b627c65ae619e32d5345c31c11e60aae32c182c28892bc20c28ac097e185274665455cc1a4c72be5084789d2f4c3)
(e 0x15f50ca598f16555c146b28539b630d6f25e15f52d7d02e8c7902518c399614631cc30a736d53016e63c2dd7d28d17063d8723cc359431ec597d5346cc5b98f29a16a30d7d4bc0c62ca5b88b97a1952d4cf0b726e61976af845ccf32e32c28cc354c2fa28cabaca14d28cc32a66dac61572e6409630af2ae58d8f1432c62c61e6c396e14633c2bcc316930eb18f363d65058d17117304c38a7594db022c2ed63205654bc2c630c4bb1e29630cdb54c5cc6b5632ae0b158c285532e6408658af2e655c1b64797354c55ca9b2e548102ceb32b2afaa285d8518cf052ca197a55ca319e17a33cbb45d7d0bb0cb0f213e57afa5a87984f97611e2860c6b1976058b2e27ca32bd1720415e5a96e14e0cf14e58cb7a2e5182756315728c539766d8b19370a496161cb985ed654dc23c61c7718b1851dd5717a6d8ab9871572f57d1492dcbb16f1635f4af09d0b72bcc730d77))
(j 162
(q 0x9b17227a22cc32f226a5699e0619425689a9592344e99630256452c5daee61c186bb9535e42b56536c36c39c6593a2d57d0156bb8f32d49995331c63c61cac97d1822ae4589331c2c6be9770ad594a69592ec5bcaf30c15ab184d4ad61c608a936ce9)
(e 0x4cc979962dc2eccf0be98217d2ed1736c3a44dc7d172039aa673a6605955b36c67946608ab8cb1ce3048b15f15f1b611e62afa2ee57c55ccf4dc4bcbeac22e61b69b849abe5c97661839ca69865787283042ed630bb28cdb19617628ce50ab15732caf45c1ce628c74cc16139c2faabae609d55d9f0cf16139d6319f2acbb05eac655c1d2b9982519330b09ce2acb795e0955344e8bd31cc356413354c2de326aba2e30cdb3041f41792e48d3042acb533c52cb784bd4b06d5657d16f55caf830d7d18d32c5e4c1146a9852cdb274c50a98fa2be5653d13a63854d3d18e16e2ac9d39454c5bc998284a731ce5060aa631c31cc31531795f5631726785bd1714e30cdb2f531)))
(j 116
(j 153
(q 0x6e8c51592dc54c1bcd914d2bc2842eea29732de578d95644798618f15623d592ec30ca695926a5f85658f17e08b5649a95e2b24d5450c317e4d55339c2ee2b65ba9a54c16f30c57aee9a8558bb8b72bc4d4c30c096e4d56f564c7)
(j 139
(q 0xaf8274c7524578b28c7986ab8518af4ec12e6d8a317d14d2e4cf0bf19e2ae364a697d1524b86c9461b25a89b86291e57986b185584796f19e5184a98616558cb78e719e2ae57cbd85b8aba6ab7986166a598205ccab0ab2facb99ea59570b0ac6618cb8c35bcaf0cb93528c5b8b30bb95e558ab9362f64d4c331d59)
(j 97
(e 0x9f31c1654ecbb0bb56cb718a06927cb085fd5b31d350a69764b9430bb57c26a4bcbb2a650c31d5f22c18ea684dc639492dc468c7a86b280b72ed655156109f14563c2845b98ead829263a62af85084f8ccabe5dab219e31ca35ec584a189daca5785ed6517350c3646394354c514514af2b628aa4a6a57c2dc608c71b2acade09dabe5d8a915f1ba31e678515532be5349d9b2458cd83988f4d4116b098a2a49b95e26a63828a6ea6a26c5488d3043043158f15e15e9a85f89d93e2bca914d25c15e5942c2c7a6a5354503e93e5c93715f23cbb0be9974d4af98ec3aae17715256862afa1491f44f4a90bb0bb2a4ad0d92359509518a2e6a18a29525782fa5a9160b717e14a2dc49a5e4b9b217e518af97626e694cb9432bc2be6084797628cdb0bf25e28a57952d18608b50a698a50caf06096e6d8978af097534be95215b63c65d5f0c795f3656f22c25ea2897a6e2e447823cb957cbb61d63)
(q 0x9d9452dc1312c6276abafa7398a2ec2766297e1132dcbe8288b72bc5949a95607d4d4af92626226a18a4d47d44c57c9d2c4c715707d3640b929a3e99e14d33ca515a578c10ab98a89827c27cf325e2ca5ba2629a28a4bd352bc2dc9b2be6382e4cf58c55c5da76089afa288c52d579))))
(j 121
(e 0x4584bd4b1314ccc109995754c52c17a2a55729629655d592bc564c15f46556131467461cbd0a91572de628b7972262af94e1350a33145b8628fe2fa5493a35a61ca291a2f4c136c1862d5950b928abc99e2a62c28984ca8a4cc4ec55859d3516ea280e716eb39432ac50c62aee13e4e96f565332bc2b2af9450bd5bc5bca2a6613a31418abba662ee55c55a860b75158709aab2514a1ade579866e833cb79162bc09d27c57ab29997916a668638518c730c5bcb095e0af204b516f0b717731ec58a698e2eaa98baade9984cc2bd572be186b793f2f45bc6199acaab22ae05cb422dd6558427eb298e2b65956f2ee0bcb2e36d6f31ea9817ab7b2aaca260c786f2bc32e4f8b2854af2afaa6ab93f4ec0c7a8667aae286b78b704ccc31ad14a658b35ec638b761c50cc1025565095565431432a4af514d9)
(j 115
(j 162
(q 0x17d13308f6745e42ac0d255af223cad634be85858716a5e46193a9a829444c8b1769a8be95214a558b308b19e61af62dc1025084594e0a553429c294b31f49e829a61af6c695229a149294548812b2bd8af26c30e53563057a9a9996e6c82a46198209b5ec564c316e5d8998a92bc2ec13eb3a6630e167565332bc2ec5088b08b2bcc34d4dd)
(e 0xb558c26a6295916355cbb11e17e1b61975fcafac64baa617d2ecab15708b859a666282f49a85cd7d315332ac2fa55c55d9531a62ac2ac95e1632d445845b0e16a67c19754cbe8b55fc584bea5eb192e1532fa2d4970bf061cbc97ea998a45863cbd047b1e5a8bf0a997d314c129d5714b30e08f2f49baae584af17d0c10c518f17d314c12ad5929a99a262e659ca5858d2f010e0da624cb8bd2bcab4cc6098aac95f5f42966785e46accc95f5f4ab8d58378e6b198a5a8ce98d18515a5f4c50db57cc118f0bb90e558cb4cd534c414d31456426d532be2bcd9097aa64dca90d93040c554c4e92e5f4b558c2b2458c10679162f43144b9b226a608af86791654aa62be9b89a8a92bc2d40da0e64595e0cf58ca931414a54982beaae2ee0bd26aab82f4af5657d1574dc365530af2b217d2bd632ee2a66c8c111a2dc8f4cc2bc628ab99e2b6978ac9560c795f27563163534acafa0af565612ecc3))
(j 103
(q 0x1653342f4638cb943334262ab936a9857c4d98e135286b7898aae564a314b18e28c54c26cc744c66af22bca717d0ab62cab9632de31c156a58564a35ec23c31eb29565654309b2a650c4797b58ccd1592ae2aea98c74c517)
(e 0x2eeb78af0bb98955d3b14b4bc4ec2f4a6852ab28b84d9325c857815e63d775653317b26ab795622e2b29aac22222942625f8898a52a42b29998f2de55b120438ab5bc9d94655caca6aa98b08af17958c2b64c56f0b90b395e55ab29996e1565fc29c579595dc2e4988ab1772b2bda2e29a1772de99ab25b8292b792f1365582de558f3926c38c396f5e55308bab22dcaf12f1175645b9572e53505296e16e5984985996e4dabe6382943fb0e1364d44d4bc98e8985b8a303493a5e45e8fe5c89f8bb2261572942f4548a54c44d5135e430a5e8ad29a276c397217318ebc8b31532ee564b2a86668a188985c97d0a354d3b18f2be66aae1312b251ade15f26c9a98e2be286ac93b4fd9529c5bc4d857d570988fe2ec2dca356428d432e42be50d592942e42e45b94626d630bb0bf55d3b15708f12e31c1725dac6af8639431fccd45cdb)))))))
(j 114
(j 99
(j 133
(j 102
(e 0x52a2e40858cc38af27e55c999024d8970cf15e458578bb97a1c43c84e8a304093a1e4ab32c1564095a16e25cb91f41c457c659361461535945f4a997755c9b2f4588998b29575dc2e699ac615e4595a1461da4b8518fa5caf20528f22a6708529622eeafaf253858c9993616326c398779da1de9990a10a5c82ac9d12e26c7d15917a08533cafaae53816c919362acaf62c57457ccb2ca2bc2dc5892e598ab9531532cabe8678af294af82bcab16333c33a678ab5641c48997a09615e40868481081564be99e173564b29563eaba062d6f5156519d1875156308104bade2bd130cf28c2c62994aab85bcbe9732c6408b79b6ae85f4811622ac136bf855ade52aa6051ade9b8c592e15eb98b783fae654cab56460cb98528b11b6b1abe8b857cacafa30a5e4a50a536ca715708114abe845858cb12042bca5156a68c297d14a2ad530b794a2ad594cca1)
(j 137
(j 188
(q 0x2de5cd530368ce9420dac494a17229424cb538458aae142172bfaca0af55c2c454ca15bd4902bcb78c389745d7d17f595570ab865ade2feb18fe23c67aa60cf26c478b7942ad97a1451f41f4e1081093384b51451bd0ab6847d16a678c10285a11f4990ce8ab68420438b7a19e5082ca50b5226c692f55d1331770a55fc0a114e378932c4af55d4d)
(j 89
(k 6 0x2ca54c9f85bc22d5361c9905f56f54cb50a10d226433c62c38667942b78de24c5bc5959327e55aba0ab56533)
(j 197
(q 0x30e29a9f8b193f4bc9315e12647823d3328c5745e92f27e2bcb28932ae538b295917a0bb17d5715e23cad049aae1b6156a2857b0eb28b198754c5f44f4bf96f45c5bd33564604bd93317b5954d0bd06f2ac1563e8a733c5653f12633a5bcab91e14616f2e6558de264af574a1)
(j 206
(e 0x2d4608528979c215e608b129c14a408a994e5e827e409363849d0a510a0be40849055b265f45bd330de3485596214a4595a1775742bacfaae1835753f1172bab19330970deb791e14a159294cb0ab2b4574cf1261165e97d05f15326a1175ccbbab20beca98929417c2497a4c80b65e8a526cd9017d5fc6f2de6594a11e5a89794e708fa29a27aac8b50aca9a998558d0a8a16a7086957436c1a4b109987f1a44d857469384ab27414aa28a29020a5102265175642941fc5288f45c1b6a29323495a1022ba2ca40855d175f4692f4514a99491c526a382ac9890564ab1bd2f56f27e26e679456855d14526ac0820449b4248c64d595945ccb79650a98e65dd630a55657d1f4a1)
(e 0x5955d1812ae30e68d654f4594ae963524654bb98756c5dcbe84bd7d58caeb222b22deab95b0b9a8a27a5955b0bf96f6f5592845ec99a9a2ee2745945bd5723c614bd5745dcb795b0d0aba55c605591952b22b218765cadb42aeade2e62b2c0a8a508fae08b796311755c11eb79532ae181264b2b0e16f1575fcb98b2b0e08e32d7b45c6f0b2b0e30eb98a99595bc8b0bd13a2b458c385654f4b5284292b78b78bfac61565bd592853305cd7d564515652a617d5cd570c4aa65657f15317755d3d0594b795368d7d17d655491f5af)))))
(j 112
(j 197
(e 0x1722c62c60deababe2ae57cef058d5757c8f0c39de23c534d4abec085c85c9de29d731572be9f92605294ea68df9a92e44e95d214534574b30b323c16c9b36413a2d44c8bb91e4d89197227e23cb994e12609d1d4be8de5995e1652d4ab9331330b30852ac478931bc24cb55742cc2ae4dafa2ba518d097d2ac5749f95f24c70ccb97d6747d0378378812bd331651332ca57d791632e6a08da29d4d0574ab97d14e519022cc10ab99812ac6d8b19264e8ac8a9aca57c2bd63049a2e61c99aae2f658d814f4a1)
(j 177
(q 0x658be8a526c23cb930a077ca555d7d1f42d55d1812fa30e4cd3d1735742e6ae8af8dabc94215726c2d4ed1720a34f455ca494a1961265c84996abe8fa3465842d54930a2ca5f57923c534c2823cb52f2be8e69491575e47d1872669e942d787686f0cb09b126be8fa14a57857ca52542bc3793a11e5884783b8beabe0b233ebe926246579365a85345749d2bc9e87d08f2d44f4a52859d)
(j 187
(e 0x16f057b0e26e61c7d11e26ec18284be95d1dad1ade55c5bc3bd8754ca30ab053b3a2f23e8be8db0ab564a10ed14e47946c997305a9425e426c26c7d11e2857d0d6956aea460c3942575830a148ca99931935cc0fa5a861cb78fa5282044d117294a16742a6ce87914d60464ca5065aa6b7af223c731692ba0558a5285592bc574295575e4674a48beaf2b7a6615d3662dea99731cc61ca99460b2abe768a11652bec395d5ec5cc14aac95e9985f5531335645597364cb3)
(e 0x19652afa4f40af5cc5cd85574a68ab9852ca5cd7d28455c65d7d0b7b826bd6523c15d594bda7e17f5756f16f5cc33eb9abe5982ac52b2656c67d732be17d29457aae156b788b97d1572e6ae9331c35bca167429abc8674ed366142366c3a9a2be5bd7d1cc11e2cc50afa15f2aebeb3a11e2cc50a7a35e3b457cd3af2a6b3e27a08f55d7d0a15645e54d2bc3262fa91aae4dcc18acafe26e2ad532be4fc2b6ce89f966166af86a54d5e44f45957d2858726d811651730b9a5e59af64cc2e6ac96564c61d5b05089361d5315317d5e423c29caf28cb9aae196159574be94223c27467ced0a15f4b35bd45))))
(j 162
(e 0xb98b9aa616eb29773bc62cb08b2ae6978b98b9a5e23d6304991e35eb1aae19355cc09650be966285735bc55c5045699d19d1daac8d7aa61493b43b4d695a15326656b3abb8659490a355d7d5bc5bd2f16f19d25e658b794223d630a98a0ade5995714128cb199e52832caeaee2ba2cabd8bdb3e1af156bba66266c39462ba0de14a5688f15d284a30a10a14ccab5bc33d5719705094a264735cc55c930731460e60a12dca317d2f252b0e0e6b981f4b924d6317b0cf5bc265732ccaf0be8cf26e26ebbb264cca984bac60c9926ad8a115e126a99570b296e2bd6361c9b)
(e 0xbe8d397d5944cd3d0efaae2fa5ccad2ca30a5cc54cafaca2ae57d7d2f461cbe8b2abe1de5fc5f55f55c57d733b5790c2815f2957d55cb28fa2ca1bc8f13d2fa2faa6942ee85e4ca9232eeab84f5575942854d076acaa0b4ad782beb28b2a9a29ac08caaae0af926ab8bd302be8be8b2a7a50461d4d285a51c317d57c70d8115f594535236242ec29aaf8ef24d7362c1364e85bcbe8fa1fc2825182f8a0a7e5b92a14634942133204ad067aba6089309d15a284990b793f2821469988b2844c9560b994258c51a2e01f4a3166bb859a6e2fa285571bc5cc6595615ab7a662e6a094a0a523c5b823c50a2e05094a8b8fa16e99afa19758c99a9a2665953d04584c99626628c8f0b7132b28ab88f2be5cc936bc594af81bc931c314a47aae5cd8b0cb16f27e255652cced2e559)))))
(j 112
(j 137
(j 174
(e 0x5086d9723a85099e1422e4930cf2d44c8ab19a09b3fc29cdb0b533c55867ae60a136c2debb9561727f85a8ab33d651141232cc7d0599b24a848d572e417229c8108b87d204a106f14e6785c8850b91f4509260fa4caca17e13228cff1871bc26c518b7932918254b913a26cdb0a133d7703e85bd492cabb9422645bc9d2ac5709504d93a13a4a95619e3fc58cb3850ade9196624622eb986daca1327f85f56524cb91a4156b782b8990bf24c2845f95633ca31a956433cc4851b0e1af5659758c2fc6fd6f19eb9836d6f55d53)
(e 0xcd8bcaa656c5bd592c22ee5642b27faa62c5850adb0a978ad8c38b7b0216f605852d2a9b5a1855e40ae329421496145088f1664c8b787f22e4cc132a994a4a8a59572a65a82fc509162ca2a6524ab9424c96214e14eb781024a84c8fe2de558aebb88f0459425882856f2c62eea995711e3493a091aee65957292065ade2b8b79563fc67aa615654c7f8cf594498a48679492845dd532ae348fabe8558528b11428b845cb159445d330b12ee29661cb7aa607d2856529ccd0c49693fc33c7f97b0db55c55c8b0ff4cd795344bca98b18bb96f56c5852f0ff1b6b28d3849946a98b29610cbadea995729d870c997b5dc14614665adea985f45dcff59424d691531425942857d5bd4b01d5a518b24cbf0a35fc36d6f55d1717729a0ff5dd594cd3d))
(j 136
(j 78
(e 0x18314e65d812662ee62ca98a75a44cc54cbb8ca2bee684cc4d6757907915309b5dc53b3a1c41b32f63c8d62665992a1791acb38ca1331a42d5532841a45647b23d7d0abaeeca8ab94918754ca68bb8a597759c09aceabe2ce57d4d5e5350c58b3142bc86caee3422eec49790ab332625537342eed09972920ab54ca12ce29254cb32542544ccc19662843fc1a5890c1ac6a9b86179306bb8c5aa658dad0cd9892a65dc57c7f95362cb31772a62a6e1942cb8af9532ee5bc8f6755d)
(q 0xab2661335f49502ac2bafa1335f454d852cc6d264132598931361970cf0cf5dd4b2a659854c6d2ad7d2d42cc1531e44a9662acb5095204428cc8b7aca54c624a9ab209354c54c8b2ca1a422cab62c0ae5baee508a984a88f13676932ae8a50b30bf14e16726459d5d2665992a2a64cc54d5d05587f15324c991794cc6d2845e4302a9840aeece8bcb0a52a9a1022de55828c8145c2ad330a9a2e266a694a05bd8554ca529c156a6965214cd))
(j 145
(j 174
(k 6 0xb79ad2b60518a15bc67d5b5dcbd83e8a112a2d5630e19961061bc0d25992a26cd90693345a8348adaee386a994226b3a0a993a56d771e457d491490af5dc8f1535cc5bc5784796f5dd57)
(e 0xd08c0b12302bb8a9b0a9e82dec0aa633ab18c0abe1422cd492aebe8b18abafa62c58cc18c5abe56d8153433633a5f5892742fa55cad8f65285297313aa98c08ad95f27459c312bd98757ca515355d4d0c3aa656cb395713a2ae54d7d2841575f46d33a08f1a49d2c414a5dd7d2e611e30abbaae2b654d811cd1815359d265791731771775e549167156126524ab9622e454c4bd632de2debba7a6558118118119d57d872f659c302ceac632e604bcae630258d5753428c5f89b16f16357c65c2aebcadebb9962be5ccb395724c1322a6528bd962afa92be9da1966145bd532d22f2ab8bb8cd56454caf86755f5a53d0a99422c62858b051af2ab8509535cc2de4795e2ee57cb78b7af265afa8b826d7d0bea964995b0ab09352cada7a0af93ace8af9634f4b48285772a6bea922ce58caf0b35cc5e45e57d55cb5))
(e 0x54c4d177274b916e17e4d8c08a1041aeebc932083284285332bc2745094e0f62fa584ac97960c5dcbca662e6a994a17e26c3e8675375942740fa538bf675730cf55c19e2d8af23c1f447ac603fc9a93ace8ed5dcb28625575f455d5d0b1b2e3fd535e455cac83b4b9594a9a620b79533fd651811812eeb28ab97951465d535f42ee9b89d56432e6689d58c23c4c8bb9831bc60ca999eae85155d2b25b942518b99570de2c614158cb2b0e0bf58d730bf54cab94617d604ab98757c9317708304199651ade11e5a4b08604a757cb78478a15954b093146ab8c49410a114abb9652deb984789b0b29da5f44e8a307b2949306796f5dc575410cd594a158cdb))))
(j 154
(j 137
(e 0x1332f2b38509752c25e55b29a1cd17f5f4d496161c6543e9815e55319515b04e9422f55322eb7866d670ce97aad97708b1775f45eaa62cea6af219b59ca48b78539662de458b3ae617d5242951130217ab9af2a985e4bd05eaa65dd9d1bf5cd5b61c2dead855855ab25357715945d331fc284336ce8ce9322f46903497a445770bd22217a4456f54c0db5bd531772ac24cbb8b7aa6348a999eb9aba19d0b1534beace296bb95322e1ad1735f41f445c9d15b5dd9d5e56f0588d697d17aa98a9ac24595b17d0692f44785e9771532847d04eaa66e86eab62cc9961c14ace8bd0ada5e3e96a2e65dc2deb9aa632656cbd8336558d25dd6f0a2af265c5e96f54d9d574574ac8ad84c8ac956b79fe05fae65bcab1493fd770bbab6534b14cc471771770d21fe1febb8ce95d1a4bd2fe33d5b0adb0e0bd3025258734ebc8c3b2e0ff61d7754c9b)
(q 0x2e65c82ad9719d52cab96f09b16e5ca2e14145c4cd4d29413a5e4bd2ba0979765e9531f454d9516712357cb095b29a52865c284bb2f55902c57930e508654a154c2eca9ace5842ee5099556457d4d6045e40a156d772f2c3861d770c3aeebc8529872c55f5242fa264bc85d4b329459c59b02a98a9a9a3022ec29a5f42646961cb357caea227f829657857adece9810a355d45))
(j 119
(e 0x932c62aca984d8ce94e2543594613a5044c95932a5082aebb936564b295329a988142264a32c67f8932bc09323ccb9362de24ca309912617abc8ed60416eadae61461f44d832e4d97a2de65ca359430eb28b2ac6498a69420ad1f45e4a15242d4458508a32645e437ec3a965bcab1952c654caf926c09fe09358caf16909b57c5dc24d8758c2eeb18b1b0e326126c3aa6b2876ade0bd5dcaf835ec3aa6b282e55f535794c423d5948c2dc5e86789713a2ee4d8b13b4cd)
(j 91
(e 0xc1858abe48c8b92f1331dabb85bc5194d0c19975345bcafaba2deada46b197209d1812e62ccb962445c2c68b95eb286e8999631f45688f27e2e5410a31562e57717f19e4fcaf9363125dc5d5412942e45745caee172b2899876aee2f6b28f266ab216503c8d68895a07327a534a52b21f4a103993219e458419874ccb315f1664fc9b0398af9365d8aca7e498b78b79672b6c99831414ccab14109d56425e5bcc492e65c16c2e49361c65c8358cbb84ca7e5180f62b62ec56d81594594b30bb2c55f25e5dc6042cd5d59d7b06c98157c2c54914d5940fac48654b559407d594c4936398b295622c59493162adb0e3021c4bc8ac966b785e80fa509762cc990a345cbc85d8609665255d58d233fc30abb93d08bab2b2876a7e16558c9192f0cd1daafa920ed18745d5f0ed59c5ec60c2c5653b56317f4cd4d4c40a128d7b16f4cc2bc65cd958d45)
(j 77
(j 189
(e 0x2f23b45955d2b255d9b0ed57cc18528cdab229a132ac8acaba88856c678c3b06898b31dab29fe19e3d8ab05a8c4af22ae5e4bf15c56c3f97a1424c8ab15e17756c364c08bd57cac85d8bd19d56d5d14b1791792855b156b29fe2622f42b2af95757418b2f55f13155ced33d230b48a291333d4b2ba5646055f0678bd6256319b12333d570614c5ab24c5110a2aba32e2954d18357cb096367452cb195f306c0891963226abaee15a29655d2314b60c5fd630ff091a9655d1326258cac97a2be4c8ab59517)
(j 196
(e 0x5dc26452849b16afac617e17a5e56316516355c8f0bd09d17ab19428b88b85099e57858d1705aa4652855c7503a972498a694a594ed08b9b616557d532f42849f95615a29414d58c55d5345ca133d310519332f4678ab0bd15630633cad860cd1abe5fc9330e3b454cb2af2a58b2b262a6564bba66268604a10fa4c8564b2a9656caf8af8a59592ba2f2ada464c852c6933c2b62faaf932499763069f8187524c0a46af8ce97956ca53fc2b22b65e8c09567f85599e2ae1426d8bf95617e5288b93230e17a2b24ca967f84ca7e117284cf15c48c564ad9fe36c678b189994b564ae95745c690a58ff61c3fd5b1875fc2f46da7e55d650be8988b317533a17ab2af27f8adafec385fac62ee5fccf05e8a52fd5754d13)
(q 0x15707694d2fac08bc8bb32eab84988b97a1266dacab185c8810f61421ec22eb1aa6528b18830ce9532043da465e99a2b654c29c8bb061811e4604a09422a6504a524c45c24da3040aca24d792825d824d650bba92284284be97a2964996548d870bb93259859a7e7f80bd4f5231661b645d635dc30e5e4c0a9aa9858cbd091893655871833024fcdb59414a5948b0b2af260c5945eac65dced33d31)))
(e 0xdb12622e32c32ed78a124c2bad793d1d26d82f476aca5740932e65d8db55d7d5e5630bc959294589661da14e6d8769262f42f2b189e94d2ec54cdb29424c48c5994a3e8a68499da36c734c43b42c45285c9b68b8a703d8b158c8b0bd32c48c284cf2cccd02f4a11d21987b0a6b022c4142bb97a142142c4a921632c459cbd595230a107d58c58cc0972498a705956324c33d491792c4524525792941a41e4bc94a2fa58a2259828250ac654cdb3fc049b025089915a7f8a716315a29ccb0ed069050b024c84fccd17d604b13fc182c09265984f47686799a598668a736d310a49112cc66859a6213d4c4cb29471)))))))
(j 103
(j 93
(j 127
(e 0x2269b9672be15ec184595d1da598a49672be574ac82844dabe59d890ae845a6e57dcf15f26d65045ab658a462be15b594af96a11a15e5ed653120fa57d77574234549da1421425945896e2a44dcef07b1653bc534a92fd1758c2fa5084695a0a697d67d2322c594ed0ad1692a49a8ef13609b106bc8498ef30ab19592c2cf82b57b11a1422bd3559d1752c564565352ba5e42a41565aa6a575131171495e4a588728c63d8317d2ba3127799758c56c624a5af2564aea4605f523285791da152aeabe0a926a57d5d2cd6f0889652b42b4498508ad2dc574a90a1624afac62cd41)
(e 0x859421635bd1716f091943285172ac20c55961504504aba6e2ca42c2469b8ab91e2ac58c5653711e2ac8b0ab5dd5d0b1a462ee2de4dd6328c5582bcab18f0beaf2a5aee58d4345c26c26c4691e2aced3345bc56d632c233a52cbe95b5e418948c5bd0b1355dc5f4bb937246bd8faae8b080cd5954d2c65857b4dc0a142c285375656f17b26e23c9aa960a552c31e50a162a4ab45d1308bab2076ab2a1973296c58ab8b1a2e2ac57d7916510e76ade98858c654bea6a216b2a262fa528bc9572c6458b7a823b42de9a816e6c95ebb8ab93644d5d1791572de26aa59372bc42ca31361655e45e57d06cccc99d52d795dc1565785789b55d8f50c0af4dc9a8f6161162858a90ab4d56f0c0a9a5f4b2a96898778af15965c11a4dcbb89b962508e7073aee568ab9370a139c9b057a86a58bd97e40850c8594a14215a528fa1422fccd1570e731e859362b8b795723d6345d45))
(j 87
(j 127
(e 0x11308ba9a5752316505dccb83189b32ec7aca8b9560b563cb3a46246bc85e4ab574574b350c09b45cbc891abab2848d172baa69614dc50c64c8314108a5e4ab0d7a6a898b31590b32caa1a46b78a189b851906146a294345c48cb29775e41ba519890e95dd5d0a916a286b28b2af25dcb30b326e146418935056309191626c5a459c336cf9bf26d13143063106bb8bc96f234ab0c193612a26ce117711a2ee4daf62ca58c2ee4d8a15e54328d17028a3da2624ca1a2e538519435054b)
(j 64
(e 0x2b463d1751444d952ee2ca5f491977575371172bab0959020ca2a2e28abc95630689ace18f62c16545cab5645f428d615dc63d4550c284c788b17b2e6584a31361775e43a4c7ac259c5041bd456bc91bbe1735158b11308bb2e16a32e8b9c22babd9469bac61352d4bb85eca32b22ca50c5f426ccd5dcab0595672fa2cabc98b44c564b2b262caa18cbac6a284dac28b8898384a32b29b8ac943584a71455054b15932a2f258c5e45e57322c658bc93624c50c859462f29ba8a146c58588be8c5a7a528bd16a57466ac2ab817342d5928a58d1713d2fa5a858d7726abc94105e4ae8a738543143216b18b1a8ad68458cb2961562b2b990b20c26aa2977262055aba859172e6ac94614642c42d8f58c42c50453aeea1b2e14b594ac846850a8a5f4bc8365595750b15219d5642d450aba52d3544d6f)
(e 0xae8ae8234b52cc5748b941284e116306f2c25745cd6f06f55d0b51406f42d6f29614545ca68a2b2a246aeaf68982de51a2e10b28458cd9574a5891aaeac829289885969565931430b9a165a55922c21622e9aa26116b994351464cb50b10e90fa34822d5d15d50c2bab2935514a085cd1728222d592841452b2859424a842d1710b5748928c142519730c9a8a17359d5945c142709172629184c4a28bbab22ee2caa2831234afaacb1e8ba862622caa289ba9abc8b55ec2843342f650850a6a50d59051af626c5e535286a2a2e2d45154152cab)))
(j 81
(j 183
(j 137
(q 0x3fc08354d97384c48b2af62a69a8514be8409963644d4bd54c515652c217aad96a1370a154cb18a928a31eacb2e2a658ca5b120c1564564a115331e32c5eafa858a29612b2bd8aca6a8b8625532fa0a13122f5532d4142be8e697d2f53517d0e126a5f43658954ca75e4222bb8c4aa632e62466c624bf19b65c9b8ab5dce11770675c32855918948d0b0ce8fa444674d599611ab9a6a2b248cb290b08117d4dd775ed5d)
(e 0xa98cbaf23b42ee50cbd8bb91165d5d1da29c142558508aca6e2ad770a1216b1a2e6682a698af22162b255c5e5535dc65d6326a8b8a29da504a510b10b51414e2b2aea6e5e4a08ed28ac58888ae9412845e4a08ed1115758b14132cab13710229c2041bd4513528aae942438859590bdac25e59b17e1594dc85b0635e205530ed28aa18ab5dc15ca188590219d27a508508a2a2e3b4515412b4598cb1775759758c1171855058f18f5e4ae9425242d4d90349652eec7a222a62d2574b09531492c257485b06bb89197767c67c4b0a5b122ba918cea1650d63037a1648d8b6ac45c5f57917757448ced316ab91e70850cbd2ba2ba6c8aeaca2a62cc52d653b454d8f14319754c1816ad5331e5095d14b365790749b20fa4c4bd16528465c70ccbb3ab189194b6ac2a65eaf20a151420d5963d170b2a82564ae887050daf20ca5ac62fa57579444ff))
(j 165
(e 0xab1fe5dcab88994508895a302514a13fc0e2568a1384468ab9451fe5dced153156514624bb9452fabf93717767c54d571f579054d575e48b0a98b29535dd7929c5647f82aca2b2e0e25346ad795dc6719758c5dc5f4614b09790a15f5633845e4b19975145ecc28a9ae658437ece8c115651453af28981c262477af2bb8bbb0a2eec189b9795ec5ed613fc5dca987fb061de62460d9758c9b6dc18517b5e4ff5a45a5452e62fab08b0ac6cf8cd85f56167c23c5e5455dd5745c1115dcff2b251541)
(j 85
(k 1 0x0)
(j 189
(k 6 0xc7943102bb8509612464dc9b0508c8aae8b8bb8beaba5e4c18dc8d945caba6e17725e409595845645dc285171af55d4526e2b822ea6b5a162c798918317f45cc7aca24678c7f1af0d5a6e3faee08b48d9f3fd63)
(j 171
(q 0x15a85832ebe9af2845dc20d7d50ce10a1a2e5285f4a197958c54c3b57d5dcc5838442d5d2f25085888b95a0ad284e11a42b47d10e1160d2be94aa28a18cbaa69890232a574674a728a9b89b8514ef11742c3e95d1da408514a150c574bc8ed65ccd0bc82da2e2fc9b050aba0492b4ed0be9452b51714e2c65dc58d172ba05d2b5792a431eb1854d0b5dc48d9f19d28a3b58b2d40de56846b2a589c20c798b5e4bbaa698850d5d2f23b450d173348f)
(e 0xa98bc9fe16a45c45ca0a6e0b11068b8ed2827fb2e16a8587fa861530a99771bd0b34a50c810216d5aee22daf12369c8f026d1748d970d58de1652b291859aee20d973fc2ba54da7282326bc83fd412b218535a654ff54c54d2365c3fc888b71de28a3bc5296a07b65c5a9c2bb8ac85a9c2505a54dc7f03857d332bb88b885aa6c79970918c1b4a7085e5530cd60d974dc12f23ce158408317731e37a1647a8a2b222ea28bc98f54c11a5dce109351445ccd3bc594ae9410bd31e8b82fa708a55dcc78de8589b9616948116518f504bb87d1651c36742dd8f19d16ebb979624106142a9a2e22e2a654a461da2dd8308363d9714117f62435ed2aee2eebc8dc8b3162cb9c219745c5a9a711a6242b54116217ebb9de7fb6e31e584a294116128a458c79772827f820ca18bf3fc2854545d9f))))))
(q 0xbe93d29a858535792865ecbe936156a58b182fca59522d4811570b196a858b323c28abc96f2ace10d9aae18b32e52c3faf24d85e49b58c2c6294815bca287695698829c5eca12ac595450ab2f2598588a514e28a5085093717d23c28460aba91aae6682c59f22e33e246b38bcade558933fc8b))))
(j 109
(j 93
(j 83
(k 6 0xa15dc2b22f97251457d3115f27e9d8ae8b7a6a19aaf8b33fc5bc8595f2942ae418858635cc5990e29a42c27e8588591eab85bd454d513)
(e 0x17905153523c0bd29a47af2858870b7a6a5147f44c0a15bc0bd56ca6942c38ad4d45f4bb99557cff1352860fe8597215f3fc439772c6564a285694d2e54103f93510e1431fcb928a4c8ff19aae8a28a28b398b1595dd5703f8b28a29cea188f08f55d0b58c16557c7f4ecb903f9729885999a7682b4cd1422c650c509721674ec2ce5c8951425f4b0aae216b185f5632623355f11316342c5c898913624172b1abeb78fe05f5455bc2ee50aae859351352162ae3f8a1a8a1524d5130a92862ae13a50abeb19721725bc55d5f4c45bc4c55728a2e48707f16316363d4316e6691e2c64c426244d8906c9a72fa574b928ab195213b2ae5c9454d4bf07f2960c88fe50ac660c2fc3f9410338b4b0e478b196f21c1a45c8fec495209357ca58c1ace0af8fe508b95bd353fd17))
(j 159
(q 0x44c9d87f93b2ca19d585130cd1611433fc2165e8ad2e5651894ec3fc5cc7f57d9529c226b295f05599aac866a7609b304334b31433125e9fe07f14e5f9c218316f1fcb09c226cb957458467d59051972c580de51972b193115729a594cd2767685c8364e162c28d592763fd41)
(j 81
(e 0x61c59417253aee2f21c26256560d17132504ff2fe10b08b99a0bca2e1bca11d25c89a9892a69d8c4a623f8284988fe53afe2622161bc1028589b2c2246cf9da14542ca72e42a69897a1c26691eab842c498668106c797a31eab972768c18a0a161da608de478c182e46f01dd732465ca2e3f81d2c39721721412e4a11bd0b5fc5e422e608b962431e49a867fac614b1772dcb91fe14e1791fccb11e2cc2ccb70bbaba2b4b29720fe2b215d5e49e9855dc21d4b2e4538ae96613a1642e450aee5bb12708b295d0e117276899282a18de95d0439722cc4e8b715a7085e4a151422e5e850b027f82b4e128a3fca54d42cc55c3854113211e568bd08f196286ab9da5c8768298ed17c2f48f1325282ee50ced1fccd42d6f)
(q 0xbd0bd0cd5e5690a7364364c13fc29d3128a1da29c14eaf99a0a519aa1a8a0af94e3045f9ab26c57ccd14a9d8356b7b1217a478bf44d57054d7f31e22e5f9361b2b7845c9b4c43b4a50bd2d27f8bc824cbf0a11fc45cbd3fc2828b94a0abaa676876ade98abe1652f4568b31362954315f0b29362ca599da668b08b7a620fe669452dc19a44d6f0de1822f48f0ed57d0b58c97))))
(j 119
(j 112
(e 0x871620ff5947b2845948d0c291aaca2e2dca309b04089ba2e575451591975f4aea66508ac94e8595e1561534cc2668bac635656c54c91ade2c6abb8614529a54cad9422c654d652de2a688b5a1422de55c7b6043b4ab15311755c45c11a594a086f5fcc79873fc1fcc3aa61425cac6499461565753f2fc1425bd4b04ea2e22c4c84bc859720fe21d531f458c9302463eadebb9565185649d156514af05659d5f458c5bd592a650a661872ae4996f2669882e4ab96328a458b1977054cb948c8722e24c2de58cad0be8fa5ca1621667c27448c7f5dcab28c24645ca0ade1fc2650b1565788584daa658d335e4cb)
(j 101
(e 0x2ae54cb9855c5d94b0e74ccb956410e48c2de42ca312ebf8b72e56317f1732e53b0b1a8a2fa574ab2bc564a985ba8a2ac1772dd452bd9d0a30b92a625cbd16e4cc48d5d028ced1764084e8812dd9d33445c76854cbd16e0bd48cbe84b8e7132246438be9262dc7d2e457ac61531725fc54c2f483126ab92e1262fa585632ec58d7b15e9d84d8b90b939c52cab15a0cd2ec58cb90a915310e5c9ce0972c639cb913a2d4930af0a352cab1f461cb196f2ee1652c63e95e5ba8abc8a997b1532c62665ba8a2ac1764993314b2ac5b86157d0abb0aae8ae9c11f5591332f49d84cd4d2fa2f44c8aea462dd632e42765657d0ce956b785bcab2661464ccb197342d452bc1768b933334a113d07f12655d5315351454d331562be5dc5b8a5a460cab025eaa62ee54cab5bd31)
(q 0x7f2bc4cc4cc2c6409165884ec579161169985793f1875149b2dc2c45b94e8581021161f4b92bc204852dc0b758d0b08d0f650cae8beaae102605530cb8f6ac8ac96e8b97a02851716e3fc535232bc8b08b8b722d331da16e3fca72c4a31652762ae50c18d632ee2c6af84d9da2ca7f93b2c42c65793b2dc26c27629c591652ee5647d1731e4205432dc204af8a1a2e17d58d331da58a162ba051a96b18b1aae2faa1a2e112539332f4bb)))
(j 115
(j 110
(q 0x514998b080f65497e2f63fa8a1352f6a289aac22f69b95e5d82ed4526613359c59d590fa0c1564a11734ecaf17b15916e999fe55854d3b2c615e0bb2bc5fa2eac94526c2ac1262acaf59c266559422ba4dc26a999565e855ca294b61cae93332c5fa262f65149d8ff17d2765e8a28a297d17d5dcb096305f4a115d224ab0c15842249d564af2ed43)
(e 0x29a56ca995d2ce9993f15d0aeaeea68bcab614222d59061c5e58f54cb0916aba2616a1372bc54cb515322d332cc28a9787093157c276378564bea263f844c9d28a458cb8bc8fe0409c28997e116afaa6ab857d4b04d95f089936cb90b54c57c57d531795f4b910b5844bd4525d6316117b2e4ab85082841f5792e57d2c2b182c65ed5f0a11fcb3972ac885a8a4c4bb05645f4e12ac5f4565352e407373c9aaeea98c78bd8e15dd452fd3332c1164ccab8549662962cc9b056470aae09354d8922cbf0a905091a2ae5142f49b8b9594c1936136acaf657a260b08b32bcbd14d17a5c826c20ca12bc564b1a7e5ba1610b08d08593d2042845f91abb8a1a96a295e15d1f4ff0bc9fe58cac8b1a8a4d84d84d97a4f426d5d17e2cd6115d0a515d2a4a18ba07f24c7d1594f4b92ecd9))
(j 101
(j 162
(j 133
(e 0x66c44cab11317945c5e56325c5ccce8a50a50731465594226a598575352a6bc852ac2438cd9330e110621c0fa509931ad4ccab1fc5daee10e44c5289717d58cbb8568990a13845dcb297207521ca528c6f07f12e11a294bb2dc1912e65a45f55d5dd3301f53b61c508284a315d4cd775ec75c5b835e709422dc2d4c394a039b5e528b75e57758c30e508c39735e429a1bc9903e8de52b5eab82c221cbb956156378ce9591355e4524bcafa5284396e3e8b28d0a822ba504c8ab24d4564398ab294a15bc0deb781bcc38e65bd772ccaf05292e05e481384528b72842dc2ec8d09e8de2de55cb18c6528fa1464ccab0b094a5995ec78584b2af60c3ac25d852b3ab18674c8ac616558d732840a3584b98bb142142b1b3ab78c38b78bd8bb61d732cd2f)
(e 0x2942c252a5e07f24c9d852a5e5482bd7b2a619d21c13243946b7821d5363c187584585955bc2ed674bd350ae85dd3359caf0548de0bf3b48d0ae95911a15ec7a6615e548564af28cab1612b259c234bbade057afab39594cca55ec05faae5394617b2fc5e5774cc26632ea590e10e45ade17d2b2294c9ace197594ae8b2af25642ba5f4aca66b3942579c20b7aeeac979043ade5dd5d193176b094b0a355c1768985fa66b38275670ceac22f25085dc1ec734cc4eace5283e859d774cc63cb7997284ab2bd3545c366578bb1335bcb7))
(j 183
(j 137
(e 0xab48c9782958915d3125e852d972ad53017abc85c98126455aa609d45d591531b12b25eaba518ce94b19517a07d28cab54c6555d2d452c564ab4cd350438991fc2fa5589911a378be827446b3a5f5335645f5690beaf2b1851959594b082f4ce96a156bca92142674b2850b2a33abcaae0971fc21c6687d0be5189a9561c3675595750b1590cda6a23485a2e216c1885aee4bd7b0518de4bcc3897846af25f85685689d1a49790e2665584385e4564c49355752325e2ba8584e8bbaba1bcab28c5dd331fce1)
(e 0x6242f47f0568bd5e45e57d42c2be6c96e03e843966769720a342c19d235970c09428595e5586e99d0af2fa858de899b3a4694a19d15d59c5095e05dd972acaf4ccb756415e32e9995d14a10e76a162662bcb70558a9a2e858a70872ae76885854d0b2ad3310b2662968baf62f64ccb75dc5dc5b8ac90e52c5cc91aaeaf83b4bca1610b5e55f10b4cc5bac66685090b09794e25e48c7f67c29617252caca464583125ca4654c0de5ca162ba0fa7695651885a664382964390b156998a583782e49948c7f17e33642ca98b90ed0adaf25ca4652c52ca9966438594918fe15329691af22ba5045f94255946bb852dad0ab296cb8b39652c24f413a8baaec0855ab257842c3795317e1722fcaea4624665c8590e518ae979282578bb9534cd6338459427aaf97a2be528c48a515322ec28abb2a594e10e11895dcab1630c4a66ac96e3026145dd655ed31))
(j 169
(q 0xcb8bb82d42659748c8728c15d5e5970ed14a858debf86ac974bc6acc197e1da0fe4985c9312d23345a97a1752d4c39950b55e4a557c14e2ca0fa3859d1231da0ad48ce15e4988febf84c4a716326243abe0f63020a722c22c9344c52b124d4af97e136126af8898fe2b217a6751365c9a84ed5f42c9755c17944c9714e30221c4c49757c29cb19314bd4b0668c48a52fd7706f17eb1814a5fb12988384bf63d33)
(j 176
(q 0x9d876ab22ce4bd135ec1fc5cd5f0519c214635ebda7642cafaf217e4ed6755c25ebd966055cac93b42ca516e2ac7d052aaebc967089af214a22e5e4aea762ac7d0a52ccacaf657870a9617f28217d6bcc38fa15ec7a164bd63)
(j 190
(e 0x2164d416720452899564af0b197926c30eaf8bcac65282e65baf61792dd632bc624bc850a1614a5e57755d3b0b717711725ebd9522aeaf850a166689985095e1332bc690af166858a5abe708a58bfaee216af92f0574b1b3e61c644c2aae50816699ab2322abb1e2969785cd572c652d5f0971731fc5792f1f5d31591594cc58c99aba2c6af82f5891351f4b283f89715e8583eaeeabb5e30e26657d4d085a2658c4ec1fcafa16594624c29424d82f4708fe34a5f8265632e6afaeeab8b28bfa265dd4b5e42665789997b2fc97870abe13548c9795f2ee3f89996eb3972042d595ccae8aca9657860caf59c5a432ea6857a96bb826ab9a26ae8b9857b1e18f6741fc42caf28459aee59d594ccab)
(q 0x9784ed7b14b282575592ce5782ce5fab22ee988294859771770dd5cc5cc7d0e159d97564af4cc0e159d4b2ca18952c9d8baa5e594a0ac619a2669e8b39daac848c6253b58c99aba14a16aa5842cb558c2c6204bb1fd5f076ab25e430a708bca7657d5d0e12beb290b55cb9))))))
(j 93
(e 0x9b534504bc8a727aaf8af8a714d2848d13b2de15d1455348d5ec27a50abe17b112ae94d05788f5748d12357c9b2645dc5dc5e53b0a3594ac94e2caaf8ae98715d48c48d7715d0bb95e99ab211224611ec48fab289183eacaaf9365e815b61c8b16a2640aea92c395b48c5753f1f49993627e3a48305bd174f417b45c8d2824cd4d2844dc575872be5396e0bba6620c791330792144cc4787d204ad04b84ed790a6a2eb28b18aca6629a2bd17614a102c9163b4bf1790ed2fca48ca0a145c891652ba3e8448a129d7b234284538870bd1424682847f14e528769172c429cb757ccd)
(e 0x1bf5748b859d5d60c44ca7045a4615d13a63cbcb122a62ba889494d45257b28c17a234a316a13aae8bb95326abca260a1384384af2cd6f044c63ce15656f06c9c22bc3643851115eae82ba57a9a559410ab514b788996f15d6241c28988f5a49aa9208f28c385131132ad595dc384564bb8a6af289ab60518a53858926aa9a661531465e8b114a08bb064cc76846949294a3166bd81a5594a098945ca32dc534ac8919af14126616ace94231e14299863c93624189674aea2ec196f18c284c496e0f606f06e35b56142c1af65187686f2de2bc24c8b266599c257d63))))))))
(j 108
(j 159
(j 160
(e 0x1e61b61672b6798ad96e18d274db31d132c617216e8985c91331cb78b7b2a62c62d3b0ceab659cff0db58d8916726e5bc578bb1670b915b5640a6578b4ab67f96f3ccb198b2dc2ce2b6574634ae98a26e5ea2629a7f9e626c3fcc596315d2e62ba24d8309d56c2eac195d58cc6a265b98ecb8799590b958c3fcc5a76af8274c70b398eae8b315d2dc31a2b660d5d31cdb38457c9b825cdb1762fc598c69854ed611c20519b62ed373d45fc5fd612baac8575832bec585d9610b72c26dac605b9eac58e11592bd6f15b18529a574e119d2baac83166159d5d462d4d0284c528c24caf0af2262de60d8b2dc2dcc5966ae9ea1912eaa698b1c21426743d58b5756331d0b)
(e 0xca96116f0899e69b8888b31ce204b95942ed5f1614ec15e2be595953cc518b29767f862c36c73ab2ca812aacb2a7f93b066cff0e11732aec49b6caa265381cd2c25e8dd604caaca1b67a94d08898f1614bd131612dc7396a1b62c257cb28d798b534c709d2d4e10b94ec05bacaad9612d4a695f3fc1b67092f1ce0a1594b09fe5343855f18b1fe9d94ec3850cff1a71fe42d631890ad9672c626e58d892dc5d9fe16e6d8c18639fe70836d7f2de85a260b39fe3359f02ece73fcb7b2a1ce3fd631631fe70825cf51c20e124cc71fec5abe0c19fecf85c8ff58c1833d4b1a163fd8b53457c1633064a8a316f1fce136c69cb78af16f60cf31891462ca4d95f0af0b7937594b73cc28c5c8af94e6d8bb3fc1bc57ccd9915bc9b89b9e60c594658cb716626e4985198b27c798b798b1a91a962cc292a7098e8581f4b91934dce756459c65caf83ccaf1761e65bace7f9730c49b6c59614ed5d))
(j 177
(j 115
(e 0x18a32ea98ae99730c2a6c791e32e23d450ae9661865489b0b32dc30c17ac78b72cc8f2e412617a5c96609d27a548bd2b661a5e2a630d5f08b1b630cff0c50ad97e4585f8cf30d5706286da262be8592e14a678bf1363f81723065e59f23c25d2f19e598db52c5142ccb91860b72b221670a8a159514c317254cbf06eb1e61cbb8c317e7fa662f26acae8315172ea575830bd15961433ed0aba858bda7a22631e5b8c30bb95931e998932fc63c9b08116e574ac91e1416b4458a919f5750b5146b4c2859aba4f42a40fa59abaa29720c514a18a889860a96242b26e96e15d504c19593149309305ea82c195d26c504a29652b21595dd5d27a59a6e1973128985f8c318f3a4509167f95e11a3749e8b90204af4ec5caba03e88d2a42a46283e8feae86a4a94f4b969c63c2a4409590dd2957b2862b2152a68bcaba17ec7a16a28678574b91fc4445295918a2dcaf0c52f62dd2f0b957d3707d3fcbb)
(j 112
(j 99
(j 174
(e 0x183674bc848c2745cabe3785c9fe33c12a918b92fc50b1206f28d0b09b04d8d6578c58c58fa5c891ace16e48c6bc9199e246b785b8bc8d3b3a91abe5985185996725422ccd2fc6745bcad9672f2918b717719d16f15d2312354c2bd0b134a16b43146f4b31376148589b8ceae657cb39863062be28c7b18642da115f3424983d9831865b8b298908330ca9a223fd970c1ab236c26c4984997213745c379232cccf0c4a461726d851a1616667ade196126594b93fc24659979049946204c5081126216459425f8bb96e89833d5918324c6185dda542c62cacabe0d793ace84eabe29aa496536c57c5796e17957cb39874448f)
(q 0xce8d6ac25e4ac8b290b2be2ca2f2594a145c565330a130ccd037afe3fc5f8d686b499624c083eaca5258709d17220c19e2bd97302508af91e61852a82a683fc67aa60a5284204bf11e2a6564564db2742747f8ce8cd5bd7745c6b4991775341772bc9d19e5bc478418a1334c361465c362598da195284c586b4a49851bcb32743e8c3ace12a478604695ad09d614b2b0e14230252985654990c09595dc619534cd3d))
(j 87
(q 0x1161423182de5849b885b2eae859a2e2ba5a9021427f84a88d2e4cf0b92dc2545749e8cd4dc32806f62cb79371c495137028d8b28a14c9b92a2de358de5088303db16514b79664e85f897a6e2b2b791e302166d695d15d23c9eac261819757499296b38a494b5e4a08a59652ba2969eade2ba5c8a48aeaf2a285997918650448d5d584cb)
(e 0x11e61823d4d2e45f85f95f32c16628a6684c94132c36cb916a3f8594c29665040b33347f5e4cf52c24c18c9517930e575831835ecb785c8a10c1b6e69ccb95731e222c38b7a6e4783183191a5349e84799a5f98606f2cc574c506f1861895bc66a2e478c396f0fe5b8ae9fe6d83e88586256f48c4445dd2354c1bc40a5e0a91f4509fe3f828a16f574812848d19a5f9960bf18528517057165204b518616a116246bc9412fc2d4cd186468123205952d53d29a2de2b2594a99894dc26c60d612042041fd3716f28a4dd975dd5d0cb0592fc06e3351716a509fe0bf25417e4a88b952468b30b31f4254ae96a1169e94d0b519745c458c33348f33ca30c30c322e1812555916e54cbf0a33fd33)))
(j 122
(j 97
(e 0x5c92f097b1657c274cb95f5bc6f06f2ba9b85b89518b142549fe1fe315b91971724d92e0bc9529785b9fe0b73fd9706e95d62462ade5185199e16e1fe548c514d2bac596f2bc2dc5484a8a916e7f84a93631426cb92ec2be508aeaf223c2849d03795e31caf84ea5e33c31c4a95d23d8b05659d274274cd0af91e12e23d592462be48c31d592755d5bc05ba5e33c4bcaf91ec5a9a5c8d397716f2bc6b58f04b8c6978ac86f18e678bb9ad29a5748f5150b)
(e 0x11a534a082342347f2544793206295f48c8593d29442d4509954c15303eabac49325495f3fccb048c9e9020850b245848c7d2de579fe12327ab797235e59c595791672f2a095d166a29965b813aa08acb06282978a0aee5b953165175504a6818b2bc6f53429ad6a8252862d7f5750b31c51466828651902040b2a22d9d23412328c814f4b50c484dd8926d230b7ab2858b290b60c42c5157326ebb84daa616a31c59abeae86e95d0812bc6382dd5d6242bca68c596f2beae86394a1425ca16a099e2f253432c6293a10a28c2de42cc510b2be638216b793a57cb718918a3168596f11e518de11e5daba1425745285bd5d31418aae8b31b4534628a29764681465b8de31c9d504db))
(j 124
(q 0x27ab78b099a4083126e93d44c66aa605a45bd592359d19a85a8a22e22e2b8142a291a29a2cd17204204b533c17b45ccd14124428aa09362bcbf11314a27a534a2932334db0a127a3741ba5dc42d6127442c4ea8a16e9b95e01f43193abf94632a13ab790b25c29ac587326e578de04da7a54c9b92eaf86750b09d6244dd5f05358b16128cb78b0b2a4e9372a6c081b632aac93a858c65f85645733cc3)
(j 116
(j 97
(e 0x5a86388b1f422ca693d29414a0833fd9722c8d07d0ae99d5049e84b89199e2bd4d65ca90ff0cf1524f42a54d48c1fe3191a185534534a913652828cff12e2ec978af18e5b8574ff17eacaf61ad3226544d85eb46374ba85caba4b85085e93629a574a916e6385e8b71525dabe17e2bc6748f08f1baba85848f6142fc57aba172a698a0973fcb0a8608b12e0bf2a54d30a0fa2f5ad2e4ae84b8bf05faee282ba95d5842baa0ade2deaf91e0a91592554d5150b)
(e 0xd22dd7b07d0b29772dc5497a5d8978d28dd5049e85fd1725ea68172b29fe282c184eaeeae889893141051972408978ff1f4b70a31fe1f4a905ba2e3fcbb92f2bc2dc9b2f409d2cc49972af98e16e57ca50d0aca1595cd0b2a657c0a94dc14a85a8a3fc5c9760a92bacb90b286518284b731c42c63c4dd832165b9432bd410578b942c8b0859971721852e48b2f4145594a98faaeaf211628c2f626e57946468b083e98e2e44dc31ca32bcb70ff172a185c84195e85a2e6784685c97a172a682dca51432e4468a19526cc11a5c98a0832e50b05092e1261525c8b731d5f45cdb))
(q 0x4c860c3e8a12bc15e99b1628c62c9730c2ba5199e32c31c18e5059728c504ae97b32ca905d54119d196ae95215d15d674a928c294c36242bc13a3e8ae93263828d491a72de63c6b22c1463e95216528cbd04baba4cc5184e8a530c65d411645741a559428d775747d282d785783e94614128cc718722c61b162822b2ae8bd15d282638c285298e61ace1522922a4c70a3614a12dc16e13a50986af865c9715d33c2be458a92dd43))))))
(j 195
(j 127
(j 112
(q 0x24605747d32c32cb95bc5b82345e5895bcb094d0bcadeae97e518614584b395e2ce30244c7f16f2bca914e6585c85c9466da9614d28d3309309344c1425389332c2849b0b914e28429ccb0a70fa4cc9b27416748ccb12657826c6b13a2de54ca696509d1bc7d1425184c8c694a2a65184e8a51361962c87d12a2e4538bc942918508a324c614c68c6ace5a4b08c4ab60bf54d5d15d2b654d6509d5051322cc7)
(j 175
(q 0xa53024999636c0b71cd831260a12647482d4e91961ea5096e0b72a4a748cbb018629a5948b26c50a465d92e1531fc32d230930fe1425388b3cc2745386730c36c6588b13212a11650986142538e217216722ccb1425b82b6619162dc508a526cc7)
(j 91
(q 0x15d18156d6509d50456d4d15d60c2f22d8c35dc2f44f43d55d29ab397713b2821d291ab65d93308b0cb1862465048b59c13d3a4a0ab62b6a69692ba0a148c24c45a26b39764cc48c979415bd9706a56f2ee4dc9daba0bb59d4d027cf52ec07d3d4bb22c2264598eadb1208d102b2812359cbb4ec6b4c2b165dc39c614bb5954d053acaa496105dace2262265d84da463cc51a76ae889874a4613e6193316519548c8b0ca97748cc756d7b)
(j 84
(e 0x52814291ace5d8e72ee0bb186b3977514a58a6a920bb48c39c39ca29772ed4d56c226654cd89db065dcaf0bb93e30cbb13b39d5d123089af25d4ca99d091b029eab60dd5d44f56732a674c685e99d5e5530a9aeaa4852419cc70bca7657857ace8988f1ce07d3d45ed3b13b59cbb5740bb264528c33063cd672a65a459c63abaa6b121830c6a9a5d8c759ca496f0c32de534c183cc73af69daba0e71231fc4797632c48cc756c0b66382d99628c5bc8b54d97)
(q 0x1fcf326628c56cc30539e62cabc8cb029d653cc59cc32d2a68b3a8a5840cd44d6533a534b4a92578ad863567534a29690ad93e6c56514d524739761963366192309db2e7988994e276c18bb57417a748dfaf22ec39d692c256cbb84ecbc97757431caeaa6c481d14eca597a578458bd1265d8618bd2f663832a5eaf62a663b2eb281f4142b285097956c9f08d29253427c4caba52c8b07d0adaca52cbd3a4bb0538bb5ecaf1530e956cc748c9b)))))
(j 112
(j 99
(j 69
(q 0x15d2de113296b28b290b5bd1709f11e13e574bf54c186b296716f54c538b2a1697855caf1331462165293e2162bc9316e30c97a9a0a9a7ab78b4961292978a9aba15ea6a4612616f4bd230d6a9a29aa9b0211e1535358130d5f)
(e 0x9184a8369422dcb3a9a2165284bc9509530c528c096714a91a7a047a2e4099a1322dc1f43f99615e23c9309311e6182de8595f07f54c979020518ea9198625e5bcaf96e22623c932841b63f8b306b28c30ca712316e2049b13e2be2849314930a5748f14445c29cdb0bb8b348cb71361325cc9313e13e2bc4da160a54bc5b8af12623c2648b93e518b611e0ae95ec1897a4636c31450a16518585772ba16e48d6f14159c5dcc19b357cb30b3aba3024dc604a72445dd8515d1f44798631260c62d4d2be498de4e8b08b096751461491aae13e142c68598a314e30ccd0cd51553059949186b79572c259d3d10b0a155c919832ee17e24650aa659d4d028c811b6668c31114f4366408fab2860cb318b48c534d686a54d42d53037a9a4983988f30c35a2cc618d6a46c5b1a33a316c699518b605c30b35ed5f16530624cbb95318b57c23c1bcbba2628cdb1771ad226a98c344462c5bc89aee57d2357467))
(e 0xaea6e13acb85746f514b0814285a8a658599ce15d444514bb9960cb575230a29968589e86f2c207f5dc5799748c8b8ae8a295e8583e83e89d244574c6891b2e13a859432542548d0950de4448f09d02ca2225e3791e4598618635a11e4eaee07f5dc8594351411e4e8cd6045dd8b36ca35bc48c2a66d82e4cb15d3149f09dafe5388b91e2465794639c63c29d7f09b9451972550b09d29c4dc932c257818c4d8cd286c794d15e57c8f30c24c24c8898627a8b8444c32bc6d97e023d8f27caf98629c5c8a98a295329a6197e1ce578c78c0abe514cb22d5705c88b96611e2cc4d93a3347f13e18a3341fc9d29c2463f8458c085bd2344c7f54c27cb79722bc4f489ac215ea29960af2cce752c1812fd53059c9f54d450cb1ad2746693d5a42f2618a298b5a42bce753533))
(j 137
(e 0x3ccc191713b39cbf8bc95d54c1bd6f1531862ecb3a5e27a4dc56ca4ade1ba2de9eaa60a554c59cc715352c2fea993755d8d091aae5dc2fcbf94b18e5dd532ea5a411e5c8c756c9b17717f54c18e91adeaeb120af594282b3ac22eea4860caf2feae863ab615b505332dc5dc52c63c798db4dc0f322cbd31d652ea2eeb48c594b59c5956f0c711e2fc5dd6f56c3562fc8b32e1962de23cc317e51865a960d99165e82f46f65cc754c594bb89d9412eec58bfaa60c76256f574c516f06dade31e2ec8d1735754516f2ba5dd610cb0a51e663aa616f17e63ab63165fc2bc15ed0bde75c39db35944dd890a354cbb98f55d0b0515bf1860af42d7f09b95e5b8514af1b32e4e7594c1839d450d0aca2dc1e6668dd5a414aa2aae5241bf62cf31bf39d5d2bd3b2ee0d9aca9bb1e05d8f308139d652c215e176b2acea2a5e31e55c28a5793339c888b72fc4bc2bcae8bd12f15e618979e6b297731d7b)
(j 122
(e 0x30c1fc1fca1ade1952eea993e15b30cae96e518ad8c0aae4b82ccc59e62be264db52c2ae2bac495b2ca4f97734e0b95dc5bade5d89b8bb976296b795e08128a5789314a15e4cc2be2bd8b28a246b7b2e28a55caf85c9455358115f2ae5298616f0b3204c789351452851aa66582b6504a3051a8ab2ade5b8a28b794116f30c0beb7aba519b60af4dc55d451450a2b1e36d3759436d6f0cd57c27c4dc9314536d5d2ec17f0c28de57aaea696f17956c12a5bcc359422c4faa618b54c56ca298b535411c10c31412959d0c35e44986694162d5f0db06f1b6618268459764f8bf85d98b3065dd6f2dd5d31d0b)
(e 0xa330c32caf17e1865d899850d6f30cb708f0b31462de5788f2d423cc30c331c5d4a6a6679828cc314e6d8c58afb5a6045d8a518e6e873865ca51ce14a17e7398636ca9030cbb59cb704d9ce1ce2eeb495b2a6548598af14a4a85bcadaca54dad0e70b35bd5d0af31a1522545f8ab95ea6830cbb2de2bd5d3a414d284c317626c4cc5d9662fc1f4ab965169534af3e50b0c7810230caf5dce745d435145a43cc30d97574b282dce715d6b4cb8a551414a24c4598628c6d865cc31b639c5faa610b3ccaf031657857af2798d78f932c73a16a2aae1ce0b99ce3e54d09316e36d5d19a37545085a8ac588f2ed3b)))))
(j 186
(j 153
(e 0x33a066a16c797f0639ea62aa62fe3fd4b10b5bc186a28c72a6625670658e717e31d7716e2eec4ab62a6ae85fc7aaba0a90b76755d2867f96f05ba26b3862cf554c0dd59ca9216a2a821fe2e65dd0b0af3141fe314658c70e72fdc120439c26c336c7aee61862ade7c84f85288593e26e31ec296e798b784d9867c99a04f8c7704c50ff2dc2de4e9533e4a19ba1ce2a65ccb795b22c33a4e9f22e60ff65d6f2b65b839d3731e5dc5b8bb9fec282dcff0f34dc316675772f6c793650cbd0ff26e54c65c65cc533a33e8585796ebb8cb90b16e0c342d9d5bc1774dd970f5352c58cdb0a10b5dcb799b674314a1b5e33e5bd733055d56431463862d5d1f21776cd855645dcf50548d26ccff0a917742d450c556d4d)
(j 165
(k 6 0x1ce12f62cb7830239cbd35aaf98b15250c2be59d4d624ff06358954d1328abc857cff18b1776245fcc544c7a9455042f418e67867ade898a69435142866799a0bd50c32cdd3fc0c736cff57d17)
(j 183
(e 0x32c25c5488f30c504cf0b29fe186ac98b0f3246bb96e15b2b25249d0549e636c3d4b7574314c597a2822ba629bac485e8b2a8a16aad86d99554cbc8a2a82102ac85a8bc986565230b71865644dd7719b44c91aba1655141f261ab2c5a161463cc61862d4518d1173355929219e5dc66cf3574524bd42c574a905288b8c32bacb8bb9172f5593141f21f2cb8c597a5cd5912f525892bcaf85649196e1fea08574a95dc2f45b8ae9ba3d5890aeaca1ea565892826282e55d03f94e294548b70dd284ff2ee0a13fccd1eaaf8a08acaba5e4564a0b1628209d23cc309d34262c182c5ab2ae9ea8598e1231412bc6d9ea14630d7715d15e7fa86282594ac8618caab69185b8dd6245646d94115b30cae98a1fe3822f4ae8f95655f0cd2b20c55655d17a8587a94550cbb)
(e 0x2dc859171a1079b2e42d775745fd83177585370b2a263d4cb9451415e56712f183624282bf8bf42d5308b56c4bc9b889a2e246ae815d67c4ba6e4f89b99e4bcc31772b245caeac21795346695d15939cb9028474b46a6859c9f1d2ae8ae9ce1232be7497a7f8204b2a5e2f2a689ba921fe2ca5dd4559c3fc48ca6a6eae8918919fea185e95d31eac95e2be5144bcf506e8b98a53d52f0a959c32aadaee5643fc5295957cc31772be564a71130b73d42eeb39fe2eeaf9595743a51731d7b))))
(j 96
(j 153
(q 0x54c9e95d18f0aea16bba8a11e1ba4a84d837a4d8ca5e8186bba1631c5b88593e2fc2d25b9fe4e84e85dcff5ec629bac28a18a187faf61372350b3a427c2de18ebba16619ea2ce16f30c578b91fecb9e62ee33ed38c308d2bc6245dcaf4dca98ff39d5d16f1a916f316c898518ebd8738f318ec48618af11ea189b4f559)
(j 174
(e 0xac9890b28ff2eeb396e42c18a235591fe18633c1364f9fe7a830d652ee11aac8ff51459cb28b3a7628611648c658919e62ed673fc2cea2aee32e0cf2e47face35e3fd7762c0ff2ee4c8739776853b306b0891a6e5784f89b0b312327c1acc32dc8587aabe63af62a62867f8858ff186bb81d289af60f32dd971c357c6283a4c311331c3ccaf42c5dab20af42d4515f0c348c13a12e6384799e858c556457cff0f317630c990bb216116618ac89731cb73d56f1110af48c2e5a12a61b657c17b684b91a15dd610db23c36d534ec2766d8479862be638b791315e2de4dc63b2e7987984ea8626c469721862fe9b9ceac8694c885bd9142d590b7ab236d9b0b3ab2d0869439da15ed3b2a60e76857751432c2ecc31232ee19631d5f68415e27c4789b2be618b79961325d88588f13e54c7998eac8918508b9564cf3d557)
(e 0x35a1ce46a2608b44c29c9d94a1e64d97a2de52ca982f54b18eaf9fe0da7a82f4ff1eab285c8aba7609b54cb097a1fe2347a9322758528a05eadea993b16f16f0c4a9655d131852e49d8f55e43fd616341fe5eaca1ea9e8bca8a5a8bd8bb874af6ad8cb8bf874874b1ab7af631d592a62b25ed5f0bb50c2be3787494327c514af11eab86394328a28a468bb85ea76286a99650f557d5715730a50ca995f28ab7af26183fcdd18e54c5dc9d95955c2b262a9626e5bc638af874af66184e8af3e454c216ab863af62162f56f564a5a262a608a2344aab25c84dc2e56f56418651aa631d7714309d5ecc58b92a69d85d94b2be30a5b9433fd8d08d07391a5784dcaf3742a6aba762b25c81966eaf652cff5942c25ec6385bade618ac9432bc5ca7a10b13a186a18b73e45ecdd51517)))
(j 87
(j 183
(j 133
(q 0x17755c3e42b250a2e2c29786192f0811771e67cab26b4a093a099b3a30d592f211ab4861ac266a8a2b21c2408b714533a23c33c564c344c5d91a292505ad594594bd1571235942744a85d8f90c365c8d5645854309515911a7ca8ac686b4b2a8a19e5041863cd452dc316a28ded0832d9716e30c5cc8999e22630ce917330668c65cc76f45cc6f5973cc634bb56466c66cb70c99a34dd595dc19e898bb48d5d)
(e 0x1653cc8b98a4bc574574a95dc3fc1f2e58ceb1e66d591c950426e7ca8a5dc9796e0c35945752305b93332a1864e9f25755912f1792ba2b255cc348cf5091aba16ea08aeab252cff62416566cff0ff2b28b88b866cb9ab261b1e0bb564c0b062ca584a4a5e0c332c5daee1573e4574678ac9867aa462ae52c5947f98357463d450b75645252f1235dcf31892ee1e63d4a5aca524ac8918f51951331865bab29e8524dd0cf3e4798b75145845b94b6b5e10b716555ca48ca866cff16e63d652eea2b56bd857511197564378618618a11068b85096e638509fe2e614e18e204a128ccf012ac4aba5182749e986c0a4613331456573173266b38aeb06083296a294230c60430abca96574aca466582745a8a54f4bc96129613d294294cf17716552ccd0cb564594529590da4f49198e1831bc2e6cbab248d5d45c13d60447ab26196670852cf30bb48d43))
(j 165
(e 0x62c615591590ac9e6c58b299a1e6a68b0a7a5c8ac8a68cd2e47318514d3cc6593a1ce478b095905dd7933d654dc2fea6845d3d5dc30aceab22ee2eebd937594ff0ac98e4dc142b29fe2b25941772caacb9ac58bc9fe5e82f27f825e8bb9ac5aca668b2b5a05e4cd5dd6526e2cac59571772cab3b3a0bd9fe60466aca3165ed59159286c1ac21672ca2ca59cff45cb0a7a0f52b2638c48b38b4a66bd9fe2b29ba9af08bc9411792d20f9266658bb146bd82ce658d08cb5a4c6aee5942cd591262ee519c21591ce598bd976a1a2ea28bf9770bc9e629a5dd671411692e43856733d8b05e8ff2e42e4e159435ec19572e61febba6e2fe5cc1c259aee534b2a8a585ab)
(j 153
(e 0x2042ecff18e28a3fc1bc7f9c214539d0b16e1a57442fd8b4455d5dc19b4dcbb9455757315d55c32c619110dd1c231e5b83cd8b2eeae8c7505671732ae35e2fc19d5ccbb93ac28b997731d8b0e71861860c327466a1618a738b7615370c98b75dcc29fe0cbb3a738bb85dd0b67d7309d1e6c58b91671af26ebb98e09b1c2bb97b3fd5d1730cd1ba39c3749eaf6c7845d7b59c59d811910cb166604e12862ba0772746684e8cd1ceb486591a1f21ceaeb7ace98119d6450b5dd45564063ab2b498118b5e55719110b0b61bc30cbf62c30c2950b15d39c5ba6e030d972a4674b7574708acaf619a2dd693fd77159067d594dc302aca8a858a28c72dc13a31d9d1775158b5cd4d)
(j 171
(e 0x8b92318642c59579063a162b23cc5d99b25c09315d276cb85aa16798ded78575592eeb9824cc32fd8b1653420f34ed2316563c335770518c298d2ba91a76628c2848cf963439c61af6ac82765d9cea1839d3b13b0f95658d0caab2ce89daba1f266a162b223cb2839cc3246c293d0e7574e158410b5655d24610b564cf05955d29a85828cc515d2b250a46070889b2e2eda35945957b63cc31651c2535794dc322bd97315968c216acaba2e6a686855d5942b2aeaee336334858a91591592046bcac9613167c8518c33846758f18ebd8384a19461432ece70a530d7745c63c1e64099a5941ce45c694b2a16d0aba35e292574e72e6bb84dcd797342d4d5e545)
(e 0x2d217745c15942d77246ae9614dc60cb287faba4bca29231455e56719732a2cac7863a9219751463a9a18b31aac845d5958417a7f9595942d2618ff53445c30c1f4f907d2f27999a0f95658d073a2ea687c9491526ea8a9d8635591971720c33164a873b3ac7aca0bd45d61040aca5654550c2ec739450ff18e62d972fe1ad1ceb085ba8abbaba0c7534bc86ad3b0cea46c5aba2ba2ba798bb15d29a619fe19b0ff1ce66d3b2b2aea8a1ce1ab33e618bf17628a658e60e72ec514cb204306514c327432cb90c30c348d8b044c6f32c5f8c31767fa2eb385145b8ff5341eaa697748c5e4384c58f530c39ec5aba088a9a61917346bb842d5d3461fe574c308d5e45cc2ba859b344c6196ea28a289e866daf5745e8cd44c68d77525650c303ea2e5dd452f2575614dd7b)))))
(j 78
(j 213
(e 0xbb86194156c5dd450c508538432c6da1617250cff54c48c85943282b081bcf30ff2dc65860ca090b3843fd8936c1bc918bf11e618bd846a2618670891a161b647861b2ebbaba0bd0973155d0a29468b82e63394a169336c791e5bc23ca996f13b29a37852a465cca312318f23c2767a93e5bc970c59ea27645abe6184ec7a91325c65c4794653830c63d9727c30d6f2be79854d130c3514e715f14d5148997732c44c4ece728a5faae07f13e708930af83f9c2bc81771fd6f2be70a2e6d9130b902263faf2624a907f57c539962d4ff03fd8d226614a2af27985c91339d4b044470aba9e96929255c5755b07fab618932ebb87f9ea1fe70abaa0839c85aee2f2ad8bf97757432c504c317eb3a8a0b4a16a285ccc31ce70830d770c356cff5341867f87090b63c42cbf54d33)
(j 222
(j 153
(e 0xe10cb9a51f2ac995322525771112b2c0888830c9f19d2fcb386186857765d6f564bf888b160ad96ebb9feae818f69c5dd373145dcff0bba6e85ab2c28ab888aba2ba066ce15756f6742eec2b662ee7fab22baadb120e15bc31c65aee18f18f17ebb838461b3ab7ab285a8a1c216e322ae86256f0c8adeaeb3a2deb98b9b0aac8aea862de31cbbacec1818685ae661442c5bd430e719d385732ee16f5dcb75743856703fd5d2de5b98556d410a51c23cc658e71863fc5faa618663c30c5e59f0c51c2bb93e0a13841c25cc6f12e618cb5fc5f85b8e13fd4d)
(j 171
(e 0x898284adb86116116a2845a6e32e18a4b8b997f42dc317f1cc9f18f32e56c858b49f215b2f2c79972164597723c63ca295326e17963c6f09b891b2e6294316942c9f28c1bcac818f384a31bca711e5dd6f30c28c12a3788f09b11e4b98618a25c28c8f45c314c98c318906f063284479c250ca329cdb0a98a29464f84b8708feb79961b63cc5bd230898de8589195d0a31bd7710b22633654cc490b5bd1705081bca35fce11530c4aba70485997564bb8a95bcc331c62415239d8930cbf)
(e 0x22eb985dd7f5745045dcbfaba42d531530b92feaeace08b4bd5b0db0f33122ccb71772b654cc507b2ba196898408658f64189195d08f1731bd172cca0862cb31061534bd1322ce10e122e1853d54142c5243855315d56423d0b06f06f2844bcb715316e3885092342c8b30c3e4574f51fe2b22466186755d28a52430d5b5dc1fc7faa65044dcc28a486daba3781af5dcc58ff16ed6aba246c294931c6b47cb1ac49c228232a30abcaa618645c30cb75643155d01bc2ba3792a6188129c5983796e1fe5dc91953282639c2cb8ac8a2a2e0955654114161418eac8379b60de30d2317e2dd5d42c5754328d6f)))
(j 153
(q 0x9b9fe51463c54d571530e6b799b04791641855cbc91e9b85288b5cc5bc4dcb787caae479731fe18b5cc9f19cc30aea2613e13ed98a9b3aac861a8a16e7f9ce0c30618de8588591744c0e14dcc31e626e85aeeb788b861aee2ba8589f5fc186548b708326cff31c2b2b797709f514a99962f63a42ee5657b1131fece8b99772a659d4539cbf)
(j 165
(k 5 0x314a707f13e13ea285dc509fec29961964b8bc9e617744c2e4db39c25e57cb78cb45cb3)
(j 99
(e 0x70aa63cc918538bc91630d5f1131868b8ae95f15f11e61861afe85830ca15dc3cc59897a261172a618336cff20c166bb8ca9fe918708bb9b689889a162823fc575133cc5b09788f3845b95f216618a087ab121e61fe61abe22625e25e378c0abe618899fe70817c4798685916b781bc2dc6b4e148c5dd0b5746b4991830b30c316685ab22b2918b79fecb87f8379232be3fcc32f2c084d8ca87d30cbc94a070b02af8830e148c65a2e12f1bc7f8f312f2dc564bb91742c0ac92a7097f1bc56cff25e61a26bd8a9842cb719d48c48cbb94e14ea9aba0ff16e27d5d2164bc8b042c919533855d1fe4c8a9af21fe2ee1b67f92f44c1ea44d7f2de85a822ba3fcac85e4ff216a985bccb1b62cd7745d93)
(q 0x8985e85293245c539b6085abecf88593e2b6bf8afade14e14ebf8c0abe2d2614b0a1633a42c2beaeab25156f2b6e198609f2de0de27d8f0acade32a85abe61af62de2a64f95f32c57c42c8b856ccb8b0a164792326e2b64bb1e2a610b23d595bc12e4aabe6189194e09f30c57c65ade29cf30c7a262be619ce458514c317226c8985ece712628a2beb786292656cc322cbf))))))
(j 222
(j 153
(q 0xb49672de42c4f4cb90b0aea16c8830d3719151442d6f0dd63d73070879abab7b1217217231d731fec2863d8560444c2fcc7986b3ab21535a4b982fd0b2de384a18c5aa6ae85bab628ab3a8209b97eb998b17363c604c5aae56d4d)
(j 171
(q 0x2a66396f18f3cc48ccf15339c44cc08b294d3164ec690c7aa65349d92a19754c5656f08f2de16f384bf5945357368c2a64789e8bd2e442c7098e2ca54d8b6545bd4530c1656155914d336a285f8cf54c4dcb496762411338523050986314c48e15656f13b62d5d10b0c362ca98216b99c262cc728a8b87a8d9a8a29a3d58932a63c4dcc58aea8ab28136708d9986c0823cc31ce2fd130679c2c58cb8e151553065b3e63c514bf4ed79)
(e 0x10b5cd5d1735945e4aeace216ad85b8cf0b730c48c0b228a5097e7f8214bf33c634b3172052aa6658b965c3fcb70b907d23cc3384186cb897ab632ea998a1230c36548b97954ca0870ab61f2385590f50c3226798e15758915922605b95d4dcf308d1bc919868582ca919fea18565131792945641f4cb8a53fcb70368ac859a464a8598acb2a52a7a30a30aca9652b26685191316630c45ca1061a2691aba70891860523384574574c35645b8c694a2f50b31c3d4a0891885a26b2833d8f14a2dd450f95643d4ff2ed6f)))
(e 0xa696125e22e63ca6a8a4ec9b830c3a52356cae9673fc2ca39cff26e2e55f0858bb17e89889a8a19ecf8918bb62c2fc1bc85885b364789e9721413d4bb30c54c19ea9b2e09e97e70aca1ea5e55d1761455957b15d0de16e798a99bac4861a8657cff5bc6348985d87f996d18658e122619e5bcff17622673a2e31a15f2f45c8c6857cb3b3ea69962ecff0bd6041962cce13345bcf516f0cb3fd130c69c2a2af2a583fd530ff2f2ad8a9ad25cc62ca9ace998678618c7aa62f2b2a8a28acf863ca98c7a8a57cc31ce9d85ccc32be2fc67b160799963f81bd8f18f39c8f0c31b139c498c792327631e62d65384bf44d57)))))))))
(j 119
(j 166
(q 0x3660af2dd632d2c398b0b726e6057b057ac63d42dd815fc2dc67c62d75302ac9872c62fabfae63165f45f4b9ab260462d872c6ab87f9590aca9661c61d632bc18730d631632bd8f0c38b1946a9a9217554cac9962b258c58d7d55c2dc4dcaf2c662c564c35cd17)
(e 0x30e1635f46044faea768b49630d9996be90231617eb18b79632ea51b1e19754c6bd630bb1810a12ed371a35f463d8b02844195e2ec61a6e5f4c5b2e31d730c32e635e6585797618613730d9763c182674af2dc2eae08b76056f5640c162c27d732de58d5906196309b27d595f557017630d8f17a31ac0a6e302d7ade04d9869bac630aab8b797b30a5d465a962ea68ca5ae60af0c330ec7828d432f5630c885eb2eacade34632cb18c35cc58ca1ad25242ec65866d6f5a54b1495742e6ac84dac617e61cc355d7d07318727c62cc307692e4d8a716330255cc38c39865f85bd592fa16f3fcbeb5a1813fc769595d46056311e65ca354d17))
(j 118
(e 0x1110bf1631962fd1755c32c558f3186b3afa05f8c356ca48618c758d775d458d830a48bbaae638bb8c532c5fcb78bbafa62d1111760d5d061861aba2ba6583155d31c31ca18b72f49f063aee15d32d0b186b78638c31575748f1fe1732ae38462aba5fab206291625c216bb89f1fccb04da162ac2ea4d97709d2eabf93e23c1567084ba163156f1fe638708ba97d314c30e110b57458c65afa31632d7518a5faa621622e42c5598e0a993655c30e4dafe6386398a1222dc574c530c598a48be902574cb27c2ae5dcc523c7f8ac9812c638432d0b2fd4d)
(j 112
(e 0x5256f16f52c514514cb59c27c578bf18731d5704e98631d6304f96f1962ac5b85751130c524ff2741864e8beaae56d870c70c72fc7fac60a30a32fc514be9968b8b71562ae858cb8ff222ae82749ba226195ebb83fd492fa2faa596360c2f2575110bfa222945756f32cc78d99772c631c52459d872c6bf8cbadebe858ca33fc31e459812fa0a15f4aeac65f85742fd6930232ebea2261aa6156142858a990b32c0d22b41fccb2742ae619162dc42c2049d31c42c6197717731d8727c22c2ae4598658cbf0ab06748131cbea161872fa5cd9f26e6195e1872045f9fea682babb85689d30d6f09d27c2856301e4b7aba4e96332c2acff05f55d22cbf0be8a2aba65833a408cbaba8585747b16e146858ab5dc3145dca127cc70a2aba2ba5598607930cf92bd59)
(q 0x9baee29226eaea9a222ac84e98b3e47d15959c13e2fcb487faba1feb185796318b3fcb75343163e4c796eac85587f95e15e798cb09f2fc4444458b2ce5b8c75dd7b0af0c30af15b27cae97d2b23eaf62849b0509fe18e32d172a40f930abe8c72c6a695d08d1e630c5f84e8c127d59314514ba8574445633fd7d0f30f331e55865d5d3fd5950c65d53)))))))))))))
(vacT 156))))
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
(up (j 172
(j 174
(j 96
(j 97
(e 0x74a3e1d227c9b1573bdaf0ef13ecd96d0b9ade03a47390e3291a1ce4e8c88c913a4a8a99ba5b5574d416f2dc23e6e88f92a698c097916f644b99ded38b18cdaf619759465d1f5bd7f025439c8d21d3513a1913424e9de5e55751423cb7839c9d073a6a13a5bd5f28464aae1e21816bcaf91eb18ab8889575bc39d5f0d9324b1b1611a04691643aae15f234c0ac6748bd95f2de59a7a11f58c0f12ec53af6af86bccd93e13a35427cf12faaf8b695eaba7632e05dafa5cd6367c58d5f0c5abe5d4be8beb5e342b999b55c3745cc67d6b47caba662ae19f58ccf5ed43)
(j 137
(q 0x1e2394394cf15739c2ec69abe4fc26a2e6b695f2f61b255cbd91a7286384fa7e52c57c4d86598aab86caf613e5ecd53cc5fc2f6af8abafe4b96307f2e655d4b16d2bce726451c2ee55dbf0c526a34daf39c39d6b13f2dd3314719713d296af9ce2be798be85faf60a739d5f27e9d8cbaa61e62ae738798b194b39d5f16f54d8916f5ac8b)
(j 142
(e 0x578cba963160a762d4b1435f5572de32e50cb6aa60c51b634cb90c299147cd506c95eb7a7e2862746986992aa28a1851cb9173274d305c99ea58cb98e15721c1b69f9570db16e5eca30bda3e6982dcd360455cc727427e52d6516f5cc5796637850ccf18e34c2dc4985998e4a8a198a15633c8d1912e6604ab93a459d2055d3f28e4db0a30a6983554b28e62831cd55b4678c68d1aae514db3dc2da3144897b2ae6a84fd9f1225ecab062c914fcab97b2740fe244315572741fcbd8912ac1225ecc518557cb69aaa58166469635ec254d3514e7)
(j 87
(e 0x16d26c22d4309b2cc778604ab09b3366a86a90a0cf3945ac22c9b1433bc509aac88d210e58c599ce10a1666a93e12a1ca5b8678e70c727cc50e73bc0d2678e550c2ac428cf1ce3156d134286a28b709a9e64f8cb9ce14508a27c73a6a1ce5b8348451424d8c509f50cab05aca3916a18c50b71dc639aa6e8638dd04d9aa1de558c724429c5986a93623c23cc72643c4950ab224bd0d50d50bca6652c6295628a499ce1567b8a304589b3c46a8b90b79165599e16d354b3022ccf3c4394ab32c8d)
(j 92
(j 38
(q 0x22c3a93e04d91655c8d12a3cc7b99e18e09331c9f04696322ccf3a411616c2ed6333cef08d14b3bc11f2dd892862f27793257c1ee46ada2c629658c51a862eeaf862d433bc5e428ca58518c770c9d14b2cc3bd636245e459ada3781fc5cc58d4b3dc9913f17352c32d5714b3dcb18de629b61562da2dcaf94336ce5)
(e 0x1dc458930cb222439a60e915f47c62aee08f06573470c6f1a58909513216b264c5147276c2aa66d86396e18111e70c63847a962769f87785f5572e61bca598a4c9b64f8778789572c6458f702cd1f2ac779110ab594d30888cb06a54b264f76343bd451223263dd5736c0fe6d8b311608b19b16d8d1655ec2ad731734ccd33a436cd9234222284ab9de2ccd5077a862141e8c5855d4335591077a862847491a1433544f8748aba86cd8ab91a4396309f89f11acd93b2cc6446993a13a644275890d30db275111b20e92758109d4ec2ee6d95358c26a27d812cdaf15711121c55c9d166284234599b2222b193b57d3d))
(q 0x37411a268428a1286234dd0772556516526a50c9317932c286799b231628ebd8a59532c6bf8bf97b644bba3e32213a52c3cd9168c644d0b162faa183bc8d5e454d970e928662ccbb36ab86bd3f0b6a7e7985f84f9aa17e728ab97d2c66d9ee57c3169f89f9e63545d8c18c197627e599930f355c2f6a2ac654ce72453b))))))
(j 162
(j 106
(e 0x26c284af18609b18e30c9d1eebd8508619221864e84e98e708cc8b993a47cd30af19730c12245976a19ba27e64c998c310f39c2ed631ee09d0cf3c5bd0cf58c6385b9eebd8bf838b52332684ca93232aa48788d95e43925a4ccae62e65bd492ca2ce64cd9704654b78bc9955fc67af62fe47cbd8665c15cc166e09b25e4b934c0799226795e1a636c1a6d49e61a61e66caf25c865d5730c3c49f9661735ac1367ba765da860af17331cab08b30c32c3ccaf0af30c5b93a1cd684ca92216534c2ac7996b2bc34d792e4ef1f45ec55d6f2fe50c4cc65cd30d318e1a64e8f75ec2ae618d91a61b2599c22aea1b362ee5ec65c698e13645dc5ec5dafe738578bf08713a618bd976ab8bda76d78ea93b5a53d)
(j 108
(e 0x26c508d32cc3cc59972384bc82bccf1432844f44a9c22dc710c316b16365cb716f1995fcbb9810b35cc1f57934c19b2dc618bb16669af61a1734bc8664d089a4a838ac692a9e9c24c85e4b19862c65e4bb0cf2cc2f23e9721164f41864b8fa15e2fc619631c15e439cb3264d30990cf2c64582cc9934c22c69986bd82bc33c57ac62e4599a60b333c4f8c350c950c0b8227e27e0b96a4d3332dd85785c9a6bc8fa1971f5632dce90c0b9a18b2f2d082e57b6041e639d8b2fed48fa18b5ec35e66da15e43ada91a96348d1a909f963235cd64434c5cc51c59ca193f6fce119b0d36fd7b1bf17f6f59706191ae8b222f6c68a18c5981735a10c8ae65fda92554d)
(j 110
(e 0x50c9f2a60f2468cc8cc9121022f634c711c2b486585b90a2ec790b39c2c0b8a18e2f61025b9760d254cd30b9838953604c7384e90739d21d25b87499e1c22dccb054c8b3845b98e10e58cc30c713f1ee55827c34b0233caf09f18e658e25082fc61b32045b025f9ee09d4d4604cb28609d27c6196e26a5f95e23e30221444c9d2fc558429812dc254af34c3821864e9a62dc9a854c5b8c3136e09356641c13a4ccafe302c58c0ace13ab99c209d3849131c99)
(e 0x3221460cf2bcab16e30263b9a18e6589a122468e489fb026841b44c8856642bc63b224a8578c73026453d19119930254c2845999630dcd0cc98e30cc892a1321772a634d813a4c8a7a4e84c84c81668f9811f44a95630cd30bcb026782e617e36d8b2f2e699115331c4d0ccb8a534c892a179714a691a095214734d082cd812554d274e11430bf04595e6789a97b31c4d19934c6053d0a99c2302384b70c70b71c24c9b623e604d3274116309bd05fd91784be8cbb02e681c2c093b2e6e6b3232227c644c09b6093114349a64e89d8778cf1a6275736a4950af1792fa63863b2a05bb8263b0230c58cdb11f0932f6704d3b02302b29a60d369c4f9656647d3a4b9))))
(j 85
(j 87
(j 183
(k 6 0x2d651c384c88d78c58f34fc4f5916245accdb2e5e42e56d4446451f016ed7b123bcb699731c6bd330cbb5ecf8394cb70d490749a63bd73)
(j 197
(q 0x1672765ac45c739675cc5adaf0e752c52d771af4fca385c8468b717a2fcdd186324890b3a9a4ec1a6c48ef4fc5ac9fa86266a3b2210f50c50c7785e9a61e664a9651d651770c764c50c9da1e34c18e6a8e74fc444204c50992fc639730e72d6625814cc43cc3384276535672ee2e647d4b0a351cf7)
(e 0x5ad0f16764c4ccb3a7e52ca384ecc50e52dc3956d1c2c18b3ae617752c18a0e54cd77535731831bd2e6cfa8626621ea1ace2eec9afa32e2cec185f59752cb5848a7e302bb98e2ea64c6294319359c43c4ed6710f50ca381326e8d55ac628384c71a6b3a7e52dbb0c51c218a7481e4999426a8308e118a32c22c5ccef354384698309aa7297243811a7485b9326e83e8508f2264d50b38c21e45098a2d650c4449dace5ccbb8a19867093a0b6943214629893840c71944f93a10a9e84e89a13a629d209f21427c99374214308790da6a992cc834d4b11f16d4fcbb8b6a8e4ed830d359c33c61a8633e644e18df9834fc7bad63122fabb89f07d32c1f4d50cf13234c51cc539c35465a76c98a59775ccf1)))
(j 112
(e 0x3bd732de2d654d1113319752d99060d6f2ce88827449b12b58b59832ceb2a7e2262a6cb96727e27e594b9ad64586a96f0950cf12632c147664a58f2889651f426643cb9b322cab491a5c8b29921962224f56f3024e8595811655ac2de4e96b0852e51109d39d3f34c2742f23e83e942615110896246a54d08894d284950a109e93a658db1662dc4f4d32642e6bb953087a76c49652e41421758513a35221c264d313f2744888794b22c639791f42753d354e516b1772a62cec4b0231221e5b84f9922f659cbf2e654d3b03e97211a508439793545e485594f7)
(j 157
(k 6 0xbf1d24893a3940b59ca658634d530d9719736d0f026ce56242d64d9ce5b53f0b68a9b1227e2fce52e426c234a98b713664d8932e106bd9aa374f7)
(j 137
(k 6 0x9f82925b9d21966298e0b95942e4a396b214354e716b2f46e9a627e13339cc516f34c5cd6d3c433c9f8bbade2d2a3887ad60bba1ec493f26c302879672de9a8245495b4e5)
(j 142
(q 0xc509f98e778bb8b5a7e1de1de9f8a593f314c73a410e534c51aa4fce709910a5a42cc7917b2ca14b595691962d2b997216917d39c6917b64c4fc8f94375447c9314d5cc316a3b0232cc508f93a13ab484eb0212a429921ce2d25c8ef2f4d3052ca6a3e5ccc508f98a6984585a4b916926cdb2f453426c4c98e292cf8a4af633eb9969354f7)
(e 0xc539c4f8275773c5330ef11f4d4c70d51ce8783bc4e98eb78cf888ade3745bcc918b1b75dca1863ae6292b7a3e0ef224b797a17a39d0f34c1865dc5dcef18a748d50ef4fc3cc60474a7a14609321c10eb290a53412647cb28c2bc9d23e8b491a13624c47c612f451c16d111772deb98b4aca1aa5e9de6985cccf03151f33cb9aea4fc54c1f4c48bdaea2651f09311a5357317a698778c51321d45e88d32cf11692f61aa34ca5a3e1aa34cb297a0d318a3e86997a13d34c8560467cbd94b5ccf70d313d624bb9530b7ad2b289e87d32c5a427a42b025e8b78cfaee2fd73394b9))))))
(j 184
(e 0x535a9197644d31a908f644e113d57c3644795319909f9c22bcd931c54c384c730c16e6c8186af8b73644a98e1a9385993a4384578499762dc61953374234af9e2508b68bb8e93742ae6e82153d604eb09f19b2de27c852bc31cc31a918606ca9a70b223027592a6486183653d06c9164684695e02cce16a4d918633263845af209f65caf0d915e31d3d1f40cb384af18e6e9425b4d51530eb050aee5e4c72a6e28a98c7186888444f31de39c6191e38262d75057c699162ed131861b2579aa0a5af23e846a7a254f12f4169714a6b160c5a8e4fcd96543dcdeafa1425f5810d517b057a8e7396f5fc5ec61a3e16915e8fb2e08bb3e326bb97f52ca6ae6d482e6748579aaa594d0cb95e3dcbeaaebc8bc9955b4c5)
(j 74
(j 228
(e 0x1d6648478c91a63144ed89614444dd0c293a708535736a472834d890e12bc72869844b121ce6282bc711a92146651137434ce111d312648709ca4eb16163124a68e2b3233217f664e10e165c1b2ccb020d938585444614276e69851b2ccb121ca2646c8c90991cabd889049b1255c578d9384224bd8e29c2474850d9059b323327586cb0a2bce14458b177302173302758c09a64c8bf8c0ae6a685dd99302888e693b1b2c4b4e5c8b59771813329e8cca9230230a888b59a73065ed492ae47d970a10c098969cb31993148fafe1496657314b14d5cd7d088abe39eab8bba663321a68e989222a582dce14fd8b31c11f34d8d30231639ad38beb5e29634d7f62413270818e889c25c8c50e11d6648d966417f65cc4b361de1326289db12385a305e8e51b24d8c518934c3ac8f8e7276cb8c49c2163385116bd8506cb8e4ec3ad736a553)
(j 239
(e 0x15e3c4679530be9d613a618be99e54d9704c911664315890ea96e222cc96531a1997857d30274afe0b2a965bcaf0b795ed08af8e160418e70828ce16253f2c63c2be8b18a1bc216e9fb1a1ce302364e10e144443d3b6658b05c85c9c22f6172a39b28886485798618e709333a41e2de9636243643c4e709b2be638ef0c73853f0e69c233c648b393f31c2c66c877b02d3864afaa682e4e909d625356441b20cf3c5a1714635d90e53b2b49bd13b66459d8132232e1c2364364af97b62d910d9665110c717a1b21d62d8e510e5c86e8e12743842bc5bd990f34fcd9181394b309d325894f42dc30d5f0e90eb2f6d78d0abe2beccade0cf1bd2c66cb121d66482ece9664f152427c2e54314330c1533149d0c514b624f139c5f433c778e11ca364b914b16f4fd892a61e652cc7594332638f15245f45f56710f62c2fc3ac9d2c63957b4eda9)
(j 250
(e 0x132364c0b8a31a3c4b78e88385c5070b3eafb02c5b9a1530c99b25256f1722de7889d71462c54cafb4616562c5956f1e2cd89db5ee6b1219754c66c5bd971cd292d7b12de8a197731265cb389d9cd1cd624b289e8b913a709d962cb78d7a92d08cb8f10f162413ec495f31c364648c59432e65fc731bd6244d45fd5f31260cbb9432e64f85fccba2250c4ed8917f60452ca1ae670b9acc8c1850cd918e1732d65fc6f15f36419eb591615e6385fcb930ce966432428e2bed1bba326459d228e888cfa9a3422fec68488b59b25a59f0a3a22ccb7626a26acd983173306a18eab1251db7063870972889ed16b342754e91bf534c4b5ec586186cb121893653f5bd91)
(j 212
(q 0x30a5dc69d7b17765c2e66c8cf9775a58b2de5f4ccb8a08f7842765ccb914923c524b298ecc87393b3c4186708b791e54c789433649918b0b339c3ccb5a7e32ea98628c32f66c82e56550c2ee5c8bb18e30ca9ae62f61762e50f27e9d9d21775cc1b25c97369c5ccc70e75f54d)
(j 200
(q 0x1d11d323ee682dc9d9866fd8b0c95f416613a2ccc90eb18e34cb288f973474b91bc2e4d911d11d57c1a68e9e639c9d9160eb12eb1847caf9726996f30ce90b90c7534cc8b28648b94749a8e162cb790a3022fc6e8e517a14633c384bf1666c8bb18e0d92e43ac6e93a5bc534c730d11)
(j 194
(q 0x6c91d0ef1a6758bb9c204fdc56bc34d7d65c2dc5c9ca1dee78758d913f31c1ccd31caaf834cb91e2bd85c95313f31ce126414b69c69d3f31c52c302d3a7e4ecb90d3a9610f52da115f51c9db160abb2ede8e55f469d530509733bc2ca384a130247ca4875a76365970c30f3186d3abecc9d21b254c22cc7153394302de9c21c231c31cdd1b215f364b966511)
(e 0x34e68d5f714ec85c8b36bc31c2ccd313f6bc34e5c8f158c34e68c99745cd0d7ba20d332e32e5ecc6b5e68dcd62ca9865dc569d810795af69dbd0a1b7a30278597078a86c6afa34e2fc57cb718632e30cd32863165cc314758c71e22e43acc9173384134f6943364990af9c211f302e1afe3649d8bfa92276b99430d90c339cb993b11d525a73a42e42e4eb0c71160c72e49d384177384b9365117347142e51135e9eb320d331c31d5f16f5ec6643ad6f1571575ec5eda71811ce7093b0d35958b28634e2c6c584ec87b4ecc96f5cdcd0e718e264324739e230255cb94f5a1)))))))
(j 63
(j 239
(e 0x19158ca59960bf384598a39967b8cf0cb0cf58cd90c0abe51c64cb1a76758728b18cb36432c9f16304f9963e8b18eb1664686c98a3024449d3843dc604eb324166748599b21de5d8f733d991170bba966796b13f070a9659abe15f364594c918a7998e14b31c5fc27c7b8fa708604eb1c26485fca19d639cbd1c115f0cf39d791575fc3ad43314728628bf15e31c2bd433757d02bccf28c598b58e119e51ccb0b71475245255f3ac0b72da579923742da57875abe6c8c53cd6f0cf0eb22633c26c678fa1969e97a0af394c7024caf17f44ce71963024eceb19e628628eb0c52442765e8e719e4d85e95e0a695e6293e18a33ca10bd2642ec39cc50c52f25e91a6c84e84e9d61322bcbd3241892ea5accb2f41f4c98b317a6c85e9921a3604604b333cb93c432c678738cb1753ccd91ba3842e45e44edaf32c5985f8bd33ce519b1c27b86e85f9b22f466c599af0e1284cb0bfb02302599923024ecc53ad53)
(j 228
(j 169
(q 0x22250831c9d312599c20a117f2cceb1c26484c8699926c8b184eb12296698f717f3ac3ad753143dc9a89a9d62c644c6bceb62447421cb30739d64d9a604c98a758a13bcbd0629ee33652c1a62c66c8fa2ae4e9c21a677b123122e6bf9d63125fce505e58113a4cb8a1573dc604b99ca3ad7516d17f3ac678d31b221e1a6bf9ca384850c497a0bf9a63e89d38434cef444b9)
(e 0xa584c9771815d59b0e14443ac4484e8b69c23e826932c48bb86d8eb2749f1775cc8e86984e9c21c22c65cca599b36c9d9ee10213f27c7d10a6c8af97f1812f2cd8c0aee5cce5181336222af86dae618957d3b0b31732f49f3ada717327e1a67b8ef057d3f296c497713e708af94b2e675879a3a2ee296d799b0d7b7e2855f149336b5973664c70638812f4728dd1922ea5343cc9994232e296bb94323c664b193262847d7f0cfa9ab98a599b5e41b634c898b99e6a5879aaecb844ce1afea38708709ce2c65e5894ec3143acdb0c534c6ea864e86d813b65d7336c624cda867b877823e7b9b6629a62761eea68c28c527429a4f8c48bb89f534c71f4e10a593b2f44ecc53ac624e52e57d))
(e 0x16714211f5fcb385fc9f285bb13f2cc6441c13a465234474bb82cc8fafe4ec8d13b5cdcd06c91a21c234b35b4728cd95f2765cc394870cf9c25985fcc49c2e686cada27c7d2e42bc34c9a8e10e91353222697218eb690a648bf8bfb225cc191444645813124ecb9b9a0baa8ec09111674ecb9b825c84f9ba4e86783e93d0c7274bb98938447c6387596e18e579ba1c22c67589f8b71426387097e0cd96e4c95e1c2599b21d61473ad7523a2ee709893242ca4fce10a39c26c93d2e56f0cf0a113e234d913a3021c36049f23e4ec4c9721a6649e21ba364284659c21b2374222509c20e12144d49d324bf06257f3844d4b69925986657f14b312445970e2b2e655731c113d2fe5b4e09662debc94366c199734bcaea332888851990e1134991114f5af2e553)))
(j 52
(j 228
(j 211
(q 0xa98d90ef3543bcc70a194b14b5cc5ccd53dc13a7998134c352b98bcb02778bb99b2be302b99ca08f3943949b364b90e69720ef2e4c55f42f62e66a97618ab185c93f3941362ec619ce8783549b10f2e66d8b998a7ba760d317d314f72920cf2ece730216327e739813651d0bb0c72845c85cc598de30cc49923644f457d3b2f457c39d7f3144f41af26d3d2e46e8c5604eb)
(e 0x2e422cd90d34fc34c629ce2745d86198e1ce0c555ccb2bc31cbd8d328627a615891795b4e51892fe0c50d347d8565c1d6cba8665450cc2b3614d65cc298907598a634c4a86d789d98d1772e660c9d95f67c18adea8632ecd82765e8f718a3959f35e66d895e418a778bb873a9a4ec65cef5ccbd862a86d4afa04e8b9624264539aa30c395c567cca852c9db121a634672abe13b395350bd147354ef1756a5d30d51110eb6253d1756a4890c718928651cd32c60bb39c9d8cf394baaf61831bf624db1571e6cd86daee30243cd48f35ac55cc099e51c1366a8af05cb5ec4a767bb1617923e3125fcf70beb1234ccf65c614bc8a189f1a6cb877afe2fe62b360a133ca184f98a1424cc3acc4a9658cef0d31ce18e34cf747da30b6afe1635fc5fcd5286cbb5218e5d4738739a62ea50c65d892fe758bf9ca1a635434cc51ca58cef6bd53))
(j 212
(e 0x17614335411a6a98a578314dd1aa4e85d9ca3243dc728ef2e4791530628ef2bcd50d53943542bc7598a4e92223e7847854931c3ac7786a9ce0d54ece55a45ecc48d514308f1430fa4d97a28464a920af142a49960c52bc6194371c0cb234b91433542bc62d4b3151f0c49aa13ebd86a98617a6496d19b2d25f427d7b3153b3c458c7283553b0879634ec1ce3ea961e639d3f6246e93627666c4f8bd9ce5a465cbda96628644a5b125d56d13f15e1632e4cf1d61af65cc350cd9)
(j 222
(q 0x3122f2cf8ca98916f3121e2266b396f5ad9f64419f3157909b6457d0a3b862765ad9117d2f273860d7952da31432f22da5f54b69c0c95242f64daf2328e6bca2920c498631d492f45ecc4af208d5e4b91f46e8f08c9122364ca833cef6053d04daf63024f45e9de1723253508d375911932ce5f44ed972ea2f2c4981315af)
(j 226
(e 0x69d815e419b5eccb9af0bd17277935604ca835e7897a1ca6c8c9625e50cdb12312bf8d38f762c316c49a35d42f42f58909d354274c913f36430265d0f5d5af0d1bc2be82e5e119b604d3af217a27e6cb1ae68b484e8c7604dd15f15f3642be6cb122ae7c42746c8c9625af09d31a3bd6909d18e3246c835464bc2d78d78e7abe78b2a9e8f08f114322c6c81e2a1afa32e9db1215f1b2ab8579cebc995073b4e7342be5c8c719e31633c5e4b9735af604c5)
(e 0x2facb8e1b7ed1867d4b17966c3147bb2edb839cba98a73c336db92218a2459f1631ee5d57b69c2447883dcb2b6e2dee1bc221e2e4648c510f1e24e8915d4744d909db2e6fc9eb02d78be95f1431815e4b393f66c27a5cb4e34e2be5c99b5b466cb18b19896bc32c1165d99e365a717733669dcf0639e639d3f05c9aa374679eee6b1a1761ce32c4faf629a6784e86cabe6183257b02e439d7b535d11d527ec4bca15727e57da309113b5eca3b6e12257da77345ec508e913f354dd26c234234b95b42f46e8e54d42e42e4d50b939a4e8bd3bd910d79a72fe6053d31231457c7784fc8d6249ab221921866a8b90c717b1c335e4d935644dd078b5e16b6bda71af70c605914f462bb25b595)))))
(j 211
(e 0x8fa8658ca38bd98b4ec73817f364971462e45acc74fc33ebf8b5a7e69861850853b16302bc9c21b22f2c093b2e50f10f3ad9b1970e15fc27ec599718b382bfa223162fe5999739c3656d09b1a63151f0bd1aaa4a961aa0e12cc628b717a17a619a611134cb90e71ca5d8375111262f430c2e5634ec739d60f32cc6186192627a5e4bd29247cc757c34c34c7b9c2296a98314598c3384c70c317658c7ba761865dc30cc71ce54ceb0eb1a60879aa69a8617f2be33c4f8fa7084454339a7783bd4d14d3ac6a8d32ea3dcc50990b33556d2e573)
(j 212
(k 6 0x17b05daf658c39c8b99b5ccb5b3e2762fa6fd733323c6b188f8dfae6c585cd8b5ac5f4c5b3654d9727e11f5d462cbeb8a1975cd4d5dc704cd97d14d5cc2c6be95347c5f57911f62d7f)
(e 0x2be5acb1983336286b98754e3b12312e783258955c624d53b22262d699870a865ccbdb7ec58624bab2e5cc71d9b16b1571ce30ce115f2ae18e70b127643957b62c57ccb97b17b5b439d8b23e21e47d73355c3030aa9aae4fc3bc8795318ecb88797d2a6bfb36de8b98b1b0a27eb69792fe065cd560d43099614b68b996d5ac47d7f6645ac8e8e70eab426a8e0b367147543644ecc0992755c162460c2245ace170c5ad330d31ca2cc5d8af1ee3ac678c350cb9b7ec5860cdf9c365c29adeae662c6f4c4b0a111312deaf2beb3e12e2fe728d317323e6385fcd34fc5fca395e1922be4e86497f52c4ed7315f58d990d329670c276728e70d3384444eb57c2fe57869a7e33d9b62c5fcab8df9d629647cc72662e67b96354da3))))))))))
(j 181
(j 97
(j 105
(e 0x5796928a16e2bc274568274952bd4532228ae185789563412a9e9455a58f0d90d92bca28ccad2bf89e94d292af81564a84a8b922ccf0bf99e638bf94917f2f46dd8f3bc19c3c4e714931c5eabebd8df84e8ad1af1745e9a708b1d24482b4676441d2a28d50bd2acaf0da999316db8cd3bd8f4cc4d428a738478ab18a28ac58c79263649518f28acc8b099918e4d4af6fc1562bc63d8b2f2315bf5c40e67494352463c304b4a865ecbd17f0a75c428a4a95e15e0d9584a292a28a9ab1e173222a1b3217b1129e9752f46bd496a413aa483b91e1125782254951450cbd3359f0634bd65c9882f688ae218b254d91a535222cbd4f460436465caf2554514518f1165ea6a13d1ba2b4d51e2132748c91b21d25b8bd0dd15a66a92b7850c50d6d0a71352e54d19a29a4e9c208f15e6686a9122e44c8b691119a609de1ce6149a866a925682554315e6e8a184e96f54c274b92f50f)
(j 135
(e 0x28a4a89d0af0b72746645792a28a26a2dc9d304dd15312a6c86c8534c722c2556319a088b326398527458412a9aa8a12ac28a28955c428a4c8274dd2559909931caf3845e82dc9d05b93a70854d3516e609b60c69aa33c8d1962925681bc53af60569aa3658d50cbd0578679825ea6a0458bb13a5e9ce1760ba4594d182679360c926ca68ad31cf1028a5854d2bce11453042ec4e8bd36c31c5b4c113a2bc5e94d3542bcb88b08af5242dc579962ea304bd18518231c3054514d5c4a1334ef)
(j 99
(q 0x1d29a8384cc8c12eacba3e3bc5346bc535753bd7b0d78de19e60afe1de5d59f17114d28a5c4af06fcad3a46e8cf04c95e70a6a1d219e5d433cc113a419360cf22c28575045af2274c10a1334ef55c08347d332fe5b82f66497513aab99957c08edf8b89351a5524b71bf16ec48594c10c14d4ccaf62ac4d4cc97557c6bc6959b0ab1064e8a4abe045b7ad799b2bebc9de37a274cc8de9994d4285713856f)
(j 153
(q 0x22c0e6478a191f22cd909a9ce4e82cd9f08f22c3398226a17a6c89a9e2b784588f3343a439d1f2ec2745cc73982060b32db8cd2ae336b79161353c45cccd2ecef0ef17a2542dc7384c9c21c2748ef1493341327093aa285dd452e639c7305b9b239c7491e0471e64585cca138418245b3208631e799de2f4d506311a31463c27a4c92a708bd2acaf)
(e 0x65c8f15f3047791f0d910e2756f04794529429a6a8b8935514a10bd1825c99e19e1aa7088f16f3bc3bd453343c43555f0c69e2738e188f98d57c1e25e8a19de1e2a4b3e48867878abe39cd90789ce19a7784185e8c791617a30445936788d509506722cab33d7b09d1aa2e22f65e9e22be4ed995a4292bb8bf9ce31e2921424a850916304cf5ed450f10789aa47826cf133c7789d8afac64d44d57562c3bc3bcbd96518267a8aab97612a5c4a48c4b8618267cc6a6a0e926a16ede91665c778e15143bcb894918d08b245350e19c2a29562ee09eade4589511a7485e98a06a942b889528a708584b728a738739deb18284ef0c09ba304778264e92f270a8a14539c8f053571384628ef3543bcf155caf)))))
(j 105
(j 162
(e 0xdc8694af16137acdb1ec68c78c7b1a5bd6513d18f73581074b9a2d25fc67899070ae62bcd52a65943848d3741c208d6bccb7340fa32d6115eb299a17b2fe65dcd36a6046a5651930cd67d7347462c19f50d8f66cb2b1acc85784d8cb1262bcf1055996668b98d286939ce91c203cb725e4b995a6a85fc9b14d29c2ce33d3d2ccd911304691d6d4450d93024d97919a60ae23362de31ebb8b7aa6658cf8dd1822b57307d13a1326e8ad2bc15a609ce9a8d09951a134a8e9990c78af2f211664c9b2b4f10654f1332694c095a2744c9d21660bb1663e85fcb326c5793215e2dc8d3642dca182b49b1762dce905b932579ba04093645c5388b2b42dc9d11a0678f30ad3bc7d734d533549)
(j 169
(k 6 0x18eb78bb96f43c66d8d13560421ec78cdb321a75e4c599b63463dbf19b3bc66d6f0caade334ccb5e998d989989997f6ccb78c796f19ecbb5eb18bb90f2de63d69)
(j 164
(e 0x9f9636a427a374755bc2ac6a8d938633eb789f96f31d9309917a2de998d518e5b85b46eac231d0f0bd17505699ebd93335417a4d8af166468bb83cd333548f0d52745dc14e9f98f5ec11a72a1e4ccab055b5e5e56f3342f43265e82acbd5ecf11891cecc89f9752f6b684cc5b57b354b299a1896f56f4c40e92b4648bd43c5ec6bd331332bc2ad0f63c1a52b5bd1af4f56f17b16eafa2633e18e5fd990c764c6c8364d558cc082f5af19a3ae0f72acc71ce2dc664d54fc29d8f05bb36bf86a8c757d7b0e91325fc648559a567c264d91715ec365655bd1d)
(j 159
(e 0xc488d191354af078a66286878729912bc3dd7b2e4234e118b15e8e82e4bd199034ac262cbd6242acaf17f0bd0992bcc7475810bd05595e2e4668d231a2b45e8c69a55c42e4172385a52f655b0a624608334e10b91de2bc668dd0933858d04cb1a6db32468708668c118d3945e83c8c16143bc708ad1ba335992ac654538c736cd5444384384b70f326c1e64da3a112579b231a1c22e58106c97231cbd09b10e1721c26398d2acb19ca0474996bc6cd9b614ad8d498d59cb685c8d931a29d916645b416e4c9ba3041b26648d2e42bc6cd8d2f42ac538b3143366c699ab08b08c6b22b7aca0d53045684c89b2f42e262d9f16d5d4136c8b1a0c15b4628ad664ab18d0892f435456a1e3166c8558d54ccaf0644ab62c17a62d8d1b20d929d9106294ebd97f3551d0d512a2662dc9d384e7)
(j 158
(e 0x71cc0936352b49635fcb38bdabe2d21562bcf10d558d8f07bb722ee67cc7a660b963c5c45c4d90cf444d5088b8e63af613323c5999f1711ca7485cacec0833d7b31ec98af9a92ee3665c4af8b8b1e304d558db50d2aee6346046bd7f0e957c888d29631eec7af62c617aa18bd9d2604b3b3eb08b389998f5a418f6fd692cecf8cf9671eec08bbb261a5060b4ad4b1e65cafac6c58728c78cb0cb394ab2b63163642bd81254608604c12f444c7091d0c6b2e474af5c56f)
(e 0x2bd8d0dfaee0e10bb95e634b94cc475630cf5ed8f10f266b9855870a665ec635c918288b320c7aee322b19752d2ccaca18f2f65585593330431e78ac60ab635691c31e262d752f41c2e48cd1732e4724af2ca0c6972b28af25443c332579770cc95e2eec6b1e998bb9655a4222cf89b0cf5dd7b2ace50bf8b9b2263c63cb8b16b480d55858f316b8ac65d419a5fd712ee2263658f0bf99f5c4e7222bd8b89616042c25e436426ce7684c8af615e2545c8cd18f2b58d2d218f3725696d316ba8739612eec09caa696f17318d63c5dc5d457857b32c7a662ea739811b91ce2f4c0af65bd35))))))
(j 123
(j 69
(q 0x2ae515732de64c6cd530d509f93b354c519a18a2642865794215e568a71452dc32c9d374f31452ec16e708b799e5985b8cf1720cb95e2e5433546595343c4fc515730c519a798c5aa60cd39421c8f9c25982346a8e14fc5bcaf21e398c99734ecab)
(j 62
(e 0x1c30a754cdb1930b6498cc89a98e15e4d4d997a798578cf2cc3cd5b17b2861b69aa8acd828a6d96e1b64d8cf15e32c2dc7998e15e1b6ab824cdb31c31ccb0f35ec32d456bc4f4cc8af17ab48de36a53452575066a92ab86a8cca86a2ae605099e375431960bd3743945e9965b86585d99e31c930dd19631c5e9361763325c8bd08d26a568276728b1b32524732dc2dc5e9366da1e2de3bc8f83995e6044d416ea49355d5c30c4a92292b793b67c54d0f063a921c2498639e60d7aca639660bd0ef525a518166c52462ce5332c4b3e12687a7e29a1669ead234a176cb86ea6aa284d8f35ecab)
(e 0x2de63ca1953059836d1f50d9b16c1934fcb319368c11f10c8770c189384b31cc354f316f54cab171199166a294927633ea1ae605e9baa18cb0b7aa655a1e1e631c354df9b628a18d13f31ccf8e62bd830db1aa798b2966558384b31e60b71369f957199514639b61e65789f91f3022bc15e9aa8a5ecab66c64cb786582e55736c32cc71bc2dc59af60599229f823e70a7e23ac098e5ecab0dd1aaa2b5e0bd58c54cab1631932ac9305cb062f262d630b954c5e9b62ed0f1455cc99)))
(j 69
(j 101
(q 0xc7b261362ce578c49531cec78c79de9985b8e118a3bc39d1f58c58c21daf11331c3545b8b89456bcaf0cf10ecdade0799aa57857a8a15e3045c857945354cf0e147c3346089d17231cef0cf2a618a799135bd570579c21e2304568e114a1e22f49b39c2e6728f1078a2673a762f244c8f96f2dc514136738d528acb8678b728ac78b28cb9ced396f58d0f)
(j 121
(q 0x54c314514af39c31d8918f1de6aa6619ebd8628628b730415e5b9b2292668cf09e96e5249a98e38eafade31e3bc1aa5e86a829d6d17a3345caa6514c133c31433cb92ca39c0e6628609de6a9452bc62c1bcaf2de18b5e45794d33c1ccc5abe63aae18235430447c9d9b2354b30dd1b25b8b28ab3363545999a0cda66d998e18a26647463b4a332c88a18c98c2b5e999aa11f2dc6286658d50d9b0de9aac48354638b924c8faca34a3bd6f2bd3f)
(j 115
(e 0x6a8c132e878c590f2f6af860830aab8e66295e26618f4ccaf2dc09330462b26057b1e4fcc10c795e4fc6098a99899af616e2f467a1e5588991f04698a0caa8a408f106f354d904692221cc14fc0e14fc4d9b20369aa9fb1a5a411d330664d5385452bcb313f0c54cc33c4fd3b10f2bc608628af16326cd93c43148e93a09118a278568b30ad2dc27eb193613f1ccc52bc13b68c4f57c26ccf08d29a4ed0f3542c60dd6958d18a9f90f2f6b084d458caf37443cd51af13663d7b17b33c304ef514bb)
(q 0x12621e156b785996e57c4d9ca16e26caf9aa15e6e8474ab17218a2665b95e0af2dd1313f21e4d85b9260b32dd5f3a462c5cc286748d517cbb095172438ab9651652acb795e316a98c495f2cab1864c57d6320c8796526c15eb1857cc75ec4f4b1ade5999e16f1aa1532cab791f27e2deaf98e5982e65797b1115bc8796523e166354b2a7e6395670830427e6a96f2bcab09f9c26285598e14a234cd1651566785b8cf26cef))))
(j 153
(e 0x3128b847cb31995dcb711f0c8a7e2bcb682f2879361995bc57a6a15e5ba925cce508f86aa7e4d8c4a2617727a9a8d509d624af0a695e629d206aa7e888c08ccaee578ccae633613a6a95347ce12ac2bc5b46c8af6642acf105b8a4956b785b5890b75dc16e50a9a24d0f0d533226ab78c796f0a69725596e578d7aa6729960e92ee638394b7354bb00fe43b5ea98c709d24c578bb06a99666cb73bc3143043646093f1672bcc50d50a118a5789d384b30af1822ccb705b97a13f2bcc50b715e16662982558b683145b95613a315990b316e314d52bc2ac7894a135375452ec354a99450ef0728fe899e22eccb39c5dc3142f57702f4835dcd92bc17abb8ab3345dc1a4af31c3bd530664d92bc31415e4e98d3a4c7196c48658778a196d1cc5e8cb2bc2bc6698e6a8664204d52bc6c8778af304658bd39cf3)
(j 99
(j 76
(q 0x13d1312f4a29350e91de29a708779e6193514b72bc3846093a23a1ba878a49131e6bd8a4adecc8ab8d28bdb0257d3d2921135ed4d06598d0b760459a7ab79ca17623a136b296e04d8b760ce90d53bc35460cc2aca7084e8d51d2598708b6aca729562da1496246656560cdb1af2be66c314d52ca2bc2bcb73cd3f)
(e 0x514c98cb8cf55c3143ccef26ab786046d8dd4d42f62dce95249d01d24eaf6a48b6a6a13564c3a4ef2f6a2b322ae0e94d43a4cd9360f6778b7aca10f65cb796e1de6a8899935dd490ef0b69729aaa6ba84d4b6aae17926c55cbd95a3bc6e8b70915b4244cd524694b4981181113694604b35bc20c5984da26bda7a7285d8c58af18326c1ca5d9061c24996e18927a27ac99d2374624e509338433264ce91a539460ce15942846a833565384b32ac11f1ccb2b0624cdb06aabe1aa778c50930d7aca5796e79a7e044d7b2cc4d99e2de43d530729361935dc64d6f3bc3bc72a7e1de628a98e51931929f89d384ab1570419c2b795f27e6d8bd96f16f64c5ecc99de57cf329c2dec18e1857b5ec9832ecf89aade33d932ac2de748e12cc5bd532e657d17))
(j 135
(e 0x17a728cd0ef2dc3bcaf0d9055ada286668bd16e728515652bccf0b19360dd0e65b8568dd1612a64d99a0cd2b45cada7285c8bd364db04e9de15a13a4ecb716d183334ab3942ac5b95e19a1367897a6585e8304e533c113182678bd09b334e52ac5b8136498609312de28513394cb09d09d304ef29c3744a86a8cd0a298b2dcdd64c15a2e53f13a6d8468659e25e85e8cd3bc2bc334ef0e7275730af9355cc7794e1651aa3346c8dd1f5432ec0b93944e96e30458caf1de0a69ca658c9182558bb0c109d8ab3946099615e5e82bcd91aa5d9ce0bd2ec5b59913a17a5b46e9821ba2f43554d13f5b4e536c99)
(j 159
(e 0x1567386a8af9e65985c8a197a2da6683998a1b2514b70ab18a106669de578274b08ab89131457c26d57354314b08d55ec34a6aa8a2f657c498b3364e72ec2f41cccd07f19a1ce2e4af8489bd6bcbb67c3165daae17239ccda8a15f23c58cb917626cd936c3bc59859847cb3304e71890e72865996d1c21b25b8ab1de57826c254408bd3141362cd7b0b3624af9b2739760b91fc0b339c7312a1ba728bd304594739af18d57cbb08f1766c9b64c850c5d8729666d81aa398634b695ec98629765989339ca7)
(e 0x2c632c6bce70f335e16ecd865ac6a2844c4f4ab5bc73b1a16632c32c79adeb48678514cf15619e9a8f30f36256f1cee180cb20dc333c55877ac63cc284e767c32c5147789a89e9de558599350e11964183e9132accf1452924d4f35bc73b260d79aa5149b06a8e726c6286ea6a514b79e63226786a91732c5bc1aa79996316499deab867ccf1de07d33c67c77956a18af8788e726c39d3b2cc39c142679e251439ca29de2be2dc778988af8d54eca28af39c99016e28abdaee28ab298933c6d90619a33d5f0cd0cf514ef09d8af29a7882bd3b11a3665b971354b08678b71dea29ce3eac60b1a8a679af0e735e578bdb1e2ee2c6c79dec98df8e71aa1de32c67833c57996728524e711e27a679aac986289914d3c5730c98a6ae67289aaeac58608af1bd18277a8a0991e21aa73b6a2f613b3555f312e198b0cf0594cf6bcef5156355cbb)))))))))
(j 153
(j 115
(j 112
(q 0x59a7a14e0a55c4b35b4534c3040853571234509aa30caf09f0625531532cecc91658cbf04c8812ce5f8c32bceb050916254326459aa0d529a3c98a12a618ccb12558254599990c35f4254b72bc26a18b2549aa9a5798a1666593a16d27a5342857d06104694d62c9112a29a509565f810a509aa156a989d32c2bc2544897e599ca0a2895264579663021ca18b3a495166a686589511f2cd7d274d3)
(j 97
(q 0x2bc6982b4d30b726a6e84a97d3149d022cc52ec46823e459d212a629a61a6609561de1a64d4b18b18d31693157153431469aee29233eadb122c6ab89e982788568d906097313a7782647495a2e6609a6d38748bf5ec29a4aaeea2863cc12f206c97d23d8f0c7916364bf3143c46c8c15b487827439982778b484a88b13a2f51f1a73bc3157d0614c12b50f34d53)
(j 117
(k 6 0x9f05d9ba578bd059c5991e5f59f3144d45b4dd0dd2dc6c873d5316353451d750a69e207f12ad7aa6de98a5f87282b5353745146596e2a65e85b9b213a23cd309d11e1662fc23c4eb1232c2da47aeaa98af3158f)
(j 137
(q 0x3545586a96626a1773c4514c1234cb0d92dc17a33256aee14e0ab5d57766c5cda734c6cd6716319332eb982e624cc5355572ce5782ee728fe2bc2adcf0b9b7eab97e18229a304c51472ae5f8558c12ce9a8116a38ab314315672bc17abb97b2e651c69d6734daf0bd08b15e5f87897b32c09f354af08b1666c96e1821566ea6a13e29a458af08b1666c8c13146342b54d05b8c55348f0ad0b499173c8f182c4847aea156644af34d8f)
(e 0x29a2ecd907799615a9a98206107129a3c98a3327481ccc52dc5f85b9ca33231e31e4597508b1c4dd304314bd1a603998a3045eafa47829a62b160f214d314bb17e3945eafa17a17a449a64e87484698216e6ca8a1de16613a304ef1cc2cc9f0b890214220460cb31cc5349f0a590227cbb07314227cab3141e4408399565b87288134cd52bc1b2514af1820b711cd505e94d1824f98a488568559ca0ef3c45598218215e5e839457ada15648859982469aa05e96d176489aa304b717d06d2ac3c85f45796d1cc4fca990e2a6b19160732bc5592e17a2bc911bd0f16340d527c815b4be9760a58f1095166a9b1a46846ada6098a05591a3129e9822bc15eb697d3145685593f0892bcbd34d31)))))
(j 121
(j 97
(e 0x19719730469cd309709750ccfb0633ead84d4b6b1a6645e4b697d18966434cc4b02ad831553199625693060bd34c77aea18234cccaf635e1debda86c786a8578cf89b27c5b90613e26cab1890eb5d4bf1432ea2bc6297a31c2fc3644e91e13a578a298b5346381124e91e2bcbd34d770b719b18ad38ef06091611f644cb911292d3854da72f4d30c6ab61ded486992a0872ac8b16e1a6332adafa0e94f4be982c48225491495b49a8b70ada9277aeab78d797731e2eacd8ef19b2bc70c7888b0ef31c4d45d4bd62c2f57d6cc5bccf98f32e1aa57ae20eb2746c8af25447c1bcbc98f3bc2ea5ea8627a3753530557)
(j 106
(q 0x9b08b13a7799629c27e4d84d8ef30427e7799a5f83c93f11e08f2b426cbd17e668870cd29a2f6224bd14d0972f4d90ef0f2659726984fcab99a6384085c48130aab8628ef11650d8f1670ccace65d432960d95c55727c0c240826d9727d7714719f1c355d8b0a4a8ec18a3ade2aeb38ab93e11ebb8e60b89de2ae59cbb93e31e45b2e14227c368c50c522c7932caf)
(j 169
(q 0x47c304c497e0b799ab68fe23e5b5970bd2ae31c748c11960eb2fcdd4d43746c8cd0bd32c2de7597731c3649f3141922e589043b12de8cb99631e15666aea31626c21c75ade63da70658bb9125c8b79d608f47c9b2f4d318118e15726ccb0bd34cef)
(j 187
(q 0x16e6493a314314cb3ac274c70cd96e6c8c28bd33416e6c85f98e13e23c604bf3ad750b798e1ba4f9820c0b2226c658893242dc629d23341125e8cc93e286a29ba17a5bc50d4514552c314c7364af11f0cd2de2ac7f15e0fe12a0be5c8bd5bc2045e98b0452acaf0eb16f2bcc765c4f4ba84aa9a23ed3b0219a102de85348113ac885c92a2865d46697a15a2f4669122922f46951f11f5f5a723cd3)
(e 0x15ea28c7afa0cd63ceb18e18218159c156a1b1ebe8a1967514dd1432f6172b68d798a27e55c9b36460cb389d0d999959c59d971af15e6453f31c14d5ed3f2ae31ab39e22ae59d8b2fa1563056f07885798e6c93e16e16e6c8cb0b396f18d3229f9812e4d30bd5f427cc09d6d3812a2f4d31b25c8c89d616f644af2d20d93ac9f63d8905e98118e5c84399212a6c85e8bf3ac1de668c71a73ac55caf0cd21c7b31e1d613617217b2e4a29369f85c8eb63cc587598b5bc439a627e5bc34ceb31c0895bc5b58b1436458f0cd21caf1a455c31cd91ba30619a31d572bc31ceb27d9b)))))
(j 163
(e 0x5b8b697e16e2fca98fe72821c9f3145b4c1055ada2dccd16d3646e8b68ab2bc1560af2acd50bf54ce505595e4f8b786a95eb88be96d664e108f0b697b2e6c5a9a19b5ecb99712ded38cd843826d7b66cbaa7e31e5bc8f18b2de5f4af1a45f4322a2857afa62d4d02bd8f1d2558c796f2dd755dc5cc156bdb2a2f6c28cfada2e6be8408e518f5f45cd71292a685346cd850b997215656ada31ebe9ca375753545d55334c2dc1ed6f06916e578514af16e3325f85b87b5bc5b42957366c8d0cd0e107b324af1a632c2da5297e18b5d4be97a31e2fc5d56f2dd77063d751c22eab6870b265f843adea98b985993a28a57870870afacc8bea86286ba8b99712eab693e75854c5f8a338414a5f8b713e668668628cd66c3149f2bc334146669535d4bd04f95e608d50c51e235466822cd5394ba84f8c51733549d08d304294c08b4b2e5b55318f0c55ccc196f2bccb05e89921c5ccc59263164d8af34cef)
(j 169
(j 119
(q 0xbd5e4cb8758c30d3186cba9214b1b965d6f30265821c4b97516328cbf04497a24c24da734c43cba8cd0c11126986e4c0a1ed39861935f418258dff6bc6bd7532d8f0cd98e09364cb19970eb63ccb0cb3345e4ba93e1366086bccd93a3346099730d57)
(e 0x4d98118d0ad2e45eb4e18926cb684fb2e6a8699570c513634d8930c19a558bf0fe4d44d8b7831a5d4ab15a3c8ba912668624890ab32cb934c4d42ad6d1a6639ca0d32f434ce51991cab69b237424c55847981087224d30c698a2ae9a8638dd5d465cd30c518d11e69b4e619d219a1b2618c79ca1165b42c6ab99a14a7297e1676645dc6651f2decb8445bd09d664a51113122faccb021112ac2225297e7298e09547c1fc28cbf14e14e3cb7614e222c48d908763d970beb12275810448991722558d19b605a734ce10ab86bc8b6f469c63d896644d57527c0c331415a619a6c791e2da59c13e68d5773c5e4b18b192a59c4f9756bc5f45e8c98468ce1964b90e11632c2344a8c612a61aae13a6649f0c35d58f0baafa1891865297513ed78c7b02bb97e196384628d313530c30cc9b2e26a26a61aea31a56cbe8d7a7ac4856c66d7521d6d5bceb))
(j 139
(e 0x524ab9de3743341b25c857956658bb17e2ce2cecb8a1b1e156b9855af65bcd302fab9b3e778d91ba3c42bcab97331c9f6fc324634304cc82351f3c43a58117a5c8bd96326c2e4ef34c2f44a89f3640ef16e659721965589b394156658b79d20bd1a4224e934c34cef0c7364af0664cb1a6e18332889722fa4e8d965c34d81385890e105199752c60c55b5eb789b1351991ca7086393e658708514e109d314384dd32c32c9b0c72acaf05194a182384cb0e9604bf0af1e25d898847cab1d2394b919a0a6972224748dd2acaf0af1763c4bd0b917e2bc319c269aee17227456c31c950579a6a293212a31c5789d62434c56cab98e30418ea48698c14f56f17e12a2ac468ad3325bc708890e6578608d909731c8f3a416d3648f17e0bd2fcd313e7886685e94904ab225ed8134c335570d31e2275733bcc3)
(j 97
(j 187
(q 0x4a8d309518a4e8568d95141b234c952e42741a64eade2bcbd17911e2dc2bcd331c664274cca8a3323325798e14553535063a9ab885798917d4442bd4d19114d69c889892aec092a7082865e9aa36431267cb797a2fcd33c45bccc8a2866cb731caf0a318e11e5d8264c72bcd30c68dd254c116f5d4e9)
(e 0x16e156305895bc3854d2ea1b2a18a48ef17317b50d0f69c34eb78b7ae6cf865c74a8658cb7a3e0a689519ade9162861aaab8ab9895bcaf08b28a13a4a98958c28657989664132254b91aa2ac2549d15e698535a709a93a1692554d62c27450c8f5f462c275495bc173384b1a9a1ba568a68ad50d453ac0b734c6356f14d0a69a6b191e4a9750534b908f2de5588f88f126569a612e26a4793d1ba5d834d3d2f61728f8dd3648b0ad16f4f42dcdd30450c5c41222648b384d5045ae650cab11e579d2027cd51d2bd9892346345e98934c9a8234b18d35c49aa9a55c31a5e8d91af1a647a867886697515e16335466a1e0c156cd31a70d55357310f10f634604bf05c384274d516313a669992ea27a608a484a93d2f4d315b2f25b58d1642e634dcf0cb08b13a758a49a6305b70d30cb3050f0a30d5305571bc332b99750b9a8a708c4ade3325d44e8c132d353bd8f))
(j 91
(e 0x63864c6054d31caf17119705cb2ea690244c27581057a9a4a9a61a6292558284cb2f262c31d4943c0d32f2cda92b78578624a19752acc58baade1892e48f34d8f08f2fce503088893a1dc2e4ad05ca3e4a8ba95e698708c0a1e2bc6994604a8c22344e8a698e5781dcd352413a4aa3e558524c718b2bcbb17e748ba8af13e39e18b624baade11a579a60c793abe8a6b161a6a2823d935bcba97e758598879672ee72872ade0d52263125c8b39752bd3f088a1ebb8a4ade19b11f2044aa7e66459c9d13f5bc2bd77384204535711d2304d90af0af1c29f9ba1495bc35462d9b19b5253f13f43ce531c11a6256f0bf05f92ab7aee2dec79d60d563c604a4ade3365253f3bd83)
(e 0x26c9d3a43a4c10a15d4136c095e63831c9d09a85a57331c4a971332cb8cbb1e29418ea6b020a6b026397e579c229a09d26c2753529aa48e116f15e149624ba8fe34e2dac491a0af2849897926c27ad398931e7085f98f15ea6996728a485e98d2fad386597331a0cb63c1369e96d525893945146e98d27a74831ccb0c0a7ac49c219919963d9707495e5d9490af47c3948f0c79723345797aa18c7832d692bc8f8f10af38428a31ce96054d10f18e604334c78bd13132ce55d4d3))))))))
(j 139
(j 177
(j 105
(q 0xcf11d1855dc4745f44995e73b3e316334708b957c2e5a72de19a2f4708d395372464c6698acb827495065ce90cb9d2c092a5c8788be98ab88668b93954d1b33122ceb496f32e9884a9992ca1b66642f4c365c254cc982312e185f4950ef36c3bcc30bd304bb50c1866c95316127434ab8ade17a78a920c3384bb9970f11c2c78608e15946c8d28f11baa482bcad0ad2cc6c8c139d45)
(e 0x1e20bd14a788a19ca518e10314608a49572f4f11c2519360b3364608584cf0e15fc65c8f0c55bca30cd57c314af92e6d83c4b316f28ab295e09b23a594db07f23a33ca32dc172af8cf2960b9296c49e25d81c2a28c4aa6518bb1b65f80c617e5194a2f4594b73345341265da8a52452419aa49460a365d6552cb999e12e1822f46685f57757cbb0bb0b7ae6594cd28cdb3bc31414a4b8af926608cf17e1c2578678c526c5342bc9d2920c517e78a760509b23757b136a29767385c98b31e1b27382de5b9063bc738b0945384af03c4b095ea18579de5bd730b897e1b218a679e20bf33c142a699a7782757d19a7094657c31ea19491431de57cf11450bd3bc4d8c539cbb02554d2a6524d909b0d9314f119a18a738739b628657cdd25cc3))
(j 165
(j 112
(q 0xaf057ada334cf066966274db04993a14e728a500facb96f54d9913a332275892cc5798e15322c2e2c19732bc284e51533341cabe857b0a15ea293a08d2ca624af14518e4e966658728458e513a63813e4eafa578664c704791a5785c9cab68665711ca28a57985334a319316d31a15e2e5650b354cbb8f217216629cb7aa62e644465aee2ee5784a945594444b996512ac4b2e39cd3)
(j 115
(k 6 0x34c6085e82ed9f314678d907318b136d38664beb3eb982ad9f33c0c51fcab65c304a2aee6985d85d4be969274d357d1d0d30e619e34cab1932e6498be98b326598598c560caf)
(e 0x14a26cb285191e608970be865d43594af0d928c2e45788b0af28cc133c4741365c8b2966cb8558c52bc28c54c499362de57cb315e4798e1721651b25ecb90638b947c888852ad9717d0ab2cacb95e6981725585182ad695946c95e6980cd5ccab2bc2a6bb8af5e4509961a61564d98e15e47855cdb57c2ee595430ad34c0695942848d2acaf33ce50569a614d33c47c5d9a61cc28c47c5e95619e5d8c75ec2cc5d93e5c807d17a254a3166678599b22ec9f17734caf3c415634caf050996292678c529434cbd08b18a2e61565195332c304274a336c2fa635110ad32eb2862996326624bd34cb91490a51b628cb9949196bb85d460aee62cbd1430af5cc66422cb928c9f0a51931795d4a31a6a98e6855d8530415e4f8bb1771a662ccf2b565334ef)))
(j 171
(j 114
(k 6 0xcb27a4ec6d84b8cb0c71724ec224b295e5d92617231c6dae60af33c4b95f0bb15f2e4db50c2de45aa63be4ecbb83f9af17ec98678a698e4a867a8617e6bd530991535e46348d304534609535cca3)
(e 0x518284c3384c70628ef30ce71e214630c6d8dd33433c7785f8e735e1ce2fc6bd8b6cc25c5f8509ced185f8e767c39c5183854522d8f0e170cb79861dec98678d18c50c564ce71de5d8514e132c0ad3c43bc70870b86c585e4a1116738d78e75dc70d6f30c4eca309750dcf2bc29a7784d8e114a638e70d914617b31cc796f30c18631ce13348b09d14328a7797628a0e130d6f2fa5cc1e4dd06198e5bce90a29867395ede861850c28c61b1a67867afa788a295318a658cd15313d15a234c317e39c4d4c73a428a739b21761350872347313a618c73742de5184b91e30a4e85d85149d11e499ce31cdb03c4a2946678db0a35f466833cbf0db20c73b2617d2ec7388b2be618beae614664d533bcc10c10d1aa65f43058b33433c6397d3a45f428ccd17d2ec639b636430cdd17b0a12f6619e20c3284be95339d75))
(j 183
(e 0xe119a474c496536c474b998933c67c67ce132c2ac10ed79de0ab294728cd1c267aee26a3bc524305733c4709862e61c2678594788e533cab0e1b261463bcab09d60c6257332c3c4172679c2598c18398ab4f4525c328a1ba4b877ae66195e1661894442acd7a92c98af89eb0214967dc31492cd832e63022bc2dd4930c385450830c55dd5331c1e2a48c114923a5dcab04aa925c4c30ad182a286bcbeaeea989e82bcd91e2e18e193d5a4524e18af2ac384a98f15c430cc10f109e9b270a8a318788e519a47457834adf98d234385650ab5dc5dd537d458455986177384789535c46082e4f11613841c2b8965292cb8cb986a28f22ca67cc588e8c30ab624b88c14f451d5311d17a335490579ba274668b90ef30545604d3)
(e 0x6e91d2fa0bd3bc67aa62a6b397727a1dea1ad20dfa862ca475475a4af1430778cf5a5536345a4a9b022a65ccbb98e2a619a15e788bb867aa6594e134c73a8a1670c48b9956468cbaee2e661a8623aa38c58cb1b5316b98795340ab65c2ee78b7aa19475d42acb48be8cd57c0f15358f59cbb05ead229ab39ce28e27ab3b0219729232eb38a48d90ad59cbb302bb8e70e762cbf865c8d51d4534d9f0a6afe29aaf945066a860ab1b2a19e218673819a67a8672860ce759c394738baa9aaf813ac18c339d3b2ec0e116ec58c631626c2f45db3e51462ca18a19365156516762423e5c9815dc2ea50d1f1473bc6ea3a19e6695629a11d534a291a0e626c3bd1d51c535890a6b02bbb660889de5d9972be2865e98618213a6194d2ce514e734d7b)))))
(j 188
(j 69
(j 175
(e 0x7243c54d0d9878b36312e4a9a69868cd08cf754e5149033cd5524d347463c8893b6342ecc11430bd197624395436344754958c0e153461b9e0c36cce69a63347287294d634b18a6a3ac08354bd9350d53954d5d41e41e4bb17136416339cbb1c233c6c87999ac586a9ca2ea635611e1392be87286aa761d219ea1986608b98a49e630cc755c4d56f0d318d1b35ecb199e2f62f6cd8d53cc226c58d2af631a5f5a317d31acb9ce0c719e7988713644c9f0c711f18d39cb33854b)
(j 199
(e 0xe7a9a5b4ca862ca6a8639e9dbaa33650d8d14931a189785355bc534c598d1d6292b79ee1e2366a68355a729a6253b0eb292b78a6943635bd03c53b35e5bd8d2da06aa76bdb7a5f5930c6af64d4a6b020c31e6634d50c51af385532923861e62e2da98b6bd4d0e1070b8662cc0a9ac886f43558d43c2edc350c18a9d879879a76d98e48395c36cd431433057d55c1d2da85edb52de698354b099a1a73356f2aee68d9833dcf5ec17e9d8cf2ae7b8cd9cd6054d1931eebe873d716340fa6a8204d52b4354b911d11a6c8e10ab97b5c54d6f44d4de982a28bd887b161e675821c879a621e758f754c386558305350eb34d535bc3bc535af55d75)
(j 171
(e 0xbd8a2ae617ac587b9891710d51892bd4b315af0c70c733c27caf1827782f4a2b7a056a8a3557108f3958d23a292b68c98e532e5157d39c19eb88608d91c2738a2a9261b662e61e65f4304e199e39c5f57365c1c233d7321e1cacbb6609b33da3065cd9a960d9b7aa5b86678bf64c39ca58785cd0b91b2de98d6243946694b18d514e16bd5305d9ce0bd39c7b8e50eb19705fac65d9ce3dcc514517e17e73af60fe514be9c2d78609530d51d630d450304a71766a8c339dbf0a19aa31672861597384b1844db318262d7b43d3b)
(e 0x18b52c1c9354608ab1863c57b28a62d3b0c09755345edbd2fab986353b1732c65357b0af0e158c89a9673865861ae64d433c4386c95e1a63166787995ea287991d2daa48ba94526a61b361c10cb2e6cb8d39755247058134c514be9c22ea44466d495b4292b68c13021826058d4d5535bc38454d0f14331619638466a76bd8d3aea1a654d4b1490749a60e930ce154d6f0cbaa6b1a3e1ce3cc33c3dc634b79932bc758d366c34ccd91f2ca605a705f9d643c6cd631a6304c986a95a73a8a1d62dea28b7b2635eb198154c604c683dc7593e0d53dcbf5ec47c6258d35e5f5634ed67))))
(j 97
(j 177
(q 0xcb8bbaa62fa3ac15f3c5b315f1e260a8617239cad8d90d52b6624f108d3053b2f4a28be8739730de90f6e55369cb082ee33cef1b365c70a8aabae21de2dc6a8a98d50d53c4132879b25e8a28f110f2f4648d96f41aa7797533549)
(e 0xbd26a614355bd1853c457cc70e715f5245254317a6984e9710ab069b4e625a55242bd355bc2be17165d6f28669b1a18f0f14ecbd26a5b43bc32d355bcc104d57b2745bdbd0d38cd29aa49a627660b0218f5ec43ccf95e11d31ae7ade050cad524af6f45bc43d350cd5ecc104d55b2921dec797f0bf286b98739352e2524ad67c635530cd0609d28f8568cd2bc6cade292292c78e75ecd3514276069655432f4a294d0c917ade8a4b0a3661aa13270a8a1423bc1e26286a83cb7a778c75357117a0deb1e5dcef5246f46350f50c724a2a765785e84ecbd26c3c5431532fa614a29de0ef15aa297d2dab8982ab857d4d05eaae2be758304ef1e28782e6c797a66d7b50c50c0cf1f44e8ad3c46ca1e1aa5b8758ef3341bd2acef5bc33464adaa48a9b0a2a6196b797b4d575))
(j 76
(j 198
(q 0xbb15e4d8b70bb50c6d8d318e1a6a585781366595a1aa5da762da1a656a96368558ad5342b45d0cb1c20c25785b8bb36415e329824681aa9d832d3b3c5630f150c12415a699e23654b0f10d51b69d9433dc2965c83f86a95a9d9ca0e752c9d95e08f0af3553b2962943c463a626097a09d8bd36cf71d21ee7081e4c517a2a6c09a611a2f4c117b2de72a6a17752c729630c155c52d3116332e32ea5aa64d585)
(j 142
(k 6 0x1ee13ad28af0d295f34c7baf60d555ca994364c2be614c717a54d811495bc1a5524d31961493a4c70612b45c8a49aaa28a4877aa651563)
(j 166
(k 6 0x578e086393575436c73a8a1731464eaaecf8a294926ac086993b0d329273af61b63841c29daf6524c094b2ae7b82dae4af61d5276bd95a1c25f4b68b915aab855cad604e5)
(e 0x13b7559530a07bb169d8f15ec07ba7658d9526abdb922c62f6af9776943541963dd9530af0862db36944ec491e228658cd90d2a76e48c28c28c29aa9d982ab8b286a961694e48584ab95f75585182a58609955bc4ec65d536041824d8c51c20bf314f709b1c27285d8579921ee6d8c50bd3054303553b13b36c7386d93b304625532f457cc49536141969d9cab187899f0b28bb9cec995f1b965c32c5fce767c15ed9aae2be6d4e51652ae394c17841a67542e5851c23959f0e51576246298564dc90ab90f18517acfbc22aeaf8368c51576145eb9217a60b4aa58189785c10f12f4608e552d6f03eb82a2afa189524182dbaae17d55d9f0d92aec982b46aa921b2e08f28ab1b3156da9ca0af394c152c382bb95f072a76bd9491b31aaab8a4ade305a51a52ae3725254b7256d))))
(j 162
(k 6 0xbb0790534db15a3c9ee15e284ef3345c8274234b95341e4cd3841727b8f1354384699b21350ef1a58d2fa334c1)
(j 165
(e 0xc10e12bc5fce517f34c2cc699135bc18d44c67d7d0ad18249aae66c36630455a262cc69b2e1661c269afe73864c27472b3e2ea3dd6f1ce2decbb366d8bd86999e0e72bcbf9de2da5ecabb3e19e5fd9716d2fab79e631a31a3851129239c6c85e96d2fa334c10739821ce34d4d0b79c23056d73c5b4be888b1a1b35f4e71b2304e50508cd366ab91f5d55f0c58758a4adac9865ce526ac6afe0db9d6cb98b06790f64db30c694264c634cb99ad1aae17566c89989346226cbadea9819ad2bf22da33c18ab68f13ac3957d64c39ac496f37a1651cebe9c91e2c994d7540e56d4d282bce0bc23dc728c15f59330a34a34ad9b160c15b5a155c2ec312de9cd2da788da9aa1a6b78de8559ca30455d855f59f0729111aab68c119f534669b215e17a5c8698f215e788d90798e717434c7395a334c106daae7b852873956284e563577)
(e 0x6c8c790f33dc90d514d3953b0f3276de831ed98d91b51ca31e66cc49a6e4a9a1a68eabe13b6f450d6d143334c10bd2da3126f54934a5f4156f09a50f29a8d909aa2660ade1aa50c4ed8f2fe276af89a9135bd8d055a925ec21e9d96f2a6de8cbafa19b63cbf898adec6b260eb4d45bc1ce3cdcf0e734d4d0b94ec60af6c08bd8d526a2e639cc48d53941eec78c7875a6a878759355fd530334d31d619e87b1e31ecb8698eb57d4318d15302accb5b59b52460adeba836d4d0e79b322668d4d5dc5d4a48499caaf82bc72a92274be9ce2e218ea48b8afa64cf31731954c5531821721ee648af0db334678b98baabe5d833cf11b25e8af8cf3940a32f4cf305430d50e717a578be8d53dc2a6312be8d56cce50f30e539cc14ed57))))))
(j 97
(j 202
(j 177
(q 0xbe878856cf126c2e4788579aa6297a2fecc82e23bc4d9e22ec444749b217a518b795f665a718f0bd5c56118b35e35ec29995fc2be5ecbd55d3d0665b3392c788f8d997aaf99750c55ccc86d5730cd5c561063d994f4664dd3a469cc895aa2850cdd1b23a463d7b2fe1b22866e84597a34a66ac20bb15e489aa35e26ccb8ef54c43cc48ef10f2b42b4d30a11162f45991a7887897157d49)
(e 0x50d8f54d751435141732d2ad9a6286ba84ed6918eafb3e0eb2b64e8a293b0748cf22c4e8ef2ec3325d86a92ea1b1e34e5fca19a613b3ac09756c8b0eb2759914931c1b29e9a6af8a1aeabd863ce4af65fccc8ab0524ccb922ad7b50c2f49a86ccb8af6cc8bd9a6af89db0232e63caf97126aba81d6ba8ba8ef28c5d49d11634cc6b1e26abf98154c5fc5fc56ae658465d435150f0bd18f1cf2f53d08b18e34c28c639751a6a98bd2ac18ecc8d31991a69a97556c1bd4f48b15e27a699352eab8866c9a95e13a69a8ab785bc50db33925e8e49813da6e81e25eaf66046bd6f4f42f69e9356142e64382f4d52e630a6fd532742f57d0bd5bdbd1491351c24ea8a1b221ca9ae218f50c2865ea7606e93e2f49d11e17a7884e98e5bd3529209915a9aa8a37a1d29aae2578734b089d50c17a438a9b1e3244ea6a0cb4d5c12e20f165d495d557))
(j 177
(j 94
(k 6 0xa18be8d30d331ea18be96f57cef16139c39c9e834ca31d677aa652454c304e74ec5f4608bb82ecd557c778b09a69e87799754c4c433c5f94257d4919708b1a62be6c91e3bc3045195733d431912bcf1)
(e 0xd51720e129218a2dc70ae2c785b8936bc13c5c4bb57c8f1972b6378afafe1712be9e9451a52bea4ade18134cad96f15b3acbf13b0c7a76c286958f18f6bd49153292ab8276c4b0a13d3059914955d5f1752be54d6f15f2921a71c29eb1e1cf0f165d8f23e6cd4d0d99a6385450e132ea9ae2458514514a32ae28ab09310c14f58f34e13d5fd9902bd9753428a6697d66437ab8a7abb865c499a61975c4a354c6655f17f2a627ac78ababec29de18a0cf3154d0e1324534b48a33a4608a685f99215e23ebe9c23746093a1771773bcbb2fe0e127423c77976c7862ab61b22eccf58412e57ce91c20e11d2b48a69466989e8c88cf9c2c795f2ae758508c585fb4e3aaaf977534d90889652aebb85db1e2fa8fa8628631474823ceb3853b2e463c4f5a72beb78b98af1ba2866c82dd3b0b708f32e2fe5d9a61a657b1e2e634d771a725ce9177385450bf0a333c8f833d7d62434c609de31acb96f54c95))
(j 171
(e 0x2f6694705892fe34ac084a9bf5bd3d07092aa68b78d28daaf65bdd333e535351311bf1329e8b092ac28bd8a68509ba75a8a17a66866ccf047bae26a385c318b386cdb1e39c514c796119b5bc508c098529abb85b4b7b1e30abb8e76fde10d50bd3c4a29654ecaf0c70b891615eb7b1e1de444614d527415e116daae23221b2b8a8aa6b7a27a2865e9852be13627a779450bd97aa193a5c433c6d8274b7b1e6ea6a2761764d8ef0bb50c22c4689d4d44ec39d8d34ab688a27612a9e89e8dd4d4b6943324c109d13557ca984e949286c78e08bd2e261431ec6aa62dea49421352843c57153436ae095317153426d4933575)
(e 0x5fca184e8af5142fa4ecbfa7a2bea685dc5e9a6a185cd8f0cca861b265cb8a9a23ebe9815dd4567c2b67580bd6d5772becfa86ba8c697d2e62fa6357f2da2ee0e1372c5ac21776ec2dcafb323766988a32412a888cf8eb302cc8af17a32c9d0deb7673c316e7ac2c7a7a1c218134dc1060ae2cb8e09715fc1c2c78b8b4ab0a8a18234c2f5610c11d2514af4d422c734a15d43ac604ba8d397f2eacb98f34c63c37ac7aead285e8579d23c475a6a34aaf855adaa4ade17527c34cef18e1453ac27599182bf85d89f0ab1a667a8629a1d62b667cd352439e5d4608d327412e459e2738534d931c32267d4d18eb986089d1d69dabe060a7ad28699920cca229e87797a4e8b9a6a08b18ecc8af9a6275495bd7b))))
(j 162
(q 0x2f66445c4cc935166b985cc7d0509b21c24c8b8859af66aa7a17631c6a8af374354cd7040e12ae6e8cd5ccc88332709353757f47c3345cd1f5842e28f8bfa924d4ad0f0a7a5f431e9e8dd18f2b57114727e585990489ba9ab162e619a5edbf2a632e5ec9fb3631eb08c9867af6b29691995f543)
(j 184
(q 0x2f65bc51c7baae1a615770cdb4fc4fc698f11d6af81b69aaae2de9e8639572be3c53f66c5bc57cd92922daab83855f1e20d3384d94fc34cbd86ca7e1b23c466aaea39aa2f628eba8524d92c25f478aae1752f6a39a615e34d3f39c1c23dd572ea5a553)
(j 85
(k 6 0x989eec797554c2ec1eec7a760e550d975ec2a6b48cd8c0aca39d7b51c19b2ca698e70e74ed7b4fc6048986653154c34c40a7a28e5e8a38a9a2662ce50b9aa69a8c9831d8b10e699134fd6f)
(j 217
(e 0x18521ea994719f286af844cd50f113b354e732613a1ca9d89e9a6bf839c699e20853acb91aaa387b8e56257b14309aa1e1d6a1b1e31abf839ca99d667d470789cebd8a1abeba8bd81a6bdb167381b27390f2cc43c6d98f0e72dca39a6bf8354e7191604166c098b5841ce66d8161463d750b306a96e69af6afa7e1ee78454dbd1bd1eebe8c597d5d44ec3cd4303cd7b3029e84f98a4e8bf97d153286b9b7a3161d6a1961262ba89e8b4a867b889a7e5e82f5530c73645d4569e237454ccd1732da5d4d50cd585490c08dd18ab08b093a0db3dd8b04eae63dd530cf3c454c78aea9a8be89a86da761d6a3b1608d5b42e4ad0ad6353117d2841d69d89309d8cd1d65e84e97231e5d9b633d4339557)
(j 228
(e 0x33654ca3835475a7663c7986aa8ebd866d7b6040e526427c851aa276c49755eccfabe31e57c9d8274e550d69078b120e166d8b0f127c1436f59b2eabe85e89d16d5d466aa615e5d4e755c36c4f863abe0f118eafb121752daaf97f35418ab69ce9f86d8f32763c447ca18778b99d65c8af9473c463b362be1ee3acb91472becc89d875a86be8af9e24f8c986c8c53c447c6293a7385cd5715764ccb84389d2eabfaa63f813a3dc4ed3f5ecc482746aaf63bd7313f57cbd05cc5ed5f2d24fcd56d42f65e9e22d227ebdb161bd55cbdafa2d2a9b0a2e639a4f4568dd19abd866adaa48524bd2a61aaa186aadaba87895718b2f6b98b9b0231654d754d469)
(q 0x5241e2a4af657c32451c44ce70e74ec79af617b4eca393f16f0e74fc57b366283ad131e65d55f1531ee28c5793f3bcbd16f18166c54d752be9a8cd89f0ba97355c525810e55a553056a92788729495842ea395470e557c79872aa6b7863470abe51ca98898f334654d6f17f2dec9873d4719b2a6b7ae6cc82de9fb36226af8cd9e62f62beab9ce0eb2cc3acf315744d4715f0b95ed3b19317f3125d56f1315a55377c7f))))))))))))
(j 164
(j 162
(j 154
(e 0x1ce33661d9d0853bc39c32c4f95e1ce30cd30d336c2bcf72b42841992b4156c3b62a1ada33637261c13631d871a62bd9b5b4bd843c678af52cc799b1876057705fd8119e4d8c315eb5b3a19d5ad9505795a2857117717755cad96b2de1620c35fcbd9772de5adcd030d375dcbd95b0cf5ac67d6f0eb15ec7b3a3e832a5793263c58a8602ecc332628d772f6356b796b6742bc61a864eac26e8302ce9ce15a0fa34c59856af2738f75b4b5011f584ce96233a5488d32c52cb999e0cd8fa5ad610af214d319d2c268ada78817b63c5ecb130c1bd284c35c433a588bfae2b58589611715ad9537430e5d8c70cb98e33d532d62bc2a666cbbab65acd35e4e9)
(j 169
(j 161
(k 6 0x16f06657363ccdada5dcc383ac6987b9661666db0e64c1ee698eb5dd690d30d33a42e611ec398634cb69b218f2de6998712e3dcd50a523a6882dae88e6aca102ca95a32a6a8b48a31a761d9d33579)
(j 119
(e 0x16d16d67424c25ce71931935e4d32b45282b5ad16306195ac78bb9872759d17f16361d711630c3b3ab485dd6964c474a165418e56aca2fe262cb98f0c730d6d01e51d2d464c5aada33a6549d063a3a30ca15e4d506395218e52861ada1a65c430269b3a31c64d79474d1026cd318724c274ab0d32fc5296a091136b598e18e09b2d4d34cc2ca588d516a2f21a628d8f0a958cad16329431ca130ce916516b5b40f2dcaf265463c734689b635eb58c7833c6d952bc8cc99331eb6833ca96bc8f061ad62c4408a5284ad1b3067af215a479a61976bc34d7913a3dcc3ad60d10cb2a57936db1061854902b4832c9f186c38b105bda716f224d30b143c3cc61b0eb582a44e9a60cb63c618ba205b30831872a41a2bb8c30bc9776e4705872963e95a6d852d6d056a96bc8bcb0e274a5674cd)
(j 105
(e 0x5e43ac6b4ce856aca6188eaf20c32c44c8eb10ec085a4f315621ccd63c1b2354a716515a2a44e9865e4354cd36c344618c9ad61792b42ccbc9aa1ba354354cd6758f5b415b64d9b0db1b109b3a473a1e5acbfb0e2e66785957f08eafe67466af2d78b686bd7932a5c5872e65fcc0b4e33219a6757916b23ec98b8887af2c38c3973605770438439627585a45fd6325c23cbcb0e2f26748b21e61821cdb3358f6cc33c0e95bc8719eb58679871a71121b2b29024d843b1e04ccb121d8f3ac3a4478cf16f0972dec78de47cc30990b8952748dd02c6b899369ce92b413a558b3354689b60ad36c61d6b33597)
(q 0xbb96b674c783acad0d947436ccd5e415763c22ccf5e4bf9876544f4b19875c42fe604529992f21a26d96b2b46accc83ad991ee0f1336e88cbb72bc8cdb025fdb30cd186344db2d6ce83dcf108b1e2688dd0689ee6db621b90335636e59d2a58f17f1165ac638f716f1ee31cdb1992c63dd8f3556d))))
(j 157
(j 161
(k 6 0x5bb5e7baee64c2bcbc8bbb3e21e5dd9758c5dc30d9f5cc2d66a8bb8d52dc668618d53c45a4e90b59aa7982dd690cd684bb9d617616b2ecb1b3e6db0e33e05b99a7ba3ebd88786d8d558d8f)
(j 182
(q 0x5e43cccd1a21866e817b684d923ef68dd2641b66685e4e71ee688dd6c458c5ed9313f0bcb4a6c58715ebf9733361eebb89f9795ac58c5d8b59eec79aa0f31b61765b85fcf32bc5dc58d873dcd503c96e2c4549d62d6788739870b73dcd118713f0af5fc9b05b8bb4fc8797f5ac61d8f1872d62fed098f58c2fed09631b95aca93759d)
(e 0x36468ac6196344ad19a2c615eb58caae6342bcaba30e21e3dc9fad610f2d619a9f87bb5ec3830e758f219a9f84095ebfaca1793ac7bad217f17f674c987bad6b2874b2a1aa2feca9a15e4c7ac610f19521e738659d661c7baf2195342b186856361cbcaba1d758c32a6bd63356bb8bbb2616621eb1b0e33a3a41d2b19ab30cc986696628d7f595972dc4fc674bf9a12d6335790e713f13f69c1ee5f93f6bc6751f0eb64c356758bb5fcb70d11ba365a10f31ee1ce5fcbb5ad650b71c51a2d0861cd791f2dcbb8618d16859d0eb0bb16e5e59d2fec78bfad6b487b8eb1b21763ac8f8c39ee5b96b5757b)))
(j 181
(j 116
(j 105
(e 0x9b186c38cf27e31eb782745689e96ac088e85495ab886185aba6b4875c30d3d61c5c5970b563c1ce63d87654679161b15bc9f8cc9690d295a375b161d657ac58c58caf0d796532e57b0e3022cab4ade34e678438c307361c37a999632bc59430da75bd7f0b2afe61c2bd814fcb70e715d2d45882dcb137419e57857aca6942ac4c8db19e2c49b2b50f08b16f0e65b9130b513f17665ce71564d84d85bafe5bcc30bf93667af630216a5bd6902dd6f5a5a50b28b55a5971652f61a5594adb0e5dd950bb9520fa588ad33d93)
(e 0x5784c8cf2ec2ac6d98e17933db90c715e618b116323ab884cd3f1e604f49b4fcbb39c2a4c316309b22ccf5ec2d430c22ca113a1864986196226cc704e88b186639561e615624cc716515d2d4c32bc30cbb0a50c32a4db050ac6176458c733cef0b31761de618bd90f33c1167984599530c58ccf2bd430c98b88c74cc5a90f61c33c2864cc61b0e2a9761873bc878cf0cf0c361d6f22c23a4c8b11ba36c26624da72ec9d1972fe3bc6796f21eb1861daf2de11d31c5c4dd19e2e2618b16f431c30c6f06f354b518721e2ec6956f0dd58d652bc1aa578bd9b22f65fcbb4fcb7))
(j 120
(e 0x1a56bc35e738b35ec196738579a6bc80f750c32cef6e5691796545485e4d516939c5884598669858b02ce864c5c4ef6541862bcd35a461d436b4ad061d7b5c434d8f17165c6b43646a8d48e2b261b165c8b34d7134ad78cb865cc9ae2d7b2a1a616259b021c55ecca9420dcaee6987bafe32ec3861af60b13bcbdac20b334c77b02cea7a32e32a33c654c35eca1aba0cf50c31e08b23457b7e6a4d5196352698c799edc8372cd9a533cbfb3a1ee43d7919b5c56d)
(j 119
(j 104
(q 0x5788e94a6585b8cf23c498568b134c3268e95d2ac18e5696130c11e2bc6aa3a11d2a4214af1f45285b87d11e668549a52d218e2dabb91e56b3a152334ce8458af0bb15e30c7b8d35dc4295a18eb6af218623a33452ac22145a4ca96230e3dc654d35dd43)
(j 106
(e 0xc30b132c32d730cb1860a116d5c4c30a1162658b18b19166649b4cc5cc488a10932e63c95e1561e65789b4fcb50b51864e8498c31361e626e274c32445dc5b95e1862059931c18e45830d874cc9f861861ae65799a06f58c2dcdb0af2aca19ee162058b0eb19a518e5e49b04db265382c4870b126c449561266182d24d962162204b50b4962558499864e8c988f1931368e83c9865685a8b10d216a3c95e06d91e33c23cc31165684d9621b64e830c8929c5ccaf334d3)
(e 0x2dc2bc589e6162698528348cb34e548d39221a726c81031cc3196d38d399e50879a7e0b75a47985baca30e1a4249864485d8d319630250962ce8b288f1e60fa61830cb10c620430c7b0cb21c5c4a50bb33ca1034cd08c78f323d775a430e30ebbb72b68c38798811223eaca0f25b4b104498658cc0942ce833c832661771e443ca10bbac63498619e698f30c714a36c79ae6bc85cd771652c4674799775a45dd7950cad1431e611e6786994e1432c46796a0d20d247853a8606b224af30d61)))
(j 115
(e 0x568b32d4bd85aada15a166b695e0b1afe23d7717f5845dcad2d26985b85795227e30c174509520af186ce96e15ab69766e85d85d8d113f22caf0b285996a2dcaf0b295e5d84c4bb17f16657a7eb685d93f5ec0fa5689f9360b32d4af04588f2b42bc9f84d99ec98bb96e4089f8af27464c2d4598de16a478af26433c21d9f09b4fc57962699aa054916618b316e19e19e4d9761632dc1665d9369f8bc99d04fc9b2046896e2a4af0a917f26434a4c81f4b5354bc94e15e30c9507318f5845796630e34ecf8b18b335ebf8d7a7e5e49b34cd9)
(j 110
(q 0x13624c2c64d843c9b19a5bb3a15a26c224cd09b1560792c4b70b13347d34c2de6d8cf50c2c6ce8bb97350c5ccab2bc16ed284d8c317b2c4d3021c4d9620f25b8b798669822cb71366c8694ad15666b3a0d319ace95216e116b695e0b734c12a2a4b72bc1165798618f2bcb799a2f667a867986049316550ca1)
(e 0x11250c7f05dc8f2b4449a61125b865936234cd05b8db58cb985699d2f219e4d8538b70ad33ccd34c264bc8b1b0e5cd6d0ad16e30e5786999ea19aa0d310e33c34c8f186568a515e0af4fc679362cc0c32b4d30812bc11630c6784595e568459566684c98e27e599aa0cf34c5c53f0cf2bca90cb15a0cf22c638af09b19e2f6b78af31e699aa5884684d8cf5ec33c63c4089b16657a860c79162c44c8669026a8568cd1365edaf0cd50c5b45bccd5e4d32d42a4578d797b6ec29d8f0b718e09b186ce9a60d5165674d32bda50d323c31c578c984cb3a26cd3199335790b72cc18e59859b1e1665786aaf2b684cd8f2de1862bd8713f2cd43364f3))))))
(j 178
(j 109
(q 0x911870b78f26985d8d358cc305193230c61c58cc35b40f226c990c78f2619a62ee5bcc7a866e85b434a5bcb719631c5b4c316d27e5d8fa4c850c99234d905b4b334c568970699326387b922226244bb0569a62ecc335430e488ad0791a64fc891ab19d15ab1856ade1de34d8730c29d7905d84895ab18448ad34d173341322b4d306191d34c2dccd6942b5432da0cd5dca585dd9d19d334910b099a448853bcd1)
(j 91
(e 0x16f037656da53cdbf1a50e91d630d6f66cb1b0e336336c38e75ec3ccbd81b27999b5bd870f34fca186682ec234d939da758c3ac374d31e61a2a19790d79a261c61ac62c66c8758d94dd7768434a64d5b28606999758ce769c8b89b96316350cc9aeeeb85ec2f269afe0bd9a62cc6cb2a9f85c4b50b51b2bc8879a2b1858d1d1635b46eb0e7385ed5b0cd1b261d3f3cc33a1aa3bc66af23456326e61d776cc0e716a3cc42b3a8e82d4ef3440b53cc0811f4993acd95b439c5785797734c7b95a09f1a64c89505c47934c30cbb0d32bcad3a41dea18d303799d2da57ac644c58c699866a8439a31e615ed98bd86ecd35bcc30af1a6c994319d1863a5630e708b1611d23c9862de538a1286759ba16213ebb82b4af3bc6c8759ee33a6e81a66195a7987b9aa1776543cd87186345613358f)
(e 0xf30b6a96c3861cf35fc931862fe05d93f3546c91a35a704b0afec3861cb50af3445d9de16108d52c6ed6361c5c42057f65469cd88d6afeb9830ed3b26bc9a61793645a8d11bf61c4fcd35ece70f70d13bc758559a61762f2698699a273aee15615630c5dcb78588569aab1a2e778dd1d618727e58cbd9aa12a0d15b4ae9320f227e458bb8c315e6895a6985ed63374e705998709b4fcbf85e4509762cd6339c34d1706756339d770d3286619b2091674244ad2da2de61cd9162374669e6d0815e3dc79ada6a8d90bb2da6e8758af1860bd8d8b2a5696939cd10f32c210a1763e8dd674d919322630cd50bc95a2645a8c39ba748cd34c4fc748474e919a698799b217b30c5d9ba0bbb5e5cc6998675a860b54745b45b4af3542bc678871562446a8698d130cad0589a67485d858c579628b8cc9863cccd3bd8f)))
(j 142
(e 0xe2877aae6843546e8698caa8653877a2e32a32a2c6cc9aa5a869823daf0c7b0ece9de68ac233a714c38b182d5633bd170db655690d30d913a264e905d8d09632ddcd3543bcd1074b8223e3a59736d5d1733261e66ccb99a13346886a8db1b96cd6316f0e70a533c6e4b71b6b1b2e32e32a6e466ac61d258c58c991a25b85bab66986d8cf2c6a1af222e61c6cc5e51702f28b9de1a26d86e9ce56836d79179654d51793a5a71930c9b4a6a8d19d2c7ac630ebf86956f2e6d882d4f31ce30c5298f0738db65c31ebd9d2548668bb8508d8af26695a2f21e4d89aa18e31e619d277aae36a36a3a4ef58571)
(q 0x2de55c65d6319318606cb0eb08c39973266aac666c61c61afe0b339c778db2f21b6b1815a5846ab662acaf64d4b5b461c5e5633346e815ec99a619ec78b698616133ca50c31630cf52d970a584dac63a9a60ab2bc698b196965d9339c31e69869cd31966a86a96a0a52d22d2b695e688d79371a119617632cdb52c36236c36d9d2ed870a52bc2b46a8db34ccd3bd77)))))))
(j 117
(j 183
(j 97
(j 195
(q 0x1851bf674ba98954c474b194334a3bcb6b061deb281929e96119d2c2dfb025b53509ab3616d595832dc1631deb2b4a34c595892863029a86ecb0acab6b1e17a31e8e85ab0211d6ac9eac258cb6abe2ea15ea18b70e0a22594ef17527a23d890bd19d374584dda7a16ad683e9961d2dea6a57c674a19795b577)
(e 0x6b5814d45d45d4c0a6aa98b1abe222ae89e9a50b765cbd95f03988f5954311d08f594d31850b360498a6a17765c6855f2862eec4aba4a8c182fc334b29a6b485945bb2e34c77888af6625af26ebb8275972da5e45b56566c2f64e89baca60d8f1ef32e60cc499b4745d465ca90a96246bc6247734c5a4cdada1a64442fca53bd531ab1a158c6c8b197a17a6989898118f58c6957c2becc8578c91a6c0854dbf2ee1b16055f6ac35ebb9833362ee65aea1af5dc2f55f67c35ebb98f2a667dbd05e98354c2f55f4c432431cdd5b5356746048e8a9b7a2ee2be54d81153112479a617708f382c79a61a6cb8458d35ec9a88e93157da317718f594a9aea2a65d4dea6634657d63066aee2beb191d1536f5795c434c5c4c7a3a3566055f2c61794d46755f5dd5b))
(j 109
(q 0xbf3241a41cd792b40febb8c0af25eb3a34a6e8568891eed687b9875b42cc244b696eb282dcbd19a2ee4d4604df877aeea98a99794742055f0778bd5dd4361c23d6529c2c65b55f0e91b232e6e8c71bd2fc2fcc915f2f5770c91b22865ea3a1970b74dc6397a3642ccc95955d)
(j 121
(e 0xb6992568a999a2be5e85b8bd19a8e8648a919631c3dcbd5dc57c1929ab0211e3dc1f423ccd34c50caf5dc33463cd30b719a31e69af28e822cb715e19a548439a6b696a2da2a633a5b57716d2eeaf831d6d1a6b28af98f4749906f18e32c5f8af08f34c2be8e965073286b696e11ebb96a1a61426e8b28dd2dc204458c72f4a761c50cc48d31692dc1ba9ab022ee2a66999a1ba28666b520cd16e31c65aea33a458bb8ceaa633aa39a661d6d4cc2dc1b25b8bd192bb8d795f51c3243248f5943642f5a14755d)
(e 0x2d4ae84ccbd1333245289916a5f89997332c604588a529c2f42c4cd1961a61a65986997e22216a69af21352da264bf066a665986988f2d4c91971973bcc48e09895e45dcc0a6a33ab6996a98b6943574870bc86696a43abe1814d41cc5aaca5744746246258723aa18b085aa3a2f6989a61ad574c397958c61cb68375635758305ab0ec0abe162066d7f475c35754702223bd83142399a33264c850ac619260d4308e93232d790cb28609d12cd33362863d8698e61b234c669460791cc51b065a848834c658fa1a6748d69421a64dca365c34c8f1ad60d5d0ce99726a5b59b1ad1224d4b6b0e4dd335dcb7))))
(j 120
(j 100
(k 6 0xaf021cb354d6d58c5b53d0af2b423c57b0e1364e857c9f0b695f4ec57cf3624cd98329a2bebb84f97751d5d0c3a9a50c4e8ad0bf13a2b4a90af95a6998603c96d54c4e94764c0fe658c71862b44d4bf1d533)
(e 0x2c41122fe29c59a7a5342ccc3844a663e9621624e9a62940fa22cb10a531cad0932d45d84ccd32fc0a11f4a90539a65889d16a2be63c5295a6185eca39a65e82fc2be73976408c796a13ea385d8b524c52829d0f31e2fc29c654528932d55f0a75dc62429445abe4f8bc95d4ec34ca1a8e5e8534afa862a42a45e8b68a929a52b1216d29a548930b32957130cd916d056af22cc50858c0fab8ada61952c786242f4c48de5482a469afe63c9309f0c3079186c38b524cef17f0b163d6d54c16363cb495d2a53b024cad13e9986547d2da588778d314e5e854aba1622bcb551c5b4388b08b9a622ae2aeba95b2e231eb08fa5e856cb997518f5c4bd2a42ea10eb08c0a9ace8b30b35b4b14d4cb))
(j 155
(j 175
(q 0x5e46186496a16a0b55e5956ac2e253873af214e8987385396e598ca986bd819a16ee7b2a3957b1992d45ec5fd991cabc8598b76ad810b70b31ab2dcc905959565c3bc4797661823a6c9322b46ad7b1653246185b8c317a5a85699abcac60c09262cdab1791951b236c64981674324594db5fd6304496536c2ccb73955d)
(e 0x24c2ba5e9b62fe58ca99ce26636cc92f617b39c2f4db5dca38674c297f06eabab9a760b55e439c674db186ae94d2eabb98f0c35c42bd4717917932ab198f2e2a986d873a9a17e17eb18bc9975fd531790c9654c395d2e69d8619332ea27639c618deb42ae8b55dc0c34755763d8915d0bf5dc30ce731e51d7b2a461c4ccc99872f60c317ebda762662bcbda8eae85fd5d0878bf44c63ca319717661af6b285ecc98594ca95d2f2ceb2e32ec48bc9651ab2d465cc35fd3b2e217621ebd88785ed5d19d5949916acb8625d361c65cc3266bbac65b82f4bdac22f661863cba98130c5d4b99b616a30ce755c1eebaaf29a823d531b615a15a488a91752a6639863942a65e458d5d08930cdb18e284bd0870cbaa617555c23d6163c5d454d6336cc317b2c65b947334ef))
(j 169
(j 153
(e 0x5d455cc7987654c09790988675af5dca965c2f25d5af624b693e31e3342d4669a647861ccb0b30b310e658ba9122d4d317114b5dcb1b12197064b2ac39524f85487f13e2f2638668e529c1fcd3040b3659adabf8c39af17a0872f4444c334c624352c4aee654625632a455c5e57f08f5dcc7ada19d614d78ca9931776a5751955e463d6d179605352fc2d4658dc8810b117ea38b194d0a75d4a533430e728b531c1423358730c2626598119a34c335630c09265e4c72f4ef)
(j 97
(e 0x5dc3a66ad9543cbf83a45dccd3bc3bd3519534c11e60d9550d870d5a1eb68c48479ab34ccb8548b557c356879872f277ac618f0cd61cef32e5b4af88787316a69b0211e04488f6ad8f1ab43cd32ee286cb81a4d30932c4b88c957c34d6d087a865b463d970c957ca90538ad14d2a45a89d08f24d871872f4638538bd43cef5a411ed58d5b0e2be43ca70c3b2acb830a3cb560b557cca94361cb1836d872c6cb8ce985185624142cbb2a4e8b6aea54830ad5aee654325811ab5b414a8788f5d5351ab1422f42fcbc84e852b1e2be47b5665ccd3bd57)
(j 90
(e 0x2be15f22c7113a3245b45a4a963c5fc11ec7ad26983785191e2fd630d30ad9a6c78d9b320b32f4f70bd2742be6999215f334638b6b1e1964e8b49ee09d31cc955c32c24cd31ce043b3a698ef152c7887843cb323cc958d950cd23a1522225eb3a5b457cc90cb1bd1896748b0c927422d6d0bf3dd57057c77b3acc8b68cd3dc334d352c5b44c8c915757c9ab0219a2be43cc902fc4eb66ce864b12444bd58d790136498b32f4799a60c724c2cc9f08f21e699920de2fccb09e85fa3aaf9890bd23a69943364324204649111364f8a533587)
(e 0x6545cd811570f76057704d57755c27d5f61417e5e8b11962cc6eac259416524cd30a917a2ccdb0ef1ee5f877996b18658c705f93e6686c8bf063d652042fcf734c658c72f42da34db10bf1922ee6586597a3dd63036456adaa591d664674528548bd4c48eb0e0cb3241ca5298e1ee5f832d9d32a3dcbd55c4d45e95f2dac0932bc83c8a50349526d8d30cd32c334bf0cd2f43bcbf95f0993942a4cd31c32c5e8cd36464ccb9771795fc43c3dc6585f9deb482c56919a69b1e356af8bf98f19757d810b4a1e1de4c4a1ae60a127c878ef262cd8668e557d576542c41426c97e1ca6586d98e18e2845f9433741fc444a91de14a445430aba861125955f08f3bcdb33426c43d3509b65c2d2b289d57c36cef0a550cbd61ca7))))
(j 176
(e 0x50c356afad20af89d26c7794331eceaae27a1025e86756d2ca2d2a39b232c0b7274e931c57c4789f2861e6102a382f56957d95334b507994b6745ec3cc2dc66b4670d9d57c27c2daaf9b60bd36c6fcb75dc374f350c23a4988e94a18e0e2799621e63649f05e99a2be6c84e9633a4b70d316d364e72d42f457c52cb195f2f59d0af97a5986d8ca9b2a18b297709d17a738a196e7284e91d3a41b63cc69b3a3a42fc5eabe50c58c8e96e6e932c381a6bba8619d1b2d58e902dd1d2da655ab5a55f1435d450c478af0a199a4e8caaeaab8a698314332abbac61b253450ccd18e58c32c26a3c9ba26432a9a95f23a448a19622d422cbd27457cb319523a604529d21b22745286c866aee60d4316219a5a8b191d3a48f61cc30bd18753434cb68b51b61952745a96e364674bd5dc66c60d4351d5d)
(q 0x27c52a6aab99b02a46997e7989996d27c5b8335571de61aee296296bbb061ca13229c2f4c327c27455c8b08b16e6996a14a179604b714e2ec3345e8d330d7b57c5cc26630d69099992aeaee1a636d6519b0b75dcb297f56c23a29d6508114e30d690dd0b7187594c95744c44e9690e95742dcd32e6334b509f1792945d8ceb0230d7b57d99))))))
(j 142
(j 123
(j 110
(q 0x2d255c5a553069aee31e2dcf327654c152798ab1632dc4d85b98f34c990b72f650b0e2f60548d31bc32c7f18e27e18e3f96e3eb5e16e07d65cc4b5e5785782f69f956cc8498d32fe2bcc70af5842bc54a6e54c31c1ccb196e16e34cab15eb7b3a16e2de5a4bd9563546395347d6b)
(e 0x112ae8a704b8a71563e85395a26ca91a131258491028cb54dccf0539b6638b099616f1324789516654c5ac2d6b4aa62a65585b88b1562c65dcb491e25459ade5847d04cac251c9b34c0b7aa661ca5952152b99b62acbd82b44e9b62acd316e10615a156409a61deb096a15328e27eb59a64599a0d30569a66694e648695893262d6c197f2e256ca598709316b3cd5716d57464cc1ad219eb18a38f319ebd85a8c392616a36c26d7b58c5dcad8c9a8e5ac2d46dac65bd692dc1125a82d2588fa28445ad65744c85754715d2d2b585a47d1222857316f30ea99561562e65395d36cef0ad09d056b3ab48639623e84e83e91e24c58c3c9361364396a2de16e0f222cad5ac22c2dc9d12626cb55e42d4408c957420413a204c9162cc8348b788f3256929c27e5bc47ad622c2f64d9e62c6a985a95d51c2d426c4921c9934cd5))
(j 121
(j 99
(q 0xa51770284d91cc2de6caee2d674b0e2d65753f0bfb0e5bcc30e92bca90e919a4fcc38508e919a54abe1872f629a30ebcaae16a9fb661875ac3344594a61852aee1770fe29cb7ad629a528932bcef0af83655f22cbb8bbab6c38af1771161653a4af5bc5353f2dc2debb8b585dd6f16caf0bbaf6a68bd82d4af5bd79053902132568b102dcaf5ac265773a42be5bc9914e6c8e6045b0e352b7ad615a254b730cd3)
(e 0x27eb597734c5a8b496533416e1af2dcaf1666c8bf0a330c28ccf0c33742d6558558db1695acc7aee11e4386c8ab30c1bc6d8b71cc21c398578732dc5ad7b0b72d65a9026985e434cc32b41664584595ab582058f1775e434c57ad6ce99ab78294e916f2d22d6bd87498f264d316a08f18f204d32f42de698ce96a2ae34cc33356105dc438db5bc326b48b7b0eb59a604598633c5a8cb9966c833c8b2d666aae52d53026cbd16645845a7e0abb1e4596b334296c38b896d4fc11624cb5b0e4fcef09fad64d96a16b2d416ac496b0b592677aae2da55c55d5d50ca585acef5bcaf0ad19629c2962e29fb660a75bcb48b7af2b585bc8f2d229c49b1e5a823cb514e2bcd918f09b204b58b588129d7b34cd5))
(j 119
(j 106
(e 0x2d632c2c68b8a725c58c58c93061861b1eab8b5b26186bd831e6196b55d872de4596a0b09865a8a3996578b585a95e3353f060d6b2ac326b592654c2bc5bd9904896e54c534ae89d12629d6b61cc331c24cb596f08115f24cb596f16b3125c53f17731e5acb78b5a7e3c96a16f5acc704cb6216acc85e4b51e55d0e70b7956b58bb8ae936a384d99e1326186194ebd8dc8438498fa334810930931e57109316a51c2043c869274731960812d42ad6b18629d7b0b59962d619d5ac7d2d4b15a4d3)
(j 104
(e 0xa3534b099a2c23025e8c496a1a8ab85c55358c5956f2b436c69828d6f2ac60c618bb97615ec98f6ac69b85acab1862dcc716554c7d0a517b30e2f61cc518b558d6108105b90251816ca32ad6f157146a982d94d31c156698bb96f16e33c618af9266384fcb59560ab2bd6f2c6cc8ab96318ea98fa3261469f9530d319519e28d6158c30c5196319eb791ece8678c30bbac6326ab86198e18ebda6e18e58d990c3af655863aa61b631c54c678db1532ad775bd790cf1623065745dd6f0ccaeebd9560af5bc5bcd318f2eebd857aae32a6ad6358428cc395754d43)
(e 0x28c61c9b89d2ec9f8ce81f45a91e30d6f0ab16b21c0812d56954d9319d0b291ec9ac26982ad932bc126b58699862dcc719d05ab3a2b4d317736c274c3030c9d28cb18588a72d61625a8c334d530b1a2e16528cb51632ae2c630eab9361162bcb130c22c2aeb89860db58cab946bca6e1861223988119d32a05891a61b0e478b28b5b3a655435840652c42d4910a516b174a11066198e66832654c45ad62d65b8c39266382b454c458c3ad65098e2bcc313707d574b08c733c1f431c5a5530c30b122d6f2b45a45a4b113f28c3991a081162d38732740fe31cad2642de398518c769ca90b1064c45ad651cab2b57b34ce9)))
(j 116
(j 105
(e 0x45ca995f204b58678ab1866256f11f2be4985584fc2756f13224cc7166b5854d632ca584694deade2cab4a2e0db31e3656f0a958cc30cda3e34210ecdade2ded3810eb59569f8b48b2adec79162de2a55d7ac69c2c258cae8d2aded3824d872c634ebf8c4ade39831cb795a2c56545c4c869d5b2a60a324c64ac61521bca9965192b79861265bccd9b32a645baa1865aca382ba599aa30ce705a56f5ac649472ad7b15b061af6af857a7e2ca2ee2ad7b6645e458d171c707d5dcb1aba15e58c6c53d0e3acab485a5775ed6b05e47d1712b44a98e61ade1625a44e857c589162ba4eaf66a858cb12d21865757b0c70c35ec99584b7049aa60af5a4cf845a7e5ec13a6d8ab11613d1f4b75bd6b05dcb59892a46a8faae8594ad16e2c42c4af16521c2d651caf2ee15ecf8a99472fcbf8c496b5bc7345c34ab58ae8caad6d385bc735dc2deb5af60e6a98664ab2c254c6641f4d931d6526593)
(e 0x1863545bccf2dc2de678d550c13e6a858ca1ad66d8cf0ae99e4589906aa8618750d6116157cc304584595a116489aa33c4c86a9864d9762de2d622c5ac45a6e264bb0af30ca904b96e2cc26cbb15e30e58c4b8af157284c30bd8c31764d93208b33c618518af2dd6f0bb058d7130e618bf2342ec5e4cf18706f5ecc30bb16f30cc396b62430c33c618faae9520a35bc132bb8619bab18b5a7e17658d872dd370b3065d8755c116afac661aa66c828c2ad53055aa628d770991b65ad131171b65ac73049b0e5acbd9860de204af2a45ac61d1716b26461cbb95b2d62d6ab8b5b261329fb1230e4fd5f0992d6bd8338b58c957cbd986061abeb58cf22c9b0c301bce3916b7830d872bd6b16f64c59461d6b5fc2d6b7ab616f30d7b0d58bc8c961cc3166af86cd6b4fc28d772dcc7))
(e 0x8905ed3f5aca915e19515a699a213f2dc2b4d305d624a596a15f16e2fe0b7166bf9322fe2d663c872d4d33442ecb18b18248ab5ecb482cc811565a9a616e5797ab08578599a64e86c8bf16327e5983653f15e08b16ab18569222bcbb2dc55c0f259a7e2d213f60c1228f8bf58c8116b2cc58cb709116a4997611f1665d93a0ae976b192e1164fc166574bc82fad6408b196e24cbb36427c2da9f96a1b2a589114b5a45ac5aaae579360e613215e399b232c56c2645689b126b185ac9b2bac3849a9613628e574b308129d3f2d422c4c89f95f08147c679362be5e4ae837ad65985a85a9b253af6037ae211e40999081584b507d17b204bd0bd8d24ead2699aa2961aa9f85c4c32961669f9b231e27430d570bd9b2cc8ca95d09b5ad3f16e11a1baaf89b13f2dc2d66e8fe2fc67ac65d8b595d2c627e364654b595d2a42d46895d52c63c26d6b55d8917f1764fcb72bd37)))))
(j 152
(j 182
(j 120
(e 0xab08d03f9121e4e728e19339c5acab34c32cbf18e30cad0bdaea624cf0b588d1a433c0fab5996c48ad1865485ad8718958c58cc49161893dc1765ac8114b62487189294624c316b58c5799e5a8c915f0812d44fd6b0af96b2d58f28e31226c9101264096aaf863cb554c31c458af1872d4665895ac63c2bc9f97b5ac9106915616ae8a8edf82ec6388fb123bc57ad62d6c78ca98954d930af11221414ec98da1365a99218f2c63dd6916930c11a6e4c4ac61569f96a13e2fd7b4ecd5)
(j 114
(q 0x18721e15a2445d9aa54c1565998e2f654ca90678d3196a9855ade1661665898e056962b58913548b0f70cf0b13355718952c2c4196889a11122c4ab6642acc3854aa6b7821ccd1620ab61c91354354588a531ca70449aa28e5aca99a628e30e5cd6b2de156a99961995ac2ad5331d33)
(e 0xad2a679879858c698ab986ce8999e636c36cf754c2ea3422045b84796236c2c4c3674ef156b785c44888114a2c4ef31ccd1ce0b11b40599369f8b71cc24c5b9a65a8b192213313652cab93f1653122ac912d48b04689b2d45b89125c24464cb59361635ad3b09b2d44fc58d5f32e61c26d6b31e45858c9f9225b97613e5945a95e0914ec54c9d845a8e34a5a58f1571475a4a9b2a5c4b50ab2763257913b08b63d873dc27e3dc9119a31cdb16b26630c27c659652bc22cc39ee27e6385ec8b19a19a998afad2699e619334c1a622c6d2c45a4af0f72442d636891162638408930b89162bd4709364c64c58c63dbf61d6b2d413322c7b93f2d4244af18e5b8538b715e1025a82496916b32cb10c3244cd3bcd5)))
(j 206
(j 86
(j 120
(k 6 0x2bcc30fe0c48812ac5289f31c204c49ce30c658638c33249b0659ce5482debb8579ce6256b16b54c26d5f08b30cd3)
(e 0x51c19e7286d97621e30cd30e53349fad63323dc16aaf9350c32ca5d4b8b4e1622cc2cc6fc9d69d6b3a41772742c5995ace531c3cc5ac61d5f2f63dc5ec7b9792e22d4b4ac65b8249691961ca3cd7b1632443a44c96a28e7b9362ea175124b71752ca57c30d63245a717b0b52f2af97531251cb882482496a1f45c4619121a5690ba892d39a62d20e4588205d1312248728738f7124a10b716934caf85ab1244824932cc9aa03095e5b86d94719e2bc3485a8a3079324c334c15e6186196a2d669a6a1b630ca90a3a660c498e2dcab0ab18e6788789d18e6d8459a63126aad60f234c5494e72861d6528e7bade1893945c4c988b1ca334d30539ca6781924d9d20ab1d2b79571a69a8a931c31c72822ce934ca19aa1a628c394c736c61c5e466a6652cab84598e798458ab96a4cc30e64d692c6699ce2d24d4699873dd53))
(j 94
(j 120
(q 0x2e93b26c5ac409221029a8409421aa19e30c5d1421a640822ccf1a62d661826c91354354a15ec658720659533bd691695ec2045ad6934c5bc69b0217b22c698a7186af869a6a18645c13aeead6ba8a9833d0f5ac5ac9ab02c48d226a214142408ba2ea0bab5865d6b18f715691a45ac196b58bac49520af33cc9)
(e 0x1362dc9a96a2bc54816ab49aa2d2479a61a61226a95619a08f117204cd28c186b588134c5accb0cd13a07d2a44e8b7b26334d354c1875a410f21d6b22e30d6f34cab069af254c54c6693a638668b50c312e1c12d416a4db2612e274a399a69ad213263863922122579aa7786996f0bb99a30c4b95316f1866991e0d35bcab034d175bc4c8879864e84b8bb1226a8c736c4cc22ccd0850b59225a428e4ba66668af3545ac55d790bd986af8c3aa62eab2969192639e60891a723c589896d457dd116308955cb4869a66a982662d6669121a5691226a8998b5933312b782a4cb116a98999892245393a2f20de1a49d31ce5))
(j 78
(e 0x2dcc4ad6136a984dabe17b0b165cb7ad61625b8bbb1216ea3858abe0b75dca385babe6a84384396aa99a605a98eaf826cc75acbb0c712a1953125a936648b196911716aaf97e31231c2deb58bb98e2de32d532ac2d6b78c72dc5ac5b9621562dca98cb35432ab4849abe0ab6242dcb10459622245b9aab584cc870872ad5334ce50a90d317631d6b063ad674826cc716e1173a5691226a8c904fd115accd36c5a4728b4aa613b29cdb3dc18e5ec4f9622ee34cb516e2ec5bc639772fc6d8a38c28b517730e63ad61a6af863aa62c654c1a6d3abe132b5af22d61320ee44b3254d8908908932aee8448691022c5ad5a4d5065a8e54c2d66a95f2a6498639532941a654d332c43546396e728a38a113320445c6d8c32c657dd10d396f6145bd8168434c408a513e36c61aa6669de09326a658b58cb62464862449977153204af9aa13629cc934c2ae34844b122a4658c930cf1)
(q 0x8b61c2c65b96a36c14e6d8a99561a13a2bb95f1b954d6f16f5942a64898e14e03ead64d9421a6449aa13318eb5833d8f10e5396272834c9995754c2c455c99942244699aa31cf30cc94a36c36c618619621862c5531b96648f0a316e1a6588db06996aa986d9531748116b162204c70d312e2d420c5f8b512e16c890c32445c42bd6b0af204a1354ef))))
(j 102
(e 0x1e631c2d6559cabd87b99330ea987286a8d485bb0e72b9ab782d4698699166a854c99b661165584ccb761c18ecb97b0cf15634c6855f22d6b05a5b3444244d530e2dc1e4ab29ce517b0afaa6067abe508bd902244d522c2d254cd34ccf361436661d5316f18eb28b58d296961c5ac26d8718608161c30c911421cb0a35a61c50af25c4d53bc13351dad0d50d3133354f30cb18e77ad62eee88e696f0bd9aac38b79562de1deb58c931d6505bd170d55acef5c575)
(j 94
(j 230
(e 0x5cc5ed7931c2be778b59ca1a61de638e554c54c624e5274326a997b2ac57ce487795f0c713e2d4910915edb13558501c56b6242f26255754c1aab59572f2e4b2a0c3312b5877aee14234e27c912c66aaea1a60e51e6c386c53f1b15ad7b2ea639535943941567286256b32d750e50e526abaaf22a62a62be72b0ec28638af1a60c7244e51b6b2ade16b5dcc48c2abe09932a7798954c196baadec081b37145adad26ad89c90619a6568b586597b34c18e509933bcd561430eb598507117b4d5bd624715810c39890d31dec0832c6995a354c3af6b58c098955d95030d3555c34c624cf1df39cd38548878d265833c69b1214e6a8c319b312caaf63256b5d4f1)
(e 0x698274698c7021cbab12b79852ad6b0ab18eb28c3831d575ac31254af24cd53394186b78b7ae22de26a31c4d46bcc76245d4b8b36daad60c76156519316b2f2ab861ade6046156354cef14b26655ce718718958cb79750a9b0e5ec2a664b0219256865d8517b35e32ac3b6a30a4a8df8cbb2a56b1230a5bc6e57b5e41a430e3e86995ac48c918918e61aeab59e216b2bec28dab020ef31c910778449aada95330ab4861d6b18557c32d6316b2c6325810c313eb48324ad30a58d893c424433c659633c41e265ad21965a4bb98eba848861c22d9334d69595ad))
(e 0xdf9655ac16e2ac58ad672861431d8905b94331234d6b594a39ca28e312b585a8c71a622ed29710d361d653a56f0698c70c73956b1895bd990e50c49ca654a9286266324d354c0bab1265826cab1866985e58931c654c95ac30a69aa67880ab214f13241695d4999a6186638269e228e57c6596b1862a6c48618f115e2d6639dec2829d692a67b9aa09f98761469cc75acaf86dac61a627d690c716e1a68b86a91622eb1aea748a9832622cd31b44e85a49b2ec488654bcad27b8af98e6a8b5831d3f1974ccb1b4e1774ccc386985898eb583c986264af9636641935a4d30d34cd533a450c354a18cb5ac30e6a84d98eaf857c9b1165ac45caf34c21e558d330cf12b5ad)))))
(j 137
(j 116
(j 166
(q 0xc32661694cc2c2b19695acae979794152bd8a51ab1a6619632ea1a631d337442f6ab8bda662ea0cf5ecc75ac30d891a10bba6ec4aba2ba18eab8678c75ed796f433c638b096e0b59e22d6b09626984a85793f31c4e8d332581)
(e 0x28e2be2cc2c4af0b32ac2c4b55acd305aac21a66a96e36c5d8a38db32432e5595313e2dcc72740cf16e2d233cd36056b0d34cc6246496a17631c458af15234cc30c7186488698c719219231c698a9b024c8af97515f55cb78d330c99ba219e1e26986799f21e638ab86aaf64c831d7b08b34cab98616b31c58da72f699818663b0e354354d32c65ab2a1a613531c264d31cc244c313e122b28654411225ab5a0b731c698b296f30c1e2698db1651626385798618ebd872ade2f62de6986198e67ad6de95a0c70d33541863e86a96e508bd8b71a6468bd8b72be4e89b89f2be548638af9a65ab2a32a09bb2a5ec7d195234a912a354137654b70d8b2ab596ac482dc31c39426eb999ed08b55ac5dcbaa8e0c74dcb7acacb8186b7b422d65baf60cf18e12a15eb589b96e6c8fa152234910b70638fa2356b2d5896f46246984c96e1762dd5f0d318631cb56055d))
(j 121
(q 0x3646a916116ba85acd919a1892da6c9355bc3124d9aa5785b56f19e518549350b7b125b55764c25c3f8bf0d51422d6b795ec38354afaaebd82bcd918715e6585795f3542bccf15f33457d5d52c33c33cab95261c36c2f66259d2ea2f6ae96d2a56f05eade9a8b731c2ca5786c8595892be5eaba04d9aa578b71921aa57c649665a86c98e2be594355953342dc6389936d3f)
(j 120
(e 0x17b13615326c15e24c6a936b58a931c23c6386394e2bcd916b01a47d5b422d4d15e0d6568a981f57727c24c61ad663952688b796b16b2f65bc469865981529d84f936619760c326c30ca92fc08f2ec4bb0e22d5f19d0c48a395e3e95229659859abe2be2cc5ac57936344bd0d9abe0b526caf35455c51d332fc0a115a2344db2e29c49a1e2bc999867383e8bcad61bd32adc8348b78de0d24fb1e2c42c6b5ae215d27d470af13e64854d8f087b2a5742f456b3ab594d624a90e703945e48b03fb2a548bc91a879ceb585d9972ba2fcc7a7637a4ec9f5ec534a99472d609d95327c49b1e3241fc30c5595eb5b3a0a92e2c7824c468b543d6b0a9325795b4cb18f0e713314ec78539972bc62429c55b52186c0adeb580fab7956156478b7986bb833eb596f0ab575af0ae96b5bcb351c3241027396b16b30c8b57cd3)
(j 114
(j 188
(e 0xe8815f355c91c5604bd312ca866899614372b5865aa6625750669b12f6e8866b2ab281746795233252869ca93425ec21ed3abe0d29a93a15332c5d8c726a34c9910f0ba19ebd855996334135654d08922f64d4afba2354a1189364c08c089d1aa023c7d2a5e1392605d1264bd6740bd6242f4e75ac65c69aee1b90bd62466952a9831d7b595bd09313b32e176af9b62bec0aba0a131c54c6397b2ea528d506995633c6d99aa682fc55ccb19ea9816b43ccb2a663c9934e26ab795619e14a54cab1b663867cb789d95e57c993556d)
(j 206
(j 154
(k 6 0x14b2eeba86d86d95331d6f15b2960ad2ad6f34410f32c67ade3022c4c497531c604ba9a6b585bcab04ead6658b59752da63a660b598931ccf1ce2757b)
(e 0xcd0cf2cc0e6688c7264334b11a53362d6c394a16b31cad0ae8a736c5f8bb19eaf863826661c21d6f2b47d2accb2f62ba5b4c48d113713a6241a2c48cd2ac5dcba8a9ade5adbd1742fc7306db0e3449996b69c28c73af61472a607d43d6b2ac66cb5855aa6b7996548ae96b0cf1b6559531531332aeb58b58c3aa6b1b1218927651ca98fa6588793f59462430eb5ac231c32c9f9aa2d6d38b5aa630e5ad655b4354354db19a2fc678bb57c2942ca1426399eb595f07313a354e75ec9b0c387d5945dd8f05756f14eb29b615e23c1bc1bc1bcd106f2a47d0d22f443da719a558568b799316f61c69d9f2cc23ccd36c254638d50a919a4799eb586783996519a6dabe11e30222c4e99317ab083e965051b262f44caee2c4349562ee64cca9aa133354cd51cd3))
(j 215
(q 0xb49ce2ac07f36c9d95326a615873025349913365431c624cf16f34c5ec285750ba942658bdaca1522c4166b7822d6f23c22d53625bd0c72bcbd09a98931c604cf16f16f604d34f465cb297b2d218ec0a9a1951565947d0d322ccd5ac366a68ab0fa1a6669a216b66416f2cccbad651cd309bb2e62451d6f2a42fc5d8d557c0c75accf5ed5d)
(e 0x55867af631c32c2f4c08c75bc2accf4d4574c0abe26e5745849d17b3666a887aa631eb58c48955bc4d419e9aaa66381812d2b59a64d56f0d3296679561a219ab595d57c0d326ab798f2acaf89f853abe2d657c7f36c57ce761cb316516f624a39530c098f34d6b0ca95d0a73358557c5085bcb317633c63a6a478c095f0b08b7a6ac382c25bcb4b5218e34d814f56b0bd9895845ad81534ca8d4aba1611aaaf86793b5ec5ad896144fcc795f1475bc2ad530ab32a5adb318e0af5ac3555f61d6d2cc16f16f6256b1614d46143356b57cae8c48b09ce54c6a8449620d517636c8918e4c85396b69d6d2cc8f794654b296f0c1956ae85b56f26ac382da6ab0eaf8738ab15d1aa678c72845dcc799530629ac48adb0e0cd06dada6ab0eaf82ded8ada2dade86d99a655650caabe2eeb29473065b55d23dc1))))
(e 0xae82a4b48fa0fa698a68264d30d32ac1cc5595e3eac2ce8578b096a5985b577296bc815e4585ed5d2a4bc8fa2cd37020454b3a2c643d6d2d5530af91619e23cd30d32749b8558b19332ae9b89d11e5782ae4596a152b1aa65e84cc7d0b72bc55c998c399f0b563c16ab5aae57ada15e57c9d0bb847a8ecf85a857847b52998ca857adab497b63c2f6b584396a1025399e11614e2d4b757cd305b93e16911a9984695e5a9226a831e61cd35acaf8488af1a70a71632dc731f41cc950c79630e6c48b69325a84d8b70e65286986996e5ec34d5f2059d057d632da8797513d33a57c2fd6d09b65d5718752d5313d18709967431e87aa6b6b3216e60c31eb595f55c5ad330cf52c4cd7b4dc1f4468b715726c1b423cb50992cc07d204b529cd308d08b06f2ccb507d2f45095e16e2bc91354d9)))))
(j 157
(j 159
(q 0x59857aba5b4d93cc1952cc312b5976152689e2738b68cd36c19215f624d93c46d91e1b64e8798bd85b4af9e65a8a73341762b45085a97e29c8d0bb0ab20c6bc14eb59567b8106d2ad6574428a736cb72441b25986555d0245955758904b96e2bc61cab16b2ec59ada166bd8fa1b22da578ca843ad624c649764c88f94e2d639cb18b596615e30e5acb33ccb526cd5)
(j 177
(e 0xbf1a231e61cf70970d114a599ce0b5624b69962da624af98616e2bcb5833e8f8b588b97e409362dc594af2ec25c2dcaf17e39ccb0cd0912ecdb0bdb5e61c65831e5b88d2ec36c9b23c26cbf0689221a2b48b52bcf705b95e619aa14613230cbb0bf96e624af0bb10f65caf9ca1892cc13226c5bb9216e2946d99f15e2d59d1891fc5f97673826c5e4a3176c48ce97e7ba6e0579aa34416d47cd511e2d2578d15acc78a51925d85e815eb59366a88f9a259857cb69891924d8a92fc2c41ce32e878588de16257ad63249b32c11ab68ceb1233a1b2b6a861a22865b4af0af22c2fe1362b59565d0f5ac6242a4d12945b44d8ce8ad2a4c930cf1)
(e 0x6a96b0a35dc9b89bae616a0b72d64d84dada136a1867ca193e1568f9862861e261abe5d8cf85ad892865b4d50b5b3e11a6c8b53c430d372bd87065ad65b462464d6b286cc851aee57cb98624b99b69b8b58789ce374c343c5b410f1e4cd162344e51ce3a42dc64d770bf5b4386b6b1e28626c30cb71431361364f84d97e09f16b3cd432bc5b9ee19a30d5f61cd50d4b0e19630c3250f05db0ec782d4d531e1aa689eeb68618245ad61d5f3c40bcb1e6d8c797eb686d8c343c0f130d0f61d535a42cc738c304e8d502f81161cdb361c8116e6a936294e70aea6e57c30e4f9aa39cc32ec16b2ec20c9b10f2cc529ce3cc2da294ae9765f863c9a8c927c3444f92e2d6364664d59a219d3446589a96b39d8715a87986186519e21561963749b0668ab16e8f83cc9b2fcd50bb1ba3342fcd51432dc913dd7b)))
(j 102
(j 177
(e 0x16f5940d221c47952a99b616e33c1366a9a61360d526cbb95a2a4599b60a936c5848f3456b0b596e54cb505e8b59626982ec535335dc5bc6856109f8f26a8b15acaf96e2a60fa08d3545ed372ec22c549a6b599e2da16d54c48b3a5d4b08479aa21eb29b6728b581524097a2d4d314616a5286998f11617b4dc5dc569a60d31f49b5accf16936663c16a6aad650c2b46aaf22ec528c79468b8ce839aa60a354c2948f1aac7854ca5584294b0b4210f15e5dc468cf4dc19e47ade17f30e5bcc7a1e11e69aa60ba1765bd6127419c5788b2e26aad6618588c317711a28c61a6e0b132cd50bb861ad6ce828d7750d612dc15aa989b09b59426cd505ad6f43c5d8a994650cc314b2c2146bb8a58a98a98a323d770a35859d16150cd10ad0893545dd3728616f28c8f45c2b42dcd51372a626c5a4d55ac32c43c7930c11e568a517707f54ca33457936cef)
(j 182
(j 114
(q 0x162162888598d3069834966439aaa382cd472945945bc8f1652d66381e56b1226a834d6f57c2ec5ecd30d128c28c69ade4cd772dc2ea1a6bdad614a2a4a9af26786a9652a631c3543553f0a731c54d575ac2a453af26d8534bbb0e08f1524fc528b10a72459d0a750d6b16b22c31cb79534cc5945bc52aa631eb582a5335dd7902447f16e2a6548fa16e34c6b11e30651c1cd532cc2c543344ab)
(j 121
(e 0xab0d91aa9f8568ab34c57857aae31c18f5ecd317b1669f8d915e15eab8568b331c1aab884d9022b45496f5e48b16f16f1b2ce8ce98e1920b79a6a990256831e6990216f34d471922bc55c23eabb0eb58578d94fcd508102c9622059d2860af204b3584b50ef15f61c2d4bd9a60af1a631d65111192a995f5bc22c22cd52c233ab786a95e31d5730c3bc9f8588ad18631c5f832cb11692d4af0af27cd51561a61ad2eecea8eb784d87f19b3bc30c4d916196a58658b58c9224d354d33)
(e 0x156a986995323eb58a9a861a65c4a19530b729c2dc50c8b5ac324b5af26a8bc96517f10e2f252d7754c31c8797314e61c54d575ac1222b55310f11e5483493e0ad13ea9aee2a62a647ade689b62ee08333caf96b18663840834c812b4baaa618f0c70d2bc95a5d4052c6936d7918656aa60d354cc3a9a4786d8409a60ad34c2b429656ae21365b8b895e3caf21a72b4538d26a9610699021a6678a394a2dc0d26998336c60cc30a30b134c28d8316f2be618bdad6b08344102418fa6d86d93619e19e409a6294294cb0812fc34cb110f08f34cc354c45cb886996a30c27c5b8391b126652c9fae244811e569123486192215e4cc5a9020b534c32c57a66589aa2ca5dc2dd6b2be54c0d24198663b3a1a62d65881a6b796216f34d772045bc2c94b0a31865891e09708929cd316e2bc619aa18723c528b1044b2a29ac384796253863d952d41624389f0a530c6d861caf2dcd10af5ad6150cef)))
(j 119
(j 206
(e 0x31cc98d30c718718ea9ad21963cc23c4e9a6b785daae28634c79af6342c085795330650c5bca58c7b0e31cf314628e10210279b1e0bd23d6b08116b3548734cb505b07961ca586d9761620f2679a617e66c6994b28ca70c19462bc28cc191e0ad36cd3023d8f10ec98578cd88128d4308f34d6109f0a714634cdb196a985198e6885d89b98f28c09b5a4539aa10e29c51ade69a2e17655c43d7b0b09763984e94614a176b595e17b5ac5a89d10663808f43cdb5bc2242de449b6b497b34cc3)
(e 0x2d61852043cd6b6c45ad7509baea31c4e9860f35ac31cc33541e6d88b2b822d26a8e09170c398f704c35d4b091e17b1992d656aca1cd5bc9b8c39531876d56930232ab8b6231e2de55d1717b5ac5bcab986c2860c5ed6b0db16f5ad531f46cd1705dad62a6b8986ba861cc316ab0b5e1aa32ab09990c3b2a1ad654d52c2b486a9871875bc61ccaac2baa8626e3545a5950db0a9b6661cc0b6215a355572d6c2af236e5ec5c59f0d4b6a594b8b0e5e454cbd8a16041869b953067db330e60c63d536bc67cbda86daaea33663c28d5355d4d))
(e 0x29c17a29c2f5af5acc38b4af269834d971365a8558a719d2d57b09f34434c4d86996ea182ad5314d5cc26c568569a205b5a4a734c55cb78b485d4a767cb7ad62a668a866d84e8890b4b2e5d4a90d35ec3426996e0ab34d430588db34c2f269b6661cbd8588a12ac2de6996e05db0e6d8ab50ca706aaf60b5ade23cab16b32ea986a96b2dcd30b731d33028c832dc2ad7b05488f2acd3286688538538b734d5f3943265ec61ad632e31c6aa662c2354b51af0b53dcab97b0baade9985aa96a18a585d4a5aa69982d6408b89525a85e42257530a4084388f2a5335bc19d35433a8f98f54cb52c201aa569022a4b56756f186b48518ab1362fd7b34c08f61cb797b136698c757cf3))))
(j 182
(j 110
(k 4 0x5ac9910e58d9d0b5a3e50cab0d954c6a8c7)
(j 120
(e 0xa19531435ac2c64ccb31531eb58d9d1332f6a1b1e33a50c54ccda6ab786385aae2af82d65dcbd9de2ee4d59f16363d4302ed8706894a2d53318758c5d0bfaa65dc9a863d875ac7d67433aa9aded485a4b98ce0ce0676748f16b2cc1b233a86c38c38b495f2aece8c3a865d82b4a68f25181925ad9d382c398e18f50ca98c7ad657c57cc72f618f286a995f5bc8b1692ae116b795edf81762d55761c61cc72de2d6bdaf231216644822ca915e2d66599e14d14d2946758f5c437acead60a526c2d62e9522f246b126c82cd8913515f2e24d45d2a458ca189aaea286b0828d8f0ba2a65c4af9662a6b1b3a52821cb18fa2665ed432f2b59a20dcad62a45ad772be50cd12b42b4548b53250f)
(e 0x2665bcab8af30e0498f20fa698992d42b41f4b522c488568912bc638348c712243c2e86b0c7152528698b795e2445d8a689331c15e47869aa61226a8a695331c471f4d16742ac156b79a62ec2acb095e16f2ae579330ab352699aaa1855855aa6156548a501c95a10622c6906d3321249915263863824cc71a64c9aa0f25ac5b96abc8879572ca2a45e4266a991e69814a2d4a9b3a5e4584b31cc1631f4448ab932295611612348f3642d2a983e88f34c43c9995e559ce15a1121326386996a1225785a9926a84cd5309f354638c3ade0b731cb3364f3)))
(j 120
(e 0x15a5d45fcc39950ad17f534d490f6246243bd871a6a98c4b0619d6545898157c19d43d5317f2a6a685788b10f534cf14d57c5694ad98a18688a92be3a868a1e6485347d07d5c461cb897b6546755f0659751a42becaae25084595f2946745dca99de1dea68ceb1234c29a6249714d33a45abe29aa18ca9965edeb01f4d13bc674a682954d5c4a914d18757cb3286878a99851533546756119d624b8b52c782bc4cd896f4c086c98113669850d8f06915e03e91a57595302c39de19631ebd8b533c30e2c4d1b2aaf86053d19eb79161b226e6787789b1b21de45899ae20ae8fa234cf2ed950488d92a4a195e19e654a50589dec09420d53bc2c29e8bbb0a30e5855d1715d5af16f6246254316f15d2ee778b495e19e4d867a861a20bd67c9b34d9d6a40fa2845784691e6c824cef14208b126ce95202bb2e739362bccb08d152116234cb02e9164d99e1521225e9a206b344ad43d6b)
(j 115
(q 0x34c5b9b20b7364a503e9a60d9534b73442ecdd0d32f467432ab59714f45e96a5ec056acab4847a666986992e08b26c29aaf95234cd905eabe11e23e4d8ad34cb554c1de2dc55cbd99e5d8778af88d16e6c9160e62dc7795e1de22caf86c91a26c5b96a9b85e84c9a62d49d)
(e 0x10f17a1a2518478bd5bc176bc8af0a35742ecbd15733d3710f16f34c9d0a30a991e6996a05bcd35aca99716bc6044489167468ac216a1cc458574b51e46549915d15e5085dcaf2740889363e83e9265a8ad04db523c83e995264d304ccb5284459226a8604b59622d66c8b715d2d45349e94a17730ecb9a511a16a34e2d4d35841a6b78d39b25b869abe4782dcd30da22c22c69b2a25c4f423423c8b654b50c79165d86c8b712e1365d9222ca1b21f4a107d2d44895e6a8cb8bf8a32ee578b8867ad6548568b70b72358905acbb33d7b0569762d4ef03648b2a4364970b11a325cb557d370ef2be1953025a8caad269822c69abe6c85a8d39a654833c47b2e3bca354ce9)))))))))))
(j 162
(j 180
(j 112
(j 84
(j 116
(k 6 0x13a0af5dc459730bf4ed5d0dd09d2eece813a5baeea68a69ce0b339d534cc0af63c43ce74cc32e739872de33c6e916b581a62ea9a29a63d1d2fa618ae86993b4f4b5)
(j 206
(e 0xcf20448832d7d224dd0dd4743a8b18bea3e0d11d4cb33445c4cccb0e734c6193a13a09563c5e5c508f6e4689a10c75742d2da2ee51ca984ead60bf29c32c7395322c68b7617734c5ad9915e61d8f1a116b65563374851331861d622c5588f63c30cc72f22a62d6639662f263c5756b043aee39d470b59ba2e64aa3a2ee2cc438b79cf63c63d871315e55334c5f4ca8598458d31661d65f8e6738398f228e4bc2d55323dab0b5aa651c23a5a88f99a25454c999bac7837ee28a31bf6e447b1e5e5771bf37621c5a85a9ce5e57d6645f44758f22e10f39d3b0895ac6ccd098f4bc32e66aee2d645c2cc5196a16a5f91eb18658619a633431c698cb1ce208878c71a64a93a2e853831d6b2541266585dc739a65b8c318e4e82fc4490a342266186c38c211e31e73bd218631d6b1771876855d2545d022d731144483c89107911e18eb58ba1a8704793442dc9d3354d)
(e 0x38a57450cc7b2a6e89d0684ca8a9b62da9baee84eca99476ecbcada474850d897d0685970c5b42d58d0b1e61c366266c7987342f2b62eaaf23281a21a661c69714714d9254d2b2213a1b324c4cd471715ac691971a35fc36d8b17f28e59cb1b423366845bb0e3660e761cbfb42bcbaa30e54c54ca3a661791163c8e711e538b9ad61a618e498af3448505d10a0699b6c39332f2468468cd5ac1866d96b254d96d44cc365791a23427048d0d58e09a6356daaf21a2d88d58739a658c68b42428d997d31e7a5875b54d)))
(j 108
(q 0xf2ce81668e8bb9ad0d30b729c59a3ace86982e96608239cd697eb696a0ca1aab693d2e45ad4d2042d69eae20b690a5c84f4d516b28e2ccb2b3a2d6b08712d4534b693d2355d0b5b8a17e38a51c6845d2cd9d11a2662661664991615e34c63ad618e34c5f833c8b2cc50c4596727657aba15d3ac998c708f34c5789d85f88f22d8730d4d0bf16619d29c31e5ad9d2cc5a8ba5853d2542342284ccbf1662bc28cb5204cd)
(j 92
(q 0x23429dad2149e823cd30af2da116da9872d62ee54d332154d0d33545b49e96a15e474b58458d3023d8f34c9d18e32299823e18e4991e61b0e18e2bd6b5346b4a69d232222ed6845a9a4282ce42b5a4f4be96a4a8b584ec4bca3ac23556d2340af0d37946390a3545a9022c24aa3a0b52557d66428c6981e95e0f26a8698a3214d1064ccdb025adc535a16551d910c0ad65dcd089d8a38e9594d0b224a8c093b4f46849d8d55b55d)
(j 116
(q 0x1bc951335dce723e5b8738204b74ccaf34c3025cd5d14d16e9988faa66393a33a059a8ece8ceaa617e9d8d8acaae816634dad5ad3d0a396b31e9eae216b0e71b53d18ebe84e8931ad165574d319d5f4952d40b58f24ec48a7a09f1342bcb316b2fa4a891574b51126181ce5aae213d2d46d0cb96f34c578b52545ac5ad9d16b374a6a6611d29a2441548b1a631c950ea0932fa698af1b41b4b530cb1)
(j 60
(e 0x5a81c4b119a19630c2dc38aba4e8b57147545e44bca3adacc8684579ba688b59775756106680ba409a65385744915d1741745ad5d35ab99c11465986695d26cb50cd244588e0839c658c3575c5061abad086584095d125ad27434c47cad8b0b1e31e618c799e5a92a2ca2e668415ea38e2ad6b099a2542c4538a315e6e834cb5214d1674057aba59834d5d30c33aae9964e8910518d314b14328c63c739a6579a208f15e4e8b09d608f63ca330c5743acc32cc9506d2c41962dc4785bb8211e27c8908f9b6489a236a59459ccb5c4cd53426c66830cb54cc32d0f1ee16a30c4d82e2268712d41bcc306f0e230c9d2cc0e24e99617d5b4d109d09d32cdd2bc15e5985a91e13d33a5993a1664481c4af0cb4f42059d26c274dd34cd5)
(j 90
(k 1 0x0)
(j 68
(e 0x1565accb2bc534c32c4534368cb16130c143254a33dcd10be9472d62d630cb30cb1565b95e4e8274c30ae93a659d611708bad65785995619647cb716b30c9d14d09209318c6d1650b332c6c4a68552bd6b10a5882146d29a0ab1b41b43895e15e4292a689a629a0bf11f34c57a2e4082cc28c579a68b828cdb30c28c578c22c22cc4d8b15ac6d0654af51cb5832d472d623e14665892ce816e579532ca698cb1c42c432c2bcc31471a6588b71954d344cd)
(e 0x24c34cc30c788b5346e8a390a1b4af2546b42da57902668578374af0c7354669560af29a6885599a28cc30d12cc9104ec6f1a61a6538a311f166558af1c516b53447d7d31c950ab14e1a61bc2d6698e21a62bcd52cc4cccd14d32c6184996b09310a5ac5ad4d31c6d82ccab1866992ad686989d84a89334c5798615e2fa5ad8131c33a4f4b32ce65aba4e823ca399a15e428ce8910c30e24e8618c753434cd10c71a24292a29a31e8b8c32d60c7254be96d166688da0d15346e8da99a1a2428d55c4b1))))))))
(j 184
(j 119
(e 0xc38618cb1ce0c71f4d50ad0458faa684f56b354b10cb07d18f4f4d52d40aeafe534af1f4d105ccb1a9a3e8a6b2266b5e05a8af4f4d54c415e6882d64295e1771465797b2540fa58858b6a7887382a4c3344ad5342c48e8e095a6a8bb97d1862dc5356b3358b0a923a14d173574a925410a5d8558c31730e75ecb12ca69839ca933c638fa2d66a829a3ea66186d881e4c313d29a3eb0e13d322c792f22cca8bdad65685ac6057d1f4d68ad069b0239d3d2d4e9)
(j 105
(e 0xb56b466a661cebea8e17d4cd8f0b528e538a398f266df8c30ad344704d999b61c8b8a38a3af67055d09e95a0892b4dd15215e30cd116a18131eb39650ad5cccd1e515a4f4d514717d28e574b50dd2bab29d2d88166e29b207d2a451cb53a46ecdd07d3542d4bb85aa8e63ca9b461ba4c59515336665d871c10ad3c5170569ce68b260c59b94f46d57f36465c5ed7f39c5ed810dab2eb98dab4a63d6b06c8549d23e9911a233432eae8cb86195d2cec89b22ca58834a2a4e7644d1254354748d12b43621aa3a457a665685699a0c339cd10a90c31332b4e917b196266749621123a4d50cb33416273863c6f16e36ca93447d7042bc738f10798e71b65acd92543a4234749ce2e6b58174e930c12a2e87387396e36c5fd6b1f4d92a459c748b9ad65882bc3e8ad39c2f673986688cd6d54d)
(e 0xcf1f5b553427cad14d344f109f334534618a69d66c8db16737429ac881566e90a534cb15d29a6883adb12d458c688dd2b4e70db19e31e5f46d98632227cc70619b25a9d22c664c534568e963c6ac3a4af5fc1a27b8e95bcb5858cb51a21e6364748d59ba99ace1d62ce6e8b50e70e75346e9a205d9ce09b39c39cad1ba578f26a84f8aeb225945a9d215e15ea39870d6b26b396f2d614d2a45a96b58cd965cb70798eb5fc6a8bf84cd7f2dce91476ec575c50a3ae66454d17f09b51cc78eb2d6cc8c796b61c61c5b9172ee6ccc796b58c354344cd3dd7b)))
(j 88
(j 104
(q 0x77afa1a60d55f4af06aafa778fa0fa32e57857ada1a65b81a628c851f4b184094719d5ac458ce9c15f4112b596e578638d307d2bcc33bd4d1650e22dc28d471865ac28cb999d32ccd065893534388619ce12632c73ada5685cc7d07d3543bc6995a0da3825347d2da28caf19a7b832cf714316e578439a62a4dd)
(j 110
(k 6 0x6986996d1d21a62bd9d51c1a64cd8f29c6659504d9768b87486992a1125b8569610953a59930c15ea18cb8748892bc39d7b6656b0999ce36245c710a18e2b582bd950d32f6b588b3a4a9)
(j 116
(q 0xa182d4ab3bc5b85b9761532ca5acef16b2a4594b58b729a5798e2f62c6b599e33a5f427a5ab5a2f627a31e3e84a93a5a82d49d19515a1f59d4cd4707d23e1ce4eaa62d68e85687d2f60a92f63e98615e6b56b5341f46656b594d3)
(e 0x2bc99a860cb334c08a717b286b584d986136254b534c2d6698c70698fa2d5650791725786393115e5accb0d317630c6656b0b72d633a989962ca3483688131e0bb902a6869a8e8b823d473cc618ccad65783cd4d18608b2dccb2a4cd3bc0b5704a1afa09b5f59911d16a2742047d6745acad06d05aa765dca6b0eb685b4d50d319651cb516e16611accad616a4099a7b86541612dc45664cb01c8ef32ca93ac26c5acbb16e04096a3e80de4d8b24e81363eafa368ad34c0d23e95e7381b411ac396314d28e3e8af2a4b5996032c7d2a54d30c58429a5ac8d0da4285ad3d16b234950a390a5f40de32ca9102a68f4ad63e9a612a29a29a579526784f43bc4d8fa408ea87049b5b46d35434c4a8812b4f1))))
(j 64
(j 104
(q 0x5b85b95e739430578579652b4e70ad2dc6d8dd34c1652a6a18569a66d8569260d51b62e45685b946a1a760154d52ec518b750caf3dc085534b91ad31e3545bcb598f28eb286a89f156bb95e0638852e54d0ab2bd7306939cef)
(j 108
(e 0xa183e93627636c738cf18e1365f8594574739d659839cb326c5f8739766983e8b58739a6ae869a9a5792a07d3a4b7089863ca73ac5d0599ce16b2ecdd15d27a16e6e8e23e8176759ba5b42ccaea7a26c6541059d474850a9a660bc8facd851d9d6555d0698cf374aead674830e3eb6a6944744d8678e905196e758face825e758fad099153416ea68a68e72fc5791a548644950e291a9e8a689a29a29a5b89e9d23e8a696b6b429c748b58fa8e834c850853ac6a8e91ad5355d09f35a2665746857929a799615b4b904596e18e2d65b82a5792cc2dc26caf4ccf33341c417750caf23a16d2bcb90a195e598b591d1472d6579a6798b708d0479524f8698898d32fcb70b728eb09d623a0aeaf65f9d61663e84789507d1d6539a608f34c3895e37e4ecd68538b32bd6d39cb5)
(j 106
(e 0x17319d5946e4be87b97b2fab2af20d339d1714703a4af51ca69530af5dd9d03cd472bd8f19d29ab9a660af5f45f53b2ee19d1ce69aa60ad166ce86d99a3756561c3dc45c538b296a3b96d07ba762d59d10a33a172b685da76b98474d311a0bea7a5ca8626c33ab99de5b4930d30b314e2b42dc4d9764e83987d2d4e716b2fa59437256856a3a2d422ee2a7a5942d57d1e42b41bd3d2e439c51c9d972b695ecc89e84e8bb15e2f65bcad67461ccb97b79415e1e6498569ce6982bd3d234224b719d0f32bcef2d41a65a81764d8a1a762c93a112382645430d2674ad1472d69e94e0b5276c3ada0a39dece8a3ae616a0b7674b695e73a66d68bd8a1a766844ec738d0aca3e81769daf650c50caf07393a16a5789b34d9d0bb1366e8bb93b5b55d)
(e 0xb59ce2acd31530b731c33c33a3e9a631d6b0d31ce99853463a662665d8638bd9ceb58bf13b36c10a6399d19d17b39cd35745345ed6b0ce8faae99e549d20b739c7b89d87397e7585f8b734c638b591711f2865395a13b3ac4cc20c63d732d64ccbb16b58ce717334c678b998e549ba0b71262ca24c4f98e0fa594cf22c322a6a66574b90ce93b15ecc85b8f309b47c3ccaf22c2ee54c23caf3cc5acef4cc34c568af16563d173340f313e578579651566999a0ee2861dcb71a62bc499d631c738578ef1633c452ce733cb5))))
(j 208
(j 84
(e 0xfa4296b143574dd1a21ba668618cd2da1ce654dd1a256861ceb0dd39c8f8b69671674f45f4aeaf26585e45e55d332bb88fa8e1ba3c56716763cc393ed88618519de28e28ceb1631466e85dc3957445c45c0e55d374c3b8206195a739a202e8932b4750d30e4f16745748e8bb91d0d351c51d8f17b2ee63d631631e22bac3ad6ce88e8e26c83cc619a611ed58db1ab3ac0fa33a8e88d186698af3643bc2fe63cbd9ce5acd958c22c75866895352644f289789f11e39c7d0e70deda9b23bd8718b3827542da469b25c8364698ae96b2c6678c323425e658d91863e8b18d308d09b0fa658468750fa619ce569e20e70699ce1e2618de2dc7d0930af39cad0e721406f1cce73640fa699b615e39cef3454d)
(e 0xfa23eae86595d2344e8b695a0ad344950db1a22b461c28634cf10a39262bcef3447d0cd2ba4689d0ef2554d1ad1a236c8508d17915d594d30b29a67984985ac688fa659ee10e24c7b8f32bcd52e43881a26d8d51ce3745912a1762e4688dd5749106593a0ce93aae95e07d32c5355d2ca5c809b2dc9d09d2bc274c3574dd12a2b40e65b8534bb9472d6579de05acad30c579ce698a684f95e354489ee2c26e9a22da0b6ac27141deb6b5a2c8d176c66453436cad34434456b3ae099a3c8618451222da14d5b5ad2e45b4ce8b08d52da5caba16716131630d7b17b6441ce69b2e3225ed5d1871d630d435347b4ae94337461c2d630c9b5ec69851abace92a0e709534d4d344d9))
(j 220
(j 52
(q 0x3d250cbda9a4f4d91ba05acb197632d9d18e6c4dd17d5340fa428bc86196b0de51c7d067af64aa9a2f26d48d1434f4674dd0c307d21463d4d5b4d90f30d351c30c34cf307d3bc5d16d6c4cd2a41b617932cef1e614e6e86d9725495a29a2b45b45699ad68b69e533a2b4d5)
(j 16
(j 84
(e 0x5cd4714763c3749e96d1fd6545e57d0f10d91bca38db5345e5b16ac2f2a68659de29a3356d0cd14d32c374e75f42265383649f30cdb0cd5ac4ecb596ec38a68234af5dc2bd1d057a9a618b50a3aee54cb594d36431e7488f0e92d42d4ad39c51c51d4d11f5f45b96b5ec3cc5e4b71ce659a60cd1d2619170bb83a45d1e2a69864bc30ce763c63cbb97d2dc1ce8b9b60cd30c73ad615a3a46a54d7556317d0e71b29e96d06c56d23e5699a0618fa5ac5a9d233422447c2d67799a3e8e70772544283cc7799a5a8b198f177254669b22e8618a9847b1e66832ccd5acad67599)
(q 0x16a06f2d65a9aa11a6685a90a03e9ad2f2568568e91c1354b51e435432c618579a65a832cd50d336ccd2246d0cb2c2234568738cb16d2b4d50db1a62dc77832c5f8c30ef34c5b96a2ec32ccd0989967b9aa4485689e8ad354e902c91a0c316e4582dc7927c23c6a91a5a9b21aa22456834cd52d63ac32cef1d23e85b4db2145849e84bd8f28eb691a5cb3209d8e715e618b53a40c2a686d8d34f4d908d37495))
(j 84
(e 0x1862bc5cc2dcb5af27996d0bca9a126569e21792dc619d61966d89e8b18bd95ace9ce0618ba1ce3e8cd674d915322e5acdd16b18f2f637461ccd67432e5ed9d53433aadafa34a5f53d0ad5e41e2c7ada2f21175ecbb8675cf63cd30a18ab16ea68b59b6c38b597917b654be81ce99a9a5ad8f58e1114d1875ac5b547069b3a5e58f6c5fd099b1e31e2ee51c5dd8f2a6998c317729a8b9a62ee1774cd8f073b4a8bb5636a5b438a5ed4d63c31ee2a3abc8a981dec7aa65dd9d61c334a6839cc316a16ad59d2beb820b55b44f450cdd15ae2821cef1ba0fa33439c8b9ba2e83989b16b2666e90ace8ce8dd6c599)
(q 0x16a16a09116ae09aa16a0cd2d5c12b47906996a0fa0cb2d45dada2b4d51ba35a669120b53546e8cd05c8d94f450c3346ca9ab68474b519aceb5a2c86685787d15a6a8d8830db133426631e698b311e5a87792e2ec7b82b4ef16e669aa44826c354429665a9b22c23ca0f72356d0ef2143bc7d35456972cc8186518af0d32ccd91123a419e9e8e92d45342d4e92e495))))
(j 52
(j 244
(e 0x61cc79aa53415a3ddad344be8186a68ad1724a8739a219a3443dd4d5b5b319d18711d16330ca996b28e69b661babe95211a0d9644534d325465426d3351c1b24aad612abe82cd4716b2e4beaba31e0d351c97b2a31e1c563d915346757d0bc9ceb595230e58c7b8619a668af60ab0c35741f4b93544a8a915a0bc9965499a1532a4a396535a13e36ccd0b915a2d651ca919aa683eafa3165f454c2a57d28eceada689de12a2e4548654ce95e1aa698b999e2a42a4cd0d315e688549ba2de0f3675873656b0568c33446e8579aa3782ac698c31ee6882bcf33645cc3225c9e2364cf05b4b95743dcd115a6a8548bb374930d92d647c67d3b2fa35a5ad6536d43)
(q 0x16d11a6a817b71465d4d574774a1b3a6c92a0bdb8aae97d18f53436c78b621de31e53463c9f16b5ec2f65999a6c85ac7799a19a3e86d93a658a398f14336cad07d3c59d0e29b218f534cd6442b4334a18ef0ef1b221456af63c59d6543222bace8b5a86e2861cb5933674d8afa19109f2e6ceb2e2cebd8cea86ca9ba5484f4b69aa2541c49d0b911a6c8ad16d335ad))
(q 0x334791b20fa5c9610244db3344e80d31e48f1125a8bb04496a234a70cd0855b4910ef2764e9aa16a16ab68cd3640d95b43bc7d27a6a8c3a9a5c8b2027d9d2f21c4d92d4322a69723324f41de3c8d9112ce96d3555d06d8d299f15e77a9a5b41de579aa16b3bc584b7334428ce8cd2d4d10b71ce08f39cd302bd4d1e4498853bc29a7785a9ceb695a0674c89de39d4d15a68834a6895a32236d4d2e495))))))))
(j 188
(j 84
(j 112
(j 206
(e 0x745772a610aa68644cb0cb34c6384d46cccd97d54cb593b2cc2a65acd318e28ca70c726cb504395723c7397e16631c658738cb34c2667397e3a8598bf14631ca55b454c5296b08f9662bcd30739a65b8c305d32c26c2e8c71965093a0db102d5840b0e05922c6894a1424e83488134c22c58cb31362fc2d430c6d8cb1e45599916413667887b321026394213623c6596b2e6698ba2c66646981748f10ed381fc5d5cc350b18b18b1916508ba34ca33340f22154d2d60ba3a442bd23443347a4856651d)
(e 0x2e4d8b1a0d48d13a47434421e5391a1b22e823c5d2d66685c854cb314e14a5c86d8d3214790b316e73822ccd0af214d119f3665ed6b0754d6d419619629c930ba36c65431cb18d35c434d6b0c3aaed8a3a2748508794b23432c634cd046ae6ea8b994ac38538659162a6998529261ce0ba36ccd30dab01863791aab8ab94a11ab595e2d62d66186194e1864d8619722ac5acb716b2bc32ceb0a999630ccd0eb1866d85296b31c9d08f11619623439c8f1a46acc3845aceea9a615308b24c5ad3332c5b8db13331c29cbf06791639c39ca708b5acd31a242a9a1b60bf1a155cb9baa3560cb7549d6c4c6a9a18633e6585d1b91b57d14d10a2aed8a3a4c822cd314a18e4e8c33a46508517e2d6578dc9a6171214dc91a3340b219e63cb58d2468d58c88d58a9aae458f4b0e345bd167276235b1214296d585dd9119e6c4d31b561ccd5356d))
(j 116
(j 184
(q 0x22c6508547430cbe8da0e722c55c55d6b0b5b1a24d5302eaae22c1d493534c32b4ae81ce2dcd32b4b50c31571532ae5ac5b94247c27c7996b2bcc707514d6e426c54cb19868f8b3b1e1ceb98618bb2bc2ba4390a6984f85dd355740c365dab37a1ce698509575ed4d0b79a62bcb197b47429a61857b7a5699e1531ab65c6cd8737a1bd5ad7b5342dd5d3647d)
(e 0x6188b2b41a622cad0831b4be845a3a3a854d3516e26a5accf0e729a1cea98cfad62bcd3069a3e39cdb1f41f4a5058cc30d8aa6698fa11626a12622d53276618b7069b1a19eb1834c578fadead6568678c70a9ade58cd34742bc54cb59a636c54cab99ea6872dc8598b715709b1868f88f93a2bcc70c71352bc27c638af30cad0ad2f65f81363784d95343ce715321429a5697d0fa15b5341f436aa64d85f5a72f68ea3e1ce579a629a06f11e61c57a9a5747d364990990bb9532ac6d8f30af5acc70c72dc27c6d9722ba274528e70c72b4bf043a3a24c36c558b905c9562dd1d47c5ac2ad772bc5ac15eb5b3a2ee5ad1d2ba54ce734c2945dca98ccad61162bc54cd35347d14d2a6ae9b209f16315eb58fa09b14a458d315ea68bb94d19d54d5d33c81))
(j 120
(e 0xd5b516b362362b88ca0c15c56d2ba14216b5ccab8af1a60356d4b69b25c83789332d4d0c69821b2535b533a1b219e6094d5b4186469a62e86e56d0a55346d13b16b5b46c57d0b1ad66843d21bc529a234c204cf5f59d0c71720d91bc528af30c296458c79ab5ec5799e1ab16d32ec38de174cb0d90d933c578559960de739a61162bc15632d8715e33c6f0a515ebe869ad668a9a3e816326ce72d665843c21e7392626643c6f0ba659861ce0d0b3a1c83a8de619a215e30c2bd6b2a6136136498bfad62d65782356b30ce734cad)
(j 117
(e 0x8e96e215c50d317e32cb691a0b72341f51d2da4c816d6e44086a2848d0d33560cb27c5b4a9a5e5fd871572bc7d5340770a55ec5b96d61c6d4408db16e372b6b5634d4d04590229a5bb62668d0832c6f1861a66d82bd4d1631469796e3e82bc7d2a6528528b714d204cd6741022dc1b63e82dc7d2f64088514a0811a62bc7d2da469b2a69721b92dc9d8538d20b1b725b8722764095a14a2b658cb7038838aa60fab88d37141634bc812a6ce9b2264b5)
(j 121
(e 0xa98a993a2349915a6d8618cf0a552c2da5289d4cc30cad15e73854cb90b95ac2d6739860ba2b49b34c31c474ae8a1829473af63ea9ac38ae855d7b30e8e833d5753455d6b22c52c6acf499135214a2e5b961d6d0bb95361c16e898ab98645822d5726d9d07314d15323cb908f5ac2d65c98629a4d9a60b686a4689914d09f204528b72d60b732c991f4af36452c295571b622c534af1995ac32211665a9a23c23d5315e5acd305987122c57828d6d1875ed4d364cd)
(j 115
(e 0x3b833c650e62fca50732cc44ca75b40c3061ada3986a0d25c422d1318608b266898679862ed6d194cb11e15330c37849b1a5984ec350bf1955d15d39a5091a2ba0b234289b3a2949d00de458ca24c1a49d30c5795a1a62cc34d1308b26c534509862bc29a5b4b3294534538d30bb26c5acae85ec8b1a6a68a994d5b4b30d32c65b8388b6a9a578fa6c86988b02b9168783283a9a6578d88458459a112e61b3a15e15ed584d4af52c30d870af34cbda9a186568338619a62bc991f433c2bcb715a428568850c32d6698b595e3683e82ad4b1534ccbda9a5285781631bc43afe47cd315e3e858d7f15e56a3a6883e96d16d14a1f4132b58d12ae8eb3a2b4b5)
(e 0x4daa62941572e45099e36c2dab59965748d0db27433cb5834d8f30c6d95a1960cb2ae3c9860870d31e4c363c2e655c658ab9162bcc31a6b58284cf2041e4b58bb96b05199661aae6d85bc5ad5b32cb70ce94d5b4a53340a995a498a50fa3483356d17106f14a348fa1b633c1bc9f0752dc4995a0fa2948532c5ccc795e1261965285291d33c0693341a51d2b42e48536c5343e81a46f2b449986ab832c5789330c36c6186d8a52a6658af33430c1a45ada132c428af14d2947d0ad0638d2ab8458638d31f4cb14d2bd1d674d1)))))))
(j 116
(j 154
(e 0x264bb36c3ac5acc30c347c3ccb595e63831e8f98633abb84985c8b79868faa62b633a618af39cd30738db0264b534cc319e2e663aa6e695a0972d4b585cc2bc27d732d4c705aab66185799e0922a65a8e7132698fa3057d08f9a60c78925ec47c7934c6395a1d62ec63b0e1672b4af0c30af184991e12842ec384af2954d0e11320c7384a10a9ae60af2659d19d1ce2e6638b98bbb3a15e9d98670866cc30bb5dc674e734cb506d8af18e5c8458b9102698991423e826c853055d)
(j 174
(q 0x1c11f44e8b50e08fa7780fa619aa2a65a8c107d33d4301f5532eee08b997d2ee5c4ef18716f0d516a8f93b5f5432f6e28be8be93a674e10b50a1132bb85c45dc993643ccbe9772e47a4b51f45345dce127428c758af21e9d96e07d1364e8d90c73841a666c7d2ee5f40991f4d35945944c84c8fa4284c97d27455c9d965384b909d304db)
(j 184
(q 0x5ec704d30c30d322c28434c5b8f22ca60b821423042aeb58f2d2b7a568bd8e136a36419ea695a5286996a0a13bc5b8d3061af66c84d85d9b60c33bccf18e0f2698698508797054d0792dcad16a3e80f2778b59a608f9a63ac578cf1e4b72b44281766795a19e4594a2d58d0cf0b7364364c30d289221434822c594c3694792b454c7386794a0bb294779862de5b8778459c2c7831dbd5aca14743841c431ca105b99e528fa3057d)
(e 0x384850fa5c88e86d98f34a6d4ca8578c715334c6db9a7093a0af1f45081f5c12657d06949947405798652a9a1c24e830254cd32641dea98bda9a2a669b725681264c95a19e52a3ae08284295b90638fa4cb8213a2945a9c2be8da2ee7442e434ce10699a51c24c9aa0b33849d4741168e94a0578bb1a52e4d914a8e8fa38a0d35cc9d86994b595bd16b73459434cb9ad61aa9d89d9651655ad1d6940c71b6b2b4a08b594d32a60cf0cf595a55ad9d2b43542cc508b909d264e114abe8132f29b54740b91a6428b29b28eb9a04c9762ca284b7364364b929a0cf534a51f44e86985ccd32aea699514d7346c4cc8d30f2b295a0ad06995ab29160c75947d13a2ae2841e565535bd07d14a2757d70481))))
(j 108
(j 112
(q 0xda9cd19d05bb3a4280a31747967434c8505f86a4c96a16e204528bb9532ca5099a2d60b9214264d54745ad617345ac5285a82659d2151d634734de87344d1aa58432b1a46b321a63a25acb2816a2eba2ceb32b694d05ad8d23a5a8204c796a2dcb5ada2941b6da8a5534153354a6bca50ae20db734b68d50b691a4c85b89906d89a684b69724284ecb72d55d)
(j 105
(q 0x1862e8ae8ae8b6aa65ac99029c79902b696a102132ae8b296b2a668b3a3e82dce09321a21a2574a9b8a3e8ae9711715acd51650995dcb58d12e25aa3a0579ce6897110235434485534684b6899067aca1268b8a689936c5b55306d932714d0aeeae82a63e96b29c2a6798d52e41e6d0a9a40815e3aca72d45f89b5c48d)
(e 0xae89d85d8b918e8e89da9a1e666902102528534811862d46086691d2957111d06f0a153419e5d8a69863046594ab8827d3b04fa7679aba27633c5f8ae9ce0cf2e4f32048d073b320cf39c9985c4409ce5d91ab585ad710bb26466861c578578bb664810bb14e32c5fae24695d05d1530db26c5c8e7234c10738cd344408409362a6aeb3a0f361cd583f846b7a11619ad593652839d7b3454d5b42ce5acbb98e17f5ad331870a6a6673af65bc097354cea3a17125d8d1652d64bd6d0d12bd6319d05dd672c68e8cd20458d71171584b682f6c39675c54d0b293b22c204af2daae9d65b86788105c90214a6184eca68b094d334810b293b6855d14a5acaf0204b92bcb714b2ccf314b36c30e8e82659d18f33a17347499204b0b323425bd5d3ac2e4264c334543)))
(j 92
(j 154
(k 6 0x46a3e33c638db15d2742a64689d2ba58432d6d03eb02a68a68a9b0232cad3bc7586acc8867cbdb6ae4981534ae82d56113a3921a13224e8856054d134e1)
(j 104
(e 0x25e4996b0215a133c4c8c31a11a129432c991fc09915332c578fa5581f4c324cd33c45b823c991262ca428cd0be8b99655347d19a29a52a860a7126408992b419eb29c95b410ab28b2a765b9b614d08f04924cad1a415e288668d23c86586591608b2b45a926156578ea3422b4850594390971a4529962bc1bcb292625e2bc5a9aa34242828c658c599f24cf709334c6046056d61c2dc5ac932bd4d1f431c5a8790610cd55c690b715657823cad214813bc0d321418e5284bd811a64289aa6826a3a2d4e1)
(e 0x9d9d636c594579de0bb6c56d13223a428329b91421deb28214c70792bc392429a670a9a16d1842ca308fa1e40c21e5652b4d50811322862a6699e607d34c0855ac5ad1d34c1a63ea8607d3348e96e234f715a6a8eb16b0b5ae64083eafa54cef1c50852a61e52146aace2ee2e6b5ac28e97d3843842d6d09962ee5f51f0e14ecc0ada0811f420420460ada669bd23a0d8ada669bd2b5656641e629a126a99e2698276d097d3c4758be9b6595431a1276bd811ad0aca5f4a99770fa7783cc50cdb1653bc3dcb717d2ee39ab2b423e9aa0b709d96e3366da9a54c38a5b9975dc36d652fa2c2215a1134e11b15b55d)))
(j 52
(j 104
(q 0x2bc30430c2ccaf2b53539ca1815a304a53dcdb008f1e4ad30c15a4295e304e734c0af584668c38af19a28c7ba9a304a50a315e304850c30cd2ca54c33469a3a6d818ed791eb59350699864982ac2ac7311e608519ee1966694a0c3294184932d609330d7f14622e58c6056b2caca95e569de10a1162691d0b31b4e1)
(e 0x16d08d3bc1de408711c9362b695a0e2234a15c426c15a2d6bd91a5f4116658ad5b4ae9ce2ba50c2ccae8ad5b4db04699a1b65ad6d0db0c35ac31c478a12945accd133186b695a5746f4aeafa77813630ca55b42764d8b3061ada6591a2743bc30cf334c3d2b68a715d27422c898c314257432c59ada468af065ada529ce1a615b34cc30bb9712da5bcb59866d95a9a982050c992da304db07d286beaba1c916d17631c668af204ad0cd18e3dca104d8ef5b47d48d305713540ab16619432db50b5b62194c8845b6a618d8afa15e0cb2ac5995b31c156658b334c26c5998618131ca1675350cd8af12615ebb8db32c1422bd9b2ee61833a9ab2e1b62a69ab026397d5749d09919d274d50d89e536a5b571334e1))
(j 76
(j 112
(e 0x18ea695d0664d3474ae82fcbeb320d418f704cc9662fa5acc70af2fd6d1b4d50bf18e5b42fc7e433a9ab0263a9a528e489ab621996051d0c79662fd9d0b72ee54c0f2aeec0861a7626a6a5946c57d5746641c44d49d9652d6598be97ed8860535061a6a598bf1742ee9aabab696a2ba2da575991b6468cf91d0e686d1262686c4655f4ceb322fa6755d02ce5adb12ba695e50776744d4d41026041e4795814d459c5ad9d13554c2dc9db9a0da4d57d17d57599134b30810a6a6a3294e4e83682cc4d0b6afa3695e22c2fa5b46d29404d4bf15e684a34ecb295357454c28cc716e1772dcd30792bd4d21424c134af474d1)
(e 0x26a21426a5756d056d353dc8d26c2a69a94a2ba2ba9a93a6d832a4089350c21c559a60ae95e2b452cb350c2bcaeada1022bcd33cc3dc31c9b36cd50a98c1294d10b691a2dc30418f1bc3996b11f0de4d8b1a3a6a854d0f21cb334c274204499631a609f26c7d354469760369a638216669aca6a89f2bc1a64d847c5d9362bc6d2b42fa2dc468ad05d0b20591a6be8ad11a6aadacc8569022faae96a0852dc15a6181e5652bc59458d1d2d62b447cc316b2c657afe0af5fc8532a15aa99a6304d139c7585b4cb1a616aae8ae836afa5ac5757b0beaba2ba4ecb58af2cd431b92bab69aa1a604d9760af574d31f426cad056b82b69aa4081cea68c3073afeb595334c34cad14d5ec34c7ba8614650ca5344f1))
(j 112
(e 0x5595e32c474d504cc4d2bc47c23c378af2ccd30a10af1342bc6532c15e6a99d09a8caa68a6aba15e28ca130c9d0b3196468d108b04f96d11a57996528204a50619aa674584a5664534ea8b6b324681963296d2957114d10205994b22c53845afa2eb3229a355712846899a18f2cc778711352ba1c45783895621433a508b328ccf0e711d2141161ce598bace8559366984d8a12ba2cc26c598459429a986033d8f4759d26a5946d5711351776755d5844cc54c4d9333bc31e6e4b2ada674b31712ba509aa0a336a3896d04d35419eb0824d1d28d9d0a313b2dc85344b5)
(j 104
(q 0x5ac1cc3e8af474ef0af0af05ba26498ab1f4368698b7474e72d466830c63ccb5c42bc510618d315eb8811e619a6289ce0d315e7382d623cd31652bce7146618721de1ce5790205b95e30cef1766a85d8739a66d86d85d9aa7b82b6f497130c30ca18d36843425c4c35ac39c813c4ad)
(e 0x4d8c306595d4d45b8ae9a6342ce97d14a14e0a517446996b682ec176529962b661861ada9a8459a6569ce14a13630cd309b2ba11a618a533c1866989a99e569de1ce15a5282b434cb7ab69a856ae261861aba6d840829c56881664db05a8ad5946642d4814ec342cc996102509d617320429a36857902e09de04f95a15a618a518d304ef2da0ad5341d636c15cef2b446b1a29ab69960d5a9a758f359422e2c2c78cb13e5ccef1ee57819e30cad3bca15c4cd040a8615e4d8d30af0af34cad05b96a1365d85695e1660ad234af0810b30af22cb526c60ada1664742b411e4096a5785f4b511620422cad26cd339c2b4668c11766d8204cd0cb2bc2d45b8db08d15a458459024d8a13dc16b1575c49b03a9366585b57124c1f4b595e5a85a8af1024e8c10675a15744083eae2508dc8578d3204ad3bcd50d08ef1f42bc468a995615e6a86a97607396b34d7130c1b4b59965682145b48d5c456982294f1)))))))))
(j 176
(j 116
(j 174
(q 0xc08c69810e71875cc6354371439cce9815ed6b0ce8b51c5604e151c0b309d34dcf51cb5b2a1723020af18ec093a634c89c22d66454304c9b21b2b5af6a6870839d6b5ed7117330e30cd3857ad63926c45cd995dc34c5f834cb52e6578579820d32bc61b561912e4638b5182abb360d32d43049539d35)
(j 97
(e 0x12f28634cdd63c5ec708d3191474c3aca1a658c3645fda961c372c3b02302bd8e153428631e698b2af62f62e56b16b3851d0bda5e31a18763d7b08734d6537434c3bca18e161c61cb5ac65ed4d7a45ccb58ad8779a55aca1b0e33a34ac7ac631e1b2b582ed6b39d7b1872d616b50d630c3a865fcb705baca17673af61632bce14bc2dc2c44c9babbb3219558c3042ca5b8a5474b593d29a12ac6af614d2549e9de05b94aa698d69411d6c43692a2d4e15c447c5ecb118729430e739ba1162c45daae0da0e6308b112212a2dc1948b3042954d2bd35)
(q 0x6e4a3a7acc89eaee5943857126a6341e95943d2364950d96a54d0a6b4abbb0e6541436541436fd1d0d34f5770dd31ab2b0e51d9903752f2eec3a6a4c8ce97b1812e43046988e8c3aca5c8dd6341f46e99e0638bb15e4e8364b7264608458459c2589ba1de09937470b4a5ed9d0c10b918722c4c9a61cebd8b28af31d1d6642e6588cc9b531abd8bd9de2d434c638b538414aa6b4ab88c38589a61a673831c5cb0e0c7264609ba5bcaf4d56b)))
(j 108
(j 204
(e 0x13d58c204205652e275879823e46b0ec791713d22eb88694dd18d63c63cd9b3ab282ecdd5ad7b023447d7163d2f2ee17f52c75a8e37213633d9d0e762d6b18b23ed086e440b3a16e31e46b16b2ada28e5c4bb86756d5ac29d1316b30c59ceb1770264c5ad63eada2542daa396b2341864a84d9026eb4a19d5ad6318704d96a15e408951652d64c9ce599a616b15e3ad8f16b65427eb5aca0a73ac0cd654eb146c7aeea185fd472ee5c463c5adbf18f59cae91a2d6ce85c8d296316636a2cd712d44c8b585a966aeada0c32341e45996a16a40889334e1)
(e 0xa18c7aca1635ec69a9a29a708c78dcaca073932d28ecb42286d4a9a1b94bcb29c2c386982bcceaee594e145c126738469e636c316468e1294668c596e095234535ed27a316b6863d3d1635b5a914d2c66cdd930c2bc528c69c28b86d4d997b4f4668c3947057a2e30d1f11762d6d2d41f42c6392d0ada6a45edc531ac5b4636a58c1a734da55346686e49b0bf8cf53466966bd8bd9ba18b1a5724b3352b68e4b1ab583853d19a375955c439ce897105b8254d32da579ce16d39ca5534668bd9ba68862da12e22c6534604cd98b51ce11635dc2ce3363ccb7534bbaf62c661cb68b70739665b45ed6334c5ece15ac634ce9a90c6ad65ec172799a71bf5accdb0ea699550d5d))
(j 92
(j 204
(e 0x16528e698978b9ad6a1869868ac650cb716b28e1b55ac9a9770ab22e31ebb95ea19810559170d351caf23c658468a199ab29de28e5b41aa474f71966056b08d23a0fa66aca4d4db07798f2f65b52f0354af11d2da62cd363c62c2bd432da3bd73302b58102698ef33434d6b2baa393513f2da1f48e82dab58b71f4cd594f31d616a2bc166b9ad63622d5651770b351c0d363d430b52cd6b0b59a63ac57acab68bb865a8e31659c255815ad5d0cb0f228c5ac63c950ca0924685ad8f214d318e18f23e594952d51d0b317728e30d1f12a0b36055d274e1)
(e 0x2d634c3025a9c25dc1e6384bd9d56451d29a4a86344f4d35ac34d1d0c0ad66555d29a7545ac2dcd514d4bc5b4f105b466a9a4748f3bcd101a26d92a8e850c698ef3454d19a1b63bd6d11d29aeaacad4866cc7a860ab186698cf6e4d08658b58c319e305b92342f633630cd316b32db9534654cd85acc31e628e7593230e5eda15744ea6a0a68c0ad6302c69c25dc8e92a29a16650ca3b36302b58c5aeeae8ae96d0979de668c78385a15dcb5a3a688b98a191717b5ad4d13a2ee66c2f6cdb420af3846049d6455d4d5c9))
(j 76
(j 220
(q 0x9a8bd8b70b115e15e618738af2dd8b0d3146ce85ac579a6a183698ecc9ba2d437446834d1d17b18f50cdd25439c39c8d1433756d08d1ba9a98206d34c27acc845ada4d88d35421428c599ab1b428c2d6698c350cdd1652ee2eea3a3a059ada5a8dd234e1)
(j 204
(e 0x26a594468798c334c474474528c35ec5b85286191ab69ce2d617f32ab596534cd287996550c59463c798dab68b28e7234d50d296e23a594d30695cd2ba5b86056b2ca574d30b2b4a2d6bdb3a3e85ada50af34d670638811f56d1772d633a19d74cb59962d65ccaf1f5351472ee5ac9f85787b851aca5bb4a28e63c5956b5b42d6578d5ae69a85b8e75ed8b0b717316b594af1862d6c7a866e85796d0ca83ea3a699ce688b599516b1869a857aee065b1e428599732d4d0862c59bba3cad8acab68b592f6342e6578ca857b4a162c79a658c15e758594b7036926588b395e6981e4af30c6b0d30af30c594a350cdd05b9772caca8caa8e18e3dc69ad61d61772d6eb9a632a57b1e1ce166a392f0699a2c78c36ac31ebd8b35fc286c794728d1d0e68604b35742cd9d13432c638ca0c7196b394304d0af50cc33749d047cb317e6988f9861a62cccb1460b6966254d318628e5f96a28e5acaf234e1)
(q 0x5ac26c61873a3a609a627a6d82866a97b5ad5d06956525445cb595d34c5ad6d3741f44685accb0b5b3ac098b18b2d60d6b995e15e302658c759cdd16a9a83757b0b297b05b8fa5745954d5fc1f59539c6e9a62d63dca6a6a50c6ac28d435b4d1)))
(q 0xd31866a8c103bd432da499a233434c34cd1186334599c20d335414e668c389330cef16b374186669d61a6344669c2b2851c16aa39e627c5acc3182778eb04e986708428ce866b1e1473356516333a8e9de1c27b9a21624d43e9670b5962a18689c26e95e33a34c36a146ce9c25743ac334e15b43553d2cc334b88b10f7354688fa6586a8ca869a2e33458c69986708654b5186798674e13451f)))))
(j 152
(j 116
(q 0x35a13d2f6b59a6b38b9869b0e26d53008b2a5955ac2d6de9861a6354b535a568c38ca8d9b0e738cb9815ac2a4b1b1e9eae22a62e6302b386396747c34cbb95e15334ce72d42a65aac61bd332b9857b0219734ce70e758d6b070ade30e54d6316330eb88b1ad661afa06d8cf2dca1822d6b34c3057116b204ad1b15f565)
(j 92
(q 0x1526b435aa396b0b5b42c7b320d6b1e978c698f54c362cc95751c0c132cb9b32b5b720b58d36e430cdb3043e8ad4d434c7796f0d35ccab89eace5b5810e1182132cc81963356d1532c63e83dd535cc34c2d4f71c2b38b9ad6cc9aabe85accd0d519a408950eb2b565)
(e 0x1470cb54c2bc58cd50a585a9aab686aac617d5b56b32cef06189513a0af21cb115a698b599a798b69713ac45cb58c136c19a354355b15f4196d886ab3ab69c20e73049a84e8798699ce3fa1b17345cc9554c45d631735ac5ad9d3857d0b59b611a0ba2c9ce19d0739a65985996330c174bf2d46748511a70adacc8b28578f702bd6751cb582fc8754cd30592341ce3dd6d193047cd339c6dafab193615331e2c618f5b5535f40b35b57d51c372bead63682693a70b326a932046ae2608274c1674c684e86d854cef4f456ae20658658bace82546d2657d11a70842826439ca98c304133c2faa997e196528853845d15ace870b62b6b3233259c0a56659d58cb580ba708a996b32d9d15e3056d0ad0ef30571334a9)))
(j 192
(j 116
(j 112
(e 0x9989995d2bc6d854cbf19e518ae84aade1161464aaae15d4ccab89e86d2bcb530c22c13d1b57d17d574b515d2bc594ad9732ba116cc823c8b61c194af25410a5c89d36c284c385a8a122c374ae90a27651caf2fceb17d1b315d5f45f4a6986bb861a5e30e29a618b554c366a98c31b361c930b715e0de678d98af3324fc54c9d2ac55c56c999b32e6c3986b585dd7312227e61c54cb593a4c84a9866d98e12a1b408b47424cdd1543a854ca38bdad64a8da588558b12140c8aba2692a4f4b906d857a8e13273aba54c254a69534cc2cc2e4a9b321725fc952bab593a39a2fa5ac49aba0da5742dc498389ce2a65892a4e80c756dad5acae8b797f54d3d2d4d3)
(j 119
(q 0x55cb5039c54c9334cb51b6ad83eaca069a7a5a95729ab885a8534b923a26d8715e30eb285a845acad68d28b55c45c57b0b297b2c5995ac2faad86b4cc8b12d45797b5ac2fa3e8588692b5650ad1bb54d7105acad34c0ad34c691624a8589875c4594af5342fac3aae6185acc327a0fa2d69e96a1532d61656a47d10a5c82fa5c9b64e9711a55d)
(e 0x4ccab95d060afe6656b17d167254b7971061ae23baccaca27630e6d97d2e227e3ad475742ca18eb39322ca16b055594c716a4c92a2fe59cb58b5a9ab8b4a2b632a56d992661820d9162b3b32b58655655c4132d589d5757b2dc16aa38cc82ac7393a07d2c427a2c932cc96a1995cda754ca68da82d5ad1ad274598b2132d297b5ac06930cad0c328e5a84d8af5ac35ab58bbace1862fc598618871365aaa64c82bd6716b53416a3baa6266a39623682caca21e31e31e998a396a2a6c3ab62a6b78d68c3aa6b385fc6959168c0b930d912a65fd8759429a13ad69722ca265a50d2b4e594cf2f616a352664995fd6b25432a4ccc3aa610e618c68c359461d4d19534a29abf93d2f6b5ae20b351c1ce5a8a986d96b1c15f5656ec2dc59af61972554d2641665a853597255710578a996a4c84c96b5ec9d574d3)))
(j 108
(e 0x2ba1a1166aeb3a5c4a68739a20bbab654cb284cd6d5345913325467430ea6ada254ccad62da30ea6ae21476ac3056d5749b04c8bbb3ab38d12de5b459c5fcd15ac345651d9060b4a182c3ace5b5710a51a2a6822ceb079982bd96d0cd8b30af4dd472d6ce85ec7d5355d2dc54c9e91d1ba095594a996b23a0b35acb3a7a2a65acdd7641f42541ce4a9661d151dcd5742544c9bae28bb84aad61d125553051dd124c5b9772d65a86d8598b3af6b58b99d151c665771472d6d2932ce85c828c578b73445c8fa059936738399652bc23c579d607536c678932e495534d30b3a7a3323324282cd6b0c312651c590e88b351cb5aba5a8a51e935a2a63a2a3aba5ac956746740bb96b2544d2646ec9b90aae80d351cccb3aae8ba2e266b8a0a573466861ca567435ace873c57b3aae99109d8c3916b98575ab5ec61c69ad6f492a30e5c56d534e1)
(j 92
(e 0x9d10a2643e96d0ef058ad6132be849aa6376b29a61de2ba599b64a8cd29a2ca0fa214d307d3c427e61ca98578c75ac6697d2ba3e9de14d7056d34429a5b4264a6aba3e89d4d426455ca995a2fab686993d13a2b49526a0b72655d03ea6a5754d7241329e861c54cd32d63ea9a09547cad16d335b909527a0a990a12a5982fae6991134a16c55d16b031c57b9a508b357430c56dcd07594232259aba166b58ad8508b3574b58619164e92a10ab6a9a1572b64ab727082745b49e8ae96b1864e9b6316284ef3043bc7086d8e12743e8384992cebe84e99ae28b38d12b599)
(j 204
(e 0xe71652d618759c6956b2ca574b71472d6b682bc638c3574b5a6a6e81f4a99ce474574675530af59c16ebf96715e54d6b2ca6e8b387589b54cb295a2d4d306d0369ba575c104ed9356cbb8adae65adcd17311d11d2d56708b95359cdd065dbb54d5b17d23a3756b0f4aa618e745771776b45fd6b57418432c574b31349d67454c6e91d09d147195474dd11d54d672ca04eace56d9d5f5d93842946185984d26c5acb38b5a6a2ca44c61ada1424d9ba3441b64d84d89513a7982e98669830cd30954741ccdd0850ba2956d39cc1)
(q 0x2da136474a39a61a6b28b69e21b60b396254cd33c4594a9838824b4af49ba4a82765acb296e6e84a8b296b17b5f5bb0dd2a64e94d34c6856d1e201ccb339c619a63acb55741a63e8df82fee297366c59da12faae85f8d318e30d530f75acdd16a9a831c33ab69863e8bf9ce15e5b8b28578b392abf9531e214d08eafea396b17f594e70e754c7d34c2da34c7d3dc14a7b9b610a2bc7b8d3374d1)))))
(j 116
(j 97
(e 0x19930e182c898b1c15dc61d7f5945ec708d35cc5ecbb88f9655bd5d18f0cf2662bac3ae6b58152778e1027ca96a5970e12cd8718b2fe9996f54c0d59a72dc6d9956946557b1ab6ccbb8d38d39bac7b222ca1872dcbea5e63d8b1a936a4bd7316f31ecb8d498b1770d4b46c7b2231e2e6d1b2e57454d8753431ecbad6b18284708778fa26a56ae663c5cd7d0509ba30456afe060ae6df8cd86c9a330ed9860ad663c8b14d1b17557f6d44d4ae8385bf0df9e2c38a92baa689a9ba37a6557d64557)
(j 153
(q 0xa684f58f5ac59c31e57ad65b86e834d6763c354d951c364b59670e196253459cd563cf30e118e364cbaa61522d45f8b386e8e63841566e95d64c2b56b1ab53465d3d2bc15eae86ca9ac886a8a9022cd52bc5496e16e6c82bcdd2ba60a2615a1b29e8c1294e7)
(e 0xbd99e32ea999518f5bc5cc375952a62c65ccbd99e32e5ecd96d45ec58c6cb2e63d3d0cf176ab839d7d0d2b7a5791d0a93923646959753469431c5786d94a1e2588ab952a68589ba1a631c54a3a0a6952699972f66cb6a2c61761ce699b25ecc7a7a3e86e8c71823541774dcdd0dd6449e9521821526c839c6c9663044d4af6a46448f96e4a8664578b7176508bd8c712a6c8a38b72fa13f2d62d6b998e1b65d85acbb39c5ec8f8c59ce58cb76a42d657a7a548fa2e6304c5852cb1b4e2fa4d57332e7387387398232e5eccf16f2dd9b0e0afaa9865d730af4f56b22d5d0b70ab26c5785b98e35439c54cc71c2be8e084d86a95e698a996b31c1a6d48595c12b5bd1f41a62bc2dc9b1aa5696b63427c0b334d472d618e9a95e2ca1e65dc34d472d658caf2dc594739c12fe6449b04a947644e15742bc32e5ec5b830e3a966709aa093136b58af34ce70d315e2945ac9b07d2a4d94f4b5)))
(j 108
(j 166
(e 0x4cc7598765c1a6c3875b2ed282358717316b59da5054ceb61cb1b2e548fa0e10c230ca16445ec316bd936136698bd8d30a3af6ae9d60eb30c2e665ce70c33acd36a41666fc99916116ae8a394259ce12540e12f614e5ed8b234cd0451a2234316bd99708f91a7086a5485490a1a25281c965c39d1f5cc166cbafe073b2ed4ace079b527a5b362ca9039c8b19ad796b0e762d7b19716b59c6bd8b2dc7d1c90d30b59c2618b59e6d98618d79ce16659ce165c1ce385632d61c2b3b4a1ce2ccc58bfad6bd92ada8d09b911e2fc62c891e91c22dc6e59104593f6e49b0c30c317653a3e32c31661de90fa5994a22eb3833461cbd8faf684fc30d876d5e91e96842fcc89a11a530e6e4b3794186468998e70e730c7d47c6a46a51759ca91a93456d)
(e 0x5ad7b08d18d39c679a61d60eb3756711a2d4b596e0b396b4f4950b3b6a17e9e8b5bb2469c230e3cc59ce133439c8985b85bb0e7584d8eb2d6bd8759672d619e16675aa60dd2a48d34c47439c9b16e2ba16ebf9d60b3226738b709b3cc51ceb14abd8bf8b58b326c39c67a261472dceb34dd91b523a574e12da4280e62bc8b37415e5acb714627c8d16a23e52822d8b29c5acbd92a2ba23e389a526c598235130b52bc12a4698611a528998c30c358c29c50ad6142578a52dce7304234694ae81666989b57426ca10d32f646b523e83e99a0a711a668ae87d26c5981a65395e10222c2fc9338422cc31961a61026696618b51c59859ad62dc9b2d56d09b11e057ad64d8459a62dc29c4589313611e619c25a824ca39c232e5b56b31e3045b96604595e26652c579662d6638c33843845ed6b26c384b72842dc698599c2285674f4d5))
(j 84
(j 220
(q 0x1b10ab96d3342cd5361c18f334659de39d17055d8f28e2dccd1e639cb50b69ceb585091f374ad0708dd7a42d69e8a99ba3e8708ad2d41a6b58dd6c41ce374f6b16b690a0c22a6316b59570c330e37eb595ac6858ca99864ccb58c5b62b697d0e74742d6509571b666850873b166e9822d639c2bc5289315a6183e8b307d1667383e8ad2bcd30b68fa658658509d62e623c644619421e651c50b16778db3354d)
(e 0xa10e762c0cf22d9759c21d1f19763c2bc529a22ce30e9e99171462c8f9c5063d8d2dad8b6a2a658c8e854dbb2c6c6bb27090a1ba087375532d61bab185cd6b1a2b395a18d1425696d3342bc32cef0c31de374b6ae647c11f30c27a619424685790a2ce16b234a137408d194af0b5ac66195a0b5acedaa3a23a38a1853d294e730447435eb9a9a06d21459d6d0c3afe08f2543e8d21a642a9a7383bc1d6b38b18fa658c7942a696d3340d354ca396b0af63c54cb3ada344853c40fa114cb12605899633c558fa73832c2bcd119e31d6719a1967147d1a41ce5ad670cb9cec5834cab63c8505acbb39c54cc72842151f17331e47cb58ba6e82d6428a539c8e8508a991d2155d1671ce23a8f81c9426e828463ccf1a636c77a7a0c3574950e72ba8e8438730af574dd2341b64285d23e2665ac6191a2ce5acdd5b45b4cd305a9))
(q 0x3bcaf16d1a63bc3e996284ad0b38af14247cad0ad214dd15d1872665ac594c316732c5accd3cc47cdb18b1427798216e3bcd11a51865ec2e63347d1636449e9de2ce62c30d1f5b46946689b3dcd50ae90a354166335b15b4e1)))))))))
(j 152
(j 169
(j 180
(j 182
(e 0x679160b93c4548d20e71e2458625853ac614c70459d631e998af98ed6b66152354648e10ef1c2d6b3a11619636d9316f0c7384a30cb19d5e54b0cb0c73843845485498673a660b31fc979790449332cc2d466af263d9d3ad990cf1c21460ef68ceb19d3125498618f68cce8bcb325a8778e71c28b87585f9c22fa778598c796732c619ce99ac60b5324224cd1e92b4214c287796f32c6546599d2a42e44447258933a549c234865832ccd2c43ccc916a1722c439cb53847f17733a1776c58b31217732c888db5bc39ccf32618a32c604b53bcab34c2b4548ce9891792b45e4d50cd324a7075a7647c6e4ca8385b166463d89134112385996741c15f59d1e4cb9812d4f70ad1522e464c354f706a9ee34c8905cb2a7082a59532ca70bf08734cb78c71115e434d6345c354638e715628e156c78e732c17e548b305499a558b11892e4e14cce5)
(j 190
(j 123
(k 5 0xd314e6484499a3859d0e096a4ec29ccb35427632cc09b12d589)
(j 105
(q 0xa939c1528888888898631a438b7967604e918723e57c21c7d1aa26ce702aca930e7797a17a24c739d65a8c986acbc9dec39770a959c8f8759895bccb0bd03bd111d25ab3a0b562d1f18723e57ce71b332c8905a8daa226755f09d14eb78bf055b6232ec989509d316c4844b3a8f88f8e0ade659c219764c68d630c32d6b78778cd15f75c5e4bf61d65)
(e 0x1773846da22226658c985bce14446598e13a05aa22d9af2a58445791b730ceb08898e67465cc303e9c2658ef0e139c39c8898a0cb3bc639aa9983344e9de2225dc53853aca708604933a429cb298d1d3286bc8704ef0ce926af9431d729dbf15f2f2222a1b0617a39d973ac186888bd0c198629ceb18932d6f0ef0c79de39c70b6633acb877b1299b0e1b617e708619de0619d236c78abe09d30cef19d65c61c6ecc3b3a708c3b121c26246bd971dec998e1b33846ccc51de3166755f113316d1a960e719365c6cd8931461c65861b1e33acb9de1ce19a31d1f1de1ce5f9c299818a32c8b65418a45879152618778cbb1e99862d5f0d69dec7b0e16a648ea9111110c56cca1b8a675790d8a761de6585e8cb6747485485497a6b511274eb6ac5dc30e978c39de63c674cf6cc6146d5676241e2618598c32d45e4eb57d63)))
(j 206
(j 102
(q 0x3946d8888bd3ac39417aaf8c3a2275875ae254888844826ce517e40aca10e5a8f7196698b7957165081714d69d630e7ba8605589b2d42d42d4b31ca478f22042f23c93a040a3e598cb17e448174891964442c6888cb5c4a93842045889d2ca31e5484f8b51521021a66a912274bd09d32cef)
(j 86
(q 0x2d56330e274274d59871921b6b19523dc1f4e5065952458324a91fc2a4618619b615247cc70e51ee678394cf1fd970f11ce18631ceb0eb36c0f2539caaf85a8649b63946a87b99ea18cb95f2de5e45bc5a8759123bab28cb0eb3ddbf16f64c2c6448a92fc0afac66191251c5ac449021e430ca922cd3)
(e 0xe71d60cb58c649e21ce325871650a736c638cb3942a43c4cb1920bf2143ac69192b2821c8f0855942d481196449a60f110a348810c72441de5a8778e525c21c58c9b34c89354bd15f2e663c2f5810e90bd36c26cd51960eb57c32ca9324324f485accb2a45a8f734d9517331e0ba24c2d6658c73946d8c910212629c8f8b9996c2b2a708ca9b322232e9998713363c23e5bd6b1872de8886ab1e45854861ceb324658b59b635436c384c73a4728ea064b2a5387096a2ae8b8d5b0e9db120ef286196698f735432cbd0998f730e6a8bd1d2e08e08d33241125e8af9aa3a4c7834cc31363acc918f3bd8916b22e18e61847c4a98699831d11192214a7385ad2741471b62042496b1f43a82fc558ba4a95204aaca6985498e748758f71a664869833c9510228e20463c932a461c409927096a08134cbd07798e3dc7085a8b10b52f4d33551d)))
(j 198
(e 0x7145683c8e905ab0a5e4ef6e455cb10e938434c6387794371418a3848b16f34c678c73a4334638e51a66cca195ab58708e51960cb3dcb18e568c5cd870679931a631d972e6b5b123662ae38ac998f3bc7082d4e118e16a16a5ac2d58718e7098a34ce9062862af2d995a2ce18759d8f62455d4324c624234538548e51a6568bd6543dc618e15e434d6b36c1960b52ac896d40d33a5851b530a548e51620b52acbd2343843aca196a04796a3c8ab34c3bacb8651716d4a933422ccc870b0e3342d4d30db19a39ca93143a434c610628cd185992b416a6686b4cd384628bd5e511)
(e 0x2ae32e34c77a662665a8b193330c34d1761457c6fd871de2bec485891f031d2f31ed998a31ec486189d1622e43c9de6587594b0c51d6c3877a664f8296d58bc9d64e8cb95f34c1464eac60d52758738465c302c394e7b83ac234e510a65863cbc84598675822cc54cc1cc624cb1866995a14e50cf70779ca09b32c32c7310e30cd30bba3e196998a33843bc6ac4bd73384c70db19630c588c91c2192c49d627622cf72759506c4c9b0a5e4d5069b0a888d8864c2c4d3614d52f41867594318e3dc57cc399334cad595ad16b3663bcc3870b2e1c25a8658c905a90a709d60b565cc99a60cb316629791c22f27785391f65cf70eb3621963627b9a63627787b8d30b93bcd5034c71196d8863ad670817a29ceb1b6d9875abe17acb95a1865acc38e29b13ac61cd33a5850c90e090a708588d31727482e4639d2c28758af9a61a62f5970d3704ad5951d)))))
(j 178
(e 0x3046a877a8e1866d86c4e13242cc6c4c933a75870ad61a61e47b8e51de1c2324eb6a428cce8b58a333a2d4d31815f434d8d0d330e30e34cc3302759d20c70d31ee305b15f4ca8354b361c1a68b9874443dc698c132461d8f0639a66356b6241661de658c31b64b86bd793123aa2f57d3026346342d58961cd31712f22da6257d28c2343a4604c3b726a4c498630e604d48af987624b51f90bd784c0af275ac631a6c4335790e51b15e4608cd3bca182b4e5056b7a60864b3a635890c10c13a45ac6d8e9146dd8d8b1e1865ad890f73259b1950e50bd0b9395790db0c719222cc3305b11b3072b62cd9956055f03bc394778e76f5796cc26d970cd57c3345e55f312c78748eb324634615b133a334e161d57)
(j 182
(j 153
(q 0x8b11f34c2e48f97f1962de2de458d331ce10c499629c598ab0b931ce50d33cc55c888ceade27ceb1472ae7786c5670ef64ce70c48385892fc8b05fb127286a8e50c339cc10cd35615672af21925e4c696f312698a383f993182bf864cc163d9966c5bcb1864de12c6bc8b198f32e5bcbcb7a1a66f5890c96041c236255932366c48758a944431c22c47cd32acd50cb9aab881c232cdd9523e85a9bb354384a56743cc778c79ce354c16657d)
(j 171
(q 0x604d894b1710c9655731bd1c21866085a9ee1b616a7b99216b3026f59b63c5ace5197356b1b1217265422c32a728c11ee5c90e19630dbb2c63025ad8f0c11ee58cc96e433aa58c4b7a0a364c33d8d2be31adcae20c49b65c8cf17e304ca8cb39579)
(e 0x2ee699c3061a3e5cc196d89ee5a864872866992d8822cc322ec48609b166417d44ccb17d4457928c70cbb97317d5e432d1311f30cc70624e72d45e4cc8d18b59bb6646658933a5aafab18be8af98619d4ecbe9115e41996757d1895cc2f2e18bcb2e88ade758cc8eb0cdaf2336ccadec9830c8991f1b1312b98cda22b7b1a3620c96e4cb0ef1e23acb98658eb1deceb320d33851f3120ddb3245839989304698d997d58ce719b31a362362bbb5664c226b797f0b514abbb3a19d1fc57cc996719d5f4dc96a3ace71991d7366c687294632e1ca5fc9b3166385f4990ad146335ad17d2a5b147c1de31a739820ad39c32c22ce16c4d30a33946c4cc89931c2b45c8993ad115e54b0c297239430d990eb16a45cb5ac62c63dc68ceb3246b43ad9b5e581)))
(j 184
(j 177
(q 0x11f18a1d2c69870444c36bc6146758d6cc4bc6ccbf61ce11b317931a6ccc32d652c222bc8d9b0ac39de1772debc8b3b0ec48ce85ab1a5ac3aace86db1a618c68699dec3b2e27a0cd45c7586685ebaabcb3a186d6abe3765acc98d796f6757d)
(j 153
(q 0x1c22de698c4b326345bc2957f3bc6ac65c6346359734d1f1935fccc8c6aae0c36f45ad8d069986ceadecd8d999908fb325bcc98c13021996743ad936ad975f46cce79891925e4384384c31d6b78624c90409d6698cd1aa0be93e30d112ae654e10c08c34f4e95fc5f45e4cd05497d1aabc8c13125e9813bd87)
(e 0xbe8beb32624384c90ef63436ac383a4d4b0ebe81d273b0ec2864b3a6242ccd1b3230e6258d2d45dcc28d98d9b7ac998706bd733359919d6b4332afafa366312bbb1abc82f430ccb2a430cb5b1222231abbaf20549a68898d0bca22186699461112a4c738419acc8c10bd0a7186709a66d8bb9ee1861562cc5f8618c090e6996a2222bec098e1772d58d3a417930c32587444384c48c932c2a4bd3ad6f1852f22f222c39c36cef1d2608d5b123dcc0b3a61c5e42d45e4cd0d9af277b3a0c999d2a579192c482f47095261c2b4c9655bd0c3b2e6e419ace81d6e29116cc6098a17773cc39de0c319e36cc11c2c48d99871b36bd975e41ab30c6396a61ce963557)))
(j 188
(e 0x1b16b43040e134db10e166460a222fe658ea873b565eafa0b533c39d7f63461c61c70a5eb983bcb51d613a2b45e9a613a2f4c70634cf5dd7367434c6c4e50ef1773947086d91376d8d034cbd3bcc305a97a32ceb0758c719219630c598658c33bce12746084c828ca939429c659d65e8274618c73845e9420c73943245e9d656b3a0619d6658cf0eb34c32c5e9de199362508cb0ce93a332eaa227085e982beade0e51d6cd8778eb09d2f4274c967581)
(e 0x55c674624ef38265c66464a6ab78648638f716f3ad891b31b358c5f864888986b79a6111186b196b31e77b0e1ce6ac7542d5992d6b18b5b2619958d8d15f069966738ef19616a34d631633dc32c58cd319230ceb18ec386c5890324eb18e0b5784d36e4312618e16c51103125ab625e888b1ad4878870b523aca103a4c3444678db0b5355990c49993bc624305994d43ace116b22e2acd332d6f0d319d26a3a43ad891a933a664749893bd6f60435417a75b120c69e68882f4ef2d461c3bd6317f59cb7879aee659a61de73830e54b52362c485f8705115bcd31a958ce14cd7d069a661c2064a223a5b97844d5b10cba22ccade05a93330e77b32b18778758ef0c91115bcb59a61a674b0ec08c38ccade16ab1abe032cc36accc8eb5bc5bd3362585))))))
(j 163
(j 153
(e 0x17d0d5664654e9062dad3ac6a854b520d3304758d51cacc834c6a9736b4e95d5670284bd5d4724c299a674c0aae1aa2ac698b32f65bc32c738af5dc1e665afe1720a915e2ace11e63ad111a539cc08e18e763d670d536215615e6a8cb67460afa102394675991992a5c918b1e264875832d9938422cd30d33c42e4e519a1ce1de66982dcada0ad0af09d0ef5ecd3354112da97a0c915a6586a8cb1925e8d33c466b5a32a15ed6863cab3942ac2adbf664664b90598cb1926a8ad157654dc9e21924442ac2adc36556f5b432c3bc25c5f8ef34c32c7785f9a6728798e51de668384e92bcd50668668b313a698cb2c42fc7482accb385770ca8e109d3a4d31de6aadece8136ce84db561a6758ce98f5d417e69aee5e86983559d3bc34ceb1c25786adb105893ace97519d16b3bc2bd8f354cb0d31aa3840d2388e11aa5782bcd32f4e75f569)
(j 139
(e 0xbf90e38633acc82e5992acaf0ab17a6ccf12fab48b4aca35647c70cb58b5b320bd3557d1a55fc5acf15a45d55f0c92d2c0b3e066c7915f5ac2f58134c598db196cf81aab896a5b4b2b16166594386b396b165604d31de32c3846043859d2d6698cb0cb0b134cef0d35b5692bd6f0354be9362ea0cc93670cd52deb48a909d2e4e50e52cac58b486a9362d247cab0c5936b284e9727485acd50c92e42de5f569274e11e269af61690e928c2bccf19f36d6f3163c557)
(j 181
(q 0x3545587395f2cc594af9b61991567396a0558664ab5a5432bcafade0a719d3a4d4b3e2e66e4c086aae20b91e23faea0b68b5604b95953f1111b117a395655bc3343bd931b93c467ca18cfb2ebe8888274ef065afa2fa5a9a919acfb3a5cd9908722232a5f5432cab7ad26982cc5385bccb1cc3bc2f4cf26c5f56516f192bb9a6bd83547786a9ce5787899e2d25bc7899636d57)
(e 0xd308f9a6bd8bd8bdb32759650385b91d6b28b9b32b782f4e50b919f35478844c8b16eb78b984eb3ac981f4c50e72a44eafa698628b913a5f42c4c08b29b6b79d60e51deb799316f3acaf5a433c658db0e562c15e275693547889908f2262e4789521e264aae0659721ce32c32c73b761de66873b4acc870992172abada1a616d34c695710d327e73b32af8be8b90e132434cbe9d2b285599d0a30950952ac5c89b11e11e499a61131366991606aafa6995e708cb0af3c4336518af12634c34c3989b0e18d5302b795e559de0f215e28c4991e136699813dc1560896941c49b354d314b2bcab9ceb48b69710d357c6a4898e92f6b28af82cecc9a6b68709a95953f1656040cb72464ada604b8aae2de1a654854a3a08f0eb44d6d0d339d992e22f438444ca96742042acd31930e1675850e966434c578eb2f464d715f569654b5))))
(j 165
(j 153
(k 6 0x8f6fcbfb1227c61c6cd670d9ace61d7d089354e70e70609ce558739a6d382bc559cecd873b0611e1d2578699ce2ec658c70e127d77)
(j 188
(e 0x679c23ac3325f4e11aa2da609ce14e798332b485eafa53828ce119618e79ada1ce5aaee2e2c18e89b935a6ccd09773125f418e8f99d18b0a5222cc9c23166644457d3bc674f30cb222324eb0c59822e26a86a8c55f4e75b435a1c288aee1d62f4658d519d3cc2f4659de16a3545e9cebead29781c2888c995622217225ecc99663818e2e4e14458b5b4274362b68549ce708c49110cb31213288ada6284e9821e639cbd1895cd7d0ce8ab5dc2f4db25eb7a6a09f2f43c4798758e12d21d618a70b323045a4bd444354789ce0d53126c4e147d7d11f2ae3323ac638758e75f47893e1892a46688b0931ce6985298e70ada1e61ca1e2698db1c28f8990bd0993c4e76b427c708bd0639692f57d0539b6b78408c11420d2458cc932166709aa1820c117a45952264508c93c59d022ce133c63870849a3e6986997a17a7342f469b3a55ceb05999e788608bd1e2354e72d55f)
(e 0x11f2e22d2c18b89571713062d26657d5b45f56339c5bc15e31ce119d3ac778559ceb681ce65d99312b6afa978b48739d61ce678cc96d0935a458ccf17d39cbb1690eb24c67c5f4d539cd316306a9265f4739a6b8abe1b358c2fa1635f4e72d455ae23cc3926653d1996b439c765710b39ce47cbf99733accafa0e72ae33e49a7ac48e49996155f08e8c957c5cd895d41c2204222bb9350c2b62beb725c8af870a5e12f384a71320cd6e4f332422239dbf0e71aab888f8e70e767439c6e42659d6fcf30e70d54bd115f43cc2645a9ce674264c723eaf8d28f35dd990d51522e422c38472a5e59888b2618e3ad7d0f11c2648df824ccb17d47cb98369924d5b12ae1c22958d2645cc6585ccab1aa739572d5895b587)))
(j 171
(j 120
(q 0x2da6783bd3d32e1922a4bc8e55b56b0c39765ad890cf0679522d25e9860c72ed3f0b50e55a53d57c19d1965a8cead609b152ce986186c6ad21021ce548b59cab68674bd0e75b432ce55e53b02f5c95d4192dcada02a4cb39c728cf192b689d1cd2f41f59d62535)
(j 183
(q 0x16d1d2624b2861ae2c786185a874986d19131964ccbcaee0b69716ac63d692ea31e324c130c89861af2af80832bc459c22ea22ce930c2e66199e15f0e94d4c31ca6382ee9a9ca65a2e0c12ea3124e986186386106c994625cb9a2e0c130d4315f5e4db0639b633c4d46fce930d6b)
(j 197
(e 0xeb1c23a44d436c8eaeac484f4384759921866db125ac0bf4ecdb6543844ecdb4756917719b6040eb2f48eaeac48668f719e3cc10f18654b12276519c22be7586ccdb19a304e55b431e186cd99516d1cac4a7616a3dc70a3a30a4745b4c28e527ac499557c36d6b5a4b911d16957c192b5b123121af6256b1869a8186b49c24d4baaee63819ab6abe13a3942e4618af17e708e74ec63af20db1d239415e5e86d9ca32233c9550c254729821e6c3972b2857c5cada19530e3256516d16d395772d6dc839464adac88728c11656749e8ce97ac483246098913b069625c95b5850799b515f4f4675652f430e9d83259d57cc48ceb1e1876756570427a5d863cbb5b4ce850d172d66d9ca1652bec38af84da763bd9d615691652d21deb5aea17a36c36ce50b297a3053b5e4d5)
(e 0x6c46085ad851ca2d6394c12e436c4098972415e79860ad657cc905d8af61463caf8b695f61587064abe0c357d8f674276ce8d58f7615951851932be624675874f4caad6b48b58f35c429c6197113314eb5aea33a14eb68ce96d57cc485b4e55acb8af21974f461d8926a192326b49355dc346b4abe0e2b0e6253d0e517a32aaf9890e55ad9d35420464824440b0e324728c16e45dc5ac9ab726386159519557c325775a431cc78a91bd0d57258526a1631826a98f395895b41c1060ada72b1223a74969355750bd0a72d62d4638e94fd7105d4bd30a2be2da9d9ca5c4d55e5b5))))
(j 161
(j 175
(e 0x3ccb287496d0b51175b4b585b4c361d990e519933c68dab6241aacc8eb0bb4ec3ac888c49cad5af21a53aabc98959563075b321a6bc8759b662433c33cd30a736d6d0be97a5b4c30c35956f0d31861a6bc829d913ac67c244bb0b343c43cc306d94e322619d6c78788c910f1925e9996745e4698699d219e728699e636c34cc30a713e75ae61d6b2aea0f16b433c778789863cd7d072a1e18734c5d877a1e6a819a5d8d321e77afa18619143ccf19134cf167436c674c35bc5f464830c5a93ace9d60cd43c3a4bb0f10b10bb68d7d3ac67cdb4ec6546656f0e51d633e6d8e10cf1b6b78cc85884d912244e53559d0cc9c23bc2ee699b63cc664bb066952089274bd0cd162cc9d6bea220c309517a75afa2fa6b56319517d30d6f59569)
(j 178
(e 0xb18bc96b43cc98609ad27e5ad7b01fc458f31de2d6609a63957b1631de518bc9ee1a358ceb0a72f62d53f2e43aa5a8979d61a630c5599343c43c3dc4b8b910f2ac305af4bc6bd7705dae6156879af63d7b0e90ad3725cb1a0c9872972c695a2d60d5394e0b2e1aabbb3ab4b161a335a5d5931696ac34c2ee699d221e708eb1eebd82d25c8c12542ee6698f6b40995e45dd693bcbd58d7d0b719e1de5585e9a663c36c36cbd0db3546785a99217ab4b2a15618215e748bb88f6c4950b491e5e9861725a43542ac618b934c668de9d22d26dbd21692ac2e4b49a636ce55ad6f)
(e 0x332bb93b0eb4bc754c690f0cf1aa9796f16f5dcc309d9d6384698d50c368434d9961c998635a10b52661e2c6b5216a635b95ac36c888c38bc85db0ebba5e19f2f45dc778bb99e36cd9a222f22f422261b0e97afa05db0e21e0bb61d2f30c6dafa0e930d774ec6643158d0d79769d8878af1de1de5d87890f15e6783bd7d1aa0cf354e51e26985dcd336d9d5ad690c316b33c8b8708e54bc354176758e54bc38454833ce16646d8e55ad1111725eb9815270986394334648c33ac6da76b68758bc98f4bc33c332ce98f5f45f57345c2fa8b9335dc2d243cc30cf34c21e678d33c433ce91b62d2624e55ad75)))
(j 159
(q 0x19939c34d812ca18e16e1c2889a61a67382156d11213b5b4b286d8b99caba9721c210f18eb6b325d4a90499a639c6d8888db31c78b1218e64b2a538ca99d1994f42dec48b91d2b2824db113b065489354e731eccada5a8ca85a8bb664b78b998e332334c488897a1d2664e731e5cd750c71910e969cccaeac0863a7a1a629c5a873976276604b90799aa34c649e20bb21e0b36fcb5354152708b52e5990e50c95ccc75b56b)
(e 0x30dd91a6bd8758da9d25bd710d317a31e069b6ab8a223569daf6c481d6d19830cf0b134c63cd5276bdafa2225bcc3ae2cc82d59919107396a355995f435461ae20698b5186ccafa18639d7161c2dae4ad6b186188b8bead60b727421cd50b55f48909d2a4649a663c30cbe8bead6b18618699de18675858c9331e72b0e1660d35f4176c49aa6184b8b79ca31d170619a63acb56ac2d42c45e9ab0bb96a69afa0b55ac43cbb1b317d5ad633542fc1a6e285dad66a98f2fac39ce16330eb58324eb2d42ec2ed7b0bb61c8787897d3acc34ed69)))))))
(j 154
(j 157
(j 188
(e 0x3ad6d316a6875ace069c34ed49d26db0e186739760c54dcbd9ab1f30db19613a648d38a9b325f8708c34ddbf61c19c6282a6ce8b931497062b7617218a74b4e37e37e70b3ac38c3af6af8c98cc9724dcaf0e4afa2fa578744bb26ec385f9ca1ca3845a85a89d324146ce98acc85f82348f07f2fc4f9b603f8ca6649d3240a32748f314384af1ca5cb3e7584e8cb1530a915339d8719d1b6cc87395e6280fe5c8c52745f4af0ce93a315993242bcd117d0b918a32c4dcaf73c2fc5784e86196a2645d07d6c42fc45a22cc814e618bf54c5c8ce8c308b444b502fca754c152a685aa22214b93ac64ca1855b3a57b0e7082a42a66247d2e41c4b317e6d84c8c183fae6664b92fa658659a272a1e15e132132cf88795209928c4f9c26d8b50409462a4bf0a92f4608be8ab32c14233a5f8c5384385532da1c26d9920878af2accb1c27284dc314db384d13dd5d)
(j 174
(j 196
(e 0xcfa6e488e531a31a67cf11ce2d41d2618f309d39c2757d1721d29b870cf10af39c6d91e0db3a46586d9e626e54ce727c5f41cadfada5faae2ee37a61cbbb2e1c365d6716760c2fccc85f8b395e15e274c93c49bb7e0c93c4352a19772cebe8bbb320c3326bba6ecf9d60bf374099274dd26e1567295e11e2ac9b8c136c374344a332411e3257d08f6bc9b9d67b8c8867459875ace4f9e21eec58d78bf1ee9b8488c913a8f8c385f9e23cc748e52e57b0a313619d2fa54cdd16613a2f4b90c1a86192cb96d314eb17d1e26582cc61c2ecaf0c9166cb98330c28cf73c4d11531530c526cf71720c3a6ebb97d274cc9b6089b165b45993d2a43168faa67380b762cb936c5f8559a22da2cccb3950f)
(e 0x1d2384192758275c95f4609721573846d8f362c36c27430cb90953245f8cb1ca8781665cae660c275770b92da648648e68952e57d3ad990f71c1356be8beaa61ee3ac9d1ca17b30e618cb1ca7882da5f80eb54d371665a89d196ce9c21d66d8c109b8b993a7583dc26ece9d65a8ce93a7098a18272b320eb26416a708d799919930e599d6888729820c53ad4d0e57640d2e28509c21c239443c5ab0e332394c99d64c83ad870579c287a9ad49721ba1463ccf708505dca32ac4dd533dc36c5793a15728c5b8b315e5a9c209f177186478ceabe4e857c9d54c6bc4c83149d12ace84e90acc82cc9f2bceb32581))
(q 0x5acad86d8579c23ad4d2da07b99262cb5a9a18729a708e5062a9a3056d0758bb9536745098b17730cb3a7a17254c78ada64aaec09991871a222e1b6192ce86d91e2a6b3830d6b62d810c5864b36a9830e759925fd7d0cb1920fa688659ca78861ceb0d118678861ceb32c6e8e563d6d059d8754c68ca31e611e314798f10ad96d2a4e703156d3c4459a20af5dce930d4d55d89)))
(j 137
(j 165
(e 0xb79d65e85bd5332c0a9574e533c07f33d5316715e15d59d0f0d116743caeb2e2ee59d9f17d61cab08b15e5d53739c11e2fa57b0e1ce33cb516d5bcf30b981c2cc8c15cc7299e0cf2de7082dece95672996bb81c24f8bd31c1772fe379ca27c5dc5dd6f3accb0ce8e55cc156729963a4cf54c196b781264fae6748cf3cc5f4a9abe17a30462c67c87aee5586287496a34c2bcd117a15e2d4cf0a530456d7f1b133a3055f5f419e70a6e1ab0ab5dd0f32e61c17ace8ce99eaf82ccb5196bfaa673af22be0e92ac67cbe9ce9989b87095633c39d5f0c13cd790e90738693a4c50c7142708b98678f331c156bb99619e32ce72a434cc481169b9ce5497a1ce60aba19f21e4dce734571)
(j 166
(e 0x18121e34417287af215613abe855ae65845c9810549ce0db2e4584cb3950f0e52ec394336a39730e95acd32bc0cfae6bc9c21795ccc09723a4c75743a40a939da7314658c9039cc515e32ca90b318a2a4e10af3a424c4f96115f604d584f95e32cb9574eb01815e4c728460459dab32ce119e34479814abc976748659a60bc942679ca18a43c274d339d7b0b58c0aee3a4c70bf98f5e45ace934c172a39d60c7aeebc9ca1790d362c62caf2ac5e49d39d33)
(j 163
(k 6 0x19f2d635266433273b3eae85c85e8cb17e18ab8aba7585759f0cc89b95e31664cb9574649d6c08b085b4ceac2196ae8b515d3ad9903acb52d6cc875992c08ae9d2b7867d712de302be8b797d0eb0e12e58157533)
(e 0x1ce9b86258f2baad8ad8adb12bd80eb36c798728bd6755d6256f0bb9322e58102e58157439c316ae9cac4ad618b1ce1872cd810e1312ceabab0839d9957c2fabb8bf8eb0cb1a92fe63ac20930db1265fb7e15f264eb6043ad8961c3adab0e70ce9ce3522c2709875cd791bd30e39d890e718319d099665791872e4e104997219e508bd3958143c574172658bf1a92ce628c95e405e9b96a4c0af22e66058961c4bdab31c39418273b120d11422e4e55e46acdd04e8db192bc9d687aea33a1873acc91720cb31c1b62ccbd19e132639ca3a4574659d65cd8918118131c60430c6c4a318131ce11e619528ce9284394395810c09cad38b52f46045e9d6182156708a30ce8ab21c67855855932638b6850b024b8b99167283f84e90e17e97845aea61ceb32d795bd53))))
(j 117
(j 192
(j 100
(e 0xbaaf261d5f1670644bc93a13ace85c98aafa9a2ee5cc6ad5f4dd5d0b796d4cc1ecbb87893eaea8e0c392613a27dd31965bcc30cb15a0d32b432c9d30c2656d17abc8c78b393e33661d6f4cc16f21e27c9795a5b5792fa047adec3a7a5a8724beb560bf0b223c6293a1327bb7e0d3214214f716a87abaa98b68a395f05fb7e57d5309927c57aba15f2744f8639ee2bcb50af17e31454d6711e27d33023d8717527c790950752fa1464a91e08e638df85d5912e6be93e4e8af30d57)
(j 76
(e 0xa698919d12f31a2f4ce9875e56f2ee1996b4c4ae634e61cbeacea982f57929aaf832d4d5841662e43e89538462833ac59773260db4dda713765cef1a91a918a77877937166cc831418ad4993664ef5e5870f70f2b5233ae4b0e126cc9830c3af2bba1e1ab18abc89509366470d9d17961d5f54d5d0d3332057972e4862b323321724dda925462ca99992be3329bb3aae8ccb2aa385b4ae94d61c3ccaf1ca1362da628d996732c18a7b8bd13e6d8798dd2bc36ce562557)
(e 0x13a57c186314a71ad36659aa609d584385370ba98a1963149d0a530d5302944f99634c61aa6568274e12d4795e40c51c26198963cbb8629e617530c13a7094e13a4f9b632a184429790ba8ea2142f44dda92555d0c39755f463c63c4fa66b6862cb30e14dc69d5f13eae8c996d09f584baaf23e8889a92ea614b38b386a4c50c51c227dbf575610c535a38488af24e8bc95aa98bb862d5d54cb786d8a9b16ab861c69b12b3a7a13e2d413eae9661669987083bc7d36d8b13359c2545799526662a8e1332ba478574952cc15d2a657cbd93af28a9adabc849824c459c255cc307092655c5798e3525e4db17932c7d0db022db30d3254931ccbd82be1455d27461d573844bcaf03e8f20ef5cc9793a09d54d7932cc5534b9)))
(j 197
(j 188
(q 0x57d5d15d61c3565ccc791157d7b2ea0e5332392c38648bd6ac2f4628549c2738e4ae6ae8444734bd19239da71eebaaa61cd584ae9531773662ee54d875cc5bcc397b1c91c961d5d4445843cd5d2bd430ef2de1a6314709ce2bc5ccbd3721c21c21c2c392f0e134cb90a515a2da709922f431c5e8c915a5a97b4454b)
(j 176
(q 0xc48708c72d4d88cc88f0c71a65aade1a6bd85caea17754c5357b0af5bc2de458af0b943cba86adb15f55730c2e62a666cbbaaee48e4aea5bc356ab830da54f4a69d22ee54ca6b521ce33a5cd6f665870af0bb5cc5cc66ca98d0aee2cdc92e46bcc3851c88b3630dc317674834cb51722f5890a9a22386a39772e6cc8cc8bd39d5d)
(e 0x1bd5f5576442a41ec619922e45bc5bce11921c22fd7732a14727ab79772e599038573192cc8b97242a413a5dc3eb925c85c9993a5a157461c3255715f193266a5854987575995b4724a38a9b32322535b9352ba822239d7b1115bd3d2ce1992be888a6aee2f4b98549ceae839c3145e9e2ae85eade1e239d3351c39c68c34ce72d40dd2eca918e1ce628bd192ae873a66a5ae20d5ba6a996f29616d1a32faba986ab8374b6aaeca8b38a5ada53454c5d45799230c314e755c52d711715bd330ef0cbaa63cc6bd7755c2eeab95e2de0c32bcb3b0617a798a5aee336ab95316724d9d0b70a196ec186396f0951523249d09d2e4db16f09d324a194b2ae7987790f54d110bd0ab9672ee4e95218a78857a6e54ce757589)))
(j 187
(j 196
(e 0x2f252aa62fa052a865eac20c92bd5d15d5345e4274db52c5e4cb95d54d9d14d0ba90ea9b1e26630ead899afa19d5f4574e90e4b0ebc8172bcaba5d5af54c266a9ace2a6b0858469adea1834d5315d2f26da96888ae8d7aa635e35e9996f5e461c5f553314534a9ace2f22de27d5352ccb0c393e4cd730bf0f731454cc70db3243a418a4e99261843cbe98618e2bc56c9993e264274b532413a619b6528c98c30db43c11e3bc5790f30cae9335f4bb55c2ae584ad9672741964f8bf54c2f5371e223c59c59ca69e221e63d5310f17e2bcc50af4dc2bc5f8629a62d48f2a418a4e8628e554c315375e4e7)
(e 0xb398e2ea30c725335f4b78ba8baabe2eaad8478e904c8c93859d5740fa708b906d08f50cce9922a6c7adacc8bd8ba8ba8186ab94d314a18b6932c38c396ae4862aba59cb919516f30c50d871435ec2e439d37132aeb3209eade55cc31375744f4ae8c71a65a8ba95d1872baab8b52ece95843147885cd5d36a2ce3243259d3c4192aea6e585a90cb1c22b46e81f46e8f1674a919233a478a38c93159905a8c3444ab8af161352ae8ae864a2263cb9b3274ae204445a96e30d5f5bcc797318d0990af2a44dcc904ea225c8998c332c2bcc509b95273abaa68c79990ceb5e5f45e8d7996b78b7b2617e0a76b465adec38d785a8d39ad2e51132e0b96b461da95cc17e549ce0e7192d497aaeaa61a60c74452f029ce1444db056cc99720b9274c944454cc727c5bcaf0264bb0b927c29c639c26dae61af54c16f21d53674b99961a654ce752d79))
(j 202
(j 171
(q 0x392be8629af0c3674b3ae2648beb722de1c92d40929b97d30c1164f88d1865483e9e2b89d22fa234ae86396a18f2e42e4a514e1d25ab7230e14adc8bb264ecac21861752a4f10af17e9b82ea9b8b966c1eecdac25bcdb0438b6b7eb78b695d13a5d4f11ab1ee33ac3ac20a93c4e73cc192b68b9aea266b39970d7b3a5d56f54d89)
(e 0x2b6b8b3abd8cc8ccae217ac4ade2e2b3830ce958460c44419279864b06c48d7b32b78b7af619d6256716717b2a4e7171332afaba0bd222b7888836c5eb12306ceade5f461d99191186b9aba05e9860bd5e59d5bc30d730e935230cc4852b32c385e9a72e660d5d58543171266332ae83a59125e5c56f0c1aba183575990ae9d26656f585470bcb261e10993dc5a97a25e33af09962e65e5895bcc3830e52ae66ac172324bd18f32c17ace887ae62485e8ec8a532ca95e40bd196bc82f5796a45e4c32a4449ceba865c65adeae8b68b7ae617539cb9af2cc82e41965cb725e5753622bac982f4b92ba6258716d0e75759958553))
(e 0x16f0ce830cc398adc9e22ae63ae2548b7878861b622fa3c5335c4ae9922e40b331c2cd5301f55307d2b59d15350ca90b315f31c54c8f3244cc50d87187574b944454d8f6642ba2ccc398f664574392ab8cc9a9574c50c39a636c618c1abaa1972b0816a61cc90c936d5717515e192abb1e12f314b39730cb98a59d5305d54d2e4a9b1e658b38b38c52a4e7054cc52e6998b9b0e1874bcb98c39cea5852ccb2a6b78c7a860af65c116629ce325576e423c549431ba18654cae992266b38b94442cea996f1322665745a8699122648f14b1534ccae8a6aae63810e294619522c44c8fa788c38c3857986ab96f0c7574c96758915f0e4af65d54d12f04d8b915a6485c9c2888324f332c2a4e752c2de3259d0214b938465cc94440cb5bdb131a5d5b902fcba97265865992c7832ca50dc881314a90c52b46743c96a16a10a5495d384e754d79)))))
(j 112
(j 192
(j 100
(e 0x2222641115750f1874cc2f24e84eaba638518275b10ab2155d16a7b8ce815647a225a85c8b30b92749915d2542da6755d13a429a6a98574bb8b7aa66986c45088513aae9ee2ba5dc26eae93e57a8e11e11e578142579866384a85095d31c28c6595e4e8ae8539b618a5a85198e1b64e9eeab84c99d2f22144dc2957d18b214af062aae18712a15650aba142ab85089b0ab5ad3331c9d0639662a6518a993a7b8ce8c588f9864a82dd7919f23c9d34d4d)
(j 188
(q 0x699770a30a131cc3077b0e998132698e51466c59b0d318e2659d2beb68ce84c9a6c68e8861da915f0b517ec3a2213a13a4cb62f285aada13218e7547bac262832c6193a3144dc34c6649926c2657708b1326196a1ee5fc4cc4cb3250b3aae872854cc74cc3063ca6755331c998af61c274f7024cd98e28c25c8fa21467c9986388b54c9d34c16e30cc7116172878639463dc0fa619a61b331ca15ed4d)
(e 0xd309d15630d875ac5f5770d32daa98c3ace2daa38a9830d5319b62c9d14d5cc5aca984ea9ac387b8618af275370c384e98aa6afaae85ac392775bf0cb795531dd15e9e82bcf751d5d5845844cd530bb9ee34c57c306b08d6b3a638f726618b4441469bb3a87aa6aeb3255c3624f4b0aa655db904cd535b4724b6aae0b52daa9869b8a3ca51c54dc9061cc754c87b32b08c89c52c2ababa0d4b0e34c2bd6f2f60a9b72c3aaeb08574950abb0e1163e96a116518af0c5aa6698316ae98e34c9d2ce88a7a051867c7f5fc4cdb30c23e81f4c58c591e4992a316428ae83fad6266c397b274d306296b5ec5755702cd91254ab93d2dac388f8c50fa9985cca9a6617f2ee998e533eb58999772e6316a9b0ed498e1472665ac4d0793144289993a55caf534b9)))
(j 187
(j 188
(j 165
(q 0x19e34c62b322faa68638c527431c33d7d0a92fa0a314acc8cc9ca558ad97d2759d1335bc30e4f8cf0a30a913e638d36755332c0c2638e50c50c72e464b3213a2a6439a61ca34c638b90d36644d99e0a32e42e45398e6d87257d1b154c2e4a98508a531d9932d110cb0af18a32d3308f05a91e5489d34ce70cc85598b0ab665cd18a1023526b5996755d0cfa6e1caa98d35346646755d29a54c9d0e4a9a392ce9935f573)
(e 0x2de0ab43c0c34450f28c5ccc7088a1e5ccd33561b630c67432d5d6bc222518c70c732c6c4d35f56f17d0c7956b7b2609d30c1ad27d73073ac264dd55742ac61b62c3847db1222674c385a9730b539c658e51871ee62abac682acbe9962fc13a5598e14213e5a88794631cc3073aba10ece98d04eb62146ceafa69834e4eb3ac3a66a9863953073b0e3941cecf887b3a6c4d30d328c2e68795e3dc2bc6ac60d9d6c430eb9952638728d39a632e6398b0cf9a66ad7d1ab1b162caf4cd5d0ce9530a5152638b94cc295b509998e3dcc56354d))
(e 0x698725570e95ed4d2da28619e31c574db09d32c5b4ad9a6a5834c30d0f57457469a662da4cca315d13a63aa62ba63d8d30a1332baa995f0ce8aea5899ab6beb320b918e296a9ada18ea6b5226e2bac5839cb9a965342ce2f6ad8b9aba5498e0a92bd376a45bc9986755d31aa5852d9d5b599099aba4dcb78ae99731c5746354b664e95c443cb78698c719d39a5b56f21e4c8c7af627a35661d5729a2ae5ac31c69b0e4e999157332ae97215d2bc575570579861ce6996a2d66386395d664e9143167064ca32bc2bc689a6ce8c38a69a643d7310f39d5d6a561))
(j 182
(e 0x31661cad9b135215e0c9166638e50a38da5793217e18e5286d05595334c54ccb1863e9523162a62a669821c59952a5854cd328c7d2e5990ab8af1a664cc395233acc8e495d17b18b52cae9520e7296a38a5ab6cc95614b2a4ae8ab9b16e455ca6b9233acc98eb8867cbd9623325cc186a1ade186bd93218e28669861ade2e630ee48b7863966ccaba5c86198715e1e5575842bc8883c2be99619666c4452f6646749795e1112ace752c31a6ad9d18d222a5861ade17f21e739115745f4196d9a961ca88852d9d2159954c5bc32439ca952c0cb1f439cb519242aa62be1525755307d52c23ea99111b4996c418a2641963e9521cef082bd9d7254b0445b131d7b53579)
(e 0x61c57a66a6861d4d55cb78548cf9472ae2ae5acc398639dc957416a284e9069abaa38698c957c08b39c6996a31c6c4af0d33254b06392f18664a9a31a18639c34d4715e5cd5d2de59caf81a6739b94f4764739b96744dc39c6795631da952ca95c40db2962de618af97f54d111332a62fe5c54b15343ce7574c2b322fa0d88e757d7d52c50c16aa98c38c5326b99d21a62ac4e9536c431c5581565a89af289d08b0b5735530559ce30c6642adb154c7d4455d14b1730c554c314e75758d031d5f52c39a3157313307d13a699ceae831d5f5ed4d5e43a4d497917b2444f45f55706199b1ceab95361dc905197b30e34ce92f2d8818e34d3d0489ba694ce95e749795bc1862d66eadecc85ad9b0b5986748d08910c3986e48b59476651116b33653573087ae6a98599792f614e879ce17d7255757561))))
(e 0xc38d10ad0993140f28797218a54c9334c534c71812d421ea98aeaf256cc11962de5745d54d2bc624608c4a9aab82fa998699a2a68549750d318f2a4182c796a65d3354c152a6af6152ab9ce324584a99ba2ae30467854ca91321125a9a60d315e4c9ba16a28c47ca6a6632cab97215e64811e649a6639e615707d6046597218119655cb90d3265c916119626599087aa631ea1b520bd9873154d3162aece9995c45f4678314d163c55c2e699860aae689261a2132a695e1875cc50caf34c0b563ccba6655c2a4aba9a73887851ade10f3155732d890c5324f1)))))
(j 158
(j 180
(j 112
(j 183
(e 0x2ba3125dd6b1b9336625616741c42d4e91aaa38a385197766c4cd7d17730c13a61abe0db3956b55c28c1a628ecd98345cb58ab2bcc39330d5aae61b1e28e6041f59d0a396616ebb93a18145cc193359ccb034c729020d31663e91e5488d1b92ee35215f66c97b161922fd7771463c699864a84096a0b331e3794b0b331c5bb6214e0c592a63ad62d43166056b2cc30d8f0c311e2bcc90478e52a45a96ec4861859ad62d43958f58436c2cce52ba5c830c6385acb534ca70b9166244af354d9)
(j 197
(e 0xb38aead61775fc45c5a96b1866786db1e08f30c75861916af85197eab8558bf9862bac095715733cc185b85b98615d30d6b5dc67434d610b352caba2e2ae266b18b18b75ad8f16329a9795e11a2ba618498a688b30c23caf9b65c858cb315e08f34cb933c394ae84a94d2e4bf1612dc1f461cb595232448832577167116af8535bf2be64d6b25e4a98e0bb95f31e5389334c2045995e31cd5364574558db08b0d52bcc34ec30c204ae9660d31b44084d8a596657424c52cb3204d52c20beac220479254b507591e354354d32c42bc6994b2ac3ac9985595e11e534af9a6156174749025483ac999662d429a618ae8c32ccaf0af2665b8478bb899a9a30263d6b2bc13c2258757cd3274e7)
(j 176
(q 0x2da33ac08754c493a715775741d62d5b32c61722d5771632ee0f25a95e11216e3c8dc96a738be947187535810b58738f230e63c3ace71632bcab9862249d0af9435f4b505f5af31ac09432ce3025a845c8f2bcb97a42ce67577302ae861c6998f5dcc09633649514333a162112738cb1b21b25dcc70c797257ad630234c604a315e2cecf8638d35dd170d0ad6312bb9c5574e5)
(e 0x29cab8475a10af1cad98de1a62cc810979021a631d5f15d6856d16d51c34c578cb0af30c34cb35ac63c998698679a92cd6b0d915e61ac61962d6618f74ec266364c3aee08f326bbaae2ee55c395815ac55c1b261aeeaf85dd9d15f3649d81b269abe72872a8e0cb39557073abe4ecab9636142c65aae26ab6a163274c1873aee30263cab14d11355c9994e0afb0e276a194e4585897717758c659b90b96049982cccb31c13ac09ee181534bb9472bc67474aaeb58ab98109d147354a1851aae5784e8b361c2e46a9ca11d2bc7398134d170b10da16629a3693a13a2ae638d315e09d61c638d308f0f257a9a4a8a68ab0bba9a15e50d632ae4e8c72a4c3047986354638cf1570618f22a59d1472ae748409aa4980f26aa8e28e749430c32d6ab95e04eaae11eb19861d25783acb191e5f85f9ee3553b19d05798608f1b4d31ab5c4e912a20423c51cad95f2ee58cd32a4e72d57d))))
(j 142
(j 181
(q 0x658abade57833aafafa62cb09761970e757c779762c257ac6049b0e748749de6382f5af1af604604bd9d216a644c098f62c19f56c2dd5f3540a93bcbd1d23656f0b5192be826cb18b32f561674d305e8fa1b62c634cd5192ce8b30d362cf7)
(e 0x2261130cb58ce71d62be2dcc79a619d57c699923325bcc58b9364b5024ceb1761ce69abe0ce8d339c674ef354354d90d50d51a673822cd51726c8af97ec582a4d31ce2de6c86755f31e56c3dccea8e4ecab87b8ef58cd50af9d66491e5ab461ce4ecad89d8e71d62facf8354d934c364c757cb78458f4b1611e3553b55c57c7384e8639d617a778d60d53bc738fa1920c71a65e9de39c8f0b918358c2c66cabe2e2a68698d91522bd8f089324e961c2e42e2cc9b25f4588759874ec63d6f2c21723a45f4a955db130c1762bc102af9a61a6599aa0d335434d612f434cd90beabe1b2a59870c35bcab8891462ae34c2256f2bc39cab93e0d934d7b0d92f6604ab98e748579570a315e1475bcd32f455ce93bd17))
(j 182
(q 0x2ae57c39d331475744ccb315f166c38af9720575c151d130b9534af0e70d912f324b506b4d91612dd5f04fa9abb8b08f139c2e4a69b616a64b0e34232432589574eb15718b19216a738c49b2af82a464b82a686ad5f2c258c58d4d2cc364cc87895257455c9315d2bcd6a866180a932c5f9ca374ab0c962c57432ce50b329a6c9720c930c32db12ba788226c58b1ace1eea18b361c39d170c91436b459aba332574c33553b)
(j 157
(q 0x648bd5f455862c6493a2ac56cae96ec4830d7d15d3c426cab5ed8105a9d60af3cc5747996e624d90951d61762d4b189f2f6749863945ec2dcb331265850c61d5f66415f3ac87b32c48878bb62c574f736c5ec7b8bd83e9ee5b8bd91a1863cc5acc395d3dd430f31caaf9aa5c8dc94d1a12d651c574c92c6bd86e4799aa3ac354c30b52ba648db50da9)
(e 0xaf82be679760d52eec798134c2dccb1b6b58a6a661573522e56b0548d92e4355ad0d55c54d0b50e91b25cabe6183c4b785eac2bb8684bd62c534d91970c3a9a6c830d5f336ab861a5e2ae4ccae8cb97a29a6caee1263ccbb8c32fa5346494767c2ee6192f58cb90728d91922e54d16119d64d476a430e2fe998c3b16a695d0f151d813ac2dc6e8d906396e648ad94d0c9162a39a63121925b8739a65a83542d461abeab8c4b023026c8b724411ec08618619b6ab86a88f3126c8534d316e4bc3655f62c2bab58c0a8e57cb32e434c1b3644659a6b58a38a6b62cb8cbaba2d634cb505bd6b2cd7b6a513)))))
(j 176
(j 92
(j 174
(q 0x604e10b1b0e3121e6e499919558daf4444dc0d913a34ce10c39c267cb362461cc360436c2cd8715e39230cd32c688ad60b35b4645431c91b2644d48eeb02302ca9c2a38b18e918d18130eca9c21771813a443d8b1ab2ccdb181316888c38f75ad892862fe50c52d8b5b553)
(e 0x33cb511104996ac39c2061cb7a2275824cb555c11e4e98e2de55ca3384c30444b523458c458b51811f4e136404796f61d8b1a670823d571a6bb98145c3c4698ab9b63ac2d43c8b586bd7d55c598beacec08b1a220f211e45d811635acaf385e92540db1f5631863ac3dc788eb2cc5ec5acf70d32c67882dc7d16675b160b59a655cef2c63dc788eb0a72c66ca8622eb397a30e5ec1b2c3a860a9b0e759660d31d2c0869a22354659321de16363cc498124c3bca5069b2aa383bd8f20413e75a225a9170b19d606552f444a9ac62beb79b216d54c88b0232cc36643126d84caee22658c6c46c98115670aa60a19c26c95757c26432ce14bc1a62bc36469b0232ce10cb226bd8578a197a1a536cd9196b1ad60c09a6b38518af23c55d4306c9a62bd8b45ce5))
(j 116
(q 0x312c08bb09f1812dcb51712c42dca517b0af0a55ed7130257454cae85dd9950cbd852869b663bc365955c56330c14a13f1632ee698c32d43925a95e3c858b62b898101e4d317731c9d0e715e31c1e57726416b31c9d6046547a581073b92b886056b624b5574e10810d31027385788b8c33057130255d1d)
(j 108
(j 117
(q 0xdb3022f4ca8b882f5536255d061ce1444a188891e2f429cdb1432cc5b9860ccb2a53816e2cc61abe54ca717a14eb8b0e52849824d7157c2a617a4db021635c4ae9c215d3848108f102caa220736cc4094a08a14e4095d17a5b8b89992ba50c27cb351cb5)
(j 137
(q 0x15f2a628e54cafb2a30c51d5d0c098e34d6b1b917f25e51cb593618e52c9f9c25ec51cd31472dde50cc95d1ca63cb5b122d6bd82d4b5995294655d157c624bb95f34c1662d6638699864a8698638d32cc9909528c5b8598810a3aba4a96a18e529c2ce8186458a318e708b69a534c574b71890e161cca99957c2ba699635ad8b)
(e 0x43ca68b30d316b18b5b49b58c58cb5a862c62c6ae96e0b35b4534d315d2dd810d285eaf6b18cc95d62ca1aee03e83e98e598cb0388c594e26cd30b1a964fc3547388134c619665a8518cb2240a713623cb39631026996a2bc8d5c43521a92cee2b626358b08b31ab1854cd30a998e30269b0e30c34c57aee19e16ac38578a330d63754950a5034cb70a51532ccc712f2bd8726461cc08b30d350c2dc1a6a6b0e2a659b165384c93f13f2dc6584d859b3e62cbb98e0b74fc32d632bd6b39428ed4873cbd93f16e39ed4ae21a6b5b163a2c08a396b65460454c62cc0ad659b120a36bc6bcd35dc28cc48579862cd370b716b6a563574e1)))
(e 0xb89ce608d50bb29655c5797a8e8738578ab9ce5ea26226ae88885749d2f4588b53ac5741a6b5a26728728ce8529666591d0599966185b43125aa26c38354b547452c52cc145c5b55d08e96a3ad95087982619cecc865872922709120f71e931c31cc33846d8478e111d0ea9262bce1604d30e73c418e709ba1de44cbd878a861a660431e609815ed1d2f45b45ed130910c31a6738ce996604e1574154bd8658598cb0e72c4d3059d8132cc738416632ce12865796d39444c39c1241ce6096b634bd474374474bd6041ce89aba15319d5ad5d0af2ae13f5ad5d604e10af9665ac5ad5d0cb12215e31cb586596e36c5ac8b95334d81384e56241961ce16ac79aa3751d065986ca843d8b1964456d06e986c086194a0d5474b195e0e72cc51d6d16e296af8ce95f34c39c57cd362d1366499))))
(j 184
(j 112
(j 108
(j 106
(q 0x3e94b19e598cb186458a994b1cc5acc714b0b5ac651c4d2bc0fa204a708123c1c41169f8a595e5085791e15e4f85787d24cb30d30a38932cc79034c6f2cc7126c26c1663c916116509865a81261bc5f966458c305fa66399120c322c2d66195e0a713623cd32d48d)
(e 0x675cf2fc698aeb1228ed78758b30b718669abe1a636c6198961c714ce96311d1bcd18b1b724086d8cf52c1641654d16629a408294b30a52d6a695215e648674c98c5b52604bb8b5916ae94d08b56c11618669b16af96725456cae94d17b5ac2cd5f284c715d0a34fc4fcb714d30c5a8254bf16eb182542dc8f574a69632bc4fc64c6a55d254124b516b2bab185b94a5985793f0d196b1f499ac630ea69429b8575ab15f52c444624c705a88d2fd330a719627d4b61c19e45864b0e14261ade10218718964d8b0815dcb392a1524685f8e719e30c61c932d4d30af9a632c678c305a88b2d66796f08b57c284c36743464cdb3187534bf58d53))
(j 116
(e 0xae8d52bc648c30c32d469834c4594b04984795618857cd316b23c34cc917e31c494444ccb1b1e0f25796a0b32bc678519862fa758c72842d47594ae48ca8a102be52c8b2c4579ce14b2ba578579d615e63942c5b6227e58c4fc3acc319e888b19261ce2a639c52c8f62c2f673afa16e2fc47ade14b23c9334c1d661942137534a582048d5745295e0d34441ed3f31ca90eb0619162b654cae96b31ca109334c578c90af2942c617e30d8754c58cd30beade4dd5b0a1111142a998e17e31d5d2d581)
(e 0x3165bc9f861ac62ee1e56c56d2c6a5a2215e29452c2945b9ce29ad586985bcd332d9d31e0b7b16458c70cb16617e23d5331e698a58558c75753f4441112cd5d2ce2cea695e549816241871336ad4d09fa9ac78a685999663d890a9ade56ca688ba965ed9d16b29ab18b78d308f0c34dd632f617754d8714d2c69f8c705a8ab2a66984793f2da63a968885b85d0bf19624aba54b5233a1862bc1d63c96a18e266548b54fc59c478c59666982ccb505996a2a4ae91eb1a2218e2bc2494232c29a3dcc71d61d634c9506389b12426cda8c72fa8896a29a578a1604c9)))
(j 142
(e 0x1826d8cc9ba0cc9367389f9de1ce608b59993dc26cbb3548915f2c63ac30cdb1ba17ac78a59962c629659cb19ba738698398ab374c12a427ead8bd8eb57c346afac606994e28459abe56c2be538af8799365aa7e0b7142b5ac66a8142c39aa2946da9613f5acc7061ac6a985b8c316b29c5acb3195362624eb5bcd90c10e734c2ec459b2116638cb95e18f0a15f463d6f56ca9834c2a4c73655f0eb0a91a614a31a654b58b72a55f3645184dcd95ed6330c30c5ecc095f31c5785ec7389357cd30d918e2bd4b45ce9)
(j 137
(e 0x16d16b5ec52c9998210a2b4609a673851ccb0ad1965745f9ce75867839da93c4654d32f43525e9b62661ce459ba548698569d636c63cdd14d037966658dd1332da608598d31ba15f34cd50a72da4ccc1664356ae97b2963758939c15e0e71f4d362452854b525e9120d330c5353332427e32ac399d57ca38af94b54c56c2ec23cd357cc31ab16357c354a3b2e5ec33aaf86c55f65457d990db6247d30228eb68af96eae933023cf12de698bd98e2ba5b4af5acd9)
(j 117
(e 0x29a2dea985ec2de6c9a661c1b2c5b32caabe2be33a34d631530cb1d23256329462d6d15315358d810d919234c1a6ad869aa6332af8ad95f2a652ade0b714a6c8af992b1b2a1812be364a3ade52db114b15f58c738444648e92943bc69b52356ca981312a9b0e5a86c9370c0a6ead845865ca954c192a99a60a532a6c8cc8cab62d5abeb78ca8c085b9b23248f0e914d61c3a57d1927881f4568579d22f657ca13c42d42dcd919247b46b198617756cb781e2c39ce5dd632ce2da39d4b0b3b0e3025bcd318719530269afe1522de5f4d311e27d970c918134c5fada0a932c5e9dea9a663320c72f436ca38e76a47895205eb2a5485796e08f54cd31475ecaf888ada648624c917a0bd57c57c2bd972a4c48d20699662ec811e262430c8f15f4dc4dcb71f42fe57d535b4d90ccb2a28e5782eca909f2d44dcb736416e5ab020b5604c93a55d)
(q 0x17f62cbb95b18b33e316878d5abeae8aeb0e21e1e2999665ec3042b4d48175a9674f105b48f39c1426086995a788dd19d3559912f26e11ea685485a8bd674f11373042be508d316b26cd53646484584693311115e519de1de16a698d794608f2dcd965c116978cf1debd812e6cb2aaf8ca8d49b22d439c6785b96f3643655f15e3e85f553294a93a563)))))
(j 192
(j 112
(j 116
(q 0x16f18b2deab8c3ab658c1d631c5a8d693ac3aa61860fa638d309d858c931cea9b5a5f4b516461c4ccbe8998d330cc3ab62665f5670b598e2de16f5ddd10eeb0ea996ac28618d316b31ca98758c398e34c30d5b15eb78a9ace3464cc69d8758c34c63a9ad68da0a14dc6385a8c71a661d530a38b216a126638b19a63e8638b52842d4792e43421892ad6b2a66385dcc73ac2fe7593f36c54cd32755d)
(j 108
(q 0x18b0c592a13e5dc7d57414e7289996b2554d01f55d62ca6b121863122e55b17751d6f0ab9724ccb78618cb04598627c5c8a53ac2fd330951662d45c9a6c3aa60a327ead9571ad58c16328d111572bc54c7455b2aece9891772d6a693f254534b59ca27e27ec48bb9472d6ceaba9b89f9570c3aa6b78508db56c4cd6717757416435ac38d315e27e59967254c286245c92aae8575892ae54ca69ca0e5534a15acc7)
(j 100
(e 0x1372a65a8a98b38a996a4c85a95e23c6d15315b0b518eab834d8754d1133ac28a105a8f227e35a578da528132b39ba06e86d265d96140ba639424e81b631c9d62ca984fc1576bcb923cb393a1af274c38af2658904904797254d110c71724e826d891c42cc23c598b9624992d41d44c82bc9b27450b3aae83c8be95334c1a64c95d31c18e888758d306931c8f2ce0c318ea69420c74455d2742c65749931214633c2a65748f3ac6393f4441863acc491eab8558d309331d672d495)
(e 0x15318e16a1672b658de935a4eb0a18ea68d881662693a2b6bea222c65acbea9a368ad8519860a330d5317d2a6698ad98e1caa692a30e5bc35a4a88f56c5f4a99ca15334d671332b6a68638e50bf36c658e0986abb121772745dda11530b517f0dd62c31d372756b06193718e4eb42c4aba4c81f56305f5111111f45f54d3124a8e555c1f4888499772761774dc8f6255d14d1ad099394c2ad62c6a98888d3ad60af5ad8918954d5d2cc3ac254c71ca0a994d154c715e18e728b5264a102542fc61b124caae1472641a627e6bcc726ec4ad6ae8615572c631215639ee4b3661d5d44461cd696b1caa6b161896bc54c18e4ab62153625d9222be8ae8c718954d8759cb9))))
(j 119
(k 6 0x1531e266423cc158c28e54cd3474990b5ac62d6ae9720c355ca98a99575bc1a314a368a9b32614c326615330cb558c614bd85ec5ab5ab18e55ac54cb5836d770b951ceb574e9)
(j 105
(q 0x8897d0beab6a688e8ada26b5967058ad629a73862d4d2fa61836d110e55357758c30c30d890ce8d7b12ccaeeae82ba7596b2debb8b123aa38878d986d8c361c6cd7d58c61c5c96719d0b3316c38e92cebf85a95d18961d0f1b130e382ce861d111b22f5895bceb16f47553)
(e 0x2a6c98be8eb5bc5f5871870d3972b595316b0eb54d5d2cc5aca986384c9babeace0eb27ead8a98e08a99cabe81ce9bb3a276c58e55ad570e89376846482e5774442bc89ad6ae82221d264a76ae97d07b89b9d6aea8e2bab584fc7bad63954d0728ae9d6ce83ac61afa74ab6bd8a995732661c5aca39532cc574444ab8dcaa66c9990b32bac4862461cb96b472a9a2ae574a6992c5ada0509969d867ad630c33c74a5e1d2574b584dd6b364e704bd872ccbeadab193609f2f67485c83ac5c97eb38729d2be8878878beb0e5c91e2fa558be98e1d225e7589517a2f672a6e12f3ac1d2759335dc31c6c89530cb5ade2fa0d92d5672d6a38d798709b9d626ebda8e0af07baf61eec4972d781d6d38c49ca5c85c97b3a50f16d10f1b2c48bb9636bd9910f62d3b0b93162f69bad6ae8b586182e49939563534b7))))
(j 196
(j 166
(q 0x1d25ec724c91330e15f4af8abaf619d5ec30ccf8bdb16afbd254899861c469c22a662cd92a56d031670aaeaf8d92540d952d6d1e10e95dcd88d961c61c9fabe18b63cadaf6d685b44c8eb276c388baf630e62d5716d0ab62ca98c5aae2fa32c23ce70d3196c78ad96ebba6672817e5ed3b61d67)
(j 174
(j 157
(q 0xc319236c244bf55c558c8855b5e7b8bb8ab43d8b03950f1ee6d84e8db2ec57857cdb2f6e28b316730e4985da2233e70d6b05a95e649aa0eb18743d7710f0bd16a758c957d530eb0e92fc192c3b3e15762d910eb19218719275ace55c3ccb39ee5ac2fd7b6bc62ccb8bdb0e316bb8649d28783950f35661c618f305b9ca61c324b3b3275abe5c887873af617b30e5b8bdb4236c5ecc93ac61d6b16b3dd37)
(j 137
(q 0x1570d917a32cabade2ae4dc1aaca8bd8539aac586dadece862d5723c55c3658b2e55f0738d316b3845b82e8b592a32a5ac5b8fa244d9063ad639ca9674b306655f62c9baee1870599ca878638bd1727587596f6acab9b6059ade55cc75ad53)
(e 0x39d8b1872aea18b319216662c62c316274c70ce97b62cd344416ac58b739c18e9f8c591608b62cd30ceb16b38c596e6cabe2a626e27e4cc2acd32ce64d1113333e7382bd7f0c75bc7b99f67436d5762d6b15306383f9a661c57933445af19655c2a6699ce0d3376325af36432cc586c91154c55cdb52c2a6638738d916e6986c986af85acaf4dd7738452c0956bcc96641e6a590f62c665871ad32eb7816a6c85aa22b78bd0dd9b22cc61c6984f846966cca2255cb90caa222f45dcb90caa22b786e8e117a222d58932ae32a186709cec593a1992e46ad9505aa22364d30b92dec3992af8cca6e1872e47385c9373646541f5772f42ee3dd5733a32c6c9920c938aca96d24c22c5b50f32662d1154ceb)))
(j 190
(e 0x61c999c266489830ebbb921773853311323ab7999088ade4788e93b3a55b065ade6acc9899ab6b68c698733e0cb3848eade5ed6b1991c25bcc397b59c3848e96d0c32261ce34ce10e14ec2ec738d34757b57c45c1876c4610af1ee13a325db18b71c30d9f2a4e11ab18d61cf087bb6233a50ca947463d6d065cb396d61c74bc23660c33853b13330ebb870b165b4a90e11525b5b17041d65c97a23a5b413a5c8608954743dce17842ee62d171175b499b56c2823c2e454bc22cec68d99876c4e12da72aae1c2474b685b4e711d36c1262cd9f19d44d5f0abaeea9b0e1c262c34c5bceb5dc798a99ce998608e918715f22269847987222638cb0a9394e1070ada578888c596d55cb945d4b)
(q 0xe71e113261c5485bcc931edcaae1922a430cc14446ecad86a95b13b57d8f15f54c222dda961aa649b21b95bcc78b7b1a64c5bd4b27e61cb58354e70e1444c793b57cb31110b918543c5ace555ccf9993264cc384739574fc3946c4d5a1e64d531330d31ca39c57a2ea5b1608898f5bc2a55757cd68c79ca0d555c45cc3a22a5830e88a9663c9db3219232ab798f54d430c393331e708c395355c2a6999d64ed67))))
(e 0x2a41336a4a92ee316b182c65dcc593a54895324e10759572deca9a90c9075b922a46d972b182bc4ccb78d5aae6a49d0e709d30d630d313358cb52a4e15f434e1d613a324549c2c5b92ae8d480a55bcbe9c2a198b2a56d16b1c1059aba5ad8b0c59a6af9c231625eb78c596f57ceb0aeaf661caba76382bb8ae8a1834ec3a7657d5d2e5631af15d2cd8505b4c72942769b95215f62c61d772c64a850ca9023c7595246b161333ac8516b276316b1977254b9534d90cba1e30c7983655d18b5bc2cebb812ac598757c13acbaeeae9721921875dd5d2de15f5756717b56d953ac0e91f4c31871d6346749720b91aa30c5aa8616aaf85a952ca8172cb95f4ec172afaa60b95fcce9975dd5d58c16f43c5f56316f56cae9864ec15330c14a61b2a61c2a642aba648a9859c5b2c630ea197214a64830ca992f2e4b3364eb5b599))))))
(j 166
(j 188
(j 112
(j 171
(j 197
(k 6 0x29cdb30e0cd2a41524e98e618c39ee142142618538c3952be8be98e14e668d997e758af8c70af986d982a4c361c738758e729c1865c97e33c8b05748f1a22fc274a115d314c32bc30ca3)
(j 169
(e 0x1ca1ca0de9524e8c69773dc3665c9cad8b1e0c6b66d7b0e1136cc6cd890a51d735eb89891f73a67257d5dc2eec4b0e1130bf4ec851b55b4324d9aee2ee6bdbd15f634634bbb0ec7b5631e3ca312bb96d6acc698108b3020db18628c9d35ec7b7a3126f45dc68b663666253b302c387957718d15f31e624c3bcad99810498db19ed9b7a5b4e568c31a4581d6c7bcac08395b344c2a4c08ae98a31e5fd136f45f4c3851b5e9d8de86c54b28d6d65c264b597d1b62944e84e8b894a648285712ba6286888b30c13a1163e98633c5b4cb1771ee274c72a42643dc7290231e36c6490a3025297e0f73245b4a51775f43958f09d94a395890db31e3a2be98165c3949d28d9d)
(q 0x14e6daee13a618b989d57c5ac8989318f0932bcb59866a8674d89c93821ce99aee0af5b45b4afb562dac38d59c32e6cf98618631c1ee6d8344a930c72aeed98704e1854b2e61a7619a0db335ab17731c31ce544d7d0db1460a12bcc08de9812ba4e9860c31b64e8c71ca898548eb22614e31468cbf09f36ca30d11521b627c9d1a361cc34ed37)))
(j 189
(e 0xae98a2e631e37ab995219e699811ca89816e6c9a68e84bdb130eb68728c30a71662fc619733ac518f74ec47404eb4e97a26d98dab3e3061b2978c35b434cb98c32ca2be9796d60433c3d91d18159434cc35acc70c3061b5634cb9b663dc34c275bd1ca085142d998e898c886cd672d6d88da98f5a4265c95b42d663da767c30c7b8659b29d9aa19e0c3334638c79d639c9d15d1d69d86195d05b9d6d5b020c719e39d811d61cecf875a767285cd3b16e2ac1d69d986c38b285ccab1469d9ee9b8458d998f34c4e8e51711a28e839d9d2ba1ee132728af9a6688668e563d815841862fcd31ee2dc7380e531ccf6ccc384e88b30c6cc618e706c9112cac396e69abe197356758759162e661cd59810d59166c98e1467ba5e4ed8b)
(j 153
(e 0x43d972fe33665c61db315360cd3b022b609d30eadb02c78c798167c60465d8d5ac1af2fd532d25cc738c0ad617d0ab5a5530cb986b5a3e0af2accfb1e2d2c3b160758a908117e69b1e31e72aa630654d4b2fe67c39d8717f31e61d815b42dc4dcaf1532fc16b19d5a4af0b5ae6508c3b025586c9113025b98e2d62d215eb585acaf21d7d16934e1ca5746896b5f4b705f9ca31ec3aa66586398b1aa3165f463cbeb3a0be19666ae62d28f9812ac43c1928f956a99a609d1d65b87597e05097e7287293a5581ca528628d12dcab2bc2a42dc9d34ce703cb0e31c31caf15d27431d710af344194be89d17d1bc274c92d62e261cb708d2bca930d77)
(j 165
(e 0x204b30d8b360ab06591667b36b397f1ab65d530c197f35665d5331c5a460ca99960a947db115e1876c5110cf9523ac579ce1ca7a4e89b117f28c54dc96757d19b0c747c1a688869a3e0369a2578c7146c19b333c0b360caf1d634ce70cf3621cec3867b2e5fc15631d9747d5302e4a718e75864833cc708f1166c97269834c75987444284c708b36461ce72cd5f0c71b23565186c8b998e3ac364a320431c579731b23ac5cca329431c598d91d664a5ec58192294cf28c31cd31ce17230ed48cd36c2e45085a5652bc7395633a1962bcd335631a6accf9b15cc34ce75f4204559aa0deb3e1b633dab05595ed8875b0eb98e49b10a3345834dc0ab3bc679720b918a6d86d98e8886397314ace82acc719e50865c7f0c727c678a732c34ce70e515f61c699b2a9aee17354c698cb032dab54c9f0a939c2a665afe15234c21e558c7394cf19d57d13)
(j 174
(j 123
(k 6 0xa9b1618762d731730bf9cf36cc399754d810af2a65f577056ca313629c689b615627c5385dcdb13e5198a152153316bb9465f85cd8b2bc69c6a98b2dd3b)
(e 0x6198157c60d771ad1976f4bb99d3522bec0aa6061aa636dcf5cc17ebb98b2fe60454cbb97d1fd62d5f0738b99b6ad849abe2eeb383e9775f59f34c0c762c628638b718ac0abe2bc5dc77b6e30656c57cbe8beab64ddab1ab65d7f0a99832fa604c586c98aaf857c62b02778bb9a9276c4877a86c38274c30d9306498c1866d736a4db15f59c584e71771729d85dd3b28630eaf8508a913273afacf9d63060db5fc36d8754c54c2e4d318a38663abe1895845597d065ca913a6d8eb1612fa69ae60db2fa65d7315b68ca319d34ec18888d91ce172c0aa619e1b22bd8313765cc35dc14e2fc33665c7d2e5731733145cca119d32cb28508c56051317304eb9ebb861b2e0fabe861832c6d89a7297209d1ce3245b86c85c9526d8bf73c2e54332ec38be9aa32e5dc4582e4a99b22fa57b0e28c2d2c38af274c54ed0f))
(e 0x9d102116728409a2126344619520b939422c7293a1ad2e6539021ca1cab597d186cf85cd871562d6638348c31cebe85faa6548bb8619532ee5c8126be8c72a41863e97710a5cb3e689a61021024e83e97213e1a6394a70d31ca55872946276186bb93aa987298158420472afa1ce36663d3b18f5dc6386ad5331e2e56d0db9c930eb689db6627639d9f0c319775451aeebe95287808f29c9d972428698fa33429cc50498a72e4e505b8f21724586283c94e4ec81274274b989d8e75f4638bb897b6e21ec78878498d267497b562fa126d9b0e325532a4eb0690cd0ab1a48d08b14e2766293a3241f41f4629161027297217d2762764bd8b29c62c8b05fa7611649aa65483342e9523542765485c9463e8c5344f7))))))
(j 117
(j 114
(q 0x6685c85089915f604c70ef32c930bf4ec5f4c082f6595a72e53b13b4dcc58c08bdabeb085c8ad95d4cc5f453ad22d2b09815dcb70ad1b22a66586597d5b432c364b717e529ce16e2d22faabb2231e7b856aca0812e55d0b92da234594ad264db)
(j 174
(e 0x30c1811f49d8de1de4999608116e2ec618db1f427c36c9909309334c4f8b29812dc27461c9f1526d8fa5c86d91a74865d5326e26e57d771a962c4ec36c4f850c9f4ecb906962c30ea1b524e8268638a928430eaf98b1572f6bf83293242a3a1972a6698ba84e9a6af869857cc72757b6042a6186349812759d3242a45ec352c3b9a4748d33a1a61a65c8624b957c2e44585c9a632c2e4af0af2ec8d1a12be50834cdb2a45842bd372be5b8fa6c832c991420a939c4ecde926264468811a9043986bb8d4a76648d21a919f4eda10c3132be87386257736431287a763bc6755f1ee6d84c8d92dc7d15301bdbf3cc6db56186b9843cdb4ec13a9d9921b25b85cc9db2e276c4aee2aeaf97217e2ae778648db16e36473afe2e62dd5f0bf15e9da3a13a172d0861942142274b709d15f2dc57cdb264274c9604c5)
(j 84
(j 189
(k 6 0xab857c3656d0a52ce9db4e5c8798ab8649426186ca5e39d8b18f0c362c3cd6d1ce2ae5b53b09f20430cc903b99239c6c94a78861864abe14a738af96e4ed37)
(e 0x63c6485ccc911d63ca116d2ce63c6ad5f7f45cdb90e719627430ccd0619875b4f118e31e36c4984f90213e24c61b6623a64aa61e9364c89731eec5ad20d2624dc8d48a9a3a33569132c6854c9f09339c314db19a09f18a4e8af15332c14a475532e6c38a99ee4c85c8a998a3348b0de98a5b46d8c717232466afa061da31876ad3b624af8d59bd13b54d97018ac3ae2a98df95f31e9bb6618715e9b84dcc92745c8f12facf8de8c919a0c53c46394a0f25c8314a5275770b8aa6644c38a9afa31d6d30c57cbe8739772fa63dbd0c9754c885399a19a7bb16ab824c538539b2398f70bb19231c6693e1262946d8d339c24c528c932d4b027c790c4aae31ec393a17e698b496e26e57aee2262e262b1615e17231ea99b218a7383c58f18f54c5a4baafe67ccb5b533))
(j 184
(k 6 0x7796d079afe30e19abb94e1a6cfa9618a4cd8d05083c49b8f27398a0f226e6199a18e748b0873a6e6c8c95ec14a6c8c918a1ce9b822cf331c18a635b33125b45b59754d57)
(e 0x791426685084d9924e829ccd39a1111166698b5b4b9046ada324f105c90a234528528b491ab69b209330c4585c8f10c59166c91a1725d46394219a364a50459ce29429cb49b63249d06fc9d60499314192186528ad04698674aa618636c64a6e15a294c70d92da32429464b02788569371b23244dc8d1426681a465926276142998ba98613b5ec1e57522ca51b32be2be5298f604364db192628294db18e15350c4e84e9331fc6999214a1ce699e2056db9294790ba9866498a0a54dc8897d19266b823686386c86ca765b86693e316798668d918a62c63c365b9222b6aea2da18a14a6caf64c8669535a42766285c8b498a1b42dabd9692345d4a5364a7050aa63345ba661722dc27c628b296e294c70ab98a5d4b49b616e27c284ab850af6459693345cc315571b1594c970481)))))
(j 137
(j 114
(q 0x33ccd2be032ccd2a5973022ae2689994b0a955db3794605cd063cab5ac59465aee57c678549ce264d30a9052c752ae5cbca2344c8a59572958905399e14a73af60b352c26c67af634c265890690f12946689d2a59d0db17b2ae5285595319a548529a233e17631d570c75ec57d812656d)
(e 0x1420b334c99033cd32a416b2a50f22c2a49d0b88731e42ac4ed372a4af31458426e99852a9655caf3440ae98a08b4dca9186738c907d2966795e0a955c0af2a47d33cbb0ab84089d132b99813142ae579521831755acaf30213eabb2e1752844eaf66382ac9918f0b896673981314274c915d2e415673952699d22ba0d1099274549ce214d319a186264bb1752ca63818a5daea2741767495231d5736c15208b6bc30d7f17eab98e0931425b4c7152a58574b898a62c5c86a8459d22e4668c952c157204c516e638c5952579e607d12f2bcc70a930c10f12e3c89d15d2bc43c5d56d16d22c22ca515e5498a7385ec8b03c89922d6d0812742e2b695d2bcd516d042aea266459521521ce4ed6d3021525298a2da5aca5827d57314af3440c52a45583e9662bcc09ce2be5ecc334cf1))
(j 142
(j 123
(k 6 0x15709d8f218a648a515a14e314a907d13b55cb488114e2a4b936c314d30ef1a60d33bc8b3341b35cd6931a2d21b4a71735ec4c8648ab932e083cae207d2e44c8c5574d5)
(j 171
(q 0x79b0e1d2af8b59de2e6176314c3062ae6738508cd15e7781e4284d912e2d6638cd5c4f335417161cc50e957c186798669b6cb8c38cb8cf31cef54c3bc5cce70c505f8cf22ca91ce09f2be7497631c3442a4e92bc2846689d0cd2a45acc715e779861de4eca313b36d37063b662ec2be5d879a76c387999a28d8b)
(e 0x3345cd6b16b5a43458104e99217356c64b52ae8b98d119618a738ae86a9162d2619d21b11fc3158d0b2aa632454ad26986985a48b3cccd0f316e12e102538993545485c879952a98314b90b9354739692ecd91372c23bc574b09a65786055333a59460431257dab15f604b2aba5c40fa65cd933a549d2062b6614e2a55f31213e2bd976ac3658133a594f331d870c30459b21b26184eb02748c59653025acf306cabe0539e6af8c796b3bc67b7e0d51867496e33e354e705b9ce0c396e26d5f3658b0f3334d30d30cf3a4799461421a605b892b88a939cc51923446a86396519f18616ec59ce7487498f4ec30c4c8a519e16e7384c9aa2e4d92ed7b)))
(j 157
(e 0x36c87a862fe1e218639cbb61c32ce55b417272829cdb33462811629cbb50c2e4e098a6a82bc5ca861aa629a27b8315731c3306c485c8f150c1362e4d519732c6482dcb93445a468827c27cb967cdb314f7062862972b985c9c360c35461a8618356c30c5caa61b62fa5c828c5c9b6628c95dd8943d5d0e50b932c32cd51e60e930c09f30c529e26c85b8bf14327c689ee14a5ace718f14a5fce52ec16e728d91ce35429ccd0325872d66c8e730d0f5ec3946d84dcdb28c39c63c62b9e0e75f5ab0d1952c38628e907d1aa6c868837952788e08d12945cb120d13c56d0e71aa13a12ec39e2bd9860e536db30e518f14e31e519ee39c3143956d32c13a116c3b1261830cf11ca22c7b87b9462fe6bcdb65d530a31ee172152658bf09f3155d0cd31e3548b0db19a4081724f98a1ce09362cd92a44085f55d354af3cd57)
(j 102
(e 0x644a9196999a660436699b0e1a61962d2698b496e99815e69a8657d87153604e505d9ca2ca698cb0cb36419e29ce5196364db52c19634469ad27b8afaae19643c32cf70a717627433ce50db3dd570579860e6658b29a62ed870abb72c0857879aae594294cb0cb36d4b3bc54c26644457902604b297b62c5ed71047cab9025c8c93541566a88b8d212e2ca5b8594b7204438659812ca559721772dca90b7156468a98c72941e45957b15255ccf3941652e4ab152294d10698a70cb52cab9ca6d8ce854ca730e5d43948b47c29ca98799166586497b5942e5810cb1e6ab8d13dc5dc30cc71aa0a531c6a9960d52bd8f17b594c08618bb8c35f43dd530658c31e4d555c3ccb586f59163c70455caf14611a5ac5b996dc8d8aca1b6c0972778a585c9532a461c57ae21162e4a33656d)
(q 0x34c34c6a8ab9521525c8ba857b0e196998638d35ec61c31cbe916ab9a27782bc6295621ea99ce17216e31ca99522ae739b219639c0a932d576acb49bd1a606f1ce698c71915a431ebdb0e2e20c7b66c397628d576fc2aebe95e0ad96b5ed8f30e45832c73b5a30e548469b22f62aec3ae25d45c4af43cf1)))))))
(j 180
(j 176
(j 174
(k 6 0x1a917b352628bb9732e45ed130c49473ad810bd98a2e42ced0b128e8c496b061b7e2d6a198318b33a5f4c48ceb02a9b0e11366cc5ace33e60cbe869b02a386ada918739ec08a9947356ce8d899d5ec6ad895dce1)
(j 104
(e 0x559ca1113956d1de16e0fe1ee5b8d31de35428cdb2e41963dcb9042972728e72c5630b116e13e2dcef1560cf50c3dcb70b134c50cb19de5c95e09112a1622e4ef0af0d939cc50b93c5630d31ce0d3224ef17b3156d30c2c63f85584a9ce698b744c2ac5784996b1ee07d1b4d311f28e668368cd2d6579620ab31c618629661ee519220af036956c398e146b18f70618ab162369a64a82cc5b4af52c39451ac604a956368490b12142147d34c2fc8f8af1667b86986195e0e66599a44862ce50933dc3dca30e72da60c11e519ee68cb595e3423dd7b0b59862cc51ac60e71562ee6195ec3816e738519864a82bcab2c4d31e41666385995e28c2daa187288547c2bcb313461c32c1251f10a6985fcd32c6518698a33dc7d2e4e1)
(e 0x6c98b3847491d0e12c5870469d65ec36263c6908f61c3c811ec3b1660461d63364e10bdac6748384e92c4c304f97b3a46041c2c3a3e1a630e302d89c26c9865c8b591f08f8a330d8105798614e11643cbe8a330c116618bead6598d216e2bc2dc619a63c8a981f459b0261861a3e5c93a1c243caf82bec08d25edb105f4c33842ec5bac60eb30c3ad732c6c08c685bb3a8eb0e0c39ce8e88e9a62bc5c854cc70af3dcb19c2b598af492a1a636c19d384bb96d15ec38af857a8654ccd0f48cd5b4b90afb0e50cceb465380b9ada5c84684e972708d9977224a761db1089bca1b24a8cd0224e12742444499a1c2334b167438432854ce1254b95ace5)))
(j 197
(j 182
(e 0x2f61d61772bccd0af3843cc7095615e73a6645c68c8b88b8385332ac6857d07d3c59d0691565ec5ed1725e15699833470afac3b621ee1ce63d7b6e432edf8ab2a615658c99b46186d8865cc8b6633a6e57d61c3bd177a419a998619e2266215b325e1ce8b8ba83853334c7b956e0952346372bd8668e116e17e558709ce9986d97b0af2ac9d9910bb0b7156698db2e51739422ecf872abe166156578619e236c728d30cd1722acef22436634dab2c660c16ec7a661a6dfb221ce32e6747a466b6a4499105599a30dbf61c334176df9871b69d9ee0f139c39d1319a1ee9daf60bf5f4d9899bba6945dc5dc34d671e52cec397b6fc7b862b2e2fa2f6df8a9b66d5855b06d8836e68d7d784c48df8889564bc57cc1bd2d8b6a1331a6558d50a931c34c8568421434cc91121ce2bc7b8d333e06991ece8ab68c2bd331e5c104d0d31f4b9384d1)
(j 224
(e 0xaf1750c52bca955c4bc739713ac2ec69af618639c698569ca25e2a63463e9a605d674e51ee0ca146428c52bce11570708fa7ba761b62243bcb90d30b72ee578db1ded199a049946156698698b315618a578699cea5873af67087097b4edbf3444741c2bb8af1f4474c098a06398a192428d5384384628579aa4886ab5215f386708758e1324385a90eaabe6fc9d9a96849d6744746285b97f385715740e952d1d2ae1cebd93b45c2e42e4eb0eb6a444d8105c4f3156578ef1d66682bc5ccc7857a3e55aee15763c5f4c7857b3abb98635617e69aa61d634c5782acaf274e738533)
(j 206
(j 142
(k 5 0x3620ef45cb5902754a904ec811c24a8c916b19f2ae30db10ef45c5ad872a46abd22c633e6acb1a2e5ad71)
(j 112
(e 0x14e63cb1957059b1e1a6f49ee32eb88fe9e92a633e36c978bf0bbb46c88214bf54c5eceaae653b0e1120fa1d64e83e9561366395217d22cb186395e2a62be639a62ac7542d663bd25f455b0e1a615e2eec399f3ac37e2e6ea8d22a4c72749530c09d63caf0d330e2ee57829c579a6c795623e638bb831d7130d7f18f0a754cef0d52ee2fa63d531025fa6612a1623e8c797728c17e998a317711f63cd30bba9630e63c62a66334af2ac22c7b87b9460bf28c7b99a08f47caf8548812fcd354c156458e510a19e214af8c524c1cc478850952be499521564888f822d731a47d04888b2ac5190210a6498e0b115663891354d1024c7b952364950f2156448638af1564286382acd30d331ca91f433c5f8bb8bbb7e5acaf98e37ea99020fa6a8408f71772bc6a98a1cf6fccb81d634db16fd5f1a95dc6acdf8db62457dc51872be2bda12755d)
(e 0x2dc1b236ca90c37547a4c51ca5745b9d61ca1e2688c544c57c57d8713b67c314324eb30ee98628eb3dc3dcaf0628c957c69855ceb74cc315f6441ee9daf6342376beac616e57c5fcd344d8104e95d3acb2868864aba7b8c39171715ac6e58f58c5acae96544da90998629d6b884d91f0c3266758c895e1d66c861ceb36ca91ee0c52bcef0b704d93a1521e4ad06923c44a2e1762bc698ab0af2cc22cad0db2256b0b11521e4a73942ac7b85b9de11e3bcdb344cd)))
(j 200
(e 0x3ba6c43246c4e50d509d1c2ae88b869ad61c26255d2e44d05caba548d4ae21ca34a1567089a09a6a8b299a68bca19a19a17730e59cab2f62f6b8bfa5482a430c9d384187235bf2e416b30ca9335e915f14644c78847cab1de364cd0ef1c25c8214e1354d16d430cb3877b520d92446fd8115d6a4eb0f71b29d8b593313a2d630e17b34cc3b7e4ecc30c316e99bd215e28c28c3d3447742ced8972172d4aba18657c302e196e1734cc5ad8725ed48b58b725e45868ace638c396b26617e30c5cc9996731caf05ccaf5acbb82bd3363cd31873dcab3843a4172f489d95f574e1474950779e9334334335b13942a5710cd0c78b758c6693b2e4d10d11920d272b02474ad)
(j 218
(j 104
(q 0xa98911e24ec3c45ccef2e43c5130ef33422c1772acc3166578a30af35636d630b91ce2ee2ee8f9560bf61d5334c61c598499a6276519ee08b21455caf8afb0e498ab8b9ad6102978852bc15e619871a68f84a8c90952a51131ce1)
(e 0xdf8b70619d63bc7b9722a61ce54d8708f9a66acb19570c71d6c389d9b2618ab8a9b0e999c216b2e457da307b99a3842d6709a31eed49a161cb38c38e7276bd85ccf71872d6286d18f7384b389daf655861ce108f95f384559871115ecc315f36665cb597d54c3c41864a88f2a67085f4e11a4384ab39c6cd897a4a9133078b426a464b0e192348998af9d63bc7b99a266276186af9532ee23c73b0e708c391f13b45c61c39d774ccab0bd922089324bd8f72e43a65eceb36458c638d9aae3c27a47857d0b9986d08449736c58705baee2ac7387791f54d33384957543ac3acef1ee1b30c35cc73b0e39e5fd331c35ace11110e15cc3847a51116b5cdb33344cd89061857a6658c61c69ad6708f765c384739775ed71))
(e 0x172bb96b384364e98d99fd1332ac6cd872d6708c39ee54819734cc39c23341c2f28709e565cd99523eae21aa0a3214e113b1ee12f2e4668ab3bc0a934c7b91e35424cc70a318e23e6997229667cc38c72ace11f4d10f73ca324177715cf32e2fa5ac19e699563e8f2ae23564ecb994332ec39c2ae855855b2e274d28689de0e52ac6d8c91a62746c9121a6224b90a185acb93bd6318e2c66985c95d3ad650c9153276689ee2c65ac58cb58fa1ab30db105595e5dc5f85bafe99816ee79335dc2bd972feae82e4d91d539c54d8127625e5dd7361c2225785798f34c63d3330e1a61267baa60d27145cded31c50c3c83d0c708f34c7d2e434c63d6318f4cc4ecf717728c63afa689c24a87d5750eb71458c739a20d9b0ee282acc70af2540d2579460ab25479069334489a2708cb8b99331d63643acb9b0e70aba13b0a331e579a22e64ed5d16b0af345713dcc5))))))
(j 169
(j 182
(q 0x23e675632a42a5750788d943c518c71d6d68d368c0699c2afb562ae57da331e60c34c7bb2e2ae2ae728709a619624cf76fcd11570f11ca34dab0d1afa624cbac68b8325891c111f65d7d3061e619634c559c21a632cb90ab1a61a670b660c53446cdad3821c2558548d3674c30cb13e75b1e066aeac7847ce134c30c709a20ab384e55dd33)
(e 0x61c32e3258131e31e9db82157634cb875b1e1d64edb56cc70436cd9b120d138262b1a1eec78335c1356cbaee0e14ec19634cf75dcb191713b61d670bb9131d6cb861ce93825dccb83e9976bc65d1f3843ac18e6bd871d63e9de15d2d6345770ef075b666685dcc717730c759c21523dd1d0f74ed8731439e878698ef61d8f0f737e45c65d8759da90709a20d8aee68b2e2eedf8b1b0e31e2d6d9865ccd1873bc61cd306299a618618ae9876a4eb0c7b6232eae8538e71bf30d871871ee6896b385770db875b0e30e879c29d87b9874743347587b93a6ac2d67b9bf13a7087b9de1ee43cd30ef1c265d87605736744ec0a943cbb8d361ce106fd87674d19670c35dc2e6619830c35dda93ad43))
(j 120
(e 0x36615e688618d158c58ceb0b3b1ebb830ca92ba07d2a4b58c335a2ce33cd158c18f2cc74b2236ab986995d59d132e418636a6c8e509f18650cd12e42e4c54ec4cc878e19d64ec3149dae616b122628e18e50fa588489a21a264b3a1a21ca588ad0ae9362ba69992c897d6041a6998c3034ce70d330e75a6645c2be5dcc1987366378be86924c1b4c9037e378face8c9382c79865480cf1623498a3545c88a28ed88c9075a6640b5a18f44cbe93b39444c37ec786988b68464986172b3855cb387b98a5f8b1afe192c385ecc51b961d8f4ec44c07d2a59d286618b39720c333ad58f77057d3456d)
(j 190
(j 182
(q 0xe122431e674812bc3346287396210270b561c25c8f70c32660f217761c8f13330ecb99a187334384692e419a778659873ac6186198739cc52a42e4172172698fa1565dc4499a31ce101bc792bc7b9aa1a630c30c30d630a92bc1466399ace8698e115ea19de2ae3dc18e2bdab1ee70b820d50d31b4b10af11e549ce6885c8638b94cc36d171aa1e92e47a51708bb624499a0b93342056c567372704ce9626887a5a52a4e5)
(e 0x32c1d6b397f4ec704ae8e50c515d1b6354728c39a2a1a76d48748d31ca1a5254ce8b398a356cbb52898394b38b39721a2a1b52b18728548a19ca3453b12f171355630d128659d770e51331de3947baee2eee387b8cb0cb344ab93b6cc759137040cb3bd770224d15dce50a93ac59c68d4358da933468c30ecea7665c0eb68d3b67c67cc3b523460a967468baa3c2d4899b82bb8bb93b0d11d21d558cd1a3e1ab6cdc10d35c43669db0eda86898a0c7344ae9c16a4382355771a330c5c56b16361c6884ccb5aee63b3abf8578e51ee0dab7e37eceaee699630e0aeeae81ee68a76c3ace70981))
(j 106
(e 0x15715e4cc2e6cb899afed48a38c31a2cf85c47d1176443528b93303dc77b225c9a232261bca18d22e6688b8e74cc4cce11861c268b3ab18b99171170c355dc118f15ab58b8b522e22bcb18b18f715eb585fcb9ad6408b8986ce85ccb39916b4b8b0e3521b262aba8e8384a1b0e356322c1ac60c8a5e25ece98f2ec5faf618331ad48538d16441b6c39b10af5ad9d3dd3b063a662ec4ccd315e3dcd8860d472e65fc2e650c2bd3b29d8718f1922dc6d986d68698e71472ac5fcb713b1b6c39ca27615e7b862a2630c172578c7384d15b45c47043bcbbae20cea66bb8d9204cd1331715ad131332ae266b18ce82bdc72e2b1ad60814cc34d470a75ac5acc35dce11ad16b3840f75adad1c240a760e7156675c122e1b6619871872f6f4ada0f23bc22c1264ec4ed6b28e3695e708bb062a76384f7345b5)
(q 0xc54cc61cb59331a26683bccd0cd2bc6c9861b365c5582bd9730c314b38f70ab34cd105ba66345a30629a223d870f71a65cd6b3846b45dd3322e0bb2a4e09861861115dc6ad6718755c675733846c8f73456d1330e95ac698db1d61965ac5dd5738513)))))))
(j 196
(j 153
(j 117
(q 0x1810cb26ebb89b9b21635fc2fe6c8cb1372bd770b8ac65dc6fd6d1632ee5484eb16181254e098b2e45dd3763c3aa4a8c69772a4aeafa6183c56d0b75dcc78628b6952be82bcd962cf30e518a09d3943825b4a92ba62afa3421b22a58f2fa7882dc2ee54afa628ba9b21b257a6e7385dcc38648e55f48f04a9b217d62cad96d63cbf06c94a1b26498f18732c18a65d57316be8c3b02bf830c638d32fa498628d363c314cb3bd53)
(e 0x16231ea98c90448c0b4e8b926192bb8bd9772dcd311f18a6586883bd87302698629ce1aa54cd90bb8c7b5a3cab8b0e5f4f102a4c539c34d531720499a65c9d20c23bc489aa16e54c2dcd53642fa43de90c91a2d695d19d11632487ae21a218a8788795219d43d712fac79e2b19863160af3556306a97d2aeb689b97d60431e548264af1b26a8698d92e56330c30267c9d2da1663942ccd916d2bcd526e1865c45ecd316d1ca55b167385c4c3b022babe8bf98f17d55d6d074b0e2fac7ac6a98294cb0e734c31c316739ca0de69861ca52bcab0a90a912a6989d18e2fa2c639ca918e3798604e9865784a9a61d26399209d5f423e698cb1b25c84e8a31ca2bcab0d931cc58674af4dcb75dce10ab8af30c1a665aee3945f42fa559a616e0ab22cd33541a6b19e211e2da59855b1672817eb1869ada394f10af4dca939d13))
(j 139
(e 0x3c43457d2ea31c6c862b022aecf82bc990bb34434c629ce32428c2bd8112274873873aa65485b8d52a66c81bd5f4a917415ac697d0d155c22cd924c302be96d324f1011e499866c824ca92ba788c08c08fe36478874952698cf8a30b73643657b3942ca698bb16528cab9b61462bcb28c58db18aab9de5cac6072aba5d825c25cd13c472823cf117e5d85986297636ce706c986354af58c18a2fa4f9860f130cbf064986578e51961766daae9d869849ac62bcab8126c398e192b197b0c755c4e8678c728c2f655cc76042cc5b85c9462bc2dcc72e26c84dcd909331ca916304abf23085c9b232e31ca90cf35abd98134ce90d915e31e698b09261a6364db39d1d)
(j 174
(j 190
(e 0xe9059932708cb9572762c68f95b2e49d0eb2a427630c578249a230e67d8126474862cadb02352b1857a765c8e68eb2765482cc9d1726c456ccf828c9d18b2b65cb9ac08e08c5b9a549c23e8d88f1055b162aead8e4ac2c091f0cbb922bc789a94ec7c4b0855cf71c958c585870d599730eddab6c08e6b6204d604708c24c8558cb8709cebb8789c958c382e48f14ec2ac6fcd1ab66a42ee6a59f65cb0b024e8186b19ce1ce9d9526282c6754a939c5dd571bd39a6a53b065dcd6ec7359f60495)
(j 109
(e 0x1b23561c2c187098359d9d15633e13f16e6c9c2b88b28910c5192758cb17f1870eb245611aa6c86a5530479b2b09c21912ca6c8b2b0e15b365ab18732cb958c4fcb198b0599ca2be699ce32c54d5744c67c7245c4d92b6bf98b2ae2fe645630c883651f6a5a719b4dc7556161c69d671672ca15b734c39612ceeab068e834d1d0a93ac54c18ee8b3a3545d5370eb62c0b93acd58e161d61364674c399647c62d575dc69c6a4d396161cb183ad8760c1ab62d9d172af8c5b42c08675670d516730e58d9169ca982acf762c43c54d874dd3b)
(j 91
(q 0x21e08e9ce5d9220c3244d903659158c43c28cf74ec58ceb0d15dcc09722ee638d591f0c1ac62c673873a2647c24489b3a6a8bd8758f359d3b11d31cc0b862be4fc51848b6231c5dcaf9d61ce33aafaf633a6cb161631c22f68e91339c798ce9ab048ac6364e119d3ac89b06306c08c3aeeb08c59810d1a7e738bda2621e3ad3b0af5dd37)
(e 0x4eda761c69d6726e1877546cac21672ad8b1670d3ac26f5832760e519eb3b162bec0b3a23a2f69d85849558c61da93022f6156c596310f3aa62c9db060ab62d8173460cb393b161364c58c5b026286c8c59d618362caf9c22be60d130afa6ec08314f10e14dd3b6746f09d85fd530f74dceb09b9d68e834c9db0233a54857cbb95334cd9384950604e91ee3cc7592a1d4b9075b520ce95234a7612ac086c8953841d654a3a0d31322697262862c8eaae3843cd1f0f71e23cc254eb0eb2a53b0379d627631cb198b38417f3aca96a59d0afb1626e19d62d5f7a581274c9))))
(j 195
(j 97
(q 0xbb1521cebb8709a21a29d9751ab06caf6af8c797556c315536b44dcbb9535c45ecea8c717754c5dd7d13b1735dca913b0af384d118f2ee22cc8ae21e20c5364788c75c4beadaab8bf84c8e91b2345610911a71a2bf9aa2fe78869818891152604b09d63c42dc23c9523e6c83a4a19d6244548478a9365d50605a73a4a191f1e2d68bd891344b904bb2e60d531610d954ccb8649533c45851f5c563)
(j 104
(q 0x364244db12f5ec196bd9570595b32eed89575b455caf1430e72cc2ee559a62ae49b3e3064dcabb021572f654854cb324563384176bd8488489767b86a8f14fc578b1845aa60c524cbb55d3b0ef1962ec2dcd31b21a62ecdb16139d1d)
(e 0x3022ee6c8c085dcd9674e535a2eeb88a19520a96742e5810d950ceb0eb063889384648f15c418e234e12a42e4468a19d672ada2f633a54d574ec1b46c89505cb4e548b9a6e18ab89614742e49d91d192184d8811d3ac49325d50c71d56c4e10c50eb18e6485c9a615e34c639c2c085f869aa64ec23cf49d64dc639b2143744709a90ceace1c21d5745b533a6a57d1533c56303a5677444dc325533841e2ea8abaa6ce8f4b529d8f4a3a0d91c263ada5486a4bd9d62e656cb39c20d53643846a8b924478ac64740da6a8759e21e2f0ada2c654d816b41a68f9731963c436d811732c255c55d810d306a89d674b3196b184986a9ce2ac5b8db11ab69c216354c54d811815f472450da75b45b436c2ecd958cc0ac2758498b391f32c5b8d90489aa1aabe95336d3b39499)))
(j 104
(j 223
(q 0x18e2ce57c8e8739c2698d92760cb17d1e26195e1722bcbb0f11ca5182e4639c245aae2ae7b8459a10f71612bc2c257b3e19e518739a67082ac31c4895e33e498679461ce699c2c5822ce71ca57d130cb0699c23957d1b21925f4af5dd4b0931ce1661564985b8e72bc62cd31467089795f16139c2dcb95b43c5130bb4ed3f)
(e 0x70ac655c224d3060d3f38458cbb95334c5d81b4e12bc31ab195736d81054cc722c910ef2ea1c2578cf97b34c1de5cac61a66d9522ae15e63463d572a45fca9b0211e354559227389b8b1aa66c8ab82948b58c25eb1afa069b3ab18c56040bb3156327e9d8b18afaea2769f9812ae67d6d3c447c55cb1855922132c09c22ee16e7097d2bc5f5131574ece5045aae2ce67c3145b58b2ceab86ad7d5dcc68e6865cab1223156d1732da59da916d2cecf869aeea58ab96d2fac08518e7196bd9c216552caf824d5f1b69f82bdd50932be30c8b55c2bc4fcd939c1b273af68e852ccb0c355c698af1b62fa55c499ca0c595eab857a9673a260af095385571ca2ce55cf718d2ae2cebd8c8aca5b53f4edb1))
(e 0x15f0549ce32c9d0c59ce6043657734c47457c87ada2e22e2628629b218a2da67cc5b9ad68c596d2a4eb1b35ed750bd88eae65dc9d0951b35cc604eaaee382b695e1ab22c2bd0f5c443d7555c5cc698af9762be4b8b985cce91c2eaac23aac59531815f47545cc62dd52e418a4eafa2be366e897d3c457cbe8b6bd265d532a43a464863d6112a6c98115262c2da6058f192789535c457c63c25c879812e5a70af1225eccfb161a60da5d89715e6a83c2b68c7b02369e2d6ac61b2594324604b2b82ba869965254b88648b683245493a315c17242eacb85d5c15cc2a5910a95b5b318b3224a8b99c108b5b57155db1))))))
(j 176
(j 116
(j 174
(q 0x18106045ade93158d2e20c51e44e891684c8a3a30e30e4f98b143644be87a4d0a3a44c644d3ac6c68f4899604b909105c92a0cf93a254638af73dc5604be81e4c509fb02355c963415e3c851b161632bcc5922d08c398b0af5dc2bc69b02ce9c22fa32288888b3a17d314315c560439c39d8b6842c65c8e2b026caf60b99862ee21e739733845ccb973c2d6b18c5987392b9a861c20e72e67098a4886289905c8c71472bdcf38581163365a9)
(e 0x17631c698385d534a365631c906a5a563d635c40c20f24c8d49b24ab1a3563d2b1b021b616e2ee61af61b2d483c4b90e52dc286488d90eb1b2b88d383eae2d285c9715ecc358c06d2bc58ceb18e619c20d31764a8bd9862f6b8a3a1633947a4e10eb1b261b02c38578d30244c367c2bca305bae26c88e8399912bd8d0d90d33943958d2e5631b31ca31ad2b021b21466191d5ed170bb08eaf6b89811ca15e30c16230c43cbd98ae48f15c46c830cb911d5c4bb0604b934ce558d6b))
(j 108
(e 0xc3ae234c16d14a6886da2e728bdaba05797b3145acb71a6688628468478b7295a52f618a78ae216e3155d30d630738db72472839c9fb52c59770e560436c5b8e48738c76a45b96632c1ce4a8bf15e32c2546d98e2ddd526431cbd8598b6a7e0d35ed8129c458578b758c2da9f835e3eb92695635c56b034d8b04795e11651ac62c6c092a6186fc87b3a5ec43cc397b0c51b46bc61d9d18adfb0217231a6286a96e674bbac62a60db66d8105bb02bb947286d48c399b2a65dcb594762d5d38413f29c58cc313f3cd7133414e2ec990cb2945dcb69632dc2642cc5f8c594e2ee0b95ecc3b16618385876049575433a62cd8823d6361cc35c4306b185baee222c09a9574eb)
(j 92
(e 0x1873ac63d5325ec0ac67545b46045189f98e31a07d4fca31e433e698bf946362a589fb1a15334c6db0e429c20fe1c2518910e16056308509510a479de688c092f22661c2454b18d08fb66c09a558c47cc0ada728e785acc5059b3651cbb87098ae7b022e661c708c3ac63ad435742f6c08778f12c60ef5b5810a19debd9a213f302b68355a558c2ac2dc2dd6b2cd7b28672b7208898647c30d8117b0c3aa60a3384c358de92540b5a3eb694b2f61e55b58129c60461d6d09d0d358d1f2641468fa2e72860c889de302bd86582bce10af3ad813142c67083857b604698bd98a5991f11d1175cd43575c9)
(q 0x58c758428c3baa1e4639c206aa3a3acef0bb8cd8af604b9843cd339dcf06195ea19c2ae8a19132da2c661c2758104ab02638d518132cae9c272830d6d0ef4744fc518728bf95e28d8d0d2a7e34ac3826b1a4885198d0af50c15e73922ae831c62cf715ea58e516d4fdb10e515e15e34c39ce51464bd3f17711eb185ad3f31d81384d1))))
(j 184
(j 116
(j 174
(q 0x5dc62c5fcc58c7302d48c5b2270836da91872c65ba3a31658cc084abb264431c7541f4a115e47c47cc733a548c911f15e628629aa1373ac0fa549370c554c4dc8d4746a9b2d4b2e0eb2ee44c8eb7a60433a549c2bd86f46f4a90a962cbb9a91f406262a3a605c1)
(j 62
(e 0x2fe7442d68988ba3a58ca905fd57744f10cba3a58c7558b36432e0d961da54745cd7b0f158c65cbdb16f481a68b9335fcb58bfb462d6186b19775cdc90a91d638434a6f5570e14cc1528eaead1834cb11c2126638ab870a662f6beb46c0863a2ee085ac0d530da31e2b1b4a2f62d62eeab85acf158cc36f458cb58b5afac0834d7b04b9862bc30cd358d171d11136f4b1a66ce8638d31533ac8b9630e11d6c384fccfa3a34ac09635ac3accf96b181181385330d519754d6330da9)
(e 0x2c6724c08b188a0ad3acb18bd98aba8cd8c0b7e30222aae1b555cb18474b1b6a228b1b52c382a44506c8578c72ea5488a8ea2e1bd1c2899770e11bd3c4a9ac66a4115814cc1165d469a260a51c2c89a958c8e8d4b02b58bd870ac6604644d286c91a54d1d0af316316a98c7039c8d31434cd518e898a99d618754d814cc14a6c855af628c3649b95e2f663a2e2d64cc758af18b2f669899b561a6cf87053309534cd5b0230254d870354791b22a46ad9719761d1d0a938415eceb02ab81e4d50a13642346344d94a7884d95254d6330de9)))
(j 108
(e 0x14b27e354698598d518662d7b13f0cbafeae8aeb2209f8fa54b6a0d555c55d6b6742bc36d871866285cd5319d4dd8115315e34c356ceaba352645875dc4fccb836ca5b66c386a95319731d33054da915361c6a53f57454d3373c7657b62ce1061d8b38407d18f2ba5ac99b3a509c26aac610f54c09f8fa548b59333147a44bd87294c704098a30e8f953724314224315332cc234c3354e15b411a5786498603e94a14e54a3a30c18a8e9aa266bbb6a16e15d52d1d17b26666b162daa99e60a55ecc38ce854d0f5b56307d0c5ada5293634c62c8d10f0bdb7e08f2a652a1e1166c48d5b411652942629e230e17e99823c62ca761c2fd336cc5fd970c35b412a2ea32ec3b52e9865caeb52c59b502bd5730c9998a15e5759d4dc0fa2340de3e986548619422da0d2468408931f4c530218729c18b22c22d6d26661cc530ca53c4eb)
(j 100
(e 0x5b451cb59a63cc068ada629e236c2bc799a66186996d1863dccd13f07b31ca986386696634ca9b0e15e2ae31d871a62a6b19862a610a5189b97d2bc54cd30214956c43523684fc69254a90a5604c734419a28cc315e0af2cc8f88f8b5a7ec598e09518e18ea9b162a6599a6998302d499d15e2685ccf697d6a49518aae9c2175314314bab621a64dd7b0f158c3842558109518ad4aba0a988f74c23cc509312e23d8b2da61b0e26e3c4384c0b822fab686057f54c444478d99cf2dabf98f0c72bd8b4cceb)
(j 212
(q 0x1131670eb62c8f05fd5d3ac1968eb0e1ce44d7519758d530a515e44cc71331de0eb4cc59d6d61c6e488aea1b69f847ac66684fd1d11d61c73899a261de4fcc3ada58c474669b63dcd114b2d661c146c5aba2fa99839cc5a9658c58d6b18b5748f0aeb622bad58aeb0e2bab18c3a66a9812ab9aba52c5ad3f33a9b8689a51ab2660b5a7e8fadac38998694950fa316be9a2a585f49507d6755d31ce1)
(e 0x638fa2da7389b8ab44c54cb18b1899b165b42daf298b61ceb08794a34c6d96d1d68998a2a64dc508639371632dca98db3451d0c39d60c3aa675aee1e6c59630eb2fa1d6c5ada15e5f41e688aa669830e75a226d8539ee06198eb69772c618e5798b13763c30ea98c7316b98315532c6658a998b2c6509de6683e8c7837af621eab8b192618ac3ada2ae61c19e3e8d115eb194a16d58d8b0a50c5b1eb6aee37a34c22c22cd13625ac87ada07d31c6294a8986c56d14706f1634cccb18e1ce699871f41f4a53acf1)))))
(j 192
(j 116
(j 174
(j 98
(q 0x15f34e4985cad631abe827cb968423a2e4951632fa2bc54cb923af48720d323a4a813e5da765c843caf92a13abd9d62bcc91533167041a63cafa2f61224f97218e2e47586396e4ec9d2642bc1e47597216e2bc5f46f17d15ebb93a15661caf8af91655c5f4af31ce1)
(e 0x1420d316e27c194d09b65c86d84f9772a615f62cb59832ee54dcd31ce11a90db1a631cc5953322708bd95f0b713e36c559c2e684d827ceb2dc2dc54d7d34c6532413e2f69d99216e30657c4f9772a6284c73859d2742dc26e6c8cf09f89f96e7098e5086393232e1322c677863af61d6afb9a30e0c593a6d8a998b31dcd384186e68e6977384735532ca69831c991a632e18ec58498c71473ada9385e509909934c2a633ebb9a6126639c2e09723e81324f8a989b96eb2888b225c88e8699d66481929b96e5f45f4d318b6457b0698db0c316536c67ac6222c897277865d371535fc5958b0c36742c65c82dceb62c9b97d6455f0eb1ab31c678638be9a66482a65598e0e22845fcd32dc1bcc927422c57c724550a10a12a62ab9a3223098e1530932749f98ed485dca3b9e578b297d1a72be4995334cb938495))
(e 0x9d0af97b27470b9a13b1172664eb9a43c1c2475cd0eb2748b3142f644c7593a3859d0c398a2f631e5acf11c22be638b58b59c29b84f8999c2a9b9a266266266ba97d55caf87085d4c30c334da356dc1069ab62a6b1baa368b1953056d7d61c6e4b92645dc2bd57069cb9695632f62ae1a6b18699462fa579c2618ab834cb92fa2bd6345c54cab82a9721c234e61ca98d1afab185cabe2ca56cb1af6618b1858d652e46457b2a6b581b217d34d912e457ac68b817270ad631eb197b1ce54d337a45ac58da91cf0af8e11a6b1b222d65ed370c8ac6c586ad7b2c6cebd20c762c61cc795f2f6618bd8c745c0d33857f2c699b9a26e18e368d926461c6996318b57d536b4950c8ac644c2be6d858d8734c639320d30b936d6345ce5))
(j 108
(j 120
(k 5 0xbd8d1051a7609130c6e46d6b4c573418a68b3a33a0529663682946d315b95b42e4488cb99d1f55d)
(e 0x13364457cb586993f352bfaba069b3a28462abab99c213f3856d05cd97574c88c88d7833d635cc30c27e58cc396b2663796647c50b227092a1c2b68ae859ada2da708708db254e52e41a625472965187574ab9c2072ad60952cd5d18730c1f4d33855f0e55b4142ae9e604ab5a0c557cbdaba758b19570c34ccb583c88f18728ed48c50d491e33caf8faae8628b1831d5f574b592ad69c20eb1c2f4ada075a5e5b8a508b384e52e58b19d17f30e366c58ab9875cce117330ecb830e6ad5d3ac30cc3ac6af82beb18bfa66d68316b1b5a5c8d15b5530eb1c21a216eae87d7942ba6a4644ae9660fa4ccb90af30ce113f57c9518a18a4ec2bc0af30c59abac38738db1469f9c21c2728bd9730aeb565fcc50bf8a32558b1ca1661f430c1f55d314b93adcd1ad0af30eae89998715f574eb02dce1574e567537))
(j 100
(e 0x5c854d5d4ec574d31a21a2b6862c998c313354cd313328c30c998bd95f16b55c4cd537a4c70d30c31a618a4eb82368c79a718a2a6e68a992a12a2759d1331321864cc63899255a96b421423c628a998e2ccf70a50a51b44295e03691ec591f05b98e42842aa6699a21e5274142214c76746745c8478a1275a9054c8f316518b30ce91e62c18657c9d27e508c393f2ccc718b1662be479a64a85dca32ae142274af3155d38434cf30b333a62c628bd8055c8f10e219425ec95274e11a613a2be30e62d631e954cab92a628629751a6e09860186c8b1eb1858ca15dcb992a0ad1b462b822fa62d6d4cc2a6cb8cb8172c895326e4a966f2850b820c8abe4ab1612a38206192a509c24eb3a1322fa2e430c378bf0ab8deaf93a4a98aae9d60eb0da1d6628599a6d686996d13b14a629a2574f1)
(j 92
(j 212
(e 0x7580eb30d8722eb196b36c10f30da327e1a7316b1b0e05098e5cc51986754b19770d354d333842c67b88797f3ac2a651ceb1636844c9773bc3dc18e0dee79e52cc0de7584998e3165798a4e86293218e15e1d62bc9d314a10c50af1a63c830cc72843145781bcc3284142bb95331c9d0af13773c638bfaa659863463b2e2a651c9d15373d8b2543162687585b98e5090a13734e54ce78b58db5dd731cf32ec385f49b9d634c6399f56c5aca39535fc27e3dca31473ac5fc9f98e61d8b1f4e15741344a83f869c7f2a667c5dc214f726635eb19461af5ac5ac8531ce11f418e334998d7ac63e9de6885ac1c2cbaba0b331654d5d0b31c2689177344d0a115334c316b586396b284e10db13234ab59664a9ca1ee23c72869d6b16b54cc3a3e3156d)
(e 0x274a108b2cd5d08b1a616647c11e20cc72849d30c953841ad1d62c8574db25434ccb89b97d2a6b9bd262854cd692a0c71c36bd370d1ad6684c557435e32ebbababe9c2e6869d1f5b41d634c36cc72fa3e851d5d1645684e85cc1f4e136cbe899574c52dae08598ae9c235e0a2194268be94270b9a7042cd6d0d397d5b4af8d316b3851f394316b1953066877b163d262ada2542da62b9ad69d538231608f62c62c7d58c5aca38b71b66685b8b99de30eb1858cdb2a6699ee2da186699e268855823cb195326c31c54cdb47c0852c4528db1fcb35b42c436c594ab2cc2ca4c8ab23cd30cd08f58c509de3165b42cd7b09f96662c69ad656c69c61d8b58cb7395b9))
(q 0xa98eb18e2a658d7d0a12fa1664e8da05993a26842b3a1532d630ebe98e34c7d1972542fec58b5aa62a619f6ad97382be98aae82a6709a619f34c58cef0d32c670afa23a12f4fc214d30428922faa9b0e7098e0be96b31c9b831d7d54ce13dcd10a9ac6274e5)))))
(e 0x738e11861b22caae8d11af3522843650f30c095574254d930c274a972430d7d2e4152668e10ba8c6ac661da735a344b917d27455c998758e52844cd9d1333a4b398e1c230e61a6ebb86ad7b2c6344ae8172384c31a2b1830c364e12e42e4c39d6aeb4e0e11b6aba6e9d85c8d4afa3656d03099219a3842ba254eb0eb36c344ae895384c96c409d384613a45ac758d10ab1d6728e908b09d17e2d663a662d6234c33844cc3484cce919a3ac8d0d15dc619721d633455c1ed9b3843adb932439ab189d9632fe5cd3f2ea073bd2b597761c3ad676a4a909984698630e5395d3843445488d33430c58dad1332ae2d69f96509558de91a21432f64aaba046af6f49ad2ba0bf30c9561cb90b197b7a56d3658b)))))))
(j 176
(j 161
(j 117
(k 5 0x30c23cc519a3b86990a18a3746195e18aae836c69af2624bd)
(j 116
(q 0x30c5f46795e0c3a3e2bcb5b86698b184cb0e172b597617631ab5aca4a8518bd8c115e1a6b58618992ed8d15f0c145c61aea0d35ad656645f4b5825c578699633145bcb196ee18d09825ad1f1871872d68f9760e1afa578bb55d5d)
(e 0x254b515728c58c6683c946678619790c308b5ad9929617326467ac6186ab95e36c31a674ae8499a2bc85ad6f0d147c2ac5b89323c6c45b95e4c88f96509215619e4a89317b2deb296a2de5184a9992ba3442d56b2bcb934c1a2518bd045986ab85ad6f2ae0a39725595706656f51cc19770b763ca317758cd10b99462ac6898a2e6157264c3354af0a32ae16e578b197930ccd16318f0af312b18408bd16abc858c55cb291e4a9726885e99e172664cd2ec17a5ecd10d10492f45793215e15e5a8f217b63c1a2b79752c65ed730b797a254baaca5c9a67781864c95e0992bd8909928cdd09d0b52e42ba5c95e15ebc84b82e59919116b2d4d519e374af5bcbd81ba57b0ea582d4ae9722965749916f31eb58b795d5e45ad7b34cf3)))
(j 155
(e 0x2d42d4f71d654cb182d42bcc528c574f71d61863025d4c71ee17ab1aa6778778bc97ad985e96f57cc497b0678db1d64d8ce9ce3a42f43066cc3ac5dac6c49ce15d3a4af0cc9ce5f57b314306332c3989594c2857afa1172bcc3b3a16a3ace73854b0e11de0db5f4c52be0bb39c66d9d068b5ec78ceabe15d2be4c98ac480bf3ace719e17a1a22f4e730db30ef0cd384c49b61863845f5890459de3842f4eb6ccbdb1e0bd6ac3357557d7905d8af17d2e26285f4af38439d7b30c295790c4afaae95f3a557)
(j 165
(e 0x17d31a7396517ac599d07393a628beac604aafa3322fa74b0a4e85c85c96a17a31c6a86a9ce18e708cb1a64cba20cb4bc2d432d2f624a98db58d870d51632d4518a399608f13acc98e2e631257d7d2ca698304891a617a126c48b1b324c83845a9a62be5f4d55a4e705e9ce32c24cc118e34cdd05dad216534cb936c172598a30b30c52bce704db1228cdb0b334c5d457cd991e639d28b85fc990cd06995e31c31d9926425434c2ca699265a8699461266385996d2bcb93841ce58db33420d31cee484c982be8699b6c49a20e760cb88f716a0e911f60cdb342356b18e88d596619eb1873982beb120d5afe67c69d1f62439d4734c69c66cc5a8e5c45a58315723ec488fb42b6867c39d1f5f467d835ed5d)
(e 0x33e070b3e4c8e95741812645caba7b834c2e434ce90e39132ccc7b325185c8d32d433619d6a5736656d38428c698ce8e92bcef0e917a67c594b557d6f033262aba4c8e93ac3163a4ef0e96cc7256d2beab82ac156519de166b695e2fa2d65f59319d75439e5dd9331e2eece82c5175d4b6b3222e13a2c45c96b64d8502cce164d5d1931de5e8b996d0599c257ade6985a82bc4e9de518cd55c157384384c55746756b09d16a2cdb315d5b4f70b318a13aae8bd15d15d314b53ad69))))
(j 188
(e 0x758d89ee55c605931571b6e785f46d9ee186ab8629d62fa639de3261b6ab8ef2c61b67b86397f3ad9754c1926aceb18e1c56ac5f59f55d5f2f633ec483648fabe55c57d650f315e19e3cc6a8db47cb2afa15f34d9b054d6f2f68f95618b594af9532fab9875867d7d55c16eaf9533645782ec798db5f4c1a3e0eb54cd0ae6c3a8617650caf8e10d90e167d891a11895f4e702e5431a739c67c73b125db0e0b71aa5d8c95ec15e61cbe9862fa7984dcaf2fa28c684bb3a44dc5f49d0e126e578579aa7382ec9f17e6daae3123a4132628d793a13aaf9c2189274c90bf19761c5f42ccc957d530af17e2dc312578e097e708634bb95e0fe65d9f314bd8cc85fb56afa6e758bd98905c84db2e5e9b61b6658c497b2da6a86a8758bf3121d65d8cb1466486249f36cc506488d16a5f8b90bf2dc2e4db034b1217e4c98a354e13dd3b)
(j 180
(e 0x5c4624b89b619e47cab17f073afee385c8d598ac5afa0e12e2c5aa62e65fc314559c2684c4b3219921454cc50655f4c90c1b1638aa9869abe312cc862ce92fe332afafa08bb56beb3ec282ac5ccc918a2e62fe6db16bb9710d8b2ea99a10e0afebeb521c23ac5dcc49b6354355a15b42da3246c8eb2142da7b8eb055b62c2aa615e34cd8afa30a1b26a4c2b625b56f09d0ab2bc2bd990b59992dec299316f1655f57f16f644d33a40b33641664e8bd39cd316d2d42acb695e1967b8adaae6aa8e1ee2b61d6192748c51c2c2afa1d20db3dd992e457cab8f70db5b5530738db2ec156c4828cbf384f762c17e458b516d2bc57cbb15f5ec3846297b18b5b4f73553b)
(j 184
(e 0xe718b074b16d49993125b4ab08fb165f4c71a9354316609b13520d974447d6d62418e548e92fae08b6afe6d83a46cb221732ac2da60b22cc838447cb995262428ce92ac6cb1616e57c6056b1b60b73ccb58db0a1312709b263816ee08e1364c482e6ca8799826c8b596ab685b86c98a644e93553f16d55c1826c9a90599b23a5c117f5f5530bd9ce3845b8709b61731865486c8b98c32fa36c5b9523e85785790217d22ca9314c08c13a41a352cab9b6c48748b99c10549d2779892f619354d978541b2e38748c15943046cae6fe8364db2d6f2b520c73a4384d964537)
(j 196
(j 157
(e 0x952a46884c8519526287b9821c228c7396a01dc54afa629ce316748548ab8be946609b62ae62ce106d9ee2ee7585f4a33a4c9185316cc93a1ce5ec2dc3a4db1929f8e105497e3166d870afa7b9561831e628c5d9b631616674874587664b19b227e58cab9c20bf2ac5f458cabb0e1571bdaf36cf72e42fc32ebe95e16a2d6578b74fc3a436ce758c5f45b86c9b64b85986d8b1ad65f4e72ec5f4628b72c67b87b9926a8b184f97628c2d65f5570cbabe67d6339c15eab9c22be2bc5f4bf15f2dc25458d5f17e2bcc917b2cceb1571872fc5dd9f36c1c258cbf062992758db3dd37)
(j 159
(q 0xd90c70d31b25c96e19371c69c9b19b44cb19b60af1666c86098707bb1667d1f302594db0d916523e60462cd936c930638d91bc4d992c1824c58cdb04d9b66858b60c9b9ce0c91ab62c930f32ca18ec08e72dd5f19f23e59430a61cc8a3e55cd51bf1af0bb39d1f302342abb1631a3166386d9b223e798538ab71d6f0c298a58c58ce919362c64cb34dd6b)
(e 0x15f0bb5ac898be8952d608d3a4c119b346182b5b0a619930ea9bd11f2cad48c59972cae6afa2ee18ab398b18b735a10c5165254c92da3162ee2ae6db9a1632aee6afa2c655c62c67c73afad5b0a34255c64ada16357c3a583069afa738c19b68fb921573cc7485a95739c1d267aca1ce3a41bcf368462c16a739650f355d7d24c3a4c90beaae32c55cd91ce1633164daca47c55d6d36cc10d396509323e67ce762c595673062fabb956a5836d7d1e659c55d372dac3868cc30d3a3e1ce356ab91f5f43a2c1b3ea5ab61d62be5bc678b595e6ac57cb79632d65c9b20c55f457857cbb17b0a36ecd3182182274c915f19eb19d21aa3ccb79b28f8648c59c15f557060b5e5f44a85ade51821672ded492a5c834d6f079ade5799318b5ec34c5ace9304ab59543)))
(e 0x6098ae095f0c91c21d618abd8cf9c257ce92741464e86d9eec587b836cf7324192bd9d25587091f070afa3255f54c33e698af1463dc384192c59321d616e698c13a43ad992743243259f18b5ec1c2649ee5585f4d319b3dc5dceb54d47064b3e65460ca30b5b4e60c3ccc1abe6383257338a3066ada1336346a396b0c757d8b4fc2fa6886297b09d2eaaf8f732410a3dc9fb6210a38a38abe932d49c21d63842ac62cbf9977341d639cc561419275bb24c9750e73059909fabe2fe2eaaf9d607d4fcc28c5199714e11630bb3057b36409d31ce102bce16a416ed495f324950578c72744c83849d182be85799262863463bd218a6c9a109d17b684c10eb13a2f662875abe6486285793a18724cc7385cd3a537))))))))))))))
(vacT 138)))))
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
(brp 162
(vacF 162)
(up (j 120
(j 103
(j 160
(e 0x286b382f4b3a86ba87284d8cf9661833865989b176b68164564692f4c30c517217265a9aba99957c6f42d467ccb0bd0cb286a4ada2923154d5d4ccad62926f4c28c79591a35256d0c7abe9eade2d217ab7b1a05295966cb309333e62d5f16d28c5e4b68c5aea2eab38b6ade635432ee16617a258598b6ab2534bc9692bc2ec658d095919d4d4b35dd8352c2ea12f5d5432be25e12226c528d2c48c79525e854a7a29229254a9a3420e4b125d58f1a452465ad6b6827ac7ad24a82bc518d22446a8a51492d416d63cb50bf2f4a967563)
(j 181
(q 0x19630d631970c35ed8d0cb8cb156cd8e71aa18e6297718530d75065cccada5345cd8d186ab82f559157325754d4332658bd8a95a405eb3632e97a464daea0a508b3125e9362a563067cc4aea919561232e62d57504daea45976071142ba8ba9220b6ac65e975334234b5152618b19752fab7a922fa67430cbeade2f61ce394ab06930c26a32e4d8fa2d4bb030d5963c7a85eb3a33e33ecb96f5248b5d42e4534a115e0bd29245936136634a958d43)
(e 0x2fa091adabe98305fd235b58952c2ec5185da46146bbaae0872ec4988b57c1924f55f2b213628c2ea5e85d8a35b4b50bab66c6851a7aabb2a09a8b6b124f8cc9892a55715f5a457d631890c4952ab96916f0bd5d422d690a958d5f50c2f55916d17a16ab184bc9a9592f468ca55d45d4cd52406156332c8b2e431a07d694c6b12525632a54d30c2eeb196d19d0c4ac62d56d19a5f55f0beabeb78625630bd2da2341f4be88d2d5230a960cbb86748d19d1824dab217505d49b312918cb5b4be9162fa2d422d752cd5f08d16f060936cba464bc6746585d49b48d5f29d4b05b58948c26c61abe5dd571891895d4be822d6918258c29c2ec9308b26c304c35b45b44d99d35abaabe6341922fab497a5245d59d31a97829c2f4c35d414272b1aaca860852e4668c9102116c284687d2a42ce57c8b394354628a199a30a5c8c95d463c919b355c2bc172c29495d4c353579)))
(j 115
(j 106
(q 0x18253827e52cef0b497a5d543564ab15f2d44fc6f54b2d258c29c498caa7a2d25e48d14b5f55f0c391aa684c858d594cc5a8b496d0895d54114d61d432cc28222caf1410d2598a59566285d4b491625c2d457c8b234778c532c24c1548116a2fa5e8d994b17aba8950b4a7a13e32c5adbd16ab68aca9a468c297515f5f41a54d314bb)
(j 101
(j 171
(k 6 0x1322d4d585344689715a304c3179179204c496b2d42a49924c2e64c8ba96a5d8b995f2f22bed089ab2a14b5b49ab1226a44d8f0568c15e5591752dab58548e5534a7)
(e 0x2ee0c3ada2ee54a92b58b69732eeac96701e4ad1122d45b44f972af8618b92f42f2b6ace04d972728ad53415a2f25aad623e5ea92ba857cc3a7a0a913d2e55f1752be5e844c4d9522e46196b2b256a8217a2eeb68409871caafa92b4861c30c31ac495249863cef2da31e2a5894cd4d0a95f409991f1364595a1362a4bd16aa4ad63069d8136c38d5b46af854a669e80c7b1a6196b2a53319d0628de204971321122ce4badac18292b696a31a6289e96d2e45b4628d1abe569260398672a49326d410614b93bc24cc111f26d5958c5342da408899160935b49957c26559058c9b13e11617d58c5b5792d4ba926afb462ea2da2fea6959306bc97329c614ba97f0ba8cc9ab09b395a357c9309316d6ad671a72dac983faee0d9972b687297557cacb0618d6ccd5859b06b1a8214d5b45dd594cd4b))
(q 0x2ea2da548af1360bd2ea618d3adaa0863d411b35d463d6d2fa59856869c5ab12172cc8baaf2b6824d6d2d6b4868d751365a57d57c5b42b4126b4ada17258cb4b1aa08b6afa4cc30aa095f1895b4685755e54b05e986189634bc96aab858c63d332d6748398c691a2d69a9723026342aec4b0e29c635412d618758d332a4152de97517561579534c5)))
(j 106
(e 0xda08b2845917d2ea5e82552310e4bcf70a104e91e5e85093e32c30c4f92629a6382269e8c32fa192a68e229a6394e0b4986388c72cc5dabe1862cc578ab065861ccb29c598348c117a17aba986af8ab1c56d14d30a5b414e368ab96916450ca094d1990af58d592cc1b42c8a122c2b29e8deada5e98609d30a5655f1592f2a684c97914b66416569059132ac8695b4cb234282b78bbad232648ca1ad62820993d52352c1974ed5709f0f529c264bd142af84cc9d16d5d465c50b325ac27acb957615590af2ae5d450a9a6183069f94d5ac29a508284578af96a2bec3ac615e2755723c664614ccac655cb4ad62c650cab94d5d4c324c0c958d4d12352c63d572b206324d5f0a1132274558af5accb3bc0c350d7d2823123a41d258da56154d2f215616b186b48d21d2a680cb27481296538c33257512327612e2bcc95b4c5)
(j 114
(q 0x625490b557c2be45ab2276a081fcb91161131fc9b5ac2823fa5e1362925a52f29ccb0b525e5f8a514905349b5aca509b09b03d9365e8524a55049357c4d52f31c292998779811771de136b5a922d69a98e2ee5eca48a49415bc5bca48c78c4a9299ad611ab382f699ad6a685e4b51594cc1363ca824bd4b32cab)
(j 116
(k 6 0x12f0b557c1562ec2acaf5ac5dc57c9f2d4ef2660bd2ac4989185685597a156a6ad62c6979360fa5345e8932a416b1752d52326c59abe2b217548d5f27cc70ab95f2d4b59822be5f4b5849a82534c5)
(e 0x4ecbb16b32c518af8afad219758c63543564324b49592eaab8bc8c95345ac5657507917d0e45d4b196f266ac857992ce8af96d2fa2d6ba864a9ac3a9261831265ac61960a098358cb48b6a92282ac9965ea7630e2d422658c970fe29c1bc33215aba8c129d1303789a8fa59b065cc9f09f02e4bd5d45d54b0a958d410c097a5d427cc129c5a92615727c4993265abe2fa5241a12daa08c185b54124c60d3b63d630548de2d2604ba92e2ea4f83c94eaf8172c1849952b18baabea68498c0a7616d4ecb7b1e0c524c18a49b02a6830249b1e2ea5396f17357d3555ccb04696f32c0c64e8971162ea6697a28660ab26183d93b13b2d457c4f49d97515f5242ed4b15f4d4b527c2ea5a8baac65a42925aaf29784f94318a13a2ae58c6d04ea9ac285aa9277868d4d2be2dea489e94d55c13a9d95f5a4a91ab27a2be524a6aea2f61953bd7527461c564c113a5d56f4d4c3324eb))))))
(j 180
(j 183
(e 0x7a85b9961aa3245babe18f3bc1826c4f50bd0f56249d196af9861b157d5705e8ab8bd29cb58b68f530c3bc618eb1c20cd30c4e9eabeabe1861ea2f43bc6aad61863bcab304729955954316d1ef2be6fd7d25e5dc99a962be63c335710cead60e51a6b58c78d330ccd5941a6b597725e156618978a199d1a6619330e130e34c77ad60ab3846d95a668e903846ecad57cc30c318e36c384d31bf3bc384e95ac30d2f2757d0e50c30d31cae2abe07099a61aeeb6a921720731c2b68cb2ca5686f5972f41b61b65e8678cb39436ca48cb3843958f5b4a90d295a354594bd0e532c7a82f4e563d3d0c78cbaca72b1a30a63c4bc9eb4a65431eac8cba22c693a30a0873958d5ad41)
(j 197
(j 78
(q 0x2ee5ac63c6756b56434c6f4db1caa08999592821bf32eaf8b599756450533675850b588fabe55d9d65430632e88863b661b6bba822aeb58c199b1415dc6186187a9a616e748e10d3156728cb9b6b5ab21c23946d8e96558d15f0afb5665cc6baa7042f48f91152c9996b0caa86ac86ad5f4ed7d05b98f4cc16e638af9a6a08304f50af3242ecd530c0892f54136d3d)
(e 0x31a9f85da860d31d6af83bd6b1d6a18738cf55ca7065cafaca55cac9760eb2ec2ece74f44b9860d550d7904b8598971567399306a9ce3d4bb5653305d8b3156738be8bea5e5dcafaf2a5830d3d0c331c5acc185cabe18e58ce15040a0abe73ada63457c39cc3b4617a5898d5f455a861c21111b6638c698a33c70a8215f25ebe94129c2ad3352c57c4ed8f2ee5ad572a4286ba85eaca30e5ac9f8698c7564ab85e92f52ca70bb0e11d62be7782c9aaa195930c5aca5a666685689996b334738bd1592822dc282b6abe48cd307d36c564a58c195f25e5ad4105ea826d98e0e711a1721cc6696e0af504cf2cc674504afada32648d3d0a72d6669a62826d9aa066ad6ac863d832ee5ad331a527a10ac686d8cf17aa5a822865ad652ace5))
(j 218
(j 99
(q 0xd316e2669f8c30cd5ac24cb593d07a95261abe05c8e15dc9d18d5ac2e4bd0e505b93a5b45eb0617a5483a53d0e9152ceaee152b5ac61c21ea9e8a90a95b42e4bd57d4103a47d2a45dc7284d9d25e8176b5b5a1525dc70a8257c57d950db19d38474afa4e89987085494e1962ec999de36d6b0bd0b8aea7a84e9c26199aa487284f4274bd3a426ce550448cef0e54cd4b)
(j 106
(e 0x5b42d63d461aea5e84cc6187a9e86d8c334a2821a62825d8c9a669eaee1436b4ce82ed5f4f40c94f58955cbeb462c49d0be93a1825e85dada36834d410bb0bb3055f0a72d6ab85d44a8bd674b6ab2488bb86da825e54b039d332829e96d21430ea187a8659deb58ac94330c56533296668c29650bc92e2f2a58cd04297ab2b7a0564e7276428acb7255ca58498a72f4669722be4cc895b419aaf94b6b414e156999120fa74b3a133282db85b8a7266c994b4f4e5)
(e 0x65ce50cd3845ac5d4b11ad275491822a45dc3954152c1b32b25ac6db123a4304a58a92358d0c495930474a7a1ad2824eaea31208d6e4c11cab68ac96b334b9036ad650cac899a9615f4f4ac81d2dead650c34aa1abe4f4a90a952c8f13d1825645e54b2e4346cb8998778dbaea1522c4e15ad492c60ab674a1a7605e91e538c3292af95917952ccd03d4c130c33457cd3069abe334ef1d22be70a8615f2ee6983ad113345acdb054a22222668b5b2670832677ad6ba8705933a5491335644cd4b2757d)))
(j 190
(j 102
(q 0x5e9970ef61c14e708ef5ac3ac708a917a2ca779864cc055b2eba9ea3842be7589196b2f2778b289f1627094e0d3594384df8eb1dec38a185e8db1deb5b2e1430ef5addb17abc850d110b108f3842243c9dece8c76ac17b65cd59deba98609d09d5ac2b4ab38430e5b9de99a9256409f17a4bd7929d4b)
(e 0x5d9ea618708d507a97669a861433242d62ee63b2630ce11de3262ee5d9a61866d8705933a54916732e1aa3bc70a66ac870865cc6ad62be619a633c5ac61cd28c357ce70cb0c315f5e434c7a8699ceb5873a665e835661abe4cc3d56b32448c275771972661ce2c4274c376c705935ac23c5ac9d57ce10c988b65c5dcd33a54915f1920e157cc316b09d30d494ec34c17aaf8af9ea619334f4a90eb0632ec68c1b42ec9d2a4c3064b46d2823ca908f2ec34c618eb274558619aa64d430739765dcc9ab26086099725e33c3bd5f1ce1233846083bc7093a6a85c9ce538305774cc05e9ce7146099d57cbb85e8c94bd792a54b))
(e 0x2967298d0629522b56d0ad1529e83d53d0db52cc10c3058a925656b3342d61c252d8d32a504ad0ad5b49e81526188b2349e89e92a18924cb582a58939c6d9592b4c10c4ada19650ca58de98d50452cdb2b40ad32c6245d504565334f4e51790ef5accd2e42ec9987a99a0975043356b39425c5886196b334714a09952a5490c6a821850ad6346253d504e51823340cb565774cd4b2ac1124cc468cd30422456865cbc99aceaea19a19a61860af2b683d4cd1335b452d3d2442da4b85e56d52c52dad0bba96ce8c98a0a969e8b599a729aa2d60db31e3d54114157c619332d619a3a5496b4282ac9dd141625851892ee1436b44fd855ac26665d6b5641ea6a857ce10a95ac1622c9aac2a82ce82bed694e1aa2c4c30c49ca19d224d5504504282615931412ecd50d530d594f42c46955f1576f454b2a16b55c1d2b58cd56450d952822821b6bb92f1775e54b6349d)))))
(j 114
(j 183
(j 160
(e 0x63d910b59f25e463cd3b12ba8624bcabeca8a497561458cc48b1b2e14958d6b2b22d66c41f2ba98518f564b59222a4bd0245a52b4a1863d6365c2b443ad6b2b7a15a2925488f8cb14a7c8e48725a70c764c9156432cb90ad0ac95a4887c9aa3923e452465ab25281e4cb2e4524ac8f91725eaea1f21f25a8558b71b610e3c95a62447c36d892922aca915f2e5b15b416eac8528549b15b4c29962f432e3e47495a1b63a5b15953d0b92221b631c6596b58c2942e4644b694a658cf17aac91f197197042aee21cab5658f1595958d)
(e 0x678b69a6af81d6cbb2ab28316b29a6b5833cceabe48cc7af21895dcb58db55c0c1625230898cf32c6dabe5dc0cf4d57905e52332c5eada5a93352c32c5382f45585999e458af94ea5ab20a96f4cc844d6b6042f66f56b1b157cc78afa5e37ac4b0a25ed2862466cc4b7a3356b25eba82f4b50ab1cd3822c6c4aeab5aca05aabe61d35099aeaac82ee196899790bd21d352ac26a21cab36c6381a6c4b3226a66d752756b0f1abe1a6b58ab1b663c5ad89059abe97b0a15608f2dcb518f10eb5acace831d5f1874bc61c2d5772ac2acbc99e36d6d5241aa658c78528ab32d331576042dd6512f2ca538af96561d3d))
(j 197
(e 0xb71972ca698c71362ac52c19ebcabe18d52d590cf55c8b09fabe2d633d571790c498e16667adaa58a1aca5a8bc80e769559152ca8c0b0e2b24ecc795f19eabada0d31ceac869aaeb58bc99506a9ceabaea12f2aea1aca06cd5939c5b5835e4978bcabea594e34a2ea12e6958d16b27ec9ab20e716d36d970e4adac185b8db25eba8cf58c156638e70a313635459cab33c2c65d5830bd23e518b336d4b0355a558d655041ce5b54119d0b9b2e34abb98f2dc5d41772dcab1a62da5993d3545d4c139d5903355934c64cab5ad33)
(j 106
(j 204
(k 5 0x16350c12eb68cd55ca08b69572be099aeec9ab29e8b19412b255d751332be156ac97913d5054b)
(j 216
(q 0x2ee2f2bd86683356b5b57505c9ce5ac3e469575312a082dd330c39932e5415b4bcac60b697558d4159c5e42da7c94d58d650b90b6a765a8d08c4b6ab5833c53a9a6d57955c504bc82d6a694e6682e53f16a3221f2b68b6aeaa09796955f)
(e 0x312654c39572f25056514126614b5e4b2b3a6555914b15661c0d3b062e4ab4fc2bc2e4e72ee99817255a7e30699b2aac89f86989f99758ca5a823722b2e4b2a2c655d873e42e42e5432b2172a58c3aaebc85c982b6857cb6865cf9172b1987504ab834eb196e5b4172b18c7977564e74cd4d18f1ce2cc33c91859a2632c6d8e225e60c28263ab25ac1c9505632e65ac335872f25654d16307333443abe5b829a739232d65c8ab3bc2ae2aea6b362c6a085c8871223355f14348c3342ad33326b59a60b697ac4863d5918f50d331590cd2caa19575ac09314e9fabe55d871430bd2965caf20a590e244ac97a2b232c32cbd2e5416d44cc18734ca757cb58724bd1c95b42da55922a08724b1a8219a7256b0cd4cc6dc66af2a694b69d75)))
(j 204
(q 0x5b5490b58c49b657d4958c2eab593356460c15f48d892ee4bcb5266a58af9490a495aaca820b5ac633543091977060a6a7393b1b6b68c0ad6634668625814f4bcaae13a18d5d56350431aa08c9a665ac66ab224617948c4f4569ce658cd0a53045d52f1892ea6da965c867409b4f45256d5dc674c764d330bfada2661ceb6aee222bca960cb0c764cba981524524cd5ac52c2a54159cab)
(j 211
(e 0x1362ee99834a18d534b72ea999415dd591654fc09e8ad2dd595046954d58c504ac98157c266bba960285337244ccba922304bc941565890aca662d4a087d099899a96bb95f15929ab5936748ac85b4a5b4a30ec0abe0d2a82b6ac634a34a9f8db5944ccb1861d635956b1332da246b19651971935944ccb299a0ab64d415ac6d92f5d549073aee604bc8c78cb94157d752e61666944fd753022822e6baab2b68334c793b2eaacad61594fca18d297550567026cb732c16e65aee2ee7397305babe12f61c7394e0bc9a6c08cd5ac69541065ad699aeaa68a096b19a19139c31273a82d28312c98dcb4aa08c1b0e1b66e56b5b41ce99ab2286bc82da7c9b9312a0832ce74cc334b6ad63560cb5053b5e45e460ab2c6839d4d2d625e63c34cd29cea0aea0935358158c564b689ab02346ba8a7024c9b15616d634a932d4152cb9)
(q 0x4fc7489fb125e42be74864d632e54115f0b95b457cc4a822ee136af86d972bca96222222bb82ad772ea5ad9d2caac82eab59632be604588912f457c2eab595f594cd0504a51e42d65a8b299a488bd5b42662d6ce84d8912f575175122b69815dd49))))))
(j 102
(j 186
(e 0x1115e49f57c23c4f84d84fa5e5c8205652be5b96a05193aa18d1a926186797d0b516f5acc92b25e453429cb796e28691853abe2d6679f217d30e2de156bead6a4aee11e2f418c5e91216b5245e93a618619d669814ea696e30c564d30d33dc14e7b87a9a634661a862be1332dc29cd3534a5811ed198610a53a867c9aa0d516f524524eb30cdb05bcb730eaf8a5a4618e2dc524cb1761366d85d8b92d56b0c717216e5aaf21d629228cb714b29291826d235aca70525c15ac32c638a157c5e45ad495645ad6f053a9aab8355cf2de0d5224be8588a15bc5e8a368c2758d50cc30b1a9a30e1625dad62c63065bd590a69497042bcc75acc34ccef)
(e 0x52c2f2a5ada2be5ac3ac6d8af96b6757d0919771867797d31d490b6adeab96513305ca66be86995618616b69d3331d4d067a9655c9d8a58a5af255cb514d61c5347795716a36d6b023e7c88f5342a4c758c5bd430ac93aab9861de0c33bd432962fa1c2b58548ef30c2ee5b8b58b59de6198e0b5afa70956a6a66c682fa445792d44445e54b0c6a5e2fa6196b58d4316b4fc30d57077ad633abb85a9a13baaf8b58ceaae16b31c9d8ceabeb198625e16b3bc5acbb9c2ce816275abe3851117952d7d52430a31a7c94e2ae634c35641362ac639c215765c5d9de13b296bb8ceabe63c5243bc70a96be8659575c44fca19495acb502224f9723555718f4fc1deaf8c75244bc918bcabea58abad6564a7063ac60489f2224d555cc35b599))
(j 186
(j 90
(e 0x2de5e95f0bd35589044b3acc8b1830caf9de6a9f215a2dec69720b72f434d5f3a45bc63457ceb0c332e634e705e9d6b7aae9a8698c717a332b68af8748b69727396b58c57c73aae9f86255f2ca3a42fa18b5956f48c5945cda50f517a30d6f0c32e55f34c09ab32b68ad2e4559ce15f34c2acef05696d0912f48939c34caf0e715a5f4b909317a619aa0b92ec2ad6f05d9ce6a99ea181de326738e9067b2ecc855b02b5afa12f3ac6581de3a4ab21c16b5f4ab2dabb8bb986698cf5bc48c48ce90c91861922b44e815c9b2f4e919eb5834c34c3bd815f56b3d4c752415f31c559d20cb4bceb0d517a2da6281794d4c51823556d15a5c9ce0b91f42acad1022f46a99e12f15f39c58ccf0ef355a35f54b)
(q 0x3ac5694e27422c6a97aa5af25ac5b43ac73b1616b3bc5acdb5bcc31594cc60c3ac354e72b25387387396534c638db5ad3f15f1aa19b2ca698cf09d33214e5e9aabc819e7a9a639d6b0214a59aa5ac5c9ce9985e8d50d55bc324eb0b797a778e730d43))
(e 0xa493d13d3a44bc5b55f3ac0c93aca584d46259955c57c9aa9673ada1d29e9721ce1a6b78d5abe58c5c864858ce719233c74972a5afa2fa4d47780f55f53334c6796d07a87a97a698e95bd492ce594ab0b29260f530c1ea61abe186bb8b119ea485ad493a4a598e2ee5ac6d9652961b6ac830d6b1b62ae52d792744cc0e758c6189d2de698cf50c2f2478db52d7d02661712eeccaf2b69ce36d4b05da7eb58a5ade0bca964fce71b62b274ace0c35bd652ac3bc444d32f25ac2ec1592d6739a6b18b599e5bd430b8873ab2698db4fc2d63322a4e7179332186b79b6b6839d3516f664bcab216b5bd7155c19619670d79065ada999ce33c6da965c87a8ef1332d67498e2da0bbb129e87389ab1214a1de5ab32b68b68bba7ab7aae05aada738cb18e33c0ab4d4e75e439cef1d236d4b604c1))))))))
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
(up (j 162
(j 172
(j 110
(j 78
(q 0x182c89992ea1760bb55ca9aea0c32ed73654091674c35bc296ba8664c32eac79670b71ce17661aee31e5d45bade9988f97f0db17339c5ccc365c67454c9962c5fd670b719d30d6f0b71862eccb9a5099665775742dc618125330cb5cc34a6544730cbb0db08d2ed93031c5db2e5bd9d0bb6555d175079122ce9991cd6b)
(e 0x26432a1f2b585ac61b2e4cce72ed75031edeb3a58433c73aea1ce56976458688bf1767b8b58678c35bcae8bb34c25c18624976574af0ed0bb1534cc4ccb713330c5dcb89b50496041a5bd3327696b19436cbb8c32d6639820dc867ae6ccb3a5c45cd750e0b3ab78608d36042d6ce8699bd19d3056f1712ded08518bb15334cb5b025d4d10ba981304518c088faea63860999061ad6ba9767682ee6748d2ec604c31771775bca30c5ade32e15ec796f5cc5ccc599d5dcb70d318130d534cc1990b73dc1ccaf674639423023885dcb71a12ee604c32655d1e42bc4c85689965415e678579ce15e5b9a218b2dc304e74cc15eae831ca516e2856f5ace5))
(j 86
(j 118
(q 0x18e30c16f69db50cf0bac68bcb4a22464c63d8d2ee4f8c6b422e62febc9772dec88c88f6b9ec09820db2ec13e6d9821d61a25d9861122f24f99e13630cc75d46045bcc0b6a1797659534232a7057517917939c1cc7083cb6ac0b1a2ee5ccb7859ca9b1ac0b227282ea5fcc173599)
(e 0x9107b8d20c32bc793bc176618cf0ab34432ceb17905291e689b66086982a645af21662acd10bb30c30c27cab1a632d33304e70af0af1241b67b8d1186488664c327460454c61ade1412248534ce10d31961a4264611421e460819ea5aee5bcd1026c79132bc94e0db66c7396f2a6ca86e4e4ade1cc15f088c15e454cbcb02b583842aca55dc2ad6b16b2dc32ce74cce50e71d6034b025c9a61ce3dc5ac27c45af2344b91e45e49d0c306193a578a31ee16b124c09a6664e10738c30e71866982e4184ab39c1a4c33441866899e2ea6daf22ee17652cba8bc99154c5dd6739d330498c334c39cd119e1de6582acd33d439cdb0db3dd6b30462c50499b22372b594313359c6049986056b54c1a64caee0d35adbf0e737e5ac4c9a2ce8308c11c90f215e60b3a14236c6796b16739cbbb020c225cc0b1e2a69daf272b1a1a61a6708e5069972172c08a584cb02266bb9cabc8274e130d4d))
(j 118
(e 0x30c36c9d6f411a54c619911710a16342ec3094b2e46345cb021792844927c2ee4f8c32246399e05c9ce2ceab98118147c42b6a0bf6445bda11735e42845fb1a1916d581194db30409931c5c93a708604146349220691ea4f8ea0ca4c88f8f531a4485d8599ea244851712f263447c890d2469826883522ee6054d2e4db1a233c1532e5812e66387398d3020c0aa64997709139db53046d5613943425c8c88bfae25cc2fea5b9a5846d56b3059903e9a20dcae6664bf98b16f32ee08e6ac22e64cc8fb520f2bc8fa1d44e97230575)
(j 166
(q 0x34c9d6345dd975745dc32d732d6998634c897f574c309d06193aae865a9626579133142c083ac7395e0af33cf105e485724215810fa244d316b1b55e49d1795d4b918114b2845dcbc973302ae8b998f4ccb583c48d17f0e15e49996b2744c8a5674e5)
(e 0x1777646096b04296f3845bcb90429c22865cad60f55ac73982da860870a761a639c9d9ea63d790c15d42665ac6d85289954cc707919669834d772f25fc34c65ae61a6b796e16b5bcc30e716b15339c8b0f51d64c85d96f30c34d3330414b5dcb9a665bc34c30832dc95bd6b0a15e4e56749d0d31721ee2e4f10d11e24c8bb96f031e73aceda8dc9b562d6b11f32e59d330e727647cc7af2608305b93941ea4c86990a2f23ac4c87784f8cb5e4c30a50e72acd10bc9ce34d333040599a27b9b6182739221ee0c35ac10e618b3344c13c4196cb9336642de3c56b2665e4688658992661566898272b3a4684286993a3c411a09b39cbb9961325b8c717ece83e9727280d321432c890cb1249d0d32559d0ce98e2fc5e4cb0f512a61932085714b93840ce946708e72141e4788428619e2578d31ca4c84c8910e72148d3455d)))))
(j 164
(j 176
(q 0x1bad58cd82d46894634c3c4c35dcb5b3a2da66cb9993061b1e685872d6a1864c76aee5ccb31930cb5fc66d570ed61d1f072b1e1b61de61b0e0d12ccbb868c6196a33a30cd163d6d0b5865b0e728b58b5b3a7093a0c99b65aca528625e75832c9d286619ba1d6302708c33b56f)
(j 169
(e 0x19d33635a76ade19d5bcdd1ad33ab586adad5cc2cc8f9d90d109d5ac47c7b8709a61dec38c3986b7834cb518e1a2598b793ad5b3a0a930c16b26672987674c98e89e1302705a35bc65430d6f47c177674d7aded59732b57d02d6528b1394c71a62d6678214d30b333c5696a1e26182b4db19e7685288995a3b4d10a31362fc7586ad8130c18675ade6eaea17731e34d9d0c7b3a618c78698c35fcc996619d19e1a2598c35dc2cc678a19a2c7b5634e50c1d6a1b460d37059b05f4d15dc2ee6896630d9d1c93826c5935bc33c374c31ab346be9930c30b331c69b368fada1ca18e30dab19b6c4152e6b323325cd951b161c2c45aaea18633c5a84c8ad3947086d45ab366c4d15b464c0da764e5199152764e11a256afa1de3b2274764853841a64d8cf1d6384e509d1c230cf967579)
(j 171
(q 0xd198730c30d9d5b46cc6c4c35c41a20a5344f130c3565bcc33e57506e89d15e1b6548f130c3b4b50c315e68831e5d56f30cbf0c32de6985b46ad7530c9f66c5c45b58f30e19e32c32cb51a20bb5d45cd9b2da5c4c30caaeac7b2e7381a22d4a32e6678d30d136c30230276a3e2ec2d4274a917523dab19d3c466cbeade61aee19d604be833cc334c5f59308b1c133a5d8af19d142658db65d6b)
(j 181
(e 0x18e30e688cb1a52fe6985796e0b732c2acce9a6c78548bb17e13a638cb1c93025baee1a615a1526996a31e284bb9962ee2a4b70d12bc67457976738664ce99563c63d81195302ba8132e09760e0b3abeb4a1426bc7059d60478b0e18f0e169478b3a1ba50afe61815ad78688cf50c3c2c38a90a18c32a59934a0e1665931e2ceafa1996ecc3ada1951ce195374c32ec2eccb1b618ec98ca9a21372ecc999e3941965a8d10ed2c4f15d5970ed0c78619c2ceada302bb8c3b2e1873b5716d41a6ce813a708f0aeece8c99431a656afa0ad5f45f59d44c6745f4d330c1dad8ae21ca06595672a2634c44c729b614a34ccf0ed0c7374c35d56f0e51ea1a639454872bc20a939470b32568738f70d33845489d0e12d43c2234ba96a1c24e9f23b20e132669dd92b41a64e9f272b3a1992a438472b021a21ce394b51c2c9ada0ab3441c27299e31c618bb0c717630d753b579)
(k 6 0x5bc25ece8d395abe8cdaf264c5e597179076a5e59826ccb18ecdafe05198e36c156bc9962f25d834451af267b261562f265a661ca4cc1ce2959d344394ed2cd77)))))
(j 188
(j 169
(j 104
(q 0x36cb90a31a670855833aecb56548558e10ab14e899ca2ba2342a4ad34c18f2347697230cc139c08534c54861982738db0ba8e662c619da16a15a549c28f87287396a2a4ae85ab0e9d8698a90c70c72a4598549a642854885304f5)
(j 112
(e 0x3e41a65486991e11e26447ca931e5cdc916d664d88619b139c63cb9ad6604ad0b993a2e642830c604d30613025cb1a1a631a22cc30e52fa6789d91f2fc634b9b2a2e6e69525682b4e536218e30dab1816640cf634ad2a4ed7646acae8ae93a0a139456872972c082ee639463ac6d86399e0b1604d321409b2746acc395a6185cd8723e604bf1813566387288b33c2ee47cc7981634604b9b0e392605ab34ca95341e47282ac9b15d30c5093a0c71a6429620c70d32fc8513a5483027c8ba5a81a64297e1a65484c9b61366781161ce4ebb21161ce4e94254815ca92d4c32b59d)
(e 0x13644c9331c0c32b4ed1621751da5a9723dc172558c31da608458b908b0b9136cc8c13b4a905d3220b524c50850936899ca678c0826c53463c6457f30e4d85c89921d8124ce51863ac2a4c10732ba05c9caa699d2a41751e47c9362e4b50a6972428549812c426cc095a15208d2a44e97216ac998273869cad18d18d2b421d4d0995748507395a548c996f2ba4e81a76456d604c996f0c68f75ac9d304f534c302428a695217e1952a45f95a33c1365698e0f231c549727681e4678992b433cb30ad2fc6049d8d3a3e12626cad11f302ba86a4995342824c8dcaea535912e4e508d0b917e3024d85b5812766acb9a267684996f1f26187684d95a27575304db)))
(j 174
(e 0x1866583959b60409939468b360e11ca3459b6fd7336c1962d4688ce8c350d9b0d8b36b38715712c21ca69c1a6d38cf2a54d0e56757339c67433c578ab19d39c39470996362674f519b60593186050b02196ce9c22e43847b9a215639c674c09c2698558ce9ce72a660bf2bc384578cf266c091f05c9a633c689ead18ce8509ea3b4234579a21a6664cf19d1c2264e503d58d534e28ec9c5332d38d2ac25cae6bb85582fcdb0e130c74c74ce132c3946d8c399932da35dc0e50e72bd930af30d7734432c7282a4cb14233a5f8b93841c2578e29ca674d15cd3b)
(j 166
(q 0xd3070a666dc584bb19d19b2e5815dc1521cac0a76bf865a961b62ec1caceb02b98708c708b0b3394cf0c334c384729960a96ac58976063d876a4c89b92a41ca30b1a17732254b565c8738db0c389799b2eed595261869ce72ee33c2a473d7730d736dc2e6bba96b380f25c9763923d467ce10db17e1c2678ce833cd30a132cad634e52a415a2e4d31131b632ce182c499152699ca3dd810e50c32c43e4bb5d56b)
(j 165
(k 6 0x6798112f32c33c64c345135fce70cb1ce6d85c416a608db0cfb1a68b36356356d98d99ab6757d39d67073afa16d64c658a3266d58c69936043843945b4e132c6d85a99e2ce688c12dece86d8cf5cd77)
(j 179
(j 118
(q 0x739ca68839cb99766d8568ba8792e47299e16a2ea3c98611317613e619a22ee12ecd96b36c30c2b4509766798218e34430e4e9b618639c61cdb30430c47c498a12e4cf0cf1b67285d85c99e2ee638899b618633d6d6aca9)
(j 182
(q 0x1b919b634c39ab177674322bbb62366356d387a8e75ac356d9aee5d897873b6669c186658f55ac4ccd5aeedb863dab0db66d6f0659ca384d58305331b31df66c66da76ace70e51c28f81f25a8c166cb5b3ac982ecc33222ea33eb59bb356dc9a116b69d81)
(e 0x428e734415e2e4e71ee36cc11ca177344f50f53566e5b10b91c21320a932ce10e7304651770d326439cc12d67a93a05d986093156c99cec7875861b2a978758af1a61d66d8ba986cd82ece710e1ce578dc98130c7aad61ab4cc356d2b260af384608e29ca326e8ae619e2fe618af34d772b43946089906c4d3274f50c134aec8d89b903046d2a5b72de1b63ac34c22ce73d4bb11f3721cab9bb21721ab18273952d295abe83b2658a13845ac5fce7304304509b61b6196739ca1d630c7a81a6428d216a1ca34b027086986d9862bc7598218219530c698db38439cf51d61ce728cf2a4ad06795a15a2a4d10a13947d01a67c8af2d4e70c7a262bcc10559a27a8609d60549a6344609ce1666d8cf0e73ace52359d)))
(k 6 0x6e5c913a6645d831c852645a84686d90a6e4c1060bfa09f305cd32a348794c160403cb42708f92741ca39c4e9f2384b504eae611a67d6b2de17e2757730436c738e53459d))))))
(j 124
(e 0x19e5a8d113a1c2a68c592e0db2746e8cdadac9836c9d2da53427430d43374bb0c59cd1e46b49d0db967176c384eaeace85d9935b5a106d9576742cc2cc3eb3a6586598f30d6f055c39469acece8fa18219d244d11972de5a8abb0e31eb396b5b40f68f2528b38e4bda488b5b52ba852ada0b79865ad8b2a617e2bc61ace186509321b30c3266bbace5b4b78b7ad603998669aa6ce8b7967584dd0b585d0b58ba5aadac68b096d0cead62d6b9b1a0cb16b34d7f4cc5b597535810739750e16749d31a0dc9520a5394b316763ccb33a1a214a728ba8ba8ba584b539c344f55b541)
(j 92
(j 176
(q 0x2765cc5dc36d3b2cc4ed8b0c7b16ab8dc99b0bb3b44bd7330e30ea6a863365dc30c186bb97f4ed8b0c99774ecb30af2ae31eb6a86d084a861de50c09dad4b56033c613b4c0b72daace0d32da7389d16d13b2eeae9ca3845754d0b997736c28d570bbaae618c0861b72b3867a8676a3e2da0bbabaab8ed13ae48ae861b728f8ae9b932d6f)
(e 0x2ee608c685b48d1433b4c111f0fabaaae30e25e1863b5330ed2dab59825d45b5a959c4cc39d872d615218e789da1873b5a90c31da32eb58998ed5ddc95346a439dd92ee17734cc3a9a6655d11f2e615eab81ca4caa615a7154b5b462d6b1c53b2ae85b447d9134c5ccb89776ac5b4e52d6a683957d2da2daa68ed322ba85ccab861ace5ac2cec6b6a56834e175b51c2b39da16f2cebeb22173644b5a9a3464ccc38cd92f52c63d75175266a988f8a9a662e6c3a9a3366356b5b5b917d0ad5d45f5572d623e2a64ccb5aeab695d664264ba8c38b5aea3e83d4788e52655d072ada30e30e4aaba5ac3ea9a16a1f42a65ac7d534ed6a5810a98991672a65696b061cd599305d2a5c559c59d4b6a56d0c8b321e2b68cca961a6b3aea1ce3d43d49957541))
(j 84
(e 0x1a90e51c2d88e71a9674674738af52c67cc397f1ab64c63d9711f356d88688e1674395a159c54c73839cb58cf3c59d5741ba3b567072b1ab58768b596739455d871676ac23e729875356d16718d5add90728d3aa6b9866cc397354d7f0a6ae61ca6ad531ab52d6d1b930e2da618c7afa0ed6ad2f0e569c1a6999871daa9ace0dfafe186a9b0e33c72ad6d4b021b92de5dc675535b453459d7d0991875355d14d0997156d17d056afa375672ae2ce54d6d11f0e53cab6a9adcb02c886745ccbe8ed55c6756d6045b4c69575ac6040f51daecb02674995759903b43b56b6d4be86584698234c6c4cf356b68388c13756706accf3b46e861982ab836c33ce73b4b5a9a2863623563ac619da1da7a97d0ed2666e830d87535670c397f39d5d0b9b2e34ca6ad6d48182618609daab95d66571)
(e 0x3056d1c216a304ed14167431ea19bab08b08abb26b896b2a60cf1b6b8a9607a961274e11ba2d55d03456d54c0f13456d1b61b672ace1ba0f75b4728b99a629ac3aa61b6a58658db18652cbf847ce518634e6998754d5d06e8ed09f61d530d14bc32c698dd63d676040af3446e8f76046d87a9a60c7604604d319672ad625e30c4ec8fafe2cec0869a860cab5672ae65ad611772da1732fa675810b55b5531811ea55d6b0768eb1eac08509ca19d604e157455c30d772e62eec08ab97768436c70a3e5ad6166499)))))))
(j 120
(j 117
(e 0x27457aba3042bacb8a707905d1f4935d4b312a5c8ab98928219722c57aba0ed5c4c12a42e25d4c32be1ce57d732da2eab094b189332ae825cc3162b78c183faee61caf97515f0baabeaea9612eb79662ae61cae8575a9504604d49860d99ceab94d296c48618af182acace0b12ba2f42745183c88b25cc32e429c5c4c3189574a58a58ceabaa08c395d534a9314cb04faae17524c5992f0caac26053b0bd30ea996a1662ae49821cb35d42e6598302a9966ba95727c2a6ba97e768b085cc9319b4ecc4b2e5bc2bc3329db2e5bd77033acb95e13ec3a762be49b060935d44eaa6ae82bc499de09715e3e9662ce57c4fb2e0af18933a584c0b0e302bab061322a45189713b2ee5789d9592759757429a4f85489d07d27d5d5ec32c2d48f1872ee13e2ee47857c8f24dab09f15f23c5789d09f63d973bc1f462952ab82945a91e28c304990872a41e4970cb2756f30cc9)
(j 122
(j 115
(q 0x2ba17a458575870a994b22c42842b0e59859822433d436255d2ae579a22ba504bb0528a90f225c524ae95922cd130c034b1aac9a2608296b6836a9a09d19761d892e2ae952152cc8504af1822ba4e8c4a9a5c98a2d6312665572b22745645dd4b2cc30e5e8b913aae8ae94109b52caf830d8955cc51a931230255db30c15dc3055959ccb)
(e 0x1b1159654674b796d1532b25b58950418657aae0c0a925656f04185c916c4b32b58674bd0a6976189224af09528cc9044855922c4972ae8ac8891575acc10b59d537aa4805991252b7a149604855b45d31a15737ab898118937a23ca18b3524132c49490b7a92deada3020a3264f718130559060ab216f56432c564c355ca59532644ab1a5e8b8855d6d14b6f4d2b121570ab132b6b12c68154266deada6958952467433d8d18d32c634bb5648d038b0230e30ec0832e3e8a08c32f49967465d716a432c618af0890658c361ca90c39864c8fa15e5e85c88933c1762f4991532cc1f4a309f224549ee19e2e45e8519532a42f42f5872648b6240bb3dc2bccb15633a6188b26559574d1))
(j 157
(q 0xbb2c2629ce16b1f461996027cbf28c65860986b682ec2ecc315ec6ab26886748f8d4872ab2624a10558558fe5c8af30e599961a11996043325c987624e73142e412a4c98d32ec08518cb0af30c1fc5ed9d2cc60ccb95616665c65d3761d890b317e2ec6185cb122bc17a578c31c430c28cf72655934430e32c15e5985794607d2bcc365c33abb84f9ee32ec38c360cd13255d)
(j 172
(j 97
(e 0x5d45e8b59732ce9993a6584cccb30418e0fa4588d1825c82e8e72442e45748b0ed5d4a105caea528418ce8c122c21c41aae09b6755d08b0a311638821c3e9465ec5d81f4ed30a092ce9165085083d05c8b31744f97b3b491050ad660aea071124af2f4cf19205d8cb13339d8d2342344c97a132294574c18fa0992f58d2bc31a4695d2de3046583482e82eade1c4609165e85e95ede86f41e4af2de1ce5c8fa0bb67460c5185d88f13e28d976f427c5241745db2ede8ceb4232ebd92217b0de886518fa2bc5248b1c4bd18211611623c5197a1165b47d16d5eca55d4d1)
(e 0x2f52315d1770bb932ae95748cd11230a095668ad613e23e59cab32c2f4bb81f4a15ac6485e9a20ce97aae85e94e4685e855cba97a574d11164f81f4d102986f60cb597aa099e31a65c574b58d133c609ce2be2d6918638bb1566889992312611a15e919a21233455f03f95626c4689d126b59961332ac4689f13319629c1568f99714eba9a2274578af9b324c4d85797519624cb31752ec1561fc4191a26665982738624b3116312304579a22deca8b694d31ab5865a823221da33211a57956c4aba0488aa59860ccbb9a1dab68bb9962ee55aba2a6ca8658e72eeb583fa82197574a08ed26d7533cb9))
(q 0x18908d15f2f54108b2eaa98de9750a999d5d56f5241822958d17a0c129575196ab83063eaba2f4af3445d4a18a995d6045d4cc8c155c2aecc9751462de458c132c312ae94d0d155c574a92bc5741c4af182122ba97a16f1416757516f2cd4933c62463d8129a1536745c8a19536255d0ceb0ea48a98c4aba305990c38c3b125482258930431a60972524ccaae0a51892d48903c84392659859b1a65c688bd1765c9495d4e7)))))
(j 114
(j 157
(e 0xc115e2fc1a25f9460c5972768ac97a5ac5f9b61426582d41eca93844389316e2e45dcab17a15926c5e49d0f74dc2845995630232e60c7d0c38852846a4992c2bc85b8309992858917907f58464c9b13213628cc3b128f8e6999312599722f22a6ac854b325f9b6161172598b70738b365c39ca7306558709466888f8b311f2e45dcb68bbac20b3604b0ae6d3847d6105cac259b321d31776840febbbb21875dd4d69c61d8919b2e62e6c98bbb06b0af22c22eebc9875f416632e518b0b060d1b32bcb26bb8bcb0e55996ae82cc559ce1565f8574bf18275847c0f6bc98960cbeaba23e2cd6132d7b)
(j 137
(j 165
(q 0x2acb785c8b7956bca465dccb0bc96f0659362842cd494cd770588bd1972ad792ba9182f2bfaa64998e13316d2be5759904eaf22ac5e55d5f4cb0b69592ac2e5790ab5f429d53344e70930b515218ece84d982bc86099d34414ebc8b697915e689562ee5bc9b8ac84d8e15e42458904d8f22a58154ced0bb8c7674302a98738cb5dcab574cf)
(j 174
(q 0x6d95f1375dc62431d7733c09bb36624bb922265590bba7ac097a1595acaf0acade534cb15f161534e707b11a17e535771ceb98e88322b7922166bfab22a43ac63932050a7a5e4c185097e3a624cbc9832f4db05084c9b62f5bf1835dcc703c942312548b50a92f4cf60417a6385c85097e6d8ac851af22f25499eb985e4cf0932cc61ca739d53)
(e 0x2b22f219926ecbab2c99815ac525612ce0dcad6ac836c5e8c71a933cb6b6e33a19eb6b02bc83024998e36c524c099e1ce36c976ac5e4508bd302c1aa62f2af8c199706795a76850af2a685e4db0674db3b4bc96b2f42ad8f2e632c2da548c0af22e4598598bf19e31d59033c63af25e836d7917933c59b02428564bc8ab33c2646796614622cbf0ceb025646357931ca154c215611791812cc678cb2b2af86749d1662d6638d107b2fc438538b598f13a2eebc9962f45ac53942196688b317e035ad66998e558a98c70428fa1da5095618e2acb307d0bd564be855ada33a70af267861cc717a0cb33c5e8c711e18e32ca117eb585d44e85b4892b45497e2ea5e9da6da92b78b5810a65aee17273ab21ce5bc34a152cc8bbade2de5e85f4deade664d317e0d22c4c72ad6b52533)))
(j 117
(e 0x2ba739952de12f2942cce758457c60d6f1612ccb702dd5f0970deb796629a2bea596f5e41b339c3f92661c97ace5c831e5e5535bcab8cb0b32e65b97e2ba0c094ea99372f450cb70a72fcdd15330423cae8ac8196cc8b911e5256f2f66055f04988f302afaba5b8ae8ac82e4a7574c0abe08f60424ca90b95742fa21c8f18b27450cc597253aae738ab88f0a70a75d464d7939c5e42f4935742ba2f579604b782d49b0b129c5bcbf1662ba5bcc08b32f48754cd30ac97a166a585eaae2e42e4ac8b9ade0bf5bd490b79822925f8c097aa98608b3172a582e49b146ab9da04f45996724c24ccb9831f58104c9661f57307691eab9721264dc4d8c09592ccbc85993a07f26c5caa65e8b99572fd5d0b70ae97554c9b97a2925f83a66ad7539cb9504db)
(j 112
(j 174
(q 0xa0862c73ac2444ceb9234229acb8a68992a6e483e952c08ce865d9d6044e8c09611f458488833ca91122fd9d62c2d45cadacc8a99730d0b3a17233a32c739732754d5dcb68ce852ca9b3a2a62a47d7d4d0b02bc84e8990ccaee1a63325bccb274275530a139d9d0738b6ae6605c52e42849b8b953559)
(e 0x326b68d2afa18b6942ee63b2633accab20beaf2bb8d2ab2a69670c716d2f21cebb95963431655b0e16d34c2acc7665530b6b3218b6940ad54d9363559149047a92b69522da1b63445cafa172c58c68c6ada6742b4478b96d55326ec08c0ac2ab8518a986da92c0836cb0b02558c09a629215ac0850b1aac8ac854d59674c697d181584674565816541c42826d8d321d6d71c1da5b5490558db3b4ceab2cf8bc82dd1f504605590db55d8b0d89110ccaf2ceaa65f433aacb025b4af847c65af2196b6a8211f505610ed0ed56465aae2fa09d2f2ce86d8a33b42b5cd0bf196be865d795b599525775bc5e419e36c39cab16f32d79292bb81b5795b4316b686e58d5e433cbc8d11532ee63b3aac8498558bc8bb96d2acad33c57cbe96d2920ed6755931c2ac635412f20fab6996cc8638ed0c72ac28c31c31d772ac5dcaf1cebc8688a11a32f2284ab0bc956568558ed26ccf0569da1da639b60fa5e4cb6054b))
(e 0x16e13314b2845fb3214233a6655d33c6083e9a2558a08a4999302bb86896b183264b3a4624c132b58264558c14cd772dc504cf31c344574a099e173574b74dc55d610af953136498d11560ed31cb7055aea6340ba55aba12e56855b027384997e2ba29a52cb7af22ba5bd6713d15d27acc96f03e90a5594216e0ab5dc7f15e5999618f0ad2daba8b5855a66bd90a31ac998116b55c2eee48a9956ae85dccb2ae2f56f34c32c2dea08b99daba85bd6b14d3b581073a8213676a9613614676aae2a630604d535e527ac083eae6322ababa6d85d4ad0998b339cab85692676811e569435ac1ce56a661421b62cc499ce768568cb302bcb1a1da39d3d304b9)))))
(j 174
(j 84
(j 117
(e 0x19713b5f4b3830d375dc59d830bb8c4b2e9b859d8918926ebb973274274725895f4275831912ee5056f16f54dbd05faa62a6738e119645854c3d44dd9d535792820a1a22535c96442fa4dca9916c08535790c3604c91772e234215326e9da9a2a6ceaf233a2fa54d4d605a90c90af2e45e5530db5bc36c3253b2a69b82bcb926e5bcc195319527654c889924eb12c38a98a99376043d4ab8cb302bb8ab97b2ee60c2f25faa69d8648b31372a65e8ab8bd314db3dc5dcc68b99772745b4931891772ae479535f459c54caf94e5c8c48444c923d6f143064b0239d535e4d3065cc19773d49d85c8b7aa6b6854d6d605890628d30b538464aa62ee2f2a9a6e3124eb3a15315ece97319d55c4dc57869aa6c084a8ed18a374f516f32c9902548f32419726cca9924e8b505c92a1b422c7d095274e144599)
(j 122
(e 0x187075624c3022255986368ce853a223247d14d1a933a18e27ca30a34444c98618655b0e13e458332889a930c9d0ab14d54cf70a194d30caf14308b15e1467ba9a274b70cc9791f44e96732ce10cb028d5327c306a696e639ba15f30c5ac1955bd230c359d8916b66cafa86332624444c4b16bb861891b12ab8558c09771772d655afa2e54d0674c3b92c08ec85bcab4444459d66424cc38872de2de618b79562da6058d1332debbb1211f1774f581036b1218aa6b1ad48d48d4b122eece8ecb1630e2ad815e55334c3445e8c497d19d4449d1790cb32a196bfb123328893d10a18aa695613a2fa2bc4e89e9a6c49991a9214a69721c23221a6cca220cebc82ee8fb924f4c69336242cc8554ce7)
(e 0x18918a1a12ac2eec4b9217f6ecdeaa65e41759917913a32c5f45e4c497214ea98ceb3262861d893453b02e9a20ba628c3aa63165c8578d330ec484e82ad6d33a2eb32899ce17954c5e4e70a9b12153276ce9816644dc4ecab18e5358713a6184599929a5c8172c08c0a7615324c9db3215361d7336c61c6759939c6742e5892e66789d44ced1811a926e9d84ed3718e2758909d26e579ba2ee62ca1802bb164a8da13339ac5864b2e22c7d13a888658b50abaee2e8e70cb9836f511675990445cd665a104e81864e831c678e762c6d255992da88b2202e9ce0ba50b3233a65a82362534324445995b460c2ee639536649bb3ac0842854c9b87399762c896745dc675a113765ca6ae24ec156bf85dd7f5349b8bb8665734eca594629631c15ebba6e67832ec3a9a5c8c6aa6c0b520350b95b4851a16c41f4d089ba7654c4eb3a0e71770a361d7305398632c61cb94ec3dc2e49b95361d811f54d5e4e1)))
(j 72
(j 172
(q 0x156ce9ce698c58e72bc4dc2bc429ceba81124dcaf344274e71751ce316c48a98e72dece9a60b334c4a97509d674eb2f413a5c9750b933c09d47cba97263863863aea689da17a0e7274c304f8999ce186ba93a09d6742ee61aea9b94d2ec534c70c31ce579ba27623cc082144c9a61ba5780b7a6e3e8dd31ca16642642bc4c98e34c9d6745cc27537534e1)
(e 0x30c50b3a708dd06d8dd4dc384c72a626e374af13a1533d454d8134c684384af23eb081c26d8ce8e13027598a3d431c6985391123e2bcc317e6e83acc53b45ab324c86d8a09a634230e8fac20d09a67a8ed1973ad4d2ea0738eb6856107393b5846291f1422c2685813b434c991ea445990cf1a10c19d639cd098a27655c7391f3b56106d89953455ca6b420ed145610b6b42ba869a22c0b925c86193b05e9a67a84eccc98a34c578b517a7588f9571ce2f417a3b46293d605130579ce3453b06399e39c1135bd7f332699ea17a24c34e628bd32e738698ed0ed66465c3f8ed5d418accb0e6d9d65c82bcdd1da1a65e8d11a44ec17a8993b39c0ba4e8558bb1a6688cf3d4758ed0e70bf89d34c678bd3d41b63f9d63b4b90739a25a827c4597634c5f8af0eb2f4dd22589))
(j 90
(j 117
(q 0x5bc314cb19905788113a254c5059926619ce1ce699720b698615e5f8da3225c4c09612e4d483e8850478a997e36932bc9c222450c286888cb30c4989f0b72ae27d7702e449b2e332c196f5d469827d111264eabe2223dc302bc81b57961c93088986c185e9115bd5308f18760c2e4bb1891993125cb2e2ee19d2224eb323dc222beb0e11ea98c3972bc85788f1872e5814ecc9)
(e 0xaf2ac17a618619922e56d0b68899a2c4860444d6d54c3153b5e417552c2ea62aa62ea5854144c664664c3b129d9727383c889192302224ba87905d4bc9ce5c84c8739812e49331513276768c1869434c8713a26839a618d3664c09611f5113521816f48502ace750c665810850c38fa62c30d77445530c087d2ee888c091139cb90698fa1465c8b098ab9854c698a2ce85184d8a130c5c8c517e9daf22762bc604d497921412406292626c7d125812f2ce82bcccb063329d98104d9262bc30d3b5e56109f04798654cab03991e4e8254c324c32e5dc9d26c30ca308f34c34c36af2889920a198609530c8f15712631c9b0950cc92a619422ae698cc84ab022a6bc97e18626cbc8bf5b46d264e1))
(j 204
(e 0x3d4045986699ea1d63e9320a098a5b8c30ef0889861864c9ea6986286292a1a63158739c3429d8b08c4a7655ceb36cb9027d3b09d91e34cc33bc24c5853b1962c2ab83e98916f564a98acb06ce861c3f9726742e4951361772765c9bd32a25418624cb997613e5cb3e32e4d8fa889d6648284db095324ed0b58e71865789919d1a95845cc618cb932ac860d9507d5dc4ca2275888869932132619ea0cb15e1322ec790bb2859d19d5d4b0a266e813434c2acc33d43e8c52645ac32c992fe132c180e72dc8934c638cb0c316e15e638cb1241a6478a71430c71f4dd1964cab2ce8d899d5e4276c199d1575bc2ee9daf20f21442eeab91e50c2f29d8e72ae3e972b0870595069abe192a984ccc95ac1a67a87d2e454d8362c324618b915e9d82bdf708f2e577444e1)
(j 172
(e 0x31614d30cc93ac738f50ce9ba76838989089674ba97a3125d4b914d192708638c31b62a64ec7a8dd12a758e70c71ba76823c990ce9766e847cdd31c374cb0c308f1967589b3243ac624db1ce5d4b972429a11231c26cc9196ceb92644e11241366744a8891726d8e48428991725e9a60579a6778e482fcf7674eb1da648bc84d85acb734c63844986ce830c64b3ac89c2308a685dc95382d08c59ba634ba85ccdb17539c3d41567095e638c197f0f515e7085d8e13b4c30e12de6585dcc59c21c2a996f34d9d14d06a4ef30c2dc638cb18634ce10cba6e374af67430d75324386a68a6b4229ac69752e479)
(j 196
(q 0xc18fa6a4891576545e8698cb1ba1961866e9327a87598a2ae22255cdb0b794365583157222a999219634c54cbb836d3711167c2f2bb98b125c90bbb0e34c613acb905d992132324dd0578bf3242246a45f9926183063e9925d8cb1ea1665e865cc90c2628649727582f4a99121762bcb939d3b)
(e 0x2e4f51773ac264e16a462c1ea5eb52062ca19727599239c7683acb92f46e8192a185cb16888c5b3a70b92c885dc5dc5dcb7972e49833844ec3e9ba0af3842ee708d0a76d498a1d63063229d9772e4ca85dd8331670830e75a7ad4992b086299d17354c54ce706994b67ca99ea192384384768c55cc8f830cd33d42f43d46b4e14448faa630e57ca58204d354ce762c19d26439cb9972196444a99927582bc6289b14254d9d0c3a9a658314c3a9a674315535cc1723e99d444e10674d354c6c4e13d57704787d0c932c61cb90b914d33a6498a7582ec57961314e704c97a17226e759920fa61c69ceb314324a99ee6d83145c8c2172314c90309b6192558bb96e7b85dcc909f1466299d06113e618b92bce14ed79)))))))
(j 186
(j 90
(e 0x2e4c08448bc9f212e598bd54c1922f473aa6778ab8448ef584bb0bb18929255d8119276877ade2da2f430cb90c303a85d24c3e82e9022741025c85e47317952d531e4e731427452c30d572e45f4b6ac2658c085f55757c55d6f2ce1862be4bd43584604b78bbadaa48d195f16f2bebca9619309f1663b58124c2ce57c9331eb684b80ef13c7d08f1b49313e12e3b82e4ad2da42b02d5827c3bc936058305990e30d6f1812f553324eb16117917a0c33924b82843c979172d5b027396f54c32e5e56b16f54d490c90b92f2302af8b38cbb12be8c597f19eb68bf96731a14e688bbb561662accf54ce752c19e17939cb952cb08302bc9ce624284314bc8b339cb954c20455a9219e52427c678c354cc93b513)
(e 0x19b0ed58425c439722de6643bc7697215a5bcf90ef1da648644ad2de2f57954c5bc37473ac2a18196619b618f2fea99ce1b64d85695e0c696d2a6739722a62a677986375330ad2da2962b5cd05caae1565e45c976604172176de8a17356f0bb5ecc30e718130d330ad0bb30c9b3b413a05699e36c6e9769b98631c6756f1792dea986048f9432b46045db0a10a64d6d2e56b5640b791e274c917209d55c5c976564c31590e752c08b39c24cc32b429cbd14b275535e456424454d5927436ca98e70c8af227cab9596048f0c095724c52c629ce5c9da7585649d05ca665588b0a715633ced04cd592f22e4e718e688dd0ed3ac34e3489f0971766194b1d69b9610c31d61ba050972c08b9ab26d8c90ab0a12e4cf3b42845e45e55921429c9704faf2a583e4c3b026242e4b6af252c59c976ace754d13))
(j 96
(j 198
(j 165
(q 0x2a67a8b90156449ea15322cb933c33c33cb9564564c73b41a232c529720665335b4ac9562ce5dd530871a259893099aee659ea2a631259c4cd592e2302bc95627432e1fcab0ab294598932e51339c2a63b45a9ce758688ed09d09d5e43b4b93acdb)
(e 0x18f19b674b58d10bd5e431634d430e759c6396f0ce9a6bba660c319e4f56f6041566985c98b39cb78c75ec2f22e461aee2f27583acd8b122ee1ea619131d6bcada18631e778438c30c3344679ea3226bcbb9da1b68985e9d6ac82f45c9a610e6d8c8aee1b6758284ef04a9a67a8ed1d661b021a61a6c08c58e70e75dd790ef0498ab34c34cc89867a825cc32ce5dce75b40c791f30c5eade09909b2acf5214d30ab05eade61847c9710a604b9345594cd530a1ae25b45b433c33d533d454ceb5e4acabe30e0b3986c4b021860ad3e55307686191e1867a8769d6a9b122be5dc3e4e4aa610e3d459cb7b1ec48dcb165c8619871da176b585ace4952a985c8ed5bd995b423c5dcf52dab8836d5326e17219d34c6d8b7986a99370679861761764e96f1ee33cd362d6b0eb0a30931812e55336c234116c59532de328b5a6e2de4789d30ced56557))
(j 165
(q 0x36ca13b4ce86582cce734439cdd12f15939c62c33a55aee19e4daa60ab0e721c458738cf1d5bd2e4ed3d42a6b68d29da172acaf20b904513e5599e32c2ac65cbe855b32b69592f21772ad5304b89f10e7693d1965c9ce89823cb517214e2f24f8b93b4eb)
(e 0x2ee31c5ac39d6d15959cbb85982f48711e19134e47ace1362a4439561796457734c26c61cbc92663827ca930cf5039cf515a3bd6d0d34f476972a98de834cab19e3743e41bf5b4d319e7a8ed19d0ed6f559159374c31595dc3d42b2619da5f45697208737423c678ac9b61b6bc9da89aa61862f289abe08516abc9592be2a65c9d65840439a6a98cf3d436ceb06daa65c9670eb076ab22ccf517a2b2374a12ce32cc32c29eade1ea37a27aac9861891f2de9995b459c629d637a1a230c5a81d58916a768855b431261d8b06d98650a7a23e569720c35bc2e53d5842766d8ac9ba06b30ceb4dc153564bd0b58da21430cb55b41f21865a8c90c92156d2b412336cb9061adea99da0db0499b6a99da0d19922d4eb0ac9b62d4ed30c0933247a9866982d4c339d3d23d57)))
(e 0x2fea986255339d6d069b1e67430c5b4ab0ab0ad0e6cc97d0711925e4c75245cad60d32b45e56d59ce102ac2845698610a698c38ed186b09c216e57c618cb1a675a920870c934c674bc9862f4eb0c33b447c1568fa9215a50815656a922924285194215a17e31ca113247c42af2ce8438285d15e5b104cb5a67511385535bc1924ecef034c8f13d2e4c339c0b0b0e618d31972b57d0ccac27682a62e4c319e34d1f5b41a6918de8ceb32292be96d30c2da3b4b933d6f06986991e1325cada5f58d3846242a664a7a0cb30d6f0bf14930c21cd315f1bf54c54d6f3248f06498654d370b88ed5b434d3d064a7a59c62b0e5c9d6ab813616d5e49331c59c24d992ace10c715a3bcaf1531267b8384cf17276844cab1131992ad53172738738c91963dc4dcaf3ad4b))))))))
(vacT 154)))
(vacT 135))))))
(vacT 131))
(vacT 130)))⟩

theorem cube0 : ClosedP 4 [(129, true), (130, false), (131, true), (162, false), (142, true), (180, false), (144, false), (174, true), (160, false), (159, false), (157, true)] (rootF 4) := cubeAll.1
theorem cube1 : ClosedP 4 [(129, false), (130, true), (131, true), (141, false), (144, false), (156, true)] (rootF 4) := cubeAll.2.1
theorem cube2 : ClosedP 4 [(129, false), (130, true), (131, true), (141, false), (144, false), (156, false), (138, true)] (rootF 4) := cubeAll.2.2.1
theorem cube3 : ClosedP 4 [(129, false), (130, true), (131, true), (141, false), (144, false), (156, false), (138, false), (135, true), (152, true), (162, false)] (rootF 4) := cubeAll.2.2.2.1
theorem cube4 : ClosedP 4 [(129, false), (130, true), (131, true), (141, false), (144, false), (156, false), (138, false), (135, true), (152, false), (154, true)] (rootF 4) := cubeAll.2.2.2.2

end OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4

open OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1.H4 := by
  intro c hl hr h0 hc hne hav
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  · exact useF (by decide) cube0 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useF (by decide) cube1 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useF (by decide) cube2 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useF (by decide) cube3 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useF (by decide) cube4 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)

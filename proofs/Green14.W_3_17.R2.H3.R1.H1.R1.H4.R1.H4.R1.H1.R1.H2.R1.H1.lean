import OMAReductions.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_17.R2.H3.R1.H1.R1.H4.R1.H4.R1.H1.R1.H2.R1.H1`.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 279 cells and 17 blue terms.
-/

namespace OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1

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
    ClosedP 4 [(129, true), (130, false), (131, true), (162, false), (142, true), (180, false), (144, false), (174, true), (160, false), (159, false), (157, false)] (rootF 4) ∧
    ClosedP 4 [(129, true), (130, false), (131, true), (162, false), (142, true), (180, false), (144, false), (174, false)] (rootF 4) ∧
    ClosedP 4 [(129, false), (130, false), (131, true), (135, false), (126, false), (144, false)] (rootF 4) :=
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
(vacF 157)
(up (br 163
(br 140
(br 90
(br 113
(k 7 13 0xcf95f12e27c22ccf82dd5f0ab2ee679820b591e5e59f34c4b82ad9b2d6578d795f58d1317b057b36ad8ccad60f22bc66d132ad670bcb2656c38655ace0cf0cf3051366cc19460bc91e37c6649f0bd2bc8509f15b33c559fa0bd1944a955624b099a12634c1aeaf8d791e2bcbd1c21611ecc913e2be5b8c199b0df64c5fda50bd2bc66c578b39555ad9f0af0bd26d7b2acf7)
(k 8 13 0x5e4a997f3266598308f15e17a4c88718657c30c68d5f27d6b0c32be27c9b0c919e3865ecc32c606486f274559461c30cb136cd94661b060cf2cc5c84f85c9862be59ad619226425c4c9f233ccb0d49f227c9b0aa967324ab3dc26c3127c83d99e2357b04f9f2b58568c09126486495658ccd37c292605b51af5b43dd952f20428f2d49951832d6cc85ec851836f5790ad0ab1830e24d8c1ab6e7b02e28da8e2af236a38abcb02336ad838b4a37aca8cc8f71131ee42aaad88cc82445d0c2122604a1102e28b6baa06ad281a8ad9773aa7941a62e93656b7a1b589036b0622c22660d9b26c38ac086d5ac3155b584e1))
(br 170
(br 102
(k 7 11 0x38c6f8db17f2f628ce16c45ac1925add95fc5fc63d532d6d8b3219f6c456c5fd8f306de8e2b4abc90a32a1c35fcab8abad6cc8324e32fa36c5ecdf6c4c10bd1832ee518d7aae0c169471dad5ec2f6e183057b28d950608d3156bb8bbb9266435c6da3ecf81eeab8a31d436c950da18248b62c4836c55b262a6cd85186d9826ac386cdaf233613ed5b12122cab0611632a1c2cfb861ab5f5b15ad61)
(k 8 14 0x738c50af38c59cdf19936c356315131b669834cc49b13324a8cc8af314e10a3057b12b38db344043b3e44851996718ad9ce1366d8cf9ee1b6244c507b8e72f557067ce32244d8db13e1b67b92a1c63dc12ab39ce6c447c26c9510a6daf6608624b39a23326c4cf865983362428ccb12312b38de8b3b56312c1ac270864c67dab19f66d1314618928d7b1ab09b28cab855b3ec19ce31266419b314648e728c60b066f81466f9922ae6c4649ae3361ab5dc5199b6c42cd5733e0c36c430d895ece10ab89b35c5586199634cc13dc9d))
(br 98
(k 8 14 0x3362ac26cd309f25cfd0b786996323c4f9fa428bd8bf9613f4c105c99a55c3044e9461827e9ae0b3af63c84e891334648608cd2ce678538ad12e27cdb09d0af0648de4eaf61b64b9466f80e6899591b608b67c48959274608adaaede82f25fc9d44cac8c19b64f85657f07906b24458cdb5e41425789d0b324460acebd9ce1460deaceb09991e428caf0af2542acbc866d4d44c44d5b01a5b112289b0a312534950ea8deb384a9675849d05388b27429d8319637c32c559463326d90a0b58cb136bfb5e13a30c5188b2f22bd9b1832f2af8618578de5e55b15f1461bd671830af302bc9672ac66d61334e1)
(k 8 15 0x5e4c4869ac228cd887387b9ae37c0f76c5610a30f75ecd8b12708ac9133626893a13a30617a384911eed883844e956186ad8db67c0e734430ce127439d6319b2bc7b8cd91f34d7b2542f622634ce11b10a367c6c57b3249d0649ce1de1a67192211e244b39c236cbd214564b384a8bdace12a58d591b65e8cc8d3324fd09f2f61b6518688cb1c64886f8f71ce4e8244e31be36c851fa19b2f635e4b867abe7185ece334c1b6bd9ce1467b92a60b0a14d0ef1ee36c7f0e312470c2ccb3b36518438b39deb08678ad8c1af6738699b6608778d31b63862ccb38c7b5e7088f967344284b90b39ce1ce6d98248811e6d8b09ce60866cbdace6786d9a618636c36ca11c6669fa4a85c82dc950b91426d8bf828ce1254ab3340a136c6f86bd67384cd0e132c6c4b92b436c15a7e9613345181be8f99ad899212239c2b427c9536cc121595))))
(br 170
(br 90
(br 123
(k 8 14 0x62479dab1a53cec182aeb59670d76ad8918960daf0698b732d8f0c35ec5b4284d515f2da718718cd15ebd8718cf9567086685090e6990a11b2be34c234af996c18ccb262fe3124686b97934c1d56bd6d57c1661bcab14270b3632a15ec499f0cdb7ad8af633e2bc284d50af38c334d30ab15e284e1215cf093156312156658d0b36b68cdaf61565b8b58599561be659a6bb85586bcd30d79a6d5b122dd6105b57f2be1c25b469adecd86185599b35469b562be8d8cc8e0b560e25fd891560de704c4b5e312d28d58c4baab68304df34c6255f60c37a618624af96e6a8cb1bb2fe7186a8708c12ac619be1be63cd35ec9b)
(br 102
(k 8 14 0x67cd3177234578c79be3ac2bc5e4d319b22c16b6657f2f660cbc9a1714e12142f65e4d30c79a637855c6fa3663d7706f2ee578ad99522c12444869b364db1217b0df6249b0892dc38c488a134c27c66466c6f26c1d4b30bc9162bc6994210a2843a97a709aa35663c6ac459c231422cc79a61aa1a6438c1b1e55d975843ac37c89076b121127596e1361361fd7903c936d8af63321fc6649b3126c55f01bce317a679a60d11d46c4718559663c8332e7b8a744c49a12546c56116b1566840c2579c64284a8750558df12acd90a4d8d0833c6f1e4a138575)
(br 137
(k 8 15 0x31e34c5dd9f56c3ce4d8d8ab6d58628ba9362ea6986284daea55b361a656c34cc48c526d9339c2d6326bc8bf99f56cc796e18215e6a9361af2bc2bd8f19b2b65ad9f34ce30d518634a6785dd8932c3545fccb26c182718c198f2fe658ad99eb68cc8c131446c15621ccb1ce362618b699ecd96b326af9da15e2dc2dc5d55f35c57ccb0b79365dcc53ac66473da117f6f40ab19373da11363c9990caafe459aa624312cd8c495619ead96b34c22c664d30d35e4851991890bbb3656dcf6844283c8856f5b1056dcf136d08c79a578473c4d96d0d3215990678bd6658918f07d17ad09bd10ad8aea02adab71da13126d4de9b1584e1)
(k 8 16 0x10a264c5079332708b68c5304b08658d71c6332708628e137d89075b360f22bce11c619266c5847937c5fc8f8df25c9b1890af3124d8cc9c2738af85789b38c624629ae34c7686998939c2eec486990a0f2b09c24a8608b71b15ec39c2159f57c2b6739a6042b36ee9d53c238ee29b52c27442b654dcf684332d0b127085e837cc91ec738c316d0e71aecd9931fc26d890ed15b38c758ab09b2b67396e0619366259b0b73ac33ebc8deb62bd8b6871b4a55867cb6b423c2bc85e9576c55b384a309b16b0c12da4d9be0cb19e768df57c3e46796e1be3245b85b99357ceb0d11ae698429893322b6d08d0aee079684a98c1b3256c9b2c26c4e121d750469c15f433ee79ad32632635acf8e199f7257762411a37a5ba9218a2dcc1189385950e116b5b45adc31976f4cfb3232e65470cd5ada67c1c65b9890e73142acc99c2bbb4231265c65d6b58567))))
(br 105
(k 8 12 0x14e1b63dc32cbd12aab88f8c32ee1b64d8619eebd86d8f719f189284688c917b3046d0870c915338436d7b5d436c65857af656d9f0bd3dc67c7b8ad993385131fc28439cb309511a1167b97a1be3dcc155c9d0ab12a29c508182cab620daba8c799b3062ea38ed8b5a67d79312bd8bb8c48d8b2eb58d8b2632ea98d897919f65d7b17915ead8fe0e1192ca8c31892f417b30ca133c36c678c19c253aae66856d772d62b6bc83859b2d6336c799315b1c267870870b1ed5a2617967d7b0cb8cab4ade8c49795ec2f4cb0df06f2ac5e8ca9ab2bce160c32eb097b23e26c384bd36c91)
(br 115
(k 7 12 0xba9c21c24a8b38ba8bd175324624ba9a251af63c2664584ba8bd0e134464946c185184c8b72c26b820599362264c5070b6255cd544c2846485e88f1be4d96136c44c56cb70214db6f4c50b728c5dc28c62b1236cd8af6608cf9670354e144d9b15b36c56cd89896ac17f694bc95f31289862aee33e5dd6764c18a3049f0af0adb124e8d538583095051b766ad891b61b6bc9b15ec91)
(br 100
(k 7 14 0x69432ed099521474455c795e43bc6957532e2eaafb321de2dcbd9aa0eb3bd610ef1ab1c76646659f19955c5b46959928c67c758a9b1e55d795d45b462957354664990cbb92b082ea3caf2bd93a34a384384db3260eb1b6bd9462eabe87797b12a7b8758951ee5b84685989b2144a99ad88cc8b5b62071936d08b3b32b684682f48d14ed882f5751b64daf60852be758951c6362bd8f72dcc1)
(k 8 13 0xbd8ef1860a33b4cb1be09b23e5e9b60508f732c7f04a96e136618db5ec2ccdf0284f75ecb39de6a83acb39de36cc50490bd6c4664538bd1fc5d41425e92a44ceb0705995b41be4294e362214bd2c2cf83146f1b11964284a97a584a33840d53dc1c6d897a16f26cdb5ec2be2dc8706f9366d9d61c6518758db314c115f16e3142345399f3840853847f2f40e15d46a9a56c42f4bfb121c72f5795ec10a10ad29c207f5d4a10b718a609d60c11423acc505eaa60a173c215a560ce1046c57b86c4842b6234aba8c15eca333426c4a8708c195e67cbd9aa0953bc22ceb2f45ec12a7097a6887197b3045ec1867597a11e12a6a8850c32f4e10bd22ccd0ef0d544c2bc1864ea267097b19917b1c2c4ace1960c13ac6f9362dc274459c2668de071a266087197a10a708708790e31c2899aa1c23549506257f2de4d8e10bfad65bcb71895ecdb2246242f67196e5b4306689de0ef254e128c91)))))
(br 175
(br 90
(k 8 16 0x19960c04e97f26c6884e8bd06f344ab66c66d1b1632ea75a26226d197b0cd8b19d646c2757505597a68a2623e6686a9eec1af2306306d18b1af22f2664c09896bc1cf6bc8f9cb58c2148fad609b23ec0b06ba835eba9c166c3026959b3961cd3827959b70d7f0d7b36c496319b68c214d1ad689ada16f302b1860438475b5ee28cd9973461636bd936d4d2b0610a1b5335a367c5fc2fec99360b6986599631cb5e5a30708b30619aa34c9b1963886ab52d78274b6b465fc68c5ad6d32c4d9ae7b835ec48c0b62cd8cdb3e65c382d89af58c189695af5ac215931af1a53863ad832c61af64cc4b364d8c98d8b361995f464d895ada344d490dab3211f64cd597b1a967d750bd9a36a58919f5e45fcbc88990a2eab598916b68c625835b46acbd96b60567)
(k 7 13 0x508d115a30467b0a1666bc24473c67b0219ec29426a83f5832361aa0912e5a51132859b07b8cd6957b18abc8c283f4b90fd3043f4bd6944688998ab691f0ac8f71b5304d517f10a3ac60c9519f2f67bb0a0d35ec3ad8347c1ee609855b437ccf8cf9820d530a61af6b381b55e4bfa921565ed67354cd02cd63306b68b68eb2157532425426c304eb44c2ad6735619f59cc29755ece7))
(k 8 14 0x3042b47b8709427046d4d70f76bcb50db1890b32b47e9c21826492a0cfa925a8cd18a3f5790cd09d36d1f0f90ba95e7088997533c6d91f06299a5d4ef56c1c233e55c77aea0cb1b6cf8ef6149d1570599c2ba99a0b731e304951727e81ae23db10f212ac08adaae708e306b90e6f8d59893dcb519f3061fa55cdb315610cf8eb14659c9d09904eaae2bc6dab6584b398a16e27575055ce1584e0870b123126092a2b67045d4314c159d7b1612b65e458c352ba8c15ed6715b17b59cc53f456ccb8665495fc3f5791932f2694525891bf1a963cbcab62f26c4cc8c15fd130eb2b6b08cd95b2feba87147155b624352bdaea585672d4e7))))
(br 164
(br 143
(k 8 14 0x16a1e6ad817e1c164cd30cb1a6c48c4af6b19675dc1b6ab83ad636245f4648649b6bdb062ee60c0916ad7730e67cc1b1216a69ab618232e32e5a9a52dc0cd1825b97ec486a88d16ebdad6aa81d664b061925a87b8e2b3261c19ac49b536209d16a618cf992ccaaa16ad2ad62d60eb60cac8c3865ceb2fd6b30c2b2689e62dd630cd0db18734a609e619230e2fc5ac6499a618608c199a6d9d60f360cd356d1916b05f9960439966486597ec182b26599219231c324cd30c5544697eb58334c95ec5ac2ac30ccd1962fd832d4ed06b9823060d531d6b2f6648bd86a4b18e2b026aad61962d627cd7324b50d717f2dccd0b7186699ee1553345f8554ab3b460c1c44e8c1afe4a8aa965334c90be992334b53ad5f)
(br 141
(k 8 11 0x19e5a95b1832d622e5ac34cdb55d730db071ab68b99b15710a0d33546698e3245aad6aa8305550f70cf2fcd505b8ef2fca10708c15f45f5831135ac384b70598719426aab269859c5acf73545f460dc717d136619630c318eb59be1c61633265ace344cb396e31244c44dc53063522dd671c534a7956b056b520716a456b32be9c25a8c28aa8b53342843bd552b2c1838d8317b564951831aa5f830c2558163430cb51993060d5635af58c384c73dc1be354b2b52605673255f)
(br 139
(k 8 12 0xbf97d1c2362c48638669c619a6da321462ce5a8fd39c3f4c907e9ce5f82745fcc136c37a73ade3361822d4caafa555670d70c11c3362aaafe16e3f5672fdc50e10e16242ce678cd0c1189284569b68c8bf0bf18759c26cdb39c911191cf2fe6085fd5558c3f4e7b0e0ed192df95ec18be8c90e72be2d62bec19be0c72742b5993843268998334c5acaf8afae62d6cd8698b39be57d836d434cc496d0e15cd952d40d35f464834ce15ac39cbf0fd3126696ad287e86d98339c5cc33ca134c32c7696b57cd519b1b61775cdbb0ed06f8d2afe4db3634a376cc9a10e167ccb0e136d831893426543425a9c2ad8668c91aa1e6354649a62be34cc10b30cb66434ca73856b55557)
(k 7 12 0x5bccfaaa36c5f86d8df34c384bd9ce2f6354ad8bf06faf63acc15dc2fa6181826f9860cc96a4f9c28c816a6b93e32c2d4b318e30c464bf0c70bf30cd35556b0aa9da0d72d4e11c52aa73860849b8a2f67696b2aa618346b597b37c7c8e71c2d28bd8d3068dc12d56b3555f))))
(k 7 13 0x3842f66998a18a39c70b4a1a632a70992b9aae1a61b616d60cc965417b47cd3594362649cd6143cc6d85a99262879864b2e1a662864ada3f45a97e0334244c565c69b8a1325a877bb2cc85ac6d9991d6cb86b4ed1b6bd83b57f2d664cccada6085a8518c71d61ee60cb5215a1065cc12ac274778758d33047697e17f2ac5b9c222636cbd0bd982648cc98f2f632a7b8cbb425a865c62da131e32485335b155553)))))))
(vacT 174))))
(vacT 142)))
(vacT 131)))
(vacT 129)),
(pb 1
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
(vacF 174)
(up (br 126
(br 159
(br 160
(br 186
(k 7 14 0xb18a90cc9aab986d9730cb17a14234cdb58d310d999b36c1b6d9ad6b384a80c26a8e116a4aace2ced68b3ae22f25cc2b4b3aaecc84a952ca8648bd14759ca30d733a17a3aa192d6b3a33a5482a5a104b8bf6bcdcb1e152ca9930c9634d75b40ce8409ae5eb92b6b221620e31916fcbd05e96217adcb5ab6b1615235a16a3a25e9527942f5e15b4325995e553)
(br 182
(k 8 14 0x5f86ac6d9222c4d504897e3065896a3cac899515f0778ee2b6ca8a367c35a385ab32a0cb56ca336c294588588cb35464862d5f2d475432da90e769cbf32a2a4102648a97042b65e8b519251b0600d66d97a0ef2f4bf19d754916ace099509117a51b22d281a532cdb1ae5e82c56717e184292528f21672a65e9226a8548d532406bab654cc928c25cc3ace3166983565e92254c1e4c92fc35454c54c592e25f836dad324b13d418b2ce429920813d432d712c46a8a9655c9)
(k 8 13 0x1e50265673559d05e9c91b5625671915cd4d17365429236daf31612a0db3554932ab98a4ade5ad8d02fda531a5a83d5312f42926d9aa32a1b61525ea625881326a87a96a1465e85e9b6d283559d2c42dc5a8284bf1b12c4d56555b0d50bd1aa15258b3ab3ae20d52941aa52bca05f96a2c42f4db6d42445f8b13558d1533d40b52444c8c92c60cb1b642ace1673d4b16642142b5992a5950bd1b53326a8da96a1aae28ce99935a7a87a8ccae2332b39ad0752a5956f40b17059f0b16b45ac6acb59b657d9106db56c186d854ab6ca8cc8c88284db16e5ad63352352afb562c62a5952fc3247a8b50a92f4a369579)))
(br 140
(br 164
(k 7 13 0x2b2649b6528738ac84297e648284851826db0a047c53b12d283c99d5c4a53343ac59cc92da5a85a8669be1826d89518d30e5acb886f9670cd60c4a8c197e1426db56199334b68bf2d44b0b51be1e4438950c2ad6ac8ee05b8c16945f98d45ccc9b10cd37cb58b55fcd5)
(br 166
(k 8 12 0x5cc4a8a71de0508ca5485392a6d86d8116549b6066916489c6528952f42a436cbd2c4644c281cd6f179162b58b59bd59c694d8ac66d8204db1792a45e9ae2f25cc5bc5bd790a75ccdb3ac6542aebc97e2f26d95908b156b39ce6283caca854ada4283086c49916737c850b38db214a961407d6b4d88ca14ec2aea32272467d850b1b0a1b6b9b622a459cd89855e4c532430a3c8bc991179614ca93230a2545f8cd0db5d4c8a2e12a1b6c28d897a382116c29deb58598368892fc6c4b11ab0b136c3bd6b07962d8537cd5)
(k 8 15 0x5eb922ce61dd518d18d5ac634df2f26a8bc864d5b3164b8c69de0e1b7abc91767c59c5fd872d6e4b0a30638212217a62946bc8675c130ab585cade162314518c2972b8b4a0cd45c2e26a98537cb58c2af2ba82dc73815f37cb5b0ae48654df664c921454c5186f972192568b15d40a76647799238c2b629cdb32c22e649ae5285aca530435a2a637c51d67664684758d0aea5499238cb50bf8e745c36ca70d71c6bc8af9532ce5a97a1b65c41e4172778a389f057b3277962b587797e0792c4b59b64585f95b1b62e458a2e1625a80a3b0aac8f25c8c293a2d41e4b118d5c416b28eb396a5d45f8db664df3556d)))
(br 115
(br 175
(k 6 9 0x624b8871b0e9d84ed49064acab3985234564ba8bf56c1a5564baab616eb2816ab69a562cab1674ecb9061c64aceb28bc85996a21c3b40d6c496a24c59d5b0ed2acbf5b5ab)
(br 195
(k 8 14 0x1851b12ce2b6bcaca32214356cabb4a2aeccada2ce3222da5ea865cd4d0ab8abaeabc8d598b183564655575b4534a4ade306525650c8aca5e42fd6d2ea2ea2fc5c8d50b93155956c9b17330617eab834ec5ada5d426d6f306ac855ace13629222c5b9d6b2835d492ce9d8d28c88b55b46954930a2b2ba8518bf1ae34c19251936b2ab6d186d9751675241b616a64a92276b3aca14318562c539922da50cbd5346142ac4d983354b28c292aacb7213b36cba98b30650cb385a9670c95944aa922ce2dc64a9a2ea50c6486d8ab35422cb3b3629259d835658d)
(k 7 13 0xa717e5e45d4db55c2c660d8d5245d4b8ace2aeb683546299574c29ce153468cbaab60bab2a5a8ada2e1922d45b8ccb1ebcaca0b50b50db32ab7a8632a56d7305aab66657959416aad8df59c6546557305197545c5aab659d6d037cc91662f456cb5143315651950db45c2d48b0e329c6fada0c916eb2af2b18bf8b916d0c556d1716d2f430a6f85fd17314c90bd5e426460cdf3555918b2c61b632ab6ae635637d6753591)))
(br 175
(br 100
(k 8 12 0x1d61996fd6b0bd0b96b55b18d59c1dab38df6141c23ac56d872d450cdf5940eb6646faca3f2595855e42cad498d0bd2cec898b2e60a9634baaf230ec2a9a3323bc25cd71961da5b83e97916a5881eaccad637c2c5ab1674ec770df1755e432c5a9172c5530664b7356768a99be5f8d68ba8ed72416737dc91dac28b52e56d0d5b32356b68b38cd3623066faca16a1de9785b8df565a513b0ab166778a10eb35c564cb6342cc978d71be60d850d71be1be3d44682acdf595ab2fd49)
(k 8 14 0x6646b9673845b838d672f435d5b0bd0a535d790b90df0ed32c6b8d596eb386aa5e1aa3ac719621ae54c59854c8732cbd5b42ce5b86f85899635c1c6588d70c56ac5cb4a25e59cc8b1ab6ae20529a518d2dd79059b4ac182258d16ed69653340eb13e668d51562dce34bc2da718df09d9dac68b70b70b7634d759d490b716d16b2a656c54cb5ae6334b73ac2b65b9960b925cd50cd0b93544c9de1ab3545c94915659cdf06f8498b89aad58608b932c2d465aa6b68b697556c61419619a32cb56d46ab56a49da5f8b2845d1b5d4c58b29565ac171644b59aa2f5590b10cb05b97ec5aa6162b5830ac8ad645c2ac354629626f8b52e56d058adab985b8ab0a38b72d6669c2a486a8e105cb4abc8c88bd1624c8ba8b12d45ac1aeba96a19a2e4d89755e4b756cd3))
(k 8 16 0x29a162778588af06f29ce15ac2fc099644bf54c29ccd045aa6ba8a6b1e5b82ca634cd5242d56d45c2ac6682c4cb0953845aaeaa383148b0ad2dc12e54c8b16e5088b97e1c25386c448b2214e50965654db05b97e2a651c32c5b9a32d6d0aea60c978539b664c6fc2c54718356da915b06ba2ea9b220ab2ce132adad64bc2d4bcaa62c65acdb5943ac5e46bb0a0db1deb2b326b4594c18d1ad635ac2b4a306346b5ada3064bd8d5246c460ceb0c8b625d4c6ad60cfacad89755e435c6d86db2228e65a2e19505f28c669b63bca7534c9)))))
(br 141
(br 160
(k 8 17 0x294cf1c234c3542fa7092a2e63bd9560c29233e355793061aab89612e64f8ca91e0a5324b999e6d82e25cca536c2a65e4db2b66a8b50c9654bf05fb2a3b42c45f9aa35c2843544ab221a60be96a6191e2bc51ca99aec19c228e2faab86cd8d0d75b5530c91aaca9b6b782c4e10678950b51aac1962718648d534a34a294bf32a6dac619e19e6b55f0a90bf6bc778d791e5e412ea38cf0bf5bcd754c30c6d87099e988558e30b196a678c78bd1b533ab88558af9c654d993542ac0af2546b4b890e678bb2d42d4c73b43b46a8d73240af92a438a991e2bcd30a3b1e38c5197a3242dea99ae1ab57ca998e05a85aabe598af254518b11563245683e895156194a933ce106bb1e27c35d53064aae678a9ade17a142a9a9a58cdb50c33c2dc10e4a9b612a718a99ae1b65497a2e228e57ce32d46c41b41881885b8f24e92a0ca2545197a2be326c784a956548188c58f27545e8a92d4e10708db2f4c958575)
(k 8 14 0x16d30ce10b68c399e70a860ba90eb69da14330eb08bc9755b4e30664b899ea1aae18f38476aa62da9d838d670c316f2cc718c399e1c66a99aa483d4d52fc19e51ce11614ec30c67a9a16659cac8bf52417e292ac932778b39612865d4ed0d70a75645645197533c29cdb0518db45c36c6794ea685a8a75940a92de8b9ae33c45ca99aa16a334e109716529cdb1a5302b5a92b99922a615322eb79571b6a48c78324c799ebb9172a63166da8602d6669c25aaae2d630aac8ac8b15b4654ab98f5846b4adaeaa38ab8778538e316a678679c2bb85a85a92ac78584b52f2a38c588736c2c2594e145d435f450c285750605432f2ac9321872f2ba9650a3aeab696a0995e4b5a9a0d55642d4558b733433cbf5242eaad97b29262c23c33549384c357cd3))
(br 177
(br 160
(br 157
(k 6 12 0x1aa5781525c4b50df3d43d450992be8d50739923559559c2ce09b142be96d384af9862ce3acc908317157cd50b898d1b50953d57d2d4b699e58837ce70e71bed786f86fafa5b4cab0e0a117a47b1e33cdb)
(br 139
(k 7 12 0xd516a1923556718b0872ed750c79aa4a85e4c593659c2c4b317d324df17116a14232a54c6555b2fcd519e7a81becd8cf067a86c596d2f2ba822c5d58f66c2dd8b2c405996a67916b38b3ab670831c5d8e763c17463dab0c91aa2a5952fc1a6588c9152294584bf37c59c285731871ce322d29b156d6f0d314a2542f4bf33cdb)
(k 8 16 0x17d0c79c65a8c90dab1a33ed286499e1ea33dad57c2ec2c42ec3b45cc1e4d8ac26558f0ed2a48b2d46499e1a638d6b5d40a52fa3b45cce322d9b1921da324bb59c2ec21c3549517a33d7539c65c1a64784394229d9f07095a324cf1955bc1aa2f4648c20d33841bcc91aaca829c529922b429cd337c2b429cc933d8f16f5acdb0adafa0d31363ac65b1e0bd2d45086992ad686f85299233c6595232e16a2f5432e6ccaea15e32aad8c30cab3216aba996b38704c78c1af2d285085a9961966f8d50eb19637cc9050b5654cd30cc9c61526599eba8ba9b13325e437ca96546943c8a1b621c25485ab32be9620bd16211eb0867a86142b3aea2de37c34ccf5e45d56d0f50d3254529990cf2a57d0c92da3d416e7092a3559536d47)))
(br 115
(br 157
(k 6 10 0x2e218accafa2fe2ca618bf94e0c529c30e629366f9b60b6b2ab390e1be36caf8bf96756d9118709b19523c29d7f36d830769951953425aada346b2a5e306362cf8c6ace6443066158752495)
(k 8 15 0xad9830d52ca6d8c685ab6ab38c88539b15cc59c36c62ae68b8b9b2a167644176c88e12cec28c88c7b02b6b0e978a697d2c21aa2e44a8758cfab65ecc556467c578beab618f66c8b59c564b98678b91365ec695a35b43acb9af297823cb79860baa5e5bcc35f42f45f52f2debc8629be0ee539b62fa2c25ccb68b0afa6d8b6ace1b6ba85a86dae697b2aa385785bcb50da995584952ecad8698c89951da5e56f1172f210e355952bc2ed5f09b1726f84a95b0b096a3b4438ad2eccf5d42e463d651733544a86958f0af33cc50d518a6fab217d33c5986494e16d2d42842bd7d3142de62b0e2f461cd526c165634429920fa21c654b29752e45699e1322d4d50409924d8316c79652f62f84dae229a5096718f2e2be98a5d8176d585db2a628b796675a5e01dc911da5d85d9269796f17517d14225e3b98a1925bcbb1752f4a70a70a7136628325652b4df36d43))
(br 140
(k 8 12 0x610a76558f02b4d330e5cd955bcdb0c902956b694cd2a62dc2de306bfa2e54cdb524186668b098a14e63c1fd7f36d3b063cdb50c36cbfa9216aa995f38c5e45acbc95e33e5b95f0d30830c314e6991e1ab2dccaae60c323daf11763cdb51c2c466d852ce33259d6d1670c2a8e618d54ec196c2ab20c559c59d8553419b2c54715a19551ca936c5642fd6704d9aa668db52426c2c42bc2c4b322c19a589361aa4ca2e159354ba92610e3224d9592ce2ca9d8ac9265d4539920d307729cc503798a4d8629522b4db50cdf)
(br 175
(k 8 17 0x5e447d750df0b10df5640df59437d7563cacb361cb5d4daad6458bb50ca981c6588b5966a1a9a1662dd49018e7082957933d990f51c65e83545ca5e0beb329799e18e34c5d8679c658ada3221c6979755c5432a60a550cd6821d1f60d490cb179306b6833cb15d5472d4322a18334e10295a50ed0a5694c3334b5524ba9421d62daa393b16d3321bec8a8628ebc83353b1794bd6505d875966a1ab216e33450a920bb1d6a182f25badaa3aea648a4830a7688d5251f14954cbf)
(k 8 15 0x2bc538f630c75858996a3829d4722ea68ac8334cf51cdb16d0e1534534db4bc1da1da29c7b5ec758bb12f0a561c63d1732a14e679b6a1863c1b6c799e19ecd9770c79b62bd1750c36c5bd1717ea4845c63c8b12a12a5ecc35d430c326614f52eabcab216e19e539b6a386f96f0629772c43147aab22eeba8ca8acb0e4a8c39b6678708538598b91b66786db626f8c88db2eaca831ab0b3e5658763c5d46d8458db12a678ba866aca36ce145c5bd6b0b5b3e18a6d850cdf2f2ac8ea8708479b64a8d8b0ab0863c6c5ad5857551c584ac89519533c63dc10d2ab25d57104aac25b5471791950db50d6d665575f4d3)))))
(br 157
(k 7 11 0x36ab08b69be0ca9b65c4e761c3ac192589be2da30e36d6739d650b3ad6171734e70956546641b673adac3afa2b619219939e6796a33232430ce10df2d4b159c17a37a6a8b50c31aacaace0bb17a478df19e27cdb5c46345f417a7ab3e60c5c454b2adeac2a0868d650c15855f)
(br 161
(br 115
(k 7 10 0xbd9a32e2176c7834c6a92a5c59505a92a5f4b917b07690e12a2d4a92ec2e243afa678161254bb35d6705397a1a65f56512a3165ec2e49b354354b2982172254c55642ea594c906497d314a706b98a5484f9762de5e876995304db)
(k 8 15 0x35c5d86b8bb2eacfb3662c758cc8c10afab214a5957d182668a4875ab2c38758df2b2589671b617613e758db2be2beccaea64845c3142f66f89533c315175f5590df2f21be8b9733341bebe8be8df45c5f46549533d7518b2ee54c4991761c070ada5d4b2b3e5659b316af83840b166c8b936e387096567c1be5e58f62d7d36cd31750d51592c42c46499a59c136648d5172ba83148b33cdf464332694665955e46657d019f66cb522ccf176b3824ccf0bb15335c1ae21cb533c51c37d5326d9b1533ac54d8b5d41766a84f8d51765086385d92e588bc9710a15d4bd18d0a93422ceccaea65434a4f9872eabc87a8c794abe9921622845e82f4f518d25425575384d336d41))
(br 143
(k 6 10 0x334c30b53245ecd52e60e15cd4d0d319f3068c835519564baa8e0c31be16a6aa92c38664bdab21920cd2d4679a6a4afa3065ec3246a95918d2d4d2a925d55f)
(k 8 14 0x1be5d58b08b1760bd19eba87a97e65860d9536c33c54ca91aa5f45d4f532ac5ac23160a522ccf0df0c19be5f99631619e7397630662c2957d056b323324e8a912aca85d8cf5d4db59c17e738cf16738430ed28be9c11952a4b8b7a6dab61425e457c1a65a9c237ccd0605a57042fc694cd2cc5fd7905f9aa1ce4ab3a1be16a7684a9c21c27aafac18d2ab20b3176176cf8cb1866a8649ea0875f46359f18d30c5adb52da5aace19219eb985082949d3246097f2fc354e71a66da922e61a65f45046995f2fa58b3e0c319d34c34cda99a6954919515b34d4d0beb321a666af23aa654beac2c1864869ada58417a38233da50a56657915b5f4ca8bc97d585410cc98327c67ae66d81965ecc957c66caf97b34c34abd9ce0ce9826483ac6badacc868d9939c5ecd35cc3044a8c5332beab219e32a16a548bd54cbd8778cf34c5855f1615f45840955859d754306b09732f54116d32a5043257f1415e5995d547)))))))
(br 102
(br 186
(br 159
(k 8 17 0xb294d31a51ca98654b5a9a51c2b43c8c8879254ccaca54c7f1a5372ab863d650ad5acab95b15751ca996a2c654c6656507195a2624a96a3321525aad60a30fe71a2e3b4c909eb1a22e27a558c8b1a6987b8b587caf2156718e134c768fe1c637c769923463aa0b36a5a32e235e50d994f47547545d8e350c1c29eb1a336c0b220e11be3b53d65c6a57319b2d6b39790e10c938c76ab65a83f8bb05e8b56a46a4bf3329e84fb2e5ccbcaae0a396a2ac5b81525a97a5c4cead633276a7a2b6649d6af8b58db192294bc9b91170b71566884a885644bc82dc254db14a688c68a33e4617843225fc952cee487c8f218d14667c2dcbf8c93ac7f5951943ac36db56841b6bc8b72b4a90b70caaa658cdb0a69b66f87c8538fe2e27587caaeb583e56b2a633e1fd5f2b62d637d5745d3d0a1b5265cc58d119f67461cb88d15fc6b4b88d16d47f5795641c2d08a996e1be3858f1711712dd6b2d519)
(br 171
(br 163
(k 8 14 0xcb554b58aaaf6372b083626657b2b65ad5570c35c758aa9be33c8306656b31eaa8eb6bc3ac21c37cf90eb2f42f4d50b31d67086f8e102788f5ec9b30c152385b133d551555859b19917b0cb1d635d9919e3325ecdf1b119e6658f554306afac2be80fe768d70ed2a4664eb0c30c33ace1555730bd98f554b08bdabe1da2f62f6cd9971b163d5517b57c5ed9575457c8b96b2f405aa865e48d93660c6cc75af65ad55030ceb554bd96b5cd9932427ac78caac256cb58a98a999eb98a18ca8cb2d6b9b322e62fa61af622e46c63d9b2d65ed5f17b13637c5ec6f9861a14f56b05983494ed899e1866886784daf663d79554d3)
(k 8 16 0x29d530db22eaa833d553b43b55f0db19e57cdf08d99b1d6af86384f9e60df45d8f0bb336af81e466ca9142769991ae37c6d41ed9b384cf554b51530664c79be6d8cf0569be3cd1718f6557d0708db66ca98679e6c383851b176af86d86f8b519b1b6538a133c33cf3554d305ec8fa2e116679be23e56c29c508ad07b1164a99e57ce12a62a675a32a18778d28d0aaa6988b9793254d0c31022865e86f8ed6643aca90bd5ac3b4bf0709432d5170bd312508b587995f2d62862a479b1e664b50a92be0953845e9990ed2a46f96a8b82d5890bd152d0942aa8b58b5a2e0a92d4798cc9b63326f96b0db0c59662a4509c28b85098d33261afa3621e633631ec59c25ec1fcbd45c63d870a114e2f4db0db0e145c79ad6aa9a615a37c588c48df1432f6366c599e1c2c18c7abe3788b94a54c37c8b8cc84a870a2ebdafa61822e4f9f230d6b4653d))
(br 177
(br 140
(k 6 13 0x2dc2d46540eb29c63b1e6f99f1735bc322b7ad66d875aee19937ccf8324df0e32c45b8e11b669a2e0c76645b8eb57d43)
(k 8 15 0x1170a71da30c5a8eb51c38c384b50e345c152679da3ad4309886253109896ab9b62262cf898867af2bda8e54c51c51d9b19f1c68b8bd9b60d163cb79e616112ad886d94737c31e679471e65a867ccf19f644bb8d58cf63d170c796aca86356f33eb5afaa186345ab1e1915eccca8e9e9a611709b37c3ac718679be5a838c6fb5633e2d467b36322b59a6a197f14705b85297d16e9796ad18a19be05ba865aad6095152d7844b325c4ed061ad63b4a1076a5e5fa7a06d5992d5435e55f1310b51a15ac31e54ca90b52f42d5996c53d09e96a508a69922a66987696b2f209b17a638df19933d170b719e5ec5e4db0cf3846f94e0ea9dad89791995ac1ec63ce319f664b984d9be8b84d98f1796b55f0bb13611e1fcb7966136579e61363ac7996e08db36379732f26641ecb98b9b328b99e5a86f86acb532e63c2d4cf0bb0a133d9f45c67c5aaf2356356cfad632e0cf15e8b8df63cb59775ecd350d55))
(k 8 15 0xa393a63cd10a937c33c578df30e5a833d7759463d6f50c262bd9615642d55b07696b06faf62fe5a8d354c3bd674f4366a9a9a32e312518768d719e2ee4d8bb89b19ecb84a8f932e3dcb72d42ac1da1126fb725482d4df2fe17a55936bd86782144d96a16acb8acaf66f9a6a3854d8702557b2a4ed0a70cf38d170a90a929c31c9b37c2f66f8519da558718bb9de50833c778549bebd9a60c71af0cf1ed773b404a8873b57730e67b3608f45c34cc399e7188b9472ee6f8768539bea996aa1aaa0aca2e34c63c565172c41da64aa631e54d61117117324a9864b622caccb1a0da89530eb099e54cb516f2c2aaa86b98565790f70b537cd88698a967c5ec5485a936ccaaa0c90b72d59f59c08f10e5ab6216abcac2064495344d30c937c27cc688b94218d37cab67c0df1c64d8ed3245098e1c21d527cc38c399e718aa98e153336aa9be06537c36a6c4df2f2568e3594b550d5f))))
(br 192
(br 140
(k 8 15 0x13b13b5f4ac818aceac2695470e69aa18208937cd56744a85696a0e108915a6f9aa2543bca56d54905ad49384304a507098d5adb51471de33251cdf30e346b59aa9e8754a3ac212a06aabea486d8df50db563437c1c66a8c78a39aa5a84eca396a6fb6a9e82a54317f1be06f2d645d8747cb984ecbf6bd490951af524bda8e35eb88708c104a9c237cd54f59505aa922920a39363854947c525570df50c5fd3b1435c4d50eb4f5a558c61c4a8d50708df35455d892d468c2d5a51a36556b0ab9aa2d655c6ab3a1bec6857d8918d354b50f91c2294608385170e30e35acb50b537cd56946bc6bccdac62ceb98324a396aad871c6b96a33e3551f0b53ad6b6554919d34a1de2ae6f9aa254674c55653f)
(br 175
(k 8 16 0x38c50cdf324a505fcc9063992089325a51172859d064b4a2858d52469464a9a6a86998a0df192a1aca2861aa14ad2837ca50f7354bf5246954d0df192b28635430c6b82a69790c683ddb1694bd9aaa49a6b181161b45acc6912294d5524525891652b4b5161064ab2a183bc2b4bf29463433da505889d19ed28ac96b284d304d9862f66f8bd9da649aaa48a1826ce69aa03856b694d52c2625b515a36a5857d524b50b5067b3e69aca0a997eb0a760294c9695495355709b1592c4c68b2ab60df5956702d46d1f2b28d69aabc82d5432e659d7106494a35e634b506596a63434c508ce99233616e5a871a2e33e55d6b19216a6fb4a3b9aaa48694b29a634a594c95353f)
(k 8 14 0x14914d1ded285696a22e386a18c30aba9a4fcd88b5182a4829d472862d5616545643b45b8769dea488ba9a6a8a983bc6da865396b2b623e5646c54708b867a8ea4b2a11f28eca8c322ea6ac60a134a19ea698a28645c28e509866a8a185aca3942325496545246496b28e28eb096aab8708c90ab98d29a8b9aa3141c22ac284d50f32b5492d53f0284db19930c3843ccb52d6a489e89545d570679be45c2c61b6b092aca85691759461cbb91716163c1be4f4b099eab85696e2ac4f4b28ab98f584f32d45bc79ad6a1858d3d16b38ab09a50c12c233abd8b515752595161315475f4d3)))
(br 204
(br 159
(k 7 13 0x33ebca862f251c32a5ab1216a6956b16b1b65e5655245957118d0a30ad2d5653241a63662b42b5a92f2624cf96ab28c68c9038cad2d42dd791beb2ace16a31218252b4a34a2ae648bc98d032b1a5e431a718df294772d4d50d19872f2648bc8eb0ad2d46496e30ed9acaa48b28b2a2e61c1712d4d537c564c18b52e276a7aaf86a95f32a05a9aab89954f414a75859c6515a254e10ad14a6d86f85acdf2d4224e1354b8b125e519)
(br 171
(br 140
(k 8 16 0x4f85f51750c5f49e99e30c5bc1be30dc70c1b3a6edb35ec376d8ae6a38618df2fa18337d6304dac6c386186498f37c68af61c23bc6fcdf59d3b0378c36cc3ac778bf0d71de3846f4ec67c6fa3eb5aaa070a2e2f6a38608851c2b5851c6091a136648a530c6246099e04faf66f8e13555515f28e10ab58aa94a14a39a449aace8679471c15ac14ac485a9aac1b4a1121aa64b1a0e16246089514abea9217a0d0b3e9d9830bd5ac3e46a87797aa390abc8678362c48de1de4289b4ed71)
(br 105
(k 7 16 0x5942ca0b15945689536c3145689533c79a86be93117d08bafa19d5f5875953d0bcb4a3247097d0384ad19e3cd7d18d354b552450c21415a625952d4215a5179355491495f57301bc4098635429cc960c5ed5f1135ac9e85ace116b354648f304e9e69ea2e27a0e1524a736c2928b8bda3e67861870a2e10ab58b59e633d3104d9be29c0ba548a733c23c4d8bb06f29cdb0bb13679a861b646c17a61af666c14ec1ae60857956b51d55)
(br 100
(k 7 13 0x35c5ed9d6d54934a0df565432fa15ab2850d655e436a10a1de6ab2a6943057d525730ed1be2be17b60cd530c46d9b04fa3e2156b19e1366d83849b17e8b82e6ceb9e3041b65eca70c12cd1f1aa1de428bd95f26d470eb14e2be51c14e28d8f36cdf062cdf1b64da2ea184d8528ba12a26cc1077b1e1365284d97e6a8854ed55)
(k 8 14 0x2d46d5790b50b53b58d524ac86953d5f44ec1ae1366fa8615a9e96ab28768f308991b1eec493d30c29c7699e1aa1daaf93d45c17a378f30ba0de608354df26c13a7983794a33c6189f3143dc618df1aa3b55f07689217933c5d10a2f4244d53bd3b07b9430bd14722451ca48bd194e089d947294276524891e49b05e936709aa13b1d619e4589b38427c528cf28e6f8709e61e61fc709aa42826d3b0cf3cc45c37c5fa761674ecf358c9e879879ac6a1850c9d9c235444ced0a73ac799162d6a391b0f328e147224d514738435c1366b84d9aa4485e8a73853b3dd892d555))))
(br 177
(br 140
(k 7 12 0x45c67d6b0e31b6c78b598f16b3acb70c757c5fc26cc7b0e57c186758d52fd3b1e51892fe33e6bd430d53128fb2a312da8bfb4a0c13122e8c48b59732dce11861822fcc90b596e30c8b8db29431c5a97b0b7384d5555490aa8bf9b62e26fa7616e14e6da861433057d4f432a32a5aa925f547)
(br 105
(k 7 11 0x1a52caafa923623622f6c4a92aa8a4a8e4f45f4aa82f458abe0f616a2448b30e679c632a10a2b5650cda3e22e57c9b554e111709b57c6782fa4d845aaa8b8cf66c2cca3ad62aa6d9be0aa9362dd1f1160af26cb50aa96a478b295a23e3122b47f15523cd13cd43)
(k 8 15 0x695490d54f44ec9eaca0a53542dc569530c53660cf315b127a16e4f44ab826d46d5890e12b5435941c22449e9aa69410a5baca2b428e598d2a86c4a925a83625b9d611a29c6f90a34a6a87b86f8ed47c37d3b079a76276618bd3ac63b121be06794a2dc798439c24293d6c45ec7095f15f15f1e6da87999761c63d9b18759d894ec1d64584d84098e17433c62c439c242b1e33613619e63b125286259b18961c384853cd43057d3b09b2767090a18f0df26cb3a7627679b121160b25285b82c94a428678b5842b0e7185e85396e758429bec782244090a624f350dd90891220ca0de2c8c494924438cbd0f24d80de2c9362cce1354b555405fd5f2866a83555f6d58d15f695492fa1491beaf838c6fabea1aca0a517e18f45c6fa864287594330417e28652a926a814a5a9c63ad2f0c113609b2d4850b53553b554c9)))
(k 8 14 0x1a65dc6d8a483bca30a91a628c628d99de50c5ab62aaaa60a19b1554b551c2d467d651590a1aca554b50c92f22d58d524564322aa96a2aabca8eaf8a4814a6f86f9aa1a5624b297d2d54917d2b2a3abe0f21821366a9121664080de539824a8518224df1863bc9b0d531ca50ef0afa2e4d90a0cf1dac48e304d8df166449aa1aa4296a052b125a8ef0c11892d4ed05a8de0922d49b10a6f91a0df624608851432761a2548d298a6d8d514714a3547693655aaa0c7afab2867d17554bb81beaaa62a9829d1731e54d3d0db15554d4901bcdf1c6aa83555556547037cc15255f34d7b))))
(br 140
(k 7 15 0xb88b78e11924ab2a17a5246d9aa14e10a354e12dc57cb59172d43847582d4c31aa2be5ba928f84f463d612d437ca1813ebd9bea48ef3555702d5611b15c430c29cdb0c92d436cd505a9d65ba92b1a760613546884aad61435ac122b5b1660c5ad7f18958c25454ae616e352b5aceca859c9515735549189089354b52f25c40db37cd55653f)
(br 175
(k 8 14 0x2c231e595430d516537c5a86086f99e6c5a50699be34437cd88f2af25aaf6a486c4c90ce992254a1adea686084d9aa14a255b12b2292a1850cdf186a681be3b4a55249d93d0508f7524a68a49be4f4d52fc37c5faca23e13633c19eb29be385430df4f4d31891b125414a2242dc913542542dc8b14a4285bb12a485c4d54f4b558c22e0659da60a92186a694a2920ef30ca13549d8ac8a1b4a6983046d46f94a18208560db16944aa924ecc914359467c2c2be8b19da325492e233eb283dd612f29d8be9891aa9e96aab8b58698b58c92554d2e20df06f91a5f94a1a6324d55242dc64943594172324d50c95956709508903096e3b5890b72442dca90bcbca42a9236a355712d4354385170d537c5c4b54f53f)
(k 8 14 0xb0965065563584b296f1824aa8618250cb29790b50951e636d435842c25a8bd982a4aae2a612a354b28a699536cb59792e29f835ab0b1e29a5b854ad62d6bc97119316b67c2dd915945ecb79612aebe8508d114e6da862ee2ca195284db4fc3069fade1b635433d7d16aab836d572dea9a921436c45bd4907685f9862d46a917525570a996a55d6108ba9229265414a53a9aa1ac60a922ea6a7e27e0492554d16b50c6c549182362584b514d30d6532573))))))
(br 186
(br 90
(br 159
(br 160
(k 8 15 0x2dc708c4ad623235ab6832d3132e32ab996775c384bc9731ad152b6873ace3b81a65d9ce3ccb958c59c664658bd5e416338c332b59c237d1919f5e4772da0d10a96b56d2ce5cabe1733122d635c648bd385311174642e59703097a0e11be4f8daa8e39c798ad2a43cc4656b2beccaf21e61e670aceab8192758ccb2a8c8332708214c93ad195e41b535d190e3b32bcb223661a638c759794658b0eb0448d1152d09b90f09d635dad3aac78f08a9654c986b8bd1cb6bceab1a372c59915b553)
(br 140
(k 7 11 0x7c8dfb3245cc78659790cb2e437c708d11f2b58eb57c32c332df97962c1796bc21cd7324c58dc9a275870d990385af215a10856a4c89815ad530689d616216eb39c6ad8316a995f31e709710e33026c4d51520e3354355536653d)
(br 175
(k 8 15 0x19b236156d988d88d8ee366a986b8e71becd8698e7093384344c92e54307ab3e16ed4867cd171467d7917917217ac08feb52648eb56c604608694c92a433edf9b336a1ae28e658d79791ae6356b72c6cd1b66450c61d1b0d756dd50dcb121e43847c87c98f6e4769520f921c366d68f2d483cb221366097230664c69c6bd93714d98cc9da35ec7aa6b6831a5acc39a30610d722458bfad4830b22f0863d9b0b756cb5881162d88d7982067dbf35e5b8fa9d16a5e11916e47d463ca3b226e4791821ae102d18cd8cdb06d7866cbd50cadb62ea863cd19a53b26d5fd2a41c62cc75b4650c6f8d79da59d9916333656c6456b5c53d)
(k 8 12 0x62c54a7aab96d0eb32617662c6cceb55d4305da8661d671a131e336ca98d0bb336d89470d13ad6301d53259b5959105bb225e45c454a7ac482f53d165644a3b4a3066456d56c19559cb5a8e58c39c34433ebc99235c5e4b58d99ce75a86b2839d8308719b58d472d611b2d622c3847394e12a33e43956a1aca1aead9a628e06bb52b59170b5a8e698f355c23e5acd30b73ac1d664864ad66b838c63cb59a6cc8c6b22c5aa610e28e32aa99923cc8fab61d61d6ab98b0f356ce75b573))))
(br 141
(br 160
(br 118
(k 7 15 0xcd99ea19531b557cb0818f6d42556133caaa861616d4aa865ae65e55f0a1161255532dad685cc31d432c2da867ada142aa89e8aa8a1a7a67ae254813d12a2a437b3667a865cc5cc33d3d13d65d571472e2aa851c2e58f58d6d0c899e384b9832dc95b55306b42c64a99f366c797150db508712aaa843adaafbaa15765c19e548a396e09b32d5f5542beaab2262c555730855e599)
(br 113
(k 7 14 0x6fa2ec3816267b1eb197718707091e2f44f8c399e2ee57b1eb0816ecc84db1e0cf35663dd56442dc26d912c5430b72ee356d9aaa0c9b66d684db1eb08ccaf235a7556d57c5ccb6ad61af58ccc8d98d7ada2c25b5632f20af12eb1a86c79552d612e2c42e4f757d47)
(k 8 16 0x35a2a5552a632eb18689475b42ee2c6a39aa1a2678c99711a2a98a38cf043af2a996115355458992a1850c6659164cb0868aaa5e55f0255d51a22ded699e18f0931d55f424ca1116cd99e19e5bac606d1b371ccb85dd61644754b18b75b409358ccf6bcbcb1e2f2cca8e5ac31ac785c867d43366d68c7966b082b4255d51993445ea86c88678c7b5e2cd6d0a10d696e67867b1eb98548d10856657957c31c1a64789f63c5e59916f2be27cb314735c61c25431e4ab2e35eb08cdae6ea898979664254519a2678cc986ab85b45b56f1b363cd70d75cc6ccb686f85eada9e9736bc37263d6d0a919b31a33dc9584324b98b9b1e31a5bb626647545e84b8c71be5bd9964543042b322dc6f4a91bd33268854942bcaa6708b686798955cb58c7aa609b62419f2255557c65c2dca9aaa2aab997a2aab697135457cdf033ca3850abe548ab95f2f58f0b69ae5e5530afac25e4166afadad68215793224c599384f7)))
(br 163
(k 8 13 0x2b6286b08c48c4a2e16745d992d62d6c886cd573721dd67dad19f63d7914331e0df6b5db0bfb5a8b86c5b931e35a68af21be30c37d9359d6157c16b2a44d9ae32414625c5ddaf2dcaf82bccf34c4d9c608f30c648648810b3992548b735c5ac35db12f4658d13d43446787a9a67c826c5b8cd99310eaf9963326a866c6f19b28c5088933ced0449f23441966189e93635ca90448f764d991a12ce5dc7906b8c90d71c440b5a2daa98b6ace326cc86987d14e35c35c892a48737d55)
(k 8 16 0xcd81c23d8e317ab0b1e59433cb7aa622e04aac267b1e31e10e0e15849533cad8c7833d8f68c385175957d16f54cd309b070b0e6785889519e6380716c4952ae678df34416eeb8d4b8a5f461c2559f226c79a62ae7682547b0c392a6981f5b130e26cbd38c37c5e46f98e055b6a2c4df1995e4d30b89be67aca35a0d16ac5d8d31c663d171ad38a19ed998f5e4356b398f61d6d57c16e17a6655f38c38cd308bb3e2eeb78e335c61c1e42cc5095230e21d7115335a57ccd92a768bb8fa22e5e4c399b3e45dcd733c3325c55f2ee22636abbaa610e679beaaa8630e0cf45c61aae5bcb595b0ad94345cc196b16b15728654cd71965e8cf1531c6698b89aa054b66a99be362684cd8539835c432c67b3254ced5553d)))
(br 177
(br 161
(br 115
(k 8 14 0x49aae17a6bcdb8c94bc1726484999ec783f8875bc1b4664d506a90eb88b79f23240be649522de12f32457b1e2dc9509510e5e936136136c784d9cb4bd7b17716f1362de3244da5ed58d7815ccf63c68c33cbb4bd9b029d1363c1a2e785db6e6bd2f12f08f6bce597712f51c44d8f0a72bccf5ec7b0cf32aad84bcc905b8b33256f1762f42a41ecaf0b323c4b8a73446f9d61d936624c21c9b09b635ab18f0df26c6b4b89da35abc85db46cd89e8bb3ad5f)
(br 175
(k 7 12 0x63cd30e31713b467c719df51ccf07aa8e25e638df045cc7384384588be90e6f866c873b4384b76ac45cbc8638d698f28e27b362dce326c34635a4999e5c466c66cd33d42dc322d5a2e719760f63622825e5ab095324b70b768ceb0e39d968c71db10dab8eb88708df1d6cc87d5a31b163c664b89d6635c906ad9967c758cf9a61d618f1ece306b1c64998e1623acdf72d6b)
(br 170
(k 7 11 0x23e36e9785acc705bb6271b1e37c5ac5e438d6b4bc25e718d345c7711f1db33263c35eccad6978768d31c61a66fa2e33e5bc35ed896b63c3552f3cdab12f18f152b5a7a36a17ad7831e4aa2e698bd8c5a2eb98c7a822b60aa3b45e9760a92825dae633e282cc9570c585e8fa3b45792a2e643b1e45b365e4cf)
(k 8 17 0x12a5d8e112f38c2ecb71d619519e1cb654f363c23ecf9572de31666c55c2558f152ca99e1613467985d99533d7711f1cb336cf862cd59c2c78579e61366fa2ebe8ad85cc8b13637d9b058ae6bda8e0b15bc5bd992e2b59a6038c34dab63c34dad26d470384648b137c9b3162ed17073c28e70b3e0930deb0870a8e3558f1970af63ce31b139251c549dacd91618f24c1522b59b19b5cced2eccf03d9a228e5b9d615e11659c5d97733cb79e62de1a6c78b7ae216eccad6a081f269ad63ac63c604294d097731ecc96b35419512ac7baa664e108f0b590e3224a979594d13cc67c47ce10579a61aa34cf363c26cdf0950b137ce345d19))))
(k 8 14 0x31e5543b55f2d61c22aa2e2d786bcb70eb24c166ccb66332beb463222aa336d7b325eced17b0b8b5ed1ad6afa5e0d89dad7857db12f6aa9952d634c8caa61d617e37c758e757c15246411e639c2c7865abe2dc2dcb697ea98cf1550a9aaa644cb96d26c5d8c78ab99ec58c58bb59d175044f40e1504cf1a622e7397355d310658eb65cbd8e11af5b45840f547d615cc4f4b996b6445eccc88bae69886796f5e4d30d79316c42cd911612ce6bcb68bd967645950adae65ed7939c1b16bd910b30cf5e412ed5a3e63c3adad5b55f0af8a933c2de33d670cf332989c2186384d30b39c271865d8f33231e6bd611af5b43326fa625e49b17927a17a4d8eaada0d51dacc87197a344b70c917a2dcd30c32a4cb098b32b5830c689c226c2a4ea8d7b5ab686bc4095e2f4b713d57ceb50547))
(br 161
(k 8 15 0x31e33263d5510e57c1da5498f18f57d9f33c21cc795f03c95506f2aa7091e10eaf99e18f19933ce151cd70cf1ea24c798d715f21cd308f8d345c1bea3b1e1a6a98c7854d1f35cf319912a5c45e9ce28e1c9354df18e35c73abe4d88b8cc93617d39cb78cf63c68c4d845b321ae26d8f3cc34d5362c0f667863ccf13619e699c219e768a389f19e6f84d8df0f6136cd85557733ce70e399e26cf35ec10e2be6b99e3b463c5e43362b4a921ccf2de17733d5f1ae738b78336439262946aa3e27c1ce5499e799761e622e5dc3cd9b4645ecb8aaa0f333626dbf39d5b06fa8e0c73849f0c795327cc91470664df51dcb04f9465f43447b63c37c0d11bc3aade5188f6cce718f1795044a84fa7a54cf31a357ceb)
(br 163
(k 7 16 0x5ac658b98cf3761c22aa5f58317f57ceb0186739c234d310d331257c5f49b33e6cd5515f4f46556d66c4c42827095f5e41c2afada23e21435ce1554214eb9a66556b66415560c39d952fe75857d831a633ccb63c66c698d982a4ccb2a47d6d5cd532b62625f45e4c498f1892fe376c7b621d630c3ace5b8ecc867b2eaa8d993d57d7b)
(k 8 14 0x5d8cb555833461a6c5869a62196b988cace16f62c62c60d5526ce11b30738e16558b0e10a939c5cb0619662c8b9863461965cabe0c3172af85c93eb58c78c79733844658b1af31eafaa689860dbb0aa97d664cb8cbb461c2b3b3618657ceb0cb54c57c17d664c31dc465710e159c344b897254d6b033ca97f454c465673441da4596b6658b47d4106b9ce2be6187386857b136c79530d9b5254cbdabeea81523856b5045ece71531cec781c2b58eb196d18b58cb63d5f2f44645ece72a61a35ed5f057d7b30d7d66433cd081084972459d811ea15516b57ce115b18f5ec34c8139cbd05e9a62aabd9191830cf5ec5bc30c5e936c59c219666cbdabe1be1da7a8bd8bd94212ac58af95a70952ea82fabd9be32c464cf1a62aa34cf317b17a73860d5f15f5ec26d8b3b59945d3d))))))
(br 84
(br 159
(br 160
(k 8 16 0x4c434c64ada16755cad0c925413ab696734417ab195f0b997aab9670a532412a70b2a3b4610db0d72f216b57d670d11ce1ce708d3196b1b3e0ed16eb6816e5eada4c56363412a1a6569c236c3ccb38db344142708f72ce39cbd55cb90ad0b58cb67c568b6b1a708568b155c2627092a294768738b198d2aebc93119f5b4c9028485324768d13ac32c7095759c7716f16d62c5b4688bd5cc1ce8c9950e117a988dfaf2ab8798cd9b319b62cdb59c3125e55751ca30559c235c758c6870b660eb325196141923ad195e41de5287797a0d7685850d731a1aec2b8617a2fc32c32cb7324eb5b553)
(k 8 12 0xbcaae2da55d8b18b2da0bd3ac63cbb2e2aba860bb55d67050b06ad82e4328a127c35c5e9c2058b2aab83e45cadadc85c8f216b2e44c5952842846556d54cd316b0eb1eaa9898ac608b96b2853155cad830a68a9ab38769a331a6e42d65bb0218b54d99326b6992b986b8b68d89b94f4d30e11a2558e704a9ae2fc162ab9a63c85b96719931a54c54d575b4c905b9921969e9d619259c34c8b8eb1da9e942af86f856839cdf1d636c753040de24ce716e1466d9a21b1534568a3055cdf2b43e90a648658d70eb3242ac2aceb344a50eb03ac64b42a6868b4e738a68b38eb344db25519))
(br 141
(br 160
(br 171
(k 7 14 0x2be15528430cbf2f4192fe835c638c317c63d7d2542be4a8971d418f346c499d19e6e4952840caa19310c494234d3d075584bd0d3142428508648be9a6a19730cf4c42857919d2f25f5992b4e109f0324932542fa6494a678bd3bc30c12aa983849533cc91b61123846d8c3284ed)
(k 8 14 0x16d2aa33663d610d10508ab33cef1a6192161324cf186708558bf37d5f2d605794230ced1a237c70ac619e2ac324d106d8c33b470942161384d351c2a657ce117e156768b18c2abe30aa98be94a648665770a151c3b433ce157c65c33d5f286648bf67c7f1bf17705599e778bbb3ea18b682c24a9c2a18325433b58f0648db50c50cb09c2b787b85096133c5859f0708d12ad6f51ca30bf0cf1eeaa8b6b0a30618f3846f8c964d610a15e435e7798f1af31eb6826d9d2f25546bd6d57c30e778d98cdaaaafba6a98c78aaabeb18c78bb842b1e31e5dc955843b55503a9be3bc61daf09b19ec98679af5dd5304b8bc94270ac602f92a12a678a13855f50cc7))
(k 7 14 0x1de36c08b9c24a84a9dab099e2c23b46f854ced0d133c6fa86af93132409d3447aa862f69e89eab628611e708c72f6af8a196d08ba8665418633ce14f57d55c50c5357b2b619eab9535ccd3022cf735c1869e9b60c30af186bd8a198e7685e9b655850c6d8bb94728cab3441865ecbd34c17d66ccf03b57b33d771612fe33c33c32c7b8fe2bebfb6255c1bc5eaf6a38cc9b109f0a55ed4354c6e4a98d899e6854d0ed04399e36d4328c33d3132555))
(br 171
(br 161
(k 8 17 0x344db05e9b65085c87598e2f4153194bd36c36c428c70652f42b4cf284e11951170e11426d86d99ea086d8d79d65ed53036d8f5056717b036d7333ce166c45c6d8cf61c14a1b6b3a8214acc97b5f41c227ca319e0df51ccd8db19ecc85183d99e36d7b5541c2cd8eb57cc90b1054c26d4721c22caf9262a63db3656ce104988f9c24a8873cc3d41724791f3845f4df36c0ba45c21cdb384a08ad33c12645c770df654a984a99e6486d8df11f45c798cf5ec28254c504db11f45ce12f65e9a612a33c1b6538df2e406533ce12b433c36cdf3041b62144a97b654282b78df10a5182ec9533cc919b14144c384a30a0912142bd9b65e824cdb10e09732463ca31612e46792a12a36c751412b4d10bd99e0f25d8508be9722ecdb0bdaaa64864851aaa689da73822e698d714a6083162e97b3ccd10d13ac3ac6799216227c738cf37d19)
(br 163
(k 8 13 0x2620d76fc33d5f2622f85ed7328432c6d8ed0cf33263c5fc678708df28d7b17c31ebc942aa8bd99b1de5ac5ad5f32e5fc5ed732b6be8bd88f8ef19eb98385732f63c8c9077ae6508678df1a22b6d89792d6aa8cb9552c25ccad96b5f4d307695f1835f45f5733ac6bccc9bf32a32ab9b3656c554674255556c4ca9795ece70e1069b062f43d65f5833766d8eb63c0eb2faaa99760cbcb321b5664c7b360e999722c3bc4599735e33ccb2faccae65ac5cc654c7ac2366bc8ef54d41)
(k 8 15 0x11719519e6983626fa2e6483125e9a545ce705eb1631668836cbf3cc1835549b08b62c142478b998b5bcdb1961b62b4cf384584aa8648e12b4529be1fd15a254e10af9920c927d6b0e130c7707715a294d10c30e136c739721ce5e82fc59c952e4649da0eb39ca318f0ad37c5f8ce8ccaf2afaa6898588bd0f31b65185e99e1e62f5530a512a2f4b90a9b363ac14260cb90a133c36a50aa66d836c9515abe85cad67087598b0df2a65f8c71b61166784a94276a3ea08618d31da30e186329ce31257c7694218614a384df19931e768c7ad6aa8294c14642be63ca99c21d67384a87097a6d830d9917676a821b61ce6984e85690a554df14a08936cbd0db18b274568619ce09b166b78a119e2b4d306da820ad5bcd32f4e11ea2aa1822fc624cf39ced45d3d)))
(br 161
(k 8 13 0xeb0e73446f8b98eb3b43ac688df0caafa172a097336c504ed6343989784b9b634caf98e0678eb5043acd139caf9550c14648909d1ea0eb34476a821a2aa85e8db1a215abe875aaa7386887395a295196f41ea1615f4af8ca284d316f10a2e4688cf17aa08b58db19e6482e4db0bead61726d9a61426783d8db3259f0c7ac24f412a6d865cdb66c63d6b5043244bc770a133c28269a7aaa85acd3192af98e28e2842bce704a8df2d63b9924f4504bd3ace10eb04a9c2678df0cf1da37d7d0c7aaa5ac6d87999511f45cb5afa195254cf0be9b633cdf34c5f4578bc97d1a52fa688b69929785cc7b0478f6be99e0b936cdf39c3cc324e718f36c2b4df4657b)
(k 7 12 0x11915f15f1da73a5e9e8d896b068870aaa17b30cbd4bce711734c1a32f6b982dd5530ad8a5e6484f5b12d62aa64abe4654d18b1d335e59cc70bf2be758b096d635410b71672f2bd99f0b9af27597d19f0e13ac6c57b16d6541d65ed735e4e70dc9a511f284beaf6698cb9af05e9962ce4c4255610e1196b69b6cf8bc9311952a6b685eac24f4eb50547)))))
(br 159
(k 7 13 0x6ab4a284b28a18eb2da3b4c90a31d65b8ad8c68b29d60a7565870c58eb61cadaaea1850cabb0eb68399732b6594d339c39c214589a607c8ed332d2a7a5cc6956d55c5ac6f9922d62d6648b5adac682853d3ad5f032d5f2ae8b81967caae6f84ab2a1beb6827d5731a32acc89518d6156b07394e0e31b64aa2e30a6fab206d8e72544eab20de528cb34519)
(k 8 18 0x3b46fabe1b157ce71a64653d0eb0eb39c5ec75abe3622625f57b34d470f31be12a2e6cc8bd32434c19e69864b3e8b8bdad6aa85e96d1a63ad5f17d0b2afa5d845c7697625e6d8df5ec344539d6738cc88b8e729c15a7c9be0d79d65ed995ac0eb3724a8528fa2b5652aa1b6bd9a28ca860df3243ac2fc554f90bf6646a4a14f43acbd86f93664abe18f584b684a8bd917332be83097a9e83e4cc8d50f72f53d5545cd5334c39c35cb59f209539c6a8659991366fa2e8c8554d34c436c67895029c6892a1f42549d15a27d7d0ad30e354768f20cf45c3e4ed284e70bb2de2f66988b93e1ce50ae608b37c332759ceaf86f845cbd11725463c679a214633d710df664e755439c27c73a2e08b3e4df0ad0eb2947385699e2b25ecd5345190bd22e37c37cdb1d63b4c950d57))))
(br 192
(br 90
(br 159
(br 175
(br 182
(k 8 13 0x33e1521523cace2f25acf705299254d2f09b6b43143146f8ee14938c5b86face648e11971c25e9532c432c698df2ae19238c3b4cb1a61a65f8de1924d95a35a0e30ee588cf9676ad871da0cb1a611e34a5b9c635c6296205ba92588bd7156b12f3064d9821ee4bc2c45c416e6b962b589b1670c6ad664cf71da6593b070962ad8ee31a6b45cd831a72ce64c162b3858b3eb5b6a19360c7b82f4e0b1ab38588f717ecfb8ad58e28bf3062f2978715793dc2fced54cd51c52d616b4bc7b8dcacee08dab5a2d66b435cf76ad89)
(k 7 15 0xda85897e0e12c52f0b19627b8588c160c38c7b87187d035d6b27671b6a1aa708da9be1ae7a9623b8c18d516b06bae6c18718da9d69796239ed6b562766ac67cd48315910d72546443acc52c5b12ce1672558956c1d6bc875b2237c38d2f2cea1aca3224bc07199232d2f33ee287b897b6ad68d78f760c174328f52fc3ea714d9b6a1ae7a96216e3b40eee285cdc51c4d49924aa922865cd7117959d8d))
(k 8 16 0x59418f4f5575b4a483466542f46ab629e851cd55b5636446442aec3a7662d671951430d7694caa7a30e37e5b826d911a338d8f1913256506256563cc8861cbf09b32251b8a6956d56c34c34da50c1856ad6f680d31e62fd9f55d6b306e2834c34d6b1dae2869982a98b582fdbb54c54dad2e260cd51831d56b5895b4bc839c71943038cb15acb73242d6255c53843dc55cb696b60cb39ae0d73dc2dc70ace1c6589aa2fc1922dc5b5471e6588bf0588ab5acf716b2b612ad68bf06512a58b2a69a92b98384951ee34a23e4aad61ae354bf15302ad1f2aeb58c1a8e2d6a99ee1d63dcc197e2a6d69915b417930ee29954ec6356b59c54c56c0e2708cb2f46ba8e0e156cb1870aa65b84d8d71562a661ce30a11c2ca8df354163694608d28ad384758df1951be38cd568d6b4f519))
(br 177
(br 115
(k 8 15 0x3123552f0eb1aab08b395b52444caf889a8eab81bebe879b5eb38c38b6ace5fcbf0cf57c979914ec31418a6444eccf68d651915e46a816f28e6a8eef68498d533c33cb2b123056d17d35633c6b4d55840a92ed61182355951731615f44ecbe8c397631ec8ada35e276b0b2ab38be87b12617b39666c7b63c4bc388a3abe63cb789326c5bc67ab689a861433b45b850cd1995354385b105ea86b0b1e2b60e14ed570b732a1363ad7115b63d430cda86b0b0e2c26c46a8bd51c37c5eca199e2b63cc5b8d33040cf1b45495a709615f53d)
(k 8 14 0x35e5bc3556d51c38d2f075a8eb0889ab655c1ad5852f2cea1803d95b44c66c63ce14f4cf0c79be8b822cb75ac19563caba7a79afaa1863d1304c9ea584718e14f4b98be9613dc4f4b983dcd55b59151cd307aa263dc624d68bc9eeda8d8b061d50e13e471b0628e31ae59af23e7b85b8cd8b151c71d6b19e89b4a25e0cf0e31d697a866086e433d2f0cf724d5a86316d6b1219b624608f751c644609894ec524524f72264bc4ed530b8a5e1714bdc918f25ed68b11d5645431c932260cd6a8e6aada2861b11bea1b225e56557c754113694d518331adaa9214325412a6bd830f33dc8982e8952fd4907092a23ea48df51cb8b2a22659c51cb3b5617e9d97f0afb6aa9ada0eab621865e9c23ac30451c50ca3b1e5fcbd38c6847182dd8763c3cd6b28e3aa70850cf3654d509d9713542cea39712d62fcc337d3d0c4a8617a3053d59519))
(br 175
(k 7 14 0x6d56b3ae2e65ed472a6033c60ada665432c258828e7596238a5f4d2ad6a48f767c62cd786fac267d3b063d3b63472cb98648e09b55f593143694382beaf61872fae0ad632ea9a922d63665ccc596b70470467d6b51c9d8c5afe31e62ccbaa6b686f94309d9be3ac658d754c69aca8983966b97923e34aeb88f8e9baebe86a59932665c3d4735476946951723e1eeda98d705492a659583)
(k 8 15 0x51d6d0eb1ee1ee35ce119e59d492862921eea994719e117524bf16d08fb2a23e3066fa8e61c162a3ad645c798cf52451c898f350c524cc8ca96b0c337c58a8e18f50cc599e0a133c384df1868b85f9433cd3d5f4d318316f16f60c6b9af33e2fd4916d4ec5248b99559c5bc2de898d337c76ccf1492cecaa861a61324a8ed08bb12584d89c232a549994f46645f5672e217a1892f4a908b9262b6c79c22b669a7a27a5b5311132b6a482ed3b09344c3362ed8f08f33d3d50d8711728659c34d831612daa3ae67386bc2cecc8e291361c1beb397eb69a52e29d869967037d6761c625990df3053b1432547baca153306da866cb6a2e54dc534a1ee59ca99a55ad490b59ee6943dc6b8cf146694e10f737d470df19e2f437cd516b18770461cbd38428e6a8b3b421aac7baa1ee3cc6f868d6b16f2d6d89c2d28704254ad385654f519))))
(br 140
(k 8 14 0x1591856c42f631c7598d254565a51af12a1be8fb0a0df5ec368c7355490bf9b637c37cbf2ce9d86a9611b60df695591616542f4564955946356750c3a659d7f18754c5ac6fa860d537d474f41e6a48ac9d61aeb6817aa1ab24ec1bed289f16b6741666faf6a48b3ada6a85258d25450c9d98a09539c6b8df2860d73e44a9433142ce33d3b29450cbd5942f41be51c5e8f3355d51652541aa4a8ad17ada8b294a1d60e72f5656953d55c2f44a855cd55b456467cb99d6c286b8d19c63ac4a86d84a93a1d652b0a0df55cd552458cb396b15aca85fd850b38db37c4a99552437d6d6341bc5acca92a1d6528d51630955ad8d4f53f)
(br 115
(k 7 12 0x52451c2c26293d32abe95f5ec12ac281dccaa8632aa398a7582bea19aa2be9db1a06fafaa1aca16d2862daa398a4f434c3256117d5ec62850a7aca861d43195314af9472761dab693d3543149e8be8c550d6555c2dc56c59d8d50cb686a8acb4ac289516d2ae2feac98a1593555f15f15b2bed28c95953f)
(k 8 15 0x5ed49286ca84fce30be9d65494a27e50c50d6d2ae6a8a481b62f6c29421c664a925649514928e4fc719aa1490cf2de5954328e4aafa16b0db19e6fa864fcc50628d550c1e6a1aae2ae274654be92aa485949513a9e8b59534fd8734c3b46f87b9aa0d537cb28c519e0f7525634ec3b46787b9aa4ed5708b9ae3ac1e4df1aa9f856831cb69c625e564eb09fada4eca19be18337c9785f4df56437cd72ce2ce5b4e35242ce50cdf594a50c315938c3ad850c35946b92a33a50c45c7684d9be0dace85fcf71bed28c717b2d62ec4daaea485fca9a9231a9fb0a09b5256116b09b27e50cdf1dab69aa648149255172d622e10eb597b354e31470d530c9f9ee0a19362ae5ecb3354df08ba86b2837cb2a8651cc534d5f))))
(br 159
(br 140
(k 7 10 0x5acf9023cab16e7197a5a827accabe6a8758b58d11851a2369aa1c61ce38c852f42ec758c19c636cb592aac85cc1a6b19736546d8738eb1b66892a0b6992af8c186face57d3b2d42c68b8558c19c6af82ce649be9d85d85ba762ace716736c36d7335549)
(k 8 14 0x2ae5b45b42d5831a6b282d4c9316625670db2b25bcb3a8612f2cea1855c594caaa63b56d143254c29922ca05596a7b98307bb66b2aa66987385b4d32d5710c90c92dc6d866d671b6192b29cea4ae609337c3588b9ae59c39c1a6c28b99ce4690a1da294a10a10b5942ac92a16b0bf3b4a10ed5b4d50a512a59d650664b5ada6a8b69736142ce6faca0e345c5644ecd537c5b4ed071a2e4a88db0a1beb2a92648b397305ad8b17a9e86bd3d59cb9ae21f21262d6b38768b59c62d66aa5e1ae37cb38d53dd9906d33230e31e6f9f21b56656b2c43e416e718e74bc1ae5fb3e1ae7b8b5acec48664bd3129e858816e71ad6978b59ee39a9e8b5ace3b5715b41ae60db50c917338c65a5e1ae5f8cface13b4bc598d71431aecf8469832fc3569daceb686585ba767b85b8eb0e31ee60cb39924a868d634f5492d55f))
(br 171
(k 8 16 0x50852b4a2da31e5ac8babe34cb51174641b62f673a261a68b8a55f41d63b4192899beaf85ed9517b34caf8bd9ce4a86995f2324282da6499633669833ccb1133b55f119064b825fc9eabe75827ce723e073b6a898f712a4f55f5ec8d96a07b8ed1cebd99b0c946d5f064abe285730f322e136bd8bb464d5524196768db1d611311337cb51921aa7babe0f757cd30c78eb2d53d54c1a6a486996a0eb44cb99ce98827a5a8df1daaf84f4b50cf2e6799a609f2da2349e8a33acb387592a0b0afa8982ed6725423c54a7aca85d9aa1aa27c4a9b62b2b29ce0eb2d459c33d5927a6a97d0758f367c2f5595951950c1dab689e89e9655f5430952a42263dcb527a16a1be17e7b8e71926aada1be2c27bacaaf83ac5b4df2d41d64a96b0b5ace688df053992cfaca2c22da37c932d64f4d54653b)
(k 8 16 0x2860714be9be2dcb517b0df60c71992a494357c0b738c2557d2e6a493d0b29bea19a60b7038c22ccf1aa1c69dae25a8c29be1864ec6a9ceaf8d32329e82da5a9c616a6f8a10bf1da122508468508b396a5b9ce0bf2ce7399216e1aa9e8c386497e5fd830e31a23546face1aa6da329d87b86a8f72ce565190d52be5f8af8ac9e669a3ea484f45aae25941923b5af1a60649be3b5af2d43b51f0c29da50a92a985f4cf1be1652546a89e96a798b68eb0955f4b29920d534c5b4eb0d337c2e29e8df11311333c2e271a5e3329eada5a897acaaf84f49d96a2922da5cc852fa2fa2dc759732d5950579921da508b53544bc346be95f2546daca7384a84a9b659c5e844cb51aa16e4a86a8b759c354db52419f254b1594346b28d556416b2f5594f51950d63)))))))))))
(vacT 142)))
(vacT 131)))
(vacT 129)),
(pb 1
(vacF 129)
(pb 2
(vacF 130)
(pb 3
(brp 135
(vacF 135)
(brp 126
(vacF 126)
(brp 144
(vacF 144)
(up (br 141
(br 120
(br 158
(br 105
(k 8 13 0x574a097a09890e334bd54c51c468a6947264265533d43d42dec68b7aae4383d58d0a492232261cf50c39eabdad626244c7aad20b49eab596d06f44d8f0b78be0f55bc6f1412bd772ac316538df15d5642fc578b4966898cd51cd503348f15e7a8644a12923d456aea2a46a85bc0da4c9ea272122cfaea4785695e2ea4e4a397e16f51c57847ad617551cbf5ecbd30c10e0b4ab24a95e12a489aa15d4c4bd0d530c214468c89aa0c9234950ab8bd5d4c3334cf)
(br 119
(k 6 11 0x575311ea5e84f99a0ab8cb54c9f0574912d2988a99ea5582acc6b261574c55324c3d4156ae95e0912aca714132d77354574be828ca733415d4c5532866a99e05199e5e817ac3aba5accd14132cff)
(br 161
(k 7 13 0xff5d4bd1be3740ff68cc39861773fc619da66830cbd1da1593b46692a678b69530c38c95dccd95355cc7830d5733cb5058851cb79161162657d30e6e8a90baade669860dd15e619872f461cc93d42ec5bcab9860bd2ae378ab33c5a458d412bcd5)
(br 182
(k 7 15 0x6199e17e3040812b410256b36304ed162504679962d637433cbf1313b47584c4b39da6597a4282c4df07f96726265854ccb30454d573b43b4598b39be52459d5730c17ab39ba0b330c55d3133cb509c91a1da234b50cf5d4cd1391673746582fa5a98619630cb137cf505ea62316458618ca8bbaba65ace1be2d2a396b0b52ce6185794933c3b4b58cf55cc39662ae33c32c6159115d2f5311912aec58bbad23162cd8726cd5)
(k 8 15 0x15715e37c5a8f53241223acdf16a0b52a651cdf3d4c305a8df16f16637cf530c2d4b39fe0b13fcab32c142658bd374374604bd1863024a863cff2d421454c5096a1424aa626786a86583d4d519a598598b117a75a8e15932c51caf0d55dcab0b4a8e55c51c5bca3b6261c694813d43d4a38cdade102abb2a17a1ea579950df6956b09f17a3746745e9aa1aaa4b0a2b651c5f5571135244e4f52d4c305dccd16b0c79aaac82d99a578abac65985a8cd28c674ab9866783b5632ee3065580d53047a9be3249f1310af05995ebbac61666699eb582f47aad6306c395707a91e27c67aee6193616728e5dccb0df3b427c61827cc33d4c91562ae58ccf2a57b)))))
(br 122
(br 166
(br 106
(k 8 13 0xb197930e1ee3683696359c44c589675ec0af66c3255f5ec366bcaae162c3baa13e13ec88c89de14e27ca3abe654cd11713e2ac6185d8cb1a64883e8d1292ca85e8cd8bd6cc30d5b0d361c68aae0d32446faa6ba8b181a65e8d164464468ad6bd85e8d11915ed7505d9ee13e3bccd61dbd0b58af0c31366faf618737d430bd34c45c55866aa6778d985d8c35acc785d94a366ac86897b67454c37d7b2ac2c466b0e2f261c9357d8d1670c51862ec598b3959122368c38912b25682ce5d8da16642992122588598c3285ad1751756442ecb1057986b386b0af3dcbd0b312625c2144893e122558f709106b214af34569)
(br 97
(k 8 14 0x56c6698d0bd50c55cb49a22ae1baa382f4870bd10256ccd5dcd30a390e2f632cab96256cbb9d619b5dca30d11a60a334c345af5dc51c5dc931752045dceb0af0c928c1c4593459f23c1a2c698705e5875b425d43187314cd0d1146335911770a959c51ad27f8314cd08d28c548bd8bbb0e7593e1625642c4b48a90c51b5670b48a921c6f4c08a92d258850858ad2baa8e2f61d658b0e6f83757b0699521b4284eb1754e4c098d0d355c8708d0c95a55905ddb11b45a58d0d117632269aae169345750df0a929cadaf68984b85e9d606f32ca90409d65d42a56937cb109b09b23c5e42045eb226042058755c1a2d59535d41fe5eb1a0973446d08f1661025085e94e27ceb3355f)
(k 7 17 0x2ea508af05eca32d2bb85195e19aba9a20f71d61a6bb83faa628c9309915f2a60da5382a5692ce469a64385d8eb1ec14e3457707f54cab0eb2be1d67793e08b976778a71a62accd32409993e4685097a28c578b31962accd0af0ad9732be13361d773343356317d5a45a5591872d25dd67091152ba85e8991dec69762d25b4bd83fabe0a7234cd32cd10b314a2ac1526893e15657cbb16912e57cc398a6f9fe0af89f2ecef1d632c61c5d8ab37cb1)))
(br 182
(br 127
(k 7 11 0x13f29228c538558b38b4ab22f2af9491334fcbb16728e4cc4cccd2922725d54330cd10a496727211a669a26582ce5a4c351ca49433742c459c2c57956c5d458a8e1862c4264559a2ac8af8b317d5e5490c31332c459cb550c28e4f8c316916951c16a1fc9750cb1314df)
(k 8 17 0x5244fabe2be50cab17928614e698599be19634c5984d97727d3354c2cc558d28c516718a1a2bcad22d2af9960b315e438999692acd351c5ac5f466abe2de5e42d55f23c19abc96b2de59810eb39be3366456f2bea98be8b791e0c53acc386e96aaf8af05aabe6fa862be3342bed9ab60d319b335772fe57c60d675653916f2d237418a2b4bcad22d45bd331692beab82f4d36051308d1691c44c8ad5642b45ecab9aa3c867d670ad6e5750ad0ad37c4c86faea588ca8ad177354cd51cc31490af2a6524bd1433545bc2fe518a4ade68850cb51a2af81baa3ace334d530c16630c2ad4759c0b557cb4a860b530c30d6918aa396209b1912c4af8c530d5937d17))
(br 190
(k 7 12 0xb557c162619171fe19233aba8cf8c30c3604bbace0c32d464962af82be589963443746546259f2c421d752266185a8c30f7344c908d08730cd351d6917508d6945d4c5175066af6316af9866982d2ce8d1aea264d11473ac2be6186197a698ba86195a162628559a26fa86ac856d8915b1895acc319b15b3fc619891955ad750cfb12af844cc3176176588bd1922f63bc37d5f32c6e85d49995714661823cc32f4d32b549)
(k 8 14 0x344a51622d2524a99aa0c51866f8409a632a30c13e558ba688618df29427c9885e56951c0b337cbcb5a30c156ac9a2a1854d8d524d50ab091354619624e850c599be3bc5ecaf821cd51022a54330c2c46198a15e6486a8a3af657ccb0d509519255828c8130cd32b40a9ad67788b1766a8a394330c3ac5d827cbbb2654c519de22c28622ca330c27261ace68851cd198665828cc32d62d2a395334cbd0619591fe2ad430408d15e4caa8e1fe56408161cc357d39040a72a98a18d509b30c3545acc334c54c8b8ad96b3fcef524cd))))
(br 118
(br 166
(k 8 13 0x2266286f97617514a518574ab98a0a33144289b2f4574d50bd2955915715d28650862857d5d55c9b04d94a5e99a6784985642a659aea6897a1362a626cbd33419a599921fe17a284871261fe51953314eb0c506e8c957c284c561461c5d55f574226508a32a411e628dd2be33c2ea6790e0409365299a5e8d784b98a18a67c8f0a933c26c898b6aea2f6ac99157d5730c17aba8ba8574d55642264c4568bd2444c4eb61444c59d751752cea98fe3355f03ab0a054d8544c27d591d466abe0cd2044c4bd2141224f8ababa6a93617a17ad2857ca997a1166958544c2665ec9f60c21cb6817a67ab22a633c8b615750a104590a5d45d47f1fe5e9460852ee58dbd2eab38998618ab5eccd1412be5cc362af9572ce26d310793255d314cb)
(br 174
(k 8 14 0x1be0c3244b50a099e4a89c865a824d854cab8282bf9966a8aba8e898b9ab215766c6aace09b354b999a14728247cb52e655d755b466c2b27585e8cb66c66a8e61cb99575ec0b33fd671ab30c1c32e6d49fe58c19e5a8eb5b451c61b02ba8678c319b186ba8d556437c504c302d5530c2aa66aa6265831661aae32d4744c26c3554727e4e454ca39392d4ba99aaf824c9510e44c598a38ff28c51cac99e0bb94733ca9a3e15333d5733424cbb11337c13e4b8a38cd57c55c3fc679465e8988bba8e508ab851a82ce89986ea8ec09861fe5f428c6ac60d472a62be619d628e7faea16d66cd289cabe5cd5909f9fe3024e4c359c2fa27c7f825d9b5fd472e613651d5f13108b08b5fd6d1772e657c915051308d11621c21c2acff2043fca9889abe2aebb89b27ccd32cc5)
(br 182
(br 101
(k 8 13 0x1463fc55c5055344c2a6568bd2be55d3121423e58cab90e146619310ababe2aea9a265a84e42cc56aea428a993f11f5d5855643fc17566cc0a26a3866d1354c21cc313f30644ca9abeb38b38a38ab0baa8e4f853aa6898a38bcabe2eaa09866a82ad391361862ac51c9f93327cd52ea139234b533428217abe8b9916518cd9732be5045f45d55f51cb195721c13ea9855d4757c64cb1a828985d5132be12e302af9863367f8302a390e55d7d59c4e419951c9f2a6cd8a9ae628e11a9f86189f4e55f334c5)
(k 7 15 0xbd0bd0a19fe51ca99752cc6e8c10ba9432f455c57cac9572a624ca52ccd11390a3081334ff15f166a3953314eb0644d15d41820c551cb39aacc86aae22a46e8ee1ba0e217713e629a25188708f09f26ccd2f44e4ba8a1aae4982f4cd604c31be0b54c461861861a8217a17a61a86286ab8314c32825cca35d43045e8ab9aa5d49cab22ee54c28d43033a862be564a996628d1f0c6abe4d811aa39432cc4daae2be26cbd334cf))
(k 7 11 0x18b2f26145dd7d04d99e336de8a99d62ae61a8633634666d430cf5cd7b0d51862febc9430b328667abe2ee58c5dc5cd63314a18bb865ac61532fe65a26afa82057ccb66d591d69f857cd10ad8d4abe5e99e2a63525655f32c564a998a2ce56428c564c52f4c30afab617aa98674c317333d4317709f32c5dcc30cb54cc533539))))
(br 166
(br 106
(br 102
(k 7 12 0x5ac322d2aae2aec68ce9731332be30d590da15f32d476b4694186abb2228e30d591175d4c3863cd8b225d42fc674cf1dec6833d755b4645a55acbd0648bda26bc83bd570cf2d6bdaea31e18f45cb5aea336bd9950ab5e56d1752dac38ca85ed5f5658d52419e57833cb3156af8cb0acb1a15b2bc284cf5dcd316b3bc2ac2ad5926c1365dd6b61d5d)
(k 8 14 0x15d15727cbd863d475a4322c19691a62bab99561a212650d731571495ec5ed732cc2f4d333c0af1672f56921c2ceba8a39675a4c397e2eaab818d5755f674574c686795f1b3634caaf667d4917b2da2f662d5f32259d5756419eac85a55917555c875dcc30af8af8a1524525591590bd5d55718759cc358c27c58cb5b1e19e19d2455d57c21433c628ab986af8a99de2b25ac509a609632ab584299e18f58cabaa64d97e0d59860de24cd318a5face1b105918f2f42f4d1ae652575244ae8cfa6634a31e57d750bd644b3aae438558ab99e7ba62055b1e2bd690af5ec5ecdf14909155c274cf95715709f19c8d05898d2448b32c2442f4c32ec31aa49beaf85e8bf0ab93e6184f8af2ac27ca10bd17637d5f0df2cc54c619164d809127d5f156658618b4a8e578579be62828e63cbd2be438ab34d13))
(br 110
(k 7 13 0xc08cb0bf19aca9fe146334cf18130c1fe59cbf0a333c5ec3ad5f0a32ae4d8524cd50cb3986528116578bf14215e5e82fd6d204c318117a52865865ace30c2f4bf0a928cff0c32c41865f99e30257451c30d5d22c30c5f8ff15733c81334c5)
(br 98
(br 103
(k 7 13 0x1812fa146244ff2622fab187f90a55c2e67f8af9571465cd311575e4136c78c795b68cbb8adababe8988518ab63c8b5d433e36850aea588c2824cc30c32f458cb995e4586958b19f614bd8c5ad217b615731752f6bc94217745cc2afa116214d10afb02142ab97d0af5cd5d56467c5d4a3036b025d4a10a3574578ad9952c65e46945e5751865aca12ba0b316c2048515d28caf5ec13e5edc155ccd)
(k 8 15 0x4289b2fc2acaf4c4d309b2be13e6f834446ab227caf0af99615e69a260fe0532f45790e2be4997d3acc906694114e758b384f8baa265e85a4b39265f8598bf21427c898bf19a579a2173574cb09718728427ccb37cff0c91a61d66586488b9a65787799a2f4b115b1471753561a4eb17556d5f15618716d2fc23cb685895e69b565e85f4bf08f34cac856cbbaf6578af96715b5dd5d0b397e17e698af5a42d2ac8df19a508669592ee59ccb6742bc23c2f65e97e2f6579a606d2b62ea15f2fd851a4614a5284295870ee2ea589be0971beaf9960da574cd6042b65f98715e57c56ca38e09793566755f19b2bd7b15917d5b4af97727c57ccb55cc3))
(k 8 12 0x1421662f62f62bec691a67828da519e77a9217d2daa490214623c5086197734aa197a0af50c28cef3442ac5391715f156678519864d81532fcbd19269828d170ff27c1dc5197a54c54cc93bc0812bc5e9af17e69869850aaeaf98614657c558ef2d6286bc8a48bd0af14e5e48534cae99e0eb1f434c6455345c5ac3e94915f5e4ae99e2922f4102af99e294c326d750af22e324558cf13622e23432cff0d31491a65399e1a62ae678ab26c850ff0b593e4282b48515e64842962778166bda923444d83362a6c38d623d491a22bcef29595))))
(k 8 16 0x51ccf0cd2ac0ab59ccb19a22628cbd0c117a4a84d85e9525f8558559965049f98a19a28c2f4629d2679fe14228eb385e85e95e2844cc9cb3a6282843a8bd51d8103897a5b46296a0b551d570e9524c30c305f99615f244c38b6aaed08bb8bbaae3068f92611324d730b6a26b5a6216d55cb986756d5a559061ccd061b0e30ebaa62306b18b78df34689ad6175226b5b362da16360cb6ad612689abe0b5af63063a4674cd57d311832c6ca99217f5ac614cd9831a508d6157b0b199b234675836342f660cc35fd5f0af2be17b634d19860c3635632e667ab2a48ba855895077a66748ba97e2a67b8b599360d312c62be5ac196c68afb0e2bc930b9ad6bf8af96b5dd135041a657c57c5acac9564d8afb06988cd4fc5a45ec59d6d2ee2be2f6748bf2eaab98618a2de5a4ab9a62aeafa260cb5b45b55f2ee34647c33d7734ccd51cd5)))))
(br 110
(br 180
(br 162
(br 179
(k 8 15 0x3421930d117b5f4af23e55aee06996d17e7c85a9c2558559bec781c2ae86985a9932bcd15dc1b94cc6995e2da5ab1e5b82dc38ac09c212e6aa66068952708b56543365f8cb1aaae8df51c3d4658b706a9be2ec4995e2fc63c07124c379f207124cb106f3541267c96e30263cab2bc31e0de09363dc116a7c8a39aa5785797e28e6f90e69a2e05f9c258c37e7ab3e44cd10fa45cdb0b88dfafa604af33612e0bf38a69b02a38a3a3e23ea985f87c8bd916a3822d472245ec6f0b6a3e408a3aa66f8ae8df97647c6059f1815fd7730c3448b95d0439525b4a19b60932d4bf17d23a12628d7731c604638be96a18aae98637e66c22c658a19565898f37cff)
(br 109
(k 7 18 0x30ab598716b63c5ad3f0d2a7e67c5058f5cc30431ce11861c2b1afe31e2fc1915cd9b4fc31e67cd332eb5b16030513186bf8bfb2667c678bf51cc39731870e15fc5f99f5ac152b5867aa6c7869869854b1e31eb68b75cd3f6744fc14ebf853ae6a08b1b0e14eae8538e15ac214548bb1823e8bf9866282bacbaa631e54d7317f51d1f068a7e61d43)
(br 123
(k 6 11 0x26d472860ae9aabb86ab1e2fc8f96e04cd7731e578bf23e5b9561560b50bb5aca395e5b86a8bb2842745aada50cf904a8d12dc5ac5acb72a66385a97e708a98a385087d5ac7905095d2dc7096a50ccf)
(k 8 18 0x31ead857ad61a630261861a3ea388fac606999e708ff5cc37c6182bcc35dc58d170bb1be2b66999e0cb2a42d59327237cff0d30b69a6c08628438c32da699bea39620b75cca39533161fe30c5b95347c64c9c82dcc31a64b8af17637c1fe688b71422049d0e2942594b50708ff29a33c6b2a4674e28c7a9a16ab284eb2a8f84986796e3fd432c42a45b8b513916a618bb19e0e12f68f8b72fc95070b1e32a30270a8e28616a5099e18e14250cc31432ca5a9fe51b220c095a3046aa8e5fcc398b0e28cf2fe4fca166c58d770e09a5594285815ac5ac14745cd31fe1522d45d99e0b134c33d6337ca163c58c37c69b1ed7845d7730ea1a7a0d98cdacabf9fe031cab314ff1862f6678bfb5e34a5ed9f0ff19d33c6fb2e0c72845f96eb583265796e2820b72149c849952284b515b37c37c37ca90b72d56b33c2846284d9be7fb1e1be1be67aa619d56cc08c08699eab585f8cf63c32c7c8d519e30d7f51d13))))
(br 96
(k 7 12 0x60430ac09d61d63fc30c18aa39fec0aba27a0adb06618db3ac50c62c5fb0215d604db3fd650c51b62d44f4d50b514759c6a93d30d6d05f96757c9e9572a607bb4a5e822c6d8bd6147506f956428950df3554713d316b28a38df3151d)
(br 156
(k 8 13 0x3fd5d018645c9506449530cf917ad2a9ac08a18850851f42c4c5037c6d2c418e369421863ac950618da6288b90ac08b559432c8f9130ae9b67582f47c8b12d4c30c4abac2ada12a31e5a84289d0a91774cc58caf986d2a9a06196a306b999d62c44cc518933657c5ccb55b433a5cda55dd5d08b92a0c317a638da0b1a82c1863a2636c850c52eeae858d831774f461c33d630c55dd132d41b67589e99e2fc17ec195e3dc57cd362d653845dca6850cad9862ceaf8b3aa6498af95363c54c2dea19530ad57c4e986085534d136c30c56c285770c359c16ab296750c1866dabe63850cc308d156b39be7f82daad85dd3d2b6b295f2a65a8c293a17a548af94e1522d4d12dcf5)
(br 84
(br 122
(k 8 14 0x2ee16233eb3abe0f917a568688589be45d895b40b76257d15f45cdb0db6943fc458db67437c7fb2aa18468469a21be14e6d87596e32c69afa19659c7b8db2f42ceb6834c5badaceb2a0f92d5850b51be34d1d51c2c4654db0ce96228e6d96716e8ea7e1b60a12ce5ea8e1a611a2f4a156c6c4588c90d28ff2d450d172f4711177147145a90a9e83fcb58fa1fe4588f94e19131d17051caf1fe9985381a4a73fd8713d15f2ed170db05f15e4a9a2ea83fc1bce11266381f4c72dc6d83e9961b6698558c91b65d85b85b8bb3246d9a24285888537d4d)
(k 8 15 0x22618315736ceb19e1d657b2a1d6bb851caf8cd94736ceb6042f56d1831b618a2d547089b2aa09fe2fa2f4504a38c5ada605851472eed284a94704fcc72147d04aae64fd8b14759c2ceab96aca9c209f98e2fcb39c237c0cf3e4b3a26578639fe17e50c50cc90b736c37ec8b167586d83e59514267847cc715717734a26cc733c5f8679a517e698558b717731caf3842fc648ca97d1426d8d28caaba5b9d64a86d832d953fc1b6759675b45782ecf92ce8998aa6830ab394305e8956942d585284e10bd0ff50c615675b41d6384956053d050513146226c28ca87d185504db6742bec293d1835358b09e99d504a11951be4f4a6b4a0ab37d670714a11db6754119d10ab584282bd472ae54c9f94d674c596765495050b4a4fc9e8b098b654655672d45ac1cc214cb50432ca39be19e2ac499732d4ab8a08df54c51c7f8ab0b559c51cdb4fc1bf6542fda529ca088b1be59d4d3151d))
(br 78
(br 122
(k 7 12 0x2dc35469ace1b68fa8e16751d5f08fa8eab899899acea983e4d6ace3dc3e4b10709866d83fd9f1ee1626d8b5345430f70591f25b5670d136c3445885d9f23885d8db2b422d9d19d19d57c9506f96216232c34a249a2ce86f8e21a656a8ebe830cd2afa624355c50df15b2845a8a39672541a4588d5147255436b41c2705891b53d)
(k 8 13 0xbb1be1a4648d69c23e405098675830d133e4950950c50952ad331a20af2548f986708408f95b5a50af0c35b430cbb1be6a8898e106195e1866942dcc738425c1c28f9867592a1c20ff2bc204b70db2fceb0bb9fe23e7096731c850c32ec354df06945d8c36b46f9020e22ecf9181384c565444c19d2dceb0b718a6db2a06d98a2dceb60451c1d4eb5b40cb11ab68b5654192a39413122d58514d27e5b844c60d1f2e6408c9314ff06298506da3ecaa822ee5b4624bba3e1b659c89b3aa39571c532a28e62b0217b6554d30c5dc254255672da15e2ce4a8ff6759509face31651ca12a6316675416142dc7f86d9d61d6518c30952bcc518522615e7b85dcb395e4fcc73540c21e4931672bc5dca12d4e15741aa18b34c5ab1e708b386a88bb0a65ada0e169412a709aaab82fc579861476b5856053d))
(k 8 15 0xa0858b267087586cd772de70a860b6a8251d131d618b18a898bf16d59cff1730c58875cd410c51c562d650cf17ea995706251355c2f57732aa39c2ae8c79571aa30c2f46aace2aea185e8a196f594285a505dd671425e8b58a15955d0bf1671858f3853d0b0ac65b4314c6abe34a24d3f0c51834fcb3ab618a34a644a112e37c65463c9708118ad28b39be6585097aa38e28326b1a82ca9a50b6a82adae62beb285bc62a8e28e1f289b4a59d570df54c2b6d28354a163cab87095b594b3a7a8e834cf90b7a7a4fc254509f25b81e4ad30c0de1ccc305b8c310e1cc9511d214d318e70850c710ff16e59d3d1470b6a864b850a7a27a5db125e815f5f47fa8632a9f8e20df2b69e861aae54c0ff28eb79861566f82556f2dc37cbb50d892c4f5))))))
(br 175
(br 156
(br 178
(k 8 15 0x17f18f32e61d6318d332574c3aee16a31a4997b62c1fe62c3fc70ac63d461d6d2d41ea698c35ec15d3849319a19a30cff31c36237cff15d24ceb0eb0eb5745fdb136dbb11f05a9c23ac3acc362c24c7582ba635a930cff18d0c721475863863926126698499862b65f96a7086f8c3604e91a9050afeb18758e162c504c3ada6d8c39ea19d18f50c2d58b2dc67850cc3142286d9869cc358cff18d5f445c619b666b5a0cd30c608df0bf0670673fc4b8f52c6618619761421dcdf2d4384704bf9fe30eb68ce9870ae9fe748c399abb96331c37c56c5a8ad98e61af610a0db2158d0638bd12a61b620bd30cb51be316ae9d6c1818ebb9c230e37c5a9ea30eb686997b62c0ab5ed83050986638c196a18637d433fd67)
(k 7 12 0xa18638619d6528a18cd05a99a19a63b0e0c7186a19b67a850cf569430cc505ccb562cbb9630498ff1865fada0a136c5b85a98b384bb9630bd30cc50db3355d2fa14a1c20c196738493294294c331c6682a4db19a1262f48f8a1254eb15d0ae9d670875ac61d6b683c98615331c5cd5d334c517b18e176214950a995218e429b62f61bec0863b0e6683f8eb1672ec1a25b8db33414a3c8cd31d8d3d54d))
(br 174
(k 8 15 0x5b4608b696a1922cac082f45bb025b4bf0a9ada30ac08629732a6615a72ca6d85086d93a2d4e93ac314608282b998e13a758be9526d89f860b527487496a2e631c5aace2ce5b45b5492ca1d65941266298ec0b067f80ff31c31d772546a95631418e6d96730c29ab38d32dc153254b73ac0e95057303fd413a4c19675945cd532ae0d355d470e9524b51490a112a2fc31d676142fcb396a549c21525ec314549d630232d472ca2d462c498db06258b2da5a94d18261aae0ceb0a75aa60629d665809333c699c25b4b50629522d4eb0cb2ed730cc9b138565505130d4ae60a162c2acce99b2eeb998a075b52b9aca1c230c6786dacac0830c16ed4acab19812daa48bbaa62ca9f85b96a35215744c6a47499d3326198a1865c4b551ccd)
(br 198
(k 7 13 0x16a354a1ada3021fe8b8b6a7e2866faca1860d518f2558317e061ac64a9d28e86fb0230eb6a9260845c7494a2dcb08568bea927a8c78d8b4a3d46f88f8529d2b186046f9636c46ad1750cab8a18529bea98b687f9be9faca18722e429810c30d8aca5b8594b761c2dc46ad60b5a3e619c223e688c09424a87f8a11562c46d86396e7a8d48186cf9c961c8ba9234a47cd1149604a5534cd)
(k 8 15 0x33c6f85298e18e8baca51c1beb2a7e16e2ae50cad1622a4b28b2a7eb682863a51d694b6a9214207092a6194331c30c2dc4a81f4c326cc71422c431ca93d42866398a12a50c45d7b5942941627ab823826d95319e0cf3e44a98a30eb2aae14912a61825cc32a6c39d6a6836219745cb398e3ac6fa86b286153f143594ab9535b42d6b6a8e1d2695493040cd4754930a2860f558c5bd4905398118e2dd4305da86b1a2e1b158cc097b37c67587181292a986cd874fccd5942867a8a198e1573d59d0c290a19ab28ed1aa608a49651434fcb55b599))))
(br 185
(br 162
(br 127
(k 8 16 0xcb0a347c58d43644314658a144c21424d1f2fc748ae97b1b12ba65ace09365ca18769462ce0e1274ab16750c384a33a424c51996049bb65acdfacecf991042ace0cbae25ad670f52d6be9525b432e5edbf2e22eed2abacd8be8beaba16364c3a55d384574b71c95b41428999116d28c6d8d9ac654a821935ac5381e4c557444c64d670e13a4b5594c70d1163286594628d11626d856d9d23e5f85795d02ca709265a98e2fce93ac33c5dcab1672dc38428ce90e159cb6943074967594be9b12da628569525a82d4ab61c156579430ab191534a90bf196468358cb2dcd10db2b665c0b544ccf95667ad6056d772ac5298e18a5f8b703d98e51a661630a95359f16e0db534c511f286c894e66858d7d11363c5c456d8f67c67d6b19f5dc5dc55831ecb952314db17e1526597b59c59cae96b594c1)
(br 109
(k 7 16 0xc58bf3855d0ed11f0c8952539d623e6887699562c314768bf21c384384eb316aeaaecd8bfac627e44c654c3b22b28ca9650639da1a28f95d66c10e6997eb38314ce8e11d2bf83a4bf1570e15fd916fc5fccf0c0863952d984399a8f96754c59c6559f07f19d2a444c4398abf85b862b2a1a631ce10bb5fd3f17f2261a6cf99eb58a08b28cf9655056d07b8a919a67ac617e6442a51354c1a643869a2614d34d9f1eeb588f99759d8f)
(br 103
(k 8 13 0x5498f50476870a3e1523459d15762c5dcc7a86102668574d31410855acaf0e11a6518bb045ad6668698ed644e90bb14635e49829ab5b4ac7824caf18f62c19a558a33a45ac215410932d4a1384bd8ce97f19d63c63cbb98b1f56d037e42aee2ecd150cf70d30e924c694b6a861daad82f6518d319aadb1e18f17669c768f616d2edb30c514e16a50c54b1e49ac6031d95214578d296a34a548cd1a6abb3632e33a2a56d16d34c2d4cd0f73456b67c16ab5862ada2c6548cb96d54c0932bc2d4a32dc4e4c50ad90a698614b5142282579520a32d4cd15b2da34cbb63d13)
(k 8 17 0x44c10e3a4d367c3843ae749a65783e4709972bd670af3dc6440fe274e13a42d6354e919f34cc88b58d50cbad6698a559c34c384be8d33a55b16b2ec59ccb2bc1c259caf3dc34d1f5dc34c59c73c6684990a64c1a53e4855ac5ac7c952698b5976578f763c18e266669c25f812a344f71332c615b6fd910bb126b595ebb8c5836ecb8638bb18134cd5aeedf8698b59952babb8b5b7ed795e1a68f8bf59c3dc39e33a68ace32a4cd91326578664c98498633dc79cdb99344caf1132fd6b63cb70628699d25f87087097ec89670639c21c269a3e16e59c3acbf2261b361d9163d53))))
(br 156
(k 8 14 0x62ada4fc38415e45c5b4c719e70aca3354316506d88999e6cd65505631650eb113594b71971c25b4cf56c58c898898db336b685f4bf9c20f7384b707b96e5f4af5dc0bb9c2694b70db5b5833ac2dc6799aae865c63cd9aca2ba67a26605530c52da59431c18eb29a50d4acec2863b3ebb87b99e54c28cc699f18e604b19b6708c785954118a33e634bdb1e0a318e634b719aae99e59d1315d0b2a7e16e58d8f36cbb9533ad4d08faee31e6d857859d8936c36ccd0f90cd30abb8c6b065ba9a0db61d6516554cf5)
(br 174
(br 112
(k 8 16 0x12a655c50558af3347249d302332b19d21d26a8a1028cc399a7f8344af0950a116b354af31c2bcc50254c73fca90cb08518a558429462bccd5dc14612a54ace5f831d130a3334cf5341b6a6aae126254628bf0bf62c314c5b0611758ce919928412ace83fcc715e748ce96e0b734d8b057b623a5850b73541262ac7f9d2284b50eb18e6293a0c572435ac596ab68da96d0c7033c6db9242b3a62c5ab2a142255852a54116d31618e0b69d6c1a82594db19b306594ff0ff0db62cb6ad69f8bb8654d68febf85dccd534b785a94d2fd53)
(k 7 14 0x19e19e0cab2e5a8a9505130b70db335630c58c516aa086d99ab68d38a6b2e5b435e62c27ecab2e5b9811411dab6b06146bb8a6aa6758c19650952ca668b2a7e1522ca152bb99a4fcc52920cb31c504b506d8c73146096516ad49811950810eb1965b85599ea69490cf234cd089983654b38b515b29266952cb836d410db62c6293f5b430e19ab3a9a292b299b5ecff))
(k 8 16 0x16b6154900a750d955251d1531535ac5ad3319e30e156bb89996e1fe2dd6b08fad66d8cf69454cb59ea15e2dc5ad3f16b36c26662853a867f84a85b9f28f8b59772ae67b2a1fe0ab3fd9133e2fc34ccf45d4d33447c4fca198a0698b73d56b18a1fe998a194d45ccd5b42868e850c56ca9b3ab6874a3a11f2de4fcc78bda2ea185a9172d6a4953594cd6642861fe50d652a61b63ac594ff3025b5493041a22d4b6a8654c1d21d2ca8b5474b6a923061fe5ad3f2c618e63c458db0db45d432a6b285591728614e45cdb0c18bf1633fcd10c19a29f85dc954cc4cd170af27eb5868a3e5b85ac5585b97722eb39f227e6d9a60ab16e12a6884aad6d286d8b397e1565acaf0c092a7f84a8a547d952ca7086956b04ab1647ca1b2a1b358d6533d4d3358d))))
(br 160
(br 156
(k 8 16 0xb185498a17a5a88f85dda91d658c36d6d0a318e274578b5384c50c31fe384898b7b1617a47d7707faeeceb0aae85dcc518713f051ab68f98b5b4a983fd77575850c558d4d05f858c9531c18e4a9467086f8bb058986758c75b42c458d1331431a52858c75b062c689ada06189318e2ad771fe7485fac618e5dcc7a2622e2c6618c396ec185f99e7096a16333c6d8c19631630b761c58d7731c50cbbb1a1562c65b8cf2d4e10bb97f44c5a8b196e2c644caf16328c0e156cb52fcff0ff13f2de6d9d642aca0af2babb867cbbada2dac383a4c799f5dd852fead87f98f594352b296d3220c55b57d58d45)
(br 162
(k 8 14 0x3857f2eeae97172434d650ad39231436cc8a3eb6847cf70b733a32654d1f5b42bc528ad384611712ca5dc63c62d655ac18ab28c89c2b1b322ee0af3a469afa18ab19710255b117734ce90388996c4c516b1d2c585f5c1645650574b70f7614a1165314cb19118b7256d1911915b4a98adaee5c456d650a9b2e34d5d47cb515307f8f75dc3a46d8ce9c2bf8cd9a12eeb6aba1d233a1fe384e95f4b682eee4adacf87096d2eec8ab619d0b6b1ecf8c7a2615d674f72bd6b0c52dab193a17714d33e2da898bf56caeb3a2ba58c45cbf62c6286454d2e26146459d16336ca1016eb1b225088987f8ab19eb698a36ccb03857d19f326b6ab65746455347ca9)
(k 8 11 0x6a8625b1715a90d318e18e629c20c52926a91f5b447c5b5a91c20af3843fc898e16a5b161433a898758ff6243acd31ad18b23e315c95b418e748c517f19618e3dc31ce92bd9d3859514911f1891f4b71a60bf47ca4ada0711f4b698a30e25462855b620c73fc3fcbb9636c4e90bb9d25b424c21cc362c1c42ad6b16eb297a2c6a48e49427096a13d3fc33a5b8ff5b433a658c297a2845b45e98a8984a8a496a614c5862c0cf5dc3257f725952159d384a9)))
(br 195
(br 156
(k 8 16 0xc553458d7d0e161454cc7963177186ada8a57427e2a65f91315b29a2eec29453fc5fc18e5b9fe61b0249818e34da530a18e2fcb538433aa695d058d7731d850bf2d4ff15d0ff17e5a8a9b0a534c32f416e52855858cf92dccd0bf16e27e669b61a636d1302d4a5145284df069a8a126b197e5bcc30295532fc31cb71170b554cd30b1aba6d8b7822cb5146334bf30ce10db1670bd44cb198e30c18e4294637c56ca29820b69562dcc716717e2dc5197a30cb51450e92ce5a82dd5b2c6306b398e4983357b08996a708b7284ff5942ca384a29b615d56cb2977177534a29862b616558c5f8b524c2fca31b630cff47c56c30d6715b03fc6face47d5b60ccd8adb1e18ebbada17f31d5330a0c35dc2ce6faa6a28c5861af62b6bb87f88f98636d630518c73fccd98359ca9a9a0a530c14a2acb50c737c37c2849b30cff0c354c2de54cd336c2ce5bc9f9532d4b7594f5)
(br 162
(br 127
(k 7 12 0xa494216eb298f0c73a40f96c56531417e588c347d63163322bb89e8c09770930ab44d6531c6f8a4849aca47cbf0e91132dc26c5b9422ca62862a3e5dcc356c0c759431c5b942898bf19f3a42347a8a130c44cdb08998e2265b8db17e30d3d5ac12644c3156531c6f8bf1133265b8cb9462da18124cb730c44c6acc35ed67)
(k 8 14 0x44c5b8bb0cd16e1c22dd3d0b759cc79a61a667cdf0b70ab52427a44cb724cbf1670a11673d42ec7737c34c24d5d09d604668df2fcc35ac30c1c2604932fc3843785497e5581ee7a9656cc0cd5959730cdf1652ce314b70b28c512659cbf156c7aa60c507f1531cc302709263344d9a60b524cc32fc0d6558d31761560a126cd3176588589862fc1432ad972b62941363b986669be8b8b38c11630bb5ac315531fc0de639c22d61762dd632ce12654d810e952434c1d653917186628e104e9a62a4d2b7eab97e19b50cc98abb661670a74f4d35ad3f05fb5617e498bb1eec78eb861ada5c4d39432ce63d1f36c0cd322538f747d77))
(br 174
(k 7 16 0x47c2f4ff07083a56b30c6d85096eb186a91f5b43343065ad951ad58c9530a7fa92312614654c2a9ac088faee0cd0b538475858ccd3fd49302b28b58b5a9a45cbbaae1c265416ecc99a0b29d62dc7f850986b79676ac3ac58c2dca130c7fa920e145cb597755c312ca870989595814f4156698db19a3ac2da604eb60c6042ce49b1216a1d6c0aca306234a33fd3f05a9132c6b28bfaae1892fca68df60553)
(k 8 15 0xabada4f44744753f1833fc2dcc309b1d6a9aca1612b68e953089ad659cb18758e954cbba7a1d66c49facac285b9610db1feb6836d6d50c12a294655431952dd1d2daa487c862ada58447ccaac61febb8caad61b645d571ab59437d530b2a7e3fc5b8bb8ff30c214bf28d4d143061aaeca862cb392ab28589ea2ae594a54f4cd11d0ff3341b6668668ff4fd6d11d18630222e3fc5b9530d33a5651ea66866aae9e86151d0ce85b8ff5ed650e92caca8ca9655f43a53d0b5acab68b69ea66a92cc82ee6193f5b431e5e830da555d3d0b70b7b4a6145ba3a2c67f86aadaa48136c184d8b758d491835b4ab9535945840a5475631612c6caa923d45dc8b852852a3e6187096336c156bd9fe1633d45ad3f2dd4d0469ea5256d1631614fc2de618db16ea48a6aae54d653358d))))
(br 162
(br 105
(k 8 17 0x1770b756c4f56b0c32d6575470bb9c22ee2d67c96e33a605470cd97b2ad1702748310e668732722ecc359caf00e9334af30cc8a8e15e8b8db55c2baa3845c3a42bd3d30d575acbb82d65b8705812f68b87caee5785745aa8e0e2bb84ea2e708498e4824cf513ac08a399a2d650cbb17e57986b3b5e09345c5b82ee55a661566887c88e9a22644e4b52dc04cb16b39f22cebb8b3aca8b95e36d8f03e4931670a95acab08712626455a2e22e5dc29aa388bada5dc51c53ad6668730932ecc32bc5245ad570c50f96756d0439f2087334549c224c6dace5fb3e2d6156b38438e951c59cb114716b28e7c8a39022d63b9866f81a25786899f2ad770ad9572ce574c351c2d4618344cd12e575472dc30cab96d2ba594db47c2ecad861ad610221c19d6b157534534aba2e1125399a4e45b4b58a72a433455ca92725a834abb9d2ae8594aeaf61022a55b0a90813356b37ccf)
(br 161
(k 7 14 0x1c9302c7818e33cc88f50b547da35dc334bba2e0af45d8f09eb1e6faca0db19e3e58f2ca6bc63d1f11f0bb186d7aeeb182acf50618d89ea594c70618c73d4df3fc2ac7f8db63c1865586fa2e66c6544e4c33fc3fd8f2bd671af0c766c3448b95e0a9694cf0cf63d57)
(br 189
(k 7 16 0x2666bcb591f0af031c7b95e99aee5582ad331332dc2bca351c2fc2fccb0cd37d170cf95628c5dc6558f58cb38b399b44cff05f9af58c8999e2ae16367c314bf2d619f30a62cce8cd3229995b5dc10628c5f99a25caea8e5785dc5dd674cdaf0b5ace56c08d59d9f51cdf0578df66c19a3048d12a28cab066956628971672fc749fe0f215656cb195717e668b533cc3)
(br 182
(k 7 13 0x594605470559be1567f91317e6455b2ae0cf95e33ec0a8e594bf87a96558c45c61aaec586199f31633a999935dc56c6587c8a397f30caf0bf55c67d771ab2ae6059b1391996756531466cb58df070d6b67c5acff17e37cc311758c17e5fc6f9865dd3359c34633cb514715b2c6d19861522ae6d9673b51f)
(br 112
(k 7 13 0x19e508bf23e668a68c79c16748f88fb26c885a8bf0cd30ce956c31cc08578e62a431c5349995e33c5f99ab5831c5a88f8830872fccd30c54aae15e31e9985782bccd30c51b8618615e13a9986197e28ccd705670a48bbb82668d19ee0d7aae19b292e1afe618c0aee15ec99d20bf16530257986b3aba2ee67c2fd7f0a69522ce29a5f99a4e58f0b131e186bba3e1911f27f85788f96ebb8638cd16a678c36bd63)
(k 8 13 0x55cbf8cf8c7afeb182727cafeb286185f8c0986748ab98f44c44c9756c27abb8c295b63c63cbbb3a30219ec796562c56d1f062cc32eeab833d575ac47cc788f98f6a56316331618f62da95945dcb5b3a11f58c58d7f2ee5ad850c30ff34e63cbb9d22fe55cc7a26ad98ad2819aad96b2ac3fcb10c759c32c6396724c24cdb15b2ce518ad8a333c5dc5dc2bd6b2aecd82725786fa26cdace05793333459ca97045dcae96528cab1470c31beb38ff0ff36c9731456c4cd77055aee5acff1476bc2d63fd1319d4cd67032c8995eb395b63c28c51d1333c59d1f2dd97))))))
(br 156
(k 7 12 0x57b1e30263d770c723e1fe47cc331e18b63c4f42ec66b1ebba2e0ab0c334da35bc3fc3fc67b1e5bcdf594332b699f0d59b15958159c27a7f86faca2ca8b8b298631e67ac618a0c7226cface1773165b5675ec09562cd784aa3e5b5a518f2ce47d8518f18f2eec298ab1a9a1ab59d5d)
(br 174
(k 7 13 0x3522ce62862aae1a618ad4a3e38459c5dcc5aae1973146997747ccd0c52a42ae5dcc50c565d810335571af3162f5a969432c1e4cc8a955c32cbb9826281527598a3351f0758a90e93345dcc1315811332f60c56a4c599523e758e16154703fd1f0e12f6748a9654152cab0aa480fa7f8619772c23a5950c32ae898b099aa38a3816f2f4254bf18b2bdab05fa262de2bc5f9d2aba8e619c25a965)
(br 198
(k 7 11 0x5a89e89e96a1ea19e5ac30d171b69e99aab827a5a87f96f0eb63c5bd8111737d65304584a489e8c7ac24a859d9b0db63c3045591622e4aaca2921615c53d149594595992947a99aa18b088faee23e322bbac61c233c254d355c2f64a8a559d4d)
(k 8 21 0x362b7a7a4a853561286284b6834d4d28623aa48ad88f9572d6a68a1ac27093d05259d01f4b71567c8c32bc3e58b2861c2508ad96b47d4d69415b3e4b0a9a50cc5254694a394927a1d22849b045a9a708a698a5b45c4b08a6a923e5432941621f244ada0f950c1127c96e34d4d14d524f5334254368cd060b1e2ce0bd3056f0d333c2ad1f30c304df50d650b093d0ad3d432a2ad7705595e7c85b8b10a1aee649eaa68b086f8b1534a533451c56c33d6d16d50c53467ac26698a5485dc50d4908f9f21a47098a0a316b2dcaf17e2d68f847cf91c26292aa6850da50a92953d0b695a7a93a0ed3045a859c45c33ca53a4cd1522d53d19d27a2d460825cab828da316f6c4ab12a2ee37d9d0bd9568b845caf304cd5954305ec352b79fe5b56532a3d4cd52599))))))))))
(br 160
(br 162
(br 118
(k 7 15 0x29a54c5345aac65499e2c65d8d50db17932eba98a19e0c53a4c715225c4e45b5751c23a46a8384ff31cb516d0cb859ada166ba88998a678539aa5a8eb07f9d26390a2da16d2ec9716331cdb06d98a0c51c2678b72d42d66ccdb2eca15cc2ec2ea4b8bb142518b995344c0b9afeae8c7ac68986295318f2a6b6aea5a837d5318f58cdb32c0c73a55b0629d2a9828d6d5d40732ad5336d1f)
(br 142
(k 7 12 0x1633545a83a4254e12145a9a60db34cc50709a6548bb0628b59c2b4869870a8ec795d1911c2b185e4c88bf384314c78b597734ce956caf0e904b8a136ceb0cf15e0b33dd5d1912d4c98a938415eae8eb12e2d663cbb8a11d21d26797618a549de2ba31e508778db5ac67d7715d54c384b718f33cd35cc19361553077aa6ba9711691c25c57f17f32e5dd5d0bfaa6b98628e158c2fc2859156ccb)
(br 98
(br 116
(k 7 12 0x9d5cc0971a63c8b55f413a63c25c795f412e34d7d674af09c8e12741933fc9d6b464d7d5cc5f57956c19ebe85a95eb181b65d8b55f5650a3b2a1933fc17ece9aa33c65cdb5cc66cb59770d8a8e5cd1f5f418e7088b2bc17f3fcb5b5216a5f5b15955d)
(k 8 14 0xbf83ad5b0d35958f28e54c21475ac61de2ba708aeaa633d730a122e0c5a8e8f96530cdf14d16317d2d4e10a137c14756cdf0df5acd30778e15ac3fc5785a9c230c51cdf56c63d632fd9f0c39be1875ad6503fc534b699eb595337d8f2e63e51315328e1935b4ff16e2a632e4383aada15328e618a50c33549708719e698a684bada32ebe86e56d2d4664a12c451ca997e6f8a981bec7aa65dccb15315363d7316b594ef5d417f30eb28cbb1eb18bfaa6186a38352b197f2148f97e0851de5d8428bf98f25ceb5cc2145ccc794725c2145f97617e638f22ca0b95ac8523e31cab16d30e4fc1727c97d5cc54d1f34c19330e2d2c7b0a2eabc97f54c2ed6b0a9a3eae8c397f27eb2867c5acd9b0e65d4d2fa1d6ae8534bb1d62989c932b983fcbcb0e176c78c7ae665d63284db))
(k 8 15 0x8330e28e47c33cf7176574bf0a390a23e2bcdf32655854cbf1ee4b8658af3e42fc5ad650ba863cdb47d530af5ac5b5652b66f95d1530ce95e5cd5d2ca749a62b65ac15ecfada33a19ec7a261962ac678cead6196a391f3dc8d0c396b0af0af5ad9717751c5b42bc971762ee5b4a396b6958f0972ba8f9ee5b8b18469a62745a85b85098e1472bcbf0f71851a2b696a2da6990a18e15a5b4b164c0b5b3aa395e28e56ca9850ac6c78c8aca6f8664a10bf050ad657b3a1851c96756b28e74aba708ba9331ee172244d317f18e2a6699961a65dc48aca22e34caf14d2da2ee638284f75744b8d35ccef))))
(br 156
(k 7 12 0xad8c7ac615b33d1337c778284b19b65f433c2ad9f15f36c594c28ab60c36cbf31c60c5f95e70830cbaabe27e1796a55f31e6d81fcdb2dceb0eb15d58c60c7f9562babe8314c58b72be758c31fe2ad750558bf9d62eccb19e17518a5594614a0c517a7592e6dada23e1c2b985bcc3322b6818628d6d33c33cbd028d6d1723f88f9362dc2e4c532d752d4ed)
(br 174
(br 90
(br 158
(k 6 11 0x17ea983067096e30c76ade075aee30cb6861b16708bb98b0e15b4d351c3a434ceb0ff2d62b42ada916b5a45acd49aa2fe5acb7b6270aca0b33ac768b7a6265844cb19aa28e5bc2feb6ad62d6b19c23a432456d473ad49)
(k 8 13 0x30c63b06708cf0bb97f44ccb057cc532c39265adaba83898509b09f2bebb98e748614bd28415f1c54c42fa4998a284cf44c0a157c62a26658126708b931ce9067ada57d755cc5b43fc32d6d5d40df3153106953157cc73a51f0e116d1daba8618a3aee2d612634cc70c91da24cc316b3853115f58ce917315658c2a65ba62262b69ee0b68c3acabfad62e61c267aee1c230eb5abe1d23dd470ab1ee1eec396e37c76a266a8a38af9963b4384bf02bceb0c53b54744c38476b061892daa39830cb5dc51cb72a67b8af8284cf0c532ced0eb60c5b5750d53dc33c6c462d616b418a678ca9c52145e8d49428985fb0670ae62fa2dca3861d5f2d6898618a11d618e6ab062266f8c38b719e34a624b68b351cf75251d))
(br 72
(k 8 12 0xc30ff3ac284cf16e2ca2dc658a136c5cce115f1b638458c5dc5ad8b34c6145d56d3ac4c4ef4f4bd0cb1de36c1662e6c58a1254e10850e1255950d30eb2f425ccb1c22e66d8c49426285cc3421a6a3b56758db2f5754742262ac13d674ab142b59c20a10c595e2d6b7a7a70850aea698bb13136c60cce861d6516d26214289b3ab58cea8e11326250898b3a6d898a3e6f9aa0429666591f07090a5e8624eb28460c36cbb25431c30c6397a33a5583a99616d25d1f075b0a674a15d427c4991f0c736c5e84f88990e2dc2dd751b66583ad8533a1d68f973284c5063ae60c331d1f354ed)
(br 84
(k 7 13 0x2ea2eab983ad752263bc284db04b91f5b4614a13b4c50639da4a8898ed1de36c7095a075a623b48998a5e83a8518e12142c2648d31316142dc429b61855d4a12f44a8c18db3141427683bcc93dc10a7b9c2177614ba9d61da10a6d98ab98342c290a0c7384950eb2f549474262050b12708779a63a97a17a2e45690a2553d)
(k 8 12 0x17e384688af8e136c1567098e34c47cce9be07597a3456d172172384950899962621d27f98e1732ace111f37c5d4eb614ed17530a2cc5083dc951d22daba97a0db3066598a30a30a3ace10e131444c284e934c57d755cc0e13a4254bd0793243a5b16141b651c699c234464b2aa4a3a0c93ac748e10758ea69831c184d3384950db1d2baa7a23a1beaf96d16e1427082bce12263a4d30bd05dd3d384384f76742da5b8e11a636d735a40af2dcf71c21d26982bc708a1674df4cc27a11f112989d23dc9b0e92bc2dcbba261da618306559492e6b581e56b2842849f95f2dce131cd5))))
(br 180
(br 142
(k 8 16 0x2bce125434c3bc709921de18f2bcb99c24a8214bf27a36c7b97ac287086d90ad2819d2626586594275851ceb34c37a758759ee6d97a2e64a8df5d43ac3bc5899622632cd30b98733acdb0648db32cdf3142e25b85097a126306b78ca9522e634a5494212a214b9859ade5789e96d2f4e105097a0a397a4381bcbd24c7f82a4c52c45b99615b2f4b99c20a92be658b318a34a5e973324eb02a57932c32cad0d55b416230ccb314df2d41532beba8142a397a54cad96f61432cb50b7314eb17918a5fcaf9be3541aa5e8c186997a2b650b0a708c986dade2ea64c628b699f306b785bd53614eb16f3dd730c905f97a36c31432d5f324314658b534ceb05e4c932cdf0599be254698db3542842f44a8c2942698c29961a6578509ee1a65a8648d337ce163c9d)
(k 7 12 0x1762a434cb91de0a118632c6495219230c594db694eb0a113f65432d6d13f244df031cdb12a508ab38430c63cdf0579be709aa15216d2a4eb2f415e709850f714730a594eb06149d184e12f42fc698b29921930ab5bd650d30cf1a6b7b1e13656cc78a12a4e116305997a709aa1853841c234ca163c56c106c793e28e5995e32cdf2d53d))
(br 84
(k 8 15 0xa10a1324eb1b61162c6509be1d6be828cdb3e42d45b45b4b530c57c57c33c5cac60c516a678bb19236d132858f0648b9284eb1132c61927597a17658c19e89ada16a33eb68c71a27f86d9d6b99da0ff33c3fcdf1921532c650ceb2da4c4bd4f41be658658a1093254ef1731962945a9d61be146b98579d60a32ccbc8db1793bccb34428433a4c4cb09730c2fcc71530cb57ca10b519616a509a6758cf0eb1426d8778eb1427b97a17616a16aaf99e0c93ac5a86155f33ca13b51d)
(k 8 14 0xb72da37c5c45ea866a8649433ac69858c6c56550ce90b997717aa183268f9961965e8dc9f2b68648912dc18667861996065ada619221963a4a5065b3e5c865aee18a5fceb0df2da1852945fd6d17217667c6fb1e6585cae689abe1462ee7584b8659be89aa61be0b69660f2bcabe2dc5b4cc8b69f2629960cf5b4af824cc52e57358ced0bb16e0a195f254a996d33d73043abe284bc9961921925e8214bd34c3457315f1a52dcc99967582dcd53dc1a2658b68cb75432c8537d1d))))))
(br 105
(br 180
(br 122
(br 90
(k 8 13 0x2d6ba96751c0a9625470a39524e45b48563caf96b3842eeba8b3aa66483e5750bd27a63d9319359c2ea59d8f54c59c4749517aaf92617d2542ee51cf918754c54c4aa3aba8b394628e57d131135ac2d6a3a7a5b82eaafa862ee54d39064d8f59cbe87caa65ad4516712a11e5e91d51c474b597731e57ca2a262ce56c5d42dd8951d3d2ac4f4399673120e254859d6f2b43e42f4a95d409559c438b757ca28baa7a5acbb08708759c9e9be16f2dc5d55f4e4c3)
(br 156
(k 7 12 0x2f437c499c2a983858f17a56459ca685eaea1672a6c79a210aac8a75dc3e55f2ac14d2be7c88d3445bc53aa65b84f48faee13d5dd6f0bd2b21364eabe6184e8539721be6285395a0a92b44e8b7aa615aaf9860a990aa689d3442be619532f4db)
(br 162
(k 7 14 0xa9810a59a8e6a828e6a98f2bc1666a828e4d9664e8a937c538519a25585dcd11aa2a651ca715927ab59260df14ea38b3aa609d5d56b0519a2152539267c867c9fad654ca385d56728e32ea9861dc313f32ebaad632e3e4b585d9aa594a3843aa6c79be2ea2ea54c9d29a689b627e11a6896e0871b65496716b18116737d4714d176bbb3e0d50ad1bd471a52ea605772bc59c37ccbaa60db1812556751c2557747cc3)
(br 78
(k 8 12 0x33e15930d77074cdb0c359d7d0df5d433ebe9a2af85bc53a621b66f97554c5d41bea995624c6196b4cc16b56437d8f0d52daaf9b61aa5ba7e1aa65430c5bb0a5646f86884a98621c1863459d564384568d144d7d0d2af20bcb3e8fafa0df1c4c78a7614db099ace1868987c94e19f59cdf1950618c2d197914e6d8ce8ce9b6624d15b41865e8618619be6d8b70bd19f30c2f4d11be7c826c9732637c33e7c90a10abb9aabaa8e09516b2bc5481b4715bc18e3888f2f46a98605c9b6a38a937d3d)
(k 7 13 0x29c93059d5323a5dc930ba93d29d4714d0d154cab3242ac1475346d10e1a249ace11a9e9c20ab16d21c5393d1b41c26fa3a23a54cad14d344db0b7a8e30ea68baa7e4f4234d12dc28c28d752f45b411347418a89ada2484a96722656a8e16d59d430af23e1b60f236d1f12a2bc550a31b61b659d5f15e2ce36cdf1b54d06d14329a568a3a3a1b65e8e22cead8578b39be9e85dd9f0a6b222255f15f2f4146a697d17a8f8df5d4c3)))))
(br 142
(br 111
(k 7 11 0x598c551c9f85d4ab10eaf85895927e18a27e54ad65bcaf065a8ed58c2858a8a1b630cc50af2b58116f2be0d52bc6789b10e36d472a6c78a282b4bf09136c2d53d1627082fc9e96a5c8a99922a6564c51592a616b2d53d30565)
(k 8 14 0x5382857b254b2824c952d46d8b10a98b714724cb53245d41532856f2be6098615e33e2beac9862de27e2deb294e51cc79b66285b8b28b51855655d0c51426182fcc361cbd02bd6f27430a33ea293a2f58115f061aae32d4716f27e6d86a8c32fc2e66da8aae8ab89f9b612a618284c3514a909d0952a41424e9572ca9e818f2857b0a12f2cfa8e5dca9a8a8b82dcbf04a8c355c5b4b08abaf2cf86958f645470a397e574284a951434a2dc645472fd3f0ab8e617ab78d29529e8428a92c4b538409d6145b44296aa39530bf16aa28ab96f28e2ae0a12fc952de314c336c2e45bcb54fcf90ab9aa5f416536cc50b933c10a2a4c52c41425bd7315d55cd50af04392a509925382744a8a1534534b297a0a1274d527a18f3554545cef))
(br 158
(k 8 15 0x594ac8a384e85bd3930c95117594e10549c2b5816f30cc4b0a122b29773855d0c30b7186a39773ac3246182ccb391a0a92b6c494222e27e5bcc3ad628ac78a1aeeb282cac596d574ad8575392c2bb8b6a8e2b6c797a2c262433ca90c5ac217ac4859afa1a32a4a1695573845bc2eeaea8e7596a0aeaca708618468a196f2b65ad650a955ce12d4ad0ab8c30bd2b65aade1222d45dc59c50a8e4fcb593a0af2745a966ae8b5818caf02ad5963d6b2cc44cdb0b322e19d346aead6b29be1772ae0bbabac9ad69885956b15d5dd453bcd5)
(k 8 16 0x2eeb39130c2a8e0b75ad3f5644c4db0ac93f5945b54737c3bc6182855f2ce22623eb398611f30c67ab26f84e41423993a15f67ca918715f55c5ed472fcc305494e28429d7d2ca0a1274c336ceb0c5a262f662d591b609515f15e59d5d38477859ce1226564df274d553451cbb8a39be14737cbba3e1590b12a4df2ba29ccf05390e7c8b595328e2726f86f9472a68f89f96b1532d6c3aca2e66882a68f9472d64e98615337cb2b1e6d85dd5d1962e65dcef0c39de1debb93f59410a5f8c299d17e30ab3aba64c7795e22e16b45cef63c5b44e85d97e7c82ba5c9de6d85ac21c59d171b65093a14745c67ada0ae94242846851c6d2bc6d922122136588c795322e166a394236c9d6740c51b54d1875756537cd511f0b133c21416628eb6b1e6f870aba6a8ba9d65a82bc2bc509de2ba499aa2dc2b62c405790262b1eac9be6788f98609114730c6a9be6d8588bf091254e12b545))))
(br 175
(br 142
(k 8 14 0x19245c618d12f60876c4bc843a7e54ca396a0c350ca98a93ac7483a8c78cb1ea7c82d5435f4df5d42dc618355492ca6f85ed172ca149634c33a4c10b9ab25f46a4c785b9794fd650d51871795ed650d55642f6b2afaa485a82eaca5645356b16f0a73ac3ad3f2dd8d11711716eb296b0e10bd3acc31651226fb02197286778b71861862ace90ab0b132c619be191192a698f16ea986f99eba99a033d492d45f49538416e9f870a922f2604c6a9a51ccd030d49334df05b8c5a8e30e65cbd99b31aa49c28986f87798a1493bcb982acef5ecd5564614b69792e62d57506685fb5654dad14919b51d130b9b0a315591472a6ba9d62ca2caa493f28e2ae2caa4afa1aa5d451d852ca4fca13a55d)
(br 122
(k 8 17 0x354b28b696e2f65582dea1ada6181572b4c310e2dc55a86be8b6949143594a986a9654fc16eb58df0a70a155cc35358d16d0bd15217a508955345686181b62dd9118d5ad4d0c6a9abe9f214d30cb29921b631a5baa6538be8214910ab634db17b30cdf604cd0f904a98610e5b87cadaa183e4c317aa383223e459c8130c1727c9b61a25b8c9534191534a1986191534f95b431456afa1b621c5a97a5482ac254a39865a8d5274061b02a68b52a46faa60bd3e4b28539aa0df2046a86f8c321c6487c85dd8729c6196e0b998d5e4bd96b29c5dd871be30cab53436c1028f9860772d4ab50c2e261867cdf73430db10c35e42d6b68d68f95e4a711f0f9214d10f92d5470bc8bc986a6aa666aea14d30c2ee688bd986594b716531619a534c359c61cbc83e58b63459c6358b2f2b29b616e30c18e635870c334abc9b631a36d910db30e30e61aceb6830c6345a9f21865e8bdaeec38668db5e5751bf56539)
(k 8 16 0x18d2f66685f9593845acac8b71b63a5131131860c930c4e8c155c54cc70ef0df284a99221c21d2a98df2d53105cd8b38462c5d4871369886359b15762d594fc2b2708c599a31666d130489c22d56d51c44c5f4eb1f209b37c5646d9d611f3acc35745642f26d86197a75a7204d9de989131592ce0f2509c26a828465c571764d8971b65dc18a5d4cf192292438214f90f955ca99b618d36d650951775742858d18d3e4d529c694162b69132eeba9a230c0c9604c6aca35468861864aca3555d3846045886bcd4991122c0aea1622accb04d98d524d517531e30e226c69b63256537c03aaa623e59461ca12c4a736c5b86ac5e91f5d423cc50a11922dd6530ceb3354d)))
(br 185
(br 122
(k 7 11 0xc08538b38b73e42d459c5495670a8a16d644514344b759c2ad594e419aa68ef0578579727c8d55144fc6686893f514524235452d4b75ac1deba877a722ea8f8cd06696eb784e4a70c931e5a8ef21d5308fa8a272c68ac94d2ae09c9d6b791f54ca70990314ef29d5361c29c29c6698d4fd6b14d0c6ace54caca7214d4fca19592a634ea48a9a72ba8c793f15347d45344db)
(br 142
(k 8 17 0x16e758605493a422e345751c214d69cc09b644ca90ba8a9842ab267a860cf55d4929a292b78b78ca89f9535bc5bccf36c187594a9962354649771572a60e6a4a2e29a594ab953292679de53810e539de4fd6b19906da9aba8c5344cd0708b29b65359b16f45c55cc6ad62b2bb8bb8e12ea3a4324eb54c3a40ded697536d3f5740669d6cd94e0314c8b0e758ef29d5331e0ef19e2b2cf94ebb81de6d94e3856b0ab17d36c2d6578bf1b6708548488ca234b73442a6758f9153095574cf265450b796e22e18d5242dd4533c4fd6b0c8a8aa99c22924fc89aba5d4b5)
(k 8 16 0x3848b8b38e90e133c3a53f5acbb95311336c77aba3044fc1774e4ef22615d2726d9d6a698a2b25dc3855306885b8559a24a8b59aa33ce1067ca733c2546a8ab98abb8589b6778a986289536ceb53456445cb587799e3ad4d2a6ba8ba9330db3443bd1719165433c8ba721b6d287795d16a6aada14d16d4fcdb19e2d453517594cd056829d5331ec38a98995e410e53ad611f29d5d11f31ebe9b615e36cab03e58f2eebc853ad62eeae99e17d0e66d9a205195e5acb705d8b13bc4fcb736c31e0a167c1a2bb85b8a331e4a8852bce12ad330d38a9aae08759421d6b4fc66d1f36c5acb71565385645dd57044aaeb59de6799a1f216b2ac5f45dca98d1ada4096b33ce1067aa617e7c96e5a83855922659c748db0a108719a10e6d843aa65dcef29c0254cd0b392aae9c2579569985f83c8913a4578cf2641532cc870cd33c3e4930ad2dcb535545)))
(br 122
(br 162
(k 8 19 0x1bea38519a21be2a4b5066a8e0d12ecc082d54712a3442046884cc815d57733455c2b20f228d572ea669815dc254bbace8f91e0448750ad0a356ca6899aea408d15dccd12e2ec27466b020f2604564344893354703bace11a6693d2a4af0a919a27a3354737cc30df91f0951bf3866acaf51cc32dc152468bb93a18f20416a0d668aee578469be6685796b0af2d4b703b95e0cd28c29a28cad99a57859d9f5d5771be618628b513a2a46681dc9d11a1866695e11a6fa8e7c81e5470c50c31324e86f9a2b3828cd155c18623e6face51c59414e8f986ab99a0ad132cf93d1beb5837cf9051a3e6196b2a4db)
(k 8 13 0x1591cb15a36d570c9186a485bcb70a69f2558539b62b628e12a2f54d0ad5bc8f055cb5a9a56d772bc4ccdf1430ab952bb8aba8e8f986c08b585ac2f6bbaaea69862ae2aea69b6c699a02054d146629862dc8e8f913d16f30c8e99214730c6256b1f210e30d772f42deab861a860b73e423cb7986a485e8bb9924747ca8e5a82dcf9055a9a1564ccc95dca382f647a8e29a565771472ee4cc2d6bb8a3ace0c61a44cc4d902ab91ed78bb947286b782d54737c564ab94747cc30634c355cb38cda862aea385bd575acdb33575))
(br 142
(k 8 16 0x2f60a92b2ba8ac9871595dd8117708baf6c797559543187574226694c296b52418d2554919d18d286d49912ea574cd02accf2d6899912ea5aaca2f6695595bcad87097b03356536c2ca6680d28b99a4a99e22e1526daea3362de60986a1850ce12d5570bd8cb16a3a57506f95a3a4c08b2853ac24a95b1655ac5a8665650cf1b6ab96f2d656d753343ac594b59be60a7a1a21755642bd6116115931436c67aeaab99a095604c10df2d436c708b509d1c22d4274e92bc55c5a99e1a55256f0b537c2bcb7af6aea8e2ca67c3161de67c37ce95256b0e95758731e18733eb5af615e2ca2d4cf2d65757707498f1beac96b51c3025dcaf05a9c2c78cf1dead87798f14e45c14e668b533c33c334db3e43ac7487495e0e60e66db3e2f66798613a19e13a6197933445cbc9520ad334d10ad0ad2a4b50e9574e155d45)
(br 158
(k 7 13 0x759391451d65a8e903a5652921772dec784a945595391b155cb538430c74855cc98df1b131e9ca8a604e12b42ee5585693933c5b8e90ab99e1d2272a291a0c7af670aca09b59459464aee77a2e16a3bc3bd655ac0ee678db29c15e19e588db5142c4b51171b61455256b594df0e90df1d2a48ac95b0e955c2ae5bceb06d37d750a69c24a8ab96a50828d9528a28a7487496a28a2d4df2bc19e2bc6fb7e182102748eb5bd650eb16a5d4bd30ccd)
(br 162
(br 102
(k 8 16 0x5a9f215e0af34428e8f98f2ca5a8b394737ce12ac15e2ca564a3af60af63c4dab66f9772ae1beae86fad623e3bca733c1392bc4e48d1671392bcb590e7084d8448873e42ac6e5670ab51c8d37c2ac336cfad61be2bd470a18d226d570e10a31c2abaee67a2e0e90df3846fd650e11be67942043ad6b3858a8e29a3445695b5dc17633e439792b6bb9d25785ad9f2b6a485e45fa8e0a1534cf0b597721c28e4395e2ee694cf067902bc9d23ad57023ca316508155cb38b38ad5e4ad9d214d204e15dc3ac5e56d1d216d385a551c152c5846ace56cdf47cc30254254d12d62d4af30e7096e08f19737c66ccf5acc791f0b6a3ea38708cd8a747c588ef31e16267aae1860ee6f8688b718b37d1f59cdb)
(k 6 11 0x1472b231ead8cfad63bc264e90a38acaee578b29d21023ad570588a951c5dc5dd593ac74a3e618ab021cc337d170b6a8e574b28c791f59c19ec0ad62ca2ca61aae6d8bb86da2606d13aab9861262c47495e26cf9))
(k 7 11 0xcf5ac3e5770ef1c24686048f95738447ceb30c15730ce11deae833c689622922a4998a39d6618ab9f228655cad88f9d6bbaea11f2ee618db1f2292186c098f19e55c55cad8d147ce11571b677833d7708f986758bb9f2bab2a1863bc6d86d8c33ac30c2c42a4c30cf3e5811810b155cdb3340d2618cd8cd0eb5dd5d029cdb3ac23e759861d6bb95219a7caea4e4c5))))))))
(br 175
(br 100
(br 174
(k 8 16 0x186758679c20df6c4bd8bd8a71864a8bcb0e0a99c263956b28b38cb9d60ca30e42af2ba854ceb15237c3a56515706398637d653340c117ec29d63bc614df0c13a42a4638df5d42f237d75334850c12ea5cc27e332a4aca748a69533bc3065cc619d61823ac54cc73a58506393a2e6549c24aa3a1731529f875a8e19626c58c5dd732a62ee6186d9752a4eb0b49be36cbb534c50ab8cb51c1d6c1a7e10a6f8668df524b5075863a7e4a8c183a5734fd850eb27e30cb9aea1962cc60c9317a51c62d1f2d43a4315592eaab8758c71832542a5671815d45ccba8baaee66a9a1a92d4c297554ced060c9b304274c71491822ec658df474304c30871531867496a2e41b6a98bb98617731d7306f8854c4c59775941b6ce84bb42534a3a3e1834c4ac88d08d58d49334d5)
(br 180
(k 7 12 0xcb05a996284c33ac2d4e116728e28e5a9be1d637d3f17509d0951812a4c317613a302274cb37cc553427e5aaca35459c5bc5bd7d17517a6741475d4c3474a90c32ea5e4c8a9a29a27c5d4b5214eb0be8ba96259c5d4be9b65498e17523a5494d2ecf5)
(k 8 18 0xa51d614961c30ce9614b28cf1593b432c4296537d1d0ac9493d43b4758768bb18e6783aced6ac6182ae5d9de2c650c5d8b3156638cd89f36c0a93b4c71b6a98548a99b66185b85b98617a2a49b3acf50cd9be30ca50c30cf37d6553434a6f8694df3ac2f5651652551d050d6509f9bece89faf22b2179215a508508531d6512a2f26a8428c388537cb55251d13f0d5524f5664cd01a2639ea2a6344eb5345e875a3a196474df1530c89d6c091d3b455c7689f99623a5e9312ca2627a96a2ae1173bca10a11ad06790aaca864fced01bec0895285ad1792a54d053a9a1de8b8b505cccdab2306bb867a264f83ad4d54ced2f4286284df17ab286b46acbd5343b42e2638c22d5430a69da59c27d430ed5e45a972186bf818126cc898ea6aa6061534645532a4f533575)))
(br 90
(br 122
(k 8 18 0x2a42de15a19ca951c5f42c56f50cc30b10ed1831d6a3aea658d103aa5e46a5430f9644cc9533b49faeab69712fa524b2876b1a6685697d0ad5b41621861629faf228eb3ada4c43e45f4c306190e1760ee61962d98669da1626a571156a183b56d366a9aea52416223a33ebe8b3ada618b351ca98588b3ada1b3156cf858b062cebaafaa1ad26f81766f98618618724ce11433b4c718332c32c6f90e13e1be61cc317a3fc5b85587c96e5e46a49f1a911261858c8d09f50c618b76b450d8d0bc986cc8bcb227699a19a19a7f8b717a1be0ff37ccd1ad5e4c309f0df16e758bb09b0cd10e6f89530c30c6f98a2b61e46b49f3125dcc717932c32c3357754ced5d4334334b7167059ace7f8f907f9863e4cd37c2da638b38c7254e159539)
(br 142
(k 8 13 0x1690b712a2fd5d147286ba84fd65143262ba94913f29251d5d1790bd5d56133410e9f8b482da7cb069f86342b5711566684284299abaa86b2830db308760d470be8bf2ba44cc108515a66a926f8334334a563451d5d35405b4cf50d755cc2da67aae089adaba8c1a7e658b099a19a19e32c2846598660d472e61572cc19a60ccb5cd3f574ed0abad22aeb689f830e4299a10a6fb32b281aaa482dd43584cd6342f4226b4aae2d29f86aa92d280c4b1689aaea393f13f5ccb28c48568679aa35e2558944c12ac48d515a5f85699aa4967574e1)
(k 8 18 0x24c5242ce63ad67082ace151c5b88994737c0a1ae216354c51d5727ecc9aa17ab099a0d598731a6651f0c32f4cd06199a3069f9969c8c6a2611f19661844cbd08998665a8e0a39851f26296708998351cd5af2659730618d551c67825cc18bf986a399a8fada19611308f334658bd5b4c31d6ab8bbaa60abaee66818e8f867aae668548cda3e2ae4398611e31c334cf2f56d1731be07f2ccbd18e23e17a669867f861850aa62f4eb50c5cc3346a8b9996b68eb4fd751ab047cc32f58b021cbd30c35460ccd1668fada44c1d6b98b9b169f8b697318644d570b32ce60d311734e40bfb8acc8ccb2e5b4335791572da5c4bcb6a6a444c74b0a98aa6ae9da13f2dd65)))
(br 142
(k 8 14 0x3ac708b49be0d55a46f93a1a231c30ca38c73846a86a9761966f8508759a231c6a86a9d237c9d0c29d6344708df0e131ca957437c658559a233c6a8eb304604604ababa1beba86f854aeab086ad810c0aca694e10b29426955d2ea2ba6a8b99571067782956537d4d075ae632c3ac8316637d3f0bc8a50ef6054d02f5873acb70df1a2c7aa62ca5f45f58109b2ca31c42b4a2ca31d5d03cb326a87485b8619d214d29cef0a737ca508d1171beb290a1d23bc709aa2558d524cd)
(k 8 14 0x988c73bc524468a49de4fccd030d593349f9c21631592348984e986a495337c37c70913182a38344ae9c20c5abab4869cdb2a429c68a721a54e4ba8615875744e986758d50ef2ec5944e80da9c8d59692a65955d0c32a4a1314df015b5ecc531a50852aca32cc3046a92594d50354ab2ca6f86faa61572cc55d5d33c594575a51be3085f5392ba0ab255a53443025ecc504a94709547da555c2dcd50b7594c338421c4f8ff09f1be61c7f94a08d3445955d2f42a64596e1a52a4b28b706894a4e44e4951655748d0a923eba8302bc9872ba508aea3e628ba8b71612055330ceb08b8e61d626c2f4659a237d8318154cef3354d))))
(br 100
(br 180
(br 122
(k 8 16 0xad14714317d51c9716e0b751ca9b267580e27592a0c32b4b317ab78ba9a22ea1975ac254c35349f94719754c30d430a9a2e30c4cc0da6183784d8951ec7d31d4d1332b4e11470c35f4b50951ee14e6d9de33a0daa69a206587a9981e89530c6f428ec194d1472866dafa3e867d4d2345e8535834745353d0a3a3a5a829a6893351c5b8bf986286a9aea7595228605d5773454d2b6778d52ec32232c4f84f9a261c266344e11b663877976a68ad0db22e8e84fd1d2d445c51cb54f485)
(br 142
(k 8 13 0x17b18a2f61665a854af2a385bd472ba5dca996e0a925432cb50b52dc1832a5470a95345a98a618a986289b0ab15a16751c9f98a5495e09d28e6289f1472c632ea993f2a4cb37c37c4a86f96a7b8a684287b92a2f4142618619be534c52a4db06faf6314d514d0aba7e2eaa690613f2549319518510a98aa627e628306c0a7e63cb995705f1425d44a85098a2d654cb75342aeba8d54f49d3bc22e1426182b49314214254aba4a812aaea9a0c736cb5a7e15327e4e9be04e9b62fcdf51c850c31be628a98ca8c8aca4fc8515e2f415ecaa8e17d5953d2d4e1)
(k 7 14 0x1366095718e988af3bc19661c5e8594b715951c2c2c19935dc4c4c3574eb1651726d859ccb143594df057af650c13e4d94337c2740fa1be4eab2579de2e4d509d067aae31e15257557584b296a70a7a02ba344af564899ee1592bcdf1d63849d5341773fc0db1f55d17d34461c4b8bf30c2a636c7d186186c09527587591306195e19647c970c32fc5093a2a62f6a38a9ace3f861b0e6fa9a2d4c5)))
(br 174
(k 7 12 0x1c2519572f610a2dc9f8952ee758c198a1ee3acb502344fb065b8519751813063065d595336176b590a34a5e9fe7685ad492f6292779aa0e121c2d473d851aabb8769973ac3acc554c3b4bd82551d11d284ef05ba3a28461431ced214e10bd95e474d507f9771b654ceb31425425451b0659c60460ce13b447454ceb5d43ac474db2ce629522f607d654b29c216e384679da1fe2fc8f9d609f2ec508cf08536cef3354d)
(k 8 13 0xac9490518bb99e768ce9de1de10a758ed6545dc5ec9f1d636c1775acbb0a736cef0ef54cf50bb8ed32a1776556b2a64a8bb94a70a9a668669610a1982384334a9524a6a3a0ef0a494e2d5651da6681aa254cd1852a43acb55241d65aaca8eb321432f454d1d1aa2867682864fd1d3bc5345a8bd3ac4755314d2a629215766cb3a9a54cdb3d42a6a691d1d6769521da0eb53431ced2a49d06791d5343d5492a60eb3d4769532dc3a454cf51b616e09f17a6386390a7f863aa62c231ca999e76a862ca12e29c594bb53458463a861ea36d492a63acef33575)))
(br 158
(k 7 13 0x56811731d39152708db2f41750a932c709861592dad2aba214bd3ac608508508c49520b128539054ab6312ae96115b31e9c97a2720d1afeb5aba4fc5ad6f31eb28ae96516b2fa625a50a963d57384b514714530c4e82cc61a2e1c2a396a186588ab1b66f844c28e6182bd47186599bebd88b8f75b463c63ca38932d417a5a8df16b31c2d4b3574e10b79ee5b8575833bcd5)
(br 142
(k 8 11 0x30cbd02d54762428e5bada6a8cf05b96d14e2ea619d66d810c28439986182b29d62d46a98a15e1622da6a8c326c548514c32ca36cc537c16e9f8a98df31454c6f9aa0c59aa2849d09d2f437cc55345ccb586faa6a29de0ad51c9f8950df214d28b383ad834fc61c9fad654c37c68ca951d5d05bd531532a45ad5d4c412a5b4bd1b32bc56cb08598d198ab68d2af2aba8e5a857431c9122c22c8522e30c2c6578cb37c2ca6f95d2d429ac08b515a32c2d5730ad2bca9514e1)
(k 8 15 0xbca621834c56d16b2b29f844cb69eea389f947384574b58f90e13fc618cf07f8a72ecdb04e89116716d51caf1472845498615e588a98a98f2244e137c30c0ff3855d1b6488284db1fe54851cab9864e84296e7581be3bd591135b451cc32742d6639c26a823e618af16215e6a9be1aa7095a1d61533ac61a721864e8639aa2a4bd5342cc51d1712632c0b337cab18633aa686f86fa8eb68a3ababd851d5d1476942cc898c796b0b351caf0c3594df2340f75ad5d15d2d4564c78b58ab186579be7084b8b38e1574b708ba6624c0228ab1b6509bec7aa6778578db08f8a136c2bc8f9867587799e1762bcd516b2ba2ba2a69c96a2ba4e4c305096a214a308516a7581ecb528e21c3fc9315630cb595e7081622ce8f84eb02a39861866a826c26ce121c47cc354c6fc8f866d5359c30e59d531864fca136cdf31545)))))))))
(br 123
(br 162
(br 120
(br 121
(br 154
(k 7 11 0x16d08d5f4cf05283e936c684ed9b0bf18e52852b2226d6d0cb0a51365fa9a16d11a535872bc15ec597f04c8952bd9d08d29a26d87574d501533453b15328c3445393e5297e30427c644cf1965a8ca96b09504aaceae89f66c27c63d6716a2fd872bcdd)
(k 8 17 0xaf0cd2d4528334574c12bc204cb3742925f4b315a294d105695e03e95a4583795e658a71566a8558564b595e6a81bcd50af264bf1660b3334b10ae9aa6086694a1aa5686a86aaba5a82babc9aa204cb0c5aba52430eb58beaba534e93749b05899e05d1664f99a1ba52854c2fc31c2a642966669792faab893276529a213f2fe2bcc799629c2bc27ccd1826e8294dd33c294658ad3441a22d4b59872ba66966468574bf8af0af292459aa2ba2fc4599e2cc9b5b41325888b16b03ab4aae85891617e2c44c44791f29c9110e6a82ac811620b12b45248f95615643858936458d1334d3045af2043ad64586e99e16b30e459aa578b598219a56822c33c952bcb504594a6884cc4c962698698579aa53830e1bcb59aa578cd0ad1a25298e0b596a12e29429577344cd2cd43))
(br 106
(k 8 15 0x2e6458a713628e21c9d8cf1a229c5789b5b42445247d0b12844cc1f450aa627621c21ca10489263eae6568af3bc126a393b1a364535027c9dab212a52ae609f5cd6b057916498bd9363225cc1a2aca5e0cf5ccc3ad61735c4528bc85698d3455917330eb5a76a1861d3b13b2ee5ac934d4bb063cbb15716b63c9b27c37c4f866c9d95727c9b0cb54ca3ada8989d93315d14a51caf0cb31e196b493611626ca994709b09b66c4cd8718b5cd6b5b42ea5bc2fc6fb0ea98a997f4cc54d5d4d422cae8b48a68a7564634535875ac1f56d16b2eeaeae607361c2eec3873244438a5276a99de5584c4a7077aa628eb59622ec2845cc8b0639eaa99262ee5bcc88b5ad21ea5dc8fb0e23ecd87791f5cc22c4aace1be2ee7784aa3ea9809b3bdcd0ad3356b167254a9b1e18f3d44a877ae6a395612a12a334ab04d9165085585cc8b2ec9903b936254b133cd3)
(k 8 16 0xef1772d646ae611a5589b14d0235735ad6d28626cb30a1055ae6a484d8d32045cc5d8509562bc8d0a496626cb10509a61425989b2762e6578950d32156b04696654c69aba458668b3066af6468578cd166b696a12215d2ccaf4d467423440a9a1f45256d14326a5b428654c81166469be2f21569a93209b32c458ab19b2e659ad611e11ab687d5044f420d7d08f1432cd6d16b0836c428e598c8ada2f64a9324696a1560b991a26ca99662e65896b08d2ac26c559a6458b696a6683e85191a2d628608d50c7d24d7308106d26421c21d732c64696614d50c2865cc7d264af16a689ea167166be96d2a616d10215322d715e42da59ad66694a15624c28e579461462ec22c5295634414a518af15d5cd7b23454c28ea99469a8499411465749b0529a22ee5acbb0409465ccb550c26c102ab9621562c4cd34cdd)))
(br 160
(br 106
(br 105
(k 8 14 0x658f525c25d1f0ab37c5a8634b493a23e8e832cf95b45948f8dab78274b70b396a498b59b65d85a86584e942b99650b947d5d16d2f25944a8b59670f95d4374b3ae22e22c56d0a1575c919d3221f2ba8ce8898b959cb7843aa6c283d48f9ba4757108d0711326eaca2e632e16eb991f25447c2557361459cc29736755d6c41bea996516563437cdd23a2ce5cd5d6648505b8cf12a1726d9760b708f36cbb23eb68bb87aad62d65dd6528ed28bc85a51d614b285b9655b56f0951736145dd1f05baeece870977172b388fadaae8f21672d25959d1770cbaa61a123ea9adab789711f37cb38b3976c285d88514d08d5bccb05d96f5b56518d284f918d05b9762cad2a9a23e5bd1d25491)
(br 119
(k 6 12 0x2d648802bd6b1f4ab2ca42b6e5bc5dc2bd6b575731474cc2844ec2de4ecab25c8507aade638c789d9be18d2acb6ade4885095d17712e2856f32d53)
(br 112
(k 7 14 0x2e6b592215d5acb995e15ea397e2ba2ca5cc2bcb2abab59472d41332bc951420b72bc9d1652d45dcb59652ba2ba4e8e619b5cc3cd471b163c63d532d6b787996728e0af3cd5d19d19d30a534b7ace1bab296d1c516d18759c5b59f5ad5d5cc5bc988c896f392b994713b575531792da16b0af2dd9d5753321454c54d4737cab)
(k 8 15 0x7cb92392ae96315d1472ba8985759d4ccb18999635e48f8f21653e44c5630f925c910bb8df51cb78ceaba58d690bb1be1562e624cbb1132a66f8da065a625cc910b917e3c9160489635bc5d84b8f2658b19674ec32c2456915ece8ceae67c8694795c432c5d8b50f22e55d009732c9daf22c624c5dace4897e2d4d12340f2bc93103444aac6bf897ade4b868cbbb3aa38bb8bb861d6b44c5ad635fd5d1472ba58c15ebfad663d330b495305f9227c858cb29f230aa996a98858c5bd533e49718f169615470850e492e3cae212e28e1768996a0428fa4b922688c891f0489a25a59d5cc1364e8c684db4e5a8b95756d02ca4a81cd6b3e4ab1a20d11cc419b6b99a51635bc6bc59c50ae617f30eb593b44c54c59d3b08b04cc63254af16731d6b2ac0e6a993b2c66daba2e61966ccb1aa603192a2ba65ae658d3b0830830e6b98ae9634ec5bd5336c9765cb7))))
(br 142
(k 6 11 0xcf0a10ab1422ceb790a574e115d30a1842dc5bcae9c23c8912e412a614d302cd7323e698b798e7093a16e5284295d2d4102614b896e04b96ecb96a384dd)
(br 110
(k 8 15 0x1670b595e1466d8c79632e20faa699eb98a690216f54c6d92e09914259ccf57426c7c93a1652de132ae99e5a84285742dc9c9c9344852645286d8b71f24e8b10f905d91a2dcd10678f92bc214b70af1712dcf526415e9c96217633ca559c10a2944e9b68f84c96ab682725089d1632642dcb79d626cdb16a10a16f47c9d11f2d4b39e60871ea428429420be9ea5096a10a4d99e6985cd990cc98e21ca50e90c72da29a2dd852149d0b199e5bcb49420508b119931a42ae6b282dc9d5a447d6d09d5f40bf5cd536145f40c72846d13a12a214d16745dc63d732fa2759905599e2e633ca317e2ee69b0ab3a7214216e0b595e2857331c9d0cf0d89995ac6d98e2ce5f859c9d1425b90aae85f4e92da1735946456f185332645672da428654be9d22841d25adc15955d2d4e1)
(k 7 16 0x992ca214534b392a6985b85b828c7910a29a1b4915b4b904c8b7176428598da2722ea36836861d6b18754cb190a1b337c5dacea697d2e42dc5d57d1323449d34c2ea5f49d284db08d0b71565f4c713914d0cfa9a9c9565c8d10255392e429c558b7214234a109caa62cece8c2ada5ac6757d274d33842346d86d854c853bcab06142e90a5588d13a5bce10b69764b96211a384166c29c52ea10a708b75b4b5))))
(br 110
(br 185
(br 112
(br 90
(k 8 13 0x1471a763c1d2b58b5953071354b296e2eebeaba146102798ab0f3156438749672faae8b29261261561dccf17731c43b0230863cd2b6a0bbace54dc16046054919914963c1e5b13026d46056b6343a42d62dd8b16359db516b0b735459d652a6e0aba1a559459468b1ac88605532c6362b38354b7575850b291f714156c59aa13e345435b48502dc8113e21c1028f956284ad09f03f88711620c952dc664a504192a22c439567485745958f2c65b8cf0eb27c34c19e699161a67990e10e362c78b2ad654ca495d2ac7156d214cd)
(br 153
(k 7 9 0x1670bb90a498af2fc0a52bd7717d0e9316669672fc15e5fb1e558428bf8254af2ac21428c932fd7734e13a334508665592da42857acec796e0cd0af17f1992957731cab059d872da5597e31e0e62febb84e8852bcab2dd6b)
(br 104
(k 7 14 0x31c19d5b45ed8732a1a565565195125910ad16e2bc655a505ddb736663d9d11f695656c4674b3897b4a1656756d6646540d35ad9d6655921419d2dd992ce36a32ace84f8ad14d28d6715ed882dd9956431c9d57412a5184a95e2ba19eb28bbada33214aceab24284f8af2741b64e8af2c53901ac67d4316cad0eb10a34ca702d9b605b03f8b6359e64284f8e6102418c591612a6996e31c13e106429e61a65b97e2bccd)
(k 8 13 0x16b254d5055aee5acc704995a284284a333c2fa4ecb592a5f8ac97d1e617d2accf1651aa5b85faa60b734c27e1565796e18b63cd33342dc142669566782959f15e6384283a4ab15e27c5b99a5fad6458b785096b2ee54c978458a51e42ac5293a6382acc7354614408790c58c5b2a3594323e2848518b574b70a511f08115347cad0559025290a5f86989d9561a62ac54c34d6b1658b05b8d314a4aa3e31615325443a3e23e4183328fb1e429b616e16b16c4194a22d4305d0ca9564294231622d5d334a7))))
(br 161
(k 8 13 0x13b2ec1625d9b62d636cb70564bb2141a6cfad66781aa0c26d94e5d83ccd113a28c2d6539765b85acbb2d424c5198e2de6042dcb79393445d96b33ca513b2d625e5b85b9a611f1b34fc21d6f11f165694b52dcf312f12f1fc2c64187f2dc27e5b8ad21c4f85885b86330e5294e13e05b4bca75acdb0bb1a616e34d6b33ccd0b5053afa698345a727e29ac382c5955bcdb1872de30e6d96e7585b8428bb2de688669873cc654344bb35419e27c10e6a84f96e689760d12ec930428cd3cc8b5acaf)
(br 105
(k 8 15 0x11f5f4bf234316248811824c847ca736c5a874829d6f12e36c17c932ee8f96203495331cc794e5085bd8708112aae85948536c27e5398f2845a96e0c096a16ad285aadeca8498ab1a52de5b8db31ec382dc2dd3f1cd6b4745bc5b8ab44c5bc2646896b36cf50ab8439ea5096704c8b396a284855ac2fab396b574cf0ab0c594e2d42fcf908b47cb70b710e0fe12e588ad05b0812eea683590e5b9a20871165b96a1022d4ab3cc102254b716247c1125b8c590e2c4a7087162509b62ce102508ab062cb725458821c5d2848b33ccd)
(br 91
(br 210
(k 8 17 0xb58b593a6a8ac96b0c24c8e49632b24286d98234eae8aea7204bd652146649cab25a4354c13445083e56516535424c899425a89d8acaeeae85d85dd596dc5647253f76c4bc50b0e0a1196978b48a1725c35adaf14d0c38cd2147a91315e68833c214991aa688951f22047d1594cc5642742148d07d354176578cb10a528f20cc94a668af34453421559204302594ac90a4c889982b58c88428c15ac564991594cca1061d135acb29772b2aeb3a1951636c58f0e493363d6b068ab2a38c7aee1774ecc7b9e07d3553f1b15bc1cc2cac3868b2a29ca307d5ac2d41f56b1a249a5e16b3e44b8b7b0e2eeae98126650b1602948b33413a558e612a19e3e9763056b1651133543e5632d43553308119e16b44cd5574e90811b623a354b50669021b6688d56542346a9775751f)
(br 203
(k 8 19 0x18f1b14fc344cf18f5acae96f033c812d499865ad619eae89f0ab12633cbb98e14e574db2841aa5a9332d616aae834499b1e2ba9f96f59c344ae97708b5adaf06d8e60cd14c539561b67586a92628d8b164574b78d4be62ee2ee57b7e14965419521c6a996688bbaba196b5b5e2ce6045ad9916757432d4928419a5bc9caca5a4c08b2b2a5f4ac866a9a36eb585acaf0d533c6daba16515edf8a114d3544ecbbaba37e63d6b59dc11991422045ac509f208570440b7e19e36cd10bb99eae8594bbaba3447c845ad643861c9996b6dc6a445aba5bcd567431e4587303b0af14cab1d624c19e6895d28d8b1f419a15e4a8c710222c6795619e498c38c7a66574831d628ce90ae99513a398ae95628d1f)
(k 7 13 0xd134e61c664db9c9302b58579f22d627e3e4c39336642ca534cf1c95ac44cc13459d23e2c625e58c19a9798b29c30ab3b4e6742154d6544bc4bd652e2534d38ceb1e31e79b0e1aa322674b4b6e0853d45797631eb78c10c591f2ce534f3334d10af4cd7b05357b3cc34ebda7617f3556b2a65dd5d)))
(k 7 11 0x36c25e67cdb66410a5f8db3440493448519a678898af2a6ae82fccf9a22ba5accf0cd1826d867916c586da3e1761e6cc84599e0bf19ea39a22d615e3e9f21cb6a55d07c9a210a679332ba0f966467ad6c587995d47c35468cf312f0bb1566a8689673cd9512f31e0fa59cf361c1accf2661e653419a678ab5655d5ec8d)))))
(br 180
(br 161
(k 7 11 0x2046885a9be176b599e19e4f82d4951a23e44096e1652a65b8cf18b0d15f4c3a7216a1a67cb0214e34c568af0d32dccd38415a7a87a85dd9530e9d8bb8bb9875acaf2ecd50c104b85894e8f9a6276069aee68a3e5b8cf0b39af4cc5395e17d47c2c46a95e3024996a7985bd8708f8f52742eccd04399a5684b8ad2dc15a349826883352f27e30e8f96f29cdb)
(br 112
(k 7 13 0x19a2fd3b3444e46895e19a5a8d884a8af4cd810b715e6055d0a99631161a251a7604f8d52dd3b2742ba9d96a19a254344458a32b415a4996ab285585396e2d4f50b19461332744a8892acaf1ac2d429c69ade15a3555d0d51a63982b53305d29c5a99a13b5742b4aea669c94213a0f2698a999a14e0f3334bf08b2dc638af0a71266985785795a4e9a21e6071344559632dc698932d51f)
(k 8 14 0x9d92f163276146a39620d544c9f0a39771773e5332ac17689844d6b2ba4d8a333c15e31e8f8d097d0af4cc68ace469e60f31b6ae8ae9aa1e6998f930e13b2342347d3442c6578679ea2ba6d8aea76c583cd5d1bf34432c79a661e6c3ace15d3cd1f5b468cca8bfb0e5346053317f5742fed79855ac27cb58c71a22d6ae98209d3cc3ccd12d61f2355336740fa62cb506599a689330c599ab585ad8b2a659d5d081038ad6ae93912f25ca115347d9707909713317f44d5d35462c469a20d5574c1044cd5266ae9421472745a84cc97284f90a111f3345a902d28688cc96a2a6c285a9f22ee3555d23eb696e2a6304b389d16a3e41622accd16e354cb0b507912a6a8db3d404d97ec38b5b1e5bd8b5942dc6d85ac55a8e2d65b8db4fc4e45a99e08116a679be50854c1022342dcb1334d10eb29c5a9e60de29cdb47cd3)))
(br 195
(br 121
(k 8 15 0x3796a13e608b78971671670cfa86b587e11a4b89989f2b4cd16b03c9aa5aaba15d2ca9a86fcc791ab38ae93e5b45ac27d6750cc12bc27420c3e89b15a2accd17f2de19ab696709f50cc136c0fe7085a9d626c12e8f99a17747d6f34c12659cf90790a70a3344850d133414a3589f09f28c604932d4e105a9d24d8be824ca72de5ac732ce10a2d4e10813345bc9b34c0f96056b13b5c45ad652a605ab023169c94a27257ace1f25f56f4d42ce40855c812ce668975ec1c2be8be9492044d47088f92a9d8cd1131c2334d10e126a0a3384d10e12056702d5cf2f6708359365b43ad3527d5d2fc2ca3a42d6b295d6bc35e3353b59c9f074a9260462cc8aca292595772e25b435e9daba1493a4c5aa615d4ec2149db16b397e09f09b5256b2ce0c09b15ac850bf59d655fc4744f8b38ad334bb8b3ae22d6b687ca9a12e2b56513b2d6ae95e31e15e62c15e4697f5ac5255d6ec2bd675bcb7)
(br 109
(k 7 12 0x1814d43165bac613627d430b19432de4d85596e1ea2de4d91f34c5bcb59672a614aa196305b9027598e4c8a9852a8658c26cd511f176698ad13931e5880d64288113a508518d362c4eca4a865b86996f2da14aa18568a531eb1858c6b2865b99a5386549d1761a616514aca96e4282d6204b721408150c5bcd3654ad334334c13442cab78a993e47d5d)
(br 124
(k 7 11 0x17604996a5d96e31e6984f8b70bf1be9d85a9261135ac2dd632bc12634c9d86f976b385faa6c0b6a0a49135acab1572e2126b385fac628659c9f4ec50d2f67c185176b59635242ed3b2ae1d216e59c37d536643345f8d31be2edb15948105f85faa649834d532ac4f8b797f17e5b858cbb4bc97)
(k 8 13 0x5f96f5dcc7b4631e89aca31e1d61c59754c2caa9a9a16f1491f4e903e92a1322d4816bc4bcb5b16b18bdace15615d1822ee578b52ad3528615e16b2bc8b0850732666389711616b2bd5d2acb713b15d2ac2ac1acae96e428972de37c9b163286068ac65ba5e1a324c5c5431431a2b1a762f65b4664b88b6a92a1ad65d85bcb59562de5b9a66a824cb397e2ba58d3b25e15e2fc4f84f8bf54c21463a5e7583aca70519025a8a997b3442caa99165acae82fcc7b2a6bc931632ca5bc568812ba5ac9b2dc534c78b58b5ac659c27ab5ade0a15bd5316f2cec796e698bb8c5aa62de54d6b0bf0a131c5bcd329c3022ce428cd0cd5256b2a6998529a51535bc54ccd1b10e221456b02574b52ace1))))
(br 112
(k 7 14 0x638d3051caf2fd330b116f31c9d16f34415e4eaba19b2ce362ae95a60458c574574d32c6278638c27496a1635dc15a2ac2dc112569472bcf322cb1ad62ae1e621ca1ad615634cad2ce58cb50b396e2bc0f32b49f1242dc348af534d10c595656428656a9258cb38a14cc382524f32ce4ccb1aba668b69672c613a0aa588a50bf234d10519a234cad13b57539)
(br 124
(k 7 13 0x5d87d14ab58b594215e2545294e1962bcb593217e34c5d8d11b40cb294294b704b96e5785b8af5b46989b2864c8528b59362bca39d25a81a6b19421a234c5daae5242ac798b71765793a14d1e6b59630b5a9a594b193616d17b59d9d3624e48d0b3ac65244cc5a96b2bcb70ab16e36c2d4cf0b53a4a39a60749a6b595750ccd)
(br 121
(k 8 14 0x1c328eb584756b0c12356f1ab2d65bc99aee199177316d28cfb02b58b516568c5fc5dd674cd6d0c08ce99ab585dd5d1c35ac2d632c57b4ab796e4d86694d0cb1d22d66693613325c678a699a468469a215a3a4a6aba1a227cc10d7aee15edf8b2b1e1962bd6f1952ba8f96ebd8b391f19e2ce688579820cb17e31e568f20b392a4c96a1672feae96b31e608d15945fc316aead62ca5756727c2d6574bf15a1392fcd105289b2fc6596a16f594b39822d6594ae89f2bd9b4d43343351f08f9d62ce2ce8f99a5882fc6792632c2de574eb47d7716b47463cb588fade59d6534c29c5dcb782d4cd47cb7029a5894e3351f2ca6984999e19a25c4ccc12bd43)
(k 7 11 0xb68579a2574336898bd8935ac2caaeac63c8898559be574cd0df176a182ce30889aba50c1fcdf26432c558c7926102518b3ac65696a0a104d932ae8f20a122c22c22c588ad2844aad666815a408a1594335770f5264b534c1425a834d6b16b5bcb38b5ac612e5acb782056b594b396a5ba3a1631a666867d432c634d6b1350cd09792e5d8ad50c12ea196e11f2c4b29a615a264c13441a94d5a306796f594d3574db)))))))
(br 105
(br 180
(br 122
(k 7 12 0x6f9530a15acb914e28e16a15aa3af21bc2de3348b0d516a5dcbb5ac2446685a9666f99e13622c25c2e4df17608f22ccd35454cb52ac694678c096a4980955ac9109529cd508d2d4b716f06f966a3854cb363c63d7706f916678398599be5bd6b1a214e3443456b2dc6c4254ad2d4e116b0c3aa617609b704d299ab5b1e03a972332b29221421562b46909b1d466491112668369532741422243a8568da5c89d0912ecd537c1b41a4cd344db)
(br 142
(k 7 13 0x1721825692632cbc81265fb0e0bbb02b5b3e37e2dc6da7e04fca136ccd0cd15a305810db2ed8f06a8c10334db63d9d2856f29c63c558cf0ad1792ba6a92612210e2dccd166658558a99aa08735455a8e33ca122c2ac2ec6055d24c6042045999a574cb0b29812e6b58cf284b50b11872c6568b516f33c6594737c2dc2d4b785a99a37eae9e633654c01d58f67ccd29d7336c12a798b75dd1f)
(k 8 14 0xaeaca284e11652ee16b5958f33c2deb58d294e19e15a6d9be5742b4b50df09d54c29c6f86f93a5586f99e1735aca3aba0a72d6b785aaba25cb700ba4d9822c4569be574db28461cbb82cec5877aee67d5d0b92ba4bae62ecc79261530ef5dd5d04d8f24b8bb08b13ab785d96f24463c59d5d2d42856b32cd5187079a7e5cd6b15319158c9f867ae6c78c79532d6b7837d6b0b79771164389554c255470b11471022c45ac9b2ee559c20b161cb78aeb025d42c4b2b3a29c2c42044d8e690e0ee589be322675950df5e58f36c1625748b0c789b22d6b15d2ca0ab116d18b116b26cb1b1e6f99e508bc8b716f0ef51c0b2459772dcd51560b5204c78bd9672d69f8bc88b0bbaf268ade116989e66582b4d116a097344b10a71735941a4598df13631e53b366d81be6db1e558344f35dc1593445a98f3cc62cdb54c1a21a2c5aa617b08162cd108112a5a9e618b54cdb0d117b5dc5a96363cb747ccd)))
(br 190
(br 142
(k 7 12 0x2545385093219e6f82a8608ae8aa384951e4099254c1234116265c10a7132574b908d13229cc105c9b66f8538a39be2de2926fad61b15bc6faba7093a1be0ad37d570284cf156cb96b1656956f0cf58ca382b4e11793cd5d2d455cd8975079aae51c8b0b561c3cc2c4cf0ad2d5790b196e1b363cb196f36ca70798db67c5e4a4ade3bd6b0751021027096b11a2ae5acb110e2de5594737ccd)
(br 122
(k 6 14 0x37d4727451cb50204992ee1b1332284df1762debb9812b45acb38204ad1326f96f234b50d189b2046342349b22c1025696a04195a40aee6699e08d0bb2deb296a12a22ccd2dc2743626f86f8a15941a4a7334db)
(k 8 15 0x6f8f319e0b78df2c49d3848982bab78b90b78ad1f2b295d26cf315616e2ac524ad2d66c415ab2aba15ac08df384081124c09b1384cf2d42d453847895344438f907091e1f26f85bd492dd6b1571f2a386356b0a126c588204b3116116588408468812849b09b292558448691651624095a6f8568156cdb1a26c8b2eeae83b8569425a99e2922deb28df88755c5bc15a58b3630eb2a3e08f55d8f0d39362040fe4d87328426c509122c652497026cb155c33eb384daae8fb362ae2ae5885c9027c826c408ad55c61d6b1a33b6b78b7825ca163d63594df02ded196337c8facaae88f8ab9f2172b28b1344db08b0b719e2aec78458605772d56f5245bcb38408d12fccb08d16e2ae588408704972c44e48d344254234812d51f3cccd)))
(br 142
(k 8 16 0x9d0b72e46083c95a0398f24a8b90950d5284b598212a7c93212606a9deb596f2ac04688573cb7b0e5f93f23e5b8d991f1592d6cf8acade798b7866ad654d8f05bd793842f2d29aaa38ae96f12a18b2cc5099a6791612a33424dcd2f20d55e4335a56742145f8b90871566684a8b5953244d50a992a609421b627e5bc2b4bf3841b6669421e6608d51ac05099a6da7e59821469c594a6b1e6682f9aa6d86d926336558b796e2dea98559a55dd1f29c17eae8bb10a2d61f2428244bf24c54c775e419a1a9962e4384679cd2842ba17e669c21c25b8a996b28e2ac5b91656858c8508719e50850ade574951b32ee0952dc16e669022ae499e62ad1f0872ccb5)
(br 122
(k 7 12 0x14d30e1425e463c1a579334a70b95ac2da2a66689d644d104099a0b522c214174469650b35dcb533411a534b926579066aa619a2d5570cd67d6b33c166468ad29a14e54d872665ac274469a215a234b796a708a382e4db1422dea996b29c25499068d792d6a383356b1426795322cd5)
(br 102
(k 8 16 0x5bcd98b7ab21426789f8cf29ac78558a10b72fc8f96f18b63d530a9b322b4234f951c31e5b85b9aa16e7983f8ad166558ab99f33c54c6a8a999e50ad60c5b1eb585bc8754c5dcc793f2de12a8f8b796b3e4b71a714d5e463c53458a3e16250b2a15929acab3634e63d6516f0873bc8faa61de10e9fad66d94e1e62ac214b599e1a511a33c8b13f5acb70a136d5d0604d29c23553f0bf18f4fcb70bf08b3547ca8e998b68e10a70328ad14ee08bb16621c2cd6d2142143fa3e1762cc60b4a6d8708204970972fcf3234214b69a505c95312ac89022342356b2dcd108110e2a61662858f33c63cab0f316d33c2da67956b58588d50cb3cc55a8e2a616b214a3a7e11a3f83e4a712a5f835949196c784299e15317cb18bc9635dd1f2dcb5)
(k 7 13 0x3cc67b4a36c5d8d2a8e1474fc870539b6b784396a16a2dc6daba16e14e2ac5b96d16d2d4850508ad5ac5a85a8b715a6785084596a5faba2b22da6758f08b51d6f3842d45bd470cf5ad1308b1222d433cb791a2665acb1ada23e2d436663ca396b5b447c95235a506156b2663c817645b0a3e44a922a680ea59c5b8de39a34a4a9163c83c88d304508b5574b9))))))
(k 8 17 0x23a13b3ac3bcf905994d1a52dcb69a216e5a9e633ccd0f311a1225383441a2a69024f8a7081199244ab0d12dd1f19d23e1a2599120f63cc4495e2b25cc2b25ccab17427c174ab0d454d3928459c28d8b1472bcb59650ba5a8578b999a4a879859ad619e2dc5dcab09d9772ad1f09513b204f33345195a09129c3663995a0af5bcb50c08a12b44aaba0ad54c284a708b166b585096a6688f8a316a2ccdf474e105bc6f2bc58c0de7995e4d8638b59e61166799606f266578689965cd471470f35ad3b19d1791f25746899617351caf0af11326632d471264d8ae9471369dada12215e5a8a98378e62e651c1bd332bc5cd6508b4ecab09105a8a11e55d24ce1049ae62e69d8b7aa62ba334a9a6628e5bc5dcb593b5745bd531be559de2fe2e6ae86695d4ec1cca108b2de4cc2755d03c916669561262849b0ef04d99a59c8b12e2eeb7854c8b2ee5ad5d0b5344cb2dcd5)))))
(br 156
(br 122
(br 112
(k 8 15 0xa68d15a5890a72d2b282b26896ebb8bc99e09b31eab8b70b75358706896f5a4678df54c093156a998e1525b83626a4bbb1a625732d25940af62d7330eb69a229a54cb6a666e8a984f4c796954ca68b6aae698bd0cf2b22f22d2b3a9a0cf5e55322c5641a619e598af55c33ebb88d5656d15954c11f2cc6d10a11ac685b8af3754d345231530b494e14eab8d15943449eab21bec282f437ccf053ae663b7e1bad4a9a1be2c6564b4a7a4cca14dc1a62342d22346d19f214b9091b3e594b194a14658cb48852554d1ba27434c31c69ac61895a436cb4b3e58d4d2f40ab1b4214d11221a252a9a2741560ab23c6249b34cd2922274bd0919a633c14a4289d2dc48cb918331c48cb358d6d02ee558db0cf48d6767ca996561541)
(br 109
(k 8 14 0x2845b52314d2ca6986952326e31a4dca12f412e5e9ba29a08f1425c96354c26cb685499aab85097a0b99021425a58518f30e5bccd54c20466aca69830a50aa6142b188fa9a6e8285952c626c31eb29a69b94e2ca2ea18d645531ba1bab2813e4bdc93756d5cc0a9624d31895d43756d0669a6b2ad20dd59431ab2ab22ce58c58d575b42f4b6ad22da5e4bf9872e631667d671b30b761d635352308f047aca69a6e688334ab0cd2842cc312275692ca5c8ad1690baad263553334d337c5b412f30663cbd25c2cec79a62465c852864cd12745e45e44d92e50c34d6709b28634ca12f5750d32861a234c63adab282dca1ada6eac61565b412ab19a60ab5b458cd359c1a6b6859c5b48534c312b196e4884b8da688cf9633746246982cd7319f59c1b5635b4bd53541)
(br 91
(k 6 11 0x4c81a2679462f25dc6786345196954cac8a99a2b79a6918b682ee2dac7ac659418933cc7aeaa99a632cbd0b297a534d150431a0b1a8267ada594d12d261cdd)
(k 8 19 0xa18488594bb50c61c564bb12e2bd3534477855cac91a2aebb8bc9772ca4c83f84796f345530abb1e5bca991616353414623cd1177265530bbada5955761c037adebaac659453459d635b454cb396f2c6b4a826982cc234bb09734cd133416d55ca988b19a788ab0285732f455c4099a1911e25e86458d534991730f2569a60be13221428d433746442aece98b0a359cb9851a86b6855d6d2ee58c5b57353419b246abada534535736345345b48d5a4ba8b9848d6d55c28d530bbadaa1af27885da6e68826a0b31756d163176469e21e2b485da6e688d315a10266b2a2a62c650ca99ba0b33c59b1560cd15ab49a62c69b9be0c7aee594bd2da1a224618f09559cd3142ba97a5945b4dd58c2d2a98688bd58c163375230bd2ee31e2e56334d6709189b67c26d632954d504cf))))
(br 110
(br 154
(k 7 13 0x17f17f2eec896f3120f1322275575b4b28b083cc70870a762a89d93aabafa15e67c60833caf3c5590af0bbaae3520bf3cd570e159d3b5f418316f67caf2aeac85e96f17f55c2fd7738455c33d6718b2facfa7691aba0af55ca9a660cf5f4df0bd0a554ca68b08588ad13e2756d2ca146bb8b285fada36c5d8b69be9daae2ca898ab97717f44cb682bce113637c59c2fce167d3b57587)
(br 178
(k 8 15 0x6f8285a51a6ae89d80ea254b74ed5d3043123444f84c9b6609d604a96e29cc71627088993b08d1be68c4d987282b6837c67a7628275a8617e14328cd10ab0ab31ca10af1465e85195a708da18e37ca50b98ad384508a51320d344c578b68eb18d33a694d19c21bf3ad59050c95384b1b62b993716d1373858734469469865c63ae60c11e62dceb34d5918515315636d7f04a84a9425b850827c5594263ab21d64ecb198b36d730ebb82c39c2ae844cb196e29458c6884c9d6b68c68eb50c2c6614c717e0a52fc28cb70b731cd105b8db36663d7317358cbd1420a17144ecdb574e1504850588d336c9b89b9c229a5b89b02eea69632dd970951732144dd590955f4e11b6ae84f8951622942fe54d7326e18e55c5bb0e162b49c22fe2feb99875b412ab4a860c114d2dc589e6469a237ccd)
(k 8 15 0x1131631636044cc68afa26661d77063c5bae668ad270a9a5840cf9875cc21453aee7098103842f51f67d411be4cd6d0e158c17347d6d2c675959535850cf05e8cf5dcbe8ab8be9d658c55d3b625a904fae62e6bb8678bf55c60cbd1832ee5086d8b719e9d9c22ee34c5e860b1211a16e3a8c591f2f56d0d290a54c234a99a627647d6d5642542dc568a90c719e57ae619e9d8c389d89d95ace85b853541159316a98d63a573214342564276388cd953282308d63065dccd92314d5ccb1ace15616ea08b24297a19e156578bb96331c18e3697a509c2c2aba0db55c33cdf04298e2f46686346756d5cc30a0c295267a26cface10ab1a8217356411f3857355c19e384acb1ab38ab9a55b4214c6a822c65b4d2b0e688ab9be0a99567085e9732dd33534a5)))
(k 8 16 0x4e942708bf1d20ac9b6142a9a6e095142708db48d5d0b90b29723ac234e1574246ae916698f10b48d30d348d652ee2ba153384aeaca30e30e5a5650d3284db29c2fa7092306994248cdb06d942ae8ae9e2ca8295530a116534cdb37c1a2918689e238258cbb8708644d134d730d13c4ae867870a4625c2ba7095615747cbf11f07c9b63cc67aae6992a123384a50b18918db55c579a2b6b2a0bd5b43e4b38cd9675a4c39632a61a24cd7734c34d371952ba918688bd19e78aea016d36cd15cdb934c1b670836d571e6226c786758f54cb197734c3bc2dce12fd691630d15b4b4a46b2a9a66836c183564245574ec579a291822ca116d3442eea68688679a6ab8c686d2fc4ecabababe9c20de15d3acb78cf0e15dca99a61e2468970d3284558bf0ae9b6c382bcd115915733c6da761654ed790a994d5e454cd138414270855ce15dc1a25796719d384d2ab22ae59c678db4ec3c56d575232f535)))
(br 153
(br 154
(k 6 11 0x4fa861e6ab95302c2324eb034d9f584e12d58102bc1e6abb166e9d63025e82eea6b022c234d573855d14709f0a39576046055d324eb3057d0469a62cc61d5315330e6a89f14929a1aaac9672acf1)
(br 122
(k 8 14 0x3125b4a985a89f06f9a6a38a695615613e6e8a395334ca95a41c25985ac5ad6d5241a6369751e23354d2ac534b682a48734c5583c434c57aeea68698bb83a97d534a95b56916a1a62d25599a14d2cc2a4cb08f34c34cab6042a432cef19a0a90b491e66aee69aeaa3821ccd1692a4ba851c56ad2b6821cb69a65d4659dea999215634c32c2f4ab0ab22c3bd530c727c2ce6589b0a734c558c70c727d6d3c464c6faea0d30d35d42da69869aeaa990e27c26c2ee116a3ad237c14d5a4c391e5d55334cab334d5)
(br 166
(br 102
(k 8 16 0x9b95e55cb98bd0699f251c51cc91371ba0c3ad65a4e12ac2acc927c32451dad1492342bc699693e4b716b2ae5a4374af3cc28e1c2558bf0469565b95e2f42fc604853242acd35dc3746485793e2dc2fc6585495e7987897a52b4a0dd2a42fc698468708c0b0e6e8604e11813e57d1af26e6c454992a48558d296eb992a3020309566e85b9c24a8604302bba862fa3e9ba7995e32c62ca18d784fa86c085dcc716e16e699a511a2fc2cc2dd5d0e12acc90b71a67cae610e27c2d67095654c34cae9e69b821cd30d33ccf1215950589a626e5585f8d35a43cc5582f5692e6d6861ceb27c17ab4aee18b5a553325750ef04d9562dc65ad212a0358489365597a1c21ec7995e2265b4cb5a4bf0ab3241363cc574ab3845ac79ab29b83ccd309b1a655826cbd0873bccb3c4d5)
(k 7 13 0x2bce10759262bd9506045792a6e8758638b715e708658ac8ab2bc2bce1355a52ea4e8bd5a43242dcc58638bf15615e694b7254e10ac854cc7254e109f05fce167474b2a5b8c0b0a2d62b228e89a6e50434c2bc2fd772ac2544c4ab504b70e11960b7564ca8e12bd693543842dc9518b3ac16e559aa6493a1591411a6709aa5eaba11311332c34cab1692b23cc2f56b26cd50d5294f1))
(br 94
(k 7 12 0x28227e5b8a0a8e34abb96a1d6c28b996905b97f44c2cea0ada58d6b0b75645cc5b54118b14944c5c8a499ab58b5973564ab059d6d0ab385410bf34d7709b0e15045b49b956282384669a60bf2ee669e21a6156709595a547354137334558b935553)
(k 8 15 0x30434c5b8b50a916ed28ceada758694950812d45f4b733414762c9f0af5dc2825dcb595331c2dc4f87995e668ab97e18e2bc316549412fc13f5acab5cc1a62a5412dc8565412a2ac9f13f60c654b9a82282bb8b494151c18b5849f17e2bd7d15754cb53845b4564b685b8798bf4dca09c24285b8b98caa920bf6545ccb7214e10e16049507714217365485334c914111351c0688c12bc6982bccd2fd472a6b48988af16b384070aee5595e5ba822b2226a3a6ece8192bb8e11772dc2dc698bb9c233ab6a8e58c4c45dc2dd312ad7f5041562ee4dc8d1a68999509b96a708ba99a1a53857f5ad490d31693cc5b4ac99551c09b44d3708734d6b09b0bf38469aee2da26267cd309b09534d8b2ee2bd9b55c38414104ea82c195edf8ef1770a09772bcab5fc9f96e0284af274b695617e0a0b7e578bf2acb70b719a65862cab34d6b5ccd5)))))
(br 159
(br 120
(k 7 13 0x2da10e504d351c5352f3d4529920f316a9e87982c4f35ad4d0689e62ad6d0c928e27c5b4bd574cd029d4d0459a650c779755ad590c7aea5a53114705a9e60a397ac8ad666ada14232c5a4b69262c45b49f1634bcf502ae5a4d3335592c604d9e651ccd5b55d3545044b9690bb3245a57305ac5a56d26c68c5ac9b3bcd55753b)
(br 155
(br 121
(k 7 10 0x19a2e6a6869869b022fcdd06e8a96241b63558955c0c49b660952ae8a685e58f55c69d5d2de1522ae668a493257421c2749b2d56b34d1d05883348b0996cd1d08b5956b1a2ac8b98dd1aa23a5a82d55d2d618f2d4b5a7a13a6eb0204285092a2d55d474a90d10a1152ae85096ab48595812f223a2d25096a2b25945cd812d62d55d334e1)
(k 8 15 0xcd3840ae98127431c439822ba5a9a62a4192549de5ed1d021d692f6698730fe26c5499a0bd2745a4bd99a3025cd5d1813165a9c2558624dd0548b55a414264cab574e1069aba64cd51ea4985589716960c25ccd14602555d2849d0a13345742d63999a559c20cd182c1866966142142574354c11bac48cd58c9b0f51a25042ea594316538a6ae6c7b2a37c1655cd8f5e4cd18223a11d0ad3d44757327426d8f5a42ac55c8f0f51362d22f94e2e631a345651aa4399ab5855c4758162cd38634a4b4e34ec0ac623ab9aba698608575852142ba50aea0c929c6cc285895ac575412545288e94d0a1574dd16b2822e65d55d15d282b197a1735aca69753d42845282851d5d4336ba94d3d4cd2a4db))
(br 160
(k 8 13 0x51cd50bf85eb0ad885a9a50ab12ac2b120ab60c63cd31b35ccd533a1aa09b354db1891732da5fd8f2dcb5ac68e96502f4d52754d01b6b192e2d416ea38a396a699ea0d52dc648b19a637c5a85acb72ce18f36d632a46946987a9be1421a65ccbd2a4b3a8e8eaea036cab2a44a8c19735d4bd16a0c4a9216eb992a0a12145cc31c5acd3614952743065ad491894ec5ad732d4e117f0a961465c54870b2a2d66992a1a65a89d854b2a2d65fc67d733062da2559521460cb52ac5b5753240bf1565a9630b512ac29953845ccc28a93122d4eb064952614264b51c2b69ba19b36c7084d8ab055936b68b5855ae6698b74741b617eb5b1a31ab98b689b1c2b4a760d31368e93116d1562da2acb74ecb50db0b75ac2d42d58d4ed633555d)
(br 180
(br 110
(k 8 17 0x14d1ea16e4e93b04e8548d5534e1195474b2833aa38c6a9a50ca93d56b0549c228e28e534a93d4b29a22766f87998301e6c4b2a4a9653ac30228466cc4b164a85b9aa594e15743122b2302b29d6ae96d0d51be5945ac5b94e8e9820c0ad6284e1016ed9b027093b5947a814224c55a8e2dc9d96568c16e5091f3225b5952d662cb396347412a3024ecb2956708709d6ae96a11f5342ae8e94d5ac1a4d11a557450823e6d96b34c2542b4ab3842768f96e2e63e87996b50c50aca18f16d0a95359536c2dc69ad67a8a18e11e627c559612d4cd)
(br 105
(k 8 14 0x66aae316c7a3a31e2ea63ccd3d40c11d51f19a284335650568a963c63c4399a7a9be31e37d7915708e8deb9aba17a2ca7a9a22b219aa682755918b334d50952ca67c595c71596742c4aeae68e82a4334d53d42f47a863d8b2e6aba3a1eaa68538d1182b288e8ac9aa5cd5d36c2ba708ac95d4743665e99a18b19aa69ea1aa47416a569653d5632dd6b0952ca1aabc8564cd5ac604b514d0a10a90a1334b555c534b2af28e84a8cd19f2e66a88e96a142302cfad6ae9e604a9792d6a699a2f22ae6f9aa11a2d637cd53d43029e8c4ada3ac6a8b699a5a86f8b5b665ecb984383d59f22da309507a9bec285b952335950c7b465bc624c8ad61822acd9ae65a83d4eb1be0cd2c59f0ab2d57947466cb396b57547)
(k 8 14 0x1951730a72ad6b1be6682dd3116516d354cd57419a2d56b0f333662c3856b57458cdf4f4306c29650668b19526d8a695d2ca7094e19a32a594e15ac2cc7596a1561465a9be15603993b2ac9d3bc274cb3551d0cd0a92ec3341525b59536c1deb9ad62dca714d2ea234d116b0eb51cb53d42e43bcb68b74ec3bc32cb73342ace10e116d3cc196669aa1aa4d8334d52e451c799d619a5ea9a15d2d6594e11aa0b5574f34f428e29c3bd6b354276558f31921aa5b8a90d53055d0ae96b1aa5b99a1aa2dcb503022792a5bcb50b30b322ccd15d16a5385a9a518525430a2b4a1654a938451c3a8a396a354df474bf)))
(k 8 15 0x1315742dc5ac58c254eb5754d16a668335810c115729d7505b5812ca7096a0ab16a0fe38413a778d52ac60b629d8428758384ab28c6f0a9304db1570ef2dacf8b55ad5d47417636ca70cd1755b43354d2a4334b29812da5a9ea1b60d29c2c5ad62d630206958f214a70d29b668b2a3165b56b16b1e6ae99aa6855ca694e2ea6c4ab8b50669576cd8d1752ba55d8b06345aaba524ab0d532a5d4d296d21d9f5ac62c32a669b6c785a96b29a19b3accf838250b3eb5aba7985accd049aea5aa8e8e829a6a96533429a6696e19aa38a396a7a9a605245b56b6051d2d46546047a86d98f25e302b5b2a152654d153416b324f55b468c6cd6b0d116d5ac9d9631996558d594cd07984eda519765433a9daca5b87996516e699d61ad654324cd5b46543166549530a2d58318127662d9b1c116a3824ecc5b0a316d2ad616a0b52acb73541569d963594e1574dd)))))
(br 174
(br 106
(br 90
(br 195
(k 8 16 0xa082fcc496d1764fa7654c3345c855a2617664c8986e8b6a824dc9d9e658c9b09f0bf24c10a2eeb28a1292a095709b4dc23d3b3cce15ac19f3cc5246f95659d6b34c6486984f8d32e44f4ab8b293e11e27c27ccd5245b49896347c2f64f9894ec9b0a49a670879812663aee1bc4f93b26c1364f91a57a460b9a4660d1323a5dc5cd6316b23a6546accaaee17a5fd635241429184fb062ee65491a9298891891ac62c6226a4ad69e859427d733855303124995e22648c8b05d9264fb5e9d96e0a1594a98a99c21a95dcccaae0f355caf13d057b521654f5991f42fc6f84fa3eb68c596738413691af29d8ab96509f09b3c53b4c535)
(k 8 17 0xb75dcb189713b0cf8cf2fe7096d50464ae64d42fe4989da6a9b85ad3723e25c9b1531ab38424c5ba7628e4dad214223c4ec708b72bc988cd1721424c49d9361368fa462762342e6b18bf2d25b826263a4628e5b891ad219b5a413e5a4b748d3b09193b27c2fc934dc9b0b90af06b26c9a93e31cf33042f45ac33451c9b2f4659650cf5cc8f8a6698b285c8419534ec4999e17221ca48de11e24651cb92bc1f4374af08516d1065791a173214579c226c9f23e2e611cbd8708e21165ec8d13634c771350dd196578378a994927c49853977126b284195e708cd16f09b95e48d4926c2bd1f31c1361362dc7d11e89844a3a14e26c5948f3843a44d8499c25787099a5e95609328e26e5a4649735ec47d6d1374d45b45dd732d25ba7616d5042dcd34c436a5b54109b4dd1d0b726e3245a54733571))
(br 120
(br 102
(k 6 11 0xb495632c1562bca122c13ebd94e11f22419e5e81ecc70bd33c48c9507927d7b1f45bc48d3b16d2924ed6b22c9b13b28e0af17a285232764d82bd2322cef0564a133ca992312308f2aca70cb17ab485ea8e55cd3)
(br 137
(k 6 10 0x6f15e37c0fa23c5b4af48c11e91a765d826ebd9770b5a6eab93e2d62d6a49560bd93e5d82b54909f2bc5098e2da5ea4609193e33e4997632c26e4f95e13222cac97e9d93604dade9184d96f2acd3)
(br 152
(k 7 10 0x2ec79af622caf1962ee698b7848caf09195e9daee54cab9de196336b395317b4ec2bc2bc608d366d574d464c6784a8cd99eab98319d0bb17b31c5ed4d12aaba462461235dcc39a72b2bd8cd8bb2462f24c8df0df17ec3aae9d818ea4a46246bb93b58c9b)
(k 8 18 0x156b985ad4928e5cd6d16d26e1235b55726c2d6b998319e3cc9bb2e29a1825cd495ec18e132ab89d3cc2d6ce9772fe2ce5fccd860af6ab8ceb16919834d4156918cb1e6324a395917b1872f6798624c6ace5dc33d8b48c5ed834d40b48fa0fabdaee559de0cb11f2ec2eccf149316c4833d235e45a45a4bb0ef13ebdb7a2f6624ce833d235e4de9692bc7d026e91af62d6ab857b0e5e42f6d29355dc625631f42d64993509bad655cc39772c65e523265a90678bd9763e848c5f92a4cb2a2c62e25e448d7b55d591be12361c19e91af64593611a2e661d6b1232d6bd8c38c9aee58c2c6c38bb98748d7b1231232bc5f8df30eab93613615726c930af2b5695b53b))))
(br 102
(k 8 15 0x2c25ccef0c72d25b82dc30e5ba7627654c79ab21de276284e12f654c9ead611322d475a4bf0c908f94ea6845a921e6196594a6ad6316a99775a41be558b71692c66db0e08b55c5ea8e69826d6b01692ae45b16ac96354c5bcdb0559be2fc67ad617aa39a618b54c5acd33bc51c698f3079ad217a31d6b2f651cab3853709b1475a426c2fe4d8f20c126cab0af5a46486786393e5085d85e9560492f49b13e46af607926c26d6911ab68638b7384634508448c10f22849b04d8aeb485098e77815624af6172369570bf98217e34d570a4ad617f5349b2764dd7b18ed2857869aae648578bd5a45ec698ef284a71692ae63433a578d316914d26e5791a11a1871e44dd6926ca15ec1e42bd692dc62c5249b0791429d9de0ab16ce689d0af2762f56909d8f21564e9427082f49dad2b68ab93b05112a4482b2254892f5690951564684f8af0468b72bc951563c85cd4d0ef30e9d8bda8e4c4255572e5a522d23)
(br 78
(br 180
(k 8 12 0x26e54ca10bf44c70931089a8e48caf064cef48c2bc3cd8b3840f3384af32abb8504af5b42fc578bf96e8985f8af4c59d18b32a16ebb8569870e12551d0d329a44c18e9b9c22bd590bf0ef38489aa60b71c28e88eaee15eca96d504654675534c5730f314744c2bc698ad1232f4e10bf17918228e509a63251d1534c55706fada6242bc2ee5397e37c9b04587d6bc1f4af2dc30648d4717e0bda46a39361562bd37003cb4a5b8fa2fc9b48c64aee7783065dcef2dc2bcbd3853b)
(br 171
(k 6 9 0xef09d88995ec38e13740ad12a8eae644c709a60f326c8985e9c22bd370cea6a26a9885ed592ee262b693619f1365d84d97e9d8b68af0ca8732fc379a60795b41bd7b26d13053837942638af38523)
(k 8 14 0xaf3bc44cb98e13745aca39a6077ae69d86991351c79a6e1134d47081f4af3bc44cd3136918b68988bf17a2464d91334c70a8224611f0f32bc77a463741365b96d5053b0bb1352bc4d4bf05ea4669a260f215e34c5b94212a17f2843c96e5b42845b9a6a0a3a26e34a374a081824dada136ac91a9d89d9410bd34c6953544c26c69a3a3682bcdd0bf96f2dc284bd48c1a65b85b95637c1365b8a12bd413858d02ad954ec09b1e6c3a763844ed133741e6c39a6041a765589da8e9b8458a10bd0b70dd2fc6944c2265b8fa0fa30ab685db2a16e898284ab5647989d9365786484693630a26ca14c41ba2844a96e2f4e148d7b1230acae658c2e65582845cd7b2ac49ab2918f32bc5042acb71a68e8a489b95e26c12361caf2fe5b824c4589f2dd7344c0b595ea08b38504af5dca996f48c565376742d6a09371a62c609250a46a489184f8af2ac48c5b864caf2ad4105797713e559ba34d73384c7)))
(br 155
(k 7 14 0x77aca1deab8af1932d69a8ab848ccf28e5796326d590246678f3624352ab99d5ac9b0c4a46698cea6a54c5a54705bca131c55cd35651316b07d11a2855719f58cb483e9590498f355d6b1595e53504dad655ca99733bc07d3524d99e1764f857956bd85d85ccab0c4956919de0499424f8950da4d9729d825c508fa11e28426c9534c26c34d475ed1d)
(br 145
(k 8 16 0xb284f8c75dc2859b55c1f4bd85ed7728e61c5b2d218723e3b84c91a2f6678bb99f5a5a51892daab8c384faae0facf8ab99e2ee67d695e53b06797b4ec63ac62ae2f633a176aba6aac811acfab2a4877a8e2f6b18bd827cbb19e2ad350d12dc2d2bb9de9d8264bcb5218b33e2d83b8cf69461cbbaf25a4ab8fa31a5ecb4ada0fa2d64ed8d0d2a92bd8c993b2f2ab8378ef2844ed690bda7a142a498eac85ed491774ed6317b2ae2842f62d91a276b49634c49b2bc27c2769a8479a62f223c988a10cf2f433d3b26c9901cca12fca7024ca11566789d95726c7d0ab8aba92326a393633a33661d3b4d45ec524c72dcaf44c4ec34c19b4ed6d26d5701f5654ec0b71f53b2c64c5a51632857b15727628e55da51652da55d795a4b9)
(k 6 10 0xab1e64ec8e93111d15310e988b934c23ab58abab22dc1be69a620bf37d3d0d3276a389d89d9534c412a69a3a64ad22ae5cc2fc3cc16e3e9760fa5595e16e27c5f8df26d3b0a3a260fa34aac84d8bf5b53b5a4dd)))))))
(br 154
(br 110
(br 117
(k 6 10 0x18b16d6fcf318b54c9d8ce8c3aae2bcc597b4dc4ddaf0c91e62a61f4db5bc51c5782a45ab5e1e6578fa3a4b7afa17761d1f)
(br 137
(k 6 10 0xe238415e18e3888b17e5e835ec093b48cb72a41eca98558b717e7087089196e4f96a13b15e5f8b515315e2f627c5fa76608b399679854cb52ce2d62d65a8bfb2616ab789d8b55ed370e118b6043e9675f4cf)
(k 8 14 0x3026d99f1230c495235ebd8a34dccf079982c3855c519e63a4bf1be09333c55c2746497b33ec3859cc5aae5ed7d3cc2cec49770bb13e35e26cb70c13cc6742a56733d7b067b3a13a33c64ace336b6aae91827cb69e62f4b50234bd17b2ce67a4612a7984689197a3247993e518d283699219251b065784f8ab15e34c2bc5098e0bbafa7485dc9d9675f5b11773160925e8ab95e18b6942bc5f8cf5f53b5841d2c597d30eb28c58d4aca5b5990b3ac22845dc798c598728c61cab1c5812d454c6c461d671532cec089bb3a1165095a17a55c30ec59772a6cea9a09327c5787999b55c27cb3a762cebb85faa6b095270867c33c639e2079982d794d5ec326bfaae1e64e95e15e7084e8c1051a463ccaf66c38455d7115762cb785bd232bc55d7f4dd59)))
(k 8 17 0x4c4ab8264538af3240bf4eca93020a96041ed3b0af152ab99213b2ee549575f4e102a655ca14c4db1a634464982918c084f8ef1be3a468a7632457854ccf17e32a6749d9652f6152bc85e49d604c909d9812a57d3853705857755c75931013b12668a26798c91f4c081461a6b5aae2caa9b161472aeb08852a62f256851dc52858109b12617e1eca31562a612a5f93e3165e4d10bcaa63165199e9d9c22d619e9d9132bc32455cb79e61c2a99d69b81f53b0af09e9f560459d3b2fc161254bf3022da5fd575dc2845dd5754ce148cb50a999e19e0ab33c7995e26d3b3c459436ceb0548b5385770e144c1466d82a6bc93a5bc2a4bf3ac27c6795e44c302508c90c91421465f89f2a417e54aa60e9594bc9812a613e166c093b584b5385370af0549425dc3245dc9d059cbb97e9d84aaae5a8ce9423d822ca919217e584b554ce148c5f4bb8aba463360cf28d3b0b693e13b5dc146ac93e5b4d148caf3c4bd))
(br 142
(br 155
(br 90
(k 7 12 0xb59a631c5e8cf19219e16626c9f0af2acdf0a119e4ec798c3ad604aafa67862c9551c5fcbe9e63922556b6242ac62cbca762bc49b6212a0f31f45ed470638fa34d6b0678fac0b8a192bc90a312326624b30a3b8a624beaf26556103125fa76c582fcf32cc51c9d98713b2aca98f35e42fc13ec09691fca12b4e1)
(k 8 13 0xf310a2545e8758df2345941924c92a2f4d305082846f254db0ba83a9426d85057534cbd0be8d317e12a468a16542342cc9d849b164a85f97a214624a1614e106854929a4a8e7ac20a31bc604b98c5a762cc5092a08f724bd61419351cb59533bc66d975d4c92a42c26485e8284c73842a47942a47d6541a6ba95a64834ce117ad290a1722926381fc55a8e5ac1dec38ab36c7097a1e636cc10778eb32e1c2508d3214bd992c2831ce10b79c2698bd0284ef2f6ca8ca9520a129cd332434c34c509c21d63843acef325852549d064b2a175324ad0bcb4a324508798539b6ca8ca1a55d4750c919e0cf2ac214568a136c799a61423246d9de1562fa324558a12b4e159432e1666d94e3bc33d7b254cd))
(br 160
(k 7 12 0x5cd9723e4ecdb0b39b61922847788f9671426daea185214d32f43624286645cdb121459ca4a9a32ac492a7085cc2dc2a4638df5b4850db254c9095085284254e934c36c11f5b4db1893ad7508534c18e36d85254bd014e558c9142c296d21431c1465b8c705bae6ca99233e6992a7093a032c5bada7585c9a6648b383b8c3b12a48b69672fe276b09260bfb8aa490a0e24ecaf0e2a6238ab38b0966b984a97a3121f4a1384b5)
(k 8 16 0xb516e16e668cf1be0950e2926624b69a52d53b29a0ad2da254b534a346c28cd51ce116d34a254594ca838b2e0eb2558516d51d5304abba01bcef2a4950559be32c7596a3880de7792a5fa761952554d06096e384778548152708cd534a493b73c0932a4711956a5970bb1d63bc67af64a83bc54a9aba85dcd8a9234acf8bb9533acbd82d6a4b2aab828d7732e1c2c38608953acbd8bdace1853bd9f4ec2a6758779b61ad2b459c950fa70a9a4282ad491d60cf2ac75a765aae6648ca8b7ae6056b2eb4aca0ca9775a4c916e5a82545a97355d9b0d3ae6c3833d770f3067aee2d56f5f45dd8717d19567c67cb796ab5a9202ad8527416e6485f8b92f5870cf23e4aae634a3242f262cad12ab499aa682ccb50b35b412a5eb0a5e4524192ab97b2c2ba860b0a2c21662b5490bf24c508cb2d57d51cd3)))
(br 110
(br 178
(k 8 15 0x2dc34a91a924dc7986d811a798c92bd7b02d93e09f3cc234ab1465796e9d8d793b04dd593cc5b9a61b62b25bb4a2fa2dd890f30c913e9daf67582fd3b1a62f467827c899531d65047d2dc2bc6253b0ad33c74861c5095a2764296713b2a67492630e33c69ad6276276b986bd3b61ca98b59874f44ecb596350434cc397359cb703a5415ac9b9530cf4ec33c33d3b62c0e22dd412fa4f5672ace12d411a4f8ab1a615a2145ec952d21a2304750956944f427c459694ec22d4d07f3448d13b2d4b70830a116a254d30a109b1564097d2b2468a688116a22cb733c35247c50b2e182205a536c2ec23425475a9225c5593b13e29cb73242dcb385f8ab16e2bd9d1422d42bc61c2dc952d65a86383e96a559d21a932a14e2bd8b0a7674564ab16b5ec2ad814dc27c538af15618b29d37534664cea92276534704b5a92c390a1690812d42bc8b1ac1164a9d2284ad384cd)
(br 90
(br 112
(k 8 15 0xaf62c2843d97728267851d8b27c62cb384f95729250416e4f8b397e14667a76e2812359d415cc1f557292ca82a407d6949f1e56115abe82d2388721841c4d89890505b1312c2ace2c97a09f2820ae2a589714a125427c2b4bb848d3d292c488528415abe81e6abb129b86056b18148d3d62c2922c6b9b5ea089181c4b1ae6a08c0a8eb384dcb994762d531fc19527c69ad617ea386145cd95504b702dd735044f879aae4dc2f44aa8e0b72553b5f4e917d14148c7982fc5724c48d531531894ec524584274e95ccb38b9ac617e3a53b504b702dca31269d85b97d2924dcf30bf15eb58bfaa64fb0e2ee26e5dcb59536042a69b9770bb9d2a0ae619e2bd3b04f8cf504a38919472e657833c4f8e22753b59cab)
(k 7 12 0x870fa16d2649b16d2bc0bf2649b4ec34c4d97a27616d44c7d2ac204cd13b1d62263d81424d8af0fa9d8a499a51c9f0c3a76a987583e8bd44c47d6d15ea096e0e28bd154694bd81c4bd6247d1a61532f4b98a0aceb6a260d32845cc85334cf))
(br 194
(k 8 13 0x2ee0b74ec509e613e2b2509d644c27626c2dce11ac385670eb1c2508284e12bc4ed1f2742bc5e9e20a13ac7886791308d3aca90bbaf66242f51304f9829db5209d936bd8608a911f16e649d6c089d829aa099e498af0af62c29c5244996e2bc524246a095e6393a1413a4a13849509d864aee54ceb0bd8a93ac17330e9d95257b2a1af33626d7b0c3b2e75b021773ac61cb9b1659d6d0cb18233c30e5497a2ceb6a262f615e918bd8af3244ecc126eac83245f8cf4eca3859d7318161d4d18729a276b98a693b29d770a715633c4fa6e33a2e69b8684bd18b6045dcbfae6a682fc9f15e33d3b66c5ccb798754ce11b11a60e92ce638c9142708b38a1070ace898eb0e09c29d95215247d6d50485)
(br 74
(br 202
(k 8 15 0x17e0d2126504a9ae60a38d2b497b34a9d99e8982f6918f30c48d28996313b504cf2bc3cc5b9d60fa284c90b71575bc2e68989b06390a284cb9495044599e19e2826395e2ae214bf38434c1021a4eb15e44cb7027c3a4af2cea6854cb71b648d410e955c9e84f8af5242bca131ce117315328255cc0949384282708bf2a49d9924e819e2464d95e0d2558bd9762fd3b3c410a3e8a123e3a42ac9b9492d2292d28538ad17eab87495e1d2509c21563cc5249d96e0b73cc5595e2c66785ba3e2a623e33cb722d970f313e13e468708bf2ac29a578bba924ecb705cd4d2ae4eca48fa4dcb199e10a10ad48bf0cf3ccc902dd3b3cd1f5eccd)
(k 7 14 0x19e2e62aea39e64f416e36ccd0f32eed48ce85eb16a39d6352b18234cd17a28e4f4b70cd33d130bd0e92341764d82649b33c7d08f8fa5b8469520b73cc4f84699e11a458bf3353b18b057b3e15e215af17a55c2ee428bd18b2bc33c6258b55d9d5349e8c595717aa39491611922f41165499e2fd3b054b125085b8bd0af5344ed493a4e1))
(k 8 15 0x13634cbf15e324694b989db0e504b70993321473acc95b416e6996d36c36c518af16e16b5245ad9b1875dc2bc59c9f5345bd530b72922bc918e9142a098e708ce8f30cf0cf2647d14d0cf18ea0ace18e1731f428ebb99b173505c9674c58c39731c915ea0ace7081ecbf07d2bc5b8a313713755c59ca333c246ab9929d814d61c51d411414dd9d724eb0eb1024f4524e1282509520ab3cc5ac3ccb596ea68cf17f54c6d857a760812dc2dcb59c254c664a99b6c384ec9f30e17338479aeed2816b5cd4d384678a69b6cd8558b71e6292b99920fe17e51ca48af3843cc648cf5ec292708c72f65b83e9360fe6988f8a70c91f5a50a49c234ca148c1b631c678af17e7086491a19954cd34dccd)))))
(br 158
(br 102
(k 7 13 0xca96b2d4e11b63cc1c28982c25a9c2598db1e6cd84a87496a4680b555d953842d4d31de5d5530c90598ab3a4569c236c3acef0cf05a99eb58ab9b669816a569c279aca16d36cb28678c918d36cef1652d413b2eed28d297a655611952b4e148c654102678b68d332419e4d8ef1a65e9535d41924696a7881a61a6d1869982b5877a463cd65070aca584b896a1de192708d3182694b085e9651e65ab360b09a65a8d285996a5f8f35dd69)
(k 8 15 0xdb1a52ea548ba8c08cdaea549921520c9142c29c29181c2699751725b5a513b362c282eece9b1384ba952a089b91315e165324eb1a660833abb93b38430233acd8a9384675590eb3041527096d625850cf15e3ad655a435234c952ea7883cccb1d237c3ccd317a11a0c11523e9d62da34c578eb4c45944dd812d22da46972648578a08659927596e2c234abb9ad0abb4ac48d293b1856045ead616b2dd6502ad8951cb18c4ad63122ce58c6156b2a65b86256d1a509534d77156a397a2d631a614c497e9d82dd6b16b3a5655042acc38e0b0a724604d6ad213b302b4995584c905ad616945ad8516b6545eca984fad6c08568e95943022bd9517a32a61d6b0bd614b2b1213b6a4b49850b31653a58117b584c94dc5dcca8bfaa615ec48a39632d635e6257717731256a920d798762581284624d684a91a2ce30a4a8c4961694b197e3253b05189513634a598d2952b09852f523384b5))
(k 8 15 0xbd9a63841de0ef65cbd8569c2b98fa648156708d33253714932e29255c8f91a0e155cb997b0af65c5dd1f5a4524524124851f48f9924a8918c91570cf0e12bc3854916906144cbd23e4681575ad1328e36d370d4ae629cc92464f9630bd0cf0c92dc55ae634d77255a50f30ef48c6983bd233242acf104a8853249182f49b3c49f0c95dca9aea34a1576947798148c2d62263cce16946da6e16e1a62d65f9c20f35ad775a4316604e12f634c918b197b1776c43bceb14eb982f4e114eb48df32565))))))
(br 120
(br 154
(k 8 14 0x1770b35ac146688bd86e8b31a2b599e655230d53cc15216a4f97e2f42fc2bc5c4b5374246b597a6785a9920fa15e6e99617a0fa2da798b896d2f58d2fa6885f45c5370a5324a337c0df694dd16b1bece87997b0df5c55915904eab226e3e8d15ac5a8df63448c344579910cb66d8d1712d426d871beb69aa9d85b4a71be2da04ecbb61d6d354b50a73cc2eeba96d18d48c6a99e98853811a47ad643816b675a5234a69a208f34c6586eb0e29c1666985dc4ec9f09f21d232ec578cb19f2762464f95328cd12f45886752309f2ee2da5dcb316d6242ccb1264a98589be33a2ee5c4ceb4a534b68625a55f40cfa465e94631c48caf19624610e2448d26e5db1a6899e0ce95e2c4639361064dc5ac33a68ab21a2b6a462da16d27d6b09f5dc9db0e5d8cb354f5)
(br 122
(k 8 16 0xa196d1771662dea98a734c8701ed7723c51a762da1495dc264ceada689750c79a6a68b694d334132699ba29a15a5345397734cba9929186894d16608d29a3bcbb16d2ccc91be4f8a69620d150ca485dcd12d65e85e93617b5accd0ef13b6240af6fca31bf2ec2ccdf1892d4624919775e5430d9979625495f46cca18df0ef5ad3d0b107785e93654d7926419d48d7b1232cd6b19d17d14a779a2a6805e91a358de11e19d234d148c66cef0d1316b99461a22f250cb520c2e620c1bf5dd731fcd11321472ee48c7f07f5c4b5189177674588ceb1a4696617750c2c5231890b8b129183452317d50d9d14d5cc8d2ec19b2f414d5e4bd48c589324dada0604b6a7a2f259d4d16b2eebe97a2fa17a2ed773249934ccf0ac8c3848c994ec68891a92b68678bd93ea69763bc48d430bb04eccf48cbd0bd5342d62ed3d091ad6a68fa0c39764f94e1766f93604d94d2f4534bc99e4c84c9232ec48ca734cd5)
(k 7 12 0x46a262da1bf5acc3a924d82466fca7525313541366a94a15e374cf0898d306756d30e919366a8c394a5e843861c9b27c2daba8b99de29c0fa235491a62da29cbd1de6aad615311a7982cc469e64f9a26686685e8df19a678a18a919505f952235310a1aea6699e5a8668469432da5a8a73cc1962ec44c798e0ada4d8d31deb58498d313e2627994e13e6f84f8c397a50cb53553d)))
(br 180
(br 122
(br 102
(k 7 15 0x69816645837cb591a4d89515a2d4d333c4f89b96202349b33cd30d528e5082e96a5e80b523cbd14e08d2d4cf34d2302a4a748c1651a4439be16615a6f86890ea984d8c78ea5386f81d4df11e4d9aa6984f8d11432c4b598f374db0ef0ef0ef36c32a6d95223e5dc23c8734ca71752d4c9)
(k 8 14 0x6a8a1a461aa6989b82ed3d2761769b85d9ba539b62462466997a11a27651cdd0bd14736cd3058b129b9753443126e8a99920919535bc2ecc921cd30d31924685e93e1ba5882ec37821cbb2f42b448cb5976469a636634d6d33c5f49e817a4d8a31162cc870b327d9313d38a2b4c4b027096a1aa33c6d81fcb537421c31e5d4b936c6a9a66f89b81bd89147534d306f28e32c2e25a9a65e82d4d31962cc10ece94d2eaa98c78ef4ec2ec9f3245f43245f48d08d5342ea5a86f2f4d348c2e64f4ba9922e66e89e98f09e9a6b58162c7b0e9d827cb5afaa6863c4e975674c58cea764c59529c53469853992bc834c64832c58b126eafa312a69753440da1d41bcad34cdf36ca9))
(br 166
(k 8 15 0x8f9ba05c9a66d9232ec16b1c2ce9aa2d64a8254d5655a50b5815e3e967654dd2545e4bd2a413e51c354db2746e9be05f9c218b704c79a6b587cb0e0e11deb597a18f28e54cdf0c5b1eb5aea1a60a73245f8ef04095a69acabc8778db24634c34d75165694d10d11f23aa16d34cf91a2bab2a17e1526496516b1a534436cdf34c750919c236c694cb85398b2e6708ef6542466885e9b6c388f8c599763c54cef5ac951951c108f17a69ad61472fc64af20f934cdf354cd)
(br 142
(k 8 13 0x2ca6986489d19a192ba8ba9a61a6d28708d31deb2ad619217e33228e5e89b9475acd322cd50304d325466862c1b6bab46b58f34f45bc5ad3d35468c6fd6b05f9e6d98698e11aa06934c5486999a6db1e32a60466aa69b8b28709aa1aa77a765387789b0ad13d664d32e20d52d69e8baa6e4ec650db0d33547503826995a13e7799ab28354659a6a39be0c95b40a92b4d9b2a708d50699e6382102d29c235468cb59923125acbd4f465c49854ce127c19263d530d30d363db333c26c34c930a12f270833d952ea549e69b804993e5d9aa4d8df0ca9ba1926f9521994f4b697969415e7582f4cd34a312c097e33c2044f87b37ce14ec1ba54826cbf12628c679c21817056d0cb37c17e709661a532a152b696b21c23c931be698d983347f34c68cd98d35b57951cb5)
(k 7 12 0xfa1022b4e12d42847093b33416aca85a85699a6889d9bea182fd3b2ee17e3ccc78798bf51c61c799920e14ec6697a0a91b334ce133c176c39aa5a8255a5182197304d50e11de668ba8bd2a40ef354c10bb2f45482fce132e3bccd68c62458d9718b68cb506cdb517761ce10b55946a8b28384c917e568d51de19e6999ae0ad619e3842ca648624a9384b50cd3e44eca38f9354136b28284d3354db37d3d))))
(br 102
(br 145
(k 7 12 0x2c6d2834cbd1a234a4aad60d52a6b1b0e2d6c083859d0d31925cc4fa922a465c254a70d33442448d0af2a58d65419e4d8c094334c14e69a9a22665c34543665650a916b34d7514316516b152655755345aada149234548199234d52ec2c6549b614d3246d8c790e6994e0cf0bb234d50898a6b3eb59a619e3545097a4585e8bb1662bc4f8b13442ea2ea5e821d6533cd32d4f5)
(br 155
(k 8 18 0x179654ac8aca7a0c916221c67858c6999ebdb822d6ac8408ad08133a2b4c39ba708a99deb2834d590d30ad33c6daca7a84f835ebd93e9d81526f966678ef1b60598ee26cdf067ca736c8715317963c6f99e69833c5f9a627a594b53cd8d0db3360e127c698ef5ac34c384384b508734db51dea984a8dd04a8bd34c0fa6e9c2da8ef59431e5c4ac86fafa16ab5b6a0698f32e64ecb55f43856b0d3324214db654214529596940b533c6d9a61792b4e159413e6f9de8e86785c4ad5943bd533d43bca98538df1a66d837cd32e6678459e6a6b020539b6699130a9022cd533cd31deb586db3631e1a6cb9e654d75)
(k 8 13 0xbaa9a2ecb686d91d0439b6a694e32a5f4b69752d411a5f87986fb361bec78a3aee11e37d6b2e6438a38548955345acf511d2d42b45d4569ea1ea1eaa69163325957911d13d59426cf529a6fafa6785391d0ba94e1fc438cf5345d4b281d53d37c1beb29ea1f2a687a9a2be9b669865549063cdb1a53cd4961c54c1b6708d35ac5ac7984f9b668836c6055327c22c689813cd8753436d3d03cc9d94ac385346898736cf516ab689d829c954f45ac344f319ea683cc7091634c294534a1b2a538df6045241a66789f1e69e96d2d41a6678538d336cf508ea920f32d53d6657d0c0a7666427ca693b09f18d534f361c34543594dd)))
(br 96
(k 8 18 0x5a86f8acad69b8be8d286d9be13634cb51595ad3747426e5246f8b5a7a6a86a85e89f474b506fb0e5cc4ec5ab4ab69ba05ea7636cdd05bc9b3742d6b79a61ba6f8ef4dc1be2bd3b355650a11a22d606897629c579aa36d3b2629189d9be06aa769189bb4a37d870678d148cbf1a62d44ed7d4d42ca648276b5aca37cdd0d305884d93e799ba5a8b2825461cbd374b50b51be33c54a6e15361c6956b063d375ac4f5875942d4df34d1d06da760f32bcdd16a0af17e36d3b0a99b633e7987989f2d4eb61c4dcdf4d58101e675a6a5a89e97a1134f4d506f96b2e6698648b598f34c34c678df2d53747575)
(br 90
(br 192
(k 8 14 0xe1069ada568362569c20ad384cf1d6be859427cb595318933c2fa4a8a926a56a6e2ee27d873853d070afa1c25941ac384ad4dd3d32402a5894f5372465cce12f428e166709921c23122d65957d1652eabb85697354ccf34c5b42da6485699e2a6594bd34d233d43ac5cc9e95313d3cc254b9862d7d33d4730e69864863ccf1263ccd3064aca63cca96b2f2292be85245495a2d6c4a7a2f2b09c29ba3a1c20bea86a499e0f534c9d8e10e12b419e3127aa4637d4359461c1266ed654dc59d6d0ca9e654c3cd6b0f347d4916d2e6585474740cf34d6b1b312ac78678709521523849514a14333c9f5f41a69b86792a7989d8be99e2d6a99472f43843853b16b27d874f4052ace7997e2ec1a35b52326e678678af2f45b45f4b2b6271412656b0e30eb09c20cb6249d9772a651ceb4d4dd)
(k 6 12 0x16d54c51c3245aca999e7a9a60f533d371aa19e07a99e5ad7d0c93cc6a8be97a699874f44dd3502de5e9ea69863d6d35523))
(k 6 9 0x28e4743ad5311d11d0c93d57d17a6984a8bd13d32436cf52845f82fa6d9ea1925ad1d050ad634cbc97a9b854c649ea36d23)))))))))))
(br 153
(br 120
(br 154
(br 97
(br 195
(k 8 16 0x8f07a8bfb02a293e13955c374f51cebe8c09571ceb88c0aa637e0f559cb9a8a50ca48bbab61bb35672ccd9bf04fb7e72ccdb3eb697755c5bcbbaa65185bc7f9ba2deb38a48c89de69859ca691e3fce72c454c0ef5b4a3535831570bd09d3222fa654d996b59c3224e97a5dd5715739d6d0abb2a18b28c2f5811ceb68b9afea685b54d1aaa48b98699421aaa48e75141cea28c0acea997e0ff374b88294ff5345cc694b99ba53473a8a1fe2925c5772f4e9)
(br 185
(k 8 14 0x16d2b65744e8294e93fc28ec598327c515670c18749fe27c519671e42daa68ab8abb3a5bd592ce03d99519628d9d5655d17756c9d73c322ab8a1292574354674375391d23b4274d5285590dd146354d78628d53bc7f83c8a30a1274bf0cfadabfb5219f55cae95b5f41aacf95b2fe22eb794722d991471fe17b3fd592fe33e33e0ee6bd670ccb5eabab22ce5193e14228c588e93bcc11590a345c24c5e8a11d218b2b25e94616f4e4c51aa5f84e8890bd0f52844eb2277828cbf59cd3)
(br 205
(k 8 13 0x1532de5745b4ad845a9a1baab85593a1363745bc675573d4d3644077304b52f62daa685e8ad96d39d3914d1ba1ba5bc8b09966437cd3020c5988f55d6d0dd5349d6446f4c095360cb104597a52422ce70e773c645571571cecc83755715724c6a82ae23d6d302c897a284d32fc5bc7f8a49575dc5acb895d514e90b78b79a6c598530628a2a6de99f05e9a6c6869b021da2ae6eb32c885bcd30b798e34d395dc3526996f1cebd83b45b4c11772755727d59)
(k 8 13 0xa30d32922d61895b46097151cb79625741776ac4e5992c469aaecf8302a193906a5ab1829caaeb687381464f9bad587384c9ea6983746f99639cc1515670356a686fad66c581182a39492bac182ce7a8c6b3a2eeabab22de55c458ce98d2aeb3ada1ce2d439cbd13a1ce37454c5dd4d16709d5bd592f59d15328e514a69ea17f535816f45ec55d7114316662c28d9d5b43747a8c094526428abea723a5676ac374b88ada7250ca395305bd9d3743d4528ce93a3b53956474b320a12642c45082848137d571590a689954cbf0ac97e51828c872a6b78ac91e5e8ac8ef11e39c3746755955c8d05f88f15b5bc2f5571ceb698109c8992f55927433a59d6f1322ce6f8ac91e2de31656d7728cf534d91))))
(br 127
(k 7 12 0x17e2f42fce706298704597a314bf5b54d1831d2b885f817ec8b0e2754d5ccb780cf9ba2757f2fc5eb3a17e5082fec397e628a48559822ec156b998e18e5e8a698a74ab6067d6d56c2fc3149d5ed8f0c516213a5eade18a5bd9916d2de6082fc9d18e0a331c5f8e7305770ae8c295d23431ca30dd604c108d18e375995cd59)
(br 122
(k 8 12 0x2a65341a654ca294d42c738a6992c88a99572b61ce4585cd492a6cc855ce715333e6ab0e1531cea68bd16d37c534459963759105db3e1aa6456d274b1063cd308b1a233a629ce3554506383457d39d4561c18f644cb0d537c192c89a60cf9a2c89ce1a632a73b0eb6ace1aa1ce9c873ae62ee1ceb9b4a0e732c6e85ccc71622ec659aa33a0d55cd6d31464b322de54c19d63cab19d1aab7a161662e65ecc539c12a2ce5dc8f39cb59532f4534c934d59)
(k 7 11 0x5643746a8c70d534ca10df0c12fc6988b8d317ecf97d06e9d21a6cfb0ea48c89960bf31c608d10b998e6a8a497d37c1d2a49e6528b796d09f322768c182fd6d644bd0bf192c3818a5f8b33b4748a696213e2fcbd51c2ae628ae82d49d17d3142e6628c5a8e45b2a2da2dac8aa65f8598c797a1572f4c8ada19963d730bd2a6bb8cd9532ae5dcc5564e705f85fb36ab8c787399118b55cbf5b417e2b25b55332acd8cb5bc5bd870478c52fd7d3cceb))))
(br 162
(br 106
(br 185
(k 7 12 0xac9a631c10ea383354732c638b39ce9f8564e7065ace1828995916b31cc527c19f5b46293e6183b4ac9ce51c528bb98634ab58cd8c32d6698b589117721cac8c78c324c254a542cbf0142749862fc588a708b27d6b0c7216528618e951c30c30d47564ef)
(br 195
(k 6 11 0x334778a71132ac4f8bf16319f2da2fd7709f1863a4898698c367c3a5855ac35a69aa6a48628d317e16344cb3889ada488899da738c78b1063ad618ea9873b1e1864face1a62dab58c3334f5)
(k 8 16 0x254d330a0c127d710df18f1712f25b56b7045ac5bc8d04491ac79a62d65ed950d332abb9ab16f31ea9837c9b16b5ec61afea4856d132ee73834cb7a2617934cb699a0b32a669ab27a826c669a60cd34cef14717e28e77859d85326ac8bf9855ac34d770f310e3bcb8b1e0875dc21d4731e598779a20898cd6ad472a65acbb93e6580de6296327e2b2778b39a6659261862fe5bcc7a26254b18b196231eac863c8b1de668a38a39855645656b4fc12ac59770cd1cd2558f16f2f6d68c7959614d33d408b2c689b1e226a3827ed698a50c6996d0c295ace95d59c27ece85695d615590d35dce75a42c6186b6a261563156711308722c59c791362fc22c0de598f244c5898a658619de0ad1852ac10eb6966b38950f31672accb18f33e499a61a60ad0c56cd676140912b4d35e4b8869aee13e34d97167226b68ef39d41)))
(br 118
(br 98
(k 7 12 0x609763ac5f4519be29a6182fc5585598eb990a0eb17e27c5dc7f986b992617f27c27d732ee54c24c24c598c727c11666986d5831d734fc14266b0ec0851d410b396d2d64fae613ebb8b39e654c2fe6046f2e66185cc6693f1464f8792accb17318f1b95f5671675dc15aac8b398261c6b0658c3176b38a91e429a54861ace09f6c49cb2a186a997e28e56c29adcafa5ec58d7309f1be63d671732da5c4be9821662ad8744ce7)
(k 8 16 0xb3345130c359c44c44cdf08730c5198231c09b18f19b52513304df18e226688bf08d3343fd7309f9562d65dc9f32c0a308d334c11af2262fcad52427d7302348b1464f8df17e658a495261830c68ab22a42ce598c3986898bf39d7b1491ce09b2fc39c688b599689966046827d6b304b3136e099a1472d615a5184584596a5f99633419acd9732fa6e4c14c41a2498e762c344c0864460939234cb59d6d0d12ce16721cc30b308d3362fa738a32e6608bb98e1ce37cc35642cc5189b0eb284284c333543))
(br 110
(br 121
(k 6 8 0xfe6295906692eb38bf09f2c41626585289b2fcb392619a1d25f85bd0b30c5645658f5f42fc74b4a09f0e92fdbb61d49)
(br 127
(k 7 11 0x44c5893e08b24ca497e19a3145f9d61492fc2fcc528c61c5645f87486fab2a49824fcab0e91734fc4fd4913f28442c66d4322c2e63a46930419a3056d060a26548bd8a12e6858508932b26293e0be24c42c5189b284990adae6322b1949294c719d12614d644185732845f4bba920f5674bd8bd9d50a3614a10cd2b2a491a15b2b27a8e90812e2508ac8e95249b17316f3d430eb59775256d1772c62eea48b1adea18be8a1314c3)
(k 8 16 0xc78df1ea1365f84d8c098a52409714722c8d6ac60851b0e2fa1eac58c3ace33a1eab3afe26d6d18708b1c4c527c294538a392e2863a5490509a65b4770ad1422b2a48de5cc23422c6f32d6f09f1633d4159604d31dc204cb1592faa49be0c50cf9166992611634d730bd9d2a497e6185481964099a6983347a8cb0bbab26389b5bc32d3f2ac32c32c9b292182559be12632c32cb12fc1672fa5ccc109b4fccb18e2fc9f0ce82b4813d57d19635e499732b209308b20d675ac22ca48cb2fc2fcb38de2ce32cdf025d671462faa499d2e632c810cb5656f30c2fc5cd6f2922929f8c294937c37c5f8b397327cc32950b)))
(br 122
(br 115
(k 8 13 0xc79562d45f4b31422a45e4d09530d351c67d770d363c27c438815f4ad13f34453422c5b53f2c627e2344fd6d13f1fc2eca959c33e4fd793bccb0c329a5f42b4a6ac601fcad5f4b68c298727ece9022a567314b10d125430e2a429a5f4b358cd1011e45b1eb395b059cb363d630adb561b163d631b961d7d14730e31eb1ad262834e4face10ec7996050b1eb197d28e15a51cbe89559cd344c32c61433ab4a7e628a68be91a0a9b5a234852ee11ac69492b42ec9534c1662ac8d0b191aa697d34432c204c52c559)
(k 7 14 0x4fc26d870564872ee5f56f31e69a1631a58c63855ab20bb27c14913e162b5976c38a33bccd13f162314df3fc31429a628da18a3e86986fa261e434d590c6a2659c34d593441a6ac932468468df28444c13e68ace226a69521be5a80d6b785dcc8902518b5a260be902638df59cd31965683fcc3a9a30e568a995b03a95ac38f215a14e7fac61de2d251c102cfaee479a666823c116c39de668df2c4c3))
(br 102
(k 8 15 0xa310b2cc469fe2c642c599621a655827e17421c8134c5f8ff31e8582fc5d82ed5b61cef27c5745c4ae9d2674a68a698a17d3045f5770ef5ac18a3c9633fc304204779a6a3ae66181d2304c35c44a94a1fe35635ab98a994d61cef0b59473bc63d3f1471fcd30619a6b896250816d204d30d31fc21c21c204a3ad279a7e31e7796217e2c49f0bf04b9824f8b59473bcc303f98205f0fe408689e669956658204d31771635ac58c23c56ad6c383bcad0ad34d7d09b2ee1deb585ac8d27cc116f1a6182bb9635643a4136bc982136b194a618618b68fe14613e5d8c38c130c2e66082ed6b61cb13bc30e778c116630e6191a7f82d6c38c3af62debe9a61a6d28be8c7177565431ad2fa61d6d3cd49)
(br 115
(k 8 15 0xc32f216d30d630a9534654534ca98630a302614b996d14731eb4a9a1b331eb4953675ad0b185dd5d0c358dab67c58cadb0ebe97e1770df33ebe95313f6548705f95a0df5059d1b30a90ad2724597e11a6fafa6182fc6f986a382c6d886f9824396d63d670b99712c659cb31622ac674d6858b0a173272c29021feb88a3aba569d204586093e1a66c4ce8589826fafa1a75f57106fb66caace2ce58d871a717d56cff15d16d5cc27d6751c0ad22c2b49f12618261cab1a6ad84fae60d323c459870de1824face272182be8beb62b18b697d2e6162b19695358f44c31e67cc9afa1a65f59d19d69463c272d49792e2468bbb3a17135a574c10ff58d7375c0bf58d7314d2726757d27eca95317d3262e6a68beb0a17e1a6c78d9ace4fd9d5a559)
(k 7 10 0x16314a16228cb19fe0872c4d329a1fe14a1fe9f9be61c10e588930ef17d14d5eca117b2b4c334d810c30870c61265ac5ed472ee619a6034ec392630d1314d2fcd13fd730b79a62de2ce6f9861624f843956043ab2699673cccb)))))))
(br 166
(br 106
(br 102
(k 7 13 0x31c779ea56418e7aada1b16b46f4705695e45e56d1596342acb98588b334c851b4564a116b1daae8858479a60d330cef55c5645cd5d32c1a63364daba3bc61cbdaf20ed57465d59674d28bb8bd9da58c58d596341562cc85196b6a9205f9a6bb8478ef0ef31c5a4bf97e1de4fccb18718e3bc9f09f37ab6ad611610e2acd351cbd)
(k 8 15 0x21da52c617b26c2844d97334c27cb58ab936c384d99f22c42c5b489196b182aec3936398ab8d317358c872fc0d367455aba5ec21d730b1b4ac39d22ba58c11632d9518717330e6b49d1a630e45a6215322c3444c4bd684b58aba8e4882f49f2f628ede8b4996b697e37a2aeca8ab8c717a6986984eae6b4851d7322cb1ab26182fd6d0a158c18646995564a50bd97734c27e43ad208b0cb4fd9f2c661cb498d2c427e5a45a5bd31a588acac6c19ea18e16b31c8b1961470ab63cd318f0d35a48b18e478638b9861af642c63c9b22c12642c8b17f26c9d0c79162856306f31e186ac834a8e0d2b49a65f8ae96d16634c34d570752745ac34d692845a56337c2ac628315692da1ce63d7b6f456c5a4c50c326dab27d13))
(br 122
(br 102
(k 7 12 0x10b11658c2053f1a613e14e28c1e425c23d8722c5cd3f27cbb1667f8224bb97626c518b31a66485e8810c39de8b84f8eb324b114915a28e102778258815fc2d29b95b3fc5f47f8a191e0c523d6b61c8b16d2d608129256b0e11ed58f214631461c8f58c0c95dc2dabb90251c8f0c391e569a6618116c39860ff61cc719605dcc323d9f34cab)
(k 8 14 0xb18c68bf97a2c6638b19766e8619960778c36458706fafab19a20ef54c8598f34c34cc91812c627e58c8517b7542c673b0e08158c5eb7a17d58d8d09f8d39171ceb19be163116599962f42c6c69ba081152df97d325910dd0c510a738b19be2da56c6fbaa16330e6184994717d58ce76f40c33ad8727e58cc90dd19658d8d67cb117b0cb5b430ca397f5cc63c688e756c2ac61ad6055cc35b47384f8c33742f2b69960a939cad98a325ab1e41fe6e8eb1961fe6f86487f98f314e70ff1ceadac60e72f45585583248f39c26cc367c63cad96b37cd344c13628e778df30c234688569321811b4c519f06163cbd39c5a4cf98f3245a45ec67cc79a6c8863d8d30abeac632a2c4738bd06d17b6b4214d15a45a4c1839d9b5edd54fd59))
(br 98
(br 102
(k 6 9 0x1952f2d68768b49630c31daae979655810ff0509fe558d696209f156429da17e17e28da51873bc4f986b98558b993e3bc3cc55a7e658768ca96217e17eae8ef30c27eae93e13e3b427c6934557)
(br 190
(k 7 13 0x30cc38ff03ac9d6545cccfb021391b4de89b0bd3ac4eada0f2274a50bd0d5aee73a625f84e96330a2c6688c0aba0eb2f42f4c304e9866895d34d5919f1851d6369bd2c46046145082cc6d15d204638f2d5842c5b4ae8d12b661b562fe5accb19f39c6ad8f22c3127f8b10ff5dc5cc3446942c2f422ced30a56c4e9ceb184387f11e0a32fcbd10b2c45586f9920bd28e5f8aeb3e55cc334d13)
(br 223
(k 8 13 0x34a55c2f5850d3312b695d1571871a65e83c82f45597344cd3215810658c76045cc5acaea2609b3ad8134c9f86b4c29fe3ac51b0e3a86758716d5cc61d835a41852c45e85e9ce2ac4d8b997b30cd30598b13ac17e619a6b489d5641ce32d9f1870e72fc17e61ae63a4eb0c317b316b4869ae6ac8b98e92b298810a5f8e733e31c45c7f5ccb5a2645844d5b0bf16b44cca93169432a89931574574575955641d6c095d1735641a65fa6261d850aeb3a0e7564589d627e654ff5a4a1)
(k 8 14 0x5497e09d1025fb5a1d6ae830d81197262aeab22c4073af65fb02302ac83b4bf306aeb0a30e1d275851cb99852ba75b3e30a5cd590b6b0e988ad8b4af622e17ec79475cc5a56b44c5642f4ae8ce8ad8acb3a3b55d0ff2b2c292229498b4a50c0217b2f45acbb9572b65cd1319f3ac56c30a3caba5cc57434d5b604b4b560bf5dc7f8aba62c387f9692b29f89f969054b02d2810a7fae6ca82c48517a39c65b0ab18ae86755d5644e58509d30a6ccbf830d85262cd8ca99f2fe4fd73195146c3b0215d675690438a3173574c29315645642f4eb1fe294988ca9ce5f86188d1ce27c768ac9812f452a26d294236651c5ace91472d6cf873d7315d61451d815645647995328e758c38e92fe1cecf9594c456cb58cfae651d1322deb))))
(k 8 13 0x5ec0bf30ccb58c42b0a2c65285e82f90a196c28458a526d6d0d150c3025f85f9571a25283aa261d61be8990a548bb8ff1631feac861a262d62ba898c0ac61861964eab28582fc748a130cd316d18b44c2262fcff6542fceb0d798e2fcc2ab242858d8d3020aa22cbd1812a43fcc095906d58d5f56342c30a9cada50c52416330e619d216330cb1614a10cea263ac44cdf0c72ac5d8a48bd05eb56898a12b218758ce930c42cbe8beb163a4bf694a53743cccd96b2ee27e5e8b6867d6d525872ae14930c85ac617a11ab1b1a0648ff08b30cef0c3861b02778aa1de46a925b595031cff08d3cc23431cef1365b422ca330d491a20fe0c8902ce8c88ca5b43093631cbd6942f2b69593220ef22d8d02ccd30649a64da920c91626990242c6b4705395b417e7f9deca85f84f9021023b4b302fcf366c2344d8ef27cbb859a165283bc9f2165e8798bb98e27e658d32ada5214cd))))
(br 174
(br 118
(k 8 18 0x44ce718633430c4a8b50ac9864c4669aaa489891319a658569892b20a49be32d13065b124c58319a5a86692a0caa260bf226cdaf633666959524ab9aa4d826c26d9b2fc37c2cccb44c196898bf5cc6ad6719a2920d24d8931ce13e4fd731670e716716665a26a09aa1312fc6684d8cd355a55b42da5a83025f96a3026549560c1be5aa262da44d672a45b44fda51892b2be84c4b6b561fe9f97a0eb27e5e8cdab233666b3a1a555c30c75b3a33a669422fe51c305570acb2e9f8cb9895f465c9fb5ec08ac8605132b2335471671772ce58cb69224c451a822accb16d2f61a32eea395b2ae5ec5dcc12c689844cc31e455c8711325451c9f9772fac185dc69262336b682f6cd91658cbe977654a997e2265b4988898bb986beace738c18c713f3fc69c44d9b306d18618ff0c3564dd163272305775ccc5)
(k 8 14 0x17e30c305490c332c564bd06fab23aca10cd2161262fcff04db025e92a0bd42c42cc31d60e9604b99fe17a59c61ada1026696a1263342b24f8bf1d60a73ad813cc2fa5b4b898144cac97a0811bc1c422c6927c2b29c9422fe27cbd0810d22f4bf30c2ac5f85a9d2302608bd3fcc50b9afe5acb79472ae09f16d3055719616f235492e6ac8675ad05fad22d2b9ab22b2c18e95dc196a0ace1570d32daa4ad62ae292bd96d51c1a65089f19d0c32ae6997a0bd99569cd352434d73564564a3996668508cb2b20d35accd1ce2b2b9ac60bf5dc5dd951ab60c55d6b17f0d35bc34d3f17739c33eb597719556549069ad62b2b496d2fe5dd5766c254acb4a09516b674bf1491ce748d5acea08304c92d60d31925faee13eacae698834d6b0931991a65cd6b1cea0830c698df17730a468bbb2a2c66646998eb5a9229237cb795756430c2746088b09d1165f98a17e55cb79a61a613e5bcc532d4744cd5))
(br 122
(br 190
(k 8 14 0x16d0e718f37d6718934a6f45bd670d9851aee628ef6645b4344c51ce59c77b0e18639cd31e50c71765885685e8d162452b7a1622f47044ab2a4e85686f8e71992c58912a5a8c48bd306d2ac6a0818639d6d6f42c4898cd08989539c17a559864ead22da226b48cd34d470c32262c458d6704ea26334b3991332b6aae1995ac2ae478b5966073b3eab9872c4c186f56b334ad18708b30e2d669a26c48c4ab6a48568294ce8b119d14a688c90dd09d3449950c37c18e325437b432c618c5274374618cb634ad66415ac787399d5dca390b34d59)
(br 179
(k 8 16 0x2ac09d2acc31ce6f86f9a61cec78c7a723320c36659d0d30d317a73a72ac8a996b1a663d570d351c34ca390b4fc39c50d8f2d6c38272ac8ceaa651c61d89645b9069999564c795b18f55c6cc2c4c1a169f81a661ade186354354ac9626faa60ab32c1aa4b84e9566186cd8939c30cd351d690cb1ce13a558659aa1aa568bd18f28e5886ad8f0c351c9f0b113e714569920e763c2c5c51925a8c998531e31e6a8cfad618f27e5e8d51a22959d19330ee286e4589be2ee2c4d50369aa2f4d317734463b12de86cce74e541)
(br 102
(k 6 11 0x4f9fe2f4a18644bd13eab8558d30d330d5316b2b22b2a19471690ab21469aa6e2831eb4aa64fc286bdab227c5a5470b591e50cbca926a8558655492c418669992382524d52b4156c78ad9fe2ee3fc42cd356539)
(k 8 15 0x14ab182a65296342c2f2a998618755d8f0c356d911493fc644c90d9aae366bb8739870c556c39cbd63c2f431d793fc39c7fac60c9af2314b1b1e5dcbf839c689fe63d870c52c62b663d872ee5fd6950434cb486a916a38c38b338a15a1be5ab1211e6a8c3af2a4a2619d604a09892d233ac886e8658c918a428c3b12143664d5199674c8b5233a15b5ad3f2861795ad490b7b322755364c31c1de5a4c899631d7919d18e4786ea860cb1decf9aa2f863d6318917933ac7ab650c67d6b2a62d2a382cccb6448b2c417a30d391695ec314cb139196c6834462a722f46a8cb69450cceae633a33a68b2204fae69c85bcbb868b1ec88738c35cd9d19362c5dc1bebdb1ea1b32169674674d50b4b3a73814a4289971417a468a56746ab4a9f8ce863430d99675910bba862866aaf608d13a2b4e70558c55bd0b0c35dc0873bce72f53934d59))))
(k 8 17 0x6745257b2ce2f6c084299a06693eab9412b2c68a485e95a30e564a0b3a625bd1573329c850cdd02cc85674d10d12b29c8bd89f2725e85f8b3335a50ab953714c4842a72ca859dc51820564a0996336644639be568ac9822d626cbf4c422cb331616b32ca0ace429896140eb62c6197e1865984d84389b2fd311570a394121d3114ab386585e86096662d572c6196b395b0c6b127154144c4e4cd0a319aa196a0b318644d490c7334a0833489a92c38899ce0c359c899961962b231a6693e13e618c717eb99aa2a615322c30d5b2ae5f8ada260c15cc39cb9916ac8665471bd5657d18916360439d9930e505670791460f630cb186199556cbf0e717a30d594e458c27d57060ae665939334c5))))))
(br 117
(br 162
(br 115
(br 172
(k 8 15 0x2cc332bb98f1a52c613a1662748d664ba9fe19d2ba7095e0c78b313f22c8d0f2ce8ba8ad98b18f5cc36e4088d35abbb3a4e85758b15d12a63d735356917302c58f1b42e463c8d2042649509c84e4811b44a95ebb8f20952babb8f32757d31418f326b497d042b1e9c98a68850d7316e2ee51c63c5f8af5cc27569173574c53042c42bc588bb172a184a88d2fa3444e9a616963c62d3f09d5f4c53d4326bb82049d1824fcb70b113a708674bf10a28e4fc63d351c24e8c162c64cbe98517d19d4fc8b1771fe2bc4e43849563d7303c97d1771775a49d27ece902628428428af13f274b71822e612a1be40b1e5dc9f98a50830c4f8b48b4b5e57aee2fa31427cbb1733058f50cdd)
(k 8 14 0x1766595215b32d353d423429ab690a2d467453535274d104e454ada7697e1763442da4c88d1352da4e97e2d254c1b95356d2d25f85fac6c5820d6350c204a13741c24d58b14229aa18f516a4a84d4d114228e29ac795b15b2d2bb8d88534cd90a70ae614d2e6428bb61c56cbb98716d5cc61c2157738456d7d674c516a1530ada6a2da469ea588ed645ad062d6305bac6b68b996917d2da1a2b4b1ea68bbab616910e2fd6d54c5a4102509932a45dcbb17e0bf204df05d2a6c093a6285f4c51691be0c558d8f65c366b4a8611664cc58bb0c9b1e65cbb90eb69ea10e32c2fcd105b54116a5f4a912e18754ca1314ed5d45cc2d45faba28eb495b2c617e2bc374262d29733142a457b2e1be1ba3154d040bee5cd395b5630cb1a23142bd6951c2dc6985f8d30b715e629025cd5b63d13))
(br 160
(k 7 11 0x70838456d9d644384e90c303c8852fce13143fcb52bc30c89837962374cb0d6a8e0c55b4ff05496e30c574c505359b64461866c5b58f6b4c52fce15cc1ad33642ae61c25b4cb2262e617f2da62996ba9da0d30c530c76aea0c316ab68ef2c4f5)
(br 110
(k 8 15 0x1695c41a6b79875f42dcc396963c5b5470c318f5cc14d2d2ce95e26a7a8d61a65083fc7a8d614d384a133415e5882c4ff186b1a862fa53415e709a55a42eeb4b1650c5dd6305b986384a10b7986a992ac88a4851c852a61472bd8b6446297e33a1423158f2c61421a6c5a8e33a18eeb8c113933a578bf14d2725bcce9a6bb834d771772bd4305fa8e5bc6fc33abb8bf6bc7056f30c16e70b1e16e29a2bcc509d04e8a15dc2158f6659d0c530416ec78469952bc61a867fae654c29c5f85895e1432c4ff17327c5bca39bf2a608d29ab9aee5b82ee664509fe16e2fd475cc5758105f98a33250b1e18a6645cd5d1a2579c20cd182b987f8ae939182578bf5dc1a66959d18265d6f30d6956427d1302bcff5cc29ab98565735bca39860c30e118e30cff5cd9b03f80f65b98e578264c719a0c10cc2d4668f65b8ae8cd30cff0812fd7314d645770c354ce9)
(k 7 13 0x5798614d079234af15d2845a9c21c207b18a5d4c30409fe27ea38c3384a11471533cc3857706756d204c332c2de61898aa65dcb7334172ac8b985f8be95ebb98a2de15e5f96a0408eebb99a1523140c3274f55f4468b496a15b17732c8d334f30668b79ea61aa608d14731ea68c08cb18130d7d17729ab998a0b79967999a5882fa65973334b71730b10ac95d21c5ccb7ad2a38b7aa62ee54cb70a130ccd384d3))))
(br 154
(br 185
(k 8 13 0x69864986ba85d4ac97a18151c27cc3324c118318234d5d17516f52434c5baee63c2dab78c793e2fa5b42bcba9922ea2e49f605471fe5a85d4c90304c95d5471fe16a04caba5a85f4c54e5771926197e0ccab267d773062ee35e314a18c594360c7fac21d2ae96a302548bb85785f8d595ebb98629ac7a721471fec087fab216eae860d811815643a55d30cc13741f4324ed18f19669cc508987faea2fd4733e61c2bc336ba97e67d572b65a828e6bcd3aea67d6118b33eab85dc5cb0263d5931a608ba84f85f8c163c57ab258433ec7ab613e2bd574e46fc2b2bbb5e15e5340d362d9b55d9f574e7)
(k 8 16 0x60c60d5322667d610ce99f5854929a17eab855cbf0608df316182bb8bbb0eb0862d8317e5dd5d2de17e6455760417eaba722de0bf6443157508f08f2fd9f30c5358f062aea18618a5faae79862d610af17e548c09821ab0bf55d8b2f2aea8e69afa2ea152a68152bb8c99ab05cb3ec5b02b0a8e17e2c23322fcd5b3a9c86a4ca825561352c08c7b165a85497aba8c686faea60467462ada60aae35e62c898c58c5b3e5f86bd773260b967c604d5a2618abab165e5475745d55b0316be96d6055729a56c34aa18254c096a31e2bcc555ca695b1af54d752260cf8c53045d4b555ca6862ab618116abaaa65fb0e56450c5e8112254ed0952e45eaea32617e5d459b1635e33659aae0b95d543584ad827c5faea3026faa65a867d6d2ea2b22f4688a195b2d4768a19babb85c8bf2c216d374b106895e15e69aee17a2d57d55d39644e7))
(br 122
(br 186
(k 8 14 0x16666a8e17730c5dcc9053ab2a3830cc954d370549860952a613e6186195266854afa648334c92f5691470f328e9b850c32ebea8e64ad226ea996a0d13cc18a4e98632428e628648b698aa99432d54102756928213abe8cd3cc33479aa62de17733454a8e5e85344e8bd2a42fa5492a0409424799a2de9c855cadb3e28e33456c875bcb530cd304a97d50c0c35f45ea86ab8688ab98ab68b6aa656c214d30a1ada1935b5ad2fa2f464c628bb0d137c9d5a412a27c690a98d24384390218f0fabe8a69426485d8c918676857850a7e27c6597a2861bebe855cadafa222324a3ad22d231e64a9a64c7d0d127432a4eada18a5e96254818acf8a15dc6f8b99632a650d8f4e4e7)
(k 8 18 0x19627c51d1318b22618d6fcb16445cc9b834d470549be6189f89f95212ebf9e62863bc9f5a4cd0dd1a61a619ab49e60b92a4312549a22f458cb498a18f34d5939d390d31593cc50c2f434d49334534b1952c08a3889889a8e28644439d9d5649d0e7147624c196a069986a38479e61865e8a694327ccd5a57d0c30acb222ae2f4ad8ceab25cd8f15911ebb9ce1e60a91866e9622f413aac9a606f8a7344598c31764e862ca193a6e86897213a11a2755931432c615910a3b1e899521525e9ce17f51c0856454d2c4c95a42a4b48c52861ce1391b35a4e713eab89cab68996a2a61a62d234d473240a934c4fad2798699862d450c798c90df30c30c648f362cdd3356d))
(br 118
(br 174
(k 8 13 0x1ce2ee375970a13842fc182a38b0aae73830597604c5062cbf2c2628bbaea25444d8562444c2ee5b97e16e16e9fb0611a35a66cff1313160954fcff27c182c197530c2c6a6aee64817e6296d5dc18a5b5834fc27d9739d7305a85499218a50aea44c2925a8629426683147397ec485d4ff08f292668a4ade4fcc496e1132cc254ce85a966ca8b998a312674a13840f6d58ba8bf2b22fe275775cc5cca11752b2ab82dcbf0284910b92d49509f966439131592fcc539da54dc1632ee628b72445bc2cc6299d5fc5fd775b417f214a90548b9b164c432c9b5b43125e9c23063067096e5a89c8a93146242a42a59d5b462aea5f8bb96d0a10d12cc2d4cb17f3154719d3162eabb8b98bf60cb744d41)
(k 8 14 0x1ba17e5a839d470abb1630461418aa39572d4e72a65fb022e62ae1a52f5412fc2d42a4c1959314e74e46682a4c50c316eb18a1065865ac66296a54c564628acb2e18b18aa0ada0a39fe13e5658331eb9a8664816eb18c596d54c62a825f8a4865d731e663c565472ee54cc50ff2b655c37d53624524a39770bd694c496e9b81a24385097e5485f854cc9214b712a1522ccb505ca820872a44a821c8113f2545496ab08c78bf4e4ac863cc4b0ea998a18616a5dc9f98758430c4faae5654339d751491be28254cc90c54dc324a10e9b2e32e4f8cbb221a23158919150cb69ce0c52ea738dd0851520f2528c4854adaba97e0c5374954e4152508694bf2dc62834a5d4955ccc93354d))
(br 166
(br 110
(k 8 17 0xceae6d68c58385596740c36958b0e16759514713f655432542bc1e44a8b9b5aac87389544c5f98a08996e2fc5a5591d2d286c4b9b4a5a4c098a33a2d21849518344c749c20b75cc5a4c0b0612aac85ba26cbaba1952fc384c19972542dc5f860c60cb738417ecab224aad229439cae8658d2abac198a54810a13a5297e7f8634a53cc604b117330e3164587f8bf032ab19feb98bf1ec3488d2a64a8c0812ad2b02bb953294b703f9e617332cb70b70a7284ff31432c6282e61dc952dc629fe18a6f9860955a431a52862cb7254508b696950dab19b18b1fe12ac1ae69f8d298110a2846558b0f3186a1b0e4f99a33a2a46acb18748a134cb6b0a17d15334d852542b2529ab0ac8e11525792a34c5dd8b07901dc792dc6992a2a4a10284c35cce96942fc10ac08798c35a4be92a0254c369463ce71e5850e72fa5485b9595743cccd31539)
(br 102
(k 8 12 0x5b42dc709020c33bc2f42f25eb6661d6d5d45dc4f8f318634a2cce1254179284b99c20478d2ab9862dcc51952ba11a18e3d89f89faba5b82dd8127c95056c9f2dad68b15d45d427c3bc772542543d9426183b8d695d12a428ae858d95254a11ad0652a4b98c892aba8ba8b6aa65e85e56d173316cab0eb499216e316ae9730bf28e18611a5a4bf3cc645531732dc951b319254c5dc9f96e1de2eecf98631e31ebe93f3cd750b10ab91e6198a69854d8d2ee0f33843cca50a511a7f8bb88d2dc2ee2f4bf8478ee4a986d286185f9e628e12a7fae61865f42144a992a4831c254bf3cc52817e4a9c21a66490e12a294ff0d330e61942ca83d8ff2ee3cc5245e96e316a98bbb4a0ff284698a39533bc5b986ba8284ff0bf09f98e23c1ecbf284f316e30261cba84788755cc331537)
(br 156
(k 6 11 0x2842eaa0857a6e6182fd7734c5045f96e0a163c1a65097e2822eeb495e798ab8ab9735642b25f4bf5dc56424caf19b1755ccb1857aee2c654afacf85f5570d1564c18cfaee5cc2fa6958558c67cacab61736157563ce7)
(k 8 13 0x578509ce30ec18738302508d296ed697e0ce97e17ec79736b59505f8e62ec54b761952fc950b6b1e65c66d8b1bf33663c176e7b3ab98428cb17e1cd775641a42fc9560c9d0bd1592dad68648649ce2a6d3821ce715332a648c29862a6325a72841ced39162ae56c5e97315b69d7d0c30a139cbe99654aea1ce2fa39ca08ad8b992a64aea44c1a49897e26e15e55c738a10e75d43d2739595cc51cd3694384316ac91339c27ea389fab22dc5e97e34d690b717ea092222656c44cd30509ce4a856ce72fc3fc5f8ad9610bf5dcc95cc2fc6484b8bf1a539c4696e08d6948b18934a3c2ac8c09925084a8cb8ba92ac095b5f53711317e5d5411730b9b3a2e6cbab260c898c1959255692755d))))
(k 8 13 0xac98e2a45f8e90b1ae66687482759d5645f85ccb7334be98a2b62e60936555b3a4b518b17e2e6748b797716a19abe97365430c498bd314d306195e1e630cbf22628274b0a1592542559509b96e668d78b199a44c14e2225b99a12a548a3a26ca8fa07089f8b52dc5492a1ce89b2a508b48c10c31fe6683fc66939565730669392557d17360c15ea3a266286284685a98654c315774dcc280b71c24a8c5274384524b72d5376541feb98c566ce965c2a4b49730ceb2a5cc2e25a860b0a5f85b8cea8e898ab9733358b1730af08139c3a851ce722c13a7396e2f4bf0e716951d131471fe2dcb999a62ada13a564654898b48738ff5cd5930642856ca3a265a842888b1610a5099a15b2e25a9d20b9a7213aceab244c1023993917a384bf0e92d45481732dc9d19d284811526698a32a1921426189f93e6689f99518ac18628cd2263a45ccceb062c25a5473845cca48b4a2210a4453913967559255a5))))))
(br 111
(br 155
(br 166
(k 8 16 0x18b2d66b4c1873a26629750e70e756444d573541860c3284e70e16045798a18a5685ec30d6b44c44ce10674c55ad59089b0a768898ff5d49d157057b16b58bf2ea0e766c55c578698af6756b44cd55745ec60c55d132b2628acaea2b276851862aea564f54e43fc39c509571755ac5d4b59da898b595b0b5a2618658850b225d5693d4a90a99363fc5fcc197b2d62faad856d7b1c24285ace10c95ecd5139152152c094a1fe2d26049c9866295e0d527c355171fe16b55ca498618d2a430d812941467f8b0969169444c095730cc50e11aa2a4ab2745ec558384ab0709563d8df93627d6b4fc5ac7a861869cad8ed30ca11921eabd82b6509867f87a87aaf6559a52a43fc618ed31454c56cc33bd7518b015261b1a604f518a1566a861aeab58ae96b0ae956c5a8e0b15651734ccd)
(k 8 16 0x2ae14160c44c9d1851a2ac8a95a430c2b5490d3564cd0d51a613a6195b0a99525582a57d13a284c50409ce2945882d25498a618d567428e18a34c40ab2524c30549867f8a48d31492a4a99562926a99aba833433563035e4da26186ca85a8d51ceb1a920ff5256128ebd858caba2622654b120ff39c898cd1ea55c33559185284c50149334c3285593bd753b43021592746685793e628b196a5ecc309b17b136618a33fc58c6682d2449a70b59de31ca115e618cbaa62ac7387793e1562f2ce9c2ac865c3045093e182a48579170c127cbab3ab58e744cd50cd09b44c13a30456450aeab59860a958c30cbeab22c6898a3af673866832a5a95209f5ad7b44c2a4ff2b21562d658cb5385493b55d))
(br 160
(br 122
(br 156
(k 6 11 0x6ccc7aa6ba8c7ab6073adac78a358c5b41daa9aeab784b861869aeaa981a6a293a28a568d998317631e0b18ba3b58f3065ab72b68dd39d67)
(k 8 15 0x1fe3f8d9837240ace2c4e714a3fc61ada0e71fcad0b1b327257d16717f5b4518b68d354c59d7d2ac50c62953030c639536b4c2ace5256d3b456cb3858ac615b44c2ac1767396215a2ace114730d675b43e42ac51cb11fe30d6d0f95f5750c296215b63d1315b2fe60ca3afa1835f435a738559aa5f469b1e1862acd9a8e65451d9d062b1e34c34d4761567068ada05d2ac284a19622c67cb5a1676f4d50b128e59d7d1531472c59d5d49d5a431459c314b532c4d83845789d59cab17530c59c63cb798b2cea99a62ea3b48b8b19fe2a659cc328c5b431439cb6ac6c783fd6319d30d7f0b509f18662ad6013a59b1e5f4c539cb58c359c10231e15ad997d59ce72d669a2616d11a188d10ef14d5b48116915acc8344c299d5a40e2559c20b24d8812743841ad5a4591753445d4815b4b514d05d9ceb68ba96a12e4687088d2ac912c545))
(br 118
(k 7 11 0x629feba9530b5a264f8ab062b1e14559c2ce6198ab685f96738431e4fd4513a98859c21cc51666196b31eb18b696b44ccb0b18a929464d6d05098621444cd516d5d55d524272b394305a98617150cb92265157505b42d57559cc30ae98689861a8a5486185c8b39864b8bb1422264f85c858d672ea6195208525c9c889952244b3314e7)
(br 162
(k 8 18 0xad96b2ce4f8b39c216b30c314ff061ace5a42aca951cdd17f09f14a1866cc6f59c2fcb49751672c5473541361666a9a62e426cbb17e1aa5a85183fca358c5d86aaea2166998a06f1632ce6296227c2a4ab14a142374ff17d42c2fce10f91fe42c4f8e12743848595a1392ea8b8ff2162da5596a16d2d459c67cab2eab58b385b5672ad47354af63c14644c50a1609d2845496230c2a45ac2748730c14ab18d328c7085348516a2ce54c2bc43a16698699525898a65863d67089966698be95b0369621620c30c32b457b3a5f4816cd671fe31639e2ead688989110e2bcad0439522757d59c1a6272579631ad5d45d59359d6d29a176176b497d1b334d5b16d1965d46988754d8f0c31d20b3674658598cb2b42b4c32fa58a8e628196b3a26156578c3374e7)
(k 7 12 0x9d11321444c5ad3102456b1c213a38547674af098b3a13e899421c2739aa1362fc899671422da6e96a16d30cb58ff11332c3fca38cbafa7398a2d23064e42fa9cac61ce2c62c673a72d298a10a17d39c3859d3155d08986496b5749d3542742847398f18f5f4c55d54d))))
(br 180
(br 122
(br 115
(k 8 13 0x17530cc786186186e952b6a8e05696630c4fada2ad530beaae3669f8372beb661962ec514d32aec7ace2ce0d35d58f54c87063d6d54c5d54716d16d5d4a690ec889f8be94759d8318505f16664cb39855b41657d0c297230a62a721752fa51c9d34459c3844393a21437421c853454556463c2a54d0d9ace15a15a69b1ea295b02cd6d63cd997d55d130cb1a228ec286289d08732c32c9151428659cba9662da28ea2959344ab0c50ba8625672eab69566896a11a2b2a19760be8ba8e2384f92745a9860de3fc55cc328e1fe0af345472ac44430d4732c3fcbb2a4b1)
(k 7 13 0x44c28cab1621991523e4b397d0b59f23fc6191a2262c4d551419ace83fca9284c5a9abd855d9b1aa54c31e564b10b115b2acff28e54c6a86683693a61b3a0cd30c51cb11aa2a5675b422e5d8668a38a395ec18ac94759cab04e8a109d1e55919a13a58986a18ba8445670a32b2708439aaa9813a4dab23343443e4ac9673543e4549c243a8e0872b2ab8899592eab59671750a111266850ace10e334225752a54730cd3))
(br 162
(br 115
(k 8 18 0x1851675755916d0971c2b3870a62c785f8e11a6a383a8709420e15ed4731664cb18898adab230aa39755f417d20498869a8e30cb108144d970409422fc63d754fc13abe85784e4af15233a5d56d057a2621c3d93a408971754c58f18f2da5f45484b93a102658274872edb316d13a34d530d351c152d984eafa32ea3986b398a0851a60a910ac7a2616744ccb0811fe5d8b39866281fe5984890232c244c3314b12b411364c1a6315675d58f1fe2ea2ce5d58f5f41a630d7551cb50b115e6443156717e0c793a58ccb15e8985ec81159102a18c530cdd)
(br 101
(k 7 13 0x59c508ab034cab28e1a62c5ad45cb5826c21ce134d53167055b1e10eb397e31e31e2a4e118f2acd342ccd05888713e18f5d4ab33408163ccd0cd51d673e43e44382846e9024c4b12d40b796742ca127415e4085789d374b1840aea668ad16a61810e6996230cc5)
(k 8 15 0xe102ad7b2ccd507782d62d4871564d93a2b4599aa384d309b10b27e708b89aa15651c23466cb584395658a2e1622ad0b0778b26a9a66680d326d17025d0b204cd2c47c89f09f99a156609fe354dd0dd0709562162acdd4fc42c0da588c5077374c30599622b4619563e430c549c269b0222e5ac858a390b1b930cbf13e0855d4b1042aea0e12164097e5585982cd471bc51c1bd7b1132eab59a62d630aa3ab26a85d5471aa42c28e28e409863848597e628a38378ac986162cda2e136162df83149b66c2c4c31467f851d673e45acd537442c628b10a398a618b585498a28e314b115a698a38334ab3fc34cc30b13e4dd0ff28e226b596ac082043e4d31ba16d142408b519b1bcb145c1a60debd8e145c4f9aa1a6156366cd8f938462859cd31566a8304a69622ce6a9baa38628a33fc2041027098a2ac0c510a408ab334d30669623e4b51593550b63caf)))
(k 8 16 0xac8648ff0c539caf0e744c28c6485a9812accd0ad89f2749c851c658e727450b0a226564c116d2d4c30bf30616b44473ab222266866aa619d2bc56422261aceb68ce967654444ac99aa38635590a9860b36ac96b62c8996755cd5057ab244c51c51c810ff1c23255d31e1532d6699f2055d172a6b68bca16698ac8bc8a9a222bd6d2ac2f2bf869aae6185b45ecc32a42f2c7b5a54cc95d4cd05493e2c428e708ac888afe55cc32fc17e4eafa09d204548b134c2745647f324564bd8c5b0609d564c1afa73839d7d06493aac8be9fec7854868afaba83689115915920457595274604ca95232a6b57528406930c9f0971865882fe3495730ca98bfa165f82ae3498608755d0b34ccd3145648985f8142559ce55c2d6c5b3aac8342aeaae5ad130ac89f1667387c9427093a1752b2348c78ac9a62b2a38ab2bc2acc914713e2b2ab98f284cd3554d)))
(br 190
(br 110
(k 8 16 0x11304f96a18259c67d574d56d29a2a58116714d186b180d31ceb38bf4d4c355caca720d5b02152b194a34ccd0cd0cd3fc534315811ce09f3155744c314b3ab2ae80bb50d675b43e451cb115b30c204d3159149152c0956669ea11a2923229a828d35264a198617e738d116213527228d6714d334f90a5139234588589ce628336ada2659c149234cd30c5f8c78a1a92ac85786189f44c5f9ce26a589820e74e452426a50cb110b645b12b23229c93a16763c2344f9ce15630c216c791a11363ce7292ac85797e2921dcbf96260b7a06197f44c44c5fb1ead8c78c7828d8f33ea1af6ac9471135ac1f28b865986186a387cb1e31e36667c899968587a8589562f6314a19867385584696213e5acc30a93e4af59d99014285ace55828489a165884b8579490cd3e48910608959ca31492341dc8130cd30dc9860c10b163ccb42c44c588204b130ce758d45)
(br 105
(k 8 14 0x29266c558f913142c0ad93a618e75742b6ba95228e45c8599a6285482a58130c204cb05788d1862e4b10b108163c63d5b21c304368ba952dc9ce2ce1392342359d15a2ac32c3e4af51ce11670a91f2a396233a2bac0840b1e2ba1b332d672ac15e31e65ac65ac21d672c50b1592b659c16745ca11675ac2bccaa8ec0811ab5ade69d4930ccd51456c0b32ace16042ce30d815b422630c5f8b13041ceb398f4e459cadaeaa28c08574e1186ca855d395b4060ace899ce1ce708a4986a295a30244c152578b116742c69c0b1186d4acebd88988763c30d5b39d45315351670f951c28ec083356751451c3e4bd87ca8e668a38cd2a57530c09d58c664c68b515a2a567514ac85482049d2d57539cf5)
(k 8 17 0x30c988b1a720af3323056717e5d454860861aea5885f825c65b1e58ac61862c5590ce98618658ab615e2c65a82ce598b38da469822ea54b72a28d19632b62cea296157419f30545145604ba8a3ac214559d6d2ba2eaad9570c7ab65d4ae8aea8e0d8982a2857b1a6ac67d5d1456045157559c605572b40c133e182dea8ab38b3ac20c159d5d0c099d515750cb986ad817e59d6d30cbaaae62a6a1435d4286b189c8870549864c4bf5b4235132d42f660821d4359c59d6d1520c32a4bf5142ce5d48713132c1022ecb91e45f8b30b344c25c3c8a28b3a72dc854ac26198a768a48618a69521672b6534a92c42625498a27575054ace0b12a5750362e2b7a362cc8409856756719d5b459d7505cb1e5d55b274162cf858b1e2a563514f5)))
(k 8 15 0x35a2ae15a9aada2ce6e8ed16d16d3b5610ff0c31532865aada14358c7f8b385b5470b355d351630795b54330ced0a90b151c16221ca954ca69eaba85d45b4c33b415b2ceb698618f56d130d11da142274dd565351572b233a0c7b3aabab25e56d15918f0658ab176c7ab633eac9835b4c68b6b0ab38625535d4f54e416d5ec5ec604ceb8663d670d305b59f34d8f56c56ca9b322da56ca9aea568b391a1595ecb682b56728654c54d6d5d42fc61ac60baace619527682a4b90c299630d6716707510221cd11da1da204a12b454c59cba96363cb527413a708469a216d63c1a2c782058f11a698c359cbd95b44c63d751792ea2ea56432c69b1e2a633ec7a6ab390e176384186a997b2b69a830c8116313a598cc9a246833a4693a11aa6952589ea0b11fe152344af2ac58ccb0af04695eb395b2c65d89a88116d274c337545)))))
(br 105
(br 122
(br 102
(br 190
(k 8 16 0x2e8cd8b52d64797a11e05e992102a29492b247864adebb8a48c929a11a0a491eba9f2b595e16f5d5472ac53429a408b3aea21d9f18d0524ca8224bd5a575149445af1a92eaa6aee09b534b58b389b5d4c68514c0a9a1592ce55ca35d433ab396d6ac88aeecf91e10e2ea444af0655775d48891eb782ea0a3514815dc8f0784ba9c937a6c4815dc2ea4092a5795a2ea15e1752849b51c518ad31a779860408a35dc5e8ab0ad4dcc7828c811592acc7a8a040986bb98f55caf0c310e33aac9575bd0b04aaee0fe42c810534f90f90ba358750ae4785089b33e3f8408770811fc3a95e55859d7529a0ac96d28acf91e2eab787c95ebb8b7a16438b68b6a9a5640924a89709d0ea15a2848120c204a30ba9024781dc519020ee479121564395e28e5ec205870af55cef03195a15a4448f19d21c695755bcc30bb8c3a8a28acfa9a15b6ec5358f0b559d69234f3)
(br 182
(k 7 12 0x798810b515e2de14d25c56b1e558778bd9112b22246d35463c798af0ab2346aa8e14765c51cbb95615e8597ab481bf5643cd775bc2bd471b913677ad26186a8c30408bd2bd770af0dcade67d5931e85ae62166045dc51c23ca963c54ca1ade1e69f8798c33bc42cbd5a4c9)
(br 162
(k 7 12 0x5ac057956aca165aca38272acaee15ab5986b98c78c59471a563c8710b5ac21d530a69722d412e5c9aa29a5ac6a95e7983ccbb84ab1e1aa478d1564b587c90b1aa578478d515ea39562ee15a354af06a95eb58bd8df8baaeeac8b79875ac8f05e57b08d6454730e5acef30d69)
(k 8 14 0x10e564618ab6342ae54d8d64406192a34559635771770bd05791a798c8956b597961c2ee30c2a66482846491e618ab5ad376042ac6050b0bb95e61855b1ab983257712e2bc2ac5e4d50ab0872bd7751c15a558ef54c17a9fa160952e45685c8a90caad657851caf5dc8d0af152648a38c78c7947644ac91e1fcab3cc2bcab857b0e1732bcc897b51c2d64aaee61ad20aca8e618ac9561aa1aaa4ad62920c32bd4d1cd34aacaee29a3166755942c2f461cc3156a984396b08596b21c21cc30acaee5595e19b4fcc88438558bb9ad30c7c95ecba8e1922f454cb594721cef0a3864aee2bca99563e42ad0b10e1f26a815ebba8e42c28e5dc8f2acbd63d690a395628e61821c3258f5650b5cd75))))
(br 156
(br 199
(k 8 13 0x5a9e654c534f917a28a8583167caee15239cbd2e63663bc5085e8ad1dec587796f21d530bd1f2b1aea12614123cab0872c65dce705a91e7985a4f90b4956bb8c684793a102b68258632b42748717a7395eb3823c57a1621c534235690bc8de2f29a8bd56c2f6ad9695cc2f4a695658c6cc558bd59c5a46cd4516d29a515630a929a2042dac897aab91e73a260ad42c5786158d0815b45a44694d3142ea4095a13a689ce08115642caf384191534b69692e4688b498a15e6e9e62a62da5d4e72f559)
(k 8 13 0xc381bf5351342c73aae29a33a2ad5b5dc5345eaea2da33ab98b9b5e5a4c48b6a820a0b7ec48504815dcf359c42c2f4e70c31815dd73029ab99c2858bd0ba9022f4e71e6d7ab20adaee1755dda10674d6ad2bbab22a69a986061b22a99670b684e986bbab2558b68559ad0e119126e4eb3a635592ea17ab18baaa68582e5a11775b49a8b6937564f35bc17556cab9e615b19b55cbd9ceac8b98c3aea5bc62c2759b146ab9862f20a330c61d375d4ac96f54cef))
(br 162
(br 172
(k 7 13 0x6742b57d0b7ae61ba30c3756f5a4186b795a1ba5bc5bcad5f44f05c8c530c31eb48b9a8e6a8a6a160ba172568569aa234e725c2542b4e70b919d30c8d1321725582b56912a6a9761aa2b65cd9d05c8ba33a708be932c085a4d51262ac15ebb9865d8708146bb9862acbaafa1c2b484096b42c5d4b49e61cd18f6b56931a6aade4e83745ca161852de4b9aa3846885c846ad22b4e704695e14d2bc518ad172234e11a50dd5bcd55cc85)
(br 137
(k 6 9 0xab5a56f35415e548559aa1f2b7ad60af1692ad8f18f2fab785bd733550b0beace18151c549692bc23d6b0b3afa1492f6bead60c8b36b497d51d6f30c0c895217263d8159cb4854ac6478548b49636945a5812bce7)
(br 179
(k 8 13 0xbe8cf88739c9f851d691525ccc8854b1a31e2d42b54119d6456d0a937431e4b82b4a916a57afae482fa498ab31e8585a57735434e9f8af39c5f42bcab08f3556b01e45a49524c9a91e619762ee5f4174e70af05a91e2e95613a17d2d4930b5374f90f317d0af374f91ce4c83e45595e708675690cead2b68bbae60993140f95d49d2d4264a95f4870712ea2642d24a95a5ac5184c8b917d0c889e4c96a47986c0885819d15a579e6df8478e11e621da75f458c7986fd7d2d2578870af2ad8f05496368421d8f54c3cc2e6d798611ed38c790e67c6758b51d6f)
(k 7 13 0xbe82fa69cce986b7aee63c26ab798f54c19d5bd7717730c5bd532ac1875356914d5dc2fabcab679863c5d90e102548c7b0210ebe829a5485cb027385a8b92ec858c089d1761965485d96a7c83e4a91812746045d96abe9261530975a58f0f92d228caf1ad5bc2d4c787cb3e5bd7d2ac29a6289d09d172b78be8812a45f4274be9025a9861725a4a08c78b92ec5056f35575))))
(br 180
(k 8 12 0x33ac78ef54ca68c79a136661455ca38c78bb624b559c33aa38c496a8983545e9531e630c9b5656d0bb18f2740e1275475bc16aa398f0b517b51d6f59c71430c55a862ee63d9d5657d09f97627e63c6ccac842b1e7396b1561de61857aee16b2f451cf92ee17b2847c97735433a7c8a397ac787cafad293aba89f863d6f54c2de4fc870c4afa30a63d9d2bd470dfaa65dc4fd4d2ce1530c9534534ab6458f28c6543e54d16a32c1cebe8a9a9a6487798615e29a2bc6d13a558275911922d48702848921c10e9f96a5eaea29a0af5b41f25586485595e73a9ac796f44ca9)
(k 8 15 0xc48c4a8e54c63c2ccb69955ad491ad010ea4afa28e524931564e86495a0af5f4bd14731e3245eadac08d686195a1e6b68d68a9ada64855c524adaee619472162ae42cc91e615643afa2d62541fc4798714121d0b088a9255888a8e54cbd5bc27e7384fce724c29210eab91e618a49565d817d39c8114912a6495a2924e8ab8a30b50449312d57d0c328d492f410e59ce716751cbb8f314730c64ada16d63c77aa61023e4102458f91e4c8844c652f421c30c810851cec8821c892f4a117708730cc90224f925430cc9077946628448439de2bcbd5f54d2a575)))))
(br 154
(br 185
(k 8 14 0x5d4565392bab7a262ba0ad2fd3930c0b71862c5594e4af0aea161fc4e46e8c516a2e46a97e0910891e4628b51ba618534dd01e4812b50b2dc2e4d52bd4515b29a0c317717759c2a474ad61d2a695e6ea8a7c82b659c139204e92b459cd50c7ace5a8b3abaa28664a298756cb08c0ace2ceaea2618f322a2863cad4e45eab2579ce15b2ba2bce72d628a57466d3930c0a167c5158f39c142ae9a52de17ac099119b4e4c311727263caf564ef14710a2da55c5b4b78dd58415a42a8ac08558374af514374514b52fca90509863a43a4e70c5b7e332acaee5bc5acbb96f59c33a2eeb394d1595ac35424cb53a4af67c2442b4a916a33eb58535772dc7446bcb334a34acfa2e5faba0b115930d6f0e715a37433a6bcd4aee6856731e0c32b44e85089d375592bc1422144a8dd16abb8ca9622eecd861d7763cbf4e4e1)
(br 190
(k 8 14 0x60457415e16ab0b020d58af62cb397967d5d51cad9ce0b51ce618ab8f34e56d0b7ace15d0b90ae9862ea5cb3eb391e738bd8b3a720ce98f59cad85dad66e9f209cace7396a08d172898b38f25695e0bf61c2da5758167c17eadb1e33a10e659495bc24c15231e7c9ba11a628ad2bc21c3145489c972579ce1791752722b45193a57986b39e6a2859d6f0a9534146548ad8674c359d6f2b460459c5fac25a82da366c798b55c13a1cec795a2f25aa8ab3a7233e55c5bd1302d56118b55c9c95e5bd67574e10798f90ad39c27262986a28514c3304ef)
(k 7 12 0x2262ce5b4167286c0ac25a9c217e2a61fca119f52463c302b3ad65dc59d712de2d6b6867d8f2ee2dab5ab62da302c8a9a57a8a0bd02f4ad4e45b4b096a8982e4ad5142d4c323c2142d4bd15916a9c945056d6d15b564aba722b22eead89cacea284a959604ad2bc0d2a8aad84e58f59c1d244c4e567514b914530c8f1391393841bf4e55b44c18a2b5810ad4e4ad8588e9535452bd8718f0c161c1860569869c95b5d4b896d61d453bce7)))
(br 162
(br 110
(br 87
(br 121
(k 7 13 0x2ee2eeae96b152ce860425c6a8ad33e6cd8f1815ad670cf9260d563d670e92dcb5ab6095334ad96d152a6b0e13a0f92758117733e5bc790b1143274970c55742b4cd1b32de50c30d772da186ac95d4e412a3345f91a0ee58952be8bb98f0cd3143345dd5950c1e4448b113919a2b58f1392d44e43e5811396749d06f16e24ca959d69)
(k 8 17 0x6f0852ce152588ac8770a919a2b242a9a28c59c67d6b6542a466afabb9560cd10a10a5495616237a8e18f59c254e909513a2a4b117d3223a5412dc5dc29a428a91d2a085dd392c4930508c612c498ab234e115904eb3a534aeaee4e46742ba4eaeeb38b7ad60952dc234a33345341e41dccd5ace904eb3a0971e4344cd2baa6a8e61810a5a4e102b2cead2708f24a85a47916b16e5a48531cd508b82dd6b156c78c344c2ac2141acb75ac0d65b9866685b82dccd10ab98c312610a30c29a558de24c58ca689d2dd773a433e5a54d51c04cafac087097d0265a95f53963c12a4e58f504085715c136ab4863d690c313a63d7d675170c2981272b99691b15f45cc63d7d173604b4b3abb8c798119d1523357d0e1b02b9ad62e631e5ad7d0d55a54759cf9))
(k 7 14 0x17d22eb19c21e64d82855917d524ab0cb1632ce62c4a9c25b83a5491963785cc2dcf333426c5b9623540d526ca1196558c78b395d2dc59ccb19f524b99c22f85cd0b1473e5130b70518775f54917d16e51d7330d6f08587c9632dccd1493cc18e29a284b118b1f25bb0232c5ad490b399f5ad733853f05a89538416a1592ce2d2c7849aee858bb96e429c20b55744b93930d730811c25dc6a99630e16b5cce9524bf))
(br 106
(k 8 16 0xb1b4a44cb38ae817e45ad66685acceabab38332bbaba0792bccd56430d6f0c716f1bc564b58c31262dc5c97e0b72845a82558f16a2584a972579d22de12a668b51c212ad2a8e16e5bc31eba96b33a534af3e42dea398f3bc30a428534b69723c8bbaba0af2dc29ac797756489b4a15e5d9ceb985c454d8d63cb996d0b19675d4b896f2dae48498b6a2629a74b4a1de074aee32c59c5ad9f3859d2bc59c3a45f99f5dd731471a759cbb8a3b3e44ce757417273976a086b56f1de3344b819a7092a2b259cb31671592ce428b38ac9675bc4c4b3947214254973cc12a7099ace8675670ce9c2669f2079b1ebd9de578b388b2ee05f9676755d3845dcb331e147334f91751855645e4cd3bccb0254b7334b7866ab21595dc5dd67574778c78ef5ad730ad17b1b45dc2bc5a97759d5d18f1732baac8bd92ed28d998f17b2bcbb39d69)
(br 102
(br 185
(k 7 13 0xac95e5585b96b28e2b62fd7730c11a2c421c7f5ac19d5642cc871fc2a44084090a234bf42c14d4fc8717e5dd4716b07f5dcb70a39426185dc850d12c463cac8428d151c2ee658e95acab04b17716963c5a902858254a328e03597e56d772b4c3147068956bb8549625b95e70821c55a7e10221c5f4b595630c63cb58d28b53a4b705a9d2a395e7c828e21ca10ee28e28caf30cef)
(br 190
(k 8 13 0xb58b78d3ad65ed490b79465acaf16f08f19728caf51cc304d88711a30cbf18118f4e56f17721663c2acb590b5bccb0950b111a2a44089b0a35359d0b70acb3a408ac8ab16e42d8f2ba159674c34e41a42eec09865695e2b20a15dcad0ad5ad4938407c92ac099d0b5315750811791944c430d4325431e40ada3154d0bc96d5dc2c47c8c359caea722160f20da449865685b4af057b3ea38bcade5ac5dd5b1792eec78c785790e10ebb8468af67c2bd6f59ccb06cdbb5ac21d770a32ea2356f1750875dd8f524f3)
(k 8 13 0xc796b14d1620ad51caf30c2fc51cb788763c42ca3a7e0bbb3a4094d0c32b4156ac98f17719d42c81177162a390a0a69a2bb8c79625b95e708b78438b795e59c5bd470d15dc54cb78bca8e0c894240aee5f93f0598e6842b3a509022b58f384cb147051b1e51ce12d612a5b8a38b31de2ce3bd7932cf9008a4a9562c5591912ee162bd8c897963d471cd2da23c6282349b11e22451b3a4084e4532dc5341124a83c98ace98617528ec796a19d114204ac8a31126195a16d63c5dcb5a6227e39ebb8c7ad6bc86ecc7af2b7815e43b1e5dd6732cf3)))
(k 8 16 0x579de0871262bc9d0b49265cd4d0b15f4f904e95e18f16a57a825582c4be8930c0ad62f6a395e77834eb78a951c2bcae9d2b998617d29a5c89b17d08d29a2b45bd7d17d2a42ceceababd8b78bab025a8c795904095d59cacafa9c95e17767c5dd752de1de16257821caf136b7afa153162ac8d9ace2debbad2659e605590a21c4684385dd395f4a68972e461c10e7982a5672babbafa22621d8f1672baa385cab2cf91e15a4e44e8cf9131b133a1e6ba8568f34e56714d27225cb15f42ea4e458afa498bd8c096a0f21623789353424c4e48127420444d692b58f15d16a2eabda8e2f615a9c8508b15344e45ec9c8d22c57d5641022d2b38b183cacebea722725d95d07915a5744e54d33aac80815f4aeace9c96a4695e1395cca38ae9a72f62e6cf8275592bcb9057ab22c4910a3af65cccf8a9b0e61815e5657317d56d8f21cef0910ac8bdace2d5692bc63cb69592ce574b94fce7))))
(br 166
(br 102
(br 119
(k 6 12 0x5ac5ad7505a4c52c45e8c90bd95e2fa5a4950c555c2c473c955cc254ad9732d2ba98616931655cc7ad65e45a5752f628eb99aaac8b4854cc79732c45eaea30c58430cb10cb0b111a579e66282f5693556d)
(br 121
(k 8 13 0x1814fc314bf04ab0232e2d6c099f0bf62c2c58f5640a12146a8c52fc524648628952848f5dd3704ab0218b2d64aaee5b46295e2220a930c5084694925411a88957314bf0508c55dcbab1e08117718642ca919450c50cd28509435d5772624a8204cb2ea095604aeaf64e4c52bd7d0d52da18a1752a461c95285771771772da62d7509b10e628d50a1254bf17518a2547f0ce8c8942315b3058ab24d8abada9f8ba85ec63cd6b2a12a6a9755dc2056d23c0e4b2a4a8d567435e4ab02a1840820461b224a9751aa508bc9613160c3205590815b4c52bd69)
(br 110
(k 6 13 0x3e4408b74fc1c29f8c58b1b1e5b92a2fc6283146904192a5b85ccb71c22a48d05dc12c6956b63c184ca9d24a96e0612dc748852ac6285ba8e7c8b103181ac512dc3c82b59515b2dcb48d22722dc5191a4a87530caf)
(k 8 14 0x5ec368b597757415eb58694c89392bc6558f5dc950c360430cb58aba1654c6045ed4919163d775d42ba5f870cad85bb4a618ca8b742c6049c956354af1490d568c5ad8d5d57301f9471772b45f98654c16132a1f8bb94657a162e65aca9857a8e146bb98f2ac2bc17ecaaee5b8558bf0a397e156c7ad22d25b8618b71690ca2845890e0ab254790b30a72548d2bcd500feb598f2ac2f2b4a8e1aa5ba7e15a1aa3593108b12a5097e102177254ab01ac952ad6b10b10b5dc630b488aa382165092a29c6890e1a25b95e429c22ee4444445f83488d2bcc33141815cd3f0ab23cbe85cc58c6456b6345ac5bb0228e2dd7d2541d2b18b9ad66a95e3143149faea057b22c785cc856544fcd55a4f9))))
(k 8 14 0x2545cab2302215130853cc15eac9de31e27e26244c5d0899ce5f439cf95ec658989deba9522b22ea578be85657b2bc2bd130b94fce71312fc2d2578aba62778b99d2ae82bd6303bcae90e5dc61830a3cafa579ce0ef30c5a4beb1e2fa579e6ac82355915930ce902757d1593a4af0438ab97723c33a578de1732bd5b39c56cab63d134e42f44a8c322638413f17e708578ceab215ebb9d29b870913282738748748b738412632a509c22dcbf27eb98578564bf12a709135a427e5b874ac65d4156578ab8f315e5cd9d05a4952bce15642e674a620e72bd132755d3540c08c5b4a4a9c2c880b7214e1255590c895e8982bc354b73842bc0d51864a8852bce156489aba09530c564ab96d0589d2b18c31593cc0e1254e90951a22f46fcc330aacaee57a7217e18f5a470943142314af2a4dd))
(br 110
(k 8 13 0xd51770d5274f305a96e2ee27e3165b85595e1675dc8d5a45dc46afa7999a157564444bf0ac92a5785645797b0cd292bb84cb029b8272aca6e6942bd635cce930c28e55cc09865cc5b94144c5845659d0af31604ea825795759d950af0af6541412bd95274e90ca9d24e4a117717a18e2ce578b9855a7e28e5799a2ce2bca917716f15ea096e16e1025485cca959cbf6548502dd9550428e126a0888aa63f85adc5272126695612542bcab62c4449c9422a65045596b0de17e499d22825bc282c590b2fd7d2d413f2dc1265b96a748b985bd9d5a55917e195095675410b55a567354e1)
(k 8 16 0x2ee5acac8654bf1572bc9f8ca8b6a7e33ed2ad616e5acac98b28e59c564a396719b08754c51cc316e5fade1595aca3a7e16e2cea395eb49c20acb3a578c5aae798669732621475a4a9ab2778b3857ae62b29f9ce2b234e5d4899721720caa92bb99a061aaeb78b7a8e2dd1317305092a6749115eac9d2157334f30f31492ae5ccc30bd186d38739722bcef062d6b2545ad3f16b2ee2d65dccd2bc33a142caade33a16eb58ceaee57ab22ee5646fc5a4b99792d634abbab2ce8674cf97a2bd4705092a5b8c59265f9c29b8798988cf9ce2d677aea1e62e65c8c359c6ac5ad7333a2d659cad8b392a5f9c216e2d4b996317338404a8c2708b5274af3a428e2dcbf1ce2d651caf44d41))))))
(br 155
(br 166
(br 119
(k 8 14 0x4fcbf18e14231cc3051cc3284a305b946161314c32bc5cc5ccc08d48d4aba644b0851b024a86356b2d250b4a12a214574b4b3a2d2c7864b02302575491bd30e18130d6b1ad5a4a16545cc30c57ad2186285813142925cc284772d26182845eba25a4d697628c2fd0b5d4ff06f5811731cf2bc9f8ceb024ab2a302057ae6e78c1a7e6049569455cb98f30af26c5a4634af30cd517315757412e57b0210b0bf30caf5a45ccca8ca99d5740f35759533ac0979284c51490c099274857b162e61aad294928456d790b118662aeaac85acf303fd872d64f80ae9f9425e8c09922c4bb1690ff61ca30a30a922c6445ac35ac3ad2459422e65f437e645875a4325811e4c305e8c91625d8a314218e322508c530d751591693fc1ed7d09f0c8ad246ad611e102254b59422e65ac5acc1ad24685a48d192c39860c32343247b2ec6442359d56c42c284ff08d30ca32bcf5)
(br 99
(k 7 13 0xab16e216899c21865642751327c3b4709ab0e11e61c227cab0ed5d4384c90ca93a294dd5fd7711e1da2eebd8a92160a13cc5586a93e7097e0e16fc6050b1593cc61c9f0b5b665ba7e18a12a5586bc74842b2a5584293e2ee5286199514a5b8ac84aad26a85b8ab314e12bc5d48585a44fa169f8af10b1fc1aa8593622e2d64f857aee56d7b0ed314f5)
(k 8 18 0x5e8254af17a558a10bb90b2545d45d5772f422ca52dc2bcc505098a7680ab2bc519c2528578a325442c2f57b5d43843843a4ab2bcc50950950468e64e95622cdd0e11772dc629da5f8254970952eec38ba89711617e3c82ac5d5912543c8ad095224224a52bc31a4a9428583c88b012abd8b7634612bc655392345d41e446846b4a5798a0a361c0e622c5195e2ee3fc7708b2fc4f98a0519fec3a1626c03592abb8ca852b4a12a62afe578d29772d20b0b4a4a8c5605872dcdd0b491a15e27d0b152314ba9ea18a2eec385dd7b32eba84b8bf2a425c61d112dced05584697e302ad95e07728c1115dc6a54728c4383f06b2dcaf0a39465f92a1775a45b9aa709860f51424788b0baaae1532aecb90b61c9f0ff25c03998ac0a22214314a10528d28fe7085098a3c87093f11142d871573023065dd0b1424e85dd0b5d4bf1a507f274c382549d5a46957512e22c60d3f16b1a527ec09591755dd492dcf3)))
(br 174
(k 8 14 0xacaee55855a162b24d87087095e5b82ee579c215eac8a496e6180ca956b597d0ab564e10a11d26498e15642c4f8428d2a92146629fe5f858da518b1953845a82dda5234564254bf2b622cc098a5784faae1c26945a8c5284c337413f6546aa9217e13f2fce155cf30ab96b2e62ae61ab22dc638ac8ca986579de0d517f2fa5ed951b51de2fa5dccaaf6baa926942f65f85dcb331c16a5e9861d277ae61de6945f4e155c5243bc65070a924a9421de384f08b8855d75564bbb4ace8565a505d5593fc6196b2eeb997d14216b55d9d314ed)
(k 7 12 0x1595dc565ad15930c2ac52410a64ab25b84f8b730d970888b8aaed28a13144fca38c316b19f1af31d77079192284ff5257b0bb0d6976ac9531861710c36b4a9b3a0a556549284ef1970c31e6ab8ab8a39dece96309f56c31eab9470ca9de6aaea1dea985dd5b4e42b40c7152b5af60bb5aca98c33bd755242bc1da629a505d9fe3cc85831cbd0b4b3ad6942316774c93bd75564f5)))
(br 110
(br 162
(br 195
(k 8 15 0x409c2292528529860204f52b4609864f8b58bb822ce11d2b59865783045288130c4f97604e94d30cc7874aee578dda925b857830ce9524bf10b177216638748c886297e3a55b1912843a5492ac3143145b54d095234af0ad3d43045ba92619fe0e95347a856caf67c5a4b69716440c31623e4af5f5670674d4ace5acad99117d152b69691b35c4af17ec785fcb496d19f1a53a55b0b70b7162c78b694ab395e1772dc52b22c0817eb58af060afa6197119d5b5bb524f3)
(br 185
(k 8 15 0x29a564af5dc8595605595ebb90b2dc1563141425793e31e858bb83fa16b39c227e18a578a398f0af5ac85ace7c99628e0ad5ac7a8df9475341d22b54766c29a708384952b65b856c9d314468a694abb95e14d15b5dc32c5fcb75acaf0d7a8e5fcbbb564f88597e0272cf95ebbab22dd63182618bb85793e0e92bc9f89f93e1d20f629a57b9ebb95642c13a5594a33a2842bc52a860c12850b0e90a1534c530c216ce8c318a14a0c35dcaf3a4b708d2163a4628c32fcff)
(k 8 15 0x7f84f87f9566398f0bf0c516b50cf30f30419e61433cd9b27c564ca98f0a1534ab3843cc2ad772dc534a396218a2b27094d0c51c258d6b14d2dcc305198616eb39f21e65ac274a697730c2ce79b1e4695e167286798ac8ff27c6388589b15e2725348d30c5341525791a559ea2a62e254cf31535ac142a9b1e32231e5c56727e858ce8c50bb2e2b39f20af17e655675dccb0e114a16b112ce8921c20ff6747c892518708e098a50db10b5b7e5dc5acb6b3e2babfa9a0ce9f2b383cd6763cac95d4e410b3d49f0c31467f827cf53cc51cbb96704f92ebf9962ce5b8bf18f04ba2e272528b70f363d670ceada15ab3a8e2ce2ce5faee57b560a39bb29232c8d3cc292469772dc1e6578cb2c41964e9861968598205fa16658c30bf9862b4f558d7d)))
(br 166
(br 180
(k 8 13 0xf90c71e6a182ec812841c2b98a10ff27ec5aba079aee5642fed59870b72bce16742bc2fc5dcaf2ae61cf362c2b236abb95e15e6385acaf30d430c30ca95e799424a8a38408cb0a130c9f07c96e51c5ac1e4f930c5595e09f5fc35a2ad772da564af3cc2bc2bcf363c204658658ab2dc5642bd6d3cd3f0730693843c83c88130c5497e1e628c284c30ab0c32045093e13e549fe6283cca10b1afe3fc9fa16152c5830cbb14232ac8863d950af27ec09776743fc79b16bd8688af1362a408d30c5d9a2c5ada08d1922c4af0a918e558bb08b08b3fcc350cf5)
(br 185
(k 8 15 0x29c2feb192e28c28d870749431473849508d294af0a118150c2727a943077384a327c2842547097b069574565392bc2349f3145ec62ce103c9866290b1d25f8558a31770b18735dcff0b198abf85f8349fe31587050d953164a81061ac955dca384ab0ed297f034aba6295e6196e09f2542bd7f1ea13e629761c22dc27d4318a2ec2950b0ff2ee07b2dc708c52bc15e4fa7e5587f90b15e081674b70af384c30558f62041ec3fc384af5dc15e5b9864a9d26384f93f15e1161fc3027c95d2bc2bd6316b2ba9f98a0fe27c654af284cb)
(k 8 14 0x1770973023d4c317f1fc5f8c685eca192aca85acbb9612b65fc9569430c52ac60a95b4605633d4152705810a91f25dd7b04b9f2b198a2c63155d2bc63cbb867d572b65b4a195e15720c16e50c832bc56c56da50af62cab92e618529962fe13ebb8419fe6385246b2fc1c22fc6583cda92855d0a92ba31ec18ae97767d81315ab062c558a95b4f517f2c230c13e5dcf30af30d432160a158d9710b2da2a4f560415233e30c7f9f26b4162d6adac098a1e62dc5587f872d6b15233e2a5d50ff524f335a4f852a161e67c85ac5796132255c951916b42dca18e1524294a130da51912c20e114a1e62c4f50f53e4af1a544462d5731eb58294c331e31e15e619fe3d56363587)))
(k 8 14 0x152b485d8578234af30e22c22c9f5a4c309f2b263a860f355d490a9b1635aa19490c92a46b468827cc718650c4db3a2b254d8b152b482a56b31e5f4344c385a9562a56959c2ee15eac9862b27f8a94e56d06195317350d6d07fafab48bea921495f55963431627e85b8a216be96314909f8ce98b384b6a221e630c5faae2164fca116715b65cbd8ceada57ad2ca85aca395e2a6302a38c0ab213abb99613f32c57b2a272be8798c30e15f5573142bc51c888bf96d1594fcbbb3a1863cd575a4a4b4a1420559c22dd953a49c8618b72d4564c516b1833fd3f5cd5d)))
(br 100
(k 8 14 0x429de7a877876b2a07f9de5d87f89f156639ea1a5286bb8ef3a43bc3fc4f83eaee639c212a2dc27ce11da3bc3bcf530d4d09f0a49fe564b198e0a150c5496d30c0fad68ed04a98e3b4c35343b4d504f98e13e618a19aa7a85b84fc3a57f6b4ff04abaa6b47696d2921122545688315b1ecf530c859deba81773a4c703b96e384c325427e7f8c33bc0ef30caf0b731cd505592a12a5b8d504a9462ad7713e2f65d8384952fc2fcc30c33bc2d46a975316b69daae830c9f31e4fc30cbf15d12a42815e2da369862da5345b46d31c2ea4f93f254f50c7574d50ff1361ad2ea2a4f32bc18e4a95b30e6186b5592ec7545e5ad2daca8619475f42aeba86b43d95e7a861cf5173306d697617e1b4d50a910a1527a8bd0f561c6a9363164a87a8abaea0f55d4950a918b5ccab87ab02c3986a684a8619733555d3bd69)
(br 119
(k 7 12 0x51d6d2d662c62d592e6186ab8ac8c5a7e102254205790709460813844f90a50b2a1732ae5e56d142ba8b682b279872c585e96e6a879851b1e30e6182bce1604146708c316eb9861aae62a9a1fe5ac54c4f87f97342c618d52841fe29a4696b30c51c234ff10e30ce10dc9860c563c30dad3cc5ccc7a16408d52bc5bcb9826cc3262d69172160af51db31755ac08b35498b5ac78b783549763d5332d45)
(k 8 15 0x1772b262834abbb22316629790c59523164eadaba93f0468b7514cb2ae2ae2bc2bc2b257936bd8b58cb31e859aa2ee4fc4fd5915e12a5ed470c333a2c659830caf1792142a4d684a9022ba25457b3a5e4a16542eeae8bd28e5645b9aa142142b18c0a7e1864582847b1461a2428509860852048d0692545695e62a9a08b2b64d83585cd1110a1026883cc8110a2b4af31426cd55356d0ab0ff1861023fd8702b58f1467fac65093f0319fe272618315393cca68574ff17d31e565390ff06514214262902a68f60c30f30b32f258c6b4d5a9a61aee1863cc7b204ad0629fe18a102989e609511434956428ac9aa578638a918f2d69f8a98c322c4c42a547081284af0c321631ea996b58ccb514e1)))))))))
(br 156
(br 120
(br 122
(br 103
(br 188
(k 8 15 0xa9b22a290216d2ec69b1e07f986bd8409a6a68ad8ff0d363c205730cd081534534d117a29a58c3455b5b59128c146bd8ab857af6628d30d684599a2c65a96615f3345e91e332628d119d6456d0abadac68cfb0a30a1026684684690231e6154d314314519a205d20466899081284d35156702e6ad95ebd96f2c697830c578870bda9a54cb19465e885040a1617aaf82eada5a82c65eaa656c58d5f17b5343c94a0870910de284a32f41e4508ba2f667c50a9a17331ca53140d354d8f1991536b4810bb10234d5f33575)
(k 8 15 0x16716755c534c6ab25a4af14d51418e132214af56429442891ace2462bcb3b3251ada1455bc5bc31d595b42b6b68ccb1a5142ce5192f5357b22c11223468ad202356718a334af0bbace69af613d1b359cc319aab85cd6731631659d9119134459c97b12b1a9ad88cc9752ae1675b4af2c65a85bd350c7ad21bac28a98c315e58c314d3535670cd8b196763ca30b394650caf94ab685786d08d0815b4c50b797b4d462869a9a508cc94a143664d114d58d5903699928463cb54f43445aaea6f82149aab25d4564baa9a2ea2daac84295925e5d4b1a9a25e5648d344146b696a2ae9e84685ecab902a69690bd902ba8ba96a1991572048d0af2b65aada12a5399aca8a6828caf0bd34c67d4d062c2943152317ac498f28d6d58c2c65a8d11a616353458d6d3154559c0a52c668a9a2d4169255631631635a4d31a131c2e663cb6845b1659d6328cbd5d541))
(br 115
(br 104
(k 7 12 0x17a2ac22cc36fc2f4b495e0c55b4bdb2a32aba82b2698931fc558b6a6a2ce2ce3f8ab53434c1f4af51413a2e95313f59c3e87593f2b25e855a9aba90e3122ae758ab9be2aeac8c3a8a1bea682ccdf5d429c11aa2966b18ac98f34c6246287d13263456c655571321d49d0bfa9a564bd2bd130cb1862ac5d4af1635152f)
(k 8 15 0x8fa8a5b567204ac81a645a2612f4fc871672f21a6ba859d7537cab86f86f9a6a2902658439762d229a5646d0ac95e2b659c5ed5937c1b4bb5146643696755cc316317516d4fc8711311350455c2ceb698d4f58734c08f274d317622c579865e821c81057c9d5d420410243af211a59ada0875d4bd1674f4cb2d418561c04095ab39536159d2d2a286546f9856755909f15f2041e4bbaf2186c38b505d17aa08b38c4ac6123625572ee0bd55c6f88b28a59cadb1e89859dc130a2c65eb06332169234df1852fee68614ad655595b40dec497908b5b422c978b1ace2f46d0cf97b30ead9772da1164bd630bdafe17a234af59d8517f0af37d350c318537d5953461454c58c58c8b19f59c27eb39632454116329c4bccf9632f6619872f4205995d4c5))
(br 127
(br 111
(k 7 15 0x528ad0a32ac2042b4b393e306559960528fe6389f18d28a46966141294559760f21b453426a35ab257c53475284264a30991464484f4a10a128c8d08b15928c9d04dd7b2b25bcaf9360aca8a4091a2ce57d432b40da3c8a69465298614318d2356706191ab195f2d43065d846a2629c176b393e132132ac966226528c19432acd1)
(k 8 17 0xa32f432ab794d30e15a18e509872f2ad817653b0eaf98606556f31e61c6b17b5e48fab62b6b48a1ace17f5bc5bcc9b2aac8578a6966196b6a7e0af30d6315b0ab14d14d57cb697a6685eace1692f55915f17a4385d4bd254634b68caab24c83354d0af99ab482f235ada47d5b13f564226b6ac62ee0ab6e56d59c30ea6b1a2b29a8c38c3ada5ecb1a8a469762da2944fcc3852ac6a68950b393e1021fcab334c734461c30e2dab797b1fcab2be50c286a093626a15ea29592be15b26ab795f61c2d25b4a295e564af808b2355b2bd870ceab657cac94325d7b1691675b4a694530ab198616f59cac8a189b31cb19462b616756cacade17a6393f17b58c31d5f32cdd))
(br 133
(k 8 14 0x28c5b491a9a57cab8ca999564c305d48b11333633651ada19f17358cc3916a698e0a356c28d4d159058ca322d4d31caf15916d066b0ea68bb99354caf8ba8a5564c7063ada1debaade5584993518e18eac97617a58ca6840aea29a18e2f5751f42f49f9666584988b066a9a5782c652a9a638bb891ab62b6a68a6ac6518af84686394d2955763408d55c2956f664b1ab230e534aca6a15b2b25181f4a531d7530cd108d14d3141a25193a18aaf8ac855c519025795f33418a2ee6895e16d3458f0cd0cd564564409352ea68ade1775bd530cd12a3455f2ac56461855cb79752be6185dcc3334ac90225444c992b42bc56d8f0c49411575dcb182bd5b63d6d29a5185186190e2c6a08b1916ba863ca08a0ad2ba98d30a4a863c534813442bcc333430d3d2f4d3)
(br 82
(k 7 14 0xc682b6689460af56ca18b19a2b382ce9a9463749d97755caf811a18a51b3268855c9d655595b428c638790d122c17b59cd12bcb1a9a22657c18a36a9a0815b5590b3adac28b686295f56535060d6d1b42b48115919b3153528cdf0df0cf9a21a262946286314eb5d4c3)
(br 97
(br 154
(k 7 11 0x15b2a62e6ab96f11e274374a10bba9a57c116688519a62da5dcaf6fc2646289d37c0d16358b0a330aa28468518579326e8bd18ab695f61d6716716761c15e2f6b3946a6b0606d0ab93e4cb322bc146cf9572742756f0d313a13ab698a15e08127428c8d34cd11570d62ee518af2f559)
(br 172
(k 7 12 0x6988d13215e45846b322de146cf93a17a1ba1026689966418acc9a225e11acc91619917aab96f2c64e825e459a217a13a204bd9de314cd5d435a3445e8408d118d2f45bd9d57c8f15f15a2de55cbd1bc1cf6756f3322dedb95f066abeab9de69b460d30ad58c5b49d0a15d5ad0810a115a46b32332628c1967614df0b6b323142ea778c52da16d5bcd3334c284697534595)
(k 8 16 0x2ae2eaaf82ae31cdf59c790af1572b66fa2629a514534eb4bc2f53d0bba9a2e697877aea5b410e6982f92e13663abe29a58c0d6afaae4785dd5b3065799a19930a5086995a1ba6149d059cbb9a6a2867cab9872c6a68a6b2a0bbaf2c8a8a668698cd0a31a61e40face979335ad5d43349d0ad13a28a669753148111317528c2ea51861d7515f1debc99a2eac290231a2eeb4840aea9e97ad0818ec3abe50c26cb694358c1d64b875946658979870c558cd11872ee57cb3828cbd4f4d324c19aaf82bc322ab946688578469a2b3855d773341a219ab3976af868ac617918a3125dd6756c5dc2056f55c59d5f34d6d0519a22be34419156caf3357b0d155c56cab8c5ace15ebd825d7b57cd317f0d6b0eafac6a685dd6f05eabe15f2057b2de698b55d523)))
(k 6 8 0x9d5bcba837ac6028d5b2bcd119677828c89ada16f2345dd6d17b2daa69a211a2da44d4d2eabc8b18b1a9a2de58d75504d3)))))))
(br 154
(br 117
(br 118
(k 7 12 0x644664458c12e6b694616a0c35b48b16d30422d732fc0b35bcbd97322c1e42f6c78ccade57c8b31436acc98d18f67454d8b19d60c2a6ceade39abb8cd8b30f221423499146085665735b4c156433ecd98f0e7186bb8c7ae60a3564adade31e17ab7aa61a912ad596d57d75)
(k 8 14 0x37460ab62de564ad85fabe4c8658b52c41a2ad94a08d5645d55b2be2de2eaafaba5e857c7d1960b6ade57cb98fa2ae3698a1960af3a42bd8316f1735dcafab26286895f2948d0af13e2fcaf8bea7617b57c2beacabab98b98cb5bc56437d912fa0af3a4c59991593049f55cdd057a9a54c5bcd19735645ccbb869a9a5b4beaae0875bd750e91ab5d421cc11a6af8608acb3a2de57d751832b25ccba97d2be628ac8afaea598de87d1776a4e9574bd30c29c578374af2b654c2e64a8b9ab6ae96a2ea2b6b695905aae613e4a88d574be9822fa186344dd32a5285759b14a2e65bcb68c1afa468b78ac9572bcc3314f30b99a22e6ae8af8afaa617a60aea28a2a62bc5997a304bf0af95b2d4b114d1732b62daafaea32a5d4bf06891a2da53595173574afab20b155d7d314e7))
(br 157
(br 171
(k 8 15 0x2bc59c344374c317ad5b52d881d2618629ce09d2fe61aced481ceb3b526fb0e2ee5f4cf82bd9b03cdab2bd7d17d0c31be39da161d6757467c3a4628a55f5990bb97d5759517d1871875f56763430e1220f32bc618e71be33da9575676245f45e84e857a8a6eb220d16342ec609993b4574274ed182bdab2356304574af0df61c61ccd97f1be5f4c30af0c30c337c664cf28d910dd19e2ce2ccdf2c466c61c23da3644bf19b0bb0cd9ba57b9e1b919ec69821863b4314df664375915656d)
(k 8 15 0x17d1732fa6299e3456717e0cf254bd061da132a166ce98a74aba0b999e628c89a2ac8342694e93065655d0ce9a13121e66ada917a2465cccf57567374654c38b39595756d14517f16d31a688cc8c13b4caab233e386342b9ace5dc304186b3b56afaba2fa57c186b6ab63122fc59c1a4579d2344c35742ce3c8bf39d872ec2f62fac898d17d61d672a60b12d42c4a557c374af8bdaceac830e3b58319b31a356be8cdb06027da13125099d3066e8c49a9315871872d4c359d5d1670a19622cc286b39463465fb0e14656cd5b060b3186cd95d15d61d7b5b4df))
(br 162
(br 110
(k 8 13 0x34cf309f33c31c28ccb3fc2de6986f99e5885d8679a631cb9aee06158f59cd32b22ba0ab50c22e589a6c89730cfa2e5757733c32c518b3a867f85f55d15d18b55c33aaeadecd827ca68dfb1eb399161cf32bc26d531872ee3222debe9731851672de749912e6cd8ad9675dc5bcb9ab257833acd866ca1644bb97d5bccb1672ee33a6a59b0b9b3aac861c61caf2b25bd171871a6a98698af66c2f650aeec88c8834d9166c645a91915dd6d06ac57a2e1a66ad9b59c748b117e0bf1e4588e961d7d55cc3)
(k 8 15 0x2dece8bdb0a1b959c67cabb52b6859ca69beba81ceb6b3e0df2da578ce8dcada61ace1a95b57561c2f642caf0d330c59ccb0c995e5dce70ce9d20abb3679ace17e3a4e761d5d15d0bb85dc67abaac95e3459d19d19b32a33aacaba618ca9876143456d14d5d57306e4c10619d2578d330eab839cc38fa0cf0c339c7d45c68839cdf08d45c7983e86d02cd9d3523c8b1234c36c56716f2e60f3186b39736a55d5f46e4e68caaba2cec28c88ad96763c39c5d450caf37d9b0518c337d875b46a4c395d3225b45d46088b8f0aba57830a57b56d88dc8738ff186d4b0eb3afa5a862861b561b95b4734b996d634c104d8c32fd870c316ac884d8a30e761cb9861953061ada315672d418a619a22da5ccc15d4ed))
(br 127
(k 7 13 0x61d7b2bcdd0c7057857946bd8c398eb397a17f1a2196b38b38c72f447c574af31e6eaf664d5906e86e9be1da63ab2a1833c28c6185e99e768df0b391f2ec638af3445746f851986146c885195e146639baacade0952f44985099e32c0a698961c6955d37448cd15ecc995e0cf48c5082d4cf09517e6895e0af2f4c305a95e65ade1862545286195d17f61cbd175123574b699347c2fc589966382d4c305a96260ccb37d5b)
(br 172
(br 87
(k 8 13 0x1572f664d171a2b6864d572ceae8aba9a1be23433ab38d0aaeae84696d65455d4d66c67439c6899519d5759b27410a4689d29a0c334c234cf19318273aba2da574d1157175674b695d655730bd8c699d322ab98603d30ca31a62f61b95ed670d999d64448d6d55c18667ade1a534c37e5d59d64cbd85b4cf5bd7345c684d485dc5dcd35cd9d30619e62cbdb4a19d2ae61b36336336c98cbae673aba5e83363446fd175cc274aeada2ba34a67aeeab8173574c31be518798cf55d6f0c18b999e30661aba186d298e18616d332f69910ccaaed2a2e3525b55d5ecdd)
(k 7 12 0x6295f0c55bc67c675732ec5ccd303b58d09d09d1a62fe65b361bd09d17cbd332c8b3a0dd34ccc8628d097aba8df93ab9ade5182f56f31c374ae8628588a1182274df39c3045cd7516f34cbd0a332d7b0658a71362ccc10c12742eccc98a19909d62c2759d6a46456719d2ba274a10bf942674b39826e8344bb0ceb4233ac696d304bd0dd0ae9a5374a115d1a533a6e8c12341026293a2da2dece8ceb222ee21cb789d634bd34d57))
(k 8 13 0x17a18737cbd8b531418a578c38cb2c56706face0cd98a57b3a19f674b39832f43157328c08b31587187336b397ead8c38274e70e72d4df1a631d5f067d672be6f82fcc50629cecf85f851b3e5eb0e19d61cc703725197a32d675ed4d1870df274be8af0ca99e37450c5f4c537cb10769466541ba17a51b3a19966c2d452962a1b7e17ad484e8bd16a2c57d1d53166a4be97ec882759106a55b32ec399119f70cc58cf86e8b361db362439c3041e651b0e35269879b566445fb7e0a51a9274dd1c92f45aa2ebe8b786e8d49622fc51b0e0cb28cc10c5162d584e8bd34d9b59d57))))))
(br 158
(k 8 15 0x564205452ea0d35dc42d591593cc678ff19d5d55d06982a99a1ab3acb68d30a361c6530c6a471459c698af967335a16ac6a5a51a16755d0d48ff5740d22ce284911d4c32b22ceb6b0a214bd08d067b2aab85f4ac95d33ca70ac90b2a633d5d15d334bd2541853fcdf0514a1614c3145159342ababa2ba5e833d5730e4a9ba0cc99ab68ae97d0bb95a5f466ada3054517a0b399630c1542ee54c7f0758b24d90a6697a15a3359915f19aaeaea0a19d6668c70cf69433d57254ed0a1058ced2cd5f14559c58cbb875875986af95314211a27eaface0b33ac2fa614553741227699a5e8619bed585d8cd0cd33c58caf8b6ace6586795b2865785582851327cdf63c3ac06b26c550fa514b30bd15f2cc2f4ae8fa2beb6859a8a1be30d6732c5ec11a50cc358ccf39c102316186bb99b3b439d8f5b417a2a8508bd30c6656d5f43b4be99a0cf63cbea8a31e2facc88592a5759555cb5)
(br 118
(br 162
(k 8 14 0x2c65644ecbb99b574be8ad8e0ac6c88186978a33442bada9822b21a2be9ba1575e45e563173574be99a2fa18628d5d0a3344ad234ba8b19ad2ea08715a31c8114a30d67026c99164bf0608b52ce5e59b1675dd5d0b30c3b821632cce091a40863c0f6c7ac6d6936336ae99a2e64ec305571631630c328c5dace1966691a68ada0a09022ce3358f6a42e63c87590a19b794d10d116330e4299a1671e463c609a2eaaf25642ae0c36a4d8ace58c58dc919a37aac9a2be81e4bf98611f6844ecb9b2a5dc5dd7d0c166ccd1a13365f4d296d0c32dab397e32e5fcb9ab2ae83ac336d4a3e1d67382a6409d6429a2ba98a2e61a26b4c6b0e1ab754d68e75f42b4204a3051916146b19a2c88408519a254d7513b13b33c619671635cc5dc61aae0fe33d53334177644b99a20a33457d1731ce6b57556543)
(br 186
(k 8 14 0xac86d5a912a0cb2d56d1230b36ac7f57c32c5d828c4a97a2d4c70cb37c9b0cf0c72f473a862c616a12e18a5aac6069314a332c0ae9be628459764884096a7385185646e49197358ca331412228cc52ec6397a6185e8ad9fe5645ed633322c64fc47cc73446f94a02c6a197612a4d99e1366184d98e5e89795331416663863ab228cb197747c15b5b4b19362f64fc30d6357c244bb8790690915dc3caba33240861ac662996668a68ac94a2f21fc1822d56d02cc7f344a519ad58bf92a33aa9abe10219625e518cd2f43345aaba2be2f55312a4d85186197a5cca98e750c4bc564e714129a5b44bc618e7564d10d156c16668821cbd30d5f12f254196618ac9ce1415fd5f15f1ceadb3219939c5e98f0ccb2ab985eb16a98498bb92f564564e715930c0c328d592f42f55302956d6ad5f75415f2fe438a324c5dcaf85eb3a2beb99862bea982cc8716a11f2ee26c87204e70932555d314eb)
(br 166
(k 6 10 0x688ac85e85f9671fc55ccd5b4099374b697a4d94a2ae1962daab99a1a52da14655d9530c3445eafab18ae8654c334ab1ab20e704394e428a534414a6692f204166488a35742fab1828d5922cbd3acc5)
(br 182
(k 8 13 0x2ce3366698955d9915f2b219a30d5719b28230d3b3442142fc27eac94a68868868863ab6428689990d1295572c6574cd65406797aac830cabab26885e83f957344bf295a504d86e8e25e88109f96317a43858c5053f21cff15714661ace0b33ac19655c9daba2f49b0bd2946197e04d88d1659515d10e2348917a10a112468bd204cd2d42fc28c146678bb1be52ace15d60c146c1ac60bd28c665d533e1775757b16ab38b39872c61e55730c28c5983c88b30c30cd117aac8688bd0409ce2945e8c32fc6f442830cd129422c304d123430448973574244bd564eb15d0ac865aba45860966468469a20bb19e469020f355c6598715731c57d3f27c1e4688812babb86581e4a555cc3334c5)
(k 7 12 0x224cd09d99a488345596941872c666af6ca86399508b17b13f15757cbdb6a668cb973186ca8bdb4aac847ccd2ce0a330d5958c6542458315325430ccd1972fe34ab997b08d1ce30d5f564eb06fb061793343db3e19a5f8bc8cd0916a5670caaf6352beab204d89157ccd2b22b224451b4acc8758cd0a333c954ecc5)))))
(br 162
(br 110
(k 8 14 0x2c634caf18f30a4a830a2b2ae9162ba4a9363561a2b194a2da24c5184a9af58c17b23434a62afaae8d15cc345432bc254668638ac8a0afa4a95e0951675dcaf19a19a11a66caf5655d34ccf15d0bf09f14e7598222c11a11a8b9595eca184f89508d2babeaae578a18a1afa15eb6ade2ae30a126ae859d7b2865b57d2bd870af11611a2eebe8b3a8234aae92a11a689a60c5062a2ec295e1166894a798518df0c2b7e25459d172bc28237c8fab633eae8578659be31d675b42bc5746f91ac382855b0af276ae9360df59c59cd150c3ac518cb58cff08d1fe11a11a2a8234c532c04395e348ac91a628d328424c5f4d32b2b9b0a1592844c824cac9422b24c9a617b5f4535a13141e4498cd8459a95cd5919d3fc316352b398a0f6b52b3af6be91aae8644ac91a688628d127655c2b2688b9941314af294c3)
(br 102
(br 104
(k 6 9 0x314bf18e18a4f85191a34c0af27d6d2861822ecb191a7f8234d31fe4ec579560b204098a225771d4224116468ea204cb0c5294c3)
(br 174
(k 7 12 0x12abd8bd98a5796333cc38bd861b0e15730c67aee698678698ef5e42aebc8bcac62f2d18bcb2e1ab08133db15cd0b1793cc58c6fcf30cf0cf55cb1a162162046582050b55cc36a57d0d306996942c5dcb4b2ec58b4af6336bf869afa1e6197674cf01d4af674c317d1e6d483ccaf655731a9067b52beac6ac8304bea3e1de658186d5ade2d2bd99b2bc5ed630ef61cff)
(k 8 14 0xd35645296333c7f87f85651f2ac64459d7d0be9a6468be969204b199e15652a2e2d49501425299e19b304b19febc86794e079173304a52c66187f8a561c3142947f9423ba18a6790a1692bc15633d7934c5a56345c42c1a65bcabb362ee2959145d6d0ab8b796322d796542ac7f88b9e6c3833c50af264433d952d419b30e9d8eeae6508d5842dab64455c59cbbaf6698caac6a68d58c39634ec698af2e63661d59d5a46742946454d55c9d8cb5b4c3205c116d0c894e58d9507f8cf2d56930e2a611ab39631630951915a4d356463d6d45c32c5bc15eb4975674811874ec33a578b1996ac9860fa1a659cb192a30e2d56d5f5ad)))
(br 174
(k 8 14 0x2ce30e408f2a6859ce712a3a830e738f22543cc254cf07930d6723417939d130f359c39c9f15633c5d1132ce2fe5cc6acbf93b2e6136b1a260af6a4cbace7385cc6a57b59ccf0d308115744c352bdace2ce698f26189d8269570dad288582c65799e2ac5cd0b18634b521572c62bc8134ad89d2be82fecb98b37abe9b53426545fd9d1636142aec5b4a33a19e30d571772fe7385dcbeaae69b3611f39c578d2aee0cf2bc9f17718234cab0db857b7e6551f0cf5bcbba1608b73cb78d33cc58c6fcbb8f32bcc35cd59)
(br 166
(k 7 12 0x33e5d41ce34d5b6ac2f2b3af62b639c39d8f61c61c61d7554c3427386198f1b932a34ad89cebeac62f229c758bd9a618b30d630c361c65469869b562fe759630e761c8b5cc6cc356ad861ac6c28116678d35cc659572042f26856930a508d599f2f655c22d630cf2858f06fb4263c58c6fb0a30ab6833c85142bcacee086186755923433c810f31ce428ac8ab0c31564095e2fa0af67559294d1)
(k 8 16 0xa99671bec786e56766d852ea31e4ed791c15a4811590e75e4d10b19a939c61858d592341f44694a20426c2c64695e55c748eb1a922659cd30b39e6234d1254794235d55e40619be34db31b36ac61d7b59c6ad73037c9b15e30c52a161869797722e15e1791e4ac91a2b22b49b1ab30c2b4b106189b45cc38b119f1c963cdf2f2369ce12f2b259c8d179294cf58d855f430c44c0d31361be89ab67386cd5b30cab9592059508130a52844cd10c29ce06d204699a20da344cf0d13cc1b31bcbb8b12b436986b39595f42044a84a9a21be28229461d8f17b685671535bc6c437c37d8f44c61ca08c359d5b6141a62f6c28c29be345675f45f45bc344d37a4c2ab246b3a0c7504504df0295410b3b3689b822ee295856cc58c588a508130a295132ea2821466f86998518739c39cdf2356763c02c4e71e630d672e65bda911772459db96157d0bb8f30af30ca50be98f44c8d3456d)))))
(br 166
(br 110
(k 7 11 0x30d731a61a6ae88516728261d6d0a10d593f1a561c9b2f4614b3ada1d60ff2bc34ab68fa59c7f11a6894a1a55b4ac8638eb2c614a1a4214bd0c31e458ada17b45c61ab2c28cd1130c30cf06930d9d156ac84fd9d057ab23e97a17d284156348af6d4cd574c5)
(br 98
(br 117
(k 7 12 0x1751a61a66acbf0b197557c58cafa5e2bebb9961425647785e97eb983355f2b22b2bbaae37e2eebe92f2bc05791ac28a10912b2ae9161260ce94e46ab25f4d10b6b1e2dabe850865d9d5745f4d1564bd39c24cac8bd1855f41636142844597d2f2ba97a6196217d5042cc5098629c2e65753f12f54c8b09314a29cd108114227e4597d2bcf3)
(br 97
(k 8 15 0x5b467559066cb6b0a5f5676acdf17d05197a6156d61c59ccf85fcb3a465646d4c28cfa465646d39c5fc33d9f25e51825ed28b3ada5ead212228c5fc57a4657ccb15919e28c1852ec578dc946704591625dd9f12f19ad88334cf25eb4ae6b185e8b39be34c4bcae8cd98b08d2d2d9ace57837e9195ead848c3459d59cbe9735b4614beaee16739c6d459d855cd5916d19e34c59c6155939c33e4bce75f461c5ccdcace5dc6695e18539cb99420de57c40996b1af62da6942c6368b693a2dad29957041635f5590af44c2b24eace688bb8b68b6b8a336ca92316d295c13342bcd58d30bf8d35646fcacb2ace85fd9556cc397757557)
(k 7 12 0x45ccaada58c5dc56557574658234a33441572f2b695d2045dcd10c2af61955ecd12ba37c60c738f34fc3442fadaaba2bad28b9b2aabab219a2fa574204cd33c588c295d39d632bc57468827c68868aea25eb1ae615e3455731c6582157b08b97e55c22ec78ac91a5797a2acd30b137c16d2ce32aac95e091aba578d156d7b029d2f25c1a459d2f2bc2bd5b58c2dabe96331e31ead95937c0fe2bcad9a21a65e8c49951a65f4675595755739d13)))
(k 7 12 0x45cc38af0aba1618e579a22da2165b4af5e458c30d572da0a330c42cc7344344216688d59870d14fc57ada1a2699e611a2bc58ccb3fc22e4099e42b2a35a0a5214d119532c2c6698b6b461675b5872f45b42da1867f97abd8af9d617a698698ef2da3458f0eb5cd7907faf20ab6d57357575)))
(k 8 14 0x17a898a33fc30c2f4ff57c1a52265eb525b49b19a1896a42ee6985dcbd9591590eb2b25eb06e8b3a2762f4678bb97b2e6ac85e9593fda96949517d15f1325ab6a0eb09317b0bd34d2344cbe8c49fed485dcaf19e12a758c30ff2ee1866fd735ed590b397ab6b0a2262bc668c30950c313e50ab22b24ec618919591863a844cc192615e27cc30c32ac37ccf067b2e18633d7b56415e798cf5b5c51a428cb385ed672fa0fa22c5196f44c15e89ada12a29ceb3cc2fa7999a36a61559057a46564334a108b246564690cd0e919a349595f4c32347041544ec7592ad482eed2b2e38ad4855b0aac8468c2ab20de4a82bc9548c38ad4afa3484d834cb1ab261858c6f13e899421a51c56d2f4c5)))))))
(br 117
(br 110
(br 160
(br 90
(k 7 13 0x664352c198b18b16e9787097f56dad1ab2c256c578d3143316b1862cd4b26b2ada2be0593a4898afa5e0b12f468adab2b1a15b38462d6d614584595635f45dc2265bab60a90c590a7097e76856ce13a55d17d1a61a6c285758538458c97ada2fa12f58d6d64545)
(k 8 16 0x2da2da768aa1daae844d6d1634bc44cd30db1ab2c6b6b22a282bea6916514514a6ac62c6534af2942a42a4c5050ca51733859918a15f6a41a58d0fa31a31ab999d0596b4e12f42e61b626c99163224bd5b41acb99630c9b3ab6858cdb57c2bcb69a61b6a19a2b28529ea0bd384508a52da54d850708b691a68899163165634a508b2a45087099f0af27eb6b0a30a62a9a16563c5b858d2f1d270831eb99692de535852ca6286896302a59147cc5b0ab6a8a31618b5b436cbd1d2284e109902c94e0b2518af1427098a1e62de58cb993f36cb697734c34c18b315a92da6d8e957d5d21411f5b4c48c196338a3b4be98aae83e8428a30a315e4685788b2c4e10578beac6c58c9b3ab6844c6d98e30ca106d9462c5430578a33846d8a131565063c26cdb2f56d036d6d2f436cc326428ca116d614f505b58f2fead9532de18b5b5630b1ada548628a11622a42c69797d2bce15146d))
(br 174
(br 175
(k 8 14 0x619421b6698d48549c2142acae64ec3a51f1594443843b5a9214734675d11c21a62b260b525e81f5a91ab0abb321269f92a316698beac67088fada0b7254cd00c358cbf38424d6d62ced2d4022cb53a4950c49992d58b08b1a6ce9c22c633ad693d0bd3a41262dc7d2d5a9058cff1b6d498222212a5b85b9861632dc619fe36ccd59415926462cb5664698386ce846b32ac98230662d6d4d427e58cb6b0630658c39d991a616e608c356416e708bd3a40a1564c30c32dccd062da92dad5860ad254c2ae594a9982bf8c197d3125b56336cc5)
(br 155
(k 8 12 0xbd3fc56436d7369c73b4a0e1694bdb3654c0fa12a1f5a90b5285a56241d2b98cf860ab2ce856caf17e3fcb55dc12a5ec4c86d942d48bb8d31a55cd590a10a9254534a98ceab24282558b2d4e16142ae7999b05eaee61856597312a98d28abb126d85ccb197f0a165d592ee17a898a91b67398a17a3145087d0429b61ad58c5a96e17a7f87f95e7089e8db05ba7ad49821c212a22cbd96e5f4314db3345dcb98b996f2ee6984a8b7b3a7085e8698738f33159d04c98a608b196f2dd9756565)
(k 8 15 0x1ab19331622667cc58d3694c4aae60c55c5dd851a6bd86ac2a51f0ff23ebd9896156317765c58d7f1855bc3522dea298b3cc5fd5305e8a69c2e49635dc27ec58e12c65b4db0b69b627e5b99a1ce2fa9d8d2aee3329a96d13b2ee66866ce126a5b4db67c39c5bcf317766c304b7aa6898b79991a53041c2e0839cc55b4c5a7e1af2da34ac5a7e5fcb796e19a4fcb6b2ec185bccb91634a6d4315a93325781cecc95e332d290a32e5b4cd0cb9a569cbbac60c316e669772a6698438e69b50af67464d994d46d4b70b7ba2698b7ada5ec67cbbb4a58cc1565730b70b79e6cd866d6f3fc6b4acaa62ae9d879850a7a44c2ee9d95b60c5bd592bc6ec5147f9591593145bb2e0fac48de9456942d45dd1f18ab69820ddade564f31b61af55c2ca798b69b6b7b362b2a99a62fe4ec62d4d08512a16e5a8608c512a4687099766c6943056d39d830b56b45fc9d8d299760d65062ada2d5894fd69)))
(br 118
(k 8 15 0x214d113229a56ca916a50c10ad584593f2a4694694c4b16315630bd2c66642944c8bd3d434a3c85e90a628428bf98a54ada17a1eacc8a909527ea6b1a09f1525f85f97a5a8548950a190a2862a5a529412630d6d0b0983694c898950cb54f4674d59811ab5b42f6d296d30254d994d55f17f2ee4f5370a911604fb3ec5a7e316b18c18a93144fc56d9114313f60c3228f98b2fcb50c304298a1525a85eb4a58cbf67c2a42a4791826dada10a18a0c5694795b460ab219d304d294d0a933230428ca196ab684c863cb797b302f6827c89132235a5305594d42ae58cb7831ca929a2eeb1a3e50d910da8628997359919917f332da84cb9a608ccb22aca8ab98c6858cc095208b2ae58c50d3d2a467599295a515f0bf47c47d630d585eac69e89550cb506d92f2a45e94d2b2628628bd94334429a58d9125e4f4a95157d)
(br 209
(br 111
(k 7 11 0x2d2a985a8af8da1651eaaf945664594cc98a2d23149bb0a13e5f53530c29c284594564be962628564c529c8b0bb1a250c6093e26a5a857d352fa4f4a939c58c7488315f152508c18afa7639d430cb28c56c9b82356557c57d3530cff)
(br 97
(br 96
(k 6 11 0x16a1424a850d7d11f1d2b9a8a23e50d6d05a51f34c5bcbd96357c444285591ce1dc7f857d5727c8d05bd73254af96eb285ecb096d57c57c9f19f2b657caba3e0fa47c2dd5f5bc5857d4d461434c254b759537)
(br 90
(k 7 10 0xb98952fa13e5955f26a2fa3b8625691655cc5157d0950932b6b296d57c8b1371654f49a8b2a8a5b42cab693d18b2ca5293557c50d7d6641bc3b8bf12647cd306b49796e3156515f16e2be3fca12869e85bd435f42ee4bd7d51563)
(br 60
(k 8 13 0xa13d4588468b1142368a518a51415f2945887a91a9e97d18a1ea264508ce95b25e2dca511f17d5bcaf95b3156517f2ee17d47d73515990368638ea314a104998a17e4582b24598a8f9620da3149909b98a22c6394a23e2849f61422c038b3e459624b8a705891651822d5f08b47c991ab1fe47c25c5355f22c378bf0ee528be89917b0b294ad5abe4fa6a1d225e3fca12be1c957d1f15f50c5f4604be9855945f54d3142b2b98ce85b8e118a9b93d59431ab293d57c4dc9e96311f50c5cd455f5990930f50d23fc4bca115f47c970971bc0ec4193e0e9142bd8e118a2dc7711f2fdab0a10de0ee1e6538a347c1a4bf34c95)
(k 7 12 0x16e43862a9a16e7a937059457cf528a46b3250c628ce1993225cd451ea0a12554d15f5b4314419370952fcb98bdabeb287a94323e68ac62fa1a222445847c499165882c45f9164c87a94528418a50d6528a57d7d6644ec4d55f0bf54c50caf8c5045abe9a97d28a33b5612a2da7a836ca112a1162b6339622e63fcbe94611a4caca25e2b24bcbba3e5bc18aacae66454558c6d0bf09747cd3))))
(k 8 15 0x2ca2ca668a69352a4cb1821c2638bb05d9ea2d257c69aca4d4a297d62c0d325cc48698ac9c2b98ababeb28459631521b669834d5f09f1e6b999aa68ac97d4d438425d7d0f33221a6304db5cd4547c27c18f564c1aca4d46454525c4d42bec1acac486d857cc14d59f50c2860ff2f56909760415f39d435b41feb495f2dac48c48b0abe52a7a0952b63148b0978fa2261c29e8afa5e2be5b94215f284d30e13144f5436256515f2ca2beb6a6a1ab58412a4baca182b687085e9651ce5bd4315f3a53d5f42ca1e6be92ea28be839d1f5b43a45bd5318356d650a98f31652dce90d3645455ccb5)))
(br 111
(k 7 15 0x4f55f54c2d450caf8da2fa0f557cb694523457d436645b5851532be62856cd58c157d3530c304594226b298a2fa58cc2a8a15f30d352c457c0da58d593143151328458cd10a118aa98ad95327c65c2a658b1ea182fc5094364450d3d13514263d132a434450cb095b0d156427d5f6fc56c2e952c19ce09aab2c195b2de152735630b29355bc9b98616229422cc357c2ca5bc63d635f4b485396557c638c350cff)
(br 216
(br 104
(k 7 12 0xaf2a411a5497b3d4668708a18538b11d4cd09f1462bc7d066b5e2be3359d0cd50c950e136a1c2af937070a26b990a0e12e68f9432d56503359d5957d0d30c791aee9c529a2fe5cd650a69a6c88798db18b3857d058cc7b222c66dafaa1a8a1612ee5bc38462cb555ca2afa57d35)
(k 8 15 0xbea8a594514be9610bf594604b293d57c8b13d0c8aee56d452c228a50c9baca578694b9aca1434f57d19917d614c8a8ab18af856d8309a8bd1f4e90748592542bed6ab616e24cb13843852f5943229a89a87d25426a749c21ab5845856550d7d0e918115f62ce10e150d3d13d3d4644cc8ccafa6142ee5957d4d5452d44d43a84f82dd6525456c4a9262faa29353842dc698254d347c5bcaf8ad8bba8a8fa6a12aa18a18b726a3e9320d612f1ad450fa4685853513553436d650a69632866da8a5886044597d4d458c9a8abafa4a84dd656141554d0db1635f458d2f514c51e43d46644aa7a04a9c22dcaf8e9286d596318a17d254d30bdabe33abe973665650b72d25f4cc8c898b17d66563514cd))
(k 8 17 0x5a42bcb49c21121ea4c8334f534a4687a9521d42bc851452956d0af27e57c214d3152a68a2afa2fa2b236c6e56d5cc6ac69abe33234c5ccaf385650af173304afa6a1692a62a6b9aca5f45cd6d1355843327a8b2aa6af81fc69b56a68565731eaa287aa7e27e5ccaf62c384b68b2abe5a45cd350b6a7e2bd4d19935ebe8d7a8a186c58fa2fa2e62eeab95b51457c9f8619a6a685ed450d3535690af2f6624be8d30e11a6b995f5951f06dafa0b55b55f18332215ebe9a5584ac8ac861abe5a4f515f14634c578b08b6af6618cead2306c486099d34a182acae6b28b48db16d2d2c88c8ae62f65cd5951543)))))))
(br 160
(br 122
(br 94
(k 8 15 0x16629c5790202da3792e3f85b49726c50caf9a528457c1024badaa6ac616328c28c7f1ce11209787f58c6f284975d4db0539ce18f2de5fcdb29a57c6b56508b326ba92e688312594a158c12625cc50a126d7531c25eb185b86289793615f06b1549b1bd6309b0de33810eaf8b7aa6ba84d8b704d8de3f8c758c5d585026d8f58d65284db04095e25e1752da5ba2662854d1332c57cb2826c6f0c5535630b312e26c50c2ed7958d6d36ce724419b05bab657d6934a2dec9ada31634ab68c7acab18c595f2c62cab7aea6d91334c344146b69965945b4d315b614b5)
(k 8 19 0x4bcc3036c8116e6988d0db39c2b658ca19b63cc6d0739a65a846986058c15e4083aac63c86d972e09ce2346d1e609d88b2043a8da618b7073ab609956cdb15b2dcbab0a62813b1e4b18da6d89796a5282ccdb17228c10e599ce1760a73140db29cc55fc1fcb939c56cf304c92e12e5c9863686d94a0af21c518408931744f8a52d430c8d3456d0699ce1ce045aea67ce7614c50d30b9b3e15e34d8f39cd114a18e1ce204c52dc2046286d08d12f294d130c2c62847785d49f9632847f2e41664c8af8509363bc352c781fc81284d30a12dcb9214284a5067d5b2e633eafb561429f9750294971b450ac627e5b98a6da9a16d244ba857d7511a2eaa6848ada1225b42c610ab68b194e6d9752045b47925c344a33140913442dd75163534972940c5ac64b84d89136d6d31206d25c2f2af96d1e54d0369a2312d6aea0da344a32e40c758c31d5f4bc32ca32d4ed))
(br 118
(br 186
(k 7 12 0x18a2f5615b56f063c97ada1b63569798a5e86285e8792dccb58c5bc62cc554c5b45b4489a22a45b4528b196e5e8b957c5b423e3a97223e5283146d2f457c28d6d214bf0b18d5abe50ca990a07f32c5b4a19a248854cd11862fca29520d5ac654c9103c891152d597f5b45fcb6a8a6282a475036a54ac657dd52ba629727385b44d8b732c39c65986196638b6999091574c5065ada0b732c912f4b5)
(k 8 14 0x58c58c1e4a35b417ab69b64b82e658c3390ab685b5a51e4bf03cadabe82767097e18e17a2045199608158c39ca918b5746acad9161165e85e53b13b47c738cb17a9f97eb696a36a18958c57c2443c8c4952b192eea825e3eabfac64bb4a10a2a4bf0c49525a84b9630bd0851a45496d2fc4fc684c4ac627e58d7f36d5d16106d1521e563332be80a90f2c1ada5dda52ba05e8549ce2fd6d6946958906d152beac6a698a17d0bf5e4b99c22c65bcb99520812e4344a5073ac66aca90c5ac60bf32c811912a45fd5d2d56d12f18f18f5f439c684beafe63cc58c78a95b52f58c5fd9931545))
(br 98
(br 166
(k 8 16 0x1ce36c5e89fb0a0c29a539cbd1a6284550e70d5ada356c49a53425e9855d42265b8698adac617a509b6392baaba0bf1a67987091616250870870aba5d4b717a2ea2bc9f9630b935215e58cb73425e8bf82bd5b2e654d851532c4384b697a458498c794e2bcd139c1ce2f56327e1731a22beae8b297ab18698bf4fda91950caae619558d7f574c197930a5d4a136c850738755b40db31e60d656a460c3ab4a6256316328430c508e72bc2fc2becf9863cc67c2bc9339c8b068ac62e6aeafa1ce172508508e722cbeaea3686a4db08d5b46ac67d6d0db1ce285a51b419d284b69b630d69063d451b57906d96d6acb98e78d5adacf8b6a7e2a6bab0a3c84988f86d30c5f4bd15f19528a1c15fd6368425eb48d5a8a2dab184996334acf8a2aeac78b9afa738698caa7e5d4b18bfafa0b9284bd36ca9)
(k 6 11 0xbca5e34abf8d9b1eb196f06dab65bc5bcaf0bf897b1e738295a918f64c6957d36d630beb1e5dc739a65d56d0d59634bc4bd7d23416e7486997f36d5d))
(k 1 0 0x0))))
(br 155
(br 122
(k 8 18 0x2be2ee6186755b0df54d8116919d56c62d5f62425425c810409862dc8d19511a5085b8a115f62c699722f5590cd0db19a6f8ac82245bca114e6984098a08925cb70cc94629c25cb7234cd14a11a5c98604095b0f3254d318e9e8314c31532b65b99a5a82b24699a2d26d9a20c53441426199a2d4bd5942b2618b56141b66f8bb0b498616e739161ce9f86f8669864fca10df1a257830c79b1604090a18654b2a5086198a2be2845399a1e639c619a217730cbd34d4d0669b62b2152ce98b0a9b3215939cbb8c32a63c98a76862d4d06996e1866d99a1866286286d99a688c89da2b65ab2a16a16e1b66684b8b53b48f1533163e85e8cd0cd57d9d0a913d17a6185d8a7334334df0ad9865a94215f3345b85b9ce0a93345098610e3445097a12e76830ccd2d4c568d75)
(br 158
(k 8 16 0xc161406d384a159445877aea142698c49690a13122eeb4850b52b2834d8b16558cac8578c718234d776943121a536da9284738284c334d7557456c0ca9425bab624cbe9c21c2a98af8f32faab85b8ad8af0b731c2fa2de5b89358cc338416e56c2bdb33842b62555f2de619a62ba60aca0186508bf14eb29021422bc5496e142be9c20be9867095d2cce70be95d27e708739531866997a5a82f46396a37ca504a9c236c528618b50bfaa6caaae2be2d4ae97a38237c6a4bd03bbaa316605c116315f182b797a346bd9861a637c0d330da31b65086196acc8142b18d32f66181c25092a538384811fe5ab2a0b75bc5a55f0d5abebf85aaea0ff58c3fdab5dcbdabab299a34a316ba8708498c32faaf96f2f616ac4aae16a10a2d4b339ced)
(br 118
(k 7 13 0x5e8ab99a5a85a8c512a2eeacb4a18a2fca985dcc5085159315a532273818aad9ce54c3158f2d43345a98f3162cc3e89533a314bd5d462c314314bd0c539d595f4172b98cd05ec85186ab9752fc2e4e7054d8b5d4bd1770790795f48b0794fc1e5753154d)
(k 8 15 0x2f25ccbd8ab8a98f31b630cd3654ba8bc8699865e8604c31be5743e8950db0853845d4c3162ca8ba94a508382ca8df2ba0cabc23fc784c3194ceaf214e30c952841a6328bd9756d43446192a2f6ce85396edc87f8f30ff30c34c5d869b3a6acdb08b18629cb75a56506981e4a7214db15e1b65f4930be9b62bca513f15334c709790baab66f856d651c2ae9420df614689621a614e4fc6f0fa13f34c8b13f17e10a469a279815b1bcdb5744586d94e2fa6897a0f22bc5e4ae88d4fcb708999f5e4bb8458ab95b2d254b2a2b610aca9a21a21a2caab207d122688a130a2f25eaea2260af5cd591731e6cf8cf8b4b2a2e6acb3a33ebb95b574e718b2ae2b2af81beab92f65c4bd8b18156cbb97f6f45dcaf17d0d2a5e57af61ce1425f4af67c2e6605cd32a2d2bc8a10a15743025e4a16157530cc5))))
(br 115
(br 118
(br 200
(k 7 13 0xa29352fc1be3c9860db58c4693508f26a1b6a29751e42da2b69a9b61b6ba9525c8b690a05e4ba9729a9b62ea659220a936c659321451224582348b2142fca90234b3214514a958cba9a20ca5e8598514a92fc1e41165f8b21365e93532cb5)
(br 175
(k 8 12 0x3569a8e68ba8cb1867a85d4b94d414e9a89a952608f21b63445b4a917a2b26ad350b91352dc4d479085344548bd5d5a513d0688b95653523430c172a99631862ccbf0408bd5e459a5e15d2c25d45c96650d3d2d41669e89e9726041e4548c130227a5aaeabe85a97f2fa17d2c6b68d4aea15254d812fc1814d479163172be8608428f25fc15260b4ab68605353322c6beaea6d89f85aaea34a2da5d4795342a57d4bc1e41e57f1725f414e458b19992cc8d564c5)
(k 8 15 0x5740a9314564b36cc1b647b26ab86095950c55cb51615d4161694c52f66249e832a43aea36c9ea860c52a45a91f0c568ccaada18a1b74bcd797734ea2af2b185e8c50c53042c6664ba8ac93e2a4d10d3aea63c3045f5755fcc518f4fc870a698a11f315591e426aac8b18c3063d3f21d75029d635647f3159f050cb50f25f57560c2b2468b709f4d4548619750459025382c83f94e2cc870c32342cc99314bf0c517f0c514d2da4885e90a9fb4a2a44d4329821573057d0c7afa5fc9faea17511f5f4c517550c6645f4ba8adb0654ada2ae2a467cc54d47936d73)))
(br 122
(br 175
(k 7 15 0xbc95b17916327ed995b5b41b58d2e40da5c98d0b95b5590b18548d167cc1a9a5946949f9690538f2694ac96936c1866d96367c3469f9632f2c1ada628688d32c65e82da598b9344344c50d12f417f58d4d1635b4c34bc1526f8a717a9e85953d0b71862869eada5a86285c9421be31421cbd68c314d985ba5e37cb50a90a72f42f4b55e45b4a68bd34575)
(k 8 15 0x2d432c9f15e1955b431450a9aba8ad94d60c30c1e4284b9534694d136c152186509b62ea5e5132f41e46548d0af0d32c6469a2284534b91a32f55913d1b611f27a6996a0368408ea4d88d15b4d4b937c1024686d0812d4c3026cdb1b49909e9b634ca100eab69b6368898b52346bc234b54f4a9036d1f68c34c2ea534cb44c5d4db5e4bd05499d29a3685a8ba16a5e8a28ad859aaeb68bc8b325ea68b685990aac91a68b221be30c18337ca94f41666f8c32342441863c891152b68baa9a628548c50488bab687d0c98c89528991a6885b45b45e55b2351327a5a8c793d0ab9866d9592f569))
(br 98
(br 154
(k 6 11 0xadb3e2fa2d5951595751f15eb98ba8acae62b6cf8be96abb8d99933562f46d85f99f5cd5700f22d56d2fad58b9302ba85f89306746d2c4cc8ad96a6184998216a5f45caeacf8cc9773025ecba95d5655f)
(k 8 15 0x61b0a344608345595cc15e47c5dcbfad2ac8db5742c65cd8f5b434e32abf84bda75e5632f65dc44cbaae62fe1a2df9955645e424cd12b23326d83c8cc98f44c3455920454aae17355cbfababe8362c28d12ba368b1897ada5dcae9752a42142f422cae8da36c549421791a24295908557428ac78da4686d9591455e47905e986142bc8d12baba836857aba28a54afab98688d8b0a2feae86185097a0a12447086d9722a55d0a93444fc990af0b1ab25f8ae8d144cc191a08d614795cda50df06d9591b42c6cf9832b26fb821b62a5790db2f25e81b65f4c32f57516d2b22b24697d344284bb8ce97f5655d57c186b985cc9117f2a42feac8db6755d17d5b463cbe8932ba17e5b8db5e410a508797045d436c36ca92b2618acaba5e8ac8a9159214d15a54d))
(k 8 14 0xfaaf95717b2ee17556d5f15f5cc2bead98255d6d03057550d7d058cb315f2fc58d7d09fb46699c22b62fa609be152caa7a069abe9e83e96d304adaba1774f4322b69a22ae58d7d2baa282fa5a86a4c096ab2861aea5085aa8604b986b29856c4186ba8c129c30a468ba9421825aaba2865ecac8578bf55c47c67cbaaf22d55b18f54c2ee5651f0aea3ecb95709f67c56ca9b1e2bc5fae61a65ec3222d4b1376d58608c367c67c2dad18d4af2d5aeaafa6a1522b657ca9859aea5e40c2af8afa3e698ad9732bd35534bd))))
(br 105
(br 175
(k 8 12 0x12630d5d175132162688beaba0ca61830d752d4bd021cc32f48d056c930c59892556538428424c5f45b9425a98619d3164a8284db16eb2832cb71865aaba9e82b2469860c59b6a6aba1422a45f4db2f4c517513d384594204b516516aae96e0b1169594d136c534ab847a3e0bc9772c64095d2fa50aca1652844a8b52f4c333410e5a8c889e96a5b8254b915227a5e82dc50a7a5a82f24784796a2a48114e12a12a5496e669860b4aca6686286299a618344cd17a30d7936cf5)
(br 180
(k 8 13 0x5a81429e97a23e2ae254bf2de2dea299a19a4f4b50cd27a564655753d4c35dc2fab79572ee204ae8c5068aeaa6821cc329a63c6cca2af212a2de162c7a8a688478a290e102c796a668c289504a99a618619520ba68822c444d11866684aa7a469ea798548f50f5254534c50c51653d413f56c63d572deb299a68859427e5bd6533462b36ae85bc8f97a3145bccd30cdb14d0a918f3444a83cc8b0db29d45186574cd0a706db1e688c33d41022fccd2ba5a87a98f2f418f0a190e798539b61ea61979335455bd53)
(br 185
(k 8 12 0x438db1531b6bc8bbaba1573bc5dcbf1535bcc315915953429a58aea23414ea68d10d15f45f450953574db15928a2baa69860a10a930d4d2f4c5017ea998f2dc54c2ba7491a7985d5532f42f4c34d4b50a717518a2547798611f2c456c4a88763cbb9531592ea619a22b210e152588589a26d821d6f17e0972c4469a27988f88f97e1465f4acade2dabb98614e17e5a8c32dd4503bd4d30c23e5bcc316a7985bca116aa98db574cd16f17717a334b784685199aac85eaea61814e66ade4fcc796e29a2da6683354d2eeab8b7aa62a616e66aea0c333463d4d564f3053a9a30c186a69a219b2a6ca9652f210e594d13343226895315730cbd36cf5)
(k 7 14 0x19155cf311f30c12aab8811571655bc34661ac6bba7a2aeae8a18b699155c5dd3d2f43448f8a2b1e0e92b2ab9e62b25756f17a29a6189a8b1a9a5745eaee628bd95729a2f20ef55cb18dd9631634f56f30c15747cc3534588bd5dc5bd8f0f30cba7a32e7996d5bc8715d1865b8a6853b1e47c28a538c32ca5756f36ccd))))
(br 175
(br 90
(k 8 14 0xc31990b30b731c618bd3a45316d0e16655b0bf18a344384c317a4a85b55b2ba302a9aea1792f4ba83a5795742e57d1796042c56d3043842cab197d2f40ff2f458d110b70953fc5e85e986b299a1575a4366abada356be824d3f0bf58c142b1986b29c2d184fc24c5eac67088884a97a668c10b730d5d1651b32b627d110c3304df07f8b70b32f5c132d3d13d0a933405d56535a5b4cd2042053d6cc5d4b713d294c308faea5e46197a7a8ae8c889fb0658c5983855d54c19c659865f860832d831669fa5e0e15746ac6fada3d465a7a2da17e0bd6ad3d3857d03882dd2f16354d7932c24d1f28619662aea0438c366421c3d4c320422cb719927c2347a85ba5e2864f8c32a458cbd5b466cb982f49f60c6ad532c630d5d05e5832ee306a193e17960cb1a5e1792dcb1aa60b73d4628cb30d75334ed)
(k 8 15 0xd105e55322cd195d1be2da9faca1beb183fc5baca6183fd7918d17968c8f986575750b32ba0f25f45cc58d53284db0aea7e22cb7050845a3e06d152254a10d23c8488a92f5ab1a30bd254684be8d2b19866282856512a1fe2dc61aba37c22c58d652ea2ca5d459563574bd0bd2953d04695331408b194be97a17aa9aea9a83c93f11f58c62d731862cc0a91ac5351f1e44f4c127e2da5e56317325e66460d3f13f2cc4f5630b19a2608c3694a504bdab53458c2a56d047a3e3c9862fa30d5d2a610a186ae847d5d5f447cb6b4a4698a09f1845c832d831995cc8d18654d3508f17b04fae630dab03c92a694b947c25ec18c32da58d790cd1820ea2957d2cc644c0aa60bd5f4c55d4ed))
(k 7 13 0xc197716615b2ba3a8952ea61855d7d0e12dcb51be9e8468ae88d0d11220a116e42aba1023ca9a2d4e10548549be344aea9a6d85743ca9a6181a2d2922122ae8bcaea16e4297a628b18b298637c2a6458b294e0fe33ab28b2a5e688950bd92a618bd9792daba8bb870aa6186978619e62dcc55343055d1730b99c22a63fc8b0811fe3ccd100d63caee5bc811fe1965b986d58234f33041c2c597f0e15dc3fce096d63d63514cd)))))))
(br 105
(br 122
(br 160
(br 109
(br 78
(k 6 10 0x146b686256d57c6385e5ad0c72f418ed681bcb718e5eadab1831d630d11633e56d654186b686896d6b458cb697ab4816e8fab65a444cc5acec28b186b5a116d66d6f1870c359d1f16d0b91c22b5ad63d45)
(k 8 14 0x5942ced682cea29b1205652b428a5d4c58a28a2b0e31c8118716751585314187514810c72b4384952e54d035aba902040adad6a8a2eacc81bcbab5a4a95a0bab169f8c59451673145144089515f16ec595ac380de5c92a34462ac6a68c58a9967366ba8c798b18b5342eaa69676446a5651ad366595790bab1e61da558c58cb796715b2c64fc2cec799b5bc6b4b397557dc316f2c662c61cce99b1844fdb318f2dec985698959d690d2abe59c9f9632de63ada5e9221022ea5a4ad9675142e4b18c50ad09918ac7ace2c66885a4d157d6d0ba840adac78b38d99de62c5b5631b347d870d892231c62cb18ad5a55f0b6ae62eac583447cb16b48b68b9b2231ec5ac69fa9a428b4816ec5b0e322b1a9a5b4dd))
(br 137
(k 7 11 0xd599363c618df0515ab63ccf59c2d21020dd2acaf2dac9b1e0e7216578b70ab24639c5bb1ec3ab61752da918b3b4e37c0de5782f48f42c594a6840ada11e5e9ce0bd11e858c5ada5b8316d6a8a24626c6448553423456ada1362d4bd165374cf63d630a68810ba94d58cb733d77)
(br 179
(k 8 14 0x508b304c8a290273857873a9a558579e616d2b4a699e16d514c3314704366c396353429a28a46902d6861830d4520463ada5c813ac7819ec295a40a8a28a46833c5590230c30c9316348c204918ab19e24c619773227cada5a8678558adade64d230c39e6a28a282dedf96e799232a6c585b45e8dd63c5b42f46e86ea9a2dabab1e91ac609d0cb99b5b46e96548c515a15bcc30f30af19ec79635dca304ea8a13f0bd5d58b5342dea29653745d4c59ab0e199b31691ade1e6c9ada16e2cac7aee438234569ad2caa2815a30d456b4bbb0a3121861866158b2b4ce8ce97aba81e630d8b47caf98f27e0b763c65cc898933d6353495)
(k 7 12 0x1be2ee5eaa616916a6cd6d57c36657cc5a7ea686888f98f0b731ebc89198b0cf316c7ac6b68c794527e1de56c63c91ada31ebb96361d4d06faa619e5689198f5b4344314f915aa68bb8b7aa60cf246598cb96d31431e918b762d632f57528c5142c615362ccf186614ad048c624b758cd98c4aee5eb9a1532f4afb3a0b7aa60c36b563734ce93a27e54caf85998b58d4d5d495))))
(br 195
(br 158
(br 90
(k 8 15 0xb68bd0bd7755f0469522ea5eb1e31abb85e8b3b626d4ccaca22212a2a4e115305742c63cab0d4abe4997a33231e5e9ce3321752b6604b4aee316b29532f411aaf9772a642c9515f216654a988d2a4b71ac59431e5eaae17aad8e78a1adaaf839caf59d890bd0bbb822be858e11b12f56505b8bd57d6d0b19a3664ba95f2ee644ca82c655c8f70422cb32ceb69ce19559455d6d624810a998e2a612a2f45dd6504099a2ce4ab66af91e10b55cad891ade578df15f04aabe468284c5abe59d6516511a6556f2dcc3)
(k 8 13 0xdf095152204db0df2ac594b70599561522acdb08f09d2cc13ac49420ea0eac48810b3234a929ce10e11b62dcdd0f90ea152468b784784a9662855f2ac0ab3e55f2a66f99a2161bea985b9ce458408950f93743747c881274549321c1302625a51221362458d13a5e8408408ea2be11ad697213257cdd17531216f54c951572a65e854cb96543bc3bc8f2debb8ba82547cad231c9b57c2aec49752049d037946514b482855b2de578b7ace3bc54cdf05357728431d6d0b762c62d6757ca908f15f15f205570db5140d6468df8ae5185a523222bb8a985195e57cb7334c3))
(br 137
(k 7 13 0x5a8569b630c2d4594c4a46246618bca165786d9bf05b5bf4d523179312d3ade5dc2ac6744d5796c4bd857ad209b39cdf63c0c32bdbf16a08f30c7390b1a331a6faca5dc2f4b68af0ad09b1ab1b329c8f15eb681ac8f2f4c69ce42c334b68c689b37cdb63d570b69ce2de2de8584685b96a73aca1be15e6ac26d5b15729ce70b193613a6d8dd26439cf915615e2ad0b1690d12bcb763c37cb793530d45)
(br 109
(br 97
(k 7 14 0x1651320265451a5351351d42caa2902568614b90812b462a9a0ea0f20f2b3991142569520a15345d4c52f40de5d46f8a2ade31d532da58c3bc6f8ca98ead81deba96f54d6916d55c5b45b55718eaf93a14d1d4a9856d5f2ca2bebaad218b54c224a363457cb68b48dd142b2aae1691912a4750d6aca34881514cd)
(k 8 14 0x6355f534a284095f55c2b46b55f54c6b4c886b54d57c4e8dd0b2a8ab7ac60f9534ab8afaa6594b199a16d57c535630a2b225ccce97954c5f0aba3e2ea1f21e54d3146e85c83c98a5686291f3349b0a28a12cea69a50428a1534b903ca8a5685b4c29632e49d1a51425e8a29653749916d2be54ca28b382ed672bea69530afadaab83bd5323ea2b6615f55c55c634b4abe27eb3a9a1ba5a5650932bea9b160abada5158f16f5946b4335651695355f58cd10d10810e729a28426a0f54d64428cad2d26942d2a68ad514752e415a5d42054d1e4c51452c65d42ae738f95b41c255ad24e857cf915f0eab282ca778ea58c56aa62be5b481334df))
(br 102
(k 8 14 0xfe23cd108f2d4579e64684b84085195e22c4b97a29d0b0b3aca5142bd5b2a62a616a4d8df0d116a1a2859452bd8f18b18b5941a23e54d07f2f5b357c1fc23c534af2042bc54cb695b48cb50f929d772ac58c16f23d5316d57c3e45e89517915323c81594b518f035ab6bb82057751442c9f8bbb1ea680d62fade23d530f93661b96354d2ee5e4b48ad9675945dd751ad58d5f3444fc3e55f11e5396e29a342bb8a682bd772a4408bbaca88837cbaa22a9847d5b2ee2eaa98478ad8b55956d069ca32ae8f8a99dea6a4628a10228abb8b3aca578a297511ea996e3561772055719116eb4847d6959c5e4dd9672b6b2864491aae5a42d4b75b42d45dc811775a57557cc3)
(br 179
(k 8 13 0xad13a18b594af95324c17439cad2ac51431e558b2a46b691a5a8b68b191a3165595337c2da35ab18af39c2da5a8a13e46e86e9e64c866ce7048dbd316a68a6a8adf8468ad08d2d46eaca0b513a2b46eada63418e548815355f06e837b7e13a47ade1ba16ac5abea99860dd59462d4d0c4861b16a68c0aca918b18a29e629ad9b1e2c606f16e38a5a986b7aa607c9a230cb2b1a31ab48b29756055f25411f30dbf05ab7e578534c303e456cc35b430d8b6fcaf0b6ab658d6f48c30c1454d4918b72c661ade62d53056d6d2ae514f90b68f948d6363ca3)
(k 8 12 0x48c6fd576242b657b1e047986abaee246b1ada0f3302bba8a31e2f29aaa616e1de6185b90a16e23e284f31865c8ad08f9862a4dd0d13e431658cd12ee26469cbb9865ea9a2b60812742a4ad30c5dc30c810a993a689560a998624c9d3e426c2b6bb96f28610223d5330c54cd115b2d4bd0d11770bd54cb2ade4fcb704e85bc9d54c6a55f30c2d4499f20d154c56856abe55816a2b5536b45dd5f2ca5b85a4688a154c5dd5b0c357c54c6455f2d4bd0c591f3454d25575))))))
(br 111
(br 155
(k 6 10 0x9e9752b234e6d830d8b06758b5a4db0ad9b6c0861ab233abaabe09eb165d55f2b255858cc5aca0ab62d6918b5d553)
(br 180
(k 7 12 0x13a11a27a618ab1c2548af8dd3e430c30d671572a673839c8757c678ab44461430a4e9ce57c30cc2aa63455902caafa223e4ab0b38d6226c485c86b0a96245a90e2b25585495a7382c8f90c28f92458933d8f0d11720b3b0a31e6cd892e4624f90c306f2e4c29523449d0c293a628558a916d1521567cb362ae5bcc30ef18631ebaaa60913456533456ca2857ca28ea534a92b4db)
(k 8 17 0xa68bc9452da5d49d0d9ace58cac91a13d5ec4f56315b2b254c635672342a63f8b398f5149d0a2a9a6345e56d16d26ab3aae5c83f836d572ce4795a2ae0b1aceb697515b4f58f2d45e455c6ad8b5b414d6acdb6045643343353d36d6f1650db5b49e95958c0dd31aabb8216336d7906fd570cd5e56d644346ab97931a5958b09159c0fe0fec89b6186ac967604245751672ea2da9e96a14d334bc9751ce59c3e53d0a699a0cd2055930d7b6cc5b4352d5b0227a2cad898d5bc61836d810db5b460430d6f5649eaae31aba85958b5ed9d1893025e4535b109b2d439d7b0b530d5b1590c5ab2b68aca7a186ba965066967534b297518d2ea186ccab2bd85b4c5b1e5ecb52ad5f)))
(br 188
(br 175
(k 6 13 0x16d0b696a9f8558b70ab0bd17b3326b5651635d4cf0812dcb510b088ade559a22ae0bdb22aba9a5b42a4b70815d4c33345b45bcb693662c5344daae2cad98c89892ca3663457558c2b4629866d967)
(br 180
(k 7 13 0x3342a64e8b7977334c30a997731eb38c794d44c534db2ea14e0ea6d8b7986669521525a8c58518cd5b459ca997730cb28c5963186ba8bb9652d4bd0baaa65958505d22628a44d8f14d18654cbbace17a274db0b68ba31e4e84897aba82ac751652348888883a96e16e469e617342ca997a366122b296336c2dcc3334d1)
(k 8 15 0x2f65341bf44d7b56c9f86f5b31b314d28a89b1e5dd5716714555d5316d58c23416f6755b2ae89816aa2acec68ce859d8d4d45eb22153674c6aea2ae067af6a2ace15e33d1313f5d54d5cc1135ecbaab616d16a2f42d5ad05eb3a1723456d64466d7556d6f15b59426a6255b2f658d67191191191604bbade0cf2d430c5eadebaaa60d7ace899750b6acec8a9a0bd44cb382d5cd34a346624bbb222cab3ada322c683662bd8f44c23ed9acea6aae9182342dd7716f54d4519917563c9f830d4559cbbaca1e629c16e42c55b22688689b608b6445097a23e3bcc302f59155ccf534cd)))
(br 104
(br 202
(k 8 14 0xb4aa656cc88c897533a635592745ecab8735435bc56d3715b5d4c880ab2d575595731752f65cd590b29532dc6d8c796f2ac47cb7986b499a2de372ce85a8cd55c0c7674c788f55cc5b222aeb1833ac7ae69f8669632eaa18668b991a11ad286756f16f62d9156455c9f98b15b13a3359d2861973349f98f10a235595a56d17b0cd4dc5b4b1b225dc16647c362ab99ac88c8af62f6ac98d5cc64463d735d405d6ccce90a2c62da2a4b70a930ccd0a32ac674c892a186366215912265648d5a54d)
(br 209
(k 8 13 0x19ab29751652eab496d27e57c2d22f5752b20b55942d5752d26685648d1b9704565a502e8bd5d5691b962c44c57d752d56d3140feac8ab95f3141ce62a7ece8ac94d0db16918f54d750cd18d2d2468b493aacb162ae0c79b6abad21b6af84fd5f5d42045edb95656d1532d255c55cc59635b455cbd98d1692ae58cbb99a13f62d755342eea697b2daac9456448f0bb8b2ad2634cd17731e1b6afada2beac82c64babe66d7550c1775cca304e92a2e6274a356417a30ca692a17a2eea6946ba8a68b7969594ba97308596eb184085bae6bb839825ca3204c33351f)
(br 186
(k 1 0 0x0)
(br 216
(k 7 12 0x4095630c5b96750c59d5b5dc33aada26b28c58b38b2b1eb98b4aee11ac8a8a0dd5ec5cc57cbb8dc9775cd67634152b3b121672c6c485dc4fd8d62ca28a2ac6b9857d8b19a03fabe669136cc63d635ed910c898b2f4226ce9770f91b323591214a28bd8d98d9abe63d8b0b75dccd5a54d)
(k 8 14 0x2b65ccaf99a05edad3358b2265a8c71592f62bebbaae35ab4818ec893a594bd9894d42dc4e85a8bb8ef05191a6195f0c35a4b999ab2b1a16709d19d64430ccd56411a66b1ab9865cc8b5a0f31862dcc79773359d1ba16763c2ac5bab246ad2a285656902bcb391f5ccde85cccd30d91173634c4aae1b91232e630d67634704c6b121592eeb398d28a62d915ed4d1c90f929a62862ab262c2ae63d5950c13f2aece8d606b2bd67316c882d4c899d23c2ae6695950c5ed5b066d7b31a2f6c895eb381ba51ab2322ab8674af0af59d5b1652d56f48c65cb39890cd6b459d911b32ce55cc49b611a32e6689d5656916931a322ab8c6840aaeac8c685a98d5bcb48c8aae6696757d6d)))))
(br 97
(br 202
(k 7 13 0x5a419acd95b2ee5cc2e666b2216ab4aae2ee2f62bc44577334644322bd9771595ccb499aab99e0cd56c564549911732d266aae778254a316a19abb86456d0bbad2644cd0cd2d55747c2eabb818ab682e53d19a508b2866ab2469462b2aba460a9a7a55c5b48fab69196a1810b699aad866ab2518c70cd55c568b5644146468c695a0a3564b299a2da5aae61852745a8cd5a56f)
(br 209
(k 8 12 0x143062ab216a315652eeb48ceae62da3222484a9572a65a8c094516555c2f466ab230a28a66aa6b48b48c72ea55d3723c6cc3e4951595bc5bc5088f31c5d46cd632da5a85a4d98de11e6d85384e8ad17a3148f5645b4ac88133557031c4b92a5086698a1652d29e89eb2219d4f57504aa7a19ac8ab247af6af8b98315735649b8ad96f28abb8234b28ac97ab7ad21812ca5dc6645a45192a2f440ab2b799a18e334b7866ad2af85e8b99912d26d84e84e97213a568bd56429ca31692e65dc36c6655957ccd55cef06dade5dc2542ca6d8ac92ab78af96f2ca2debb99ab485656f31c57c17aba92a5a8bb96f2e6518af977177204264409b62d43744e8db16ac885dd7328c534b28c8abe5dccd55d1f)
(k 7 13 0x33a50cb3aeeb28ce93d26aaf8c58b4aee19a12315ec58c759c3357733c5dcef0478b72549e85b8813355f5341975951f066a3e2ee48c3169197747d675346443356557c17b62d5f4f56314516318b2f6af891ace31a0db47d91081334afae619abba9a0951bf1de548b998b3354d09e9b6334c8abe322bbad215b2264f5811972b66757b15b5dcb3acaab8b4857c6da865ccb38cba7a675651735156f)))
(k 8 15 0x5dcd685584095f48c5bada2cac68b9a8a668204bb95f0a9965204b73345684dc812d2624afb5a2b610eafada14216323cc5aa62eead8af840a46a197aba8478e728a898bb89193f5942b655dcb0ab91edab1e17a254255431422da142ba9021575958b57c316af9576253d0db05bad25d412a6799abd8c78c79425a45dc9199a0f963c8fb222ea44c33ccd1b6b9ac62ea4dc5dc6458f58cb98b29912eab78ba862d63334b7ad2a989b8b491f0a363d6318f5ec1b6b48bd9ce9f8508274e1234254cd26e644b4adeac8428a916d2b24f49d0db1521352145d11a4f44e972322568ac8acada2742144ea266285484a99e19e7c99aab83155b1531e609533c2f66790256d231372b65b9692e6b2848c738cdab662d6d44c55d9115b1691025698d040aca23e2055b04a8a92dc6448154ccd0bbab6b6aea070adea985bd5358c31eb28c79ceab8b78cf27e63c66c8156d3d2d595)))))))
(br 154
(br 112
(br 110
(k 8 12 0x26cdb12a274162ac85893a2e61624e8ad55c2c42ce5893aa2a2e10e1542dea297b2c415e2a9462542848f957051b0a578ababe4e9860a3584ac9a205b55728ab3a2e2fa689132a461caf84eade164748558a906193a2ee5495e2f41a46749d2b5671670c319e2dc5783a98e3c85795f274a157430231e6a57d117186b69850be9852da4e82acaf63d870d4afaaeace2ae2a6a286957358418f254438775dc2b4b998762d6509315f2e6439a5574e90a144cb5)
(k 8 14 0xa19571a5344bc8c31672ae30a675590b395957c61d1f0915bc47caf93a618c591305513aac91650830d570bb93a0ca6897904793a61ace2ce1b6af96f12aaeafa2be13aab8458a312a33a362409791456149d59c244244acb1a2da428b9a8a5f5b915f1ce2c45580feac9465ec2b2ceaae16713abea8a8b85645f4b12745ecc0abe6f85e45e9222f26344589d1943a839aac922122458aa2a4c3284ad05bd5315319b515652ae56c30ea995717756cbf2b42751316f2f416f62d652b62f22b6cd8bca8a6545e4ad16f15757d8b3a45dd135742bead847a26b68bc95f0ad2f2c384a8c3a8a0c32b4bbaf2c68c08c0b525dc2b58b1b92f2a2afa12a614be97a0c298b514abafa0b939cb2b0e0e7514ad8d4aaecd8c30bcafa5695f5b4634be9a92ee62d5d59cb5))
(br 137
(k 8 12 0x146628dd066c35b7e738be8619ce6786783043fb7e322679ce6f839caf48d7b06798f45c738b9a8ac98b299b08d0ad0fe6f9ce1ab39c5b8ab63d87063caf196be86d98f5cc6e430d8716d5f5650574ad5cc6f8dd17aacade0bc99ec78366c882d57917933a68b1e738c79babd833ce75dc39c39c244bd16e5a85a8d110b31e748bd09d3e4af0af3745fb0e057a4633cdd15d1bab98db5bc2f663c5b42bc8d1652ea5b463d672b4514ae88d28423c4d96a1793149d61ce737d5b)
(br 162
(br 110
(k 7 13 0x5f43cc67b221671dc234ae8595670550995748d146645873cc574cf15d5dcaf02a55d187264f319eb98c88b784b95d59cc983cd5d2deb995e438be9911731735ecc585a8df0df2759155c5740ee285bf09d2bc6acb7a3e33c66cdf5f56708f84e95eb3837e4eace5f83b9be16766ce90df54c47ca99a1645871ab2de5ccc39915dcc3)
(br 98
(k 8 13 0x5095b02d4ae8f2534af0c36cd6705689d30c4d9b62ba0f2a68b53a45ec5d56f0aeb526742bac584dada6daae1a957433c47cf330c33ce71b30cdade61c2d5b330cdf1872f62ba30ce90c33666f830c8d2ba7995eb3afa16557421450a9a27439d770f32342ceae8d11672d4af05c97d5742ea5794e2646908f9ce1f216a7395e1326d8e613a2343cc7395e36c911572de1a2574af21c13a574ca8be90e32a604be8dfacea6aae2a62a659d4d61c59c74aee2ce2b45f42bdab2756f30d73)
(k 7 12 0x469912da09d2dab385089b2c4e71570204b93cc2e4439be1be39cc359d7d066ce759d5d0e73a42fa37c5a9d20f23a43a446ae62d41d25dc579cec886f8db0b139c644e95f4b91751570a10b122cae84596a739d24d8ab96f2fa30e33a5750b0ceb0ebb8509872ce2ae61c790dfb0ebba9a10b29aab9675f4e91872de55cdf0644df59c6745dd9114d5cd570690f2079304b11951652e43b953079534e961ce730cad)))
(k 8 18 0xc514615f56cb50b51be1ce31cd5a9a0e1a9a4885896aaf87395f0568b547c16adf9be2fc314ef19b28dc30ce97a374c756d870519ba15e5a8ad95a2fa18e4e97ab78b295b0bb0798df5345fb7e3226795d17737eadace5bd7b03a94d1be5683297a2be6e8be93a0b113a6f81266e9f25a8ad0cf09d3bcbd6445ecd58be8b566cc698b0e70b537c37cdd04e9e65fb0e1ba2d4625876456755c2842babd957234a68e6873b2237c644ae8853a4ad09b27455c634bd83faae7397a19e18a15a74abe322314df037c792ce1810aace94219d2855d0a163463468b22568458c50cf39c534ef0afaf66f91a0ef2b4950629426449d09d0b993a7797aab842c284df0a1644b995a2be6449d09d2f56f30c15d30c8b95a1861735bcbd17755cef09d3cc6f82f417adfacebd86288518f2345e85e93aab9ce5786f89d16f0870f2534604bd9beab86f96f274c337559))))
(br 158
(br 110
(br 162
(k 7 13 0x5dc34abbaca16f3e456b1e1672de6185bd670f963c2642bc7c9e636c7087c99e19e5bcc355c1b13e43e5a555c6a57b0f95bc59d99595171170cf1567c82bc3baf665cb79866fafa0578df45d570933022aebeaee302a988b8b70b3a2e2dcf909936c6055363c30c708db1671323344a8a1099214f959587)
(k 8 13 0xc39c237c2845e8af30c59c5e8a1574142618c7822daf316ab9c231ec28cd11715b17e33c54d6f30c19e50cc369581254226c290a1571572bebb8499621815dcc7b0a0ad0cf6d58154c31617abba22ae9c22da2ba2a6c285792a17e246b797a09555d7d2be709862fa6696a12a2142ae6956d0c10ae8bd3056f5645a98644c23430c9508d3040c36c4f92243e4b10952d42541596a48d574a1334284284c30ca2340c324cc72542fa29c619f212aae99a09330c24ca1850c935f46c4aface2849515b61428454d851263164ab0e2ce50c24cbe8b71ac57c499860fe5097a18b2c6af8da8c5ace5b861d8b1695dc93574b538565))
(br 102
(br 90
(k 6 13 0x2342fa54a2216e222548a10af142445951115742bc508abb2a2ba889022f41775ecaf9872045e9690950bd16440afa222aeaca7082059912a2b64dd950950a12057d169246ae9e62ba5f4e9)
(br 162
(k 7 12 0x1771772ce15ec78c0965165356c799b1595dd6f45c5945bcdb31ec382ee57b3a5955d0f308108138467aae152b78b29b61b633cef0811662aeb296f0f359cf90509b633c254569c2538b78b38cd9675bcaf14258c2842de708e92bc5b4bf079902678579deab986be8ac845c2850b2340ca4488591a7c8a95f4df)
(k 8 15 0x44430e7797a0a99debb95f45c45c888bd22c3bca717d075332889be1422f55d15d0b119433c3cc6b08d23c564234a7070946618be9e65792a2b65751119633a16d2045888d6e4c890a061aee0a758c0a330d815bc30d77159204e12541e6bb9635d45dd5d285950850ad077254574a138423ca19de169574778b49e64585b5672ee4dcc38bbabe1c2bd863d9d2261cf62cc9ab217ac0ad22be1e61de5e8409f2ab8798e10953e45eaf6664d8afa8b8be8518af9772de605572f617730ecead212a362ccafa3b8332beaae1774dd7b07512a2c45643bc812fa4494657823c5f9c208910247846946244ef2f4204bd8b795f1595a4be9c22d25f4951b62b25f4f3284c30af8db2d2ae8b49f20893e57d37d65)))
(br 90
(br 112
(br 194
(k 6 13 0x2f634ac79890c388bade6cc4aa464dccdaa60e72b4c4ad25f461c5a45a4cdb823a4b3ab65f5650bdafa30ebb8ad8b48d98df39d670c39ce1ceb4ac6c7a8a13f39c888d29953362dec4a465a55d)
(br 180
(k 7 12 0x16f2ee6242be624569ce284a9189042c956d459cc35f55718b0d89526b54563c61cd18b71af6cc5f58b0ad63d650e70e75f42bd8f0c3b5a50863cbbb8256c11e285ad312d198b5942ca2cc8d18f285a520428455cadb1215b366c497717d312c5aca2de0bf5f4b388f57cc32f45dc5b9891b55955d)
(k 8 15 0xb311631e624ae857ada4fcb09020ecb1e4795216563cbd1951ad0a936663c284956545eb0257432a6cc62cbbb526248118b63c12ac084ab1e2aec597724c102ad98b1775745e96eb2a6e32a15b1520b2b08a992aca8bd604654ad9632ceb682bc56d116555d48c36ac38cb82558f17b5dc5dcc7adea18c797ab28254c3b1e5156317718f0df30263c61c9510230ed8b5a37254a8a58c5eace19e2f4599b51a53d2409890cf2b42542556f16f2f4c30cf0df362316ca9676cc37c5fb0e3726c5452a5575f434a65d6531a3122ba694575570d4a22b798717ab2b161876941652857b1d555c55cc3952157694bd62d7d16f30e1671525958731a574e71b355c2fcd297ab68c398b04ab4661c68cd8b16be82dd875b461d5d58d5f)))
(k 6 10 0x15d1d20af0afafa3b8933a4c30b305b85cafaaf8af30c142c78b90b955d130bd1362bc5cada30e2bd4539c2ccdf))
(k 7 9 0x22e898b68b3972ae8b695730c55c5955d0852bc61ab273855d430af157060aae182b7aca61861b0aac9de1692cad28ab93a13a5bd850285a513aaf83a8a92fc6145f49d5bcc315918b34a17e285772cac28216c5b12595691850b787530c4e94223495574e1))))
(br 162
(br 110
(br 190
(k 8 15 0x664cd5ecac83347087c95e2262bd8f025db347cf3030a345b347caf17e37cc361c2ca574df15d5dc3e412e7c95e3851702bd5d47c679e61ab176578c09be0771be31dbf2ba67986bdace0e145c04c95eb39f20c595e7c96ec786f98636c59c31e7c9be2cea0859d1f30c6399eb185f91f2da6440f966cc315d08b37ccd16a19ac78b3952678578bf12615e47cc306196a2a42a4cd33c5b4ac9c28b88f82347ca2e2a45a95e23e6882545889916a2751f30c62d8f18b2ce6795d3cc19a8f98f36d570e11561c25b8c88b3b0a5ccae99e2ee79866d6732e644c28c8aee618152c799e15e79a863761e6c88e48e5ace7c8c311f6142d4d15b455c8f8a136d6f)
(br 185
(k 7 11 0x1265799e2262cebb96e7c85b8cf54c6cc534b70b75dc59d8f0871a2087162174b72d4cd2b279864cc3b1e5bc669b6177177574615413a4614535c963c36a2d259446b3a68861d9d5042ca5b8cd9b65dd5d59c674578a98c9aee5bd5d346ac9c2095126ab86da3e2ae2fd771b32b266c2ddbf2bc58c5dcae95955ccf0cdab254c594db5bcc3)
(k 8 15 0xc9ace54c11764d6763c5757708fab215945c564cd8c36fc3428b8ceababbace63d7b06fb1e16d30ac79f230c63d6516754cbbac637e1a22bc22eb392ec782bd672b26846459b23462c66d1f302618714a154c565770ac99b62c376ce9b6376c7acab7870816359c898af2c459ce163d170b38b3b1e379e60c7ace798594c7ace7c8bb8cdace54c59d8f3849315314d15e47cb28de5dcc30a114d14d59c4695e31e31615e61861aa66cd67226b296e17e2da56c47d6714d2c65faca2c6384b7aa617e44c8fb1e6db0e15b64c05b98b47cbb9c20cf3858f0b70ab63caf64d670db02dcd09e6579b30db16e7088f986b38708af63cbb95361c5dc322b68748b55958f58c63c15ec79650af6856705b95e30d910e11865b4db5bd41)))
(br 102
(br 185
(k 8 14 0x33c6882848f92a664ae8d116f30c2dc5bd5308516a574cf0b730c344db1b11775e57d59c2dea982b51f0bf19e508bb95e61812ac79572deca8ab96f574a7063d69326ce9951cd664d1564e115715718b5dcaf07705f902bb8b747c10e4a83b90254d6f0708b796e858284bf30c8b043afa23e2ee5796e5a850847cb7afa2baac92a0c347c2048522ccf3a415e5f82042057d55ccf02fca315215e28c9555d1f0b296e5f45f4af5bc2dc2245c8c52da4085b92a1023e57d05ba3e5496a1022dcbe8be96aae86585e4cf6cc47cb78beaf263d8b0cf17d314c322c5bc2fc5bcb71772b23f90a2ae16216e5f48d62c1fc5baee30d1f344f30538b7b4e316344c3b1e6d854c21d8f29ccf0cf5dc15b63c812b25f455cb79165dc57846aba7982856f0db55c10eb7ab25f455d7730cef)
(br 190
(br 171
(k 8 15 0x811f22a45ec6ecd88bcb56bb9971776cc634152d999b47cb78d9854b2265cc596d0813150b37c0e4254c53a4c30508ad1622345488966463c322c7aee778b3aba3e42045683c98a2ba314953a4cf03bc8b2c46640812bd1716ab395d234234d1059d1f11f12a33caf6cc2bd430cf322bd840ada619e610b0dcada8b82d5995e48108133cae8ce842d9d2041643cc859025dd792b2619c22da1863445395d47c6ccc5847c8110e2da4db366f8588c33bc1526f8ad199204ae99e14e112204549be1be7c8d163cdb)
(k 8 15 0x59c23eaeaf20af3cc6e46ada95956d5bc0e13661b337c6cd1f31a61a2e2dc2842f2d9a3e6d8c5834461a3e594c7b6679acec38b796d35661d771911e61be19623e2bccf1b33851716e5dc47c4b95d2de33cf359c15e1beb2ace61af631e2de22ecb86a58b63c6ad6718f2de3cc6197b5dd650b799e2f6bb833cb12eeb3863d671d25b8b396f3ccaf06f8e11e6bdab2a18b786ec5b5ad61cb39a71626f8b69f22ce216b69c2062a3e3841868f96e74aee23e1c2bb99e16d040952679be3e45b4e163c19163ca136d63))
(k 8 18 0x16f11f18b2f6316604c899711767462adeac98614e2858f0548d6902c795916d1a22a431e62d1f196594509028b8ac9865885948f873d5b2a6382b1b1e4099e15331e5dc2ee689672b4b711f30cae88588b8bf0c32bc65aee2b60d9b3a7151716e2ad670d6942a98c58af35a85b1e30e31ed69772deb29021631cd63d8b11711759cc7af61a231eceaee030de932a344811812559d033ae08c320430c6892ac5b9ab7859d9d5755938416732c5dcaf06f90e1be5590b63c8108b95e6785798608163cb73e431ea986783455931e8b96216f564c33bc2de5785956f2f65b8e09930c356c09545c5dccdaba3456f62c5bd7b5642bc1868faee15e45d5959c5ec8b84b9a20b522e8f8409a210e65862d172bd6f63c1776859d3025943bd8f61cf315319b35ab78a98ef2de56d652ce2f22de59c539872f21521c1205631ad5bcdf2845bcd163c186c38859ad18666c63d655bc30d6747cdb)))
(br 190
(k 8 13 0x778e7177615590bb91f39d67040aba2ac2ba3c99e748739622ce2baab8b6ade79858cb7b0a0df59cb19523165ccb7967574db0f308139cae862d590e758cdb14116a574e908b99b31ea1aea4d85dc378408ae8f2ac8b3aea738548ef2c45648591708d33cdf0a08b559cf905888139c2d4ab06f33c1675049d3e4e91572ba56416f45c5a9025ccaeace7995e15e1426d85799e19e2de55cdb37c19937c6cc5750b2bd5702bdbf59d7b1672f25b5631575cce744c1735756f11f09d5bd630d599709d5b51f0ad33c2da7c8e95bc2745bcb1a3e0ee2a4b537d670650f91024e87c95d0f4274274f90e71de568cbaba3c8568f92d55705786791f39c6face2c613aab96f56439c3cc204e759cb5234c3)
(br 185
(k 7 12 0x50461a9a18611f3cc1e6bc99ea6ace5b423e3bc67a9aba8a68ba94d2bc5356763c2bc33c0de534af39d8f44c16f30cef19d157534f30408cf1935dc7791f574e70618e75a4469a2ac8c78142bcaae69c59d8711363d4d1572de564b391357447ca6986055d4d3bcc32b43e4594c35b4db)
(k 8 15 0xc32ca58c37ca68af08d63c63cb959c2b45b45b5652c633a5b55b2cec795d44c5345747916a7482b5532ca1f2a68d15d45342b2b78174a963ccf09b162a984082b58f44c63cd986f95eb3859cdf5645dcc79a22eeae9ce31e2ba2ee73ab2778688c7ada2cea69f21a253459d6d17715959d5d3cc5b458d4d0204df26cad16f574574a6ace6d8604691592ce7391f059ce753437c750812bab295a11f15939d671655bc39d77234c35a40cf59cb6b260cf2a6c9b1e2ce356c7ab62da11f66c1e6a68e76cd6711316d59cd9aca2ca5b4a6b1e2ea63d5361c079b3a574af59c674ba96d61d770ba9be3a4b397716536c1ceb68b6aeac7ac616536c5d56d5bd41)))))
(br 166
(br 110
(k 8 16 0x68846aba708b98e16042355915f1d20db57cac84c99e5085a4e147cc317d0cd3120cd33c6daba8997708ba26c08898ab8cd3e45eada1422ba33415e89b025b47915d0bf2be7c93a6182ae15757cb3b3ac58b9af65dd5d17aac98a10a0b75dcb19a92822e659cbd9a2316c385394202dda9254a11e4e10c589198f366bd98717b0b757461cb49a255d776741a2bb857468b1630ebb90a1136c495634d48cb98b30eb199a0df3342ae8ba261a92546284a99a61b0218a0d13848515f2e661ccd5b5651670c3815365c7f366c3ace594574b99655ed8b1652e6c09c21d2187384384c35ed771171be187604c30b9aba5f447cc7b0e70ac627e186b387082bc9d30ca318eb685dc8baf637c5ccc31770c331d6356585)
(br 98
(br 137
(k 7 11 0x19e30d7b11759cc79d21b6ab859dbf2c62ee59c2ba5d4692b61fd7b33c17a614adac6c78bc8548bd2ba2b663cd118657aae73839c690fe2fa1ceba8cd98f5a4b18b496219e2c57b59c45cd9a6e2d236c36d8f085ababeaae56cdf)
(k 8 15 0x1171de2fa7982855d15745ce70e73442ba679be02bd73316aeaae16712aae8bea2ebd8c2857aba6f80f267a2e5045746786d9522c4df17a1592f42f4be9b62b6548a08bea2eb385096730e56d5d39d632e42f42f4550df27415f245870b3b0eb483c9670f92755736c17a4895f0af97a5cd695d437c59d755ec47c1e4adaea18757cb39b62ba61444457c815d456cdb37c11a489d2b1832e8f92257cb484e850b2a6046897d12a3162e6ca859cafb16ce8b99672facbaba2babbaae04ab4a5f5572ee2fab38c0abebdab2618619872222d2c79751750f21e659c8d030cf319e548d105499e6f82a4b116730cdb5a432ab49f2b680b137c7cace11159cd15b4344ae8e4b2aabafa1521b67c97560415e688346b4879afa16930d95205570df0589e668af625416955d8b2ea5ccbb8abaf6aeab21b657c57cc330e1523456919512a12a618bdaba7480fe688c336cf958ccd))
(k 8 18 0x2c4b68b76ccbb82055716d5dd1711617336cf908b04fd696cc579a2708bb84096236cef0c7863ce127ebdad254c0e12b236d8b5a465d81085b16be97755c55c8fac62f6ad85f55d0a130c5ec42d6356431e74a2610a2848f9b6b9855d770e95ec18636cf958d912542ce2baac8aeac6da8b49952f22f6c8ada0f316e1e68885890e688bb8b69522226f8e92ac1626f91f1426d8888d11112841be54a3e618bb8ef35a37c4448f9a240826c40adabc8beaba3e45e8ca1b50589a2b68b6aee798bb97a16d30e58cd122e6d8da9f24288b85e9a2322ca98717d23eae92aba85cc650f325457cc38618f32dc3a440ae648c58cdb6e40bd384bbaf21b317abc8ef65c4fcab068b1615d18b344e15e4ad1572be2ae898c5ac6da8778d122635a44cad6745cc63ce10f32ea226ceb164aad2169654ae8918db05a5775e4812b45a436c55d132eeaeb3a18648c384db2541b67097a508af9735b565)))
(br 178
(br 137
(k 7 12 0xb531eb385f4cf31e5b5630c9963132344855642ee678bf0b50d12bd8f56c2b233d632ce56cdf0558d12146f8c30cd99d2155d5bc2f4b4822cdf17e5bc2fd772b2619b316f36c36d8f0265893e45e85a9862fc2fccd48d57)
(br 112
(k 8 14 0x61855d7d3342ba5690a2babb863c6f03b91623e5dc9508b62cb70af92a56c0eeb1b0e4996a15a1a2428b514212615a15ac78c32d4ae9d2157143344cd0cd5740c3254cc9852ba748ab2d57d0cd15a1865085e8639423160951a4a72b48536dbb09515361c8f95b04a95e1dc56c1d56307561c933a45744a9420fe28c2ba30ca99d25a88b8ad9861b6ae9423c82fc8b8d1282358bbaba17e5688b95d1422ba538b198b146284ad0ad344db2145a451854ca761c2d257d4345c2541862c96e5a8a18a192a23ead9a22c662d5d335ad0db0af62c55c1c161d170afb0ea985ba822aeaeb1617d2d455d876047115f31655c45d8121c5b42bd57316c785cd8f2babbace0ad19912a66a2e17b2544dc285692155d19d1732541424a88d2f6ae84a83a942618f207f146468bd90a4dc2156934559)
(k 8 13 0x79a2e1e6428b19570ac8cb97b574b69462b263ade57c6f8bd87496d60456cab96918e3484a8628955bcbd8ae9beac8f22b60df59c49ada5a98618633c22ea1afa32e56d2314317b146748b52ba5b8619b615745c568569a215aad973079a8616ead9862b63455d5dc314224629f23165a87ca8631616aa19a22f60ab2d54307757dad5b456c6195d18705a9f26f83a9b910a2d4d15b56711f17d137634284bbad21e630d7b574382b782556f634b18b98aeafa5a57b0b12ba19e4aaae8b88b8b11566f85a48911a254d1564cd)))
(k 7 11 0x8985dcaf186ac86786795f30c469c222635a28450455d892eeb38c59772c6be8ab9d2708a99772fa6696a1a917b564af2ee30c2ee61ac616730d6d09d3125645647484aace468bdafa3362b259d772a62a4bd1532265645793f1591962ee6adbb0c3312b1ace3a8b39112fa5a9c2c28be879ab236c15e67a2605791a069334a155c2545089928c2342faac96d132235572745a9862f4c5)))))))
(br 155
(br 122
(br 178
(k 8 14 0x2b22f657cdd0ef055b16af99a2d456430c2048d156668e10f92b4374a50f90f91026696a146688fa0da2b415a5c88d31ac286394a3444f4b5027c8d65c36cef3346cc55cc315361c5ecab62c15e2accd0cd2b59d23c33c2acc706655f1e4c306d2f6186708abb32898ccaea1531fe618cf28c18e70ab218e1851b4b915a6d82be618db26c30c30d5f2341752f6409867799a508284db056aa61bd2854d16a8984095330627c33a664a136ccd2ea06199ace9a5564c5)
(k 8 13 0x32218660c61c22d1354c3066186195633ca999a2a660cdb5a46cd590c198136c36d3f57c564a9876ac619a564a982accd57d9d1592a6c58c195f16a2a67398a29a19154ccd15f0cd3bdad1590529866b55f0ef54d9d285750a919a19e31c2accd0bd95f334c323c5d411211a549862a657cab3345283025649d30c639c2ce81364c87c8e1274c316f2a45d82a4c315322cb90a92a6156af99ac585d55f2a65a82d4c4aea2f636660d5b5a4b79570e158c1b5591812eaa9861836cc316f665a32ea54cb1abe50a7a1530c32745a8ad15b15966cc1861ca154cc55d585))
(k 8 15 0x628ff0314c1a226185a8c28ab94a6297b44c56c4d861abe7faca19955cae9635f4284cc98506d69439c2ae54cb194261aba57d590e11520c357cbd8ef5d436668cff2ea1fec198108d0a533c7095744d651530db60c2bc56ca31572cd591813062ae5a5592ea61811673aae2ca55c548ababa508d58d59cebd833d7b30657839d7b5d5133143fc44ca51136042be31565334186afab26ea9a1c21c2c097b17b2c6af8abafa28430657c9b0f9384778be83fd991b48d0bfab236d5d0afaf617d5ec2c4e08fa3695d285650ef0b2ac6af8a95d422233d630c329460c2955f334444a90c09a535a2a4ca8b2b1288888b0a15f58d7d38438430d5f1527f96a1130ff57d6516a0ab986af94a1fe2c616330ca52b23fca126c284a93753d0459861861865a9fe0cc98a5f55955c17d314314b3031aea4d84d85a95217d664ae98a619ceb18ac94d0cd2b230d75444ed))
(br 160
(br 122
(br 109
(k 8 12 0xda4d84883693a0da3fada0b4adac3a865c80dab69362eca195a0c29362b4790b68da4089916d1750bb23eb6ace4e8b29631834fc47ca6ace1bc9131428caf8baa860af95aba96513a2eab6ade13a1531fc7781b47926cb90ad31d872ac28a102488a31326285993a30c638164c507928c28cc30518da6394a06d26c6395a4b86283122a8fe3bc1fc678b198e30e6193f38430e5d58527e352b198a36866cc3058d750b24d9723149d06d0aa14d6157517529a3c89d2b4a1)
(k 8 13 0x408e11da28607f2d4b333c54cab16d1c22ea628234812d4cb1ad0ed08d20452ada6142da40aca2f2286315752ca614102d98449feb68da0deb49861433fc1c4c30509862ad9f0e12ea306b6ac6638618678af986a18b7aa60e71baa195308128a3b419b5d4ed2d4c319f08130cab59c8704d96d0c530e385670ff5bcc32862ce20c5b44198712e7f861c4b8c89bab6a76b18c386eac6594294204ad9da618314ed5358316718f5a41c2b3a8aa983fd630a18c530c970ed54c3fc6794228655aea518bf9752c60e72c62c66793b061acead96a2b663c1864689d59cb18b394a6eada1422ca5d42d2b195b5b41024d93a2eaa69ce0f25284e856cb520452986628d595319956c56c678639feb1861b0e29a5b4a538513))
(br 118
(k 8 12 0x36d6d0ad96718a0f25a82d5835d56d30c30d450146528c503e55f5d4b530d6d17916612e628b38b318a5aac631e1fe36d632a6a29962ea0a18b359c5f96a28616aba97216a5d4c55b41220c359c5fada5a8186548b32d43f85a9365c82fe5caba5b43aa2e5672442445c9d5332ba98ab18598c3ab617d36663cc508708763c63cdb5b56319754d4539c38458c2fcae9632d428c60cc385997e5ab4a16ac6ada0c3aceb68cc8b6b4ac18d2af22c65757d3142fab18b38384d2afeb18b18c561d7918f0bb69c59c6d8bf61d6d5153b)
(br 110
(k 7 13 0x16516331a31c18328c27513264588a96156d0aa073afaae8c32da62844ca929415f59c749fe18760c528b1a2630d652d42c6c7861b6630e5bcd99635f4528528518b496730e89b2e54830e7f8bf9ce33c61d5b44c33e18ad49a73665f567316b18b78ff0f9294c35b545)
(k 8 14 0x7385f9672be39d9f17d366b485489715f30cc78d4aca1691672fa3f97231e36c9139d630a99676acae987183186cf85097d58ce11690d497d5fc1b6bf9ce0d2c7ac60a1574cf82443fb562dab49ce31e32d630c79cebaace0db14219e57b3e31e5956356d131c11b317d276738c38db19739c67a2619e5185d4c38528db5b461d7d47c39cbb17d0e761d9730d67061cdb0d0b0e5fce70bf30e116534e763d131b309717e39cdb0739b6c3986ad86196d2fab78574b38cea76c38ceaea63d5304b8bf29a0b12bd7d1a92858f05f9b62fac38bab1eb282cebcafa34abf8c7ada9d86d859ccfb66b68b697563c36d5d1871a55fcb396d5f4e758d45))))
(br 115
(br 122
(br 200
(k 8 15 0x2ce659132a60b197630cdd18d30a5c8b5058d67186372634b32d459cd18c2b1a5c85c95947c27432c6193247cdd5b416d2cd133448d0790ba9022262765984398615723c534a115b47cdb1b4b908105d47056d36cc28da5c8bb1964e81acb32d419e508ab8ac942618b53749b0a10b505a9865088f4f42eca985d9661835b4a98870871daa6986b3803a98660cb1ada0a11d54d2e46d16316d2c6514752742da5c9da29a1675a56d28a569b62ce2ce6189d8b497554c635672c656cb9065ace2ccd144ca90cf9870a144c30d7b56caf8afaa62daab8d99570a10792e45698613a6343445ca8a18f5158744c14530d871875e55359c0f256857972344374a156535)
(br 175
(k 8 16 0x2cc5d8ff09aaf22d26356d4ec1dac687f8ed2d4bd9861ba5349ab3e17616a5a4c327e0ed30d7507c9673b49ab3e35630c68c2259f31abab0643830ca90dd2ec1e4b30bb03cad2619420a130c5993a2ce2ce598b4942634b919f1662a4658768769526196a9e8bd9431991a2c186053f2f65d4b313d58d5903289e96d1b4b91a52ea6285e4c69750755342b2ab823c7567c1b58d2ceb69720b1b3e368ed33a1791b54d34a59459d75314790c31663145e46343b45c8f2b6b4a4f4ba93a16353461c9f96335a13ac68d6aea4f4b928455c2e4488b296d55c245751e41e41da1a4791565db1a56862809b5b5ad0ab0fea698d2e4634534c52a46d0c4a7a31458d6d1ad6349d19f2c6634d109b3466b4a69652ea634ad5a4db)
(br 195
(k 8 16 0x5b44d4a197614d081595570abada372a68a9b0a3683756d5a460cb296a6186181575b5a51424d8a695b2a659c59ca14d458d430a116d2b658c7918d59ca92e42ccd11790795941e54d16319f1a326aab8f2b698a28614d2c65cada2862a4ad16530a32ab694d3156936c29a619531532da185284c52866daea156274548625691425c8b3015236a22708a19ba1832a6a19672e4c30b29420a960d670d62ecb54f42b49a96703c8990a116a4095a14526a5989a95b26c8d16304693622d5b0c79a336d575b4c508b1672a655cb315e688595b316508155cbc8b29752d4b4aa611e22cabace08b54c2a645ace5ed450b51452f69a8dd1d326a1353759d0a11522d57926d5b30d13)
(k 8 12 0x29a306166c7ada0c359c59d5313f60c870d597559c22d532c62cead8d09b32daab8579ab2a658cad8624c515a312689162c667d6763d1309d0369861864e9ba18931e379520da1fe63ca90c359cb918f18f624b54f413a5c8558bb166163384c31723684e84e9c21721e4ad09d172468618ad2858516529a06d2345689d614c509d163234cf9a2ac8598286c493a1631fc27467cab8da4dada5c847c4fd4326cad0c315a0b1ada5c8c4a9a2b47506916d1d49d2a466cc19650ad4fc5b56319516d1749d0a15d459d4d314db))))
(br 118
(br 190
(k 7 12 0x14314315759d6d30c30eb395d4ecb52b21725ec2a4d4830d436042cc59c439861665fada5a850cb52f6caac62ae5743aa665570ccaae574bda76618548c19360de952534790da618a1aea0b92fed29891675ed5d58c2ae30cbdabaac98a06db66ab85b42a57b0a96cd671672da3144f4a91b365d5730c5fcbc836d7913d33d6d0c31d25b49eaf6b18322c7ac65ec2ae6dada5d45ed5916316330d6750d45)
(br 200
(k 7 11 0x5eca905f9861522daa18754c32b6b19535d4152b68b19721527fa7a5a82ce56856ada2a450c6cd670912b55715f0d9aceb69532d4c31872ae16d61d5b061b0ea9854d7f2f6b0a7619f2e4664ad5653513b046b66b384d96d0912b45aac61762cca902fd874d5530598bb58c2ae59cb1972c3a8606d13a13658c6511a5c84085c8329229a95a2ce54cb508716d234a930d45)
(k 8 14 0x14d2da6d8d2aea0f259d5904d9665a858d992fe1571595ecb34d45e4cc96d57450c564b36353b0cb0ba982598ba9767f8ac94d18d0b9122bc89daf61b6c08665570599822757b565350bfabab182b2bfaae1ab55cb198a2aec6ada0e69720ad4d4910569222a4c51b9634795d458c5d4b91636a46ac9e8b393d5d456cc197eb6858d750ba90e59d6d604b530c6542fc6db4a16626c55cb1a86302a9a8a0ada6a2d5790629b62cc5f9835b42d45b53516d5149b153306aea760b328a609fe054d814f4b529a16d2d55d02fd6d2d5c51612ba18a60d6d29ad28ae93d65459ca695f0469a516abca762aec082446cd671e45a8ab97eb6a6a0792ce0f2489fe2da59cb55d41d2bc95d2c65b42d4468dd59c59c58cbdab654cbf2ea4f54530d87)))
(br 110
(br 137
(k 8 12 0x2fe169186adaf654c142a2850b22b182f6a296d644b2aae08d19630d450d99ab15ebd861b3e9a86196a0a919b5ec2a58f5145aad2b384e8c7a8a16228565159574c50cc8ccaf618a1cb5b5996ac575971a2ab86ad6516a06191633d355143049a945332bd86083587f22c0d64598662ace30633d635f44ec3142a6a28c506d11ab291608b2caa28bdab654d3530c5f828a55ca98358e91425155b22cc3037aba2fa5746d15b2a69a98a099314a926d87)
(k 8 14 0x5da862ae2aea99873069d81d2be8bf021c552eccfb1ea281764ea8aacac61874d42d4ab17b1872b255a8a045a8aacac6062ab25d8b560caf0d118315f284574c1ace658bd85657b345433fc5942ce2dab295d1b57d03689d3155916715728657cb11572f6aca6a17e09d1623057b56433658a6aa2813636aca0792ae2ae5f93a16d1b421d572c450a6a17d30213a26d6d4d4b509d04e9361d29a9420bfa6a4e8b198726cb1132a29f22ba14204eaceb69629a85fd5d56406f2b2ae98a2ce56cac8748a109d2c4366b3ada322acaae9a8922b22b29a8b115b0bf0beace589590b1645351350b3b6658d7d5b41575ec6b26c9d0beab2264c5514136b28bd85b5852c45f4ac936a287fabe2ca037a8ab38a2ab2142aeafa444c5057c9d96561d5b059cb15b4c883156d0cf2dab3afa162c0aae54c2feab9652b654c23461c6c5852ca66cb159c2c59151455d594d46d22cc3))
(br 98
(br 154
(k 8 14 0x458de97530c534304baa8abd816d30d9f535ab18113b5ed4359c59d8f145276bf8302d99992c2588459453a450cbf9b619730c30c30ccf6f450cbb0c36ad6709d9d22fc2bccbace2ce4edab2cd57061ace2b60588f208f1e44d9b62fcc355c30d435b4166b38b685084eb7e08d2c597176b382756750c70d5b30c186b3aa6a2826d5b0b6ab6ab9432ce2ae50cb31c92cea9a762ce2ca0fe166cbacea282ca3c8b526c4684d82359b1b6ae9422bc26c6fc244a142c8b0a11ab66cc356c5fc2743cb3a2ba2ea116aea8a50aa689b0e0b33845340da0f2ba89d1ab5f59f0baab65a830e6659f116588bf55d6d1811975d4bdab2618be8d597967c5b4ae9bb2ce67d871575fc2d4ce8cfafac097b4ed5f)
(br 162
(k 8 15 0xdc8a11655b454c614734d2aba899756842b4a996529a574654b294d2dadc8ae96329ad29b617b2ae8996728654c2ceb6ac6c786cc332bd8e999761c11f61d8518711acc8a92f6d99860fe65c304cf0b161d1359c2fe5b4cb9861b656474b66022ccf32ecc8a930c609620579626895d33289aae19b3325ed5717b63c59c6db0ea1819e368b391a344aeb5218622e4d8db0c32c4b38748b1372c38d48d9b62c7b0a3ca47c2ce565851b6d9afe33e21647c67cb399ecc868b52b68bf855d0b34e5fcb10ccaae396c397f26d7958d7d1872fe33a33e0b35f5976cc5ec2a5b368415e619750b30b12ea61af6186c3b3663d670cdafe63c684c7b0e342564d997b30e61ab630ea185d4a12cea98c78b3ada654a6867d790e49b142cca842d9f63c6c5a56157d58d69)
(k 7 11 0x59975564cf8ba8b69b6618ba83c95d6a5630618ab9b6b68c78c2b52372b3ac6c38574ad96730ab19130614db61cc31a52baac9420b397f6acbda2633e5ed8517b1c91876c43fb0ab182751315e6883f860d632ce55cc32a57d0db13a30644c59cdb0b3a26688da2b233eb3aba2ceb18ab8b3b1e186186b3ada0c361d632a569)))
(br 154
(br 90
(k 7 12 0x7f83a5430ab96661d674ec2cea195b2aea28a2aba1c20ab61d3b54c2eaa18a18bb59d6d04eada2da568bd9791672f2c695d1823862c45fada0f95b57557c5fc55d5f0cb982b39750aeace2da2c474aaed58b395f30abdafa2b62ec1f4708bc94323e4d9621623588f95b2fc0eaa29d2c39862fa2cebd8b3b0e30eb686ad67574186c3aa656d13)
(k 8 15 0x2f26056715b5d4a1867d671675d41a2a295b5ed4d2ae1a2b683457b332ac8304ba9135145156d2ca276ae86cccd8515b35fc2ced9b2e6182c4b39861862ec6da76d58cc870b5659aae2ae0baa8a61861b66b38b3a860c12eaa293b44d7b5f45d5530cf98255c2facf9c206d2da244c33fc322ab86d8b398655cc8b1a06d5e59f2f69d8cc85c8c36acba8c160433e5d4c32f62cd5957c2a62bcc10ab91f4ecb30419b65c8bf09b057ace57cb6a865d855d6d0b3ada3a4910bdaba2daaf86449156ca9874aae9d8be89d9225c8a995d2b655cb69c22ea5b5950bb28654ca6b0211a2fa6cc6455728656c56d5311a1f94d514c30cb87f59c59d5d0db1362fc5144597b30d5b0304a15d41b56518159d5344d87))
(k 6 10 0xa28da13217d304a291a57c4d9660b33048993e2a45f460cb31632a42c6be99e2ac23430a468d58b398561c61d632be36afa1875f4a930ce1))))))
(br 110
(br 175
(k 8 15 0x732f62ba9f9ab3fc7a9532760a50cd32c7315950c19a13acc98750cf513530e9d89d8cd54cab0f515d59462ac62da1da2c667a8613e09f1992ad3d50c3b46accf59c33d633d4bb0ae98a3225646acab8ab99f2745ec6098709b6ac6d4ed350a526ab28162ac8c10604ad1e43a4c106d2f658a769a82b23c96355ca50e92ce1d2ab96a2ce16a7f8cd0cd0f2528294cd2ceb683fce914ab1aca3b8589670b131459cb532c06d3fc66aca2b2ae86a56304db027f96a0c71f2b294d294182ab8acaf667c099304645995658119119d5f4c0a7613b6a459d8161d3528414a16328659dad11ab493a2d44f409b2853d3fc2d4ed0a10c759ca519f2f6275351e41672d4ed26a4384d57b0a10b394a6386393acc9635643fccd3d4c3)
(br 195
(br 97
(k 8 14 0x164a311f332a287a8a29fe276be8da332ab95d0ab963276b28f51572762ed45306306adaf60668fa7a8ad94d28a5742f6ad86694ab294222eab8a28b69da5f456ca54ec9b0abaca14aa98b6a9a0a5614bea8a0be8d2378ed574c50529835b4a2819aa2b324ec514f95f5430a183564b89b55cb117eb684595b44c19b59cb29623221652c56754c47cbf0b3aae74a8a32e6ac2267a8458a144444d6556c336a2ade7f8b394d0302b2916898ab8b78ee6454554ca316d1c10e927c638b68c713e51ab650c3d55360c59cab9530e905d8f228c11cbf8a31ad6727c2a63c8c193e0571e4a359428c4d859c7915d3a49f1dc1a15145dace2f6ae8a296509b28d5b0dfa86ab85955b54c8b4ed35)
(k 7 12 0x574594f90a32c426458857858a76458669467f8b293b0ff4d47a8a905493556cae8669fe518dfa86558ad8ff05b49a9fe276668ad9ea558594aea7651b062d2a193e28a55c15e319132ec63c669568b827ca50f5136334ab11744d53))
(br 190
(k 8 14 0x2ac0cd85659f2ad452bc2bc5bc6657b2accd50c1995ecd5ace1452de57b368999e2ba56435656415ecd8ccaf6a2a262ad670182cf956b385597b2bc2bd6f0b79566ad6550cff0d5a9a5642de55a86c18624cb0a3069083514cf1dac78668a29fed98668bd9fed382fcbb31217eb2a2e1fec1ac62b215eb285b5591975756f15d2ca3321995957b51422e23ecda8a146d595d4d4356b288b8a2b3657a8611617e25d17315670769163e451437ebd8bf14566d9945c5ec5159b574366322a28e945d3555c594286ac96f1d214347c3354525c314bf45d63029ab6b56b396f2c62ca6155917b5758330c067a6ade8595436ad67062d5d59c0c36a476aba2bab2b56bd82f64d44d59b17e61b562ba768518c333d570a2b0a312ae8d10629865f8a958d3b)
(k 8 12 0x9b156c7830a898b3963514515592c5170515132a42ac46833454ac6a28899633158f16306d314688a9abaac85496a678565850b126cb68c50a118a2d4cf4441f2a289d89d96551427cf50f55b43d45155d0a16149b16d08d51455d6550d591852ba13a30ab295d23511111185046916ae8c28a6b3654c7918558d59314c30b2ab6574694ad8618ab53467428caf113304b1a8a18b56462ccd2ceaeaf60d1234568ad96f51463c60c1b4c33d5670c308d162b3b0a0fe5aada2b65bcbd8ad8b3a9a7a96316a54828cf51832deb28cd9812caa28a282bd97594c350cff))))
(br 175
(br 90
(br 122
(k 8 11 0xab30e30e31c30d8d59c30d631873661fe30c3fc664cf1864099a58dad1870ab334b1b061990876acc330e4fc30c438678871865da8627e294b30cf04696627ced0a90ed22410c6390261863cc38d498f1e5432ac1026182cc6191a33ced58ccd5b450ca98204ab33426c9f14a0cd3e426c9f3b410218a2a4cd6cc5281b4a911211e334793b4c31b307c9da618d9859ced1bcc18618f968d5b1432aca990eba83b48918e27c6185983c98652867cab0ed1fe58cc704d9fe3b4c30d999e30e2acc30c3294769663687f830c63ace356598cc99ab6876aea2c86185b48d3fc08930d6d3b430ca52a53d)
(k 8 14 0x2ce33511186166b6826d5318659c1861865996333450c61cc359d6d4ec574628b6af22fc5756732c0b34ed110cd1914ed6d6340cd3525b4c31dc888b1996be8314c32a6445750beaae1a930c5283857d31c16660861b0e3baca0ae98eb2a2218e2a4cb02a4c3afa708b1858ccd2cd1162c15d2cd110c70b18ee2846d0ab575650a10cd152599967f82cab196618716330eccaca3b8548598cb1671670c16656530c776ac2a42cca19631dd8f0cd1c232c182529861871826196631276aaeb6a7a3522caa18568a160418730c61cb117ec08ab38415b30dab14355c30ccb5b40cf2cd431432ec6355317e2c41f462831a3cb562ecbd8cb19161d670b1182508bf30c2cc2cd7d0b3574e94ed35))
(k 7 10 0x564b193b186186ba8559590cb166276a994a14ab18284ab94a618be9110ea30258c9e94ab299a1632b26182846d16630c55d5d3841522b2ae98654ced0c308d1865f55d4ecc51570ed1835b4e105694255d5919115b30c56c55850986c38b34ed35))
(k 8 14 0xc195e70a2e0c794270a1615736c61c152b19671a4a99860db31e59c6d0af3442a6508af574e10b7b3615e594ad88fac60baadab1b1e8586d8519c22ce1b6c397f30c16d30cb290b5f4c7ac69d830c58ce128553514c51652da2a6a289d82bd45152152574409421a22042bd5d3142a44096a858216b18b3514a9a2e0ca559c20ab216be8b285793b514813e45f4ac858c3aab219615b5fcc3a764096f03290217d58cb7a165b51f5142f632aca16f2ba8596a15e47ca68ae9832a658d590a92babe98a2da3151130ccd)))))))))
(br 120
(br 159
(br 158
(br 118
(k 7 11 0xe705d8b6992758cd196468302c19d65b451c7f96658c1d6cda8a54833463b3639d43055cd52ec5b41cd83048b0a574b6ac66586599a10e33439d632cc2ea234cb0c199616a649ce7f860c6c56304293e10a284549ce59b0a0c939cb6aea2e2574ba859ada24cb53ad5f)
(br 90
(k 8 14 0x648ab32c32cbd064a5e1d61966aa8e149514ab1631572ce31eb1966738578eb03fad64d9e6bd82bcc91711692c6c78798638c59852ccd530eb5a8a065b1e739ea1455ac15ab5aae574b18c933419b0af61d8357460c64ccb0c724d5b0cb2d239d633fd0b13113155c55cb30d5262b58b596362c60c68cdfb1eb4815763cb339c39cbab061493556b0ad2ea39cff61d6d0b49aa62c7f8c78739feba8f5024d693d439c49a62362126ba9d6c18988bab06b686f8d189b39c39cff13132c37cf50c93ac42ccd58c2f4738b38f50ababa759920eb324cd09b09b6cc66963354b357c58cab8b18b6b0e37d8f0c917a66cc78f55ac2d27a8354e75b41d6b89912da39db50cd182182b6b4a1be187166649ce3557557d43)
(br 111
(k 7 14 0xa12862ac1de39ca39832d6575692f62ae5ec55cce8b35a59114913e30e578578578ad63d0b0c8ac650c599ce1a6a3a8a2d218b5645158539c50c39d6305593659b1e28eab873aba989aa09931c284284cb27c589fe0cb05891a3666986a936598a939c09b2ccd527c16215f2c4a932c57cbb3fcf5)
(br 174
(k 7 13 0xff27c3248d0abaea858699e628a558ba89518e2ea254639d62ea2cccd060ceb13158c7532c32cd32f415615e758af9967f86996d3ccdd0c1a1632e3368599a15e60c42d8b5a46755f057d572d266ada18e56442cc18c1992b4832c49849b0ed185e8e762c31cb3306af8c39570cb2aeaf868c79b3ab4ad698863ac630a065b0a85b3609b39d8b0aba1639d87514d5)
(br 181
(k 8 16 0x1750ff31c0a708f31c264bd3d456a162c4d308597a6582e2458a19fe5888588d162798234699e6558638bb3242f65d8b319622cbd0a19761926994e6683cccd022caf3cd4516d0ab31c57cb39967f86982865ea1624cc73d4dd0d310b31c33a6d4b8ad2169077ad2c2a1650c654c2af657ab216933a5e99515718e6757515f085ad21225a463abece98f615310baa6229257cc899ab685e84981cd9f0a158c98a165b461d4331c5c40de6389517a859432bc2bc6396615e32c458a73bc0ae27cc716757cbb13118e2bc4988709529c12a53a8e699ea29230e26251cd31933bd850f531e5a57109b1e611629c9894734c1a61a6569160ad2bc4d98e26259a1650d9b514d5)
(k 7 16 0xdd1431262ec17b26cbd17624c2f50b34c34c649667a8afa6209315b63cd55142de13166d7b5643346a834ce75ed572da0ff3523359158c534c792f1690c90b3262514d555ce71fe19204997a09b24d6930a6a83257534d310f50f539d8b0f56a439d6d1fe2862cc6999a3ad5f61ca7))))))
(br 162
(br 118
(k 8 16 0x25e2d61662fcf325e15618e798eb1670eb564b366c19697855db533419abc98159cbaae6bd807f21cad32c32cd118e1965d83cc1aa4696666b0e13e35a46ae62e63357505494a3ac6697eb682ad671e62764bd630b1afeba8bf97e19a31c758bb156c381fec29933164eccbace2feba8b3b0e564669661d61fe3accb3261d61b3654bf843b0aac84b99a1d64ecbf2cc126294bf0bf5ec2b4cb13e1573acc70872acf366c3cc1d6bf9955d42ea43b5a0bab66738f30ff31c5d843996b3846832c8d1816b48519b5d465c6393e1955e54d33418532d672c618e5da5eb998a3364bc4bcbb17317660473ace18e0d121cb35641d62e67f966336638bb33543)
(br 106
(br 105
(k 7 14 0x658f515d3356b04a91a21cca829ccd644b4ab218e1bc32a5688d2baac95e2b230e06f2bc2bc876742bc43ae60de65ad65585784a8af0b594e66a162162bc6f10ec78438438ae8c72bd0b09563c93043ad63345049b0ae8de578498b58932bcac932798132379665042c4a706f8a6af2ac86f1264583888d25456457aba73816d3d4872cc4a8b58ca97929cae99a12a5042556b2ba06f21cb32bd47)
(br 119
(k 6 10 0x638bf2d617161d431873462fc8306394929424c52a76126564a396b07d2c4af16d0af535432ac24c9b045a8e2fe28eb98ae9734ec5cd6b24c5e4ae96b64ccb)
(br 161
(k 6 10 0x19b30e30eb598e25e39c39d5931e5acab0684c79cec385c42bd8f2b273af22d2b596617930e6384396b2cc5e461cc796a08d5244aad6579e625e39cac96b2ec39c22cc78e71565882b4ab5acdf)
(k 8 13 0x17b12a5d8df0cd2da798b58bc8f228eb695916b14e2da51cb59166699635a19a5ad67167254684b598719a6b461c66b22b6825ccd564b315933617939c668c8a76b182b4e72d65985a96b11679864c644b32c42c4459e61b322cbf19a0b337cd38c38df2bad6a7630e5d56b5b49b0a38bb1cc64cb689b36625e6392616b09b24d852e22e6ae9961ce25e564c796b32d6305799627c558b38ba86cc9359da104994d22d8f0ad2baac8254234852bd4739c6b42b59d1675b4aea765985aca396f16b5ccc396d22c15a534af2da11a534568952454116d1165655d073344f33141792d661c61d5d2bcf30e719609d98f37c8b196c8ac63260952bcf31762fc659262d617966c574575692bcf3322049b36ac96b64c5ac654bcb22b18458933660ae926b8b26c398e0cdaf261c3358f25c2da59ca6b0e31e59d79191564ad0c730e4c56b16719b5655d2cd0b))))
(br 121
(k 8 15 0x9f2bc574588a691a7582eaa0849b0eb68b686ccbcace564b69160812bcb52b459ca0a9a0bf97ea3843ace5655d39c0eb22c930b3a9a5784088b2b429a578a0936558a684d9165882bd67234d3049a9a0b324cad049a5e5285295614a4f85991a6885cc50d492e2216b58a6b0e4582149f14a234b516d216ae86384f9662ac13e2ce33ac8966bd8ab23429a295bf0cb10a46ada14a2ac4b8cd98ea19a216b2c432c871a21a2469a66684bc234234cd05b4c122cb116d27d6b04aa865a859c8d16a62862aba2daa095e1522ce1fd7b0d294a8587493614a2d4c50c50a52a4af2fc4bc2c45fcc9a82b683e8cd42c4bc25eca9a22ceb58ca962bd99608d14d2c4a09361622ac6899a11a0b125499095504af34cdd)
(br 133
(k 8 14 0xac9411410b1a82588a92d6658c7030e5a4234af50cb137c5586554116761cae82e9951262b22b2ae91ac98c396750c326ba96914d654aeac673859c655b331e564e708d2bc204a696d2c4d3314534a516717515a35a655672ba3a4c518e16250cdf2d41a65e434d6b2c45c45395614e2044a94a2d43fd5d33413662858d670812c4cb09327c326659563342865596316727cc709313e5d810e5d8629626f8c096d19158ca198e5280df644a558cbf0ab34cdd)
(br 115
(k 8 16 0x548b35342ce59ada2e629abd858ada1932c6bd8644b1af2b68c9a825699615912a3b9691470ad5648d34c16926c579a61b35a4c38e08a9162ce84098708167458af6ca84085cd5b1b359cb1a822c666cb497b2866f8b3b0ed68a085a49b204654a917434c3a9a225e59cac86087919d16329c2d2ac9be408d12b48d0ad33a102ba8c382c42b5670b1b42bab5aa097917459c8d5b469ccd8acb261d2699732c6ae8ae863cb11d2565bf0468b129c6f9422fe0b35a434d595ec24c2c5475ccb19162f60599165748d15657849afeb3a9a628d685da861ad11a174c52cc63c59d411790c3b5a629620ba5fada574b5)
(k 7 13 0x344bb0336ac93e15a5b42b53b2c4df0b13ac1664f9a20c711a688bb2acc50439a23142cc1664698a589961be2ba688cb2d40c64f827d733ac6584f84f98a1915cc5291a11ac383ac9f66cb30a11de32a5ccc394e176b58b52c42e6bd8bb0c7314468cb2accd16318a50c18a74ae608d50c2f69785a52f50c5cc9f1972daa098e5585a54326c2d6b382da58ace284a916312f2ceb998a1625cd7b32cdd))))))
(br 166
(br 122
(k 8 13 0x478b5b161625ad8518509318521c739a630e08b2cd9162d671d50a716b2c432d6716b34d9f5e42c49798558c34c59d2f2d62ce588568b1755950c79ce0e75fccaab20852c4cab062f26541a6caab2ea8588c93342c463ce761c57cb99634bd810bd85ecb31a6b38b3b3ec88b38b3868af6c886456b1c31916cd671911ad3aabc8eb60d875b4322b686499ac08a08b119a0859a2c8a5eb1b7a2f610a688bd0c508b2cc5d8628da1a65481b4c506295e11a598a959cd10d10d3166b38a9324192a08cb1a22d6ac97a43831e24ce72a42a4c910b28e2b2738a09965acbd2c43fc0fa648da30e18e2c653ad62164597a11a42cd1335691430e71a61a66a9421a63925ec3f98739c51d6b0cb4bc32cff058cd531c598e71a68591619630a17631cbd35432cd10439aa3246e4bd34c28e739beb385e83fd870a74bd790ff13e2d285ad609f42cd133575)
(br 127
(k 8 12 0x658648cb5d45245e8b69963445485496d0cb18eacb0a152ca90a1de2cc5584f877a5eba8baa161a229c8d33431c2ac214b317309f524c70c72bc29cbd0578fe42c469a26694a15e0eb21ccb15931c2f62da438438d12bc4bcc708d334856542f46386899a529ba1d21ce0b9b2ab48ed4bc6f94208d32a1beb4942ac863d6916960c1e6bd879b0e0cb655734bc574e96fc282578bd9e65cc32ab98b48c71a2579561265d83b5731735a4cb08539c18e498b6863926658bb15d1856c43cd692cdab59c29c4f8ae8a72ac27c509da1662bcd1334c5)
(br 117
(k 8 18 0xc284d897b7e16207f30651ca914e14e588ea24cac8379472b22c468c932c6126b99167386f8a72ba24ca105cd955046886fd8157434559043959574a13ccc50629e652839c14e73aea05396273b060b1aba738d1564c5069973315470c54bc5297a04f8c52cc52828e588a55ecc397322cae9e62f4cd15f32a4bc57c3452f2942943f845952284bf05496650c50aea0b357c2954333451c654e71e62e63cc29ce71425f92f17b0f31264bc73afe336caab225e294cd314ed)
(k 8 13 0x27c66c2f2cd8772fe2f6caaea17a3459117b0bd11ab58a4b2a32a68b4a33aae842cd117a37eb595d5a4d50c29a52346fd9504597b66d7f16b17f09f62d5d15d37c63cd15a42d2ceace628524ab06a8f35e4a48bd22c32c1ccc705598e598d316b05798a65d9b30679aba0d550c31cb30ab21669857c5798e34cc90b32f4a706595742c2bca517a6886559d1737045248b0af9161aac89875e451c368a3a92196858a50af324a70d51751f431c658a529cbd0ab15709f214214cb3cc5d4bd3456d1431433cc2cc6398a2da2ba6299676818eb5a16344ae8ed58ccd))))
(br 174
(br 118
(k 8 13 0x5cc4690e5a832c5aa764882ec6385d92a7f95218e32a5f8caaea2765d56d3ac0b3254ff12212a2fcb518308d564eb0254914c4d50659febaabe16d5d432caf8b5234cd0438bb1e6568569661966a85d8911562c62beac99631c21cf34c42ae59866c7b0ab9663048d32c1572be6590e4f84f98e66879843aea10e5981ed7529c3cc9314717e3cca11471630bf3cca3b1257c950a937e08f2fd3b0e70cb2be438bf285831952fe33a29c8d56466c4699a7586582cd5f1dc31c79ace10e254255ab32a12a46b0632a234758c75641ec32c8d13e31ccd3fcc5)
(br 106
(k 8 16 0x2162d6b4851ccb10b64c42c4f9e6cd8cdb0609b3cc34c22cf30bd31d6b16b57c5a5470b595764ccb8bc91a0d35e55f04dabe2358309bb3a5b5951375fc60d6956415669b16669630b4b7a09b5a56d1670bf2ce5b569654176ab8c1ad22bd5905f9365a8b197315916926d83055ab22b25a4cb24c5b4ac8b597e7981cd8315f0ef2ac931e6a39221962b28595f0971162bcef3353b0b997e0af3cc63ace0a168d5f04a98a3bcafb062ae31da115f0af92255da10e1b4231cb1b0637857cc717533a684e91692fc60c2cd5f0d325457c4d8d32ac7990e0f31f42d55f14e669920cd26ca09730c72d26982fd6d31460c499de17532a61c9116a19a6396942c5a4615a33062d263abeb58bc8abb1633ec2865b061a617f65d5709b10b3ccc1b3ecd82cd8b065abe5acd316b5fc5fcf3306b4858d5f2d660cc756531)
(k 7 11 0x11f1964ec093196628cd0b59362bcbf4ec15ea39d612a13e2ac5fc27d692bcca98aac9e608d13e15e4a98233421632a5592a6385a8cd32c2ac21ccb07319f1965a45a9e612a4993e629fe060cc7254564c50cb59c3ace93fcbd)))
(br 118
(k 7 11 0x54afe654a195f3ac524ff0738ee65c5fc5fceb0cb32eca875b6619aa187f87399f50d7b66c334598eb57d5913b0b58f327c6a99a1e6b389d8eb16b27666aae18a67c28e63ceb5d45ac56cc511a1966a83144fab651dad3343ac314cb60d730b199631c694bf2eaa085a89db56356b386a8e198b30aac8c59b359d9919d1aa1aa60c9f33427c674e71731961824699a19a276334b19966a8668eb60c2d4308d52fda51411aa6257557d6d)
(br 186
(br 180
(k 7 12 0x1b358d0b2b21cec786aad618e7f86a8d30d55cd4715928e17c28e4a98b2b25e863cc190eb685e859973306b696210e254648bd05eada5895aea87387397a0d32f4d50c52c4a10b30b33145d8599a231c51cdf0cdae658ccb0c928e372439a6b386985c431c4897ab58b59628586a93e14e05398e3ea162d44f99204f9a2859ad3fccd)
(k 8 15 0x56468839c85aae10b34459cb1a82488b50d331cbd0e70953541166584a9a65e95a2161166a89f33427c0b33455f0d161d0b0b52cea0ada1ce1ce33a4bcad5e4525a30d1abeb684bd6319f2c6b3a821ce3ac3ad411a6116e6858d4168c504af94e1ce5a97a1ce1be192738d30b12f55f25ec385659b15f1793261a6b3ac6a0987059dad2da2f4e72d427c564c19ce6fbae21625e61ca716a668ee0b52e6438b99410ff37cb10ab90e4bc858439491661764a9aa1965a842c73ada688658738d55b4b12742c432cd5040b5a628d11f40e2ac84a9a62b23665ed4964c34ca104c5ad33a628a959c644a09875b4ad09f16d3fc4bca39aa2da34d0b335950b99961473bcbd8b19735b424d9b17b1593145656d6cce717b2ae1266cd6363c1ce628ef2dac1865d592c6978ac8adb2668cc181a22f4e75056342d7f))
(k 8 16 0x18e1fe6f86f9661aa10e4b8c1abe6582ecc51411be354b31b934464cb18b1b06659ce2be282739472d63725a48734c18a3245e8c719967da7060cb3694cb0df316674132648d50bd6757908d3441a6ce99311f68c67cbd8c75ad99085132cab22166354354c50d5274344c91bf2f456ad2ac85a42b4a7028edeb225a57932c33e5685ead2a089939c32cdd0c19961712b4b31763fcdf0629be18a5698e1165a424cb598e1164284c8cc9224e8b898709b504b4b7a6a8e286649932cb52c430e1fe53845ad6588699922f42d65e4cb08734c22c4f98e6a8e296a02149f3fd9d344cd)))))))
(br 171
(br 158
(br 118
(br 96
(k 8 13 0x2da30e2623acc38c30eb30ed2a6ac08bd96d16f1a55ec695770c5b3661d6d4d4c0b323525b4c084c4a115915966c56577674336bdb42342b68cd875b62c0a6a30217761cc09a55ec694d0adaa2866d3119b1592eed0af6342b686184b966166264bb13131d5f3555d00e26197ad49810e70738cf684a90c331c1bf38abda924fa8a6657d059b521963347f15316a2f6a48d516d6642da5aaba4d8428b550c31613e3a9d69a86185f4cdb027586cc61b426c5452a575)
(br 177
(k 6 10 0x31e6a9532ea5245e8be8ca97d4ecb5873b1e0e72fc618176d793667aeebd875826cbb4ecc79532ee17d2da5a8c8a8a6195219e2f637ce70e71bec78335755dd431590d8b4a5a8738739d630c54c6199aba8cc9753555f)
(br 60
(k 7 11 0x2ee6845dcd0abe3526956d574535912fa09b1d664850a6a334568af8bf977574bd96d355991352da514a90bf1be39c2a4c315d1131d6c08c31c55b4c90c75145b4d506a98666b0e1aa0a937c6585d9aa898568a951431c2ec5f99232c3026492a284eb031cc32a64d875913186af94333575)
(k 8 15 0xd7a6a06197b2a59d0b56bd951a957ca18d48df62c1aad487385eabe4d8a944c0c597e6bd353ad8104fb166a42a45aace2866a4eb5b41a96bd4931e322b694351407115a549be35416a9a826c97354b30c32f42a427cdd1aa1be7397612628a5dc50d6d30cc709f1666685983a86f84497d2cc6596a2ce2d4910c70df2a4ad17a61863817aaf966659d60cb2d42ccd517a2a51305993e13e4d8810cb097204bd04f9d63cc6792a66aea2a8574b32861a964457ccd5b42a54505dabe8986582cccb57c57c2f543334eb15315331c2845683896a2ea6686855d2da26216ab6a6a6a98617673b0e1ba5d4352ba85a9322853515a2ea668bb8ba86198e2ba5d466976af9aa276548c58af84c9762be638988bb18ec89aa59d6d66467))))
(br 90
(br 96
(k 8 13 0x1d69a8ba2be6a8bd0e0a6ac39a5075b326957d0c0a260bd604302b5986d2889aba1a944d750578b351cc796b0cc9869aada2ea28e4d56d3ac17a2c6d2b6266430d750af09f37c738cf6042f56d5f45519909517ad289a89a97ac085245d433d7d2f4c358c5f46f8d52be89839c649661666a85993530c5eada1752da60535087186324710f326c5f49a91a758fa2925d4525810cf05ac9f42c2cc8d524d8afa19e4a8468d528eaea8a2ba13e2e88d19e0c7132618c90c333d3515f1992da9a9aa0a1b366a43acd4abeba8cdb022beb496d2f531)
(br 87
(k 8 13 0x4cada6782045e9865b46a8aa10250c204c30e72866483746787b50cbd1aa38818eb593e13e798bd061cd563cbe8ae96d0be95d1acb33244a9ce4d85dd691430cc99e4c8ad07f1121f4e95f461d5d0c39453556d23432a5dc2ee4c8bb9aac399214532a679870c93a46fafa0f310658ccf18632c5d45695d3346f8669d2b58254b599e61c6a8df63d0b0dd1750c90c35f54709f0e930cf30b339ceb0bd1321f461cccaba6346c4c3b021913556d4ec3243259b0e71fc33c95064a7617730c930c327c33624cd539d874c535)
(br 78
(k 5 9 0x6585684f932619ba2f459c599ce18625cd50b306a89961c4f9866f81f4468cb44c6189b0e93acc9)
(br 51
(k 8 14 0x1b30d9ad215ab6abe0eb3a57731e5f45fcb39352daca80f557c859775f49a96b30c54c2daafafa42c30d6b31c73b0e2b60bd2ec126619662da2be26a98ad663b0e6a85b5532ee2fe2fd7d1692da0f519ac38e75f46aabe15f32abe99e1ce2fc5b4ca99e35426d8763c42c2f4d515f33d6b58c33431caf8bf1766a84b861d352fa57cc717d28e669861aa57ccb0b30afb669889a8bd354619ce1422ec2d630cbb4c430d4515f1767a8176af8fe42ccd1950c35f4a333d75)
(br 177
(k 7 13 0xbf15f24c858af9aa2da57ce719e30e33c37d0b187276132af874a1618770456d7b15f42c3d5996c4c35f461c408619d65f5770e719e5f42a44aa16ca8b68d19a50d534ab697557c5d59515f15f19eb48afb0ebb8858e717f6542a4df19ebe99217633c33ca30e710b15267b2a176c384c4324b109b1927389899e549bec78af817d3a4c31493555f31c31cbf08319624c988b310b2be6199e136186186858b1131324a929219e354b337d6b)
(k 8 15 0x16717a18616b61cc7861afaa4a8a1e609b09b6a47d3242a4388a130c0fa5ec9a98650d7d0c31925b55f3ac166738599961926f86f98618e6aa26057ceb5f4c9039d872d66497a192618cb1be36632a40947186679ea1aa0af92630cc91870a368d355dc26a658d18950fe61cc919ecd8bb8658b393532457c8117a7383788f17e37cc30c333c4d45e9aad98c38cb1aa346678df63c3242eccf1be2ba2f4d55ad3105acad16b3a427c9a8514a131c9930c30c7497a2d2061a6a638df31eb68b6b2a6a85989909b18f26a599aa7386185f49a96b30c30c9f37c1421134c459902738c316b59c3acf332c0eb39caf87f1865accb2f42f44f99a0d9aee598598bb3d43cccd08126a2f4284bb30ccf15b16b0bb6cd13026ce761d3119a514d55d455))))))
(br 97
(br 122
(br 106
(k 6 13 0x1ab176284698c59490cd93ab6850aeec3a6ac69690b35d41875dcaf0af2cc4f84f8a156d9909d13235215f275352ec51c970992bcbd28a2b209b27c4b97a31a9a88915b324c7)
(k 8 16 0x4d9022b6366408bd89b216a496215b162cc9422a475468431d6b68c5ac1a45091e19e5dc5dca3204a3af619e4f8b39965e8448548cab323e9921a9634c89990c5b4a6641a65eb1a2757d06c5635f46919b0bd694cc8695b42c6d88368ef15269b0208f34c13eb585784d93ebe9ba1a66481b4c91ba13eb3adac386e88151466c3757d16b2855b2640da4f81d436b8a5081814d56727c9d0ad8be98161da50a713e368beaea648518ad95e27456cd89a634627c5ed6b142ba827c578d62ee51b0e06f28ccb2f4710bd0be97b34c5886995215e16b5f4d33249967415eb48196b49912c467cc584fad2644bd1540a12f5911b428434c61ca11b461c6e8c90da15e5ebaa30ebeb0211a0c71f5351ba0fa1a628c9906f2a45f466cd31c411e69b0e13e5797ac6835e389d50cb2a4bd19259c50aea0d30a15d4ad97a1876bd4906997aac85ea8e2926486557b1631a6be86c5495d4813354d))
(br 154
(k 8 14 0x2625642f65d8bd9912bc5184faea678af8a104091e3025085097d2644c5756442eead97e6984c4599d63362fca332c37e286d49671914ec32269860af62ec66caf5658d0c6b0e52464427da356599034abe0cca62af8bdab260827cbd95e15e608ac98e34d9b0b58ceaee2fecca62352b6b0eae8b3859c896a41a62ee5acc72844483e8bd2446c4c14c575354142478ba97b26c5f8658bf3ac5b4e713e2ea11e2fd7b19609e2fc2eec399b0bf13b2eec385aca16449b8d2578508c8ab228e6ad3b37cb313b0c396b276c895e778658c39224f9aa4e8d48a11b11a530459d87604336ad9590d0ab25dcc104cb4259cc0b0eae834a66499564a6b2230213a30ec0a76be8ac828c9f27458863932ca85e89d97d15e4f8c0ace2ce609435b4dd)
(br 106
(k 8 15 0x2b47734c61c684ac9475ecaf09894e1315eca10bb15a0de50b422da648bdab215f2849316b2f666c30ebdaee5798e32c0bb91a6695e2d29d89d8af0669a6bbaba042ca15dc6f17724c305592be63b320c761c6f8c12b215e12e32c638c157c3045fd0b1cc2bc37c63912b6828a469372bc684bbb0e31a6f8c395f31c2ee578c73057b574b309b1de57c56c25d7b26e2f6c385ecbb18e4d84dc5ed9b2bc31c9b65c24c60abe1772bcef5749f0af3222be64427d752da498b489113e322b684faeab584b868c97645470c119d6455910b2be658bb8d31772bc4b8b18c115d352644b695e1422bd7503595e26ce297534c5dad60d35d5470af0c6863b36ae982acaf65e8ac85ed991a92cd6d0c3ad65642f6ae9875dd9d0bb8d366c6a434d9b65c5dc1deb597b515872daba85dc69b365d466d7b17b61d9519b19b2f630435260abeac98763549)
(k 8 16 0x1c532a73434d5d284142d9a9240834c5790227d6b0af3242f6262699422ee061534a9947644cd0cd27c65869ad65e82ee5accd1965e8a927434c2f6408cb29227ccd2b4335670c918e51c4084093e0d9aee77a9219614d1bc29d5368434c9318708168432c935dc3346a5b1302be8668ae9a6a38bd8e90cd34d6b2f4750be9d20c3afa7490214928420417d2057b13e508890a31d4e93341d43759b0cd042ca13746d5f4c10bd88132227c6d2643045f4dd2c40c159c5093e17d27c5999a468a902657d0ea050b0ebe99d32a1b15f591205c1050902654468778d32da66a920ea42c7788d1822bc2bcbd9a6ae8a92b545))))
(br 111
(k 7 14 0x13e3d4514a933c2a4b38be9472cc0c126d453741b32c6599ea292ba8af0d3514cf2c45ac858859de0b693615d2d660abe89860aa64f85644d9ce33caf8b695918d2b2afa922b29d9470bd9876645b5910af0c14ec61cc8adac686cca15d535013aafa625149b0b593e898b695f1b15ed3b574b335431c2ec9f3241ce27c2264fa926a8870e72c43550b09f324ad)
(br 83
(br 195
(k 7 11 0xaf9a627c930c72cc5d9aa0bb2f412a6943697534c324bb3d415e15e988649ea6986489f2ec5ed13354e715f1135ec2bc5b4ceaf617b57d8b34c5ecef1130815ece70c915f1a66a8669de1661aa899ce4482cccf8bab2a26ac09456745fcafb1619aa1b2227d0b)
(k 8 14 0x1751633d42cccd33c5d8409961e66e8ba823cf515e3350b12604699aa281666691a264224468952ea649ea678989e66981665791a324166678ef2c4a389f06792a85839c12a73aea334c913e15e1661a64a99a67832ce70c708128ccf2c4f50cf0548af33c7989f62cdd0cd2b59514526244c19d66d7b0b332cb4859b225786395f58c44c4dcba95e5a4c109f2ec254c69752f62b2c883d58d2da5d53534c66c31a5159b2ea2ea5ed9d5242624ab32645953540773243257513e668758988ba99a3ac89af626a6597a05ecc162cf319e6e870d9d2f61a65ec16669abe898898d316d2b25dcb317b19ec599a19d1661a62cc63abe5a4890ccabe64ccd99618e4f8af8cd99ebda620f31965784b8af18b10e5989134d453555d))
(br 76
(k 8 13 0x6e81627a86397ab185995e678226d292a2629a82fad285eb1a17a34a4aaee54ccf0c904891e21c5797a859ea1e61ba2a4cf514d302f5590c69ea4c59134cb686d4b697ab19453540644ccada136be8548bb9762ee59b02649ce7a815e6045d9ce6485ec2bd0b2da5f4f534cbd1ba1a62ecc89310ef0cab325984998e27d6d28a6ab0e0d30af067a6269a6a5e8578bd0d30d3514cf37444cbd82d68995e18e59b0e2b261cbb057a8a2a6988c3a26698638af05995e6585785999d18e304f35ec2242bd45057977166a2af669b360c70a134c34ccb4c421d130bd9132cc498d32ed5f3555d)
(k 8 14 0x18205093e7995e09b2ea6986990e1469d8498d317554ceb0d32bc5d5132f430434cc92745147395a1a61695642b25ed9b3cc0b333abdb3661cd32bc1e621cb318e2f657866c9b0bd62cbd8af2ee09326d8734d3116930e2166395f44cd5024d750d51312f6418bda6e2a56333c61cef17527c66c24c6585ed6320c2c65d4bd1753d45eccd2cccf1de05149f3544a84099acd9e6578648292ba9ea334cf1e619e32a6345257542c2bcef1495b424d5f17531a9a9aa63830454d7533c166ba8c13cc32473868ca9aea678a991332c166738ba99e13e75a6a5e8798bd2b419a26cb302b64f9e6cd8b78e72d21455eccf19b19e6596616644d37113126c395e0b313eaf8599ce16b2be598c99266797619b2629a82bcb342c30eb590b16626ea9936136126c3a260b324d5f31cd55747d)))))))
(br 162
(br 195
(br 115
(k 8 14 0x17b30cad1620bf113304ed16d2c4162162549867a8c684d9da2c4ad37c34263cbea2625413e759da68863c6f9752cc538931a61be166698b526c27c4d9761365f84d8bd96631e6989344c126c68c6a6a26224cd095a09344c8d1771674d55d0508bf1629a8d1534af3542b44d4b50b3a6aae85096753444c5c5753b42ccc983045d1ab372ba8e905d1825d4b12d57d02e9675f418617e5a89f5f42fced135534352beae2d582f2b39621676c4bc9a133a89889ae24685f94d179674b3aa6e9815ed0aba29a63d792e23522ce749bb5f45c46fcb8afa3662fadfb422fa5e58f44c6a46a57d2fe5c5755ecc5)
(br 121
(k 8 14 0x528cd1ccc708599a3a4c30c328c7585988599ac793e1460dd18a5193e19a13e4b9660dd1bceb05a98a07f6fd7b0a31d29a98ebf86445dccd2cd1f062a3e0fe669a60d55b4336356bb84b9aab690a075b7e5dc4d90abd86189f3142c4d316d1aa0a7355350e92ce6e8cd0a309f29a6398a0c33143158f1aa698d21b35c4be8698eb9d6cd8588a31913adbf1750cd28c69aee8f84896d0cd946628d31364997e0bdaba2f66296d2ea0c52543668f966b385697e2c426c2950b334d515d16a19b2d624d5d35427c644d5534314ad16b09b2042d62950b30ccd3a40a330cc50cd2c43348d0638772b46688d354d31910990df9822648d3363226a92a2a467cb38bb9262eec8b1e1d263cb393e2fa2facf827dbf31e5b5670a944c710b6ace6454d374af)
(br 133
(k 8 13 0x23e17b314af34c6e82ec5199a77828c4d85789b13ebe857a9a628204c89360ee6983b97627cdd37c0c65d8a705999a28cc70c11761751d24d913146629be528bb8a50669422ee7486695a1021d228d7b314d30b10e914617d204205712c4dd0535672c4898e93142d5750a6b2a1ba2b571644df0812d60bb12e294cd0e992eb39ba0dd4d4df09a9d20ee6e9464f82babe8beaee13e2e2bb9021712ed6b334314518b137cef30c33424cc70b30cd25444d5d0899666186985992a30c4d89331caf0c70c75c44d4b10c75d4df0af13624c1624998e126334c33bcd5)
(br 97
(br 187
(k 8 13 0xbb1a556dbf0e9ab61ba29abd86a8cd34c366dfada5f85db5ec884f84f8ad9a6668152d995ec889a8d598a1aa334d32fdbb0bb03358b29cad96d3565faea1ea5d4534c89aa1ab2b66a8c53a434474afa2f214a56dbb14d1eaba85f5bb29c2bc40b22669de08f3a4668294cd3bc1d2d989a91e1622bd4308d11e6986a866a9a77ba60933bc549d32fc68c5cca195e1ea778749492fc7055b14d6742fd6d2241d25d8629462bcb5066976314518ad9734d4b693e0ed7543a5350e90dd1625d8d3058ca5704b899a3b8d096d1da1d29a9466bc675956459f)
(br 139
(k 7 13 0x1ab0d58a318e35ae256c2ce12e66ae25d82fc5c46fd4d2046b037ca50a5335712edb30a90c8a9a5d4810c52f6ae82eca5040b5637e5d99ab8b421672fc6292609717612e6e8c519d34c518df59c1e45789316d322ad97e1ba3525b4cf99131ab88e296d31a604cda9a2ceca9621671aaa6aea9a869869943366b38b69b316d3345fb3e44c4d5751752d4cd827c5f9ba18e2bc28cd333434d136fd7d)
(k 8 16 0x6f8a319a356b882fc66b8a3222ba335676849f32a0c53a467def226be8dd99f66c1525f85495e37dd7057ada60444ca185709f2ec1be3a5c34d5710df17e768899916541ea3c8bf19a1795ed1318d645a16fc67c2daad9de1765edbf0b10af18a37d672261aa7486999a1d2334b51de34a2925b4b3b7ebd83c8e90ef3349f7040af2d4df1a63bc6bccf9c327cbdb2a37e15e3bc29a5d93e6682ec6693e15e698598bb37d670d32f68991ab58cb82b57515d1a9634c88cd75cef11337c74cd597e0bc96734cbf19137dbf05346458d051a9a3d46fb3ab38769ab5d5350e90a7334ef27d53)))
(k 7 17 0x16b17e15e2fc6f8c8a3e598599350c795e15e8f8de5acd308d0bf19a318a52ec15a5342cd3531e0cd18caf2d6698644898d36cc26d9b2d618a31829440b1e4d4b597618a5195337c34c5d9de58a2e1ba18e0ef26cd33549305186a89b2cc759624f81366aa2619a638319760c53346f9461469d8a992614626c6f93e2ea24c24d3b3aced)))))
(br 185
(br 105
(k 8 15 0xd515a2263d412a2a4dd2bd6b067d4d31451cd50bd99e42ccd05694d3145ec46859962668a694735419f2bcf319133c669baca85782bcf367c678679deb594e14d2bc54cb594e19f2bcb38cd3cc5dc2bcd518a334cf15911329ce75742fc668e734414e668509d214d31425ccd13235424cad03b98a3348d177374af08d1de2f824d772a651cbf0bf0a709916267b662bc6a85f95a3d43bc574b697d204a399a0d13357522419b2b263433474b2adf95e0e90a159cdd1aa3141d24199a28ccf04199e51cbf17908339cef5ec3543548d0779ea5bc5f95a2e23442bc2bcbf1c12845682b9473bc284cf204cd0ad093081067654a114667840ade17e688345772bcdd644c3)
(br 96
(k 8 14 0x2ea2ba11a1f443946628ae99a2ec28e5dcef0a5177564a391a13e6e81c4dd2ea2b2468a54d4c30375351de2ecc35ac30c27c314b533c314cb0b53445688985489f2bc4d4a19866e8b583f88d344cd3cc05d93e6199a1866584a84398a1766699e1866ea1617d13557427c5f55d2d43acd1314e706396d2942ba79879ad62b25d4b32bc2cccd0f318e898b88d488d1baac82ee39ab2cf89aaea44c2f65799a6182eeae9ce13e619766a8a989a96b21c66c61afa08d6a413e6394a19e6189ab721d619e61b4aac82a49aaea5f82ecbf1961e6518ac986cf8dc8be9a9754ba9c5067986da8b599b2a6c6ace28608527cc508f9662b267c9f19e4699a1315b427cc516b2a427ce744ced)
(br 87
(k 8 17 0x10e658654d514609a8f6cf9590b6946c8aee2ec5dccb0b51aa498418bb6cc159314b306294618aac9a2146564bdaba1a2574cb66ccf04f9960c5176b39590bb5d4cf0cf2c56b0335431713143a46ea6a5a86fc352dfaf6be8374cd8d559c2d59f4d45ed592eeae84d4469aa2b433c6598a1526e94e0cf37e355c35acf3032d591d218a588a50beaea5a99e0bcabaa68b596a2d62d4bc94a6a8bc85e57156440829c5a99eae8a52d666a161a22da234a69aa17e568535951a26284d41a55914e628d1135195564d55744d42357d2ba5b4b539c534ae97d0e627c65819e40a9a7a8a684d57b314d10ce8aea9a62827cc533c8d14a11a3a43a446b1a5b4ae96a17b39c6895a14a234524ac9712b4b68b5aba0caab2ae8ac9914d54d3542244696314d15a2c446ab22ee52820d431de17d2f22b4832ee5750b2da4096b074ae2a382b57718a6899a14709f5dcb5a6a34462d6d0d150c1a4c5374c3)
(k 8 15 0xd5066afaae8a38bd8a903e9d2294644dd4d43750b27c11a518a918a33442cbb33c19a354529d22e2c89de1de33e5ecc52fcc30cb19e15327c54a260c72b45d8a959c6286299a19a1ba33ca917b314bf3b41533bc2958d2da5f450ced524186628629ce0a317e0f25288733ced2a42fa678c50c35341866a8a999ed182eccf1aab581aa4f92e2fc638a69461532fceb3b53505f8cb51cb5862854cbf6cc315952fa1de2fd6b30c6ccb58caaa60b54d4a197b14633427cc566cf308998e5ac25cc31766a830ccd9462f6be8bb33c3bcd98ca9d60bf3ac3fb3617f3ad7d39cd15d42fc196678c899f50c5faee2ee2fa2ec5199e61831ccf14e0832ecc342d63))))
(br 205
(br 105
(br 189
(k 8 16 0x2ea59c32abb824466b2a6a8bbaba29a1671a4dd0ae8d26695e67818aca8ca8ca99a578b3aba6791a1ea0ee31c5488d2bc2bc748c8ab259cd52642ea59cd50a71aa66a1609932a5749b1170ad6542b46e932574af1d6146344cd3cc42ca68b6ad631e2bc6454d45c6cc578374af45cdf2c42ce8b8234af37c59d5d167654e706f8b11463045682fc6f8da4c8d10791d22c42c49717e28c813743a85b56714d344c516f0a69bac89590d13148d0a3079146ac9753d45ac5ace90af5645f9aa28e1422bc534a315a29a4790214d28cd1334c3)
(k 8 17 0x5d4cf26c1675c4cd1368b9a30d504a936678c599aae819eb5917374438eb1ea4c86181322849b33c12a6795e33a29a8b88b93222e6f96229a1027489a87057d2ee5b4b89025889930c30cd137424c5789b1ea39c254b12b429a9a97508b861b2a6eae20b145d6d12a6a8678a697d2de32ab898629a5b42045d28e08130c67afa8b8619a266b2211a1e6588859322ba10e539aa1be7399604a99e17e28c578a711a2c44385890210279a2e34415e4086448153429c204a3344c3334146334c30a33444c8334c342cf5057ace1462fc2b4cd30c30c5f86199a6782bccf0b8b662bcc33a40a1654a7050902618508ad45c6882fc5198618e5784099e254996445344c84b98621621cc789b0992bc4d454a9a8b8408a908130c579be589ba0a718d2556b056ae25b43357545c2ccdf19f19f25445ccd2ceae85bd350e931cc335489))
(br 96
(k 8 13 0x3ac858c31710dd31a618df2d6186c086ecc35f439c6784f8cd30d5d3a428c3029a8aeab61464c56d0d162cf30cd0a33a4c3286cf828657885b3e35661b1a26a18f2f668b5209f6fc3457b68470cc99ab5c56d05796632c33ca30cd18e2d6579e61e96ac6f88593e1466accb16a1e16a57b30d7d06a8685353ccaf0b30f333ccd13521619abd85190b6a4c3575670769d62ba3b4c71a134a2e2da830d671af0cd6d433da35258d2fabd828ca996617b3457f10b31ccb0be8ed1a262862b4a1aa0d5574dd0eb3b5350b32ce28cbfaf62ce5fc3b46ea6a42cc327d590df0d506ab52b68d49a10c56c57d1f45244a861a2e186688b8a16668738d1186568798284d52cc294294cf28c3444b99a1e639c4f9473ac31e798b35ec4d4b6837c975ecc33b575)
(br 87
(br 186
(k 6 14 0x2da6453535432cc502a4c30a32c4529be26a314b518e0c55c454862af6678314cf14d2c4cb06299e18a619a21425345ad6d3547d0b898a31c65828cc33445242d54312a344d52b42f6798c32da1e65c50b286344cd)
(br 240
(k 7 15 0x1ce33c33c74873ace628634bdace64470d5935426c2544f8ac9675744698a1d2528629621d2314b50c52b45ac5b49f15d2d44d59116d2b26457b354f306895d6ac7592604a8d1314cf0f3294589462b228c5882b2cb97b17d59d5d1a26286a8b398a6456d0528ac8fa6a8749ba2c42045657b1d20971f49f314264b508707959c204b114646a6a0e912e628ac9aa859860891672d57d1915b445d7b0c334543)
(k 8 14 0x1c30e750c4982d8e1b225ecf311728c2feb88a69d632245d7b0c88cd6fd6d1710bf344a330c0cf56433ccd2cc5bc374c8ae2618bb866ae267c5ec61ab279b2a062986e98b682cd470cb5657f70cbdaba2921b133e5257d2da17f67d7130c10b2f650d7d2da5c4c36443345f9430bf081334f30cd2cc51a2e17e334d110b1a918674aba0bf14d33c669a21e68b8738f3126ae8574628d133c8b9460cf9bf50d7d15d0dd352674738e95f53532e35e16f6855d14d2badf8b7b2abd832268b7e26aaeada618618be9b333ccb59dab)))
(k 8 16 0xa313b59c4d59f0bfae22ce1ba9a831c8950c548c55f42dacf85f4bd92e31d67574c30c70c528c598638a30cd17e4db2208f2fe27c9717e28cc345c0c719651b223225b4bf04f9861352f64f99629a63ace76866829c769aa1aa5a9ce16a13e6682ce9a9711f421ced19a6a9860b790e619a204d47118a619aa5f8ca8599aa0b330ced0ed3346899633e1772cc6782f9e61522de27d3530c33c61a16ed8354669861868b8d10c31362fced6ac1860a930ccf136d78bf23e186bfaf66384d83549b0caaf65896613e122bd8489621623a4c710b2f64b8bd88596d21ca930c0e719e4d96621c858204b50b52c42d4d50b52a42d454854ada7685a8a92b4c310cdf02c49b3142c4689ea05a9523447d07d3d4c315a19e1a22a42fe4f98a29abd98676832cc505f99e30c629da3c9462fa1ced496d0c33d4344b68618b52f6be98a33419a4d82fc8126a344c50bf0be90e28cd12a4ed3ad75))))
(br 200
(br 105
(br 106
(k 6 11 0xa38df18631a2b41e428e8983697e4c8b11bf2256d04da2e18e619bab88468599be0baa9a508438bf2640ee4d96215e46a2e9a83357126a0dd33a5389965495)
(k 8 15 0x12a2e2588a397717b3662f2a99772da5f4b8854ca10e0aee5795a409862da704704a6902032a9a214812e2254cf0569627982bc28cad14240856ae261a2e0892bc30c8d344cd14d0be95a284548438a354c28d770568a6aee4097d08f51ccd30c0812b45498685830c5991a254a986f8c30c317d37c53902254ad39cf505f9d228425c519be2bc162378bf1bea98204bf5dc37ebd9672c615e6fd8f12607714d2845685bc77264df09a91a5784097e619770c316d5bd5345c2fa564df31e33425c5183683b92e28c28cad37cc302356f30d950a31624ca163162848f8152c79622bcdf0509532c42c4af17e12a214cd45c29a146669021421772faa6902588c708d264142b89771175f46d30ccf11f0af0ad15e66a2e2ee68868853877204c33ccdd))
(br 87
(k 7 12 0x2645c4c69aa26a254a5067b6619ec7830cdf4d439cd10508df1a238659c5082697e61a6a6aa9a19626a4c8d52d439c0c2b69aa344ad0a68f312e5dc5f98606a8e930c53af2b886787792e1aa5fa2e22e2349505f91250cd13342c426a9d89335433d7728e26a7983cd6d26a1265d89b0f350d170a11ab19d29ad785888725c1065085d86b1124f8d170c27c27c833a421cbf4d43454330cdd)
(br 177
(k 8 12 0x3345199e3b43b4569ce1be262679aa17137cc30cf1172c433cd50e19be61844cd116273ada2da5f42da678bb96d30c739022ee39c6558f23e1863b4cf05e59f35439cad5b57106697d45c9526c31e31e5d9aa33e6bcc305d99e3ac63aee1be33ce750c2a66782b5533b415337c6f13b2ee768bf30c19e30ced2da0bf1867696a1863d57d0c32b4e72a40b51ba4085d97d2545499e33410228c5499e618cb04084d9522fa6bcc30a9294dd37c30c3825c4d525c6bcdf31d0b)
(k 8 13 0x2945687a85691a294684be8bf96f25c5f874ae26e8a98d097d12e2fc81026ce92944697d5c4a399a26a17925d71354c30d515a2ec3ccc715215273833c7395226c5b5712fced0cf17637417e798bb3545b45bd530d55c4be8bf31c0dd2845993e23c2a4bf30c73a2e22e39a638b11a22a45286a8a516a2a4354d15b437c6a95a1cd36a5b4b517128656854ccf15319e618618cf39ca90a50f314730cbb9531ce549350a350cd13b40a550c618ef344b890b33575))))
(br 177
(k 7 11 0x35e2f65b4b10669626999e17e76862c1a6c5b5eb58b596d67c62d171175fc67cd78e0afebb9861da2b41dab69962865a86a4345b12d42d5710205132d463d6770420454996628768e0b2abd9ce0df2ce1ce342e1856b5ebcae22f267ca92da31a1a639d8b18b3a433c74b5e19ac786f8a518f39d137050b)
(br 186
(k 7 13 0x1b1352629491de65ca186a4528fa9a8d986999a1a6314315352f6618618d7a2ea18698bd98a798bd8bf3b5770b5a6a0ef2f6e9aee28ecb93e32a0315356c469986bb818a5c4cf0cf524c35ac314f32c4052906678df0df30cb50618a30a325cdf0c314d2bc5199e628629a62e23a430cd32b4352b899a858688ce9d50e694d6c4d4a6a2542b5710678fa186569a26284a8c515a286589ea04dae2344c50d150c6cca93b4e7)
(br 213
(br 105
(k 6 13 0x254cf45c59c7991a33e19a67aee15a2ce7a83d4891462b4cd0c50568e0aee4094733467cc5a260893346297e1cb67cd9acee98b79af18d6fd7b30c22e3446198a3a431495167226569ce0ca9ba2f66297930cb1)
(k 8 17 0x31c658cf22e0cf3d41af44c26a42daf59c70d7f27c25d6f0c733cdd17b314c30f316f1de51c6784b84ba164f98618e33c61a2e668668c312e768bb8b10bd98a2a4c32fc12e8b8f50bb30c768a90c52b4e704199e0cd09933c8d1bf18a2babd93e798314dd32a6c479817b6bc9f37425ccd17e9d8cfa2e28e28e1d244cb3af64186297edf9861866bc5e4d98b12fc3a4f35dc16a6785a867aba2e2574c33350b07a9a20d15e429a2349f1bf5ec56b42628b539caf0b111721630c30c33d4316d21679b3e668798668dd30c738b510b18abc9d20598af6fcf30cd0975b4bd9862fc58815e27cf3162628d139d13076b7e1462c4cf15d42c3cc65cdfb5e45c18ed7a1661858824c5d8f3314af1da30ce759cc1))
(k 8 16 0x890c3234678b1334334950cf88d06fa165acbb9126186685396242cbb8c33cc31c59c8112a292254b133cdd06a4ce91a6185f84695e7982c50b32c2ce362cf8cb234e709b33e574bc99e628618254b133c2b26787483e92e618a69620c325c6791a2fcc509f29a344a504199e0cfa9a265672b2142314e917e6189a9626e83145ed4d1324683a4c5254314d139c0e7264e91352c44696a04686898ae18bf30c37d0b1ce56842c5286e8d1234bb9e626a254b10cb8675c332e6f96f06892ecf826dc35fcdd16a6183ccc533c2342ce1e68991a17437cb1314e701ced4af6ac8618c69ce899da6083624095a2542542bc469e60e60ad146bd90215a4485f84497b1b49917b2b2469860368748a320446986508a712a0df30cad42c12ab58d8986589ba11a2c42c50b0cb11a22e3457b08b91acf9ce29a5742f65749b174cf0812ba3443a4588bf08d67c7330cc534de1))))))))
(br 154
(br 172
(br 186
(k 8 17 0x17318133e6855d1aa13e17a619da34265c32ee691702ed8b1a6e6ad65e8cb8cbb9a0faca98a20174cd099732ace8196b5b3a4e82f58b33668442ccd8d565d5d0c51ce57ca98d081965e8d10bb355a124437cca93a619da2d60cbad639668469b465e86a94a918a99da02cc912f41765e8fa274c357d8d6a42bc5e87585e95e648b10d129467429cb79972f4c317b1d60d13ac9f0c332ced1d427c7386099d2d634c6f9aa04baba2682f67498e1762a8bd9821764884f8cb25c48cd31465e831cbd29429a6293a31a5345bccbaba17a698c6865cbf97b1f55d31c5ecdf354c306847d27c6286597a76833d9d29a0df1232fe5ed5d1f44e8c69a1534d52bca1)
(br 204
(br 118
(k 6 10 0x5987993e26c24c5184693e758c330433a13eb69824e87342347389f186ce982374a10bb9536745b413edf977674c12642cc6f8c98c8a765d84e85d93e6184d8c331cd5)
(k 8 14 0x2343eb3a1864e82cc9900f236b3a4c91a64828ccf0c319e4c8c76342bace8674df18b19d6055d1869d8182678609ce30d5d284c505ec60b36b68b6b220da96631d91674645cd05db3a2741764f9bed18c88f6ada31a4e833c919933865ccc8ada1a6322a98bb27430c7789d97632c30cd30778b3644df2359d5ac0d3265b52765c45c4af04d8e195e6fc9db9a608509c317f48c578bb86095e14261ae6ceaba6a85b4cebda074b6af699533ac9831c518af26433d9319d09564cd508d305a50991823542044f9864e8ce8408b13a44a86199d0eb132588da0fa33a528ce8c73162fc3acaf265a505f93233a618d5275a9031c5db3a0da618af7b44e81aa5ccaf33c6445bcbb89d6745c5cd09d6546082748128cc3694a11771e61e60955fd2335466ceb0d4b3a0579af1be4cb3a50827ca1304c3574dd))
(br 105
(k 8 14 0x30c644c5a9a1322d61868b97ace818e5098615e6f86a4df8d1af6618679310a133a10ed48c897e59cc35ac6746a5232be8b97a09910e28c689862f65ac37c618f221c4a9aa7ab1a31a314274dd6546742bc534ce9863464c830cceb220bf2bc50af68b861ad65e87585ac8b91a5782bc99191674b88c130cdd0b89be31667461ad66ab4a18233a634bd19d17a578738f33ac1a948d9d17b304c30eb1953021323057b30c186bd99e6e862da10c330464cb6ae215e1232bd9318b30d9d3555d)
(br 96
(k 8 14 0x1a337e619171531533b430d7f0c333df36744c466c66c9f0b3234eb09f0df57c509862d627c4d8eb4dc26c2464dca31de688a98c33ac2cce70bb1460e228c9b986186bd9af043986af99e19b28c5ad8f32cbd0e69760508fa63866d7b37c5d9862d616b48c7d11a579aac686a8ce8c0986769e118b73417acb868cc373c3ac3164f97b146619313b58d08d0ed28cdd6942fe62c5c59718d2fecd8cdb26da80af17a6ab6ac6b8a1a363466d8b18d65dcd07859b2bec6ada0dd30c75b022462465cc5bd9b3cc5f86fdcf30237ee8b86ce8ce8bbb16d2808d32657b6a675730bb97b2bd8b0b997b31667ace19e48c75ada09199e57936316604bd8bd8cf2bd3b1812ce35ec58b398b2da33d7b16d274c36855d)
(k 8 14 0x13e5ecc31de39c39c2843448f0bf9a22f8ef1232e61ba3c93e2c4c32ec2f6618912fc30ccb0408ed30c2647a8b998d59c33a61a76689461915cc2a668d9d604322c097b654644bd898996c69d629a69437e6949f1a533cdd31a31633acd9a12e25ec2f65cc6aae233632c91b3a62866cce981314c905fcd548c2e666c9f19d274c30c309f66cf33746749d9770d4986cd97aae848ccdb1a146b9866ca317f48c5c5731715ed5d09d2ba1a530cdd654d10bb9ba48c5b4bbb6630218ec6af68b8a68264cf186142748c91aa1913265ed172f5a52da0bd5342ee5e8df2645ace917b1911675ac6912a6ab1a18134a6e848d9332a12364d7f77d5d784af)))))
(br 122
(k 8 15 0x6fb1a674b6831d172e267429c91891932b68df06f96b2ecdd16b5f4264c366430c0ee23cc32861ce918aa1064285d8c30c337d8d0df28d870ce97d1322e648d4d754534850c0986b682d69199e37d8d2bc3746a93a08d324132d296d374c68c684c98d61cd897a6046657d1810df992428bb8bd0a55f58d5346746e8675990df2756d16d1aa5f58d1870a16340c728c6590a57a9a58b2216b18718913261a462a663d915b462461ded0df1a64eafa33e356be9b330e2fac58c599f18b61d9105895e34d952e230e3aa32a69ae26059d6c41624c4af33e62cb68cd8cf98b534b5b2215331c738df1a62462d6396c49861a6c8adac38392c88d367d7d0c30cb16b33c7385298657867cbd19f354354c334d7163567)
(br 152
(br 186
(br 94
(k 7 13 0x2ee6195f0c366c204cd8cd98d254488e68fa8b86a873992136698c361c65c5cda10bfb56684cbb36ae869ad610e39c678cb18e18624645c8734c5194214612a356439230cd9a633ca345c28cb98c3a465a8c397333634212ad4a46ae82eccf19635269ad62fe33c25c7590e3a41f4a330c5f0739d630c15d3ac8732c518ea0bdb12166738599aa1463125799e8b8a68bf30c30cd0aba0d333c658c35ad67)
(k 8 15 0x4f817e73aceb695d069b3627c6ac6546a5ab342356bbaba2fe1521d45090e15e1d45093ea69ce0ba1f45dd5d33cc50535670d4942146342bfa9a34851828d875747504d2d62056d31420459c152a68ea628a11823e98618618759cb699d3523e82d5b10b50c50fac399d6a55d3241ce3242e62d4919ce5dcc5574950c49a632429a59c1d46096a6f8509a66193a0a116d2d4cf04e94d30cdf29421c5ac951a919e2fe65d5f06ad9d32ed4b363365fd7704aace65da1574574c38cd98759d6d1a10b3362166d0ace2fc2fca1534d5))
(k 8 17 0x2da0d32eec69870d329a61d812f45a8b59490698d518aa6ae62de1aa17a6985d9ce33d732feae86a8b50f327d6d0af1a62642bc30c2851734d4d05344eb0e649da30e624b51870d3694b685096d12a4e9aac897e0b9aba38a355876842e666cc3abaca9913120bf16b336ae8b69965e833c658bf5b4b563418ac38b505e932c88619a11ceae837d8718276b0205995e31667c578c69866997a2da32c6f8c92745285f8c5b22574d50ca8c35ccbd98b0c3b2ad898aa6ace0c305dc952ec5a8b30952bc2545984695ed082cd871a60b3234cd95ece9aa07d2bc5a99230411ac38b98618d519ebd83e88d27da133262aba63461c3040b359da161d5d322624bd061d9d6442ec578b398aae98d1671232bac397a176634a5534e9))
(br 157
(k 8 15 0x354e9014ad29d2609872f46746d4ceb02694057b4ad582bc6fafec3b5209f2bd953a4dd07494a35661cca9ba674ccb221812fced1916343043023b4cab0e634674c130c23431a6898708730cbd187374af59c04f9866eb0e33c6f8768c78df66c30c5f8df61d8d064b0e0c361c3666acdf2742c4ef6342645a98d2bd910df1662c4354ed0bf2d5995b46c416a17a17ad5b4a16accb520af2fe5ab2a748bf2da332c886a5b118d0dd6058759d7d18916d304312619be6ac66cc6995061b4265467b0219b2bcd78d50af35e67b129186a4af5f4354608c906eb52042da93024f9ba3c9862cc186579ce0f239cbb0790a33741e4c537d8715b30e19ec58cd85781a933a61946df8bb70d8759c19ecf9825f831430c5ecc52bc5ab2a3322bc186d5afa19f2bc356579992ed8b0be9af2bd6701462ec9f30cdd09f1662ecd50eb15e5e86bcbd95e2d4c50b3986324df61da93a55d)
(br 117
(br 116
(k 6 9 0x2ba4c99517d294c30c30c95dc2ba5d46a4caafa61af66286541f55d3242babb99531a5d427cca8a55f4c32d42d4294d498609f30c5dcaf574bd)
(k 8 15 0x316624b68b53ccbf0b50af1be2e65f98a73823c6297e0dd2fc890c50992fcb530c11e5f8ae96d62c9f0bd0bf3b40ed6346fd875b49936203325fb7e769a318f61c3cd935b4605956745c5892fa0a986eb822cd816fc302df84e9da5186c49d5f461c6e962a6b22186322c58b50a331676828ced07698b675d57445297d19d19d54c1862f40cb66cb994676b3aea8674ed29ac883cca3322beb0218a7543243e8950b5314ed0b998616a7985a9cebeb2a33a33ab99b31731e6c594318b54d6d07986597b30c654e75f40fa648518bf30c254e7574b6857c7d0c307d1e657cc919539d7d15f23eb6857ca999217e35668c9539c61aba5a8618e71a357c3b861cc5b5e15d51cbf0a71776ad5f54c51c07d5dcd1196314c328cbd0cf832d1f3cd9b03257327c6fa8e336255771773365186faa619b28c28d7714754cbf0ae9a32ee54dab57ced6a575))
(k 8 13 0x23cb10b562c61cca8c386f995674624a31ac28c8f099312a1b220d566cca8bd17330e1dac8b1623c2f5435d40bf332ceb2224633ac88c516a6642d4c8b1a58b7e0990996441ba91b3a5884e84d96a1a121c5197a1922c4c55d419f56d9d18a5fb5219948c304b504e86eb3ac0b22be84c8c11a60b12d58705fcdd304578d330e32d2306e8b5715910bd8518a53452316f1a2cd86ac578d13559119b32c3b4c39532fd8d017ed4b0eb58cb8c3a4662d8934233a30ee28c38c10cfa4669b1231a5eda166d5d08bb2205ab22d9b2a54c2f6678d098a0c56cd951b332d230bf19167d6b06ad6f25c6acaf0d128c314d30cb37c5f8f39a15fd9b5d567))))))
(br 166
(br 122
(br 186
(k 8 16 0x17d0d2294ea852ace618588c339c07f21ce7056cad30c53baa649520bb16626ccf08732c32cc70e717631c2465799e3ac658c39465382ec2eccd0bb1fc314c494667848cbb12326c26cb339c44c314a331d1704b96244c1a6be90e0b11ce5d8eb152226698970eb21ca10a119634ca3081179284b699a59cc32f465c392624d99876bd7d05393619e61861daf2a6778598c334ccd0b9b2a366cb8488a56243bcc399abca9230e2f459ccf0bd0c519b59ca5102618c79533242fad988556457c31442c6194abe95b15331e186d9ace898af98936617c28c61861b6642c69ace4385ac40a1617a314c3334d1)
(br 198
(k 8 13 0x619de66858b2219f15261ace1ce2c41c42a4a531ed5844dab1795f466a923c847856466986af8af8b3a2e354df0a930e738478ac8b119a28cc317639c65a1617d644ac84d90b18e2f65199a59ccf58c1529183457d17d29448c675736fcb5a2617d17d344a564424666dbf1635f5590c3284186a48bd3345ac30c39cbb19654ace57831e598af21c59c991671522844c8146469525686899a618898cd2b26a8186a499a678c89670a3071564c886f16748cc319f2b2c78598a30712bcd12f4d3)
(br 216
(k 8 15 0x32448cc7b7e5f463cdf891864baac38b992318f61c246bc973754af0c39237557d17d58c1bf215c1644b11972f65dcb995f15b63c2b62d616b705812f6c897334c0816757308d5acaf0ce9a665cc78c799d6ac6ad915e5bf0698698c7b5662dd52f57d2c689854863cd11be19e619a636614619e6990a12333639c855ecc495e32a63cbeac61862c451b0e366316c399509195ec48ca869b3ebe869923366c7baab38518eb0c33249182ccbd204644bc867afa3c85e9a217a6ac29261b0e07794661d17186408858c5344af0c790b0816559118f19e31433d0b18b57d7d58c52411ebb8a4936618bd0478af30cd134ccd)
(k 8 15 0x644344a3048ca918b32a624c7a26565d506a8c9344518b12142b2ea97a3aa645872bc2d65f491861b225e877b1e0ef234588d12bccd05098973463cc896770459db51c968467cd0afa152ca858b0e0b597a17a8b9876d4ca8579a266ac61a214210a3756721c1662bcd10e715f324a944c0da648cf0c32f4a30448a334430cbd334d3091baa322518704ac8ac90a2e6899916fcbe8918618e70ca9ce64a2619e28cbd19517aacbaa3aac395e22e2f41865eb0e668c8833591704d08e0afa655631530c92b27383699e0ee28cac97a2a633ccd14914932423c438a30871c4bd038ab24c848dd52a4c334d81))))
(br 106
(br 102
(k 8 15 0x15e3bc5d4c398e1761366397a0c695e3bd4905b4692bc508ce93a26cbd0a518714a508c39de2bc1427797a17a8598e0c917a4d8ad2ec26c5f8c685097a26cef0ad1b4d330c17651c2daa389b34c19e4d8579a65b5232f433ab6848cd31deba8638ef1a6c6a928b8348d3059ac60af6749b0c361c61cef0508d21b15e4bdb3a61c33a6796669a9209198ec38bb0b311a11a918b12bcbd29c58cc396d089142ba9da2ee27451c9195e0f3684bb96903bcc95dd7961c11a2468595e61c77b2a3626d4d09795d444cbb8c686c59d5dc690d08ee6546856b246c395b34c2ec216ce95e5d430cd35655d)
(br 152
(k 7 12 0x2e657dd50af2bebca261892f56732a33a1bf2ceda97ac8826cc70ef1365e830cbd34c2d63366254926c62430c5097a2f6224cf32a6985098a3485ecbf1231865eb0eba834c5b54915ece8528bf61da50e90bf15e2263a4d367433e74b0e1762bc57ccb9a534d590d099561d6715f0e89792fd875d55d)
(k 8 17 0x19627dc31e648d9d2f61662d66995d2f45e4b595d0d36746f9a55245d4918b33441a6d28624bcaeaea8ba8c69a5524674caaba2f619ebc8c597963462c3b579654b6833caf32a2ee69b3aea81a564433d7b2f4d30bcb1a17f70c5fb3a57b7eac8b690b1750daabaac98a2b2574d359cc305e85258d3a432ab3ab22ce5f8689495d4c358c2d25d55f052b3e638ba97331665cbd98f2bc5a4df0c717a23cd309b1a62ea644c498e19d2bcac88589b2ea275951ab37c2f4575952b269baa3a8216638df634ae8294629595cc3457f2d631a5ccd2af62b2345910c8ab6b68ce95b574af0ac8acad60c5245792da5e8bb95957456d9534c3226f8b697b0d1644b995e1590d25e95b34c9d6fc2e630caf1be34c34c31d955d456da50af19d31c2bcbab2a0bb9a639e63b3aacaba2b20de1f4ac98e5e9422fe31427cbb1a613a58cba8d337c674918d10bb0bb564b697a18a498ae99156caf59d13)))
(br 98
(br 174
(k 8 13 0x28e5ec33a5e4cd0cd5d5770b9b620f319abd9d65d4b3b2a33e1a661ccd0bb8cb3ad75604604604be8cd62c62d950caafa5a4c4ace312bf8605a105793e5ed9505e9a6b58bf8bd9892bc654d348d9d0bf8bd9235ccbeb2a33e655a556c32a5dcc49815d4ed44c65c30e3b58118b684a10ed0e961dbf0f30d2b0e768cf33468465d8759d310af32e2ee5fd750cbb6aca8c5b4a2ee39e19e1bf5cc5fd9b73dc342c30c69abe32a3966fdcf65cd2b3a17d19ada8a13b559)
(k 8 16 0x1426c575050aead28acafa159694c3ada36abc859d792da604ac834d811312d2da8da19e1892845ec89ace8b85194e31259cc31e5302beaea30213e2d28983ac98942ca96721437c18b2f2c4a6219ec08b18738cf4c59528422e678e711313e42cdf04f9e61231bccf30d670a118675875afaba952fe8cd17d13e31232ad88b6ad2898625132faba8d297515e2d2beab236210aca97516912319b30eba9862ea57ada36a36a61ac6565670a50c727c18e4f9e62bc13eb485dd692bc1a4bbaea6199a6885ccb497908532ceb26234ab18186699952c65a4750bd3021d5a503685498627c5eb02302d28a528417a5a56d1a5604caafa8981131d66547d5f5a53a407d2056d0c36c42c648cbe8b1ad661ad21866c59503fad2bc85dcaf14a3ccd10d3604cd0bc9312fad885e4c35b45f59559dc1))
(br 186
(k 8 17 0x39c618df44c758af8ca90e32430cdf18e3025f86d4eb214186518b316719e5f94a5482c6619be0a12f26597a0fa564c910a2b20ae9be3aa26568618cf2949b0c30eb14a62c619677556d034c5509199e136698bf1463280d2428758ca5e45529c26ced0bc84db6a32986131684bc862c989796c43a4bcb422a8fa14236a1f4e91e562da5034d174c434d67069a2ec588bb4622e42d8710b5e41a462cbc9625383486589b1623298617932c62c9b3b56d2f442c34cbd89f17910a1b92156d42cbd065ada7682056d18b2da778d330c2f2798c30bc95e2cd0b294d106794e18f19eda9da19e61845ca396b2ee619533bc744cd82f5d169472595302336dc9795b454c5388b96215e2b43b866d7b075224ef1a52f433d6d30c30cd134d4907990b27c2046555b1b51a4c31e51876d4bd1b136abb89195b33c0af30c5e8fa09f2f426cc3216da8618c92b475574cd)
(k 8 15 0x524d30af0811662bcd333d17027c9d2ccd114e668899520b199e539620d35246e8a91a2568163325132a47556d3b41362a4dd09b1b51d644ca9030d0b3442ceb194931c31259d632f41beb39526eb1a1cf27cbd83bd7908d1dea483450b1310af2166457761c61c7910b11a45c57ced0af345ab0bd15f52442cd158db5634cd089b5611a2a4af2c61d652458cbd3a406f9d257cc358c579420ef2165786456d2eed5867ac61492b6b18af96d13a5e85e8c89422bed19956ac5dc58d490812f4af30c2bc42d6329c30c30c8595e15e59963344cd0759d21811495b46897730c30cbb97a48c7990b3340bd30c28d0b3359161c152322759312fc3451309d56414258cbd334ed694a5)))))
(br 122
(br 182
(br 157
(k 7 11 0x5e46f8e08618c92a5911c11671026182c4c32a432c668d52d65e8518be98d6acd127425c5d84babe32275844c61afe7385c4635671022d6c89866fb0e1910c7acec49463821beb3962335630324d11be0cb37c32c9939c56c2645acdf61cc37b41964c856456d6b30cdf1872fa68b3a17633a588b3861b3a518cd33c1ceb38b39862d667b120528f2618618d11711a2ac84face5d861c6f8c319ab896616756c9735599)
(k 8 15 0x9915a618d58264c32bd910478b30d529c569a62f24e86a8478be5a4af068b56bea261cf0d134c73d71695590d515a668bc85e4bd0b4af262cd175420430cd13357516324664c3546f8c70df34c2e2568d530d13091995354cd0d506695a39a654d52fa625132cc334136588cd1a55c4d515f34ae29891235d4beaf2a49670cf17d28e618cd98f34661d750c3986b3833c30e649768b8d1334332c4987066c40b8ad48295a92f575073afa6246cd9b2e2336c78618e761d670bd0cf186e28ad334b504c95e2d468857857966176ba8579360f25d4578d128ccf0e70ac932bc84cb0e6985d96f0689760ad2eccd2ce2c48f0baabe2be16247b3e4b86fd6f28c34cba84d99a18a5199e03bb7ecf8b999b0beb7ec38d61a2858b8a8e33c6756f2bcc348c5dc30ca3861a2e1775d4cf3345d4cd97d2c45cc665bf1a55f4cdab23366fd675ed43))
(br 190
(k 8 17 0x2b4b518633acf8b186792367d6719f51c34d1319909d3341922c59944c30c5e59959c57c478eb0a31d64f8899ce37d87073ace37c624cf19ab1a7608b90b336c58cdb3e3aa3a66898b5dd435d40e71bf1bf264d11a91a9264274bb8e7186132dfb3a33a56a2ea199566437c6197934c30cbc856a86b1833d175d434c73466d955d5475640d150d9919905ebc234ccca26c48618589cec38c399518714a35637cb16340c337c69a261ba39c6f96232aacb3256834ccf04d9866f8688ef12333c42c2ecbd8d333d6b16b37c3b667b12312c3b5e17730c28cd5a2e1be19f45cb51a267a860658d142c778d36bd955d549)
(k 8 14 0x2926a8b10a49aa5686a8d119e5285286a98952426eac9a21aa4eb5209d15a9b8529a950d9d1311970c366d592e2176b5828d316246cce89a1312c68246a198d31232e32cc6ab2ec892286ce8d486186796a5ed43117186564bc9d518936666cc39d54c5cd14335218698b3a2f97a1991866a8638cf1713547d0354678d348cbd86796aa182d65c4c3675370971a6a397a16239c5c4d5044cc7354bd08134cad2841312f58d59c2f62465d97956448cbda2e2e25a85e9a232a32a5ad5916b19d0c3315955c414e30d7135416b30d592f430cd14dc1770c32c5cd5c46883f8589de34cbb97aa38678b53361232f466c5e902618638c33541865e97751d310bd0d33244f85189b32a3bc654d333c7744d82744097a778568bb89b204449a6618c38679431de44829c8934cd5524cd)))
(br 174
(br 118
(k 8 15 0x1aa2da1bec398a1b10b519a16ac3826cc5305c51aa89abe26230c17732c304e2abe5a8ca8c16251306249b2be3323125ad8737d1335467417646b6a6555905649b15f5dc19646ada2daca9aa66835e5f4bc98744c61b1217744c564bb9d6bd8c48ceb52b68be9233365b4cd5d5490e715f1a55b4cb060a2628c314b69775d4c3033665497354c3066cc530d755645d43048d1751860cf234c1314af99a2ea0e211a60865d9b3125ecd2aea6295f3ad47062aea564af83ccafab2668a98cd62c18aac83a6afab2ba9860bb48c352c48c4995315530c55acbd8c482ea6f9aa1be374b56a41aa314ba93eac826c6298666abe89a6e19e2b259d7b04eaf60df19932d1357c2ce61dc55b42ccb3982334b517b15912a0df44cb319aaf8678b32da4d9aa17b6ac3055f19e19a304bf0afa2667c5f55919b59c5fb3211357c3041e57b2fc59c598a337d873153b)
(br 106
(br 157
(k 7 14 0x5f9231d215f15b27d2344c48cb5ace1a35b430579067abec5833cc15ed590c322659cac8e70c31965f86696a1593cc5985f98624d9b0c92b213eb597b4dc56cbc97b17b59c0f260889b3a56c678cdaceb6a465785dc6484d8c4b3e18ab3a462ee4995e57c0bb312918f359c48c57b3e4f85797ec385b4608ccae2182bc826cc15ed5918b1861e6b89872ce136bcb3e4b8136386618bb27c3057b56427c42c5dab289861cc359cdf)
(br 152
(k 7 13 0x246226332bb99b2d619b5dd751752f22f6d4999564c10bd8af99a919c50bdaea3a59b19b2ee57d5919b2f65d56b6742f62b22f674b36ceb2a19526c2ec63abe2be5ac5cd952ee6992a2260c744cc11d23162eedd9a6069b3ab699919b65d5909d15934c89b2aa98e09a90d30d35ac226e8af62263a2b5ada5e5b505edab5dd7534a2ea2d6898e965434c648c31265ad5f2a668587)
(k 8 13 0x25c32ed0aea09f30c1864d976608669a62d62beac8352c4a4609f2ea9189357cbb32a13630c1755bd0b1bc498a997f3562b26093e638618bd0a70ceb5267c8f48c2de91ab269a261a95acca8674c49a16a42559548c1935ccbf97948ccbab20d333ccd2bc33a5f8674baad61821de6386186494e69860ae60c930c7788b96b14e69b0e186af85d49b0af94e698af48d773342bc48c798cc97530c57b3a13624619a674a734c9504d97b33cbf89186f1262cc6f91a1a9634cc8ba9996bcce97930c1862f667b52142cc99a60ab21751bf5ec67d6d04f8d367d7748c6548596f08bb0e6f84d95e16d2bcc499530e4686f99f2de69ad611a24c5ecd32d6af8bd99319d1be2bc8d177664caab289a9219f25c0c35dc5b58b33457c2f4378c323c5fa26698d497f32a65c1de2f269aee6698b0ad8cd48d6d2bc17b5c4c308d18a608b686098a3bcaf0b337c2bc142619825c4d356547)))
(k 7 11 0x1a613b5eccf31242c5242f6ac99e2263ad470c109b33c5d8bf4eda505ecaf5648993b2f428eb69670bd3126543cc57a762bea384ed0b13661a260a389b6a4c332a7484099a5a87584f9861861824fab231213e3a432a74ab661846982a386686695926e5799e09d37c5f8cf18212607d3cc8d1865783cc3895e33e27409234843942579863049f4ec44c0469863895e9d85789ba2634d81057a76b685ec9199d2bd592f4c5)))
(br 182
(br 157
(k 7 12 0x2a5c515a1be344b38a990a0a937c67b3a0bf3742eccf1a24c86895a17a6094a0bf0bd275c50479672f4c119a5a8548bd02cccb2142cc408c13359916a08544c44d9d0a930430559694c508f19e2fc2fc44cbb15f21c668971a259823c5f8cf0c137cb35c4d5)
(k 8 15 0x26cc732a3142d4bd1021d61aa618304618cdb1a6a83059b0c133a2cd992955904f982312332304b50a5634674df8df215b519965413e919872be352166c39be6aa261875dccd832cbb136112639aa0f324630c6a936608b519933aca99a1870f0b3618691936ce8c495311f5dcb986191f66dd50bb11f32c5ac5bc5faee66c6796633632e33c5dd870c366d9d09f2ee54d1f26cbc99abaa920bf8a344cc11ab07597e32c598a318614aac9821866ab4a051a263ac6198217d44d890d492e6ab3217e314428d533439c658688bf17932c598c53ac3ac6294618a2a4c3177153146658cf03c881186cc8d1314cd5d5470e70eb28c2d40b533c68aea519861825d5591870b89aa2d58d2eab3879831cd516f1a22f57530c30c4d9631462eccf33543))
(k 7 12 0x1a20d12e24f9aa39c74d9b0c32f2a38b99960df27c658659d61975f4b99460c31764fa6e628b998b2f25dd7b0cf1d62e22be68986a185f5590e73122d654ccb9be898654e72a6758798c319e6681ce3a8a144c0e7186bd8ea2842e65ed955f42944a8df624eb2a431c678bb9871ce759630cdaf65cd5950d49))))))))
(br 195
(br 106
(br 105
(k 8 15 0x4aa3e23e538a997e1320755dcc72bc2fcba93d2867782843a4ad3bc579860b9aa6d38e731e4584f439d6d0e70f55e419d39cdf5a43d5411b4b88950a113623e66a2ec795d17424444c9e8b792a7a8b195b0f559d1f1535245d42b46eace4f45dd5d16753431c932bc2c48f8d4a920b396673a2622612a4f4b33d411cbd95ec78de126186778c298f0b3b1e30d712846fc29a638b3a2e2ee29a6391757445cb30d2aba4ab3a63caf095167093254bab0a1de5ccb3855b1eb89ea16f1de5591718617e63cb78de1775ec3795e27a498898cd15e24cb15256b0990c28c78deae257ace64459d6d3740c33747756c264588618e909b2c4775340a12fd4d2ea17e61aa61532fc5ad6757445c7a845caf2ba4a8c323535)
(br 111
(k 8 11 0x5342ce529660a19162cd8f58c3bc528b354c59ca48a1b3e13e9dad616616629ad98af59c136baaa69a8176b1a2e16673863c8b42c58d3b0a4a6a1368593b54c26a5acaf08b13556d3b30cbf0e71da1ce16628655936142858af63c18627c3795e3d416650cab0af42d8f5ac2cc56c9b2862e263cb597642d3b4f459cad8d985b55b63d1716711726d9b0e754c618c78bd95eb585f85093615e17e2bd8f1bc528c7ad6858b396b15e2d64d861ab614a5d90b4ed13)
(br 99
(k 8 15 0x2ba5348596d0ad2ba5ecc516b2f65dc4f55b74c5ac5ad0b44c3aeb595b2cec98a696b50c2ac54c85822ca15acbf1e630c19a6184d4c32acef10b2ce2f2a9822d855342856b1da9781d261a6a4f8bb92f0a69563cca514d12f5ad0b10b15b5dd3506197729a9a93e5785acd388996342c44d530a15dcbf1772bc54c768dd0ed314a68c287d0c294a6ea1631a77a5e18665cb693e49ae62c654c4981865e4714bcbba862c65b4599435ac30c6cc93049986b59de2d6166a9a6aa4897858d2f2ee8586cd2f0a13bc4faa609542c2ea5590b54c628a996f0af59d432c61692543bc629a2498284b39ba2b5850ef0c359c24d4318a18ab1ae2d08b896d1490ad29ac289eadadc8e09856742ec4bc9b16d314858559933bc2bd7b19327dc70af13e21661ace18d2169789f5cd6b05590b14d30ca9ace9a9ea22e58c0935c5634bd1f)
(k 8 17 0x2952f17e9d85f8a51dab99862de63c59d1f17e5985c5912d62925a9770b3126286276b598613b30cc50b58738a55ccc79160e64aa16b18b38951352922cec7916798c89de27c1ba42cbb83583593e5dc5c50b5ac5aca72b6618e71672b65acf30c329a15d42ca4ad6378b8842ce7534bb8899b95ac2d656c6f3cc534b5971295a116321629aad8a50a49e6b5b1e16b2b6748b10ab1865ad6709515b59cf30adafe2fea697e9aaf65783b92f06912f25d3b0992d67a8668a48b394d4d44bc9aad6458d12bc3145788f24c24c14a629352bc0712bd6b1914d53b04499a7a93e2da0af24d0b1b331e5dcc516d04aac64993612f26c629da2ce5ccae8b989356d3511f1352bd4339cbb))))
(br 118
(br 111
(k 7 13 0xff2349d96639c15329ce73142344ec23473ab65aca998a4d89d8c51912a4bd94930c13b234ff13b30cbb08996304daf64c9ce282528ab0ad9ce4ecc309ab0263ca493b54cbf08bb3654c17e458bb4ec5589f056cad4ec4ed8130ca314918631eb58ab28227c1865f9ce29250c30c4f98a17e7398f54d7509b2762340ee548cb9812842ec2a4c117b1765b4ad2b69d98615a136618b51432ec186e798273854d491490a12f661ad6136c78e727d3d)
(k 8 15 0x1631d62c66297e0a158c758608b78ff2849792e27cc30b393e2c6142a69674bcbb0c8a3e4bc30c4bd1f59c6440e261ace28c9eb02524c708f0b31775b44f8fe0ad953294c1166186b184f8ba1664294d26c03ad1f6d49eaf6166b69822148d1790bb08531d671711672e240aea56c2cd5d059982b194d314cd0ff0ff2fc28d2f0f31d64f8638b198614a58cbf1d62262fcbb24c4bc6bd7b26a5b433451a865e54908d1264d461823ccd0c52fc979d617611e618bf58d3b0599d61634bcc70c52f65bc28d672c65fa3e68844ceb16d2fc2fe1025f9d603c94eb1a5e59c0ad362dc89b58cad82e89f59c372b3a9a5d84bc204bf54c4d5670c356d75314e7))
(br 115
(br 122
(k 7 13 0x22623e2bd670899676746742eafa0f21022e8b12b454d2f069ace54d7518f2fa1a62bd6725ea698a0d632e5d4b195b28654c32eb3822c8d56ca9a266285996a6f8ad8a687d15a26a469622a425e29a588e617d2b45e54d5ecc509786b2042a4b11325a8578ada264f4d330c174568b392a4f422cb12ec2ac31eb697d042b1a46a26254d1)
(br 98
(br 166
(k 7 13 0x2c60ff6b42fd7d07d16730da10af06ad67684c30795e4751850c30b32bd672357b1d22f22fa4d5a72c4116578bf1760bf0f25484d5531634bcb3942618368578ea558b39631674d4b1057ace06d22d2f234730df1732ec9f0a996309b2ccdf0e934c5dcae8a926a5d8588bf3ac5d)
(k 8 15 0x979850df56c345791630adaea1be5885a57b674b1b2a2b625e6156313e13b2ee63c10297ac6b49851975c57b6b412f5a57b1692d4bc8d11132ceb891a1fe2042f2458791532c6368a926c5d2b43a46986f8e930c34c5f869b4e1be5a97b2fe8986f90b5d41bb2bd7b08d17b30c698dca266f8d98d317b3664d4c32ed670c30bc9865d8589bea18ad8791ad3822e8254b504a96a468ad6c42ec2ee2e926608609621022f23b97f3a5635f4674674bf0579826745f4ce97eb3869d5b44c5f56315b5d56d0609635fc2d45f57f182898a985cc6fb5a54cbf33ece815e3cd9d684cd8684c14d4beace0ba0ee2c6bfafa15a174beb2a0690af2046f9536a5353a55d))
(k 4 7 0x74830d7d4f426aa989a98626a5997e344b5)))
(br 121
(k 8 15 0x15e14d2c430d6708d0bf146568be8b10c7ab6b3a9a578488af2f22e6a698f5d41263788b186093116b98408ad2fa1022c54d2bcc73a4c505585691608b2ac8111f2c4619a60b322c5a847962294294a498627ceb14931c08127c61869314a182055b0815750b08911e2b4a48618b591a2c45348945cd32bccd02349d9495b42cc63a8629211a8f9a66684991f0a5214b50bf04fae634c9308d29a4ec4f90a1d634d1f314d10a518619115d44c8d13e28616747cadaf62d65b4a1b4a4d44519d26a5eca18c563c56c15d234c5316b38e225e30c668b1534af02fa4ba3e668bf09313219a468264932d65895e292619a60bbb4a5fcbdab62b6b99712a617e30c5789f0ad986574cd6ec33ac7953186c88b98c895ea68ad8bf44c54d2f3acdd)
(br 127
(br 110
(k 8 17 0x898b796728c23e2950b18a10b294a358c0ad916bd8534b98a6b3ab38b11d29a83898a578a483a49718ab98af58cc308989b42c59c16ab38a50a15cd0b24c18aa084ca165185f9671465cc9f17317d1bf167504bb90b25eb98e622c5c57b025493106b392f1353a59319b0f5504858a0916898a08b3a16519560c0b82614b88a68a695a7a8a689eb025cc9342c3a40f2d997359d3530cc70af13b42c0b11026295d44c9b15627a07316722d812c65094903a53522caf30c31c578c528cdf16319d5b424d352f625e628b7862ac65182bcb7b3a524c30a6963644644c35cceb)
(k 8 16 0xbe8fa07d2ac40aba6285a97329a9a8558c3136568518409862d42b6162b1af630ceb0c514a23442ada0b39765585ccaf1464f8bb8528812bcc342c0a714a3185389f20d730bb833a9a31cb8ae61775745dc6b54d56caf1772f25ad4908f29a5bc2d6534af56cf530c519de6681262ed13169534ba85d8c359c294ae824caf5344297e1562349531459c4692f16629a58cc317d2da17646a267a8bb8478638eb294c50bd976468ef057ae60c6304bb0bb2cc9f17914d11a7a85d8bb95e628b588d2daa4986669a210b15e4d44296a14d30c16b204e919d2c45195e6282f64d45485d98a61866d9726a5ec2644695e598a359c15ecdade0a930c30c8d033a4591a2b4c32c49eab6162b19ea0a116628cc50c51467ab1e2b658d490d104093658c29458966628a34ecdf))
(br 133
(br 111
(k 7 13 0xbe93509b0c33a45185289f59c1bd130b88b3a6a619626e85acbe91629a6189f14a62837462a2617e0c52b4b126c20c205132958f0bf0911a72a658c9b31458cbb15618a4f85a86855b14359c205631a713d27d7d3744d4d398a618be889ace18a519531912ce3a5632953b04d8ebafab18c996718f58ca50dd26455a3e0a68de6284ed5b2c66357d04f98ab58ab05f4c790258cc529a58817556cc30e93264f98a9a85895b1d244c51963294af)
(k 8 15 0xbb04094d173574af0be95e519862a65281325348125c18a9d97e0931eab397325e14227c812ec3d45d8a35bcdd0568ea29a5cc810c114d204b78ad8388ad59cb993e16f2e64bca116f17d4bcf51262ce3351f2ac28415689ae647c993742b6be8b8ad6588518beac622629a97ae60c359d8108529a5acc091f3345794a63829428c8105dd6b574af15d2d65bcdd0930812bc9dac6619d20cd59c45cbbade0be99a8f8f51fc47c6f02f99a44d8f11718a14218f45d1f14e668912c445c314a706f2ac5695e1ba3d4990369320a15ccc519a17322c5cc932b45ad6f0bb98a1023157d14d4d43144684699ab595e175224c89a72d6226334628a92bcf530cd3))
(br 97
(br 122
(k 8 16 0x34425ea698a1521126995a1d356c9e8ada265d4535432c61be375670de2b665d3b06eace97afa14d06eb22b395a15a59c29abd9bac286b4ad5c438ab88a699d5e4cd0ad0bd99ad68a9a9aba83343bd7722613d3bcd2ba65e55b14d58c9783752f59c37d3b5f40ef54c97b2e2a6358a994ed990211a3743756d0a33145d4ef0779466992613d19a4785484799a31caf0479125ec5389f07525e568a918a15e589de15e31c4f9ba09f3bc628a911a264d101d4ad10230a2b48d08b264a68a9aea588ba8b89329e9beb58478dd0df1ba35a689910af0a12ce6e932518322459ba08d0dd1326face6459d04595e16b6c4df1916054d2c535)
(br 157
(k 7 10 0x5d95e2342ec9b3349a8358bb1d20af3a56331411a314cd26a758978978b384bd73694bb27c4d4ad97e0bf0bb4bc9758c0991a54d5bf17b1bc8b14318ab18b982d65dace9a93e579ba16b18abd846ada2da5ad351710b127ab596950c1621d25a8c54d431481074ace44c2b4b10e958ca52ec34eb68e1ad62fa5b53556cdf)
(br 164
(k 7 11 0x2d60faa19d25a88d1751d2528a98bc8bbac62ee54ca56cc69c0bbaf2e99deadafa1a61a62f665577162578c70af69431c57ac6b599a1a650c1972c656cdf2c59f17e1829e89a9530529be26c4984998e14a578408a51364fad67482bda54bcdd)
(k 8 16 0x5acad0e926a59d732fc3225cd3527c979ba0dd4bcc082c4ef2e634e34e5dd732fcd33141a1534c50932b42ee62afa15d31418a589be0b13146395ab58a685994d162be99a1711de6694a14314a6f89f18a6e84f8b39ba64435ab395d2d53505296b15314d2045356b3bccd0ad1b32d627d4d3142f63152f13527cdd5cca100aa749912de08d5ad674d459d4337456cb38265355aca50a6ad6668bd8534469352bae8ad602ed6719a3989f1d2b5b7e66cc5050cc55352f0c8877ad6a6866a86bb8628b50c75ac34ca19ba4bc5743bd5b5dc3742d66eace2ba5aa6ac0828634c3a489b7e6e858aee34a2d25754d3356b062ac62ceb5b6618a5ac50c294a698a66a5e18a2b61623a56b375355ccaf))))
(k 6 10 0x15e2c644c5342644d54d374af09b2b405d47cb18ef63c534af334d318e05998a7a8314f50f5604a4ad605098a4d8558a33d41bcaf63c56cb5834cdd1eab3a6a0a1314598629462d618cbb294df))))))))
(br 177
(br 185
(br 118
(k 8 14 0x3ac6585d9ce25e61834ebd916678354cf0cd5b4b30ba99e2ce6182ea599a23045f85f98673828d915dc344638cf4bca908f90e14d2ea678bb96619e658a697513b344c328c2cc498549865f8d693b18616f30c614cf4bc47ce722c39c10ed19fe33e978dd0ff1b31a2cfaee196b79760618459962786197b3452f0bb1421d64285d9ce1ce2845d56d30c6e9fe0ba9ce354b31462fd1f25c1ec5fc2ed2f0a50cb3fca324c2144988b33cc73140a94bca317614e21ceb087176738d68810409425d8314a334428ca916f1465dc459661465dcc733c06eb3e5da5e19e146cfaee0d11673fc932ee6396f30d43)
(br 106
(k 7 11 0x97af669c29a638c342c2f697ae202fc9318663a16bb84bcc70cf2ec15e979860d131425eca863a3e858b391f34cb6926d9828262943057b2a859162cc5b4d11a6c78978c70c53446989784bcc742c7386290b18e618a69a734c5ecd165425e46af232a69c6957757559)
(br 98
(k 8 14 0xbf34c578a51960e94ec1d26c46895ebb85784b8bf2f66884b9ba979862fa1164ecbbaba0c15ec6557529a32ca717516d5f54105d57d17422c5990218e4996a2da534be8af344654b88b68d11ba1525188b1a6be97715d2e229a68ab26186685994e14d2ee519a2504116519865299e16a0b55d42bc7d3ac528ba8dd29c5dcd1074866aea758578bf2ee689860770d61ec578ba94e5982545496a11aae94128c14c5185794e5b4cb0bb8e92ea57986679fe17769cca864d775643a425c578eb2c44bc5898215e33e6085d8af3a5770e947cbaafa10250447cbcafa5742ecc30b31a66885997b2bcad0c78a9504c28549c130aca82bd775745f4d153453464d755b4e7)
(k 8 15 0x1ce216216a685f57950c3fc5d4a1afa5a8a0ada6782a4e7097952618738a712f30c8d0bd94618f28d4333cd105696f30cd306092f29abd8b392f12f304b698617d2de618cf08b14e3fc4bc33d7712f5c4c35e5430608ac8cfafa618b15dcd308111a2b41d22b48118e50831c408b897d5e4116c99a7574a133c30c4696a1865382b4810cf22cb10c317d5e4ca94a8599a2ee2fcbf96f08d0a9504574a09a61a66199e32a195344c30be986a1a5e1771622cea095230cb685c4be986a19fe14a2ec6788f98e19634c33c5389931d950cf1a62ce63a820cd33cacaba30a33c204bf02eca133c9788b0b515a5f8c75f431cb38a13fcac87fb2a0c768cca985294c342cdd))))
(br 180
(br 115
(k 8 16 0x18f37c65cbb98f12f0d997f37cb132cbd8d106b4c7b62b3b7a1ad6cc35a97af6ca81366f9022a45d1b318250c59c62cc999f4bd791ad23e59c6082bd6712abb86e567226568bc962d8867c61b621a256afe16750c356bf98f2ced997b5d57d089b1e5d45f4baaceb6862cb6afa32e684ca98f59d4d314234a98628d31a2c786892a16a2e8d8a7a2fa30c67c54a9a12a569627a859c9e82c51728235a345675b45359f326c78b68bd96d63c6895a1176b44a8499a2d08c7995564d5)
(br 106
(k 7 13 0x16d16b1954bd8512f5c4688988578b30af05797e25c8b42cdf1761532166f8af0af5acd30af24c2e2ca9412d6344cb63c2bc15e63c8333c45cdf0ad1bc4b8b595930c42c67c4a99e0a159cc334cf504d8952ec688cb0c515a5f8df0d118f37c9719530d3b)
(k 8 15 0x17e1ba2b46284b99a7f83d49706295e31e658c7a3e85863cc14ecdf0dd17e8b88f9170a69ba2b435a8b8af3358f18f216bb8c7aa619a45d6b34c47c0d13d54d14d195366d59b9375670d364c2b2d69771712b27a8bfad66686c5953266453b02d4468a73346585889508d334689ea179334609362861a2a69ba4184d826cb69466683498a5f853866a2e6cc505770a68cd654d886e96710b62d17282c785dcf55acd367c63c7a8ba96d11a6284098f3353133c2ea4bc4bc9731456842d67142314dd05fcc11432b4dd18a9d82fccb13b2bccd17519a2b42ce25ccb314185204cb375b917727a0cd6b434c28c8d344548549912c54d0a935a2c467cc5afaba8b68d30da2a4ad3d4c3)))
(br 160
(k 8 15 0x16d16d33c45cd316a3146a81527f8c7a1621661ace35612e9785199e12e0de67ace2da2e2b3b1e167534c78a6afa34cb13142fa2ce5b54d2e216d6b5753146884097118f5b4ad3b463c698c5354cb167067afa65cb88be9975e4c5014a2b5c159d7d2f28586f97f1672fd6d4ec32c618ad08d1ba32cb11752ce3445a99e2ce6a825ca30ad17d534b104bada6a8a696d1466798a12f2ce162ba99e167374c342c1aa146beace2fabb84a99e0c533d8f34cf517d01b4b1136748d0aea0bab68c58a92ea10b5f56717d058afad38548b10a932d8f5b54d059d7d2fea684d9d2ae98a0589d2262ba8beaba6292a2da32a32c22d7d15e2ec12e658ea1791b4548ba10225cb13143a45f4b10930ba478af34cad05d4c597f2bad698a2ee2c485afa2eab696a0932ba628d30cf97519f6a4b38d15b58f35430c2fe568bf8cf2a56d1712f25b42b57d1711a2ba8438cba2609b5f52f0d15d4970692ecc53b4e7)
(br 190
(br 115
(k 8 16 0xc7995067a86d88bf94d2ea2262bd1717f6acae8305ab5e462c6f82ed2f18b30d171cd0bb2262bd1763c4bc6dd9335ebc859def35e15ac7b2a2f2cfb7234212f2f2d0b3e316c78534bab1e7583a4695fcb69360bf2b46552f07f95ab382f64da2e16721cdf1a2ba8568b53a51f0c799f59c564704d2b623a5850bf0af6cd7f0caace362cf8e95e57718f32a04b8da748ad5e46a57529a0d9b0a5fcdf3521022b45ab8233e50cc59861856e5796c4b13142b430c69862c2a52f1626198ad88bf92f23e11a578bb0b533d170d89750b69025694d2c42e8ada266f8578b52260974bc8d12a689ea23e344618569522fe60837c679525d42ec538cf30437cad5ec0c129a5d5a15fcc5875b1e18564c6dd8b0989d66cd8f33e59db905992e2ea75a3e5b46e46e56718b30a9791f5ec2fc564ba9d6bb98a18f29c5d85099e10e6fa8615a0c3196438bf37c25e5485495a6c42a5753145b4b526ced)
(br 133
(k 8 15 0xa517623e2941362b4c98c994a5d51f1930b15d4d8b1e629be2ea2c4c711f34c5e447c2a434c81314df0c12d4cb031d2f0ad5bc9d8bf3746c4df06291e6983a5772bc1be25e37ca315e409966186189b14e28c29c2c48b06593634caf1461160d236881284c501bccb23e629520d33148d06ea3e4ec9511f0df4eca51170619165753b1b12ea8f99a10e10241841aea31e5b4c12d42bc2bc63ca31bc174508cd0af2c45d45d5172f2519061426982e25a8cd5d4953d4cf)
(br 97
(k 7 13 0x67a5e0a92bd770a69756e45dcd584b96f4bc6f3146acb7ada12e344d280c733d2f1af5dc2c56f20c1a23346eb3e4ba8613629cbb89789745cb5af62fe5ac5fd4d5b41521465bcad19a3457734cf519105db5e67c3749750c176d3833ed8b5e2bc6f86892ea1ace2f61762bdaf17ebb87498a5b41822fd6d5fd3b)
(k 8 14 0x1ad05da5e37d3b04d93b37c638bd8629a531d2f47c4ed7709b1854bc5fc29a10ec28438b24ba5e5acbb98a659da18225c63c9d91f1ea4c8549772945acb10ad0a51261da11f1eabf9a24ba5e176166d691a0c724c63ca55dc2fc5d45997b25cb13142de5dc25c57b1e758a312f2ee2c4c750c25c2b5ad0b12fd6d3fc50c5a85a8a19824696d17535e6281064db821542646094d2345356d152314b104d9465f87a837423e6f8af3158f2c4d30a695e28c5acd795d1af6149b0988d6b3e5d8d119f28c57a862a418e5998a13b13614a549465f823e4d98a334334a71793d44c95d34d7709d8cf94617611a578d198526d7b20c314bf4bccf))))
(br 105
(k 7 12 0x18f0588af19ac78f533c2ee564cd13214d2bc5d4a699ac7a2e0a163cc591f0564589666790b37c33d790ba8a115a2ce57b1e8b8bc98f24cd505195b2eabb8d8ace15aac98609b2b4d8979026cb117609715ac79592ce599be5e426c508ad45c4f495354e7)
(br 133
(k 7 14 0x534d88952f2678468ff0df1955d58f2da5a8658df2b45282766f84c96a678a699532c04b94a6551f264c713b23e5f8a682ce7aa9ac297732a32ab89866e816d15a4d8bf37c578b3976c78c794a2b22947386c4af19ec7828463cad39c9d9be1a13d42e29dab26191616a5e430cbc9ea0a53751f31c45c953542545285e4cf22c3547f8c794a5a867a2e29a3d42953b30ccd)
(br 161
(k 7 12 0x33419e6eae20a53346eaee1766a8688dd19a0ed1aa678d119a598eb0ed1be0af33d171aa24cbb63c3345d85a8bb1792bccf17915e6a8679be9d837c5799e0ad2ec2cc9717922e3444a95e6a9ce2b25e459d712ee2ea7386bd716acc3)
(k 8 15 0x1da0dd2ec20ca333c2647f8e70e70814bced0e7534cb14d3340992eccf1ce1ce598ad34413b22ccb1be1ce1222bc52a5e1ce3454d12f25cbb05694d39cbb8cf2ccd513b0bb45c7f88b99334e67833d4d13b354d10ad1aa0bb35432cad1a2d3835567534e75b45c4a68659775ec2cea688b8355b9564bbaf62dab88bd9a27a812e6a8ad5ec5ec569a29d9861aa334768102509dabb97905699563cbb9ce0bb63c5f99f18f5d463d7f17547c354e745c2c46e8254bb1966a87698e2f22946e8ed33d2f1a32f29d812e638bf45c54c35466b1e678cf822cd516ac79ce4ed6d0811ce04ba5e5dd7b3d45fd3b30c9b0bb9fe0df1967f9ea1322c459c534bb0bf28ccf374234654b50cb53432a6595a738a68ba96a2b4c311f0438bf39cd11762a6638bb8e733c2fc6794215a5d4c30bd95a5b53b3b4a9))))))))
(br 105
(br 183
(br 106
(k 8 16 0xbb8f519a0951bc9a93626a6182bd8f2a631e31e8fa2e2e2bc8a3986b385e58f56c23464d710df4d469c955642bab58c8ab21be5e437caf1bd5ac2bc2856745d8f15319351cbc8b8ad6254f501bc8722c51d5d32d69033caf09ea92b58668da5384d8cf37c13644ca70ad2926183793513d5acaf31c33421c54cac971734565353d4634bd844b1e5e549135292988a39964583351f1472f65794945c5ac5ec9a95e5642bc9a9421964d5ab057ab2a4aba0f51712eaa48af5ac45c57a8e29245c578de2d62f6ac96929c4c99513518d5255d2559b0e914706e90e2bd8f2bab3856aea196b5a822f2057b5ac29790c35a430d6d51c575350ce86748d6b5952f22163366795318669d5d56573)
(br 121
(k 7 10 0x2fc4d85389b2c42825749b0ab1626598a15626432cb12b461812a4b8568fe55823cab15a32c8b159292102bc865ad6588a4865956102569a22d66199a0a09ba4f4469322c404795a6196b2ba4099a19e2c4469521621673a440aba3342f64095a08159c8d314af)
(br 103
(k 8 14 0x5f4ae94230c6746748d2bc5c4285791ad0816745dd7d03492a204af45cae85888d03492a579532ba2fa5757329c1825d4ce94220451cbe8af5ccc31590b6aee2c57d0bdab22f6b591aa499a1863a44288b8df16257456438986081116619d211610a8b89533416b2fa5646d30c5886912a4c86190e508b39472b25ac3a4b119b15d254b593218e6185ac895041bece9432d621428499234af374214628b58ba33a3148d12a1865d411a61b6208d2fab594e11a20579334186ac967264f5)
(k 8 14 0x8f9361596745697519115963d1f3345ad491951323343744c91a314af08b8c544c31e6e86eab25ac5696218a578569413d45c4c795d0a12c4b582ac2ac9747c2c4af45ccd0349733747a9328582b2b89730695f47056b1472044699a34e51cb98675814d4409ba2f634e51d733143745d5471472b46756b26a1122ee568ea1ba4685686757d5ec5ed6b11a6295e1352b26e8d396b3341d256411a609ab1d228cba99ad386ead61622d6bd8b597722e4495abea92159674628cd15217d674ac94734e33ab591a1a24c837851d6714654c811a756428c8d0a38d398eb395917728d7d11319ab595a11231454c5f4a32b5753d4c3))))
(br 207
(br 163
(k 8 16 0xad08b0ee5080d24a9772826784c94d2c41624a8d15ac6195e0a93265acaf19643857a266e8468439e62c415a4894d39c10233cdf0e729c66c58a2e2f66895e15215a5345357b39c39c39c6057b534a10bf2f669c534e76ac204234732f62f6c095e6198a0c7858a3e679160ad47cd118f16d2c41828f91a8b8348af30ccd02d64c819a4599ea69752844798614d1a2618992bc30c30cc50c3334689561be5484795a1860c30ad505672b2628a69a2739ea1692bc162578cd47c5d4c888bad2504ae96b2541793358f06f96b2f25086689a91e558ad3d421ccb22cd5)
(br 179
(br 102
(k 7 12 0xaf5dc5dd950af19eb99021773d45c4162678f31864097d22d790bd95e14232c8b12ab58678c30c356430d6b57433c2fa204c8b3a578644af05a4c897d2848133d8f06d19d16d63c812b217533d7d47d170408f530c25c658c32acd1)
(k 8 15 0x39c49847a260fe588ab19e0df2047989316229a678534ab45c2d68b91a57823ce715e3cc2bc2a46f8a3174cf1621ce468cb21c5f409a90e25cb137ce70d3b02498498d9b4e5ed73039a9a2342faa684091abd80e624c815dcad2bcc33140a137cb10cf0cf5aca08b59be34414225454899282678a68932c5172bc1622e65697e2ba11621c3881b5171351dcdf604a105f5352b2ce8c7099344af30cdd0cb2e608b2ba2fca130c574951352d61426191712a488b5a26135264618932d62d65049502c44ab229aa2e579aa15610b2ac22ce75e42d65589933c23c1aa679423145486395a11a2b4638bb9525798619e2d6618628a91592b4e737c2ec578d517d10b63c25422cc539cb59561aa314cf0810ad37462986a082348f0951527396b344f5))
(br 173
(k 7 15 0x5650b0ad1693365049b39c6cc4c86e8c537c5359b0dd5041b33366f98a3441692044589926cad39c33c930bd9be09b37ccf0ac8cf22d7908b24cd50738f55042b4af16d264bca16c784d8cd31e344f30cf1362bc1366796215e4986a9563cd6b1862d61aa06eae66a86e91a5087788f0752bcad13d15a28cf519b1020e62fd73314c30509ba14257819e5095e1364a8b99866a8509793d4990811592d6b999a15e28c28c9311f186558e734577)
(k 8 14 0x932fa1e62f2678b499b1aa8b8bb986b685e468b1e15e32258a2e30c0af524c30a30c799a374cf2d28b828cc315e68aeeac85ccd5089292162bd97333c3344a9562fa5ccc08cb3cc604574beb3a05f9babe8f5081335491c132a0be398334af1d244ae66187a8c51525754119d2e63547a93218615e668438cd2acd10cd0c5116524314f50a4916668a90cea924a8668a92bccf07a9351965c4a49162bc24c6792a6a86585395e79b1e2d22162162f2bb99e2c58116963c66c58a921692bcd545d6b))))
(br 201
(br 106
(k 7 12 0xb4af25ac51d4113d2b20955acaea8e14ec79172bc2ba28e8b84cad657b5e066aceb991717331c644bd95e19a21c254af51c17b5aca395eae99e05e5475a4b994e5745a5172d677812a499475040bb166c8ace3351709328eaea3e0f559c4f4b38b896b44d8f1673229a8738679ea2f6c7ab218b2cc2c4af51cdf)
(k 8 15 0x8723e5dc2b66f8a09ea3358f062ad65781472bc24d1f374628524acaa659cc79472d6669628b85797d09b57443837d8f2922ce0990e24a91a13212aac8e91a445c6f9470a95acb1074895225412bc282b38c7a8e5cc8737462c0b3204a32cebb8c7840a3e524b991612a45cbbaba28e2eabd8429125785795317915eac95d2d65399a31e59c335790c516b334a708d1426f8992827a99e08f314314cf1670dd29c2d657495264af09b15e5682c51f0bca8e458af08b5ac22d5d1a2669e60872262545782824c8af59c6f8408beaf2265592b4f518f2ee0748eb63c37d1315ead9475f4282baada18f50432a5e48bb3a468af59c058aa66f93659c2faac9ea31e23d130d12bcad15b0af51c2bd6709b44d5d314e7))
(br 189
(br 179
(k 7 13 0x1aa16b3d46cc8b99a679130ad2e63346a831c31d7319a354628f5284cf1ce618a396b0458772266e8a39ea17d15a61962c088999636615a618f539cdf0c50bea2e574bb8d13345e4f547c19e26419ea6b7e7982bad79ce6fc37e6545655d5341ba6f866ababe99ecd8ca8d9862c7a98635473b7ea6a8e39e0d1535bf19b57577062a9a18a4684d4be89a9aace9ba1ce354ad14719e15a618b11aa66a2e19d5dcdf8679bf66c675af5acaf)
(k 8 14 0xac96b0ad47d1717922e5ada7015ac8a2eac8524d794219e668335492eabead614d45c6756b5a4604a4ababb89e867aea3025e43359153462c6886f9562ee2bd172f23525e56b564b4839cd15cd8f1b3216136798d98991b319d1567390b37c39cd163ccb8c306fcaf39e6182bcc898639cd15dd5b0569be1aa8b8d119530c335790b119e1733346e8f530da719b57433c5cc5685ccc3374668779aa50850b1e32c0df314c339c33c668d18bc99e37cc33d46fcbe8749ba3d40bf6fc5198639cad0acb0a3a4ae9aa1ba354b115d334af53427ac08f55ad47))
(k 6 11 0x18a1752845486295e2fcc351c2b662b1e1753146e85199a2657702fca1314578a69ce5884c8bb8a31628f8315472bc18a334d163cf3)))))
(br 87
(br 117
(k 8 17 0x20c27c31932132498ca8df2c4a18c50831825cc6291a2b65280c524d9356cae9432d42a44d4b515b16a3e8bf86fd7b32e2f65757f14756cbba9a33ab785d56909756c51ccd9775347d05bd7532d7331429a65832c97977674196aca9a628c10a31624bcb52345341d23eab65b44694a15b29a2fd772b250c2b2ce9435bc50c5354713e468a398a6e98615b2e6a6846aba1825045886298627c13eae94326418aae9526e8608c525430ca50ae98a1166e96a79851cf502a54d3d4d10ada9a2261865754d32abd830d69040ad22eaadaf628eae8fa2b65742056d2d42d42d5471471475ed2f1770a6b2abdab214716a5ed135748d314e7)
(br 183
(br 185
(k 7 16 0x2ce294d68cd9bf2ba9a86456d2f615d6b435aae9676fc2b6df828d4359cc30ceb566c4c9b36282ba9fe0dd4d4bd8bca865b4f30ad9d22ba334cf37e85afa0ca9fe0c319ecbafab3a5e0335915e4a08b50cd5d4cf1ba1ba68828cb399e6582ed5b2ce5d4ff16726a6a810266af279b1e1aa0ef6b4cd2fa374b6a8e2164d4bc8d106199a344beaf619e19edfaba0469aaca95d135344574dd32d59)
(br 205
(br 121
(k 7 12 0x408ac95d32c12a2cc379aa12a6e8be8beace2921135ad9d5748d1672a459cbc8ceaba62af61d215d2b2598bd92a2ba459aa19556456c812d6574cd42c3145744099a15238aae9ba3556d05b57f3544681e422c87191254c7ace1165f4ae9d256430ca337535)
(k 8 16 0x59c6f08d20ccf2d645c1a43347b0cf23459ca53fc322ac8bf1962ba6aa161591d22a5a508d0d128cae8468689462fcdd1676ad351912ce2ea5fcc5b9e1ba3182d57d33a2b266866aba06f3545f8cd2b50b07f99a2ce67459d7d2ba3a53565c604ba8c8b3ab68a91750b38de21c4b99662b860bea2eb38bf8deab233ab39fe27ab58c895916b4f4b386895625c26ace97ee9af66181a46a88d33c33c9914a21c2ce679fe42c18e18e6a9560d52cc3ee6bcb3b7abd99e418418cf0cf2c44d4d52166586783484091a292ae8b11792ba7faf61ba2c5350ff0c52ba524cf1170cf3147f956b6852440862aba678df42ca364c37c26c2c46e9521966286e95d14a334334b15ec3748d3fc3743445a8cb3145498618631eb68ae8ae996629aa16b065b2aac8a535406591a4098a6f8cd42d13))
(br 160
(k 5 7 0x3546e8688dd22459c5b4c32d42dab39962da1966290b1aac9885859cdd5b4f3)
(br 190
(k 8 14 0x16b0ceaf61a26ed6b2ea32e33e5d56b1bf2d6bdb866187f897af618ab585ecdf2d685a262f65ac5ec4d4dd2fc314b6b865d4f301fe6f9624bd671bb2f66bcc319f5ad4316b64c37c7986186099e6588b8df1a2c78608c316218f314e93740dd0b32358f292608a4aea1627496a14930c14a6e9e65685d4569862ea59ccf0b50dd2b48d1627ab7a0628cd2cc7b1770d897551c8b862a5e4b8d7a8616750c979062ce5d4a383d5b1191674bdb7e45c2ce62a5ee19862ba8586fd671bf6bc59cd789730c4d48597b574f317b0c53bcb690b2fdab)
(k 8 15 0x1aa6199d56430c63c468caab26a95a0d537d3d06f917186345590f30c359c565934d4a19ba2b230c564ce91a344cd11708d5e4a3ada07a99d30c858f3326ac85ec519861865faee0f36758f56c226226b58898c50c5334ab1660cd20c37cab234a19fe2b251cbb96b0ff0cab3a6896b3145acb519515a304cd17b116314b5943374c314316d19d30cdf42c2345ed952d6286619e604198f2da4696a08d59cc50c3106588ac95d27a2d5af0ce91a714dd085334146628519931c4429432ac2ba6689516a6099e2ee0b31ab30d7b2da3bd4718b3265ed5904f59d2b22c5bd37263d6b35569)))))
(br 111
(br 189
(br 190
(k 6 10 0x2b2186a387394d56c146558469ce47d670dd17e18a518baa268b82d5751750e759cc565428c322a6b7e286315591b33360d1372a6b7eb38a696715b67595784604c9aba1bd0cf66cdface1bd2ea618b351d6b)
(k 8 14 0x63dbf0dd0ff19e19d45db328ea686eb2ab389e84695a0c3234dd1b328e3454d13d1baa1ab22ce3668b85351305f8e7534c36fc135374ba9862b4c9a8e0e744d8f56c30c6055d05999314662ab22b237abfa7632a1133545686197529a629ce0d62cc519133d433d3b04699e3559d23eb386a85fce90b159c525591475d4c30e964c42d135ac33c588de86e99eb3833cdd56408333cab0cf30d6b50d9b1170dd50ccd8bfa7634250c6f1592b6d98534b118639c811432b67f89d91363c28c28c5346296261a8e35a53432ea698a3360ea738c3147354ad27aba81472054d314147534c51d4314b10518b13148d16b147534f50ae91a6e8a39bf16b0ef30c5894317cd51130a6ace51dc316b50d9708993e1aa468a38bb13b44ce706f30cad6f569))
(k 8 15 0x62ab6bf96722e1feb58458a535427659c8139c08b56d8f42d1301de2a4ab26ab599b5fc9d8548b58a307d1623985f8dd14d2c48b31456d3551c16b1027a8beb3a2a56d09708d16d534b11b32fc25cdd3143725a8a68dd08d674b6b222d60ce9166e8b56cc5f8a35f53559cc30d50e630c33c1aa688a92ac22e618204b11aa55976b3a860b6b3617d39ccd8779562da41ab626abab1e1625ad9715b4ec336629690a356d7f2861d22ac58867946a386786ccc539c6a8ac8ff1ce51d910ff0a3314314a950433d6b0598ab1469a85986794647d6d0ab50d9b59d93))
(br 189
(br 174
(k 8 13 0x898c0ace1fec98c99e60c53a4565932ce678d5a9a14d314e70d0b3a1811e644d7f06bd3d6757733e32642c5997f5256b0d0a9a1863fc29a6299e5e59d0798b314d6fcc516a738234378eaab267935355670e71812f21856054d30c302678e764d4766c1827143cd9d0cd9771e66283fd9d3754d59c59cd502cda16753b0b319f3cc15a518bf5345fccd0d5afe6a86686099e2ee798d509539d9351c0d0a7adeb3ab5ad22e259c59d3519d66cbe9590f3061b567fa9a5fd73)
(br 181
(k 8 12 0x9a89e96d5247158133a3525b45b4f529a13d63cc2ab21ea33e6e8ad0dd345496f41a93456d18f1a2bc95905e4cd6754906ea922fe9ab02f08524cf0cf1aaa68ad020d492da6799a292ca83a442cd5524c7a7aba86e81f4cf19aba94d07ab7a6a4182679bf6e4c0ace1ba37e264cf1355342cca69a217766c4bd9d33ea4bc2be867d491590c3374beb7a0678f3524cd149374674d578463cc0a9ad285888d19a5d45d4a699e33a6a8ce9a21525c45687ab0a1526e8d16f569)
(br 139
(k 8 14 0x738668234cd08d375915646fd9b0bf1e633411ac8ab2a38678cd16a19a688618d151c64c56458a866e830d47355690d504b9ba2fc6895628c6bc156a699d2ea7a9860c34d4e70a18a1b3a558830f528ccf07a8d15345687986559d534dd08d29a29aa199ac88a68678619a27a85d87f11a668d55a40f533cab0cf0971066e8979a21ba5f8a699a61861a2629a344a30dd3cd7d59c64cac99519365cce8df9c11bf59c3446aaf228ec991f17732aceb221aa19d3cc39d136458f0898d1314678619ba3341e6c7b3a1cec99755f55b)
(br 202
(k 8 14 0x3fc3fcd11852f235431456a9a23e314dd1912f266a8e0c319a3141ad65cc514d355731733745ccd14bc37acd8a6ae6bf8688e794d2eab9b1e14d3149e8cb04098a568568b99aa61833ca708130c17e619de66862cc318a6e8a68cd15a374d151d590534e73366285ccc533c374658f317d18a234cf1ce5a8a68519ba0569662acc539c2ec334b32267f9a211a15a689aa2ea0c8ae6a699d374534344ad1755cc5d468b36166534615bb1a2be98a1662645681162c4c539c106b99baa682c9aa468a68ad14d33c4693d2a4c359c18f2d4f31ab17f674c30d539c63c73a2637e5dc6fc314e75348598f5f41bf1cea6862aea618b56e465c30d4770c5fca6b4a33ab48cb8a6b7e67cc788f8d11b35d57f5cd5b)
(k 8 15 0x2b42051317731a558c885fd9b0e29eabe89a8a92da6340a9645ab5f54d59c50cbf8c55642cec8ab629a3d46e8ad5a4c30beace6ac6840cd205c10b36ad9153418aac94d19159d7f081176286558628f530d693fc2b256d912e23222fd691695b4d514d026543374a6ab20995f428cdd1735356714d0c8ab26ea5e678628b69aa0ef564b68cb33a33a25e6a99e3148d07f92f07539cd10e09022866899e28e59c51cd13541de1f4ceae65282fc5659b6fc1a2d08598a31a239c798d599d30d9b59c345733154d00f24091a294c519614a688b38c28d156430aa695931ab9868ad26a95a0b9a9a2ce5b59b16d2b6c794920431e66d49564a38558c30c3294d117319173d7133579)))))
(k 7 15 0x19ebfb365dc16628c499fe0b366ccf1e6b3859c44c5b4c526a42d9b16d6b0930b11aa4d49f1e62861022c53533c8312f06e96b2f2acaee2eeae97f0dd3a665c65d4115d32e6a83d56d16d3149a868a8667ace19e3365e4df86ea825ad9f1de2fa5ad5d22ead9560598cf344ae94166c5e4b10bf96766c9f1aa2f218d2ba67867926b3859cab355771e62f20d12ad434bc4bd0b0559754d45d4c51de25e8596d5ad73)))))
(br 96
(br 185
(k 8 17 0xa98574a122c4a99a2d4cf021ccf334ed11f3cc3b43bc3bc8d334c31ba2f247cd109a8bc986a38618c54bc30ccf0a91667f9961964bc33d0b0ff25e42cbab1e26a42d590688b39753b4216b7ababe97117f0c32ea688615b926a6fcd19da16723ed397f574346768524cf186344cd2eabcab2bd9761d21ba3b5670d11daac8b11772ea2eab58314ed564a506e9fe28676a5e0c527c8586ea5e8987990b0a54bc2b659ced3461bf59d5d2f27faf62ce0ed5652f30c2b2216899562b23fcf313233c6a86e93530c30c979da17d344bc8ed0ad1a26194ab798e0a3334186668dd27c050ab23fc4f99a19ab78dd30c8d07f93e4980feac9fe4c8334c329430c335792c431c3755905f98a898234ae96ad697508d13e669e61792ba10e5f98a7382f2ba97e1865d44f99a28e89824c7f13e2eab7aa61662fe17b32d85234234528518ff3261fc933143fc738c350d593b4eb)
(br 205
(br 117
(k 7 10 0x2fa574a9861ade15d186b7ab21853b5750ad89eaba7695228e5dcb78a99470cb5bd590a512612673ab617f3b42fce717f24d5d3145bc5fcbaa8e33a30cc9861aeaad8ba9472fe10eb78b7986a9ada0c29da5e54705fc8d564c314717f30c9d8e75757b)
(br 111
(k 8 14 0x2daa386189a91621665ace09b44d6b06197f70d5b06b1d256c59c42d6b44c8318f2cea187f8b116d54c1124589a8ee10e6598619621c3b4990cb2c4524a51aa30d135bc2b2b58bf8e90ad2c4ff1b32fe2ce5884ecdd14a2b4e930c2ea6190631e5fc2cc9d8cb08d0992cd6f3fc6a91704f8b132c52a162fe738b7986898b386189b565435ec2ce21ca98a19361ce26c832ac54ccb01acd55647f83489b3a4b3065ade09f32d0b2761961daa4ad613e20d5b44d93)
(k 8 14 0x6685eccd14a2627699e30c688468574ed05d42c5e47695d3145a8a933c6e9422ba0873fced08b30c5ec1364598a1865a99e10e598768cf26a689960f359c31432cf35bc2925596750c24c8f8768b132c50c3b56728d9304999e28654c19ea99770835bc97b26558768509ba3549909313554c9f26c31413e658c09566e8b109b35449a2619e17b5245d4899675b4d515a15624ced068a925194a085ade6e816a9a97b0598d22949b216b78bd94367d4930cc7)))
(br 180
(k 7 13 0x5ac618ab09533c5899a1626e8e71592d66a816a63ca333c618dd1aa1768f86182acc533c30c679a265ade11309f0a916b5c45d1267f9ba136678b10509ba618d531c0ba962599fe13b2b663cb58b13fc4ecd51672b631e56d932f673a2613e42c6789d9aa276588b798f54c9b06e9960b15ec5aa7628e6a8e730cdf0cd16a16a588334f327c2342b2ae8a997924c37cb1314e708d0b32865a8cd30ceb)
(br 111
(k 7 14 0x17f28e1ce52459d5d073986ad88bb3a1d24f4899495ad7b0375351a2b395967c4ecbd84ed675ac5ed9731ea1859d4310b44c35ac08898bda7aa493530c59cb15bc0c33a45f9135bca1861ad628656c50d4910b59d8f085a2610e6199617f524b115b113186bf86182c57967d674ec3a4898a1ab22f64d56715b2ce589cede85ad4915a17b30c50ce73b41cebf8cf31575)
(k 8 15 0x978aeaee564bf87fab60c356c3b56715b1862b66895d52459ccb07f8cf13d30d492ceb58a487f8ed14232c618cf5ac6748bab61963b4678ae986b398e1673b459d6b2ba9d8619cebd82ad771e62c40ab314a316a67879a5e14633d0b0ed0ff32c4bc64c83286678978334a316650d772ac16a50ccf066a2e55a165085484bc8b1a23786892e11759cadb026183b4619760ab5ec7787789730cb699a186344284dd08d2da7699618619aa18668bf28c5a99e0ea2b430cdd1da33c4bc6894a2c4c75256f0d11431475eced0cb276ae8bd846aba18a574ed5bc28627646ab26185f846943564e70ff0bf2ee798bf9860b1314e70a397e3bd8f56ceb)))))
(br 186
(br 117
(k 8 15 0x2faad82c4ef2da6681f4b102d4b15cccd29a29a4998a0cb152604c506ad79314a10c55cc9e82fa32cc52a45f4b98a686fafa314f52c4508fa1495f49a96d0ad95332ca4a7a5a85081627a8cb25c344408ff5ccc5081292b68b7a866681dea499a529861864f4534534589961965056d3145b4294d10a550c6286296a30ccd3cc1661523e9960a92fc2b65497b26a6596a17f2a66f9952d25cc5357906b57f5b4c9a8226a1f57d31418a2f23a9520b33144f8fa254204b5344e702e668a8e2e25098a05489f2fd4714726a65d9b1b35dc3365fcb9977314c356c5cd43066ae623ead9772feb683449aab25b56f17f2de63c525791812e66458b05fcbb98a7384bca3b36c09ab2e618a24d8f6cc17e1b366cc539c315732a42a45bcc798a9a94354ced)
(br 111
(br 183
(k 7 11 0xad98f09b226a9889afa17d25cc30d50d5226a989aafa1963150b0859532d665986e183b4c30ad42cbf056aa63b4be96b6bc38654d6d0cb3b54106a8c333a32d3511f19662833abf98a56862851865986315353b41467f8ed186354524cf0cb10e1864d86a8c344d535b40b528ccb42d9b)
(k 8 15 0x15b047d175f4366beb2ab386186a979645472d61b339c6b4f51472d66a98f5a41627a8a51432b42f8a19360589cea38659476e44d59d29261b360a39aa39cb317d216898674e7073a8ec894930c186a38ce8c359c30d4366c551670b518a18aa396b5f452854c9a98a1fe08766d352d4c796b1492956d021d1f0b139ca4ada6a8408c52820bb45cb10870b122650c2cd5331450cbb1a273839ca91532050b052ace5aca495b087216a9947354ad10b14733c6aa7a0a319744d6714756444c4dab654ced64c52442c2d4768d514a41ace19b27c73859d1721639cd544c0e74d426a7398a0b1314f50c521665ace6180b3a6a7398a6186042c4f530c4195219b28d9351c216518b5a2626a1164d59b19b26aa398636666cb5ad2ad830d5918f5ac47d6918f1ea66d6750d9f))
(br 99
(br 201
(k 7 13 0x54c8b8858adafa59c334354f51362fa7f906eb83bd530cb3449a97115b5f4b59562163bc9a9672fa19eb5b5e0f52f2678499aa1ea354d10f55ad6910b0c51da658f550456ca9855ace09b54c505672d647ca4ada177524b391f5ec54cb397950c1fe7691709b5ad3516f2b62f2b3867ad635a66a16cd89a8cdafa0cf25e68ab225e42c654ff5e4a0833d9b1673fc979da2ce13559ccf5ad73)
(k 8 13 0x9a8b686ab424d5530cf2ee226cb8898a342c3cd3566c26a798cdaa650ced09a93616a3d4a921610226a50b226186196710b0c34d5536bc2eecb8ef0f526a61866a160cf3d4b5a86be87a8cb5041a27f852b1a19e42d7d0d698a3446199a4d4b68b693528676ae619b68cca9790d115b3545dced32c6e4216cd87997d21619e59aeea4ad62f219b52432cd5186b594212f2b6618978cf186688cd8adafa8b8acaf20e385b66c66c8333c5dd695acf51670ab25e5a54347c5fc3fd67033d791feb3b362f2858b3b4e18606898aa68529aa335791792d218aa686aace19a61b2a18a2b2bc8c33b52f5cd7b))
(k 8 13 0xed0c51fe42ccb0cb0b38c532c345793b4c31490b9986cb8a9a8642c5f4528b13bccd17d0ba0852a42a6a1935284689da254524a505890b3fc529490ed2dab984083e9520ed4d4a12926196a2922dab999a0e22e6a18d11623345f4c52da7a99e0c35dc68cadab22b61865357764439c769950ad1ea6197959c12f5e4c50f533c33cb899a1fe688d55a459cbf86456719f5657934e68c33e978738ff0cf4bceb9a759d9514d32a3b58f5cc33c668bb9ea5a465ad61862fa2b466a161da19a85ae6216628ef1c32ee326a0ada19e5ad435bcbb))))
(br 69
(br 213
(br 117
(k 7 12 0x314314c708d13e6686682655d2a65a85898a6585a52f2b62a63a4d092f2fab78264b512f314534dd19aa39860e930ca694a2b6286322658a198e2fcdd010a4baf6468ad9de50ccd3fc2fcb69730dd152344628cd5744f55b15b2de2a6b990a0cb44c978b697e4c85f9732fe4bd4d3b417f25e7a9961525f8468ae95b2a66596a31e31e51cbf97e2a65352f314e7)
(k 8 13 0xee34e7a9863bc2d41bcf533c33cc50858f537442c7a8a91495b4cf0f53159b06f19e66cd100ccff1531bd9b069c9799b1c41c4c515a379866583b4c31de2fa4bca3821ddb54ccf0b308533cf35cc07130d472a619e978678cd42c374ff0ff2164c830d6d136314ed2fc1fe4ed130b399ea184bc9dace2ce5fc9792e618858cf0f5097524c35bc59c8996f2fc25e1d22b56730ce70b785f4d3ade61a1632a34476825ced30cb7a5eb997633630c18a97ae613e33c50cff0cf3cc6bccd84f87aa5e4d57330c3ae7f84d47f28642d9b19b6cd9359c1fecd91756c3cc44c5f4c35cc6bcff1af45c5c42fc8b8cf1e6be941044d7d42d7369c15d64cff17330c64c9b66c30c5f57333697ade1a10d7a8661ade0cf336b78bf13e4bc9b54cc7))
(br 117
(k 7 9 0xbf2f262c2d29dafe16a3b4588c356c44c54cb31622a6344b515b31c3cc564e7315930ed29a5a4ae839d8f56c32e9d8a6ab661832cb115d2d430cdd12f315475ec0cb374b11491ea61832cf30e930cb50c325e6286c4cb31e21ca98a4986768798c32956f)
(br 183
(k 8 14 0x19d1d26785697e314694899aa326354628bf66c18e33cb505698666c15abe9a216a2946199e768cf82b5af33aac8858b8a6a1350ee618b55f4e93754906385d37444c518c50ad1026e9862ce2ce6283897d0ba5a99e09a9fe428cf169336ce8ad2c41c459c9799e0e2619a218616630c6f0b12264f56b26a176c79aa7a826c7f98e2cc3fc559763443fcbf1e68f83149b1ea051b3a6e828d9d314c30438379866796a06f28c204bf2b43d46e8be98a5ad130c50ad06f3149a98658815251913234336589ea0cd9ba589860cf28c6196a0bf28c374b12b4ff04d4b68e25a84390a34462844c61af65b4ad3b426c619aa3cccb)
(br 111
(br 207
(k 7 13 0x18f56c565471910a3196cdace1d2b5b262d651da306cce7292bf85da762b61351525599b3d41626cc4d4bb314768ad39c42ce197b4ed670568c532c2c46283695a7385f5352f69da8e61847cc7ab22b2bc96d2d21794ec6cc9dafa276b5867b3619e2ed8f59d431490e763c63d7b2fe4ec35e7f90b0c5196738738a918a42cc359d13)
(k 8 13 0x1132865342cc61a8e276534684cab3a2164ed13056b7ea1ace14d33a6191331ead823eac9471b91ce47c7aace5686296714a50c569d21d244d6b0e71913d456d8f5357d0b122611a674c313d14d15258873a267a89d90b0c318f674a69ce33cc51672762b64ed8f09d986a39aab483d44d9660df966bfa760b159c7a8e72924ec3726593b14d39d4730c5641869dacea1b3603157f5657d0739d228c5894156ca996b0ed1ba2c45286e95235485ace056a76bf9531b3216262a9ace1962cc5889d9aaa3b220870cb3fc9d9460f515a32d6718a354b11b317b5fd5905f4c533ce966d93))
(k 7 14 0x1fe47c738f52861da1673b459cd55e53b0d55c450d8f1795b432c344f531ea6839cc356c34425e7398616239ccb1ba1522c46e8b514a678628dd3a57d0cf0cf3745fc978f53546591f0c339cc7ad21494bc505672fe16767c26a42d673fc4d97f66ca18b58970a366c59c8fa16067ace5f4f50f55fcab56c6bccdaa62ce4bc3cc7f92f5ac2c45e466c2accf5ad6711756cf50f30b51da97a9215950d1f5ecc7)))))
(k 8 15 0x61a9a2f20c339d4d11704ba2e6195d5f457439cd99dab9ace3661fe2ee25d7d30cb9ab61321ba2842ccf51731ea6299e09933c2a5410ad3b4cb085aba5048b8ed0a51733fc7b2ec06d3147699e09b3d44690b3741de3d57d0ee2923d43bca0ae64184092e5d986b783cc7f9790ff1e6769770a130d670f32ee45c45d912e6ad80a5374c31da45d7d15d15330daf0a99325f87aa821e644c30c186b6af2a9826513186aeb361da3961ea618f30f366c8592f5f43b5535cd6f17d17d3b43a5411770d55046cca09773b5670569da45ca08979b366d5304f8ad3fc628b399e2ce7686799a2266aabac998e0335912eea98a38c8adeb98b7866a9ab68468a518a13e3a4a699aad98617e14a534cd143284534528c731411f2fcdd18a2ec61952768a697d1de18ab68a914a0cb314ed504eb))))))))))
(br 159
(br 111
(br 180
(br 105
(br 115
(k 7 14 0x28e708a90568ac94d2c443a8a043ab662cb1a8a6d85c85895e15ea6ace628514b118f3662f6a3a7a05899b26d45051d452c4e122c0af51cb359c13651c244ad514989b66a82cc6091a324305590c10f26a84e95921c614c597b31410e608ad1022a464aea062ac6c799b3166d82a53d2d43045a9f28e843850a7a15251ccdace152314152da9471d41d4ad36c1b351d5908d4f41723a9b621c9d08d2d4f5)
(br 133
(k 8 14 0x1e30acb36cb828465b5e30af19895ac5ecab86fd7b74cad8474a293174d6b13d08119a8eb1e578a295922208131e8e9952da13a335590dc99d5ac6aa8a57b8616d57cadb4631228aa6829c4b99a56433440a3aab8669d3142ce8d09591bf36d1f0baa9a888ac8629755349e8b51aa5784b8335574742054563d8b04394e2ac5a8c086056b5146054d284595110204cd564316588db47429c509c2ab8594cd2b219d2054516a4745646698a5789e85b55747428457a8a066a3a4b94562cc4b1ed98ab96b1ba15736eb598b7bc55c604534caaae595b30ca8a6b6a59498ad62d6a2b5e4385a8cd0b11928f862a2255c19ad98cba8a14260acaeb8c8888b1618a4746e89e96a2ae5e4cd65c445a357c11d1b1514972c46482849736c284d5066a8a2ea3351d2043558963d63)
(br 109
(k 8 13 0x7315d594589720ea0875045894229a0ea1025095ab2936a2818f2aeba8c7947654b123ea68ad898b6658d6511f31e19b47c1025096363cb11872de63c366b5ab658d65514cd05c53d33466cb5aba2ba9884dada2b6b18c385748566c28e29a3a8ad2858f514d504e9aa3145e4cd1c23361e3594615b35ac36666d971c2c58c78c296b5956321416f19755c9b66d1f4742444e8214b90215472e49d0b923a5480d24e9426290e1aa2a42b45498a15a51cb905ca8e1725693a3a815db515a09b63d6528e1de51c5186294e2a487334f5)
(k 7 13 0x145334f923a29a33a8e99232215ed98ac8f566c2842e4f50ba9716cc6cca155c8b0c7a8a3d4f935418c3359b2ce2baad8ad94519ab583d56d27a2d466b667088886aab229ac096d16527a98865a3a15a23a5a82c5310ad63c8884395e6a8a29ba3862ca4446b16506b284a70a156c5642854563c26ccb0d522218f2056508132c8716f06b63c6ccaeab65799ab58ba8b5a8a4f46e8d98cb0a347d1d0ce942444d551cab))))
(br 161
(k 8 12 0x564565450a28ad2c65c9b614536c9b09895e2e429a6a84b883163302af85197b10255aca2ae2e2b2aea669921b61422b2a28db057a9ab39ce628216ab85c46049f325650758bb324e74f4b50d58db23e2ec36c2b49d60c5a9ce7a80c0a8a5899a57d5910b32415666866a8a3d56b16504093a34460ab2324e70c528a1915bc6356b3120cd91666af619ac1aca1af594758b2992336518594c10a1334548b52ad810c918217b3054518a1593149b39c2c4f53fcdd)
(br 177
(br 133
(k 7 12 0xb507096a31e59425cb53243fcb29ba9e819a4b873a622bc4c4a14f4b69aa2fe5ac335751755c437460cc51b6325b109d2622d4d50275673145c4b562431225ce70bf2c4648c704b9ce2fcdb16a60a3a13a37439cd504097e66a9a0c516236cbf1653541b65f8579aaba8c79ba16a314615b11b162ce718b322a686e85e56514232cbf5ad45)
(br 127
(k 7 12 0x568c911d2d4234f51ba3341ba5888e8cd28a5348d08d3257b2da1ce30a8e8c7aea5145d4cd025cdb39c589ea0bb5145996a5488e94108ea6e1965a8659ba3065196229a648ac850aea1962ed6705d90e25c539b67398a1ea1cea286499a2d4e10dd0b547589)
(k 8 17 0x6599228250825cf54dc594bf0c91c2314c48f90853342fca10f518aa0b1e19a284a68a08972e27aabe0dd47c628a294e30418a29a70ab24f5e31421454c47b1f2192304bd85d8b32b470829a56ace628d0b6a205830c7a3a1666a82fd1d18f534c516ac48514ad862982b683051d624db0db16709b3142ce8e96d2cd830709662a44d9311b616636c5098a538514dd1672b460d6d11d624174b38a11922046d98a5db660d89a32da166c8b1e62ca70c79594747c8a69425d8508509822f27cb060a73067a9b6af9ce1760e118a5098960d6b0569ce2d418231466aca6e80b3952d997e738b10ad03498ac48738d298a549b617e668314db0e72ccd50408b36ccb596a1ce2da6d9821aa6543056530a64a3a1591916cc282628e105d95a73b420bb2fd8f5fc2fd6b5153b)))
(br 193
(br 81
(k 7 10 0x2fca38759b63fc1a4605870e126e558bf334314595370e1276156a397e07093a2ea6695664a3a07faca6698b4f41923fd5d11d51cb50acb1614275830a64aba192b2a762766280ab5750b152b385489f30e628ae94d62cff37414d4dcff13736cf5)
(br 57
(k 8 18 0x1872fc738c3a9a0c536c7f95a1b626c889650ab0c536d3b0e72ecd50d9967474c58baada156a38598d996d57d3d07a9ba1c23fd3d56c2da3753b0c94744f4eb18927a7faba5a8c0850b560ac9791596153b32a5b46ace1574d50a3a760bf4ec2cc9dace6a82fcc3a766286cd670bf1922cea3a76d58628a3a765782fca3a76658648bf60418759cc51568f8f94746acc08b50e12b26acd54f416a314ff09f29a75875ab26e839c2cdb351cad8db0db2b4779ea4e835461439cc50e72ca6aab2ae8ea98b3029e86a875a7ab68354374c51c41aa2ba629ce2ba658c2a76e18b695d2d436cacaca0752762acb30c536c7c97e0ea3e575474c10f516523e8e88886ea3e3d4b2ab260436a888f52cad98c091f5b417e8fb162f69d85b4c597f70c51cbf6ac13e26cc90c957c51cbf3accd)
(k 8 15 0xb695e2ce51c19236d1f2f2f7a3a1565b48585e4d591f26def3341aa4d8db3d40ef1766a95e2ea5b4b299a28e35eb28b39ce8e8176d79b67ab661ba06399abcaea30ad59650e71b67a8648cb13623a5596a23a3d4bb3fc2846d85345e5753344f4b532457c4756d09d1d42a4f539ceb0b2ab22da9d839cd5039cd5274e10e73ac39cff5341822fc7504b9b60792bc7face2c436c2bd672fcc50609ce6a851ce70b88c12ca2c4c51aa5fa7617e5aa3a073982594750e12d416a1c25096526c28e564e72bcd54f414d10aa38ad15928e4e89e96a739750b5504f50b51fe29a2ba2846591f70cab07faf66ad37334b3)))
(br 89
(br 217
(k 8 15 0xa10a12fcdb026cb50af5ed470bf1b6c78a3ad61b63345aabe6a8e10cd0db5040b12cea3a3a1766d97e9d84f49b8a13846d9fe18f354284cd2761aa5386689d97b0bf276c79aaa389e96a5582b4db13a1a22ce51c276bf858aceac8b68ad2ce5f8db315451452d451417e384bda8a0bf5156d51cd515f0d551c0d54ecaba8e63cc58a3abe356b38bb2fc62cbf96736c59c234bd982aca3a11d1c21c2a29aa2a45c86a95a2be0854748d304354709ea1763fc63c6c57b51c51ce114759cb54f4e7)
(k 8 14 0xb58a10a2ad65a835488abe55815f26cd528426c5095f1aa5f9b60bf6ac3547a86a99a28a2847a81ecbf3349b71c0de6a95e3ad4717b17b51c458d596d2b2af8ea86acdb2b2afb162625641165fa3a28ea289887a8534bf2b2629167582f6a397e5786d95962d9b0708574e11955ed47354a118733628a564b6af62b236d8b6fc15914551caf66c3148e8b557d6739c19b57cc5858af6738a10ab2d41475b4c487a91d1bf5157b39c558559452d428e5aabeb3857d37334ff))
(k 6 10 0x2da51c8726e23a3349d8c532428a9d9c21871ba3853b18a4f84753b147334c795631e37463cc599221c3748ea768586489ba3a3d4628a396a0a3af6ce850b0e2b26298b374ff))))))
(br 155
(br 174
(k 7 12 0xe11920ab18b3b46a9661c2634d32c6b5826d1d18b34c10a699c23ac0d557d650ed1aad3ac62ae0d555cd32c60c914257cc6ac6b299a6d85655f2fe34c55c6fdc362c565a318b0598db11626dfb1a91d6634ad8b52eda70bb6ad6315964ce70af9661ce594548e11933142cccd0c536d6316528cff)
(k 8 13 0x4744f47fac60a54742be8e9aaac86d82cd1d3fcacaca1fe18357c5fcc5062ab2c28c196a1912d45fd595951d0b13d43745284f8d99832acb51fe9e94d60439c3ac50abe1367f827ced314698534f527a15f58c7f9da2c657cab8b51928e9520db1d67691d1562be23aac93e166474ff30575029d6b0e160cb30b526c3025ac10a3556b63457cb534c0d6b58afb16598a30e117b57c51b0655860cb2a925642caafa7a183594f50b2ac62ae57cd30d998e58d8360460cb18534f52a4778af96b34c3666995f0ef60cb1acac68699a72be2be34c284c52d6b1863b06ba9b61971835eca308e946146ba8af2cab188b10612e28c63462b066d8418a32ac08d4f4a694a11ab28a908d314315751612d4b33fccd))
(br 160
(br 162
(k 8 13 0x3856b0629fe1cec5ace0ca86ab327085a8c39ce6282d4c50e76757559c59c61c6c57f315656cc1676cc70c9736c6cc2ced99ce2acb11672fd6d2cc2b65182ba595b1314e90c55d41627f8ab0559fe66ca30629fe15665a16b384b8528852ac284a90368870e64b98a15625c5749b0ab2a4509666d85187f8e71461526dada41b261d21627382ceb6b665ac870e763c5ac204204c7962628dd42c16d2ea7c8ab21c5885e59119d59cd50b696273a8e08f9651422e4730b91464d828c9b21cc50991122842148715b2ce5949105095d244b935427463ca314d06a9755b459d4d244b93d4db34c1da2dad985b5a72ec6cd5b39c64c65cc8aea17e25d7f1912ea738314f519618a56ce75b58f0709a75e42ec2cd8f5b53b0629b65b4699755ac5d45d56d32218ac78c89c212e3a4518509b632d973fc322b28bca7616a17e6e9ce0d89bac897563c2dac98bab2e2dac797918f62cc542d63)
(k 8 14 0x31c2e431cff1633aced18f33a47c7694a1633b4ad14d2da0a33b563314324325630ff16d57c2a439cc558ced11d13634cd52d41da628c1abe2ce699ea0eb61442cc29462ce549651630c73fc6e84886dac62cceb0b19b651c9d86e9fe5198a0ad0ad0a361cc91671c2146748b38e961d852141927582453b36c1924ec7fb0e518c731439d75474244ba8708489752b46490a2762c62c2599ce13b28cb1942628b68ff07097e5984ed9318b0b6b0a9db061feba9461465d5632a4ed02ac9db0658c6982764d89db16276b6b061726996336c910db2c6639aa1653fc6998b2761dab18b197e28e1465b4c902fcb35b4709aa0eb18a21d1d12217e5c89d9c21a54ecb694676b0611d3b4648e71313543b5630e73fd750c51ba384e92d55d))
(br 175
(br 174
(k 8 14 0x6a9b618a0e162cc291a5d418ac5b4a354e7073b163fc4d9561ce1aaac98b28426c167444b58ed3858b0e74c459d1d1d6356444ff2d43545b4c08558b362c1aa3b58b3025a9c22ca39c6c4c09ab62d1d0e185fb564d99a1921ab604b509116a739653fc3b462d111652fc2da3165a9811d42e42fc8d314e71650ea1967699213e1ce5a9653742b2385853022d4604ac98a374a10b52ea669d6c18314dd1b61d6199234bf3b45246e85658d16636d3b35436c354ed2841aa314910508b33546298217669cd59833b418a759ba7385d4c098e2a41ce759da0833acc13243045c4ff13d18264811a598a939ced0d5334b558c74cd1833468d5721c346ac9810e74749b0989aa19a8e922e386688708719a604b39565a87084c4708acb1a8886d8e155cd510b1ce60415670a225ab1619a32e1aa738e12441aa3349136c39cb558cd3)
(br 102
(br 186
(k 7 10 0x27ceb1651650eea198e0e63ad570b68e62cc1aa599361667589e87710b55c5084f9eaa196a1962cc594db17113d2d50b58c32c5982cc9b2ac32d632fc0b921cdb0b10b142c42cc916519758c11ed9b226daae2c62c57b1652ac21c2043d4870d52ca9e9b60b5a1636d912c432cb29112ac910889563544f50b2d4d3)
(k 8 13 0xbf1ba34c294292528ab2e242b4a2aeb68b696a2c660c36cd30b550c55c2ad43374b0859cdd2e288aca0bf1ba52850d652ac13e6e98a2ca5ecd30b13d54d0d523a1aa3fc6da7a53412e9e832ced5b45f94a16a13d2d4b3286558f5052ac62d5650538469967f8528b542c4f82d5432acdd0b2b6642c3547a9b61565a9a6c687a86a96a1a60855b4699ba60cb1aca0558a55ec6746ab06ac8444d55c47a85c58d2d429410b61c5998b322ab9aa3d56d0698b35b4b1aca9e85f8c08ce8dd1d2ac971182d2832d593146fcd9875a8618e5ecab0c158c5985ecc934d651571662ac1dcd33545245c456869b0e2ad65149354b547599))
(k 8 13 0x2e4768a698a3d43acc92ce0c50c2ac676a9a4f4a10a18c19fe1f2b18d337456860cf51830f550c69aceb68c19da2e260c5b4a185f966b38a186997ec88a18a18ee58c699628e87f8d9ace1962da699f20ea0ee7c834cf92e461d67474888739aa043976a18eb16658ced0d9b321d2b884f9da09b2cca18c2ac634c751430e76cd670b30f559ca902ccd54c4b19429eaea5a839cdb0b559c276b28b29433fc58d853740ee6e985192192528d5967058a92c196a286306614e917e59d654742fc5a89d8589fe2ceb69ba16a9e89d9aa0cb292c18a49aa16a9e825c8b2ceac84ecd51676d5852ca0b160c9e8b197e52a3ac6839ceb0e73fc2fc34cb28568d539c79073a861ce32d672d464a3a1f23542e250a621d6b68768a51928e827d3117147442d632d53d5d4c1)))
(br 115
(br 195
(k 8 14 0x1675b45b5612ca11d5942fc34d3d2ce27a598b2b065ab02026c6495234d572ca8e89e96a16a988698c18b12a4f50b50b550c16a5994315b284a93ad750e10b3b1a0d51dac68c95b43b46e8c51c275b060bf3ada307488e9b616662922c984d85b4b3a163ac4d8b6966c196a27a3168e9a6ae84d8bd9931935b45fcb693d0235b915e5d85fa3eb389e96d0bb2b470aaed99660d9aca15e27a5b5b355cadb1e18a2c4810f50b2b665c8b29366d9a61761d66d90b33613d5b43a4c8ae236db30dd59c5b54d50d45)
(k 8 15 0x2daa69951a22b4274b10abada17555d3d157156b2855ac227ab884f4d356cb517b02b4d11aa46829aa3ace13aac9650bf2ca5a9c21993544f4b55b41672c48d16a549660d10db2ce21cb93d41d259d7b2b42b2a38468468da5c55709d59c36c9135427a2b440aae136a382bd4759cb508715e1365a8ce8b395a5b42853d6cd5b34c05d9a66d8b69627a8588b30509b6e59313546c4595992e20bb2166d86db1e2cc6d0e91ea408d12b427ac78db2a45b45484ea166e823ec7966162408c79525aac60bb2b42b4d105896772c3445892e0da569aa04e976c78b39526e842cd9aae166205632ce3fcb550d45))
(k 7 12 0x1d62ba2ba27d6d2ca1f2a29460c12862ce4f5453264fad613b6342d5810cd5741a66cca1ad62767698f514ab0811922ae52834db318326d651652d609b5c4b59652ced985198116b2cacc8a92954514d052a8ab28668b2a7a0836cd6755d1d064d450c094a60d6528d3b42c30226c3353d2da2da26d490eb156a6b060cd594b3866ac25185bc66d6728d450c49462da302b2b0614618e5941068596ac1ace09f28cc5574ff))))))
(br 162
(br 160
(k 8 15 0x14d0a12ec659ea2da5a8c70c896a7082145a9ea6885b4574b996329a7097e2a41ad5cce10bf14d2a56d36c2d454aea76834436d852ea4e8c29d20db5bcf534c58cb985bd652c6c8850aba31e1b35fcb9b3a14d47d910d996e4bcc8b16b6866cb79b629a14d2dc5cca69426d9526987095d15d2dce937430a6e8d98b4a761025cc599ce34e2d2d88e151c2e62cce705bab6534b29e64ec790e71e64ec9d2fc4ec1ce5b8bfa7639810ab4ae65e418f5a573534a113b0852ba509c214d2ec6742dd4d0b71466e85fd9d28485594db15d1691323a422c748b76c5ad2d430e5fd9d0ad973674a12a436668cd8aca356674675b333663cc5ad2169176bf85dada1dabc8b6952b18b18bf16d5956f4bc3b42a54d1a71732c665ada5bc6b5655d4c5)
(br 115
(k 8 13 0xb697b3d45484296a6882fca19a26e85b4bd8bd9a234cf516d2d579175054aeabd8d3850d571916cd8f5b43666d876aeab886e8b50c79e6628c09a62ed6503cc18a7993d69485176f0ab6c384742ec688548bb2d4dd6543d57958c62c36c67451d4d3143151d5e41ad6547104bcdd654851825d4b51b31a63022a4f3286c3811a5b4c50c55342bcdd2142da375472a42866e96a68ad20d6b5666cf30f361c69963574099374bf0534dd2a42145497e6883166e96d16e5f96a0d9b0e384ae97e3b5ad0c10a93441a2a698a152ca82d4c53b57507ab0e322688d69753b4674a69ad14d35a5b85bb22305a502ecb7152c7a86182132344f534c53458c5356974c61cba95d594c536d73)
(br 110
(k 8 14 0x36d9b19b5fcc58ca8ff1634ec574b19b65382c4234bf3cc4987993e2fe62ce10a6962304db3441c2c88bf9e63fc2dd2f12f51c3855d2d453432a4bcc799b5a44bcc894d5b5e12e209785ab2279879b66f0aca0f355c34c2dcf3594b7b960c89e6ab869897b460b76446696d3cd651bb12f535696d42ca698b28b29d279abac387f95d15d27c2caae96e2ba1c20b76fc384a1b2a66c9f0a9099344b1724b29b615b085594b718f2765f86d8674cd14d66c9d83855751d95165143654ff29c50c4ece116e2aea38ff2d423417e799a65ec16265cdb066a9a594e147c36c51d9b62c0b1654db50cd164573)
(k 8 15 0x51ccd13b29c32cb50c51630854eca395d1528e8a399a0b32e6a3a9a708628b52c416e63ca384298a5a89d9a228e5d4564a39a2102c38a3aba2dccd3cc336628d114e6d8b984759111d19ab49c21915e423e284cd0cd2c6594a690aca95d13205390ac889d344594f50b2b4a14e57463d65284c50c52e60a115218a58829a70a3a29a62ae619ab2b1e10a3147a8cd11d14d334aeae6cd94e11f14d2eab994708f10ec799a68ad26d8ad94714716a5bd792ba18f2d4aeb0e08d66c334b10cdabab29a21ad3143342744c8f56457916519a1b15bcbab1e162a396a19a15217e66b2268836dbf575733ccd3))))
(br 174
(br 110
(br 90
(k 7 13 0x51c798ff187189504b713e0548c53b45e8b7060b063cce75b413e7684098a7097e06947d2dd830c087d60d890c5316af85b8a10a116ec582156531427c5b97e7092a12639ccd89f0bd2bec18ca8b29c227ca14f416eb08ff0b993e2caafa226683fc2e615c952dc5cc6056527ce10d32643fc58cc196e51c58d5f2f4e9)
(br 102
(k 6 10 0x13e7081f49f2dc384648b7062cb76940fa5b8a965c5cd6d27d9505b8ff234c507098a1366d86d9a62e61375fc61d5b2e67993b0535731f5832dc60cb198157d65)
(br 96
(k 7 13 0xbd18b15f60d590731f456427c36cac9423465cd9b1d2af834d5f69c5a58315f625850c4a3e23ed3ada27657c6045fd6d60c6244ec8d0bf15f564c19ced38ac9966286d81f46bd6336c3a4c49fed48624c18c1b0e5b95f0b731269b020b73a46058307d099604db31458cb797f17f306b49a556565)
(k 8 14 0x1465641c236ce70b727da50db146cb8cd94734c3065cd9d0db306c59995b41263e89bb4e192cb8d318b14270860da705a4c939ce10ac8c18fa3a4b718b1d27093ed292a1761ce5f85b8c90e72fc34cb695f34e3848515f3124a8d61b61c20b739d5921438495095624a11a71a68f8708c489f254e96143cc1ceb497f1632355915928c3fc5cd3b13b2dce90afac634c57c70ae60ae519b60349c216e3eb121b61f44a9ce32a5b54107316e5386593214e46b066289d8518519c21c227c5fb2ac1860ccaad2284504a305bb2abf9b61429e8384468fa15f605850cdb2e2760db4dcb7625952540692840e76fd951cc9d9b62be1a4b697e0bf4eca3314a9))))
(br 118
(br 160
(k 7 11 0x16d2a470865b121922d4b70cb16d324508509461961226296aba828e4ecc19c216e234cb2d436a7086489d973385852a40f35b4a92be13a2d4b75d4116548a10bd16a2dca3314bf0b92761c24886285497e1c25090a5d4db)
(k 8 14 0x5d47f85b48d14d362708638b68c716a4f8d891a5b85b98ac186c45bb069d82148d08d254ba8c50b32c6196c18438b713e5f97517509f444cd2d4384628cb0d5b0232cb18708b519a5997308e8e6d197e5080852cc5b8cb2342e64a93ed28c513d12660cb50b95d4c957c61c6742d5870c5192bab061422d5890b6952314d18b7032cb70bf3158309f36c655755cda50c29632e60b711ad2b064289eaea11a628b18bf2e6634315832ea5a84a8d28c90cb2d585065942ba860cb5315a357ce70a106d9422dc3145c5632e6738534a1385a50b319223a5b88d65c1631a71c2314f331a6d94223589058d8939c624f32d4314c589317528424cb50c69ce5cc5cd8b2cc69424cb530a5d56357d37))
(br 158
(k 8 13 0xff0db59460cb19ce34c0a158c599ce1425f8d30698cb6146088523430413e60aea6145c4a9324324d48b1922b2abe073b36c5839c34d9b57c70cd1b12c28af9a359418273965192c1ad23064dc3cc69460d6d39cc90c4b363ccd305b9c21a6a3860961325690b30b4966708c28d1aea64824d3111166c6c48895762cd31a718d6b45d56558c0b7254e10e732c64b06af96a0b532458c5c4ba96a33ac18b1acaaf8798c3aca66cd315f3361a3594ff1812fe66cf34dccd)
(br 166
(k 8 16 0x17905f9876143e90a648e91a22e634abf8b99872bec286daca5e82747095f1852a4a11a22be5ccc92d24a8c18f30ff08d2dd370b99b63cca107097e35258cc0acaaf85b9472be36c2845b8f3594d30c3aea2c26a4c08d2b2a4a84a82dd95674c3aca6499a14118326e5ccdb09557ca10f31892d2c18c1a8e1b6af97e0c19425a49505bb061e6a397e2be2beb4ab22e6306d38ce9872e6b29b6738a38e70731a9142b29b66989b8b9879b7e648d49ce0f30c92e61363d94136c47458cc92fc24c579ce378738518d336ca72843842fce71e64588e88eabe0f6b986491a15f32541079947306378a728451cc195f2fc60cba8c1ab22e658cdb39cb727417e50466c5f8e75a41b63e9923a8a091618324ca38c18e728223eb996336c09560d1d32460c9b8c19ce504b99e6509521e61422d246a6e169594d3334c5)
(br 90
(k 6 10 0x2fe62c3fd5f1921693259709d9923fca30a916e39c28cff28e3522dcc92beba85fcd3b062d24a85998215b384699471965b97e2ea3fca384a97557ccd)
(br 102
(k 5 9 0x14714716eaf8f308d1e69b85b85babe36cd315928e36ca11372beba8c9)
(br 98
(k 8 14 0x15f0db16e325410c94dc51cd3141192264e70e930618361cacb324689b9412be50860d7326e57d8109d9b61b6254ac98339c564d30f316e39c65cdb0b71b6c49421b67085646d983214c95a41472fce70285832fcc90214e7282325bf0cd8c0b0669c6f18929ca11a70e7282c4a766d95206d8f31732dcbf6c40f32fc5b8798d336d69282c48a08a0b1205fb4ad8836c4ab06c4ad27382041bc9db065f9592341cec184dc6f06f28ca09b60e760c6da8e3022fcb70e719736c85284564990bf1a6749220a14dc36c595832b27386985b959306738b28d30a139cdb6940b997e508b29a66d86586daca73862cb99a339cb75a4c1)
(k 8 14 0x324a3832ca30e497e42b06152306429b656474847cb9a820d3196519521b628c5b992ba8508d3175324c10db2b25d41924d8638509b65b98218269860cbf1a632485594196a08a10738738f316e5f996182182ac9a61826db0a1b6708d29a20bd1970db28e5e95f284324e90c5ada6885e8c92dd7519428cc18e1073ada3a4508c105fada2dc21c6d8fa64aea16e17e73869cbd1e6698a08c136c508e90a1306708ac8748ef20c4ec8f1363065b42355f16e5f837975284c9614852745a41429b8c18cdb0ab4b12276648604b2b065cc3366d97334c69c31c5b9e63247fa6ecb860dab0c19853248d060b0ab497557c95))))))))
(br 102
(br 118
(k 6 10 0x5d49f16d5848e8cda9a13e142254bb0732dc16d29a4f9ea27aba9660e290ab688e84fa5eba96a23a2b24f5a531a18a4bd6d12f302a681ccb7166315752fd5f0caa922e29e8af83d98a2dd7517553537)
(br 104
(k 7 12 0x439a61375651d2da05a4b136d6d3744dc1fe53827cff1e62be6d86394a3f82864f98e17350ca7146709ba18716d5cc629e65f8478b98dd36c36c1ba6dae6438ca98f0b13cd692be69aca0ff1b6b998711a2fc30e5f8549baaf97507f11e0b129cdb0a757ca386d8488a95d48734c2cc30e79865a5e2f4bf04a9e636c2c661cdb594d30ca93e2a49786d9620e111aca8b1594dd5a54d)
(br 90
(k 7 14 0x2f251da55a4ca85ba920815a45e45a4c512a61d5f1835cc3fc654c396e27cdd05bad228634c5b85bae66e8c6969302afa223025cce90b713e205615944dc16e56d7330e16e51d693241e69b8bc9475a51d097a6215b27d690bd5e45e51d0a193e4747fb0eafaea0b705e55f32497aea7a9615b430eb28584ff1e62ea584b75a45ec7485bb1a5b4634b896561c3fd610b29872156909f30e3fc5baeaaf9470ff0f34dcb09756553d)
(k 8 15 0xbf5943146985b85b9021e6698bd5a4315372144dcaf85b82dcd32f5695d47a8b98b116e16e5a4c39653cc5ccbf0d357c1a679a6ea6836d1d02cc6d96e3855f5945d42cace9b60a95d4ff16511a36c5b8d3535370b70cb2ca0b7384c50b727c528bd474bf0b70b8aae51cb18a696563cdb0e116e23a12aa68cdaca6dae6027cdb6354d2c2332b2813ea6834d8f594db0db51c286b28833fc51c534a1ae65bad26e8b291d16916951ce12fc234294a1050a9ab98b28e12c62cc41855d1d0215b363d6534cdb4dd9507a91d2ca698bf0519bac183758f2d25845cc34e418a114934cb15342c55f02dac79751ded99a61bab9851b06b29b62be2866d93e1ba57d3b14d10611d2cab9a6e57cff61ca7))))
(br 180
(br 90
(k 8 15 0x8d0bb27460c34431c688ba5885d87396216e64aeab682ec324e728e1412ecb296eba97a2be15b30e34aaf9a6d985b9e618e7f83045ba6215f66c2ddb317560c6056561cc928e9e850c509c234a1a525e70ac60c89b534a7090a6259505ba225d96f11130e3062f589605650b73d4286738c12824bcb09895b4dd05e8739c21a64ecba926d98709911ce2c4bab1e2da39cc91b30bf17a39c64ab6c18d98c092a33e312adb1e2b62b6c795208569427ad2aae34ac484ec694a156dc52ea409e61793845b439d7931460cc94bc1522eabcab61e62c42ed83314ff0594cab62382c48b8a7a2c697ab62b6ba96e1ad38a60c35ad8b3e388c19d90b29d560c17ad2b2234a9e85e4816b5b12142dae28c1aca695891a33042f432cbb1a53242f464952baabe0b9b1218925e54ada645950755831a656c255736549eb62304192caaea1b160c6997516e4bd7951d1d)
(br 96
(k 4 6 0xe715f2ca6e8c1a7a538d1)
(br 84
(k 8 18 0x2bcc90c918325e73817485344750c794739c5e91625e0ba2f46d94e122655412842c44bc39c19d2625093b1ceca9b6538a6863b3a33a5359506da76d28cb306a098a14e5e8628bd17e05f8db2f432c4598acf85e8c52bec185f8c56254105fabe60c3065ea8e53b0a0b70699c22fc449b6ca92a02fc53996bc8658b708936cafa825e8955d51d1810a312f28e4a8c506d94e5b84a942ca8629830a10db30a42842b06a09a5036cc529c31429c6cc8536c97b3a28e4ab2a8e9ba17a9e873869aea0c51622f41261ccb132ce70db34c39c5e8db374a70648e72c439c15e7386f5bf324b15346d975344f5)
(k 8 16 0x11612a5087394111635aca8565bf34416ea08739a2d28bc9424282845b94ec084099514217a36ca71a25d80bf29c32d41214c4b0a0bf5e461541176ba84287397e17e0a11cd8317a36c36cd329c14234c738e632d413146145d48b2c42c473851c254b734c7394e0c560c284db504e10c50c1b62c28284c55342845ccb75d4c9474504564d10810950db20412a4096e53837e42b4a2ecd1654dd0e74f429c29cbd02c624c855b4e73442f468a6e0f31ceba85d4a116e6d8b69620a15d4bd5041b6688b1374f5))))
(br 96
(k 8 14 0xb89a6c39ce57cb518116a3021b515b6b4c48c4b064f58161c60cac9a2b29ba1a33741925a8a188f9830c51b660d81594dd61d6d06993716f57cb55d412a1835948d14ac68b796a34a2e626eb28b9aea16f2dad28d2aca5d55f2d5a30b695715b27a5ab020b5302a18c093d34c3025ab06af8625a31e65cc699811b64f4694c095f60d650254e72d457cc90b53457561d1d15f0afb1a142528b55246149bab210a32c6e84bd5f2d42be5cc8539c1b627c27d8337418ab98b539c13e528c5059b125a8c4a5e17ed58b957d815b4374c1a7a23a2be1e427aaf9425ccbf16a19650c6282a47528432c5090a13a50c5b4751521262a4c51592840f24293e10a314b769416d21cc516e5a9ce11d57cb982b242942274499ce0a10a157c8527cc95d4ed)
(br 186
(br 90
(k 8 14 0x6598705b5950933062cd870b32a4a19ce6482f4739a634a30e59459ade30e5b8a932465abe16d2cc0912dcb68b9302738b1a8262862abe166638bc8af96e31458cafa82659da0ed04996ed19412e6658799a616e0b296eb79472be6045d97a0ed30e2a55f15f2dd3d15f282b699228617aaf8cb18a1954f4a91436dc31416ec894130edb85b95257d6d0b19da25eb68658d199532476a7a1525eb4a17a1da2f5a518a30eb69432bec09ce7a839d631960e750cc90e72dca38655571e6366a39a62860b75ccc3992b28654c391f34c5b469af2ad83465b8dcb0e6487384996e698cb57d1d)
(k 7 12 0x1a68e85b541314688314e70c55042fc39cb3146649da13e1622825e9a61ea27a5e81e463d4132a24d4d3140ee504c53b4e722c0db39cbd1431412be5f9da05f97a8e9a617b1731731acbf11e2be282b99667687a8fa6496e2865cc27c3d4e70e761c8e99219b5ec8e8db1636253709f23a36d5f05e9a645861455d79534c513711d13e768cb18a1b66985e4c3a9a47434c629ea28657c629da7394e0bd1da3156316315f3154d504a1))
(k 8 12 0x5199234cbd12f2e630e5cdc50c398939ced06496230639c7152f3b4628b957d6d18330e306c495f32213e4ec7395f30615b1d2c3b12b29ba2b655c61d5f15712f0ed5b4524bcb560b16ad8757dc518732ab882e66485b9ba4dc1bad5abea4b6230e30e4c5910708c516eafa5eb287055f05255f3b4374afb0ec189b861d8357d9f16d30e97b128e83fc0e956cff61ca39ba32c648498b734c58c1434c4c3a22b2850d65584a383758718734d8939d3d))))))))
(br 111
(br 160
(br 84
(br 118
(k 7 12 0x10a2a644c28d672b4b18b18b1ad62c6b3a9a2c60b958c2b5530ad30c629b62b659c2e41bc4d8a68f667ac618ac3a2616d58cb39532fce716d1632a618a33c51b2e366778a99635b58f5d454cb58ccafe0bca26ad95361c5b4d887096d2b5670385672da2dac895ab1a762ce1b6142568d396f22cc385688b2fcc30a39865186db26043b2e186b68b30a364d675d42ea618284db64c5d4bf54d1f)
(br 110
(k 7 11 0x11f14d322b18b197e0cf2bcd30c8ac610b645871a6518a99870870a528c32cff64c57842ce70cf1967f8a515eb185884486f33cd359c17ece8bb0ff2bc6586593b264216b385ad9d31e4ed9f27c56c59ccb27652832d6308134c65cb38b59a618f2d637ac65799e1632845a4b68b193b5fcc509705d1021026291620d6739d13)
(k 8 14 0xe71a62743a88d0ad0bf1872c63789d59c34c2d28f93b2b4db38423ea694a0ca2ea5696a32633a9d84e8cbac673861963284c3825cc367c1024d8378b936c5786d986162439a612e12ecf8b505d284a31630a30b527658cc367cbf0cfaf254c1ceadafe16d39d870e72da534578bf996b1850869996b58c38b695a15abfa76898b18b197d5748e839d8512e0eab69952ba33261cb1afa56847c58afa2b5b11131860af44c6659339c44c578b314630c970c361c5f86788f9862bcd367434c58c58c598bb1a6c79ce1a68f8cb0cb2bc27d875356703ab7214a4e8a9859cb19ce3fc6d8a5196b68ba1b31b3675672de5ac59c85ac6be81a4b1afa33a1866757d1d42e95a11f31eb39530e758d4d5d4c5)))
(br 72
(br 177
(k 7 13 0x2ca4ec738a115d2b4d50d334417e6d856b1e16230cd53845945b58f2d40db26ce70ad16a65856942768b68ed1aa1a6678a30a138439c09d29ad99726984d95a142709b60971ceb69627a82f28e8cbaea595990ad07390269c2049d0c7b2e76aea2ea1c2c7a9a0d9997204ad5943b46d8ba965276408594ba8da29a40b1eb6b5a10a34c4ecdb18e2762bc698de1b6519a2276316b297f574c5)
(br 201
(k 8 12 0x166b382ca2a92e2ca739b62ca2fe614c3ab65742d4cbad6898509461852b435a58b3a3b43d48f8588b51daa9aea0831624d873a266a84b84b8db2d6ba8d395339cc55b42da146ad96564428c31c2b4b12ac2c455966b38274569566d9c20ce979664b29ad2da1536b5750db5745198a8581625958f20415a10e6290235433a40962b38c58870812c5530872ce2ca58ad611d0ad354b111d28d470cc9aa2ca708d11651672ca47cf55b45955d0f523e4e82b51f11f3551d0aeaca0b29364095a2ca4c82b5652c4c536cd3)
(br 207
(k 8 14 0x69c58b8623ed98e70589961b32046d8ed47c2da3b5a739d6715d1aa674b685f8e731412e23e5f8e73157551c15e8f9755bc1f2dcad61c356cb3a7661830c6cce719e3d433a6a8ba0738cf314816856708f821cb93d439cc559cae9b621639c42d8f0ba3363667a82e5b31aac78c536d5b068ace2fc1367a9b62c56b0519a75e463c33da75b4b79752d617e5b4372439ea08d6746749d3143326d88b0d398a408d12b56708fb16aea8e69839c34ccd99e5ac1a63f8b68d32edb316b366cb82858f18b39d0b59c59c85a7631e2dace86d8d50f55acd31992fe17e6658f09716a5786d98f34c2d45e5a761cc556d13)
(k 8 12 0x2d62fc2ca1f2baad66d8a30ae96d216b5a261ce18ad68d30c364474cbc828c4698a1423d4ad0db1ce6a8738db3459d44d5b16b22e39c29a7a830a6ab1e56b66166366698738b2b2e618a331430c34cdb0c7162598a33840db31e69b6611f6ccc30ceb1e5fd13061b72b5ada0c527661851a2685ace22642c314314859b66cc6cd8f1753b4e71670c51c26d8559465d459cba9a67a82fc6d9c20db384c51696cd3b54c0c52ccdb0c32c45f8574db2ca51cd3837ac5acec787aad6698d88af13a61c2ca6286d9ea6994619b31eb690b2caba85b51f1a61b62842da6d9ea4d86996d11f6e4c354d6f))))
(br 66
(br 204
(br 177
(k 7 13 0x1da63cb58284ad36c23a6b4c52b6d986d9ad1c2d283d4a31961ce22636cb31462f26586daca63cc565c13b36c81142322709361b56b5751b318736c36d6716732264d8f0ad23aba84758f5acd30c396b57459d1d2ea2b459cc78a53750b)
(k 8 15 0x5ad5d066cc512e3667399744c7086e58b2ea69cce8cdb1e15a374ceb6631eb59a6b3b3e0336c298a898ce863d9d5e4b496b34cbfb3ead85e4c52eaa9844c9dad61b6b2863cb59a61ad34db30d33841763151342d6702bc4c98a8586d9a61a642c7097e226588a356c3b4dc8f50b4b5a5ad9d0db1b16cc3150b4ec644b3b1ea9b0e0ff14ab396b16a2c42ca13ab38971426d82b5672d263c33cb4b2e5fc0af65c810db1da4b8ce95a2655b44c284a31532ce5ac28eb496567456962628518284a30c72ac2accb1ce20d6709d0ad0cb274ab2ba6d9c20ceaa651c59ced314b5aea17963c54cae9651531532b58717963cdb0c79b6b58ce8ce98a33a568b5aba22631e439bab38629910e159c65d751673754734d93))
(br 180
(k 8 16 0x67c36c5f8a9963146162698da574ad0778d36142c45c86cce71bca38db5b434434ce10e11a65084d912ce9aa23a28e4ed6d2d454c14633a55ace29a58cdb38444c5185c89d1c21c2569b66985c829a6d97519e5c85c9c217256b5a15ac2836cb93545d46a96222636c6384b8e711a589a2b69ea1a61fe2bc15e6a84099e69850a16b385d8ce8ceb1eb68a11a6899ba2762a618f2ce8987f9461a66db26e781fe5b456ace63d932fe146a396b5d427618f2043fd5b2bcb5a2631e057902b39ce33c6d96b1b12d6a39a60ceb6636ca398f59cb5aeacf85f8699621a6594db5bc0baa98b114d0e71cc15aadaca6d850ad61b69d8204b12d617226cdb42c1721cc379b66a8284db27c44c284db3fc17ea98db3858705f97f6cc9d8b8ad60d0a76276d68a15fcdb0db1ad1b65699f2ea35a98b1e14215b63c5d8cb8c7ab62ecdb39c32e7398f54c54c6d99e04e91d6cce716d63d0b0c78b69ced99fe4ed6758cc5)
(br 48
(k 6 13 0x5c84095a15a2943b56d16a2e46ab0e07f8a52d66eb0a0e49ba408d55b49d0899ba3545f90b2bc15a85aea0d4ace62cdd0204a537433c529752d4204ed1aab68f958c30ea99de15615a4585195e17e28d870bf58ce1)
(br 36
(k 8 13 0x2de1deb88b89a6113354099354d32d416b1b4d32c43b45895ab68b88a68599aa3b56d0b326216d63d97316b58ae8738dd1aa2fd6d5fd630cb0e116f275bd0e12ce5acaf06ea162fd630dd0ed1aa70b0e3bc5c4c684098f18f5bc3d4db16751ca99710e92ceb5b0a0813756534db1044d6d0a359c2bd6b15b14731eb68c78cf196b59a6cf8698bcaa65b56f05faa62a6bc8b307aace594d30a317eb687686996a2c4688d544d8713b13b5b45b4f50b6a9a0ed5b5ad0d1684cab1e2da3756558de1)
(k 8 15 0x11356cd32ba22610b62ca32feb386995d5ac0dd34d675c59f16d5d41b631ebaada34c3142c4628dd1aa3456d59c3855b0d32eab5834cdd0b50d52c56d5c593054dc35b4c99950ef6443746a9a61bab895d5bc14a47476ae25fc2e2c898b2feca865cc55d4ae82c58f2de1aacb9911d535aba98b0d6b2ebfadab1808934cb1354768638d317e354e10d337423ac384095d34cba96a1873b4614b1a3a30a30eb39636b420470b3a30ea68e786d9a658d5d06b5635fc6b58759433ac28c2a3a58829a4eb0a67476aea62831c5d84c97e2d4dd17235a1751b361d671535bcb5b0a574b186e975594c51de07393a2d4c3aa613a5185fac6708ba9852d61aaae859ce715d30a6a93a1532dec28b798a5ad1d11d2d414d36d852e27a8b896f2ce156b5965374d3065b1)))))
(br 78
(br 105
(br 180
(k 7 12 0x6aa8e162384cb30e09b10e508ab09b36c708cb0b507710e6a962c78204ada2618a354db02cd9758cad9472c4204384d559ce70db2d6674326a3aea1562de618cf99351dcf1671aa6e9ea1ce2ac66cc30c536c30c6dab630a64d5319319359c67d7551d1f)
(k 8 19 0x3d4be8cfada2f25f55b1791eab187aade196b5858cce8a39463266755306cc3846ab26e0ace56c64d6b085b82b18a69462c6a9b1e6356d042d8f29ab18ce82bcdd28c3756359c2166e91f2c6c98b3ad6be8be8be8c7b4e8f8cb1913d56f2eae4861c59d7d2ea5acaf16f2c615eb58a38c50615172bcdd59d8f0c5ac615a3156716354c5f55b39c31e15e1b651cc359d8502c42fcc51462e4c359ca386d8205a730cd999356d7d062ace54d7547c5d45f4a3826440a3e6d85caeab38c8ab65acf56c415367464c6dafa5ad5b1ad0f55f41746a8e10d55e4beb3a15e58830c7ab0a2fa5ad9d3756711f1935f4b5aba18f33a33ab3b26ba82b4629ce284374f558d99))
(br 133
(k 7 13 0x2a628cbf30a2e4e90749635f432c2fd1f15d1635f4e76c41b3675852d633abeb3229a5082fc36ca11c2ce94d5a42d233aa9902153204bf5d4c508f8bf3a46299d142568738204c32a68f93b1425a861d133225b46c467d9d5a42c428cff14a0a532c44d8f64c6cc6cd1f17d14a9d874d1f61cc359c17e588c314a32c2fa408e92ce1fe26d8f39d6318f187204664a554c31e65ad61421532951f5bcdd)
(br 112
(k 7 12 0x19631ca10bf9872d26d9860c567432d8f15b30e9d9462c630c2cc3e4ae99930c2ccb185bc8f9b661ad2508de3221463791a11f21c1aaa39623a426c344f523e4ec658db2cc116589861790c71862b5670c754cf528cab0a30cb14233a7a9b63a483163051cb3354b18c32c4e7)
(k 8 15 0xcb1623445f87a868a9a1133741965891ace8ae9aa248c88c219d08d1a2cf9852c4ba854ce72e423459d4d17d29a614b117d1c4dd0f52b40f93d5c52ea5a8d55a458c354891022b40bab48ad2e4644dd0c333a2b4ba8810a39ce1c4c29aa2d4204dd2c49b0b19ce32eba8b197553465465d7d5745acbab3a33a5d56d0b39020cea265d45d4bf204c30bf36c6a8c38c2861b0eb39751675745d4c3aa61675f4baac673b620ca97f44c5f8a35f46746197d30e65c23ac299d64d6706748eb0ab3aa62ceae86c57d58c33a6e8a10a136d6b16319d54ccbaeacc81bd1304097e534c30c315309b56d130a68d22b42eace738a308f90227c2c6379ceba81bca13544ec4ecbf047c4db3a0deba9020ba5c82fc37902349ce0f633a5d4a68de28c28ccb284db5a4c5))))
(br 105
(k 8 14 0x568b29bab385fac617ea988eaea1ba6c4ba9621912ea5b4645b1326b1842d6d5a439c4c8d50cf2b4858b69561ea2bcdd59c3742e86e9022b55b1792d215a3556d11d5d55363c5943747ab625d41621866e8f559d9f0b398639d8732616739c102738b118b1625d42c56733d8f0dd42c61ac618f33c47cb2a161d22c4e756d7d1b33165b4575b12d23625b55b0dd3222ce588e964c16764caf1ea32d6f0d9ace54c65d935d547040a2642c438ab0b6b1e0af30c55b0e5bd650dd19f1ba30d133d415e588ab32d6b)
(k 8 13 0x7f8c32d64ed130b135423eb38dc8c9a3ea9aea1023c27246e9325a439cd50e71eabaac615a2262c4d52bc3726191f07c9860c361cb79532c65997e1422c67a84ecad2bca305d1aa5889d9d2708162c38c88ad30e508b189f3a42766189d98f58c438b194ab39ba05958728458d8f18f2cab391f3759915e5d50b17d17d2d65c46b5650f50f56b46b5652ba5c5630e91622344095ed88d68408c2b627697d5d45945945f96758c30a594b1132d884c95a0cb9027697d5d5990c308144c51818658b3235a59d630b12bc56b6208159c3a8ad2d65f5755a4c5))))))
(br 115
(br 190
(br 90
(br 177
(k 7 17 0x2fe23ed9ace64c59c618d369c59c69b1e16730cb68b3a1634d9f02a4dd59c68b222165e409d30c67b6642c5d8d359c6cca18d30d398a6190b5d42e8698c3264609621521365882e8c309b21cad0b35d430c598d326460a7a18a2f65984084b34c15a304cf5b42050b0b326d1307b0e60c55fc6cd1f34e618bb0bb2cc8597e15b3e4e9)
(br 161
(k 6 9 0x1752ec5d4d332232e66cc355c65c6e44ed7b1bab385d4a933231a60aae9e86fd671671a62ec59c40986c38b3aca0e21526187a8c527aba89905393e60aae5885ec598c359c2ec618b355ce9)
(k 8 18 0x2f63a45ec2fcbdb66b39470bb0af64426460a7a5d46cce955c02ec812742edb3135305672bacf870d9f51c152d9aea0bb1355d4cb8604dcb6665dc359d871751755fc26d8756c3023046e57559d7b0ba9021365484e86287ca6aba90e1363141c44c97b28e5798719b13551d752fc264549754f410e579d20873e459982ab9860c3b4eba84787315e2eac584089930c65c9a866da778c2c42c58123e11e235b96cd9f08d1322ea43b86162204d38c35ed6728e1361322c454a7a18a0858bacf837986548d107113213aba902438e955cd3157059aae74821cd35d593010269b261d6bfab606191e25c858eb136adb0e15e34e6989f1a236230d8718719f4d57559c56c30cb39871a60c156d6d0b39a6b2b4e2cebaaf618614e14e658ad9864082c48134c6e4c689b2cc2ea628cc9a62cd9709d0589026989b42c3149f05898a34cd155d13)))
(br 84
(br 95
(k 6 11 0xd9aae1352bc4da8e11f4745342ea2ea4da8e59d7b3b428ecf95730e28e56cd3aea06f5a57b314c305fda71663662e97b314204bd99f2ba76834ebf91f31447ced30c2b462a1621626c26c8137563)
(k 8 14 0x34e186ab82b59936634eba84e8cf98a69ace0d3186aba8618b2fe6285b4ed0c317647c34c5d3142ecdd59c70ac60ed286cc9751a61dab1b2208d2cc06f0ee5991a26c3e9862c650d750c30b359c59c6d1432c62e8b38c35341feb186d0ba17f734655d4c50d8a3e59ccf8b3a866e96206195a379470ad21c7a85ecc328661c2b44d8c897b30d630b3304ed0438cb58cdd0c1060ac661cdd17430e7a9431a60c11bc2eac658a7a15a2fe474c10abb322ce11e4395b09b172ab9a661c1676ccc30d3986adaea2cc1756f55750cc50ad18217231e67db91b35fc216cf8bfab64d8a69622ce5fca1aea62ac61672d20d220575274315630cb0a19692c5751f42749e9322ea61d4d069142569ea19733261cc30b330430db319164c15b65cc35d431450ac61975d4b39870c358d433b4db))
(br 78
(br 110
(k 8 14 0x1020e6bd88fada0409d24da161021822fcceaf61022fc362ad8d88c118161d672c5350c3ab60fa2b2358bf5ec9b09b58c264ac86756709956481314c30bf0bf58c9e86cc2fd3530d671d24183a56310b2c59305ecab1861025dace0812f6618c108115668ab213227c7ca7a17674a86030dbf5ed67065ace8599716761cbf82fc7f03d840986dfaf618233258a160cb42d9755c42c314bf58c20c4d4c30b134427cc515e17f30e618b126c204bf56d13)
(br 98
(k 8 12 0x14705c9a61bf51cb32eabd8688b3089b862cd5d102ab82055730c204bda860c35fc2058f15d42d630898ac91aa68e110210236c89887113169204692b42262fc6d9421b65c8811741811a487163204e9050902ba9360d2186b38cf8698c359cbf90e1b6ad859c812fc1826c59f30210b674a6af65fcae8408d891a6545c822c9f5fd5b44c17455c815d53506999351ca1861ab6132b184587307330e6dace2ce33e0c6c78acafeb199321c4d421c5d0a197f0a4815d4132b18813a51f)
(k 8 15 0xd10c161d670c397f3055b2ae2ce34ce10290b3a26309722da17e302b688d2e429256a86037af646836d632b259c74a86609da0992eac683f8d331a42c469720bf27a468574baaae59cb1b1a60859d8d3843a4688b1a862ce70a3e0d317e748749c24da3a0e10b31bd55cb132c5c82b4b950c32c36cbb58c1f25889e8a48f91672b6d8962162408e22645c81c240aae162bd8cca6a2f6c395a23e36258ac60389f22e543102ba986069674389751322b4d30870b336cac8599432c434c46932162b1975344f5)))
(k 8 16 0x69cab96327a2fc2347046d08d614a4b721622b64389f11e10e22634906162598bda861166186989d97b16756d131652f661827d6750c650db14327c578b108b30d5701164fa26ad97b1435942cc3a4c355c50c5ed131a6b394208b30c59cc38b8af65751311321c5f91a9a81bc6906f1d41a425c5690e0dadc9130ad2fc8d0348da286379420b35c4166b891a11a3696211a1165fc22d5b19d2da56d7b44c2355705fcdb17f22d5b28e55d9308d10e1425c9a62ce61c2e55750d350d1264c51631662b633c5998a2ce0deab8b386d315b90bf13d30c234b35ec59cc384f8b31bd431590cf44c11aab96716727c2b57b50d8d3b415b32c5d82c48b42c4cac613e216469870d38af59d7b2fe07f216458d1039a1665c9f55cb184d442cad11a5ec9f08b2c43149917f25c57ab689851c5dace1ac51c5646b04f0d69e9135ec07d2c459ccf91a1d2bf9169a9860ac9560e6b38ac9d64f8469762b2688c350cdd))))
(br 180
(br 177
(k 8 16 0x898a697e32e2a68b90b3662f69dace13b2b461afe0c547417e9d8628b16ccad05495a21459db3374811b10b336234c8596216a9899f19116770454cd995b0cbace5b54d1bcad0c59f21bab39022ce4f444c810bf2263666c5672b427ad8a62bf88e8ed8d33d421634c8f16d4c426cb3142216b39aa0a9174c5102ba842d750b317621d670cf88142d1364d8f025d8f15a6089884ba1618f42d9f0c7a62136cfada136142244d32b4d50b91622b4c79431b30ad63cd30c8a9a549ea33e4ec654d8832db159c5b59363c32639b0e31ebf8408ad59459d4d314db0c50b38c50609671d5315b17058f65c5b4bb0d9afe3b6c7ab60db0bb59cc51ba859fe19f59c1a2c7b162cea18cb8c2b1eba86e98f23ac98354e1030d675ed175fd59)
(br 189
(k 8 17 0x3fc6cc2b47097ea3858a7628e4f4d3067ace19d275470b153451d7530c366c799714d59d132860bf56c9e9132861661767face14d0cfb3a4d8e2854a9a674c30d3304cc83146a9a6ba8116a6b7e4f4631b31ccb10dd18a5f99351ddb02fe5fa7616d29a2fc33258b7ec88df85797eb3a8e598ad8ad97e15a152a68c151cc306ab3a18aa69a650c63ca3a7a1b356c4eccdace89b820698ce8dd44d8f56c32ca6ace858664689ea15e1a2c99ba34c2ba23a5759318656834567534c5048ace20c575131666a8c98ca95a13d3d430cdd7142b659ccbb5a28eae82b478ce393b51cae966bf9aa32259d4d27459c614dd0589bac982c5931a66a844cc9aba344c53043741021022acaf0ad304698c359c2ce60962df8304dd45d431855d559)
(br 207
(k 8 14 0x18a6cc22c62b1e1fe3c689862ab20c5565b310b116c7ace05890b674ac8db226c784f4ce8ce8ceb66b68ceb8215a314db1131c285b1e19b36d4d0ce9ea3155959cd31b923e5d418f42d750ceb1e698628e15656764c2b27091330e2b630d7f3269d870cad82a5676cc9d02a4a6acee195e0f538459c5898a458c11972daba81b6d29811c2cd9710bf1ba15a5d46088b33a58b66bf85d45d55b70c18559d3d18f5d42c454859c8b1a2acb3ad99a60aeace6997564d47)
(k 8 15 0xb106e8c52a6a3ab662c37e74ccb98634c30d5b09dab689818b34c629b62012ce6b4db675971c21362fc2ba6a9b685aa63a61bad885684084e9b6d8aa6d9862826c4f95a5d409b2b45d3144ecd509b644db27aa1b0e06291a28e4e96d1baa98ad8b3a261c138436d0b226a985d9530bb15342db16cd8763c0c55649db660e14ec5c5c361c61d135fc2ce6e82ceadb1e1bb63d535b4187062902c7a26ad9531530d310e15a33d130873847fb1eb38b88c3aa618a34d8f36dc1089b0e0c536d531b31b65c46e8ff59c59c6d840a26c7a1618a34c2c59119d1b6b397551c31e4e865cc50a39a65691d1ba15a59c61434c628628d56159d51c9d73c4746e98239e65c615472feae8da8b38a9b3a575972b630a4746e8709973154731e0b13857f6643157556593))))
(br 195
(br 90
(k 8 13 0xdd2da2a68986e8b15945957508f9862ea59885aa65f8136598c3286b886189d8ad986b197e286a982ecb30ab2c630d712a67485987f14e56c3155344ced09e9661632cd130b3aca619fe0b3b6655ca99662b6618b383b89b11a698b2aa60dd1c4305c530cb115b18d2da588588c354d750c30c33b46e82b4c32cc2cea195327ce90479a61524d9530d52cc56cc30a99669d84786a9662b661ace89a6a06b34cc990b17614e2bc2fc9e89b2cc6ccbb216ab8d9857ace0b1204a72168984d823c4da26698bb15609b44d9356c0a942cc9a2605d29cd30772ec47cb358c26c2ac5d89b2c49e8b390b58d4316313656c5584f4a734c26d0b54d8f)
(br 110
(k 7 12 0x58c5b4c30c28c298261861976186408468733fd67056c60a6a61b3e18617b30c39b3e1b326a61ace54cbf02e9762ce58cc10c154c3fc609869e87f8af18a26c50c3b4c7ac65d8b28b28c6619d20ad9165782c66297e4e8971912ca2b6bd98604098a5f95218a2b6588bf0a998a284a926d13)
(br 70
(k 8 15 0x9d30c122b395a0432cc698c108b2ce20491314166274488598c3176549eac884ed571b359c29cad8568c542d530629d610b2b58f04e873136629022ba0c52ce319767685d85d9da59ac61da26a15b1bc9a922629865f87a834cc11eac786084e8c115e26d8f3547f8548429825b45c5433b53d033acd99531edf8ceb2e42d67085aa6b88a99672feae814e635b30c542d8f32a18a42d531915c557076aa630a30a3042b4d542d8f58c0914d4d504895a6881e15e4811245e43f92262aca1821065f82e4d506d362244c526c594d30ff26a594c356d13)
(br 80
(k 8 17 0x34c619d209f304304d31766d88997e0fa588619c208144c16369dad0815944c854842ac612e608ba6d82c64d8c36b4102b2a262262e8b12b459cab95b2a6ba854854c34c3992250c752c60ba548c09326d8c0962a698a4f45ec59ce104093544cba80ee2e89b2ea4087336cc527404193a26c6f0af1629a89218f4f45e49a85f84d9351c2598de2ce5593acc81bd3d304116899220c526c0b18decc9364e85c8c22ba60827cb91362ac5f8c515a489b66a82a66193a29a2ce4e86198a2e213ebaa860ad314a6ac62ca2b458cb3975274d336c2b42cebc96310254cba93a898b8a7a13d36c8994d2a4f51131522b661829a5ecc32a460b2e1572cc3a4c319359c3546083a59130d5315309d15a6197e0bf186ad97b2e2574b3a269a85d8569821d2618b88c34f5431430db1cc0e66d89907315240a261225d4c3314ed)
(br 50
(k 8 14 0xab0bf09134ce90e130cad08f9ea0812b4912e45b42b54d3441ea2c54d27a548385351a24e82ec61870ac6594ad1a28e8244b928615ab684e9862da5f9da0993d474826cb90b915750c2e56336ced0b19da5f8176488af2044f8b29431ad1d2b19b65341b630d632fcc50f50c13b4264c544c3b44ea7ad2854830c910bf385350810a6b0a0ea9a88124420432a408b2aa64895a1531c22c4ad1b4474ba86da9a548ba854a9ab698a1760a953442972314f5175058aca1744f8558c354cad304102628911432ae58cc115b0e9182b186089f59cb93b5b9)
(k 8 16 0xd32045f8699621326a8a69a217e7082f29a8c321634d5b0811a2605750d326a5fc308d6b6631eccace0d554ca693d13d186ad9c21aa535632742b41b6699ea30a384d51da0d32a66a8a98f52742aeba8858d314d32a5dace1a6b28698d510b2fd532b459cba8d53b5352440d39222b64d9021664c8c793e628c106094d27655c7313e6d8bf9792740d526458cb936c2e49d6442cc608609aa1aa5c8629860ae98a4d965265130608899226a82156312262885876af63149d2fc2753d69451))))))
(br 90
(k 8 13 0x5d45d45d4a91955ecc304f5475d4d39a61a6c9ab613530c30d750af18613a5d5135ec5d5431ad17b6342ea2eac7b3eb69a623e1a65d5650d35c435a69a8ec9ace31e32659c9d076a6a5b5750e934d530b698d2cc6893516d20419e2daa39712cc6882fcb34d45b4812bc27c50c9a9660a13b571143204634d10a99433b46195242c262216b3b1eb6aea26a0de1629a8da2a44f4b6a8e1626889a8ad204d355c1a95b49b17631e2166e9020a719e898e917e5985f844cb363c44c589a6688b38812a41524f45f8e95c430cb6aa62da2ce5494363ced1670d10b332d8f3fd63)
(br 78
(br 177
(k 7 10 0x14d13b6841d29dab232a34c564e12165b55302857f7347057927627655d95070afe2dac997554db30d32da42c5d4bcb2ed3823a688549daa6867d7b059b9ab69aa2f674870869876952a6b0a152734caaea0469a6375856c58f)
(k 8 17 0x4d55b286286ba830d5b2a6b6830d471b30e117f3742e4db4d4409970812346cd6d0ed2a462c37e3d59d0f55b5b31aa6981a661b7e1728599744d670e114d4d4b697514d33a604b697527a16236cd534c15e9a98f18f5b44d4d31355fd1356d9f0cdaf22f2ba8adada1da3542c5cb17f2ea56aa635a37abc869aeaa385698117917960567565930dfa8e336534186d0a26226675951bf35a684a6b862fed48859475d434ce906e88d1526197eb381c2bf8df93b2b4cb84da8e598568f51ba384c318f34c1a66654764c354688dd186a1ab20ceb66698ac8d999551c5fdbf30c6cd1314d22620cd9b1eadaf61ea3ca6544b94718d3d57b0cc9a515210230ce1674c6af21353d463d9f102b68689355d42ea2846649b354674c696d175655351520a24095a3322ea15abd95250c142baa6a172b69da1d254c2fc59c85996898c7a8614d132b682b5995ecc337557))
(br 72
(k 8 16 0x2f658c8eb0a1670bf58c6f1592c64d8bc86195e1422f25ecb3962698bc9650b3065204af14716764c2b6b39475ecab9a6748b39652a669c22d4d1a7205754d410e9a91334456c5d89a8da2261352c4d322c22d630ba9674d4db142344d52b4344b39755b408734c2bd130872265688997e15961468ac66a8c297b4748d09ab1a1a65686357955c162c6af619d31abcaa608d6755b18d0ad55d652ea1626b4b287f8db63563068aae2a6708345971b6b18b39132ae54d350b15ed4d1670578ad2351314708d59cd3058aaea9854aea18f2c46dac6b69ea0a14d45d42b4baaf6cc82ea9a95a45863c8d286b1822cad5b436c2b4c32a4ed)
(k 8 17 0xd1050c285355e48d0898bf59ccc95b5ecbab3a0a1362a6b0a1631752ae6994328434c664b1af646a7a0d16656d0678bb21c4d8a19c210214e5883a8811c2748b3a26698ce828b2aba8204e12bc5c8b38e11725d421caf344ad14d0ba1a25b49905d2c49e8b18e12f20da699422b41c234458b32226578345992b65e4d30b12f2b18bcb62469ea2ce2862b2bd9631a674834ce920458c9908d2e51d0a12862864096d1810a9902cca6a26a0e62c62c6cc9365984d9326a9da081055932cc8ccaf6468748a12a658c9b0b1b1e34543374196588b9036ca12e46d0a6a264f432c535631765891a10e0a1385352b41b65686d8ad17e2c54d1131622b4b191a688a389e99e2ec2ec851472fc19c10c54d631d4a69862ea10221c8b1432f626d632b42c6618b18619165f91a76889865ccb19320d671bd2daa98b3a8627a27a5d865a26167534b11672fd63374a9)))))))
(br 110
(br 190
(br 96
(br 97
(k 8 16 0x4193d05da263b8578ad9631dc8709b0ee50ccd11317617644d7b07715716b5957b1ac089285470abaf6358bb26c1a41d2369122261765084ed872ae3591a858898e94d4176bd82ed6761c1c49eaaea193e2ae0831ac20c4ca2650834a7a26a3b98e16211a1f5670c3aca1b4e90594991dc2e24684c9a64d4b294211a4f434c34d6b1dc1dd7f09a8eead86997b0a142d5715750d49037a1651c4d57f4ec5b42c53532c3516303b8cb59c1ac3887d4d44d834a1627655d432c4234a18ab93b42d5909726a8988588d1471b43086933430e4d834a6a0c2859d22925941bc890e91421ac7734c451430605710da9eace2e24f5130691126681a5572761dce91948b)
(k 7 12 0x174a133461d3b1360fa16927a3494922cb109d8a122c2c4a92342a4a18a1ace2c4871872ae44c61d9327d0b16f2b610b19b1fc9f2de65825c9f22c12e458cb2c4564b3a8606b5ec5ed8f1655bc1bf6756767cab0458cb2c5633fc4742b65acaba264f866ca11964ec4191a10eb18ac843976a18468ac93615950d1d2aced))
(br 84
(k 8 12 0x17e5182bc558d896228d4359c326a383aca30a34f55b2d62866cd570cf1fe05db3e559ea28c3fc6795eb3b3227a27a5199f13d162a185793b1462766cd0b59d870ff04d95a191196528644a555d4d42c7c87f8f919e4c855cd8a1614d42c6f2d63fc67962b1851c8716b2ac51cb1051caf01dc9b55c4d4af67cb116b2c653456cb1b222b4cd0b5a862853d03b9472c44685584695e668ab8a395e4396359ccf0348b110210232cab067a9ab18cf95721ccd42cd3)
(br 102
(br 204
(k 8 15 0x55ace31ebd98714364c12e58a261130f550cb109b2842c425ccfa86468408b13148b0c30a116b28e588fe102286588619424d84f84f9862c413a5ec7a986186679022867c91a0cb2ac59c2f640986508558c39422ae4b9620a12343542c2c46781964e9022c4c33144902856b30c23425c629021672c4a142c11a61a8e1a220418642c811165095611614640820c812844499e69b3a09f284528d110b0cf216699020a110b27c5d1a20c350c30c33d6734c1dc5083b8b39961865096a23e32a164085094ae0814a3d48167468ada28607734cc305088a23e40a1623e0d31dc658f520444ada5895a14233c1a62e95630cd28579f21a611f42cab1f22ae47c3b986408508859a5204a50a5314e9)
(k 8 15 0xb1186a1850c492343a4c502cea68e92acf908108b10250863cb79025c4ab9620ee2acf942c2cab396f2ae3e422c4688945c362ab8124775bc5bd692b622ebd9021122164583b9572056b0f91122054730c2345a80ba559165082f65244929a508c51462d48103b9f2069284ab91f204b1026cbdb821491256d204ad33cd308305f88b42c4d94330c30d6d14a102588204c30b3aba858e49f2a68698b10bf95a61ad206930cae97111f2767246290219e7f86190b2946a4f93a427430cad0a316a146167704c32b48111a2ce15e749f20cf34c2b440a1658b62b1850cab04586989b56ccb96f0699162bad617b28656d6b27c34cad8c52762deb6b4e61855850852a9a2b40928f8248ee5348130d1719d0a3186092b694d234284c53fc2acb885c4a130c27cb89622941bb18a2d2b38a567456b822ae56c9d84face595b12042c630c295651dcf91a93025a55d42d87))
(br 78
(br 133
(k 8 16 0x43a266585083b8a1196409a61365f8ab1fe3e40bf1572dec88519915351f0a332c8114d17e348268408d25681a4ac8cb20410251846a264f5571c42046642048759c08112c438cc8de23557199645130ad15d30aa696930238acc8ab96f6755927a50859ca13e41c426c47c6f10e18747c9d8871965189dad234e32c3885195acc9021350ad1cc5359134e8f84d421cc3b0233accaae29a69cc89633328f94233223e56a92362674d3a76459626182b261c6930c226b39964f8535c91d21d2c08ab8e9664a5)
(k 8 17 0x638d891a27ced0d10cb2864f84f94331c264c503d457a8632cd114658cb13fc19d51d9f19d1353d4658bd9434ed6709a999264a1aae13b2658704f8a144c264ac90e2b25f8524c09329ea2e199644ac8691851a63229a869912a68ad0691c42fc2ce565a73228f8519ea23ea48c3a7611a314cb26429a1a655d9d2845b455d3547c1575ad353d426447cad5245b4529354ec2fc9a996589161460d24d9350e223e4c98e0c52ce58ccb0df94732eac99d1950a30c4de96372439269b22184645b10bf2b20b13d56b19d28428547665571a70bf2c6b3856c5bcbf34cb19435642b2699461995b5910cc9a658a3e286565491631356c4c3a764098604d9625a4c30b498651cd316950c30d63050a8e51821d471561a65d8a31570af6c47a8aba860a32bc508f534c14626a57932c0986b38524bf1760cc9ea3894930d3d0d33a4f9))
(k 8 13 0x27c30c30d6703bb62899624f40b15ac2169eb0e61861c618bf5ac30e50ab62d66c56744c33e61c9d8cc986b38285994f54319c28c30eb385193e2b5350b104fa7a19e58a863889b18a5782766189a8c52bc9f0c306196b3269a95e2cea19f2748b685291d2ca2c47ca861325945898a0970772c48113610e1026195a2950b0b28c730ce958c03b8b494256986408f90c30a13a48716722e15e13d1ac7723e302b58aba8e6187c87c95e1f227a3b8438a3204c333c99050a1626415e30c9933c21d470a11864096210e2c4b389e8579624c8e92acd3)))))
(br 195
(br 127
(k 7 10 0xb10b394608b2844ca2626a7498e14a1468582b48b14658842ca32ac3265591a66826c2848d44c7488996260856d3b146594b184face628b285ad670c15943f06691a7a8b796b5242cab38a6af63141acb7889ab6292594e916728d352bcc3)
(br 133
(br 178
(k 6 9 0x668a99365589904db221369e9aa1a73341d23b86ed5b27a5084faceb58c88c14d4c30810bf15a204850508e90e920599334a5)
(k 8 15 0xe930d6b09d2c42e94d0b39629a84d9851131852c5630d5644b3b1e05d16b27d8109b2ac2ac81334162b58c8a6a19f26d8f0c7aa6186b5a26ce8c08c0883186b39632942d6102898cd16b26a27c5ac6f26c33425cd317616d50ca993644c1dca363cb10b8a3a226116589366a85c48103793616a3b8c08cd02c46f22c3bace4f4a10a11d259c22ccd27d6b050b2232a2d6c09710ee588609d29a9860cd106162334c327a31e51b02644b18b598f0f9604186b38c790accada3025494aab85a9953221862c454a9a14626ac08b1952528588609a730d710c9ac6c78366b396363c2ba4098f2ac6199a8f8b6967167186b88c89360a35c428d6d2d259c59d530ee99523a334b11aab182ecb117e28d1363c17e1026695617e6446053d182334c368431eb68a918f2cec094a0a9102b18304b101f962669162fc294bb0d897154cab0a9956355696cd3b))
(br 139
(k 7 13 0x1aa1565a426c579a6589630ab2a658c578b197e1f22d60ee9a96269ace0c60b12bcd30d328654cab6443265585acbb50c2ae594509aa2bc1bcb134d3d0a696731e0459422e8594a1204d32a6558a533414a5888f8a5334204bf0b39913349eb42060ae20c15c4c0ace594b13229a9861420c118a4d8bf15e2ec8d0bb2042fc1ac62936116769320c51424d8bf12e0de458bb2c418a5949b1762a4a51712ca3025953530d13)
(k 8 17 0x35459c57ad618b3d41eaa98664a4b3ea188e89b34c59ccfb02b58a986689b34d650669ea47cb2b662a616d59d8b136286cfb361623a43586f11264c2c5432bc0cd34d6b0d32a64db1e5584f8698ae1a6ad856cb2ace9a8b38d35bc060916284a18d69e8558af0ee22455c2daab98214230437b022864f54906f26ab2916204b10c701bc6922c1a6348c7284c1026c9a916608ee74856c8b08b2bcb29492fc0ee368af0749825b43d5434f49f077116136cb82356d2863149f0d356c22c284409a62b834c775bccd5ac08b34c5245d8668e934c7718b2b6b6ad63026291f69cc309d11322c4d8c11633140ba9e8a19d23345f9f2146588d5059ce950c50c608a92c45f8cd0a9a8656d930bb15b4d476946558b88812d22c68f84088b2ec5c4b59691764f84e8609da29433481060af650c66ad64685a4b596d1aca18bb26c2d2b19813140d89812c4c89162d668481274748c88e927c1623789f3053530d3b))))
(br 177
(k 7 15 0xde548699b35949d8bfad62ce34c2b58f54c29aac86c4d319e3042a54d63c9d85659754c1a6c7867b2eb596231e35eb29fe1964ec0de19640b62c796b09dace18b6c48131e362cf99e1622a54d42c1b959c59cc5b1e5fdb13e46ccd089dab25fcb286e4b2902a685fad6618b296b0bb19e36264cd319f5aca9850a16c78564974ecd5)
(br 105
(br 183
(k 7 14 0x89b1e354439650378334971362bcb163c382ceab28b81022bd6763c704c9ab20c598f284cd10e8595631e26d53056814256b22ce81bcad102b3854881362cfb1e15d2155933c614c88cf850b222bc5b487675470cb8b2abaac87a8af51cc30af17b16562c6b1a51817049e8b2856489b3acd87c962c59852843545945799e30cc50cd50d6b)
(k 8 15 0x2cea98678cb8cf1672c5175644f4c882c46a8f92bd6751c44d6b11312e0ac99ead95a0cf3342b51315eb382ad3d33a59d470ce99e2ad6b63c10e31e362cd99e42c47cc356ca180668cb564ab2c42ad9b45c6a82a5b30af66c33457956678204cd06799a14255b1e21d0b066d5947c45d8118151cc359c0e2b826755b604a183e4af32ec5ad6cf86794d1aa30c6459d1bf56ca186a8578c351c2bacea9ab38cfad615e16732cb28579868b8d50a9102678cfad656864c32256b3aa396b63c2d66684d91315931e51ccd0cd5ac3e4af16a6783345a94231e1cd1f15e588898b13542bcc365d7b))
(br 204
(k 6 11 0xb8b26b384f4b3b2616764d1363c56d7f1930c35fd47062d590cb1eab3862a8e2cec7b26a982a51331e31663d9f5ac62d4303555933ea197f0cb23eb38cf97f5ac28c89b1e1422d6ce91f51d7b)
(br 222
(k 7 12 0x19717b1525accf0712c46aa2630c5bc32a5657b59d430b10689fe2c43fc85b624682ded891a618858bd858b0a63cff08130d950f511363c5653b0c351cd50a9861a7663d673e49d0cf1622de5b5530bf2161622a4ff44c2a66798a32a2fe5ed3b1ea2b28f8ad30c44c5644ed4731e4e84e98a6a85641aa9dacebda86458a396b13b186bf8c2ade2d630d8b14330a2d650d3d17e1865889da26bd82ce899712c444cd563cc1)
(k 8 17 0x16b50d6f18a18b3422cac0ade1a2c79821a231466c688ac98650cc11f2cf8534c328610a342336ceaba468b11a2286574689aa3e4594e28bfad63445ac3fcd1674342468d5574c15ec18b31e5ec81334564196cea16534a39622164f8588ab2867f8ee85646d2344f8e28e22f65fc0b7b36ce91a7145ed9532c5643159547c8104099526cad0a3a3ea698636219a2fc61b3a534f9061ab2226c784f4c351cd511306aa264f88b8ff13e51c26c970de58854ccd33e14364d592ac2ba5ecb8ab217f574b8a8e28e5658530cc10ff0ff16f66c2fe67a76898b78ff18a6187f82ad67186aca860ff0ad1bd1363c234304668c530d472bdcf)))))))
(br 105
(br 190
(br 102
(br 109
(k 8 15 0x16d04db7ead84d8c996215a31563286c78c7ace0c1694b6ade1c16c42b4588c68b1186bab2215a7085758d5942b419163c972c46447093a0ad6645890231a448eeab8588608ca0ca3722e2d18d22c4ad0692254909d14d2e430cad0d38ea204a90b90812b5650b3051b62618408a92b4893d40b126d5b2ea19b23c5198b0ad29ab694367c051b4e6198f136ad99f36662ca1b0e22e32e186e096d152d399b19f63cd2ade0812e428cad10b2742e4569120e60fe4d9621365483b85691e61aae8f83325a4ad2ea4082b4491142d2665c11562e84090e29257461c15ac3aca305c11c22ca574c5043b22548d218215a3488142c0a347c3b902092398b48da2ba44811e1cc4195a249812ea2d228c439523046930c11f26c6d1461a71995959d2ea3f85d459010b674a68923bb0e3683b86d1a43148125c18a55cb292e398892c4a1)
(br 103
(k 8 13 0x3e5b359c42cb2ad62d6b78368248a69f21ea1dcc32042ca408ba1024484485d1825348d26c26c3e41a467c8911a45867d492a56f08d15ac78c78f551c2c651cb79ea29a31ecd94215266549205a30ab8348ba5482e82b46d152349422ca1362e94d1ea46830cf90c11a43d48d2258d08903518a458204b7aca59c2a43f88b55c7703154d204af07f14703f98a3490231e5bc77040a9a459425881b59b0ccb363322bdb32042c46199b2a4534d991a2da59ccda8e50c18f56c8164c5642b4ceace33659d7518f56c1b46b481152a382a5a75757b0664b10692848b0b1234174ba9520490af3a4568a32f665c66d6719b67d9920557085b2615228c26d1762c0a3204468831912da45a166cd9f18b59c102748408c5b62568c8aea5358f58d1f)
(br 97
(k 8 18 0x43ab61a759c366b39020a369d5b2c68f8b38ad9672858108d0e92040a3205a72b459cb7942b28568449461025085195210214228c7711220c284568890509623b916df84090eab81622a47715a5d5490775947a84498d2bc62cb296d16f674695490a115d870c394233a5bcaf42c1c166c44d871dc57ab629261d9702b48b08b1dcb119f32e62d8d0a921c5b421d5b0ee4daae08b2c4438358876342f63bb4eb3ad60c115a2cabaade0ee2bc2b58d59cb1835844b1a2f6b7aae14d224628ba88d2841b4ad1528f8568af1875245bd570b6b3e1422d228c2f8772b422cc559c2b5430a914d12451aae0ad66c2b4495bd1f205170b119f0ccb2eab8f19575eca10cbaae5bc62ce197b67c224509625785488d3d455c11a1465d4a967d8b47d47)
(k 8 14 0x704594a4875c9b3e58716f63467c43ace16d32c33ad296d0690a91165888d2ace151c11f2b44da3a3365a424aca0a96748704d8cb2acf902a4249c2ce94d18246a2e33e0d22e56715e056ade409960a947cc78ceade1b359d872f65082bd8f10ead8b38c7ac60e653456942096142568c7b3eab8124a10d892e2bcc52ea534569020ee32c224812a42ce658cc8a912eab90e5882bc20498996589f20409122ae1ab3a081194aba9a2f2674a10b51567488f8ab1522c4ad3850b))))
(br 90
(k 8 12 0x5953d1d20892bcb10e90c08a11eacd9f223e55a8e2ae152204a108147c21cf50810812bc7a87a975292548264bf1622265d4810a12a5575ac4f48984d9623a47730c284578b38ee0bf2049e85f93d234439c22ac7ca2e0a115211a3b83b91f2ea4098627a16b2fc9e95a3a4e104e9867c843889142204579628589e88708752430c9e8872841464085191a21c4c95e08720cc8821d6d59c2a53d55c102508af081314b111319b226234810994f43e57516d59cf50b147ccf)
(k 8 15 0x6d8c898611e8e96708f4f4e10b385d21c33e2049b10e58823c8105d59b1a48e9360a142c8e90e6d84581462c48b47da72f633e2b4a6837af65d55730cc513d23415a70836cb90a3314136112519b656986186468f93d40439571a40da4389b5941dc4c962629b62ac2ca1520ee1fca110e22c2ba4daca3481fc4593621cb1314cf0a10831a4c30cf0ad1d4558a90c50ea588994742ca2265699e0ee6191a608c08438690e685866c69102ab91f0c0975102508ca83989aaf6348d891aab8458136d397e4088d47cc3022c40a3e619322162c47087095608f16228ce10368d22ae0e68f90262986568362204ad2d22e4549b62342e40e66d9561b628eba90e7c8384449b65ac51c712ea1464c8519692ae2ce58da72d651cad069041952568992e4c33d4564b1857b022de2de162c3ad6a48708b118d0c526c2cce11626d8c355c2de588e10b1172136708ab8e66d8264c506d9c2568b930d1f4749d)))
(br 106
(k 8 15 0x14213a5896b0b11223785896f2b6858c996733eac83585699e19e21c5882c57b1bd470bb06f33d6b04d8de558a386699eac825cf942c1c10db614c893ad68665cd2f2322ba99a18533c25d0b1b31672ad4709736c225754f42b49ead616236c67d590b7b22384bdb5a0174e16645688ae087049b067d59274e1122c282c49b10e0db26d99224214859f2ce85f8db534a163c15ac88c5aba2ba19d575871873e417e17eaeb3ab7ad6056b162eaa9b0e186ad81862b462bae6cd8758c21415a5097eb79b613d19a4b8334970db15e1b6e095a1b6628da0bcb26a98c9ad65bcef2e2c7aca0ad33ec795909106b2ac61c2ad8f33433c6f0ef2de43ad630c2b2b796708763d5313d0b906f2bc5990a1863e41acb32745bcc8822cab64ccd13d19abda8e0ea0b21f237a2c93a5085e4a118f67ca390a18a28e5586f176488b78cc9651995ad8728e1720ad1b4a396610e5db1e5c48936cf5)
(br 122
(k 8 12 0x674a6a8e13d51cacade5ac2cea38a9ab23e44f41acf95acab0ce8d1ade534ba8ce9755ed471871121528985aa7a5d56b0e119a53456ab26184481b4a699a19a429420b1a9a3682bd4713d19a7c90a5c82854d0912341b565314106214a1112244ad0334f951c2358f2d4cf054d4d61cb596316b5bc15a262b7b363261315bd9d54c51d6b0cd96b67c54cb5b0ea6b8618754c64d471875ad5b18712256d651670c32ca5ad8719751d751ad1b3714ba83859330ece82eac29916b462cf09b328ece85699f326b6b3615aa683665c8ba29a214e13e45bc0d2508892b415ab79b334a488378cd58d6563cdb)
(br 102
(br 143
(k 8 14 0x16733618b54c679c22ce162b18538538cf92e04b67c35abaac6409628582b46d19f2a462c2ca3190b58cad859d6354c8133d8f0cdace3162ea5b442c45c85b3ec5ace5ecadb1e54cab0b3b3e5d4c396f30c5bc59dbf2a633a3858f17516767c63d6f2f68b8b18cd9755eccf5642bc136bd9c22a62f657866454b36cf99e0e13625d55b067aeabd9561d356cd1986a382b25756f2cec585958b61c54c316b29535bc9b11730e618ac99b09b0b159d8f286336b78ad98f3265d54767cdb)
(br 101
(k 7 11 0x31e67cbd821caca1663d67040a1654d6f2d651c17951c8705d5670af63c8142c42d6b15905d10b2de40ace326a98cb96f5ac2da4387315ea3a2e588bc851c8759cb197b2de0ab2cecf867c8751c21d6f2c6c78c78cd99351c26c43ade8b826ca12c6a989888baf22de438ab5ace1)
(br 178
(k 7 12 0x1751bf36d870cf63d531790ab21630d8732ead863c3766e59d705870ad1d76d4ce98f66461c61d9965d6b0cb98f5ac63d5b5ec216c782b4c7b2eac82c59730eb58c317518b63c5e4adb0e6dac633a0cf1b642cd2b3a1b69e9970d13c2c5b1e0ab1872c4c7b3ab58858c32fd6f)
(k 8 15 0x30e15a7097115353467cbd8385ad5bd5913d33a67c38a675c12e2b7ad610e33a618c999d2ac5894d51c14735a66d1729a4695316b35a15a1025a99154c332e08535c15e46b4b566ccf05f0811a4a9846953085664e12ac28e31626cad19d29ac8aa66d8b18bdade51c0d25ec519022f23684694d2eac899e0bcb82408b190a33ac89b622408d7346d3845a96210a182674cf0853843321b428c81674b10b3b3e5596342d8f0ad96221c534ab0ad30c2b64294d5ac214a6ab21592de8b84496f2f622e2c46e4c3156c3ad62ce2d6b799e3262decd8c31562deac861912a3b3a0d62b2b7963021458902b397b2b60f92056333c33e5644499eb5867cc988919b5bccf0ad0688f910e42b3a534e151c534ad8508d128c67d6b19d564ab17510a2ac10aad9632050b63caf))))
(k 8 15 0x70a162c419e5756b594618618b151c15e4082b65791ace8ac96b5341472748109d5ac548a3af617b5358115916f54c59d4747c5acacaca618204ad1792f6a68ae94d604122588c347c47cb50c78d22c45743686195abd8b50b116a4695e3262b2b7aca67847c16f65c5d5955d16706d0858ba30ca9187594a153426c0d242c872846193a0a98b126d8f0b11868f80d24293630c30e63d932de28491594ad36cc50b2aea23e14716a5f8db21427a2fc6d95a32c8f92206d90a56972056b1e5aca38b31b4b10af0bf1b68f9527082049e8b10b332c2de51cdb47ce127462c31eb18ba8c99b6a994747c5a8cb3045642c6564b142c565530af5ac2de152b595e6182bd9f19ea386fd8732e0852058f16f47cdb3151d)))))
(br 106
(k 7 13 0x1862b2b58b58acade3786197b51c16322d0b0ab18a09d3bc6da1622c2ace110b58d5304c4631bcb5842c6f44ca395e04d956bd81bd172bcb363c5ec58c4f489a1656ca9b1e2d62c61f2b5a162b661842ca136d87153186b7aca0f0966ac859b0e166b18b198722630d6b1632ce5fc7796d36c5ec5fccfb460e16ccb351d3b)
(br 102
(k 8 14 0x1de5bcbd8c515a216b1862aea11f08929ab1a1611f2ce5ecbfa2ead9530c3af658d6b0af30eb789608d32c534af16d47c1366591f5d54708f99f2de14732d7b274c3859cb7a3e579750c52da28e47d9d17523e59ccb057b3a508b1acaa68a38a6a3e569021470ce4d86196614730ca30c78c32deac8a68c396f2ce63cba946408c398f54d0b02b48108facea697530ca9ada5582b4ab0cb27661850aa6040aa65acab186c382168fa9a63c568688812156315309daa6c38c398f28e2a68fa9a13b08b90251d1f30ca996310e5683d8871592d6205631564291622e0ad47ca398628ca6963042c8158c852bce1)
(k 8 15 0x4ed63037966579c20af3850b0e12c4196c296716a1966d8ef11f13d2bc4289d96323e18754c2056321457858c5190a368458cb0c347c0de618b32bca90409865a95a70a3a1632a430e2e22858f44cbd94d1b12d65356322c16f22d65152204a38a3856856a8ebd856b0e58d3b02d6534a3b3a408de0de146a38a6837ad615a5d5475ecb29222d65a85357b2a4af13b2c633ab78b1aa633ea3a3e6185650b16607b28c5ac36851aba2050b28e4280de5694d2841bcb59470a38dea695e28e5651f30c1669d9531b151cb596a708c38c393a07330ca9a3e5d41d4588a9a3e60860ac61662d6b190a1132a6c395b18f58c15a9dafe5bd650c30d217430c7314d58c6cd75075304a136cc5)))))))
(br 160
(br 98
(br 84
(k 7 13 0x5b4b18a515317f58cb79860ed2feb194d0c7ac6b68c7aa65bc870509da18754cad8d597f51c57829d5312651cad8af63ce744c5d47f8c328c16d61ce72fe51c58c63c31ea9b722d2a3ada08b54d4d5d4b118718f56c5a54713b5fc1cd733623622bace9322e616363d7d0a161d4d18f28e5bd7536c2fa5b46ace0865adaa68bfaea34ac58beaf2b18b1aee3565d54716d5bd2f)
(br 60
(k 8 18 0x74947069a8ec99530b9b2634c47c9d97ead819330ece8c99875b5ad5a458cb9a9a5e438415e356b4a8e8e89d1da54ca696d6142e658c17eb491ad6833ad6ad234abca3a3b4614d2a9a05f8db6b59d29ab69021025b45cc36c815356516d5c4851a70d9ab62b65ccc3a9a16339da75f4bc8be9931ceb4863d635c4b68a38b4aa62fe2fe61cdb56c51cd39875b454d711cc51c2f2d59474bccb029ad5a5e738c795b0c398b6b46b58f6dcc98b18b1b56979b6b292e17f4bc2cc58d2f39c748b186cd8f0e6ad8368285635356536cbb0ed29a5941b563d635cc534ce84b9933b5531de16339c2eccb05db5a5a865b26b6aea36254cb89691634bc6c4db061a3e2bce92da2da2a676aea5956f)
(br 66
(k 8 16 0x35a31ea682058f1c2b185b5635c458c5fd6f2eeae831e73d730d33bc578d598735abfab615b6b5650a99a507093ae0b5ab7864cb7aa6b8861d4d2e2b181d236dc16ac2dea397734c69cb797758d5d6c417354dad33a0753456d0c2a9a675b15d430eae85cd5d1b15c5ad1632a633abf98f44c3b4ceaeacc815ec990236258c5097e24c2da40aea0ba9ceb691d29a58851d752de1024ecbf3cc1475fc2058f44c22cb284596a5f96e2762dcbf8c9a8e2c450863d3b3262845d17f59434d6f2ea2cab19b60d12ba5f9c21635fcc585b56364c58d872ee326a396f4bd69)
(k 7 14 0xbe8aeac60bb0810815f49756cb186ad472eeaeb622b6132d895d0db17e17d1755b2baceb320996c4978699d2b78a6ada0a116369c6592e2ecb696f5d44bca69750970bfa8e63d1325e28ccb0284db2045b85d85d48125cae9ce2ead206d1ce3995d142708176b48d15b4204d6b325f46144bcc282c55b2c65a5ad0b1a262c697afa574ba8e2d88162be8970c40e270aba7482fd99264b5))))
(br 110
(k 8 15 0x1872fcf30bf16ea3854b1e1d22c56f0dfa3e1d22a442ade2dea385956f0852fd8f36c392191275b15bcc314d1b763ca392f1912cab7844d873562b6e49930bf0813922c49793ab48c78408b117e4e8d313b61c6e4af25e548c397f5759d06393214d644979852745a86149d2c434e31ece94d644979528fada0bf06d30a345910db28451c62d634bc85025eb4b3aa38c3a9a23e1995f4c38af17d29a8fb221b650ab614a1531b64bd9d2145cd4d5b4285632a419356d853a4614c89b10a9b0a74842952b7815e6393a18e428bf9b65b43a4a1574e1)
(k 8 15 0xbf29458c534a90739520b763cbf9875342a65f90a31c65ada7681e42b65748b2dcb18c2aea6596a0a69525d41245490a768b53441866d8e906195221414654c5b5732142a454c85534ae842ac65f9da042b0a5f4615532d2594b69630e9574bf2d4e10ef18e03c9b6b68ef1865c83c8b69662c4cb0bcada31cb5169097274468b51de689ea185322051cc7b26ad95d0e15bd853a49d16f16a688ba85c9ce30c3265c9b60d13cc30d750b936d6f3d4d3)))
(br 115
(br 195
(br 98
(k 8 14 0x1632b61a65b4b196917469cb1aba2ae3985f9630aeac6bf8214992baadaca2d25b456c56d6d2c6d38508beb4eae8a98e62a658c3fc8f98f5cd651730b9ab60c6b18d5aa6428a688fac62c660aba0d3932b19732ecbf6b416a69d5b16d5cc2fc5d97f17f605572d22fa56d650b50f21793b5b30a163cbfaa6ba85e4a909d1522ed691a2326b285e4c5ba610a12e13ad283c8b52a4b309730d1f01e481152594991860ee5a976b185a8c11812745945a97114d5a4535810dd32e4e92e2f2614b296930216a595972e24284985ab2e54aa69785c463cb1aca2cab69692146ccc7b0225e55c972e635625c63c9797f1ba6758118165d5305a91e6fc5f84b9535fd5b0bcb1e32ab197f2d25cc17f25c1e4810bf5cced1baa985cd8f56ca915719d2fecd95357513)
(k 8 14 0x5f8549a26c464d750bf3042d270a7a15d36c34ca197b3221a61325488d2742864a96a6882d258cc34bc2a45a85a90a5f9c28e85f8b6b5a26a44cb6b222265497516d2f697813e6097230a30ab995d17d3049d10a1851825c9322866882ba56c4296e609422266445d5950a1963284dc8ba5f444cad8a69631742e4618bf54c792a4db3b414d2144d49d1525c847ca708526a12f2148991a11a5496626a50c5495e6885488d2d425c5d84a8db2f62bca930c1a26d86da3e226579a67a841957186316b19430d104094e2dc589b616e3025345d96261b22035aae27617347cf356c47d6318154c6044c986c897e1762fc3023058b30c0a9b5ebf98215ea19429e816eb4a861521fc2dc6d8a91025d8c5926b185a54332ea9a5e2b63442b65b8c5926578bf44cdd))
(br 180
(br 110
(k 7 11 0x58d7f2ee04293a408628c7ab2508b1081332614c30db2a5950bf0c584090adb82fc816942c59327432c47cbf15e5484285491a609a238a2a631418ad28e158c30d970bea5e5dd436c4384162978e2688c12d451cbd9771712b2182e29651595f57f1ab5355d)
(k 8 18 0x2feae84a8df9521b72feb1afa176468408b1afa17e468b9a9a4e8c985349d08d0ce91a4e8a6adadf90a13a608b517d25c5342f6979755f4588b52a4d11bf14d5f46741a4950bb20407312ece997204a70c31730bace952102688d8b0a4e8a68d130a1a22eabb97b0e132eb9b3a428ba8c28a1aeabe96aca869497afa15211a6898211a1a24e8379850d28de4090a3045f4a918f5cd9d2ea0ea12f54dab1621526883ccbaa8e63d7b0a95cd4d5e42fabf86d82bcbf5fc2fc5fcaf44c2f6bfab2a3854cbf5dd5d3142dc6997b15d0952a4c30226a3afe62cbb8adb2e182bdaba226565730bf90230a978c28f231e4bca91b6bc82c6a68db2a45347930cc51130816c4574c12d4204538205793142c65f93d2d4604548a692a6195d3851d0b9a8e5dc28e588ba98abf84e84eb7e1bf2148d14d11a6fca93445d4234d12d416d36c8519153418a3459d2fa5351303e952275755e4f5))
(br 190
(br 90
(k 7 16 0x2261a6ab86dc47c970812ec2edad12f2544bcb158c56ca3a260bb58d3d0d355db11c458c50c548bf37456c595b12ae11325d633323625498a34c9908fab636eb18c7aae4d435668a862ae2fe55cc50d498ab1b2a0c565cbd9430c558c549daba85ec990990d3362a3a26ae88997f2ca5dcbd9732da0bfaba898b127a5d55b2c60bf1ccc095d55cc1)
(br 96
(k 7 13 0x25e458d113225e5486d9571575643cd7f1595dd5d038658cbd8de3ccc526aae8d1254564d88565790d1264c51590c52fc32e62afe4d55d274264468a91a5176618a1ac62b264cb99631632b2bf8a38d2afe89aba6e8b99772fe3022ed7b0bba8ec98c08bb56c31ebda86176b685d97b58c30cb99472a41baa385faeeae8d996315d15210e234c52fcc788f17318f50c9f55ced)
(br 78
(k 8 15 0x1525c82a4995e40ead88265571cc31655c972c41cc8111a1845d44c8ab95950d1d0db25e5d4a93447085f8693020d26d92f2b217f2c66057529a1752055929c2a5790ba94e23e17eab9860bb15261ab6d88d88b19524c8398564732644bca9344c50bf91f2b2a68a6a260a1132a697e6c42f64c88d102688e157415e2864b8732c45ccbf0992c6538ab87f91f2fe23e5ecb6a5e4b8d5b021634bcbb30c18a4c8db09917e89aba6e8978599a230c344bf14316e6d8b19431862ecdd0c289936c5b4bf2a42a45ecd15d4ed)
(k 8 13 0xf50b15e42264bc1ccab8ab97f1654bc9708d2ecc36c45e4993142feab8c52c62864c9ba1422ec1ccba8a70b714e4b85390225e5d98a2ea17b5d4972e4ed0dd2fe2fe6285fcf50bfa5e5d4c530c50c1869798a644bd9da097b62c597304c9ba3b5911952feba9a2099058b6262a5ebc8684644ed53458d795b41b65d4ed0674bfaea6198a1632fc6d88f18a5d4d10db5e55b03748d2c44a8ed17f13e2fcdb1951da9e87a8a19daba8654bfaea62aae574a9))))
(br 200
(k 8 13 0x1a20851a25a8ad8534ba9a22d5632751d02656d0d3534b904e9620b12a49791a658254369520a9534b111a1524e98611a1a65b5792d42a45e4ba93a37eb682cca91b1152428548d32f658d4d234234b5344f509908d16a4285789d0b9b5654a9a15216ab2b6211a534286d89326182bc991630b112a23ec288113261825d4d10a6893a29a284a19521c2264d884cb022c65496aca9ba0810bb2841b72fd5309a97eab96a11f2fc0f25f9b65490a12f32c5c8bf05b4852fc549ba4c85b86e86e932d886d9b12a563023d632dc27423e5f9526e86e85bb0a5081522dcdb0a958c790db0db4d45493a5ca9a1352742f23c9432a423e3c8b914265aea08d22c5384695216610a54ac6143214b694d1524e975344ed)
(br 137
(k 7 11 0x55caf09a8c551cbf6bc30455c9f04f8d151caf6fc33a68851c5f96a2bcc50cb1a22a666cc116a2a662aba0c50fe658548dd27c13e6e8cb045b9e1fcc52dc1326e97e2a6c69dabf82b6cc8a9aea73cbf2c617e56cb195227c5945a95e64d8f)
(k 8 18 0x34ea698d14d2c6ca8c79571866e8534a109d2c66eaba13a26aae96d18a6885f97f0811cf6149d16d63c55c4c98f66469d633b409d29a62986085314ed16d13a688bf98f1a26082c6ca9b1214535810b19da5d97e0c55fc6c4d58e0ac6bb8284c536d5d6b41867a861972197534534c7af208fb322a4a1654c505497232c32cc10a92845fc63c870a7163284bf314ed1a226a26a0c5176cab5a4e854a3a5b42dc30ca918f21ced2d57505c8d13d4574c117902feb1993764ce999095535951a24e85dd6308d142ccaba047c8b2849d2eac0826450aba1322ba4591a344c11a513a17530adb9815348e8f2628724cc85d8bf332ae90a2ba344af0cbb322922145ecb1a9a30264dc5193665951932ba3459d2741cc2dc9a8df9972355d304dd195079264cc85b8bf98a18ab18bf8a15ec65cc085db1ea186e8ff64c5ec3f94327c3146bcd293e6fcbfaae60825cc510aba86e8535a56149d3b559))))))
(br 110
(br 195
(br 151
(k 8 14 0xa9aca0c1595a50c716eb18638b764c2c6e595218e2fc578b72cab785b8c509d17e13a5b9b62c6548b28a11492dcc725c27654cb79632dc2dcb11632a6498b295327c126b196f3fc294408b293e1651acb796e7096a18a12e3d42ed3b03197e24c51a3eb196d3b41b628c13e6d9762bd43169396548b29630815a4e11435b4d116511f2dab183044baca16d47d636942da0a53a5631828f99a1651dc2844e8af384cb96d28623e2c6b298ab7816eb1871143534972ecc3)
(br 137
(k 5 10 0xcb8378a984b8588ded3ade19754cb7085085594bf36c36c9315363c2fc5fcc78b997ead95316d5bcf3)
(br 158
(k 6 10 0x36c16e2fd531434edc514316f54db11532d26c4c096f30c18616a13e6195d2dca10b79426d857a866082d46ccbeb027085fc9308b13e5b881143143604a530c274db3a40e157456cc33a4ff)
(br 221
(k 8 17 0x5bc56cf334c5d8b78a916f34c5d9622ee0775bc990bb302a69862c62ee618f306b2dc1528fa765f813ed28b756cab9432c62ec31e5b8b2932b785f59b2da2c6b28cd94d0995945945b90a085594c51432ede120414658d6f0a70de3264faaee58c993b18b58ca1b6a16f34ca18b718a58ca68629952741dcc11766184ecd3a3e2b658d7f0c32cab7aba6d814a5384193e6d83f8da97e798b19b53fc4ec17ead9e636c810b293b1ac214812dc5342aebe97729a5f8c130c5f44ece114d30c27c2056f36d5d3345fc1e6e5ade55c2ca1848116aad89d8b79b6b1828d6516e27c9d827c5bb7e2fecd96f3cc3ccc0aeeae8d28ca8c51a90c096aca85798abe97f56ca187faf6276ab8c89812ca2ecadaee18155c5d8cd5c45dd630708b727cbf8bf574594595bf0835dc3159b19b1dd6f30ce9)
(br 200
(k 8 15 0x28cd10a32e65f8214bf54c10aa998b28624c9d8a115b2760b993e748bf10aa996a1a612a34a408f2142674b7850ac650ca70c7ae624c3b93b22c63ca18bf2d51d2dc2765f8548bf2dced08b16a34223ec78d89811529d94d2fc18b2fd532b63a42fd6f2865b84f84093b2fc2fcb534416a534810b52942fcb7334f3056cbf1468f8e91a531e33a2bc6753b1d224d5b5cc3354d11d0cd5dcb2ac605a926639427f8b49b52a6132b284c8f52c6132c78508995342fd6502d8f554c3d4c7aca132b18a9965534a717427450850c8529c214d109f1352c49905b90a344cd13515762ca18a12a5951530e919d5bcb70a72da5d82dcc72647736c684ca8f526a1a6286b186994326a5a86994326a234b693a4c86c5650ccae259563165604e90c0b0a2ee54d3511f06923e6899a2e655cc09432f62849d534c3)
(k 7 12 0x4b89f1351325f9e62e26d81e62044bbc2be8d897b5cd5b08e9773fc6dac62fe19a5faa61622a64f8990c536c25c2d59309f3345d96eb2855cbb1a918a5ec6c59517f5c456d77694346adaca23e2ec5ecff58c58c7f99a618ca827c5bb7ed48ff06daae54d991a92ca54cccafe0c313e609a55c55d))))))
(br 185
(br 137
(k 6 9 0x15b2a62fe17e27d5d19d2ba2fd6f36c0be2dcdb0ab97ec582dc6dafe5bc214bf3146bcc786297e18ab7aa67685b83f98a27c2dd8f06299625d6f0a303d90a6297e16a2ba2a4c52bcf3)
(br 172
(k 8 14 0x3022dece8cda9a4e83fc3144693a2ddcf0f32a6699992c6428bb86291f2ae4b86989d6042c617ebd99925cc0b2a30447c34ce917f2c6a687496313a3922554d65447cc133469cbb97619d1c126aca93a1d23824d59d34c5ecc09a533a608d3ac6b79862c632a29a332535951c450c990996749d19d0af2c6b48798db34c6759921468c6987faf6609a210a1a930d4d0b73024c832ea698632e5bcdb1a55dd6311f37e2d2b78af34c64c65d5738a2eeceb321653145f8314993cc314ff17b27c618b797f2dc3fc3fd7b16e46982ae84c85d88fb4a604b786297b55c55d8b3260a73157f0db0ee5ec629422e25f5433046145dd63534ed)
(br 200
(k 8 15 0x4e86d8d355c2ae54c9d5bc2dc7f8db58c16e699572c65c4cd16f1cf55c5dd632a432a708ff0e10a92651f1a762c32a6998b6c463cd889950c16ea193515334c2fc4f95309526aca9c27496a23a0d356d7d1b1594275950ad93a9a8ce85787aa3e6997b2da09d47d352862de1e48d2645945bc8719555ce90ff1d25dd63058c8d1a64086144a8e147c1328fb623c82fc8f8d320447ca3b0a50c9d0caa3e2fc55c748f29aa9a618c78334dfb1ece9b10bf1476fd4d18f0af6fcb784e842842aae5f8ca97b5fcc78b488518f6c4215955bc30c7f95ece8d62ca654214bd86188534d9d0d310a17d1b6ab952594992c63561c24e8799472a455cd32d258d4d47c5944c8528db2145ed4d1571325342ec8515ecaa866882c65fb1e55cb78274c70ab9326c43844e963534bf47c30c6d9423561b630d6350ced)
(k 8 13 0x31e13e10e34e66d4d30c790638a3162708730a69c232a535a7132618e79971ab47c152cdaae31e5b98b2864f93a09d3441626895d66c51cd39866984c8c358c314204cd36e36eb188f86397f23e2fc4f96a1862b65b8d333430cbb68c079aaec98ccaca326b196a1b1332708d3335950d315b2fe5b8578b711f3159705b96a9a8b8af6ae82657d14a21c5ecd3ac60d35f4c28b18d36555b0cd53417d6c4bf851c8755cc31850b8b4aabaee30a31ed488b0be9e651d572c41769a8669c22fa2bc2bd852dc9f0c30ca9867fac65a81632dce116316e7f9355dc3cc2bcff1b634d9b0b518a2fa708b19a6142a693530d5d724e9))))
(br 180
(k 8 15 0x326322d88336708af15328e6992a1a6548b7b0ace8c7ac61636454d0cb18b17b47cbf0214bf234a70609e61fea193e0cd29c64caf0b78852bc4093a28e2bc4995270870866a9a12e388a38ff0e2534a92c450c5f84e94d2c46d4a3952304db34428c4089717f2ee338438b790208d2c45088a2542c47138a3c847c8125e1a6688be8d31142de408bd93e468978e21475fcb7b8a32e5dc9784a98525e5656f0e2ca93a0d7a865ec5791a286b784a96e34cc10ca97758c645471532c6cb85dd635fd4d30c17f51c2f6cab3a4ec5bd530acb3abb93a1b61c4a90ca9b61a6b285f8af32a594f30812dc33aa38ff2b22dc8d1c50db5945fd59384850db2f630c595970a3862afa7986193e2765b8ff234c10cdafea6aba0f327a32a0b71c2b18c596f30db14bc711950ae96e63ca39c21c24987093e3161a6798b19fe1521165b93e32a146668ca965644e1204850c3304b5)
(br 174
(k 7 11 0x34c7988f97f2c6a682ae264c3274698ab96f304b19b60493326049d0a10c55fc6058b305590ab9e6336a3a261e61861a44098a0d2ade618b1aee2deb296e1b1304cca6a10217e2bcc31b6698628b70b71862fccd071079aae51d9913a58cb5384e9)
(br 118
(k 7 10 0x1913321c4315b12b22f609f5ed570c55bc35eac8c350c50d6d30430c2dcc111331455cbf09947d5b15b061ab63c8a39525dc2a5575341327f84b8d890212e54a5e322bb818a4092e34e549775341595ddcb30425c34e4ba9a0c56c56f30d63)
(br 97
(k 8 16 0x9d6744c8aba9a069b9223e55d99157604605711571a6b79d20c556cb78d326421c34cab8bf95b664e933423e69a9a1815642b24c99d5bc2641976adc916f34c34d816755b157157644c08bdab2a693aca84f8af3040cd2868f9ab176979572ee1d250d6f58c18232e675595bc34e8f87051f0871ea1a630434cbf6ecacb3ab7ab61bd5bcd5a865345dc3056f4bc564b7afe33203c98a24c6657f25d2f34e14d3357716d1a650c4bce95bc5bcc158da301a6c893d5bc376b7b56b28b7aee0d35bc0e93229aade6959b057adedf8d2b4e2eedb8d9afead81d2adaee23e23ebb9436445ddaf0c50d2b36698adaee2eea1ade17e334c8b161b33857f55c18b3152f1435bc3d49798b69c2044bcc51c2bf97758db1)
(k 8 12 0xb78b7ac65b8f316f72c2c4b18cc9b15946c4cc89d4bc9713b25e30a2a4ff0990f31fe13ea39d2ad825cff5c409758cff1434bc2bcf35bc39244c4093d097102c88a90bf27cf355d950f32da14d275592ca17728e36cd3182b796329c4bc665590f30a3384152ad9b6162b18921a61a6234970a386995b2c635b22549321c22ae698668cdb622a4bb96d6ac4bd635342b27987d09f1261f4db3044bc6d94d0b1132b28265995643cd570db2ca58d6f0ff0974bcaf1591b64bcc150cd1)))))))
(br 105
(br 180
(k 8 13 0x1b15bccd0cd0cd574bb80c12fc66b0ea9865d1d5bca716f0bf1ad5bcbaaa65a96e16f33419d2f2c8a3a2de2dccd385470cd2ea1ea644acade0a93145a8284bf33431466a9a3043d48faeabb8284ef0ef33428c972f62fc2e64b97b1752a4af0af0609422bd9d5bd4730c1916fc10247825c8f3458f56c0976acc3b1ea986acbf23ebb8578f50c564c5ec3f8468c32fccd04295e5aa8e13a10a4f4b504696a7a8d10469a56c4ce98a33a1022545645b94722c853344f422c5b8c3334ac982b79e630e47c4e8c3b1e042b1e274a7186b785bcc3304174f51a22e647cb28b18ae96561c5741751d13ab794e344274c33146ac34461b0e0f51826196514eb7829d9b28e8f87785892e2de438c384a8d8ae63165cd655bca396329d8f334db)
(br 190
(br 121
(k 8 14 0x19615d5dc2b2aeaae5781fcaeb562ba30cc9a8e0f1b16619930c9b2a1d764c54af2d98538ae8cd5cdbf0a7097322335b132a62d9b55c57426458b4e51d7b19528e0d1186ad9756ac102668a955c534ababa2aec9aee8f813a1866295d1523d43a4b50c316a66a3ead97517704b95d19a8fbaeabb0e0bbab2a382a4d10cd3265a8af04ca3a4bab62b6c3825c6295eabb1e2ee0e92bcc308f9621591b44e98632cc506295d27a5a85a982b285a8af0a918227a5aa8610250cc515d32abda3a18a4f4c891a08d47c659790c15745d4d10b694625cc3334175274c319a2d4b28ac93219a4f48d3d56f)
(k 8 15 0x13a14e6687496a0b115d19a1824caee8e858c5795b2ba1c2b7aee5a96e1520e6ab97b0bda3a4a8628aea3e0c52fc970c52bc35a5d4c55bc9d06442859b5bc3a51f55cb51753d415b2c6369d25745346c46c4bc8dab795d14d604c507730429a629521590e65d4ae8a9099604c52745649e94d16f5d4c09eabb8b68b6ae65ec5ec8faae1eab780ee519de61c2fcad9630f561c8f0ab96567456cf5362102254e92eab785b56f07497529a4091e29a53a3ebb99a6185486198213a6882a4b90c3274f50aeade55c8f88f9570c35bd4704cade30ec08ad9ea186274534a92ba8f8b9ac6d382ae538bac784c8b78b791f30c79594c50aba3a47c5248f9572c45bcc7aca1622ca2c57529a304d10a75741a756cb9a3e1bf56cb283b9825d56f050a3eab82c4ef51cc3334db))
(br 109
(k 7 12 0x16205b94e708c3274548c10a934423e398c384e95d1875351f69c17ec3aca0a161ca38ae8a769cef11d35a5b4474a12ca142aeade0b794d69c5356529c68b1e62854ca113217954cb297223e13ab7986075274a69a27a818a428a1106588870fe30e55d1f19d05b92a429650dcb1e51ccd8bcaa6baade2ca11f08f94e25c852c45bcb3644439a22ea3045bc5d458a8e7791f30ccd)
(k 8 13 0x14e5f99a2a6b785098217e2bcb5014e3625a96e5f89a88e8438b5334b72b2b7aa616f6440a72fc8733454cb68b72d54738431e8e9261de2fc5bc5c9ea3225d45f8a92ba5a8ab8f55dc29a74874a6a30e5bd750c0aee5bd593142fcbb83056f2ee47d590772dccd07a84757929a509de1de1de548970748339625dcef335571912da0474bf27497152ab8608a33351f0c50b56045495e23a5d4564ba99a6b4b6adea398615e3a40a9204ab9592fd1d15d15d2fc24cc884aab28ea3e2a634a8eb1e3223a420468850d536b51d11d5d4acade2de344c78b28d111f2d4c7aea172ac9ea2ea10a2a4aea3e26ab78bab1e04690ad68c096f11a2a4ae8ea1862d5752fc2f28e84593a57469593564c50950a906928c5d4b72fc1868f87f22c2dd5d0c3043a8e1622fc81644182a391a6882dca318f21cb5334f3))))
(br 102
(k 8 14 0xb78790429470f22a4b7916bc84ec8b61c22d5d1732c65bc9d94e0f251cb7840840b32bb85bb0e081284254628d21de2a45b9964e8bb8cb0a151d4d065a8e5dd7514714d2da62a3e618548ef1462e65b85b96614eb186595b2de58c2ee534a15cc3146596d5d429a5ccb19755b51f30cff08f9732ca628658659733456d2de0314ce9024e87f982468c35ec0815ec8d2da30d8702757b234619875745b4628790b6952315750852ea61cb72d4f30a387907929c6882cd5d1759d040af21162541e454c51902cc96a332ae84bcb7376142c7b0e14727c519a242829d8f28e18f16ec39475cd4d07f881214344409735345dcc358ce1)
(k 7 13 0x14d284a72a4e1054a9a618214cc828e428a1644951472a46053d2ba70828425485384b72d468842854cb9b0e1871e4b7aca05d3040ba1a46f2755d09d344db1751751b607347d4d274c30a69b630cb109d0a130c594a72dc5a8ae854ca70a9a5e4ec2dd7322c16a7995e0db6c4a6ac642830d9d29a2de102bc8b521479384c5)))))))))))))))))
(vacT 131))))⟩

theorem cube0 : ClosedP 4 [(129, true), (130, false), (131, true), (162, false), (142, true), (180, false), (144, false), (174, true), (160, false), (159, false), (157, false)] (rootF 4) := cubeAll.1
theorem cube1 : ClosedP 4 [(129, true), (130, false), (131, true), (162, false), (142, true), (180, false), (144, false), (174, false)] (rootF 4) := cubeAll.2.1
theorem cube2 : ClosedP 4 [(129, false), (130, false), (131, true), (135, false), (126, false), (144, false)] (rootF 4) := cubeAll.2.2

end OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1

open OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1.H1 := by
  intro c hl hr h0 hc hne hav
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact useF (by decide) cube0 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useF (by decide) cube1 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useF (by decide) cube2 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)

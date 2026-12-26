import OMAReductions.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @wholien
-- The progression checker below is adapted from @GusEllerm's #357411.
-- The H1 search tree is new. Each node splits on a cell of a 17-term progression
-- with few possible red cells. At the leaves we propagate both colours in parallel.

namespace OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1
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


lemma land_idem_right (a M : Nat) : Nat.land (Nat.land a M) M = Nat.land a M := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [testBit_land', testBit_land']
  cases a.testBit i <;> cases M.testBit i <;> rfl

lemma land_masked_left {M x : Nat} (hx : Nat.land x M = x) (y : Nat) :
    Nat.land (Nat.land x y) M = Nat.land x y := by
  apply Nat.eq_of_testBit_eq; intro i
  have hxi : (x.testBit i && M.testBit i) = x.testBit i := by rw [← testBit_land', hx]
  rw [testBit_land', testBit_land']
  cases hxb : x.testBit i <;> cases hyb : y.testBit i <;> cases hmb : M.testBit i <;> simp_all

lemma lor_masked {M a b : Nat} (ha : Nat.land a M = a) (hb : Nat.land b M = b) :
    Nat.land (Nat.lor a b) M = Nat.lor a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have hai : (a.testBit i && M.testBit i) = a.testBit i := by rw [← testBit_land', ha]
  have hbi : (b.testBit i && M.testBit i) = b.testBit i := by rw [← testBit_land', hb]
  rw [testBit_land', testBit_lor']
  cases hab : a.testBit i <;> cases hbb : b.testBit i <;> cases hmb : M.testBit i <;> simp_all

lemma land_shR1_of_masked {M x : Nat} (hx : Nat.land x M = x) (k y : Nat) :
    Nat.land x (shR1 M k y) = Nat.land x (Nat.shiftRight y k) := by
  apply Nat.eq_of_testBit_eq; intro i
  have hxi : (x.testBit i && M.testBit i) = x.testBit i := by rw [← testBit_land', hx]
  dsimp only [shR1]
  rw [testBit_land', testBit_land', testBit_land']
  cases hxb : x.testBit i <;> cases hmb : M.testBit i <;> simp_all

lemma shR1_land_shR1 (M k1 k2 r : Nat) :
    Nat.land (shR1 M k1 r) (shR1 M k2 r) = Nat.land (Nat.land (Nat.shiftRight r k1) (Nat.shiftRight r k2)) M := by
  apply Nat.eq_of_testBit_eq; intro i
  dsimp only [shR1]
  simp only [testBit_land']
  cases (r.shiftRight k1).testBit i <;> cases (r.shiftRight k2).testBit i <;> cases M.testBit i <;> rfl

lemma lor_land_M (M a b : Nat) :
    Nat.lor (Nat.land a M) (Nat.land b M) = Nat.land (Nat.lor a b) M := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [testBit_lor', testBit_land']
  cases a.testBit i <;> cases b.testBit i <;> cases M.testBit i <;> rfl

lemma gatherAcc_land_M {f1 f2 : Nat → Nat} {M : Nat}
    (hf : ∀ d, Nat.land (f1 d) M = Nat.land (f2 d) M) :
    ∀ n acc1 acc2, Nat.land acc1 M = Nat.land acc2 M →
      Nat.land (gatherAcc f1 n acc1) M = Nat.land (gatherAcc f2 n acc2) M
  | 0, _, _, hacc => hacc
  | n + 1, acc1, acc2, hacc =>
    gatherAcc_land_M hf n _ _ (by
      rw [← lor_land_M, ← lor_land_M, hacc, hf (n + 1)])

def force3Raw (d r : Nat) : Nat :=
  let d2 := Nat.add d d
  let rd := Nat.shiftRight r d
  let rd2 := Nat.shiftRight r d2
  Nat.lor (Nat.lor (Nat.land rd rd2)
                   (Nat.shiftLeft (Nat.land r rd2) d))
          (Nat.shiftLeft (Nat.land r rd) d2)

lemma force3_eq_land_raw {M r : Nat} (hr : Nat.land r M = r) (d : Nat) :
    force3 M d r = Nat.land (force3Raw d r) M := by
  unfold force3 force3Raw
  dsimp only
  have hd2 : 2 * d = Nat.add d d := Nat.two_mul d
  rw [hd2, shR1_land_shR1, land_shR1_of_masked hr (Nat.add d d) r, land_shR1_of_masked hr d r]
  dsimp only [shL1]
  rw [lor_land_M, lor_land_M]

def force15Raw (M d b : Nat) : Nat :=
  let d2 := Nat.add d d
  let d4 := Nat.add d2 d2
  let d8 := Nat.add d4 d4
  let d16 := Nat.add d8 d8
  let b2 := Nat.land b (Nat.shiftRight b d)
  let b4 := Nat.land b2 (Nat.shiftRight b2 d2)
  let b8 := Nat.land b4 (Nat.shiftRight b4 d4)
  let b16 := Nat.land b8 (Nat.shiftRight b8 d8)
  let st17 := Nat.land (Nat.shiftRight M d16) M
  let f1 := Nat.shiftLeft (Nat.land st17 b16) d16
  let st16 := Nat.land st17 (Nat.shiftRight b d16)
  let st8 := Nat.lor (Nat.land st16 (Nat.shiftRight b8 d8)) (Nat.land (Nat.shiftLeft (Nat.land st16 b8) d8) M)
  let st4 := Nat.lor (Nat.land st8 (Nat.shiftRight b4 d4)) (Nat.land (Nat.shiftLeft (Nat.land st8 b4) d4) M)
  let st2 := Nat.lor (Nat.land st4 (Nat.shiftRight b2 d2)) (Nat.land (Nat.shiftLeft (Nat.land st4 b2) d2) M)
  Nat.lor f1 (Nat.lor (Nat.land st2 (Nat.shiftRight b d)) (Nat.shiftLeft (Nat.land st2 b) d))

lemma force15_land_eq_raw {M b : Nat} (hb : Nat.land b M = b) (d : Nat) :
    Nat.land (force15 M d b) M = Nat.land (force15Raw M d b) M := by
  unfold force15 force15Raw
  have hd2 : 2 * d = Nat.add d d := by change 2 * d = d + d; omega
  have hd4 : 4 * d = Nat.add (Nat.add d d) (Nat.add d d) := by change 4 * d = (d + d) + (d + d); omega
  have hd8 : 8 * d = Nat.add (Nat.add (Nat.add d d) (Nat.add d d)) (Nat.add (Nat.add d d) (Nat.add d d)) := by
    change 8 * d = ((d + d) + (d + d)) + ((d + d) + (d + d)); omega
  have hd16 : 16 * d = Nat.add (Nat.add (Nat.add (Nat.add d d) (Nat.add d d)) (Nat.add (Nat.add d d) (Nat.add d d)))
      (Nat.add (Nat.add (Nat.add d d) (Nat.add d d)) (Nat.add (Nat.add d d) (Nat.add d d))) := by
    change 16 * d = (((d + d) + (d + d)) + ((d + d) + (d + d))) + (((d + d) + (d + d)) + ((d + d) + (d + d))); omega
  dsimp only
  rw [hd2, hd4, hd8, hd16]
  set D2 := Nat.add d d
  set D4 := Nat.add D2 D2
  set D8 := Nat.add D4 D4
  set D16 := Nat.add D8 D8
  have hb2_eq : Nat.land b (shR1 M d b) = Nat.land b (Nat.shiftRight b d) := land_shR1_of_masked hb d b
  rw [hb2_eq]
  set b2 := Nat.land b (Nat.shiftRight b d)
  have hb2 : Nat.land b2 M = b2 := land_masked_left hb _
  have hb4_eq : Nat.land b2 (shR1 M D2 b2) = Nat.land b2 (Nat.shiftRight b2 D2) := land_shR1_of_masked hb2 D2 b2
  rw [hb4_eq]
  set b4 := Nat.land b2 (Nat.shiftRight b2 D2)
  have hb4 : Nat.land b4 M = b4 := land_masked_left hb2 _
  have hb8_eq : Nat.land b4 (shR1 M D4 b4) = Nat.land b4 (Nat.shiftRight b4 D4) := land_shR1_of_masked hb4 D4 b4
  rw [hb8_eq]
  set b8 := Nat.land b4 (Nat.shiftRight b4 D4)
  have hb8 : Nat.land b8 M = b8 := land_masked_left hb4 _
  have hb16_eq : Nat.land b8 (shR1 M D8 b8) = Nat.land b8 (Nat.shiftRight b8 D8) := land_shR1_of_masked hb8 D8 b8
  rw [hb16_eq]
  set b16 := Nat.land b8 (Nat.shiftRight b8 D8)
  have hst17_eq : shR1 M D16 M = Nat.land (Nat.shiftRight M D16) M := rfl
  rw [hst17_eq]
  set st17 := Nat.land (Nat.shiftRight M D16) M
  have hst17 : Nat.land st17 M = st17 := land_idem_right _ _
  have hst16_eq : Nat.land st17 (shR1 M D16 b) = Nat.land st17 (Nat.shiftRight b D16) := land_shR1_of_masked hst17 D16 b
  rw [hst16_eq]
  set st16 := Nat.land st17 (Nat.shiftRight b D16)
  have hst16 : Nat.land st16 M = st16 := land_masked_left hst17 _
  have hst8_eq : Nat.lor (Nat.land st16 (shR1 M D8 b8)) (shL1 M D8 (Nat.land st16 b8)) =
      Nat.lor (Nat.land st16 (Nat.shiftRight b8 D8)) (Nat.land (Nat.shiftLeft (Nat.land st16 b8) D8) M) := by
    rw [land_shR1_of_masked hst16 D8 b8]; rfl
  rw [hst8_eq]
  set st8 := Nat.lor (Nat.land st16 (Nat.shiftRight b8 D8)) (Nat.land (Nat.shiftLeft (Nat.land st16 b8) D8) M)
  have hst8 : Nat.land st8 M = st8 := lor_masked (land_masked_left hst16 _) (land_idem_right _ _)
  have hst4_eq : Nat.lor (Nat.land st8 (shR1 M D4 b4)) (shL1 M D4 (Nat.land st8 b4)) =
      Nat.lor (Nat.land st8 (Nat.shiftRight b4 D4)) (Nat.land (Nat.shiftLeft (Nat.land st8 b4) D4) M) := by
    rw [land_shR1_of_masked hst8 D4 b4]; rfl
  rw [hst4_eq]
  set st4 := Nat.lor (Nat.land st8 (Nat.shiftRight b4 D4)) (Nat.land (Nat.shiftLeft (Nat.land st8 b4) D4) M)
  have hst4 : Nat.land st4 M = st4 := lor_masked (land_masked_left hst8 _) (land_idem_right _ _)
  have hst2_eq : Nat.lor (Nat.land st4 (shR1 M D2 b2)) (shL1 M D2 (Nat.land st4 b2)) =
      Nat.lor (Nat.land st4 (Nat.shiftRight b2 D2)) (Nat.land (Nat.shiftLeft (Nat.land st4 b2) D2) M) := by
    rw [land_shR1_of_masked hst4 D2 b2]; rfl
  rw [hst2_eq]
  set st2 := Nat.lor (Nat.land st4 (Nat.shiftRight b2 D2)) (Nat.land (Nat.shiftLeft (Nat.land st4 b2) D2) M)
  have hst2 : Nat.land st2 M = st2 := lor_masked (land_masked_left hst4 _) (land_idem_right _ _)
  rw [land_shR1_of_masked hst2 d b]
  apply Nat.eq_of_testBit_eq; intro i
  have hst2i : (st2.testBit i && M.testBit i) = st2.testBit i := by rw [← testBit_land', hst2]
  dsimp only [shL1]
  simp only [testBit_land', testBit_lor']
  cases hst2b : st2.testBit i <;> cases hmb : M.testBit i <;>
    cases ((st17.land b16).shiftLeft D16).testBit i <;>
    cases (b.shiftRight d).testBit i <;>
    cases ((st2.land b).shiftLeft d).testBit i <;> simp_all

def stepFast (M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let b := Nat.land (gatherAcc (fun d => force3Raw d s.1) 139 s.2) M
  let r := Nat.land (gatherAcc (fun d => force15Raw M d b) 17 s.1) M
  (r, b)

lemma stepFast_eq {M : Nat} {s : Nat × Nat} (hr : Nat.land s.1 M = s.1) :
    stepFast M s = step M s := by
  unfold stepFast step
  dsimp only
  have hb_eq : Nat.land (gatherAcc (fun d => force3Raw d s.1) 139 s.2) M =
      Nat.land (gatherAcc (fun d => force3 M d s.1) 139 s.2) M := by
    apply gatherAcc_land_M _ 139 s.2 s.2 rfl
    intro d
    rw [force3_eq_land_raw hr d, land_idem_right]
  rw [hb_eq]
  set b := Nat.land (gatherAcc (fun d => force3 M d s.1) 139 s.2) M
  have hb : Nat.land b M = b := land_idem_right _ _
  have hr_eq : Nat.land (gatherAcc (fun d => force15Raw M d b) 17 s.1) M =
      Nat.land (gatherAcc (fun d => force15 M d b) 17 s.1) M := by
    apply gatherAcc_land_M _ 17 s.1 s.1 rfl
    intro d
    exact (force15_land_eq_raw hb d).symm
  rw [hr_eq]

def advanceFast (M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advanceFast M n (stepFast M s)

lemma advanceFast_eq (M : Nat) : ∀ k (s : Nat × Nat), Nat.land s.1 M = s.1 →
    advanceFast M k s = advance M k s
  | 0, _, _ => rfl
  | k + 1, s, hr => by
    rw [advanceFast, advance, stepFast_eq hr]
    exact advanceFast_eq M k (step M s) (land_idem_right _ _)

lemma advance_masked (M : Nat) : ∀ k (s : Nat × Nat),
    Nat.land s.1 M = s.1 → Nat.land s.2 M = s.2 →
    Nat.land (advance M k s).1 M = (advance M k s).1 ∧ Nat.land (advance M k s).2 M = (advance M k s).2
  | 0, _, h1, h2 => ⟨h1, h2⟩
  | k + 1, s, _, _ => advance_masked M k (step M s) (land_idem_right _ _) (land_idem_right _ _)

def two15AtFast (M u b d : Nat) : Nat :=
  let d2 := Nat.add d d
  let d4 := Nat.add d2 d2
  let d8 := Nat.add d4 d4
  let d16 := Nat.add d8 d8
  let bd := Nat.shiftRight b d
  let ud := Nat.shiftRight u d
  let b2 := Nat.land b bd
  let u2 := Nat.lor (Nat.land u bd) (Nat.land b ud)
  let t2 := Nat.land u ud
  let b2d := Nat.shiftRight b2 d2
  let u2d := Nat.shiftRight u2 d2
  let b4 := Nat.land b2 b2d
  let u4 := Nat.lor (Nat.land u2 b2d) (Nat.land b2 u2d)
  let t4 := Nat.lor (Nat.lor (Nat.land t2 b2d) (Nat.land b2 (Nat.shiftRight t2 d2))) (Nat.land u2 u2d)
  let b4d := Nat.shiftRight b4 d4
  let u4d := Nat.shiftRight u4 d4
  let b8 := Nat.land b4 b4d
  let u8 := Nat.lor (Nat.land u4 b4d) (Nat.land b4 u4d)
  let t8 := Nat.lor (Nat.lor (Nat.land t4 b4d) (Nat.land b4 (Nat.shiftRight t4 d4))) (Nat.land u4 u4d)
  let b8d := Nat.shiftRight b8 d8
  let u8d := Nat.shiftRight u8 d8
  let u16 := Nat.lor (Nat.land u8 b8d) (Nat.land b8 u8d)
  let t16 := Nat.lor (Nat.lor (Nat.land t8 b8d) (Nat.land b8 (Nat.shiftRight t8 d8))) (Nat.land u8 u8d)
  let r := Nat.lor (Nat.land t16 (Nat.shiftRight b d16)) (Nat.land u16 (Nat.shiftRight u d16))
  let m1 := Nat.lor r (shL1 M d r)
  let m2 := Nat.lor m1 (shL1 M d2 m1)
  let m4 := Nat.lor m2 (shL1 M d4 m2)
  let m8 := Nat.lor m4 (shL1 M d8 m4)
  Nat.land u (Nat.lor m8 (shL1 M d16 r))

lemma two15AtFast_eq {M u b : Nat} (hu : Nat.land u M = u) (hb : Nat.land b M = b) (d : Nat) :
    two15AtFast M u b d = two15At M u b d := by
  unfold two15AtFast two15At
  have hd2 : 2 * d = Nat.add d d := by change 2 * d = d + d; omega
  have hd4 : 4 * d = Nat.add (Nat.add d d) (Nat.add d d) := by change 4 * d = (d + d) + (d + d); omega
  have hd8 : 8 * d = Nat.add (Nat.add (Nat.add d d) (Nat.add d d)) (Nat.add (Nat.add d d) (Nat.add d d)) := by
    change 8 * d = ((d + d) + (d + d)) + ((d + d) + (d + d)); omega
  have hd16 : 16 * d = Nat.add (Nat.add (Nat.add (Nat.add d d) (Nat.add d d)) (Nat.add (Nat.add d d) (Nat.add d d)))
      (Nat.add (Nat.add (Nat.add d d) (Nat.add d d)) (Nat.add (Nat.add d d) (Nat.add d d))) := by
    change 16 * d = (((d + d) + (d + d)) + ((d + d) + (d + d))) + (((d + d) + (d + d)) + ((d + d) + (d + d))); omega
  dsimp only
  rw [hd2, hd4, hd8, hd16]
  set D2 := Nat.add d d
  set D4 := Nat.add D2 D2
  set D8 := Nat.add D4 D4
  set D16 := Nat.add D8 D8
  rw [land_shR1_of_masked hb d b, land_shR1_of_masked hu d b, land_shR1_of_masked hb d u, land_shR1_of_masked hu d u]
  set b2 := Nat.land b (Nat.shiftRight b d)
  set u2 := Nat.lor (Nat.land u (Nat.shiftRight b d)) (Nat.land b (Nat.shiftRight u d))
  set t2 := Nat.land u (Nat.shiftRight u d)
  have hb2 : Nat.land b2 M = b2 := land_masked_left hb _
  have hu2 : Nat.land u2 M = u2 := lor_masked (land_masked_left hu _) (land_masked_left hb _)
  have ht2 : Nat.land t2 M = t2 := land_masked_left hu _
  rw [land_shR1_of_masked hb2 D2 b2, land_shR1_of_masked hu2 D2 b2, land_shR1_of_masked hb2 D2 u2,
      land_shR1_of_masked ht2 D2 b2, land_shR1_of_masked hb2 D2 t2, land_shR1_of_masked hu2 D2 u2]
  set b4 := Nat.land b2 (Nat.shiftRight b2 D2)
  set u4 := Nat.lor (Nat.land u2 (Nat.shiftRight b2 D2)) (Nat.land b2 (Nat.shiftRight u2 D2))
  set t4 := Nat.lor (Nat.lor (Nat.land t2 (Nat.shiftRight b2 D2)) (Nat.land b2 (Nat.shiftRight t2 D2))) (Nat.land u2 (Nat.shiftRight u2 D2))
  have hb4 : Nat.land b4 M = b4 := land_masked_left hb2 _
  have hu4 : Nat.land u4 M = u4 := lor_masked (land_masked_left hu2 _) (land_masked_left hb2 _)
  have ht4 : Nat.land t4 M = t4 := lor_masked (lor_masked (land_masked_left ht2 _) (land_masked_left hb2 _)) (land_masked_left hu2 _)
  rw [land_shR1_of_masked hb4 D4 b4, land_shR1_of_masked hu4 D4 b4, land_shR1_of_masked hb4 D4 u4,
      land_shR1_of_masked ht4 D4 b4, land_shR1_of_masked hb4 D4 t4, land_shR1_of_masked hu4 D4 u4]
  set b8 := Nat.land b4 (Nat.shiftRight b4 D4)
  set u8 := Nat.lor (Nat.land u4 (Nat.shiftRight b4 D4)) (Nat.land b4 (Nat.shiftRight u4 D4))
  set t8 := Nat.lor (Nat.lor (Nat.land t4 (Nat.shiftRight b4 D4)) (Nat.land b4 (Nat.shiftRight t4 D4))) (Nat.land u4 (Nat.shiftRight u4 D4))
  have hb8 : Nat.land b8 M = b8 := land_masked_left hb4 _
  have hu8 : Nat.land u8 M = u8 := lor_masked (land_masked_left hu4 _) (land_masked_left hb4 _)
  have ht8 : Nat.land t8 M = t8 := lor_masked (lor_masked (land_masked_left ht4 _) (land_masked_left hb4 _)) (land_masked_left hu4 _)
  rw [land_shR1_of_masked hu8 D8 b8, land_shR1_of_masked hb8 D8 u8,
      land_shR1_of_masked ht8 D8 b8, land_shR1_of_masked hb8 D8 t8, land_shR1_of_masked hu8 D8 u8]
  set u16 := Nat.lor (Nat.land u8 (Nat.shiftRight b8 D8)) (Nat.land b8 (Nat.shiftRight u8 D8))
  set t16 := Nat.lor (Nat.lor (Nat.land t8 (Nat.shiftRight b8 D8)) (Nat.land b8 (Nat.shiftRight t8 D8))) (Nat.land u8 (Nat.shiftRight u8 D8))
  have hu16 : Nat.land u16 M = u16 := lor_masked (land_masked_left hu8 _) (land_masked_left hb8 _)
  have ht16 : Nat.land t16 M = t16 := lor_masked (lor_masked (land_masked_left ht8 _) (land_masked_left hb8 _)) (land_masked_left hu8 _)
  rw [land_shR1_of_masked ht16 D16 b, land_shR1_of_masked hu16 D16 u]

def pickMaskFast (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15AtFast M u s.2 d) 17 0
  let guard := tiles g (Nat.shiftLeft 1 279)
  let t1 := tiles g 1
  let p2g := Nat.lor pool2 guard
  let m2 := Nat.land pool2 (Nat.xor p2g (Nat.sub p2g t1))
  let ug := Nat.lor u guard
  let mu := Nat.land u (Nat.xor ug (Nat.sub ug t1))
  let has2 := Nat.land (diffuse 9 m2) t1
  let full2 := Nat.sub (Nat.shiftLeft has2 279) has2
  Nat.lor m2 (Nat.land mu (Nat.xor M full2))

lemma gatherAcc_ext {f1 f2 : Nat → Nat} (hf : ∀ d, f1 d = f2 d) :
    ∀ n acc, gatherAcc f1 n acc = gatherAcc f2 n acc
  | 0, _ => rfl
  | n + 1, acc => by rw [gatherAcc, gatherAcc, hf (n + 1)]; exact gatherAcc_ext hf n _

lemma pickMaskFast_eq (g M : Nat) (s : Nat × Nat) (hb : Nat.land s.2 M = s.2) :
    pickMaskFast g M s = pickMask g M s := by
  unfold pickMaskFast pickMask firstPerLane
  dsimp only
  set u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  have hu : Nat.land u M = u := by
    apply Nat.eq_of_testBit_eq; intro i
    dsimp only [u]
    simp only [testBit_land']
    cases M.testBit i <;> cases (Nat.xor M s.1).testBit i <;> cases (Nat.xor M s.2).testBit i <;> rfl
  rw [gatherAcc_ext (fun d => two15AtFast_eq hu hb d)]

def splitLanesFast (g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let mask := pickMaskFast g M s
  let off := Nat.shiftLeft 560 g
  (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 off),
   Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) off))

lemma splitLanesFast_eq (g M : Nat) (s : Nat × Nat) (hb : Nat.land s.2 M = s.2) :
    splitLanesFast g M s = splitLanes g M s := by
  unfold splitLanesFast splitLanes
  dsimp only
  rw [pickMaskFast_eq g M s hb]

lemma splitLanes_masked (N g : Nat) (s : Nat × Nat)
    (h1 : Nat.land s.1 (tiles g (low N)) = s.1) (h2 : Nat.land s.2 (tiles g (low N)) = s.2) :
    let M := tiles g (low N)
    let off := Nat.shiftLeft 560 g
    let M' := Nat.lor M (Nat.shiftLeft M off)
    Nat.land (splitLanes g M s).1 M' = (splitLanes g M s).1 ∧
    Nat.land (splitLanes g M s).2 M' = (splitLanes g M s).2 := by
  set M := tiles g (low N)
  dsimp only [splitLanes]
  set mask := pickMask g M s
  set off := Nat.shiftLeft 560 g
  set M' := Nat.lor M (Nat.shiftLeft M off)
  have hm : Nat.land mask M = mask := by
    apply Nat.eq_of_testBit_eq; intro i; rw [testBit_land']
    cases hmk : mask.testBit i
    · rfl
    · have hmi : M.testBit i = true := pickMask_sub_M (N := N) (g := g) s hmk
      simp [hmi]
  have hshl : ∀ x, Nat.land x M = x → Nat.land (Nat.shiftLeft x off) M' = Nat.shiftLeft x off := by
    intro x hx
    apply Nat.eq_of_testBit_eq; intro i
    dsimp only [M']
    rw [testBit_land', testBit_lor', testBit_shl', testBit_shl']
    by_cases hi : off ≤ i
    · have hxi : (x.testBit (i - off) && M.testBit (i - off)) = x.testBit (i - off) := by
        rw [← testBit_land', hx]
      simp only [hi, decide_true, Bool.true_and]
      cases hxb : x.testBit (i - off) <;> cases hmb : M.testBit (i - off) <;> cases M.testBit i <;> simp_all
    · simp [hi]
  have hlo : ∀ x, Nat.land x M = x → Nat.land x M' = x := by
    intro x hx
    apply Nat.eq_of_testBit_eq; intro i
    have hxi : (x.testBit i && M.testBit i) = x.testBit i := by rw [← testBit_land', hx]
    dsimp only [M']
    rw [testBit_land', testBit_lor']
    cases hxb : x.testBit i <;> cases hmb : M.testBit i <;> cases (Nat.shiftLeft M off).testBit i <;> simp_all
  constructor
  · exact lor_masked (lor_masked (hlo s.1 h1) (hlo mask hm)) (hshl s.1 h1)
  · exact lor_masked (hlo s.2 h2) (hshl _ (lor_masked h2 hm))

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
  cases e0 : Nat.beq a 0 with
  | false => rfl
  | true =>
    have hz := Nat.beq_eq.mp e0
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
    change ∃ k < l.count + r.count, Fact 279 c true k (joinBits (560 * l.count) l.red r.red) ∧
      Fact 279 c false k (joinBits (560 * l.count) l.blue r.blue)
    by_cases hleft : j < 2 ^ g
    · have ha' : Bit (Nat.land a keep) (560 * j) := bit_and.mpr ⟨ha, bit_low.mpr (by omega)⟩
      obtain ⟨k, hk, hfr, hfb⟩ :=
        ih _ (Nat.land s.1 keep, Nat.land s.2 keep) j hleft ha' (fact_and_left hr) (fact_and_left hb)
      change k < l.count at hk
      refine ⟨k, by omega, ?_, ?_⟩
      · intro x hx h
        exact hfr x hx ((join_lo (by omega : 560 * k + x < 560 * l.count)).mp h)
      · intro x hx h
        exact hfb x hx ((join_lo (by omega : 560 * k + x < 560 * l.count)).mp h)
    · let j' := j - 2 ^ g
      have hj' : j' < 2 ^ g := by
        rw [Nat.pow_succ] at hj
        dsimp [j']
        omega
      have hshift (x : Nat) : 560 * j' + x + off = 560 * j + x := by
        dsimp [j']
        omega
      have ha' : Bit (Nat.shiftRight a off) (560 * j') :=
        bit_down.mpr (by simpa only [Nat.add_zero] using (hshift 0).symm ▸ ha)
      have shiftFact {v : Bool} {m : Nat} (hf : Fact 279 c v j m) :
          Fact 279 c v j' (Nat.shiftRight m off) := by
        intro x hx h
        have hx' := bit_down.mp h
        change Bit m (560 * j' + x + off) at hx'
        rw [hshift] at hx'
        exact hf x hx hx'
      obtain ⟨k, hk, hfr, hfb⟩ := ih _ (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off) j' hj' ha'
        (shiftFact hr) (shiftFact hb)
      change k < r.count at hk
      refine ⟨l.count + k, by omega, ?_, ?_⟩
      · intro x hx h
        have hc := (join_hi (by omega : 560 * l.count ≤ 560 * (l.count + k) + x)).mp h
        exact hfr x hx (by
          change Bit r.red (560 * (l.count + k) + x - 560 * l.count) at hc
          rwa [show 560 * (l.count + k) + x - 560 * l.count = 560 * k + x by omega] at hc)
      · intro x hx h
        have hc := (join_hi (by omega : 560 * l.count ≤ 560 * (l.count + k) + x)).mp h
        exact hfb x hx (by
          change Bit r.blue (560 * (l.count + k) + x - 560 * l.count) at hc
          rwa [show 560 * (l.count + k) + x - 560 * l.count = 560 * k + x by omega] at hc)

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
    have hlt := (Nat.log2_lt (n := n - 1) (by omega)).mp (Nat.lt_succ_self (n - 1).log2)
    simpa [width, hn'] using (show n ≤ 2 ^ ((n - 1).log2 + 1) by omega)

private def active (g n : Nat) : Nat := Nat.land (tiles g 1) (low (Nat.mul 560 n))

private lemma active_bit {g n j : Nat} (hj : j < 2 ^ g) (hn : j < n) :
    Bit (active g n) (560 * j) := by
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

private lemma stateOk_land_fst {g j c s} (hs : StateOk 279 g j c s) :
    Nat.land s.1 (tiles g (low 279)) = s.1 := by
  apply Nat.eq_of_testBit_eq; intro i
  change (s.1 &&& tiles g (low 279)).testBit i = s.1.testBit i
  rw [Nat.testBit_and]
  cases h : s.1.testBit i with
  | false => simp
  | true =>
    have hi : i < 560 * 2 ^ g := bit_lt_bound hs.2.2.2.2.1 h
    have hq : i / 560 < 2 ^ g := Nat.div_lt_of_lt_mul (by omega)
    have hr : i % 560 < 560 := Nat.mod_lt _ (by decide)
    have heq : 560 * (i / 560) + i % 560 = i := by omega
    have hlt279 : i % 560 < 279 := by
      by_contra! hge
      exact hs.2.2.1 (i / 560) (i % 560) hq hge hr (by simpa [AtBit, Bit, heq] using h)
    have hM : Bit (tiles g (low 279)) i := by
      rw [← heq]
      exact (tile_bit g (low_lt_512 (by decide)) hq hr).mpr (bit_low.mpr hlt279)
    simp [Bit] at hM
    simp [hM]

private lemma stateOk_land_snd {g j c s} (hs : StateOk 279 g j c s) :
    Nat.land s.2 (tiles g (low 279)) = s.2 := by
  apply Nat.eq_of_testBit_eq; intro i
  change (s.2 &&& tiles g (low 279)).testBit i = s.2.testBit i
  rw [Nat.testBit_and]
  cases h : s.2.testBit i with
  | false => simp
  | true =>
    have hi : i < 560 * 2 ^ g := bit_lt_bound hs.2.2.2.2.2 h
    have hq : i / 560 < 2 ^ g := Nat.div_lt_of_lt_mul (by omega)
    have hr : i % 560 < 560 := Nat.mod_lt _ (by decide)
    have heq : 560 * (i / 560) + i % 560 = i := by omega
    have hlt279 : i % 560 < 279 := by
      by_contra! hge
      exact hs.2.2.2.1 (i / 560) (i % 560) hq hge hr (by simpa [AtBit, Bit, heq] using h)
    have hM : Bit (tiles g (low 279)) i := by
      rw [← heq]
      exact (tile_bit g (low_lt_512 (by decide)) hq hr).mpr (bit_low.mpr hlt279)
    simp [Bit] at hM
    simp [hM]

private def trail : List Nat → Nat → Nat → (Nat × Nat) → Bool
  | [], _, _, _ => false
  | fuel :: tail, g, a, s =>
    let t := advanceFast (tiles g (low 279)) fuel s
    let a' := unresolved a t
    match Nat.beq a' 0 with
    | true => true
    | false =>
      let z := compact g a' t
      let g' := width z.count
      let u := active g' z.count
      trail tail (Nat.add g' 1) (Nat.lor u (Nat.shiftLeft u (Nat.shiftLeft 560 g')))
        (splitLanesFast g' (tiles g' (low 279)) (clipped g' z.red z.blue))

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
    let M := tiles g (low 279)
    have hadv_eq : advanceFast M fuel s = advance M fuel s :=
      advanceFast_eq M fuel s (stateOk_land_fst hs)
    let t := advanceFast M fuel s
    let a' := unresolved a t
    let z := compact g a' t
    let g' := width z.count
    let u := active g' z.count
    have ht : StateOk 279 g j c t := by
      dsimp only [t]; rw [hadv_eq]
      exact advance_sound (by decide) hj hn fuel s hs
    have ha' : Bit a' (560 * j) := unresolved_bit hj ht ha
    obtain ⟨k, hk, hfr, hfb⟩ := compact_cover g a' t j hj ha' ht.1 ht.2.1
    change k < z.count at hk
    have hk' : k < 2 ^ g' := lt_of_lt_of_le hk (width_ge z.count)
    have hclip : StateOk 279 g' k c (clipped g' z.red z.blue) := clip_sound hfr hfb
    have hsplit_eq : splitLanesFast g' (tiles g' (low 279)) (clipped g' z.red z.blue) =
        splitLanes g' (tiles g' (low 279)) (clipped g' z.red z.blue) :=
      splitLanesFast_eq g' (tiles g' (low 279)) (clipped g' z.red z.blue) (stateOk_land_snd hclip)
    obtain ⟨k', hk'', hbound, hst⟩ :=
      splitLanes_sound (by decide) hk' hclip hclip.2.2.1 hclip.2.2.2.1
        hclip.2.2.2.2.1 hclip.2.2.2.2.2
    have hact := active_step hk'' (active_bit hk' hk)
    rw [← tiles_shift_eq] at hact
    change (match Nat.beq a' 0 with | true => true | false => _) = true at h
    rw [nonzero_mask ha'] at h
    dsimp only at h
    change trail rounds (g' + 1) (u.lor (u.shiftLeft (Nat.shiftLeft 560 g')))
      (splitLanesFast g' (tiles g' (low 279)) (clipped g' z.red z.blue)) = true at h
    rw [hsplit_eq] at h
    exact ih _ _ _ _ hbound hst hact h

private def rejectCompact (g h code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add h 1) code s
  (Nat.ble z.size (Nat.shiftLeft 1 g)) &&
    trail [4, 3, 5] g (active g z.size) (clipped g z.red z.blue)

private lemma rejectCompact_sound {g h code : Nat} {s : Nat × Nat}
    (hchk : rejectCompact g h code s = true) : ClosedState 279 s := by
  intro c hn fr fb
  obtain ⟨hz, htrail⟩ := Bool.and_eq_true_iff.mp hchk
  let z := collect (h + 1) code s
  have hsize : z.size ≤ 2 ^ g := by
    have hshift : z.size ≤ Nat.shiftLeft 1 g := Nat.ble_eq.mp hz
    simpa [Nat.shiftLeft_eq] using hshift
  obtain ⟨_, j, hj, hfr, hfb⟩ :=
    collect_cover (by decide : 279 ≤ 279) (h + 1) code s fr fb
  change j < z.size at hj
  have hj' : j < 2 ^ g := lt_of_lt_of_le hj hsize
  exact trail_sound hn [4, 3, 5] _ _ _ j hj' (clip_sound hfr hfb) (active_bit hj' hj) htrail


private lemma pk (g h code : Nat) {s : Nat × Nat}
    (hk : rejectCompact g h code s = true := by decide +kernel) : ClosedState 279 s :=
  rejectCompact_sound hk

set_option maxHeartbeats 0 in
theorem cube : ClosedP 4 [(129, false), (130, false), (131, true), (135, false), (126, false), (144, false), (123, false), (153, false), (117, false), (105, false), (99, false), (96, false), (121, false), (90, false), (87, false), (136, false)] (rootF 4) :=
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
(brp 123
(vacF 123)
(brp 153
(vacF 153)
(brp 117
(vacF 117)
(brp 105
(vacF 105)
(brp 99
(vacF 99)
(brp 96
(vacF 96)
(brp 121
(vacF 121)
(brp 90
(vacF 90)
(brp 87
(vacF 87)
(brp 136
(vacF 136)
(up (br 120
(br 141
(br 122
(br 111
(br 97
(br 54
(pk 7 10 0x1910af9369c89cb1a136bd8bd8afa8e0ff31aaf87faf29cace1810ab5a5470bb18a0d5634b495aac90e19b5bc62461d8356c61c2dec69665e54944c18a4683153908d635670c4ad215f4e42b58d2d2ac90e2d263432eb482a6adb02176b4b9e15ac6abe89a9a10e2725083c8ab2653d)
(pk 7 9 0x284dd31a29a136284c518d2b559056ab20612b549097054baaafa9a8982b5492da08125c2a43d04b63411aac8458a951dd5534b1018a4ea265983548b038838b1a4595a2a415aac807a7f952a6a262fa0ad5f58d0a90a96f4b6a8e28e03d224a9534b112569))
(br 106
(pk 7 10 0x9f8c38b48ba942afa9a4f82f6b6a861855d54d45c9b31427c2ce1695351327d5f1751750a4aea52a860b1ace52a9a8b97622e15f26d751592865346d09b17144c29a89abe36657c57c9b2ac23e0495355f1cd475ec58c898b19131a445c28434430a508924591a16727cc51cc09e8ba55b2e13e5d845d43050abe1b54d1ac9b5a4b3)
(br 127
(pk 7 11 0x2be13e26457c6fc55af65b46e45358d5f48d2cc5344f8b68b683fafa27d4915f0b48afb1a468d211a57c7f534b344cd10688d203f9523c8872342a46889e843b060f25991a5582ec72c7f53459c44d7b2b49f1492da15226d690a92920de9e9220beabea4857d49057db32ad472cc7f2c4cb0a1889a9a4d84d8348348a38febd9660bab72b3a264f85a56d0d98b692e59a8e17557c17b14c972cd432c4c5)
(pk 4 5 0x52a8614a58d4d05ed435b417557c9b534c5))))
(br 119
(pk 7 11 0x162053a9a3684f8a494d20c458272418a32f44f94e7f8af8c39462b661d4d0b1192a1a2e5d81435f54d5dc05594328d4d5dcbb1691b92ec2ec16923517054aee55afa4a99214d25c5f4bb08d15f25d4315b1431392ed5925429a14d2348313e5d99a7f9a21623442c468aa608b2b22be1d357d6916916d245535d5430b117b50c564bd86584596248aeaa481695d4acabeea85d48716245a9a0c961c1225e88b5ad3d2acd5)
(br 97
(br 104
(br 81
(pk 6 10 0xd5a8611a17b61c5585283699262a9a0c561c55a86bb82ad5b08d524064ab6bd8df95711d8715b2ad4d27c5b45b5590be952a4afe02fadaac83e88d5241575dc8f50d6f)
(pk 7 10 0x2a4176af98a16d51c5d82956d29a5493e0b4adab783fd6d56c5bc11ab79fe0be91ac6abea4818ad4ada1babe8388490b3b12b684eaeab4a8e1fe06d0ea0da46ad203691ac683783eaeab4b62afa9a4b8538224ff08f1666292e0810ad9fe11e29d592353908d14725c31a61c8d08d29cff0c505587a4691ea68da02748f50d7509f15f0bbabe3698d2354d55ccd))
(br 106
(pk 7 11 0x27a28e2d24591ab6851c8716d33428e2785590e45843850d4725c15314351c875a48b1bd6f14917606446d324c6a9a1924d99a17a175324cd0c92ec870ac8ab8de598b88508de2ead8826cc945c8704d9926692eaf82240f2198a6abe5d93610e628669790bc99a0cd5c5570b38cf91689ad2a385ad7b16730e0f228e21d6922c136bd99acf85a55912e0a75e4cd57d4d1b49f)
(pk 7 10 0x4f4a3aceb6828eca92e2a62d2a3ada27a4d84ba860a398759d6d0a392ea18deb7851ccd05b5572040da4997617155c136ab9026690e14934a40844c58855ccd2054d6c46445b4a685b56951d67040a9a15b2c619a40a9abd89e8b92eaf828d4d0cd1465083986d02c4ab5ec17b2855b26c8b1463b852433451a9a3e84f456d4d26ca11470cd146c18a39b14f54325cff)))
(br 101
(pk 7 11 0x98821d852cc10e989362da226c298a6a8378c50a392217b2da2c9324f80deb790e0adb1e4893e2da33662a8e45af203392228e18f15648a9a4693e1475f404b9562dabea685ed4d28cc90b3ada2da0b3ada3faea2fa04693a55adab4a8e15f5f4234548be8fabc8bd96308d57cb35241522f64893e35e5a42dad58bdbce16630ace2d231a468b4b62af8fea68318bd89127ccd3fcd1)
(pk 6 10 0x17a1771fc0b246ad22d2316d1ab2b68b6a7e16d10d491690c691aaf85d459d690beaea2ceb498ac485d47f1675a56d0469775a45d4322bbad2d8abe898558538538ab63429c9157c244c53354d)))))
(br 158
(br 106
(br 119
(pk 6 10 0x15319e32c2ba2d62bac39365f85755315309d122ae9566580aeb0ea9936ab814e4d93a3345b16b1410bb821db1615535747509b334912f531)
(br 161
(pk 4 5 0xbd2ae15655ccd33c14267833cbd55cc3)
(br 182
(pk 7 9 0x4f85e8b18abaeeae90e65827c54d3132d1305dcbd95766cb313103b59f27d9b32ccd05999a2d6b38458b3866966ab86e17a0cb335310bd0ae93e65ace489860c350430eab8668c37adc103355730d8b18f0bd15d504504aead2658c385ad87335574c49b)
(pk 7 11 0xc79663360ed19f66ccd2accb029c55ced05b66cb3334cf09d0b325c2d698833acdade33d570dc19ea4825ccb0aca925093e0cf3344b97a489860aca62558ab8c7a6205eac619558d5963cab9666786c4bd0bd55cc30b58bb96b5753117716b2f4c35a444c6acb594917755cc361c9b))))
(br 74
(pk 6 10 0xa33fc1766494e5e9de37421433a4d8519533bc504ab8cdababa97a0d78adb3a66d812a450cdd0a316350cbd3fc2a67785248d15350cab05248d2ad9b334cf)
(br 66
(pk 7 12 0x488a99025ec204c90a99962821b31dab6816cbf26c8b33cbd028256aa61412b4bd966768769be89819b604ed19b1465e99e2826582c6519960cb59cdd0cb0a32d66797ab68b59de7f85053101a58f50466cff33c2da658336488cdb0232466cbd33c59c5e9967f9da033d533bd6b19b16d0ab5dc9b1967699aba82fc659fe07f82f9366499e13626203fcb3262cd95ab6902659da0cc9da5985eca75240812cced32c33c9b0cf0ff29cef33595)
(pk 7 11 0x2ed310a10a1952b68bb8aeb360c9ad6c89435b4ff19b0b1a82c78b59770c3286cd9429899e0bd0a117aab9860a997e6793617614e66ccf0a31960a35759b3fcef33414d244df05bd3132c15215a1462de98936659da0df2846548d374c35ec7785f868d970bb986659da17730c1361467f97aa1832cff3bccd5d475))))
(br 166
(br 102
(br 98
(br 171
(pk 7 9 0x4f94e0b345c8133c294cf8196caafa2f632cbeb4a4098605915f04097ebd8af823aee4fb62619a215f0814c49f0ac84d84f922769661735dc3bc45d7b284a333c16761c4719e0488f6374692fc19d2042b25dd313b57909f0cf20433ced0dd1776d46962d5f30d5d)
(pk 7 11 0x9f1de16328c102ba83486d1fe538b1858ca35ec2c651b3e1b5176b4cf076aba179382368778b194733d5d28c2d61dad2b022f21460d236b0205199ebcaead6b3e302302d28ba8c0bd20ab0ab57d81143067da133d735d5796b41da61858d7333d5d5eca109f14e30c1664f825c9f14617757c9109104093e2455f4c55d3b4cb))
(br 106
(br 119
(pk 3 5 0x30e2be67aaea98cb)
(br 77
(pk 6 9 0x32c36855c5f86c4bf33d6b2f460cbb8b5ada17a5fb0e1da524524a117a2f22ba468195793b4cb076862d5957430c5244f5edcf076a8617a61b3e0b3186ce830d593b55733d5f)
(pk 7 12 0x18d05eaf60b9b1a5ec4f18ccf0a395717a116294a15ec51c294348348a55245e94e14a50abe17a0b9af6a49561435ec2f452986508a496319d14918f51c51c2b2bc8acabaafb9e1baf617714a09f57d59675572cccf0ab856cc35ec9f1491635755f0ab15702d956bd93e57d4732c8d)))
(br 82
(pk 7 13 0xbb0670a32be7f8550d10a16941fe6ea92468409491491c11b4a10b683babe2b8a113e5e936618c0845af61465ec11c4f028d492246718c28455c186bd861aaed290216d15966d7b0acaf215766cb98acabe538abb2ac6813eb6aae19d156538af986bdb4aa491a0b5a922da5eb3e0519865faae2925ec5244f03b5a750c61b3e18604f95316cbd3b55757c9b33c2ec33c6341e4508b68c2d29763686881364b9760f61a41acbd2fd1728cef)
(pk 7 10 0x68855cb32720ab29c2e645966bd99e0bf33c9b1730c919eab817eb985f902678ff28cef0a485530c1664285533c54c5b417a429224f8c316d1ad16b2f55f15336208116b2f59f16b0c36cd5757c6533c9b05e95b16c66c36667aa6ab8a18b11fe2b616256c8533ca33bd75))))
(br 106
(br 137
(br 111
(pk 5 6 0x15317b0ad936a98c78aeab254c30c63430d7b6748d57d49)
(br 97
(pk 7 10 0x2ae1573b57b0ab31414722c831692ad9f0b58c5068ad248aae5f8bd83b44f0d11e757414233e49aeadc8ce658c682959f5ed4909f0be17e5085389f068b423a82b2ceaba3b4a113c5e4674a1131142279223166fcbb55d5f)
(pk 7 11 0x2a6768ab84598a26c5b16718f0c53b557068ad21daab85a54767d6d2f64893e1760bb3b49f0b4b3e21c19cab93e2a6458b6065dc35d41a2d9ad2126b184984990e2fc24c574ed27de719c14e688b483b9da4f85a49f068ad227926cf8a9823429c753449318f0c699d574ed27d572455f)))
(br 152
(pk 7 10 0x31e25d7b0afa926f826c8b0bd2c62e6ba85e8b9abaaf9221261665daae6782f4d88afaba1960bd6cd7716d29219e5ea8614257433cbd315752442ba2babaabe1775745757530c15d57cbb062942ba99eab90e122116678598ab986e7856836b0a695b90bd0489163685e90a628ab8873bc2da54c30ea482f4cf63d631592ea31eb1832d852baa9abe488c79870c799eb1830c8b57d7b1530ba97ac885e9530d897ac88d2195153644c361d5726cbf)
(br 95
(pk 6 9 0x52832d7914922c32d675b417a508659162ce5b5695642cc0de0e25e922294a10458c58ceabab4abeac8368590af99e45ada4d8498b4ab222ed58688b3af61265ad6d15f1955ed5955cc5)
(pk 7 10 0x2a6af9575b437c75455d750c69851c55d57c574116af9be0cb5ecab93e46857c8b08d0bcb1a15d614c6af6afa92176ab99eac86f8c295757c55c5248b0df0cb17928eb4abeb3ada1692aeb68df0a1b3667870d5d15d0bc8e22f2bab726582f2c6abaa4866cc5aba2f266c33a5e5d362dd555d5f56487))))
(br 98
(br 127
(br 80
(pk 6 9 0xa305a513146619ba0a345c1a44883d8a35ecc315f02e9851b434ab997a51ab20439da30cbd09b2ee0ce6195205d1da5487697a51aea678af81526b55f26d1309f14309f44c9b11330d8105ed310c32a55f32cdf)
(br 179
(pk 6 8 0x429a22ec2d21751fd132ec1662184990a5f8619ba5e8548c309315917b4c430c59abe4881c4bd0ba97a2eeaeae6519da16611a30d5f37ccb)
(pk 7 10 0x2f4126b99a20b4ae66885e98637c2bec2828ced5cccb44c2eeb98b4824cbf5ccd11beac828cbf0dd2f444c28cab0519dab999619e61428da50913622bad09871130214412a5812b2d297a24b7e2ee4c45dcbab3e1fd2a42a4dd6042fc624bb830c8f2fca302ba3f9768984e97e68828cc30711865f9ba5e8ae83cab21be27c1da3f97a89830cc91d35cca332d7d)))
(br 97
(br 171
(pk 6 9 0x12208725c5182455f5749f11300ce34b824e81ec972f4bf37427c17d57c9f44c5644f807b5eca356cbd0beab231617b245595741465eaea3497e6885e4a1050aea5483d81a48f28c17d5d45646d1a49f2fccf)
(br 101
(pk 6 10 0x1be1670cda8e6f92e0bd56456430a56db95d48b06e4cf20421c21cb151cdf043810e50b72c2aea1c344cbbaba76abe4885e8234ab33ca3)
(pk 7 11 0xa32fc2fccf22c15267afa2ba5a41536155f11327c6ac1a4ac8dacf84e8af8ee226d5af608b12d6937c2fc28cbda620692ba14a3661161e55f1a5851b55933ca10356b3861d6711c9f28c5b424c8bace17d5b413a244670911ed9d164bf08118122c519ba09109b2ea4583d8672c55f04f8da15f284910ada8e518a384c46927c1a42fa5655f1b59d22cbf33cbd)))
(br 137
(pk 6 10 0x6755f27cdf15317b02ba50aae49aa63f85745d59f2ae2ce0fecfb36a38ae9570c2aea55d8f54c18170c2eeaeaaea9abe4f82a6c78b385ec7f18154d5f32c9f37ced)
(pk 7 11 0xa993e1b15743f8ab16721d5f043996196ac8a99926f84d84d91615d26c604852f4346b98282af8d19415ac690bf0a321c55bd6c7826ca31570df1fc68cae8d24394210e30263c9b0d18fe5e95d5f57517b0c79165dd750c78a15d41bec79735edad17b0cd9161ad5cd175d4bd1770a155d5d564cf))))
(br 110
(pk 6 10 0x65844c234a332c1464d97e7f85e8c09466182ceb695f32c2fcbb8ea8c3aceb6809944ca90b491ab39962825fb2a7f90a17e59c2fca31630c359c654a08a0946152b397e7f82fcff03455f55cc344ca5)
(br 82
(pk 5 6 0x11327ca90a32f46f8ab89b1410b328cff066d4319b30cbd564cf)
(pk 7 11 0xce4392211354c7f1630b1b3ebd8245d70489534c51357c9b32c5b4648899a219e5482c6e085ea6213609f1364597aac99e09f0bd635130871132f49108715f16728cff098b022ce5ea263f8b1850af61635dc0df97ac0a6289abe4d996c290a0bc82eecfb22b3ada068af2a9abe658508204a119159ccb15f054adaeaa827f8282af85097901fcbd1796055357d1332c15f55cd10c28b3aee48809125cbd2843aa2455f5e49b32cc31d575))))))
(br 118
(br 182
(br 97
(br 171
(pk 6 8 0x378669024bb3603763baba6a99aaf814667b3617519c1a26ab22afa862fe3325bc9714304f94a5186e5750c5316b792ecd86a8569756e46e86a86a8d4aea438be8c5baa8982ccd5335f557d47)
(pk 7 11 0x19ea186686684398a48826c50d631432fa1bab38e25281c5b933e0471c49f1ba33cc528cbd051c2ba89a82489aa1ba1163354700a3aea2cafe4fb36272067aea45a8217551c5d54167d5f2446f422c0e21a49f66d5d021cab1c466c912f4a3314cb))
(br 101
(br 98
(pk 7 10 0xe2859d5328c504870932f60bd06247168cab51ca33fc57c10ab9916024d5322d750af93e28d5d50410ecd89f027c712acff03fb3611aafb3e17d27d5751d130af9392343c8042a8e342afb962c89c88a4f92213e09121c54cbd8a9aae4f96612e27cab204cd)
(pk 7 11 0x504505131c11536f4504874c418f14698aa60cda8eb38fee2854dc5068ab2040ab65599a9cb2a0a30b38a09464090e5689f97a17919b19b67d671fc0fe6e4b32f2a0a263357521414e32e45abe0baabebc92213e55d470b315d24433e55a8e6684f8ae90e2baa083343355d55d534c4d5))
(pk 7 13 0x5e8cd0c537c17a4d98d04297a315590baae6504ae80851433159b1a4bd564a305e826c8b54d594c41e52baab9aa1572cc2042ae05b1cd47d9b70cb32a6ba98aa38488bd0b315d3157315f0bbae662ab69c84882ecd50b3215710b32ea2f62acc52044e45dd752f543334cf)))
(br 174
(br 98
(br 97
(pk 6 9 0x9744c33c1bac38e25185194167457c28d5906c57724541066a8e22666c4c454d7757c9109728dab32c61c19ad8abe2f666c624dd51d8105dcbf8bf93e89abe09f25c3755f51d57)
(pk 7 12 0xb386595a12a6a88f94121c5649b062c24451aeebaa8e0a336ebba721020af8baa390e2be26c20428c67051a8eabaee4f9966686841fdb11b12ae4d81bf13e5184f922bfaa61736a46a45dd732455f50457c6c59b0bd2ac55c0ce1563fafebb93ea3996898238a304f1468f8cd853abe08d5ec488c975413e5195f47ccb16715f0e217332da32453f19309884f94613e2b49132d13504ff))
(pk 7 11 0x619be2824a80a933c953fc13e32d4144d890df19617a11a6692a19a1961966182ad1f254ff0ac9861967fb36a3af605fd47604c307fa7e27eac89897b44ccb09f97a272334cf25415a122438a0a26334cb14703353926c4e577244ab98613924451ca08cd33c955d42f2ac86586a448986a3a26059a3eac93f33447c5fcb999623e19a30a226ce93e65b625ec0cc93e17f27cc344d5355d313555f))
(br 172
(br 161
(pk 6 10 0xc52e64888f8d1af6173346bdb5a4a8336c794655d7105cc7b67c5ed572f417b254b9828c598ba68c5ecc785185ed732ad9f1ed9b0519811fc57c34428c952ad9f5dccf3fc1fe67d392be2ee67d8117b55cc3)
(pk 7 11 0x65867ae64886593f55c11f664cf17f30c9f8c586e57966d475ec32a7f88f85e9ad62c28c7345b0c32f6c28c0af2cda8e4e5a53140614a118adc95730ddb06586e4c333d851130cb30c8fb5abc8334774fc37c2e63366357f245db4e55f))
(pk 7 10 0x9d2a619654cc50cf23ea1847c57c5dd432f4cf186b188f865868819a10ed49226797aa1abe12a26d5b3fc0c51d4910c6ae62c60cb245d557cff05198a0911fc37a63ccb1bec4aa60bd1aa0bd1d47f0bd15322cc532d5f44d41))))
(br 106
(br 152
(br 171
(pk 6 8 0x618c3861cc35ec77ad60c36fc30dbb19917f675590b593689abe17357d3f0bf8cd6ec1224985dc5dc9357cc39868986789b05e5d56756d56553)
(pk 7 11 0x23e0c1996afa26a082daafb3a47d5304fc8fb42b6860d4923eafad62922feb9832c664c35255f5642eea98ce844d9d32c1d2a9a3eaf85dcef13f1d554d5f24c44ca08a49de1855245d51f57d6b6c45cc5ad130c1abe9f82daacb3a11316d5659d32c16f5656d5cd535a413630d5f0d2b360d39d16958557d59022d9d30c47c47d8557c47d875ad7b))
(br 137
(pk 6 10 0x13e4897a2be13a15f22c7d0ceabe48926658b7837cc68d28e9b3a4d855da50e7b06ce8ceb1a46ab2af85bcc30c3aae30ebd830d7b37c9b5ad491490c51592445c55f55c57c2456909d2be5c55732d47)
(pk 7 11 0x6285d56d2fc7485f9962ce2ce2ce5f97a15f2e2acaaea38306c3ad60b59365fada08b6746943a46d5ec2f65582c667b5e36a748c1b3a19e2fe2858317f5ecab6355f565491592ae0c38cf5ec26c8f8bdb06b6ad617b2ac18d2cccf16f5ec77b360b18cf47c60c69d630a70cf22cc36348d0bd9862f6b18658d294e332694ce986c1936afab2a48bb8678ab5b41668f82cd1f5b55f51ccd)))
(pk 7 11 0x2beb399628226cbf3fc1465e8a10afa8eb39861361325485181f4a33a409caee5591a6699e4a89c91302ad6932c19649832c7d28d4701fccb44c28ce9504ff0519960a109d1a444c27455c5e8e25fab6c481f4a33a5470b68a324d3930cc5))))))
(br 159
(br 101
(br 162
(br 185
(br 127
(pk 7 9 0x771de2ba14e2c59512f3b4c514714e25e0ee469562c4cd0e716218a3752f2a4344778ed0498fa0c6538b3840a5e7698a16229a6884f85894e628dd2a43b45d4cd9660ab3b4470374c52ac3743156d27dcd0599a20732ac5d4b33b47b3347f0ed0469da6686286b49f335a30cd2c4bb)
(pk 7 11 0x9d859d3b51c5ad6d0aea7609322c4bca70b127cf504592605b44722c935ac5b4b884ec8b1654721cc5043ad617935a9d8334d695a2ac7351cef0b68d69de4881951cd47244c50c78c7a9abc867cad063cc52c56d504f539c2c65e52f0d533416b335315b416d20485059c813464381a4814bc910d68aea9ad185c459058dad2cc81214cd314ed))
(br 177
(pk 7 10 0x1be2381ba409be8580a75ad7b16b4ec8b1a26a863cb11791a26a86557913b31e6f98a73810e68a76162276bd86e86e962549fe2761715e56d13b2da6a9ce15a1626f86e95285b22076afe1aa27637cff65cc50d5026da7684175685a764c2fc7ad7563ce702b487326b38d68a9175314b13fd6d0b10b38b131e7398a31e6e82c4e7171374a942d41)
(br 89
(pk 7 11 0x738acb762b23345ad6d1572d6858b68b69ce16739c574cd42ddb21c05e5475ec85b36ac81dabd90b66ccd4ec0cd21630ab2085b725685b462a8223842db94c5673fc5ec85885ad62da16708b63d6d39c5c42baacade5ad0b21c5b43b4216ac862b2ecd8fe0c52c4df0ae86166d670538df63c19a1ed592cecdaf628221619abdb3616d3b5b90a72c56b3fdc3)
(pk 7 11 0x26cb586746756d374ff0bf12f12f13b22d9b314ed08b06289b56dd50bf0bf25e1622da26cbf1ed790ab9595e4b683bcd15a57f4ecd505b4e72c439c2d6d7b3e10b6e41625696d39cff59c3bc2da15b42cb695a738689aabcb220e709d8f221c9742d9b1590459dea38548b135a7f898834579354e705882e26e9feb3adaa08768e70a38fe558558ed4c59b20d93))))
(br 122
(br 158
(pk 6 7 0x2f6738aca620ff2cd9b0b115f3742cc2cd691475242ceaf827d7b22cbd3556b15f0166a3abe58ad22c61fe234b339cdf)
(br 186
(br 180
(pk 6 9 0x5b45ac5acb316d28eb99162e6b3828e6a8b987faf60ceb1e49ada7391628e33e58cb6a822c66face5881663fb360830ff33e58cbd3450b0b31475e43bc5c4674a742d6b354cd)
(br 202
(pk 7 10 0x204548bd95a7382924895a6a81f4c919316d5cce716d0d55242ceb6a9a4885b57355c8715b2f616755c2dacc8bca92489aa2ae2b2505dd07f1675050b03fd4766c22ca694e3366faf61521a9315730c9af229248a82b69ce588102598fe1165884f8ef147077a92b59162162cca7354cd)
(pk 7 11 0x2f4970ad0df27c5ac22cbd4bc5b04f9aa1de738b5868ac685aae19a0ef2b4e70870a6a5e569aa09b2c64b822c9f33433a6886f21cbd24439c346498c184d8989667f897ac6bd885aaebc8c9a821de2b65ed9b1670b396d2c497ac628e126ce8b1a5e6aa821620bb244e737dd71dc2820e6779aa065c9322c7797b3552f19b28206f6bc2cd9b3450b0a92ce17a2cc8716d0b35ecdf16719367c59885993645791671670b69624bd632454139d7f)))
(br 182
(br 179
(pk 5 7 0x2d67f8ab9592d650593049ad214714715a6fad27fb0607fbbebc837cb15a419f39d6950563)
(pk 7 11 0x1690c19ce2aeb59956442aeb58d13345646889d8b4ab2ca83fc3fd693340d1335c357cacb72ce8b4855cb49be0739160c188e739beb4b2a10aa0962334c502cdc355c35433a648a49aa468f233250427645ad20b1b7ac88779835a427645906e1858c910a75a46fabe30666408b11d9f5045c417b60c6659377c4764458cd199f306b49ce5887f827c27da32f4d10539aa4b81832ccbd3455f33579))
(pk 7 12 0x1fc5e5d506914955c116b49831664390a1762b26f827c3148b3543064d95f0c52bea39ce4880af926cfae6738fe588060c853aabc8e6cf8b9b02af862ac6978b98b98b4ab27f83c6af926cf87f8a0a162f697ac6b38538b597a14e17b5cc9f3fc2f25e833a6d56b2f569354cd))))
(br 102
(br 106
(pk 7 10 0xb199b0735aca716d3b458c5e83989d97368c5ac9b5741cc372b689da165986eb482f53d04f8bb20c47cb308f9661baba2e61cc25c5650b2cca706656d11f574b33b557058c8b292b58ce8a3a922b2bc85d48b0a39165ead6a6827cbb3b4216b18778e61315cc58cc1abe42c2f41474ed5b2b4ef68c8f84f88b09619f60c27cab5649b57491)
(pk 7 10 0x68a9a1220fe0fe55a9a7f835a59ada768978508b13bc07f2f4559a215d2f53d42c564b98afada76aea2ba29c14d3755d14e7f84ec9716d35611ab184689f0e191a58c852cd5f09d8489feae828ada039b3e1632cc815b45346b56d7ec8515d014ca72448716b07f3fc9f09f16d05b5ad1cc7f2ac8168d733b4c5))
(br 127
(pk 7 12 0x4597503fa5e25e308b3a7a10e17aae81623065593a8595f1631694f48511c21c1815ad694f4a1614dd0a093d15927aba9222da10ec291a17357c5b44bc1669e96d21d852140e74f55f5d47f3b40fe4384296d17315968c7f04f8b3564ca813e2b5a321d5d244ed12f2e60548e6b9b7e2b2306b482ea3f90e12276ae6508c1973183183185505ab7941836ac4737567534c5)
(br 152
(pk 7 11 0x1bcef23e0e62849d96326c57c68cc1ad208b16b2be55c5ac1f5d767d7568d9d04d92e0e648956438af82f6cdab204593a2be22c875a422c779222be09b5ec58c372b1922af9165ead61563068585fd0b1855acc1ad2048b46ce824d9d60d5f574d54f45cc15f17a49ada428b3847d67574c50acabe4f4354b9adaab83144384e835585306ebab2af8628ae9aa306af86a8628d575d595b408117a42875599183574d557d3d244ed)
(pk 6 10 0x1411a35640d1af27548d24427223e569da4382fcbb07d60c2f2acaae07347c66c735d716904d9061cdc360d591590ef60c2dac189b5a451c34477b065cd952fc913555d))))))
(br 93
(br 127
(br 102
(br 88
(pk 2 3 0x3d4a288b)
(br 209
(pk 7 10 0x142a6ae628a142a691a0a129dad0a70e90a72848342c3bcb485a54d0f528a33a3d56d20c5145a54d0f528a418a28a13b5ad2345345357303d4c55cd6d27c29c4b8564aea720f5535691452d2b1906858b209f09f3a54529212a5e84785397a17327cd13d443)
(pk 6 10 0x769422d22445cc7f2f5750534ed284c505985357327cd13d428448848a7a25411a2162e63f93e689ea13e2da76a8a12a10b139235870a713ea684f885a9a488c1859a16b49ea13e3b42dac3a923d54510db9)))
(br 104
(pk 6 10 0x31457cf5062a9a9784a82e6b38126b48dab6842cbd5d48710b0875340972e643ad2b68867ab7227607f19d5a56d3d4a28274f50499ea858a296910d7510b14912276862aba09331545255a3)
(pk 7 11 0x159574ed12f1955cc5cc3c8ed2854d0b4aea14e2854d04aaea15d235593b5a31691691455747d14e4d84f4bd09516718325e5398a09e8b25ec9512f08d5642b2bd81fc871752547368cc53b453409518710da304c44960c9b1c4a7025429da31b42b2d1906cf8ac8b3a9abd9327a9ce6484ec2ba738ac864a9abd86054d5a49f0508e720427639c8168d6309f1691d27383a49f26cb3314df)))
(br 115
(br 122
(pk 7 12 0xad8292baadaa084582b49b2c42f645a7a6f84a83c9450992eaafaf217b1b40ba1f49b2c498851441af61625995a6fab201f4b12b50b036a9a2e29e9323262ceafa82499aa08b0b39164392619529c4dc0ad2349b14321d6937d593145d4778bd09b2d219f59d4d1f455c26d5916753457c4da7a4c80da4c84d91a0bea6ab20fa08712a3897aba80d64d84daae16655d876a53d29cc9)
(br 152
(pk 7 11 0xa715d25415d13d6145957ced32456421c5b5b331e2c62baca82822eac6c7936a298a0254f41264aa8a2ba1835756904f4ae92a248aea76abb460935151f1430bf5b416d2b48b24c2fc68cafab2ae8539a325e254ed2442aec38ac9160b4a16f48ac8ac92213b60d696f55d0b19161226f84bd9324d4526cd5)
(pk 7 12 0x2ccb19161492b4df02fa8616937db317105e4a4b5e63c8b58d0b56407713e3e89964c9309f0b322c5d4749be0ad37caeab20c782822eb1eb1bf6318565430e91411756342c2cc3a4730ba9595a458d41175b32044bc504ba8a0b263e92662862867c9c8cfb4662862857d9f5640facf9830c1ad2ac9366aaba05e49b16317964d0b564d50b3aba5642b43a458d416cc58d5926cc55153b)))
(pk 7 11 0x7a820ca11ea0f550c8b050c5f5acbd0a72ae09b29d4d294cd13d0953d442c5e8f507b1365399a6481361364c4f5354b318357c2846a8528a191f355312ac16b174b116357c2b2ab9da1da064ad2c185ac9159c306b4ab26aaba0b1acea082fcb3355454ec4f4169564d54ec1aa0dd2944ecd51425fac605480c22db224094a6e8d550d4542cdf)))
(br 89
(br 111
(br 106
(pk 7 11 0x9d94d13b29aab851cb15140e72ae9e93b1975144305b5b317e15d2fc58d594ed4547c9b1b30e730eb68235470d2ac85246955c2bec58e189b27c2d2c18525473724689b39d3d0b6ae22760c522c3148539c16d17412c8516d59c970954513b05a56d28a568a48ba0c55155901cd6922d4739c492c4f5)
(br 98
(pk 7 12 0xa385ec59dc327c244ac8235452b410ab48b49875156d2c4f517b2ba3a42356709da8e15a47c1162d251c472b53b2042d208b204ad5645645b4bf47c9b02349166c5ecad1d215979c58c12235aced99627fa8a15a14147d6d0a3b0a30eb691a30626c228a295a2f63cab21955b4a68bd842ad2152a6892056ada408ff24423428eb488e2b2276a3afe05d2b43622491ad9a8a589ea7380d24291a2760b2429222fced)
(pk 4 6 0xa3a8a9d9521692da2f6a291a0a2a9a5248d39cd1)))
(br 115
(br 69
(pk 7 11 0x5645d45f952a285257b17b42c2345a4ac8b4ace8590e7a8ae885a8a0d11a44f54505382593b51c4f5ec59c5ed3b0caab2515b342cf50a2a164d9aa2f642cd98ae8b18408b108e568575a115d5649b5153b0ed15d15d5a4574e916318734eb6aea085b4e6cc8759d454c428eb984d8875a4093505b358c4ec1a724c40a8aa08d98a08a3a8a9d96212628242c1266a82e96d505b35148759c2f25357b0c597b147164d15a5593d4c5)
(br 75
(br 106
(pk 7 10 0x16747c214a28a62161451c46cc730c1836b1ace3789d8c191f5645146f0baa8aa09360875c412651d6710b0268c246ab2a284f458a16c385650b1620e65094e06490a628362e1ace469a23062ea1620b16cd4559cc5504f5)
(pk 7 10 0x3fc26d5d16d1db12a7f9da10e27ac389e94e2cea09ea0b6af67f94502f6ca90a469ea15f28a7681f4a916d0b690ab391a7a90e68821d6d0428ac8e648a622ea0caaeaacaf67f94d0539620b15ec2b5755c41742823cb3a2b29c94d07d17a3a6ab82ead2ba8a67a864d410ed1a7366c9aea0ad5c4bc86ccad654136bdafe2feb4ab213b09da8e204732442345342da6cdad175413d567514c5))
(pk 7 11 0x59c0fa4094e7a89d8564915140ba5345348d08d1b9192b9952439ea688a68a693b5a4515750a295d0c18c93fd4d21d6708d0a73d49d0ba8538d16cca3ada1475041f55d32a1593448d5145643a4ff0469a25fd675345d425421d63564ed244c50255473d4d5)))
(pk 0 0 0x0)))
(br 85
(br 111
(pk 4 6 0x1de48aba1927fb060d532543)
(br 115
(pk 7 11 0xff3b404eb062b21471ccbf2455d03bd475cd454ec09b3bd5d1162ba5ea626a88f80fe8faba768a0839a3ea284994d040a86a293610e0775d47308707f1591647325c2f6b981a2b4af6a186057325c2744d8605830ca8fa5ed7311c5ec4bc4bd47042a5edfae63d8e6a689789316950c28eb98d11da398ad943039a5e0e221c850a72c57325d453fcc5)
(pk 6 10 0x27a12e25eb984bd3b514d104da762e61a239e26d5d4ec910b9a5e2ba192a4a621a2136aea764b898851c174569265f8a5062dbd68d5d4ec8b354ef)))
(br 95
(pk 6 11 0x9d89d87398a1ba54a8a6f85ad4534e3460df3558f0c79ce3744ec2da98b1e262c89aaa29363348b09d9aa3346f82ba989a70bc8ba4d9aa0d223e1ce26cd5514df58c8305a55f28a9d8574d558c93)
(pk 7 12 0x22cf534403aaea354970833fd3d0ca8e611f2543985e8b18ea418b49264b9ea6489c858d452724d851593145326ae858a9a0f228a4a8b126c7308718f1ea408a285a5590b158cf524c8b31415726cc90af90e0e751457d5958c4ecb1873873a86a6832663c7739c564534ba962b482f25c4e961c4681ced9962b48d98e9061dad2c5691cd435149b314df))))))
(br 171
(br 111
(br 78
(br 122
(br 97
(br 54
(pk 6 9 0xc6a722de05db7ec88c8ade13b3aac85ad1306fd916755919b16b44c37eceab29d85654315a16b234dd19b1a922e66c6a46cd6b1e5874d5675b459d3d)
(br 81
(pk 5 7 0x9c89aa2e2922ce9a89db3e1354ed3727c0d41994ed6d01bd994ed7d2b45b45b53b37481)
(pk 7 12 0x5f4ac854a7a19b2de40854c37eacabe9c84f5370ad39c271890a506b205bf0f59d17d0a4afa8993d56d990ac8598de15b5ec56cad205990ad2faa482ceca97d20452952ba82c56d19506353b6556d0755a49e814a8984c962b693d7042c44f475058ada52baa548588ba94a27a6a80b310258b0e56874ca1962baafaa48c8866c9cadab385b4d54f408f2656d0479325885b4d54f5874d425)))
(pk 7 10 0x26a0a916d272408b384fab25d8564152ba8d2be8b69594d4b33142cc4d444c9aada26abe98a13e2a45b45257d204ad09b0318fe3b24d902011d7d1fd1327c1ccb32c4cb39c26a06326ab3a2e27cbb09a9624f42ce5653504d5915645653d0d15d43767444ca4856437ec89594ed8d4d4692ccd5))
(br 137
(pk 7 10 0x39c5a47957d0b6afad28648ad9ceb1b822b62fa32e56d751a459cac86ac6919556d7d39d5d01021a4bb18a52a16061c814ec2f6be83493e9c8aea9a629866e8598b58ad912a483482be59942a485d885ab668a9a0b326c57d3706956413b2f6598d2b5aba6a815a738bf2a439c4ed915b4082d2830ca9292e285483bb4aa694a2be08bad6c38bd94d57d5d0af93e166b584ecb326d6d35417b30c6aaba0b6aa6af95d53430c2fab5af65b5495d4ed)
(br 97
(br 154
(br 157
(pk 7 9 0x15b19d5642d6ac95f0bf56cd50b697e564ed06a46f33a4f57b0bd97f66c2041629c936c8ada2722da1911bca313d27cdd5f5ab0176e1aced48ad827ca303794627c7959d5d09b16219d56cbf08109f09f6fdc359d6d027da916b5b4d54f587)
(br 172
(pk 5 6 0x13132c17f375390769666a9420be0cb17da90c515f5bc65d7b28575)
(pk 7 11 0x7781acb359cd50b599b5d419b5d587574c50c532c1d119b6858702ced0902baa9a6281873221a95acaf89eba8d22fcb3354a105f840a86348c5175058b0e9c86fc9c8d526c37e9897ec885f9ce262658be04096b2cc5acbf64423c588408de2de1a13146f16f2f65faeacd862839a2e13e3668bb3e13e37ed9ad6c3840866da10bab424082fa61c6d20539314e70b7b366cccb59d6d)))
(pk 6 8 0xe2548ae85f94aba9da1020389029dace5640d2375671a12ce2faacabaa698a1662ce06f2fcef03586ad5d4ed8d2cc691590bdab2ae82f6aca7a0ba9daa49362924ec6444f42354d5ed59634b3284d5))
(pk 7 14 0xb189e95d1ccd50b3a720d59669cada0b31e59d1da3553519127a3141669e8564b3574d505b42fedfb3a3cab2324324ed0768bb2ccd50a3058a861433b46a8f2c886aa7ac381952c56d6440b35b4d54f5ab4d49b06a9760b32a4664812fc1762b262a1616b6742ec2fc3c966b69aa9a94a17509f534c50b681ec9b4d4c93b410eb389f13513b26cb335531))))
(br 60
(br 186
(br 122
(pk 6 10 0x588be94d314e7028cb38faa68ad0ad14aea986548be8cd8d55b42b5370294c32b53117d0ceabe6aa7acc830d4316d1af2da66cd56a428656833c734519863e856cc32b59b5f549)
(br 137
(pk 7 10 0x14617b2b661aba0bd865d7127c9b4dc564a4a9a2be56c07d26ca12cd3d3542ec524524e70a6abe322b6aa6408b58ccada17615a0fa5089130c15aaea9a2a60bb3555d4f55f27c0ea0ea648c539c2fc4daa60c8a9ac09d52ce1d527a3a86e28cc32a4ed)
(pk 7 13 0x1815f4a493d1490c8b02294a93b45ec1425697b069534d503eaf6342534c54d466c33ad08674ad57448abe039285353b559014acdb22768528ad3543141da5283b4a50ccd56a40d54f56b14d0ed4d59103b4a953456cb785286598a18a7681a9ab36b3ada1a107385accdb52336d0986c3aba1ce1ce006f66ca31d4a91a12044d30ca10d098616607d4d4c30cb6c59b59d4d31531)))
(br 195
(br 122
(br 97
(pk 7 12 0x5f45b42b57d2c4534be9a520418a598a69420bb166c68409ba0af8eecf991534b14d40ee2f8366a682ed5f4d47774c26ab694d6445ec6cc5256b1495f56d44c2a45b45b4ea86459f6354d4d5670a69422da284d51529e84a0a51dc294379523360813757d69426ab389ab4226a2928bafac694613b13b5ad13018a9ca6a31a3669aad6b689aa9ab382656b4f46d)
(pk 6 8 0xb694d31414d13b4d4b359c0b34e56d44ce708987713e5d85b5132d62da9a8b593d16d4d42516b27609aad6b694d59c6d2ccd5))
(br 97
(br 154
(pk 7 14 0x2abda50c634e68c6ba2322142f68ed1435f5a95c41a1675670df8b3a7214219b19f1f49e823ace509ba4fb862f6d1b52ae8c88ce8a51324fb020d08534e9b42b3aba62a6226270c3756716b2fa0cdabad4acebd8ad8ce9620dcbdabe86ccc5035b520b3314e770d9b59d39068d5f7542be0da2ce528d228659df53558d6456d)
(pk 6 9 0x2dacfa920b89765189cb4a14617e54a9a768d29391130afa26d185b4813755d15d534c50b38b58910915ec2d659b5289aba0bdb4238a9daba9e85c4b58b8b222d6ae8d22be4ec2e29d94d59c0ed4ed5f4f4775b4d5))
(pk 7 10 0x4e439d5d4d4c51aa18a0b335431418ab697685a6a528518cfaba2fa57450d9f0dd31a166356ce8c7a86b6b229a87385d9ba2d60ae84a59ada6aa7a4d8146649da29a324534e7315310d50c50a939d3b04ec8d3b45ac22eb59666aaba16b57439d6d4f513)))
(br 177
(pk 7 10 0x2a40a1204c369409b2a54d34a7682da1136957d7054d314292a68a493d2ccd51b11aa18654827ae0b1a31a0b133c2ced9986408738635b330ca96454d0295f56cc4e48116b66429a7389d9865486653b06aa769eabeb682b69d89e8645c15355f0129522b2cc89eb4a28627a54b1afa9861a515950c8109eab629a4f4252a4e75f4f5)
(br 204
(br 122
(br 190
(pk 6 7 0xfe524ad09ab42629ce13e143564c50b308128cb133c74c2642b43d19d695c3059ca53744eca495abd82b64ba761a556d9b28cc3)
(pk 7 11 0x2dec68d18645935bc1910d59d19d1f46441e9aac68b78a184c8d9af6d2bda14357c354604c36959d3755918101e9aa0ce99e3f962aca7a27a32668d351391c367439c2c4cf02ec7f2646d6cd59070d9d4d56b089ab6c784d4bb0b11aad986e89a962ce8ac850d5933c68c2c4cf1aad98df814ad1b7e89816667ad62fedfab2cea76af8314e7070d39564cf0b30b359c30c2726fcc35646d0cf0c50b333ccb1fdb311f0c359d5b66d6d))
(br 154
(pk 7 12 0x13d3366442c41aaa1837452b7eceb222f82c46d0738da62afa17b50c5acbfb3a0d99c36fd910dd50c5f04e55d31419e528811460ceb225ec9919d4e46d3742f6cd81e8ed244d5285590b68284ed574c54c45b428c5b4c32a45f42babea7217f17f1bf66d6d4e42145fd39675590734a55f45f55d3a4c502859130c2b60bb6746d30c9f0bf8398528b6dfab20b15b406d5b49b0c8b3a3262d97636a2f650d5f33d595c4b33553b)
(pk 6 9 0x44cc30bf16730d9b0c3272d2832d9d0c34e4c506193e6a8204c31a509da2665857cb69869c9da06754927d592262e22b2226ffabe9d9aaae83b57b15b5b4122508ce8b30598fa50a262f65b53b57d3d)))
(br 122
(pk 7 11 0x26a3666d57b15f066d672957b6354d06ccc32a467d5f5e43669e80a56fd9d0a31869cacecd80c32b4a56cc35467b1e34a40844ca699634a619521861aa16652b1a9ab22b68cf93d0a69629a830d3d0129862860c50f4c367d357544f5a50e718611339c15f4d4b133c7f13d1b14d5b36357d)
(br 152
(pk 4 7 0x2ed353b45b42f25ec17b30d9b204ed574c5)
(br 137
(pk 5 6 0x21654827cbb05da76619da0811373b55d0d295d5f54d3145b4b889d9534dcd5)
(pk 7 14 0x2922722ce3b9da1522ce0da32259c7745cae9ba9a8162af8eaafa9c81352babda72cdace6285989e852a6ac88af86cd9b59c77354322548b387683a57b30cdd01dabd986b39aaae86757b4f433a352d0a7a59c0af8e62b619b56c2ceae8d24fb8661859d5d315a95f43a456cc31910c53a40ae8349324f9babe97b32261b520129867498d2957117b027cdd0d52cd9b59c2be166529aa0c3375396456d4d53b))))))))
(br 177
(br 42
(br 162
(br 195
(pk 6 8 0x5f4e71175c51326c1621972c4e731409b6cd9723e6a9660332c40772c57142c3a4589ce5d809b2b4ed2a4374e905d94d14d205b30d4adab581025dbea42d7d2c4c3)
(pk 7 11 0x4ecca85ed675340618bb45c162f1b1ebda9a29a16756d8f05694d2a5a15b5c10d50738a99aad0ada6886a8eb9c365436a418658cb9864bb9a06a96632c853b439209729593167684d55b57108b9ba15a85831487162738226629ce30c42c39c2c50b31461ae2344970c30c55d40ed26ce70569da61a7a29a5d43d46286298f0dd6446f6c4b12a57d))
(pk 7 12 0xa4a2614921c525135d403453963ce70a48c882e91213b5adf5665ed1495d4b15b419e3a62b25d55f30cb10ac9629dafa7a8898f50a10cb061b2a354354589ea5086cdb1152b3b220c32a4b3873a26beb820c39666aa92a68524f517515f664d50ed0c35d430cf52a53d))
(br 24
(br 122
(pk 7 10 0x14d3142cc23e534b3050d6d57cbb45cd50b10a496208d2c53d2cc27a36976068afac484695320c4f53728ccf0102538549366282a4534852e232ea2bca59a261960a289b204cb2a45c463c9e94d2143545b45358f6446cc67afaa2966589ce0a94f429a5288bafa374a31b314527a535752c4c3)
(br 118
(pk 6 10 0x62a8a0de1365f80d63793617526c52444c9b1f46653d214a10852ea5c4c52cc16d5d4c91751392eacc98a40830da5054cc3645453121ce2a6142324284c50c52cce744c54c28a57ce75f41f454d45284c35d4a9)
(pk 7 11 0x17142c6182950b10b1367382eab8a166192e2a57d0e728a0a542c21ce708730d750648e744cd11452b632a162294a2a2650967039d1369465439d135157d7054d16b061ae2345910618b352414e899a2a685d4a2a929e9aa0bb19506894ad2a160be94a40986a6832d0b1aa07498a858589aa15220ccf26c35454ca305498a8594a0692c42fa518e9204c3514dd)))
(br 122
(pk 7 12 0x628356598598bb44d1735427aaf8688b8936c88cb04c9aa2c4bb0c517d4ec624c8aa60c8ae2c795320c312a9a6e5199e29204d902548bb012db3214152378730409520816cc73514204c790a248a283983146f2b5712920cb1bca9094b32c42a4be8102c784095259aa6899ce0a94f411a32ea286e84a4b846897175204a92c41671916856d20465cacaa611261d1728cc3)
(br 118
(pk 7 10 0x738c5514286186a4a8a034b52af8c30afa92262524851451b49b35430cb898a5982ce629ce073976ba9861452ea4d8b693b30ca305b57518aa985d4c5625132044f45b417ec89cea28324629ce14ea9a260ad5145148930ca9)
(pk 7 12 0xbb0cb42c678366c3ace30e0e961c534be8c3ae2c890285986a286196d02a50b2c431e2b49b39c196e08c3ae261afa0898f67386191332c316be832a408549ce50836afa89821636661a8abeacee08739a2a698a04d90a2b239942061b0ea4a7a042c5d63c42c98ad68982b261ae234591514d5)))))
(br 186
(br 33
(br 122
(pk 7 11 0x534204588439a20b32c41435f4b126c438366bea8a1a2a6a26629ce14309b28c26c26ccb1fc5242cc55214b10cb0b32143441bcb1043b36284286cdafa2e9466299e0a99de5184084d8378c388e44afa548b884f8be902a698a0e61464485341bd7d2a4812b4c30ad059962d48a18afa7a09b2b571284d5)
(br 118
(pk 7 8 0x54c2a62fada10a17e54854ca10a36c4c54d439c2ccd518f33d43025ca11464f8315a90644a94d5675b45c4658a48b3952b68438d898a32254a6aa29860d52b410a2f8b395ab681d4c915d26e4f4ad57c0ea7384d875324153534af8ea619520cb6cc2feafa9a0af95a4f857d592853731513)
(pk 7 12 0x2840a332d9b5b4186cd80a365cc361d5d4c419ecd8b30812ce5b4346c39595741466581a428d871a132eb6ace3ea6a61873832a40986509670e734428cad8ad9ceaea26a68534c3056aa626a0d2519864f81cea6819e51a9a5093612e0d251825ca332cc366c19e39cb30e750c6cd130386cd81bca91a47d27c2c426acd94665986bea8a62839cb3262087284c305098a1429882fc9b0a694259a26428225a92ecd5)))
(br 122
(pk 7 11 0xa48fe4f8b38b32c42ccd114d14d59c3661b365ca6a26bfafa629ce0b33146aca184885c47d26cb32c4cf0a929a2b428e5482a48915a06247d5f549534252c4c30c31760b122435ea4a7ad48b694d0bb0b12cd4359c2be9e971284d5)
(br 118
(pk 7 11 0x17d0812fad99ce54c0c51ad7d2cc9b04895a0ad2445f49b2a409126cad1452a413e48ab23584d8ad1671470c51cecd8bb514a921cc3073873ace62827c910568ea2a6b3952618569961aa18a0b32b4629ce6590a19617b314314314ad32c7568c3243129b854d375c4c50a99b32a41861534dcc527c0d6618ca945314a91d5d50b30b36d4524c918ad485d8ae9496243141fcad39d7d26d13)
(pk 7 12 0x988ad8a995b39d130a916b5b4a680ca5884d8ea9863795205995aea92e1962cc5b0b317130d7b66c39c2a5d50d9afe6a5715f54531415a5d81bc732cc644a18bb05d96227a0e71ac97284b326c04f8cf2853d2cd310ad13d6a44d5671a9028535644875141221cca115d19b5357b564c3015f285a127cc304f5a926cbb0c50a104f942315e52cc8544cd5))))
(br 137
(pk 7 12 0x16d027ad7b7ebd95a2fa7a8c90a98ba2da2fa619ea0b695d39c5d514c505daba176176c8a8a0d62ecb335425c15a6186a8c34ed6d0bb16d2a431e2cd6d35470442d7d18f0e71392057d844c55143553d2c422e102276b69ce6287a9452ec1ea4b81d8ae0629024788b8ae93d57c772ecc368c2f64e5172160835142c42945742cbb16715d06450b285452042942c42c4492049730cdd)
(br 116
(pk 5 7 0x14529457428459c97514c33741cea68528409ce14d6cc11e1bc695acc3514c5)
(br 158
(pk 6 10 0x1355b439c2ba739bf1ac9b02769a84d9ce599aa5d82853504f9aa4882344ec9b09b03793656a8a7695214916b2a4ad02f65093e489aa11a2764d85b491355351ba3586e8f52c4c3)
(pk 7 11 0xa28738739ea0cfa6a858e7514bb05b425d7d3d4e705da8a29a1354ecb5ada7a82da2b49b51429a9a9eac89aa59862859c9d8ee0e18eeb692e9a8a68a4afa1ba9a89a89aa9a29a292be86ea6ac08920961ba1ba2b6468929abaa7a83589a91e11756c53414a2e240a2e6ea164b83b97610b25c18a408e61ea0d98ee9a9ba5db3e0a6a6a7a86c5350a514d2049737591514c3))))))))
(br 93
(br 78
(br 97
(br 119
(pk 6 8 0x3d8670712342be9a8d662857d351352be7a82f5350f502f53561d7717ca334426e14917a52b0e10208f146bd97abaa9a11a5d45d5373d4cd)
(br 79
(pk 7 11 0x9a85e94e0bd48c21d350e7ab22ee89a76629aa0713544d41da898e2053523354565351ac8d2f408e3b48717513948c565353d42504694d3140e29a8a698a5e85e88d3d411a12359d4d31412359cc50628b21940aeac80b471244474d4bd07d11a1322b646a467ab3e519a21121c42ce9a9aa26a1f46284f5351c4690918c517d08d0d2aca6a9c8628f51c41594d4f53546d03894a0a608e14d9f31404d59567d23234f528cdd)
(br 71
(pk 6 8 0x13d12616721d351355ec2342ce46a260bd91a3499a919aa5e8628ed135135314a30ac98a059234439aa08d21c1c4489469a97a26e5d42cefb859c715f52315f10e10e05909c8d28d353d4d1)
(br 47
(pk 7 11 0xcd0cd0450bd1521e8d63d827a35a6a4094e11226a4092e03e9a21a21c48125c1aa5e83549b1a45d44d46aafe7690e1283443451327a7a86ea6a0d210e899aa368df86a8cd2d21aa9eabe05b57b73dbf05657b4d45d5436dd2301ba3490244c362e48baa26cfabe4b86a89a9a21a2355750bd068aea139ea1ba3546921d6f)
(pk 6 9 0x1a21aa4d84d99a438438d10e720418a738da33419ca129c0aca6a6e94218a26a0aca6a50af66e82999a4083e8f534497)))))
(br 115
(pk 6 8 0x1665f9da067d233555d04f9aa1aa76a6a488b69390b329c2b2468675594d41392f49aab25398a1430635e45f14926a1351cc9d96613b5b445d3548c9f354f5)
(pk 7 11 0x27a17d2b20be519ea6885dc9f07b0b150d170a192a05eaea2957353417a3445d3d50b3341751f4f509a8a48b3a6a21613556c9f48cf5344bd19210e26248c5f08726a8f89d84ec4724c3352327c14e2f8244bf3443d16b23e0a711307b07b675235745f2f46904d52327c6680aeb9eb3a464fa76ad9aa12313119a2623355d57c4c44da9a1a203baf2afaba9d9aa0b33545f810e5e8be2b22b259c8727c27cbf4c5353b4cb)))
(br 177
(br 103
(br 122
(br 104
(pk 5 7 0xbb8aabe92a2fa4ec23c5cd7718d11f2ceadb1246847c2242348f30d2342ca3)
(br 139
(pk 6 10 0x12aa290b64428a0859752f591534a114518950d7d70c2f4ac867c5d17d13c12acf8ae418c782559167c9b39c19a5e56d023d91634b695b1492da3220cd6cdc15ec9b53523)
(pk 7 10 0x859065084896202d8ba2984f44315c9b06bd375ec9192a24613d0b16ec8f57c57c2eaa4a464d9660da5145b40aa46962b88276c88c6962b697a14d3549e8b896229a4f45652326c0ba9e8c69625e8a284c4859069e92ab59321391750cd6cc39c275ed590339465282f89b0b11dc9b82c42c5796cc8f48cc3)))
(br 162
(pk 7 12 0x15217e11742c272cf986e19ba1862fc22e858b6286186858ce6683b5772161362f626cc30a5186858348a6942069294508ce66826c386b394a8b82f6ac91a6884a8c36e4d520c1aa3689508b9aa0d51da31af63c8769525f8598534c32844d8b8895354e76440a9634ed2ee0508dd20cc342d73)
(pk 7 11 0x2f49b3122ce33430cd135450c1a4d50bda8626e0508792949b48d4930d7505dc61823c7d0c49b2f4142408055284e9694bd0e90671dc216339421365e82b64da468b99a0a90af8624daee1420a348c9b30ced29431a294c300c49b5242cc1f49b2f4cd3554d0988d09b15ecc302a97a1466199a2ea2166689909b17557c2f6d893139ced25403126cbd098af64a8634bd2645ecc3099175254ed3553d)))
(br 115
(pk 7 9 0x3b5750bd0a70beaf2cf9927a8ac87a89e9da4a9aa13d0665774f4ed4c42ea152a698a61819258ae21921dd34a64a7ac39ea27829a6aa2e199354629da14d314910a704c4954f49d9aa18a35435462a8a0c21923553d4eced26cbf)
(br 97
(pk 7 11 0x6899a0bf99a0bdafe66b4ac38669da5285d48717b2465e9aa2d21e49e84d99a0cd1dc6892e7a8a685c5170f53457d14d1e43553d1492e211a6899a29a0d26283b81a4d1644d521c2925c4cd14d374136374a5066a9a6290219a6892e27809726d4518a6687a8bb93d06219a53523354bd1a9048c8d3d4a30c533428a0cd51441aeea18234f542c5934429a668ba88d066adaa698a19a7a85e8b693d0cc4f53b0ed11a0ee2f49b334d557c8f)
(pk 6 9 0x5eaf27a85b57935432414eb58a69a26a8898314875dc25c4989d90e276689aa7689e2f28f8514ed13b354bf))))
(br 186
(br 33
(br 97
(pk 7 13 0x12309b09b3bcc9021cc92a4d1039d7b284648549a2768ad0f50f553412e438ac90b2ee51a6a2f607d57c9183e9da0ed0d4710afa464f4f52841c4b380faaf923534b88afa7a123534f52846533cbd014677af62ee2f45344d4858a6aee518fa4f9a21025a45345157b3bce731422448caf95a0fa1a209aaba5247d0628aa0e91247d24c9f24413e10e4ba6a19e08711c9f244bd6a4d5)
(br 122
(pk 7 9 0x918588cb18b27c21c4d9661492546249b48ccf048d1327c1ded9848a467394e09b1aa09193e4d99273820c73aee1b3286738c89060358fad9a464d99e8b842c9f095028d0b17cbd3bc21651820c4dca31749116b10b28c9533cd1)
(pk 7 12 0x679da1ce62839cb5839db325da9354068c91891b0eaea6a13659d4d39cc51670bb8d4aba678e74f42465dc312b98c7a46b5891a2e67819e91aba10e8b9ce9a97a2e66cc2552303e8d224419e3eb9a2be18757d3513529d3d068d5f0cf4d56b09548d5d6a4d54c412329c24653b526a85fc2cd3d24c3542ba6293e525233b513)))
(br 42
(br 97
(br 36
(pk 7 10 0xc509ab425e89189f59c2f442c9f2920ef5245ea9a6685884d4d16242844789f5341a2478284cd27d9505e94e19a778335790893bc2245093ea6afe1a82f4648ed04091e3b432440827c475fcef534cd09a81f49126c6293e6a8ee31217a11e16277afaa181de66b660ef6cda306a9232f5d55356903b9aa3b42a4b38e699d0b13d4a12f43b4284565713d4246123284bd3d54303424d9425e84d8a15754d334cf)
(br 18
(pk 6 9 0x14a1aa5683297a0ce84d8479627a97a679420d13b47a85283e9a2354bd0d51ea0b11f426c4b9025e8be0f51d25e942d48136649ea18a7787684d8ac8b1284bd33d7d04f8cf53405e91e679ea5887696d4d567)
(br 27
(br 145
(pk 5 7 0xd519a2ee10219a53abe2f85e829a4d9026691e11e03b9d25e8cd284354768358872f4204cd26ccf)
(pk 7 10 0x6a8ad08f16b3d411e40a261020ef0b2afb4608f6cd771dccd0d515a2d61a244d5f03b9de27aafaee66ba60bd19a7782f4e733c23c9a86bcbd21c67ad6064b464d8d483463b93666ada0cd1aa2c86848f14d6cc9b44d5f0748a693d334ef135135534344330e913d29a669dec381425e99e738775d51991df74db30cd68d5f5dd910a689e9ce5ac4f5773bc4dc1365e9ce6783354d0d0b466cd3d1355643665fd4d0d54f51357d7b))
(pk 6 8 0x2b4d10c539c3541a26a95a39d91068aee1a277b0e0d12f40fa27a5e9360d22f53535433ca116d1621da5b53559c91))))
(br 115
(pk 7 10 0xd50549da6781527699ea18d19351cb5dc53419ed08d54d5230d517a13d354314bd6a45094e012a2ea466797a09b48cc509f355174c432426c3164d93e6cc3245f4cf0cf5ed4304d97a31433e2fa4da9a4f8c794d33d2345cf5)
(br 103
(pk 7 10 0x29a344b98b99da2ee2eeae8919770c4ae648d6b4d448d1704f8bd1f4d54c45c42ee27ad489e9775f6112f417b26c8307d0d52f4a6a468b89b8a1966689ea09b48c9e8da97b5340d526d5f11f1368586a84aa16b9856d4d48d5d06a82f4d55352345c286bb8918a1aee3549b3b4cd)
(pk 7 11 0x1350cd5ad7327c16266a2e1a22d6162a682c4f550ccd42c19f21d731a30e18335c35ac872cc1da9e85c4d51ed130aea7a2fe1229e9da49abe1350cd56c9f05f13e334a706aa9a195354a4a2676a460cd2e2166b589e866a3e539aa1ea4d4d142ccb))))
(br 51
(br 101
(pk 6 10 0x1ce246bb8c519d35489842c919aa6680cd48c9f3541627a99eb585e8224cd48c2249f29c1467a842ca333c27c899aa6882cc9199a0aeafe4f55f44ced)
(br 103
(pk 7 10 0x7113d15d4d45ad672f413e35448d174d445c2fc4f9daa294a14942c20cef050ce75dd1709f0248a4afa2e92a689ea09f3bc858af90b2cc33ea6a462e617342dd310b48d5d12345c0af943645771fced33419a14a778e76bc6bdd3052abe4f81e55f0bd39c2842f4a50cd124836442f45888584c4bd4d4e905ea6a2a4a148cc3)
(br 115
(pk 4 6 0x9f117255311ead48284c314d5a41365997327cc5)
(pk 7 13 0x2c4cd0950b5813e204592f458a9a515730bd162a199a85817a4d91e0815342945348157cef1a12fa171515d7033ee993ec385149b9deeba162169182389f14348d7728c2040bd27d0b0813154d04fab2041942a29027781424f98a768920a697a18abb93e1da1ea6687781f4470692049f3141ea2be14662a9a3e97a2c81a4c50628fa5ea6a6884485691e15a2f42f452b5211e0bd4d49f59c2501f4bd17c077574bd27c49354c3))))
(br 97
(pk 7 9 0x534314548629de73829427ca13b4cf056ace1774d403b8923eb524d93e6a8628b8b2214a0c52046910b0cf6cc5748bab20ed6643b43b54d5755f0ed0ef20c27acc87694d5755f5dc772443bc1364f82054d1ea77afe1ea2ba1dad294267810262a8a3b43665dd4906857b3155d5342b43249b35477124cd)
(pk 7 11 0x7398a44c09b48c4a99e0cf57c918254cf42cd53341ea6484f9aa0cd32427cd54f44d410b5f5493d43bc4f90b09f13726cb310b03193e4383d4254d52cc9b48ccd33d6b052a160beaf63e8ad0b3246629ce538588f50d50685353153104f9aa1431f42a54d324f539c29a50d7d16235470ca185b4d548ccd33d1709198a19a0ba26a3e9aa4f82fd7704d94a6a85dc7f0919aa4d99a678354cf39ced)))))
(br 195
(br 42
(br 115
(pk 6 8 0xed14d05989927c2764fbdab39ea2da14530ce931405d2f54309da7a5989a85144c85a52367c9b2c42cd3d27cd5)
(br 97
(br 119
(pk 4 6 0x1a20bd1d542c292caaee5289b8c93d4cd)
(br 79
(pk 7 10 0x29a3ba6a5289a9aa6e8534204128e25083d47156d4d41374ec9b244d54f4081574c51ea18a14a6ea9a0c55f41da628f557ca68da0a10ee4089209b3148f057da32ee53829a4f57b3d427a5355f0cfabe4f4f574c9b354cd)
(pk 7 10 0xd50d527a898cd11307a9aa6680e29d9ba29a1426299a4087a8cd344970d509b3340ee4d86aa7a898a683356d354344649ea0ee1aa9e8e94d49717c0ee628b5874a6a26a19abbb662d61d23357713529ad9a466a87a9a214d2047a87a9a227a27a9a844c44c9eb665e8be3329d8348bd334d557c8f)))
(pk 4 7 0x19a4f866a2e1a2058852aeea6ae61064f5433350b)))
(br 51
(br 115
(pk 5 7 0x4f49f17e0c8b264fa8a13217e76a7609933e4d93d3d43a4c5)
(br 97
(br 119
(pk 5 8 0x11718d09f51422e16285a8a4088b8e9067db345c5fd5f1d542d4d294cd)
(br 79
(br 102
(pk 7 9 0x1451d22baa689d8768b3a46ca89d98a26c08f5dc770768a511cc5136cfada0768a568c534136239aa3d5c31dc67c1bab68f515d68d3908119f102aea9a62abe28a14505f55d124dd3148103694217aa694a023595534f548d0b)
(pk 7 12 0x70d3b0776fdcf4d453452a166e88589ab92059d353d48d17ac889d90b09da46b38628bb8a68b39ea5dd3507aa6a9db9e0f574c91a16cf9ba518348369ea14d4d45149c8da5082f5353553d15d011da52bad482944770c0d594ad2ae291a6a0e188e85a8a29a14d294c51a1246af85755f28a17757468d714ed35354e9))
(pk 7 10 0x1aa8984d99a35617a14a42dc9226c588984d99a1d23542c44d99a1283489a9020763b87aa2636b864b86a8cd021a263686686290222668844c7706299a4084a10b2043b84d58b11c3441dc628f53353908989b68c3347487aa26e1a463692e2789d868a462d61ea26d2316b0d148c576fc50c628669aa11a146669a2bb8628d113527a1a226a19a9197ada8234cd5343441329a866a465e84a22608d26ccd1b4d557c8f)))
(pk 5 8 0x14d294cd008326c5d3d45cc8b9623aa13e18b18d17514a53350b)))
(br 115
(pk 6 10 0x289322ba9889e96d4d41fc4a82eebe88d0bbafa4a932d28a6867d7716d7153d1b4f50811861d212626cbf5fc4698a0c8b264f84f95f0bf13d1232649f26d3b0b309d96629a09b2656d48c9f3d4d5)
(br 97
(pk 7 13 0x3340ee6a866862a164092e1ba10b2949717c1366684e40ca3b98a6690247826c14a035386be8a542d453a4cd00816a4e1afa8583e87057d10b1b5454d44d4712844d45c41dcbda8a7484d4f501c85711c858ee5194a6e811e12223a6a748d493615d1775153502fa6a26ab39ba27627652848a7a2ee669363b89e82464d91a17b1ad671b4f53549f05aca500fca51dc1dcad040936478da01dc45205450c93d449334ef)
(pk 4 7 0x8b80e64f8a75cc2ee2c5450b10fd4342ccd)))))
(br 204
(br 51
(br 154
(pk 7 11 0x1ce7698a15f5744c8b69da6a86a94a0e73140b313276ab21dab685984aa4618a43aba6aa6203e99e1aa18d3541759d0919aa4c99eacad6050a461ba0cf3556d644b10cf1233755945cf50afa7204c912778ed33c0da07148ccf28414236962142074942368be14a07148ca133c810674791d22b25194a01f59d2944e48d5641d24e5591b4a127cdd03a47113d3d40fa3c8b89321711dce91b49f354c3)
(br 158
(pk 5 7 0x3743b4cd09b99a2642e9ea131076aeed1b2204aabab4a161da16d17f6eced68c1da6685dced32d5d57cd5)
(br 174
(pk 6 10 0x68d59226af9da15919a5085649f4e432c046abeac986040986af99a9c81ceceab2335373b4c510b19324612359c5c55927d6d0d4abe0ad564c319344c3b411a12a918da09548c8957ccd524d5)
(br 182
(pk 7 10 0x62462523089b1a33411a66a466a8678af98a2460b24c9aa9d8694c31f50c357ccd079081334374cf295390bea2e19e52845c6899e16762433c3bb3a61a460cf8ad0f4234918dad9873850d9f6247f5241660ba5899e15957c44c57c9f7fc2b457cd564419a47a4661a7614e087234d103bad1b3a46833456cd1235230dd294c34e4f5)
(pk 6 9 0x132162564c30cd16219f45c5d0c304cb520e718691826459099345d36751756543089b120c333439ccb2b549)))))
(br 154
(pk 7 11 0x19103eb3aac832c91b3a6456d35439c5b41c357c7d674d55743146a8e70d5244ed0234e7315310469320d52346341759d1232da0369365ddc96749933d590b6a4613219e6ab2219d3246e82e942aca2e7a86e86e8768dd28d910cf16d142324ed1ba2be6aa7a11a0ef3147119e0679421424fa726e837470c70d2326d9d35559048aba2ba6a9313a4c3)
(br 158
(pk 5 9 0x3357f0afaee39ced08d1c5324f516d18606698b33a5b5a33b45fc685770b332d5d57cd5)
(br 174
(pk 6 9 0xcf2649c9da1590e29a568448d6d4ec39c61830d5f335393b4c50898d28c356476ada22615969467c30c30d235649b3355f0acada19f5e426c62d595b55f4ecd5)
(pk 7 12 0x1a919d1641861865886eb8a56a921ba01dd5f6fd3933c4e5a5040b3a06199a40a7262807d19f5e49b01a99a4693ea49aa17d59c19e779861922cebe8dfaf61aa33e33e2be618dacea468b86a8368ef06d59ccf0b3859d231b4cf5ac34659d5b15f0a55dc644645771c35f5790af86a99e36ad6ce9869d82e8618b15f46aa9206e8cd1b55914a246294295f55e5393d56d)))))
(br 97
(br 175
(pk 7 10 0xa68b6b229a8c8833ca51356458d3d45745fd6d0f50811daa6b162da0ed3155d0ef1eabeb3e076aba9c83b56d35448ca49ead485242f2b6833ca162c6d534a533435418a98a9a34a5f4177675a957498a6a7485f4b69ba1927a8574913553d)
(br 190
(pk 7 10 0xdd694136668519ba0409bab699ea68204cd1de62833e1de62abad486eada9a84c8bcb3a0cf1731ce77b66c681cecf93d4d5b13d426c5dcef1ba19a1913748133c45c42c9f067dc313545c70c45daf42c9f3749707d09f3bc27cdd03748114a4199e2f272414ace8778e6cfaeeb983b4cf39d45)
(pk 7 10 0xa28205b316d28ab8a160cd3bc3b4334a527c44c13e3b99abf84d4ef0294cd3bd9f1cc0d4a6aaebae44d8b5dc5bc3a4cf14d14d26a17144da55b426abbababf867c5499e0524d526abbb5226a5c4a527d8d48c5143d53504e4cd5157909aace33473866a4628a19e54848c9f08f14570ccf4d5bf020452ae60a94c43356d48ccf6cd4d0d51a92da9a81d26ea6a15a7687488b869355a90a10e6942bc917295455c591)))
(pk 7 11 0x935146d0d50c7ace678649527a833e4f448a7644cd50cd06350b21c48c9f3540932ce9d9aa2f642c6486aa466699e0c51712be6aa7618a989ce3eaba09aa46bb844c9aa464f828cbf2ee09b4d53106ab2217eb3a762466699e28617d57c91a7604da6a648b398a989ce768a28c889a89198a9884f8c90b30e6b39ea738a18738514932fd9133d17)))))))
(br 81
(br 103
(br 177
(br 24
(br 162
(pk 6 7 0x14d0dd42c117704b120c1529d8e39c11752a5772fc39663d0b0e0962418e099f17b30cbf5f42e2cf85f59f50d73)
(pk 7 11 0x2ee19a5cd4914909bb925c4bd18909b97a625c963417b3128ba86be9ea12a10b724f50bd1373d4c31530baaee5f9da9e8408cd062ae617f15240a46618858bf9892167a8be8126bfa4610ab9b8262864459d0b3d419ae098a34a2e2ce18a2922ceba9ea8b85dd730bab4269433419ae0b6e32ef7b2a91986ad8528c4a462ce548619750cd7f4c53b54d))
(br 33
(pk 7 15 0x2ce2ce5e85cc1bd232f417aba8d26198a1862f53d1230a698a9885f4d2891aea629867684e4c30c3173174a90ed10b153344c337430c565733154511706198a23e14d48d17040a46619360b39022fa68a468585d54918a2e60de48db1091a9218917d322ba8ba0be31523535172f42f4624caada0c550d7d344690b309890622e8597a4ab922860c531a91ada1625f450cbd5d571058a16186be85890614356573514f5)
(br 51
(pk 7 13 0x145045d452042f245cf52f59f42c262c7828a5891aa1845c810cd0cfaf245cf52f50b09518a0c34e44eccb3d40a1b1ebab122720813d4cb42d7d051553167262c79432342622e8244cb724a90c30c33d50b6446f70c1da6185153b29462852863d39314632fc2867a8a28a199a33ebe834662a9a0cfafaa1a8a2baeeb9845c22e66ab6528186529527688f84e5a959c635711752722ce186cf9955350b3d523)
(pk 6 9 0x17745c2ea54986be82ce9883785f5b148cc32a54d0284cb514dd14d3622ea588be8a4881515791532fa2f6a682da91b1e5883698a8b9ea18a07b5ec9b139286b982fc54ada48d5309d8534c548ca930ced))))
(br 186
(br 33
(br 122
(pk 7 10 0x1535141de588c56542f42057b050b46336bd90619b50c262cdafe9185ed31286bba2e0bb9967785898a10210291848d4d1bc2040de3e837902ed8d227ace9712f4c314918a0c55f47d0be98a2054d066cbebb2a494d2f4d1)
(pk 7 10 0x22ecd85f8c53b46845dc26d174d413e91817a59d177254d0a6b36a298a988142a295212313414d1346f2040a148c6f1f41225f8bbb4a1a8cd8a38d24d4b88ca5e83b5451734d42babf85f9735157d024d4d66c5b5232e6135336bd97eb382ba34a9a3b41daa69312f4a1314c3))
(br 51
(pk 7 10 0x19ac8a1617a0d142c870f521619154c29a7aa164385090b0be98a0bd6455332cc31bdc307694a1de18a7699a18b04f97ae19de0c8a9ae7aee05e9dec8aa66197e09f0a19eaeb98629a28a66856c98a6ac4a8e0f5344345c70f51cf36e3587ab8e33a514bf30c1356dd1f0535b974dcf62d535cc3b47a84d48597a0f51fcb167c3345e83d414248a6a5e8e21223b4a930d23)
(pk 6 10 0x14a618348b38fa0b3b364d5c94c54d14d19b5cc45d7d514054c6b17d6d18a1532fc9b2a45142fca5123314c33b4534314c30810bc962a48628fa1c95254d45cf5)))
(br 204
(br 51
(pk 7 10 0x42d5d3340b65f84989d9669194a1964e4334334ed574c50c50629da9d89185086593e6e85f833aac942b998a61a6a0ef2c419a5884e591046986be830d911b44e49e861b22d28dee1850d6d05c53578d9f15913562d53149143272b68ca8634b145d355dd7310b27633e132b69172c43345284d4dd2642866e95b1c45f44ed710668d142d95234c348cf5)
(pk 7 9 0xb697d1b4c31311372469daba1422942949f374254122ae98a19154c529522ba9886281f4628a52a47130ced016636932b684c89e8cd9395b42657d56c5dc20436932ce98618a1235658d1a51353157d0c79622e631e5f52302c435265356756d45cf5))
(pk 7 10 0x6184dc91a764c55d09c8da2ba0c359ca94c54d0872e62ce3784e59f45c1bc9c8a930d450cfa8a14a17e1422946f5140bea28a527cc337426c5489f05f9862a65157309d96d31411a618c5152a2b36b384d8529860d2ada9d82f89b01a94a61a8a54b227684084d8c507793e26cb145c20426ab9ace035a6a0d6284813759130cf5))))
(br 101
(br 118
(br 154
(pk 7 10 0x628f209b5b424626cb3ada5e93a988315994ec1923c848d9d12359d75049ab20338eaba98a13d51c645ab4c43865d52359c9f043ace1420d24e97a0c91e40b3adae2b3648d751bd6f0284bd5d42044ed670bd4c49d2fcc3)
(pk 7 11 0x12305e94261858d3b16313e2de1421423a8bd2fc9b30d7b04c448c669a226c334a49992049d12309b54c54c082348fe66aea4282ce6183f93e5682b5491a2ba85f868aa6b1a8ab683c83ca8a06727d5d11f03f89f01d57f27cc3535752f4c5))
(br 104
(pk 7 11 0x10a17e9a827c9d09f4d463cb189ab860b32759b09f48d0b3d410b58cf53242ea9a8ba82e6239024e9ea08d514123204548a295b234650ef14d2344e8fa7aaf20dd5142164385b485afe378216a6aea04e48d13b11d6d48c9d27cf503869193e2da56cbf2753559cc3)
(pk 6 10 0x21628a68c5357351c09f3d48117318aa393a6185e8628bf0508f56641429a8568a29423c82fae0a8ab1afe2765f90228a2642b46289a8f2cc89a846891a6a0bf2469aab6b38c52749f30cdd)))
(br 97
(br 110
(br 79
(br 78
(pk 7 10 0xcfafa59d9542cd15345dc15361d671c41c43285b4716659f0b3a9a32a28ec09671c57f4d42b218712c29294c509c8d617d59c17d994d413c3163596766462c5f47d04f5d361d6711d0b02b95b11c59c8d07114926a3e848c4759d0b5fcf5)
(pk 7 11 0x334f514d0b8ace7aa6a0bf73c10c470c503d5236242da91b7ee78d69d86289309311d770b6a4608d1027a8c50810e2498408930bd3160111c19a7a859cf548d7f42c73c29462a1618d2946282952326e18a2950b67c9306b26a0aebb8c596742cf56640cf8e91943560fa604cfb0e238d69a8ee0a2902292469ea56849823a6a3b41eab693566459c4d493059d4d11c59d0b1dd8729479))
(pk 7 10 0x14a0d62b259c710931ea2c91a28a13a9a84d8ad14a3b8ac829ac3a6aa29422b22162e2654a164426a8585094e919ea408918136539ea29a62ac65e8858234872745e87489190e14a3d41233d48119d9908d09a859d6d48cf52049d1bd6f0bd82949d4d4810e785ddcf1022393a314930c52ee0d6315632f4bf))
(br 104
(br 78
(br 122
(pk 7 11 0x4f84f8d619b50c1c5671bc810ba91e09f1c4379022c8b685f49f11c99036b5213513ee184f94a9187780d62f97d4d49f0468a523c15c1393e9188e07b14a1484788d16426a1a859d6d4e4811bd9d06b0628472945709ab9e16d32a46a1621632a238ae4f815c2fa2ceb6a468593ebf840814aba8de2f8bb86b334ef61c0816446f0630811bc2722464d59f5b4524645355f48d27d5b)
(pk 7 11 0x4094a0b99debb82fc67c67d9d27dcf59c5dc2345f86f59cbd3140ba88e38846926529da13b0cfadab3827215b0c923d9f48d6d59c17d295394ecc524c3b4724bab3a3221c30decea46b3867d2315d17c295875b41c41849f09c96727d7f15d2da2fe2dac399112656dcf2fd3b2f535))
(br 51
(br 122
(pk 7 10 0x53829d173bc21c4f8ef15b09f1353bd730adafe322b792e8b829c8f0e7ab6b9aee1372345e49f1ab33e47a461d87784d4ef09f5cd1708d02dad591ac6823a6a4f8a1ade918d609207d5d57d0adaea9b8b397d08f58d230668caa4612363459d3567c9f135037a9a4f8a193575cef61d0b)
(pk 7 9 0x13e52a46052a4635afe7682942946d1632357d153216b398a1431173bc3bc7b51426a918bf03e952286528f67687785f8f602ba9a66823aea30e2ea9aa164f98a3481aca51590b3aea4f98a17523c5dc17ebbafa629da1890ef42d8d01a87d6a5594d4bd))
(pk 7 9 0xb3a6a7683e8534bf07d27c693142ce62833638b525b5352f40de5bc408fa06f102a697a7a8c394d14508d3d4590bda8a27251459d4d3142464b9ea14515276859c973d41897b42eaa6b72b398a18afe08929429a488295450c4c52fd63)))
(pk 7 13 0x7909f09f1dd4d31422e30ebb96d18a5f81231649f42c14a2163493e6284d8b7a860d2629da18d26e858f186757529c2fa7a85f54d56c33e33ee9a8a3a6a6863463447515d742d8745c316a69a314d5cd473bc670bd05e936ba8328564690bd2942922f4a561c2044f42056d2f5755344dc08e5685dc4727c813d4ef274cd)))
(pk 1 1 0xcd))))
(br 101
(br 186
(br 118
(br 137
(pk 6 9 0x5693d14d27a1a35355321451c6455307d0bf866b2a40aa64285e98914d54c5349e8a6aa642abe3f829cc9050a7a2f6197284bcabea687390a5e9362a62be2be54d5d5342a6428d595327c54c28a5b57f6ac6f51cc5)
(pk 7 11 0x15f13e5086282fea2a6a4f8f2166062942d9a8e3466aca3ade09b13528e2f97a0a14d451c6f2cd5f17f28e4f90e142145285350564752f49b2fcc3033e1db47d4748d9b0d9902a9ada07530c54c1f4c32f49b0c309114d30c9f314cd))
(pk 7 10 0x19a2f41023c87aa26738918cf9ce1976841bc17d5fcbd26cc544c09197a4d84d94e6a99aae82cc53489952166226548fa6286cc430c551c4397a04093626a4397a0d5a6a6289eaf85746909a9423784387d08726a508a38de14226215f564a126cbf2f431456c66d454d49f354c309d17a07d13a32e2ceb697a9a85982cd4757cf521c0a951c2fea6abe7aa26334d1))
(br 177
(pk 6 11 0xe72461865149e85155344d9713d56c44c3342a6899daa68284344ed0ed3354d03797a3b53d35414e738898be8d997d4f4c313168c691790c34ed713d55f0355233343b485a8a8f82a6768669861865e9362a4bf)
(br 204
(br 60
(pk 6 9 0x2762623553d06e8d54f43744fab29a8b889a86e9eabeb620d57d4c78adb42292beaf205c53b0409426eab29a84ed9b2e26aaba1314f429cc505755f30c30d6d0354a130d3527ced)
(pk 7 10 0x3142ccd108998a3746686691a61830ccd04f9865f89aae26a8262386acabe1535fd3d09e92226c27c8d5b4d515904c48154d130a999ab68ac8b68bfa76898cd5f4c505b4d54f454c1426a966aca6a7681ea4c82a4409ea2f86e93e618374c3027cd530cbf0a389f30ccd56c26a1a208144ca73d4e71fc15957c11acf89b5b4d506189b565353b49d))
(br 213
(pk 7 10 0x3742ccd54f459cbf0b318a1da1da30c69354cd1350a393930ccd0b30be2be346bf93e9e9ea0870bd30cd50a98d52fc23eae99a76a620e73442a6b69da186628b6827ce709930d7d3d5130399132a46a84482cd9b1cea28314e74c42fa37a26ae85485342cd7d0e1b36b38de6280dea29421452845144927cdd16d1355142ceae85fd6714727d452ccd530c28aa68bf0a9a262fc2345153530c9f3b479)
(pk 7 10 0xd139d1305993e668689aa0b30d148cd5029c688fe899ce04097a2b69d8898cd0bea384a619ea13e0bc9869d84face14e1666184689b3b559091a3e276ad85989b3b4cd3555d10b1ce15f54c5995b5742f44084f8a385f8d25e9aa61a7a1a217e2b65bcaf85486a95917b59c9f1e43369895b2fc2530d35)))))
(br 97
(br 177
(br 175
(pk 7 11 0x1aac886a99a5d43540e91a22b23a5a5374a51592da5ece098abe82fe5d481052b0e2a67697a4d81a4a50bd26c344c529c61c2946457d0a50d51a5c145d0b3354d0cd1da16d1876354906f06961cbd3553d17d1ba1a43746cc2f46ab623486cd970dd1dc1020e2be9ba85b0e9e8535751920bd42c61cc68926e96213609b67db31230478a68a6d997178ca705c49b3550b334f5)
(pk 7 10 0x6283a49b42c276ad86aa16eb8ae13617a14d2f4b1314e7024c873b45f4589ea17d2ce9c98a2ce2cea68d114d355230a286454527ad4b2ea989e8b6868a8a9c873b129dafe0c8ada27aba8b6a8aeb81875b55b0d124c1aaad936eba7606a93634834ad5854b66c88374e91523157f56c3346e8374933154545cbf))
(br 213
(br 60
(br 106
(pk 6 9 0x59c6294a26a0d2a286294a3b8b68bc9da2340fa74859cb8a7616737459c3a57b1f5452853527c5349a89e8b3aba9d8cd89eabe322b882be2fd8d26415f42c671364e8d2b68a383097f1bc51c59d3527c24cbf514b3)
(pk 7 11 0x342aea620b305f57c2cc8f3d42a4599470499669c8285750b314289a4619f4e55f0988f5162408b323cc539c31457c9b07518a14a9882c843936a29d2668a280fc13294162b6abe0f557c514bf1b43140cae18a50deb7824cc52fc14528499050932bd8da0a2a9a62828abe9ea19a0bf64545534b11248102faa2a160e2126a28f54d4a100eabea160d2afa7a844a8a9a9420e94d42163e871274a5094142448225454d44927cdd))
(br 78
(pk 7 11 0x18a1755b5352f419a9193503156d44d473d444c4f9ba1353740debd8cd17e0bf51c3785faf648cbd3546909897e0a157c87068aea13157cbf2262183745497e33429a5d56d44d473b445c27d9f0bd13e22eb78a397eb685a4bcb3e5fd3b09d8cfa9a6288b8e726c18abfa8e1a117d29ad9afe5bc4344d5b0c50b398a2267a9a204fafa9a8265355b47a9ba0a3ada26cbf3546d)
(br 51
(br 186
(pk 7 10 0x10b17f0e1afea38c3aa628eaf9a20a2952768599aa13642ccd06bd472fc162a386a8cd4c55f1cc1da3161bcc551c75d0b039a62af93ee98044a8a3a9527689a8bf2f42f42f49b0a10bd3a4244514a121d3535417a56c9b16f16d57d0b335910d4a6a05b55f5350b33523)
(br 195
(pk 6 8 0x59d53153059d3554ce924c2dae58bf0749260e9b966ea164fb3e12367c6cc4307493e49afe26227aea86a86e9623a49317d1aa2da3d4b11d206a922278a696d45ccd42d5f)
(pk 7 11 0x6689d93d16d4d55b06689eabeae834466a723556d3b42342fc6698a19a52844ce989da7276866866931284d55740915b4ed4f43743226aa7a3a53509aa2e57c27d0b0cd2864d57109aade0cd3149f56cf50943d4314668cf90b1daafa721aa3d43d46aa6ac886a8f526a9186286ea6a3127a86a8f50e94d57109d98b262a38898b324ced0ac6d)))
(br 42
(pk 7 13 0x6a8cd06e8cd27d9f089a461d2738930cd27d7f13d13d0b15b4930e916219f5345f53d1435b49d9ba85abe11e1da2f43b51334421c4d5670d108727d4535417d3d41cc57d7b314e70f509f3b43d427ced44cd10a10bd0ed5142f42f4a16448706f3a4d5094051ca9514ed17a688a285b4bd644d501bcf52f4b10d53a414d1bc53408637afa3e98a0de3d4bd0d10738de629da8981d54d0891362c56d08f3d4cd12575)
(pk 6 8 0x1f43d46cc22629a466283153157ce70bd17b13e62844c0debd89a6285f8bda267695268826d3117126aa282f49105ea6217e18a4d4ed514a175426a508599453a45bc2f55f05089a2f59121c28a628348bd26cbf6a4d5)))))
(br 186
(br 189
(pk 7 11 0x28a28aeba161aa0a16559b14556ca397e1aa17a3144fb521ce1ced489f15c35273826ccd2fca7145145073a2637b66ad86a83b44e8de0d54c4b6a6ad483d99aa3afe27a6cc1aa1366689eb52e189894d27ad9ba2262cd83554d74c5650b1791790d4bca2ba3c98abf81a96c5351a53151d5f)
(br 57
(br 175
(pk 6 8 0x8f1663d46285b4ed09d3d41dae9851ced5b4bf34415d4d5592621424f42fc9d07708f5b4ed7545b43b45fcb356404d284b321c5b44c5d32fda93542c45387698a42ccd)
(pk 7 12 0x14554c1352cd8b07698a0ed515355cd470cd42c21615242c5905647110e508d10a29aa74a6a4fb3e0b6ab69a8a28e9b9ea981da9ab22199162628a28ed4d5731d313d62c645b367d472fc17d65ce716d3b417e6881bcb304927c02bb46d093e1662b2508508922a85988ed48a995b59cd54d40874d5b31aa15b066876cba4600ec67335cf0de1da5f53551c9f3157f))
(br 225
(br 33
(pk 7 10 0x29a1122b626acb98a57ce714705ea6a0896cc4d54765d7f07a9120f52a45f5bc32451ca99da31513145027c910f69a97a5f9a226a13e3c828a9ab2227c871310644ed4d5452fc28e9a81669a94209897a438beb7821d312b2af828e50a6a28e4f85655f74c5b44c44c4a14d5912fdd502f49b0bd57c5f10b0af966449231bc51c57dd30ed026a8e9ab225f87680faa294216d684bd4d49f6a4d5)
(pk 7 10 0x57c4d8355350e957d470274f53446a8de06aa6aa397e2a627a44d5f15306aa62af8de098a7aaf97ee98cd8225474d426a68854d353542a62486a8509da448deb7832a3669ea6aa397ec885a49b2de54c3545fd472a61aab78be09d0a6a38d51bd2319f050828559245a313d4d55f15f16d31428419ccd05367dcf0f50e914c6f0ed0d2352285454d5470bd42c9f))
(pk 7 10 0xfa13ea684487688957ce70c91da3140ed2a4890f5322b786bd4727c870a997a26a1121c5533b4bf344574153515914d419710e3ea6a4f84c4bf2f428e9a828aa9a6a4f86893d0a2a6a5b5535bc4f44c44d0872f45b4ed57dd5065c4d28405fa8a9a9424482244e97e68824d3d0874d49197a1125b408711c491f41d41247d3149f6a4d5))))
(br 195
(br 189
(pk 5 7 0x10b15b2fc16d4f59b0e729c312caab6bf8a689e86a99a9887a93d44c2fa9e91317d13d44d3b42d5f)
(br 57
(pk 7 11 0x49885a7628a0769d8a284f4a2a76cbaa6b383123866253b56c3a4314cd0dd19a9db2e11a4f4124cd1d28593ecf86a9670dd2c4314599d21ba3a46255b0e92a619a3469db3ecb93ebf8b68b683b9ea6e89d96d3543140eecf881374b103448f29c0815f4491aa8599aaf84c4354a157c16d4d5cf189026ac4b9e4fb869dab61aa09f354c50489aa294314294629ba2be27cd52747124cbf)
(br 225
(pk 7 11 0x2fa9cb9628aa9a260e91c44ed9f0f544c5341ba7aa263783a5c90f544c26ae4a7227abe109a76b384f53b2becf93e0e74f45f87a87aa72af94e1d20e233474b3e1ea1235349e9aaafa1616754c8589e95b0d9a26cb89e9450e965c9f5fc26a8b97e0b69ba013d7d284dd3d41224f9aa9e813d204dd3d51357c43)
(pk 6 8 0x28a748e983a5352b68b97e1674d45488b97e07a9a2548ad9734d5910ad97e1aa51454cc53a49f5fc3745359112616d3759719108108144cdd3d429a4d4e93144d4748575312762f53d3555f))))
(br 204
(br 189
(pk 6 9 0x1490aca723545c57916f3d56d0ce91a0815f5b10b69da6aa7a0d49baac8acbd22622e29db621e766caf89886a98d564a1033676a7aa3a76d1a6a2be2beb784d4810d884f57c4f9ea6e8b68b79eaad82fd353b49d)
(br 57
(br 60
(pk 6 10 0x548b35fc1da4e8354b357432e9ab661ba3d46aa7a11e354cd57c4d424d5f2fc1ea0e215cc507498aa39ce15f2a62b68593e6e8b684ec8d2cc142142a3abe1661da50a6a4f9aa1287686299a03b5352849f35491)
(pk 7 12 0x10215f42cf537413ecf833ea3a765fab6135135354bf19a7686685b4d513d3355b09c98a354354cd3b42a6bf84fabe0628a64f8ae05b4d54d57113d0a119a09f284bf354ed51c0a127d9f42c2e6bf848dcb16d51d9f56c366d48598a993e2b82da9aae20d11c41dc5744c535284d53b54705093e2e662d5f42df310b16214268c3553d0d1166bf8de19a216334770dd10b3a4314cd2849f013e6a9da56ca12fdc309467))
(br 33
(pk 7 11 0x1aa2da1aa3b55927aaf84e4bf8de1aa48835579074af215227250afe3782b29a9aa4f8bf095a5027ca13740adafe9c8de2fcc503b559284d55743143b4d50a11390d52cd5f07d03e9ba5093e2fc250a10a13541424f98a059d393b4c50769426a922ae8ce09f374354ed0655135fd5b0ad9972be378bf0dc9d)
(pk 6 10 0x3a41baaf84f9da38854d7135451c19aa98a728ebf89a8f557c1aaae93509aa4610226a5093e0f557d0b0d51914d5470957115f2a60cd54d7f14e0a11ce3882cca1355473b467057ca137428e9a8e73b49d))))
(br 54
(pk 6 9 0x3d43d451d353741662fcd51a444ced026a768e218a15b1a449a6a6a97e3984f4f515909b2fcd50dd05655d354691dae28768ac89f09e96d2b2ae9026e8b3812d7f2fcd54d57b)
(br 18
(pk 7 10 0x44cd10dd0bf0bf2ccd51a4226b786691351ced1972be14d3145f9a21a26e813eaeab20892ccada7a6a8388534c517e6884f9ba16613eae8378bd4f45b4bf355db10c59c0d24f8ae0dd1a50b01bcd51a4334ed51c2fe59c27ccd13b2fda109d97ec4ab6398534669a21ba0afa7a1354f59d5742fcbd35469032aacaba6a8508bf4d4ed17f16d28ed098956d7b)
(pk 7 10 0x7b0bf1666a88983c8e21a26a9da1ba17c5308f062a2659c2a42a4598dee18f22b609ab226aabe5f8860d51bc4784799a0d50d20d11c49357cbf1cc1420ed4d4711aa3c866d170cd19b4f5475bc4ec1a951d7f040869534cd06a87a90234a7a27842d4d1ea89abe0d50d51a41594d53d5bd5f2fd7b))))))))
(br 115
(br 89
(br 175
(pk 7 10 0x2267689e89e93513cf504d9da1364d4f55f44d47a8b19353b53b011a35ab27a8634429ea899a21da2ea7a8a3a261622f2ac8a6a26be8ae8ed0ed44d3b3143b409eb32769172145d5351369886ac872c611730e9a8ba8ba1989a8baaf245ca115927a3453b3d4d5)
(pk 7 11 0x8989a8314bdb163360333554570c9b0ba9da34415d5f53914d48cc544c6b1b30d10ed36662a26a38b189d8bcac64389d82767a9a22fa4ecc544c5b1b32c61b358cd50c544c9b65c14e0534c529c4b58cf50b19ea2166a885bae4d91e12a3d421c899a21ea6a87a87a9aa10e68a6a1471eac58aca7616973c4ec0e637b2ee6a26628344c5085aea2b29d8c397527ac59ea08b9ea858d114d07ab32085b9637aeabe98a89b5e0345ab76c8763c9f))
(pk 6 9 0x67c1874d4f532418a899260d64c4588ba829ab1ab213115448c7d5d4f513112a1b35ecf544cc913117d56444c7f3149b))
(pk 0 0 0x0)))))))
(br 162
(br 111
(br 177
(br 98
(br 195
(br 116
(pk 6 8 0xb8b1e29410285809b0fc8b42cb11712f20ebafabca1656cc34ec10b5f47f96232a2e2d695d09b0b325d7d204e7)
(br 88
(pk 7 10 0x1711ce27231e26ce71b12728f83553b5e50b0d99ce11322c4e4a317d17d33e4d9ce8585c5171b12ce85a3ee989c8be98f04b0eecf93617d47cb316d05f4e76e54d11f4e43108bba62764e433e9daf214617d67ce709b47dd342e050944e46c4f5051a2e8fade0c339c45c518d88a33fc5346cce727661ace13622e54cf5063c9b42ce744c43)
(pk 6 9 0x6a88594a11e11f294a359c1aa858b69ea2162cc56c2dac7a164d9ce8984ecff13b30c1cc4d8142379366a834eada766197e1aa31e7a842c65ca76e4598ad834ec79162050b26ce744dad)))
(br 190
(br 115
(br 93
(pk 5 7 0x1024d8bf09b15215205d1b49b1a41362b46d04d8c6408a96e487)
(pk 7 11 0x6885390210274832cad21c2fe6183686c4811368f96658859cc30cf9361366197e05d534ba9625488582045926c162cf98610b2b6175bd0b8b66162b6b4e368b386cde311f0e956d3b5fc44cb384dab6c7886040942438409621420e25687a05d2843b4810c430c534b10c321ca910b0bf8d8b665891f78c3a53b0b89660ad33e5893618b2051363c4901e32c5396159f2260a10352c4cf30c6d7248b))
(pk 7 11 0xc321c21d6708fa2e0369625999e05b45d26d8f42c32c9d98645861913167534216c797110b21d750d115d1a46188f93b21c430cb10b47c47c35a9899e0c29368fa16c78c7a76459462e218643843ace0b333c4ecc309ca7616233d1f42c8b6bc1674ec3a42a4a347d0b0d891a276a09da2ea2765984e53b0a31368fa165885183e88d1627a93b30c9709ca1603689763c28cba94a85a3e2721525284e5413b45fcc34ecbf))
(br 160
(pk 7 10 0x19710b16733d8f0519864b819ec79166a462c28c67b1eb382eaa6962d781862da58b4e8b85b4b13fc973d40d3aceb6b1e35a382bc867adabfa76089af232ebab420ff2c49d8b68b6af25d5b959c1025684096216d6a444d9371c0bb2fced0cf5b53b5fc1970ba40aea0b3b2eba9da1a20b35d5675341aac98c98534b122665889a72458898bb1b92cc2cc5da7216221ccb59d6d63ce7)
(pk 7 10 0x2a62d6bf844cd563c68423ea998f6c56713b0c32842c4a90bf9973d4c7a9a0cb30cc791f2b5af11f0ba93926d8f09d8862eab69fe13b42cd50871ea2fe9d9864b88f8ba8dd63c42c42c5fc5d4ecd517f30cbf1b319732a218d09954ec1022e82cc8132c5fc2045d0429026588630a4ec64d8f0bfa7632e3458f6cc8b6b419759d5317563d6d167534e7))))
(br 106
(br 133
(pk 6 11 0x1492942265db1e2925ac0ee26cb11672fd8f1b41855acbf0ad2b215a0d396d26cb10c42da4d84889882ed311649b6b45d63ce715909717ec7a765248b)
(br 161
(pk 6 8 0xb58b3a2e1912b4e708b8d652461d3b30c18633daf0e72760e763c33d3b5c53d19714a13d6a418f45c6f644550e70cf2d63787391725c9b2c4b3)
(br 77
(pk 7 10 0xbb08fb1e5887a91f1b461c2dec3b4e64418769d8f0379eab589211339d93067a7a23e5fa76598cb99f31e2d678c162a098b63cf5056d874f53b18f18f44c63d712ba1495e463d5b2dec3b4e11763c2a6dc82eb1e738c7a76c891622617e2c43118f2765741ce508358b125dc9073b1e4ec2ed87154b3067afe14ec386e5172762e2c788b8e72761ce19e59b1eb4b92033c5d20cf50bf4ec2c403363da705f5fc5d39cbb22d7b)
(pk 6 7 0x739761910ba5d89d8c89ea59a7a30e2d61533b4c79ce59a2627627661829cf513b30c5ac33cc32cd3d0e744d7b))))
(br 110
(br 133
(pk 6 9 0x74ae2054a3e5248329426c21434e7486223e5494a5f853426ca904d9525f962658518d894d2c410252906678362b39465241a95f5b10a50ae902beb4e1b15f4610b8858b62378685910d097d705a7205874ecc3)
(pk 7 10 0x1b90cf2a4ff0cf3d43fc5d8cf4ed675b447c658cf54c142458519520a511f2fcbb45c18c26ca909d9522a640946679621490cf4ec8b16712ef18be8518b10ad3c67a856da70cf5fd3b59d6d17d0a48c3a7645869d3b22ef1af64d816b5c48b78c5ad4917d2e261d3b50cc3))
(br 118
(pk 7 11 0x40861c8b30c23e9d8899ce06b22cc323421c54c44ce720416f18d3d30c10e738be84ec6194627647c8b061ade0e744c5191659c026591ab689d85d9cea184f49b11f35e39cb3047d9154c23e4d9ce0f614e10242936bd97e17e0bdafad39b359c03e94256a7aa4821cad8adb0e1ce56d7f2b53b30ca9)
(br 88
(pk 7 12 0x7b45482fabcada2f24d8cb89d9fe2fa4095273818b2054d23408128d7d50c0aa214b309126c29a5f42a8811248d39ccf0e08b208b2ecad1875340c58ad8bb1cc49804ad16b2faa6ada03ea9a34840b0e16b2faa6822c812b56d26c32ea6832edca9a4084f57d2ea7f9520569fecb8cf8234972d6b7afa2fa27ab584ed7d6b58750cc3)
(pk 6 8 0x3e966e6aa6cb9ce2860a90432056d046b5a276c8b0e5198617605db5a176f191a89835e4696611a0812348328ccf04b8ff65c5342a62b8a7234b339cd1))))))
(br 186
(br 33
(br 195
(pk 7 10 0x9f0378a996b224ef0a9146044ad677962569867a81852842847d4d4c307398650cad3b40eaa98a196626a618c989714917e216899165685d8ef15308b5ac2923ea6a4d9620b5a924482fc971c426a5984d8c325ca10b31de14926a4b9365884a6a82fa4da2e32e3b42a4ad30c8f82fa28cff2c427cd507d0b10fc3665697d1dcc33d41352c49b0d99fe44c32ed9986b3822cd3986ad8898c3074db322c2c40fe40a264d8c32b55339cc5)
(br 183
(pk 7 9 0xc50559fe30cad0c33b43547682b56d3d5530ad1da56c1869a85fa3e15a70cf554d910ed0c31da568166196e19fe58828c8716b6bccf0cb96b32cc33157d0618a31cd5c41166195a6285686582a5952b4c542c30c6a861861952362629da9a86e48f8568628ad6b4f559c44c6188704d92e0873d48b355535b59b)
(pk 7 10 0x73afa0a95b47382a96d33cb102ad675b45b4e72b4f50a99362ce2ceb595a768a18a1839c7d2ecad0a4aa62d6292a9b1e14315454c5256b5b4f52c4d514102051356d7d0cb8b6aa64f858a1615b25cff15b02ecb33fc2cc2a44099689ace05fc9f18f6b4811a76cc9b54ce72b4c5)))
(br 42
(br 118
(pk 6 9 0x18a1135ecc30c521454cad93647c2b418f44c8531444c2156723e54ae217618654a6a059b36b68a98be966548ca84598611610e65845986cd85ec21d4330d7d2b549)
(pk 7 12 0x2861ce166cd9961cd5f4054b3661afaa48fa5887382cce72c408b5f5491126195a7a85e454d4117409b0c7a264f8c31d4a90e7344ad1cd28261c44c6195aa688f854baa35259d715f4c516b058a6a3a2162d4a92cd866cc89620b166d49174113285710b323e688b582d64d966588598910c306b1864d9163a2b6b36a495a1530c544ce717b1de2ce284c53d433c2cc50ca996273a6aa68c78b7ae21ce18642ca9ae205993630d6b525874f4d5))
(br 51
(br 195
(pk 7 10 0x112548204b12b4c33d45245aca986b2a415b39ca944c30c73861a6a5f9da0ad42c16285bba2a630c5287387d2c5350e7085acec78a4ad6b68858b38a4ad66456d0c314d2942cc2849b2c5350942162168997e2a65acc3244d5073ad21863d56b10b0ff1352ecc307aba644d6b56c44c44cbb089a2e598b58ed0d987f8e6589ea61ace1862ce39861b621d344ced044c9b42c18658a8610b5e439dd36ccad54cc5)
(br 201
(pk 7 10 0x3fc65d9d3148582266598a768c796b3aeb6810e569ce1968586b5c908f95a43adaa98628d507a9aa9e858856c28e65aa67398a16226c2d6cbba66a95ab481ce588cb95a7a8a19da1171fe2b68592e28e56ce73157d039dcd6dc47d710b31de4d5470cf0876845b58b13d1da1a22fe5e4cb2b5b354d91)
(pk 7 11 0x26ac8b665ac316459e70cb0810d9bce459ce62856ce74d5471cb0de8cb3149ab6626a18a7a8d9867ad665b86b383fc17661b86d98858e707a986d9ab635eb5a261171eabe85f4f56cc70d8f10b1862925a5bd5ad431352fe0c32dac8aa61433fc5f56b0a1916135645db54daf0c30d0adaa98286e8ace0c34d46a4c7adaa9b2218621663d9710b50d7d70d6f)))
(br 118
(pk 7 9 0x9a89139c22450c9a81ac61936cd942a48c7830d875246cd5b028d4930d4306e442b5a408cda92b695a14915326cb30ad9ce10e1ce3a9365f89a8a995a33616f28d5352417e9a81bcad292bd9ce6184287f8bf051942294c35248f85e5489a8691520c32a63bb4e63c0c30f5ad18531ea086e4c30b798643b36658a98152a397e10e489860fe2faad8c0aa6899ce15328c50cad8d399b54c9b47cc5)
(br 106
(pk 7 11 0x18a1661422b42f6cdab23b8d88628a115ac2862ae2c79ea2f6186a98b596f2f6b68ad09a8ee22ec7b0ea4826cb104da6a4f4a1026d0b1135ec710c2569ce30a1531dc54d8f0588fa0ee56b36a483b8a49530a48ba05944cc50358f3d410b2b55310b18a899ce4880b595ab4a266286445ad7b0ad42d132fc3142a673a2613133c9b2cc5b)
(br 98
(pk 7 10 0x32e186ad82c40159c18639cb10f40431695210e26a2e821c51b36102b48162738e62eb2eb686c58509b0cf0cfb36a39866586c5850349869a9ce26a6c439ab5afa216142618a99cec3b020e71f411359d9f244cbb1ea682950b0a90813d416d5bc6f32cc3021c6f2a458859861861ace366a9b3a4082266592211318640b2a1d40d39cad)
(pk 6 10 0x5f5693fca91f4316cd83fca932c0c350d490e709eb8a1cebe94d30ca91f4b10811622f65b4e70418bd9460b156ce7204c32b4f5)))))))
(br 195
(br 42
(br 88
(br 97
(br 122
(pk 7 12 0x4c86454d26c39c39c4316b3362d62042cedf8c89429a8ff79d5b2de4583e8a904c8fa9a9761522b456c56d7f1356443229a89abaab3a9a1286c49dafa09b2042053516f1350bb5ac6fce189aafebeace11226c1dc1676a57d22ca156c8d6741436c57d067c8b235492b456c6056b1356440776c5351357556753449)
(pk 6 9 0xad29a2a61b365d670b3afaad9ce05c48b294ad056ab6bea766289a94d1670adad659c470bea1629a9a8ee45822d6b05b47722cad0b587722ce952425c74867c2861f94a2388589e8be942ad97f1bc8b4ecdd))
(pk 7 10 0x15364454d3d1672921912b57150c47c9d859d4d6453516b11313e858a184d8da5243d56b10b0598d227642c7711ca509b07393b59cb34d4d52ec16754ca522633e0a96544ec37ad61ce1febfb3e2e24ec56aa68993622613e1aa8b8be847d6d02191625d7d6cce70b7afe04339d953fd672ccc5))
(br 116
(pk 6 10 0x59c770b396616630a8594a6282ce7f856a766289d81fe2e29a8812845aca552429450c9a88115a2946f4ec8b374c3)
(pk 7 11 0x6f16b5749b0971aa15210b1b4a129413b354574409cee7966628ad8ff0d52ce859762763426184ecd518613b13b42cc33756707698642d536441532267393b73c5bc27c39c9daba3593610b0a19ce769aa5d8a48e713b17b5adc113b68c2de4d82f64d8ad3b4a90942764d856d3b1ce5684eced2d66a822ca13744f073ace0a915a76a7627603bb7e9d8e72b4048b7e76a766a9360774ec22ca13746b30d3d)))
(br 51
(br 95
(pk 6 10 0x47cb315304d8b795d54d35354ab13b04d82b4d522d8f0bb1531aa45a7689a162b62b61360614c4628ad22d0b54ce708b13508987eb5a9205481ad8d10b18426a308d0a1637916e1b7e9d83155b39cc3)
(br 88
(br 97
(pk 7 11 0x29a9a8ee1676cc6fd6b06cd0b6fc7722c5f41e76fc8b5ad4910b05ad6d0474d4644c5814a56b7ab5a8645b7e9d9ba0e181cd6b2b5bf4ec56c5b53514d1cce731410c5ac9aab608115b59cc8a9a5486e8779761289d84687f92ee183784d8ea2048b08d2ec2343662a56725c2b48b08d2ec890ff153153535356443742b4c50629020772ec8b23473124f5)
(pk 6 8 0x26c5591303f15644d0b10b16f13d5ac1744d89d89b25d352ccd503993b2948981ce56aa667c39c63c8b05d2a414239cad54d1326c27c2a689a2e11354ce72ccc5))
(br 137
(pk 7 10 0x5bcd51b31fe0dd59d0b2ec2a67389d85289c95abe822c895ad6d16b2768598606f1b130cf519308d2ecbea761aa39c3fc859761162a49b0528d526c5c4f509b2b673ba62e83550b0813fc738e6085a766182b40bae1abaa9863c9b56ce74e4c5)
(pk 7 10 0x2760d6b581ce4d90b354bb13b0a127c65d530859426e89d85ad5b2862a639d973b4ad0ed2d66a850c354a10e993e116df9eab586e9fe2ce5acad89da86768d6618286b394a0ad9bf366859490a50a120428642d6717d56c8b4ecdd30c4ec7f85982cd5327ce70b8a6a2ce2feadafa0812cc204ad39cc3314e9))))
(br 98
(br 86
(br 116
(pk 5 8 0x4084d808eb38beab636a765885f4529622f2409860618ad936379622b6186b3953204e7)
(pk 7 9 0x10b28c56c2945730c1ce61902102169204b10e70e72042162daada7639dad30cbf0b310b28c42c7307396628d3b09d9433663783b81cd7d1bc39c812c4c305ec6f30c50c294b303b839db31bc4930cb1005670c30b11867a8378b114217e85b1e0fe56c0572ed7b30c59c18f5f5cd56d0b4ec6cc56de70dc90210258a720fa2a639a74c4edc10a96e55b26c5d39d13))
(pk 7 10 0x1350c33d474826d0b47c09c986b3a6a01b5672cd353a475c4e5b32b604e55d175a11daa9a2673829a58a2e2d61672d658a9a6191f1131135c41626191356c30c534b113e29a39ace73b622261b944ce7113073873986de89f59c44c2848996730c44c5d675ad04d8de2042045fd5b30c186ad84face739d22ce2768984eca31ad33e4d831eada762b673a268580d68dad389a9d2ada7604359c5ed5b39cc32c57d))
(br 106
(pk 7 11 0x31e9da860a99ce4d9660ae9da9d81432856b4ec6b30c2d639c9d9661ea1da5ad3b30c276738bb16b0a11769d986bd89d837ad62ec5ac34e7696b4ecc30b595b30c1da9d976bd9360a52ed0b44c15616621689942c7885836285aa64d82b46f2b6899ce176132b68488ad9869a830d3542d3b2fc1424d8ad856a168988589d8f50f52ad432ec1cc5285bd1715339c9b2ccb1)
(br 97
(br 122
(pk 7 11 0x8d4f427626c4694611a1fe36a7a4c84689db220bb5ec5ec9b01bc752a41fe2491ac8a2656833e4d847a6aa689a854ace3e84095a0ad8fa9a8ada76518b58c89362ce2b64da6a16f1bc05a2c8750de4d839d9d09aab63980b2e6b3a379420471bc6442855b1769a8ee4682b69d9022d67781cc39c8117c1cc6f234ad124b1)
(pk 7 12 0x5085088a2ce2b69d8ea0a36054d14316b0eea4859c610ae8de8988997615226c56c4d5b41711bd67176a1a761395b4176b384f489b4eadaf67395a76816b114ff42c9a8e910b0b5a1622a7a32217d56cb3a163b808e50ad650c54c7752459c6bc768a48c2bd8185674d45745ad6d44c2d6228570b1169142518dea18a18588a502c48d6fc295430529d29a9422397609b5f473c6449b4d55b13d1350d39d2beab606f06166d4359d0b4ecdd))
(pk 6 8 0x1ea5ac559131133b4050a86b394a14a89a160b33d427654c8d39cd108984da166e81027395211f27654c214e72649b3b4bf))))))
(br 183
(br 122
(pk 7 11 0xd1010246946688234a3314cf0871021354e48d06c59b28c5acbea2662854c55808159ccb1bd9b28c69ca99af07fafa1ac8344cad30c17655830d471435c53d0598c31bcd7a266a86453505ac6f32c851130ef26a559aa2924d405533c8504c4d59d0a196644cd5034b1)
(br 164
(pk 6 9 0x8130c07d11cc32c41021a4c3294e90b104194a2fd0b0b12b20a542ce930c32c34e2aca30bf5acc33b4ad067854cb10b133c9b0cb3fc0bdab25095a1a30eebd9d2619ba15a10e30cbf3b59b)
(pk 7 13 0x113089a1654c3fd670ff2ceb482265d9babeb86216146628858be2167fb361aa191565c303b4bf2259b6942266e85885195328416766ca33fc19b28c9b314cf09a94219b4e4c50a3011c91314812b405184d4a12c4492340bfab24394213566cb1154dd0d08b3959655531352b2cd98ace98610a0a330cb695a35a66cc50ad0c533ca984d8569fe0cf3148766d8f3b4cb028c5898a8b8418870dd2fc11a4b828d7d294c542d1f)))
(br 189
(br 190
(pk 7 11 0x3b42a4dd0c3036a161869a962186528b386cd6739c21652a3e629d21ce1ce382226b6b1e62845d670739a2898b13d54d0162509967f82768590229246986186196292619622a822685976102524c329428426c27673a266588989d89da8e519860738c61ce3a9865f9da0e732c13673815cab28c204d9962619ea04094a85824844ccb27ced09b16709b09b2051744ce70f5051cbf79d3b15d1520b159da739cc3314ad)
(br 180
(br 86
(pk 6 8 0xbf0cd9961967a9fe1363d40bf56db3276899ce0814ec1764686a28e17e2ed3b13b2ce0daa39ce6288988d1627a98632216b1b4f509b026d5b6cd1339c2d637eac9760dd30d474ecd5)
(pk 7 10 0x2ce684c7851cb10cdace186a398aa68b885656713b63ca38b20de689aa11a05491ace854a9a588684175c5674dd1670bb0e727631e8597e898b89862762628982fcbc89261bca6a8be29a1ad234d10b5889b2ace9ba18632a35a2cee0a9a588c796b44cc50d6851cb3174f509b18f44ce735597))
(br 205
(pk 7 10 0x67c32c7398650c14930cb1033c619baa49d2b589d99f1d2ae86a86a95a19e5286e8d13fc4eca3986ac874da10d5065986a691233a0cb0e930db933a7fb2e0ff32c4ecd504797e276379861a22fc42cc32acad0cb2860659fe6e87f8cf3d4a30574bf8e9b7e9d9ba17e6a8284b13d4c317d67)
(pk 7 11 0x1862c451a8e018656ae2bc91f2341fe5588ba3ea186a89e8dd17c51c5c4166df9a2bf95a9dab217f0bf63d130a69a20e744c619aa2f8c78e965c1b36757f0cb0cb0a939cc351c44d8f2b55b065b661b332e2b4ed56453430c344ad068ab2a18618f5534ab6fc0f5535b309d9da0e76ccd16840ad2fda10d1564ab5e465c51c1022a57f4ec186548d539cad65567))))
(br 207
(br 161
(pk 6 8 0x19b2c40cd8f0d50bb0ab33d7d17d66c19e19e588d7986be82ac7f0b133d9b3d40d16457906796221630daf1d366d7d4ed67)
(br 137
(pk 6 7 0x216d78538a4a165fad610b5e43142fdb35b439c9dafead88b84f84b986e1845cc5216d783b463cc52a435431662afa5886583b4a930c2339d67)
(br 97
(pk 7 11 0x33c33ccb1a729219626a73b66ad85da76bf8bc85484d4b6bc609778c492c4f50bf0a697e6285fcc54d42b69a8dc98a0670adad22398a5696273856d354ed470bea6a19b4d4f517d17d4d53b15b28e19e0ff5045e57f0c27a8ad8bcafe73ada1bf6443227a8b5a76bea6ae1862854b7205683a97e549da2fa674c539c2fa374314322309429a90e07d4d4628ad0ad08d4d41765588179c492c4f56cd67)
(pk 5 8 0xcb0ab18f0d8a6ad9ace282b597611f276a389dab600ba3f9ea6795628e2daad87a90b59d9b64ca3))))
(pk 7 11 0x32d85375670bb42c176ad862c6a8aeb3acb87f8589ce0e732c2c4bb3d432d1f2b5675b426a9d8688a38a395ab888fadaa9851d7956c1765684d4e706895aa9bb60b135432ced1b9153755970658b13fc674dcb6656af20cb54db159d910ac877a76bf889ad61d213b70ca30bb13b0bf96226ce73151356d7d16d0a3946ad856cc53a45c4b59470ada6abfab22da2ac2ac0cf2ac54ccb63c5f6cc0b8a867a99e2b60b11fd3532cff59d9b)))))))
(br 93
(br 177
(br 98
(br 115
(br 143
(pk 6 8 0x5fc495f4204ff05f52f205870bfab22721027484389cab217b5f4e91a47d0684bea729d916ae825e4d90216d17493040975174234f50ac91a0f22724095a25e4e46b5751749b5f517)
(br 127
(pk 6 9 0x1527686b57d29a4684bca919c2ce46897056b1e24c59c8d1b42ce7683b57529c1f4244cb2b4810c9856afa0875f58513b5cd2f02e90eb39522184984a8619421da152be876942498ce2fe2ea4a8bf29d77)
(br 151
(br 77
(pk 7 10 0x1da24c25424ca91746e412adc8a2cf85fc5d03c91a20430c7683ebd92e1025e424c06d25d7d205854e45047689c8398c2a72bf87698f50c671a42a440823422c768972045d2845345fd3b18563c691850a95f46b4204970235856854d28435abe8a6b0a34bf60fdafac586a94d2725ed850ed05d5f5796e587)
(pk 6 9 0x3e88113923450d4d054a9a4e4ed30c2b463c810bc9da0736153124469c69d87029c1f4a918d7d0c3b0a9cb660a73b429c5f5392057b30c43))
(pk 5 7 0x29c45d675dc22c2b4812441027681da2e90205d3b4935fc1522048b5a49b))))
(pk 6 9 0x25d2f0810a1023432922dc9024b9da05d4812841cc9d9a210e0dc90eb9902659da7f825c8d07935426c0dd1a29c92e97a761da142408d5093262bb8538284975ecdd0d10d125cff5ccc3))
(br 133
(br 106
(pk 7 10 0x2d235ac896b14929426c19a4d99e292528ee23e26214ac89065cc24c24c22ec98ba339ce4a82b27aade15a2b29da5e1911a4a48ac8b58989796445d3d42922e97e0995645243494ab999e0c7b4e2e84d8c998f564cf39c8b)
(br 110
(pk 6 12 0x2cea085cd7d10e15a14d6cca10c3afa0a0bc6beae29da5e61815d204c30a132c7aa9a02a9365882e6beaba00e2d488abe90661942186504a502e6d4afaae94125405526cb10c30810ba419422948b3a4cf)
(pk 7 12 0xb11590534a12348b05d57d1549533c12e0ad5f53b30c2ba31e408644e930c2ba2e87a9c30f55bc3d4508bc98f0a1186c8b86338da459061751468f863ca122cbf0a51712725084a82728f9023e89c89cb26acaba08306722ca130d7333ccd)))
(br 161
(br 103
(pk 7 11 0x1b31794ed9f1a322e31e27230c67076b5a3459f4ec3351f0bb91725428cd13d57d1a302c49b3751717719f1ba8ba3e1b53b46bcc301a375d77205c11a2cfa76c88d383d51763c0ba7a8ce7382c4dd0519ea688bb858afa0cfaee5082848d22ccd5e434e6352f08b63c5dc294dd1cd2859f0ba8a163d6f3b573)
(pk 6 9 0x4ec30e9d9aa0f28d230e7aa762761467aaee688a48a4ad6b78c69910d51a24786e86e9aa4b8152e9b3e0beb3ed39261ba538634cd0b8b0e344dd25d734bc1da3188b92a09361c6451747ce7))
(br 182
(br 84
(pk 4 6 0x2b46889d85d46930c39c52473aea679da17333cdd)
(pk 7 12 0x8f827a25cd523cc30988b163c63c5d51f11f70d9f2de1620ed1162e8ae845b3e369aa5f99e15a03696217e45a2e19e2fc930bf3b4d539c5bc0c8b266a9ce8f85cc2c4e72b41da899a20ed6b43457d29a669fe1aa2824486e8b59aa4ec8f8d20aa5bcbc91f3d423e19c27a6a898a9adbb1e27231e338d394d6dd670d513163c63c22d9347d9f75c1664f4d539c316688a09622ba1aa574b33357333c8d))
(br 84
(pk 5 7 0xb10c3344524524690d084d9cea683457314aba99e76807d32c9b33cdd)
(br 70
(br 103
(pk 7 11 0x2cc63c276b38a6b1ee1863cd3b5a23e97b5e418a68d539c2fe9d8c68acb2ac78d385091635e69c382d3b2a41a5eb9833430c2e661b0a574dd5345ac095564f5264d5063d73534a30b59ea097861b0a574a13742c4368519a27aa9a2ba264254a5355ed6dc39c0588ae9d9162621fe8f850a5e3d86887707722cc309528d730f50409421429c9ba1a26a82725886bd390d51249b15c01d7b49b0a12769c8186509ba3544913c8b20d9f)
(pk 6 10 0x3724b9da97868820c374354478b3afe3492e9da5e6182048f95a1b3276ac81f412e319161da9d936979aa73873835af69323da4e4ed34406187a8790cd8723c3448f8f525d39334ff))
(pk 7 14 0x106322da8c89aa0b5906d7a5e678c30c30ba89d9315f41795ad3b030c81374a11541ea25ebc94212f4ece922c2544089d97715daf20c2d61313548b20cbf33c5e447cad076a761a74ec83354e767c117354e702f2bfa76979864b87684ec811aa1792fe6bc7cda74ed2f30d87)))))))
(br 195
(br 115
(pk 7 11 0x859351350d993522c735cca183a5354ec26a4a84ecb318f1e5670b327cf509a9b32cc24d5b12f50c9b17b0bea5ea183fd7303fd73254e95743a43d417ed69750298bf69c1d23e8ed27c933fd7301a5355fcc356c1da9d8769fe1b31dc7f9861da3d46ccc322c4bc9d8d998613e7f886166366ca86cc7324c1ccf502545d27c2541549f1f4ff47c3fc6181cc931ea30c8b0911a11cc14d0fa499da7f8c31e53559cc5)
(br 97
(br 106
(pk 6 8 0x16b1353d414a1124992e9783e89a8ee24c26a1a48b4ec4d422cd9ad626ab79ea4781c48d2da4d415d3a5354ec3145ac26a74a764d92608d334499353d49f)
(br 110
(pk 7 10 0x3224f469c97056a920815a450c8588581c45f535b308128642d3b59c974bc1eab384d47925e19aad8ee0b394a1672d69ab3e23a7615d2fe15d5f4e2b3e9db4601e47159d17074a6a2f609aa9a7aa16b385ed676bc4774c2844d50b0cd01dd0b204e979c4bd7f5cc9f)
(br 104
(pk 6 8 0xba8cd0479da9d844c519da09713e26abaae6629260469de0fa2ce46a6a5dc670c69fe89813909f3bc673fc8d334f5)
(pk 7 11 0x2ba8593e09f42cff0a112f1dc1e422cc52164f94a2762162f2ae9491dc0fa5349b03b85a859424086289d8ee16750c62834a62abaa694276852856d7d1dc29a2c4ff1712940bcb4e376e9afaad8ba8b15ad4919f019c9f5ac8114d14d2b44bc67294534568ba8675ad53420cb119cff5cca108d015ad7a92b583149f56cff3d4ef))))
(pk 7 12 0xc650c20452a1612a27c2545cc5093e14247c8b42c16646846a9214d314a13b45cc28c2c40e63394eb994217352428c9f3d4ef0398ce26419c11a5593b27c5b4bd82244694d19c9f33423426a5ac994eced1a408d44c9a9da09f20413e40ad213e226398ce629260cd5a41666693e06733444c09c906668fe3395646846913264f5344ff)))
(br 183
(br 186
(pk 6 9 0xbea8230d67173564196be806598ad69feb99da9a867cdcb5e356156c7acea186885e5c32860ff63c1fe7a91f64d4159d6d)
(br 213
(pk 7 10 0x3fca185cc438679feb386a8b999eaea162ce0ce7f819c7a99e34e4bc7770c2946e8ce8668a53a5491ea4b86c433d675f439abeb4e0ed6e52f5ccc3033d7d26245c33d4142c216be833d7d3d4c31731731ec3d42fa8b92e0ef5f57330d5b0858314ed3fccb03a4dd0c98c33a4cd5243967f90b32d7d0e58c30cd19f30d0b5f57357479)
(pk 7 12 0xff0dd1ea6180acb466199e6e8d542c3a47a82b8ff32d6b1172160ed32cff04d9ba1fe26ccb1ea6786787a8ee61b861aa0dd1ea6190b69c30c65471326978355931932163fda76bc45c858ff12f1ea25e3b986e192e0dd10b294cf0569da10b3a4dd0749ba52a9247c0cf3fc15a589861fe89ab62260b13fcc359cf52ac47c5083fccb44cbf)))
(br 186
(br 185
(pk 7 10 0x7f99eb386454d19333eaca5e63cd18cf82a4615b96cd670c98525b967c47c615b969d2f5646e447c19aa4b72acb1ebc84a8d106898abe89aa9a26a7688586acd3a5e618355b30d9b1e69d590d9afead80ed6e4c54bd6725c43135026a30ccf6cd9f59c63c47c18adc9a95e55906192e2f2d385486a5e76e5b359d2f22d95)
(br 180
(pk 7 11 0x678d10c31ce628ac85899e14e344cb11739cd50e70c375cc78c7ad609533c688618619ce6281ce56b266a86a8cf0cf1aa5f8a184bcc530ce713c34430c30c2057939cc50c319e668ac96b354376dc39cad830c66902b392e2186785fdb356c3d43357d191342bc830dd70589ced9b2ab382cd8f5ac8b)
(pk 7 9 0xa6afed987a873986bbab60cf99e0cf39ced5dc6ccdcaf22260ed39db3655670635af33e618bbb461ce1de1de61aeead8152619ce19e0cf30ce708fb3a26a47da97dd171130619ced9b2ab383fd67068ace7a8ce8cf90b6bc0cd675c95dd495ad7d)))
(br 69
(br 213
(pk 7 11 0x8d33422e39d7f30d5b0bfaf21ce12f7b43fc7ab66bc873b7ea683fcad0e75341aa89a5ecaace18657463d5b0dfb6650c3fd130679ce0cf4ec67ce713c11ecf831424b2a9792e61acebe8b3889a2e226c7830ce70cf09730cdd18f0bf67c196a692e17e1864ba726690218644c2764b84ec974e4cd3fd6903b56730c2babe82263fb7e19e3d473b3ea6a160b133419e2f2dcb6632a3666549730d674bd73)
(pk 7 10 0x11f06e9aa2f22046895a9dab207f8e730d7f31ead8ac89d94d3b4166ac8344f5535bf0ad068b3a6e54d0d1565790739860cb25d136556718f1670e73154d1593542c42e8dd143050d9f174b13545f073a9a03956444c5d3552f0619ba0bf314619ce06d33e0e55912f1ce2e9aa56ad20a91f47a8b38a93742a4528658619ce628588678d159cf553430c216619421865287398a7481fe4bc8d32c7a86588f859d2f30ce731430cdd2b57d))
(pk 7 10 0x186df861b66bf889b1ead83357905693239c39dbf061bda0cf32db35e54d59c56c186ad8618619ceb38adb46768738d98c356c2268584f8679ce61ace8b8d39491a756c21689842d3b1ce61aceaeafa0b39da16769d5d5f46fc31a5750b0a50d986eb4ecf99e33e7f986b381026e5b35e52f53573))))))
(br 177
(br 81
(br 103
(br 185
(br 98
(br 183
(pk 5 7 0x5f4a932c0c313dd92dad3819676b620baa1a5e032db118c1747b6b41ad5d56d5058f)
(br 207
(pk 6 10 0x58b4e1ad2f22ea8617d1dad88c29952ce16d24d7d5345049504e51f5f4769a21d232a1a2bea722f62728fa5e1625058f22dc91a708b1ec4bc3fd7730dab)
(pk 7 11 0x18f2a4cb0cbaee352c7a7231e2eab685d4a90a529a2ea7686234e63c32d4122dc90ed11631e4bda90c7b5a4bde30a911661874a76218428c308518c284b39261ea30c24d670768a718c29c95334431a71a73b412a345ad282c7916278458ba99633b9e0d89da2eaa0b1e3622eaa0b160429da2eaa0b1ed382f67685314e3688faba18f282ba9520fa504953fdb7)))
(pk 7 10 0x574644430c88b163c910f50aea9a66866866af25885fd3b0cab4e1a20dd1ac17c8b75d9f4bcc35ec63c1eced03187b73d770d891a11a669620b14bc3741da5088e408bb8bb9ea1266c4dd344c350c2ee539410a097e528ba81ed915dc5dc25e31831294bf09d8d22ea508458bf294c33b4a9))
(br 95
(pk 7 10 0x14d3343426e89d94d335910bb9ba0e96944599acf89784ed7718618618652afa7695206191666814ab3a821415d4ed2a56d09b14109b214991412944e45dc4e59f18f13967c8b4ec0a51b47048145c5745d44290245a3e66a1610b10b1a5171da1a219a3b430a6c5775743fc14a6c5855dc29c5d43da2e85b3ebea3e0be9d2bf805d5a459d7d17b6ac8b67d394ecc5)
(pk 7 11 0x14308d07d0a6b22469025884ecc311f186549da1365742045b5412c442cb382fe409426593b30cdd0c310b18f5357d0c311f39e2189c863da75f56f05fd5331ea68ceb38c7861a9a19629a32d675041a27a8859861966b5315f5753141ea5ec10af19435bc8d03fc52b3e26c4691611636822c4f0f55bc3d48b88e21631eb68658ba9eab793614e050a9a7a892469020f511a458328cd1b14ec4e48d05d4f50f5505cd14d45d0b205d72c483)))
(br 97
(br 110
(pk 7 13 0x53a5ebd84ec7aa5ea1832db117b18b26d7f04694e36e00c58b735a125c29ac28569c15f4342b3a76c3a1614a0e0afa38ae614ebda8697828653ae62ce29230e7a9423783d4cd10b284973fc32c30e14ab3a762fa65a165f9020565a75bc6f1fe09da16328c52fc8b)
(pk 7 10 0x2fc5cc5f8356bf8a9ade378bf5b48112f31425eb983a8629425f84689d8284bf32c9b20417e9d97302fd3b26c5f461da542c813a4cd13b0979964684bc970bba5eb985dd8752450c1bc4795a0a1b3e18a729d9da0a68623469ca5e12f0e4862cfa729d98a0de314314b786284697d14324c5908111a37a5e4b8408b785eda34bc4ed872348f3d4d1))
(pk 6 9 0x1da2760ed4bd1f07694a62861d6714a859ba1060932a45cc315412c4ff08fa7611f4ec116439fe5689daf62a617e9d821cad2049b0ff08fa764384bc8722cc53b4cb)))
(br 101
(br 115
(pk 6 10 0x314a934e0c517b59c7956c4f44384995344d9705688126c1da6283157d2b48747c136344ad1520b21e45685685d08fb0a769421391a51f44c45e45fd7d175614793b4a72045d4174ad05d534a93152f)
(pk 7 10 0x12f3340de29a409426e84ec9795a0ba186379360a154c5c52f3142b4d105056754c4ed1f11f0c31e4c52ccd506a866a3e5983453b2b40b347d3b0d10d12b52f5ec4ec4384bcd530c3348126c0931652f04ed5d1e4ad0c30594bc615732841855d52f0b98534c3694284d28f29794e4084384390247cb3314ed))
(br 97
(br 115
(pk 6 10 0x29c29c65c97952768cb8439676ac1025891e1d211a589fe073534768a68ed2842723694d2c413c5882c5870ba9021c4310c2a9a069de71b48d5f4796e4a74bcc5)
(br 122
(pk 6 8 0x408978cd2fa12f5f421697b0aa694211a0be9852052f534b10645a10c8b46be9521ab3fc234a7334d1050a5e0a14bc9318d05cd71285a3564d5)
(pk 7 10 0x6cc8908169cdd0430c51d25f4dd3fc14e2fc6a5a3314294d514318a294132be8b11b4dd4bc564354bf0e91952166e9fe14d314858768a6a166a8628a698742cdd4bca106e84699a7f87f95361d4909c85f98a334d1068a72052932d38c52fc0d11c54309942d2f3744bc4bc9317f2cc3141365f9667685c52f12f344a53553b)))
(br 115
(br 89
(br 98
(pk 7 10 0x1b311354cc7b524ed971b30beb4e49b5635210a26c8105d1365885889e1b365d6723c3968985b4beaea5ec3b45d63c5f40b15f49369c17d24dab44c5f49d90ebf9fe05d63c2fac789e1a2438a18f1a722fabf82558f13c4e42d2ba89da72cb8be8b9b2ebf90eac8c78d9afa1171da1f92217d45cf559d1f)
(pk 6 8 0x2ce1feb6824dab06308524c5fdcb3fd130a9009322da72148d3fcf50f513611a26c8f05645506457f59c8d3d41dac88c78ed21c9b47cd5))
(pk 5 8 0x730575392347956415a15a4da3e0ad61cff2c43fc3b446869c7b5ec7ec69c935cd2f44cc5))
(pk 5 9 0x14ad39a2524162629660152c8932132d8a3e1624982c42648947c8b3750b)))))
(br 69
(br 103
(br 213
(pk 7 12 0x1fe7a9621ba0c35d4ed09b63c374a99962a60b172469cc530cf51bc05d186be98a10b5f417431469604cd2921ba6597e1961795ec1674c4cb1ea628de08599a3d4ff0cb0ed0b39ba2ce62996162234629ea37986e18ae826d5d16d9301c4ed30c26c32cc35b55366c0c50bebdb3628ec58a385a56d32ecd8e6aa64381a2389da0dd1390ce628e20a917c8728423410e469ba0ce629962b64d4f530d73)
(pk 7 10 0xdd1393143b4528ae8c30e2af6262b69dacda9219b186043acecd8fa2a630c2159b284dd1531861361360e2618decd98a6582d81862fabf91a688c797d3146749a962e18628628ce9a23fc2c44085d63c8d1b15f59b3d466c335910b68cd66d490b699a0ba629ea21619acd84d5530c55f44c59b2842822cebeb862da3265e45d66cf563c2c476861854b36629960bea86262628fa0cb314214a53b4112618a4ada314cd5cd75))
(pk 7 11 0x47cdd0cd3bc33411c3fcef0529366e8ee1da0ed61d491431deb988588587f9627788d0d45642b5471da62811cde8c521cdd2841dcd39730990770588ded590e6e85649a8be0de0fa47a5e689ea61867d9b06318a97817e76b860f52c411a56821cad68c26c0de5691a199dacd9fe0a969c0c53755321c37418a6e85d5b951c8766c51c4d5750b499a77ae60ed2b40e27686e8ed59c3b5791941473bccd1d4bf30ccb))
(br 186
(br 33
(pk 7 9 0x2a440afa7a9861de2921de4e4c50449ea3b56d30ccd07f9561a75cc3342b4669026898610218a618314c34d4ed32c1ad2ac33462b46cb83350b66c344334ef0c34d573030ccb1f43144d432cc530ced06294266821661afa18b2acb9b1e216102b6b367aace0508c52f2619da0c5284a499a1495b4334a196d6b4f554ccf)
(pk 7 11 0xb384084d415265afa3e98a0a509b17318a619420ab14a61a92549da6786285b48130c1fe51c2fd5330cef0668314a1afa204f530cd10ad19a15a4d4ed09a862a82768ba6587a830da3042da35dd5b5f40f568d77076a8e30d536444d45dcc7b461425055309a9430997e0cd22450d8f0cd644314cb141066a161a2629435f4f570c0b118a7a8fa12a16d204c33357333c67))
(pk 7 10 0x15d0529d22165087f86f3627a98621611a284c30c30c30c307f21d6d2b4ed32c23450573030c352348107d059c855b4bf3b42a41365faba142047264f530cdd0618368cb505670c32fc30c9c87f9ea06f2a4cb66c2fa4382c57d2ba3e8ed0a115261ae66299e10a29408e7a98618a0c8aee4bc632166e8ef0dd112322272bc81a57d322858dd2842fa8b8ff167374356408468a9ace9a8448468468cd225ab5f4d13d4c319d87))))))
(br 111
(br 122
(br 97
(br 98
(pk 6 8 0xa69352b204e8d2b6ad20de294336c296d4d42f633622db35351307914d1f45b4c297f2d2e6ab2368a68a68b213a234cc8cc8daac826c349160f23360f226d415b46d2942de378c185b46d535874d4a3)
(pk 7 12 0x2dab381e42ceb68265675ec8d665590af9672f6aca6a07d18759d3513529415959d6d07d15959d35274a305ec8d1594d4a10ab13203591a6642de3ca6aac9423689a84d41fe9e81bc31564592848d05648d13a7f8665591b42ac0dab6b0e9a93206134a9a94a519162b21755656907f94d13b3464e8cd87780256b4391ac9b284b3aea5190204715928c81045ab22b24088a0bb26ca515908b0ada267f95926d4d1b4ad))
(br 103
(pk 6 8 0x14d26a34a286dfab22c628ca52ec2ccb1859963234564870adac607f2cc8b28cd105041e5592cc564282b3a76286cd946b68b18366b1ace59837a459631b4294294d15d4a3534c5)
(pk 7 11 0x226059c871fc9d05189f59d75204ad32c11a58c11a5590e08b0d1932b691a8997613e26458c8d0a515907f2c6a691a89966688b3816d22d671fd1311319f21c1f43f9675d48102b2b6a26599a228654c29a2f6b69661633625ecb32042865d90eb382ecb1b3e0ad0b31e56d5ed590ca902185204ad031e40936ad8b3ab2b68b1858d6919d1a22eb1e0d15d55953513314e7)))
(br 98
(br 157
(pk 7 14 0xfa11a34862459da961d7d0c1b3aac9862b22f64080f256af60dd59ca3051851b0ec18664795649b0618a0a3e116eaace17b57d592455d3b45fc3b57b0028451b52745a1312e1986c3aceae8b38332f2ab20dfb32ac8f2bd95f15d0599ce0af8f2e1986b3b0eb680facc9861876a55d5f535)
(br 137
(pk 6 10 0x15967416730ccb09116317b4dc45d6757430a348bdab61b55b42b6459a22eb1e066dab1fd970b31c96156d2c6be8b48b195b5ed5939d4d)
(br 115
(pk 7 14 0x692ce30abe84585690e15a5f9da33e372b38be858ace17e15f15f6ac8b2c55b0a6abe2ba1ab5358759c162b385d84e857c57c1ab863696245ab6cf9222b62fa0b16fd9b59d7b4d42fc166b392276ada1752440f2bd8568b32455d16726e33a58c6d0ed1836755d534366ad8b3af604eafe2ba6d4795ed5f4d559)
(pk 7 9 0xb38a31bc59c8153410e488a33b42446154d6e41664887690e19b15b17557d35244b113516760c135535670b7a6aadb3651ada14d69433657d4d05bc4515f4d4913b5750b306f2be9a85fd9b28cb48c185d49157d9f67559))))
(pk 7 11 0x20457c39cc35d4ed0ae9fe2ba5644d98629a52813ac19463365ed590a3057cc35ec2b2b3946659fe0bb50c6245fd59061c61dab6a55d5f4c315916757417d30d5d6ac19d30d6d0ff16d14261abac3946061cf3b526196d57430d595ed3b4d4dd)))
(br 93
(br 177
(br 122
(pk 6 9 0x16d2be6188588596d0a712ea68ad94d264ff01b4a73341262348f28cc33442f447cc539c5041426199a17b19a24651a9a066936adaf22da0fa2464aaeaa097a12a15b5b4254564bd5d4a3344cf)
(pk 7 13 0x1b315d3a4bd42d4d33457c234cd0cd05eb4a1674edb506697aba9da2ea9e99e4a85e861830da52f4dd05197a3741029d86e96d01c57b26d752f4cf3b4a50c30e70cd16d39c56c8f074852afa4b817d0764b92668828452b4a6eae6091614e74bcc35342fc2fd5d12f33428c1a29792e0d123d3b17d0a35d433e5191e374bd04890e0912f52f39cc33b4c5))
(br 195
(br 102
(pk 7 10 0x29a8590214d42d771ea5e828c535232f453413eaea76628518b6a9a528234534a327c146ad813e57c672354d344f530c574534a511f0778bbaba0fe2555f4f41775b457c27cd142dab534bd5d401fc592356d09f3bd5b06c46d14213e28c5ec6d2345ec3e8bd9425e98609127c5fcb481caf22164897a0b68da0ab1b4c319c8d3454d3d4ff)
(pk 7 12 0x67c2fc2fd5d0bdada2ce16674aba9aa7612208b5b53b1867a85d4bd02ea3e97a0a323d3b31412a5e9fe76813e9d82ce4e8ceaba0c1b56b3a9ab697a6182ea0935d5a956cbd3fd350a302753513512359d4d28cc305eab60bb8feb6a267f9ea68857cf502c53b13d3d55f14d4bc9700c6389465e87482f6cf8388693a42f4a3575354ec2469e8a68b68bd94d59c8d28cf527cdd))
(br 189
(br 186
(pk 7 10 0xc8a6aa6859c59c83534cf0cf39c4bc2ba5e99e09b1425e877876a5e629ceac868a2619e1a2d186a55f19d2462f97d5742541232544733c7385e996769fe17a195564c519e1132f27f8ac8ac99e08593e8982454d794ff174d13d40f6bb8ff0810d2528bb99618648c2ba5e92a9e8d69730cf97e3b4589960ac92e10245857de53222a8b3ada3297aa68228122b49e53fcd1061ab6ca8af830d5f1690c357d5b3fd793d4cd)
(br 204
(pk 7 12 0x8f8ce9790ff3b58f0ed34a19a0f559c47de36fc675a3645775b55b0a527a1da9a84f55f16d30ad387686ea6a3d5ed0f527a1354eced7543743b4dfb223bc4f47a95ac68b993d0d13d4cd1fc3b43d43742fa6adf87384f88f30c2949e95a27abeb463687787a99a09f3d4dd0dd45c29430c69459314315353b47913d0629ce3753502941b48d30da3068bca0ad5b573654f527559)
(br 213
(br 69
(br 63
(pk 5 7 0x2da5e55b0cb0e72467a8af83d4cd48cff07a9fe89a9a1233fc48d3b0ff44d5d)
(br 54
(pk 6 10 0xbca46b698526aad859cc30cd13530cff04798a89833c66af2344f553409193e89848d5f1a95f53b31430c74a6aae8ae8ae9850ff15f30d9f0bca46b6ab6b789d8c306198a1fe7a9a237453415d4ecc3314534f533497)
(br 72
(pk 7 11 0xb6ab61135b43d461b16a689a88998aae832ab6ab61ea2f54d063d6d56c1233fc7a99ea6baa068a461ce61ab61ce1867f9135349d091ada17a314344f5534cd0cf12313b3b4c519d2765cd355759f09e8c7ada0f630c9d091ada66ab617a3143fd355756f)
(pk 6 11 0x3fd5f1131233fc654b6986ad84f430d6d56c186b387fabe1ce44c7f8b68b6a6a3d4c356c27a31eb6ab6535d516d0ff57c44c44cff11325e61ab6d292e2a84b89aabec682ce61a7617a0e92f5353fc0dd30cc544d5d))))
(pk 7 10 0x39c246c79da5e55b1350dd44c314cd07f9da18a73ada0dd30cf5534374669350769ce1de23cc33155d07a8ff0669fe9189e8bbada61ab61fe19a5e8c5070c1ba61abeb3a769aaba18639c0c356d950c344c59d6d79c22611e6198a1fe9ab3e1a22260cd48cff16c975349d))
(pk 7 10 0x1ce2da564c30e76554d31432a71432ae4b5aac85ea7a7a84f439d4d0cd18aaeb2a1ea32d8503b5591670bf0c356469314e705f1592545f9a29a9222b21869a8ac9ea1ea6881855653528425c4f9ea6e8da1ea3343b4cb02be9d8d48952f5351593d4d114d1ea669fe1593d43d4c539c5b))))
(br 172
(pk 7 11 0x6755d3141665e8c30b118691a6a18a0c31bace811a5e851986688dd64535061ada1a29a830c11a68ada7a81ea339a29ab1a18a17a1ba2f4689867aad2e793a0234d11b43d45899ab68678f2076b3a07ab3a619ba9a8ae8aea464f55f11f008a668da6183463693216730ce591a689eab6b3e1da4d426e1ba369861cb234d13d58d6642e6af842c519a20d142d953d433caf8af8508a35ccc34d575)
(pk 7 11 0x26a19eba8bb876a7a668186d1a7a7f830ccd0c30c30c6ba26b59f33d7505b4bd5d54103bccd3fd3d3d418a768ff0af92a9eaba1ea2da768b685597313514126d233d4cf0898615230bb9469aada5e828d350ca8b24d4334b3826d6d5a413659d6d26a5199e919ea6185b5950afaea5e833d5f19676830c15f284c3334cf15f0469130d6bc9675b4d13d43442eaaf9861a21d25b431e5e8f567ccf48d353fd5b)))))
(br 81
(br 177
(br 103
(br 122
(pk 7 10 0x5e4688b382848d195027b2a5085b6052348133429a368a686eada528368b3ada469a261842c5cc91986a6842cb6ab6bc859d8918f246b68978858b3adae4aeaa097a1890c783eb26a0b9a5e8a0856d4163c34e5e833ecc916ada46b6830c691675040bd5057f1890c36142eaa097a3481261bd7f30c17522dcd67d5b48c5fcbb830d851752f4690bdb1ead86e57b4bd73534c5)
(br 98
(pk 7 11 0xcd48c3349503e9865e89d8bd0691672441a41775cd592345e98623e1775cc913355d15d0d1048cb987a488378fa5e986ba9da09114a5f82f6be825916cfa462ce1ab5fc5fcbd48ccb08b2fa1c15fc30a36a2e0bd6957767c17f70cd3bce0937045f445af6cfa5eb98575733354d)
(pk 6 9 0xdd0bd3b4ff13d03b5ad5b4811ad1171da4082deed9da5e4bd5d4cd09b1ba020d753b4564c290b574bd3fc1daae99a4a86688b97a05ecbd26d7509d9a20ce19f505a52f56d3b4a5)))
(pk 7 12 0x5ea9a15d31426cbd3b44bc2ea97862a767685743129797d534c506257d3141731242fcb98e2629daba97a0de19a1a9314bd5641673157f1914bd4d17f08f18a91ada7a9a205f9a20a18c2d297a5285753b15d15d17e4bda52f4c50ff1435642354d1231873fd6d3d4dd30c2f442c25cc33d41ea314c315d2da3d45740255357f25e6198a5e9ba29a5b42f447c755d411f2764391612f2442eabf825d754bcc32f4c53b4cb))
(br 174
(pk 7 14 0x1ba9aab261866d3501a47495930cc50e1ab20e92b261b369a91630a1fe9ab0e2da0ea62866d594d5751130342ceab29aaeab98b69130cd3fc0eaba8b68489da6286256d4d4c36acbd0dd47c1895d4750469862b25e86252319b5645fc6797a122669da628315752ce17f66c674ccae6ac8674dd0dd66cff4d4cb)
(br 172
(pk 7 12 0x17a4f417a6785e9ba1da3361dc336165e327408770c9d32d9d30d350cb0cb4f41ba61832c11a91973116679a216717c1e362d9b0d1295a30d10cd62d9530d6d3d41ea1dac883b5535cccf17b0cb186769ba9ab321020ef2ac2da5e84099a619a20628ceb426699e31a186b69a2ca82f4c30675bd08b31430ca52f430d735b4ed0cf19b07698a674cb09d1cd1a3674bd0cf087314ed5ccc34d575)
(pk 7 13 0x3b57509185e99e7680918e2ba98a7681bf274ba9a2cd8ba99d5dd35019eba98a76866cc519b59d3532cc35b4898bb81793459b0d148d7717517933e1793bcbaaee9197a65848cd11350cd48cef30c50463d730d11351895b4c348c5cc91aea18a3c85d4b69893142f431ecd8a08a098a91936cf8ca85d58948c9a9864599e7a89e86585d523135344c313d13d22c6257533c5e4a081e4cb48c19d61d75634b4aee7a88593d44d53))))
(br 101
(pk 6 9 0x8580f6aca5e1834bd1339c2be2b27a9860bd0c517a409ea73817a62986768921ea3343d43d4629ba6189e8899ea73ad2186097a265e815aa0a2617a2cea6a5e7a9ce19a03a97a4daea13b0c3334b313b2f4c53b491)
(br 97
(br 72
(pk 5 7 0x598bd0bd0bd2844bc5ec37afeb3a9a0e717ab38628e710e769a204d8ea5e857d6d4eccd)
(pk 7 11 0xed2943444f497850d6d3fcdd3d436a0bd2fcdd57430a2c57316d07923c5f4aca5e73a9a17a1024d9ea628ae83a9731daba83b4e70dd2842ea5885654d3a4bd3143741ba1a2baa9a978a68688f6669ea04bc58a9a7398a1ba7a8748a6a5e17a3d4d10f516d1eaad9bad285fc5652f5342ba5b4ac97a3d4dd6146d5ec12f3440ac92668a5eb982c4bd30e2fe59d2f39cc50e74f42be2be91878cd13fccd3d569))
(pk 5 9 0x8585b47a96625e0126cfae6a6a5e89844c299ea3b4b3314e7))))))))))
(br 111
(br 156
(br 110
(br 84
(br 122
(pk 7 9 0x518a18a68ad8a6abe419f206d10c46c22d6950c5191a55844c534ff5a458c9a865d1326a738a69892be7f8518a69ce22656cff6fd6732c11a5195f0a3055d434f55f29473850c438306b698950d3d39c10e28655d6d4f55f3b4bb)
(br 162
(br 137
(pk 6 10 0x1531962360cb46c6f13b0cb05b58f32d631bd4133c33c30e668cf4ec236cd850a82659fe0fa05d26acb98a1871a4bf18f17e18f58c25cc78ba4d4c526c0b3aae458c7ac64d458cff65c58ccf32ce7)
(pk 7 11 0x13b0c539c8707d2c410647d170bf4eca52ec1bc2c4cf13d39c334334833fccb1670cb0a53344db2e1676453554c1ce1fe6787f8c3a762ce5a553334ab0e7073b662ae2c6738739dac7a7a2c64ec4ec8dafa52976a183b53b1fe13b67c33e9d8c88cfb36679361967f82ce7fafacc84d82fced4ec4ecff61c8b030a59c5d63c2eca504d3b53b19133c19e9d84ec6f32cff58ca3))
(pk 7 10 0xed60c1466799a19a0b18b19966785a58105563ce75346f44c1b52ec5f81e4c50570573149728d3b11315f32d3d16316333c55c58ccf44c44c2aca33fd4d29430e51819e2a9461161465da86c882aced60c0a32ed8719e52828ccf0a6946659fe0bd996b387f83149b39d8744d35)))
(br 54
(br 97
(br 69
(br 154
(br 195
(br 173
(pk 6 11 0x379ce8982c450a26b2855d6d0df8cea8a89aca9d87485fc65d675143a45181dc239370185b59f73c1370c0de7fba6cd8b293b2daaf87a84da763223725956751553)
(pk 7 10 0xdc8f6b7e382cd8d48d8b022dea2aa60a31e44e85f47a8c8a8a46857455cd4afa748d2508cf868d6d55c5f4a996551428454c59d5776c12ca31f455c2fab38b3acaa2816f5142b8de3b946d8962de85bd5304caa6d88276afa86cf85d9a91bf6047a85689b0b10a1b36286afc1ecfadaab830ab38ae9d2cd8276d19672c5650d493209db46b28d88d98c0b7ed4ace5886a5673a57d515f5))
(pk 7 12 0x1591bd2b2b396d16f0b108d04c91f66df5515570b6aae02c56d55df51a5ab15d0b39623569daae16f50cab06448d0e99a912ed8962b38b2ade13a3363a4a11cd16764467d3b1b11d5332e6b3658aaea2b7abe87393b18167c0ed565571810b7aaeac9421575b41bf5fd572f6ac9cecc8595a93020aeaf65f5a93029d8143645572c56d6ad5f))
(br 118
(pk 4 6 0x1430a35648951404d8d2daab2514c5)
(br 127
(pk 6 9 0x2820b3a86be822856cb115b1ac8d39d4516701d46b26c235672c41372b25893611ab38ee15b44c18759c44c66b822291a2de5f543285650991452b25085656f16527a061c6b285136755b26c624b794150cf5)
(br 172
(br 19
(pk 6 9 0x66c1ac2ece939c451690ccacebe91a2ce19166d9950d450ab9ce5b4a184e81ac4e932df88f9437348d3d42cacc8468468bf96f5a5651e4574092a28735452c5995f4c5)
(pk 7 9 0xc517d286a282cacdb9a19766cbeaba2ca2faa2b32ab839d451ea15f56d995ec2ca17ea2a3e2be28ae499e2fe2f6d3ab6b184e823ecbac6c28594a2962cc8588594a2962ccb7e2be47c2cacb8b2b3628accaae15a146508b28be8beb0aa2962b1b9a033d452848d0790a30124771e469284c55746f))
(pk 7 10 0xae9ce1422c63498a0b11a46046ad1744c5ec1b961d9955d6d59405755ce71630b6ac6143284cd45d1f05ed672aecd8136ab8d3ac6589ce67a8a2da089942276de8d26285096d0b11a56502f8e9284644665672c42f6588508d89626282c4cf16774c3142b859ca133db355c2c48fac6738b18b694347d3b5146f)))))
(br 124
(br 154
(pk 7 11 0x15b16d286af828d651ea0a326450c66d1f2c56d05b4ad1420ff6a4c08675575b4b157c0990552c5575b57d6ac790514e907528ca104f89b09b28c0f518311d9f28c571e4990a18a11e41e4991450f203bb62c08a1ada0c1967605b16f4a28aa4b962c381830f50791a5bf67d6d57c674b08a2828d4326c1467a815717db359ce70c1ab68fb3eb6b0e0e75b435634859ce761d5705fce759d455f49d)
(pk 7 10 0x38a28657ca10668b395aaf80f25684d88d956cfabea1ada16223ec38162a1b722864dada1622840a09ea4495a0a13d47150c2b658851a7a4d9feb28b2839d635f42c6beada2de3b422e0b1a7ab29fe50861c55d974f461c1422a89d1c56739d7d50d45))
(br 79
(pk 7 10 0x26ebd817b114cd234a10bda6e04c9562b6bdab23b55f3d43d43fca1145276748508509fe6686687f87a99a508aac381dc9902653518709aab6b29fe7a89a82baca3495a0bd88eb2856ca19fe7a85655b0bb1a40fa9d96761d35284791450794d461431421d4556415a3ca6a9d84d4ad15f0ac8fa50d354ec2343b55f0aca6a2b426a568f21fe1daaf87f8ed67c8911d673d49d)
(br 154
(pk 7 11 0x4e873557165514b106ad671dc356ab94547c99019e739363c8d593a145284162b6858aae3c826d5702fd575f5452742176c0bb13a3495a0e75b461d45025c50c9b61c61d9b1d557d6d55cb11130b3962a29422a833e7386fd9d0bb162738c88ab18116f55d9d2859957d59)
(pk 7 10 0x1632da04ba265098a0cd26c2f6899422ad6511f0d211326c6289e8575a93348d28423e4e932a28bd83498a30a14230a34afaa2847d4511f1455955d58c1422745898a08d11447c3c2575672842caee839c9d50c995f545665590a1a8a00fad4936ce9622f6614a1594ff)))))
(br 93
(pk 7 12 0x1424183b8a10a150d1717b30e16214221c0fe2e962d9869c2c450cad63c8718d6339c28a145734aeab2738629da50c2b230ea19ce4f816963d9f51457c1624fb0e9a9f29d826d451455649a858cb6a8a4d4cf44c0ab28c33ea1abe9a843858ca1a7a508c3a6a14313a4fab2738b48558ad1432be50b9a11a1562b457ca1735590518f218157ca14d4cf1453b4f5)
(br 85
(pk 6 11 0x39c13f39d435943d42caa1a3616f23633e9aa864599e2fc3fc4687f9620fe2343fc45d1f2c47508f91a1f20aca2ea1a3e5882ca053b3e7fab22287fb82a1942a282365a5433fc22c14322c8d3fca13d4cd)
(pk 7 15 0xb11370358e67398a1ce5f860cb118a14533c1feb2862863d4333d452c4a11ea07a8f226a74826a2a89f124a133c514236a28ac97d4d4cf02b26c58516d7542fa398be8b2aa6cca8a0a2aa62a6adb0e9a916738338a28de5649aa2e6296209aab607f39d172c4bf44c9b0cd0668bf5149aa7626a314ed14308d0a111ab29627f89a850d7d3361169a8aa1ea26a0ba7a9f228a3d43d4ff58cad004d1bd9b4ec2c4cd22cc533ca3))))
(br 102
(br 124
(pk 7 9 0x58850cc317b2aeb6afa15616732c7f3fc15612e196568fe7f8ea09b2c4162b1855b0e7f859cb10c355c3fc5b4890b19fe46996bea8a1361462ac15608b594ad5a54318d234ff3d41460893a49b0a31fd650c309b59456d3b061aae32d7d514a5)
(br 104
(pk 5 9 0x2ca32c3d413aa183f815922d6950c8d3d4ab0ab16928a588558a28ab59c8d32cff)
(pk 7 10 0xc3594314cb2943145942354530c4f433c2b47f59417446a8a45825913067d7b50cff14530c9f2842b261c1e49f0898658f24f83fc358f2458feb282fa3e846892b6a8a5881595b4c33d41fec78294092469426181fd6716703591aa19427fafaa2822c8d08915f2d256428c5a5595b48d30dad16444c11aa283c8515a90af91634942629862c60be91aa283c8a284f8a29163494262986ac89d82ac2ad5f235653fd5d)))
(br 60
(br 124
(br 97
(br 81
(pk 6 9 0x1ea2c656c8b0f51651f56d0a10b29fe1835b5873d5430a10d5b062de7f8a615b4ec56c55c14adeaca9d8ee3023fca115b1ed60c14adeaca534f561d35)
(pk 7 9 0x2da0e9295650529427a89e85b53d3d4b2a8616561c6f53b09d0a513ab388f8c3ace30ec082ab2258ada9a8b28f50f515f17d2da4b94aa188f8e909d2fab3a6a0f513656827a7f9ea50ad21b82c455d6d0e91627faca0872b4f50cb08b1622a8749670b133ddb027c9d1d256825d812c5574d449))
(pk 6 9 0x59428d350cb0b2ac62cac39765289a8529350afaca4d56701fd6558c51962659fe32227c2da1fd8d09f16d5a454d5f11ccb04fa6a1875b5631650af94a2762be3195ab6a861da0fe52a7a0a561ca32ecf5))
(br 69
(br 154
(br 195
(pk 7 11 0x2a673a260e744cbf13b2265d8b28aea760a1695db019d7b56d67c551bf3366cd670a10a16a4e919f05dace37ab2859da95753b0cf9622fa372cd8cf8e6b3ada12aae1670f514289aa605711c1eb008ab95d23e56c571bd3b28cc3)
(pk 7 12 0x6f55730c2e856d6d0aca2615916d094c355dbd2c4332ad95a1812849d9590508569daac8c885fcc34edab55c3fabe1fe1d56fd570bb1860cb3fc2daab986b3865a262264ec034b2261aae5356d75427652913694aeb5609dacea182ced984a2861676acc34ed576f57d))
(br 174
(pk 6 9 0x1132fc2da569861fe5643fd5f5943a46155919e08d28ced2260898d2564a10226be8d214d2ca34ab25089208d1bc11adeab23b4a330cc5)
(pk 7 11 0x18631439c2b2529865b4f5030ca13d405ed596956530cc50b62ca1ea5d87398a3f88acc82b661ab219e30ca50cf03f9ceac9ea14a0c3295a50cf0b114a5d82846f0a1564c31149b0c313f4ec2d2ad8738a6986c3867873a263face0cf3d42b6519868fada0c328c295d50c39461ce89828cc36954d31585)))
(br 79
(br 97
(pk 7 11 0x56417d29445c3bee1a76b3b561762846fd9f07d14a74b0e9a82643aaca0cb0b38ee32dbf2b45640556a55d1a4a10ae942034b56e18de8a1b3ec3ace09db86beada565574d44904e8b214a2b62b6bdace6582958750c2942ca9d8378264c188e35ace0bb2941f4991dd874d4a3)
(pk 6 9 0x594c2854c7f4d45185f5350f528cad11307f83fa26d5a6a0d58aa9a9422ca2dac28226b38aa18144c5083493a56a6a589960c3a867383f83199e0a150ce73d42764dccf44cbb))
(pk 6 9 0x1626584d4ad13509b2c4cb09b9625da262b202ab0e589594d41594d4508678aca6a52aae1b82be0a16957b564c5159066caf8aa588285c11bf6755955d35124c3))))
(br 104
(pk 6 11 0x14605f8b11fce744c2b62ace702b5135eccb3fd35019f5fd3509ab2e659622fce70f92942ac4ec559ce16210e16273a26659fea2851857d6d2ecf5)
(br 124
(pk 7 12 0x738514731469d85189d83a56339d450399463b4f50a1afa3d45b41895b58728c163146cfb0ea2a765297603fdad5a4f5060ca315f0624518e27fad29e9ea169684a989e8ab94227a73afaa2a860e7142c282fa589ce1da9d93d5141873b437ada2be15f5b43fd6950c2beb482be27ad27f9429e9ea4d83229d8be8458b68e25f81163e9ce4ecb167d570b117f0b161d675141673fca111f06f2843d44d82f84767c7d61ca34d4c3)
(br 69
(br 97
(br 81
(pk 6 9 0x336a18b24d4f51962b211a9a8a19353d41649a9ef17e65aa60c557447c3d415ca161d350a102daad8dec3a6a4d8ad81ea2f6a291a508de13252854c26d5b61d356153b)
(br 36
(pk 7 10 0x4c8ac87fb3e7a8628b11da159674162be825ab2cf91a2b21361422c48d5f4450bf2b217d2b2509362b22b2468468995f4c55754507aace191514aca3e1963d450af60cf86b2c4a126c1a45098ac28142f295757c0695642fa46a8a5090e0e715930e29abe8d2508c397d0de99d6446457d2344ca8a89859ce71961811546b5592846f4be82ce7386967d6d15f565571b115316d55c5b46156766d8719d1420b7b3eab8615bf59d7f5f5452c535)
(pk 7 11 0x4d8de3229a89909a9325f82a85f4a1164c28d99870690c2acec3b360b7b3eab8c396f59d7d06156761d534d4b101a5131bc1a559050afa5642be3497e2b20471f44dada58a6a2762fa0c8b9abea3eb682b21a4452849b0beab214a4c98a06b17d2b2508d219d2648d0bf16766d6d08d2b204b32e348995f4c55741645083486dd570abb7e1916fc6fda1285675fd7d0692fa2a6898a98b6aae2da30ab3b3611f2ce6c57f5f4b161d3551425)))
(pk 6 10 0x4d42264c8a13fc21ced0ff2be04ed133fd4515916744d3539cb11350439da39d452265f829444d355145747a9ce143514ed2ec1d2348bf86944cc5))
(pk 6 9 0x2b44d44d9626585289aa265d83b4739761ea1629a8be8f50b14d59d0519fe54c3fc26a589ce89ace314cb1872ae2ae10e6589215926a2accb28c27615b32d9f51406b28d673d48930c9f))))))))
(br 115
(br 122
(br 98
(br 109
(br 118
(pk 6 8 0xb6b4a488ba82a658d75664915045e41c56046d18104d986c3a6aa6850c6656316367c911d51874ec63da555d6d1990a90ad505675d479)
(br 166
(pk 6 11 0xa928a08f13f14558c7b28426c5088716761430e36a6a3c8ba30a30a5084d5875140b34d413529c56c4d5a926dcd2e42da4d9672a44d5bd1e403fb9ab187970409b30d874d4a11b475)
(br 182
(pk 7 11 0x15b06d57c1d5a513b1451456e4b3b0eb189a861b3e0da4ec14ec78cca76d18cda6aab8275f519f0755e4172cf8bf89ab0e5653b09aaae186cf8eae68daaf8f20598f219f26d1f1b413f58d950d2b0ea2a7618f5142c65d856b7247d9f59d410a90a918527595056967274346ab9851e45d0e4856d830e6b82af830c9b1cd2a5c51e46d1cd0352a4ad1d569)
(pk 7 13 0x32a141285451790ba9a855d650ca84daca02e8dab2a8ac39420a10a17042b6704791d5650752a5690bab3e1575942f21651d5871b5357341594d4c3044c5d0d98da6f4795955713551448942165244a2a82048879044c5d1e5c15946d0752a569674ad))))
(br 137
(br 166
(pk 5 7 0x159022c6d1632458f5045d43a83c8ab868856952b38dec783446d56569)
(pk 7 13 0xa42d2b28f24d856d69152378b28285750ad9361222ae3cb66b2b0e40826a31e2a69a8ba5648b1b42b24584d46d2cc7908d0790ab9411e426c45b1e5646d5946541e45d16714240aea05d515352b4284285950d0a821692b2e791aa28142bcab69a93ace82cedf91a0a926d5b16531e312136c7b46ab855dc10abb122b46f0e793aacad22ce56c56c5a40ad0f2205c126c6d58d8f5056d))
(pk 7 12 0x15322c204a105689d54c50cbb04595a08b5a4a908126a4e9862c6087204ad1632a43b421ca92ec26a5684d54d28429ab486ac25d871b5351da5481da5059f1b4ab902618b48534abad237855d9d1412aeb69022f60da6e5874d4b31e5670284c36fc55c57cab98631ea1b9a27e27eb490e1421a2b48ba8baad2438cb8c1b3e09d8dac28d15a56d2745d430655cc35b45fc9d9660ed29a14d5fd5730d3714d1cd5b44fc2cd6d615691e559)))
(br 104
(pk 7 10 0x4393a0992740feb391a1feb480f44e8ea6d95211a07359c9d15613527423431a4d47f2756744c50c1fc644a953402f8863fb0e23e538da07f27c14eb69320cfaf29a8a1853ac6b68ea4e9b65c82047093a0a9534276548da23e2a430ea2a6a4e9b608d63454cabb0e067b1eb198d0c3b1abd825c8d2a42ce695874d54544cb3)
(br 92
(br 109
(br 84
(br 58
(pk 7 11 0x5e5351790c323ecfada27a0a1aaeb68f2d286055f1894f4a10a6a3e061dbd4d54d11f0b355d6d1e42c6cf98905f07920cc327a50b2217908fb12e6856b2216367c2b61b84d82bb827346d30c2be23eadbea568f2b681846d0b19d51b43aa36ada3ca9a31209d284c34f569)
(pk 6 10 0x2d22284d47911f2c6e6ada2f25a46456d05b4794d56713515f5d4c889a8f232a9e9424e820c47ad23a2322b68f2568bc8450792b481026cc308716755cad15f33e13559d4d15f5d46d1e4ed))
(br 77
(br 78
(pk 6 10 0xce0631b46f1ab21c0fed6812dad1b42b6bca6a0432b6c48c490e2e94231e1fc5b54516d614191157734795b4312b494516319f2d211f56dcd1e56d6b45b5851b433eaf8bc8ab95b5b5914d475)
(br 60
(pk 7 11 0x15b15b0895b53b0c89696f44d5d509aada76830e9a8aaa68ea1221229a95a2be1669f87055f2da11356c3fa6ac3826a508ada3e3a8898fed58538a1a3e35a57c53423ec78bcb06b6a7e1c157cb688f8bcab69ab0ee181c11d59f284598594afb522f2ada6a18606cd9f56cc347c19cb35b5ab10c3b4b283b5c1534a185994308f2863826b5796cd6d58c6d)
(pk 6 10 0x54dab028647dc311f6ad8919c54ce58e0b622ab0e0c495f23c534a16acadac62da0a16157511f6ac50c0ea3f8a1a3ec38ce14223eb68b32869f8768a102c9da3f8a758c91)))
(pk 7 10 0xa0ada28ab28dae0855cadada13e56d5f16d059d8d18474ccf9dac893a0795b4285650a10a70ae3c91e1761663c85388f8a72cc75245874d447c1864e8338da5d93518c204b1813e58c815b49a8f213e05b4d4551430a1ada76855c50a6aa68f23a806a4193e0a127ccfaea0794d48985d827d6d4ed4361c0b24c8508b6af253ac63684f8399430a758d890a715b44d9f2747f)))
(br 97
(br 84
(pk 7 10 0x9a81427fad21b8768322cdb869a85d4ed2dad984b8f6368c88c883b27415a4086446d3b57521c1d451455cb3ab61b857c225831d459c8d0b48f214259c690b1b062c66c55f7546d3fc15f50c7916d234ed4f41feb48ab89aa7659832eb4aa60ae205570c38ff4f55b28415728a21b1a2b65d54d59d13)
(pk 6 9 0x6f0b20ae1872d2a99570b3a6aa293a898234370cb91f58c07523c9b0ae7f859dab08facec3a6a368f210e2ca37ab685684a15926a1d49b1753b42b24d8b395710c2f64d49715c504755b46d1e481))
(pk 7 10 0x4094258c558599632ec26a1420a163d6326d13244156a18478174552851304d9564084d45d16d167534ac8d214159c811671672048d2cc7909d91a2764e83840fe4ea6a8989a85b47f1574d4792044d42043569a93e8995209d03c95246ad216d1e44e8e15045959c15223455c4d545275130488aa2740b6348ab234792cccb)))
(br 112
(pk 7 11 0x59c6b13524459c9e85ec6b1f479113058cb344c912b44d45b4811352cc1672755314144cad0b1ad218d0b35b42c61fad27fa7a08b55c59cff44ca932c56c26ac384a10235831a9a831aa6a6a248fa1674d41ad15c57d4d58d591b47913513544cac95a13d3e415f1e56d2045141422cc8d1b42aeb6902ac88980ae21d7f5655f1596953527456ca685a53d55c4f54501b479226b69020508da3c81b55b44d352a4c3)
(pk 7 11 0x17526a0c3515410cb09a9766d9222ce30c33c56d9f16755dbd059d6d6b5750186cfb1aaf850cbb14330c32c61865a7e1862ae634cf815675b432c618658c321c186b38afa865daea7c8bc8bdab215b2f6186ce93ac8850d6d16d59e054d479021c5b2b427a46866d5b0870a1a7a4d84a29a2a615b47cf95d450d3d1b47930ca9)))))
(br 118
(br 98
(br 97
(br 84
(pk 6 10 0x1f42fc8b1455d40a6b1858d750b6a766d92206857f58de52eaa2a821ab36cb38136b6823a766d967094574029972ea936ba9671433662cec0afa0b95753b1b479)
(pk 7 11 0x1595745b57d06d836cb90949b09a93617d5645753522c37ab690256aae0a2902748409720f2034b52ae837abe8d217d6a57558c2febe975176a29020813a45d8be8aea7615b2760ce56d6367cdb1e4b926c6d13b07556301bc2b61d1f36c5d9362ba175175734794d45d4ae8514e92b29a91616d6242ea3cb4e4095a05655d3a48d2cc91))
(br 92
(pk 7 10 0x58c46850cac93e28627e58ca7040ac64d90e5d858c4ec26d635748136c3a41d21955d69458c5d8ea9b6a092208701fc750dab19362a61457942ed6758c2feb18514692053b504db2a416758c8115926c102a185482a4871752049b58cbb00c6205874ec18c0dabe886b194e16d0911cc54dab4ec694306ae922152ab8be9750635746d58c9b36c79)
(pk 7 9 0x1635f45f59f0b1a82ba9021d217f58d41244282ba9521450d2af2ae8b1834ababe90217b60ca91590beaf2ae8565bd5b4790ac8da574b684d4ae8ae9667485386f56d6e437ab695d1e4db61c5b4a28c196d0b1afe61d4536d412453b)))
(br 92
(br 154
(pk 7 11 0x67c36c59c2f259cc33fc2f259cc304395b30cdb4ec796ac5646046ac3ab9a3caea1534ecb684ece90a29865f91a1572b6a2856cbf18115b0c08f2afaf26da76d2b0e2762442a4bf09128a04db02488ca6d8b08244d48da95aa296d36c5502b5672a6a2aea3660bb50cad09d8c384db3ea289d8b096747d8136c652740d5b1abca760ad59cac83865b5b361cdb50c1ab50d6d0b39521285349d09b1d4409222be2b6e69591b4c31e591)
(pk 7 11 0x1a510e1660e926cbd8754e9244c33fc21c2a4c31a53226d86d86d46d1024d81b547c6d30ca967c32c1672a42a53d1b4c35ed63056d8717e6196305fb0e08b8da5fac6468b1815770d872c64d9b62ce0871a5631415749d5b427440859c5d461d7d58c61d176b42f2b1863d6761dc11b5430b39b613d61cba98609b21c33e43a3e3426dac62c61869e8b188f9865f91a2c61a7366618b38d38adb1ee08c89a75e5635b5412a545))
(br 84
(pk 7 13 0xc08439226182fc8d0d5b3657c2fc251e40792b4c3006d6449b1e4c336c2cc47cc32fd3b1fe9a81364399e11a1a75d45d42fe58d1f04333d6711a16d59d412b48705e55b26c504ad36cc30a98b31d45b411ac888e16d644a0ace0ad1636448d47cc32fd45)
(pk 7 13 0x21c61832c33d431e430e33d43015c55234b32447f816d7346ac2da6d9361b8f2ab8154790656e45b44ece90b68cadcb0e04588f17615c678f22a810e2da6d8d24e86853b04522d8d19591244c34d44d41964d8c89863480e9195b930c5754116d06585b5b930c6f20419e2882ea678a22a86585d8dc9d215b26c1930c654d59124545))))
(br 98
(br 162
(br 78
(br 190
(br 177
(pk 6 10 0x10b17f19f2a4176bf8102fbb1e5fd8503a42e976cfaf210233ebc8c7885b3ec2ba6169361d21d73a58502e5b36a56705b48130c204e90dda7630ad9832db318542c284b4986cf86cc6363c877251f)
(pk 7 10 0x13526c11f1b425cb959c4d5576cc5fc0e62ecdb2b2ab8cb8e49970d9b3e5da6a11e06f70cbf0d997611636613c8770d9f47d6730c5fc65cdf814261b7e0cb1665cb2e9aace197332bf8bd85fc816649b55d130ccab261c1956649b074cb959d3555d43))
(br 160
(pk 6 7 0x8999d6cc32ec384db3ad08ba95b073d1361c2c6c397f36d5d65458c54c2dae088995b1bd6363c30e5089936d4d)
(br 180
(pk 7 11 0x8b30c6d85d0ae8c32848111311317432acbab2468ae8b3a9a2a60e11cc898ba1660d09023598610b4ed135ec63c42d3b58dcf1bc50c2a7009162c61136842042e9b6c382b6e0a26c79423665ec685630898db67d874ec9b0a1b0e66c2c69d8a1b7e14d30ca1b36ac86c56363d1f)
(pk 6 8 0x2c66d9322ce2ce63d6305d0aeb422c659d8f73c2da6746d4d5132341026d8548de845bc29a867535205750342ae9168985d49b039a6a26d13054d7526c25d1373481174a1))))
(br 72
(br 195
(pk 7 11 0x34e0db42c595a75741d22c4db534286226a98b48328ea6d93613b23c61858c11abcaa685856aea4d84d8fe378ce11a1a1235631b304aa985b58f0569d244c650c316244c8d69c5d4142a9a26226142a9b4e9a8ba963042c632b43683f857456aa68597e8982b8350ba913684162468b3a9a9a84a618de458408a114d16d1a9534b150455)
(pk 6 7 0x15d5fd590a687528459c59d7b22d7516532a2a63796d1675356315b2ce2ea6d86cd672b689859d9716563cae8ae868b1e16d63c59d7f36d4d58d41))
(br 84
(br 137
(pk 6 7 0x58c2eaca96d6e415b73575054d351755d284136408b38c7af6ba856b0e2a614d2b58f58d6901fdb359c5755b15b15b5b42ced0abac38a68c397f2ce6d8ba859d4d5b58f58d41)
(pk 7 10 0xa1afac382cc6f58cdb0bcafa0435f48114302195aa9863d692fab18a18a097d58dc75d49b02517d58c5f49aaea2fa0ba886458ea2fa4082b48b2fa9a97e26a0438de1169a8fa10e08637810cb1a82408dabe96204b96228253459d7d5d46d09b0a68bb58c4d57521cad36cc3))
(br 69
(br 137
(pk 7 9 0x5b5650b104098526c8d63c2f2b29b10aeaca199734ad285350c3ada2ca2b6b68705635358f50433ab295919f058ddd5b4810b1aca56b1eb48bf8d98d9afeab85385648d42d6317f05091ab3a6a3660d1235570b3b3e664c3a7614e0e4b1ec299942d632c57d)
(pk 7 12 0x1870c7830aeb9592b4632fd630a091f2765696630e2fa2dac78564810bf0bcafa31e0532057d614b167c2d08d087204bb58c33ca08b1aea17d20458c2055d235592cc9b0ceaa6162b28408734d8962468ba85d5cd2c4a14d40ceb66bfb9a5755917f17b09a95ae18bd834e8fa76e18358bb6cc7359c1625ed3515d0e90cd858b86d4ace9ab7a05dab24685881acb1284cf665570a109b2c41367497615d6942fd1747d635f4c3))
(br 177
(pk 6 11 0x8d0b1142a697d0d998f734366bf98f50436c2e44d962282332e6826d8f6150b0e909b17430ad9830a61b3e136c7b9a58a3ebeb922fa0c6102284432b66d8fe14211a2851f02faac91a2e85f821c435f48126cbb)
(pk 7 9 0x30cc2ab2bdafa22615b3a489af609f19f1624d9b63f84d8749865d86ccbea8208150444c4d9426d825caea827484f8be93619973459c2cebeb325092e588aac385a425d4159c2b654d870c32b6cba9a28216630d670c395318750c9b1865095a30e16244c284345876a5675f575))))))
(br 166
(br 137
(br 173
(pk 5 7 0x369b6cf8458cfb1e06d15d26c2ca36b1ed496736d63)
(br 63
(pk 6 9 0xdb0db58c356458ab833e6d936b1b96be93717d04d57527c2746ac34aea65acecd8b195d0abb56548b496365c9a859dab36d53)
(pk 7 12 0x22c06d26c06daba5c8da508f20db5749a9223a89a9620b3ad2bd84d49d17d1355fd5d6ac59c17b5f5ab5749aaea159036ace58d7d61458c58d0b05a5676acab8ab8598b48caaae4ebcabe8de2c655d5957413a1863cb569ab9234831eb4aa61675749a8abafa2fa2ba5a5531bd06f2d2aeace3425f5571e5ab0b3af617f55c5997d17b4d5ab2759d)))
(br 112
(pk 6 10 0x1857242c42c45367d7d15b5656322c06f58c8b32c59c58caeafa06d2c42756715f6053515b564c3058afa1851855f5633a424460c615631e4ceab209d4d46755915d30e6156359cb3)
(br 97
(br 172
(pk 6 9 0x1851b419b30646b7ace84d430ae683c88b284468dacf97b56c30a2849105d53568c57d631b42eabd8b48c2afab19660e60872842742fc4e9423d8ab95f5fda31a719757d6322c69)
(pk 7 10 0x33d6718761461c67d6707513a5483c82456761424415f26cadb823c8ea369b62ea0be93a5d55f67c2b6ab8152328796e467d7d59c56c25d871671672349d1b9122baabee1a6a1872a45a5750152488d2a098759c69cb397b0bf6142fec18debe85d8b29830b15055b36d63))
(pk 6 9 0x17557dc705d57d26cb306d17d03cafaac97616217d2ba3c8d2122615872cc0ba4395215d1b4ad8bf8614a718c2746142baafafe4d8bb1cc7f36d63))))
(br 190
(pk 7 12 0x1670d3acebd82ce9d8babb6bda860796cc29c22c0da36cb3886d58de9d83c859c6646d61c59c9d4ed43067ace39a09d21c59c8b76c1f44e85fc792ce678de9d86f43d0bf0735f50e6bead9b3e234b11b439a0dc84ab38fade8675b305cb9a6d861d678b46d1e41df67cdb1b31bf205672756d30d57)
(br 195
(br 137
(pk 6 10 0x5e57b10b15d07f5d4a11656c55309711613a1651b48d06846ad9b67dcd5749b02fc6191646822cc307f19b0e6b3637b861c322cc326c796fc57430d750675a75d43363682349142d5d67c30d7b2855b)
(pk 7 10 0xb38da2ce0ccabe36b3edfb8650c2b60da5891a1676cc1cd7d59f57c366cf86f5b959d9b1e55716d0790589671e56d30ce1067c8d0a12742a636acace8ad86e4735c90c3122b28f2ab8598c301e5576f5b959d6d068d5730c67c36c54ce924467cb69651e5cd5753b))
(pk 6 10 0xbf8bab3eac8bc85e4c09591e4564bc91a3685e4a12753b0a9af22feacaba05e55b1b59f0db0bf86db8219d5fd591b59955d6d)))))
(br 195
(pk 7 12 0x554ec910134b124444c9d8f25c82cd3b2fc0f206926cb909b0b3afa102dc82a8812848b5146d0570f22762eaca858a8a4582355f2260d2a2b1a23e322308bb07719d22c2c56515c0d2d099519d5154d1549130ce90b30898ca4587485488b6341064e88b05ec6d67cb3a9a1d21d22baaebe8674595c11b4674910359225f8408c685508b15c913a4124c081b46908b1249d2c4a130ce10a2a2612244dbf05984e89136d3b55cd1)
(br 190
(pk 6 10 0x15751444c57cab8ca7085145751359c654898b3a8abdaea1e559c1b67f81c2ce8da6181b4186459c28996d59d4d19d0674c31e5670b39816355f50c2c4162709861762cc1e43859d30d3b55dab)
(pk 7 11 0x22cc30bd9794ec30cbdab216d2fc33aac98117967c33a61af6509c2cc8172564e967d750c3061b3a588384c35b436c0d21b95d55b3a4c30c350cff14319d2cc2f22f2ae9d22f2ad9869db56022d6744c4ed7906755b5145ed5966417619556c1a54d30c911532b6898a985c89159d455d4e908996d6342867f9130b3a261664ed792dad593a2862ce7f9130871457534591))))))
(br 155
(br 122
(br 80
(br 102
(pk 7 8 0xbd8bdaca146ac8bd856c9b09b55d650ef1631656648d0a30cc936ab902ac98614629a57c15c15d4d07756ca930c186b4861abe382061ad2a691a548b27f8067936abb82b280811cc9b5942d2218a69521652eace98ad1abe04dab6a9859428d75204c33bcdb)
(br 98
(pk 6 8 0xc394606d28d5b1655a4db1590bd8da2260f26db7a568518ac83c94a618408cf94157cdb0ca9b64eaeace84085a47936c2a45046d7041b63685ecc32a6505756154d)
(pk 7 11 0x1590f22d215b0d6369b6a68ab84e8b18b1abe54ad2564302b18ce8da30255c3062a5e95a49d36d3d30c4f45ec40a260baa9a29ae08da06d1529e84a27a27a1524e86e282368f21024f43bc26cff1b43bc9d28cc30a90adb123bdad0550548ad9363a87a0615d454c7084fc6126d4102ecef1c2d6856cef615871b54d0a9b1213a7086558909d38434ab48604c3754752a53d36cb9)))
(br 85
(pk 6 9 0x4d8e66695315f2a630654c5b23c2a667829a3c8da15206d1ac9d384c30ed15323c60c3fd4d5ec30c2ea11a2d8e6cf8d987fb1abdabe66b3a046a7a67d5f0ff306518ac80a93353d6655f30c59436d6954d8b)
(pk 7 10 0xad99a7f8ba9691363bc2d2a6828d750adaea5a49f091102b299a629b601b44591e5c9361da2e41da668fa5485a54d116056cdb1daa69526698a6182be549860c357cff0bb0d28da58ccc986ac83fc30d5f5ec30e549590c588b18361d7b0a34fcff5a54d0c51133662a618b5a563564cf06d19a14618a3694a2ae2d2b1ab261830c186d48da5c8d10c3334ff5948d)))
(br 80
(pk 7 9 0xc33061b66158106d82c4db384a31852ae61ab204d99e36d691655ec1fc36dab55d1313f17b2f217d26d5d09fb82ca98a3222945e45498ac08ce8b49b661c68cd6b021b6382708d5aae067b8252af689861cc315a7faca0afb325285987f8fa0af9362bebeaf6cc8384db575654f4cd)
(pk 7 10 0x45c7f82951706d87f58d5f1de9e86cd7b0c696630cff0b30bdafacc87faba9e91a6685bcc509f54c36c618b2ac6af8768459862fa1a530ced17d3145956357c332312caa7a0e1294acaca2b262aa6468ca865454986a688987083e56357d3d5941f2b19da2be36c1862b267a9a2fa226564c319e3b55d234c51a557)))
(br 160
(br 122
(br 80
(br 98
(pk 6 11 0xdb5d49106d9463161132eab2ad21b6a28de0cf63c2d2b298512e6d9363695a0a290261857d750b48ba515cf36c9d0c497928a368c396500f236986cf86a4db186a2ace0515b91b4c30db54d756154d)
(pk 7 11 0x2c608b3fc8d11307c8deb1818f6b56506b46f36d4558c6d2b40e793e16361c575346d013636b0e037ace3820dee7ad236b0ad693a6184d8ff05e41bd891a49b28a0b18d24d8b26d8c2822628c810f4790e10ad8c4ac64da260cf9c126d131466187782ac7f3842b677858c7f3846f0cf8f28f8704610c397515415f67c810ef384791fc9b36c6d534b9))
(br 85
(pk 7 11 0xed1431f256aea0cf28c8b061819ec7b7a5191615a2beb6aea3685958b1755b47916d0f1986408619c228a5b4d127457c3b44e80dab691a3847902caeaa1ace1722745d84e84d91239859d7550cdb0d10ba86d2b4431832868f946cf823e468e11b438429a1b4ad23e61946396122274e104889d344bb09b04d8a9854d3b70c5d8fe338da2762d21c28fb6e1c213b5b5430479c28f8b693b26c6d1e4b936d87)
(pk 7 12 0x1b61675b4245753e43fc274db34421c0a358d6d4ec44cff0a31452743b48108922636650d1f0ba9da10e28c810c22264e936369865c85b53b0a2a261463c85c83c8a329421c26d132046d30c0f228c6f06d1220556940fe598da4093610204b1b42da52851922028c3b1e4a51b5b916428c63c32b16087174514811b46f59c0f23689d0913b4392d58754a573c0de48834ac7ac6306695871e5b95b53b36cc5)))
(br 118
(br 157
(pk 7 10 0xcb58c28dd51832bec686581526dabec6811f4fd8356c31eeaac651b4a051ac6c1828d8f75418730d671a560c5f42e4c3306cf82e5832da5182a58317d09b1e41b4e167cbf574c50386bcab617eb398616d56c2edb3059d793855361c5e45f57f2ce30e63d6d0811520bcab6369c20bcb0e63d5b5b4bf58d45)
(pk 7 12 0x28c61ada03fac65f97210e28c38448ac61361227cada528574910a304096730c9158cc519b17559c2a646cab63c2047093aa2816c36ccf17e31407caea43b0636c1a503a8f2548de1526281d55d286bab0651986b682ce599b6045ab615621c4e84bb8622d6766cc35151f))
(br 162
(br 80
(br 84
(pk 6 7 0xb1aea17554c5d5132042746cd750ea0b3a3eba9026185e45d5a15f42fab1830d5315318f58db35d48115306f58c2c6cf93614d63d13174db)
(pk 7 11 0x23463c186dcace3666e4a9aeaa6b0a06f1c91a4db57428c59c2fa9d8de15d5fc4ec59d1f5f42ce8faea40986102102c78408b216330e9d8c28ad9531c158c8163c9b0574690b3a9a037afe59dc95f48130d1f36c9d030e6d98618759436d7944d5b0d998618f366e7a26b38b49750db31ec3aa608db3ab497915b0d49862a636661b0eb3b0aa6858d655745bc0a347cc3030e6da3e61b66b3830c6d92e036ddd5e5992c5635f46d))
(pk 7 10 0x1468f8b1832d6328c47ce915b196898ad8c396367c8f962858588588da0be8da58a7611a2a44ec4393a65866d6f0e188767d5b0e185296228d1759d1f30c59c2c46d09104e8b24c8b38be9521364e90265856dc31672b6cc8c797f58c44c33eb19c356d874ecdb05fd5b44c036962ceab60ae8da70aa6c3861d5d1a716763d6d0ad8da2b66d8cfa1626ac62ce1b661d5b47cbf))
(pk 7 10 0xb3856c9105a56d60c6d38413a658c3917052b3eada3e0b38dcab661996b18bf96307f59d1325c03c9b6b4b4a2cec295d06f0db152488e0b1e2be382c7b3e1860c7b4a70b82b4ac62ea0db2443fac636658d670e4ac6c78ca87057f58c58c574e159d690baace1670db58dc163d9f44ca1))))
(br 175
(br 118
(pk 7 10 0xc35f466ac654830dd50ac98615930d7d574c5061ada9a82d8598c355c166468ea9861ab30ca9861bce0c32a6abb32ae98a01c2c681a58d1b57961d5302e57956cc34d53b0124c32b44d49d0ab94a6685d44d53b2da5c836c7f2740f2b699a2c8a98c359ccb)
(pk 7 11 0x5647515930ccb0a99560893e57d070ad25f4755940abadabc996163204a10659f29e94a1c21636acc302d23d8da7081b45955d36c730369635740b4ab2e2b822ca58cacaba348acab6619426282842cc61cad9869d9d20914ec54cbf9420c3048bb6a9a76c384ec284c31948b3842ba708a682aece986ac942061d5754cdb04e8d217967d5b30d3b31535))
(br 98
(br 162
(br 109
(pk 6 8 0x1761c22a45d13ac385f46d2dab181228d8be8349024e9868f8ae830cad113174a90bf93b04363d630708ba1536fd5946c6d0b7a1604342c58c2c685afa618d209b44c42c5f53b30c81274a1)
(pk 7 10 0xbe8a144c27645953036236b0a5b58f58c9b0c789b18754c23e33ec78da2056342c2cc2a61bd8722c2b41424099a1650a342d7d10b63c6d58d3b3842045f56f0b7ab2a98ac9630b2916b7a3e19511a4e8b18b1ace10b5f5871bc2c6be87043791a06f235590c3a16be8d22160cd235c10c3a16be858c6d08b27559284814ecc3))
(pk 6 9 0x15d1b4408c3a3e70a161531fc59c2042a63f822637902ae8da509c26d859d8716706859d124b1b0e5082ce37b061572047355970455c55d131575655d1a4c3))
(pk 7 10 0x14d0b682b996409861c25f5650c327a1862c685a3e09b30c47c564ab42c564e15947509d89dada4089d814240b0ea9a160a9a160da16654ca92ac5d10b028d3b1d48b20431e9d82dac7a3e8b867ca11f22a4134284652050b58ce116308fb3e5bd0b0cb0b796342d1f06d06749d2345909c2de58d0b1963aab216d58c58c284cb06b08947c42c21d3b117224a108932c8b1948130d45)))))))
(br 162
(br 160
(br 84
(br 98
(br 101
(br 115
(pk 6 9 0xa68a6aea4d8c309b5c40ce4b8ad8f64fc1fe4084daa6c982443289d93631859d972cc5fc59d9730d6336c07f6cd6704e97559d9308b2fe11d59c65d7f1975b58f58d13)
(pk 7 11 0x13f0de588b1845a360458b64094a19763c46d85193276bf936898ba815aba8de618b383fc37a9a2ea2c65d54d1630bf936a684a4099e32e1bcc344c0c310d6327e0218ca4d83798604d902568d209b20444c7b1759b36ca105716744c5d42a6cba266182647f08e84c8ca04e9424d8bae18f604d1bc19444c5d26c8136c97))
(br 79
(pk 6 9 0x29a26cdb19744c5f42ce619132b4052b0e51913674dd04395a0c35f421cad674974ec21c21c9b09b08717526c6c45364cdb01fdc318b22d6717932ead831e8589b056b1e6dab60ad63c14cdb59d9344ce7)
(br 211
(br 115
(pk 7 10 0xdd08e5d8b19861b311c3aad990b186b1830c8154d7505d15326c54c534b6ac61feb39660baac6be8cea9a61962061c8b56cc31a504d97656d7f58c30c13685ac6a997e1750ce91685aa616d61d5b08b067966c9ace0b388e678c9807b1a46f11d6765c16d63d9326c754408a99da1ba5d45356d63c8b58d13)
(pk 6 9 0xff0b3ac61da5351333c09a10b21cdd05d2fd630898a33b42fcc32b45f40ba4bace2fa0a325d6729428c176c3a267f822cbf0b161cc36753b061ca528c2ea618ba98728ca108b0ba9866c5532fd1f))
(pk 7 10 0x44c4fca30b90b921444ca99362fa226ce828d9b2e42a64b8a98cbac64e9363d854cb1b6613f66c54c9765c8736c16742c970bf2cc14d284db17526d5347c58c3b46ccdb2b41532fa08736d6963d9927ecea7602c4553fd6716909b61c2cd6744c6744daa62fa2fabc94d0beb8e7557558ce7))))
(br 110
(br 133
(pk 6 9 0x54c2b644c22d6764d9913b0a139d63021d6758c14ab389dac651830e9dace899762c60ab59c14ab3ac6518b184e839d8f58d6744ccb0b7852acea9839c534a559d6313b44cbf)
(pk 7 10 0x55851a3e13e28c1468f9626784d9631631362e208d1562f9427f9462c60a6ac6738b5b3abf863c63d635c56744ccb067a260bb19e8985f9cec58898a982b6d3ac65185da269d833d630c993f19758d713fc58c2c667ae21632fcbb294cb59c19e5186589d19d6455347d6d))
(br 118
(br 115
(pk 7 11 0x56cba82cd9158c1752c6478ba2264f86a14d2eada8ad15416318c1bc7b17420c9f2741420ad14d54c11da758cb344ccf021d1f0438b947c9d59ca982ceada2645859da71752a66dac661811f2b5a70dc95ab18b1aea61808eb19662b62cc569868980d44d8c895a6181754d0a98ba27cad2e4db1132c62c65c9532fd6d)
(br 143
(pk 6 10 0x351750b3b223843516d11b534a52ac46c51854c9b2cc54cab33c15ae1834ee1b3e45856b3216d59d751752a630e2a6baada5184385355320cdb30c30ca98b39535b4bf)
(pk 7 10 0xc293acb8c88a9b0a2b61c1614590d54d2e42362154d0b314656858c89a3623430a4d90a06d9668d95acb99e1750baade4daa61b615a5982ad5328ce12fc156061a26c397eb685d8bc870b6a0aea26c3ada5f90a0cf070b6a153385852fc856c42c611636cc33844b843821cdb0e12cc58c36670b0e3a8de11321c28ce1214bf2b53b)))
(pk 6 8 0x54c9d859d6316b1f359d9d0294b11b6a9a3e0b3a2632847d671131b6b195a73b2e02e5c16156702153b32cdb0c30e70b347c66430db318f58c6f0c336cbf2b4e1))))
(br 72
(br 98
(br 95
(br 178
(pk 6 8 0x2d642c62d6f02b53f39c2762b9b623e61b6617f5ac3665b4ad61d130e718756c1b6429763522d6bf96d5bd63)
(pk 7 10 0x35461c30d9f02050b30d634ec14a2ea408a988116d51c8b30d1f030d5b58c26430cad05fcc356c85ac6409ce1aa0b3986ae8ba95d39db106aa7618609b2148139d630c451c2b630eb3986d98b7aa61b367c36cd9b0e16d59c186d3b0e2f256d7f58d3b0d9afe09fad223eb3b66d88204bb040976e9ac6738e628e28e4591b059d1f4fc47cc36cc1166b58711f46d530e703695a3553b58ce1))
(br 115
(br 137
(pk 7 9 0xbfab609f2745a48b59c162ad82c44eb325d56764c1daa9842d6706da16a98e62ce18626d5b595870b4b1634ebc82cccf5fc59c69d5b5b40cb63c2f25fccb54c6f17509b275a765c22c23ad082d2d884e84595abab5ac790213659421c5b58f32cdb42d63)
(pk 7 11 0xcb1b30ad3b4c327e0bb63c0cb2b48b6e56302b4816cca986885086895a3782b5676e5635d45d40e4b4ebab5a2ea59b1e2eaa394d0459950c332a658b4aca4095a58865d8704db262da9f9663260c631e85ac62760c7a1631ac69f9962ce3669f8c319703b8c65dac6b288f81fd9754c0cb1fc7555365d63197050936c3829acf9361326c4ba9b959d6342c6c42ea62d0b58d3f1ccdb))
(br 75
(br 137
(pk 6 8 0x4d856cff058d5b5fcdb21459c42c42cdb58ccb0cb9b60569fe0ad594db61d5b06da2e32e7fac67a8bf8b28ad8664b15945561d3b)
(pk 7 11 0xa558c102b19862a63b4284c35d41863b56313b2169f823e618da05932c2b51f29432e369daba94615b61c4ed63056b26ba85989d91f30d672c4142a69470c986ab0eada760a39672ccf515b4ec9f1b316727e28d933ae29a2c60b32141b4b10b1265936b43aec98c7b66b3b0eb281bd5d14d13229a768b21862cc8132cdb))
(pk 7 13 0x9f946cd89f9631bdd95fc1b6ce86dbb2c3ad20b1b2e14765c9b1a42c6cb856936e49b95d41cf30ecbb3a0c353476aea2c82359d0e69daba8153735753b41bc27cbc91ace8b2cc8ba847d750de6187084e8de09f08f8e64e8de619b61ad2eab783b4470618ed22ccb1692ce70b361c269d8728d8500b2238de618a388f8c38cbb8658c6f22ca31871651871bc61d0b5ac76a262ca14d10a4fb0e13f28c58c9fb8635214d26dad61c6f36d5d))))
(br 106
(pk 6 11 0x2a64c454c1ccdb47c23e18b58c61b926d873a26ae85c8bf3e42ac8986891f2fc8d01f2379426185596214707323627639c8b2ad53028e46916509865f9c20ab3d40ad36cf561c8d81b6ad8b5ade5093b30cef)
(br 118
(pk 7 11 0xdb0db26c39c39cdb031e7c9ce6d936a6854c2ed6719e898db19133e2ce68459db90cb6b575167167614e7204ae95a036d53284cb13b30c1426d89d95a5c9de0c316732ca308f9cf2b48d8c294d1990832ccad046d5347c9d32cdb0b199630c22c6184595d32ca302cb0a19e574ad185534db284e1)
(pk 7 13 0xad073a9a0cf36c1a218645ace1a26da3e32e5e45757f0db5ac15336c8759ccb1910a98c336dcf08d8b361442c8f8dad997e0c32c65f9ce569c20a99b65685585d46d93a0d3ace3f9ce6581165588d204cf0f90e70f923567058c234b3204b133c0aa2e89d0a728e0a6aea7caf247c9b1931935d41747f2acdb2e428c274558a32e4d15b40b319336ce795a1624585886b46d2b56333c29a21cb105995a0b32c49d2accb384f5))))
(br 66
(br 98
(br 180
(br 177
(pk 7 10 0x1623fc6b4534b136ca1035aa695a31e989423787f89d9aa0ba2c44d8408a121cdb25c534708534db5942d659423a6d9aa1b670afe9d97e13116d5d432d670970b6baa2dad68da2eb1e1972ccff021d7f6b4b685fccb22635a2fdb376418f42d1304eb5ab3b6236a5b5752046c4594ad06b5c12ce2fe9d9028e83445fdc159d4d01748132d6d36ce7)
(br 137
(pk 6 9 0x17f15b61c63ca9827cd55ac8b19309d1627385c8204e7275b359c0bfb5a63ce727c65839c8108dafe61d656ccad18f18759428433aebb0ea9866c26d872856b0971461b331e739663264f87385d5b364ccb59d97)
(pk 7 11 0xdb1fe385676643fc25cdb1990db61ce11742e42c4ff02e9622764d9b628e1b34fc13e36886b38c386f0b3b669f9b6738738739365f9661ce11b22ce101cce712ec982b4e70d69424eb3218f6ccd882853b675870a146cdb0c58e64ec38439c7310b0c7996d98ebb1643b321ce1c2ce86d8598db39c7302fcdb3853b61d671b314d0a126cad5d553)))
(br 204
(br 12
(pk 7 12 0x13289858cff1530bf9932cecb88e6d966132518c29620ed58c265670136a994e1da2ce8e8e084daa6cb9664082cd5d264db0bc8ec99365d631530cf18f11d1dad3ac619d5e4aeaa6cb966898b139c18c4c8ba9362c628c731670d9953204e70858b122c21643ace2ba9dac6d389d95d087162a98a3384bf0bf058ce72fc2ed13204dd)
(br 24
(pk 7 13 0x8d0db0db1cc810732c59d044da5574ba81b6408ea9624b8ba81b4c28ba2bae4c022b61b644d67754a1675970cbaeab18595ad0cb185474b16c412e44cba835ad39ce23a25cdb2cc81076a261793b4db012e43bb2ae946508574db0aeaa689854ce715d12e6d966f38721362cc2851309728c5744b87097e35a3b43845fcceb9211365dd90ed7955d2848707094613615326c51ca3384bf23459)
(pk 6 9 0xb10538db16273836ce70db4ecbf1cc36c5882c4e702c9b65f8e6a982ce3fc4b93a4c85686d2c435a4d97e59839d5d1620ff764614d683fdad5749d0bf1ce8e8dd26513)))
(br 216
(br 24
(pk 7 11 0x2cc51814643a3a3a836cbf0474aeb2e599ce3480db575631465f9c208b39c2fc6d84daa62d613165d6344ca70a98e93b419cb38136d6b2659c4736c2cec291d0db0e917f65d63574e70399b611d1cc4d9ce5f966408658b2a9a23e2de32d85474b1)
(pk 7 9 0x47c61d8515d102b2858985025ace4f84382cc8136ccb0b11631ba4087fabab292e17554cbf0e91fe28ece89f83a49f93e0d24eacec285984b8595c127c2ca598ea33809f1a5853b48b1b4034ace4eaea2c636d5d1750dd0b327c2c4439962ea275ff59d85204e7))
(pk 7 13 0x1135b51b0d115339ca6aea14614627e146ba8de5081670b128c9f3d4166409966d856cf53fc1b610eb6a36a992e2ea73b2e2361532fd6d3842e25d4a117106d9eaba8518bfa7608b8ff5b4b13d5a7026c599026d9964b8768bfa765f865c5fd4d5b4b882056716d3457539d63))))
(br 112
(pk 7 13 0x33c5c863c8d9722ba2ce27599236659566d833cf50cf038ace36c36c3b49f4fccb2aca308d95a32c5346a9721aa51ce70569ea46c14714721c8b59cd505fcdb4ec63c8b236678588588ad36c0cbb3251caeb266d93a16936d1b32cab08f93615636c15b4eced22d870b69473551b2fd5306b4db16229a5c9ea0b132ce705e50b22c4ecdb1aa0ad4ec276568a136ced2fd63)
(br 119
(pk 5 7 0x2acf503b4bf26c1561426d9727ab0e15b3543b4cb46d53)
(br 133
(pk 7 11 0xbf54db114a19e2a65f8de8810c9b8219ea9b0a3095a2260a32056316304105288720421d3f2aca3171142899960c3963294a3052b2617159d633a42da52861ccc94ab3a265d826d53054c6d26c2646f0b3ac644c8139c66462d6d0e9614a52fcdd)
(pk 7 12 0x2747f813a589a26d82ea2e9b6040aceba89d2c4ab0c38d9ac658832c2ed6304e99618962e481532c62e9b65c8a984e9a258ad27382fc14a5f8c2409da17e17619e2ed8b44c156294bb0cb2741767a8568bb39d6359cdd067820c5d1932ea559b6b48659da09944c2fdc9058cdb2ea5cad26a858cbf05da26ce9ba4d83b4ad0bf15d354990cb2c42fc2fc2ccf53543226e9023086886896202b567344cf3743d4d55a48d)))))
(br 98
(br 180
(br 110
(pk 4 5 0x898cb14d073a2611f30d4d72481)
(br 143
(pk 6 9 0x438e108d97f6b4655751751461675d4518cc97ee9afa6186185d459d4d30d9b0a68a69c2618de16605d5f4186b395374c730a1056942348438619424099673830dd32fcdb)
(br 77
(pk 7 12 0x10e27604354c10b2fc32eb18dec7a2618f21c42c6f28ca136c5d433e22d1328415336c54d136742fa85aea409ce04b9421aa9d9b61423542a673d9d204e71cc0d2174db0409b64b86d82c68990e2e844cad204e732c06921ca318661c1865694d1bce1)
(pk 7 9 0xa330c3fc073204a136c97061aa631e54d1339c23440839c8122db10e71b6276186738e608136c73996b1836d671130bf58c204c30c30b1a2630cbf22ce7056b3a9d86d85f8619020e754c25c8136c7318f0c336ce12846f))))
(br 204
(pk 7 10 0x1751ea1b60e68f8b26888f844d7d2c62f211d1058559c590b3afa7a8d6847c5f4e7154d11131472d6ae867ccb59c5ac5ad852f222659d7d02c59674990e72ea11a0732ccd547c73436c5fb3a19d54d7520411f15339c5d5d436cd52841cecb86d8599aa8f865cce9b62341975d59d08b574d5284590c433a528ba9b626c8f84d810261ace0d9ace56cc35f51f2fc59c15333a2e9024d836d5d2ea16607330cbf59d1f39c0412049937419)
(pk 7 11 0x2d623e12e47d9d5fc2fc1ce36cd13542042058f5356d0618bf56c102c786d86e9ce74ac6be839c6751f34458ccb8738d22fe28458c8face40b5aba88f81d28f9320be9ea8985f4f536c8125c10261830d671ccbf061ab610238563070ac651c56c5f5631632fc19d6b5535d48122c0d2205850ff17d204dd05f96628e5f4102ba97d6cc3858730d1f59ce704f9ce1d270873847ce72fc0f55ac30d5b5f42cd677fc810c5b1)))
(br 133
(pk 7 12 0x1860b4b0ab399602fa615c159cb939c146b382c57d58c54d1f0b939cbf3a41ce749130e715447ca5059da758c294a32261468f8205632267397e17d284b18b18be90233a52ace0b6902cf85f4b15bc61417e8b858b0ebe8704c3902d9ace8f98622611367c0ce90e7f8a56159327c5a4056a26b3b821672c6beb32c886154d05f513674492c46746759904cb3a2385f4c88c28f94a16d63c59c285630b3b8264459d9d6657d0d48132cdd)
(br 112
(pk 7 12 0x23e574c30ad0ad30d9902c569019761dad5a46d674569867a870406f0f6b3b0a249626a84ec6d0f52764581fcad1aa1b61aa1126d9668f86746a9627a9a215a1ea51859822d1f1b4b130c28c5345acd10b319d344f52c419415347dd511f21c6115d2241fc54c21d6747d1d0d13d4db32cab0cb18619d3442c60d611e2dac5a8eb39666a9623a4e7)
(br 77
(pk 7 10 0x19d061913674dd19f07aa26449aa1750812b4ed1911ea6e8c20e72fc33a6e9021020c3204f509706f42ec02c79ce6a8618a69ba0bf674d50c4b17240db17575047cba865b3ad68b25887a87a913674dd005963ce76746f5852c43d48935569)
(pk 7 9 0x2b4ed05f4dd674cb05fca6a267386b4811bd2c4f53441bace86e97e17f39c6b4be9ea688738dd0ce9ba5f8588ce9ba68862e487381f22e9b65c813e558be97517d6759f2c4d10cf99d3d45f859c162be9fe439966ead20898ff06596261b3a6e8574893546442b65f85fa3e2267a9aa308344b11a10811c119658859ccb5359d3743d4d55a48d))))))))
(br 115
(br 78
(br 195
(br 97
(br 112
(pk 6 8 0xad8d8b1a2fa14915a458d6378234b316722c11e15245ace378598508508e2458284b3055c295f4664a122cad4d4b1)
(br 57
(pk 6 9 0x1c4264468ba84591e38afa16229a9a82c4b3234b90bb08b1ac27a3897e1674d44c840854d814d432a1d36cd7d4d5b11c4b13744d4408d996347c53447c9936cc5)
(pk 7 11 0x1ad226534ba8b18ba8bca9aadada2a60ad54d35058a6a6e81b65693609b0d38c2419b65c85348b0db20c46952768a98548dd5343164444c2aedf8abb365882aebe9ba0dd204990b31fe0d233258a6a2863426655708b0dd20407e899da9d80a5682d26eace55d4d1ac0a90b39fe459ea1160ad5f481374b12ec17d59ddb068567322a6ba62fa898bc85f88b8ce8c5665135f5a756d7b)))
(br 89
(br 98
(pk 7 11 0x2c62fe13b685636b419967458cb3b624084c86744b06f26c810d6ac659db109906d9ea0de4d902ccafe0e1abac084c92e5cafa0bf59c0db47c816b409f2b4db4fc36c73d670d504336d970db47c6f5a40a99630fc8126c17b0945a45d65c58da744c8d)
(pk 7 10 0xe10e15f4d11431521524d4b91691672c62ae0deb38d61524bba61c223481344f50549ea0a22daae97215d26cbf3b40a159d3511a30a0a11b11bd670a754d3544c5a4276359160de9e9c21691ac2c6cc85d8359b6b49620ce0bda76ae8a1ad2358bd96347ca126cd5))
(br 137
(pk 7 11 0x26a3584c93531426a264db04d4631742a69a8a98a9a6a409166294e1ea15b23c3d4a11d23a85084591a1ba1bc1bcad046afa0d6e694e4098a4d80c542d630bc972418ab8e66d81aa5889627626a8587e0b1af662902276ae829c859aa10b1bc9a98a488314811cc8b0a10104a75e407e4281f8baf098a0c54ec56cdb062856d8f3548b0dd18a408962b615b354a10399026287ecf8cd85088d0509aa37b860a770c7319b5ed5d26cbf)
(br 161
(pk 7 9 0x628ab1912ed3b0629020ee6d9362161b6c78c88bb26c83062cf52ac13627cdb2e413612e1424dafa27cdb31420c26dd32f634223e8e87493640976fb81023f8e12ac13b26c4f9b65c8204332b1ba627cdb314083174db07309aa764f84889f36c6b07498a23e8e858ce926c812ede1)
(br 169
(pk 6 8 0x31422c2c6628d3aba4d97e1c2085aba4d97e5583143f86287f174c89362161d22ba5c9364182e427cc565c2e50b1ccdb)
(pk 7 11 0x15b26c4d4bb0c50d38749b12049b040b4e534832fc29c5c842c9b2fc42c58afa0479365683550b0b972c316441d2858548b69da5c85c8205ad26cc51740e963c5345d26c1d28597e418cb818a5c936858e66d83550b10b11a0d8106859b61b65b4ad09b1d23fc2fc0f42fc9b3a4815ec19142ce908111a7682c4913540ee5c874936628ba31836cd8b1a68472c8582c50b36d4d08108142c42c40ad211a3b4204dd0813146d5f4732ed63))))))
(br 180
(br 110
(br 137
(pk 6 8 0xc7861ace33a33ac7af609f6c46a98aad82384098a18f58c6cc25ca108110e3face658ad8cdaf661b2e0a120427c21c812c4204c5018b58d7d2058f2fd0b)
(pk 7 10 0x15950c2c421c8d32c50cbb040ace3140ad21c58ac6659fe1161964086b0bb4f450c1cc8108133e284cb2c4102b197e4d84094719b366e0832c46ab20ca97ece9026285f8be96208150cad29ab185f456853446916143714815646b051d9d204bf0ccafa08a204ad046b2ace851c7d534b15ecc3))
(br 98
(br 143
(pk 6 9 0x4ed630cb63c58ccd8b695363d7513f01022eaea31ea6b9ab1ab2276362859530730ce936bd82f64db3a4696617d5343482059f1ccc32fc50c21c3984787b74d9f19f04715342c8164cdb)
(br 77
(pk 7 11 0x36217d7ed7b08164c36d530adafa5b414d0a95d45d25c6b45495ae68b69750e16c4385930b563063d7b44c64c15a3599339aaca760d69b171d7d15922635af0b1e4ed635fc1c2458bf9855ec6fc0f638637b7e1bf70d935fcb30ac97d0ae97d534c35ecbf059839ab2c99b6a3817ebda8e1762fe3625fa8ed9943040ab231e6d9f758d3f)
(br 66
(pk 7 11 0x22d8f56c65d670409972cc20433a1661ed9b59d9744d7b1b308b6c4a1a7e1b16144757958c59ca986d82b440996a985d821c8132c276d0af2b18c617554c27640ac63980f563c4736c5f96615956c65cd88ac8c99b6cd8d8b66b3858c2048b19704390223aced8b1e89bca1662fc0cab2eacace19359c1023dac6c7a2616767c50c59d9f70c1a4409971cc54c18c39a8e13e56b260971ec62c2fc732056336dcf)
(pk 7 11 0x4686d89d96744c81059ace166a39aa06930c14759cb311311363c8b2354d0c7863d9d6656706b45d1aac99b6cb859d4d58c0e644c8b0349b6035b16ce902b3b6202fdb351cb30534d99166180d21b8496fcb30534adace51cc32fc63ccb8ce97f575135ec1cc63c858569b65f8b39662fe65cc358c28e5980376fce12cc29ab38c2a8e6186197e0cea76216d9ace89af6059cb363d9709742d6373c6f))))
(br 106
(pk 7 12 0x538ad93689856d130ad9471bc9b5b4116898ce836d9f44c9142c2c6ac97601646b234f50f52860d61851142b4c789e84f5c31bc574615e5565471ad7b26ca1064d7f06cc6f5ed4726c2c6c78bd86b51c51d5d4f4e12cc1a2e9844cbf42c0859b689b3e51c0faac97604b9b6b18bb0c7af6358096d98971c156408b125b31bc114bf5ed472cc9b08706cd631bc22d590bfa76358c9864c64d9d136d98ac89f8ce9cd565b34ec8b51cb3384b1)
(br 122
(pk 7 11 0xa90e7816773d9d1b5591ac439860ad50c17651c591472a4cb1590acb2ed68b698b5f43b658c7045d53d51d6d022cf9152a39c2cf8be8dfa8e2fa33aa3b820b2acaf6619621472cc54821c851642a42a4ad30c5d42b47505495a0a39f22eaeab6835a4d8a92b54336cb907f962156162234b308d1975f456c36d6363c670db054966c78468db0debeba64b8a987084690a5d4b351c0a936d630b10a936d1367cd1)
(pk 5 6 0xc308351cdb2f6056ac68f83798617d17b51cc34f4e1)))))
(br 190
(br 177
(br 216
(pk 7 11 0x1863a4811131d24c810261a3e1522057511f2fc1965d4a91026d836c87132136409d2d98618204c327a438e90ad99611647cc32c4e10bb35e59c36c8f81bae0b225db1ea185f86358f2e47086159f185040b4eadb1e0e938440a3e6287f88d0899162ec659621962fc314e905699618b63cbf44c813750b)
(br 204
(pk 7 11 0x812ba6e8509da1421daea8ca1622ecf506d9ea19630cdd15b0a73742fd1f31432a1964c8bc99517470b660c52843148142c2ced3af656bb20b11026e84d8ca0dd2041024da165f81ba408621c2265d50e1039a3e1766e9021c20bb6548174df1314e909e8d4b2abd8b38c8b1ea18204c542d75)
(br 84
(pk 7 11 0xa186356770430c174bf0c515a6dbb21860ad8de375a759c4f4b6afe18a37430c374bf040afe42cdb0dd4f4ad76442c30c2ec3750b21d6704d8ba34e769b6a69756842c46d8569750ad36c13630d7b2fced0438bf2b43fd4d37591)
(br 228
(pk 7 13 0xed0ed1545d450c708a1b9aec9ea2862166e8345433d5a9040a160db3454315702ece96cd430b90813750b704534749c2c88bf868baa39a1ba1c27ab82ac86e88f865afe1dcc510b1c203484d902619426286e8ca9a2d08408d1644ad764374204c504085697ee0b227485ec7c9ba1672feae98aa6892050cb93e4688aa0811a2d498a10e14326cdb0619626e82fe5090e62a9a0813142fd913a431)
(pk 7 9 0xdd0bf3a42ea4d9430e95e4f914d15a6884088fa862b61d28f9c242c13074af213676874817e85b9ac89ba3681865f9ba11f78c575d51a2628bc9a11912b27086cd9f1790dd59da711f0873857f764ad04da861ba858162204dd26cbf0f8902629d217b1f2344dd0d0aba344c553449)))))
(br 204
(br 171
(br 97
(pk 7 12 0xad66c1b6cda8e2feadb863665fcbb1b335e27a15a1320c5204ad1acbf06e90289b7ebd86286e86e97e2c41629e8aa102234c51c44c826411c813742c4e12b46d0479623144f4314bf14314371422c3e53d3d4b11c45e49e82048719704399778d7f22c081162d9b7ebdab60b111c2c57b2ecad13d18a18a6e93209820459cbfbe21c2c895a1433742fee18bb3d43d450cdd645b117f2f60d99166e89a8b1385bf67449)
(pk 7 9 0x6d8375b32ec2b21ea3a4ac9169d8358db07d2ec27a7a865d8d474730314bf1ac18ac79764db66598598708ac91a628748ad04c8872b421c4d8bac797606d8b372d930ca98a2edaf4ed4302841fc204dd2c49b056902859960dd5b4bf0508dd2042046eb2a2b665d7f31513))
(pk 7 12 0x898cb847cbf0dd2c423e62b2a1ba9eb6618a42d1359c1d21bf65d5951c26c63c08126c490ee26aca95a43836d8f2ec1021024d98a89ab6c980c56159351c45c78c628df9fec7a861d21bf51cc3026cc517ec7a26ad8df85d8709bf47db30e293d1ac2ea548ce9ba19d234c52fc3d4b130c162858df995315131bf1662ec1d56fc6b30d4359d7b))
(br 186
(br 171
(pk 7 13 0x588cd8cbb164d8e686d9cd12e5c826ca926a50b6615266c14926c14726cbf16254bb6bd85fc5c88131535058b2e5ec043baaed9352f65cb36e98628bd8bd97665ca90085a91b1204c54d5b330c1a26298d0bda924da261352ec21c61a7a04098a4d85897b1b32ecc3654654635b11910736c459c1742cc21cc31cd9776db32e543)
(pk 6 7 0x2f664c66cc7a861d351c8989a88f97217289b26ad82a46c4813140e632a4098a9a8172284c54d51309e9a945c64418a9ab3a47d955ed67))
(br 216
(pk 6 11 0x176d989a845a1689ace0e951c3a42e4204c544d5b64c5743a6b3b821c12b591017f30d351d37056715a7a83a6e097f1130cda6a61bb6b39ba58844cc6a3a1766e889844c81374c53a557)
(br 84
(pk 6 11 0xbc84021e986081037af6769865f8b3832ebc9c56cc5d8c883b59126dc355c51c64465d8d55c1724dab6c99b656826d570ff59c5e45e59f0ed64459c2fc58aaee998650d4d)
(br 228
(pk 7 9 0x3d46a4dd15d1da2fc1a46e98a748a197b05ca6a0d2d498aa682b4ed06d95a3a436c2fd7b30c3d440a26ad89a82e50b44c26a1d2a1b523824d59155c64417e6194378c1d2d484d5bf645575ed671841c156d490205c10d55915d15d1543459117b2b6a4bb221650c5f8ae869314e90ed0e11431a4c553449)
(pk 7 11 0x13510b44d6702fd8f44c29ac8ace1da1c2154ad5657b10b1c20d1645c50ed5341c21a9d2ab8a18b3afe2262f25fd670c3062a2640821cc30dd205e31131755776403555d4317e0b31a42266e902629d21da0a117405ed5b26c26c8b44ca123450c2fcc31a4c553449)))))))
(br 110
(br 182
(pk 6 9 0x61861a261992042b4a92fc176a185fa260b21676042b599114664990ad11a40986df808d22cc355c2c8618bf47c63c63cb150dcd)
(pk 7 10 0x1962263fc32aa688fb6285b0a29a18d7142266550b0ce9869ab3e17674b0218111372c4ba16326362dea6ac2ace1421d25d8a688130c44c6197e0bf44c534c31130c2afe29a4688130d670dea6a17629a61b0209b50c2fd1309a8812b4c3665596fc1570e95fcb144c59c4098615916773d130b3a6a1362b29a9026195a23e56409b7058f535636557b))
(br 40
(pk 7 12 0x226125e134459c14d1c2268a6b7e166384ad59c36c23e2687095a59ac668a3a0b10b126c5642c4ad384c313533a5d4e49a27a88994308717e9a858c5682cd6703a95abaa6a6d9727681ea9a9b61c25588989b02fecfab689a6a2a617563d6316719515ab19b68597e16750c164768a19b6b19761cd3446fcc69574d4136b18920e16146156314326abab9223a17955cb185e5572c658936385992ccd5)
(br 50
(pk 7 11 0x54c2c4c3089ace162ba9a217e2865c8a19a219630ce105d81a5c12e4db0c33842fcd158d1d1671861966c430c33eb68c7b7a0750d56732ca92c42645e53504690a549721132a41b654ace10e0ea6d9721356342f2659756f4b1344f50690b193650826cdb5b416730c32cdb24535015a9aa26b38c285b5ad50c2dade8ad4d4db2e4ed)
(br 70
(pk 7 10 0x5cace1591342f658c0b26349159c4d534d10acaf21595ec991350a90b130ce10a90cb264d16740e16b5671f55e5b13d46c40c359cd897e549da0b193616312c1fa2645826c164bf244bb070a8e26a24828eb3a6ad8889889af2e98709630e166585017e378b21472fd992849b2ccd5)
(br 106
(pk 6 8 0x89a6a22626c44d0b22c2a659c664b39793d53509a89270813d5657b26a248228358f61596145d06f1622c8bd9791259926cb3)
(pk 7 10 0xb15e459c438459626182f29a9720e11523a8bc8bf95a9a9867a861411330c40af65693617567c5d49b03a83a2ce2ce31ababb622830cbf2ce2ce20411cb376cbc85256a6a16328e5c86355714d2ea2f64d44f56c0431a4ad1a75348718504388e0ea2c6309065689a82f5d4db30c59c04711422c3530cad11309b14722cc35ecbf2a4ed)))))))))
(br 66
(br 195
(br 98
(br 93
(pk 6 9 0x1670ad4fd6911a1671cc56a860d69367683184d811a4d87ed38e6408329690732845942eb720e60e6509326d84d83b8652447ec993a563)
(br 89
(pk 6 9 0x36d63048aba3a5bb06644358dad0ad18f47c54c1622866da3e9fbce3a618f36d1f0db1622c654c44c8b1b359c6f65c435a423e4d85a51f0d98ff65c4359c14e4584d454db365c4344c8d)
(br 109
(pk 7 11 0x54d7914d16d2047f1ad0b113eb384b84ec9b2056310c2c454c9f15b4ec670b194e39e50c59429c0e6219364c8ada76b18cad284f829d132c6b284f8aea1615a9d8a6856c8f0b926c26c7f19c0da4d85893e218ea1484d89da260e62764dac65fad20ad50c5751304db2e398a995d0408a193e4d95a2181fc4b0750cc15b42c7710c0fe0ee1fc4326c7358ca1)
(pk 7 12 0x1694ec2fd630d89521cc21636625aae1b91b915dc354c2c49d82b5d30ad6cc1429ab2ea988653a2609a886a984085cb4a374e9019ca12342844c9162a41ba3f8b4885885aa6326adb622b6366a9b2e2185487688b08b0ad142cc8b68a12a4436e42a6d983f963175690b4284b486e8aa06512c3622592e23c8b79c8144c9b))))
(br 95
(pk 7 10 0x4f4d89aa4d86a85697232213129cd526c0e66a9c20a104f49b22d313546ea16a985684d8a1354216a98142e1a6a2f6c7ab63385ed3b0ed1aaa98a9ab61311311422f9aa8591689820ce10898de22626c8137442c5b5310b3050916858de09b142859b66a82a49b0549ad26d7b3b563)
(br 93
(pk 6 9 0xba1724d4b10508ba0b2bae31840942749ba26a1671fe0a16cd3b4d4b30ed0589ea3f829cd542d630c78ba18f0b1b1ed987ab6a2e8be2c632a2e5910d527d3b50cdb)
(pk 7 11 0x28601acaeb9e76a264682a9692c415d54c3ea6a14d4d4469ea14347c0cebd9cb1ac9b2844ec3d418cad0b68a93d56936c06b44c8d08d3542a40d612240a26469ea599a209aaca6d82c48d0b694e50c27633858d6d29c7f0558a1644a904c8508ea10218b222d22c6a68c8858c295a56d17447c2c6b68fe399366d9ea0b48ab1692cc5d63c16613646a269a827a2a86154d0ab1f4912841368595d5a4db354b9))))
(br 180
(br 159
(pk 6 10 0xdb2da1aa1a247c18a7fa8e56af614735434459cbd9e31676fcc52b45fc3fc39aced8b661662f285862818a7f966cdaf6a182daddb4236662c6458f6544ecc586e85f9c21621b66287095a21698baa3e58f6c563)
(br 177
(br 139
(pk 6 11 0x19e2ec15ac7a2635a1a2316a1a9a15a0d165d4d5b4db3d412e0bb0b142ccba622164bada216166cb8971bd8f0a11361664b9b66a81025497e1520812a4bf2ecdd)
(pk 7 12 0x65c5b415a8eacad9811f64d675b46f42fc8d23a9db4218a2fc4eca68dd56431425c534c54741fe1fe409526e8ac9991930c55d5b319915b0c52edb322cad59c5d46cd8563d9519717e06ea169d865d9919736d5305d95a73c61442d7167db359c0c56cd655fc4c41bac888e93d32cad1310bb19732d671311971b332d671bc32eb38b89930d6bc65356732cb2b826285688eb0a7086d87258531444c59ca93750b63db1))
(br 186
(pk 6 8 0x1b67a832ddb09f42cc51b322d6717f0acb66a39430565b351c5fcb3a2645af62ca18ad6885836ddb10b63d535b410b2e4d547593)
(pk 7 10 0x63d5b05f9364ec08363ca1276899435ec35447451cc8b82162859b61b30ad63d5b44c0e17055d15b0e15fdc511d17f050b82c2aba6a8a98dfa8e62c51d7f6755964c216b386c58f56c59c136628f52b45fc3145fb1e2166cd6717f4ed135ec216b385b58f56c51cd986a8ad076d9d63c9dbce89af61ea16d3d45d83748121d671671671a27f82b55b63d130e0aba1ea28e42cdd7144746155d354384385b337e19759d8b0e15fd9d565936648b))))
(br 177
(br 110
(pk 5 8 0x2f6508bf0ad0c795a408284ad0c7a2659ca965444db132c1364082049b2840ed4f49b2a4bb)
(pk 7 10 0x17633d43040ace7085d8aca2629a29ab69b615a19e5b54d0bb05999e8991af485b4750ac96246af208d53431e469c2d89ea0b10b14f5431c20e16140497249b4f4a1025cb31951758f19f5648d3541424d817e27a4d8b24c9761311643826649b284b3199046b32508678db2442cc5f826ccf11c44c5e446ada659025682b81bdbd2042fc2ec4d99e56859d1308b2fc8d2a4ed))
(br 159
(pk 5 6 0x26d595ec5342fcd50f52b42b56d2cc0d9936c79ba1b619b36d750db1765ed8f35543)
(br 186
(pk 7 11 0x205670911b11a5350b3996204589a202c4a93454d3d42b4332344354344ad6545550c3b419e2a659cd3b2ace85f84899e7680aa59a266895a9a8a2048aceed9a731a0a95e4f505c53d50c9a9aa3322a6089b8a54c292b535043859a266785ec9b2fca93b4a1)
(br 204
(pk 7 10 0x276898c785d9baa1ab2bd85fca3ab22da3b5530ed04395a28651d7b565c3153362d4854d7f07f906a3ab6c983984d4bb3a43621623b57907a962c9996a986fcd891a0d12344b0768d1154ff0b10d11aa468e615a0bd97e4c9aa4d9660a132c1326a97e16215332cad4d41a27a8ed0bf374a944c8b)
(pk 6 9 0xbdb2a0d5235791790ff06891a5685989a9420d1234ad44d7b1841c256870942e48a9864ce159db10bc844c8d344f50bf04d97e509da16d54c32d13374a9)))))))
(br 72
(br 180
(br 106
(pk 7 10 0xbf16221618a4b91d0d115b216e4ada6d87081b4b136c44c315470d64d83a856cc536c6f0629b6858ce1624c42ec8581cca711327cc503698a588a9856ac615d3151326d590b19620d606d26cb10c7a165fa263791613117b564bb03998a13163d0b36c2162b55918b19b61cdb50d3f)
(br 98
(br 159
(pk 6 10 0xad2c451c7b5ec06fc6b5ecb13fc47c5fd4726d9b08d1676c436cac8408db2b49b0d8b3a1022f6a395a58b661b62b2bd83fcb32162ed6750c5d44ec13b2051f78cad18f53563)
(br 69
(pk 7 11 0x1132ea17e29a29aba81ccb132d630ad0b1234102b382b56704095aad8c3a3e5fb4214d6fc794df8a6856aea1297ea39862ca30e30e9d8a9a9ad082a48129ac7a263780e12a65fd991259d1930cab3af181028f986153204b2a260e685240962cb86886f59d1637346fcc5819de35fc8d205b31ad2ea2ba655855ecad0bd98659c63d6353559)
(pk 6 9 0xba859cdb5345d459d4d1bc31e898b10b12041f4ba94d36c44c15a50aea0db26c54d4d0bf11326c7f61c1c42b4a1276b18de2ba2fe165402c995ace8bf94d58c2857556467)))
(pk 5 7 0x6181acc36ccbf0ad1a20cb18f5b51305697216765ccb36d63063d632c42ea5356314d50cdb4fcf5)))
(br 200
(br 118
(pk 7 11 0x6a96d6b426c2046f614b908d2a41524d41b630d355356714d5b41362da56b322a56309a9720bb1661726da6a56aea2a832c61ab60c31146aab205e49b44c61ab6c3844c6ccc356c2b69a81352e4db6cd9354d750ad8b3102568166bd96d6b42344c56d614b908994254ac63383587488126c0e9114a14d41d24d85fce92ea9a88e18614e89996056967234bb35415a44c8d2a48b)
(br 106
(pk 7 11 0x9a9366795a1ea3c23d5351352a61b6b1b0a1720e1615634746141bce10cf18f286594c28aa06b2fce11b42ec6d86d833d431b6e6aea0cea26ad8baaa63388981bc6154c8b4d4ad1442ac50c9a9761432ac2b4bb08b1ad5904d84dac65ca262c60a722c096458ad58c830ada6a2b5132fc8d)
(br 122
(pk 7 11 0x28e16d1534d4db2e44d4d10a99722ea9a0d10db1522a69a972a68da0aa0e158ccf14256865854cc7ac61721660deb1a9a68a2602489d8d6599160bb63d63045a262c6b6831ade91658d531630635796f4b1aa614d58c22d130d56702046329c2ec772cccb2c48d)
(pk 7 10 0x6188994334450c06b22cc359c0fe5fac6708204b18595991631b4553a49b0bb1a22ca2b6709860ce94261859962345751650a15646b4ac9653a45ec50856d650635b35fd5364d75061aca068b26b2aa60c319336ce956d8719c2cc2c4c30b30a132c1d22281ad87194c3384234d122d35))))
(br 80
(pk 7 11 0x5f8c30ad8a69d2619c234267cf509f9720e615a0bb15a4d9d2bd9867684d4c31b60d217e46822cd3986568070ab69a9864586a56336d4d6b4286a6850d4d27c54c65d4d1352ca56986ba98a14e0ea2b4db0a68b1b3e1364d55d36cb9037a260c51ccdb2fcd5)
(br 70
(pk 7 11 0x1361fe6181ac8b0ff2cd6731430c2ac14e45859c8b58c8335410206b5a109415a9a962379166182ed3527e5998a5f86a82b6bd9861656c49b19c26a688c315459c59c34e9aab6bf8635792ce029d7b5b4c542d8f17910b1cc2fc5d54c15a688d50ad056b4e9a87f3156522d13)
(br 50
(pk 7 9 0x1726d850ca69b62f2604e93b430c50cb18399e726ca69b605749b2e49944c04f9da23a409365d86191f1651655e43b58126cb93a4c5013ea199f534b90a18a18baa68da93506730ce93b418670830dbf0c30c33848b4d41364d4b93b4ad00e66d9363381a4b3986a6850ca98ce2a658d4d42c2b63f844d5322da7315b9)
(pk 6 8 0xdb2cab194d31444c58cdb3543b42caec98a1b6a681cd63058da12e51315d2b61b6b197e6ab5a1632f6d497905ecc356c44d5d09f11d2056511f0db26d63314e9))))))
(br 195
(br 95
(pk 7 10 0x2345984188f9166184d9ba34e2cc1bad89161535d40bab1a264d84d80ded3af647c8b30cc50a11660a709daf63f9024582aca10ad234b90dd33e0dd2655d0375131660e2188508dd1748b2049b022ca126c22d7b17514d6451f30ced)
(br 109
(pk 7 12 0x5b54d05689a8ad1d4b9062c8815a65cb954c0fe5c8bb50c9f3d413e2ba143205752e41751d43130ca13b458c56ca9aea17208f136e6ac617d29a17d26c0310ec9b1d43d735690970812a64d85c84d85c89b18d635f46504789b204a11741424d83e81fca126d4327cc5)
(pk 7 10 0xba0711fe7a815a45942234ed30c54c7f8469660b196747c8d07fa7a1f49b30c3fc13d50c9b2ecdd05c57d2a667c9b16629a2eabe8b48abafa37eadaf66198a58811a7a9662da0ba508b116617515a2c44caf62d22d22842ea4b8c6408991749b31415a3b5532f606726c31476815a509dac89165ed5b30d13)))
(br 180
(br 110
(pk 6 11 0x26d13286042d8f3142e2cb9961b131456ab68982e96754c31e4ec0ba62a162760ad63d9d5ed136f48b05dace9f85d84b8ff05898a4099610b67c09b174c51964ba9a14321c2fc810bf32c285132b563)
(br 98
(br 80
(pk 6 8 0x1752ba0725d4bc82f637986be84fc13640aea1162264d8ba37b2a568619750c32fc58d13026dcd58cba8ea1b60ea2a68993621c764dc85f563706111754d)
(pk 7 12 0x1623884758f0cf9b6be8ba16247431eb3a9ab18bf9432c60bb21d674fc10e196116618fabe80ad36c6358c0e0afebeac609dafab190e61845822cc32c45d5135ec1b656889916658d20de4fc2c48e8e20438fabeaea3a850c0c6b1afa4385f49b0c7a264593f67463ca98332b1afae6821c69655751743d))
(pk 6 11 0xc31665f84fc5f4c7ac637a7a1752c434419d22ccb0618598c35d57d1f44fc8d2c4ff02346596259861856a2613132c5f4c32c5631bc0c3196b1a9a04fc9f534b91b434a65850d7d18b32ea69623e8ad36cf5)))
(br 190
(br 177
(br 110
(pk 5 8 0xb126c59cc509b2fc2fc29a2865688e438810a189b2b45d2ec1fe1756717e18a136204632c4cb)
(br 98
(pk 7 10 0x204c31750cf936658ba83692e61962186034936c783e0ba5c84d8bb09756d7f36c59c36669d7f23e5f84d81b310c6849b5fd5b30cdb28436c38859c1c46321c5d021dc96840bb21d670db30dd526430c174bf0bf85d21c0cb26d7f264db7641865f8bf9c10c297f26ccb36c32c4c86d2c5b11b117f286087162d899942dcd5d43d)
(pk 6 9 0x17630c5f885a7a05d11f2fce119426469c5d9861b132c0f54d17b1f432c1665d9fe186a691a588a68ad2866d9ea0c321c5f84f5a70f45fc36cb3b4ea68b3863cbb36c21c63cdb645430c303a93630cbf5eced)))
(br 186
(pk 7 10 0xcb9b60e9bb6a398632e32ee18ea8cbb3ad98c68b105f8b130c8b5ed6709b1972f619776cbdb361da0cd99662a6a07697e2c5db5edc30f51da362162ce98a1da8eb66618438439b616610e6d8628cf26dc30cd986bd8c59b304395ac797606bc8766ddb0c505d2b46f5f76cc4350d57)
(pk 7 11 0x249da02488e76b865682b43d3140fa234629865884d8b38a38a3afe628204c51470a3b3e28ebd84a1e85ec49234ed30cbf0e08c356c15a16227a3e8b39fe469660b109959cc500de388810f56705eced18aad97e5683b4ad0ed18a5f8b1124c322d99)))
(br 110
(pk 7 10 0xcb136a985f859d9732d13056c32d67065aceb8a262da0cb44d6704d962c9aa645b3206cd572ed434fc1361365f86556732c991950cb44c10e5da8610e0cb91665a26b395a0b388b32d1317e17e33c15359c6532c284898bac785d9da07b65cff53563)
(br 118
(pk 7 10 0x30d7b58c18637861a26061ac6bd97e1db0edb0affa6a21851d351471135ecbf037af60abbb69a851c6f5ee2d30c755d455c33c33c9b1869a963022ab62a6ba867843986b18ce0c085711417c26854c4504ae1902619165681026195a0c34f45fb320bf26431eb686191317b2fd8d06796608111cc31bcad58c8d)
(pk 6 8 0x618ca1fe44d75036d4d2e45681726d8344972c54d09926a1b6a68da3286184ca7a1970598de68ac689855859c5f32c29a4585e45e435674cb124b1234f5)))))))))
(br 110
(br 195
(br 102
(br 97
(pk 7 13 0x1423e418a234a145c2240c5234a127d6b08d09f5ac3e43f3fc5a41c142d135f417d2855b06ed7d4ec9d69c1dc2742749b09d42ca10ad83b936cc9ea13e2fcc55ac8113b23e06d2840518b2b22238d67a82f9421dc8126c16245889022d1f1841dc5294609f704508771248142cad0c0aba1ea7c86a4b4aba0275b155d0b3e567322a688f8408529424d8302459fe055d7d199594a31841163088a40828c89044acacc94a85812481314e9)
(br 85
(pk 7 12 0xb6859d6d3fc2ce03e902ce97b2342763d4b38fa0be509527f8748a115b011c8b1b40c223902569b14ec08e4081b44095a9d83fc8b10250b268594632226c022ad29d9020a107d6c53b22d0b54c65c2358f01ccad07331e3d449704810b593e5bc204a98fe0cbb3eb5a9210a9d9f236629433eb3b1e19f5a51f1710610205bf1cdb359d3b42d43)
(pk 7 12 0x59ca918a7f810a5195a85818a519fe15229a40829a5492e10623e1d25356328c812fc10650816d22d570a31d228565664812b50b2942ce382bea761130b48496741b41dc812b53b17104915a368535690924094285936040a3e1421fc4b05f42e8ee9d93e859460731fe18f19f226be8ad1145d13b14212a160b189e8531b118d8f050d6363c3f4ec1dc67c810a6902259428593608163c2b4ff056b1e31831ecca160c5594ff4fca325cb1)))
(br 84
(pk 7 11 0xff052a7644c50c276276276588ba2764c8de899360899329d826c6f02b92e52a161bf4ecff28cc513d0cfa8655851850c27ca359c29455a7a7ca7613d33e58cb10b144d17044c59ca3154a505720c4ec529568597615322c9d818a379165885189d86753b2c4c526c23e518a995608f9064e91b45c58cb381bd6347d0b294bf)
(br 78
(br 97
(br 158
(pk 6 8 0x5f4991f22d62fa5ad430fcf529217b1d356c5285081a46d2b50b5f46c4c0ad6ab87c82d27c97d42db1042d7d22cad0d52953b)
(br 88
(br 69
(pk 7 9 0x2ce5acd3850d6b52408d1811c16fd3511d6b3d41429a86cca9a6ac882fae0ba6216cf8ca9536458155c5a46442fa37ad20c8a6adfb02ce8df837a1617f1bc2cec2ad632259d5b4d5b14ec0dfba637e69d9f42d7d16716716775c9dafa1b159d9b4d51f)
(pk 6 10 0x13633a46a6a0f51354ecab09b0f50e227636956cf9f22fa534535910b58695b41b1332332b3a1637afaff8be8c88b5ad2ce8858b397d3229ab629d85349d8bea1619545c0ad1bd7d42d671cc5359147c81))
(pk 6 7 0x11a27c2846f022ca11bc1329d93e2389d8249325f83d48914d2a61356551f04cb0a2b6685354ec8b15323e2a6169655bf1696853b20591)))
(pk 7 11 0x9d9460d517d1fc468286be9a91435b5671c4f52ac3fc28d130e5867ca3165810a33fce931431442d3b023e40a16518ad885902216a99565283a54907cab62ac44c204a30e9362b1a169d9365f83a47302c59f3d54313e14a16211a51828cf9102529569d89e8286524f94f4604b12944d91345c1025882862043f2c49b15713e0c64184f5811810c09d24589f2159f061204a542cbb))
(pk 7 12 0x604524e950cab1431aa14a02951d1f233acea19569d83e5430a144d1705594210219359c1ed154e93e58116716d0a327d57081595992950b089889b363553b11345c22666c6aa7609b35489a2eb682049b0e92950b2fc28c17689a2e1464f814245a266a859ca33fcc5))))
(br 180
(br 78
(br 106
(pk 6 9 0xab064d0b26c2fc5743d8c2afe6184eac82fc15635b9ebda8e9d851c0da35af66182b2368389f26193613d5ac5ed5950cf5)
(br 97
(br 166
(pk 5 6 0x314704f90b3947204cb0692161952fa62846d9b1635f5c12051f)
(br 86
(pk 5 7 0xd2bd9023d40de4589d90250822c0a1704b15f46d17d05bdc15f51f20543)
(pk 7 11 0x47c1b359c2b42c0cb2059f26c1b1204c56542c459d6d0cb3141621672050b32d7b06297e1028982849b2c51b5f437aac89f0cb11f196196228b21ea4d8be8518858de9d8419965091617b5745ec0b122c5f28462b7a0452fc44a3e0bf0be8f82f9421421562fc5f0d4629964091a1a14ec2c59508f89e93b59d430b1a7610210258a3e85afa10227a316a1b621f20a19f25891f6657d71471)))
(br 88
(pk 7 10 0x14626d9d4ec19a46828dc5176389ea0ab5ec5d839a3e16f66c28eb6aa66580dece91a7aa2e1461025685580e2be9567a9a210233a67c204a366ccb3fc6f4668668cb17ecf81364b99a0285c32accd50c196cca2622823eccafa1fed88e208132c2051f5350b)
(pk 7 11 0xa318a0a920ccb1f204091a518408428689ea28629abd9424680a12048d28c59c23429af6a1b36668668152cf942152659fe09f3fc690c98b796728ccb17e28614232c830bea3ea686859d29a18f54c4518b6c4853348142c2fc2164fd9d1436c40496748d3d4cd3e4ab))))
(br 84
(br 103
(pk 6 10 0x23a3eace65a260c528c0ff19f26d9b28ccb0cd0cf8ba43a3e2ce1674ed4304d8ff32c21c6449b1bc55946de91628667c9e85d85099689a360b38ca8e89d91f6d447c226a99968d832c8b054d1363c9b6bd63)
(pk 7 12 0x19685a261133fc2267fb3e1963343d419b59ca3226659fecc9161fe0c53fd434fc27e66832cbf1bc32c4fc6597e13f32ccd20450c2fc284cd22c63d3f42c28c50c32c5d1434fccd3fcab1431434fc2867f8659436657d06292e11732d1b03497647c26c037b1eb1a16899964082fa559ea31459c9e9967fb622260cb0cb3d48d07f8f5235bd22c50d3f0f51968d89f828c19c62c8b2accd47c2eccb1759d163085ac666844cbb32c32cf5534b1))
(br 102
(br 159
(pk 5 7 0x31465c85a8611f22c1028594611f50c2b468862b2a5192e5887f90b0aca1605691608122c85594ff50cab)
(br 177
(pk 5 6 0x9b59408a5084d95a61826cb695a21663c2e865d650c347c81534b1)
(br 69
(pk 6 10 0x32c28c658df90b284350ab3d427c55855962bd8216509561432acb16dc0a391a5095604091a508448a10da4b962c98408bf040847c3fc3fc2967597234a12ac850309860810b12ca7f88f986e0a861020893fcb15b4ad)
(pk 7 12 0x6294314345cb58eba160b142c16b2cebeb3a3d4c316750ddb14314371411f2c5432b463c59cb588596d10cc316b50d9d70c50c2adc501fcb126c47cb2a86568558beb46366b588990a2fa44c595a32d616b2ca6191234659cb5a16ff82d6b2858a168983c6be96b3d42fa5ac4932cc305896b44c7f0509862ac6176d9d5ec2c42c4cb1061f25b459d432ad93))))
(pk 6 11 0x812ec21c46c21c9b65c022c17c5767c5d20ccf1565d9422da0a3234a11130872342a65186886891a41ac60a144d1b33cad04d8b18ba678d50cf204c5))))
(br 78
(br 177
(pk 7 11 0x50d5947c17e4c8a6ada32223ecca86458a683345f8e9b162865b45b57f6651755c8116f1575ac6c53b0d8a7640bc661830d5705d812e9e8e261b627a9f214d25c4ec8997e18a23e5f84bb323923220cb59c832a464478c40b920bf734a947d4d294035205b11d70e49423e475c9762c75c4bb3e0ad75daf55c2ceab8e0875c6f2c4316645c10c88de51902d881466cc6f16745c815351f30d0b)
(br 204
(br 171
(pk 7 11 0x22619b28d470a19f28b832c15a4b99a58844ccb0c504b25ce92950b028644a2e112b5b7e1c945c1f8eb8898deb5a1611a0cb42cb109e840b8247c25d6742c12eb3a86e28e202ce23ba6142248da58847ccb02f86f26ca101968f8a170d0b0d4336a1870dc15acf5204ad0ac88e3665ed5b1591b32fd1f197196a38628458bf2c56b264c3)
(pk 7 11 0x47c2ba8f986197286a4ad6051ccb1b347cc519d08132c6cd1f42cc31bf06199662825cb109732d0b44c1fe5882acff63c67437e559461fe1fe61a7a7aa86b3844d6b08595618a22e42c9744c2ec4f847ccb66c2ecf920d5b64c1fe30c2ac66ccb64c1623d4ff186a1ab210b25c42c2b5c50cd3a4ab19731ece832ca391f70c47cbf69d5b0cd0cd2c42163e5e330c11342d9d32c0ff78d4333a7a91f59d7b))
(pk 7 11 0x2ae57430d136a42165acad867d3516f0c342d850bb10b06f30d57705672c5b10142e0a1622650cf530c061224409863484f8ac81a902619da08130c688619c1102858c8855cc31a218670440a16d88925895a2160f950c20452a165d87f98a748668669f21968981767a822e7a99a7facea1826c8b1f24f456ca1a9219a59c408204a1acef19ea15d2cea383fdc30cea8e40ab66582fc59d813151f30d1b)))
(br 84
(pk 7 11 0x33c558bb1b10d125cb150c59c2c5b10ed2b4a305599a0ab0ab3fc3345d9eab3a8619633456c51c4d8ff64ca3042c5d05699a7f8334ff3d56710b0cf216cfaaea1916cc80ab56cff3340bb21c1ea669feb3a868d87f87f8658d223e32d990ff0a333c3b428ccf50cad0d2b3e50db147414620ccb05f9768b859ccb33cf909e8cb2c4065aae9eb8656833c39a3461062fdcd6459f2951f04184b94ab3867832c972959155d4d42d63)
(br 141
(pk 7 9 0x8912415661b320c32254d067cc31241562ca50986cc819ec78d16454d5ec19e2b661a2e08b15b3d465986a381623eb3ab693622e0ff0dd9fec7aca0508d67face5585591f30d4304b86d30c186508b122c13667825c3111f3a41c1674a1124c3204c5)
(br 177
(pk 7 12 0x40a161990a37050b33c1028580ce24902a680ce408abb327494a16542c50c3fd0b2da4595a61885856b320a33fc23ea68c786927631e2051f6c50b2c445c8f8062892408a545d1f044a2eaba162de18a859d26192e0a685186240a161960408627494a116196408184815b4ad30cbf)
(br 69
(pk 7 10 0xb5830ace51c8d0cf314a10bf08d05f3d4ab2042165082359f50c3fc2ce55dd742c284e68da4b96206b30c1427f8c350c0351b4b123e0451b4294612850b0c7a860518ba4488590214a045204c31859d5b4ad0cf16b30c0a13fcab15730d430a50a52b42b51f06183087f2ac4504088a5294285821661942142051a16ab98652b4a314e9)
(pk 7 11 0x366b38a4ad62d628619732ca1b5eb3bb60cb59c42cb68b395ab58234674f559d4370c0bf42d670678adb82b28b395b42c51c2844b86582348328451dc35ad6730d9d0230ff0a129478c11a7facac7956a1af621632c33c8308d28e15963d432ad93))))))))
(br 102
(br 97
(br 64
(pk 6 10 0x4528428c645871475ec9d1472b53b14d01d4496749d05e451d6d535b9028ebe850b9e4e892ce8b26585184d175065b862b458d4d5f56d18a2da19638205651773c4d674e12b4336b385b51761c2da2851758d4d22d1f)
(pk 7 10 0x2b6bf8cb15b2de07088a36b721aa0d61b42488a4d85981a49d2f6778b25084e81b44558c0d22282ad0b14d3846d22d1f0674cb5b42244584493a0224d51649d28419c56996bd83491f5d54704588b8591a5870df88b26c2b63aeb5b0e5bc435945d47c9960a322458cb31bf0cfac68b8df8216b3b0e2eab1a2ebe874d5b51c8b47c4b))
(br 106
(pk 6 8 0x8583d9de44c136558e12cc2a609f916d1ad6ae854d5d061c8b050a1689b3a2e90ab28216c3aa631e89856461d6b5ec2241421ec9b4fd472cd3b)
(pk 7 13 0x13b136bd82cc4509f8b2659020813629d82a44586589b17c5d09d850acac3902a9a1611f2aca984d89d8215bf04d886c7aa655b0e28e15a598a3b3e1660a102158f26c2153b28c8142c21413b215530fc67c14642a76c7956c391628e28ea689d88f84db66a39669f8c7863c854ec0812156523e8b8b29b11910a90a92051f5350b58ce1)))
(br 106
(br 157
(pk 7 11 0xb582ecc536d630c51870ad63c8b44c22c1420d24d916a3826d6336cc3026c859169e89faba51c0b1216b191322c28e39851ca126cb317458c1628e98a3bcdb2142cc2b6bf98604781a5c122c674bf8bfb364daf661a8e17b2ac44d0b12c16b58c9b0ab1cc21d1302257b26cb31740911cc4fc31ebfac64398a13f1ccef36c9d)
(pk 7 11 0xe122ca6877819c2f9de08b1911159d42c9b2742444e858c9d42c45c33a19d07e4e9622e89ea62859168981124e84ea8e4d8e12cc54c54c30d6b22c6d81c261a7a7c8162e08d10e1574c50c535a3443846891a17f564385a35759d0b1a161de6d842d135753d21565))
(br 98
(br 97
(pk 7 12 0x2a41b45f49d17d15256b3a1875aca3a9a1b62b2b7aca1620665a37059f51c204548548408548de248d68bdbce269162757f06b5475ec42cbeb0e28e0deae88117d2a48b0a3af628ebe93a2f60dec38a90810bda8e1ac491bd2f60bd8b6b3223a8ef389a458408bd8de4e95acea761022a6336b6a3610b5742b48115334a30285ab215b67d4722c5d4236439b65482454d0a91a451c6745357d5b4732751f)
(pk 7 12 0x2de245530c3a7689847c5d26c07b22c0496748b4eca3166216029c988c3aba2e88122d0b54c18f0de45a161b163c22d3b1eca3214e118727e27444c4e8ba09161c9f84882cc398de4e8d256846d5347c59426c4e88d840821cad1a49d1cd530ad2162c610b174876f446c91042c5d26c136859024ea265084edb30a38e6488409360c7936056a3a378e6c3876c8746d5302ec2ed1b594ad44c23a176534a159419c594d68c397f475d94ed63214db))
(pk 6 10 0x27623e06f1fd3b20445d8f0a713f47cdb0db16614759ccb6cc07f22c6f021a8e658408674457051f07f23e11e6d88f847c658de45986329521b60cb2042ce1d8d98a26daa613b20427622c81234a3214e1)))))))
(br 141
(br 102
(br 110
(br 189
(pk 7 13 0xa129218d2ad435945240d2634ab50c2865243e414726cf96054d30c204a494d0b3a9ac69567a8575470c3534c512445c116659fe3246787c8ff0234f508d594ff50c3fc1496548d50d8d2ac5b0631fe08eb7e3984fd5b3fca19562ca50c3d5490d887c9eaa6850cf55244930d8707fa7e16307fb3ac1acaa48ae861a9a0c3156186316eab02a69ea1fe23ac19630f91b12054d0ff4fd651255f)
(pk 5 8 0x1810605432b4c35b4f507fa92165235430ff0ff0ceb06afa9205590aafa861492867f850cff30cf51b58d))
(br 95
(br 166
(pk 7 10 0x1831130a50e08966298650b0208d2941567090a0d614a619420a990e2a62ccab26c0612a6c1956708b6c686a917026d5967c1aaac8e606a942d99665583541024d98a508be88d16503d88d184a509b314a11b4c35ec2cc408354850650d52158d0ab14e1595e4ce91adca920a759426d7532c5945d451cac98a294c314919d574d528491)
(pk 6 8 0x1592c6136618ac889b0e156e7860d9d6348d52413f026cc35d547244cb08d0ac83c94ace86a8a516d8d029c8d63423433ac6b1eb2863553354915251d))
(pk 6 10 0x2a46b5815d54d0c09560c2a6a922f218327c704c0956a68ae93f044d792caba82b61832b5791b5656054d2842ca308b298613e11d27c9b09f44c5b5257b)))
(br 174
(br 72
(pk 7 11 0x1b613661bc2508524b291a8e8508509630c694261851c215595e408b675592848d524d507f1bd59423ea682ccdb4fcc50ef1c20a9ab2458628ef36ca1355691312921b628447c5fb4e1fe9f86da3a6285c8d398a30a44ca10852ea27e62b3a2d636c98a3e76818d22ca165c11321444c618c52855f1de6d88982fd6b1b6988b585f836d8d30d6326250a920bf4c51f35541)
(br 78
(pk 7 12 0x2828f8a38a398a0ff52587037422c6930cc519618a17e30ac1996a386e808d30cbf124d55255f5ec11332cff0dd0c9314314a3854ced11337432454ced5d458c2267f9ba62a9a6586ea92af838595054cc547c0ed5d4750c90ff44c6d98a65b62a08fe0a985655f30cc91ba6286e818559d8313171cc90559fe6e90a043986648619ba0a6b02648619ba2b22266eb3aaf8474899b61b60db51c4914d564c325cc532c0c5204dd47d69)
(pk 6 8 0xbc8768ea2620db32444cdd32cc511d08998a18a65a9a524181535133757b0c90898fec289e865a266e889830cc9474474604b3a26a693f31569)))
(br 180
(br 78
(br 122
(pk 6 7 0x589867fa8605690e6186a8c319658a8e0f930c3fc6196208730c1963e4c32c5475f430c0a3b5a3898636832cb12a53d)
(pk 7 13 0x8981fcc90b1992af836c7f25c38410e61cc90872ce4b8368691593823997e61a3e143167565ad04398628e4b8c09790c36755f04386eabe2b25f9863482be6da263f844d5f1131fda5704a131436c709aa0c93fc32cc30989361c2c29aa9e836cc517e30a2a428e3f8bc96108714764c98b0a248548548a9b0a558a38b0b0a2a6d58feb390a10e0feaf82987325cc53251d))
(pk 7 11 0x36d95214e12fc6e42fc8532429a6782829e9967f81a5950cf1f51d37434a14259c6d30c1666d9fe0c959c2e4349428986486d8679ba07f1f4c932c3b0694fc1866d844ccf37421427c51c89b4a3e8a989b1fcc9474c50cb065a9a1470cb3fc710ff0a1afac488d125bd2c4f5))
(pk 6 9 0x488c30b947460476854c7f03face8e9966482e4ed2922d63b51f0ed0cb31461457cb1a3a3b59f1fc19e5285f8c299f284c505993f3fc31419ea98428c557dd544c0971d48747ced24541))))
(br 102
(br 155
(br 109
(pk 7 10 0x4d95f15f52455c548e128418a4286a8ac852b02a681ad61d4d38565285b32cc4f47781c2428b4a9a2d218ab29fe51bc618d2d2a685958d1695355f6ad830af93615d1eab88ba98d2ae2ea7a9522ca0b15a4b29ea6292e0c55d41c29e96218a15d3853d59410cd528563)
(pk 7 12 0xbd8768ae8d21da14a62d87284e10468c59c2b586a8355592849b18b60d5f0730731831c75251d5ec23ab285945ec9b1cd8357cab17b0509524182a54d011adaabe1422357b05349eb6a4685ed8329c91295490cead21696d57b0b10b48d24698a14d5a4e1594b30d581c2e994ee78b297165c7b14d169050b7e3bb4a0595695349765d83046a3a0e90c1b32ce91a585651650cb9ea2f2302cb987595835357b28cff))
(br 175
(pk 7 11 0x1630399423fcab0b194d2766a806d214ab6045c56308106ad71644b1a7aa1acab482ca1529e936a185c56336d5702accb1d24d82accb1cc1da3986588304ec8b3557142d6302842249b51cd513d0bd9aaa484ed7b019c9b525c351c1365ed8f60cab2ccbf04f8920e621cff032c735942ce4596950cab1a5042adaa18a68b694355c29a58ad262832c5ecab3fc63410ac6ada142c0a8658d6542cdd)
(br 180
(br 95
(pk 6 9 0x8509b3544383846aa3a21d3b0a91aa1aab88428d520c4ec5858f047d651420adacab190a4099251a160813840a126d4709da8e709661962ea62d1f0a1276bd89d86a9c20d551d7b1cc4eca360cab)
(br 110
(pk 6 9 0x13e1067f83148705493e2ca64a760a920c1ea468a901dcb127cc525cff28c59428c0a322d4d2c4c542c11f534a18920c91f214240a9a2b4a309b05187fa9ac1a1621602b48122c853fd43594ab)
(pk 7 11 0x51cab18357430e5182aca363c81051b0e136384384a32ad1d0a90b190a0a758d0b19b28e18f58c1025c90a85946abaea11f136408708418a326c1462ad1d714216518a15d423e28d8701b4e1284ab5346513d0732860ad25d6336c2e41a361ce12b466c0bca9a7095ac3902518204ad0a142c2041424fa160a695a519c2c18bd83fd7b5d5432ac8559426c1cca19561432ac2865597213b1cc25d6316550ca136cd5)))
(pk 7 10 0x6346d0b6a86ab8a494d2860ff6656516b0cc90abd8da558b28a48c095ab6827d5d3241652041dc9b165475c70c090a3258b0326e2b02b28605655753b42c18a0a615a2ba16b28b08ccacabd8181594855759316d085674594c0a9a29227620485575833fca3))))
(br 174
(br 72
(br 106
(pk 7 12 0xa736ce713708f9365cb8e0a4af247d1d0c50e71655a5590bf0ab47c1722d261cc536ce74741566d8af818a6dad269d1d0ab384e762c0b926cdb1590c536c3bc6344d9b65fad209f2ac7685c82aca13bc5a426c79314db5053b1cd8313d0db0db3b4e707b15f1426da6e1ce13b31439c2fd3b56cdb50563)
(br 118
(pk 7 9 0xd29666286582cc5c8e96942cc2ec4ecb3234853155f16301cda52ec0ff2c6d39ce10a07f8d6739d24696662a6e2762e44749d85193b59c5b5831c71fe2e57532c58c8f8c18988b958ce70b190e2cc16639873ac62c2754509726db860e12626d8d2a761b63068f8c1836dc35b53b25ca331541)
(br 98
(br 142
(pk 7 11 0x4eca39465f9c22fe504564b38658e160d6939c2d69d8708a084ed835a47336c36aa08c48c4b0ab48af85fcdb0811fe36c735056307f8db50410ac584d85688562d835a4b339c1b5504624625855a456459cff16736c3fc23e2bad20cb36d4160cb30ff282b19ce29b9203129dad26d97e1761725a4db39c4dc7f8db28d87)
(pk 6 10 0x2c6738166ac9ce1ce5aca38c196310210b6056b724690a1073966c5b0e7089b85d8b386d828e4fb3a3db162ce09b735c32d2c19661411a56339cff))
(pk 5 9 0x1413457509b8738bf61c57cb4956b2814655830eb49b62d2558b482ad6951ca32fce1214ad))))
(br 78
(br 81
(pk 7 13 0x1b6a08768384ed0a10cb3fcdd6147505fa820db32ce106d9361364ece10bf18323ea0a1609f4ec22413b11c510922ceca95a7095664809f2accb384ed10b059c9f2ac30e2ad0b324ff374850c914126e708ff0bf11f1672d29d9928e84ecff374c5)
(br 171
(pk 5 12 0x1b64d85d9aa15f36c61d6b0e102ce62ad2348ed06e8e96162c0de2fcdb0c599b51ce726c31639d3764cb3)
(pk 7 11 0x14136c16646ab20fa1661125f8f20db5b54147439ce10738e11673fc62d1d31419b26c6915918b4f4e13542f28e86acdd061567214e73fc0ff59c3164ec69474c501e4d59c24d84d84d9769d9aa59870842c709aa5588ea3e1920e1624c5026cbf36c3bc26cdb192559aa9d87f84ece118b27662a3a0bf4ecd56ac3743fc61cd2a9a6284d8e116d16d1928e8e14ecd51b47360d69)))
(pk 7 10 0x17e518d23240bf13b324a361d850ab992ba87089d97e55c069d3b28ce12fc1fe0d8a76c19c251992429da085946648b38b38a0861d67154a3324ff37426e23a7385f826c26c5f8d20e770c9dae28e9b6b49661ba0c1a76a09da28232c23ac1860d3b50487061d3b13b4758326cc911d11d021dc34ec970cb2854111d4dcdb28cc5)))
(br 180
(br 78
(br 122
(pk 7 10 0x1aa1c4051963175ad36cc50588c536c1622b6629b6b18588db2cc970a30a33fc2c6af8ef0c525cdb4dc15a6585d9f2354dd0549961720b38f2369aa5982e45d02f6c18da6a966fb85885884d8a736c690ad9b616d21c23ebaab6c190613e26c26c27cc55d410e6d976a18564d509b175314db1525995a0e60e665832c0e64d9aae48bd86a86f0a171c9b09b036ace629fee185648d18509b1b4d56ccb351ce7)
(br 142
(br 177
(pk 7 9 0x1b61aa30a354c90af9361b63997e9d8648538b918a4b85f86d98ac49ce1aa4dc5313709d98a16b1b69d9aa5f87087090a17606d384b33546c45682fe6da7632ab3b12628ba8e10bf05d9360f2709666a8d8859c812b436d89315b339c69)
(pk 7 12 0xdb39c47cc91b33541723a82fce7354189614e72766282fc164cb1a436c9db660d539c38664a765586e11f5d42ceea85e4ab4ecd51b4730bf13b3243140ea4086d855b168fa9a17e19255a8ec19461aa4dc39c1571cc9d97e1b32fc2ae408ab9b69d87f8a083997ec581ad8b70c21455c6f6cd6739cc5051d3b2fc31262c1e547276c286b4791c2369ce6a8d20e11360bf17b60d474ecd52acb3))
(pk 7 11 0xa30409466581a5ad073b12b185982cce759c39c18328dad0a66d9427f859c690c920439c30251942694324816b439c36c5190a689c2628ab82da5896603e962559a2739aa1831426582fd0b0d995659957058c6939ce13553d)))
(br 122
(pk 7 12 0xb11467f86287c9426d85d8519fe14732c32cff2c4dd0c50c1ac64f456d8f32c0b14ecb351c2c665827a468f213d124b12ccff03fd4715a5c89887fa8e15f1f4b1062c7fb56c785c8538cd98351ca69fee18ea59860d671f229a5885349726209b1966295a3aac630613e2ce3e4872ed4336ce7)
(pk 7 10 0x2fca33846482fc6d05f9463248561439c64aea13d1950fa649fe2be0c928d470b1b160bb192b18b1946b3b2a8e9ba16739c28c10e738d27f828e4293b2cc6ac37ac4b92b181027396614d65563036c3c9ce5986f4a6b2ab190ab38b398516753453439c39d6d65451cdeb0a42817e6d8e71d451d3b69583474c5)))
(br 122
(pk 7 11 0x519fe3366d817606332c912c464c2bed988eae21f241ac60b9176448c98bb27d4336c650298a3972172c68a18adac6ab9b6508b6832c60cd1976b6abe14d2e46d14d196bd83145d9363661b6afa862be1b657d4d58d571e4e7)
(pk 7 9 0x1ce1ce0a3284693fc26e504a1059c872ec59c50856d571d4db39c28c59c599ce146649fe7682ae569ce1372944dc30e7395adc9a2057d631465f9da3c857d673240a5345c30c910b2945351f28c2c647ca51633b58d5051d))))))))
(br 102
(br 110
(br 175
(br 171
(pk 7 10 0x14d14d54d1715d33c314b284b845c97043906539527a88b9c26d8b683a4c557433c4a8f552414760456ada474664568a718108f9923026d87a10245b62b2a860ad0c52858b0a104ab227a8508f55ac6d8a56342542745898a19e1b6b282ba5099e5b4c538581534c3)
(pk 7 10 0xd2965042a9ab9814c898ab574cf09ca2e292ae9961fe302a387a8508ad9633a56552412a6285b8a15241873fca10d895d3fc7759412e046b82d89fe9c8508b702dc7fb167cb82c09eaa69860539526d8a1846a72286569864742ac52565058d49574cf1471631ea142b2a9261af60469fea4850d7d0559c26d8c185096330c9f88f91750cff5941433fcc316536cf56346d))
(br 195
(br 97
(pk 6 9 0xdb074a7a16ea48ae965284524a19ea518629430a325d1f0a30f514d47c60c56cf55ec970a3014ab1bae4ba8a6282b64b8a3039b760e6b3a8a7a96e7f82b4e105398a3855713914514662812a3988b2b4e147cbf)
(pk 7 12 0x9e9490a49a2c682357b0a7514a4ae60a75145b90644cab11f04296e539460a900ff65d452c4f5286688314ff45c970a50528e6358524d128c5ac5185cc7314668a7e5b8a494308313a146314854fc31429a51b4e8f828cb1051a7e5b9ea07a9465885194d16316367d45314ff29cdb))
(br 185
(br 103
(pk 7 12 0xc50bb9465b8548a28c610a1122d9466d8a1818c5b36c514a68a48b607b2dc8528cff0aba9a176113594ab0319b65386299f22d455ac2ec2dc54cad91a095214629c2518518a29d232a594a68b2a8a28cff0634e15342dd3944cab0519496b4a714d0b59c20ab18aa290274916ae829a2d94e2861655242eeb2a8636836ea69fe54c5b2ad17)
(br 109
(pk 7 10 0x22ea49430870bb0bb2dd6b0a90830f51cc29a2f9465b9a205190e10ac1b2a0beb58a685190e1465b9ea53a7e157534ae8518a9a8a688a68a6ad629a28a3165196e7a94e8f829d430ca91725c5344746556518ca70ae8a68ee559c2c683d87a8a698a11f0f5430c5574a728c2ca408a92d628668847d951630f953457467d6b15ca90a315d195535c9314a7514ff)
(pk 6 9 0x1c208d45d7b14623e345452921c217b344344e12ac54c5f97b13f514b71490708e65fa2e14e08d574a315d142a4833ead9561c22dd8d0a728d4d15b0bb9025b82dca929c65c56c7d345453fccb)))
(br 127
(br 162
(pk 7 15 0x549962866190628e2cea183157f0a3b86b3986558314c32fc14e32c50cc320c18c56db30a70770a1050ab659cc32340770430ca32ac08311a659a218a6197eff8ce17768cae8314c30f544d6b0b717b17b2fc2fcc516e61ace16e05b9868f9060c347cbf58db717714345c5256b0bd8c530c4388f8c52fd670f519e0cb5dc3449c8c530d1f58d9f0a316336c15d51d7b07ab2e5fd5b0c50c547d6330c97)
(pk 7 10 0x3142aca180cf22cc350d65058d4d6942dc57423ea6ad6559c210ea18b6c6850c23445d43634ab0b7a9251c2dea494d053977535632262d996292272b2832cbf07d11a0952358d2ac2861d2a4ade1955247aa8e4b89261af61435842eea6ac619611f50c3d5710f514347c594534f53245092a4b8508970bf0a12548d16528e534c52acc30b3a3e0186e1b2e5ec9547d4717b34a5bd49574a3))
(br 103
(pk 7 9 0x149054b020eed2a9a17b5342549ca3e6281462a48967c2d6cfa92a2829c5198a0a32dc514c52fc3144d8a290255aca0a130c30ca30619465585085ad451172945b26c09e6182ded2917594ab50c30c30c51aae15628d1f314e905f91629a8984d8a30534a128cab14d29258c8b57450d170a10a692a5185197e28e14519c574a3534ab30ce1)
(br 95
(pk 6 9 0x569c202754d5147498a385570b7051a9a28a7498a1560a694525473116569c28f8b188bada2c6147514c338414a5b8e1022cad384c347ccb)
(pk 7 13 0xc994336c50c525170e951cc314716b16b64d49052986a1828661af628651bfe558384ab22e33e29228ce136c2942545188b384c366c344514e114929a5741cc519a215605bada50c8720ca736c5141167095a2862ae1575945dc70d951a367d4513ce114e2b659c5dcb183e5b9060da2d60a1aee51ade4395614327229215d59d4d70ca30b695d55c3a54551c9730d1f)))))))
(br 100
(br 175
(br 171
(pk 7 10 0x16c15d17039a9a0c605d4854746345d432ec1755745d9de0952cce10a69662ec16c2145aca98b6598bb5d4ed33c0a766ca98b29c2a6825c8f94e2ea14d5d4b145cf536c5940ae4a9d229a15917f2b225c9f574d53b415c53439aca0bb474e914d1775d425c23473354ed28425c2c48f9522ea534ed02257112a09b2ed775d4d53d4c3)
(pk 7 10 0x6d5490ef0619d2d2b028e8215d53821861526d814e3d83993e5d9de7aa9a0679765e8f50619da5482c54d1730d6ae6a682f5612eea197677aea23a0f55e5750ff30630d5d0ef4fc10aae8619da0bd2dcef054b561dec09eaa686783847699e598181535653847686a9ea618da0ed26c5d447d5d3fcc18ae87794ea482ee7699e3bd4d16d7b))
(pk 7 12 0xa19b60a493e5d9de05d97aa19daba80db45c10a5d9daac83b575585431a55251d05d9da7042866d84f861c9f2ecef3d450c29c1428e97677aeaa6838450ced33c29a67956bd82a4ed0ed1c22d82d62ee3d99e7797614e50c29a53825c25c1b94e31b1622e399de19e27ce136d5702548550c0cfa92ca90a708708cf36c2c4a713f02548503d8255ad215615d543054cb7142428a18c090a2a6ba8708b713e0852dc7b69495534cf3b4a3))
(br 119
(pk 6 10 0xff0abaf24fc2ed4d6cc09f1361b35946a9228ea920ff13636a9ac186ad9d1d20b72624d8a686b3458320c2ae8b8d98a6ada16e10c6b05b2ae988196c685258d61c355571cd1726d53)
(br 112
(pk 7 11 0x32c8b050a9212aa39860f20b199ea4ab2e7833c58c6191aa4b1a0d52cc0d5524a3966ae88b8a3aba15345d6532c0955754705baca31a28e509aaa49868e8678d5067b4ac085ec67cc54e42a6328c5605790c5a8e01b94212aab96667aba2fa31412423e309f232da534408b244b70b70570c219e3d8634a11b5a525411f244b73541c155d1f0951572040ce458272278da1ec8126c55d1f284c530d4d)
(pk 6 9 0x1530564a1524a398629229251cc32344fc54c2c67f91aa48a3a2e0d2aae3288d16515715306d09106d6046515d4926ca130d1d)))))
(br 110
(br 162
(br 161
(pk 5 8 0x1573a41672e67687690e9f87a8c347cdb0b4b3e1912ae294ed5cccf)
(pk 7 11 0x618ab861ad62ca2fe5fac605f8e6cf83b47915718f58dc903e8f24e41f47367ca5226b99b61861861bb5948f84997ebe829ab2aae186b58294bf58d8709f9da4e407f3b47367c3b5135ccdb04f5770c8832ced44d8f5cccf0db47c0f5322b99b69f96ed286d85cca09b69f88999e14136c898898b59b63b82a4db2261b62fc9362c2726d849a7e2fcc511317e5a44e4898c361d673e40b1a2eb39b602dc7364c322c5ae66da7e0db30d1f3d56d))
(br 156
(pk 7 10 0x18a59423e4b9463023142be6daca3681468f93a282635650bd3b56d018ab6a821a204e98ab6a82a69f28983b4b713f16357c07f6254307c90aa69a207f0a18a93e55f5b427e57cf9534ed36c61c30ebba3e16e16529a389b61b62ce36d651b55f30cf5)
(pk 7 9 0xd105b8c52842da62a3e618af82555f2dc47cdb0689b69f836d3f4f4f51950af94e08565429cc55351d11713f27a5b857d3f058a2ea182dcb111711d29c550f92154d36cf52a450418b1856055f53419ebb8b98a957d4144d5d)))
(br 160
(br 118
(br 162
(pk 6 9 0x18556c62c3156336c25ccb13f06d57558c469fe02a45d284b90e957419e508509d2ad9de16336c0f436c791914c433c36cc5214ab5b573)
(pk 7 12 0x16d19157c60c0cf67cff63d6111d19e428bd063caf90a8e8bd3242be44c9115f47458c2e6cfabe1892be7f81b54d2e5912540b967d13091146172172c8ae6b19b65080c5284914c489857c57c97244cb1310cf06793eafa2611315f25c9132d9d0d10d557c3141428e862ada519520c198a8e82dd8306aa6255ada1635d48988996325c226ccb9e0c5b0a8986aaeed8862d130db2266ab1aaf922b9aba1b6186b18ff0ff2ad39))
(br 116
(pk 5 9 0x354314a3272055aeeb98db0b587f8bf58c17d58c5acab0ad6cc79594db31545)
(br 119
(pk 7 11 0x146136ae85a42d26d92628cff04997e2d60b9534d1863c63c146e9b0e7fa9a42ae66da8a6286d86d8b998a12a0935ccc5344711730b99b61b651b0609b284286678a1867ae63f99212a32cd15d424c0e63157317a6dad25480e9b0ea690ab98628bb92232cd15151d)
(pk 6 10 0x7f0a128c2ac5085c88fada4ead216d57c89a722c61fe5f424c0e6c39fe4fd4d2dab9861c3fc970b6b0e10ec78f2a685b4ff18f17527231ea6942d189f98f2146d59545042842863d4d594c5514d5))))
(pk 7 12 0x35428a3498a0a293a629a20db254126a28399b6629de0ff0b29feb49b6131574d50ae9a20d533ce94755f0b598a177474ef03b53123ab9abe032c3cae67f98a0a694229a429fe14d284734756911d2be23a0a74754d2be15f30d435a41773d433d1d50c19e8eaae0a70cf5351d5cc3fc16b5cd574755d05dcc53fc162a6819f17cb1535773d41fe14d21455d171ccdb475693bc4740cfb0a67a9a4755f04293f3fc5355f574ed2a4c9))))))))))))))))))))
(vacT 131))))
end OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1

open OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro c hl hr h0 hc hne hav
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst F
  exact useF (by decide) cube hq hl (hl.trans hr.symm) h0 hne (not_goal hav)

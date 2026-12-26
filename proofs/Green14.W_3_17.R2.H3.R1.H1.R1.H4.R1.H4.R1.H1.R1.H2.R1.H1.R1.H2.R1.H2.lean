import OMAReductions.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @wholien
-- The progression checker below is adapted from @GusEllerm's #357411.
-- The search tree is new. Each node splits on a cell of a 17-term progression
-- with few possible red cells. At the leaves we propagate both colours in parallel.

namespace OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2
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
theorem cube : ClosedP 4 [(129, false), (130, false), (131, true), (135, false), (126, false), (144, false), (123, false), (153, false), (117, true), (187, false), (77, false), (79, false)] (rootF 4) :=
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
(brp 187
(vacF 187)
(brp 77
(vacF 77)
(brp 79
(vacF 79)
(up (br 141
(br 175
(br 142
(br 90
(br 186
(pk 7 11 0x18617e306439961426985e96ea08284c30d8987254b750c05eb62b0b5e0d32845e4b75042cc06f6ccb33fc3d4334a130c284b750c351731862da196458a12a4254574970d131e366abaf20b12c24b8694cb31e366abaf254a8ebf8d99a51be1576bc3d57951c2dc35eb0898ada5ea82b481dac79522c217f6d4a90499965bb5e2e61965b8a15e4142c18508a70cd0d7bb6142d58d6b796e0c8ade60dab1c763c8750d53)
(br 174
(pk 7 10 0x51c1c54930c4fc24d4931c2da14730d8b2f44fd730c304a986173356c696e25a920a4a8e708c69861967fb065f82e65b83b59923458d49018a4ab329f8bca8ee290a668698e10525892f4524e125465ced0b2b362925959905ba922f20ed32c6f51da50cc94755c5ecc185b8c2a4bca4280e11872f5c12dd4963513)
(pk 7 9 0xb884a86e89518712a30a7e2f22f29f8bca8636650c8d765652141a960d6d03fca70bd30d8350c18e2846f0df06f8e2c19862265ba920c3b2250ca490a2ae5945e8618c796ea4ac266b1a2f2362c885e5c55b41b33225b9a619620c49b069f8cc99f0cb6941ea618b337c67c3d5a50b70e1362d2b66bca8e34a2da5e844c16ec7ab6e28648bf694cb50569)))
(br 102
(br 100
(pk 5 7 0x5b92aba817518c8521ca106394a03990e5f90a6f8254aeaca16218ea18a95d4c3)
(pk 7 10 0x29a292b18b70529fe68821ccb0a1a9232ca537c2045943fd81284c305d5531520690aeaa642aca4a96e15d2545d48117a619a608d44c51c51ca71471475746f9c2438538a914d23431aae96629220c534a49a2529fe03c90a4685d55b1755bd5318b16f6355d0890259a6468d396f0d30e6c3aa65396e2ea07b5342f2628bcaeadc8b20a75358d08d054a8e5747b07faca294672f42a42c2a48408b7535650152ba98153579294cb30cbf))
(br 96
(pk 7 10 0xcb02849f996ac90e09529c31c51c851a72542f6a4a26ae96e1d259429274824ca15949530c1d24282a661aca4a837d8328eb48748c1aca1d24282dc8b0b12a4c5143183286525872558137437c28eac9da0e930c32cdf29444c2ca292c39266192a28e37d6900e25984394214274b0a4282e6d3ab20b3149302508de748352509d2b292aae99212a37c2cc574295a50962a5493fc16c16ca71522924582cc5949534d5d2dcbf)
(br 174
(pk 7 11 0x284c30a12f41661bcbd2dc186379471a22ca31cc50ac8fe63418659ad231a31ca12f4bf032d132f43562daa397aba85b97322662a822ea0b734d1317f04c5ab2f575070a924a83fcbf1a5292898ccaea42bca0c297b325751832fcc72a40bf31c0a13845a4bd34c1d2524c7324950e48a08d4992bfa921c214766d69604856143a444d570bd1a51c2abbca1a62fcc73142846a4c92ae1411a65e85b8a0aa66490a2f2504bf8bc94154cc75d49d)
(pk 7 9 0xbd017a5fa8e17a18a4aa9a619a60bf204191534a125421cbe9be6486286290216d5d4bd0e105b992314cb0b105b9965f97ac7a822fa214324f50d31850c5694c32fc2f430cc9185384324324c50c32fccb60c196c2832ca132418f51c7aaf2504b744c17a30a50a820d10a1325790c90ed284674bd505530bd06fad264af6141324282a996e17a2fa1de5b99258861830d412f416e6481fdab505532fccb5d4a9)))))
(br 118
(br 160
(pk 7 13 0x16a2040fe4997a65ada0c514a63de5007f12e29cc53c425cb522ccb5b57f032c9353436679ccb03f85092e659261521e232416d79cf132c9354c1be54972ba85b85b81fc93053adac1bce65805081d45097acd8fef39266586bcdf8b6b066e96eb9aba8980b75cca50b70a93156d0c50a518a1a242ada18a1665b97a4ba7205eada0a1385852143162dc850a937410a488e1284c5574db)
(br 90
(pk 7 11 0x28e0a993f2f56107ab5a1ea1ea33265ab661a7266ada0619c25e91f061b1618554d311c412254c850cb2a69c99a06f32c5b94744d5d07a860d6d47c47c6b4f55e412e6299f0c509747c30a60ccb5fc3148f87d4c55fccd5b5470d6ada1ea47db511f3fc5ca866185e5d531e3062dd4354d75)
(br 120
(pk 7 11 0x4383880a6ba84898a4383faa65097a0d2196468255890a18cdab22991a7f80954e4bd1a704292a9c98a688bf84c58554c46854d13314cb24ca70bf8bab663346908faba46818a8f8a118c182574c533456415d51d7f5d45b4575592359b3127f8344c48c21a24fc8d0ae855d975351354c932cc0c532ca114d17f3142a45b4c50bd1e551d7f5d48714d2ea14e14d28453425cb308d29ccb6e4c5334c3)
(pk 7 10 0x16e18e2dca90b7186dfa9a0b762cc0aba0a157411aae96e03158554cb7535130c3052ada0c554d4d4e418669c2f430ca1385850a10a9b4e548186c5b525b5393155d36c19a306ac85658351d5d0638baabaa68ae8b7aea0adaeaa6b0a5baa607104aa9a3055957412a2a6153534a169c54cf52a5750a69752844c4ba85484a8a96054d3d4cd30cc9))))
(br 122
(br 97
(br 120
(pk 7 10 0xba85257f2cd79062af216950c5a54d081013a37b52408a6bcaea43812e4094211a538284284534dd25c8117c32453481050a9a102ba8b24799a0a125cb88c4ada040b5abcaea05a8aeb4854aea11e16666808f2d57d37d875b5431872faa485d4810a70bd9024799a19a3245e858ccd2ea4092e3220a72359f0cb5a42cdd517d5d4a9534b1)
(br 90
(pk 7 10 0x14706b49d2042043d0a3adaadaf23726f851c7127228e286c3aea4a8a18b6a8e28e0a937c2a5f506fb3ea3afa3885bc10250861cb8b56be9bea186f86fadaa3aea5885e46c59758c10c315795b412a4096d2dc2864b9310b6a8651c351475fc4e5535d4cd)
(pk 7 10 0x6f94305bb6236d3916d0b72da9c8604a1139234204b7534cd19f19f50c3aaeda9a1792d254d4d5d418169d432ca12a0a9b8ac89521c121d9f53453450c2b98e0a115454962ba99a648a1821c4a8dea38224711472a65ec274b75d4a9062a9a5d47544a88d1ba3ca7211221c36ca709514e5b82a6b787316450c36c40a9a18a205792844e45b8db29c8f334d3)))
(pk 7 9 0x28e1962ccc3a9a09711eba97d17d16517d5a44c5752dd872d42ea0ea90aa6854d4d5d4a90ba9495f419689a9a789266882dccd0548a699a5889c8a923e539a20a9a9a2faba9a2334c90c50644692745949c89c8a9aea3499a165292348a6aa6c394e0cd5d43345a4c554cd134cdb))
(br 110
(br 178
(br 156
(pk 7 12 0x47c5fd9758c15d1bec6a82c58a1853837c8d3fc529860b534c31cff17b10e15d47c11a7f9422948b0bf96a5749330ce90a0b1605390aa0866986629b6dd8a985e96362c58d1f0b715d2867f87f8b70a12d4c333418e4980bfac65a9c2639fe0752840c724ce12d4c33a416d2145d042a82b09b6d682c616150c584951c139eadb0261b6212630c18e4982d5b330cbd06292e18d14e5e85398a14d0bd5b58d6748536d411a50cd0db5058b57583)
(pk 7 10 0x2556f08996e16e1d2498a492a70aba0c5574b6835662b06c086f86daba5b5491810c737d43304524524235a558c47c64447c95535810c89ad6e4322dcb1a14e14ec1a7e23e2f6b1a92c3831c14aa6ac618ea19fe16a196528534c5284c337c14236240a9a0b758d49574cd))
(br 174
(br 194
(pk 6 10 0xbf5cd8b2da0a9982352e2ada2a6c09a7149149030d811d4a12dc0de42952709b60d8a82b99631411415ccbe89f8724e12d4bd6a454c30ca10c12f5813a465ca085e98102558b2a54d0a90a96754138513)
(br 98
(pk 7 11 0x44dc56a54111f17b6042fc6da26a38a686ad9d5041b6a0a26282b1805fb5a3db5633aa9a9ac0ae612619d504db0db126c18a09a628218977ccea8e0f12054d30c0db44c2f48f8ccb0661a8e0e93068fa82bf85ed4d0c0b06282899c2b4860847cc33342fce12358b0ff0bd2dc38430d1f17ad687089c9866684ea26152139264670b48a97148136d6d)
(pk 7 8 0xb98a3a260bd1ad186bfa92b183c4bd08d0cd2f6a6838599066986d4a8e4089f9d2c58a388f8e9504183525630748fa27266b1623e3356d30c17a61858ce931c3a4ab874a92c38d28a4ac61862c6639d227e0c355d4762c95384b5)))
(pk 7 10 0x11f18334430c2fcbd3c447c17e42867d6d2a5414e41fe19a619be0b70309426199ac389c8bd0548bd6c4d108561c9569430d85022cc367c0a1254c36ac30d530254c36ada50bf0509536040a1335a520414a5f97a619e223e2f46f82f416e6d90ab6a829c830d390df061b16152b093a12a12a4e8649bed2b0218623e62c2a5b55043842a5b561d6d5a4c5)))
(br 102
(br 100
(pk 6 8 0x2ca0a95d42845baca63852836cb10972e41811cc872fc850c0aca0f608331c7d5d4a137c294b284a8c0aca0552c575284c3)
(br 120
(pk 5 7 0x2f4204a134c5b55308d0a12c4a50a7153102508598509022c4cb314c3)
(br 95
(pk 7 12 0x284c51475741422955337c87085153204b70b70bd11f3148d16318717a2c6dc94eb29fe142294204604604abaf23498a142152528c20a92942a48f814a3d9525e8ea0bc8956e4a123e6285b86993a23e11f204a13144b0bd06596e528e085bb06b28c2d582dc610478c20f65394a09560c3224a94eb286285e4ff5953915911f62d5d23432c18d5e5b92942bab2862aea5848154cc3)
(pk 6 9 0x25cb1023c429723a8c3861db91d55303225c8a6bc81a2c8aea2a6b2b0e5894e6d862818aba9021024394218a36ca716e16e11f204a123cc3))))
(br 120
(pk 6 9 0x5f8cb21c498ea162be85f97d0df284ff01ecbd1425f85e8691a52d2ac85e45e46d28410cbd2fdb90b6b8217a2721be5ed817146d0cb022c509be65b5a2f5752c4c3)
(br 156
(pk 7 9 0xba85b9b6067c7f36d8b28415d62c5eab230234a23eaeb16186be82f4a10b2aba2baa090a12a3cb526d9a616e10a2446f86994e053942ae92a2e6166392b9b5616658d691ab54c7f36c11a2fabc8acab6368ae87044f12e36a3e2ea12e5485655b1b4bd30cbf)
(br 174
(pk 7 10 0x131284594d302f4911a66d97e0732fc159284d305a55962cbf30c1cc698399426d861861cc30619426d8e64e8658614c35d450430da736ca947c5941ec1c24891a11ad286d58b5a4bf054b0a33a306b28284db47d8b5042fc10236cdf2842b23f86a4951f4b7061d3154ca932485)
(pk 7 11 0x649411fd2f25086c5315f4186699721851731415b4325857ada754c5645e42f46585f8585ad2547330d810c9179159204a137c5b432cdf5d41264a82f58125c6fcd1056481284df06596e14270a82d2813a61b021861865eaf60c92c4cb2a569)))))))))
(br 127
(br 110
(br 161
(pk 7 11 0x51d695ecb18b288f9655a40c75f4c7a3eb182bd8f70c8314711f63c0fe68cb4a7a1956048e8254b5595915bc19abd8a3ad211f63d6370c2cab49631450df282b288fac6c7860ccaad2a3bae4b8c7857b023029e85bd4102dc61861b4e9eade47d7d58c3029ead2d78b286395e0c72bc31c5a85899a8f94e0654cd524a715e12a19acaa9a12e31e15ea6b22a29a216f5a54114d0c094d60ca33b573)
(br 177
(br 160
(pk 7 10 0x12e18b2a4362b2973314a70933120e93845945ccb2b8262b66ad8d985b8a2b6649874ab61423766283a46c4b724c24db32d56516d1e25954961c195575731395945b4a4b96b785f4832da2da2da7898a1c9314658b774c4e56f14518a2fc314e956d8f)
(br 162
(pk 7 10 0x24caf062a3e1733a419775d737042d25cdc16cd655fc18a8f83a5911bb5248f83151f30dd105bb220a11af2ddbb5251d0539b60c52f653861ab650831ce11a5704385d324c18a5397307490a16e3149724c25c335bb3228fb66b2b0e056d7d474b298a0db68cca8be8a178c2fe56d7d475c91950df142f185ba3a16e37d656458f)
(pk 7 9 0x2fd691a31d20e95955d4f4384c7850874a3a2ba475950eb98f475850b70b73356561d490ed0951dac587698a1861867888e8e12ca0c33c42cac1abae998a0595a524dd3396c5b0e2722a45a45a5c3061946c3b060c34e4c7854b0e5f8708ae853b0eb2861cc530ccd47d4d)))
(br 173
(br 97
(pk 6 9 0x28e19ad28589872844e4e90cd1390a293a14a29a4eb4a5f8295a53351f5b41bf5258704ab0e5096e1262fc5040bd5ecbf51c15e2f55d17d514a09d2195142c3870d811815742756951d8325cc5)
(br 73
(pk 7 9 0x19c344af18e1453a43a53d0d118a28a4f4c716eeb92e1655145bb0e13964c19d16982d974fc6f0b51522ba238b4b9e2ba4f44f49715d27a2396ec3b0629a2ca5753f1411812ca9f865a8a5883154517a2820b515d504e1514c73a573)
(pk 7 10 0xaeb2e1414f417a7495e3182842d4575492058719f1692babf88f93d0d1525872fc2fc5781a2578c61962faca84685aa3a50b2e548ae88fad205a9d22b874b8e2fd873848360c19a5b8cf8345451455057f2fc5745741025bb0ea68574574a92dd3f60c69c67474b2e2ba2a42bacea9a0574cb674a94fd8320d73)))
(br 163
(pk 7 13 0x2d206d98a4b8d2b360c525d8b574196d78ae8ae99670906c98788674a937c584b4b2a17a182b4837d936242bc67474b2e06756d5ec8d28c34a5785f5b765c9366d5d60c6945758b1691835751f0cead21d26755d5ec12a1d24995e15e15e3d97e2f628abe8b08d9ad21410ed5f58b19d0cdb52334beafe2821dabeb16e1abad6858465c76ababe96960c97314c3)
(br 183
(pk 7 10 0x16566c35ab2ae633e4f461cb50b2ada9ca8219d19b6a5730d2ae62e6c58ce9735b5831730beae66285f4c53a45941b64eae662417e628b55b5ad50430c74861c2f4e162d654f55d0c4aba13d1835b55d61416d60cb70c1b0e384cd59549)
(br 185
(pk 7 10 0x35262be619a19a574534ae952c196e0a16441625b8ae98ac194e0db53432aae8a165c2bac1ada41816e4a8a6b3e3a5bf05045955d1fc2f4594c529dbf36c584314d285399ab28df81fce971438ed6b4a1a9595975759b05496953432ad896507096d065b62ca91acbabac19460b714d62c534a0942c88b495d0c117c3842821998ad4853941284db0628d11e2a68628609652dd5d60c93)
(pk 6 8 0xb2b360b7334126675871910c560565062b8661d695342ca1ab62dbf0499b6d7ad219d59462482c49b2ec08315895b58757583)))))))
(br 120
(br 118
(pk 7 11 0x5345e91f2cc4e40b34e51f5b42b24685e986a18ae8ae82baa3a3e4696630cc53340c523414d31497334b307b0c523423eae8bd25423e6288f91a6694e6886282a47930cdf1411470ac99a30428c224cd2d56d23466c5745d54d16d50573314cb)
(pk 7 11 0x6185cca52342f41816146d1d4508cd05f96637c335871592ea17930e61942334596e429c618cb0c3061946186be8865eb460d15cc565690d10df0cd3448d6b44c541214c5059898ada5484c4b502845d56f2a4c30b696a32e51c2a44c5a316ab7b36ae9965e865835e2d4bd30d430bd030651ade50cbd29cef3353d))
(br 160
(br 118
(pk 5 9 0xe132d45058ca13242dc0912d4b30a114516f5b4b55ccc532c284314cb28d7502ccb55753d)
(br 142
(pk 6 9 0x2745142daba8a49b61452a4bf274152658658b9a865896a688286b0afa13d146429432741472bd432d4c90cb0ca853952b996a2fc534db02fcc3b5ab9aba04fdd35ccdb08517325ce9514c5)
(pk 7 12 0x15b3841c24985b8e156d8705b8e161d6f59458c58cb9865952b482cab1b0e4fd5d0b98b19bed98b285356518f5cd6336c5f458d6d0990ad8dabe81884cb4aae9d25a831ea68c797f2156528e2c61ad058b5aad8dabe8265b1574e90b28b996d63d635d4970bf8c356c5cc6b41b642acac398f58cbf514c5)))
(br 100
(pk 7 11 0xcb60d5d1b350c6042dcb0aba16556c28c5baba9f8159214ed604564b28518255d56543b40a974d6f6558f5857550d1d0cd1970654b7106c1b0e0852541466598118ec1a7eaea9a2c61a2b986f91a17e61cc3152042b36ce96505c9755944c4cb2d53d0a306f84b94d30cc52a437c17ec28549be4286f842a8e17a21430cb7142a698a4e82c432cc556c15210e62996a38658b74f4b547569)
(pk 6 8 0x15b30e5bc106618ef0c3262658d28ad96a7097a15d2d447cc318f37e186578618c7ae68f9a231e18330c6cca761c29c618bcb06a3a9a62858ca69472f40419865497a14528e09d19cbd30cc536d1d)))))
(br 109
(br 160
(br 162
(pk 7 11 0x34c70863c5753f05753f34ce127573063afe08f93f0a963d4d384a13b416e779651530a751cd30269322ca29cb70bea8e8f97e1652bab99630a71de15d6fd7f1751755e45a5bf08f24d8f54c57437cbfad2a3942628b282fd7354c5fd630595bf574c78c7aa62ba5a5470c7aa6d99a616e58c51d1f16359431c5f8c98285532a5910ca94d57458d8f725733845fc9f89fb5619d5fc9f92613f215650bf15d51d1f5b4dd)
(br 156
(pk 7 10 0xc785b8ba94260d3f0b194a16363c0bf47c2dd835b53f2145bc2845bcbd384b68a696d0b6a7ece98aae83f8e10519626284fd9d05e8c55fc9fb6642aca6e84fcc723e16d2142fab69526285bca516f3142a616d5d56f1fcbd25ced)
(br 174
(pk 7 11 0x18b05b8b34756d2145d4ed0a128e2dab98624a1384b298a11d61c625bd0b90bf2241f51d1da1c22fe1c2b9b2a11f6156d3748518316d374142c1a3e1de28e4c51f0d18b794734dc111f6245d74cc52a4312b78b697347427ecd87484fd9b5cce1070ae62de03eae65b9c26eb2a0674dd60c6145cd8b5bcb75b40e16143a4385c95251d16d14276b4a428b794711f6245b42da6e94747c730639421ba61c2841c95fca166c7f5cce13149d)
(pk 7 11 0x1471de3122e244ade1425b4988b690ac8a7a14a2e62a6529bd32428458c30e5bcef54c142a1b7a4497a8e8bf86297a15309311e5c98a509da05f8596751d1470509b934a32a3a17e17e29c614a1195bd5d40e163cb6a3a1b30fa708e9a9a7259537465418533a50ae68e8a98a9a9a3998a030a54b7a5ea3a2da32a6e82a4e10bf1665ea3a428508478509c2c785f8a15cc58c2f4b717334a384a1534c527569))))
(br 110
(br 195
(br 162
(pk 6 11 0xa18382b2afeb1813d29d3f049bae8f84fc8f94e2185f8eba3e6185f841a3ed1aaecd8ce8508639c23147f09d1d209914eeb98a5faa616e23e18a47c992fd8f)
(br 102
(pk 5 7 0x1ea5087aa9263c2dc16e6982dcd30d320c3f29d3f0a914315d0c5595bf143143535a729d1f)
(pk 7 10 0x47c2c4d150c15730cf54f423e61865d816554d08502f86f14d25cb13d450c6448ea9a09eaae9f94d66c5355329ca905bb2a1834fcc50bf0bf183315891a4624a6817e5b92aa49860bfb029eaa62fe3145bc60d3f65c27e62b1227aa9952ae85bcaeb0a0c35bcaeaca0c4b02ae82fd574740d9b7660d81265654fc18a8ea863022ca34854d813b45bcc34f4c1)))
(br 180
(br 174
(pk 6 9 0x2da1734fd4509fae628e8f93a0c094227e62b3654c5b42de6189f91f7249d8447111317f47c051a3ec1b129fb8619b5bc6fc2ca429a6b98b7aa61571655bcd362c0bd2a4a731414e2a58347cbf)
(pk 7 10 0xc59c911f0d32fc5b8409124e8a1818e315bd4745ba7e0698ba28a3486446b17c852fca911f17e2fe2a6b7a721435bc286a2a3e608a2855d3d5bc5f855d4d28e8f93a61817e54afa10a10a54b2a050c972c49d15312e1475f4a6962549ea1bf2fc18b2a4b124c14d2a4b13d451d1f514d1))
(br 185
(pk 7 11 0xa6a3e0a920c16269b369f8d389f89fb1650c0cd55cd347d915140f529ccd09f91f5353908f8e49461522c6e494e2fe4b96237e2a61bf34d5715762c6b23e5fa8a688b08b6a861615b427ec49535353918f2ae13f01998e8faaecd83157f54d453b45346b465c28ce113f2dd8359428a7087097e292b78a297f0e165c0a7335955953f66c1d2df832e89a8abf96f54d5d)
(pk 7 10 0x33e0bf58447d451132922925f85f81fc9d34c604a947d5d51c062abab2a8a17ec7ac628a2c6548a1866833429cd3515b366d1f0698df8cda3e61812ec79a647cd151430c51d9b226ae97eab8b28b28ed604594594a4a3e6684f5654e42aea39495756f))))
(br 105
(br 185
(br 104
(pk 7 9 0x9c84e4a712eba96209147c5d4214cd2725885f85a56d3bd5331454c0dabe9620429624b819cb129ccd51429ab49390a19495d414e66a8a3489c89c8fe15216f1fca30b490a539dea99ea0c53343155d13f16163c29a4bb2269d7514906093a314935151d)
(br 83
(pk 7 11 0xa28a28d22dea98a689faba15d5156514d2de9c8a296f272a985345d5453bc29a5954547c272a991d5bda73140a2a9a58a3e286b781e48503c90aba88f84883c90a628ae1495bc594534b294623aae86e5976553f21c47c2154d0a10594574fc855e4b166c2ea4285897547450c0f2dc98a372438428672c4ef54ccd)
(pk 6 9 0x182b796608517d514c12fc13a328b30ea5e82fa599a365c954741535741425f831c8fafa3482fa54a9a58a8a628c8834847c7f2e5453d499)))
(br 180
(pk 7 11 0x18b5956f0b79472fcc31470b354c14ea9851d1f30c9d021ca91a21a25eada2ca2c451cc328418638263ca955ca3afaa698a2ae04aa62608b297aa982744fcbf2842a55719b28ab294e0a398a28e5e97e2ca18a32e508bd54c2f5475bcc3474114348228a931428e8f84745e85e93a17a9c8e2b79862a62a65e851c23cc367c9d344f5)
(br 183
(pk 6 10 0x10e51ca105097e5e9861821495740eeb28d10cda92ae9824a8d28344c155c30aa4aba4e83054902ca509869e860a92d28c696550ccd474292594524d114714932e292d19435d4c3334f5)
(pk 7 11 0x11f31e23ab08574574bd2fc0ae98aa28fe15d1452ba2e98a1126694e8fa8e23a6bc1e329d8b47c5842fc5151f30c14e1ef29cef0a291e8f99aca8a38a69deae819a479ea3220a73bc23d1f3354d0cd1869e80d10a130c8f3351f515b366c18aa285887a91d08e962a29520d58a32c4971451614748f334d163d57))))
(br 100
(pk 7 12 0xb12942a6a69ea15324cd3a3a6884b89fac22ca8f86391f1de6685bc7f0a48de5f9614755d04ab0659454c34a0face8a115d5f58174c2c63445d05eafa3eb7a2ae14717e8f9860bf05fa3e439865093a62830c2f4073284851be5f9de1be0bf284c33149d095085314284a6829a2159565c951bc6f80de3849518a5098654a3a28e0732c54d038ade0cfa8e50d4d47cc33d569)
(pk 7 10 0x60d3f28a2546f8534910c4942548549867082ccc1a7e29aa984194e1421bd147614752a4c30b313129c2841471575d47b1d4a930d3d2f444c28e54dc12da6f85388981cc1cc81284df1a447cc327421c5cc5156544c37ea29be0e633aac8255472f4c347454cab8d88a75cc0c3275470c31525eafa1865b851d131632f26f8ab97930ca1534c5)))))
(br 163
(br 160
(br 162
(pk 6 9 0x5486158f5a4dd0382be8e947d8b02dabab3a0e93664ba3e62afe6185e40b6952beb3a6eab63a4e105b553214ba85fccb44ced)
(br 174
(br 110
(pk 6 8 0x2de0e92d58b0bf8ceb161d2ca90a2925a9c205a9c2dd85a83c5a919d3858562c3143149d1492d418a4e8b5385956242a434e8fb0a1c23068f96a0b760c6ad133156d)
(pk 7 11 0x1921c22feada920c4aea2d44281fda55847959d62c6146ad7f316b697a2b60bab4a648e12141135fcb318ab0834cad96a2fe6145d472491794850b7185625612f40a93243a4c29c21d25e90a070b12ad96aa4a3a0c90972dc7f03857f5b430d8b1bc2da4b8f28de3069fb3a17f28c14662ada44c0c55fd6d674cb06298606292ec194607b60d6d47ced))
(br 180
(pk 7 12 0x16a07096f16f50dab2f56d19d09e942c289e8a10c2b7a14265aea5e839844c7f0b130ccb314093214a902dc852a4e105b85790a8998a27a284312d7aea17e6297a0d317e658ad8509a664844d853842bc5b8658e12142fd613158f27431eb682f4e15fc1af60c2a461afe6584991363c0c32bc1c166dab11363c6f0c325d7f14db30314a917a13d62462b5665844cd30bd0972dcbf63d5b2d51d)
(pk 7 11 0x3b56d5bc32c648528a19921a632cbd47428cb68bd1927685f4bd0bd0bfb66a499231650c1a265834c2dc972bc5f97ad9a3a05498a8f86bcb732ced2d4192598bf96d192a48b697a17f6cc0b725ccb5b4ed0bcada17aa18196ceada18f2f5432a51d54d75))))
(br 180
(br 97
(br 95
(pk 6 12 0x5085a8a12f41421663125096a7085097a8e8ad870b066e8204bd93a2da5a85881e4604650f633a338921c2382565571c4af1b11c25ea3a17b03d83387b70d9d5fcaf23ea286ccb68b69b367d8306fcaf5e57b534c5)
(br 105
(pk 6 10 0x1ea9ea860f119c28c5a8a166c76c4f5c30a905a98a3a8a167d5b0628e2095604a31430a11ba3b86767d7b1591434f56f2bc67c3d59b16d56d1f)
(br 110
(pk 6 9 0x8e82bd8157419747d9503795e47c5bc25d1f5758328c16a4b828a469bedf837c6f12e0a19eab78659be5a8629e2ca9620e2a8aae85089d50d3d)
(pk 7 9 0x1621626f8bf86596a9e8314378314a937c870bc8bf8a687d2bca91bc1664682344e9665486282357f2cc0de599524b9be589ea0439be30654860d1f25cc50284a925c1c56f0b51526f85085996a33a2b24b98a57a3a1661a25785bccf91d2ea4a96a0bca3a4b8474715bc67c60d4d47c4f40c525d7b06f32cb12bca93d4c9))))
(br 100
(pk 7 9 0xb72542f57527a3220812bd6105995e18a19654ab6bca3a0b10899e22a47b5f41fc588628a91791133d4f11ed4d34418a5f95303149d47454c3746295e5490e6f81bec198a047c9560cdd65419d66d8518aac8694bd98160c615594755d)
(pk 7 11 0x66cac9a60bf02bd13314b53742a65e8b786cd3f5eca71792d4d32dc3023a91d1a21131910c890a579428e85b5894f4b50a909510a5e82155d0409426f98a14210a31410ae29420e24aa3a08563d452d42f61bd5d0bd2d4b72fc04a90a62a3a162162579a23122da1894fd8160c16a0a932d9b5fc32d6f44d5d374e1)))
(br 120
(br 97
(br 205
(pk 7 10 0x19abfaae182b786f86e95e2ba15937db31da4b8a68b6b560b6afed9aae37af602fd570b78de29aea5a8ab8c08d7aae1a2b78de37ced0bd0cb4f42de1571f4af32c5342cd6d37cb13d4a915d0cd5d414218b14c50b66579ea698534bf02c57556432cdf06f8bf5ed4d6cc08b21ccb3b4c5)
(pk 7 11 0x5340eac08a199529a66837c6f14d2a4ed5d4196ba855c5b5532a53d2d45bc15e5885992ebd85e85346f4f42ea25cdf2c4a905095e699ea0cd16a5f8ab8e196f5ec3d4d30abb7e15e3d4df07a9a6b7a8616a2ae2b2b78548cb37ced1752de2eaad9eadc8de04b9be62854943054ab65aa7a0cb2bc2bc284599be4b85d4c48e19665486fa86379ea5883b58114d0af70c02f54d2bd7b6fd8156c1dae98c096d15ea1aae1a60e90df6055b3155d3757d))
(pk 6 9 0xaeaf2df8adafa6282a4166a6932bc82b23dafa2eaa69a27a82cca91be0c11d45aaba9e82de898c629a32d9115715715718947d5d5f48d1570c118a34855d6d1575748d66c0bd70c1463442d4a92f42d4c566ca71eced))
(br 110
(pk 7 11 0x61b2aab83b4c50a685f91f254c30629866f99ac0844ced023e669866991355c16e768689621a23b51d0af05f9166f86fb2e35623eccafe61ab6a28604a30b744c1d2ca8629811810956559b60cc905fc515c107495e498d2cd85a913624e104ab0223e304305ad3341c22f6518699820af3845e96ae981924ba3e1c2508c111f0872f4b570ce90e123e35e0b5524e11611af5259b65423e274c56058330d5d)
(br 97
(pk 7 10 0xb53a46ad4305a9d21af5d5430628b55d455cdfa8a588575bf11d302cfac2578514c50b12841bc2d45bc3a4b51bc4b2bc1526293d2f428c62c870b697b1af55d452c46bc35eaeb16b0bc60514c52bc5d4ae97ac5837af6e197e0585b174d9b2b615957418ccd1753d4694ab8668e95740e2398cd2fc694564d6aba19725ccd28d4562d1f)
(pk 6 9 0x63c51462d5d78c2ba5a8ae88eade648bd0c90b53856119f16d5bc515792c59b028d8f08d0ae9c28eac20b55d4a2962578574c947c9315d3961810bf6bd8b17563d610b794e2de2bcb52c4b7))))))
(br 169
(br 97
(br 183
(pk 7 12 0x2dc378bf05bacac1a9231216e1bca3195195605430c93a53d0b692e098946699ea0ed50c50d394f45247682b262b3a4c55d1315b419664816a379dab680de519ea69a7acd8ae82eaa19da9eb0e788304caa861594e4b69ea3065651d5a40de8e8ed1750c48b54f43129eb2a27a15d2ea9e9dab6b566585b57552541)
(pk 7 11 0x6f12cd36fca766c3740d36fca755c314e78e29b939ead8628cd29ca10d3175055c9715cc5019cc529db320429a19cc5294bd61c0f54f42bb2e0c528a5097e12e1cc2864b8eec19be1653145741751bcf51870989823796d4f4a915d0bf4e4c53c42ea9e8ad8548de28ae785285d56d1bcbd6745d5495057f))
(br 91
(br 183
(pk 7 11 0x3351d306a48ae83b58123a608ca8cab02a1a7a0a718d2d4ac8b69594c419ac8861cb55d5434745d46b51d0cbaba988b288e8ed5d5433240a1a3ac3a922ca4e59115d2dac19bab98655431ea3622da5a959475690b6ae62da5cd8306e8bd5753d03746f2f45b57327a7685a96d2ba0b53257547541)
(br 199
(pk 7 12 0x22634cb508e8475435d4c91a6a081526e85143343728c0cd17a358c528d5b22c30e14251a8a5a9c20b496a16d5d42f49716d2a541173302173040a8ac89466cd876fc6b0594850d3285873020a92d42d4284a95056956d1d2fc28a0c92a51d504ef)
(pk 7 11 0x10a5a88b5cc1815cdbf44c6bc2ca0cd645734c4bcb7e19a2a42145a97ae09a632415d614bd05157356c5e42d8334a314527a548d62ba17a548fedf91613d60c4f45155b73c58438828431485475796fcb538417ea08574930bf5a424d41324ef)))
(br 67
(br 100
(pk 7 9 0xdf5342eab78df4f42eaa6816a196d1b2eaea7acd8475810cb1431bcb516f29aaeae606fb1e089ade59b2e8e87aa860c50e10a131481152c7a9ab48ba8654dd5745d40e137cc55a467460c6fad28eb1e0b51855753d0c7973475435bd41)
(pk 7 9 0x28634c5f8b794d0ac9a6b4aba05d4d35bda10d30c292e16a19325ccb5b56963d4105158f2fc1d25f8b7aba6e8374acade08f11d28a5f96a23a142219bec7ad2145294b78b1862ad21be2de32c49ada8e8658d3062942294bf5158f504e1))
(pk 7 11 0xb486454d06f0c532cf166c51419664a3ab98688b482a44f4bd1acd332431c4c4d311d08eaba63992054962698e10fdd707a87a98e64b4ec385751d1e228a574ba84f4c961c13c470c51973b49706399277b4e3020ceadabaa821e21426e82ae59a7a5cc5d4b9a82b69da27a2ba5085087a9e211d574c73bcc91bd7f0f10649465483b43799205d51d504c934c8f03c5571bc324970d12820a94745d54d324d33bd8f))))
(br 97
(br 183
(pk 7 9 0x13d0b72da1babda92be8c48c4ae2a087a8f12ba17b2b2aea922c2a18628e927a11d50c374b75c476a82d7817a3d56d3c462c674f10e10c13241c4f15653d0518b53a478a922fa5c42625b55d3b54166c346b288f80ee5b96ab2a820e1165077694574b29426e96ea480b75d5410bd3756150d87)
(br 161
(pk 5 8 0x141594ba867cf55a45d5af06e8f11810549ea6f837cc947d695341ba6f91f58587)
(br 173
(pk 7 10 0x2820a6a72a0b3e1416748f81968e91f504c50b18de0bd504272579d270816ab291d504c52fc076a82c492e19d1bd9716908f9be2bc5a4e11bc26450463141314976cdc35fc17e2dcdd0bf23e0c537c2da51a3e668628df17b2fcf15343c41525ec830dd1dcdf05eaf616e5097e9e8595690b68e947d5d50587)
(pk 6 8 0x9c821c32597535690f115d4f4a489e862aca2ca4f4690508de76a82bf8b28594bf0d398a6f91f5345745b8f152416e5a80e91dcb537d6550587))))
(br 100
(pk 7 11 0x2ba0b160432a46abac386555d05bd752d4f503bd5d302c3a9a05896563d751655bd4314d06696ab286686f1813b40cd7a58b0255b13759523419acaacaaea7eb982cab7a7a16524c9e8654b29ba37a7e16f50c6bc5bd874f4b55a42c67687696a0cab0ea685856f4f5690b797a32a3b45a9523bc594b18c58c59da9f8d18ed5bda557541)
(pk 7 12 0x17aa18b9812a5b5735748d4fc2f45742f56d4fc4fccb5041022f4b50c50c53b40f60de214a32f4bf05bcbd2fc314ed2d5410c38c3aca9f84286042a587255891735946f00b2b294a0bf1841246f28cbd13f274574534575951bc52952a0818aa0aba2e62da16d5cd5d5053f3b41390c39465facac78b982ca40b0e39814363d6515d3b57314905090aa08b6a86c3946b785b55b02f4a35055d0a0a7228634a57589655654fcb5374e1))))))))
(br 156
(br 110
(br 160
(br 84
(pk 7 12 0x58c5859f13f051ac6ea98a1732fc2bec6839d5f6d53f062baab196a33e18b2fc44db36c415b755c15b405bb669fabe2becf96315b045a3eb6b0a528528704bd5b41ce4990a62a9a15b38456d6d05b4c4b8a1895b4ed794b505e89f8713b56d3155d0d317e4bc2c69782d2322b99b6c788f86db22b79a6e08bf8a9ad218531e6457356c0c55fcdb0e0afe97ac6d98b996f0c8ade0c8b9eb9b1ead80db6458f62d635b545)
(br 54
(br 182
(pk 7 9 0xb296219f2c51f0f30b13fd6f0af90e37c30c4c8ce8c7a8a5897e17f30c7985f9fe51b561834bc2b6d59ce0b7b52b2afa12f31c930bf064d655bcada5e7f95e11a1b68f86dabe25e18f674b9b1ab287f8629b6aea7e15d05d704711a92c42ca7f87fb261915157d62c2641fd6550d63)
(br 162
(pk 5 8 0x63d132a65f436c63cb15942c45fcbe9422ba2ba0af5cd5b045ab6ddb0a748b79634bce1)
(pk 7 11 0x36ca106147128c17a6d9426287f85cca33b4b50a116f30a5a8348a10b7b8a17d66d85384c56243b424ce10709da1c5284db3155f5740d25881fe9f85885098ab1858d2f1f5a91eaaf863caf07aac66da861430db164bd0c32842345188206197e1b61b61d45928cbd12f0ad8d62262c9265a824c36d5d31c25e1d56330ca16b411661849849afe17a4695e28cb138565)))
(br 90
(br 94
(pk 6 9 0xe912f12f7d42dd5f15f47ca19ea25e44c698499130a13a42bc6183bae644c530c283090e748c2824b5250ab61462dc0b2c694a30d2f38565)
(pk 7 11 0x14a708749fe19958c2a6c2a8a097a3ead84bd1f6b56d164126898af85b893284e957428a59513062a2628a74b0a30a44c6b44ed8556c31e3821c15fddd56d8551431e3228fab631e1a63855b0b150c58cb2b16d6ada2c81c4ed09d9da708c58e16b42fea9a260ff0fa285652be74aba458588a50588a6a188f89f926698ad8ad852a5eb2945384d1))
(br 66
(br 94
(pk 7 10 0x60c28c4c84cb3ab68315a90348c6b822e9c203fab6e0ada0db3841326dadaaeb0a2c644c0b758c970b744c7d0352e7b662e825e1d8ce3166992e1a629c29c58c628249a64cb52348b688fa7e529b61460db0af7045929428c0b75b4590b194e34b5af0867436cc7b1a74ae61635fcaf8308a736d5d38565)
(br 104
(pk 6 7 0xed070945164a71452ec1452fca70ff2bc99045b1a1b6b286da860d4ae6a68538c68b9b3a2caca7089787095e0e12bc870af50c2bd8b5b4a5)
(br 99
(pk 6 10 0x6d82c6164db29ce10b717e28606662847c20ada514d30d32dcdb26433ab98c1b821b609fa9a8f9c2c294a069a265b8b18e93fc53414accaca14a0e670a7e0992dcd336ca1)
(pk 7 10 0x15e899960708ca5b87995e15e11a709d262858cff0ed0538d21463b45b8b27098a5f8b287a8a2aca2c8615730e650828ae0aca1a68f8c2858cb79a6a28b20b7164a52fc1430ed9902a96e1cca12ec1c229a29aa284cadac28b2099534af81bc9d8a138458c690c55d314db))))
(pk 6 9 0xd351499062b0a5282fc3d4a29464c830d852942dac283ccc52daa29624585b54508f97e25e7f8a18a1b926194a688ae8ae8adadac285792f3d4bd)))))
(br 174
(br 155
(br 178
(br 172
(pk 7 10 0xb98df96f62c316cc866c85142ce9c215762cb9b4a13f3cc2dcff03cca1314284cd0bd0b70a13148b21415e50839c7994262830c799426687f8deafe0af3147f9162de27e629e642be2ce834e439e612a284b70af13f3ccc530597)
(pk 7 11 0xbd8bf97b1f45fcbd9d22a61532dc34cdb6742a6bf8a9b3adea2627a0cbb62bfaa60d7b62bf97b182af97d0c4afe062a7ec4b4e312af9b617f2fa749feb18c485082fc68b82429c23826683fd970d33321761a65bcc305bc6b58daf6a55f15f0af0ff2d5897d4950ff1b61c11a417a0e92f5c11a5a90c5057d99314950af2f4e12141165b86995f36ccd6740b71fe45b820db34c5bb521b6dd85b8db0db3353d3058b))
(br 98
(pk 7 11 0x62436ce72be54c3cc6681a4c305b8af38416e708764a82a6429c25e9d20a1126c4854c8538457ccd36d8b0c4ade66c2fecb81bec5ad25fd8954d1309f95362c57ccdade33670411a264e76d57f0a9ad20dfabe768cd95f382ceafe0af8d2daafaab854d992be3322de36e7ccccb16ceb8237e5fc2bd9706196e06962ca757db5069b7ec28cd869b7e0c162c22dc157da55cd59)
(br 194
(pk 7 11 0xa98a9b3a5e8a98dfab2b987f95315334a5ec44ce48bd92a709595cc6246245ec15e60895624696a41a654c850d8a9a15e4a952708305bf1bf1c2429a55659d1ac39c1d469834c4ab1234854866dc95cce136c15365d7f0bf9bf70573564a1)
(pk 7 12 0xcd8498749422fe5cc34dab18958c36dd12f55f05eafa0bd30d5f1f5a90a115e2c642817ec5b3605fb16abb12549c2066d8b5f5571bf2beb9ab20a130c2fa499a61632f454d131d25b857c89844cb7714bd1f42dccd0a992a1d27f839cff67c5f439cff13d57c54cbeb6ab18af89e8ff2f40852a4bf3b454c54d730ed15f5f5572558b384b5))))
(br 175
(br 90
(pk 7 11 0x163384618b185cc93384e90508ea2da14e2c6509c25ea7a0a939c6184284294e7085e85eada0c32f429c8b12670a7a768508e90931f44f56d30418962c7497a024cb70712c661b525e8fa334164498d49420d49266384f4932dc164bf6bc1bc58d7f3a419a2fc8716e1fe2dda91422c615c7f97a16529c0c23986193f15c8724d8b38495)
(br 98
(pk 7 10 0x4fc0e767d7d58c2c66659f0cc91633a0d2da8674a780c952355919917d0d49b63a5a50c1595635fc2fc12e509b62b217a6186d8d5986b48ac82fcbd30c132539b7038ce0e604f29c5a4db24c142cc81da46ae6b1986cf85e9d2c580e24c9b6085132304a719c0d291a4289f932304a71993125a4a967d6d)
(pk 7 11 0x5d8709892f5631ec14e5e87094246818646ab231260c445734fc222c5ac6cf85e8618638fa5647094274866818e6d982d484f4a118d3344ec5ecd5b16ce83fca70e7284c119d0a69a61febd8ccac6c5830ccd088b169e943108ce0bd19a4a8709c106d92a33263b52509d2b2816e34ccc91aac96d054b3215269830d6d0b7564c162d35)))
(br 180
(br 159
(pk 7 12 0xb69e63465cd3b0624db62c312ad9734ec1ce3cca10e71e6628b78c298b36cd35659b0d28d28dbacaad819b56c4a9420c556da5385854ec2dc36d9b0c50ff16e444e16258b0cd860acacb8cd8428de1651bc62982d2ab21b615216e5798a0629263a88f8c5234c15b583)
(br 105
(pk 5 8 0x2ae28a2da2caa2b76b782b2df97e0955648885658b594165705d336d6f66c5bd53)
(br 96
(pk 6 11 0x24c693140f3314548d227a334315592359705f48d1456bd6f18919755c2ca4448d16d36d6f66c5b436c61adec18629574edbb03498a18a548578a92341acc337c1935b58317b37a9d8899455fc08d315bd55da5)
(pk 7 11 0x15362c276dd94d67c4f54502a4c516ac4ada2762da14270a2208928c2d4a93fc534b7334186b78b79e60f355c0b28de439e6b7b36312312aba761595bc30cdf54dbd0e71e63065645146b55965cb690e5345485e81845f4a16ece12d4306c593b18305498a2b65ab12b6839d13515ab0c498306959f60d7f56c31617a5498aab8314f30628a93cd9b18960d6f6f4af))))
(br 185
(br 159
(pk 5 7 0xc567da532e9db36073b4a70838270b4ae885bb1616e0ed2a41b63b5a5724e75b583)
(br 143
(pk 6 10 0x1da35267cc19e601a6e9adeac9e6028d594d4c10a6b4e699b6b28c18a299f2760cf9a53055960d3516314519f694bf8b7b06f589d83b65cc514d14d2b2799a66182c65396d67c36a609b60cb8bf31563564e7)
(pk 7 12 0x54c3059f07398217d2da7995334dbf067d8b3ccaf016ee0986b181fcc766c17d31419f3156336c1b6a28cf98aacb4e739830c154d7f1a71832a65b82bd133160c599f6ada10c9a6acc98a33633669866cd33142644d4a909a91a579e61535645b5832dc5b744564306ce97d4d4594a9b2e16e26a11a549e62b25b46a40f37359b565970b72da2a6cbb3260bce33e332ac8c1ada0519823cd5919b62d357448716d58d6f)))
(pk 7 10 0x2da9d8bd8a284598abf85fcceab2057a6aceb06b79862f61161422b211a4a95ece84d55955d6f3cc16f5ec8d0e90ac97a18628c3a48d2bd9d4d4ff14502a5a53fc39cbd82f53b625851c31ce2c2d59830d4b56c4afeb181c2a29d262423e61b0ab7858433e79b16cd8cd86f9a567d3b55d7d)))))
(br 118
(br 190
(br 162
(pk 7 9 0x2d51f0acae662aae2da0b547c39a7398a36ac60314db1e6cd8a197339d5713d0629b64f5cd18b1b95b52f58ca905485f91a1126daae332ac8bf91f05f9527388f96d4bd6316d39216d58d2f02a4bf22c5b439d4358d91754d1)
(pk 7 11 0x57c2f56318150c17aaf8ea97b1d547d635345b4625630d16f425ec5b1a17a055344ccada31222ca907d163061abe498ac8ee4a818eabb362da979523cb4a52838511079952ab82f4c347c58cb081ceb6abe1cedaa7aa196a2b22f428c0e236d9f55ca91a5534c5))
(br 182
(br 175
(br 90
(pk 5 7 0x152738294bd30c0712f4c30c30e729c0bb21ce72a5434f447c47cbd062a7e27a68d632a52f)
(br 207
(pk 6 7 0x1a21e450c46a6a2b20931e48d314a71431ea286ed8738f50c1b4a24b7e17e459521834fccc831cbd1d430c6953d22ca5)
(pk 7 10 0x189062ac66194e1c16340f261b5606f8f5634c3664a504686dac653858d2f18612f584d12960704f48929c3d46295207930ca50ccb7e0529a22a5e33d416e152a19ea0a712c4698aea90a1a27242a4df0548f215939c97a7e7ab1a17a27637ca9011a3c8b22f4a712f2a4c50659160a92ddbf0bf13d0cb1647930ca5695b9)))
(br 185
(pk 7 11 0x3044d47911f18f6645146397e14d11f0b763d992a47911f0a951563644073b4a9fab6c18cc863c0b262a3eccb4aac88f8ab89da3e5f84fd5b60cb515b15b63c28c5648b66c31c1d4c536c60cac8c19590a51826da3e0db1e4b197e6189f8cc9632fc2c65f860d4d4fdc1011ac79834fca70bf2a59d05497e0f217e54a9a5651f39d9f)
(pk 6 7 0x316ab87d30cc10bd846adeac8146d2b1ead91613b30c5a8c7a8a0f22b20ff47d5b22d350790b1b1ea185e89a96a14e14558cbf2a51f39d91)))
(br 166
(pk 7 10 0xc30c51894f55f08f82a654a8a5fb22b985b8514bf2a45ec62c294bf2a55f13518b0bda8a5f952c8823e5499f2a6b9854c2dcc32542ec0e65fb7e54abec08f20e718936d730c5b063161ce1cec1b02306c4ae6afa7e1862b2e68e6ae639a12f0f567dd562cb9b120a2b62da82ddc169439c528514bf2a51f64563)
(pk 7 11 0x17e18360436d5f304322b783683c85f8da4cb3219d5bc2355f06d08d0a31559d08d0e70a32359d073abea1830c770c328d1f69573305590186afaf6d2814ada8c0857cc35eda5564695611ac5bc306b0abea1a7a02fd1f2a450d535cc1992645bc58d7b345910e718a11f6d5350e69a2c8818ae6b1e08d73451a3e08b63c1e428cc147db96657356545))))
(br 111
(br 97
(br 69
(pk 7 12 0xa10a13341ea9e945019a62aca9b8c107aa7a1b32bebd86698ab2ab62ae50d451159905359119f56460a3e0ff56c28c5bca11ad7b1590acb4aa68f13158504ed7d2bea1810614235ab27a8304650830ee3aaca0a11852c5590b7ac60d647d995f5452341d2a28508c286657d515cd564c51b46242bc5283c4bf2c59116f006d3159f6ccb119f4ed575f40da3883693215932ca557d35)
(pk 5 8 0x52847ca51452842941ea07568d4320ca14f40ea514a13a471))
(br 115
(br 84
(pk 6 9 0xa718a2ec4d4bf0af9760713141f97e2e8a2825c6f44c990cb1630bea7a2a86592ea2889a6a4684b825d4522c18c315cd0bb50d7d02fd9151428a8f8c5286be8de3fc44c57d534d4b1)
(pk 7 10 0x26a26a2a85b58506b4d447c6d08f835a8a369325f85955913554c17e58818c6b2bd13054c43564578899420a2b9aac9530b1825aaebea26588da628628bf0c52842b256cc506344caf11f0a154c56454cb1314a730433a5148d15e2862da32823eb19435f5452c4145264a730450c44814550c552c4972d4d1))
(pk 6 10 0x5949a8b19a2af8bea7611a143514182a1a6aac8688549962862869e98e33618e28d890cd1962ab7e528a18a70a29422ca11a4ba8628ccd057ca158ccb0af0cb28ca909ab3a58c0a95a4af50cd12c4ff)))
(br 104
(br 209
(br 143
(pk 7 12 0xd303ab4a60ab29a87158f2fa0b158c234c1018669afa51858ad214325c4d74c1635f43cc7f99a58870a5e33ab2a286985389f94a668be8c1ad20bf39d7309fad21ceb9bc621858d5f1635cc2ec669ea4d45d53430c5bc5fd630e11b55906258f58c30c515996754309f8d329c2f6b18d325c2b21a666b72619895a415762c6712f19a608619a61b3186d692f58d5f0b18b18ce0da06987edb85188d664cd6e5595cd65)
(br 161
(pk 6 8 0x564b689da8a27e5143fc372b798627ec4acab482cab194e0c1ada2da88acab7afa19a14a2e860d610b509772d6d058b56bea6a18618f58cdd9b61824fd835955f)
(br 62
(pk 7 10 0x1463784d4bd5842f42945eaf64b9862b655c2daadabe0872c42c4c305499a7f82a421cb132c638fe4583cc739520fe51982073ae662c6956d5344bc6942c4cd235654fd9d02a68994a7085955f2ec1c22c6afaca51467c444cd15707f54d135cc4d56132daf)
(pk 7 11 0xa2818669ade2ec970f517a3f855d6d0334971fd650ceacaa288e14630c2ec7f0798c35ec9714c2d2a28c4861b7ea68a2828cf55bc5156973455c0fe2c6299ea515690b5116186dfabeb68e20ac9a69a9450932f6624334c3594a71450ff0d336d650708a51d4bd12f444bf))))
(br 216
(br 162
(pk 7 8 0xab86fcc791f34d912ca29a2de1b6c79a62caa18978c88e763c50cff23463c4bd1f0610979524682489795242b3a70ad21573cc1628f9b616216362dbb384186b7a6a1fe30c1a6ce8162c7ac6e49b623e31eb782bcff1860a763ce758d9150d7d)
(br 178
(pk 6 9 0x2be15e15e2c4953842765389d95e428ab95f0589fe458d333415f4fd2f0669621fe4fc57a760cd2c4579bd44d9d1f456c1c2ada760c334c2e65382b6978c20e4953856347c3fc5785cdb358d43)
(pk 7 10 0x16ad5abe02d4b12bdab1ab57c6ac31ecf95e1c215f2d5ab37ac5aaebea6a0af049ad28f9521c21c215e7f9523e8c897d4d45a463d7317b0cd5a59f0cd0b1ad2152b98868f8af888af612a306c686186cd572be35b22b985486d90a0a936ccd5a58b3d54d)))
(br 143
(pk 7 10 0x60b3e182d297b1575f5351910b9b1eb48bf9731692e6e49570d30e75cd7b5654515f0a70af9165299a17e0f35cd3f1a62ea9a2b634caf89f81dab2b9857c29cacae6a1864cc14d436cd31745cc2bd431734fc3cd576bc5f45fdb512f62439d735ed65)
(br 161
(pk 7 11 0x14a1ce578cd1592bee58af863d910c7b22578152609b6afada1830fe0c360caf5cc644c1abe1bd15ec58af8c885196ac7adabeac215f15e618b9982aca6a2d257c6183fd7d2be30dad15f0b6982b78b78c5ad2316afb766d8b989f8af2944fc4ec4ed732bc950a70af2e6c7982c185ecc32e6acaca276051ab257b1e17d6ec2bd915bd45)
(br 62
(pk 6 8 0x2c4bb0ff31c2fa979831a54d561015e73aaebe81fcf30af39d7344c30c2c2b79732bd8b0b0a6a14a1fe638bb15eb285d8af515af)
(br 53
(br 197
(pk 6 12 0x2d21b62d21a630d7313503859d5a5656e5cf332acade0ff5353f0bf17f1fc34c5fc7f6dd5305faca36c16a9a8a6aca5e81766d8e604294e6d9a68886984fcbb36c29cc33d55f)
(br 154
(pk 6 8 0x17e34c5787a84a8992fa5e8518bd34c1326195e7882bec18af8235a531ee7ae6ac8b78be95f6ec6f58f5b4c1)
(pk 7 10 0xb98b985cd6d4fc5642bd13694a50af8ac9a6b98b995f16f18357df10a517356430cd37242ec3c46997a2e81cecf9df64434c57ae689ada7a83855915f18d5cd6d03fdb763c17373d595bc0a736d5934dd317317d23411a2956d57c15f6648b0ff09510aac95e70829cdb16f04294e6dab269b72b28ad8c7ae60b7b1e1a6acae6070b1e46ad20d355d7d7b45cc1e6ab830dc15bcd374d45)))
(pk 6 8 0x2ecdb0a315e61ab22b29a85eccd06d88534d7307f04297e1fcd354d650af27ea68b4861ade036d9d5656f5cd45)))))))
(br 97
(br 209
(br 69
(br 143
(pk 7 11 0x18b5945f54515f1d21465fb7629acf85f8a506391250ab22d214a3e84d4e918429429a3c9423a493724126709350951d20499d2b2abe5089d946218348b10bf99f4ec5945341b466b72acabe4b8334a2b2e0cd5655f17d33e0710ae5883c88d2855911c1595ccafa6a0da2d46f0ec8715f0de0da28d5913b0b557d352fcc505640711e559384a1146b48b78a2ac6be80e11e466942b484b8b29ceb9b9e34c77)
(br 95
(pk 5 6 0x11103497a7489a82c46d2f4c509a9652f412a5882c46d2f42dce73155b)
(br 127
(pk 6 10 0x1d71ce5b9260ebacaad8b74dc0b1afad3b861356ed9b5bc66410d6316d0b2b32bdab60cb4d46ed655bc2c417b3a4b6850b3ead8ad9264b8738cb0cb75cb76ad5f)
(pk 7 11 0x56cb70b72d424c2b2b6ab6cc828415ca525c24cb72545ec24ce90950c57542caa996a58a6a0a2ab26285083284ed855147498a6ac9302da08e65baeab8976ac2845945f4e910c564c565c5b429ab9af6adabe0a1aca9e814243ab2cd832cb515c1594d477135181514c554c58c2f6b2b7617a2ca508658951592842f21d5f5bc6f))))
(br 74
(br 96
(pk 7 10 0x5ec4dd2f0a762c17aafa8615f0695591dd1f34c0ee6689b85a8fac483789312f2fe3bb4a5b81dc1dd372dc16e6688f839b52ac90e46aca2be0bd57d6117d60414616eafb4aaca6a2fa23e6989788d5ec284b988f821c732848d1dd45)
(br 105
(pk 6 10 0x3b94e0f52dcb50498f52d418ab182fa0a6c5b52b29420b72845a9ea27abe0793145e97e0a71e45cc28d6f69c0a3565a703a94e2d46f3cc29c534bf075466b42a697d58c1e55957d1f)
(br 177
(br 60
(pk 7 11 0x1a52955928a31657d651451431f53cad4acabe857d3d1a93020ff4dca18bdb169eaca2e6316b48b9b02a68a68a2a5e2be23e5facabebaa1431811ea50a7a15f6954d0509c21c23b897897ab6bdacad688f83146f54c0a2a3e62b4a5ec62d374bd85)
(pk 7 10 0x34ae69429e8c08519c20439c21e8861422e65184c897ab69bb4ab28b285bdb9023e5892e62a5ebea8a0c51dc5389b8a717e12f4dc7728c59450c8d18a4b85381fe3b8bf5eca310c1ea9e8bea9a2a99a2fa15f5f42faaf926708be98a1a92225157d154b5))
(pk 7 12 0x24d5f0de2e6126afa9a5b80eca514218a0a65ba5e0772941dca13fc0de28457c2e657d4d17d1dc3b294c547c03496e0765289eaf9764b88f8628d25f8a18a1ab20cd29d5f15f17d1dc5141bd65285a508fa8a27aaf8a194511f57d7d1c416e508528e108e1fe538af8ff24c4bc5ecff1dd654dc23eb982853d0a75955f3d599))))
(br 94
(pk 7 12 0x3fc5f52f6149737a2be3567f8628a684b8c56155b4bda50e914617e31ce11431590995b4a33d431450d7d02349718a348519c2ea8508a30db0ff56c314ada5e33b4ab28da17d17d2853d28625e2ca5088f9267096a15928caf8628a32fc57c8f8bf2d4d30c09420498a11546f2d457c1467f84ed5b1948d11f34d650a30a31c417328d6f13b47c874d4c1)
(br 99
(pk 7 9 0x19a03c8ea509ea15f4f41ea9e8668c0ab6b2ac65a84c85f4e90b294524ca13846d049942024d2f1e4609425b82de50a3e69b0a0e11b447c1a650afa228f50384831bc4b8508a29c2498a29325a85f54309783b81bc89284591e4b729599)
(br 96
(pk 4 5 0x1848928c106af91f2640eeb28698b7514a1)
(br 60
(pk 7 10 0x1c2b2857d6d0c559414270b5a36829abfb4a16f31456d1f5b5850ad95747c306b9ade14a1d214a6292eafa6a15f0c56056504cada15b1dd656b4294508e116f17e37207724d7d4bcc56156302847759447c5f4a9adec288f8ac8265912facdade1322c55f4d4d30bf91f1635f54502fc650a13844307094223e4c8a51dc16d1646508f99a2283624b9623698ab2812e3896214e3149904ca2257cb74d599)
(pk 5 6 0xa10508eeb2844b320e7126588990509c22de57d4304992e284c558c6d)))))))
(br 69
(br 90
(pk 7 12 0xd5abe1d2b286b4934f417a2be1c2071384c0beaabafa9a8708a1b5a17a16e1f4b13a56507116e1642bc5ea869e92a3223029e858dad18a0b22f41625bb5a334126af9c274acaad81dc1bca30e923e498f20d6388b7854d6f4d42ca5f4e9314b10b726545)
(pk 7 10 0x2c6498359321652240c51a4bf1113fc953340954d47105bcff4d49918a2869e83488d143055d7d4d53b2f4e92bc11a7481f4f10e92b61ea788c25e89a86d28a26a3d41a63ba8ac893217e0b759489334a315329a314535350c51534d5450b28bea8acc82a81acb71d462b0a0c0abe2be5357d67c164a6b229a8f22b63020d4b56afb769a8ce93d5945bc0af66d6f4d45f4c55146d0b705510631497334b1))
(br 94
(pk 7 10 0x1731650b2a76abafa316126b2812a6cd7d55d350b287a2e61c49550cb515b09a9eaa69e22be26a09357d3d2d426aaf8bea86c09a614d6144f4499ea0e11ea9e83aadcabe0c56a57d5946d0a987aabe0b13857d4f43d456c3a5a9057c612557d385652d563)
(br 74
(br 60
(pk 7 10 0x888e162ca1814319d6b57b5946913713717d514e91dcb71350ab8de47c5f428a748c18763595e15e13b594d4ac6499c25a86949a9461a64d4af0d30279265b85b9351371c4af62c26e578694b70a72359d1f41451c4d30a2aae16aafa6a8f834ca705bae657a864c857c3025aaaebe86d97d1851a95f56359405b8925784bd63615a50773354d1c914d0b2a5e46ad22ae5bc58c2fc990d26d8615634bd7d514c5)
(pk 7 12 0xb2862a8a189624b824c444972c4bb0b297d314a3051aca0972dc690154b71a41dc7f83fc970aa5b91a4499a17d3140de3086a55f24ce10708ee2a96a08928c2be7a96e0e91dc16eaf9265a9a618e0c5595370b1ade1354ed5716f09a90eab8628b9a86b1a8abe8a1821c5180e4872dc610748c209eb061d90e389c22862ae9a82c82e6ad937164b7092b289a862aca13522426a43892bea8a5885b869a6a16e7a85957d514992d4af))
(pk 7 10 0xb28d329c1370dae0aca3a8cc8384930af92662812662aca2ca286bea8ab18da13513528c89047cd329c93038a860e229c57c5157d24cc525c792c418a4b82e657d1f34ca706ad6f5143165bd8134aafa6a0a750c2e6a194636932034c56c3e85947516456c56d631e4e13a4932d42dc2dcdb264c7)))))
(br 185
(pk 7 10 0x13f60c6f0254b7214bf18327e08528cbf3cc2fc8996539c1425b84fc4ec8b2dd6517e03b1bc16e3792a799d215b5b460ca98c1ab6b286445f9e6a2b821574d460c44d535942fc2de5f9e6a2b5e2ae26a27e27e1ecbf3853b0ab854b22589653cc1262fd5b39d1f)
(br 75
(pk 6 9 0x2ec3142c40ba73952050d6d57c4bd7d4f4bd155630b7a861ceab8498e756c2da594ff0b6aae56c9357c51457d6554c50c50cb70931452c424d653fc56c4f5c939d6309316f1bc162239fe11354c3355f32c3fcbf6ac8b)
(br 42
(pk 6 9 0x3c8bd15f047ce7644afada0cf962afafa9a87a84a97a1fe1fec48cfafa508e90888b70b71bd5f0afb1210e73a7e0e72f4ff50d3d0b71696d545)
(pk 7 11 0xc709e9961325f85f53d2265e9ce0a51850b71c2279269e88982fce10f514acc82b670942c2a7a45839d3d0e107d27e5ba5e0384a14f4930a18a616e57c9321c519fe2fcbd14315b4d427ead82f4ff1ea0c5b5670afa0f550d6d57d3d0b6abe2c6898af8608d30d327e7094213f57d434f427e3e85e9c20e1254c54bd6504d89))))))))))
(br 118
(br 115
(br 109
(br 84
(br 60
(pk 7 11 0xb963c17ea98e69729a86182048f2e4f505145917308356cafa3e5f8538ada3e07b47c932e475050d3f29c6040d5451115b4bf2145e43069d9b95b46e457d1f5f41b94ed6d025c61ada9d8ab834ab6a76af8e638855c530ab89730c3b29d7f0ba8ea5055306f0b1837aae3d89f8a65388f2e4c5)
(pk 6 9 0x57d430c7ac6a282fe3485846923d63047a86ba98a36a5b4172ba840afa2fa60d3b064d632ea1aada628a98214214b31a1326342be98abf85b4b30b996d5d4c563d6351541))
(br 83
(br 98
(pk 7 11 0x172b185d8975045745157d194810431636945d4b68b68b20555fc9f99305525c2fe15f2fe59b6ab1a7640a82428392b9ada17f574b684369458c24d7f15d2e53f0bfaba16ea68a695d15d2e53f023d6315458cb75d54124406f57f58d6d20457d350afaea0ba1556d15f0655b4910489860f847cbfae63b89a82dd755055366479)
(pk 6 9 0xb68fe4281d5750712cc910418298af96350c811fc26a2be08157d631fcdf1e447c5b9350f50d6a8647c644205a55b4755d4912e42644d49700b35fd6d50575214bd))
(pk 7 10 0x10a2fa0ea5c9820afa6aba89a89a8ead285b8b905cabe9a9821a22ea17a5b9ea1635d45d59931541244042a825997a1351e40499024282dae4ac62be58d75245412ccc525c1721825b8c785f4b31a260a86a285e81fcbb028628b4ab69225c9ea2ba16ea688515d30410ab68f20d13057d31499)))
(br 104
(br 95
(pk 6 10 0x2343c4314c10a291a4296618a28a0e6628da0c5264c10469060a2b62628e64294e0a2a3e3a86198a0a29163a821427e58da50b4c51731a758d4521d41060a6a16d5cd45234a9)
(br 151
(pk 6 9 0x4b81045148d16328a0dc90e25d7f315412a4c315f1821442eab085c9451892fe62825c2a46f5fd8358c2ea10ac1ac6afa820182dcb2eacada2a609e1796451f58d45234b3)
(br 67
(pk 7 11 0x29a09d8866290a0b6b0626ebf98a9f81223288d3148b08890a26a1b95fcc5194314f13043143d416d22da521451023ebf98a48836a62afe18aca90a78857c47d7f08fb32b991618a2e6a2ac61825157d234b30beafe0c157c48865c8fac60936ad5f13c1263fd8f0548debfb6e2fe2a42a43c4c524d3f17f0d9afa1e28f98a0a6a3ebf84883fc930c558d416ad5f25cb3051075091102629e20a28883153f15f1457f29d75)
(pk 6 8 0xba90a5e84884991633e9f98a10a18a4c98205fcbd2444c9e21731222b89a89f98a64c0de629167892611a0c1234c55f4b3))))
(br 98
(br 151
(pk 7 11 0x1790b353425cc982cc5aac60b558d5f5b48117502ed63504163505752445c92e2fa4c97a1535d439a186dfb0230254d7517f5b55f1891630b918154d7557cb516d2f216d57c5b5635357d14505d8d29669fada16d05f4817954503ca40b42a28d2adae0afe126126598bb2e563504a9)
(br 95
(pk 7 10 0x46867d3b2a6399161954eca98a984ed5d4fd83186408458a98bd0bd60c6308516a599322ba0590d23c82788f8b2459861811e428234aba27e2fa30d631412fa14d17958da52babf882b6b0619521c14ea08bf9531e48b0c797f58c2ec57c870d57d5d4a9)
(br 172
(pk 7 13 0x15d2645b49a8f211a2be4981649a9e223417f575631264890e09309110c5fc5b414cb6926234431142e6b68b2cc857c2351f5cd351e4a709113216d0d2264a721cbd04985cd3565457c9f85fd1f25c913c412e4586651f2bab18368c15f48d0608488ae4684984991a27e0854fc93244f11acb3)
(pk 7 12 0xf24984887130c23c5d8cb12e40834857cae9e2608338af85cda95753f20423e57c8125c27e2feafb5227e458a68bfac6a082feafb324d408a9faba5a9225984fd7306913524408558cf113f09fae6cd96a40b2a32e57c3043362987888a4889f84896a40ababf94e0b312ea099515b1dc57c09fbaeb68795cc7715f1415757f07716a2c657d417548b17f2b633623cb516117f58d4164c574af8c08c0ac231e585951995fd635f4a9))))
(br 101
(pk 7 11 0x730aca6a4984384391a2b29a96608f8f24b82052f2ccb912f09f861ab633eb1ada07329cbf1642345f89a88e4086186186197e4685fa6a05fb56b685f91a17e9a9028f8b693d06a57524423e5856d2044bc4f55f2ba4693521cb32d418c11f5b57505996a4c8ab93f29c18c7f57c0b329cc106cc9757d754d42da47ca72fcbd)
(pk 7 12 0xb30792e410611a59a7a5483c8990a71665a8645630c8ac6b684ec7901a91646a6a0f621c388a28b21835742ea2eacf986ad8b68a2b22b1a3e08b1a4b31d42cc23e3d83882196347c8730cb52a4bf0286af8f214e5153d13511f1d4bf2a42342353d02a545264bf2ccc1)))))
(br 120
(br 104
(br 81
(br 96
(pk 5 8 0x19617e5284998a032d7b5148d16f1862353508d12662b360cb21c24d5308730d73)
(pk 7 10 0x30c978978a9afe3f854d7f15363c56d2f6dc3cca98a1afa4bd6f0b6b2a2f6a289da860a2a829d85053b1894bd7d0c30378fabe892628a2842ada50c4ec47c1f4bd5f430cbf13b5ccc510d6312f17f25e4b858ca99862ea9786199625e8fb860ada5e12a5e98a4d4bf19c47c3cc32cc35bc54c4eca99963f8978f320c25e18632d6f0a9afe196b78fe37b3611f3cc30c5649da3e438ac8aea762dea98feb9854d7f0c51732c68f8f64bc2f4c32fc8b))
(br 83
(pk 7 10 0xbf86289523433a11a10a378cd2cccb0a1ab2286b18a089a91aafa3e7f88f8ab85d53509310a628f6ca88d3cc55c314870cd1750973157f2f423424466966659862fe15f1593155d0930c52f5752546682aec5a6a1632f4c52fd53)
(br 89
(pk 7 11 0x53447cff16f1433fc5b55f0b1abebfa8219607d25cbd30c0932c64ba7612e16325d3b3fc1fd530a530c154ae8b1a3e2fe58c5b44fd9766d3b0b784798a4898643ab2061a8a408bd13526409dabea090a5297e1974ecab95d0c15140429feb1a8ad69530cb30ccd)
(pk 6 8 0x2fc9d8f61350a293516d594ec8d1454bc4bc5e83f84a9260931ac66aae15f3fc31456caf92697a3e638da862dc95b42f48faea2762a6af8fe0f62ea2f46705d51f25c71087304c52fca5))))
(br 102
(br 98
(pk 6 10 0x58d1f4bc54c63834840a5e5b4bf3cc2ec58d2f0c19667991a16d0a3575731e614615d244574692cc2fc5181964fd5d234b33cd9b1590bb58c2eab1abe9790e2ba1dc4bc5f428d5d1a53b0b68b325c5392f32cc3)
(pk 7 10 0x1967985fcbf4ec4bc4bca9aeaaf858d5d15908fac6aeb2a0b1902518a713b1fe30423e7fac659a8a2baaf88f83fc8128c538514591570856540c325d6351481025c811644fc892d4b35b48d1452a62de0c72955f30c17a17abe95f3fc2f4c329d43))
(br 101
(pk 7 11 0x53807faf65191aa2aba0a35d414645a3e08d56454c5cc8d28cb34d428210a0fe4394eaf8b78afaea2fc5d45bc7f96647ca34d4bd0bf27a17e04888e598baa3e43ada2da5740dc896b19025191a1750ff5b4a315711a8fa6a5a822861ada1862beb9a6a2de0c19665bd5d3cc6a41415fc8b5b55f079916097234244c32cd5921c97866c9d91631e186b79734d45cc0b798637aea3e8ba84bd7521469019ccd8e237897244bd28cc5)
(pk 5 7 0x2c63045bc7730c8f8468a3066ca308d18659ab2628598a516d060ada9a96a1452041635b481294c52fd3b))))
(br 155
(br 122
(pk 6 10 0xb182f56362d5f1995fc152c88b9916a686885499516329a47b2219a0af99a979522b24bcc514d0c325e628d484386298666abee68f20c98d596e97ac606296eb1abea0854c2dc54cc557ccd2d575)
(br 94
(pk 7 10 0xbea7ab182cd2f0ac9b6b198a2f27340b9734c50b73341726287abe858d2f2be2ba54c734244c558cdb50575027a6da7e5282cd3f04a9c22faacaba628e68564c519a2f63143d5f418ac48e68bc8a931563505752fc15317ec89521663524a858cb30b36ad3d384b5)
(pk 7 11 0xa9abe2a62a63c97e4fc6941c25f8a09b6cf8182cdb4aacaba19731457cdb28254d7506643156357d5d0af8c322d75018a61ab2af9b64986546295922c6acca83849575427e79953214bf054cb533417ed29b6153334336d29b6ca8468b9abe15f69411a60afa62ab2ae82c61971bd9554ca90f3186153334bf1532d4e10b903348d664bd8b1afa16124da52943125f58b2d55f4f557)))
(br 160
(br 95
(br 101
(pk 6 8 0x5b4bd16d2948505b471204b50650812942da5e8ce96d294850204df5b4b516405ab4a40ab616ab78529c212e2dab798357d1f)
(br 143
(pk 6 9 0x1b613b5b55d06d836d6d584aea7eb9822d6d0c51a7306b6abab786255d16f2f2a28314810c3276548b99160aeb4ac18f30c194a6da7eb6ab62ea14a0f2276549b60a95b4e16ad5f)
(pk 7 10 0x6295d13f0a90c26dada0b729457418a9fadac189f8529b6cf9c21a560caf831ebcab62f20855e57f0beafe63ce158d4515b15f1e42d42e6af86f96ac68d182155d60da54fc37c2a42153f5fc1beafb2239a18a18a42b82c7ac6b6a761c210ab68315a30c515d0a51521c251adac1a7e18a0a91c262a9a18a0493843090a14a5aadab1b4a0be98a5282956d21431458c5b56118a5485296d214db5d4bd)))
(br 90
(pk 6 11 0x7a87a88fada2be5b8af95d15f2ba4098a6586282a53b01755b46f60d1f1433d4c337c0ff2cc30c9fa3e408c532ca305e830d3b58d6d0f50870872944bada04b902b691a3122da1e4592dc5b4c532d2f)
(br 109
(pk 7 13 0x598618204852cc4eca557c34424416648b12166b69ea12f64caf84896eba97a14a548be95d15f15312f2dcbe8aaba85d4590ba94a276a28639ea4084ec590a705b5c90f5794556a4574b6a764090a15f5d4294bd06f16d1753b2a45742f4b705eaba2be17a518c995d5fd6d72463c1f92f0bd2dd752456305f46f5fc5b55f1452da428a696d0ba96d58d933d434abe8af8528d286f2a5635b53b1e4c5)
(br 151
(pk 7 11 0x146ba8b705e9226286291619f5b411f5b48d2045142e56d3147905b55f5d430c598baabe0afade5990a2de0c547cc32a48b0a685eafa2c219324440b56063926c99eaba98a2fe34a3d5910d785caf2eaaeaaf862d8f0c54ec28c2b6eb852b4abc98b3d42cc316102c89664686453b13b60cc789d85d84775c3128c851452a56d58cd1)
(pk 7 8 0x1662be5b818ab18314cb5b56f0689521a22a452baaaf86a35a5740c532cc31feb1847ca916e0bd2dd6357d7f09d9521862ba0a958d6d4ecc50c7a760379225e98a6588f847c9111f2a58919303146f5fc5fd3b58d6d344a3)))))
(br 90
(br 102
(pk 7 12 0x3c821579042af266411259b5ab6b6a0792a4f508108557410a1969f966cd9fe16d4fc2a47307a92ad696e13b17958d5d0b08a603c922bcac6baaa608f9025f8cb0b697e32c830e0ada4f563027ab68e3aea40a7e598ba8d189758c1164b87a9523996e978384b308f91a0339024b98a6582f419c629020f2224a95b42044a821cdf2a5753d4c3)
(br 101
(pk 7 10 0x6297f30c186b684690e9e8204c705994a0b71796b5630c716e1862ddad5b4590b691f25c629022783891f16d08fada3896611f13f2cc712f43d45856d18a4090e9785c8618619beb682f41c4812944701cc8123425cc347cbf)
(pk 7 11 0x11157418e27659a7e978d7811ed5966619110389665ea7a061952b6862c6a55d2548b1530c35b45e4ab95319c0de9d92f1862baa9916cc8ae868d7923e153574856d45740ce61a7ad2ac612f60c13b5b52f2cd3f2fc6042cc4d0874440b330d3d3d4df)))
(br 186
(pk 7 9 0x60a22529a230c2c65c854ca521430c2dd533340757351f17317356c356b1aa6bc87ac885cc9e8d230606d36c32c8fb46b1a5e04b98a3346719612e2e51f30d7d0152b99b6418408a930206347d634bc1b4b1aa614a1522e51f30c79)
(br 154
(pk 5 5 0x234234850a990a3c85b454ce11e4a91b92a63320df5b4a9234c1)
(br 98
(pk 7 10 0x2fe3685285f48133454c8519425e54c8502a4c3302d5a3e3c8548cd0205a51e43442c6664a5204cd12c30d7f040b4a0cd2051f0810b3344852356d08f92a2762042048523eda8ac8332ac90a47c8d6941636a58902a4bd68c5642358b47cc35f55d)
(pk 7 12 0x2a4618888338b18468c322d5947cd10aca220814bc61a9a11aae9c21522c24289f99a1522c66acbf99abe810a688d5ac21666f91a0ce16347c7930db908fafa25e0c32a425e30ccd205792c63c93f5341b6428cb0ac8ccada66a229e86586598611f4bd6312f4fc1e40e63c868982df87058313b58d2f0658f261ada10a0d63c8444a93053d694a5)))))))))
(br 122
(br 115
(br 94
(br 104
(pk 7 10 0x56d9731e15e57c2825996359413f1655f0b956d6d0b696616662b1e97829d531575b41fc598a0a5e2ae504af5942cc2cd2f0adb720d63146f2bd8f26a8980c23595e021c81314a768c0992bdbf3c5590890a18a098a37ac605311f504b3244db)
(br 160
(pk 7 10 0x40abe14eb6857c8106d1635d447c23e59922b68b1b1e2dcc54bc097af2b196e15b25c163094b71fc16d0de5bac6978408b92bcc50adb1e69a260fe27e4c85355f1631dca114309903faca50814262a5e0a13157f1bd6325c1631fca19420591fc154c50978a607f1546f284b70a10a11bc9705b8a608319c34c5347cb3244db)
(pk 7 10 0x6589784093521c18a4b8315632a4db0795753140a12a57547c18aba9594bc25e4b8ad8438b194e50858de507b5d4c52a4db68cc30488a1314244cb0cb98a0de6590217516eaf84b8a993f204cb4bc15eb984bd631570bab12a997322ccb0adb1e69a260a125c142629521631fc163226ba9425494e31a1523684fc7f2849936d79)))
(br 104
(br 166
(pk 7 11 0x34c8d05fc5059d2145d045b1e5648d31406993233aae0d3214368b9ab2298b48699321be5648d5142feb1825d6317b22c8d4bcb316909326a4881ac6d1a64c95e069a824284986191a05d2141b49936c5f0b318f4bc1fc214d307f5a4db1d4b906d8de8ea1136fc47c756446507d0db1d56916305e57316645822cb364513234a9)
(br 182
(pk 7 9 0x23c5a834c5a91e2d20e25a98a5389789f8a08b52c65382ae429b6d58a65986282a9661722fe4fcb321456c2cc63c2a5692c66faae898618b19662c61669fabe9791a0c556c2345983148b2bc18a22257b7e35ab20b191a628a09572cc2042a5112bd130af95233a2b6bc860d632b6a095e2be2c660d412cd2f0194810a0ac6bf98a111194a906ac9db72a096605048358ca71412ccb936c6d)
(pk 5 7 0x264c50d344c514a905646d59459455d13195564812cc57c55d130b30b31ac16a15337cb322d132358d)))
(br 98
(br 166
(pk 7 11 0xf21412cc166a0a5ec78e6ab2097504734625412840df734bc9423a9b612f17b17b2355922c2a656ca1097aca061942d1aea45a6e2b22f22f28988f9955648b0b68ea163624a136d730c7ada02bc9309936ded5b59f0dcadabaa82c28ab97b04698644c6dae60c08f26dabe9a889875099179036cc30db37dcd1b4751e422c1e4755a4186498db284a9)
(br 182
(br 46
(pk 6 9 0x12f56c44c979022d230a25e2c844d73204b5654059b9a2c62ccce94e36abe0971e56937c57c1e42e4db58c0a757c10a5986d94eb18da40825d5b61541)
(pk 7 11 0x2a429c54b9a25e29cb51590a713b09d94ed18864d55f37c08526ad483c92f4ed5f5e412ead8b18d286a58f58d6570541025e152d59860971646053537cdb57c58c2c6598ad823dc158caf4bd411d463c08b0ecaf56c205570814bc0e20d64090a15e0811e5a50da6181e857857881694790af8f217f57dcd1b4df5648d))
(pk 6 8 0xafaca2fe165204af1575e42d26f8ba15b2aeb28458ab94e2d255cb35e47944c21414e3c83c8da654c31451651b45947937d59)))
(br 92
(br 109
(pk 7 11 0xb303f94e3c9be1431852ed412142a40fe3c863c8f02a4c356d1f644df0a7056c68da51d47937c14e3f81e4812a5915e426458c58ca71fd411b426a0b2a08ba05ba822c93213214e0bb504996a40b19323fabe508da09330c11eab8478da53857cd31520fe0912cc2a43f94e3c8dac8854ad215215234d890bcb3e07a03f9be548daf6abe508eaa6812f58d950a91b4c307f0508d21660c358ca11d4a937d3d)
(pk 6 9 0x222548e68a111a11a11a444a94f479025c5a8f2468a6a261731d437d3d0df09fa5ebc825e3798617629a6346937c79234b332c2ae0429572cd8f53513030c2be4fdb32d57b20411a1424096a30ca94f4d3))
(pk 6 9 0x2042a53d0ab82ae478c895b5e58f5b51309b90210256d3f017b2048f68db357d3d34c0b23c8458df15f15f5b52f2cc24c548fa12f20457d114f4cb)))))
(br 109
(br 105
(br 160
(pk 7 10 0x2c60adb1e614812e40a356d85051b0a4298a09963c5d4308b18b70b194e50b66408b1858da92e4d10b1b1e28a2eac294262a9a16357c0a323e2fab6b68b795f0b715f14d8f5d458c2c611f2e55b63c1666959157d6d1841d55cd630b184bab6c78c886b58f7541322dd916955f5b423e54cb1b1e17963d5f5d5b316f18b57c6b45e57506cd755cd9d0ef56d8f594bd)
(br 97
(pk 6 8 0x750d3a6e47caf9721951d53d0284875bc2855f09310e10eba98a5e819c29c5755c55d1f0dc91f5643722f8b2ad2cd8518e0ad2a9ade0a9081284c557ccd)
(pk 7 10 0x6281a5910a157cbd05358514d2a43d07058f27aa990a0ef534c502445a469255650b18d65bc77aa666854af25382cc5d0a3059b66b497a17215b15b5cca33342f41222e8e097a15709763cb318f29c75335695942ca102ba99a2f40f4598408b333428c5997ac881de5197a0fe03f90a5388f1d42de6d45bcef794873356954cd1)))
(br 155
(pk 7 12 0xcd0cd25419a979a21de1be668d60c31de6691e2ea16ea68488811655a42a4618f26698a13f2dc534c50668af8668ee15f11ece98a22aea18a2a4594cd15f4f5630b1a7a0a33bccd654c30c08ea15b1d54d15b3bc1b45d55b314102228b2823cc357c07ab2b8262851856d7530cef334df0a71753bc5a49f8bab0a6285953f057d9d3140971bd8b3bd7504fd9d1240a68aa3096e06b3bc224b71246f16515f4fcc7244bd504a1)
(br 80
(pk 7 12 0x1b41b59f0b18da2f2ba902af8b9853828ca72045e42edd31b5753bc514428bc93f18958c6d14527e5d585314754b2857ceab1215f31ea18c55956303faa61a518f05192e97b12e6ac62a6778a996350c644312645b97542e59f57d750c79b91bc35231e5fd891b957c6f53431eb182f2eaabea6a7e0cf8fe2c85b95f1240930feafb3e638a9854d850a9b0a24b160b712474cc71916e5631bd75244bd)
(pk 7 10 0x528bb0992cd63016642abed4a9a1021856a45fcaf9634ec790c48dcb1eb199317f2be15b1c14bca50538de40ac69d8da0812140c7ada3c8da345631632dd4d31464c16e379221120fe4c86298e0c514318ab285985f5b5a903f8890c52056d4ec6f06285b8fe2c81acc51bc9158cbd))))
(br 97
(br 105
(br 175
(pk 7 9 0xa9314872f42341a2468bd0950451022e48d1e5a35645ec1261525bad2c58538a105385bc9523ca110c12a5b85a91e0b52042d4950b513ca15eda34f4067234d111f25423e4a8ab8bd19ca10358432841652ea62862af25091e4080d64a825c8123d7b2dccd)
(pk 7 11 0x27a2b256c11ab98cd05099aacaae8f85a85a93d234254888408205c1284142cab4eac99ab7817328d97173173204a755c6540a33459d5642b2438564c50889422f81356755921cef28cbd040b36152564b2ad204445f21ca30a192a5bae66693d5bd53))
(br 120
(br 102
(pk 7 9 0x3bd95097850abed587799b5157915f0a99de518d699515f1ac62942ba86285718e1de2a63142b6778c568d750b98baabe218356baabe35af250b6611a175081314a108116d1644bc4f45958c8d6543bc199344c505923c8d07788f234a70ef2be1753bca7199314a168d59)
(pk 7 11 0x8d09713522c5d43bd7928cbd0978fa14d4bc5155923422c3bc2346f037aea389465e98a14a14d5d466429465439a36b3246ada0daa6ab2629be08b23415f1b5996fc1531164097a2eaac90e2b2135062916cd8deb780fa5eaea77824b060ac98abfa765182b251822cc5295750baab22bc3143148b2954d4bcd1))
(br 155
(pk 6 10 0x1574f597015d5765ca314d0b54f55f14d17529a628bd9520c5564a691a68823c628bf862af650aca2de58c4bc17a2eccaaea509de19929a468c099929a2eace94262ab20c758c23ccaaea2342c6af878d6f4bc972dccd)
(br 160
(pk 6 8 0x2f45085e96a0b6b06ad8b9b4e2da14d315a116ebf8b6ade5184981648d16f204c50b78bc83c902b18bc97ab696a1262c6af8b29750531bc1162da9d822d6d194a5164c53452f)
(pk 7 11 0x10c8f3344f42da40ab66f8b68102b6b669e92f0d491a3343356d0df06fb66b6a7a3cb3206b4255d96c5971dd6640b24096e66818e47d5720497ada2d2102b2862cb6a5eeb823cb68b73346fb669eac606288618a5b99a17a0c5204cd5e40594c51532a4cd205b337d75)))))
(br 121
(pk 7 11 0x27a0a93345bca709e953174b52dc28a5a85482a44a8d65a82da54a226899a1892553d23411f29c68a9a0adada5a91a0a69021726885b96a4699a068a7ea68334b914e153334b52dd7514d0cd345595cc2345656f054cb74f459454cb7334b50669a619aba8638d31750a7234c5534d14dc12f6cd650b33442de5b847cb90d33142d41469f92668ab6b684fcd30d3314166978978adb3e14660d3f24cd153541)
(pk 6 9 0x9e8548ba863aca4099a0b714247c335795d4bd09e91a03f8b534419ac88408b483796a48aeabc90ea98b785d56f5e411e6686cd654f42f429ccd5e55f2dcd3)))))
(br 102
(br 162
(br 120
(pk 7 11 0x14315b2c64681025ab5a58823e6894608fb1e28625c2547f5bc8b15d304b30b52c42d447c31c8b12f304d1294f30575595bc5a4028481164bf3145ccef5fd3b03b9fe25e3fd7b18a2e617365c3fd6f284ef32c32c34cbf0bf0a1087356b79a60ac9a6b7b3614a1a6acae6a98778409632fd3b55cc3)
(br 105
(br 190
(pk 6 9 0x2bab2847ca92c431428c8103f946589a22ae1651655b5a75bcc336c18f5ed1f030c51b7e0d12c41a2d9868af22b92e8faae17969c2d58f18f1795b4cb5bcf3)
(br 185
(pk 7 10 0x16f5640a75656f2dc0ae77865d595bcc3009715d575651f0196c894321d530214a321d595bc47c2dc21c2148d2fcb504396203591a5f82c49747c813458f3cc2f22b8aba3e23ec78ae85b844952705b95bc20458812a40adeb48d380ce194852c4a747cd10a723e2ca18d21d9b08701ac872845f54d6f30cdb)
(pk 6 9 0x6195d564594db66c60436cb3065d956ad7954d6f0b70b50735c121d6f20410204ba3e409a2ad825432c812d412a409a2b79e62c60853bc255e15bc5e45bd9d16f47cd136d8f)))
(pk 7 10 0x34625e2d453ac611a5d43fcd13cc2c616e9d87fb46bf8978408b33fc5b4598be85087518a40af23cade6182dca90a107568c8105b92a0ea142359026187f8c7a7615363c7f88614225e54c16e63c195bca32143fc5bcc347c8b02b2e7b2a1868fb160c34ed7f0d18519a223e6f9025cd8f58ce1)))
(br 158
(br 90
(br 202
(pk 5 9 0x5faae1e632cf10709fe54c17b284c30979c2528bf9fe1fe15d3a4772dd6503598617d34cf355d37)
(br 178
(pk 7 10 0x4a85b8be9c234d6901465eb2e5b82dcf334c2babf87f8abb66c585b8ff604be9c29b84bd9908112a102255632dc0d9ac6d497d21c0bf68cbd2dce10528d1afa2fa2958b28425e338d892e29458cd49b15f4bd30c346a18be8d1b5eb18cc861ac6332aeb16060d9758db11832c6d1b662fe60d5b3fd5f)
(pk 6 10 0xc095f294be87986ac97abe619960fab1612f6ad7d57d110ff0af9112a4c317d0a932c2c6afa222be1420b256c57cd32fcc305498616e979fe5eb462be2be7f91157575)))
(br 111
(pk 5 7 0x528548b28a557cc30a515f0e136d5717b0509c2c08508619fe36d990ff0a136d5d59537)
(br 97
(br 178
(pk 7 10 0x53468d630b32da14d68cccb1637234697ac6af8c086059b5bc08f16d21d9b5bd7d05eda3023c432058b2855f34c3bc32a5edc12ba4681c234cbf0675cf2347d0a312e74b465e858cbf8caaf6468b79a63b86658b1a358c5f57b0704a768c2fc97b2a708df96f1a308f0d636d8b57cd328537)
(pk 6 10 0x1963029b8b78b79423c41c234c9516f06b2842de50b1615252aae9bb2a17d4dc888509960e957c28477a6e0a70b68ca519de78854d6f14357cd32f43c456d3765457c3fcf157575))
(pk 6 9 0x1e22fe1a66d8595633fd370798db4dc36c222afaa6ba854d8b0ff58c53816e45b166980f35bc36d5f62cd35a42dc2de5b9e611a05dafe469fe3e85b8b19fe0e1284db29d375955d))))
(br 105
(br 97
(pk 6 10 0x54c302095142409113cdbf55c54cab9de02c59566c28dbf55cd3a3e17912a50823dab47c2c4086408b115d5d4a103164094247a3e6286286acbdb165085e8409426d8b75955f)
(pk 7 12 0x57c2c56544400fedab16bdb66b28af832a40ad2b2aa65b86cc813cc2be7080fe58d5f54cb70b9a7e79aba13738412a2ba88aa65b8284950b992af38b48a10af942aeaca23e589b6538588b49c215223e10a314a31524681acb987f4fc08155c9747cb13cc16923d8f0baac6af84085e92e32a12e057d7932224b66538ca429621462f4588cd89f95775c62d5f0d6b3a2558f5a56536cd1))
(br 120
(pk 6 8 0x2f45cc55c27e59b2a4685289faba344c53cc57c55d950ad850902b9aea32a33a3cd5d0b69022beb1aae19d5642c42be4386552f25ca1204cb314c3)
(br 155
(pk 7 11 0x18f18662867d7956c3cd57052aca0c525cdb016ed6acad987f8b996e79916d587981695ed653fc63c1a2c8ae67991a0d9af6b280b9b2a4a9c2314a736c2bab99e650a7e1e60d698b5ed7915d254bd0628ef36c57cbd99506b4db868b5697af2b4aca2f63a4ae82a5fd18f18f62d695e4bd25c1fe1864a9de32ac88186348619bd204a90ff1f425e6d95d3157928575)
(br 175
(pk 7 11 0xb28c5aa64596e1a21693440861115948b62c68d6354c87062d5322cb73840d160cb1aca7f85b82a4509022dcc501a4811525288f85baca3a80d6528432846c51f3147911f012ac5a3e3498a1feb2ac617a23e6888f97f11f2555d16d3423021916ad5b3fd795d4c3)
(pk 6 10 0xb682dabcaea5e8a987f0a9b1e4fca72dc29c1ac539a20a934454ca70f32a6b992a054ca722d9d15325e3286885b94e4aaca1be2541e69faba25e14e429a2629c22da5fc5ec47cc54bc54c22dbf55cc3)))))))
(br 98
(br 166
(br 115
(br 84
(br 190
(pk 6 10 0xabb2a2c62be0d16ad7309358d9f15f2c65cd751fc0db5b5a567458cbaa8a17557c6246556d1b11b12f58558d2f)
(br 80
(pk 6 9 0x21c65c14e398ba032b025f85057f44cbd0c09412f58f1bc44c438368f218614e898871410da3c8d217251434d41089a8a538ba49836824d5b5d407b30c911725e85cc2fe37b122a823d5b2e447d45174db)
(pk 7 11 0x2f51368430d6904b8689262e62bef2bb2ba8ae84b825c9136c344935d5a509305512e6f8f21731a55fc29d8f1bc2ea58d2f24d410a294e0c356c2bc56d410871e5130a7043b12d5b1e37821c794d5bf1d430c0c7aea49ae689861a5e30a2f42b68992f63c44c936945b45b431eb9a8abc8588fa05544c56d75174790ad8978f6b685ccb1adaa285fda51736fc56ca9b1e3783b83fafe0b9a8ac7c020a714c51487174935048b)))
(br 54
(br 190
(pk 6 9 0x5e4b9aae17355d7f1d36f45cc33acf8574f344d570df067cdb4d4d2adaafb560bf99f5657315d2fe6055f5d4504d28b685b4b9962a29a22feae86c46c54563c1622e46a59f6c52f61563)
(br 80
(pk 7 8 0x53829d1302e91a5f8a9963352c2b1e1866a4694734df70447ccb8c2b7eaeab214e172a084581248b2fc2c65f91f575592f4282b185c8adaba6157515d024aba172a097ad2858ca709730c2f2c086f941695c10b91635655d57cdb)
(br 69
(pk 7 10 0x57827eb9953614b104bc972cc19444d5b2bc162504b30d10f22ea2ea51563504a71740f23c5cf2822ea4bcd115e49b1e0bc96244c2f23caeab9816254c795d55f4d45745383cb8219d3823c8ae9e2bf85cd9f068b1ed28d29731451b55757f674163734df19b5758523559)
(pk 7 10 0x972c458c23c4b823c4bb9a6f8f212224d412cc153614790a0b92b18598db4fca70a713509257b7e12e0b32a668d754d44d45649a85e49a9222be1ac4b9626d986b986899f26a33eac82c4d11134d42c42c59f125732341626d85896325c4fc4fc689624981e45c89f82cdeb6ad8563c75505a9))))
(br 66
(br 104
(pk 7 10 0x3722c47886958f5042fc2b26994e26a1d4af6fc34c1ccb31620538735fcdb0a70aec786958f1d5416a444c2b6caaea2264bd790f108d2c4515750af0b34bcba8469624985b42a65fafe358adae62eb1e0bf226468ba9e29a853857b7e37e56d9502cc8d1659d08f9661285cca70cbb36ae85980962c91a539a9654435648b)
(br 174
(pk 7 10 0x4c867047d9508f9bf6557f5642be2e9b65082fe4fcb71164c85648b284226684411850b1a3eb9ab246b4a0aca7e5b8a1017f21c5d0bfb3a46ab250916b485f8898899164984586957f44cb719d15f6a457c5d1851632dcbd36d41)
(pk 7 9 0x16328458c0ba2e6ac8864591a2e69a86d82b65cd4522cf115f4d42c45b4f10b119f5b5692f57909fada2e65b433e5d57f1748b16d0b73844c8815ab1745906db3e1a5594baac630a132d28616051746d8695852dd6d2f541)))
(br 72
(br 94
(pk 7 12 0x2cca982cc8b0972dd691a5060d9d5655d23450409f9411546f1325b8b336c15e36d412c4b905faba0675592fd5d69409bb4a37aba1a55641ecdb30ca10ae80ee3d9b60a62fcaeab2619421865b417e2bd5d565bf15d2dd6912417e37e57a262ea116b6b1e2ea9a82eabf8ba97e5081a85989a6885fc44d976755d564f1)
(pk 7 11 0xbf96e4588983c4b15d53512f12f2bcd10b6a822e61594dcdf282ba84c8db0adadaa0b4a02cd5f37d754d426a3a8d284ba5e599a20af22c9a8459352fc2fe5b93544c5fc30a5a469132e4857d3f6755908fb4a34a4c9b6ae89a2fe4d4684ac822d5937c564d16941042b66744144c5fc2bebf973675595748d))
(pk 7 11 0x6921c0de5792e0d218f2bc2aebe966a292f04a17a28a14e2bd5d1a4492342fa2348b01f57522d3507d37a12eba97a5881a5e50cbab22342eaba2fa116116978bf0cbb3aaeab25e94215b2e6a284dd750a10b91d44cb4a6f85157334a2ea28a695a95b541050aea15b2e6a29755045d12f2da56416344c6f0b195b22d5937c2b6bca8a46817322d795142b62da1a35b5cd57cdf1a95e5754d479)))))
(br 109
(br 105
(pk 7 11 0xbe8508a2afa15f5955d2640932a5732fa68862d5f08513f6158f0b1b1ebe857c8f15d264a150412a24d691570a0a8ac795f15747d7d0c7814c812e438240a8aa094223e6142c6c7afa1632ea5c82e6b4b8261545284790c7868ae6b48615416a44fcaf8574c2a824c8a98b116557458cd48b928aa094e5090a2e8be8499721a21722be63c556a4850c0ae663c316af8725a563da90c711f30ca1244bd)
(br 95
(br 60
(pk 6 9 0x284285cd0a139aba8514c290a1c217361458dc1514a1504152d59410e12b20e0b02619be1c157d7905d54534ac2829430c8f3842fe618c7ac6a2b82a0942368428428a905095237a82050473614a137c4d)
(pk 7 10 0x57c294bd5f46a42daafa3e141244bd02825eb12a98bc95957ca110c122368ca90a0febe8978c1afe30631297a822b20e12b2d2b16af85fc4904283f9225e8a1505a906ac7f28430c2e8bd2a57d10d6304296e0f35cc4bd5f28417a4884c8a7214214b707f0f32c6d281ec9107ca1504284152a08caaba29c850a912229cbd5a53f))
(pk 7 12 0x37c39a3c8b712f5f57507710a2e6c28b68694afafeb287255f5cd6302da352d5a5e5eac6be84085d0aeac64c84882da4c8aa245632f4b750417656cdf1a115d25e1796055b615751ab18519d574954fc67c17956d8f08f8b29026155b5fd451ab15f5fc654a2ae65e428aa9b0aba8518978e0afec782d297b16122514e08c75fc970b2a5e2ca1a55947f5fd5f15f5cd631830ceb3e5d57315d0d986755d704851759518b1ab2be5fd2f58d3f504a1)))
(br 121
(pk 7 11 0x978ba98505899631d734fc25e4593f13f28537055c5cd834fc6ac9fa8229c5f43685097d0da5798670863d7315b47c2d2b69a94fcd12fc2bc5889793f0598a70ad913234af1bd9b0df98f2bc2c53f5cccb0a709fae6499a2788c784a91a28a5885757d2bc1656a53f2b60b6ae6a0850485344b10b29414fcad88f80fed9ae69f832a3391f29d8f2c45d5d4574344b1564d3)
(br 97
(br 54
(pk 7 10 0x1832be5f49b8af95d26a0cfb56afafa5f84dd750e197d23ea0b0617d1622baac942af9be15f4bc60c0b158db34bda9097ac6be84bd7d12f2353702c57d22c0a54bd7d0b1b4a25ebaab25e825ebea825797e25e2c6ac816328da5564bd3c4d1)
(br 70
(pk 7 10 0xb1057aae2b26989214612e2ed7d15934c250d10bd4dc2bc33ae8ab22e67485e858d2f6142569465447d5915f4d40459e2d09d21a6acb3a16360d5b5749116926a15e34c564b2822c2cab2ceb8233a1ab56cb1a5ec2b4a07894158d2f51479)
(pk 7 10 0x57cac9a6175564bf15f12f25c6a5a15041bc2c8d288f9a62494212e2be699522b20e252826a578ea0e217e2491648825d8304b88b21d5f1de2be0a3564974bccb15f1bf564d33c415e6f92f06055b25eba8de0b728aba8ad8adafe2c65d55f4bc0a52bca93454105f4e955c2f42ea5e94606e4972f2ba97a979a216228c2c44b8a358cdf81352c55f5d412e40a5e458af92f5f4cb3c47d)))
(pk 7 10 0x2c644d5305eb065b85a4ad8c4ac637862d6357d2f17d0ac92654c979429b82155f0409be50831eb4a26458538c190a14e3c8a08a990a4596e2a610a2f56907794227ec2828c5918f1b44297a2b606356d6304297a5b916a08282d48b495922da515f18f5046d1691132c637eb49161465a559214d14bcbf)))))
(br 154
(br 175
(pk 7 10 0x792a615d3a42ba4596e16224cae96d2a6cc96a0f20f2a983c85743cacabe9a66d8469751a91835b4ae865b320a990e1a16755d2f5753c454c11e36b562da5d4cb2d42d4122aeab22ea0f12445490e5e9a6618b9856d6d0df16d56dab30c2da6197e30233e2e6575ab5f4db018f1d4871a31991992d57956dab5b5750cfada6045d4b90cfada5ec8d564e7)
(br 190
(pk 6 9 0x6e56d5bc2ea79869d6f36c1cd63d7539d430bab1e1955d4e758406d9ceccae60db5e56f5743cc332618af06f5975b4df0f32e65f9ce1860ca91a699e67482da6f8f211e24cc10265455742bacd9521e4d336d57)
(br 185
(pk 7 10 0xbd5bc2b2b685bd7511aae9e60a95b43c9b619f0b516d1e48b2fc3362eaa997ec785648d061829d9f5648d6741752d55b08d10a2d5955b45642fcb55751f39c1a219921cc356417516f2eace986ac97a0bf34417ec79ce30cab839cd10af1bf5bcc35656d02bd832343bc6fcaf0ce8a9916438698ca9a12bdbf5bcc308fab223e15e5d59721ce7574f1)
(pk 6 8 0x18b564316b7830d595d4bd0c18ba8adaae0bd1bd2bd8b674c35bd5d1570655595bc2fc51ab60c3565573cc31e2b218658b7ead85786098f5655739d6d))))
(br 190
(br 115
(br 171
(pk 6 8 0x931b4b1030dbf6cca18de037c972c46d72429c578655990589be162579a2d98162359a20da2bc8163d130d119908d3446d0f357559)
(pk 7 11 0x564d588fb2625e1951953455950d7b1752ba32a575595cc61461430ae99be15eb9b1e30a2e66146fb1e15d0fa08112f2a45319924dab5fde51bc326db96d0d7b26c28c29990d3b32bc8c99cb1ab615b35fc0af5ccc296d24c5646cc1b4db72410ed48b69857dc17f1b5c925dfb0db1a71b37357330ae994ec79622b22e60da6555963c344c282d5856552f47d63))
(pk 7 11 0x2baa08bf8f10bf9e2ac8b785bccb58c12606d24cb158c34436868ac67892e11f1b4bf4bcc30ae8de16d58c58c790b996f5945cc2c4bf05090231c63cbf96d2c49758c6d5042aed287256f2ba2e9a66d8c78f10c79a6a18ae869ab22cac7ae63925646fd852865b56f08d0234bd902ae95e0b144dab0409d2564d355cf3))
(br 174
(pk 6 8 0x6547108516f3cd13034c8d6543cc2c68f9ce11a2c673834c813ccf15cc5fc1c166cf35bd6956447c32aabab216f16f66cd328416534d6f5a459458d7f504db)
(pk 7 12 0x29c57902344f10b482fcd175d8f1ab54cab9ce0598356379ce1e42c4f15e48b5a417e688bc8f21ab705415952f0791690d130a7898615b09d9bebfad21626557339d590ab8ab9ce2c611356cd15cc0af56cbc9ce4bc36c58ce70b19ce4bc8d7756963c1ce68aca2de1b6c789d8e708d01be3685da5e9d8bf97e6d94ac7ac606acb1b1e7385293b36c79047c6ac5d63ce70972761631b45d36c810b504b99d09717f39da92c46d345655056d)))))
(br 94
(br 154
(br 120
(pk 7 9 0x15f5642dec4aeaae9962ea059982ac91a6885645cc2daafaea2fccb5741a325d5f2a61665d42eacbae60a717c6b56454c2cc912fcd139c28c698bf0bf0a1b7eac8b699b19f5f53b2bc56c33acdab219d0c16fd5960c2cc37e43b3aa9ade1d21d210e33a46ab260821ca98f61d22a6ceababa8d357cc3)
(br 115
(pk 7 9 0xac8b295950c34c30d9f56c574384cbab21b69dae62a650c2c2589530bf0b69a6c8ab6bc8ba82bd73564a98ac889bc20d325c16abc95ec8ab668b1e2ba0ca358689621661665797eab82a8b68b532ccf860446ab21a26d98204396ad9825cd136c23417c97564d30ae8cf94e2fa4b8ca54c1625a8659521860a66882d4cb05aada6890e0b3344db25dab5d55f)
(pk 7 11 0x54cbe834abc9cb21418654d792a4650cb1d20b132c889535d416d5bc31abc9626582a6ba90e689825a85bc63c33ab7b02c885bcc3565530a69a20c59a23f8a18bf23eab8689790d16e56f194db0b7826aae6dafa0b12e42e42e48b0956a42d43397e618d486a5ab5f43441fcb9194db0910a997ec882d575322bcb0215b30c0b56ccc32c40ef10ed585ab5261aea1a21a25885f467372619b6b6846846aba08fa9a468c130d5957cd3)))
(br 174
(br 175
(pk 6 9 0xc586a4a15fc30cbf0a13841ab30d8b0c35ecd30509a6316b183fce10b49c2c592a2226096a030cbf68c6084285b81fcbf285a334d8b1830e170479421436cc162da958d650cbac62dac485981c4ff2d4684a16a575)
(pk 7 10 0xb6869aa613f6155915b0b795762c7156d0c4adeb281a6ceade19d595575659b0305ab5bc312c596d2ca16d2cce74fd835a42cab18b28bf8bfac6379422b21c250b360b2afeb18acb36738595630ef2d26d9fe1de16365d7f54d37))
(br 97
(br 209
(br 80
(pk 7 9 0x18b2a458ce114326eb786085a5575642546cd6519636d6357c1525f4e706d95216556ce14dc304ac8c58b2adeb1abe978708604a95d40ba9b6b7abe1220ea368b5385630438e214658d5b34cbf0cfabe0cb56ca1850da957d751431750db2455f58cff)
(pk 7 11 0x2eace87887096a748698176d5ac2afa8630262c1c25a9d21a619f5855f50c071750b505497e16a11a2d5373842fcd31658b0788d35bc57c39d633fc1755bcd33bd43058d652ea5a85a8c08bdacab1877aea9b84b9e2748ea0ff1e2659430e13a48b))
(pk 6 8 0x1530e956c756143fc58c50cd35a458c1816ac50d635f4e71b56515b2ae34c3163855f05530230670afab18adb0a17d1a6c083fd97060db365d5f1855f563594b5))
(pk 6 8 0x7387396e302595c132c122af8509ce698284810a189357d3f0e734c0d357c2be4a8518d356ca1624704af8518a7284812fce1))))
(br 158
(br 112
(br 105
(pk 6 9 0xd610ecb847b364082f6ca8b36cd3f04fc955941952855b1812aed9a6e2ae1455bc142caaae4aafa799530366c697d39d6d0538be92a498bd97d1576cd650b29025751162d5f)
(br 95
(pk 7 9 0x2de798b79fe08159456cff1575f4a1040b461954bc2dd5358c32aada7e0c34bcaf4dc12f62c57497ac6b285982fa39839aba4ab1688abe25e0da0e654b820750731748707314e13f6546b20430c56caf90e14eb1916508ca9452cce7)
(pk 7 11 0x16556ca9858d654bc1a50956c583594b68888352aeb5e4bd6558d5f08116e06f952abafa17d21c0b722cd9b16b285f4930950978ce23c8b594a10b339d5f08f0438862fe3590209355cb312f19f0b355db34dcaf040b6660c5fd7d15b0be92656db30ca9422dd2f0df126a9a6e2fa08f6cd65024da316922c5f468db36a5652841b360dc139d5f58cc3)))
(pk 7 10 0x52abe618469ce18e13f1542842855f30c9568c6642be2a60e711a47abeda9a65baba2ae12f12f654c096e16f0b731cf334d3717d17d28457431c930c73fd6557ce917d0a132c0c33fc408fa1feb69ce0afafa618e750c06b182be9ce1e639c57c57cff704cb234f1))
(br 190
(pk 7 10 0x950c104a9c274abe2e62f2b78372b6adeb2a8a0f334c1955d4e763c39ac785b56f0ba9e6c79a6b28b6830d990b14459f0588ba9862da7d5c914c444739821a216e0f6708b64ab56afa861820e76acd10b9b325f81666595e1ce1ce1ce10e799a6469a2c889d812a469a67984a88d15f1f4c33a557)
(br 174
(pk 6 8 0x870c30c33a557046b36073b36cf97e32a66432cc31950caaea799a6b78698c317539d1f5cc049ae6709d20e92e43a47d02cce72fd6d3046645cc0e13a5736a58b2555f)
(pk 7 9 0x5bc2deb9874abebc8898a2b460619724aabeb28899532ae16f5d4ab9e23161ab6a5831110c73a5790b95d55f1f41a26085f85fa3ead8356bcab617eab832caf0bf0df0b132d1f56cf16440de2fcf31ce02e55b2fce168c366ab81ce7097eadb2ab9850ce70c32861912f2658699a2469620ff18617939d9f56cbf57d6d))))))))))
(br 159
(br 110
(br 162
(br 185
(br 200
(br 160
(pk 5 7 0x2c6534db0ca9b6b785191f1d202c96ab2b621a238262ca9534e106aca947c1ab534a96756d)
(br 104
(pk 7 11 0xe703670182a4b17c5476fd6d0bf0930cd2fcf334c126a681b32c4d36545354736c2c45f9ce08523a1ea24cb136c17e429ce35b161e60e75eca90a3054a9a538bf0cd17e799a608d66cb2839ca907999aca8df8335955a547534e147c0f32c54d085594458214a71e616529cff33543)
(pk 7 13 0xaf06f085594b73cc638698d89e61ce16e79b660b756d3b2fc286d2828c6ccdfad2c7a9a04096ed28dfada3820b76959d2841a66d85d9ce8faca16938a2d2714cd03851d1ce8f873a86f690a23e5c42c473aae16eb293205f5a4705656743fc6d862c7f8db2a4cd5359529c5941b12fcf347c39cc785b85b8749c2d8acac380e09025b84a9c28e90a081116d88c586c56550cb71432a499654b5)))
(pk 7 11 0x2ca3c42ec458334ff594b50b298a2ec34cf150466c33270aca1c20c536c0c528ce116e7facacbaba0d30e62ba70a8214339c5359b14d3b40c72a4d35046542e25486555d31432a4e96e7382a57150432a6ccc51a6e98e617e10a5382854d1a2588a6832a50a9a54831d1f0e97040c5575956c4654284a953485504e136dc9))
(br 160
(pk 7 12 0x56c28eb7b227983d56f18b2ca5bc850b714d0a7142b4a3e549b617f0db615692c61475a4a90a93226156f068db55fc4bcc2ad206885a892daafeb18c58a3ad2548b28b29d2ae8c8862d2f322e28654c890ad88c29653a56f704e10ad8bfa5eb483cd7f5940a1195315c15fd636cc6a4c58c3869b1ece87094d33ae48b1947644352a6868cb762c51d9d4bd6d)
(br 195
(br 174
(pk 5 8 0x1710ff1a6b283a565056d6566cd30b705baca7487386d87496eb2b4a5b4f36ec34d3d)
(br 218
(pk 6 8 0x1e6df99b0799b36fd9119d4bd6906d8e763c1e6bf850cdb1cedd8798e76457155c19920424ce11fed18334a734c0344bf0952ddab5fc6b3cd65)
(pk 7 12 0x9e8b78ce93d5a51d1694bc1c22dd3b5940b7165214990c8aca37670d6f29cd30a303f9321c21b6699a25f8ad86756552416ab29b3254b73cc0db6fd8f1bf25e322b6a9aa18286c88715911430a6a86c8b7e4bd8f5b46ec644284475916758f0d15356913d051b4aad9b3594817840a31bb2dcf33660a30a3385a31a640aca2ca0a768c738db6ec39d3d55dcb)))
(br 180
(br 174
(pk 4 6 0x2de7f82cacd9b6698b29852de0a69a53159b5fcf3)
(br 111
(pk 4 5 0xa195e0a932ca31bc36240829d7b50ce7)
(br 104
(pk 7 12 0x31e38a1fea6b220d7b22708bb0d31915956f6c467437ec5a5e29a0a194e24c2bc693840e7534a723485645950b10a35341c25f89d8e71b6538146978b2b2214e249c25a90a07391ab689785f9e639d7b316fb9023161ce14e7f87f96214667432d4d2057b0385a34ed7f6d42f62f68fb221e6191674d36fd47)
(pk 6 8 0x19d29a316614e10595636d4a3b760bda862f8cd858c8539d8b5642f6c78810e716558db50bdb3aa3b220e2b1e1b13fd652041ce15230a40b62c88e282dd636c52f654b5))))
(pk 7 11 0x3fc2a4574af054afe5f8565b55ec15eae9a67982a497ac618e1a257a8617e0a932c2a49797e689e62f663c0a1154694812146d4a958c0d896e2a48158ca196a2f636a5482058f50cdf17b0bda3e5f84983848147d6316d50cd139d91)))))
(br 174
(br 178
(br 90
(pk 7 10 0x181444f30409fe6280ae4c9d21d2668888ca9871113343cc6284444928428c81255830bd3a47d2dc58c07d2dce96c41fe2cb022e62e6c1860d734444dce91832220612dce957e0b0e931207394288b2a13d62416e799837143a51160587042b8a0cd6551102548160c3ccc18605c16b5c50a3624c50579fe0a31f4254c52dce956ce1)
(br 96
(pk 7 13 0x24c2c650b5e1a92848d1a903029b9463e8ca30e0f33a5370b199a1fe5cda9183565a51dc2e660d3b2b20469e64a9d201d4631bd5904ab12c094206946b0d28d6d69320fe4a9b6197234cd01736a48d3cc953a47d6bcb70c084c8ac942d79b62b62b6e086956f564f334c2e612ac096e19b4dd590c0b06564e702ddab1460d48fa578124e92dc8d254ff02856956421c604931a42e6518fa0c71a45fcb707d28c9936cc5)
(pk 7 9 0x15f69ce90c60fe32a19242b4a7981a55f015da53848522c5085b8db05b90a0b722cc53843fc6d83e995085314b765c3843fc6d98a30e2e67993b163195306b988d1f4b7694a30a69fe18a26ed48628ea6d851828c95534214892dca7)))
(br 90
(pk 7 10 0x18e1265b82dcd305197a1265c51160d8b15707156904a9467fb069d98a12a12a1c2d696e0772dc990c08309c25197a748385d5062ada768b68c3b125b8ad8b70bd23e0a921cc511f0b4ed0b70c596e4282a4ed21ce12fc1f41fe43828cbd2dce13a541195062d990af16ed890a70824c5d8604932dd6962429c16e2b926af823ed6a760549da4384e8a92dd8305b98a7997e0e157c2a4b72c6182498624ca96e384a14f4e7)
(br 98
(br 112
(pk 6 10 0xa70459461fe5391a024c692546f0c08615735043064a9cea686d83ea82183254e7654b702849d9b6a088d28c234085255831cc234a329c9d)
(br 101
(pk 5 8 0xaf83c4409e6bf84591a2d21fc2c6c297f304e70bd0a9504a302848d3cccd)
(br 57
(pk 7 11 0x518b7024d5f1feb98d39830bf2553b6b40bf8d21fe4693a0768d26d9527982a4f30548de6d8e08eaadac3b0617f36c60c9305486936d1f15f15f3fd3b69d8902dd835b436d5f0bf18336d1f0b9abe1836741dac1b4eb6a76a08af813ad597e7989d8af84c8a932a57dc904c93ad69b6b987689905084c96e6d93a17e548a0b4e17e1522e26c4855a5bd60ce7)
(pk 7 12 0x13a1da0930fac197a5482bc36c9365c28409d8e24383b471276499b65485a42dd9536c9d624690519e61924e81e67495e7891a08b1b649858cdb2a4e70db07f94e0db29d3765c33433240b5a17e7385fa82b68c58698cd2355f02b29b9ce6085b8c71593c436ccd28416e4385b86f60c1835053b0bb0b724ce758c6993a1811376246913b39c4ec69b3e0631764383493b24d832a40439b65e9520f3276c391a03b56d60ca9504a311da7))))
(br 74
(pk 7 12 0xcd8b7b121a6afb4e1ce19931d890429161ce5b8604c4a9a50952708708709520c7384af06485cdb12e2df95216e16ea699a4686741a43ccb19ce9b96e3c42fec387f83ccb196e73a6e5481f4b70b762c1f42dd8b2a4e16259505bb2a16e2a4e10d30bf1a62be2fc111564c10f3334b711da70ed32a30616ec5ab2334890bf1527091a18b5642dcc185b84f4b758d9515f565a70bf07d2dc2bc1f4b70bf0bf2dca962ce139da5)
(br 66
(br 194
(pk 7 10 0x362362b98b69114f415f675695641c2579d20afb522a8afab219217e549c215e36c3a4549c21d2cb8708e90c095223abe34b3617e1832c6ac85f9c2d2860c6b1a73065f8c19a747d6d039a7a0a91ccbf1bf1c20ce96eac8e160c6b13d1c22c6ac942af9ce16d0db385690e12da20870870abe7485a416436ca1704e1060da77056d0b091f5b4412a541)
(pk 7 11 0xa90bf2ae4443246c5ad0d896ec1ae6c58a091107257f50472466ae6a694206694e0a69423525fb36a09b62b626eb78578cb5ccf334c0cd6b4b70ff0f3284e115917e040b06399b608136c9e95217e709ced285789e9521a2362518d895216e6691acb8b08b4b3a07a4c95a59d6b45cc61d990c1b163e2cead2316549ce069d1f71461c2fccb675c95056d))
(pk 7 11 0xbf0f3284142af97a16e1464686985191a8f839d3d0399b634981021ccb57c46ab25098204c9ce5f85781cce72fc0e7302d385f8e65b8132349b669b3a358505a70ac982468ac8db34d1f0c108d564438a30c10b739cdb2849d))))))
(br 120
(pk 7 10 0x196d287989d8f3504bf3b432c0aa5a97a3cc2bec285d8cb2345652f3b53d13d17351c57c285634bc2f42f55f15918e2b262cbd04695e1694bca9654850a70979da5e98a3124bcc094a7f85882c4a932c1624e86894a5f8af3cd4d)
(br 180
(br 90
(br 158
(pk 6 9 0x11d57c55d89069b6635817a698a396e8e82a42cad9b0261ce10d9b9a382d181fe4397a6b5a5475892842ec12ac18305833663781eadaabe60d872dc0e729da33fd43)
(br 178
(br 196
(pk 6 8 0x16f38417a2554315b1f42b6509433842b6408f2856c816f42d0811810fa4ab9a62b0609539c2b6ca96e2c61a556cc547432a3cd6f3852f)
(pk 7 11 0xd698a38418a655b318111d6c5c156c14219a21cb134c0c21e4950a10cab06a190a70b220e29c29d85fcc52865b825591143655116d409796e1a6c8a3a04a99ad986cd432dc6f450e0d19516f785ad6c41461c9911b734a9db8a7090a0b733468c669c206958350cb708f88f99aad8bd98350ce16551120402548538432ac198ad8ab61b10f30d2b66c89834459550d73))
(pk 7 11 0x17cb1087116738126cf8c5abee280c529cbf0bd3041ad6c4609897355b68da5097b661c24a810224ab61712847092a15b0932ecc50a3b0270858d2f2dc5d6241c28f8c4a8ec8b2a2b62b65f82a5954bc25e4088f97a08722cc1862d954bca91c42f647cbd30424cab8abb2a1ad6041c5d5315895b51d)))
(br 78
(pk 7 12 0x39c32c50cd12c42c439c5888d34411a798db67d9d0f5054a8e6fa7a040b22ac82bc66b167084684699a1be648a18235910cd164a10a39be6490217e4bca90c90af1c534a519c231eac83cc8d334d10b71b639c32479850caf39c39c8f858916708cd0185a519a70baa6892aca89784bca132439ca0b821020d20b71a4e10c196e36c816540b996e40ada16d7242e61b64096e5db2aa085f8e737dad3154d)
(br 84
(br 122
(pk 6 8 0x1b62f6af85b860cb739c6da9a1b61a6a38738db2142f6738db5359502a96208d2159d0739470a3325bf0db3354d34451cdf)
(br 98
(pk 6 9 0x32a1161cec08325bf654850df6941b65899a31e2daaf85b58133aa69850498bf39c5341c962d576f4db65427619251b066f8b68ceb2a0cea765f82b6d9b3a33a0876753b19d5347336c855051d)
(pk 7 11 0x14739cdf04998f67c51cdf0afb0619d51cdb5051d0550e1644504b70d12820af3452f6fc1577156d17306dd5b0dfaae539b64bdb36742aec5864b3ae4a3aca824d1d1470bb39c2dc335910b1384db0738709b6c585cd471475ed9d475950c59c20f31ac39cc928e3359534495)))
(pk 7 11 0x30662830662b6a42aca5b439c24c6158f57d1d1a53442842bc8d19218a589be1461470ff204a32c406d8ba234b10214f323458a9a1c21621112351f3cc204439b6b2946688b28b29a20d3654e108d1a2143344b13fc57c50d950b9aca23a0c5594b16545909daca2768e8146b29c2ca92a5b86742eaca10610a628315652dc16e7a8698c5594b161c5341a651d9d0a10e12554d4746cca18a1b3a29a33658cc3bbada863d4d5cd65654db29ccd))))
(br 102
(br 198
(br 195
(pk 6 10 0x2225f9e60519b67a8df1611735940a928cf536ca72c4068906538c73fc029258a863f906539b605346956547cd12fcf32941ccb08748748d6b283d45896528c31eb9839b063598b14d14d4754329cb7)
(pk 7 10 0x28c2c2ca96eb185b8509a61a6689b61a62c25b8d13cc0a7594db0418658a76d4ff37c08329cff16e16129abd8528b55b5b507fb06cfb46af829ac196e2c2152a69fe0e15340853854d47420cd6aca6d87496111d1d75945308e96e4a88e85b822d43444b0acaca96a0a30cb21c1955351f2fcf30c70ce8d629a0e160d6532aa194e7f8a18224a72c4474305656fcdb34573))
(br 192
(pk 7 11 0x58c34cb19b6021cdb16e8e822cb708336cb1535730830a92c420c28cc50832945345b4b09121a62ca2caa68d99ea3f906589b61ea2223d49d9165942ca5cd4d474b761c2229e91d017cb761d652d451c31428e52861ca32c4a93fcdf)
(pk 7 11 0x65ae2da8214a56955907f9be08d3d461c30e5ba5e88ae29e81beaf829cdb0db57d876756d0c71a20cab1eb898306d9a6c394e1a265429c0b129cdb6cc36ccab060a52fc2dcb53cd871ac2f6518db0db1be0d9ac6bd8475a960da357c72c7f86d9a61066f4cab06c390203fc5b96ad6a221fe61d9d5cd65)))
(br 96
(br 192
(pk 7 12 0x2dca71cd7309d98a548bf8afb4e6d86f86d8508b0a8673b0e9e830e51d3d15f2f62be698da0b726457c76942d28af92a15f61ca38af8b6b5ab990ac28c2822b4a0db6b4c1876abe2be69d875b4c50b70b769423e0e7114c522c314438c3962cf862b06b68c38c49476953d2d51d13d07398a6f816e6d93227a5380b72fcdb6cc2fc5b8b69c16b4f315b60c6b04a9a356c1ced9a7a1d53826655b60d8961d65)
(pk 7 11 0x13d47423439d1f0e71be9e82a4565a557c72587074a92b9a3a42b0a17a17a05ea86979dab680b8b4ac3aae34a37c2dc4f4a750d5f5b43cc5b83ccd316ed2a928e96a06cd49474306ceadac3839cdf0bf85fdb35251d0c1b3ab6b0ee5837ce916133a306d491d2de0539fec19beaf83665b8b792a8e88fadac3b12161352d6828cd10498b6a923e9872dd835cd65))
(br 178
(pk 6 8 0x7f95f15b61c3a46287058757d83024c69ab6d983fce961d3d1710d31b361d3d0e90d30b73a5872f4290254b70b727a9bb2a0f36cc3cc4998a1e6698d983a4953cc5b46255b60cb761c6b)
(pk 7 10 0x2f46b460ca939c30ee29621fe0bd3fd870bf15b2dc7f87fb0e588b0943143143444f514317e709ce9e839c5cd5b0bf57d9f049858d95255891c509969458d952a5831873060e7306c399147c306382af9da2ae0b76ac60cbf57d8771461c57c059132d69166297ec4ada1fe1da2dc6b06cd3756d894f51d))))))))
(br 118
(br 120
(br 98
(br 70
(pk 6 8 0x598598cc8dfae2d2b3a0a715f2cd9d3345e42ec599824bc28e59ab2a28276389761663060923048f966ceab214e1e6598c13355d)
(br 59
(pk 6 11 0x39cc4829ce71836245cc6542f2c1b1217322d6d57432c2e6cda8eab90eba8a6887079b363d99a2b6978798538b339c29c2cdb30a50e72cd7b66d59)
(br 191
(br 15
(pk 6 8 0x2ec254a739c4ec6cc276d197e7387389d9520aeb4643ae6c18e609112a1596cc8b048ada9d9ce5985f84eca90812842e64599608b574b321cf3)
(br 4
(pk 7 10 0x17e79aba3624ec0de528bf15706f18576d592cc244574a132cf366c29c1967991613b21cbf504564126b1a8a12658d4d4bc22c29c871b309db465f85642855d21d831cc29c2b2d18438b9916658ba95929ca10378812845d82546f29da924c2fc08758c8112a12a28e24c8b73c6f022d755651f2cce7)
(pk 7 10 0x65a5e1ceb98574870a717e2764382ec3664394eba8ab8ab95d68cbf39d731cc5041166159b11f5045053b21c2764382b24288b21ca717b2ba4a9ce5980decd916054b36504872cc638ab93b15d2545143494a15d1eca12fcf3)))
(br 202
(pk 7 10 0xd4aea0592ba3997e2c69780732ec0e2379667392a64839cb3073aba9b8599635cc0cb5cc730e707394e1ce59ae68f8284a9166142659e6388538a90a73342e6ae85d12f2040f6174bf2a4a1534870564b339c56cae87396625e79b0e29a29aba8574575b160c2bad48688957557539d730638508a90a51ac55c2a45d16a14a378f65f9e60379e6366254871a412a22db139cb366c35)
(pk 5 7 0x2da649e629a668af8528de9423354d09d90e1892fca112aaeb06031d43604505635352f)))))
(br 161
(pk 6 8 0x1ce13d39d5717519a11a334a718931c324668c498e798ba9ceb9831d2f1891ceb685b5a54f416d60ce75d55f)
(br 84
(pk 6 10 0x10653829c214b339d3d08b27611f39c83022c37902739665f9be1ce16d32a73a7a4ec2da9d97e648ca831c738214b30bb1411ce59bd643afeba8a282cc871952ea739162da5153b2fc58c58d4502edeb5fd754bcd1)
(br 175
(pk 7 10 0xa086256d4c429414aa0ada0cb21c2d4e712c2952f70412aae84384089939d6d6ac4c426250a5e05aada0b516d215854c4cb0b3126649ce9e8688c717532c5244f45d49eb367f8378a5175505b32cc6b4738cd0e719ad5ae63f8c282d48533434419a4296610aceb4a19a5b45b5a50c90b5142147214b332d854f4276b185ab060bb2540cd22ccb2d5a35748d)
(pk 6 7 0x2b60c12cd5909e866ab259832d2f26425e2e6509961714f41ac5e547564b3305450e702fce732d730cb09d0f3534bf5044f429414e2cca5674cd2356d)))))
(br 155
(br 174
(br 175
(pk 6 9 0x6f284214e736d8b1ab17952417969de518b2b2c69cecd86a4565a75d5a3175066ccd29d9f066cbf67cbaa3a19b3347a4db62d730bcb121b65d5730b5312a48ba85389e9265a810a60b165e5a739d63)
(pk 7 11 0x58c6f28432a1527094218a14270ae6cd814e59ac60ba9665a8d58eaac6d398a3561a7315a30db0629b60b7284754c556c6358d8939c1ce5b817516a4a98a0c52d58939c6254958c65c2d4a699ab99fe1976542842fcb502d4492cc8738416ac49595bc16a638d58e98708b5624cb8de06698a5a98e1c21d756d892fd9b55c16664834a4299a5a8c282fd9f534e15ccf3))
(br 186
(pk 7 12 0x14204994ed28a139c5cc79849858da5584e72d40f3285590ac85fb4a79b36668b18a0856cf33d4312b18b1b4a73b4e0e75846955963cb70b5163195534e71612c6a08a08b197339cb714d0ff17136cb98292799025cccd6548eb2e3362c631e3d82cca766ce75ec58c37cb50a714d68c6f858c7b15b69cdb285892a456416a4ab4617967d730bca82b18738474c968c2dcab82cd8539d634f55f)
(pk 5 6 0x529b60d3abe52ab22fe1e6b88ab8b88d2ab242a3a07a942548ab85a9955251d634cd)))
(br 160
(br 162
(pk 7 9 0xae96a708b68b6ab658c142708aebb2bf90a0e70e7214c509daba70b6230a5741ce66d5d7141852fca907096e62b621ce574b18ae8daae60e163d6d7254d36c39c0e170415273adaa6ac6978bf8b98b99ce0cb2fc2a46b57f39d635b575)
(br 174
(br 95
(br 90
(pk 6 10 0x69d6d1c23cc384a108e90e11d1895b58337c51c292c4b06709520ec90a6249898a10218413b60cdf2a56d0c18c1a9279861dad3069d9c223830ac18c1b6a708509965b8ba82a4e716ec1832c8720c21c314e72cd5f)
(pk 7 11 0xb68c73242e8af8474a35b4694af84098b5b4755d427657d730e13cc74431dc10708708c243bca1021c2438ba1c209a535e56958316d0c928c2845b51f2e57505b4f316d19b3857367c5b43845b5d70ebb62f2b4ac1834eb6946ba90a073afec28c19a10e710e2c64593b69d6d314a9))
(pk 7 10 0x60d8562416e18a7382a59d325835b432c5a86758339c8e839da7073b92c1adabf8214cb1b10a12a41c2d296d214c916d024439b4a549426281854eda56c432ca4b125a88f83145ab0ac48ce8a49a72a4183324a92d56d5d4a3013a5997a3448505844d2e42cca9314214312c285d4a68e65c8a685fda57a4624e1244c5284db))
(pk 7 12 0x2445bd5f0afb5a17617273bd62da1265cbaab198a12228e1e6b799616332cbd1832c66396e060ce769cafada16d2fe73ac6068cd9ac258da75fc1ce5f9be1662fcd122c1b639a39a5c98ab1837da757ca105c851b7a6d8428bf9662be8e823a5190a085614b35b4c92dca9)))
(br 175
(br 90
(br 186
(pk 6 9 0x604e71b52e6b0829ce712f1ce548538c90e70bb4bc93314b90abada1854bc73ac60b70b74bcf52ae1be508474474e76a41ce65d632a4b36bc4bcab8c3837dd560ce750d3d)
(br 174
(pk 7 10 0x638b70ff0ff2cc7108d1c239c314b18438e70e112c46966d688e8b30a4a3a378b70628255d52345b8e673b065f81664891a0c521c5bb8a0b76d51133468c0de5995718318362cb186690a2c633298b468891a04aac630a1666491a9884c49318558da339d3d)
(pk 6 10 0x27a5b437c668c186596f4bc0b95852f3356d63433412f715b50f573425e7a8c183d54373424d796d5ab52439c18e36660cb312d2f05b89632c2cce70c54bd89065b121522cce719ad589782a4bf624b95b581)))
(br 100
(pk 7 11 0x4bc5651d14d0b705d1812141ccb74bcf533411d28416e9799a1af3d40f52848139c58c2dd1d5eca94f57501c25492ad286585659d66d8519b06958b69d6313d2eac1821d9b1ad18104a926c5b4eb184c4bf04693a65b06f28614dfb4e14230a4e996d19ce38218469410af29596148d4755d)
(br 115
(pk 7 11 0x58c58c36d3d284314314a15ec1a55b425eb691160485161314142c28285855e4073614b70ea5c815215239b4a42a7aba9821821995648502b2889b6428d1b4e17e11a42996196215750910a910c1cc4690a13d21575784a11790628e632cbab06306316d3ac6046af214ec2b361963762f2c5b4eb182a4628e60bf2349e996c1bca1962b28881425c9b64ab1a05e97518a43819447073284bf32da36955d)
(pk 7 10 0x32c3025cb0a23a235a5027670a221c242b4a16336c23a31a598c491d69585384a1058cdb2844bd7b5d4a90cb09da5e6d836d89022c8732d1d097bd210e65b063981523791a23a11a32d5d1d415236c755d425e6d88f2948311123a08536ca10c5234b33042345b432d7520433aae8ba8ae91acd8d297517315d60c850c519d12c2f2ae91a9da3a2da196ba862a629790e3722da9785d4730852cd1d2dccd))))
(br 115
(br 185
(br 109
(pk 6 9 0x15d085049aba628534ae8ab98216e16e4e8cad28535451e56d1cc5d45d47315b2c22ead298a1752a45d56150dd3)
(pk 7 11 0x1b13155d06ccc1a861525985485a9261265996e6482842ccc90b35eca91990ca8b96b5612d4c50c19663062fe60db30c1a3e598bb314584ca8b0b660c798aca839976a1ba60730c196a1fc932c26299643aea19623e28a468ba952bd846810eba952648ba85844c8ae5a85d88faea4ed63314b300b7655610c5316b6aeae58b686482d595315750c4b0216abaac2d98ae8a38ae9022ba62b5a9d80a96c4b50a92dc2dc2dc9d0b52a56d575831ccbf))
(pk 7 10 0x18a4f418aba94e34e25e6296e049ada17e18a3125b926baab614e08faea549060a12a41dcc50449525f8c603149524cb52dd5d60c5744bd6d161336bd86052f27a0a93241266296aba85b54527a3ee0bf2d5b505f902315d35d5576cc3125b45b85aa92aeb0659836ca913d14536c1bf2a46f13d13d13d2041bcdb5d5b329d5705352f0a912a9eb020b72e2d986546b63d7558543))
(pk 7 9 0x28e0384c73cd8357417ebd85f98aba82c25199a16e16e16e66ac2ba8628ff16d3623143025a8c72dd83575ad19d1bf19b4ec65432da56b41c2438ca96e26218ab6832cf365d9d13133e18267c2d44ab2a79b62c1aba46832acf8b6b06c083847fb06ae856cff054b72a395d5d51d))))))
(br 122
(br 120
(br 115
(br 158
(pk 5 6 0x8d2cc6984c4655710a95d4c92d41472ccb11472a4df)
(br 182
(pk 7 9 0x29c29cbd15f6a431ea69161961666485386fad2628c88cb0c51b92cdb50598dab4a468535bf322b48d668ab21920d62d4458b48175b5504102489be5982cc8d0204492348529cc514d14120c106c188e13a30633aca8a38c1902bc91a59849828eb49be08b24d412cc17a2488b29cc532cb1)
(pk 7 10 0x978695795642b24582e868881314bdb2a1620538bc82eb2a45ab24098ad68255632b209558cacbda14108715922cb33157f051db32cc698538d32841a2a18ac94134c2be35a4ab62388508a3b6262baab497aba8af822c22d85314674bd053af2166459a2ac8af8b195e978648598319162a4126548b357ccb03994e15e14e54853966df8a105d22cc52c54d)))
(pk 7 11 0x17634c5f046941162b693d6a407f2c424c204b121ccb0b10bcae2468234d31d417570c831ec564932bc5d4af85d56d0d891a11a3f8ac93d6fc4919a43966a385882659d2822c4bb0b9879674a08b12cd3b0534ef1522d49307b01bd8357c730779620ea5490613d0b13bda924cc70a902398a499432bd2f))
(br 162
(br 115
(br 104
(pk 7 11 0xbdab211a08d2cc63d43274df0b491a2e65a457a8611a0c8b1e588db5a56d15918a037966c884098a36d630db2d22bd4337c5b44c8b48b4ada3a82d2ceab246b4a4282ccdb1750a772c314599b62a84985a58f5d4644db5cc234235690c89b62d258ada17b0bc91ab6b225a54d51ca9)
(br 98
(pk 7 10 0x282b49590504b736db1043861dcd282368ba1be16337d7f2057506d95902e9b6b4b5a2b246b3a0f230e978b28b2a825a497b3a14120461c684b4a822eaeab68c28c2b0e2825d81426d9be2e6a0836d410a116d505ad1b4505852142dac38bc94231e36d692a54d)
(pk 7 10 0xb4a8629a2741666f91a03cc8d644b496e54863cb4837c46902c8af2b699627a5ec50408d644815e56d1810b2b669e9a65a8978978df0851be3789d9522825b9660992745e429c1325da828f83a84296e59ada30e1872ccdf50cdb09e83c91a4281911b49936c26436d7361d810db08d2d4a934cb9)))
(pk 7 9 0x51d6f1753456d05a85a99ab282a4cd09eb625a86d4a3b226891a08d2d42d4d105a90e16a5b99a04a99ab2aeab985b56f2eaa09a61de19d2ead68b48b48479763ca9a628b48b91692a45e41d4b49a26682e85bca731418f1d5870409460eab49a266aca06890a4e85c96d5bd4134cdb))
(br 102
(br 100
(pk 6 10 0xca9690af91eb6828c1e64682e6359e65b92ab2a2225e34c05990e23cf366c9795212f2a428c146c198f18e0875cc0aeca8d679aca4bc952dd75)
(pk 7 10 0x8707b5d4594d1823cc74bc1a2468a921cb107b0812eabc8b288f50c204234a91ccb714d0b9b2a6283156337c0b5314c715b2dcf34dc16a14ea6853aca5b8254b514d0b28b216e54ad210e2e423ca9344444b5234f302aed9ad2ca88f86047561c1736e4870eacaaca1526440b36cd950a32f5690c51752f41d4a708f048b7231e3a94e05d244244bd28d69594d136cd3))
(br 90
(br 186
(br 91
(pk 7 11 0x1620ba40ada16234aa08588408b6860cd1926af962bcab62c65041cc60c2a5a324d5f4bccb0811e62f45b54104c4a72540495bcc092a508284a92f451c5bd5f2051d06b0a957ca386d53d15230e23aca8ad9474f581254e734c28c61c2044c5875940bb2b658c9539d954f42b6398329520359262625488157c8f165024d3123d5f16509357d871430d351d952551d09311d1432ec952f4c9)
(br 80
(pk 6 10 0xbb0e737c0932a48704748756cf3013d214a712c32a9e8a966c8104a8ba4984f4810812a415f174936048739cd3)
(br 69
(pk 6 8 0xa92f4978314c719628e699e60a3af665810a368b10a71876045d5b4c50a912614ed994702e9264a8ab85b4c556c8734ce7)
(pk 7 12 0x254c916305cc95325431c415b24cf305390e2c6498286ca92ac09ce69827ad799231434c2f45e4871beafa8e18a073594d33cc31450c314a737c17ad988e9262440d99026994e9e834d3d255a517915f09515f24dc561d81061cc950c24c0af94e8eb4a4284ab02698be13d1915b5951470d359434434ca74742da4f595215a505953d34c09e9266992a649470439a688b0209e8d98b2b06a192a648c52ec4939da9))))
(br 180
(pk 7 11 0x8e96d047c8d11155cd31927985b8b180bd5cda54ec5bab66488880e2d89928e92ac181a246a220c955c05b8be189522be1e471714595b14743440b70c45f47405d324a3b7e2b6c18e2b69620649ce2dd870b89ce34aafa6215226228e3cc2e25496e6991a30617a17a98abe51c716c53d)
(pk 7 10 0x18305babe9786984a96e19634cbd59417a18a739622f261c3145babe97ada2b60b75e55f15b0a1aaec38c1ae616e0b750dab02e96e97abeb68798d31432bec1acae2809557c324a960c1921925babe97a921a612a5b84aa6219634cbd59417a73a7ad882dc55cad9a60d3595874f511)))
(br 180
(br 84
(pk 7 13 0xf31b61e614d11a798db66c29d1d34c051dbf67cb15b418e21cb10cf834c87214f36fd4d32431e628598a68a3ada6596209885e83791a2621a8398fabc9626581d49d0832f434c2455f0b16548936c1830e6378932c46d98a538888db27627a31531020cdb0c52c4b351cdf0ce8be1830a195e888578b3324b153436d3b344e7)
(pk 7 9 0x18a17a28e6295f5d4db0f305ea3a37c2e66295f504db4dc1162825c8469a279829ca102ea825c8d136c344a097a6985b4b10bb1260c52ecdb5043141fcbd29c0acb3ab690a6885b436cbb504ab85882c45eadaa086756d3455b5cc2f45e43141b6b69a2d28e60a72e41162c98a1570db6956d344850d10c52ccdf51ce7))
(pk 6 10 0x3cc0c5196978951943147905e8ca14d314797ace70b10e734c04f55f4c46539ca72dc1ce6985359511d34c2f2af81a54d34c17aa698a7394e14d14d314e737ca1))))))
(br 142
(br 180
(br 90
(br 96
(pk 6 11 0xb68b6ae6ad8324b705b92a6289e83cdb319757c730c269b0216e3256f0bf069a62173262eab020f32dd6f2541461896953d18412a6390a5eb4613d2ccdf04a96e17a3165b48d057c9539cc560d5d)
(br 186
(pk 6 8 0x5b83d82f96e5d863d2f2e25499612a51c24c48b4a147804a934c14725e4996e6486489e97a1fec68bc8f334c2be6ccbb2dccd)
(br 196
(br 112
(pk 7 10 0xb3184bd05d5741bed992f0979022f44a82a25e32aa38409be33eaeb3627a2cc31c9e92a1a54f42e92228e0bf18ae692a2f4716041904995d2842543e84212f31c0b77f4a12fd952a416534db3079a7a2be4bcc72840b71cd2f314382ad8b292f1c156d8f0ae8bd60d470509521521a5204a11cdb32fc49)
(pk 6 8 0x166204102b684095d12a249262dc594654b2b9a0a91d42cc5b90206f6cd632fc0f356d954bce704bdaf1714c4cb0d99a54f44f4a934cbd))
(br 216
(br 56
(pk 7 11 0x15f7349eb4a13d694d3051d3d34c2f42045eb9a17a9e865531010dcd6042dd6f15c5892a5f9c21624bc65497966648204e728e102e3879873a8e2c59f04090a324204654b132c2fea385e5cf58c204f339d2f0589fe1fe518f30d29022c47560cc5)
(pk 7 9 0x5b89e9526582dcbf12a2626953d34c34c2a4b10a94bc254b33242f431c7d023ec79a6c892a0b12a416e6981ac813cde511f03c88166d31254bf384152d28b282dc64892ca92a1920738b729cbf2046b41be40aca58b8219b35aa38302d2b5a5b8978575ab60dbf5e4c5))
(br 226
(pk 7 10 0x19632428c6484a99a5b83ccc70c719a538a384ab0612a1aca30508d67997e7084a8c3aba19b57460dad0e38cd575a50c1ababcab662834c8718f15f61c654655b32be4a8d28afabae08d9879b7eb6b3eab8c88c8abe12a30615262ada1e13155b65416f63c810ad9920a9194204a1384102e08b69476b4c560d794bc5741ce62a8e2ba51d9f15d15d56d830bd0bd1022ba4a9c21e658aae32a67c324418b357c0e73156d1815e5474bc71)
(pk 6 10 0x9eb4a5b8ad8d192a70866dad1835940d99ce0f6799022dcbf0c79e631e5b99ad298a0628d6988102708c53343cc5e53b6559f15f4f557))))))
(br 160
(br 98
(pk 7 11 0x378a385e8de7089d992024cf374c1167990a324a92c43cc36e5cc855143cc73a9a30627651ca29620e760d4d08b0738f21e64884ec810812dc6493ad6bd239813b22cb721451c91384bf1950c394528573034cb994242824d7303c88721451cb9a8a50952ce82e64e9ce14d6cc31cd29b314ca11871b75cc6ccb9afe9d873836eb9a762e6a3b3a306a6ba639814e4289d9225f85e89d973574a1384db)
(pk 7 11 0x2e61852a4a11750ba9122ea65ada0d8a7603589a4096e37857d7528456ccb61485031c850d32a4b10b70639d9614a102dd8534d4536ce11890b117e17ec493a0d8a8e58838465b12c195223e0c732d9d0ef034a209525f9c21a570ccb6c4850b715f0a39317256d21433a6d85b88b0d30ca508ce912de8518b98c19ce2dcbf32ca95d4bd))
(br 111
(pk 7 11 0xc50a285199a9d83a8b1815c912cc28e4e83124e90eb183486258324458cc191e59a76629b65f808321ca904597e15922c2fc7528a5991a6085f89d94e14e1b6c48306d99021766da76b180e6a3a760a3afe1765c5834ec8119b04887966c8d56458c312de97160c0851cc911d4db2ccc539c17e66851877839d836fc5f1b106587797ed8b0a9d828cbf3348506d94614660d3b314c9)
(br 174
(br 102
(pk 6 9 0x51cbd2fe0519c22dcbf0f334dc506997a2dcc10b70bf9e6628b287985f96e62af2a68af85b810acda9a6d9a61472f44ecb72fca7)
(br 98
(br 95
(pk 7 14 0x21c408d1abe73b060b7214a305948566cd301b67995f6c409560d471b6c49221b6608708ac9833cc29c23ede952043b8242b366dbd62e6056d1f36c694e71cc638bc860473624e160c2ca2cac49b618936ce10c296536c63868589385833cca115f2dc3063066d856cf3385894ec6f04eca392270866d7339c8b)
(pk 7 9 0x1bc2849d38451d5f0b306944928c56c4a9523799231619238a73afe0cdb5abf8e9b16a6ab2152276428b99650b32768f9ce042aca7383a96534ca7080d5b6245cc2cc3056560ce7011c3128423c2a8921bd60c599526485182a4470c10a72456566cd31bcdb))
(pk 7 10 0x30a488535cd034db1215852a40a10a12cc5ccb734cdb27432e183302d8b0a3785346f0c196d65460c1344ab62c281de5d9b63e90a4e9923060cb60db10c48db1cc39ccb1d42fc69a8a30a1b62dc1a66db1257d65254c10c48c19b121460c276c1b6219b72466c4e92ac49c21ce1a65186246c48570cbf32d851590e11592fd831831a5564c1594bd)))
(br 83
(br 202
(pk 7 12 0x698a105fa8e17ec182145bb1e2fc214c29426d9521ce08f8ea2ae638322b990a5b9b66993a30a2ca0c7b3a2e9a61b3174bf36c142398102c19ce5f85f8698bf21421c34c813a6508e136c9d0bd8bf39c53439c2fd3b0126388de2c624c6973c6ccc7285bd36ca931467cb98549fe04ec8528cb72fc2545b85942a45d05d173595751a41fc5d42ea2e6c78bacb90e5082c4571572e6a386645919d5c417c17c872558f214db34ccd)
(pk 7 12 0xb986cccd3fc63c3985196e23e6d97e1523846ccc186d926629ce0932dc13a126274c14f4e70b9a8a30a2dc9d1e906cdcd1d4a92ca628588c88a6ae6c799a6d9a60db21428e6da8a17e17e2ed750a397e2bece82fccb5d4a92f418f67417339db133ad2b3e18739d830c18b72fc6d93a0b190ab2a8a62819d5cd7b0ceae66db1e17a2dd5f06597a02f4854eca32dcbf0b70851c20452156536cd333579))
(pk 7 10 0x79842854962698d6857cbf25e42869834d47695750c797e4bc19b2fc5cc2e6cfb3700996ba9525e839ca381cce76b4bf02a54d08558ce74bcc515f059859942a69e60cb9965885e90a061534f30a38f332cb734c18a508a3a9a1222bea397a31e17aa6808ea390213b3149d214b72fccd))))))
(br 155
(br 174
(br 175
(pk 6 8 0x32e0732ddcb15724c304748214b7334384284cd0cd2d44b7041665b85a86496616a5b99a1662ca2ccb73a5ab0b99bb3342e618231263563594b73a46145e5575648d)
(br 127
(pk 6 8 0x1e62ea346c486d5810cd0b51925baca1b61b6c49ced3ac61de314324e91ad0b299a1e6c3b7ea68cb8ef5d573)
(br 121
(pk 7 10 0xab91a62831456d653a4b71410ad90e1655bc25416e28dab3155b624a136c165284594c0828262b5a3f96ed5806f284db5955b69c2ea688334a136c3a41a72a4a136c1bc5a85a966cb81526d94239c5a86d959595a531418a04a9422346f2fda10a907d09317e18924428c853146f284db3859b)
(pk 6 9 0x1c237afea482fcef5cc58c58d8105089131a32e181335c121563595a717f0db06dab6c48b28bab122b23565f85e9b6d2c02312181704d5b16eaac635668c3857366ce7))))
(br 102
(br 121
(pk 5 8 0xac8b70b99662dd971570b75ccd30d30c7aae18a29456cb71755cd65214b50479a65d4d1)
(pk 7 11 0x8f34c850bf06290a5a82cc850bd2b24694ebc85a8b71750bc868b82cbabe538564dab021a21825387496eb28af9cb5d5631491495cc5e56328c2145b80df3a57957c57d7366c57c5ecafa9ad99667f8c69750595c11752cabc8534595491959563c85041ae6106698162b29a638428cc55e46745cc2cad9b1eab87081edb31755cd65535952845d45e9a237cdb))
(pk 7 10 0x1790a55042dcc90afaf22c657d412f42f2af8afb3e12a6d56502b6d19c23cc7fb129e82dc499a62be0e6b29a20e72be2f8b7325752d41d2b28528b28a51e4366b29421ce16e2de37d5f4f4b55242942deaf91a1ce6fab2079b129e87995b07058956c9eacac3839c314db1ac6cc564ff0c57556337d810d10b727a5a863cf316e57c3455919b1e616aafa7ad1879869d6556d875d4c1)))
(br 160
(br 174
(br 90
(pk 4 7 0x5fc6c4a38b8aea518da8c51022f4ba860d5b51cbf)
(br 78
(pk 7 11 0x38218332dc95b45b4e11831c20af9925f8d886d9c22085ccbf2b60a136ce11742beb9870ab67490ac28688508699d270a8a037b125085343cde91cc1e68f85fc6339c60cb1a76d397e1731a17a4730c4942709b61a60afae65bb627498a2be2be2fed398761447c47ccb5b575)
(pk 7 10 0xbf0c49e52fca91b11b12a485051ccb5fc5f8659461b16141a630665b92b690a1a6196bf860c6da3e51952ba81732ddb1704204509b61b61b6699d20e11bc0de798e707390a47d470f31b11cc2e6a69c25b97e1a574c4ec624a1384db244276648798a38f374c276b18f369c3cc9d851c694a16ac3253b69d832fc29a3063793b1ccdb2a4c5)))
(pk 7 10 0x17939d7f5b452832d73185284529921a60bf32c0cb39d6d58d7f0cb0db58ca32f43fc738c8ae257cb506c4c51521c2362362d698adb80e16c4db31417336d8f3a56f07090a0c21b40b728479614e9322bcab60e734c62c3a57931439cb983a5a75e4e158d45))
(br 175
(br 174
(br 70
(pk 7 11 0x13b2b217e32c0c9614c1595831852ae0b7314cd0304c92cce90e7060b0a2aec59a62e213b694325990bcb4ac5b4eb1830ab2982c1bca42869819ac196a7f8d39575658d0a6af23a434c34ce909360c3066085b89361dd73243a4335833fc5b45e557565a3)
(pk 7 9 0x2b218e5b8e12843a4c90b714266851cb719a5a8302699821927486499a2d41265e8658a12dc19660866aca6487084a99a5abae3080de628384b30b32dda5066aca2597e03a4b7305650cd184c90b30b370c2dac18b70b712cbf06a495714cd2d5ab))
(br 186
(pk 6 8 0x2ecbd644a10cd0cd1765e8668abb6653a863aa1976cd57064b220b72ec6697ab2a62192192739be0594b734cc10b733439cdf0931a375424d570eb8d2b6669aca0a739d432d587)
(br 192
(pk 7 10 0x2b21be5286499a1c21746696a2b219252864837c1425f91632aca668214508478a12fce119a1262dc24c5f9a6638669792ccb512c31c2cd790629ce14a64810e5f992669be25e3064bc5e5b50cd050dc55e52f695490cb0cb7145e41be9897912cbf5b40e16c5911434bc624254c560d652d5ab)
(pk 7 10 0x346bc97e1a6304cb0b717e16e067579594b734ca701de5297e649be34a12a16e5cc2c48123430661c814f56508112a0b725461714b521414213d2142cab792a5b9a60df2143449539c6bc7f86396e2da5cc13d34c6b61c8512f27ab787f93b37cb50344a52f429cb70b294e6984a93d095714b53358d))))
(br 115
(br 195
(pk 7 12 0x27a37cb502dcb512aa4aca18a2daad89e95b594014269acad9a7aab8798d356cb56040935357f0a112a6485397a0b2a7aab95b3040345a3204a706cd3d34c9355c2dc27acd9a6ad96aba8a193d0931a2ba879812a5f9e6f081a2c8b1eb9ab61a6344214e10d116e3844f4d32d415e9798ab2a8a14960c142314b2ae614e12662b066d82da469062da179235a118c106c1ae60469c23782d4e12dcf32fd5d)
(br 185
(pk 7 9 0x302574324574549a20d3574bf97a0b3344305431953ae28ac79a65a8ae8bd0b53245fcae9a24aaea18a0c5515790b693a28a5d4a93441ac63c7b0871c2306629660c55145b8ba94755c732d42d41c2628629922dda50bfb06b6aba5f86284e82fc5146174ca93441822f48518a1922f462b5a17569565574db)
(pk 6 8 0x7156d56c324ad829c4ab6260d315940c92ed630499925b84a8730950952f48534d7517905f96ab28614bc90217e6fac616a2c62d4df34545)))
(br 100
(pk 6 9 0x1ad306306b696ac0805b92ab295b3fc12aca8adadaa396aba85d419ac187f2ec72cb73fc594cf865c65dd71cd834ec3145f93b47d5d)
(br 121
(pk 6 8 0x1970254e92dd4d575c30668b534436c36c22c930689b6df946628468519a209d344db0688b520db32fc571891452baca825545063cd15156564436cc7863cb518f345955d56f)
(pk 7 10 0xae96514d2ba29a5d5653345142855d0650a127410ea699aca9c25385d4cd175694179594a699ac89a214d5d41958d0a92fc16f0ca90ac89c2315450a684aaeab18baaca6694ec78a2845aea14d33418156d4564472c644db14d0cd644d15d595036d7555c1b61813859b5155b5e547))))))))
(br 158
(br 90
(br 175
(br 174
(pk 7 10 0x738c28e74c41c273b160e77ec39d110c492633616e6c5714446c455c2e5b1214e762cd3063a6262c31c6256d61c16e3248d0b70b7214e7305831b108732c3fc7b1a706385b982cbb06362c2aca05b94e24cc10d3849b0660bf60c15c46bc7f8c2a22d8b1a73ac618558c624664c4a22c58b48d8b060faacad8b0a1ce362b2aea988cd8b68b2a6220d830ba898b762e926c382dc93024c8b444e7305a3)
(br 209
(br 152
(pk 6 11 0xf11a51c11836956504a8bd39cc10ff0ff59424c32cff1af2dce76c417a1beb29fec4ad20324a924c60c664334bd10e658398c19265ba5e3ea1525b832cbb2f5894442f42f4bb3067383345505b976334bd59575)
(pk 7 9 0x66888b7e19a2fc39cd36cc2227f870a5e638978509761fe668f12f438416d2dcc72ec284df0e105b4b731cbb0a137c1362458423c594b75a434c1522796e738614335751651911656657572d634440e944458d6531c6585d51118330eb299a7f8aa1fe17b58d1116d3c41a6738594739c25b824cb91ad584c90e72ca32cff5a419a5d8b7ac614e0c9594324e7665435d481))
(pk 7 12 0x50d71073ac61cea19522e20e67396607f8e74c416129ce762cb30735a562c1615b58b0b0b1640bc22da1d231a88b16da8498539ce2ca0df6c5696e5310385a524c5d42622fb4a739a6d985942d2c4adae0839d6934a5d4644b6aca98b0616e4445b4e70da96e0572cc37ca739db350d87)))
(br 155
(pk 6 9 0xe11a62e2182ae966648c0869b1237c15b34d891923c5956cc15b2dd65056cd3625b302ae59b66c08102adb66698574a12dd953cc5d4595710c49421812f4e956cff)
(br 180
(pk 7 12 0x5948f17e7984c456d8930e698d286dd8734c8139c1665b55d0c1aba18759434d9b4c42bc2ae98869aba59b7e738b0a5e648ad80fa4093158d6516561c284604b2b66798a1a5e0954c4189604a156c5b4b28708d29ced8989575832dc604a181626595250d8317517560c30698975594c90b18adb0665865860ca92ccc939cff0a306cdbf39cb30699892841cebf8c49835b460c34d9b604b357547)
(pk 7 10 0x2c669aca988ad8a1850c69ac698acaba82c2a38b097ec085486fc5b92ac0992ca8a18b337c0c4aba15d60c205b32ccbf3842bc3842a4811574c4ae966648498b3053a6214e24ca11c314e59a220d7acad285d4dfb1237e14e24d31312c0aaed99a6c3858ce71635c4b689783258115b15b66ccb3fc2c65996d39ca917150cf1))))
(br 102
(pk 7 10 0xcd8384699420e15245d5653fd37059aca60c3362be589e27f87082145955f2c4d336d8718719d222c189bb2a5142ea6d87997e3c436c2fc9b9463cc7b06490e1e25843259d3fc384f32359b1830f32fc3ccd306990a17558cff04696e17f2dc8b3cd37061da3306988325a717560d6357d65574146284574ff5945f820c5f992af82ca7094215f5242c661ce1594ff4dcdf)
(br 174
(br 178
(pk 5 8 0x15f0c90a106492a16e50b5e379b613121429c2b216942d19ce15f34c3fc8d09b8b18d331cdb28491)
(pk 7 12 0xb18fa306ac8ac82dcc91d334d8b08d192599121ce324624a10a1244e102be509b60e7304274f1325a70c9189284312509227086a4c4860a222b209265b3a4682da60b06306c49ce19b2fc5381e2e89920a757ce74c406f32d5f15f31273942d18af8a1312638ea32e336af8b6959196d2832473868c14ed1b3aafa6265ad242b0a1e2196af8788789de19660d5f1ec62c57ca16241525085b8b30b6b06379920c90539834c5a357ccb39d75))
(pk 4 5 0x549c2312143181285752a4db))))
(br 162
(br 102
(br 120
(pk 6 8 0xa129c66c234b32143361998e0cb30418e6296a19d0ef524831950ce8b2b48638f6b994e588304b30b32c45246282aea691a0ce5896612f314bf294f3)
(br 105
(pk 7 11 0x19b29a2dd730594b907f19b5bccb5e45d4b519b0a694723458a3e162b29a20658872c5470a39965b95d08d0951964382c5752dcb502c48763c1b321cb151cd15ccf300a6cd858a8e4083490e5185185196211e0862c41623290251aca19b51c1464091e8fad223e058a9ac890a2f22ca0a96745d4a68ca58b2adc82142148774c224174229423a63666890a588b79750b790a5cd8f5956929cdb)
(pk 6 9 0x4a96e4281a428c6958f14d4bc85204d10a3b36276d68ae86385083d94640b360b73cd657141472d4f34bc146cd859a8e0cb3452f534e1)))
(br 115
(br 166
(br 194
(pk 5 6 0x17b2ba2bac38c795d5045746043c5412c6d6863d6d5d573)
(br 233
(pk 6 9 0xdb61c5a45d4b49a62d2b1b1633616951ca917b1412d237c788d62d2a39a2bc8a09470d4b2a282d69b631e19b6d57b5d573)
(pk 7 11 0x548979322821bf63d692c428236ac3ada2825a4254f3063dc1505635fc169282d6b1e286caae62e8688b18b9acaa085982ccdb2c449b0e368bf8a38a91473445fd5d5a42c6bfa8202dcdb5b4788c5abad68594d15d5731750b4b4abf8aeb521416846a45a458d7f684d15b4504b48f11692e65495d5e5ed13417e28e1e2c7878926599160c7adab187994361c5d447ca3b5ab9b521e62ec176c79472cc50d596fc67)))
(br 174
(pk 6 10 0x42ac62fe13aad9e630e58da10cdafe35679a8e1a658c14762c5a59b34cb18bf8bf8c59a6b4bca42862cd32e68f9b617f5a559)
(br 182
(pk 6 9 0x2a4174b28f205db1eb18695b361d2f18703cb4a5a4db1694bc594b486886cd4763c3cd874bded30417f0dbacab98f2a08b28b2a8237ab49b62822f6b4a5ece8b98c38c38c3b5ab4b1e0196e4b5ac786b58f6856350575)
(pk 7 9 0x8b6c5733025d40bb5d57358cac8ca8baab632a1bead836cdf5fd471410730f32ddb10a0ba66d85daeab9ad213b37c102b4a821be504ac837d4705da8236250cdf205696b4362a08bd849ae61733cc6057b51d696540bb5cd6505d9beb483448506890a61d654bc17f34450cdf5a5592359d))))
(br 120
(pk 5 11 0x5b42854d1592da58818f2c4a0aeab68548529a21a2df828eb982fe549962bd2f5a45e55922d4d08d574f3)
(br 160
(pk 7 11 0xae8ae96a748b496505fd8f58c8516d5bd2f0b4b0a2eab995d1755b46cc5bcb1a5e509fe0b996eb78baada30aae822d732de28e749a629a4ec2640791d51f27637b4223e23e32ab98eaa38b72fcf30a70e10a7099135652dc1735959d2ba2e62fe5cc732753b0a6863d6528c8534c5d41691755b67466c31d9d5742d22cabfac60736b454863d690c7ad2e4b820e62d25d87245d2a5b35cd4d284db)
(pk 7 9 0x2344bd3b029c735345a8ae851d2f12f28422ca396ea690a70866c5384ed6337c5d12f274db06949916a3a8ae8b13a42da5aaea08d0a93445d4b51d45cc5755922d6915d1622de142aeaca0c3a9a08566d5d29c574575bd2756936cd3)))))
(br 102
(br 120
(pk 6 10 0xcb0b20a52cc2f4a7214315ad2345e4c3a5e7f8b68508b32942cc2043155928410e0ac942628fe4099658862aba0fe11e1fd6d0b990a628ab8b688d214a5344f3)
(br 155
(pk 7 12 0x6b5811ec34c192428f6ae87785a56505ccb4b2ad98644b9b2ab294e698598d32f42cc638599be36618a1a65cc876542ba31ecaae63d832ae090a0fa5a4e1042b5a62962539426d81c253ae60a75a45e8695910e1322b495d06289529dad5cc8d1810585ad5edb30d118d57429c1915a48d2145d4a165573594ff17305d5655cd970b70429922ca5085b8a169416e6482cc87285971f55d0acaae0c79465f833eb491a6283157334c85344f3)
(br 105
(pk 7 11 0x1c20953855d15f3665b85b8309022aeae8b499d0c56042341fd9b575733cc12a708b2861c54b668896e0358ae428dc90e2e60f2428ea2ea14216d59485114605790a11525a5952c4db29c2ea588b48953842c42a4322ba962438518cf91a5f8549650479650a32041fd476548d0a31b321cb15a4f307f07529c0b990ecd8b9b1ecaad216928c05cd8f654655655a48529cb136cd1)
(pk 7 10 0x1660b33452f38425ea383158318d594a72dc095204a31520b9aca51c4bc816548d3cc5ccae8c196e2ca2ca4bd8315d16e599c2af80b73857317557c3cd9b2540e62a4b4b4a468598c71e619d5ccb4981255650a302a58728cff083032942519b61062fd5f37cc9))))
(br 120
(br 80
(pk 6 8 0xdf0704b12b257425e30258ad2575e522cf305f8df14e43850ca72f415e58c6f0b49624bd470b115d32c539262c612f5e57b16957d5922ce7)
(pk 7 10 0xe737caf03c9ce5382443cc8d2bce90af4bc1667381bc8529cb10e72820f60df604872a417a5f94a07fac61475fd8139ca708f079ad20d33245ccae9e6658738359a2bd95e14739ca76fc750b11262bc5642a52f1692e6504b132c356378336bf94eac8af97351c5d4684c7ad207324c5fd472445045ccbf14731ebaada2fe346c7ab3008a392f19d0b11cd66cd3565bf39c8b))
(br 174
(br 84
(pk 6 8 0xe70af8bfb0673ac617e16664b0205cd415d4e722c0e7254c96fc08765cc484a8c9654f30684a769c30aba92a28e28e4897e738429410bd0e648830a73b1250419b745757acb936ca1)
(br 72
(br 210
(pk 7 11 0x316172ba8a3afe18339c2ae5f8bf98339ce12542f447cd307984592a5f8f611f5fd410c2ac634247ccaae61b6bf87f95917336c5317f1852e660c565e53849539dc90b998339c1bd39d830a3b0634e23ec19b639b165659d05f9ce2e66d836da965417336ce73fd87)
(pk 6 10 0xf314211a5a45a4db34c60ccf85d5a31e61e66d8c5b9a9b851c594db2c2caad21b60e769d631c930e32aceb06a0b121b631633ab2a820c736ca09722e6316564e6af20ceb46e6b0a2c6b291a2b21c2c59655a55f))
(pk 7 10 0x2be0de648ba81c26db82caa8215939c6b4c28e73241733247b0cf992738146b999239ce169449039d415d41cea084a9920ca069504bf18304aaea3e9920c96e0fa3847388d06d9c2d2892d88698c495f39c06db822dae657c1be50b362be73992c081cebf8384e762d590c19413242b2709ce5b8c1862d59674316ac85e5833855f2841c26758b0c199b62d5969462c62c284db65c67d6165569)))
(br 180
(br 84
(pk 7 10 0x1ce05ed2f5b412ac1b2a6899210e1a26d837c10ac3ada6d97e3021735044bca090eb69923821a229c850950c912a73b061a20472bc51cb339d2f6fc75100aea12212f37a43ada0f21473cd2f6fce722c34c13a28eba8d27386d824d9f0deaeabc8286e68baca9ce5386d8a19ce6f83163fb4a17a48995504a1)
(pk 7 10 0x9539c28cdf0e725e688254e702bc73a5e429a20c91ceac9bed280a3214d33cc14e428df05e5472cc2cd596fce722c1024281ece70db11a11a254e721436c1cce72eca70bc973655411630e71b61c236c816b4df2840e729d811412042fc7381b6b98bf6b42cce729c196b6870ae6a090a0c95cc104810a626e39ca72ecb7))
(pk 6 9 0x698e70e70439ce6f8f21a2648b987383f92f32d6d5041e4a08978bf8f22e60b18f62e89363d4139c8b1411bd5e415f67d890db1bec081a457cc39ceabaf2fe8c0963614a1)))))))))))
(br 162
(br 160
(br 98
(br 182
(br 186
(pk 7 11 0x6e46e5850c782dcf55bd5323ed683fc30cf51ad17f344e758c5bc5fcc7b921736b43c8f13d412e18b58db51be24c0971e454b6ad5b1e73aa6d3851c8b33a2e634276b1e2e6c980f2769e228eb483b4f1079684175690c58502c6439e2458675c92dc24c58ce705d9ce5bb1e31e31e6755364c2a678878b721b91756961481051c930ef30c2fe63c5d39c8b0d30c33bc752a4cb)
(br 166
(pk 7 10 0x384384bf6ad5308986b5650ff0b736c810db25dab63c59436e0e71868f85b9b6dc8f2d6b0ead8595b70d397d7041e5344e7073a5e6accb6857f1650ff1b6d685da5ec382fc694db1651a22a4e744c1a22a4e7032dc17249717d16e5da5e0db2044c4dc85f902f5832c816a5ad63d63)
(pk 7 11 0x1b6e482c8b19b5039c97b4ee0b0a2e81a612f34273916ee8ba428d08d296a18f1635fce716f4bccb134a917f1c22b6c986d9a6054ae6342c5a8e15d44c51dad5fdab0b29695cc0dad68384db0e744de70c7976b2ab6c38d082eb821ce4bc54c979965493235a5942fe3856973c1530699b6adb1e2a6bfb9ec98685470b49ad51d7f6ac3d27745a5bf5cc5943c4385696b431eb9836d8f12d1356d872159d)))
(br 210
(br 173
(pk 7 11 0x3cafe1a60d3205c70b791635618669902f2b0a0b2932be8b18b2b62c385fcb50795943cc0171c30aa6858caeafe61485795c104ec81274274d329a12e61cb7ba603c90a509c20bf61c61dad0c3a9a3caca6d837da70b2b62575bf0790b2aba798578b70dbbc2d98264b769ce75fc0429326dacac785f8beb1e16a07921436de51a7675ab5fd4744c5741863aa3e11d6145e447c5a8e15f46d0a52762fa4ec732ca408f20813cc4ecc33c4e9)
(br 177
(pk 7 11 0x2fc29a8985954d36d8f038242aca63d6914d16568d7d4bc1523c91d0b7a3aec87891d3a5790b5061886b289d853479594db0db31e27616963c4bc74a765a82156906d040b1ea68e68a6b82d68f2b2bf65d8574e9025c991a2be8704795952f5bc2fa548d38ae8b495d6b48576410a708186f28704815f52f32c1a71ad63dc11e5655345f4704b2b5a3c4e96ad7f)
(pk 6 9 0xd1836afa3c8d888f9131a733ad5afe0e12260e127489b9e0cb6b43859d6ac855a547035640b0a474850791d2b28bf86b56536c3c4e95756f)))
(br 217
(br 177
(br 191
(pk 7 10 0x5e42eabe94d0d4a9af49a219521461d6517905f4e763dfb069d4d5f439d9314d0a90cb5357d685ab4bc186be83caca063c976ac7d4708d2be8da74b820cb0e11b5b10708c32d4e9073873b5665aea25e2d429a428ba96a688d586ada14bc10ae096a40ad20da5a47ec64dab07f98e5d8f23823821a963db71e54d595ad)
(pk 6 11 0x1a701b5c13a57d0ff35a0595c15f4e95e5870e1025cdd0db205c13a40b292e1ce40b82d8b5a03fc70b82bea9a0f107087fb4e369bae08d3869cdd5f5713a4382ad82ecb49fea6b5a07fba6e687f8b96d5755cd8f))
(br 173
(pk 7 11 0x5ba260d6b0a1736b59d63c63c18f5cdad6757f73c17344d470e0afa1ce2e6d6b3ac7b320d6b3a15e36cd363c058afad6b1e1851e57f25c6143a57951d9301e279902be88983c4898d8b5ac2ae6a3873c7a4f290ad6812e6d9a61e289afa23a2caa6af2c7831e204e95f46745e4a904b9ce04b9cebeb4e595c10c7bca18e1ce5fb4ec2a260cb3c4d8865afa0cb674c7ad233a33adb993595ad5fdab)
(br 169
(pk 7 11 0x29ac3834e3c97e8987687782fcc31cec39e2c28ca8d8b1664cbf86f83ca3a0ed1bed3a261bf0e76c4bf6b5875c461c070b7ec790a31ece8c3a9ab985cdb11ad33a10a70b1e6d85cc6759914d6ad8f30e89ad22e60e763dd319361439e63c665a76dcc9b3a17e3721deb9b4e5fc0f2c298f36d4d0a92fe37c63cdb0db1420f21d318c8539cbf3b575)
(pk 6 7 0x35aba8788cd87f9cec9b561e22261d36b5756dd7351c12f1ad6ad9d2146ac6adad0c384bb56e0afa3c861dad5cd65))))
(br 224
(br 105
(pk 7 9 0x47c6c56f51c15d5f4b7a8e7482bac5a8e15d5f58717d047c715f5b15bc23ec384082c5a747d6f09913aa39d279856c57b1e738ae8be88756c1a95f5635342d25f55b17d5bc28eae847823c532755b47d9305a5ad54c54d6f06b57d1ad675ab0eb8b347d9351c7316f594db)
(br 112
(pk 7 11 0x37cae85b80b754c8b6c43105d0ae9fe1a2c78d2b490a08d5f4790790b49421e4c7a9a15d29c30a538b223a1873cca72fc33acc82755d5a4534792848536c18f51d690bcb56b185a4c2b62b7a5e146069274dd15d2ca5a82babeb920a6aba5b8d208b2bc850a32fc1febf8c787fac65757d0dd0715741b410e578e2beb625a8620da06d5f4b51e4e9)
(pk 5 7 0xad9260c392674ae67f83c8a3a5e2767498612e1a328416e4b88e94242b0e0ce8baad94d1e4db)))
(br 231
(pk 7 11 0x25e2e60749fe2ca6dab61e25d463c5b9b6a9b0ea682dce906f30e29ac79b61d2b78ad8b7061d4d2842847336c851691875345fd3b2a51d1690793a425ec2809d6b4a9b62c29d2b787486b54d1d24e9be0c3973675b12d22ca0adaf22c9b6cc859599046b3a12f7854d5a4d1018f5cdb15bd531b9031eb9b5ab7b626655b12f5a585214e1)
(pk 6 7 0x13b5fc3329d8b4a8eb985742a57351c68c69ca3ae6bfb56061878878b5ab99fead86d8548b775c3c4f554d87))))))
(br 110
(br 182
(br 206
(pk 7 12 0x1641a2e494a38216e3fc490bf8af2dc69b924c829a6895d1245f4574e172418f56c5fc3858f51cd15a4382588a686594d0738cb44dc12c569042ad228e17d51c64d8f56dc12bae49024e8bf9e21732fed58d31a13920d364c61d910d30449bd275b715b61d697a406dab62a8ba22630e3fcc7b223929d8978adb228f86a0cb44c7f92f1f5c1204046b1eb494d2bc27618f44d7356d876e4a9)
(pk 6 9 0x645655bca38d58c9b22a986ad5318f07aafa40863c69da15f4d158d4d18f29a1325349d0d31d52a434ee086d952c9861c745932a5c50850e72a4c3a9ac88b79474bd1f))
(br 112
(br 224
(pk 7 12 0xb79622d2534698b711f2fca916f08f9525f90a08751cb7863d4d58c2ba3393a2de33632a66d7f31c2e6698a52fc8572456cb196f02bd73164664d10458b7164528cc9a25f8664a50a12dc5f9b64280a151d9d2c6be8d595b17f58d4d2a591064caf51cb28b2ade2de18ebf863c63d696acb7b16b1a5e063b26ad8655b12a6b78b795b05096a0db0b9b927fadeb1afa368654bf87f97d7241fe42aca5a85782dd731b617f5cdd731c9d574e9)
(pk 7 11 0x2a63d8a50b9b0a6389785cd99644d10c58724856756917314725eb4b3232225eb4b0ac984283a4a9b6225eb4b0ab785cd5b1b109d1476ed9d25eb48322c5ac614205fba6ce8578bf47c31ec5ac6c8ae6a695205fae6c88c8969614332c89a22a656c2d2c287496a30833235aca1474bd69215930c597e08f99d0bfb3a1c95f51f6ad915cd5b2c62e64bd692a5b3))
(pk 7 11 0xb4a8e0e961cbf0a3ab68f82fc8515208f9525f9b6c782fd47015e3593228485152c78b7847da70e95bd4730c30e5f96f16516f56d1f0d38b75bc5bc13a5f85bcbeab658a3e409d279837eb9b0e3362e65f4c9a8e8f820c30e5490a5fb1e14e3926388f8228f5734645656c56f36dc1)))
(br 118
(br 112
(pk 7 10 0x25e1522c69783225485487257f5ccc3534db2842844ed5d0b323ed88bc82858556c51c5cd6d0ccb5aaeb8a0b230a09db0a389464585bcb9b0a54b624288f854ca904294a28456c5fd732a4796ac1868f8174a95cd870db1910a963ca10a132d63534bf)
(pk 7 11 0x58c1634c48b2d4cb015273ac6a69b613a13118e3c96e09d36c1465fab61a2356644bf97ea995216a2b60f26583c57f15268a264bc710f10408f25c8c88c7b1606f97eada3e11318f36dab18b58c6acc3b0a1865cc31e6dac6dc9ce54a9a0d105cb1e5fca91a75e425ed385a85cb72d6b16b18738eaaf22fe0a92dd8f62d535d56d))
(br 122
(br 182
(pk 7 10 0x738f10c3234234234670899cf39cba9024e897809d1a62c90a6dad225e5d473810a409a66d8f25c84685993a0d1274c31871c96442ec5d04796e4e9b60d10b90312dc658ba4282bcd11962d232cb7274e70c33c4b10234cb06d22669b8218615b63d130389020d354c23d8b174b77140b1b1e73b2616f6b4b75d4b5)
(pk 7 12 0x1692742c644ccb2d41b430c8d16916947c2b68f828cc31b6b7ba623e19d5f454d75124812741324e8382b98b78b79b1705851753449d5a439c5bcc314731e13ab79b63c9722de0f32eab7afa5a9a629a2c411a25ea696278803c9425c877454cdf214b161d4d36cef))
(pk 6 10 0x28e8f86dae6e08bf2a6c280bf214793bca50bc8cb264a68ba96a29a779a20a928436c7487488a14232b9a29a1661668f818654a9a509b605755b15d5cc73d6f6c4d33a5850b19166d4215912d4e1)))))
(br 120
(br 118
(br 195
(br 115
(pk 7 10 0x16d0d6598a198603591a59a2626a2ba07522c8108b30ca92fc1cf2cd130990c32a4bf344050ab6ba9161636c466c14e61b660a130d5b03f8a722c3caa6ba9021262daab86f8baba61becbaa60d98e24084995b0a955d8f6e5130c30bf0972ed634bcc5)
(pk 7 11 0x24d5b17b1754d4f315d4ec1666886fa7a33407f34513157334f313d0850479666099a7f91a27a26a5f82cd6f059b225f9433cc2265e444cc55fc9354c18e50c50d6f54c3342fe372bc9769d86285f49331d1f58d2f0a11634bc28425ea19829e8b1818aabaea5bc4ed2f28c6b44d4204c51a4bf34408b2a456c6e9829d85081d4a16442ae50aea5182ea54a6a2b69d97e6f8b784791a2ae4bc5342fd575d4c5334c3))
(br 205
(br 96
(br 84
(pk 6 9 0x1fc7f85d4b321c61824ca725ea9861a7a17354c2e25d4b316d1ac5d573175cd0aeb2e5ec2bacb97b0bf0931ce89824cdd4f60713456cbdb0abf8b98498c32242fc23461912ad86ac54cbf74c2fd3d55db3)
(br 98
(pk 6 11 0xa12ba1ab0f328dd355c166ab9ce14697826abaaae3fc2ba65a762ea1fd530a99422ae538565572cce71534bc930e0aa617f56497af6528334a104bc6f1fca311311306f28c4b2cc8d)
(pk 7 10 0xb789eb4e0e751d7f03f81bd7f30ca117928c5bc51c851730df615a706f5fcb356423c5fcb327aab813132d8554c0e72a659a261669e828ccb1a227a44c4f5570b5574b38048d5b42ba16f18d532642a653868946ba839d1f09328c30a428da985234b356535)))
(br 186
(br 98
(pk 7 11 0xe489ab722e2e6856d975fc56cb98ad95339ca682a40bf205532cce76f473416f654b314712651b2e2b60972cc54aaed9ba62e839c65ca130c24c4bc25ed5855204619cea9814261b662e6186205a94d5572d41bc1be4594e08739c22c498d259854d850874d4b51730ad96f1bcc317306f56c30d536cca108512611315721c972cc2de63d5309aaae4394e2b60c35fc791a930a2aeb8b6650902658085345475643cc7385b47935e5fcc355d7b)
(pk 6 10 0x18b54ca50599960a330c5b4871c535043a8e1027385eca10b507539cbf30c638bc828d910644bf54db311f2f65b57f0abbca322e6bda268ca85f8f634239ac897b8b5d3344a9))
(pk 7 11 0x1465f8bc9850bf294c50c531c1865f89787989d98a5f9ba548b795b13517117b614c55644d46449eada0a94f55d7144d45743225fa6ab7b6218f56cb68b69595ed4d06297e1526c53d18f07f179179715a71356c56f25ea985f9790bf2640712d4c513d2a5b156c4bd4d6ac8b)))
(br 185
(br 186
(pk 7 10 0xc28a12c613551c29aab9a71ad19618a79865a6aa397e0c558c2b269d6f0a151dd13fcc30a197928c34eb78fe18b5b4284b6865a6a6197ea982cd3516a16d29c08fb66598c321c47c4297e549a209317ec787f83bb1e1fe17e40b9e428564ff17e9a858c870d9ac65982cdb32fd1f314e7)
(br 96
(pk 7 9 0x6dc54c990c30c50b795d21ca3234cd0f304c9962dec789354c3660fe4c97e73a261fe166176738fe31e14e8f82fdb530a59a6a1262fe28422c5988f942499ce1661462767f90e372614c9859afe3f91a62810e598a73fc3fc197234b339d1f50d59)
(pk 6 9 0x33430c658374a92fc284cd64417ea982a4bf39d130a990a1b1314bf0e705f8a1b62b7aa62fea6b2215316a65851ce72fd1322c2fc344334334c56c4ff14d30c1426291304c88564429c63d4d314bf39d63)))
(br 190
(br 186
(pk 7 9 0x15b2ae4bc06f986d9aae73813d654c339d7b08fab62c623e73ae22ae0a34bcab8539ce349a219617f39d5717f17f32673ab61ce30c47d7f0659861523444bd1f25ca365dcd3141fe6183148111f3452f06198f58c63d5739d43)
(br 96
(pk 7 12 0xff0f355c51c5fd3b04ecc55746bd4732dad13b2ae50c196b78549be2c6d7a7a1475bc8330c34452830ca1292f08988688548688de61a760a1314cb58d2f0c5031e6157b1acb305991a62ab216630a2a4df4f458d2f061af611a11a4c5b312f24d8f0628614b3235591634bc6f6e412f58c7d634e7)
(pk 7 10 0x15b6c463c57425e6195273a9a0c325e5484bcdd26465c51c73ada32239d5b5342b6d8819646ab64c889815273a8eb68644c356d4d22dab0e711f4bc50873913047cb539c65a5e1ce0bf89739ca94bdb30e70e72a418a31c39cc32a52f068a5e4ca86d881a73157f0c298a2a58f39c1ba5d812e50b0a658628644db97f30ca939d2f53563)))
(br 186
(pk 6 8 0xb7aa60528a17357115311f294d150c22535051ce705bd5355c0432847539cc337c1163482cce70a5134850bcb6a17e30c30dcd13475344a9)
(pk 7 11 0x6e952132153374a96c4284668284dd2a54d06886585f9cead864d3b065b86c7aa642815268b1ea6811a658bf0bf2cc850c717e18ec089a9964c85e42a5b121428c5f932ad830ca90e737e0bf2a58f5b54d6ac8b04ecb332c134d13623621cea6a863960d16d4851530d20d16d4856c42fc2daa9aae0c32fc30cd139d4d2a563))))))
(br 97
(br 98
(br 116
(pk 7 10 0x4ec6d1ba01f95e6e8f209d95e9a8cd1261be2fa07737cdd1bc8b1a4a50af1160bf9169d8931b44d44981f57d11657a9a13b0935f46d0a51352bc7d374b10ff09712612ebdaae0dd2c40ae1be23c4d22ca54ec33aae85fd3b1f45e451c3fc8f57425c5f4771f57b2bc81)
(br 186
(br 102
(pk 6 9 0x196a38ff2c439a778e68d250832c5892e056573734650cb134a12040811cd5f4f56ac30ea9b0230e17ebfaaeb8852847af63d4d1)
(br 166
(pk 7 10 0x1ab5fd9b794988372c3b9a2d22a6c38c39976f42e6cb996d882fc9795225e1817357f21c51cef7ac8b065c7799628e32e65902d685fccb2e6302c3b0a1536157928425e336658d5b4e069102d89a21872aed8a6ae6afa1460a35ccef0a315243851c35ab4b2ed88978ef61c4bc32ab99def591605cda702d32db11b134430e55db14d5cd5f47d)
(pk 6 8 0x24a6a0af204528a9a6a458518c09be1521bebdaae1a34bc316d882a4b1654e758c0a968d630691a2518922d20cb4bda305cd5728d351c57d)))
(br 166
(pk 7 10 0x7f8d3051c73284bf01e5bf5ec22ca39ce1162d2408a3aba302369420cb5a4285a10b9ac661cff05fb56a399ad68bd8b9ac62f63cd570a12fa34c62c6dd730dbae65a5b381462cb98d29731cc17e698be95ebdbcea3ab22f60152e9b162f661d856e4196c2873b4e5fdab5f56317f19528416315e4b996408579a22fe0cb22d970e762c2fee488b1f4a95a52f)
(pk 6 10 0x57406eb560c29436b4810c2b9254b72b1afa9782bc811531a75f46d0be847b0e166a99023fccd0102b79fe46833665adede8b79a6ac861d6917f0815bd594bd9d))))
(br 102
(br 119
(pk 7 11 0x4bc5bc4ed9113b5ec8307f98214d51d57019c7522451c8d1dc2eaa39ea538b994d0ff0ff10e448ee1fe5e45f99608934c979ea5183686ac873a428e43982382a687f8d30ff14734d4d0438b983eaf632c4510cc12345641b57d2ea1476b54d2c42b2d685cc1b57b114e903fd7361ce0a9a32a0b98863e8b98ca35a7a8565ad06761c1d77575204a10791495e45e40f2bcb1a7483b89788e07722d73058af24198228e382674a1534a5)
(pk 6 8 0x16306e902c392e978ba82a6c8aea4b8a4b0eb7811e5896612f205870338539967f85a4b1af697a9a1421962849790e276479824685648715954c478518a385d459204a12fcd3))
(br 110
(br 161
(pk 6 9 0x688a99be08b6fc6845d95337d870beaae17d58cff06fb22a9ade132292528b180aa418d629252b0e508b789dac614d2841634ec509764bb0e408b4858cf51872bd7d0af0af2ed3b3452f)
(br 105
(pk 5 8 0x28e06755c17d55ce925c458579325f84b8a71592841622643a4a16442c4564a111dcd1472bd6f)
(pk 7 11 0xd105888170468b3a4f41ea508ce94d2c44ed3d032aa39320b9b2aa3b0a574a15641bcac8b1a5e688654b125e1a2284284b12b20a158d2f534815ec55c2fd4d15705797ea682dadfab654c132579535bc37ec38af55d9d1ac6fc37ac8ade2dec5ab20af2642942fc3fc25c552c40bb37d3b2958720454c2766f87fb4a2761b1654535912bdbf56c2d45284702ab3a3cc14ace87166caf5bc8b3a535)))
(br 122
(br 104
(pk 6 8 0xdebeaea3e85f5751752fa97ba617d53475036ab212e2bc534a94bc9917b05bca358d5904baf6191534a94bc8d)
(pk 7 12 0x6b097aea4f57d13d0a325e037996bea7aba8992a417d4bc992340a91bc2faba9de28e4d45f4a69de0a691a54966d88978ba8fa1751f4ef0779162b22c821d2f15e4c897855d475f54d2357932c0a156c8126a56408f1669a828ec293533a45ab2469321c12045493508f134152be8aba6a2f6081284af51c8d01cebd94258c8d5654d0a90abae254c51cef022ce75f4a91f57537cb1))
(pk 6 9 0xb332cc117d0b79575f4df50c32c32c810cb0738b10570e710c7132c810604ab9be5086e4a113132c711d5752a455c24c588fa0af55d5d03697e03eaaebe861d57574e937c166c882fa4090e2c57532d35)))))
(br 115
(br 98
(br 174
(pk 6 8 0x17d5fc47c2e9022fe34c2c64d48d53408747c5d0b310e4a85788f8af19c58c2851f6148d305591632fa55c057afe46a9aa38608ab82d58b51caf0a917e1871bcb3147049a8e5a97b2bd7f3cd13)
(br 166
(pk 7 10 0x2264bcaf2344bc2b2bdb7e1534bc732c58509317d2c4a91350a944c22c2fe3795258858d8508b092ac91a1536145d45f4b12a579023ca95d58729c28432e50ac62c60bac79752a450cb18578578a122d132340dabe8898be8beb1eb189aaa645822cbeaea549626f829c3391612f17321dd32a45a45382262e64389aba9523a845825c6f916898a7234d1)
(br 182
(pk 6 9 0x1872c4ce824c6d0a9174166162b8892468498c78be9be5881acdf1a246c0208b1522bd8f0408d15f5571d554d9d44c61c61d350d6ad22ae63d8717575)
(br 190
(br 70
(pk 6 8 0x12a08f2d412a5a95e7985781be58892abb3a051cb52bcf30af0af2d46f96260844c8b1792bc2d42d4c158d2f1930598da28e6f8d130559)
(pk 7 10 0x226ad88fac61e61e60df2c51356cacb3a2c65644bcac9261662ae5385ab562b672cb982f2ac966cbafe5898205aab640834436aaece82b63a9e60a71b44a9626082f28995e2f217923e4085aa62d8ac6978bf86ad8f0bfb1ed9b623662e6e6b2a56c63c5cc5c5b35fc23c26a409be25aae1431ad6cca3b9a4c5695d47d))
(pk 5 8 0x812bd5b0bcafe30e0c391640ad26faa64bc25e1161be40b2e56cdaad214e18229cd15cd59)))))
(pk 7 11 0x21ca90438ff1be598d88d8ac614732ecaaea5499614716d1c4175912fc0b354cdf0a98458a99525899615321cd11f5754d411614e1024595206f0fa54822c37ac646966081116102b691a28e24c2e2458d8ac64685d54725e102bd8fa54af225e1626f81f4a39622c6978588be8b158cdf2a4b532c63c468a38fa2c69781b434c8d5642a41022a64591a6fa265985cc871320815ec7d2bc5d416d44c85234b5344f5))
(br 121
(br 98
(pk 7 11 0x2ba2bc5742bdab5cc5fc0debaaae1a21574d55d1a59b1474bc334538458bd8d2276a9847cbf4bcd12945bc1fd871a62de146adb360c12cc1a242815d1fd732cd1f28dad0b794e14e6584585754708166ccb2bd1302d5692bd2f23415eb98a9857ae6238d314d1751592eabc99629a5d4534bcab26994e0af5cc5f85d4a717e0c85f8ba9b35cc2eaabb2a4387496d175335792d4b1)
(br 102
(pk 6 9 0x2e61825f845966a99a215352459a862f632c5a96223e2c46582ba9d842a3e29a3f847c9714d1fd8722c2da438a99b91fcc12cc8d)
(pk 7 11 0xbf8af5eccb0352b9aba4c85f9960a32a63e88d345350990a393d2355d143099564a719b2da4bc5b4ac92f47ccb06551f153205350990de182358c392f47ca92fc2c411658b22054932588b784297e358ac85658f2c51f024845a9a58b0e538b78e90cb54c46aba6982a65398208b2a497897a3e65834c850891ac34c97a3e294bf344dd)))
(br 88
(pk 7 10 0x5f4b9ac62345a466d6d0a115228e32cb35f4df0bf13516326458d8729c3a414322caf3042c6379966f9ba1de11a32cc1171062aeaac80da428b98cb0e5ae6d396662ac65399a17932c0cd5d4c52042f265837ccb5d4a908d1520c761c63c2bd4764c9318718724c335795cd5b0c7040996468658d89ba548b88374972a419aba9020979ba49b0e2ea0659021b4cd6b5730ba84a9d24b84a8498956b5735f4c558cb5)
(pk 6 9 0x74aba0af3041d2ad847c234c995e9aab2cd8ac825cca846b0e8f8579a350d634bcdd15b0344cd535910bf0e918e49b3605d91a2f2a18bc82fe8f94d25d7d315634bca5))))))
(br 115
(br 195
(br 90
(br 186
(pk 7 12 0x17e26a40825cc32a41262b6c0a3e09524c5f427454b26409ea698548a189ab6e13a26ad8993124b4902152157275352c4d10c0b0a26aad806f972e5b162e2bf85c5b36a55719709ab52d3ab6be8ab89ab1eb689a861861b36ad81cdb30615b374c1e5e773c37c29cbf4d5533b4c5)
(br 96
(pk 7 12 0x56cf306290aa98628b29531cd7308f8cd8d4b4ebd91a1165baba2f206fc6b37db32c61be336aeab6be85b8d108f1261da0d6b6aae04b23cb9ab642855cb337d8f029cdf16923cc515d2e69aaa689824cb71a2010cb3315650598b7315531cc17158d6d05e5ab286a98d642a5e18602e94250c952dc0d6469be34d3d)
(br 76
(pk 6 9 0x6f98a0953742a42dcdd2fd910d306b1b30ed73cb316d23c54cdf17e62a2604b96e618bc8bc9715fc5c55302e95223e0f2bcbda2f26948f8bb6c5633152f)
(br 216
(br 66
(pk 7 11 0x76a6a065473204dd0b190232ab9a3a708b28629653ee408254e106fca7704c55cdad2fc34c08f6ccc559416ec781026296e7986982bcc51a6f0b36ad84d4d104b0258f27698aa98d2849b1e1bea9ac6898708628d588b2dc5faa61661853ce6292609320420419c9316e62976b1a5e0b196e102a19ba34d3d)
(pk 7 11 0x54c2b6409be6187085d98ab983148b0bf1be18a17322cdd1be379621a612e2a63c98a0975f49a9a24682bcc515215ec989a8366be962629be40a261ba0b73756902a96632a152d298614337425db92ed634bc50c2a658ce12fc2a458c2bd4337415b5f5811be7098634d3d))
(pk 7 10 0xc32a613534434c2f254902ab86f8bcae6ada2618665d2f08d1632dc25408b1cc81374e10b198a0af3148d08b2dc59458d9969dad1630811bad984982dd7f65d5344c37469a7a13b56c4d469aa619b34c3452f11324c17e0a95e4d15b4b110c4bd4371485)))))
(br 98
(br 151
(pk 7 11 0x5e47985d8b8b2618679afe08d6e46881da61b7e5484b825c5d92a0db6b49d06f2a4c35a54317916574c1162dc85076aea1b95d4c0b165e5b30408d630d436ac3661c25b8d118b1c2604c35a4085534db366b2b2ea982145f4dca621655e4d2ba6498d28a91653262cad282ca2ab266949705f5a11e4a92cc2a4c347c2a44b824d850a95345d0b2a9a618408be83da31b66bd96547c992ed63)
(br 137
(br 169
(pk 6 7 0x73c8b15b046b62539be62c17e1beb89ba3025a430276aea2e86facad98b28574b296e3f8548b49661621621656745d704a737d97)
(pk 7 11 0x17b0bcababe8182cb9d337c1bf37d7d5ec5d45b424c633561661711e5a502bb2e6f88642acad986cc852f614e14e6f8bd9930c137c8d08f152d5adac786f8930379b136c69454926c7ac60972dc5f8df04b9b61022caaeafecd8d884757959466cdf1655cc0f33057d575bf0264a916e4787995e0ed23c3b4578d61162bcdf7842bd7363d5b))
(br 186
(pk 6 9 0x379d313559424c47cc3173285a756c5ec73dd30b88a13b46a46d85cb5e2e2bfafad98ed85ed6d6cc35637a86c7aae2d22d269dad0df18f0a91d331e3cb729aa9a0bf74c2fd3502f2379a709374db373ca13b553)
(br 109
(br 214
(pk 7 10 0x6ad530b497f54c574b48508bfaba608b69695345d6f43023c89a85088f1666f98238214d5b5b9214356a98e62fa17d2ba509822da5fc790b6ab6cc8b68beabac08bad385342c4df6e458ca69420a98bacb94d5a456cb6837ded574c101747d67417edca9a03fc971d54d30c534991e565)
(pk 7 11 0x1635c456c5fd6330430cb188fa86a6863cce8b19ba2babeb3214d6d44ed5d5a41a6ad8d9ac6e98ae95b17f58da717417f6cd571cc64c31e4786f9970df79c29c5f976d9aae1a664d5b03f9be36208573c214b15e57f0b68498b694eda90a2ecff58d65))
(pk 6 10 0x6742ec5f4f35fc2ed731735741be5ccc3026a3f8d65ccd1069c9d5f55d3cd5b0a68df594d5837caeb82adaa62a60de56c630b693118da52ba18b29a8f95b37c1a7204632ed63)))))
(br 110
(br 96
(pk 7 9 0x4d4a184985b9322e89a858d7f2dc771530b72bc67458d1d04586b2dcaf1f423a2bcb7285131691535942ec5b454c6b2ddcb0498bb0bb47d6309550db50a181dd7b2864a97661a5e12a54c2bc254c306daba5481860de3bb5ebf82ecc34bcb72842542dca9b6a0af254c350d3d)
(br 95
(pk 7 10 0xa75cc29cc337e0c629c8b054d5d0735cc7f061aa65396e03cc37cc36cc8d55c22c4eaa608d2c408d5b422cb7214990b6a5e1161169a8b6902c893ace8d604282a44c906b986f986ad8a6ac6c885f4132408c320d634bd1f)
(pk 7 10 0xa92640ff1cc37b225385489305958b24d130df1430fa549625780ee24d630ed64428653a3e6d85086fa869e820450820dcb2a5634bcbb02dd69654344991355345a4d885085d90235858d95169714954f40a112a2eddb5a447c16e4a976b1a5e0b4a5e4d429c58d2f2dd9536c25c5948108f8ee6d8a18ad8bb7153d05b858d4347c9702554d58c1c5432ed2f1e4c3)))
(br 118
(br 104
(pk 6 9 0x1630979668982cc8515210ab697e17b2da97829cbf0b3304305cd44c5745485f85f9528fafa09d15213a5990ac88620a923e6d84289a96d274304a92fc73)
(pk 7 12 0x1ad852cc6180d64696689818557444ca106b0bdb0aae966469822da2a6ba823e1669dac654c21481235b50a9a26ae856c83058d9147c8b30ca92fc1422e856d3518b14d4d456c2e6a98e6574b76149d09d1632846e40ee5b9422e82753503faa65b8e66085b858db518604796e304b91732fd13047d8108f6e45cc50d4d644b900d48f6d41cd732fc5d1e42143982e95b1735342746f9860fe09a17c5d305970bb11f5cc37cc350ca12a4db))
(br 122
(br 104
(pk 7 10 0x598469750c402ccb137d7d55c08d2ccdf54c7314d0ccada4084d41f47f2c4226598b69352c48d0c429c5889a8d3135226469663990a1625ec24c25c264c34bc12e59a264681f41666d8ea2fa09737c3226f8dea69620b990a3791a1887374ca9)
(pk 6 10 0x17f0b337c0815f49a8408e21021325991a07525c5346f2a4df30c4d44f416323d8f132899a60b19a6898214b75fc8f86454d02eac631eb993a4c834c7730c274a184c8b193529c7f08108107f1d5912a4df36cb9))
(pk 7 9 0x3c8b1a5e16e25e3892a6185cc850850479166bcb70b99162e9525f8be8c7a262fc44c30cdb28430c29c42856d7547cd3254c108d11312f1431756359512f5ed7d2a42f2ab8c88df534644be8c892aea8385ad0c15f549274d1))))))
(br 180
(br 98
(br 151
(br 104
(pk 6 9 0x812cc1bc51c711ad06f5d4b32d41bf06322cb11470632f64093a5f823c28e2393a3385a8b193b5fcb292e59819d6b48127450d4d2bc8517d29a28e186a68d21475f42bd4d1d4a9)
(pk 7 10 0xb18a3a3a35613aa38b22ea28e0b31bc9727428e8e9c1214810b19024c4274c9879af6a3952163614ba854c366c2ac6d8816654afaba8de28e10a2c6c28be8a3a3a548debc96a0e22ea408ba8c58a195365c32ea9b560eabda9a54812ae782eadbac6c5851c952b2bd93a14d62c62c13aa3af6ed952ca8605ab0c0b2e3665d5b762cbf85f5a51952fadb86957d5fd636c4c3))
(br 163
(br 213
(pk 6 10 0x8997509d1975342fc65db75d412eba85cdbf605b130c674674c9ae62fa226c9b6210a13a6db7e688bd82bcf35fc10abf847d971ad5fdbd36c29a64c6744084082046f284c9b82d68a68c15f57f44d5d)
(pk 7 10 0x1130cc97530dc32a60db37c5655365c5e412ea99be17e44c5d5532758f0040b9ed6b4a4eb6216e196ce94d14d5d5795cc1a23986590295e8983985f55d0aeafe57a265d4550d10af44cbaae613a18219d2149d34437c674dd0ba85cce173d9d27595060afeaeab2c981a24ea9a0ce93a618f3574be8790c78d15341424a97d655750b317d0695732154d3445344eb2a1821bd214234c15fd5d5657b))
(br 191
(pk 7 10 0x1b3061b66db8bd97317364cff033a409866fab21e611325c3055d1c764d9b0bb17905a9026fb6e37a33aba86c5ad2ead5986d9afa16e0af37d132e6c78c99591a12f2162d8afa1023822ddb163d6319318208538409d564e137dbf1635e53b)
(pk 7 12 0x19b0db82bce1023db72fcf334413a2bc8137d9d089b663c2578970ccae6c98b988988991ef0b6ed88b68d595925c988988a695b0a714227b6e5f8438cc80ba4eb32ce9753264093137d5303785f5312b22eaea5345cc326535735d4c2b2a18564c1bec5985262378c586d898a266fb82366382534d15cdb158d8f))))
(br 110
(br 174
(pk 5 7 0x7f97d5fc37c44c384655856755b0f319b0c15f513070b86c9afe0bf98647d595ed47)
(br 202
(pk 7 10 0x1432ec950e1344143344b104bcc3384950e16c4710e10ce058b3a50c8d1c268a9a0bf0b1b62978e25a85f85d9420bb0c596e5f9021765094e0459025b84a9c25a833ac893a15ea18564af051c8f916538af2fce1344850bf19125c15e89862d636457319d142a385d83e857a8651cd14bca9)
(pk 7 12 0x4a8b1902bf83eb2e08f92ac09c20274811632558b4bd430c5ac623eb985cd7164c276bf8594a6b3663d1f15308fa76bfa5e7085f45f58b4bd430af17f1cc14714d34abd91a4e8a182fce1286db8608fe5385cca19c25790a14d1b6b9829d1f51ca96fcd101acc130c30451c658d10ce97e4093a0a3b3a4e847d851a26091ab69430898899964b85f831eb1b2e2fd1320454d472a4df)))
(br 122
(br 104
(pk 6 11 0x2f233663c3d0a1962dfa9a06fa26598d88c79b32e4b123428e588ba9b62fa09a3a832ed896231e898db0f54d14d0c7a9a8991a5485484291a5a8a182fada286d680df74ca95d458cdf8e2be8a39431d436219c852349d)
(pk 7 10 0x2a409751c9d34d1f1470db0d6a8e5896ebf80a963cd307536cb901fca95fc11e548a393a6d962bc85486584e96619619613a5991ab69430c30490c302091a45996378619b6549620850852748d0a72860fe4e9b622636ca92e4df))
(pk 7 10 0x356be94730c162c085fd4757428e469be6086983e8b992a548bf92f2344f45f430c17e37966a39526f847d7f0cd866c857948fb0aa3aba09560430cdf14716306ccca8debda8e61a5e10a186186e795202b92ae284f415c951c5b12d4bf3851d))))
(br 185
(br 143
(br 172
(pk 7 10 0xed5d4474ae9a61ba1da3c81e53b2cc5dbe61a61c21ea689662ec2ba2eda70ed73cc11ac06091a6e8c50dd15d3cc5746e8399daf38fe1dae7b4e5f83b461a76176176d9afe0c51c2694ba8a687254d37417e688d298a7690acab1eb18d2816646b4a60813a5c8599a27aaf20c1374235351a72c662aba1a217e6081a7305852745d4274c12e5350c10a713a6186d966a185f85f98207330c234a70c30a11ccdb1e4c53b5b7)
(br 186
(pk 6 8 0x152c882f2db8bcb26c7aca0c8986e18db97b5fc5ece485db260a93447f0b91860c530cbb6dda756c6dcbe85c8768be8ed2d450c2fa5a98adbb620d16459563d63)
(pk 7 10 0xae9ab69c58dcf0a3b021c25c8574c50c33b48d6dc199574176adb26d383456573c0ee4e8ae8ed1fc1da3c830d5b0beb4eae93a1da34aae98262b6e2ba74c5740e0afaae8fe0931864eb6eadb4ee49b619d1632742a54d3d458c5d84b89930cdd070db756c2b66e8b1a9a2c633258cdd2a46c410ad8ac670b1e06188b385ab69cbf1ab0f51ba34d650b90c30ed69d350c334d5b36d91)))
(br 191
(br 152
(pk 5 7 0x535950bea26ae98a2da3142fc2a6a3996898c89b61b60b563d6d634ed)
(br 206
(pk 7 10 0xc33842fa549a205991a2a4d13d46c425c5d4a95f4302102d49423022a454cb288d6c4c3017e59982469a2e78d283c9521a544cacaba7998a159614564af0c2b02322d89861b144c2f6468429593846b34433632ea9a2619965d59574dd)
(br 215
(pk 6 11 0x17e2ba22ccb44c2c6ae8ab9496fd7b15938451cdf8332aba8e14725cb70a9aba116356ae9963f8a981cd5751cbf15d2bd1319515d32a428214284dd3b4ae982ac8a397b5d4c5)
(br 98
(pk 7 12 0x1e6356e78b18d58d5acae78d585f56305755b05d58cdd205a7724db07308b153574b717d0813b4cb06b0b192e2a428e5a8665d929a5091665822ced03595d6ac574810a98d64592e5b8de06c4692a48b0e61b36c416a1536c48b274b703993a1e5bf16473ca12fc57456cae96a57a2632a32a42830abd8cab02e78ca9a758d4d029c6d08530ae79da1853755d30559)
(pk 7 10 0x159226428152abb220c3275597145ec54a9a6e82c65b8e4a2607f36c1ad7b14d385593755d03047f36c0a6b0a3c85358527425c1cc7f69cdb2dc22c196899babd9da0e12fc345910d15640db2a4d115e7a82a49717e070cb7644db1ab2fdcf3b4b3)))))
(br 199
(br 87
(pk 7 11 0x17e64c44c6114d2e464c1527a97232211d565cf185bf01acbf3741ec385590a6ab229a29ab1af6159694c9aca4283d952628322d293a29a6285ec970ac9c2428ad850d63644a9374d1062ac61916c5a50b1aeac996aca82265643d4b934453429aac91a62b6e2ea23a5f55964d79)
(pk 7 10 0x1b653824d9758c15b2b2cc8142ca94eba8caac66282a46296213a16212662ac65381b6538a6b2eb19666892e0d12cccb8629b30c536c0f2ac84e9a24b94e1755341a212646ab276ac6db822cceb325d46645d8ce1da14e0db3b462976e4ac603dac654b9e14e11a628e7b7e18a6fca90ad83859964454d752d456453454aa662af21b61065d86dab62b6a9829cc10d891ad28a10a7191694314a12a41ecbb13ced6dcbf))
(br 171
(pk 7 11 0xa39750574853855962c384bd8314ed0c55643326948b0ba96abc86e9c2a3b661da039942769b1314644384c0ab210a2a41024e8e6ca82a4c366c62c116a983b4a930d9b05e4a95c409d315535d423454cc50e10ceaa662af2acb66e994ee780a930ca715c17b655ab0655cf56419d4d5590dd6ad916cc736fcbf)
(pk 7 11 0xdd03448556c1a218a64cb556d130f518b07098a1a61022264598abc8309a2e190aacb7e1755e45d559023416662af642a9a2b2608548c89da0215913759d56dab6fcbf1911da1da32662809730cc55d46db2e04e854986c895edfab61ba0d11da59b2617e344e11cf2ea0c119b0db285cf5e41e46659d235b706559929c2741e458af24985e5c109d654b364cc5564ff)))))
(br 190
(br 171
(br 111
(br 96
(pk 7 10 0xa18619520a94f5d31756342a45c85491adc8ac8574665d30a16e48d22c58ca93741666d868ab208d22cdd16207044b2c51374c2cc2cc8d15951db93142644f49d18a14332e51c9e8de0a19663589e976c691a11a18a458a93751d08d01ac8d44c2353d2ccb5)
(br 78
(pk 7 10 0x62902226a68ac88d264564549b111326aa6b7a0dd1931c2df9021cd3145d0aca862a44f5b11c4314a197f0b51ba3085a959234996642fc63d8d0bfb6207695263d8d316e997617f6cc44d8f56d63061b66076b66caaf60b965cc51e70b906d9a27559565c6558f50c18a31e0b56cd9750d954d575)
(pk 7 9 0x1ba1865f9161433743753d0dd17e1869e916cc86cd7f19163ce982a98b17f19163cc5bf65d8c786cd7f30d5b58c07a588ca8de85c5b35fc5cb9a628bf86d92e18a366bf830cbf5ec3d3b57507b13d6642cc990870a956c1529e8ad932d8ac6058b2e0b125cd16cc50d351950b126aed82c4d11350bf89618902e698a13d09713521db330c19730db350c72c5fc21cbb17f56db358ca95d4b5)))
(br 95
(pk 7 11 0x2f617b6ccbb0ba91362d470a6b2215d314f30c51990c5264810b5152264c36cc3846f4a906b13503159915ca930db30152c893a2b9e6cdb7e17628e5486e8d896a708898bb0ba8b530ca90dd04ca2679aba62afe1da3cc314315630b1aea549021752a456d1351d8f)
(br 87
(pk 7 11 0x226aeb2e1c96cc5d89e9e319744d4762c57430cbb05751313564470b16a387e0bb64c50d9719332e0c5565796cddf0375912a42cc574c33842e2d985a81ec2c4e0b665a92e898d98e095d59470ab262afe1a650c5491317f6345d418a8e8315bd15906119cdd3449d1750d1374b565444c3d425c30593315595e58f06e95206098654a7a0dd64c3d4610c30c3314bb56418a1e86144dbf)
(pk 7 9 0x588db2a4182308d31ac16a32a538d30b136ca9204162b18831662862cc1662c4a7564c50ac98a1acd30d11653142ca629626d92e0e14f41a25985986589d57432c97315131bb14e16d25d8f58c4f41715d42265a8921021c96ad711e4c525c65c5d4c50ed0db25c58ccb94ee58388c11951713157530ca96cd7f))))
(br 177
(br 199
(br 202
(pk 7 9 0xdf1ab44c1b1725c1644392645b12ea8e8548e499119109d30a3e2133069bae4b82d88a19915d48106dd91344255c90c5b92664c8aea39270465872543645b105d0934bc2866eb2218a645752a46c430a645b14bc645752d497)
(pk 7 11 0x408dd152db89797525c4c40f24b8a95356d0608c98bb185e750c2b2609751c229a3c619169db356d6d0588629b6fd8ba85883d5c136d312ec1ba5d85348d2c51f50cdf0588539b65488111f0db3d41ba5381025ab920b52cdaf47d430a19a90b5704b1314970548bb50c3921ad56da7315b706d87dc1968fafed9a5e6292e768645b3036c5ab9258b822fec686e8588b29b6a197628618a0dd725c12c4322e0862a625fa3e0c56cd5b37db1))
(br 191
(pk 7 12 0x1521b6ae816a979520ed36d5d634204ca95d3746ac6086daba1656c4ae9ba0a916ad8a3e326196305a10c15e42d45485d5c916a8fb2a32634e71dc90b28e496556c64dab704b10cb0c32ec1851c9704b51c4971ad5d51f6c5b33140b54f4df0ae9baa69c21862ec152d0a9a37c1e4548549ea1522c4c15e56d)
(pk 7 10 0x2fc658bb1fc32662a620374c519cbb30c31462c3157976419350d955d43168f8628d1186a1b624b86c4dd1d911f6c4c52da1b12d4bc860adac98ba8b5152bdb6e04bb4a62c0be61ada498c582fd8b04bb8250d791fdab06e98a16216a6ebee0b53742d4c50204ed375f725c1ba20d4314321c1426e83b98adb85886c4713749730cbb69d2f)))
(br 173
(br 191
(pk 7 11 0x574dd069c972ba6e98a12e226ae9e615e6941b6d2b863620ceb6237cc55d5b330c0b76a48f836d5d2f2f2b4a0970977955d65c1b736cc50ba91f0c52bdb72a43142dc1dc3798a6d92ed98588ae9ba0af0af37469cd98458db70c6f25cc544c1526284395d11325da73cdab02c4af2ba1a20a66292e7f81bd70c973145746645745746b7041b6deb86629ba898ac8c53cd93)
(pk 7 11 0x30c17570cc36dc6cc574f35ec34cba95d64c34c0ce95e37b86df8c88579be2ea8f857a26db889836cdf1fee1b2e15247c78ccb84b9fe1d370437d596fcc3020cbf47cf35ec5645659b0db37c5d43746db828f86586d99724cff64d4701acbf2d42fcd10579be898ce8565956cc08b15e6fb668982b2d2b2a79af60d136c382d884bb4e28e5f9e628e89b5635606fb821be6eb32ce86986fa26d8837cb10ccb3aac92e0b937d4764d8f))
(br 163
(pk 7 10 0xde85486d9133b5ab04bca90a9322e1b7ebd89a97f01326293a8f80c33149d47dbd025dc130c09d3151f64d7f36c304392d884d5b16fcb51352fc0813741326e86e982d28cc8dd0c1694c56ad7f44d5d0314e1534608caaea2ea332179314664dd65d7f64c78462c62c997146943759130aa697505d4a130c7904bc7fb26c28f097562cc15ed59)
(pk 6 9 0xae8608cb9866552f19316d1b10e0af2d5b66362182e5b26b2afe061b7e97897aca0bb30c47c1a297b2e1c15358f654332688df0ed03046b63cdf784071374bb30dbf56543)))))
(br 118
(br 84
(pk 7 11 0x3794229a43822d5708d58c2848f94d30c142ba89aaa617963db151cbf17f1634bc2da8991f2fcdd16309d0c350d75053ac623e5f9ba25e23e2b65d4a130c2ae11f30d6d1b5186b1a9a3aa28ebcaea5c8b18810b6b8254d470a68ea2dcc32fc7936c2fc15c5f9320b691647d47374d1)
(pk 7 10 0x11a0f25b85b8204bb214a10285851645b481050b0aa682daa38812fc992742ea4b8509b60c2a5e6585d535036a862ea9a8ce16e26aa3b0a6d93a5c8564a686d8234992cd931cc2345d440a6a4b8468b68b69022da2daa9a8e4e84e935081234b3214d1135021481234bf0264bf2dc4d4813740b3164992da0a9a5e27831e2ca625382c9325b80ca458a98931e4850b95d53532cb5))
(br 110
(pk 7 11 0x1855356d2743325356d032c972342854d58ca9063d5750c5f85342c56d26a1324093a6181527996210a06b5b49d16d44cbf17b30c56437c384851ac16d1ad8f50caf345bf0a6b0a35602bc85344e15fd656c41572a5711651c95c5ab050c951433448515b2a4af19708509553438250d4d605592742dc8f8a18b51432a472c382bfbc242bb20bd92e688e091f61434423ec2b92428a185fdcb284a9534615b158d95)
(br 122
(br 104
(pk 7 10 0x36258a6a16347ca90579520ce9792158f0b91fc1d4a95b46d16d15219d5b5ad040ada3a8704ceada2da2b6ceaf29a93a1630b325ca39522da34c4d42f2b6a8e45a9a0b529c56423d572cc6641a6a3952bc831eab9635e5b12148d)
(pk 7 12 0xb92a54d1572feb284bd4d58c0a926a23ea39864e822c6193a17606f22c15729d9d20485040afe2e2979524699629a31e8984294d13a6d80c7b02699b6368812642644d42ea97952a69865c82c65b52f23428e2045491a6996abc80a72cc8d32c32c32c8106196616665a6a4e86589d06f03186f2cccb234a90b690231e5496a11a0db2753514709744c56c534a136ca92e4df))
(pk 6 9 0x10a658c358c9d04bab605d44d204df0db1432bc049a264689a5992eb19a2058d1d2fc8516d1651a68e885344b5))))))))
(br 110
(br 180
(br 97
(br 96
(pk 7 10 0x3e850d591148b0af1432ec0bb62c30ebea86578e24a8614310a106daca5651f34c15922c451a2a18d20a111406846f4ecdf0c53d0df05ed7f0d55d0b10f222ab21466881cca1050ade2ca9796e097b72b294315d5ecaf2548d)
(br 166
(pk 7 10 0x5fc11f62d976c43426752f02ed874bc61c24cb7205e92541c208d64470a3e6881c2578cb344670db014e70baa8f92a1961c2578cd8a1a5e51d1f345d3097b561bf3fc644ceafeb98c399b1634bc25cb9a8e8f9024e8cd8a188f88f9a2c8b0e1737057f0709460e16dd730c50ff2857b51c0a3275ab19558c0ee51850ca347d874bccd)
(br 56
(pk 5 7 0x704a15fc5fc9d0b118b2864ea7a276654c3a5e28627618a2868f8a18b52ed634bdb1)
(pk 7 12 0x8b2343fcc3942dd840854d6f28487095162234f512f0cb51c0df2053b25ec381427088a08d1148108d1ea4a8f20f554c5f91f34ccd17b1a61b714e669c22b21961912ba9db42199565dd2048d02bce134423e4bd47010e70a8e6889ae98cb82bce13446715b12a162384db6145647f8bda761be322a992f0629beb7996097ade51d972868f902ca87f847ce136c0e117e66b762f697a8e15b665595f49d))))
(br 112
(br 104
(pk 7 12 0x64463d4d2fc850408a7097b8a5a90ab28b195e1521525785f81469793a578922a62a421c234a30df88b6449d9525f8b2851a5e5790ace825e4096a1feb993b13b09d8de9795ea185f4a90af1624e8254b51c41621b65399a2e62e6a3952a6854831c951522bc29a6990216f3cc32aacae63d85491acd8498c38765595ec56456461d913fc6db2a5387f95eb282a4bf14d32a13b1bd432bd2f2151f)
(br 174
(pk 6 8 0x5946db3654c31c2fca99520b721410a5f8a38ce5399ace811adfa8e28ebf8a3866cdb1bd5659d5bca10a316513a0b2b0e428b9953274a736c1024294d564c5)
(br 90
(pk 6 10 0x775652042ca408b29955cd9108e90214711f28e40a3a102b2b2208161d2f0e2e289d847c814bc0cd0e43c92a097b2a5bb6a0af0e423e8e8f22a5730a31532ca31e2768fa3ac882c65f8b72542fca34bc81215b1)
(pk 7 11 0x18b6446454d19154d8f06988106758f254e7ae6c88ceab2b7847d85062ae6a68ea9590336bd9a610a335cf25437eb984094254b222b2c2b3aa382a4ff0b782e8a1b3a3792a336594b790233618b58d656d4db16316f3cc1fd530bf05fb1eb7902081594a9b6a16558c3a632a32aedb7eceb1e2a62a654a9ab9b224f587))))
(br 109
(br 104
(pk 5 7 0x6990a10a304a90a18ce0beba65481f4f53354d2c421413b25d2f09713a58a8613a23e334b134c81)
(pk 7 10 0x5cd471731536dc2ca6454d58d8f0c290a322408675590a9b3a23a286348d2aca42b2269ade1122841420ba2299a588bf8a9a8625c9516f097142c885355327423a5088eb221a62c662aca429023360c517eb1aca54db50d30d20b12a433a428d2ca8595630f57145b47ab3a152a68bab9b0e2ca47c5956f11f2fa376b2b2e16f54c11f0bf5bcd3215652055d))
(br 121
(pk 7 11 0x234bf2049d0b7b625484eab22de11f20454ca92c423454c9d12a2a65497ec38254c11a610e5485cc3fd871e45ccc392a2a65496e0cb16f1b163c8554c11f4749790a499020cb4bc34ca1b620e60e64a9825896a16f5645497b05b91327a45866d132a48d0b727a2fe196b7b362daa9902ae8594d30658a330405f2cac889dada4286448162c5bcbe8c88c5a5ebda3e5f91a0d317e25c1a64b93a25e548a1b6238822ca90cb3354d2c4d1)
(pk 7 10 0x16f34cc5b2217e16f20463d7354d87054b8206292a57b6212a608a98382c7af6e282e6c392a608ba2fa4bc62c34dc117f2a6ec90a12e4ec1166290ad89025a8db8b9ade09347418a40acac382a4972e619163c9782fc458a1862b623c90ab29025a8b98d293d5955d06fb3a33ab6861d9d2dc5bd430b506296ad88146669bece90210e362b184f5b12d419b32ca337ca904195250c5b4a19b11c4d12c4ff)))))
(br 185
(br 172
(br 118
(pk 6 10 0x2fcc28c29ed26430c2fc2843851f30d850689fe1e56353408d55cbf0215a72dca10ff09d91a1e6aba6a8f8428ae9420a106f24c7116f63d530734791cc1cc9947428c10a4c96e4698a31e31e6051f50cc1)
(br 174
(br 96
(pk 6 9 0x34c2fcc50e9ade798bf96f1353cd5306b1a734cc3079a3e2cab786d821cdb3142ca628e92dd970ff16e2ae5fcc35ec23e2a6dab022a6cea6a3485bd5316f09931430d1f3fc8d)
(pk 7 12 0x3498acd9e629a7f836ca9b0269836da758c1e6cd8bfaa6cc81975fd5322c3a41fed380a1655c169d4d30d631bf0f347cb79a66687488f9bf53454c1868f8c52642dce929a153214748dfa9ae0b2a1a60a10d39a68fa9a0c51a753563124c372453455d9b074aae69b0219d30c2a6abba634e54d976649d))
(br 104
(pk 5 8 0x2759521455c214e10698e08e24e8856543859d66434c3fd7b0730a30a3264db1471435ecc36fcc1)
(br 97
(br 202
(pk 7 10 0x5bc664254408abb32d28ccac6748bf85288f8cae489553406291f22cbf1b64b83985f91f0e66987058117f14755d991c5c501ccdb70461437eb79850709162545f73d816745fc47da50bf81fe50902e0af60e090266862e484a97f06755d815349d)
(pk 6 8 0x32e378608e13a433acc8a6b5262afe34a04530471434d9d205c102049d674c51630a49420ee4a98274ade2de0ccb52c8aae1a7664665a90ceb32b298a13a07499accc06708b78e0b4e19a5bcf334d1f))
(pk 6 9 0x29a0cd5341b64b869b8a1856059d06daaea6b362de30aceaa64e86954d19d59417ec08705cf5bd531810e116f34a69bda1c955d4d66c85)))))
(br 200
(br 116
(pk 7 9 0xbf08b0b136cd305faa612a36c0eeb78bf54c077205a5474792dc23e6982c4d32540b198eb296e7f8578bf0bf62c126b295331c6542c57d0ff15e1fe2bd4371c47c57b164a9c25a83fc5aaca13561c2fccd5345345b82bcbf1a55bc58c3354d47cd36a42ca58d6f14d14725c50c0a1335953848747c384578534d347cbf62cc3)
(br 143
(br 166
(pk 7 10 0x126688ed05298e2da2a434434565384bf3fc15219a2a4d12c461c274549da1c22740a3204cd08d2a4d3344bf3cc2c431c0fe589a2d5819a589a269814e2eb4e1a2b2868a3ac39b612e09a9b6ca8e60db12ac09c21a534c708468e10a392e69828ebe92e11b8207338469ca39a6c28a38c3ab61c16cc6dcc0b36aba6a3c8344b109729450c2545948134ca3334c3)
(br 76
(pk 7 10 0xaf16531c2da6d8b296d3ccbf0a3858cff5bcc317d2c62f62fa308795bcbf2340be9e6ab97e3665b41ab5f4f31b6abb3608d3cc22cb183686cd5b33258c4d5f4d12c4a918107a98f5bc3624e8af05f5bf6c44956c65420454afa2fa7aaae798538ab9652fc2a44e962073274c336cd3)
(pk 7 9 0x5f4db0384db335650699b611d36c6cc7a962ad8708d3594d109a89d66cb28b29cb17d044ada468a39a6ad9466182fcf33365945d06754755c36c7096d0db06999515d4755d9b0b50e10bf3fd634742fc1a2468538ca97e709fe0699a25f8654e12d4f3019ce161c16cd30d3344db59485)))
(br 161
(pk 6 9 0x3cc7f8b28534a758c1764687f94657b1e34e362c78beaae0ff33aca82bcff18f33acab62b281a618f102e08f24c9420c7acaca876b5661c8554d6f)
(br 80
(pk 7 11 0xa38a69860ed51c654769b61a64cade29a11a534a908d2ca196a69c27f8c7855dc55bd8b1950b71653fcb51da32a11d2dc594e12d454ced7140a9852986408f25b8428af34c990ff0db3340b73fc8130c0f25b8a93b54d7040b2b9e2a616579cdb34dc15bc55d7b15329a079204ccaca2a61b669932c387097d0e116f34c1955f56f09d3fc5bcc38f20ff535c9205c102dd5b3fd9930d9d)
(br 197
(pk 6 9 0x336ab8d982bd4d51dbf2fc58c58d4d0f32bd8f03624eb36ab863d9d5956f0534cdaae14d6cc6ac34457a9aa3b7e5f873cb18af5358f04d59b55c675655bc6b)
(br 195
(pk 6 9 0x1f137ec7ab638a4d5530c7863c5b9e6dfab631ea9a9a1a61765b8b6a9a1a21a6408c785b93246b4a18f69431e42842892e09b107f98f56d9933444c2dcb786d8a996f2dc7f13b2bc771e565)
(pk 7 9 0xab98f1575342ca55dcf1571655bcd317c12aa68bf8abade2de2f61a6aba9ae485bcaba6ac093a0af6fcbf8d283d4817056f6c4c30ad9ab76c2aebeade1ab2ae4eb921576aca695205b4f56ad7d03357d34d570d2a9a2ae1e636cd374ca96fc15edf8beade63c366c7873d955bce16c4d1)))))))
(br 137
(br 121
(pk 7 11 0x315ab32c09d1e4ae98a5b8a98febf8c796505bb7eae95e28e35651c579460a32145a8a99bf5740518b761479214ed314bf19917b57416e2f85198a5f8ad8ad96a17b2355d2bdd7026a57abab78578beaae19d5b4d12c5c9)
(pk 7 12 0x5f8f263c17ea996a35e116628ab822c85314bf02fdc156cb70c50c52fc5fc1fdaf24c0fe6bd7f051c79314bf0cc97e5496ea99da0126a9b3a6386cc69dab25cc51ab09d2ba2a613a13a2ca428d662b82ad96e0e922454d651fd7f0b1b4eb782a6548689a60733b4b72142ca2ca4c81e4264b769ced214c52fcdb))
(br 228
(br 109
(pk 7 10 0x2deaeb4e0a915729cd3034c8529c9d38455c15729c2aebe98e7093a3d8a696303f9a629ab199a0a347c2755709d264d12c4574097275975f45f4e90081705633157f04e98a34d1f5345bc274a698a4ec6ac5756f14d0811ab5349d3143825756f34da71cc2de438b791f274284e904a85093abf80a16ac7916d2758147d4d384c3)
(pk 7 12 0x17d05a98e7093a7f82bd6f0af1a4f357415e7987f97f07f8972bc3ccd3176ca92a58845822ca5011625d9558ca5204c50a1051a3e409a612a284e119d2ae2aeb8855d8153435655c385635f5b11e4362be816e3857d5fd5d19519908b7057d0d2afec2825d47022c6f2bda555c332d286a450b4a4caba3886c41e6caaae1351849daba5785bcaf2764590e17f6545fd7d0b78b796e3157d3fd632d4c3))
(pk 7 10 0x15318f2a60db2dd651e45948501859556c23eb1ae21b6b2b262ca10ea982fd533cc2dc31424cb70b196e63aca7f96a1995f451cbf90e126b18528a397f21c34e62862acab18f20a1a768f976040b323851f03b847c77314ff58ccd30c36c5ec5ece15fc163314698c136c15b32e5b8e158cff59416e4d4bf54c4d4cb89a85796e15e608e22fe1971972dcff69d6330d5d)))))
(br 190
(br 97
(br 96
(pk 7 15 0xaf15756455d350d29633fc6f858d654bc2ca97a7ac3897837c9e94228c12a5095ebd82feae95e097963254af12f5256f17f097a92b785e25e0952845bce91dd8715d2c617f575471475bdaf2dc336b7837cb13a5350df13d0df13d5bc6b6bd431bc25e508df2da0ee0af2c4e94d45bc2de63a5e37c2ec2bcf30bb4bdaf50c8308d0e91dc0eed48f317cd3)
(br 60
(br 216
(br 177
(pk 5 8 0x3a4b78a19ea12a34e36c7057f31447d433fc382bf8e111f50d3b1652de30a316196c2b4a6287349550d2f)
(pk 7 12 0x1c16cd7f0ce87ab22d584f4102698e0846b5e9ab2279b36b7aae070b82bf823e0335c134d1f3d59166c18ad9afeab82866983cd353d5911c128612a7485789a8d366c50d2f265bb5bd6516f047c9d2060311f0b7a3ed3819a3ba3e3de47c57adecd9a619a18e8f8c2afed986cc34d9b55c0d36ed9b5bc03bb82dfb7611f6fc5b81cdbf3ae62b52c3b4a0df8bb6ed870af1fe3223821a6dd847cf5645ef66d6f4d55b))
(br 195
(pk 7 11 0x2ca352adb4a2762fe7fac62ca58c0c53a56375c286b1b329784ecab834c456943fd633a53d04bc731e73b6ce8ad9d2e0866d5b06fd6f25e3993209e9a6ad82edf558ce906fd5b1cd4d6a455c74c1fe2fdd36fd5b12f2ec4bc5b869847cff58ce9335990b6ade55c0ee18a0ee698628d3705d36fd5b605bb)
(pk 6 11 0x55c1477046455b030a4b98a97ac640a9a0a31e6b7833a7faded58ac95b03151f534d38c6afeb18cd8cdb220d3a3ec8847d9158cac93234e25eb19d2b7bc22b612f47d63665a3)))
(br 78
(br 166
(pk 7 11 0x16e668b6a5e050828db747dab56c23e68ac6c88ad82fec5ab21a61be50b22ab8ad870ab23561c24d5b76451f1245ec2f65fd5b23e0c8b7ebd86dd3517f5759b55de112f2aeb18204cb3421021356748f963655916adc906fd8756c30e8fac63760f7b82cdb22abb6215915b6ad5d1591c215d51caba6a3385655d0adaba6d84983855b47c9574d81)
(pk 7 10 0x37ee9b365641c26885f91f2044ec37cf50d347d910d1b4e51c38434ec3b76645bf6641476fd995655b0cca7a15d6f4c082aee0a3e382a1b32ac8c58c516f50c18b58d434f5b11c423469832c4ec8f8c522cbf37c36c2de5b8468b76440636453547cbf18416f2ae9a8a39a65f847cd111f18a438a38c52fd591990a1a3e18a50db158d2f0b7a86314db25c99))
(br 102
(pk 7 11 0x25e2b6bf97b0ff25ec38b283188766c8f88fa8e69828cbf0384d156d9108f87f92f19dbb61c04092a51a3e69830e8f9fe17f47d2f58d4d0abaf61c25086fc97902c384084098a13b2fcb70ff1be2b6081695b175c3841444097eddb0e1462867fb32458cc862a3e3320813151f4bc142e0a76b185f840851c8125d1f34ce9)
(pk 7 12 0x81025d1f204c516f0409eae0a862c60af58d434f42845f856c4f06c56528e27ade6986282dc6108125d634bc990a185bb020e2979320e10c41dc8f9a61c90496c46ac66cadb2ac0866c71132ae89e04921c2592e087146708c25792a0ccb36ab8134710ff19b66455d812655d07fa3e5940de578ff66d6f05b856d1f1c4ff17f17f30e8fa7639817e328c507f89a389322c61424f4712c49722ce9)))))
(br 163
(br 105
(pk 6 9 0x1ea2bc29c0469e6c8aae54a3e1913cc47c1e6579525882bcb790e23e2aeb79b6cd817b7258f23e11f714b556d1d6543cc3a45bcdb66d5d)
(pk 7 10 0xb784e95e25e6d86284bcc78cecc92e0cc86ed9947d9b56c5fc5fcff5749317b19b574322574871b6ab8578664d12c418276870b568e83fc8f9961a2578748749fe1826da6acdab64184d4ae9b62ba1b6cb82dca10ae9026598a18ab69da89815ebd88f9a20bf55c2a4609da05ec9d2fd1f34444d5d235bf1594bcf3))
(br 174
(pk 7 9 0xbda26798498a4ade29218aab8ab91a7985fd490c11d2b783ccbf55cdb0e137655d3b66c3142541025187983848b3fc952dc66423e5bcd32540d8b9a3092a7096a7483a55916f057ab65fc2dca4adedd9e617f7045bc3157f264db30565)
(br 75
(br 151
(pk 7 11 0x3446cd8759461c6f5595ec3446659530ea18645b10f20ed6f5595bc2da7f8b79b618e18e368694e09b640bc2065902265b10638a60c5152588549328f8294c724cff2d447c2943c6b795ea185bc5da866d9a20c3b82bf862b620a131468a9a01023c99662b621ea18a1eabdb0a11f7056d535f73b563)
(br 142
(pk 7 10 0x4f42fead8ca8a1b62b196e30e1a62a4d1187174749b605aaae9e9590b7a86438c588fab631611f3455b70433a8f8e95ec5bcb295950d8f15b069aae5bdb102a4997241d2a4bae1d2adb2a2b60e956dd761da53cc2861ab50d911bd5656f093057af679ab619564437ce90991851a75fdc911f2cad282651f50db158cff)
(br 178
(pk 5 8 0x1990f25659d0588a1832b629a96a7482fe5bcb722c56d87099344f300c56c57f75c990d3344db)
(pk 7 10 0x2ae2b65bd9d2860a92fc5b4a1815c5bd8f34d1f344f30db068b264987488f9a2798748c88254b53a59518f18f11f21d436c56302f6a1b3268ab27f8ac8ac9322f6146b78ac89356cff0bf17f0d32fc0f2225d71a258ab61871e41ea8993a1a217428c6892a69ade6d847c2bdc15bc0d30c22351f15c5ec322ca9a6b7aae15e11f34447d6d2c55b3cd9b))))
(br 64
(br 240
(pk 7 10 0x68c0e928cbf334e11da1b159462c265632d419617e318314cb535633b52f0978708bf16e30ade0d14bcbb0315652ec0b71cd2f2641cc2c697a9a768f207f2eccd36c05aab68fa3a2b2978ac817ea69a2ad99a028da547d1d0f56fc28c33a21d1f2925fb3656429c698699bf2fd575bcf3)
(br 229
(pk 6 8 0x18758d7f02da63b26aba3e23e30eb28264a763c09934ca70a728d9b5bc15947d571a50b69a6abade79823ab1a3e37d3b)
(pk 7 10 0xc38185475632fce11da36258c6c4196d8ac65a8152176a1b6216d32c23e638bf2a54d58ced4bc1b15bc58ca94bc2b26996305958f18f336b7b76c394e1760e65881fcbb334d112f03d5634bd4d3b4db066b2a11f55d6d03359b034cd12c4a347d5b0b696211acd8698bf6acc385885894e1625b9ea10e362d384693d0c56f4d5b364bccb5bcf3)))
(br 53
(br 240
(pk 7 11 0x2c676824c15b61d65665633fc0e6334e10c117e23aa49da16f50c59450db116561c2ca6fb32b19fe30e50c29d571875bcf322c4d429a0b120c5d6ec16e60856cb71cc9961c1262646d0a1982a49da6d81b65099a08fab67996a16319d594db0ff4f423a8992f0a712f0db6ecc11cc9905b9e65ab0e4a84e84e9c21b655c1fe106f193aad9620e64c87f8c8897ac68f834cdb55c36c34cb1a3e66a9a09d36c36d1302bd6d50d2f304d1)
(pk 7 10 0xc3ac6bf818e69aae8f8b1855cd32c60b19a6ddb0e538539a2b781a62d51f55c3443d4b7063cb134c34cf529d6f3cc5bc28620c14e66a3e8eac67f81b161c6facabf86f8af55c1af6c4c3aca0c8b1e4187057f61d1d58d3b))
(pk 5 8 0x28623e29260ade2b216f564564af3cc2de0d32c464d9b47ca736d5709e87f824ced36cc147563)))))))
(br 151
(br 177
(pk 7 12 0xb68c2ba64986d8614973b425c314a19b62da619a70db1863624b9a779c6145c4e91b52daa1bf69d86d808114dfb2dc0b71e4e9294c3594bb0a19b6644578618d89da7a8c88628b7694b686d85b4af30cff074b22c7acab785f808518ca52bcd102c4a34ec31493038485644d10b52f631e5c56d264ff0630814ec639da0d0b166cc1dc1e43a5c125c81314334e116d03c92e0e2305a15c54330d1f)
(pk 7 11 0x688e099705d50c5241c7285a165d8506296a36c2de5b98607aade61a86b8aa60b70b764db50f50f564ca30579c2314f305b88f99a16e16e18a2dd711cda568cc30970b730c30c810b73d57b0a53262e262831e3596e30ce10c5305530e8b1e10218a54cb76c43142fc669e61c2a9bc21e60813845b8d89323c879982e58708e98708c168da50b73d4c35bd65))
(br 158
(pk 7 10 0x58c18b5bcd30bf874adeb1b4eb2858c186ad824c8108b6cd6359416aae9c2749fe2e259437cc115d2ca18615e5b982d786556316347414a0f240b4a10217e17e7f916b1aca2ba36260565384e9030cdf58d434ec0c136ca10509d20bebf96e15b52436d570b2b620c33a4db5bcd30274b717e749c21861813d56f50d53)
(br 200
(br 97
(pk 7 9 0x2a65b44d41be7a99ab28518bf1350e66986059516f54c9d153036d1f34cf511f2ca1b65949758c792641fe6cc56cb55942dea993537c54c2aeccae216f69c5b8a9b16b2ac6748ab96d1bf5ec34c3d41a6b2a3e6899a23e4d42c633a70afe34e8f8ee1576cd7b1e54d)
(br 218
(pk 7 9 0x36c694f30f51bea98a688f8d88b89d29da3a1973a55358c2bc29d570ff58c4d4254698a9a6a4b81a5474b7264813a4674475af1c138434c1bf2fcd33cd570d30e90cd534e158c10a5f8c79c217e31e6d8a69c2d986bcbf4d5531ad65)
(br 229
(pk 6 9 0xe119318f34c34c3a4db05881bc952dcd31acf35bc4ec3a58f034cdb16f2dd8f08fb1a9da3a1c22de362c79b6b2ac62ca2ca3a5971be0704773a40a7385c11acb75bd53)
(pk 7 11 0xb6b1e58c3cd4d0bdab658d1d16f54c36c56c4d4ff47c29c12a5a96e50aca1c126aa983fca9ac6a682b66fcb163d6d0bf0a717e6d9350214db58ca982a6a6866b3a429a2708428344cd34c63c1fe8fac6d986d8529a2d2a3a12623a5b817e708519a68f9e65aaca358798a9ac60f35356d0cb8c7b82a98674a696e19a2fd3b384174a685090a2641a65f828c5d8fe669a26d85345351f58cff59481))))
(br 137
(pk 6 12 0xb29970bf0aeb02bf9da5b808e9426292e2c62a6ad96e0594c516e386ceb2ea98febf8ae9a707f2ed6f0b70b725c1da2ca4c8b7214c52fcdb0b71532de3f84b84c98a18aab97e2ae19b5755b2bcf3)
(br 221
(br 109
(br 178
(pk 7 11 0xe92dc29cc50c098a0c31a653a3e2765faae23e64c2fc0852fc5b93279bc21c15fc4d469cd347d5d0d3a3e3fc3fc5fba661ab61bd674c5831ed8b96182ae8cd8b6b4e61b460c7946e58b8abac9ade2fe2ded38334e10a30cd30cc53fd63)
(pk 6 11 0x1a644ae256c5756f0b6a9a2ae1261cca907f0b71cc6b26408faae58dcb0b8aae58db52a420c07f174831accd29cb10931436d4b78a485fa76b1a3a0c0b7eb78cd8b198169d4d01dc8958d710a6ac611f534cd654c3))
(br 102
(pk 6 8 0x58c14eb1a3a2860a308122ce92dcc3012ab296e3f80c3255655bc204204d12ba13b2dcc356cbf3cc3cc2e274b6a3c216e314c35bc5249d82ddb311f08329d3b0a723e61acab1818d651e6063594fb90223e20cc356cff)
(pk 7 9 0x58c2fd6515d0a32fce1062ae25bc7855b0a4a3a36ab2ac67f82055b05bade0c55c5b55942bc24c22c6096eb2aba79815e5bab615e2ca5bade07929455c6946faca9a856d7f0ad9165f96e9d816e16e3eaca2ca6f98156c095594c51654d56f3fcc3)))
(pk 7 12 0x15315d5ec54c63c292a9afec683629db2a3623628eb1e1bea9b0ab1818a7f8df11f1b14edb547447c37c2ddb14ecc30b117f0d2afeda9e636650c6946fafe61aae17e37d531570a994260abab881bea986d8d296ebf98234a58c1869d8ee0ff58c1beb8aa6628e1028cc36542dc61b3aadb620df54d990db0df0df013230ab6d28c6ce9862ba30cd30b519d664e103fcbfa76d28a9b1e2ba15d3fd970705b16555b58cb752565)))))))))
(br 105
(br 180
(br 121
(br 183
(br 206
(pk 6 9 0x2a432ccd0f519b1962a43c98a5386282c58f47cc10a9062aba45818b63dcf3847a84395916536cc529c1624e85199a11a10e10e25cb13356534485)
(pk 7 11 0x16a3d433415d314a736c345590c551c3d42c4574b73345382c4cd3444740b717ca30b7254cd2d5c5214564b2829cc532c8f982066b225cc850b299a1b67aaa6a1863c1c15f4b52bcc50b519628e7aa7a18a1b663d1f30405720447ca74742349e8b2a3ad284f59104399aa9a8619a2ba4f4af036d3d33463cc5595c1215b1))
(pk 7 11 0x1816fc0952dd530e7aa629a0d1335916fd7315e5f83340c3334574c9b5abeab6dfa3e19a37e1a56551f3440d899a4ba3e18a5798619aa9810adf8629625a8ce85cccd6b45e4b147d930d6b9e0628b5214af0c5535bf5ed4709730e11a08d2ca4299a4780c3a3a4091ed896a12e61c30e668971873d48f54c6743340bf33497345ad06698a5895351d8f))
(br 109
(br 102
(pk 7 12 0xb147c2a454c5d05d4c56f14714747d751631622f22f2a98e9ac6e780ce77aa6c38b688e83492ad882e9650e1187174a90214b773c2dd872559d5bd8f03fade102112589de37e5bc6740b918a40bc24785884084b8b794e5898a77b1eb28598b78ea7a8538538b78a763d6514705bd65214a72c51f3440b16fd8718747c254708b7021d1d54d5b04a91256cc15bcc3)
(pk 7 11 0x8f83c9425390a0b9b1e5388f98654861851d1f14d0b790a5bb1e5393a0955bc47c4e9866086149d186344f514d16f29a2c65bc8529c5e428e50a9a618ae8810c30a154c732745bc5bd5308eb1e19d474a106b58f65ca690a33a23e23ab99024e82caceadeae85959d09d0a6aca4297554c674b68c996f5cd8f61ca7174c5))
(br 97
(pk 7 10 0x2a41bd7519a0952dcbf0f50cd1ea19a3d5912dc2747aab2b7830257b9e1cf70ca9b2e0334a365d1f0645a50dfb22c0b86578ba8334a13bc2a418a334a325d1f73d730604c50b9af2668df9ea778549bf2bd7b13d1ea1622bc3d46696e3059d5bd47)
(pk 7 10 0x5d4254b5159574a382fdb30bf32c1e45bc61cb797eb28c799609561c61d8f1735bca7030e4090a5f96f2d553334142428b50b794e0c592ad896ac882d40d12058f2b2ceade18f53412a5f90a095204b50b9b1e19125412a43b3ab794e5b99a1790852d42d49527a8e82143456d5bc2a61fc852dccd51ce1))))
(br 185
(br 121
(br 183
(br 102
(pk 7 9 0x51c18a58ab22381965bb5a182acaba12a12a5b84384392a04096e429465f96a0c11792c4a30328bc8be5190e17216d5d439211ad8b22429624b8548429460856c4c891a5f9a203a5c1564a397e1c95d4f5081054b4e4189747cc3)
(br 98
(pk 6 10 0x2ba0578da61afa1a25745745d36c30aa398f1e12babe87344d4b554d811471a55f451c102579a55f4bf1cd15d594db6c5ad1430c327415e31cb55b57504e91d694674475791e469cbd8ae8204cb69dc15f559)
(pk 7 10 0xe96b45b44c8e964410ea9857986ba854c2fa7495ec286895d15e56438468b22e6834434591734b51531656442b2d398f068ab218274946bd8c08c795364410aa9aeaa192a8e8ac8b6861a3e518594a736c54cc78bcafa2a6186b6aea5a8ba8db0b501c46f0cd8de8f92a6193a17d2a48d344f5)))
(br 143
(pk 7 11 0x18f18f59423ad3ab20a69462b98f06f0c30b134ac39060ae8cd274bf0ae9322fa1870edeb165159335cf344a31fda756c19a2bc2fa68b5a07f097334d10af2d4b1186ad82fa6899aaca8e0c892e2ba5386951d336378bc835825ccd75cc351d8b0a304099a588518344b1334b90f50b15d466ca38aebaeac87a8c536ca70574d117d2ea5496a04b1bc6fca33141a2468c88a904b25c2245f48128cc3334bf15d57)
(pk 7 11 0x2c44396a3d418ead863aae51ce900e95759b1bd5701d986186aca8ed78106d5828ccd1fc35a6295edf81a2a68d2866b22b28af6fc33473c135535ad17926ac8b7e42aa6c3819acdab608d314a98d2a3a32275ca91bc1e35f432a6199aa3b5e19a0cd0992d4e9724102092688a398666b22dfaae5f83154d2b614e11d35ad2ab6c385354715915951dc32bd8f)))
(br 109
(br 102
(br 97
(pk 5 8 0xb10871cf162d383d5a72dd750773043d451c142b790e608d381ddcf162a39467783b8b29472251f)
(br 83
(pk 7 11 0x4284a885098aa61122545918b2f22a6c090adc96e14214244863d65214b10852ea0acbcece833a24acad48c88eaacabaa3a3fade1815bc10a2c80f242b4e10ab298a3a82e8419422da314284451655e461c68a9a4296277863c2ead898f5bd6504a93a10a62a3a02dec7b825b4a320c2da0caab2ce86a599121790ce865704d1644852c51f)
(pk 6 10 0x1628f8fe28e047c57195650572cc1655f44910a588fe08531421432b1a439460891022ca5882c5912156f08503296d214b13bc97)))
(br 98
(br 178
(pk 5 6 0x92162664534992845f428cd10a115d1749930447cc788fb2605d46f1b4c35bc79)
(pk 7 10 0x19558ca72ba11f0b15f4d10275ad29ad58a6ba6618c396f29a14d1e5b954c730174a72a41d420429c85475a50a695361c274302d4a9a16f7345d29c474a687781bd8724c14ea6a3e3a9863c80deb798618663c93054ab6574575930a318613aac95d5bd1f5f42c40e634aba15d204302a696209d54ca68548b1181475950c723eae8ba53861c4723e264c3285a7))
(pk 7 10 0x60832ac88c0942428a929c47c7483b91f304c30c134469c1c2b79a75f4174362095215915bcb729c304c30490398a2609a24e84e8284274b75bc7f1651651532757929c12a2a54d09947c2744cade61827451054d912141d4a92e453451c4d099274c3344f5)))
(br 97
(br 163
(br 183
(pk 7 9 0x3bb9e2ea7a8314af0ce91a4746544a99adc83b82746b3d43b26bd9d2bdcf56437216d645bf19117d6c59b11d1eae28de12a274f18ba9522da2ea9a8c887aab2e090e2f6314704b528caf17d23a17d23a38b721916fd352fd57)
(br 171
(pk 7 10 0x5d4a911d1810a13343828e8e2dc8bea6a15218a2d4548cd6e43a5356fcbf04e8bf6045f4bd9912a45e414e33819d9728dcf010633240af2508ce5899a778ff8bf1bf0ca8e25fb021ea29a6297906297e4e92e1ea2fa18a18a3abaaba95218228c182398960d58d63049d1955e5993351f)
(pk 6 10 0xaf2fc0ce6685495e0af535b906289513c644a906755b32a5099ae79de15e0af2fc15e33adfb2a19a34e62b62778c081b47907ab66c892e19a34a45b4e15edfa3ead82744744f17539e5486e487334ef54dab)))
(pk 7 8 0xa7070b7e152d796e5080ce564cd159285bf55c37e5753515d03d4a35d4a924c29c334890a30573359155cef0e919a0e94743d4cd7145941d24396a33a7aa6a1821dc2846747931476c5d5e70870a11649533418a4e8e7975334f55656f))
(pk 7 12 0xad82fccd5e40cd14922c548334d8b7ed9b0e5f8748538b52845745e5912b243861d8104a96aba866b22a1adea9874816f2aecab365f8b733408b3360e649ab6c8a3a0cd028812adc90a3599a53831e28c5090ac896a098b3a66863d1d1310b11a2ce99a2f90eb7818f214d8ade1d2ab96a14715928e14229c856fd571592dab799a025942538bc84a8ceade5399a10a1793345e56f6c4b52dcbf54ce1))))
(br 121
(br 183
(br 122
(pk 6 9 0x5ec628df93d55c724d286291f6b45e462b7e18a27ad28cea6acd8705ab09a8c8b82f7b3619d12a3593d6fd570344812745d4cd564c30619720a3344cd04aa7a2da344345e11ac264c32d565)
(pk 7 13 0x1d21628f8608d10d4b1eaba862866941d27095e4e8c885f87495e618618baa925b430d915945ec344baa868e8a18579d29e96a18611ee0812a28c8f30cae9590694bf30c6c55d05746197ead8624eb4e2b2c78ac8b69626582a48716a0b56c48d0b108d13a3c821ca389e408a930caf31416ed28a91c10146d29865f8408c323c04098651b820c5704a191e18b4e08d23c3449763d1f0b70c509747c8b03f89747cd132ccd))
(br 171
(pk 7 11 0xc32d4e90f525c18a30d752a463c6582d4e90a9314af2fc29c6d8234a71b6c586545766c64c5e45d58730c25c5e58705494e25d8b474654694cab1632261c30ccd0e0ab63d4162408c33349715d9b75c5e415ed79d30af0cd25de330d470ae93a28ccd8af06189556c66cdb7240c32a4f50c3335916fd1f)
(pk 7 13 0x6558f1bf61c193024902669a217eae8fe3261722a4784b50cd0973a4c369413a628ddb2a5ec12a618cab7637ad6b4ad380cd30db147c08123ccd0af0c0a3a2351f57416a478af11f334c36ec1c16951f11f334ae8132c0b82c9b5adfb0e0d161c0922d4cd2043d42f68f86691e6892ec7ab611f6b403a4af47cc35758b08f88f8af6fd5b06885796aad962c98d688f8c08a92bdbf5ed47)))
(br 109
(br 102
(br 97
(pk 6 8 0xba853962175043304a11ead38cb8c0b4617574c56c6097568d9b23c11ead810ca30c1165604a115b3d56f16f0a12c5473bc1dc2ded39122ae2ea5080d218a51ab6c38519755bda723d1f)
(pk 7 9 0x2ba0bae0ade23e2deba83695d175651570508ba3156f03c8a947c750a4ade5ba3a1755bc1122eaae1932eab780d46d0ca1062e9de50828e5190628e44a3e58811eb79653d40c15bc516341fc1021fca3124b102e4b790251ca30448ea538ae82e4a32048f47cd1))
(br 98
(pk 7 10 0xc347c1a230d1f55c29cae8b6acab78b7855cef2de61861861aae5885747f2b62b6c995747d47147030cf556c30c29c7f51cef03f99351c19929aaeb0e13a11e68b26ada3e0990ba8de619ea0d103991e61ab6132aea3e1420d88da618f2b2aded38474d104b9622ae5341525893223aca94e2e81745e46d29c344c15958f)
(pk 6 8 0x14250d6f3041466885098254855d6f34e29c304c3054a3e0e6609a24e8b28990a3a3e11f534a9099274c301bc43ade51c9d344f5)))
(br 163
(br 97
(pk 7 11 0x8f8ab8aba6ab78cb83a5912bab7b5606c49747d5d0d295d2fc2ba44866b227784585a8a92bc0ae1462397e4ba3eabb1617e1525795d5ec56c5741ea57b7ebd8575bf0cd0ae27a6457b35e5f8cb83359762cef069425cbf15d9b15d62d1f55c26a575ab19d34a19d2bc705572c41d2aba6acdadee984d435ad8a3eae8548419bf47c2bd9756c5743d42a4af6fd7b07a99d704bd95d5bdc3)
(pk 5 7 0x30464c24d5b2c410e2bc2bc3a49355cb10b116e668bc86c4b51a2ad95d474e1))
(pk 0 0 0x0))))))
(br 98
(br 112
(br 66
(pk 7 10 0x519be8e8668861a208617354d872c6538ce0752dc34416eb994d254b110245866837d1d0c413b28cd106f8f318c812bc1ab6753b14d14d575590d14bc8b12423c1cca70631530cd4bd8b58c2c42a63994e05baba1e946458b18d104a9e60a73cc8106b1a2574ff6b4af1a41cf474284814bc12a30a37ee09bb5bdb10815e4a711d2d479)
(pk 6 8 0xae981124af051d4d25451c534950a114d255a51cc12a46846861853a3e4085d6756f1e40c728437c8104094247c4967412a538e0895147574a1534cd))
(br 109
(pk 7 11 0xc30df2142851f0c10c137c29a3c9863988994d14d30c0b792e589be1022de3cc790865390a1be60aca8e818cdf1862045343026f86f90a34816e619420df2854d0691a237c852047327461c2a56d07b0de2e62851311f15d0c71ac853cca715307b0a144c54c4ed630edc109d0b1a76548988ef2846f37c5d)
(pk 7 12 0xce90a11614e6085a854c3596f5941e41e56529c1e4b5474852dc5d41e4850a906698217d6b497a3e09dafed68d682b65cdad3fd656c43044ec9d4bc85234d13cc2ea4086741646922c1245f53b14747c8127447ca905346f13447c5f405725c398e2269024e9a209d2040ce469421020795bcff05bb0e9db460e68f8b28a39795ec1471ec592048faea2c651c54ca387faca25e51d7b2854d334c3)))
(br 102
(br 112
(pk 7 10 0x14247c29c7905bb0e18f30ea99be0cb23e134a90a9097863aa621942229162eb3a1520a12a46b0c7aa651c8b17361c12a508b2830d8b4bd1f58d4d0ff12a14213b2c67f94e3380f6408b725416e4a94e3c85b89d8b72c616e16e10e2dd9d4c55329c1ec408892841ec2dc95069204a322c85)
(br 91
(pk 6 10 0x5920430e0952045930c7903c8b245b3a1e66084e89895228e5742741d440aea356a6af22c99608e8f22c8950952d428c5989d8a30478f20591e48d02cde551c816951d22c85)
(pk 7 10 0xf24090a18213a0b9b666749d2048501a51659d2049d14753447c598ff3057b3442042f25fccb5341025087fb4612f28e50a9abd85bc7b022b3a2c8234a132c2ea28c750a6b4a29a46996b683d84c4cb3cc5345d44d47c812a416f276408b79fe508988978baa8e508860cb274254a104093a13a1a83fc672848d0a9196ba8a9947534593bcc3)))
(pk 6 9 0x28e1669d9c20a69860a129c8501422194e428c59731736754d2a4142e692f066c6b2045cc3ccb1b664a90a08112a8f8408950c0b369e95e0cd8d640862c79254856c4b53851d))))))))
(br 118
(br 154
(br 186
(br 212
(pk 7 11 0x4b89d30c14662b36043b2a68840814e366598aeca9a2cda3e27a68c275730314a773c0bf275950812ccdf6cce70cdba613ad782e6439a20d108659b368f8619430c32ccdf51c314275470a70a735ecd9bea989e85e93d30c50c9e9ce17a30c499ab54d5f)
(pk 7 11 0x1be0a990a5e8a995233654c2155974c2145eb165f813a5fb162da11f33acdb2ab9866d5974cd10f332c51c324639e662450ce70c533aa9828cf305fba6a9ab205f8cb47c18a8fb12798b99ce18aa9b2a1a20a331437c3440d4bf644a9054a7a19628cc52440c32a53d155950cb18a19b0df54da10c9644314cb67417ea98a9b2211ecda7ac0814e689e60cb66cc30cb54d5975475))
(br 172
(pk 7 10 0x33a5b42de5ccd16545cc2da5cd4d30dbf0c315f5cc0bf674bd604750b6b3a9d83cca9ae637426410a3c98a15328c4e992ceb3208d08d4dd7115308d57d730bf1535cc15310e79ade0bf54c73ae62eba60c31e6b783cd8d6e46e42f5a357c57c5fae665873830ca30dab1aecb3608d28db95ecc1)
(pk 7 12 0x5ccb883458706e9523c811ccb19d3441026fa764eada1e616d274c3061b0e2da25430de92759513b03d8628aecd9e627651cc328c054b7e42ada2e21ce30d6d030ca332454ca91e5870e79315cc65465573051b7ec086c42e6dfb02ceb0e3a8204790a99ce56c146e7854c81665bf153186c5854c6197a988beb693ac897e0a90e761da50c30c36a460aba19957d6f0186ce982b7b0229a13133ecd862d9957cc15b53d)))
(br 98
(br 186
(pk 7 11 0x2f623e174bdab215362cca8a9ab29b88f828dcd1740e712ebebcebd848815319c6f764bd32c11f32cbd1a20c306192e294816646899ab686bd9b0cb1ce898b6aa647c154f3575470e70bc9536ccbf039d8f10d7b0a99962f65f97a19b62cd0866ab2153335795754d)
(pk 7 9 0x30466840860a8e8981ce9d91a226e289db3abd8668cc846982a38305594eccb0ac8e24ec2fcbc97f4dc334126a9a2619a2a689996af82fc625534dc67d3b61c32c51d89054b4673829d532b249844c47d592cc8d3055d0618e70f20f31a26199ac38da854d5f0e75645ecbf2f4694d158d4d))
(br 84
(br 186
(pk 7 9 0x7385f86492ac08a982fce71432daa990ac88448910c7154b50c717e09331c5f9a21be17b62c5297e17e30c0d2bdb2a68baa3a82fc870c0a7a147744caaf6302245910912d4c32840df62d4d1891861861866f9461b939d3d6040bf524f30bf0bf5243cd4730c58c5ec6e53d6cce76557d)
(pk 6 9 0x1e6398c1030c9d2954d14716ab681e4a516a0a527413abc81e4a56753b2fc2a60d24e97e0f217d274bf2954d6442fc688b50a50c92d416a16abc8bea3ada1922a65f96314aa6a260c958c39c31cb1b2a4a8605632d53d))
(br 70
(pk 6 10 0x4a8668ce92abe819a598bb61c44c9e83349527a27a27a254488cd755b557cb5574066b32408428c1344a5098996079b329e857513624b32d56d)
(pk 7 12 0x2da61854ce744c17b30d590c316d09730d3d2d5b5044c5b53d2d4e71590be96d4f4b530da505e45e4b35b5470c71229e8ac851d5939d7b05e4e70ccb7261afe0a9adaeaa9a4f4cb5d45ec305a50cd2d430217a3057d2d53d054d496041ce15f61cb36a56d05ccc351c5cd530df39dd3073a8ebd8a9831c9511f2be4386889512414a6186f9cebe823cc3334b30c30e74f437c322d9abea994e2a8618519a228e0a992aea830ccd5b5912cc635d543)))))
(br 97
(br 122
(br 186
(br 169
(pk 6 8 0x196196438ca91217a0fa2f4a31791792f49d05197a24b521a614eaf8448a33bccd0a39de28e6f851cef26e2be0ef2be5ea9a40b222de2de37d472d4a1)
(pk 7 10 0xb102f89eafa61caf0810a6afa549bee98538549bed185f49d2fe169054ad2be9bea18ca82bcbd63437c37ca92c53d6cc5a4314b88bead2a1832298b460a56ac6ac32da366db317b61d4d16333a1971bc66c816cc10247829cd990250b462f6c3a7aaf8658a1862a9a2be32cbd21c2f53d09d07925c4f4a102f92e668658648bd4f46f73c152d88d884e9690625b174d7d2a5d50caafa2f2778bea86a48668cb9435f5712c547))
(br 158
(pk 7 10 0x16905bc2757d204a10890da6482bebeb0e32cbd14c17ab485e85ead24e8d2050cdd204b50519ba2d26597ad88bf81ad7b2bc2fec896d54c1420cb7559b2bc4c4508ef34d470cb1d52a4159285a318b61d8d071481334c68c5ad233a36658d8b5f5b157d4d)
(br 172
(pk 7 10 0x17a2f65cc9d0cb5b41bad4afa17d2942f64e8d617a43b6617d17d28c9d1a414234ac89a6ce86e943065b3a191675994ec1992355f19517b58d3b0bd51d7d17304e99634d6f17b17b2e2cca760bd6fc634cc86745ed8d332dfb5246abe9a9322f60c58e7ae61eb66a38cf807ad995ea3821cbd17b2d253abe6986355f58d4d)
(pk 7 12 0x6fd9d4d41bedfa9a0dd152b686fa6a9d82253509dafa4d4551471d55f42fae9a6a0c3a9228651d6d2d451ccb0d589044a6a4c85482a45799215ea3996a681524c8c48d1b3a9dada33a11ac682f9890248552659d5b5350e0afa14a2f423c362d5afa9ab1aa6b225881624699211230e9dafa1473bc17d30247af632c14e65b3e1621ab205dd6455f534cd))))
(br 154
(br 90
(br 116
(pk 5 7 0x27a13b234af0bea7626826226aba2ea9e9920bf09ba7657b525e81e6378fa3745bc5755f4c4c7)
(pk 7 10 0x5b410e2bcbd37430e15b5b5c91c4bf16d05194a654154c4ada4cb222ba30ec0825cadb5231632c7d5f45b4658c0866d995b40c96656d5f4b33053d013a3897a65865857d31574336644cb4f4750bd0c52045b428d5d12417a1024b8a61965184c4cb4f456cbf1c5a902ccc96a407d18aa39460c91870e4b34f58102cd3d0fad98ad81f4408f6d98628224af1f4f366d955f575))
(br 94
(br 101
(pk 6 8 0x57c28cef17e2622be14677a7a608cd85f0a90d1b664385753117d5f09d098a8e519de1b31b11d44f4274a76a4692fd75)
(pk 7 13 0x539de2762de366bab62344af0e9051c616942ea2754719c8117509934c8704c93d2bc7b2fc17557c29cef17ed18ba9810baaa64e841a9ac386209708128cd30af29a6e84382eac5a8e1ecbf0b68a3a9a359466888e1a613a2f813d39d3b1acb7851ce902646347175d590993a42753d1ac3223a54728dbf2bc14725c990ac95e38869a7a0ad8d36fd4728cbf09d12e31627a2346b29c29c0976c5ab02748129dbf6cc6f0d30d34f4bf57d7b))
(pk 7 12 0x5284489914aaf81965f94636237c2fa5c5b11b4b100f26f8eed294a0fa1a41a56f03889eafa5bc691bc106c895937c0d23597e4e9020a52bc1024e84e9a615d1a58b2fc2bcb78dfb9e316aeab2688cb9750575a95d5870a714651c534438e72fd7317519f15d4eda90a3946146bab02be833ab88da08d0b9b2a5f49d90257aba16d2745c55d564262548b68cd95f575a91955f5755ec33a5ccaf13a1521462ba24b520a316f5cd955f57532cc5)))
(br 158
(br 90
(pk 7 11 0xb6837d475d5b30b79021996a4a10ccb523525e982be81122fac6b5215e7996617a28ebd866afa7491a17a5f42842057d040942298f61660df1f4a1084a90afaea0a310c4ecb30afaba7486084095e3e99216d0bf14254b362ea1756c5b357d470284dd0c750cb69951542ccd885e9d22be17a74828cbd6c42f454b02382b6b4a17a57c50d815d41b35d4a96547d5f471)
(pk 7 10 0x19605fb22988cb2840bf284d30bf6c412269af60c095250866cef0a92ba68d5f4c4cb1d417e17a286589dea3815d5306997ea3828c4788934ca10654439422f88f0cb11e7796240834c77a8e28e538a3877a9236251cbd69419658862d4729c551d4cd))
(br 166
(pk 7 10 0x1472fc2f423d7b57c13a13a2a8fa04097a5ed5f05893a0815cd5b51c653bc2b2bd8508d12341a4478a38a3854d7957d7504794ec39de6694a1cf37e7983bd7317370467d5b51c0c3b66c5aeaa9817e23c6957c11eaf8af8bd724e91a53922ba34ab205b58739d9b05f8bfb36d98b6ab6a3868d3115d0693357f57d755ec142e08aeab215b5742bacd95f1de5e85e879ababeaea1023bccd32cc5)
(pk 5 8 0x2f4e904695e15eac8cb0748cd654ac856cbf0e917ec3a763123a547204c5)))))
(br 115
(br 122
(br 111
(pk 6 9 0x898b309ea265485d4a715209113a32e468e60be8fa086469523796658832cb111305b4850975d44d2c4b30aca6a1624d57d135276694baada4098a2861752cc10e4e95eac82a5491631912bd4d44cd1)
(br 104
(pk 7 9 0x2f42f4a706f143204af0bc9a60bfb66a4b521b3286c6afa4386584b86b2cc31417d5f0b323ca70bea8e534655350851026542f4955ecaf5642a40a95d5472cc28e598a705494725c2d4a717d5f0ada9a14d1857b09bae23d80e21f595525b316d0a697d34c17f5b5b373c6f14d215472bd13)
(pk 7 10 0xa6a26254af0a6a260de0de5496265867cada9a0f691a5f5a5564c90b103986cd7d2ccb12a413a5e858952af8d30a684d48156417aa6a26bd8a685f5751bccb314a713d16d1754f4b308d13d2ccaf1790b12a40a72c444ca917d5f32c162548ba82bc4944d6d314b5)))
(br 154
(br 90
(pk 7 12 0x19602bd6d3149367c31432a629e616d215912fc5745e86292a059a86d4ada28e0876ccb31e60b998a5b5a90d7ae6be89505fae62dad98c89735f4b312d950bd15d1d4286b6829c8737c35ea397ed4aa6ba85982ba4798217d3041adbf2bcc90a9b360c137cb332d3d)
(pk 6 9 0x598d307d17e65aba2a61a60dfaf63595eac85cc4e96614ea997e688b98beae214d5ec688b68b6af66f86f840af6aeab217a3442555d0bd9a20b995298a9a32a32d5d1d431e32c2fd736557d5d4c5))
(pk 7 10 0x30e5f95211317ecf9593441662fd750b4a2632e3457537c5d16d16d2f45883495b0578a71a47b15b0d163cf344cacaf62ba2ea2faae8de0b12a4df32c0d330468c5fcaf996baaba2fa262548be96d1474c457c3041822e9be5991a0bf2fad8832a2e9660d1abed9a62ba952658ba8bd0afaea54857cca8caafaba82a6378d6574c12ccc92d53d)))
(br 121
(br 154
(br 90
(pk 6 8 0x13d0bf27a17e6395e1cf6a42a428cd121c2da62b1eba8578b6b220af1f57506597e2bb1216d3442bc2bccaaba7483a4af0b795e65a7a468654305bf66c5cc5f16d17516d304a52fd53)
(pk 7 10 0xcb66c18ce92bc5f41bf234af5ec1972bcb7b36ac88f85bd53325751bc5ec564cb29c2a6ac8336be94614d2fd535d4051b365faeabd9a211f2da5f89e8c504a8a9264bf01a4992fd8729c2fc5644f48d5ec2fc9e996ae854cc115d2da13a28ca9ab2294bf344dd))
(pk 7 10 0x2fc51c51c8d5ec5a89b8578579d2c48bd881234c50bf0bf344344a519a37e15929d9b17532c44c32ca919d226195226dfaf6ae95e0c58d2538349a20b129c1a4d15ecbf3154d04a9a60c134c66aba0cb0cb5bc21c204c92bc8d2d53d))
(br 169
(pk 7 12 0x4f42da9a97e3581e46b0df14605286892a9aaea5fa8e3d834c32c5331437c5b425c54aea5aa7a1462cc6442b25d46f344d33d46442b25d45d591714750d117503053d2d53132c5f0ae8c0a765984f45b5755bccb57c2f46897e13132c5b4c0975314df4d4870cb05495f2d53d0658a62da3445d55d21c61c5d44f31c32c0d6688cb2f4ef4d493)
(br 157
(pk 7 10 0x9368c2b23c86f8598b6b2a5aa7a2ba30e2be27ac3b32b68ce8598265992ed5904796628e579d2b8a6a19d5c40af6a4b50cba7abdaba024d934d4af057d3d24cb323d9b2343a42141f4796745b43a4b6a6a1823a53d2d4b1)
(pk 7 11 0x3465f45f4b6a7a0c3b561842bab88575595b48d4d40cb68cb54f59b03d5712bc3044d59913d64c32c44cb995e3d88f8b896d4d5b321c14d5cc1a2a6ad20cb5356d6cc2daae98213a0c5344d314d2ba0ae9d25796ac59261350af5d44d42fcc5b6668ae63db362ea0c55d4af1350c550cdf2c547)))))))))))))))
(vacT 117)))))))
(vacT 131))))
end OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2

open OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro c hl hr h0 hc hne hav
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst F
  exact useF (by decide) cube hq hl (hl.trans hr.symm) h0 hne (not_goal hav)

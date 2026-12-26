import OMAReductions.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @wholien
-- The progression checker below is adapted from @GusEllerm's #357411.
-- The search tree is new. Each node splits on a cell of a 17-term progression
-- with few possible red cells. At the leaves we propagate both colours in parallel.

namespace OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2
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
theorem cube : ClosedP 4 [(129, false), (130, false), (131, true), (135, false), (126, false), (144, false), (123, false), (153, true), (179, false), (201, false), (195, false)] (rootF 4) :=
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
(brp 179
(vacF 179)
(brp 201
(vacF 201)
(brp 195
(vacF 195)
(up (br 154
(br 120
(br 200
(br 105
(br 122
(pk 7 12 0x5bd53153023cbd67c17ac7aeeab833ecd82fb1e5e82057754d6f42c54c142a9ade2ae2ae56d6f5dcc302de50b3a2f826435a9c828cca83c9bedfb3a50ade618c789cade166738c596b08d132b784691e619a233a146778b5835ea9b3ab78d61464783bca68b99776745f39cbd0b69320c36fd4d32559)
(br 94
(pk 7 10 0x2ae19f534534991acef09b0d11362f862c9b3bc479461465f41222fa409462643505490e2fa4c8ab8a6a8e518be9531658b11e5f8b985186753919d534bf5dc6cc14229a358ae7785c4a319d54cbf55c56c9c88b88b94637a735536756f56430c39c2ae778ceadea9ab22ee1531ac992fceb)
(pk 6 9 0x6f94d0cb3cc2e232cbf3ac146cf814d51c8b2658109c8858deb2aceab22b26f94216213a9c833a50ab27484e8de0810ee588c085bc8128419d6fd6f1dd5937c0ea5184e9592641323689d1a4bf55cc3)))
(br 78
(br 172
(pk 7 12 0x9906dd736fd9d0b9b7ea6aee10b186ceade1a229a618bb8bbadee98bbb3e061aeeabbaec68e88374bbb4a0f563dad7842866759f18f10b5cd5705f98612a1866e9febbbae6553914d27260417e618dd05f3459d05e8c31bf0186df8be6897a9cb3ab7867c017d4d5edd7184bd3446e82f56f3ad8f6f432c648a18618bf6742fc659161fe33a1ea2848b30d3937599)
(pk 7 12 0x1570675e119d665572c40cb675571fe0adae61965593217767466d574e4c308f0c33746596216f54c1bacc8cc986ab8cc8cc9863026655362cbf17c31ece8196ccb1e0618beceadea9916b685f8ce8efafaab98108b0cf9a25eb7a1ba17a2ee0bd6757b4e4375815b4ff0dd0362bb8eaab862d6d6f4bf3ad4d))
(br 69
(br 204
(pk 5 6 0x6758f065b1ea9830cb10f51733a42c430ca16f463c63c63d734e5a537559)
(pk 7 11 0x28ced1a2bd87aad60a6b1eb68b68e986196675adea987387386e9ea2725354528422e66cc30dd0488855b4bd2fc32c3d4dd2c59d0a69fe1baa29d2ad8738b78b7b3a468059b7ea6af632d8f18f0c328c06890ece986a9ade5e8c08c087347497a1fe21661942ceade0cb26c3cceb05e97e7fb1e6eab20cfb36bd973065b1e589530c3030c739427a81cea69d27faf61171fe638cb00eea69ba14d1466eb3a3a57f30d4556dab))
(br 60
(pk 7 10 0x6a58d196468be9920bf5b4649da1575c414330d57061b7e37eab81776fcc355d7d6756d14302fc5dcc3265a56742e69cb520f49864c87f8e683693261a7250ab26e8a68b682dac799216632ce70ab99d5b4df534b1055cc7186549da21615b3fc29a7f94a63855c771452842864b9730f50e91dca50ad9ea514a128c3fc2b61b49714d204df2c4c3375ab)
(pk 6 9 0x6591a061a72be817e75aaeb696a1fe0c5aaeb696a76842c2fceb05f59d5b4f555c1a530d730df17e1d2d4804a6193215730ce9031cff5dd39285d7564dd)))))
(br 190
(br 193
(pk 5 7 0x1ea1fe6055d16b2da0528c56f433a705812756d6ad4d)
(pk 7 11 0x2922926e9fe18218262a8a0c52da618ff28c332ab8315bd53439c2da68a9a7f8a38c5aae11e08b14d2ae4e9ce62b2a75839cc51ba2ba60806928cc530cd35143047a834d8906656d35ede8ceafe6098619d34c62417b6adc96056d5340df6246096a0739be33a77da96ac37c1be629cecca721923d2618e9b327a8608314df17e11ebb98618a3324789c8d365430c23cc56ace73ad572c59f))
(br 185
(br 172
(br 204
(br 80
(pk 7 10 0x354c737428c18a738738599aa6991ace82ae4391a2ae1e4dd0bb8ed15d305576bc0a35dd57076aaed786a8ed13acf97e1390c56759f0c10d7ba235eb5874a16ceaae778c183753933a8bade6186e82759d0bd90231cdd50cff)
(pk 7 12 0x63cbf06a97ec594306a89c8cbb3a314dd67c32c3541ce9c98ab689c9bac781ea6e98663c354ef1fe0ff374a30d503d2ce9de62b3e13e3fd5d75c7906eb1e04e9ba618ff31e3e86a89c9bac586aa862fb5222e39c1ba2de6a9761a639cc567c2fceb0a199d09c98a09c91a4f9baf1b3e13945d6f30c8b))
(pk 7 12 0x19f0c5674e717730a36e7b59d0e7654c30374ed6541de3d8dfba2ce8ff5742aed498506e9462aef6b3ad287f865d9f0cbb3e77b3a1860ce986cf93e35a1fece861861aaed0aba1d167cb7a8a46822e779860c3374ff28c0c367d9d1ad08b6747faba18f69cc2861867d8f79d9d515cf02de61957575a106eb5a14328db5605e130433a192caade14e33ec79de3ac5bc146bb8cd9de1bf674315955bd3930cd3))
(pk 7 13 0x6241866984e9baa68cc8a48a298218a6e9febf862c28e4598ab68574933fca30c31a60c7b3a9c83fc619ba352b6a8aad8778bb9d631a5b4f555c52430c30cd36054d04e54d15762c0c093aa6916628bba8a6182fe62aba524a69fe0abb36c5862b2a7597ecf83744586981471f489284d53bcc30a685e97e619d615d30c352ae98a2bacc8a295d304ff3a43d4ae8b68b686055d3fdab53583))
(br 172
(br 171
(pk 6 9 0xcc82fcf31ce758b686a8c58e98c596d54cd51e59916d16631aa986f8bb98b18b5b5d516d19d605bf30cc127c06191a2f4d375463c2de61b16bb850cc10366e8b1a5e9a60f672ca1827ce763dbf076b325dda95b539)
(br 183
(pk 6 9 0x1e63fc09b374ff6f40c33d5990611d534c18330cbd6f59d4e409d30cf565431a7bc9b1d618d354b68d799d2da7bc9b0f33ac5d0eb4e553)
(pk 7 10 0xccab6b687f9c75ec664a997118d0c6b7a8581824d99f37c9f5ac42c0609b52ccdf3fd435edbf050d995b46646f59f5ac079b3e3fd437b57b6a419f42cd31cf272182639fe067539374ff1d916d5349cb3e618738619a61566385250b19d30ca30664c131c5759d030ca33743d4c74e4ff0a30eb67c524284c131c9f75d77)))
(br 116
(pk 6 9 0x655572922aeb88ae855d7119d2bad4986bb81e55c4dd52451c458a39ceae9fe16b614b88b8834d77574e701be61ad606c46f30cc1037cc35fdbd5c4dd52545)
(br 193
(pk 4 5 0xce86a5bd5b5530a116d3045b5ab16d6055d)
(br 207
(pk 7 10 0x186182312b69be1820c33754534c60462434c4f850dc55ed815b54d06096a199305390b6b321864e9ea0c6aeed798b09c98a62d6d3ad570eb1861be3549b069aee5c4624a2b82508b88c4a9a1710d362455da91240eb39d8f22d6d3155b0a391614d15b39c8b31418928d472ae1cedfb162da16d51c5b55762c2546988b15b2ae62b2a7586098b18b39c284a4ab67f83754916d2b6738508c796d56c37473aba608a48314c328cd3514bf)
(pk 6 10 0x16d0575cf39c69aee5bc15d284c105089951ca68b6a92618524dd3fd7f05fd4716d5345354930c7f9460b7baa358b7849afe4585757f2de1ce2de69986a2851cd4b1e19d6056f3ad53))))))))
(br 185
(br 105
(br 183
(pk 7 11 0x16a6098675aea0dd44c19166d6d0444b109530ceb6b4b503025ab5a3365e9d619b3ad6d5d56151c374ae8675390898fe60ab21396742c42c4af0ba98237e142dba7261ab27785b547061b22ab8374274c35653906759b19d56557574e145c44c15d30433a46811ad0b9a15e15e50991674ad4e5590e09916746e86755919b704272acb2aaea8a7483544684e84289d5b437ec58645bf674c34e5593d50b)
(br 119
(pk 7 11 0xc109319125d9f1392bc5749c986ac8619ea0325d75655d5ac35aba8664674d3b3ea2ab60f1b3e32c2e5a517519d34ecf976a286284095a3f643a72acb1e27267c2ae9c81a724d9f39d5d157073b5e0b16658f4e4af0664325d7575af04e8c95759f30d5945c5141867587a869d753154560547)
(br 95
(br 112
(pk 7 13 0x33e58435eb0a8e166142cfaae15a51c5dc30c6ea9a14d2b59f2a54501f321d9f62c564565af050ba26959f45d5715901fde31262bb3e0ae6dc62dcf2dc0e96bc17a1ad284ad2aecdb9e0a167455d990a114d28c14d0aca124dcf67c57043b5e2f20ce122aca9ae7b1661aeeae8564b10e96fc6658f02b43f8aeac8c782543705090a3fb9e017ad2b9e2bab24996e15a34a66c2b2c5b6ea6862d4d6fcc35dd39)
(pk 6 10 0x675770c355d5d0ad0af45c5b84684595a61a720a695a5c8d502b5395dcc351405aaae4e46b0af35e67c6704193214e2bc671d473cb7062d916045d45d5576bd4730ceb))
(br 87
(br 199
(br 156
(pk 7 11 0x39c675912ea0bd8c614d3a45ed130ece71cf0ca8d6bd8bc862adacc956ad862895014d3a46344d7b6fc39c5f0bb9c242c25c6648739c1f0374b11c28b8568f542d8b0dd10b06546b39ddb5ec17a73aea18a0629027a93a375992ad59)
(pk 7 11 0xeb5b4ac856474a1614d564354ab39c2b42b4910f91dc5ec39cad2e433ead8ac99619d39c5d5c7316bd92e18a0534692544c9566e8a69752e4a97245342a5131131ce29a748518645132841aaa69d255ab60e167411ace878495534d50d53755969545))
(br 207
(pk 7 11 0x5a813a4a8e93855d0c88c096aba87487596a14212a749c2ae9ce2b23d50b10b061a9a5acbb0509c215a384e95743bad2861ab63226954d0e95743b01a9274a11d270aba15d75c574574a6baed687a8a11f2e08214a30ee2d5dd0aeb3a04eb4a428c883c82fb3ae9976e0ab6a2956bb83855705e9ceb0855cb51d2ba85e8e90ce97d39c28474ab2bd8748b505694219d0f4e93855757517)
(pk 7 11 0x10b64438219d5b4604b6b829cb223023529cab2cd82d46a4910e16555d085aba1a95758d185725390a689ca16ae82cca6abac6b16bb862d610b944c644644a95154713913902d57975d4557429a1e861b020e7614c0845cdd19d285994e4384d4839c4e5c7704665dd1996a4a1575590c5b025d40b55f5755854702ba8b9c29c830ce11c10e7352ce942316382c08ce99577462c42cae8dd665a94e5590e71473ad7555daf)))
(pk 0 0 0x0)))))
(br 115
(br 199
(pk 6 11 0x272629450644a97249c9daba8a28f182dde367444c374375132dd396655b038468b9e17602dc792ecc504906096e5d9baceb3202e479724c55d5450c514e0304dd665e33864f8af4e559)
(pk 7 10 0x2745d4708152d7aea389660a95d4574bab5e03155d75c5d5cf2bc27c3b45f4c122c3b47b0e791639e3d9865fb3ec582bad4ab215969c304345a929d9f06946fd5d5658b2bc50cad8ae83742096ea2ab27f86954d09c8ea578ab83ab366082aed78abb3ebe862c9cb9e5bb325faee06e92a226d5ac218b44cc10c09136ad450356d48cdb9eb09fe18b6045f4254b56943164f8bf55daf5d547))
(br 100
(pk 7 10 0xb12ea1812c5495bc5341d257ababb82d5751912eaa182bd611590dd2bcc105799f2743a5575757730c15eb081af60dab584c117d02cc773b5d10619da35e6557d66c1720976b417d6a59b55c9527cb507717d55cc15d547)
(br 127
(pk 6 8 0x28628e382ac9821ab2755d15d0f22baeb863cb78c7aface815ed29d2a6b220c796ece8628dc96e578a686756f73c16e382bbb3acc93a027c664772dd771ccc156545)
(pk 7 11 0x2864e44e5592bab782b29cb321113043061d2638f657b7e15973c674182aca72ccb1ebb815ed5ac20bf584c105fb02a2a8e0b750c9c867539564ae833edfb025745746bd995642ba6bd8b0564b71ac13229ad5aba748ac95d6bcc72bc2aed28af062b020b76655d274bf5dc1af6ad6116f30462d4551cc3)))))
(br 190
(br 105
(br 186
(pk 7 11 0x18106fb5e32a16230c68b3a56a92b585240df66cc318aceadead82acb506b11e302302ae9722babbb3e63c39c2b6292b5ade619be8983685dc55d8b2b6aebca28e302ab839d5715d2de1ceabb5e47867d770c155d431941527381dd81172608a485c91e6492a39a13950c650a92e451cce85a96618f39c172c597730d43604bd0f309d16f4e42eeb082e46f55cb530c2c2bb85aaae2ee16a23d5767c1526058b63ce7314eb)
(br 137
(pk 7 12 0xbd39c5faee3160e1186c5b022c233e58467db162ce751c384b082bc396578739ab67d8b58418b39d890c595e0c097a17919ce762d9f5855d51cb5045d6b60417eb082f2c59ceaea8e6085e55d4e411ec7867dab2d60d89cec5abaa38618f52ba14930d5b5bd45)
(br 95
(pk 7 11 0x51c51c88aba079b1e0f363c5dc3cd8f5bd9d5155b070aee172c58336a38c5986b0aae19b3163163cceb55d390374af5ec32c5bd7706c56f3cd8f56d456443846bd6b3162d6a48b887985e85c9322e288986758509c2ab87998217918b04cb16aba8e618b786358b55cf30b09111a42c2ab96a70aba05dcaf5b4172c0ad6a684e8374c3235495159f)
(pk 7 13 0x2f4ef2f62227586e8eb08709b37ce12d5810deade3520bdb3aa3b0202bd6d51d815ad4d51419f051c9b384df50d6114d0bbbbe50cc5aae29a0bd39d573ad390c3181384316578bba866e834eb7aee19d5bc1c2569cec7ab6a2815737ce158453409b2759d55d390385ab18b375471bf33ebb85e4f51db63c33a013a37ba6558c3674e15bd7756d4528d91))))
(br 110
(br 117
(pk 7 14 0xaf1b5ab06bcc5ac2c0abaa396f06fa8e55c30488867d4318332aa386f99f55d612d4534012ed9adac7a86037d995b45ddab67411a5798acf9ceaba721816ac63cb7ab6a29622de4e42aec09453046cc1cec7ab6cc8a384e8738f33055762c12a4e8b096a2ae304a28b78b68f306f8da61aae9c91a6297e2ee15e27c5357739c0af62d6102bdab5855d51d13)
(pk 7 10 0x58429a7fa722b6a28535392bac187f87f9821fe9c8186cc84e8ceb3250ab615633a33ab5a9acfa8a5889c8344af073ab6cc8618e7315452fc1a96ac9ca9a2fe5740c16fc362c7860b3acd9fe2fe5bc5fd99037ebfb32ce9ea6186748339d5b51513))
(br 111
(pk 7 12 0x2fcaea8e070b3a19d5148144c674cc8234d110215e15ecc95a5f82bc6b44d8f56c5845b539060b6616a029ddb5b5393146b19d2ec314272ceada0c5584272fbadacd986cf8384b507096acd81397dd6d30c11a629d6cf97e32a0fa2e450c6a4c5654b55d557)
(br 171
(pk 7 10 0x8882bcbd4e4182112ccb020578fa5e8584af3153967c2725a84e8c596a18b0cd99d5b539234c567cbf0970a92e42b6de85c98217232ca931417e888c585cb026084f8c08c344417ee584f8bf77cb9254172578574254b93448f0c10c12e58b1db3159f012aed972c58ca8255956bd490b9095195724556458f2d575)
(pk 7 11 0x1136ac44c44dab1ab1720c52e59f5d56106acd10608ba96a6295e89818a60b7a172c097eae808d6659d2044bab6356314a2829acf867dab2f41136ad472865ab0235e1a551d9f5d56105d4c50ba98654a8aad8cf8d58cfa9a4a8444b50b95d45e59f2fc67c67c62cc5062b3ea693a0c118b2fd472d51357577)))))
(br 105
(br 90
(pk 6 8 0x3025d467c695770bd0bd0b95b58b6054703ad7563d5303a4c34e4cf86b5131795b437c5b5c534ea2b1ead84e42f5753ac63c10a53863ca750cb15b557)
(pk 7 12 0x15b44c28e2e48f2f433a18f5d5537242c4899be15b37c63c18163ca10a6b1ebd9beac9c22b60af56c2bd772ec057af25d59d0a6b7e48b1e6f9d20b956c784c097b0c099d63d77564f55142bc30cb117744c0534af5e55b51410ad6ab255c2b6ac856513051599564af63d773a40ce868af257b1ead85dc5f1660815dca11572f65dcd1564f5077ada10e2c446aee0b92c4674205771435ec56ab20234632bd5b44d8f2f539))
(br 111
(pk 7 11 0xad30c15e3b41ba57a8aacb1e37ea381995156d1b30ed3ad7563d531450d11996746ac3d5995e42ecd587a8ceada565995ec5e42ed7b19d1bf0285e12759d5edbd0ceada1ea1ea50af2cca8ac7ab61ba2a61665fada1da1433742bc33a56d9b30cbf1bd05fb3203448d3acdd6f58f5656d4e467c2fc2cc750245e53b450d6d2d4eb5d557)
(br 156
(pk 6 8 0x68aea16a332ce86acd15e55b0cf86e8de9a2c782bcbd143374b103c8a967431eceab65fadaab87685a8a937415b2ae3a97a14d2c42b2c7a866e95e0bd0bd2d4d15d577)
(pk 7 10 0x62d571bf03c9bae2837ecdb7aab86e876b7abbac205f82fc25d5363cb7324ed1cf0d7a862da33e64b16a395b0ed2ee11e0c923c9763d530b68302b695e3a99217a18f7256d345572d5750d599d5b43457519d0d10bb7857956c37ec081a2c7aeaa9a8e2b2344199674c356c1da5f8604ed5d4750ed02bcbb63c274bf374b75dd45)))))))
(br 162
(br 120
(br 159
(br 102
(br 133
(pk 6 9 0x564b78ca858ad2b58316b586b4b158cd363c5ec5ec31c812c418eac80c72555925c77ad26a9ea2d62d64d86aac631e5bc53563644cb)
(pk 7 11 0x19b0c727c5cc314bf196a38bd8cf96d26c0cfb1e479a613634ccb2ac5c422c25cb35b4116439de06592e258b48f514d5cc8734d473545cc142e3885058b5e1c75ed9b1ad430535ad5ccc50a696b5cc2ac156cd8f62c5430f5314b3058d432924184f8cd8674b16b4a719b2cd733ac63c14d18eb998a1627794207b5ec5a4b59627a9767f8ac8b5a8631e1622356b17b17b6555934c21ca386989b35418abf81024398ac7b5a29a6b59132cf3))
(br 172
(br 180
(pk 7 11 0x19d0759967981764f9427f8ad8ce98528457462d4d3ace71bf0cb2c43acf3018a468b1614a13fcdd16b06159d63cb59966a8056b3ac298a3746883159d1ba589fe0ce92a61431cef42ca39aa056b1ece83457b0b362d4d39cf5)
(pk 7 10 0x1af0f518ea69790e71daa1af60f50f534d6b1790d51a67a8a68689fe73af6468a1867d6b5e43aabcaf6eb83141366f8bd9ba858ed2840639423550b5ac6f57b52456cbd9ceca8b785ec7391a11a58a9a1fe2165ec15430ab197b234d339cad0cb04f98e7f837ebdb0a5c50b37591))
(br 116
(pk 6 10 0x59863d631dce70e70b52d6a48eaaf20e758d711795342fea4947574d50559fe0c73fc37c69a165087f8ae842c3082fcf30bf42c6926c31cff5ad9b524dd)
(pk 7 11 0x6a8c78bc8d4ada5fd6b10b3d4cb032d6d56c5e4b6ac67383ccd366c27c196c79ce18f6746e9feb9814708b63cb339ccb04d9a632cdd6440ad39c8114d51c7686a8ae9a93cd7f18f1e62e628e29ac79d67382fe39a8e2e62dac790e13163c9b355690ae9ce0a48bab68b5aba6a86a8614e758c302b5aba4387994a0629ba798292b5afe6a936cf82950b644bf))))
(br 177
(br 190
(br 115
(pk 7 11 0x15228404098662b725f8654c50614c56dcff06298634c29a2c4c53fc29a186ca98a5fb3ebb8345431b144c6c4bf021d9f2fc30aa681bef1b0a9c8d38c2a9a7fab229a0698f222da70c594ed8b722723624a9628998a0b11590c52c40de6990656b4e1961a618ad2a26d88345130c52c54d3d58f)
(pk 7 10 0x7b14318a18a16266b5a382375773fc1626f837c69b22d38334d34e50b0cf9a631e1623826eb4e0c34e44997e85831d4305faee3825dd8f31408342daf0e098ea19ba2860c150ceb0c3177216639ba509feb9818a409ba3624e43624e4815bd130d3b826682722a4b9a16b78b785090b2fd7730ccb01548d2ec1b10ad31c5d9be7f9621ba2fea687fae619f5dcd310b2fe1babb87f8df67cb10344ff5dcb7ab205d9fe6885dc8f2b4cd30cf5))
(br 185
(pk 7 11 0x62cd363d0b05098a32a30c69aee14d169565770cd0910dd19a40b62c7a165f834543195039a9abb874afe62863cd394d39c56428c5fc9730c42c3a4644c2ab2bb98e6e9422b2322216cab4e5fc2ccb682ec8d0bb16d5fca1bda31ad89a218a17f314bf3758f6a40eebb82c47b16629a182bd9760a71c12847b077304c32341ecbb8a114a03d90a759621ea6198a176142304734e930d0b334ff)
(br 200
(pk 7 11 0x26c85869d0b2ecdd1172160b350c2fd0b3fccd029a334812850b06e8bb9662162a54d6e4c332c19689868a86030d7b2a6a697e549ce0bb34418e6f85d8a93fc32d0b2c45bcbf83fccd17956d77037c812846688b8d319ad081a24699a7fa9a19a53442c14d23d7734de3564c30ac8589526f977069b0a29ab68899426a58f39cf5)
(pk 7 11 0x614615eb15939c30cff0334c71cecbaee06191a3425ad133d57f06ea261a67386b54d2fe6a8d68e714d354a10759fe1b125c659aa66b1e0e965c3d57f16d0e762c3167aafe2fe35ab4869ae207397ecf865839d311310e762d9f695135b58f0e70f55fdeb22c5fc42d8f19f062adac79ce05ad7f039d3916b355c163d135b4f56a541))))
(br 105
(br 106
(br 180
(pk 7 11 0x2ee98830d475cc5358f0871cf63c3664586d04c5736c5476b4cd03d56b5bc45c12a2e9ce17eb9b1e17e17331e335b15bd4744c63c7a94318f6f42d6b99966143cc2fd7707a40e71ac8d7549573d8f056b0ade85dd5d201614cb67559)
(pk 7 10 0x2ee1175acdf0c6a92b78ac8b8b7a15b44ce717916f564f51745e473844d6b1852f2ac9ea1955645bc28469430d9d235e15ad495ec5c41663356d3d45b42fc930bbaba2f6b6ad6a49121de1165f8e90b6ab618f3d56b44d41042d9d10b655590638619ba15919f5ad0b1740b5aba858ba2166586aca97e14d14e2c4870ad39c51cc33bd73))
(br 102
(br 97
(pk 7 10 0x17d29a2de569de06d11e31a779823227486295d534691392b2051aee4097e1b91622de4396b1ad535473bd730ef0ac8beaf2bbb3e19d23454c3a5a52f6ac85dca31792b41165e44b3057d5bd4915915a272102569de2d211a0da2b25196f205770509775354723cf5)
(pk 7 11 0x19608b1734e4a11964387a8cfafa1cd5cc204f508b675591fc0cb0dd6a42858f1142848b00e0b222290265b9a3fade169564a682deac85bdad5a4ef63c2d6b7a928b96208d1535656f1591ad2258f05689763c18246adebe82c4870b490216235e2384385891662b9a3f8bf32cf3))
(br 122
(pk 7 12 0x3155902b59d5658f08722610215ac8856a72acade1731475a4adb1e08d2cc16917373c67d776748d0c0969734c2829c8d3454d3146145f46346f0bc9915ecb98c28a15a5cf63c16973d8f5dcad564e715301d55b2fab7aee14215a3c82d2628da1426e87356f1531e45bca32b447022c3caf6a69776cd5902d2b594779c272ac8b4a8e16911d6b7356f44cc3)
(br 110
(pk 6 8 0x3f8df050a9a1426f93629a0fe658196ceade55a160cb5bc1965897e0beab22b265ade14d2c45dc932fc9b3cc26467c8b17733eb98b98be85bd591dcdf2845dc6f846846ab2146182675595f56f524c3)
(pk 7 10 0x8f5bc17306f675595bc871731be06590e468ad5bc14d26ca145cb117d2ba056adeac9967985acef0bf5cc0b15ad4d15d5f41362c4ad06d1bb1d42eeae8d2a6af614d51c51c5dd392fd73284c30ad9be2ba14d51cc33a45dc5dc45cdf06fd7b51cef30d590df0ad90a37d8f44ce7)))))
(br 96
(br 185
(br 172
(pk 7 11 0xff5ec67c67c39a6758150c859febb85ecff022d9d5a50b5bc2eeda8d4aba15d6a41ce2f230ccd3bc62d7b69c2ee3759f50d7d0a1946c0bc22de30a09f5e4d15ec1467f8e706899a619de0dd6153905dd5d42c42cb7bcece8cf8bd8758a33bd8f50dcf)
(pk 7 11 0x56c186b5842d773fd5d06aad21ce7581da34863d9d39cc53fc1ce1a55d3a431ebf87f82ec2f65d9567fb1ead842d7d08597ebbaba66b5a0c342c2f2e697f7cc030de73756b5fc0e73fd7903fcbf2550b5dd5d1810a92f2bb87f80b65d9fe6698516b0d68d69a2d4b3ab6b1eadb3e15b142768738658c79ce4f8bc833ab48b4962559ce7f98a06e98e2ecff0bc9fe61af617f3fc6a430ccb5aca38739490e731456dcf63d6d15d42d13))
(br 180
(pk 7 9 0x35461827cf3186658b689b06a9421d6614372bbb3a7398a0ba1aa1aa2adcf63c31e5dd7d1971de18a79a8e6599ad6842cc0ad61ce5ac17e7f8509cec7ab61960ff5fc196bfb2e6286accb5b54744c61419d5dcc539c33a738ce8c2b2e714dd04f8cb7345bccbb3a66b0235a614ce8c299d32c35a674c539dcf15d1855c439cd5042c6b61410b2358532cdd6f559)
(br 190
(br 213
(pk 5 7 0x19a618e762c1de61afe17f2fc36285b3ebb83cc7f062afe0f31fc1964bb1e66b5a2fe0e76dd8f44d5b)
(br 222
(pk 6 11 0x5fc89850ced1853740c53cda732d5963c2b6898c2830d7b50d590068b1e6148d3fd7b5645642fcf31595dd5d314e7030cc291a402d7ab20c344d6b19f5b467c1bec7af6a1850cb106191a31e0ff63d7b50d5937549)
(pk 7 11 0x619ba336798858b6afe17909f3748d3359f0c706196d3b49b44c17edf84f8c366c5fc1e627c5b0b10a12344a86598ac799ad6828d8116f5b41cec7873b3abda26ad8604c51bb077b76a499a3020c765d4944d5d05759707f92e1fe39cc53bc39cc79495eda70629ce352a4868cbc9fe63d7750d59)))
(br 164
(pk 7 11 0xb797b0acaf637aa1ae2286b69a20e72a6b68a1ab216d26c56c17b27c5b49b1756b7051337c1366f815d5fd6d33e4d97e1be54d5916f16d063ad685827dcf22e469be899aa0fe2864d8a19862fc0c0ad685b8a10b5ac17e5885acff2addd174e914315315430c8d564dd0b316b18641825c33ab7af26191a0c31fe598cf8bfaa65ac9f067c7f5ad7b5b416b3fcc350ccd)
(pk 7 13 0x10b0f3afe56d130c367c5b45f6a456c564eb10b30c8b3743142b67f9d617b564614b8885850cab67cbdb52069be04fab6ee99f0adb822b21a4c56b4314950ed18a2ee85aba03748b11337cc32b2bd8e686f93e0df27ced3142b251a16f9851c76aba1fe186bfab6d5b02508b68ada26286ac8759130a1af6ac9be2266a82fd771771795ed59022d6d63c3ad7756c63c6c4575593ad53314e7)))))
(br 69
(br 213
(br 163
(pk 7 12 0x2fce70c799666866861b3e15a37466afad080bf30d9f1ba3357b17332d810ff0688549da59b8219a9882fce762d9116d54c44c6682fac597e738bd85f8cfb5ebf996ae863d97066b02b9862830cc53340bf74db31c13fd910314c335e5fae6a68ae86a8c32fc1866a8bd8468c52d430c30c814c4cd6b43341b37054d2a4334ef64432c618e186aa62b684f836627dc365cc3315135fd69)
(pk 6 9 0x2d20c356cff0e73bccf81d66588597e0eb32c32c6a8759ce5fadaa98758759170dd19a7f97e0930d2628eb05f9d6659ceadb1e044cc708992e1265f9868b8cd87797e0bf5ec2fcef30cff56d7f))
(br 122
(pk 7 10 0x31c234c31a210217d5256b16d16d1855e54156c18e1de2a67399640b225887382f2bf836630cd55fcc551d690c70344c3314ab1851ba3441aa4f99632e524c76bd6b0c717d30c738176469a202c91a68af2b686198f0e75f4c556d13)
(pk 7 11 0xbb1aa0dd30c564b59da2a66bc5ac375471dac285886e9863b4815bc2a6628629e61535bcd567435ea3953147226226136a988984daa6eaad26a827cc50d52c4f363ccb0b681d65f98ab4b1e0d519f08123c5f85f9d662b1ead8226ae9693140c7b3ee0ada0c530d7b5354739c143564d1039cb6996166286ac9a256afa17e17e2f6b7ab2058a165f8859867485650b15950d7d37549)))
(br 173
(pk 7 10 0x30c39cef1790cb57419630ca106597e5cd7b19b1b345c302b99fe62a9a07f99a77812e6199a32cc55f57f0628629867f8b6867431d4d604c52fc0619feb98e7314e90cb0c50c32a4e704fb020ff5356d5cc0c35356d66d9f5dc3223cc3bc759ce6583fc3fcbf9e64b8355795b4374a906a9421d67398a19a354ef2fd8f)
(br 174
(pk 6 10 0xc319a0be8f362cbd98a738bd88985fafabf996a3839cff0c519a1fe3342dabf97ecdb5a1961ce504c30334f3146cd85357b5f4bf67d7719f0cd9ba49833442c1026198a5fb5a19630c0833fd0b2fd9f5dd73)
(pk 7 11 0xcb17344c32c262bbae65f827cbf1aa18f17ed69ce1da42c6a8e70a330c5dcc717dbf0629da1520b344c2fca9314e7017ec7b22e085f8c5614dd5f41fe18e386618cb1775cc817042e6468658fad699a2ee322322cb9de31e0d563d9b066b1e675915b553))))))))
(br 160
(br 105
(br 122
(pk 7 11 0x5bc5bc6c50b0df54ce1025440a720d88a169d635f56f30c5e467d771d51392f2a9ade7986a85ab5a35a56863c618b7a16b1afa0c7847ad65c8c7ad25d8c7a72a68c79531e62ee2de216c7aa6558274beade619461be1be5bc1d55e56f5b55316b0df15335422ca99cec786cc30a7ca72c7aeea690eba82ac51cd52162d22b6b682055b037ada2da40ac69c82845f49917d2056337ce763d13)
(br 98
(br 101
(pk 7 11 0x7787782bc4390a10e10e3a922409be0df26c579521560d51e44084fc8122c16f3cc8b0a11691736657d2049d0f30cb86158f4e44d0ef0ab366c790a7ca9a4385c86a9361521e64d916122568244df06f0ba15e77952a6962ba86f85588d1d60e758cdf63d13)
(br 115
(pk 7 11 0x1745b41754d2a43665b55b02e8be96d12d8f58cdf0cbb1e1d6a38be8784dc972c7ac614d63c62d7d04b8df63d5369c2b465c67cc7916b685cd995f4b51770ad0dc952a68b68bb96d5348763d395d42c65785795a2baa389c8d694d2bd8f3a40a906c5c15f4df1395cc08123c6a5c14e56d58c19d2da4291e14d4e4af56d8f15d51d13)
(pk 6 9 0x1755dc58c2e50b0df1ba1ded39aa2267c83a48b9621ad3a4f91750b68f958d170f942d392bd8f14716b16f51cf902bd8f3a50b1770bf5ac5bd4730d73)))
(br 106
(br 137
(pk 4 7 0x16d2c6738bb04b1cb06362d1737d8f039d8b57547)
(br 116
(pk 7 11 0xe08da1ce2de5793a1ba5740876744aaba42b921ce2ba384af19d1536141c2579ba1722d6b98458950c55d215b10c2aba31e0bba8e57aba15a53413f2dd730a115ae686f49d15a16ac295eaeb822586156f1cea98a68b88cfaee04a9cd635d75cd5d2e479)
(pk 6 12 0xb90ceaf2d996d17ce71795ac2ec9302ec9339d6305d926a687985acbbb3aa382e6ae9c21475748b18f3bc932fc54c5a5970b1b2ea696d05b5634fcbb05b4cb54d6f05a83893a4d87c9221475a43e4b52bc2cce737d75)))
(br 116
(pk 6 8 0x29a4e45345355d0c295d7056b05bd95139534f963caf09307582dd5d3849d73430c32a2dc4fdc9574e12542725a82ee5baba7082d5c91854e4f92bd73)
(pk 7 11 0xc356c3859f063cbf3848990a1f21863e48915d3845dc1c2bbab6c8845d8f19151d132bc31eb18574e167c3ac29a5b84984996e5f9c242818689aba02c4e697d6c51763d630df14728c2a40b773d8f58d9108bb1e51d131acaf62c33acc86184fca938418f675990b7917155392c591016b63cb728e7c95e22e30cdf44ca1)))))
(br 111
(br 122
(pk 7 11 0x54c81284142b4850bcacb830ca13bc5e56d0c31791a270845c63ccdaf2ad9530a692eb1ada0c328454cef0b95b57528c25cb782facc9a270867468b92b685fc39c142469fe5781a2bcada4eab60a69026185d8c339d6367c2f2b68bc93a13abe8518b50b4a9a77942ba96217902f250b36e795e1175f439d6905aafa186cdafeccab609d25c2cc4ba2e1752fac79ceb181fe39d8f07f8e763caf56c386c785fc9745c2725a58f39d635b513)
(br 115
(pk 7 10 0x19d1d22da1d2cb813a75ad221610b2ac314cb6cc2da284c53ad7563d5302fa62a26cb89f8e10b4a7e1b3226beb3262b1ead816689b421ba6845b57d67c06297674885aead3a7e1021426e8e10ff42c56c4e56d0ed072d4d4e56d6a4362e082a54d5b444d5b5f4c563d63)
(br 101
(pk 6 9 0x18616f274b122685844c5b5755ac44c2fcab28e2c61de5faa6c79da16a216898c297d14d05495a618c29da508664c316d152b1a263782a461ac61da27c30cbe9024391325cc5)
(br 199
(pk 7 12 0xa38378d62fa7fada16d42c216589522b65a85d56d1ad392be82169c8eb2c497085962091194e12fc753143e4b697502ada92c411a7844904dbfed4a264f8b18e145ca39aa06454d2a42a6ba9de5f87c854cbf122779aa14610b58c971172161da1025a845c6d385ad2fc28c22e3685490e1aa5f8a98ff3ac5db6610e1172c4a365d751c10bc89cb32cdab613942c42cbf58d13314a1)
(pk 6 10 0xd68d55d46b41c274b36aea8ebf827d5d09123430cef0a397e7081d4e10b11c144c2fce1284c50898e965c1865f84fa26b69bab58386378709562264fafe18609f44c19b44c9f1c2e093f314ff17d45d5b)))))
(br 117
(br 98
(pk 7 11 0x16abf9fe2bc29a3c8c785bc8d3fcaf066d7f5cc1a27fb1e429c206c55d62d470535535b4274a6ad216a5db1e73854d4d17728e17f32c76825d8f39d5303458f5fd636cc66c39c5bb1e1e616363ce74e46e4ce85a8d69cec7996b6aea1e616a25cb705b92e09d09d3fd5d385733a40af62c58c2d4bf15b0b6a62b1b4a16d58c2d4bf15e5482045f87846312657ab608f01b5a9535c15b5634e58f39d13)
(pk 7 10 0x1a262c11698810a549ce29a65ada16d6441732a54d28415d214a132ce12fc39c58c51d6d32d130d10a68d172463cbc830d6f22d752c439d131de7a8316a69520af2a41732a54d62cbf04e850aee0af75c274ff5cd5d3a428ed5863cb715e39c7246b62c28ed58cd8a395e1472a4e762cbf0c589c832c7d2a58f39d135b4dd))
(pk 7 12 0x2fc6a84e9ba0bf3bd8f017e629fe77ae6077ab68b9960b69c22726e97e05483156d166085574935fce12fd7318f2c631e1660f91fcc528c51d133b4cb2d43a43a4e10e9039270ad674aba6a844d5d177226a69ba17e1b35fd530ed2eabb9962ba44c5d4574e905adc1274166174e105596a898e957465d635fcff0ce9fe262768574e13a5775ccc7))))
(br 115
(br 105
(br 98
(br 190
(pk 7 12 0x2a40a9534af0a695e6fac628e14d0b10b550d8b63cbbac656d750aea8e09937d8f02544e48d2bc058d73234af4e58f1e42724696adc858c0a720443ac66fb1e58a2606f9623ac2841746d06f15d272bb91a5c98213206045d62d47099272c79e60ae91ecf8ba8baaf6169205392bd7727414d575771752f608137ebba72578575473bc1024b86cc6959f69c1762eb165c8e68c2a7202e972dc92e478bd86648d199205392bd8f1e559)
(br 180
(br 172
(pk 7 10 0x9137c9c8578579764e5d309c95a0ba4e59d2045ec25c5588104bb1677b1e33a2f6c5856b0a15b316429d69f9161ad534c2862d3f17705d534796741022542b5c9302ceb2a14d63c4fc5c97627ec086f8c78bb1be2eb7a04e8b24585dc9d204cb04e9029cb9a1964e442977574a1)
(pk 7 11 0xbb89f830c50af66fa8e27e27e75862d7b0d6a9ab994202a487174bbbb62b43ac1c91b5ad1d56d7542e49c874d8b055ae6cb832e43bb6bca9a7cb1e1390204631a443858c8128e338a3b9e428a384e4812844e42043793a28ea69f25784288d081284df63d13))
(pk 6 9 0x508dc9130ef56547042ac63a4784b1016d25d4d12d9f09315925c04369c9367c873bc14d6e5c90a6ac62da655b96945a858de31f211a11a7c83e46f07c344ab535392bd8f)))
(br 106
(pk 7 12 0x28e7484684b84690a50ab20a6b922b2674a6b4ac782e5590acb4a429c24a85ec11649976c78658255955ec2e4bb5d425cae8ae8a38c2b1e4a97274a7e067cad172093534a10b96958f25cae9de0b117b7546d17b2542dc6cc2cd8f4fcbb0b337c51c28e57b1e01bcb32b58f37d1318505cdd30142d9b1ec2b7ae695a2eea185695d0575970bb63d7315d62dcd5340ad56d852ee0bb74c5d0ef32c0f2428df3859d56569)
(br 172
(pk 7 10 0x9c8df06d2cc214ad03bb3e1792fa6f9392049d0468af2142045f4df2d21696b45dc5ddad20539274d109c91a0871a2050b22c0969254850bb050b9ac083686046d70457b0a12611a5d92a3ca9a30211a20412a5da9a5d4795f4b9)
(pk 7 11 0x1632a5972f60917345d04795268831e5db5a1522ed7d2d421429ac88da17d2049d05b58f54c3e4578548e68ba4aa9a5c85a5ad17731eb68adafa5a90e2d21be17d2e46f05d0af0b334e5a8de4684e4630d696d2145b5a9644be902b1819d4e5731791bcaf56c0a963d6951d13))))
(br 111
(br 190
(br 163
(pk 6 8 0xc367c19f6449d2fc3755d0bab0230470ab21bf30c6e8c10af0579661596fcc31bc674619ba5f8578baad21ea305592c57b)
(br 199
(br 177
(pk 7 9 0xc16e4c50c68bb50d75068a9a1a762d7b0b68c62da274cb09913a0812d5b92ccc50cb42d131b10591d6548ba898854975205b9314102629ba5f821cc50a19ba0d9ab29c98a5785a88732c07d234f510e5d85086315208f3040973048d18cc52ccb1)
(pk 7 10 0x2cc5d4ab62c2c43059b06b0df8d6609567fab20bb5ec7085d98a11333abd85d8d1314c10e0862a9a18ad893a2f62266c4c5305bd1c51133041c1315b36c45ecac8a90ac91a2a4f50eb032d9778c5a4e0b66ac9133159d6655b))
(pk 5 8 0x1b90cebc210e62a26ad88980c5234af062952439760812fcc36e59f)))
(br 180
(br 199
(pk 7 13 0x35a159614dd021c5d95a62aea02c4e16cc2c50b059b1705aa606598ac2ab617e44c15657a8ebdb3a18a6b42fc89952a6854808d2acb125c2c5473442ac2c4d135434444d8b3741c2113674709666a8898ad05d2a4c508d0ad44cdd28421c51cd122605795606f2bcb35b4ba885a266a8a388981b5ad5d56d0a905797e0de899665698a3abaa10228e19d56ca395628e599a210218af09472fc6441766299d56ca3ab2df8f9)
(pk 7 10 0x898658a6854baa89b4217b37431630cab2b6dfab218a62c3fc204bf0cd8d982fcb366daf2841562ccad19b1761fe558c5a9a35b7eacaf69f8ac8c88c88548d686195a1865098aba9620c5322e389f85595e30dd51916fcbf5ed47))
(pk 7 11 0x56c63c58ac614d14d2c58f029a46b1e58ab609fb7ea6ab2bd8a697917958c32c5e4ce93aac9c22a60d163d131531526741222a48d068b16a3a9a58ada14709d2356d28618f05cb1eb18ba88d5b4bf2a4ed046b1e18611a5782ed99214654d487494317c5093aac8a19535c456c152a6b1650d6d0588e95c44fcbf0e9286c79a91130468812c4bb08d30ca158cdd)))
(br 98
(br 185
(pk 7 10 0xb484298f3844fc2ba429c2d882ee618f274c2ee2d2c790a70a9a0870b5272e5b1e29a0d6b1eb4b9ecb832d471b91964e58f5b5751bf057b5eb4839e9c8f627257b1e89817e35a4eb32ce8ce87fb2ec08dc8b4b9e0af73d4d69410ac5866d690385a573c085385cf6758b2fc6dc35e6dd9d66433a70ad27faee39e10a708e08e7b3a4e4af02c6d4b924b82359d34edb8b49631690d16659d384ff63d59)
(br 180
(pk 7 11 0x14d04eb0a29ab690a16a5db1e1a23660a7214e1675770bb8534a10c792ebe952ed8c78bb8548b18bb6b58f5b431e54a9ae48b682a8b1bc2c7a72ba8ba8b6a722ea9885782da40a72f0ab651d130c5a7e09c95ee689cb3a19d5745341b5215cf674bf62d770d68a99a52359d0854e42745d4a6ac602eb32ceab64b8a68e12b6f094763d59)
(pk 7 10 0x176152408d28375c1674970548b69851432da58a724085da620d28f25d4162368fbb0a9cab24bac606f0d8b825faba2eaaca8e3022b669462dc16c456d750ce8776dc6749c95e1821812754d15b675c10615392bcb956577)))
(br 110
(br 137
(pk 6 9 0x19637e5b8dfadace82ba5b5bf2bc5b4bf62c17e2bd9d057ab69c81f4284c12bc15e3eada54827cc108106594237eb685fb4ab9b3a13e16d51c6dd732fd8b2dd8f)
(br 172
(pk 7 10 0x428776fc810790ee4c8102c890a31e081645472758b08509d254264768f25083fc1264b8a39824f87f8429824a942cb8cc8162215cf5cd8f04a95e16e4eaee0855dc2157309508b2fc5742bc853446b62c13922cb109d30ca13845a40af1764bafa0cc9763dae6c78608d10b713930c6649f05d8ba2fa1769cb5ee091a0d104a9425f5af2bc0b7105733fd695dd43)
(pk 6 10 0x16314d5b414717613a68b3ab68d629a29a709423562eeb482bc12e31976c7ac6a18534204991e45b49d0811c208126406645f51c59234d15b485040ad22c670854dc5054a8ea6ada068ad2708a994d5b46b62cbf)))
(pk 6 12 0x54cc7858808d2ccb163d3f5b415e18b2c49763c34ab4a8e05a48515246854a9a1692a5752c42722a457b1e89ada18f5f40996657d565433444c41664e8b52dc44c44c2045357708d2cc152a6b165fada0c356543344ed)))))
(br 110
(br 185
(br 102
(br 127
(br 97
(pk 7 9 0x42ca108d3d411a7a86394211a14e50b9e4e812e40840946508295432b409742ca13a563046ac609f234a13043225284a84aa9a3048d06b17732ea185286a59558c5ac254644895dd4d3a4b70cf89f27432ab19d217b0df8d2ae92a17b19f274793e54d314af)
(pk 7 13 0x11b1a21525785584f8709564298a1c208593a5590a7483845751b0e103a4612dc27457858ca69d2309c2bb8f627e2bc2047d27ca31590a502f94270aee1b95dc14c3d8574e129a349d20e114c2745fc8566c0ae9c2229d21d2a6aeee795e0e1352ae8574e11a304093ae0b22bba3615b27d3f2acc705f9c213a5b82941ecbf3845b8e90b705b8a55dc7b50c254548528a693e63942c88ce85b94d0f2d281ec815a40952dd433045dd63564eb))
(br 97
(pk 7 10 0x191382d3ac656432a5659d182a386094715b2ba0e12746092acf85b9470cea8ed58c15fc9f0cb2fc0b715a4e8898e196ea6bc214d0f515b12d9f5ac33ead84e5dd2b625ab209d0419c24abba1a5356dfab65b8534e92957719d2b218b6fc74a9a0e11142da89a9aea97151caf)
(br 133
(pk 5 8 0xc71960cb2fd8f0286cf840943645a70cb16e2fd8f58c34c2fd8b5656f)
(br 124
(pk 6 8 0x3b90a57ad603c8d62725add702892a224b52bc0b55ad8f44cb705ac9f16b2aca90b588db1ea696e0a68f6a385acaf27c09f8af1a56b2ad9f314cb)
(pk 7 13 0x14234a638628ac8ac8f66394a578ada3604292a579a617e31e0952acc72bc1e953434d692045a58b28632c58c0e96fdc156c1691a4d363caf64462c15634caf6fc33ad29b763d592dc0af2c4d303f8923149f93e0c0b8e34831aeb95ebb959050a9a3a29f99603fb3e9f83f81a46b2144695e69956b5862c0452bc758755952859d5a5910469a60af5a4d156547)))))
(br 117
(br 127
(pk 7 11 0x4280f65a96e0e60af58cb530c95029a30986384a117729a15d2c6bb96a5b98e0b72864b8274b70e10932dd97575d702495e11a1424e9860a90bedf8b72fc31c31ce10498a6986ad86196f58cb73a59107913a13a1e47254d0790792659d284748b785f29a18f6659d0c13a5970a705b90a30249b4e09d69c24c665a55dc733141cc1d239eb798e07a234c527413e638628cc9da5b80f61195edf90a7082dc2ddd125c2dcc082dd691057750d59)
(pk 7 10 0xaf12663c15e5355d75c0532bca91813a458cbf64463c15e24d4d5a559033262dc127d593b413e89827ca696eac817ec5824ca917e285696440ce96e2de57b9e0b76759921559385470bf18b2bc58dd715b2fe2fd910608304a166543035b161ea09f2ed436bcaf0e7b165fab21950bf1c15a42da5f93aa6b220d29a734c971cf0655cf675c15bd5951cc3))
(br 105
(br 97
(pk 6 9 0x25c2dc5f59f5dc9305642dce90f55d0d783cb3e449760e92fa1cf6747cda5565bf4e41995649751caf0d3ac61a758c952b219b6447055951d6f)
(br 112
(pk 7 10 0x748a906a8e087c8772bc853a53f0152c7b2203b90ab59d21461429c85090aac95ebb8ac810ab5ab20795347ec1a4ab4e4e9062c9373cbf0a915914d2a4565392bd8f5dcb70df97705b8a12bc5dc5a45095e54a9ac8816ebb83445dd99674af2155951c16a33e548ac8498beb32358e95dcbf05fb1631e69d635bd0b)
(pk 6 10 0x2b2b7a1628e7c8a682156b2d40a97056b13908516ab585a89cbae5acb728e74832ca91e706b2a4b716b51d133e4af0a90af012a5793a55ab26a863c2042ac5f5656f42cf5)))
(pk 6 8 0xd290a75ce12260adb3e5882bce105790a7498ebb863caf2265b82adbf05a8e95759b17b0e92d58f089aba0e13a57731cff))))
(br 180
(br 172
(br 122
(pk 7 11 0x3cc22edf830dc11f46644e58528430a5094d2fa4683fd3f50cdf0354344e12ac5dc7056f30dbf1775f42ac1acc318f1a2be861916c5872430dbf5dd430559c21566a84e5771be5bcc3284d30c30894fc4e48d07925413ee084fd9d2c434cd286d54d5ac8d344cd)
(br 192
(pk 7 10 0x795359107088a19b71539704ae867428622b2e7f8c5b8a2ba0a188a578228be9426f95d705e130451c335770574a1385bf18b19d6556f18b2862862dee2b221c5182e6b82575e10bbb7e3826158f1c15be0534c3147085357b0eb385af0e0b3a0c13fd851c10ce95e7fb7e58865d9d14371413e2c4cd3cc15d715c13859b18b0b10973fcdf0b895d284cd42d3f)
(br 199
(pk 7 11 0x40837c9b1d6c298a06cc6a9a616f3ac5dcad9a6708d6ce8ce8ad0d506a83349c92af09a6708d6c58664665c1784a398a5786581b46745353f205c134c2dccc8628b73fceb10b0cd13908d6746d2c43fc09b34d9d0a689fb3ae099a58902035936608608c53fc4fc25cc142c9f37ca1)
(pk 6 10 0xbeb8216b2858501d630cdf54d8513f5ac6456f2ee08bb0acb870437e69b5e9fad609f4fd8b07059b6440df39ee0b7ec5ade1aa1aa575cf33206fcd3575cf5341bf1e4774a1664c88cd873cbf62dc1695772bd9d))))
(br 137
(br 163
(pk 5 7 0x75ada1f20c36459b34c65c30daf0af1a55bcd35ac12e658629860d79f2658448ce9466199a3ad7f)
(br 199
(pk 6 8 0x1fe37c0ab74de734c8d87f88b9aa1fe1fe8d8d30ff614f90df30a0c5205b142d63055a361d637c69834cf909b1a6cd95e3588d834cf90d50d33e51b2bcc505b9a645c314ff2855b)
(pk 7 11 0x6995e2fa3d430ca13fc30c15ecd861afa3e8ad8c5ad6509be33a382cd8b185f56337d170c72f60f9684392775c166d810619be0df78c2fd9b76c3c22fde3065c9f31437c37c2744695e61af6cdb82cead6bf80ff142c08ce9eabeb3619b3fc0d56f5a50f565d5b5ad6f)))
(br 200
(br 80
(pk 6 8 0x1be1c26995221670430d39335cd2e2070866d7b2a5d5675950ff0d338428eca99a1fe1fe1a670b9a3340d363c154b1734817054d)
(pk 7 11 0x1771772dc1628b8618114cd3843848551c19a0d2429c22de6cc66cbbaf654b2a19b51c1c2c7aee0cd5dc3fc2fc668d28cd5dce12a49b534af0e105db1e2f86991637e1be618bb2c463c9f80af30cd327ea3ba6061912a3936669ea2a6236177534c32bc54c22e0d29c2c7aeea695e1c21a2588a988b8699e6c7916334f51ad8b0cd866aee1c15dd9d2bd43))
(pk 7 13 0x5750b18615a30cff0699c21be7fb1e1bf2dc13e9f85bcd32dd6b0569e6106619fe061aba42a070bdebebc2e0ad60d31432f679ad69f9476742dc7f85b8698a1384ad05f9e6a3b1e578216d29af20c54c6190b2840af3ccd3314cb0af0a10ff51c9f0a904fdc16e56d0ce9815acbea86418578c334cf5))))
(br 172
(br 102
(pk 7 11 0xd163d390d1674af0c532c19f5dcb7b3aa4830ca10df50c2ee316bdb1e254aea9a2ba9c8bb850d912baa68d495d4e4af15d0559fe2bc1fe558c315ec095d7040cb9be46986030d975edc150d49305e108587054d30cf50d11910e4a9ae0aee0c137d0b63d63)
(br 105
(pk 7 12 0xa182854d63c2eea1a920df50ce28bbb3acc8cc96f0d10c28d62bcbba2e18b2c4f363d390f50519c20df2deca8a330c3cc50c952c49b04f12a29a5bd9567d8127418e578ae9390d2aeece8d798f19d5bdc11dc1ea31ee095d5341776959d6643325bd9d11763d392345bc3167992e19d30c5bcf34e4a31e41390c5a72589e64d86f9861322c4284c33acc1)
(pk 7 11 0xbbb3a1776749d0b798616f30c972842bc3aebbb3a3026749c9427080996957767429a665c16042eeb199d1821e69cb1e62830260863baebba862c60d13fc33a61a2e57858d8f30231e604ae8a1a92f0842d8f0a156c714322c7a72bdb324e80b150c286558fa7f84fa16c7832d7b51c1fe1495bcc35ec7709f33a2162e221619b56cff27ca10589fe57b1e0ff5ec6bd435248d304df)))
(br 137
(pk 7 12 0x6687a815e619ea6698162c1f251cbf99a0f928e669a605fb6e66a36b581ab5341a6e2b82a3b02ae832c45cd33e434e3d56f0698df6440df314cb6c58f42d630f50c78d599965c9f2f657866cbf87fb1e578b697b0ff63cf51ac1d62ed8f0c31be3621e3336f087f982ceade0ccb2e4fafe0df3fd8f2bcc50619fe18166c20cc337c64434d810102e0b363e5e16756f0645c11a76659d5fc3fd8f2855b)
(br 200
(br 177
(pk 6 10 0x27229a85834c3323c63c645b82d397f2b41865fd8519a21654a9a509ea1421a65fc11734caf50d7707f8589be508334df50c50db142d8f)
(pk 7 11 0x67cd35dc0ce8234893d4cd344356ef8dfbd25481a2cf8619be578b2a3b160704cd1bf3458f1c95dcaf50c31e31e5bd6d18f16f0d363d775ecf50e0afe22ec78e08e0ade0e0bfed9af6bb95e0ff2c431ed381fe1ab1e302336c7bdae095a1c21fed58bbaf60f2866b668db1e19ac08bf869b1ed5b82a68cc82ee51995385c118f0cd1b75bc236668d363d775ed9d2855b))
(br 207
(br 102
(pk 7 10 0x23632aa18618784c33fcc108911746c1a6448698e4b86174f92eef0b3a18162c36215eca9a632e8db3a08db02236f49523c21ead09a2b6a9a2923525ec525776ad5d0f916d3fc62ca10bf9866581ecff0ad16d6a4c33d563)
(pk 7 9 0x142d798617b6bc2dabf912559be0c35bcd308d9be3026987c86fa361521866f9a6b5a9a0c350c30c42d8f37c30cd358c1a257857842c619be295495ac5b4ce96b0e10d330c1866f828c9334c592bd8b16d17728c0e61a64688b28caf314bf))
(pk 7 11 0x7995e27c5acb19f21fe14a3fcf307f94e75b3637e07995e66d5b63c42c42c18f3855b6759b2c6b79061473cc384c316f0e1186578d60f61fe3cc8d02347b1e4c3314bf16b15b63c186ad863c30d9d56c8d0508af30ca302b4b72bc0ee16e57ab628630408d6842bcf3b82b5b3aa4986f09635bcd3)))))))
(br 105
(br 185
(br 106
(br 119
(pk 4 7 0x30d6f029c4b16268c8733547)
(br 116
(pk 7 10 0x15905990e3165b9474fc2dc5757709d0b793a5084e98a7c8132b584289d5650b2ccaf0af28ed582bccd0334872cc21c619160cd5ac3518f28e12a12a429c25794214716e15d5ac352fc334c284895a5796aca82ba2148728e9f863d6316b4c4bf0a6a1610a708b52bcb9)
(pk 7 10 0xb4b3a19d56433aac8dec785d423439ae0ad2ceab2a385d4874fc29a858b484e956a385985acc72ac2263356b04c8792cd5942ccb2bc2d6177574930b705b50b2158f6b4bf09505c87a2f235e37ed2ad61226643a6e7ad2ce97eae8a3822c8715e11a6e430c214af705cf6756f56463c28e31e51d9d5bcbf04a90e51d3f02c94e0468ad5650b2cc2845645b86921c11ace8f20b76b569254af334e1)))
(br 122
(br 97
(pk 6 9 0x1631ab56cb599a0d12ec2b634a4eb3a9c84083a81ad9f204a3335591c108d56407d690cd6fd4705a4f92a4669de0c769c13a15e56b3621c1cf6b42b5c1675bf5642bcc88e0b3a0e2dc8d68d68ad6756951d6f)
(pk 7 9 0xc7833ab7a8e055a9a23433a46a7257aeeac8be8668c69772756b049ad2a39f214d0b919a9c82359d29a16967539385590335b117d5d56313938408d4e43344e4b9255592ad8f0ab070ac65797d0af0cea725a4cd1392fa5c8234214ad0812759d385595bd0b))
(br 98
(pk 7 11 0x10eac84095e29a5881e559037e1d91aac95e16aa385a8272dfa9a0bb8924099a579d20d29815646556f03b8962b219d5bcb122c11a1d8b78468a6afa1d9621dcaf5ed473bcc3043a7e0b56b45ac51cc33341391bc79534af0ba8619755a5473bcf9)
(br 112
(br 87
(br 91
(pk 5 7 0x18d162c7ad61860a3344b151c1d2a682ace956c344344588a25ac534b483446b3e4ab63d77)
(pk 7 10 0x1d714d08d16243b3e1a556423458878c4b1ac3a42c44916d2147767d8f03bb3e169255591590e929acf85181ad6b67d5b0238771142d2508d11ad8f20577068856ad614d14d67cac9460d60763b85f43b56c0764186b2fcad2057730c58c6745f85f99d21d590674c88922342145e4be9ad6bcbf205770ad2720855a4674675694e5cf0caab2102d8ac6c7a1605f8bbb1ece8bb96d535910d10951a2c599d56547))
(pk 7 11 0xcb42c58c39aca82d2c5beece82c4ad22d5919b08733aaca8e3f8285bf042b36b78ce96b19f1630ce942acade43865885042b1e1591fd775a48142c01aca35dc81284c30e796b1fc6196e5f8438a487f050b2a234534b121d9f16e0cd98b6454d51d3f))
(pk 7 12 0x2e4812bc5b85f8146409422ee2c6077112caa161c8a381955bc952ddb915b1bf4e429a36243b1644aee4095e74816f28db916215a18b0eca32bd473bcc30b70448921662244a8a685b9123b8f215609635a4496e5a95e05a4a351cc33bcf9)))))
(br 180
(br 122
(br 172
(br 97
(pk 6 9 0x37c37dbf5ec62c5d8bd8ba9760ea224ba99ad7aee1a10e0b22d6a720d7b4231656dbf7340e295ae6b22e08cb8df8bb8cd73d916b4274d16756f)
(pk 7 11 0x2bcc899a18a335b55dc3166686699d25d6f09cb1e42c15ec7aee2ee0da12e56835897334334af63c0973353906d09533468b3ab79567981af5dc9ca9a10b272a69423c84d87149c936d685dc2846fb9a2549b16f1beb5b3a4e8578254ad11435a4e88d344853845dc5d58529a16f23437cb793a1a51a5274668b2f48568cd1159d16f03a92e2acad07059d5bc9d18f0ad1723699a0ce8bb1e58532c37ce1734d5))
(br 137
(pk 5 8 0xaf2de42c334b78b7a1607caf231ec2adea39aa0c2819a3b91e15a1c4af66d6f51cc3)
(br 102
(pk 7 10 0xbd862d9d2fab785a821d6f15e77b1e0ba28e578b56b42d415ece857b62a3b221de15a7984ba1621615a2bcf32eab58578bcb1e2da0cb65dad21d473545ac5ad6f0f302e84a9aa56aea09714d0f3216d68da2ebc2c78b7816a21d8f23ddb0b6b5a6aa8e5582ea57aee2deb58535911750df5eddb1ad068b5ab682d48f1bf1af5bcf3023cf32bd776448951cc3)
(pk 7 11 0xa98b7aeed081bea990b38454c2e5d504695a1adbf3cd8f0bba722fa0b56b4a6a727c839e358af63cab0b51de618bd8bb8bdb1e5d9aa2ee0cbb1e6286d13a7c82bc37d5363cab1865184fc3558f0a98a99aac7916b686a93f0be9521861423e4d537ddb18f4e49d14716b65c6449caee2ee0a97556d15306faa6bc9f20cb2141f2488891b4d563d4d21d75))))
(br 102
(br 101
(br 121
(pk 7 9 0x2ee63d39147085952eab3a0af5bc3bd8f6ec2f6a38a9b1eba85ed4713f216c78b790b18f16f68d7764447014763c794fc870b5ade0d1ade43a8e346bb8fe1022de5dc21d8f14caf3140e7b5acea8e27eb586448107f1912bdaf5dd31)
(pk 7 11 0x146a98b78b78b7962a99aa17921c3484c49b0af2de439628b9de19d05f63c81043af27c8a38439560ebb1e40828c5f15c179195471792045ad7521d170b78ee0b590ece82bc7763c8142cb137c51c858675b331ebb8a380571fc8751cb117b0872bd772cc22c51c559520832bc2ee858fe22e1c16759102ad8f534565391949b1791916742acad214812842ee51d7b0b7aa606cc57114815dd914c4e1))
(br 87
(br 199
(br 121
(pk 6 8 0x13f10b162408548f95d4102cd8bb97551c272e6877b3ac58b211a2dc0a64a83e5472e41467c9023a829ab699d2348923c21c10e409472d4c5)
(pk 7 12 0x5b56f1ac1945c8c68b84b83585084b98ab19028588b82351714721cb53541a24382592e16b45c859020c62f6358d551cab0b589c8c6355173bc09b254ab09b10b2c44b0b12dc14626c6ac5baee9c85ba9a14208a2848b90b0ab1f2142858da3590a17728c12455936f090217720405ab1635aee5b95a0b30a691acd816e359a2588a68358284a32adcf5dd9151ce1))
(br 206
(br 112
(pk 7 11 0x2d62f6a3862d3104515ad7862d591ab0bdb22d7856517035946618989e6e79025faee1ad28c30cad10b11442cd519b17b51c07bc6b2145dccd95ae0b161477ed91565cf19b06b1c522462d0b5ac2dc618f319b56d597cd6f)
(pk 7 10 0x6a85ac851aa8b8df8b7a2e2d619728d7b51cc30c303e5e55ac1025fade8585d57b0895bd1716b0cbb9e1cf30c8927ebda8e6f8b585baf6051b9ebda8e186056b1607609e3191e6190235638262d916fc31423c89050c4526d596bd770c30b12143bca3851c08ae09026195ac88a386a84e88904790251986568bb9472157b17d19b066d8b1e5cf565395bcf3))
(pk 6 9 0xf9044ade534c315929a588a385ad4d42d3f0b5a2e1af51c9c8448a3946589867784fd8b1470ad5bdc308509530cbf16f56ce116b06454d5ec2ad6b4fc5ec2b2c8b5ebb8b69b10bc84a93a6195a095565395bcf3)))
(pk 7 10 0x43851c704df45cb104aade28e37e2d6d7ade778e089c8448da589be6181fd4715d28e6f8a39c135a1ad6744abc2b7851c5e56b5353f384204382ce8c58b7b5a12e39a0dace91a0b233a40b826fa2e5882246b0852ac35a8b9de6a80ceb824090ef086a85acab5353f08104d9021772046373c2c640a1627e4397e22e09b51ca90a68784456742acad70442dad204df3858f)))
(br 106
(br 101
(pk 5 8 0x4e90a0bf574752bc5bc8b1f22ba31e459593842a651c4994232e63d7504d85bd5321ca1564ef)
(pk 7 10 0x5d45bc8711725c12a5f8675595bce10b527e17e0a997e4e8a688a439de2d61122584d956599be0f95d45bc6f8ef5644fc5bc38ea39be378568cab92ba88ba26bd85757701e63caba4a8b785749521577564e10a39133e4366ac9de2b22f24282fc8f25c16225cf33bc42c0de5f91345cdf5ec3e40de598f937cb506f96624c09d21495564e163caf))
(pk 7 10 0x14d05bcaf67425c0ce50a260a15f42842d57d234af63c8109d27217b51cef1590234b11256b1751755ed4737c5646f8b58d6a8e77b02618a98658af24c619f21775646945a8ceafa0de0b12047521431e9caea14d5ec30cad058af64e57d564af0ef0ef1741dec7a722a628e2162b58f6155932cf3))))
(br 122
(br 97
(br 183
(pk 6 9 0x2b4ba8ea85d48731416d66ca32bc2b46c469d9d6442e5755dc614baad6ad84e840870449274224792b40d1225975d5590c8b4e1793356b1911750cd705af1750952e59f5dd63)
(pk 7 11 0x33462d7b1c11522da66ad61a767cba8ba98114d0b915e4b8f232266af6ac86455907903cab25c97614d5642c65b48128c58dab33406ac812b4362ce946ad99a11a3355900d64799ab18468e499a3b20817254d705596bc5642ac5b48f05d46b204ad33410212a322798926691a07503b8bd9751ac49204cd28d9f2bd77))
(pk 7 9 0x152ad86045bc7951d590baab63ae17211e66b3e1975d56f5aca39f22c619a0af335591755bcab06c56f58c5bd593850b05dd7956c1721725496f5ac5bd5b5d467c63c10251adead8172bbad656d7519d0af2b6057b1eadbc2a691a6685c89d09d5bc53420468aea6682bccd1755bd0b564f3))
(br 102
(br 164
(pk 7 11 0xc09c2bb816f63ce15dd5b0704ab3e40951dda730c58843aeeb5845cc306351730cdf08b9861660812d5e10bbad654bb215613a22e6f986509c206ed7928d6f025cef2c58f3ccad0bb9862de7988b81a745d6f3bc45cdf30c3bc7046ec8d5bcf312c2de7996e6087c86f9420d21f2329620c35bc2055918f1e41be3486a4893e5810e42de798778df0bbb2a1de3cda71dd6b2a575)
(br 101
(pk 7 11 0xe102058f56cf301248751c3bc7056f15b6b4f32c4179057b66aca2e0b594eb796e31e1a23f8a68a12bcab3841522b2409360a96749c8b208d2bcc50114af2a4aea6279aee0a933a58d7918f0c78ef3ccc556cf903f811a4088377c564bd95657aee1792e4aeade17721c298548b1b1e539c21392dab180c49c902574182d398f58d6f37d0b)
(br 87
(br 199
(pk 6 9 0x10b01b162d3958d0b2c4df15916d163565390b703f42cad0b704a8b156547534e11470452c4152cfaee1022725c822a1614d27222962ac85687785648f1154d56cf3)
(pk 7 11 0x5bd170a6837ec5a9a51b72a39861f2216588ac8b7a2e14d0892c4a351cc337c67c3150b1c10b68b223c890c52a4c30b7ab67c85356d05a85321cc52c4f304a98612a9c856d7715b2554d3841816fc67d7b51c15279aee0d49b132acf9122eee0ad61c166c66d6b05bb5637eb7806293a6195adf9e6bbab62b62eab7851867c95385775659d))
(pk 6 10 0x58812aacade272534c68a39627782d6439522722c98d1472c4df30c674146cf9862d632aa39be33a1771ad30d9d56d6f38413958cb10a72b61772c68b89c8812c68597e2b22c68b84e56342cdf3858f))))
(pk 7 11 0x5ab3e18b564adb1e7985d56b27277851cbf03b8ba8ba8ea549866f8438b106d1472c4c33bc1728588b9f2c794215b01a5c130d5d53432eba96a29a9c8bb8ada9a0f32deaca72ce80ba8da40ac6588ad9f208d56c5bc9c836962ac9e6c795e054902858438b13e415eac84d88708711a5784388b3bcb13cccb)))))
(br 102
(br 101
(br 152
(pk 7 10 0xdf17d35a7095a382102d69755b45d40c7b5a7090a408709532dc2b45dd6d0ad1a56c5ad51d91070aee0a916e35a40b9ec786f86aada0c35ec3566cc9b5fcef0ef2ea0453bcf320430c54cf32ee54a8e2ee17f7156b5759d)
(pk 7 10 0xdf17f216ba85dcb71b31772dcd10df1ab3cc858b18ceb4abb902c8811a4093a4fc6a8a38a398627e2e66196e75831e9f90219d204c337c5fc6a85bcd993aa98578b5a7e858175d319d366216c7adac882162ebaaba9de2c813a4fc8108589b204c337c5fc5d46b59d045b3a356329364083d82e2e6b2a39a5c58f08d1532d6aeb3a2e9aa7782287b0d20caad651d3f17442c6746554d644a90870ae18f6446b53919435a6744921481384a1))
(br 87
(br 127
(pk 7 12 0x1ad14d19d5bc5bc2f6628f6dc82340812b59d1ccc53ccc33bc3cc28c4295610a18a7990e2d62f273d6f079bc215b13dcf63c5ec73d9b0b9a9abf82d4408ab21479b1ed68f60c53cc1026290a4686753910a0b1ae642b1e858e78ce83363d96a19b14d6ad9d2057f029c7b28c314ab0cd95a29a38e1f8f659ae6d685a85086c4142dfa9ae0ae62e67859d205915dce1)
(br 64
(pk 7 11 0xc5ab2ceade2de5d445dcf30c45c17b51ca36e4ef195356262c890b35a38242cd6b3a16f7045bc112bf851af6a3b5a619e60e7b224e5772d610aa383d90b0316b1a169c83149b0ad28c8537c7b42353118a79b1e0d8aee3d84d8921e65685bd0b1770da2ee2487995ad698a1dd0a15ed4d15a4a8186bda8e2fa14d30d7f5ddab1170c597342c18aad9e6c78c78216d9a9ad68574535c162c12a214d1645595ddcf674e1)
(pk 6 10 0x30d392ee15b3cd3f10b1aa0d562cf363c5dc0ef1c2c5885b1eb78186c59c2bbb9e0ef42c3bcf34fd9d05993630c1bf5ecc33bc2542fea68d53bcf314d10a10abb86744930c254d538547)))
(pk 7 12 0x16e0bb6b46a8c7a167784f90b14722c1467f8c7a16b18b5a7e70829ab98f627e30c2041024fc590548ba2049b674136559aac79be1ab216c7863c5759d174d505fcff1476e57330cef18f18f0439661fe3d8c35fdad14d6443fc186b9a8e0ff2a6e7842c4490adbb1e4583fd7708b0ff13c1ec549bec7ac60c8a9aa3839ac7b160c72cdbb5ad3f384a1)))
(br 106
(pk 6 9 0x22e2feae98e1827780bace90a08717c9d08598527445035ace9564d8e12cc5bc3bc7089faf6a3845c5bc3857f2f6a396637885811a598f61c255a8e1360e145cb31bd8f2bcdf)
(pk 7 11 0x5f42ed8f17f18f2d4e10274c32bc25425467433ac5a724695e2d408d6755d17719b5cd4d0c7b3a1febf8468408ea0a15341424091a7f95e0d10a7142cd9feb9b5a429c275806bd6363d39204af0369474fc2058f02148142caf3841395bc2de336bfb5aa38378ac96b5bc2b25882f6d6afe2de5fdbf1bd47674af30cdf))))))))
(br 166
(br 102
(br 155
(br 186
(br 210
(pk 7 10 0x778851f42d642d57074a1613e42d9b04fb361c95650b55c9557455c1de6897a1773a476863d773449564455cbf85ec654c0ad655b5e1d227c0e92ac651d42dcd51f434c34daf1d62f615e0a1654d534ce9255490bbad617b62d690e5879a161dabbb5e0f363c12a888853b58b076876b1688861885a26ab83cd775a61134416b44c62ce8ab2ab866c42b52565735740acb5eb585ecab60dd10df1d25659b525b5)
(br 189
(pk 7 10 0x69cb5b722922d6c88b5b72618bc8509be18f1ec69cc33bdad1911a73bd0b0525c918f6556b1490b5a92618b58c33fc6441863556b525c937c322336655495aced44c372575490552b6c8831eb5b220c76bc6c4336beb6aaea9276aee063db95dd491bb068aeed7b221a6ad8314d6b2e07fb72bbb1618f5dd915a4f5)
(br 203
(br 200
(pk 6 10 0x17763c3243d57715b0bae882284e5af1941942eba2ca9422ae3acb30df0eb3a250af203bc61794bcb7a2f25483ad790699ea5e4a97f4bd0ff0d35dc5dc145e515a598b599f5e4d1)
(br 180
(pk 4 6 0x1770c5a163aabbbae6b437c63d8b21165579)
(br 190
(pk 6 7 0x1117241776f5810a11952ee54b920f8b7ac0834c55181195c96bd4907fb963462eee5ba6396d78e4847b5e04fbcae483bc956055d155a9)
(pk 7 11 0xde8c09de181654564654a97f5af0b11123bc1c95ad952a5d30c50ff0b5ba2ca9523a217a0c51a4c36f5815e43bc1f4c08aad48da8a4b022b6177214558428d515b3bc7d03cb62352c092aae87215d6c47241ea579a6bb83ccb91491d6cab362a83caca8621ea4f8aeaee5480ef5e45ad572148882a862d88336aeaf23361a6bb957177565496041d9195791a76c4a97d4c9))))
(br 133
(pk 6 9 0xac83165598a698c582a4bf1b52f20c52fd77345110c53167a9e6062d732ec7f0c519162c950372acae6cf97e7789c8488a9956bc8d68f2644e9)
(pk 7 10 0x63d532dc51cc30c314708b8c32f59128415ec89af0619dac59927a8095654bb32456c67cd3ae6619fe05f8cdb1e79aae56c1463d8649fe34e17966d4730d735643ccad8ad9fe0cf93e7f9571690c31a2c892a0f5644ed62c74c2d6ef8cfab617264af21622e59160467c524524a174428472c61ae656dad565dd)))))
(br 159
(br 127
(pk 7 11 0x1810d78559f2c88bc846b6a1e65598a1977243cdb33d5690558375a569d810ceb5a33a7c8d998f3141be518859767aad2bd8695951a5604386428558748324ef0ab384851ec0952dc539d6e5b5aae83147b1f760c60d8b07f0eb70c2ac65d9d63d955a5730444c098ad2852af606b2eda716931a3d416ec682f58d565a502e64296e0c79da5dab212a5cd816949f6fc7c818120daf2bc17a33a469de3c4bb42d6b)
(br 121
(pk 7 10 0x21c63b2e37e322c7b4631ebc8c0831cc787a831d951ea50b22d9ad2c18b08524e15747a8382e4ad2111584aeb3634a3d469488ac2d9b02bf8c6816e7cb4a0dd18ae09a510b16ed9b2a1a67ab0216e30263cd3069b5e63c302d786999b63def26c1c166cbf18ee388582fc8766cc68858c760db35656b)
(br 133
(pk 7 10 0x1a6d9aae445690bc97e0872fcc50b585fb667794ac086984f98118106b62cc89a609b31c18b302d790e579deb59ea36605790e69b165e46043d4cb8c09deb4b061ba2ae2bac09c21a2788c08588b70b71fc6342c4f11ea3848762cd30a518d35e35ec095e0aeab8344b13d4ef5ad59)
(pk 6 10 0x4a87c98a62c3023bd6956431e604d30c68d2b1e6a80ef6748d694605496fd590769c22ec9f0695915a435e6cc6cd83654d2b0233a5742bacab02316634655816cc60ce3876c9f6bc354d30d51b5384df695592ad6b))))
(br 105
(br 122
(br 71
(pk 7 12 0x1567982bd1130db36342ac2f5b36057704d98615a2a6438ab0edaee37c15e438648ea77986c086dc8707c8ab37dbf0566056758f6356b057b6615763d5318b11612e1a2215b709736e2eee08bbaf6f086ccce8dfb16bb84a95a2f6a3b9ec795633a2ee325c1116618c58c59bd5ac19d5ac705536dc3241acab73d8f3cd69)
(br 98
(pk 5 7 0xef5a41a2579560b59e6ce8870b595b1dcdf1772bcc3)
(br 80
(pk 6 9 0x35485842d392ac2b46059f30caf08d1023540695a49ca22204c337c1aab495316b05490e1520fec591ab49e614614643837e25ad6c6837d6b1690409beb5b3a2d6ad93618b5a4152439575acf330cef)
(pk 7 9 0x798579867786f8bb95e5585dc33e4397742caf15316b254ef7d412e30c10eb4952778619be17b1695dd392bdb30b582b426ca95acc337c2a64d8f30810d3912518a9854b660a31dc9526cc33bc3542f50b0205774e4ab0b4a8e15a30256d9f5dcc32bd9d))))
(br 106
(pk 7 11 0x2f2a38ddad616e0c7ad63595eb4837d170af0af5ccb717351c2ac55c6185b9c25f8c695e14945cdf5ad13079ad205eabaa3b3e0674955759f2fc5740ab23d5d5ec1862ad4716e5a4e12bd770704e1837def6959d1c104a8af42d955cc061384af057b4ae0aee2e6675795740579d22f5b35dc6fc6fd570bd63d6b6342ae31ece8da12a37c2e6618255573ccef2240bf5cdb509517a15e2f5c1674e15a559)
(br 98
(pk 7 12 0x51d692ae33e27288aee1794e456442c1fcf362d690f30f22163cdc11f2c08799c10f30d25483bc8504b2bcf9654b102eed999f3cc8f025b1e0771811811ad7763ce92bcab1390c5843b2e9c8d22d215d1b59d0bdad240823c81040ab63284683169caae408d611e14621c6f87991e238be8e0ab29c8d2ca9420d21391523597e08f1ac5ac7737d111472ee0c09d2bbaf622e5dd392bcc3)
(br 74
(br 210
(br 231
(pk 6 8 0xab0af30c15e5ba16b98ce98b062d5902d97a5b97e1c20ab5cd9163d6902b662ce12bd9d1a90bf5657357577)
(pk 7 11 0x708c23bdd70bb97eb48bd96b15915967d772bc5ed4917733e0b0ab2619deb98384bd0af2ac3bc2ee322b490ea38b73e41d2b996b1470778af1855928c3bc6bcaf5a4c36040f321c559c22f41e65087095e858204a10779465e81242048f6bc1d22588167caf30c055b1e57ad62d60558a23094605164595604f978445c858675772fc56c51d6963dab))
(pk 7 10 0x63417b5a58f1ad366c0b220b9a8e204c30bf3859d17315b2d6d98cf80ee559c21562dcf963d7b2bc5f467d7705f9e617e2165790e708479920b495ec796ed58a480b7375a917b5255d5dc31e15e8596e31e5585f8bb9472bcc35cc2dc5585f83cc5dde56b58f1470f3156c7b3a508c7aae16e2fc1f25b819174c6b384ab63caf5a5cf))
(pk 7 11 0x3cca9859a1621657837cab16e8b8778b33243842d622e788598ef325810ef15ad6962302a98cf8324f12cd77524362648f30c91e61e65ed397045ec5ec2bd770ab5cd696b45cc3cdad2a617e0a12acaf5dd5d2043742ad8119d0af6d46d4ab6f45dc15ebb84d9c2b49020224dd2bd8f2dcf9)))))
(br 87
(br 213
(pk 6 9 0x5183d90b18a7484a8a304190e0d11a47b42ce101ecdd5dc2f6d7a2e0409360598c51ed772fce142cc70c50f603d9af26caeaf656d170c50e10c51a4a33fcdf)
(br 222
(br 122
(pk 6 9 0x37219211646861a16b48b48559692b64d8c537c17ac0855c1f2d8b3a46853056cc3325815ac3166a81547b0bd234c308597a3e59d19d14c51c7f5a4ef)
(br 106
(pk 5 8 0xe130c21c15d5e5591a50b55c0dcad67c8f22842dc3843bc7923462cbb8bf97951cac942ae8778e15a59d)
(pk 7 10 0x142ce98e19d23427c2fcab384df07ca160531ec5eca32167f9de1be2d621632ab5ab277855d0b1be2b655ce14e467417f66d9d15965549604a51b9029581694791392341464f88b8ff07d0a13fc6930cdf0a315742c2d660dc72b66185ec7c83cabace851850986c09fe7786187f0a31a42f29c8ceb4a19d32a34ad24685755b15b03daee4089c8348b5ab6c0830d6b1591ed9d5759528419407b204bf30cab384c5)))
(br 231
(br 180
(pk 7 11 0x8931ebf80ff1acc3216ce98f5ec1fe35aa381c96b59d3fd8f5cc3fc1de7fa8e0f61de1c23bc7b1f27fb1ebdb2a1fe1dea3811218a708f67fb1eac83bc16e77b2a8583fc16e61a16bdb661f2c7b1619734a18a0c530db3061b2e0b12ac2fcc36757b6b4dd0c50b705b8da902d99732acc70568b71ac12a359aa0eab6aac8628409d5675b32fcc338577)
(pk 7 11 0x3aaacaee2b6bcb3e0a16457b0bd9fe0ab3a412a74a16ac9576345fc3fd7b0ef0cf98a7fae617b51d9b0a4a8e3361baf0af61de3967fae6ca85581acb704ab3a62986029d9d3147b0ac9562dcc70c92b228e34a2fd59674c33840709fe3925b83845bbc2ceb52d28a485b85b8f6709aa0e16941a508d1e4ff2fd9d314e95dd5d))
(br 122
(pk 6 9 0x63419f3bd736045dcbd863d7b18f3bd8156c19d5ccef17742c5f414730db30156619fed9b5e45819d655ad3bd8f5ed69)
(br 106
(pk 5 7 0x3bc2dc27cdf0b75dd7b03c8654a3b3a2494232a63c5dd9d5a4e1)
(br 98
(pk 7 11 0x2faac97b07059b5fc2f66e8d8b161c212a694e95dd9d574316c78bd8df3160dd5ec3758b2eedab3a18f6cc186e38708d69dec7af6caad201764e8f6bd9ba1de1f26e9621560f63bc6faf631e705391e426c30cab04a9866e9c20e12ac3e4585ad6cc6e467cd9b3abd863d7d1ba0b13bc186349be2b22b2ae9c250b82ca8bf8519f235ab0817e4e9561ba376274e156dc169581)
(br 82
(pk 7 9 0x858bbaf62162ee5857b0509de173584a96558d0c30c3372bd8d988707b0328f6859de54b020dd344674bbb2221633e1d2859feb08bbab229256c3a56117f11175458549674051baa619de1c75dce125428c3a4b70519c2a481647b2a4dd605a5)
(pk 7 10 0xc68d7ad2032234b02619de0c716b6758116b5a4e16cc1d2b98b4b16055b02748749ad18f5a4e16440a1604ff06e96e748ef17731e0399865197e70b3abd80ceafe7c8a25b8584ab1111111244445dc204471248330c2047c85ecb59bb5fcc32dce90b59861865b80e66189618f56c5128c0ddb52bf946ae9c21612b25e8c59735740b721cc30a327d813bda5))))))))
(br 78
(br 213
(br 202
(pk 6 9 0x4b8ad9fe06b57311a7f96e7588998e1e218b2148888898ad2860cff5ec3c43fca10e94450b2fc18a2cc8993e2ba8b8b495b3fcdf)
(pk 7 11 0xeb0385bf604dd2dc604675693fc38489aae1be1be1beb497e16e3846b481375111693520e15e4ad05faee16e37d136742c25dd8d17715744d69794d50c0ab6302b085b82f5770b71be89b3a6a85843cc574c09fe3f8758ae9fe4b96e22621619d3846b5cf5dc5dc9f5fcc709f05193e5b879a165f92a2ee08896e2164fa26ce8bb85dc9f376ce8285c156d8111111160561315a5))
(br 222
(pk 7 11 0x1e2a4af21f21e2a48aa2d21020616054932437ca1384197316ae8709f2b4876a9227252460456569574a16743025e8b0a9215952417f605496959d294159284564f1038577565692f433a6356b0e15e42f4564691132b2cead2ab9aa1562725a45a5a52041a45645f4acb82aeb020ef5a4302b5aba08d3e579056d815f45a4574a10f31fcadb4ae0aae08d30c748bb9570a10bf37d6920411a05b384ab5a4d1444c5)
(br 202
(pk 7 14 0x2a619d254255d50bbba60ef32ef48bdbf6ce8bd83cde51c2c8af2d686e13d691c10d2b8612aea81fcc519d255ad5a43bc1da5faeeae82fcb70ef51c3bd0b011ad28559bad8aba33ab49fe42ae61592c2c680bf2adad5cc3fd7b0f15dd5d5242e6ac86b5772f61fe70818ad6af66fad288817e798186b99de858ae63d57)
(pk 7 10 0x7fae6ae861af231e6b41576cd130ff2aeacb3ab48b48385792b478428e50aba0aca165f8ef3c45dc5dc5e96e31e385595a59d1491572eec68c786f9c2b4bca6a828ecdaba1591593fd5d18f1fec6ae62226745640b7224bf03b470b62429feb9ababb81fd471470ff63d590bf2161913e58f62c444c7837470a221c2c7b663161861fe70bea2b26459d5cd775a5a5))))
(br 69
(br 213
(pk 5 8 0xe90dd2ddad5ec67c585b342c798d98bf84f8ae9733c50b44cc70a98f33142fe798ff2dceb)
(br 98
(pk 6 9 0xf30c314a06930ceb6043a476a221da0c370430c768f35f4372c0af2ac87987998675aae1c160462c30ceb0f30a130cef5a4f5)
(pk 7 11 0x5b8eb06b48116b524ff3bc1de142c08376bdad678a921496045642fec0a92ceb4a03c4bd5ad8d031ca49e2899615ec1b3272366bea16bcaaeda94a0c7b1a574b097a55c17a2baabaf2ac9aa13e33e20cc304f9864687f87faf63661aa618a15fc3fd6b42c30cce97d0c7aae17628e61af6b485685d8ab986508618c76456b3bcf5)))
(pk 7 9 0xe12fd770d516e17e2feaba16898ae9be4d86284a9c22ee04f5dcbf31c0a562c9f22614a7f9be598d285dc18569695110c51a51a518a3faee1023142849504a912399c25f834a708e60e116ebf8a48585a5444bf5dcc73cc6343cd5704685f8f67084296e15723460577295a50c73d41e6ab8438b70b72545ccff1e6b481ec529423d581314eb)))))))
(br 120
(br 122
(br 180
(br 94
(pk 6 9 0x3fcc362c1223f85991a26d6d0a1b1606923448adade811a4b9feb18284ef0ff6741963ad470bb3fc32c1fe5d9de859062162167f92e9f825ce795628e30c0d2619427785090b4fcd3)
(pk 7 10 0xc30b317b42c2ecff4fc17b4fd590779aa15661a8e15618618677b727f9160d54fc30c3bcac9aa458156a39aa30c04123456af2649a6192112324c716b10b4fcef0216449aa30d6b0c3156649a6e08da1761732ed3f0469fe34cab0d6827d7f08b3fdc11a412e7f8d307b0ab0a31a57f22c8d30cd1))
(br 185
(pk 7 12 0x7f8d31811b10779026057d55c67c22e77995605590d3067cef46d8d0ff1861a65fcbd6056b6740ff14dc10ff31cac96d1812b25b4302648ff13f5adc11b41a655834cd52443bca1962a48858382564696742eca127e778598309426997a17a1de61858c63d95704069b3e56931166e0b22d8902e48654ef18a17d27c7f82ecff17b18a22e3fcef27d1b0c334d9d08b8ff46c186cfb9e0ff63d7b5e55b)
(br 205
(pk 6 10 0xeb04d90b27c302bf9162169f98e15b27c2f60ab2059f5b4292a3ad628e5fc5f55b6ac8b08d15615633ebd84598a4fa366189f8bd023c8929c1fd5332419f2342dabb9924795617a8586482057726c26cef30cd3)
(br 190
(pk 7 11 0x1a2bd8c783fd8f5ed5b0419deb5842d570c0ada55d4918118f18f5ed5b22dab0234ab30c0ab30d9f0cf986bd93e1430c502ac3d23c8d344c33fc33edf9de8d85dcc304684b986689feb1817a55aee42c17a34428c575dc51cef30cd3)
(br 94
(pk 6 9 0x13f0b1b7a11b2ac794695ec8d05b48b2cd0b0c318f25ceb07f9062ae5ec971c310b25d3f3bc54c5581165088123cc316b42cd3)
(pk 7 11 0x17716d51cc3098b020ad605791636c4c9034cef30c5ec0d330c2ee698f256b022c6308b1830cef5adb1325c10deada1861567fab61fe1fe61ac61fe1fe1feb1869aae61902878c5dc610c72eecaaf6b586998f0b30ff30c6158dbd0c70d31b35e418669aeeab85dcc31feb1b62e090216605d22425c8d2ec42c46c6991a5582d6ce9021de11e698d20a34e45ec695b456c2b25188f1a48d30cd1))))))
(br 106
(br 180
(pk 6 8 0x192638ce9422da16d3bd4732c5b4d29b509fad6e0834aae3682b2ceba62f22b41a6898d2869ae6acb3a508a3834d475dcac996ae8ac8d5a8e2da79411e4db6a028b18b6a8e1de2eeb6ab26584fcceab20c251d6d27cbd)
(br 185
(pk 7 10 0x19d069ad61da1a6b5aee1dab1b1a21634c34cbb87783bc6175d5967476aba15b55c3b58d077b3a156648ed575d51b1076b1aa482fcd315942c77abaca835a2c6c6b42e082d6558ed635b505dd6b70413e33ebbad6ae8aeab2ce82fc558acb7226265b5a2f45ac51c50d3f2ad495b5a5)
(pk 7 11 0x6745b45dc4fabaab85dcd317f0bf5dc34d8d2da44846cef27c67c44c34d775742ac3bc6993f6555911b33a16b704855b57b52456417eb682fe89b3a5b411e5b4538d20ab26c916d56b023cab18646ab2bd84582848b26c46cef27cbd)))
(br 98
(br 101
(pk 7 10 0x15908b1e6a3851cc35cc1de618558bb89f159022956b6a7e79877986b4819f27ced4e430d791791771de1e6c7b62be84fcb18b693ee1869863d795b4f30ef30d697048104fc27d812acf308b1de6183624093e2d65dd733b55d)
(br 80
(pk 6 9 0xbcab20ab3fcacae618f1b3605795a431eb485cd397048117b0ba3b4765690ecae6ac813ead861ae615b30c27c5d5f413f66c5d3b5817055d008d5cdd167456432eac902b4aba16b57440856c9f09f11581705a5)
(pk 7 11 0x13e7f8ed07fadada8b110b1693fc1569c9da4082fd0b11b16618e204ab3fdad06956d3b4d104f9e613e6188b81fcd317e798698beab613a11e4f8d26190205fa7e4f8b69da13e1a6b48d2688698ad9862b27680bf5cd9d30c05f9863cd9d62db505a42fd73674be9863b53902059573c9f91b27c6957557)))
(br 82
(br 210
(br 164
(pk 6 10 0x1fe3f95b27c56cc316d15b6ac2866e89b46c286b68ad8ab8bd9572fe3fadad5826d9d1ba8db7ebe8778da86049d5b4c906391617b5653f3cc13a5184d95b6ac3751b30d9b)
(pk 7 10 0x2da22423477b2209f5b4c88b6991225733441deac8c0b3a1735642459d1430813b4214d15b57b077ab206d284acb3a04d8c2ce84891e07f2144d966b693e0c206127c8504dac610b4fc50c31d0b58db50345432042eec584fcab50c615b611030c9b58c2169f83b5430c742d636d408511e2f8e927442d3f675e9644bd))
(pk 7 10 0x8d8aa2d6cd858db90c36f48d2da1bf46c1813acc9186cd83a5c95ccef52421611ac69a208db1a68aae16d5ec65433ea1ada1863cc8dab2be8ab9731730a18f2bb83cd5966c391632b246b1aa48cd8bb831d915fc2faa4ab218e2ee8d861877a36cdadabd8c7831d0b31ec8ac60d20d28d84390b09f0c742c8b09b0693bd1b0e58d2f5b5))
(pk 7 12 0x15b1694fc2fc59ae627e7982169f942558c59921de1a534cf30591a5284cb06756d0a33bcff5cc1395b57317727e056af6deab61dab184d8165bd069aee509e665822e6987fac6d881da59adad2ae61630d36c4c909f8bf34cf355d91704810ef07f2b617e559fe1c156cc91da1a605f9d67785591734cc904e9367689f85ed3f34cf366d49)))))
(br 180
(br 110
(br 98
(br 218
(pk 7 10 0xb998b13e19532cf911a13f1cc950f09f20af7855d5ac1a41c2b595923429c4fccb03496e0cb2dc33abb9e64695e7c82fcb70e155c5dc61822d732dcaf25479022c692bc2bc3e59d0bf0ff4fc1567f95e3493e54827c559161863842fc62d3f27d570b72c62da4f8df163042d9d6b43065bac6bfa7e6585fc6983fd594fdad44481)
(br 202
(pk 7 11 0x408444816b415e5f94717328e17ebbb5ab083fd0b3760bba224087984fb1e5083cc8115654bd20af0ff1c963d7344cf905098f02056d7853f5ec26c408d30f31d305917e6194728caf5dc6c410a579c218f2bc63dc96e413ec784fc95724815cdad1e11772aec58ac8cbad608b17e708ff205735759d)
(br 210
(pk 7 11 0x5b8815846042bc3668997727e65b3a7c830c6748d1e4548ce82b29fb3a65902e086585cc55c6b577204e173c1771fdc158db11731731fc2041642848d1024e95615213e2ac4fccb22240ada31651c2ee6e5cf0a3936d5a2627e39e4aab2cebd20951e4316ab84f8ab5ccb09022ee27eb589fab25083859b2ee13f62d596755d)
(pk 7 12 0x63c6ac6fc77d8f6057f15709f15d0b71e4850e115216b5fcc7861b760d2c19f257b02c58df98b5840ff605c10b999b0b9842b82dfb1e40b5ab6812a18b5ccf92dc254c31e4548d695918f62c5642169fada6585b49f17f31c14a22408b587fb1e51c30c409110bda8e1f27f95ee7862d5714709f3866b445902bfb562b23021624d8858ff18e40b5a9f8fa13f3fc13e618e155c28e27eb5b02658254c3159205f15759d))))
(br 122
(br 161
(pk 6 9 0x1bf2c60ff30c2bcf32e6d6837c4f84f916618d31831836b43fc6ecb6b7ebd95ea3830c12a61af65781925482792a579e6bb8306579e61927f87984a96d1976045b59572426c62c5edaf5ad9d27d3f)
(br 80
(pk 6 7 0x6e59d13f38285834cab0349862a822cc31ad3cc8d0b5bd22d634227ed691acab224a831cff1561e60af34cab23475420d9108d09f31d7b324a9)
(pk 7 11 0x16342c5ec859162c62c6458b1af6bf8c7861a161521595ecab5cdc10c09361b322c3fcbd95e898ab863d955ec85ae608d1525586f98616b4fd0b04f8ff4fc3c24fcdf0f934d8f5ec30c85863d955ed731c91e92a46845edb53444dada35b3a09737c30d0b0df17f2ee61af6055b1e6f8c30eb1773fc38ac793f3456d216010a7c95ec79561be619a63585dcff1775ec85827c5486edd50df2a5b95ec13e61a16e08ea8754d12256d1658b)))
(br 74
(br 202
(pk 7 11 0x30ce10af1d617b2bc3ad3f1ad8b09f90a0692bc17b3cc814fd1150c15ea18578bf5dc5cd3f5842bc2163cdad4fc2142bc1a62bd77794f36bc32415e366385576bc5dd8f7a4186ab81ad8f1a55acaf3e58b026dad2bc42c42c8b1830d793ec09e69fa86c882ba4085ac690c30ab63c5cd5d204e127c274bf014763d7b64473d593cc0852ac5dcc31ac061225771771ac9b0c7bc2b59c25783cceb4fd9d)
(pk 7 13 0x2bc4457f09fa2218657b6610a3eb1610a2ee7a51150c6044fd430575115fd1358415e618619f20d5bd28885b8e7bd218f2dc558f33e4851ac1ad4fd111812bd4305dc27d8b73c62dab7a4a164403b95d3cd772bc13e428708564794449b0c79c23d2bb80bf6cd77316f4ab24085f9a619b62c1f2c58c8aee4d8acb7257b9e35e04f8b7186bf8578fa8993617e5dc816ac3cc575594fd9d))
(pk 7 11 0x33a2ad7b74d912da2da0b77a59d5cc0c799d2acec8ceae6c89420bb9fe3d8a388b5cd4320427e0fab9b1613f62d610799421fe2d6d89c21775cc1c250b2e2e6bd902ceaba0ff6d42e6c581b56453f7956b1a413f2dd7307095ac5943204f9))))
(br 105
(br 159
(br 133
(pk 6 9 0x6d4873361c214e25db307a84a9c2ac837c70b6ad990ec582dc18a79b7e578dfb16bd8564c0b5e15970caf050b22d985885386a90e7a8ab9c2c5ad63be0f5644a119531563)
(pk 7 11 0x2b4812146a862c871591a510ec5b1e70831e538d2943254f90bcb1e6a96e1d618f1ac63ccb95e31e0b11acaf384ab0df96d0a10c55b5976cc195605b366c6056b075b2e322c096d5cc8751c0c521db30b6b6616d6cdc363c2ea654a166c10218c2dac785b58f6ec1b23c55811ec789e15615657bae4d83d463c2147a93650b2237e18f37e4d98ab6b66bd8644a906cd91234f917903e5af2547ab22c086dd9b1c1645595acf3))
(br 199
(br 85
(br 111
(pk 5 7 0xd5784704f0b1616d21c3d46f57562c05f23cad08121db354c2041423596226d47)
(pk 7 11 0x2346455308105d4815dc6b0d50c50d2b224a862cc50dd776dca10174c95dc254ad03257b5dc89a8e0950648badcaee2d6568d9a8e064af6192dcaee2d6568bda8e1bb6e25cf50438254b6aeaf0aee25c1d35dca351c3543542e621c452545894214217773cd28bb862d7773c2e6bbb4ac892a04a8f24d9aa359c21f23544b84e5cf2d6b980a11acd5115473d4af))
(br 121
(br 206
(pk 7 9 0xad354611021ea314f908f2ae3d4d1062d7b2842bcca98a14212a654af35415228e4e4af234f57845ecbb8695592195dd8b0952ee11ea38d683146a95e589dedc85ecc595e05195e5884e4d811aab8c5aeed282bdad0af2b26285dc8d1530af3e58b25595205cf)
(pk 6 10 0xe0862ada38218ab68a60a955c1eadb9571ac0af5dc8f0bab220f56455762c0eab36acaae5ddb90af16d1ad3159517718a35ab6aea408d2d98578ac8bb828d95235d32842ee34af49421a5565b362c95))
(pk 7 11 0x1b31d50f9645bd1972da1c21915b4deb36ce87a9590b6b36ba86a88f0478c6205fb5ddb31a40f970c3248f644950ef06ab6ef08102b687786abc2ce8c21520e165437d75205b31a41de19247b224aaa61b32c46a862d571ac12ad6ab21f205e56d6cc1a2dc9ad1a4b15d43e4d537d171b30d99532048f09509535435407ec58354ad18b2556b1acaf384b7)))
(br 187
(br 95
(pk 7 10 0xd996e1110812848f30c03488e30840840b2a5092a0d20a16dc578692f42e610ece8c228495354e11110af366ce8ceada050b0255c9564465444412a508254a11fc876dc366c58ba830c872559155c1d56cd8b1910a9302d98d59b32f6ce91e57b5e040b3618ac5ab219119166c20428428c6930d8b5655702a5b934418b7d47f19117b62d75023c6930cc52051173cf3)
(pk 7 12 0x2f6c599119733a6cc32e674c575c50c5ed9513909b2d6479eac8826c3149cb66c583f8ac98a18a33a5e4284611ddd702d8ee1592542d82da7212a0218d24a881285db11c872ac644204c30c32b2ce84e412a3d4471845b21c8f6bcf3))
(br 163
(pk 7 10 0x5642ea6fcdf6cc386579e62fa1de0895d5d56ccc31750cab46c8b363021c289ad61c3156428e10c319504ab22df9c25f85086fc7f16b70c8709504ab9e12adbb22619deb9823cf30ab37c3ccc88798559bee7b661bf03bb9eb99de39e1a43d423ca36acdf30c336618479b33cc1862da10a7a956ba9be1735646cc315975b432a3d5b3645bf2bd7b)
(br 171
(pk 7 11 0x645bf3843d41b5755af5d4df0c90c51915d48106f9120e106937daf21c1c13d591191565bf5acc304a90a028487215c33843543548506186286b21dc316d5d4b137d0b19b3163362d6e1825b16439bf0382d9b3662c2543555975daf0ca942df97e066daf1fca10d62b22b218ab6b3615e0ac92e348aec5bae779e631607f62cdf84dab25f8ae8f90c5baa6bc2da588c377d7511306d224d537c2b40a9b66bab16359593bd17)
(pk 4 6 0x21d430953bc284102b1b8635436a30d115d4df))))))
(br 95
(br 112
(br 98
(pk 7 12 0x214204a117f0e0902c7863cd144421c29c518d2ab8c7889a8e2a630d576ac8b0c3034577216b990a285631ad1471ad444690b9aba31668862c8142c204b9b5a428559792853f0348ab2142149502847b04c9b01e62cd5d1a4ad5ac2da2d83d98606749b1245cc2ac4ab6a42afe30c19d63c9b0ff0ca508f60981e65089211a0453cca11ec33abf8f31564285e1e61a4ad204af)
(pk 7 10 0x85a7e67451c5794213f6d41ac2eee795ece8bb8c1a7e13f1fca10af2ee1e69f8d6d690213f4442b4af03c8c24fc27e318612f457b4a1ab7942eed5b3a57410a5784fc7b07b22c4fc570a3a7e10ab594ec8b2a5092a0ef63c2f663c9f9160b3184af51c67427e2289f3cc5dc9f9561560af6755d0ab2f547044b6a2c64a8156b9b6a1592bd9d57427e4f8459565ead61c8658bd2dcd5))
(br 119
(pk 7 11 0x75426c5b4592f450854c6d4bd62c7f16d1730b74fd9d0b99bd63c3cd3f2042aec5850b3aae82a6648abaf2b6aea4282f4c31a533aac86184fda513f0c765591564a125417a4485e8d219d2840af3cc2557555c9fb16ac9aa10b2dc1fe5083d95e2b2689e612a17b51c51c952bc19d3fcaf06f5ad0a31e6bd95ea3822c9f55c6930cc5)
(br 117
(pk 6 9 0x6504e8fe4285d5770b9aee428234b32f42ee25c8513a4fc9f2541427984e8ac839b4a509866286285e9790f451c1775e54732435abf832c795dca996e0204855dcbf93a32cf31fd6d)
(pk 7 12 0x10207330c0b225451205a5444c5062ab29f8d9834ada31e75ccb017762cc5254644b6827c651776d41a4c362ca910c5e4694bcada4ea22ba85785795926c5650b0af03095e36ada6a8e78af10b4fc0cda8e88adaba85b49b16d2042da548b6b5a2aea9aea64826d5705e57f20428eea9523285654704090e55c585471a4c530c2bc674b69661172bc15657ada4d90b354df))))
(br 74
(pk 6 8 0x1570ba93e7a879830dab27c1f53f06193e2d63cd3f654e105dc9f06193ec5afe4fceb1571432b2b98154f50bd97a3e8d6ab26557507d4fcef)
(br 85
(pk 5 7 0x31caf26c369ea36a31e409c21523843842a47d0a3936b695e2bac08ae81b56d16d2a575444df)
(br 63
(pk 7 11 0x37c7787d0df2e6b68811af15962d5d0a395766c19b62cb9ada176329de09f5fc5b45fc1362a64fada3e97a0ca54a22336b99d6ba83d851d79166b685b5474fc3ac2a85ccff1e69f89f82857f2f6578eb0b9b7e45cbb6e428ebd84fd815fc2bc27ca9aea548a39532f49b3bcf5)
(pk 7 11 0x37c0e15dcff0811aa6fac62ba2867a877877ae619750c6d2ba6a95e0ff3ac1de32a5dca9645d317750d750df0af3cc1bf3ccaf0df55c3fc6f9022ae779061fe11726cdf01e6bcadaba9de3543bc023ca92c4ef2bcf31fe7a92e22e11e142444df30c06a9be61936638204f30a91de3542a4f530caf0549360fa7580892bcf33bcf50f5354970f5b3)))))))
(br 185
(br 105
(br 119
(pk 5 8 0x1f21625ad750b10873142f46045ad752c55945c16203bb4e518ba962aca2e15a12a5197551cc3)
(br 159
(pk 6 8 0xd5384578df97562c16d67c604d292a31a694d5384ab0eb0eb5b42eac58c5ad614e19766ceb088ad6c590e195384ab60547)
(br 95
(pk 6 8 0x5dcc30d795b1771472723498a618142ae8d215e62d7b354e90690b72042dc2164294208142c204a316ed292a0b75dc2dd8d354e1)
(br 87
(br 122
(pk 5 7 0x3e41aa42aea0f95d43554718d0b59f2c0aee558b58850cb1aa1aad4aee8586e856a8e2d6146c09395dcc3)
(br 116
(pk 7 11 0x6342344180a6284872cce1354272408b59f2077234234569026198a1ba56415930cdd55c655470b5b1a34ac085b8ca8acb4ad4ababb815930cdd55c604605595dc1c21c2cbb02a3b5e22e15d18430d815641c2aead6cf8c682b23b9560f900f9185c97ed636558d2dcdd63c95)
(pk 6 10 0x12cab1773165bb4a4a830d472726282dcdd0509561848115d15d204214375a96bc5dd9f0b5b1ac7862c7c9562b28582057714730ca318b2622626196ed292a12a16ebb8654675a55ad8d354e1)))
(pk 0 0 0x0)))))
(br 110
(br 156
(pk 5 6 0x186ce8e105b95e748c787ca2e15d30c56454a2eda98a11130cf5)
(br 192
(br 122
(pk 5 7 0x3fcc58b21fe13e6bc759925481fd6342c18e7f93f2d61d60952bcc367d43)
(br 202
(br 98
(pk 6 9 0x1521af50c692b62364fc27ea1ad60c350ccb832ca90579867093a1fe75b3e0af2542f6578d274b3a3a633e2c6bfb9210a1565497e067def7256b05fcb73e51722c5dc3857f0e1afeb182dcaf0a93fd1b56dc1)
(pk 7 11 0xc73841fe5acb719f0b71fe8d9c2ce802b93e658b598e2c9c2508cf875916a18bd94304f8eb74c186459d227e3560a13fda772543524a50c31616bc1865785dcc73fce917f2dc6bc0af0d2f89c27482a4a16443a467ca915d23670b3acb86187f9913a43fcadb3abd8a38f9061b363d22c6e4aee52851ccf9864fc8b50c95))
(br 210
(pk 7 11 0x384b72221c2b685b85b861ab63c9f22a467c6445acc187457f67d9d7a41d2ada925283c8b18ff06b57f2dc2bcab0e91567faee3622d67093e638528b70bf96e1c22dc7a5773fc7b19f09f90a7084fc3b8fa5b93e758248bf96e0c60d61f45128c35abf8645b13fd630ff0a13141ece10f4a223523a4af2ddab30c95)
(pk 6 9 0x1c10df946a38ce863b36bf842d7f02c8bd95e748b6b3edf8618d698351d8b6ac45c45caf1fe8d8a3832ce127c62cb584a95d60cb70af3fd3f))))
(br 174
(br 98
(br 202
(pk 6 10 0x11a708b59592841c2578254690c32044f8428509027085787496e2843fc4fc9f204316a5c905b90a0bf2dd9d16b1bf2dc6902ac952741c24297e3fc816c42aca9)
(pk 7 10 0x12a3c86a4cb20442c6a57f1a41fe0ff6b5c96a4acb3a12a16e58c810951593360bf2059f0af27c67cd792ae48d20af5dc5acc18b5b3e15ebbb620e11e559675b507fb821fe205a91e105789f385a92842dc2dcff1962fe1fe2487f8b71e4855840af13e708bb9024e84fd8b1a917f5ad772dc13a5587905b92a2a4af3fc67d59675a5))
(br 202
(pk 7 11 0xff0b71c28d82dc64b823e83ace1075827e4f89f9566389270b8216e0af284e1675c91ad15639ece8708ab0b70af3859d1ac32413a4f9c23eb621d60362429566385698670b5e09f2dc42c35abd9022a4ff061aae0c30ff2a47b114342e485b8ff0ff73db1214e16742bc4fceb13f0e79636c4850c30c35acaf3fd8b0e116e3c20ad30c352e496eb19fe1fe32e22ebd96e0bbb525585b86a4b7184c3384af3a495)
(pk 6 10 0x1867f8850ff2b627e6c59f2b22d65fda916b1b167c715a92b23eb3a16e0d67f8d590a1fe4fc458d88b288b1615967428c3c9863aca10b70b196e16e6182ba227f93f05fcb730c0ee3c82dda91848d2bce9)))
(br 122
(pk 4 7 0x27d0b085a220a110b0a3234953fcc358c4fd6b)
(br 82
(pk 7 10 0x186bd8c8a86308316c8af66882f657b3a50ca90579433442bca91430b19428583d250bc23d2c8aee4a8b08784c88c2f48b082bc6b784d104fde95acb0952ce828c5dca195216330d49185c96941d2d48708a12c23083a4a1b92a4857833eec9c9525432a595)
(pk 7 11 0xd68d895602ac249c2a4942e480449fe645772fe5b9861fe1fe0309d25796ed491a2ee09f31c27cc312c5ac074b52bb98619d1f485144b719d07b3a45f8468bb8f613e72d613acff38418e1a92bcb5986258df93f13f31ea182fe6195e7496e1432bc62da90af17b23417e4686382fd9f2a47b3856313f584ff65495))))))
(br 186
(pk 7 11 0x29215e10a7696e15d5fcef05f952077254b7057b2e2ba65c950c715ea19d212a152509da0c70431ec9515e2babf85e55b0ab98e4a8ee77857857a862da7684a97f3bcd57d42fe758748768af30d4305f9860ed5b4619d65481ec578d398e619decd872463834e7f98e3542bc4a9865b9d228e0fe27c5f8d286193e4a96e7585b8530951810d38f6bf9fe5d81a72857f56cc33bdad)
(br 192
(pk 7 10 0x15b07fac629227ebf8fa051b52ea9da3461a97557713f0bf849585ad1f6152540e11f5c103bd1b70c27e758759de3ea921de568708a90ef1c25694a1972eee984fca550c14aa1ac20b713f33ea19d627e0c3695af0ff27ea19c20bb9feb19d2a492aca8286bb850d7727cc702a4c758cc30619527586185da7e0ff2ed1b3bcf5)
(pk 7 12 0xed1667583e8ad3841f43fceb3bc30c6c4a48d4bc2708778429fe1772dc778b616627e4f831ca130dc365c10a8baf61d23842fe5dceb17f27e748ef7643a6e4b522c21d60f270a622c2e98585771de4fce98543a43a4c30b93a68d8186708e95dd636d5a525410a15e7496e3bcd5)))))
(br 105
(br 186
(br 119
(pk 5 6 0x18aab9e622e2c4f90a38c5aae56ca306bcaf51c64557654c3)
(br 111
(pk 5 6 0xb58b59f242cab0548f951c7550b2c43aa438645630c8b66aba2e1620f5284ab51cc3)
(pk 7 13 0x6a4a13226185bb1e19144428eb58a38cd98b55d590f90a918a0aeba6ea8a4bae5588a1562ba322ca92a61aee57860577088af6286bbab20c8aee888d48eeb22c0ad60af62d5767c1912bc15ed9b16bb81af2bd495dd5963cf30c31d542c1e67ca8e17a17b32a4a9861a255aee1e60a3254c310e1a21a2b59562ae2ae7c8254c303c97255830d490ab222c8b66bb91ecf83ccf914332255c2ac2acf92bd7763cf5)))
(br 122
(pk 7 10 0x799115ac3cc6cc88986acb3e47808f6bd9130c4446a4d10ab67d6b04a8bd7842f5c9564af5dc2f215ec89e61772243c6795c16443bc2a4df1a47243bc4b254c355c33e5487c90b2f442c565772ac33e4486f87056b2bdbf0adb7a4385e8950b5b220f3645af16b1115659f2bd7719f08923c2d654b2a6ad4730d81)
(br 98
(pk 6 10 0x62d6307996232e25437c4ab6e61aae19d3e43e4564c37a43e428412c444a9142bd986d286a4b0b3e05859f2a4c3695b106180babbac2cf9520b112cf965581055c8d3cc17b12c791420954e55730d5d)
(pk 7 10 0x27223c23c708d215235eae856dc906197e8db02a485f8ef077986478ad8cfaba19130c5dd8f784f328404496ec7af63bc11a33a408dc942302a1aee6acf30ad98b5ec302204a328442cb30bbb1e186c0a867095e29219f5dcb1b1e1e61467094955c58433e61a9222e11e6182fce16ad575743cc16355dbb0d7ac2675590caad617ab0847a36cf98618f2bc22eabb7611e28e5ade167cf9605a5))))
(br 177
(pk 6 9 0x1fe3021c10e0b027ab22d781f27fb1ea190606596e7c85b85b8c53fc2fe27850cdf67d1730c05494a8baae8592e2160ff09530caf314bf)
(br 141
(pk 7 10 0x2ac0f52ad776fc18a5b8314e10ad98a7c956658518cd90617b51cbb95604a98adc8384558f6b5b5e1162c2518708b6a864185ad8d1812da51956cf9860af38430c57b160a530c30caf314bf07c95d51c316cf8b58ad9867aa2e6f804195e549566f818a3d95e5f8ad850cb592a18aaea8e618ad8a18c530cf90cf9af20c1463b85195e35e0c2899b931cab5dcff)
(br 213
(pk 7 10 0xd10f9315570d7b16352cf96163462c6957707aa92b686187faee1c133662b1eadb021a96bc5ed8b0bb8bb8f6d78b09a962da51973822842ee7986192e65862dc119702bc4b1e42fc8130c0f32bc5b0952fce16a5573155d)
(pk 7 12 0xb58ce8aeb16bd833eceb02a187c8284e127c67c8d0f90890393849f1112359b0bbb1619f5854312403b956709860aeb167093e2c25748d28c3e42eec5bae5bb4a0bbb3ec08604635773fc2d65dda51658b149149384a129450c50cad8184a95b5813d433a5842c4349520cdb1ead82eed297b67d613e581177574c5)))))))))
(br 120
(br 122
(br 137
(br 105
(pk 6 10 0x39c648322ab96b6cc6497a2da157204322abad66193615639c6490a0c96cc2d22da64aee37e5b56b2ac1843145eb920c52cc55ca917ace8735772ace763c55c1bca915706595216d17d58c692cd8f39cdf)
(br 177
(pk 7 10 0x2d22d21ad5a56d0ff3621feb4bd6428bd84b8cb42d8d00e6539ce628b49aa18a1621b418f6b5693548b21437c17a509520509ba7f86a91e85b1a1be1927386e8589be18eb986f8ff2f642d7f2845cc3fc5cd9f7ac704c28bfb7abe98a29b920df6442fa39cdf03457d2ecff3155b)
(pk 7 11 0x17d073af2cb8b99911b35e46357d42c3fc6382724b9be618c08c298acb80a15f5d530d7b56c282ce8cdaf20c2b22c09d51496f431c0df30d57302ce8bedf82f6a4b7abeada17d061b7eb9b0218e5cc0cb2157f51d690604ff31c302bf986ad87382ecff06b4c3355475a4634634bd1af15618e7f9a2b587f8e73021a21cebeaf6adb7a4587582ad8f2e637cd50458c69a24f8df30c2844b80dab495225c5cc6345f5695dcbb3442ecdf3fd1b)))
(br 172
(br 198
(pk 6 8 0xbb82ecdf11755cef0bdb1e1a2bba860bb91a1fe85b221fe0a36d543028c52a16da9a2beac62ee42c1916cd771be0b4b7e9b9de6185685685ec6b2f45a4bbb3a308bb85dc872f53139cd3)
(br 180
(pk 7 9 0x1773143156d034c6a8e256834667581814c513f19134c234753246d1910c8b6a1a62da4f83246cca134d918146d0c90ef3543fc21c648cb39d3f0559ce0c2bd8618e709b13928487154d3754bd1f105d9561de518c796d1d57c439e34b223691a04598a5384687f93f674b3214d1)
(pk 7 11 0x5b5771775ec644b99771775ecd310288595b7b59158c04fd7b614a105ecd98aa5097a2f658c214d33246b10b14919b2c6c28aa58837d630c32166994616215a3882f22e98a2c619269832c2acd36bc7118ac28648715248565581)))
(br 88
(br 207
(pk 7 11 0x624366b1b0a30adf97d02fa77992abbaa1022ae2e65ad3f0c558ccb0ab0b18a63a9924287391b18f0315c139c6fadad58618dd0aa2e65b53f7542a42b62e69f9ce65855846c531d4c92158106f88b654ad96d05e8b5a82b6a7e13f5b411ec4bd61be2f5912fab1b7a23658c42c6a83bc58ca937cc32958d)
(pk 7 10 0xc7b02b68152619be5dc0bd5a4d563d1b0ca9736045056d19516d1d6e482f5bd6cd694fc5fc6b5690bd97a508c28282e090b1bd7f5f56308b8be952142d9ac61ba1ba5eb0227e63c36658c17a4ca7ef5b02c28b18599961de0e611e2cceb6fcc92140c308b9866fac6e086597ade810b285b358c284116be86f1a43748d2f45f430d8b0df58ca963591))
(pk 6 10 0xc337c6f57d5b43fc5a4b9b1e8d8be8be9fe2162fa7fbaeb182da58cc31e442cc782a43fc1867f8c25eb1a509ba1863bc58c216b1b1abe8b18bf986459a211e54c85863464aee1026f8635a13bcc334d91))))
(br 106
(br 137
(br 80
(pk 7 10 0x30c4d33a15930c8d16317b2c6aca161a556437a0d25f9162b24fad26285ed951732c6c48b99630f091aacb1aa48ac9370675772f6ac8468aca6ef2b1a19d24422c27c9162413e46ab2d297a042d73685310df2f6ac8d08cea9217368442c791f46ac5a59d03cb9a6747d6f42e6d0a6233a1da18b4dc1a65faeecebae2e667569565a508f0d36b43066f8ab9372fd596555d)
(br 69
(pk 7 9 0x2d632cc70bda6e2d6053af7008379a673b1e478c79470ad986bd8618638cb5ac9b061ae61475655d14705ccab39d8f5a4c527c065b4ab1b1e16b32c62afe16b5fc28e989a628e2fe4f82b4ed5ecc55cc34cbd8b585ad7b1a55d2b29b8b68344c556413e6292632c16d6b58f17b42ce75a4bf)
(br 223
(pk 7 10 0x9d2b611e27cad97ad2827d730d3625571bd0a397e37d1b09b15942c9d0c703097e5e9a6ae85ec55d6d37c324c70df46c1ce598ab84d97a5f9a62484d89f0a531c5cc1866f9cf37ab685d8df42c9d0c31368d86382746117b23cbd34c5f)
(pk 7 10 0x14705eccb46c4e8c711b13acf93e18e1268585e9a613a42d310d30856542b2b9ad26297e2c655cdf06f9860c722ebd9362ae5650b03498e06923cbd34c2ae4d826ca531c27d1b06f98622e4d8658a38df30c37a8b936b6814ab98ac8e7a62bb97e37d0b27455c2da55cbd63c0e763cbd564d317dd5))))
(br 152
(pk 7 10 0x5b55727c63d7b11b5cc16d1de8d93e5cc870ed1775743bcab93e09b0a3b566197a2ee116bfa92bd8b18bbb7e0d35dcb1b3ea0846cab0ac91676839e2b2bbb3a4e96342c2445acacb3a69ae65f8ac963069aae58da502ae779a6342a08be1492e6b58a499d5fc8b574e9)
(pk 7 9 0x29217a6283145cc695fc8b10b1da17f17a34ad2508a3862da567c37c55cc593a1472f4d36fc2f46cc9317317f2e6b4a8e17a12612648b4acf916b685dc2eeadae65f9d217769433ae79de15d5e4292d9b1a9b85ccab2b6f68bd973173069ae6aeaae1bd2741733bda734d376545cca38b189f55c11634c6fb7e0bbb3ade9636bc871b31575b475455ae604fb1624d57050b9e34d77674bf5a559)))
(br 98
(br 190
(br 137
(br 174
(pk 6 9 0x2fea39da18b51c62da307fab6bb9ce2b61b13b5312f45dc34abb9da17f7059503b251b4abbab2b98cb865c69382caaae33e2ae079704dd62c37422c3747128d970df8d20e756c5d17717765d3165581)
(br 78
(pk 6 9 0x1a2ce83cb82654564565a516332ad8b0a0c29ba618cb01fc378d2698d12f46145cc2ac5a46951da339c8b0811592f4a1)
(pk 7 11 0x9f1ce0971f45097a058d9563dbd0d2ac62c6bf831eb6b0212e31e40b7a0b6a0d1c5c9142d2b825e8654811634e41ba1ab1c4bd295a5614550b105ed815b5ab36a02c5ab22ce709898f6f4565a534e110de82f25eb7ada8ba37a17ad286f5f15a5593445b418f5b4b16042da392b197ada85b5c90a11e5a57040d8af66997a0c7b82b184e56d6ace76146d)))
(br 172
(pk 6 8 0xd31812745edbd1bd6d41c45a48713a3920fa40c22d2811a73b7a211765a50ecb4a4e9a26141fe34a46ced5cc3b43b4c355d5d)
(pk 7 11 0x98ac630a1a65eada3683ac7f27418130cc49daae85e49d30a362ae8d88c0aba0fb2a09d5b4ae82ee6188b9da9cac6177345bd5fc17a4d817a528688d2bb8344930690491ecbd5b4c30bd3fca30bd1636142f458d853acb11c11562d2c785edc137a262ae828e3497e4eb560ff0c33b54746c1c92fcc31fe0d28de619960ed39d8f58d83)))
(br 80
(br 210
(br 256
(pk 6 8 0x5ea8e0bd0bd6f5693fc0ed5758915d0ae91af2ad2898c494a2ba9881659d0c1b160bbbd2c58b9b06ceaba61559)
(pk 7 12 0x2623cc0a38b236b5a1521fe1fe6755b1b41d66997a488a517f0ab1dab9a625f8c18655c75cc2eeb48e884f97ad6b021b3604aeb3a6142bab99854c5590b48ac97af48acaba2ba4c5970cfaeead8ab89baee0ed6059f02757710a739feb9a261560bb244b483b4730c317a488a53ac575312fc0ed5758915b1c11e4d6b028982d2c083eec0ae6d695d7340bf5a5812bace985565bf))
(pk 7 12 0x44c63dbd033a2eb022d24890a2f217b39c24c2d0899ce17e3bcc31a5811790e71b31a5810bb0c08d2619deb493a18f6f4816b41fe1d6768759311741562e93a5f85583b4850ab2743544c13ae68116f4b3a89ad25481da34a261735a465d8156439c1373b4eb16315b2e68b869b7e898d2e0876818eecae6aca62ae81637b59f3acac86cdab0ff07fab658dad2fc1ce26e6193aacb020eb26276876898ae6c195957585))
(br 69
(br 223
(pk 7 11 0x2f62f673a8e11e28e28e7397ecf82e6bd8a3ad25f89f17332c13a28eb497e15a30a589de73ab21472f45cce7057573655590e73a53105fa8e17e1de659863cc28eb6856d8f17351cbf13f1733025a4b10bf2b61a4cb93aac9ce7587396b1811bd17f6056b4dc45c32c3b4e716b1ab39c7f18e4f86385655d3741a642d7b07309f1a469b0242851dab39cbf5cd13)
(br 245
(pk 7 11 0xc089c97a5fafe0dd5fc0e736a368518e717ad297ecfada2ba19f6957b05a56b4dd81009345d9567cbf1cf3bd7356409b67cbd14739c33eb9ab21ce5cc2f57f3a53115b2c627e51d730f30c32fc3cce95fceb1730ce89bb02b585ad375edaf0738c284e469654bf5cc5cd3767d13)
(pk 7 9 0x17b2f57f03b5392fd9f1690b5b3aae8b9af66155919d2e65a430a9c84e4bd09cb3e7397eb68575730c7b16b4ab27582dad2ae619f5cd5d4c40e75cd6d05650b04f9cec7ae6bd85ccb5b3e2d61476ad895fd5d15909f17f32cc317b28e027d732ada563ce75a513)))
(br 58
(br 223
(pk 7 11 0xb9952ae82a4eb695810695770cb0e744d8156c60498abac2828c2fd392f42a41731ac870f326cb13ac1ce1222b6c082ace763cbd23c186b59be10a30c10e2d8a32f4bf44cd304faba1a60ab34c0a33fd172fd73214146618214dd085344bf0bf0c33ac30d1334cbd15315617344c9f18665a360ab564306589733ad3f)
(pk 7 11 0x11307395d44c362aea62c285287f8a524c44cd2830c87146ae9532a5810ef3020ef4e4bd0ef0c32fceb01cead8a65e8428c305b1465e97e0e75ecb58c0aae6fa266986185ac45d7367cbf17730a2eeb48bb9171773fd7356451c0c334c32c9f67c7faee89a361622d27985f9ce306ac8ac9fe9f84e4658549cec487f8d317f1a56908506192645d5b0930a330c8b9da4fc28c72c28c344935dc730c35ecff5cd63))
(pk 7 10 0x5f85589f067cff45cbf46c9f81fd171922acd318918169446c9f0618d134d3955c3027483a4ff3ac2fc1fe5f8bb98944cd10eb0852fcdd46c2d24e4bf17305fb4a9cab23ac34a56cc791e0de28cbf44cd32f403793eb48e9030623ab2599d69f86188997a0ac95a6183483497a19254a264785ed471395649134ce7)))))
(br 110
(br 82
(br 210
(pk 7 10 0x10b2ec58c58ccea166385f8f33ac191674b182ad7333a8998e12627458d0b05ea167497e7f8344a4b3a0e91ec22ca15ec5242f58b0e909d18e16d674a352417eb18518bf46cbd5ec9b044d6d6ac55a160bd28c204df50cc3)
(pk 7 9 0x16d214186025cc36ac9b2f57b61466c16330c5542c1fece9522da0ac97ac5b7e0b19865e85f8b1986859d20b198674959058cc33a4aca1650b0ac08dc8589420c322ce90638bf58c58c42d5734450c5eca186246c5643aca922cbd6d458c5fd7b0bd0bb0b19fe619167485dc7fac65642ee3fd6342ca16158d))
(pk 7 11 0x196316226ae834aadac6ac9860e945c2845f89f8bf2f4ff06ac8b2f42c65e9d20a32c6c08b1ab2509864d85e8cb028ca131c0d2b184f84f9264e97e7f8ac87fb5615d1a56330d0b0bd0bb962758146459261465e8499d237cc334c0c0ada564349fe2727597e10b3fc2f65ea26564051b7eb99fe1a62727597ac58d60c7564a102aced44c28458ca30b19fe8998e085b7e7f8ac842d130ff105d562cbf65485))
(pk 7 10 0xcb44c17a4c4cb58c13e09d2fcbd16b11b19f2c65faee98996bd82b439cbf62c1d65f9425484c4cb15917e32d490a48ea64839d130bf31c46c3a99254832c568be06fcbd645810c905f8a15dccb5ec9b11318e324a9614851850564284c31e49b15950d4905b430d63644bf0c344c2fc2fd7d524a90850850beaf6a4b7a08b58ca90519520a331d43063863916b690a08994654aae0b33ac28d432f5a5344a5)))))
(br 156
(br 105
(br 122
(br 172
(pk 7 10 0x18d2e43141c1604bab9a644b911418a9b9020c31540559421e95e70830c5cb661bf30c645775a58d0c35d4950b493742c344e70f317531ad48374990559722043cc5a4e1254452857705a445284604b4a1639dbf02bd773cc6441662bd9d344e763c85)
(br 137
(pk 6 10 0x2e640873a220a15cdbf55d0b0aba226f82cc548b18628ce95a5491e0c515b2b4a91a2578598b685eb3a17a5591e2e817ab985eaaece85ccc556c55c58cab91e18a2f4af72c33ab995b66c6f39d8f)
(pk 7 11 0x1770f906ea22619be2d21572e4f33bc10a578558598bd3e553054c852e4f363c56ca9875488ad2bb83cc5eaa639e2bd770e758c156a996322c03bc5d2e5693cc2a4689ce0889424397aea815ec592a17318b54c8731473c2a5911ce19119d532f4f963d75)))
(br 98
(br 137
(pk 7 10 0x14c19d1d285ae6ab89b8162b99d28b89b8ca832a428d285aae73b5e2fc26e8b8ad85f48bb16ab9861a74dc152cbaae739be058cf93a46fa2e0a929c1a4b30a91570bd21456bce0bd55cad82a85485abbb9a47876c6f2b61a22fa5e821c85162888ad85cc530a956dfb1bc631732acaf39d8f)
(br 172
(br 97
(pk 7 9 0x1621624682b6cb8beaae7993a26e22e2221e6b4aee5f8bb8738ceaeeb4877ae63c8778378bf22c0d66f8bb97e5093ae78758d282f4e75a4af0b49026f8704c28e0b3a12a6eb4a06eb0ab98375732eeceaba3c8615771de09b204df275bf)
(pk 7 9 0x10a40aee7985e9ce1752ae798ad9ce1e62b67393a778574e737c2ee2c58f15b1a2739d6216216b986e8cab0217a39da510b1ceb489221639da91732162ac102bb9e613a574e72846143cc73aba15635e1852050b3cc4dc6958539c9d5f4af))
(pk 5 6 0x2e631e31ebb82bdb330ceb0df18f39c2c6cb97730c3bc5f4a986146939d8f3ad75)))
(pk 7 11 0x3840c796ec0a267c8bb98618f44c2ac468c3564a10384f9274e92bc5f818f2bc9544c6945cdc105e90a88ab20bbaba605131730850c712a3caeeacb3a18f58cc086f8588c710a3da4a95eac9421812b207c96eb195963d733a585)))
(br 111
(br 110
(pk 6 10 0x1590cb30c2b258cc329426e619ea14a31a7a91a30ab687387385ed5930d5d3143fc56432ca52dac28898c33149d07f95e1835f47d1630639fe899ea0f62c439d13314a9)
(pk 7 11 0x26e0b32a4e70ac9574dca50e11522c66886895955c30a3448d0508599a289952c881debaaa62ea1756e46d344050a26b18da142baafea08306b495e0ef6a40a9316618da50aea9b9ea1c242c55cc31591bf63c0b12cd8f02c46d63d850aea26159162274d15b5575f4e71690c78f52857506ace767d5b0618e18aea1654c6f1eabf81a273ada1cebeb1eb1a822ea050aeaa99862b28b83ad7537e0a944c56d5928415d44d7b5f4e74dcc5))
(br 117
(br 110
(br 84
(pk 6 8 0x16e3fc66c5cd772bc62c6296214a0614855b45d62c2bc3b426442ada7398a5f85282f4659ea0af63cc539d13)
(br 66
(pk 7 10 0x8daee39da52dd130564e70af5dc990bd17f11b234d15b40b75dc344a5694e11ac1c256430ab697e2e8c288daee89b1618e0c725418f58d59614b72842dc255130fe2d217a898798ae8bd39d592bc0c791a57822caf2f4e70bd15322cb72fcc5)
(pk 7 12 0x3026342b25dca569430d6d06186ad7315b58ce722cc561444c708898e163431c0777a45a5cd1c4c30c31d2063942bba26060d736fc56444c3e861942b9aeece8bb9d23b96e17330c31c1fca10f318657aee1831635fcc3614c569495)))
(br 98
(br 115
(br 199
(pk 7 10 0xe499d1752dc2a472d632cc5cc1422c48b15316e3449115206d08b2a48715b2441373417a2d2c48d20baada549da3d97e2b22262e658b0a2c6614695df2f42ea5ccbd0beac6c28cbbbe348b985b5c11bd6ed576742c6ac8ac8c63562f4b756caf)
(pk 7 9 0x2c48b0bbab22ea2aeb1afa5382e6e0ab2021c8d2f5595dc22c2a42bab9a6e16225afa15766c6882348b08d5f4bd5659f2bc15966d9f0ed17519573d595cc5641e4549daab8548c28beb56ba8c2861b3e30a67d751851523cb9a0a70b7244bd1750793b4a91ec0bd69466d69564af5dcbf))
(pk 7 10 0x2f4c31a50a12546940a15dcc35642f4b724415d284f30a9b1e5dcb7214e102fcbd3b457476ae60b773c2045f85f9dab1986312372baaa62ea1a52f5630c1ac65d55363c2f4ae870ae61420b75fc122d5aea5e82e6cf9865797ebba820468458af2fcc30bf3ccd10b7050b825f82bacfafa2dcaf38537))
(pk 6 9 0x1a2bf9370658f217a32d750e14dcbf02a5cd5d4e70d12260f30c32358b4dc31e34513055d8f18f16315e889a289b2e0a963c2ea2ea42ab219d2ea4f82a5112bd133456d39cf5)))
(pk 6 8 0x186519daa09a231e45c619ba1ba05b95e5587f9da1c21c25187a87ab3a60c604c28548a13d5133fcdd5dcc7))))
(br 174
(br 78
(br 106
(br 105
(pk 7 12 0x2c64fc324384196cbaea57834acead65faee06fad6a48bc8dfad6ab8ce95e05baee57837d9d2f21a967577564e10d58b5b3ac5845d6b12c2fcb744d370b72b22b22dce9075c632dc195254ab06fc5bb86fcb3aac9c20af1229897e2d69f8619deb982fc5acdf44c34ac58b99561a35dc39ecaae62ee6fc37ce162d9d56569)
(pk 6 11 0x9f844cdd0899c2b4827e5b9133854131c2625f8b58ed44c2ea55c2bc5586f5570a4bc25084f95e61ad6ac876876a2e2ea1bd1bceb95967476ad689a6e1572d68984fd8b18b55c1bf5ad8b675595a4df))
(br 98
(br 105
(br 80
(pk 7 9 0x1d617d4c4f30690f328ebd9860e751c10261837c5d0af51ce7655131810619debd82bd812ac39a1737059560462c5cc65d816556967559069c6939cb9830ca30e75cde10499ce09511cc317a4886ad892a465c9b872cc4b9a0e71a439c37c5d2e430d896a57d60575)
(pk 6 9 0xf2ba86184c9ce8989a0992ae6185641bed4aea3c865862738d20738f2898e0ab22b2ca86f8e75d5810c313217a2e86197e14716956466cf33ad3f09890e39c2b23481a46f24cc33bc8b))
(br 117
(br 206
(pk 7 11 0x1694dc5a42b23a4b73744dc564749ba505953845045a43fd41655891691591bd226b4a6e2b20df39d130b996e749bacb8cf82fce70ac9ce31c5796e2b250aee19638474a822fe60ce28385833fcacae62ee17762d595a5a5)
(br 173
(pk 6 9 0xab85dce744c324618618578c917ebb9fe1135dce75cc3a439d130e0b56bfa8232a6045cc30d9f1cc65469491057b82325813a4624325812f21576245f5812f2de819273b625e5a75d537)
(pk 7 10 0x5a4b9830cc919537432437ee6b029b8306c09febe96965c2d26485a5371831de3fd731ce70b4a16962c2fd77039d1365c58c226a3afed2b560c951ca987389bafe37ecab822ee2ee2ee73a26cbb022d218117ebf873b162ae0a16057f655c11370cb39c374e965c69070b02175604b4830264aea9bb2e15709113f5a4e7385a5255df)))
(pk 7 11 0x1fe0d2b06559c227e1c22fac0844ce15ccff37439c17ede8c0b2a1ceba8d21576a439d7556c2fcac8898c318b15b604e74dcd481ba2fd571590c5aae899ce348ab8e756d7d1242e4708e70e70bf1526b45a440ab226e50439d7b5d4c31a417d45d630204c31cebea26ad8ac8408b58c5ad2ac9862260c34dd593859d284df)))
(br 110
(br 194
(pk 7 10 0x1d62161bebd97e2f639c34c694eb5cc2fc75816ec0af68981a6e0b02acb3a35815ee0ab25085187597e30234c2dced1b11020d360434d591e59d1ac13731d592847517b17b44c5643245f4b765ceb016e3495e30d7b34c95)
(pk 7 13 0x44c3e8bb8d4a2633a16e898e93ac216749a6708889690e10579865184fd9d5a4d35642fc5cc7087597e17b37c444d30b98b997b39e9b96ece85edab07fb3a306e0ae6c082843fce16756944dad0e0b3a0af34d7319715762c2bce7ae6b4ab20e117b0ff3859d31c1112049f00a20f4b73258b1d2708c58e909f1ab384302709d2638388c196e61b2e758708316a39c25785ecb4ab2508bd82dc2dda9184e13a4d325595))
(pk 7 12 0x778c70ff27e30a5d4c75041c2ce9750ac90a0e70a38c25f99610e51cc91d41593253765c1965fb12c28262c296e65c324694b739c1922ea6c4a965c5d5890619a5284e14dc953ac56489889959282196226738eac28a085082a5411d5855d4df))))
(br 84
(br 98
(br 137
(pk 6 8 0x37ce734a1beb48758df1310ff654614c497273a821ce0ff46cdd034ce71e437c7388d9daa08eadf86985a4e73ac8b04dd751bc19675a8e0e73ac504df3b4a1)
(pk 7 12 0x73a621e630cd30bd0ff5044fc733ac3b46e8654a12fa3fcdf0b98738b98e2d392a75b060bd2fc4c44dd811e44c437d8132458c7585fceb05fdc9325316ac4c475ae6a084c47597e13134c790bf9d60ef34c75ae6a09160e75043b4648cb05e5d16acb9981181255a73ac39ca0a62508c486258b32a2ee5cd316c4192d8868d730ef0c3192186349be5183ace70cb34cb9735815f575))
(pk 7 11 0xe105d57731d410c905cb0a19244d97312ba82fcc90e150485062cb09c22e65d597324953ac58c39d8314144c1ce4458b0a1282c2aea1c244c38541214df066d7b3168986f870870b165f8699611b10579a635b3a898708758e12fc2ecdf85796e0ff6fc5b8fa89820470a2650b92ca85dc384ff064b1617333a70b4a75b060ff1cebd85f8d303fc498b76757731ce102aece9c26382fce13ac384d365513254dd))
(br 106
(br 105
(pk 7 10 0x17a12a5082dcaf03095e4a9d22ee3461ce2fd7751c3846fad689834acaad60e115ebb837da532ab5b3a1955d41becb98d04ab52c5ad6abab219d5ac5dc37d6b44c6842d698a92baa8217a0a13846fa261b562c346bb836ad09c2c5b3aacad205ba26564af0d2814245986bd97e16e579d21771ac254a10a1061254e916b4fc2dc2556b1bf0952840bd6746b0692857742cbf38573)
(pk 6 9 0x13f0b5aae2ee44d413842d6565571132b273830c4f86756b2f270ab222e3525d56b44d37089997292b58ed504df))
(br 98
(br 160
(pk 6 10 0x1da2c62eabb856cff0b93b5893ac17f44c384bf3127588985f9d67f83fcbf860d7f44ceb15317539cdf3b5ab0ca9c234c75ae61be3ac1d67f83fceb2367097e39e61434d6b02d67f95e6fafe23634d7744d9d)
(br 155
(pk 7 9 0x34a1ce9f8618899ce11339deb1d42d68983842eab593ef7ab250837d6b0508d20f31a59d564d30acaf217779422c79b3a27e4a8bba26b48ba9cd2d2c487f8d58b9ab2738898bf857aeece8768f355dbd0429fe55c2fc5cd3f0950a13b57539c731590e72dc5fc3fd734fce1694eb)
(pk 7 10 0x1750ff1965842bd776943ac739a60e15647f8aca7e2b26f873839d73564d31770bb9c2b98bb95966cc58df97717f2ee858a39775ed9d19d0e70eb1c91a45dd9d385730951470d35ddad01a6bbb3ad691ab0b2a0eb51c3ace705e9c22b273b92039d3f17a709d64a8a38c5b121a6bb959675a52fd69)))
(pk 5 7 0xdf0d11c21c26fb4a9b832c3ac8996ec2865c2fed59893acb75d541)))))
(br 180
(br 84
(br 122
(br 137
(pk 7 9 0x2b9fe0644115812857731cdd04f8508cd8a65799213e32c32dd539ceb0ff0970ff6245d4c34dc2ae618ab98f046986888619feea9ce6f8bd8755472ac2d60c96dd772ac2545599d39c1f25582984a8c628e559ce57b1e15a66c5acc337cd3)
(br 186
(pk 7 9 0x2da12a31465b1e73862c32ec7aeeed8618c8995724186c892a509927582acb13162a61912da34b9219630c0fa658c57245f5112c4e737c1861862f5c91a41be5dd8f2ac2f43e43685dca12f59121c1563257b0c90a13e591254d3)
(pk 7 10 0x28431cdd0c31373fcc79be27e27e4584993f3cc76c24de71921be3cc37cab1b458c54cb19f2f6b1e6986e8f90c70d10cb37ce705b462c2bc53654eb6fcc921426ed99110c32226fb1a58827e4a9c20ff27e639ba1bf3246584fce71a45fc10a648dbb16c892a7587c8738e0b1a28eea832ce763c5ec156fe8c588d754e7444b137d83)))
(br 98
(pk 7 11 0x37413a349be2e61dec08cb3ac10e73839ccb3ac1d6b69a21636d437c75875aee1be2fa73ac65c81d91d4624b9285cd6546247248b5b5fd0d33e575030c7fa6e6f82dac79d645830cdf18f39c1866f82a8ad39c910df192c08758619beca9420ab0e72bcd33e513)
(pk 7 10 0x34c33a639fe2f67a43842e6758bdb7ec8b165f87c85d8f90bb2dc1747c8face86dd770d317746d8f161173175d50d33e58b0d30699c2e487c8699c2c894289869839c46d913acc917705f8b744c0e72dd1362c31ca13ac284899a6708a184fd4360c16e7c84e95e2fcd30509a68983858f05b8c593670b0630263c63de9644eb65495)))
(br 106
(pk 7 10 0x113374e117605fa264281e62ac4a95eac84a87ca261e9254899c242b4a17b39cbb34c1ad2bd6d06895639ce118b063d9d2bda5036657b1ebdb5a07d39c42c51cab19d0ab62dd510b1d4af34559157030c4d8d2368de057ab21a5d51d42cca144cdf)
(br 98
(br 111
(pk 6 9 0x17b17f3ac2fd8319d35aac839cc0a2615762d591590739c2ceb4a2b22b2d29020ff0bf42d110ba9591fce73457d073ce156437eac8fe15930c6382f6ac8e11fc565751b41634459517b56463c60d37384816b4a1)
(br 117
(br 93
(pk 4 6 0x2fc44c5cc39d8f0bf3babbab2ce830c2fce774c95)
(br 75
(pk 5 6 0x19b11a54c564ff15328e2eabf8fe18639c35a39d8f74c95)
(pk 7 10 0x9fb2a13f28417edbbd24a82fc39cd167417373d5914744c17e4082eab99025ba7e3f845870873873db730de9284956943cc384e70950b99922fc812dc39c3bdad6541ce7081924a8f63067396e0d2192177674e11617a4956558104a9c218f564dd0a10950955ccb73240c7b7e7fb823823fc898a632a44c382bb8ce8dfb82b9ab23f91a1a21fc2eece92a1a20b72f47f05659d384955cce769485)))
(pk 6 11 0x813741ba2820d2c0956429c20bf3fc6e97628e25c5ec255635d412a798e707397612a1ce4b81cec7af65dafa1ce6046b45ec3cc81705a5284af0ef0971815dd7b30d5903e48501bc258ab3e48563ce744cd3)))
(br 202
(pk 6 9 0xbf3acb991b0235911c2508b9831cff28d43205ad0bb00d25b95e69a267c82864fd8131c2b22fcc322631e142d285ad4308528581384d318f0d28c0a86c19c20b7069385911816742ec5cd3f50dad04f8e163de93ac95)
(pk 7 10 0x17e5fc16e69a2605bb1650c644a11d418f27e7396e2864d9927582bcc317314750c28ea19a2051c812ddcf7a4eb564142bb93f03086188996e754791ac44d8b0c30c3324a13ac16e30c3095e16e1f25790a0af214a134ce1)))))
(br 118
(pk 7 10 0x2e4bb5042fc524524bf50428634abb8b690aa086045d0a9a82da9851411a573467d8569cc539c0775f41dcb9b020b9b02a4b2ae98d89b5181615a707a9a21ea0eab6863cb71eae9b0ac8992758604b19423e431eb182ed8f55c3acbf5f40a15ad134dc18a5c82e5630a1baab69ce17d29549504df)
(br 122
(br 155
(pk 6 8 0x153077aa6d38c5b220ef1563924fc693143cc2bd77056c61644a13245f4c58a1224d30ad8314559862b673962be836985284df)
(pk 7 12 0x2b6758508284b93e43167c81bd4730cef0c59f29f8c795b0f308930d570c7842c3d2d62acad9125e90e019ca111ec88893e46492abe9a62861e463c4a8cb8c51e48b1a70cfb2e649420ca18650b221430c589565d5763d7d1c91560f9644af15b0bd2243243686497ac890e0a1644448142c897219124d3f1a4126c899515b5f4c9254d30b11422b6030d5765d112c57d37ce7))
(pk 7 12 0xcb1fcadbfa286172ab95b19718113117250b12fe9d615e1726f82f58115b69c659d63565dc6056b4c4d30d30558852bc9f9ce0e595b30cc91b90c79fee495b0e669c4fccb39ceb5cc16b142899be03b992192da92a33654d5b0c28dcafaadb4e75a6e0c7972392b184fd631ded38738ef32cd30f30b69ce18f1ddfd724284e48d217d39c39d530f31ce658fe758724e707386963d7d065d8958c5ac30db3614a137d41))))))))
(br 122
(br 186
(br 102
(br 155
(br 164
(pk 7 9 0x15604f9066f986b583b4ee8da1dd6c5110654f355c3cc55bfa1a8b1af65483fc7995332413e5d810ade936649da778b58b1855b2a1842ac2eee88da888b1af654835479834986e485dca996a5ecab34c3fc2ec13e5d8a9324ed3bc8f)
(br 172
(br 133
(pk 5 8 0x5dc68834cab31415312a649de1a56b434cd174c654e69ad4e58b0c09696b59d)
(br 119
(pk 7 10 0x2d23e84098a1dd54c54dad081192192204bd16917d154d292ae48a99dac58508635d5154d2b521860af63cd691e15a1621767f92e6284f869aa634ad6828da70c966c34d5301e5ad694957241765c85d99276b16e68b48b4851b4a508618ca942775d50f33ba1e61cf2241e48130cd309cb725a4a16b59d)
(pk 6 8 0x15640b5a2d236a558284eb0f20c33ac37c9f5a5ad65c18b6b4c30f319d35a619121e60d123c6b5392ac3cc5585597a6a8798444af5dc0f362d4708f1392bd776b4c365cd3)))
(pk 6 13 0x1ad0ff2859d0ff5ec3b434cc7a16a98b58b580bd34d8b04a95e1926758b3bd8f42d5705cc65c1bb284c30df2ac34d8f5ed9d6b5950c31d61562d62f65595e69aeea3818664b1631e3bd0b54d69)))
(br 105
(br 180
(pk 7 12 0x5688a4a8a995227e0954fdc942c63ca997a0ef54c3e42545b4d982d41b2bd8f5dc85877aa65e86b5a50f917451c54cadb5a0ba7cb7a1473bc56c42dc34fccb354870d51ad0c6478358478a91a50ad5cdad51c9505702ae5097a478439aa14e64411e5790e4aa8e7783be34aa611215234a8e6f9862721aa3b6bb86a8755975ddad51c2225485b57b564df057aee1bea985ecc8aee44c6cc971531aa6f82f4d52bd4763cab)
(pk 7 10 0x6a87cb720f95242bd472ac372a39860cab7215ec79568582f679867d7730c15612a1a2559e6bb86754335a5ecc351d590152ec88a7985acf901e57b0e432ab5952bb9560895bcbb8bbaae32a02a902e4a22b5843832a47aee3485cd6b2ad4304ab3616f785594c4c35257d))
(pk 7 10 0x31c8581665488b9630ac93e7fa866382cd4907f98ea198676850c9f18675830d4306b457b2a618578d29ad27c588c750d59063ab6a49de17727e27e858e68a3af22015e56d04fb9a4a936d681ed470bd0bd042936d6af2b68b9862d570febb93f50ceb062d9b5f454c1ecaf147216be8ca8a3afa09b62d0b7f4a915304db1654d0b2f43b225611061b9e9882f69fab215e0e78e66192aa3b4a0a395b805795b5ad3bd69)))
(br 90
(br 105
(br 74
(pk 7 10 0x16965460416923c932ec5bc3cc7cb1e9cb5a06f22cad023d493e430cbb15b0a311e0af1c41bca3204c35bc1632ae47b3e08155c51d6963c42c50ca090b32429255c6f0bba9255c8130d6f2b57d038afa2c6988186c0afa18642ca32a62d673430c85885946be8c2b784c48705d0508ba4e8ee2ae2c65ad3f5a4bb16f062c8f54d8f4e4bd)
(br 67
(pk 7 10 0x7156f06f9ced48d69922e612220455c67d5b39ca18be0b7a8279856d3f39c8b1756d14916f08137d530bea92055b1e6faa603d39d576cc2042045bdad5e40d139c5d1392045f4f93155b27455ca38a3ade0e214942ca9ade3f84785f55767c2ae51c5055323d8f0a4ad60bb5a5574fdb30be82a4c34454907cb665bd532ac26c4fca156cbd)
(pk 6 10 0x2aed98bd08f18f1390abb1e37b565e8c7829d8f50437d572b6409ce0bba7216f5e46f56cc30a90c35242eeb7ab6558ab8bd0be85f4812f50b17d126798fe09b15e15e499e60c55dc6f986ad85dd5b16f05f63d532aca3)))
(br 111
(pk 7 9 0x5e45b4284ed2a450c2c4a90a90c56b4a10a93e5690332d98ab962a1ad2058b2e32aa1aaea4afa1421dc4f8c70769420c318b624b11575257d2a45a456d7d315370ed0b115a332769420c358ca4afa0c32747686b433261afeb1afa628768c1ad21861796ccb158d43058cff1fc31d435b541)
(pk 7 10 0x628b78a1ada254c73cc3b45b454ced1635f4c532c28eb6823d492d22d2bb8a094731455c28e4aad2a1afa648c185dd5715e2aec7afa28e09516363c975f4d10b104a8fa6486893e0cb5b53f2a43b4ab8b68a99576cc2fa76966c78a195716316d55db316d56caf0b495b5b456ced4fcc539ceb)))
(br 84
(br 105
(pk 7 11 0x142324ad016b254c355d7301f2c8986abad20e70d21148b5b5c51690e75b42725090e09cad25b4692e4284284c30a12046495aca8348b48c88d220487037c6930c6481de498a49911bcc9254ad5f41bc9c94915313f42c56c3bc63d6954d3928c4c42a6779422ee2220d2b4aae2d2a991e1311f20615257d0f403d3bc612848916f16f54d3921cbd)
(pk 7 11 0x1da2d23b42d2a38a38bd5dd7d3ac186528c582947d30d7d1da0b4b2ebe9922d23160faa4afa2a633a5f569284df4dc3b44c4cb05e8792c46883b4791950b12f5693148b0ed04e4872f47698a508b184f888a92ab81da4f88f55d9f0658448c9445570654bbb2ea3ad2c7afa15728455ca987c81a4c56556915b02b59b30c5258d55d7d21c0c331288b5e56c98810e61aae32aa3ad211e3e456c32c1a59d5a57d274b137ce7))
(br 156
(br 105
(pk 7 11 0x6a4b90e71692824298a1423b24083cc284a09022eb0a3e41864585d2e41027c82de858a99e60ab63ce722c21c2ec933e45d3449d18b282564564498a08ac942409ce12a1735bc1e4a1204c32b425c54ca0ade1ce2b277817c47986b79422a62a60ac92a0be23ca330d6f285eb0b4aee50449862d4116f54d8f3e40de31e85a822eead8c596f111284255eb16f18b16922d8f3e553244bd)
(pk 6 9 0xb68c337c03bd7f30ca137d530f30a98d16a43fc15913ace98a619426fa6e2862b217a5781e5632a62858f3142eca1833654d596753737ce7))
(br 111
(pk 7 11 0x30c559621a22f25583fc590e7344b11743bc3bc5919d0aca86b68282a185ec9b5e56d1e46d1a26a8504b106184d95658b5a0ba1fe2ac7396268afa18926e588599373543681865ecb10c30619a6e99aa2cb321861de588598a0b3a2b21a6598b26ab0a508a382ac1c4c32c4e70c30b915362c8734cf9)
(pk 7 9 0x17a629ce75817a285595dc24c42d5963c56421c1264a90a73a7e69818a739d617b4fc2f69fa162ae4fd6b043aae2160d5214e75658f34ded039c12a618e725cbd3ac2845f4d11910c30b4f9043a7e35a32e0117b17b61415642b5a508ce9571475ecf935417c24c950c895e2e69f90e1ce0966444492a05932c8725cbd34da5))))))
(br 182
(br 102
(br 120
(br 206
(pk 7 11 0x5d9773fc08d344ff4fc2de6542745e8b49d12342345116f204d14e42f40f65d858a16b4a7eac8355170cb1a61622b2b4a7e8580ef34d594e4c355c62cc78619175bc5bcb30ef16f18f27d590c897ac08c0830c815bdbd66c0d33bdbd03bccb34d595a553)
(pk 7 11 0xa38a98ff2ac588a993f03fa162a6559a66480feab9c560455c19255b8a2e83c83c9560698fea1992d68a98c88c8b8ad69022fa2cc5f4c6a8618f50c6f57d7b5492b427c0b7af2ac956bd8a98a189f5658d0b7aa6de827eb58c909f2acadb4ab982acdc99218350dad0a9b8a286ac81a49d51cbd5a4d502eec8b1eab862d6f56455ccd8c585dd9b23c7785a42ee4788ec5adeac9860059234bb63cd156c2865583bd9b46d593fd39))
(br 180
(br 105
(pk 7 12 0x152618a3842c61aaec88325530c32a6adb76bc94316f37e27e858778ce8eb5bd5315b1aa1634fd0b1571e16755363c30c63cab16f2a5470cc0f35640bd7858f0cb564376c7b66a981523c95604391e2bcab3cc5ecc351d9d046b3a1a217730c79565396e42f43f85e86ab3aa98c786faa60548bd63d9d51cab0449de19d112d68da0568ea64952798a38a983ca8e7781be549562a6adade619361920c92acad15b4e4b5)
(pk 7 9 0x3d213e2cc11e4f95258d110af0af1b42c466caf0ad95e6195a7785fd79079936a189f9b90cda862fedcb5a369aa1954fc0c351caf09f0f32c53f6e4224549360890c91e5c51532a44fca98e296a6889f9531c52d44e4a98b52245962c5bcb1860d594fc1e4558b12d437c33a619122a49b50cdd))
(pk 7 10 0x3160b12a4a4a861490dd1e6ab8cea8e619a62922aec587d4e2b3e30663a86061aaec0861a722721d627261b3a1d628e618d6c58b1867d115246b455d9f6042b261a72a19ba07f44451c85b02018b7d4815bd5942c1de5bd5930d3934d73)))
(br 120
(br 137
(br 164
(pk 5 8 0x5bc7f0ff2ac63c3326f5dd37ecd86f869aaebe91e2ae5f579)
(br 163
(pk 6 9 0xe768dc134c1cee2834ce71fda555c31268830d6f22c1a30d36256f0d50659aa62afe458568468d16257d7042c42acd55e569)
(pk 7 11 0x2ec73b1e033e4593ec79ce628345771cd63c31e6887398ad4af206394a8583149f17f6cd770d302cccb1793448d08934cb49cec7aae0bd12416939d8f22c31eb48b7885885adeb9ba218f06997a4dbaa2ae5bc1a6204ad23dbf6459d0810689fe45b16ac87382ee469a2bc84598a1791cf0ff18a68b3ac7ad21fe0ff31e9c85f43158b5fc537245e55b58d41)))
(br 172
(br 190
(pk 5 8 0x17b18f08d0a18e256baa2746741464c9a233a196724992f5a546c50d99)
(br 69
(pk 7 10 0x15333228e5ac30c63ddf50d7b062ab60d162cadade9c831ea1af618f50d990674e763d395cc754754c6b8a1a29c868af211b1d56656f0ff0ff216b7a7211a2f439c7716f0d13fc73b329fb3ac8851cc79aa0e797ac7a720689fe9cb160d13fc9fa860c89364e87543549b274bd19132a588c799705d7540c565c31e2cbaa338d2b724681fe24c8d2cc63cc5214d167569)
(br 212
(pk 6 10 0x674cc83445dcc31aa8d87b5436657b0b785dcc350cd10d302de1e9a64698630a2498a9c85bce4a7231e14a18f19c993459d1470ff63c3bc63c8d9a29ca86b9991)
(br 223
(pk 7 11 0x19b0e763c66d6f0d32d2bba7231e4fc63439c34cbd63d390739762de61856830c9d34463c3097a698b785db1ecc82ec2f4d363d3f6446b0bb98618f34cbd05dcc36649f8559a6bda861aa67435a08f324ab50d7b0568bd675910c298a1025682b4e72f5390bd03550b26c1627f8e72b5694fc49)
(pk 6 8 0x63c1cec78cdade336bba7233e1a2c785bd8d0e717ac7a721321a65e8c799f345911ac5dcbd99117b04fc992f591695790638da31e5e86385d9561a65e85a5c90df2acd55ed43)))))
(pk 7 10 0xdf75d4158c66c2d2c7892a9818e1a6c7a16ab8698c5837ed0b3ab78324d363c6b0c79922de45966a9b2218637cad88d9ff55c196b594905a9ba2aee2a86b981897557956c366c4832c5eb12faac6a08a18a1ac6332abafa27e23658c66ca1a9219d6f4b9861481504496a45242b5635f5830bd32a1cebc8324659ce216b5aae17d38ae0844989022ccb715795a547033ab4996548738619ba35819237ade18e0ab234c337c5bc8b2cd53644b1)))
(br 156
(br 172
(pk 7 10 0x1861c1204bd8234ab63c63c68868b7210a33a1bf645f5274815bd0b05eb7e05e93ab79862de30a4e9e613a2e67858f04e9a2b7a16b4819f2bd7730c30c2f430cdf2bc21461830c8b3ccd35a4dd034a468f26282d2c7aae1111b46b02e64591a628f2e78618598598af1b42cc8d34463cc566418aad86759955cdf19b1fb1deb983445a4bd1ac32240892bb8dd856ad21021664695e33210ed28ceb22382c293a0ccae6409ad1e58f34ce7)
(pk 7 13 0x1fe1fec78c7869aee1770f363cd36fc1e6a0af2ad856c5bd770f363cd355d910ff0d30bd1fe0ea0bd0bd31453704e77258f01a65e9cec78758b79a6bb85057708d0298ea6982d238916156698df6e434d7739cc5062869aee7380e737d9f63d415e55b063d6942c1a3645b309f5dc34c0ba688628579a26f805d6ccb5234d375432c688479521b32a4374d137c0bd7241e72d5bf6cc8f15b5e46fd9d34d9163ce755d13))
(br 180
(br 90
(pk 6 9 0x2861c22acdf15b031255b1e698559bea9b220439bea385e4459a2428c58a994737ec1b12588162e4b121a2ad818ac48c93ac11a738c49561892ac648c35bcd351d13)
(br 84
(pk 7 11 0x1a61be17a24c624ab31615b2b57916f31e17a4449b674d354c2342cccb0598ea19d51c30c2bd477548d37c648ca9ba58837d530889c911b2ad530ef0dd37d472c58306280f46295eea9ce3240e715657baa33619d66c6f0c322d6f34d13)
(br 105
(pk 6 10 0x21631e31e18f6756f17a4d8c7b0aa985c87347935450c2e591030b3a2cc63cdf3846d063d4721c15318630b3ab78bb2f451cc7b0aac80d50ab2bdd521466c30d571ad6756f51d13)
(pk 7 13 0xdf1472ac2fe6fa260df176468b11411b428ed69590a3a261bf695597b4d10ab176226564c726c1592ec6d1572b2688ac9851658b01c11a2a3af66fab2a19ba1a22ec344ad8658d167432cc563c1fc63cacb3a9f821cd11570579aaa1ab231e50c5f1470cb18938a68962be8a38a3b7e44c0ab2cc79070b9a3680b134470b1ece94317c6657d564670c1a8e62d8537ce7))))
(pk 5 7 0x30cdf54cb118311351c16f51d1334d731c10e09a689863831eab9a647a92312356e298350d7d)))))
(br 180
(br 172
(pk 7 11 0x3fd7b183183664b19d305ddd52b57b50c0d35ed8506fab631e332d98c78e0b66c5aae31e5dc1bf76d9756c0ba69ba63859d4dc1a6332332388e1734ad0bb93e1a2738df9a688866d572ee3665dd996754327434c1e6bb834d1165d430c305ddaf50d1158ccd)
(br 137
(pk 7 11 0x738df0df5ac34d8f10b5fc37c8586fad61a6c7b1606756f1be61ad61be1a6c79ce12e2de61a164e86187c9ab18f34d0b33437c0c337c7fb56bf8698ce8ad37c624b5062b6618ac49e2c785dcc78e48e15fd8917f15a4e816256d8963c42c2d5895fcf158d410614d59ce18f39ceb314708b58ab8af63c382bc868dbd6156f34d47)
(pk 7 10 0x197382382b1986b583bd8b068a22dea160cd9deaba863566f417b30c30c4dd9d2a5ab655470ce85eb7a2de16f5ed9d6045fcd8850cc79a62f6d5b3abba8ed686958f09513a1c256afe19a1b16ac37c5695e0d79864aa36ca8236d895665d8151d83)))
(br 120
(br 164
(pk 7 13 0x1af0e0a26b58528c956460430c1868d84a8bc996cc962cf865808f5dce718612ae291269a260cfb5eca8698589132adbd04e9796542ac4ab060c308f324d344d995ac1e4c68d79a30a19be34d8d46c1d56bda717734ea185bccbb1a0dd50c9d71418e375737b599564664665b356cad1792d62ee0d323db31bd0d9b7a46ad60d16f55b44d89)
(br 160
(pk 6 10 0x31e6985282e93a16a0e7274812b4c517904a95a8583fcdd1bea18cc86f8e7332fab1217f6cc2545fdb142d8318f04a9922f42f4996941be31e699ce1c9344ff6241761a63621ce34d897258b63c16a1bcc75fd0b44d63)
(pk 7 10 0x18619234a5eaae0324614bd34c996951b0c917a18608d634e72b430c0bd764995ec1a651b020ff5dc2b5ed6351b07f8e7254c6839c7f92a56ac609d7342aed285293ad4855c3449d6a49906fbda0d3ae6f6b9a568eb8ebb3e18f3fdd30e70519fec7b4e0a575467da75dd9d66543)))
(pk 7 10 0x16b37cd598304c9a61a6b58bb8b9989664095654d35adaf055ad659a261ba186698699370285372f5e14440d34ddc1050cdd704b133a0e69925686ea224a8698892f5811c90b15643569b846d5737412a649a6c086e8558c334c2a40792c5c96f430cd355d11524cd)))))
(br 118
(br 174
(br 155
(br 102
(br 164
(pk 7 10 0x1d25f41b15ed7717b2b20619e2bdaeece9aa08997766c6d45dc1667fb56cdafabd8ac8cf8ff5dc3eabb86d5a95f5ab19d5fd975d412a7481756c4b33248519d2a40a1724e933a70833abaad61d2b99de06a9861864d9e21c97957d5ed95)
(pk 7 10 0xe915305a9c2cd966b0878b3a32a1e2195695610ba9feb5a7e1a50c33bd751a30c55dca10608daaea384c90b1b82175725956948556573062cef0a12cd5918b18d136cba2619556462c6557569431c2857565cc301cf5d58b3bc15c2e2acb76cb986a985f87f0584b51c2cd89fb2e7583bc2fa5d432a459de5093e618354a132a1de73d8b2fd593cd57))
(br 117
(br 137
(pk 5 7 0x3d870afe0cf8cfb125faee73837ad58fe292b78d596e1c26ac3854919b19f62ce72fd47)
(br 172
(pk 6 10 0x33a4e9ba0b9aea2eece922069d755cc5dd9d244731570ccb3abb858c8d5cd39314166b985d4ff29209d3759d2542445b839c8d08d1cecc8c92cc2849c8459750a127e6eb3a4a98acb86949d1634e4e1)
(pk 7 12 0xbb9950e73445dc0d239cc566c6545fc4798a618bb8b79865bb2e1ab315890195195584911725a9ce6283fcb51a21a96542d4b9325970b5624950a914231417a9c96a17227e3365cdad385a506f4c51a42925a9c20b539c6885085096a70839c0e72fe78942de8d216a7098acf85a85a92a31575624bf)))
(br 111
(pk 7 12 0xe162c6345d41a4305e365c9b44c03bc9d07927d8b6941e59756462419511ca162c26c26c9f65d1330c0c597165cc3565530e9050ad6ac845cb538419274864aea7f82b2332d49366085f57b05ab7e17579c2d59927c9b30c214ff0c2b1211a3556f0e1060b5e65c9b5ad1744d490618ff3a45f5130619721822f661a265485f4ff0749fe22e5ecaba26598ac97d0910ea8a173c8f2c2ba823dd558cc3314e7)
(pk 6 9 0xa486a8bbaf6116628d21953143143146967cff0bb0ea1424e45dd9d045b2a11e3cb2e61ab20933140bb5ccc534422c050b323898a6e827c930c519c524a39166a9860c35dc5484584596616314722d952fcc539d13))))
(br 160
(br 117
(br 137
(pk 6 8 0x32c2eab6ae609d2fc0c21525c97e0b6952314bf67ce75dc384cf82759b05caea18acfb063561ba314e762cbf16d1c212e3365f8c196ed58d7860daf6accb5fd47)
(pk 7 10 0x142bfb3a1777adab1772dc18b19f5ddab6158906293f60c3165dd9f6ac2dc059996c196e4b8cd8c53165aafeb6866c2f5392d42c2674e11311c2658274b939da50c50f12eade86c439ca9614b90c5385890c49520c1ac25490a1632144e4a931466c58d390e719b62d61073b16315890daac21ab37ac2b12c18c593f16f54c62d7f13f14926ce16b4b509d18b18a5a8d28bfb3a0e70d5392a5755b4bf))
(br 120
(pk 7 10 0xb6822d6d0e73fc5fd3131408b35413617a6e91662ada0c55b4ff06f8d518a6856d4c59f0c52fa5b41aa34ad8856afa62a62c184c418ad4ada61822cc516a5e8314b9ad665836e59b1206593e0e733e4f8be6aada0e209127ccb0b539c196c48d8a62be8d2834a4f9968d8c4ac63a98abb82da4598a04bb060d2bf98a6581aa59adaa486acc508b624e751d13)
(pk 7 10 0xce708debf8708a9a620e95fd7731c2fe61861827c749c2bb93131d9d0b193131430d75051cb55fd1332c44c5b577089b063fc324ef2ec0e10e127d835dc07096ad49d27f98eb98599af2a618aa38899751312264288998ace87f818b5d5a758c5b5833142a47fa8e738ba833a3cada6a85d4ff1c25489883b9130c32cc5ad315b43320dac4889afab58b58be8e960db5384b5524df)))
(br 185
(br 159
(pk 7 12 0x1d602da42b16b099218a39ce93fc2ec3149884f98e32a62c27cbf374eb0c51750cb6c4316db96e2eab69d673810a37470b624686742dc953ac0dd06e9d67092ad88e21952dd7527c0db96e4a9d6739fec1831ce10c1975214ff0ff3743bc33ed2ac21753067f98e6683356d3c56b)
(pk 7 11 0x2b260ceb0c1ada0c127c8b8eb01e4bf5dcc3314f108b0baab21635dcbf3ace70548da813a5b8964a992375970608b54c56d04692a5b432ebb8c11813a5b50c31d273c0e93857758d9505497b254b6aea668e2889b2a0acb0a7faf618319a5a8609c505fdd1614d54c56d3c549))
(br 190
(pk 7 11 0x34a758cd2b2ab87088985fd13314cb161604226628d4b1618ab0830d1365d570c09520cd06907f5fd1332c37450b0219a0c4b52f2a2611b69444d8962d57314f101826297e18ac49fe2ee376186d58c162d130c31fe6f8226c4aee062b56bb818a5faeec4ac217e2dc304305bd0950952e4b53158b3ace751c2a432a54854b127582224a9d66e8c08de85a9ab2b46ac5a982bd837d131bd615893c549)
(br 98
(pk 7 11 0x4fc30c4fccd1471862264f9be5086e9311473ac675590898dd30d1b0ff0bf1fe75a7e5e84fcff226226045b7ab6a8e0b53ad3f11317b30dcf1bc44c9fb460eb4e57739c1825f89885a8c13ac182b699acf85ac4fd970c15b49f16d16d5dd3956557)
(pk 7 10 0x63a7e0ea7f8c08c0a9289863816a6fb2a26cbf031d3f60cff06aade51d1362415930c1ce599fea381d58306f8d216a61a261ce30a7f8cd0dd11319a5a84b8459426a98646838a6aade3a21aa1aa649820bf30c9d5dc9b5257b0cd0df0b5af624cc352444ce708985b06f8b64f8304c30f316d7b5249b0b79be2926686088b14933422c66bca5983357f06eb8aa380fe5fa8e73866aaec58c1809f304bf6fc458cd525312d56d))))))
(br 186
(br 160
(br 117
(pk 7 12 0x2da2da6487f8df2d54719f5ddab1391962ee32da5062862952c298b5b57f0549775b4292314c5adabf8479725f832d7f19f2ee35662d7f5b5130df1fe272bb80c92dd8f0e737dc916d17716d16ec7b925482cce718618a5b4bf4e4350122cc9963fc196f296ed285b85bb1e314c5adabf839ca902dca939da505491e1525097e5cac60284a90739525a97216a17a548284b519c2dc9d29589054863ca939d8b5b553)
(pk 7 10 0x5dd9d2e60ff63cb9ac61fe1735fd6331c31c5ccd50c502dab78de61ac62c6899965a812e628c59ce3a8525613fc898314ff01612d481314c332c2865b4c30a12a5490b90b93142cc2045c4b93142056d2d444c61818a4397630cb92a4e758cdf))
(br 155
(br 102
(br 119
(pk 6 10 0xb5a922b60c9142a493e5d8ad94930c0b722452a9218a1c9654a9b3a508285950609423145cdad27cbb09517a157254a48b59a719f0c2eb9530612a63c9a5674a130d59)
(br 189
(pk 6 10 0x64467d1119d27eb082a59f17d3fc3ba6486399d0a967d7d5dc0b76e5950c3041866daf27c9b37d130ce98ebbad63065dc2ecff0c73065dc2eed784b96e192284a96e4c358d49)
(pk 7 11 0xb1b4e2fe35ab9a8e35a12a33ab8812ae48ab62cd144433abb97aac851d112ae030d9d1e571050ae6122122b0a22d6ab26286c43565ab9a0c96c4528bb861aae16ab1a222ae1ab5dd636d5af1770ab0ff30ca167549111064b5a2ee324bd063dcd74c6b59d0d52ad1156425c214c90b504a8f2529d22ee11156479675492dc0c34441828895607930c305712855931597)))
(pk 7 11 0x1522cc5242a6478a9952738244e73a4c31fe2720cb81e4a5524a130cef56430a14288ab20a52842845adaf2d467c7f8ce82d49f6bd6b5ec0b5654a12a54944c02e4950b7244429ce5a81e5594e4c50e719516f58d490c78c2939314b9565970a10df2d4b7873839cb554d39624eb))
(br 115
(pk 7 11 0x62c2ae61a861fe1472fcc32265487f830d632b2a182ec9f0305712d43fca9584565393157d14731616a32e27ec59925b865cb699254854827d4715963dd30c1a7e5a85989f345430a11a72a42fc68d3f04aa8eb096a4e4c50df14318f25cb7143045b1e1531531d4c92cc2aec7a86b69522a61a2a1a72c88a48abb2e15963cb704a85f952b093931432ac79611af31eab8b085d98f55c177584ff2a495139565435f4eb)
(br 102
(pk 7 11 0x51c51c255cd5659b0778da831c61b364aa862a80c750d9b2f56d75410a7f82dc77a8ed28da825547016167c9527d43735a55645644fd610146e5ac2a390a04fac20ff28c4fc9f214b350d6d6b430c30cef0cb98631e10acb96e5986397b05098677b5e06abdabd8619de7487f8a38fe1fe4f8605ad0c0b5a4f8d52143061fe3bd4765430d9b58460cab86b48565c16b4fcff66cc750d49)
(pk 6 9 0x8985a9fe5643142fd9b16d15950c50c54a8e1591a712c5ab5a5b93e1d3524286a4b062b20ea8eab69596e42dc305ad5854730ceb)))))
(br 120
(br 102
(pk 7 12 0x1712a66742ae40a722ae372292deb366542cc3cc3455950da517311b13e6459b2a6e282f431ecda924d81571ad9b52455c55c7f62cd130419b55cd117a9c94a27e08db224daa62b655d392d4304345390c116a1a29cb36272658528c104f99d215a50d14e5733142fc5984686385b26d49028e4b8b30225716949f32c8d5ccd5)
(br 137
(pk 7 13 0x73ac619634a62c17adfa620bf0ad30c05e97e3f96a988bec885a82f4b562c3042cc4f9a532c102cc96a62afaaba8e1163326257d11718d3540cdb1e6f96a3556b70455c0df5ad9b016b274b51fccb5cc1aa31acd98224b7e2c60cc99f32d6b5cc8b16b16abea620bf0bdb365f4df29466cd567549)
(br 172
(pk 7 10 0x322322cc8ceb2a34a182b8827cc119d1d73057d5240c3665391a550c2f4a4b3a6e83766191a0bd30c28c46b3ad29a252842873863d435f5bd08537a6085f4d29966f59d022d9939c46c46cd10d11160bbbaa388795f59930d3931437e4f87391617b524c31950ca916cc827c9d195694c35ccd5)
(br 95
(pk 7 10 0xe71a5272ad8ca8ce94aa4828cdd0712d42ae665490cb504d50df0892d4a90d28a91e46f49c89cafab18302bfaa61cea385a95b28ecf916629863ca152ca89f839cdf6242cc2faabb164d96a0811a24282745997abe94a18939c51c1e4d6aa6de8738618e756c16a4084955d39314eb06596a32208132cb555c5fceb081292528bf85ad9f1161aa22d9b0b55f54919b1aa1892d5910d50b56448b54c9b1530cdaa64597d31531)
(pk 5 7 0x31a06096a61b362fab182f4458a996a658b78d119b37c15256840a725a9863fd91)))))
(br 102
(pk 2 3 0x13f2cd61)
(br 156
(pk 7 10 0xceaee55c31ed2ab2758b081be17a5ab161d66297eab84e86e599315595f433e6195906747966418c628ccb3ac78ce83d82e6d58f65498aab83042ccbb8c7ae6cc98aac9d6738658b1b0637c5bc4e86f99d0c79d662ab6065afec182f47f85c8c539ceb63d632fd41)
(pk 6 11 0x2d4292c191337413e11351ce73141ce30a18a7397e75ae61ce0b358547054cbd55c1ab51ca997ab08c505f58b51c5c95339cbf14738a292196525c505c95244ce75f4df2d581))))))
(br 106
(br 160
(br 120
(pk 7 9 0x3155b0c586f56b6759f5b45245e9d216d5ac274324c52ac2ee498ef254196b583bc951d5830bb0b334c5249b0116439a6cf9562e6126b58ef674e94c431c2fccb1ce30633e32c6756d5dc930d30c727c7cc27d9f0c55fccb0bfada3525b49f5cc5dc61467d77235495ac2f46586584e88b39cc516b0bd5dc52462d712fcd351d13)
(br 111
(pk 6 9 0x16b4c40e71d56d5845ac1e448a8e4c451ce10ceada306156bf8cea8e708b5a62a48709ce5f8ad937037450afe4f9495ad13)
(br 105
(pk 7 10 0x12a0a14c473aea085292438af1490b5b1a1cec4a7e1420791d7184952dcaf384e90e7147196578bf44c0ab27e989ce2d65c4bf0579ce89817e459ba1660930509065796eb98c230a166116b9972384793a4b516b098b3a798c58c585b58b0955dd9d51ce105256b4c42dc27e13f69c956853139c1975ad313bd750a38b7284356c58a39a12bce744c91)
(pk 5 9 0x18a12616b2558305cd6b5fd133842d62fc899c24898e0ada920a4ad67481c91832ad6b5cd7f44cc7384b5))))
(br 155
(br 102
(br 172
(pk 7 11 0x5dcb497e699c21530b4912619a6778618619533bcf11771952eeb587793e1cf62c1cf62cbf5dce12bc42c0f16750b171224579d22c616b2fcd30bb82fd7773d9d2bce103059d15e859deb98bc8304ceaf26348d0d2ad65cd9552465c37c634ef22462ce118b18d3bc9f0df09f18e778df88734d530638ba0c32849f1c21de07d58b5bc5f90eb59a679814269830cf322c870a131c33e10ec59a633663a7e0b4b2a7095e18e2bcef42d57)
(pk 7 11 0x15303c85e8caa4aee3bc654a99c22a60f30b71750af654d33a5495dcc90d31e60f3675bb0d28e49c20af75c3a4b75ec3a5756556306c4e4b2a5d5495dc31a2b857a1627c37c2eece91a19d5d45d5af6554944d6b1611771773845ec7784d977385db0ef1690bd97e699c25eb3a2de1c207095ecb85785f8af2559534d7752547))
(br 120
(pk 6 10 0x305490ce8df19f17322c6f9ded382aec69824fab219d1631850d35dda923458d955ac5fc5bda1085b5211e30cd35ad5702cd7739c524738a497e69a8e21616b1695dd9d6f439c5ddbd1776949f56513)
(br 111
(pk 7 11 0xb5844a8e488385170b339d6301adcf66c5d58b011ad4b2e4fad60ca8654c3675855ad490cb95e1973058b06e93e197224690275a51ac19d635a51e4a130c0ba9423c986a9aae1a613e5786982ac915e4e139d591172b213e31a31c6243058b026cc53059727d57037942142638ca8698675971856bc9b6a5170c127d495ad13)
(br 137
(pk 6 9 0x2ac2d6ab90e06a48762d6b1955248f059a8e2dcaf177030c9521d57043ad633abbab205bb3a12a509225f9c20d1956c585b9472bce7)
(br 172
(pk 7 11 0xb98508508f202722569674ef0cbb3a5785583085ead2ce8739794fc2ac3863c969674af3842845f8ab823942798b9872462d9d284470694a11842f495224ef0e71a539a558b98e71a918acb844b4a4a9721de5786545f8b495ece8d297a1692bc352674a16542d6b98695a955c654654b495e0a7284bf6758b254e124418e26c33ed381859d224a13bc2ae7789f862d533bce72e4c1)
(pk 6 9 0x3aa9f82454902dd3f39cb93a454cbb8a98b7aee5b8bb86745097a33ac5a8ecf85b93f0b59420d48c24a96e5782ac5b85f926638b32d42fc5784984196e15e2fd7731c4fc142ca9470612dcaf254913a4e1))))))
(br 180
(br 159
(pk 7 10 0x1e262d310bc8ab60c1b5444df62c1de14278b069897e1662ae698b991160c1bec58f319d5ac444c5b069881e6ceafe3860d25f97360d6d3342de60d6d0858d78375bf35e57b3ab5b0a33a0709a61be4daae39d9b11160c1be88834ccd55c33aabb820e6aae674cd6956b62d59)
(br 163
(pk 7 10 0xd305e95e708ab9e6668788ab0789791a45fc37c9b675ad0559be7086f9570890df0df225ab0ef08937cd3674cd5b417f22ccd0951af22c19b5dcb319b5e4bf34c7385f8d7afe32a0cd3056d55c2fce73c51315715770417e3cc9b67444434d9d61559)
(pk 7 12 0x3c53111118633a4c40f1675310b5384d35dc262bbb065f8ce9831830e19cf6756d5bc5b410e6986996d0c373cbf62d5710b1a619d12a8884d9a6708ab9e6bb99a32e01cee7b16b6834d8b42d9d2fc1110cb30cbbb3ab6ade19b19b30c68d775b43346081c2668709a6e797e1cd0285cf274bf30c73c509a605f9824f99a77866817e60bc26649b37d8b55d59)))
(br 185
(pk 7 11 0x77858cc737415e5b8609de668cf8336b7aae8581baed8caaae5786e8655172bd9f1593bd6b0e0ab22b25ac669d22d619a5e84692acf816aca99908d1af65491384bf5dcd30bb8bb9862ee669921130cab32c198e33e33e33ebf97ebbad621617b27c7791aac9e2066ada62c314e760c34a1a521d9f34c34c3bc7899ab6830a749a60648b73a4af31d315ad3f)
(br 137
(pk 5 10 0x1a62ee7381a96256f19f5dd6b28e28ed5837c2d6bb97b34c9d65428e28eb79a616f5acdf23549)
(pk 7 10 0x19d5ec6952424c2ad47024d530c551c8b6b4bd0608c5adaab8bd874d9927c5ecccb2aa4ab237605b487175535645b5ab05a99f5b42eed08cbb3a0c15b49f565570bfa8e19d5fd6b012acf91e2fcd35dc34c30cef32aaca92668b58b5aae39c0973bc5bcd367421ce70d30cd5b4182ddafeabaa606084e92a3358332434cdd87157f1955dd9f5ac27ed19771832f6d28c197b6555952531))))))
(br 98
(br 185
(br 159
(pk 6 8 0xbf07095e16d504254e73acb760c1412ac65427ccb334e15ac19531c2d4709d209d27ccd2ac27ca30d89c23342bce93acff)
(br 160
(pk 7 10 0xb73844a842c6901c4933c416a3c5ad3fc2dc7f89c88275ada2fa16e428cc8bea7213e12a578e25a9c25f83ac7fb4e2d43c47585a8b19e27fb5213931c2740c18d25b93aca9d6709d20c36bc7f809f6749330c69b3e13a1c213ab697e1c21d2789febb82d5951c29b82ee3f98e1c216d24c24ce131cff0c730675813abe88b30c30c2b64f8e93fc9316d2f4f15fd13)
(pk 7 11 0x1c57d44d0b2d61fe0af3345dc608f16659d16b2161862ee6659d3fdd306698616e304eb69c304304f127c1fece8858c09d213ace99a70ab204687089d44de92dc0385c96a5136957d17719933a0d370427c0f24687897a5fb4abb98633e1864f8675c51a6e087882bcb79866991a8b84583048d2fce756539)))
(br 160
(pk 7 10 0xb19771af5fd13044ccb272b68e12f4274748b1a260385ab62c9cada2da899d6738708950858d215227c5dd395b416e429c25f82dcff04e84eafe759c27485b8f10bfb2a6643aca92642dccc828e40b2a0b71a4e15a428e285952a4850275772dd3944d9d)
(br 155
(br 171
(pk 6 10 0xaf30c27d81161356be80cd6f5952fa799533ac0e2be8858c5845b2e61ad6898cf84fd9b70406f48b6fd9d65454dc50710c11390a3305bd66d7d65c334b78618e10df13f3349f5ac42d7d62d59)
(br 192
(pk 7 11 0x1770cd54c654d38584ce97ebb866afef587f86099a15630c2ac2b2ce9423a88bb4e182264b534c2a64e87486390a2b25099a70b8219d51c2ddbb0b8b2a748458578eb5fd1317d1633a454dc51532eeceab2cb8055b3a6697e7f86159b67d7b)
(pk 7 11 0x5a4f16f45f4e10565770ac9424e827d590732b227228e3c91a7499a6187585ecab0bd92a0b72547930ccd3fc336a385649d5dc2ac564c70b4a8e17762d5930ccd3845dc5bc34d7756454844c74b7a3162a609f30c8b65d593c4bd6741922c6ac84e9026185a58b0bd1e6bb83164294e05dc8529c4a9c20df91abbab2d297e0e151d133ace7)))
(br 190
(pk 6 10 0x37e8ba26bf8ac834dc95dd8b0f365d571c1078a2662d571953021d62a5716ac0ff37c75bbe2d46042fceb2a49907387fb0abd819a469e61c166cff11339d973043346f59f58547)
(br 180
(br 172
(pk 6 7 0x19b1bf62d3f60419b69466cca94209f714ca99ac5aae19b69437c1a56fcff5ad850e2aae37c42c39cb593e9f8b78e7aa65dd3962d9d)
(pk 7 12 0x3257754c1bf6057f0bf981714b099d5b5470b5b1615762c2dd817142bc30c30caf2fc28e79827c5797e7090aca87f9530f3177060946bd84fcf332d9d034adac0a8ed699a14727e32e4a9d60bd2fc1d61d673b1603346921460b8ab6a7e2c234a5857703a9ad3056d51dab066d6151c07097ee0b8a5b53f605831c505bb061fe6086957767419b5b5c50e7655850b8b3a1a566dc50ff6b57f51d13))
(pk 6 9 0x5659d0c11d43a46c444cc127c27e4f8758859fe608ea498d897104f8a30eb22dc507591674b0227e2b29cb3a5e8ac84f99a1d227c5653930d57))))))
(br 90
(br 116
(br 94
(pk 5 8 0x85b6a1e2d2ae226e0ff42cf16042ee58ca0b1a14158c58c0f64a8579269bb021615dda53ace1)
(br 202
(pk 7 11 0x3341635fcb73ac184b08698ff16ee093209d31c58c7f0bf96e34ab595e11624cbf0499a615e16e05b8ee6195e6985b8559a60288c21ccc32bccd2542a65b8a984998615e2accd5acc74dc12617f2dd4931c04aab6ebae6d4812aebae60638c2b9b82f08b98d304a8933fc51d4946dc9504e1)
(pk 7 9 0x1a92f62e20d330c5b98ee09322fe1832dd7313f066b365ad37604e101fed4932c08cd0c5857b024a8b59411ec302a3983030d73664c0ad6559c22284fccd0b985bafe2e231dc5704990c092a216505c514102757331cab07b44445385ad)))
(br 80
(pk 5 8 0x50470813f2dd973ac524e125451c18e30c56c9f385391d91117059544c2925a4bea2218606152511654cd)
(br 197
(br 62
(pk 6 9 0x111070b02cd861ae60654eb2dd972161111636d44e5a53ace125418642d7d0e11e209bafe5b9d6a382f5ab16102adc14ddc55cd4144c34413e2dceb214102da885b2a5f44fd73444cd)
(br 53
(pk 7 10 0x578bd5b47088585a4eb384950182e29d6e087384fce72dc5cca0986b6817a378444a7204d3384bf0c30c342cb684443ad7f18126ee29c20d358488873911385a52daa3834c272714e17041fd6d6ac3ac5b4af5cd4144c16eb9830ce12bc4fcbe8bd8cda1669569444cd)
(pk 7 10 0x5a4cd027eb9ae25f87051312a0beae2e08b9ada5fb020aa12a34ce10a30518be384bf0e1254bd1c40b9a827f97e1735051305fae660444c0be6997ee09c21535a433627eb9b0203cb023aad2e099a42b8a0518bf704e1034d137157317d55d39)))
(pk 5 8 0xca8548b18b1a3670afa17a5ec07fae6a098e3ace144c2a409f214c704dc8531cab384cd))))
(br 74
(br 210
(br 116
(pk 7 9 0x2f458c2dc38670b06ca86656f3eaac84685b99a075b16c19c29f816ebb9c2565395cc31c618a48e12dc0af3848593a6985e9e20d32ac2bc6c4ab38430c1867f96e2ae392a49c2ca8508699562c6564b70b7079149184c32bc8d33537)
(br 80
(pk 6 9 0xbb8ce9393ace105f5396a43e81a6a3b3a09baee6389f4e4e144c67430c4dd771e69c8385690c310a9c9d617a3acf15645a4ce8858be8d699d5a4e1444cd)
(br 197
(pk 7 10 0x352039cb74fd831a6708675690bd4e433a27e8893a5b842c8533a4e4d306997a78ab20b70b73849fae60c3384af075a7e8899a139139674e117333a1ce15e618444ce93a5b9d61d678ab22d236213f565c5674cd1641c204e8852dce160ceb0bd3c41e6b08b982dd73384853347d)
(pk 7 9 0x3341596fd495ec0a95244299a066956b98b0a922f4c7384069a8e899c214744c51c30c9f9fecf84dd475dccd0336fcb1a9b8b48c309b9fecc8b5869d6b6153f80559052430caf3359f147306bb80ff46c572b6bba260f15c5591f59d))))
(br 202
(br 189
(pk 5 9 0x19d274af1e22220cd8e48bf5dcaf4dd9d335470444cd2bc334cdb3a09b916cd9733a549)
(br 203
(br 102
(pk 7 10 0x13f5a4b981025b83fdb1384854dc2dc3166a5731576c4e1085a7e525110810b72a411b2ac5ccb7214e16747d1692221861c2888385690922284dc4dd812d27090ace9421561c9384e3ae60d316e3f85b8853fc0d25b8558559a616b1ccc3384af4dce9)
(pk 6 11 0x33a15e0498c2a0bc2749c20a115e6383898634e14210a284e16744458b0a49922eeb99d25b9d60e233a5085b826e3482ddb1504e12bce934c02dd1b674e131c0ce9c2a098e899520e93fcf1))
(pk 7 10 0x362c1b3a0af5042e6d48c27482dd9d2a428e2dd131730ceab2c58a105baee1732ac5ccb75bce9274d30ab9495fc2c2a4aee13f60c525775cc0abb624291162c306c5ac214727434c5f85f95e9bb3ab499a18617e14230c9d3841262fcff3c40d493ae7b3a31688830c69ade3164fc9f0d598e14e274d3385573350b)))
(pk 6 7 0x1fe0e95cd131a10a39d27f9135ec3a4342714e90e951d7b60454cbe89fad22726987f8a487fb3a4fa161fe1392bcd35ed59)))
(br 66
(br 202
(br 102
(br 180
(pk 6 8 0x1610fcac255b5e27e0b993ecd90b4441a6708204e1085a7e4fb92abb1628e28e34851cf309b95e709422092161a4b70579e6508b22da0bda6eb98d615a384a12059d)
(pk 7 10 0x31c384a10bd95615e0bf28cff04e9fe192bb956709d20c927c6743fdc16053f0bd97e3fc5dcaf1490bbb3a5b9a62ae19f5dd496f4316708709d210b25c3cc85aae6482bc748ce89270842dd9324a17240579c264aae1922f67f8dd9635ad496c40a142c5b8bd874a16648aa142142558d68b9ab25b8e28e9325c10af16e17e1922ddc331c386638a127ce160537))
(br 84
(pk 6 10 0x3859d034dbf38437d8b2fc16e18e26e5b8d6ce82ecdf0e116e69b168987087f89b90b3840b729ce162cbf06585f9c2137384d351c06996ed8b1628e09f4dcb70a12042bc6993223634ce16754144dc9)
(pk 7 10 0x17e1c2282ce8b68759fe16d3ad8b2fc0af5cd372fe17331cff0bf0bf2dc69a8e89b5a38a5cc5ccab19738a382ce8708859a6b9b0222232e558709bd0d30d365d8105f8d222618b73d6d205f1675695643fc3fc37e5dcc7384ab0eb0f30ab384d34dc2eea487fb4e0ab29263831d736a4e10e11a134db1504e9)))
(pk 7 9 0x13e1921567391a17a2e64442f59b1a4156df8bd234d30b697e3a431c6081d4c928c749be7f8698df0d31be34a34c39cdf6746b159085b52a09d28987987984699d2dda51395b43cc675a509cab2b687989c99d694272ac8b79733056d1acbf0b685b8d673a263a4eb))
(pk 7 11 0x1a65787986f9fe30ca30b693217a7889c8578f12ac1a6ac8491810af564996749d2fc5dcb9839c2bcd32741a65e9e25587585fa221594fc1d69fadae68af11318615ebd8cd8b5ae6b69160c31a65697a6081e2c18d29d65f834d4702f4f142d4144c13211111cc11731375dd391390bba724cb4a6984c8568993c4222e098285ab2ce8d610b09bb026f851c272619a66f95e1e62bc13934d9d694eb564a1)))))))))))))))
(vacT 153))))))
(vacT 131))))
end OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2

open OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro c hl hr h0 hc hne hav
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst F
  exact useF (by decide) cube hq hl (hl.trans hr.symm) h0 hne (not_goal hav)

import OMAReductions.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @wholien
-- The progression checker below is adapted from @GusEllerm's #357411.
-- The search tree is new. Each node splits on a cell of a 17-term progression
-- with few possible red cells. At the leaves we propagate both colours in parallel.

namespace OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1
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
theorem cube : ClosedP 4 [(129, false), (130, false), (131, true), (135, false), (126, false), (144, false), (123, false), (153, false), (117, false), (105, true), (75, false), (77, false)] (rootF 4) :=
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
(brp 75
(vacF 75)
(brp 77
(vacF 77)
(up (br 141
(br 122
(br 97
(br 175
(br 156
(pk 7 10 0x4799a13a08f1cc4099a5b959061d4d36c31a6db165645642b45d4a936c6709d0374db3e429a62cdb0a698b36d87254790dd69050a9a274284284930ee6d82e4950db3742049d047dbf2544095a3c98e2b62dc19a3524a96eb38c38e290e0a92dccd5b46cc6cc0cd61dc550d6d5d4b5)
(br 102
(pk 7 12 0x6346357d52431a0893e5817042dca3b56a68cc811e374ad51d811c11976446ad7753469cc88c8a9a286bbaea14e17652429d4d5642ca508c8887534db634324a38cf84689e322192c08cfaea478479595dc29d8d5357b1b423c50c37549204c68176bb85ba3ea18c891f51d752d42846a85493123e53852414e7c8a68c628654c6936d8d06ecbb50c2054d5dc36c14c8105e4a10332b5430205792854d1dc6cc5d49551d1f23d57)
(br 120
(pk 7 8 0x11ea68da17d29abd83785357b23d575640a12a56904e99955c5eab217a2e209d6c48914d28ec8aaeba90e30216d23d5716d08f225690bd91ea482a4a70508ee07729d7b1b4284284a71750508da5e91eab821c1bc892a56953513)
(br 90
(pk 6 9 0x3c85dccf9763882ec498f2b6a861be5b5470a944c1761765585ddb11972f211ee69564387c8bb0bd2fad296f0bb063afa98b0e4aa8611f2a423a439be1be11e8986cc8f05591e3790e47d6d51d75)
(br 84
(pk 7 11 0x56af2b68b3b7219b5b51f51c0e23c8db0bd1773027b421c12663ba64eacebea8630e2ce63861dd3226c0836c1c49531ded0c392633ea38bba2610e10e708438e26d8daa682f68e8b3ada2ae8fa8e06f21c5b4262beba644a8623e31c31da717711f5a4153204db083254c776cbd821c37b722ae8f8e606d8cadc847d91204126378872f48953575)
(pk 6 10 0x56436dc10bb59c356b38e61be1cd7506db3e30259c36c604951811befa8e2be9c2a188f9cf09503892a1b8cd84ab8a67cab8c22b627b0219f336898b68e2b78438db37d47))))))
(br 180
(br 111
(pk 7 12 0x4e8a396a0b927428411e3793aa390e28a3029e827ab7ad63785581bcab04694241a7a14216a18a23ace0891b45aaea142d190ea39522722725081bc6d05708e3a85682b8ea508628534225752e46d21ca9054d1f51454c6f08f95a0d238471050804751dad59c6d1a47caea47814d6f0b5a8ee1851d675d487274db)
(br 143
(pk 7 12 0x732b54718e564302a3867d4756c5142d44e54d1470c0a8ecba8ada81976adb151d851c42eea68ad27228e17768dad071286be93aac8a186454d2a49c85a9392f5752542742dc2dd972a44c56f05a95a2b29c854854a9a1595bd398442ca4e5a31452da67d671c44e430e9c97abaaee518286ab89315729ca902748f59cb7a72039b9e65cb793a2da17965d45145614a954c1cc0e212a5b8a28951d5812742dca951cdb)
(br 183
(br 173
(pk 2 2 0xd1953)
(br 56
(pk 7 10 0xab8abad60b3a62cd8acad630a59d8754c6bccd8d782ad672bcdd51c4742fa2ee4aaae9e82ca6daa6a18ac8b6b3622623a54b4a1060f23784a91e4e8bb84395213a478da1672bc2fa9e8caaced896aa382745b46358b5dd5915954d398444e459d530e08ca93d50d476ac2a453aae16b4f44e55918535e66c1815f4c2acedfa8e5783029e8655ab336b3a8e16d5653923df7)
(pk 5 7 0x51c9d11d0b29b6a188985e91ea395a068aeeac8acaa69c80f2448ee28e2b454d3923df7)))
(br 87
(br 163
(pk 7 11 0x65c6ad7703894244c44d855ac5ac041a26c2ad612abbaea0f83c56703c5676f45a8e08955ec710789aa2ce1f21ad4f5676c47173c3829e8705b159c5eced8644873c5755dc10e1d47c93a1a2789bacf81c4225672a403888e37ace0d527459d5b1cc05b87637ace5492a02d49556c731e215b1c41b5671675dca921dbf)
(pk 6 9 0x2262ec2a421cbb4f4272a685ed3d13155ca7050dbf59cbb0a28cda86b39ab19f14d316b594e16b6fc9e8a1843a72b3977088d58c89762d650d9f5d577))
(pk 6 10 0x1c42eaa38e61915dcbb1570a39c215a308a3824ce117ad88e2c08a28c88c8926bb9764e85d5471572d65d96a14d234142c88c8b665e85d5430ab0bd5d547164f1)))))
(br 190
(br 163
(br 162
(pk 7 11 0x68c3e44a89e93ac082b5e309e8aebb8ce84aa9ad199a34a2ced88f18e091355c59dc35ac1c42a412a54822467335dd5dc6eb3e30227a548362d291a17b2354d15a66b7e57867da309503b92a3cb0208d2546d9521575b41dcb70d28f268c6948d02bcd1225ab23ccd47c092067334a923433459ca94f4df)
(pk 7 10 0x5d4f11a333a09578c2ac5358168d9f19d0b3b2aa18ce8cfa9a6e95e37ccd11f0a18dd04a8ea2eeba95a578a68bdb3a286ba8e98e98ba92aeaa3e4799a2863a63165ed7723c5dc2f4dd19727aad85684c9bab895e78aae0caba6b594302f5c923c23c2ceb792a288dc85496b5dc894f4b5))
(br 181
(pk 7 10 0x2d465c3c45d97a19a0a9704a1176578e997b19d7056f55c67c67d6f16f4c455c55cf10b789e8b7b36d7aea5a91ea489e8950bbb66cf8df17519f29c366bb8644c6b7e2ecaf55ccd0cd19f29c226322cf8bb2bd573c54d05a85a8349126697617629a6691a0bb2d466a7a05dace468b38549329e855c332449c359cbb6bc2ec2ec2eccd2345dcc58e1ace1ba4ca7acf95e16a106548204cd3741b65d8ee10e56c36c2a4872ed6737d45)
(br 187
(br 183
(pk 5 6 0x33a2f6ad84a99d55c6745d4b50bdb525d44f58155d43)
(pk 7 10 0xdfab22f63c45340ae668bb515e30789262ed4359c1916cca70665916cc254c92ed571671572ec5346c5450bb55c3225db6632a2ed4367c32219aa293d6cc322d98b2a86152a297619a14d3354527aadb7e578518d181ab23d9f6cd5733434eac9870ccaea10628c2b4225a9040b366ed7523ccd55d431ab04692a5d859c950b728ca906c4777fcad8adb0e1a75641dc112d591eb3b3e0408ee0ea204a32bc6441c1534772048f55ccd5151f))
(pk 6 9 0x11f59c47d571671495bc14d15d9f0ad07527423d4d47d573340a113a8f8a911f37d670a702b47723c4e8a947d575140c75141dcdf59c175335495bda7))))
(br 120
(br 205
(pk 7 11 0x29c534a302eac8a8ed997a04eb2aba81e5475ec590b5a7a4c40da4090e09d06aa7a5390e37851855a8e19522451aea0ab1b45189c99a06d2649c8aca625ea7a47ade29a29a29a66aee2da29a5b40c64795666a8e0c8b3e0cfa9a24ad65381429eb222ea0d1534b689233e29b66a3aae14e2b2b79465788985654916751c5ed4d1b4df)
(pk 7 11 0x55c17a49a9a04e8c09c11b5b32f5470aca722a61aa50a7a15329c6f02f44e5a95dd3d0c097a33abbaae17b27a3683356d27aaba8e47ade0bd31a1ba9eaae27a55c5ad4d15b1c127aabb66bb859ccd14d3741bc075344cd23c2a46e942aba8e578a38a695317b51c6d37c07728d5314d2ae2d60bb7fcc8aaebb91e08993d5ac6d37d87))
(pk 5 7 0x2a62ca6346f4e42cea99430de5a819aa2aae1674e428aab94e286d39b68f8514811451450812accd5acdf)))))
(br 109
(br 104
(br 180
(pk 7 11 0xb91ba4286e95214737433e13a384a951c0751b4a9534576240bb534176a690a36819d2dc955342262be1b34fcafba6c5a9a48a7228a07323c9314728ab5850d6d18f28e49837d452ad9f274f91870715b45b5750df05ba9a3887bcaf926ba8b682dd8f67414d5146d5e45f6cd53)
(pk 7 13 0x474474c90850ab14e1495f48f5d41575f57506ea8629231aafaeab68c58ab15f15f0816c41024282187a48b2218abeaeaa69f2156156c684785bb1a39aa666831ab6861d670b685d86eae6c6b16afa9a7c86ccc8aeaa9a7208fb3e66867ca35f46e82ce5ba7e14d2dc55cef5cc2ec258a30950732042dc893357d3e41de0b73351f6cc47cdd54d45))
(br 111
(br 180
(pk 7 10 0x2da48857c8727454c4f454c731d4037b1e5ad1314715f06f59d751cc9d354b304888529c28414236b0a4784e49d14214e1e53f21cc511304eabe5d86cc872ac33e30a54c4e55f6ccab029a50ad6a38d694d0c6b3e7cabe1124e42a4dc8c2b390eba85345ad4513d5bc51c62d1f23c750274531450c613a29bb6a38418a293a5d90e1b317c0de4888516705f23c6d21cab63cb9)
(pk 7 10 0xf91220c5534372b683f8de4885c8ad635391430dca8eba81793e5b36e42ad815343543549cb72272ba80f91854d60404394ed9a9aba90a4881b4b894e0e60d614d5942453929c872ad8d3340a12accd059cc51dc7c8a90811b11dc5483b9f20ad2245ac73594cd5157d))
(br 83
(br 195
(pk 7 11 0x1810f93356b534ab823d4d1ad14d74d3957c5342055707ca9a1ad534535d34e55f12c5d43222dd69534334a4b821ba534285c10ba8634913354d0e9b029caf2af82446aabe8f828447ad61b35b470549010abc97266a9aafb3e2f8ab8d3ade0349664496557d13)
(br 181
(pk 7 11 0x1f254c03d534f922429a31a67c5f0c69aa594874fc1baabafa1715d429a5c8a693f0ab67c5f1491d32ea16ec6a9a899f22ea0c8a9abab722da1917054d634d557ccd0449654fc3bd7d5140892153f13f1473549d14d1125484f5131923885355f08719133e23a439529fb860874fc38e9f857d133e49d1531f2224a95d569)
(pk 7 12 0x2ae28e2ae7c99a1120aba3ea68a69654fccd0a9ade4fd395cc5945bd3907c93a27229ac89522b84748711f54c47d4770c152ab95319b326a3aeab48ab8aba8a16f336a38d9aa62ae10ea9b862a628eabaeab48a485d54d2ca9f9a71390c0a3ed9aa6b9814d604cd17462d3908503e54d6045d157594332274814e5a9049b360cd272cd9562d25351301564299a2eb3e07c9910c88c8b3e558da54ccd53454d396cd7557d79)))
(pk 6 10 0x1aa04290e63d3f0b747d4d18f5f424cbead617623e4781ba7ca7e1aa8fb52226c7b0e0b3aa6a686449131aaf85b55f1531652daafb6603f8dd534f92cac591361d39))))
(br 91
(br 90
(br 124
(pk 7 11 0xb38cd5bc59d3f06ad951392eae38be3663353f0272df89359d45056c6115b3353f08d5156b2bd730a49475d451c5accd0af63d455f454c5acc78b5a7eba84e4af0850c9af249a8e2de5dd5359c31ea282bd8f51d135a42865b5db16d4e44c4286c3aee2da2a4d990eba8b494944c3622da9c8b5859cbb61c50dab14354d7517c6c462cb6a723662f22a6c8b0e36617715d876d461d675d48f3355f)
(pk 7 10 0xb5b264e41d757d3959c5bc4e4272a2aeeb393d13d15f59c3354c2debb817a54ad22b60fea985ead29ca7a2b89e82fa4795a1024aaca2262ee2ee44d475f49ead22862de9e823c334892f45bc23ccd2045242dea1aee19aca1c72eea195f54d7532454c2a5130548d98596c5474f450c27eb4a8e54c44c17c89b0eaf8a98a18548c709550d3157db50b4a8e4c4cb5d51d))
(br 104
(pk 7 13 0x8d2ec3742d2a688991a7c90a11324431a5a5bf2b2a98ba8b39530b391eafa9a2a65a42ea6441755dc5d5a48f53415ebb94644c913e53911d1451452a6a6ace2bc2a647d7728c14d5a55f44ca9053a7e16d05f0e6a2a7e29a102a28225455acaf5cc292b7828c890b585ac6b22545081534952bd7d061d4d21422446862d4d2157b023d4d5dc1775d54d2da3281858d18d0bb4e56d2349157ccd)
(pk 7 12 0x3794644c59c899ba2260775ac0a95f4af13f61d67375451451b75dc19a1fc6b51c5ac9c94917b054a7a27a38ad2a385084c5c75cc13aacad2a9ade2f60335b75d5730ac9a562c2b2dfb66b4ad69f8cb864b665642a513048aea31a09fa9a5d42358d3e4916e4cd17b14d1754fd6905d57b13f634d50d99135ec18b4fd4d634f93356b11d085534988a9aee44c3e412c5256b1772d62daf60a9aee11a31ac885e4655d4853e4913358757ca7)))
(br 85
(br 100
(pk 7 11 0x8f14d0e64a825419117d531b54d5a4d104f57b254cd13d0b315919f30ea68da538a3823ca3534d10b4afa2d2a384ca7a22857857c73044ad23694e6a843856853a9ab4aa6788bb8b2a924f416f50d531491435dc1525ad3d51d7d15357d751670a98d2abebaa86056db17551d04aa3a23a428a95d5470ad9475d53d5a4b5)
(br 106
(pk 7 11 0x1965ecaf0898955ad451690dd5245ad590599e23782de215691e2a9827aa290a3c56b3bc1735dd5317b51d1f14714d1b35e45a4bc97521c898a392a7882d64a88628e8f99aaf94e05399ab58439de1455aca38c396b11f2d2a3851d7b0c69475eccd57db32ccdf)
(br 112
(pk 7 11 0x2357d51c5f444d4708985785792651d671b54d2a425423c51952a282d257b1e29a89840ab29c8b48a3b3e1692e4870d1068ad2a284e85b5b357d3956454ca3816f51d1d1bca94f4df16717d50c1fcbe8548c491a38a6256d59d4704aa8e2b60df2a4e0a8ec4a7a1520952cab5a7a1be0f95adc516b15210e6fb62b3a8a0a9a7ad985a53d0df2be024d452bd8d1455a57759d8f4e4b5)
(br 124
(br 181
(pk 6 9 0x1e57d0bd2e666aeaa48ba82faba91e0f22621816348f57ca70851225d423c2346b039b3e53b1a6f99aa684e868a9a0c997d65caf05796a3cace16a0b9344af059c8d5f4df33429c067dfb5cd8f56caf44d45)
(pk 7 11 0x33ab9817523d8f2d5430b50be99aad84c823437e66afa4786e9690cd5f4af345675144e45381692bd8f4e40518d64095e669a2a68b381392d46f21c16f29d753bd731752ce1972debb8172b39be43b1e1392d413914ec3aea77926b4aa6037d7550cb51430c6af6a699a2de0a76cd870b51531962865c9be43829ac79be2fabbace29a898de16550c08937c5b4be96aa1837ccd5357502d4cd6cc61c535b15dd392055f))
(pk 4 6 0x4790e548a38bb1432a651d935d4b5)))))
(br 73
(br 175
(pk 6 10 0x10ed48549470474732a4d108f11d17c5dcd79475f4b50369520950be8e97d2d487324254d514d27230e286be8c582a4875b5392d4073322a6ad22fa29a4c9e2021cbd2ed752d4c91aab3814ecf9aa0c6969354f15ad59)
(br 163
(pk 7 9 0x2d6bb9923e4b55d42a42a4b502d457952b39f2a2817a29d9f4fc59c27a9f8688fecf99278833a2eeba9526486593f3e46cc6e56b10a10647c2f242b1e0fe2f45acf95d5930f91531f24781f2bab3e1f21f242a7e439525a84e854c7314d34a7082f4b508f1752bc6d0214b55dda53e49534569)
(pk 6 9 0x324a90a91f20b3b1a7ca725a85cc8717917307c946688fe18156427253ad263aee0bd3e42f45487c94629d750c94f5873bc2d2648d514505a9c2325775e51f)))
(br 169
(pk 6 13 0x145354648644f15ac2be2d606d634f12d2b79aa15f5d43bcaf99a00e0b92b5aaec8a7ab78baabe78992538a29b32ae0bd1bc5d4c918f14759d695bc3842ea66992af96a145159314d5051c435a45a8cb384df)
(pk 7 10 0xcd04796f5acb53257507306e9beb3812ad896a70a8a05a99216b29cd55d55f0b319f29c4f455db119f1b15bc0a9535b155ca723417a48816b1246f2cc5b45095e0955aca755cd53c42cc5bc2be42aeabc827a78966b58a686d12a06d5acc89526482856b16b2e25488e96702a59f23c8eaea6483785d0b38e2214af14536610a3122da42b36c784a8e2479c25a8b382158f2d4214af06586ac4b2bc2d4658b69452bd9b59cf937d69)))))))
(br 142
(br 111
(br 101
(pk 6 9 0xe399f02ccab2c56951c0b35a5930b30b4956cba2ea98166d98e60b51fc2ea0814c4b514d15951ccd6cc732ac1226682d4c90cd1492d59f4c4324c521d5f)
(br 87
(pk 7 9 0x962342645583b85659f234cf45c0c533438adf9855155951c30a18ae38628f20a967459a7a14e1ac2a4c52c5475a42ba5a9411430b5524326b0a82c7819a5aa9216a5254145c2ea4885fad21d22d2e994314c1d2ae9812ac27ab4b3aa3ade28a524c78a29970574b55256f0ab28a67423d4951d7d0384a96745341625da8a38e06f2a59d51d1714101bd456754730c2e4ab5a56b)
(br 164
(pk 7 10 0x33eb585ac7345c264c30354db1d2b786a8b55ad410428634732f66a982113574b50b53e42144e83c9221620ab214c959410e2a98d0aead63b8325650c3b8eae98d214b53355f01d23291a15630d7b3341135bc72c55abec6889aba053896c6856819ecdade30eafa26ae8ee5a8ac8598cbb3e09d3a43a4dd61d6b5157d)
(pk 7 13 0x5ad6f2be53863d5319ed98af8b79b68982c5d32a629a5f55f15f1534f457d435bcc304fd6f09114527e1b35143669f8e085fb661cd456fcad36c1a34fc65d9321cab5ac17918a6d98f6cd535a414333c27edd86093243b1e0ab334c957c85))))
(br 112
(br 162
(br 160
(pk 6 10 0x2e69f81c12c54756caf0cb6941855e55b1c112a11e5ccdb5a46145ac6dad2050956c2ab6d290a0a65acb980cb9b6b594219d5e5475a41a2bc833abca8e5fab6cf9520a98285974fdad5cd5d)
(br 180
(pk 7 9 0x5acdb16b0b5ab616b2a6c09265f85485ecaf6054730c4f4cf865d8117ea98bc8bc86eb3a63ca1196054b1ece8c882a4dd4f4a106eb0233acfad657a8e8b85f979322087714a915316b67c54c64c85645730284dd3264293d594b5)
(br 185
(pk 6 9 0x1b65ddad0adafa0548cd2bd6b05497e6db3e2a616e2bccd644d115313f0b733c54cbf57415a2e56b066aae67b3e1775e419e6682fcc7b3242aca30e33d53644b5)
(pk 7 12 0x2929e96ab5a7e0932a68b8c09860d625427ac0926b597e30e1176cccbb3e19a0468bd95e8b99ac782bd3d5ad6503895e3a42d4bf07493a2d5b304f5d35ac275176042c42546ccbf17417e16abbb92569521862f22f651a8e2f22f26181748d45ccf335570a38cf18719e5a9420c317b70c3459351c33468aee578146578a92dc3624996ac7ab62f217955c55cc097e5085dcad1853a4af05dcad334274254c33a5af5757d))))
(br 174
(br 137
(pk 7 9 0x1570cf5cc0feb995705a46f1fcb757c2ca0e22b4b55f416ab7ad609516ac6855daf10ab5861cb505096a2f6678fe5babea48b597702ac7f5cc30ac69495ad5f50413a4a8da8ab8a11a55bd492d433d410e7b020b6b562f2d1adeabad230a0a690eabb2e17970cc0b361b52d58b57d47)
(br 116
(pk 6 9 0x852340872154914730ca10a0815e29a2e50b0a16f504324524a11495f4284dda82c292a15618e45ca13549d0a38d4abe4a82557308512aa382fc5790a6354945ccd)
(pk 7 9 0xa092a0a12f428419e5092a5b9aa1d15cc24d3f1170ad0d792a67abea496a29a27e10aa496a2ca0e290a5696a6497d14d13154c2925a8524b53255f1615f5ad3344fc3024fca4b9227eb28ea09f94123c22ec294243855ca6ad22e6a0b16428a483344299231616648a82b985f55714118934ea48b4acab7b7609fb16ab8bea9214714760569615c9254db)))
(br 180
(br 90
(pk 7 11 0x9e8c893d5944f4af059a7a5e81aa578d2b829eb2609527a51caf147059a8eea84f47159451c51cab2d65785adc50f9594a15bc56c2264f5577a444c10210249abe5fb9ed28e616b2fc322afa7e2a62dc5ac56d8f67d411792daa381615cd13504a3b2628e043942a3a260da2f4504a3b3632a31ea085ea8ead97ed290a05d27e1791795b55b51cbf0caae6050986aba8e89856ca14f4a9)
(pk 7 11 0xaf1811fc614a167d47031e3a8de578578c08e65086aaae9e8195255575bc142a385092ac098616b1474f4af13d030b0a47b1e1896143aa2f53d32a2b6c2b1e17921436d9f5cd6f09e97a185214adb1ed2a820b9a261ba29817e0bf2bc6b51d9f45c2cc67d610ada8ece863c93226ea811e499b644c9d098ae62824c517214956544f419e15a21942a3889815a50ab69e810eed9420a3872ce84c469274ad2542e6695131470cb44c5321541614a9))
(br 102
(br 192
(pk 5 7 0x32a4285f85acaf254e95241d24a93d59409d2bc1dca35f45f45bd9104a8c957d4d0bf0955f53d594c3)
(pk 7 9 0x55c55b2a0856955f074aae2ae5aafa18f5f45f557191186b782865696a31e2de2f2af986bda920772dc6a4b586cd5f2dc854fd65015e359baa682cc3a49550c9e833eb999e17d5943559f5bd4945c09d55d7d19d16b3a457d4d5942dcd530c33c4fc9ead612a0bf24452421d61255730a1aca1aa1ba254855255f2dc04a99ea19495857d2d58d))
(pk 0 0 0x0)))))
(br 116
(br 174
(pk 7 10 0x6056532418eb2b0a4fc6146d4bdaaea3818e61af6192b28354c333549057a7e5dc514cf0ad45c33c648c6a926681a55acd51e42cae3a2e50ae62c2346584951611612bcc509d17b0c32f6ba92a2c262aae06695e0c35eccdade2f65955f255490ef0254792b410e62932678678b59472bc51c694bcaaed7986a2afa07336ca28519920e60796144a9922d6284d552541)
(br 162
(pk 7 11 0x9d2a60a15647c99e1650f93ae9f956b58ab8195c160433c795f41cc4fcab61c0af3145aca38d18ad16b3747360415eb59760a32541764a99e608438c68bf15eb585797b51ccd5f4c30b9830c678f25d863d730c7ae6dc8694795e48556d41)
(br 102
(pk 7 9 0x2dea48b795e1752542eaaf90a1422924295e648ba8c6a922ea5255f3542ca10aaca8615ea4856469079314314175571990bab291abe99e1470a31a523d6f08d15a6782057517511a4a9422b634aba84688131455c63455d4321c952bd7d0811492ac374a386a965524a157cc3)
(pk 6 10 0x2be6e857cdd59405f5bb0beb76508e2b2ade0635492855f0afa86b2b024a8374850c9a860edacab7a924a8428db06394264858818e3aa9227ab29426e8a3861873524058926afa86b292a1432b215f50d6521cc560517))))
(br 119
(br 102
(br 139
(pk 6 10 0x28c8110e0c78eea182aea28ba4699e142254c90d99aa5641a155cd567c354a1055d7730230e35e4aaea5086d8678db604c55340ad2145f17717b0e6ab94ea1ae60c61aa32c870b106a895284c929d5f)
(pk 7 11 0x50cafade31629abb8c5851479234524875e421cc908718a17755ca4aba04a91e50992af8af81e41e48d17464aee12c28c57c630a4adecd90ebe99e1ef55c32455c69d4320c4b1432924383a8428584a68bacf89615350c574b296b4fc875ccdb0a30258ea5382b5495f4d1))
(br 162
(pk 7 12 0xcfa2e1b62a6053448abaacaee6782a57310e050ad248aca6d94e0b590ebea2e6285088b93a64c274498558538bf28424c539726d99321454c55c54d7336c5ac695772d2acaba6a817655845c735f4f9056a920472b419361d531cc9336cd1)
(br 174
(pk 7 11 0x292b790e2ae39854c9fb0205eade4394655dc907302a6ab8e64a99215e21cbd5d4142498196af9266a810eafa7e2ae5cd4d5d421c284b4b920be98a3f8b4953254c90b489524cd5066d5f6142d2bbae615f355492ad5915717d0a6a2e5090e2de22eb989fb16399b64e8678a99aa27e2625ad415d40a11aaafa7e0509aaafa92ac85940e66aa925085e8ab9aa16b2ca50a7eb48a4845c732854136c91)
(pk 7 10 0x328cb14e22e36c5795a17b11755c73254c902ae398de6d8286498ca4e8398af254d11432be0af1530da438cb1d5412f46040a1535732ac05aca14fd7321cdb1591574f43543543545f1f2358ba8d52854d45c5ec2a6648e615707cb2acf8bcaeaa6817aabaea9ea2e0cb2f4284284732542841ccdb315412a569))))
(br 110
(br 102
(pk 7 11 0xab70545534215a50851735159508d0ab16e2bc95344534254255815cc2caafa928b8234a70b508d16b1aca72158b0a2a920204b7254b514e42a862861172a433c850c30db29c0db6754d2a49560436c5f8156b594eb9831e4a88b91a08d29c5d6757d514c5)
(pk 7 13 0x6942159514210a6282554d45c6442dc43abe1a5624214c551cb50538a955c61d3f16b0c7ad6b4b920c3061861ad22798ac08b48c32ec2ecb508719e18a5795214e30cdb0b59172a45a42d6b9aaec584a8539760a71cda50bb2d421c4c8af2a4c52fd9f05d9861765a85ad5b0c0ad6a3ad217ec386782dcaf5ad7344d45))
(pk 7 11 0x10a13f09fa9ac3aea5145d5cc21c21c9d17908521c21d4d08713f21565514c51570b2aae678ab9495bc524a98a48baaa655ccf1912ca2ca2ca654872d642a7eb999a28e292b5833462b7aab8bf0cd14355c25466a92b785484798217e17555ca127414255c9d01cc9d24cbf3156930c09d515bd06096b5154905f54552418a0c1274732fc935ccd1))))))
(br 158
(br 120
(br 106
(br 97
(pk 5 6 0x4397e50aae1420591bc4397e48815e3090617e11a264af0dc28420cbf2457b)
(br 137
(pk 5 6 0x15703a97e5e8cd8645575aca118f19155cb30b485e9223782556b2bcab)
(pk 7 10 0xae863c31ad6574cf14732c28e6f8b88abb1ab5b222f633aae82cd8f37d690950955dc10ab582d6bd92aab99e0bbaae7782542bc3797ace95617a13212a53aae679220955ac2dea99960bb996ae9412f45742deaeaee2d62debb99eb48b583048966c382b5b220acadec8aa6ab90e988b782fc65aaea385ed3f2ac0635ad570aca921660af2cc8d55d7b33c32c565571592aeb5b2261ccd)))
(pk 7 10 0x28228254d3115d282578a98af3345745ec54d6f1415d5310c902c4b36548509c91a4a99a678a396d0a1047b5ebd8cd9c56455717b0a333421c0811648f14728ccd0ab99e989425e815a478578535472fd592f46040bf10ca12442ee478bb95e04323cbd335751d4c3))
(br 160
(br 174
(pk 7 12 0x2ca61a2630e0bd3bd770bd0ef077ad2c3acab583a4b506fa2eb48db0b59de2d62d67496ab2ade9880fe2556f2740cbad6c59776fc5a4d8ade18b5bc362b7b0a074419675bf18b5bc9125436256aca5e8b59471be2d2b78a396b0df16b51c5ac284cf5dd9d06356b28e5785f8b2ade5eb16489aa17751c51cbf0c90c592aa3ade0ad0b7a8e59adaa48b78678b4b0e1aa6c59b5ad652d4e1)
(pk 6 11 0x44966262648e92d4005a94267b1e5cad68993137c62c5ac5b54761451c2daa3ade1666f9aa2b63164a95217751c28e478bf2a417ab785e86956b2855b0bd1771772bcb31772854763c5dc63d5b594b538569))
(br 180
(br 112
(br 90
(pk 7 10 0xc31c4336d2adebb8b08b7b12059c9530d5d5dd471472720a291a598b08b11b4df15b0d1adaa397a0df18535a9ca2e0a916267ab61aa2eec4a8e50b1e2ba0cf14c2f4c316b2eeaeb6a0c592acd8be98618b68cf18bb8aeb3659ac2047b1e13168c832a45dcc5abac4b4aab89c86fb1e2fa2860fe61d5762c37d4545c55c614c58c597aae8b78c2b0e0c4b0eae8c2cd86f962b586456f1ad2de5760116f2ba6a81a36b57d50d395dd65)
(br 106
(pk 6 8 0xa382fc51caf03a92a37966ae86f80d6578cf5dc6faba488a3856caf17a09555d175bc30c5b85e8de4fc51c1baa3b0a3162b6cead657aba01ac6f2ccaf37c9d)
(pk 7 11 0xb28605472eeb38c086049d5740468aa50b4a4a8a1aca15e15e0af59ccb66c714b586056763cb1012657ace9caee06c59750c795954545c0750af09333c95285390b715b28a167316c08519424a95e4e98633a2bc5ad8b14702cc6f27456539235170af02bca951d5b30c2841426185cb0a4e92a16f19d5ddbb0acade3628b8ac97757539594bd)))
(pk 7 10 0x9516550caf1652ba2caa18548875f53145c22ea288ba862ca45c45c5adc35742d6b28324b5aba8bb26989aa19e16298850d650b14c46d1661654c4c91470a10369122a4b102c4af63d1333c51427450a8e619ba2f6366166cba8a16f36d130e09475644885882cca121448a8a1475643bc1bc1424299e59a8ac795e2b2262286a2ae2065de3346df861db564d6b57565354df))
(br 190
(br 102
(br 111
(pk 6 8 0xcb059d392bd450b396b08751d4506d86795ea2b7e5881154514516f14759c2cea2b7e8b95e1472d65a82c56b5154930c36c5651718f050b0e0b136d8f5141b65886755945d991b45b45ad7b06e5875ad4552565)
(br 119
(pk 5 7 0x2356b1771315ac771b6057adeac99b0a719214614355d752f5770a70569026d85197a0af2f57b59517)
(pk 7 11 0x15e1422ee5782056533d1703a91215e5a8468ee2ee1776641564387528d650d29420a32bc2ce2294243a8a409860b5857aee2ce9ca8a46855ccf2de3021857b5940cf535570cf0a695ac0840840a9a5195e1461811643c91e2ae07923d81535a509517a4e43a49cadeb2821ccf0e92840893a4870204a92b49d2bd4530c52418633c4b55c033ca315c8112455c6195215674a8a1b163c0af63d610af1b17556550d392d4e1)))
(pk 7 10 0x2353945caf0b2ade30a50d1738444c384385434e405d9023c82bcbb0996046d30c0b12a4cf0a396559cc337c2b42fc2b4a91b14e48d0795943a42fc2544e89ec08b3a72619c2a29ba08baca989131450ee1452854930c4c4e90d889215e2c59301246d2b45241bd652ccdf030d570b5b36a495a548d59b1049a2e6c58f17702ac5895ec7ac231e5dc2de352bdaee4a8c99b15156550d39384b5))
(pk 6 9 0x2dc6d99a17e37cc30619460e630cb514909c9861655dcb52845f05b96a9f81625aad61532ca9c8a996b2d56f1fc0b596a3f8c585a986b397a0c32dc9c8b598f2d4932fce1)))))
(br 162
(br 110
(br 112
(br 160
(pk 7 10 0x870ba126a6821d472fca9067d8f5cc0b706f24c6b5cd8b0b98b5b3e678214c74fca10a928e54d1f36c21c4e8db16521423e30ee088fadaa980debb99e17d51cbb95e0872d4a10af17d2dc54cbf47d5b2a59108516b2a6214b51772e60af1c42bc9d6c55d17303e5c159463c63d776155b4e4e9)
(br 195
(pk 6 10 0x1671b614934424d6b2dc8f85ccd10ab1bf1bf2dd675ac2c46da3e3f81b61b654c7320ca9030d1f20c0b72d45b0378e6428fe4a86194600e2618ca22e9c9623c81955945f2b42dcd12144e41d27c8b7694b524cbf)
(br 180
(br 179
(pk 7 12 0x9f86a99b2bd472ee0952145495d2d430219d575472bc19d0e24a93a1772553947cc30c794d2dc63c31e6db16498cb016e5591229a4995218f24c66cbb92a9c82dc850b76759505b8274954e4ab6fd1f04e4ab0c324c2d4b75dc13adf99314d575472bcd103682a59f32cbf02dd7d28e302326f3b3e438a38162d8b023893a33639e1c124ccd8654936ade316d177705931ad8f2bd17)
(pk 7 10 0x688c789f98f2856b28e18663dbb02bcf922ec088f8930ba548688c336c1b668824caf45c3446197d47cbf67c0a963dc52ca1432a5950bb88f8a68f227b02618bb8bb99321427e5b8930a696257857a8638a16ea6a3e549a231e284a994345d91))
(br 185
(pk 7 11 0xe90b701acaf6fccbad63362ca5f9b6b3847c930215950ee57819ad8b2a8f95627e0e24e831e4989d705670b28c7863b2eccb825bad60932ce5f82dccd47d530aba3e2d6b68254cd1432a416e3b91f68d9133cb51670bbace1392c47f0499460711bf1ad675acaf2ac23ead82a54d54c2fa3883626690219ab5a9ab396e2720b590a9f8a9a3e5b85881ac832a4bf36cd1)
(br 90
(pk 6 9 0x15e15eb3824cbf16559c1dc6951f5dc2ce5fa2e398438679021025082d8559d24a99a0abb1e569521d223e186d596d59d39)
(br 104
(pk 6 8 0xc328ccd041962234a92fc25429a589522ba5ac4e4224224953356712c22430c9528caf0cd0b71776455b05b84495e6693959d1f)
(pk 7 11 0x18b2ee0e0ace57b7e0b296e6785488d0ad2541c11c55d049b569c856874c871accd09d0569523169cb1e37ace5782bcabb160658af66c8d0a906b12657ba6b397e8b80f96c4931674e456c0e24992a4e410e67aba508f23222721c11c467ca36056702dcdb15b32a4ab022ce9ca3e4e8568ad850a9a1461025090e6784e8568575e556c952bc0892554d0b72751f334c3)))))))
(br 124
(br 137
(pk 7 12 0x60430cc52fc0de0b4b261a2d286f56d8f1862e605ab26418df8d6c796eb58358630c319d33eb4ad60b496b2dd93505472bc064c6b0de57956a085cc285e70b567cab1650852d4b48224a9504af5ac302ad864d5b1815acaf51ccf)
(br 102
(pk 7 11 0x5f15767cdb1672dc29c5b97e1862acdf13f13f0ab0c533d6b67c15e558b699e0d8b1eb296e5a8578a696e0a690a5b9b668ae630e0c529c4e9861461d20692542d48755dc90146618a72245aaaecf99e15b2d63a5490ab32cdf15b0b5aaecf82256b0b75cc2246f82254730de359c45c45c6acb52dd3909d0b71864a84e88b95b1a56a4951ac1464a88b91a62a9a15611210e51cb38438a356c9530ce92bd7d)
(br 87
(br 179
(pk 7 11 0xc096b0cb51c1328b837d8151d7b045d576fc29a1263ca2ec7b8206c5393444e45d986bb83824397b37d47067cc32ec51cdf5ade311704ca2e54835e5bad618f2dd172ec30c26451cb1234df70c18f0b52dcd113917661aee021c9d30cdf51c6040936ad6d63c61437dc31bc2d4468be86ab3a16ac793a0fe0bb30c5b8f216e5894217e13a215810498f22720f24296ac78d6e0a2eb4824c3585a96e688c982d49d1d216a0d62d4792ddc15ad73)
(pk 7 9 0xc584b039926b5a2e18b37c54a8e04c8b524d6b1470e21960791be25af6a6ad20bb30c30c6f8bb926b58b597b06f867b86b5adaa3afa5880ee4e8cf5ac28e0cf37d8f56c17661aae19e0ee3986f96a1564ead6be85a93906f96abe86f93917721565504e9))
(pk 6 11 0x1425d84e4518b58932ec793a42642649d27219f5acab858859ca9b0e4c8731670e64eb022a62cab3a724997e2ce1d2a484e8b58770810eeb39621652d4e9284df))))
(br 116
(pk 7 13 0x4984a84a8772756b28e57850437c8756c50547042a8204f574429322fa04f57424c5090a4c863c85504952bc6699e02ac855accf36c14747cb50668db2fc284df61c2fc2b657aee19e4e41261576c455dc915730a2f92a57b763882ba578731e428409333ca11e481694034902ab99e0920da6795e0af59c24c5dcaf19eabb3e4385241b599284df5f4c3)
(pk 7 10 0xd6508be4081421560895ed9b59d6951caf01bcb15a4d515b0a951c11254b3e2f65942bd5b0439521bf674a4ad6cf99a28216b2bd5b44ccf16705759d2bd470a106694241819ca10cd06694259d652d477059d4727415317cab2c415b51d7d3351f204c3))))
(br 106
(br 160
(pk 7 10 0x5d81692154d2e53f15b16b1b64285caba7782dd1f27e2da4284ab3e0b6ab6a396b0c712a4295d2fce1153025565165704bb2b42845a8674a12742b447c5ac5f275b10b5aca2d62f85cd85352724a11e55d3a42260db5a54d2143849d06b0db2ac910ada8e17551d6b07c8e15ac226b5ab6c795e06d9a9704ae87caeab5aca2a603795663c1bcc354cdb47cdf)
(br 180
(br 111
(pk 7 9 0xac8cf93f5ac1422fcf90bf2cd4704e8b213a6d833d132cc1ac274488be1724395606b2845ad170ac8ad0f95356b33c59c2845f9f22cd472bd8f0f91b62ea36d3f1750a71755acdb61c2ac57833a314911b54d02c4911b4ad63d65)
(pk 7 9 0x13f594618588b594745c14745c5a97ed2827451d672bc12aa3b4a17e5a90a0c361c5dc51c5dca396637ab218e4fc33aa38df8b55dcaf59d5d384564a986da2e1b65dc2da2eab5aeec982bd6b057ad636d9345c8515318727e6d8c582bd6b5dd59574ef))
(pk 7 12 0x1b49516b1b64e83849505592a06d92a5c8ea3685b87495e1b6d593a15938474b9a3c87791a1a52fc31a3c81b6b3976568d28a1574e92641429f8a9836cacacaae836cc50db6cc8515e17702255712d6b33c69c439b6669de53855c870af2a610e2bd6b2ac1d2b583a56b6944285f99a0579d22fd5d31c21c21c2bd675acb3384b5)))
(br 102
(br 185
(pk 7 12 0x21c5945942eab290e5ac854fc0f912ca98ac810e5359f5f45d0428962a633eb598a2baee678318a989621cdb3bc2bc55c2d65795611f15c30ea997e5b863d53050aeee785695e0a10b731e4a90a0772dc31ea9854ca315c812b59104a8bf2142f24095acf99e7096a004ab7e35946bb90216211f02adbf1aca32bd7711f54cb73841f21531cd1f2dc2ec0b12144b29cef36cd1)
(br 111
(br 103
(pk 6 8 0xcf857a2e08d2ca8f85585095e58b1e11f15ed9835956ad8b285791215e46ad61120c32a48719b0872c58f0890c5142a695e0b11ac1ac8d0a722430c8f47d47)
(pk 7 10 0x45cc382ad8f0db15e3582acdb47d67059c6b0a121cab05730d6b08face292b58b5853a3e6d843823e539126d96211e2ce10e55a2e36cf902c5472bc70cc5823c9d36d1f30d950b3844d6b29cdb11316747cc31dc2bc2ce659f20af59c565471493e4ab065ace5ac05097e0e65986ace8b28c6ace9c9c28b851caf0a90a95351f02a4c1139734650b115b0d59d2841dc28e47caf204c530c8d))
(br 119
(pk 5 6 0x1122586cd575dc5ac2c55716b2ae539b60bbaae5184494e2d655c29d8b36d17)
(br 112
(br 90
(pk 6 8 0x6645b5ad0d8aee15e47d6d59d390af04d0ad9f24a95612a619d21020cf0cd99e509021020922dc55aee478ae17723e59c8130cad)
(br 97
(br 143
(pk 6 9 0x11a0ad11d472bc1a24496e095040889534ad2bc5b8ee16d2b42b467d432b6bb85697e2dc830cface19e275570368a155c2aed9ab6bb8d8867b161672fdab0249a22cea6ba615967da351c8f)
(pk 7 9 0x18d14d0ad23c3a48733c5344e45905188755ccf2845dc21c2eea6887254cf00eca35dc284b151caf14704094214206d2b55723ccf0bb8ee35674ce19a551caf6bc1121122f85090eab8ac96b0a112aab8338a30a6962e1a8e578332aba8e0ad23c5099e2b855ccf0ab9422bd472fd9f))
(pk 6 8 0x1592ce9c95e040b3e51833d572d65f859d390952ee5695e1b815aa482ad77040aee46a3e4785184a96e5f81f24a95632628c7c8534892c4b72bcd1)))
(pk 7 11 0x18d55c55d8f058aae6784788f81b46786c4c0867b7e1c95e438d204394644821d570a333c2eed28872bc953e407747ca11c10af11f15ed292a05dd672ec7705f0af11ecd99e5088a0a155c051bc6d5aee578b394917755d9f21c8130ce9)))))
(br 111
(br 97
(pk 6 8 0xac84784e90ebe8a3858afa0da73c5f559036ab258b3a5782bc2fcad2042ce2bc8124423c102508862ce0ee4396236aca3662fac585d8ee16a0da748b38cbaa615317d62c7351cdb23d1f)
(pk 7 10 0x51c10a3482bcb10ec1824683484695e56ab22a60b1169152a6942b5857a8ea081525090e02846d11a4096257afa678438b11674e42ce89afa0a096744c8f0cbb5a504be85ad415348763c5ac63cb5b661221223694213f57463cad15d1bf021ca17058f44d41215651530a98e63362c58b153504b947cdb))
(br 116
(pk 6 9 0x54c9d36c694694db5745a86b4f906db26568b28b583c9322e613f5956b04fd651e49936d935754116717759436d1303699e1565a95e15a2ce11f59d310812b47911f2f62ee2fc5791f2d46d30d7d)
(pk 7 11 0x34617e13250433c8521c5b42fc29d692746944c5ccb2833d4d1412749905a5810872a419e5044fd652146d53417321d3f274a72e42ae39823ca104e9324997e618b58594b933c5ccdb16b08754c21c54c2b2b98b2a82bb972678438ab9651532ae258b98b5aca439726d94e13a6885dc55c28d772bd7d45cef))))))
(br 166
(br 102
(br 120
(br 106
(pk 6 8 0x871492c421d5933c15eab8ab08933a2beac8aba8e6796613a19e5098610a05399ed1aea10a2bcc90baaba1665e857992bb855855d4929c2f42f57b0b355d475b517)
(br 98
(pk 6 9 0x15702e9ded6879d7b05791aae8b9842b020abaee46aba08d2bc2bc15e2ba3baf65095640a2e6783685dc810d128caf0af1a208f20419e3b847902ae8518af3457b55cc3)
(pk 7 11 0x17e6785787796216628c6054933d1705eaee146d2830c552b42e6b68691a23360679665eaee1622acad0810af0c58d25f828d572ccbd19b17a1742b4812c56d45c850a488104397e15e0965f94610e5097a14e142578a98a33bcb145c2fc0812bdb32840872c4ef29ccf0a39460a12f58116b2f616b2fd875245241a4d114708f5ecbd0cf0b6af61a2c8aee2c48155cc319575)))
(br 175
(br 111
(pk 7 11 0x6441625684798ac08c08b2b160594692cccf44c3541c1644ce9b6b28dac686a949098b66102c5867a26b282f230255b6604b33d8b21467c04b1dccf44d490c3098aea604b10ab0921d52c581214a11b460412d8b06746323c31ace94e898b6bd8159635493541aa428262438ab3e4cb5d4262ba87c881322c7864444da71dc322c0913634db59491)
(br 112
(pk 6 10 0x2a43091a558b709d0a11b428463436d5771415ac083b85691e0ad23c670ad55db105b97ec3b66b28254b7354c3)
(pk 7 12 0xb294e18117c5d42ea58a62cf8ab8194915e51302794e618ee0ab32253855cba94eb590a06896e29c8504390a59430c36c5496529cc555cdd05d91e09c91a12c2eacf90e18d0c5b76bbaaeae875d571c31496cc7056d67d6b33c10a0850429875d46d2c59f12c6348736ca717719721c0e63385b5750b10db2158167c3243247355ca745cef)))
(br 185
(pk 7 10 0x2d66280c555d6b33d7708727e6d810a112cf8428a166c4b0acb9e08521d9f19155d7733c10a3a633cd3b3e2588736cef0bb95e035902bb9c21772542a651815e35aba0bb95e359f24a9c25b83e46351f2dc2ec214a73bcdb3442ae3585581a46b0c529d5733c67d6d0af1460509122145f1570509122145f5dccf18d2ee1b61b65898a34a2ea588679571a567d77284a73bd17)
(br 190
(br 98
(pk 6 9 0x2bd1703c8cf152ab86783c95e4ab0236c17b5dd5715736c2d60a367d772ae67a2e778688b6b0208f0ac91a5799e19d2bcc35ecdf)
(pk 7 10 0x17b2bd670a96046d85dd573bc23e31a3e4af2ac2bc18f5ecaf3e4b70d9a3e36647831823caf33e3487728cc33841592f42f6518a733c8d05086109d15b47d570a115767ca330ce10d894955c2ae15edf9862b6dd86fd6b061ac243b3ec09f2d28b58538ee14e3e467c5dd5733c5242f429c28c9533d7745cef0f908f95a1672d63e5311946d37d75))
(pk 4 5 0xb2830ca3604bb811f254c32fce1)))))
(br 110
(br 112
(br 156
(pk 6 9 0x17733c44c5dd1f3442bead9860b9b36c58b3aee23e5f4c31732eea081675cd8b66c59d771771776342da6d9136a5412158500cf57493254c31773162be5dc0d24a95f6a5670c59b644d4121565)
(pk 7 10 0x7147c2140e616e8f92a61b4a33a286e48579a53442bc235a518b0af50c50dc9504952a430c10a5bb1614289831c57ae60dfaee5a4af6541975acaf069186c292a2ae2ee1c15cc32e4ab2ab598e6aace1771bc638bb95e31616e57c50a262e615e2fd9559c952a55d))
(pk 6 9 0x106a395e322499f22f640813224cc53e447c9d4e459c2f65e84eace629e20af2ec3225dada18ac08ca95214163c345674e40b595e5499e6f835421c21c81314c33c513))
(br 106
(br 120
(pk 7 9 0x1420bb575770ab966a38508bd33c0b597e5eace17728421c2ae34ad25fab2618ae8bdad62ba4884984894219e0bd55c9321459c24cc30df849b565e9223797e2be1ab177284bd5d42fc5e85e857d5d5659d0cf1260bd6442eedfabe378d2ab90e9885ad571672ac32c0c8aaea390e5f861855d9151caf2f513)
(pk 7 12 0x16d44c7785b8c33842be8997611716751c134d2b3a147384f92bcdf1590acad25248f8da2ee4c4ef0a38b757c5dc7345ad9d5a42dc1264aad60c22e63cb0aafab20c28f25096959ce116b0b595f4c41656755f44cdb04aabe16e1ac19ea382d2ce9a95ad65285131571b533ab48568638952855f5646745dcacb0a0611652855f7842be51d9d055abe51c51dd36d56959ce12455d))
(br 120
(br 97
(pk 7 10 0xaface2be59d312261470cf8eebeada588589130b124c33eb6828d7b4c57d1692f6a3aee167169565770b592217b67c17723cd159d6d1690afad29cab25eb3a0499423682bd1319219f5d4932a417e37abb88e04323d7b2f58115f0d156411a5183497e1462c4af17d2260a133c2055f10c8f5ed57)
(pk 6 10 0x4917a468678d113945d770cf1392f4b104297e04297e15710ca1174870ab2fa5788b88baee0bab3ebb8578df59c873242142f42ea238d25085085f4a35dcaf0bd0df2848733d310504af2ad13))
(pk 7 10 0x5d84787f21513055c4a90e5385f98605c94e18619e23cb9285135a4a91134e445c2728b93a13945caf08714e55c31c5d57d2ae18e2eebe9572a55d4c4ef0cf043b4e2262e97b1b418632d4124444c36c89a8215347c89b6211333c61af6ae81b621cc32266c4910cf15f30d7b4e42cea38b395328e8f8244810db1923c84e4cf2bc60428eb3a3e61ab219e0b2b16152c09592855f0db59d135a4df)))))
(br 110
(br 174
(br 112
(br 116
(pk 6 8 0x2d49c82724a96aa085584a96aaf8be85257d2d42fa3166daca9cb762921862145f4b54e5a502d92a2824fc4fc505770be9268b95e638292309560612548704a97757c932d49d)
(pk 7 12 0x1490afa92dd99a3021476048736c2dca385b94709d57d4144c16a9f8a39393340b757d410b52aea3a260932d42d6afa2605e9652dd6f0bd2caaf9b60bf2821c557dad5cd3f051a26a38d6c586ed6513909c90ec596a2922926182b45ba2e08757cc362cdb06786796aa385b9471650b55cd5f5051328415f0af5a4870278605851fd5f1811850c2b02dfad25793aa386056916a28e578ab816a3fb820d50b508d1adbf7056b5cd8b4fd67))
(pk 6 8 0x23e408629e236c2be0af37d6951d6705a9861027885b85f4af0d2afa67a8ebb99a16e0df5acbb8b28678fe2d45cd6d57d410b50db274196ab8c088930cf151d13))
(br 102
(pk 7 13 0x31a47c2046049518136c60455c36d8d04499ec0ada1182acb7b2a17b19c03499e2dc951acaf0af0af55c8745c2acdf63d4302042d4b73e46dada9f87c837c06933caf45d8f5f41860d65a92a0b55b40c39125181ace1254b563cf92dc45c30ca336d39)
(pk 7 12 0x60836da515b14359cb50df18e34a720069504cf63d5b4e5130a1b2244c6346941149528424c18131c9534a50a2e0af0af0952b46150c14c0a6d6b1644c3a457cdb6ec5dc898c59135a418d254748c21852f46f28d8f50485167061c950933a55f1170618c7926d590ea1b160ee1562860ee58afa4a8184950af92a439262fa45d675dc0cf63d5b44cb54e4e1)))
(br 160
(pk 7 9 0x3c41228f9b618e1662be15b614af5dcb53841c7316dd88f9be4885786488f8c2b26eb856b925a9d216b1933a4b51931a11bb284ef11f37c915d53106d8df5ac0c72cab59c2bb8748bf0e133d470b52ee37c2dc384a48e2acac6b0e18551c2f4b70e936dcf57d13)
(br 164
(pk 7 10 0x5ac5ec8982aeb5a6216f51d13186d182f6b7ab2c6b3603a5130bd95eabab226244cdb66c8b829d3f0678a13a477aae27ed18564e915938433d1331d6b5cc2d436cc305a86db76bc98d33417a142c690e2f60cf634873340e96357b04a99e0a133cc766cc35645ec61cbdb6a0d3b0ae7ae616a4383a4c730d3105ab360e91be5ab0a034966cdaf630a16ebd85a8385472b267b36e7836d9b17b6a40cf2859b5658d44d5f)
(br 159
(pk 6 8 0xa3809559c9357d731730a763436d5716a28e5cce15b455c51c6bc595c715762d6b5a4316c680e124dd362d5757d59173066cc5ab2b48e48d8874b9259dc15cd6b09339e332142c290e09136d8b57d31)
(pk 7 10 0xaf96f5a43a58715f0b72fd73074ade6142e6b7b464386b56908f99a197595ad57c2deb482d4e957d850bf1d2c3986192192ea8708ccad2ac855d5f2e674aee2262f6bb85ecc155c1575648715744c2ae19b55d6d30c33d1373c053aaec5ab28fabe2b20a155d1315937c6846fcceaee0b317eaba2606f8bf6159d564e15a547))))))))))
(br 156
(br 122
(br 154
(br 172
(br 111
(pk 6 7 0x2756d0b391a1024eaf603156f66cc30bd91a16d5ecc539cf10c334633a60463c2b58d5b5570275b339c534c35ed5f)
(br 104
(pk 7 9 0xe76441ce1cebdb22a68b9847c5c94e7391a0c3374674265ad6441bf5cd9d0ab8dfae65eda5062cb3912b6c0ac89024e8c788faf611a2756f03bc5b1464697a2ae0af55d730a715e0becaaf62ee51411a538af55c8739c146b395f1951461020aa4cb520d677846abeab8a286355309d6546b0b981e88d66c8b0f1b226756728d6f30cf1)
(pk 7 12 0x6440f31ce40b3615ac8ada0db6fc2a67981acaf39c810c99530af6fc3845688598ed990a67ae6ab8468c895a3224e84686e59b5b43849d5cc78ade16d2743221e2ce8b99911e24093ab7823c950665770955ec8f0db1d317b255a92ec1a91e4274a12e457cb998a2ee0956a55f2ecef03aace95f23d770c8ae65b45cc5b4535a95dc792051f55c28a6285198d28a5686059d37437428cbd3c41ba0ad23d916741e26459d0895b4812756f68cc3)))
(br 137
(br 173
(pk 7 11 0x1a2ce83446b312bcaf6c78c981be2bdbf6cd7b59c32ab68b785ed8f0c88dcb7eb6ade68b3a0f0b3a10b674675915ed8f04699b0d16459d5bd795cc644398674b28a330ccf0af63c31418f5ecaf3446c433a4eb2a3223aae68e698ab6af2b7a460bca162f616d6745157942c990c730c59c37410251945344ab63caf02642bcd11badf81e5cd05791ace98a31e48d675b4514b6af2b7830ce737d87)
(pk 6 10 0xc31c133ab98bc8d5857b7e1be469a216d36c31ed58568d98fe06b23d8f08d2bdbf39d870c7b0e30a1a24682359b635795cd671a9067ae60d10518d661b7e37e19d6ccc333d235ed4d))
(br 179
(br 188
(pk 7 10 0x578f2c38bdbaa2a60578f2345735159d14d0a367429a518ba06cd23102ce8b90a4795b415a57830cc728ad9833c2646747961d4553431a4e8bd0ad0ad21456c1a4409c24eb5a03488130c9d19d2b4797d4a101ab755f577d6d1ad0c76ccbbaa61e15ecbba9a29a39c7d4e28d59c55b5b3046b1a3665ed4d015e438a24e88d39cd151591)
(br 195
(br 97
(pk 7 9 0x1570a317b23e57d8d534c084786e98e0ad1766f86fd5f31c2e4c8891aca15a2059b55c790b783cb7ecd862c6b15b5bc56d1f48ca35b42a42a4af0b91bab2853415ea68f28f8e76cc15a0de578f23c40d61852dad9a3e3c9cecd8ce8478b72842b45b8568b71bc47b7e1bf28cdf54d45)
(pk 7 11 0x2f61fc991650b29b63cc9947c2da738488a293a13aaf9b66f8b296d00bb6fd6d55ce7056a8a6d9be2f80816fdb35b43e4234514dd3cc990dd1ce6895e1e60f366d6f0af0579e6535bf47c322356c6a9aaf812afa973352095235b56e41e68f83e5b11d3396c6abec88ab94d2beb69653458b))
(pk 7 10 0x634322cd8918c8b66c7ada18915f6454d2ca2ee0dd2dc2ee3598657946bd8a2819b675570c79912bd5b48d6d5bc3442da6298604ca8a6182b5ab14d2b621caf068868b7aab8c097b515b339d911812f6af9be0af8635915dd7b534b281cec8a8a6f86e8bdabe0cf48c6455f2ae1dd6446455f5dd4d0344f16454530db1)))
(br 109
(br 175
(pk 6 9 0x2ca0c370d7905358762c30cd2af231610a274d2af213ad4b5a2ae29ac39a9645811990df6e46381867c9baab8dc8c398ed68c68cf6456d)
(pk 7 10 0x37c64c7356c0c319e91ada1955343756d061a3e33d915cd570caada33a66c5145e4ceb02a98b68cda8aadb221a20c3322c0aa60a35b55b0c090e32261aae91ade2ca5b41deab8b7aa623ead93237c6141796449314eb98265730df0339328fadaabb662ae2a618a5946442e4930c529d535ccef1ad5bd8b0df2de14d47c33aa9adec886341d462a8a568638a9a8a15b5942b6b2b7e8f9ba3c8bc85b59b0d6ade5e5536149d30d87))
(pk 7 12 0x2f453849986509de078b9ae09810c685eb3a32a61ae6bcadea98514bd821615e61b7ec3aeea68bb864c31d6f34427456b2a186c395eb68678cd9861775ec15330d450995dc2bc6557b0ef0ef30d7774d87534a1177048cb99860c35157761d4d47c0c361d4d16f654bb85684e99d5bc30c37ef0af633d6d18f2de1ad74dd55dd235e55b0dd061a8a0c7284514c30ef66c3bd535cc18d30d735dd4d0bd5b557)))))
(br 158
(br 111
(br 84
(pk 7 10 0x738c361d53061ad258d5f0374ab3e456c56c2d459b222a9cec785d4c30122468a9a9ac5956af856d7b0c355c2da468c08b68c31e45b4b390eab9723025a9ce8886044398610e16921c2da1ebaa3a9720c88eaa98c688f0ab194f9334db)
(pk 7 9 0xa10cf1864686cccf08939cb505d99e30cdd09b986186061abeac91a668624e72d424430e619ba18d33c146618f22a60fe73862d3730c9d2e45a4b56b4591691b60af855ad2268de0a136cc327427415e6789d63cdd0359560b364489334f9))
(br 97
(br 195
(br 175
(br 90
(pk 7 9 0x2ca0d591e27b5a0952340bb68dc12ceb28ee0956b42356d04c92a0bdb8228902b2bd217a594e985bace1bc1dc59459c7724c0aa4a97a0dc88655d6d05ec6b17b154b75948123db30811b52ce3b86e56d17b06f6d439ec5aceb2846975167316b292a0ce1672ea2192a264bd23d23)
(pk 7 12 0xb183e433424c126e293a5e91ec58918e6b42bbba617a1ba3c85e9525d448c5b99adc87c8468669425e86d89182f5236e4635c518424c19a9191ae695233823d6909911e132338479a3204db05091e152535a106f0ee23cdb0955705a5a11527084093a0a95b45b49d1d41520a12549d684274db2f4c7))
(pk 7 10 0x2d40bd17b62ca348d4d2860a719c53411e5ab664082d4549ce88aae352534604b2b3213a2caccb3a0b685a9ba55a46b3ab628a5dc36c2f4664b296a88aa60b38d586e95e4eb12ad85098d54c0dfb5ab3ab60de1c13463b98d23d532d5235bc0716a49d2a611223455c5dca3204cd15b15b3521572748f5dc2a6df84097728c2a6918ab8bb9464091e66b3a2ee1815bc18e5e8f95d55350cef))
(br 202
(pk 6 9 0x51873d235ec2d42d44454d0444cf2855b5ed7719d0bb851b36409e211165c73c85af69baae19966c56c5ed774dc1d51d43d0e12742a4cd0669d567419ace86692aac865ca156d9b09503ead1b02a1aa656cb548d6f)
(br 209
(br 183
(pk 7 10 0x1592be24657cb71bc5a4af891b02a185647714e5085182d2bb85eabeacaae37e246b295315905a96962c38aabab24aabee78bb855d775a454d236040bd3c55924618e1f873d5915957c0a159545066ab255b8217a0792845199ace8ee17a1b6b486755957d5766c8f)
(pk 6 10 0x5e8ac8eabb85dccd0bb99ace85da86ab8498c58a198e4a803b96e5ab9e095534c728448c3564a862c952d5cf0b7085b3a4098e47af614214e4785d8a6023d776fc570a70f59d0a18de09d19a538bb23c9555d5f))
(pk 7 10 0x35a38213a13a6dad2ab82f4e097b1b362c0bd1bd6923d5702f52302f43349528d8b5a4cf59d4d065d432cec088885aa4607cad25b8264b5050c992d4dd48de55ed6517b053836d576cc5bcab013a6e86e2d4712556962d5f))))
(br 90
(br 195
(br 196
(pk 6 8 0xb39530d1b6689817a35aaebb85a5772221535dcb70b29772dc2a6d68b492a70a46b782f42f4409ceab835291acead95e1d309350c6644a91e199705cf5dd5f)
(br 64
(br 178
(pk 7 12 0x16728a3b2cc863862d5f73c695450cd0cc85f23ce755dc10126afac6d19676c41b92f46545dd991456e4e717466439c2acc72eee0a2203342bc6b0f4890579ce2c91e1993822c94202bbcecc9b12ee17757cc71b11bc490e08af5b46e58b59cb77843342ceaf9456e42dc5b56718b1ce4782bce7012423c3d225b12dc8d1bc15323cb731db5)
(pk 6 13 0x15f32a3725e8ab8ad82bc1bf7742fb6666c8f55c2bcb1a861456e56739d8f062d0b48c2ce73b661562dc2cd0b0d991e31ea19cef3805f23db339d5757d6d))
(br 53
(pk 7 12 0x11e9197a28a2d235ab699548ce10234ab2a45dcba97a88846870870916d68508b29c24a816495057d650c8abebbad2508ad95316d1b95d55f0c0b72316d68b3b62b29125e85a48d1530d2abebb97a5496e05948f12212d232f42f4399ce023cbd39d8f05d55f1fd2317408d2aca91772a615b6e5752f5110e115311a54816d704b38be12c89083374bd0b29c218b5950b254b772c224224e70b6b2a16e469520af1532dd8b1691532dce1255b5)
(pk 6 8 0x2243849509905bad2469522ca0b391a549ce028599594952dc5d42beb6bea346b282beb6bea36217723df3595c11b102eabeb683758f605e92f5cb))))
(br 202
(pk 6 8 0x1bf6cd6d204444222f08c4ab6358b79535d417b2dd991810f31572558b1ac39c2eef0ab654c81595370ccb5e18f6957b0c08c090ab18dab1e08165c70adea98c796f56d23)
(pk 7 10 0x478a191a1811d966565254286378af82dca16cc5bd231fc57c5945b4b2beab191323cbd0a9079aca4a82645a48d2a42f6665652548f6d41b339d5709505eacac5873aaeafb1212616e246cd8fe2de2deb28b282dce12ea4aabea185945955f73c17557c91b363f9420afb321b954c6cd5f2f5751571b357d6d15718b18b1b11255f58c898ab85ed8b57d8906688648c2f6c585b8c758d5f6d56523c81)))
(br 83
(br 195
(pk 7 11 0x5b93a1120072dc8ca4696e5499a0d2ada4e8da99a59860440bc21022ae2beb4952c494216607a4a83788123454c4093a15316557de102ac433e454c4093a2be2bc204f92a58928406d92a3595611e1772346b2dccd6742da5c8558708a92dc156668708cd25438416e46ad254b7213a5942cad697240bc20dcb6685839a4899a10a40abe0e1a169f8244950709225488157c6b13f0b499a0852e48157c8f6d58b)
(pk 6 9 0xbbac619d62419d7048d5656f0f90ce81d5812843d2a42aec48b7ab24ea6e14231229a2a40f41fc8d1592ae298549429b902c59721f22e4194a90f12cc3e45b4a909508d2a5e11ac2a436c8f3bccd))
(pk 6 11 0x36c2ca9bb6a14d6343e49d62411a26e4e85b481215ad2e40fab52b69e22c62c61e21a92eefa902abada595a50e4aee1ce36c3527b46b57d6d6341ce408bb822da555d81274bd)))))
(br 186
(br 94
(br 160
(br 90
(pk 4 5 0x54d8b1b358d7918f36631e16763ca358d6d)
(br 72
(br 180
(pk 6 8 0xdc8cbb12b3843abe1bd1676e54d1b90f961d5362c35667553056b3ac3aee10b06f1d3316e68d2c7811e5b8d9ace37857d891fcdb1ad2e62be33c5dc62d8f72418b63ccf65d8925563)
(pk 7 9 0x16f54c2169f8c4859d6d164246b38dee4ac617709558da104aac644d0b15f22634a36664c6158cdb31c11f2b56717957c33aaf8afb464384fd6762c8982f8cf1233161132dc57cdb6247f0cf10b2dc6ccdb31c0cf2548b0569b639a4a96e27e0b6aceb782556733dc928c6f58dc3))
(pk 7 10 0x342c287a31e31e4989251850cc586389f8c5b1e31ec9ad2b1b9a056aee2ab3a4a88996332637247d670950c3058ca314c3d684c72040feb18644d0abe18a2bea18d3989342b9ac6638498b6abe2be2e618b2544d63d635a49d)))
(br 188
(br 90
(pk 6 8 0xb186b4b1bb22c618658d5f5a5430af99a1892448716911f20447ce72be688605ad31257ca156c6b47158518762c0de6cc7f58d53)
(pk 7 10 0x13f2a62a62b69f8ada260c52442ca34a463161e2c4aa6518de2a644cc714d12358d1f02048f33438aaf98b2c61b32a461c0eed6ac650892b488998e3360f16255b04091f61cb3a9a0810de778c4adea9946618b481e22c843842a982d22e8927389a035a3e1e854c44ce763cf12443c43c4a30d69918457b204d1))
(br 195
(br 90
(pk 6 9 0x5b5b959c0676b5230d492abba860af923604bbb9a24612aaface2ee8fab635619159c48d6f30c73ca1aee62d53)
(br 104
(pk 6 10 0x11f2f6c497756c634b3aa6102316386c4922a6828c44ada0af22454c5dd7b2059105dd5b26ec893a32854ca314d18d54db30e763cf118b09d1de3121f231e519debb859d4d0f954d8b24d69)
(pk 7 10 0xa68bbab64095f14d0d69b948d5f31619abb8312389263342ca479b624ad20930c24a85088f0af926549b66384085dc9d47c1422a6d48e214d62c534a1204ef0a111e2b654d230bbab65351f03155b2a6f78a9849a9ad3856c9d1532d291aee77b9a2b654c69cbba3e0dbaee2b61536346f7fc93095204ef184a3)))
(br 90
(pk 5 8 0x254a108704aac64798b54c2c6336bba3ead821d231891865582855f0f92d21532ee408c348dcd25543)
(br 104
(pk 7 10 0x1892160bd96ed98fe0bdb662ee4aabe4782e6409462be07f57d1f6444dcbd854c4903fab68fb224e8ca0552540ab6e4ef1cd62421c5dc9313f1de518524881467c8de07c90e499ad1b312ac489a0cd16537275690d992211e4a8c78779865183663f8870e70c31bc1922c08f5645907f204cd274f1)
(pk 6 8 0x31212a638668c71468f80672eca13340ce668a33bd7b1651532b2e681dc32e5090e778c223e08f28cf11432be2b215f1c49d73414636c57184a131d6f))))))
(br 102
(br 97
(br 64
(pk 7 10 0x15f04ddcf2bcbc99e0456b4f119517717930ed99955359105b5ad5bca986f8ef0c3b4e8fa9a0a6ab6d3833d770b3aeead8678bb95ea6bbebd9462be0e6b52b2a4623e19ebd97706fb662f267abead86795f15f1955bc2bed999ef3aa65a8518af015ebb9dec3b5a23e6647148fb461460a36e5650ef54d875cd45)
(pk 7 10 0x6881648b08b2a4332508a69523c88a2de57c28c28cafade438a982a5690a92d55f2dc11632854c8f0a991ec38f2146153645950af08723cb5225233e406528c890a306f89d28ddd284534ca81875a5cd16911f285950e5ad25414d28ca2b221be38aafad20872a6ca8246a6892af821cdb37dd52a408728d6f16357c2245a55f2dc6e408f61d6957d233e469))
(br 91
(br 90
(pk 7 11 0x1530a742c0fe85922688ba12a12ac38af847ca9a4656856d0b256110a986b254d11450ad5940b9a3eb2ab685bb22a607747d0b1650b3b72d6b0e2ca322a9b2a449021691fc36a3fa861522be4091e24650c5a46cd5f65c54c28c6449559c0ba32240aa647b96c3833c735cf62c27eb996915360543654f9)
(pk 7 11 0x409530a95a42d20e5951950ca548598b7859ae6ca9f25386d58b11f30eaf89f8a9b0e59c2da7c87351f42d635cc1942144a8a212a0f425442d1f10b5e442ca997761c6520414d3e4a9ae6ca828c8114d19928c8917308fae6ee8b982c68fae6ee8ca488bac884483f8552546e419d594891545d5a4d1))
(br 85
(br 195
(pk 6 9 0x8585a89b92a0a28a336cdf11121624657c7f2d4816b41fc2d26d92207f2751108f0af977534390b28a30e5d91532eec5902688af9232e60fe0fec88df08f15f1fcb5204f9)
(pk 7 10 0x1a235e5dc54d7933c2867c8a994e2a62a65a85cd995e4cf14510b344af63c57c1723f848c7f2d456aee21619b33cc5b2e246bb85cd4363d9515f1991023cc5a51159457d0b5e57b07cabe2be5142a66291f5cc2daf08ad0a7255ad06d9992b447d730b53156568c2be858afaa62a657dad5e415aad856868946ac81432d5235dd536556f))
(pk 7 9 0x2c6518b30a328a6f82dea9bca5e41451159115f1532be32862d3f5a5e534459c9f8b78a757cdf21c35a2c8164913e41b32d55f2041dea98a9ade1420e45ccf91a454c3e56937c22456d73165177336ad8645b354c812d5950ef0f11be1421e2d0911115990af96a5942a678b422f611f2d55f6b4815e4cf))))
(br 86
(br 64
(br 214
(pk 7 11 0x3160a71675e485167143684286e1b1248a8215322c1bebd94503f16744ccb39c23c28651c0206328c2a6219be312246e6c0250850851a46b3986788c595f0b198b6d54115317957c2a65b88f8a998959cc311339d416cc64c54cb70b1abe06256762c9516730a5b545504cf0a2a2673b1e2ee39a5e5650bcac62c610abcbcea9859c5dd1f6e46e5e156c47c31663d6330a4a8d191f16d6e459d7979d4148cb5)
(pk 7 10 0xb562465430c59c3d535910bbbb2594336ca83c5952256d66450436c8f8a0aceb68a08b394124456cb517418645861b9a1be03cb72a2986508a98c48795456841b6c3b72b3a82282091b22505ab23cb90518ef30cf153585))
(pk 7 9 0x2822826d81428f986548504db1ad0f21b559c27459c654c3625ad504950654db23c48c7908988f986a6ad2549720cf06f2d20478deb3a826d92211224444c499ce32a678db66432623e5b859c48b5a6da8211e2e45b850c7133cb52545d))
(br 78
(br 214
(br 104
(pk 7 12 0x1892d216aa98b4ab214524c36c33a4a926b48a095b654f9016721d530872a6888a21e622210ec795610e738925a8519e22f22da31eb19462de33ab3aa6a0810e7396a1595ec619e21b663c2dec9aa6a0b2a4087880be559de16a40b9a15624c39c18ee4a821ce33228cf92d4815b411f59cdb0e718e55856cab5ec18f64c5b5e1735696245d)
(pk 7 11 0x6d80baa096e1636cc6f9b6c4828208736cdf6146930c5a4c28a08c2b126192a10b12a0b7255891742b6ca8b6a821a357c604b3ab6c481bc5916d1e41644a8af9a922424c48c2555f2dca1144c33e40953e4a2b5654c888654286e3b522beb6b9b08856ca295f47c2c6c48a2adac7bc21c30b30599f2b1b92b68124a10b3163285675e541204b5))
(pk 7 11 0x2b234840823e2d58956d855b436c5d8408739e230a30a408f9284c50f907ca82408b910b10b11f14159c816142ce2cdab0cca8618ab39027c96a2820db2cc2acc720459ccc8afb1e5a9a21672d4ac8504ad96a7c8b4857c932d43e41f25ab562b25190268b8ab68ba1f22b22b20c331d530c7a82629026883e54116956c5047c839c6da822f23155b2b268902073dc93e5410811f25e48fab65aada0b996a1a55363595))
(br 166
(br 98
(pk 7 11 0x39c201205cd0cf055902459e214554c1ab3ca1b6dca8a40acea0b0a0af156409a2085504f906d8684db59d410539410cf5eca10df2017345142ce6db72a09023c818e538b4892429a20e6077926dc83bdb9205410d9853902a08a0969344853e45d)
(br 104
(pk 7 11 0x2dc1a9644b70f46442bc5ba820daa82dc8da83f91f70c7b57b6243d2041b655847d732dc11e2d28596e11e47cdb6245d1521f20732bc930a215e0356b38fe489666d85b59102cc7f24464545504b72042bc3e4ef0a20b3b225c8f90b3b226d8c88bca8216d244c88d998f28aa0b165b9021e829d910b1b72040ac6f382ccdb1530b3ae67c8e1a825bb66c892214164430e6d862db92169f8179754db6cd8f2456d17485)
(pk 6 9 0x1a4408c296929c31c3bc18ed9a7e2e82dab3af231e2da9fb0a40a821421661c5145685670246cbac6d0baa2a80f5f90b70f2b86754db1758950495)))
(pk 7 11 0x2ec21c58cdb2cc50439c2bed9a82dc96e102344644c2a825c8344ab14115914131c811e4282458505852043c4372caad26890a62861ce72ee0c7b266e4810dcb6636679b0a0b32442eec78d596f6e4813e541035ad1a8ac78c7848c8139c0b3b1e68ad21027c96ea0ac60ab2464082dc55ade3669f90eaf823e5e61130a408c4857dd51ac3e466457db31ad673442043e4a30b1a4613f2048724cc556cb5))))))
(br 162
(br 160
(br 179
(br 182
(br 217
(pk 6 9 0x7981722b5cf36c16e6d8bb61c67416a358439022b4e72bd8f0102628a66d87382e4810c7614db61d1f07385682051f274db61cdf)
(pk 7 12 0x11f1ab16f62c33cb78c9acad38ce8ad5dcb70d68c988f8e2b7ec388e15a1f22b4795959b36c0932b4810ad36c16a598c50990b796a598b798a7c8488a33445687c85690215a10215a4782b48f61c8508f9024e9b6f388e11f5bc1bac3a260876a59359467404b3e4408f2326439ce01e43596a279f20b796362c4f204cf2bd8f))
(br 217
(pk 7 12 0x2b47982ac0de569b6e7815a16982d018bedfb5a0b705d90a6d8bea6b0e0ce92a5b8d681e4812b4e72bd8f0568f233abc87383985336d850a68a68a692a578254af6fcf30ad39c1856b4ad04c8a1774b29ba18e63d4d36d8747c037e40b9e569ce0a6a3e5686b51f274db61cdf)
(br 224
(pk 7 11 0x798c2867b1e3c98a2ca644d1037ca120d1e41e6578cc8ba62b0a18616a1e631e579021f21f270836ce12845c986c2b5a4e833c6db5a18f834285792ca079834b2b3a1b622636d8f062ccf63caf2cad690256816a2eb8a11f1746847c91ac28c3aca6e862c6b58f0db19e1e59158d4d)
(pk 7 10 0x29a15e2d4f963c5a406796e5692209119e5b8b998763d696746b4c38a6861b5af48d6867b622e6122569ad6e58f614950568c2b5aa98674c2b16c79b617747c6745a96333c3742a6c3a9ae282bc8d0c353430ea697216e13a619ba1696b43f2c3b0a56b4216958c2b418533cad6b56f63d97))))
(br 109
(pk 7 10 0xdd23eadb260ad6f41225bb9a0c8b82a6ae606891e37cd2b8211e0d123dcf0df3e58b5b56305e54d3bc1bf704ad5a437e8f8568ef047dad37c9d30c13a6fa26ad85689d2a618a2741a32ed6d23d8f58d8716d056b428585b5c5030ce1614186c295a5b5ad16d35ab2b9e2da2dad68c5862cad6b56566d6f)
(pk 7 10 0xa69de06eb9ae09795bd53068ada1a5614a117705cadaa6a3e08d3457956c5bc29a67b1eb1816d7dcab1ce1ba5e4b70dd1792da4099ec985b4bca1637c09d2ad0b63d8702d44784081ac6f2bd8b2dc6b4b98629a55b4e70f91650644817054d5cc3146e83e58b2056d33d8f58d13)))
(br 195
(br 109
(pk 7 12 0x70416e23cc304ab8adface0668ee61b5a2f20cd715c1068866986b4b5a77856cad0d69863342a4ad5a4df0b495a010256986ada3e3c8488e08ea3743e40ea8f8ae53823c35a348811dd1f1a73bcc31be66aca18b54c58ce716d21619135ad398610259db347c0a31bd5b169179645533bd4d0b4b225e419a478b71beb38b38e98ad0b91a23a6539ce4785b4379ce6fac61735942f258c2cab1ad25391e05495a2c66349d39cdf44d8f)
(br 137
(pk 6 10 0x37ebcada2dadc9ce2165b806f56cab05096a5b95e046b66b38ab94e2ae8585a8b396907934ab68b39a52d48d0c51ad2dab381025ab5a5095adc81a235b7e55d8d39d8f)
(br 179
(pk 7 10 0x18a34208130db347cf3062cb507c96a7a4af3665b823eb6b6673aca050840b7e61b42069332618739026faa612638237ce108f847cab91eb696a738b786cd1f39d630dd0b991a20406780dbf3e4b5024cf909d1575b4812d4e72bd8f)
(pk 7 9 0x5c8b51b52dc54c2d48595e1ad63cc0816e5cb1e16e68a9abb9e63020ad1be605c154c0813c42a8a96854d30c2165585782bcf303f96a859561533bc2bd730a6b22d098640830db108912a234d10c36e42a6a196a17930c2f2adaee1771c16fd535bc2bc2bd0b63d912dccd))))
(br 180
(br 183
(pk 7 10 0x17317c645c719130d53061830dcd12a59c6f54da1062ccd3cc37c689c709d06b5cd705c32b661aa66d8898ad0db11a0db335c55e419a2b4cf09d0873bc2a4ad36cdf19d2a619ab284e8798164b52dc8d1ded69a2c7819ace8bb9b9734950669866f86b49d0c3046b3a6e8619973346734559)
(pk 7 10 0x17717363c11363c8b16a615790a9ace2ee2ee8f8b68d2b9ec7ae61b615924c8d3bcd164c2266f832ed699a2eeb38bbb463665941a2c8b1ebc96e1ce35ac28234e70af30c5b9a22eed1ab2bd866866ab22a6b3867868b2219759c715dc24c226e796e2ce36c322d8ae668867836ca92b4df63d63))
(br 185
(br 188
(pk 7 9 0xe298d15708d3454d0d115a534db1c518d2de1632dd777d42aeda86ace28db55dc1534cd14d04599a19d39c67af639eb7b1e89865d7b08108130ca10bd9f5204344b72d411a689856743342dec791ac6847c715c16441e6678d98cf2dd7b53567)
(br 104
(pk 7 9 0xc7a2619a2342746684694e40ab20db2c6c88335770c30b7234a686d830d912dccd2055947c2ee1cec78798cd9b6abb220c563c1dd2dccd04699a6e81bae0b1a1baceadeb3acad882dd67167057986abb22191674ab8c78c7b22a6ada0db5bc31ad48234cd3526756f59d6517b16f0e75359106d83bc8d39d9315308d067375c15bd9d565bf)
(pk 6 11 0x46aee8f8c7a262b229a322ac8b295917755dcd15905956f36c2a6b7ab266b3a0ce902ac98a7780cd55d4d6445dc32253aae102b7ab28f8ab9671670b3a3ec88e088f9b6aba9a19b59d656c4c3)))
(br 200
(pk 7 11 0x2a619a6782b2469420df264ad08f14211216f5e4a170454c55c57aee0df54c732b4810991b3234d130c59cbb8c696d11f06b5a523ec7b0ab188faf66f8fa85dd6d332408568205132342b5d508991a5a952bc85b4990b690218f5b47527455c1022faf62ae5648718f44c8d344e7)
(pk 6 10 0x226ad8b3844c59d6d204df11317b0af5e4812b42ce26863d132b2469a2738614ac98a1023357933c2b44981a246829a3caf21bed995ab385bd79334810615bf5ec35acb8345bf2bd6f564c3))))))
(br 166
(br 102
(br 104
(br 180
(br 97
(pk 5 6 0x871d4124950a705b8ca5491a0a709509528c6523423e548af0af0b747c951d489)
(pk 7 13 0x10a17a1449504a97a4482885bb66112b291a0a716633612a2a4d8b16439b62be316c395630e10a2cac393f15ee986557b16362c6b5876e4b717b1b32dc15761c55b16122b28ab85bb2ed9c222a627e5b91605b8872a53f3cc3f6d42464684497a7783cd590a917a11f234ab44415c4fcb323e5b82ad1f0bbace5b8898c7b161ded99b6d8863cdb0565956e4b758d73))
(br 200
(br 189
(pk 7 10 0x4696e146234c323c2162165b8c328c186479562380ca2a4a309f96e468d61020f41e6da91a4792a15211223c2542244294e25854a2224857cab15f2c65b81f29f96eb99221e611157cab036a469f2af96e3fb6604096e7c85b95b42c11256dbf30caf)
(pk 7 11 0xca84fc42d1f655730b1b6a23e11f6cc7f5cc23e6186f861a3eb1946c388f977048aeeaf84687f06cdf52355f59c6b463c47d955cc30c23eb9823e48ba62985e823c65234bb2dd7758db1036d734fc59c12ab3abe0d9b72af9115dd8763410e54815e85ae65e8bc85e58b3bc57c4fc872c6216d8ae66d8438a306d9de23c74d1f29c56caf30d57))
(br 120
(pk 5 6 0x57c2bc30eb6848b1a9197a05196d2252304795e06b3bca3204c3)
(pk 7 12 0x15640b0e0ef594a31650896c46cd795ec2e62cac5af60891735657b704152225c163416761ca30cbb1615e3bd235ed6d17b0b759416eb296d030cebb0ec5872cbb96e30d6717b5658d57c17b2dc051594194952dd8d59c5ed595cc8d6e457cb9861844861aaeb2830cb991ac6a3e2f6061af6af81562dc9557d670b7226b9b1a17b22421437c1fd5f2358d6c462c0df0af96edcb1646b1a08d59c5edb95b5871acdd))))
(br 111
(pk 6 8 0xbd86184357c54c2aeaf862a2261814ec8b6610223e284830205ab57c8730cdb2a410c10267b1e166244634b486cc43644a936cf9)
(br 97
(br 171
(pk 7 9 0x1467782462491214608b1dc67a3e5097a0bb0a17a41e5b11541765085cd1f6546a43c88fb2a9191a4a88f85391f36c2bc8fa46548ce85cdb3173705951672bebc85e4acaee788444142e485484ad9aee1120ca8925099e0d60cf704a13bcf30af14623d1f64481)
(br 81
(pk 6 9 0x112c88bb8d6b382f42f46948c59c799772042e679c2241ac812bd676fccf0d3a6e7789180956559748c654224644816c4b4aee8fac60f922456c3a86b2042b6919a708d102bba3e0a731ad39773bd87)
(pk 7 12 0x61c6347997759c4dc88857a460af64488840a4626eca97973c2460f366c10224635b62c895eb3b7e6789b856caf5dcac856d3748cef1ab1790a111ec88ce1ba2f2645b32dc1c10cf59d8d322c5847b02918c8ab2af84784786795f79c670d1abe47d63054a3ec386785babe19547c6b55f58c3bc14e9184a96eafb0ee1857867b7e16ec39e624659c254f3abe1233bc246b6a3e053b16255c357d870dd69)))
(pk 7 10 0x44c5ecb4aca19e214152ab9e6d988f85ed91191245b3062d1f1d4db0b7048bd22a4db03585dd6347cb7024889234cf048a3e6db2a4a85cccf17b23c358b982cd7364425427eb9922b49b604298a2be559b601fd8b57cb32dd873e4a7))))
(br 66
(br 104
(br 109
(pk 7 10 0x16762d731411951956cc5e459d4162c5d5a42ecb3859ae61f226eb48dd21c2ec2d2d99661f21954dd691ba43b1644d5715b05b92ac58b49950b3282c895b5cd63173169216b6859d6d17c18a3f86294e2cc2ced9835abe5b80ec4797207f264bb03fb66598858b3b660d8b56d9abe5b8e6c58a08a09021696d55f58d87)
(br 137
(pk 4 7 0x10b2dc31e322ab8d61fc1ac3d39caf)
(pk 7 11 0x54c46815ee08b32dcf90a097227e47cb73cc3cc19d11d8b2dc66cdf95721c322a087981b5124933e4b711c9504694128c15e5dca35e45ec2bc7044696e7c8254b73cd9120437ec598d073adaab8498b707c96e3089195e5185dd9d32201696e7c977634951ad67055d8b5a4bd8b197b20419158d1f5cc11a5c842d6908d1732d285af65b82bd730b715e359cedf8b497b0f12d23588fae62f60af1fd7339c13f2dd0b06139c8d65559)))
(br 160
(pk 7 12 0x629f2c583e5955cc1f21f26db16b385b4b91f21b36141b1614950204af47cf313f2be7cb16b38615731855b45a447c204ad5b45f0614b959c59caf85ccec8fe18559db16cc91057d9d3e56906ac7f59c0dcabece9f2b4896c59b6c386289518b0e0972d6ada18b18b142519f218f44c2be59c7f36c18b36d6d6b4b964563)
(br 83
(pk 7 13 0xa93ccb90b987cad22d210b6cc40a7e1f26790eab8b98d3a7e2e66445a49563d6336c3e4e787c92363c1ce3a6b4891946c7ac60db1cec7aae8982e463ac61cebd858cbd85199e469021424aab20f32e4548b498b04090b6cd5736c1521b6d9b1e89af213f2dc1525c9e62d22bebc91f18535a1ad57d530b318a7cb162a635a3a6c896d57d6336d87)
(pk 5 8 0x15733db359c8982a5b30285c1644b90af1523e4204374b70dd3e473ace167153284b907f374db61c99))))
(br 198
(br 120
(pk 6 7 0xac942618186b3a265685782ce599ce226564564a330c8d3442aee09770cf10e5dd6717b0993455915909195e30d5744cbd)
(br 84
(pk 7 10 0xc592aabad20bd30c4fc445572f6c5888aee0f957c30d730bd1532be5b8f962cdb6442f21ce30caf0e737d5744c6ac57c88aee15e4fc30c2ac61a226f812aaf888ae64688f95f30c6fb6230a1fd30adfaf630a0c361412a68b6adcb2e191356da86f8c30c3255b957d8762d67)
(pk 7 10 0xd98b988d29c6f80ceae663d67234d16e42f40d16d58b59c31e5e55744d6905dd676140b32dcd991a68828c6cc8b5e42346cd73344bd6441590af59c8d08d08b5a46451f1424a9720c30af186249422b40db30ca13e436c4c86051f057cdb55db1035ace2ce2855f17747d8730c9537479)))
(br 222
(br 30
(br 179
(pk 7 10 0x47cd10c308f9a291b220a331631d6d05e94606f0ea95ec797a05ebaa579a248b12a08322152c49a23c21df382d99136457948d57058c47d8b2f54116d18b644d116d08f644a916518f1232bd890f316363c15ec7863cbd47d235b4a30bc8c89b95b4a91e587)
(pk 6 9 0xc39571892aebb8ab8386c3ab655e055b42eef58bb94218f5b58b0bd1a28fac630e6443e45eaca30e30e8f861d8b58c0c31d59155d6d36c316246518362c7a82bbac60bd4dc08f0a768d8f1bd2355d13))
(pk 7 10 0x2f23e4c50f90598ba68847ca10db19163cd118b11f2ee11f62cdb61c146c5833d910c75b56758d412f49103c90203a86f90250ab6568898a10a31870bb942c89de6197a5486185b45dd635041572b6779865497a17955c314f901bead8ea5695208355c8f862d872c6a097a6d8ab855cb9234314f90ab91f30c322379be5488f83597719e47cc3047d870794a31bd63245412f567048c56d8f5042b6c7aeeb1816563c6f48c644c313737d5744c55))
(br 42
(br 234
(pk 7 12 0x2f23020c32f57955c62ca0ac618f55c6145046eb1eb1b921e22f6c28ce8a9067b660a912ac5b3a5ead22be6f83c4bd2eebc82dac785c83797ac4ac6a0ace05eaf2ab8619ba0db2a43c4bd05cad20de48a82c786e9790b6b1e06f2f58958ccf17b2c62a4df44c17aab8bdabe3026151f0f137d59)
(br 84
(pk 6 9 0xbc942538b4855c8fb025098608f87a3a85097a3740a12f4c308f986b68478598de11a6e86190b47d6328d91048d1f30c1bad8848d9723e375b561c6143566cd876456d59c0c35e4af0e737d13)
(pk 7 10 0x44c8131456428239c6182e661aaedf95e8997a0db0a330c19e3f91a5c8bc97b3146046a4b3b0e4a830eadb0210b68442db358c0c358cb906eb2e4a9460c3644254dd5ed85036cc33742641bcb38c2a822e98a7c8f22260b38de2ce79b0a5c87894131444c61c44cf12642bc44c6a56758d412f491)))
(pk 7 11 0xce98b55d6d13f18b57d630655735b461431ec2942b1b920bc92356d7b1410dd0a099e17a3752328c31637922c7ac62164dc0ceada5e46f1bac7a46aba260c29724a8df0ce97a1a230a5eaf678ab216d62433c316352d9986b9b622da5cd7906cd7330c1b630d736241722466885097ac4a82b18366919a219e57c345230b9986c2b6219b5b5795ed67))))))
(br 182
(br 172
(br 111
(pk 6 8 0x37e55ce7057881314cf0cf08113a3445ec205572b4e764455cb382b4e763c5ec39cd130acdad20d9b1a738df8451a21a2b4ade1ba33c1f529da518b6648155d5f)
(br 104
(br 223
(pk 7 11 0x31e1b363d570dd06e91a78af62ce23403a986b4912216061912c6a464699a1e218f6742bd2315757cdd03a98619a4686d8af21569884670309862ac16e02fade3598605187f72d6f2ac593342b6b399d19d65c8906753f0c55cca705d08596e4694642b72042c6193a34abd819539c9d2bd577045106194628640a0c331c6b6449d22481)
(pk 7 10 0x5a411ab4b3a2d2628c795f39ea18d280feb78b49462c828c8f224cd13f16f14eb990adc87d50888f286288c885199a44902186197274e7039d972059b169085946bd8b4aaec78738c790b5a53f011a66946c7819a61b223c48102150b23428c22597335b95bd95))
(pk 7 10 0x1231235bc5bd737d42dc644e76143220c8aae7395a2ae1720af55ce71fc5191a42847c055bc2b7a46469c211a6293a4085a46355f08f32e0c529cef01d4a727466a3e40aae0a32342f466b7215715a8f8c5056aae28ccd2056f04c8468f16cc23e0d647dbf274644cc99a40aae051969224cd0518e6a4646822d8b3c5990e10f13142242b55719128ccd2056f654c3)))
(br 171
(br 109
(br 64
(pk 6 9 0x2ca332af862c3e42f5a961d5f0b1a46e4b4a31e62c57d790625a332a1e95a0b963c790e702a831dbf23e4eb66c4ace1ed6cc6655f0669863445166d91)
(pk 7 11 0x15f06199ac38618af91f68c286af91f61cdd0f90bd0c4b1eb19a218757cc35a41443743747961c374079314f91d4a71131de2261910f56363cd10c0b7e3bc0ad23c4cb0e0bd1f247b22af98606cd8959cbcb221523e46641ac59b1e07f68c59abe6f8f22685483a8f21521ba08f63d633442f45483a94e11f1d4a330c890a90a7166688bd2443743c93219bda1f20bd2657916937ccf))
(br 137
(br 199
(pk 7 11 0xb48d59a306b06b374af08d1a330e5a91e10e346378c4ad214e10221cb523ce11a305f0d661c5e56f2bc6ac61c40af23665e46ad872d48f2f52308716929c2358d0a70d617a0b32d47963406b3457902b47cb2a37ad2fd95e1320a92b429c0f254b466287888d2f5ed1790bd0deb9a91b0e6448103827cb9a2ee5a42d2bc9c92ce918a6d984685eb5608d48ca761cb523ce7)
(pk 6 9 0x2e61adcf39c61cdf029cc69be7385a56f42d110409861f23c8375930dd0a92b58762468c1916adbf6242f6df85e4cc995735ab0a71f71bf30c1c2538c64785382f4c51fccb68d775bd23))
(br 179
(pk 7 11 0x1e632e61c66c322cd95edfa4616f48c0af3cdb36fc870af0d99ce17633a3c85e81bf23dc166c1e5b330d1f48d875943440e71ad2356c1ce578569bed98d582b4e75a41ce3cd9103c8ad39d696cd790572c62bc58c1ac4795e738f361d8f)
(pk 7 12 0x10b1c166c47c2f4cf5dc15e5688f8cf0dfb360f32bdab7058948c2ee5e90b06b3cc3e45e99ec785dc578b572c72c18d2bdcb345230f902148148cb50205b314eafaf20f9374df33c61c6a4ccabe2d2888c68469ba035b8240aee33c5dc0b247b0eafa4661867861a46246cc85e45e59933c3e440986d9847d7311f19e6183cc67ae634411e3b986fa86884098688847cc348d7705e4cf3bd8f644cd))))
(br 173
(br 179
(br 160
(pk 7 12 0x23e2de67a460812e4336de8dcb0a568c23120b747d936cc36c61c15a2f442b72b7a460b91b9614591a224616f48c5dc550af624912f5d528c18569d231936cc4fc234579a20c36a410e24622912344af1636ccbd75457c08763d6f06eca33526eb0e91bce5a85dc799b32dc5bcc9c1a0f31b6c3b7e63818f375ad6ec2f4274579a2ce8c38c28b7a46cd9860b56b458c614552f4ad0c797a35a4e8163754bd72464c48c2f58f2d5ad2bc64db362569)
(br 195
(pk 7 11 0x2be05bc0651828caf016a3b96eafb8661831cdb31e8980772dd5f70c36cc7a2629b7e0468ee5b82265586f9b6b4b1e5d88f98f16f44c72c5a51f1b916aaf9860d135adf99b037661b7ebdaca1561bb6b4624d15a58f2bd23)
(pk 7 10 0x57b362262bd8f5bc322bbaf63122beed863c6eb2289830d5f19147c156889bad99be32663c1a92d5d516f70d230c327eaf8c78bd9023122ee665f52b47d4755bd0b70bd0bd0d48132c35a4082c6d6b661a97218931cbb95aefb220c36ac2a4714d10af2b58f5a579)))
(br 143
(pk 6 8 0x409726042a416a5cdd52e448c568c317a0558be918af873cb548cad205ad334654a0863b5a1be326a082b54117c64cc76cc24c246b798728c0ea13a28dbf61cc730cdb)
(br 188
(br 137
(pk 7 9 0x1870c750481063d4120603057b0e2eeb78bbb1edd8282408504810bd902c8c06ce8a085bdc366c31cbbc06d48c78c72eee68d61b65dc31ee79776ec246c397716f2eefb85a58f19eeb84082e97a0811325ec12d48b48b798e5ddcd1acc5)
(pk 7 10 0x4442bd230bd0bd15c5dc5d0bd9023199b3442ee5e8ad11c08757dd51b35a463c3325aabe408345694445dc3ccbb9a21e65dc476442b41a25b96a31e3664225aabe40b5a66813aafb0e1a73bcb794631c19ec7b661a74fc48d6f58cdb))
(br 98
(pk 7 10 0x61c22257ad2222c0848d951f557d99030c791ac08130c777ad9d04e8ab1ac1be146618eef58668c387ca82518c77dc5a41955056f1632d2c78c6e49b60ccade5dc5eccc85d95ec78e22de5dc1ce6f87395ec78ca3720cdb7291ade1b61ce5787c8688f95a46f63cbbb9a17b3e4d286547f0bd33d231ab0792bc44491be632a2825eb9205795231e7cb2a1ce6f8ca23b2e0df2ee2eeb78a083458f2bdd705a5870f91fb7dc33dcf63caf7246b67513)
(pk 7 10 0x1875dc13a6e84e9a20c361ca097a5785a44532a0ad6e4444dd37c3223c2b4863d696fc61c386dfb22ff8be386e59a2668c389fb6613f6cc5bcc331c63c63c63d3f6cd6936c31ea08618b79b6c3864d410db09930c2f454b72c38ee2ee2d2c785ea4616f70c102c394131dbf2b41b66f82bd692f6c7830ed6b322461bf42d8f2bd6f34513)))))
(br 161
(pk 7 10 0x3445a91accabe17b48d650d48bbaf6b28689691230c361c34691843b1e61cab2d55f6b435ab782ed8b0ceb162f2c0ade2d237e31cc361c19ecc8c7187187735696b55f0b30a0b1e519691a718b6b5a50850ad17adc8625a335ab4976b19b62de2f6bc81776a4b564d4113f0479762d2df99b024cb5715ab61d5f02d4bb0db61d8f58d67)
(br 160
(br 177
(br 109
(pk 6 9 0x5b87c859d8f2f46117906f976b3b663165bc61d8f1870c79ad59d6f48ca30b909d3e40a359c6f13a5e8d993f18b57c7f1b918f59c35aafb6ac3ad21872f4c7)
(pk 7 10 0xe09871c9755231c9316c7873c322e1ade9185a4f9040b5a738569c933c15a48848dad2d5b963c14c374bd0cb9cb6e42f4644185d5725a70d3b5a2f46e8b7b0ec7a4651ace05796a2f4625df48c3aa6787cad21b562c48ca30f95a4384858b71ba0af0de488378dd2d4bd14dc905da4642d8763d13))
(pk 6 11 0x62d3f03e56903164096a61b22d9b0e3163126a4d6ade17a35ad9b0e19b5bc16ed180ad1568facedf8d6b4ad9b0e638bc8c3b663e419d2f4610d5b3ad9ace0856e5ad5a4db))
(pk 6 9 0x2dc62c39d876cc08f18b61cb51a25b99a14e5e45a4df0d297230e6390216962c17a3e4913821c367569344176488668ad5a4df6e4db))))))
(br 102
(br 172
(pk 7 11 0x47c11f33c8d284951372d2382e682f651902284ef15716f0abbd24a84597a2dedcad28f88f96917b2042d2ab856ca9861c16b4c68b9814661b6e2de4dd8d7348d05cca31560a347cc323430c30dbf224dd1c112a07f11f22c4a96e07f07f47d972ac8d05b8ad98616f67423cc32ac8d1646748448d19d704895a4d11810db5a4df)
(br 214
(br 173
(pk 6 10 0x284d4986c09791790449ba2f25abba0186bb8d6c3b3a5e48d6c42ee8f86199e2f2c38bb98f33a9b8bc811af09a23ca61aeeafaf61633028f84fc7858f061b36c3b2ace836cef05088d61cc35e569)
(pk 7 10 0x6f97917958c2f2408c092a2de5584a8b70b71c12248103b8ae61b0e2de2de05a9bac5b0ee0b1a2c667418f1ded1b0e19eb1af2b4aa62f60d8b3abd8b7b9a0c35dcdd34459cbb8d1af63520ad6346a45ddcf7356f77cb518116363cc684fda915639e06b254b718b2c6c7bbe5aabe1955ecbb85b8c30ab186bbb3a2de2de618b7b0258c8b5a543))
(br 179
(pk 6 8 0x5bc5bcab91e2b655caf04495e15e56d7715b2ae61b6236254d7307cb0216a9f83c2d4861b3aadaf6af80c337430db348d57037dc1634abb1606eaaede8186244f96d430c2f557054cb72d489705dd60587)
(br 221
(br 145
(pk 7 10 0x1690db55c2547c8bd8cf2042ac50db568c56d872d430e30eceaae0102d88d6bbb3aa18bd98b0654a155d436a431428461cbd946ccab6618ab863d7b1571a92542bc2d247af655aeea182bc6b0bb9de0e62acaf6745dd1f56cd1)
(pk 7 10 0x67a6e316af88583755f33d57050af22b43cc29ccf3bd690ceaf62f6bb86a4e696ac78336ee8df33c2b65a815ad8bc6ab98639ac7abe40855868d5730c1b323c5596aaf830c19e1426188a9b91637a40b3211f2040478b2519860c68fe0fe2d24795365d8b2ac8d3451115b03bd8756c29c61ca10cf375574dc58cad8dc9221dd39a508618c594e6eaaeaf854cab0779f237c3bcd163c30c32ace9793455b5a4db))
(pk 5 8 0x48c29c6f9b61232d2b78df30c2ee5cc1467cb9a6286781ba4a95e688c39bece8678234af63c33d775e55b)))))
(br 90
(br 137
(pk 6 9 0x5e463d870c796e316919ba31e31e9b85dd7948c25416730d232f40c348c952358d0366c3ace919baab86e567091ace12ac78a08a133cbd0c319e282d4819ecc9320cf1c46c4996b45ec64d416a5673755b)
(pk 7 10 0x30e5ddb10a0b52f08a08a0b0a2f6f09021876cc23ec38adaf69198617b14162c81063d5360450585254ad0bb9532ac54d8708911a48c715876e430ec5b0a09185bae64a9a212ad881123ea4a96eb99231732bed897ad4b1a05ecc36c55f0a98a9b6a705ad61c0df61d5301bee0b0ea9b1ac5857818691ab6d89415dcdd))
(pk 7 11 0x174c685b8adb5a898ab835ad8a82de8284db12ac695a1a20a13bc72d635042842b42ac569c230e62da5505ad0a10bb8d8b96dea82b3850850aae0cbac6678b98c7b0e2e6b1b62a0a265e88985a5596945cc352ac9865c86c5411670a0acee087a31a4a95a0ab8c71b6618ea2b41266181b6ab9863a837c650679864a932d284c82b4cf37c246ab95915929c0af59c9528c30a8f857b0e508ac8a1b9a22cad30d8d37479)))))))))
(br 110
(br 112
(br 90
(br 158
(br 174
(pk 6 9 0xec309263164a80e21d92a3a5b5061d8b57d67594255230afaca0d617a0ea63b3635e57d675dc62462475057da561c15638b12b283884387f284bd62d11)
(br 195
(pk 7 10 0xe9604af8b382c6588f2f0824c24c8b2dcc35942bc444c70619424448b03f94217e49854c54d652dcc3165850a1058afa499522ee0fe2fd5315330c1266189f95f285a51531860a316493061916388618b703f96e31c75285652f45942a848c6f0af0af63cab114604b286d4c2afa2f4551812ca1422f45d02a92605e578d693a5b8d658815ec0a460a18deb782841bcbd1c55f5f42debe81dc65594b730c95)
(br 139
(pk 7 10 0x5d2a40ba918b28c0b0a2c815c62d5f284bd1fc63cb2854afaa28ab95f02bc73155af16516f061afaabb02066ccb8be61afaa2ace17b372be8be8beaca0af1c42fa5787667b02057986bea8aa18b7855d7d15410ebe85b85b97d1bd652bc33c59430d7d55c930b788e30c1646b08b0930b71ac7f0ecbd62c95)
(pk 7 10 0x88819b5956722c316b19262c857d6505bcab8e228a50cf35f4af0b715757c9325414c4a8c586cc8b48c712f42dc1fc1fc3b15729c55c55cc32fc9306248757c4fc8889e0be9522fa4a9261865e8dea1822c2be619262c9d21e60950955955f13c2f45685955f6247f285a3))))
(br 162
(br 179
(pk 7 10 0x8f96511f2cae2861cb99770c2a3ea08ba116254255e719916f5cc87594b71870c3b0230eb2ada16536ab9854d6315ec3bbac78c28366c7ada3360f92bd8f615874d40b11e5b108ba3e22ee49421776cc5697301971bc951c51f30db9022e57b7edd8c386895ec581c5b92b41c46e53509d3e4c35b57d)
(pk 7 11 0xab050b9ab4847c254af50c50d6d5f42dec284a87713530c1f24989a84189556ca33cd87031ed5acaa18b1b0abe8b18bbaba50430cab8b98abb36aeafae48061d6554c8b1570c361cf91e4930ad9e60b21264a8775dcaf055d731dd1f75ce9))
(br 154
(pk 7 11 0x16d47c2ae498a10c39262b41fca122c59431e57ac23361462c57d55c10e49aa64a80f27c9262fa1261566b4af5949503a9860c30772ad6525445024d571dc184144b1254875dce919b32630e18f0950a3275a95f55762c5f40c35f55745c594d6863db11bf6a57d61d8109195e19b2faaba2e2ae0932bd8f157275871575756d59c3a431e5ea460ab186b78bf61d13)
(br 178
(br 137
(pk 5 6 0xb72de1561422ae4aa2ec78b3831e5596e0b728563504cf)
(br 179
(pk 6 9 0x22e11725445d575f431e31e669ad70431ea988b8a9986ab8bec38a08a0b660a3126c3aae2be45c2ac61a8243ada18f16d2dd410be8e2bdaee0358bf2dd870c492a5740c347c7161d5709304a8e25cd615058b)
(br 116
(br 235
(pk 7 11 0x15e4a83a83b90e23e4584384fc57b5221c6b04f2c4952dc23e22e5792a0732fc47c7761c930a10b70b71265f9160d60be49830e2792647cb7049858d41185172bc9562c2ac1dc06a4a8851841562548766c2e64a9624980951849373c254b12dd77)
(pk 7 9 0x79946316da8ad18f0798fe18622e4382867995e3792ad5afa0d4b56be8abb0e1ab5f461c56b1ebb868d5718f2aec3b020af86a55f255ab5f56324c62c568af861d5b6042b58f16307f56ca9b6649828cc305192ada856d8715b30d810c592a2b58f1411411dca9b665b815e4aa8609316f18b63caf50dab5f5ad))
(pk 6 8 0x5082bc9550c142ae824875345110af02847922c124d144457cc38302b4ab68f80d61e581255432dc5bc4a81d4f92a6c3862d4117b56d1f2fdad))))
(pk 6 9 0xa0ace02756762d410c2ace2ce5e85055f714b71b55f57309d0b6ace918bb8b797715f62cc35f55705faa60cf44ca115f30a30cb197759d11)))))
(br 154
(br 78
(pk 7 11 0x2b216e30d810c595e6940a330db16056105dc31d7345cae8d15659d02ae16e2b5676c4695f4b08d496134462c89844ccb0674452bd7759d5d1341622dc2c41a57d2b45ed5945c028dab5ec6b59c2a650ade0ad5151f30d85)
(pk 7 12 0xcac38b79461451dd170cf07528c0daaaed985cded6755915412661959514a70a28be15747c51428a55d1f2bed28515cd1671554d61cc30bdaca17333c6957b56405ccc37b55911557022ace5f54545c57c5782be146678aa618ae0c32be6947531d5d28457cc58688e602858b574bd21c5b414658afa16d16d31e58aae1b95b45dd7d5151705795a3626842b6d5b3abbabab382855b44ca9))
(br 162
(br 160
(br 66
(pk 6 8 0x47c29ac7b921875945958d05d614e90569dd1651732cae0abacc82751f0cf08b95e43b1e17e22e2dcc795ec3b3a15e14d2dc174a6b1e458a698f18f5bc6f61567)
(pk 7 11 0x47c5f48f8316379262e619e3ca578aa4382c45522c690bf0cf33a10e0ee67b1e3785092646818f7156918f372c3b3a1622dc47c93034a9a31eb78dec292ab38c7830d5b47c74c45c45d8f08d0534951c4534ad61d1f0d8afab7b0ab38c6818f72573033ae496ed58d24aafa045705853a49d))
(br 195
(pk 7 11 0xb717e07747c6698617724c6188b82bd170a195e15a8f98622e2eafa668b1874aae1c118b5b5655bc2debe8b7861ab6b2a3e63cdb6ec15a22e2dc376b298f17ca15bc5f85b8a709d1261a5594b730c2dcc781c493142ab8bba868b95e9e85f8af0578decd82bd8f0499e6e99a217e37e13a3782544e95e5b9e616e1265faa661824cbf0af03795ecd8579f219a0952bc9d30d7d030c704a11e4715941f2b181ad6f2bd8f45d67)
(br 190
(pk 7 12 0x47c1421852851f7356f033cf955c3e54308d1f20cf55c3cd43254cd11f16f16747d85275b103724685b8ce95e3c92a66811f5ed676149d16716761455c0952bcc315a5bd674f5b10ac96d5bc595637351719911f12c1fc5792a1b60ca19645c4991ab39522ce19a8b8db057a862de15e39a3e0ac8a24ab3ae993a6885bc695736155d)
(br 185
(pk 7 11 0x5697e2ca185535c91851992df01ab28f8b2847d4d7243e43e59d14d61425447cdb33415e47d85275676c42d21b6c682ee2eec7b82c68468534852fc10ab294d0b2adec78ceceb62b3830d9d046b3a1e6428ceac9a219b59c29abb8b28b29e95dd672dc534595671655bcdb0d28b1b5ebb8d397735e2aedf97e2c66741165090a0951ac1c15942a8ae508f26796f5655d)
(pk 7 11 0x67416f0b75ddbf08511ac5b3a56823ec5aceda8c785642dc57acec7ade16d63d63058ccd56432c2bc58ab2b3b6a2b21676fd8f2ca56a2e08fa2e59d8b0cf0cbab22ee2b2b3b7e57af62b233a605c503892a068ab2dd99ab2ade618b786857759c5bc2b2df85bd5966c535772bd9d17706fdc136d6f5955d)))))
(br 178
(br 66
(br 174
(pk 7 11 0x57cbd16f2f60afaf6a6ace44c34426e51b1617b62cbf0cf44c2eea6aceeb96e0a72fc184ad028c59704d10568c39a2e08e0aeeb380b761c63a2e0c59562c916e094288815650b360c72856316f15f16f2bed48c3b82c689b8e0b0eab80c59b0a70cd0f250b82b4b166d8d28d2af614255d3704a8f20c58459375bd9d704a15a559)
(br 86
(pk 7 11 0xbb830b1619a15762cdb47c61c3483f8c23ae1372d258dd7184362c78bf1a4951110388feac8ac8db29c4588a8b8255770cf1b65186158b18544c14289b5ab481bb2ad8b36c749136354104d0ce97a3085b8a21b606622cb7124d1)
(pk 7 12 0x1a20d230ed88d1254124674286cead28b8334d8b5a26e8b856cbd8b2124d161c12419d2558f1672dc1265ba2e31631c254ab36cbd50431e30831c952bc508308b0913153092c6b0e68833ca30c7067b1e519261426da82e58d88255b145c0c72dc14d2dd8b18495345b51ac16750c29c254ce95eaca2e16e0c7b3a29ab392a5ea8218f28c61c6680a2ce8324aace12a1441c16957b1655934573)))
(br 102
(pk 7 11 0x16e2b42b25782e62c94e4582d865819c594447f00fee08558c31651119ca73448d0c7ad22e63f82bcc31f25181a22891656828cc30a30af1462caba0b26891a3a8376b482f657a2ec0845d8f58d4311716330c352c5abaab855d1f03cb9a8b847df131a688b48c6b521692aca11572d2e78b49635ed5d56414e558519866d8c783f94647c186578b20b617345c7f0c31d47917722611f45c116b48ae8a7635ad16c692dc95)
(pk 6 10 0xb483587c96330db16f450c498ca0d2ae68b81466d87a6185a4b70adb8209358c36c456a4c75740dc1866d85ccd2a2e30dcd16908b0cf30d990db15319e5b82f8db1672dc750c30cf5dc13d6324da9574c7254a1)))
(br 194
(br 174
(pk 7 13 0x30c54c4fd5906195ebb98e1b616e6593f06b0c32ce674c72bc9d028229a51ace141534b3aee564af6742b2535bf3363360b38cf31c635e95dcb719b36c30c6786193aacb9e2b22b2468638899596fcc36957325406857b48d6762c59c2f63fa2eac8382b3b161164fd5966c2cec588987a59d59c9fb36a085f84ddbb58c58d5954c24c246b38fe2cedf811a379520710d23585ed67184bd2fc5cc5ed4d33c44d6f5dc85)
(pk 7 9 0xcb0c328422ec782bcc30ad0af30c18663bea22b024e82f68bab218760473cc386049d5651759c2b231cc30aca2e13a6188a5092a0a123eb18b3859caf61c1a459c8f93a63986028d672ee4eb0ea085b463d6336c2e659cc6854c51ace5ddb161d412154d))
(pk 7 9 0x1572be15719e57c7930c55cafb5e2ae2be3026d42f45555d170a114661b1611a3e45644fc4fca362c2351f344142af91f0af23e14615f61c57cc3b9a499423c986a689e89ea4617a37e57ab21132a48d0af049abe2ae6798e1422bc9d30d5d))))))
(br 102
(br 162
(br 109
(pk 4 5 0x8f843ade095594b70893445bc5a45b9a230cf9)
(br 91
(pk 7 11 0xa992a618ae97d05896a23e68ae615e1bf2eeb397d5740af6fd6731eb9af608d344274c31532ca2355d15d046986a1868adabe8b685896a17b254c318f08521cd15cd6f06897e14d64430c30d5b59caf61cf30ce8215172bc6b04a95e6182ce5ed1716d08912ab396a5782c64a95e61afa1d20a692a57986c385dc95031eb29125796a44c54c2ed8f03cdb116a57986057912254b5345675ccf9)
(br 172
(pk 6 10 0x1a20c145c688689627982843c855850855896458b9963053b5215645b2e4a8d2ae99e1a215e3442bc1648b37c8d004ab9ec5b3ab48df8b7b2ebe833a14d33da93a4955cd5d1a4c3)
(pk 7 10 0x33c2c455a2e19e11f45cf32a461c3cc67ae67c81becbaba2c63361becbaba67812465d5d37c2fc2ac274bf47c2ba8b95e7991a18618679847cf3344b11632ae15608945ccf2bc15e68ae614e14e37c77089163079314952bcc33e43cc3cd1702ac8d15a678b99e6548ab854a2e5ccf91757d))))
(br 178
(br 124
(pk 7 11 0x58c50d690950b496e428df04dd7b2dca9867a868b810a6894605a9561b10e4b745c9572c316428679be1622ac316b192a8bb6a35815e58cb72d4b383458f02f64a96e8ba9a89ae6053aae2be6d82555f2dc7708912a0490724a96e02c8ea4481d4a3255232bcc3)
(br 121
(pk 7 10 0x63cab1110fe5781fc9195e15d48cab16a15e4dc4dc5ed4d2dcc32540bdb0e8fab60ab186b7a86046a223f829a469465fb7629a29a5face68858856cc3332224590222dd8fe4682f65b8b5214a33456d17309523e61818a5591633a214a105bd8b5a42d233c694dc18633dbb5ec9557421410aae94223e16916d5d17b08fb3ab48c51d49545d59)
(pk 7 10 0x2ac8d0ad22c35235806b2bc696a4390aeaf60ee2be2bda91fc8d25408512a34ab208d2bc284ab0509564582dda90ab3142ac1fcb72349545ccf0890bdab22bad491a14608acc82d4b709baaeacaba45822d6f23e0ac99ed4833d231a908b5655d55c690678125592bd570af28c8d254c305791a05f4a16a4c357433c45c558cf1fc03a94661ab2156285115748b11704582b2338d61948d444ab344df)))
(pk 7 12 0x12a2a428422c790890f3344755740b15b4a90af17d45c0af19eabafa14e6dada7c8564b498606d962b6822eb195ebe9f208b9f2be8e08b4afa48c55c875b4a96d45b436c1162555730d590ceaf612a0c3675692f61691575ec956d5595342ae226bd97733c32e2b24589d12aab986be8578c104a8f2618db1d40acaf6558af0e925469159186186578f21163cc44c0a333d7b255237548d574c5)))
(br 97
(br 162
(br 143
(pk 7 11 0x45b363b962c3ace9a84eab28b829a2a94219e22c95163036d650ad30a9a8eec398230e17d26a3b96a589d214d59c31612ad9acebe8ad813a57b160692bc3bb7eb3a6a15929c5f42655916e388b388bab24eade2ce19168d9b1a35641bf64413aa6ace9ab0e1321624584c92a0e25a8538b52757d55cf3)
(br 87
(br 187
(pk 7 10 0x58c3166ad670c3a6a7c8388b4aba2e61d222878a9aab8c89ab15965d6333dcf17d0798d28e21a56ec795f5650322b996e1736453556d870b983a450ab6c8a6a2e6ac8b686655967417b254f36457d55dbf0b296e1655a5590b18cba861f84e9632dc65d595f4644cd89d4d56f)
(br 139
(pk 7 11 0x16316361c2d2bd865cdf01dd9b4d40d63cafadfb0e0f3825b76bd81f23c8956fd875f58101adbf61c3b2bd83883b9bec396ab2ace0b1acebe8c5967043ace5aaca1e69a8352dfaf61b937eb4b16acade0b3af69a83457b564cd81be3b846976b389361c44cef8cdade1a91996457b01a91ac991dc29a3c895235674d42644a85f99b29c1e42cea699e0b38e63b8952646b12dbf5f557)
(pk 7 10 0xbe86fb7ebd80e917d1c45754d1e43b25412aa698eab8be84aab2b780b5224e955c0b5224e95bc31421cb501bd876fc33a2c99b5bc9d59c6fc59cac833667b7ebeaae031535027567535a956dbf61c0e25a93504eb5630e795432f6be828d3566d6f254f3)))
(br 80
(pk 7 11 0x26a0951e46908d08b90e9a9e210e25408759cb72d40be96ab396e4e9f22fa2ae8b8b502f63bb22a6831d57574f133c116ab81ac1dd7b59cab81dd7b2ae89a2e1e219e19e2fa595bf15d55c5956f09c8b56408b059d6f22c7761d531672de13aab80b155d915bc19b2c56f02fa61c6b6fdb31cd671dd174d4df)
(br 73
(pk 6 10 0xf22b45a8bb9650a9ace15359cc50389322ca3285b92a30203c932c0b0a4e8a98d2aca5a9f2c385cc9913a1325a8f155cbf)
(pk 7 14 0x5689d57422c4e84e89521d3504a90e0438f2a994e3782644585392a3c84593a5f82748b37c1163e40b3b665ed7d534951e4cf0b1831dbf59c790b504d48b2b426a4c96ac39be0ad12a7482556702648759cc505b92a2b4e91e45b430eb396e0e92cecda6a5aade22e2fa748518bba6a1775f5bb1bc564336438a685d8588ad0d5670b131474b7ebe85f4992d43144c9e26785a8b7aa6073116b383588b16f2d49945cdf55c77)))))
(br 182
(br 90
(pk 6 9 0x45818759d572bc499f22f426a6f821c6f81beadaca4cace123264bd123099043ace91861d674d5570918595874d56756caf3e42d)
(br 98
(pk 6 9 0x28c24828cbd0948d16908d1325193a15e09d3e56904c9f2162dc85782344cb3222d5933d571231b61262bcf928c79)
(pk 7 12 0xa6b0e17ab78c0ace2b21be518c747c1a5264f90aba221a5264f919428c8f8df3056504ca2617a48d670234af15a3c8aa2ce4e850dbf056dbf5ed670222a6ace50dbf088b7e1e68f891ab6e1b0e0ee17750dd51be23e4eade518c70af9be0df59cf117d04987729d5f0af8be0b25f85e8f96ec871670bd1554d19c28c5e8ad0df6f5b90990ae9325e837c550ce8ee4c8ad1e4cf55d35)))
(br 172
(br 120
(pk 6 8 0x2f65f8df05097a05eaaeceaba6286759118e1176fcb782844c98eafaf634a03bb6accaf619d57468b160a6942d285dda56759155d35)
(pk 7 13 0x28c15d28c773a43442f68bb1a10e2ac5a5c12f631d5d17c146b9a6a04588755d3557c55cc28ab830a3a98e74aca053b4aaba6a8f83988b37c2bab48254cf55c0ae92a3ab4a26a22c314574692554d47c284314574c15949a8ab89b87109b9465ed5d5949a92ab789a81d86e2ca2ae9a892034942628bda6a0c6b0ab2833d574d4490b795b54ca322cdf1e456c25557022cc557445d3547c1a49aade2ba26a47d8537c9d))
(br 177
(pk 7 10 0x7c8b4b0a0c73a4c15942745dc8faba0beb16ab84a98e1d260aca2ee0daabeabafa23e2ee13a62ace17a5aaba2222ee8f8322d9857d8b5f4f907cafa62aaea68aad480e96cd913e40af9b63c9f2628bb847da518ec386f93ac28b78b51be9e831c919d218ed68ab87c8ea18e19eaba6e1123e58715f0a16b49eb4a2fa2b615b15b48dc13a5ad2d42d59581)
(pk 7 11 0xa6ace29aab82fa2e6a68d6aba2e2ba678ab8518b55756f08881dd5d55d1737c59456c678bbade63848c13a4690e2bd5d065d5d5f42fc57a46b2aae34b5202d4d2a46bd8d289196ac3aca0750a1694634691110bf5dc2fcb7a465aacaab85dc6ccefaca56d7b0bf12317e4aaae15e37c9d53581)))))
(br 137
(br 87
(br 145
(pk 5 8 0x15a2821592559d5758514108d574c52f416d624b50b3ada688214e5a2e1322da43b12ab863d6d504f9)
(pk 7 13 0x73d73514ab0a0a8a4d4df0df14114537d670a29beb7b3617b53405a58f5159377d670d59f222235637962ab8c9861d97043bbed58de32667816233c6f5156f66c5ec1ad4506b2de1111456cd670d626a5156f124132df8acade3f96217b1fcb70ad18a046b523f92a05657b28a9a8c596319b5bc6f23459cb18acaf628a7c92a2499e318ac8ae835a8a28a16a679e70a28d62b2514cf63d9359c0679324d59b2baa28638f15656f2ad17))
(br 52
(pk 7 11 0x13a55c2dc5fa8a06f30a918559b62fc5cccf57414558c36cc52fc2d2a28b296d0b2b1ea28748c7a8a31d63214cf50416915d514ab09a8aea8a558be1b62ca514444a28de5598e1b608748d651355643e5451fd6f0a29e20bb55c45836c9d1fcc52fc0a11fc215635341562dc850a9285450594952dc16f594ab214e933d1705d8ee06f59cab85351118c8b0a933cdf)
(pk 7 12 0xab06d8a29591595dcab45c16a5884455b165564ab48c7f0b116e1b66297e1762de319be07f0db55c2f448c6daae6297e0a2bce0c7acea289216d5945941651b6b9bcea2b1eb1a82678312918db3440c7b822cacda8a558595595cc2dab2b128b8ac8b6a463a55d5bc0aa58c5a5576d42c6a68b4aaec48cf37c87)))
(br 172
(br 139
(pk 7 10 0x17a23e254f305f55d5ec9a8b482555d33d451a418a2d24a9e61e61e63490ab285b8314429d218a2ba918f26785ec155451570fe0f238aba7892a26a5a4ae8d49a50994d4952f48d0550d15a426e5a44d5732740d629847d8b1355bc5a44519c2e6bd8cf264f11fc5cc11ac29351545ec5ec9e92a5149a93a17b61431eaba6a11a2f616f154cf4d425569514f1124b1)
(pk 6 11 0x37c08703caae389e24a84282844698a1571c4953c469014262826471254132157675a92548d3c4cf5dc25455c55c7123404cb5234b3a5ea460f22ee16c693cd5d))
(br 121
(pk 7 10 0x6155b3e4a081bf63d813e43426cc6f50409523458a3e12a2349345d6706458755c1620c7962c39268b86151f049a3ec3a82b3b6a053446b7ec7856cb75dd9116518f3e433adf98f2656716f3ae0a696eadb221772dc47db359d415cc1320e646ace2ca19b1bce916517d5dc5f41a59b0c38f2b2a6ab392a1264d40c5a9ad093566c6f03b8de16e0ee3c86e4683c8cf1850f20ee2545b234992a55d)
(br 139
(pk 7 11 0x468be11a9a8248930679b555d353c4b108d1622ae7ca7a11a0c61125bc6b08d4d4b10cdade09908d4d44925411a9a863c18d914d4498ce13224c1be156c78ee9a8d6589e218563c2fac08c297d6cc126c78498d996ebe8f209363cb172c53464c356a6b1eb685b4b559438ac794d0bda9adaad204cb7ebd8678c7ac631ed584c87331e31e5a89d785b35f46b3e567)
(pk 7 12 0x37e5a8b7a8230eb9858d4d06b1635ccb527a1bf2d432e6fd73505672dc2bab39410bdace50459cab96f37c15d5ed6702f6b38d2aeaae25afa0951d2ab92608d03883d2549959c74858d670853a5415dc0aa5b48902a8de0b15bc0438891ac6f2c5b159c2347ca7a548be85f56375c5bc3a5636441ac5584c96a2c64a833ab992a37ca959d4163ccf))))))))
(br 154
(br 86
(br 112
(br 190
(pk 7 11 0x2ae1262be4a986019e61b165dd4d28c30c30d8b1b95b5570d5926362408951b11b12f2d58ca2f250a8ab3837cb118530c8985e59d1571b11a2a28a2af2d586c54574c12ad8830d452eebc9023161bebd8bc87d5ab6c545615672742dab286e58b2f23621cedcb0ab38c585e59b594514126ddadab3a8655cb5)
(br 90
(pk 7 11 0xa98a98bcb02af862d650255530b32f2bb8a2ae831a30ad8b9ab28922a61666b565049beaae84a8b35dc5e4c28578aeb92b9a8acd9d20e0aeeae891ada8980b2916c38a21f5605790a118148d856b461c2ee6ad7351461c61d456e45dd790b32ee51405d66d455e5d91773161b95cd456158d073a462befa833691b0e515855b567)
(pk 7 13 0x63408a5b567514422ac8faada2e6a2837c511ab2b218662d536158d244344a28918c596d57c2bed68ada26c78b64280bf5cd5362c3a42142ac2ac913a58b5e42bebc8515ad0515ad1148559416f1fcafb5a0af11455c9d6755904584562c684734a92cc654ac8d08abbeace93a5e55d45c11e33c3423480aaa995d68462ca2bea74af233a18d6b5790d6af2e6a9a48835ab3a3e2a6b78519592049d30c60430ce92262ce186bc830c915655f37ca1)))
(br 137
(br 115
(pk 7 11 0xcd9916fd6d5ec123634cf0c286f982336f084eb22dfaf6ac81652346cc7f37c2dc37c7f61dbf0ba98f2bdab08bb260af6fc0c896abe9bed9af667a8a0d16445b4b384e91ec386fcc31bf322b399e17b6fc2cacd8bd8d386859d1657059b514a10b38ceacaa285a96733ab6b7ec39be0911ac1d2bd8bd866c8f514514a161cdf05158759431461d675b4b563d5b)
(pk 6 10 0xbd8675175bc61d5b5945942ca63d4559d7d117015edf99e8ba9a19ec786798f56c45c33d8f1872ba37e32aaeab612245c6742859b5755942d6f5cc59437eb682ecc30bb36c36c594c35bc16530d175ed4559cdf))
(br 97
(br 162
(br 115
(pk 7 11 0xc88cf0366ef867874ab6df95e0e96fc366dfb226faf6b38644e913a322022d7d1ac22c576fd9b37c1912c45793a08b644cd9bef186ad6717b0d8b7ebbb220cf6ad730749becda9aab85351f0a114d59c11a609be33a5e4c89de58856c3f19b5342841424883c850922bc854d852743f153534ef0550a115b1d4830c123cdf36c2b61f8142bb92277859456c3f47c19d56c3f3bd790b91de11e3486e51f2454d08f07522c5a834881244df3a587)
(pk 7 13 0x2cab784e94d55c2cab79575dc2cab7957051b3a11e1468bb36b3823c69162609be0d22f21a4a10ab9165a8b38b3ade23e322aba9a2ca16f6455742c793a42f250864450aeac386454d55c61cacaee037e1f942778cdadea986fd9d5dc0d2a98ab86781ac3d2bdbf64447ca11b90f0aee578645cd1c10abb22e687a3821a9420518ef644a11d43bc64433adfb0ebb8d23ca9a0b961c1224085f48133d570ce97d1246fc2042848b2fd9b5bd0b3a573))
(br 172
(pk 7 11 0x57d731be15b64433664466c56d91245bf59c1b36fd670d195635aadb22af9ce0a12740ce9228f8674915cd0b3a46fade29a75431aa680d2cdb3a604a6baaaf8ea95d0665d50ce942aeae6858ae8dc8dfb22c68675732ba3720d2c8b1ae7a9a7485ece904891a6085b4c8b7e348c89426f85dd5f1be09123c6046448b37c4eb7e15f3bc1424093a15f6fcdf78c2f45dc33c17a578cf6fd7319b1951810f4ae89d5cdcf6754d39d57)
(pk 7 10 0x8b95f0bf1761115e463ab6df8a1afa05f5bb31d5f09d05ea46bcab6b786d94d14d13abeaae29a23e5359b18213a055644912c423e3bdc30be9deab9b67382d56703bace5d8b3aae2ae2aea6abe2ae16a2ecabacebe855cafbc62c4244db304df)))
(br 92
(pk 7 9 0x36c22c5a9d21b608f36cc10db0b12caa19de08b1e45a9d2be88f8bc8db04e96268ace0c89226f9d222e13a5885a9d2bb81be409d2579ce2ae1be8f83048fada32ab98678df06798274ade173684575957848d0478df17739c75423c85102e79a208545ce964559)
(pk 6 9 0x9516a17d1be7499e03b45c5a86f80cac89be409d27382dc10aab8858bdb1e46842c952dd173a4918284811753226883297a19e11e468f20a682355d1705158f5ec63d17644e939d59)))))
(br 94
(br 112
(br 90
(pk 5 7 0xbe92ac6857c952fac5bb218b2f2a9b0a123186b78619232fd13)
(pk 7 11 0x5f8b6057aae5f89518d3448515917b56c594c084eab2abb4a15711e5f8588638cea222de5197e0c355c6559c36644c8b89a14612a4081a892688f28d11795cc5ec254b9aaee98bdb0a3293abe8d9839d5b44c5bc57c2555962c89aba1597341a157da92f2ae83f91315f5642b2ce8bc8d4aba2687a4e8ab95d2a51704097e0a32fc30abc857c571671a54d0691850d4b1a4a8d614623ed48ea1591e488a985f56f23c9d30ca1))
(br 137
(pk 6 7 0x5799e09d6fd7b1bf15d18667a9a08f64459c47b0e37e186c897733c0d12bd7b08f068922d88d496d5ed8763d5b)
(br 172
(br 97
(pk 7 10 0x2844886359127408bba62eda927417731ad493aafaae0c88a15dc06b6fc9d17d5739c3662fc146578c76fd670c757c684c88204a302f94643b3ab78674a30a32046346442f6e78c6867b22df8d6d98c6862ccf70c1731ac5f99ee7b3aa686a58d0aeb16b98678d4976bb8d299d31adf870d9d0c6b926745f5bc8755cf1)
(pk 7 11 0xab17e469222ae13a392ae847cab45c5f39c08d24d570e9a2e0c52346449d5bd230650d10d62f9ce1a91930bbaae5bd9b062b524681ad5739d9d5742e662833a6294637e31a348bdb0a4a91a05f1ace70ce99131a1736756f7342fc992c5173c4af))
(pk 7 10 0xcf02e59119cb115736c2deab82056f28c162488b79460aeaae4385f4cdade12267946b398a19e1bf19d61d4d28c1464e84ea9aab97e788e18ad9462b62e41e2c8962638c88afaea14619b645c30c8af2eaab6b7868c9d55cef))))
(br 98
(br 137
(br 173
(pk 6 9 0x47b3608d5140d623d9b574a1023d4537d8f05a8cd8db08130cdf23c0fe3e48d06308130c8f2bdbf0e902bd676fc5358f0b505a91ec7b0e73a462de1865342bc30cb5574e90af03e4b52bd8f39d73)
(pk 7 12 0x46b3a1b95b57d17d17d66c6faba08d5cd590614aeaf6738ea89d0c9b42aeae618f6ac2dadc83c8badf83446ad792345bd5d5cc3a436c6186d857986b7830d175ecdf00fecd9a737dbf02eb7ec385982bdbf61dab39d7d51430cd8833673ae60e745c39d236e45b439d45030ce737c9d5f57b53567))
(br 97
(br 78
(pk 7 11 0x8f822c6956c2ae0cdb82abb3a0af1cebd85f86254d3c40bf6a5bf5f5571ad672041ce7c96a11e36c1a96546756f5d4614ae99d59d7316f30a5d45bc47ce70811ce11a204af3cc61c22c438bd9468b8ab8abade0de8fb366facebea8a0812840a35cd7b028453205573c559)
(pk 7 12 0x22e2d4af9be2ae24461cb539c15d5ece72ae788a68ce8bc9b95347902ac770772bc795f46f816ac396215e23c7939c19ebe8cd97d5bc1ce2fa2499ea685085f5b12c4df3c54559c0e962d5d0caada15e3bc6faaee58778e924c29aab830aa6af6738ae9be3c828ca2ae62ba19b59cb98f2bd8344d0b3a142342d4aba0af2045345bd9d5cd4555cf15648d))
(br 92
(pk 7 10 0x59c36cdf2845a82ea539422d4931750d496ab38ba9175340af2cabc9d259d5d1e45d45d40796a5877354d0bc8b53a40af66d7959d5d5cc18b3bd571a115d21d6f062d5d1e5c915d16a0f21ce5a8ba748b2aea0e718f6a479050b525a9731ab0e711a0e76847916ad4abab3afa0126ae9e6b98ea055cf37355d13a5080b2b9aba1222ba2e6ab99e778c79be2f65b4342bd96d19515764d73574e723559)
(br 172
(pk 7 9 0x6886f96216f2aeae9e615720459d5d32a738b6867ade0e73c4d1039c8523439c9d45c2f6c59570e70c5b3a78aceaea4619d1176140e7654f12049d0678e755c10b3c4cf03c86fda96755739d5d19d0614f11e57b0d4b3a1a96dd4d55d1723573)
(pk 7 11 0x6f81e57d1a41226fa9a0e761c1bec3a9aba8bd8d102c46b5351714d0952345ece7574534574469e6081162d5823c2cd5d1e48d39d870f90790b13c43e49d53419e6f8791171a2788798e727439c798df02cb725a91a40839da103c9e63c673b52aeafa1e6336be86a55d2d439cd15cd67)))))
(br 112
(br 78
(pk 7 11 0xa297918718757cf08af8142c2aa6c3986c08c29771851770b72bc5dc5dd1f6ad735158d0bbb362555d1b1030e7cb564ab525dc0f91864ab5204a9868fb16ab86c5855157d0738738738d6269a20598f2738739865cada1722ba88839d5d28513)
(pk 7 14 0x911133445f9e1093068ace738ab82e56739c85204b985cc166b39ce0d497966d651731ce05e4d4acac5abe34a34a2f2ebb9ab9b9e0bbb525e56515f2deb9857da50bb98ebc92615762c2c2abafa16f515cd1572fa34ab992a43b3674839d8719b5dd130d6af22f617733d9330e5f5a959c4d1455d))
(pk 7 14 0x15b2bc116235672e45b45b57519b18523412ab2abab38e90cf0ab9673e4af0f911a61812a0e616412aae89a5f91a688c3157061b0eb395e798e95f42e6c98688c32c454c61c5084e9a257863dc116616609a2bab69a243972b38e939d450e90e957433c618e906f8ee11a68857b560af6fc7f19106f8c35ed7d33ce759c21674815e30d8737cc7834414223d9b37d8706559d5d0df08d63c37d675b4e756d13)))))
(br 158
(br 102
(br 90
(br 121
(pk 6 8 0xa108a1455955d0ca942186246ae91a4a8888a1046aae32c5a4855b42babd8ad82558f55d955dc63c32d7d51481)
(pk 7 12 0x15e48cc305dd65177574772dc1662c84895d08d0a72c45f5d92a51137c30c0b25791a0b2285d506b02c97e6197a352142142f48cd97abe8678af1952d2508285652b4382b286c56557cb4b1e14232a285e919b2f57d78c81056c9560412a575e32bc5ea460b0a86289c10d4aeeae82044a8d62c4af08112a5e96e0a95f4152be95d0655c1205655dc57cae82055d6541957048159443444e1))
(br 162
(br 190
(br 97
(pk 7 11 0xc386face3aa3727cade3361d28582c59910b61cdf0bbaf62dacd843b56b78568eaaee37cef55c3027085bc59152ea822e469becc9421bb5dcc3837cbbb7eb386f88b8ddaeeef84a87c89512c5dc79902dfaae06fdbb5dc6fd675ecb18408338cf216dfaae0a19e61e6bdb7e37e6ec65c376bdb3ad5aee2da3aa5b48713acdade098286778858ef2046507991a07516413ace81adbf62c813849528caf)
(pk 7 10 0xb7862d8f58c1527086d9deab8cc816e549c2568ef61c15a5888d0589f2162509b605895ac782a4ad55d0b37c30264d7719918f0ef1157b5940e11e64aaee070b2eea85b4b33e5655bc0953e4af1422b415e6c4e10af3cc8159c1e6468ad03cd43234ef0254f93840674957a5c9385770bf07f21650caf3cc8155d17))
(pk 7 12 0x19e03c99e46aba0284684af30eaeaae619020f357419d1e6b3b428b86196e0bbaba1172bae0845d7711719b0f35dd5d2bdcf5bd9d302ac868c1de46b3a2ee15e798ad59d170f937d8f1871876e42b270b0217b5dc1ef42cc7b0ead830c810793cc08a568c30c33bdc10850d88289c24a946704f90df0f31be0f31bec5b82df8ac8f366d5d5bd9d59569))
(br 178
(br 180
(pk 7 13 0xac8564f362c15f62c598ef3e411670aba538302a1b462de5645d428cf35dd9d04aaee3cc2ee409de1772547980b11022ab3abb9de5195e0652045bcbd850da304a8aaceaee7797a2b20bb8beabe17d095604875bda373416f5649bb82ae9c25098615d0bf16f2b261891ababb9e604a90222577286778da9b10c30a1b9a186ea92ac0830c2fc81254284bb9b157415957431ebb90250b82ce9c28b80db2c5633e4df)
(br 171
(pk 7 11 0x32ac3861b0231e61cc08c7861b0e46b9a18b06f98650854c95195346d9ab2c086db0edc8bb836dab6a4352bb82c58f5b5cd17705091ec38b698b36db957c1992c4db10b1ab11333af6b7217ac08afb322c644db130c1127c9be16728c508af92a1d5332618ce850e056a41465eb1e778e15dc2da468f90871772345ddab254f345d7d)
(pk 7 11 0x8b9e61173cca108b9e62ee326b795d32a46b9a1de14261854d6f45db90654aeb82c5888b2e32ae68382d18ca7a416f30d8b12365dcd1c11f215923495655b94dc2dedcafa2de0e091a10b6e59961c31ea1afab183846d8bd6e4beb02d880acaee40aba302a69c237c37c3522ad113845b430c810c333c45cf348c8d0d484a95eed8bd0a70f0aeed4abe0957641e64a982ac84a86f881664814eaab212a081255a93e4451af16350db15f57b)))
(br 186
(br 174
(pk 5 5 0x5eaee788889632a6e183cd7717733a19d5dda13c57b)
(br 202
(pk 6 11 0x44448c88ac60889623289f8a9b1ecc8f90658b0832c5558d7d3e40f9152c58ca588578950a18ca548eaea9462c2196a9b1a1110df63d630c356d7b)
(pk 7 10 0xbd30c1025eb0e2d26647c85bcaf922618858bd16917a7cb0e032db95a41676e56957d6d45c1026586197a31e15f58db953445c3e4372c3aeeaf8bba9ac681865dd5f0f96a57d15b15b2da778889bec8af70288a0c322e57877877a2e5e85087cad215f5b5c5061ac62c6afafa0f11773bca30ef45cbd19417a0bd57cbbad27c828cef15f45c0a3444a937dd51d5cd)))
(br 66
(pk 5 6 0xf311a5185656f17754c5742c5594dd170ef13f162095564cf3c4a7)
(pk 7 11 0x3bcbb8f3028c8130c8f67433c5dd170ef0a911667986a182465399e2ee0cf28cc307f0a330c8d3cc18631ebdab25742ac619e615b186c09520c362cac8beb420ab54c28c19ecb828d6f2aecebaa61b022c9c250842d590bd9c22ee46aba0810b2708408a13cd571230ac8cf03ab1e2c215aabb3a85afa10e0596748d48ce129c2c219ea1afa1435dcef0204a155c50c5ec55d77204ef05917d2042fc5bc5ec81285c5384a330caf))))))
(br 90
(br 112
(br 180
(br 199
(pk 7 10 0xc38af0859a36b4a10abb165142f4704a168da50b19ce2842c650ab6c2857c39c39d85175871771ce08f204a168c3fa6c57d08d0af205ad0175b31b958c59d5b39d8502798573c254b75946f2b42f45dc7258b55c55d5b1cd31631634662cbd7056516d61589)
(br 190
(pk 7 11 0x2be1636d5b90508b1a86d1aca1b959d851171ad514336cb8c0b5e2c63c6c5abe18b2ee8b8bb81e6b7b8ed1b5aa1aca316694126c58468ad09330d1775557254514498a2963061a8a6f85598757ce7062d1725445cc0b0e0c3255a555ca916f18736203f97e8bb4aab8d88d18784a12c56557cbd)
(pk 7 11 0x16339c60457caeb4abb81422f57739c50c61c6258b57c64c73d9715d69577595d70e71770af0f3285652545e8ad97718d30e55d5f04791a35ac08142d1b5e30ec5aca4a862d89047986af97a498b69570dca8abb81422f58b6955f03798961c0e72dc8f68d65205b316d3025dc372c58b357d23)))
(br 194
(pk 7 11 0x2a62a62e85dc8127e5b870565177574a9a220a156c6ccb1837d6354c2bd5b6e58f0c3aca30250830ee7ac61b158c18e88b0eb2aa61771ab595cf1957a55d0bbabad2a6e2ce39e372c7b0216733c68c705875bc30eb38bb8cf18763d630bd3c622e255cf5bdb954c17e66d7717730e07905591a2cbaa579b116f625f557523085b725dc1b90de85b6236258b1e079be2c786acc39b163db959d7d)
(br 236
(pk 7 10 0x36ac78d7aeed28a1848dd55dd950c7816ee0902caaf60e0b2abdaee2f62222decbaeeaf85b82dcc335ed68e7823da32eec78b1a22e08619af0c30ad16615aad902e0b2ac3aca0e72165986e4b78d4af6b28bd8b2b0eaf85e8c38d290230d6155d771b30cd8cbb72b3aae1676c56551465435adab0e31eb3839c85b623a430e30eaf9260bb8eeb7986a1b461d50409cedab1e2ee3662f417ac7902738c355d6158d7d)
(br 250
(br 26
(br 190
(pk 7 10 0x163284187234b339c444811632de0936c56505bd43654d282359515a14224cc3755572546d46958908f07921c49b0203aac5abe49aae2c6166b08b0ace738204c7445b12a430c5bc812ae1436041862cbaad880fe38a2e30e7a55f694bd)
(pk 7 9 0x584bb861d654fd370b296d55c5b4b2b0eaf8b38625654dc2ca5b55730eaf90216745c0adb2a194a94dd811770d1b16af8d28ca95ac38bb8c598957d5d595110b7a2259c4a96115f1ceb683a46fd9556c6b433c68d6f6555360523))
(pk 7 11 0xb7058cbbb8288aba1575dc29c4786cdc11adbf0d9aca9f902056d95604346c0aca4a8b29022ca061b024abaa5b8bba229b836673ada2ae12aae873adad28b78ae96d69418b445c161cc4acaaf8a28811632ca2866d46dda5195755572557d))
(br 40
(br 264
(br 74
(pk 7 9 0x15f042c6e58762d575f42aebeb02030d876b5811b955d4516115b6042c22f6376a1aee18b824b0baabeaaeca835a508ad96e63d8118110232a7358f06b0f25bb522f6366bbabe3020abb26c5b72326302d594534661dad5f565)
(pk 7 10 0x48c39c5d2cc6542ce56ca16041f162c50d815f44dcb7595e109311a1ce28457d0b22cc319528a1422e58715f1a95948b187187444b35745f42ae57d871115f5b51613821c12aebb8aba22aeb2a0f38a2afadc80d9b9ebbbc2bdb52d684dc57c6558763c0abbc2c3b2a88b9e17b6a473d3778dc159481))
(pk 7 11 0x15b65463c15b60457a46ca8c097b28a8b8d60b2abe142b7916618b286256544415ebd8ca98944523574694b2888bc22ca2ca88aba057af632a88aba34ab68142bdab617b56dcf0c48cdb4abdabeb2b82408be86557d55c63cc48bd8b1b1eaf85bcc9bc2beaca35e63c2b6caa4616751430d6519558d7d60495))
(br 190
(pk 7 10 0x61c39db508117a03b99ebd8d4ade4aaca10b62c5dc0bd6fcb0b16bd8d8b0eb2abe3166c46a4362cd90235230e5f9865e831ec087558b24c95061b02162c5952da817e8b9b32a45845ec6a45bdd5392a1aee4ab2aab8bd8b68619b92856f061b0e17b62c950c78d99cec3b7230ed8ace31610b6e4a955d45)
(pk 6 10 0x9f8ca840aca888b6859d6d6d460450b2a17a2056508f1675b5b963c2c20b2c0b2a2222f6eb831e62dcf6a46cd8128565032a54a22c08c3881050b8288acaf0a6e222222bd8575e15dc5742cac3ace30e63da95b55f)))))))
(pk 6 10 0x50986798a28a29161112e4b3058abe1572cc15d33c56d812842bcb3155132f4e715d187123142b78244b157c30e284af8ea6398611615a2de22c22c5930d7d514e9))
(br 97
(pk 7 14 0x126ab94247abe0db17e509227086a4352d1a86ab9de0c756c1e2ae8bb8bb8db61c564284356b38e20ae47922e7ab65f86449b98723cef1772a62d25dd5d5bc0a12fc18e0e24794215324650922b79c23bc956141cebd8c3ab615d3c56f0e70ef0f11de518cab685dd6f0e70c750d5f059da13c55d58d750508b68468a133d5739c0a3155430ab8ea09923c550cb985574a18caac9de0750bf23402c8aadf95f36c2ba3a97e509c2143234ef24565)
(br 139
(pk 7 9 0xfe42833d77169594ef0468b4acaa182ac2b46b5ece72bc15e15eab9ce898c58a105995e0712bd570b30f92855f274177574a115d5a42bca98598bb9695bd5d274564508ac8650a98fe5093a4ab0a30e2b25742bad49892eeaf9420abb16c48bb98b57569594e1)
(pk 7 10 0x428c08ceb0a1ceb286d873acaaba260c291a788156bd8d67384685a4b290a0a117759c7f58ce72e4284234af0baa46177615593c5130b302cd7748caf14216f70442d8b2b2b4842cacad2142235a5254284734bb9595a5653855d)))))
(br 162
(br 102
(br 190
(br 171
(br 109
(pk 7 10 0xfe518274b342c0871e4cf1de53861cef30c2da44870b1a0409865189d2c4df0c30c32a430c2da4494e7c87083bc67b5654b1a2c46906fa161de1bed998610e10e6f8dc986c683bc6182c8811126fb32589421be22e081664df6cc29c798678a311e6fb1613a13a4785b4570d98ae5088f18b28cdf30d1f)
(br 121
(pk 7 10 0x16a1020813149530c28c5a842caf0812f651986eb830cbf15d16a0a91dcc333c5746fc45d1f09533cc317b0628519868ba3e0c530ccf204af59c6cc664b505f91a6886888baee7780ee46b320653325783a44ab323b90261b2216f2546ccd10d99868b8e1aba11732a4e8205170956a4a366559)
(br 103
(pk 7 12 0x1f23488137c2842b4690691c24a82b4c5204c3085a3e0f91a466c8137c2844486cd8b2543e422c951a4366cc98b17366c5e4666015dc8130dd707883e48915a146409be588204cc98611f665b311f33ad895d66c50c66c152348349122ba468cd8d9942409be31a70a3e8bace1de0ef2a5d50bc9de1620a10ad1148130cdf66591018b42cc56a55d050c772343488b842da95742d1d52babb8348e191a0c530ce91953851f25559)
(br 97
(br 187
(pk 6 10 0x3162f23bc1dd1f75c3bc146779f219d316d897b205bb18b56433a29ce10890811ace903aae9b76539de1d28fbba0478ee3a51f1bb1bb1dcef15c5b43bc0373bc6b28d7b0c8af61ab3bd6d12cbf)
(pk 7 12 0x165793845e4e90674a1384204e97743d0349d2d4b7e578cd8c38589422bdd71991992f22758d0810a91026285e599284b16fcdf045b7675c6cce91b32da62c22d9b0ddb0e66dbf37d1f0a71bf2bc778b68b1ace518b7850a166f8b398b06ccef29c12a4695e2ce2f6ae8d225b1a1161422a42a48d0cd95d12c8b03b8dd99b664491161436eca3204df47d17))
(pk 6 10 0x568274af15a2da0febb946564810518ad0f905095e02f8e65791a0a12d4a36648137c2d4ae88f8569be4082b55d02d4b35b42cc2bcb55dc1b36657947c816ec655593850b)))))
(br 177
(br 143
(pk 7 11 0x16f22c678664c3b6618b3150b30c046a2e4a885aba679e20a1316c782a4664d6851a160c56a4b6aca14614685b9240b1e6782ca40b0e2de15a116508b3902c3a2e619be1be2f230c12a688b996a16a678c3765770a718b5651705ac0662cbc96d42ce1)
(pk 7 11 0xc7ae60db42c61b2216561c595175b42e650d6f0a10d88d8b52b29b60df284284cb42d8f0dc9b15bc18b7350b1b65082858f32c5968c1be5080bc986e5ae6b7a160c594e57850816d724812bd8b37c040946509be6d82a47c94e0234c5204af0e6902509be67b1e5882e65399e30c2ea314c33a40c795ee3ae63321057938577))
(br 183
(br 178
(pk 6 9 0x396352cd83c28b8f36a57b18f18f65c30c5655d42d730689e617763cb38bb844b1ed6b621e611a63c31eceb5ad882eec7b46c0b9a1ad69c1e657b1ed4a860cebc2d68f90df0799a2f0b521ad0c359cf96056d)
(pk 7 10 0xcd81c2ea842e0368c9530c5ecd1033c7792a39ad691ac888b9431960cb45d1319b06faf68b8b6a3e618112409be6343366fb1e10210e06733c5bb7e619e618644c204bd9e68b95eb388b8f30f32dc2ee1d261af28f832ed39862f2cd865470b9206fcc5765a95650b5cd5d))
(br 179
(pk 7 11 0xe12bc0d3bc2d4aca6f80816fcaf3cd5d17706facaae8bb86f86ec952bcc307995e37d656fc177204f30ad19b2040452bc813cc9d06748123411ac5857b66679be8fa2ebd81b336c61b7e6f81b363cdf36c2fc36c65cc337d172841650bb3e4810df30c1f2408c310c6a58d45c7995e1e616d3cc5ec2fd6d45d8b0c79be102344f302ade1079bc24091a8bb661b33cc0ee79b7e07717e798e182b4896ccdf45cc347d87)
(pk 6 10 0x33c55a2ebb8cc87791a08d63c344c56a57b06d857b1e1a233c1de67a2e0e933d9b1990d89bf33c57b1e55aeec98384af0d4b1e6f8bbb461e61e68f8619de0ab79c6a43cc892bd8f06a57566c47d8f37d175ed65)))))
(br 185
(br 109
(pk 7 11 0xc78692545bd5d1cd085a3e2de42d8f25433ab7abaac82d2ce90a10a0c790aceade679f20ea175214b782baae258362b28d18a1b8ea9ade439de02896eb78205533bc051902c39de32a33a028b927cb2a4a8ceacab7ad21c21461465b829c85384b147cd11430a32846e4654b747c19c29da70439b92840a321ca169d6f019ca715d573bcc3)
(br 91
(pk 7 11 0x9537215d42d1f05bcbb92a5780812b469c955bd0b47cc305750b47c4a818f254892bcf92d429c2b4b502d4cf0d12bcab1990d118c0953445318657ac615b2bd875dc2fc30c382ed8e6b8e43adea99c212a23e5c85c86e0cb5bc8709502492a5784197e618675b11530a92c59107f10e0c32545dc4d47c12a2f82c4255695bc87214813441675958b2ee16c1c24a858828c496d417cc5b1e2de439a2428384952bc63cb785916f59ccb2d4f3)
(br 172
(br 104
(pk 5 7 0x2de040b3ab49561632bcc30b790e18f5ec63d6f0ab0e4670b117e32c2c485204f3)
(br 97
(pk 7 10 0x67aae3bc47c678ef5740a68578ea3c98a798629d22de23e37eb787e2161e4cf3849511f1de33239eb7855c2456f65455d9973495079ade0f333c8f819ee7b3a1d2d4ade858b797758d5d0e41c25085dc28c77177285c13bc6451f037ebdb821e673d9955c3ce153145cd7056f654386ab8558bf0bbaae57b9e2162eeb18f347c37ece8799636556f57481)
(pk 6 8 0x5bc858558156e0ade439e61e6166336a6b1658ccf0b1015ece91aae99e157574ef1b539a0b216f54c63c3fa161c92a2161563382559d07919d2848533d5d384a7)))
(pk 7 12 0x64c44d870e11e65482a42a57933c7094e1c23cc5a42fcf32a419e429f25a821439ec8874aa6ab99e36a1875b4f32d4177384ab0b123e799a20f30e903b9d2322798920d8b22ab9676fd772bc3cce78bbac612a5b42a6b382845688ac8af2ab99e1531575dd7910e7798617e33cc985fb0e0705915a5cd5bc6d42ce28caf08732c30ebc854db55d4b690a7996a0579c255851847ca32fc5bc873ccd163c81))))
(br 180
(br 109
(pk 7 10 0x6f85482c5533bd870950df186a985482a6e6895714c356d6f021d533bc21c58cb799e3bd170779521661cd704a3017d8710ca9204df63c1a2c986fab6316b183bd8b18f58c3bc63cdf56d870655cd06890e63d9d62d6f5941bf30d5b06896d2c461cc359c2ac6188b96d11730d9b0cd8ddacae78ca9657858f5bd1f)
(br 91
(pk 7 10 0x16308f08123e3458f56c5dca9a861022ee0689f2408ad63caf18f2ee8face04e9021a24295a23e2de5dc215530b197747cc31449500c347d8b58dcd1531c1594595170bba3e6190232ab231e1a2ad847dcf063c812d4af59c2bca1823e1bb9e22e2eeae8c32bd675ec6b457b0e33a18f3451f17707307f21ccb15e18f2ee8f8654871530b55ddaf32de1204594659bf2a61a2bbaba2ee2bcc35bcf3)
(br 172
(br 183
(br 231
(pk 7 11 0xf30619be0c359ce12b5ad09515ac8861837d8131ead8c087788163c186f1845de36bcaf0af0f3216c7a3ec5b9a1861a21c362d5d65c04094255a1633c022d8b2b51778cc337c15e3188b99e1772bcc33bc04eb16ae82bcef45c793cc63c30c68ab60af30c30cd1030cad704810ab1422163ccaf5758b3859d)
(pk 7 9 0x85a3e0e1abac5b3acb8678459867780b92ad1718b575c13cc6b415e5dd8b73412a30d8b1ad1775759702b58b45c15ec5aba15e15e19b62c45204d17059d38422ec79912ba1be19562ce119135ae08678c30c318a6f8ae9ad38597735e1))
(pk 7 11 0xad5dc6542ce57bd24ab3a0bb99ea99676b517153031e40b3abb9c2196799a22ce02bdcf3cd9d5dd5d02b4df45c11f345ad5dc1a2c7ab632e09545d8106f99e3cc18b1912ade337d1747d675ec45c45ccf18610211a8b8cf02042b51765d1f30cdf047d9745cc7831e8b9c76b57718f056b821b973c08142dcf6858f7358b38563))
(br 64
(br 199
(pk 7 11 0x384798678b68ad23e708d98d990a79b820ad2ac6b4cf17916d6b50b0629672bc21ccb17904ab22d6859dad5b45e4b6bee429e65a823e709562de0b7aee47a3e799a20b11c2b185b5c11622da19b5bcc3b3a7085b4af23e79ace8b8708b795636647c0a347cb158c0e0956ce85b5c566d675bd1703591356c5d56305794217e8f8658358329ad17ca12ac196285ad2c5e142c59c18a578a12c435a6c442dc958d1f33cdf)
(pk 6 9 0x61a2e3cc0eab3862cf309d59cc35dc3cc42cdf057ade2de6f82bd773851732c1e666d87061a2eb18678c390b3cc708f18859e661aee8f8079b9e8baf61e6bbace08b9beb38b18ef5dccb0734bcaeaa9977595b3))
(pk 4 5 0x7c86f95a0b13e417554ccf284ef)))))
(pk 7 13 0x1de08ba3ebb8a69795ec15ee0aae11f5e417703aaee6195ece85dcb3986ababad08d9847cab3441752dab7ace0cf7055745d8f02a68ba165585f8588575772ad1f08d17e579e62162cea68bc8bc9de11314d2fd5d6855730d87033ca118f6cc15a284ab0a133d17029a779421e6578508df979535a155cc370408d47cab18668b224082de2deae99e5388f9a221639e3455730c2f65bc654cf0cf2de058c6933c9545c61b5a3448d64559))))
(br 137
(br 115
(br 199
(pk 7 12 0x8716319c534ab80d15346f18d632bc14133d9304791ac38578548b6902478d28b22da15eb980f9535c95b415ee4ae6d28deb182da5391eabb9e11e28255c6f90e0b359cb988b8ab90e15eb99f214e14e4885f6012bc8123411a2ae429f205790a15e54a82b9a9a05d33c29c488af204ad6e42ac4382da5f55729c11a4891608158c8737c0632048d2bcb1)
(pk 7 11 0x15711a0a723468856810abc8fe469021386882c57d1a206b59d1720413a59866d675a45e485842d5710c7c8cd9572165991a37b5e01557d19b0852ac811fc16a30c811df1bcaf59ccf08f3420beb9614e1b916253a16ebb0eb185f5a70aca9a2b26cd690cdb2e19e15e22cb1372dfafabd8dc8b68db59432e6fdb95f58759c344cc8332dfb665b57b068b66332be85a97d6e58755cdf))
(br 120
(pk 6 9 0xab95909504091ac2b1e0af63c23c1735755921c1bcaf5bc15e4a821c8b16f32c0a72048d2bd852c50b06841655d204a102181246f15716f19d17234812bcc3)
(pk 7 10 0x1320a090ac78c7aaea68be823d8f2141572e64394e30ca127436c61833d5d0b2b1ea090a1412fa06f5f56f06f63ccf04098614d3e42c4574254b513ab7afa37a16579d20575595bc1024682a4812858f33c5bc2b58f36c31ec382bd8f58c36c2045955d28432e40b1eb7a1631e30c1fcdb0c318f36d5b0db17506795eb6b1eb1a820a136c5884682c4234af204cf0b79572bcc32d42de508c095730c9d5f4df)))
(br 87
(br 172
(pk 7 11 0x344169244c307133c690df0788f2244c303cad21932443262090aca83cafa73902568738e6858d8f5a458d7d6141e630dc10e765458c30c674e76556919506fa1633a618bd96339d695f48127417b1572dec5aee6182e6248cd902678409860cf25418f33d6361517062d7730c0f2388684950f4cf574f10ef0712046184e8b18f28b819ec99635dc10ad48f2ae9ce10239c2c6c28b7aba48859c2056361421c66c3d574f137c8d)
(br 179
(br 190
(br 121
(pk 6 8 0x4083668f902a095d1345b409a388cb19d5a43b9024e85a9730ae92a0924084093a1023722e6d9863d736a4952d44302490215d1bc204c31e420421c1bc71254b533c8d)
(pk 7 9 0x6186781bca930cdf05048d33c37cc33c43722c5571af5ece7037c8d30c2e423c8d39c2107898618618678847cc79026f99e1ab21c2343b0712ace778c1411bccf1862740a347cc3043902679be17730c58c2cc30c816ac5ed5d33cf1068b5631eb18c38bbb56cb86888d08d1bd7b39d4d))
(br 199
(pk 6 10 0x2f211a209ce0e72b445c37d6f078b0a7991ace8b28061c3b45ce71e43c4b12048d5b439c17ea0a2e0a0ac66f8588798b13c51720455c6cd8708b94133d631bd4d)
(pk 7 11 0x1170d130ed78678679e20a6b0ea09173cd1f0f30e70505692f2ce8bc8a08f2b691abb8a0aca1e237c50437e619e2bb8588ce9e28b8218a0a2e1621e42549d30cf35348108d046986b4864c0de409e64681be678f32355d5041dc504cf15d17b2ae408ae9411868b9e23563c48b862d9b23423eb4847d69204c303cb0aa09e63361410cf1e46f2a4e7535a1)))
(pk 7 9 0xa0aca5682ae7890209d504f953432a2826795a13a1ce6fa9ac783c8d49bd0f24081bc795340f24095a055a1607caae379ce34839d5d1be4093abe83e57d0810750e72043f2b45dc6e5870c5afa2ee09339d8f3e56353575)))
(br 97
(br 78
(pk 7 10 0x17d0e76749905a55932a1573bd7d5743bc6d85f8ef5f4f91a41ce2545bcf95f4b50164db28424c36c10e6d9be7393230e7245a559159159734685415345bcac8bb823c790a337d1f59d7d1a41bc23e6f8ef5648d6143bc2ee1772fc713bca11590f32fc33a142caab27785dc69142beaae1b617355d5915710e6f9ce2b22fa5f861d7d0a736ce7069d6f15718758d175f4df47c81)
(br 70
(pk 7 9 0x61d1f0c39ce1e22e6ab99e37c810ad1023c41875351f1e233a664e71e5a10e706f8c5b0a2c9022542ae2ae8f8ee0b1b328f9ce3c840828ccf1e40924096278afa14d1992babeaae1de47c23eb18b9aaeae9ce2de2de34aaeae615d594df0aeaf611f58c20477aaeb99ce48839d7b0d155c5ecbb86757755d173c559)
(pk 7 13 0x47c7908f05a5591dc16773d6536c911a42d411e738be9de16923cdb1e4750f134459c45893061cef24c1e49936ca9035167244078a9ace9652ce488be824804abe8f274a3e2822d43caca478ee1573c4157534f1122779261b630e2faab8f208b2a4df17d0490bf1e54d15900b44922cbf5ccf12842c430e77af22ce2fa5b51f58c30e8f859c9123c065244e90f12c48b37ce7204ad)))
(br 174
(pk 7 11 0x5045dd7d3cc5cc5f42fa8fac621d1739c0ae0d4b2e268d22ca2e8f22f6204f3163081594e73a45a4ab864d775cc6f8e91650deacabe854cb2b16326bbae6798b1858c2ce5996373d7359432eb3a2e73ab217d5bc1cec3ac62de2a6ab91f62c504d292a16750459cb19ce8b81a418756c62d576eda513462c734a08cd8b3b0ebc9957045d594db)
(br 166
(pk 6 9 0x1ce1742e6beace1631875058f18f0bc99e30e77b66b98798a09b622e50459c8d1e5c12042ce8b82cadab0ea08c081b677a82b9b0a4a85388115b47c1ceab9de1cd282c2aea22e5045f4e70db0db204df59ca9)
(pk 7 12 0x3bc7904a9e606cd853cc792056710b0871b136c59c3bcdb174a90991de1b65645bd675cd852743ba2e845cf30df1412fa8b9ce1ce33ca91651c145c6a4b10be99e11f6ccf314116310ebe9651bd0478df63d851410b52823cb82d99ce2e902b3859c691651635a45942ca40acea085e4a902056739d855f45d36d6d)))))))
(br 98
(br 137
(br 171
(pk 7 11 0x669b60d22f69b9ce1b617a56ce75e40f208d42d7330c1a242c5646958f45cbd06f30cf103f9a20b9a1634a2e2f617a1bd7305e43455b6557b48dbf06f17a2b6688ad8bd0b13452363ce72bc0691fc588408beaee619e25f8d9839c10234a16aeafa0858c306db1e73ad2548244e7345b906256936c4dce768c11a2bccd2c4df)
(br 177
(pk 7 11 0x1591ce37c14133d230e903f9ce505cf0c4a826fa2eb3845cbd045c5a51173ce733d7706f99e1d24a8142679be0bd244e70679be1f21170bd5048533ce70245170a0aea7397a11712cf90bc690e9255c916712328c48d7b56d8f)
(pk 7 11 0xbe873a82378738e599b6c55d0efb363665d58f5a5670579ce0e73452306fdb92fa16230cf145c66c56d5939c2343357d05dc6f5748b8244af30ce733c2d26785659b39c366be88b99a589beb381fce71a73666f8618df03e46903e4a76758f6546757739d69067b3a1be24673b2a5dd5d4dd7b)))
(br 102
(br 172
(pk 7 11 0xb497b17b0ad0349866fad2da8b98ab83ccc35cd7b6541955cd7b2541862cc4692211a1e63725782acbe9e688af62fa1624683c43298618646b2aab81b965d6d65465430cad6747646d5c103b2889e6558ba15e10b444ab194195a4813445f4b488f8ca862cf310adaaf6b98da8bb83cdb55f5c955c39e5dd571771570714a173cf30f30f373caf62d696755d)
(br 177
(pk 6 8 0x42d69028d1747cc30b4aea15e11a20511344b1055d5f30c654ae99e788b985195747c2ae3492317d0beaae57902619d20b129c1e41fc15f62c7f5a4d121456c344b137cdb)
(br 187
(pk 6 11 0x1e6b2861879aca5d5691810362afab66185a5bb63c88b3a0619de31e30ce94dd950eeb72baaf618622e33c8897d06198f3bd656ed57)
(pk 7 10 0x6543cc619e21e65cc2e611a57a2e2ae619e2bd8ab859cc337c36642af2b482f2b499e091194b104448b0df244651570abaf2b3afa2ae5d415ed99110db2be6faceb4986548b3828c652c45ec1026197e798204c31b908737cb12bc23455cb49b61462c4f3214d105ec8130c5f4234812c4162619b608728c5f88d17b16755d7d0ab902345693ccf9))))
(br 97
(br 172
(pk 7 11 0x6f82bac2ace19e39c32ec28e748d1f0c5b52af9222ee1be8f95f5a42b6bb8d09850f3575671a536aafaf63021e41e25eb4a12232a2f465c797241f173d9b078b7e36e2be1c574d9b73d8b5ccbbb3aae8788574693cc26412a3897ad285cd5d0ef3cd371112d218b33ab48b999d6555d0438a636e5ec0f35cca1654697048127557)
(br 177
(pk 7 9 0x88b0ac39be30eaf81a55d3a4316af82bc69051a3e3c8ae92217d574ad3a5bb05f55d1a43442fa8faba4681be8f94623e6e4372d4ae6352684dcb0e48b0ab38b38889be47c091a3e50b5223e0e747d230df5056724448c1b959d2373cafaf61f216d3c4bd04386cd6d3c4bd1f2348955a575)
(pk 7 11 0xb4abe0c39debe8f955c075244b4b0e17d2f47caaee4848c48c9161c6e57b07cad2afaea14139c2c4f111f1221521236748f878b8ac3ad2152344e28bc8aaabb7a0919ce2467897aba85f5ab0f367470466d692faab82f5ab222ba873851a3e5ed8527567)))
(br 92
(pk 7 11 0xb133c141244cf59c55c5f511081162509b617a2d2438615c908bb922f4c28fe31ead9b605ead2a08df0beaba2fac2a2eb39ce15d2342cc6d8a08695175cc5ed5d33c7903fa2e2faae8639b64e9d208520427431ec29ce30a0e758da55ec2143bcbd55d1717b0b111a2448137c0e933c79aee22e1ce4687390a5581e6ab95e2ae2ae79aee15730a348b18aba2e2e82445a48521cbd39dc957559)
(pk 7 10 0x5ccf158c0d137d635a437c2c45e9e21ce0cf204df22e24866d952ba2ba37c8bb0a50839d8f5f437c5f4d0a2e1ceaeacebd86f8f30919ce162694f12f42c4674e73441e617a73ae65dc5dc3cc3ccd4b6e1d36a5a562d9d57557)))))
(br 178
(br 180
(pk 7 11 0xbc8ce8c784591157d7b0cf2be63c47c2b4655b54448b55d8b0ab97530c2ea8bb1e31e30c574674d14440c3674675874ddad384674ab9e6bb8654bab16b18ab86780c3675cf2fd770cf63c31e68ac631eab9c218f58c2c475c345791955737d13)
(pk 7 11 0x1630ceaeec38c38b3ae6518b98b9ada2ba1e642b3a0df0ef5dd9d6c41e6384655e57b09504ab52c686f856bae61c33c6a4222bbaf2ddabe30291aae3162b44a832a40af212307090a4095a15d0619c29baee0e120485675c15ede12842ee6187f0d48cab82ab9d216d57cdf0b3ae612a23e518408798b19376549545ce92dc2145689508b92a508ca8b9b822aeb68ca6d80b70e495050b82254c33a45ecef48db9))
(br 186
(br 74
(pk 6 10 0x61c35ebd8d130e5741a2b490ab9857461ac68f86e4284a31736343918d0ef31abe8aad482c65a4af3e423ebb8a934591)
(br 50
(br 182
(pk 6 11 0x5e8ca8afa163e56917908f8df1a2518cdc02392d985cdc55ed9117919b35a8f85e5bd392cb88fae61c964431e36acdbf21beafaf2d5ad24088889f987344d581222223fb5607cb565e8c5a22c39a2b38548df47db9)
(pk 7 10 0x6f8bbb1a1862e488af61de61c285172f42e6b197b3e417335688b160f35dca10cb3e59503e5ab59c222c68c7877b72bdaee0bd3c42f6102889626fac66886185b8d9986bdaf218611130d7b0c5af6ac83a57311f0af1d247db345c3c55d58db5))
(pk 7 9 0x23e2ba44cab2441866f82d2d99beb195227e47c575970c30ef32d7b0c30619526fad256817a3e57b644162162b382c51123ec59be30e1a29f9e6b4ada1f23443e4688589e21de3c4a70741627895a1b35a40b496678a2e5e8bb86d82c5b33cd6910b3c4d15b485)))
(br 74
(br 200
(pk 5 7 0x16955c3cc74af62f655c11a799a20c35ecb72fabb84288f847c8d33c47cc33a563)
(br 206
(pk 6 11 0x5ec146eb9595cc15d48d7b033ce136c605595cca106c4e49776ad575f42ae15763d773bc2140215c97858f05590ac394e9b814e5090a0c322d1f55ce108f9a2035b62bb91a0c31a4a13cd69)
(pk 7 10 0xbe859ad2ab85657b042d693851f0dc847d5d1a57d047ccf153216429c23cd6955d8b02dd1f45c3a5c90e10abb7274a2618f2f6f0ab2b9858c0f365d8b55d7d08b83a4af30c5dd5d55c2cc2b25f5573a48d117081033c813a4e172455c2ae409d289821563564a15cda9)))
(pk 7 10 0x70835827e2cdb35ccdb3e4a70798b19e2bd86c4f30cf3c5570509773cd5d0ef3e51716d0f35cc5b48f058d7336c36c2c4f35b5910f30b69e68b8588bc8799595cc7f0e1245b32340a31028b8ab9b67784e88d05f8d6162d9ada7981627990b1fc246c795e18f10b4fc6b0ad15e47b6670ad23c4d1))))))))))
(br 120
(br 162
(br 102
(br 97
(br 64
(br 87
(pk 7 11 0x7a508e904d2b40432b4c502eea68f31dcc52344905bd771e628cad056d7769415a2e6342bca9a3285dcad0b117d5dd4d115c128407a89232ad6942a691ac88b98a10e48c62ea2f832a3baee2195a04351c0ea2f85d85d8be0bb74c4313d7723c1623b83d4cf0ea318328ad0b22c46b28d7b0438860670d65f8358a6b3ad094614709610d4d18715d32214235adcae6a68ce328a68591b12ea3825685f5c1535773d489)
(br 122
(pk 6 10 0xcf0590cf3148f008d67449164ef0be9751c15359133c6b4114115ad5d461d4d23ca10234a104491a5d57d12408923455cef4c54d28c2242185dca31dc51c28d6f23cad)
(pk 7 13 0x534bf11e5181127794614d28c4795a3b85185888a162374748bc8f308f0bbbb2bc9de568eea4801b4b12b4455e46cce0a9a1535bc873bc2b4518ba8b25f8a681959119c04920cbd80ced9b82c89ba0da329d2678e28df839b66ca85688b8cf535790ef2f61796ac1b57b1157d0ca8ca06d0ce679ba3221babe81cd7b654ad04398abaae214d22428c5f88f5ed5d55c654654ad18717b66ce90cd9d22b42c46959b5ec45524a1)))
(br 163
(pk 7 10 0x5d48b2de534534534872c433c3ce279de1a57356f5cc1422488918b2e22f25357b3bc694b8853489345732bc53429c224ad6c42bc508b20592845682b48b16b2bc19173c6708d11257ade77ae215e11e469a27a83395d17b179574af05e47714d284a70a31425f8da19128422468ca13d42f6ac8284450ea235915e46ad5d3bc2341827788f062a9a518d20a3224af34557)
(br 172
(br 28
(pk 6 10 0x2b6bb815ee7aeeb78579e63a91e0b89ea1772de7790e2de3548b1a4a115d1a21a414e3a8a49420283bca706aaba50b16488a485385bd9d19b524ae9426a8574a13048d)
(pk 7 11 0x7746916202c567284cf07a95a1aa2c4a15bc8b0cf81a44555ca7077aae06d29ca12fc34ab785097e177524cf11c91028d6f0490d56a4a73bc0d55ec2ee6aade7795e4681b5a507794e06505788abebba03d43d5c5750bbabaa698a508d21571b45784397933a29a3698a588538cf19f19155cef16f0a6b22aba2e1490590d26a94d3bcaf23427))
(pk 7 11 0x1eae08d20f52b433c2fc5bccf0bf1cc692848b0ef051855d4d2da3686a3485f87a9de0b215a8b95e05929c534af694752241462ae539773bc5243154d2bc8d08f15a0d523c0d4524d533ca10a71571ea4784495e688568a106914908d6346b0a122d7b024ade0cfa92f48579a27a9127785f8af057857ade16f0f51a4589426790611a11a20d7b0369422bc0da989ea4494e7781a4bf0ab17b17b5bca133c8b12d6b))))
(br 139
(br 103
(br 200
(pk 6 8 0x73418f73c6b0ab51d1f1750d52ea50844851d6d2c41a429cd5235575c41572dec78579aa4692a11f234428ba85b48555d710c79420af1572854d1943741ba675952848570481)
(br 190
(pk 7 10 0x23e0ba94222828c14cdd55c2bd6d1673820a13145d47d0b20414d31442c8f9160fe18a23e458bad383148114d5757b2842f62492a2925744a912348338e0818abb90257844aaea68518d68b1b465dca130418a2ad1f0bb98a3823754d081674a11748d)
(br 205
(pk 7 11 0x16f6045256b02bace9420abaceae8d22588f8b68d2167254af51c0772ac5e4588be01ac45684a12bc852057b0af057ace5988d0850af0af6c56708b14e2bd9f12c11a4a95d51c142a690244859862881040b1ebb9461568f859d9d0368be33e5bc770368be0b790a258408be3baf65582f82058f5dca318b04b0bf0c512c791e523e3745f67c8b2845d)
(pk 7 10 0x2fc58cb30bc96764c1772cc2ad9f0dd97063d6722c5f03baee316c7ac6508a38d98c5a16cf851d1f31eb38588a691a12a11a1748147de922422c428ce8d22c467467d7963c5d42044a8409792858f2bc5d4c78a1ab20af6b54747d7b))))
(br 88
(pk 7 9 0x16347c47d7b14d6443547348f8da16d6457151c28c28d57051ae21472cc322ac8da8f8fe2e85a4ef15e1de11a22aae059b6246953056912cda920b6ace156a9a3e18a29a29a429425783f8ef0c514d17b214a12bd6b021ca33bc33a0656454d284284892bd8f70481)
(pk 7 12 0x28e3f98a28e254448102286258ee3c98a5785dcc38234d164418a3b8565bb2b57b47c053234c50c5254af07f042af65782859f0a10be8ba1464095abd9530568a117c5ecaf5bd1f42cab056aae19d5a43bc56ae25080ce912a48bdaaecd94e3bc19f524a70a119f55c872fc12ac399f0b392abd95eb585f82842146b5ecaf0ba96d21c578284468bcadab8b22ab867ca715e0952bc770956451f51cd5)))
(br 104
(pk 5 8 0x17b07f30432c32d3f16f19619f1ac0a35dc812b51f1fc31e0fe2daee06919d1775ec8117d1f23cab)
(br 83
(br 103
(br 68
(pk 5 7 0x4a9950338692543555d51c28e588a48d523455ca38988b9b2aa4aea26236604b284b122c4c49567d6b)
(br 189
(pk 7 10 0x4682353d57467c3bd5708d05f1c958c66d5d1a4950ae91a15d1a4952bc10a336a495d1a42bc5754d0bc9ea6a91a1cab20951a4574430850770d210ab791a07710a57469254af51c2544882d6a4ade428488b994921422c2b258c6b2145ccbe98a4a84aaba3483486285088a42845891060b3642a920855e46d2c44b)
(pk 7 9 0x182ac83ceb9b1eb18a38508608369aae682488d0d21a521d9d255595bc214508214951a422ca391a0348b58dab989618a292cd83685e46d3144b22cb167c11a08d284d55c42c428e2294211a1a4950ab90a11a16f354692543165591)))
(pk 7 12 0x47c2f22fb1e9f84fc57ae20da0456d53f036a7e0c7ac636a3e45896588ab8cdade56455c0869f84a8bc96f68da51576cdd30c78d292acdb3e2e212aab9735ad4704aade2dea9863d7b0574a15ec9519f0a112a2f91eb5865973010d7b63c8f0953628fa8e5582bd5d08d1e92f64a8284952fc2cc674112cdb164aa7e25831e574a14fc0b24693f0af72cb313f13d5ec33eabb220730c11d5a51630574692bd7b2344b2555942cd5))
(br 103
(br 181
(pk 6 9 0x316156cf8b18224b167c162cf8558b15f56f5242541a48516f19f5ecab3d458c1757345d0e0963175ef5bc29250cb1ade63c372162be8174b1216c7b3eb9b4e06931e162418ba85d8d9962418becf9635eca1)
(pk 7 9 0x3d45082e658adeb18408509aa1aa314b167c52531042956166524b1040971644204114674ab354204468dacf85348107f1e4b1285b30c10d3ab2b98c09596342b2204e93741d235e5ed5966d491532c61473041673a57d42d9f47d5d))
(pk 7 9 0x1424fc2b41a91f1fc2c49f8ac87a8ad1424087aaf63f9560b3162b785f8b3162a38644a11914fc3d428e7a82baf6b591e55850859a7e1425fa166a82922f2228be58833ea385f47cab047c5f2ac8f07f0c528c524ab21cf3))))))
(br 122
(br 106
(br 74
(pk 7 12 0x2de42cc731e4d41129e92618f2a6b3859cad26a27a5dae24c84f4b985bc6f19f33cc72ac4fc59ccf1474f4b301123798e3888d2b44f45d57313f734187634988e216644bd22265ec27a59912cd94e2e6061cbd91ace8c398f63567057ae6acb0a1676342cec799b4f5712656b02a639b0a4686156737541)
(br 158
(pk 6 10 0x2848b051d8f37d690c7ad2c382e829c30c2e91644830c2e9130288a18e0df2cd470398b261b9a0b22ac24cbb0df19e1cc5ac0e637b0e2a9472cc995c463549)
(br 137
(pk 7 10 0x142186558a70348da0792b46f1760ad1bcc323c29c619be11e22412ca1037ad22bcab022cad1592ad6f0c30911bcaf42cc708f1570af59c2ae132569beac858ca70af0469beab8d60861323795ac79ce15a1671bd8f1570af1ad7905791ab5a160a704690e5790a16b5bc6f51cb3)
(br 172
(br 60
(pk 6 7 0x284468ad29226429256833d9f5cc0b333c6d26a4cad62f62bc23c990cf1a13229a8678578c899e9a9ba5083bc8b11e11a66d492b4c3)
(pk 7 10 0x4586188a508569321ba2b4af0615691575c5911850a39912b4995edb30b7b4e0abae206d33d6f26458c47cc5ae20cf5bd35285917342f6c28cfb3a37e42c5eccf55c614264cf2bc5bc398b7b4ee6ad615a234b8867d9d2e24caf209a82c8da3491a1850b78b7b1a45b36e68358cf1355bcdd06184567c11a0cf59c8b67d35534a108d176059234b326487))
(pk 7 11 0x32250a9a0c52ac0453744d48d30ca108d13226227e265735ac2da4ca82598314ab15a1350cf24ca130c2b411256ada15a0af5cca38568de46b0a11f0b5b1a19ebb88e368c99b110b61d35264b30ad0a9986c38568598a395ac2a8210e2d651d3f0c323c2b430ab59474fc284cf0b5e70568de0a3986cf8858731863b91e06295630a5e4a131ccf6cc8b1e567)))))
(br 97
(br 86
(br 137
(pk 6 7 0x2b251c37db322c55c2bd67031d672048f7a422c2045acdf6cc102df835ad657af610237c0d6408df6cc2045ac6f06b06f2a5472bc89)
(pk 7 11 0x2d26f81bc369bed983898e1be08d37db31472bc810359020408de4580de0ee63afa0dea390247ade14723428451c358ee0de46902578644750e69792354905ecc55f43bd530bc8a71248d205591e42240de5491a15e2fa37c092bb95e4482e2b3b8a1a159c5dd731a161d4d031c8f59c2bd870c39de0aecf8c38635bd775f471422c2bc6facea6861caf059d9f2bc24cef5dd7d7a447204a3))
(br 98
(pk 7 11 0x2264082f6408a319f15929c11e4095e3cb3a46821cdf07908715ec2837a263a81e48f051d6723caf0af0a990e6f95240837c7512611e11609ab3a61559734692842a45086fa26564811b429c5f4a308f17912426ac29791e57b0a10af1e4092508af564732354d)
(pk 7 11 0x1350cf2340aac886453556481734204710ac8aca6a6f83c815c8737c8106b0450e6b229a99e14606b734df2048d5340d69a81aca11463685182a6358da5099e0a31b428c5c4322b8b8a2f62b233a50967645351b4cf2049914d051d135347500871ad4d006b535674d591124dd2bc990a390e28c778c6855838ab24386346b3bdb3234d1)))
(br 103
(pk 6 10 0xbd93d19b09559c0b3b3e2fa165d9161026f8be88d2824c81748108717d0518a1174875e42fa234a350411a519beb3810ece91a1795ec5e4284df1754d564c5)
(br 115
(br 104
(pk 6 8 0x5482ac54865d692bd670af0855a5131342b22ac54a9a27e10289856487132a69663685588701026fa265398a2b210289843853a26265b32cc8d)
(br 98
(pk 7 10 0x2eb3a1522b2568de29a1ded98a684694d56489bce42863d6303c82b57d205590a68da18f214204af235135e4a701cc8b1260558bab6847847c4b22cad20408f67cab15e43ace06f63c63c8b057812c8b2b5ab205135040b30e6d991a1422ae538538358912cc2ced9824afa0af59d9b2048d44c2fa2a5570af0bb2a56721cdf)
(pk 6 10 0x132a082654124c95046af2ac8be95902bd670ba40a8211a11a4085ecab8d60de1ac8d44cdf08f08fb0e2a8af06f15e4a8579795641be468af44c992cc5244682ec8b59ca082ccdf44ccb)))
(pk 6 9 0x2bc538478a70beb0a0e60c717c8b6cc5bc5ec31e458bed9ab228cad5e419f53411e2e91a22619f23c5bc6f59c813142de63d5322616f08f67dbf08f916c788f96f1bd672b541)))))
(br 106
(br 87
(br 101
(pk 6 11 0x14713f1135bc24419f534b1265770b1066d3f0863785bc6f0c52c4a724429c3b8164751bc993cc1d428416250a7a13f1bc4f4b1244a70770de4ca16638378a7043932087234a742cb3)
(br 189
(br 55
(pk 7 10 0x2f2cd85e59b234c52261ba588588ce85385385f8eaaea7a15d22e35835ace5692219e0592fc568ea4c98e13d10b44c33d672341e42b46b16b2fcd483c8cd99eb39325984f53122e1ba2b44c411a988b253b2a10b61c61c6318509eaae9881ad6f09142d9d66d5d03c95a0c55ad5d1d46745ad870a39ba2b51716b0745a1674abb365a55d59c95)
(br 154
(pk 6 9 0x1049111737414d45c792340e61dca118717e0cf1e4166b38eec889a06b19e3c8748c383cb0ab38b398725477374166b391a4c83a4694950770f24c9ba0a68b359c792355d)
(br 163
(pk 6 8 0x2eacd8264dd2c439c37cab0c8aae5dcc33bc29c0d6cd93211a04d12c19b4f4451ac9933cb31572d615a5ac1cecdaba53859c59d9137459d5d45c95)
(br 172
(br 19
(pk 6 10 0x2ac750f319e3b8bb8f304a976738e627a32a3a88985758d2548d0aeaee11f6545dd5d254f3044c8d2cc2b49e95d254e70319422c40631c55d254cf29c2ec678ef37c2babb84c8cf31cc3)
(pk 7 10 0x31e9e8a696b0cf1735e4b594e30d850ca8caa7acda920c2b7eb98285491771ce33cb366d5d0469660f21ac67891177234c307509533c63c67863c56a16071374cf2546b1771cc9903a92a0cf2146b033ca131c599061622340cf37446b2a08d33634aba4a8622ba39c7329c4b))
(pk 7 10 0x61b5eb3859d3d08d06bd9b5dd3d0a15a59d57427a1426784f4cf2cd9b52413d5759d06fc3192a27a6194e2ea18f6a42644a9629ea16c382543aa7a2ee14e678d9a2e4184a8ab01148526424410a5894e6383481bad48f24c92a67859c9545c6b66c4b)))))
(br 200
(br 74
(pk 6 8 0x56d7713d63cc98234e70e759c1266eaaeb881dd71046a16b185082c8ce8d4ab22481dc4919d1a4312359529c28e14259d353744d46b54723517)
(br 154
(pk 6 9 0x244410c398e2eee68ad9671ab5cd852840bf0d999e59ace4c86381e5cd33ca11340d222ee68872841dc99374166b382cd6721c8d)
(pk 7 10 0x16d0a39660c31dc2cc870c48d029cc72c414e6e8ad26415931cc30214e72ccdf11c5dc638739955640d23524c966a383615931c28e4c88d2cc590a711f22e56445cad8b1842b2aaca9a50862c2877877b1e28e067ace4c98e6e8164b30b996610e2584395751ca123407707418e3a8234b3075d52641ce6f83755730c45c55cc351ca12b571)))
(br 57
(br 244
(pk 7 11 0x4984987a4a88d0568a3859ace46a823c85993208a12a4985688b89e8de4a8f230e5888b83a8b38bbb5e4983a43d10d5713d1ba4284f47516b59d9d10b08592a29c24c715dc59c775cc9931c2b49a8468ac8932b4ef0a488b8f246856932598a38dd0598f2375170c3a7a03d374b129c0f4b589a86fd9d5ac4f57161c9925449)
(br 222
(pk 6 9 0x2b445ca10691772d6508625042ce9a84d5771ce778134a10c5234b31245a45689a8932c414d0ae8d29ab0e61812d6b45ca111747cc7)
(pk 7 13 0x4688595a09567c4d4aca16ae8468b38acb7ec993f5ac17e2ee39c535476544b055d5942c7729c4d4ac9470b39326398615d15d5c49511710b1671bc955ac26459c950132cf9675c4dd0e92ea59d4d1dc2cc4a91a9a84c88d0234c35dc27a4c92a4986e8b39a1535351170ab2ee45c955ac49074aee2ee9e8b109ead6b398ec389e85685088d30d7308991a11a06f0955d2543742c8952c46144f55d0c3564a167569)))
(pk 6 9 0xea5f92215d16f5aca1122618615bf0ab63c284b337c216216d58a6ad6488859be14d5dc14d5aca1074d6b5749a92263986c385882b55d24541)))))
(br 97
(br 164
(pk 6 9 0xac8ac82f2cfaee13554d8d3bc4915918d0a12fc5e56f3bc631530bf4d427a0e915322cbf2b4937a58706e83a56b2b24594205099ed98748ad1592d650916bd80da4894e12656827a8598e19e0932b4bf22ca12259b)
(br 171
(pk 7 10 0x1472440924897e77826ac897e14d44cc704897e778d202457b33c244ef1ac438ee5383681716cc45224e91470b3ada2ce226b6baab88ac9670ef08baf6cd83c89361dd5574772b42ce9a856811ae68ac9911e54d4d424cac8569d2ae9de024c7933cdd1310475643bc44926ae8735910cf37433c3a54d1353531ca1)
(pk 7 10 0x7784897e538cf8375a761c1c40da3898a3222eecf8913a4ef2b44d423451c1e53513523451cac8ac9914d4dd124cf026a9a28e0d61a761c7124cad2fc5645ec564112cf9266e858ce91355344d33cc708d04997e17e2eeac9475e4ad0575591914d42fc678f2cf8498bf61d4d3bca1)))
(br 137
(br 163
(pk 5 8 0x1ab2cc872ae03491655957073282045956cf95773ce723c0daab866d731960b36455721cbf)
(br 181
(pk 6 10 0x10e4c84c91e0c515ac782b58f2fca705f94e638c38b88c3ae65094922c2625748718f2ae478a497e598a484c5491965389e8989963784a85bcb35248f2ac15ab895716f0a716d2259b52517)
(pk 7 9 0x1b35c42b459a162de6581ccb339c2e26f85981acb337ce705d5912841426face0ee2cc5f82b5716455745c254a485981acb337c29c55922e584a837c8b39c314b3a2e568dec78ab97916306b59c574399666f8ce9791632fc336aeade0e7644df42d59)))
(br 67
(pk 7 10 0xb3a9a17e27a4a92626a26a468ae9694f42542544d54d0f422c3429aaba2e97e5084584a8218abada448aba9a368cf8a15d432c30465b3607a2ed914f4a708b16f2ce4a82ceae9421164686d30467c9f973314504cb2ac2f2d984a8c8942bb81356448555ccf0ba8abaceb681b59b2ceae8574b4ad69eade13d16714942db95ac55d474fcb3)
(pk 6 8 0x63b521bed08cb0568abad64d55d0a74f4950e70950ba5586385746f314ad3a411613d174932842544d42ae38a7a1e8ab89315322c6d29c0daa382551f0a7116658de1b34fc932b4bf)))))
(br 98
(br 97
(br 189
(br 115
(pk 7 10 0x5742bc2c46f8ee568ac8749be15a33ca706f0cf15a3595e48805895ae7aeaa38ae836902117534b133c1bc1ac0da35902508ad02b59559c15aa3bce589be4582bc0d2ae942268558a69423686f83c8de1953cc3a447204ad23c1626f8a38aca2e11e57a9a15e33e1be898bc8bc90206f2bd5d1e4052b48d)
(br 87
(pk 7 11 0x574710432b43a40f23580811e5c359c775340f208612c6f14d08635ace569220aeaee1470d6a68bc86a567574e92d24089a1a20864095a4785e479059c7955d5d05ad7959c1bd1320444c9a8518be88bace3caba1131471cc3cc588ee40ae6a681247713500bb2b47711ea68f240ace0ad1bd136748d)
(pk 7 10 0x5345648d068a9a14d5649a87557433c3791a5184687913128c8f0ce91a30e30eb3a9a0a9081674ad05691e2357d6542b423ca30a315aac8519d2ae8ee1021bebe808b2c57d37cdd06f9020810941026f8cf1248d5342fc54839973204ad0ce95a15923433c810c3b0a58a9abc85f54d2e61021351ad604690cdb4240a9a988a6859c469460cf59c7755d17574a1)))
(br 57
(br 87
(pk 6 8 0x8f0aea9a2c48d08f0258ad1e48d59c534468a902ee21a9a3882695a409420bf2b42c42a42fc812b4930ad23c6742ee3cc7759c19d19d0ec671dcb123449)
(pk 7 10 0x29a348738ad34455c1ac8b15a15721c1dc30e3b96210e2ce0daa696273916509be04686b55d5901872ae1b54d204932b4e93bc17d2a5ab08108102cafa0fc092c3aa6369620b122c09223858d671441b4b10e0afaab9025692617909315221a9a1262c44095a1625dc30a4083488f0712057d07124d4d081051c8b0acb12b46d284bf))
(br 211
(pk 7 13 0xe92c41dea6871067d4d06d2fcb13a5730bc9621026e88d0cf99e045ad658b02a69420a91bc2a42851308b2c57d14d3a4e716b10b59c1624586acef54d871870534d128c16245819491204ad2fc19f59ca933d7316719f5741752fd5319f14d5d56b61c57415220424d532fc1265488133c5f4a305894636a9a14653410249861c35842c4b1b4b122cbf2b573284054926e78cb9beb185885d819ebe9be58ace0549266788f5dd9f39c47)
(pk 6 8 0x1be5685dd6753442c5357708594d5a56b61c29ab185685d55b51c2eab38ba962bbb3e06faceb18b18d9acecf97513519f6ad4d5f4e7))))
(br 87
(br 101
(pk 5 6 0x102ae8284df03789242853821cdf2854d2c421c51cb10871bc11a374b129cf3)
(br 189
(pk 7 12 0x6fc0f212c7703888637a2e0ae92a11f1e48d45c2548ba1655874821414ebb92a6e80d492abe89a74826a9aae8d228e29abe85e4a6b360e2ae8de37c53559234cf06b12a12a6883a55d33c37c3442844b19b1956cd690749be344472b4810bea9a16645d6712a14d59c255b90df14e40810daf2ba0865382196637a26469ce0b48164df5f5950815e4490df22e3a4dd0564812343a230edcb0a0920a71e58523579534b1)
(pk 7 10 0x58c1563aa16056ace548569027383a42a46e840afa5899e3260d9952b390e26a47828e54a9a2b56939cdf02b4750ad2ea40ace2c615a18f1d54d59d693441be1be469621d2162235670e90952341d259d875046f0810951a417ec38a1b3eb48534dd2c4a73cc2543440de548499a2b4a9a0b337c8d39c73)))
(br 137
(pk 7 10 0x8f02544391629a29a21c8b284bf09110e0a694265818ccb08d0735f55729c8108707e63c8b37c2da348a6887285172c40ab08122c51c1632057b63ca721430ea086cd5729c6f23c28463cab94e15aca8c78c7ab6166b3ad22ce2c6244b308b10215a5f55729cb115d0a716742d6304094e2855721c166b1865aae157205e706f45c1662b567032c7f5f5576cc8d37ce7)
(pk 7 12 0x116568a7074aba5346911a05690215d2b48d12ab382b4813a4e708d0e90a9102a688e67832d6f27e17e15d2e6458ae9732ad3f3cc0b3ababe8538a688d22d7369c55c175604a137c21615d5f5a72842fa5759f19b5bc152cf8aeaded3ae6458ba6784d55d045aba5582ae9aa9aba82a42cc6f0ae829aae8ba54b3e4599e2ba9f8534408be8ba2fa0ba66d9f4d4a937d6739c87))))
(br 110
(br 97
(br 87
(pk 6 10 0x11226411a248ad1470651ac9959c14d027674b1124322a683595a2285682ce9abc62b59d070d3567459d910b119d565855345528419e7487109a9d2448449326380eab224481ac4b59c65264d1)
(br 80
(br 111
(pk 7 11 0xb390e3982246914d0735648d2ec132468b3841ab2898ac8ab2c46d057469045d7d1dc991b412409674808c6b04b3a49901dc4b7049a9623688a15a17d12c704e28615593a4451b404b65412ccf78c135674a6afa3b8d22a81a56f18712c16b0d274b0e2f6b7a6aa49160a30a33a56f1590553a45ec28c2c4555bd9d1dc15c092138431d23b815d5ecc89d22f8da0a6afa2b88705c4573a4438aa398a355c81)
(br 103
(pk 7 12 0x448a300cfa9ac8afa9a94904c9622289245819d6450b2642043a55d0ab1164c86a011dc17144d42e2cf9913024596217b32232249aae9e93209924c0e22f8bd833ae61bf17d5720c811b322ce91146d02fa45a6a58887167087162c8a9a2b210e408e21351b456456c389260776cc8b1a40bebd821ca6b9a176cab2230a32a0ee29a29b9ac881dcc70ca8ee1636a48375db35cc813a455)
(pk 6 8 0x3a5350248ee21c8105708121c4703a45520421c5689a821c55204e96442046388ee686085386090eab822d0b08b08d3048767517)))
(pk 7 10 0x32243836836962678368369325f94e1462b445c748be29a14e4c99e0e61ac4d42c473264194a337c7705f56f564023ade459627481ac8d1d218253850ca72c4695241d24c80d61c58122c06e22eb3b5e30e3221870ed7d204e91b4ad02647495a45858828c810da56ace32822c6533c93)))
(br 87
(br 103
(br 88
(pk 6 8 0x8d37c28e50823459c452853553459ca69352642246c437d910551bc8d0df11a06b06b59c6f2254d08d0651dc992a421c74821c2d69a84a06f1a4a959c08919c8d0874d44926495)
(pk 7 10 0x32a1523283021e8e2096157574775ec45d91254a08224c70e904b58c5f59b033819d675f4891c49514d11731c1d2264388960715ed9b254a10851321be644870beb1e1320e237af64a952348322ca91708f837836bd8c89124c92a04c8ee3c84c92a14e2653d2a48d))
(pk 7 11 0x12a0aa4690e0ee2240ee2a91a6f8154a1018c5528535049889049ace328d654a9a0c78c6b38b38248d64a8112b394d51c8d26415429ab3a8e047c47d7d09359c455dca093216728e4c8748aa5892a0932c424c16b51c992c5672a4f3))
(pk 6 10 0x4a8bf0ee0fe2ae6f9421170de1592648b8fe19645c875bc45c21c519be1be348a08146b69026f99608b9023f81157d31e05531e45ae20aa07711621c457048137ca12c50b)))
(pk 0 0 0x0))))))
(br 159
(br 122
(br 115
(br 158
(pk 5 7 0xb35b417639b4612a2846e4b317b175346ab8d1b0e6494e04ca621716cd472ccdf)
(br 186
(pk 7 9 0xad57ca728219f61c58d795ec37c21c534df16709558d412442b2cd8688920812b4274d155c3542c6a097a18f55c872446175c55c5e57b0599aa2ce2b22f6c994e5692a1732cea68ac817d6d55c9d21d950ad97b65435a6a8325d5167504ad05981bdb322d412f49508b0c585eb66ab82f5a30b32155f754152a68858de10b17966d4d6e56721d69)
(pk 7 10 0xdf57c3542b59f5042a4870c50b1966368cf8cfbda5486486f952de85a58b0a967c34462d730af67db921d4d08d0ad0b3345910bc843996468ab832485132358d68369aa3cb22d28192344856ccbd868d9121d690bd0bd90aca8284df05781848d29c853456953559)))
(br 133
(br 100
(pk 6 8 0x18e5689915b15b5ac1322b5911ad5919a12a17a6884a818ec992aca8cd29d751a30b695eb585a466abe2ae378478388da11e2ea56531254c729d3d)
(pk 7 10 0x2cc2b26395a09521c10e9896606f31cad5ac21c21d4d06d19f21ca6ab21762ae59a7a4c8e186459f22c2757501bdad4c41954c4712b49505990a166285593341592559f0bdab2cd8bda6e16624d870c716618e18e50b3e4c56b4f4a70dd0c29693754d0d19a215ea699a15e1a35acab90e15f0c758c57c87504771670af0932540873349d67cd1063ab618eb1916b4aea16d57c6e8af0c890e0ae58cc714d14d23c1b4dd2656b4f4bd))
(pk 7 13 0x16929c15ab3a8217a17a2b56713d05e90e17a3b93d67c9909506290e0da27a6392aea94e6a82bca70b5a7a06d23c264538fea690e2d205797a2b5675d54102f53d0bd14e36b3e01ccd2ba6ba92ab4812aba82f5751a57244aba6cd815eb3aea2821415d5675a437d576cc2d2254af0691416cc1a5572cc1b42d6b48952bc0a1124a72cdfb214142504bd37422c2da9e93a12a314a768c8735547)))
(br 102
(br 174
(pk 6 10 0x524a735423e08728451cb58cb29c910b5b46b49aa558468284ab0ad1bd2ad9f22cf3047c65ab2558bd05eb0247c8b0cb0659a323eac9aa15e47cc929d0b)
(pk 7 9 0x5cc798858d506ab3e292baab2308798508da07f2c451cd55241626a97ab585e45ad6d354292a38a4ab2324ab0d52b28594e18a2341965581a16e4855b4bd42cd10509561961fcb10b105faea5ea1617a32c5b41d4bd244d51751561495ac1dc2f865ad212a489566a82f64ab1615a2bcc906a8b35c4674955ad0b29d3d))
(br 152
(br 158
(pk 7 10 0x216b58b5885af64a832d5d5d4322b5857c17acead6c299615d62c5755f39c2ba5e85756b25465c6f8154a129d7555c3cc5ed0b1570ab37d470142c2ad206f31d5d67412a79aaeb595e055b0ab58c39690c2ad6ac8196b5814243996ae97aafb3a2ba2842554715d3cd57244d5)
(pk 7 9 0x5acf355c42c42c59c6f5acc704a9e615624d5f04a9e6ca8ee99510b59c30e85861d0b3ccbf10b3a56b06395a17575c116858f32fd9d022d7542c39da7255592442eab58b58608bd1972ae57d75564a10bb16b5d4654cf8316e9b3ab4ab245824cd386f4ab22d9f3cc87))
(pk 7 10 0x2d2b58c58e617155c0911bc7931c5ad6932cd506f8798bda16ca85e839cdf6946755d2342c48585e8b1124316ae9422f6b3ad26285e8bc9950bd8a16554929c5ec5ed4937c52418eb5979316ceaba6aa9a15d2f45ecde8cf8c8b162e2dead62d25ec51cef37c32ecd8b598b5a55d3553d))))
(br 122
(br 97
(br 145
(br 87
(pk 7 9 0x2343148759c28eb68b598d5351304e8a68a6ad2448ea08728c993441471acdd0711324786288f07711e248cd06c5871c4a323423c264d119b08f5f56b167071314264d102656f14c2cecd81c48d6bc4323db121cbd0654cd08f2f575167143292be859d755342f450d6d175535cf1bc52450cd2ada2e25243344b146baaee2b6068b3ad2ab20d1124a34d481)
(br 103
(pk 6 9 0x6d1753345d45d47921c28429a3698a538508ba8a69ba669460aa1c42ce2190e08d0aa1b45d4cd23c5d4872841712858d04c48123db128cbd)
(br 71
(pk 7 10 0x468469131b42263698a0da334a1046ada5345d4cd28c0a35c5752b41c41356a48d06d19f06d59c8d21c9908d0da5bc5bc6b19a5389b846a6a0da2745348d04e88d4d46b09d1022bb3e519a206b11a5084693213221c0d6ba99a3385b410ec6ab2468ad14d2846d05b46b1c433eb4aea4e8275b10d62864d56f28cbd)
(pk 7 10 0x26e4d405eb3a5d4492841674d59b28c5d41425e8509bae48e2438628315594d45d5310a30a9042dc34d4a366c871bc4c419c534a92342b45085c57b1ac899020ad0d646862a263785d4a914e1972f25085496b1c45f21d5f))))
(br 189
(br 81
(pk 7 9 0x890992e2ac85084797a0dd1ac1248f334810135204632bdbf09a86753d66dcf15b29a4d5bf33d0b08f05ea6a67833ccd0a719e1de3b85e8cd23da5204047b22e995e08f26ad899e858284284a720414e4099e1de2245f12d77)
(br 102
(pk 6 8 0x534a115e1422624481b477234a73bc4c450877041aee0ba906bb9027795a17568c2eaeba8e19e1d85085ad59362468a68d25d85e8bb8d50a3902ba95e1aa0d2204204495d4a11648f)
(br 137
(pk 6 10 0x2da2da0ad5dc5dc5dd876bd7d23d490858374bd5f4325d531adf8b59be0a129c2ea4091eafa9a031caf29c6b16b0a757c6f885854ad6579420368c729c31caf3240991b4a113a21606b6fd6b2bcbd23d3d)
(br 60
(pk 6 10 0x1025089d0dd264264690bca920a6a6a5098e26a26ad28beaea40b660e22641321329894e04091a1323694e0991d4af23cc907518e6aa7a02047733c26a409ce5789a8c723d67)
(br 158
(pk 7 10 0x204a10408e21ba4c9125786e8578408bd534a120c3541322bc552f48f0579420af3242bcbd23c6a423cbd6342f40af23cbd264284d54d433c579ba1b8d898d0bd08f6346e8e218d61c352b5ac60a38a6a6ad9b02d893236833c33c579020cf20cd52843242f48123cc7)
(pk 7 9 0xda67902336478284bd13a0bd2844ea62348c88234cf6546a45357957c2fa4c8c88c8b1aa6b7e13a1322342347313ac68d22ea31a9a85688d0755792f4635352854d0f5b30dd0da26aec850d8d2b4264508dfada6a82b5495d571))))))
(br 200
(br 158
(pk 7 10 0x2fa0de1326e902538264c92fa33415eb5863b86102ba94ece8355a90813341aa2f85ac6d334a74c40be9a85183d0da34a1b48d0810751b4993246685d4a31a9264bd23c11e19e21c478365e81d506b6046d23cbd264204668478438408626797aa6833c4383289d23cbd354a1)
(br 166
(pk 7 12 0x5acac815e5eb82be8c38578a96c567015cc771411e63ace28e22628cbd16908f1a218115dc144c37ca36fc1462b5b159e051b4081284ef0a11c16c4ee850ab6bb8518579a26e99a17a15a378a90509aa19f28cbd4d43349a851952eeb1a16720428e5088704394240823ca111cbd0cd34575)
(pk 7 9 0xcd0cd325370be82b4cd62c694be8cd5e56d0bd2fa0bd23c1425e90e0ef2841a48f08f16b28449335775d54706a91e0b5b3e1c367dbf5b4870d2b3a264344bbada5186e86b0dd1e469411e2d650b52c684c8a109918d2846b5c4d50694bd2844c8d28d106ab323666fc6bd6b694a170d9d56535)))
(br 68
(br 244
(pk 6 9 0xc689a830e56a92898a19493357d04c8a94d4b4833da11875ad8d0e0b02634ada2631a3444099aa6814e1e9922926684c9b109d09d26599204548204cd1925182bc0f4c91d4284d531d3d)
(br 233
(pk 7 10 0x59d4326a031daf44d875257d149149324408bb88167c2bec58688d256d130c5a6a26aea8e08cfa6abe86886eb82b4826adab0ec6acea686a86a9670b5a92be95a1021a22d6a4afa2d66a99a1b12a468856866a62a4a9aba8ba8508a95343345482648f1b4530a317d264664102a68ee668509aace8cd96b09aafab3868ca309aad657942ad8778779461ba19a2ea408a9534374992bc284204cd0a30e70cd5dcaf3248f61d3d)
(br 195
(pk 5 7 0x13d4c4a70de06b39c2ed7705d8ee27a89abe4782eccd0a70a739c2a423ca757d3d3bc152102ba95a374df)
(pk 7 11 0x2fa408b38898de23cd107513d066adacc8d48a699aba90214e0a7334ef06054d29c604bab3a2dab891e648b68ceb029ab4629a10e47851d6d034b1aa6a2615a29a634ef0a7344cd17d19d63440aa68996053d0a69021422b4450634cd18c2845698e15a408c213a54cd15d56b051a6a3025f45f59f0df0be8d247a262fa2fa6facea68d999d18d5242b651a9aba84e8a90a31022ea6ab3a33259d5b4f5b1))))
(br 233
(pk 7 10 0xbe84082655f1dc46af237e13531a47abeb581025794218e1326491e9e89a854a9a0c72b42b45d5a31dc15a2bc492355902046395e50831caf0b5b0e6a91e9e8f206e95e468348349424799a03691a274274a723c264af06e9be0994d4334492bc810af2a487)
(pk 7 12 0x1be1ba15a26a4e82848d068a6a4eb520d52844e8ad0f59d09915a11a43ae2ac82b450a9a668538d1819ac3abe539de2a53d09a81babe98b15454cb5b1aa690e11a3741023c95aac8204ad0d1102a699a248694810ad23cc7))))))
(br 76
(br 158
(pk 7 11 0x40ad6197254d50c90a716609ab3e5e86492a478508952bd6b0b30c91fc5b42cc2158132407e5997a57b0e858c68850dd64410a2984283546b2bc955ec4d4df08d0c89660b18d6bd92a6a808a9a966166079645351b45ec42cbd892d2992042c6b2ccaf0871b420c216b18d6bd89a89a8cd84385091ec8c0a368ba5ead66784a8c91be17b0d197723c5d2f41de17d6955f3247301ad7b66c1666488142caf61ce7)
(br 172
(pk 7 10 0x19e1cb6fc1e45dccfb1abca461661aa3da5e892a38738739be1ce5dc5c58d5e417ae4a8ebe85add30398af5ad2308d18d04b33d6b2542cc6e8c91141aa67866414e2cc6d5b4c904a95e33a2742546d2ccd55ac794d432439c0aa508da5e8c88b5b3a15e6882bd790cf5ac33ca30cf0cbad63898f21cbd6354d)
(br 137
(pk 6 8 0x39c3242f2f69ce17a6ab4a1737245dc2cc856445dc3245990abc81bce71890d990abca46b397d0739520e71d55dc23ca11b4bd6054d)
(pk 7 10 0xaf0a6892c386354d5e45349aa160fe0b6a6a14e438fe2bd230b6a6a859920534b35e4c905098d534bd33c2f62f202ed8f1e4af61d235b405ea1691b625f448c33c30ec797acfb1a10b2a60bd2cccf5ac42d871cb0af1e58d5b5350af2160bd2cccf17917d32ae482f46d0af06a99e5990ac890e0548d2b586a90b1cec397d19f5e47905e99e32a62c2169a823c67ad691b3e4386a8a91e58d53567))))
(br 104
(br 115
(pk 7 10 0x3996607331417c8d067c5f234c929c2f41750feca9024e95e03694e2f8b685785489195ec6a9a19f6fc23462ccfa9ad8a6ab385485d0579225e8578bd2757521c08d23ca717a085204286ba8a38a3aeab497a5792a09193704291aa698a538234a69be598246388b690a408bd0429922f54d2bd13)
(pk 7 10 0x2c60a34d4a3aee2c62b2bb8de2bc28c3664791a16f31e31e9ab3abb85b56f54c87065811d8928d6f044c8114d26a489662fa33e21d3517747ca31fc29aba8ba8952740ae2548128c8f1690950951c4b48c7840820577535bf28c63040a9a1029a8a687148c872bd0b05346d0a75648d06746d0a32156d29a0bebaaa617a1356756d0cf8870a36fc8f2a6a6a460baada2eabea9212a2153542cc9))
(br 111
(pk 6 9 0x4d49d13527a44c8d0a6a2621ca916d2ea1594d44d57d1355b4c5204e701ac8d35411a5184285e55923411a5782143c94e2bd592057b314cf)
(br 103
(br 181
(pk 7 10 0x6a8634a69aa50812a6a90aca8b686aa6a1bf6cd4d5ec2844d48d0d29922da534c52043546e92a91ab21020c70f4634bd819cb32249535434a4689886d254c94f4324664b883248d044a9234aee598192224870670673548d4f4112324871491a575254cd)
(pk 7 11 0xb9a9a2fa31abba7a08131c254d517511a648a385d5470d2a8e11acea7a4a99ac88374a10629024288d0811aa3253d08108d31433a46992518ac81c4c94f410a408af37495095063d4917751cb31a429211251d712cc35495234cd5ec324ba86e8a685990a08128c354952bc8d56451c0d64688552411f51d75254cd48c3243543aaaca9a368a68a497d31aac91a19228e5348d06cd4d2357b33579))
(br 115
(pk 7 10 0x15aa482da6a9668985985483792a09523c46b3e0e25d4813253d09d0c911a08d3247904e88d74cb317d2ea40ab20a9102b686aa920c96754d44d7916d0854d49e81ac950c5089a464282ea918d65690211a26e56832443952a68204872448f63c08d3242ea3f92a409de13d32408f3253d2244d415aba992c88cb67d95)
(br 100
(pk 7 10 0xda44819ad8a9a4685b48d12a6a820427a17d6b6456f2bea9816b10ebb92a668695594d44d48f8bb9355ac2b4ba902b68478aca6aa6a460c9af21792b57d5241b41952359d5653513517b0953559d057ad62ea4096619d1b42faba87a067c955d43d6548f4f50b)
(pk 6 9 0x11a29a52513149149534cd0af2625d4950910ad14d14242ab20488de57a2613a14944c1acb9ad6469660694d411ebd82481bcaf62c6b4f49542c2ec2141243344491e2bd6b2cc87))))))))
(br 154
(br 152
(br 94
(br 97
(pk 7 9 0x18a18d5d4ce867a7a508508ba9de518a38329260832a41b1470a914667af65f8578bd89ead6478348ae9421427794608128c102518d208f106b5828c3520423c408d2c897e4e826435167274ce81a82745f54c6914d05fa9ac680daea50860417d6f0b7b1a0b21958133ca148c87)
(br 67
(pk 6 9 0x33e2a6c0836ac8a9ad8862c5f051996cd8b3a4627a246b3832d531aa49932ae82f95f063567184bf15f0b6adeb38b689928e132e097e05346116f7345f5d4a164415d59c28d751912356f0baadebb8e748d17)
(pk 7 10 0xbd828ca689193a2faee24617e498518b30cf2fc4b2641266781bc3f97e17e284a35dc29abb8518b364420ce589317428c28d7748c4b191024da9091aeaddaba146a694205d07f1aac899e33619ebb9465f8be8b818a0cdb424a9aa91ace12a246b39320518d52fc5f0428d52fc66c47c2597ebd85b59b0b794662868466cb35749548d6745caf)))
(br 106
(br 87
(pk 7 10 0x4e8d5aeaa6b22065244314b693ae484c82f6aeb524685088b83b91a5990e0870508c25f93a0bdaba7491a3487481d2bb8a6a2ec89de10a09a2854d31c3d6745ac0ee2654d0911329e8a68bdaba469d213d53429a5b46127a4e97ec38ac8b585ed7545c9d05ad915d53d037850850b3a2c86c4d4aea2b2ce8d24e8bd8919b109448c565a50bb1596959d16c8d57495)
(pk 7 11 0x12615d2556709328445c4c97618e18e9e84e92a01e9265080d24e92a14d54c6d17cbf29c17e4e8a70cf94e3b8ac85d5172745d53d0a709928423d9304894e19e2de5f85fb36f485d8bf0cf05f57c930c10cf2fca174d8b5749513d2ea1676c49915f14d2fd170508ba182368c59676c55d2cc87024cef2742745644f4776fc13aac862d595741dd3d6a4a70d0aea5742759d27a13a5f887284c3))
(pk 7 10 0x8b8c35cd7528427439c2bc19e57a468b854815ed889a408d585193a34986baace2ea0cdb4262d7559d6d05ccaf3a433c6185d4c35ec33c305590e7186baae6508b9879b0e0af3cd9b029a57b0e919ce0e9b52081275a10744695d4204469b51e54d0234812bce961cc359d5d)))
(br 97
(br 172
(br 94
(pk 7 9 0x2ce1172eace9420bab9a067ad6d4975674a16345345cc73d8b69462c29ab5942c689b81b4bf3541426ab4ab88a682a9320932fd8d11717728c5fb4a0508aa4c98d7cd9d64411e5082fcd50af91e608be2ce31431c6fc5797617e2842645333db35357b)
(br 110
(br 80
(pk 7 10 0x19d6042f60e96a48d155a505797b5cd5d0c12de0694e920d9137c0833a48d1a5264cf1b46940eeceaba0496756f0ceaba0795341062f86cd4d1dc20c6d3a45533c2e2d28418990535a5645b35ecdf20418229a57aba0e9204678da15e19ea6893020ccf3a481154c7)
(pk 6 8 0x274274314a7574234574c508128c3a4991dc2344c84c9a231caf0691aa15f1d35cd8b674354c50810674931b4b10518ee1d4993a5a904e9820ce8ee3693230237e48d9d57567))
(pk 6 7 0x28429c2f6ae9429e86d075dd35dc5d462d5d57c061274a11a516d634b8b52c89de1a93324685d56d16d5c41aaae8f2bd82059515d1675b57b48cc5)))
(pk 7 10 0x11e5f93a17e538678a697e33ea38588b397e348cd8ee6e85e82fcbd18ad48be8be8bbb0ea1a7a3665ac6757d19d352cdacebd83b8c50c55d431a32828cc70a30cf264770cf15eae9ba1463540cab7247b3e19e32aea62ace9184c94d14609d5d4519a21521521a8be9320610d45f4992745f4baa9a5f8a185ad3d29c3527784c859c610995ac9d2f4bf35413a6a827459c2fd6b0df54c692658137591))
(pk 7 10 0x9186752339c59cc92746745eca6aba4686780f246b22e686341a40f4c76fc2cd675356b18b0678a75cd7105388599616f64d2368418ac5a9aceaba6a8214e7068a46b58b98302b39cf2eacea46ae831db30ec90a166a68bb8b3836ceb221ce326628b59b32cd2345cbd0f30cf5dc6745743a44cb4a5dc9504caba5e91a12333c5345352345c2649d2c412a19133da55ac142264c70cf5c45ec59d232555d354dd)))
(br 158
(br 106
(br 97
(br 94
(pk 6 9 0xad1772d65097505d5312da4985b5c15ad8716d19d5d55b02fd470ef11c830568a12441c41d435a8e0910b20b2988d63793a47820d6b19156c10b5dc1adbf5ad872bd7b)
(pk 7 9 0xa1849ab2568648ac91a24caf19d1d40911dca714705f93a1d5772bda908f064912244a70192bb8c64e85394708f0948d2bccd0a10af0ac926508aa2da1a15d55b1142443a8af0890ea56833c93285491311260ea0791d4992bc2f6ac85ed591d4a11590ac8c22b23c9921322ce2b23aaf657898959284ad574c7))
(br 102
(pk 6 8 0xc11992d2224950c915d192c58ae85748d254af42c18d234950851221952ba578912357b0c11311662556b224cf)
(br 137
(pk 7 9 0x2ba2ba2f45d4b492ab58574990891375eca7057aba5e815e538c79be248d98399be50966738d4859abe0b366430e5785ed9d0b31bd5f5749909531e0c15ac1247301bc915ec9557c5ec378509662b226ebd92a5794e37d0b)
(pk 7 9 0xbb96b19115d0bd19757458ad217ac884ece8bd83bc5ec716356b1e92f6ae92a0a731c2286386855f61d5d09d0c3aba4c97a09d0cf04e8be4494e3792a2ba19e13824d7761c19ebd8c3867af6234a70c3aba4c92a578ae85dc60aba5e8224a70bab36142142bbabeae85dd5f2349521d31))))
(pk 7 11 0x2260564b114ccf33433c898ae885a265e88584699e66858913085b3a08d674cf335952546841c5a91ce44c126ea8535811d41a91542d67548f2447511c59c59c23ca14c428417744c8f244755ecc30255910b342cc909506757b524b133c274588478439425e861ca308f14d19c654a3284284518509c5665910478e28f25085692228e28e07ad0aee51af64082bdd308f2f6a485dcad0a32f62bd4920428ebd8519772fcbd1d4c333575))
(br 166
(br 106
(br 94
(br 97
(pk 7 10 0x15e0bf59cad04791a2746906b16b31ab3932262334695590cf12c4c4ac926508af84182da32289b7e358deb58b68c899aa38508991793da0c52bc244a133db35657b18d046b1ad986cd796740911acaf15f175142c8834b1a47a2633523)
(pk 6 9 0x48c48c57ab2246386ac856aea30eb3a622f22d6575670c3b22575310598a16942ce48af2246aea264c83229195a14215e628d209d1a56d0b38de26420c9104197e16748caf44c2cc5090e9885784e9660bf21ca133517))
(br 174
(pk 7 13 0x166057b6ac38e9b3a8b8ada8e2f256c3ccadb3a64853811e5084c95eca98e0b3b6aca96632a0638d2478af0af45c334bf5ac6245ed9548d9d0618ca95e91ab689830d770e8abe598c585fae6f48b99770cd15f44c2732c5e523564316d08baa462ee5e414e488ac8bbb3e2f67493a2263a41844887a56baa0d2ba22461e6358870c70f4550eaae674469564a11771e666b3a16b334177335b55e43a2ba8638ca97b59ce90f3335a161d31)
(br 164
(pk 7 11 0xbc8c30579861236cc48d9545d1301eaf237c5d41a55930c48c22e48d9f31d1306b11724418e488564911b4a70cf94e1172bcef27414e378af98e56a622fbaa1797945ecdf0ca83497e16643aea988638df091aea8ba26246069564ef16b08f48c11e91a260aa2b55931cc328432acd8b591215e57c2ea10a2bd951a4cf2cc08d74c634ba9121b166c74cadb0ebdaee618c6864b0e31ae98c38ba8d8a8e3491216d2ea6785b4852bd2345ccd)
(pk 5 6 0xb38bc99115b695131671c975433a4cb2214ed2a620b5b3a0cf2cc6929ccd))))
(br 98
(br 101
(pk 5 6 0x159324af0e744c324192ae8fe1593cc1e6be9925794e0a73240a744ca939cdf)
(br 145
(pk 7 13 0x1ce6745f4b49a25745f4382caace2fa02046b6fcaf06d33c2f57559d6d1791a51c45f57509d17d694d12baac986061acebe815e61902b695d0c3344cd04283485799e19e61aeab38336b3aea5e821c61b12e0837ec3aceaea620be986538234bd1fc0a939ca70a1037afa5e98647869430c30c816557b05e8ceaba46b5e06b1a27383746b30d9f0bd0a32c416d1a517087169214d139d8f2bd13)
(br 189
(br 97
(pk 7 11 0xe60630a2ceb2a1c4af0cd06b37c7044c4ac8ad574af05f8e253942037902ba8694b395e34a1671bcbf19e5197a0379465f81bca32bcd11b532a2ce378caad651cacaba4885f4cd0cd1a2ca834298b0e2eece83b85199e19a564ef0488748e2408674e91dcaf6555d0579d20a71bc57a261a2acb4a468ae8cda8e324159344c903c9421592855f1135dc8110c56c28c17a51b4a2485684e97e15a28c475f461c66ca30bd275671bc8f)
(pk 7 11 0x67807f2fd6745cbd0a10cf0cd96b2f45748d45d670468d16cd592bc0244bf15e3fb665e80d242b825882bc3490a1172bcbd42c1926f87f0bd23c192df88d2bc1be5388f0d7afa2e656dbf2bd0b39d13061d5d2bc45cb10284af45c45d5d33ccd))
(pk 7 11 0xe737c5756710b021d172f437c479ce34a260f35746899a22617e0de0bf59d315d4c3034a263344c4df006b2bd8b204cd066b0298986e08094af13132428411a3495e06858b205695641e6df9774c4c357444c2fad280da349863165f59d5a5590204af30ccd34473))))
(br 186
(pk 7 11 0x5e8a734a0c30619dea48aa5682cd6d16d1a4192166588508588cf2cd2352428c54c6b0a38cf5b45b4a315348cb32f51710b051b222be85ada6890a0b122e0ea2c4c33bc19e1d32b6bb98677aba14615a37250a4615e2842c5231af1951af66d775ecc31b11e61872bc28c691790f3684a130d5d20428c2c4a104097e34a509865e834a429460ae21c9d0bd0f35b4c334465)
(pk 6 8 0x1a244c2bc2fc7f0bf1a51fd910bf1420e4aeed2b226782463496619e166649530a10af19e59a468ba92344cd))))
(br 106
(br 152
(pk 7 11 0x669c5187087066ca712d9f33422ece8388bdb3ad89d2068ca757d1308d11e11a5399a91aee0b36a465cbb94e0cd32691874d2366d9d1790c31a52be53ba60a130c8d05eda9284cf305590cd044dd1674c3853829ccd7057723411ace85392a2ea508bb8cdaea6699e326159226d4b2ecaad62e62ee1232844a99add85cd9717732c5dd2356553)
(br 163
(pk 7 9 0x62cb88ba85386e9422f6b8ab26187982bccf47c5c41964e97acf819e60b3667c2845d4ef30d770254b3171234cf0d2aee438bd8538a1304c3564cd16d16d2eebc8618b6b160b332d6b57c29c2eeda8b69a32b6e791e0c356caf48d13)
(pk 7 12 0x8b8c3b7622e5982ccbd99e17b744e08b329c4b05ad9f11f225170538ad1dcc332423c23edd94e91813ad49795d408f5dd2302eae8b6acead666ada17748c6943759d2bc15a66d230a70ccb365098261ab218233231a46abe30e17710cd291a15e22ec3b2ab582d62895e1991bc68c19a4a91a53abe91a26033ec9b3a5785085091e16b6d59d30d230578af94e17a61ad60dfb3a57ca7073c73d756745916f1bf30cc723c29c29ce72bd2344d37)))
(pk 5 7 0x17b234cf04c89199e46b4a15e34a6799a10b4dd1306799a312898ac856c7148cc304098618648d594dcc5))))))))
(br 162
(br 160
(br 90
(br 181
(pk 7 9 0xdd1f20b142c38a8586e99e5087c8c58960dd1acab08d0b19666a99e57b1e0dd0dd33c810c35d461c58c3747256d19f59c8133d133d41f2ba83e4c7b0e37e9face1f28583a41ba58902c3840840b16b798632659c2b57533d65)
(br 163
(br 201
(pk 6 9 0x3843841024191f33c344ab2bc2ace90e10739563985588104b0892acd12bcb102b6e39b32c45f4dd63c1693e4dd3d487)
(pk 7 11 0x3d4658196b6b720cb6e4c7aa6b7851843819643b66c7817e6cc831b323cc347d67061b66032d8f21db35b430c6cd6d5e55b67c5a40e735ad9b0a23e5758b59c2fa8f95b0c30ab1cc35ac5bc619104ebd6d6b0ad9acecf813ae0ace32c7aaded881868f861ada1691ea47d6d66c39cdc82045488fb5a5686e487179372b4adacfb66b386598f54d75))
(br 190
(br 177
(pk 6 10 0x162c38f50dd162362b7aca1c231a15e589ce08d0f9264f5193062cb395ae0b621ba44c3626eace2c5cb12ccf18d18d162578e142d8f)
(pk 7 12 0x33d1337439c2bd0b47c1ce30cb11d215e30c2bc61a3ed6b0e1bd3668f83d46cd6537422e42c45c2050b30dd30c31621621ce4cbda2ca2c4816cd1f6c415e19e42cdd63c0fe23ce70ab11734e61823d0b66c1068b839cc32c5b32051f67d671a731e1ea0f559d8f0619916c408f8d38eed899170423e40b2e61ba6b2b360dd28c594b108f9468b88f8b69915950b64d6f))
(br 199
(br 64
(pk 7 10 0x2bccf10b06eace67a261a9392b68dd0d699e899321ba4742da898b28a139cad69c54c5c82b6899ce2a6679ea0e72168982b5990679ea6eacec9b8a16732267844c704f56142446142cec299e7a95ad68678b29ea6e8b4a3ad88d88615ad2b40e75a5ad02eb727aada47575)
(pk 7 10 0x142b1843ace8b8708b142c4742c443ada7385d42cd6d59c3850b03b86e942b18438e159d171ac23447ce121608991e4c9ce1665595a36654c9f813285b6223abaac619e2c6c6823ce716716f58d171675d56d72c216898b6845cdd6c56710b4fc45ce1ade0579ba6785797542d631ac2acb8856d1335454c44ca96fc37ed9856cd544c355751c315eb78de86aada35a37ab8b6216d3557558d672b46f))
(pk 6 8 0xbc8b69628f8589ce2da1865f8315752c5630bb0c30773751f0dd0619bab282fcc31ba8fa161650c3acad695a04764cba86fc7710e7aada73ace0cbada1ea6eb7247d53)))))
(br 78
(br 122
(pk 7 10 0xbb1aa2d23c6b7986172204708c328c61c2eab18c7812c2e5b36fc63d9759dcf39d130c28b4aead68a995b67429c518731b12e41bc3545bc6f23cc373c0b914661ab633208f51d9f0ab0ab1fc2648f62c3660532de37b3647986b381662b48164d5347cdb)
(br 143
(pk 7 11 0x8d31620d4708bb3e2de378be8b697d69d4722c142c88a696214762c28469d8b59c332be8a32c461c5099964435204c30166ca8be972399b615b1c159c09a408315f48b0310b3916a394628e28e4084c9b639986628598a9857966a385bc18acf850b0ab3b2a1b31cd53050b2267c0c4a3953142479866d9aa0db64c36d6f0db0589aac286d86d946c596f54d1d)
(br 115
(pk 6 10 0xbc98d0db081214ad58c36c1b6c696606d3842d233a2c85a59d1259f0af614a10358b3a8e70966589aa11322c2041bc18c85b1e37e15e2c637b4215e10b1bc8f63d6744c2c64782848f1ccdb73cc5)
(pk 7 10 0x59cdd030d6b1cf162a39aa0de1aa30d6b0f9191065b0ab3b261f20a317d224871b430c366b38e0b16258d6cfa8e6e95e10e10e0675c1614b1384d508b9626e810e42cdd2c421c599c26586a83142258b58c1bc40ace8b862a163260d52ad5b0589aa1b30d65586f58564cdd59d472bd8f))))
(br 72
(br 98
(br 178
(pk 6 8 0xb182c4ad39c5b42b421ccf117056ade6796240b1e0cf2b4326cc94d5d433cb15ac35419d16f62c856b55d18f1421b361d670b39022ce142c3bce36a9a35a23e0da5886628423c508ae84d2fd672b4db)
(pk 7 11 0x14d33cf5061a8e5bc1462c44b0d9b0a5bcc359d1f0b115d23a409ce04086f33cf519f14730c11e0de2daa39166197e11628e619628f82b42ce2b48f63d631672260d6b92ba8ca95a589027388e28e15a27e1bd4d36c116568858d3a8e5885883548f2b462c2ea47a16e99b68f8474475b3204a38a6859bd26d9ce398b786c48751c2a423a439028582e450ace21610b63d6344c2b4b139ccb))
(br 106
(br 124
(pk 6 8 0xaf66ca68a685c8de0af1bdb959c0b390e2c91a16b28e3695e5f83522ea595b92e42e9ea0508aab28ba867cb93d46d534db)
(pk 7 12 0x15e2c88b674bf0a9b3a8e82c59d18d33a19ecbaea14722c2c4a39c22ce36c39cb165c0c336d1f19d1c2588c68e2d98da568b782fc1bcad59c2dab385fa3ea38da03597e2c85d8a38b38e1372569627385d86f3d48b051caf2fc51cb13bc1422b51f0b1073a7e2bbce04195a2e45515315a18f64cb91673d42c51f5b45d36d850b291f2fc39cb5a260ba2ec16f62c6a597175650a9ade33ab683268badeca8c59675951f36d5d))
(pk 7 13 0x2d6ce86da3e2de2c447c47c8b2fc153326cbad26d9c210a10aa687380bb36d1f1b439c2ccdb2154d0ab0ab3848d34436c36d6723e069ddd59c6d88a1ce3223726b4c88ea9ad215b336c5d5d459c175344db47c33c7382641fc811120a713f2ec6d0f915447c3f82ab22408ba6db6642a9a5c867826440ace0bac29b619e1650b38de6146b599114cf36ce12b4f5)))
(br 84
(pk 7 13 0x6d82a6479b67080bb204cf44c2deb38092ceacea382ad673e42dacf8be83bb2208e1ac8963c19f6748916316359c6f2c429ac7859c6b1bd1333caf37417221c23d1f36c59cb18474815a4204b90b190b53458db921ce705351320410217e2cea6851cb106f28c4722cc347c01756d29ab1aea29a10b0c633e2191e2e819ecf98623ace438b682da4091e64d670e58de23a5358f58d1339da702da40b1eb1822e459022bcb132cc5)
(br 180
(br 98
(pk 6 9 0xad0539ce3f85386d94616614eb5a2614d29c39c6d942438d68f514d39d6310b07a9426d8a69ce39ba614229c438285670a121c15a40962739961ce0ad39c2264099ec785d4cf5ac2b421ca102845d574b936d65)
(pk 7 12 0x28e5f854d8b05f1b4539b61a206d8baba8b5855870850859cab1b45d36db3534b90cf1b608f0d6b32392614615ad1ad6646d33cdb384ad3d42bc56863cb3a2615e10289942679ba0871b44c45b4c28da2e8175670224b2aea36859d97174db2ac2345aca39655d4af13f02fc5d6755d0db2baa68899ba5088e870829ce76156d2c4d5))
(br 204
(pk 7 9 0x4904ca3a2ba2ea59d1f6142848e851c7097e46b3a6a8574db11f16339d1d05ad855741852c4cb4748702c48d6741ce40aba0815947255d284af31458c17667a260b28d64c858ca3a2e6a86f4b29f26795e6e819733d8f2d62d6c2ace0229b67095a054cc29f2b39562d65c4cf374f5)
(br 216
(pk 7 13 0x18511f1951aac298a0b58cface558c89326d8c285d42ed6736cab18730a4c838429c5c8dac29626a81d436c8114614e588da62a9a33a0a99628fb0a23e2d6c298a8e85184385f94e2ac9937436c644535132cc22e5797e0359f2578bf3740a70a747d851b4b10c2ae206dad6c29c208133cdd036ce1614b89ea5689216b6148e828e36ca31a433c33c6d94e4085785ad855342de5ad85474b131431)
(pk 7 11 0x33e18767461c61d13375650d104099e6e8384b13556d0f506d9f22c4d55e415a16333cdd0b594e16b58c993556d0b584129c2bc990b33d431ec88f52b5710ae9aa0af2acdd047c6d5c4b116b0db1aa0e73d42c4cb63d6d0b6b2636ac581b6d6b262dab38b5abacb87a88e96d63d635c4c50c5c9))))))))
(br 180
(br 102
(br 143
(br 109
(pk 7 11 0x51c31e2ad671a35bc5bc23c14255b36b38df82ac6b485946e9b1ead8be0ada8e558e6cf82f85705754c5bc2de58842854912568bec781c15958f5bca994e0ae0dc0b6cbaa627e02b41366de35bd8f23c1a23228b86785087345cc7962b388b82f99b1c15958f5bca9956c5861c770c38ee086509020368ca2f845c5f0b7a2e3b95a4482246d0bab3e1c24094241861c691872de54c5705d5d356d4723cc3)
(br 97
(pk 7 10 0x2de58d0b050cb1916508ba85195d1b48945c5d4b78df8e0b3637e50d872c6a6856c5bde32ea2c6a6a162de33eb18b19bf336b3a2ebe90211639a664bab2e2ce50c37eb38baab62b62c6a69752050b14d14d22c675e302b58b2eaebac68bb3e08b2b56f5646fc5e435ae98459525d5c556d47)
(br 103
(pk 7 13 0x2ce16754d8b1590ce8caaeae1a8e1bf59d8b5ec66c38678cc795631e78cc9a163c63860c7b86e0902a682ade36643a63a625b1ebab36b38cd842d9363d5b06b0adb8655868cab0a701443b1b4b11a32ac8b16d0a12c48112d4767c14d42d7d0b6b9a382a682cabe902d8b1e1175f4162e686c5cd7058f10b0ad63ca9012de363c2b233ebebae2ea28d8f42c316d098f54c8172563)
(br 85
(pk 7 9 0x67c0ece0902c5ace2f60dd2059717b19d62cad5642b2bd85d57b2bd470bd8bd95e1a21a2258d18761a36755967d4738456ce186fcc7863d9b78d6718f56c5f050ab21424085082848d2a42ea2e8a12045f62c14245c812bd0b)
(pk 7 12 0xba548af67451c51cacaa6059c8b2b4bf1662bc2fc59aa625816322cad2fc362b196611a578c64082846d0538ae16367c3f2a432c20c5088b95e5f90285858ca3aa6175059902c7ac605c90a5785d597040b22c7ac636851caf6fcc58c615b6fc2bc1f83748107e8bab2096146408518a767d8f42cb1)))))
(br 122
(br 109
(pk 7 11 0x8916728ecf81ac4888963c2ac64c8f51dd303a9061520ba5090e1524482ac910b3224244354a1028c87284488ba0a96c48974c596e42ca5083a90631e28ecf96f21c21c538509864482a5470a111e0c528c23cab1746c48974c590508e60773d2619120ad22430c22942b285ad18a38570568a779c890d11b16b42cc5580a4b9174f905094e2cc18f67dc12acd574c34431eb3b6618f30ed9aa60a11142cc2e4ab1b4d564485)
(pk 7 9 0x53847b3eb585bc1b442a8e5385095e15a0a14c4116bdb3eb582845645922d472acd516f0adbce11e75c430893741436edbf5bd6b0bd8892845485485491257a8e6180692b4a11b451c508451471475d423412cad28ec78da4285085645089888a42ae20c32846e85c8892146d22c382428913e4cf))
(br 101
(br 85
(pk 7 10 0x39867d6720405095e21d8f2056f0508ce2b239819c6516f2048751c2b6c782048708108121d8f5ac1fc8e854ca131e428194d115258a8e7085ad9f08708731ecf8b7ace06533a4284fc8759c59166409f21522ea63c988a68adaea14d21d6717531e2c8ca31e53417417d8f674a12050b)
(pk 7 11 0xb317408951c2bd6f6748d0a10af2050b05185095e40817c8b0a32fc63c3195e8b85081811249d09caf21c850989c2102b183c6cfada1b909fb72b68cab38194f906c46559cd138547053459d750852eace90243858c670214b88ee51902c7a1616b15c5ac5ac5720418c59ca30a996716b67c8121d0b08b0ad2d6898578438226e0b3a4291618f2bc2bb9e40ade046af615c8b0652bc1cca998f045ad6cf96f21d4745cb1))
(br 178
(br 66
(br 199
(pk 7 11 0x2b610e9f859ac62b63a656d3f10c674674362ceb82c8ade3626b46c45d4d88ca3759113f1af36262af230e0859c12858710c61c0cb95643a7e21bb61c16456f674810b7b222de16328c812c433ab795607046d5ac4b0a31c106d6b4692a64099e16f62c14e62d6f2c6cb8c38c9ab658db30ada264fc61ccd8ceb16b7963704db2b45bc382b5a2e10e61c62d6f36cef)
(pk 7 12 0x6e4da8cead61565ad7b0b59161b63fac62ea1f256c14ef3b7edd85e421d5b66cdb1630ba95eb58bd8b190ecba169f82ad0b13113175c4f4382cb93f75c3e46cdbb6fcab050a160204a12bd0b62c2ac16289966cba2eb5853829d132a658c62cb1b9e4fc5716b45c33a62c62d5315cadb7e6db0e19d42c22ec5845d1301178059d7058762d6b22d6f))
(br 59
(pk 7 10 0x1992a638a1f2bc85e5e76655b15b5ec1c133cad58c2626aa7e0fe29a2d66aa161532b6408e08e09bf56d6b30c56c58c8b877b1ed1832244966122224a716328cb136d871170ad15d15a0ad704b15ac2c55930c36c7c861cad68c38e205c10709621ba0ad33c6d962205c16759163d6f)
(br 87
(pk 6 8 0x16f06053f11761dc113f1bb61d995ac08d30c891a23e4dd13f2de0890875d56b0ef63c4b1c10c51dec781ad1719ea6975204b1)
(br 88
(pk 6 9 0x19d125990c329a19e45c5342b6ce8926d8fe1861750c35bd591148b1123686659d0c3314092c3862a9a2de63c63d870655e4ad70481)
(pk 7 12 0x6d8618db0c30b7ad66a916ae836c6911419e468b79863682fd0b0ad36c61823d8f08b5bccf2042346d833c8d045d872de3f88d2ac5bcc31b41466d9751c115b2b4bab3630ea690218631e61c0d23f88a6d8186468778fe8b808e558fe20cdb1b461cb58c3ab627e15b36d875d41b608f5bccf2b58f205a310c0618be1ac8d2ac30c30c1742b2ae8d25588a458c788708b17b05ab8256b1e11373d6f33c5bcc3204dd)))))
(br 87
(br 199
(br 103
(pk 7 10 0x234508569020812b4e10871121525348d1f26e812d9f05190e15244a8e0359420cfad6322b19422589e08d3156d204b104696616622822469089051c8d13ca10b11ad171b40b11ad9f0588d6a39f216616319d42c6b0770d6b3a85b42508358216278d65083e46b2cca320485)
(pk 7 10 0x1ac2d4d5012c5088e2de359620a128c9f90a70823cf90588f91aae08d62b60d13855967c2a4688d551cab016a55b3e3582c41622adcf78c8119d5656f04386b6cc1c2ceb2633a2f259d935bc2846cc3a673d9d5bc214ab1ad7b51d170b11591561aa0d67c896cf8284b10b15d40966285a94206b284ab06b035979674a1384852050b))
(br 206
(pk 7 10 0x5edb345d6710b0c515b42cb12057d16f0588855bd0b1b31bf62c2c5930f1b16b7a2eac8ba97b04499e07090e5fa16cf85f8336beb82adade37e37e619170c3224186e18a6b7285b0e07e15b2c5e517b2ad3f5ac1c2c98b7b8e0b12042b466c2acadb26429c2156156e38e7ade08f30c5d4ab67d7b28c11a21ce119e0a92b4c32241626a8ab4fd47)
(pk 6 8 0x8595b5ac45c564cf17c162508f93842b65bd476c456c2246e9865682b28ba8627e33ebcad61790a96457b51d4d)))
(br 199
(br 88
(pk 7 10 0x8d19116ae085a8214b30ee24b321123820ab67d0b22c1dc10e3b946216338925d413a4388586919d1748b354590a68b51240558be1a82f8c88e1734496748d1120ad7042b42eb9a458da02ac5f6659d17b314534568a6afa322e68b570481)
(br 106
(pk 6 8 0x59c2485986d8d65590a0490ab1153d5c41125980672fd9f22d0b1cd06b19d322cd8ef2fc87019c8b17c21c33a8e10a17c6b2ac59)
(br 112
(pk 6 7 0x14d23462c81066dc1114316a995a35a102c585348121da310c2b42359d08d1b41943b855a1602fb5a56854d956744920485)
(pk 7 12 0x16715222d9f04e8dd17481674382408ce8b242c0871a4ab06519d164704852059136c08142c5d05d553204b500d251af2cd8b7b2202f97554c812d44302f90231417c3823491604b16733e2fb82408cd97b3145d02d48154cad0704452a54d37421c5e40be36b3a0456759105d036b3e2faf646828c5aa161791795ed0b68415a2f816c650ee17cb554c81214cf))))
(pk 7 12 0x6d8da3f83690a152214870b78ae8db4fd0b0679b610e214e108515226202facece8e09ba2cebeb3e45a16558ba29a35a3825495d6740c30872a43505490e35a7088ace845c6d0872a54d14d07f73421ca96e4430458ae86a558b203522c22c8582a45d29a6299e10e08a5348b30cdd1a40ba6280e112445b3ae685a85ab661c219e568228ad22dcd7046d04502b58b705c55c4b1)))))))
(br 90
(br 181
(pk 7 9 0x42ccd82bcc36046586e88eb1e17951d812c430c5947aafa2ca8eaea30215ec78284dd45c0af42c0dac5aca8b9aa15e1657bc5784090eb798631e2ba11a7a8dd20ccf44c61413a285812ca3685946f1aa0f562c1eac58d655842865d7d1bc5943789e6796619608d30cf52a53d)
(br 163
(br 201
(pk 6 9 0x1025885197214639ce1059956068996559623985584f0738961a2559620b108366ccf0d12aca32bc5e459c6a86a9c2162d8832db128dc106cd6763d991975d487)
(pk 7 11 0xf90d6b7ec893d013a4395ed999b59c18105893ac2b5a1529eb661816b43e59b3461aad9ab6cf80f521c78caf63c70463d675e418f6b5c16459b0f91ead1ade0e390ecd8e39972ce63db31b916d07a90e1aa44b1ed98cd9973a62f2d9ab6cf86f58f1ad2fa0c328cad65432211f1bccab8e1a25595e30dc318f1672b5b35ed75))
(br 190
(pk 7 12 0x8990b40a19e016250b1e678e744c5d56c162988d995ab18b3839c3743b9869ea2ea1822e2ca85b0e19e19e56b1eb185884f56568d6f063cb13742c442ca3085bc646b72b3819e56b1e2621ce5684785791f42cc361c15ac78bc96766d6f1bc47c4e828cc337430a59cc56b411a6288f8b39966e9621ce2266e5ad2b4816c466c45c62d8f58c61d5b10b3362166e53d59d75)
(br 199
(pk 7 11 0x6093a1ba42815e59ace1ba7c9aa0f958c5b5671741c559dcf0d9847a16c2ac62261aa13d284e159c42c3d411e509c2b3b9e22e12285ac6358b682450b58d7567c1225587387391f2342ccab64c45c0a933ca317edf8234cf13d39c2cc0911adb32bcd559c1ce19e6aaceba8de568b382341ad215c139d132b41623748711d2bc4746eb3e1622c68b87398a19e6e90a2c62ca28ccf16739cad6c415a678a985c8ba7391d5d481)
(pk 5 5 0x19359c2c42dab3aa67385f8738bf54c2fc644e74fd65)))))
(br 78
(br 122
(br 181
(pk 6 9 0xa98458a11766a8044bd2ce9aaac86a8f94f4ab0b78dd2bc08768d4778cc306aa7a1f20ea688a16742b69f8619315bc6f0be98167c67c385cd63c382ce9cd17d4c56f68cdb)
(br 194
(pk 7 9 0xd8ace15ac783859d1b32c6e6ab27386a8ad077b26acaa62f633a7086cc6eb3a0b96cc7cb620e1675590cd9aaba90ea38be8beb7a1741741cc2b4ba8bad99723620ad1bcb3020d5b674c33842a662839ad69bd164a1354db)
(pk 7 10 0xb33e415ac7851aa637861a8e0c322447ce716715a1632b42f2569635d4db63c32ed88c9aea2ea32e64c68d6f6c53d0559b60d623c6d9860ca8ee981560b93e5671677058f02c8ba3455939c56408f30d7d66c1c2d88ab19d1b1346ad96721d8f36c30c156739a215635a5ecd186e8d661a7a0ac90a708d516715e6190e15617243868d5b1753464788730cdb51d9f)))
(br 110
(pk 7 12 0x33ab3b2a2499b32c2040438920d59d204cb42c6a82c4f90f951c08559c6b147065a9a4396214707c8d637b1e6aa2e5785ed4706f1067c805f45f1b44502488a349163e5e31590b13e4af6045f4ac845d6311759c58c6f15b51c2ce22eb185f8ae8d20a6b222296213b3eac9162165642fc8919529a29a664356448147cc3)
(br 106
(pk 7 11 0x2b218774cac8c3858ade378c98acb0a0bf1bcf97956b0a103990e56417b2fcf91bde50c30598de30aac8d6e78092438b2284b151c21c6741621f83489645c33a349b6cf8b20b305f0692cc452c4e101bcbf42c15a37a2e0c51663782cc5ec6f45c4b0872ad472bd8f05796617b2b451c4f4e12cc6f0871851a467caca2638467c708398752bca121459c2f94715e0c999d51ce12cc17c3a86d0e1244ad2c4e7)
(br 98
(pk 7 9 0xc58ac8575592145746f44c33a1cc2b57b2bc362c795b17d39e15ec7ace8990227e2c6226458574a115d18f0ba40acef290a43868d0b060b023482ce348cf8aeace2e90a73843831ec9ac60de31e53a267384747347c8136c0920bf1257b2041bc20451a8ee782bc164244af5ec696042bc61c204366b3a26bd8de73847856d4706936c7347cc3)
(pk 6 9 0x186b194739c16323c36cb302b58f58c0e6c2a8e429ce0b11b6c795916f0c30c36b5470b11b6c79596151f3041964085e4ad08723e65851dc508fa8ed8b22588a38c9aa66d81b656b1e0af2cd474f4e1)))))
(br 66
(br 122
(br 109
(pk 7 10 0xd11aa1663542ccb9644290c50ab1de1dea99722e83bcb901d57928421c5d821ca915623bce0ab0fc67c59c7770c37aeaaea2c63bc59d9f63db31b54d0ef0b31726aa7a08a08a6b4690c504798a23823c3998a2e5b31d4ad)
(pk 7 10 0x314a70a102994e1f257972a385c8548a68ce91a578a6ab2a39c21ba5ac2a4152a38a32e4e101cd471143629e9471ac1de14767db32e487354ab15b27a1aa3142ac2ad670a17059f0af15a37b1e1b12e5470e10b97a4234d1564e716b28e15a285750509aa0d6a38ad63c12c438a6af210e628509724581aa9e83854d5e4a114706f4f4b93e4cf))
(br 106
(br 178
(pk 5 7 0x33abc8b189eade7c8628a1a7a27a579de4c41749e866d6f44c19b62d6f56444c14289b3a56418d3d5ad5d)
(pk 7 10 0x1672b214242c56ccf0ae83ba1650a2eb583bc910bf03990e9f9592841143146d2c547021d3d174708c28234e1675950e104d535791c12b21bc1f28595967c162559de1621ac21c67d9b5bc16277956a395ec78c78a103583593f564a394e0aeab2898e12848b16715928e44c7303991a578a398f2e4b30a72b6166b3829c91474474176b395d45cb936ce7))
(br 110
(pk 5 8 0x9e86090e1425782b450a2604f28451c37821d470de469522ce284f92bccf)
(br 98
(br 109
(pk 7 9 0x751622b4910a38e72445745694218f2e46655d08f14e8e8534e758c5d74c1c12e45d15a1720478ea8e8e68f810e5488e0ad23c2e4b194e1483683a8478871755d15a509cede836864d8b5742deae8c39630c7b3ab795b2b51316316f326ce89f8ae98f64d7947565)
(br 103
(pk 7 12 0x14e899720a91025090e0c9b3e8eac60b38de54806f2a4af59c690b78d60ad6c42de15963c4b244af59c10b684af2848108591f67c14d59ce723eb18bade828cb3063db358cb909115916363ce744c2e41bc1bcb12a45340ee588c60e72b46b204af5ec58c24458de163c19d575595bd65)
(pk 7 10 0x2e58f0b93623688e85d2a429a142ce8538af63d790234735acc791f08d32db120428e5782b46f0ce95a2ba6e56756463c3c6c7ac60e7b3aac88585d63d67205130adb1e06f2bd670a92b21596cd9f65c19f6e5670d8902c7ac64382bc489020a115e15ed890214863ca3af231eb1ada33e0af345590af51d4d02cc81244ad2c4e7)))
(pk 6 7 0x2a42ca5c86d8e6e0854a7a0db1cc08d5657b39c22673996c2845c81047c8b5e4b1047d631bc58c51d9f204bf048af21936448119f15362d1f36ce1)))))
(br 72
(br 106
(pk 7 12 0x13118a1b65686189e9590cdade6daba1f2c794211d36c08d315590b68bb174db29c2e4f5021d3d17e2e830c770c31ac2164584597e1865bc6b5ec08b29c3597e2e91a50863d590871595edb92bc5906d8da06d8da479ea02f82bac66d91e73805f2b56f2e4ab06b1722fc0d65f9f2578de15a0ea16d2e4628da5785386b4b91b4a6822ce106f1b4ad39cb1)
(br 98
(br 88
(pk 7 11 0x30c2bc658b21793e2df8318b365c2cc6b565196d89021ce6091a18b1bf5e6010cb65c36cc58cf8859022682c88590246b623051d0c790236c39aba861cbd95edf8b28ceb6236b5aa68b388b04d165234e70c33bc30c0e66d8c347c08e619cedf822d651b4ad)
(pk 7 11 0x8d2b415e37859c6f20513058caf1bc87087054d1f2a4a3039caf59c810af11f0af1bca30534e71bd135ec204205130288812345bcae8daacaca67851ca10ce95e39c5902ce8995a7383a815ab78b3af6ce965204af1bc59c478234a115a458b29468f9860ea14d0a23a94206947c4095a0da1a232eae95a1ce23a23e56b26408ae82fd5d47475594db))
(pk 7 10 0x39c8d06da3e17e23e46b0a22847cdb0db17e1622fb7e16219651b2606f1865f80830be2bb2e8f9b622858857865916378054d856c5bf65cdb47c653842e42e87391a05c8c79655346d02246d2acad36d1f0594db2b4234d11750db23e51d4d08d2b4b91bcf5)))
(br 84
(br 110
(pk 6 8 0x1967a84395e10e0d60b25344482ad6718a43a8e5796208744c0a10caa3844cad1bc8d089b3603786b115472c4892bccf)
(pk 7 11 0xc311339c30c1246e415e37b3a22a7a18b36c23d3d194e103e53d2ac44c9e9861861c268c8751c14715a469ce36661829a43ace28e9e9c23782daba8644438891d410e2b8b303790621cc33854d1b401251f15c8330cad36cf50a6836c5d2e4a70ad23e5788f81bd1339c28439d7b08f913174b933c8f0b10e744c47c508204a15ecc322c2bc2c430d4d134534a110b37a2166f4cf1b939c5d21cc5))
(pk 7 11 0xd21d4186ac82ca6d88a3486d8eae085888f8358b11b439c2c51f1d4c322c1ce1cec28738eaae830d590e744c452341ce45873af608b39ccb0589ce0ad23cdb1cc11e6d97207391a508369624398a0b94f406d21ca70c3061a7a1b6ae88650aca2b654c37829c872c4e735411655823e3691658858a2603b91a8f844c6d2840224b288aac9628f89e83483591aac84b2848b30cdd)))))))
(br 190
(br 84
(br 177
(br 109
(pk 6 11 0x19a56b4e8585684798a1066685c856859d0b162c899a1b121cc50f403590e85b1a50aae0bcb1a4e861821c478de5c98a73855c5bde320c2e4204cd3e431e6ccb939cf5)
(br 55
(pk 6 9 0xf90dd18f3668e99e0c555cc3018f6cd67314cf0af14d30c21d752c415a2ced8b1e03195ac799e9e9ce0679722ae618dd59c30e17219e0d67095ac7b6217230c38430c6b2b5574f42d416ac5847d674c4c55d50b)
(br 64
(pk 7 12 0x658f50cd1ce0c502d4212b42b54d3351730c3141dc0b56c4ba8329915351730c0aea9a508d60ad1aca306459f18aa69166799a85a3e012434aae1168fa16679ba11d3146e86e842cc8b6210b645b93354d028ccb3342d4c55d4b1)
(pk 7 13 0x7a8e08196cfb1abcaae6687a8cb4f42ae7c86e8116cf99a1ba11266837517066916b5b3e7c82c469475570cd19f17563d1d47ccf08d070a7a19ed394215a0a133415a10e22d9f3346905699a6e99e0a70a706287a45b3e66962ab86681f9621c211a112518322cfa9a4599a67a3e858468e11620b56348739c5d))))
(br 67
(br 171
(br 222
(pk 5 7 0x5d5cd2da5a8738c30b92746448d3d40baba89a94223a162ba96a628b38408af2c4dd)
(pk 7 12 0x644b58a38474db15b2ba85b2615d6ecc8b36e38858709b631eb3b6621659c0e250b2e37664479415d436bc59cc896d1676bdb30c57bd9b30c234d986286cd0b6bc19a1ce5a8ba2ce66ce99b37fd8d06459b74c5b5b34d48f19d19119171474d9d7240c55e6116c457059d9b28c19eecb8a21619a449821b36bd9d70d9f07c9ea1ea1ead89cd74c16266b2218a334a109a88139c474b10628da474c32d575))
(pk 7 11 0x1475ac3366d8ef0bab363d41c2b58ab2bd4756c73430de31ea57406d8aaa4a3a29229270a1618b30c3841626e912578d19eaa3ad61ba366858de86e9f2c785898d18a0348aa6785b547224dd2bc2ea9a82169ab2a10b4d4b9036b661351743d33cc539c5ac2349e8d608d4d46d9761ba4d5473d56767c59c56d8109919b2b6c78334224dd1259d2bc19a7084c96aa48b3851cdd2bc1ba60a923d5bd05899b56c3d5675d56f))
(br 97
(br 195
(pk 7 11 0x6296b0f51066d8264c559c16a5f84c88b314b108b37e02b916abb1a34634e8f86e56b0a313aab88facea6823e1289210644867da30cf8ae08967d1747ca32b481007547c5f224a336ccd0c50c539c314204cd1dc55c6d97208e0cd11c3d456cb38ee5a90222e44946ba8df859d576342841ea3a8e120cdb157056aae8585a8af0713d56b1bd3d)
(br 171
(pk 7 10 0xad45cc885688f9171065a8102239166297e06f2b44483d4224ad2e48336c16a5f84598a588304cd0b519a5f8608ce9025086748108b0a31dc993141163286d8a31bc314990f527a468314bf0519c26d836cf56440ae3b8359466690256b321ea2d43145887a8bd98a519161ea448c599d47575)
(br 183
(pk 6 11 0xa3bc6b38a395b08919b56d9d2bc050b924f4e12b4204b51172d666a920b38decd8cf8519b6146b6b4e03b99ab3a2e8f8e48589820419b656a3e1b67ab7a16a2d669c6742e51f1352859b56c32ee194359d75)
(pk 7 11 0x14632a3e08b47cad18a1eade819a45a3eae8c58f508918b70caf5ac38447cb50459ce13216d13c28c4722d1f3141b67389aa8e7a8668c50ee19e1b68b9ce04099a568c52bc2c42351f1eade8678b58b5b86b68628f550d997a41166683a8ee0752246295e0349e5284cd0d391662a3e04695ea39ea17ace08315d78c334f51bf18b3a6cf95e08b2c4e751c18a3343926a089334628448c505699a31605604af045962738a384d5475acf559d7b))))
(br 87
(pk 7 9 0x7aad61ba1ce42d871bc2b4264dd0ad0893746f1ac23a2345ad0b384bf08108d046902858c61472342b68585ca3e409560a38a3b3ea691a21614d2340b614235aae85a3e4099e6684c80ca99ea38de6e91208929a6681bc51d1f33cdd234b1)
(br 47
(br 207
(pk 7 12 0xcf0f52ac29211e22c6933c59c22c32c8d634ab3342fc2b4e11ea9a855859d3d2342d411f4748d2b4e10ce82488b2c50b1170ce98f116b3a16558c8845a1610b59d8f0ce8b12161162ea55b36b3a3e06963423ec6b32ab99e668ba16208b42c42c5c9561420ab96766d1f23c284374508336b3a3e32a9a4599e6690217223c47d1d01d54d2e4f5059c6923c1d489058ad614d2e4f516f08f146b3a3e3284188108142ca1334db)
(pk 7 9 0x1ba55ad61bf2ac0a12accd42c39c19a8ba3e066a2e8f8e774d8759c33c474e10468a342c102d899e66aae30e09e8479b6c78ef64d5b067a1639c2c47a8dfa3e9882c4e71d3396c787387391e2164c4ab47d8759c08133429cb142c1bc568b139c0c61aca704099a47829c478ba11d23ccd2b4cf55db3))
(pk 6 8 0xe708136c2ac36c1ea6d9464085f91a1ea33c0810de628ba6d91e5c84682ce519022ba67a3e15622468c2ae518cf47c815d4cd))))))
(br 96
(br 102
(br 88
(pk 4 6 0x1121864584599e04594e678db1dc42ccb)
(pk 7 12 0xa70b332c2242cc8d52430e18ae68da0678fe348ce8cb2344528429c30c6795a06908766c8b0650891b422409e4599e349860ae8da349b6508538224690ab2354908d32c07f2ac6d1813bc0fe559b650886d181a4a10690478d2e095a0692849e8678c3030c224cf28469704ad0d42845c419e30d5752430c574cf0e4050aca6d9560a122cc3045942524cf704690458cf28434445956468cac681748b0770ad03488a5082849d12c8b30cdd))
(br 142
(pk 7 11 0x478679321561bc30c7506f1a430c58916568315570db2e49d032cb10e72928989a1ce5258506356339c2c4cb4f411ed183593d1bc5895a15a0d2344dc91339c5898a4683468995a2262c4c5077023557634b34f4b50b10e930cdd)
(br 110
(pk 6 9 0x112285590994f404689e509763b81bcb111a13a4f42b22deb3aca4684e83591a0692748755ca106b0748358925895a09aace3a44928404f284bb45c7722cc3)
(br 98
(pk 7 11 0x39c1426d82ed6739c77073932284cf0509b61162c6162ab90e73807f6ccada6a2ae398ae90e7391a06936c7399e8981dc99043a6a5085949900511d46d23d35284db0988da0b30c44c8de03a8da508ae8ae8d24e856d132353539cb9)
(pk 7 9 0x589b616236656c8d1a41a41ce8991a0db55c512e40bb1a48f0249ce4581c82ec39c8f1dc6928408b1dcb1234c30c305c8c359455c30c39d8159d8d1b4171634b92cc1dc33c10eb39ce8985081b4a13e4132508ad1dcc308999e1326181b4cf04c8da6194208d3e4cb04797559c0ea479d20d3b66b385b46d55c8739cb94d4b5)))))
(br 90
(br 192
(br 89
(pk 5 6 0x2260d8398ee73823c7111231a1465789aa264c99e0991127a89e8891ccab)
(br 124
(pk 7 13 0x3d4c309d2c430c10e329621b4a1167072186346669ea44aea06d15614214630e15e08a50b76e0912619ba748b785b43b81356a47730ca11b55704b0b69b355cb5a2e0448d61463695e6197e1356a4172d48da10e0b6b668b87043b962b595e1121dc2d6578777041dc16b6a4b68ee36b92619ba31a10e11716445c6789651caf0b6833ca395e1dcb112cc3375c5030c771352c5a90374c32c5c16c56714702bdc151cc33a499)
(pk 6 7 0x6e9b1061942ba83624495e061a7a5799e4c859cdd0e16c419e30ca15d41ac8e8e70644dd6c4366ab91312cc326477)))
(br 204
(br 36
(br 116
(pk 4 6 0x14636855cc3030d65374af224f9)
(br 216
(pk 7 9 0x3442ae1677056b30c7386ea0535a2c63c626b02aaec8aca4089e851c870899ba18637565204b11c40b38de589f20359627c90e1cd322ab98627a1ce8983590e1e115a6e95e19155c7058730d6502c61ce30d577048164439d3d3d499)
(pk 7 12 0x27a33633ec78b6867b6623ebdb4eb38e598f11f64c1bc30cdd69d630898cd52444c44c61d67705655ac224618449560e12cc8d039d8756c19e30ccd0d6986c38c3ac61ce0d9986f1b3e5956769c2261ba66a921e570433d130509bab3acab583350b0bf19a37ef18284bf19ab59861ea2bc8f815ca116706b42c42c5d47ccd33c73aae40859d57077055c8face3b9ba8b8b1815759c7730c4f4f520c8f99e13d3d4e716516559cf9265d9)))
(br 12
(br 88
(pk 5 8 0x58ca718730c13a1864c9ba0b3b626e821d0b29c8155c10b1863b9028f86281b47129ce7)
(pk 7 10 0xad91f0439c232261aae18f56c50d7b00ee61a26adb0e19e2ea574870c50e92eaad84c881644c355d650c3ab630eb58cf90e0cd2043a46789a89aba6cf90e13219a5d48130d57524102678c315b44c2b6102ab99e519ea0b5aae7a83d4204ad23c2ae618f528db90cf09930c33c0e661cbd93261aca19e0a3204c33d4dd10b0e710b1ce39b6607090285ac60cd1a710b58ca3204c347d67))
(pk 7 12 0xb383d5ad2043d459ce11744f5b11c418615730c89043a6a589f274889831e6e99e1652bd3d59c1ac2ae11359567264c318a3847708999e0710569ea4c91e234e72cc384589a21650c333e7a93211228575005a3b98604530ca12640a71421090e225752c415604c8da508225c1594c3374e93e401)))
(br 216
(br 24
(pk 6 9 0x13a0ab16530cdd224f905795630c3d49e91a1ea1669e9c20bf47c23e2ae47c55dcd28cc337411adc8658679ea6e46f0bf47dad20471)
(br 36
(br 54
(pk 7 11 0x448b10b10579626e8e20f959c42d6302658f58c13d3848f10eb39ce051b0eb38d6ac68f837ab3b222f233cf955c3e4156439621863e41f2439620b14d47755c23ce77c44d039c8127ae082bc8105790261b5a19107c8772bdcb1021c1644c3374990a1b5a10242c3b8899cee0830eada269a8578186e095e5f84099a0ee56d1366c336d98deade039dc163db361d672b565)
(pk 7 10 0x16247df10813d42bc8f9650ad95e47c3e4f5015ae0b36b3acadeade18644c1021ea4cb1eb38b3858a261c131eb3b66b2b0e33e15eb1858ce72cc10ec79f22d60c347c234479cec388f85793523ecface0cf1ce10285b1e1028fac6f88c387c8c313d39d63067b1e18611f19ec7ac6e0ace7a8b5842c5688163d630bcac609e95e73819b7bdc16b4c356c08d7051359d875944f))
(pk 7 10 0x47c4d462d5d55c7a863d5b07bcc356d871355bc5d4705911430e9322e0986abaca1f20d99864caca19e0a3204c33d4132618568678d49864caca0ad204e74d422440839d851c4224ad6e41b44e8668449863a87383b9864c842ccd066a161ea6194640a3eb380d4aca6193218a08f986274dd1c4811dc55c4c89d39cb1)))
(br 228
(pk 7 12 0x28cc3204dd04e8a13e4e9008155cc3374a10bf07c95e2d6619baa485ac169863e4f50a49f22264f4e7013559d57374771493e42ae6e8146ab9ba7a8374bf5248130dd90e0b9a3441426e9021ea0c33749a8d113514236aaeec8408cd08f9027aae203791e7087a9320dd30c56c33c6d0c3374cd22640a92568274f93a449)
(pk 7 11 0x59ce70bc9f24380de4699e39cf51652923e46a43d591204c31495ac28e618524322619426e8daab83d4cf11339cd48b7867c33c81315a96b42ae595170e73d5917644f456c5956f6b456cab84093d5add902eace1a202de61b4e8fb824099abc833439d6763cb282266787a9862ca36ade0f57056369c39a368d11671bf7041ce1351a2b3b7ed9af6ecaaec895a1793e4e9)))))
(br 102
(br 192
(br 80
(br 88
(pk 6 7 0x2ea1b621c2b433c5d22cc502e8ba8cab886796b332195496542eaa4842c534db1fc30c2b44b0cf1748b70445)
(pk 7 10 0xc301b44b0b24588719433c0b2629b611610e6d81cc59cb790e45a16558ba116175314db08b1c107f0b2329b615d22d0b2ac0895d4651651b447c292bdc0aae8ba8a48ca37447c22d8d2161c86e856adee088a678ae80e5751cd164651cd14d0268db47c8f1b4c50ceaf604b22ccf0871161c81166eace0ce22c2486d5bc595877044530c69))
(pk 7 11 0x2b41466d87a87a90e4e83a88b2b4b90350f92e45d41d4a718a4381a85682b46d0c31d5571dc0c370475061b8222a3e459620f53e41b658851986c389e87c86aca81d4ad5748909d07713a11f15a368a68d24596205193a619126e836c8f0708d24e82c82c94602e8b24e90e33c0ea459565c86d86595618a1573e54d21cb1047cc328c5785b4f91c15754d09ebbaba867851ca330c6454d1dd5d5b122465))
(br 204
(br 36
(br 116
(pk 5 9 0x15e0579f251986448678e128410b059de319cc3374a101aca130c16517ca133cad0cf31481)
(br 206
(br 34
(pk 6 10 0x8f86587727430c8d2040eead8cb05583b98646836621d0b2ac2ae418e0ace619026e94219e2740db1b4a107703f8be2ae35819e2f9566e94240830d5721dc10858c328405f2aca13740d4f9234b1)
(pk 7 9 0x1ba36986469420a336c2160ee618da469620cf284468dd0234af30c47ccf1ba0a90233e21643850843962368186b590e19610e68962448588a39960c328e58af24686a0f91971677048130c08d0ad28cdd0dd5ac8133c1422e83e4224c30f48136cf5))
(pk 6 10 0x508328a11fcab0558ca04b1b4a1112588ab88f91e19e2b616747dd90ab0ada3eec8bee09420caa3e2c4a131407a63dc11631b155c2844533c08a8f855c58dd947c3d0e08ab5acdd30cf5204ad)))
(pk 7 10 0x1165585984684686a589f20ab0e1234a1031e3698a8588591a588b21120ab33c194e128433c30cdd019cc3375c10c3028d1f30caf061a3e30e15e0da61a3ecd9423286798a409d20592741942e91215628c19e314115676745d0858c31dc7a8458cf0619463b86e88e877195491eacd95a4086782295a2161025685155c0fe4e885856986204c505d04b0f41ba2c93a0c315c890d51f2c419))
(br 216
(br 36
(br 70
(pk 6 8 0xdd0409baab82ac6e9027a829d57051c353e4cb0538b21651b4c52bc0ab204f5030c8f2256568c3e4314813759d)
(pk 7 11 0xc514e2b4658408db0890812b4c33d43d459036c8f1a41a49d07a9f244b1a06891e3486893a0a330c689120619ea51836c6189e4e858c594db19b30cf52b48147c1a28f8cb0ad20406a5390e15e15e519125886d85581ccdb1a48f0690f93449d023e3a9460ea579864486d887112588ca1121a22ca2742c42bc4e986449f22580965588f8418966193a15a30ca3204dd))
(br 24
(pk 7 10 0xcf1946290210215e075065205c107511f205a530ca32242045593a0cb1eab5865857a861ba2c4f6b661b363c42ccb068b668fc0ab3859d9f0674b13e42cecf8e6d9aae3a65ac162a1847d0b1c2d9acec3831e58b82186040b92e09626288f9ea0c32241a4b10a3204dd58d4d)
(pk 7 12 0x6e96716256858818656902112204b13742241a2314350a32b4b106193a09d704ad3746955c102ee82b48106919e16f28cc3225a3008a56902678409866e9ea1d2172216588569c2047879c69224ad36dc11b41a41126d9626883d54d036c619eae095a408568c31561a25882280ab1864588ae095a409ba3362ce14e44b660890b295a4099e0d21464481a4ad204c301b4594a3204ad36dc11951f)))
(br 228
(br 36
(pk 7 10 0x1495ac3e44099506908b946ce9a2b385888102049d15a559a215a2c47c8618cf205955ec32a4088b9a211728ce68da0f9374ad91f16b524e90f491f1a91a934ebdb2ab38705950c5382e6ab6ceade0a133c284c3030cc51f2caa9a1621b66886788b98637428c509624095ab18524690d11864e874870a9250881069142102b68c53748043148129a06290257821d437359d2c605)
(pk 6 8 0x1428b8408a10d698ae6c0a0b920431e6e86788f986b18f96542b68fabaa6847c629021564e823e558ba23e40819b6451f204c3284e9))
(br 206
(pk 7 12 0x3e5495ac1a2d485091f5e56701425591f45d67035a7fc6b51f36cc369c2f2408db63d5b0558409861bb30c30da91b4dd5ad8715b0ad967644b10c305190267859da967c59433c85ab6c79ba0cf08d42d5b1b33c6b3a3ebd869c71dc170c3ce6199f37466c78dbb1ad11f69cf1b86b386e9911bb16b5eda959470c6b5c103ba0170c102678b5986e688e19b7ecaf56d6f)
(pk 7 13 0x63c63c23e40a2edd88f859ccf70c2241652851f205170b18da2de408b1b82c7bda14214904520c479423686e85bdc147c1a430e6dab6a4986216224b10a1061af62cab7812c2f8678fe50bdae082ca518b79b616f47cc3704f50162bcb825098a40b4e0a19ba34e0c35bda3705495ac284186b795b0384205e566c30d877056b5242c667828ccf04194228cc369d1f3a42b658dc11670f93740c5204cf2c4af17b1a23e4f50c79020db2c4d147d4d))))))
(br 192
(br 110
(pk 6 12 0x378a142c17e09217e25b2a09215b2aedf9a719b19567d4747c29a9a83506d0d2229425882fd5705faaeca89e8a33d46544d4a347c9922cc308b84495657843820c9959c284b130cf9)
(pk 7 10 0xb105895a8e88f83685790e6198a175059d8d264db2e45ac9e8399751753e4b930cf50479b61321c155cb11a31c127aab9c28e8d884d450cb39f24c87caea5c9ea0d20d273822d4d30c1d22c82c839a6a6182e8399860b2739b64c98a3282ea7c9ea29a1355d4691ce0a31b45348707322cc3314a1))
(br 204
(br 110
(pk 7 11 0x87087284124cb42c07727a2246b26451ce90aa3d4f9055d3d234162ab8f505181f97e4c86c4710388378922395a19b55d472c51f22c2ce285571ea7c8167146216ce89250aae366336ab9630248732b4b11a510609615715b69c3520c3621a8e21897e2b61bc55d4728d1f204c3)
(pk 7 13 0x1571b618f2ae2aecf916588057ad6a4871194b101325786d9622a846bca26818839c99524650b115e0588aaa48ca569a230a1625683a58515a1a86d8e90e90e90ad2c57955c1c458ac6329c28e828cdb057902166469ce1861b11246155939c058cab87a4095a0de519866d9c27a84388fa3a05789240836c438ee4c861559234e708f19d04589250804911c3997e8fb2a047c8b124bf234810439b62347384087347c9930cc5))
(br 216
(br 24
(pk 6 10 0x7085c81a8b92c42e4382ab962329d20e713d384713d436c6188107ab5a39c8d31432c11245caf2ac2242254d0102e08e25f8224f92bd5709e8d67a85880d4713222c4734a32051f30cdd)
(br 36
(pk 7 11 0xb13841f234a3a0c3264c5061a6a38439cd13d40b1194e10e10e130a1c2345cd7542c4e093d55d1d0e70cb051902619c27a830c993143d032d3d0f93d4e118a4687a8b3a2e08111c65a1622e1171b43e46955c116899ea037962458519022251f30cdd)
(pk 7 10 0x66c15a348186629ea4ca6a0e10ae8d28e9b61c21320b959c7336ce70a3062946458628569c26d9868f816270a6a07095a9a9ce0b138405f91661932628b784c8deb9aab87082050b2c5634751f0e718b30cb18408ba9ce1029aace18628c3145c8ad36d9b3d43d01bc408eee082598606147111cb1102039b92b3a2e8f84f4c33d4dd)))
(br 228
(br 36
(br 202
(pk 6 9 0x1ce322675570c30c336dd938439c568e11493a51d0e715e09922c1ac459026198a2ae1f2578408204c8aae524991912c632220557534322e68408af8159d30cdd)
(br 158
(pk 3 4 0x39ac69c20993e4dd)
(br 81
(pk 6 9 0x33a7c9ba2ae8ea8e23a85868856a3a18662a2e047c102c8aae619baa38a18c545c1c22c674a3a18a3e455c5bda730cf536dcd)
(pk 7 10 0x3a468853474aae1d2b7b9a0e145c5acd29320e96f5cd08122e16b674d10579860d28b932bd83d5bf19d63c18644d1716b35221cf195ecdadef0862d570ad18a1866ea2e18f62c30c30cdd53455c47ce73a5cd58c36c588628b12641b6ab82c4db0b6b5a73ac6e685883d4db0dd45c990e101d240b1eb19ce0f544c5bc3148e8b163d6336dcd70477))))
(pk 6 10 0xaf059c8f9023e5a930cdd0f56741a42e4db13523e142409860aba165882848b0a30b11468f902619baa6857435058a92328c50ab374e9))
(br 86
(pk 7 10 0xdd08108136cc508108139cf509a9025782cc7f11626a1ce7a9022b20e71548b2c4e106d05f95e4086d83d4db0a13748120c5ecb78284408be5888f97e4586d8b101ac2c435284dd18a1629a902ca826a349c2162458891351ba3d48128cc3)
(pk 7 11 0xca1ce7a8898349ce1021574d440af66198a1491673e452559040aaec89866e8e68739a22ae3d456c2b69aa2673830eadb5a15b09928d351351ad205a15ecc3314292618f90ab850a6a16f47c73557204c3644142618d985088f8a1204c3644b13759d07c95e034ae094240aae0d2b8240a3e6189a8af05ed570bdaaeac9021135ed3530cc55340ca588859ba314e9))))))))))
(br 195
(br 115
(br 109
(br 80
(pk 6 9 0x30c910c330459cad8a70cb8e6598ae823eae8ea489726a8b296307323c1dc58c58c575651fca709a91f1cc8f2e414d0e68f91e6198a04cb3242853847aa626a2742ecad1dcc509d0c353430c2eac0a7ad99652e4f5)
(pk 7 10 0x1792b61aa07f06a9065d932275631cc0eab182ca4c9727a84c853829d63265930a909129c7531426a4886089a922b28156a69227a80e65d829a3aaca539221222a42446195a4798adc8ca15a4742b4f50a9af20ea54d810d56649d0b3a6a2a658c5d456b667a81dcbb06154d67c1b4ad2e4d52441222c616705d594914d4e92b40ab1fc30c1755b5b359d1f2e4f519591))
(br 154
(pk 7 12 0x4889d0458af274a102bd5b1e159c10257b624698a11659c0e9a62c8aae3222161725db5ab38244b90ab3859f17c10255805f124c1234509166195a1a207f2849d05798a08d55ca75b4b50b50a99623840b932a5d859cb2976574652448115e0a10772a6489166195a74805ab82d685ab36d88ee856b663fb7e42c16a40840b3605c9028595e08f2d4c356d13)
(br 199
(br 64
(pk 5 8 0x578568568c88c9a3e5dac617657a3a15e58856856b9a21658dcf0ad8a72d405d654ad091234c56e513)
(pk 7 12 0x2d46b2c60cd95aada261b355c2e51f2cc18a18a54a1627a3595e022cb115db32ce2a613d22c23c3a42f253962dfb76ab87089e85895a2e4d50bb3d5670b6822cb15e5b30b10ab5ed5b08f15670c3d423d576cd6767c5f09105c9b92caaba7a02848b354a717258ac619b56c1cb15d572cc182c6858b322da18a5695230a08b3150b58ca744c5d))
(pk 6 10 0x2e26e42bc3a4ba922b28b885d56718b735656b4ad0b12cab686fc245b9594ab9ea32255c15a15a429d2b2a3a3220d99727aaa644da1))))
(br 97
(br 181
(pk 6 9 0x2843349d20c5b41dce913a33489027449334058b325096a3b9020b123425856867d672842b412ca109d2fc3f1810812b42c466850a7a4e8ae0588d24e8deab84f46b0ad3a41d21ac2706b06b2b4492c42b4cd1dc8b)
(pk 7 10 0x1f23040926681325aaca14d45c13a3791759d1f09914d274322b284cae2d881325aae215a26565665576cc8116704c8eeb28ad8d98b284eb6637ace8f826413adf902c882848b056916378772c4304e955c0eeb382c5675bd5301dc9964432a1b159d4d1824680f6b6236ace1d80d22356722cc11dcb145d35))
(pk 7 11 0x3d43a5652ce1672058b0c11620892bc10a579d2286669f2b589e85f95e3342641323581ac992fcaf0bb0358de57a266a8292cfad617689815a459420a691a2f9026681548d043072d8f5bc4904c96a44847db52346f2bcb145c3a414e22d6b23e588274bb15714245827469045b025096289822c4b1632da0ce8ee258a15aca70ce94233e458a986cc595532845f204ab3350b)))
(br 90
(pk 7 12 0x59d6d15744cf50870bb1dc244428428e958c58caba26598a91751322c68e84f42cc9d58dcb0579a211a15e4c9663586888986b23c2bc0d644d576fc152de96359cb32b46f0baac62da2ce35a30ab690a06b55c6f44cf52058f0b10c31572cd3d51c0d5615671670c354c2cec291ac68605670c0acebd8ab8a998102e922baacec695a14e1b45685caea1722ccd55b535)
(br 106
(pk 7 9 0x15ea39664c8a10b913d284310b1044c8d264b30b8a7a0732cc8d284490db00d22f9165096227a474362a3b0a30a03595ec294218857857af215e11abcba6249664e8c288991a1570b126ab38da568a10ac8ad2ec0de1b430aa9a6a569624585d46156329c2b4bb0c6ace5d458cb3b0a5c8a136c91)
(br 122
(pk 7 12 0xcb061af2508508c28cc9024eab21529e863d6328e08f8ea36819f47c5d1b49ab666d81b45b579604234a3b620b3a265995e4284d459c8144c0aa5b467d351741745b5ad26ad9837935594db24410a5351f06da9a0ea4e9421b14f429ac7856b668991a549721c92742e423e5c8da0ea4e8ca0cf9724385c8358812cd13234d1)
(br 86
(pk 7 11 0x38213a2157b0e790b63c22c910458d89d563ce92156319f1622bc0bd8d6df95b59d1315b1810cf2456715b055922156c0ace50829c509160c9916b3874c8b55c2ac55c50916cf8be1166196270831eacaf61b155d8d11315e22c15ecc942ce8c986356719d1b502967422d8d59d9f5e40a6b2ab3b3e32aab8abacaba8ac876d676342bd4d0a6ab62ea186c699d3aab3af233a535955ec913a535)
(pk 4 7 0x1a2bd83455903a5b1614ba8c28d897567dd563d63)))))))))
(br 115
(br 122
(pk 6 9 0x6f14e6d85d850b224381bcdb029db35ec344ad95ea38a385ed474f44449890e05f29c14ec593121cdb2a5690b6b66081037b66c39662ca56c5b5472bc176d990eb38538870a38996ccb34f4b5)
(br 142
(br 90
(pk 5 8 0x5c58f05385390edf80af1adb30645b35ec57d8b51c752cd3d)
(br 96
(pk 7 10 0x15706f62c0ee5d8ac94eb18468b4b1603798a458f2059aca469d21561bcdb244132598b494e0772641e4a731429c4f41d4835a44f44686dad23546d0ae95923436d692449d1cc0e6538c7ac61162d25d4a719201ac538bac585a4a768c315cd22d5957c87)
(pk 7 10 0xb18b198a2e4a39d20d51e43556915f2ad590c994762cb19b61b611a18aa08af95661c910d50a715ec3aae1b60b30b191662ab20b3354629b6348116599aa55ad24e8c98989720c921421cc55a41d53d0439a2324324ad5d4a9)))
(pk 7 11 0x2d22ba0532846256958cb905382f8a721ce106cc991b358cb9051c536cc29cab384b34f4166708708214b48d9ac65c8e12d414eb48428b4829d8b2c659ae25c9829e828416956491050ab24294e438e10c59c214238457ab20631c251d8b4f4b308f92216628421cab0a12622c6b2829d634dc912e4db574d5)))
(br 109
(br 180
(br 122
(pk 6 9 0x2245d5312cc2ca538f90a770c3e4a928e0c5a3a8f85b447d651b4cd070a3a5495a3a88e85486a8cd29a474857940ae28c142b58669b357ca73bc2ce09d4746966c050b92cd90a53a8e5c87c89d2ec87)
(br 142
(pk 7 11 0xca668b895d3541225898a384304628244b133565043b7e1631226095a1c70478bed9ad614e20432ec795ab199a336029ccd5748707046915d3848778d8b0a70b30f92742b43791e39b66053b2e32e6695ab1aae42856423d5762d1f)
(pk 7 14 0x23eb38b194213a0ab574911311315942ac10a1d53d284c12e4d50b6b1a3c674c5ad5762c31e5385990b0314912cc18b36ad99632445948729c3f4442c6b28d50b1314a10a71e32d655859c6456b56463cc3adad98858859021f259ce11b50d511f6459d0d52ad5962cb190aa687c86e56d2c66a865d8131e58d650588558b12156513109890e328ae851c5955c73354a14f4cd)))
(br 160
(pk 4 5 0x47411f4c4d50b190a14762d1f4755d)
(br 175
(pk 7 10 0x2ba888aea626a8f513d1630b199a19a1aa98a7a888539eaba86a8214d54455d70c59444450982058ac6888d516d15d58d650b194e0509563583596b08515d284b929c87244cd038e539de669eac685742ba2c6b29825c9aa1913e4f50568c3a7a51c8f06b0c612c594bcac60636346cc6744c5b34f5b921ca733557)
(pk 6 9 0x2ba16629dc30b197629d570abac6eb8ae055d1d047aae634cd6cc7303548e8f56cd8d2bac5b7e3166cc4747aac61ea3162b6d9ad618d594594f51911ea32aa4a3ab19220594cd3d56328da7))))
(br 133
(br 180
(br 142
(pk 6 8 0xae85ab7e1950ab5d45d0b5324cd0558c4aaed98988bf1aa18a4c4b158c8b0c296223e708314b11c24585a82c4c5565bf15738a374628644bf1922ad650bf0ab2e23282c4cb6757533481)
(pk 7 13 0xbe4085aaba6e86a86a9720b155ce11110b5b22b285882daba962688f921460458d113143141626888898a4388f96511115e58811a889a2558d6da8b58acb16ae845828cd15d447cac956384813354d02ad653342b24c5b3050a62b19aa0c93341c24387093158cb52a455c2ae6aada0cd1ad633e53d))
(br 160
(pk 4 6 0xc90658c958cb54743743a43251f4755d)
(br 175
(br 177
(pk 7 10 0x8e84c575334b1111111334d503554d33411135491574690b923a27a4744f4b92d41425f86949ead62d60dd695570ae9aac68da19216b2c58d2d4a733571048a7a1311f26a9720a12fc324284d529ccd0324a93342ae428315573548b474c1)
(pk 7 9 0x17b14e9889e86f0cd1314f4a770c384302b5a3a199444cd16d23a5a83555d1971590d516a98b469e84c4559961c2524386c499b55d6b475c721c1595358104753d0e1182ac86a8a10399a24299a538708574754748f55c19a9e86a86a9c20a70a72acb53355d4458b))
(pk 4 6 0x27a6082d4a7111022d7b6cc5f2accd))))
(br 85
(br 175
(pk 7 11 0xd50669aa53416a5c8e108d1aa66a7a8882cd111960599c26a8a4a3a3c81b322cd52cc4f5c70dd32cb10508284444b365ccd6cc3549e8b619a1f26e86685c9de9eb8e2b86a93d1961ba2621aa7ca7ae394e398658cd0988988b65381165399a70898859d8b575b13541c26691d0aca3a05922ccd2141423165391623a779aac686e88887c99623a10298aca668ac91108b594d55a432c4f4e113d4c408129cb290a32d1d2d487)
(br 163
(pk 6 10 0x2ea8eaba27a131444870dd0a13340a1214cd5d4344b50a1354af13d02853d5bc47432ccd15927a50b8e43b4631e3029e85d4cd4442d4354a10428d53348eb3a1aa5d46053d59caf6cd69)
(pk 7 11 0x5942bd494742ce16a74abaa08524b53ae23a23a444b50cd15d08b334d523ac6b7e9b818f29d4d3342842d5814f471c34633a6aa7aaea6222231e6fc9e90a19a6e8ae83345737e75c730615b35945751122c2c45bc8717204e9424395e779aaac8ce8439961591c422c870cd68c30edf9596cd6547569)))
(br 180
(pk 7 11 0x27a08b3559d5bc3346283151d1ea19627a0f55b59d5bde376c6368c3340d5305314f56b0abb2259c4c45bd1d6743d55b1d30f52b2159354708d2a68ac8c533a0cb67579475db0cd1595742c4628ac8ba99a98a3ae3b361c215e6042da6a8c09c23499a19a1aa988c486aab2152989421675b4ac95e9e859d6d0f94f422c28412caf334d53d5b3)
(pk 7 10 0x23a1c2ae8355750e15744f41c768cd55743365acd55d423a6a85acd5574131355115d4bf70c2dad18c097566c4f4b68b68a6ba6c086aabac581f2a6b020cd2c44c474c8b355756cd5707c87c982c582ea8e982cd868d6d1823862223d58b5c56b0e10b14f5b32d55f)))))))))))))
(vacT 105))))))))
(vacT 131))))
end OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1

open OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro c hl hr h0 hc hne hav
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst F
  exact useF (by decide) cube hq hl (hl.trans hr.symm) h0 hne (not_goal hav)

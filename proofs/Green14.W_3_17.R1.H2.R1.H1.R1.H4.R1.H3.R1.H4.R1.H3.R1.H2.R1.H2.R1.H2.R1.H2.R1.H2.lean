import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
/-! Kernel-checked branching certificate. The lane-parallel unit propagation checker on `Nat` bitmasks and its
soundness proof are adapted from the merged `Green14.W_3_15` certificates by Michael Siebert, to 279 cells and
17 blue terms. The reflection step (`foldM`) reverses every lane, so the equal pairs around cell 139 fold. -/

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2

variable {e : Nat}

/-- Colourings (true = red) whose cells in `[e, 278 - e]` agree with their mirrors. -/
def Sym (e N : Nat) (c : Nat → Bool) : Prop :=
  N = 279 ∧ ∀ x, e ≤ x → x < 279 - e → c x = c (278 - x)
def Goal (e N : Nat) (c : Nat → Bool) : Prop :=
  (∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 16) * d < N ∧
    ∀ t : Fin 17, t.val ≤ (if b then 2 else 16) → c (a + t.val * d) = b) ∨ ¬ Sym e N c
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
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : 2 * d ≤ 281)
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
        exfalso; apply hn; left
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
        exfalso; apply hn; left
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
      exfalso; apply hn; left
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
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : d ≤ 17) :
    Need N c j d 17 (shR1 (tiles g (low N)) (16 * d) (tiles g (low N))) := by
  intro x hx h
  obtain ⟨hx1, _⟩ := shR1_at hN hj hx (by omega) (masked_M N g hN) h
  refine ⟨hx1, ?_⟩
  by_contra hno
  push Not at hno
  apply hn; left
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
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : d ≤ 17)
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
/-- Exchange the bit blocks of length `k` selected by the pattern `p` in each lane. -/
def swp (P k m : Nat) : Nat :=
  Nat.lor (Nat.shiftLeft (Nat.land m P) k) (Nat.land (Nat.shiftRight m k) P)
def SwpOk (p k : Nat) : Prop :=
  p < 2 ^ 512 ∧ k ≤ 256 ∧ ∀ y, y < 512 → p.testBit y = true →
    y + k < 560 ∧ y ^^^ k = y + k ∧ (y + k) ^^^ k = y
instance (p k : Nat) : Decidable (SwpOk p k) := by unfold SwpOk; infer_instance
lemma swp_at {g p k m j x : Nat} (hp : SwpOk p k) (hj : j < 2 ^ g) (hx : x < 512)
    (h : AtBit j (swp (tiles g p) k m) x) : AtBit j m (x ^^^ k) := by
  obtain ⟨hlt, hk, hq⟩ := hp
  have hp560 : p < 2 ^ 560 := lt_trans hlt (Nat.pow_lt_pow_right (by decide) (by decide))
  have hsmall : ∀ y, Bit p y → y < 512 := fun y hy => by
    by_contra hge
    have hz := Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt
      (Nat.pow_le_pow_right (by decide) (by omega : 512 ≤ y)))
    rw [Bit, hz] at hy
    exact Bool.noConfusion hy
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨hle, hb⟩ := bit_up.mp h1
    obtain ⟨hm, ht⟩ := bit_and.mp hb
    by_cases hkx : k ≤ x
    · rw [show 560 * j + x - k = 560 * j + (x - k) by omega] at hm ht
      have hpx := (tile_bit g hp560 hj (by omega)).mp ht
      have he := (hq (x - k) (by omega) hpx).2.2
      rw [Nat.sub_add_cancel hkx] at he
      rw [he]
      exact hm
    · cases j with
      | zero => omega
      | succ j' =>
        rw [show 560 * (j' + 1) + x - k = 560 * j' + (560 + x - k) by omega] at ht
        have hpx := (tile_bit g hp560 (by omega) (by omega)).mp ht
        have := (hq _ (hsmall _ hpx) hpx).1
        omega
  · obtain ⟨hm, ht⟩ := bit_and.mp h2
    have hpx := (tile_bit g hp560 hj (by omega)).mp ht
    rw [(hq x hx hpx).2.1]
    simpa [AtBit, Nat.add_assoc] using bit_down.mp hm
def pat256 : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
lemma pat256_ok : SwpOk pat256 256 := by decide +kernel
def pat128 : Nat := 0xffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff
lemma pat128_ok : SwpOk pat128 128 := by decide +kernel
def pat64 : Nat := 0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff
lemma pat64_ok : SwpOk pat64 64 := by decide +kernel
def pat32 : Nat := 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff
lemma pat32_ok : SwpOk pat32 32 := by decide +kernel
def pat16 : Nat := 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff
lemma pat16_ok : SwpOk pat16 16 := by decide +kernel
def pat8 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff
lemma pat8_ok : SwpOk pat8 8 := by decide +kernel
def pat4 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
lemma pat4_ok : SwpOk pat4 4 := by decide +kernel
def pat2 : Nat := 0x33333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333
lemma pat2_ok : SwpOk pat2 2 := by decide +kernel
def pat1 : Nat := 0x55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555
lemma pat1_ok : SwpOk pat1 1 := by decide +kernel
/-- Reverse the low 512 bits of each lane. -/
def rev (g m : Nat) : Nat :=
  (swp (tiles g pat1) 1
  (swp (tiles g pat2) 2
  (swp (tiles g pat4) 4
  (swp (tiles g pat8) 8
  (swp (tiles g pat16) 16
  (swp (tiles g pat32) 32
  (swp (tiles g pat64) 64
  (swp (tiles g pat128) 128
  (swp (tiles g pat256) 256
  m)))))))))
lemma xor_all : ∀ x, x < 512 → (((((((((x ^^^ 1) ^^^ 2) ^^^ 4) ^^^ 8) ^^^ 16) ^^^ 32) ^^^ 64) ^^^ 128) ^^^ 256) = 511 - x := by
  decide +kernel
lemma xor512 {x k : Nat} (hx : x < 512) (hk : k < 512) : x ^^^ k < 512 :=
  Nat.xor_lt_two_pow (n := 9) hx hk
lemma rev_at {g m j x : Nat} (hj : j < 2 ^ g) (hx : x < 512) (h : AtBit j (rev g m) x) :
    AtBit j m (511 - x) := by
  unfold rev at h
  have h0 := swp_at pat1_ok hj hx h
  have b0 := xor512 hx (by decide : 1 < 512)
  have h1 := swp_at pat2_ok hj b0 h0
  have b1 := xor512 b0 (by decide : 2 < 512)
  have h2 := swp_at pat4_ok hj b1 h1
  have b2 := xor512 b1 (by decide : 4 < 512)
  have h3 := swp_at pat8_ok hj b2 h2
  have b3 := xor512 b2 (by decide : 8 < 512)
  have h4 := swp_at pat16_ok hj b3 h3
  have b4 := xor512 b3 (by decide : 16 < 512)
  have h5 := swp_at pat32_ok hj b4 h4
  have b5 := xor512 b4 (by decide : 32 < 512)
  have h6 := swp_at pat64_ok hj b5 h5
  have b6 := xor512 b5 (by decide : 64 < 512)
  have h7 := swp_at pat128_ok hj b6 h6
  have b7 := xor512 b6 (by decide : 128 < 512)
  have h8 := swp_at pat256_ok hj b7 h7
  have b8 := xor512 b7 (by decide : 256 < 512)
  rwa [xor_all x hx] at h8
/-- The cells in `[e, 278 - e]`. -/
def maskE (e : Nat) : Nat :=
  Nat.land (Nat.shiftLeft (low (279 - 2 * e)) e) (low 279)
lemma maskE_lt : maskE e < 2 ^ 560 :=
  lt_of_le_of_lt Nat.and_le_right (low_lt_512 (by decide))
lemma maskE_bit {x : Nat} (h : Bit (maskE e) x) : e ≤ x ∧ x < 279 - e := by
  obtain ⟨h1, _⟩ := bit_and.mp h
  obtain ⟨h2, h3⟩ := bit_up.mp h1
  have h4 := bit_low.mp h3
  omega
/-- Add the mirror images of all marked cells selected by `F`. -/
def foldM (g F m : Nat) : Nat :=
  Nat.lor m (Nat.land (Nat.shiftRight (rev g m) 233) F)
lemma foldM_fact {N g j m : Nat} {c : Nat → Bool} {v : Bool} (hj : j < 2 ^ g)
    (hs : Sym e N c) (hf : Fact N c v j m) :
    Fact N c v j (foldM g (tiles g (maskE e)) m) := by
  obtain ⟨rfl, hs⟩ := hs
  intro x hx h
  rcases bit_or.mp h with h | h
  · exact hf x hx h
  · obtain ⟨hr, hF⟩ := bit_and.mp h
    have hr' : AtBit j (rev g m) (x + 233) := by
      simpa [AtBit, Nat.add_assoc] using bit_down.mp hr
    have h1 := rev_at hj (by omega) hr'
    rw [show 511 - (x + 233) = 278 - x by omega] at h1
    have hc := hf (278 - x) (by omega) h1
    obtain ⟨h2, h3⟩ := maskE_bit ((tile_bit g maskE_lt hj (by omega)).mp hF)
    rw [hs x h2 h3]
    exact hc
def step (e g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let F := tiles g (maskE e)
  let r0 := Nat.land (foldM g F s.1) M
  let b := Nat.land (foldM g F (gatherAcc (fun d => force3 M d r0) 139 s.2)) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 17 r0) M
  (r, b)
def advance (e g M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advance e g M n (step e g M s)
def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (560 * 2 ^ g) ∧ s.2 < 2 ^ (560 * 2 ^ g)
lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb
lemma step_sound {N g j : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal e N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step e g (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  have hsym : Sym e N c := by
    by_contra h
    exact hn (Or.inr h)
  let M := tiles g (low N)
  let F := tiles g (maskE e)
  have hMlt : M < 2 ^ (560 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let r0 := Nat.land (foldM g F s.1) M
  have fr0 : Fact N c true j r0 := fact_and_left (foldM_fact hj hsym fr)
  have hmr0 : Masked N g r0 := masked_and_M hN
  let b := Nat.land (foldM g F (gatherAcc (fun d => force3 M d r0) 139 s.2)) M
  have fb' : Fact N c false j b := fact_and_left <| foldM_fact hj hsym <| gatherAcc_fact 139 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr0 fr0) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 17 r0) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 17 r0
    (fun d hd1 hd15 => force15_sound hN hj hn hd1 hd15 hmb' fb') fr0
  exact ⟨fr', fb', masked_and_M hN, hmb', land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩
lemma advance_sound {N g j : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal e N c) : ∀ k s, StateOk N g j c s → StateOk N g j c (advance e g (tiles g (low N)) k s)
  | 0, _, hs => hs
  | k + 1, s, hs => advance_sound hN hj hn k (step e g (tiles g (low N)) s) (step_sound hN hj hn hs)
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
def ClosedState (e N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal e N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False
lemma active_step {off a j k : Nat} (hk : j = k ∨ j = k + off)
    (h1 : Bit a (560 * k)) :
    Bit (Nat.lor a (Nat.shiftLeft a (560 * off))) (560 * j) := by
  rw [bit_or, bit_up]
  rcases hk with rfl | rfl
  · exact Or.inl h1
  · refine Or.inr ⟨by rw [Nat.mul_add]; omega, ?_⟩
    rwa [show 560 * (k + off) - 560 * off = 560 * k by rw [Nat.mul_add]; omega]
lemma branch {N : Nat} {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState e N (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState e N (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState e N s := by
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
    (h1 : ClosedState e 279 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState e 279 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState e 279 s :=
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
/-- An avoiding colouring whose pairs inside the pair `(139 - q, 139 + q)` are equal. -/
lemma not_goal {c : Nat → Bool} {q : Nat}
    (hs : ∀ i : Nat, i < q → c (139 - i) = c (139 + i))
    (havoid : ∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) : ¬ Goal (140 - q) 279 c := by
  rintro (⟨b, a, d, hd, hbd, hap⟩ | hns)
  · refine havoid b a d hd hbd fun t ht => hap ⟨t, ?_⟩ ht
    cases b <;> simp at ht <;> omega
  · apply hns
    refine ⟨rfl, fun x hx1 hx2 => ?_⟩
    by_cases hx : x ≤ 139
    · have h := hs (139 - x) (by omega)
      rwa [show 139 - (139 - x) = x by omega, show 139 + (139 - x) = 278 - x by omega] at h
    · have h := hs (x - 139) (by omega)
      rw [show 139 - (x - 139) = 278 - x by omega, show 139 + (x - 139) = x by omega] at h
      exact h.symm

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
    (hn : ¬ Goal e 279 c) (hc : ClosedState e 279 (mask true l, mask false l)) : False :=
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

private def trail (e : Nat) : List Nat → Nat → Nat → (Nat × Nat) → Bool
  | [], _, _, _ => false
  | fuel :: tail, g, a, s =>
    let t := advance e g (tiles g (low 279)) fuel s
    let a' := unresolved a t
    match Nat.beq a' 0 with
    | true => true
    | false =>
      let z := compact g a' t
      let g' := width z.count
      let u := active g' z.count
      trail e tail (Nat.add g' 1) (Nat.lor u (Nat.shiftLeft u (Nat.shiftLeft 560 g')))
        (splitLanes g' (tiles g' (low 279)) (clipped g' z.red z.blue))

private lemma trail_sound {c : Nat → Bool} (hn : ¬ Goal e 279 c) :
    ∀ (rounds : List Nat) (g a : Nat) (s : Nat × Nat) (j : Nat),
      j < 2 ^ g → StateOk 279 g j c s → Bit a (560 * j) →
      trail e rounds g a s = true → False := by
  intro rounds
  induction rounds with
  | nil =>
    intro g a s j hj hs ha h
    simp [trail] at h
  | cons fuel rounds ih =>
    intro g a s j hj hs ha h
    let t := advance e g (tiles g (low 279)) fuel s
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

private def rejectFast (e g h code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add h 1) code s
  (Nat.ble z.size (Nat.shiftLeft 1 g)) &&
    trail e [3, 2, 2, 5] g (active g z.size) (clipped g z.red z.blue)

private lemma rejectFast_sound {g h code : Nat} {s : Nat × Nat}
    (hchk : rejectFast e g h code s = true) : ClosedState e 279 s := by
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

private def cellTable : Nat := 0x1000db8001f9ec7ae000927a9e9800541e879e000f4799e580059c0027cf1bc4791e18005b4002bcefbbd000a280026400350edbb5000f28005a400098ebbac761d53b2ea1dc74ceeba4781d18004c400368e7b9d0004e800664000de001bb0002780009400020e3b8c721c5392e21ca70ce5b84731c139ae040035a001726f9bd800331bc6ecdfb750006d8003c9b86de001650007f36ada1b66ccdcb64741b1800324001f0d7b5d0001a800071ac6acd6b5500051352d44001acd3b4d000bf800279a468e001a70001e800101a067e00051001108001a99c66cceb3467999342cc40031ccbb2c6899534aca4002b60010d00070322c819263e000d3000d28001e98c62e001826298931ac418e61cc9b0d0004a8006498460e000c26098180028400070bfafd000f62fabe40032cbdaf5000832f2bc1805de00135000362eaba4001a0b9ae5000008007bc0040e002025b96d2deb61705ae001ca5a96980011c003acb3acc5a1658001d96458e00190589618005e16057e000ce5795d2e2ae17656cc2ab46c15980021400134abaad000be2aaaa4000e20020d001042a2a84003a6000625394d29ea615252e00186529498002bc000d2001dc5194528ea214850ca9a85000c28006340010e0005c4f93d27e9e1404ee00177000ef800739384de002044d93580015c0006099a644d131800229304be001d5000d925a9612e4ac9ca544e929282944003b2000270000f24a924003ec91a450000a8008a12047c90a3d0010c23a8e40045a0004a469198008411845c8da2d000fc22a8a12644e00061000392228811243e000b24390d8002940019485a144310980050c001da000450004420a824003ea00043000ff8000e9003fc809fd000331fa7e40038e0005e3e8f91f67c1023de001c90010a1ea7a0f63cc819e4418f120e781083bc939dd00072800518ec3ae0017b0005a1d2740ea39e001cd000cd1ca72400118719c50007b1c2704002e200162378dd1be6e0e636e000df0005e800528d835c6c9ad0005c8007a4000f200029000f81a2680d233c6999c350cd8004c8cc32e000b7000b7192640ca31c6a98c368c51da6215830e000bb0003e8002c0c02fc6097d000478002f8bc2ee001a10004b1725c0ba2dc5e96d000a9800504000a6000202c8b1800208b02be001aa2b8ad16656400314559542d0a916a5440037a000f0298a5800894003b4519450010b800838a027e0001b0000913a4e09e26e00007000011324c4003f44b92c2689580082c0007c49924250918007a89023e001e22388d8001688c22c509150003a112444001004390c290858005a88420e0014f000b0800530801fc408fc2087d14e3e400346001d1000df0f23c07a1de000ac1d8758002ac00328398e41d0718004dc000b2002001b86d8006e06c1ae000a81a8690de344001dc338cc1c0658003140033e001fc188618007006017c318bd000950ba2e4002242d8b4190590f62c40021e00189000320aa2a40038600005000f90a2284003c02789c1484d8001504c12e001b0128490a62440033a000e61184508e2205610e000fb000e28000b40035c1f87c1003d0821e4001d41d87500063800570380dc1c86c108358005d4001c4198650009d062184002141785d00097800244000320002b0000b8008982809c1484d0010e04a1240006e00032088210461002a07e0000c0781d8000240005e0021b000110320c4004240b82c068150360a4003cc09824070118001201003c1581d0005301a0602c02e00157000c08003000801c0480c0280505a0203400c2b80430801

private theorem pk (g h code : Nat) {e : Nat} {s : Nat × Nat}
    (hok : rejectFast e g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState e 279 s :=
  rejectFast_sound hok

private lemma four {c : ℕ → Bool} {a b : ℕ} (h1 : c 128 = true) (h2 : c 150 = true)
    (h3 : c a = true) (h4 : c b = false) :
    prescribed c [(128, true), (150, true), (a, true), (b, false)] := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> assumption

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState (140 - 9) 279 (0x40000500001000000000000000000000000000, 0x10000100115010010000100000000000000000000000000000) ∧
    ClosedState (140 - 9) 279 (0x40000510000000000000000000000000000000, 0x105010010000101000000000000000000000000000) ∧
    ClosedState (140 - 9) 279 (0x40000500000010000000000000000000000000, 0x105010010010101000000000000000000000000000) ∧
    ClosedState (140 - 9) 279 (0x1000000040000500000000000000000000000000000000, 0x105010010010101010000000000000000000000000) ∧
    ClosedState (140 - 9) 279 (0x100000000040000500000000100000000000000000000000, 0x1000105010010010101010000000000000000000000000) ∧
    ClosedState (140 - 9) 279 (0x1000000000000040000500000000100000000000000000000000, 0x101000105010010010101010000000000000000000000000) :=
⟨(br 168
(br 102
(pk 8 26 0x5fa4a58c49e18b3917eeb788b5dec4649da120f1180611c9079daf4ffddb64e236627eaaeb3cdbabb9d7e136fa5b09cce2531b453d866873f86e730794e6c24e9dfdc3d1e9e488f88f9b449382a3621d4877141e148b7e62967329a48490f460428315351f21ded09519cd241e1ee78297fd2888d5c476a314150b0544f4e6991c9c12b7651ba74d11cf6aa85b64eaff5845aa3dcb1198b6c9cd351ad5748755dfb985046a965a4195e61db607414b44fe55f7cc7349e5324d7e73b6c6b5bd7df3c53a62d0a3b34eac62c21b7da8b9b68d924abc28e0428edebfb97af4e6774eadf8d0b1e9f3c0e69a0b0a0d48e70383e8c516c963bb7791f15caf389876d9cd16f98b6e43a6c1f2c984e9bf01cae43314b4fa6ceec65307b6e7ee7f7290ed50d)
(br 166
(pk 8 31 0x11925e9df08cf066b4b88ce2730dcbd6f4be2639e788bdc9e9d90d2db7630c94c874d9fc7ee536371c13437e9742bbf756c876f4975d0389a4d7e6312039b259fbbf5dc88edad741f23effec5c06faad52ef4cbb2ea1e7907e667bcc13672b1b6db97653864375f90e7310bce46cee7bc683cdc2d59f74e6bf79dc741c62121c880e269726d4cd62b79849b407799fe763b9fc8827748710c9e44445c574ed7e88dbd0dd3b27a0b6e21038658ca6e92184d36d7523eaba7fe4ff9ce774b3591cce215994d85041721cf72788c32717494877541e629f)
(br 96
(br 236
(br 122
(pk 6 20 0x6dddc6ada4d3e7b1d67388d2e4f13c465be59393448ac9f62b329078659a5a6e5b8c858ccc3ade4f6d98eb510e463ad8bbf4bad6b314c7c7)
(br 162
(pk 7 29 0x8e28871576fc5f57ba5b70796e2fc5cf17fd34d82cd313982ea8164d0c498b2cbb41c617e8e558cf09ac54d9cd1e5baeb9cbd5af0ca6ce661d1f8b80f87af33f717eb47b936bc8f97cf3c79264f83e61cc49c6a8b66e39d2c69757)
(br 134
(pk 0 0 0x0)
(br 72
(pk 8 26 0x47dde8f3dbdaf4dd54d7a1b43faf0577ad227ed90db77a65a56d866178b849e6463c79d6cc3baab172dab051b6c2dd37ad86f4de6ab0913987d508add86f4fda7b60f975b645ecc2cef0904edaade9b559372b68e3d63913f99de21748dbcfb7985c8513c933f94e4640bb7460a45753ce7da114762edeb957ecf3d9497af9d5c761b29e92bf679488890d915e7b6367d31b2c7070edea9bdeb465eb8b8d64f05cfb789244481f3919057788f48d9ad8176d8b87a1bbcc2566f78f8f6bd9cb0e228ff9c6144a45a6d8e9398ad5bd6aa3ded5d3bdcbf7)
(pk 9 32 0x49518a6e29658e69d07cd9436f683b5a57dcb69c6caab5e8f35091de68f8592ebbd8b88e2c907da747c07cbad9394b5470b269d8592d01f72b187ade2225a65d076d7a3d61adec3816de6b59a3785b07661caaa0f947265b9886e73478491de6444f8587efaf016eaf89d04e7b623e24adebd66de2e03ce6bd5696caaaf317edb865257d85de11d875a0ec5d44c78f71f1f3375bc930573a8cd553b7768273db31f1236c5db9b78b96f5b5c74c3799cb1e83e02c436ada3db7ca31f144ed91b207de65bb0577827dbb79ffef53d607b9220ed0e3db8fb95bfd30463c1eeaad90938731cb696ef362e6b39db2e9e6ffade0f1eb2d3556bd5b77b8e858d32de88587c45ec7b5ea3d85ea2c990e238ff9cd3987b0c2f55390c4e57887ce61c66b0d6ece63b1873177b5696dcc61f49a3e34de634e7b03e8e13dbc23b93598a44a5b223d1821df76f491595e494744ddb764767ad7dd6aa35a442f690f8ee8b64c5aac5dfb8f601646e843a3c70ad9eb4d03ef395544ddb7649fb443d8649a3e5ea93e38add9b0e69d8bfa6066491f1982bceb54751bccd7dd3ce4ddfb07ce4937140fcf054f313dacca5c7e5188c53d74b749410cbccfdce67ef2279fb93857c7dbab)))))
(br 216
(br 122
(pk 7 26 0xbf0cd1c93e711e3b0b456711d9ce8f6a4766769c5b6f3ce69dacbf24f7c6a47c74e46e23bbc4773aa21ded07c58628f68721a0fa6830de99aaef5f10e2e12195e83e9a63a58ad2e77039483dfdcbfe5171362dea11e4f6ce56e0b6672e62f96a5c83e5fb966c4927ee245bc7)
(br 182
(pk 6 19 0xe4737659241e4e738fdc8d9e11a398975f5ab0369b4183c4f26518668eb4836b28d498f3c016ba9e07edacc236229263c92240f7231632d31cd347e3f57)
(br 134
(pk 0 0 0x0)
(br 72
(pk 8 24 0x5bd3ec310fd87691a87416e9ca1e5272325dab1de559acef4b2da8f8153eded794e3e31f77f988bd8c7090c85d176dacd323bf309c73f9875dbcd377dea6d89e522d1887ef52f523849ec6b618cab7635416e83ec34936c77d6c8c77f997a93c7a03e5bb5bcf59c97453f464a417a56f0f62b1d1e12d9392e8b9e23c710fb4e0ad9490f46a72bdbcd6f51aaa3a73bd8bb5edb4784a8fd379cf4d35aac20f793ce69a0f987273dbf7)
(pk 9 35 0x16f176c24dba379e3e5bb2aa986eed07c1135bf6129caf496f5b707bbaf50afa315ded780fa4c245bd104f90b0f8250fa1c158e4b73e60567a3ce68f98e62a32790e1273ed9cfa67b139c9c85b7829f75f72fdcd19554797ed323fea1bb8e12f4e6829e64faa238fbb6e6188ada1177a6196d6343eb56aa4bd3367da30b140f2772e3f2c7663edbaf52dcbb0e86ed79f0e73a6de66263fb612975188f938b0f91974ade83fe70e9698d315aa43907d651fb84a8c425796571ede3bc9c158e49fa6367cc42d6d0e7444e9a16cc74c32dac6d53da4fb417963b19bd3bcf34845275b07686c47352fca4fdfce0f5a5ed15b3f77989ef524d1d0da8d697b7d310fca10e4dc2c5ce758635bd75e6a91e386b7469e0f830c3cee3b4eb48d66926987dca65175349ab955b6bd873935e864f11cd3278a4764e0ac739a32935e270f39d511cc38ca93e571db2364463b5d62e22158e1ebe38fde0f94dc8724d1f35f476f08e2b94877b0ee2afd74c7c8c42a693857c7dbab)))))
(br 226
(br 180
(pk 6 11 0x889e62524ee53fb1b6cdbf2dbbf199fcaa88649e335bf51c4f6399ed55d26349b6e48a310a5791f3bdbe19e14fff7)
(br 124
(pk 5 13 0x26daede94e9f3fb6edf24daec21261c0344df624ee96a8fedfe4db89f6d57)
(pk 9 32 0x8c118a9ecdd8b90dfa5d86e5b87a73afc499ab95e9a488ca3d5c219e330e7220d1d9ff9330e9f198a628e73e6239aa9f9e72d5c4f123127d7af9afc893f85fdc9c00f5452d30accc43d4f9cc46521b9cc9df1127174549a7d6f330c51cd493cf71c11f0cd949745558c77f06e3547cf4eb6b7b172e8501ade527f4993112339d5679e6c53ee3eb9be4da23f8b68ce5ba2889382cfdf93f5755411d9e92c5cc76d98c8efcc4bf03598a755054fd551925dde6e3aae45c864e62b54375998e0f27a765b6bd35197ebe352edd2436b96ef371ce64fd5c43e433b713c48282b173bcc382b9cc751b8e2303dfbf4327305e42489cd5c433dfb5686dea8cc42f69dc46d75f8d5d22b92dc3ff9f6dc979aae1245c73998dea313dbaa3b8a07296bb8e7337f90d510cc1063bfd2d7ab6194997db60766ee382eb3119cc56bf6bb42ab1a93dc911e829ecb46a37a8e5287d5b19432ddd73bc6baea3ef95bd78ef6fb7ab78641e1b9498d18eb0b456ac91a62e8a59eaadf1d82ebc47e4dd870c62a39acc72dd466718c50d2ee077244143c15488f1c337e23e623c230c99e64661daf6db545b7e5ea24df62449ec3)))
(br 256
(br 134
(pk 4 6 0x3bec36a87cf848f590edb)
(br 188
(pk 8 31 0x34c732ec2db79dabd33d8cdea131f0f066a6f85a48211996e1ebf4758b6c2c2c16d6ed07cfdc89f6eedbdf3892cf34ea9bcc349bbfb869df39ec4e8ee691897cfdd8bbce9a4db274bb788851113df84f140c148da82ea82878291cf62e355fbdbc148bd8440fbce01bffb99e19986937ab21f33aad8b9edb6c2daad30b632a4dc02de9af5749ad6f7762afb86aa41e5b4c74c32deabcf1aad3f34d2331f77296505f3c988b9e3849b8d22b3ca507ce71e1cb74b80d36f33f70dcc206eb5553daad264eb33139b8f3e49108fdf910d1ce6d41e9f3d85097aa4e48a5f70a17effdc330cf9168b26e5eafef30c1d622de3bf867ad356dba49e526234de7468cb789)
(br 124
(pk 7 23 0x1a5dbc8662477b5b67f4d116147b3c9e1219636db6e9b25aa30dbc9b24466212db6a9ab1e4eb525dd0437f16cd4bc683797ad7ba5f59bffa6cd57aa0fb558b9ab5b6bccfdb4ec7ffd13f24b06e4b779acf8fe2788d2c8756284bd61f2aed43fb5e7aede4b69c7fba1eb132962e5953e0c393)
(br 180
(pk 7 18 0x1ff0bdb0b73cdb7b478b77ed3a779d8e05db934fd863db26e3673e621f38d98e8ed5b5bcca42ffba7a4805830c4ec2ab3fbce5a82960ec17da933521f2d6ddb94feef6baad9fce36aa8c38533165a3)
(br 220
(pk 8 24 0x15605bd5fcbf612d23c3ed797fca6c9a70065a6b8b82bd8e773aa9f390a9ab37c3a3cf3270ba29a747663bf816f923b00efd13ce8ec524857f26f426a3f918891d8a7b66e23d78f3d6f1717e8c782cf88fbf271a753e1ac76d5479ec46c5c15fda113deaef026e3a3b6dd84c79ad547fa63a7ccc41862cb75fdc32aea389d35c763e7fd769bf9b0b7ff2da332dcd6cf01f5bdca7a6c739cb283bf9afc75a3803d52ca1bcd0f44e79fa68f87c1403bf79aae8c7dc01a3afde990b198d7da22e7ce4d3da8eabc604f9221a8ad572dd08f7ed56b989cc7dded72beaf4d56353d96e335bde77f3ce7d87)
(pk 9 29 0x6a0f6dcc64dd6f0b7c749342b73fa691ffce3ee7b4e57f01f5f719806f79cdbab62ec71c9a9ded7877f1f426ccc3110af6558d55b0d40fbfbe79858d556f3d986cc9bd18d98f239c89fcce511e396f55e79ed6b1a7e6d370b6332b67b03e3ee4dc2c2993759bcc4ed370b696c5c665bb3ce9cf65bb3bcd66a8f23a61c619a1222457b8e859ed249a98a1f13c52d5482ea8bf14f61e310b743eeff1d86a0a5bd8febd8b89de98d9352cd6f3297eb718ed70f9c837444ed5f318baad8f26e73b60cb3d897e463cdb0b747dc364d5ae579db4e76c7dd8b9ce5968c139a8898b64e43dbd3db57ce1a911218e2bfb0e187167cf394b5426f6d2bce76ce5fc45b2235b5d3d97ec2ba28db8b3e33a6191723a58ccf16fce6b51ade8c349b8a0bb67298669a7c2c76058ec357b7b4d3a16653910d8454769f27c9c261b93))))))
(br 246
(br 124
(pk 6 19 0x1745b2f911a76cf3d93daac273ba4a4c53e73342362e373d80c97260de4b5e7d75c61c4bcc977e235a63f849f4b62d51f6631e4e09294557)
(br 180
(pk 8 27 0x17e1ad24e64f3523ed95e5b5ca5946c9a6654b0766d857b36cff3b11a311e7c14c26bbedb9671ef3816fcfe1d2fc3ad3a5a96dbb5427b1de26947cf6b7c766547a7c4f2cc060bebdaed7acf643e3700b3f89ee713b5425a0c33511d7f618270eb376dc653dc77be0efeaa0a8ee90dc9f1de7aaa737b407d1376bd6beeffe5b402cb2a1b21b7f4d20ecab5540b61e7a8e3b6a840bd550dc9bbce23f3e5bb061b7aca308d1bbc639e9f3db7cfedb74e678513b6e967556b4760f23bb790b0552df11a327ff7092289caf6dded47d1e7b05db27c698adb4711f9416c393)
(br 244
(br 184
(pk 7 23 0xf4e8c862b6cbe236ab09ddca5b82a79e7e4c24f566b616559b62a3b8e12725593f99c89c23b650b117b35eded518cf7be594538e1661c7605df23d275534cf60166b2ca0a2178c4fe771de73e47757)
(pk 9 28 0xbf72f689f6d75e6c29659aaa7a6b427578e48853fa482ed72f9a98df871b79f8b9ca6b5d1c035bb35fff88c79ccdb594245d2d1417173bcbb0dce6f33cc9c03e4bd63c1d84ef9c853139a3d669ad77b76e2d5d610dcb76a37989c884bd9b723c736d7e68453cd47be9a4ef2395536cf59b6fe0b74db129f0763ce288efe5b4e9c3779848249c8bd93fc7329c91da483c513a5f9f18a4f2907a6934c4e96b79d3aaa79ffb886db311eac25b56f2bdfde9bda39db623e72caf4fcc0b62cf82bce4dc1ce27293f9d3dff9c3b17edb27dd7a63cf864dea2215ed6b95e624727d18c53e7388c9f9e5fa8db6f6965076f4cef4f95f8b88893cc51d98ae4277d1f23eae05db2d0d68d56f4cd088bd3356dba72ff171751f2d5797fbe23e62224463c9377b24de7ce4df14453c63b61a91c9c5a24bf316aa6b1779aadc89cf6579cc251fb735e276aafdf53996bd362e77a3cf6e73ce7f1f02c9b9e64e12e59a461726efe09cc75e7797dcd5b69a01b998c4e5b56f195af6b989cec5dcab4e435144e329cfbe5f8e7df0ec155e127f2e89c8b5ef6231e79cfc764fd5d87))
(pk 9 31 0x17457b4c4e69f33d3daad73f8c6298b42190ddaa73227ff389ebb82c14c55e188bbe39e2e5d39d87798bf166297e89ae3e5b56f11e7c1794226aef7a651fb477af88cdfc5cfe05bf399d3910cbcda13fbdad5f3806f5f6ece46e1ae0bc2799133b19390dcb0d4889069db82e4766eb32934d6f519b273a4dd1d827c7f5edf194fe1222e77e23312bded6aa587622f30572d5ba87cc4e6615f0d64b0b0c90dcfb94fe0b8c6523bd79e64e5784ecdf6cc3e99bee488ace65fcf355be2414168c4e96453ef53928c502b9c3ca53e2737f956f6d8fab08be7390a2772a4e1622264c319649cf987ab9353e1fd34d44e1a53e0659eab171669a4355b7ab7a1bd9e5a6a9fd7390a27df2cc2bf58c462766ec5d875e6fff73fb9688c32d54b16ba6db9654361bbcc67277273054443faf2ca74db713b7cfebd53effe69d7f723ec5ccb7e0acf22c41ea8e237e864e6f335d17b24916de3cf3834bbdaae52ca329c9ae298a7d8706ac3b5fed05df39f305526f919ce8fba6dc8f1cab0a52df79c472711f9f37decd7f4d6f9335e07cfd5d55))))
(pk 9 35 0x17e2847dba1bcaab54e76786ea32ec87743d71d5736fc9ccb7228f12de7a4aaea30f10dfb82989cfa432f31bee3f25b9cc1e62fe36ec5d27f03269bf57317453e7f1fc50552192ae67f38c62d530e355588774fe83e730c949173c116a2b66e1362eaba680f901d9ea3749ce0f418a7215d2f3290cb3d06c5ce7fd14a28f9611cc5c75ab548d82e1b90dd38cb739a4b3de6526dc3d5722968f3f70c918928fbf74c3a6bdb6e3ac52fd0d2c15882ff77e8acc75996ea33ce3bdde939b9220a032ddca0f878168c8a90c9cf98471463164c666b310c94a5acc7582a4dd0f4065bbce7ce46e1ab9e388bf711e106429107b5e0bd28f291054e78aa889aa3cf61bcb30b9f3117eedb39e3905ce2e0a47a10871505d2b55bdfdc1e3a4af2fa68a23a34ec3d17c1e9a838c17d385f15ad06192dcc3248624c521d7a83b2aa7c394b5f551e730ddc73f74b229e22242b27d492d3d8c92ce47a386ab7606f250e6dc1f23d5524a3ffb8b0c4a0fb7dec61cf6feedb6bd07caab1226ba58be466221f547b8f22fdc122f908ac9e67630f27))))))
(br 76
(br 236
(br 162
(pk 6 14 0x55dab57e9620f2193d8429cf6b8aab3f73b47eefa97de687c1e6cb09858716b1766e47439389bd6bcd9e62734797d75edc7)
(br 112
(pk 7 35 0x1fb9566bf569d36bd65784c7ddca5950dbd37b5b6c39deb0daa639897cc6e667e0b169ce083b11ad8866374b7afc46c5cd3b54e6aa9ca0f98b7a21535b772e136c7ef85e6c5cc416e9ce73bd4235b2b6d92dd7dc07c46f4dcacf3f79617dba639be534a6620f7a7749aca4e7365b615caf63df1c49140dba4328de7fce67b31d665b94c370f4fdc555d8f)
(br 212
(pk 6 23 0x17ee1dd22ed8afba1a43d292aa1305c2960a117173d257d0f48f1e0bae730dde6e384ab615a5f21d35b2ef097cc31edb2bdc85444525a1295bc2469fcc8fd536ec4f30f27)
(br 134
(pk 4 6 0x3f5e6aa7790b4b23ef5)
(br 222
(pk 8 28 0xe53944e9b5616cd331ced1f779cbf4396562e1542914ba2ab3730ad76b1739b9d78ba2bd89c15a704e87556fa67dea16dfd8639148af63d9db44e9a76353739c1db177781cf46a458f1e73d954abd79655ea8f58677d6c5f9ff3da0d66578acf0782d58bea1bc522d0a92e91623bd7a6bc9e6f3910e89cd6962eba13b0e72f68f1b81ec5476ba39ad8ca6730782cdcde47c365fd86556fa1b91b2ca5bb5eadbce29f22742c477244488f123b6b7e99af35f37af57a6779a642caca3c66317bed5ab6f38c3bd04d779297b0cfcea9cdabf7052ed5b5c37219fb9cc4e442450ed867d56b986484e43e566769856a96883ce73ce6e88bbe3b3d373c7)
(pk 8 33 0x2214442af5054f4b01e9e96eda6d8f513711bd311ad9af6dbd32f861edef33cf6dfbafa4fa1027ed89de6d7bce736121ef51431da583b30e5a76a6f633d642d0fb6d35f52bdcb5b09c7ee13a4ebfad805af9b766731109d5f3996da45f90e96d57ee591c81f3658ebe8a3db61f384ec384ed38fddee7a60ad76cafa8e39edcf4db7e60b0d9ae6aa783d7ee4b343eb0de9af5175e6d97ee75ebebce0f51ac342c235b21f21f7eef4c9c61f6ec3b06727bf7270af67216e8e4f6493d93c3e5ebca6befc5b05695d556ac678cf144e9ef7a82c923b6e31f33a65547eeb43716a98c761c85d59ccdb44bfd0ad38b9c910d774505bf2f5c5c4fdb2169bd5b778635242c4e5a282a31e13d1e96625a7bd09ce6851631223c7))))))
(br 216
(pk 9 30 0x55cbf140aaf6fa688d25d20b1e192982df87714ad04e6f371c243d20d5c77476c44438ab40f506fd55057982a3e10e70ad6b7508f590e47d56fd1193e5828a5f6add6bcaa9db58b90ec27386b3b8ae929df97f858d64731dd219f396e61a35986ef30b71f273c709391e8bff32ecb0ae9441f515b6a3abbf413b69ce0b66530cba4b296e3d61bbcdc7097334c6e4e42dd4b915983c157456969ad523a765e8aec65fa3d21929816ea788f9888f4f36d91f17168911fe396e858f6df37ef54d2ab579b0db157427185aa6c6c5c5a9bbf5716f1c3221b9957fd118aa9687a0977092d742a097a8a90488fe94e57b6c32536ddbe9a7b5d6ab19b715f2d7e823bad77c7743bce4b9a6dd2c56444c933be443955c5c0ea2f4ca653b6db72bd8dbd3db7d341eb1a6dbdaae71193d577ee11ef624bb4d3daabd5298e543a782443eaac34709e67d54dad28de63ab4d3557c6a9741bf48f230d5edbe4496499ab5fb92c933786e6247eab955513c522d37d13aa8f8df7ef8444466f7991f7592994a5df984a5e9d7ee52f5af3dcce2b0988d8c9e5f0f27)
(br 188
(pk 0 0 0x0)
(br 246
(br 204
(pk 7 20 0x11f5711ed7d5efad5684575591f1ab08e6dfe452893cbf314130e8f6b8abf3d508df88c9c218744ce62fdc9d06cf079d33b4a4af16c6fbf279ed1ed52ff6cbe7d9b6d75fdd03daa466a88e489c5)
(pk 9 27 0x1b60b74b5e6127ef61b6e2326f273187620a897e352d7b4dbb1224e22273961d0d86188854d17e2ef961bd34360c37b46b2f3271be2b921647ba493f79f1c8df05e12c3139ec16d2c5c3b3d33d3fff0f9aabf36e6bbc27b56c35d0ea7c15882bbce635153e9a6f5b951372cac5de61b9761d2f9ef084830c61cc49d0f84fcebc15b673988693987a0af32737c8c15de0baa87c1518f2d272148e2762e8f0e6c3df9be2582cfdc4dd8a7ee12f37482dd39916df6ec33bc3a24ae8b3e0c343e77adc7319af06ae2f9b6bf6dde3398e915be5da7cef62ef6e12ea90462b9c5d86a0673b54afc160f0e7dedcbf1a58b88d25ed2bc3b35dcf982768c6adb6a9886e7334de645cdea18e339bcce9db3b485f14a48a786a639e120dd84c289aac56f37c06249c478e8f852611556f69fb83c59819de5d82e7683fd3059f4d117305627214e76bad169134cc5e64e134577c79a96572b542dd71893911af74547934d739c50786a4f7e0b3ec39345a4e5273a3c2bd88857b5af2cae5316aa096a3cfdf1735c371fbb15fb947ae97ea54635eea3c1e0ead316789c5df11e397ad5d55))
(pk 9 28 0x17a6a148a0f7b53f61cb30e3596b90d8b9da234f9ce0f297491cc5b7188bbe22e46e2f9051db0be298864a60f39d2daaad976dba0a6ce61b9779c66bb5486730dd2c8a7803f7ef56244be4e149a9c8a45239ec46ef2f4bfd54f9cd6c01eafa639569397d16fa630ec57e13aca30f5b43faec5c20dd62e74cc452929864c70dde67ee1fbb1ad3b43f7963727599cc43e77d5539e3862c6c16639ee833bd3f619ed96477a642db63d67a77ad5c2bec336dbe4e7b124db54bb39c67eab105350f415482eb82b0e03d7e9da0c462cb1b63521b56ec962e1bbcc24e64df244db5f837df43ef4dca4f5bcce61c24893b8e8f847d1158658ca69f07b5400d6bf707b54128fb6cf67b6fcbe92449c45dee938e96bf39b57913f74bbaeb37a64dbb4b4e73115c6296d5cf17d49b6b392271473d5e6f)))))
(br 216
(br 46
(pk 9 35 0xd5050f55c88c54c3ff92e483576a8f4ab8ad682a78153de6925e91cb63b0ce3399b4dd6a69bcc8e565253727aded09fc5747624d5f386fcb41abbdc2915c81bb1ea384c215f241f5f8ff3696db3139c539e388f99c8538d19cf9c442bdc14f3f20f03ba4e21ebccfdca77a0794d5ff424ba43c523b3cd6525d87a5b90ce61905d555c8b094c8c672d2defdf9436781c8efeedf4119a68ff2ce52f54e5cc32739a6233894dd2522dab83d1e4f611aa0e1a48739c46c267dfb0b22e83e41a38cccfba1af3f6c539396b1eeae474d47b083c577f71a95769869a38a85c9969857b6d29d0f56f38ad4a49eadb6eba0f2bc238b2cbb11864a6823deaa68d4376da7509757e5d97c896bbc857437ee67b9926134de53079c4a49e0b9ce2321cb78f561cdaa1eb71fc675fbeb41f39cbf9b41cf56c375d39847148c5d155e24c55ea87059a1292e39fbaadf52dd7c9b26ed87a521b96e7eee3b558e3)
(pk 9 30 0x560a0f6f864ff2c55c291963d68de0aab95af53fb8e3523ea41d7c9155dfb8b7b391d35d25e885bd7d5e77a738efabddca333ed24c7158f594c10885527f7988bf7358ad2577081ab9c6d7f76f91f35848f59d7b63bb7a2214a6920f14fff8cd9e723222abf9c198bc760a567b849fe6c153c2de6d6d91c24d5585857caa6e2215f255d4c833dc3caba91fbff72aee2d7df4e7428ecfe4f1e8881e29cc96327f29b0918772945c8583e16b39ae5a4b6d35c7199cf9413dce4ad9ec2233894c9ee90439e67f2bd38cc6145c5642c66f4f7e10c92ea79d3bfb8a19e295e734b6fc1f056b2161b84aeb8e7eee708e2bfb87ae39fbcec498a1e05059ad509cf6dd2dd219410788ce6c21bbea7eee3a905625b8fafda556af8c470266a58d60ba3de6d0ea9de8f83cec7544a696b0a4fb4d542ce524895f4d379b43f5893f3554922386fcf31996e1e83e3cece5a79dec8bf727))
(pk 7 24 0x17ea4a76d88c149298658db7079fd3edf6a8aa8069f932bdaf633393dfdc07fddaec683339b2772f421f334c8efdc67b7883f3fb70925c3ced046b48e57a0f96ef36bbd391924b4935c5647612dcaf9f2491906a4961ec6137e5fa4f6c7eef3d5270b57f71c253b2ed266b432f9cd2e459e2b2de4fc89f9757))))))
(br 184
(br 166
(pk 8 37 0xbf076ddf52ec257d5bc5e9d85f247f7683f4b06f338807bf492b11f5c2dbf77095cd04737f2b90c7f5f455679416eec5ef315db73b53b41ade7112bdd9c2ecfab9dfb650317e261d7d4b4bb23e432f5b757877476dca72bde9b653dc8661f083dc138805ca2ab8e1245c175988d2fb29cd3b3ba1d117d67a20121a5d7e2103cb6f58c32534d8c774e63f0dce99ce5db6e0b90cd7c5d7e4392b8e5388aebfa59a73d8d679959bd79cb9fc737eef8d8fdf52d456e9c67093fc92ec7f338088323b6175f95e23047bc663ba4a2633e6c7f4a452f3710f24f043bfa2de8ac9e0fd171caf1ea43ab64f15b7a1bbeaba232ed84751bc32216329ba4869b6b92a91c9ce35d21c8e92c336213596804eee911acc325338a09ee4f179294877541e9f)
(br 96
(br 162
(pk 9 35 0x67357a6ae2b5d08eaefb47cf5743a6c94e5e95e55efcf7d292e3a0ca4bf8455f0bfba6d065f4b4f4a60a5c2dd5cf23819d5e0b6eb7a483d3b71c3a94abb99fba0f96d559fc7e4f1849e0d21d2aabf2748daa5b4b2a3c23f397eaf078871f5df6a8d48779c1e4f2d4199a91fba4bcef34bafdb20fdf7d6a3caf41f2fbcf662f9e77eebf6719f18b4f3a78cf8c16e09f6c20f16ea45ac207f39619bb393d763281d06439691fbe187f39fbb4d56947ee41a3a5846424a43b1bf9390c323d8235f6f9f5f989ec33cd552eb6ca0f9568f9be07d6f6a9ac7d9ffcbea72789d39d8b88cd32180b087e787daf11d651057cf34b6367f4c82c397efe5d20fae8b6473ecc3af0e4315ace49aa9e82e1d7d6274a72aa83e23b5a0d67846984ecec2b34b11f7d0e39d28a16fe9ab96f3ee55f1b8e83e19278ca5b5567ff1)
(br 122
(pk 8 22 0x17c8c5f0f4b65ead4a741acd852e288e496abf70908e6dc324879ac7ef85064e3f752e477445f0a3ba212352dd73912b93da3c7115b8df148dd11615f88f22773390bfcfe9119ee8066683e233542e3390ae1c4449c7bf027cb09cc46bf6b93ca4874db7eac07007cb38cce719cfb427de867631d3ee1aa1c4449048b82f8b9cea88daa5ce77dfb807e44e9403f2971d6e18acf6c601fce89e727318a78cd96ae1a1cab110aa749e837765b9c345c5d6a749e4387a5b9f70ad2827279ddbd776a773703de181f31daa5f1706713e48f1c63177c4ed9c6c91b52d41d06e396efe1dc3476df62edea1623edfe54796220387a5e848855657b7dae4bc3496a83c5ba4877ab2db1d8cc17078a1612711b79748a5d279633f)
(br 92
(pk 8 35 0x16e731eb5ce76dc376e53fe5b9ad3b3dd2505758c8fd85367b55c758ce881d2e14ab97450f09139e6e42ea87d8aab91c94d60b244e22ee139581cffd2ee534c8c2597e20cb90b9eb78975712eafaa14165cc2150dca3f1dd10c88b9f4845dc1ff232cf6d8f3e77ce64aab83c278e03b54d504b9d5c564a1961258a119f8461283613a7476e52d34c376a8672c21ab3393a9)
(br 52
(pk 8 27 0x116a9ec96f911e93923e68fae9e72d3b2535bfb9ff616a965142f5eeb5359a75b42d2f8ae76c0ad96a9add25e94e3f61627f6d1ed49bf322594d1d5c0a193ddb2b516d5a732235139ac2d8cac5cb703e114b71de9f9b1d8d0b142bd433b1b3dd25eea9dcf70889dd355a70eb52236a73be28c8c947dcb1474a9636fa0d5da67484cbbcb54941e5d14148c0fabdbcb7ba5be4310929ad6acf079ed8ca794c5cbed77eb3cc677df614d8fdca0f7493cf623293547ef24a58c96c252ce4e11d3dd26fc92529678bfe6b32184e9bd53cf7ac229cb9877964aeaa923f729cc1ed7119ec9e53c7ab)
(pk 9 28 0xccce43afdbd6315bcc5bcc32f5eda7ef2199d669af510b7b5a84eba34e5b1b08a11c91466990bc25296e487ab9caae4382466e55779b3dd25e8acabb9f4e0ca8d0e72b6821967e1e736a3ee49749ee9635eac25d4dcb17d427234eaed372381f249e7be51752cba3a12e59a4d66f4fc5b94247dfdcbae62dd0b3f77985b21c6f793316e217e6986c5dfac612232d586e5678fc3c2d057a7baeaa42c2669305af8d33d67a7285fdc02c23439fb83de616fdb52415ece4c687579905bc89a6cff8acf767b5dca3ace60f1fba49e23293d9a70fc37cac956e4603079b223bf73184f5cf71291d9c0fc22d6a88e593ad420f2f3098677d66c27bb3ca7250ddb941e2315ba49e7b29ba04f9b7b1b8717f94101f6d95ee9d39df258789c3ad6974ced941adef6a8d66432928c5ff3d51e61fd207a78469b926aa0f0846945ab00197ce72dd9ba76fd96cf4d8fce7cd5aafc7)))))
(br 186
(br 56
(pk 8 30 0x77bbcba4a4268235cad12feae55fd331ed86a09b9b5569577b8be95a50ee5307b55cdcbf84494a41e56c6d52f0ab9aa8c27eb2abc708a5c5fa2269d9ee4a52476f5cc325307b8ed519dabca8d1f2af3e2326daa41f9f296b93e862895c9f8431fa2e4282948fcfdc5771c673e2355f081d239044c3f97e43ff375464ba539c25314cad9ee97a62f4d856e51117b8887ba38432212990dd21315b7a4abaa4ccd62a9cd66a303d454b8e4a234b91b47647218bc42e96f4a6193dd8c26e273aa0f33c8ea3216522a7c52be94e69d8c031592cf96572a3babcb)
(br 36
(br 212
(pk 8 30 0x5d8e5e57e8f4705079129cd88bc6c14a6bf6b9c41e78d9ee8629a363970d8b959238aaa383e381ee488910cf760b4f5ae5f71c25caabafbf501d8e399103aeaffa659579f17daa4615ce44ca41e55dcea88b991c2a7ce42a8a522fb78ce732dfc448f09c91331cc5e5374168dee383cf1b497d445ee0e8992e7c7bdd7498ed511b5d28bf44660771cee46cce529674d5ca60f23b92e8a55e7c4656390a7f15c895b8effe739ee833b58b91ccefab5447b67112e39cc46cdd759e768752e5e864a6e9492f91daed53bb7ae5b284c1e9f31db67e6a914f)
(pk 8 25 0x1cf6cbf4b19b6dfba8c2b4b4a8b7a4f0781e28c24a8f2a7c977d25928cc25cabf4caca4fea89f14148c6a96123f39a3dc75ebe9902c567f5fb654db6d25c739a0b373db55742f25d3d305944962c1a16208aba7371c7e9905e77a265125f2fddca4ca2e6e3805a581ca6bebd33f857e4ba288cac3fba43253399fb8fdc74ca164a2652d0b45caf7113d34b11a645056cb3ce1a98ee32bd4fddcb26e721e726a6a929abb2875c710b254447941f82c453c6a94e825b59e4a29fd7e2b87ae3a6c7e7ef3e9ecde07a7eae249fc7e82615e87f0de30ee2098bd9b4a5ddb45e9b7a30e1d29ad4571fb95a4b6d77907b549e720f25ea96b090c518709e2a7baa4a2bb8e339f28ca370d5931d6f25f2d5feb))
(br 46
(pk 8 31 0x88ae4b3cfe5d928fc713fc1114323aac42070251772aae620a2b42b84f8e11bf2f8fc96e88c7eea3679370601f491c452a5c862109cb6f5aa53630775b2d04be7322d952ecf159766c9b41ea89227c70af86a320d4c12d53fe43ba270ecf2365fa2e12f4db60729d2197af4e6b1094dd2de8ad8daed525520f27a7c03a39fc33cde7a0a48ca61db65549507dae3a73ec24b4c8bb4dab682e73cc722e52076dcadebb37005d9847990795447e1bc96859b24b23b0ea3492f49585b60391dd20fc78a15a5a7ad76d842e7cf4ea49fc64fff7387b663a8c260f5649f29159b28ed30d6a9eb6cc774f57)
(pk 9 33 0x4d060af7791abcba546ce6bbdcc6a45e12425cdb72b25722dd0d11103d44adfc45c9f8a345c827572af74e3af87344ff090444fc42220ea3238e29486d56f432536300ec6febaa330fc8a3457d520923ec635ab80315b558f9748988a0cbc1f2c4655cabcb6a97c7e433a4be4729c25b5c715c55178ca7f9f278c6823fad9f23e9b107570855ba07836c5d469915c5f2317daa06d07b6032fdaa86d7318fee47fc67774dd29d465d3add3a61c53c780ec68e3fa172c50a66139a2f707afc8ee4962ecb6aafc87320f35487253e6f5b25dcf0c28fb668c41f39cd6d7677f478a41057bae9cdc772e522aba50e21d2b29772a6ca4ee666b51a4b3dc7025146c52ce4721aac570c94cc5dc7219ce1d6f4d6a03135196f777e84b376ca6de6d24e7c83daa11e592d0c5129fe7c8c32584a3e42eaf060571d367ee83e3f8273748cc83ab476419ccbc570361d23eba15c8f6c9f13e28bd56121e83c8678d87466e3a5b97548a79cedbd3154d65e81b1a91ca72ca3a06fcbfa6d05c72f9cb9a3d847e233894c9ee92907a7c5e4f875ea88e4667cb1fd0b2eeda3c52dcd7abe369d))))
(br 56
(br 216
(pk 9 28 0x8886df71f92e8aeae1452149c21b19cea31984dd4b8ac4ebe2fb6e57949c506530cb7ac29d9dc8f8d5c70eb183c2a78945a23e7f13d7d2b7ca61d3bafc0f970be8ba96127635d727e0a0a953646c173c8f9acfdd7ec283ea36f912ed5cbc358a635f0245647df2d199fb8877b2981f8cd651a900fe55f46d4f23afd2ede88f9fb81b6d8bcbb56c2647198e9ad2851acb7549c2755bba632bb8e440e302f0ef92acc8d5c8c3fe109bd36d9698eae522b906e754d57ba5c838255c8a56f93c4ee655c4d361d2fa764d84f09edfdfeb3d3554fdd7a8cadf21d1d91f3b8ae7f41f20c5385105ac6fdc959dbe829739915d3cc8e56abf20f318fe8ea319fcc50be8760d13f2783668d7a91f6a8bc6d4b91ed67ee9e7b5f843e6257f3b89f84a661521f9ef19e9b7c7441eaa393cb)
(br 178
(pk 0 0 0x0)
(br 226
(pk 8 29 0xe649e5bd0e9ee431cee8e68ecdf835716a09592515cfe41e7546ae32312b93f106887fd72fa0b7daa123fdd15f29b1068fa6ab894722fdfab91ca72af8e0583e5839f3ca0fba0b3c6cfb7d486d55f5f9cdd1fb95cb67b651fa6ce22f748568845cc6d29ba5bed7256aaeb7a2b520f119ee8f8e759976d953b2f88c111b7ac61929b55bee4df119cd7ed51abeb7a7570e7abb9ba5f87889f81d460f8968a9c20a6e9abe10bebffacabbed7d2f4fe4738eaa5c565792d29578255d553f7218fc6541f23f3e4f13c92940dab6579cefa968d48e11bf734c1d2fea89e0683e2f80f5cd582447bc2c625672b612c2bf2dd3683e82df03c8e58af279699c8e11bf708d557d6b3169fbcb7a713f5507c96065fa516ea79f27)
(pk 8 35 0x113dfd62b0cba57d2aa432918e6ee88b54ae22f70ac3d07c29ab9dc897791287b987eee7be416b84883abcdb7d5b33a1ce48aae3983c83c8aa0309632b131f592d5c891895c9f8886b576f9574381589a23bd5daa52721edf436e6723fa222a50dab65f8306a9b737307c7f3fc26311b7ab79c59ee971c257442970c94c1edf256a8fdca3e4f10d9ed75d142d15c8e235fb371339776f98dfce5cc6ff3c7390c9173fe7359a5ee8ee7e20f971ce6a60c9cc5695845ecf74a6c771fb94441a2f705744da1e7860d4827aa19bfb3d6a6b21cce2ba24ac5c5559a5c4646d1d8bc8e4374885aa530cb7a7bb1b7c26e24f079aa45c2a879dc77472914351050b2f119a70184ab68c362edfabcb))))
(br 162
(pk 0 0 0x0)
(br 206
(br 36
(pk 9 25 0x9d9cd8caca494a6196f473ab83c0fdf2afaa411dc572be4e59e2defe89c4ed292f83daa430e813e4ed15c067ee43a6f6f874860f5a39d5e0caba3e356ae448c444796ca527bba43a0f23e7e224513f835d117b92a5d666a3b8e97c86530cb7a1314d37576a82615c5635b381cfe530eb77830beff9baaed55de479f24abf1c8c9df8eeb2369da3f4d9cc8eba5271749ee7283abef81feebf723bff9adca9e8fdcae736b90f92f8ff183e58d6d70d41d9b3b4737f55c469da597d16325a9957d507a1e11bf09ba4bede8ad8cd6df6bb5575487144fdce12581c4ee591c464af370cbd5f24ad7267ea8bf0584535c9474d8659ff35d7d24ed0cc1c8e79851dc0e89c35a497f2934c7e49fee19a503c5b2448ed25f86a64611c4d9c14ce120fc615846942b191297f71a99e092c95fb8fdca4fb4b60723e7f70d060f798fc467b82e6b0a9bd527)
(br 161
(pk 8 27 0xd5ab9490c29d5dcc265f238fd562b9fcee16bf56a42f1aae5f70ce1959751de619c8efd35a167f6b8fdc32dce1f7a3382e862d159dd4c6f95a520d07c7eb55d05c0f2e3f773e4039fb08acbefa88dca20f26ced0f55f7a623a1d6a1c3a3ece73e62fa2e798783547cae1da2bcdbcd0c47e91ab36fe73f535ca75e7d3a5d5223149e2d6f44df5c30fc398ec359bcce756c7eed62ddf355848c2378d87a6aba670ef506913309fbbd8244f473f76383e1d3c37e70e6c4f33bb4034a27b0878ceb74127)
(pk 9 40 0x19c505432161e9ace722edba6cb7616b9fba0fb90a4477f018bdd2274d853f741f21e0a26ad5c6aebaae83e1321c5624baab89f7c179101dfc6adf4dc11ff8ee4e21ff27141e3fa9ba419f5406e9227155d6f476527f6fc17ee47d07d284f52852f81d9c662f216fd239c45674cffcaf7484d6c16317c494cee520b060f4d91f610ea0fb5c6ab34bb7dc7229e2dc12e9895fb9ce2fef8ff07d660b9dd7e5e81ecbebb8656d48975a1e6ab58a524845be3098bf85cba4f712a27e5d19e87c912b92443a6f0e9da4f4924cda379e6534139c06d569e97473d96af85355a382e9b66e330ebcc949ed337c7e6fa3e10df5bb5de719bfb84d7c1e69e30df27566be0f05dae43890beaeba55d0c4fd571c571fc27073bad4cecf2915d5738a25fa6d745717fcc952ed56b85f0727148c530ad24f76dcbe739488d5725458c556f82670d15de49e2773)))
(pk 8 29 0x1865efa37acc5621dfa5d2495068f41f186ae4629ba52edf2d732af0426ab3b8abef878cae397c573f8e380eb55770c5717f7a3f85d6683e8233aaffb2c94d5410e81d7e83ee9906b717c0f2ecf0afdfba5d734df272827e7212f4dc3209fa6f21c7f7325cd8bc96573d3525f0aee9368fb6520c5692db5f8eaae43086928f8cafd1f826efa969ee8f7a6adb8e5f4155f088d127809b81ec693360723095050b1bb11dce55fd46f91b58d6577b52e53acd0683e3d300b79d7d7e6391731a16ab4126ee88fc1f74a8c475df30a7bad57a643a0936be56dce63473de1bc47232adfe58979e4a82a49eb05bd356db6e18be266d836975d0e8d5ed29d668341f295a14f2d0d845)))))))
(br 154
(pk 8 39 0x5a887ae963298657a885472cee1a4177891f098d50ebf1f544a655e6c32e90ead2f11a8ca53ae5fc2735d411f9883daa9a4adb7b5be1200cb7a697c7384bf79617e69699e06f30d0d7c49a7b3ed3b164e70eb87be2d1fc3718010d03a5b2fa767b237e00464a73b81d3b12dbdc35f898fe1e8746a7eea36f96ff135a5c0e772299923fb7c26e6aba1c1df868ecfdd8fb1ad5be1355c3a8701a7a739b37c261d250096f2b03676f6887354910fc310f66032bc09cb6fad4dafc8edc419aceee18d5368763679134eb4b6de24b37827aa3f5d55a0f22bb429f)
(br 180
(br 166
(pk 8 33 0x17ee938bea2b0944ceba3a53d44570d26b019ee73070fe955e38cb0944bedb95ed79ac562133aeba4950548565257ba504067b8fddd3e9b3121864a60f19c8f843ba296b7a494c32c20f4da7d0ede93dfdc373f7634d10c47c06d94ce2402d7a5c261b8679b7496fd26bc6cfd7e5d2ed2e3f0dc174c85e8779c025ad957f9e49155b72bc873fbffa5db2a6ce7097ea5a53ce134791111833dc24a4425799ceec22287115f5d219893c325307a7d362b4b4db3)
(br 112
(br 162
(pk 0 0 0x0)
(br 157
(pk 4 13 0x3f7ccabcf15ffc3d1796e123f3f7252c91)
(br 71
(pk 7 30 0x922a8a9e82b3c3196a0c9d39cf628aada76534b0b655502d8effe1e8be684ca74f7c44d163ddd8055fbae9d0994e1ead4425a8f0ce329b0b5816eeb82b6e096e258be64a7302dd5a580daefad322f7e90b0f4831d7e64b2af2727374066b7eb6e7294e6581cee194b94d1e7bb09c4a466e97ee725f318b69393f09)
(pk 9 36 0xcfbf4d976032f9a716432c26b4b9494c1ee93894e8244942d7d5c32dd2e2aa097f917d6649155c3ba2b6e17a5174af0bcce47a039a4d7b848fcf10af935afc17182e73847bd77984a660c3c50cac63f14de4b494e60cf7730944a776f17ee3f5ac7c9c85ce43b35b3d7e73747d4aaf3076834f56628482a222e62215ee22e708fe9a2c96e2a8f314c62daccd4e69e96b08fcfdc948cd8b5745f16c306567b0b3553fb953261fc5b769bd82c1dbcc946ab0eb64d1aca6196d22e772177502c56d0b3c337f558fddb2237d1647efddf89ddf296543e1362b97c77c06223ecaa7ee9b4de22e63ed37b9c60a7ee46c5eb616d0bbb3ddfce5dda167199398339c272b7113f392294e48b1c7b9f6c221397765683f3556581eefe59687437254d29bc07cd95f756cef6d85582fd07f9a48eefceeb192f0b0be6b5e11db1542b052fba125a255166fb9eddd85b30fe2227e0a56e590dae1e96e2a936fba0acc56f3255863f3995572c7fac26f8a49ac579b5c94247e738f258434504ac1edf418562d731ff239e3318b69))))
(br 96
(br 124
(pk 8 22 0x175dcd75e92884ce9d9881c32c69adf496f53e25f9c6662776fe3385a3f09ba79891b788fa524fb44fdf96970ea4a0c7efd278bed72df2f34a717f09ad7e1de6afc871b9ae6bb3a512cd8779343732a6fce016350768321cb2c7cf9356f31824d3f75d7e5b9ad051e121ba6c175986547cb6122f64eb5136e9dd664426430ff2d357c961db5e3fc9166aaefad21b894889db76fa0cd81edd731dcff9)
(br 100
(pk 7 23 0x9d2ad5fc7e6382afae9ccc52dfc44489e7e4b0bbd051f92a9f396a5b9f7050f1bd01dbdba9b2dc2dad41efe3ee858efa312825a7df148765d7762366b6fa1643aeb1988891fcfd6d3cf9e17c7ea6f8c0b28f1ab5e85bbc7f7b1fa4b3d8e3b391f629ff91ab0ca5249c612a305f3865cf11f77a69b7893e7599280c7edf9f)
(br 208
(pk 8 23 0x47a520f48658e590faadae43b7ac6e6222423ccbbb3cf0f9a89e96de9cdd21963df49624406c72d66be4b4309b5c03d788b98079b847e6d42225ec46c243c6bf3bbb11b74e92fe20a507a3cc32486371284b1e5f279f02ef96bce8f0f4f6833984acdc91f300dfa4b8f5a5058dde0d56f4f23e1b82e625f6114eb9fc0fdf22ab727e1facc5ad387496cd5b79a6cb28ef5a1b3bc8fa7dbe3f030f4c584138f7884b1cd)
(br 220
(br 52
(pk 9 31 0x3f5d0f65d34863ee699b2636056c8fb47cde279df72dfd54176cca8f3d9c6d758d4e9c8a583b7891f217c310eb6807db7563100dcd1e6df555d4b5d7ca72452d1e728f9a63eedbb5f75d6c721f69c2de47e96776883ba325b87ed390af3254d269dd5664e44e4b15e2996793d1c150f9ad1e44b6a8de696ef305bc4f643957d26c93f7c2ac45ed1cb699585a692163eeb796f63bf86c9066447f6c47f951c15c3bacab44d622c777610b47dde3be8cf35d6d9b3ed2eb054710fcd847a82f4a8f7ce57f392e8a0993c062a1216eaaf19a5872cd644fe6a2385849db36e8cd5c355dbcb0d56c2d6f70cfeb696f72b0b1ce496fba6982ebc5346519d28f349bfe602a7a6947a3bcce6d90577985989cc73dd4a3bd2da84778f47fa10e69a8e70fcc31b5b469bbd8598ea30c6ede1a7c327ba4f66399f6f729fe5a1cd6415fb3e12dd390e42da1f302d590bdf2ac8fca72f766d9ceb6a6908ef315a67f16dc2d46519bffad39b76f11639644737d2c869d42f68ba2b1417263d5b09cc6bdb6215a9a66376f3590b2dc7e8f4fe3)
(pk 9 28 0xe6682682952d7e2573096ebbae71f88623d24bfa223d03c7e332579c88184fbac2e1a6cc59ee9df117b2697a7b43ecf6f89c64159f3e05034b727e9c36ca2259ff31cde621a279e127cfd343271b9239ce1d3e96bac7e7b31229b1a806e44344e7f3bf93ef3906df1fc9c6166c5c9156de29919effe455bab3dbc51e07cc96de1a8cd932b0b39b3f8619665af19aeb3ced383c9ec6b798ec2d1ea379b4ce5d26cbccb6bbc69bcef36db5e7dc1ff0cd4bac86de635e1baa98ea321cf7ed07a732dce6e9cb3a61910e68e19cca1f117b3bcf3b5a61ade5d3f964cadafe02a9e193dd2c65b402d34b0b31cfef334e7b519646c9ec13db63418cf3291b38d9657984c02c8a49b66a4c964f3b4f864919bf88d1ba7098602cc73fba743e79bbcdb47c8723b0b51a9b8f6e18ab151c7e6b7989a51d0b39a3397302d59a6c269e6180631b030ddee19a75b431c5b1648eab3a77fdf056305615d73a48fc798aeda1eb7dffc06279f69d))
(br 74
(pk 0 0 0x0)
(br 52
(br 162
(pk 5 25 0x64fb2507a7696c42732dd2407c2d82dbc3d7ff6163f0196f27359fcb6a3cd56c305355f3)
(br 256
(pk 8 29 0xbe7216eaeb0eb4fb789d85edaf68509a089a5290eb7624b9aeb0e84d075c92e9c461f18e4cd6381e22e616c32076dd96d61413a77b5c336530d34fb9ca0b6feec63b4c72e61da3c924f4796accd40f6defd70c1e31c0d8cfcb790e442b1029147b1f3c4a1f93a6891131cd3479b24ae1aae5835fb68fa1b6794dc26de13dc9745b79ff952d1e6bf6ec0b6f16cdbeec3df2ada1a1e5db58696fd4ec0e0ed1ed91f730ce9c6b859b60f724447a68c2fa5b86287a25445f7221d13521f128ff3)
(pk 9 37 0xd68169a659e7c9ab6ed0f803353f0d7aaa6988875d4279e9b8b4b4d348b65941accfd679d6ded43618b65ed4baccd6925a87c4ec521865a131f227351f9cf6c1fb4cfb9e6d09a73cdb2e9c15e6f69866f9ed6d61611f7d8e222473be22d9a318e5d059a96d34c32da4cbda1b37e8dde21f3f2528c3b21df5b6e016639eede5a4f6c2d349b286d6f2523bf8e1b4c6b20ec24c75189a284fc989a82e847dce7da7fd78f335386d31a70f96d267daa34911d7e92a379a1f076960f31cb6bbc87d89ec144e5e8848e4f31c15a6fa8fd7e0f2ca5b44fb4ba4ab0b8c15ac94277c23a6a6949092dbe669b86d79f7249284bf9644c9dedb98ba525c31f7470d7cdd5585ade6396d51ab67f89b8d31a68c782cbf887cc659b797d746b2c77d6ada642ccd269cd905eaa0a453b624abac876161acbd8f7be1fe6a48fc7fba034721f5d0ec444932db3bfda23c4dc23dfcb36c13d547e5b89d2f86231fca12cd0b77f4b5193910feab2501cd4c90d2c53928c9c638bbe65)))
(br 224
(pk 8 23 0x1c320bfeca5f879de7b1df3e699e66228f6d0cb0e7d09877ff5bc060b3e01f34da727f184cd5189d375e0f6d65694fb4203e698cdcac2c1d98e6bf6d1eb68c488507a7fda136480f5e7b4f8fe24d79fd6e4fe165bf3c3347387ed31cd351a1ce4624d7f3d83b15694fd59346bdfc53871e7369ad8889c1d9a6f321bda5d798a9732398e6434f92ab6c167784fb64f9fda4e6e946e48e7aba5342487df)
(pk 9 29 0x3db969bcdcbc337c5b064c6d8d758b6b64d3b0b31c364f62929aabcd0d8fd0fb92269eac35b79be2423bce619a73652585b94c70471430ead6f9a43866be66da5bdf34d859f67b425859dfca6dbcc6ad64ba10f3e1914d20baccf669d0d8489d2d6f1a6d9356fa05edd8cdc7e5a49e0a8bf28d585849d3ed9cc365a59c02c8975c33bcd9477f157be72ef436995bcd3c4dcdf05b4d6c7ba30e42dbf6ded3d9d382b4e34cd5349344fc30951ebc1139fcc19bf729c3ab0c351b19a75bc25af0ecdb0934d0e1bf745491facc943d7ff01ade4389e7c1ced2dbb4d4737ca5d26a1562a4a3a8ce9dd262731f73bf6c6cbd94dc3be8d569a49534d5402d3203e6cb87a11a755f55616054713c9cb735a485b684f73e056992f923e63509ecfa99b5eb693edb59431152ca74d3552cad7b1c2dbb6350e847a9161686c7ddaf7f0f663ab68edb4386b6f1358f6cfe4700b4c9de493f4be53591a73558f24b862adb346367cc6651a1f77888937cfb9af5b4167c0fd3da673310b6db29b82efa3dc351ba5251cdb7f21f3bd0d848fb96d19b6edaf3fb1ca328da69a43643b1263a7cff6f02dd2219175ff86c25fa6c3e126863d9e960ef9587))))))))
(br 56
(br 216
(br 124
(pk 6 14 0x96887456c6df4d3facdfdce72c8ae8af90d0cd924e7227399a2b4a31f3e725b4cc44b7f71)
(br 100
(pk 7 22 0x94eb5d5d6d79c89c49e7251e894f7ed39df1c49e272f110a0b6a661394946661e79cef4db950db6dfc44fc830fc9e489f9e7b47d34ad2f11fa1f09cd5241ab3e5cc828d75ebee139f701f11fe504fe7be9de2f0bf6dbe0379c851ec1e3f109384f259e5f453332b04ef8c40f3f0a453cda678b7e51fe3)
(br 208
(pk 7 18 0x44244e821471079cc96241721a3c458a6a56bc96b566effe565341e713f10dbbdca2fd09241e259b1f9887e3a518c9cbbc13e6711c6dec1ee1df2536b08cc3adbb05f7d6ddcb35ed939c36ef9882739dbe82c2cc70f659ccd19bbc2f7b5bde74381cf66b5866a6417268f4971e3182d79ce1f1ca8747adef3b5e87cef314ce30482cd1a9fc7e37)
(pk 9 23 0x274cb6c13f3c86e79a23e6508f8d50db5e75fff5f5ed3f8520eb5f9cf75a96f8cdb4caea5a51b251bdb05bc5328709e488589d7d2f0bc4e3d1137a0f2701f24ebc485f3dc8a4a05e1f3055f85e9575e2432b20ed1d830c870e84e15ec43cb4cbcd69390abf0582bea59a9d6444de93895bc37599bdbf67b6d74e46432876195c6ce48f9bce7999f8d74547c45c8dfc628a64e5f9de0b34d5709d382c9e4d4d975ed7e4709279cefcb1c97bda565e70b2bda4b6eb347c94243b2692cf64e6daea0bcd6a29a9242fe6d2258b3222270baf6f59b422f71383c960f4f09ec5341f064dd7aeb633f18c4e5d14662fdb6fb6e9a4d3a5bf8bbeb36844e6b490f45e390abf7b7cec6df7b37efa4b34e69f28cd1c39c523af0e7db74e6db1c45c89e8c96a311f7d0e0d547b6e52cabea64fedf17a517e0bb66af6b7fcc17f22733c537ce6ba94444f7d2ecc9342929483d6f51cb79905c855f47b43914b739b4276f83d8cfd55))))
(pk 9 30 0x3f33968760d1083968bba488eb873444c2b4308c121b5e5294a6196f5bec612ace5969dd9e433bc73134d92f18d7747e93c83c9e1eeeb3c6d2783d06feeb3256d86ed79ce5ac29e8a308fd10aaa768ed1732d496d8db45288eb888eb7a4f311b58c1edf4f494ee8ecfddaf1ab6e92db018907fb652b48beb56c09db23e2b22673db1856c75c63364bdf3bc7ef840ad8dbc1e93049c46e8a50c3fcb033bf8c5627e6d24f40dc53f7db95e1d2180cef21c6a7b29c1759aea6ce611c559afc7ebf3e9a8f03545cc450c43ba0f6f5342be58cc7be22f702add5f9c43759a4b5c8e4a5334502954ee6b728b2df9cc363fbf7685bea3392f390adeb9d3d39b37d4e5287747ff84a1e5374b3cfdcac1718fe19299eee96f8cc5538b18da151e5863bab314e77ff1f9fb87a2f9ff1))
(br 162
(pk 7 24 0x19d2938ad8d2c86d7866641ec259cd0aa7eb416fc199fbb3f5c86969abe0a174d989cc0a963c2ec5017df078fd3678d81b0f45e73b5fe2ffe4309e2bce699dd3692bf5f057dacc943a7ee97ba0a8e2f82e1f3)
(br 186
(pk 9 31 0xe1a2225277730e88c911d714a529865bedea6b1869db6b4b5e3f39a48ffcda9ed5a8da106787c82b44a4424733aea37bea921929ba5bd21b1b084dbe9ae20f278c72dfa92cdc0db5e970dd36db29ce72edb57cb53d598c7494a1ae126a18a318cf5f0ab7496e0c8e8f49143d9a72e62921a21182e4fc7387e1ec193d765c2216fcfb7d4e7183d1e4de14cc3d5d6352369b30ce5fb96e0a5517a64f8770dd37445ce1057b883e6cc3bbf79e88a0dc9f83a831a84d341ee68c2de4834528fee272151cb7b197433816c6fddc361672151c45c978fb639c3a305cf117294e4edb660b7e6323ffce445eef1b0523360a554fe4532c165a17ccaf68f4f4aca8fea19ba4e1ce2774769863b6955fd20df65b56f185eeac9d38bdf531d172c8faf2733798c526f2aa8c8ebf1fef49f2da7436c92be7383e4e718966c4be6e84b2cfdcb5765cf727b08ca2a85f7207413bcb34e8329d2e0ba492acdb61ba7a7396a6d84156e8befe7b9a2a3c7e2e8fdfb8657f2970c2a2720a726d0aad90db660a44d93597d6e19dcfe8ec155523a3c870aa57b5530e59cf6588b9889fa8d34d45b)
(br 216
(pk 7 26 0x267f7ef21270f7ca5d24de941e73751bcba0f2bc94b43252e946f21c1494d9c9f87ef2d6aba775fb6e53297492b98095f3a72bc269b6790d06f7eb6e3f5de65d851e329ee698f61d6da3c94865f7d52497047ee1aea2624f1351e1bb79c8e2db59e5f978c3a74c17f720cb86e47afc3a6b3161739fa83e64db34f4bb245a945)
(pk 9 28 0x44438d4bb2d33885d384556f75cee7fcbd7eab6fa8b7ebaf96e52e1acc835786e213dcd613612713ca77c450c1ec6ba0eb3dfa6b3380d256adbae90d8f9045ccee530797c958efdc89cac287fe574d73f7270a0e9ee225f4ab3612de03633f9e83f75f5bc761b05f3088e893373973679481b1552717628bc035fb0c43976c6bf56c0fc23989ba48613ad2f8bc3b04c8a78dfe41fbc3eb49c2b0addd1169b4ba5d47c526f07830cc39aa91cb769372c3e19cef8b59a67a22c274d369e9cdfbade369782f480f2722476bb0afd04fe33c52377db693917c51b4d62a8d64e79cb405cf69d86b79ad3d7f2e926fe6cf35a1b1b5cc44ba2cd88851387672144eac9744e9e88fafb093d37be386fe69d0619870ea7a134d9756ec6d0a0bbe4f4885091b517052aa39a821bff2bf33c355f3a6b3149e1093bdcb))))))))
(br 72
(pk 0 0 0x0)
(br 112
(pk 0 0 0x0)
(br 188
(br 166
(pk 7 26 0xadaef6e1969fc43f39abf001cde6b6515a500f18067f3f5ee592ddf9616a9da233893dd2e559948744bdfafa769f6ab33a5a0928029d95505ca446975997a7b4b35ad41dcba4ee92f3441e629f)
(br 162
(br 137
(pk 7 23 0xb3339ad26cc133cd280b0598bfd44a02c671b8da41138d64473208fccf35556da34ccab41ea943d44fe69f8760b2db4c3c7612ad9bc990b80ef313b5c266a41bd47986955474dce329889d7adf97e3a767e2296a9dc1e9e81c73d989de6df8f1d33179b3d3d291381dec131cf7e491ba6f414794e1)
(br 100
(pk 0 0 0x0)
(br 131
(pk 9 35 0xd35a2389f3d07b05ac30398fafa8ecffaad6e0ec465ea23adb3facf301623b8718f5517ee9954079894a5fcd5518afd364a6a1696fe6c63709bbedfbd93d79cd0bea38ca9bcb73bfeb3870794dbe527b634d671e65b9fc0eabbf23af501a7adf6b1dac6f39226f03c2b626b3ffe603f8f9de7f6f8caeaa2d80223c2368ce02833fec16b0d37afbe99fcd692977d487efc83ed3eb86d5b0764f6f52bc4ad7493501b59439c6ac506b3082ca72bc1da4af503a080b1e9b11b8ee5a9da78b7168091833677a710a765e97f066b7ff1181d3d195ec4f778bf01c227819077cb30d9fad053c3491701b7daf35fb8d979b1f7a692067c62b2c446524de9e3f7f313da69a59e13ccf5df71f3bdd541b2b778ffa71acce92973bd2dffd849fdd8cc6570feb079e6b688ef31b9e60f4debea5178da27efc7866faead86b7e0edf1b7ff0ddaa6b15accc7c31f55a764f82d73f8bd10ef4d67daaa53bf723b63e0ff30aa94efdda740de37809593eb9b8eda50a4dc4f472093ce71db6ce7a5f93c50bb52b0ad30abd3787d46b2fddb296da7395e6aaf8d9ae5dec2bc6aab47659561a1b633396f7e82a4230c7eea75e9d379495eb4b70799cdfc6e191efc9e832c2ab7e7fcaf4107a6f6b96e4a9e919872fef599)
(pk 7 34 0x101673deccafc2ada488ddd9291731e93bbc4326b0d54780f045f848b95fd27331257db7a0afc236f495a6ced299c5ae05eea87ad52078310f015a07c114f08660eae04784e667679c4af29b5c025357c601ca7574c80c1ec7ce72e1d384a469cdab9fba6cc57a9553d9cf7c864f4b))))
(br 178
(pk 9 29 0x30828d669049c96882918acacd25b652f3208a731192ea8fdc130bd6fdefa2df30a7311ba56af663235717e2a492826cdca1247cffcf6bff6b6d24db036bf3daffe68929eee6daf9b61ed7cb41b2316ef33f7355ad7e7725621fb98bd93c2d9be492ef89e627b75576c24e73222fbab24505e9c45a66c9ddaa5b4242bb46116d462835712d131f2ab5712e688d66bf144d1446b32dd257ea3091aad5c3c5b110953d8c259b89ef6772ed847f747c379a26bf7bf18837d52d59cb12bcf7c2512bf6abcc3cfeedf6d96d6ab5eed271aeae35928bdd964294447a4c432c6deb374d07b7c79e3e5183c42677771da4dca3699b2e528d3c2867a35632703cc28ef7ddd985af66832f9139907ccc772bce12c75717dd3cb506eaade98eb31097a53735a496d36cd3f37a71988fcac61ebaba7baa3d9de4557798cadaca697a72daf3bf714dc8ff70104afc4a1183906cc51287aae28eae6ba27a629af883b49efc15054694768f4b7678428ed5081ca417c4175d842b0a02f89eef8d9ffad41d2cd11c771252f16f88e8dac335515582cb72567cb1473dab82b564dc2355d2c3a2b67b19496d6a8aa537ee0db57732f)
(br 182
(pk 9 26 0x72034b1151c078a27f339e19c89de9cb6c96784ebf5f30b93111bf72598a51897dec4dc7eae24bf7fee3370f2fa580c48e65a72fdd5b4d8fdc8de639b174a26c5620af8720a69cced23b473a6c5ccdc6911d98d508ae4c7518b613a4a8c9b844609a380164e1f874de7c390d661343ef69ce9a945fcf09c4b369a0f59c13973004469bcce7ee1d414b4d7b536e1b9137a9ffc6b00d5c9b0fbfb9fb8769194ecf497216547397ef3401ab84fe76609c8c05c8cb7094d9bb97b5e7f51299d840ed944ae76dc327ef0482239b3cc2850bf77f772abcde72e60a734b4d613bbd33e1c7ef37af8bea8c9c4cf41ac986ae96273fa6f1f4d16bcd570ecfff02c4d93dea00b55401fee11994e5577ee3f75f1ce2355e6f39737b2c8038abe47fdd7c230f23e8317decce034f49c6a7384c4f49caa8d4f7059e0a3708ecc3223e13f709219cc7b5aacdc339a6cbd41219294ebf4967f21866e7a520125abcc8b46700dfbf22555d8d6e10eaed74129c212390c94c1ec6769f0e1a57ce2e929bd4e983b5593c29bf25144a4639d7737f7f1)
(pk 8 32 0x13d136bfc9052d10adcebc9e36ca3014d2f4d82c1db6ecd94de823d687daf23b2ca5a08f52cbaa9bb0f4c6e0fd5bd42cc181f7e586fdc1d8747b47dfdfda05ce991d367d8753b799ac566729a6f41a518f96537b94d542dcf5897d7b4da31b791deba48596daf54b4de87c174f5f5b548c7b5f4a53d15cd27b3203224e727eebd41e74d36436bd9e71293dc564f0088cc534016c3f375fa6d2add0de5eb186e9bdf58f60f4b64c8386e832bd3d66e5bafa6a0b5c5bcb2392efdc064e7271019da8bf9fdd461b9fb8c43d7e0ba5a6a7a774cb5c2cf24bf155cbc4be407a52381c0cd891c05fd32f3519384e6d057cf8aafc3)))))
(br 162
(pk 8 20 0x1873f14d8fb101c776033d38a058339ecca6f084f71f62e1329e10dcbb4d97ca4c7ed37a9349b4f6591f4a33f1f13a012edaf0434f0a64deb002d3bd57d0166ab093d38cb2fa95e985f3a65b6e2d1315cf4e65fe17f718e7a4dc20f254139afd4d744b2ff5b7c075d4b9f55ff49d2a52426612b253080a3fe202b5fc233ea92efce9d770cd7526bb98ffe75dbc5a8297c4c447378552df2d064b5a5f30958b7ad0140b5869bcc58de7ad8c3926e5eb43edbbd32d00b2166aa3114a561154858b7a5c37f7079554bfd60b665167d29adfdf1f90b6dd9e71c6d77f74ba0cdf2b290792cf45f15506714bb7c1e4bdd967e71e75a7483c6530b0ec5da65950402de2022f8f)
(br 174
(pk 8 23 0x9a2f5df26bed069e935cc260cb111cb4d9c35f1ccb1877319c322687daee1afba4b544662b469e080147dec018f258a7df70d7aa6c39cb2c9dc7acbe6f589680506d227a9b991951e61c32df57aa0807eb4f5ae2c9dcc77c1e635287ded41bd36dbeb3dcd3354b32d62c67226df4d079dd04f77d25c769b16b1808a76f8f8b4e674cfaefa4524a6e9b6a88fbb19c96a429ba9b7a3cc3b9443df009fdc660b9ed1e560ca6d1eba2615bb936e915ade836d81d1e8ec3dc308ae9aad41f1)
(br 182
(br 204
(pk 7 18 0x21a1623822b34d84c74f4627ebecbd29cc40f77c3d24a5f159ac5aa4c2cf8f98fcb3fb846b6642379f6c71f7296529b7f770c5e7bd7309d374afc676bad4ecffbfb86ee45f3f078ef05c3f1)
(br 178
(pk 6 20 0x57f4b6e0715b5c5e834b9aea6cf3884c5aa67a009949a94be169fafd8c3743e9375ea03ba6bc100b)
(br 212
(pk 8 22 0x614923b07583d9ec71db4c8580b6c01fee6f597d1981ffdc07dea7e5ea021fe36df88c326efee4bf12845f3c7097dc63315976c336896020d65beded46f4956d346d0ec31c85bc4da13009d3bdadb2c85f74afc1da19292c1e2f3b406816f683b29ee86e4b993fbedc50cd9fb6e61ce982ef6949d05a692ebeca5cec5cfef66db2ec7f74b33f114a65b66d492583d866cdb4d8fefc9b4b6917add3dc560785ce9b6e51b7acc3fdced02ee26b0c94b6d9e5f252310dc80f9b23297b2593709284cd31186e7b3080cf40106980e14f7a4ed38b3cbe83297f72529b1)
(pk 9 34 0xc27247254ecaf964b722661c5c133525c129309d20c902ff5256a77c21ee1acd9b96a0ce24a5261d74b17afc5a260985cfc21c12ee34198e6714d4b5d3b9b6d8d4025d82e9b0f708adfa674b8642db6caf679ad064dcb250fd4c01bf3894969d24b53d76200259827b6642be08077469c6f618c60c435a711a7d73d614d9c260f291653614c7e973b43725679c75ca4320f16536c67a1f501738ef5b96cad713a1c6d8bb6529cb239d6fff1947e4ec6e6f58f584db6b301cd169d21d3a67b05c42dc5aeb3c252619b0c474e22f3a6db0b67ac948c19102f0cd3a611b0cb0bf1847320040e929653c2b716ef64d7d66cc369db8c271b1b58fda4591ac67622b6ba64a48db63135149fff0cd18a6c18d7c2f629b4ea300f7635f08c5d0cc47ed3b9250e59a45f6996bef1))))
(pk 6 18 0xd311c2e61873f4d84e09f5dd4d1163e9b61e0ae88cc3aa35959875c5789948bf36fa1ff764f404f3b058dafac467b84d137142dbb5ea2d69d4d43fc32c38ecc20fefa1ee972e3112f))))))))))),
(br 166
(br 104
(pk 0 0 0x0)
(br 197
(pk 0 0 0x0)
(br 135
(br 149
(br 169
(pk 7 22 0x8dbcd8cdfa7464815aceb382f9b0ca0f9177edae739870f4a9ac2dcdc75baa3e057ef17991f4139cd64279b3a369acb48f97bbd499ee15437f71b641f2bb5d1bd8fa092dabcd74330f3647d26193df3ce18e1955d4738048d8eb22e3ebedfdca0b7ff38719c572f2d5ff8cebd004843d9a16af43d23e61d263e864d6feefd71c559d5326cb)
(br 122
(pk 3 3 0x1933bd8f657)
(br 96
(pk 4 12 0x12dad60de32825058848dbf4f72bd260715)
(br 100
(pk 4 6 0x37a557edfa9b2afd3dcbd6a07)
(br 81
(pk 5 13 0x2094fc341f33a08b7177b1ed4dd90a89a5b8e5e8fa07)
(br 115
(pk 8 30 0x33cabc3f35a8a0b69ab65b97d7529bc5dd98e83e212b4c3207427d8e195b9c2d737e196e21bac2f99d262a7dbc51e53cdddda61884eb0b535aef341fe1c18f673cb1871d7cc4c1ffa4d7ee71d6fa9ff2ec86ffef63ed9d32db2a9c35b885dd958beef66198e4d699e99de83e2cb3a63ad5d4a6d095c2ba362d7863d05b954ae798af878f98f855cfb7856f3109d5ac2b8acd35bdfb4bfd1b770d6f34cae530f5fb3e82b6707)
(pk 9 30 0xce2d486573cd9cfb2bd2d9ff2a8858f83ff832b4146c5e1bb42b79ef79a6b651fbc45e41b9d6a5dbea0b9ff1e9dd7057e930b5962e935be0cea4d8296dd0597f6a7fefa21c9a556710d4cd09a1f3c7f3c2a99d6a532a205d7f41d4bc5f2ef8661cb44332bb2adcd2bd4e7676522e29fce6b62e930a762f06439e33b29a4c4eb655fab6ecfbcf3f1f3c79b3af43d236213cc86fa87a8de46c42e3bb2670fbcf2f82e6b2dccf433391b21693e19599bb87fa2f841fbd7cbd07ca88379f0c42539acbd157e8af1f0af6d8cb9e5e9697fef6b9357667a3e6bb0e39e4c422ec75e1c085533d690410dffa4cce7fcaa7dc1a77c326d764dbf7e884ac8141f179afef4991b2f442a65705617df56f2b97a0ebcf1091b0f45efd41fe1bb267fd4557e6b33da87bcbd26ec98e5eb429dbcd6f2b907ed4faf602e56bf6858f9ce41f2f7989857109c31d59dec1c3ce69cef12981d8fbdcb)))))))
(br 122
(pk 7 34 0x9a09dd7d80d1bc32ce06db284d69c39ecd363e42cfdf3974852c5e5a8f47a792a743c6006cf8c1f4664925edae2197ba9256e9d802be493edae7b806024b192a33902b754f79fe1e9b493c303245d8f8da0bad50c7d88632bf6bbf46dc65b97dacf38b77a7d9ec572d201aeb659bb7a2f05d9d636d54ecbe5b8dae1cd9cc13833f402192fb428309b55dcbd3f7fb85707)
(br 153
(br 152
(pk 9 32 0x636a9fe5f7ff249ac5e6b29cfff6c5786f3387a5b8d609badef733d1779ce98185a656f4f72edffcff79cbef6210065e927b84ca8ea9346dae6333cafe92649e7da9b67d106b4069b7e84dfb217c3124bd4d8f930dbd63e5b9ff5a9c6df5a0426d77e969fe3e8ae17e49edf66de32b1ffbf5367c39d313a3ddce5ab56caf1684bb77803159c3954d72a7f856bee1ff70eace7fc8598729dfa7b26f86136ba6b1f3bc642bb17789adfa2f7645534ff0997c3bf6cad361963faf1ec832d1f775ad5d3aeec839274e8eb065a7fe66efb2fcf0f47d1d4ce92323a80cd379f1f2490807e9ccdca82f01e7865e6d617b6e5a2bfa1529ca6c5dd93fdb710ea85433fb1d388569fee154538a9fe47db702f333cbd6a2dfd099e63215537b85ee1bcefee67b862af77ed8fb6e5f29bbc29d6b6539c7d17bc426d7120bd7764a7030f47b3d395d9d9b0c88718dc2b79864dbf0c0ba4fb2213ff33c7fe56936badc923ae7da856d3065ff18cbda10dcff82e9309a9c1a7fb8132b2a26d4eecbdccf7f89b5382e2b9fddffabf5)
(pk 9 29 0xb533daafbdaf0e6aad35531818fa0eb9e5fe6db90b35896f3eebd30172f3ec859fe9340a0ce9d69fee6df9de9e6ccf53108a91b05fcf639b21f5c35bb283ec5c06d75d1ad7db7099791b63e214933f0c3a705cce0d3aa92212f9d9245b979b67bcf16b3c17812b19e2b0f4cfd51098bbec7b5304eeb5cbd26e3a59fe2bb28e1ff44b657a0ca7718da6b99f86031082ef3f86ceb18da7fbea10dd1fba8af4db870cfbb8ed433e0f8615dbeca0dd747bdb8da92636bc06ce57978cf2ed26d94ff0dcb56f57a9c9241b387a2f6dd3b39c7e217d4a601e324ee9ffaa3d80ca76b8ceaf42c09ddbe32bc4c7ffdba6cad2cae15cd6fd259af3656cf21c645f3cc55194b683684e999ba6dd95bcaf30e0341f1f95cf3533cc872f0336a67c679bec9b19c5f6a5f437b8653ba41a6ffb88b81b56cf6f14ec175a4349c3019b6f624b52b8beef3877412812eba81b6712407421c343f1d77ce409ed74eda06c573bc34bece394ec38e1892d5376062b1ce8b9fdd8e5d925d7b38ee9976e9d7d604e84e9d76d5f0ac833872ffa76d85c0357f64b5633d830c34b429d99c1a57617ce729df602d7a0c83122ff9ce9d7d4ae0fe782be7ebcd))
(pk 9 34 0x1dd00c5645ce1d06ffe3f0dcb73b8c9ddede22379b9f6ffede9c38fc374b65b88432ba0953e185655fdc1b8645b74438c0e2d0ae565e0cbdc41cd3fd8c83e57368566844dfdc9aee2f29d9bbffa0c56d41bbea15896b6abf659fbaef7a6d0215cfab180bfd4c6af39cae17b182ef4e835a8aafd120946cd57fc08b40615f173ec542bfa7ef01b3aca0bfc8b9b23282e871ac573a6ca6cbef21c2be4c873ddc317afc377d41b093bb3b2481674cefbd7c055d56715f04e1dfb5a86c95ece70e1a504815eb4dcffd6a2f5f66a97bb2e33f4ff8696848ba4cc397a820e1cecea67ff6ac93b95c1559cbd39c06bad1bcbe7da4f866346c1ffa1817edaa024d9a15a2a5f00b87ae3fd8efc770afb79d7f70deb3f65b65a4cbfb968ce76d05d24d32bc0856379af9d3599de18759b5f3b97835ddcabd3cd8dad0bbb34d8f9e36f371cff2f97a2a89ba2c6c66f24ae0179d6abf387684925e6f786533b2ee493f38633747a73ed6f6301684065b8aab55f5b765acbeb675ef15cd7925d5bc3763ada179cee5f63ba7487c7d0400f1c575a2f5ec1cfd92f9bd46d7d15d8c75b4dce1f9c2bf4e8572f02fae5f89d06c5f17b6f3b743c6d7e06eead032553a0b2bba759d0dd8190ef7a0ba9f52b4194f373d3b))))
(pk 0 0 0x0))))
(br 151
(br 160
(pk 6 28 0x7fc1c71f7c8e480d2683eb49893d134ed1de9d46ab3b8a7c327c6e833cd69f63abdd6f02347df41f310181ed41d9641f9bc977e5eb9)
(br 168
(pk 9 50 0x3320c3ab8a0c9bf2497a93ddfa2b855ac8db1f169c4acf62164215f5c92c7c3d6bbb80496772d151590d8f8ae217d8bf2f24a90bf2bc9c7dbd38884fb7d48710eee46cf7b63ff95ce2fee2b7593d89d009ee46d7a2d2c7cae5a0688149545fa3a1a4f6ba0ae43294413729d927d9dc450e6b2d7d50de9671130ab0ae7fcb709feddda0c7fc04fb3ac939c06230ae8d9aee23ffbd3dd14b5d470881874fb3db5ca72390e2a22b515c46eede9c577a4c53e7f2781c329db6e534d05d8028e2741762e9b09ac3036b4bb25f3bdaf71d5b5bca72301988853cb49305dbd41f118fd2a36978aa5303619bdade7d9dc33132d568d627bfbfe9edd936da5a068396496f56a4385e4d4721df523db1dc965426834901bfbbdc4f24c0724feef61a4be09dbc423bcf9694f6e2dd70eec7cc6b5e9bf24fb21daf776ada0f96e5f777d62caf55a4f6fee16d26ecbf66990b79c3d29d3dc553a8cc8d925ac337788f379e7b63b97892b60c015e8ea06fd1b4bb10ade885a494744bb4d13a7f0ea58adf819fecb09afdf56da6b5de6210727636ab9)
(br 162
(pk 7 28 0x39adaf157d73d7d506ab1097d9a6f56c4e94e3f4d9ff3ddfa205fa7dab653b86fa89ed62fdf231ceb42fbf00143b13dcf65f13aaf0184deb422eef7e2106f350e03966dd82d8479ea7ad2830dcb5f52bd5b29f7d7e2193043acd1d379ecb6d0ea0fbeafddf1a86e9b1fa655b6f4ee5789d01c93f7cd57)
(br 154
(pk 7 43 0x3a071d645da1155fdd5b3dbd3885bd047d1c8c9155faf339d36fee4e3691846af4de23d92f401070468e075f0928b37155e29bdfa1d56dfdc0e47c3df24b0eb790c5623ae0311135f823813f3ce0ba4df5339a5aeb5445c432c6abb9176431aab6f11f94d3b0c97ac60715a4b6cc39cd0574be814d6b9bf7ea457)
(br 180
(pk 8 39 0x15a1956f97ad76ca73a090ef35bc06713ed11081cd76ca0738f4864494456e1b7a738b27179884f701bb844bd039dcd62bbf38a9119622bb2d731a874eaec88af817e494b7c652b9ee8344c3857437996b6ee92781c3213413b95ed73f4eca6629a16a7b9e8853caf56c759ff5f5bd70d3794e0bafdae6b8981cb4f7166ee756bcbb49afd379eefee07238ee07e1ad51bd7d10a6cb10ed603224ec6bae557)
(pk 9 47 0x1102f923ad16f43d0394c086642ffe034ec552edcc6a23d92d0f53c6ce711f17e8ad36b481c8c443ba25abf522b15d06736b91c0eb30980e5824c080cedb7e46ce72d4b44d3039ee357ea762a8cdd961c764e68f993c3223d211c12998a687e43bb2778da07279ed2449146b485a5b34dde53a7d9ee9bd8fbf5fdc5e36ad511ad8b373f88717a38871d09b923f475a4f6eca79d9532ec473d804a9241c8c4f1c3b37591ffe86ebf79cb189af2d871084211a3cd13c0c9d8d75caae0a786030f5e66b15efcf3fa96e5ebd36f90e888bf9277a22e2073b884324f3ec47a48db653dd6604c5ef1418ac75b7ab79c5d28eb9769db997cb5058ca60a5257cdea184c8e38c174a2034ec4947cc476e4f03864a6c6776b9fad41dd02f13df5c3d79bf4a4268976074ec32532d21b1ba43a46027c313a73b7cee5a7f56db29c4beb345056a7ba76c6531f88d5e3d968d5e6036caad8b2fa9acbb09a37afa925f10e89aeb50f65e9e846ca8094dc36bab6fa925dc8c775f2d10e888a7aadad47a976533ba6f0ea597a3ff3df25df8849d75aae55793))))))
(br 131
(br 114
(br 133
(pk 7 23 0xefaeff087c7c9263fd956d66bd5d65693bf7db74ed6a3f7d3892d27fa763d5b7765c3cdc13ae0cb9b9ecea662d46f5d8cdd7ceeb536d09ce82e38f559afc277c5fd75a976dbbf4047ec92f23248e8757f8740c82af)
(br 149
(pk 8 31 0x3acc2ca0e3d0eb4a7af781e5d68bc2aa879977670d4e7c8f0318fc09f8eb4661c59adec9fb8223d7f3ebd6a88710ec7c8d9f62123efda7a9bcc3bb32fc738ff5043cb95efabd3bbb066875ecfeb97631f31f738fe3c872ec06b48aaab56ddda8ca65eb6ceb9d01dc3132766741c7efa97646006e583c79ed32816f84daee197a3f63e210b85e236fb0100dc34c90ed517a082e5d805ae235f31)
(br 91
(pk 7 32 0xc9a2119a8cffef47d70cf68de2aa3ea7a9901cf9cedb6dcec9fa765e93f02135a386215a6b2bcff4ec172f406fdbb213438fdcb124caf8999fad9ddab7272e13f2cd6ffebf6db7d46b4ec99a4d325d84a6acde9c26752f8386609e196e6b039ffbd3aaceb9d10fc7009f65331f92d5)
(pk 9 32 0x856e30d675a7600da848a13ed057dceb1f2bd0eec86ffa2df191b38659df8908f3737e3cb57f93fae31ffd7da081b7731ad566cdc34b651d72c77478a72310b9c82337c7e7c025bb64b515e5f8de7d2c75accb719a9b12b61716bd8dade83ec067c1c3ea588d5633d51692f19b274d9b97a21f54e72d66c7e829a7e9191bd5ede8da7b49b5c62a65a8382e5e038192c3725838fc63bfcef2c25a16dd3b2f47d51ab65acd3f7c349a05ef1df8e3f3f64398e065a8ff9bc7e996f84a4fb270ceea31f5a11eafd9af34ff62edba763f0fa3bcb7ee32f5ff5a2d6b9fe9aa37edc716d04b5155c37ea0b1f19e749b342fd038aa9f35b7a2f5ace87d4f9ef8e4de173b2c666358e8da35f0c1b2b1ddd7dc6d5ae1a7c3aff85b41237772e4ecee3686e210841e493d11874f67fd2ee1a4898466323d7a82336746d39d46c4fd83b565b2ac7d00bb273a5b3ab1f66e1d0f4425b9b257b5c2bc033ef7fe86e368c5aaf7a6b5d66fb6f417493d95626035f))))
(br 111
(br 99
(pk 0 0 0x0)
(br 155
(pk 7 17 0x169ffc1bd6ab1b1ff11c2e5f3322e216fb0ebecade2a8fa13a3ac173ff01109b6127f979fdc268f00449bd358dbf1c2e9605dd3998870ebfddff04813e86621e0cf8ff35e7db23aa7c82757f9acbd9d88b64c6b07)
(br 177
(pk 1 0 0x7b)
(br 157
(pk 9 28 0x82d7559fece87ef739caf46f4b17d7767ba76ab472b7fdc6380802508d66605f6525bffb53f4667f7f73685b9991b216d95bd7416210b6099bc7d55ac6cffcf72f978d77e9aedf21d8ffdc991ba7ae3aacecd6cf76758fb38bf7fcdf0cc75bfe876fdf9aebe00bfcb4df4b1b3656fab6710eee7a72f4e9b7a937364d30dd88d1b002d76a35979beffc7fcd6bf961ac04667d15525bfdae06e0f8439ffbe9bb473d3a98ff00908d71e207ea6ba1c0da585e46476bd6a3f47cf40b25e5e99dbed621e64a6d70b737833d77416db8db4d9118da3ad6a7fe217d833d70f5df7b81b2213fff68e8747a7af3b5cd3ad29931f335bc33f4eab1ff6faacef024c8b663ece1fdff4ecfb2fb7d2dad56f2f4cf07c812a8ff8be5d9d60eb6c90ece2bed4bf5ba088457cb35afb6d4780fe8ff23bbb7ecee9bc0d8672f4cd0f9d9f)
(br 79
(pk 6 23 0x27cf79afb6709765edd358d8eb26dfafd8fb682e3caf3fe0de3796a6d36da5d8fb2335bac87556b7cb)
(br 160
(pk 5 23 0x391a3b0b6eed8fcb94e92e6f05d9b884976b154759f6b79d5e9cee5eaacbe67)
(br 161
(pk 9 42 0x1e25f93e8726f7a61c37612237d94c30fb33fd12f6a6796c61dd92aa47c020b8b66f4136aff41f7b1fa4c96d2ef4e7c389f1bb3bfe1ff1bbfbcf45ab3b589b6b95f2e2744606e378766fdeceb1fdc1c2d99c287b223f89d58fcde1980e00eaf5cfbacb656b15eb7d849c38fc2d96aff8d967ceb1f67d3ea57c1f1f6c7973bbd3aacea1f73e3ee5d36fd0afdf3acdf74e3ee0f84b384ea5e0de33bb683f17da908ced95342e09b56caffe70e3ac7e7f96d061a6cf657a4d7e3e97676d5a43e9790b34c8f215f58f86ec1bb38ceee31eade9e7cea7fdb24bff7107cbc9a02fee61c9f332ffac8847e136f17e7d2362845e3f27f65109ac2f3f99c3ecfb1f979bc00bc4ac9adfb5d647978867ceaab25ccd1c8de4b884fec5cef3e4734dbd3fef4eab2d7f4333ac67fee338dd9b696affc0ded4cfcad02f7b5a5a8ccfe9934c0d9d30fdf6b1b0ddcf8feff885e9c1597feeab2d455e9e5b63e75107ddda6f3fceac7d30c0f6abd5568e3f6d56367b88ed69b4caf50b9b4ffe0bc6e74c177647598719859ffe3416eb283eb4b949ad151ac4867ae5d9ae7e230f0f348f1bb1d)
(pk 8 26 0x5f009de7c5e9bf53e1c5bb6ce4fda9c7128f11a4f5cef3586b5a6b9af7a9a4d1a46b579f5997f7108386661d34ff01cce7fc24ff4d8f04afa877fb53872161eaee45cd6937d4a74bd9f0bd9f675a3fcd6be499356abd07efc230385c35cf8d747cf821d68a9ad273e127ba0fa65759fe8ee3da97c230b97f6f0facf3787aad6ca7bb373a661dd941f0dd90effedb093582e46d35276a578e84633a764710ad4d821b89f1f63ab1b7eb6e57907c3aee6bdf9b78f20f890dcd79a9dbb221b53f0cc33b56bc7e00f3e672619b1d2da0a6f1f613b6a77412f7f73dc3bef97))))))))
(br 119
(br 105
(pk 9 31 0x23796a9e7fd049b2436898060e3c38038ddff0b61de19173ec5a8e918b5234b01a3b4ecfb098f0ec7dc333d1a7c6f53c1b06d134a25a501bde7fafd34e72bc0dbfb84610e46cde37a4c0621e09046e61d07d9d7f77bcff0db46bc6f33806d5fa2f237d1b1f1ed5eb0193d6bbf44274d7e9bdfb63e57ac068e16c1b8773b2e6c8b88295ff7641bb5d7e7f80dcd67dfdcf64ff88f7d9967da68f612467f71185b25f65af379fdd359d0308c7fffbc9070f60e1bb6c3482e7f8fcd61d1ec8c4c7b1bd1d1ff470188fff721d028ec9a43efbdf6a26bfe238dc467b7773e4f9796a024d3fb90c93ec269e3c49fcebce83e164a11b887234f4d39fe7b7f71785b0ce6bbb3878f8fceed1cfd89b5cdb1e118012cab6929f4de477b77dae46f10773a5acc9de2dace61d033625820366e0ea6dfe3f01e69ff02ccd804afdf4d416bba6788dc3a6cdde22bfaaa6ec7abf40d80cd9008e9c394e83a1710e1370d26fa51f90665e73ec4bbd4f3583a21dae7f9195e1b9df7fc7)
(br 184
(pk 7 24 0x1361d475925e3d3c9072dc42038bc04b36f59cfb7bd3dc323793ed53b27dc311fec78cfae47bfe33a984f80e3d9c029f7c6d9b8857d675378bc071e21c5b0758da76fd1d623788cbb6763d37c30e9fdd3db53fe941bda5567b)
(br 160
(pk 5 17 0x466f84f3711a39ac7abd38aa06d36f7a8d7e1bc91888d0535c73584f863196ab)
(br 89
(pk 7 35 0x1184b5984d4e98642c67fdc481b1b53d62f141f6f825d90dd8da83e3ff97c34923e7c063145c4ffd355be0e6aaed5641f4fbc4027fbd869b5589768d8c59c2321cbb099fe923fe7d07efc67f79781bb15bd56369ec06f79764f2163e7fc23e39faa6b5)
(pk 9 31 0x7a74590dd93cea4f83917018877b2edaa31d723c4cd553a5ebea6b1f0e19fec4fee629e9762d8fff50253ad5470065b3d3c6f559e7084218de5e3d38dccd8f9d42365f564f886de03f64ab3ac2f55fe8ff0b9e9c0cd720754f4f3ef603a5f0c752a82746e9e97674dc305cabd70381b2bd67b01a6a98625e4f250098eab79de9d346da3ac5501adffdc9fadb386729bf5891b4f9ec4f36a6cec79de9c3a478f18a593c02c7ff556460d57fbfbb12ec6d0e93ffa073d92b865e3f4d11bec4713201633e7b01bded53fc7ebd0bf6bcfbb2deb54040083a53ed5609a02217ebc67d1cd74acefeeb7f1c0de7d07def3fc319f15466b7b39f6ec8fcbb71db74d3dbfe00505297a1d1b459cd85e6aa7c1cbd7bc174a9d849fe0b7fa3f1ec8c10e03aa1d109bffa9d8fd3d8f92d4c9619979b63c21d1ef4e1d013acffb86b7bdc2307495bd7a71f9ae460de3ca3965585c23279d60de0fafc3ac46bf0e8cf56c44b55a78f462234b41f47fe883e95ec97d9011b4ffbfbade2a9573bb508ff4e6711e19a1efa3fe1371ffd591ec3a380bfa7ec846f67f72f22efd10887b302fbd10f369941f2cfde9ebf6bc9)))))
(br 107
(br 99
(pk 9 34 0x37c3fe0ee6f34e9abd07c9a8713a3d4dfb31e1c3f1b8af8211b59cd4de83e7f87406be5988d07c5e12a313a5f29deca3478fca71f5bfef00766ce9e11b7fff50be4659e6e74c37130ffc09bcb97d66fabfb88d8fbd3c6f4ef1f7f71f5561bb018eb1a0b04dc6da82ffc03de9637550cd026e4e86f56b2db84dcab46d6ab1bdf00d4e9e6f8e8beb1b1f86e3ad5e2fab6d37cff118fc23756a327c0555085424604dcfc3d4fafeeb750bea6f7659a3c384a799dc37fc0ebfe2309412f99ca701899175a19baf8234159ef9872751e9d8a853766729cff01bd3a784c9afc2f80d6adbafafda3d7e9bdfdc243ef1c7e7fa648e3ffc32f467dea4c465ae3f2fae33bec15e8f6f9ed46b39a5f1ea2f1f537a78df4f9f08c872745f21c0d8f5821ea8b8be7e13b6a11a9c0137014f76532b48d5fdcff274ffad47ac987a8ddf508fdebf3edaeb70ff918fd263d5aef7046b406133ed7eb54bb5bf413afabb2be5b825ece98be7de6ef14c94e2fd984cc38d45bc116a0eb9e3611cec370e8f52bcbd338fff7a20ffd1bde3eb46137bd3b5863c381b1d661e3796d3a70b6f4e9e9865e99dc7343693faad327b9ac377eb879d)
(br 135
(pk 4 8 0x83036716ba66b3dd9d33a0efee2f)
(br 123
(pk 8 33 0xc7dd91f4b1beec3ffc30dff4508ffd1a761d03bc3b781bf0cb7b528f7a7db118836f7a68eb03fe1ad4d0e9fece97ae391cbf2e4d19f5dce51bd9aef718b863f11a6874374ecffd67fdc9b2c1fcba3785b7f73ff59aad2cbe5b86e5e05f3ffa0e26cbbb2f8dad47ebf0ea3cf75995e5f0dc0c03cb6b12d694661dfe439ceadb7d66ecb6cf8701bea41f7fde9c0e7b2d7fb9a1672d4fab6688726ad2323f1f27cfcdeade24b307fbe23b5e387e7b937bc09a35f12e7cd63ea39479d0bfbec4675a9fdc8ceb4f)
(br 105
(pk 9 33 0x3fd7df57bc25263f11bfb874266bcd675c729cff86711f029a7b7f71b6907e64c3b6e0de212e38ce874998fbfc5f26c1bf4253790633a373e7c3895427fdc72169a7e33b1ede2f4ffbec3e1e7d9542837b65684b591f8e1c41653818bf8df075def18fc1946ce33b1db729c5fbe9d8f57d6d94c763e9ea051e23ffe35f8eff1feb59082d26121ebbeb1b675ef7c6c6de7ce775936da1d6ca3ad9d41987bf134819f49eb8f53bcfd3b36ea7020bd7fd2640ed4d61b8377f700a0fbf5f55bc1bbb27e61c3a41f27f7a8e0df37674fda0d1b365aa84831fa2e7c396af65fa9c53819a120f9f874f663a7c2346c4161f0e1b81c6f2379f6ce41b7aa31ee0f88ca73ec59837836d1b93f7e7deb1db6876da7e837cd1876b961fa6826edb98e5397d041d7fc4d696a4d147358e9316a8df34f537a3a9dad29c245b04e3a7c3acecde2363f230015ad947d1d673aaa129c3a83be4e8374de82c5a060189f8f4d5a018ebde3fe875bc1d00d6bfc1bf4164dd91846c0c9d00c7e1ba9c11ad9303a83e43d198733a4caf3e1f3a832c1fcd1313fbef7afa783ad70b66f3d97f048d07d1)
(pk 9 29 0x2fcf9668e234ec1f6de4d4dda4df52bc3d5268fdf087fd83a64d73e6f7fb96fa3412df3b5a2580fbeb7a8c7d5a2d479bc27536d4de87f6aa725a68e88eb53eb7e5791b364fb6f52d88628d9d9b55bdd65f56d90edb93fef5f95e5ffd0983f5aab3d97cafd7146b50446fee5b84c0ef14d3da0f862d5bd1df1197c7e827f95e09b846e7cafb1b7594b09b37364ef6f4677d947ae3ac6233b373fc7fe3dc711acc759ed265f9ffd1ff86f0615f3e671d63e84c67e1a768de5bb8e5f0701e685eb15fb8ecdcff47b7a2359a379473b4996e5f413d84c75a68e88e122341f44276b67c8edbbb25f0b658dc8fd79be5ffa8074ed697cc3bb2ef01d9c264b1d6d8e99f84b8e3fd665983ec1f5bc073ff43a7682b67c1d65aff8e8af118763e68375bcbe3f4084a76c53c0427c6efee5e9ed05bd03a0c7e134bdf007f4ceb799ba3dfdd0623d75aa4def7b859a3659cd0dc8778b42b4d76a9900826e78abd378692dfc710f041b8f4b345c2f931fe267b91fbe9e00febdebf2fb5c0d9d)))))
(br 121
(br 80
(pk 0 0 0x0)
(br 104
(br 155
(pk 8 24 0x43c91fb20badf47e5b97dbee1fef4420775546cfda563e21c06d612cf8fd8fa04676a2d64bdcdead5fe26ade39a16dca705d8f96ed947e9a47a6f6dd358f84b6c5ebad2da1c43f1c9bc26933faad363f178d27f8932d9278d8759b9ceb5de9183a55c9684d0df710e262d09a8dac1d1a4171f9269b3a0b5a463644694ce2507013fe3cccc3a4dc70901bce3f4d2f91b55fed46039692ba8b7c7c231e8ff7b88446d9d4c0324d6a02532ec262ec8c03d088dc111b2d6708c2e17a4cdb436d9b960766a09fe97691fe368eb14e8fb1b23e9ea6f5f49bde94d5b07d6b0dd567fceaad8cca68710a0b1)
(br 162
(pk 9 33 0x1560351d7f80c819e8ef3d5f596a6dadf9a6b7a64f57d930e9cd43927fa21e080246b483f37907cfc085256cd359fe8293ce847363f669afa9762e42de7685692d804cc1bb58839aa600aade7776d0a5b2dd8fb7c8fa7a274d39ad9d5a5e2031d1ff05fbc74bf1e4afa073e1daf79c4647dbf3507d378bca6fd13a036ddf51fa6d262d6b411ad7d5e10fc708cbe8301b3a11c9ad3be3508e6ce3ebc93821ba6f41f1f8d2408f11080df57e9ac0e875ab48748fa6f41f4da4cbf6618fafa8723e9e9ac7e8113afd4d80cbe827f8dc46934deb38f01c8f4de47c99648f937accbbfac5bc1f15e7e2d0300de99761a48fb4e196d26ca8fdf2d2b36fe3e4990fe221d3d2ce0f97734978249a696e472c6dc5e97be1a5b28da33a984165f198fdbd7ed88438196365a9bb4b31f6c91f20cca7b8045a7592d6e5f4036a40874fa2b2fdb5859df0059c5a2c978376dd0e00802876f83c78b4daab2ad8847c74a6fb1f6f56af126f8199)
(br 99
(pk 8 32 0x477ba17500bf69bb3fe74e98d48fab6feee3f8a3c372acfc81671788111ad77efab329d3616601df237e914d8d24d0311d805e25bbedb130f1e38eedcbe9b79d5780b83bbf0224755b3090f1e38e88d66070042e0eed64ac84d1e7fe2f08d66128168f05f7cde818ffc66564752f74ececd43838e02fe0b98e2f6851e13036db12e873ff03acfc5be1a443e766b0e0047f21fd85bc7d0b6c24ffc1d2309a3c2cef45a067eefa21c438fb7c33ce83ae3b3a86f0742e0315fed4d9f0edb3dc4ebf489344c9b7d38e46eab4bfc1fb213fe3a036bdf55997c1d63cd091fc1f0b23334ece8349f86e5a12b49ff2655966b5d086e78818045ed605b23cb5a17563e4683f378979a4d57bacbd37f774ea6c26db97cffc4ea4c8acdfa2316cdf04dba6f016cccb7dbe745efeeab99)
(pk 8 20 0xd09bf07de32d1e1e86921db674c46df59ae397cf14a992223f3739e5cb475bd1fbf536933872dd379e298646c7fe85ddc7aac039a5ec7c2d4181aace1ce982e02199ffcd8079d2de58ff003351b0f4f73ff2ddfa3fe387ec7c026ffe919e220dff88485bfb9ff36da336f63c46c7db771d9d6b083e06ceb1f3dd024396edbc7a525ccda85e26cbacc7e06c7c975325cb26746912e827feff7d4df83e3f2dcc658b5bed625b3a067baccc4be239bc2981cc9fa0e41f4a6d))))
(br 99
(pk 6 28 0x776eb420b0dd8eb2360334bede90842550d25f50e1e9ee832fa7d1fbfb85536d7bc8b91118b4895eb51f67600dbcce1363ea3)
(br 122
(pk 8 22 0xb51352ce9ad5046e3721032bc3490e0dfeb00e5b3f60eb78239f01f893f3229cff81c4244afeca3616a598705e69f9993efb25ad56f3fd0425e71080e9674c461296d6a839a57a76e3bd9261f8757d6a9425ef4be3f0199a5b6dcaf0f53b0dd9c3887f44fa5cd253dcff0f4256a26fa67b84a6d267f869082c0e99415d64210ef809bf378cc067c3beafee284265f259f88d3b6db6e1fcd0dd9bdd081d05695e4a5e6f5fdc7e5784d059d63e217e85f6bef)
(pk 8 35 0x5f658015f72d6fa42ccc75bf67a6874768d86ec88664fe857d415bdc72fa523bfd205bd3fe4fdf4a70ddbf47d776c7d1def9e7672defdb8712cec70e4a5f4ecf3f1ffb8f63fd02fd6de7c4e9ce5f339ff0ea69a6c5dddb6f3e9d8847d1d670eb78837998840e5f4387d4d2a8933327caa3e9edb6237d3a4b02d1dbce47b6e1d63e333870856f1d6f8dbffb6d9b9ee697d787011294ed49bfdc49ef4fd32b49f2f92e747b0b8de9ee58916f7648d9c3ac6c956937374c869070f6f9bb7789fdd7c5a0e9e89d26da83a177eb3a3f09e39344df67f74d01a086ecbe99911febe231a67e7ef8e5f73a414a109f48584c90c1ff3b1f369bd2525805364b6f6747e07a31332dfdd7d16cfb8e7fb3a2179cf3df763f3782f7eda15bd6bc4af5aa4c7d47a6b6d46f39ee13251f88d9d63e83ef)))))
(br 103
(pk 8 34 0x7b19b37359286e9619e867cd33fed797cbf9a5ebce82350be7a42dc77f725c1f30e4fbfc962634266bf7f771cff17eb9c7ec92d7e4a2f10bf17b0ffbcef775809b97fbd332da1bb7e97a024fbec03123fc97375a10e4f802f72d34371ac0cc395e0a19ff78f7bd84d6be76db8e4a823ec43f0f5d69ee8d88de12ff6ecb6c17232368283eeb212cdcff4097ccc9fbe8019f56d3d3ed0283efeecdcbe95ef04819875a1325ebc9904933321087fda0f9292c3fed2062305935e50f891f18d90e83e5f3fe7d3d330d73ef3a097e6421d07d7e99e189e742f88c0dab67b6fa65d90b682d7e1bfb9376165be2f233d97c0683e4aada0899de8930e7f7d75a386978e41219bc6bad35a76b533afb10c9)
(pk 9 33 0x1ff23cfb423541f764f69b0e94e033f68d9ad25695eb71ce70f5b707fef578725cd56d687ae395eb6de3781bad6ca1bb35b6e1716abc429d91bd378dc376813d8379f0ff977ead9873c76db71ffc71fa1d1ead7968dfbe4fc95a6dd5ef78ffce9ae4394e86ede892ded62106e4b675550d278db654d9adffcf87493dd5b6dc2e4faf53b1023ceb6de92e1afd2c85eb9e79af7b7adf1095e1bb3a7e00d7e991ea0bb5c329f87b2db619efa6cc3bde579e361a5b74ecbd6ca7bab69327068224afd6826ced6a39ea4d274a7236fd3ec3a6b269ff364afdbac6dae1e9196a2310b4cebcb61c327666f39ced78f56746e6cae1dc710e9db659b14ef1b16eddaf7e19c1f018eb30ecdcbf107c75ebb3af69de43bde6b6f4f6b43a61d37627406cdd2e0dfdc3d10a088d2879e067c42f7b3a675ae57819c3438b24cbda4849fee3a6af8ce91dc33dc0c337fdfa7b22e539f6d705cbd4911898df3db3723092776a3df5def4188507cbd0e80d1)))))))
(br 135
(br 161
(br 155
(pk 6 22 0x7f0f6ff8daf239760309c9a1bde995eba474de432ed68b50e2f0fe3355cc3b86a323bcd68bd1e2413c70af9b96ece3b8dcc654d64785ca673)
(br 122
(pk 9 36 0x1d1cf75dc0e5b90b677a7097ec75a6f3d9d45705d01670971d062f7703ad4bb9d0ceefbe5aa39d4b520df6f1f4d355bd3a4d7591b7ecfdbb976472bfe85a0e0c99ee9980746f2ddae130e80d6a329a12830670119472362fe19fa014339883eea143c32a8eed600a237c8ff88fc594de5dbba0bced7fd2dd069e9290c17359ee753db8e3e849cc891c00bba1c7d998ab8f99d36bfb9c31ad6f23af96f123c44da82ac195cff5d398fd46f62e7feab3dde76739849ac9455190056f5d19e3e3fc457c077f5e9c259cce95db29135dd17bb9c72f89889b477fee54fd55ac6ca0b4187a0ba5b0c9ee7fc8d9fb6a7db654d71cb41943359cc8ef42a13fd04bb0921c1dceb8e0ea3e70e15d6a5defa4163bfff1994e19136de0fb07d26c7cae2a84c873fcdf5aa5b0d2020caec43f1c3bf8a0f90b63edf31d373a2d6eac6cf71d646d561371dd441bc643aee8ab19b5331685c1d58d9c796e099d3b8f59c136b848cc029a3adffce1c5504178316978859c3a381bb672363a705b2a0ca7070e7197ff3872364717963696e094fbd3f41919dd6b19d56fa9ff7882e127b4b6e3b6509a68bd0c5a6d39e3)
(br 103
(pk 7 35 0xc68241677f751ef87a6b398551b5c304ed4ae986ea70d6d2dcc6fb3f5a609df4a0b33745c75884d64de56f38fa70e8d0de3270c2aba82abab1ae95de2f606e5709b17092bc69e33ecacaeb31942ec9a832130131ecafd9c383005ee2eb39794e70d1c00dd17bb8958d07cd57)
(br 167
(pk 8 23 0x764be83599beb4662d2f3fd9d2cc0ce1adc3329a39be17026338c1d737f717c5b8e975a3663e956af4d3d23bc4197d8e7ffd8c190ebda1c5aad772b5bd575d107c0775bd632e8be3aee43bfbb1ad4184a08bb0baaedea362376a16f9b7a5e14cee8d959742f53473ea26318b4a84f872751e00f3aeca0f9d63a626439fe12832ec8b8ac6479954238c8f42b1301a0a51f6c62b065dc8729a0976cdc177387a53ba2bb1a3c2504ff66e5d90e035ab5e8355dbd2515fff3cd6ece33874c380d3d5bc17635591b59b427d8bce99c309f315cff04c1f43)
(br 177
(pk 7 25 0x8f8ae320ead282ca7387418068323656be7fe7d9c38ccff8a7733597696cf723ad437055665667087e398747d0de49a50adde01ba9d9c7c01f124c3a03df17e0f83ae633c30a9ff6f7f73cce65e0e8adfb21d0670e83e2bc0446d4e339d6eb277856f696cff8b4bd1e7dad5dc770dc338c387e673832ed2dbfb9ac375bcff15d6a3fe732f9acf74b67db42ab479feb78cb19b557)
(br 182
(pk 8 28 0x3fc8f9068296cde8c81bd3883e12d72dd8c37035f871f864e6540640dc73fe3f49ef6ac6b97e844ae1c677d841ff32b7e9d322feed7633996b8e20fef4643759a4cff7b0ac47ceb6a4a8215af8cd2d86e498bd6a827fb39cc895c0ba9844bcfd2bbb95e0bd4cf373bf4ff41f197a73cc85a98b507d7e1d5e237ba94d32932bd04a11d6ac190135833bd3199a8c532f7f70bc32c696ca812fb2bc3d23efef63638e57008bdfdcb59bda9052b3910aec65af4e670068d6aeec5096d5f4a67bbccd6519d62f31f45fdddee847c331900bcc1bad41f3cdad9c532f15ed719a0fa20dde6fb08afacce661d37a0f9ad26125a82c5cac772d0ca1c2ba5b07a32f117cbd74a6941dfefc30fdce8ad6a5e7355a0f96bcc2feecfb10a5b2217e33fc75c7caf0cbfb9b557)
(pk 8 28 0x2eb19e361e8fa1bb7ed1bc8b94e5d96afbbd380ddcc7d07d9d0dcb4ee8e2bd655c32e91c3d3bd07dbd4b62f176a73a9283d2b6a41bca774e86ec64835bfe82e78ae9ece712b1bff87a61d6983e3a865fe0dcff69bad4be8fc7c5abb4111fbd9e9d3b061d57c85ad58fad206c172bc372d9917d07c8e5782e5a537ff5a976f15d3fe4c41f414197df5674a76f7991dc3772ef1d9c192deff43399e2eecfae311b5a49b9927c371d6656399dd1)))))))
(br 111
(br 107
(pk 0 0 0x0)
(br 177
(pk 6 25 0x1aaceecea9ea5aff45d0690594e76464b59b21cba24ba5d5a90594e191a445e6476d2f1c7ec85cbb345a565df1437bce747b7ce682d7)
(br 171
(pk 6 27 0x5e1c752643b3775939dbe0ba69ec567b80eaf35c1b62e538abb2837bcf7818ff6737c027ff1d573dfab9e7f)
(br 182
(pk 8 32 0x3c532de99d636b581675f52b9c3a5b7e9acf12f019e2349e2e70ad95d68be6cfac1f2afb22bd1ef4cbd23e9325bec80875804643de0402f139f5c5bef175d459419ee670cb371597653bbb00afdfe3b25e53890bdaffdc66f24ce2a8b4f6cded2b535dd4ec924e643fa72adf6ab808cdce77536277fb9d97a73acadad6409d92730cdd55c75f88fb73a0c74e5e2ac6db44edfa61a4865af74e99755e0cbec5eab9ed9d39a0e5b15cdcf199fdb7)
(br 191
(pk 7 28 0x19d78c0874ff2bb6caf13a9e9edd921d26198ff5a95ce1dd656363e94e7bb5569260f81d339f59d123ffcc7f847ba57ab1372deb8b43a7fc872d507e49c3b5c3d3588454a72bdaa037880bfb9742bb3979361733a3fd6c187f81b49c9f78b57f95a18640e8f)
(pk 9 35 0x102f14d730ddfa350181b0bdd58f4b6015591e5a57b6e4864e6f136daf3c080c2bafc81730c91cf77ebcf07c03a6c7aac32f106d322695c32e73ff0aed3ba2a03307ce730ef3a6f4cb6cf6f13981bbb3640f1c8703af11416f19b1d507dccff83a9b739768f2b97e6a7b8572b9d3fb974bc4873adc5c734d4d9ee018329c1a5ae93479ccd7ce805fdcf77fe7975acfe3fcce11cbf1d29d3ddfefecf387109aeab30e3d43494f249bf4cfb3d857579af06034c8bc0edff882e4d8766b6c7fbc448069b7e9d30dd378ffab081fd490e9d31a8bdfc859f6d940dbd323efee1b6eda61c65109fe0f8aef4e813d81b05c3c383a420b90b01bd3beb45e6866e3b6a45dd6432f3359f0efd122fcbf1d7f7fdd41824ff5a24bfd5fd90edab466679f681418859bcd4de870b4cf47bf1595e53c981d78848ffaf6a96cff8b60c2be7815fc6fd9c7fa1f3a17eff19bbf890195e0bf64a735a0c87d5430af06e2b678bc57b5c3395e2cb5e816fdbfd7e76d7a71bbb2d379203435a7b6dbc534e735a3d32d5499e2e7ef))))))
(br 153
(pk 7 34 0x7f1680312cdc171ae2e2aec9ec067fe931e1fc53b3ec0197e7a65fdca715db70091f125680d954ec5723efeecfcdd5b24f649bf5d07c86f7b238e1cdedb9b268979af8d75a93b535e0470c57008cdb6994de2a5be3c708792ff06492ff132b065c71fdff75aa5d3f)
(br 155
(pk 3 3 0x832bcd8aef7ad)
(br 171
(pk 8 34 0xce2bbd1b55657bd883f9ec5c245786b34de38ee1a57594de1dcf2990fbe83e128fec8cf6f05c3adee472fbf43dc1f4795c0e732fa9a16e7c1fd733ddcd79304783e61f3daee3a3ccf93108cc2534fcbafe41f39b171f89975fe1df86733fae8cd264721c262b8fd106a948bea5f2d15d1e2f3f9dd2643a0fb5c0c4d9794ebf4ec36eec1f62e8165d9cc835afd81b29cbeb33fde28f4d30e9db1f4d95c56033b9ff66e7fce815f3a578fe6f4d0ebb267f8b6c73df3fd9b97c266747fbd57)
(pk 9 38 0x6b9ecaf7c57cf29a769b71cceb4ff066e8fc6f958e721bde21cef1064cfc7e1a1d7abfb99e0656945a1db30dffee69bbb5bf3c5ec1fba7f82139bd42aa848dbf68115585875c35a579a0c8b4ce7b20fdd5bda12fa3c3d4b67d94d66eec542027fed08eb1557ab3755cf6b7a5b0f4a757345e9da4def15c24ffec89bbaaf1756832ecda89806cea4d461d3fe19236b3093987a331e6ce8bd6f1e1c06b54deb817e6e46c8e677591ec6da011901a559aaeb78aefef343aca59a5f33a99be24375a0f0eb44caf1f9ff0640840cdba9bcf64397d1e933fc7e3ad069dbde2bb3a535a39fff0040c3d0917b3723c91c35a178ad28382f0371c2654d62dfd0ff1a95d9e46cce475d09798fd111dfc2e9d90ea4a76cde694ee38a97d1e932ebfcbb2390eab80ba0b0dd8eb41881bafd1d612b5178ae57a0d4ee79acdf15a2ee0773a1df8e0362e43a4c568f6b8088e7e539af0633bfcfe130ad17b871d1ba19178ae5d9edb68341f096bb3a4da05be6fdd097648e790ef7888885763ebe848bdfdc8e01759d72bf3cfeabadebae6671e6473d90e9341f15d06f797d9d5a96641915a494c54576b9ffb7))))))
(br 134
(pk 0 0 0x0)
(br 111
(pk 0 0 0x0)
(br 155
(pk 0 0 0x0)
(br 123
(pk 0 0 0x0)
(br 167
(pk 0 0 0x0)
(br 115
(pk 0 0 0x0)
(br 103
(pk 0 0 0x0)
(br 121
(pk 0 0 0x0)
(br 133
(br 95
(pk 5 19 0x972b04b899c8e092b91b4ec7115db75d5f7e8bea4d77b81373833b9d5d971c941254ff)
(br 87
(pk 5 20 0x13f7b990edbb7c92af38ad40256ecbf5e65283ee38488c7e17c1)
(br 181
(pk 6 24 0x2598f84875dcce8f4924c0a6c263db8f04572fdd5d241799fbc4a743a905aacce738aa43a060d25c477ba7f95ed7257bcf71ffb6e5603)
(br 152
(pk 6 20 0x54cf8fad45e7b499ee92bf21cbb38a0fc51edb8869610af91b5fb6efa9497adedeb98bfd94b81373d71cdfefd0bcbe4615399c48dba6e99e3375)
(pk 9 33 0x1794c90dcce43a6c717782057ae7173122ec4ec087e86025cc87920605dbe9b0ea04844363e5d84b7c8713a712a494157b8e1d471833f2190e672bc573f80c27b25faf905ce0e705dc7fb709b05e544cee7fbf2369720ef7c5faf3291086e5f1f9076f745b9cdfe087bf776d97c069bc8c7496e6b19a5c8e43b656dd06e6f720c33f0cf62f0095e6b3aad48d9efe67f1549341f6ca54ba3a1f95ce617958cce21087463e218deaa8476daa370c2163eb73fd7e10580263f75ffafa1e8243a7fc183ae19f7bd104bfc36f9fcfb0943bb826d4b546c5711bfee0e9999c5f17ddd6f075cc3fbf1999e24fee125f10ffb19cde3a885dabfc46005ddec7f7b857bbd184612733fce1e3e571fcf4c49fe47c10dbdd5be331b4bc5daad379fe83ede9c384a8cee01261abcfefef74a812be9ffec41f12fb21c33f39a63e9fdede7fbd39fb7562e19b9aade678d1b427fe1ec1b868de6737c8cfdaf91b15dc548387e2f7006fcf095bc7bf4bea548d88cce439c40c006ea920f990e2fa9c5fe191b1dfa4e1c46f5f57852d9cf1991dfdcf73a904a72b33825be4721dc37f1fe572dc06b5fd96199cd057e6b3d8adfadead5ae5f5d388aeec90e8171ccef309a5)))))
(pk 0 0 0x0)))))))))))))),
(br 180
(br 185
(br 134
(pk 8 26 0x9e53179bf2daeb310cadfa5b84bb2e6b70cdf5980ce70e94c8db9425066715b5d35dd9e1cf1a5f213c3fde133de94896b0a0b7d3481638748e354f4267e2b6784b5cce3b3350d661fb98e72626b3bdf2c83615f7494ba4ddc5d0f4b875ae132364733848ad6677c79171056860f13fb27710f3d2efd0ea04a6bf6b887260b9866c7ee182fa92cd4678f3b31ae424895)
(br 133
(pk 6 31 0x129b832a2102e06df96ab29d7401a31556682fd459691d02134925e16b857bc732d2854e79e20e12b8550c5627)
(br 137
(pk 8 31 0xc240df96da551eb1aa05c32f4c734632b72573f93ca6e8b50664f14cbec14edd3f9c5269a4f2acf80306774ec4e9e81a3a15d88b65c36d723d66276d2ec2b72d79a5e98d3c66827fe510326ccc2872187d8ae29d0c870197a770d2ec0dacd04ff7d5ae2ec0dc25e9dd6682e6e8d40d5ab509e2cfe976d89fbf620cecd3c6384374c6c49e5a9e8d66a382ef94844986c939c878f0848ba34a705d7e9b25d66ec94160b81b3fc8e53a6cc51e07721a772d4981b042a8ae47c8dade905804a4061642bcdbf087f447cb54e5f8ca47cfe037f9351c2b9a8a57622e53bf41b18d4e994d0365b3eb301b3f484ff627741bb9e0570f0d4f8acbd4ec9e330091d2e520313a5)
(pk 9 37 0x46a5a6f437acc3a7745b37630cec73e250d74d7e7fa6b3d04fd14d2ad20d264b3e1a4fbbc9b53458cefe96811ab7c47c4d46476dacc247ebf4d4de091d01a191bae2533a7c1afd268567f3c4d6fb867729cbb3d2fff8adcd01a05c30e91c6a0fe5e595ccf15ccf77e51d99a15d366dbe4702f3e419677c7741acb4ed2dbde6b2d6ba6f4099f360d09a7dcf96107988aca49e2512f6a52477e9296a7e1b87eb479ff6529a240229931e4b7f0fc96deeb256c7f971a0dce18063d1b84124a5bab62deccc84a9bd84eec6931e8d2396bbc1642a94031e932ecb56f27a2cff364bdf24a5d16262666f7e90efaacc559b81ccec24bae092b14a4dfe45df843a5bb2010dd667fb507b95466b3b23f31a05ae5b6893f96c6929aee19288759ab63ebcf1a79c9be3d067b9d47d9646d19ac8d812d35d1a7e3dc8dfd0f0cdff4abbd4821d2f1fe825fd662b2ecb474633f771dc553c0f10ee57d75e2c1243df81ec626152348d53fd3f9ac9e8b09a39697fb1308d51a060b4fcfe533b81c26b35fcb33ade9b7594966e4f3ffde824e71))))
(br 95
(br 134
(pk 7 19 0x1efc6c774fd8402b33de1e21b0cd4183bca074697cee39c79e440f33a34f69b4994dfa01159853c895318ac9edf4cb3c5448f79af2ae1a1a6b94eac2e44353222295ccab47)
(br 102
(pk 7 35 0x4551b413703b5cee89eefaa4cbb3f97e24ff25316f4877bc1e53412d0da0e9fa4d843f8b1acce5426073bbde446b7f938895c731fb88880cf62ab7a6201096b92a08aa1855d49ec6ba9f068ece3254f834fe8d41479cd466b7e9dc0e4790ecf206c1e53accb4a75e375467f4597c0ec2627129278acd)
(br 96
(pk 7 26 0x222273bf7bc1a820f35b5c944ea53e291415dc142b9f3416c683d05ae8f29b9fc3a035f9ff4589493bc6f10b909b7792e8a72ffcc4be8d0696a0b5c8729d1d65f2784cc6ac0ab7668a934eca5efcf12df2e1c37621c1792fb7def4ed7e770dda364d9509418ff9fe3)
(pk 9 42 0x14dfc59dce73ecff7eaac574ec06b78aa1ce2ca526dbb7c87de9fc92f77d46a5a899c227fb7a7ba4cb43b84fe677e8ff5c421262cf7bc949e0f3a94d0456c61ee5a87dfeb5cae307a7bb7cbede9af059c9b1d19f863395884fe4da3e2d88a68d2fbf4fe9d98e21b312ad25b6f9f67f0e9ee82b5153ab94c729cffbf4428f5b8aa3f71be8c5ad61fd4d1c0646f0f038e77723e4c26259231c2f797eff224e089f9ce778eb4b67edfe2a9d4a69dbde673fbac9ec06cf389884dfa0b1b5c950d74c27eb118dd1415867c2514870d008fca3d3ec373750b6ec7fe4e32d64b711f098d3cdb7f159c40f4bb0dd271cb622e873dd3b0ab668252832533c1c5398287826e1d7bceea35f8fc5424a73424e35fb5d0cc6284dbcf8c5fcd5bd3e67abba8f16eb94e15c5cf2377c2bb3090ad298fdea32166b318f43ae7adc7e268aba3f6fc131c1881bae615bddc33190cb5ef1ffe80d439d82bb9d98b227f0ae14ea7b9fc1c2ba989f9))))
(br 215
(br 137
(br 149
(pk 5 23 0x870d4fa056a6c661b9a75fae976816829d805ca3a7414f2f8bea4e70183e68752627)
(pk 9 35 0xae3a8684d3282fd4f81b21cbf5394dceeb340b139f67f4b81c9e5a339c40e2d9f613b81b16fd02bfd15d66e50f50386fc43829619b108606bc5362bfe8fd994fcb27e68d7afb1c83f8d81aee5d82cafc987e8685ceda739dc437deb13a9331c2131fb84fd1657ceeffbf0396e310e9e8e498e8219a7f493b2d379a6705daf06beb76da0f15cfeb3492edb56a761319bcd036ffe365faedc8058e3f98bfc7f80179efc0d8b59db36e4a6cbb9a2fcb31b114bfba7399bc9ab31b81a2b93c03fa1d398201c4eacc425929d5b01b5eec8ca4f3fbea525da4b92d6da0c99dc7759b8e78871857cffbf4127edc10eff5e964f3ba0b0a4f5c1e82b859477885eb5f27ca735c60334e10febeaecdfb927c1d0de8277459493c9f069a77f03d23beb70dcafa8592bbf017c6be56c84f766e5d9fd04d669d16fd72532c19bf51f765e2753bd041e7f0093cee52632ba160d4555f728252fb1ccb0b3365d969dd25060598455637898e9340b49db2499d9e0107b02c422b19e57493b25d865274aa14ef636bdbdd84ebec2bf292ca76bde7491546a9f34e8168f8c7d701a8efd8ac0c2aaaf6f18557f13efd9f78c665aca058ae2c40bcf5249e66dd))
(br 166
(pk 7 30 0x9b05d327366e0363469d919456e97449dc3dd2936ee793ffa254d2b235fe4d255a252d09539762c7b9300ee996aea6b184ce72f907f13ca7c551a06dca7f97d167743b083c8eb33893cc43abf)
(br 162
(pk 6 24 0x391515cce92779dca60f3fa65bec29a4a71297893cbe5a62b35f8cdd365dcb313b9c4a4565af127dd)
(br 135
(pk 7 22 0x16a5bf406671f95cf709459dcfe4b2a8f490dc02ab92defc69b0758d367700a48573df3c0e2a4b7312dcbfd26c0e7745ad0744ce1bf9ac9696e89c4d7bce74dade4391ca709e32ddc31fb6ed74b43)
(pk 9 35 0x9ec6670fd2a976341632a7bacdb75fb5c425b9ffbdbe670eae975c41795c2473b2c2ea1cdd9f7a99ef6bad3b3028633cc99edf0ea084ae8acd85a3899d74560172a1fbc8e94158ab98c67e032faac8f9ce0767804d6e54d9cde22fbabf610ff7db70f1743abf0f099553d80ca705dae82072fa6c952ecf23a76131a0aa1f0c716166ebf4d839eebc71b372365da197dca92011697d4dc301e3ef08050cb406ce6fc6a760718f0cb5991c2621eba08a6969467a9b9a0e684b9fe31539d065da083346ade1e133d9ce934da3db70e8ad04e6d74f238499d9e5377ab9fe52620ce0f0d4a77eb0a2c9bcfd49c3538f961fc692ededba48957c67bf0a819dc870be9f342a33cb134105424068fbea994129c876fafd1a5f49070c32ff5fe2992a3934ad8c27a5496a44beb23e3da1d379dead88f84c7b6e7e94bce9bb3dc9e3d4028b156090546263593d067397c7e7b94c745370cac4b7ebde32fddc8ecc2d9c7e95359ff19dde0de087aa1d379ffb6e0f1b546a4bead8acee3eb198c24fc3fc31a46bb29bd2dfe0ac3d3f9ac9e5f8d476212cd5af70c650dccc4a2497042a42477d5b74c90e9a776f9fd8d1abf9727)))))
(br 65
(br 166
(pk 8 34 0x1cb9e5bb375a4eda7ba416920b9fe8201ba38974597eaac3fe8ec725f3c0223c98ff4d9f268af2453cce3bf2fddccf4f5998d69568eb53fc47fd3095402e1a4bdab3bf01874b4c5041e774380f2651d2e274077e05c420f22e3ea9d6a7bbf50667c9a76cddc33bace581ed607bf98cb4f7469ad6a4f0ea5b21d669d9c4ee9741c58a0a0b7ea443a180f41310360bb952d0e1d074c592edabf1ea1b97d75bff9cefd4a2f3981ca62a3f09)
(br 162
(pk 7 46 0x835f6ca275021d4d78bbb3d94f7e63994b4b86e2149459dd1d6a6721cd6520f478a17e6be6e370cce3d51efa84d1bd7d321b804ffcac9f67b8bd24d677297bc8715e7b5cc4b429d7d02d029a7b0dcf77ff13a13497896b082cc9ac56773898874e71790def4bdd3f9753c5702c9b303d2a6c06073994c7e2adf)
(br 137
(pk 8 39 0x16f2d35f5b95d958d94e56c85aadd966ec2420316ec74b61d25bfd085ade4167ec199c479bc661771de09ad6a7f0cedea371a78c72d343c9ab4969b1e5d1b8477738b125b5cff4133cb840b05e3b4c9568bbf71bf7ade70af379363cbab5042fcd2d970dcd677315ae78fb67a2cc4fe8277012fd48fdc21d01ab6351f56a8267313bcec3ff0d98be4e0dc871482eb500a5efcee0f139adfad741926307874eda6b3f93ce2d745a7652974125c23f8c859ac029db3735459fc9e712913a0afa496957b7260372ad357cf78d16537e5ab301a5ad504c4d60f4326dcabf410e82e935986e7380cbefd13a5)
(br 133
(pk 6 23 0xc23f01178945c69520406e67f8544c96cefd2d19d291c979e82d716a2a5efe297b802772377452e2612b92fde55d0c2a5627)
(br 131
(pk 9 31 0x6bbfe5a5363974d3f2dd6a0f1dcfacd1a91f3bc8ba4d1edf4f3d94e2f85cf735f09bed66715984b53e35be4a2145b373bcf6670903b5ca74982e2b47d99668739c1492cde0f3f46df8a937de5fbfd36821323c4f2a991a96efaa4c9323e1e7f8f62627f596ba6acc27cb818a635be4b83cfb4ec6b072169a3d5363eacc973adfc01b586edfa4a9d884ffacce996e07e18a4521e673dd369dbf5d65be2a884e9929fed40328e340db373d9d349b865b99c0eee79c2f2b16bf07a21ed40e7e9527a4ccf84c2675bd1a83279dc7eeb2a61fe5d1cbf1fe3960483d1a51a3d3762a94cfff7a4f03dac8d011b475ad4ab86250ac37122344bea54f72fc173f3f6336b23c74ed4d69b9bc35898de02e259b8cab34dd94c858fac2754b412fb866b6bb39327ea3c49ff9d43c5f5a4b8b520ccfd166b33bb8ee2b27a3b1)
(pk 8 37 0x37c9a387710fc696d36bf3f55a766735934ab9506352f874dc57ea6736b80456b326cb0916a71c23559a5c7e3374f09a0bf65848537bc9e7677dc5fa2f0b678aaad79aee92dec965d7d9ae6cf19331a5cbeb5bf1c474cab98fb0acb885978484d361d7eae809ef13dd75c63f79cc54ac9b6bad4303ce6e54ecd6b333848adae969799135bf852c9f1a16a687a9e80dca6b39a6cbe74dfa0bb7ca6bf6ba59facc249b741c53039f69daad7e134d4926879cd28e28ee19ef4b339cc5efd009c58c54273cc24f2399c3a7300848ad9e2ab36bbbd5cff2931))))))
(br 35
(br 134
(pk 8 31 0x3de6796ad97c432b6dd028d2d10c3c8de533e5c674770d36a629a0cfc5307099dd25c8bc8855418ace6964759b94fb70d565f0f4260717914da76e708044dc25a8e210f89d6e86dcf4ed26730199ebefd430e2c334bb0939bcee56797d56b41f8ea76ab01a097e34ba1716cb10d2cac0fdb91af7cc8e25e261cd2fa3ce6db9682e02079cefcf7eb97790713f398843dcbbe3005cc3d7d674d5b47d321d4084b5cea009859e685e2631b3c681cc2e209da98609dc710f490e384fd368f72fd4b8213f44a87196127340a64ea8f2991255d128e7743c5f4ec1ecf3ce54bb039dc3aa1a99ae7738886ea8fc64ee648fbc8e17ae9ddb6fab5c959c3330cb25e303ee88424b48c6897be8edae823f28cd4ee753986beff14f)
(br 133
(pk 8 30 0x7238a09848d84c477f293ece2cf8d1ad3b2b8fbfa8d4835a35bdc834a7e770ad72fc5e2145b94bb7a012930b9dfa61827b8567bfc73ba72562df789c47c4afc874d9cc027b97ca703a9358845b851682775d722b9ca523bf401cf0a8184256235840e775d4de5f41558bdbe46d4b8cb0a89785496b93b8ac4e7b906f47394a130aeb92e0b86cf7bdfa976720cdb52bacf15cfe7b9f62b43)
(br 135
(pk 9 35 0x1359e368d536fdba67a18bdc37bcbb3e5fa9cba163c675d0a0709a69171091e49ef4a155ff398d72f2eb3a49289c5614429dcbc10e80c260b86ed71b51a9bd3b038bc42fd4fb6ee189c569b25df02a399e58ba1abe23c18db47772dc9708bba91ee88e280e154e0b1a0a41cbcd20d4c15dc968f2b05db2eb992e0b856bb7c16086e9bcba86933b9c32b31b981a0e5d9f27fdf9e41a08f6d7cf23a05569f4de0701e5b944b9f2b25e344b970333c86672f0eb2e7fd4c2b4ffea4a52b843c6bf2f81d05ae73418ad2cb72512b32e8973dbefa87566d709b6e92415a12fd1d5cc83967701b9ef703804fc12aecbcf9cc25cd33a5b399f61243baabde92fc32d03813742a4dfa076dcb45f2407472f89cb1b777f0674f8af748347494dcb92eccb45fb396a1b86771cb74513c599f4641a5c41a7e5874971a25ba4bdf6325efc46d6f82f7b39fb66d73b81a2ed290f3c4fdd9b08f2cbb9e4333f1a0dc31b47ed796c33a52373d25ef7e9ddff1d4867389d0e9fe3f6359b5d3e962609b98435f67a041a4ad711c4d8dbe4edcd36977bcee39ed9595)
(br 131
(pk 9 34 0x2340daefd5186eb3358b5d7c681c1ec2b50d9de47c5d85c7ea78990e6735d3449ce4d2a00f6a54d6631d23df6387fa9ee1bb01ff42aa447a9b30b6d5ae1d23d1612030f469f854a47a1df1daec473f9f45aa963238aadc05dfa5b1e5d91d340677ade8d67149762a670391f0cb09e7fbe0741db32a6b1fd6beac6922a84d260b2a5024381d1e8b6dc269bc06539f65a77c2df0ddec24d1f4b8bca73b680e3cbb4cb7df50e96a366c15039dd2ec65a1bc780f529a7fef1c30780c265af7a486f1e0789821275c657fc9e9bb0191cd60f6fb6e1b90ef781c25261363339ce82be0ccc23ad7969afa97cb5fe7d48735e583cfe5309410991d8d352f7e612b0a148911e584c033d84cbb0dd25d96dca8677e2b1f60e2d3d91f3bdbebf7bc872dd3652fe1fc6b5d05289bcd65b8fc7b35a356a77b0998be3f3ad196a1e1f97d69fb8b521d02528fdfd3b15425ba65e4f338eb3fe6b5a867d7137acff502eca6cce7b123a67e094dc12fdde05c3cd67fa926ccefd8d02f1bc2f278e9501715b6774c8d3c38da821d63a2b2a5abb6856551d37384c1e33f29f67b9765fc60d67ec6a5dc7708dfdb5c6837a8cef66e7f413592a2c6d27a3b1)
(pk 9 44 0x1349bca472dc96f374da4802ff2695c56fdba8d4cb6e1d21c0acaa3391f1bf4b7ba6b3f65b4ee58d6fe8326a4906c2ab1d62fc6f3a68e9d8b72b70cc285a2c9ace22efe7fc8b6b5adf97e2b7ec1010bc6929a8f06ab0f4577645f24d260c061a67bf2d31b16b81d05c4ba96ee0197d2473e100afc1f66032e34741dfa4e5c3fefc9b75ca965f523965b21d3e4274eb4afadea76fda643a218c4ab56d7c85fb0097667bf1af479bc5716e9b2c4b3fc856f76402671a0b7ec6867bf2b1762fa9e0de5fa35b60158d81c0db374f98976170c66a3e5c05b2a97e1aeec84174bbf7b29e78de6d8dc0dd1e4ccde4e34d975fc217eae96ede835fb70cd67f0dd36921d26dfa656a9d8879f4b0ac0453cb93f261e49520043cbb24e5c43047287afeccdb7114bbe7838cd6ca9d98ecf5d0093c1d2696c865d8757e26a9cfb2905d362cd0f2edba3426d7764575d0e20f2adfa4d326b0ec917c3dfd26e080d28a2f39a8c247e2a53)))))
(br 134
(pk 8 33 0x1052c24cef170d7e9d97d6633155fad741a48fcd7c24d67b866725610bf9e97962b4300984be3f5ab3d325afd05df6318783904bc41e3e5268f268943dcb989a7eee633aa0a3c7e8315b0a64ee8e13224b6736dd32b340b7d5b490dc17478ad068d1f96b09859c88bc2607ebea67b2d78d53d3de3419fb84bbbedb9742e9309099cd9eb325129587b8984e2754ed069729912510824dfba1ef101e8623621971ce591db88fb4b38e31297e3c4a8b9dc8fbc4a4b71672e928fbc246348e9e19c9e8617cb0dd8dae9b49b3dc9ef4456973b9ed1e1583d2d1e53493a93d3607cd5aafdaee48b995)
(br 133
(pk 8 30 0x3fc4ca4ee5f729700df94e5fc1789fce2dbb3c240762f0906fe5282cf075c4fc8bfa8d4c28dd736eb47f7b8022a942b74972b0a2df78332a73411de8cff80cd610b2a5e7b8ef85c8732a8d3ddbe820351a1cb4f79dc85fa469dd36e59c571543fcf1c3522133a2c575d6780d1a29c2e1c3f722ba51583a1f998d505ef2d3391b15442033bb88b5e51e585254573f9f67b8ad0cbf27)
(br 135
(pk 9 39 0x37d3780dbf20afd1a8e084be560d4ba52fc7a0f7f49733a995c534d82129cd4b03a35af79c590d4987497043d21dd13e951af719c29690edf6b87526fd7bcf71b879d4d279f240d124f835dcbf7300c2bb275469c3bff8bc176fa5c979af786e0d24e7ce61306270081abf04286153247d1a9bdae10fff05d263d40e1b96910869c38432e3b3366c0d7fbce4726cfa0a59dee897ba150b16a5b98e6578c2d3bcb03b3c2a5ce692f78044f66678f74a4b430ea7603c1bf5043a95d02994fa38f792127739804fdd901a048fa64374d9fe53a7c870d2d4492fc34de936dcfb17acc3ad70a7765976342ab98e68e9d8941c00dd598745ed7239ce497cb497fd25ddc4e15fc6ddfd1a12964703a765f41a3c4e2b7e81b9ed64ec5f4626802e67db5c478f46b949f0996daeca7a9d94ef70346f2e419b2f9697451f6d70b8cbad74b2f968b64a189e2c5d236bea2d9bb180dfafa94ebf6dc9bcf12a1868b782b36ba3ce627e3dd9468fc250ded7599d32520c02fe6b634b8344b749f7717e5b19c276527ed4e61396f795)
(br 163
(pk 0 0 0x0)
(br 131
(pk 8 34 0x2f3f4182f2e7b3fe73bea5b99c1e1ba8d661323ec22d4f3bc13d6949fc69ac1d2a5a99c1ee34aaec219a977d4fac489eb447d1c1de8fa6c791d6f299ab192e74dfe588fbe7e8fd37de2cd3d7c9b043dcb01a692d1f265afab7cbef7bfc4592f5f0df89e565f8a23c9ebe530980c42974b12d3d6a50ff5a937c78f51586e032a5a59c3787acc92ff529db7495fb1b7cbe8213363b84f56e8f12dba6ed1a4699ab6779ff3fdae25d1e6e25b7ff68d4c9d66f0252b5d9d48a43f8d5a9d4b54c423df198caa23e7b165851e1ba6d663f3fd049efa9ac9966e652091f2cd866f4c91f364df59965f879167f9adf507edc1e94a523d0495d65027fbbc3ac9e3a40817129e9fcf6c2a310bea2f8d1acaca80b76bfac28f099acce7f458a93c771ea3b1)
(br 123
(pk 0 0 0x0)
(br 119
(pk 0 0 0x0)
(br 159
(pk 0 0 0x0)
(br 174
(pk 0 0 0x0)
(br 94
(pk 0 0 0x0)
(br 102
(pk 0 0 0x0)
(br 137
(br 149
(pk 6 23 0x14ea50e8d4f91cd63d3c6db2a76974cae8ca5dafc2d43a6d1a13764575d4c81a97bf35c924a180dcffd2681887d726e090b)
(pk 9 32 0x7fdf97ea4fb7e87a7fd6365d884c706350dd26639b18fe92e566136d49bf24c374bed99d05168e8f3f9c4b4308ff1d6bdfa750a0de6207b6dbf2174d36fd58d81370f60c37389f78cfe8b4133af93c5f0730b589e9ad74784c8662032fa5977663f6fc3c23df96a2c0e964fb525c1897735faf8de30694e10a3a6f035feb50867cd606a653e754b45c5f9d842863a80949fefccdc1cb40103976522f95bd78d52e3a6b5f527a6ed3200a1c5f318d7e874bbc6505ac6cbf10b3ed85aad2ed8cff9b240f2d8224ed94c780f0d1a81db2acc372ec4e94edb11f434f9c51e5a92832677cf0ad96e0f96db26f4b2b97e992b68f8d4ef1650de2aaf99f1ad72fdfe539bdb6ab7246f47fc848d8f4ceeda15b29c7a238189d0ddd65e37ed72ef370bfbd7d92d636d7082d367d9fe85e333dfc4dc645cb6d0ea1413dc57164d4f0c72cae4f3eca746b6c6da7f847e59fe6549610713cb6d6ba4de2cf496b0ff1e88f2ddc9a2b39ea43a9d925bcdc572dcbf3421471352de79f63e92ddbc675b17ca74d8aff59fe4dd74de0851e59df194866d619ad65079496bf3b9354dadd))
(pk 0 0 0x0))))))))))))))))))
(br 188
(br 149
(br 133
(pk 2 1 0x76cb)
(br 163
(pk 0 0 0x0)
(br 113
(pk 7 39 0x6aa9e3c1c939ed94ce17af4f6de96e47f64374680fffc1ec981554eb30dc3609764fedc9fc5c83bf018e7fd3f40ebe418dd841eaaf8bdffcf69bce74f976db84d7e9305d482741f5c0683918a0a560aed00d46885041c157c5e7f6f4377bcffad457365cea7fedf3171d2c54a60f)
(br 137
(pk 8 46 0x5988327a3426c5e7cf76ca212365e672ed36639364a0a76337e97d673475aeb7649b73ade7bb654de5dbc4af26cfaac023363e922fced2d98e41a3693035ac8d49a7db7eec5f132dc41afa6e080ebd6782ea4929bd709d116339a6b075a97a5784d6f27b652ed04ce5b884b4557ea77ca1e306932dcd6d94e74ec170d4fb3d0c5f199180cd5bf06d52d942603679580e08669784d2d98efd26998acfb018be4600df937953b26c9218784d920ebf018acb72f53b72a38d945e930f1190dae47412cd7a27a901abe4f59b6e7b9688c8ed778955da395e2d7036bc38cc022a96a0c429f0dd2dad406bf411591cce76b3e6a772e004aa4126a7caf70f3cbb7e84d66db8bd27253b3b48e0310d7ca446e53edfc1da46be5eb370dc17419fcce5a9727)
(br 131
(br 157
(pk 8 24 0xbc8b0b2014c9ff0799d8f8f71a256a36953dcc71f5d935b8e468f7c71171aceb2af5b8bee98b72a40c7670e3c6b2bf540bb86bd1ecbe1b4f51529e378931f47b9c12d539db700b8f1617f5f7c7d16e8de739ff8216f1a412ad96588d35457c69aae5005ef5ca91b7e2566750ddb72ec13045bef87d6251bcea45d30c636578671d7cd62ee5b395e966b4763312fd1ea8de73afc372aa3545bb200c78fadb97c3d48a51aed17a2a8ecb71f5faecb8e7695476883325d84cd559b8756bbe4684e5bda353a68ec668f71dfa2dc48fa8b47)
(br 173
(pk 5 16 0x5d0482541d8f97a2b1ff52298d0471e8e53019dacdd06672d)
(pk 9 41 0x8b03c17084f52f85f16c7e3c0f7f2767d3ecf701b8de15f1cd646477ef22d6e01e4f3ee3c9e93c0f8f35a4caf0b834bdce19d3e3a5c8daa274a7522bce73dc523f80bc6f0ce8dfa328172dd2edea378eb7b520e882c7f9bb1fc845bb87165184161327884b7459592f7e45fa75f6aa76462aff87a8928f4f2bd2db5455c75f91b868b3dc232b2f53b7ea38b1bec9af527b17a2def7692e471782f6a2f9fa458048b2f27a767b89e66e513e5cd71e4bbf918563497e388b0b9eeb716fef1f40615bb40a18f4f159eefd4ece7728e0ecdc52370bd1eab098f523b3a0c8f3b5687a93b4f53066214f7ea765b9f6b53d3c5b1f8f158a4eb00b957e29ec817e391e0f86f3dc336b09eb52c94e532e43ec7c9e527bafd165b9aceffac436f6b7b54af3c6c1ec7dd96ca52bf7389fb73f5165794c102ca7bf4d67ba5e4b8ebf6dce770d1c9715e0ed544737ca8bd041e4f992d54c494f0e83de9d7e06ce749b059ee57bda535abf91b37018120edbb3763e5f1308cb76f9170182ec7d9bbb5ef4199d1a5b3616367fe9b1552fd29c7a91a0e5a33ba6152303c553c3ff0719daa761cf3657b5e135f94e5a9bca65c9722e6c9f0433295313cce530381b00b582c9547731e4bbf8aa76cb)))
(pk 7 31 0x9f20dfc0e932e3faf868250dbe1317c2e09a5e592ff4bd26c017f823fa394c9717e784e94dd92ed04028f6dc6a070eade0370dbfef11682129f01aff36e1b3e5c2acb05c8b9ac8e1eb399e83219b75f090184c06c9f8f8200a2e1e91c0d96540a86e7a5a5caf903406f39e45cb23a5d683daa2378989da524f))))))
(br 137
(br 109
(pk 9 27 0x1ce51d3764cb8daa2751aeedc9dd25045e1a2aeac376eecb6abd62f15ebf39fc3497074d3a74ab5e8095b620acaf274029a5f9b26daa6aab54d41311eab0ded5ead78bcda35434bf1a33e3eff0980ee525d931411792e4e84ded5a409caa5ca484e3c2ac5e27718698a3ce26ca0e824f035fc265a8ceff00aacb58ba5d3784e497603cc954419a62522f876eaf640607729b497f9dd326a765ca06cecdaa3b4c9767709f892e07312dcbd3891c5693c30aa0aabdd5099ce6b073bfcaa86412fa915e2b1bb13d4dd2e3b58d1c2f4aae29b1ed0d1541cd58f04c3553cf9fc034dcb18e5c68ee06a1b927497293ff0e4c5f4d8be630d9a13410bfd3ae5524d4700334d452c686269951e520f413fe59354dc0186b95321339c3d293fde2434b7f0fec6274343491cbe43359dc6a9b62239fe7c5a4dbfcc634d50785efe93c3248aae37e00e5e038089d493b86855bf1a9884c493b83c358f9aa8b26b09d4f26839b66a3173bfc2af881a15604e709c781a62078d01a559f3bb3557d491b2c8d03f0c832e2ed269f70c4e92704c52ca5fc5277e5b3)
(br 104
(pk 8 36 0x37095e031ff04ff9ade2ed3ec5545b6e2b0384c869a493fcd60709b6ef14f1a9867d1a21cde17b24bb0aa10b8ee83728ac864200f099866758ed9d861770d39ce2c4073fc6a5eaf8c4ed97036587fe14596e739da03312f8adfc5f2717f913704c6e57c5f2317ced270c723d727d252eff1c447c4f9f2a83acab5613aed35505240e6530d998ddcb3eec1d77d3b9da9b8320f869603c58c7973f86c980df698d26ad378be6741a5dae2add6037daab2d459aaa6f7f87b2cedd8fa65e24dc69260ab84eee35fe974b5a81b063bb1b1274276f5236044d0d4bb1cf8e73fcd471e1876bbb59cbf98c1727bf)
(pk 8 24 0xe28d63e9a7f16402ff3d86e8f765b75a94e388060c67973598e6dc3138f1834ec839a96cf61bb5aa5c6a3a6975a9b0caf11a42766f6dc71d53b253bc52e86a49a970f20c1a44203afd693dca6d3783caf7fbeb47a3423666e86a60a64638f23308a5f7662d271fefe6a8853e03e9bc3709ad41e4f0dd85b4da651a8f11bb84e71970ffc7ae3fc0e077fbd32bc0d9db442834fa34bdc6c6bf2bd055eb1181c7da93da353e06c9d01c3c717f1c65c43614dbdc29284637c325e3c47c13fd4e765ffd3b0d25a0f11a7853ab663fca49eb37ff63770d93)))
(br 166
(pk 7 32 0x2a26caa0f5c2f298ae785676964dc9874d0d16973e5a9212c65f7ecba1bcd65315f9e40956a8bf16732de388b7f66e0e70d3e5b81c97265616ed8865b266bcbb8607f789b9710a081cb401cf25cd7731a5b3fdff2c21d079da23389493cc56647)
(br 162
(pk 6 30 0x19d8f970c5ed521aadef4dcb25899dce61cf9d75f85fc7a6a4ca8aa74cce539fee384d2f3cd7923390c56fe768e75c86ab63039cd4c1ec271119493cc4b5e2b3)
(br 135
(pk 7 18 0x153fa2e5db73589dd96a99c13c70ab5dfa53099f72ee39be5e12be071af2e5f8b159dcdf03c78cf8d34c64f2c71c5edbc6b45a47fbc0ee38b26716f64d68dcf37cb54680d9e814d8cc55495f84ce6551)
(br 131
(br 154
(br 165
(pk 8 27 0x198f734df4d82eb5482ca7634ddf097d6f616ebf7e2d578be34a90edadf52213f9cec4bf2fcddacc88a546ad9cedbeb9462a2b38c4200cb9fcac49157a74c35d6a3154b77ebbd8cc656eb2b3789dc1c22e007b2ef17dd31b5e2738ab34211adec553fdfaf12bf0914f0564acd8f8c332492ca1b3fd0de73bc439f0ad3135ed4c7feb2bd48b52b7898a495e5b8cc169f3789afebf1563473c4bec94d8b14e87ff19dcb73593cb54b8f55f97d4636a6a918fa77b598695309792337ea2d682c0da6ed6f7fd84c278b6eb77ae53598a9ce29b582ccd788bff5a6edd97e94c569ef4eb504abcc4742bc49ce5a3ac33521a5b74d7894c474f03acd16d7d5)
(br 133
(pk 1 0 0xbf)
(br 157
(pk 8 33 0x335f85f5d021bd1a4cc4b7c429bc0ab3eb9ce1a442cdd7f5b1b415332b0eb3feffc33f28acbd7a73ec421bbdf1b86b3519fcd6012ed6e8117ac71b4e73177f9b2daab6778d49b7b3a670ec61ee53ab7f8db5405f37008ef3fb86334c94e40a6c49ee343ac8bea825d302e5951951bd12014767566e5d82e371f5eba8d7c29cdab673a0dbd2ecbe74c6931f16a256e336b07fcddf4173ff6405fb3665a16b2bb56c277c7b33a04f1b036555b2af502e8b8ca86f2d518fe0bf64e9976b32f8d55b6f9df7ea4529e1d35c9bf1a763329acc3a83786951b86df00bb86d296ca5e94dc33b9686ecfe8b33afcfa04b7f1accfe8b3b9acce4f47)
(br 155
(pk 5 15 0x4f3b69d30e94df57e82eb33dd8d3615d73596e47)
(pk 9 42 0x2fa0ddcd1360c3ab53dc939d66b5f1b3c6c55be534b63ff3d53794e5d8691d3c25ebea932dc26b385cb3616fb377ff3a706facdf05ce73fd691a5b3797a99d70179a45c0da8df1b4b96beb15ed726e6e2ca64edaf13871a9bcb3776f97b25f50d2be249f6fa9ce5ba6f6129bfe538690f523e7b4de5da64e749b95be17598a8dc40f8bb2996f891bd8d3ecef72b08d50286f39c597646aaea5b36a41e89aff3ffeb81b74e88392af527fead9f6fa9ce9d8a5ee4dbac57e3edf269529acc42fe3551aeb78d2b2ad8d4a70ddb739c675a2d81165d91edae05f370d277885e9e6e30beb751958541cb7a49547f99d1ce183fd5f364be36ffe7b946e75981b7d536674df163f8a818af1ff0865c92ee3345848043ac9525bcf75ac852b46ec4952b50e9fff8d8cdce9a94ec4297154f6e1c0e46bedbd057c9ecb373d9d30efff158da764565405c0f24428b821ec99c6e01a348ea6492ad49fe73b373d8a91f0cd4f06b2a52e2ad60b7613d9deb50dd02a46b5a5eaf58d3393795917299af61093da4c6a1b9debea1bdb7159556cd55fb165d90391c4203459fc9ffa1355e0b97a6b0f5365b8975aa35ea47e3402f027f5aade1b08b5edbed75203bf)))))
(br 119
(br 157
(pk 9 30 0x469fb467ec16e61bf6b700a8de9c5523485add647ffbd355fafb1fa1e8dea743766ac12f409eab3807c9bd9b9ffccdbc497d359b433d9a39aaff8ffad8cdd665e19b5867c31643a33babf6c7c21013fe7d8eb1b55bdf0cea613155046d59ade56b531f5598efd87ad75a9ff9ac462a9feb7805d93edda357f4e98696f884bd3ecd50947a5b0ddff46f20b5517118db40ba5da8af47eca7384c9bc9bd7d764331a5326ac10ccbc8d36d1246bb4822aef8c7adb38d55b84cfdb522e8edffe30598d70cea7f91e03705ae812f5991eceaff1acde1aa051a7b6123f86673f8b26b4c9d530d562f6cbf58ffc2c6fba91dfed85994b780907b23f71f11b8f8eb9bcff6fbb232918af05ceb20beca2bc3705c34bdbf502e7a9b282f2c5799c179b2f57a772bfcd963c5f8747eca674d9ef5c45cff4deb37ec7aa7a8f4dbeacdc1eb563e6b274cfa82e9eade0f339acaf35e6c0fecbbb118066edbe3fe4da366f5983c5ec126ccf1faa24fd0af31e34e991f7b53d235ec022405c4c1bdaa0f235fec21a4cdf7ccc205ad06fa7fdfa07ef9dee53aaad6f31f8d19d1a90358cd1bdffa0acd6f4ec49aa7fc597b1f33ab67fc42474f)
(pk 9 26 0x7870cc8dd705ed5460f31f9bcc7fd3a93fe21964707a9e07305a9d25899aee98692f5e202e46d991a5b834adb4cdd05ba74976a19b5a6ec0d81ee75224dad3cfd1313c1c07469088d4f4da3bd3918a38d16aa6fd9b876682917c6feb6e9b6fa694cff8693a6927d8dc70c1e769ff6cab596073a6faab692d70bd3d357eaf2fe2cd76a81e1ac491d2e0f4f6bcaf4d13c858f9befb6bafc4de59b501ee74b875aa6b4d6b81e175203d99182bed5e2121d4d236badc6bcd39c1e9b6fafd37acd9cb34ded73fe1b95e675fe17bcf10cc42671181752d7bf611e127ef44f4711e6f0cc8f66291bb3553793d6ac6526766e7b3d380fe9af9b13f1f0cabe81fbe1b4bcdf71b1ee8c7b4de0f126f53d6627a388eed21fd78374159fbca37bf86591fb87dcaf79d5404cdd8ea33963b0a1729f72397a9a8c5f86ecaeb10bf42f9bcfdb558fc3e0f53cd7fbc6b7d04346ec805dff5cb26f4995ecdd6672a6e16a86e670bd6a525a8383ddd96d11d9cc711e3b26fbee70fc4032c933ed3c934d2ed0247f4ce53be0c6c782be6cd64661076bade1366e290f4b9ff279af04ce0325e68d5ef2b))
(br 174
(pk 9 31 0x49770ffd9bcd416b9ec6d469fe96a44d11afe323e6c52674de74cb74378759b8b7c67b3a707a09173bbb2536235c7615ea5ab6f1ac5f233b84bcb11847ab1e9e3b899ab04ce7b119069e6b09884fb7ea0af82e986b507c914c1c9253473b2ff6b852bf8c2d549aabb24736359fbbf4b413553dbd95bcdebf46d4f48bade5b979f6214ec33670b25643e96eed72d71b1137cf49eb05f6636fa6a86eb37d4a3bf6b84c4796296b3fc6b62298d0cd6ad715bf4ee9767632df9447a91192dc305d36d72dc1e5d7d923a05a618478cd56fae5469ff26630409f7765497a85cd59e99c42d674ec5dcacdc9ee3299173a67763322dc170cd8ad43a136b81c8e4bc69a4d7717f373fc0653df0a48d34022b4178a598a8cd55d91f747649998b1f598a3a4d326b2a9379be319b52034d26955043a84268b37aee474b08d53378ac6d59b7cff038841e8b1550525356e494d74c6b45d26d77f2351)
(br 155
(pk 6 26 0x29d3595e1bc96ca994f6315452be5d80ce75984c3a7f907aee54b1fea65bc981ea96b8aa967da6de25b9acff674d31)
(br 111
(pk 6 23 0xb72b4df6a823fe31579584daf7e977ff3fd347fcaf09a6afb370ea4a38c43af797d346e45cfb3dc3fe7d9d48c9aff47a6c9b0ba925caa15e461e67)
(br 179
(pk 9 36 0x529b527fd37804af7bde9cd633148dcee7b4991a977bd26df35a3791ad1495a76db97afd26adc553fc46cb9ddfc93670ff02e679a9bd1bd3b5a5ea6c8f244dd92e9bb29d1594fea14d1e9752d619c6f15453345e3b51c525bfe918ff830ef346d35abc23b32685ccebe0082acd973bbf4660e0311c47040badffcdd8f503ad13a46b78ccce297f96e7f0f23c73b1f3d976ada6f599fefa8ee5eb955e9924a6af92fc505491cce2a80e2c26ad3d9776a53a936f83c06fd459fe7f2f4349d31485cbe072bc5784260ed2b7257c7aacdb73ff2dc0e460122e83338edf7ad49782035e1c3d29d7a72bdfa3309bdde480407165e8ad1149101e58bf1678fc6ce705c075a4dfb71db8402497b24bf97a497f92fd64451f049607ae37c6647a345b6ede83c1729a04bd2f9ff0f5be362745e8b4d91a08eb4ec47130eb29b5ceede8ad9c885f236b1caa51a5eb8698667fd37c04fe2ab1)
(pk 9 40 0x7ed3b1da8f2f91a8855b511d735d5e49cb231aeed1e89dbb5dc4f332761bb1997cd65341cb85b26063b42fa2612b082c76d993e4d06f11f4b77f1693e6820bfd08d7fcfb22b50396eab70dbd7f6da6aaeb2771564c8170d9d48d2ddbf5eccc7f778a43c5256decd6b794e7fe073b84cf77e91437f5075df3b96ed3d5686e6f15726ed3acadaf782cbd96d05093d4913a63e81c1e7f3323ade8f5a0ed8d9375501ded0d8f7ef079092649c7abc4699a6c1e753fbde133dced039ff884bc2917c99ed3781c45dbae238f91fe21f66bd391c91ae4f15a6bc48c8a5c583b708ef3b8d7b55b1a847be1311822dceb2f5b723cda5f155163310bf5885ab394d353b7ec6636a483cfe6b45a3ecdfa0700e5c022f3eca48bde37052f6eb21d7ff29c3707a6ed9bad4124afbf42dbf62a84c92c167383c554ba099d3c062b4595e9653764ed22ff)))))))
(br 155
(pk 0 0 0x0)
(br 127
(pk 0 0 0x0)
(br 123
(pk 0 0 0x0)
(br 111
(pk 0 0 0x0)
(br 167
(pk 0 0 0x0)
(br 102
(pk 0 0 0x0)
(br 121
(pk 0 0 0x0)
(br 157
(pk 0 0 0x0)
(br 133
(br 101
(pk 4 11 0xc22a1321a5daeed339fe5e9ddc7)
(br 152
(pk 4 9 0x3b4e27b9d4bd4bacdb60397a937e77)
(pk 9 39 0x2340ea4230184c77e3885065e875669b70c6592e3bea0b91b6f884a766e235decce72ed7e1d389503a26934197a53a6cbb0193a08e34a70e884e72ed7e3280e2cffd75b6e08d2a27c307154137bbf402234bb764fb499c4465993aff17e7722eff1304ebfe8db29ee53b6e152dc751e09f0dbea4dbcecafc215cf38e2409bfc5fe14edfa1203df8297053022108ddc3a9b8d7e96e5a476797a837f149dafadd94de6b1ab6ef10184b3cfe23430e1cdfe180c75afa1d2bd567f388a4cc47f0c78714ef875565d88cae117bb735884fb14c59fe35148e2bf39d75f0cffc6adbbb8aa7ba5d9e3f80a7612e62916ac2a77ca73ff9a8260dd64c24ea3456d7c747f9848cfb71cd61d4691e6cbf1bd5f8738a34faefcaf523bd5907d64ffa2c0ba3654c7f3c8ee703fe3e8d6bd566395e9345cdbc55b195b73fcaa0d84248f3b308b52ddf5b6e57a94681ce246c2346e16bd16544695836b8491cdfbf5d8aa46fe9be063b43a5a8331f71e6f31f1261095f0ebf399e066b2dc5523bf43d3bb39bef7108cf03a982107be8d22ea30f4aa08cdc720c740635358851677010e7527f8df2b26d943d0a89008aa6b2380c427bb9cb)))
(pk 0 0 0x0))))))))))))))))
(br 196
(br 134
(br 161
(pk 8 30 0x8617c6ae9ce3f159ed3d4b929c42489aa26e4a626daf17c68047ec6adb090dccd0432a7db3c672d535f7e87878d415d33dfa768ad2e6b00a0d895694e2445bc88b0b1b912a98399b93d7e262d612276a5d5b2572533fdf31ae848d4948b54539be21d331eaa7f88ac662f0fca95e1d0396b6e437ef80cbb1f4957c5d80ee802aa895aaed56caddf8a6c482e210ca89853f131257b4d23ef)
(br 101
(pk 6 21 0xe25d97ced0084a34fb0999d291e1f04817715092fc7adb8031a46d58b5ac4f578f7c14a6fcf5880f4b2645c9bf8c4163840ef1)
(br 159
(pk 9 37 0x4b9dd855b10976c417038579c53dcb96eb6e09d71c65a4be3a38da912514cbeb40e8f0e1e194be0f418cd252e7c38c49d1e1cbb4d951c486c2af10dfa42dbb925c0fc6a6072e8c53ddc948c11c4eec6ab76854275dc4f638f9fa97388b7180db7bf13d05365e94e5f17fde2feaad45fb33b40e96d3b3de9459af81ce25477bf23e2054f873ba1bdb74f1dc9d5d0f0ee276929173be16c17953bb55c929179c04eac7c4cdf009d455741df7eee39a0e3365d0dedf0d25d95e38dd3ff5a53b94e98837129d2d87a74cc5b6e57d9dcc602b31690ad52483fa1e9d9dadb8a76dc0db656d98cbf545fb898e113dadc89e9488a8d57daccc4d64a457c2a4f130038f1f8f0ba5ac7ffcc74b91b5f879bf1e067ffc3e05666fadb4634f2eca6755fafaadca7698ca974be53b947a9db3603f18a9da5f55a6c845a3a9db90aa24a1dcaa91f4088584550da67ea816c5cc31ee54b805e9a0c948ab6033b5883be3bd5b75fb910874ed3592912dc7cd7a1b5ea47de9a05ab6033b44c3a98d2e823c3b8a484c025da6d6a4ac7c3dccd8d)
(br 167
(pk 7 32 0x2ad8a5c7767a76d53ddb778b7ad780d66020093653e313ae72ad4c07e799c5fbd14e24065d98e077c5f094d80f6ccff12ebdc7dcbb6e178e91b599860ced313a907050c8226615a6139ca6138d18b881e0e218ea433b4ee2f636dc0eab5995e9b8213f78b5068d4ba50cf779)
(br 113
(pk 5 24 0x1be63df2a9e46c175996a4d8c5e57c120a5493b84fde2789358eb1adba7a0722c2f1)
(br 111
(pk 8 36 0x744f728cc3c067b47bf524b72ec86fd39e4c53ad33d7c376411d13a329de7b6dc8fa3caf2acea76b1f5f502639ec67ef077c6e847bec240e1e884f72dc3c53c980ffa2e8791f4dd8f56dc0756e57fe27a7df609596ca78da4ab61059efde0323e038940bda9e80ee723f6d36ab2a9ed40a7a73b6dfa5a5f1ab957d5585c4f830fb829bc3a3540884171553603092f1f76a03c0f756ae9d2f485aacffd4d3bd517ca7be49952ebb86add4f4781db65b845b7ee52e8d)
(pk 8 37 0x4dbe13b1a972a9b194bb216bad7e0ab29df1bdf3a6833d8cd3c3549e7976541759883797abacc772b3c6657f57e0fb3c6d667b79c06d5623da780b6e0ba4c4b1f1ef4f5fb7c2673c785635370401f13dcaf1379f740cc05888ec0485a3609c3aeb049781fb756caf629eac6d020a77d43d895e8d3bdb756d037536b310ded57fe579f62a268f49a7bc44ff78064231674eddcba0e6ab6e8d5a2796c909ec7aad3b5998ea80d32db9ed26db18b3d566b4ecbb5f3396a5d7edf46bb441f78498a76675f8cdfa1346a4a522e4076a9d03beffc25e9d6afd250eafc556243095890d7e9309970e74f8d78969ac0e15755ca2aa60781e8f4d952ad4c0eea065df40a6cf759ad43adba3cce5a57b92f46882c5dc8e1)))))))
(br 149
(br 117
(pk 8 36 0x8d140abfaaa3164af4de5d82f8814358b9ce9b03c15f8cd025d8a1343657acc66ffedb39c568d2fa0a6f00c7934d4164dfa0b94c1e2adf7bc7e234b3384b8e622f8bb0b88f82e1d3f23c694dd86afafbc23b337f6e11f235781a5771a738aa84d6584e874132d1646c93bd3d5be0c3d45f0b94d376977e4b2bcaa88d4e2ed2c6e079172df57b3f59cf107e9e5f8f33ea93d46a3cbd4dd93c54a7826f78e27a0ccebf46a5cd88db30ccfc8dbf1f51edb95e820f653fe9995ff51a8257ebe09d1297b2866aa9da23c49af5412967b3a8277c12c771cd60bb3b12701a45492edef4b4bb7c3b357e5f2f4ffc46739c5fa670905daa0f298add0f693d543)
(br 135
(pk 8 28 0x459248315648e7de84bf536e55f58f9edfe5d2d883fdf0d6f0d1f802136f8757e963f20e69754cbd5180256087878f25c1b3b01a1301afc3a7b0f537bfa08d4bb1fade8f7510d34bb1aade5370c06df478ffde22e5d3b6f94e35560681bef70cbe93093ecf7b3e796acf5a155c74187a213ed268f218833434bedba6f0981d2cac4b5aa0d1e0721657a05ec7b32acce717d679bb5efd8fc41c0c691b379fa559552e09040c06a5cbb5e5aab7ea6f0390ee8ce5da68ca435a8fcb43a9bc06353f70b059754defadaf2d55bf6ebf76f0748b8d06c9883eaa2be188b81e495c5f27)
(pk 9 38 0x12cb57e1d40b3c265f63efaa6cbb45a28d33a3cbd310794daa231f8d6fa8f5f739d7872ddc33599c136f5a9c7debd38974f96830dc078b01c3c137e1a8992f1a41279ecce9bb0efd53d2ec3540b861337ab57f07a34ed5a03969fcedf78b4fc3f9ee5db73ff599defd46bde3345afcaf1a9699c06be3f60876c14fd506b1e17312708c17ea2d2daacce624f0794d26e8895c2357de292460ae5d91c789c6acf23c574daec12d5991ee228328a5f5598a6d167f3b47ef7b8edf091529cd1241404e21e3c4511a2cb9ff82d98289bce0cb26082114029e0bb8f34269564a088ce75bcc41faa33c59d89a2af4458a714103bb47e2a532ec2434d54981964bf43608e23a3543a2ed9ce6b19828089bb144d2e7501afc56234b1f93c54a6f784b7dc75d2d43)))
(br 119
(br 166
(pk 7 35 0x1afd2e7c38851612db9d32198fde46c7ea1bfb862fc18fefd40b551e136bc9c8ff2e7729d1f1a730426ee9ce5dadfc884ee828d5fa0d6aaf1f80df9414b6cde5c7e46c7a8497def2ecaf419ca189870dd7953392b04e5acc3a71119493c1ec262074d)
(br 135
(pk 6 17 0x1725bfa352cee92d50131b573c57ba093f25898cf062b24c251646c26be3f9d5bd154567f8ae887b961370d0def)
(br 153
(pk 5 17 0x44fc06fd38a5d9e7b311184a6a0b1dfb552def)
(br 131
(br 157
(pk 8 31 0x198a15997a5e5b5bd4ec8b8aa96282c85e7123ff638eb5d6b794d8f81217b53fe8216ee3998f6199a73fd498fbfe9bb0eb548d3fe58915427fa1ad6efb0cd3ce1e104958667c6c4c787ec6ade9bb3a6eb2cdcf6df6a8756a7fe63f2d1e1312333ec9e2b61012582e1235bfe3d86db1adb84ede5e95e237f5fe9d8a4f6021652ed40b9a817d5386bf2bd328d3fd6aa65f48457958aace29768fa82f1a46df9bef68f4379faff208e8bd2b2fed483e9cad8e9da817d575923cdb40bb5637cb23496ff71c563509beaaf04c8c19c69fe3)
(pk 8 29 0x19accc779d5b496de3c2ec47e5c7839fa233f3fe5b92f6a1afbc977e7db1f7d4564b59afcbf2fb2c26467f05d322b6dc9bf7c495b3f53d9c04c79185f665b9ff39cfb338adf52bc270427c7c6847c8c4dffb2df55f9edb715a35ef7f8248ced70dbe8d416caad89d298ac072e7d88f8996eab1789e0e3f7bd6697340499c2e2ecceaf63e7fe3df54d5246afd35ab8c03c7b191e96a44f1d1c75780d065cfb098dc2ed1605c4a091b5482cf365988c3739ce99ff94ef17eafa7e8ce29fd8d5dbd3afc678f2f4dfb523466814793c5529db77a6937f8a63a5f847af5f4656f8aa7dbd3bc51e819a7fc422ec1c4f5a99c8babc7eb3898be839582f969979cfb409ff5bc57161ecff23e3e1))
(pk 8 43 0x7ff2c8c7e7fb860693388e34769c46a6fdfb861d4f506274335fc78e9dfe23ccc2e2ef8e2ee348bcb520091a1ebf7848b9ddb633c18d4bc0b9f9762b9ff2f5b69ea04461b96e1ea93ecfe674ecee3b57d1e034d84cff59893085e7e0fcbe58d58fa0c847f8f3b38ff7709c69f65e9c3bd329c3adb1647712f11ac906abebf7d442dbbc51e0359b084d5e01906edf789b19849fd7d5f8e7750d245e5884551d4bc532566092301bde13ba88133ba59f66731fe1a4de2bad946a6146849f7367f453b11e3bde832bdfb162256624f4bb1a094c1e9ad5)))))
(br 159
(br 166
(pk 6 28 0x1ca6cee5790f909bea5da2c0272d775fa5f25e0d7e5d96035987446c26276b19c4a49e0f)
(br 113
(pk 7 33 0x3b44eab606c3ab406115f409680cedbf16edce76ca232c0851195c7518b22a8777d0246fd5dc225a2bf8220a4a26a12048499cb496db6e8a05dd42231ae187a53a2abf4ed46f45884bf06624f099dcaf7bd35aa430794cf763)
(br 135
(pk 5 13 0x1072cae57a052692df70e5d9e45a237e5b3d6a814da9bde43)
(br 131
(br 117
(pk 9 23 0x2b617c6bdaf79324ead17c5b86cc2ef0cb1a8afc65382e178ccbe16dae32ed9b98e363c3346b0976b705ec71a6faec665382ec44bc62f99f88e1c6b5bc703a41bead62f13af4edb85ef3c76b51a6fafb8e4b45cb73cec4e3a34beeb37e46a9c48aa878dabd7c5f4f168917fd36178b8f16469bebb17f184ad48f5787431c6ed15e1e4de2f7a72363ced07ad1c3126b0b91e5f8bcfb7a75a47e592cc333165fab7ef0ed3596d5fef968778e26fb53f43f548c6a82f1ee3cd0af312ca3481e46b516fc30b2c79772ced258d629979f7be5f315a4196cd4099a5b74167fe7fcf3cbbf4df014de9a00bb575df9bebd7a70bb332fa696a973ecbfbec7cff804ffc3aee2fc0446816f140b7c5aed4d168eb87ef2040168fc585b1a0105cb70d3df4818d5ea0163e19f9e3c0edf5efd53b48dc20ef1c8f6237e34bee1d6c9657a9fd31eeea3d31262352bd35c73bafdef3de676fa301e0b9ffad5061d428b57b7a7dbd38f5091db34124699b55e2579dde9ded17acc198946bdb7e05dbf1e6acd5a05c255be396e2f8beb47446ef874e9a4dfa0be111e24176359ad41edbb54af3ead505caf6dd685affe691ead817c72605e2c125bc71683bbf848c2353c9)
(pk 8 34 0x231d4ed00e498e3336d11917091a9769a7d87a8094e4d2de3896b56601032cc665e2d63e9ea3dda6f9f65f008beeb772d7d3a78069bc5f76bce535f848cc5ee185cb524ad8de212f48dc63199aeb009ff9eeb317fe839ed5697ced5f9d5e9d3b2f4ffcf717cb62f85e9ebf4b7a73dd66551688f978d7e769ff87ac917acdc37a7108792dc7119eef384a6402212f455638b3ce2aa5b71c174edaae19da0f2f89d00a48fab310a2c4f2f3ec3afd8311aadb7c597a7c6a33b58917840f468b20129b55c32f4ffd6692b71dac7cff88c359249120b8852d96ec25e94c1e8defd6b))
(pk 7 37 0x3b16ad90c66f396ee3bc46a9d9ee751184a5b6e76aea3c0217b1a5f788d4469d9764de2356fbe091d964b76ae9273630dfc9234bfc2a75482b97908bf013df3c070a77e35b676c105a5f72a0c5545d7594e46d9ebd1320cba24f312bdef4d6a9dd8c1e53)))))
(br 154
(br 166
(pk 7 29 0x24a6bf4e9a5dd7f41a769b5bd564366e7b86efd39f6ba6f3a763acb74de316ed60db6da95e3d52d9ed1b96e4bcdf2730421f3063bb59cfe93a11a13ca5bc6e976434ed56c682bf5310cac2edaf20e00615f24ffc679bba779ab54bafd3be4fe82134bcf25d062b0399d7e775d7c325eab0acc3a7688cc4e24f29)
(br 113
(pk 5 23 0xeec27f8743d1588d2e5ea0516dc40a31a01d1033dc9e62fd0990d8d35aa53)
(br 135
(pk 7 25 0x2968d7f31c59de5caf1ff6f70d24b43bc1444d674db865a7f431392d4c075f9598c36d37be7b2d39cbbc735664537937578d7e3d58bbf56a5780d669bcbb3fe343a93093581d3b70d04ef9e4bd5)
(br 161
(pk 6 26 0x22d95dd1bbd5bd36831851e188918468fad4ed0e9ed4acd2edb80cc4421321a6b549ec653)
(br 109
(pk 1 0 0x11)
(br 131
(br 167
(pk 7 22 0x491183a290e99e4b556acd040bc685a3a8d3ff41885168232acfce1203149ff11bfdbe3b81accef05cdebac9216eaa097d81709f38dec767dbaa80df53872100cad3c4903f4e3ceb51ab3789ec24477e4b99f1811bb53cee5af4ebf15ad43763070ef1191f096f83a7d81f7abf41cbaccce8b55bd3817c65520d66b7)
(pk 9 29 0x9959817bf2d108ad378749e2ab7c3ba7afdf539c562a8b749443b9d3c6527b27b10a58e3536036dded3d8b2352d3b49e232657f9c62523af4f043ad6a2170d3b154561d27a6f7eb59f54daccaf56d26f139c3a035a99c1727ea87b2bd8c0bdfa4bbc17198f0e5d95e05e416538a47485ad8d108b6080c77edc77ba9bd414982edb80cb73fbd3ea91b2e2a912341c4ecfe936ca036f6fa5958504eaf4e073bd3c14a3e23eaf8d1546a972df4dfe11ab512a5840e57b54556f4ed10d180b9ff29d23e275364f2ec566b4bc6a4de2df3dd855b6aacc0e76b6e035326d66f1094c8ef446516a7c580ead8eec56a7b8c54a4a5c5d96a798f6e56fd395b2d57937c987413aa70cfe5788455038043a938429ddf2dde9d9ba4c661288df76bf58d669715f2537b6e9bb090ea0bd385c3b476cb92f8c6dd6c91ed3c57da84892ede1ef875e9c9d319688fc92bdfe3b4ef8b23))
(pk 6 28 0x1ff7e223aa5c32ec426b29dbe7f6dd7709055e612b11233dbc49e5fcb80c4448a50cc58ca6d54d)))))))
(br 109
(br 157
(pk 6 23 0x2087a5dfa0135a6cee3b57a3bb3969763cec74de5f3fc551ae3319dc6a82ad9acb4bb8f14ffcf715e861dc5717bca5be5309)
(br 165
(pk 5 15 0x25a22302137bcce1d0695e4f21a6b194c1ed5)
(br 121
(pk 7 29 0x57ac50535079eef159ae8ac0b24ed59804f729059b2f9e3aa0af60aff3deb46874ef34468b37851944e9ee3a074dd8694ca767f410d5dc1e8d5d15acdcb262e8abb3ff3ed2e53096fbde9643)
(br 137
(pk 8 21 0x354b1671be36713bad4269ec781c34976ba7391a5d94e821bb6e6c0757a04b48f4b9047a5f4b20cd9cb9c73a352ecc7356554f4ba0e598ef5adb13a348a5b66501cabc603347fa3c0afb7aa8f82739484cbb46ae8bdc69793175063d2fc46a8db93bf7f8eff4e1aa935b947fabc4eb8615cca7b78a5a19b62f48172171083eeabcbabf01d6c2bc695b5f4be314dc4ce55256e585f045dbf7f0af5bfa6d1abb663bb888159f9dc8bde792d54db6d07a753765d529d9e75f0ac04debb51a3f8ae2f4eca437962b7e7178ae7fbf085c9db6a7280e432f342bb6c5e76a5c2bc9f0c79c06653d3c9804d62bd349d15e9a7874b430d)
(pk 9 45 0x639c9553b3ecaf6a9eeea5db95c36bd1a933597aeaa1e8740e217ea48484de426eff949cddb6c5bdbfca4a5c0c2f469fa8e9d7d790d2e7136e71d29d13635321a5f50e9ff6da3d5b05df65397e8dd5ba9bc17f224e57edf4b6db56ce7728eb29d6f4a701a68397635792079ba76d4cad4a7469cfd58b9c81936fc376da5ce72ec346a73be731e1d5787226dabca2e1b90ca7bab4a5d378495cbb01a3ce70082e9aff0f53b12e45f9f7bce21c62ef2be2b019793876d9cbecaf15a3d25fff181d461a53798f5443930194e212ece449ff74bef7b866b4bad1c8ad7d0dca72fa645e935f82bb87cbabce49fbca74d68d6a976210e86b1a9acc1b67b2dded36daf4c37929b6510976352d29c568d21bdf7608e54ddde2769fce21329220a4481d17e99cb426b34b90daac653960f)))))
(br 169
(br 152
(pk 0 0 0x0)
(br 155
(pk 5 23 0xcdc26dbc6755995e5a42c028f41469c396ee5236e1a8cd6073b9ff9)
(pk 9 44 0x1361bd028d6dda869f5ba63504d0c24e759cbbfa5bd38752db86fd1787aab2d07fcd95ebf04dda9550ce9bda1a5fa73efa4d9ba3c85f23f7929cbb0f4663ac85875ff3872368d3b96e97c6728d4b558bcbd3bacd7c137939125aca4c5e96e5d661d0d0f5564bbb96ea672c6016f8eb6f556774d0710c268f2d4379ce6397a70e57f25f2ed7e53a757b5bd29e36d8751f78d661d0d31ca744212df4b6f12d97038eb1c86c9216773dd1a6b2b897cc179ce51112324bb482a445c483462b07b093c921c957d384cf76caadacddd826fb109fae62d8fa08825563f7e2bd264c1571b1cf39649ace7b70c34636f4aaf3afdc363fb64d02e34b7abf01976829b49f88c759b91a9763349afb6e5206957afdfe0abd3a47bedb701a097c8cdb038c70d4b606fe98c3d667b97a83ca199580e2486ab67de3413fca53c7f8f4ea66d19350b0bd2bb865d948acbe4f45c69e983d2b9dd8aef4e35e72f5e25db94b71aa2ca6e42ddc0f2169a8f15c1afd33b963967e8177ec972a5b9338ac42f393dfcc6630d29768ed7e92c1a7f00b94558b0b296675f22cd49e7da49497a5ae4bb11b58a634d82bfcbb0d20d05769fc86df0939d2e712929b1)))
(br 166
(pk 6 23 0x24f96a9dd1a82074dbf648ad841ebf0e9888ca49ef3acc0ab7ee1b3a04ff4d84c86071feaf2093a49c68fef710ecd358f8a76aeb)
(br 99
(pk 9 37 0x195b289d1aa3ca76dced82c62335a5c118a0e11878471a9b19a2c0653092fbdf267d43871efa88f8ff8f7d455be8ffedcf763459196e837a6b5079ad3293125380c9bb0369a0f0194eb33daf0e5ea0de28f7a677bd38ca821d5a57a6c5214a7ad59884067b96e0b84c9307d50bfaab35bd0613038abfa414d1b88f29d49dfde1feaf59b398cb4561271fe864989d1023edb2b80d2e8b6ca237f804650ebc46a89da8370db73fb1bde1ad49fa7fcce2f3ba2c177d699788ca3b55b05c3a9bd169bb78af81d688b4de9b7f846b55e2f9a8aab308c0e997a71997a11bba215e462a94e0746846be0be31fe2602eb48c114f464e20d05145885bd0e8cae1b6e7f3d84de2c6437110c8f0d246832ede23514295f222b83cbd38a650624528f5186ec2f4e0714bfc550ca298f145b1bc7ff782f880e2605dda612ba2c5f771b628cae20a1e9b0190c2668890dc36dcfec60f15b2363228d7bc3a53a3c17018d49c7f8b26530505d36527f9c3bde07092f94f56fc23123aab7ea6f1f584b73bd5b5f0cefcf69b29c0682b53b5ef05c1af1f3fe210bf7a7d81d34f646b51e5fa2353393861464dc4a62ba0c3ec8f18b55e61db0dc87be227bd0f9)
(br 168
(pk 7 33 0x6d9876e61825f3b453066aabd60a560b346a0f4b9d4bd3870394efdc827628d41ea6fcfd0d3369d976d507b11187526075f80db7479f547c265f27235aa9d80c0ec7cbe9e17c5613873dcc40e7fdb05b322e4e48d5aa62a9da8b388ae57b58e4be4449695e22d559ab68f2f94dcae63584ea77a0b1a68ddef)
(br 194
(pk 5 17 0x23e088cbc6b276c690c0edf0929dfb9a37bc5763279131)
(pk 9 41 0xa8d38770cb65cbd559d5be530f3b8521d9a9d97a6b0ff95ea57dbd098022a5bf4a7046014bc79d51bc6ac7ca74697cbb098780c47a6a94de032f4284c2e6fcda09382ea81dc8560179c464b230dc3a0bb5451ad23df6230f22ea4067fcbf5f411aff4f710a7629cacbd00ddc53066fa5a9a692c05f1e336b29aeb3bbf65a906f2e6aedca30308ede6fc12f92dbd9a6aa582e031d6820f5bd1a8ba797ed59b003774f1308dd64173dd1ad53fa0d6e7e97d758a1478ee9e7ba6b900acd05aa5b8ac1c0bb39af5c5938468b4448aaa6bce7549a3402deade9d9dc3a032f40e5f2bc52ff84c56469ce9b498ae708017ea5dbd5a5f05c53bf51bcbb4ed36072f87ade0373ef13c0f17ad56f3ce3596a8d5bdf4f774e8d78f8a79923b51809175d6282f7c5b91705c56e1bacaeb6fcda3c6a97dbed6dea79e9ede24096b3337acea4421535ef22c493046d662b7a0b5535be35f224aa0d60789c55f4bef897ddf728f3cb8d406137509bf08c2c982b105d510bf4bda32993c0e7722ed0a451548b88aec641728608d6a8a0aee62013abf4bd09a33f9c4556f8ae976329bde07bf72451b))))))))))))
(br 204
(br 176
(br 154
(pk 8 37 0x1071f2e95409ce5eacdb7038c7ca9ad66db9fa263ef738a37afa389090d81889588fe83ff0a2820b80d759c41447ecf5d9220d1973a93db2989297daa536326ede2b337e0b5ec2770dc6bbfc4db3b5ceb21726d5e1d4ed8912780c48a612e19fd032e6fc985f06eff0e925ad490b4ec7f6de5c88ce9e63e6d04f0c7f9592b7daaa359ad05baf522d4939cf751eb96e4f153f1bd305f2b5d8ad4276643d5dc7d04eb18292293f1fee533ebd2f8c3fbfd04845799cb4a70182edf1ff849459598fa457625f5c7fa20e4e408a4fc9ed94be4a076aa0d7d638b19845dd24ea671dd06a6cf13a2d8f9209ce32d3996121ebf66b559c5ae6252570cfc81e7d57)
(br 178
(br 181
(pk 8 21 0x1c87e87c9d36d705443f26d173061d40910ad96fc3a9b2398b97ff56cb2bfd4b0b54f7164acb956c23b32ca4779dc31f876178fc9b45cb1cb05cf02f834b9fa1f29b1f67874a722d7ab90663ab9111c7e4e3bd3d3de52ae0af3f03b96ae4a1e1f938752c96888a91177679feba1ff3be1ac3a0731bf6792b94a6471f87fca595c5309d0f59b1f4f4bfc6cf1e1d3b459ddc36a9489453fd2c579f)
(br 195
(pk 7 22 0x5e276f5c91d9e775f5b283caf15c95ae143c39062cf93fc3728ffba4fb5f7c4f14a24719b19dc1e2ba7dc9f844fc1e7733d2d5c2ff1f3dc55081dfa774ec1e2f1563108e24fab9579f09c501daa57679123)
(br 209
(pk 7 25 0x13eae0a81eaf8cab83c8c8fb8652ba7fa2c522317a23fc531f961aec6ae312322964d8a79d49c382bace05c6db0d27fe5f157291d17ab24d64afd8ad2e076fb94ea969d86939cbe0f6b8fc54a6212380f8ca4ae4d97d661a53d6d8ba29792b5d2647151fb9502df33)
(pk 9 30 0x15049e77b562c152b3c34a5b9455be471be973397c561daaca78474629df4bec917c552869f7e08acb87aa8e4115612f9ad2548564a8554bfc5e4e0f446572ca040a7761db29a5c55bee50eb552c349cf75ae6f9c454287502d72567b95746796882fbbedb09f66ba1bc3e6ff28851ce20713ddc576784f53969b2c9483d0275179f82c8b3e0a7109450b2469f8b050ed46932394c7e2a8172b7ccc8b0a962a69ccebadf0ea040627e49b13ca68e769a737a752f3dc0f5709b158a948bc01b5656ade9517a6ed8a4939c49e67a7c505ba26c5db25dfa7e11a7eae596ba07182bf2b5234b98a599d029d9dc1ee1afca4ff6bbf61e796ce9db864bfec0ed7359527394b89d01b86233129299998597856977281c54c7109494dc5eed39ba71398b22dae2fa539ced0ea589ca452764b970a5329b8bc6652934672173c7fc974f254fae885fa9d81c57199ccdb3dc3313883ca45e7e2572db308a6cec45f572765bad45e210a95a5cf71f9bf5b4149729f3893c0f73c4e3bdd038a0fc8eaf8cf5))))
(br 184
(pk 9 30 0x3f5aa4f731958569ebee2dca10b6c160c7d7df45e15c64a4f4145c24adb3a6d574f8ae11f5c06c612d947e274da092f255dd4962f89cf3f27ba39484746d74925414d8a0529e7db2a6c7e4a53078aab6e50a7d7bc49c176bb909d531b54d772522dd05f571191f6ca9d9694c8ee183d3d1f92c5349082d3d066bb3afcb49c0b8aba9cb1191c7f3e79dfc9611c936da86d56905976bf4d91f15524b712af05aaba2bb91073e47170828c6ab70c5e7ab09fc370782e9652df55a911ad21f9783ce70fdfc940db5ead94c978d68acea8a939d30fe6c25d4ab628283a6dbf3e291fa5a362f9695c4a16089b1447160a825e969283d84a697156a8fc3adfba1233fd89446e52479d1cbb2d073b97ac22391b2a61716789b921d092b87ea4472b1ee4c3830b663857b781b79c8fafc56db89d36ce72537516151)
(br 226
(br 157
(pk 8 32 0xe5ab9ee2c9579633f5c7f0fa0cff2aed72a55d2957712ae8fafaa6db8bc15339c5b75729a76776b969593ff0936ed0b6af2ee19fdaa2d0f4f4258ca409c64f410b712964f414ab322e2970cfb15aad0f8af7d4ff4b672781b2b67e98e250566530e85d3d2a55bb936fd4ec42476b3189912b7339789947c26115394ed5bd18ed157f3091cfc9c974b3ecb4be832f41ec2c66ddf8a0e22a7a5e8accecf4ba7dae8efd4ec5e0f29151f8492b195c36c5478b01e282e3679ff94d2e2a12523f6bb9496e91)
(pk 8 28 0xb79253b5465ba4b3c549eab91f3897454097537ae8b6d84faa5d1391a084e23251552077f62c884fa4743e992527ab662f575d07655e7c777f5a55dd32af365648f8ae5b92f9459f8953e33f5f935eae55e6cd7039fdf545a05b77415fe524f97fb64f729dc1e536ba48a92aeea98dae7f93957254b94c8e57875aefd679c5aa5b949fc7f0d72e4ac621d7bea4f2dc9d162bae9faf8ce0763239293cd94bdc9ccd8ae2422c509b15dd1cbb05c6713e1c9e532956c374b157f8fc4f2d3f8bc7e2a3fcce4f520715b5c9c7fc111e7c77235d724f8371d301cdcb33a0481d72d0fdc456236dd5f088d87e26dff7e755994ddaaf84e1cb3dc8b1787ea4cecf1d20c48a5dc7f9702fcb5c3fc1c11fee9c9588c4e151))
(br 220
(pk 9 32 0x2aedf2505c5e813c6e82b37ae4b52738beb7cf539d667dade21179f5e9aae7f4cad3a69b15c4b5bc96ef129cfc3e1c58273b62d4dacd462f40a0b7d24558b89dfe8b01b7282f10a9b4fea83d47e7fdf9d366e1b80d662acf0d20b92aaed72317d2edae5b8bd9ba6c17118a9fea4f70391c3f4f158ff6710b1504b3d54f9af75b6e49d83c5f57c2258bc3f7f4ba4b1adea3339ce77ad11856d82ed5052ba0a7d9ee67a2385055fcb13cfcbb9ee56f8a92a7d57ab106527e72c5ca7082e14c1696c3be73746faee08bc5fb7de7c22aba2f37de75dbfc8107877fcd9266ecf71acb96dc17679860ae92bbde22d2394b0ed8295ae5cafe140e9f95c945e0bbc4ef9e8a5b73a6e52e769fc5ece13a1fb8a76473876dcf705dca7f33a5cee82e494562b1615d5855ca5d16bbae558fc54176d81b3a6993dd05376e567aaebf4b0aba4688abab82fab9acfedf15f092867ab9d31ea4a768fcabfd50d9fc573bdbec72ae7be0b2390b4f4a58c8215475f9be77b38b53d8b97eee6319e6c173bceebeacdc32d5225ef9b4fe3173f6b07ab5dda0b9de94633f1533979388e67ed883b77e2814cd8eea2c8b1)
(pk 9 31 0x598a964a1767a8ed27a5d1cfd5a5dfed3b4364f3b47fade15187f256f11c84173082e5418ba96dc7aad27a5c550dbea5b9f9787f8c6fcb6711dde37cfa674a1511d8cd937aa11f0f88eb33667496a8fc46f1121ddda074bb19365525ab049ce98143a770d2962b8fc54b6d6fbf6fd3b688d37673e4f96a6f92592b3c5e419501b4dde25ea491b15c374599c83e4be0fc9d6dc0edf33a0e130959dc176b88c4e15108e2f9cf7e286bf8ab68114a4349ce976add2987fafc562e1bb6efac1754a7298694f4069767a2cbf2494148dca2a3fcc614af10b5c9e4ab7948bccebe1bbd319c56593897758c594da7f909f9b07e1019cee494475704da071a79ee5370c1e2335acf0b3cfe2b94b549575c89cfcb31fcb795d46adbcee1c59254b941823c242617b88b7fb3847ae23cb25cac599193ae8544d51f8918d664ee40d8509e053d39c259e4bd51f5df8497e88567918291723a6ca67f2175c45c9ce06c2a05ae955713c06dae4f1eab309d8166ea4466bcb56c9424424445a33639513f95cb78bd8fecacf20de7e4ab49c6389dad95cac17573f0e714a5ae9b55c0f3f1662afcfff5467965fbfc579f5baf))))))
(br 168
(br 216
(pk 9 28 0x22c27d99cdb8b388491d9e232456f3afa9f3f83ca6c6d5066575bd3e7f519af911ab25978bf4456c72783ad55f42d6b1af0a7ce751a2efc23072efa696678bd76cc03ef3afabae4cd51682e4e3415228467f79cb72924c50cec72a820b3e55a19ccf8db10dc5aa385963129d0b6d82d9a8c9f1b62a19c4d54f312ec375998e96822a533988dbf9e2fc505cf31c0e1d5193c859ad2e7139dbe2a5321b56eb8eb7817190b6fa8d9e969d9b654d67f29f2ea25ade8846583cb5b7635f6d5aa923ce79e4cb0939cbe5adfb0df4bb47db72aa1d0787747d16757b6f52d1376a1598613bed792ef609bac63c71a9388bbc42cd6c627e4476d3e2f47dfe9ecaf11afa739b78cb485a7de993d66635227171f0d69e29950ae318efb5ec25ae3afc277ea211c9db73f93c65634f98bd3970498ca856d4894d66bacf97fb)
(br 226
(pk 9 26 0x1de2321a76739da971aa28257a7ca60f6327afa7f6dc775f9e9a263779394e63d5115f8bcef11330907b1acc869f5f658c57a99441476bb183c5f7d3c2594d7a6daa47c6a594d687e48c37eef1c5fc477c393ed5312bf3c6b070ca6b5fdd2eafce79649fb4472714e45eb11c542b2c462d2115ec49be39c7312fafd2c5523a5f1af513c42fe498a97939af74e7da7a6859ced84e617103883c235522d4f19cae17e55813d34b2f6a80c57559e9c997c4e42f1832df8d4ccc44361498ca35314b5d4c3339aced4f9c44eab27a38aea15e2b194b3d752cf877b5ae531571d5b156812a776bcb49c24271ac85dd0bc8a5113d653d905aa9b2f94c2455e9dc73deb5f91db17ea48e73a5c72b8f7d62e457559ca7daa771394a495ecf142915377452153c15365d848a94cf7adc7055fdb220182e0ae4ef4fafeecb47f1f)
(pk 8 23 0x6fafa2a2345b3d2e9d94c1edbb97a657a08af1453aa29c64f11e542a477d050d85724e0ad5055f0f6b4f7f84558b9e1b8622a3e614f30c986be9829aacb35609cca62adf0476aa5781c9e972930c791f2a34f24d55f26cc453856857d327052d4b4ed04a6276b99c859acfe2bc9ae673bc6abc8ac9e82f4cd573f1dd44367355f1183cd61adfa6d7524bb8474e3c1abaedcc2508a61d76f9cc82179209539e38491614551db)))
(br 184
(br 86
(pk 8 31 0x39d36b34ba6487577b4944fa6eaf0421d5d32469e867ae8f1ca8f78b090ce76baaeaedbb8e579d38abf58fcfe52df0844f3e834b548e5b04b54aeb0f41e035aa762a97d97109fca67693c5e1d14ea91e643eb591f4b25949299cd3a4beb2fa09771e4b254c96df9c32b0b65e109e76a5b70daa2a8e7b1f493c7059c76a1f8788fdf5d91724e121f4cb1ad232715c29c975b417a73ddb7f4c73a192dac82a57e7a64ea31188f325f94c79ab24234a7a7ae6ae1141567d7e16b6a33591b3f9da47c15496976b33dce23327b0cb054a82533990daa738fcffd2e2ae56fdd)
(br 66
(pk 9 36 0x23a0a3c8f8b2123f71dbe16e70e3d8b9a71523c8f2afab5edb97c8f6bcb85974c47d6e7743e474f417124611dd68b35d37265ca413d3aab23586770dcbe8327f1c5ba384d89e3bdeb0b35b0d55f5bfd413af29c07323d3948b2fa9dc8cbebf0a0fc66abd3b5dbe47f4c774d9a9bebb2fd688fdf0b23af14c86e5380d665db6ebf6b8925b88c555f8b1e9c3f182e16fafc735d69f84723f7df587c23964d40629f16b91f66eb2822deb61ebd79a762e2a9fd697a6992ee58e3ef9ac1779daa9663f125fd687cbb5a51e2511beb15a39f49c9692f4d7e5a3aca92f93cfcd7e391b6aa0e1198678b2c7e236fa1845c0e29dc2f81c5598ae0bbcfaa2329a0bda208b851e2ae392a7a3f4d8b2df9f028d2318b365e82a96b9dd0584a6971539c7e436ab7ee9cc121bd47cb3fa08bb5f522315c5571dfa39c93323ae9b2b7ce69b0e91f7d635095d4bd711b61492f5ee4b4a2d29971da568b0a02cbb77dae12f4e462f271077d0d1)
(br 186
(pk 9 31 0x258a0b2ed71f414165e0b728fc63849fde9b085eb42ace1eec7178aa665c5f8223e234c8af1c9c47535bc663aac180f91f0a4a7f444bb1eae2fb0b5c8e2a3f71ce6ada4a8c861218ef4e2a3e8f01f729669bb1fb094e51f1c9e6bbf904ac1ef2ab61594eadcb8c74917c7938be8a3beb9498ee38fc542407d6d19d4c7d19ade26f0a0428fa2b6791b4c314dbc02d758d486a3155116d5feb2067a059ab4b55cabe11784629112c5ba55f9415285f15c73990b2317329f00c463f5d155164726e0998fa910a23111d408a44615db665753ece253528e3c670ff185f15fd56e3a8dca0b160b74e645a2332fa6a39d5d1f2ae452c4655f54e9ae8ae146a9f5a4143bee2efa60aa7252d0e8488d7e0a5f7f611745d74f47efac96c6d51199c2504d508efd7c9ce622c66fe15115b4915ae2f5beb216123f6104eab682bec22d962fea93a08aadb6e5e9f0e7127b094b5ca69715482db2a0485beb39c3a3f6a92dd399c319ede7f2365be2d7dc668cc89229fc858a8cc4e440fa3c07ea8accfd5c5b)
(br 46
(pk 9 26 0x6a8a0afd8d85b283daa9b4f89f7fe4f4c505ad84fcb2f87fe4493d5663fa64f8a7682fb57e35f3829fdec87caca596d4c37b45f1e25c14f556524f7b4465a14e42dd1289397b47afefa1a8b48669e0ad247c468f3dd5c3f41076c1b8688859e47389dc860f29a5e588bf8ad3ebeb18558d9e92533dcb6a7a7f18cda67c93c2f1ad5cabd5ef83d4b48fa043a127b9c417d50a4da241c21feb8aeba2ef293729d3b59e4f5fa08bd360755ce5be88bd609520f169388b7dcaf855572f85e8852ac91f383a9bb79c95c3ff3750b16d598ce51c5961170a49d76799d748580d7c17ea0ab584c2175bc9bab8cc9b12138f79615123c757c2bab34b97c3a87d7d70c556f8ae4a5de47e120944462ce48c3626f9228e72b4a44eab7399)
(pk 9 27 0x67524a9767aaf75b0b1b4151cf68904bfb929a49ee08d2c5138c5fd3dd63f2f9cdd55bd419ee7b44b4dcbc4703e633e82eade19170f6eb19d8cbc07c16fab6bce0a6396731fb8ecf150cf24b5c614943d520a5711f7c118a8d98c4aaee4c173b05368fa0a5f30c25418acb407c74ed7ead8bdc857a71f48c582a047ee388c159c73e188891120cfababad02155bf69ed2b23bcfea107f8dcb0906e9c423141659546b97caf11b8e892ae856592e56d50794c555f43f39f26be34c33311155f5ca5315c56d507b7a7baae47d8ede4b55c4e1244144e29459c0945ae6629d052ce74088d69572216b67244973615029bb5982dd04eb8b62c44fcbe9376e6d7c22335d2c543f51688c9c1f872d0a713f9c955e9d75adec75b87c9733a594ef4c70d7c539915d2b682e51f9cd866192ede22670d8e57c53dd08dcaae4e8a56bda4b3f3ea2344233865b658fc5b5fce4aabe966232b4c3292e8bae4c30af6fadda45226d13ce6753ae13a51172277f55ce557962bf1feb)))))
(br 154
(pk 6 24 0x1064a4f08cbec5165d8d4b4ce18a50b9deb30182795d09d155e046f96919cd75c8d5aaea11e14f8b29682d7)
(br 190
(pk 7 25 0xf3cc8a258f31398b20ae51653d046527bb66aa69c4edb8861e7101d5ce9a6d880ce3042f8f087576b36e7a314a55f5cbe072934e251298f8f93ae9cdca7f7cab856a9be4e619f1a77382da4d545d157e2740605c4e94e032fad313989d5642e64528635165b6dba0ba8ba28b235416dc4fe2619618e3e255b)
(br 192
(pk 9 28 0x3c56aaee4555108c45cdcaaf84abb3827732d74c69c6e737423e2554ed39cb446e9c4a667727ba0cea74c9e4ad755c46862f9691622f9e28e44ce62f4c86b3114ae5579e874dae8b8a48bb16f86e7d6994daf8d49b6bdd65f5b379e98fb388ef71488cbf6bb10dc6336dbadc522654cda9c73e4e6e88688908df94c1e4f66e32b1b547b4ca7793c55859ba41686f17add5e9c613d46925232fd4e1d6aa2c6a4e5f928a2ff26dd5c4448d66739c9488f76b8a2d0baa0d646fc8cbf14549e1d6177846476cd766e2445cc73159ce3f13f227b96aa760f23d5feb09439d49180b9fad3dc5fa97787a8e939aa27153d55fc63c142f8b7e2b82a9054f67828794ce69e82ea82a5151fa6d5663e418ec5d32abb4bad5d1e5ea1f62ba93c5f8bae59abc0b7f9eab05070b735eebce29894daa0ed8f9ce64d54a9b1f8a85b23f9071c5c62fae9ecf18bebe31cf7aba9d395907635abfd66b8d713a7794edbafd327f4edfabfaa55d4d84e623219497e2ae9ae548f0ec57f11b71414a74bdd0e88cc486526b3b9cca60baacf054aab4f5363f15c57f6df9f)
(pk 9 35 0x4e88d7e53a7a4f7093d234da0cbd7aa61b05beb1aa0b54df17a526c546a836ab1abc60b353f159f398f1e1f8e937b70be58c71e38ad1aa7acf250e82f4f5b76bd77c6a9edba5cf984af86cdf1aa59ce0ff7e099462facb6b647caabd308f610188f7daafd4f0e9f66f9bea6ed22612a3b505cc53db8ef7e5fcb168471e0bb6ed57d67319d0c4f9fc630cd8fdaa355fa8d6f7d75b7a78f87ec68f11a7daadba5bd35f0479521af50e8fce22d85ec456bf03d69652e4a45ca31c79d331c8e6aa43729ca7ed5823155917d66a164ccdf3398af9042f9b7318cb250ade5576c9f29b1eb83d52c9eeaaf86e0b89fe9b0592911597327a1e5f4b26fa3e6ba19ae9f4d81d690475c302a73be9fa6cbecf40e4322329a8b504b69af8d5503e8cc7af13fae71224a579dee1c78883f940fb7f889f1af8cce69c329a75a5e26c3bf5b9c5f99c4f5a03e318e1fac62afc5c77a7d4dc2f87c672de193fe31e96e555ba813ccc33623eefade2f05db616ef56be642facb69)))))))
(br 212
(br 152
(pk 9 37 0xd2861e2550c9309acd369da0d265d0211836234f08fea2b2f4977e5791766e1d40b6e9fc6776d82f0aadce9a1b9976be78b88c62315a6d7c3c1aa9e5eafced3b884bb2dfc4430f13a1d11b6d7cfc33f1a7c557ce274d66034084e680f5f4a086023d69e5340b955b25156e8c6bae62a591277666aed7293fd1e2941a76be91b15536033b496ce2f109e28f4ece2eeb309bf516db409d4f74b97a924345c8e9926b71aa2c07a927a5c8b294a6b4084c065f29c7b1b5425c5b563db73a61d15f8c5e6ab5930eb6211161d17af96e2aad55bfd7d5025d80c638f9714cd3b8f4f16c7cee81358da2aa5d269e2f8988cfc961378b38e759afd25b70181e7e4b8b499da8109b19517f25fe258b2769652fa8e3c46d56325c98aa92fa97736449cc433b5cdb5f33fea070acd854858f8b25d9cd1e15134d5f82fede5d26cf15cf4cca70e7b81d29ae9b13adb9cc0e75418b2c7d1e215f82fabca2de75d0d)
(br 168
(br 133
(pk 8 33 0xf0ebaf4e275bd092f54cd92c0d5b3ddfa97039bfc83d469c5ca5dddae4b235986adf01a5dfae43b7edb11edf4996e1a4e27db6d491cbd11b6556d66fd4b9eee737cacbee391a769eeb3459664eb8e6fdf9ae966503e1155f9d43d4edfae4a4bfe3a4dbe2a8bc652fcee520e7b874bfdb3ebae1501c23302ab5e4c3e768bc3a01194f771d2657c5969f4cbf7339d7456130238709d01b6ca87407d72bdcae8ac66125f399ce35130a019166ba351d2eed7a735b7c4723092722ced43)
(br 137
(br 169
(pk 7 27 0xfe5058552146b5ca4016d83a6c07f9dcaef165eb3d24bf3ba383d5fa7ca525ae6a46fd42bf29243b77e3a89a048b83c2bcdb6e07019f65f2f493ae31f75e4928129db74fc793e6a2fcb35b21627d5bbf03b5de98d4593b51c035d6b62af281ae634bf729b338addc9f6781cee8d13a036ca9b26eb72c47494f81dca667a767a5b954e3)
(pk 9 31 0x239276513be361a426e41e8b39d67263501a8cbee54d3126c635780c2636cd53657af81ce22bfd38bf66473bea9884ea6c4362e54b6922ffa79b9e10893f4faa1d616c7cc5ca473ba8c164348050269cf1b5a75648d54e4d6aedc9b36edb4745a6e11463ef0a790d2e0f3f94988cd168f6b24c47072924e3d2e59879deffed7b1751b6f2c4310c8e1d4d9eae516355197ce6cf5cdb06821c71e67239acf71a98c05af51a49557ed02dbb5d86b667bff9fae75f459f1b4709b5cee1d10e4c5f9f0ea86776b019a83c46faad52d5b0ade7949dc859c5060f3fa2c4e6a1ab6d1c3f0e43ed3936e9bea232ca0463352394a6a3d462ff27713b5c46b507a59942c8688e67c793a0371b3cfe9a0f5ac915eb24c7a7dae0119e5f2c8699e1e2fc59ad9c96d52d2860134fb720cb48aeea49f7651ebbf649811fc0492d6c7c1d9551024ebbc49c9639f6bc718f249255eb0d035cb5bc37e23c8ba3408a6c318569921734e13ae703f3efdaf13b5c475f0cc1cf7318d))
(br 131
(pk 9 34 0x8e9afab6e22e5be6e1664dbe031ab54371d5aa0744a4d7d1adf578255b2ddbe2b39d9c00b3cb355243c936a86ead8d4d3ad2faa585d848d24f5edf29c3a5d8d5355b094bd71da4f2a807a9d48d5d650de96136b97cbb66e1d458aa53636211a598f06e8f120df176fab63539db72ed7e189555a5f52ee357e2a8d48bbaca6c2e2bdda29d78c52e2145976dbab6c7d1a1e7d91aada05b75f948e80c76cd03a3d35af8d4ddb657597d4a75a4e7299dabe8aa21458745edf6dd02473ffc24681df56bd857e1d4b898a4ac6bd1b1ead98a7862d552d38248c3d6165480c2cb55ffc98578763cbf07918d56992611aa4f5ca9343a1286f7b4d38cee711aaf437a482e73beac165a6fc8dd57b66cf6edcc16370af525f4d2edb706e9e86f39c17c5dae6b94c98ef6aba83abf2c8d79b35356b629c3c7)
(pk 8 43 0x27d021b8d7e931af8f6e4fd6c3335205a70da590e9b7c6b3e349eeb30e84c131dedf5fb5cc79f24ddc04df8d25f8e33adc40bf57efd8ce5c251afe12f021a136f8d4592ba8c8d5fa3dd0ff2e776b04e96eab4ece9b5c570d6f9df6c970625e5b19dc1f93907713c86a0c8ec60753015f5cef164bb03b6c2454ee53afce995e638d0de546df59a587524ed6aa3e6cd701b7c6a9f479daba5603b6c0dd15ed73bd0decdd691657ee986e5de32045929cbb498af432de7c43530b3b69d848bb771591b1ea3e4e6cc3a353fb7c26979e0b80573ec7caa6d6f1b57e1a2b80c0efa886e39769bada3c8e93092076c6a1d598062606c1a8f9459dac6d55f1791f344be5cc1ec22331389ce524f))))
(br 176
(br 134
(pk 8 19 0x176fa918088b9ce4541dcd6dcadebcab8118a680c8e2e0a97d32b7b5e0263690a69e1301b18acdbc4ab1575b6fb3bc4c73b14e5e1799ed24dd784e580f010acd91118904ea983dc88c13b2d3b4972db9ee533b4e2fa91f0bd89bc2777211a253c99848b9079dc1c31e12ed5b018cced4b9c4a63481cc28efaa6b9259f3188c71c2579bf2cbbe22fb6e539ce5b8752e712be7c942614d3e717ea768ec48ab65d0aa6f1a5c5f470992e7c9488a6c6f514e017af0ab1cd3f)
(br 120
(pk 8 30 0x4759a0c56db8564d2e0704c7f2a7e155fc93dd131c7e8fd10997f8e70c463f492f4f7cf25eb88b1114a4f3b94c1ed5634d0b713d8b80c261bbea5d8f745864d1c471ad17a623f56b8ac1e45cfb17d988e976b9f946a4542a3fc64a70d848b9f66b259b6a87a8adae4a4f0aa922c43f2ef8e2fac277964a5d8052e2f0aa93dcb76aa497d9c2a4f30dfb7d2e11c7b8e7d5bfae3f9a4e25a2bf8b002968dd15525cd9677496a4a32725cf497ae51ea8c7232687625dd59ebc2331cb9335506937b928a1152ba5798b5c22a4956f4b2dca9c4564f31d66035fb6570cf72f4eec69a5307b54a7129f)
(br 96
(pk 9 28 0x49392a42c4277358f1f4d65205de9f0cc77cf9f70fdfceedcdd02c9151fc44a99d492f171767e58695348528856beac33070fc2cd12cf91e171f9c0a4ff38fd1e7fe7d8ab91768e78eed4a7caa92aea3c92be2ab334f3ef4cf69b038cd1eba4f9f9282bbb227b4db099cc6e1c2a0e4a79eea587715f3dbd4dc166ebceed3f9e3bb1cd214dc5f9f1fc895f38fec305c5d1d8bf0b6f896450d87da356bb18f8a45ab74df62150b3477158ed34844a90935be5e059aeb4651845dfdd9467dcb68ef336b988358fa7c9f17a3b7ec85fa67f35e7e72556f31fc5d331636e2a2b5d0d26b9b11b5c0e772529cf6c60f6aa5819b13fa6c9426d6d50aeb8ac9e91885464f03a5c978c0692d78fc9d341a242c829123319f731eb807f0b3cfe999e1a2fdd33f541658fed64a3f5187f4448fe7ef93f68a8cea547f39fda8c2312ba6725baa7f7c732daaab0184c9e52231f92867df2751bea12665bc42c0fc58330cd3d32ee4a5297126ac167c8588ba91e4f0690b9719875dd1ddac564a0ade9c3aacbd9c2f397f8b13c5289fb3c67f2147f8c79d768ba3045a2a4fc4e27bb93)
(br 192
(br 74
(pk 7 25 0x5f0782ec2214d2ec373595efa82763c427ed709d03a53f90627141f8d29ad7d509e6caa8a7e38482453b5c172f8851e2c857b631191e7e972aa9ac4c6c24a479f18f744ac5c7ee5150971d2e1aab)
(br 154
(pk 7 29 0x25d3525691087b8c95bf747bbf9dc3bc8c7cb7cbe12779dc4e81c7e3ad34a83fbdcebca9893c87530d06d5251d6cddfa2a2672a75982bbf4a67b9dd8f92b19adec2712794988b49ec95bea437630e9ce06ceec167f4b81c9e5f612ecef05daf4d2704cf19b2fc3b859e9d86e673b89cef05d1399f)
(br 104
(br 166
(pk 2 1 0x18c5)
(br 60
(pk 7 27 0x18489f6075f9c4ee2217f69acf1531298c42e304b1c7ecbd61263b1f211c16aaa7c0ba7d26e1d89bcbd8ac9379319f8bb631ff938fcc73a787ce67d5b3dc1dd860a9f4973321572531398ec73b11df3f525c93dfcde84cf7359dc944bc93ce2665a8cc9bcf288b90a9f75)
(pk 9 30 0x3f89d368bc7d375e87cc546dac95962edf72a697a85324ecb0cccb5e4fad6eeece59d3644e7087e676122e59e074de0b161a9d1aedf4beb1f752fac7c5b3963039c454feb4aea2dca39973f9cf761fa79cebce58ebf3bb235d38998fe23c22e99857509c7e53625eb11fc8513b5edf8ec33ab27daf4da3c66a32b2ab0ec49b0c9bcaaa49b926f3e387d75d253138df518609cfdfc4baa2a3103eab5643f1598c30ecef317751596a8bf3e7bab616cc758677b3cc4fb97d2b8c3aeba3f05f5089cfac3b8ec144f347a6d74c8769b5dd785f1489363c8c477af554971523be72457584c64e7f4c8c5c91b497dd5507622e6adbfddfecfd9fb4cb553eba5eb6f9595585b5f4460affbd78fd1ec7c7ecbd60ed1fea149bf0cc292e50653139d47e564c74dce5177f7af35f3e4fab29b35edf72cd3f62d847dd9d46bd7c9124df0bbb6aa6ed2279299c545f1575361f92f77905756388b135ee4e7eb3899d849e629b53284e48891362b1f152984afaab0d270d7797b)))
(pk 8 25 0x11be9d5be7b1187e15f572c72fc2875242f762bb9582c575e118d2d74d98928fdccd1875e9baa4d5f82f5bde15d89a6af3af29cbb7d6df23742dd4e297b4cb7d9bb908d111d7890a39baf3da6d8c29108fbb0cd8b95a431d4890eca319a3d8d550c73d51e4d14cec6e48f44b0dbf846363a3c8b92a14b1fd4231f54b251d59740d82b2a06c497ca4b78a2cb1729c34dbb99f))))
(br 60
(br 216
(pk 9 31 0xc168f3a69bb1ea274173bd3259584be620edaa9f050d0286d86674d3c7eb6f81a85886ef5c2c158e7b09d38917ec5d9d54e330fd4dca0f4577ec2bfef219915272418a3fc62263e53e62ebb616216b68a72949789592369fc163dfd6368a64a444edf617ca22ea7266564c6296cf290fd118dd6f8454a6a16630d399f0ac96959e7bbea6b31292b9c78ead828962a684cdb3ce2e3a3dbe1eb08a94c348fcfefd8280be362b325419241be3e62969a7b8853dc31514f084b8e7f056c66cce4e49752fa3f44531b7943bcb112bb3dfac6153e22fe27e4c61a8e3915e394e7f492bc26770788ce2624f29318a49445eadd58166d9e0a4aa4a61a5ca2a3f14b0b558c41a7b54f71083cfb5f9ac294b871e632596156723c373d8aca910b1b12f57f23e6c0b91e69385fc671299ce3f3ff157292dd0962e3418be94bb1f94dca2a1a33ff58c1e92b30d24a3f728a94e1b71c7b13e7)
(pk 9 31 0x4988e2b956cad9522631b2a3cbba728681ae41473f213966f97e7c1d92ab7e998c97cf1cc4624499e53e2f29069cedbb5e7e11928a51315d4f8340d611445af0792a59ffd4937d5c87e8c363996253f155d12d1c468828a51f382b956dffd36f65e1c3f7888e1b38d8cd2679ded7d2bde980e3f999e8947e0b748eb82ea85fe49257a2d75de382ae8789435760d2ed3ef1e3b5d3d3b9cebce66c7580c5e3f07bea076a88ce24f29156116e4e1bbce14c6682be41ba2f16dcc736238b926f3274ce5ece669cea889188819ca9ce67a19b6571c263f253593c8b112b3d8b8ae2331278689136891c448cc7316a83ca633634d3dc4f268fd7d844d3f47108ad3644ce13d1e58a5762fbea9424c7c716b2df5359f65784c1e2127928ad3b0919a4daa9223038fd8ca9c70956d1e7b70d664a771dead8ac42c29bfa8b4e34db09133b8670eccee8e6b04a79fd88a4ce9636a6849793ae834230cd8eeacc945d332ec9253dcd7b347071bf4715e68a254b02ebb8cbb9e6789269f87bcd5325bb89484968b540b917142710bff25eb))
(br 36
(br 216
(pk 9 29 0x5995e133a9fcbb5db0c2ff2baf19323e6ff6c2c47920f3f7464dcd3d8bf0fcb09883ce24f29a3ce59c4ba5f38dd647588d5b238692f215963ad258d84ce1d4d3f83ce24f31118949d46b28888d753e4a674d1b5488e45a2c6d52ca25a3c74d4f83705926672f0effac8ec162824d1facb2fec478e0f2789d341a71c8e459e5da0dfc847e54d8cfc148b86c2c2516dee51fa8c8f0d84e47b93f39d7ad690782e13389c8fdfd64e2f5f528bf3e4982e463fec4faf0b08f1e9b3115a35d39c7c7514b6829b4cc119980cf1fd6638ee3c3a0bafb8be4f564ce5da692e149e6705eb623cc9fc9c167d8bade0b857415ec2b2286b8fe701b74e65ad20f3888ca44e4f5189d313f689d312df06667e31524a6629a08e2e314af83c173c277082a5299c381efdbee5054788ecc55fb1fb8e120fc378f03accf6bf2fb54c48b96e9a6177188ff189e533bcb29ec8b976944711e5b38a4bb4bb1cd803eacb950d8aca3b7a55c71bec448bea797a6b61294d2592b39357cc73612e388e12c63b14dfc9c4994bc4bb1566a34d9ff8aa5d7d72b7dc70d23f40b7ece709bac7)
(br 240
(pk 9 23 0x174251d8b87ef17deb7daaeb2f1e397aafa6d2ec788e1d9cf0c07fee8de98543663e144f81debd61e1310fc8f1c117167b5e27112a8eb0ca7c302f9e3c74ee194e8ff686cf3b3e0b1cf1dec727295aed5079c49e523fd7ac1fc9b97c9c12cea31aee64de3c3ff3982e1b0ad7998e55b59a39671662ed54c5ede391e89de772ab623616f63fa7dc751afaf3a3cadcd23e26ec7ce6dee5d782cb8e3dcac2faa69afc7f4ce3b388b5e62fc8928d8c243d0d98c28953dcc79ed1ce51a4d7b5560b1c3473fdd0799d16a3397ea7d61b159c2cc4a3121fb9e399fd635e13f5978c5df58fadef8fcbea7d7161fbcfe4e24f119883ca6fc39167e092f436f385238685d13cbea37f99a920379d7394a7539cf19fcb5f187fe755844671279883ca478bfa3c1a7b3d3c5c55eac7)
(pk 9 26 0x1cb8f935afbe853b14d121fcb87f82cba4a991b5af678ac526cf85b24cae091d5ae1ee3458fc4fc8e4ae52498a71d46129b3127e19741549268b444444ff8e24d19e8340ec9a7f188894d5f48b49b1ae906fe31fe39f9d670b3eb03bc79f473ebd797d6312498a9a23d6dbe6be7bc8ba29492689269f4d05cf76ff3c3fd8def224f979feb3936a7d5b436a30ee7fe51c97f525ab22b33d393912ada1b1d6f39590f43446621fe360b531af77ebe471f91a5b7399a3ac064b9ea6c3d1581ef2541ed53893c4652621af3d629adf3f94ebeee3b5eb271378f82cba969a9f4f4c453307f4609790d1270d47753e4580f94c575bdbebec98e44a4f1825470d90dbeb7521b4989453317d93035d59cbc721a5d390d96f397aa3396b2ddaa9f395f039e751a4dd43195f9cf22d8e761529bea9a70edb95eba4a561db65dfc1ec2711193cc4a4e382e2926ec259d885668265857098c1c4d5f92e4e38fe5cc28e63efe1eac697364ec7)))
(pk 9 30 0x3198c1a2486cda7f3af273a6e1cc999bebc2ca409e4bcef39539cea84c70d61fe35b8bc8581cfe3d45bbba5c9e47950a81d2e2f2ed25d64bf3667614d2708b93fda22fccc859d45026558ce66d9e7127989498e4916de0b56454e629db3dca772505c7ea283099892cb3a93cbed52999d8c6614e3f124e9a9f068fdcb4d3b8fd748b459ed5e4624de47e9f399672b75f7282c8b8669e5b5841a44eaa6e3996c2db929881d939c42a7144ce78c59326d43e72ea7f29bb94f7a6e3f64717476b482e5371142dca67633dbbc4be5aac2921fcd394a739edb9c49e62536fe3ab67ed16c2756a988a89efda5d4d5631c2e30893a2463d6c7391e445cdd17dc91389d49e74ec2c67e72c73e09e5318bfcae88c29fce20a9e5ea8f6266393947f6e555b189f4dce5ec727f55a6e5b7c26676112f92b2527988172739456a71e38ce63270a7f5a4f69b3185ba4d9fb27c7c93df114de384e253f2414351c478a058f93610d23f251fa5f713efac7c1e77999adc38f03b2b26b8ecc647e5612ec23c7e2e594fed37272f57283b9905b7936f60b343333d6c2b2291cc7ba01d92b1c50d23cfffb71c9313e7)))))))
(br 184
(br 161
(br 96
(pk 7 20 0x3dca3148b27199173e7ec978b10aaf90fc46e8ce124e15487f8c5d1465296a95e3f46f119cc9eea70e7db7d1f8c8e78ce522945563bf26f66901877e4122345568f33395d9f19c2442330f21ade7b2a2a8621e141afd8b9f6f38cc4310c174f13b8c24677384374234467639372e732531f298757)
(br 120
(pk 7 26 0x1fdc311beaae1155f94ba2aaff58a57c8b05b0888495913c7614f2e30b212ce4c3df052acc8889efa5098c451b55d0b3865e118b23d1ade0b566398c1e9385f5711f7cba242a8344442c78b60a155577b908ce444e0f238537aabdf112ece2cf7a6d75d194553b69ef0d8274738f591ef8c442a97503d57433185055f39b8ec24a47f6619f)
(br 84
(pk 6 29 0x2397d36d74c8a6b3872bcfe7b9ffacc16e9762d4612e39cc7ec271278a8cca64a08cbd11398d060777606beb01e2d767c99df31bddca4f8d72efe15a9906289f9)
(br 60
(pk 8 25 0x11e352eaae0362e8f9b2eb4e2323c3cbe122b957134c8eec4f9068744315be9f17c46bb7e83be2c5c2510184daa0f630bc9c52288cd2b782a18861a9f074035d2ba7d1e0d0a0b8577f937c6fa393a7d4c9fab9eb0a512e8a9f2529afa23f272143407e1d4a3bf02c1407e7a199cee216fbf633459c49e2a05d111c222e60cd16f834424f6a84cee9f079f849284b1e772384c248f2f632771c8f5327eae298fc5737c1c67c609868513f259)
(br 220
(pk 1 0 0x5d)
(br 216
(br 36
(pk 8 22 0x564c733d5c889c8e67ae8a0bfd43c323cfc16de21b1fec478abf5d0d22c87c85510e93ca6a56623253db553e0f4bb184dc8c7276f998290d7c6327121c43a8aeade7b6aacd3e130791e459793852194c07ab91c774599d751e2bb942dbbb276e9dbd25113314cacf713f20780f5729138ff181f93dcf6b7bc57e0d31ca49e9b3390d8c3d1788cc64eab96f165feb)
(pk 9 28 0xe70515dca3d618dcdb8e3f3ddbd8bb7cd42eed7dc29dbf5708c50548512aee62705be1957432f01ca44e0aabcd84ecee38cec652fd0a3f5644cc71e3190c539790d1ce2f09a5ce223fac1dd1be7f647459caae273bb451e6a10b6477d624976319eae63277d6c70457ce653631f8eed0b63e5caab98e1b49cc6df59988b982e8f5f9fce2c2b329c86136a83cf69f55ca33f8a0aabdbc442a8c9e713f8aadffa5331b055beace1fec7e3a9398c861be255c528b97eb1863e34c8a12632183c8873e3e4ab912f0e7ab91720f3f9dc5647c217e9b88ba95763948c71d50b145231c5328cf29163b16cab9fa216ab978b6f39a8443757a72d40f91c2c1889f984638cdc375270ea2b9b7843143445f2b5392a727ed538b3c1e2f5d4d9d43f20d4a28ec9ec2c63871ebd43a4e27f90d394331ff7ea1))
(br 178
(pk 0 0 0x0)
(br 28
(pk 3 5 0x4d8de7992d3369f)
(br 276
(pk 6 20 0x3a84f776962e23e20339d722c2edf169e5576fcb8a67d7ca39d423e2756739c63dd57438163d627f90d2e8a50a645eb)
(pk 9 35 0x7a84fa975fb38e667bd6e71ea18d81b1712b553f6335d8fc4622e36e51cfeefb98c8426294f84dae8de7b8636ce17b19a82a8aae660d7500f856fe16bec0b7f0eeec9f0bb752d33e2ec3561889988b985a605afef82e7760d4fb7eeafcbac6e3eb9dd9f8df7537ff60b8f5586466367ac8e8b08e0a45affdb866fe0b305e2e6705050f05d705c477dd45a48c299eafaec3f394705cea733552509df70d7e0b33b95dd9eed37486d762c5d3df92955d8e1f84c286c0b2842f6fcc8354db6e1baea2dc73919b1bbb7a85ca3fad2d7e38cffdbb69fb8b0d273e983cc75bdceffe391cffb7edd6793c73ba6d7a1f38e265a48ce45b619f1ad9cd786886058270d9ecfd84dfac6529f10aed7e1acc8bd7f59336639222b99d7ab5f697d6069cfecb4a2a32856674d322422159e3509b4dcbb386037babf4ce9a4f65649433296bbfb94ffd3f02cc6d7e0d0a4266369d9dc4ec62bb941a0f12fad1602510b02c0aa57e0d5da7ca12394c165c816c751902edeb3f10a16b976bf6a8841739dfa536f8bc570e83c47145eb559c8531b39e38fca4e6c223aaebf9b43))))))))))
(br 166
(pk 8 34 0x6ba6cae42d0f18acc772857ab092dc7e6b2ff8e66f3b04c569770d36732a012ebb8860a17a777603e577d4d3b8e53b95b7021a52ee1976124b9e10bc6f71eea604efac615ba7b804a73e49204ba553393d7edae0225835f45912f0cf6ffe9db965dff910f08bc4671279483c3a471b2994c73e1d39c5389857032fc8c0d827ca5c86124ae10c6d2ba3e101804bf5381b4bb9d723c8101bd339c03472b884f73ef5429efdc949dd06d521b174bc58436cb16945)
(br 163
(pk 6 24 0x2aed559928579574b36814f9fd3d84b3ba971f94a3dbe29c2df4313aba7dbd34ed9e713b8d4f72ec24668b253fa5d13ebd77227)
(pk 9 39 0x4fc2d56dc86bf0e2bfdf4c82e1d253b95e070e9eafaa3289f66034bbbb154abf28014da7958ae2b7437c4eaf3d6d94a3ce3b6c0e1277e489c800e39f493f93daa55599da717b4ee00c1a3d3d2cd48be78cf43494e7a8c67afcb93e95329b6d8ae289c03c3e370f84ed70f7c338f54f4a9c4ace1df4c9785e26cf4bb957dc3a755f91c24653dc6fd5c9d3bb8ed525039494d1ef104715bb66c9e330e8db874423339dfa532ed1dc375962ebe1322ed784f35bf494b31e47abca447b8e977682ecdf19c77b056bff53373d890f57d4243cc637d7c49ce5dbeb5a95ef19e8788ec7ea92709380cdf6aafc54a64af1ba4ca6ed1e9ebbb21804ea330967948aeba715fa26ab197f74c6be291823f52f8485f7d4173d42474e2030ddaa86f2311db98dce76d4188e123637d16727857a63545b921eb8e73370481ecde3c52b739d7c4f13d7e2c2fc7918be372ec47bac83cbb3d44e804594ea129d161b9eed55996edb9ce57ba62f908a41e539761bbc5b766e554fb39c26235ae312ee9f1c6bc780d7ec61761275d4fb93f))))
(br 154
(pk 8 33 0x1aa57afc57824f56dc173b405dd3495a8253c072757fbe46831f9aaeb27b0966e57af9bf85af339662744fc2774dd9be7ab5e122b7c6daa1bcd12a697c749a5786e62ef3059550dcefad80e8939cdc857af8ad32fa8b257e48e4bc588ed360705d747e9b9b9539770279c6399a2621e112793ba98eb09427cda9ced9cea88cc49e52710ebc56f0d55e047274ca60b9f0e774c86903aae31f27f3b454a6538aee874e7023f3888d84c5aa4ab378b7d7ef684ca67c6ad74b)
(br 192
(br 166
(pk 8 33 0x1243782f7507aefab652ed32538ac94e6f65d3b9cccecf578db802d5f745677cdcbbc30a95e3dee9766cd855586060490eeea865c5c2ae0b063c5955aee99371e479ae244c55fa66bbfafa992bdaa2dd890af87af0be5d2a551f92a0c569a534594f3fc8741579db5bde72381254e5f4d96ec7c590ddb6d5e14ec7e50f5bdc77437055490ab7dd78704dc9ef3dd6f4d7cd88ba962e18e53e73df9434cd3f84ea182bc917b6c18676d3f94eb9c49f8b36dac3a22d0cf7136495d3e521ba506553a6daf72916435f38bec15b7b63bf66b3dc96ea4b6d1c717701c1e078997e0c155e731d291c07aa31a4a3c8e69f6e5c5)
(br 162
(pk 7 28 0x4d151f8cc4ed3fb3c06d54f5662b61039c41e532781e1a53253314adf15558fc6df5c069acdcd6c5c34a7a7b05d06cf251f94e5fe4992d2bf15b6f74b4918bfaf3567a619b5717f7406df1f8aa3d8436f8cfe55e5e2020a0ac25f29cc47e2be75273)
(br 178
(pk 9 31 0xf60119b6ef4c26967ceed728ed31c2804b28ec667bb0c461d6bb7d9bb08bc571deb195d43a997bb05ff8da6db73a67384d619f1b62cddaa217ff2c8591b8edb3252fd9d16d727051f76768a7f39bd6b0fdaf4e2f58958e2b8ca3d60ecb200bd89155af04d157c0dacc468b49238496d15398fdbe5923b60186b416f69b6d6fb94664760bdb354e7b7399a2305a336f3c94153c4947252700964556bdde3122bad536c52545848cf863bce432a2dbe1192afd35be509de2f5938ed66e4495aa77aef0c7780964556bff629b85656ec442ed8bf15aa2a3f3992b1c6afb4ed251eb0762412f62eed95c23bb4667289e18e1935dacdc951c26f4dca33519df82c0272147e12272f58f4faa2fc8dec63c30a0b85b6ba73f39645372ab5f8f8bf14444d2cefcb29868b2509a295f1f19b6fb6148be7778b0efc9c62a3d70468ddef3b9934895929b5daae561a3823e1139dca62ba2d9e4b30f8605039ce27b99b79aef11b5d61b0954c64f28f57f622dca0f5994e622c86ed7270b3aadb8909ef6f4ce76ddb60266e7ff58078b34a601495f45574897e4ec2055166fa622e60aa2e31c3be9dae51235e50827867e199af284ef4714628654775f1)
(pk 8 33 0x8efb5d3d316aa6a6d74ed6bd6f0493c2e337c5b9f8a727bea258cce275b7523291d1677354758b05b170ff5e188933899377ead81e172266f84ed31aaa0304b5f349bd73bc9c5bb371ea76afcef05c06d761087be2345742f8817a618aa2db6c669eda45a7db32be86e1196916c484cbabe555af3ad5c74c9b4fc3bff81d2e77598ca67578747aa6937090daad74cb3c8e730499d0f9dc3a994f0aabbc4e6e9e3af7b))))
(br 162
(pk 7 22 0x4bc62a53874e5cedbaccc61e723731b8975cc464a39b92b3a974ea5f5bebf099f8c2c85efbd34c331b1d6f79c04235d78875b7239ffa0c3709964019b840119b12af171287f752c371198974bde799babd53d11beafacbb345559d32c2c7dcac8b2b0ce9d8bb5e0ec6a1bbce635b)
(pk 9 39 0x33f54eee7180f4bacee9dc06199294daac46259357c45bd8ed81c16cee0f73229e2fae875b75867b0769e936e67bacdca9772232538911331df8c575e2465816f186ef6b6cc4cf6a8bd6697725784c95c33a623317392e964bb79a086463f0869f8d35759ba5cee9925724421a7916218f569b9e2dcf75a91b109ad74fb41915ead373ba7a28526e13719dc89f6bd405b05bd435784550fb3be39860263565ca369cab692f46be8247ac96e489aa5c1e7b7a8434a1afc4e9ce12131a854ac8c2ce5db6e53ad4bf19341c46d4cbb2e5a5c44f239e00942594762166d23956ed154738d866410df6fd252f3594ddbd076132b29a71154a6973b48e3685e450b3f33e618ac84f2c8abbb8d6a5f1b4550967a68fcbd6d18c02c2d186533884b4dced23a6455f50a61dea2255a7bb8eecf6217f0cc69629d2197b3ce73170c2532f717e0c7a7c629a381d34ee7b8aa5f6d658e1a9853d2c509fb7adf4019e92c86bd4f655b123b6dc31540e36a7a12992b13e8c5b259853cb59a33b8b3dc33b42fb384caa8c9a94ba887eefe3be75))))))))
(br 220
(br 134
(br 176
(pk 8 19 0x5a4a9da09dcf6949e768ad8c031e0bb5cbea9c55261502f34025341038541e9db377e9d32d0e9fa6d7709379477ab0af262e2b22b38b8ef7d5bc2ac7812063b16fdb5f72f60b00856ac0f15953e52df32c4898461c5d8cb0c67699fceb31f63c63ad83834ac21b8b588f3b1e5c7d25c2c950101cb7058bc4b578b8592058e62eb4060b94eab60b00bdcfe1c972dae9d8bda44a9b73264d9e983989cf2cc16c24bab19adfaf23c03e1008aba7f139999f)
(pk 8 30 0x168f5903e273616a97ea71a8a72c8b7de40953094eb39b3ec7c0232b6e8240b1b4e9de5f48fb72ab0b1f49ff398c5edb9cf8b8c6d1d8da7330c9aed0ab5b31a61b1dc30753481c2d522e570fc45d865f1c164d1c3c22d86dc64a4f5f743e5906bfa64be71f67c5e021527d3d8f1f411ce6dc1eb4ed29b94d525d283dca713ac1106a61e9f62ad56bd3d56d02675d17cd07eb577191f7c798f8c7c943a5371572913170dae231551dc78d78f81757b466ab5bf6c00fbcd5569416dbd9e32cf1992cc54834abf13337ae2d3afbc75973eb35e5d8def611f73add1d51f8b8ea8966c630cc32a44c2e5cf3b17eaaa30abdf6f26181f0f7e73a8b612cbb1c2b56020ce647bd5bc62a024f8eafa4cf0df5959395f965e32c0f3df8df58ea594d256532e19dcede593))
(br 152
(pk 8 38 0x87c8031e3bc7e0b203417d677c7834ab6df0391741257edf94e1d2ee5a64bf0e886048f4d137d5aa0031f2db70e97681934363f19b54ee4a7ba4ce70361fa797a296b72212eca667038a84c562f8f4940a6d986e0fd5b46b7a618fa2d4a679637e59b53216c7b5a05f5490ddaa937b13c0e74c99d79ded53b58c56464b5f98e6719e5c26fa86e933555a5322f15a0524473611faf0181ce71596e134da5dfa1b7f938735a21598acff218b669c4a4262327a5e78233f9280ca9c4562f3b9d52eb340a481dcb3c7fa4c9db688f3b5dbe8b3b4ff0dc1e712959ab696234ca4c12796b1cf988d735ca94c264b9ee9421cbbf98e0c0e926bb99dcb79395fbfd2d661a07352fd968dd)
(br 168
(br 176
(pk 9 25 0x4d5b0fbea5dbdb6ac574f88db72487879b150389daf84bf09d143447157f311694af53f989c9fdd315d3e0de39c9ccb9c4a49e2300989565a4ecf12f3c8edb82e1d2f562282e17b7a618e574f86dc160106ac323c78cf154d5f81f49616213b8691f77a677834bcbd42d1806ffb518cd1cfb8f6d03f0facca4022ba3b0b0b7d5373d66bac458e458e5d920ba3976aff62254eaab6a2cc7c16eb45dbc2a7eefbd19347ed1d162a07fd32fccf5e2222a423334edffc3abb6d62e49eb2f4d9eb49ec6bd1b3be846c375057f2ff945f81f7451994c371531d57e72689f9116d5631477fa976e50d25331c37151686fc868f38b3e110df098a6ae94daa7b22e2111e400b0ad24a24e22e98370ef46fdca74c1d9cedb80d56d54d3dd1937662442e3397e8b96a98a2c175db4a7c1bc781015d1472a27df)
(br 182
(pk 8 30 0x1807090d56c7dfa971c54df9da3545740748e2cbace1456863ea5115cfb3f90d2e47962b27b194c1e2ab6e9a16469dda164055b5ea6122629b4786e69c74ef1a8755a459b989a7499945fad4923692fc385a3a01726b4bffaca498596347b0cd71184726fd038ac9e354b314d9268fd4234b312ab5cb2b57a89d09b943494e1d0dd0442072ed2c56976393313b5368f7b110304654592d0f3191e45367bb372caada38b2538f93823cb2197a2b473c8f0dd36933990c5e2c9ed2ebacf4f9da539fce24f2983c6a622b4d6dd2cb6cc67839375c33dd9615de855926be3e5fcd834b59368c9bdb89f9)
(br 224
(br 66
(pk 7 24 0x53581cfe711ac3ca6231eb7eb406d571c149c1589cc37152fc01164c165815698171ce998eb95b0597740093c780a3aba436beaafc5e5a8f4ba09cca62a0f05968b315f5b70d)
(br 166
(pk 5 12 0x14f03669661d75d2d5f8ff5b16a18a40c598a3d7d)
(br 178
(pk 5 13 0x5f71152163b314b1a90b1789dd55b07551bce33c282dba580c9959)
(pk 9 28 0x553917e4ee58e69cbf76b56051d9c9a8bc74c8d588b10bd66d39c5c01b1c67c709d46ab931142c2172c4e5a69eac42dded545ac76bb371deb3105c355274b39bd9c7c222bf612b5669c4eadebd446d94a718d9afce6c2cdce982e6380b0349a91be834b922371886a298f74738373139aad757a9eefbadef4e0504150326297223a24f3100f5ce5edf5630a96226a638201dae2b9138f61549028df73656bc99347ad8b8d4c48d5da42a932fdde40e2eab2f7535c1c5111b927bbce980c176aa4daf0242d16f4cc705b5e19ede3123566b4c321623b810a857b1eb436bd466ea23348f6b287b92fe5877401e2fc7002db7c5d660ed0dae8cdc6c44298a0b5cbfb7d6c5a7244289efcbfb0cf639ebd043a96c5ddec2d160bcfb9c852493a593c3a7688d9ba96f9a45d148d18e7af458cc0af7560aa02dfc07d859a89bae62826b216033f8d496ea1df4c442acd6e97604531f3946bf392fc51d51216224e38eb7d33501f0513bbd8574e4289dfc5a7f639e73bcf7af0291ab5f90b13ae9656dd9e73d677c100dae03e5ed54223bc507603ef390febd6913c082b8d83af61fdee592686f5516f4da701))))
(br 167
(pk 6 19 0xa2d1adf9f0e816bce71380d1e076dcf696622bbc3716a5c0623b5d9f8e23c4eef71f91ce59)
(pk 9 22 0x8662cf2939d3e444e1472ca6eb0a7cb5243acf142ecb313500ed20a2739c4d3faa2d594bb2636e47142ec2fd493755f4cf539fc0b6574705b493f0486f6f2cf6d09e4d692746590e7ce021649d8f80dca175e36ecf16045bc7392e8a444dda57aa8f0936c214b45e2766e03d79ce792d7d55a48ab5e81c7cc3ed39d5399f3135e44574ff1f5c249fd3e753a72628b26b7d59e8f1ef0366739893c4e80d04e1c1ed75dd53994c544da9f92ec7334adeb323eddc70d0444e55b729d672c01989a8a23837e4342a278109d3e2b94faf0506a7cbb2d02d7d6c0d5ac5c3a7c94fc7103c763e17ad8fa9154e3b9deda8f053fd9b6e5db90dce717a6b446d0048d1802e42ab653e0b35b0c44f38ab295b86c40a214ea8e10d86d296c2a84eda2afa8f562e594028f1acd85eb22216527f75178da0f62e8f43671c049c5a55b45c902e393857c7d1e40fd50401bd53ec705e2735535198033e00c7ab6e55f457239c4c7d78ad8a1b7e2b6e3dfa5acdf50dc46046d5195b42c8e56f5e2d47a6d0401bf21647353d8024e25afdd4377d48e034151b5ec72b61a3aef)))))
(br 176
(br 120
(pk 8 33 0x8f14e8fc4c3adf0182e5ae387ed6590eb3c1749b8e035981b6f91dc495ae15ba2b07659ee31fdf4b298204f867f29159eebad75f4cf368988349e7729b541ec69a49205683c172da7da0cf69b278b72b179dcdf5211e30dcbfc211eb98cab5495c704fd79fc1f8b83b78b7c95c74365b4e74196e25c7d1e21633f114796d3d8bc377d58daae3a4bdc51e12d27a5a5c8e0befe3c7d9a239353c8928bdae6b8bf7cb767099674d9dee3a396e5a91928a8ad8ca4e3eb8bd0db13c41b84f7c9e0f1f4dbb45366fcb1788d1b5536093924ee9ac60f0e28a98b134a586cd4659ad4792f02d70f797262f6d9f62317ecf4be1c103d298ee8a9f)
(br 96
(br 154
(pk 7 24 0x14a2bf39db28ac1a6282dba3780c424f1992b55358c0fd14b158cc9576d941ad5414d632a14b3976d7a053584b40e97279ac8ade4e151fe78812a032ed061ebf5562b0396911df198f3daab7f224a2e62c977e93c56cf299f)
(br 184
(pk 7 15 0x27ca4bc84978e1f25b3bea82258ae67f172afd30428b1b94fefb3cce5e96a355805aebce0b3ed5bd444c5eacc5fce3ebf679ccea5fc07f852c2cc793ef8477a9c6d0dbc53e00bfa9985e447ed17f8b2ac938c5e222f46cbb462d22ab3f0563212ad85c999c912a14c3e4f0d0ee4605232c92d75488db93f6a8ac5efe26510b16248ae67fbb)
(pk 9 24 0x132157f6dc73e70b2b489c6c7e1db0a3b6ddad263d860a44b378a598c1ab42b848103cfbaad8cfcfe1cc787c3b1df467d6e9ccdd7a1b054b98e2a96255ea62a34768b634175531c543b7b2cc1dc78d6a378b3ccec6c2d51651e6286d04f65e0abfb1bc495f517cf4408ae76cf3968a44069601913f00f9799f5e1fc5db6307e8951c9feb9af0af62d1697e792c3f461b22c8a51465f051e0587c94545e3f0d1115638b87f2967ae98bd34770d97dcbd8d168f78a641494427735b5cc27e4f5d338fe897e44a8b4abf3e787f462c5f8b8c03ec2995d21686c59a2ef164f73f979464c8b1d88b1c789e7f0dd781fefc5275051e25e55673743ff2542a7e0a464bb1dbeec1425159fe7612fcc701e2e79e1b4f5e29b478fc54c7ccf87e479522232e9a993baeb3d3e62673fb963df)))
(br 192
(br 154
(pk 6 24 0x4b86f272a6fab861d29c34067709e795959a7d063313792b7ed849e524d493fbf4d647038ab18ad2e6726a793ade713106e61e199cee2705d1)
(pk 9 29 0xdf2fb98e14ad272ff94cec7af6bc9dc37e53630196e8f0ae6682cd91e5f9caa51faf7ff5a5beeefdb42a47d42239e23ae3debd6268ce8d284faa7217ce3944f9760b3ed8bebd06df22d7ad84fa2eacde99689c575a668a88feb0b44f8f108aebc31f5e8b3d690e78ff16bd622fe7511df79c8fcdc6bd174c5246ac5b36bac6e4fc97518a4f298287b542752cd0d21d052301b5dcadf1998e2a3e8bb9e834594e1e9ac5791f813abf2ce11f52e7bbaca6ec3a77169c56706d75d15b9476c3e82ed8947d36c53bbe5682cd83ecd0b902dec2d3f443f0531f45aed5938452e4282e7b22b73bb0522b5fb39330ff5dedad62a057274e68ff18291ba1efb69879e36c514fcf9c63d87d545d052362edf151f8833f45ca1f792e9779f3934cf6c173d8a51e3ba3d12685c23c69b6792aeb55e7639b7577a8c7392c9dd8a0b3cf2829f434678ac460b59afdae4e9b2cf6cd7baab09d116aeacc4e539115e45a299ce27cbc7b9679c42ba26be3789f96192a6186a38eefce6bf99f))
(br 60
(br 216
(pk 8 26 0xf66bfc41a7558622c7258fe2f9c390be711bdb5ed619e7016c1687c0db498ef4c7e9f59463b99a2fd3d86c6d612ca2a3f4d238b853e2e2f4f8fd3d5a10f8a9b3ff9d85b5eb3942cc53d178af32df2d0f58574feab03874ee231415ac1434b34f29b94549aba0de5be4d3f3105b067e2afa8acdb687f84ce887ec7db0eeb471445df233138c3248aea925e784f22bb2a258a27d5050d110ad57eca44f041423441ef20f06aac71f39ee72a64f1152638549d9c4970c1e7729b3c9e3d568ee2a4eab4f8fbbcee4fc96cf0a492731c8f3f3abf78e4c82ba967ba7623fa4f10b6e2b256a8cd8c52824e534d0698cc79fc9ccf89656923f67929ee3acd6fabf662525738f1c4da7ac4ee4f20c515c92711fa23b83d2b9fc9bfd13f20d47)
(pk 8 29 0xbacf189385110a71c7b97c88ef9bec4e54d1c629245c818894b5e7394dc8bdb73f0505621193837e382c911cfcc3af07f851fa82fe428687ee452e51317d95b7636bae83c29c7222624a336225e7215775441448ce435765322e137ea6406739fb943a9b03b8e4a0749649dee3a22b119629336bb54c5758d9e5d140326f192cff904c286ad19e7ce3b0a7a7723b939ba230e7e529c4c42cd))
(br 48
(br 216
(br 213
(pk 8 27 0x7f0a11a2b33a7777b65375588f1de9888553a738c4e0ae48b879e737d36ed29b65e0a3ba2e3a5d182fdb8f00ed0dedd97976d52ea394d1ec6e38cfc4db70ce3d18fdc94de98358c7dd7d17a3feb088ffbb6bc8e74cb51e7b519d3b8e8edcaba9642f0b1fd8e1cfc8538e4ef4daf167af2ca83363dc794b5eb311fdea14a2293f2988d3575b6156355f26d911397ef90dcf8df52530bbdf3f25b95a33912d5d9738ebe8ff091e148918fe143444a5c8a8fe2c140de71974289de98466d2f059f93)
(br 193
(pk 7 18 0x119be4cf8262234d5a4167d466392f7c49a6b1dc35f98855c799412717897c88e88ffaa11ad26c8a0ad286c5588bce66a7eace42a698b7c5e15278f39258a2761150a3c5e237b2afaa2cb58c3ae5349be2894cf6d9575c8507a1b5d84daa15224651979e299829f42c15c91e4e9a234a41188a440d9777cfe23db)
(pk 9 32 0xe1852fa2ee3e7e4d564dcc9263a7f0a6c6974d8351dc75a2edf50d2595567f0dc3ae3a66fd692eedc5f63ceaf4d696ddb0b3f9654cb8f663c6d668f4cb0b776e39fca4b78adbebc42e8ce516dbb559578c4662712783ca546144e42decc5c3b05f12ac2ed85bc76788c94e2620ef7cdf6384647cb3fa272739eeed26fac1d91733c529519469b270aa26bdb702d7dd565e2d0ddb2ec547e1b81b390ae99c8d259a7988fe960d1fe108d107a088edd8161fba2267f37d39230d8bb16ede1623691163821e1d184e4ba23a784db6263dea4b265668e727eab2af19b785a1b4d5a4c751cd8ba29113aacbc45c8513b6edb399a2dc613eca395ae716a1fe190faec545dacc8c5ac4472ff8f04e4340b35165d835565f8b88e9b05db21b6bcda2ac2cc78f0468889fb94d5ddf059f25cb763224b147f0d16a9a7c130a44a7c9aa5f26a7)))
(pk 9 30 0x12f9670cfca54b9cdd0269bc9dd062b4b87ad74dc119fcb7cbc15e4fc2f8b3971d16ab038eb3bb3dfc46d53883c9ec262a329126ce634b8dc2b2d85aaa311a6984b4fc3371fc462f64e390d259f034cfba4a28a41de392ae8848e13cb8a5692dffaac5ee45d9507bf5443ffec44c7f9153d92c594c5e06a16b79d4237da32fb0d9cd59c908e42eda2ccc442f89c711728e16c31d4e6ad85b1f295bc662f673931236bacf586147f8c1f9ea524a8f5d2b2e571c8b44f645f26d97814f5b0c9767e188b1bc4f6e77ce386e3196d51788c2828682e78fd74b347ea72148b94470d6ba59b6e3dd1b48b38a539cf0fc3f45aecf73be14a2144e290f38f16b3679ec9b5373c35a1ea4a167c3ff212f212f304c5aa6d87acc6d4b0f4ff9e073893ca5e2271d573c517792d2e8a0dc9ce4fc1a62f1612fb1e41efa3815cbf9cefa7c85d8639db29852529038fd1b12a9aeb6d052eb309e7a7c46963f03a2cb7316a8da0f58647613893de2bd4a58e71cacd359))
(br 66
(pk 7 27 0x53dfc9a3c4e906e7313b96571cfc3ba23f2367907f482562205d765948f2c4528bdaa0f298cd8d3403f5ea442d1dc9b18ac0e15a3b862f08bbfb1cb929c718a3b18bca9bee9c22d631e5b1af5476e18bcda4e23dd4f835e7)
(pk 9 27 0x1563988528a6b19f966d7ad18f9e18f85aa823f119653105efc4528458f748b1d2d048e8b33aeb5e81bde21051f145deac7c706846adc851f7992acc77b2fa463c479e8444f27be97d0f7253156345a06f3fc996f04289698e788b92a5be4929ad562679e3afb81c8e8f2b96f733e67f0ce5fa17ce08e3e7253750583159742e3116395c442918348e31f4dc737475478e237dc1b70efbce62fc33fed863e8951173c738f7d2fb3e2ad12ca937eb1b1c22e1cbee317b1da4cbee3edb98f95c71836fa2cff2446fb81c2bc3390be7359291d5938ec671c53850d9e3af2da8f5eae19397a92dd6d8bf7f143f2387a1b49bb62aace9cb698e571882dd27a4e63b7c8ce5af9f097905a464715412ad3c7fbee390b63419385b11fccfae9d64ccc2164619a7a6d7a67f6798a689bc82d894da291db08c155bce1c8dbd378c7785a0cf65b58b9fdaa1fac0b273e350ebcee2d49df436869c90629126955d0ae356427ab202ce44a4fbe5f876ab2f)))))))
(br 162
(pk 7 33 0xa1d00d36730ebebe47ee3974943f1bfc8094a6e59fc0df90d10b0eb9c00580f2f38618dfe4022f5bde73fb4dc1bc8751623219483ca6c67b179ccfbfa89755d661f03bcacd027bd7f59caf44bddb09c49e5afdbc4ea4b01f5459300bcb1529ad2fadaa71295990c37079d44b8f14967d39415b8956a6cdfc2735d933d8d535aea701efce5de99)
(br 184
(br 182
(pk 8 31 0x9c4a5ddb6e7ba6d3b7d4bd3b9cd062a19cb3399b88f08745b74813b51d1112b05e8eb93ca60f630b61640fa7faeb58c977e0f3d827f540a09ae3d96503c72ec07fd49e22ed1d4e983d848ad0cc040f1d249b2a64594f45666d75ea9727bd85a7fd6a0f299ee134b1f8ab844ea3d36440e7f0cddd6d05387ea44692d4961ee38771984bf5b576464e22861cd68f6bb0470c5b1596770ef8d04045d805fc4fc841bf45f5118e7ae3d4a60f6338e44261d612fa2391bf07976224f2f37a6db57e6b22535a5a9c707c646618327148a569fa88b43c44044719cb88f8e5932968225a2591ea06e8aec41a294f71593c552983d8dc44a9774614446fc02525d9da4f10514a2b4b0e9dca60f6346cc287fb)
(br 194
(pk 6 19 0x165cd0444fca6c616c735d71f92515a05fd9ec24f389dae18bc3a1a09809ca19c8afaa0ea91183c251548f928ec4bc314f162d7f3868eab0d15db75185a5741230af745)
(br 224
(pk 8 28 0x5f88de23d4bb5d1f9fc94bb2c96b49e53636a83c14928bc06ad92eace743ee3b54f6a35abd5f533ebb9401722813d62758b9cfaff52fb1e2123f1aac3b5cb7e87c5eb4c65a024a4603d6910eb54177f1c3179cebd54687d02e5d771d6934fe99f5256dd764e408fe0227e45e449c2a959e2656a979c5aea46c42711987ad1cee86f0d209f650360b8f539cf77e71c1ea76dd8d53d7e9b6e96432eceda2bc1102d721adee1f21a25efc6782cf2ec94820ec1bc4bb1196e675fea8e996d9af5354ae06dd6dc6723876597ec5d070924b4959edbafd050c5)
(pk 9 24 0x9862525c3b2cb20f678bce2524f11b5c676127106fc4e9613c5a26120a589d101aeb55ae16c1ac6ed137c929545faeb657b53d0ea2c95aadb82e5961143bcb177b5b706813e574cfae2f3893c1ed94a53676bc406235f8957ecdc1e9b630e8fc83ae4e11f5c468b4b256dc977453d44f724f45076e91390a27399e82b90d960eb1713827235d4492a75fea0e84c154d7bf4b74c945682254f08f092c9e8e4b5fb58f6f1db76117b384689392caeba7306826017e894ad9e479035aed7ae81b3db662b84c46c22ad3906b5435ea976068751e5dab6a76f58d84ee9715c536e78d90e09ccdba2264bce72712b923c712b90a431f834e6262208b5ec2b6647a9054e2dfa85baace611d273571ae8e6d5e486144b81d8c504d17c86eb863e46d15d9bb54e2eeced7eceaf11312afa69d046bab2735d126c16f9ba4172287bbfb90d074572f5fd85b06804ed0b1f2fd3))))
(br 166
(pk 7 16 0x72f3f297e19ecc7393dbaab6e1bcd39c5ca70eb6ced5991c4f5d4d268ca947125d56799e4b2e24ae84ecc135d07a569c79d1ceaf628cf1453ca29ffa5cf7af6c34875aebea0db731c56df75b65329daa2327b6e7131293b56f59875e3c7)
(br 182
(pk 7 21 0x146436bb6ee39da8929c70fe4ad3da7a3d9528e3cd60f523a61ea7770d1eb69ec5da6b1950cb7e466b89e468e0ac4fb39b0623b8e8961afc4c768ed4f3d8dc22ed633d99cb426bf47ad41e71dae674799437622fc8d293821a2e7b62dba2e81f1af51f9b6e6e189f9)
(pk 9 33 0x2fc2f59e334f1d53978b1bce6b34e730552059a0e0766b19acd393d84559b83c06f4c9c27d508fc33f328458edbbea2f70c46fbaf1346af3e0b7a687ded3dd5b6bd61bb423b2265753b5e73d87ea6e0239b90a273b427fdb56cc70c57244eddb8f15b3c45055d8697d59e3f8f0dd6605f5c069b39b0b6e4789d1230d3829b7843496ecd389cb5b72f5d578ac3fae3c371a7789f8056f1345bf167857d076276dd618e7c32d87c148cf78f84dcd03674c175866b08eda789cb5e239e112b136d1db72495113f02cd7693447aa4d5bb391385b38f11da75bc3a9a4f659185344ec670d34ab3c2cd982bb43ff18f135b71e2339aacfe5bb0126b4ebf4d2b79ec4c051948b91183a4e625a963c29150de73bc63c46eb2d94f60329df51a99c34accb705c6b2e495364e13a213b123dcc8fdbab6430522e55bc2d5bf1462b956c8653989cd66bf130dc5fb9613162f355b21acc886e72e603db7797f690577d623519eced3b98bc566d714db2b34eab0a778beb1549ce3f4d91e0239a2b4dd)))))))))
(br 236
(br 176
(br 134
(br 162
(pk 7 20 0x5bade1dda462fa88f0c080493739c9888bd99762c9ee756dce9d265b5be49ec2c7d9e2325312da3ee9d87f7d17c78e5ced72b6596718c0b4362dd798d1e626bad5ea40c0b09a5a1b9b17d567c429b12ecb41fad7167a68548cfaebb914c1eab389da945a9b9611d3cc4ed33b1a5b97392c3fbeb91192ebf17)
(pk 9 37 0xe772c69d8bcb6c0a6c0e25fd3152da6390b4ecbe7e2b63eacc7b05a6938d8d64d3a1b40b5a423310d3560798568815a20d4e6b11ff919e763e594a937919e47039db02945de0b2fad54f39fab676aeb31d30c0d81d9e5dacc966850988757a80faeb0f3ce4687d461a4e7008fac7cea1d827979899d5b1f48e9b89b98e5abd58fda4626b91d5e2e156ac9ee627534f7aa3c564bf6c1344c5d84c5dc49e9b224d63611196d5bc6667d76dd84f5e13fce2b35f19e7626731d3b23cfa236189f7588cb6aacd5582cadafba5d06c7c858b23f08b93be72da1a4d39ce1db6edb6011998f5e0983ba71af027680f812304f5fca18da4484f238aced6794c462ae49463578b84c884a05b6ece9dcb044b92b97ea699daf1e5f4d8484f11a5dfa01ad81b250972cf38afc34976c1669c7dd36b4afb7a916bee8636626a9e6cadba75d7284b6ec272cc218ef56bdf4fc899d5b4b5a7c4962f93))
(br 120
(pk 8 40 0x88acb09d72bfad41d2140bf57e545fa2a7006e8bd16972d116b2bcbd04ee17111cf14f2cfcf707e8c156c13d71111814f4f6932fa5a08748c4444a97a234a4f6ca0d313bb1b54a69a0f0c48c49e196bf18a512ad12c918e311c566821d7b191de27e78c08b5378e29119edae961fe3ef13bd5b038ac54b738f34c28e9b22fe71cc4a7222f63824e4b25c12dcd6a34d2b70267a588f8b8683b8496bf6207dd36d696bc1a9eb5cf72f09d2895f60355b2dc4e8433dab41a5d045f5d2dd3d4be79af5d7f6b9281a2fedc0f766107529e9cb3b8c7ce1d8a9f)
(br 96
(br 154
(pk 7 26 0x39739ca2521dba539bd62b0cde87674daa3f9f8b5ff1f1081c557aa0afcef4b16f351d88b3b3c29462d8c94c697ce2e189172c6b5112ca4adf8ba1b58633ab03bf4c62e967ce64de22ef2f4daa5f4178acc7e538c7c89b093ca4c5afb63ce9735b099f176bcef7b)
(br 56
(pk 8 30 0x87c168c8da4c541795210b2ef14f9c43e54f3a94baeb389b471d926a3f4cab5f75f22834b3ecee70e3f4935bc4ef79d1bd4934aa3b1c952123697bd45d057b4bab1fa3b1f7c656d8b9de8ede980fb8d894922cf90fb6c87e4d74e407c55e9a3cc6f52364a3f35a5c7dcef3a82f9ccc14944e45770b17a7d89e9772bacb2baabd34a7b9c9f57a9c38ef0ff6d1b00f95631585b24db6b696e63a48cd762c14e76c899f1d934eadb5219a5f18a3bd669269507629227e25c52328cbc46ad3f023122f394e245215aa10b9227e11d7dd6629a72176c159c4448ac622ff22945b6754d2a4d2f7f)
(pk 8 30 0x1128ed20af6679ecc22fc5224b56a4c65e67bc4ef4f28cfc11e5943f61f9c7f024f502f389204e9e2ca73f036db8ad7a96e5da098a6c3f45665f11b553e6bd5bb0c13e28118bd9deb4bf87686c53b923266a8fdd415ced893e747a051629779d4c41e8211524640b929db19e1b0bdb6814d4f17d0db5d066dcba5e311724f4907b1f109dd0dbcedb6331cfc62444853e7733e2dc89c8251079f9cb1d84130d9ed56756dbfe2e312ec7f45a279c88bd9c463b2fc3b02c64091112f205ecbb6b88c0edbbc5af007d13f1219c4c11d3eaae91e5f6aaef2725f9f27c8c993d47b5e69ced95)))
(br 192
(br 154
(pk 7 32 0x75cf3f9b6d1f83b23849c95a2c55f50eacc34e457c6633fbd87bf2ee539c89854a706f11ca5c5c9777b098948c4cec5d34ef39de27b04a6d4e4e0fd695f6f3893c29c54254b944679f)
(br 104
(pk 7 20 0x13451296e7e4ddb18894f969ba250abbc91054d0957d5b31274f93e17909d1246f512e4e0dc52d40b25729196acc3f4a9b2f989761d4f08e6afc1dc639f5dc9ccfb6d74e23ba31e0a1d05770d)
(pk 9 35 0x250de4d606d47b6bd5e28f389493c4e1d66fcbe0ddb3b9adae28b315f6c34a6ec7a8fa6756c597d5e2bd42cc781b2fb5d7faa0b844bb91794c7b3c1a816716315de2b49f9f52d7a6214db55e2b4850ec4d3dd840da2dae524f19bd340b298fc976d88e43426bf0383df5389489caf27b0a698953d80b7f9e06d668b279297e1e593debdb40b298a9dde9ad27139c3a0697f9729cea9c9f82b1789eee97e469f1d54ae14f69bf0d26d8379250762fc50d6836dc0d94d560772df8958cfe53b09893934af9c31c529a5c54e7ba077cb54b20a52e283c949e5355b5e68695ea2ae51293d188f72b4fc167cb4a1bc94e760b3c6c02dffc0d83b4f9863d465bb7d41a1a7d3b0c2b25389488c1e4f2d31036274a709d0af5274f36d772924a7f03a5c469a4e24068a9a1fa6938a88b63bcef4f94fe2e2e9ac8b9692ad207610793ca611f34ae7d96b370365f2983d95426223527bd6eef6cee2ae50d29f26f22777842026ea4e283a30915cdb8b3bcce58785b5d751)))
(br 60
(br 216
(pk 9 30 0x15491c5277923f71c4744269f72b9fdc767f215cd527532e89c4617182352239765a882b2d34efc88a788ee54ce7188b974e238598e41bdcbf8464772e3846e64d8bb3ce3e71a445c5bf6d2d9f85978ce275e293632d2ef2cf3891123ff76bf4b7ec7ef16bd8baea1b0b6755bdcaab0fd6a2e74ebe8bc665db18ae2e8ac70c3045f92bd7eeda0c31fbc58b8bc9e232d3120c59f02e79ac0e7bbf525c33ff05968309298a8672a4727728fdc70aa227cf9b6570ac88bf3e7f0a27e48467a22f8a0b34c444fd3ee4a633b92a738c2336c5311fa7d3454ae2238b9159e27150af8ce54d1c7b0acb138a514f94f8f04498a0bfa0b2ce25317a0ca5ca3f6bc293f273099ca8c44b90f1fbcbc4e76c5e8ed8bb3c4df0c7e96c7c4207299388e281d170b390b3e01f909a490b35bce9f62e270ab4158e2ef22452c4834ff1c8f710ae893e8f22db72a7a5)
(pk 9 29 0x29f8e128a79f971f6ce49d1f705b49cf2bd335521f0ec527bd7911cdd6131d8132ec9455ed691f7776c7d8de9beadb77b0b39638c6dbabad9c36bab7b762d3b649e3a3831ccd85c3e15471f738dbea12e3bd313abec99c756fc46d92e4cbd8f9d4c7fce63b0b07644dc4917291e7a71cfa8b3e3118891df92938b3c281d96888b9e3bf9ae72269a72a692829f39d53dc93c27111ae9498866ba22e8e29cb94e6acf70abee7fd50885e160ab4aedf45a7e0a88141ef2bea3ae9ec1b8f9c8fde49659ace2622b29119eec7393d9284c3d4f9c4c5ae523adfb7d56978b17e395c44462296faa9158349e4ad5199c4a6c60f4d17a8cf7e6be1f527f159103a6c9e4ae38d794ef6e386e54922471ef54bc68f0e70dd367b2ec424bd5505619de5e1f848ac9938897f24ae4ddd29ded7eb334e1b8aac34364b136a8fceda3cf5b0d2ec45fc7b8f482c9b43f26558cf6cdb67ab7e98bcba961513bd42a93417592ecfe2791c34714f8b9147b6d89b609dbf2b83c63da4e1c180d62e576d906fa35bf8851cbafb2d26b23a533e5813adc98a5eb))
(br 48
(br 216
(pk 9 26 0x3ec5ad95b2726b8fc8a7710be28be2d5e2e620b1e0a4e823165c1db94ac8fc54944ee395688889074c757c80e45cc5dea14f7a8efca98a315de7e9597ffa30fe1f01f3a97dc3b4366752473bde20a45c414340762928fc3abd4555b23af1111a3e51982bcbc9e2e54c5de449ca3dec4b5f9d47e1d43e74cef56ef50522e5fa755f23c8cf6595b686cc424b41b8bf0c78c997d4369301f14edc7aac2a1a0ac5f5e2d120a9b444d8418b47375e5650da085b472677946c4d7b18cef558603ed515118485434c2dd54e3bc3b2f126962a1b0d29b1f8a9291e29a4d61b5e7df9027cb1f1de33e11e48ec2344b74599c42e56db1f0c51cccc73a88f1c533ac1f2e4ba79c77117d2d59a4c660f09f872e7155fe87e4548884e8b9e6783b729cf1dde225e0971dc9ca272ef06952b6337b7f)
(pk 9 28 0x2b671c2fe4c756d69c5cc5e8c7ab0ae9c8e3f2f8da1b72ab68223315a5f5c5de9836ace75e724b3e1456f92fa29d64ce50be206855c72f79db1c7dbb44e38db9763fcb17225e98e1e81dbd315d15fed56db4fa3873fb70d1eb623e225f97b390a1e81d8556664ba78288f2e1ae85b72bbb06b6cb69ec6716221548c5b65e22173c73c713948cd0d976f156d9eef39048851078a6b6732e22c4e43534abf816fd545db1199ce448468b0b057918f93bb176c7e86ce44a2ce403e567aabf65ec2c63470f8558ab48aca3b6fda05edd8fdf771e0a4587dd38290f85220a8e29f2838bb6ed76fa62e86dd406a8cbdde239c3a309e531731f2d723c719e2cf8a362e291f111188374448f5179fb77623d5888963faf35e1a7d5fbad8a6ea11f5e3f09333ea2399bbc4722e6d22dc97e428acd1650fdc71db52fc8fbbbb16ec705522f15729c7c7cd951b3553161c5c3ff138f74779ea0a5b76c2a66120d3dc5bf9acaf5))
(br 36
(br 216
(br 102
(pk 7 24 0x4d7515459fc8bb5e53700b01f2b23e8cdc303ff635b17061869026fb0d9c6d3e778563c67df67a0167dc15859362488fa45fbb2de75151982c99858ae5da2d358ff60c3111a56e1eddb476dd94283c3a0c341bd36099a11848d2090d9222165c268a1244164efadb5bcefa317d445b1ee6d82c9f76616664546e19476f43e15c5b7ed28bd5fc13af4f8351eb787672456d)
(pk 9 29 0x14a5749e965d87f8c3f82b0c13a3dcf0ae54930a46ada4d8dcf9c57238759583454973673759e713178b0b08f47934b47f619c52277bc53d62e3f43e0b85b1f86c4144459fc98a7ac624c7dc856259e62714f45778b18784726f20d479acae86c25ca525b48ff3857bd5859ede2942b86aa395cfe522327a4727fd99d7d397b31436f1616c6a61debe9ad165f06a3bce7226711196989c9296dbd85bc50d9498b8b3e16f9725e48a05c6928b93c15481e8b047efd83f4d98bf938c4497d532f51a4545295ca3eb1c3fade31f198fa39593bb86071f7e7142d8496d7287dd129b9db044bd4bd41d4edb98e97061a6ec3b7d2d06b5e0ed02f170af2609cf82bacd7aa4f92263bc5286dd1c5c524566716ab6ea7491ea274a686dfc2bbdb6f8e2fa7b78ab6ac924f152973bc54f69b7f1fc48ffcae93d622395ce78e738c4df33e15c4bb63587a714770d3e7f14ccbd4c4888890788ad45b093cfda99288dbce18a33a3))
(br 232
(pk 0 0 0x0)
(br 240
(pk 8 26 0x15ced98e9f16a1b0926c1a7224ea5e436b6d16fec9fc38b92d11b769c167ff2ca3d4e7436db8f205ad286c1b5b3862b25e74ec2cb291cc779d7d40b069ef6ecfd815ccf84a4b1bea1f526e9f5a2d7b27c24bc436e4897b1f56cc703e1f91dca49ed5b0dd47847d45721b8b96f777b60a6622ef6ddebc2f6d84b173bc128f881ea2fda7c8be4a7c719d0f9e73307a3cc447ca7ec549bc5c9b59a7692e62f5e86ca63f7af3d4fa9987e33db02b9479abe1fe0b18f9e7ff39ee8c70166219b9e50572bebf61a40b7ed5919ec5f5e0166aa625641a5e1263e22d111e717e38151cd62367b1745ae84b8e0d7b7f)
(pk 9 32 0x15298f7e4a57d6308fc99847241a016e53dc98291069ecfff26e833239c5160d6beb7c335e1d9dde7b1735e94394cf5e9f77887e4ede0b3d24c7ff7f5a5d83cc51377d5358fb17296bdcabebd36306a7a9f3f1e75d95b7f23a7af4c93c70d86bd1314d9de1ff9dfd137729d4d4271b7a6beb1f0acd0699d0db183b4f4f7b762e8a470b39397f7891124d62e468c119b2bc54b72797c95850f87a275f4450fafa670dc56cf4bf23ade9a6bc71739c6536dd96f7b49f1c43e291db13fc926c24e317e78e7374e67a5f7c5b656494c5467b6380d3b97d933a8a624a07b5b08fc54a6158563e3f0dd2e837b195b8edca753380daddd07bb7c9c834b52584e24a2349b948759316de495bd2d106682cf14eb0d693158b8eb230d98d74c52662e94d652d71d6f12b233e392e25f9c6db8a9c959c83b94e56e72ce7295aa5e9c9c95b6cce837cecbb84e54c1e921e9c4d662527b8eb11b1cae19afa9f3177a6494f44afbb6ecc65719889504e161f8ae0d93059fd79af1515decbe9c9112975a53ebee3387c4dbe8c44d1866148ed81f8eed96549835c307687d46f162e9f5bd2985917536c8a8d7d12e16ef2f))))
(br 52
(pk 7 28 0x52fd9c39ad849e03edb113f6fde78e5bfce72167c6df1d0d8aef4cd6beee5564148e1624f28e72441c245afe33c933e29ac16ac1708fc974a7f2993c24ffc55c772bf6c73f623deae393885ed94ec2cb48d9ad84ae62f4d2dfb3bd169a3e9fd25e29f6bd560167b076c5c257d2f)
(br 76
(pk 8 25 0x557e07d6c0ed5b5fa0863bf8a7578ba398bc788f3e1599ea50d503e7b6bbd1cea16cb695c2bdd12afc552c1a70ec63f5d86c4d8a522a4a532b247c415edca7ef8e1d4ae9fb7813bfb07b6efef171c1a7b43eba53b9120859d413710b1cacaf53ed06f38a15d13fed8e51cc5e3dca5b5e286c2516db3df0c267adb00b60b5fa492ae8acdea77a3c85bf65b4c756daf1867a7b0ecdb74ec600f15ac07c2deda7aad94c547ee4ae259f71cdbab33)
(pk 9 31 0x21fe19d58bb95037b3da6edbb6d8ae2b286cd4277bc45edb1116c335b4ea05bb795c70f8b96fe185645595af39e507612e5714759f6162e56416496d198fa493adf4a607454a4f43e7fe3f1572b1c505b1afc957ab864ea6e70d3e8e18e4e0564989c4f69eb1c14aee55bcfe9309d6de7a9b9d4b6afb85b0cf862fab05fc9fdc30b64f22831218ea71d3b3d2e4a9f7ea0c4e7fe5e2478e3ce317d793f0d85aacef67a2c5763159d4c771ff653f393c0d2f46f2ca9a72444e24f380b6345afaba6b34eafbb5e1cc18af86f4c2dafa07cef2da333a81ad7a7af156cef5f74f87601f74e0ae4a62aba271593c9f74e8e36d1eac1b61b267dc837dcea571c95ca70931389493c4e77bc48f1c15c57cb19102987c0ff0c9cb69277d05b7798eadc73a897c8ac2d9688cc4e22f29639f78fec470b0295c151d7d6dd94daf7ec2455c713b1d0b))))))))))
(br 134
(br 184
(pk 9 30 0x9e233d6f3cf81e6ad7218f39ab5e33f7a8d6f085f552f319ab3eea31d30cd575cf2de759900e557df103ce9e5c2f4ba531bb4e1a8de72844fe3e4f144829f3ba5867e2ab530f5bde753df3e7722e20bd65dea9dd7ee4892f3d664b2a5589a619eb6dc0f69cdb73ade6a816124dbd32da6393ed55f8a735388bd0223094f453cdba727a00ba734e231d3543ee46abdb2cb5c944d965d411a6d2d84f5a06d235d3d063538a5cb69140aea584c2f76a61adf3227dd3afbef1e9c8581daedb016f798e01f156c5b112083c5b29a5d74465acf1ddef078548c865fc60b696d77bc897d1e234f0a80f4f991314e2d973e4d95bc24b4f1184a3c476c9646097fb786f02da5d3d283b6deab5f45b2b05530de71dd0b47ae98ebea8c892964b2bda33bee4b9f6c67a75190b3b52e9f39d4e4ba8f6ec70f024ba5fa6594f74cab64bdbcc714eb69467db5098ccc16d4c9f07bde9425cf339dc4b2e7d9ce7694239edf899e63aeb216ab4f92915eab22ea0a6467aab535a0c55669db86dbafc567bd2a5b0a5cee45c84dfa2af19192ceeede5)
(br 171
(pk 5 13 0x18b9aa5318f39a6c3dca2a1aea84c46965ea74d0cb3ba99)
(br 208
(pk 8 28 0x168b2faaccb72563d562e1ba05ca9715b6e9d8d4941e2a0fd0d2d83c8e4b6703b6e2b03d2af86aa78ae7ddc67ad4f7099c5028737c44635d7d88bc88465f0753f08b4472f4465dbeab7af903345fc22fba775572a8c7d11f1f3ce2642ce596328d6b6278080d254217109e1078d566970e21e7ee4234467d516e7b95466140958e294c7ef14c7bd4caa92a33de1e9f6674f96d3dd594ec858c4890b33cb8be0f4bb0e335c8c754a3bf9cf7b1f6a88cb22d36e592f35c94053e3cd51aefa17eb9c94e586be26a879af8c63024b9a240b6d71957ddd558d8b959142c2c552f5a5323516dbc66c7de3b6ab)
(pk 8 26 0x1cc56ba5dad98bd8629c4c3a21cd13c3b119aaf11c5aaea234f6336f618adda495e987568d67ded098e719da536793c9f77bda45e375b79e621fa7b9222a43616a97e4678899c3db0e9647529c13c21d83ae2f1e534a3d5665f39cb4eab90773e31c24311b6dedd71c459038e238e1725f21e30a9aace68d54d728a91632cad226040480debad226b93ca7ba4ffbe04e61335560b99117a73111b86cdce73184631d53ea3d42db6f5f0986d21a893c5ae9f4f27c2574be1311a6a518b0cc984898886a77f037a84448555f81627b189be244373a6c21d119d47ed70762d3dee18a9df5d8c3fd5169892b9159a4198fde2b312c9aa246ae1238f8107fe3693c56999329e221e3c7c74ef162e0ed32bf0126e580198697af))))
(br 152
(pk 9 32 0x3555e7729c78af4f22d286a3afaa08aa64bb96921f842b5f52dcceb303cd12b557ca376863971e837e2d2325caa4d0fd7e0588f4a8162a97d8daa4b2b362f9363df54da7ab381270bf532c2a91a26215f1e9a1bbea5991f5b07a0524ed7551194f7e2ab54bee5ecf1739e396ac124966b417d5eb56a3d45f976dcfc53aa4bb5a3b356b62789a8c0ed6e5846b74d94e25d8e5c799cee2911a8d2d1f0411a923e58aa5375915a084cee67bf209518d16b491afcea0129dec9ccdc46833a89d111719318d26996bc867b40f2739f1aa055d581b0c939f12c109f67b0d8c4c932f9271f0d803f267b9863daca49ebc4fc09ecbd64ca0426f69dec5c819e9eb35e86cd67913de5af3a96543677b174cc0b0869f09874a7078bc4652714193e4cd65f4b62e9a77a7b7d18f92c8c7f9ad97dbf02cc0ab7c875244665459daf159868117392ab69b33884557eace58fdab260f29b1a093cf69f06dd)
(br 184
(br 224
(br 137
(pk 8 24 0x61d582dba048246350368f20cb8570f03d29ce2708c1ec2d62d23c8d853253838b446476125d711e1a9e6a9af5a73b6e9730ebd982763a0acca7728f61295f0368113a1b99c3582c01be3ce72faf51ea5db651a874638fbf79ceb9e0afaa739767559b6ec2d723afc94be8617f3d1602a3104937e53b5cae61b30aea42caf97607a500b6e35ba39c73f2073dc34949741b10f5d6623410b31e0d13cb)
(pk 9 35 0x46a51111d6dc455e2a3bb984115527361459e211483acd2f2c4144ae25a2f71c74446731091caf750ea8805747a9cdae8f11afd022ba535d2cac1552864f6329b541e149f8973f3f91cee5345a0c57ab6f17d4e766e5340b51b6e9e8ffeba9411aea7557eb65270eb300a489d6dcaf4f5fae39a73d9adaa0f1086e4b6a25dd307090af5f17c8c41bd49cfaed541ad4f703adc23252092bb5dd84b5e57a7a83079589eea9dde70789d671ddd6c25e2750099c3f2753c5227ad598759bad52e1216c1ed7a9c3debe108d12b62dd7518d4671247255f81b5ea832c5f91b5caf6dd052ce196402d58f27318debfcb1557a97a8080304964eb7b87c84bbff282520ed83d745acdaa3b6d25d97ed72bc8c37519aa4f8249291193d16b3164bb4186f6a11b18387ed51ea578aa8d3d29f3728cac278fa8e8b4a79e584ea7ad7121294af8a4fd6e2fc8c0ed58f271079258e9cd1ebe9d4a4ae710fcd62eb8f9635a5950274fd6bb42392e4e4ead53b529cadce5cc8d97e978c861e25f25a76b5de22b2794b1a06efec0adee29f19752f2b7a0acd8446437595f83ce24f4b3b45e521d0d))
(br 230
(br 137
(pk 7 22 0x69689d56cbb0ab049f47c190b339070bda3acb7519053e29c2098ed991fb733c9ea0a6db68f4ceaaf8b4bf2e0699f6da6c0db356cd677ba06a18737604db134b92528d5e273ab65db6e5f2b9056663c2738d55b00a8cbfae2397793ba5d362f3f94804ed1da2743cbad3a0974eda311f3c6347d513cb)
(pk 9 33 0x12d11515cbd04474429796cf6d81cbd497b5c31ee570995e7e417712d12d39c7e71d70aa5969d4a5cd020aa296560be88ee12790d8ca60f6a8be4f17d28a88b5f40135971e12ea899aa8e2dc1e9ea2c7d4d99c9e2a5384c8cd2256bf0c2f8ec92597dddf517c96386b75c4e8aba66712adca74d919902cc799cbd3278dbea69cbb3f8a73f176be4536816b8903713b72484dda14e5fd547a5d5b63238a834edc97ae1573bd39de09ca56cbd75dd6664d67766e1d15e1d6bafbd39af063389e3847d7c24e0dc2189dd0fcb57f2fae854045ae63a4109679a75bd8cef9b8ffb712ee6562d926af0c2b9fdc31fc08e79b13f297e5b68349299d32d1584de2829e9761b9cc7ec240ea8e5693986e5d8843494e04eecdcea13cf2529dc74b2783d66eb271293b43a1a11b0fec774b1b079640a567f204f94113a815986813e52ce502fe2bacca739a3c02f7039f9ba6b2967a6c1b2c74e4865f25d5392b75931af584b49eeede2759f))
(br 162
(pk 0 0 0x0)
(br 206
(pk 9 27 0x1dbae38a5209fae94a6c5a467320b5cb4255b7591dee8af1d96615fc09ae96bf2b449ec65307b54973b5ff634a973591bd5ea57cd70749517b51dca60c83130b75f1225f5cac4ae39037e0e1175f7b17c462a1e1b82757e08b55bd535cf3a913ace17d172b6ce9e08d167395ebe074188f7eb507b86b3630999c3d75c6afacd846889e5a0f0981c8a9c2a672396e107f61335a8b292399d361a474e54b710928050659384b136bb9db75fbff94d16123f3ff84bf83b9bae805246bd50b25d1382cf00f2f198c5702d94739b2593f202be7f3745de5289ef22675392b3973393f119770bacb552ce24f179483d66470e9da1a25dd1c8765d6c4ed95b64b13df9495e924a41d52f0eb56615c2fee95d68ad16497d8845ad63ea0cd79647596ef3a5c829474eccd56b92b397493abf54b249fb828e1a23accb4bf845)
(pk 7 20 0x1ca2b20c194a2431508b9a09ed770889193ca60f630081d56d248cd6c2539dc505d5494a1e824324a0c1b08a7d8bf15055b492ab6e6aabc817ae3f028eafce63f412192e9ede82b594d1de9dca2a78db8e1a4da0c7eb798c4ccdd4e355ead500827c70e8ac8633d4e2912f8bb05cf9)))))
(br 162
(pk 6 19 0xaad7d75d30869ad1cb30f0e81baa2bd8e8f1534a60aef05239da525379d369a77a515c544b93361836e9cf9043c7c8acb4bfc7393f)
(br 218
(pk 7 23 0x239abc81d2e5f24dd3284ceee5729e9ce6b31598a0ae53474148c11874b4e7bf0dc328a25d5612fd8bffb909b6e4e059a4d922df94c17085b7762ab3227372336dc118baa0ac45a03b67211925ccd39cbeb314ab1e995a4af)
(br 190
(pk 7 29 0x8fae97164a59e5a1d0792976531539b54bbc894023339d66c271279488f8e62cdd0d69e361e86e355d32dba21b58af6a83af50ef23eb3402c6a1b874b272e6b32ece71198b09493c02f1479661247a9daee39381086dd164bb1abea6b2d21bc5462bd888c4bb1c4e472bd293754fe011425e42cc91e2d99429c56d4a48ab35a532650923b5db2b5486e4e69bbf)
(br 166
(pk 8 28 0x38ee5632ebbb1729c54ba572eba97d5f0b31e9b26c4d8f8508f7499739b1975b79e5f09cc82873dc3d51edab0d1e817745eb70c06d8c4fa64925c0e94d67709c19b72be4a49e0f239c43a76ade0a72fa38bf8c1ecf7ff2931f2fa8bf5b4f5aa432d4d84d5e2facdaa9b23cd0e93d5998d7c7a95b737440bd5430cbe29bb03c4ca73871e19576699e8b6bdb31906f598bce27715ed3ae0784db3b4dd0e9668e3711d85aa348553bc18beb372779714e9b23b07a191c29ccb344e8c78f3d3d71ee0799077ce945)
(pk 8 29 0x1aa2d5a4280fbf224914fa8539d2ad2db91a64156f4caeb5f54fe2fcd2654f4266bb57d311432bc44448daee4af3f386e44e57a695bd32e611e2ab36b95e652fc5250b6c7f86014d22850f8524eeb994262b08a97e4e4dd8e814cb5b198048f1e2c8fce7bd5369e8693b80f97fcad27f9a11bd5b74dbe36eb2233134e2b94d9b83d8d345bc85d15496fc65bd40d874ee0735b94bf62b3143a8d4657286fbd75475545065d1786f10b63c053223694d2b7ed9c8460d732c40d20f109eec718c63f552ee4c61d4ddf84eedc2d3aac75c5793c1df4e691e9ad717c74fc9db6ba7109c568890e3ccb170dd691a8fce9b54ea7f6da05b0aebd34f5afe215a2ad90ce6ed)))))))))
(br 134
(br 176
(br 76
(pk 8 23 0x3172b27b9a75dbd4247762ef655b11f7419989f8c7ee494c656732c975b1ece6ee798c9e8e176f78b99ec5c8e2edecc2b6af91056c5c8ee8ecf143ca23463d8ab6bbff6383d77142e47e937ddf3945ebbe3f6dd9650dbd3092b6f601b0c610df7cf609d7b1b46669d7c3b4c8319b5313f09ce7d87f8e7c3dd5a688c7eadac3159f6c63ee0ecc5d596db0a6506453eed1578b804661301b6edb6dd8a9da7b23afbaf)
(pk 9 24 0xdb395be81629f1f85905db2b6c263bb095e136327582db703a066de992d7631b0c81d793688dfc5cbd45fb6beb5e36f8bcfac30098bfa6be308ac0e9645ae5f2ca5782fbe87daf35e87c27945eb436f4d82c025ddd03dae53b18f52ecdf15c2bae42ccb6bdec310ce5805c83dfb562f13e5c532b0cd34ce23079884950ea5ee2179f71d4f69b10b996dbce97c603b2f2b24fb18304c1e259f93222acbee8cf30a78f6c717635dbe816eacbd55922bea0c50c087b1f53c96bb1f68e9a4183d7d738c27e17e98912a19e0b0cc77c61e8bd242dbf5c928fa632a9a46ac166fa447d142561642d934bcbec2da6e8c3158a11f404724403562b23e7ef8ab81729a5be9731418faf38cc6de5f509be9f4d39c6fa79f82f19e109a5d9f36e4893588889157beadb5e46e8c2f1779de9b650eb6d5b5d1184c672663720dda99c4ed472adafbe8bb4dbd956c7cab480d844f12612a76b156d8daf319fa4cbb11805359e8338b90aa27b7739466010c4cd0b55bcead866acbd35f46224f611c987f55))
(pk 9 36 0xa677ba9919a0c56625db184c29cc93215054075d8c4f492305b71c20793a1c3b139e6c0f1239cd49a0fbe09442f43078fc95c94ced67b18a10b6a323b9400cd8fac356369856d2ac1c8ef9595f57c991783b62e0f7b4b76594d3805cc99f7bd39e9e9cdf017abc263a5c88b6f797e04616263ebe534d635d2ec09769912d7cd4135d44444edc27d5a5c54e986e036ba6cbe3512534c7c8d07be29eb986b6c672be357a73d3bc99f79ce7c2a9e9cf5d40e2c5ca6c635253e1f7cb33d3bd75aa733abd82187a6ca633df5f737ca172b17154c95e133a86e0b9d382d784fd5974bc5eb31d82daabee56c8d3d2c8ccdf126fa2732f9be26676b8acb7dabb659418687def0deef9184c4fbaab79cc62a333b8facf3aaade7f50b54f7b9bd3010239a45e85aacef59aa896412c803697b58b803b6d72ebb94ebeef803aa41732084fd330b7a61864b87d026fcf8db3eeea11015a7de4f53624f58567d423bd66aa675a4a10baf1964665f60b1a8482da2070e7225f2cce08c04f58bfef7b401db3b401285a702a2d8e6866fa984b171426123b6594b287def19f0cf7f2c988580fc6abed7476125d80aacf785d750b31c8ee537ad75b86822abd396d5f77cf6d7a04ea65))
(br 152
(pk 8 35 0x2b934494974099b85db70ead3f199287e4ab713c4c97353bca756c4a420057e2c061f8ab2c5a74cf7108cd5b1ba6c899c549c473c5f82db20f20a75a130f52393729b6bb6d2cb71539ea853af4f4bf3445cbfce67cc467f21684c066aedf20aa4f96bced5f4ca8640fd41567f22195c9f534d3b9da0f389488cc52db7635b85a5fcdd29c9f46bf24a6ba69686faf2783c4276a4cd98c1566fcb5e39039f75929a61a1976769c4a49e0f11a59897d4a9b8b9de0979db2c893b65796bfc27d2b5f99956d16f10d0be89d532816da0b193d3e0d15dd)
(br 168
(br 133
(pk 7 22 0x12454569717b5eba4309409de69c593b476ad45948ee5ea816705d16c2265f1180d05591f72d5f724bbd74522335a5caef3847be122f8d0a9a9c77386a30c9ef849f5730afc9c42bc6a08aa4796469385)
(br 137
(pk 8 33 0x3ab6c670376cd506b901a69945793a19474d59631a900b90736d1f3c97fb1497cca9b7b41db3705c26b4a19de0311a2d34f61d6dd85ae7ba7e04c5cbd76d868c72278694d099e37aa9b3b80c8f9ea35a43a779ed852dafaf11c596b2d2b45780fc9ce4731bbc53b599c75961d6dc7ad469ac3f50d70ee16ca9f119a7933a6538ae2cbea31b651094e74c597d64c349b09ea83d3a181d6f261d23abc5bbbc669b24d519c371f354b739c1751a41686f3b874ef6dc8efaa7d35ae6a4d8d234865783d88d773020ba0a7d2cd55b75ea4b3e1cc4d43577ad2195ae96f61ecca6b0f45427c3a6ec6a96e99367b6bbda87cef1a42be6dae8274ca71aed9360d02b9eaee9384e9a6ecbe06f24bfd4b640fd4db820bc6dd)
(pk 9 37 0x13e6382773dc340d536fdd398d40e6b102ea072e9e9869d3bafaa4b1766e352ecf94e1d3995dbf8cd65d849df3cba5dc653093bad205bed563e2155b5c66732edfa5a0227f3cad34c69323b5e1b9de531529d065797dc7074e0574bfe9969b7d70dc5d89868481bb632a6a18cf9f3dd46771a9cc3adf03a0a34cf9b9d840cb9b6436749868ccbb0e8b29a350935ddc0e836f9ccb48e8d7f169ae771ec36e9bee72f9610788cc4e24f290ca7b6f51aa05be031d8b5b9b4b1a5c628e8ec020ed6f17bce7f2171a5ea1ef680c6526daa6a11afe54a72d63e351ea977b5ec486a81d78df19b5e77952a92dd4670cc536ad70780cb4ef85ab266f984230ce0be15a21239da83be074db1a2ca77e84b5e972be4daa353be4819cb13a0340bdad7c2976bd358fb556f3bd1a0ec6be98013a98995561b9de8d1a88d7c9a7b09e7d52ec6478d3bbda32c08b2c5c42827f5a6cafab173f97c34a1bd9b8b2246a3d924af528b94e1d3975c355b83b75cd7d335c01f4e4c7b498b2f4d0f9fc3496e350eea852b7338ffc0a082e0b712478d6a80459b4bda3516ed732937e9b11adaef6bd3499de40da4061a443844bafbeab494e932bd36c7dae47c727)))
(br 176
(br 133
(pk 8 30 0x2bd2e13255d298281394239909a2cd6129b72542a136dd2e7b95c5e4ed8f8265482ed1797acf7d402255a11f9496bcae4bb0c5932a46b11b4591f7a82e23fa0ca449f826014db915097716e3b48c06c29ea6cbe1ba493904fe27722a5614c3877b25cabac24ea470f59e9da5c47836dd5b3585e97bdcfc28acee2712e92cf15c267fc82e41a52bc498b23a769739cb55b5f338e87a848269b3386edbb0c15d17d7600d6c3ae45e5bae169766729d498f85c94420337dee0495e407ad8ce0dc4b93b5e782298b0fc76bdd1c2cb)
(br 137
(pk 8 22 0x22e5221616629fcf25a384696ba299962ee421335f33d77ea1b8ba5f6b19b170f35c36dcf6a94a7c2e5d72522fe7a68cdf541bc7d87f9c31bb046136d296a9ee333560976d71199f342bb541b0e9df6ccf5da3c617ba67616f3bc4bb23b17412091b3c3a21518053e9b245f678cdffcf6fa85b9e810d4d519048cc65c2fcf9ee522700b6daea306b0c183b01a574109d6b13a6a5)
(br 131
(br 154
(pk 8 28 0x374d8c5cac4485c12a692b515a4d9cbb01a0cd75f0c6650253bc4bb018254dca4a0ff4c7aa5a6b26ec56738749db14a633e9ae0b838fdaf35f34d94c6e770de21ba0437e65895ef126e042e4da9c63aa7798cfa0dc174094ff50ea69c3d7976093f03adf9a123f18ccad0ce24172d6a92b5e1d789765f559ce77b5a90f51f43f5ad780c6bc74bb4ceb9aece077717d522a77a0534ee074b80faf18e82df729da9355b550273a68fc56b710976fe4d37e0a78176be1)
(pk 9 30 0xf389731f63815aa31fc27604a7521b8d69e42f5e51aecf3aacfe4bc28e4b5b92e4206ebb2a318aebd3d5ea21199760bea9ec7d2d1ea9e017245ca466c609ebe8e1f6a56ab64800ad3b5ff5e2f30d198786295d987d314969cff53eab70692a066d6a4c762e769dd2ef38fa27a38858e586396b7564c2747d6372b5cac0e8cd480c42074bb5c4776b91788eb4a61f65b545528a48ec7040dc5e6b3ec0677395b2d9c3f3f81d062f43e29df1593d46e4948e249652d740a8d2425bf3623b52812dc72817de9686e0f4b3f40142cff9ffb5a90e8956cbd53dc60dc4ace008ffa917ad82cc707670cb2f38597b16efe3de2e42c498cac19893fcf46b19a584c9e35b3874bc2fa306ec66d0cc568e5412816dcfe6b3f10fa5156317bb414e373d892db5b72d7715b3f2962e7b1efce7d0ff0b1048524f81613f91c1715d7af52dcf62b2fcd))
(pk 9 48 0x2bcd630a62f3ede71eb74bd018a94e472ed2607090eb7cbaf79adf4dda4d787179e3674db61a5aead86e125d9c7578741db17019765ca7c69d857e1e782be79f89acf4c33c6c5729c34be3f2d03bb81de38cdffd5b15c5edf096b91c06fe2ee310976030970d3b0e9fcbe3f17807f43fdd6b0e3e3bbaa22c77c67f4984dd6aa6c1209dcac1bcf9be77069fc572380dbaf1b2eb583b26f176a976539689a0c03b5d756aab15d1cce15c7a2f0040ffa0ebd93f040601e7f18175d8e3b3bff91b31d618da076bef8bbbe245b84a0bff80d5b4f5be06cbcd1fc3adf5d5a24c99dfba073f08db389cb08203cfaaf8ef4d1c425da7adb35b5c3d4940897670d249072f163f034481a125e3add2d456b42ba59ce9e81c3701d6ef84292334c322e3f38701aeb05cb5561ea762f9a25cb9682e6b1584a98ffa5caf6f80c8e71d7608a9766b1799c2525fb9e3173aa5f3cce834b5d0381a5e15a3bdc25cbe2c0edf014bcb083ced119c4a49ea331))))
(br 162
(pk 7 41 0xfe5b3c8374d429e83b2c9a74509759e2b255862a8b603355e58fa6b5d3231ebfd32998cb27357b54d3a4d6981418ac810307687d166be594ef68878b89609c75f3da27c88696134ccf4e6b69a1a3531bd8ba3f97e590d35ae73e4eac7c8e99df31389483d849e5af11aebed78d7dd0aa2fcb36f741d5798e4bbb293c60ded14cb9281a5f8326d7f4c53bd8a0aef)
(br 184
(br 182
(pk 8 30 0x3883ae91d06679613441729c3a925e96a6c2304027baea0c555b293f114b25aecbe072f5b74084cb5cc45dc1dd111736797b0574be73948ff5c44a48c11a23868339b5c26c5e5a91faee107176a25643279eca60f630936a7aaf54d8332394cee769f57c16c1d061d5da2f039ed061b83c175b9245a7e8322e2f71d3c70cf5123b4b44c7d4cd9b9d64e75afd0391c56131687e116ee39caf677821f85d99e14163091da8f2c4a1ef8e5a9e93c5f0426ce71d1270c72d9ba0dca54b4072a9ad46cf2ea1b8e00a0cfc4c32caeb1bd98e49049f9)
(br 194
(pk 7 23 0x44ee3f82010694c544ee95d05694ec6a833b8262b7b5ea3b8097c5a812fa6ce7c71cc740d3fe4e48a19483c9ec2b7f2130ead28b70cee7f3b4a6713dcbec2524f789d49403aa2320b96a8064a5db6ef106c43539ceba8c8e01a573294f84be15dc9dee8745)
(br 226
(pk 0 0 0x0)
(br 230
(pk 9 32 0x558f59d4ed1ea030b640d6ca74da08b79209ab6ec2f686bae7326d5b62ed7bda7779c24825a351fbfa0426d713a272450c6aa2ca0a59da12f6f1c09f29b3b8bc1e8134e4f29394bb1749018059da69d36828bda41356bfec232c86816b84ca60f27b0b542bf37456d7cfee1a0584b5ed25c16bc517c4e1a50fa7a2cb5c22173c66d7aad349c912a8b0bdac736f4a3afb6cb25e10d604226a0f164ee87d16016ab0d6696bcfc3aadda19469a5a77b425c70957456ace78ec5ded6aade1283e716911572c57b4d3b54d7e3a3b7697505c70f50dd018b32caf9a43fc5c22ce33d72b62ca0bb4c3d54445b6dc81143edaf687a8515bb12fe02232ced5d417d584ce476371d5b754769a4ac84a04475cee1152fd1784b8e92c6575590c15a216a2d741832f4ee284ed61497f2980fafa0f6a9041f8e84c82247d71d69a740a6c9784349125d7db72725a0bea1d2520ea8be20d5cf0de0424bb410d29eb1701806d5d74ef93d420235f9773a9ae56c23379b4a539c89a593ce20f3b4a429e4b173b4a4e7788859e828b395a1d32ba0dd018a7d50afbd4dd9dc7db59ccb8072c50d)
(pk 8 22 0x14a22f2a3b5135119cd020e5ea4b088eb90c9ec6533b83daa1f401f3802fe00cb729ddbcee58ec5a5f7509ea55f5b8e98b66a88b97f5fe26aa5b6ece458406aeaed6aad53b8a4662fe3613da087af8e2f6a9133f89065984a835f11287f5c9c271dcfe02e570f9024348ad02d94d5486c7ca7ad77b45e52be9d5e269ff62ef22b9fdfb2efff79d3b219a7e4a7279c41e76adf02be9d45e96521a354aeba87c0dc2f38048273af066aa092a9c0d973576e5f1a9c857c1d56135a8c8e356dd0c0d72822711b5e58745)))))
(br 166
(pk 8 36 0xaf06ca62143e5f1df5cd71b84b8e67e6e0af756813745a2bc96ba529c976b89976699e4d972dc57db1587f1597c276edb29df1b43ecdd345e8615ca704f1c86dbd512534a67715ee830dc366ed39164af649ba9a7da762f9715c03c601cb61e8fc5621ad0fe0c2be78b4f0e9059c34d530dc7ba68929ce615e574d212be5d0aef7aedb08657d50c7baee65e49e5271079dab79c8e453edcb62190e78577d8f4f9e3d084431e94a7694ee70cd7f5504caa21923dd260c63729277db970ee929b41abc1b094ca9b72a6ed32036172ad9dc87ae256b1ffca53b4afaab6e527545)
(pk 8 31 0x39399dc56712983ca47f8cd77455ae4a23312dd46472db57a93c5b9c7238bb4a45d82cb5f538e0eb49180c1e9e8c47e0f3fd864f0be465a7b154069ea8c57345a3709eb59c232a01eb84c9c271f91d119bb5e174c8d4e983db76a94e9e9240de9cf66f95257a677a6c26d70a47c472b45f2483ab50bb8ed781d346a31d56dd6e310f4bb5c264f0dc52b45f15e1d622f91a5d0f84db709d5a2fcd6bba60a1c1618e5a8bebc37009af5bb87e999b88bea92b38465b98bd8d5997d43497d46973d83de20b94edbb97594915fc79b27137c9cc9ef1db0ac4e8890749b5b4d238a94c8df521a7a621d0183c5738b5dffc5ec7be1339b6ed7bd3111bb6daae42aee1))))))))))))))),
(br 92
(br 134
(br 184
(pk 7 18 0x1c904e915f7a18a5290794431cfeff10a5cda604d0f08e609e1bf1cc48b75c3d994bb940e33959a7789a69b40b15e4585c808a40294f10cb0b9a30040c01121501d1250ebde5f2c69a3db6f175)
(br 220
(pk 8 24 0x15222973a1e780fec2a1e00f2a76e4664b973df32158f49aee00e114a99ffd8456438cc648200ddfd003343a2b0665caa25ae96b08cdfa530cf4818f78fe08f7c1cb199061ebe88e1f30b405ef4792916b9592fff639a1ca4732b1557d1997a0401865ab338091ed36dc015a8c3054880d0e359865b47526a1c43f9fec220384339aab2197c4c2553eb2b203bea04fd9d4a44bfda5cfdab269df502d0203a3309dde26600afa5e3c668bca3fda3b4e873f8b3d02c06337eb08877bc0ffb34e7534c55054ad841e5e25e50a60cea9863329c55fb17b0cd368cf01fdf2cf783c732b04550a9781e9b846ab7d07aa6a32392c643a5ccb9be26122ee4b10dce454a063b)
(pk 8 27 0x7a1cdef07b85e618df49a94987154240401470a404bd46368ee962a52cf2da337eb97c4fb158ecce5a774b8e79e39b4e19296dc35f7848d542a732d391929e64a60b7ef11524a4ca3cb5191df8b95ee3c50cadfb002e659111caa6988ebee501e570833fd95a075e265af73612f8483e0c0763b7bdaaa04c39de9bd062b8f047e3b195ecd391de14dbc47ac7b2a9a6813a7de3553f75084ce798f47e71b1545a068117a8c6d5d6be8ad06004a561a0c56d550e5d961bcc875d6564b6bcebea8c5ee5418afa466120091d950caeb09418ac66f1299edcb3217bf6976794d062b78a1ba71eff33b9a62aac351b948e2f72976794c325214a5d9e4ae4046d963557512e756aac306610ee6beb)))
(br 96
(br 184
(br 161
(pk 8 30 0x39458bd2e3535bcc8b3c6c8a0943eee29d4ba43227f9149391f382ba88b4426ad865cf284282b30187e5434a5c32130d52e771fd2e7779a2c77921ba4f60f13916240687afcbee4eed7138b32e792a5b5d3a5b1fa5c5e071d5c6c88356f01d6e4a21b58459fce17a382bf73c2b67bf48e9862f226755a3c5285c58b7f23214a26623c9c89d5a62247419d51bcf60f5bcb6aac3ef162f164f3b3bf88f48d31222d1727f2dd6f5592a37a3c44cc19f3a5dd24309e505678a89c323f9cf90579b969b96555bc53e8f05d6f17c591613ca5547c9f6ba0ab67319e2d2e7b47848251e4e3fa90bfc9b69cdbc8b0d799d40dba59e21b94bb3cee5227038a2944ca0aa3ef)
(pk 8 25 0x458a29c45e792e865f8a4f94e95b705032d0d0eacf912434ce1bb656ddc80ca46a9b0a5f445f27478af2df7829ddc9ca5152fa4160b36277d68f1abdedb8660855b7f1497bc42477c6caf728366e817994bac80cbf0d444ee60ca8b934cfb7296accaf10ca8751e82ba5f4f9d40d4f8a27c210c5120889b3c95b7411eafabac9ce125abae61d40949fc32e44faedb0657e97759179dca5d25f85474a5af7594da2220672af56ccfba354797def13b5c244477e6083a0e8989cee192bf08be1e15db3f))
(br 196
(pk 9 25 0x4a4917a5bf6970513a4a926bb8154a533d8b6e0b05d231c3d54eaa45ca0fbc31150d1e19e8a2c4edfeaa8f4d72827e1758a45480f9fd321a14e231bd54592bc4434bb1132b7def114a97037913a3cce43414d2a0cfe516d0f557ec1e698a99c6652e931d789c64678a770f40629444e67f485289502e7a1889f867ce0a528d7491b36db3d82dd0a454a5a62774792c9c5e3f6f8a86448d60f33c41cfbadf4b6dc7fc92a3ce5161259398897a4dbf3256afd3997679cef83cbd78b0a3db6354109749889c647232e9d5d1781c24ce46dd25673ef125121a041edf410342609cb6fbdfc8d4bbd262c2276da684952a886195d1fbf44de486962fcf2e951cdd813916bbd5695d2520f6147988cde70ef0f0aa839e037e9f6527256927761265888b963359496e71497be19a6d02aa85d3ab30992d90b3f3ec3704d29690c2a209799ab57e90ce6586ece4a8fce4bcab2147b083cc4a5d23375102ce701cd313ba0c545edf1fed89a2a5a0c546a771f8bdbe24399a96bab42683eff3)
(br 220
(br 52
(pk 9 24 0x4bb9297bc1668fcb42aa18a7a41e0a9573c2b186037967a5a098a30cbd297489c64070caacd93bb3d6f1175213c61bde064aa6a0bb61a989c8c8aab447a445cb6e52866bd6deaa39790a44859f62723e03e1fedc5843e42910c6d0b01f4c324ba8b5668f313641a598a365101f6db39f646cb6f98bc74e0a4a9636f56ce6c82ba82ad27e2ce7dedbf30382b4cbbca159a4785970b79192ccd3bb090cef6d9b2fd8bcc4282938efe60bd28f227231272a15748bf3c963f4c9d4d35581d2e9a1978a0b3c4fbe21c3499114bdf67a2cd943e9adb0c8351e5922d2c635631f30e7e6ee756fa5ce464e6e85ed31891725417f6654708fc8515226223912f11d25af7716cb847e429172dd16f2a461b11c55d29d98e788114db27220ed3b529f8d394b31078c49c2855111f6d2e6aa74e52e57f)
(br 16
(br 58
(pk 6 15 0x8a1d132a91f71eb34c1e22553cf0db7c055bac4ef16f8037ad32bdfc8c8b21648f99758ce0c3492a8ac5e33ebc597f07597be63ee19333aa85db)
(br 84
(pk 7 25 0x33c8e0bd22f5d66985a974085b23acdbfca4bf6e9138c88e1935006fcf39f2f3965496bdb6074b91b3a729bbcc5efd91c8588df553916c44d493d29a54798fb81d34ea137ec88bd2e5a69c619325a629a2dadbda8f789ec8a3956b28f3e494c5851e47de2986fd911383cfc47a5be25eeb74e066adfdb61522e979e78455616dbe2f8c323f5511350c3)
(pk 9 24 0x521467a0d4807d10886a592fcba534a854673492e0aa5a6dbf3865e5b712f92a6273845929412f5d3a33749656df9c645e1172540b7c8ca38543c8102914cd59def39d3bf66d9590cca5acb853e735855dcf39d3e7bc5320bb687179af29353919056ad348bd1faa88ef8fdf550b64311df08fecd428c319bdecf0b68161da762f29b9c8500fb93ba2233b1788bcee60c79f91905239e2df7ba733c0c329d17bcb723b6444145b4ec5f34865224a438cc2d90b3645f30fcc199c8a89ca75fa2ca3b4cd9497990730c33eaa15fd856eb3a720d1b26ebc3ccaa2152fd2b78d33a70a41a297f388dba488a8bd1867539474d39197554c36dadf9e7dcf38e9c553b21a6923828b6039f7158b7f23203cc31e745cc5e6508f9d650aed8e44e448665eaa08fe26529d13bf871eb1f7d78b2df7f)))
(pk 9 27 0x144d924a529a5b6f7b6e231e0a45c8a52a2ec3d54ea220cd152bad9e3ee9a434b89dc9d42d9500fa16310ad318b38cf44ee69b7cea7f727e08791908744ce621ba7c46e855296b6d029ae90a2215fc527e679dc0e4167e42192f35b72cd6f27b39a3d0584c4a4bd74e8cdd233e7134abde22a447a56a16cd935f7590e0c3219780b9e620d617bc88fc42fd0f444a96a666dc37d562ce52e2ebe464886e0d408e4650e5d61e2f08745a097bcaeb03988bc4de73dd22722c533d15b40ca1ff66172254534e6eb179525c42670ce285b65f91391b0c14889dbeadbc4862aabbac272f45bf88a1622cf6c84485b6dbd72953fe96c1556de27fdbe187fb0dc7eceadb977f0ad59a616c755e464ab34e2c1a4388702d7a1b8c3114588953f88cb8bdbe86cd401d2ee9d2f5fb74f9c64889c1e69a65b7b74b399ec1e9b479897a2174b0bc5fb22274d6d951e7baf9444d415e74dc69c5844ab648598d95415f25a922f1fb3d66fd5a83dd252621bb39679dd84fb494b628cfe60c1d2a734797e5b42642dae140d4a6745eff3)))
(br 52
(br 256
(pk 8 23 0x43a3d3e87ce366a117e87d790c7f5a69dedab4bda977b305a1c173d3e8f7ec2d9a643ed42753eafdfb4cff11ccdad994496774b3e64e51384f331613ef8ce0acbdd603c58998bcf39193c50e4b189385d78e6eb227e23d28f61c9733c5351122c50a9399f2e4b9f6fe15505ab61986c2774fbc4a678a67dd1f864e7b612f2cf297498936581b39b3611f72cd2c6a529ae917f93ba48a1aef9ed1e33d299d164347a217c5dbf3)
(pk 9 23 0x19e93d5422e8f25eaa4b93bf48a939225e0a5922dc91069f8fd98d9ad16fe22f9294922732ee921a699cd31640e5425cb7aa834f60f61293133ba4d3d789d0d8cb7c4914be824de93f8bce63f05ec49d1e5a4a865be24524beabef02cb89c2a885435bead8640cb3cca8b050743e06a1c812adfe51e7215b4b5ce9b3ce606dd235316bce944e9147f5a2e8a80dbfca58c8b49c1973851ec39c89fde55e79191f97a92775abf4725439e72e6c20f31297481b07a5e9079493b8a9d9ed1e5d3bd6947b6e962f25bb948544e7dfe64f834b4ee6215270a1d45e92215114b1acc32dcf096ea97217c8c9c84c29122c9c325acb92ed687c5a79751ff770a86b4c798bb6231e490c874becfbe781975699c8587c4432ef064357dcffa3cd979fec19033fb16e5e653ed6afe0acf35e9fe40d4416eb218d6ac723277a1f5faad7dc7edb1a8889e2ce4bc1a6c833e622e44e9a547fc46adfd1e550551a892b089f7c11a897efa2cfe629f4d076190b6757b47))
(pk 9 25 0xad099e52475e15d21ea7e483c45d75fce69774ebc8aad9e0f47a5eaa112913b90b7d54fc45ca5ca822ea5d28f398b05232444fe5b8f7aab6415d48bbac44454b3c9a3d71a6786a3c47a42d8d418730c10b9228b4b69a13958565ce73c8b8a56ebc8603f4979a60428bd789faa8cb7c528f0a0b16055287cce8df9e98647956f82f4864481489a85751e3282914782bd374d653aaf33d4e6d9a9c38899968fc329a27eaadf770511b44d6255b89c539e25fd0559fca494e948a49c3d671c81c89529d4edca25525b9ad9e038de19b3d6897e50c17a4142fcb9389106434d4939f2825a4f975cd6da49cd052c279e52628f74eba466122719f3984967f398acb79252225a204e5f2db2a2ac885b0a659234c9c47a42a477c6fa2f63bc78d7f245fc39a6621445ddfa8f74f9c2a6635fe71a6fb199acf74b6627b3fe44427717ac6d1edf970a89dd4e44bf3353e72e69d90d04e70a3c1a53ae9311d6df138ca38282af8ca57b5d34945edf06e2a07affc5ecfba736ca40ade4258abe3767b4792cdf8125290a89c87a2f0fd141bc25b706037975f3)))))
(br 131
(br 118
(pk 7 19 0x963f12d9dbf2fcb2629915e0b8173bdbc7fd7c1e624796492fe7e33a97e28717d2d3f26a49255038c51d243721d059d1595e675246c550991038524fbcc7f435d8cc8b246dd949b3a3ac509ff3ecf75a99cab9)
(br 117
(pk 8 34 0x5b8be4ac4adcd855fd1bd66eca4c7e6746e0f10e24a705c3f258f0ccfef615c2f386347045ff781f2c1bcd0ea379aa9554db3ae9d55425f830dc1e7fede885261fbf96d1f4a73dbf584ce43a09ceb3315a674668de82210ebf4a759a3c1779d26f792969467eb56f41ebd11e248702ed729dfa933f90e6b599ed6a6d048ec3d60d34af4dd83dfb9d1096f671996ec324f392cb7ebacd048fcea37a696f1346fd25a9c83612d2dcd69946f438cddc6b96ad6344b2bd89ac95b7129b0ab5510f85247e2dd7e3f5385b2c263c7b8667eaabde499a6b9887ed6be3dd2dae92f7a6c118a5a3504963f414a2fcd3e86b96d7932f1690e610cc43c1b15a96a697c93925e2d53bce679f)
(pk 8 29 0x11eb481b2a4a1359b5d34f64d07976ec8fa92475a978567c9f1b87b2fc24b23ad1295854fd0614be440b2beb52bcb5ae7b4a0b9171519d4a7eecacc01e7448b6348313078033b2b48712e5724765e69826fd669f09b5c46d6cfc132d9b9617d7ed74a56822d9a5b8171488fafe23bb23b8ddae36b7a753edca5bfa0ba3da1764d54fed72aa473a7227d8da5d969d4bc15764499cb4aab3a75b78fc4b5797a8de7db95d93da50ceef6a0791e767b8aa4782ed645cfb6b84ca74f7225e5e928acbb2d6752d8c6de7154ea7fc0ff8b6a6551cce6615fd8567d41b1)))
(br 137
(br 114
(pk 9 31 0x5b8072c2b86969c57e829697679d5882ecdc43c7b6e5da6d26095a5384cce03a06bf96fd05cb4af258ab9e1b8af825e88fad4b5af9725c79ce00c4a090e0b96a3ceac4343c674a0670d2368f4379d65b6caf2d25311f4b72f5fa5d87908ee22ddde73a868d4565d96961f49ff29389ffb6e21c23bcea539852c6a0b9ff2b8aa5d9690e31cf33dff928d77453bd21eb4709949c4632e2ed849426bd15d98bd7d82cac30d19a1bc6a5a821b976132fc594399bcb635a5c7a67b117a6b5f95c8e522b2dce2bed717e7c2dd5e8d79c372ebb8d4fb2ec26db90e752d6bafa2fcb23884a759a5c3bc8b70f40f670997a4392df49eed72933f93891c57346b4b94aacfb67c91372dfa25c07261d090dcbe4da1c9535e70d03d1b2ec0de9159c53ed72694e2be4e6fc764358609cad2fc87627ec92943)
(pk 9 36 0x17e738120ec203ba774ea5b9a96975a99c07cf20bb97ae45facc1733b881d02d75ca24acd7f373d2cbe7399b86aeb3a8dcf5f9ff2d7416e56b86e9372390fd587a239595724d72bc1c2acbe4c2f72cc2add33127244892821ecd21874becea59cea43941ce72494e794e97a479abf49875292eee3bb12b85a2b3895c8e9733c1cc442c2773dd3b25031566ba5f2c2368cccf6750c49c2e23bb12b86de5395fcb8492fe8550aea5fad60933a5c3d20f94b317f0866b31cf1773cc7f5267da592acc5642ce1d061e96e923e88d39cbf32496b08724740dde8a12da5a70e25833b977087a9711b8235b112df9561e9ce81019173a97dbd9a358d655965702b890d4ba5b3a774d4903a0f9415d5643c9255d6677288406fd4b23662f7723b81d759d2f4b725caac25aa5e699d04bf922543159992e6beaa1170d41a0a48fa339d87826b5ca7c5cac257239deeafc42834ed2e93d2038ba7f74891dff5acfd4721855e53893b830ecf2b70b6e55aa763297643a4dca76d81b4697c0eb3282c099b06966b1093b77cf27617ccc86834d125635bf4ba8ef711c33077269d9e934b0cdceb32ce0fc44ee6b0a0a98b))
(br 135
(br 101
(pk 8 36 0x1566cd3bd0ccecdc061afd7d5ef78875be8d17efc97b32375d3780d5bcab9d05509a5824f887351c471e9cc4686a24191cb489ce59bea6eaa4381aec978ced6a30933a2d7d6870ea4d32eca5d0426168984929ce58b3f7cd2367c4d9765f4a3d4e61ffc16766e0312d9d9e73934c8486926b35b9f591a1adacb592d1f308e94ce9bce6cf22fd072488b88ba59a7d4b44d7872df37843a5df17dacf3731ee434966e030ea6f499cf3c934df792e7c4a1cfe39dbf27c7b77b5e3dc9a49f6cdc068d2dc876749bbf057bae697f78767868bedf12324b22cf094d7733a67529072dae77599363a06c099ddf24c0d5fa4dec4c137310c97de469cc266750d3b7294e9b67b588e895)
(br 91
(pk 8 30 0x19e973a96d240e19459fcee1b8fdb73fe0dc773f2db41733a09ee5c4a5497b537daccef8936245a26579aee61fa2432352e57b370f4368dc2443f381c5e6b3cefe4d1f9ccff6a218872e26038fe082654139933c7f1667819dc43a21a20737221e91c6a1273117f2fbde1d119bdaece80e4c250a7cf4b99d6a2a30e905a04f69702fb74da509865e7434690e0fcf39b439a0dc0c342beb874935f1284d35ffcaf0eb5fc41bef8af9bce73e07485a529a7dbe9a73cb9d35f107cc2e2f834aa2ccea05bec5fd707d7f4d12259d92f46e525cbc4af703a5556e517a8f370965ed458617b302e7e19d2ad1692ebeab7719bbfbcdcc9717839e68cb)
(br 107
(pk 4 8 0x15cf23dd45bcdae82df)
(br 86
(pk 9 32 0x19e2a6d4d8439709637e799fccfe0711717872bbb2595d63290ccf3681d7d17dd0d0fc57c4438ca0ecd36fbb22ba349a4a9f46f9bc73a3bcae8bd8d917672bd2b3701beacf9a47d7e991eafa8add0bb105929f8434d977f06d5d7d4affa7e90ebd4933cbc349a672e92a2e922f5f0350b7bcba0e21c0dbadf0ebdf9d0f4aa5d9bc4b46674af4ba38a63f0c97c3ffab3a474de068386e2bc1a9b756acc3a657afc6d0d2368d78a765eaac82543a255a2f19c1d46471facc4c58d9543a6129557c2add197b1f42ba3603e3685519c677a5b885cc34ec670727c261d077e704e8c975387a2f13e8b81d1d567990d3b5197465ee55a6f23e74098c91b4ec5e0329ad156ffd985e7f2c5d61a814c3099fc545f6a0397d565ea4ad59ebf250986fae03ad45ebf6792fe65a95069687a814973)
(pk 7 31 0xf3cf0ddd3a5b1ea934b0d4082edba343a2a0ca4b3dcab79ac3715baf7ad5fadf01a4397257f26d188606dd10ad5465e1ee6a39b721caf0e91dbe9a8d3f8329753f103a7fd9f7609f59551b43705d269f0c8a97adba590e1d674971a827f8b01ace19136b8329a32885b28d5379761b8fdae437bdd951a765ea053692824a2f09ad0272dcccf08f2d02f7a4b3c26551)))))
(br 86
(pk 0 0 0x0)
(br 123
(pk 0 0 0x0)
(br 127
(pk 0 0 0x0)
(br 115
(pk 0 0 0x0)
(br 167
(pk 0 0 0x0)
(br 133
(br 152
(pk 5 14 0xe215f4884a72f52e3e97bb2077e8afe25a41a9)
(br 173
(pk 5 22 0x8266e83161ebcd0643e1134b7337cae67b8a6f01b6e5f0abf874b3813c6ea352e5a07)
(pk 9 35 0x982f4706ba4fca5b673bf4ce8b15bea5790e770f6863a43d3bc19b6cc38b3ff67aeb15cac370bcfc8f8694edb3bdb286e6767f9b6e2679cde7100b951319f08e9277a02e1ae726d0643a2cee1d10a901927f43f04d165e9b8d0569b6da0f373da4db7018ae67389ce7779b3c3a2abf5d98119e2f0d7f1fb2a2b6f42ff310e059fbe1c64bc45e773f949983f86c1b083dfa3c40df9dc56155246d163321db6d95be67047154a72b89d4ec8779a4c5785befab6ed94e7339dc87bd3f84ce6be034fc0986b9cb80ea93f5a22c4277296f9c51b7f0421b9a5cbe219fca74db6501a34a81ee85e1fba434b45ea93382e45819cefd17b2eba438ad05ee2390e5e8ae2aecaea35d219ef324e5d24740e8d7e9c4fd04870d1997cce940d64d4a343adf7496b650ae11fbc2828d74a2efc664715406fd0564e7613654bcb546073395857ea41ba00d1f46b08aafd11ff338743799cfb4129dee20f7ce1ca710b7afd5fa50826a9b2f4eccfe90bc74e9f3165f52d0ac580e3d0bdc47b998aa7eff5bd3f00d1a3994e13b81cae153dc7e5a238aa4d37bb2bf410f4bcbe337eaebfcb)))
(pk 0 0 0x0))))))))))))
(br 84
(br 134
(br 104
(pk 6 24 0xc6554ff03f49cc2604ec33fc3a9e81caca6939a65be8f090d78e587575567f8aa80978840e2d98e5f19a794cd30cbf6f17d62e85eabc24a671ff71e91d54dccd)
(br 102
(pk 9 29 0xe2e904daf8c0d8ac7a9aa94eafd2c97040e7480b94b597ba8331af92b9df174fd2cbe4a5a9245029ea3dc8e8be1d9715399dca33e31098c04b4af2ed7f751e2b4f43c5f47b0a5ba8039ff4ad410d2c0f77a53cce9eb6e6faf84d1e45c9d9bf107a70849290f3604e5fd610eea0a5d068f4ec537072fb5c8f751589e020313e499d7e4a44f7ef0bf8c1edf47a5bfcc23f5549b18d3dc5ef730186555ca7fc9dbeda131ef98ed567846fad719ee5a7e2d9746f495199c5a807185b2f471750841d0613598797ce64ae6686bcb990791f34ce815592c861bb6e7b278fc175fa3cbe89ba6425dda30dae43a080580beb0339a5fab17cfc252e7b0fe3ce22b26d1039d396edfec8ecaf99d364437159ce7b6ba652fde10d3d369af7beb22e635fef2ddb687ded6ca47c3ae91b5368f6fa6917f80e43339ed562b3fce6449eaa95)
(pk 9 34 0xfb10fbcd303cd67dade907bdad94d6bf479cfde6a96cd3c61cf1a1c4389869e37b630cd3a554448669a59ccb539e3612a150f3e11f96e9b038fbba9356b7f49ee8c31d66196dc88496689ec6242a561d9974a44bb21d2d9cd06610f4d7215c921832bd3f4868c159843fb26621a992e92e201e2b578c269972fd26cb98cadea1409595f4a6776322f999c67ad092c17c061bd1e42d846335babad7d29a04bd6d90de320ca5ec8567a27b887b8c8acaf299c58c876dad09fddbde77656661249d72aa3915019a21ccb38e907b0d1b4247ca60ca4a5d9c3ece2137ed75d19ce438cce696c8fb429e5b4a327cf47646b2df3bc6525d0e5568cc72dafd9efbec765bca91878fc44d012f5ef05cd667093fc569607b997dfab325221372710fce6434d00b0c913e5c07534c9ef74959d80e5f4715fa4879fa5a765f727fa7a7329a6b09ef2b13ca6ce7bcf7a1f19ed2a33750672bec9cd349554c96d4d610ab3fc7eb694dde2f78cfb2b0d3226486ce0f7eba53b6b94dd2daade2e9c818f39955c65590ef7a5cb709013af2847fbc7183613de564f30b4e81e4f108ab1befc47bd1e7b72e5a37514c4f194b6c2e45b7ed566d)))
(br 166
(br 135
(br 137
(pk 7 28 0x82934f4e99ce1b91f30e3c399d20b094d8bd538857e4d2b25d0eb541a765f90ebe3b253cd09f29358ce1d2643a762ba0d2e218b168c3e7bfcbf5d6b39516971597af33583976597534b51643a0a590d6a5ba765f7f)
(br 162
(pk 8 21 0x22e5bf496ceceb1a49cd365f0dd7f8597c5703aeb35a2c4215d378cbf2a7f843fa3d419963ec5e7f1ea3fdd7ff9329b9dbadb90e05d3641a9c7f92c67f86e79edc0dd5e545dcf7b8cf6c8aff38fc269b5d3dc9976d42a8710e9bb1924e5a197ebe958ba552493060de5c1353896babf677ecb77ea48b77f193ccfa0bd4e0e0cb3a5da4b7acf1870b95c15dd302ebb21afa132b1769653a5e6854f343804d549ac3ad27b5f5026749cda5)
(pk 9 33 0x88947b5a2ffd4377994ed7be36935f95e46c4c02c6178576efa9d34586e9379b1be3657a1b370af2fa19135bcc7e138117c0c56c64ce5ebb23e8ebf591f55afaf60cb0ee521de70092efe2d534af301b5e128b1f9eecdd8caf39cd01952b9cb4faafb5e0110cfe6a64c39cc1733757937651501910dd26bfcf1345accf65ec2487498fc132acdcff30e0b95e5a2d61b0909bb23696b3a7f8ab3705daf30e3f5f95e9353cd8b42bcd6ca533dc17359fd1673224d099ce5c9be6c63f81bff9375e3fe6e3f7e81c0293963f9d3224a1fe6cd78d9d79cfb1ea43092d0ff9b1ea2179a2c15ca85247594e0425e7578af3a97efe5f00a2e414dbdd1e22ddb47a8ae4363131d96bde36b0c2bb0e12f31ee1f79c21ba62f502d08da5343e2b9f67579f3c2ba525c32fe01da994f380432f6502be1956cd1d4fe96c3d22ab067198cae2a6b7e81e5dd)))
(br 123
(pk 0 0 0x0)
(br 115
(pk 0 0 0x0)
(br 137
(br 127
(pk 8 25 0x4a4cfd5d0eb7e341623b47c427fafc384c2b53abcba57c0b37e5048e8ead65fcf9864c558480a7e5e35997c1b46f29d5e1d9b87a55afcd66792831ac74128714e8b88ec499e5d66095f4b4426730bfdeb21cb6a696a873c92833d27aea00dd6937f0ffdfd2abcff39cc584065f23e97599872edf89426e0381b24b59f615dd6242b46c3aa54312ef4c6b47da0ad59e93345f091416bf9b1b6b427b90c8db3741a6cb2f4ae0cee347f9426c21d59a4c94d65d23eb3099643a7e3c9724f1cec29d7e0149af0e8de97c61aefd0de539d395e214edc387a905ad56696c570750c1b37410421e8f0e905e300a76974b67390ecdd060f163aa6c0d95e1d4126d0e21d9c6cbb2215d4a59a4caf23e8b4dcdc67bf13e5ebf43d10bdb487996b11f8ff3)
(pk 9 32 0x10fa9c4702ebe2ab9ef133961dd1f553f641276d3fc76fd024b1175d1f4e26243dfcb65f97e8705cedacde0cfac98214b7755e0c4faa3e174cb6521ce70e9d91bdf81c632da0421d7d4e06092fa3c0d88443cb5a526039b0da5f7284177b68fb8576c9d59b88503e6077ea2fdfe2c0d8871b9754e834f51f3e79c8f91cd6b49aaa5b78c90432f3a5f92dfd44cb429d06250c5d2bafce7018853b3962c5fbf29d02034da2ee97a29cc5f69e9688e8d9759cec90eba8453cfc397e5a625796ed7bea423a724b1dca812aade8c7494f806fcbfe9dcf41867dd2196cbf0ded240bb2e52bc5730e2418da3f9dc62f8481dc4922b8ce921ebeb41a768123a7ace80c57cf22c1ce25e96cb902c028b3884ad643fc82d7e0300d983fc91a403a9c787714ddafcbd72805289f4393d076f4ab2fdf8a75e99eb59f39a1ca924701048f0e905826e21e6f1925c66b7a9935875fa934f08f804afcdd3b7ea0d3643499e63a92de865ce98ceccdbf2ea79e7666b26ec8fa7a074593d0f84082ce324edae500a643abf7e80c929e8b5d79c1))
(pk 6 31 0x3a7f2fd24f74ecc3a397c4cab6e031fc26e65a5fb897eaf1df163dc1d0401b377ec945ac379f08262ac27135f9a20bcfe8cb4c88a1c86627527a6d3ec60f4d)))))
(br 96
(br 196
(br 161
(pk 8 36 0x25d68b791509fac8bf7e7b0fd10747e074174a2de62acdd6f22bf61c47de7f82d988c797ee7082ade55402daf4dab6f1478d5ef3ac99347e1947d0c891d5873fdef6303b3d1ea3799c850fa657bc5a4fbd17dde736622b7aac2528559e1919494fef7917993dd38888c7b09ecef20cd9fe9927acfda2531df392215ef4db7ed49a4d8f0a7faaa061a5befd2bcea7da3c15aa9b6d108759ee95ae33fce7599ee82b7969ec5e4a3f6115220583ca5c73563262f793ee8282b1bff82dfa4df556c17375f2fd8a37ad5d20b2e4f5182e7acc322a3f2bcea2f2d026b49d851ef792b90f)
(pk 9 40 0xdf4589d399b2f575b084254e9b3cfb40e379cb40d83a9b66e2afd2d61678994e2bba357895e0f414327ba4243ff08a3ea434f40657a6db2a0c54ecfb2f504b40f4f3a84c1708bcff7486455883f4fb482ee865662b67a4cbfcaeb27ba5e70360f410195e8635408498dbc8a3c57edce52862549ce48a4c9577de0925f96374913f1fe45ec12ddf98e6ee8743c396ed96e3d59ba8de68de9ea0c7eb3e4372f928ab19eb797979ce48409f3ef0dce57cbd4ec647209e7dd2f884378b038c7c9583c6a12dbbc505d24f61138faf989be50d848f5a3b4096eb50399c6b7506b3177953b1390d36c27fa0efcab6f8d496efd3629bb65079e5ac8f3fafa4ab67c58213391b5aa5b2f6e8497dfc3874b642c65ba033fd3c2b824a639714f7a48d9c71e12de37d6829db0b7a2a0d46b7875ef17ba47e4a1979b13d8acd))
(br 184
(pk 8 29 0x5a0fd11953b6f4872d2e828104f086747cc73f7a493c32c6754c83d3e35d27192d3c268b3d8acff4f91f35ca89ebebf417bc8938be8b3db0a0edaac5bd3e28402cd39b2c6f691f1581de661c5fd78cf1e2ecbe731396817bd047fcd89f90d49f67cb5d59a3e9eb376ca32afb6e0adfc0badcbb9bacdb730e7bebcbfb487524bb8403cfabc9466e2797ae4c94ff5259fc654ca481b2bc4e9d875b72509a7ad741a5fda25af83c48973304c26bd0df507a595e8b7f8ff5de927d68bfc2f33fed8c7853c5)
(br 88
(pk 8 40 0x4ff27292d9d3b4197a991415ce105df05f39ca8888503f4bc5249e07938ce271912f90a444efe4bb925492b5f91b56cc395effe4b7ca1dbafd05f317dac29f0b9c166d6a671586417a5320bb7054f054378a5def6da09cc4ee44d0e8ab41415e772bc582d0de06efd5b46f2bc4e4f419cd84b48273e65829add297728bdef4172270ec9f07ae92d0487ca2b5a8649e6b3fa5dd2276db12697cfc14be6bb13bd04e6f1733d1ccb8f17454ec1945282db2b6dd2c49defa3b5a415cecdc9bb72d2ea1a4a0a3ce63f17893de3)
(br 208
(br 28
(pk 8 26 0x25dccf9893e2814d585cbbe73567556a11f961b7da71b233adafe72271911f106ee42e32ccd3b5e31f3e6a30a13d9a74cbcdd294c67e4b7caf1c2c16d23ce4afe240b351e69c5e7327b3dc910c8a89b091718c49c9a09f34c864ef55c125dc8bd8d569f9623e20c8ac5b34e3601eb9323717e6c1747a09ec16d212f174989cc8a53922f138db19f80de7f1f83cb2cba1b5182e7b27c5a7e86c173dc90fdcc5ecf749c953125c289398f34ec24ba22215350fac33bdbe6a4161f311f112c5c61860ae49e449f964f83a8dca78e7833d273be49ab39225e0b8d844be4624e73041e9a5587)
(br 4
(pk 9 23 0x13606733e7335e217bd9877487f2432c63acaf079660fc8599f0b2db2c6a1fcd436fe4d2224473c87cc75bc1e779d3358604e499975627a6d24526f985ee48902ab2d67216149731399130eb7bf936b698e23e22267cf110707ba45a271927fcd2824953e5f24a2e58de6611467a56ca13da7094ccb79abc22e6587e96cf4af31aa0556629f0a67f89ca4bccbe1262cf4f85b35a0e864477f23ee911c7f160a3763097998e822a7b9a13bc5d2f30c8aef895bede97a3ef4ab4c326332b1b30b458abf8ffdd85e47c4759cc97989b85885d24f082de6c669b7be73a98e358b607916755a82c754f84b0b27d1d8de63f11c5b153d910705059a0b64ec62a5f73f16ec4bbb3991b4cc3022b5de8f71b4c8320ccd924f1789e2fcf08989cda72ae9056bda4e56f6785414b4dab65a8fc6587461df351e990aa31ff5c32da463f2c586a14b0d8885350722b35ded3934ef8e7328234e58ef42c353bd2d0d8ef4a823a398dceeeac69ad406f470549dec4725a3e24f9cfcd55)
(pk 8 23 0xd5488509c5bb4fefbce542787c01a2e42b4e37c4e782cd36f24e4294fe6049fda7470be24622b955a484ce69f99117b05753bc9f059a271a73da6cb49e8b5be59c85cf09d88889c484ffd8bd6f259579cc73396d21dfc148ee5d46215c9ee66cd883d350f8a6eea9727a586516bee471579d2412fe0df3cf677aae08548f88964e5af273228f4098889783d9e22e473924307a6951141f325f4a5054f5494fb94780de2c23fad52513f)))
(br 220
(br 52
(br 118
(pk 6 15 0x16cc82afdde6aa8222f6269debcc3a3ad667783e59fe1e62cf55a650d852cade9fc17aa91f3ec5f6f059f)
(pk 9 36 0xe4883dd21431bf057375e205329cda718954799bb38fcf78c23fc8c82f980ab5be9b4c90e5bbc5b705cf6f31541c68f0579b1cb398fc32ef30b93bccf036920b87584b44e7b83d669735ba4949e2cf85e364fe4fa5c4e6a6bbd915982916a11c6cca0bca225ed544f3da53199daf1aa6bcca88f888da422141ed556fcf0f63547c595fdbed38cf2de66445de2d390b8ce4885ba1a97832a2f663ab1a7633f255198f3c1e05b7b94d429e22ef1b2153b5583dbdf331b3c54948f49ac86ae4351494c64e1953d696fc09c8c8fad073d6613951b20169e723207f9865256fcf88bbc1664990a32cb31aac322f11f367850c4e73e949fdf259113b64cf3dcd09f8c32cf92d54c7e287eeccdcd372699a4973d79a845eab329a616cd7fd6c160ecb50fa58750d8fda77b4eab4ab6351ff308bbe19626e2d0bb62d993922678b74df820aba2717e2cd234ee62ac57244c713bf9c853398e7527cb390b9e1905f3359110a2777975ec5be28e6339730361baac9e2f1b2151d9e44442b110eb4bff325bbcc2d77b478898c50d6eb1dee75e7bbaff))
(br 16
(pk 9 32 0x1fd6933b3d6d79c439b726adbac2b5e860ee047e3a7675a4272f4116d96ef26f88ff324d30fbda4d4ca3e16dbaf7cf3b5505722fab2ad326735538d96f7f5f78c30ef6d8bc3275fad323fafbb39d554dcd570b0a93d85e28f3a9de196321c0cba8a81374f087328fa1b19f5e4cf5513375ef9be2a3fc20be716aeb3a77f06e00b4a8778a3cca5967c448fc619350d55333e16dbea37552076cdb778e67c9f3ac9e73565d62994f3b5082a1b3531b13c8b907a8d251bcfe46c2ae584d6a3496719e2b91fe30cb0d8d54658c3133c8c86bd9fc9293d69617b5e28f311a9654080de45c6da701d17f6dac8bb34a16d74119da63c534bfa1f611f7bac145b2ac2d97a3cea63a3865318bd20aa2494b93a8d9e197b1aaa3ce60f56ded1a98bffb6cfb409ed3b29b8bfcc6709d695b9a079fba59e4f9ca1ba534a9ca7c4e32395d665c64c9070bf311f111fa305353ccc5854647d5b3dbc4621565df0732de5dee92781b7998a693d89cbade62ed82165e47dde8f3abda351c978b64cd598e0bbe6fe1117b056223cf734bccc73a8d65bc51c30c0de7c9f62471a7d78bf14886402cd45fb9bbc7790eb447cd1e31ad88bd897c9691168a7bbaff)
(pk 9 25 0x248a99f3484e4b6ab4c8a751fe337d56408a2b216754cf9896f91961633896dd456f4672b3cf56082c67ba84dc4ef33876f5562a43788843c558a4f13a378fc55b22e8bd233856bde285cf9c8291259249976d988bdd24084f3e4f9889ec33641eab38da6950a8f75a7b5f9131637f114f054091f7b692b5edb1793fca5c548dd02df91353901bd878c57491cf11391974afd84c49f21a593ec56a0f365d271b7ed34a9c85c64b6f89873e291ba6519e54969e3a8c86a424d0711e90e9c6c1ec67e0379247f23fca22f607fd62f11fcf13406f779af32823195079f72ce42b5cc557b6006f5fa5bbd186ab317553f9ccf83cfc85a8de7161be28fc6a282efadca97152d194e63f478bec30d516c8658b56d323989c925fdd20cde473749ee94db3f7c354b4d9ce834ba2c5778b0c50ca8d587f05ba8f2ca86f61669d32e943e0ba6de63f3996f123e7377914a15616d928893a6b7c32c6f60eac3479cdd1ae285c2b34e5650777ce66c62f6f19f0c310c170acc9e2f224fb11cd7f2e4fe7bcc444edbbbcb32cd0eb49f7f47ab622f620f26314f77516ff)))
(br 256
(br 152
(pk 4 6 0xb4e68f17c9ccf449ff35d)
(br 168
(pk 7 23 0x1427b30eeaad965079edcab78653dfd7758ff1630e8b6782efade595ca9f923ad182c366fc0b07a93851ee618bf6cb7e0b2b67b0ec6facc987b629151865ed40b352eb6cd621415bd02cb4e6270c8a9eddd96572e16053543efad162f1cd6551b0b4f9c6c1d9edbd60a1a85db7b69651947bdf72ab661d666ca1c47cc87d7ee53e2736cbf5e4b8f)
(br 200
(pk 8 27 0x390ac21322c60ec7dd2d567569aadbe63b5339f63ee0751a1b3a8573d2cb4a7ba41ddd627b65e6059a0b7eb3518bcfeab2d27afba3ce63f15138d944d44be33f98e5b5eda2f799e7be594e4ca0a0f7493c3b392b85829b262271b28bdb4484c8a275f7352fbaf5be4f109fc54b28ca75257b684a1c9a474d3fc85220ed1f164b8e7666259b64b30a7f63ba036ce9b194731fba59e89aee48a64a83f0a6af156c248f876c213a1bc8fcb09c541e7375b782a2ddc5854b5f8a19a5be5a5179e5a719d4e36ab0bede0ecd911123d6c2c87e509c6496152735d884ae8c62706d16f34b8baf)
(br 178
(pk 4 7 0xc6f96d8bcc4f63504d1)
(br 182
(pk 5 18 0xc64d6ced93569d95367db059a707632a7c5178a864e61eb3989d36dbf2074c3)
(br 56
(pk 7 21 0xa2a65466ab53d9b7690aa9d0fbc6bf74165b45e3ef3db20a2f1522bd19c8415d42b24c62215579fca2263153c0f1aa6455af048a7b973191e916e5d153e7b18f7b6a0ace5d5a339792e945b9faad697f1e6ba28761a8c8546a45d23139f3140a8f8799e678a9e1a8c9af0ecf3159f439af0c4a917b1eb11f1416ac143b34e71b1fe7c3265)
(pk 9 28 0x150a11f3d8b75b4b56a7569bf291736c8f9f77edfd9e0eccef31688b8a6a1ef94d356c7f339edfb79b5f32b56ddd86116fe7ff958c0e16dfb34d46cf7983b6dd99c299462143760b9e3fef41d8b2ebd84c6e6b0c7e0ab47f32b64db11f2ca89b8fc94b7896dc8bf6f28a9ed6b56db76bad61bc47dc653d9d43c8b05dbab07bcd4b151bd82d4632ab63f3db987cbacdeb097618abcdd4d67ce6fb94dcb7855f4ba5bdaab43e5fb67198cfdd2b35193c949ac6544caf495347dceb9e1912d1ff3089ab8d9c910a274d51bda96ab67bce2c3114de6edb3de697eda616079169efb862287616eb8b49c95352c3a6cb0a6de287e7c7245b2b7a7d1665050a6939e17ca7ac22f62a158daf1afcc1a8b9e29bad4d915671cebc2c939524f63d4426b0e8ab0968e67ad61a09af7f0f0d5d4350ec150f8ca4a2b3e87)))))))
(br 226
(pk 9 32 0x103b67f056cbeb05df175fd77ade64a86fdb427ed806c7da2eb0eb76ad82cc9bd35bda5a0b7504ff3a8cfe4c629cfbcde9a77f02db4ed6a3db17cb5931c549bbe4d3d604e6b61433245a847f850cd2262987759c8812847f636c8b76c7156a139ad8c6646f58ff349b2d38787fba636f5f9879a277e8f503a8c322af36780c5edf415bcd69956c172522ef1562f483f8ae44e924d03db2dd986b60b3218bfc10c6eac63ed3be2c18a3a48acf07a6505d24f0c8a8bdef724494b446ea19044e45cc4d277b13dcb098913f02aee32bd660b16f3278ffe93582cc81c924e2a3f39bde138544326a2fc574a378d55635c5df2d039ecbf990531b45828798417193d320f7ff01a5d871ed28fce619155d6f7815ff250dc1e6b3bc06c2f793d164e2faef33e312e988a7b46f3389)
(br 236
(pk 7 28 0x728ebf5bc246a61ded11d8a09af1ba8c55ef35e7e0b849435db75956ce42915fb0a8d049425d664814bf9fd7a2c7aa5865462a823f2522ef397327e3c962f8af7a055b1f9cc95c8787dc888bfdb612f609ded11d6cf989cc1da26e32ab67f9de0f0c9edd41a8a0ab6d16dbc917b692d7c99f6a26e7fa3c15def7bff90cf774239397791fc5093de7e225e81e5)
(pk 9 34 0x30e3a772bf159a276ca8b2382b17f4b4c32fa8d84188a92fe0b021915179cd2cdbf22708e6cadebfe563491eb6dda2de62b84058bbc850997c247eab2cab7e0b174535d7bdb41431ba2499bdd1546ab6dde66c8bc7a8a8d393b99a72e60abe727faf7b6ed82ba81575349d93848059ce82dbb0e0f0292a0b0efe89bc363f8bec2f3156dce6e45e1a93edbdb4b765946507b95fe40b436dbb5d2c95c8bc5084cfe1244143e1f1af15ae816364ca0a8720c3e3abfc94b28767247de36cf7a5c9f5e7507613ed0b45138fc067f8bc5f5f9689c2a274444fcd45a15743c143b2543eef1c850c6fd85651655b75edacaacd31fe2d9d43586cc27e0ec75f78280b7b4950243a1f9f22c45ef67b1b5e02d02ded12ed865e6f64b61138ca4af79cc7ac87409877b47a865cb6e0abfbe1ac80c6b97ebe8ef36d848c4fcbf1fe58fc3f5e35dd36f8bcd30393d16f32505121361c6213cf83c959c5ae4f5151245258787fc93d0ce46493045fb94a7410d58a48a4b74e7de13b98b5ee642080b20dde63d5b)))))))))
(br 196
(br 161
(pk 8 28 0xe880744fdfa9a1907b183d4ab080cffa0ca749968fdfa8b6749c29cbe5ce59a05d7cff09a3db724d4f8d20b10857798edac74f59e73b95be0e3fcbbf45f1203e6ecc93cdc15bc6e9f5cf74955728852e05d8a6ccf09f9df99e7db371f6766331e7c18cf978227142f750c4ad1854fe940ee315530a8992b8eaff75ed139ee6b2226dbcf713b0e3afe895777a35f99368c19e525c3227631f8a9adde4d2b038066f6ea6f55956830cfe8ff7c4d2bb7d166b318bdfc7f970389cffb52d4997b1e1cc3b5e076f8fc4cf35d1791171)
(br 167
(pk 9 42 0x25be517558cc150f3ca12750f5efba2b4f50606f186eb32f82b5f406779fcea8b22fc90b102c3293cbce06d7466f34ab30dd2eb4e4fc25be4eb8ce73d1621ba1d2ca753dc24aef797fb62af9e50e5aa90b178a84eaf78aeebfa76333997519cf99c8cbce5d81b5986e3f4192a181c47f2ce81ccef8d95e5f5d79c0d86ea60f3898ba5b77893d845a4e3c6ea3cbf01bce06ce727bda40fd65aca1bdde437d9bbb0efbaf12066c62b2966befe598dc5acef857492fd8e8f123945727a4b1d563534eb3126ffeb18e24c7dd92463e7bf99e92e9f6ce5e9395fc11bf85752ec65a8f00b79db6216ef36f3c0e5f55f9892fe86f09afd28d397d778ef33feb8b2ca15f7c1bd998c481e94b591fbc60f73c1ec91f5ddb9504c5fde686f3289a794bf2b88bb38cfca0d3b31cb9060e273953c5ae2559c4421ffbbe5cf17f25e6074a34e79bbe2e5b14ce95)
(pk 9 40 0x73745de5be337d59ef3157c6d9db72bd2e129d97f187357fa1915bf2181b3595ca7ba3372bde2b2d6dd3bc672be350995f9d2fe09ca52983d84e2e97886c8265a2ed250db5e9bc652d59a4c5686badb24f209db8bd7f95e57410afd39d2ee125c573fc0ec2358b2edf8577140bcc53919e4da1f22b036d7dd1aa04a60f2bc265f6ddef599c8483d6a4d85e271749fe5e5f86f9cdfa18cc8dbf4ff728d424bbc62f6783d7dcea5a5338928acaf41baf141a4dfc6f8a829e8f26c086245c65f0369da1bd5b2f6fc75ad4b504f6b78018b8dbe2bbea4f13a9eab69d9065d06b31ea432d33cd62482be86f0f2fdc42fb3715b6f69c52e032d1aa0e751e133fdb73aba5462f0c94c55ef256203bb65719a5d16cf3edf52d2bce2ba129db6ef3b94653bd0214fef7a2128ad181def22158cd6bf13dfc2aff1f58516b32719df78ea4bc9051633f)))
(br 186
(pk 9 37 0x2ba214f7e7386edb4dedeaea19b657aeaec6a8b21d2e713fa274c1730391c0ea27e5a23fa671751964f0cb3adf4f83d34eac625d3e7b619625238879a9b4fa5874260fd7c2e07499ed84a74111c5e9b4992884a705dfa97412a9e27c877291e5d35043aa31f40e674b61d707f475a5f15c60fc8ebf9607492fb3b16449c26af847973607c62f8dd3d728ccfb6b9552782e5e97e1e49a49ac9e9ea2dae06f0bea5a2f9275c23e6535c692b8840fbf7e97fbe9300f35a110a4dd213a8b34ee97ec8f7e905b3e580dcd857490bdd04edd4c8ca43e744e5d6751e937e89d285d5b93a4f24aecd78b7d4cf539fcbad729f090edb9d32eaf82e6bc4ccea521a4c4fb667526df2fa3c95752c4f042bba57ec2132183cfe8f49a5aeb9516cf4ec41cd97b3145a1d53)
(br 86
(br 137
(pk 9 34 0x2499de500e3d0360f2d2799d1e2f99d5d68f40f297e8193cf11d07ae3fe282f3c63a5b49b3a6f9b69a68de86dc838cee78f6e8bb675266bdfcf99d270aab3a4f29d5d6f3dd47a0d3e6642f1a7a4ec9bd3663133eea0d265afe0d5fd2849e7ae8dae5d20f2b19ee6ea4d3d2664dc9a67d9b38cb77d535d2cdd0613684f796b307339caf48b8ceb9ba4b9374fe8cfe6099e864192683158f43721659ebcb83d17c8be7df8db3fdfb8c8ba694e8db5bd4b97a670dd66c46741e62be5a1322e970dd2d97ab36dcbbb65d0184db7bf3fdaed60f5c81c5606c96ff53d5983f0984e917c1d7e674ddd41a5ccc830661e46f3a94ae01d8c7ddf4c51c8ba3d9e42dc496cf108be2fcb33ee8372f5896b392e9e884d54e236cd12cc59c42beee938b7a3ee09bbf69ae5ff19f5c9b38885052db5c66cf5b8663d19cd68e2fa7aba9a130f59e82211d60f793ecac14f26be5792b5c5f9a7123e7a4fad2ef24de107f3)
(pk 8 38 0x2cca79a9d9fcbeb42b35e0e746705b9d2ba6dd05d3653acdbef78b40cbe1b87a3a6767a418f5397c0e193dde69bc375f90e7f156facdfa6b05cbb4ca5dec5aff37f373de37eec16ca9a1951a0d669d9ac56e65d20bd898ff430064b9ddb8873e3d8f76f1ec5708e574de1ea8c74e57f01cbee82b6f03c18b67a15d34566b3696f13174667c5a7e15cc774ef27d0e6b1facc271e4d73962ee393c9c4c5d20f614993c4fa51066994ed75bd24a6211b51db1cbb94fd66bf3396e624181d7e2b33acc3f4a4d5309b5cff98a381b8f76f4d01b383c4a9e5407338751bd3b2f5ae2b728fdfa0f674ffa0cb40693840f58de9b5f65d6923696cb73383c56835fb96131a327))
(br 102
(pk 9 28 0x5543ff2f7679c9590d3e9223ad20c56f7f98da0f4998ba41fa2776fece8dab52f445698a05be9f4d4581ca60f19e2b6f26dd45afb9176a9f49e6d2495bd9de4e47aab21612971b53e56721e72a6394b2d86e6b49ba574c4f72b81539cca6c83347e074af3a4c81a4a7ccf4b2d459fcd6f7e43df27333741e073174ef445c420a225a2068b15d2eceacc8673968b57adf4fa681ca60f6f6d28b8824f43a9f09bde1bcc82edba6cdb8a799433deeed692febe429cb79cf4997ce23f3129ba41f8c47093c04b16b0bf9f07b3952de264499974906d129e315f27fde1a69e0bb5ec2285f5a7d7e136b8a98d89f89907b12304c6312aff13d845668b700d9d6aa623a59884cff4d1430627d19347e7d20c88965c54d32ddfc4f072d4cf164e8f)
(br 123
(pk 6 21 0x37c652e8320cd5aa4a7628e6e7937cd026bfbf9078b5e4ae8f39b098b18e54b957bc7ece97d3494ff3bb7f273bb4f)
(br 206
(br 137
(br 36
(pk 8 25 0xbabe798bf74bb79d9bcb03d892dcf8afcf2ef486bf3bf25a7e5cbabf49a6c3d675af850679a538a76117936141a763cf8c3d3e8bf9d1983a7ee581d9d2b98c3d7100daf2e8e314be5319c4bb84710723a5e2c1be24aebacf0f4e2d7cec90ae40b5984b3dbf9d2bd3fc807c69f2726c06bedf5a44e90ed73b6841649dd74e9d396a5b2ea2e57e326d7e8649aeaf44e9db9497f08fcba585e649ba79b138c1)
(pk 9 24 0x134b3b8c4b61d4996ef1d58eb33ecc9f3315847e65c336b03fa4629e3973c9e2b4938e9b88e3eb3d9d1e8cef393dbef989ec696d265f47a71418ccda2fc47ba1b928db3e7dce533a3a4f25314f9c505276f0ab2bc64741b92e88f2d04cef39e5de933b2e4f03cab472f589c459e757708ab310e84e338a5c424a666748ef38ae739ec2f34138aec583bf3a619bd1cfef331b131df88e4bcfba09712545c07b96790e9da5c9ee9cec90aef30db51c5f7986ec613e524bd25e795e29d2b09c41c1f5fce21355b5dc97a92e92783ce9caa9681c5393d9ee6e8da4b3ffb25c21434f4ba7db58bea72ecf874af3a773c9f4a79af44b67d77e87a5caf3eccef38acba4b36e92dc429eb37cea0c0f5dc203c4c903d7497e64b04c25d08769076be43cde9e975dee945a0a39be9615e097cef5fbcd753fc92d8bb2d36935f072cd2d99dfd490f40e9f4f16c21f3a967f27))
(pk 8 32 0xbe3a82cdcd6b783a95669723e2a1263ba66fb281e596ac7be814d8b59e77b374d97d04942b9b706ee7426f96f6b795e814d9ee25caf75cc5aba7393c823e57eb9eecdcf7c80ddd8cd752cffef1fd8cb4fc4df2732d0ccf83d84c4e2e927812925f4fa767f1598dff34e96a509293f068ee51b56f019ec1e6735c563f34e8da93250793dfb2a4b2f879cff5c8e122d4f7f09afd044fce8a826ce36ade7b728fe1e25f7cb89e0ee4c6fd498b6127))
(br 226
(br 56
(pk 7 27 0x45fd9d633fd3e6b158aaccbd0785b22625ba0cce3fe2dc8a0d9d338fb2575a7631c68e15a308e9e6b5f8faa3636baccc6598e6188e12774b3c32f33199de633cbb6eb798fde4188f8dfc83064ae8c39fbc83373c826cae5969e84a059d2a4b2fcf89ab6489f9)
(br 122
(pk 7 28 0x86d73fd560327e34d158eb2aa825ab3496f4622defd2e8b274f51c3213f8c5565a6a0c7a9c53b2f6fd249e9eb5d04323fcf12d7d04c3b5e4c6b2a17c9c329694678068ed738731b127a6a5b14f72f4b4e7415990ce23f0c8a9282c94bdd25fde730fd127c9796732ee31cc649a20b3fe5a633e974e64566bf5e8b6498fde4b93b7f9)
(br 182
(pk 8 31 0x5de52c5f3f4ab5e90b17a8b8fa22f2e4b07f349674f34a293c4e2787dc2556fc6a074da0d2cff31e755697417d450bece9feab7d452b8649fcf1845b331f98fc5fa68a123ad049eb31fba454322762150ef4ab03934faffefaa7a05bf5f17c48f5598fc322a4f6f52dd2cf35b88c6554bd41146317a49e26e33eb3a970c8a9c6e8d6274a4bcb67347184505155674877eb32798ee9250af341f459f1f92e4e674a8c67a284e68e197bccc9627a3)
(pk 9 26 0x5995ce4962c9967e6238dc650782b1398fd7e184503a2882cc40b8d171f9ab91398e59423e845734f5e26a4d618fbaf5d079885bf6c3e2595de674e36ac330e3e8151fda731fafdc6c6bc5739d39f782dbce68c9623f9852d74a7a15e3b56c7d586885a82b3e4e6592c9cc4e2ba4f007ba9715fcd9d491991dd21d3fcb523df976cd1627149682270a882a8857cb1851693baaa2ede220f13a2cba67f996a5b599287466e927a2c50587def685adde0547ce4071546461f120bfc68e28fd3d3a74b151b48be45646f20da68b275bce4ae3e8370ef437c763e8ad08ae21bc515f3a4ec2a3e16c9dc61aded91dfef9f1453ea5de66b96a595c94322a59aef21f676824b931f9cb9a7a00e89cd3506b7b195c97ca6f47c1516e4563f25198a9c43c232c30c1589cb1aeba59e45b08a71251996cf888924a5d8c9c27234625a2f3f781417cc3d24e63f0c8a99d0bc96361511756362b9c622e7de23460afc856477228fc0ea37bcaaa7a45028d8cef2451f319660e2a4eef11de32ca8b15c24ef67463cd474b62126afcef0967b3a0baec941078a2cddfe619150ae92953d23e22e49ac552e4ea37bccb7d))))
(br 122
(pk 8 18 0x2cc884e2bbc77a3ebe9650fd6ec148baddbdef14241816f69cb0e2337975c85d8a4bf21938cb25b16dc967e7254453c2a9327d78862fcb31398fc889c54964389d1c6b0b2447de6a0522f98ec8fbde9bc15c89def3fce726334090e199297ad70c90ecf4762a2b8fd36735567c3161c877b4d5421d7dc913e82c14989c2c3d7b3d161d7b487364cb2c3f4b19a3e249f5ca58279397365d389)
(br 62
(pk 8 27 0x8b927c502a38151cc7da191f89fe4ab149f9243c7677b43af26f82f791f02d59981f4422b4941a6c1866aa9719a6f09c6820f1489a8ba734b226aab6b98efd82db72e8b8cf738a5dfa830658a490c4d5a372ff6e36eb6cf5e73ef2fcd7cb59444a8fc443561dffcb28fdef82056223cb109c4322a82731fbdf378282dd4b410cacc547e733288a3e571c9f68c398b21b3ce2334de359644437dd14e7dea33de153e4568e587822e8a2443e2b8a82f319a8d2424e63f0c8abde659325aaa16e34b8a915bc1ea327)
(pk 8 28 0xf7a222b4f7c7681128982ba33b4593cc5a14fa683dde59bcce9ba6b3cefbbf57e9667b11debe15ccc933e1f44a2c511657e45fa7c86f4b27efc2bc1bbc9ab450535c59346e0a2556f7a08a8fce65de7185f156505390b75029bcc56b6e129ac105b33cc28857dc32d0b94b8cb2c2bcf86b148c761f723b1a1cbb1645912a727e078707a7c3497cbb3ee6a87c66f7a2ec3056cbbc4429b29e125963c468cbf07d473edb22a8b27134513a7daa847799af74511f782d860932c98c6628f7229c49626b7a488303959685ca498e42c8f98a3de62cd0fc8999fa92e67c960c91f9f0b6c2cffad5064f1f4e58711f8b56d0467264ba7c9e7d9ac54893bdfe7)))))))))))))
(br 60
(br 96
(br 184
(br 134
(pk 7 27 0x11f6da5bc5323ee6a5bad49e9b5d7ff01a19103bf5d24a16fde55c767245741ec233490161f72c1f9e3dee6d303e3c35b0c3519898f7cb3dee7ae22962b04240f7bdb6ee6df2956ff)
(pk 9 26 0xd3cc828792fc9c3b9feb84c0a08509135396c806ff3da46e9ec3d99baecca2d02fd87566bf4195e6c9a8a12c5ba3374a2cc734caf254d20a862ae51f96a17939d589bb5079ed74ff2f01e2a09cc7edb8ab945e142dbf21a9f06a8903c8674b1307ed642ecb34ea6e28347d9845c6f1068bf14b28b3983dca72f2d919865aa11579d5932db0798e636ca49d5d23a8a72325b4258582867753bb67cc69f2aae3b03c4e2b24e78574a5075b1c7681520b7ba8b5d56db078556a4e993a97847bb138eeee8a4086b9444bdb623b7058edece4293ca43292cf3fcaf2da25c6189dd4151ce585853b9493ff67769411c1a5207e1f165a62784e28a867ce258a71be92ae2c1475c26a47998be7d1f11cee2ac667159489f0282365111baab1df92045087eaded4362717919623e16dda0b6d02f622408a8622e5cc15d279cb42afcbe0f27458a864f3a591c322778f214e290cd97e80fcc0f458a97cf994bf2f897921a592510551bbef))
(br 220
(br 88
(pk 7 19 0x728ac87c8522d79cd2c3afd6fa7d77aaa918edb6c9c9cebcdb69b2076f948788f498db61935bf6755b8e719798d1862c8cccede9c38fb83cc7d29f2ebf865dc22dbeaa9e1a732b6dc9b244fce529d6649452cd33ee2c4914160b19281def4b06a3ca432731f93fc8d70625bbce97721a2dbf3)
(br 52
(br 246
(pk 8 26 0x1af0ef4f13911f8291770bf3c32e41b68b8c9a6fa2e4a8c2698ae4df46fc15eccfaba3bd9155cfe72b17b5d2699579926aaeb51e55fc516811a9ccc27b206fe54c802e59cd349a6f68d5f5a3cabbbd17618b2868ff55c5f0d8de99c556a8f789d59e1927aae8e1786957960caaed302dc091f69b9654cb8d9be0cbd9fcef55ec332a7cab9b22f4d3af084bf273ed3b3fe1935ad4a42f5ab7c0e194ef3c2de165b742ab2afef)
(pk 9 32 0xbf752da2f151d7913bdb535167f228d7288b1c43ca46ada6da1b3cd428c33b9c6cce351ecbca75560ec15d5d237c8f9b6473b6c712c59f1b68f835aa131c8a5a64ff17a11dcfb0b63d68d1798f34bde227982d8be7d1e214d5589e7b69b8eb7505e97b6a2c8807cba1396b612a22ad90f718774fef13508b0def6c875d6651698949ddcebcf33ee22e5fe3cc531c55368f39834ff223eeef0ce191547f99e79ebad3516beef79de2f633fc2cc6b6da6490a4a4331b106a591117f87e97eda34232a7b65bd6f89ee6e837bf05b22925445cc2a3bd3c2ad911737f07fc98c5cf09c0ae73c36d7fd3b8d2d69b9cc7fd8e076167f1094e8b76c85b499a43a8bd225f2322217cc4428bcfb34c598b1e6899e2b94d0953f8bc32f68e5d79a2d02c2dd27d93ca432737ff0dd660f1893a3c7e0ca53a7153cd9e8b55ad4e9ca51112c9aa814b44e1905c2f11f9cd1edea58a9891f17a39945bebdef4ffec30b4b1a7ef152206e366cb61bda73aac3d6699a8e699439571af113b9a8f57))
(br 28
(pk 9 26 0x33c94cf3919d08a4a9ca19c9f8f7167ea767d8fc2b52077f1dee6f780e4400b034fa0790afe84d43f263b627918d638e6adfa7f3a73ddc01bf803e58e3a9f77b477fbc75aeb21f7bc7a35397ecf94c360cbce318e442bf63aa56c9a70cf73a21e8892aefff6da6a058c33e32cdcb9e299f3e22cf4f8d3fb494c73485acd1fc975c9f8923ae30f73ce65a76776119bf6624f7e94ba4758cf9cbabf14143e5a04c6d36b82cf8281f757e0d8375d1bb3ecb51e0d0c9cc7e831523415950d6339f21b2fb2afce42d100c396e6e8aa047e731be18688967aef3900c511ab1b21a0a62e63414a4e91e99c3adee46c188da8a6e1eb6446afba84678bfb01a2a5b92051b41601b976d0572e703a7d8b3efdb339f7f9866b0c07a9b93c426a4bd09a18f2cddc889a6a9784559a91ba1567956699a9106b56a469ef6690fcd0cd4b6163ba900ec32ac1cf58e61d4d2ad1f7f8350f2b0a8bbf5a65841f8c9e4a47fda4b7498cfd1e4a2543b94ee4443630f5fa57de291f9061e776d91f0fe37ceae39f335d12f)
(pk 9 26 0x8f9a710669f9c686624d98ffce650657523f5631857ce657f39393f7b48fa6c3a06c4e7b310ad739a5cc9e67d6348d30cf96466354b4d789a7df132dfd0b18d31d65e1b8d09cda62b6a630a66639249e90c81a3ff318da607c68790aea4d3e71a781057b1a12af3a4bfa39562af7907bd1ec7fa1c1faf17ae8fcb28f592830c2217ce4a2f47c870a738bc7e87e1b4d2ba4a3d60c323e5967c617e726a7eac7d9f719d6daf3cef6b4bc4c77f1b3023dba8ff6b27daf3f1cb1d280d4096d38df9d6978b4e2d722741f797597994e415e75f3231854f9c910b9e4be731c560523e7770fc55664a9f3b8d50b3cffb3ceea3925adbe7151abf659464352f7786505f38c7c65219565390d451656a0f86c5ed31e3cef8545b0b556653f86e72e6c26c989c953aaef8ef3f0f17d9a7758add030cf59c85353eb3bf0b1ec5eab00b31cb51e3f492ced80d153effe2f6bc5494ba4f4af20ad94195689c9f8ea699b2371b3660bb6f7f98ee0196378d0471b963f12dd16b9c8fbcdbf68863f07fe89e96ab35abb4e8638c8cdd22a1d65e46835be7347ad4320f2919bcec6d37b577acfe1656d3cf57ca0e9cbae227e994b8b))))
(br 88
(pk 8 27 0x14b188dc625e76c521e4d674f961913d80dfa70e351587fb69f2f3aa833cdd3aaf48148f554f0ca03c290b469a69a5af198f5e4f3658e0fb14fee547a3b05e9256b279b2829a7322d08bc0e3f1202e36b3398e19294faadcadb365bd4d748cddc1790c58c67e9f12f24f749cdd318afd8c62891dd192726727d7c0f2ed2c86fb2fc8719bf6a365bf0dd4e0f67cc7fa636b30f494a487594e91b2ddc9f2d5dfa86a9633476245ddf4a4b4d2f94a7dc81d26cc1207109f65293a11425e6f0e4fc192cbc775d3a4bd6aab290a886f52f31e73eff3)
(br 208
(br 40
(pk 8 23 0x35c628f6848f2f222bc51ed0de70c8955a7d8444343f67c523e6722773392216493e238b34ef1349f276fa390dd2c2c162c8b9290c8079f225406a7cbe122f98288e15ccd054ff981a2649cb991a12594869a9643a1f479cc550d829944ee43c225a45139f624928e87c81778efeecea0b3e4d2c72842a1245cf9ecc238aa2c174f2916f211e3424668b79a2c62399fc919203f4925cabc961e7e01c67f3de93415e465cadf79c9064eb112f79c94ecf77e8bcb7559f6751581cfee5150f13e54e64937cf3cf3a79e70aa431ca949d55669a3cb4ce0f0cb50829111f34786449c9c8a8ce9f25ca16ce5a67ef7c9ff324942497b3ab3c28897a388f4a5)
(br 28
(pk 7 19 0x65619a697ce15cf127ce9e27924abb89254d444cc79f9227e2785223bbf86448889c167ce7fe41e13af0aa49124e7855292467941922fd1c8c85b7765b4d97ee0c2b6a15cf21622fd21c2c154a560bd25a97825c85c622a426ecc56b865be9a2357d67c8b3776207c1394fc181a546224e6727e6ff48ee151f3)
(br 4
(pk 9 28 0x414d052222558c3203e811a77f12729fe49361f0bc0ce69477f43e8d67b97aa98c7f12c7399f397518ed672449e52473bb9415d0e7a07ce33cc5346e150647cc138a86524491117329358e4ae79eda69f98166e104fff0a94b3d3b9fdf0657f0c91de67717a35ec0a274121a6d35e6241e927b06a7e2c0b9e191a60efcc160c4e42cd672bf9cd2d3e751956d11be616ac732d4251ef6d3b948a9ed9ef1960a1e3db1de6f3a4825e60ea38abc668286b9962f69b11f7032c61b0b6f1612f80f96d31ceaf3a499f56dbb04ef9cf9828688ef390d897f390a97bce52921d88fb5e99748482e7f6febc689e0e8a8b189511ff4c767bcf3f6627ba43a430a0d11dc859a732dde7e88e9f7554979c174f3cea454b52944cf23c9cd585e121e7e776279498ba4e4ab5e733ce3c7f1547422b0d3732f232227dc07c79e16f39e62da16195a74e5d435a785e885eb5e41e72c7208a4d2d0a7cd6072fbe780f9d676399ff39e6a5a60a4963d5a5)
(pk 8 35 0x25182cbc2841719b3be365fc75515a7479ec49cd59ccf801bd660a24ca522ca645e5371ac3604e277d0f9d4ef4f85e543b117252193b83b43eab3a9a73bd3ec67e9f39a6a6953746f22c2e9635a56365b42dafb8299a2d1e226f8a590ea870d2fbff0e0eed37537236d3630d3df01a7cee9a46edac94243ef67ed16651fbdfeaa37e6a65047e0d0dd3e859b20a7b41398fc3b39221861f8522b3d71be29b2451e27cc0ddfc7587afdb0b40bf871653235598494dcab3acfc90b6a9b8cfe67ce4b259424e6acffe73cef306a646a7ac6c8d3f38b2eaaf69650b25e45bf9ec32d5b0b11123d7af))))
(br 52
(br 256
(pk 9 31 0x6f9beb76149524caf68350d96969a7cb6bde7718ed334b423aa7ba4e4658e21c197bab478562c44bcdf3503dcebdfb0fb037c669aeab6d701b0babf69a40fd09dc51fa2cf8a82fcfba9f64f9559a690a1dfe57dc342b76fb445d176c5beff300fa17ed56356d9ed34bf873751b70523a1f378efbeb436438f5a2c44ca5b445dd1ed7bf67f10aacff7bdb201c0fa2dbe351eb3a73fc547ded9fdfb31ce63cfdebc509af6d8eb3ff47849d38a13def70b0d51e0d0cbf6d783b29bb4e33d0e0fdb2ee3bd86d376f585a3cd63ee8c30ffebff612638d6d3149dc0f8ab7f8d5e693731d186698388f8caeb570ab148bdad47e6b1d62f3db42f47da63dc79b2293de16052cb09aded38dba49e1947bab058247b0cb1c7b2a7f11abb0ccf0969c6389c3b22c8734d562c8fbbc55b4c9fe1a1421203e17afe5)
(br 134
(pk 4 7 0x2647acd39566a8f4691ded)
(br 66
(pk 8 30 0x59b91de8a3bea313f37f7a3bc0c2a3726fb44626e3fe1f7d69f479654c90ead86a3a7321bb7aadbac92bda13e8bccdd01a05a1f3a7811d5c9941e8d1e6291b329f3a7109b211c57da1f17bda3bd323f0c9a8a8b21579a2d10ef4fb0a5b14545e6c8b265b4ad46c89016643eeff7f0e74e69d6adea1f3508e595a96ec33be1232a370b5581414d51bce63d435451c74e7c1e4cc5864eaab5a9d3bf829fe3fe317a7d6a937164eaf355868d713d29787e51dfc3a346cbfce9c1eab5a9cbec9a449a7af)
(pk 9 30 0x9f0518b9f303b5a993cc34b2ada4dc79f3ed5d621398f3cfa4e4a87b0acfdf729fe3d60cc3e69d1e81db054f398d293ce1b23c9f148ff682869fe0bbe0b9e1915057b4727cf3e4bc0b320a05819a3d4547e2f22d139da48d052956c343b44dc0b697f859f6a1b2d2df9f182f927d8e6b59a767d9dc1e3aca5edd79b71e22e4778a9f318c9293edb2a72879cebc07c24ea5265237a6516fad1374091e8e43ab60b34b6c15de25d7f9b4c7782edbf8638ae4d372b6b279a9b8fcf372adac1643f0d8a6faf36e3492fd7f9b6fe0eaf659bee4a69cd9ab61602cf9b2e53977ed2d3755825652d21e7f6168b0e5151c7e9e6c9cd56dfb4b3c5e4ac2dc8372bb652190277db7e6798d6298e0bfac2da6f5b0df16d2ef082282d6ed2271784d85b90ec161b1e7be45bcc5114694a0b6cef2a197b053ba2de6e432a2521a20588c49cfe7317d1af3721adb03c55ee6440a2b488fcfb4967fa3c8b624a4695237a90bc3f5fa10377d92434c5c6734b67745a3a760aa51e19748fcfe2f6841ba592d6f2412a37fcd127eacfad32b36da3cc50d9ed13755a5a1c6df38582891ffaf35))))
(br 134
(pk 6 14 0xd4667501f3f5ffeac559a83d4dc699566ae9230f821cb6acd719858d351a7ac87ff6078a818779a8aef81e9e7d71e2189)
(br 176
(pk 8 22 0x40b1302292ba5ca2b690c948f3cd7787bdbab0c4aba4a77c143c7337cc473f84cb16914ff4192a1f29d2dcae48bcf5b1ee1b048763f0ff7506c2e907b947a864547e86d0f928fe14ee2b07643f223a21a095a4bccdc151d9eeb23f178fe13a2da4c2e9ce61f17feb19e1b3fce5843b0574c79f9199f0e9e05ca698aa58efa127f9397f9c86b3cf6ba7f55813528806e48979cbd3af)
(br 162
(pk 7 18 0x87e44f152747f28107ba4a49e5ab49de5d82f746a7b798ef678af0cb03745084fe1469c583cf3a95d11f3c5e1905f33fdfa2b660a23939244e97e7678cf993bc5e7b195d3a53ea96cf290ca1f7b5c9de27df)
(pk 9 27 0x35cdb3f8b69151ea4380e69242e121fc10760ab6f0bfc4d2fda50c1232b11ff2c34e8b9814ffb6fac945575816697d67579c67223fc519ad2a6e522d4b7f0f38bb6d39a8d3c3634fed0905990ff3bc5293286a14ff56d021ddd079c8bfd6c06458aef05be7036fe69a1f0760399310940bcc344cf9daa87fbbd2c69d2a1f56c878f007248beb37a7324b297fca5d06dded08ff0f80669d165b407dca63bfc32fb5e7af0487fef8345721e5a4df143f817d66aa2fa592ee86edb355686642a8710e1e8ff6d2482a4f55ab0ce52884a6b183c47cc6b15496f9dc9c32935fcc447960ec0ecd56640e141b94753fe84ff06be7ab3cd567fdf15ec748a849f66bf3806f1d64d27dc1d99e03e51f9c85314d158fb9dcfb72949ef745d2660494067232cf34e265d3e9b87a13e70b68b04f29a186cba3f22e31f3cb74798f09cf6c990ee49e7f3134f998fbe0af9ba84d2bbbe660fc30f943d07675473eb436639d43ca107745636ab4d24f4d3aa65cdd34e470190edb2f)))))))))
(br 104
(br 134
(pk 3 6 0x1ffba968d5e7363b)
(br 123
(pk 8 30 0x19d9f7ea4c3712e7d7c326795d367f5d3b91aba5f3a87bdd9acf3591f065786ece4b43e585d262b493c6716901f763d6852d82ec28de7fc0ef38b5dc3eb3969091d3955516e76353c4f2d3ac7ff7c637e33951887717b0c698e699b29bd261d4f338b624c0643ab69996df5fba89377773e5b98b3a99036d2f2ddca214f476df06fe75f6348f3ac0b69eff8c7f57e9da504ab5367dbe7f8bec53b5f57e6c9582ac5fc4bae4e33b1b24638ce20d)
(br 135
(pk 9 28 0x268ea26e3ba6bcef1ae7494f6d09760a6f179276e63b51ff7bf5925cd3e3f05ff590e1963965d1a7157567a2c572168f82b3f6c3afd67d78c5b09f074b683f310f1a3ce644671931e793ec6cf2a3de2cd0b1a58b61f42a7642cac2d71b6cb52b3e9ddcfafba2c2d87dbe8da79a48bdfba12b8e6370f68f969f4762b3dcea9215f1a4d1f2c8d7ce87a833ab6e2a6382135980cf6630a675fc54328b96416b86502cf099583ffe90e5bdc2fef49777ccb51427515419d8b648575d9f0adcc7f3239c77fd1f4562f02d8da574bc64ef3c83750c87e969f2a0ae2b3e854fc9856e6158fa0a0e33bab3d0574ee19359fd7fc48b63274b2d0978b6cea7b8e9fd8c2bcd98c50558f3a1e86e2fba1925f9937af0a844c2b99c5e839a0c8a9fd8c37226745922e950a6cbe7572bd99f0213853f65f9cbaff0ade63c6d2afe7c2f2ee3bac2fe75ae270bb70b70bcadca57359ee7f4f9d4af0a444f3b20c5b2d9d3f8d)
(br 137
(br 131
(pk 3 2 0x5bb3a5f78b)
(br 151
(pk 8 23 0x74bf641b4c564583bce7ec0eeec37216e220efa0d077f67d23f7e7d87d1ea497fca3ec843eaffa745fa9cbe13057ceeb9fe9247e4c42fce10a6a0c1f1974ff1c6fdca9f75249fae28b6753dd08ee5d1f719c4bf9a9eb3a9f330cc3d41a7c8772ba4ff45bdcbf1077e7d7371a34427fee5459f6933b35d34874f40d86e7729dca9e20df599d9869bce930d036cc5f9f6db6e4fef91a9f9e90c219a03eb81b042bb1c9f3)
(pk 9 29 0xf12fa764372a2c490d04af86e3ddd1b5b74ed7e62ceb1c46cd0367a0dd3a1d49bf4b39f7e5d624b3514ff50d59e3e93a5f8905d3d2fcca49b8be1206cae9b6397fb765a15d1b9d0257ebe871773bb639d5e33abfae5d0d6fdfe5d15cc71f536d7030ae6b0682e42dae45d060cc572de590e8d0ddb615efc1306be15dfc62ceb5d07b76099ea3e0d475f3a763ea0d7d0ca2bcc9de596835b657c997e0d04a1e048d07dbffd6787a1f76ec5f29c07365fc199d0700d3d5d29c876b9a746893ff7c4b32a053629f7cbfad8bf5f90580cce86b37497d4bf1b8a7db2fdfed72d2bd0c9d86ebe84cfed73fc937fd3d3d96a0407b7125ff048f5e72ef28c721084da3fe2bdf8662db3c03f9dca5a36cec0733d8e62ea0858e9e7897d7ecf095ba0e68df5f11f960d497d45f1b906df0dc83215f91bd0efaa3525ca2ecd0589d3b95e24bf09db8be9ea5818374f2d6b90c7718034b0ae1a4b5b8cd9d497767a765f3fc1)))
(br 131
(pk 9 32 0xbc1b680e5b6edb21dfa7fcfe1ba6d866cbb0978b6d2d875b729d5b21de70dc173fc68948d3e9d34782edeaf9e704163fe8d3d5fcee8f339d73a33b1af70fa8f81074171339d3c93048b5cff03ff36a0c3a1bcdd9bdfd3fc542bcff3695b5c17231a6710a3ceac446760912d8fa6d0484212d66cb5de73a9ff6a1ae34e75e1c758693a67bef47526f9916d8a4d1e1faf84d240f8c9627a0b3a7fafc0c569d913140c585ab54b66996e0733a0c425d8693dc8739d843a3945e555e2b084ef6612038ac3a73a0c1373fecdceade84d7d2d3d8d3b6bcd0bcc25a15614d97a4c369f9887a47cb3fcbe994f12cbe2c16cde4b6ca6cbe5e6b4c8da21150ddb721d3d67456df25fd3ce7f338ad7d7ec2d5a613db3d790fdda3b610d6d32d6f437154b6d0a4a0c7d3683b23bfd3fd3ca72f13f3b1a278da8b3fd262b3abdc2a4b8b9d85a94be2b3fd263ea2d06bf33bfe15d79f)
(pk 7 27 0x1a05423adb95ebf150d37a7b927f6bace7c2434ecaee90af2c06c90acae6849266214762b96e5574bc2b857c28d219fe5b8846b3dc8774b7c5727f4fd96efd4ec552e2dfb8d5fbcc560739db76ca5ab35d4b30c130b38eb41b8925bd39aea5bb9fd1115d38ba4d6b50f5bd4ecef9e4f0ca65e27563))))))
(br 102
(br 86
(pk 8 30 0x732caf09b6f3a8ec7d47bde45d840e5a3f17d4b10a37f3e63323662524f498547ec616f3f419698c66d635c921d4a6a6cd72ae51bcda1507270da4b2ae7f4e43ecb70dda5be7cc8da0ad58c9e5293437484bca6c136f91b7ea7d7cb5b69bd348ba3c0e738c0d9ccb615a83dae52e94998acd9c72ce4307988acff7493d262b74fe5d3dfe67f17792a79cde29d69c9f8555e788a92bf4a6ce9691b3feb99c1e52137489f3cc3796d9cdd33a3b03645d0c3ec539b457922e731d9f737c941e579681b296bba4264382624f3fd2d279e71)
(br 135
(pk 8 29 0x15e1b50dae8fcf0f4432a6789216de9ca17109ff33ace33f999d6b37cbe55b3cb0af6a130da41f30733e2cee731cc1a88d62254d05a099d969a733cc357e1bb699e7fb1133adc7ff3c79cfd5956d905634da15099d99d06fe9dc8d2324069533c94b4e69ad33ec43ca6790d2d9d399110886b709b78ce67e77c40db51f4f35d63ff9e9bc21e7e165b87a674abf443925befa799090b1f4db25672b959fd74bab535b6e13084562ba6d7872ecd6fa199f1e9bdef04aecb1ecbab5cf73c627)
(pk 9 32 0x984e49762133ba709ad660339db719e5987cdfa5a9d97f04968267cf0dad7acc657d5b7409f659a0abcfe1a614b3aa909dcb505b71a39a5fbc8d2365890af4d82e5dbea1b94e42cfe5f39cf649f1bf0af3db7090e834b50c37e3526e56d9485741cb1b7096bea433f86d8b74b3c2471f323609f8563f0697e264bf7ad48257389fd2855ae0d035dd2dfaf796dd449e996f58c6f45f929ec6c2c6d1083dbebf1dcaca6d77e912506cab762b7a4b6db70dd265f4a3127862d64f8d4b02bf5e965da643369c68746549cf4176b9d35a7ea49612ce0ee96539fa3ccea5af845f4b8b14a3fde2d3b84a599d7f346236a4e081c45fe15eb70cd3db62b6b83cce1b8698cc21cf58d10b0cf4e9d1d9553bc6bd3cda46e33d969676d8cec21736ccf1627898872bd2dfe33ebb12583bde13d8b5cfc0f9301a4a69504f4cd88b77b1febb18a91ac1d35ae5506b53a63e9dd268f2f969264f5847a8691959b91f3a6990ea4ca76fa5afd4989be96b71acd7bb94e97f515e971647cd6b8c4a9f926ce042c66f494d94cfb3f93d1ad73d91e663dfd56a072d49a59f27)))
(br 98
(br 166
(pk 8 31 0x444cce4f410188e121c942486967f0c83d36627540a6b185aa3d561f252520b1e1d9bafcea651099c873dd6b349a9eb37550183d15777193d6a5ffea6f3c4aa4c663924be7136bf257eb3741e78fa7d93de703af81e0795e08571f6656b0fa0cb8c50b1dfd3b06dc663f3c58579970825e7365dc502514595ee93f93c06629b07864ee814d3ab19f85d9b8c5683339ad3b0ae947b00e064c77fd18eecd8ee9b1263751e7c6774b093dd3b458a3b82aebc6757fe42b84bccd5d019ac552cfe0f03ba49e521d316353)
(br 86
(pk 8 25 0x733419339294ce686b4a3cc5d2071393cb7a917719d38a2af92ac505e9054f4799eabb319a762e8a0b560f3989d482a50d62b1392a727e1ac9c73b1a08ae9df679d31eaba3e917617493cc6694864c62b2717719fa63baf3c547ed845c92638ec1b478a43a76335d6530c8fc549bcc3614cd75a7a1b90c16ace68f2d675d24f21ca617658a4f748622ed90d04e62ae44e5347e337cfd6f9bc67f2530fc9c9ebbef19e2b909c674247b1fb4da7219f99a2fbcfbd2ce5fd853b7483c0e624f1987e4a4e1364d06f3c2b67a6f23647c93fdd6df18cd669e929ee9d8ac71fe15c7262b699587268c3613c43c8747b4357)
(br 56
(br 134
(pk 4 11 0x4d56d0d8cadb3bc251ef17b5beab)
(br 214
(pk 5 16 0x16a2b3d87e1ebf526733a9424c655a12214a39e3de8d586444ae99)
(br 174
(pk 6 21 0xd62ae98a764a0af60a6673222719d929aee34cd57eb19d164dc931a3f112a4f4ffc877e54c811ecaef3b3b1e224be64c2b96a4f69)
(pk 9 36 0x4f40e9ecaf5d01b0b25e4e67633291ce8856c63e938537997bd1fe79321dbe40bbc4cc9f550cf2b99d35efe4e7aa9c95b093cfe33290b0d8d30a4c6d1b482eb997591932eb12ea5139260615f54222d388da5a6f6f11165de46c8705704de4e37ff0619a760b1eb684fe73baa9c38d776de46d693a715397780f3a2ed5f898d9e27f68487cf1fd699371beef3e8aab95d298cd0253749b80c57c2c4977c7985906fb493da169bbeb4796ac2d74ff4d31c79dda169b93cb2f17550cda6e7d0aee9d26ecf21ca100b5644ce5327dbc15f214944ef6ad25931b350beb4791b679d3b4dc7d6c863417b51bd1e4a5731b2363a7335d69371f40cb96329b8ab42596a8513743e47d26f7a4df0b2eb6277679fef61a7ef5584f27e7db391c9fcb234c53e4e71883e649b2b500f9fcc4ac9f4e6eb0fed3d50aaa727e1f6058e47f3eaaaada059a681eaa23692eb9921ce6ac43bd8cef2937b78e73be73ff6c1da7a335f6344f46d8a9a577b52cb2772501bce932249270b2c69e27b1f4924579d925fc492bbce6999d7494cc463444a94c674af90c849817561939c7e96de9ee04f92eeba34abdb47b7a9d9ad2d848b91b1f83dd22de6517198c26e63d3768414cc4fe2c7))))
(br 178
(pk 7 21 0x2944738a270af91fbc8c9dccf439b47eba6b2d7499cf719a3b066a5ce508fa8ae44e3fc61b45087f8c8ee2c1d9a7057269caed0a1b09214ae77beeceb3c879bcf5b4dccfbe82b9b415c87e4f7dc63cf738329467df715dfa227e5f7e59d21c94f5afac77553f6ae727d)
(br 184
(pk 6 13 0xfab9145907911527bd9cab7711318af91c3cb11525713a2d1ba97ca3b0ae4a577bf93ac2406812798c9c99ab9422fba20f43ef6a04af29da4ff)
(br 176
(pk 8 28 0x20d8f925b3b5f915c55a13b84c8b8856a1e929ca9e7867e5ace676259273841ee9312794846ddd6a6b15270a8fdca237f1a0c6d2533032cf9a775584b7eae18eafd24a2b33ad23ea7ace93cc453199fe4f0fd7ed0c91579c0e19d4a52731e78ae44c6ba15e5b421e9577725a99e7923f13f2d421faae4574564d9622ce22bb2599f379394b2fa7a3f55c6d6f8af8c45574392e09af1ff92224c64589c87e962723e8ec3fc6c23bb116cf75edf392b93d4c4a2a444bc92d3709c916b436f6e90ee7e632a4a4f44998abebc5772ff14da4a1)
(pk 9 25 0x2998894864da0c313888527a59fdc82e35589dac2b7294731af3694e576f9fc669a0f2a13629b5ce782b908b90a6d31fbcbf1baccbffd1578e3b929615dac3695064a5569bd759ee4f4a273fbd957d54111e9ccb5d277927b9248b0ba5be6721c57f4667f0ff1cf404dff52c9e834edaf2949b8cc4fa10d551fabc599c868ec7321dce7f5f56f6f845cd16ba5a1b50cfef7cde39ed93d82299d9eeab83d39f90ae8b3b864c741493309cfce429ae4e4f709ca182b13955c8f9590ec8ec3fe5fc3d77c9657054daeaa5a5ac926f6182e84738161496f8ae0ac5ec47c47c53c0bd8f58f6fe0f4def68b22bbaaaae0c3fac0a279e8e8f66d95d7d476923d6f383b0955d82c7ef69fe0cc8a4db15cbaa8aaaedf9a257205994d13b0c93c76cdb1393d8cfc278b37d8e7d08c94d01934505c6127d63d505aee9399dc32c47e2a53b494214a2228614dbe4e42e326f7f10dc85329a1ab9c86515579a4596d58549d5537cba2833cbaa9ef19ae8ae3fc63aa9cef78aed9ab33dfc144f37e74ff)))))))
(br 112
(br 88
(br 54
(pk 7 18 0x490d46a5a696e0f3f445de61a6a1250f4927155ade5bf76284505330ca76f1204810f53e96baf38d45bc79299e6bad6e9d2495ba4d911b57a69f6931414868262734b4d3b9f625ef7891a69aadfab7ad57d49bc5ef5ff2dbc6493f)
(br 166
(pk 7 24 0x204b7869cb26b93633542f6652df3d6755b2b217ddce6c2197249e37894efa0b56409252b6417eb11a2928e1f99912c2c6885ccba4d64a92fd3f54e8d7dd8eeac8fb7b88d7721b3ae9c273067242abf3006f37d68d5de75e727e23653290ad35fa30d9d7ff3b95e9a32a0cc6638d6c885f5f99e6a74c6537d4ec156e14eb5c955bc41c15fcef)
(pk 9 35 0x29292c69d0aee9f67637cc93715f442292b0533b1a9f10c9072e615c95afc66c2c79d38a7d2de663726fac3892b4de4c56fad8d7d07053329207c6615df4fb9cfbc83675de29ddf3f7a4163534e48908928851223646f10f9a17fb14dfc4414894a7fcc77d79de713f8ef6f0fba3622e5669afa14bffa04137749c4fb6bd6f3eebe9fcef6fa34252f7649974865226977493fe071488d95649a6637a6c82b97ef594cee09b9c3a0de7b942fb29d41b081f39579288f488517e62b5bd7d3fb38e4ad6f0488456c29a9f7bd1724ef559b21ce33dd06ee4a42c42ff40fe629bfea840f0c857c94c15c9c4e60d3e9b24e4a6b78cdf6143e641b19c4b75f53b15cb149bd074694e9a42cfbc216e361314b1ce36141ba7cc9d95a2d9f0b07755b5c86f3c617fcd9c0e96cf76114320aa52467454a5305fd4f9cc8b59c91db3924a3e21251c23ef93f)))
(br 90
(pk 7 24 0x3c4e6888cb23e7d88c1de95e085fa7747f67f7bd34249445ee534ca3429bb183b8721b6cc470f8412bf0e80fbb91b66d646870ec5dfcc7fabc0fe9d1e612ce630f7d9af046bc99a35a91dfa575bf633a524bf9c45124583)
(br 78
(pk 8 28 0x469583463df4f7090acca35b3b6e436bbde88439e9a965bba41e1941b189b1aeff1b0b6ddae579f6e9491ac3d39cdbfe84cbe7f98925fb7e3bcb0f1dcbfc60635afd666ca4c9585b3a341af3a45cb526133bb6ef1c6d7db388fd01bb9f64a2b8274bdc8d24eee133d2494da63099a090f51a776b98aea5a0ce733b6dd2034db51770a6a91422db01a35bd21b6ec725ef3174a699d9e8296529941bf4a82b21ba4cedb9fd2dfa8ced06cf3febe90b24ca95b18416ab20cc6c88f6e6638a0bb54b6631e9fa32de84b83410991f255fa34af6d950187ac6ce0690855fcc683770ab8700d2bcff39bee4c29110cfbcf0522ee7f318865654c2c45caff6219b53b0ac8649242a114e64432bad04b7254b1578dfadee7dd25a49ff24b4953)
(br 114
(pk 8 30 0x12445dc75b3d36e97d047594ea6f49afd32f7b082b139b3ae91fafbad7182cb112a05994691675ac733f5dd247ecea696bd2164d517b62ecd2f911d68122edb3dceef7b09acc6e63f67457bb249b53e058d03610e5b9992ca2e8b3791abe96e2af691756ce635e936f35ef052cdcc687d92a04e75991746f76f7be22bee9934cdace82c588d05cb2bc39174080d32837bf47591b74a6f3126d86f7b3a8b1b76ce67cac7eb18a23450536afc9456fb90b4fb6ee434992119eb1b0388793b9883cf72974bf4d6b583)
(pk 9 30 0x36f3a5f77667a4e3469491b8535d27f7ec51510bbb92beb1a0ca749375328d194d34d45a693f88909c39fb9e077ecb70ad2f2128879d7a7c0b6fdafc47e59fe0b7b67f468a2921159bc7ec57120d8c2cb248483cf391fa8b63fa80d84137925b959fa35494a22e2f7862590b374fdb9ba5342bbac2ccf4788a6a7b05b49fb4bbe4f5691ab4c45df749db1246bc629ee0ac5520a94fb0507419cc329d8845664da29d19de4e42b5e8c340a378da0163fc1a0b9d8d92155d4308724d68c329bbff96f882cd7bc33a7fc6c9db24ef82bf9262cceb9dd256d082b0350ce1cffca59dc219595612dc1e62e93581acf3f97d92dba4dd253a35bec8b925dc5c6230f9493f98ba584e26b233b1111789fa2df5ee6745b18c2b43413fbdedf4d1122ec26c8d971b32b3a31e763649ee14dc7a7739c76a733ed098e7623af74f76c723421e4fccf53)))))
(br 114
(br 90
(pk 7 23 0x430be2fad3f0f0c8ab08ba93abf49d2ee7daace7252daba6b3bf59579610eae569f29315a45914216c770a4ebeed111673bb1225bab25aea68face9f59a08849e8eac77ea3496d3699617edd17e7c1c96824bba53b5c75a3cb5669f617712c8d2eaaacf8d663ad3fdd8c6639eb396e7535949c566538eb109557d9753f245)
(br 88
(pk 8 37 0x6f8ac61be28ca3acef2c9562e347a0a5b18d0b6b5e1cef1d6ce90eeaf783aefa7c50512143a140af0e3ad9bc695e0ae21ff14ee36d5a506f1d6425d31e90be2a57d69906b39cc7e525b94c32836d83a96cb252360d8d9d0236857bdfbe40198b5def6741a967da0d9caf098da3ac0f9ab5296d9c5ffc94b7398fca6197edcbf6cca701acefdaead42a2293b8ea9f7bd3791ac517c86487bf23f4ba1a32a6f38714e372549af9fa930de7dfb0353e1e885fb389dcc76993e9b662a0c96a75ffc3f365107)
(br 174
(pk 0 0 0x0)
(br 160
(pk 7 23 0x1d6cf1a820d1286cf90d669622e96db90f7d05d49b8dfbe5ef7484cc4a41e71057c80def4de1ffd7f91571bbec29f3ff38ba5d47d795d66e6b38bdee9611ea6c260f29419249775aad2fd)
(br 86
(pk 8 27 0x672ea6a5902be946d0ad0c672f818bf9e0072d3426810dce692cf4f57f7c9b05fb19c571897dfcbf40f7bc7eb0c265f30c769a937ab88726339a61d3f535fb0f5364d075f4100d0c69b11a61a586d7038359e8f66e826519ed6a70be6d2b33d5527c25be9adfa622b5f417d99fdd961b903a059fabf5878e597c1a8f47df53edf5afa53a641bbcf3bb1d2d3bb194fb05c372ecb43a863dedcd36ba7d058502db2be4c4d5f4fa098cf49f30cd922856ab9c8a55c0a1a4386e36d2139bc3a49ffdff89a2885cdf42183152ec1cabf495720450265686727e0a1a6273effd99ffa01e5afa8ae9254d586065d96e9252530c9f683151b684c5921cedaffefd67b3)
(pk 8 27 0x17535b72595a6b6e0167d81ca74d2b1b0d9f7edef00ddf91a0b17791360c5694e6f790ce76e724a7e8324c4a5d2c20f38ad5fa6d88456eed3e4a7d807e32eaf9ce42dedf1b4d17f6c94beef81a4ccf5757d4d49bc690fa35beeee0581edf6991ae2468b29a0d599ef3497e5d92a4e7d9c967580ffb0f3e31f732bee96fbf64a7b9c53e4f87a0842e5bbb6ff46761b51771c9147b7760340b7d1db096ed37850b688fd2f9dd24e646cd1eb7bcd307632ebd5b6fb6cf68ec6d0390f57))))))
(pk 8 39 0x490cee9d3b376701bbb34db69a095d6da6a0accac5398fc15ee4f458a8338b79c3ec5bb95e8f3dc17358da0f6113ed4d7bf4d884fb35cad05060ff1c9c90fc4cff0a3fcb16ec42fbba2d26962409459595339382b88927fc5a76f799d2c4e83468347e891627e4b572a61257efd2cfb34c9e318ae6e8aba9243fec443e752d75fa750b69d8fce66755a929bce2ab506a5116758c2a3b1f4633ef23692895c853ec8a0e4a4c1c7e92a48ac87c8caaecf)))))))
(br 68
(br 134
(br 114
(pk 8 29 0xb0c99353d6bee00fec32c7c767b6a85ea14de33d8647c9d9aa30c062f3b80afb885fae9c3523e779edbd6284c2c5a2f35eede7199a747efb45e009ed1f40b6b9b7f788f8b61aed92ff617c12b27fc9afa06b2cbc96029ab5fac7be5985c76be8debba3f4d01e0beb750caac0721fbcbd4ef19595f87e5eb33fc9443673bb7cbe4d95290c8ff5319cb4650994929dc5f5600f21fa22d42fba8607f4accbe470802c2e488cea65581b09bde5433f383ae22fcec01521eb3bdd4b0c657b1cf2f2fb23abbb3683d6dfec8dac2da156de723e6dba806347b46805be8e1a8befb48f948d669377c949bae6fd58ce8f3d)
(br 104
(pk 6 21 0x4c4f2f736b83226f105bd089f4634e033d4ed0574d33fc63f50b99a34c0589eefcde6f5beb559f5a6f8d)
(br 102
(pk 9 33 0x18414ea52fa90e90e597a079ce0d048345c826f64fb0ea1e10182e7b094bb9388d6e62dd4a6c4ee5a23dc4c441c444709ccab13079fa3c32b7f5c10f0ba4fc079a8f2dd36993d9cdaf04963af642475734ec02eee3b0a513ec0ddcd4347b38387c306ab2dcda009141bb27da6ceae90272f0a3db60f932688fa2ff2a290560f4bb80e5a36a3b4b49b7c7fd7d2c86755d43e4d7791f413db6d7e4d8e9fbb0d1da4c6d46fe96b97c7edfc21f7d971177a5ae9315218753d099930adcc2ce6db5eff1b72ae62bcdf413f20f097db75f9cc3dce31131a19dc1e95e73c239878d6c6a42e94875b741a6cbd434b2efb22186e3f8ec89ffbe12cccbb749aa96ae96e8eca4cf33ae7ed283a721beeb1543479dcaf6df648929cfde3993db0cfae4c3d71da3cbed71aee9fe26e0fbb03d9d56a316c25a0d0cb4df675d079dc97d26a7f92b6ef7b5c0439b084d74d4665ebded75d66d11daadc39d9931b47fccd3d47a0c9b7326e30ca561865d70e9fedb0a87baa7913709bdaf6d96e832ec05a1b9376334ea05a3b3f1b535b7647c8c37b35f0f934d7e12ecea7b4b4d96a64eccdedbb43e36dd64d1222ff8d)
(pk 9 33 0x524f1d3c763d69312fdebf47a6c7ac26de8fcff1ef713f60da7aef0cffa2787976e4a77cfdbde7fbb83d9abe87e7fafa4b879de0fb2789694a586b2e0743e47ddd93dfbfacd7bb247e340fd3fde960f42fa8c3db72d2bd1ad725418565b4f3f4852d3d4d971ef229e91b4b34c6a0ea41ee84976725c45490dce0a8383ccc96df3990c489f3b20c3f4f2252ee113b83cab09681834e0ca855cd48ccf67fd366b17c3d0d6a6717c2e8d414bbf49a47dfaff0e8e69ab457c7887744fd71be1ebf6b93cb5e73be11f63f17ca9ac3afd2d2bd6ac27be6848ce58430396e7bf7a5b096a7a476f7a3e837b7a467e718089e52eece7722983ab1aa91e0ffb2837592e02c6534cfbd2649a3e43e9bdd98c324de7a4ba7a8fbe91d9501ee2834ece69a0f54b08ab1fb4f799aadd4f15bd1a6d))))
(br 149
(br 115
(pk 6 29 0x12d9c1a5db651b5bd35bce3e96aac0ea37991c470081ff66f9584c3e8ae688ef33a8f5efe47f129d8cca5049e27)
(br 114
(pk 8 29 0x17f9753397c2794d4b6972b39dfa7b80dae26f3751e72b4a49b156ae901404340d2e96fcdcd7ff2ed3e0aa7052ba76525e9c5462f721e17797ff389ce1d2f8694efdbf43d5183c0eb501b5d34a8ba9bc8582f78e4d6d78fa3323bfe1ee83cae9c894b9416ce06c025a1e94e077e94ba4e2bf4dad659c9f988018212ffe5d8cd7e3ad3b35ba4e2972d5a875364be47b9fa21196e653)
(br 125
(pk 5 28 0x4ed1e8296c0eceaeacd7e3e94c7eb57e9f66779c272c1a4f4fa683dd93aa5ca406a257)
(br 112
(pk 8 22 0x1a9b1a84cce5ea2542255056a9f2191b2dd8598e6b41a6959fa753fe27e7d568e5efd2dcac67d0aead488cead5753e8e964d75616db9725c2f2b0d0bc8e0e0acfadeae8da69c98374682e2dcbd2dad45f7b6da0aad74b48dbc4d82b51cf7ed099c54e1dfa96d8fc92ee20f01e1d5f90ff451cad19de4bd559d5b662731b41d5b063f79960bf92a713581c24f75329)
(br 113
(pk 4 14 0x25d16f48e9f0990cf73abf5341e531f85)
(br 119
(pk 8 27 0x20af9ed1e016ca36bdfcad53639675693e1fc56f3faac0dcf8fc370bed74b9ce57ade823f5a84c03cc69363509bdece90cbb29c577405f079de4f7534d07988cca49e0711dae82a32ec24675aadec4fd090f7bdd925cfc0346fce93d0786f264788e5e6d28c377fc03099ff3d84b7d328d416b8380e0962a617a5c26fe3659682f79fc3749a7cbb6747e1d3fea40f3df3e564e73036f25e17dd469fce6b5090cfcb1ce7ce4f39757593bce5ecc5341e1d0391c341d7223506bb398cc36cdbdebb2ca7234340eb56f51)
(pk 9 32 0x2f01d443f20e5f272441ad316eff8a60eb5114f7f1cbf81ca7e7159d401bfb3a969a2f3302fe4e7019cc565a4f7f9f1b51a3ea8e5c964b1f81afc471f8080c972f9f2ecea4fb39adef2fb3a7f4eca69e136b8061bd1866cea8ccf6f041a3e74ffa3e3e8f5b7c5eec86e9f09ecf93dd0a3875d927f3a0bad8d4120d8807a7ba765dcf634bcffa4de20b94eb797cea7d9b413e58197dae36829ccc7d0096cbb5e7c3ff2dab6a3764172f86f1a13410713e9ef62996ea35bc0ed74127f3a564e0a6677649efe440d9ff5f94efd4b68d2d13c1c672e3e9cc563687aab51dd25c50780f0fcc44a3781b0dcff8c5ec7b673eceab3e31098d79dae1a97cc5d49704faa7caf29a6ecef56ca704eba0a4def2b2373a4e735235d483c170eafc06829b76526f797cce430bcfd3574a6ce9691c3715084c1a7303b922bd)))))))
(br 133
(pk 9 30 0x264584c045403e504e2ab15c1e9586a6efc471d1a8cc2bdb6f9e213d70bf1eb9f3749c4d62b84e41bfa06cece935dcd069db6e9b3f835ee5a2cd0574bc132ae6343f7843a83bf5214f1f789c0714e10f45d776dcce14417763a6dffc3a9bc6d4ed6a7b8af2b61f320f497ee2292114c18bfc2473dc56deaeb99fc3ffeb585f070e9cd367f45ba40c330924ca4c778884e6f70cd0670ef37ff43795f362342ba4e6c8d96eab3d8d4e21e979556f4df335194cec8d7714fbc83bf0065efe46835ef3ffd47bdd0cea4669b05dbe2123e8b5181cd7c6bccb795ad477de9751caf0f53b012a45a0cb4a76f5462b55bcd260bd1c75fa2bf32c09b9ac14e89529dbffa6d6f96bf22f97e85ebd0d77a039984c52b43584c6cb8018b3f9681d1c22e597818bafe1a0762c8e3301e122cd6972395c5d4dcb29f314a36d45e9846d5bc6a7fdb6335d2a4700e58db4b6ad5bd03f485f979abeae92d30edb6dcbd0e8345723a3406f36f4243d4b9fdc4fc5197e54a4bcaf0e985fe7f1999d3b097e85e7e473ddbd5aa5de60d2d43)
(br 131
(br 119
(pk 8 24 0x770a5d5e136b82c8496a1efd039d5340dace3c0959b5d34a40f3f2d5ae3c2647036829d80adf2c4b8f8b3f91a134d4580d04257e9749bde29610cd3ca36723ade479d534da33c5cb0e9cbd72f11c7e9a755f8f0e9f0780f0e94efe36a6ccc4b970b96ec25e99c565f8986e8bce92c4bb3675263f0dc8f854c011171f378fac83e59aff4fb3381e569f15e67be80112eaad323d8e4ff9d9d004cc2f37c4b3b463ac21674da51bfe2bc7b678b0da8b0dd3ca31ac35d798ea301299ff7ebce0f1b42b8b4deb3b5149d34ec333180b39d668cffc3a8467fd1b68fda31e85ea67fc9fbd0bc4f5ac6a2cfc27c68eb19a3782db39bda319feb0086980da93f168e06e02a317bab1)
(br 159
(pk 9 30 0x6b2dc1f47a9d35fb129c174700659d56fc68335cd75a1bb3afe6bc98bc9f8f5192e6fb5a8c3741bb2adade5347acc175f002ee0651e1318982f5a9bd618d476747584c479b6a6b4cbb29361674b6b7c3d099ee5320d89173ec5f2d85eb75bc4bdad1bde5acec831ade75a1bad5bea3764a74deb7b0b3a23a0cffab6ce91f6f94f1a33adec6b1499662f23af84ddc23cf97caf5bd6a612ccb5ad2daf11f3a53bb31af7fe8b5d49a037f4f017c67fcbe7bb3a127fe538856a5b80ce9acd06fd278788d1acaf835a46af85ec49a7d14e9e333fe7516f833ff2e3ac6b18908cca79f08d86706ee3e8ff9d6751096fe71697c5a0b8178f43795e932fadebf2f674ff96e1e3b8ee3bc696d5a7ecfa6296c1714f1bcffdbd3a83cb74f884bdb50031e12df7eafd359d2f81756c7d47b116bec6b336b9dcbdc626b1cf98b3afea45b9464f6177165329d8fe6651908bd0166e17a383cc426038b)
(pk 8 32 0x1882dd8a4c06178cdfb2e6751a6c4b5a3cbe8215817632d05d9b9b25e014f5be7779e58c608acfedbafc4813468dce8257d48be7d33b84261443e25261303bc75cbf1dec62def14cd3a93d3e3f45a8b12b3961456670993db76fa68b634935f0171532ada3dbd018dc00daab67793cfec427c6a980be7a014784169e2b2bc4cf750b1b329c2b7cfed76752e47e39f09e27b595f665950de034794e0b968a627a2a1b34f4b72c26d76f59dc211a1762d741b09e78b19e5c56130b7e8e5f96b0a34aa98b3aff)))
(br 119
(pk 8 37 0x3d869763421c65abbb7c6d4f4ff9744c7e068ca76a3598ad56831d6597d5fb0f4ffa8c5e5d83a20e7d7ff566b50a84aded6f9be241d15c579d20e5b0d389675ac74d9d59aacd677798bc578b03abb3f1e5dc6085060317b18db59c5674cbb1fb5cbb6bb285617dd0d17c4e581ffbf0ae0e7c26db599febe05c358c0364c8ececf8dce9802320c8e83b750c2ba6c02c69f73e41cafa2de6339f7647e7f864e6ba968287ef4d389493dd20f3161)
(br 159
(pk 6 21 0x47fd962b9cd3b45bccbd4f81c7f35e0c325d7b832ea1ba6c0d4339cbf20331389483dd2c24f63)
(br 94
(pk 6 23 0x8313bfc95edb25c9833ae2f117cf89cbaafc8b39ba9339a76d739433bbf56be67203499cd376e19f95a6fa5e6ce7dec20f31749c4a51a4f)
(br 69
(br 102
(pk 0 0 0x0)
(br 114
(br 111
(pk 8 35 0x9f059b3d097bd04e6627f9ccb2c6eeafc06f2972edb03eb1c8e1b857bf00aacbf931463f9d2effe5d4781b38ba4064deb71ea3a80d89d30796b09cdcbff81d5612b529cb1ccb7fa0adb4e4e4530b1389ccbad4e46417a4a60a1e4b7d8e81d2859c8ecdca72bd68ec8b8a071b4b73640233df70e1c503645c0fbd1ac3dd545bde1c376970fae27d87d8a423ff7d12cdb414741e3d5fa073eeadef3ba09cc32535f0539258a6b055f0570e7d8aece8b2da539ee2b4b884bd238da82530c81d6aa753b)
(pk 8 30 0x1bebf0f159c24af748ae33bf65b5cea2b0ee2e17bcff005d25e99c26c4078a8607a2cd25b0a38c22b894a5d3b3981c325307a152eab3df912fc95656b53894ba4c4b42673bf7ff8ce5de4108a4be4be15fb223dd236ccee6c8280a6434564575582a3a762a8423e4be42bc687d565d92bc16cd321adb7e8dd82999d9594177ce5fe390d0f5fab539989dce24719ba65c0aee0ace751b4427129b94b8b72b02bf48a7129a5f0b004d4338a66218ca7673eec152d6a50597ad7612187a21238add2debde9da7dc9fe53388652e736b05415fb6ce219298d402df6bbde9701e2a087a214eca69733b172733e7f9cc6e0703))
(pk 8 29 0x3a5160a010022baac6de27f05716de217eceeb572737ff0e97e3e81e02d774ad4e6e44e3559ee330065c5de4653b0394ce201bafe132de5fa4b958bb2f6a0dc577f906860d25e682cecfd5e8da7fcc41709063ef4877153d563b998eec57104b981c5a36aace76f9c5041a62c2e9278cc641ff3e8a16cf714282735a803c917039b25baad0672558aeec0219bacbeb7cface8a7da689316593789058d3dcab2b03a0b9399ccb864c3d272024762b9eed905109ad7d3dcb73b9fe16c02ab3ed2e82070cb939dd6f4e3fb235be9f8c09bada11fd8ea68e004ce830798a59cf1a9)))
(br 102
(pk 6 23 0x8e7f3b91a5bf9a6d2d81c266bcf8bf7e16f2e533baacf701df7748d5d58d92cad9cba437bcfed73b81ce1d69bd4f8affa5db7f2c20f389493dd26293)
(br 90
(pk 8 31 0x7f5d8b6746d79d84ff4197a9a18f74ffbce9b29d22f75060fb069b612ab7e3ef5d5975f6fa9dcbf6b470ca9f16decc5e32e837bf4bad40fd3a03e2d6b274e5fcb63fd77a45fa398cfac29e8759b4bd01ba56a6755bb27507fe8121e7fc6d4197af3a681d86cc010ef75d3a39c751d068b4d4f22d6aa45f09fdfc213096b9fe2d28dc67fd7efdf56749e072d1deccc3e2e230dfc11669e80e6bbb4b6e929d0dc3a6b31415f985dcfb2e9057d56752f53e2f9de058bf96064d5a33e10fa3a5aaac173fe013ab127a63fa1e093596b5d2d3e862f8ea6d2fe34023b84ba4d73d184bf3efaa3cd6756d8e86d53a61315d554fd3cec73a969bf2aa1d96612f9d50cf6934fb2365863bdf77be7766a0179fb38fcc50c9cca693)
(br 137
(br 114
(br 104
(pk 7 25 0x7fe59ed7c06cdcbf9b0dc8bb0e330cd5a99c4b35af83a7a1d4119f92d10d7a3597ec27d4d79da1559f67b8d32b3898c85056a67621c59cb403c25b681d6a136baea4ddcb4afc1d8d4f6bafad262ccf847c0cbe2dcf3a34b2a6d753d00b1b2c39f4f3d5e317d341cc62477821a364c71d67d9eed08849f9ebce1d6d30ae2c5f5ab501)
(br 96
(pk 7 21 0xd663bf62776b87d2fcaa8597bdf4f43aece7c5f5a9313d5f0d03608deafb6e2b036b374cd631e976df685f559afc25046b15d8dad5d27711753a1f41e4209498e9cafd0c626353aaa9762e583bb1b14b10ef8ef3506bcfd9)
(pk 9 26 0x3ffc64b7712cfb1f5bff8d7a871acd9c5e9591a758c575ee01b1f76d09fab5218eebdfd9fa46cfbf6db0727c46accbe594f4f6b0c070f868e96396c2bcd8ad2e611e884c5378aa86d5f1551b77c57bf10cbf2626b9ce28f66ee4265dafc0f63666119c1f5c4b81ca0b1561b43c0da059768f9df36be5f8698bea5f8f5d203908571a9ae443b3960186e4bdfc117dfa09b94e9ad1a3d5599cd33f6dafdb7afd082ca771b0856c52da0857bf2d7252e937cbebd59dd75090e36f6a0bd421e94dd2ed0ba8bf3d90c32b39a6eab31eec33ba7b3e30fb58701beb1694f4b261cbead9ec62f6aaec3161bda7ece1f27e2c7b41d955586d09ce651357e657b7655b5980dfbf381af6891c4d48d4b5a526c24d5a5e97e1a07f491b82c61d1a7b87c2cbb8960db6e45cfb684f7776ec8eb7ed61beb3650c02c2caca8b2fcd424ae04b5826ec2de98c6e750981daeb497f34214df2cfac6936cf7cdeba50de5bbea8f2fddcb4e9c218dfb0ba4425afdb584c63040e5ebbc4b2359d8e0f7f4252d94e826e4df7e8262e467e9290b253a6777ba7d)))
(br 117
(pk 4 10 0xf1bf46f27a0f18748697674c657)
(br 86
(pk 4 11 0x1e97a573fcd379c02fd27b94b607)
(br 82
(pk 5 22 0x188ebeb4f9bf1a5efecfdc9b6d1d6f11cda3efce74e96ccf8d66565a13dd16fd)
(br 87
(pk 6 27 0x771f6ff096fec24b4ef9acf3f498efa2dd1701af3fedfd9d2fd8eb5339260e6f9b5a1458d67fe5e2db19de6ccc2c32c59f6028e6993d6f)
(pk 9 31 0x7a1b71316df74b6c05fa4f0f05f5da6cfac251adbbf0777cff4f80afa31d7e6fb395c837b7f089e9bfd004b77d5b7078857e565d16db7edbbf536fd84dae31f0bce9ebc5dcdf7ee6f02bcbbace86e5a4f41a5cbf0f616ddb7278c3f9dde76db5dbe2497bf3fe6710ba49fa1174057a0062f918e0e126e384bffdad43d4b74bbb5d2f4d6129a7f3cfc9e703d7fc219f56e617d9e721fd87d2c81b759fabf1f5a64f43d142560fbd2bd6d8137df01d5f8ebfadb7e731cd3eec123e8bf7fd8edb25ef969ed3d3ee347fc3aff6d649b5d7da6e6390c566bbf2ec8df36ba3acb4f69e8a13ff0f4fbbe91d9a62de378807109fff4bd20f9d08e2f707f9320df68ecc70903a7b8da15a808653bdb69a3acf722eb52d4681de2620d5d0f456e96138c597493c29a9e07614ec19f44b83b49041b20da6ba6391af65a8b633ad18f7d038c78b107074263b1b724764f01048367a7ef8bb9160725f9397f397738d9a391a0b6be9c49e7b97ad32b20851dacbae0a683c47e4be8b78695cbd6751e072b32e5f4d3a7d0847d8b0d457bee1f57594211c1e4f6beede26d))))))
(pk 8 36 0x34d1c6bfde312e474139dd2e8e9c3a6bde77038096a245d96834f51de29b398e78d04b706cb98d0dee5a1f67626d1c9f4da0c86122dcfafed0b6dbef781c33fa239b496bab50906a34b58b0c8eb1b47f3ebdfe70fe07474ec9b1adf09bdf660ff8d1b7505aeb309038fb7e26a5cee1ba6c6d4753069da885078c97fa63fda764bb33394cae175dd47686ac197e9fb3edf7bcce1e9ee31dfb09c6533b804ac45dd44d319ff03b7cd67596ab6b90ee8276e5d825f25808be7b3aafd368d2b12df68d4bbea030e9dd7d4073e6dc6e755f8486975aee639d9809dd674de9b3e1d3b7bce1d663686eb7cc009deedbf961079c49ee92931))))))))))))
(br 44
(br 104
(br 176
(br 160
(pk 7 24 0x2ef21ef23a3eaad2456fe73b74d8a79f6127ba40d84cc50fb7c66157fdfa5a16c6d2b2adb42c4eee40e8309a4a5c62946d942638ac261b6498b947d4f2598df49ccf2ad8e1209b334324f772975f5d28b4f928a6f9bd53a309452fb08fc32e94b155194dc49ff3)
(br 72
(br 220
(pk 7 22 0x9e7f1b4539e9c664011e9cfff4de86d0273b677803e2221a7e273fc283fcaa2ab957ba40b89022e113cee7f2222fc9844c66bad3783429c5e72cab967c852789d0627cb65d967f9570a69c1da6c1b07b0d82da496f7cba73f882bda08a836686d155a8538b3d561945a6ba48b1)
(pk 9 36 0x22e4f6ab85035fdb764d61c0eeb603029ce1b4549c3f44c3ffe7aba35987d379cf884f21f368ab90fe7e8beaf3319ea3b3fc443487e6f21fbadbb2f1ccf4290fcf9fc7ac6b29bf05813c3e3a6949959561a6b7ce362afaa6f9ea3b1ac82ed7415d3fcc5e2d38c44b897bda1f09050d039f63331d4644d97f0e06b4c07c7b789e61a6d55c02c35430fbdbc556ac86d0ed82c3fb12ec1a1fa21c4bf08f60d1b536442987960bdd81a1d84cc83d5d23f076122f9e9a7b767f84bcf5a60bb3d36564d97898e7d80faac9936b6ecc386402cb29fe0ed82e7cb762667ae509256dd9b2f155d82cfe7acb0cd6474a35b4df0d9ca716f95943f02db7d61dd7d29ea8488b5352dd2293d0ed1643e02c15fe03e12ab88f2a6f05128a946d627fe93a1bc1aab4b606a26d0523b59969394df591094defe490b02fe1f5e0446fbefaa6f6dafdaf2d317ff0ca416d94a69fb0c467a13d5b4b6dd3e0ba09fe7a95e4b5d84842b463363feb8b65c89388dd068bf35e63f81bfae94580fe66f8913e045b48b3159e770c94de62f059e937920fd41588a961ed88b15c9eb053f86454a6f343e2f726b2fad378fc0a8b72a6ce24a2a531f8bff4e77375ffd02ef))
(br 88
(pk 8 28 0x6f93ed3a7f1416594c947e31c9fbe939983fe333d78d30ec3db4eb6e5b1a6df0f5d2536c88d1a05ca5bb88b7d4d2284ef6da8dcae90c82bfb90cd4c4fde892af5cb60a0a6613bfdd8332d6382bfb7a1e848885729fe05c864a6d42632fa665f452231dc5d2190eb537ebfe3fe442c768b09f3ac536828fc943d27a3b7e9146f34d468bd370cc171917236bec5d14c2771069bc5c69f41bc9295b66681057f72a2c323f299172d37ab3f42d3be6d27d7daf21de24fad4f00f6dae8259cd1587f2ebf0db8c978dee44b751645dd244e25e0a96e5054432533f86896f7132be62134d3b9b277b6dbeffe9ea0ad71a4ba4633b8a716dba4fff082a51f864a6deb939834b62ff3)
(br 208
(pk 9 30 0x1435fa3f7210b5ee5248bb7c1a44759c4bc2f121c916781c2b1b50b4db2284df0a7d566be5a0b8525e66f90459a225a16cfc83723bc7f6a3ee28524a63ad636712d45b01f5f4b5332f1a6e46228c5592cf3c548bf82b94b9c8c94cb58cfefd279ca4bf6d4b7142630a66725e0ae73c8373fb9f0cce23ad24ac966282dab3c94509c912f06655e62d83d6c9e77dc2c3b8a1a2cc53f7c84a4c5b4e966e4046f53c543f468c67b4c45177a85037834759592ad7deec50a8f943ac2aacdf3bb14b50fcd2adcadf61199782cde0a2f45cab0a2f9a4ab2ac05b205330c9f721f7291722c32c468cfd636988b963494d008cf7a71068282f983b0cdc9fb3c332a2ddcfecc7364ef188299cde0c8fd1bdbe945b82f69a7c3e3cd0da1feec046986cf83218d9c181df54b60b7d6f496fb1f8343ee69a0c176f4d95a3ed1006f7ab1b3657d29b101b6ddbd3657d5f1a77873bb45d24337b068d32f5b82d5829117ddfbe19f28885cf0cd82c4bfc9b98dc9e6b331b14b1414342d83b1173fb0ccfb9b272ef4b6a3728fff6cd3c2659cb0a85c2b362dd4cbd41ad49bcad0535ae4a972d63728b74b3c8b855138bcc241a5e6d)
(br 220
(pk 8 29 0x4b3fdfba0bb90c9694d16c622ff34caba7934511e511a3169387e9b0bb72aee488529e13189cc729b948b124947fb78a5ca6c69663b8957224d14c6c4d6e52e5369b854bc6ddeed312912796855e1d2e7f2f4c5ca6958d94c439e4bf888938549f84ab7109e8c922fe5eec55f24ddb33c576d254cbcd379360ca72ecb9572d68289c6e4b8267850b92e871fcc62b135e15378f586c34c5b49c85779dd85f1175f2ab8541798c62b13644b8598ef655dc85397f1531564623f8a2f7f82efa8c89be9a6227939ecc72990e170b4e8cfe42687d022b2538ba5be330beae51a2624b8c71b093b96fa4b8314f4d3fd065a4ee922e1fa2712f25e5bcc55dd14da227f2ac540afa530d)
(br 244
(pk 9 26 0xabec24f85cbf6785d22abe96579cfa1f397fd7b6c3996e0e69c85409fc669a020bbe827ec2b13919220a06d34023d67109a0537b6d85be0ac5ffee8e6eb4dd32df19a4f2984fcab34c637eb4c57ff72868cf7d5a6b522e1f713da667bfad6d82f3dff7353480fa3798469a24b150200459a33c5278656b3e0ed3480fda46c89d636de968641db1114f89f15c98ebc7de2c630ae9408afec32b5298bd160ec34df318fda645d8469c0a2cc469cf87f14341db92980f2407d8e0ae231f94b538a4df4440115cd59c8048e9b8df44698a2729ab31d8b47fa253a32fbafa110ae4a6c216eae3b519de6a1005cabee8b3bd8e28414cc1a0a63bf4ef7f9cfff318073c7dc443b1171799595d6f64f882dbe9d17ff452ad882ab21f753a96c9f19bf6fa61df2fb86629de8edfa7dbd9be4e6ff2a8c314b4189ebe5a2fa57ec2dc6e549d7546279f917220d35f565e6d)
(pk 7 26 0x7287eeb1749e662aeb1566bf6bdffdc94d2efd093bc877b0b60ba6e139428ed2da2cdfa32d3ca10e9ed7413dd467f82e63624fe1309572badf3d8e28978e6acc41d8fb9de6c83afb4b6a31692dc6654e25da2d5603e5e6bc490ffb26989de1321d2d8bc15edcf9828cf175e995190f82c5f3f)))))))
(br 96
(br 82
(pk 8 22 0x21f27374be0d61392b399a25f3619dcc49ee93d883bac32887b67f7ee4d3601beee4dc7fa1c935bb4f926d927bca28fe15118451b2be3f5d5d6f1179cc325547f477c684b7e4e77a87c13db49bb7cf63ac0dda6b9d74ff3fe16c9a7bb49b91b387491d649e34f9a74523aa11fe774dab828214429fc1719cb4f6187a04d134dc51bb1262bec44283673bd2ff18a8b25799053c82fb398fc32e477447b2a268ae5a76f5557ec167c1d82917269d8cb7631b6d654681bdfbeec43d5e3b)
(br 54
(pk 7 29 0x2bfed0b59eee556c876d81c428f1ac3fe2c768deef14203b64f66842e79c8c8888bbd5555c40854598b7aabbda7f8ec7fcfb7acd0a04037988a13db6b2194fa3780f9b27bb6d167f4d377ac05b0da177aae2d88aaf3d33da741557236a1adde8c7fc2998fb01f9324fbb)
(br 94
(pk 5 8 0x6fa22848eda7789b7ca4dc17f23ba2ef103fb93)
(br 46
(pk 8 23 0x10961fedb233493ec50adc262aa14eb390b34cf7fc160c83620ae86d4638ecd6dba4885fa8f3dc0e7244a9d2ffa0ddc8ec8877c769ebbb141ffc7628a8fc248efb6d3c323fc5e3ee62834b67fcfb5a9a762c0bbe7b9bd67b6d65162f9370593096cb745cf675a7a19038271545910cae834ffd0da88b8cec6cba0769d0f629134e8365aa2db2390ab7391903ad46cc76728b9ef252628534bf869d32db3d8d4266f589fdd97d5c0b1da4884eeeec320755d0633107a17ee7a69df3)
(br 50
(pk 7 25 0x2dc773fa22de55701c50af48b7c67ec9b9579e93d4fb4e872655bc99fbf3052aa7f8ed2d75a3cee62df17a7d6ed371145d859eeaba693da7a10c9ba4d3c627f279ccbda8d0bbb92787aab855ab1a4cc73c25c87ca1f278eb4979ba489eccadf6d9fe5555769b8fbb94f75aa6983)
(br 48
(pk 4 10 0x9f29ba694b67dc162c5e61db6e593)
(br 217
(pk 7 18 0x5d554534e9cb9e8b0c8aa4c4d149efe3422942268a952d8eb6f45e4d23f6ff1dbbb47b0b6c9a7944ad3a684a116c99385eba7d9de97799a7526e921513429e899789ff6867a13038cff757)
(br 191
(pk 8 23 0xf4fb684aafec06284f607109fb1af93b81c2c93dc4ffeccc55517349c8c803eb1b4d22a4a3793d8334ea3c1a73222856e4fb923069ae99e989551427b4d24f9981cc2c629c8c9fa27d241afe53741684420eff716055b9ac0d922103c2c05baf78834e7fb7f3dc433e5371429a4c3b6dcb2622e77a2bd6d08fbb7a12fd634b6d3734eda88eed49723bb5733e7244deb279171d6d3a22f693342ff69bb94bc9b4f6ae6851da49dc0e8b49b85f3)
(pk 9 35 0x34316831424f1de4ad53ee90c8ccd0cf45aa5d1278643bb7a8bfa6b1a7c7fe4c6cf41a7a7715173f672151e216d64b33ee6f5a3b67a06f9f6f57ddb611df0abbd66f5a06f6d65b63eebeeef72a699370e48bf8fe2a5b6b9946a2851db6b261d7dca6ee56d8bd34c983fdf3fd35b597b46ae54d2477a1ab8fdc181c326217cc3f9a747fd26e4958debde281399e9947fe6402dfd9e4996c921d9dc3ee4ff871ff219f3fc9387c9f2c6c54b6d37df20d556840a7dd8d8fc952d9dd3d390745920ba177fecf6b523b0ce7c3315e6d0b3d2df76284b508bda9ff826e210f4fbc2c50aea4dd265e23b3f7c91776fef36d6450b6cf677498cf7a684739e97d74267f85f36aebee1985f577b53e935f745c782f2a4f490a7779b18640e7fc7ddbe7f45a4dd2734814efd096ec3d00de284f661615dda0a59884a3d027b3bcf5267da5b55c5eb5e52a1)))))))))
(br 134
(pk 5 18 0x9922bae96793dd09fe5e4bdf34e9a8131d7d09b94deb13fc4d3)
(br 166
(pk 7 24 0x17517f3b9887a9b4fa6b1809bbcca3ce27d9de3290e192790db77b4fe9f4d922adc52d9e2bc835d77e477fa9a638be7d091a7038d56fad7e5f98d97e3a6b2fe3b03b3cb741bf46d1ebc7ca284fdd097f1634dfab545a4c7d6849efe0affdc24aab4d1f4be7f82685faf7037c607364ee82928b5af98a53)
(br 114
(pk 8 33 0x561b4870688d34ff21f4323f3fe075ab7f19887d34d85f5a7a82814d0ce7d6a28ef7dc1444ba29ac6623241b6c39376f56a71997d67f9dd353d6a85b591f5b69f13d1c5103dc2922bf60e22ac6dbd076216f94168ec6d9f7ec636d32fa2dcc82f46d299398fc55b76c2c160ec43ebcff4d4f8d4be699b436fff4087ac61199fd85b31df580beec7ef927c5237dc7ec505466f674445a44c22f7601bd37836feed24c8b6fac2f725d15556742fa202da744669ab02f834497c88ef4c44bab5a8a9f3f79dd08e4fa2225d1995abeb3660dfb0bda75349cef43e9fb968f5d35b0a7cc74d2faec307d44c73fd6a68ad8cff9887d1432074585b674a1)
(br 206
(br 36
(pk 7 18 0x1544294c2bc8bf08da271587deec2c91c4fb827e464737d7f34e88c99ce35d66303a492d12098cda288b7dfcc63bb18a073e8d607530c99bf87458966d459dcfb0ca04fe53110a279214ccd6a7d24ee866f7e5)
(br 162
(pk 7 33 0xc77ed373dc565ea494e368756acf2b2d0a5cfe282a7a7af159a6c0673251f864543badd2da5d6a5a17e0d8cc4f75abfb093c9cbf1f8aae9ec56cf55b1a6fe4e54c61fd97c4bcaac8bad59e4f389782f94c752d96b3dd97793e82ffd9fb16eb)
(br 190
(pk 7 20 0x2bdda23f9dd97f210f906ad95360796cf4b8ac9efe33f1205c4c26d63ba713dd2e31b41b4dcbd492b2d0a0a4dc81d025ac2280b2cccc6ee43b3d16715d61929a7a73156b8bc948b1)
(br 48
(pk 7 27 0x27b1850321d04137219f6966d099dcfffb31188bee822e7f7262f6877a2215c475ad5aa10e28b90b349a1076dff1728d08ab3c32e58d636bbd6c2ca6e777b4fffb40b7ad375a8bdca8b78df71101c510ce6d38d3e4226d41b7a7f5f475bbb5f75a9a72f169443315ccded3a721516d0b941dad25f586ef)
(br 42
(pk 7 25 0x9e2911381c4f923ee1ac582e7a0454320a9bd26fffb1d645bb82df45d34eafb95549b4fcb955634e998faeec38a200dfc89c3f22e5198faba9eeecbc17f29767584246d2dc333489a7953)
(br 16
(pk 7 21 0x7f1fdde89a71c58574fd8b21a48c5fc636285d331b57dff631b5a9c5fc394dd1d80fc0de9a4b57345a85a682bafd58d80f8eb4919937915dfd9c5e25e248fe88668d9ffb0857f62d9c5e269d378e22b3d1619be97e2a1934e17bb2d5379103a2c3217b887aab18d84de2558a69e59dd913e9bd5aa6f5d1f52793953)
(br 56
(pk 6 18 0x4d9fd10988cbb7c9e1963299a7182e59cf9312fafd8a0bcdb26184da2e747798d897c913885d3725910ba1)
(br 88
(pk 0 0 0x0)
(br 98
(pk 1 0 0x6d)
(br 72
(pk 7 19 0x138be444f15161936b9fdb542bea691b4ca72d3a090d5673076131a7753623be6fbb97453094d2e7c384d882cde2dbf87174577815be9e0aee350c9fd7eba9bc270aab1af2278760ac4e54ce39d)
(br 238
(pk 6 25 0x21b1d7f0e32ac334e9bc682d24e1c42811d6ab2efec9249477c226d555bd24defb979c4354f5dc45893df1674e63b)
(br 252
(pk 8 23 0x112f96443ac522e530c999c4267da5b368d3bee773f97e15de11dfab137efa6d2c45173ed02ab3884cee1709748361fdc1054d3444ee5e2e6112f45a06f3fe1355888513aac5d171b0a0444bc27fb1de554c6c474dca6c4724de286dab38fec4de14aa8aadd67864a7be96c0d96bda733b9fcc415deab16d026512c894c324f31339a4328da69aadc8475d2c94d3a4a04bce243788593)
(pk 9 28 0xef053bd7d1d79d33b24ab030d489060734ff6bee752ceeb515021ff3a06fdb4ced59986be205cecde34e0ad36775e04fdffd8aaa9c807c55bb33a2f8baa138869da6533baac28491b08c9bb9fdcf43ff8c2af194dcf74903a5d9e2741388bfb150ca2c070b7d29b6d2d9b4119bd2d9dc263534ee4e2d37b502be86d2266f193111a7fb08b8db8d052e9bd26cf3b9c4501f05d370531b49ba5b0c6445b318a9bccc32cf299c585b4defa81459f7110bd699ac427ba2d2e45ce29228d3e57d8ec4bb198c5be93c32539a415261296d169e92e2ad044ffb3bc63677152da6f5ab929b4cfef140a69bee00689b44648855608b4cb7034084d9e77631a0b01f3fa2c42ab4930937a2c7bffb16e96e48bef41b77d619551ae4ee5a6228baaed44588464d02430998ae8d561955476fddf737fc4fdb8a692f)))))))))))))
(br 188
(pk 7 24 0x1a8efe5bee9250a05beb885f9e4f4a9dddd6bee1f5b273b617f280a673d675bee55f75d66ca3b7f205b1d5cf8b9d47bc4aa9f58ff9d921933a558cfad3ecedf866477a0ab760a50966d92ff905711b25e18dbd1dee2d3152f45ee4b2afbf586b263b37e7a154f4da4bd180ff67b09)
(br 186
(pk 8 28 0xbf39a7a2697dae076105c5ba61b32ce7c7e67528a94d463e99b9bebe9a098e8dfcecfc3a8c7d6b9275e823d56a12afca7329aebf3e9b33b2c13c28f2713d3db95fc7f5946c8618a1074dadbb4f84d36559f4dbfad37a8d7d47f2721b45bac17194c94acd5acc55ffc4e7ba2daedb1ff97ea6f4b8a11b47dce795463393390a7356c382afd9ec68f5d298a9dce63f77636a8c7d31f2ef25a3d348f25922b4b98d05744e3f0fb2f93897817c539d02cbd63f39a7acf15df2dd8a13da7c1d9b286d26fac7d51b422f0bfbe4ee5af35)
(br 36
(pk 5 19 0x19d722f6f8a7786454171a052dbeb4d22f22933fb6dca8b1f6d253)
(br 98
(pk 5 14 0x2f33369168575934912a9681117b67ba574325363)
(br 194
(pk 4 11 0x44d38d3c61b4cd9d5d679c43253684ef)
(pk 9 31 0x7745369a69d3e15cb8337f276310fcf8ef1fd2c515cb6b8fd7e35d086516c35bbd68321fa30765657d7b4160407c5f6193e1860d45937007fd14e6624abea8c5e2761cb0e6f05723bc28bd3506565023bdccf9032613b91ae843513c92ca9bcc3d860a2f6f5a747f03ebe845c68feb027141db0b0b6127347994059f13a48eb3fed0a04c7b0efb97d69d56d379bd661ddd865461940f9fe3ee66255a4778a3fc98778b5b518dbbbf9ce888828b1fd63f9b28ec56b82cb0ef358ff1a5c0aef256bd1ed7fd4de03ede8bda634f26aa924e29f636b8d961e7bfb09fa10d7a114f60a6ab56d647dcef4b6a35d6335f4da35d85460bab64e7d0b0c5db9cc8ae845b29f1297d376e133d07f15a1518bff697482cd41dcbb8c5fdb420731d3eb5518fa2f15220d80a06da6b3684f74ba590ce64a3f154f7f6473d34836450ccdad09a98edead53ea31f53d1f92a48bc548a2e17e7f198bfb4d2beb6e63a7a368faa31f8bcba88abbc15442f4803a69dc50da67fb41251f47e2a1f5113a8d34d6c3227a988dd60aba318a33c536a48f5b0c947e275d62f519cc322ac38aabdef8df7b4de16d353e69c31a7cb29fdf5a6fb4b3a1b75e93fd8a6c94cc3b9ab))))))))))))
(br 96
(br 196
(br 161
(pk 9 30 0x8b269724d88e79ad7dcd42ff33dcca68361444bce9d3d39f30d669226eb688bcc1e9ae7bb05231d9fb3286a7d199ce850d98eef1dcf327b19edf6191581f0d457e7a26e3280591b4379ecc72de7b195f69af301fab0efe68ce4a83ba26a17ce01b459c97a3cf5a68cde709e52649cba23629d080fe6ab142f27f69c94a50ee8fbc14444e1d4f4f623ca3d6b35d679788df7024058faad928ce692b782ce36bac77b654663bcf1a08898d4d3cec37ff21bc47e21bfccb71faf934ca5d5784c4e7bca529fb9eb082bd8544f7e039fb8c247e191592aeb114f3f6558e2e8a473dca17f9a30baf96391a630161956ec1dbdb7cdcb57be0516939105c94120dad4c71645c5b2ed67781def057282970393eeaace46534150c932527a4ef38a510795028903a6bc46a9b3bc94e6e96bdf66fe6f8ef5bde38598ee579d365384c12c335e69e9ff3db3ded5587dafa68ad74f7a2c2e49a54d45a4f226757)
(br 167
(pk 9 33 0x46a78af1d0a4250d1f572afe62193d866c14d5d7e1e2a4f2dba2fe78b454fe4f4a2b0c8034a2e8cb19fe7fe832bd66974792d97e78abc6867716bf91f57e443c65a5bb3bdfb09061987355994a480d1a4f09bde26eaf7455df610593d047aafcfcff2af2e55f941781d76ae9a5b75d61951ef8abad4a612d8f2da3ea05a1e93d872c73bee90d84264f74948741e83179ed1ab7893c9ce57b426789856ee77bcd3d0360f0dd849e52e925d7acc5425e70d25b17a49db5fb7a1ea0d858847d198f5a0425b779f1b4210a5bf31a8ff2ffd66f4f3077289cb741acc9efb01d6b241a524bcdb730f2a933e0806d758fb564a52c21256971ca0d30e77fb44212358b31b949e8b41a5c0ec29ef49565b9c3a0a7a272187a7bad5068b2f83456fe28db15fb2dd969fe9bb0d27bad506d0a3d6653a7db7a0be62f74875ef3f949dc323f518a92b1)
(pk 9 28 0x110a539f6468bee8aa4ce4134429c8d917da5bc5dccc09848f9cf38bd1aef0d5181545c83cbc1a1417947fb8715f0de0afb79d047fa94312f74a48889593c21c92f8a3d4bb1a8ccff7d60b1a825afe1fe8d143fdd2de76d1e21b90bb736c9c524319854a2f9291a88fb777d661c4edb1a893922f1f7829e718efc57494ae8bd75892bd56196d8a7fa0cbd413eb1ab79f6d0949dcb45e191574e797fe6dba8c951ef791626326c16fcaf2252191525624f1384e038d10c4db73ccf643250c8aa4c110cbb1eb85ef74a8f7c29d8417ddc65d89b97c562a86dbbe3657b6c94df127746d5c2f97e07dd352d47b6f574688b2f0e91b0229ab8d93579a217a348d8879253114e2d032bc949c0eae8d5e20b84c6521b093d8cd6e92bd483ceedb1fb40b89b91a5f5d2252bf6deaeae4aa3726215093ef841a9eae2d4adb9dcd613498172747ba455c55d4e03c7d2b32f9574f6d9ac56e96d5f86516cf7263ef3f)))
(br 184
(br 224
(pk 8 22 0x2a547e96cf4497ba236af692da70cb18421567e3461aeb5190f92fc7f93b5c9548b6b93d8cc3d161b7e7097f318cc33ef3187a2cf7d1b1c39f2ba975625bf90d56cf1445f3fb1cc093d0fbf61dde33eac37f31d1bc197b5581e862cb46e98ec5a5f3fc896ecf6ab2f1111f79fe0d4b08cb21b95b62b6bba4954b183d56813dfc92c9486287f4504eedb6307979c8cdbc39f2f792ee98c9c9e87cb5d225dd147f2f051f7ce79cd591ec6663fa59f)
(br 168
(pk 4 11 0x4335144e57bf62f399fd2c1a9f)
(br 56
(pk 8 24 0x9a4f627c924958bd7588a57290576d724ad518e79e72171b0829cd050c9611b7fe42a05ef3de67741aafc7dfbcc772bce6a153bf64a57854ceae20590c95856917af81b1cede19d5c66efe7717aafafb67222226a21f3320316b9db0788999b78cfcba2a05bb8c3ea53871fc0f98eae72325a8655741292365635bdeb697557db1a70c8fb80f87abad6a16cbb21b18cc1e7e03cfe82965b90c3d01f9955c67ca4d34615fec4be50f51bc867b8ec5f85902bad0fbda7f0d392927cf8524a15579925e340b51891841f57e9)
(pk 9 31 0x3fb1b7a210f47f3212257285e79e527ae834a4886a280a2a13ee7ad0e66de45c44cce5a7117b47aeb0b672157593d169a5b20f5a25e305979fe1f06a0d8a1d7b69b3f5a05b94fb92ab659561834d3a1b22e8f199eb43ec3814b50d86127df683bf3b60d67853da5b1c9974e3f4fecf25e4a45e7b2645ab0d4b7979b7ed099dcc71984d5c4cbfb3c1b22e7dc950221458cc2575b6e8f6106a4afb80f96534ef6aac8ee1f17aae3ffd80fbf27ad692f566b289c6ae96dc5e4a335bc2cf8c68c3ab81cd39acb70c9fdb69a466284f6461a1f4761e9eeb52dc86c2d576d96d6c9cdbc74fd2cf178548c5856eb25a09a9577357ef3f6735633142b7d181fa89a8574e1ac082dc79fc357bf5e3a786c350a7dd3aaa81602c72272521a0580b5bb1420d796dc75a5b2d257493ca44e15a7519245f9c9196e9db64ad72d4161c9fde97e972d90c9f5234f02ab0a7f7bc509eb0684f9758619bd8aaad9ee5069ce37f0e43290af6bde3de77e4294b4e286656f0e7f79492d5c74eabbde7f4d385863f7a5d1bc0e7b67cb7669cd427b0163341b6d325b96d14203eb7b0b51dd64c98713e7))))
(br 208
(pk 9 30 0x721a448d3faadb76fa09bf3ed7678a2344b7c9c7b13b9879cb62a49de45d1ef396e27722b34092778935ce8c492d15b702455acbf47a81d84bef3a8c3245c9cc624e05f3d702f9cf81e074fb5c8145c9509e3ecce42915a1039b23d5fb22a30c8935eef05227b436193656f112a778f5fd445fc444bc131e87c0c8f569d0d9de43a1f789a8d62ac76dc3f9112e57b7ceab4f82e7cb05e131b361d6ca04c6efbce2f65c6a88bdde8a6498a0432c67707a7caf6ba69e707fc71a12130193f5e74c174d00e3c8f962361f3cf3e351782e0f633fa665d462fefa2c8b2a25ebc6b849cc779aac43399690325461de4fc9a17a5c62553e4ff21484fe44e4642ae5e6140c868fd2c9e977f05520ac5122f97856c4e63fa28d89fe4b40f150c2ae7d0d6f279481e291cf05389a212dfe94a12fa1334784664c334d5e24be50bdae4d5f38d92d34959e5271b6deacf69bdf17d3448995adbb6dded79d2eb3228f2f84b0b7d0f57)
(br 220
(br 88
(pk 7 25 0x2b9237447cc0d820bbee9631f76f8d9bbe6074b8ad6f72a2cb7964f91638bdf788b79a2e6228da311728b7d843e4ba2916fbf89c5de76c0e8ac46dc52ef33419a27f6da7def6b93c1e0996197938d4979a51bbba5e61925c89df9633f3cdc9c9103b9649b279851590832861d72e11972190e9e13884bc199a21c2a974a5)
(br 52
(br 72
(pk 8 21 0xa291acbc865d9afcf74e16fdaac3bf958e33f6cffb7d24fb31cfed4230bcff31e6e36d79dedf46a695086e9c2e8c5ae17572def146a64d93f8289f5eaba8ddca70b3d9cc1e2dd6f27edbf617aec4fcf13fa45a8ae4880f81fcc0389f0b21085dcd7953f6458e5bcd39df46ab16f4f1edaf2a3df9802e7c15a7057789f324d0d36d9efd69bbf6ab079b2a4df158d1ed6f3be8c52f351bf534d6739e31c856895caff187619e63eeaefda8c4e2de9e2779ed957779b23bdfe37a577c2f3baacd96f94bf642005bbbaba7fa4db7f353938d8d49475bf65e89dd23205d79113b3c422f1ce64b7bde6ced8c7e52643b33df617bfde67797f1aa38b)
(pk 8 26 0x398b9e542c27ded834353f3641d9de452c357f8a9b699594678b0f9463f15db88b1c0a2f4c9b2542359f01b3fdfcd78ef9f1ae162093d1aeedbd5c0a6362f3fb6e2c33dcca6ae962728f93da2c2744c7de2d5b29f46afb83b02ebcca06d1e0979fd78a45e2ef35fdd9aff784634454e4a0f4d13d188a358e4c8868f2d610ea1d1a89ba683d5b1eb78b3eae1685d7bffec5ddb1515098e196167fe53bb397f867de1f5e9f6f9891714141b16fbcf344e56c85289654d45b9a3390bb6005bda875d56db757ab))
(br 16
(br 94
(pk 5 9 0x4494e1fceab4d3329c43e46c93b6c55eff8935a7)
(br 182
(pk 5 21 0x514889d2e7f0cbda5a6806f154c8fc47f69f27f3cdbf6d6164ca1c3ee63b64db55f89a7)
(pk 9 25 0x996da1b6bdef7eeae9babd5c6776ac32c20d316d64abe4ab7bd12aded1add6365b6f15d65e6bdfce67ce60405ba70ba84f68321a64d3828b6fecf2eb1163d58897bccf39886ec28f5d1f8a928bcd99f1f7156290e612717fecca06182f9cab639568717956d955c6b348f7a27245d222fe2f7ecca79fcc44f5ada391cbe1c2d5bce67bdba433926221927a513590e0a2d995571adbc67a043f679ce32c6c1cb78cf9c5d17f61fd16c822e54b7a65b747917f796dd79787fbace7de3321c2e6dc10cd9e2a193d8bcd94a653f7e6abe161ee044471be4c75724a507be63a7ab2de3671c6188781265031371573ee6672451ffbef2ae6cfb45e11f7a06eb31318cd2e7cd7938767986af35e90dec73de5eebcb698eace54e5d61864b0ab2bda59c3e2f41af68645ee34fdf9c8570e73345b456e0837ce0bfb1f7560bed3cfe79e1cc8a6fbc66521d1cee51e1e87cd3d5c44bc726bf3857f1b24eff20415e4059b20c35a4161f005f9888547bdaadb5eab330569ce7c414154867e6444f327219da5326c9d38f5aebc76c39016e9cd4218cc6a97615d0175731b)))
(pk 9 33 0x7149e7833de482da9c39dcc79e3f4782f49253def33c6654331567dd62505cf6c895cb1c7bc9b8347b08ccefe7ab855e0c067fd320d3da07ce8d0998a7ccfe428b6878576a72c7f339a314dc0d3bbf8567bde88c628fc554644c7df458bcd78cf16e82cd96579b7c7e2a63a8c5e01ca929693bde158f0fb2f0a2779c94fe810afbd9e7bc4e0325926fc6a261195a720c873dea454ee459ef119b0d5ff637be74b6fd8c8bf145a97572aec63f1ea0b81ee631ad55f91cd3d171ca2e22f572a73be72b3cdf799ff91666a8d061ab7570d4add052e87b112d49ffcfc2a5e7f72f355c2bde89cbf5caa36f8eb5ab6c1e524f2574ab671b21c66627b19ab3913bc5be79cc9655a4f1535efe62b498e79e041da1b78b7e355b390572ab7edddb17793d446b5e2a6336bb3943397301ca45edb56de23f15c279e3c5b462d51933c9c6da7054905f3458a98ea33cd7793969ce4bc1604458a6673398f7782a4bd9e7571fc542b57292583d3ce5fedf314f9324e6a0beaecf46b9524953e2d59f57ba55dc6ceeb0ce662130681d161547d2292d1f7e6ab957357bc868b448b397f3bb0b3d97ae938d8cc4e33a1))))
(br 134
(pk 0 0 0x0)
(br 88
(pk 9 30 0x52140a444b5d84863bb9c924958ee167dbe79c24cc8bab02c97f02a939838ee5e1996e2987364fb6dcaf46b7ca6e9b2d17b5d04e69a244ee719c9cfde09d173463173b672328f063e315d211b16698cfec43a648a52567daf0ed68b79d2db42ab599dcfb414d4b2945ce60a0e431798f939971dd139db113bb9a30505f390ce62b17a5dbe9645d3c4bf232731e51fbee853a5f12daff7661cd61bacd245265e7442e8b8cb3e4376bd05058d12221d86bd7c5220a0a8a640ec0f869e78f11b499423022f3922ef01f7bc33353ee0babe0d9692a11dd884afc512c5dbbdebc383b39a0c17bb23bedbf3234e5528165383a176b97a627f617e89eee2de2c97cbcc86e91fca52d10fe883de4c5fa771798e1a292d3586e6253e311df2fc4634c3b7d7406f327ba432c669ca72bdb6d74d3ba3c6a0f127e721488acfe270bf2e9644d60d21a78246bd0e4e737ea974a5)
(br 52
(br 72
(pk 7 21 0x12f249f05227dadd3c5e5bd6e7f7b46a0ec1e24125ea429971d3aa4c7b56b14f48b7227f9f6927772544412fe5a15350abb8344548384f8f3da50eec7ab230c176c9f9e0935e693eb4fefd826340946c527cd486e9d79c8d97fee923e647b92287cefa3087c8c832bfade06b5f326be7c6a61c8d6caad0d9afcf7bce42ed9c8cbcce68cef8b)
(pk 9 35 0x7b1f629e689fe4cc3e39c4c8baf1ffe461e64d6772f83c5e8bd7805a2e364ba9f45dfe5b427f7b05afb8132f8a9ce7c4e0d3fd35d28bdb88b5f0f917edaab3dec7014ff39a59509174bebd0fafb92b7c17cc7e2af68bdef22ef3913b4ffb3903e3bc24ade7c0e7743e439b273ef12e869a94ab2a35b4e22e7cd993701f1785a5bbde77aaff669c9407c0e2f3b9b2b6ebc6a195edbefe3d8291364cbca259fe69cd9218ef669725d2b94c451fafcc24e3bd10760d9af86c3fc573b60d9b49fe8b5e639ee8c3ffacaff27dde23be6bdec7ac77ada86c07d327f05db1caaf5e133dad286cc40db7c4e1d88f2c6a691ca2802decb69fc7a8bcd94cb08d50d84dba282bfcee2f1ffe44e4903784bb04e5cce68c274a5fbd85e93b700cfcc67751b93d76ce43b0efc6ad9edfadbad51687c35ef25d9e06ccf5a17d3cfdd2731c85cfc67b02929ecee54206d9ee95adf8e995391dc0d8b7414141b721a0506db77bc5407adc9c9546c40f1509f60377edb8fc570ebc778cae53fa24b92949886ed0206c4e336f0536e278a0bca0aee0b162b6f204fe88644080b071a8197ff2fa490cfb5ada77c468c1dbda2443946ef8f))
(br 74
(pk 8 29 0x393f8545d24170933560a766999b1b69b9a86bf59ec7f44941434d3a8c7f231a1920c9f1e3baace67c4e1d81935b784e8d01c533392221c5478b70cdd799944ff23547b08646527ba56f3129138628714f6a319aae043ff24bb193865cf24b3c539355186aa6f85924926a1f78f3d1eb304ca4e51e7b558d44f3e9a54148621eac0efe0bd222151e660d79397f138ca8c47cdfe4930b14ee8d7b44a8dab19a3f94624b8a0b751e4ba23fa579a8c1d86448121add74eb793d465b9fe27e1643195d23d466266de8d1942a22de88349e9ae979b3cef4f8c7175e4bb3d57ca723272444ee5298f03d148a0dec267f9b95fa2af7a1)
(br 72
(pk 7 19 0x37c0e6bca4a91a8b0adf440745c8b22c772162dbe7d81c942f8ab727ae8437f4496cacb82b9db394920fba22fb27ba48d2b9e01b3c4e9a679f9c38a637866fe10b588a35c9523785722f46cdb3577391905679dc19e51e2547ccdb7244f7460a924a358aa0fcda6e0ec6a79f2731e725e73ffd46ef)
(br 178
(pk 4 9 0x1b28947c89db593d9a74d203ee5)
(br 190
(pk 5 11 0x96dd12dc1efb744a829197051fd15b417188e7bcc46e917)
(br 162
(pk 7 27 0x2877f203e1a2da94af4d46ba4fb5b9d39fe8b6131c0b660ec5baecb52c219a0b8fb57bbc4b76f2cbfb6d64fddf70a840f84b245517b70d9108cc759ff7493ca4d7fb4c852545c3320d2e5a19bfe2f4b6652ec58fb74e8d7f06b7fe44e21036cf1d652324cd5ebc32c3e1787b7f30d881177cabf3)
(pk 9 28 0x776320dfcb4e76f4581ce9cff7b4547fadaf35180fbc38fe29af152e625d4f25419cc352a35e7dbc24c61466073ed9fca3ffb56ea308bc64f152ca3fb7e12a1234ff87c36ea379b0fece769df18b0a643b2d3b590d39a98c77cf798a0eeac0b9fe5396d018d516e4b575e672d9091d65e1df91fd34bda29c97a1f0d013b7950b3d56329dc294a8c0692336fbcd10e5ba29cd2c1461166a5a34e7af02dd6b8caab39c082f9afc7e2a0a954687c1d8bc6ba09fe8bb78956d5196938fe87c6556c9732887489a263b183d34d3bda22fe67aac579868b71944a28a9f62dd4e84bcd473487496dba291df06c11aa344bc9e5b520b2dd2c8d5bcefb2b1ebc06f6b7c1e9a9a4bacf3b9151f2b487f9fede2888b68af37b4cc72148bf5fc6bff60ef6b3de6c2a363bbc6ca032a109a1f7b502df078eb29315a4d38cc0d89c64236121f66b6392b4df5eb1b199af350f435216783b5191a5e090f6f85fe61dc53bc552547690cc0f82b4ffb3ddcadacb7a9a517)))))))))))))
(br 36
(br 56
(br 226
(pk 5 18 0x25c7d5246dd2cf38927ccfef78a77a2b45fb1b57593d8d9d)
(br 98
(pk 8 24 0x5ba267245e7d1b51e5641a318ccfad3747895bcc74d2f3a4d4605e8c6b18ab3d1e8c34d2a334e86cef87c77b8daae51a1c0cf6d57ec84ef96fbac51bbc6b2c68f061a1f21d02d0ddf4e4db15571b48740fb4d087d20c547ee4a63d679683cee970db6a439781ef7116272abe30fa2b7c2da2469ebd26bad34bfcc812f64363da276fb2be9b66d0350ec16221dbc40c359526ab9a12d41e73495d3d9eec65e4385e1af38efb7926b2b7d75a1b077321a7a1048fe893d9e434d632f1177a8de721d0263aeb7b4ff55f5e6848177c7b7acd7bda4acf51b7c1ac6b7985f647d78aae934098e229a67a6ad2ca1fc364a4f637490e43625be1b6ae5f3d)
(br 102
(pk 8 32 0x270a49e2a71a355de6c6fb7ed320d0fa2727c91fbd6452e7d7651bcfb1e98c9557498cd25ee1f5cba48b589ebd28c7d72aba641a1e16b5cfd1e6bf262435d74913f929c6d4458593f3c27396b28d1278aaeb6790e0af2455729a18cf15ec93ca669a1157f0fa2aec9fd46f32b1c912dbd94f8cdbd55d26ee767a43ee38306b26b7edba058efdf3167a08aa5f646d4981d22a41e71153d9fd6ff136eeb749af766fa1b43b2ca3bfccdb121ac363423344dd7dc54fe5959ebe9dfd9f687d8143e0d0a4fe2acf44dbf2c7321a8350e12afc8ebc45de2a4da32ed75a641d88988da962aa343e243e86bcc630dba635576f5887c5a8ebdbe121b4d4e29f4791a96e5de0fa8894351be64b1f64c686fb0daaf3d)
(pk 8 31 0x11bc8d19e2f7342a619721e8532b157f3cf1852bacffd2cf7a31f48dbf62a442a649432c6e6d488fcd6d374d55c55dd6f34ee94d2c2de2fd8da05c8d190c32c619a367b87de4a61ec18e42f9bf636acd7e7b87a277887d51a92993c332b1ded4522b736f0a67d5b84e7e3bbf9be945432bd056fe779304f2d3ff347e7d6147866d7ae9147fbc799f43ce5cc5b67a7d81e9f46dbe739195a9fe724f5a85cea5b31d7d1ee6d2ddfb117488a7bc5fb4b62abe9f6833dc9a56368561e73e619a31fc66e9219fec2d575f5fb1ffc64e48d0b3a43ef833ec93c329ea1f3521ba4df1aa1b31d02df5df445de5f60de677f601fb41d732837b7a36a69764146d6f5a1df3febe9af461f7eb39ce91bfb15f9bde93408d37f0f65ce73cf30d))))
(br 98
(br 208
(pk 8 30 0xca5ebc9ecf2caf687568a9ed822d33c273f995d9a149735195be945a68f3fb7b26bd02586a61a9bc3305f6b94794d1a2468457797dc66390e722f8a3f25a2c213b9ba487df26f19f89e243d5cbec9832813bb1dbc4447a42a0f4db1692c60d33d69ccd408b5c8336b494796e771545939c917797d7bb7c47a58cfc8708b9388c6b191e3760d29cb502df5a487124c9ae892a064c13572f)
(br 244
(pk 8 31 0x2937cba9233767a74256b2139f874ef656b2fe05139d94f21cd3b7ce9d1f56a9a4b6aeb7f5aca5149a1e44e7a81b8ce44e0d2a684c456ad8a95e6c96d7f3fd7e69bcec6c20d1faeb7b7b243b5e61d0ffd609cdb6f498e52fb22504e5afc931209ec9852d7c46e8343ebdce71cc83ecdfbe2fc3f334873913b7d26c39cc09783eba7456f8f5499be882e305b78aaebb48df158ea307d87dca8d82c3f3421f97b7cfa12e547d3a723321d8c3eb17deb6135ee4a9cbfc7bba721a0344d131b7d357ee516c70fb698d)
(br 268
(pk 9 30 0x7f2574c3a1b05d7813a14de9a487061fb51e7b4346843eddec9af0d40b21d3496d7f5d67f9c866619946f364d321cb69f604e5a7093a1069edba7d21c3eb0e25699fe7641b02bacb6fd636c572252c1da09ce64db8f43e6c96e0d67aeb2da74e9b4876f8fc543cbe8fb8c7f765036a09f436f0fb26150dbc89c52459574b1df81d63b793daebb9e1f7eb390f1870d0fbbe439ccd11723693c4e73346643c90a9493c874a5e1b5a16f864171a2cfedb4de3f05cf1517aeb25c2a3695189bd16cf5bc7a9326c1e5a976d9dc454a2c36b6c9c46e969199b27d114f749ccd0686b2fe3bfeb24d8739ec90e1fef9ee5e1f46d5d7387da3f1110afadaf06a4dca2ca6c755c3983ec8da972789c56438fefade23acc3ab2c66397d335d66b82e53b93b289cdd20c22d6b4b72edd28b110365a243ebdc8711bdac7f6a15339674911f4a4874aab978969a3e86445483d048debe46d170662331378a97a049c22aba8cc787d1372b113719b425e62565d940dd1a13ebdc123f55d0de30bcf59d9c21d84557518cd8fb3be767058336f9b5fe720ea21a23698d)
(pk 9 29 0x19e2a0424565b4c75bc828aaea305e4d0a9f6526408ccb2b6d267f1b71836c9c3e0aa2721f51eca1f21dbe685de0add8f398124d697e2721d1e6846d091df1a43cb0fbbe49eb88b998b5847426336a3c8b3eba486816816113b19fa68762227124d7d9ee6176f21c3fbe9ce492695572f11e8a349e0f4d253fbda5d1f4540b190eabe0b01dbe49771567bda530c9a11fcfab7f276719d939ba1235cde49face48e79cfb49454bd02f6088513c3e43a2c322b6349a04867d612358afa5d1acb6d2d1a3f55d4661fb21f5ccff342fafda2ab78971612078ac4aab9de5ad31278549cece13b255e5a19caaf8c727d1b6690e1b6eb40978ee12c7d78932f1505cfe817d6828f3fc1db42e486ba736f4d315d6abb4e3b22874d9678aa4c5e091f4a687c945537a4c5ec2d3468527d3fa223460ac75bd75da41bb1f444931ac9ec559e9689ba662dd23bfb26c8b6fa73343361c3f1eb8d3dc872f07a4fba06d4d832dcbd6a3341bc3db798e685177583ee85ce227f0a861f46d6defa8fc407d0cccb9495d65334fd9498dac6fac54488876c168f7898e67888552530c8a87dc7af0fa16d24c894579fda0a9e31d0e43eef0d))))
(br 102
(pk 9 34 0x7e88af641e9abac2d1fbd689fb6d47d92f9cd353e5307c188b4c3fb7cd3442dbde03e9a9a6c3114a20d1828b6f48b33c8afd74832bd96df24f12c8d093f24cd41ec93d2a8f78bde27a0efb3be6f9bfd9a30fc0653ed82ac48df9333e4a4e27bc8adef49a64199ae8d5a43bde1fcfa080bb5b1159866a91ed246b8dc60718b197654998b47938e5de1a29092362de6d0b7c666b037a499f79c44e8ad26d0c7cb594c3363359d98b492714ef9d94f0fcdb8b73a11dc4e7da0d113c6be48b4c3f724466fe2221f90d12df247ccf3294a23d2713e8f6a35693ee3506bcdbd1f80945cf643760b6fe5943f9bce77ba143e79a8c532ceef34690d1254d6f5ed3b3c88f486b2fe27114f3bf42c64b1b6d3be235695d4fa05b5eb2caf6834d3a186991a68d125f7cd7dcd93fb7a87d6ab406cc9cbbd37fd6230274ab24deb4834aca1fb788b09ee434f5ae9a4a2701f3650f9dea3d790e720996b947b3cef3693cee7137d594dee961c03784e7227d09a77de7b64ff64193d129ae9634d25b40ebadf5a4a4dd9abbf87)
(br 114
(br 160
(pk 4 10 0xfbcafaf385b5a8cdfb15ad28d)
(br 152
(pk 1 0 0x39)
(br 208
(pk 7 18 0x21f630c4eb9f315ae3df26a7c6df68127d3525dbee639c7e70fbffca33f31b7e08444b6e19e107b1c18c4631a9a79f19ae6a0b04e69f0337c41157d667b8a912541da49916c3ba2e7c34d0fec0914fb2b)
(pk 9 28 0x6f7b2c619e330eeca05cc8d3c2126c896cd78cee6c83b1b473a3be34db74b0765b4c3b09ecaccf80e97fac35efb09c4a4ee53af3b6ed82daf8d1bdc3a1493e8758b6a3066a74865ea5cc7494fafa699ce351bcefad9ef71a1eca490c9fc682d371b51aa30cfcecf83318ee2988643ac3ca433d086b14a52cc60e1912bea8c36b7de703beb764acafad0a4a8ce77d9bdb51c9f4e77b9462d844fa8d6331298367f75088873bb9ff6781cc524bf9a2a8cc7047b8ee2b3e5812a60c36946758b769268d0913e8934384bd1ef462302d25e72198e237d4bb187d3698d4dc727d9f67c1bc77088907d128d33837b433c662733fffc7718712923ee1a685d931efa05b09594f88998bbd9738dfc6152ce705330bdc675a1828b629d25ef9ecc5858e354625b14a524ee05c629c24b2c469f4e751bece60d7d9e7243e8fff06d8625d89ee259b468c4538acf964b31831d977188a4349df18f3479c5c6490d399f342343325b53e4fc6b7ce67fb5afa29be9b8da0a663df18fc54e20d0f0305519591bfb))))
(br 78
(pk 8 31 0x67b27f110a490afe0ae269cec9f864c7c9ca98fe2b22e4e75df102a972714a7d0ad8cc72dac2d7d43ef10f5ef40cb9164d922d814d4e24383b2ca77857ef138a9a75a5e75f4da766eb0bf3ea7a9335255d6f3ad261daf5b5d2ca6e42d90e5950f8db46fe1c01f641fa90b2574fb79c8a59a662fe87cb70fe8cf697256bcb4a04ef6bcf6f50b4df4222e7b27d1b4810ec8b9f0d3d0dd69eafb1a739e7bcfeab8ad7d43ed370f58d269f7fbf60d)
(pk 9 32 0xee342eea634201c7dd0bf9299aae932da3691ace913ddd92507d18a33e95a911623466b52e2518c9a10da44ff7b46a930b623e2ec83e8c46d222270af7ad4c729d35839a1992da1afa14c9103afa4e8d8b0cc967947c8d71adf39ec9cfb4b53691adfd711b4937f8a4e8c2b32f7a7c789cf668cd4442bde2778f4e8ce9fb357b5d93bd1c0b1ce743eb99fe39a33fd9e931555c564fec850ab17bd329f739af3fe35228d86bd1a4de2685dcd6f79fe9f23699278de1f604a35f47a6c87d4381ec709e7e5f28f915250f42aaf349682b498e814c93d0dd25b43511f7a0da1678a93e2e5c2485334fb3dfb153fafb16baf19a10d02918b74e91b11e9252f40e1916e7f08c93e803eee3b9fcfa0a0e7fcba2a7fe5d0219ec93214da66abb4dd7d2da2949223f5d3ec44a97ac281748645b11638c487cf6816d79de1945c6d1bf871d9d0bdc51f66eb0291ec8da0d34ea4ff6223f8a1955cd3a69d260d7f8d0c951f21f48da327aeb3fdfc39ff1b4c7530077f3351b4cece79d9c7e7))))))
(br 88
(br 166
(pk 7 14 0x112e8a3dc77fde4c79b74ee28a513f928644dc67f4196e4a19e4464f94e54c923f14f9633891b252f22c1d49458c8b140a45fd2c36205117c87599dc561646957262ce49688120e2e8445891635f25e49297ea2cd90b3e724d59a4b7aeed04ee2af4c79df3)
(br 56
(pk 9 33 0x44287e442efb0b1dfce3ee6982df4fb720ae05e7522936946764573ed24859a4ced589f03798c2b96b1bf1adeb9531129dbd1d96f3502cba504e6663a5fbc148f48f7f2329f18d24fc94c629131f2635331c0de0ae4a65649ee1ce465fc46d1bd8d26151e36ba432447f138fc57c9ace58d4c1eb18578f2e9b888571318494f3f0ad1af7a95f929b68710a087e4a5ac42b10a4cd14bf8d78c9dd244e25e25c51a67b69b9ff092ee352d9ff00b4d21293be6334d2fb26377875c1907e767407db69aee7215ac3ad052e944915c44d27b3fe2fb4c2c617eb014f74107928fce619991b5e77d666d374d2db3bd06e4d4c60fbcbccc76f786646b1d34906464d5896721e8b2e7141b4ddf646911ff88c19eec725037ef4188b8c1edeae9764b3a731fafdef253bdb68320d7795e86be48979d9a312e89ef69f3)
(pk 9 23 0x1113c8a8d076f2363688a8c07dd32e3ec9a1fad459fc26639727b6c3f3fdbc9c86e922d118efa7749332f0fdc915e9243b9788724fb7f74a8cf79a97d70edf24d58da43b6cbd6c876da63e5bedb2235f49753d6d3de53636392e9445c439b79f8e47ed63657648d756077f0574e41bda65bd1b251b4e4d78d68b93f3892a846da2b4d115f5286d330fdc9138c94f9782b27ec65d2d09920734dffce222de664ef3d198c88ccffbe31319f89fbec713d17f7c62bd461b0b1df1874df9727e2c25029229cc18bfcd497a442889addd1d8eefe2f74dc77de9cbc8eec713cfe3ee532dae48c91fcace513b7a2b5d29efba4e46415c45f2796988667c338b08d8fcbb35eb4fe92c29a7b0387eee4ee925a2712f1494e7fde705d053426d76746696973da6c56e42e3308c7198d7daee90c94d0497961dc5ba0af717c1d24947ecea8ccef22ff36a18d)))
(br 64
(br 102
(br 226
(pk 6 16 0x16c3f7d0fdaf09987e20b527b2360727e2c6bc62d278ad05af2453314a2d9a0313dc20bb1a695309696e62ff)
(br 176
(pk 9 31 0xe4c488ef51a2c266ce6683499f14de6986f84a43f9b4cae81772dbb2f43ce6698bbb7b696ec2361aeba4252cf60b9ddcd988d369d86c07c4f669aba33090dd2c17102d1759407cb76586fd86e12877761d8b0e64ef199b262595fb0769b01f9bc817e20cec372fd4b644c5d2594d3bb6777572c31dddf4d96d8cdfab79a74a69afd9380faaee987c2aab917f89267a9c4dc4f3f4de26a7938c7184e832dca88cd8fb4596eb531c23bb27635a5f65b16b61a1cff55bf79405c9c13dda2d572fad31f758609036a33daebbb6dc372cdb73f1a866aaf0d834c89db5d25adb87dbd6abedd89ad4262990ece5de43ffb17dc914cbf7e272466c2755dfe6b204f90dd782a3f55c95f545a68375ee5e25640d4587113d67277a2df52edd27287399b5580fbc4c38ff625aeee7ca330ed98d8a677c6beaee23125ebdf50ce6c17789769ab514d69edbe6312074ba8c975f2531f20d74a2d9e711692caa2de27115a22d06b09c5d203ebea650f9892f9cf427d5c94174d8ab94d3099ed3e627f8549e35e550e925da5d6a5a0751a6939def126ef98f945834c28b4555)
(pk 9 26 0x312910686882d89114b8b678a43cb4a615a1a29f1aa69694c2bc87e9a5f4f9ecb70393856521e56991cd10acb5f4acb3da101f558fe2fc4e48925e29a4f04835d392212b52b67cb82b47cc2b4f8947e5be2453c49152983c664f292fa5a4c7fe22b1396f8c964596a4b5e832f416ccc8ba34d14e37768f2739ab15ef5d21531092fbde7fa3dc862a5290ce73dd273167bdd28b588b6caf3872f52e530790ec65f791393c27b50955f28c2a4134f2d254172e93943399a7f82bcb993d62731ed7b94c6e4549e69f7628f907bde6a1312529748cd61a4dca45c9e2b77775a72d70968f7832f84c0f32a30a97a88528c3e5191159711cf1111293ed3f32977765eae9c3b3d3c47cc61330951ef41583b84b4f74ba7acf450ca369c462c45b29a45f2e9fd936962b749ec3a43877a1bda7b314d8749ee94a9a4dba0ab1f2ba45c0d874d93fd5559849cf997abf43e934c85615e92184b65194d696886985c419b0aaa1d09a6cf635090ce4c3369d636f8b5332dc940e566588b7eeb949361630907aef7757)))
(br 162
(pk 5 24 0x176acad24524a52985b3fe1905b5678ab42ffe034193de7cd2e9335aeb7ed6f)
(br 166
(pk 7 20 0x391230c89757e4a39ecdfb69b8a67e84d90887ac5016eed3dbe8f38ae73a0b36ac24617ec54df68558b0f88b90a7ad7d7ee3b3da15acc24b735948abe9ded375be2c9a292dabd0682733871fe790e14acdb59d74e780fb09c381cbdbf468482a5152991737599ddbb3993)
(pk 9 28 0x1a850aa9ed9d4f4c61f7255cc8be07b4d248b90d2ccffd2ac1d2e8b3fe55da85b17cc17c469d0b6f058ec5372ac569c4b8481e34445b34efd248a273dd6f67e842b7586618a5f981ce29228557cdfa92ad83b476131ae4ba294a7acea09cc244f3287c7e93c60ad3857c52e16c7dcef55cd95bff6111399fbcfd8c3560f2522e7b9ff5a89c9e4f41d2e16c1bbcf2dcd6d0a0d256f15ef5d6f1b4846a3be8b0c9c49ede8ac94d3ad2354d1484fdf97411fa3b5bc5f9af7db646f525ee85164e25a35627b1ac445def329bdae44bed8a516bd687cf1df25f979fbc468acc59d097b46a9a0f5a7f67887f1a4e15e516f319fcb4e22e2d9a3050444a6bbb7ed8590ece9ff0fb18528ccd75c682b105f69ed1a9fe96cfb67b4dd1d8b6b784feff385332db21cce8453c0ebeb3cd0c18ac43dbe1f21f8ee342bf1631a86eb3acaae5214ad27f987db4ca6f04cf6348dfd1133a4634e67fa6b1865caaa5f4ac867bb3d8a58d32b4d5ef82bc64589a11998fbb43e120774a2c52fbede5))))
(br 102
(pk 9 31 0xd62aa33f1a976cf199ddaee92de41884a9aceecf96765fe74e7663b14b5d1ae901e120d86d49be2cc3e64143235c5ef0856b7516d8428d79a7d75e25a928b6791aaa94cf7cd4762fa1f2046d18d8345a6888bd1592960379ad535b784463b1ef7446a2e2534f83d170e68306f3749c4976adf67aea3b4d3fcdeb55933f5d5c477573a72ae1e6f581357fd98a3ca6b0de210ce9e0f90271eba5ea4b09dc0e45def3894ba4ff3141ecad3bd0ba975707bc51a937298bd2981c5526e9425ef4f97cc5759bd68b58732ec914f148aad53e96827f824121ec452072127d2c97c45f9a8f0431daaa235853605d5547bc5492ad1ac1e074deb526e493624c45b957f08dde8d39f9ebbb47ad5b6995f961a8e3b5326f78a7cff28f6e2c2df09fdb69722bf26952d63c96170a818665f2d410acd4b911058d63f5389e0bb7cf7039fc26b345a0afc88ac935effec807cdeb7494d4b81e0e4f45937d1b7ab52abfb3c5be69c4f2277924de54499bcd39fe0699269eec979f13c836981cee8b46dd39387ba28d4b7d41e5a075152530d947cc869a5596a27920e2ce77a4f0d)
(br 98
(pk 8 21 0x1e9e7f46f5b83dcbf4a6ee3bc0aae87cab9172b78cc444f9772532716ffb1a4b9dc1e49815be8c447fd477dc0eabade6b7ea939f69c8072546abd581d6aba9bef0603dee46a487ffa2abae955c1e3dd5741cb3f53efb88aaf0fa073c2514c2cf9267a2e4a625e8c9ddc8946a447a4d64b9569ba0de1e8eb41aad9e51f272a6f70eb3b8ee54cc9ed5fbb1ae2c4477279ee1261071444fdc87bf2a61a25c19ddd262332922e4f6ae8ed2e2719)
(pk 9 29 0x4b443fc2dedf495e24f2183d3444544b442aaf0623841634cc148f64438ed9d74b929892bf7fcfd3ce709a5b7b467fa7c739ff34bf46c5ad1b59ee07725f985881d4ddc51a93fd3e0f5e92946540dca4833fa338704a8cff9ee4a7dc90fd7a0f28d4c836b235460fbf28d37afc06d739cce8795720e96a366c88d74ee75352d9ff1d9ce8fddd1db5d041e2368d3c8316d1da41fc5b33f13bb962b6f33aff17de79f97109390644d6033d83d3e1494f392c48534c7e7fcb731398251975d0fc9e4a9b410b266449447bd133105461e9ad5710ba48697072e231d88f64a3b794616ac8155a3b5871ace9eee20efcf644e32224de73c389de0d04e729d2f52c0e2ae460cd63bb77419aeac775e9ff0c9060ece9985abbe10a51832ae3223ddb3a46906f110a6635eca3b0cd5531d3d67557abde88349108181d039e419d3250246c0eabbdc46b1d6a830b6ab80f9be6bfb2ae14888f6493dd9571967423d94f9c4eefad7dd5739ce636ac1ee7bf7e703c332e050f0cb3a6f658927a41f347e60776b331524a3e413e48a4fdc9b29bddd3e2af7938675d93b95903bfa8cccef1fdce9f5f7c59f1679d328b0d))))))))
(br 112
(br 137
(br 48
(pk 6 24 0x1a17f7a9bcfc6c267f20eea7f1d5cdab947ee7c138a5b3b9cac697395ba5b5e98d1b07b6f08f8c3d72975bce37e3a96e476719ecc0687a52de77764499e1ea91dc1ef7)
(br 104
(pk 8 22 0x1b1f77f260e0d7501d6e45f1ad43eacd7e9a5bf28207a7d975e1ce95e99cfde51741dca5e9284e847ecfaee7eab22e99d2cacb6edb09253ffebdce20fac73fe3687a72838f7d09fe481b5ff03af0e6980d6a036bc3bf47ad0b1d24b72b2eecf718eeed622e3d86b18d716be8b73afec77b4cc63e94e5e9eeb53aaea2ccee9493dbfe5a76e2f42a1973a81e68d631c340e751b92d35a1613121a0a5cbd035dc1bf3)
(pk 9 27 0xbfe6d65d8dad08bb74b3a45d9ba5cb75e8bd824bdf88bf246bb9c5d4c4ceefad486f34991e4bdbe591ba12bc22e0f6b40ad505a1bf1d79117774d38e79d2977b8d60f56477079c5c96eb546c7167902ee7f3597f8e48fe07b9e6367566935e9c5d492effb1370a91ac92fd74b0a6b9ba3ab9410794e578c5357a773640d53be6db99d798e8ce937e2f457f99fd35173a40d6b433a526cc5ae2415d520372fdedd4b518603e2f9176c8d5165fbbfcd9d973e81ea5dbec28f2ebbb58bbe61e565fb37a6b5e9e7a130a96dce2d324834bd33b5ca52e82947e893c79ee5d516b366e7b9a6520f580634cd6b9ee3add94cbf4b68930f5d4e72da8b1b535fab39606b4c9ba10357be6564933181b2d98d6e7bad5fa39da7e6d09fe8b0cb9d749c7f60d2fd33b3294ee920e0699e92fd0f00f4b9590f5ac8653a57a082ec526fc7d9b406b3b6f4a0792b4c25e5836deba69a0b6dbe4abe635e8ee9253a1eb7ccecf34dfb2f4feeef4267cd29267ccbe83890346f9fe6282cf37b7e57879dff450a68bf6b18e5ec96de331eb8d7dd894bd1f5d29ac27745c0de4c60e4103a9e5)))
(br 135
(pk 8 29 0x67835b61a82737899eb6eacc99414a4bcb129519d4c7dcec074733a3a4b258d35c0dd467fff3f19f8fde239087a4475684c6fb00d2a34075b94cfd9fbde1eb7a9d913e8a748e2a772997adb6bd26f78fa9dda81058c73fe60346ba98f6dfb27f3c0dde8ce543d6bcd31099e8e44bc4ec976c55af236931f4ef6f105747e70e192f96a6c1a677510ad43f4da7d1c977d81a5e9d83295261e9740e354ec7e9325965aadfaf2de8d88e7d2dff433c1631fad48da5910d7cf751fa34ce19224ab54b2dff794475bc42369684be76e80def4d0988f2cd9120bfdd7799752eb37ff5f96ef301b6d9e5af67fe5d9f4092c7a3d96928692cfd47b5756bc3ae7a5a7d6ad7ade77fd92f268b45c5f46d10b7c3253a5ea1b945e8f79c9)
(pk 8 39 0x565924fb7ee929db72bdae1e96d0fcca1fda8072d3b25c9b6d7d0a97ae92bd26d74b369a653840fd7fb71a96827f194af6b84dbcf64bba17f165d9ef25744252e6888bcf3c932ef7a69884779a25a7d9accecf4bb95ae9a96861182812f4069b3990d9ee54d294a2396e522a238aaeb3a9f21988b69f8cf9b13a5386e7b3596ad5251e43674c53e220682972f529cae6db2bc22575c4549c3bdd35bd2f0df44eebb84c5d2672dd9e6b436d7b6c17f2516b8da9a7be15d6639a6629dba43dde90dfa9725710c83ca6c675)))
(br 104
(br 220
(br 134
(pk 5 12 0x11a357899c33cbe40146cecee78d98ee9e99033678401448d81)
(br 176
(pk 8 21 0x12e0b249e19152998510ff2d9fc867ce92f096938298510d0522c4051893fecf6c281bf059a7bb376d8ab94cfe4a78c53916b94cac9d5e2e4fc5f8a9a2722ab298a6bbc9e70a34f939ab3f6faf111fd89cbefcaff7587f5a9b33a283488a9a236615811fba432a334f08291ba4bfff33a16584f148b102fe8d32731c7ea366e9d8f419138ab9ca372a9896f71f89f930b91543662eba109d8ce73ce4643a8aff8773dc54f05e9050fd10cbf98dec971d4d3b329d2c89ecff5a06b98b39e539396725a7628348144e7c5be635623463fc3f45052dd28b16cd5d22e0753c578917c9267613c5cf0b7919d0809847fa789e7e1b510fc1b161506f489289d615baf111cf19e6b19d42d9bc8573a712f)
(br 190
(pk 7 20 0x309fece028a5c6144a9073c8611779655bf85b78864a69a75631fc9dcd4dbf4f3c6599acbc7bbba4a056bc8eee2626d86e4ab36bcf3c2133fd02d73ccf3f2b3ee9e72ebe5fce4bd4edca3e96dad7a49fd84e3345)
(br 64
(pk 7 16 0x9a5eebcb0a7677a65fb27b7cb315631792fae154a21d4d164e637d8bd6213a2221a71175dd33ff67127a6a5de663629324d0434df24cffbf5d256db424f00ecd34c671cf3d64cc580dc2933fe24e760e1d72aead49ecf4d47c5)
(br 218
(pk 7 27 0x7d45663f23e7394e1d4f66e0ba6d8532bf3fc26df22624e00868928b8822ffc28f674c7ccdf59f88452dd1669eea53632e9fe1d21db64a5db6eb34ba6c0607139dc9e828b20a04fe62c6bb34c79e25ce907cc5)
(pk 9 32 0x8a593a0445744c4c819a8b233aba6332823e9e73534c512dcd74968b9fe72e749617165fcd786a289c7e8b0b7344ca24c93fb40084c46fce6ea085116235d8818d665029a3a2233c045338574219298289dfcc614fa0081f0556414a6e2716c01b514e8c46fbbe2215c42a8c329058757ddf77687deda2f58fe7d5a9c4012c9a656516dac84e69e84f6df680f8acaca6879575afb8bd27690063c448114340681d8416e4c513d84c49c5abfde924fc7e81cac8ac24335d3ce63f4d0c8add17e294e06cb4e6cf5d0dc7e962ab37124fb40d31398a8fc15843af1219cdffc7f75669af6dd68f04ffb0a968816f4269afa5d6ebc875e4c5be0d53391393dfb5d6f91069c4bc06f08bbf6ba2625a96220bd10179c1a1f5d23f31775f4d3f311970abf88e793d345929b19d425d6cd312267528b659380d44df825a3f298b267314d6db093d8ceb74225ee23fd16fa84d363ac7fd997e1a96ab2ce68b363b6cf253f79d4998cc79ef303acd36e89a0206fecfed0ba4ff5a292e960ba11947e2f009264a279fa59394ce7e21c7f61fed22957e2416145a3ce6077edbd1f9172cab2d9))))))
(br 160
(pk 9 33 0x4bbdc27dfce7cb6dca6dcd1fe31d59d853b2512f92a72ee92df0998ba49e127f69ef15a426b7ff69e7d519d47fdfb2a78b3a76468dceee4c434d89694e0b76a753f73e7772a4e3459387d72b934d4c3fa69fb2f96f9ca98f74a134fba4c40d93ee9c41c3b58c73ac9327c6fa847f189f6c271ba6c9a274d86ff5a0b085f2723610597aab4d415f5856e24c9e7613e6e55bb9ee61e93f7164ab33f6cfe4633fff7249974957b687264e54f564c6e228c2778b721915389cbf87bf2064f2989436dff4b69e5eb0afcee86f09836670a9625531dd8924fe620756cbd33a8ca6b447b373fcbd2f87a9f1d72e7fc2aea072dc4f927729fe855fb9da2dc93e84d62cb0e9fe62e95997667459c52ed0dd7ff4ec8612774101a4d84957e3f0c8a9fded2986843c6968b3129b0ba4e245c1a4f2f259ce3f3)
(br 184
(br 236
(pk 7 28 0x3187a61de6974ecd391f4797dddbf7ccb39a49b2e91793c4b7ba21f546fd924fd049c450c964793968bd867c44341abda87ddc5e11723a09ef4fb41409cc45dda65d7f219c96cf9fb72c72d68ce76d56284f6020dc9eea7103abf9f56db62df0a64c3acc241a4a1ff85c504eee927907cc6343d7136bee40e61d667731f9ba41b2c5)
(br 252
(pk 7 22 0x7200bf974061321bcca669d372d3ee961279d45e25eb84cce2a4b4f413fc8fb6d849c1a3fb081a559e4dcb13a2112f43e9b0659f9d93ec38ea8bbcead82f27995d55834fb2b263b5db613369c4fef3a3ead95911ff30db327734e1261d05d24f3886e432d06b080135749fbb49695931d5b7f9876c5)
(pk 9 31 0x1c91138da7b33b6d6a751d58e711b68f8d9c6f3969ed7d2b2287bf3f98ac90fedc0b25979742675a31f43f799ce0445c8ff273388fba9c42fcb068a22270b02fbb0bf4b139594b8ae9224ae4d95f51f18718e92cbc06ca94c979e191fee231938360546053f62dbbb78a65a731bda6951bb8e26ca581b02ce050d413fc7e2f39f9994c607085b2cf55afa6735889f44eb531c50b6dfc267da6509dfc2b0e1a602c60bfd9cf9d24e6eef34367b00aac9444bcb272ebc3f4b6ba0b4cf684d8726d9c3d61f18700aacd360b7f99114305944349975204c38a7f9c89dae430bb6129591393d57327f98eeb27f1b20223fb389a675018357f8a61c7f86d861dcffdb1f57d1b4b76713da1f059db133fa6dfb3a88696292c0b026863d8f62cb1ef5ded5184f82c45a725b4c152c340d009f83fc5c2e6ac25af8b9e220364e0de51106b913b9a3edeb184ca672797ec62713cb228294255ab24be463a991e218ae7c5e6252f003c8d31494b4f6deb3ce3ff275298bd0f85eec1c70a58a4f17a05ffcbb4d80db721928fc3253150d9f)))
(br 88
(pk 9 28 0x97fd148a587505d2e55f28a2f896d8fcbf27c638ab225c8c6bf46d8b4798f939193953045f1884ea298f92987e4e2ca153cbec58a146cf8c7c93ce29d9dc50a35b76db2b2e5f102bd82c682b8929cc891a4e2ff890e195194f7c754f9f5f2dff68b75f10f08eb10aad35040e282f49682b0c5acd248b6327189fa3ce64a16839ccb7e42719128be2a5ce69e1dc5710fe62c20715d2eed167127acce63f49257b4321a389fd1fd9cb189eb313f1a5f6da3cdad7414d33a37afc1ecb9dc03498b276f91709d1748343f712f07bbbc9cc8625f2dea04eefd5f59b09c5d262df0685b6ae9e7bf25599dec73ef58eea746a2fcc92e623a6f874376864cab20cb2e4aba12351d77cb2314beec5fe9d0d56906c125c1bf58e58d8ee9d4129d7d8a1c97e13f6ee151f3)
(br 186
(pk 0 0 0x0)
(br 244
(br 188
(pk 9 43 0x92d9014082b93fb5fe723fb6145b7a5d42d3743e2f21f698d64ff40b436f69a98e731eb521f0327c0f8d9e505ab51afa3dae7eb40b56c65756f9af47edbdb4153e30e1486fab6e7396a3cbe02c5e3a8522f321b0b94bd61a853590562df37e08e62f7298efadfedb7782d0df0a2c89a93eac842d327c0c5bb4335d7dcadf0889d2cd4477cacb95cc1982f6d6dcc82f16cb0186e5ffd90d04e6db7281d85bacda17cc7af4b398bcd6a33aa3ff645c47780d5686df5ab6f6b7a369593100e59cc86329fe2d8153f320a7fba52e734786455464405ec2b263e4e4bc96fcc3d7048aeb356bce4eac381dbdb6c36f29c809f5bfdbe38d19420549a9714cfe49baed3519ec152cba8434a5d46595ffaf0ffaf623fdde23ca17c10bd591eb4fc681b97cbd5aba4f703a5c5050139a090c6bc5f327f0582a79fc7aa3c325325157b41513a8bc34df27a648802dff57)
(br 236
(br 168
(pk 6 13 0x393f8b49c7b44e259afc1afd14e42cfcf8535ded5b482c83ffded0f5b64f899caffee52e014b34f1a636273dd)
(br 224
(pk 8 35 0x11b14be4f939779187f6d7b55b35e7f2b6be8b55b5d02f6add9c9646bd352d7c4e06dedbf2e8529d5b6dc5427f09c9e96d756d7d02f6cc86e13e2b9f3b4edb0a97dec893487845fbab7a3d5d2191529b5c944e4588c42c11cba9a67e20f2e624dc5937b41774d6c2c947e71b2d644e96eca759bac8b289bb6ec5effeab69bbda8134e61c3756ff65643b3922dccf9ecc48c7984159e927b2d1ea248b74e6c2b50c93c7e531517a3f1df704f0226bd8afd9de492d0d782c0177ed79689f77ac754a81bed2961ac577acc320eac71fe30c9a707681bdbd4bdacba455a17b50fafb9cf998dec738b09dab2fbc780fcf9c912f07e191cd6e071ae2ded9f6f5a6e2f5ab6cd7e84440f82bbdcafe020a319722e2319fd02b3251434816c85b)
(pk 9 34 0xaacdd75992ea16dd8058b765ec1686d5b7b696543ef6a6934e2b33eb4a3cd931c726a7561cfe0ba16bc14057796da5f353586e390b3e71993ee3bdb20c5de5a82965f35b0596da6a02cb28008ae4d6ea1f7b45ed08537279d30c8aafbb5e77cc9b3691598f3f8ef0aebfb159a30a1db0a1449f0d558753db3d16ab1ef429687cb2b6c1b695194e450d9e7d79df1abe9c8b46b2d1e7361279b2779c4892d66282868c2291a9fe435059f3f9ccee2a3f179c7194d7c7ea08a9679a29f112f7ff29a9d0ff1a46cfa3ded2769868588fca13989d7d2fc947f4434b4ab206b1d1e11ac58ce7255fb09ced299164e605af188ab549478090fd19c8c45050d34e77a35d4be88b9d0a8de70a8f96726b8b5639d79de7321888685409d48dd72076d0d8fd1f1372041bede5)))
(br 268
(br 176
(pk 8 20 0x10d8b49f77b7ecc7367fa82176ff2ddb3996c19c67297d2efce7371502e172964adf153174cdf411df422ab32505929729bffb945ee6e82a2178d6b34d5a4ff2e9398b1a6c79e314d09d7ebe2ebc5459a196195f8a94c7dcdbe47fe51dd8b370b6d15590501518bc8bd8ab15d28b3d8bc329a53151f77285e8bff868f62fab96934cbbc9670d84cc4593bcacb7cdf44a73f)
(br 134
(pk 1 0 0x1)
(br 206
(pk 8 26 0x1b606773f84dae69c1d854b37c2a58731eb7fb767aacaf599680da59f17e2928fde76db9588b48ae23cfca09596f9be88b4535e9e71ba0a15d58bffb5e4a7f1396a496ecbe2217ce79c4ee62af7cbc23be0edc9d4cdc9f42055645f34889f8af1392a0b7c06967dc73778285ec6e4fb98ce7f61dafbb42ab9f1fb27410105db0513816fc967c2d8140e582dbcfce8222e2d3350284db2dd634362e8b7e9222e623025adb8ba2b11d67ce7ff8ba2c105d782cf2ed92c8a1f411f6acafbbff8bd2502948de1405ec09a24ad780c1da48a72f8a9f1f70d)
(br 166
(pk 5 18 0x1ff2fa09ccf65d80dffc16fcd340b6e2a4a3f17aaded02bbd1)
(pk 9 36 0x2b7c15de6a6fcb639d996ed021de6bb6d09657286dba45150aeb4b4d20719cd7d076fd8bdd47dcc2967edcc83341588ffba6a55815871eaea5f076819f2b235829ad70b69f40b6d9bb95ffc947fd7c7e1909e2dd3bc150c06dfb0b8fd8b9e3d4c64e73df396ddca5953e38ed855a358298e372f61de6a1d0bf9b6773bcc4fe87cf6df96c01e13bc4e8da434dde248a778d39f311f717a5b75251f91bee1a86a2c366d9b64e4a960ed3edff6816eb6cfd9c85239b9df24bb2cfe0a779654b65a7f1acf96ecdf0fc9d855645ffcfe5d7f9a6565ca0bb677b0e4379954206ee8ebd64fe459bd99c913fb50889d5c482e5ec16fb817f4c71045c2437ff2517bf63f727316cb2722725ba8ead7db4365950fc789fb4a5a3ce6ea1f077af06ad37989e317fda88deff4bde9cfb47fc79f6367f64a3f04ee806ffe4a1366e3f316ddaeadd8c42964d09d64807027f03f45d09cc7ad6a7f98eba876c73b614c4ff1fda51eeb289ba1b39f696ed0f805b4dc5e4bca49778c3b5c957e811abdb3e168a77a3c947e594e4a117bda9f0ec5fb5ff63f25749dd2d35ca01da9883b18775436f6a8d027dc2a9f04c53f9291ab1ca2a1f40917b01)))))
(br 134
(pk 3 2 0xc302f7c3599)
(br 166
(pk 6 14 0x205dd117517f3aa5b180cc4376bd3e46acd2d7e4a28a03798fc94ee1915299fded7ff17b1cd)
(br 226
(br 176
(pk 7 18 0x2fc162cdc3f8b35253e4cd98f50c8a8fc94a62f04b5b3d40ba5e12716a4169bc82a65c44b9944f59aeadb05d3e6ffecbabb5f5d28b395d2533393da15aa3559cb4c15c4143fe506c9aac9181)
(pk 9 29 0x7203628e6667c369b7c97ba86da30bcead30e60575cde4a694ec157572140f421b48bdd6bc5f8ae48a06f491380d56e551b4231ca117b6dedaba6cc080dc563151ea73757ea5b35a58bc8b88d3565ae6a0a065a735d40de5645ed79655f735f3e06dedaf68e67c276993f75055b06e82fd1664e44efe6fa681b452f5baafb0f93e9ae22f4ead91d429b2adafb9fc0dbdabeb5e595fe0a0aea96ce62ae4889c15c89c1701b3763308641731bf05ba364bdeda0bbed9499d783a77ddd5a756ccaab8130b99a43a629420a7159929dce6447527059a225e45d3b7792ee4368a4cebdd650269c14a1057122195fc14624e734b6efd08889e8ff67297f3e3fb6e6910e7fb3a9b29f05f7ce6693f64c8a441b37b466db9224362b4c27fec2b654d00dcc8abf837bf05c2823f6ef45c07c7f16d0fb9477ef93feda5f769cc215a6a305ad829ff4234e170573b67245b2650d9148d5814994a7366e1bb0a6933c85586fe7d5b43edb364885b77ac02f9475284bf138f50b669d34a8da1559b3bf022255975de2b5e2f9399bcf8ef5dad806d75aff01))
(pk 9 32 0x10414882e69df936058c3cb1febf3993e5fbfc05c9758b4e1de0250902fcc44c22b95f98aac779b76c93a10d90186c06e1f05312f58d3c08d645ddb29a5a7fda564c23f37d89a192630b741b45f32fc5e35dd4289e9574fb835996ca113cb659cf9cf82ab20a17cfb4216eac3ee144e2be08d3ad1425db4289b8c3efb6d56020affe1329cbf3596d8ea9429cfc379fbbe93f02d0f856ada181991fb3ede8eb494ed757dc9cb982ebf00b6143e4fb08566e59402da615081f17eace6e82b101269e57982e840aef7f9c8a984f59a4d27207b66dd182afd0f93ed36c830ffb0a86640604db316b579b0a1f015180fb94e42d5cb13fc9fa2bcc07db6366adca2f5f745c00b4e7f4f8bc7dde6a3284c73f64b7d0d314dbaf1de391349ab1fd9d4d4231b5aa4bdb4352fbbcc61b82eb8a1299280c544e0df90862b12b269aae7e649a469cd74231db31fce0ebfb148b8ab68d)))))))
(pk 9 27 0x9ab53e4b8b31253f52e2b3cc21510b24b2bc82b882f49c8c897c9c9a8064e99538d17a7673e44f06f3947c7ea0de2adc5f8b325fb582b9ba81bc05cf3edb4e7fb37c5e0165366eeec8723e9f594fdb945e8d8bf8378bca10d649def68c61b2e89fff9c9505ffb125a9fe304826682e318bbd0dbda9f0b6c7050555e327e6424eed88897afb85e2d98ed472ea1658ebfa233b05fd8ef5f989f4f05cc4a6a323742c27f98532551667f2beeba7e9c49e46e3558d5e62802c16646a5d3161c9fbee44de691b56db31c595e7dbb7b4872c829c693f766313b9ebc7339963aa1b6dd24a4b5a82c277a649edf3105ed696cff92cc71a6c6b3fdaebfc2498b272fc86f619f5d18f56564ba2da6c3a82121a78d0668e6eace58acad07a45d565eb1141d36f935987316f99e6b14ef7b794e4759f2785b1d5a114ef31aad2494323f298aaeb9905bf3bee27f933c0e28fc8ba5b0f4e42e84e68ca11685fc87a81bcac9ace7f60fd3dde87cfb1cead742f62f6b7d33ddda47259228223e439396572a1f3bc273975db8f)))))))
(br 96
(br 220
(br 134
(pk 8 27 0x3d361f46b081c8a59341f8cb5ffc03b0cfb3ff1bb2a3039d56f34d66cf018c6872cee972523ef258eee66b38fb25e3764ff31b4c97a179adea446ac2343c1d525af171b51a3db63a66dbd682c47fffbcd2e77586ab34e7ac07acca9c97de9adbb05d1ac2eca4d5b3db6c7ae058e62d1d7ef4b4d7ec7fa5cd3c64cc98b41b56dce5865873557ed25c7ecebef7d81cf7ceddd9efd0bcc7a1525d349a56c32f073223d2df78eee74b518bcd3037c33473a6a936ca5357719a87fb554ca5c6a821d339dd7ef146ba51e21cd7227e12287)
(br 114
(pk 7 23 0x6c8a53b2def317b692a490c82fb358647e733fdc896d91f694860355a225a2e4a82834ff1572e1c218a5a136ba2c876f4d68f29def1f9cc55ced80e12515380d3262677723e19630787db6450570e0b5605dfdb03d66ea22ff157b095ae2b1bb27fb95e8c2e57e2a2cff2d9f)
(br 184
(pk 8 31 0x3946994888579e531c33cc6e648ff499d8c5e81b788bd863b90af79f60ca91533dbc44bc7dcd25b4d303e724407cce14ee0167df7625dcfbdb76f6a04e428fcff47cfb87b5eb0bbee272adca945bcfa5d91fbab51cdef5b85b3ee7f8347e87cadb1c0e924a2f2daab33beb1942b75bf8f6d421ec53fc94322a731fbde2775519859ec492a897456c9756189c2ed802bdf77196bfa1f4967dbc6362f2da3e87be1fb7e16fdaac0ae362747bc455d41944f7e86ded47d873e4b3f99d75ed1fb6c87db68640a5479fe9f34e59)
(pk 8 27 0x1c8ff3eeb2731a7b3bc971df1e770dcff31635f9fc9c9f25cfc8fe57ec2c6627b748fe88ea4ff26244a9943fb1b7f90393dd27739e5394a731a06d1ef78b27b3bd0d91ba3dfca6d3e731a96627b43677b7c8e79aec26b3d99d664a2a2d46b10788d622f2d820712f241e8d33ba4a74d69d875049e8b3b8a5ffbc86731dc867f7bd04540e8b4793529cf90c62948bd3b21cd459ac158ba4320f3b9f62a69b5d1e3f0590ccde556737bf3f6c4444a88cb278554a4b5c26d96101b3d1bc8dbb8644947a41e2286228d0c83d2ecc595dd9f8538aa28d1e31a7e3be2c9e190780c45a28fc379c392a5d35b67525b5cf6439d40e07a516cd5f8fb8b6fa09382b6f09c679a3))))
(br 196
(br 236
(pk 8 28 0x14dd0a888372cd90ddb70fc3cd36d9fe14eb269a10def074a9fe3f3ac992c66fc974b7b4c53432940bc91b79f72da1afed7dc936ca3cff2ecc4cee94d34e756873c29c87859fe9b242a15deab057b2fe2c7f8d3947bd6ed2d351ef6d7ec07cd33bcca7b61b55ade3fb0e5be3461def5947ac1945c2c7f930cae5d4cf3943310a7b256163fdb6389b1e966c9d4b790def17a596545f2bef460af5bb28534a6ac37b68059b2594ef25616813a9cfbfcc232d1e4b274d26a58a4c855d46a6c089)
(br 28
(pk 9 29 0x3420347793cfbcabf22f7a7db1e5dbe0422b1f19ca3ebb9fb099302e30b7dd829fc9edf6dd59b2350faab31c63e37ecc6c1247a648b51f516e5039f67fc93ee07dd10a3f3bdef18d9feab40c949a9390fd75298ba52c3767709138c8a5a62f07dcb4b699e4cc70ca2da14c888ee289265cb85877148bbce5a7054edef0f5858bd16773dca174e792e3f7231f1ba50dba9b619483b7c9b784db0f4d8c7ab3d834240bb139fd8a5251025186ce5558d4fedb4c9d4699421b83e4ca82bcbde4a6272320f29279de04cba689eee0795314593855ed1ae9a31f6723ec56998e5b532eec32bf1cbdce1cbd46f63772d7a52445ccec44a96b7dc3ecefbe8b0b6efb6b28b6167794201f351eb1df02db392f0f7420af63ee8c9905df3bb77b6da13e88d59347375b2ea73eff305e82df3b907ded7ad82cd5402cd5324cfec94b2b6cf7bbc2bdd8ef8f276ab6bd7cab3282269fbded1a8bec38c3468fdb508b4d435f6cd26421ba351222cf0f55b3ed568d7b4d37f8f7bec77af4b5d212bbd6f110afbe1757)
(br 268
(pk 9 31 0x46fc2fe44e22ef26452defea36dc934a2214d64c70e426e92529d049e53740d9edb72bd0f6c15fe221588b44a882e53a3c8692ba6c9ec7b1448bf2bc07cd4d93fc42a32ddb1bda757ecb293635c2c24b6ae138c57ce50caf3651e1604751652fc8bc06824a2a52e93bc9e5f13b09e628b6ae72c215fe55c3cf617c9c2bfeda6c3f12f212ab9ee3cb760adbc082b19a390bb619fced8fd2cee9b3d83cc4a45e5bbb7aae81ab2de4089459d55669cd94d31cf61a47917c914d99ec4d08a6da681d286a47cc6215a60abb8401f8b050f1547bc4ef34c34f3fd8fef37f87fe44e4f035dc0e721719af4d2abeecf79b1cd781bed930fa13894985b1b3fb47bc445de03e11f334cbcf3c2c35b7cb0aba9cd186a2fab9574b7251cd0c7e5fce434898bcd75a66ac7335327783c17cb3bceb5731f28342494fd870e93597676d3fd34e3669cf60ec05b059df1376db0b0291125f3bc4c86c5a0ad27fa69c8592150ad7f39227798e7e239e4a0a44c7019b2753be040fa3226eababc6846d8d57575f80cff7216d5cff7286298b12bd957964b2fc992e6488867791ba63ef)
(br 118
(pk 6 21 0x7791f9fe77a3f6f91f8f55f9a6cf7ecfb179fe3bfcd85a8c56696ed2c3ff296272231c561c1604bf4b0a77cc89bb66d9fc68d90d)
(br 202
(pk 7 18 0x2d22e9436432697d9bdf98bac8e5691bac2cdb152cb76728774b52ca49ee94365bb0c6d1139885992d2a307699df0742bbc416cb3c5724454d67334b427fcb49dfbe8fba2ddcc98cb5be07ce42c93aaafcc37eeb0e4dbbd3206cfb3384cab776d9a66f8acd31cd255ced1f57)
(pk 9 32 0x166bbcea8296e4c56f3fc1d9576f855d10b13713b160406cfc860d7796535eff85828efdf5bd325bb3f965b487f2635f576f9aca1b1dfed0350dbdadf3db26699d546c38c73922f269dbf65f3fd02df51d5985aaf1e36c2fab9ff0b31036815598706ab6b4a1b8d007d6935113e169db4df4231b63019a76d64fead834a6e3ee4d727f98835d5ca2fb9dfbffb1fce5d58e364e4bf5e2ef98c79db5e5a86cff06b4c4efce04f6d396c9dfed17d34c255cd1985b7cdbe4e7da617af310685eb2a05327f1f701f72cd21b275f683d2d027f93390a44e360eded3fa4d5b4ca580f9fe0d4edaf31de75616eda6dbc7d42a1df77bac9650766c80fa05a1b6bc26ab7b4d330e932dab8abbbdb6924a5955b7b63c9a05ba727e6315019aacd0bdffb65bdc97cc5a1a305435726f682b6477f98036ef9b571a726955ca841d9b6ef5a4c77c4d33302409031a993bc6dc6b1c77f99fe61ab834f6c9926f33e9b7573b0ff269a6c9d47ef3b649fec6cfb4d39af3ae1623ffd0231b67cd46aba2e3966bea61e3e30ec3))))))
(br 184
(br 236
(pk 9 30 0x7510cca6c89e1ea432edfaa43f5dc622151b10ca528bcb7952c3f30c9745ecf85808addade0b8c0ef399c2d02dc6d697b5af4780597675364c7fd8c7ab265a60a0543479b227402ec34b7880f8f76f559a6d7bdb3e22756dd1889845e919e17b6cfe2774b19f8eb7a8f34e9287d56754139805896cfe4e6433381b3abde40a216e829468b6fcc5d1488f556dec167c1d29d1e2dda25d14eed2e87c54e6f33d80f85b365472d6fc2cd4c2ded74bcd02daf17a7c8fadeff2fdc9849c275a4fe3748b7ccc727d74f3c22899616d64a1faecce2f3daee3658dfb2a1931e782b917a19cac77493247d7dcaff355a8e5965ef0b9e70ede864cf77194ce4374bda2f17a94677f108447fe6de1fc3e074096d5a8bdd2f6f2861b7dd5a95390f113f865ec63b7928afec0177dcd385f3e05cf13ba9ef631501f2dfca1927c1c32ada74f8585e0b9eff19e2d58eabee96f78be8eeb052ee9721a6cbd49444528d303e599c0e77413d93932289)
(br 28
(pk 9 36 0x1b22afca5ed39a37b7a973874919c9dd4156d31af452241484753f0a5d528c2ead38cfd217dd5ff054f1b334815f68d852752bca236ee1a6fb3bb7a12e90788524f74661644bc2d27bcda6ba2174b183cf693ef057f1bde46439c93bb40f2902d947bda0a6a267bbf79dd9f71d76ce93cf1b1c493291b4c9fe6908da25e408d5a71dded9dcea13461abdaf78bd873e88b906b2c549050fcf168c79235630c6ded3ed2cff06a3d02adb5e69c24678b0f90fd8643f46099f70251f594e4ca6372596c80ce7b18aadda4ccfec4b06a48a4af68cf2bcaeb34efdd59c8b692bf9a61917b3dd23579aac6315ef2ca8f5d1f8bc320b2c97cf1ecaba847c5164c3c3f3e3ded328eac738c3005908243c12ee2f56db60d51f0f5d58bde2c38a6ec76b8966a13ed616eed04ff58757)
(br 268
(pk 9 27 0x36474c67bd0c281906ae1f75fa5b0bdb48634eae87cea69c753f3d62ae6ab0c0f961e16bac71b2dd9a740b05bda6de162f2196f6ddd638dc3e8f43643732133779d7974d3b0b3a9a68ff28f6b0ebad0f854367b4091f0d11f04c1a3a3afbd3206c15d6abb6d9cabbdeabe908b4c73ab85518fa253269ae9dc5e142fe7b398ab3f94e48dbdb7635365e663843e547d46bee3fd5bf641750a591cb99a62f612047acfc5d7b5a725b92e8a59112f990d38aea0a10e79bdbf05bc402c06bafe3fa0434d7c3e0682cb47b08fce62f86cd70b02c1a7ed6d96585aac1a5bb7882c3687d02d1ed7aca0af605b7896e6de3f8917daebadb672dea4e464b7bb9fb505afbb940ee7b4cc6c5dc785932b7ba424d6285af7b50d9d59e7dc287cc15ecdba30637c85ab47c15db0a77728636e368f6bc969e0ea17f1792cfb9af6dfb50469c34970d82bf624c20d78a3db65aa34362f1eb5940aebe62586bc8547c1a5a0baf35e05061f02a3f85b649909cd947c6ab1e1339d7117b25ebd0da0aefbc2ddbabf7634c47e1f40bc4f6d7965108c3bfb0b748b25b3e278ba7ddaf05736f47cb7ada3fb1cea4bcf2dfd20af6ab34c47cc468cc2eae5aff)
(pk 8 29 0x17dcea960160d31c7dd5b1080f9fd0f8fa17a05b6d79d70b267f631e16e5678fbbcd0fbdaa334cca267f6f351b6e30d560798700f328529de2f33ab8d865ab09e0630c81e92070b17b6db272150c31cb8c34bb093c860f7494a048c3447f83451497dbd2db26985b60b43e992650de6c203ee531cb6a8d0d99dd218dd59d4965d16de0a508b7aed8cfcff25c79aff6a3e0e37ed1d6d3186c2c1975e1a69c75f113b160496b4e5e2e90a06bc5edbf34e5a2f5967c30ee368f6dbc6ae412fdae89fe1f49cea5d147773228407cc3a8d56776ea7214fe5059f603e2f393ef6f478eaff962900fbbab847c59f35))))
(br 88
(pk 8 25 0x4b87fb6033db0afd3b1907a1b310a272235a4856de311e90fb232e6b6312eda780bad252dd1e673da098acd8548531ae5be7b2f393a47e6a10ddb653a6746f59865fb63bb88b59edbde06ca76f8dfe51416592e6a0b0d91bb66e521835be92f6b3708b8a75a76bc397ebadb29d2d1bdbeb76ba6a081c5e731cd11265cfc974a8f0c89111f72f2d1abf4bbf5a10f406c227311fade0f6fa699ddcea2316de864eecefcba68c59a521ba4f67786edbe31b8717c7a35cb653a5eb92917c1d0524ee29c9ca5bc38fb14e57bb90d1f3)
(br 256
(br 134
(pk 8 25 0x68403bc68616e86c3397f8431862db7a65e27bd853c3d61ebb0d2e7e268dcb7b8ddd0e6d432cb7854caeed8ce9f0bd793d2d1f2eabcffefb6d8a668212f7337f1a8c7dd6f16f990bf7fbb0f587add3b1b37436f6b64965f6fc1788deb4d6111fdf3bbab35926ad14b7cdff7d866174b922f126ad439a839ba7ab0dd8d987d82d050d933618d6502c7dc40b736850fb7cbe9699eec2b6f03bba8f2d194d0ac37bc65777af0bf0b738d34b5bc482bd0c545bd22fa90853c6c9f9d2975edf09fd874e7f874e6b2ead186a31f7776f137d2e0843abdb2ad284375ec479fe8775)
(br 114
(pk 7 22 0x33dfb4b1787a434ed560f67c7da5e325b5f27384c5fa52e907ad4f66f8c6ea3d06ee1c9b124dcd217f1cf8f8dbadf88d9ad2a08fb9206bb8a04b39483426145e88cfe44d5f0f58b3be29fe2a8fdb)
(br 94
(pk 6 16 0x43aca6f64cd4f77358852c9aea49071ef7c9c4f17c3e239e3de8f49d22b74462c3215138562f9)
(br 174
(pk 7 24 0x7744abfa09f6db2bc5ed7114a5adf4d9890c47a49e9a0f0cb1b0b35d69410dd6f7b5348f8d4be358b2c40f4b4d496fa1d3610ec5ec9c4b9e4ba6afc06698d4be0717dacbf4d97ac4943f8377467ba7df33ddc7db7e59775c5)
(br 66
(pk 5 21 0xdee7ba77b5873f97d841a5a8f23e2ca2c3ee8733d1e43fd6650b60ec3eea6f3e77)
(br 162
(pk 7 23 0x16eff619fd0d8b2439cf885b076f69ec7dd1eba53a2103b3cb68ffa10a90e0b9e5b8eb3582fd6b311f3f25749fc153ccdde2c2275d28f3d6167da0ac39c868877206ea0bf74f8c54069743ef6ba87df0583b21f7cd0c5994d3)
(br 54
(pk 9 28 0x54ca11ec28f951eee8fc95d59e5377b6b5e7f93c320ce847b8b5f70f7b60d2ca5bb37afda9a4c6d30c3ebda106a2c1536773a77b0b2441ac2ca103d84ee4f631fad41da3c1a2c8f66547d5633c507a05bff8eb748f606191ed8e2e498c509ed569a0f2a1b7567fbd9875a8abde451e9735accd30ca692dda1f948b3d61420cbdef9fc5581f6966ee90a0163eedb32a1bc532a3e191acb6ece36b31eb56de2c1687058b3fc7bbac1945c360a13b0ce42fd6150a13df9187e25d694ee47dfc6b92ed9ee05839badfc8fda5871642b6152d7494c3b6cf582e16cf7ff39cca7f2ca0c42da42d80fbff95e81bd34b0b3b9873d67bb0cd316742727f8b223e2b7ac7b0a1dbde390bcacddf596530e4b31d709bdedb397305ba27bfc5d17a4f7aae2c7fc877bc94b4e6b0d75a2d9e7dc271905d09c85393f338e3686face4a8b273ef0532a590e2f9cc97ba95ff5f6f)
(pk 8 21 0xb42629d733acc0e439ed048f2a39f26263ba5f8a1393d56e9478a9483a7e62734ad791f437ca2ca49cb16f78d40a9fdd806e41e542d816db2652e8aa4bd8640ac5841e920b749447f94e5cce4bc62458af6053d60a7fa1d61994e4fce7df6f22dfdbe248a93b7c5f145a4f4a630ac416eba862077215d5af1ed1b0cba7249af5a4dc20a9e6b415bce6e9ccff39f78a4eb1edf5b70b))))))))
(br 188
(pk 8 29 0x328b26e252407cdb698c75a5bd0d842214481cee8b0d01a2e1607a6951a6e702399251b26ed72d7f0cb2c19457b04c7a7ce4bcff081db2a06f2ea0a0bb646ac4ca3ce696cdc5407af7b4b2ab6c2cef3a8f5a49feab17a7c7215eda814d2ad83b0963afbb5eb79b201665fd8627312cf4cbe36cdc5431c572827f96c9034c7fdb0b1781f0dab603479de9f559d5876f84e8296034ffbc3131b0ef6bc05a098dfb3df59fe6a17a28be5bc8d93284b6c69a5b0e7fbeb17ddedf05622a7347913d82d5f989e524aab6b91092d20afa34ea7b7b5be00b7fd5c8d2deef3a9ec6a036faaeaba3)
(br 28
(br 72
(pk 7 20 0xa51248aed9cc93ada824aa3dd23aa911f253c8cb80ed312ee4a94916bc8d96d6714d58444f262c41e48b148e79575705443576d8424e9f2f01ecf3bc95d28d3dba8be8c10d5c636a34b9a61255d473b2aa18de55d9ce5ee67957575e89cfb18efeee31c4e3210dd45e7fbde4f8bf93903e44c25b57f3)
(pk 9 26 0x44e9b537ff4636f7987ff80d10cbeb0760fa31e68bebc2c6caca2eb6604f7c78346cebca361c45af8d059f061c5bee3f2518db0b27f5e0d3ec55e665065016b48bcb28b2246fc6b7a69d3e31b7be64154bd7d5c22e5b215518d9e76c23bf7dc31b72bee7d9949207d8d3214dc5f3134058d39aab68d2cadf7b6ae4979cf9e61b5609851f68834c74fbdc7736444323f67b5ec734e2fe5016363792ac6ab393f43faf478350d9c9940d7782b9437aadb7bec73645219559c954a03e0af6b7d7ede9ca7dc16347e35179bdfd82b873b894f9569d8f45e9ff5702aaebd068b22aab4f8c6fcc3dc894eaeb2f9c3a6954ec7dd57a304e559e52c62f0e2f9b7a79bfd4630e1a89ab8c7e51ffcbeda65ab193cee197bd56df0fdf3af194ef2a3536407cff2538735e3531b72a1b3d9ee31f6c5efe518f6542bc98b3c86678a518552725e7273b67783d858c82c8a3ff2f0f8f9151ea7f9c8c886e6731bd85ef47f99c8651434f317457be9050596facc39de8d729fcff31c7e2af68bd1ef7a8e1b75))
(br 236
(pk 9 30 0xfe148172f7a580aeb8efc07cd09fba4fe7254e53f1ec71fc72bfb1def0b6bef160ad90f6157f0ca2d7eadb6d858e7540bda7dcbf2f14dcebfb1de2ca8d1827a31fb94a362194b46a7c02d281572b1def7b2bc7efd9f69f0ddfb56d7dcca03e93022f3f9b251bbd1a1cd16c722b300b75907a34d92d72b0ef6a650d87dcfe03ee5179b2f6bdfaf1c8535a4a2cc546d09de7b638bdeddb25b48e76cd3bda629677a650d929edaf1fc517915b40ef639d586eb291f878468e353e0a5947934a82bdf16154f8ff1a6463b951e99253a9b265698287f14173c552e73813e5e4e40f8c65bca4a1b30e6206cef0ad09edd5ed47b1dffdefba1022bd8bcd3a7cef46807d8583d7de8d43eef05d098aeab6fd82df717bdbaf365324a1d8be5d338aa3398bded23514782916db0e2453717d462ca0634542cbfbde4abee2f194d3a7ded057b116ca66ac4b4d5fb5eb00b66ed093c49b2ada1f3a9dec2cf6ab7bca3927f4f9a93e2db4b451a6888bfce4bc15ec148d59c85230273eff3)
(br 268
(pk 9 34 0xd5b29f491f7fb5582baa69f327f0b187187d7bda7ac79f262ba86fdebf5bc751d473f31501f358fda6c2cc5edbb634e3cd38698adb165b747a1b05d7bdebf31dde1a88b6582cb29df4631c34f6cd66398d8b261d8504c50dae9de2f220b947af4fc69ca5910a3666b6ebf469de1a0fff31a3515e1a9686dfc442b6efb81a235136cee2b4c45b7b760569964b4aca2fba25e4cfb4fe24f37b08629b7e429682efd3989dc8f56a8431b7f1f77bc5f6f309512b1b647e24f22d09dba2bdf69db0fc2b4e721664268a2f93ed8bcfe71b43f85829de87d330d9cb5e86cdb779a687e3c5d157e78d9cc9588cddb286d323ee0b85a3cc50fbde69eb802def0ec0bb6f7bda59c869ae18df20b935c913bd8e3d67b178352e3431b79118a6b6c57b44f28b7fbc0ae44ee5b7827b9f9504c51ec66ca1b40b1ac3e8b2daf6ed8bc47cc63a7cfb8d92dfb6d305fb71a1cf74b4c6bf9e62a0bafab7ec72176cf75fa1f4695eab31c2aab79bde61c7dd74fe5a35b483b7ff17a7ded06ba88d1bfc698c3bfc3547b4f57)
(br 176
(pk 8 29 0x880d9fe31c570929c9f96a8f6c5e0db494669c3634d466b217e0aea2e950f262725bd8b59dd467233b6fd836d286c5e7dc97748f51ac98a765bcc6d9ea30362f5f72db3484d66fb61f8363d4172d06a1f17da5de56c5f78c33646b5a6221db28fa40ae47e192d34c1a31bb4ba80f94717a1598c6c5b6c580cb42d9fe6cda45fdf558bcb4b508ff5b5fb1ff426fc3e6f9ac8ff86c15de5382ea345c7d4b4d32ecc6e64e7941da7cc3b0b)
(pk 9 34 0x1bafe04fe2ac6b281b7edbda496c965b4b0b30e065bc39d58ef6a7c5eef24afcef30e9a96141b2fc2b4e02836073b9ce05046b3320a36dbae0782dddb03659cb5cf5178394cb6f0395082bbd0f92e4927db1eb7e27d7f25ffaf050fc9d04d41939227f3b093876d04b52dfb6f9d47e3f869a85ed18eef394fcef3964dbdbef6982eac3f9f69bb5e5b5fb4d26a13f9c81f329c8529d0dda2da1559a8c728492d934e3a9ae64470b17a2e0ec69ce4363c5d153e960d47c362ef296276106912a2782cc8156987314d2beef6b7dd28b6389a2915f8362d9f09b1863ee06c5ef6ba50da646b69820ed1e6ca5e79c84e881f2cc42b1e4b5a739f4606546c2df1b01dbc6b2829a4c3b7d3b479469747b641d8dfb4a651eef4b4f835292c6fbbed2810681a15d49fd782ed903eda4f91bee390d03e3bf420a45040db5ca7150d6503be22ef2ef5b0e1965b6443e1a2f3bd35fe27e0428434ff6d86561d2c148bbc814bd788cec0582a7763e5266936e3fcc30e5a77ebcd343e356f9af321ab7e5802db27f93304eb57)))))))))))
(br 88
(br 114
(pk 8 32 0x25b7d87bcbde031d6db5fb5c4ff22f6b92d0cb65c2ffd94c06a5f2ee174a74ebe4a65a1d6b05fc9b47286a712f9338a704ff96bf6338ca765e9cd29cd99cc939390d1f92bde5e9dd7c1eb57e949c4c5d2c277b7c71236f390e12433876d8c3161246c86dfde92d9d74eed29f688fdcd21b18cfd28240cb8ffe48bf7e2fa4c1acdc8729d2ebf9f10c26e29c7598727eeb581a4303e4d992ec4972ec5f07319ce6336b31aefc53bf598c0fd3a7304972dd0c86ffd9617cb52dbab7a4baf524af2974928e98dc45e834bb2ddc5)
(pk 9 33 0x23ca72fad312fbde975272c69ff01b5de7229a7d97a220e63a76670ae5fa17b5cab14e639f244f7921d648ade9ee2f4b9cc1ef7a64ac96e936d90de28d777ca0bcbf48dd0bd8d4c68453427e735bdfb229e722798c51791927245acceee12f245057705827dbbb5bdfb313994d2c7e47a4673bba4c4a53b776271907ea4670a63917227a9b7a7b0789e271919c0c0745f94526f485a84217247bb5bdfb74bf529c42f2ec91388f27d833f2d6624f7e9ca28bcb7c60a4575492cc5d227291924b891ae41927f97b9cc94127cb8ee25f9ff64be489f8444e06e33d6350edd9b75663bf63be7fc62c634580dcabd2dd26960f22670a7eb1f279dca99c8d68662df0a3dd11204f23f79d044f67516bf270adf38c9392222e2274afe721f91eee92930991bd4c929e6bbd83f2f0f2fe085ebf622994a51edd40e4e14e13dd1111fa343a0ba2cb4a4ce532fa041d9ed1e936d8d41e43674c53574fb27bb2fd4b9ee7571a3))
(br 64
(br 102
(pk 8 30 0x6fa79fe6196776754303c973eae1fd5cabb5b7a5b9fe329d3ba85357d71ddd5da76f9170f7193357469ec6a9f3fce9dbeea69d2c248dafa0efd458abcb612fa30d1632bbb3feac61abd1988b2b4bc41a69b942a0ae79af1834dba1acc075f2d01d7afd1ad4f937c5ebdc0d8b2967bcce282e5445b8d6c6253e53854fc2a5382e9b4f16eff038870dcaf09acd6f03ad49e6b72e10fe5d268f26434dae340e4f413fdae8b5a9a0b762133da6f197c9ec2fd2d75126a51ed73dd4724889e8f154d86e7503a7cb529392ce6eb5cc68606d165a2d799b0e91734e4b5167b9cc68aa643d1f92e7a09ce137aa60f099173174949c49f9d)
(br 94
(pk 7 25 0x3dcea9e53f16f9efe934f570195714a5038792e7e8b152ae322c84bf488ebc9cf2a49ca6e1208a91f3097cbada4c433a2447e346753e097cceb9c267b5fafa4693ca96bae465c428b72624e0a6ae0f73b0a76ab6f4c5e692fd019171)
(pk 9 25 0xe42aae0b32be910514a32402af77d6645d05826e7baaffbcf0555d32448dafae701cabe3087efe45f4da4ba5048662bf15d4ab98f901c500e4957b53998c665c55c70e2ba803755a439c455a16751646c3d961bd070787a46dd22a492a7652f78fb47f427cc0309da7916294a0dfe24b93a4d6f6751f09c4aeb0932e9efd4b5f9ec0ecff79e2e4f1171afa33caa92a7e31494fb639faac86463bee4e495dd0f89a6be81dd22a7b58613be01fab09fda24a7b5d2cc4b729b1ade0db6eacd758a3f5257eb7917173c4ff78cff79ccbe9b59ae92ad4b74ec5792eb25c9c554975a3d6f3bd3247c4f390745c60bd25a591eb21d7d076509258c9fed33c4f2773a11379138c98d2f26ea17e31d6e5f4d5f52d8a1171b911f2263165c038aa4e64c8b09fa197f384f974a14a5baca623e55ed0d3925c1a63522864f393c94549fbbe507eadd271939cb842a458d75aae9e31564f71bf2ec6bad0fa6aaee4a67bcece513ad4f7be8516fe552722707b7d7593cc4647513e8475cf38bf69f8d)))
(br 74
(pk 8 24 0x30a2613b8b165ba0de45cbd4b6075a8d59fc9cbd2193887afd86b96eec7b957486aa2a96445b7b55c6719ceb0f52e9219f9ffe720eea0ceeae9b0d06f2b299152c3c30206a36eca2c27cc770ae494d94f96eb50b6fd81ce2cf4bfe853ca77229e110ac25296f94ee670ca0dee5fa16ce2b5b79ca97271687eee9a099646d5c8638f48a9262c75fd729341d9e614b4427e4753996ab038eb24ee4d29e62e967b08538ea923e779c51a59a3117c93c2ba4e26ca7de79d151a9d68d1d70b5d65e9dd2e73ca2c87598a3609847a55d3dface946753b9395772822799392572ad434abb98efec81d9ea67f)
(br 102
(pk 8 32 0x3af208708cf043ae1aba6cc4e67c6746d34ab94c2ee2ef9aae244434455714688cf57c2074906f49570ffa4b494c47b92a21296e57640e8b888544aaea455ec3721e4b5304917f157968f2d2aa3abf704c4befad697884288b2ec835c4960ad5f083c75e4979e1d6aee6ac67f3d912456ae8b9c869481f7a11a882794d7eb5ce2c2f75bcd66aa5548b92c0fb5eab6da8e2c8612374d94c1edb9282e5aa37d62cad2f146a3cbe734b3fd3e8b4d06989a6e57648a7935ae674d914791e44a76b81e48ef624ba5189523c170f24ad0597a2129d1e754d81cce458455ae0623e6a36081e51ad47cb1acc442ff4f9385482ea7f2d78a656f6da7ce70b4598b083ca6e92938b5e45c9f9d)
(br 134
(pk 5 20 0x751d68e5bdadb555af47a08e74f34e771a86a73b7fc4b0eeb36407cf3ab13e056f09)
(br 174
(pk 7 17 0xdcef9d20569d98f4d3114a215c84f15e5fd17dc572e94ec2dbf622f7cf72442bddfa52db114f3973c4e16dfb1aadf161a7fcf6b792a49273c508a9493c45dce73a4693893c916fa689c1dfce4646bf3)
(pk 9 27 0x398d0a85a4fb63f05cf0c9b7cba8ef71b01e9e77985ed83b7bcb29ed1fe20ae7bb13c524a5b8282a9c2ce4a906eb0abd875cffd13d8ec3b67762a967b7739192c93434e41a27038b2a6249619be2a452caf73bdb4b7682ce819904b2f9129ce759de0397a53a4a68eb14923d7501a1e8ce759de5aebffc6c8d98de7703a64ef47955fd875a37e614bcc55d63f67929e68f485329054f4b06f28ab2a92f67fc976c81cd6fd679a746ad44243e5d43940761ed9eb13ede2afcfa7b23bc9a4ae76d1a5a49d2c1afe12f94d7561236e9226a2de49f355f24f04fc8c53c2746a5db33d24a451cbafec3dce8776019ce2bf4c7dbe52492ee93889c9e214ecaaa494bf4fe288f957536fb2bac6a2bc28a10b603cec3613d9e7f151a3f09e3f24bff2e772dc9c972a1929bcdfbd78e503cad78a17ec2da64d95bcc2144e7d885186fd5bf6e2c19e5a252026b400ca6fd72a36cead773f1df7d7e2a0f03a2c9c27e43584f93fd368f6bb3a925a8161138abe44f341ba7bde625225779c879c5d28d75a3))))))))))))))),
(br 134
(pk 9 32 0x78cfb5c6aa9495a4a2abf52ebf010f4b710a765e867a4ee290f18a9a4cbe2ae4890cf60789f00c78a588747ec32333b4f734c1e2aa5008bd9e9dbcfde9301a64f7a184cacee2ae42a8b98974d865ef0f22461198fcd4fef8f30073e3c8b91ed35191eb711aac539f0039e7a99eb401920778a4c2a54073d8fa8cbd493a44c0fe501caa79c181b8f252bce729ea8d53af49f41563dbe625303a38e9010f50645c7d3a45527e72e1529af8c40ab18fe92bca6ee23fde936f8eb3e23769ef257319ee96f84cee078f00917118a654b716e1ef149959d24d9b4317f9015a9c7b952e4717ad56c44ae625d2cf88ded4cb552655ed9eff1150781c64233b4568c12ac770ff97c11ec1cf729954ed25c9680edb191353e322b5fb92bdae8e5f35c4c6717a69d39a647e3e7d8dafdad43275239193e5591bb4934300f232b0cb99be8e11b76fad26f6b7e089)
(br 151
(br 135
(pk 0 0 0x0)
(br 115
(pk 0 0 0x0)
(br 137
(pk 6 22 0x82ee45e2ecc867fc6990ad4779d97a7fe2b38bf4660bd67061e81b3bc911c1c41a97f0bc66be24b8afdd25526f0d2b5339a65ba7645c4206ca77490716072fb591fca0f)
(pk 9 39 0x497ff4787adb9dd16210028e8b730195e0d04dfc92ffc93334ec76c16f9c4133891b4ed06cdcbd2d0ea6d054bf42b236ffebadae67154fe769ffa34be5d81dfa8271bf22dac09ebb7d9b89d2ed66fab6e53968d43abace7408aa9d9fdfa57aff8e0aa3a19be8378a5b29ce6ffe1bafc6a21459dc3a11cdbf455359ee471580e5a2ce98a7d35d20f298bc8d1686bdf774fa34df236f4028def69875a9b2f7eab3075ee2754ad5fa8f338ffabc427382e4717eed675880c8d0724cee88ed1305616fc7fa95e467da0cbd0384d6a738aa1db25108c04660b847befd339bf7fae0995e2ab7c429bb0dcfb5a9ce0b99e68461e59a987684fbb5af672d7ed1e0105ecdbe8e74c467dade7fe9d8ccb3fd1b5ca6ba9079fe58469f3d86edf14ea906647239307fe7872ec173a6579fd3e33bf7e8db2c961e53038aa5e1181ba7dfb15526756f916f60172cb55b1f1583ff5aed942fb339c0397898ab47670033e6275ab64b768ed4b7fc7fdf625a391f16f722d7a1592c1ed496769be579d0bc033423611a8d8afafdbc51e5ee55f84c0d80556c7d9d3fe6707ad5acd76756368de3ac8b9ff5f8558f4ac46c4d7e50bff4e72f4174d5a99c374b5200b5f8e45c92a4ed5))))
(br 161
(br 113
(pk 6 30 0x1dc5514ed6f154d6cf19857e64702975159539a20320e088a3ef8488a51cfde79f498ab6b34f84d3432d50790dfa2f4b94cf7)
(br 135
(pk 8 30 0x159f25034ac06df9ff351b3a06ded5a8d504897c3a732d27f5d666fb3a3ebf56a772d2f0e3b9b9c4c2a009acce8d5ab5eb37b4b44d1c22e6b2f898927c1c7384e2c1923874ee7397d4c0268ee7e3a2ce603da91299fa5e46907ae0d4ed6a10599ce38394e4a1cf2626826baf8d6a72efe03a0d2e7f14f4e012996e2059ce12f68ccb71b43ac5d28c8bc8bacd9d2d3b91d16a39a2d2527)
(br 115
(pk 0 0 0x0)
(br 154
(pk 5 24 0xf6891b371a874c44635e203749296ab6b34f8484c865f4d3983d2ed7)
(br 137
(pk 8 29 0x59ced261ba5cfe9bcf0d061dda2f093ba3f3c4ddd6d3784cd68f09f319f37007e6f719acc3c00c467f0f7e8687f0f33a4dd562eb670115bf4ffb873ecbeb7056dda121e8b3a69b0d2cc0f7fe334fb6ef874379f67f4dec47991e46f984bff5990c46333ec26db879e60f62e75fa5d6f108daab3fe06d168f84dca2f29c0fcf1416fefd15ba4aa097b356dd21d0f4467b90cfb0f05c34bb6dc3cd550f1f4b703098bf2fdfc7f030d09b9c8f86ff68769dde7155263d5361a738add27f4b83e0c7f47c10cdc841374379ff90f3c56973fb6e0b96ea439c9b0d7705dd2db97d327f15a5d1dae27de21ea6fd52edb73ec067fe33729aa25d286f4b83c1c3b4352e1e84cf709199368d154bb6ca1e8ccb75f4fa3d3b4191d668253344dcf0f5d2dbb5d364dc1ce8f38f27)
(br 125
(pk 1 0 0x77)
(br 131
(br 157
(pk 8 40 0x789005281b2d4dbf54a8dbe16e24946e5d84d053e330b6298b6b8da7f1548e5e99468a85ae253784cea472dafd9a674cfd35a7c6e2a85e0206caa9d388e6d11dadc8e36f9a5b1d64a46d6a5abfe1b62d9d3f4038f951ac1e3ea3796a2e76518abb43da37a7654b5b2a8d4cfb3f5ee3583cb55b4d9769f0dc5b80b5d161329d3fe7dad53b833eb00a0b7a520367fd6eee3bd59162dcaa8f9476904aa7d1e8b099ec24b466e52967)
(br 160
(pk 7 25 0x6708f6a55041e8d331184d34ad88d34271bc5fdaa2e96d1dbc447da9505c947d1d4e75f968aa13673ce0c9319bf8273241a9847065c06e557eaac2698654b546673b41c76bcdff933163382e4bad079ffbf4b74c3523ce5ca403832dc5abf6777)
(pk 9 30 0x2343ca6c7ce9a2dda292ccbc0e0119b5dfa74c76b1f7883b469ee7c8b9bbf14bb858d9ff97de82e3d5667fefd37a5e259db5c2625030dd34a601f320c76a5da69da6a385a9b6cb929269f78a9299fe3b05e0f3ed36555ae97529dbf497833f51d2d9ff3f94dca0724c26b78bdfa473fa2d28bf254bf981decfa4b966294bf9c68aa4ba3bda14f2e463fbcff53679fbca3f12375c79c694e6ebc0104b3e0e136b9ddb288f356f7692f03793f3a8447fd11f7a250f1994b38b67c1f2ef4e7db943d59a6a7612827b9a62d835180fb5394f30f2163e2541cb8f51283d1bd66a3b1b0b60dffe68b50f2a15d75213642cdc0da68d335ad2f3ecf73a69d8cd8fbff35e5b1461e6b1f5fb4c300a0dff26c5211892d51b12d1a0cfb0f58db5daa74cffa76b725c9b9f6ba8cf74181b3ff41599ad1c00bcd49ff4ee2c149509b5fd26a989871646c74c3705cea33fd4b96b1bc475a830012b6a75410f1f42a2c9b4979bd3b1ed4c2f6b3ed460e7e9484a2ddc2d9f1522e3e88d879ff81d05667779a2dda03a80a385b2a1e8eda319848dcb4ee534d1daf6831da1e0cda6beb94eea38b11ff493524b9f4fb678f)))
(pk 8 45 0x1fb419b4981cce5ae518fe7809051b155768354bc42a3a15f1fb2877c7d06357fe3aa0969f7be151e937999ee883dc213875203dfa277412a29539f657a343a4628d103112a829d11d67380d3bbf49ad56f0f4ce2a8ccf73ecea83ef05da29d875be23ffdae5f3f66d412dc7596a93c7655bc4ed1e5117b936665fbf80c0e1e8aa7db988c588b588a6f236368cc46561be89556c3d3ff47046820d448e3b80926d93ecea030a4ea89da7d8aa1eb3c06cef78ac428df308288fa1ea768d5a96e21f367ab6115fbbb5ef79d56a671b4b703a4c566b521dfd0df4609cc468d4a629f09acc245e974d21b541e53))))))))
(br 131
(br 160
(br 137
(pk 5 13 0x5bd2c5c586e8f4d09a094bb4b5ca53830e554a0e3b65c0777)
(br 149
(pk 9 36 0x490b74c355c97d62cbb039ce86d758aaf4e561b82e1da8ece61fc4936f75963e755a916f711ff53b0accc3c57d36e3ab7240673b1f4766aa3324e0d6a3f91cb92fc8317986fda8ced4ba4dd659b95bf4a37510af9ce0ba90fe2aa9363eed3eb752931bf66f3e04daa94a7cc4a8c446a626ff123a4d46534bb1f7ed75c79362d5fcb98976fa9acaf0dd5b51a48ffaf80c17078ed56c4c2849ffac550184dbe0b97d1fcc5f154ed30e5ba4c519583976b5150ae2dfa30ece09bddc82b76a91d52f6f0c7cccc03d1bccc5d7d6b758ed7f29f642d925795b5f518842765db28be2b7653eff8926dcadff66e47cbb4f9ce1301a6dda4917ddabd0dc7fc2e11d7a5f09aac7ab10ad6e2d4fac6c06215f76d96d310dd56ce01b979d8560e4bfe9b71e7bade3372798b6b61695bcf6539d6f1982e7ba5d4c4feddb93105c263333af53ddd9bac146563306d7dfaab4da37946b739dc76f4bd3dc41afcb86e6705d49379da0747879e981c46033ce1b0795e47ca83feab986a4ceb569b9591acaeb47697518eaa563ff2eed09b1fe58d)
(br 177
(pk 4 11 0x62973b91c0e6faf9ee6b2d4199cecc1)
(br 84
(pk 6 17 0x3cd6cb988ab95346d0b5db3216bb454c51dfa3fee503a4d59e7061b99c62a67ec59e7c7)
(br 97
(pk 5 18 0x837e8f6fbb55b2910bf406295f721597199cbc70cc2e9a9207)
(br 103
(pk 5 24 0x12e1ebf1f4ea6b3fef4e9da68daa34765d9ff96e334c3238676afd3b94d568b)
(pk 9 36 0x3dc73fef4ef16fafcbd72a69ddf55a36df53a6ecbc5e9eb6936f9da4d5ea5e8f53b9de76a3d06531ffa346b6f7ebe46a3d7e36a2dfaf14c311be53b4bd51da9767b87f8d4f9daa36ddce25e7c565d83cf756e6c7e8795137a7d6bea1eb1b8d64ed6fbb2f1078a8e85f0f17ab4f74dc13ea1ffa480db59c384169bb39caf2b7eb7a9b4d72a946f3fa5b238a847bf7ff236fd07b94f735da83abfee506d6f4b6e3a7d1da4c6669aeb1491bb531f7f31f2a2f9094e3f949db3619b594c2847d4711f25353b5d682471547696d367b94f472e11c921ef4e47c8d95857e730c78bb2933b47d9253a6cfb10bf5c751a37a76739ee2a96c8e9a15dab962c45bff3b5b2a769a2a117d4c5f45d7e1c538de53bb918119ff9778a91523a61976828b0b8276fe4adefacd33aa0bdec7d1adb764eea35d6e3fd4669dbf447f329c423aca69b38e9a69a35fa77764ea7f5d6a34d97a2129c667e97dd93b7cca647578a9e6ecb6e33720f3b4fe531529dace705c3772ad56e2bc8d2bcd6234b4afebf376446a979d184de3307df95af856fe0a53e577e15aec1eab0dd5b76857049f2b6dba0c3723e7fcc66699e704f3769769930eee15b9c478b0ed2b47ef82e5d7ca7bb1)))))))
(br 157
(br 114
(pk 8 24 0x78faa752d8fd57a996e471d617c195b7fc6623d376a36acc3ac8d1a9f4b6a3017fd7d67b07a8c427500bd3adc8bbb25452237ed37a6d1a8f127b2f2d56d06299f3fe3363ed617c11fa1e267d910a74af1ae26b35fd8dc7a7c2c9b41369d3ea25bee3916d71535d1b1e96cbe459eaeca2e2d5ec26165ae998b0ebbf6f8c7d4ef1e6c29db1b0113f6ad61ceffdaf0663e7fe9f36cda098311c258feb8e782b72256098aaa2e8246f6496cb7015aa0c2b9f46f06d764ad7a0b8842b53220f4763e8db4ffeac1416268dbefd006acaa8b7826fc7635c7a0d6a0ddce06912af056b79f226d88c1459f471febae7e9fb56bd77)
(pk 8 31 0x153db8e3fe55d95bba757d1d6e5479c77b930e0c7d2d22e231078f9691b6b198d653a7fc3c7fc594d969ce236dce1c1f16a45b804e9cfa766f8abb45b812f70f06ed7d062bd69aee704b598f9545917574617aafbaa548db59aef73a74b6368d752369774635da9331624ea739685412d646355adfb3aa765a5eb5c56b5331ad7c164a8982363762516fd1f506d73aa9d2378aa2dfc5a896bef8b495da47cf9782b0f1165e5ba51da56085a8ba30a8917bc7599ca666b4f9c70122ce5199c1729d3dced2dd4c551ff8b43a2a9ff4ed1a8f1a6d7416fbb4ac82deb38aad6c2aa64136d35d16f70accc8867de9b2bebf6adb7c6da330db54ff4eabc72fc567c7fdac7d470bee3a93dcb502ada34bd39d661317c8c7ff6e9d8a4bd043a55a3813331600cf98faf50ddae82ed77))
(br 165
(br 133
(pk 7 27 0x1563da058389d7897eb64ad446d75d99bd7b925ff847074bcedd963e8b768cdfabf4ddc96b8fa96d1e2dfeb437aac143b2bacf64b51bc7aacc349acdffd519ceb524cec2f98d75b8856a47519ff9ee73bc5cafd03f1c3db7d6e8de70e6b599ff97ab7d7def51bc4bfe3a340eee599ecffcf778b951a4176edcb37f)
(br 175
(pk 9 31 0x1f62b358852d85b3d9fd346d97558d6ffc1ad241b7fd569b1b51d8fa8e0b85126bf92d71081d8f9f55f9ec653b686910a06f7880bdeb782f1601cacdb48f7bdbe45c172dc29acb51abf3320a4978164c93ecbf63e9d58f9d38daab7896afdef155be8d35fe8ff9e20e45fd57edf0cc54135a8c48ff8b746f09aac0eed770aecc8be380d83653ec07dffaacadfa5bb6dff22c4906fe3b945ba2e3359fd51bdbd1f5d7770ccb74da3d2ec7dac420b8d65ea42ffea06c5e0bd196eb30e8aa3c3bf52d8cc2b47530f0ff51d63db68f50369ade82e46bb2db05d6effba0b13a494a258f14b581715b6fae1056e57fa1ff5ba09684d1e8e299b0fdc97fe378523e5c52926b59a2cfa18f94866e393aff92a3b38746f6f7ea15fe9ac7d098528e5d1738e7d5ece986ecb48dbf5665da3d2e8b210da5e294ba3784bde274028236d098cd666b7ebb87fd4a992efa854d9ac8b8fa2f1094e5bf325c1ff1f62e4a3dc72d1b68aa562f6fa0bdea3468753ee5c3af4ee9d7594117885164b8982eed11f2e16fcc9705c5ea352b30f)
(pk 9 28 0xb5df27efd3b7e953dd662b11703c58bfb5f31a607cb95e8ec7d358eb7fc0f496ca333ec759ee6b6f8aadc45804fb0f5bd3ddbee5155a8af92037661ed94a710927cd4916f34b85c5aa5d1736120ba4a396baa137a7daa476fcca8c7d4596eeb2290bcdeba689b22dee5e53a13236c7c7d04b16af29d0722cda05c0f24ed137169dd1851879ee546b950bbf606d3e4a00bf73669b1f1f65c0f1981b63e46d663ea7603c92dd171bc8b14b53f4ac24428dec7c7581f2e9aa45185b00a09eec7e2c247a82edea6a76152eff812176b276764021eb328e4a0a6f9803808be2de68d470ffa5c1ca5354e3cbf11dfe9ff884b58b39cf34905d2ea4550f25e76131d614ff9bd471ff4b884a47a8505e68175314ca5ac2b56dfb759165f5a353b4caad16dedfbb56a6b4f8045e1445d1f2466fd0701c10c934d8f9ae5dfc2b7ea379ff8020e52d5e385aa9d73b6eab71d248b83de635a9b35a1351befcf7b53873c6c34b6efa9ac24151d24b777)))
(br 133
(pk 0 0 0x0)
(br 127
(pk 0 0 0x0)
(br 187
(pk 7 28 0x25d294bd3aac57e77e0fbe657eb82f52a66bc9148081b71fe3bf9e6b70c7f5d7e571649d525d9cbf47bb4bf07036c776a2133950bf8b3f9da9401677d43adf933372d0300e47b3a5833e23d0d9de554d362e922a0ecce99559758c6c022a336dd83b33a4d023e94ec5c4a8fc703866ff3e47bb4f71aec82e1426125f)
(pk 9 37 0x4df7f3e0380601413a88f1a976ba3b78b38937543e77b4cbf8375563e2aa7b3e8da9bc1d64da6de917417f004ffc79f3dbd96bd68375b8ed5f4a3f97c50d37a70b73e7dbaabb2c7c9f14e746b5e368acbe7bb6cd6978f17c4cee5f9299bf1c83d72ddd96bdb6a407a30af0ac5f33c95a87a49770adfff1cb74127e3c976b9758e9c08b2af16b39db462364233d99465ea45503607239ee130b342d4ffa9599dd2d96efabf4d68267bf038aad50985f5327ef03a7266b9f479ff99daf765b6b32fb54a4555aa620905b62aa8dd65ca6b6dd0defaa49d339def6f80d7e9ace372a15ea40de5c97b50a75dc5abfe6debcb91ca6924fdfac6d6734e3ebc02993dfd938fbe7d87d4765ebd39f6ab00a4a507d2ab3e7b6be3423c4b6a53cbcfbde017665b12e57cd2b2d4a5172d47d6b25ff44b72ebeb457c9bea130acee974914055292937e84d2d97d6ea96e83e60a71ccecdd2ea43ab53f9adf5098a9287ac994c0ed71212ea56a4c32f5f92e026dbb4bb7282b315668fff2a767b935fc97532f40e4d2a4708b9c7525a2befc55149b696f353781cfb59b549516ce4b899adfa930a17)))))))
(br 137
(br 149
(pk 9 42 0x418bd354bb2ab22ccc2d83750583d837ec555a8a59ba0cb32a8082e29578244c2f0ab3568f18b9f4ec8b7ff1179a96ca0b0dd3b41b8a4c1c26af9697a3627c1dac07fd0bc42835e934e324714d81b24715f470bea6fc2d3310a7cbb3dd7e5ea4b38ceed00e9a9d8853e931d650596e5da95bcb57ed947ef56b67fe47c92f45538bf4adbb73c389f61e884e982ecdcb5ca1a9359a7ca75aafd369d9245e9f2d83431ca0e2d2fb7aadbce8d23c59db9d002be96cce5a56e2c248eb52ecedd703d00c59da562d7f00178c5b654fa4dfa9d838acff976921bafcfe7697c8c9a062f7cc0d1ac6b432a855672f44611bb20e24c56ed03808a0b46c7fe07157f42a8f49b6603bcefb17e767b8d94e1cd646d8f97a1e80435568d56c667b8bbb33ec7d11f985511b3a5e168bced47f88b2b7a767bbf59e34d758cc058f90f942186d212361a2fcb63b76510d6a767bacc6601499767d87a237f0b7cd1f242b830f0f3c1848a64d1d96e1bb4f9ff8ab9e17cbe2c7d0056917567f22dc4d5470f438c967798adae9b8226c552d490701c05e6033b4d6b597)
(br 114
(pk 8 38 0xaae1d66214ea17e868ccf70f5592a84b57dd7d2af7a3ec6ed1e1c86a6d2653a1e7396bff1175ea5b6735882505a6f03e4d2db3ad4d6c5d665a74c7d2ed7e865381e5e62474fb54d50eb136b34c94ebce96cce5e8788bf2ab0ea115b7a5563e767a74219a392a8ff87adce1c34267ec68be3766ac7607b114e410f17a2c07ce99cf1e9f35e78ce3ee68cca763ee4263e8ff918cf1eb55fb553e623d046abec84daa9f0f4a751f2416e3e1e5e8747d3fe5ba3c06bf098acd69f2194eb56af4b5c155170dd9ced715b8949dc62cf0c7d17117621a929a5d63d1f57d18b9c92460f6088f96d2d218face1e9f1af997)
(br 109
(br 122
(pk 6 30 0xd65e7395ef12aa3555b5e1d7d4e9a34e1d669bcfdbf0356a76b78a0b3874ed6f9745d243c2ac98adfb09a0cdea3b629f29)
(pk 9 33 0x3940841cd69a5eb7a3bd520c057e47c905c93ce80d07770056e59a0b880c076aaf4cebff72039c4ffd1ececedfa039548e469dc023b86a0d6e9a8d2f94a3b1ead7905a6674de5da6f54ffc01ad8bf0206f26db9c9359b94d30316e0120a2e72a947669b5e33804e994b1734e4d3782e249a261c9795536c5d027384ce66b94ee1564d56528ecd3bf01c520762ec7d3617cdd58f20fe85e234bc359d0080f35cbf67c76d3b8554f8341ba6c797f54ce3be74ffc29c3795b1624dbd00a7e1c348d39d97a0ba6f5feabf4067390736ab4f9ffacc5535b92dcce476750c2f00b10780d22f060a60b4cb4eda9bc4206c7b7a032cc694d21ba0b338213bb4d34e23d48fa2e2913a0085c8e2de06f14e8f9a294d213890471934317c485567830694163aa06bff06f9d39c0b9dd066cde9dcf3cd018eeb71dd8b3afd156ac5b82386b5ffb63e8bade1a4cece9ce7febd117109ddac2aa6c6366dc109a3cd62dc636869bde73b32617eac266bce8ee9b4179c028d1259b119d4326d9b9cb30979d26cea3c2d98afcbb46f3feb515b7a9d92d8085ed6771b6f3afb87282c6ec3dda03c34ce96d3b39cd6bf3110a7d25065eb997))
(pk 8 32 0x4f2829a0b97d7e2b74989dced675565a710928371b30b41f54d6017ead486235fa08e2ce17bf59d157a48338b5d9d5f4d988ac0141a6ddcab35ebd4e9b652ed7eeedb8487a0b93b5f09b171dd4e0690d6b0350c4659cd6b9f69b67456ed33abd17f906987aed7722ee65ce5fd1c5f97dade70d236369d32ec7d122ee2c9234b6e0bbda7395e21cd83fcb892a9684d268233cd2ddd2ce88d56070f12e827d2dd1d9ff80efb20d988434b5d37a7cbd499dc8b9a60bb3ab52fa9))))
(br 135
(br 133
(pk 5 14 0x102fe032d158d43a9b67bcd16df09bde49c1)
(br 149
(pk 8 26 0x111b45bc568bca62a7b49b5d9d0059d2696bffbf5263239c076b1be3cda4ca62a1b97e179f26978b567af1a3384d9d071ce24df26e6af84d2fe74bb09804ac543a1b9ed269ff7936093efe4585b357e321ffd0425fd3b41cb81d9e9363e2b26864cfe64d29e2c4bbff1c2b67afbd8679b2a153dfbd0206c6d26f3d7db2802e71ffc51600957d4173dc73891fd7e8b85eaf0060d2629de70467c0a6c8606ce717bc5b2a0ad0be3d5c74ba0d048bf98a95802fd15b65678641c5aa62f9066865e20cdf83326338dcf63dd68c7d7e040fefcdc39c653b4b8019aec99fcc3d7d66b2bc0e5349bf456340701efc2abf193cd9c072f02f067b9c7f119d5e26cdc1409e6a671d245ebf8b02b2adf9a64df1cd6433ec54f741a9c2b0cc98022af38d9f0d)
(pk 9 32 0xabde7fd266f8349969fdf539ca76fe75aa11782e61e81db717d04e72efd765e29a12e399c4327c6e4f90ca9cd1a825f33dddfab53cccdca7036ddaf7d51a0b9ccbe12323cc24d32aa36b3a93741e7bffa0b5e45d6a779a21a98237e653031095e128d3ed6a827305ccf26070ab5c376756ad77e9a6faa18a8691099ca621cb97cee0601ea806af3982e829ad7fbccdc03e3a6bc5af46849ee6bc91cee65789d17a0d2682fe40a7e2c0cf9a6caf05d05e2d94d3408ca7f4594c0e776bdf57e99dc75a1a79804548fb1f51a2c2afe43239aca74d33a34afbf035ae0935386841606db8758ba05d92ff999e5e4716b9847e3bb23d4e9a8d06ce9cc3af7b5e5b349ad7127bc7a6b17e344df9c109b823a86eb94e8d0344b8e672a49bb81cac9af78049bdcc25be74dd91375fc43d3586903a2caf0ddaae396d98869f13)))
(pk 8 35 0x37ca33b9495e4913828d2f4f3df86e31b238aa02df1b5b69bc174dbb283499533fde125cc565e9c40177f79263a297bbf401157ebce6715502778b3f85f818d0ef6603118aa7b82e676d9ff5ccf3381cbf7f9725ced47410d11671338691c0e821d41dfc06fd4d84d1a94f7856550d10821b97d1339d4768980c575ce776486214ec94bd7bd1be63cdbe822a9da350e9fc267ba6c064745ae832f494e6cf21ad00184e4a4d66e62aa0a6c374ec94e776516ddfa5a0746a5ca447d223c7179884b3a9f0c94c1e9ad5))))))),
(br 131
(br 160
(br 114
(br 149
(pk 7 30 0x176adb6c3a1ba59876da6c431e539767fe537596cadbb95a2efb23acad123594dfa5e8adf54b67395ebf478188c2d2b79c06f79f65daf8837fe8b9fb563ff5223db652eccb9f49b2bd7aa7d9b9d31193e7d01bea9792161afc90b86b8f2989d10bf4a70e82e96d0873ba0b62eab2bb51b68fa1bb13b31600c5f12ecb5af54588df50f)
(pk 9 31 0x62edb521ead4db629daadca7dacef764adc715079fa3743ede8a4ab56d5e8273b1747a4c6b2314ff51ac2dbce312a15580dc3ecddd96ca83b6e3bb95b0763ca7978d3a80c30a939d162a0f0dd04eb1e290b687db636d7ea2d5656eb2ecbea28d8856eef6987299ce0f0aed54e418b4ffdbd7245d1bd26d62aaa8584c41e1b93a2d2f95e74d361bbf65c077e4988de9c069db94115612dcc4a6173ac94b9411683c429b04dfa09dcc7ef52d4a9b25336d3f67d0db42d9ff437af503746c25b98aac52adaad07f44d9b6b94155b098a38b506534ecee7feab019ff612ddfa0f1dd88b7f3b96b00f9749849eb19407cd9437f64832d759607856776146f10b8e8b07ad43767fdd9239b6af4c213f06b55b36585b6233aa08ffe2ea4235b906f59215e23520314afa7d2fde234ac937fdc70dcb504fb5a846e72d65c2bf791aa6830780e5b))
(br 117
(pk 8 28 0x1692497492747a96f4b86ece9be361b892eefc2b9f15f04830b9476a25efd259d2c03e07cb15950a8ac8c5b844dc9151eadbb0adc1b8c25f5b46de83c175aa581e54c3bb25bbbc5f4f86e213f1267e4b2b5b22dca1b6d1a0c374ffbc35c7a61b1048a7fdb656b7bf44247cbb0e936dbbf4dd97edbbea61ded66e74c3a0f39cf5338fc9323314378e7c5d2cc16253e15b1f3ac78ea373bc7381b4fa5dfc174a15b16bff1a82dbbde966d874bec2977e478dd1bd57461fbb47fcbe631645fe87a96c9bb8be2d5782e15c13a976f16d8fd844615d6cefc7)
(pk 9 37 0x5a071517877f07f2d9fc0f120795d097ea61f60ade01c9d07af9a162fef3dc7f3ff3eadcbaadc70254ddc2a670facacb8ed2d8dd09fd6f2d5ee23fe8aa7d97e467fe33bf6085acb954196976a33b9ee26585f9500ed53e3f03d7dc797612d3b8e893119fd06592cb7f5e9db728d06fdef1fb8e92170416d0a16cddca07cb4db171f88cecdf8eb2d4acd08365d9ce079684edf97a2affcb416f7af539d2e5be26876dda7f19c7a15e0eab494199cbb07af8ff6f00dbb4ffd265dad52caa16d6ce77a741afcff3b2b7fa13a2dad9fd06a64bbdc2ec3756c55e2ed5ea2a9ee86f62eb79fc46837e85ca71277e479f1c77f2d29cb7159ff9760f05c480e5a99cb7478f4a2f8eab7eada3c3d3dd297e53ab68f4d81cf75f585068234895697afd6f5e9c3a99057b7ef3ed6a71dce2aa760b87f4a8e772decf1611f7691b12959dde9c5057b6e9b2d7ed6c46773597cea8e61d053edb1dd04177595bd3b30edb257ea7efdd93f8aae50907a2d8824be5a822b469df9)))
(br 152
(pk 6 23 0xf349cfb7de2ecade042cfc9d52f35f12adc1e768bc0eab3fe7b4fb1f72a48ac2757c1eb7ad00f2fe279bb927165b91b54ce78a25315)
(br 176
(br 181
(pk 9 37 0x2fd85ad265dcb6dcd091acc7fcac276de8dcbb4dcb1188457fa0c5ae7eaa10ff9598a980c313fed6be1ac8e5bf32f4cee50469ddfaccc5b72ff08473a84bedb0ea4cbd15bb47fc511ed965b6eab17acdca0b9897a0327d4cce942ae7dbd72a762301b58eeed7fe7994c062b4ba7f173171ffb112254feb92dae9361764fb13afd25018c6cd5b4f9f984ce3f41c91da3ff4aaa84be14245e971b6bf525ae9f61071daf3929adfa9f09b78256366b7299c0e5e9769317b6ce73ff598ce94bec2c5dfa3f3115878c566975bcd3728fd84ce9207e3926886981d9bcb83c24c394c132566492b7655614c536c2447d71dfcf32999f55c86da1d64497b5a3d02ad936bb39db70be7cdeb09768d93f550827940784917deb6f2e315e93e564bc9185aff35f25c6b5384ab68f231ff41dbcd978e31763ae25f8e92fe22e8f11ab6db8fa9f2fb5cbd76524ffb1f71f5451b0b1747b7a61b5773ec3bb4d1ec2531f51be0c1e2bd1ee9d2aac4612758fb5dda2dfafc77e92ebd6a9fc1f661b09781e836192178ee4e893f1ff8fd2e4bf34d82f3f3f9f496bb25c1729cff265f39c0f799183ef9a4d03aa79a2e79cfa49ff2f5c72118b3a9)
(pk 9 32 0x1dde6338241747feb94723e080deb9d92b1ef563bc18259515a39042e06c5e8f41b5d88faec885da19d1e4c1dcc5aefd6779cb5bf0a49841c7684bb2d549a6c6782d772a0d240e942912cc957e216a81d857c15a5b620da8ea64ae45e55526d71081c2dc56ab49b9cef4cf71ea5aa533a3b5c0e554d655242cf8ec97a09eeb34da4d1e7681cbe2b490f2d6582edb8f0ad7076d795572a8c8b9a6820725b386daed3bbb2b4adefa910794e5c76b1f27e5c7d765fc2bc174db95b7599ce3bc17d47fcad563e97d5b6231d74fa4b081b2aa9347a91acd9505b6f1036779ce15eb87566929305c1e9752769057c42c245aa074ff1c76929fc5584429652fa9f8595e6d73b98bebc556a3bc79552af082ed501dfc9359a4bd31f556811ead7bf510947297641eb4918a53e7f4d8fc531bad45429152bc20bb541e23cb7281c3fea5dc52ce4ff1c76a212bb))
(br 184
(pk 8 26 0x94526fcfad5a48f9fb03bd34733a2c2c89019e9f882e39756085b3e28b5e2f372b7ceac38b57fd916afc2cc883be3b3165adf3aa505cbb1ff1c5f04bbfc19ce7eb523a5b5a41c796efa92db3bcc5a0e2b14cd85d71dcf38b45842989775419a73588f96407fd8ce963d568e4b6d55aec8c5d1e6472a654890e9cbb0bf82532d7fa8c3c116aee5b7ced3f94a1f45beb5a698c5cfa8e35eb5e669a5b01b479922d6e4ccdd933ae35e2e6c5f3bb94af40b4b43eb54ddbc5d9154215a6c1e210392a5f8e2fe65be816ecdea3f8bd16156a5a967b949afe99ec48fe095f5a9a6213a8e72ca3e079685c4b5b845a5f5d9c7d5049f59663c1de2f5dbe5a5d82e15123)
(br 192
(pk 8 34 0x246fad23c495e46539763eb5a0d80c47d7e1717ca8441ad0bade96d568b2ecaf69df5af55a5365b97db74cb7f5c07fa91ee701c51bed96fd10fc95ee6711fbf84c7c24df5382e5fe39e7aa2ec25ec7d516cdc4968fc0d9ce5f71c88ee4e9de0b85673c79be6b890ddb705daa3f7b8846ba9671e6251d88460911ad03a4b8e1b97c949b6b2aa3eb09ee7784657a9c2911485daa97eb237dd93a9d35a48f885324a1d6dca72bdaef4df51695523edba64e99297c176bd1c8dab66e416fe6f38fc37c7cee920547754b81c975a79a2d1711d9c5a8bc279ef9ae7d31f1f55677fd8b78e45bce3c7ff19f)
(pk 8 29 0x2599447e63f339ed5317ac442c30c23faefe3c28632de6533db94da0abc823a4ab5b763e0d6f331224b1ec7d847a87406674db6eb76d7a97c0707a416d9434b098910dd7a99d76997a67f7d4623b9fa86f2bd688dacaeb22125b9710b2983c9d5ea294bbf9186e2b6b45529a5b3f0efc74462944798ad257d4fe2597156b7ce5846544494bb7e8a94cbecfbe15f7ef108d68fc297ef6b799c37229b0197df503d36440682fa8b23af4cfe99616de2c310b9dc7717ec56953b6db73db92549fa81c622b827b96abf41cb8b5b70dd060bb8e2a81c95a631078a88c0f2c52ce18a589d52a613a62076d9fccebe4b0325c780bafc591e31df11a5929f89451201ea4bd3ddfa833fef6ad429fc06925ba3c4929047f167571d8f99cedd5))))))
(br 151
(pk 9 35 0x7e2c89d05cce61daed539ab6236bd027b7d67d7e6db22e2a1901a49da0f48f1f398c7fa4fc1e3a4b269c5e9f07a16078f1e67bdf995a41ac8d3e595549f1f4ed6d9ecd375047d26997ce6193b5fb93ab9fae90d7abef968fc8c0e732f8d7aba99aec4ed3f8ae7707a3e58ee7f15d253e23f15d055c46ce037ef7c1ee96d987157cce6ba3f40bc5162b8653e86e39c4a5d946815c2b9c636488dfda94ec467f3f45917bd3bba4ce833f62f6f5067f3ba38ac22cfd8f952f4a4472ba7603338adee1559eb846551de233bb7a9d8acf7330753b79c5501b65519ede23547a491b368b63e2b33b5dda0a4fe35be673dc56e93f65ffa6ff98bf3f826fa35d2db63eec976db9ee9dbf43a81458fca78e57849f9ef884b57e5e8ac0ee91a874af78d5c292f19bef918531e53fff0bc9d13b53fa11aec7bf1cc38df2f0be6e34064d8adda14f1fb29e6772b847af2c2933af9ed1682e90e9fdc72bc5676a18430194927bee945df9876f58f8a5dc93b67b927ae40b7c8c53b72fd5e9d88eed0d60a5b9a2ceb90a73a768aa5f39c8ddb01a3cc48d9f24cc4be418dbf2fe04524daff98473b6cf5c936b8cf3edb430af745)
(br 161
(br 137
(pk 7 29 0x478fb2357c593b5cb1e9962eadbc5d92f8d487365d751f6245f86f23fda3872dc661ae6c6682ef9d1ca265b0f1dacf834eca4cf0723c9347acdca61cee9f79a923e34f3e9239cfaa6abcc86f4bb59b249a923a7d046919d77d73cd7792e90d3e476ba7652e5fc56c25dd1e4787b1)
(br 160
(pk 6 31 0x20e5d75053b2f96b7a2bb95fc15f5c0d9def696e3e2c9d4a6a33b98756cceec81cc7cd45ef179f2ab31294dbde8f)
(br 174
(pk 6 19 0x7d0fb2683764cfc9c59e077ec76796bbf6c7d1abab79591fe45e69de276b3ce25321929f0e2cb0ee907a3c573129)
(pk 9 34 0x77b5c0601a910c19f87a46df91a572357c7f2982332d38bcc29d4bc5267115cb4ce476b88ddc5ff78f77b20bdee6469da560d64c062b6ca33338aef7838bffa8846a25445dc2bfab31194f4801a25f2a220e2bbf5ef5988ca5298b5432430794d2e754f8eea3154bbcc0effe7c387a2f23e739ecd69f11ab46911a751d47018562adf0e9d57c16fda73235bf045ffa93ed541599cd2d8575a7bd6b0dbe7b37febae3dcb4e3e1b82e0cf1ca6de9acce63ed77381b1545e71d273e752341ce67b5d9045e53338bb2a7f37e35e61e8ced6fafb25dd941d431d9df3dafe9f35e44197af53c58f91f78b51c2ff8b903b393e7303a8dca4f978d48e47db2ab76190474299efde076ca355194dc8f94e2f0eb5c8e562f9769b3c4d53e5a3f3ddd24446a4f17b55642cf69f253b45e4724fccfa5ea23269f1183b2f5c7c9900b7bdf14643937bdd21427d10cabf8734cf632ab60ec7ee5d49f5ea2c9cdaa75623a9ef993bc9f61ded2556d8f8d4f64731556ae0833508cb253979dc556f5fa3363e6708fcce2d94ed3b6857ea41ad4444747ff457c6ca89582af39b389ad8fbb297294a00d17315d3e62196a94c1e758f))))
(br 101
(pk 9 40 0x2d4f91e959edb9577b4cbde55fc455268b03af1ab98a7d0cab838ae55ddce236e0bc4e7d255c3c31f6bb4e7b55b0598f966aefda3c8594a04d69f3a9cf7d36e382ba4cbb3bb6e5baef799dc711d0f9398d3f89b39db723bcd57733b886f7aeb3ddd273b6e477995c83aefd03b9469fce59cb5139ec8f7a224b5d121b8ef37bcb4e2e607290c94c1e9f31ba056ae2f5b05beb0d2815bcfe42cd655d49ccaf629f71d269255d2a6dae770394dd978a348c24e44baeadaccbe2f8072e9bbd75994e1a532bf7d40d9ce0bc6a2d7acdbda726a4b8e8578246bb99ee6ec839e6ccfcad36e4a768a94ce6ec84a0a1aac93395ff882e1d7a69930ead80d04e75cee53359cfde0f47b6caf3894ba5744696cfe639d1463b99d768aecf6b0f2bc77824b60fab36e7608d2da5d7e8f3f87c92347a5e8be230f5d2933ed062bb3d660e9f33bc90ca45)
(br 182
(pk 7 26 0x16f273c72386e8f498641e71297490c0cf2e38bb2f1563e7ef11a8e7bf720379b5cce77453e5f2197ad5c9911935fb5ce986e5a2bbcde25f0c94cea7b21a388f48e3c11273ef837eeafef35521655d8719957769067e55f94572aeee55c3d2efabf4ce713f94a35d9824588eaf7b6dcc7679ba23)
(br 171
(pk 9 37 0x26c3a21339d51bc82bf3c73b94ce6e864e22321ba5b28bf7f1a9da92e97990ce6888a9078e6367c22356aa7e4c9fe41e778ca73ef0eb1ff6988bf451aad83c3ad530ef7a7ff672357b118f1d27d4d9372629bf65d8cdfa230786bd263ef0e926f19f0b7deaa9067bfa454be45edc7cf75720ccff7bf574ce711f9894a655b765e28d23561892d5cce57b5ce2235d0c63f547fe8639daa957b4ac31d5ec6a993f8ae52e3bb2451bb61df9123cfca7c73262af3e4419fc98d5fb63e7bb8e96e5d24755b92e25fa7fd9b86e8f33eb9cdf9c84b99dc835a0f55b6c32579c4a446e92198e742aa52232383b036e90dd1f1a12057032ddb747c6cd91f244ca946ba64cbac38ee248786ee941a5c24ae7125d491d8be7431774d83a6206d261ef68f48f2ad886e932dbf19f2662ceafc6907d934da191f3e2357d298b8678d6f46e86f47b952da4bcd7ef14feb883d7e45)
(pk 9 41 0x4f9cb17019cd99fc243ac74a7d71dca827651dd681bcea04af3383d56db38ba4a51e6b8f1e41dca9755ba4e20f177b676bcccf05767e743aecf2be2ed248c8313a53b3ce74a29dc97c1736e5f5ea3505dafb62422d9fc96885b6579288d273a22d254eada344e95ebd44661d66a30f3996d0272ee2bd1aec9d9e52d85f2672be3dc0e67726dab33b503740ff374cd8be0615c4b16814987a8d4197a970af9e03749c477f34917ee9876ba7e3c2b8265dfca45097cef29d9ddb2a0419b3764a7153b40d97d1e0f38949fb8e136547a96bf4a4e292072bc95cbea8b7499c573b97dae238d455703c7f21522a9d888eb652bcee2ba7cbe7e23261767e8dc1afa8b7d5d27533bcc94660f11c68d5572986575c84b3b7e24a525f94311e47b597cee22f9e2bb943d17eadd90691267018235a32a0567ed01d6e47ed91f3639c2e61c571dae3f72abaeea8cf38aacfb33fb2b330ef34baeb3a6d91a24be61cf8759976578692ee743d029f1486e90c8a94ca47ed72522abb13d9cdef)))))))⟩

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro c hc hs ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl
  · exact close_prescribed hq (not_goal hs ha) closedAll.1
  · exact close_prescribed hq (not_goal hs ha) closedAll.2.1
  · exact close_prescribed hq (not_goal hs ha) closedAll.2.2.1
  · exact close_prescribed hq (not_goal hs ha) closedAll.2.2.2.1
  · exact close_prescribed hq (not_goal hs ha) closedAll.2.2.2.2.1
  · exact close_prescribed hq (not_goal hs ha) closedAll.2.2.2.2.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2.result

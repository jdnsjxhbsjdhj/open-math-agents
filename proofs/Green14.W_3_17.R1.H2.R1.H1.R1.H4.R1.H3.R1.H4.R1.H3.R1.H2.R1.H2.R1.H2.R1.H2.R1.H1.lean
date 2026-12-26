import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
/-! Kernel-checked branching certificate. The lane-parallel unit propagation checker on `Nat` bitmasks and its
soundness proof are adapted from the merged `Green14.W_3_15` certificates by Michael Siebert, to 279 cells and
17 blue terms. The reflection step (`foldM`) reverses every lane, so the equal pairs around cell 139 fold. -/

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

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

private def cellTable : Nat := 0x4002ee001427d9f5800394002ccf9be47d1f1800274003ba00225000f73daf6400428f5bd50000c800031e879cf4bcc7b9e5800764000ce001de789e13c6f01e477cf7bbd0005b3baee40029a00098769d98005c400344ebbac761d53b6ea1f074e000eb000df800711d073e001c1000f3800149cc72ce6b9500034392e41ce71ce8b8d000518002b9c470e0019d000e780001c00454dfb7d0011337ade400424ddb7500107800011b86dcdcb6d00114800861b46ccdab65000f5362d81c06be001f46b9ad8003a1ac6ace0b54709a938ad44002160007d0003f800191a468cd2b44699a18006140027ccfb3c6819d34ece1d266e00195000378001ac0038ccbb2d000dc32aca19864cccb25000b0322c840015a001a46398d8005798c62cc7b150006280022c0036e001486198530ec218860e000d70005a302c01825fcc4afd000ad80023c00160bdaf45f1798003fc00178bbaec5e17580054c00148b9ae5000d680088400416002025b96d2deb6400060b5ad5000f42d2b4400068b3acd000e82cab217058e00168589612e2b017457cbeabc6695d80036c001bcadab5000b68005b95855cacaad000b180041c00318a9aa45515180017c003f6000325394d8007dc0005ca5a945314929ea440005a0003c5194528ea24003fa001d650941286a040034c9fa7d000a527a9e1504ecaaa75000498001dc000e49ba6c4e1358005e9344ce000a100086262984001c097a5c4c92d80055c001ee0017e4a929256944002fa001444992524e9212c48c9ca450004f8006192047e001bb000048007891c46e0020c4691923a8c4002608ba2d0007622a8a4001a489a2447911800204001f087a1d0009521a864000ea001f90002580008c0043e0000a4190520e82400436000164090120680400036000123f8fd1fe7e40007c7d9f4420f98000a0f83dc849ec428f58006c0f43ce000ba3c8f1216781103be00151000f280018c00098759d43b0e9800220e839c769cd000c1800658e438c729c50006380063c0026c6f9bc380dd1c26e0ee36c909b4570d98002e4003106b9ad00066800114003c20000100013800090d033c6899c348cd8007c40008465994330c9800748c831c6998d0009918a620d430c6a985000538002f8c02fe0016500030800170bc2ee001b22e8b917a5c0be2dc6096d0004a80011c000a0599650000e162584000a85795d000cd15a560b42ae000f50006c152540aa29e0016b0000a8007f8a428e00210288a1800800a027e000402789d8001609c26e001ae268998003c89825c5292c2989516a4a40031600178248918003bc000e20013d0002d11a4608e22c47915000681124409021e000f10007d10a4240021c41904218818002a4000f60006c1f87d0fe3e400282000c81e8790f63c40028e0022d000f90ea3a400410398e5000240e2380761be000861b86d8006486c1ae000c21a8690ee3408019c498cd0004b8002306418e000e70002b800874000742f8bd000270ba2e06016e001d4168590c22c4002742b8ac1885580032c002e4298a5000de8000840040e0002a1384d80007c0002025894130498000d84811c2788d000ed08a2205010e001b410841800680400fc2887c1503d8004bc002681d87500060800244003501b86c0e0350721a40033e00083000e5800810300bc1885c0c82d8002a82c0ae000ce0a8290661403c09e0014f000c88001e40038411844090218002682007c1283d000598007340039200039000f60320c01a05c0d82d0007102a0a01c04c0e825000ba8006001003e001120380d8002140035405815000cc012044002b80380c030050220202600c3280436001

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
    ClosedState (140 - 9) 279 (0x40010500000000000000000000000000000000, 0x10000000000000000000000000000000000000) ∧
    ClosedState (140 - 9) 279 (0x1040000500000000000000000000000000000000, 0x10010000000000000000000000000000000000) ∧
    ClosedState (140 - 9) 279 (0x4040000500000000000000000000000000000000, 0x1010010000000000000000000000000000000000) ∧
    ClosedState (140 - 9) 279 (0x40000500100000000000000000000000000000, 0x5010010000000000000000000000000000000000) ∧
    ClosedState (140 - 9) 279 (0x100040000500000000000000000000000000000000, 0x5010010000100000000000000000000000000000) ∧
    ClosedState (140 - 9) 279 (0x100000040000500001000000000000000000000000000, 0x105010010000100000000000000000000000000000) ∧
    ClosedState (140 - 9) 279 (0x10000000000040000500001000000000000000000000000000, 0x100105010010000100000000000000000000000000000) ∧
    ClosedState (140 - 9) 279 (0x10040000500001000000000000000000000000000, 0x10000100105010010000100000000000000000000000000000) :=
⟨(pk 0 0 0x0),
(br 137
(br 151
(br 164
(br 84
(pk 9 27 0x3740483e3a0cba5b9f5cc6de46bd04984fbba6eaacd08ce6578b788e60bdd43b1688f84a24d23af42e25c227862183b752b865c3b20483af5064715b88c712e60fa18ea5b9141f41cd5908d59dc28f052c83ef53a89c632bd0c17cd0300f8e3b2bc4e35f8f7e5b876fa75f9049578c2b3f492357af93a974aac75455727c4e0abddeb09814b5063f5ff38e0895eeab8285caa15576f5f23f038c6ed6dc3fd91d6753cb744ebe01cb4c7056b709f5c6bd01975f21a1f5c211f38b9cc760701c2866cfc47092eade2dee7ab80df07dd111cec6846eaa795e3f59c8d6e98f44c2d953b6ebd7cd6824b3a8a5ef541a8cfaabb64765607538fc9f2bc1a13cf8b756af5c25d7384eb8bd517d63b3e3f7382f0390cbe436358e18d96a66c6195c762f731cde4875a4d7d019c4fc5bcec47ac97583b562e1f80d2b96e3b1f5ccb451e71f51a3b03f09b2bd097245a0f89b313e40c07cf96ec12b11f8e7a86d7547cd01d640603fc9854603f1709067e0b79930f383ecf91836ba83ec71fbd4fa61538cd8eb1fc6639c334f5d167c8e2c45ae71f8320e4de3d77b)
(br 114
(pk 8 29 0xbd9a590392f9f38bc48763dce2fa7b9c8e47865dcfb969f72392f7bec8c27e1eb365c8e4db6ec70265e3c97f36c9348c177b049f5cdde13e13decfa8c30c1590ca8cd613fee22a3c15b2cf9f78be49abd51b5633b6e4d9347b8c2b26b67df3ce4b9f826e0b92fb9ec67435e8fe9c172e2a3d4f6c9e42791cb2edc1c19b8f0c96454f77a8de682b284cf6734bddea32af45e6e2148cbe5c981db38da4b8925f8243bd11f6438bb7219745b4e0cf355a893061496ed96dc7b906975196e9f064872691d4f8eee568b)
(br 79
(pk 8 18 0x1f76c9267597d5099552797cbdef090d7ce5f31366b473ebbd8c77b1f8473debcba1a8dde435f17f8a5a9ae32fa4b954f6ee093dbee0e6dcea0bd7a4d80c7e171d889c273bb99f3e9d82ec6a3a8cc2bd3be382e7e5eebd4e63a5d096444ce7fb88e389d32660af83277b9c536124bfc9d30bd4e0bebcd71bc1cfb9f75518a8bbe0a0bdb2bdd4ed67109e9483e3f1c207fbd193e5ee1447970fe9e18c77136817fc947b283592490fd55af106d79279d757b82e27bcac973a84deb089ecc7770daf93b3997240c77ef1d51a3b9f917c4239fb8954eafa71a7e3)
(br 99
(br 83
(pk 4 9 0x9b9a5b95eadd711bc670d167c7e07)
(br 122
(pk 6 12 0x35c23463f0fdd4c3c67d046523ab5a9c2d6b8685a92359f73e51b8dc2117cb3e235afce3f2b)
(br 226
(pk 8 20 0x77b65ea8f0b84385e77b5bbeac54e3b868ce0bf4fe20fb5ed92eeb84ee9fdc4de32e9644f426119722dc27d19c0efb98422c8905ec7085feec8a5a882d63680cfb2e8f30865d7932fb991a27265a81c94f3239e9e13ddf6de4cf04191279d2d482f503a3fbc6b478dafb96e413373466fef0f811e770e7c13c619b20e5a94f070947a5217075c6e118da301935adc5dc7d19b3f2b384fa8b3583a3f0383112970992557052eb641f0fe89595e275383447112d)
(br 239
(pk 8 25 0xad9bc1492275e8b5f770f3835c63dbb9c32e7d11dac17be47e088fc1b44411e72b069249ad6338d63fcf725abb9cfafde2c82b8985c2f959c2c9afee9a7be726bb89185c20e844fa0fe7c0895839369cbe35964418b9eddf9a7dfe47d3392f7739dc5341a9701bbe7b39fe4bf7a718ac2f67ce2772c9f81ce77dca78924968319ab39c6e17cbbe0bc1a7724bb45daf3669e3281d9fad4591879d1e3f05c1c1fd725c47315c4f6a72b05e0d24bb4112d1657dae35838e7e39f08ff713ab84e136ba7d8d)
(pk 8 29 0x7e9a3c69343a2b90535b8c7e560d11c446708de71f9dc2f0f656270ac2f831378d9f3ba3ef47d26f1ba81d738873d8fcf1a579d47bcfeb856e3a747519647e3384f0ce17ab14a4ba095f25fab76bbe1653dd8e5d6bc17e4f5ce36b939ab7ddc6d79740eede24f109a8de81d73a7c171ee8c3e71bb40e0e96866f649a2ef198eeed781e5c7d15b999fa70ae5a88be30d1acfa5f16ba8617266b851631398485afa09751fb3e071138cd6071f9351e07719af9c9aee73964cc81795c88eed038cf2d4a30397c44733349c15e1c24d0e36ca44d7dd8495dac1eeeee1039c39f1ff11c99a55d84d6a79ed06e12c8fc3e0ad46251e2705e3f08b985a7b3ef2f6488ae5af03a5c22ea479dc0f4f64d8d)))))
(pk 9 30 0x1741753c49ac1a5794f2d59cd93f07ef935a291a8fdd3bca79685e3e88ebee6718fdaf399adb20b890a2f935ce0b843f3afb67bcd8cfc5d4f9c9c72c8ec677c828a7a380c348b0bce31d91ae12c8ff765c2d2ebbee9e93eb3be5ba0a97069cf5c2bcb5b2120bc4c12f2a735c2222f5df731417f159d1e7309b741a73857cb654faa3a876f60bc5a2a95fde35c191a3aa29cc3d95b3e0e1df081f192b4bbae1d9adaedd18d2d43b47bbf8c937ace65f0318807162e4bbdb7c625bc183a3983e976b24c25ddf72aa5df5eae1459d4c233937ded75b6edd2bcba0bcee11bd41d2bdf7308f37add190625abd0ad1417987992f4aae64c25bbd5eb315ba5f2bcf71e3e96e3d91985f74b52ea5d1e930be9767b98a56e08385a537de82fef14f5f5eb3dc671d64fb74142476db9e49cef05dec5a0e95ebd67b8ec7e0bdbadbeb8cf75f5e82924575a05e6ba79a23e6b840e610b57c26dbbbc6233af4d6d73bd8a2eba883f22f939dfc105e1afeed70d0cd9fb3e15b5dc155e70d60e8531e39898b42de648f8b04ef40bdce8d0ef3e4b977bc4d0c5ee6560e1df08aa3daca56a7313bc0e1703f2e7e3bd74f6dd1febe3d1)))))
(br 160
(pk 0 0 0x0)
(br 114
(pk 9 25 0x4d0baabcecf98aff395f7dd39c28d5c74987af9daceeb739cbadbb6de4b29ad68f49e62c18eee667c3e4b9540ce741164e4c796a63bd93a35e7dfedb7d0f735b67326446e747bee27ab39dc17f117ae54e93ed8bf4293da0f3e9a77639f8c771e52c93f38894bbfce5cf964ddc613283a1b0a88b7bbb890c77e3de12f91479e3c9b651c8b38ea9e855c74bbfe9cc730bfe8cc712f8eee1f1d3e707bcd411ce0e7e21f7dee539d33db4ae54e0e03d1b1d31dff651dcfcb73fca7add041f6df10e8e4b84bfdb6a2b290f1fee7141a3df420a69368f9c867e7abb828f95d556ca8aa7a2ad394e414b554f5fe132e1f9c9476d7bce8932345727d1f8cc9c97b430911a8e9d29bc1d09a318ebb6520d2e154e126b27b6f119dca13c1f3e21a385d11982d5a5ebb32371c41121fcae457f8e5eae6568b)
(br 169
(br 84
(pk 8 28 0x62b6f6c5ab7318de646a8cd5bea57510af9c7387466d3bf24d6b20d7423acb9c346d89517cec8d7e718d712b16aa9ce2ecc17bee0e9a0d2de46709547b9bba7092c11b989dc41f6debd30417a6b9d3add3f0c507437c89c1a1196a769c6b1fb62613eb6d3a2739cb41a0bf8c39a198d304b2e72b6ad2f2349b6e8f671892d23bf65a8735eaca2d18dba237b39f8eb4338fae32c96bb754e4fc9e21f18b533799443bd9adaf5ed484747a752907c1ae351c311b74d615d38f6e70b9f)
(pk 9 27 0x4bbbdebe34d0ca179cfae7d04f149e778b4c4e67c98abad5017c7d3816f626b458f61f12f8cc24b59d47a5e97068d61783acf81dc219b4ae5d1b506074bc9eeee5925ab9935de77b1af36b949ed92c9a5dec83132683a8ce6cfbe40bcf6244f92c9d11bce47bb82f4aec38746369c8f3cf9eb4f9090a562c9c7c9b3789c9ee4e87dba7359df3ae7385b5389b0e9f784b28f0382f3b9ccc5817b5dcc8b15cb526ee857279ce0ea7bf1868ef7defd09b6e0a976eaca7718ccffcb54178b5b213adea9014a393e4d8289db70c2623cb85f8c43e3e73bde4464339aa69c7d8b0ac1caa7e1899f3b8484df74b54e83a14f473137dd2d4766b67bd393a538cc9949a7e0bc636cac888ea77705c394e4b1d8bd3a82561ac419aee3b268ad847e8b95c973982b62fba1a75ab7ac97e77323393a5aa91e49c7e468579f45a7c435632497415e6b29598a20893e42b87ae4b24fdfa0d5489c5b2791e569f91a736d8481d16fa0bee8e663d2bb929a478743f6104f6cd63b0905b6c66f391ee72589ffb8aa7b36d361e45167c8ac7b971292b5eeaa0d539cf5aef209354e4f2d78c33796cad35eb090740ef38aad6dd13f08c57c9547b6e9febd1))
(pk 8 32 0x45ce67c33799bc1d6f30b8414acea7d139acb69d6d90475e71ace77ff0cd0b69b2e25c32689fb45f13bb9ce076d85c14e67771336391b70cd6f522b3790d9f0f88d21a4b1d229ddff340bb782d9ac5abd1582915ff34fbc4110b8292cff4eb8a8d8212c25ba6936a82f1584fc7cc54e6f4788767dd78cdb17db3c6f2249fe0767c5f7b4722b541788d1693e5788c267b1c9140ebd67d2f5243b24e605ef2f9b59463a709e89c4b1ee9dce71bcbf5c271bab3e071c9ce8cd053a94def6077984cb2977a9848ae2f2dc0a4b74657b1d2094f3a259823b21f382d48c75a2db3c9dc73062eb7eb85b671f112e18b48a4de711c8cd671a756518c2f39e881ce7ca35975a9c17938971655)))))
(br 131
(pk 7 34 0x3b0324697492331b41d018ed4cfe7b120f8ee1791a5e6cfb0dc9aaea2dbd7a5d6c8cd2ef33f906f62593ead7780c7604d641bfdb1bd52e339aca6fd7ddded596a2fc0c5b8c833f00674a5830a5bc02be4771)
(br 127
(br 157
(pk 9 29 0x19b2e88c6518c92414ae9d971b5baed08f95c64686d9f4785177137b6417b75b7a6bee7f9719b945a36b591ce64d91e3dac9072dcd6333aa6b3e5ee07549e5c1182ee9d28c7944ce04fc1ece6453b7eb3e136dcba95c568f1391b455a311986d464db97e40bc567b6448a19248cdaa0de2719c5ac563372546f54e9fcee0ee76d603bfcb95739b94664d9edc60c35e7dda41194b71699f19af482565789d52195445a9a794b89c179cc040ea98f6de67e747b15edc3d95e38d6ee54bf9f9c697ec1fc78648a07259c42d162772dc6d751c48ccc6b95ce29b725462599f1b08c3b97519599fc70973a358f752fe30e04fac77107007ec768b039ec56c74d73127cb8cc6d6dcf2bd31a16a270b81dc4e3c14e8ce1ee51777245a238d9cb527da5f1c337dbf9fdf87e775229d26432e48b6d785df24722a8d4ae367dc45a755f)
(br 169
(br 161
(pk 7 21 0x3edf27deaab43b162f616a0b5317876ffa93e6eb058bd83bfbe2029d3367faa53dc163fe4b419b27e2d049f6e15184839b4dd0573f5514bfe46ffed927125a8c5e992a3708b60eff954ffa2e4a0c4b090a01c8d52c50edc22d35bee22fe4072c4237716dc2d97dff81f03d48f72d506121daa824972e7d8f6fb8b62c497e151b67fe57)
(br 112
(pk 9 34 0x36730e9f4c2e116cd63f719f718bcca364a75677098b2e777986c622e13ee1a30c97c886227b6e5929bf64bec85ba5289ff4aa625e8a5eb29f4cde7e4680a949f35b8bc6211b65ff25c6de443a22d4a296aaa398f6731dcbfc9f20ba39544df7b1e717bf5c297238ed7416c1d275dd4de317b5697982a366f1fb99f43e304a2765d7cb6ebd4315cd94335ff296a5d597881f011172f2d45898497fba943bd17b168c5cad9144f923b9ebc3b2c927f634182f4bc7e7fa342b8eebb2e39e445d558f3997f8772d4e695cb65ea1e6f05b730fec95954c5d66fe2465f8d93f2aa8a3a5e338d9a297b92469ec3a172fcf6d7797164cbbeeca237fcfb0b8efe4fde25958e88d7416f84ff66f298757360223fd9f62bac92ec30ee741c2e92d65ce655718f7323b8e7455ae5714bf2227ce6a695c963e51a08f378628d0a51e25f282bcbc62bff84ee18caed91ddabfb04c2f05e88e536dd61dd445e5c6ac17f116d444ba5337bfd4c9aa53b8b32cf575a37dc57a948cee08cc82f18dd5bf4026349bc0bcb6fb04dfafff28b822f0c737c89617709dc0e314572352eaa24f9323febd47a884c93cfdb20aeaa1f9565c86ff5109a5c3a1ecfe5e235c5354c7b47a68d92ebb9f)
(pk 9 22 0x10964f5c2e2b381c46d4b647bcde3dea8065e03d685b4b55508c5773432385bfef90b45c14d692d7e6c7eab90f3e338339f84a1b841ccfce88d66f6ca18b49c039fb8d488f148e7bac13fdab54b5e8617bd2a82f8f1f4e60e72437c398af2f04d1817b0a5efabd0de535fa8db1d5a7474f5b101126123bf44f2d44bc4c18bf124b289f8a502074b5ff01ea4d785754e7ccf82ba3af6b48f952e4305703a3c8c4df7d8382bc7955462da747913d56a1bba5ee6399dc470601e1a9edb56a8a8d2f7245b99245b87562b48d06f83bc4ab9f08c2adec7cb8e5237e458a8837ce13ba3d7a0df436c5b7a8b9a8d2e18be5ffe093b92dacff01b54c789372a3446cd3f645f2f619b2e8da041aa57dcad6abedcacdf2d411812708dff522258da977c975aa6b5eaa4ec168a54f6c621df77323b592c89752d57a0a175508752bee1f8877dc46d0e178aadbf3e1565a82f25aff89049ec57e3)))
(br 160
(pk 7 26 0x11ce7cad516cee39bc8c456714538c1b3e33718e5e2869784c35f177ff4ebd4fbdb2fa5c82e49362308c967136c56f918892118495cd0af6f28be97c41478660974861226dd219c4af6415890af8a3dda7d18dba5a430a7dd5e304d5d1bd02f4efd9fe9a628ce57be544ba8602fb0d1378b6f3e18eaa9856771b)
(br 89
(pk 8 33 0x4d2b3e83e3b2abee734b53d5b6e5862e55a97b622754b5414ff6ea5ed8890682f02fdaf54c5899f4e9f8a7bd52f3f0ca91768c526971f52d43a29b3ebe04ff333d78c1b414fcb37932873a468cdeae354a5eab83ad893edb012e954e68f4d6b12e020a4cb3783e3f3ea6ce92d7d4db96dc26b2e9552f235b143399851e0767e0c0f8369f9326b6d8a5b17a8c534ba97a3d2d4aafb9cdc7163f8fd0cba736db8dd403bfa5d2bbe4e6db54a6487ffe468651e864b0fc3ddfaf417337c849d4c109ff8650ce6992db71aa40e25a3ddc9a4d432b04735adc24d8b1cf6cee31718cdf25f4b8fc57)
(br 191
(pk 6 16 0xe2feea8b7f91a4503a5a8ea6b9701bf1afe5e641017cd6a9adf2a6a3152c10522a8c76f584db6073f)
(br 166
(pk 8 23 0x119f95bed061907c5b050cdf65f9652b3f08d541bcd70c43bf0a6ad35ece52f87f0ffc230ac55bf7d595f7b6199b79f96ed7a57b38537958ccfdaf3d96f887f2f15c37daf5ba0e95ef92eb92128307c168c3f11fa97a7d8fa9a54b5915abbfe27b2fba8f61a25266389fb594fd79ec5b70b92f5519ff35b65fd5718fb3f9d15adb9f8ac241ad51d6fc6cd5846d6715516c050671ff3ecfd2f7ab6dc9719d883bf97)
(pk 9 27 0x90ee3d896eacaf91ec8c821dcc7aa02b5fa991750fe293fbf4347ff864e655c17ec3f548e5bf3cbec563a8d70cc53edecaa7285e4d90cac49f7650c2237da911c6be5248ad167e11a24a9751f89ccf887f2e138768b4341becee3bb5f11dcac3fe14bbd7fc2d159ec5b30bb5656a91552be159ddcd3b34274c7fe0af882b15d1a337dc5c914292fffc4697b622d9c62c7f417e8938a2d1c3fcebb97e5a8dd3a89ffe8dfe8b86dd4181bed6cde7d08d8a26d140b5703abe7288f1d08eca9d7c84deaa379a5ce63f0701f432a6f124981c762bf123dcd3b34fe3dffbed52f93582fa1aff8bedc907d2f35feea7139bba8c7fb62fe747ea97fbec086b1e50c257e2495af72f746ac96a9bbf6159f9522b0bc3b0a5482f6b17c5fdd5de208c1dcc070996a9d2a5fe066be436a610c068ae0bcbe2b0baa40bc9c15b1122d83fdd45e29d9a5491df76d86c2918ab52d45cffa8c273182ba0bcd1ef901e3)))))))
(br 155
(br 166
(br 149
(pk 7 31 0x4df8c5eb1c4495a8a0c92b38d6166a5ef507dfad721fdbccfa590d95ee1069ff5a2d8ea2605a91fb541283ef057357a9786d5959dea3f0affcfafd09b5c7d71fb5485987e671ad3ec35aa7e8ac62ff1bac744a74320ebd65927d57d7517a8fdf7de3bc4abcdbd740823c9)
(br 164
(pk 7 21 0x20c64fb7507db79de8af50561c7e2c8a46b979c63c090dbde14bd47efb4b815f8c62c75e49848309e122df65febcf6d56b83e551d60cec3b3ed0d64b728ea8f6624730869363ecec25c275a30ac0ef79ec22cf5ae42b0a11989ccd37ab557595f63eef446ad18c9b6b25df7da51d5219aefcdd0221d86fb5fbb48bc92b2f29ae122b5fbccd)
(pk 9 29 0xb2562fde91b0d3252b8b3eb5d643a9041f18625acff60ab5aa0f829ff2e3ffbd248a11a1d35a2c862bf508f62608f646a5ffe6856225d67b3bc2b6b893d84494ceb7413c70c94ab6a5aa0461abcda5106b89aeae3bc22252eaded0f7fe2c9ac4835c423e60908b5c4d70852f54bc15ff0cf65d2b54f295abd17cadc697088f7e620e185175bdf295e6b724fc973b37497aa5ca04f1bab0e0ff17b84d6f83a0a2c8cc9ba6d644c107d520ef243f5bc2fc7d18ea8d1f60c8f0faf6653b4a43f4bc76561583a6b7dc2468edca15c1cd25d34224f9850cd5fd19432d4937bdcaed0ec7ee12cb235a77eb848adac6b219af5cd0e11729766c38edaa1d9599bc76b2e1e22350612e51c51d8116b15ab4937a24dae650697bc4fda93746b4189ef16f6e95e3f7b337bfd3a757ec303f6049582bec3b13d4605e4bbdba6e837c032f11a1d54845faf351aae4f8242934630ca39d2a9069aff97136b2d6304ea3b729f9c94304ff37db75ecef094ba1a8c7edd49bf)))
(br 181
(br 198
(pk 5 15 0x9479ac1be1309144e319c5dc13f18b1ae5a817f78c482a29d)
(br 164
(pk 9 29 0x12616af8a3aa3d4aa973ba6f96f4735c1f2dfcc86516d8dc5e5abd2f5ae4611076af0eafca6f2b8f19c0d35e5caabf4198a494525c3ba21b76cc2e2bf1d445acdd15aa214463325913b5e3d7e971591afb865f8790e9db4b40ce8d865615ec61c5fb85a2b170c81d3a89d7e25aa8e18b495c8ca68d21b379f4a32d013a8c85bb18772d6ac225f5bd3782e0ba9828af95d142b25abeb0ace5f38d189157a865d23a2caf3d90492fa1eee9a5c220bd7e2e95b6eb2f321ec17965b74df20c30f70ca2c8ae64ba97d701b45f63ec37dd650b43ad7b6e3385d2e30adc450bc22bf4994f0451cee3875e1111bee1be4daf76e82a3dda1b49c4deb98efd88d0bc7d2d4b8beaa47b9b58935d7a11169ae24a32d4ea0275ccf0c19c330daf74cac15890e886fa43a25f3103a13896b07dbd13b6e76d07dc11bc325ffb1ad7a09fb07c92339323f3ad94bdc920936bb41d16b3d22f13845ae52eddbfef)
(pk 9 33 0xfb813aa755a2d5e805dc01fb4b91edb5379321ee550ca8cead66ace80496ad61ee974ee6f5e8a65a7b5f0717d13d8104bbc27a8e194e5a93a7b22a3d46b74587baf45a6170805dc8e5629b628d5f7f8641f12db19ec56ad36317020ceac2bcde3b994aa8b30cb514f84eaa31273bb7c3ec12be476b0240959ee5a8b4a2bd4ebbd2f1629ba8bf0cc21d157ef433db0e60a0c932185cb29728b04b7705af3d91cadaabd264458b39a8c762d3ee8f6459bd5a4ca8d3abd6b04b08c3c23594c32ff195ccba8ebb6fa115f4d6db30fc2436156bd4aa3a85ea2252a305e46b6dc16dc9912c4af48e7b70958d6035235844130e779421890691d5a836a8f7528b309dcab2d45a624106d7fb5803f6fd0f708b748ed8a2c12c32d4fb7706d75792a88ef62ecbdf8fbbf4491d5ad505e2d0357e6b755e94888a2c7d61f845f810babf47b6e6512477a82f2aaf4821116b84ac2b05eee461dcacc28b208d830516830d9848a0f89cd6fa4319075278a6761591f14b86bfba920a8a775c862b3f)))
(pk 8 23 0x491cdae7b12094195422756e8341f71b5c28f66304939ac7f837dec76fb844ba45e26f4b924b3f67dbeebe6b83a93d2e0d12caa173ffefde298365a8a7b62a8f7ea97e33d46417ffb5c8647895936d7449c5b84ff732bcff8336f7d1ae532fb8224aa1105eef6b3a866f35f187537cea7d4192cfb3f22d1e83343917905ae7d66f0c835cc9d810fbff0b68b0b8edec4b2a834278ca696a7511bb83b84e244fc5dfbedabfe7df7bd615af95e5fbbdecc1f7a97df63f358ec0825f6325502f77bdbf87dc37b05edb3b8441a4784851fdac92752a9cd7e834b5a3)))
(br 167
(br 111
(br 169
(pk 9 27 0x2384f049ab3570df47633611b141f7fab7943109f4f1c846ff0d1ab7d09eb39547262df9ab0a43fb04f3f0ed2d7cce711982ff60bfdab644937d88e5b03a9912c597d4d6d81d21cbde1a53ececc28b1f8571646ae198a0a730e8e666462d4847de7dfcb5472a1874c22354b93387562dbbd367388daa5930476611996e28467e15c4fd71ca8e5bc76d237fbec1af3314ae47d1198a8b265345dfb08daffe7fcb533796eca0a5ca073cb9df73085e0fe185986f926cbae746b642ca34c2dbb6466d53d12c4de93c763f4585fcc315636b9ff050903aff1991fd94479cc768b4691813d0973fb26c46ff1dcb2bd608c1e521f3956940a9a8b6b8b626dff0c86d7fb1f85bb29ae467cec9f7de17958fa2691839ddfe59269d91d74c4c9ab2d6aaf7ec16f5d6761e2cb3df948ec63cdf67326c673142bba6e5d73f3ec5a1719d37cc50ae7dead7ad8dd31fafcfb9ac111a032d417ee85488df93b09fb0493d1cccd8960974dffca830ffd635dcdc2c13ee570cdebb36b83918e6039dbcd2ba0c238b70896047fb993b7265abbcfb777f)
(pk 9 25 0x17e7d07c096e4c8b607608b6f59afca4c9ae56579ffb2bd19c7febd4844fc1ffd8faeb0c21c181459845b72464bf230ea6d19c460ebfc36813b0daa79f56707caa4c8fc77b603a04462d8680d11bfe0b0f9c60a19ca46dd3a8ea7e3a8522cec0de715c170538cfc868d595ba2aaf865e9aae459c2fa0a0df05ec3af4d73e964fc3f333bf8c16e3ffcff2b393219fbfe9bcdd19df9fe77f6090b75f537bfd163b07d7a96a4db57f6e3a44ed6e85aa95b869da5d039363c8eafbaed55682f5e837958ec95ccce51f61f19c6330a0c61df9c65f6b9f40de52317bde7e2b8be0bc3a218cf0e237ff3cd3983dc609fb8cea3ac19dc3f02238685907ff0280e665d0ac5c2b473fdfd7a0105af26a6fcd71991e8d1d8ae419dd74daa5b0fcb43311594e495c0736bfd35c26baf96e77a5))
(br 157
(pk 0 0 0x0)
(br 99
(br 168
(pk 6 23 0xd15fbc1bea459ea941f4c954cd7d1fa6f86b1adf71295dcc8b7347e62a64aa4da0e9363a853b87ffee77cbcc04ff8f)
(br 160
(pk 8 26 0x135fedbcac6d057ffdb74ea332f844b6771dceab7057bcd9d422b24d190db6c2b638eaee596d81c0bc6493fbdacd70bad7dfce4d3e83a9b33e59cb6aa05e773983a7d3fcadab6c91c8cd703b1c1d2dc94afa9ee7118698e63cd26dfe730888db6770f85a29e17823194d06ff2934442d7d1276d2f9349a6d470da5bf794f77988326df34ccef7384622edcf8178275dde03d3dab6d958d69a0d3983a739589c8eeea609067bce5fb5e9f65629852ab6c225ff9)
(br 166
(pk 8 21 0x3ec125699b94f3fb5e95afbba7d84959ba14568acda2219df8cde5616d7f2bb5c56d4b59f40e4d4d81133ed8c84f763eb9d57a93cbe110d11a7515a5b7d9f835ca02c883abfff35c663106aad37b8534d633bfcbe3bf5c8d35e44eaa9768bdc4998923315df82ba6f35b95b77eaf4be7e0cc6fad6c8926389550a6255e0cf3444d70d230ad8ea6f76aa5b116cea337f863eb97d1f0624b1c32e12dcbf35673abffbc2b198511b5a5e8688d11e7)
(pk 9 27 0x17b893ef7433bf048369ead1f81a728882f1178ad5f57dd335f7aa449bfd72045dfae579b13e1d17f7b95866476b8242f2a867de779f807d772fd86b53ff04df87d12613106692563fdf734389cccc56adeb068441d119f40e2b23d4c62ab96c7fdf9bbf72d46f0234682bb5c85e05f06ff376fc2e96a0d035544bd6096b8662b492f9afbc0bcb65fd48aa113f33883617fa3c072db37b879c3305b0ac3a23ab3cae94b3799af4d5be8fa221b4340bd296b1272a382554a93f047ecf5af8501c042d8c42f8330a3d35ac6b0c554461d36d1ca79570e6bc9e096b9688eefad44d0bfee2f70530a3de629e896e824b552f58fc8fca0285e11eb8682d3ff5e0c18bc8e683a3f7d0ee247d12df20eeba640ae02477a2df2d5b236f6ae9e00d3fd653ef5df6b91c991fa3c5b1e649ef1fbe45d5739d3ed92b3bdcf5a01158566ac044a3412179dc7ed92adf862358248f5c6ba7af423d5ace4c82da65b14798afa3f075b21dbae5b550c6fc596e984e6236dcb58b3bc732b27cd74707424d6a95ee0ae5fbc7))))
(br 195
(pk 5 14 0x1adcf065505e59dfe43a2c8d02f03afdfcfbd702ec552bfdf28b5f958fbb6bdc71dd6e11)
(br 160
(pk 8 23 0xef1694c8f3f8c18df05bdb2b8d60ee32cff88e2e66fa4463aed6b3bc5677532aaf9ae0bdc99166ba6d7c785de6e503b6cfee349e9246f91e753f1bffce4782ed78e08862a9b6e57bb4d629a4b742f2397caa7095918e99664e9c6fbedc6db3fc9bcdd57de83785dde2b49ea4446e74c941b1f922995e273a8b73eb8caf1b40fde0c92db6237695423f26b84e5ae33f954179de66833e4ade6e495e9b)
(pk 9 30 0x3143bf1d31d6b5f0889bc2d54debf05e62fd828ce2526b1d6e513b92c3aa6572bf748f8df38437c5f9920b332b89bd4de4f71d6fd1becde7f9195ee4c19ba05f7e5f2bdc971a6c3c958ea225505eef09c17bbf742ebdd35caf7e3bd7fec6b0a2b8a95f24827ef16aa7b57fb6fd7291462c53589c9b7d9245a05fab3ff5ca37c2e22e6f5e97e225d13d17e6657bf57a277dacee5dd3ecac0bdaf1c56ad7a272eb975c8d3fd7c16a1b7fd7b82b743449db531cb7e2d314bf0bcd7fb3edcbba23416bfe4591b58fbcf591016bb85de5f85efe26c8d1754df60bcaca6f9a4a5fe53234ef1685ee49370611ede386b0bcaa469fdeb05aeef9829be8cdab4ae6adacb3959670b7eb2a52a79675f6b86d3edeb0c97c56cde04d79a7fdee15a68ae6bd3c9b1af8ec1bcfbcf93bfeff4e52ff75fe15eb9bbf77a3775c7693dfe3ec6f83a2b79867e53e47dbf7e8b68d0aeeb3171ced578ddbd5f8c567110bd03a6b9de7aea646845ca0abdc34e5375e6792bd2782a9b3796f1765259315657c97e8d3eccea4ab9f))))))
(br 203
(pk 7 24 0x2880e55860cdaf43be4e597af7a272b6dc9d931cda63ede4d867bf2fea472e3a0c9b6de332cf926ef4da3011b7a39da672f71bc6de3c19ceb25c91997acd089bb3abf0187eb106e671cf2611e6f701dfc1b77a3e6a7405eab2d63cf86dce8f1d9cceee102debe3c5bb53add05e33220e19268f61038ccfe02db0aefdeac501372ac9c76c83ee7869abf3fa7466a203fe75)
(br 157
(pk 7 23 0x49b6e1147aa55abd4d15ff83e51ad4d5e80f1e790ad642b6346708810ad1c7de49f6be01d700adcdb8fa0efe19916a312cc1ff47a75dc97a3c56a93b904e65b3edb70ad7b9f6b48203ec4b2ade7298cc224d645f83b3f163fbb9cbb7a74274b79bdb796f2c85aaf77f9dc9f0ba2e3f1cbf1d53afa363edf52e9d3f97bd13b86d34ea5f2d)
(pk 9 28 0x15a83337afc6cee4db2be4ac179378c837f38e8dae739989acfbfc66f9e7021879c57038536e2dbbd7bf61d9061db3f2f2b3ec37c2b15c438f970eefc2d8efb4e173127958fa76736dedde49c2cff283e92727e7dda15cbb6f2deef0ae734d1ce2d1a725dc59519166df2c8a4b2aa85b7724d465623f687db9b924dbcd652bad0735c49f9f2b06f91a67eb5c2dbcee7321cfb3ed2f2c9f44de734b9596f3bc0f0615c5b085b4d51d49e686ad05234588cef9e70ac736de7de642dee99bd8220c18c3ce7731788b6de7736f590db94ac62f4d7383ffe77a88f3ed56b9249eb79dd649c9e5475e9e61bed5037c570b64f76c7b3ebac665aa7705edb99f9a05a6dd7ef516c90ea43bd4fc847a90f837de9f2ef07dc972b0fd845e22ffb93cac9aad1b7fdd48575133e1f24c28292ca3c2bcb8c54782f3f18550724ce60b91daabdbddb79ffca7b68ae5ab12c83447983d492f54a34bdeb4608dac541927befbc02d6adfceff8e7acc707dc96f3671ede5780964e7f65ba2c361119d06314eceae7db00915bcd79aa6eb67df23326c8d7796486aa4d797fb6c66d16369f40efb5f))))))))
(br 131
(br 157
(br 149
(br 116
(pk 7 24 0x14dfd6265d0757eeee57dc2e81a749e05578054e372ff6dce3b8572af94b44539d4083cb2cb5eea50d1faee1394bfafb8151e994e94852a783204190acb0f7732e70708daf28c4fd45f52a9c2fdf065f773ea96905572ccc28b)
(br 192
(pk 4 11 0x276bb5e2dba9ccb32de0759ddfe7)
(br 204
(pk 9 39 0xbf59a884c2d4d62dbbed794b33b6e7706b5c598d56bf38b11184c05e759ba9260a73d0b5419f40b16a26c8173219feea759fbd2934c6af7d6804be5b5d47502134e9b1c918b12db72651e22c1aea47358965977f5c37cde45e0e89ea5e3f0dcbeeea30c5ef2c9fd6bf9c0d6d69604dd7eead36bea495380de9ea821d65977e0696688b2a28f4e829266b7334ef43f3ba74921e1664724bcdf7539fbaaefb95abd9028f73e83cd3c757b9965f1ba883deb2e9df0aed399f4d35697b4b7a8eb74db201a7365241bba5f8084d6779a9daf2e8bffd49eda975aaf353a5eb3b3d317bd0621df777cd5339b3b74a48fad72a8d441a57a9669b5c1e9f106da9dfe65fbd0522fbe77d3917f72f4e6daaed2493e737f01f2ca7764bf773bf548a0a6c93d06fb3b78b32d8ee1aef85a9dfaf2bcc111b94776ad2c0bb54a5467fa5)
(br 114
(pk 8 27 0x12c1f7244614b37bb44e97b74d63f518c544ba8f04b93db6cb1b88b4e979443d7aed19ddc9d3bdd47e2eeda96592cdab0228b574efda9027fa4730446835eea25797d46a90dea5a9c674be2c4551f38a3015ee7d162a91fd3a0dfc7aff49f22aeb5ee62aae73af9654b2f43aedd3a97649abed3be5e77c5b6e169882defa93fa6cdd0b967b509635aea2d4e1351b6a7f491b51bb6c925d35ec97aee57aa46723a8ea8025aa2cbf5)
(br 108
(pk 8 25 0x3d65fef8ddb7a8c0896832383d97ea9d2e8fdb6e7008dc8ef5f78ba264a4021b44bee74e9145b51896374184dde290345d1e47b0e8e52c5f02dbbd252bd5d25214bbca7ba84c14ee84f4794a8e06de8e9d3c5c9c4ea261c4c138f6ebbe316bc8be94efa44af2eaa5ceed3bc085db7faee098a55f549b9dc467f22bb5466eace1352b57de7ac966eabc7e015d6dd380d3704b358ffbde659017711b6c8fcb11e97b217ba4deb2c8dd877713b9c470d67adb77c26e50a7e82af429265ce23b9dab18b5e7d0ddce32e9be6c9311b6c65419fcfdcb7553a965286f16307b1d195eb5d037b47988e976754d3)
(pk 8 29 0x5cb3538a4ba49ea72cc0516704b10b9cc27fae64a7fb816a48e77e58a7efdd1e6048cd5ef98752ed924166e9f7a5e692fa3c8edb85c26d71dea5d53a02ef9279dca578e48552be4054e170995ee554b6ddf24ed447abb762d06c89655997c1a3f96614598747f4c8efb22ce75b66d83544dc4cf7c0bca7292c1f813e4b36adac13db1ffcdca4541a3c6e7312e9caf0dc0fbb879162cd64e5139fab32bdfc4674d14fd628c10d12db69220da141b67664c135934e0fda9b20a9201d1b8cdba8c5ae49056bcbeefce014bab33fba9ccaf24a89877707eade9a62f83492d916524a3ef69c99039a6a22d9f54acbad03c16a2eaced7d46d451816e9641d73def7b5e7324b55074b))))))
(br 161
(pk 8 26 0xdd374e4fe817dc271705f359dc5f7a46f7811ba744be4daa4589c993c26dbc758690641ace0a2dfe907f24cf796841efad2ceb3059f329e1a0a5abdc82178a2236bdb66b9ef0684c5b65b8d678373a4f970b30a97d509c8d2ff934b3bd25258a27adbdab51b6e563ba1f96201070b9145ad7b8dea57b96f46d65b6e9d7e59a96da9bc930b52fef52e1d60ecb16c02070f97a822d2cfaed7947de5fa34548b48d4bd15eb5edb8cf58c588eebf131b5ec27051b5f2ab83461c66e8b5cfa6b7cb31b582d52f76f52c0bde2f7f32c5ce1dce9a96ddf313ac953c148b59803e7fb7a264fbd60bc13167d609f7dba05ef3ce8bd48d7b1ed276a29db1ab5dd96f9b5ee57a960ad70697f2e3bcbcbfdb02d9cbd7b72b9db1470f6137ac6b97289691fd4157ed3)
(br 173
(pk 9 28 0x17c08ef5d63aabba84d4b56967b2e977c4b3d83cac65ffacf7b53bcdcda9667e1a77b673d6bdd7415482f0fdaf079a6949140f1971b2c2edb973bc09813bd3e5983d2e4b96cd32f5ed96825e9fce8377b3675ebf1268cd7d2d7acff53947b69aeb56306fb5de6a5ba65f13af564b6cb2cf6c9ebb577839dedaa5cd26d5ed96e334c2e075482f0a6c87594665a3ab5edea65cbb494f174a4c2548932e77a3878d74a55769338d2258b69d51bd4c2a96d4149c374b83d469dfd1a52ed774ce990e07ff44e1781385da9de1f7a779ed4f0baeae91189661165edea1ee491bec82eef1884d96b2492a34fa5c17dfbb87b4784f56a96f518a5c8e09d9d9ed9771d6e503c3797ff4133f34c14b4691a48e33bd45b3abd86e6d7fc6576ba6c3b6c73a36dcebc6bf3649cb303edb3f3ef3a9480aea47645b10cbee596bdc677bd1ec3c3f2dd5)
(br 176
(br 159
(pk 8 25 0x8f74b92f52dc992ecc5b0382e670f8b110e37248456d45c6eb22d9709fbd7e1ee4be1cb70b74b4bcc114f5af60763c2656524bf2c459451825f89fa95a6bd2daa0bdc9228c4b761d7e609bd287aae83a317be496494d85a3634ab21a35cb2db7b613d76f20deaa5a5d4f5eb9241165ea460ca494bde5d981db79366081164fc26fd13a7b57989d52bf7a82f77d2e32696b1aa2d16d4b6bcf6512cf7d285b3753b6f30834d6bd9d)
(br 174
(pk 8 25 0x77f996a8db1af4438642679fcb8bdd304e96468a24fb5d2e0a5fef52d7427578eb0b1779457597670d7e9ac91a35bef3bddec09fbd2f7a51fd0a4af4a5da9210e0bd6552924f31397dfb7b4e79bfcf7b22c9dee9a8ef52e16d29ea758b2927eed9fb525ebd9fa0cf4deb52b6fd9bf09c17958d6709ebd47b6372420ec9725b17aaf714b6329f7a593b2f96dd11d65a20fcfbc14b669c347b717904d0e491ee0c47f4d589243784ef5faa93d7b2549265d4ecfad0282eefdee5d7784dfa57b32649e2328dee2cf795e137cb32677c37cc2c857b52a489afeb2a42f27db23da497b7e035b7ded3ed4ef12fde95cfdaf4c906936d8b9207dec237bc21dfef69767ac83f7b6087feacb12ffad953b592e7b06aa5ae179df291db49fa369)
(pk 9 30 0x45bd765a52ba9ea365bcdb5538354b20ace3f4a4daebb55daefa0c238b7ebb4b54f3ad74d1e23aa5746956e5a9ca3491a4fd3a23b2d537ef635dec4399cbffd2fdac0a174148d756be597c8e338ebb6f503896d7a8daaa79b5a249125ecb2055f85db7a8d16476b38cdca33fbd23c21f2cb43f5d41a0ede97e27a520ab3b5c5a472fe9e16c6f34bb49c7b30a523f7e89ccb2d0bc6087b6a8659e338fc4efd6916d870f92647baa74d6275d41fbf32c1a456dba59e194ed9d4459499708f441f2c97466db6ed3921f9d9ba631248872c99248259476c67e8a49d2083ecb0c91765464beddf9b74e0a48347df85ed72966cdfea834834bbbc28b368ef6168de978b635decb788cba1916d8707d1e4909f640a378348ea9f6a00e21c46da93b5c3dcb7932d8a5ea72485c296db54fca5a0ca4d9ada5)))
(pk 9 33 0x5b81fbf2659bc8b97a948b20cb8da51c79ef2c4137399182a57246d07f2cfa5bd4b47851d607c36a976cf6ff7aed4a545ec4a31ee9e744c88cb7b9972b627d4bc15b577d1eb21bbbcd50b9cc5bb2efb5c14f6a7304467d4bd46dab628fa2056934c730f22c6e0e61248fb2e5d6d42697917aa55a0bc36acd4a1f2f7bd28b714daaecd4b2893d2fa74ef4bc1b765064bc5dfab4d3087bd08dde8335be0f5134cd913e991f520bc8bd70872d59116b20f96f3482f6b9d64e9a5ec16fac5e6e5cdc513d2fa76cedbc7b22fbc17b5d522d47bfe8c976ced9163dd108d654b6d8b5b7a8fbe6d86f82b68fbe8b5ebd8b113afdfa6911846a32e5f28ec9eb2ce741268fd7b7a97ea2887cbd2cd16a939ec97cf5ae8b42eafc9f36bb239b37ab18ddb6b24b5c10b49c7d230f85abd13aa5da7b6c7bcd9b34a262f43ed9dbc7b6eca882f6909ef71a5251e9da7017b481f51a5eb322fbc0bcb5b27ad37e88af4b882f67eed4be24acdd4ff9d3fdfa4f4a3209a6963dede6985020870f9adfe8f7aa8d16614e9cc92591625b)))))
(br 133
(pk 9 35 0xb329e0529864c904d316db72f896fb9cc0e5d050199bafc0facb9251ed93084bdf9a6a9f35ee4da4f2e9d2a325db2b35ee93cba387d5a5fe4bafd365fa9eeb0c59afc963701f43d93b1a75e092f5fa8ce59906fce6e56bceb1463716dca47039854f59f7c28c66dff0f923d70fa5df6bc6e3bb38b2bcdd29d8695c928f2da94af5af35904e6bdddf2eaf84902d9d73be37333d4f386d76c876ea6b2d1a5ab479a697925af2fbcdd29d5e88777dae5dab88259aaef36b985b2bd0bce07d445b2bdb76bb94d6d9239a4921316aae55cecb259d681dba88cd65f26dab6959d4697868f55cba0a370973bce135e8cc9316ab544fa07fd0296b2e905b2332cd1e0730c59c97fa8c4b0516a5de69d1181f2ca78378621c78ead7cf7ebd6b8295ea22d19ea8a34e904025fced5c6e336bf3af74b828d35afd4589354cb337725aee9b3)
(br 149
(br 154
(br 192
(pk 0 0 0x0)
(br 160
(pk 8 26 0x1ea043861d1b5445a726cb310e3f1b4ec23ffec817fdca37d34d5a5fed4a31b44ba58efde07429751fe7e458f02912094705f061dbe6c097720867fd0c6d3316c7520a0c4b09106fc047686eaed0741f4bc93304b712cefe4907ee73028b161c66125b21a8c767e99a6fb6483c2ef8142612d9a714e865185e12ea1f8177c76b34a4fbbbc7726c76368fc4b61e184f6b90e9c37bb414e6978b6e14704bd9238ceb416d7cea0e9cc37a521999c9f23966238edab6dc2ee489cba431bce77e0f867aef356fa9a6265467ee1c4b1396e0bdea4766f35e5e709fbee2dea9b897ab6324852ef96e0a4c9820f9047a8dc099b62456a87633771666f9afb22d8fbc361d37d46d795eef0b924b32daad751648c277d52d1e730d)
(pk 8 28 0x6de1b5cd88977c6713897ca4051633bb94fd9238026686dafe82ed33d6b40bd1633b5deb7984ab48e836cd4917aa0edb783e15327ac3bfbdf9b17d03e0d3e8da598f02f6cbbeb3364248c332d9676ac297c62259ab0e9642f1885ffc8e54a4bd6ad118766d861b4b10ddfe9b0670b925af756d4b393669965960eab7fccc3ccab85eb2ea5988db16bcbadaf78258a48261ff443bb91421b95b70cffaea435d21e7a0a75d523afb30bc92ad5df569a64f8b746a5812a35982fd50339fb650df0db2331dba916fc0c9de8c799627977d96a6f41568276a21db23686d3306429f72cc24ec33a59c9ef027243af79b85dab05e024c96c5dc9b5fa8c3e51848ea82258ed4b569a6d555cff0fc7f386ee60df9d16773a916933f)))
(br 192
(pk 7 33 0x2ffee2f8ca1443905df31462fd0de17ba987773d69f2eb2269ab4dc70ac917654b6d4410dcff41751dd754b569a6da9980eb786ee6164bf599b9cc3cbf490ce5a8598b30a9d0b915af01f39cfb62cd25eb264bf772396f26dba49890dc35067d5383e8b)
(br 160
(br 175
(br 108
(pk 7 20 0x7ef9d3c37e6c76bf510918833291656f0ee0d4e0a49e24ffd7f964054fdebf0e74ff716e73010d164ecfd5f9cfd57c0d3b85c070bd4f5f897c98ea9783d674df24fc8acd8eafaa36b8b69d7abb7567e81c7531bde7e0c94eeafb964fa3bf78b68e7e9b78fdf72652f74dc9b6dd75474ce4a9c93cec6365e733c6e1dd4258118bc75d59ea027e1ff68032f59ad01bead3)
(pk 9 29 0xd7ef04eabbed585c20d62ead598ab2c380ab18f30e808ecfaef85c2745b6735182bb507fa0ce27eef500e74cee3bf689ff43b5bc3297bfc19030cc3b8d0ce2709c082a0fee17853f6dfa039ab50e142f6c8eb2b10d1941fca05b59d97285c32c396e978c564d64a8b6d46090af53ebee8e49eb694e0d051d44c1d77dcaef03bee831bc74c2f7ab3d3f49cee978822905194b6834a7050de8ee528f7c0bc5cfded3f5ca192dad96b97c8e83208980a74e6438141a596d9f4b394804131b2db26547fb0d660df4bc861a2b109d909aceefebbeedb9b709d539bb5ab7a81eb439b6dd45cadd7e85c178179821906437b40d3b252861726f02ade05efd0501fb4044e378fdf598205ed5dbc7fd302fda0ef956d27c676b92ea88eb77b6e94bf5babe014beb477c2f27c82e9a527719c4c0bc94ea8ef0c0e171f8eb5a13126636fd53ad3048131f85e9ed95cd8eb2cc4edb8cf0cee21cba5b437964c3bfb9b6b74711f542cd067310f3a933653a22f23affe8ee3b62847595183cc52e9fac1ef01d86ef0de1269999467ae88eeb3c93d4860992dfbb6b25ecc7e4177b92dd304ac7fe83189dc6d36c3e73a73f54f238fd46591988ff77dbf))
(br 177
(pk 8 23 0x1d4292c4b2fd19b074e6430a17c0e67061787683e991a0a43c512c926fa34185cb6df90d1c1dbf4e6832d266b5279a60982accd505ef58b134dab3a9ccb3da869855d2ff64451dc5a70a5e2f0676fe9f4873a598089b7520f540a75e777e84e8cfd6aaae175d064ea5d3f1a5916a7466d0e56b54ed2dc148ac3bf5c2756abb88d2eaae9b13788377593fc37ccd9fe0e182ea2c95fd1bb8cdb64153240e1d99947aa592c44866fd4d5be4ac499226890ff45f7e342d4d898bc0e962026acfd6ac676dc0ee51225b844d947e44debdff0c2f05b7e5fc35d026be832640e9d11ba6e609b575a1f70df0dfa037e979753e7af6a39975b50a16ac9d909b2fc3af512c4daeab189a527291cfa9dd7a64b84bdc482a0ce6b31dc2934382975d5a7)
(br 174
(pk 8 28 0x1641a1b57cef461489db2596de32ff17eb111817898beffbf2fd8a430c85249d849afa0b6a2cafdc24d9cc15b20bdfe97acc74d0cba32135f98a1f02c465faa22309975b5519d966e48cd98a4dbcdebf502f78f52e84cecf586495f84bd60aefa71f70bd7e62bd9b5c7edaa96235683e5396bfc9615e492f893dae5289385d7e76f5bf436b4386f4bcff336da9744b330b416a6d4616d2d670d1f905b577afdfa2f8504bbdc34e7a9b4770df06d334903415ae4124b6ae659bf85156b5c293b19b779dc34770bdfa731f9057ef52cc3ba72e896490f)
(pk 8 34 0xcca7da9d9ffea539687614a28205fd36bae0cd2cbf0e94fde3abfc26f56c43dc9959305830a57cb723b84e6579a1c8246afd0db2d56dee494603b923383296ea3a86f8b79d49e687125f8cd2403a14bb3835bc0a6c874a37eefa724f067b48bc2d9486f39867fad93f696066f761debaa17cb51c0d23bf524a7bf6fc2d85b162bef54eb0fb185a56224bf4709d38d7fd04ca76a7602999eb26d463385c14341396afbbd7e3922c5ffaaa5a8ced4761cbdccee985c262d0b527b6a0d709d4379397c2723df8935e1633316afdfe1785a5782874fd5f9d5c20d7cbd5de21cf92da77f770fcbdffcba2c40ed1a4f522730c9241f26cb24b2fd6605e2d72482d8ce68f7a8cefd23afc7e5b896830f))))
(br 175
(br 158
(pk 8 29 0x6dbbe7df544f5ce3b4bc66359387c295378ec2e8313d235eaa3510d1668220b5552a2dd31bfa06e6f3ee2a62d66c8892a4e7ef070831607c34669f3efca77b54b6779686cd66e616b4c73ad1faa31b48edbcbed9869783eb298a2c4e651be8b41d511984df8672a465aa1bc5b21a4ddea2dbbbefd39c1c2e21d9bc0a6669afce62d0bc7330e5a06b724bf460712ce6932d07c281797ffb0c1385331e4482939ee97e8e0b91dfbb1bb81a034b47dda1cb785e5b57c6b5189c6482198ec1be1df866070c905eb518eeb40bc156653c58ec8865a16af828fdb643fd39bbee5516c96613bf5ca1717efc2f394be3f51ada705d46a720b944e197e829bf03426a9598cc481)
(br 195
(pk 5 20 0x41d510ead03f382f12dea05eee7d4e9a60eb751602db5129efc2d0d)
(br 159
(pk 7 21 0x4e8cef466569d835aefd6abd61b43eb2dbcbf499dcfb96c0fafc2f274b4a33f166774fbd42cacdf451de80c59f51981a59547872086f3b6de5f8642924dc97adde0fbe92fe110c36d3d19f8b33a04dbd46e1358b683075873e8ce0fbccd3739ddb60d07)
(br 89
(pk 0 0 0x0)
(br 173
(pk 8 21 0x3542e7ac9793bae1458a8d6677eacd335cb417bf1f8db966173c68cf0c5a6875f85e3b8f1a69817af867847e6606675ab238b12dee48ed8705e97ede4bd3e10dcb7b86f6c855faa4339ca1558c26666aa38d0e338b8677a050cb54b46b2fd045b31443bcdae9f36f3bc901ba6312eaa4f5feace2c4f5f9882bea33a6f597d523285e0b7eb2d153b28e56305bd16419330cfebbfef13ef5d6847d90535448b3fa09a302bf42f568266a85bd364264116cbb307df73b59ba8178e514baaf53afb9a6ad07)
(pk 9 31 0x8bf58bf595eeb24670c5b3bb5dfe3b5e9fe6cac80d3a8316cee331220de61226790bc5a2cf54f3ad1b4d30cc6d4e84eeb6f3ee0e1644bcc0809dfc35eb54c54186cd5dc9b6d7aeab3199a63b0f9b26cbcd657e377d62da64bd9bd44b1b4d6ff0103a2e1af558cac6669def22c07d0c4f4d9aae318c6f4bd02b36ad9bcfbace94917fa1780fded632526cdfa5d258b3471d424b60744f59bdab9d00ddfae7d02f2d3f764cde193e86f09bc4f549b75b96f16dae4c9b34bf54750710552275e953aa2d7720c27d55e9993ab967ef72bd62d3334c280559ab1ab49f24dab7adba17752f45ad5bb5afaa2cea416d6302074e825dcd92c91aeb32ea45e8ebd2ecd37c43aca2ccce3a96c4f415fe4c9166b3b04bb808da074ec30292f098607014eb714d9434e81c04d90524ddaefde34cd703a6766f24d9122f74997283e698296f41252046d1d4b69d039deb10b1848874585e6efa9f7013ab95d31385cdc543330d))))))
(pk 9 32 0x23198b22c80746ba0e9b50af58da6bcda8096759c3228ead643d70da7e172667dc664b669a96070da5a24233a92f9ca3f526416d19d834da8b33b23cb62f6bc8dce3f19afc8ab38974c4b1ceebfe137ae58ff659a1c25d4750d771fe06118ff75e73438928c3ad9199a6cb265ea3bdb0da01591ceb30edb60e9320339b43d1b75d319b0f1d4198901da805ac297a9a6a5bbc4b5f8fc8fdb2c97c927326d4716218b7778784bfdaf1d98a6b019ffb625ad183567599b7b5024507415b275a70bf266dc2c38528f118fc6d35b5c9960665f98664b34d4b4b50296afc77e99363b7dcbe7353bd5b659519260c5e9067fd3bd6bd34dea0a2e36a761a1bc1dfb9b58b09dddae59fbd521b31ae9ea97defc335f8de1b4b2a249518cf7a548536a1a53f7ba9f724afdaeef49ea9075469f36b4b1dedd05a75493e0f0ccb2765a19829257e2d77aa5dbfa07b6abf6bd7b828cd965ae4974c26a5a2cbe0c6f7bc4d99813f41209ed6f5eb27c2e3397a1409bd317a849de86952fdd77697b7ecb16c337deb37f)))))
(br 161
(br 178
(br 121
(pk 7 20 0xa76b968197c9fb401dac9e36b4f5251d12aed651ef29c0b96fdc3c6d7b4831681a9cd6761076aef09e4f89c3a6d4eb0240df7699fe1db4d46bac1e0795e5f51b92b233b5619eb9b575798310fef03e89f43b5a4945b5a50af6eed566124d3271057a1e93c25eb3a8b4b39a61316a23ad52a5cb92faa6d54abd77)
(br 97
(pk 7 19 0xb3998263f33efbdff62ece8e84f58e0dce3dfac12035984e59d3ed4644dad3c9ef45999cdad1189de0959b6a59020197aac65ed9d52dbe2c76a597da61dc6718bf5b7135636a84fdee720bb5ae5f3fda6d6739ac73d9c7ed32d289a72e052bd20b4eb1)
(pk 9 35 0x37e9dba3afaefc4153bd99d48a927b7ddb6593bbd5af5ee5d9b2e0cc155c4902f5a64ed4d50f00bfc497ba31257c5f0380bd6d31ef9ccd4b2cc5af3075bf83077f73a9986694a09f75fa2d96d37240e7179b199afc0906e4809a6f6a5b5c5b2fcb5aa6d552b304dfe69988b355c05e7af3d980cee31548b4830269bf54eb3af70dbaa59b749c0980b2cb2036d966fd36b54dc53320186683ce5f83a7b6b9138da6e28eb73bccb35380dfa09a4b55afa30b1b6b324497e24892f7463dbb95ef301865faa5b5413dabd693d52f528cf6d7b6c0eabd38dac1afde6a71991fff8eafb874a70fa20b8ce417aaa45aab9dd16599fffa4fb75aed605d25652083c8d1991783a1d4eebe00a4ee9640f33b9c5f2d3b5cfe60ed18330bc1ff8338b9f892e735aa41e9f09b75011383c2eed65d5c0ea8e944901739649f1684dec7fdf89346cb739649b7a8c5aa8b2f408fddab30b33f659edf24d965eae719b145fd703361ffd249b0131532558c1d09bcd7a7bdaf78d397)))
(pk 8 27 0x196ef1de8cb22d9f558d5891d87719cc2fafd24ecf5f08bfc5b6d71b5e6158efc1d7ac6d709a706fd04d1a9655dddded7130c1777171a8c62ef2f96647538503893efdaa3683aff516b81d4eef092ffda95b4e5f518937e51f7a5e3681cccbf24bd9a67e0ebfeb7732192ffeed503a5e2da9cb41dd682f6d482fd16afc51924ec82ad52cf5ed4ad7b3f4c5e261dec61d99910624da51f52cc0adaf79f703b85c5ed8bbe5982f3db94fa2d18bbe9c09ae1d84eee0a5f092092436d5ccbda8119c2d0bc77a58674eef074b36a8681a270ec283a473a8267eff1eb4efd09c2a96ef3983af3da83b3305699661f3bcf5699663384c7ebf23b55fa6a8597))
(br 121
(br 160
(pk 7 25 0x478268c694d8dc6247ec9f56761c19bbce6490f3a84673690dd36c3bfc14d18c469f51a764cc5fd45add0b4c5ae7aeca5db782f0dea5925decb020ec0ec68f19ddc2319644b796e733a95a82497a8ceeec3867c2e51643cfadab8d3b4f1640e75e64697a9ea58d6761c5bf71d42dc79b4365ded2a233b56e552d652e2d51bd51416a1ac824dad3)
(br 177
(pk 7 33 0x713886b1dcb5137ace6a34585e04fa072cc1e61709baf4ff07a8cc2e1036b9fee3c89c5321b89087fe436b0ee8cb396a8b23b5d7ae53eb84e6619794fb271d888c079f4c28b3771a64a5741bfcd6b20171358488e5ce31e71da849b8c3b25a90e2951b84fa8b02016b053996674f55180cd68f5388cc107dfe9d75007b5cb6a97a591b5eacb6cb8ce6e2d56cce2e377)
(br 152
(pk 5 17 0x77cdc17c351b85aea96aa9c9203479cdc607079c56675)
(br 187
(pk 6 23 0x166ef6b8be5ae34ea8c46b3a2caf53b957a18b4dd2da83702236c52bba449cc02e93ba09d30674c79c6ea33)
(br 188
(pk 7 31 0x2fc18da6b343b9916cb76df264c2497dcfaef45ac8973b1b79dec8c4c384f58458fab6a2c85e5638b05eb13d63718b67bc3b3d567a6771b276254b6912ed63b470eed31e23b8cee8a1a56469f53bd1aced5e26083e410da06cb0de88ce9d)
(br 178
(pk 6 22 0x5eb59059bdb1b55ecdcc9060449e330bee96a09b4cb3ee8da5992d72c77451af6469ba448cc0fa3)
(pk 9 35 0x3724eeb55b135d32e919cc20717a05cdcb5aa2d92493e1bbddc3c86d32081f4d8d6ab80a960a124d905aa01130eed55e8ce4389e81fbdb26f36c124ac8ee0b5d23391add2c925b2120aeed6f6669bd4ec77033bdc49b79b85af2bc15bad524b64248af56c4c116cc207749acda349189b025a5dd674bcc17a88cc22d09925440e03385a74620c1f4bb88d605eaeee65f734c671b45abd0d386062316c0f960dc5b07da4e6a301e30ec02f52655a69f08b4370765acea26cf188d2f7d004433bb59cc8b2e1b80619dd488da45a7a0f882d69a642d2d982233d68c77d52cc120eb3835a8dd32dddf86e559d488db4f54b545b14b8f88b4266088c27932d885e265b276059149852e4bbbb4f17323490e071d804da2d2da33af75cf56c6fb91a338da1305ee6499729a62d2088d7b96a29780e2c1480bd52043b97264246721c59160a7a816c83a5a477792e1e2d9b81504169bbb925aa6196a1c28b696b8ce83e2ac6fb83e9924103982d90103cda34e5814925888c26662181f39c5b8c6bd919b84c23683da54506074b50180c7826c0b48b3cb3098223718e9abc19f4241e135e8777af14184dac07b5)))))))
(br 127
(pk 0 0 0x0)
(br 117
(br 185
(br 155
(pk 5 22 0x4902f559af4c2b298a837fb8c8e755f9b8924e1bc597f1e5fed41f3b9adc5964e85)
(br 152
(pk 5 19 0x4f8df7138da2c41f35984eae118789069b24a2c462d81d1ecb)
(br 119
(pk 5 17 0x71afcefce0769466d903ff94b96fba2dc57a1fce9649189cc20f)
(br 175
(pk 9 34 0x274873b0636a9112cfa47f587f46192de23b048a97bee2d937f88cc60914b78b6a33acc22fd2f4a978b6fbfabb4264bb8b74de331d604ddd82dd3ce962cceebe3daa68c16e97d5f70f2745897e75b149d218ee7d5922da77cce2be7e62f1b2c338da9de701f39d661ee2dd03eca36b2dac863da0c3dcefb8b6cb2978c29be1d2ba8c16b6eb8ea94aa316cb3512f9dbc697a965ea0853d69b0fc8a9be1916d3aff35982134bd44ee4171c586c9b44133ba8f65b3d6267919acaff6ea88ea1546087ac7542db578ca34c94ded509107c2697b84fc19a8f88b7eacb132e3182e12d8f658df709a5c834a10e1e3a82b8d844c89921c82148dda6fa441d4b83e97b2c2660bfe2ca56288ae325e2ea913a5210e8e22e59fb5a2289dc97090c2f19afd27a5e94d705217b8d1633a32943c8b7e99c4cb0bbb4851fadc426336ff2deb257a3386dd5152cc1182d209938b30f98a0afb9c62c324d81)
(pk 7 26 0x52ed1bda5cc122d294ad279a5e1f02accf5fd38ce32e97d7e977ab4f245df9b234a321d2f120cda71c9e7e3b8394a4e12446771eda44ef5a8c8d713f29426be4efe865f7029b408963d408780f8296bbdff8ce519b5f77cd9c95f1c6f6267ff26ab9149ee9d3088c4b1043dc79c7b005a78a7446aba6483e9b146d23fcb38d463680a8b2c4b2ea4f3054b0988cef166b)))))
(pk 9 33 0x4f6726218a5aa14be0149e84c46f53176bc66e28cedbda44b1a4fc70ed7a63df99ac5fe491cbb302ae817b544ebdd7ad58fdd35fd9212d661edf22c57b9adf12d67769d60bdeb0d2f6d50ad709cb40b7a05e22e99d18335635f451dc36ea87c9d0f1eb2e860b7d60713eabb840f0cfd7bbee0df1c2b310e1e1885cfd5f33713cd3aff01dc2617f9a4ea7ef60cff4fd0bc293a0730a28192c3c31eb412f87bb4bb3167fe25bd41be2d89f2c4bde3228190afd087f5a8c9f19da75451882d739357fd13ba8297b568870781eb782fc61043fc23ae4475e29d039845b12ce145771d48a9b1dd460a4d9e6cf5a527a5c5fb549b66f4bb567e37cc7e264db30decc877b8d2bead07bd5ac1987c148ac53709cff696aaae34ed41fd7859de97c5a691a5ea95cc2e9eb996c4b70cbaa8daa8f0f8967af081ff70fccd9362c40e9d16fac3a9fa297a9216e4dbd64955e1df8d7c4c39054649079ad7a9d773fdaa62bb53aa31691493af03e34b885f5e87b51dc69d54ea52a305eb389c2f85e0ded2fbb569d19b6d618efdad726c5a490bd20503))
(pk 9 29 0x52187417ab5d4bade6c5fff1db6a0534dcaa31936af61bdf87e771d8b9ea41026d44d9b5462fae93aee7dda666c3b19b3b98a1f05f810919d7c2e369ee8c43416a9ec286412590c837d324265d7dcf69b16d5707db51d81885f0c92e34788777c824f5dafbaf7175945b9d69edbcb10d349ac667a591d76e1421f842e43bb52534b6a90dafad06d5245cb119c1d0527d8a7eb64d32ea960ad505ebe43056a958c2f25fb536a26d7992718ea17b555a5b1ddece13f1dc2e1fff014fb8ba52970ed3f0c270f815a6efa963bea82e13992ad3d9aa7e6e435180469d18919cf662b55eb1b5eb96d21b42420843fa8105e015f3d785aed88b60fb8c1d56ff81ff59c5e95cee1b87c9346013f3fe3c377b0398446b7833ede594047e49209dc6755daabf05ebe1e1c2a3162ad16fc6bf866096596451f7f5b551e1f691a692569a604162be6d4ae7087b6a3b30f1))))))))
(br 155
(pk 0 0 0x0)
(br 123
(pk 0 0 0x0)
(br 127
(pk 0 0 0x0)
(br 111
(pk 0 0 0x0)
(br 115
(pk 0 0 0x0)
(br 167
(pk 0 0 0x0)
(br 179
(pk 0 0 0x0)
(br 121
(pk 0 0 0x0)
(br 157
(pk 0 0 0x0)
(br 133
(br 151
(br 158
(pk 8 38 0x2480dd669b7fea0fc378ad7b64ba34dccaa121adecdc94eb628f8625bfcaa12f9051b83e30a0ed4b3a29b62677021fab6a0a566e0709704c2232fb5e9a25a2caad6f14570373ba3dab4d55de2c3357b6fd6dc4b2b20a7446132a8787a8ae95cbefd9a376ca2db512dc6f153a59139820a4534c444b984325b93de6a2c4b79914c1719dfd5f2ff3582ff709b6ed788cbe43120eb8656f14922b8231edb5480b8ae8f4e888dc0ea33598adb12cbe237faa43c86370a38c45a60889daf2faa52e4930a3c1ef140e77da80f9a97849051e9d3b81c8a436b54b6de297c4757ef116439a4d9dd52f912c466b7fb6de2f7ea8d659c83dabccba308ae26fee415990ea4be120fb64d32aa6845abce0aea9ad)
(br 164
(br 101
(pk 4 9 0x15c33bb920af311b54aa11)
(br 125
(pk 1 0 0x61)
(br 83
(pk 6 28 0xd6ff8647418daa347a2dc22588de282eb227719ea4771a8c66c4b1388e6b6e5f0ac2856362c891eab3b56183c2225926232fb6e27097709866f2c11753048aad)
(pk 9 41 0xff1bbbdfffb37936074d6bf9e1a57305c909e318c26247e5831e70a7ee17e1f86921ac8d76b934f3627aabc3590af5cbff303372ffeba26da62312c9711459140b2774fc318a2c8a259240f2ecb6b82b5e115789f2d218780f4d2e964ade601c44ee595fb5ef3728c566158513b5d2b9145a60fa90c4c072fc926989623592e56b1af5e6092ebf1b2286396645da4e6589aafc16dc6b5f17422ea6bc6bf5ad124e77f86eb2f511b581c6bd79dd67459821123c3cf55d2fb6e15eb9155bb510fee499d5165f1865d967712135b5373aa3c4f5c2837f91a078626811e4a7ba9e46a0c2927d1ee17fc32e914d660b5fea4dbac26d71684896770b3862cd5a2cf827051dab168890e527693b6a2cd1a43a7b3e2cddcd5f186e3bb564c9a6b3915c93055a25cd4fcb867046cef335b3e8f3fc1db72393e4698ae13ba8dae27305af098b4252b8961e026fc5d5adb9a67df6a03939ddaf15a9e136baae13c9f078b48c4311166ba4faeb55c5bd31dc1f3d41f87f23ef2e45724240e97b3dcea6b6bbfd9f53c9ee46b8db559c72414ea7735bffd61aaebef14fb9167719db755c472c117aa4f781388f7a8cd6259dcb311936f978a13658ce596bbfc5ae7d5))))
(pk 9 41 0x18bb56bc22b355dfac893208c7936236dce656cf736bae5f18d343a3eb5e62e5da6449cfda79fa9f3fc962cc86dab5db72fdef78e6245eaeed8dd2eded484cffd5719d4bd0a5ecb843a2755489c4b11a5cdaf79365784d846c9a11690df6477f18450cb40f4d55658b35f8ee36410971776f6ab323a8db7249ea621ddaffdc96c8497e2b8f166370c1b23f6da610f6d66dbdae4fb924119c8e2379924be8f34c25b21bd78d3111c294a9ed5b5db212dba0e1af40e599d9eabd5f84cd0ee565a2084fb6ea550ec971ad2f7f9876cfb8ad678f03eee209dc309dd4753b8da6954221596850db93edea91ebd20e5897091bad1ae4bb5567b66b79a4f2faae6a8923ab446e534c0a752d3f6fc369a0f95422d3ce0daba9dc6e59ed9260f8eec269b3edd35be9a7386ad2bc26f559)))
(br 159
(br 149
(br 122
(pk 6 23 0x754d59af336e22f534deb23bfc9f7a9dffa5a9987b8b6613fa8c2bb3e31098488c22d76d57c5f73158227f84bedf2ed6b84de631022fe7c5b658dd52d52d07cb3)
(br 113
(pk 5 15 0x30fac31d81c0544babadf6fd09249cc5abd)
(br 120
(pk 4 13 0x3f56649516e8c5e6579cdf70ae2d0109)
(br 91
(pk 5 15 0x1903fecf84b2d467d24c9f0991d34662d33e09bdbf)
(pk 9 28 0x23ceecb090cffdbfc4bdb53c03b53b85c43248dc1d22a0ddcc225acef5e67dee8daaaed8a3c242e376edeae90c59fdd9c86cb4f9b54136ad32f4cc416d4ee04f5ecc6e6b77518921fd709e2dec38488b13b8d7ffbf75c0f1ecf91e997048d16c0f84c8aeb324b3e736111a7767d962db6d7140246fdcfb966461b68d5107cfa37038ae02777fcb51dc77148b66b1ddcc2e4c83e3ff5734ff3711b2d57704b3a359fd8cb3e6f862eedc6dc333e7f4311ed466137a566bc28dfe9f1b81d9bc091afb1b45b7dd4f5e8eeaa234bc7efdec4bf7326f2619a6f32d17f7a0b9dc5a3322975b60a7bfe7d2eebe19467597b9cd4676258e65889bdb3048a053fe26f03a8c9bbf146199b1d1245c1d0201bd6dcac53d6536f4fa8af4badb8cc4f0c2e45eed5491669b5f91b535e020a75dfa2db3e9a5976cb3bc695b82e186330657061ae90ea5f24500b37bf44b1b482e130bee9a609322315a8cd7fd85c667f418def566f30ad4578a4589dc8e372e875999198a44b396bc9984d7e7c2c68c776b0cf7b0db72b2f524cfa3d2d4ee45248cdc27f7dff44e5ea8c5d53ba6d5a617f0d7a9bb6074aefb1b5f712c7602579cdbaa2f34185755f5)))))
(br 158
(pk 8 53 0x30c0e9d66f249e5b6ff23b5efb01483ac5759a6c66d7b91a37110dbc516c6d41a8db6ff47a91b388dbac3792618f5110aef668f63abdd570119fd9e4e60b91bbe56176cf2f592318ee5ded174c45d01d58e4e191c929f6dc01fba90ade64b1b75efded30ac4cbe31afb6ddab270962421df7d50082ec37e7dc227d6aa3d3a7aed81d7e5f091525fef979cff42ccacbed5229adb74ebf44e259dff712baf810939d3c7dd1a37039b72f0dc3e6ddfbfce7b53ec25fc17c1c1705d7c0be456ab967598c6dd17ddc07fd3309a9ed58c4feda8c22fcd127df54e75a2cc17436dd349266476ac26abaa5e6fd093c5116e822be7313b6ad57dafcfe9da255)
(br 161
(pk 7 22 0x65b74db88fdfbdaa6d75c5af54e88bd4a3022d9a55765ab5df1d805cd7c63d6807853bf67705ceed50affe1dfbc46473989d3e08c22adbd398b4effa0f804db8bb2c622308ab55709827ee4fafcac2d2fcd355df7ef04ee93dc262b9a7a877bd4e85759d8e2d927fd6655)
(br 125
(pk 5 17 0x30e0f896dd0a446024116c2d9a5bc321670da5e6734e97bb577)
(br 103
(pk 5 15 0x4db2cee2b93756abb626e9324697aa5fad75eb6c3bc44572bd3a3b6c50d7aa9025173)
(br 176
(pk 8 31 0x1fe35efd864d8b64579bb4ffad0cd7a464def3f71d1e69f24bbe277eaf775b73b5e75260fa89f7796aaebad5059959a5aadb83a14808b44e9d7eaf618890ddef31155e0e9eac2316da8a757adbb5e337f6cb354a203ea2308af8bee63e4f3442bd71d88ffcc2db7689c59feebcfb31a5f7ac932f057ba59f04ff74eb4f5498bf9ee0f9b76763adb83cd877ea9f2f4dc61c6dde81ff1b8cab3925faed27ea4304dbde6d9cd1aab97b3a69006f7540223b5)
(pk 8 30 0x1ae05d7dc0a6984d619f327eabf1848ce500ed41ccc987cad75b6f0cbf5f1f75d2584c865a6bfd90c34cc20f9f49ee6b333d7346fea185a60259e6f2ff567dc337cd03acc5c6755dab358964905d748f78a25b759102564bdba620cd7d9ee4efb168882b12796656ed6dc59df9ac46189d9eed7a9e4f91ad70457c262d12c928e7789a077cb74cfd45a2bad166330da8d2ba526b1181c45279824fa916b959245ae09b5d78962709bed7e5fa20f5b399888076a6167cb36dc7ac39a030888c7d6185d5a93db716959bb5646823f633a5ed7138a440759fab6aba4909f7c25e58432b265dadbae85cd34bc672389c937d86b9153577d52f13d592b30acb426bf12cbe16d6ed9aebf19c4e59b74fbb6bb7d5)))))))
(br 119
(br 163
(pk 9 35 0x6c841371427fd13e41730103f395ecb75b72bc416d8458e072ede8eb46f9af5716220b5929a9062ab93e11e75f3ffd99ff65861b1f72cd06117b32fc36e80bd4db579041fb38fd86a94e9ea316b9754427aca5f13b651be06f8141a8b560735b5c275d479856586dbbf6f42b413d50ea42e1be736fed2795faf237c963990f6c36db975caa955df6117535ec115e7289d66cf7166572d7967abba64a7be5d34c9213db72f8518643d780954ad58b5d6512cbe276b45bec22608ae13fcebdd50bf7eb380b742907df70ae94b65af7db5d7a8a3b0c62320a3c765f76b56e50bb1c1bdd166ba39eb9241f7dd6727cbadd4222b05dabb27dd4a5ce135ed93be4eed51599df8f55cf58af747fa740ee66b4587cd91759cbacec56313ec2f66b35d3665aaca7506ed6db6eb1dc5e468c5ce1b1661bb3cb84deb29ac735988859a7d5413ea4f52aafc36cc2fded697a2c456fe6ac75639bbfa43032ead74daf093dd7f55a8bfb158eeea89f17d0e5d5ad5a79fad7cb51d6ae2b57c05ba69aa5af74dfa2e5d3ee7de195886ebb721958ceb2e6cf5c56bf965b77ede8be7f0111ef)
(br 175
(br 117
(pk 7 22 0x20ea58e8613a5aa6c823765c3e3776efd63bf856cb8b88cea1101637c127fa6fdd0ea2bbb552d70963bd61aaf671fe2b8eafeb26eaa4c7fbb28ffc77ab5431ab5fdc26b4ae113a965b604adae756a845fef5432bcba96a62aca59c3e69af5f6f5bcc4ff20522bfc751b55ddc7f71b3ed73aab5b72c8378ae5d5f863e66efd8284faa305dcc7029f)
(pk 9 29 0xc715ed62c4827708936096c3aae276bafc2458b5ea97a56b3b646c8b81cd99dd2935936b3b54589d82e4605c2babcd68df4a4244613fc8d9deed952dd59c9f9715e5b18ad9ace312bc4f446532cbd5caba64c1845734dc26ccba16a96a3111a7cae37c2422fd3715575e877f8edb67a84b58df4fed9b62b6cc55f6ca7a46f8b1b59936e570f5b9cb8adfe5d2cf242c97f1be4694c772b6161dd34df7fb58592b3b06215a9eda5a86246410cce389bc15dd4530ae756cd5719b1d7920fb75eccee367cf670ea1725a85b39ace654ee8914c453624c2c8575995ebb336ea4b78ccbfdecd7a1cc7e706654c3e771ebb6ea1992c9d83bf1ade332762f1ae4f759cc215c8d4bd8f7a1ffcb216215dd416aaf4134c590ae07641d53ed6036508b0530b66dbdba9d359cc224bbafb31b3e70addc7396adb7f8d8276e16453629dcc2195ee7d2bdf2b31580a89a63acd60a1b55dbab284dec3))
(br 187
(br 117
(pk 6 18 0xfef52082bac9a5aa6b479360af8ddd2d48b0209c5d7ee2f6dc56fd6b9df1dc72e77568c51e5d3088db72ca5a809ab2b7d87c63bb9b796b0ce363de841751b)
(br 99
(pk 9 31 0xd97e92e18ffa753beda2dc60215f65664b9d6a213a49a602e13ece59ab1db6ac2958e523665c920aaf1cd8e12d4ead7e74bc1d76bd5cd87459f48bdb03a7506b30ae6982936d9b74d94b9d5670ae8bdb309b2d992f872de4171965063683e94acc0545ba3ac1415d364de11baf6b25fd992e3635b5e53b28d5851c20af664df39f40e0297b5c58c6bebd164d9f40e57b15c6593bb82ac56629eeb6f7a3b80af5ab6b86446bdc1476f5104399dcb17252fd90edb231c3b6ca670fdc5b01d4fc791e14c76b93789f016b16737c77233654f6acd6bf6100cb5e731cee2305015913e2347a5a81db31664fa88b325aa7cb257ec9dc4fca403ab35e14dbb3f19b6639b7cf671731daf0b7acc2e9b20829af6bacefba989be4bd4b2a229eca5715c4f8ec3b02b3966ca5630b5dd14c29b595e5911a6dc5e177240e95d676efb3129db1dace365635c2ea294aeb3ab679cd993e7703a5a89ffd5f)
(pk 8 28 0x3171c92e7050567570f3ab5c5e4515ed99d9ddaed722f5fab35685c9f3a8afe4b296a15c2bcb3595b7bd7f22c8f3a9db1c6c73acddf63925676dcea4f828c72715bbe0ab2925ae44b3aace498dd11b2a2d70bfcae9cef52294d2d42b9b35695ed724f82b58827fbff97dc4de3322c49b2283ef53b80a8bbe6dabce62da526b6b82cb916bd36671abd8ed702bfb5c9ac363beb33b9b359d2d55a7f63a699d49f0ba5c921bf9a90a66bf9ef5b22324ace757e93e975f1ceb371a0cc103b1dae558d58af76dcb2971fd5e1bfb6e86cf9c6ccea499155afd54b925f12c8ddb2c95afec71b36d89649aa46df206ccedd407ecbf0a6bdf35a9f35e6b0dde88cc7dd09d245fd7d5)))
(pk 8 23 0xd9fc98ea60f9aef4eab3984e6bf158b1038b625829b186cef47b966366637ec04d5a9159d57e692f4e759ab5577a95414be7531c0a997e731b0496f5e3648dccac690adcf8eb32f7625f1b355e77ab6c92b2b62b389e3c551247b9c286ce3b67f723d8e69bf1b3116dcea139662b2f82bd4b26eaa619fdbe7021767ce370c6129abc1b7ce073ab62e386c2b256b54736cdfcdb77))))
(br 163
(br 161
(pk 5 20 0xfdbf31ea564af5ae62b74ac6fd272bc4ffd97c992022269f79dff23713fdf6c9cd67)
(br 107
(pk 9 26 0x724386ce9bdb39bcd8e3712c14bcc6e25b5866db365cda60b966365faf98f5a0d8899659456d5bfc472cece2cec8232bcb867268915e61276cd7293c3165ace1bd625bcc1f511b692d63ce19d643478136c26f4533bf025dfa7de63ad96c3a2c4fe39684e5d0ba56b3516bfd90d16d30880422798b936db7d9d4935a359a630e5b5adb7d97527acebe7dc596b65ee86bf50978e596d81c11cb097c5e03b0ecfb84b37fbd58edb232346e7ac19a6fb1e7970ce12480c5f78f536e0c22416eb5de70d54572193a4fab1239051625b08ae590135acc87df7e8b37320c83459842b9676c33e1c594120e3c59b5b560b8d64381bf0570c8e4349f8e4579b56fd167f7f700d497c6dc359c2b3320b620723a2da643111eac705d75d6648d2ecdb26b1597f6d54170115d6819c0bed7c030d8fde39896372d413d0c2cc373b84574591dfa26cacc7db0cc2bd9ce76dba97cc711568e76bacd8ebbead1583e8b0897db3f62c9ad54874436731cc9d4fb4cc7bd18f0ea5b3)
(br 125
(pk 6 27 0x5d717c59ac0e59db70904e6f32eb3b07c46750d9b5f38441159da67db9db31ed705c5701862d35e56dd5fb2c4b)
(pk 9 29 0x13ad9bfdcefb2fb986c6cd3ea916b4dfafb9e63bc741b2c5993eff6b05c6cb665f737fb54d9598d7ce2d65ac8468bbf056d657844beb3b65962b86e385f773ec936f9bf5458b5aa6cb4c767ae39af6c0ae37565adb2d982b988cc46835116afdd4371b726f756436e17fa75b60734d8ebac6b83724dd96a6e8baa7bc6cdb26caccbf7a00f07ce3b3abbc08598084b2bc70b444fbb39f68e13abd44efd73bd65b24b569bbe2cd4de6119807d98aec776aca16656bb36dc59eca77d54427d66b22734c5a118634ea4c716663fffa8a2663dd5293d5772462492c85ad7efad1c97b312c92b3a572b6de0577d809589d5247dbe705c15c36bc22d959a3c6716fe8330ad5e2efb114b5529d2cb9cd6fd238c43e0ae08f791d0d5273fdba8ecef59db64f84ffdbe48d1178fb2c75c122aaeed1af9daf7988d4422b304fdee17f8edb71e25843598edf7eae54a5fa0aeea8f1b7e39182b88b9ccc8b3bccdf694b95df2fa3f5c77acd8719d570bb947533a9045aefb1582eb323aa4635a69b66431ac095ead1d9a68f0bb74b2db8961107c8a5f1b3d91b333bd5d))))
(br 171
(pk 9 34 0x45fdc113966fc7fdba68afbdba4189b9469a91fd5efb198ec5ad5fb80ad8d9dae43d51695e5f91657af768eb52e088c863318e3bedd3531673fb57eebe0ad53b6116dff413eabf7643a857773906bf4d731522dfd553ec4b1ba8cb27d03b8d163b2085d8e299583a73705527dbbb74fe11bd16711027d82ba99f6a92c97c227fd52a7993ccfe75957e70b47fd57390422d88b68f6bb49376c1dba926d8904fb7d0de7ffd1aaea6de69ccd2fd6e8b7d3268b6073aace593922b91a235d66b393571c953c77d8edba73cf9deb4d70fa2e9a337042659dfab5ba692a5a6fbef1fd5e01bd1689d0dfa63ac8295afd138b5ecc8d05399ad52336c44b0116dc69d4ffdcfd5f3b8efdf6c8acaae71dc3b9be385bdf19a3c772598f2b98ffa4afce2bc669d098b145bd9bf5b2773921d6636703c320eb4d7fe049660a13168b1039dc7d8326c4e4d7519bfcd6578ae3a9b97dfa13b924b02c58468aff608d367712d52d8a3d16b226d07ce7dd68aad3db022d7c4e691ba680a19a659f78e6c67f72a828aeef8b119dfabd15b9c0a5a771197)
(br 96
(pk 7 20 0x39b4cce076d16fb3fcb5169657a2ffee375ac96a4b2ca2d9f028327fbc734dfd2fd0de6590a167f53f9665a88dc29abd45f7c95dba57a682be4e6fd0f9677509b73e731c2e0ac277896ad3330dd684e4db6677)
(br 101
(pk 7 23 0x19a5afac345bd991ae10cc9613c5b1f7ebc917fea413048a93c2625b98661f22ff4865a613a82734d450ccdb30ceb57a08d15e1bf427b757a6083e4163ac83cdcdeb5e8b44b70e38c6313aa696229e82ab5670b50aef9e71b37f1ccc23377)
(br 102
(pk 0 0 0x0)
(br 161
(pk 6 21 0x9f79b821221efcf333a52dd31ff5aead3d5dc1711ef1689f638084c2e8b0893a889f699deaf04dcddf)
(br 173
(pk 6 17 0x17eb38bab33bc6fb5c570deafd056d76512c2cad6717c359d3e33b5c6b777eafcea6634cb42279d6a684da0d674d2e8d76586f97aab423c9)
(pk 9 31 0x96b0cc7272bc8286468cdfa270ac09153a8bdb36f1c8219b04c2258b7ea0aefb809f5c26e2917921987cbf69844eaad14f476bbd632bb5291984cba96a5f82ba3b5d66ad6e9a6fd3c84f785602c713dd608cc2862b9a60ad70105eb4ebe6057159a7eaad7b30884cea45fb1345707c146ce4836fbb1db6e2f86ed5684e8a96a43f66fb0512cd36cc15ddeee0b875e39ddae5670eb0475d6a7fdd9f4bc9a7146715d294b58659fcc09d9d142d9053aed0cbb89b0d29d735d67fb1c6597b309fbc4bc72bc263313d66252367df8ffa7a9ff0e88e48b26de3f196f1f56e978b2c27248c15fec9b9f0db3d39c309e258b6e17e81b7ac3772b0b2c3166691c46b3829f727198c64512cf596a2b90e74dbfd09f7e02e4b52b15c36737dc36bbf433f313f7c1178d63225aeb2b1384c82f37dcb52187c86b2d7779d409b61b7361fa915f2979b6261b118561f3be4b09ece0cc571849c8e25df937bc5b4e97e824b52cb1db30472d5cdc2d302ed595fe669beeb53e77c76b8d5d6316adece1896451a75acf9cc771b7782be384f2d)))))))))))
(pk 0 0 0x0))))))))))))),
(br 137
(br 151
(br 164
(br 112
(br 104
(pk 6 14 0x238c61174f5c653e5238a3dedc4a4c2ee4f98227d140eedefc9484db7979060893e65791c50724a19ac22e37dd76a279173e422973e57f1d0be86b7845b2172f7f918d44f212247e516fad)
(br 114
(pk 7 21 0x18ac69c5f2efaf926c7c26cb73bbc676ca193467613bef71edca4f984278c6d923c791f4e05d4f7c91d0e5ee2735187b8389a0e73659addeb260bca4c20b96b649f7704df2a793e173d828eb2689db85d33ab553d062b953b2ccbd94323a0ae5b9b39c5ee43a3bbf1d)
(pk 9 37 0x759992288c14177b3055a43a70f577cb347b8f9afa4450f8e83d29f0d84e53191fe6f911d096c9439d88e898559ab20b91f88e54579be56f1ac479bc623e58249b6bc61861365f38f650e1c586d963a13269291c1cd59f743e51f4d63b2298414aa256ad1e799796d19d5bb3211f650cb73582f7c0a1d64a6b65a52d78245cd9a719c121ddb81891d5ee39c307d758edf5d355e68b38e09e308f9d9651076ca9cb430a1cbcf1a0e84f129f417c75b221f7cfadbd3b5e25f44b417e9d6a3d8239acf7a213174ec4ae988f4e518673f98ab9673ac8f7b705dac3b2ceca7c173d806aa0a514f894b6bbe399680af7eaad1ef6e0380f0e9ca3b2ee30935ec0bbda1a3ee321b09ac5f3d9d7ce195f5961ec5cecf9d790e5252e3a52eb91dc8c3b35b8df727d9636aecb27d11914c13cb1d2d09448765d765139711c12e259719f45f45739dc5ce7d5aae23a3c0e3b1304c772e7296888c1659767b1dd84c898ace2fec8b7a6f08c34a4758d6948e6c7581d67512dd1f63a615d0babe23399ed1439af9acba5a430b89ef)))
(br 168
(pk 8 29 0xe084f37bcf6458beb7f393ecb26bb8ec9477176ebee3e49d1f4d6c6771dbcdc111af6242b525f58f09cf6af10dec288e1231be5766b39ecfcaa704476f93d4943411d90ed1f0914df2de73bbb659beb47b4d7041aa772a571d8284a1b7689b2aa2685de6cb705f75f63be4760d0521a7cf72e02c3d25133ee4bbd84c828b08eedc58e7a834eceecb1df9c550eb7b4f94424aacbe513f0cb4f3739df5412a2bd5466b0690d26172aa5cee0e28c311c9ee2551936a78a3cf0c233178ec8be23cae87606f609ca414517b121debc3b579445db22ed342ef6aa27e5c499692faa45bb8eef5236b4971135)
(br 91
(pk 8 27 0x75a3c24c222e72a88b277ca5eed39d96ee3b68b4eb61c9dc41bee9875892571730596ed7320b9a09db9ab864bbbe776119c309dc9d58b1d2085ca7e5bcdcc8528f25185c4b691d292e8c6efb1d6c8b6b7bce713063431ccc4b5279ce2e1e97616414b88b1e1ee20dee4bcce6126f04450b8d406f920b9cc35adb9ceee09399e747929c7cdec3541a94e7a37dc06369cdca4bcdd5067bbd9a9de4e05929767d2d399619a24dddb2f31cdb212d613aa84c77f3a6eac7c431102c9a3179a2bd984d6089b4558f21d691fead5595643996ebd9a1dc48c7580b711b4c245739199b1ec495e4f70b83a0a136cbcd0c2223e0d35870746d30b64244a8f9b8ab239b5b2d4e5507)
(pk 9 32 0x5a2288d11cf2ad731ce1bd5464179bda571e5847b2dfde051aa3f1d1278440fc5b99d6131e71c03ae727a3caaabbcd450c825fb59152bbd546ad06fc84e71354d84e3597065deec4a3650fbdb24749cf2e984c8ee0b6e338352f056ea89ec489ad62363b6482c7426f96ea9cf64a13bb85ab213888d645f33bd0eb4ad193be3c3d916ec1add089a9883de3dda69d8aa5930a8c76230754eb3bbc1a1120efc35f54bd349ee9712839de112cafc5a1320c1c76794be59968697e71cc035d6ab83e0b00dac9ee1cefe572bc3eb982c766b2debf5ee5a251acd04a6c26d91366bc704b8fc97e733d8380f4e11a3ef32f6617c864bf168391f6b712bd5a8276e23ec88e9f2e9247ba74797fea3d99c122e3c9a8249c8c14c32190f5697a3dea031f51c4423a2d687d7046735dfb56251688d5b961ea46ba86f9e7e539c62e5d5))))
(br 169
(pk 9 26 0x4f93d1353edbd1f20cb8f8d329cb672c94be6f03dc572e5939bcb2733b12e734347a3fccafcf2bb11d4ae254df2b4599bf6e15aecc237b1225c7de51aafec99cc9a2d549046a0d38d669713a2c4aab5618a577d1f795c98f91fd89e479b241d23ed64af2e16e2c2daecc8f958fa8254ed8245b057993612d92a2598ad4e4ae5a4397e30faf614aed3e16e5964c15f1a7c7d8f8ca131e8d12e23394ab52077e46b4984c7b2295c557d6ad84e547ea9dc3dc33b86b5a9164a611d9c6d62759d2e563551ee4f25d6643ad156fc7b797e824537cb33d894772d6dcac2df465912cd68356a3d3a19b613e6fc5a59acfca38e5f579c47f94948268d4e46b2cac8f82c796570b86f3bbf564be91f2d3e7541635c5cbc0c6bbf23ba6c3356f693d761ec96b14b9e463a4abb30aff44aefa25e0975968837ed5ef)
(br 114
(pk 8 21 0xfa71315f29a1ee9d736e9dc822ac78ec337ce3e81f2c46ff9cf1f154c5057989ce225b22a858e7b603a3ffe1af8a3fba47db60673888ba231f7672c0acba7e512f3ef29bb1f3b89de513b6dba77a7434b968554f8fbcab77753ab17f8ae49f01c07e7028a65d0d8e8eb6c90fbc598925e777b25ec232c1cfb1e7f98d6ac671772c9f30b67947b1ac1c9316a6ed8baef359066155365ec6a73eaf88cb7d4787cac1af9730c192630c7b6e2ef79cc770f9363e1eb6446f12b6e844820bfd)
(pk 9 31 0x11dca0912a6d4a88521229be49b75b753c8254ae8b5edb26acaca99756f18b78e7e5a924eece616818250f4c2db39a6f81db2a57b15a5ffe15b224983ea44cde3d19d5a3322720beea54ae979cc736e0aefbce55dac9ba1eb581f77947b697208644b038ced8964dbdd926160f7f4bb7701db6e08c3d4bd44bcd498f75a557fbee611c57078c25c1bc7c14101c5b4a4df1138f6e73bb9c7aa11bc6a257b6daf068ca976aab4ee4a978eea96bdb6cb0ec55e32d38e6f8c4132b96ee095e5f2cce7610b61ab4972502831aff38955aa4f6dc6257aa5b3aad62a51f099878cb312b563c04b2ebe31eafe8e09b712bd43de366f05ab57b6cb6c78dbb28d4bf55a79b65eda9be222d4bcd6cb2cf94dba1bfc7be36daed5a9dc637e9266b1fa6b7183d2a524df1727d96566a091090960e8f26ce65901be426332bb7ebe94a7b05ce8aa2287a0e57f1))))
(br 131
(pk 8 32 0x31998065d2f7d26c7df3693de69262b6e14b94ba57aa5eb3584cf6d9166530761b31aedfe2e4378b12398445e5725cedb3cf88b63b8586b7d8bbf71a189012a6b30a54afce26646bd4ba8697fd2a41c0fb7e0a24169d2995e25cd418ecfecb71365ac824f81c7de32d025caa6334ba1d2892e2976c8b4d6537afbc1727c0ef32ea1b65c4145a4ea6a9af85a1d817ed68a63d893fa5d06e22cd24945fcdd5)
(br 127
(br 157
(pk 7 21 0xcb00ee372acdf6170f4934ae1927e8a3dca561cd2bbb4673b6e8b10f55af6cb02d532d1c4b0eecb398165cba8b740218e0cec1f07289380ecbfb35697472c91e4b1ec2cc201418d8834ae76cb7fbf32c941dcbb64975997ef6e559df6dd166a5cb0adcf1c332381cffc45ffaa9e7f4b9dd8e5a5f)
(br 160
(pk 9 33 0x19659f1c0aefab24eda23fd9fcbe97052bc62d58af121db5ab474af50e31bd8e5473288ef7c7d43a784711d563d3e7fbb9143d63eff8631b6ea26ac2d3eb99c9bb118e64b11e8ffff187dff0912d870a5b72d9ff978e9d3b8251fdb2b104e38111fff7f23cfea20e35612618b6fb18c9fa3fecb6dce63d23e3570c481d657c8f1b760203ed807cb19b6ac1f2321f992fa2398f4667715c15c363391a8647e3bfcffc4834b80a29590c25ffdab4f8b42db271cfe5df10b6b10c9141e8390fccc7abb2ce53374c8231bb45cc715b6c4d6d9671d1e8f8644b64365f0995e33057ca3d562e2cb598a2074a482048e15b1afb092dc8aed3f95e27ccc634b58eb6ee086dd30fe561b6391cd0e4687b8b48a1257947ec8207a04b36d83b6e9d70794c7e3fa093be054f7a83d07724a22ba74ee5916c267fed975ab8631b1d11cb47ff2c188fa215d3a775b9ab3ace545057d921a3c6c511343fb04c4b0db936525e17099ff0cbe24adf257a982b94df6a21a3ecfd1e9dd3a9a0f496e3a27ea9a910ae2dd5)
(br 169
(br 187
(pk 8 22 0x25e56551f60a48c832f56adb96f395543bdd1b72dbf829ce3e7ca7c2dbc68c3fe84ac2d51ccb44e5bd1f20bb91f05b1f11cbdb7dc5e4feac610ae3e047330be436d888c762c5962db55da2720c58ef7615408876c47ef2c7cee6167ba2d2e56a894f8623544ab2e5618c02575a8eecb0da3e2a8130b64c49be72dfb997c905968f47c045b979e4bb459dc1f20b2dfc1da3447f22aa47dcc730f97ec20b48bcbfb395cb8c2f21d9051f7f18577c756fa169f6e57b1620a023dd6a35b2fad513eb316671447b3814c60b90f978208725ad4c380bb8b312ab579bbee5098c5b2fb6aa193812be8c1ad097d896264cfc696f4689d5a9dc017d3b96f599f7aa15b95aa2cc9763a205048bb544e776c8b17f167273d9be65d5ab9920b65e6a259b94f65165be52e772b55e3)
(pk 9 29 0x617d18803cc9848cbb30b7ec3ef32f915c6be1b7405f7458fa47c4b232de14bee5985c17cc80bdf2926db847c7625a742e33f32fadb8b68b012b0297d7dc5b24d2f724820bd891fdb2fc5694bf42bb0b98463988d05247ab522d880857f63327265712bf330c43a6fa64beefadbd37846b985730955ecd3dc1e34b3cc8ae1db0a2c4b6c60c62b7462a2e0b6efd2cc26e4c4ef90bbc9f61f5cd1f016c449b0f324f70e8629d9269928b7da57bb28829bf208577689e5c43e088d6ea5df4725f45711b325f7c65d86642bcb4d3c683efb80be42b14bea6f8dbf2f94e5731f4c497124bc7c2abe9cd2621d1db8e67d41b7404f6e4d9c7ea4d8411be82bbef2ca28656725edaa2d0959f8c7d4d1693dc934365d6a38d0cc2f916e893dc24e649a3edbace4b08c5fb6e2bb3d7e964bf026124d44b30b8b65672c7c6225b565f1e3e5b715aab55f6dd0e65da342ba2df4738f4c92fd844f10b12a91afe77))
(pk 9 31 0x985c48c604830260c04f9557ef1198967f04b1dbf918368f97bf23ce22619c41b03dfd941b5336ee202bb01dfc5bfe4190df4021b03feadb8f127b76af2cfb0c6410b63ec39844a7343ff29bb84124d1f11408fa0efee500cdf0769be4141be40b147fbfeeb6e1dfd864c2254797d0c16736dd107dcb45c7926abb922da7405b10560f9d92f4592462552351b7424f6860e3ea0d1a03a2ffc15c2c15d97b60aec216f119f45b6e8ed97c75665848fa5a276a80a5ce69d7fb62be04a34aad52cc2e2756adb13d4bbd44b27f8cee8f936e641a17129e4b307c7995cd595aeb7268b19b8d1efd120fb0c492ce33b0579738d949ee3ee5bfc12046c717d47d465f1d88dc6028aa210c1cfae67b19b75762ae0f96258bae8ff9971601d884b03b09440eabb6caf0b828945a7b43239cd7c95c2b730c8971f057d59ffc62fffd1415c2c7a1f42b84aae049b5949316dc918c76450240839fa4b008497d74ad545da7977c9ffb21a3a0c5d8ae4e57824b402144a05f02562d863b2285eb4bf0b0697eb328eaa9cd))))
(br 84
(br 160
(pk 7 30 0x3c845cc852f913b9c32fb81d1e05716b6deccaf13f6d92de08b9ccc418aedd7c83a3397c72ff7b6c6598d673c71ef821588df76c5c6bb65b6d3a197381dfee0966aa6dcb308becd78ab51ed3e31c4bf98e4b6abd5452f)
(br 169
(pk 6 21 0x6107f7b148fe8767469feaae4a3c48aabaab8e5f47fb0edc66f61e70d6fabb059842b169f1aad70619a1c7d9d56a5d73eaf890cf6b782cf8985f6a52f5120a3ee3)
(br 193
(pk 5 21 0x32e3e2bbe8247bab5fa593fbb99308e4d0ed8896e39a4d0b5d9fc0e02e72de9d)
(pk 9 37 0x2b91fbafb0cbedb4f36d8c4f53a61058bed6fd139663e9649b53cba33111f6fe687d5dafe68fa15dac29e08d4368108ea44be435b0ff9fea79cf10c224044b0e6facb0f4721eedbe6f6d8d4a60b13dd889a3579b2d7fc4150c76f97f87aaa017f7aa5ea24147c3d88a614a5fa8f1eb5e2516a7492861b9a2581b408042b8ce09ef2b2cd05f6230aa9345ae4e3e7266256ed6e8363e8aef6e0bf46a270328b813dacc0bcdbf06cd7b71229bc3d358945a0f47ba75b129bc6e69176c0986d795564cd7523ee89ec523345ae2f2c8525ba5e4d61124520b62160c8bf0c0a2bafdb71ac2cf6222181d6b2cdfa2316beea9059653b357ee2f7b312c7d450a5b120c0855548b916259119ac4808971fc43e89f905727df708a8b6d2f7174f4b8ae9bf4244b770416a94705723e9d052d68f25eaa2482d893e7d2778aa53604aa40b544e552cdb6350f70a5b1169057e8fff86ab59ec5a47fb3905afb960610d845a1eeff4eaedb19a02cbe7012096e8ae8d13d2ab2db154bd668d7fe8f12c27030fbcd0146b2d1ea93f954d4471ee54aefe461e751045051fe305720d968d7f8967f54846df9c8727604cd8f2085f439aff6b219ed54a6f5514bd1f07))))
(br 155
(br 157
(pk 7 25 0x16af84fed58a9e1bc8e7949e31bf44a238b4acaf0b8565f238517f74fbad3ed662ea282bfb3eea44b2bc3dcd6411520597aa3e8523191d52410697c5c0259939f64a2d970ec16e48d48e2d944b527ab12898dec7b310d4444b8a59bdea46a5ee08cedb8d51e272e8effaad552dd1190422fbbf)
(br 168
(pk 0 0 0x0)
(br 193
(pk 5 15 0xb24c3d7d82619ac575fb55fa2f81d7d7322b2d04e2bb55f6bf158565a75f2a9)
(pk 9 43 0x11f06c5f02fa2fd105c05f6e2cb27c178f2b06dc5969b056db8db2c28c37e418da8f1842dac1edf605af2b21a48344edd16caf2fdac7d5f562251acc2fbd50c4b438b3afd1c15f0b0ad2e360d65947af90cd62d2b00874b71ae2c5716d3a0a657ccb88761b2d399862700857fbbe91ffd0bf0c56432bdf5fa273cb0815db72b4edf93a7b16858908a1913848d5aabf02e28fec41549d2922982237a8350c575f732733da3df45b6da5edb85c936c51f0cf5aa259b55fa79057b67316c8a17513cd2230849b7835f413af84e255a9755e1592cf626f99d9ec3020118e7415cfa3dd58818a1acac297bed588ae2b2dea24a095ac2ce22ffde593a0b0578f9686d0ad86ffbe686761d64c15f724cf68f9295f27c498cb2c36e08b61597dc5f7512cc6713b2c4a172e285716fa0af58857fa0ae2d0b4701a598bff67b02db45b882c363556247c945abfa902b8fa2e352b548955a4bff4a63da4cd8c3114fa5a2da0c1a1df587ef16d2f61058a73a0ae5f1344974fbc5e3b724458379b2dac4ae0ecdf4bd3244b6d852e4aa506198b770ee7a857f612973595497774bdf46abf4e8b6db45cd0f7057346ce229128c3b1169051fff))))
(br 184
(pk 0 0 0x0)
(br 89
(pk 0 0 0x0)
(br 107
(pk 8 23 0x6de2b16d76d8a766a19f5f6f90b6a4d6e31f737bc2fa1b9c6adbe6b92e3ff3e42b8947613bc8d5c64d07724340a4b2fdf7e61adf417703457a6939e6156709fec6af9b997dd3adb833ed1c7186fc80135837dff9f62b86014192dc9a51c915cfaff12d063ebb9341c83160d5f61a1303804cc03aa2b09eca258d64a471680e2220aec831daaefb12c934d7d2e8b42da918aa900ddaca3320e15a3906ff7e359f427c6723b9c9831c195aa5f4827b316f186296bc877df6d97e47a3fe856ff251e7bc8325e76e65325c97f02b3b72436db09b563c57c7)
(br 197
(pk 0 0 0x0)
(br 206
(pk 0 0 0x0)
(br 167
(br 111
(pk 8 26 0x5d8bb1e86bb21af8adb719cd5850ce7dcf759dce2b8b6d88f2b3b741c1b8f2fffcff339a6afcc07afa9f026ae74ff61c9f128b4439a81f11bfdfc5da1cd3eaa51e8b6c5570a4c5119cc1d16bfd7eaa0ae24c15e3eec4a0eaa4fe2e9162ddd955da3988cc44b4df0b7347f9d4c93bd84051efa43e70b62527c5adbff82ea96dc076229e2b9ae387d15c14c3a6df223618d435553f83a21dfe8fe33ecaf21bd64d974397367b95b8c4633768d4355f3bc3225bfdb171a75dbab3fb54b3a5)
(pk 9 28 0x313826b5da9e4612b998a0d3c8b457c71e774662ce59b9d52d593af8d5f057f0663c78c7d5bf67454b823b16a4f0b88dbf6ee3a3dd3768cc520966ff86bc72fbedfefd562332bcc2045f6ad0617c57b3aa5589adfe023211a234cb8e9d2f95efb74d3cdec44ae2bf18f678e253586c8a5bb6caf0ca0dfc9d3f8be8d073bc2ebf2dd06e08572bc67e60b516bb718cdf4e34650c97cc24d15d542fb1cc34f2a9a9f61cc9c271117d555881de6dd15c55234b4fe0ae6b4a7dc5b9ad8efd7d31c0a3dce8b0c8be7d8954aed3a7311b9c9a12aa3bcaa638e2fc783155ff3ed7e15cccef2b18efa058405746a75528f012a8941aff7e89738d9f73822d7d7e8ad8e8e638d5f79893a4f95ab4225faa8cc32d897dfff22d15a3d8ef915d96dd77b6c7d5bc4b7f9acbe1906beed88b67cfd8d5fa9da51f37e6b0ae155841a5bde6ffe0a95762a81071ce7d0d93f34fba97f81d1e02f9e38639))
(pk 0 0 0x0))))))))))))
(br 131
(br 114
(br 133
(pk 8 29 0x11cdd3e25ba4632bdb719dfa457d16c9d01512bd76010fb6e2495f2f22896365f13b947a8b998041bfd9adb07b9fa82e56df9cfd07ffb345b6da0c3259b94d320c59fa269b809366b06d5e4986f06d664518cbe497d7284ea4269fa88f74eb945b419ac9320aa754020107df448fa4a42ffae9b98046e30a7524471516172be19cfb62dba631ec8d3798ce492089ae9ab8abb4cdc6717ef724bce18f986ac5d356ae0a4f5495e3389cfd3180acdca2d88224fd4325f167301178f91f3ea2dd21a6066bff62009ea9f2490669ffbccc234f6d1f1fc304e2c9912764666c98c8224f29cee626f2896a90d2e57b6c37a6b56d547d16b3e3)
(br 117
(br 155
(pk 2 2 0x3971d1)
(br 108
(pk 8 26 0x7981f29df447719ace45c9d025393b6210e3985c7ca21d3fd4e279ae228899143789bd7bb74a6e29a97b38270f94e8af66a34a7d39a9547e60b47c37a48ab1a9d3a529394ea6cb7101738dd4bb64e48a136c51f2ecd11fa6b294a098f3dd1cd12dd4653375394a4e11da59d078ee16cb1ea6ea726c082d7894a7d9ae7f5fe827a75139bf95abd63e8a305cd52bbaa51c279b3d32e893d4bfa5d273cece3ff39369dc7a43773998e31dc0fc9d2d5bcd1f1fe941e3911674a7026af3d23f5ab98da5d1adfa358fd14dcd58e69d26c7ca65d51b3d47b8e943a51837a3fadd05dee59dfa0ba93d9f38d67ed1f10e621ceb7ade662a95ea79c59ac16cf51f5378b83af75c68f9fc1ee213d6567a62ab57381ee717335f)
(br 67
(pk 4 11 0x1244f34a6abba6a57397ccc1641)
(br 56
(pk 5 18 0x3a7d66ea6f59251f9aa49bba06c9b359b97c873cd754e0e86e1ba2453f85e319dc8e39)
(br 34
(pk 6 19 0x17cc29ae9ead6e33058e4fe17817d10cd0d74db8de1470c2f5290e88178deac51f3380be6ba6451c9fca60205ebe14a3e7324d39667aa9cf6638b0c43a951f270266305e82d9)
(pk 9 31 0x3e8ccdd3657ca586472cd523ac9b2e6b167ce6caaeddf37ffe8fa97e93f897374cfd63bf4a9dfe6335697392ce6c8d99a6e3bb582ca61b3f927ffa8c593d30c9aa37fa18112e8e8bb77f4bdc2f1f46f2e9fb520dc724baf9744edbd2aae671f4e9fd49294bdcd72bf35b72698c6ed933158a5cfffa5d518c6b382dbbe61982c6e173f80866be4e93bd326f339bd639a7a205e52bfdd20f9cc6fcea5bd6b28d6fa89991d27b2dc46e55c2cb3ff86e17cd35c83f745b46c1bf32988a722489fe83fd254a8eba4eda2c623a8ffa922d598d09864be1985ee9bd62e39ff51f52edc5fa700f47cdd96a77c8094f4a1b8da77f4179faf5f3ac91c7f54aa774aafe6769992618a314c8717fd9feba650e47705660f321d1d7b3248e2b83fae9b6e948de0e5d2f37f8ddedaab96e5922f99bd674034b712cdbbfa05fab058fe967162489e748e48707ca3464ed39fa3311f825323a1702fe9c3132f524a9db774d291bc9c39d246735fee9a8c6e7ea8facff19382260b3a452412cde624d394c720bcc651bcc725f17dce3199ae8335f5927ef4ec8b5))))))
(br 149
(br 157
(pk 5 16 0x8a0f808b12bdb64685adb5d5ee8336cdb0bcbadd05d3b6a6ad66a33f8cea9)
(br 160
(pk 8 23 0x3bd10fd26f5f3326cf58b7b68f0de59817d948e6f0c074ccaf099cc4f49b2ea481d19ea85233404ccb33b1dc775dcd450768b4b0ec335f4ea9693caf0d9b5b518a134cc8eee371ddb73a598c492be4db551e276d60c777e9626c42d5105e7ea7dab6df6c1d4ea3c8a4920945f4a262e56d69c27c5253d5ce60eab1b646d4798a57a0c6669bfc8a1f3b45bd2558deb392048e0eaca4da9cda89a4f52ce6fe0fb0cbd0e29ed13a0cb3074e74602e0436dbe510ddc2edd24c27a9dab74c3796837b990bc378f6a9da6674f64b303641e5490eda616ce89)
(pk 9 32 0x9f146a93146d6c96604588485892682e4945ac5b0b3373b2483a453fb2c8e617d19cd341866192cd2f659fdd323a0c1d228ccb63fe05b6605b9b86cb41d7d24b6c8ad8b9c161bcd319c6d419fd4b6d4d9b98fa738b1b2e6ee05e4333b5be930c1d1891426d59cc1783302befa36b9487fe8b116fafe6d8de21819d35ca9ce6db74c8a368bf3acf437968a702ff3b915b6476c605ec2db8fbca243b2ddb6ff1fb99479847d9d2280c5b398dae50c8f72184ea4bb6d966e523bfc37a1ae8d6d303e967e9f7646cb093e59ba66877ac5f339fe5a30a4aec619d0fe2c0be9dca36864d30b27419afbfc2552c2d5a916c8674534f9c33cb2910b7a33d7c96cbe8673334c6d6d9b8166d88d46452871c556a1909549a7764ebea9c179fe33aa52f4186585b39a0dc3399891ca2774824f8334d5d83aa96cbeb62db30fac9a378026eb3185ab0a48ad89fd964d3ebf429772cc9f20ff8e79a8b369ab20c53461f46641376ccdb699b2e61f)))
(br 157
(pk 9 33 0x1b6830db2caf1ba3c065c279a659aa44e5f315e6e98ee16da83e2cc8bdb2a5f4be6b0759ffb67eee16e7af30feb505ec8bad90826987db2ff4ea5c2db6f60eb3f35ea80c083299313782db7eb59558c3e9a4124f9a7a79c780b74b4b355cbe3389d3ada9869c16ae95285deda276ddbae579b6a93d2507b660bccd34bdc90cbfce69d20a2d1e613d9ac5f0b24817527d04b3f2bde6949b3c9059a66b1b25f8dba6d9ba759ec93e3d7bb8c67419a6270f8973f169acd35d17d06494d022bd06492f9c7d2e48e61646bf877473642c927f41aa76a34de66293e23418cefd1397dba06a7a236f49e6088caf12cc2cb73b6c071e8302c9269f1b74ee5174b580fec9a6dd5d2c9a5966daa9cd94b974a31e13c8f3ac0b6980db662a9ded14776d5c94189352cb007445b616aba6a797c4efd03f02836da8899746d7e97d2f2cdd233b6a6124d3a526ba3)
(br 151
(pk 5 15 0xdbfb9ea494a6d13a9669cd234e6e51692ff227ea5b525d66dd)
(br 161
(pk 8 27 0x7b8335bd41659a2d1f294b42d54b4bbd636849a616026b6c4ee9d1b44e16a49274d30485e7b6c5d3836ea941fc5be8921e4bfaaca11cb5d3249d8f74b9a3df9824928b1d85ad1907fa3944ed5f23e93e8f82d5a9b34a44e1ee635d32f8fbfa698fa5a2743c8f8586cbbdb1240bfc2d61cff31976fa7b1ecce0bddc0bcb7bd65b926776dc5a7de329e47c2c8f82ddc0b6cc7d49188fa49b4cbb6c51fd5124a5fa4fa88edc997d06f511a5ed89fa49bb877b647f94948123fc671988625a47c2e9e68290fdf7889227c495effa2e72f4c263389ce26dc5d7c49328674129c482f34c3963ebee21b18a8cbb125a2487feb971b309cb0b624cd07c8226f0136f4ecf738faddaa3091b3e525cb449a8d764fb4e534a3631f19c6d7f8876d42941b88f69afa418b33)
(br 199
(pk 0 0 0x0)
(br 177
(pk 5 14 0xb6685227ff48f4ffa4e4725ed0ea93705e5986f19cd99d1b04b4cd65f)
(br 91
(pk 5 14 0x77617b30bdae537dfe9d0116a913ff8cb2c7ce369cd71)
(br 93
(pk 8 33 0xea746d51bfdd3090bd2b746d1f14feb7b29cb4ed074c28fbfd8a00d38c94e9216a3b05998b11994587e02f6113d366a5519dc621f98bdb2363b06c087e2d4539ff18371f0fcd97d05e55cab1ac97b0f6c26cc32d8a94eee30fc09572aba3feb1eeeb02c3dab125a687348e499cde605c0b3f0dd3e19ff54618e2c5c8b714b8c5a19f9c37699994e62939ca8e72a97cc7b33db32647e716aff0f80cd93bbcdfaa54301a8d993a27eacc476b)
(pk 9 23 0x178f68f8f727f942916ba647ddc619d3fd0413c602f9a05c4d309f7241d74c9b3596636b2ca2ee868222d28374fbe8710b37e5077bb5937326cdf46e5942e68a99a39d1c29354c66cc4f85882240be5370f9e6314628b9ac1d7d3d73a79d95ceff6d4af0b5119e693fa04b641fb702e54593e3efaca34af51711692e2a527459ecfd1e72eabd41f04d3b9c7b8ee47d29723092618ee615294fca671b35da972c1602f954e31a0882a77f9299a0b30a3c4f9bce87fd22e33d794671745b54c24105887438f916410152b2dea0b2de4f937946ed30161899cd3078085e6a942f14a4333fadb2275153789ebfc4649059ae45c23f66e231775cea334ff4cc3eaeddd0cd301bf49f1648d72c5f5ab5d90b57b30491deb0143664c1eb3af734e89b8a31f2704a97fc134608727a72d1b)))))))))))
(br 149
(br 160
(br 108
(pk 9 28 0xef3f375fee52381b1f188b65d2fb560a39a701b4e6875f17ccd96f027de3c5f0aa33983a3f16ca7ef3be8e8334cdc7d2890fd473ef84cf24fd689cd3478fc9952c8e2dcd04e37aa27c1b7d13fab7653aed141bb0fbe8e838f5023f7f23c38a3727c468f7d34391d5d81cfe79138ad9b4b13e14a28e8334c8a3f6a9d8d0e8f8be8ea6f8cd44589a621c991391c5b5d97414761163fabb62f81bfbee5733f716fd58fba9e9fb18fb34653ee2e27419145b07417072da1b10e17849811daec1d47d5a19bbd4ee5075f4240bc28933eaece68f8bf5ae9a9cdcad7322da388ef685f7da59770677f542dedfe8773a01dff4d0bf4f3318aeb0cfb5afa5bcd0c9b0da8c263904b0e9cc73a35935daf70df780e85c8f444389e8483e7699a5e6e0ffbc0e023b4376850588cdd12de7967a27a46a5e2f90eb36a6f6cbb5df074348f9176c23f78c4ba5d8b53a1c5c98d47d9e85c4df8f80b623b6d93e43a0ddb4e7989d48ac98093e4d86f194634bc2f77)
(pk 9 35 0x16d1fbbe0aa32dc43bbc0a68b6db80da7288502f7d6acd5d3ca3b72dc9790e6e1666e6776c31b35d2b11bc59ed48220c7c9243d53b89a5f6d546d786f86fb8cd97415060e9cd1f729cab3248c64e94ab4d50dc9c461709ab4af1da6b9404ef2cd1f10ea2ad2fc336574598505ad1b6a7f24a0ff5761360125a8c14bb88d35b77e92f2db561b62bb47d5bb63bce818de6edd5fd6bc8ff296602136c51ea441a1aa9b2718cf2fd0bc59b565e7d1fbc14beb5ab3945c0bf6e9d3cc1c483f4d134b08a0bfd4ed3b26a7d761b4ea3db726fc7cda9396f0c80e1d06341c5c438b11c51fa96124c877fadba75b541a49eb06a88fd35b1aedde0e8e6d2f3f63e4977148fa88deb0904cbc7368f9254b0df289f3ee1799c8f80a09fadb89c8eb949f4bc921b1eb1f12fd68f20cda138c8ef3441a441a0bf54ccdb13f5a0aad49b4bcbad5bbedb834f50bda60dfbc4e3b6dc9f729a6db04c347))
(br 157
(pk 9 34 0x1b868286e1f3f91596036d8af0bcbeed24c281b45bad8dfa1328e9c8eee0680dd807621bb6db1734e83fa7fb9faba03f38a7770b03764b5163fc0c4b65aec7e0100a4f2574c25a300af82f4e0eaae457700ce807377319bcb774730c10f92c588a3b83897ce14e0f46ff45914589ace6fe16c067f77fee39cb40e03b113a5a3285f780b3bb5c88dce93dd3008dc27bb05ba66c60e230d1f6b41385e265a8b4e8cf340156928ff4e499ababb62f505a52fba693ee52bc643439da5bc33de65c585514e9de931ff74af5381f0d74c538157d3a6875d9da7269e4a12d16ef780e1a498e7c10529f2ec65b27eead2f0203f28d97d53d68034e9d077ee12edced3384f96ec557410b41f850b6986b0baeebdcbe46b43aae2583aa7ef6e93e8372bd5b68b05b09ceef05af5257ac0bee6109b647e9a83a593407ddc61c3a68505a2dd372ea91673eaacc131fe368b68f12cc6aec466b0fa8dfa272341d3f81425020b5380c4cba45ef2bc1a49aae4f966d8b776a49)
(br 175
(br 152
(pk 8 32 0xac5b60d0383e0713d6dc34a4c502af90d7477c1c933321a2cc10d21bbe252c479c5891ca15360523df5912dcb78873b067a959c76b31ca0e2cc9310f1e27fd26a91e99464dd384e1772a7c2f0a30c2f410363e7e9fb0f747d53894820dd90259a66efa9dca41ad3946641539f7ee698d959ce936ec8fb982e07d0cb32fa9c588a97da326ca90d21d220b9cfee4a0bfe8b3ab91f5396e8df0defd2b1864989d1ecb36f070a2cd044989d2f0c97dfa635d32080f1e17814cc31eef784e0bdab76b95fa6ca0b7459890162db759c83f70520be3c0bd879a3c9993691d5)
(br 176
(pk 8 27 0x2dd3e2d8710ea93c98a5d2f8ccb6a77bc6727c3782f291d983409eb0e6b4e834be5a19343a3e3bdcc945205e66168951f41a9d0c4f7f42873148290bba05e7354ec67785a7e799289c2627bb23f44a49b82abf7a1a520502712855bc1f6df61c52f9b4a4b424c521a1399bb7540a43e6afe835b1a6fa5ed91acfcbea24bf7426242d1fa383f9bed8cc383834fa479a064f7829eae605fd4342909bb)
(br 184
(pk 9 39 0x697d34d0e0fac919a3c629d05268912d0b81449da0e11cb4059785c2d0b65e128f7d0deac61aae76d900d02295220720f4dc119c16c32700fe92f9be06a68c4714ad4d7d7e9ac0d16054d0b89cba3101bf53608eeac3e3e8156a2747aedea72668fe9ce0a6bfc8e2c4068b539ac9b19de7ca5dedc2fa380aedfa8b6cd484d2d0a416dcbb7eeeea86636f4d860a5f6ad061a8b018fc430da27df549679a8a0c1d268182d49c1f03e24bad91990558b6e33a2cd9fd26ea8293581d447e97a2c82fd6dc2a4c49a183e51f5b82f9b2fbfc67458989a13aa8f5d95bea13db365ccfd09b640bca252090c34a96ceabd47eb314e040186af71f9682e3b40c2a9c1a1f0284b45cca774c9781d912f3ed3bf5c16dc32d8d17ba16ea94f182cf77384dab7dc5c130a12fe80a1b447edd8603a2c5a17df7f5aa6618eae539366b03905b784d5207c0c0b442dfb9cd5a193f764418b2a467aa0186931f1aa449320ae6c2ea909487535a5b48efd1facfbcad16beedbb6f24c2db6c255a38a06ab9cd16d3)
(pk 9 28 0x5883ead16c67265870ec290d5a0a1713a3cb786f12cd3d52630e4a33fd343987dbe0741f414e9ead3094ad338b0cc1b764a576ada72edcc01add901a330bb654e0a041f0968c257305eb40fe584e03ba12a9cd0e9d2d337f3f790c94b944a174585e0682e94926fdad13806a4cc017f2c300ddb5229658ec5b2521a9a25208505d37c6bcb24fee0684c20937bf0ca47f40266830bc7dc2fa737163cad2c985f462648bd1ec752912c7ea2cde49a9113a9e0bc5ccd520e47006b429054a425e64d9ad461bc8ea77e90e0ad31c599b4c1b0cc3674e60ae6b4b3d9036ecd925e01ef93f0c151efd25e2e790be1a0afd0083f9837f291c1bc9cad0340dfa2c54e06eac8e9a3f09c9ea4486a74191d35b790413f51fdd82909756791f9749f1989de60a42937f51e4741f69a64df1268bdb23354bf466c26839d28cd379b569d2eb9927a5e0a46f3ee2efd29dcc588cc1f4d418870bcb424ea40ac38fd27a8c170713929ea5a768e60f5a39852dbc1f3a28dcfee0a51e1794628d39ad7d571f974360f814b0618f50fdbcc383d3602f25ac67f818d60fb766f90c17b562612b6f050fc4c932dedd05e5895a32277d4cdb20417548caed55d2923a3d67defad5))))
(br 181
(br 116
(pk 8 27 0x3b008907416258241d05bb8a9ab8977dbc020f0ce70e865252e9cc28144d8144c3059dcb10aba2d879ce6499acafd514f3327dab052d032144ba31dd14620112aa44b19828ce17a21746113ce6de04e62d45f25062faae8b22d3832892f953ca77538b4e68f1289c53b0811b4fc2fe1c33b605b4c1981c7e8f5382d7dcea3188cd8b1398da699743c7730eb70cb37b94d3732a71b5f701c0a2dfc610142d2f16ddf3c80ac9bb8330232cde8f2de369a68b7dc340229e17023322d97619d0ecf424c08b4feb36652a737895f7479524e4799b94d345915f42504e047eef83e69a3df43bd8c07197aa2daa0bcb048c216ef936f55397d1630c31283cfe7303f6db3)
(pk 9 36 0x47ff46ac4833d5cc27eb285bfd0c146574c32cded8a3c4e50ead4e5e739f6e978f71ddce9f2ec49e727cbad905251af6d4e6db67aa73b4c34f9c1c45aeeb72d3a3b81d9ddfc1e0e09cb6a99ab5ab47d4433d9018690d4883546db3fab53f56f27d52b30b31b30d41bd4bb96fd399241ea59dc06a77d05f35cffd6998be6b90d2ce9155c59ab6a4d72c268718bcbb770ccfc13ab21818b37a938b39be4da9c081a1e4d90909967337f8cd83fae5f4f51bd657ac08c5e6c68abb4e8af06b4ce65d10df40d1bc5b479741d23a8d3a699140cad7aa640d4d8ed27ddf47a52d89c6b63188103b649923aed4429b21334ce63127cba03e77e85fdd49e336b295e316adeb2e9cd45769d26c931624c80e966de2c5ea0a4d9a6fe0febe069c7a9327f7d52cfc69ed92f5147d9638a472ddf716d4f5d93ea58588eb6f5401dd514e97c8f8181ef87a589576a440d437d0346f00797868ecc4e732ebf576e71f9f51427d55945fa70085772d))
(pk 8 24 0x1f4136030a4fed41aa7499f765a2fbcef0f01e181b4b2a42cc21b02f3821d1b8bc15f49466ad4931f5525a54ff86632db0828d0f093f8ed966b03beb6a4919b82a90cab10d0ec4b739add37ebfc66c931f97cff4b17c5a9f020121fdc92da81a66db09d9008365ae724cd336bb2f5074760b27d06a5925b6e624c0d518eb19dfe9beef05d486753c37b096d035b20374c168324bfc37b626cf1d04afa9be33953b20b0a7ea9ee9c310c29a96bdd39486cea6b119686fa821291d1ee367c11b3ad49f5985a057fb9c1ba36c92506e686123377)))))
(br 124
(br 105
(br 133
(pk 6 16 0x7f44e377ddc623f52e916165cc55da3e273cbf50ddb5241728ad7fbf7d44e9f01cce0faaedd)
(br 121
(pk 8 31 0x17fd41ebadeb05e0fac918cb6a9e16a0a1376897be4938fa647ccebb0e0eea75b194aed4f3e8b51f2a4922d07dd32fd692f27ecf0c620deb54f77e2c2545b67343ba511687354a0f0154bb5df7dc8d06db320cec1f51916620727106267d66b5e136d5fe3b2bc159697805f5334dc121f2ae1eb391f07c261257bee0f33a9e4f9b30b2952e820edf75d80f499d7d0ef8dd31b4830b00a08929b4671b664dd88769b1f268dbfd961dd2935c506cb8b7f3be4da919cd9a950ca7c7cf59ddb)
(pk 9 40 0x242d548584d0f96e608526e432580a3b7ea5c3dc1e199a9796c9a52e2e3fce02f9d168a4b897cc872f38ce2716a5c1e379a0acb2f85249897c4718b7dd4b1c62e6926e30cc79349a374616d169f6e84b020ff9d1f1dff976377d268499fa3f16d9824c583df4a9370598a9912e588b7623d86c1791504128f932977dcbe0ad8a69b3038ec173a7ed29ce8fb62978b12f8ef6c252dc762584cba3117eb46d19c92cb9a743905edbce1b7627e34f68b18c9a9f25f4b17e8dcc86f3a03334f7ce4fb6fb0ea3664c43a2df70a5b14eb2c7fc407ff366499f4c55107d4adb6efaa0c1da942817fc5888c1ea2b287671aca160f70707bbb46316a250ce650d9fe1b07cb4fd312a5ecb3d19a02c7615458a3d497a2d8aeb1fa2c15bb355ab949f02d4b5ea37fa4906ab952791698a95d37e8911f1dcd4188c2645510c8491fa920c2c3b7d3439c62c7ed2865df3198a0c7347e8b317fc02822492d68fd1da2c1624db45aa7fddf07ed4e529e4583b9312a8dc152283013eaa5ce45f1953df0ca9669042f7f)))
(br 133
(pk 6 12 0x1340abc0dee472a49ce34f8d7fa13334ce27c6e19fae61f57735c6fb9ccaf56c58144c2549)
(br 121
(br 119
(pk 4 7 0x1c54a54ce924af7ac8e39)
(br 93
(pk 6 27 0x45b8c0e5adb0784aae05db8cea92342d0b7c9fc7d1b26aa424949b3ad89f3d227ce494b6626ee9271f15aa25a04874a43efa9649)
(br 108
(pk 8 29 0x1520b6e85a91df747cb7926e983d0c063b659ebc659dfca1c8e84f5a8fa2c877613d2921fddf457bc863b3256a0e2bfb48fa388fc6e997360e86f74d1e1ee2703f7c160192e0e264eb47c31ac657a89fcefa1f1d487635d4cbc4bdbb1f16cdb1ee47c056f4ea3a2184fdf3fac97d3bf52e982c06716688b7d2dee323e8e9267fb2871e7baec4e869738e8806620b59334fe3fce90dac294f90dd324d670183dfe38ae318a096491c9b7a83a578c4069d057690c1cad8b1e63ea37f935fd65d8816db47c0fd276b8c0e02e89e6a40b9702d9c0aaf00d3a4e49ba6724591f351f268174dea03009c89bc5af9d095058e82c6c53e689dbab289fef8e5da4d3ba5)
(pk 9 31 0x1b38dc44d9b9c6d986c3dc6ce2ce663c3ac08d98c91d9a24f4a5f437b5948d952f059160a3b71a08140b9a0e358280ff8dda9a3863106c479ab2bee434db6334365b54f2393e4d8bef8ab91e1abc9b764d45bcdb1b3976d99166acaf72631b1d4a4f2fa5d8385e1830f6c419621b389b97cafe32a5c6549ac0be58e82c7cf559ca947f568b3ac25492082706e685ab628fa89476e19524aed9d1c4066b82e3366d884f208eb051263e010dced2c717ad5c364726c7c2c0f1d9244a5f4ebf80dd3d9ee476c415e638b0d2977cd99040ef92bc7d1b9b3e267970dd6b07719fd451fe91c72e058eb74d676e8380ce44d1d83e367167040934da97acaa3037dadb64126839c7a618c4e085a5d4b4e8171f1253c17ebc0bc324ca5e26c3e434134398a792699b79bb462d596f510947c765f1d603f4daf0755a49a5))))
(pk 9 41 0x679a16efbd8732eded291298add79816241fa972b5e16aa37fac922daf3d8eb1a64c593345a968a90b4685bf21449f52d88940e45ceb7545fe0f01358da4d8ed240a0b6dd049bea268513bbf4b74c05ffdaa9454cbb82dd59546e56bd5a62927f40aefa9605a919d7bb82ff6bc2da55174c25fa495f1ec0b0a1792e2de97f01c07a2dd0db2d2781625cd03b9d46bb47b6cd6148fc2a7493016c5ab00be907ea792d0474c5442dab264fa260987451bd8378992873b6d4fe3012dd7976320096896e71faec0ef504f5d1c5705040586c8e77f8e8d69df05db9873ea7406671c10b38d0625ef809ad1e1902be85e2701c2d549067e16022712cb85b4ae9817fa3f81d37c2edeffab3ba619728947bf50748a036de96029fd27a5e1b011c54d7055add51250fc048e1b49ee3a9479adb10281a944efd4900c6dc06f64185a5215eb74c8ed8a944efdda9c82d05edd129149d39cc11fbeebb2085816178503bea05d2c416efe9fb4a0642899cb6dd31da2cbea3093743))))
(br 119
(br 157
(pk 9 33 0xf317050fef3132ce8e02497ddeb0aa79fe714f9a277c9ca1d5a865db89203d3df729f2fe092ba6a51ce14c6ba6ed35af724ea815fa17828f047e048e4acf77c84d27a9575290ee3f0fbe89b610db8c94fe76c583a01fba52ac5d3239da4951b59141b71d101f7ac04064ad727923d6926a561cba2e13bb41dc6f6c84c9414083a49b0e477ed4816aeddef7293e30bf416b31671e00deb10524f59fd1b943b94605c657b55960fb75eb257f28c7e8d2a63c0b0b531009fc82d5174fe88255184f20a9525572360c4112a2b6c3bb5446d482dce59d677b93e3178fe039f73fe7515282d872cc3fa90cdcea488d3b82d4497eaaa49f18bc3e2a54737b6cbcd84caf61cb33c9dc9f11a2e5efca317bdb42f0c2ee0df523bf7d96db7291d2cc09df2482f6aae96724c7804ff51bba2c8a51e5966db4781850924a24acc26f5ec91e02036a9044a493146dec030d)
(br 173
(pk 6 13 0x4bfd161f7dcb3e97287f39ce8388a367f8dbb251a7c7f5bc7fe33b9df2f04bde4118b55b793e3681c87c42f)
(pk 9 40 0x29617055ee0b5141bf836ac48ee99146305e7f0d12608db0da76a924608daa371013689697b7446e20bd526cd1e2d984612509746e300bb82c6c0dd3ade52867ee28c6c3e04e960c3f6dca561dfc7f0faa5ca0bc4b324020fc76137f43118960751d2c7c770e851ce9b5c596b293ac1f5883120dd3ed827c6df771a554835eb11ba6d88b661728edb604dfc3b498305f570329d71b2c76771634a59d821306f6c9d8305e5686aa44a56aa4179dc3204a70fff83b7f059dd1e410383514130957bb6cb7865c9b8c8adbc6d5394baa54d5dfdca0bc6640d992f585028261b166603624d3d282d5253c7ca75bd5707b8894cdc6457ddeb459cc8ef326d060a6201c04731ba3528257f45ffab105e86477afbc33de9de66bc48346deb54895c516fb89d091b26c09141764036a82db2fd6d9841e4fa19060436d608b7c81ca33fef5383c824a38f7d3d3a49beedb4180e22c2ba6eed7b6d06d6ab82755ba36bf9442e6118bee179df0d27cdb716ec352975b3d24bc0dd28c4926dce93e477e8fe1b940b7e95e497f5983b82545499d2cc16027fa0aae1b3ff6eefb948efed97adb64d82f7b)))
(br 159
(br 121
(pk 9 29 0x86b325cc24ba9ca71b7d36c7ba6f91e826d838822da302c06633a2ceb5b72754e6101d10fe8f9d6d8ff0677b0b624f81c4b020b8a902e20b0746e25915df3a538d9980e7d0bcee02e4a4f82d1efb8b5ad76d587c0c93b565abb77971881faba3c3645366cdedb9ae5b7a7717d0ef19bb8b5ab6db880a3c0e4e1b6c674d8cd99b46ac95365128968182c2dd5356b30937d1d80d1ee64ef9b4d982daacde330bca23304b7dc9e5c0bcda77a6cef030983addea41619ea8f23bbe96966adc392eb3b565f5684c4ad505e173388e3bdf4ee4a25df49db71dccc776dc6737ca779264d981c33ad3bf522bc7d97338269b0b426060666707522ad0de4f85837ea9aab3ed01c670b5e557e987d4b92e129383a8c33d6ede19f547d4facedb946a72642ed8a3dabab01d76771298d519760755c7d7771dbc732fa0403b67d30bc492399ee1b15f570999dab6c54662f1f4339b9257ca9933e6c6f712d037dedb018365b3a05e6df469795e4916ace67bbc6817afbd6ad33873402f376b47c834eacc6b7f5180f981295eeed5b62bb4ea3c5df747c6d22a8c7d47dfc9207e9)
(br 79
(pk 6 24 0x11fe71fe752eab82f6e90c6cf63d966dd39a1a5cd6a9162258daf573a4947d60ea750dce360755cb32eb7417982fb9ac7d367465f27ba5cddc7bd0645)
(br 84
(pk 6 24 0x3d9f40e0c85e2716b82253d6ddfd1fcce3fd2ce7d5435f366493d6f6a71322d05e362fbecd23e1dcddb330ded7966e9)
(br 151
(pk 7 28 0x5a3f894e6322a30bd16aa9cfe36b935923392458b2344be517f03ac905fb5f3673346e4c49d54e8ef4e5d250b417eac5f26f1467f27c742f968594f3f858f3cbcd0954612bfacfbc09bf8dce60fd5c974f915b6dd)
(pk 9 31 0x3f80843d516af812d97552486671dbaac50b44a37341ba705942e8631b3d7dfb668b49f6b95f0f3369d535a268dbe95a2d19c360f95e1700d384e8861f5095dc93209ce0ebadaf05aaed556bd8670bcccb3358bb3eface72d6ac6d479b309c1cbadd0fa743e8da41479b30387ccce75997cddaf24896e2fb9fc26dc47f0259bd616bd9750e75ce7ad496f12d2fa30db5705e0dcb9ac628dd49335d628a4c9e19d9449b38c4a91300e92f6095f41ba4f6e8cdb713be6d3b64892332c46d0f37b789ec32e9ce43496a9665d13d07eae7a8b31dc9d452565970fcfa5a51946922396b6297d582f2882e3664e669d2cc9b0cf547fac47f252966c5fc625db286e138f7a31fca2665a0cf442f14b33398cd8dc5b7151be84f5aa26f19db14e82cda53c0c519986727a0386be6b900bb41d2cc92d586f30b628f87ba740e1ba335cbfaae19cf7ba18494e727aca790fcb46da79bde0cc5aab9b33e82f6ac6d9a02d7a8cd6ad712ce0c0d83b07dfe691f3733432389c17966e7db)))))
(br 99
(br 179
(pk 9 42 0x15a244a052c9e319f9cfd8f824be07ed2e816a165ca305ff336c826891c33a724bcc4e7eacc0fd2a749a616c9ebe30d8521bdea6ccea9c33a52fbcc1b4920836a579cba8967aae91ea4a1ee8f4e96f2f8cc9240bfee36b2c04370f771e1c6efba5eaba2d1e27016582c66cbee217bd4f5a497437369460f3617b5c8fb4e0b0f724974cce30f719d1e476addaff4e97c9236d620ce9c8c3712c9e0c2142f198df9c1bfad4602492ea75de68e90bc522cdf7014104ac2a3548fbc614904eeabbee9d2cc9305c7c0bc055b4a1c5e6b387cddfe7ae9c6c49f4e372fa8cba490179bf49eb0ce9cbee97d4e85208c954fea41a21997c9b47643374839d32fde2f8360be686f528289d448ea706e75e6e92d0264c2f053fcc4b0f86f6f368f374c9528d88fd61bd1bfc038571b2cc2b2f391abdcba4d4928e7425eca77f8140f8b1a7519746e0da4a7b2ea4f171adf499a0727c1b51accef3d81eb4ef74fab94495f2cfe63bc3e9a61187ee77b6fc63b0127f9ca39d094b8b44ca2e91bb949f6a966bdcbef30a482070250a25bee5d01efe71684b594fb6830f50735aecdde65d7dc3361418b62cf6cf56c810978c76cd72891675277cf)
(br 184
(br 133
(pk 5 14 0x2966dbaae09dd1abd5a44db77096b124c821738df437d91172e0e4b81)
(br 121
(pk 8 31 0x277dd5253dda272a7567779b3dc08cf70a1b0982637ab17fbcd3a02f6ed87d50e1bcdf45937e6bee0bdd71b37852f57c91a035dbfde7ccd3c1bc9aa7b560516bb05139941b81b28d0ed595ef30f7e99ea38c6f54cd472d19cdd05d50d66adf4715c63b3b9340a8c06db2d7046705aa43e7aa74d68271bee9ad5b3dc5d57036fa12cd59823aed09acaf36dd69dd764d97512da50dc6b2d4b8ecc20b144dc0b2d6dcd248178cdd9d0b68c1db70d62c4266091d58acedb85cdd57018dbd38ce375d86f67094da4b9380e6bcdbaa5ef02e364bcd09e949bb12968c250a9d55cccdd52b5443bbc66abb823381db70b89d5a59ec81f7dd4612a5e9)
(pk 8 36 0xa971aaedd12cc11384c932087c9b6c9ed5884b446c1b1bdaafb8ef250a5f28c92dd6b919c0bce1b09b64ad3e9eb59462ab89c25dbb7425fd137abef3549e9dfb26e5d2bce738e8c1754856c84a263ed11de4b650f702ea8fbcaf6008cdc6076a975ca778da31798b56dd2556d3833a313d49ea72bdcad55f9a0179db3dfe602958a3facbe272d2b45af3518297c4f4a778cc4e2302a49b3ced7936f3973b5fa0dea91ad5a9545e6d8b5e4d88c267b123d78d4627a4694896d2f11b37c73928b63dc611484f41ce48de8904ee49aaea505bee97e94194e74f3ff9deff74a9d073a0b94f3664953bfc14ef9a4d5d6e92bf5b2129772b5eb301f252f8281814ec1ba954e6697512cdd20705db28a8dd2bb418edfef3058529d209d3cee56bc245adb6b)))
(br 133
(pk 3 4 0x1dbeb291849db197)
(br 173
(pk 5 16 0x3d4147625e330ff88727ccc8205e0f905365984de61d904dad96bdb61b)
(br 108
(pk 8 28 0x14e770ded7a951e4db562709bcca576d28edba37517fede0d95e4751e83d58289f5f35652afedbbe4d7dd7649eff6d88d06a37a8286fa7f18da3b694d0e8301aed96a7d8826a7f6d710132fa7df4eee98a7cba5efbba6b9ba5549dfad6af643756a094a4e364b17f8dae9a0cbe3b05208a4a77ff994ef9b06cdeca1a0befb35524da9d37d2912b632ecc8221db16d8533a568385886dab710a41286c9305e5f4d7d376bd46d880c1b776db589f7b)
(pk 9 33 0x1b7a74be0bd4a0a511bd29096b5576ef780a4a9da912574af418ec0bc4a317b8dec2ff789817561282f273be5ca3055984cd2ec2956a520a5760bfdd5a4dbe83614a953abb1bce4838ec7d6b09376d97636aa537c3271ff9a1d1e1bd46cb4bcee834a4c26b0645dd22978655aaa4d0e4a13c244259be7dde35d324c1bcb2617bb9aba54a66976e310ee99268f2def66979dc37a5283309ac52d889a2e972f848cddf05e7dc283717e306eca358de1990e53c2e9302f7a84886f24d841719492dd7ad5326ab97cd64984fe64a91365c24260bd6767a61250e2d95fe1bcb69d60ba6ca5b11af88f56bf352be9ab56a10f533a1d95a617d095df1bc242505e6612d9497f306417935f437ffb2c7d4d5bc3ecda3399308533a5df4dc4ada5070d1c6ef92a0b640dbcddf414ce936949a763ec1b649a932edd3644aa96eacc33ff099c677e689ca5718916add309e1794a5d9ba08fa59a746ea9a30d36ded3e26934a90a1b2def5ba6b2bcd290bc43836290533a0bec8681b4629e1789096b42cc52d956d28a50bf56413dd622a44bdab51dbcbb376cb62b3952be03f4cbb3443a94b3ef6bc379706e15adb68306cbf5a4a44fe9c60bd4a270984966f3e5))))))
(br 174
(br 94
(br 117
(pk 8 26 0x163faa712a75b345f36ab98437332e84a9d24c674e7fa9c3668faff01b74c5249bb4e821bb67cc331bd2806fde685249a95fa3781a4b9b9369557716e9742f1ebb7a9cec5e538dc941ca7510689df5b74ba3f9aa52d6bc12a9c6daf65aa466dd2eb894e7f4651a74770d6b012c9ee4868de692631bf4bb30de8c17866baa57adb206cbbcc7ed7b8af8d5cd29cfc2946ab9ac1f7982f38be53d16e87ed7927d167b936a5ae8dca22d0d3f48f399674fb224f5604df54e9d0363dc929d840c177ad2437a91dc1784c06152e7208c7d391475c934ce7417a4f67bd39ace6e2a96e82a5d4a137f)
(pk 8 26 0x25c5a03390da8c240fac3bfdddea25394ea3e21df74a4b6ce0972e1b66985677f969fea99a25a8ddc9b4a16a96be4bbbe823e9dc4f0725a153a4d8f934484a9d308dd351f033e48f9dd069a6113f29030955ea90509eabb56ef898689afa0720a3e06bf83e2696d12ea8cc50925d6712848285edb295dc2d03739d86ebb4e84a681a1787206ef94bf70dc727f090cbee9d25315292ef4c52d351f30aced5aaeef93e15af705d32f894af0dfe872b309e9dd2406f7f659e2bc821ba6b3e0c973b05f1729f65cbd5c0dac60687cf9b07f64973f2ea8998bb0d93b340e8f91f0e66837dfcfff30d2482b6cbad955c133f7e98544b3a7))
(pk 9 34 0x4977d48b7d453c7e61f51caf9f1ae2f1627aff95e19ae89beb2e0f8726e6b09b6422f2d0c8db6c0bafb3473dedd6d8b49417cf0375f6c92e2d56352b384b252095e13f50d0b429fa2419cd1286c14ff4b06c33a30b5deef958824b75c974a55f3bc2da5fd0de199b7dd9295b652eea41bde4948b428ad7d7b017bcef7b1995b6541b08ef490541b64af3d84ffcd17c4bb62e9c9b3935ec9f0945cff5f0b7bd851ef6456f27a611a160c7bdb3644aa92dabdc347b068984aa9051d619579e60adb2e8965cef12fe9c8efa906a8c439ec82137bf6f1725a14bfdaf8f9e625cf771fc67a4d6f28720f8b16de4947c26a5828fa6e1f5fa5ad898466669351f833bdac39f32bc615d02bd81a242ddb5940c0d0482b647ef54e97c8d39974064d74cdd652d2486f4b1f4ee496b7fb942dfd05b4a6676704c27312c26992a37c80c9d7cbebcc175eee4df2724d8f93a6fdedd2524cb6bd6db0ca9f4a4fd121cebccf7579e414f619f7d58867ca3decd39e620c5c714e67afbe72370e7d4a905cb414821a4b9d6069d85a063b8075241192a45a4fafba6562ad494774d4b837827047f7ba7093bccc2f))
(pk 9 34 0x4b3452d2e9d9a1720b2c7607e7331de89ce12364bb586df31e7aa62bfc8e0bb205db7492e7f2bd160dfa5b6e142eb2aae2359c1d51ac965b9c36db74dea5f12b64c2723942e6b704365f11bbe93ce4177f1d84b9cc22555c2f02f77c675216d0aa58989afe1c81d1f3f8cd3aed2e96d38fdd52bdd2a577c26ad5454e93cee7d548940e1735b64722526639538d97524127347b8242e78abeab3d2e6a85598fee24df57f9665d6c8ef64ca5411b22e59d394bd30cc28339a77f64822086e89ac450a4d60a8c46cb3f91694f111d59fe89bc584fd3f966cb53914c2237aa8dc41cd94d4b9279c5966b885e26bfa88de2fbccc523a3e1bcb3056cd48720dcd659fbcef3359fc714c6b8966a90dfaa2dee235783349a2663b52e9917df1c81c248ce2c5ca7bb8b30bbbe370d91c82613984e9c940e535dca1c28cd2e1b09894335f2691c279260b4f296ca3ba6f4c8b3b8b927d3877a50b8c6ef85e3b82d6a6a91f894a52a9eb1b0e0e28a6d3c260a1753c7dcea92def))))))))
(br 108
(pk 0 0 0x0)
(br 111
(pk 0 0 0x0)
(br 123
(pk 0 0 0x0)
(br 116
(pk 0 0 0x0)
(br 171
(pk 0 0 0x0)
(br 155
(pk 0 0 0x0)
(br 127
(pk 0 0 0x0)
(br 115
(pk 0 0 0x0)
(br 167
(pk 0 0 0x0)
(br 183
(pk 0 0 0x0)
(br 121
(pk 0 0 0x0)
(br 125
(pk 5 24 0x3f97134bbb9f52bb95c90b91457b57ddea5d09079b3cf78a1e86c7215bf82dde33)
(br 153
(pk 9 55 0x3f6dec8c4b2ede9138b16a9b58b3a5763384c0e8b0bace6989f75c91843dc10af5ef32bdb7119b35a25976bea977e781653f6ccd6acb3510b8d492608293dc622b91a836441e6be91d635ac959b359db6e0b6ed556bbf3de64512cbe131cfa99eef1ca08146f507c9eebb47cd35621e6f65ba2644c8d05394d41e172c88fa5b72b3679e8b20ab48a25bccbed56dff87486a6c8afea137052f77b6e8b86232cb6a41568297c8aef8979ebafd63a94161b01013e7aeb6adb34daf7285caf2cc9f2ca8b746a0fa136af7b6f9e6b398dabd544d64fa691c839e69b5462e0f199eb2628f5cf18b75f2d50adb33c566a0ff3e6f8f51fe7b546a590f1c1cf578970db23956a2dfa0b63f483576ac756f1f4a2c04d986c17524a0e93f6d61904e9076dde62597643da896db4bcb3dead3679e01fffcf6dc4b20b1c16d522bce89deaf057d2259055ac76ab9239059b3dd2f9b86daec0b47a506d7b92237a83d52e0b946d577d20f03905cae49b9fabe74abca24b2efbc3602c7cf3bfcc354517cc5ba5dbf07e37ef568c4d982cb266e729bec227f)
(br 157
(pk 0 0 0x0)
(br 133
(br 151
(br 117
(pk 9 32 0xe372dc116122b6c129ff1824960b3837c0e8b1186fb95e272288c8d2fd5c576bc267e89e5c113ec79ac7fad549e63105756815ddf864ac231bf487e2a7497b9b6c2737033f77f2a43e0ae972688a6e4a9d03dfc97270390ea4dab9a916d92e1388f8bc112e15d3ab25b6317ed44ff243131705759d5ad507bf5d36dcfa0f9cde67989c73496a9dd2e15c971d044f595c1f11896458dcfc87fadb6bd521317dfda60982211ceb116beff18caf1b95c8b82e4e5dfeac96bc61ab886dbb822b89549fd3b35e2b6c5fdabe4927e8471dbf00f1fb08b9dc9303bf46e4d9adb60bfdc46f152b8967f22b1d3990d35b631119cc495e1334d7ed79581705dfa227718cd7dd5aa97c823b52fc3e7f6a8adafbdc3ac456aed5eac747f5f2bc2b86e572184616088bd57586ee6fd54c317efe9a86fbff88aff6b1876c3f137c8509c27860f849244a431f40e2b17110fddc2b0a135d2fc3f8623c16ace6372191af14453f9725dac260a7fdf76c415e3c259d3c5db21f18b79382bc5837ca411e98704679749a6fbee8f71ab556bb5ab45896b127754038ff0f614a426ede084a97579e75a12b9b6ddc631dc6186f14c40ffd0ba7e563930d7e140fd79fc0b52b3)
(br 113
(pk 6 26 0xfd84c54eb8c6d78a0f95e597387e9751a75cef14cc982bb19b1665e675fa8d457239b8695dfac75c156915b2d505)
(br 122
(pk 4 13 0x2aedb128b248eb056cb5e93c5b79b94af)
(br 159
(pk 6 21 0x3186131ff44ebb2826c53f78a26792db1884af92efac31775edb95905aa6d57c5da910dba5624462595e7f)
(br 201
(pk 4 7 0x57b59b8576bdba5d3552fc67f)
(br 124
(pk 6 30 0x3fdea6ef15ceb2c32ea5d676dcac4e253d4d487528b13feb0cb77fa8c5b47aed1673158eb72974290c81d2f6c4bed7aae25965b57cbc573ed8b741)
(pk 9 30 0x51bf7297516f52081c29144a29f1592e9a333fe4df5b955aaaf0dd345acc2cefc9c73b09f4ffe0fe83f4ffdcbedbaa473cbdd82081cb30e5d3ae72eb6e772cc29cfaf382382b3971883f45b08c65f0cb63b22cc296e37127c67707eb37c928f15c60a25dfabce0c7c591325c27cd4b318c3098dcee6b2e896a4e39a523f71af976ce31b6309d67e130bb6e6b2b7f964dbf15e65f3d4c4460992cfee67386b0c48af1ba72651726569f79ef369a3531abadf2fbba7beb8615eaddf6155d649c15d26b22fb88c1f593fe13dd30ad255a9abd78434f95efb95856dcbe8b2689b0e5d16dbbef76122b88fafc637293ee35927716cd7ce1670c7fb3aa0d424894dd35e08c449850620a497fbee9f3ac61b3cb814a4783fa1eb599823197f9865f80b7e7ffd3e896a41f06fb6e6219aea8fda7f29f25f8d4e6a27d0af0daa0f907641b9a9cc154482e372afd2ed79f42bb74fe0f8936d462dddc6641f16215d1f219f6ec37fb9b6c136e57057e4887b625305c93ea0c1f478574d9b7ca13e9786cde5cdd1728fafbbfcfdad8eb6e57b5)))))))
(br 95
(pk 7 37 0x2f9363f3ecd3e852bb1183eab984a6f32cd443785727c3333be433131395afd2cfec6247771df6e038b925b50f2ae4a06f7776ae6d2934c66bb2385d45ab6e93ed7be5ca358612abcdd11053662b1ded3705f6f9976cbc5)
(br 161
(pk 9 33 0x25ff482d901089265f78ad881d8e7e8361b86c922d83cd312d496fb50131f5e95c4663fc97c320043d7d040f458380483b106f1f7245b6c417c72dc0e1b459669bfe47c138bb920bdde39325bbe4369d167377fc59fa0e1924a9e9a412cdb1972a5f6026dc94b3f14078903d462d964e6db915e289633bf57edd13afa5cb3158288f79de24c0eef976e97c4c3fea7bcff3fc6d042295dcbc60930a77ff96602411ac7d2916de28046a948b6be2f899dfb13ff92d927dcbaa26878094d448d089debe07ff8adb2598d49f053bc8293c9f6c8945b038adaf09c09aaa96cba7fe079a967b511a0c7eee4d0f47db7c4e41638b12383efd119140f17ef315baf95141bfde2b6ed78a95ffb72b54b31a8ac15b3ea78a06ea4c72556a5bc1b7d35526f90fc448fb52bdca3576af17edaf15966dbb65349f09bfdb3)
(pk 8 31 0x6d97db6867ef7a0d3ad7a684c4f49a66a7b6ef5770d5776d76d4c4dcd0aef367bf7be48aa20ebec66c6a9d1988952fa1e0a05e3288d965ce7780eef47c245fdb8bf3a7d17fcc5f470a903de736dc5b24c6a4fed40ff926c309c6cef24d6716c9f03b6e3339ed81eb33bc4ddd767e3bc6d51bfadd07c8a7d12d9bc3cb2f50ae0ae30d8cd4422af0e7fea2f51a735b66ebf3662b3ee219ddf6ec0e2590f6cd9852fb0731b2cb6e181f6a7df8c37e70136b8e36dde3723506258d535dffc437dc6327c4a47569dd4669147eb2614805f4d625b1de6fb7cfa81fbe9b303b9e197e26c719985fef92bde612fbfd2fcb8fddb1fa2bcdf6cda9fb765c9b2f005dea4ff7d72439b6a3530c37fdd85cd9b9473133d44cf24cc7745798e64b6bd5a0a5f6a84ecbc5))))
(pk 0 0 0x0)))))))))))))))))),
(br 137
(br 169
(br 117
(br 171
(pk 4 12 0x1d20fa95067312d3a237d809554637)
(br 107
(pk 3 2 0x79e37be9)
(pk 9 30 0x39df30c9b11954bace7135544e25866224eda45af6cafc14fac20cca2586e98afcc8632fdf042b158928ac4bd6f3096b519b36ff618ddfcf11065bc4b6c4fa49bfc0e8f862716b65f74a3e5162d4a552f5a0cb7bef89b892e9294adf6d7862a54d6cb5e2d7daa6ed6738f9a88635ab1d5eeab9546e5723f2184a2abe42b98b86e9aaefb13263b6fcd826ce63b1be73e23701ffcfba551d709c2ba95f6758122bb145d60b5f9e2f230f1b54338f9095d89bc67768c76e1773f1e23152bcdb7b641d55c83235182db70ad8ae320c16e3ac66beb90c44af77dc304bc80bf99f9362337389b713fe7d9f5ae5fe791baeba902b3ff5bfdf7440b0caeed5bfc73a520bb4f2dbdc67acdd7ba8d65314960baec54f9f18ac33d111f4bd85efdf0ad7633aa5ae13facb273b9af73cb5e37832efa609cfb0cf3f66b83856791b96733bdf1515198ae30218849cf45fad79244efe05ac37f81daa02e98c20739a6fa95eb04673e2fb26df4fbff6ded5bd8f61630876dd77b373590f8c5da2cd6dbc6222fe6c9b231bf17182d4b5a9f6c55135c25fc118fce6ff1b857d735b8cfe0b0bb6552a2bf1890fcdfa0d13924cd826f7176f6dbc16026b7f9ccc571cddd)))
(br 173
(pk 9 30 0x1d246736a9dc76e48b69d7080846c23deb896d8aed4ad7bfcd602731f914f31e0828ac67387f4a7eb8eb1af297d63cf5ef5b561d20c2a6956194bfec74b3e51d8737caecd6c2072aa6bfc0b0c67a929e4a398ecb44aae548ceed8627effd6175e872aaae3ad650dc290cbb313c8dc17cc477fc765d80e15dc28f7f8ef946eb2aaef919fa604ac956680eb31682b929ca1889bdedafff3d77be21666de86f63364f71994de95282daf7ff1824d75293e070ae7318ca7cdf3c90fb415d3c557025ab7eaa5ae0ae9e259f289d670b98a3b5fb55242513b76bddc5e496b89246e919b21c596625188dce7c434234312bcc1affa20adec154ad77984b86737f8344c3e5d3b73d71e599b7bb38cb31598dec92533f09bc6f328acdf709e3cd6bd2149ac1602ff39a94b2bf970523736fe64f719b0744a15db7b624da0d4a3d9184896ff11bc65177012a5544efe52867dbc4e4f76bb3ddfa9aed35aae172482409660afe6a6f19b057975f8ec6e7f711f95)
(br 180
(br 93
(pk 8 25 0xac4624eec72e33b8d72ca562d88c165eefe7298c2be33ec95ed0cb6be4fc513f1ca18360c55ff0152b98ccaa5ba319260a12166472e339ff829a508c087f1e7d8ae0df38fd98332737b7b6bb8317bbf38df67b6dfa749352895b23df980a8b15f2728694cdc118587e2b8470c3b8308cc47c9582dcc3f0ae6e7d017f8e6008a48df659799f6c172b8c2bd285662bcd3ae3189cd397e2506b65f68615f2c7b1f80b2dba54b2944ce4905288b848c6fd3f8b552bf97)
(br 171
(pk 5 15 0xb52a5a7234b231b7506e48dc15fa45a1c857529fdf60227bca2a53)
(br 67
(pk 9 32 0x15bed344a5e6c9d8b2ca957b95619e45b1b8918d6531da9036afc4f97cdf17b74e99f7ca32ac90ae9a02aba19543defc2d41ba69a25159d9fc722a9f85dc619c1424726c5fd4a72959524a0747dcffefcd34a579c1876590fdfffc6bbe5651f6a7ed3a2d19c621717143189116aa5df0b7a7ca3948c2c33829f752ad5b23b3cdff13ce5c32aa462f37f828e5a96dd5a8b6efaf7fb1282e56b24e22b9f3c70ded445f9b86e4609d759211848ae0af44861a7dcec872e0fc978fa43978beba49eea551058572a6ec2e39969777e2edf4cd8317b2b1f3c416de6cfab62f2c9c449042bb8bd764c8c13f27bc309ef0d7e1722ded570a466dba3b6cba56518d45648e674bf3da74dc01bb52a750c5b970772efe1fa18ef8ca5398a68f45984fbb28b92afca66f14f12c8167e433d92b8c977f59255cf6736c894a614a5e97512cac9718dcec33f4887c4f6a22d15c3e75e1a8955f6d94b9fdd2532b23a71767bfb12a0c63094d6ea5c04e57cd2953fe373f95)
(br 54
(pk 9 31 0x1430bf16bcf93323f3a689cab336e5c43ab812b0ace4391fb08c37e2a2d3a7b5215a1928990ba88e5dabf16aa42d948a48659d130b894c25af4b857432b155f8b55235d85c6867948f7d312efe062cb686ee215db10ac2b919266b2da0258bc9711b892661bb0338b6f7764980966737486ec21860e5219fbe3921d112ade2195f19c461231995dbe47be99db47b7f4bb8cf1a160942b15c05df7db6fbb4997b5f8b552db899e528ce4b6a5201bb1ec2dc68bc43731cbfc47bdf296d71a8dbaed3feec54830b16d28bb1219f64e5fb1b852794a5354a093325db08c204b33a7b47f2a7df7ca52d0ce2e529fc2917523fa9e4a3efe43385cfc249ee4d8ab6fb6e11c5958542b7f4d016df2da792de45dd82e5ca50a78cecc433d63726c2338d2b844a4118dcc11e1ffded2e8b156bcac4c92e46c211811ec2c7f2db8e6f9167120cacecee2af765b38b042dd2a8c0ea642dcdf28899e56bdba254a552b31fca8f62f977686fd239827f151ba4e4e5e37d20cf37fbe57efba7748a8ad2e33203bc618c215e692e2b15ef8291ca9bdb745ba62d7185d267ced90e944adc5)
(br 68
(pk 6 15 0x33d935f896e28f7c24917e4dfb2095d98ac08dc5ed64aff94370337c1254e5137968243437a2252945489e2a6095c294aec563bb24dc597)
(br 41
(pk 8 35 0x5a25aedb6ea745b12b1d70be516a6f1d63b122d1caae43fb6c837885c6174a0c774e336370b6ca29f8bec6ffe432a5f81384a461a0c5b2e309f80aef62e3ff2a52ed6dd0c24e56dfedfaefb6c26f960c7c890b82bfcfdfb371e62b9284af305a522d72f182b8b33f1b8a90e5c13f60256766087f2dc5e2bf05a0c6e3f5329c12890c619ae760b1fa527be2e30fdfd648f6542b2f52731eb7db75d215decf92ad7815c8d537e3db64fc15e5c72fc8b92e7bf3057ca9add76aa54bc63f96c123ef8ba43f15decfb2a0d0acb8f6eda02c108d4c0bbdaa4b47ceb84a566b1f2561ee7d592c235993df0b3d36ff6bf07ba9e8f19c2bb8c2e3f15e501096a61cdf)
(pk 8 24 0x13645b0812769d23f66b39cb060378ff94de7e53a0c09baf92a6e8260e5c18c3250957f6538c15c8f6c54c321d227974b5c05fe391f9fc6e46fb5227db054564ba516d7264034a7045708dfc723fa708efc612d94fc626ca952f99729e5a710ae0ae460a4dd2e3971b5c16512e6fd6253e7cd653f5f8db959f545c60bfb38c5617592fcffe5517f1fc7f3705d4bd89b362e68f309adaeb62f6f36532c87ebaca6860d097fa95fa021caf6a5fb3ea2d1e0225e212b6424dc8c2397059b091f484d897f809502ef65a1fdedc4666a42508dec66454332fad7528e4e1097f1854ca702c13ecb63e4af8c3d91ee1234b79adf71fb0788aba4728df014ba94e12da760e48cdf)))))))
(br 187
(pk 9 39 0x272d9324db92e984d3cddd9045c9666b06e683edb014b0427c6833f7dce618f6f61c6aaedf40b6e530b62e48260b6c05b70f761c1f41b8b6f3994df7c88438fc82e529aa7a4cf094f2f0931faec5b015fb84a69a73a7710f761df735b6f8f3d9b8c820fa0d2f7dce6db299adbcdb6f16cfee11fc580255e27f2329c2df16de6e162c887b9c62db7a3c92b24b2734ae093dbef852f725b64109a5c991b8abc6ee38d2ba6f9f5489669d1e13436d9cdc22dec47fcb3b44cf1aec6e2d8562d9ace4eedfa149ab2e3e69cbb591b8f1761ba9918715ad2e0bf18a6b2d5811cb0d1e1b016a84dc64e53e5d28777b2ef8d4acb1efbe1078cfdb6022543a30b63b5fcc8beedb2a8b976be9660fa6a5e731b8a05174e3b36de130958acb3ee0fa69cd871580a3e5c03c2db8dca3074b339a6a5e0fb2dc2028f41299d87d45894f6731df0efb8e71ee1e2374bdb109965654bb8dc92645b518ed447ec21ade6e34a72f1bed527720afcc2543b28f1bed4661398f6054ab2834461df139)
(br 194
(br 75
(pk 8 30 0x1ca53dda2c2361272d926a45aa131978c7c6aa8ece7d21b8ac7bbb45fd9c624e3185488dcc11ddd8a471bee237eb9516731df497272a08148aca7ad517c652718b9f3677d78461ff18edf4608b7c20d0ee26f7b43491069541f399df131b0ac0ad29e9174312df7c72e1548ce686d60a5571ae747149b84d660beb8d463b022a1d86db7966de659cc27432312b869c7593629fee1a43f36c8e1866b06892a85cd512cb9df0bb8c6e3b2a84aae562ae554b82d3848344c8670b9bd99654573ec5b358c17b5d846149bb8d462acba5)
(pk 9 29 0x14e29f8d1624d350636773f1d9aca7231553dce26e1facc92710d1ed0fec5d9d9c8610f7592f69a6b2a862369b0c246fb82a8dc63b1c8dc26fb3d81185cc10e37a739a6966efa0cc56db62020d7ddfa013906e1bef2cc8b54e6b24278b32fed365c436129a2cfafb7dc94973d656135db5d37d3a2d1db8dedf77d955b7a52a73f27b98a310ad16e107462d735b6f31405b1538edcc2b861ddc29a6b4ba0d671db9955c617798ae724f63b1bb6e3106a19f7db3582e5b1ed542d85d0d0649a69f83b15dcfa486a7441f6efeca8f6551b6466e9d9ccee0a446c22d8c2bb15852c1e20ae7161e935e2618789edd2e12dad8bf53a8b0a40415caf6f0efd24df18e64d8aa2b8ac6cd7cb934f6544837708936f236a9ac04735db84d62d6ebf5c993ddc472fb852052e66b5db04665ab4ee3519ba0254179705236cba5))
(pk 8 29 0xb45bef7454d6949cbb62d7e89daf12a0d444ae5b4582bf09f5b10652b7671f49b7f902c488db2a664e13ed220a5c98297d45f11ec23f95135ede12c6502398dc3057152edca0570b70b6c4bc5d2e302cabec0413fb4360de570c7bdd1bbca5a79d58bb2c86255b7056dba57b88e18dc762614695ec0455af79b6d1625a0c4a133749cc6970657b514b8370db104e2c177e29ceca5e267a9b5da0c26fe188ef74463f29c991b3588776976e35f58705b5db706dc7cafb0297d2cdf627810fc7763f86832ec1b7d61d6418f19adaa0e8b63b4d16627a0df6db8e7626a84677c4371dcbc71ddc59cc3f9b9cc833db5fc46b863386c4b2c817ed48bbe37d8ae5812faa553))))))
(br 149
(br 131
(pk 6 23 0x860a5676c36cd1bbee474d6241b99b14e644a0cd632776c42e4fa6ff94ae55994a835181c17cd2930a2c763f7380c0ae703a2db174c9f26c6d799d4c111966130d85b2c4aef)
(br 171
(pk 5 11 0x59f6116de4db5e2b06f7a1fc90df4d62b3ba0c2baa7881c63)
(br 127
(pk 9 38 0xe617ff36707d063b2c9ff7593de749d7704824080e149b0ff37bf6dc4984eafd3b6be6c63162598ce46b2ceaaef306525af6b9ff344ae13ef548df11969f72b93ae2f4ae4d85d1be1a3227994f497ac0fca26f05028baae6b9f44b319d548cb0c9a377708b873aab852d78296ed89dd067cbe814ca3b3048d7f8343731915ab731cdaa864effecf105b376b04c0786733b9581b896282827e5467315c02e509975ecb5c1427bf213447b6d486dfe9d513f00edb21cd10e15cb70541bcc9f51aa794363f4591a163150c168df26d4631be5fee117214914263d02d31ffaeb237c5cb6f72695d35c558c233112abbcd5a9fe12490f4acb268813fef36c82a6b8aebfb0dfe4769da31d581dfa0b2f7e0a88526c47bca3383a096ac2b9cd1e4faaef9b0f4acd587aab8989d2b1b3953a53f6ce51b19dc155fe449fabdbc32eb0386de4510af35c4244ee793e76db23190e37cb23703b58b2f260a7e75c122d47aaef335a8be51424fbacdb16a3394782f30d8acdb2c86fd61386318346e0de8ec915653b4b45c860c436372292df2255e1685233bb5b76b8c5fb18bfaf9d5a5)
(br 179
(pk 5 22 0x368096f12b6c160a6b209dcfa2b234261eb9225a881d46e70dc3)
(br 195
(pk 5 21 0x779af3a7d0711a3c4a8b778086c3d05857234eee7f9514d35a8d5231)
(br 183
(pk 6 27 0x13bc443bf4297ddf5d312a0cea073b82bb15164e9986c9b38fc9cab3275fe045613518dc487ae7)
(br 155
(pk 8 34 0x5b342e867f8af0a4b33eb945a6e245c9b49b0f41f304026092c613e85dde252cf990dcc3f71d44b3083e59adc1b89833bdf7b6e4886c25b36e2c831bb6c9be13ff62709855745aca1724c5b1baa66917886e714e89f30b661771345a2412050d52ff00f99153ad64ebbddf6dc2e15d4631914265635db624b312afcc22b3b85dea3617f3a15c4804326e1bbbfe415898b0574d813df067c8953414c60d7d9cbe6a30d91444fb4e8870b)
(br 121
(pk 6 16 0x9a1b46f95e496a85d4a36cd162f31b86c923aaa40fce020be526a0c4a45162629e57b8de7437f9b18a63595de31)
(br 87
(pk 7 32 0x491db2466b15af4a5d3333091b6cee11ce895eb18b5c0438a6e3368b46f86cac7f27cf7aa41b2d394a519985170ce5537a2c046f3a26c345aa5d5758c579229dfec369f3626f189251bebaccd4b8e86608a683b85af6db56f5c186632a1ba61b4aed72d934289)
(pk 9 29 0x2eb376b9f432d92f733b56493e7cd4a0a59bd6125b7336dfd9c10aef34e939f2d7ac462cd13a31db914db999cfab0ddf462cd248b10a416fc5ee4aa5315f60a4915a529bae44dbf129ffdfaf0c57c8b1236bc9a16a5e5059b0fc9d459d293baf3bf9c3715d353602f1d3eb624d9dea41b2d724fb0cf4fa5bd3db6cf45627a57ac8d5ee24bcd9b799f947b6891155e69db46b6db9fe45fce91af33cc2dfda946d23462255b8ac12d6a442e41ffc187fc0b5281dc2db16dc9af72f746cd26b584de6224ff35fcf04a789d33fbef0ea09e755c5b9a9d7ac4a72889ddf2fb0a3fc16ffe7448d8fd7784b84b8bfe04d5b96a619fe2742307f9172d78da2c4137fcf79ff0cff1bc9e25f711669342c738644b5836ff2b7262c1b9894de95c3360ffb5e2d778599a50c515ae5c90d937063e4f9ef0552ace2d6bc9203bd31162cee793a6565ef244868e917de7d35987359b8d633bf3a6bdcb7fcf9f59cab312118df))))))))))
(br 164
(br 151
(br 117
(pk 8 32 0x4e39c9c4a6de6a95291233b5457968abda09111cc7fb279b1a4d3ac2e15f34eb2e2ec9db739b5c5a923baeb18d13cc3f256bbd82e9a56bbf5eac9ce871c526aae52e7cdee18b59936e73612230caee9bdb4af512484fdf038249453d852baeddfad466427e084eb69c1a440d949b7338031171bd5466b0cba64f89575935dc628f5115c9597bb8d169a2e2b1b6fc62da56a25d99d7ba5c06f67119caf4789db7d78616f3743bf)
(br 103
(pk 8 21 0x7b4ae00c33e695d2972536733584ae22cdd857d3359b70a3df052901c3118a9ba39d7580ce7ca073e9dc64b40302c309938aa231b8296e6122895f21b898a87445739ae8afc03a944e95eed46045cdba6e3591a880fc616819b713bb8b271a5034de3c6b2c9f246a31bf38f64beb04fd372bcd7e76971f43ef32ab9016ab9371edb0eec36f18161f6e9ac0371479dd76e712939758b57e18d12374f8b7476257048b2701dce2271bf00de5ae4afb73db48eb98f64611d1cde3e8c3cc9cc0e4511ac9bae55db5dc6759ced73d9c983b8c8a3b1d6c75291180cd6563ccb8acd)
(pk 8 24 0x1ecb2562d45b8d8e9e4d63711875872e2abf03ff30fc441c072d1517bf9cb80eca3a87ead52e7d35d941f0ac270c16f9b538c49408f1b946ed72739d5461376ca1ad9157cb7ac7b2dae1d384c55a36a85db2479d95e2329e5c063f1523c233f18bd83f7b37060c788c1d35a8caf09e580c347b5fa298e9c41dae4a1bb88c47e0e9dc66d96272484c466b0665c579fe49c56bacf90a136ca18b45ca2dab03fc643e512b5c9a62edc6de19edb2f91e99146934f61dcac4ae35e655e71f73dcd138eb7995ebacaa6235818dbb996f0377446468c4d6e7371ddf72346e7d07d350caa7e3da2d1)))
(br 160
(pk 9 33 0x7982b7d9bfc9da7d8385cebc9f4f0de4f76c68f3d94f2b7061bcdbafb82393c442366ede26d27a29acd8c4dbeeecd65df9ba9f7ed0d632fbf9e2711ed35b66b7c8adc1862d4be573f8920c5ee197c88dba26190fec66daa17064c16ac2e7d70b6f3a8ca4d8c1832c846feed0dbd80f466b8683a15cd7306b11926399366d19cea16a4f35a919a118cd86c92f91b4d695c66ec5903fdc496de643a809acf1a7f3e8ddaf4f0484398bcfbca2d594d5bda3cf3c43d3f8ddaa5791e2672ec9ca6727c87af7618bce26b70eadae563c6fdc6db99d5759f462c895e0e86cd671597686f724ee027f2e40e587c76c268f01158938ac9df6f79d3805af2864279f51f0caf7686f0dbf2771d6c75c13c896b8dcdd455942e4e1cc2b1d40f4f3b7ee9b0c6eb2f17c89d47ce10e690cf6451bb7456bdd34490f6fe24c9f3ce5783a0c86a8c3d3ff7826f88ce0eaae1379ace276ab56d9088cdba46b9fe4e0f795ea31be59f6bb3dcb8cb371ccbb3773a1a68907473fb2a11462f6dee7199ade662849bd1)
(br 175
(br 171
(pk 5 14 0x3e44e15e577db78f6de15f30ba6b74672342a0e03)
(pk 9 37 0xbf39b1ae4f6bb5cf1128304fac4f483793937593eabbbe19f9404fd819298a2eb838f2fc1c3c819ccb4122fdccc2323bd19b78f166476250a22dcf9cf6d11d10cebdf542bc178b9d367c80bec9f77d5aaaee76b895abe6799644cbf12bdf9d4469a33b326e9af71e7ef8b6c9e6dae49e9c7ccf94d86757aeb12bbeabb545a13111585cf90c47d0cf29759ccced58e65a7d95a57127cf39ab7c84e88564681817e636e9b0996d0de93ddf27c6751dd3cc4d88c6507251f703b989bdd2291a39c791f2b8e646f301c95cfc901de6830ee8b745a03173ecf925ef049bbe6fb01bbd4437aef60f3caf632b8213516addf27c2e27128aca3ae4e5158489eeb1ed8a0b2899c26defcc7befd9048ac26fedb7128ce11e27dc1b9cd6d900ef6ddf308fbc2e3d8551330671b45645e832de730f911256b88fbd7bb6e1cc1ddcf3e739de4d97d0539efc77a2738d965ecfcdd0081827bd45f2d57385c34771689b1318bc56aba0c4df7caf5d6314aedb84a1412676c9c64e057df267c81dc98282db3ca6e9917703d104cc551d5835c58c81c76efb94f9ab8f6bf7d0de6ade46b36867e4daa2d7330e339fd38c50b77456d9798cc25f91f8afe2ab93e177395))
(br 171
(pk 2 1 0x4bf1ef)
(br 135
(pk 5 15 0x432495ed78ce3acd64d9eb24edc2335dee97479ddba41f389)
(br 173
(pk 5 14 0xc3998fc6271d7719e462b9835651189d447697)
(br 107
(pk 2 1 0x1103)
(br 180
(pk 5 16 0x1ba86cdfca2d1da2c8bbf375ac23fb0dadd792cbc62471c30a43efe2a273)
(pk 9 30 0x6adb7f046dee33150611ef7323364db09de653bdcdca0a1b866b910cce8b751392b8fa11c19b7b75d4d7e3047bd170cddfb1e6cac62bfef3d12405dbcfa8b1586f866efd8b508d19cfb0c94732fa751d46fdb3993e8c5efbb85162188e2c62f15a9bc714eeb73996ea2fbace512bab186b76dbecd6fb9363ac64611580419e56ac46f049b1d66721a4ce50afbb3d732d72b2afce65e4795782c72bc968187d2361c670145845b19ddb726c36d71598466e49d83e90d8239be65b66101b758e8eb5f8b517c5c2026c676499cdde7795b14bacd65f9ac0dde33992247d8d6bf0300c8ce6a22b77891af928a30b940dff6317ae1a88065615e2544b433928cc2e1582795ae33314281be93eecfb19ce32355d5a8b462830d82afc99518cdb785ce6a216713b7b08a3179198aabbec1d06fa2c36b04320dfb7936314f614b269216bc8ee3c35f8adceae98adb726c67034732dd1ac1519dc464906c652986159282333b14e2f257a88912bf111ed84afc44630dd936fb836560b866b51aaf067199222c4dede2446abc79bb6572411893ba729d1eef00dec66111e90c9215818ca3dd94f2e50d8cc22a73f)))))))))
(br 114
(br 157
(pk 9 29 0x370a18ef72ee5dec1d008c95206164de6952193daeddc9a7f7f88dabcb3327af07a62798469f9dc2fac7707bfe0355cb9be4a778819c2d16dd3e0fc6e3151b943dff26c161fcb9992ef58f5f11f8f6ee9a1483dba3daf388e34fd2fe61bd94370b0f70fe072cd60e0ccb9b3cfd752f6bdc3af6e4f9ad960aa203dd377a665fe9fe798bb7b7999dab729f862b78f68e9141d0cbd6dd11d7adfe3b4b9fd64d4816367faa72c06265ee28c1a3a5a4b9eb54833ca0b3fb5e1405bdeebf47b4f91799374c660e9ad97b2018f3524e491c46e0ed58b4371eeeea5651392544466b65f48183eaf61e9dcfcf3e24be58c4318fcdc798541ac9658b5fbeb358887e373fc7ae48b5292a41d3af9b0fc2c82cb3652e4f84c5a277ea75cb1e3d8188c3bd489cc29d0593e076b19b77ec7d145bb5223cfc7659973b80f969d25c6eec4501dec8d7f3882f2e4e2a65ff47dceaca368c60b99cdc3398952fb2d06d2c9ce5c75b5e1746fb945a4b858c5c596376ba7)
(br 151
(pk 8 25 0x118073f1193fca7701c87b718c2953ab13925de61bb7e8b4bb03b9dac87b22314e61bb1688c0eabb677418cfc46dd110d7764de76b97dc6b074e89394073287a17c40714fa2327e0df2d935a3dd3bb05f100e15b21151e51db9eb5064fa7727dceff0641c76b262c71867b15365ad1e08bbdb25b9dcfd16e77fa5f6c6b1140f767709410e6dd8f11e77e2196acfa33a6aca1108f9c491e3d09a8904a90508904267774c9f47a75fa2d7f8a89dce7eef371c5dd6491a591187ad9088aa1a5c82e703bbc6f961b9adde5b8edccbfdb619032d6eecb03)
(br 153
(pk 6 21 0x54d39eba9059fe9c7f830cb9c29c7f4aaef08b64e266270dbd49b9cdbaa2b2fd827961b818ab624943)
(br 175
(br 161
(pk 6 19 0xaa77f807ede6e73b9de9d9bc8de28339a8dd97604164ebab65eb198ee23071dcf7b701f9cfc457391aff12ef1dc0d964195)
(pk 9 26 0x199f6ec46f38f0deff4ae6e96a9e2a5ce11098519b745a7e3d810c7f413290771e83cb0ee24675b1b35bedf70384503a572dbd99648d66f6df7f80e324ae7752256e0df60749e0e836e6ffbb3cc4bec15b2cde95cb79cc778b07587197ecc923cc21bc9f19cfadc51840edb16cb72c81dbb751ba22b98c6838f2dc8f070191fdefd9d2ef567fa755bdbc5d608c1852456ded97c89375f2756c86ffb06ffcd9c3b561723d3efd0499c8c070ef1e456cb740f527c889b21b0891917fe55ca8cdb79ff3aadbbcb27e308e614f3830283847b7bfcf333f385b9b7d932d844e712593c8b6f9f4320cc5b378c2c388772bab56fbb58e62a6b075da171cc1dfaa455205fb51e19feefd0d918e561a7862953ecc93c88c85432c885dde9d3b33eeb709d5b7ea521719cf614aa41d7715d345eac177ed9b2a40e27799ac2e0ae9ec635584adfe9f54ed8d16ea56c7e1bc1d3997663e86c8c67057fba6752deec0f101c450188b5b1b446ef1a1f9c8b413cc5c230718d9d158301eca01d5b0dea98378d1dc8badb5846ada2d46e76e8fe69b277c1a7c41891698a136adfaab93e199ff4c0388da97b74cc6b749f7ebbd966b1556fd61f848ee1462e527e9c3f3588a249d07fb0b))
(br 193
(pk 5 15 0x9039f6047e9a03bbaeccb7d2340ba977ab63fff8649ac28f)
(br 174
(pk 6 19 0x53be7fdde87ae5f713c4ef593979df60977bf8265c7622b58a9ff967d86d7f071fcf2069b3a65dd95b77)
(pk 9 35 0x184db7d26ceb76c3a0d278edded88cd5b0dd8f1f61bbeed877e936fb8fbfe3b1feeec2092eea4764dba893c2814c67e2a4fcee163e987947719d6f894eff45bbc7e824196e0478ddaaefb87ba2d4482e53a8ff9ca70ef4ffe53fc81555fa136d824b462116ca18cc32ef73813b13045b910d914c508829ec1bf06093beee6be5160e90f9cf27c999f241b99070dce093322bbc33ff0cef96c85dd4f94f8c89f3eb37b997dd163b8c98c11f2e1c49ef7aa779f87effc4333f8773f4df12c46594d1fffe9dde196dcb94e73225f2ef0b159d016a5ca7f3fdddf362aad94ff2efcb0f6bb1939914c20b705fe131da2d968f1f9fdea0e53822ff897cab51fa9d52fd3bc26184e3ad4b75dad90509fe5fb279ff88662d072a4e33bca0ea7d24df736b621911a6fb0e2d8ff88281dfefd098caa9512cb98ef093fb946d03dd9dcead909bf552a2b2bff6c86dd595f2ef6d8587f2e0b63db69a32acaa297419d94e822a54a772fec3bbfc4a8832860e718b26ce63f46fbe52ef36aab60da551f93e9d6bd4669fc7f7ffc81c9aa213f68df0c61d3b2dced605824f6fe56c32fb7fb58eb968b03)))))))
(br 109
(br 174
(pk 9 42 0x8c86e321eb9fcf27b3f4cc1d21f99294f8348643368ec1aff74f9472c37ed3b65b7ca129bee2f7090e9dba45ebdc379fc8a599e5ab19926ef707e4ef19d9443070ad51ec7eaf0261b82579fd6527e26b52cea8d2e2a13aeb0255e07527c51e092a3f8652bbfdd4e22bc6156ab58f6b27e89c57de6a869b8d55dd3a0c761bb8bd86efe591e8563bacf24ee53e4e09b7ca49a9bdc5ef91d8dc36ffaaee39d2bc5bd64ff438b1941bddb650f41409e5057b35b5789292ebef7f1c17f9ef8a352f0323cfea5a2039b777347fb8c588faff1e9fc0e0d371ffc4fee65de07bac09ef6270dc0d46a745abcbac143d2bc641f29e1a5ea4a54ee5996ee1f8461e8640e46828dea4a3fe53fb6952e69480c5481b58f71be3ba9f2c7f5391aa55ee4fb55c657924065915cb83fa26653ee9c841971462f7d70965c70c2b03459e57646a5c3d1fa6b2d46451d8e46e1311)
(br 179
(pk 9 33 0x1553b6f127fc15eb0891a0b7531e150586122952cc26150b7f81c4b52d57c93e0a0b66d3bb8bc262c5ea590585b717b6e232bcee0589a2836f1ff7b153c69ce28d779b827a57bbde6f69b4605bbcd6d97e9cbf22b1be3bc2e8816ef9d15eff3b8cd460b03eb901ecfde94bbee56dfae9bc476e0ac95eed5b54074e929dcaf19924260a0385a8bf44fba3ff89769d26bdf795e15c193bfa3b9cd8efe0b84ee1e9adae329ccb2bb479ec82c270f28a9774e3efc68d3885a8cd78b0981e18b2733ab95460d7c6d715f791a6e8370a2c229a06056eedb9cc1bef63b146755eb29cb526dcea49bb1eba94eaf7398cdb13b925e657b6f6b96e9ac76b2f10990777859ffcc8a9ef7f8edf78b1fee2f35be348bd37c76e26356566f13f18f60676a35fc7f976d88d79a5d4ea33b81cfe0b01e580701ce65786fe6c5e2a203ffbdb477dd46f9c75ca5c07cb2a51a031b71ee169d39)
(br 204
(pk 5 12 0x7b03088edc23d4d0c964161d890de0ccbef3bc166ad387a737f)
(br 194
(pk 9 36 0xe301cbb62b65df077289c3793aaf01ff5f77178af38a5dfcd8349ee7ddd4d6f30b66b169dc48f7758f7fe7df6f35fbcd7e304b8d669475a9089e672b995374345935de468a87ae49adb615c89ef36181a8a61cdd793a82cae04a6839d443984b78ca6b5df28eb6a81df90adae9be09e5730378c123955e5dbdee8a9c70c0732aeb38cbb9a230a455844a41e2c2383398eb4aed5117e445a94d9c6773a91a7d15ff2ec60b082a1b9915b5dca4daddc21dcb506732cc4e6a89415eb6cb5e9c23a93ffbe6ef99bbde6ebb43cb17fc2d84f7828eff25df4cdd7fb1a7fada7c959b6e6fbbd8d7ca0b5ede6a91ec523dff95e116dfc5e2bcff6bbdc1a2a6e43127f4cdbbc96d1581dca2321915cc49f292598290dfda434f9f7ef9dfd91bbaedbd9414dd3a70ff449938e50df2283a45e73248293ee2f6cb5ddf2d3945dfceb8ade6496cbf4d92d117d94f9efd3862be7fceb1536ee35d6ff1cc6f7dc93de412564f8cc758b44e6eabdfbded5a5e204f48db7ce8a9ddfea906a576d9cdc28351a88dcec38c0edd4ea969d8a3cf8ff9c87ca9daa57d2f1150987a371ce58cb3997)
(pk 8 26 0x16125bc60a27dd0cdff0ccde0e1bdee1d6696ee1468afb2827e477733fc8a0b767ceaf121957a8e3e2b28df2ec76590c9df2d452e38849678c77bcbba8b990dffdc20605817ded50caec8a079d08d0387ae561dfe0185a9539c8dd7ad46e57c8191a1245038169c3d39b8bf8592d05b969eedc32579a771baeb21f7966c74e64cc08b98c8162306fa2891d6139dcf92e7fc2307e211bc72cef971ccaa886eefd5a5)))))
(br 174
(br 99
(pk 9 42 0x539f78870b5c0f94f6498c51e2b3eca5c119dab1c524ceda1bcb714efa626acadfe72ba8e0b0d626b913a3bc472818ad0419d889067837cd998e0896bb3796fde38d3ac814b3343399459a935aec547e01d111dad861e3ceef9fe77cdcb0240c548d6da88fdfe049821b30b6d2e578cd88c826b7aa68fe75469df72deadaa5df73f194e19773379570a75ddae08255e4741c04ba96f5223124d2f47b63ccbee410d86f0a5fabb15b56ac49f025cb3a491d69ed8bcd29d700f8232bbe27069dfa6a3059ad9ed5886f13d79a74d6fb892689d06317aae1151b577662b9c4b77c2e4f8ce2b0752e732495b0a0ca695659c6db358ce196b85cc541bbe23516581e9cd75d86d28d7126c4e3ae3f234628393e774791d0bca5455b73b2cd7277bc3546039f4ee596acebfe09328652706ea5df7de2c0bffa6bd427bbc7e752cb2c0653d4845c5ce3d)
(br 94
(pk 8 33 0x5c1ba6f0de16a490682fbb4e831268996260aeda90197ba2ffc1497364139a8eeddf2da35b0bf4dca218e5e756529fe417623e27fa9399b80c487a1c84ebc30b2c26394198af9a7e50c2bba9d57381acddfbf2bb4ae249783516eaa5d33bb9c3d519247ecbef1c1ef029036c60c931d86d2ed792415d35385c3d3b8fd46cb1cabc24f0bd3cb97796fd72b9dde1ecd11e9b2f4a126254b5b3e4af56d354ee56aeb8370c5a512dcd2eff6bcf3e720b6cb225c63f6587a418191fc42e52a480734a8d7893b87a1b528e47ebb47b2d352ee711)
(pk 8 33 0xbb3945a52f915b6225d382a3c1f6da7436730dc371b23ce4aa7eef0e41c4ed3ec6038dd4ee3ff1251f3405a70d8af22123bded2e0604bffb325c26992192abe5168f7f8159c8527eef11955ec7b0dec873df39896db0a1ce40c47b65feefbb4fe73fa12ee091dcd937a71dffc2b1b778ce946c832fe3f08cde9db625a2d349ddd06a94e6ff7186e0fb6c1b1ed5954261b1986e3f0fffdecd3a2582eea1f87c5888c7ac5c17f31b6d976fe2bc7f3f1fe65a74baa4c29d47a683bd8367f12ef2a4a9190e4572f03badae176e623094a5de7f314d6579b9887b12ef27c2e33053fd6c2314fff4ad92bcb3418ec7238cdcfdde550fccc3f9a629b233dd26819247ae7)))
(pk 9 32 0x25e96ea68acaa4d0abdd4fc639b705d3198d771f4965b66b274fa57929d256333bc8f499a3fd2552a75d9dbd3c115233610bc471f7e5825e3030ebd22351bfdae2de117fb6e74cd53965c16d9578ce911c5977960370a3436b5dc62b2cb2cd60e7ac0a71bdf4b6dc2031593ebddd34ef284c16274bb82ce914bb5b6256df8d168319b5c47447c94495c457c677c19eb339d37b9c7b6e98b719c1be59089ac4a0a2319859d396e1018f42de0b8cc267b7ddf222db8520b2af1ba68b4181dfe23e70bae6936cb6b9716e9542611538cc2841a34af6bbd7c51f52232a4af4938f9b9c6c107d66dad89bba09846a6fff0dfc6e56ddda309b86ea4af2a668ef3b4e71929c7bc2dd7708ef93c57bbd2ba8dc138aaf1a75c2136bc33beca22cb312f4fc8a70b84fa45b4438e1897a47a3a4abc6062a26a9c764dfba4f3a63cee59e30184df2ef6d9ccb345a0dc32e02d318ec27bea9efd732d8b8516e328ffb5e9caaef6ddfca94bb95ae77392ec0674cb888ef2cf8c25f97e90e0d46a70186cfe393bddd37cef4170e5ab60884d760f7d6cb7987b8520ae9966732aab68345b853a1be727)))))))
(br 131
(br 157
(br 111
(br 117
(br 119
(pk 8 26 0x5b9dd469590300e8a0c298a1298a8351aec7ecb4f9444a62b6e60a8d27ab1ffa94177929f653db7cc02e73f81cc541bcd76b38fc4b16a6341730b326a2830de0b00c16f3f584f77083b776eaba609f0403efbd67945a9e051e0f41896416aba639b0de0e82c128181cee13dd36a86f05f6aae93c9f77ef70d8187cdde8c0a4a19186ed57059279679c1bdbcf3609da265eefe05468140cc506c3782f5634edc0a6da90bbf593e7731a2e4163a1bc65b9c821403137b698b58a4f55d5212edc7713cd8bca94dbeaacae9bbe1bd736ed5ae86ddd)
(pk 8 31 0x7cee178c39f3f99c7aa338ef9673dd8fc7f8a57673baa648fd57373547e361dcead7ab5173caaee0904ed6ba7d52bb09e7ae5cbadd020671959519821e7f35430a34ba3383ddc691f808d85b4635dbbf19fc7ac9e8ce061eb0303f7a23b809d49b739fc82d72e80d167992f7c7383dddc60227a3689675732148295d9fbb4c25b4b31e77590daca3698a1377c993048add6ac6727d346e3bf6b5e0a577ae3ee5a944b3a8efc63481aae7f16d3944bacb53c26d7b56fb9e64a2ed2809fc5bd30e70aeae09cee3a90b3f1b4ec45ca5725f0e71a6bb9c7063ac9e3aaa4fc32a0b74175489bbee9815754a0730b562d0b))
(br 93
(pk 8 22 0xe73cdb504ad2cb039b5fe62aaeefa88cebf8b2c8a21e0b5692da1d6ed2577c2797402c2ab86518b2f6abf7704be66bcce35e33bbf7d2e7af2c5b58c12afddf6c5db49ccdabcd5709ecb771dc1c2d45ae534c2816aee62bf82b4d762dda5ae5c61b1b81c597182787e2e0e975a655e9e55f6e09675dff399c15b118c2ee56b9798b5da9939c5aa9772ef5e76afe88830afe2ed65ce7f5118ace054686f6a36bebef8bbd30fc0bb5598e61e167ac170a49eb21b74d466b8fa49bfd34172da9a046e143645e5ba6d253de67185d940b65abc6729e0b16aa4af19d35dc3d62e05e6c2a2bf030fceee983c0b6ac6d74d658716b6f2fdab0bbe958c9469d785aa9e5528efb654d135c05346edb1b5871682c0d572aeb336c4a67a7)
(br 89
(pk 8 24 0xf31fe733076f1a515068b6a965b614efcb9af79664dd3cf7189761b858ee38d1940c59da6328dc62163f6a852ef5c0c043795e41194ba60bd47ebb3bb55d377d6d0282d3e5db5cb4ef80afc5b2feb1a6690135cbccbdd65aa75904f3f51ddfdd33cfbe38c2818043e8c3085d58cb247406e9b5c75f9c9edd0fe59f33cf5e070fc3d4a39dd9c6169adb1b96da706cba7f34d1ea5038321e05856bb5e67)
(pk 9 22 0x2c9f35758f980c8b8a5dd0624eae54d6339d52179a0b1771de6a3c1d6eed5ab11499405b8c0c051e19e539cfc02f9ceec3ba937f8d1e19518174f2b1e646e02278e3037d058bbe5858b0477115d5c973659e7fe95d47ce71d634195ebac8b79fad1e7fa2d528339a8c6efb812579a7acfc8b3bbed9c05ddc9f6bce6412e95f6705b6e39c2dd467729579b762ce9a27ae4c4b51a2c67cb12b5d5705ea8ee6139cea7733dffd1e83519471604dbdcf762eece5d6097b8c2ee7e2c9ce07b62edddfc0227877bbd53d6cba522cd2e7724825d729660a405f76d9040f8cbb058faece5d09e4172b6e0e72b9c922d2318edbc63b6a08ebab2e9b71bd4a17b5158f1852615482c69ac38b82ec205a8bb94fc9bda148c234f2a0a9471c1838581179ece2eb78697dc08c8b38bbb494fb9876e34a6d1982d3))))
(br 119
(pk 8 35 0x93dba0babcb24c4ed59c288c1fd9f9c72614e282ea65d375da264bd664b52e9827df2dafd53d2927d577adca237c26cee2efd71a2dd365fac367acd26d06df5b04cb7d00ffc37aca0b217d7e6e77eb5dd24c89ddd161bdfeac6b2bee4174d4e0f1b68c46d5879b77cfd269e9fbe7da3cfb62df73a89bc1be236ce593fe14cbcdf689bdf36b38b119b4d8b21d3be73679f39677cd979b0b50dab1ac9369677ad1be06e98b34e3f40b8dc13d7df74d4ea2771bc750df48982603a9053fd62ee4c635627f65ab19daf5d9cd6144e4153ba6d588d53264fbbee0dee7985effed5a2cfafda3020aba00d52142d436b24fe26f74a8946f729e80226fd79a9d64acedbbbe70689164f2555dbbde779a75416a5)
(br 114
(pk 9 33 0x1e60a5dd765637bc9f449b73feb1d46f84f19473899655f1942d9657cb9abe98f32d31964a4f658c66709bfde09e61a7f65cbea367b957238ae70195e338bb6e2ff29e493e521fb9918dc6fd13f58de6c50c6771f6ec063ed925f3ac295ca3ac36b287ec513feb17c3c2f4ef36acc6bfd7365389e3a9dfa651feb9cdbc0cfe5b4f0fb6552a98ea7ebb82c6e3ad954ad5ee80dea54b94d3ee9bfd654a4b57b98a796adb719dfad5739fcc413394635ee949e4a65aba027fad3ab8a3e61704d7cba62bfcf23394ea413f767718cf25a09af8044f3f9abbdca617349854a5d01ba6a973b5557273d6a21705dfc28c9e4bd2fea5232897fd658bb77cc2fbaf3231b827acb21751ab9c6613aa488653437ba5cc8c617a90bfbbd32b52fa6cc52520bd127deb2b1dd4d3acf2046d5f99d0f2e0f4d26deda475d346f8cae0a94f23198a1754b749c2589c0cdd79aa5da7fa76dc03d8af3a77eb56f9b1d7752e26f28c4de53ac627c4f4462819fcc20b55f6dc27a9130c627dc1fd0b99c528c51718d6489d58c4de5add6dc675def)
(br 108
(br 149
(pk 8 21 0x9cdebbdc82d501a5247a7dccbee0b03d671b83e93cfeb25ae5efaf1969e7e97c4e2e013bf69963f59707670523225a684f269d6e5096af0fa040df72f739ae8efaa72bb4ba1623cf5f98dddf9c53c2c02eefd3f63c62be14771f69efbbf40ea3136de369754a3f4d1acc408ee3ebbe043cf58c4f209af8da6e165741d1883f7b8c10b3fd394a19751adf49b59dfe0cbbbbc06375129fee04fbcd2da514d39887948b6839870b00d49df05e58c12f850d)
(pk 9 32 0x57bbe77e4f0b84d4ef52968ca72347bfc1482bf552ee0b8381a27dae8f1fa68de6b9f4291fea055d0ef7bcb8145db18d0f765db63343bb6940bdd967119b74e6dd1a89b61a53bf8eeea13c2359fbe7f9d40c13c263069ebe0b9de6be8fa1d60c6f7e96e412f8ecc934d51e1cfde987f7d0a415a1c119dcea35eb8a5471649eed16ffd5dec67e82a5e941483938ad69ceb7638a4f9752e0aee280d44e349ce62c63ad1eb36d7769de8fef84f3b7a6799dd0516320de16e752681f13032cd3b9202d435f40d7518bfd7b84f8338d1e61b672ea8a5c030a7f83e073f2722ceb29e1bfa601ec403e352f3204c0c93eed4a791f97415df76bf79409d3a3d768bfb810e2f025dbaaef3802291e6ee3b816a9de04ddca3b786b5ee92772dd8bb138da45a712c62efb576cd72eddce62593294ec414aec1ff53bff420ddca713edba57b91436415923c966b1b4e6465d982ba0107cfda2136bcb273529ae48e5c97183de7e06e9deb4661c2c0201068deed2e9a0b073ccef5fe70f))
(br 84
(pk 0 0 0x0)
(br 98
(pk 5 21 0x29e4f85c1ea2338ffd26bf9c8acb1f8dece9a264cd6695d9d44b74974294fe3ef6ebccaf)
(br 87
(pk 5 17 0xda9691393e59a94a9a2536bc130213ee92e2ea332c294ebae98a6d3)
(br 100
(pk 8 26 0x8b3171b4a884dc176bb429a6a246b6d067f1bb2cd293d4cbb5f00fd41e2777ced976a8770f1f94d7b85e9ea4a2ba5b54f28fe82e289dad3fa93daaa9194ea32c1fbe2ea4f71adb94782fb8be531d66de693fdee013f879b14f46349f44e345f36dcdf98777d5b5d274cd07ebe810c8871b5ccbefda3083b1d38d3a8e9175eed7bd6e99a4fdb2b56ec614cb6e4e3b84e13febbe59020093b565b4f3a2e4ddf751dcf30ff923702cb3fa99659a74dabf72ce09fe8eb00d13581d35ab76e9ff19cff3aa2cfa378f3021bddfe33d634bcc4e267065c17ef83707af77f87c0f593141aa70357ddf0209bf9ce010f17cdce7339fd96a60ca27d3a780f94c0ded20226c4cdc8a0193d20e8c3ba6c0641e4d9ccb25ba4ba1a5c9f34912da610394d062597dd25dfd6a85ef)
(pk 8 24 0x3e0ca977fe8bb4a97cc329a28bcf7cf3312e8fd692efac07f78654a693ab8c16d7af9e67686d9c1cfcff4ebaa2fa2db7bd499305960b4d1620e9fa51a97ab5557696dace7e77eac6bda5446ecf76d81cbe54bbd82f5b2d4a671d41ef5f380fef71a94eabad76a2265981a3a7d6f30086974ef8056e696ae88ca3cd49eba785c8bde3591546ec621359d4a4e6bceff4bf95773b4c13d4817da264d589a60bf98a9f3d785a9da26e92e85)))))))))
(br 151
(br 121
(pk 8 28 0x69773bf1e26bbb38b08b6fb9660a83304fba2d871b858eeaf07e181b6951a09761339b62770555c6b0b3044645ef1444aee2cdcc3c51b4ea8d89e5ccb41bff06c1fb60a4d221c5392b896d2f6636732288c1f6d8b6edf71df88f5bb7503c37b5056abfe943bb6d77c5deb398223099761eff219de0f0991482a93088ce776371e3b83deb5d915b6dbcc19714a1e1b9a618da59bee8b3a9d84a78c3514b95e23518b426a5058edde370701e177705b95f705529d5c40f07097f0efb57328b30beeff5d9041f188b40e3b3f9b583e338cf5f7c186edac27beaac546609a5fe3b18416411b1ad29059b837c60f863a8c3c6ce05988ea7d5d895fc26d3)
(br 124
(pk 3 6 0x5f74c4edd0bb6a25)
(br 177
(pk 5 16 0xb3529fb5c4a0f83cc2072eb8b8ca905daa1b54628f)
(pk 9 33 0x7187582a9e38ad721709e629d5065f85bbb95fa0527014eea7b7432e998a415113b56b937544aefa9c62fe5d479a50dcef311a3dfe750754fc60faae7d5da94513d69abb5498346ab9774ee3c6a5459f8d2a32e4d27116d2e9aae8f20bbe8a1c61852ff12d77c65dd28e39a7e6ad05d3297f49a8b7e71aee0c516928cd31e2717e0c4fa0bb87e1c494fd1e271b669168ac2732689bc6d2612289ce6a5d703887ebda8370ef4b44a783cd4b878f58da6288c589f90d46fc0e5f189cc1e132e9154e160dceee2bb1ab4d41e7478a7f3c5936a76a9178c69a53b75c8d2e81c87b53986e16270a145dd16e79a75038261e13f682de60a5a5151b88a309ac951770a9703b58231ac1e69a32ee6a4f7ac951ee2e71dc197177c4aa2b3a5773bfd4f09dd4756935be34cd26b0d19eb514d6aceae353c161f2ed35045da68eba30f860796834fac4f446173087cee13079ae5cda946fd146c0985abe21c6754b0e3be4e4a14bb877bfd88372e2885ddd2787df7016e61b592dbaf7e355c1fa5df76dc677adfd281e0e7df9c73750e6bfc4130a1cc2514bba9e0fbfdcca5251dd8141c53d67ba4f7382d577ddc54bb57fef))))
(br 154
(br 149
(br 160
(pk 8 23 0x2fddc6e7316dc21f8d9440b6a0af96bc2eef1df6249a5e7f8a4ffe487734327d3f78688c403de1d90e3fd642c2c858dafb8b175029dd35def5be46d7324d864faa30e8ac4086a3c5b1ddf705cec4769e562fd4d947633ee042d95892cee293849b029da9e02269a6e3bbf75e12cfd02ff708467e21c16370c149c2028f228cff70d967e64769bfe86e1d25e0bbf5ddca1b1b42c3bff1dc3f5225b85cd024fc04fd77ac60d8ec051e77174dc933a1c32261b8ec15aa5b33)
(pk 9 28 0x53c3618487ba2d2f12c32a37f88cf583437a7c8b22cda190951bfd52048a7fac88624c521aff47b841d2287e665387c12fd129149f07daaa3e621811bc43965f4f328c4f384ae621b5ffab312f027347966523d706130685c6e0e926197cd8fc8a54a193427f4468f0c8b621cfd948e120a3e191f29fbbbc9903eee70ea936fdf4ab8df631f62f2c12e18af10f9c2859e77057ed0e0bb9245f58664f40a687770b21fb4389e905af12df7874e39ccc769b26b5ba833bee0f914d326c0bceebc21dce10fdd5ca2589eb990a4126cce0c0b2267ee77049b75f3028d6771af56d7aa4ff26d5754915afe779ba9ffda077379d06458b120953b2249afdda4d83e41738a41b61f396497c1bd9b848a4daae20dfe4555cbfb727f93705d5da73df814b121d388d876447385090f82415ea860fb0e2349ec4e64309633857cb5e83118b16ac2e0f9156620bfdfb96418cc4b61c8af56b934cb76c437b82599cc2916c9b7dc6d45905b7594343f1b0b))
(br 121
(br 155
(pk 7 20 0xcb3d78ce17553887c6684a450cb84dc1e7320f71810e586fbdee30c9cc52590749b51a8a6887548d89a1b862d98acb12d881710efa26be8daed4bc32fbacca4149dfc7aa02cd0db2c2c9a71f782ddca792977d7)
(br 167
(pk 8 24 0x157241a8db13e937ab1866b21d29dfd31284baa123b5633eac8161f2292edd05e7b858ccc12b5e1a3d528b1d6ef059cc6e2c4eed5f502cc423fd61225ac9f596dbc323af08c4750337cc390dd4fa6d09e9ac3d67157432c895da271885094e2867ea4d90cb13ee6e1c10b99ba9262c82dcb4f333e8c45be36c5da129cf787b71d5ea0b373832e7dd764ad329eedef31de98d3128163593d6583e18edb14a5cc9b470beaef54756abc9767285cc529be196ed54bbb42dab6bd281654ddbbcd14de2c6a3ef15faa0f1df17829376edb754b8dae4b8915ac3f5518ccd52521f4cb701096ea0b2ea29718eb7716198756de95db0cf3a90b2edeb291b)
(pk 8 28 0x1737096e932256de8f3e86ee6310522a2c76d8dea754d0083f96288e668944c137867706e5decc674a14f4a276b84bcd534409358a8b129043d0e2f0cf67aaf326c228de64c620f94bea0a193144396421e9ceefa83025ede368dc2e7311a8915ea3622c5a0dd326dd460860bbcdd8857cd2ce58ead63e8474a777636fcbfb80bcd4bd29d475098c6971b4a4b30c7dad51dea40bbb8794a5f798298a83dbbee8b1d4eec3bee8b12416c5963ab58584da6896a93983decd07764118887769baa8b0502e7d867745a9bcb7419069e0dd39e6d53b9b8ed29659adf7a307514b2d651e0be3)))
(br 117
(br 181
(pk 8 26 0xae4f580ba53bb8860df937aa5ce667301af9eb93c5f1315a97fd7ae03f9d743303cce43a354bfcfa0e83f7b9eb432e88db7aae07a1aae672e3b82dcf648975f17e9688ac6f58b6a35fed3d60bdfb14bb7dc17dd618098d563195d327c8245358c6ed3773262bfc94db816a53f252eee75486f3c9f78cc38daa57b17b9fa87c5ccb9fd65d59241315960f271464fb6f13e6f0c7dbdc4fe3a319e4865ee2ebe1c62f8c0b77ed1c61eb90dc4cdb88617c774e2ab8dc83717709b2cce3b818ab82c7527bc4eeff6de730184eeb38e8886a2b24996aacfeb2cf46136e8c6bdcf34a6281613f57dbaa42eea7d6c42793238ac74826b32ad7d61bcc53c8ce0cfccf6a8a9433ea9cee30de54f6bbbd944ea037ebb75c38fb62d76d5512648271753b9287e376589574e2fd529385)
(br 196
(pk 6 20 0x431314a9f8c75f51b5c209d29ccd19c6ee94837fa09fdc1bbb219dc3c45ac679d9c7b026b71)
(pk 9 34 0x87c22c5b555cb70a334ae60bb9766f660570b5e7545010ef4695c157c5b26c12a0914e6290dd6eee1bc468f6aac9aa443b6e2dbd9b991f9469b45f180f8a5fe8b7321d38c8a3f0b6ea5f1185801a19b82dffc6234bdabf73b4ea323a9ddc911b84c5d88ef961b9b41e7149e6d41338cb60ccc319895ecc05c5d4330660b3ddba5d38e8d767f895168f5d93dc4eabb852b80865f71b4f6e3ce14a34d8c102fc658decd0641adee2dd51a6f860e1cb68f7dc62dd80860d2f09c6e2ea00f8dc51e8b20b555252feaec770b18d7f5882e0b0b74ae1130098273f19d5363aa91010ca8dce032094a58cda6e098dc6d51a2dc5f7cb1190d9621b54fe9446a302f8d5294b997dc52c3bb1383e730184113549c686f0c9822c558a9e3388d460205d70cfcc8ebf7296edee9ca51dfccbe36a8dcee2250f591e6b21307c713b31b83a23a36bd44a5bb0dcfc062c878f35962b62cb07eb2c31ba8e9ca71bfffa847d1b2d3240f0e88d7679777faca49905b126c6d05a9d06d639ddcbb37a83a0f89c1e0581eb3e66b65a965ca543511ed0fcc0fa6c4f4a70eb884a8a3a9988bfe16282cb3cf9c4612a2dcfc6d787eb2031b)))
(pk 9 33 0x22e577242f349b0a5b151f11d43bf08ec972c4372df1028dcda1480aeb463a812ec31d7fcff413d84c41016152b8ec264d9f8d7716df71b5fed8b5ea30f8f7324ff395ed576c4ba3b3f06f0c640b59cb73d8c48a3fd3e27e18561daf1a69b02d8a1a72902dd429478b8c57fb0eeda3b42bd7522cad0eeed7f5828ecb7195c96b8c6f927dc1229041f5636dc264a2ca258c6190c2bfc8a0f8eaee7ba30fffb9b90e052770ae34ed437abe48a4dafd573b88baf1bc777909fe5d5e3016ead5229c5fe790c8c5dc6dda9aaff3fddc055736334ff191f8db961da2d66878fd751b1ee94fa0b66ddae250cffa797551a3c31a93ea5722f2c97ca6687e2621c29294ea7b10e94bf4a50bff0111d372cea54d9523238c5b552926c32a30e94a0bed35517c64bd04cde1a62183e163b55c8bdb798bcac3cd38d1ba9b7148dbaaeb2567209c4c552eaff18c29b7729b9c7b1395b794826e56dfb42dbc864264cce1897c16ff3cbb9c5eb0b5d78eaa31b1dcd34d6bc67cbe7128333))))
(br 160
(br 149
(br 118
(pk 7 20 0x1375fdac5caed25e04933eb62f314b3d16dad4fd1bf7cd72da38defadcdb3a96eefb9471669fa1625b0c926439649e63ac6d1c511fe9654612370c1bc341b6fa4d8eddf61dc2f3863775725aec74934d06d3c05371da6b6659b4d0b)
(br 105
(pk 8 25 0xfd00e6e62bb6913b3f80ba639b3d655af13eed8613796b6e4347a0df76c40e3f0755e36fd44b7ddeb3ac3743ef052ee76bd616cea2d6b99bfa16c33f68fc26dbb94931b5b17ddc2073042d7c378763bbf5b7ed268fc2c7ea68fd1e5782fb7d63a1f5c81482dddb71b76a55ceb23cea3b6bda6305b7ca0cbb616baab572c326810c8168f26f2ea8511934abed85aff3b0082a68c4da18aa78ceab9fbb45b3ea3e0cf2385fe166336dfc1ff29e4af478c7aa4dd70c6868f1f9b818fb42c290147bb9c12f43f68097db7fd1213631891b076375f0eb192c86ee34ac7eb0dafe7dc05eb77ddb4f15e363be297706467d500f329a6cc68766f34c24eae9b6e33b94c10b0d)
(br 108
(pk 9 37 0x16ebf46f6635ff70b81c02fd12ffc9be9b930391d04eb19cca7facf20e85f9909ba7dcd94f3245f271883abd69e25afd18bf07b6592593acd2e934ea5bbf44ed5418502d11d44ed8cfd12e344df9bbc3fcec4bbdea36c4d3b55df7f00437ce6f377c766336368e7fe7f2de83077622f89c9f4196c9a5f02d3c79fa450921c09db79804283a831bc03abe735393651ebca789807ed3a853efebb8ee9a732e9fa45769742e7ef4e7f3db46372bb51e2412379dae57dd9bd1e156d16efb94ff66ef8b607726452da7510e1a048fff44e0d1b1d43f5926c5b0387f341f18b5e3b9d8c8adf0e51e50fc2934da050b8686d1b0b0075b5f548b3786404b2ef3ef4f1f4fc1fb54b6fdfe8716c197d8bcd54991efc6a69e66ac9ef663b06f865489d99aa4b096a44735b5361d98b6378d596c36f6673162f4bc325b4870b2db4d834147363f24f7d0de7de5e9a2aea7e813fdf309c29d0ef6d0ba5e7ee1c1aee17c2df9809f7f44b4df0ca5ed0e010de6337)
(br 135
(pk 2 1 0x35e37)
(br 99
(pk 9 32 0x7dc29371f7593179b8dae6475b627d172dbcb72892c64190709ba7d18fb86f68671bca2240cac90e4bdd4e11377b9d89f7ac19a7bb860c9ffa1fa17ef24ceff0ab50c8e1ef6cdf71ddc34f513705ceff35112dcc9641db106ceb2bc461d1dea3f59f9ca305460996cb71384867d6021e6c7614008b94d8143a1bdea3ff5ed826f512b11186f4d37c7e0bfe7792783caf7faca79f6ac9a79da14a7fac0a6206bbc1cf3d7877440a7e19b1b46ffa33dcddeb3ef4f73279feb623acaf7f8a79b879b7f9f8740557987370784a4f7fed9ca23c04dc7e0687a8c24523976f991d70edbcbcf5478ec0ed99ea592db01732ed0784d1896597982ef3311cd8b2759e7af779b6e519c296593c4d7c3b029f859446de05af55c6d230681deb2f9af7729e6e3ac37ef058c4170a33bcc3653deb05c0b851e49ee34376cdfa3b79428ea3786e93052ee0b36c163b01732ff6de264c1c4c5b86f29efd2ddd4032f4df2da08d37cc9ca321d9b43f0dfc26cc12cfc5b0b36c6e3b07ac42f8a460b66fd732d88fc3e8a5fa36835c20459f31e605b7b5631230587d38d88ebfd06faae3365786f188ce1228c08ec1be13708fcea14e676cba3684f899b94f0d522978fa0bc78347ed98235fac85cd)
(pk 6 20 0x59c528fa77dde63ac15faef83405799bf24375fa4ca3c2f51aa0ad89f8597ef304abc9f10e5f7cbbe1377029562efaf394081c2eef))))))
(br 121
(pk 8 23 0x1eaf593608caf133470c37519b4dd0a36feb12628c4e29abb0918c7866bb131c70d7d2ed326c32fedbd9a898a310521899e5c9096b81c08b76d8c5b17985a98a790b8489687faec0a5b0ddf6d59605dce2b31b6169afd359eece659b82ed3c84b95df02cb059b3189d69daa0c8b693c4ea33054e0728cd13fb69789d465fbb1df89764b0dd762f937b6a2d8b6677c53d2fa9cee6dc9eaf038ee4d33cbc33146236c864ef35393565651146d325f3618918e59bb7ddb56ef968661bb6f039cd4776d54bb89d83b9a19dcaed2dbccb36c40e16059b43c1b9f51e2921b6604b861ee236ff7dc36f34b30c592f896c139dd9342c9a6d06c5b93b56e64165a0dfa91443bb71039cdea77a32ec281e59336590f8cebde3be12276d4290203ed3337f)
(br 117
(pk 9 29 0x479b41f60ba61b2e9de6b0e2c40ef502f18ebe67ac9cbe2b175419ddb17f86cfa0723f8c074ca14c3b62079791ec69e64eb205259eec26c165bd5b7bcc3607020bfeb7054462d76dcbadd9a6605eec645b0092fa441da3867f3be24f3f0fddc9d4e0b2d218735f59346a70eb4f06e3dba538126c19abe0b8a9bd5704cdc5fa3591d48f027edbe6dd592f8f337a22cf108ed19a79d1faca26ad7d8a4d511d6cb1883eff0dcfd4e18ead46f6d7cac90da281d6ade4a751edc8f268b7065f3384197fd60e8bfae66a8d1e02cb0d9981343f593927927cd5d29d58a8dc587098e6e36dc675184e6bfdf82e051d6a323a4db8acaf50daf77984757ba8bd49bc5e1b5e453f8b4c52ebd8c1127b7426d5d107c4f3483f31651e7e2f8eb1f811643fa7f517eb187e6d26b5c6c2d9989b447e36eded784dafd1947c43c0dfd6139f8cdaaefa18083cf5d19a1b3fbce5c02cfd1e97bf41d0fddd767f0cdab0b82cee02ac6b3ba1c28659e98d74deabf0790c6c4fb5)
(pk 7 27 0x2fcbf976bb5efe7b59deaef82daa3747a1b6a5f8d33b4defc37cd9b2d4889be56acd34c1d67e167682daf6ddaefde2318d836b78902c3a4f89b7aaf93424d36ac19ae09c1ed44d9ddaa0bcd0a09bd58a663bbf5571b9751e69afdb57aa1937549c0fdfddcd377ce99d8e989c199936291d0c51faa1f8583af58dc335f7ad102f98ff4e0f))))
(br 181
(br 121
(br 168
(pk 7 30 0x2ce0bc30dd18ace13c2d4fb06ac68b3355f89573b02dfce32e4bbc906a205d48920c94abaa76e434193e4dbd4830b18aae7903bb76cc367040ad989dd8293ef51b896f58c4dbd577a8965957b62704c619ca4a789e1307544a7f7ce6973c8ecfedba080b4dde2d53b547f77)
(br 124
(pk 8 30 0x93747b627d0394f754b95e4783ca96deae039d9572d876d63accf7e553c86af36e2d4dba2db351f102d4c5798825fccf416a2a3118969753cb73a9fc063603ed816b0c94305840e5918a2d1e578115f4f1225b88d8947a1c4d9b96546a441f41882052f25352208b74c8dc3db62bdca2d441cb7260b867918bd4ff763be710b2bcfadb658eb07b56b240b5112bd6230c9297d1b20d2f65bee8b032ef621840c0c3299fc622e1bb29bb6adb101039d44a313f85a95e3b130c2833ab040b61f54faca7eeaec191277e3c12ed8b20e8f88412be184d52363664a431b878e216fe434783cfc688d32482836d8dc2676366a6308133)
(pk 9 34 0x1fc0377ca601c307d06db35976eefa8f2287b8062c760700ec6377119c334784536f3753df4d64d9fc6bd56c4d77774cd7233817abc326c86be4ee37604cb60e6de04717d07d2f478965929a9bc07cc8322daef6303dddc821b53dc2e649e8dbeec6227aa294a5de453265b62596436e20718bc9b019168c19c1cda095dc1eeb70c80cfee646d3cb56456d809f5c2761e389dd454f5930f013cb944e0edae43ce62c424b2fa1843c04fa2772a08a7ea3094e9c5a3075407f78b40c5bbb86f7289d64d7ba5e2512c33f127db6590986ec1018c34f5180877dbdf43c5378d866c7991f62dc387126a7aec0ff714e252070daa4cb85c9a2c6722a3cb207717dcb3a809f77edc384f72b9916eb7917b85b7038da1878e6f64576fba2ccb75338582642cb28b7722f1b59bd2f6c437b95c26133d753e82dbb9d4fa1951b7426d89fdca062702fee25acedb1baec8a8f710a309dc27a770b5da3ffc432edb7a3cc2fa13e7ddbcfe974bc4b478db89c40c6d0f3883bd433859e446ff0545b2db3)))
(br 117
(br 127
(pk 8 24 0x4621fd125726abb75ab002377d0d87aaed5c309cb459cb2e8593f0b04ad99ff8c771f86e3c079d7ae1470cce02d64503c670116975baabaf8bea2f21fa0cfc4e2b92eb922597d6c5ebacc116af75db75651ecb359fffcff0da8dab55c4d9b89c3f1bd58c041b7d1672dc62caf8fa5a79228b20600d7dfefc3eafc6087ac9e5fedbd58cd6ab8febf6509c1e6d02cfe20f8c130b0116b5679595646d39af7359756755d1edd0185)
(pk 9 29 0x7107730f13a9fb570c871e16218df8db89fbee0e9cd06456b8b5ea1336f972738f3977960730fc60598c3f47433d10ce9b0fd04fd7901807ac99c0f594cc5902d7ebb038c78fac5d45138b216c6770a8c3ce65fc1bf87e0f2c88aee7f7d03c750b519fdab22b840fce19deba2074ba73058dc4e451b5ac68721a88c4eefbc60eb517728ea9441ddae65f736636bd6751fb7607e2e36bbc8fe8606be25dab6dc993d8da7d51b9c2675513f718de174fcfffe0bb0f7a98546e7777ac7d861adf7d315f1b516fbb2c461bdfe3e8db8c085f968ce07f3bd6bee3366036584c7e2f93b5c5f253db140b19817c4ee29eb92dbce6ff12c16e2e786258da7d6de750f364118cdc1b85bf44cb272c5939aceb26eb1eeae76b8e898a0238c301d7271a321c7974d6bddba033f85))
(br 149
(br 175
(pk 6 27 0x53c675f739647d77516aafc37bf4044ea349ed759435d94a2677386f26c5f19c1f6adb78091d26c4c6d8605ccd8a2d189743d16757ac25f7)
(br 162
(pk 9 28 0x1ee20c698504df751548936eb712c5aeadbea9e8123dc15b7b379065e2fade77769f85ba44ed12c30edeba73392b293c2645168e49147b9847ddd437cb78c6ed1217d6f7712f330fe702b225ba5eed7faa45a41398daa44623bade45a7144537fdccc6d29efd0a5bdda0b8674f69926773f4c8453b8f7398da3badeed185a6a73fa89d815b1e6f2cbd50666738f72bd445b24c687b36d51dc6197d49321847b96e499f9dfa7117fdd37cfd416440a5b87152ea1c975e7399ac8aa2a45b7c5bcdeb36c8932ff1d96f61f843b39cccb327deb228e9eb4c32d4ba8bb7e315172475a73941fbae6f121b79c516d9bc8a4f99a08ea41498c66b8b0cd9648269bd66b1b48c1227c93330cd850605d50cf7ea96cc12c170a12fd6732c915df02bf1bce6b05cb499515388c1c0187683097a88c0a4f4cccde1f162e9865096acd6efb4c33bf752c8da45cb)
(pk 7 33 0x5f430be66b39cc03c0e5bc3afc4ee980a91c3bd5fee48b462f59315399d8948e87b9ad4617fd04e1bb814546f03a7e1df6f09914e63151b0807847a810cdc3185ddf4ba04bb808a8edc219209f62c010f091b4e65d1cc4e9c1d839df9c1d9de181807ee0b437afcfa17fd77daa93df753b847e59ba833960ec46258a9776db3)))
(br 127
(pk 5 17 0x5abfb6c06d56c4c26ccf6e3399746ecb05a3d7e0f)
(br 89
(pk 7 31 0x3b577ca774a5df6adaedb8b5aaa92ea5d1e7330c1f99b5d2e0741a3cee3199c3326f04ee805e47f250b93e1d805ec287ec5139ca19dfc5ad5aa4ba86974a4f2fd0b93e27316fc1e0cddc7e198149ebe05031297f49e2d0b98a39850397d0c1fb602816b)
(br 99
(pk 8 32 0x1dbbb9b0f3aafbee0fa3c4a5941f37aecee254ae0f9d78b2c5fe34b86f7f8167e1b2bc623abd6abb6ed71286457b6fc634dc7c4fa45f69db7e1ff08d316ac3a3c25771041c48d3094496ef6d02479570fd881b34c166e312e95e3b65bfc0416a1e2e0912ee8bee29f0edc41f85d9c69b8d6adbb0e4136e243f20adc3fed0c9c41c4ad89dd1e1412129f85daa0b12dfe414793e0f6cc194bfab89db33419ac0613)
(br 94
(pk 4 6 0x3366774b83ce7d57f)
(br 67
(pk 6 33 0x27c3dc2dbb57ce7f0b53320aec269926cc7e453af28ff57151df547fa92fcb419833976c795d3ebfd7c4a078165b8c6259b5cf619fd61203)
(br 175
(pk 6 29 0x47c583da6751f9f4173b6a9dc1b46cd30bbf41e3bbf1dcbfeb659b307f16f512c5b20b849f5d9879dc17e8ae4b777c1edd366d35f964fd61609db3f4091f759980d066b)
(pk 9 38 0x1f8e6f5aae0b9d631708cefe18baacecb16dedab0cf8859c9fd01b74173b12db72bdb61f8ea66104cc3605104c2b72bdc4ce55c1cab988c6dd330c21f1f88f0e0516a1655e0da61901f620dbe87b7f76a2c552965bd985a81d52d98d3165e52dee9e8b65bac92bdb77f3b6b57c61c6fe41699d809dfaa4e0fe828c5ba660db8d5d87039b31d957283b3867d515e19cfddc0600ed37f1db2dc677db116bf1b2ddaa7b0580db68395c4816c6efd06dbbf4b3858f0af332d0bf1bdfa0ae98eddf6a8b5650baf73c93efee2d61fc49dc06047f855d6b9660d9283c3b89038085c5a16a38ae16abbefd7ac4a699573630da72f3aa44a6107bfeb6e498ce590705abb8d3bb29e5baede45a1e20ba8ee69dd620c18b73a906ee13bf2fcf2b2b955e76b6624dc2fa2eb69f181e3adf8c6e33cb626cce3e2579f4bf773f17e0f26f4a40feddb1fc0f77020fdfd75ff8161fbf85331dc1e062fc498b5d7c03bf8962db3ddfa3b2eb6dc6abaa42603cc3afddc7687f11a7063f85331fced771de0dc4142c5848a1634df40b6ccf67b655f8434dff8cbf315f1eb7b59c4b1daaea92eb6dc6130f8be0f8f2a414557bb58fa0a7eb4dc6fb9856702058289658671b97))))))))))
(br 149
(pk 8 34 0x611d4fa36869e5fe3253c95d353b6302037ca7b0917a5ed8c37aa40833295110ec12645b3ccc413fa130f545b081169fa254e1918bcd34a429a32194eeb573f44aa32084874133f433f7b5cf236801134df86d716867cd2909f587c3abe8ecc8bdb7c7d1951458ce69947fe21daa2d83bc25117bd15faaeee0fb98a2faa322f0c8c679db3d430d3d1837cb747a910c8c6e113d3d536dbc06b0a08ec0d098eca3c2a37328c770d0f878e6f56da3ceeab838c20d1d41bfd6e98ecbe3ebcb63026981f07314ccb240361b925d31585296c6fd6ba8afc5a0f8ec0a8c0c7aff40206db314320d03833b1e580b8d8527920a526161dfe5901bb9cf9c0df0b6609826176b827fe6bf9ace01fd16cea018b65a9e4598c31f40cf233975ce2ab31f44385183f7)
(br 121
(pk 8 31 0x1b61b019ea8305bfd44bdbc6d1654df870c97cb309ee186ef47a0c1f38d36fa31059986d635ec630eea31054783e6b03e49a3c662df7191863135b63a3e21f61b0414a0a9c1f7d5eccb786f321baba6415197cdc507d0659bb1d8136d87209ac4f415068f708c463a2771820a5ac74d06ee252fb98cc6d0c10f8b64c8c6d5db518ee6b1b5640601416c600c4a041d6ab6f26c363322932a318a3c5b1da0cd601a7612cc3c03963ba0c82e30d858d6f50993241538ed46cb7182cee0e2c8c10b14f69b58c544971b6b89d76d577aa4e65981db3)
(br 159
(pk 6 24 0x3b6c920d18c6033bb6f3989bc1b06dddab19dbaab958dee8bd4596b0c16ad4764d94798b80b147b0b1997fbc0ff381c9b22966db)
(pk 9 34 0x1ec30999df9c13a7188492f3ee7187debe7366770af50293d38e0c0a82dd3996616a347819c3b99cd3332cdc31e06f85e73e982bac537facfc307d6e13e8666487f07c417e1697b84ee75592e9f9e4c55632293641f6d06de59ccdc66af8c33f23a4da9fd619e8cf2ff0ce8a5fd5dca698328f74c4744c3ff5b74486682598d85f0db4c33ef318d3db05f5bc36e345fad58ab1aae59c374d6718b6fe2797f87e0faae2c546bb7d6d98a7e892189904d37281c767ae9c0906067f5f79f9a6a36d814d36db665fa206ca309b860d87c0ab1164fc3f4b9697c1d10e3f9c593db9c5a17eb11fc514b252f06184ee16131b4ea7d12a3d4602140e20a5c36eb30d4697398dadbc995d896453f03865b31eccea373afc0e7739bb5b7209b3074636ab1d16a5d5705facba0a5f22a0eb181b3f2ebee6cd06dd22c0d1ef729a7e651afcfadd0ca0ce65989405c40ee534c25b6a76b00fc0f9b743fa707401f3617138a28d98a5f05ef41a6fb0e016181590fdb30959c0e69b6c9ca734c8f27a836d9ac072c3a984824ca5e4570bee21cd98b6339dcd60b7f9f5ceb2cb03)))))))))
(br 120
(pk 0 0 0x0)
(br 135
(br 149
(br 152
(br 160
(pk 7 19 0x3843d0389938266cf9ccddaf05bcfbd51efd6bc7e6b9a19935368a218386be59a2b8b721f2a69167449f97e8dcb76c8b633221d063f2bcd6ff1e86e6645091305716cb70cf84378f39947b51fa744b3b0b7ce39f3e5b93ad8a285215d1bd4e6228384b03bb98612c493aa32bc56230b9264dbd40fb51140ff701cec2dcbc338edb536bfa17e10b)
(br 166
(pk 8 22 0x3729a519f41d07cb633117852b8965939ac91b984db4d092e7e335468311b926084b0ee4b21866a6c9bfe6d9fa571ffb25d6bc4ae71606fcadb2c8fe2ce59ada8cc8953e2ae8b9a9909f0e898c27ea7c62608fbaf03e664e73310e72ed86e9a991af9b488c15b9b9ab9344e184e998667ee163a0f9ffaf3984746cb6d89789f6561341b6a1216363fe6e76d46e22fc78e66e9a72a6d2b833395b30c169b1d6a92e95ed784c92db73b0935149ae7591e8a386796bcba3f6b9b973c5b6acb364dd7e8309f9)
(pk 8 28 0xaf02d15c2228599894c59d187f437db36dc262be46df5358ecbfff0afc52f0dc96717dbd607cdc82193ee5ac910cff33249f4d0e337c5b573aae2c44b6debcb208d15af3e83e1e8310c16e112c4b3a15caf2ea0c266cff83d96d7965cc249eb578fc567d26d488ef8b6a05f3a5e25bf68cfb459acb7bbefd43395f24922b5e3b7d1d61bfac160e1236f645487dea4db088cdb43a44f597e8a30c30e89b12133b61e22d184515f9cf58980ae930ccc846db3b13607f8a18b151aae172eb65cedb39ebc7e7a8ec3efdebdb7960ef6cdc22d1458f1315b2610983acb35a0e74cb599a36c6e61866b2c8da8373bfc6e45759b7381c66443a0bbe12295df25b935294327b896db2dcec8afd21fa8fd46da8cc61e23d)))
(br 112
(br 105
(pk 8 26 0x6cbf77219dce45e7dd339ff4325d1283f89ae4bbf63b94f7add312e7c4b867ac73bcc6786bdcf2ff3283c9267cc67f928a7a76d59837dc82dfe497a9ac631f965ce3b124967f1e83ff1d75679601c767f128ce94936e4d572cb2db68b3fe74e28f37209dcc69666330af8c20f715db152b224ca5e7f3ee5f28ae978a7ae7322c25f2484dfa0b2c8fd4ad89ddd334390f0f9f33e1e2e87a829d4f86e3738e8b5eea5b3a0c4debad1be9d2497cfe2e2ccba5298d8e94fc724ce50fa2ceeb24267992bf55774cf2948ce25f7)
(br 90
(pk 3 5 0x6513860b1297565)
(br 93
(pk 7 25 0x1ea7767e6bdb5f713792416e71d8dd7585281d15d146ffe3b03a16dae38a5c7866e462a7c4dc334c7ec2bdc317ad5cb2425df5f0577aeb8b244e589f13616e618b9f2fb6a7d65852e0b5c6ef57dd644f84a1878414933ffa7f85b1cb2ae9f663a2af70ca0deb74c924bc2b8c5b12ebee318dc7f34bad7c4b629b907eb83f9acf9acb2311ba94edad7866e7d47a4d7f)
(pk 9 28 0x24b8838f49f07a2bf2904169d3b6beebe773c8ca3f704e3e6268574782ffdc4653bb82f5d2ec84d8dd851ea52093a3bf4607a50b22df40b1d8ae7702fee05fa83e0c216a79e5e63328b3b83f9f39a6ac89be2166a5d73eb394b3966592fd9fe3f34c67c70597bfb27f52936413b82df707bd5b73b68c44abe3f41b1eae31c7a3b3bb569d4d9494aff18b2c9374c1f4a5f715f344815fedc1091bb1cfe5f55deb4a4fbefb8b2c7775863b3ebdcafe52cd168f094e9cb4af56598e2bbee7715e598bbb70b19eaeca4fd4f8afe20ae4bf6abb14186691e0e15c3d529e415d05c13be17b2c77ab6fb93675c716da2cee0b4e8b7a547ec94a2467ce3cfb252899a18cae6de38a7a76d1b907bb213cae0fcd964dc848789224d94b3478c5ae0f3ac4de73b02ba6d8745a773ed5932410ca3dc98fc4ad76170459773887a0e76d35c489bce761d61e67e949bf700f4a1652fafdc3))))
(br 162
(pk 9 27 0x3337255cfd657c9cf3efbb84828b33e465290c25ee4cc1ca501c8e8c5bac9f276db65866ee250b3e5123641deb0bb5e74df645838caf5998be267317fe4d7d48664a5d0be33fb864eac85b878933e45cde15c7133773fdcbb63ae5abc22d2aaedb7133e3d6281eb085c0effc703d7dd2be5c2f375fd2f904c7072943c59ac8be76bf39f642b98fb633ffaee0f495964317167166dce893574a76a6c84a2dc9074b30b84c66f5716380fb926cee594a5b63b41b2ce615dfcdc9ce0f229eb739749f0b9dcca7dbb69f752319ce24a5130977599ab197c0b75f455d662a18b139fdb6baf01de71636493a36aebfe2cddf2c4f996b3590c2594663afedeb099cc1d43cfb6a4d8f4173fe2506f9a1c1e771de0d870afb60904b8e7dfcfb3851619ffb6cca30a4b5e6d7f4dad496707372eda0f58a67c4d6518c4a53c4827f295d967fc731)
(pk 9 28 0xec73b88a4d777c83329204b2d7824cc49c7218f73e03b58efce4d0f659ce2e6e5356645ba8fe0a4c3c59c68cecb664c8b9486f0c61d73261194cc332ffd8ef0c309fc6fb22307d1bee1b9a6a97cfa8a372fd9fe86fb99d2946cb35895af6b9dd746bdb6be3f9a198dcbfeb22d34b12ca59807a5116fa07308b716f17ca75373b78b2816c5db4b2a1e1dab65e7c597971e9e15e2ce67f637cf8661e9cc76cb4de714f4922b2e3866cb73bcf5e72aff687699be2fe6de62c46e2e39dc877edbd9625cf97cbbb710f723e9dc7e9af503a66070eb51d2fd8781d7ec4a334db6cc26e28938edbdab12764a373cfb2ca5f51de44f5a297cff9f1db82ef8474aff7ab6c3d638942e6b1b8a7ae122d5ed3052c74be3efb5dc7607114b42e5d7099f69afcdceca1aae59d48c8adc1d5495e2d248946e9bed58eddadbb2deac7f90dcadd56644e2df37a6ecb1df61887953b79f3af3ec77758eda93322c02eec7308a5963b69b3f20faffa54b1d1b8f5b97ef5c0f0e89c2e866beca69979b1d6792e8947757b6cfef907abec5e213))))
(br 153
(br 152
(br 160
(pk 7 22 0x314cfc302bb175c2e07139acffe71677f9dae9ecdce7d95a8db95f3ecdc03b3e6b1f9dfe86feb19f3b51ed47e9d9982babc7b198dd362ebf76463d983fb235c233724b74ae735dbe5ecc8a36bfd7edab9c1e6b3101585dee18bfb24357b9c575f8dada87e66fd51fa8261ba0c56dafdb5ed926c922da5e114fc3d9f12c0f5f0b)
(pk 9 44 0x1f61eb2315c5b2b12decdda3ac1d6bcc51d8ce3f3d7720afb786319655224ae89c594564d9b7dc9e45708eedb78da4516db14186641d69967ec1dfdf24628c41c237d8c51dee44b322e6ef9adf8f21b59caaf0f6454c915c49fb1d8c60ae7edcec90cdcfa8ecb2bbe71b2e30963dc329930c69c19af6cd9370cc8f257b0b6c0e69f7c40c5e2fb5c9b3d894ba4f462d8fdaa46280c9db21d991036b395f7761dedb9cb335c7fc3b3d85c4b7a8ce31bf17f6a1f78ccc4d4db6c9a36aa51e5d099b9395ae253c8cd529b5d66bcd16d2b964a93143e474db959747d83fb3b3ecd7b841d398cdc536623eda6e26e26c77b21998a312e8cf7e2fbedb9da86eaf1f58707c8ae316ce6e72cb85b13eda6da896063ecc53b15b9c15c4c4ac3876f60fa0db134db2578c7ff3e6d441964565d71708769a5971616c73e3afedb2f520b6c66075d9ac7ffa23dc4ec5889647a48eb1181fff6d58723db111a64af6d8af9a4181bd4826b1faec0f467a8d70c624744ebf0b89403e72c82bae8c27d35aec0ef53ac130181d52f519912af965efbf5c122b6c3cda856e2176ea0d1466cf9744a259b6ff5f0de8cc11887fb21b87cd933bd4ff3683c2bb5e490b))
(br 112
(br 109
(pk 8 32 0x38462b0e3aed4a7e76d7cdaf76de95c6d1bf38c49b11a8c458df0fdccbe3879ffd759ecdf4b2031caff31d15c6d95197ecbc415c64f670639f888cb2ff974af21af9ca5b519cdfa7cdb1c0c11a4bf406a1c4687646990b2c3e595c03f2ec4e2eda7098ffea32dc5b0cb63d3185fe4514f51bebaceda03708a4e98ccaf7e80f9263ed4ff0c71e0c1f0badbe39b70374cb349e579cc466531dc42cb39f25ee77139cdc06d64338be96edb95e594ae23229cc9b2f8fcffcf85724859cf818a363e7dce3f5d8577f8583ec31142cf249bba50f01c13739feb221e38ef89e73e30f2403e3fdc31450fdcedbcd38abc15f64c771e3365045f3eb8c0d4ad3)
(pk 8 26 0x3771d4693cba13388dd8e5d372265986599c494dccd02ef72bc6ccd5f08deadd519640e67d7f6a33ebedc8ccc606ebe0ecf8262b9758ff2c76d965c61a37dae482337aab1af76e9cd343315c6355df2626c8dc641199f13da9b9c77ddc97ab8a9534ba8a33e46a50aee35d6e72c9ebe22f98bbe0363b6ed331cdce7d349b0c3c67ccc7e9a172c975fa3701b1dae2518ff815d342e194ae0fa0d58c8d9f09b1c035d18fca5d3112b5c30e44e27667c5231d4683333b64de338ee455c8c7e4cf858474a12c46dcb6c5be10c5c5ac9a32035d9c4fc9bce03aec30cd0d36eb1a66e4fcc60c58ee10ae3f6e9989534d30f1afb934eaedba49ca00e621fcd5db9df2f618f1866b87bfcbe3755caf2cb6ac5))
(pk 9 40 0x8dc8162be8da1ee03fdf88b67fa28ff1cb76d458b67f52f2f88c43932594789601cd339b9db6377cfe96e7b2fb6ac3b644603ba9e9f1ae65b7b6ad914fe96ee4a8c46c3b620df022c4f66333eecad589ee3b22737fb5ed883a5bfeb6a7b2fb6446c297a0ce2b2259b2990ca3f3e67dfc738107d1e6b10e83518c5d43730ea90716c759cd7ed79c31e495196e0f1f8cfee451b871cc273009199f30e6f0ccecb7184dcb259cd30ffd804925fd921b7259188ae4b776aaeea1f41cfff4d8b1d827b4d867ea0d796e87f64fbe46d35b9c92dbfd12bd661118645897cf6d96e789fceaf547dd80c827078c2b84d4a31c5b84c4b73e7cfe3f7096551ed4ccba30929cb7e3ac235d81ecfb869471cf9647ebb70b0eff53d84cf994c772a0cbea5229bfd8c71b89465fb54a186f9f56a259fdb56285ffe83830e7d53fabf7dc4386fcde27d8e7e687949eca573987641736f8e0f3fb64465918d0403b3edc937f6fb8ce4920f852b83e259fc438da252097dd43fe30ae2ec0e12f1b848b8e63d2af755daf5f8dcc396461e71ccb21e75389198fc622a0857fb29eb33776a7db3ebe2f898f66736bb262166ccd)))
(br 87
(pk 5 14 0x20999580b89461ea916602ab857cf94a2609cb9c457344efe6ccc2ff)
(br 109
(br 173
(br 152
(pk 8 36 0x5935e33f35644ad969b0e3dae977461d857caf26bc2c875c94b8fdea1f2282d8707b6f4bcb778ada81d4753d26966ca6bf72f31960359ff00e2cf182b8b256031da4f6c87e6b6a452dd47ecc54f42c9b173a78a3137359f718999b72297c826101b8c3bff7b34bdb7b6a291ebb74ea5ea9e92462f586776d7a185728c779f01fd9d28452c9596eda8cd461b75c7bff6cbcc94ce8264e3735aa784c399e6f7e81d4de4f719b2eccc53cb7245ebdc4e992dbdaf16dc65bafc1d4d4bb2c763dff815d9f333752a74d338c6eff5922e8c164e984b2973587f1)
(br 112
(pk 9 26 0x18adb8bb0b1d925fec77949f6bbbe2de397e9461ab9df970168a6227ddce5949f36e6175adf61c1f67cc252cda323c9713bdc39bbd3cf5b2f880e33f344cc7e2b278a733b98e0eb947ecb78a75b88794a2cb6f65fb832c7bd6cfa9eb319609d2f296663b8d9f30b852f0ae167ff4ca5ac6b245f493965205fdc9a067712059349ae0bd9a5e3ad9f6be392b80de2bcd64d6c2182c20e7b3e331cc79aee4baeceef51320c6d7318f341377a538afb64612c83a8f717054a7735d1c31962ee3d2a3cbe0fa19cc828b7adc2436131c0cc777718d31cd845711fcaf594bdf5b40f91f465b02c0612c74327c4ad728d7c922eedfc53c5658fcd6f93dd46ac42b9a1ddf189dd34e79f11e5dcfb2cee035ee5f7dffc3172cdbb95b249f150cbfc407ffc8f9afb9cd06f14164103b2c8a9d105dd65ecf31e29947eabbee949e57565186187ffa717e929242667d3a8f2cb4abe4e9dd8ef143c86efb2d6643f9b33)
(pk 8 24 0x1de7cee8b2cacfb08eeb70132c1cd6395a69acf9ddae0ef7c5dc34d250dcf50ea8dd46e71d0d9603f8a34f3f52cde8b4a2283bc5c7079cc6383d16ec0f770e662b714a1ee167c6ea94a57c77da8a5c77b0f68a2c83fdc2dded04a7bf5c2b304518ed4c2f153a13065f7096eea710f8e5db9b7cf9f81d63f181f96078ae168f10f8905ea610967dfe705140697b2db2d782c27253b94ae2715f67d649ace3427a5eed2fcdc1f639e7f469a48273f7b76abb7197cba267e9a7df0625debddfe2e338ba81e1613a997)))
(br 174
(pk 6 20 0x3be706fc4e37a36def5074763734db501dad2f124e21e97a0deb76715952bc54d6580ff40367df362609994615289)
(br 112
(br 111
(pk 7 19 0x7acba29e8eb128c4927970492c3c178a18ecc80c48c3cae231575570cecfb7396b12c92e8c49f0912b83651ca5953d8a256ac59f5775a180c4ce5f53fcff198c6ca8609fa927be3ff6eac5c4f286f576d1cae08992453f961a3dc438aba7925ed5aaeac40fc98e08980cf24f96d6c558a18de52bffbed336e13d7)
(pk 9 28 0x2ce5d091740effaebd616b4a01aeb1326f29e4d3141f74c9bfd4dbb82378a7f286ffd1fbca5d39b0489fdba4826a5ac5c98d5aebd6fd2c93ef27a99734c3570d3e0cb83d76fd2ba60329e1e8f23c5259779b1355c15fcdeb18b93df23cff69be6c25766101a9ee0ba69303affdc15d7abd6b30e54bc92a7ace8f039a6d59ad7589848c4b39a1df7de292647cbca43bd3c94a50193e149ff1e59fb9df3f695eb3d69f6de4983ebaf5c04cfdff4a167ff13becf81e77134ae978eca52c83935264907c2cf2b4c1605ad9d341ef149b4baae95cbcd89453d1d9c1fde25d8577103f261378b4fee594bb4fae8f9b0f1975cabc78b2057e53152b5c2905aca8f12309d30f725577ad2b93e3b6b8fa371f93695cbcd8ef88a7a76d094a5f705b84ee0949395247f5670c43016a6559e7d576dfca6b9db9b7baccffe92418b08910f8963062b3f2879670f84ce57eaec1d7ae592f2cfee4325097c533))
(pk 8 27 0x977f88af6cf964b3018fd1e3b098729742e943f333cb5c624d93e6b209f40659fd00ef7527fa5d76dbc1efd0f7479f5840b9483e770b3a2f8a3ec37acc552456af3e61d1a1d7fe30dd63b49bf9ffddc866a95fa1bb69655d9951e59cb39d61e4329e8b298924fde562952864de35752b2bbe13c37eb3f2e234330773e198fdf51e3283c993125cab39d9758ff7d6bb15e297ef1514fddc866767921cbebc86a97b25c570dcf56de660dff4c4e08a4379fb4f1951e948eb2fd1e1e30915168f24bcc4ded76e5c5ed6bb3dbbf117f2ea95de5830d4aeb95676dc6e1225433f69e7ea7d96d7b6ae3099eda60c5772c83e3f7ddc29de2d589b6b17e8b70a75ae628a3ade280c1d218aea51d807cdfca4bb9566c4b7618e7ccf968b3c67b09cd))))
(br 105
(br 161
(pk 7 23 0xf25c4b75b85d30bc70c816cfc59c4dd570dd7e85aaf8efbaa7d667c6fb636b76db2ceca167cbe64b8ae3ad192f2b88ce7cb08de77e358d72ebe1898fb9724be6b01078938d2bc501c8be22cc92dc87b9c4607e5b92972f94aeda057a5b282bf8a1ecb3317b34a4d6250a5fa2413f73c5db2b)
(br 169
(pk 9 34 0x3c0bc37281fb9e25d6e887c7c55d84d9601da8cb76376da74b21978a2cb314f44a1976afb99ffd3b69267acc60db9f7383975d9461f14b29f82cf2e7db697a2c0e49beebb7ec33f42e4ca33f08b37e85cd0ec8b6f24c1f1d84c5985dc23b863183df7948617ff38fcb231b85059612c7bcff185a3c8602deadab0b2dc6133d966628f3e9dea4e224d94570f37fbc531658ecf6177e26cb28b386a5d72ab84bda078744c984b1bef9b382f607c1b859f6e5295927938fe863dd0990e2ca5bdceda6d463f59740998cd7aca1eabb8a2cedacb0ae2e184ceab84c2e0b87994a6fbf16aa65c10ee539694a5e712b6c1f36ef63d8985bd99ac48f143d1be3d6f6f374c920f78a2e890c76eb3832ee45f94cf84ba7fa6b90b8b3077fcd6f51ee37d2f652ae49594765918aeb2514a0ff2857cb07bf5ba6ab927b959d6565a2c9f6e83d2e250b89bee3085987f09ecc570c21f1e1d653d719db430f3aedd345bf4822b96ebbee352249a95dcbb72be9ca8d03292d6624e270585cadd52838c2131be09b12f94c431b38c15d6de59c3efd397754aab8973e739dc32b)
(pk 8 34 0x7130915b6251b4b724f10a4b2f66aba8d969d1141f7e1b92db56cdb79667b3a816cba503d4a0bfd1b33b1df6cdb507cf65983d3a820aedb20bb91636bff3e0c694dc878c65d092cd767b4ae05ff817297997cd615e0d1e3d9852257ac2492d909ebffd65aae7b2cc63479f9b6bb5283aff021294ae30aee14967c5aa919cba5957dc4ed0f0cf0e5ce1167cf8e39f3b0dfd4920b20974eee14b966cb295ca5df143b83c30dc7e36a2dd3258ae31b6f21aca2574d5720865c259b2c3c6112c7f4618618903cef3a79b897c26e352a8d06ff55d963b7b34e94a4bfb832f8aff7b2b)))
(pk 8 28 0x1b824c5af5f85924b36d8086f4a5fcd54877039f00f14b83e6ee5e2badb7fd3f75e173f4c4d9a96d44a45890ae414e80ddf41b4c0b0f0dd4a129a4d6ba31fbb5c704cdacbbd8c797129caf6c500b1797949fa4ba2cb374fbebb6dc5f25367cc13d71b5f53d9a62315c7aeb8b82e1ea3092ef97dd37e967d57580c2f3411a4857e505724892d3124de481315c07da85c1e59a8c2cd9cf934dabded8bfc4ac8b15b2221c9920bd54ae35630aeef917b62498fc57f))))))
(pk 0 0 0x0))))),
(br 101
(br 137
(br 151
(br 166
(pk 8 23 0x14621e3a6cee6a9f86a499ddde6b2318444c71fcb98f4451a3866fc591f8ea46e486799384c223f5136230e85fe4a9bde64d8a8fcdcc34a296c6e643ff55129f75964c5437b0754e7c8c3c4ac552ebf0ad54d61b88fbc1c111e83f6eaa856f66bcbb54a2d5a71ee2cd7250feb4223a9c97b0f41d15e53926b370ac7e7b0f4d4ef95ea8b3cdd5bcda3cef1eefa63de3f118b1235f21f724efe218d3ce0a7cbd72ee8935624fc309b5d2ebf1742823712ba70acd454bf55cb)
(br 117
(pk 8 29 0xfd44ad1bb986e0ecc9b5ebacee0fa95ea1f7509115875f3fb88c6ebaac63f6b8cdaeb53daf038ab8f5eb4684e8fbee0f9adf6b89eb92ab8eb2df4a73cb196be776bc0eb3aeb1f8b8319facef319c5a93c56d7551820fc0ebdd823755dac3d5379cc1f11f107e93fccbed7578d7279705cbb8e155c637129f9cc62197b0bafe78a94af4b9c1175622d159d4f6245f0b98e4e6bbd8f9e9fdce0dd6f3356c22f8bec13d61d18a8dab1ef1ccc98c9f43fd72e6f8846f45f2eaf4ce6b8fcd7c74f94636b2d8e70874a3bdc5f612b2b13be56bdd2ef30acce0f0c11a393edba2deb138fc47f309514b85d8e37bf)
(br 120
(pk 1 0 0x97)
(br 122
(pk 5 18 0xdca22e86cf73aa4f7aa9c5679ac87af6b3c797d960b9eb0caf6dc445a3f)
(br 99
(pk 6 20 0x39f8f5c67d7a85b46bd1e870fdead5acb5c1ff18ad9ee7d4af8e47fca38eb44e2d649151ec7f2e271eefc1165a9d2ef95f88ef6615119)
(br 94
(pk 5 15 0x37234761eb1cd6d5a8b5d96351f8aa9d2e55)
(br 103
(pk 7 18 0x146376e83e05deeec73a272be86e7d5d66163a5783af26b314777b0bba51bb9b83e23e388d5905d8a63c9e8b11bc6fcc7513bb8aeb4ae0e9acc5e33946a8b19dbae3553e75cbe28994e52d5f82865351664e640ef91298a2d42d93daf28ba6d65f152b28cb8315ecf2d715a2d366b0b56bd2795e1302e5715f3)
(pk 9 34 0x73371507c3d314be97144173b6bbdbcdaf51b2c9745a8efc540f88996ea3983acb2f895ae2b09119b25f8e6e3982ea33b1cf2ccb0f97447a715f50f4bf156b022ebc4cb598f07928cad1cf6f587a51e3964f9e215874dde98f74e8b1cc57279c47b13f5dc649ebf1eaa5d968fc3db4ad1c47efc54cd856c53a9cbdf2bc2e1596441237b695e3272b84b4fbd12fc3a2de0ee385a72bdb769c2d8b1ddf747b6e1724dc4ea8be332c7e670af47398e6327965976225dee8aa2c3fe30ac3a6a1d8ef7e1771984ea8b77e5cf96eb2c542e0ea2ce39716a892822e259311ca26257c8a8b57c158f718b2cbe2a9716eb8f3192ded7168adbcd8cd9c78ef5a2c1d35e8c767aa8da64c7b5d659ba1be5f04411719d44a2d05356bafc565f309f8a9b85ae51295ea7153ab5838472b0756a177b19cf2313e42ab18b32b3a4f7acaa7325c65ba0cde83ff38b2e83ad7b2c26659960ee2371fdf87edd0c9ad2e3719cb2316583bae2a3cc572f4e72a8968a3709d5ea596f3695ce68b07d736a233865ec146223e58a8b4d40b1293ed5bbed74ae2b1c50ca4f0f4b26e8bb5ebd01cb4ba6b65a5c57db41544c1c557a751b85d2ea2be8d))))))))
(br 160
(pk 8 36 0xe9781483b98284a4f0f486ab82794bacc65a16d103ebaaea2f53f88f67265758a2f66e5d6ac147b1271319c515e61af8e7c3d2b0dc332189b937ae0e9743d35b5e13f90136d86e9e1d3c169babc2d3db5e457cd94ee61e8c653d1bd0e653f1232282bccfe1ebed7c2d03d18f90537093145c2eb705f26da31b3dcb2bd377b432dea7bcce29b2e83a49052f9a89c28eedec8baa159984f50d2f51bd4442d63aa83719ef01191c4cd61b33f7a56d774caf08e1d63c30632b3311c65f675a76ae5847a72a91a49050db1cf636be48aef2bc244ef30ccb835af9324d796cf9b83edd11e1a5c4e1ea895)
(br 166
(pk 8 24 0x25e6e6b6d84f0fd0de657c9e8f92414ba0e90d361e9ba3f2a0acacae3ecaaf8bf16f93ddfc415af51359fc265f374a890ae58b32e11b6cd6336d51dace95c7e23f167d4bc3749ec2863ef0b6dec3d9d854b955978e1bbe679a57370f5ec1d2f9c619247b0a1b999514b8ab2cce3abbc6a2b6ba9ef319cc7865797d96a28fa5e0aa649e2a5d3311a3b2e8dcc25f7a83a49435234624fd519b6b92787e0e377b0aa6c79799987e7b6ecae56c32f9ab963d8dcd625075965f0cae533e2051fcbfe6632180cb8975925dc494ba2ad79ad96494737448049792f0e8a97cbae1f299651f9d2271610ff1c86f621f1073cd251f4b95856c755a7)
(br 117
(pk 6 25 0x41bde3a33715edcfc62d70b83a82cddae7e5533b5caf7097b2e6c8c4e20b22db097302d4ce23239ae946af3cefc11bd8cda8dc65d13af764619e72ecb09d7c1d)
(br 175
(pk 9 25 0x19bf3e51a351288d2b04b63fb2ff1dafc4675e9f75a3f513744c27330cca6a2af79856bf2352f7aab575aa28bea3d76c72fc95d7e248efaad5c1a216a4f9ca4a6385824ce383cb4fba13d3faeef711c281405f2895155fe4f513617e611e3c23a246bcfec39d11ce3c410a5979a9e4f12789058b58a3f137fd66dfcc2571a4c77bf72a9d44ea3b1cc64db8e6ee8f88fec19b31127c5e8e8a3db98e739be755d80f0436bd54516e4a3e4d8ed6f07e670da9b264ed8cc76f309b73c7978386e8c27e4a4f8589b1fc7ce33ee4f859ba771901791d88c8fede79be812472787e23978d7093e57558cfba295de5c446119f8c591089044a8b73288d932546ac646974463b55c2e3f0399c73514f36468ce518ce7e1515ec12ad1985d7c05dd22e88fc8ff588ddf08fca0e5f3cc4cf58b8cefb2bc6b19df6f36b9122f998758edcaa25a542a2fdf72a131697d5add5db92c711e9e3c672bc665d6a8448dcb)
(pk 8 30 0x14e256e9245afb1ef89657ea6f43209f83a8f057c48d6eb9a573e9ac97872bdb5dcc337f2bf0749b1a98412bdf1073e8336e6fed5918a73f1ee1bee5c05a7cb2b446979f2564d8d4a74be3d2e170fefca7c892f966b3b0a71db9a390f89876f0ef8c7b29ca733917e6fb47d7e1d9594f2ea44c2628383a250d92688e6d771d532d740729d1ecb3b4313afd5415afd3cda37db1f13151e0beb89ea5e2d513f9f2aa38bdaecdbeba5ea2e4cfe6b2aee84dc69712077709adcc1d2b89bc499fb569c3516af4c295c464dab57d8c5cabb569ac9f725c2bf0b2e8ab96c8a5e196ab4f1e49a3))))))
(br 68
(br 127
(pk 0 0 0x0)
(br 117
(pk 0 0 0x0)
(br 122
(pk 7 29 0x4be7f7c75b3d5ef15b71f9b5f933c7a6cd452faa65bfb2c675123b6eff12598eb77cbe1ea99af490b8271d57017cf15b3e2d4df15b7728d4227f0f4a6663573dbaa54d366ff6dddf738eb7a87a11130682ce66b0d8edc5b95e9ed4b)
(br 120
(pk 5 24 0x3be5b82efa8925b719cbe14966236ea4f098cc3d78affcf74b882d2ebd)
(br 113
(pk 5 26 0x2bcf0b52fa69fc1a2df1475aaed7829ccd63b0986db60b71096e4f6a587ae9)
(br 162
(pk 7 34 0xbf11c152e93066f4378b718cc7603ed213963f17e6fb6546717796561b789acb215e71b5fe1beea6483a5d9b0ef5a5c7ea586fb525fd4a925c4d6597397dcdc22f8f4f6e934c5a59bee1b51a6b1caa0d)
(br 169
(pk 6 27 0x77caccd2b8c5346ae52fc491c13af6ebcf3c19e7ae9ccd6678f4cf6cc363b74835b93da96e20abd)
(br 183
(pk 8 30 0xdc91a3f0ab8f669040ecb2fcdd168f2b3660503e57fe02959adb53ff98497fbb02bb845cf8d9cd3d8fceecb1ba6c3495b8788e77f79a2cd9b899fffbd3845fe65c5b656b246ee4b5f34e635e1774fe1bbb817e41bd9cfedbbf3ff6a51713ff98ff4da49ff4b5317ffe373687581e95ff9adf36739b8a7b6253486efe660ffb6dcd3dc4d98fe0f9b37fcbc77bb47cb9551ba425e286c1a55)
(br 57
(pk 7 30 0x1fe56da84db66a26b1e89c7e356bdc6daff84b698b04f369966e67ccc1ab94b77acac5aa5b2c4eda9a545046cfc50aefc0f49259f3eefc5b2d916df889aa51ebbef6976d8da88bb65eedcd3f57f0907a537fa89e2d29a5b637bb05bbf9acddc47e7fedb8c19fff385f6e5c54d4b4bb8dce7b1fcd1ec144bb957486c1a55)
(br 167
(pk 7 35 0x18ee7d4cacd6a50ade54b6bc4e541b9dcaf3855a63957b1767cf81d916dd76cf753d96259acd9dfb6cb22fca965b6e76908ae10f774cb26bcfb2f37877cee5527aae578b4d9b5e4919a9965b735460da698b4c526c4b4de729f8ad58fc2282a946e9a772bea150f54a5798aac60af32ca8c6e9aa5bd84a5cb3265b50d834aae9)
(pk 9 36 0xa67a499f7ebb33ece37398f3cfcb358ff15a571a96537c565954d6db09ee574c627f0f4a6da99897cf6cc55770ef9e7f7394ce66b0687af56d44db9066dc939379516d596d0991cdc8e64bdf1cdddb719c27b5e350914a3709ef663f29785fe8b4d2dd1feacf1eb35fef97080f9f6d47a72b49344de526d1e4fa951f1b8cffdbaf33fb2d577054c4967dd8a5f51f9a52ee482bfce3daa6be5dc49124ccaf35268cdb50f76cacf933fca39b6acf96adcb7627366e0df8efb6dbaad5c24faae52fcb935f9ca59922dff672b0b8b6f3277c928e24dd94c6aa27cbb84c04b445b84a1c134fab567c5a56bb3c9eaeed7848d26615fc9376c670b89d4a350124f4c13c566e4d9b9c9b4d23b8292134bb4ca84d2a92629dc2b2f4b0af8acb6bdf2fbb92a26ccad4aabaeb2647eff1b93668df7c9fd2bb6c1f2acb5d6f147a151215333b83f6db2df2546d0a6de7c0a998c4177212a24dbeeff5d7cef31e295da98a9774a8c6e592bd4b2abd873a6958e9ff9b8b544d33f8ba74ddeec0f62db317e963d4dc67b53bfe289aefb6159dfd6542b2e0ccabda8dd2599541b7a1b)))))))))))
(br 135
(br 112
(br 162
(pk 5 11 0xeee5ff6e4fecb048502814bcd9a88c9f3736639f39b97f9983dfb)
(br 99
(pk 7 25 0x1f6a6dc8fa03e7cdbcbe315f24b226cca69b6e476468fccde46bb33eba11debad5df7dd9f079a3843a8b67deb79b89cdf7ce3d1acdc09e3567e694c6fb66d9366d0d69b39cdccce7770cfc54b86d96ee126e9e30a7c4c9b75ca60cd6b978af9cf)
(br 176
(pk 6 20 0x11e9535eb07724f6fe67c2817fcf5f126ed8a6ff491fccc19ffb2f9c69971f8fe53dc8be0bf23826b9e29b2c6d2bc588d4f623398fdeb7a9ad9ff63fb3d4afb3d89)
(pk 9 33 0x6dcfaf3376646f666ccd232f9f8a5cf176a8f6796767fd80978f2a3e37537a84d9e2d7c95e71dd55c660a9bcad709edc84cfa477f91d1c502c79cb9f04fa79ce3260a7c44b7a8e2cdf366074787ba6df24dcf23cb7be6dcf582bbea6333ace707a77cccff12dc5360ae495ebb5378abdccbdbbe53e3987ae51820e291f3df398eb09af4131ef08cf34d4dfc6e47aff1f703904268fb93df34d4de2aecc27309679197a7f73853e2cfefbcc7f4f97b999f75704c7a55c5af9268f59ef327cc2bf0a627dcb8dcf7d96f151ebdccfbc5333f84a5dee2c4fafd745227b7193ee765bf8cc0a67350f667ce08fe68f4d6d72f9e50ffcc6d708077f8f51e6a46fbe5ba5f1b5b935b8bee1919a3c82cded212f14311a81dfc9bb630be424af07bea536db72d31fdb7b51fe5ccfe78475e8bf9f704f23dfb49294331fe94dc3cfbffe3d1fdb65d47b483d2f86676e69c49bfe9b16c5f359bc6649b47c663adae5c912ce6dd1ba98d99347af56d9846a3f3dbe5b93f8a6d35f850172cd3239cdf2f367cf6e13682fcd5307a8fff83ee7398ffecff7d8c776cd734f6ac60f5fe666081c9a4b1b4149afe92973b))))
(br 107
(pk 7 31 0x5fb72ee35b4c2dcf0ebfb1fcdc6d91ed3cf8669bd76d4458905af19894be120a4537141f45aae7335bfdb97d9249bd966785c66fb19c5abd4d119ffbe7a9c69b34311985b6767d9a7c4fb7124aec4de4d82d2c777da183ee2696d859ecab)
(br 97
(pk 8 28 0x4d3d47dfdb749ebd1f8ce3567cc2e2ff4d2ecba36b2c6e6e76c73e231066546ec9b6bc4b725359f798fd1e61717fbbd9c4f8d4dcb2c5aa3b633af5f68f9df2cec1d2defdab19c4a35176765a7d6bb849afe1deee9437da9f23b3bb485fbf01038ddb93bbe789b919f3e16c7c4d6e5df6ecea607bb9799b9fb01c9cbdda8f6d99c4d9d2fbe3bedc849a6a677ffcc1075e63f07cf6457a9b326f2ff3cda87e5dbf89d7b91f94daebc1eb4ddf1295ebd3e4b47f7b6ea96cf491cdb9048358fb72073736619bf0dfd41db94c37ffefb6ac19a58ce1b5ec7f250f5c2165db6cea2d3db84c2e648d2e8fc0e12ab)
(pk 9 29 0x4ea603858777f67d0cbf3ba992422c9f723b9ae5dcbb87ad5b2c16f31bdf925c3c40f6ff6a13471b33317cfe9aaf0ea1677123f99f6ce963388e0dc62238ef727509bf9b9e115e926e75ea5827f3859ce666dcd528163d3502c025f37251b365a68d7c52694c536e54af5e23778a127f69b3d7ed7ee4be6b0f558b563f35f96db9eb30b961acaf574c922552c14cec871c53a932417aa2dd327cbf9aef8954b2bdb31b317f352f8b1ddd9b977510943d0b7081e859afd8e50eb1d36a3d60e0f737b6c4d92cf2a585ccf99ee5df6ccefd12bd967709679ff5c1ea69a60f447bffb07b4b78a5a0f4cf849e276e739896f565b6ce724b2db613c6a2356355c1f9a71f157b9568e369f744ee12c2c24667f7b08e2d36dfcfaf35f1b545bad7bd6bdc5dbf87716ff67b8fcdc37f503f0c7fdf97f4a93ce6f9b5eea23f6ebe5b574c7a55807be79859b5139fccc3b6d46e3fcd19d2c7f29476db1ea48ce21a947a4d9046d3fbd8d99a6861fa4f8a4d21a983d699ac1edd83ea2ef956410ec3da57a9379c3f368a66e35f8a67f6a2994ba2ee1aa94fabb1b9ade2956efe59c5cef60bfbbd))))
(br 167
(pk 0 0 0x0)
(br 162
(pk 6 28 0xfe477cb991d9b7193ab8d96bf5eaadea590d8ab0682355865de757f568d4b2fb2a8fe8b6c11bd2abc73664534c0ee745bfd1f3487a53)
(br 133
(br 103
(pk 6 26 0xefe64a6a2d1f97c35136af545693c4e6adb7bf18de502fc9c95db56dd1a89c5a04adfb0b9572d2e55924bf110a4c26cdb5)
(br 93
(pk 6 28 0x32c560cca5c29596dcee8b708cc8da2c5ecdaf34ffcc1e96388db60f94cab0caf11d566ad74d9ab5e6d5)
(br 151
(pk 7 32 0x185ca5fcaebac5727afc87e1f3ee1d3e68e188c4b65a4f95dcaa2efb5e310d4ae4a7fab5d7e1ff0ba61ffcaed97fe3d59cee972190cac5a9ea589f38e895cb72a88cbe8bcbe48c29772abc7a8b30d2e5d2b3b9d46a5a17782d79e2f2be4f2e488c4bda90d961225b985b5725af1bafd821705088ee1ed68afd5)
(pk 9 43 0x272ac9226c9700b05df6b89d64d5fc84f18acef6693ca635089bb6f962dfd5c20ab9670f8b2eaf0b3e2b082b2cc076f3e4bb666d9f9de180574bff32287765b6e5dc95db6e351c1863f725f25300d174c927912915b72b088b31a89d749b7e6621abde6450139fe4ae43378a2af2dba35c7400e5914927cf0b823f973f8d4d3088b8efcb926b41bb2e5d4466110b8bb5a5523403e62b91a9687c974ac66469a67516afdba5579c33febcad06cd1d74af65c31e82cc8f435db366477f915ba1be59d42ef30b6b4febf2af297e4bd69b30887adb435f3c50ca9700ee4f0b2eb4cbdb0addc4995cad3bb6c2ec270b66354d330af94e11e8ae5af2587fcb80407770f4fb9fa8959a6ac41facc5c22bf1ab6ed58dc2bcfc363a1d32b1fb6e256b89d46e48f4ea550b8ddffca2cceef15ab6dc4ee51a90f3e177275e6da2896ad3fed40f76baa1c3b637da85))))
(pk 8 39 0x1eb1d7b8f4ba3391a1922be5ce553d9e462cb1963d6ce96da95e1f77f2cb8534d7de5d07b4b7cb92c7249e4791e44a7b2e91db7071463d08bd47fe66b2ca683d3384b2ce3b6636b9fc53bc28da8f4ec2ebbcf22d5f8da87e2915cfb612dcaac558dab456973ba3e69528dc4b92e4d1889a592fb512e4e1a3b6894141c2d1d307dab5633b9ef42780eba128488b6e1f77b2a8380fb56ac9f2cbb91ef6e5797a222719d0c5a1ba755a3cd315ab5dfd23567dfe53)))))))
(br 111
(br 124
(br 125
(pk 0 0 0x0)
(br 123
(pk 0 0 0x0)
(br 121
(pk 0 0 0x0)
(br 117
(pk 0 0 0x0)
(br 113
(pk 0 0 0x0)
(br 105
(pk 0 0 0x0)
(br 165
(pk 0 0 0x0)
(br 159
(pk 0 0 0x0)
(br 162
(pk 0 0 0x0)
(br 185
(pk 0 0 0x0)
(br 193
(pk 0 0 0x0)
(br 87
(pk 0 0 0x0)
(br 151
(pk 0 0 0x0)
(br 175
(pk 0 0 0x0)
(br 163
(pk 6 25 0x5697b859612bd41e3956d4092a2565a28573e15dcb74bea2156cc2a061efdb6c4b3f8ed5a97)
(br 135
(br 107
(pk 5 16 0xefbb57ebd128ce475eb6bd758e2b5ca88627588c06db)
(br 177
(pk 6 22 0xc61857699b47934fa064f704f3f2ca46da9653500fd6dc97c4d1579a278961506fef4c9a881f8f41be14923511bfedc97425572b90c78aed96e7)
(br 153
(pk 8 29 0xfadcbd5cea9ef10b96ea53c9fdc69aed1ab6a5f09861865e82b0af5f23f5d633bbe5b8ee1b88920bb7028b9993e50d1a05da9b73182ee1350d77221a4828c38edc898148d11a468b02b485c6bfe18af906ff0968734073b67deb7dd29580fc63499a7d592fb8b59f7addf134c42beccff12b3ec0c11896e703959371d71894d3fe34d9c61dab1d6f0c75e16517e37249a8a15f096ea5019af3b36fc47e4dd5805a44ae3e2498c6738df403bf16f595ce5bb88fc764a71d9ce3ed0c7b56cc3688b0c6695ab1b5cb72dab08c612dc44d2b309150c672de83c76d7d4be2526b8cb76d4c50a44b716cdafdd1f6c7cfd1)
(pk 8 35 0xaac5673eb84c10bdd896059add2f849776e351198e290279fc4b70a0c6339b742e5d6e4be62dda39b7007c74d63af66fe4d73119367ae5959a44c62aec29709f9b91eaff765f11809366252a7b86e71cbe5dbbe498e9a3fbd0c4ba0a8f6de19f6063ff384f73e8fcd30c467339f725f65f1385b9659fc463f39bd4ea037380b89621769b7698adcb9f1cbb8f9772f02ade563c203235841ebf6dbc25372dc946f984670bbb43f3518dce95c0bb96ebe412eecc71cfbef98fc4068a093c2fda1b771c26232eebc49e3eb14e11d6625ea49ab127124f2b5d372278e1f6f75eed01ff814bfd126b66389c535b7739b73991ac2565ffb768ce31b74459368d2496f5954a8633b74c5af36636744479f))))
(pk 0 0 0x0)))))))))))))))))
(br 137
(br 151
(br 114
(pk 8 25 0x14fae2e63f76b5c93613088f24d9ab56057c965159f0d5b9b8dd60a4d84cb224ed0508b14237cfd917cd13f1a176ddda597126cc508b575a82ef95e8298a124f73bab1967cc791f79472de8499c351702e9d164f84f749a065ef3838aabd17ac249b39946c998d088f21bf5653ceb04b14a7ee8a217d447518ce7ebd373562edcd55ea39d128dee16547a20618ae7066395774a215748f11d140f2e0f619278b7b6e0e60a8dce971d65117705ab05ce6ba03b148f01b579f0fd2e47f301c8ff21460f7b91c4c54a2351eaf401a38953945e619d840e172aebab24a3ab28b79b4d712ecd3d3e42c32b)
(br 104
(br 168
(pk 7 23 0x7dc6f1f0deb50bbd6411b43dd8e4da36df21fab89d4472549b823b13fce8b1f3164711f5daa2aa3b700e79c7c29713ad6afb8ecc22b2091a6877393e1224df15d11c54584e1c8f26fa80f16bb7130bb95885c73a9f1f396ed4447e985f822b18f928f5c7ce29dc120f79c55c94df613a6377284b58c7b5c094684a7ed72f7a2476aedc1715038b4ecd7516a96d23a318b4262d6f)
(br 203
(pk 8 21 0x8e26fe4a1d759f34f2ebe71e53ea2105baf97acf2312be898ca7944351d29e60b5dba16a2a24fb9d48b6bcd308b79a1c631f3efc23aac9dc0c752aeaf6391d57377295e312ae58ebddf344f5a79571c5710bb855aa6a8eb8baa29f28865bad74593ebdc47ab845cfdb430faf8e0df4ae41183ca7515c92a0cf588f45ca0b899ca4a7af5ca3f2375ca0ed756abc9f01c07d7cf9f88e3381da3b1eedaa1367df2f32e5ee3c96a88bbe2f1e8dce2f590c4c616d6832e216592f6ddd0f23d038f702cd0e9713d0f5f2d733827ae26ec3a5ddc304457584d4f18b5c715f2122e2abe7c9f203a2f50f41ecd1f9743f13418ab92caf89f97152b)
(br 210
(pk 8 23 0x8b38cd431fa2985c2cf87b9cd1ebdcee56c3168a82d7c137ade6578939d360f45a12762fb9c24eef307dca6b8184b0ce7f9519cf9f26cc49a0f4fc47862d4b8a82db73bc7c0f5babe7339cc6dbb845cda2bee7e57863f5b3e79bb8ee8816469d5eaf33ee8a591f92fa33cf9cdce7082f50f7e7e107a761d9b8c27e23bb87eab8be3d5eacb3443cc9b924a0f45f31c7454acbac24ee1d9fa1bee1dcb9cc5509a312647e5e8b75bb)
(pk 9 31 0x17cc217e5771bb0eddcb27ce397764c13514f71457f9c515fcf84c98d4423838b7c1d1bd42e4d8b482e1398cdfdd34d8e3e0fa48dda2c790dfeb1292fe767cfc2b2f8aa4f2c832e6758f11f5f09b94bb0cb99f38ee767cc41f9f23f41ade4c966edeb45b88cd864ea4f713dc907189572a208b9a6883ced5dbe39935c57f5c8339fb1ca33b0fd445a86426592eee976077ad06dbee70c89534e15f38bd644da5edbee9572cfb575c4af34a3731f8cdb5cb251e707b9f0af1cf960c301c4f79a95c6326d9f73be5c4ea199a24d3b35c571c488e7767c0cac60d4ae18cceab936c981dc49f158f37b84947d6254588d3ef440e97bd5575bc796ee7b82edd49e591d81cebe67a9758c965364aecfe3849ade596f367310ec39dc9947db7a6a2d9f3f0ec5bc1f9c5e8c85ccf9f88a5a39ba87edd04de54a1947deb073d55e0395af945e6e0b1c76771879c93f3e3f05d69b879f3a94063f7c83e36932fb8478bc2b79be426761dacb6f8aa3e8b6e82dc208ba826c104f3ec797))))
(br 99
(pk 9 27 0x1c4948f342f866cc2baf944864fbb1fbce54fbeb6e1b454235abbd7985d37fbc06977aa3f8c59717714f312e9eb1e114b82433abbb0e2c10cb9a8fe41176a8dab28d1a7e24d35c42442907094fa673d613238714c5daab9dd5a93eef96814074793cef76934baa3798fcf1beda03e3964ef385f448b761268ff8c9f6df5c394278b99d71f9de670b81c8eb824f9ddb70891e4a650651e4de32eb6e338fdae5bd11db5463f26c8f4724897c328f5d64da3e1beeca2b723df43f5dfc94f516b99cc75916d689b1e78ea7b82f52f93fc2e64b71df8e7c45a3c95fd4c2e2fb8b5c9e3152cb8451fc8fdc2076ba3cee317bcc22badc457213c589657d4bce18a9bdf5f7647db4b6b3e3bec9833e71c6d0c68c61f668f7a9dc2a032993568f91ed11c28d2f8c3f22bce4196d03bd9aec32ad3ba3d45cca2e7bdc09e241f38fcc29b1cc984c5de2d0a4a7838285c264bddd1eb25ea3f2501cee569fbd431254de318a317326ba04864ef34ba073d5379c6d39a8ca35a5b17c78629b0add8293f4131d9f03ab4cfd5ce5b24ee039fa6a3c8ff38da5d7aac9572e85abdb5457bab1b3dd64bcdf20985972b)
(br 84
(pk 9 27 0x39ef5eb05090b81dab2bc5de089416bdd7df2d704bba7dc5c578ca5707d7a0c9c55d60b95a9ce20773864563d1758f557203e4a57201f8c2c38b5741a6ce32f5360b0398ae093edbbc8a82e477247158ea2053282c2d527d68be5d26c6e136adafaa14f6378bd2f55c9f70b8af703ef58949f51dd2d2ef323154f51ecf85baae0b561695b6e31a07052c16ad651525399170b44af4e237f9049eb9a59336305cc81f5c6105b828f19b67dc9c716535461f13574263153627a1704f1d7a127605fe45a6b32075eecf8aeb199f01f5dea4531cca1698c7d7531c4b822cb3e1f136baf57ba6e8ac249ae37082c0ee75f70426d715a24611f75cd51bd4b247e38242dc4834523441315760e2a0cf3412b75d84cba4d372cab5aa4db8ee82d56cd709d4c14185b2b8c1e28f0ac1daa595f35cc717f91f5f2124a5135c5a0f4e0fb980b5deddc25f4bcd7472bd4497b84b408a3955f44f8952f1c50399cd5b6fc128b56ad705aadb9f6eb0cdb993e91a5785abe2b7a4bdc27d705b718c9f5eee8b78575fe4f90f9c5c39f3f17c4bcb4a217340b1f46e5a3247c12765c82494c23ef355b1e47cb10331f1df244712f186ed7cf807cb51d44fc17f91503)
(br 79
(pk 8 35 0xdd27cc94f708a0d76fbe6f47df27707ac13c937c1c7163462aa5e91b4473a3437ce2f5336dd5f2ae41f1995ee41ac84b1cc53740ecf98e7dd72dcc7bb0dc48e2b9c157a0395831250b1647a9b0acbe5931426a2ddbacdd18d5f0513de898ac7ad38cc7d717e57d501f2a8df74eca26b85f9c336ab845ebbd07b160b24ce1cf9dc3398d7057ba8964eeac4632fa3e116dc1cdb88345eda11ef1ae0f4e6bea8144c46f9f2be0bfb6f7b5c16dd2c9c4ea8b4191d2f709c6ee71d6a59071b7ef2b01f1c0751e7c2c79c13a7253f35c8e578be14670281c95ba4981b7a7188862fc70640e49d6317c2cbbef17f565c518580b8fab456756ba2867e57376128fd527837cc107dc25933ed73b9ebc60df09e12760ce2ee65b7deb6f368b3f03)
(pk 9 22 0x3fad93c62236bb74adf91d66e8c4ba261b8195acb875d383181d5a70a3aecee13d56f7cd5be95bcc975ae5a5576b82be13e0d17791cc06371c576863176ac2d5f00c3e16f3b1cf2e08935f6e6dc1edd9cdce71a2b9ce9f7aef82be0d07a14e0891526818e30f96965c73e406c7738b83276779d3170c9b88edb8dd76120a3b1bcad3c9d3316df5c6ccab51dbe40a7e38acf834246e6370454319eb7967a4745daec70defa5d66b918c5adb9051c27577a3e4557c9a06c71d9de6e05850acbbbe32bb52781c265d1775cce19412032d0c784ef610985c173b05a76612348f2e2fc185f9b7626cb8388f8e5db9826230cef1a7e09d38be1b6eb0fc8c7a0eb56af99ee76d4d9711b064b9df39d353fc8677082e0e737cd2803bac6d63b9dd3029facaf95397a93dab5f098e697a3cee33b6e070b89063477dd648cef997412b))))))
(br 160
(br 135
(pk 6 21 0x1f1cc14d86ed5119906fe0219b1ebd48a432b67c3202450a5f72dcea334ae8fb1c4f38fe6a0f48cc7dd7c8165c1c48d1e6852fbaf52ea2f54aee726df27f095f)
(br 107
(pk 2 1 0x26fc7)
(br 127
(pk 7 21 0x35df367f070cb56dbc93d7d575e93446596d9aea208d7bab6bb6edb0ca8897303c317a46f53ea3c051fcf8bde2a28fba99fed23e1a6fa64b6c3202cfeba88eb038c6e64667f1ba4c18be9ba8e8e29dc754f89f7959c07d718c13da5a11b8b5f544981fcc3d)
(pk 9 31 0x7088d4aa197dceaa6f83798cc9ee3365dac96eed20c8c13dbb3aed81a36e11afeb70bccc167c6d2abe46641ba9da0747b3e4570aaef35f4d9dc5bf38378d4aad588fae49fc20de470df7388f73c3bd03cd0ee6d08cbf349b198c45df04ac7c2cfbee6bc79ae0e7701c8a9919892aaae3520cbfe65606a6bb49a365d9cc1dce770a0e183cde232b479f57639ed80fce55c728d34194c97d96f35f93eb557a2d31a1308b56d719a0c8c706eb750a3f9fb2346708b5ca7b893b2856d7451279f00dbac56e49f5ccb7a6bb4dc563914077cfd926d72f4b4b2244d0924dce571abbac837523f1d3601cce4ae1a132e8ccd58901daff61705a25f77a16b3faa7288ee9c17caa7a1b2ca3e4519a696fe739df2757d8b32330a7d9c1e73975cbb757682e8e19f75aa49b14fb6384845ce2b51f7946f52c86f3a81d8efb41a4f77a3ee7f30eda8e0ac5dce475e8911d27fec59906a264f11eae23f6be42d23c822b7ab99e45997385a8b44a2515d96a4c76897da88100e7c51b98ac630ba3e95dcfde26dcfe65d85a8e93cfb0cb9856c50b63e15a654615f3bb435f3075f37))))
(br 166
(br 175
(pk 8 25 0x1d53dc9ee772345c8cdb895a7fda8b63852a441cb73ce570ad324ae8a03134ea0e8f24cef1b584332dc510e95ce29a33e480ee4e1c07453e9198eede5180f2f191c41c27bea5947b6f013eaeb4afb618ee55d63561018fc8e037a1c253091c1d5a6508ac2392c2ea318b91623ec5875fb59778bed74bc97a4d5a35193f84631bbf6ce4b6f1cdb0ca642b2fc66cd6fb6310e45516de3ade64f7498524ca2f3957e35798c62b07009f483073f93c11a6839b8a831720a95de6033b023792bef96126cdc51ab1c66bad7e95c7e3be7)
(br 135
(pk 6 16 0x36d06bb53d5f18bd62cab70a70891e76d2f34837d1f606767d9f93774e266e70dafe0fdf5168f3088d459f61a5c3bdd2de7fc7)
(pk 9 30 0x8c7d3ff25c38ebd432cb5ce488cadf297847b65b828cc6d87df4233e9fcda2570fd198e14aa914be70f39460436a9dd473f2669f87e2c5de07f51067d7f393c24519cee61f6d0cb2f52dd3546931b603c1a9cfcaa192dd35ea63f097d168f6448a333a926314d92bb0870919f5b7a6d441535063d1f4bad753afc9f6dd8e430a5f99cc71b77486db310fd4e6630cd06f3edcceb825f60d254186aac5e4badb8c2199a99c330a19d3429e516e8e2dc3b2321cdd61dc91fa0c638e36c9bc4992a1be833f2d693476dba736e6ef28feffb4a7234a720d830d3cd8cd98fba0f4cc77f91346f95c763ea0cfc37c18a07634c7ac4b3ae57af40641f5c56bd4afca357da72bc6af4b7537954ea11860a49e2b24f0a33af83b1661959d5dbe62e92bf295e0a5f19d7a667d87baa22cacc723bfa440d11b8e0a2e486be8b162752a857deb28cc3d7cf3f117de6a2315f82bd5cafb28bed1f5f91ae50a5ea31054ae0fbccb23d047c48e8c5f60b0c3099c8aa2791722c56577bcc9bf656717738be82b4d0995527eb91868915ea95de6dbd7bb5cec753f0761d851195834248af324c4f4589dc7f461df249a9b1da1ed18fbf62b96ebd65f7a8b173202ef7f03)))
(br 169
(br 117
(pk 7 28 0x4d3d13267773bb4670bb88d595c33cc94f3bb026ff5ebc185619f5dbb2782d5fcbb3e989c48c6dc95278c5ae6e2f5dd5a7cf98c6894679fad27dd63e5e6253f3988eb18923f6bad673fb8d46f3d7279aeb3778d943f3888fecb423bdc23398688673fb5d39d76a33f9ae462d7189382dba18ce158bbb46318bcdbac524f97)
(br 173
(pk 7 20 0x9b56a09348c71795a34627f1fd450cf37b862bffacf29a7e61479649b5bc3fb2826761cb7b9fa18c57e1446868865625c61f98a54860a47d3683a3116fee159458a9bd2e2b129dd1f308ec3fe493615c1a3cb3e60d76e27d6f2c9851e1dcbc23e0b9230c1bd98b7e45c4834d9eb0d44828b7b15c916929c5e95c9b724765947b22e3e66de737737)
(pk 9 27 0xb5ab24c6e37448c45cfe4670c31b7c794891fdbc4aa9b0b48ff328f76954fe83318760b4c63ade63685e3c1f305ccb85350744e10297d5ed3a2c9b4bd34a7dd3b845e31a3e30ac8cd9de9c8c12979d9062e119b95447b6ead18e9c5a3ba243a33fb9873374b26e8d30b842c0b4ee4f9720c5dc38f51537a2c4df1a79b4ae9927f2a3f0ee6e4d9bcdbd99fcee18d9bdaf4ee64b24d8d7fb2387b85d45260f9ecced35064639537c8f8814916467f7360893e32eb972ed06f92a29beed16612ca3e735394de29f95cc8ce5ed51b8de70c978b7dd81f713b0cf9bc60c7cf2e51834de0998ae645916fe9906d15b92838bde6c2b45a9df297128d784dd11c4c5a8625fb2de687732e2cdec119b0d62cf24da0c83459cd0d2f569dcaaa256412c9ed717848fac70bfbbee566f168c13995bb76f8b78e7c27f4beb99bd64f961185176507668f8af6e23efe933bb37ab413732b536596bd188d3b8e6c3a4cdc29e945f63f959a9f2dd25288b9ebbf569b7d7185f6ee128c74e12bedf231b147723e1f2d29e5c72cbd762b3bc3230379ca268fd19554e0a2cd68acc54df3b8ed2ea2d7e33f07)))
(br 175
(br 79
(pk 9 24 0x6de2ed058c6e48168eabcae1b3fbd40e11c0ed7f58a64c34f4fe453f1aa33277497b56a27fbac06b741fec7a859ba0e979fd8a4ae6e92b85a5e629dc4a88b13f86deafb03a7b80fce93d060d4e2b6f4c91292601536714ee0e04c2ca64cbd16677431a899b3951c724da73c1c9e098a29ee0f1e49ed5f113dc38b2bfc81607fb3eed7724ea05cdf011ba6a0a0e6bdd817564c9dbdc5278cc5d7ca20bb380bcae27bbf94392beac59b4c9bd556640e7ae0cd5f15f5175997dace1262f780e19d268b3a81141b0e95cfef5fb92633c7d2f1c9979e8701c080e996de19d27936f508da3163b7a2c8b17392ea7aa3e0fce15caca8fbb4040ef509ebb2bdbaad49e2b7d9f7dbf785efc7f73e92f075da2dc930926022928d64ef239d788f20dae4914c2ed4bd260eee09b0be71b3f02dc60230d1816e084482dbc04fa1719d2f49ee28f3b92bd191e99392c28a6c7ea05ac80be33f05d44ece5fb03)
(br 109
(pk 8 21 0x97bc9ca4777d7a6ac8e537d15e8acaf7977897822885bbd3e779e4235183edc9301c0b79712ae5ba5f49ed57700f45b7706f73bcc6857c11149e8b93bcb11de3c930c936fa238fac69684abac730b55dab516aaf51be3572792f59d5a93ed704ede7d2d0b57c86a167b6d1790b51e0609fe3afde1a1f915745895e135e894350be087e5a704463b4d92f1917d2f27e3c931365bd464f73c684891d0d65e232ae493072ce51039fb8975baee6adc13b8945626c237d5d2b75ca7a125ad715ca37cfa38a16aef59d75af4ba57a4f511d61a08cba9b235de3ad671fdee35cfbc5c12bdea9782c5d2b0c84d4627aa23b26c0eca0ae8b89364709a4f1685)
(br 117
(pk 4 8 0xcefa1bcbae0b9ca1c2ed7)
(br 89
(pk 9 31 0x24d5df2e86b5abd2b57c26a7e084a3d1619769e4adac5ab77cbadb916198cde8241607bf02fd619c76d6870a1b5ea07e33183698f54e709c39c93b1cc937d0294ef5bbe477b6ba6475a1c6a3f5699413ae0e65f018fc0ee73189f0d6bb43a5ead46a5d189dd872d23c073f7ac19c157d915d68361f9c3f4980e322f81dd4b2cae17c5a1b19c37a9127c9306a5f6523237c5a85a3ebee630300c15653285a7385068499906a09e08b40c0b758583f01b9eca16a3293e3324982ceb3827d1f84eec5fa72edc1731d816d735e4ff924f1d6c885a82df295c24cce085a3b17df424667aefc7dbd3185a75a9c7a9b42f749e96508d2b869ea165e6c93c29aedded37637cfba7cddbac0e05f9376ed06e72edbaf5b98770a7e3317104be8f97585eca450388a7e5946f17c8ba9ef3846594b448fae6594ec7df91f575867f97178feec03af9987e49ebf4e6b91b2b)
(br 114
(pk 7 17 0x3f47cf1a771e411c19b4644c9191f80d6f02c58627795c9f05bf5775b74b2cde4392f7d006835e97466f5191ff247f1fd5c071fa0c768d11cb3d5d063f6ac768a1fcce5bc629928319b8277e71ba4f8d5f358c97dd6bd02d5c7593e3c55d324ba14276f)
(pk 9 21 0x119f863a35bcdabdc624d9928f8381fd1a3ebee33ba289f8b1d8474595c072b1a0c4be45721a0cf0619cf3758457a320ca830d7a8ccef1e02c8e7903d631262871c597ab5bacbdcfc8301c267e7cdd679e091e9fc39060ff822de39cbc277586c9f0265e077ab8bbe1db72ef39872bcba770d88ee086738abe1920c351e3b16d5c1f9d5161720b93ce05c2c8e1924c5bf70f2e0f3cc91b4131e331d846890cd633ee123b4508d12750d0eebe3b1f91c45e0c188a832573b19a8ccd90e114ab84c225d16a6484b8bf9d7d1e6b868bd0e3b3fcae55c8ae532436e084c8d36ede0dcaead5c16ddcc149f725e32e0b9c193e39c785ab7825c6dc52345d63393edbc4a9929ae7ce71451f4c5ab94f6504975f05b77adb793eb24d5be833bea38fa14db91eae05f9c97ab519b076ac5b655f2ae3f82c4818fc680fc4256291c14767d27c0b0312f0311aca3b451e4151d17eae3e96d630da7d6dc363161d5a8cee093fba5d68f238660e47e7b8ec0be71f45a93e93fe46e9c6ca6ad574c438957db7f04e089101d1d7c80a422173aaff3895063372f24f4725f4e4f828176e7d3fe5))))))
(br 165
(pk 7 25 0x1c4a238c36ba88945c7b6f19c1f45631035d88e1aae794ba3417b2824b40326c2c3716c6bd15aec5af5af7595064da3e97314030abd0e33193886d19cf29920faca33459d52789a71c2467501858d735198ad76bf4182cc5453750f8ce20682969d8130f92513f)
(br 127
(pk 6 17 0x5f128f5941c24624633a9bc132b8be630378cf0cbeb26dccc0debf03c355e2e4a5ce63f51)
(br 135
(pk 6 20 0xe65cd1c0ff6bb315b631824c5ba97006261824ce5f8c6c907c07ab8be7da3f1127919cc231e80d2edd07d144781b8d7662a0c3d00e19eb12147e09e7)
(br 155
(pk 8 24 0xd052d1f7ef946724d26bd72837c148e3f51982ad129f4517d2d0fa27ed7c2f9ccbe96975b1985f747aca976dc5f35128c9b79ccbe8ce499a1c5a831f2aeb6a9263f55db702cd4ca2f9ca7d12a23f24c622e09bf1ca2417472b08c19d7c33a3a286bf617f8bc1be95e3c354692fd8c7de8f0495cc47a26c79e643adf42493eca1bc73ad07ac21695b88622fae0ae51641468c414be13dba2d519640a325e6cdd8f8616946f5b7091285cdd86091bc7d13c13651f64f1f6ba865631ef)
(pk 8 30 0x6a70aaa5e2fedc4636e14cc222fb1423a1987594d4e1128f04beaf8bfeb0ce860e19d7d55b72e8cdaacc88dab198c6abacf758ca2f9550d8a1f618de7288e61ccf0c347d0b555992eac9198c60debb349fba6edf90d650a5f9ff10ace15f730ba670ce252ebdcc519b39f788d02ccc14ab440aef11788ccc7a6e9d87e337ae91a592db0c8edf51e4623a6d7b9c564662c9f4488e14ef0986a273fb127bdb413ba0b19ce305a91838469b2282d52b88fbcdb8517a16be7ac795f0526d79b13605afbb41be1d9216bbd0cfc6bead1645158fcca238487fdabf1daa9066676bbce51a9542c5593d6719bd622c782875fb59cee0f651c67e8b0c88dde8f1957e628edbab3b561bcc7c51f4bd2ea2733695a0bbc84557314e60f9dc66cb21bd672bd0cfadd1b4b242aff6f))))))))))
(br 135
(br 153
(br 169
(pk 8 34 0x1f4ffff528ec7e46bdb5f7ed0dba36bd61d8762341f7dfb47deb4dcf8595f537fd1447df406e23f7b30a05f9209fe46b5e416e876ff235348afa8fe486dcd3f64947a3ffeac6badba4174dda87f7134298c45f511f8bce2cf83826f8c3018fd349beaed7df378bdfb1f99835070b20d35ffce3d4ac67b53fcfb7d26c6a036bbd6f9436e96f7b36bc9319a3c0fc61f883e31db85f297a3ffe33058dada81d0eec7f85af689ae5d854d158d4163373ee415f39fedd709f72223853d5fe693e8a46601bd4da4dbb0c515ecc05f3d14792c0ad1c613562a573fc0d0dba158fc1cffcf8fa2ddc9b718b3efb0aa28f1311ae23e95809efbfe6653253cd80c6d717bd6056369899918dc553dcfb5c47ff82f8decc860e0a4fcdbee5b5198fbeabbdb)
(br 162
(pk 3 6 0x1c67f7b34c9235b619)
(pk 9 33 0x1b908ff695db527ab2544fb2dc3e18a1f22c19d8c4c1077b9e701373b67f12db786d04c26f3e83ff63d0ebf76aca7660b9d44db0bfe14de6dff036e965256bac91fb72e0b5e7db1407bd5d61719c26e4b66159f77a87ca105c2fab3b8dae5b9fc411dfb33ee1be1f5b3e64e547bfc1cf667ee485393cedd0966df8c56cf96ec20a7ad9a1ae90601999724b2407fe366925937a0942ed9856eb9cfe8e0c5b3118945ab3b9d1edb85a26c296fca795d6d7b72dd3fb5cca1b40c48fedce5dff3c8cedcb750fa6189655924123ed02af46ccaefc860cdc3037cfc2b923ed07fc8b761fb7254f5ecc627f0a5f11e14924d862c3b725659c33728fe704c17b7d4ef80cb31257dccaeb59dd36bc2e1fddaf5da25319ce79725b93ed656b8c5ceb3ffa3cfe6a2ed653662b2db0c03468d986f8479f18d32435dcbfd75edcd20cbb9a00fa8da073044b20893f6bad7eed04b2b3526ffc4d87777d30af72fb935767a9fc301dfcffe70cc6bbbf9f24aec0e259d932316ebb49b6d4208460ee19b0cffe70fc1d81e1cd73bfc2e336bba6ed6d7d47ffdd9c9a4d924637aee44d863e8efec677ed9d289247dc4fffb33ec2568625a3c9ae1bb3f88e7e7ff18059a77b6a24169)))
(br 161
(pk 7 27 0x36eb3b6a8bcb095f89656357397c2b95d063d983ee814520311863a298fea15dadd1ab9f7202a0df2c7f5490ac25ce5f3488ccc1b5a53dc052be49ebe28bb472ac06f1447f731c8e137a41d10569aed11be7d5061904f9cd32e418ec7341cd78bb62381426658d5c912233a9b4be051904a4997ea7a8392fce161d9cc463339f)
(br 107
(pk 6 27 0x30ffa0ddf5d63acc431962e3166558c1f592bdce33536eae2582c8a039666171fa9ae2659231f59b5053b187e371e7c706df5e597bb665f)
(br 109
(br 169
(br 162
(pk 5 14 0x62bd51bebacc28372575b75e89e956a21851cace15e9aff852e2073ff9d0db9)
(br 89
(pk 5 17 0x175ddb5eda91cd2e3ff78a453439563519b3eb2bb5b9)
(br 112
(pk 8 30 0x1ca13b244a033059636a2d060fe7d7af5a1b5c7fe7d74ffdb9fe923d41dc5b7249f41f9a7a357651f73794f5f701dfe594fa071a4cc80f0d360352bc536a7636f4de588a65c5a5f9bcf589bff250949b1f8ed27a0d3517c66dc5d4503b8fee8e4791e522e20f8ec0fffe7cd994533226f84860e03914993f2fca7af15843be145d7adc7973e496b84c6aab919fb2975989990431a18c9e1331d9789b8666f8f924fa6afa7a66f30bc574d0c0fca8e55cdd97655f943ad248a0cd844de49db84965a6fee729a9caab913626d71236f2f2382426ab8b5df594ab97de91714311d0dab6dcfa330dfea09c9e67c29aeb376d1b7cdfce63a3fcb44dc939f8c594ccb099ff588ee0b56cb5ed9c827cd847e2f45bdb57b64943a9ef5f28ccd58523f6a239a847c7483c24376d77d6d)
(pk 8 25 0x61372e2691d9147e032efc52ebb9282a2ca6fa44b347f109ff84578bc7378c3da0edf73e6b9cb47096d4826b976f14c497f288a8d66f07efa3ad75977b766f121fed40a22a6cfc69a1ca1cab66f2ef95b5cb1fefa6112e7c6b7a06f82b6e86537d2259bb40eeda388b51d1f7050ddf769663509b6a053173e1365029988e45e5f1812936feecbf7d2ecf37acde5ded51c8223f18cc3312ed36ab31a91ec3f7025291cb1fbfcbb768e35717b88ccedbea71e7))))
(pk 6 19 0x36a3e8b0db9f6bd873c5e13b88fe297cacc27735be12739a992bdc2b830af6f07656333661f0268bb96d4dcf197f449ab24ab1577bfe0b))
(pk 7 22 0x925db3ee3b96daf4763f04c3e2910bea38899dc958efd99bac1594cfb1c7584b893dd1bfce33ecdfcfe29cf4467fc56cc460337ea6b7c1c6b8e7d348b109b3e6cc46e39615907e2af8310af9decc66f1c0ea2bd7ab2c326cc46772f8580bb967f95ce0718dc23ef1915ea5d1a9585d60bf678fb6cb6b91b5b55e8c1bb78a6cc465fff)))))
(br 177
(pk 0 0 0x0)
(br 88
(pk 0 0 0x0)
(br 166
(pk 0 0 0x0)
(br 194
(pk 0 0 0x0)
(br 160
(pk 0 0 0x0)
(br 154
(pk 0 0 0x0)
(br 184
(pk 0 0 0x0)
(br 78
(pk 0 0 0x0)
(br 134
(br 151
(br 127
(pk 7 21 0xbd55659dc365a5d96e220d0fa237ae0878aa53cc21e65238632e5d70c1b0a17c3f6e3ba69184a70dd838182b21487b887d0f1eb84eaa3556dc140e23d71c47a07f916431be849038c66b747a1306b6e6bbb8440697a24d2a96e0311bd4369708df97611c7)
(br 125
(pk 8 25 0xb25f38d4f8591f47d4ff13b9851c291d6b9b6e75c37ba6d582e4bb565f0f7704925d3bb878bee8b0dea7fc81effabc972d18e1e8651dca176d4c4e25f319c10715e24fe3fcb47712610b26d18b4d0c8fceac77381cd5ab597b5c5a5b9a1cff65b79b0c9a1c36e703f126859244e9ea3a9e170913e35cc9e34d0e4981eec19cf4728c8c68b2392fc382cbbe24bc4896e2c5e687e981e470c90e7f8496ed731a3dc06a9efa31ba6da975ce122124740e379765f1f524715ce072eb5f66431b95438920a49318c37a3bd461df76ac893218d6e18fd60c7febb73af82c22beb09d7821da8d2ee20b0f777bd)
(pk 8 31 0x380e3d045febdcd6f8ec6e3f85ac901b6a16a49b5c382337cf5bd3fc6ca2c21407c70b70d92447c79ce2c755c599562231b4360bf9086146c7e05e7659ddaf0283a38058d982861eb2f6a03982d79298a9a112ea8b545ac773898bdda87814480eaf1cfb55dbfc6efb81c5abd119f4bec7975eff82c76865d709dcfe4978a196bc26a33fc6d0597426a30f17b779bcbd122095f4eec103236450def149207bbd13c8bbbd122cfdc07e58f43b12fbd7f2cb841c0392e4a13778e3fc921eaae1bc636386ef5c3b720cdd167fc943d1d95e3bae88f8ead4ffa2120b8880cdacb83758b09b518212cb9140ea365bc53fdef38370b04c3cfbaa1a02c2492236e98696e3b9)))
(br 119
(pk 5 19 0xde97afdae79c9e1b72c6cdfce6494ba9679034ddfe55053eb9cee1b)
(br 127
(pk 9 31 0x59c7097845a0a04b9fdbd52e410c83df42c9cdba5797decfbd37cb784a57729078c06acb99cb1f5d47e02064928aa936978ff0948c37869d54425377d097ec263eeb8b3651681b727917a1eaa18dd8efd72f8dc0e2511b2f88250de06e207a33fdae142de5911beb2df751099e45ae12a82b6fc71db8e68c7032cb8597e2afc3aadc6e978e776362a9980b7db92beaed7b35877797aaae13b4f25a0711bcc36220abff2f3664bfbc8e5e8de2ac9e0a030b231d119bed53d6441be51bd49e3fc93db3d707afc0cbf11374b668d9964c70df51b5c9f23bfc70e3af4321b012f83df6064a35e4f7da1bb4d72516affc51c2edc731c37f8826d72f834ef93c9f768657f489c125faea26bbc86f35fb4af6dd7e86332f9649bc13dd6507341ee116aa7a021b5d9e28881c1be330a41f2ab8a48f44d5d985e6f512b04463377)
(pk 9 42 0x492f9fc1e6ad8ffe11bd47d7f9ca7dc73086c9ee0632b9cbe5b8cc01ff9f4363326bff2cb70c935047d1491744033b2687bf726813c50731dfec24d7f87b9cef7a0497ffd54cbf31f4ea5ba2dc3aa1a18b35e68b0931fc5398ec4403d70120d7d0f0886cfe7711a4f1b58e4f94f2552273518edaaf3bb17b97c93ca3b820f0919bd64909173b766f34bc9301a1f245ae6872de50e21c231ee18c640f1107bf8adb9db4db92b84ee7927c5c24ff9f892bd1c56cc94391d458cc2e31ab52f9dcf2f327efcbb31d37c777a753980b2cee07df97c0ee701e93dda62b1e689708cdc61be22698af56571a8c8214bd5222527cdc1fb664dd75107e7f0ae37ecb12c0671f8a367ce120c5b3370784cab4b17a3d1959bd441e732da1149e7fbcb9dda0f78d4f2dc365f119fde28dcb4317d8dc155e154febb7188ceee7050db6ed5128466b1c2c5f0d5868f40651edcc70f5f403319b7376e88f44555fbd2bc3c6dec376ab1098eee156aa3d7124b5e6268f4298e2d4ff789a51f15d97429719b355068cc0d0a6297e6e8b2bdaaf14efb931c4ad57797c261b2dde2b8afd4b169dc46d75d84466e797))))
(pk 0 0 0x0)))))))))))))
(br 121
(br 133
(pk 0 0 0x0)
(br 118
(pk 0 0 0x0)
(br 137
(br 151
(br 104
(pk 8 25 0xcc71184d17ab89361dc2e9e1ba87658ebedaac646f91c06cbad55718ebabd0184c93e9e25089245c32f8d8eba1156349ef30994380d4fd79f39ee35e1c5cb27c0e32a4f5d39c5f5cd70901fdb413bad5af5be794d784df23182b3e23d170425e57ac23ba2f7a24da64a8d8e9adc4b24955d8e18cae70dd6113744cad72d7a83739680bae0d679b1f2dcbaf9f5d5d6f935f8d9ee31a9faa3580ee745095138dae8b51bd35cf22e611e7823cfc80ad6236e925da5d11e2df2e32f4c6e0ea8d66b9bd6aa3a3b88fae4b2e706b53a8ae492d71ac3e369cf478c2406e2468e6d279cd06192c9c2d753d8e8323a884bba9784794d71301c2612a275bb1ac6be5cf99f3327ae3078df735f1cee73ac947766b86fb8dec3)
(pk 8 28 0xc771b5d2b83ee0984eaf522af43207d44ee4baa8284ca2e653f29d85b96a304e5abd59116b5c427168eee088dcae275e33098a93c2671d718f38a3ba73359366ef2a5765b9cdc7d7284e6273de8632f2f464d5c9e4bc5974e5ed3b83b2d399bbca8693ce33b8b976884fe67acf5f298aa2f2d770448ea23a2c9d0fe5b7332667114e651388398775965d4328f39cff21686de2243a8edce31f1a8c7929ce8fd50d77a13437282e7c0df3e3688cb2735284a1997c4e28ab3847cf7a196afbdabb740bb9dd6b4312bc4c86f318b6e79ed2f4bbaa22969ab375149c45f1b9d9f1baefd44709cf70773b73f1cb90c1c44bd1b975e5827e4af314cb24b8c064faedc44af963b830ccbf3168d7753b8da194183e0353d4b2e437caf73a93eaba8bce4fef))
(br 127
(pk 8 27 0x6ae3cb99f868faecbeb28c6315297a5ff925e894dc46ee5119e476754d23b89377af3314ba970924b750c7ade64fab506cb8627162475133eddd5e50485997c60993c098643cf93ea53b6aca377cda8ebfd8f9cb39a88cead128c5b72989dcae3af32cba3156bb44ef319dae3194d455e6ba95572fb8c1c126ae3a94d705de93652838c4be3186c4ce331e1846c53c8eb2fa8d1f4b84bbe897304a6ce50ea7313c4b78dd124d9ac2448ea5cec7397ab5e645ff9b36c8e2f93a5dda6306c1b4bc7624644d398ee3d4c3757ceed59ba8e896b84d5727cdd0a6e478642bf75b619234bd943b7d88fca72d9d2ed7070ab8ef9b717d9af0c3238d7a5fe513a9ef57cd8521cbb57960360bc5f52f1b84ceebd23a9727d96d7a52d)
(br 155
(pk 9 25 0x33d37b2c24d1417298ae44afa191fae71ef3bcca09a24347bbc676a8de6a9ca5a3b08bbc378c4c618f32fb97d7a4e09fb55d064923b2cf57dae837c3399a23b0b59631b748a5de504888bed7d5218b824d5832be452d56985aacb797d1f5c4226ac5ad78d47d3112143c9688e6ac75f71142cb5c52f24ca623be6e0b6e3386526339dd2f3e82b563ac5c17252522dfb388c6f453cd7e47d6ddab273975c485a5f79aaea3ba7ce586a0b59dab0c8c6ba289a8b59bc77aa24c7514e5e35171946359ef960b168c622299c6577d8fb12758671705f7417aba8f79b845318656717abe242e8609ef1dcb9e61752e8f7a954326ae117c45f79603b9734f54d46ace2f891966de8d09f32e82a8d34470c59ef007cd46fa4d770faea3aa2984337ba874b7052a9672c05e52284465c277e20c893cb1d4094514f3328d53593c94897100f79b9e61aa5cf313118cf96779f)
(pk 9 26 0xa52523cf3f7abeabb744e528b8945a67ced8e860508739d9ef7a866a2d3998f399c70ba975c08e7c67435785da567bb1d9fef35c1c63edfc6779e65dd71689d6535db78e7747cd7a518ccffcb8c36fa479df8e751d81eef2c62e50e693cb47d9bf7a684eaf2ceefdd0b78c761cc6749ebe3eeeba82e16af9285fe50b8ce1123ae0895171bef3384e1705d4766a6dce99ba4efbef79b975ce76d91ad7128ec2f8e3b57f3e14bca3b459cddac7054a756dd0bb1433e6a7ddaff6378ebc61183864e5f32f79c1af9c586ba78539415e6be5eb94be737dcee7d66f33f28d5d30ca2d296ddab337f18ca1706f2735c93d1abcf99ced8f799c60a8e4de711269cb7a76d6b83acb7cd81be6a5ef7b9cee07a51cb4add23b9cb4395c13e89297bd973412e63ec5b8c0f7635dab4ae46fba2cfaef5daf59eeb3e3c306b0d3de701139f377a4c84aecea63619f4c504f1b1deb3985caf1daaf151))))
(br 149
(pk 0 0 0x0)
(br 108
(pk 0 0 0x0)
(br 98
(pk 0 0 0x0)
(br 104
(pk 0 0 0x0)
(br 122
(pk 0 0 0x0)
(br 124
(pk 0 0 0x0)
(br 166
(pk 0 0 0x0)
(br 167
(pk 0 0 0x0)
(br 134
(br 120
(pk 8 40 0x5e83d5def7d3054675769eccdcbeff512e84c4cd36fe44b79a197ab23b0db2c36eaefa1e8df1cad69e3bc497cbbba26fdedc0527dc9c2731d9e58e33b6fe2814b25d4a4f2e110e5bc086d8965b661b0f54f01e51c2d991404945bb6e1606e702fa42239db3a586e315ecb9ce56b2e117dbc552d44d9b6dde029ad63305f608be3d5178b34ba6b7f88dc23b0882db952caf73a5ceee90f09633bb)
(br 102
(pk 8 27 0x3c53fa0d7d44262e8ce6286db55cab8ce241276e5030c72c22f300dca5901c44ff8e1340fbc285cc72ea8aa9fe5f2c9546266e729c6c7faefbc77cd3f94e22232bc7a12198bb9c18be8c1bb3f89eb9c664746d1db6f550cc1d6579879ab1f40e81bfee8bc62133548bcc140cdbba95e055d0586ce6e70b8ccdc3e81bcc15ce1b3f87bb50b26e0f55d2945bc54bcd6e70d9565c3987bb8978391db724cbb7d1651a259cbe29847d770c83d01cea19976b2ae24f50943018668c0f0b1d516073e8ecc16dc14c28a5d8d8240f8e07cea0b3b9b8e65186c32131dddbf84c9a9c7f2188ddd11579ca324caf0936ad61b399b519065fc0b4f78a2307cdaf38ecfbb9c3673373a6ea2cb2cbbca3aedc3dffe9)
(pk 8 31 0x12e6ccb2a202039652e146ce686ce97f007a592a1ba7e5ce73ff9f7376d92e08a6928791ce90b03c4bbce73ffd8c26212e126f0414455b4eaff07b6d96257d78a3b3bca5b0b8c16ff0551b6cea3b07b2cdcf9790109dfc9a266acba2505b8de70c2733ba5ca0602a5fa5deaf14b4bf4bc50191cba4b893fa68b9e2817a4626b6ddce7f2bc3d7d82e23b51b69712e50b86c1e5b55a93e948440387b901206e913553941e369154f0514ebb8ee755c24b2021b0b9ddb907afedd6d52e3733)))
(pk 0 0 0x0)))))))))))))
(br 151
(br 137
(br 117
(br 114
(pk 7 28 0x29e86339757baae551cc7a4f85d7a60b573429479dc23f078935548e86739b6bdb71f864cb4353c063f19db7bd08f4f120f54f2a92514e25725ed1177e42efc8b83d51a8865ce3f3ac5ef97e6714f959279383793e2c5d0564f91dcceb2d0dfd697)
(br 99
(pk 9 32 0x9c44b397d44badbbb7e558806469cf564fa5295ceef918aaebefb84b1d648bdf569218a52613320777cb69ab5d13f0433e22ef81cba472b638cca5727cc6a9ea212ed1cdb6e673a9588cde495627733df6fc1cc99993329eb4f8cc86595d571c12bc716d311c15f7c8931fbe07250e6444bb9bdb7638c4bad6d24d588b8d5cbce6e2714681ddf3bf67382112398d33b37a9e088b855c9581c2e5b4c4e08dee31c1d58c449d545b7563488338617af3265b52bb2c937192aaeefa8af8cc8c58ebad27d684971e6f3378f4312ae5df7ec5ecb25289997ac1eaaeb68ce56a55f564e046b53e894622e2dacb7380cee13dc43d2eb310907bb70c524124ebe2eab558c2203704e6a37b81e989eb0df5697c6728d8d2c9893efc43111bb0417d1d7a6ad4c4222fd62bb2e8ce1bd46942ce8ef32ae49b7b80c45ae4731277c2524d59c98b1d9d7455c9884b4f2f975d12bbd337958caba380667bd15c999355c95ab1492071c69e24f9ed13b6e4f95fae1edb34a445f8dc197)
(br 103
(pk 6 19 0x23caab729e462dcabce73fb308eedc64d250b52687c305af9a5f031db2e3151bb8235adaf4f3708d371ce23bf1b9dc14b93785fd5a5c5de64e2b)
(pk 9 29 0x3b691efa0f977c17c8dd8e3f0197b2e11d758e9724bee5bddaef97a676dc2e4f919c12517b3423757dc9f15a943d16b6e4aebacaa6b63ace3680cfa7583e5722e87bae705f21ee7b92e1e932606d39976693dc6ebed71facec77c87a17ad2f72eb83279f3eb35df2af0b4ee05c92be6265deeb245fed6dc635ae6b96af5570b8eb1326b24d762bb57be3ad58af18b56615e888beab98a0308a8ae85d5637ac75b5ee771af7515d80d64b563fbd31554bd30a8f1c53c944de62925570f54a5517e89ebd7af756319c5f4f95ff22e8aa62c77135aed966293e71a3185aac976b6e116adf257dd617d2b8fcd7ce1dd64e69182317111c1e75ee339f4e31e6c22cf735ac907d8213fc77624e3be44f88f5c3ae965c5f6b9aebb27939f71d4dc0e3361ea0cfb958be1ed2895d7c6e264c936b5d60f9672f546a5bdb397bf26b183b72f75617e57d517dd437aeb3dc37a783dad05c7503a8c2ee48f4941e9745599bd45b3dfee7703b5e67356b38c4f95f4f8be4e175adea0f8c6d519cfabb3b8465f2c4aebeaa0f45d9f3bd6377241f089149ee3695788072b71b326ac6a255228da3762924cbc702ebe0884ac1e21ea0d64954927e4b97daaf5bb545763707a62ac61157a4ff3))))
(br 122
(pk 7 24 0xb767c5f455946336e182d798d74c46c74639f25d50beea59029bf39aaaf33f9ee1f95889ce57b74ba5a432eb1bced51f73e235d8dcdd4539de4475f21b94290f3dc455790cb42531a9fd4cfa354f26d10e9e7c6ee35d88a9e492fa1a8deb5df235)
(br 113
(br 166
(pk 7 23 0x174be18d37cb1f8297c53d30b22d57d7041fe517c278284cce59c62af3576e5ef4cdd2bcbad52320ccbbd724ac5f67bb74c27518b5e3708c7e978da3362515fb687e0e6a0fe522b9707a5fed03e242b32c7e8e7ade9dd167551856b25f30848b2a31952e351f9d79db7860f46e3505bf)
(br 103
(pk 7 14 0xe59b0c86e7ab6e9e40dce7280c16fc87278158acf700cc5337c3271e57f2e3751ee7039d41737e5314469725356255f0b38bb897f9417866282a5cac1181f84eedb8739b2f08efc6ee735)
(pk 9 28 0x11cbe2282fba05f7462db97c75137b330838673289cd45f635ab01ece09cd5ca3384f543f59c4e0fd67ddbf355d5ab0a6ea5cf32b54717189284ee51892eee0f969ba7759cc6ba6251383687dd3e319db770479f37ac267998aeb72b5f7a2f85de783c6b3aeb3e864c549ee17284deb0524fd52fb6e1b5dc36ebd7b81c5a8e31578d5470b9e4af0cba6bac8fbd55cb3df97f2e2d2ce4e79ead74cb5daf7018c4b2771fb6e13704075f71c312e2eb174bae813a6f1e8786dba3829e6474a4c159ddf05396190e5cfce52d0d4baef89535c415e9937b68ecc6865574b98dab2b1de958be1d8ae5cfb863e6076eaae3a8f26bc10d6eb007e7af6dd1cddb39674bdf82b2fb7558d57768b51d8d0ce705b7075d6bf052eaf44bca32fcd75d9439a5c6d518dc4a1ee33aeb6eba8e55d4bb1abf993f364b82e3b3cb95da2725c9446ba2eeac9716a3505ef7394cb5d1325c4ac5385d4272d05c4e2555c6a4d8ecdc592be377dd069a2d3a9f92f708e288d58cc2356dc61b38ce75188dc7f7a72df9eb01c9bbdc7e95cbe7518c3106563711bdb4ee41cb84f47ac90618b9be688c232c46a15cb8fc3fa32578b1c7675190e684c6a3f5fd9243a5189d46e65e7)))
(br 120
(pk 7 24 0x3560a578f3af55c2d43ebddc135046e75f05318f3d7329ce5a6b91d5ab824a3384535491ce14937599f131d46bf23b9971e5bf8c0a7bae4de3704d4262d19fb4dd1dbecba4f728e79776aced589c922309976fc6e31)
(br 99
(pk 8 34 0x1f294828ae4296c697b3ea538dea8efbf384c995d8611cebe6b4f3e932a33b89bd764901b0aecfabd53798a26f7326adacef346bd1ae653f8c4de5b38d7d3c9931cd474a17095ce591318a030a24cf9c79d76269669e13c2ead49f055eeabac959d2f5da3506f5658fc37c254d6584f265f273055da942e122aba8dc651a9be911f8394a35592a45d341a684ac25f51af5ca318f0f98f972347ef66737139c4a4f9de9e52d194b9f39f56b258d3a65f27d069a13d72c97c88e26ba73a0c06099b443d1cee2416b099c41cfa773980c3d1444de978959c0e5d739dd5aaae4fcd658c853cc546610724bd41ed116644dee0af71471ee0ae80eb2976ac7e7c9f29a7a97cb537b2277638ff3f4e56dd15)
(br 91
(pk 7 33 0x18204df3c103f04e0e7cee97a3cbac39d0edbb5c8e238b82b041772fcd9cb6504c49a97ac6975d11758beaddf25df2318957a2ab5b9455031542b5631a3d528ddc596a3e629e24eb0bbc5ef91f9dc4a338c40e973cf5daba728a5cb4acf2dd152bdda27)
(br 114
(br 125
(pk 8 28 0xf3ca793eb6f7126546608baad73e145db2bb5ab1f525672c85dc133ebb45924d46b02dda285d5ba0c7d3ca3a880d9f8f053de54f82efca8c7938ba277ca8f98764789fcf82b5cb92e4fb948e8c6cfb744c0f9765da25a3c99f770a51ef349ee09040e4f98516a23fe7047a3b3f9607314c24529c4ce65d735067c9d655dadaf26855d0291cc509ac959c4f4296aef727c5d49174b45df3018fc9a309a91d1f59b3e8c3912c8b4979875609850a4ee0550e4f88a35a780f762ce271e098eb7c8b8674ccb8ba1ed12b)
(pk 8 25 0x289b70a172eb67b8ddeda5d29e139c55e8d5ce17a33473f582eb2b1a02e76ed1398267dad9bcc2a303d8c63536e2238d734492dbcddd0dca22b39cd67c0ef371257f58e7760771dcf671f51f7057671456eb3fab356dd1afc8c16b67a453eace95e6856bb27bd15184d1bef5975f2596381dce7afd9945ab7383e59cfa3408c768f446bbddf279839b7e7c47608dd1daeb2cb5be56767c6a25ce49098d613238506a5d19df739b054a4053b0965be4ae58e89f2d6ac759671d6031aa0c5c4f8d44c9a47427c12b032771c5b28b475976f1aed0758e84cc141a4e5c3ac5beec260abd2da762f3062c510cf919581de66b1e936dd59d754f27df2e293c7e1f80fb707c9f19c1d2dce57d478e74428149c275e8ba159f972f72da715))
(pk 9 37 0x3d60529fe33eaecaf228ee970707c620283a6914279e4b2972e8c774138fa451dcdb3bb5d313793647403e34ba37cd6351204e4f09138c51ca2e71882eb8c51741d19c4625188e617a2e098ee35e9acee8f98476e7d7a94a228b5926f5cceed78b324570bee8df2d12b8c0e1de8b14e5d58477661237cd7c45123a572668e662a6c48275c5159c48577c6dd4a24920bf20953cab95922b967bbd4e60bd156305353e6ae3cc196518a2eab9ad062dcb09f628e9dd639aa80c5aa5120ab28997a4189dee3f2ca4a426338c7455a8ee5a1a8975ed70d51c31f7c51099ddd6024b4146a79a2b72f76106a33f25971d59c38bc1972b3a65518eb5f2e0189189241226ef93ea22e0b91d8a1de58fc145954624943df30ba382ba61188cde7c8d71bee8f3b9acb2c704cf9cb551559f7ca6c7081d759dc1f47d768f5d6b9ac6d236953423e22d2b0ad247e57b74d8c2a5dda27a715))))))))
(br 135
(pk 0 0 0x0)
(br 133
(br 117
(br 113
(pk 9 28 0x1b71d61a7a6341be698dbbab37b564e09f57ee43bf3ee564d3efaac10a466f9abb7083f925fabdb5048ac8c59c4d6935fc25f147dcfc1f72479b57c13ccdc7fb386f7f2e13847779623e27fb9a6bf0fc940f878bfc978a4b9bcae095176e2645f6581f0c7832e707568aad04878d3bae692e2725eed74fb91e18bbdaa1958ea60a9bc3930caf568daf309b387cf50f5d62cf0c8ae48c46d41ac92483e57fb30fc8c3ae572e89c4bd2e66d46438cdb1d4c96debac1d3ee1f3aa0cfcc77d51f25741a3f91104da1f9182bfbaec1c4ae1f2c7824bb824b36a3f5189bd4de1fa7b9e75a2371af92e07f15845cd5bccb43820bd9d85e29d61a5d5a2d6adee3d40fcd6170bb4f53f3920e6b32708fcae575896105d57d8e87efe1a6ceac45724761c0ecfa683e6a891c67e25afa0dc91b95e8a1d6d5cb0a13dd2edbdc2bac1e4bf043eda9344b834f36230b3bd9ddb82a3866e776590d8a7f0a52bab46c272bc57213d655183700febc161595db0cee09e5dda7e63a615d18afe05e5eb41fb56c2bac461e1ff8acb0c3e662bd68627fb8b3fa8c27e56430a4313ea92e36b3)
(br 119
(pk 7 26 0xbb1822eb8636ea5f83de2fdc173c5490767c47baf08eb1f04197fb9d50c2783cfcfba5cb121ae82e86d788c4aa7b6e24235690c96ae2ce2e61a9ea3c46977cb3ddaf2389de6494df6ad2fbf0d9f4d38b1e2ddb6e2effbd59f45f4cbb4b8952927d0f5c518fe1a572288c4b6b8f47047a071bbfd0cad65fbe3efea77c630c36563fcdc7e1ebd5ab67daf7df541b77)
(pk 9 26 0x5989c8e0eb995d95eff124bac9c2383c30913eee12d6af755f822cc3d592452577cfcb6ab446d7b1df903d2543664cd313af727d34ce3b459c363a4a2334c4c45d74a5f7124b5161716741265ea33b567eab32cc9b379830c4afc1305574687e921ff8adbb5e4563a2312cad74bb0fc363ad671b9743fad658b84f344d2719e2c1bd709deaee1d7cef723c3f3b98375a2d76e4bd4170703f7b8c42966f86158c9c5d4884aceac5ab382c25b84c174726dd609c35ee45bafdc27d24ee5a4321a2e9ed312534b3c5bee1301f56a4f8b918bae1e440fa4cf53ad9f70429bf01f3b8cebf0a5fec24d95dab119f27dd87be1ba284c4b26a48c5bc5218c2ee4314ab57e8b3f0db2d672e77ceef97f850af450905c45b3cb916267deae5b9ea9f0dc2845ad6b966db83cfc4bf7e68238b798523607bbbf812fe5fd5)))
(br 122
(pk 5 22 0x35725f2cb7dc2e4f9662b5177d2e6b0b42b5eda822eeff39d240ff52eaec3d)
(br 120
(pk 0 0 0x0)
(br 118
(pk 8 36 0x13ec21be5c27b6ad713a9e27c48bb5ba07188e4de281d368ebc3ff50fcd7ed47acde12e136b7b318bc3d617fb05570272e27149452e0718f2435f2459f3ea3ddf2b35e976e8d59f7aa7d9bcc135e290feae8e11cead6317abd6f313a91fb8136bac4a782d4c4d7c7f29b573b3781c297ddea591fb14f5184fca7ebd570f2eb1c7c12ccba4f314bafe461e704d367afd5e6ab84f76b5f7e6bf2ce70b0c0d8ac40fbd53e319727b84f18bdeccbac2e555e187a0f658967f6bc14aa1357820c3e25b9c4636c22209beaf149ac103ffeab8fcff1371a5cadcf0c620a1ed9c8a8b)
(br 171
(pk 6 27 0x11a774f36d8decc4f59bd2f6bace564bff8cc8267f0db72fb5e23229544face2355daf2f95e1e955ae427976ab6defcbb2c845af77c2937f9c2b95cbb1b7292ee72d)
(br 108
(pk 6 25 0x7c964baad59f3046e8f81ceee74bc307aae1704cee975577dc9268c429589749457997c361211)
(br 159
(pk 7 20 0x430f443dab0b74af2eb5cc54aef15fe130bb94c54c8996f0c758c6308889ee25df3ba57229fb5e233f8962c4c25b88a3cd635ae88c3d3b98203a4b5e18fc88f5d932e1fb87a6bd75df3bed45beba5722fab6e55)
(pk 9 36 0x2ed351f7089ef172e137ee97f4de318c52b916462e4fe13dcaaba4f12c3ee9bbe559d4eedbc931b23dc63f0a57bacaf37a98d56ad5dfbb4f59ab5d5705734bf0ae71ab5c4a7cbb6d13efeac886c1f77e5dfef66e772613dca25139dd57e080fb94168abe181c77ec2332254ae45971fa7c4eed6ba6bd98c6dd118d45d649caba7f859bf97592430af32bc4625899d44faa92eab45b588bbf1207e16ef6e2eb24cbaf97e1bd78970bb976ec317f4de6089cb7a3de643836ea79b11f834da8ece45066e1b827b17a52eb327d519149b371672b4f36559d466dae57598b570f9fc4b6dd2b88c6c442889492efb56279755c4cbd40ebd5829f18838d365daf825d6ad9bd5eb3aeb13f7615dfc33d75e4d8b229541a9d46c45b72fb4c06ceb2edd15be5c91f87e5d1afdc3affcae7dfd56739f378481c698946aab8457598a31095ff04bedbc3037f5bbed58c5e27ab38ac25e2845f21bfde192e0e35d5d820df28d6bf63a60a5777dcae0be64f1f72bd79548bb50590d84efc592696e5d5dfddc60f8e5513fd741d66f18a26bf3f03dd61f8afe0fa9375c7af04c45913e7fb53d49f356bd9f0d95c336aab36b162312caa3d))))))))
(br 117
(pk 0 0 0x0)
(br 112
(pk 0 0 0x0)
(br 122
(pk 0 0 0x0)
(br 134
(br 125
(pk 9 29 0xd7eb80e7365a8a4f2e828fdb51fcaf1fa49457c199bef918c77472ed260ca689176225f0b01e5ef44509e2a58a3afb9288b2a587a7c5ef1238479c1172c36e771539644fa972fb5ff2ecbd127771786c13ff2cb378af0e97ab703dadea6ac62b3a7c4caf1d614b741f51acabd63974f311a704850634e6b0596ee13198e5e87b3783ae2f2dc7e6b3fa281388d38630b5a89f0ca961e8ec1d2bcb7bd4ee6ba22ccb80f96feb81b099342c3cfed703ef40bcb798372e4905d78f90a121ef173968470388761db327731a3ebfc1607318ba379072781e124573a48ba6755b8dabeb74ba5786c76613ab1c37cb89c920c81dfc21c49a386f56a2724a5eeef54b5624f8ce7972f047d3fdfc0f5edd9747f3c91d468bd7814f34477da9b549fc5ce0b91636775e9f3ff2e2dcbb4a5913c693297b9cee1ef7af319cf3c122c57ff9fd76a325d14e232dd0a427845ab0f4baa2be2eb820a7707bf)
(pk 9 38 0x3e8989783d39824fb6e0ae1da8bd5f9a4903e96e51d8b2c2053f26d3dddebd633b84ee949cb4b2e879e4bebf1cc283d0525fc13b83d597ac92795197c1cbd31431103d5e03ceb4e162347e0a3b2bcee07172f47a87cd2f8c4149c00ee0e5de8fd290527c6713dda8a284d0c8883f11b823f1bd36a0a1ee0f8ce31708ee9d34922752dac2fde8bf0c8bfe0c44c3dfe47f9ff44d6593ab94245c537ef55a93edb8ce172bcc23b4d16f373b89cbd0f1b0bb11a7c700e175c0f789adf24507b2c820727dc28b5109a97ce0d9dd34bad795ef96381efc79f541123ee47dc0ea593ef58dd576bc9211dab85b906c320f52ce2f3eb821b70a6899fe676b9feee5fa48ecaf35f7376312f7544ee77f1fe457f65a1b72031f8178af4365d09a7709ddbc565a8a1975b906cec4b1f94eb2e12bc3ca75f3f9d42e0ae245111ffe58ee72d09a174b1b41f639d4c2dd7173891fee74bdf2a2123f03a2c7614b249b84fadbdc12f83efba96c797))
(pk 0 0 0x0))))))))
(br 161
(br 137
(pk 8 29 0x3992348aa23f1cfbc76cf8fb67c6ba324a6fa64b992adf8126d33e13f6732fe5c55a32b14637cfa4fd507a1c247ed5e3a968171d6f5159d4dd7ea3de063303bbf2f4081555ab0f5adf64fb22d788dc20777dcad5dd053b6ab82db7098af97aa0c5623db846af02928d6ea11ebe7c4e2aaf9f601bf3a891884981ceee4b6c8c760b3701c6e5a33edbb74ec0f4aef4645f85012ecf2ccba5a709712cfbe596ab83b4a095f8e60ecfb74dc37252497f8e799cd2e3209d71149c125a54d50fef44a95c9eedb19b7aa8c1d6de199b8adf70f4316ddf719c56bd4d91ced03778b4262f9ab1c75cb0b915ce73ad)
(br 127
(pk 0 0 0x0)
(br 122
(pk 8 37 0x18e22d8fe29d535ae12fb59e5fbcee0b322df35ee2224ff86ae0eaa5751104d52643241bb1193e77faa0dfefb8ac22778b83e5987b94142fff8fd8e928b3baae0f6abec026083f5fbdaf088f93f2cb9d8e77305064d89510fc29662b1ab976a1a966e577c2e029a95c9b1f9dc5a55f2c22971b2520444a77da93e12af837f7de2c4460f04cd72bc507c57b73bcff0f638b4d99244f3c4b8495e3383ea2a3e754581c07bfcde28243d446a13cf2fb94cfd5059b9ccd6db33c0d5c17dc4e7b6eef7a82f2d4c76335e87a036e54b)
(br 91
(br 177
(pk 7 40 0x20c652b89e9d4e6231db6f6b8fd961e89c6657ee5b502db5725d302cc44f4b227372480a549256bd738779f074155339a571392416bd519a124a8952bfc2be28543cd98831a614ab6a15bacb231078ae5c159d7b2e4d80daa137d845de55)
(pk 9 43 0x2ff3c00fa87a92b5f6ab3b2223970f14945dba2208df8b2c17d803ea4c91d7ecfaedfe1e12cdcf1373cb4cf130073cdd0fd50e09320f719df6135ee5934a093f9eff07b565cb352a0c8d366f56d72ccf6dfe455f2c17690799fba01d536634c7d350659b3ea578aff127abbf78bbcf6d5f6ff2bc4a1765aacff3b89695cc165f7a94b3738d52fb549ed7809b35eea34d5923691a2d09b9506f90abd0199e55aa9ccd63b6e46baad35ea0f6e47a331563ac8d52212ff7295ef15f24509936d547cd9a94d2cf8eceef55ed2c6e530587735dd816695e5d892cd96e7016ce296142ca6a25133092f5a6e7013dadef4cab05fbe0959a69b92f9ecfbc52a718e72a1579b6a453596429cc07d4ee3314b9a0e33dcaa394a2416115651b564bd6310936f0a992bad572a59a6855ea314c95d6831b52ad323975894b8fd8211df269951b425325060bcb0544f72157de5711f4d2af92c9f48ee9a968b6de120b3b0139b926e0ab6a3579965c119ce625af57ecb458cfd4d2a58c4163d0a9243c3b057728b3b8edc136bf70741d961534ccdf361547419cc2a8a01fd43c241602a6a30af8a6d5b90367daf517d844d9bfdde552b))
(br 107
(pk 8 36 0x24996ef9e36b9f7583bf7afcd3cf24988ac6a678da2d3e0df3db30bb12e78ce926989dafde93c6ea2fb6d5576bd3e8b1af8a7335b6d7a331db720b52c038129af3a3e071b48a1677c752b3e059b8d781ccf5c8e7352b35a6b3c67d9ed7aae7597692622ec35698d30ad7a7c660d73db92ddae257689d7a0a1355df2473103892070bf533cda8589ddbdf1240475a3e0eaca06ddcc199804dcd6125fcd5eb83b633fb60b232a09f9a543c4ddb05bcc2947d8ecf8dde29b37fb72fb7781832df4eae1015de78acc76cc9b33ddd16abb5e9f399adb61b5e8cc760b0780d4b5933c0dc5daeefbed5734d3e8b5d6490634fed427bc6af1416736d8ec5abd19b720f01a976733d55aa11)
(br 81
(pk 8 33 0x15aef50d8945aab05b54af3a809dc0c66157e28f4f172dc9157b6476d40f556efbd5d8d51f34a959f298ddcb3a8d414cb0faef83d53663acefe999636f303d5e559258ea3bb16a69a659954297abc5cf18f06bb3140bda817b90f40b4902c4c0ba20f739b9db3726e6fc3d0794c46e77acd31cbd12d300e169609578173ef159e54014824c9a4d62c6edce59a94a6552cbd46d44e6cb1d83c2427b501b72a5b6c16bd19ebf6bb6d96f33585d44e6a52c83c2612335eed5b952caa0329f7ff800b9547ee9add6d46a25dfcf78adb39bccee0b0f4763301a96dc959b511)
(br 115
(pk 7 36 0x6611429a60294c2f6e01338d2db27bf4d0142ca6f30b849aba6ef9666d969adce05a485a26d70071b84f3a1dc7b7136db1d1d6b3b4dca15d31dd1de6e71a9b6075d8eb7dccce703a97ae3ee261e3be7cdb8b43df90171c486a0939ace1466165636e24dd851984e89502b442aac5581bfcaad50ab03d544614b6ef30f53ea202fb6abe42e2b198494fbc1baad5e2adb3)
(pk 9 39 0x33c459d73c7fe7ddb9d14e0ea8a7a771c93be7f19824107f7b943ae795ee33bcae3503af78aeedcaef8155ef9cf3fe5733cb1209dc1e364d84f6a07399ac7619ed20fb6a311267eea5719c15e7e78884f523de3549e578eb6d4483e73bb72bfdd378a0f209dd571dbbed5cb33df77196e7720844c14aee503b924d8d4d6bf55c761b659cc27ea67aacd980c55937ee96a5268946abb1e856a6336daf41618e693e95f4b419cc3563aec48c6da83cacea18b8f7a470c76d4ac4c0b353d66d2ce4a15aecccc7690ea738b34efcb2a3977061584c480c2866418ccac2694bf19d10c7c50154cf14cf6cdb04b4dcef15441e474967cf52fd9f4c90391783a93dda4906fab194d064739b6c2bc59a6d4163d024af3ca86e2af1c55f8a6cc2bc6ec75589c17f614aecee0f34cb31a8ac0de3ee4af15b767c3fbf4902aad8e27ef3b9b326f3ca6159a634ce78b719dc7625c73587a533ea0c92a54d7ac8ef14af07966cf3a8089c135f8c5344ef14af058959f76db67c5aa254150ad2fd4faa50146faeb5d95e6cc1b9551228da8351966497d85b759f0f4a63f4d7cbfcd3314aadabbc1e0a669f))))))))
(br 118
(pk 9 48 0xf5d9f94eedd7b6b3dc86f1546e7a243492cf167c99caf22b56d73662595ab73c2bd473fecaa5f1286780b9427fa93625bb5abd78c5f6dd2e9defd067365e7d8eff0882a5c763f1b82dc42406dca9c2ebd1b7fe057faf4ff6594ddf3ab84ee128347d45abfb3ff6adcbe9b9cde6d65de292e4be6fe73ecfb4be3a883d0a73c31844897fbda83c31db25cac4675fb2f88c65d47db68ef143a72b8b6e69f61e8daa9ff84b72f14ee46229843d6e53497fb692bd9e06715a9aaeb24c6b2be48eed6adae62bd60c6d7bbffef90a77d74dd8318826f33ea66b2089c1ffeb2aaefb98a3123d10f437862f5dcd71e8dc663b8cc28570cd6a3f6431211c7adb12cdb1267ccd2419f3f8a1f6ee2756378a992833585d14b38f5f702e5bd631893b7340c2efb61e85dc9f6af030a4bd4cdeb13b6d7ecbe79707a06be39477db19b487a51e70b2a21e78999fded5)
(br 166
(br 187
(br 125
(pk 0 0 0x0)
(br 117
(pk 0 0 0x0)
(br 189
(pk 0 0 0x0)
(br 127
(pk 0 0 0x0)
(br 120
(pk 0 0 0x0)
(br 99
(pk 0 0 0x0)
(br 197
(pk 0 0 0x0)
(br 155
(pk 6 28 0x1857a69afca856ca332468569f128f41eb84d2373a808ec2854be0a8fabdf22fcaebd2ee3f6120d273c724c4a37fb131a854b42bb56eab48aa32cb7253)
(pk 9 33 0xc4f6ddade9dc63712bca62327d34d25f99a9638f38171c46690f4af4dd702edbc5249746cc66240bb90cdb952daea26cdd377c764909b9dab3386ce964a01da5da9dc1ffb5f81ff6d3a8d3e22588ef4ba65b8d2cdabec615d68dfe2b29e4cde29c524333380bf6b2be4ba6d4cc94a5125eb5e68141f853ee68d29b136678efd8bc60c59376f18e7d3b99979d2c0771e940a77bdc530cf8a6b84c622c3bce63ed48b7307959caa5a9afd27b9c923b0a529459742c6a5a6c614599af722f2cc7e13ee942c6e60f2b7c8e7b5514f8a45df137107be5af248ec47fbdc81466d7a89a6a584abc5f857f7ced980570669238971c75b954cc73191433b38516236b9c7649db2911c2578e751a4ec2be75f94bb38dc8af8426537d01773b60709256a26cc25b4d7e467d9f78e7912daf2bd44660724d1e69e98f76e2d18e260f18caf2e8cea2120f9a6bd4d6e446db27c4b2e1183d5328999f45649b724fa940153658dceed7982e7e2115dc3d1983d3273b66739621234a96b24ee0f4183d0a1211ee66916bd594248edca94db999b307a49cea21318c664dbd9982074473414137d659974b1b9d87d77db03b2e512988aea3bdaaf95)))))))))
(br 108
(pk 8 34 0x543d45b558eef056a6e71f87e73ead6a5c239e678cfefbd7e7573b549fcf0999fb6ab99e3d34af8accf8617f3c8e454aed5098cc926ab83e1e8d4eaef5352b758e0a83398ec6ecbf50182a150a3f2e9ac264dbd5aac77d844af77edee42b6752d7a0765462be0f07cc13b85668561856960da546ef14a6dc88c4b41937ce7376873b5ef154b3b5f398969a837ac1f228fc1525466b2c8576d2ead097ab5406c708bbf899eaaa7)
(br 137
(br 127
(br 114
(pk 8 29 0x1eb2fec23a24f84e3e610c68edb9dc0ee5479af9acf73e554f9b397b8bb571d87af359dcacf5f77a4f9962610e860486927d9f83da25665f690c3eaa9caea9a2ae380bb50f2c7ea24f87ad60923dfb09ee8e257279cae21e9d5653b81dda4fb6e1301516e9e492623cdd545da59431893e9a3f2ab6e6626ce5359d788cc268343123926b7d1f574934d716dcdcf6d004dcd67ed787feaf9196b294ceec718c6fedaba237ef5eda5b4f2ad4ea02493ebb5f2473bab127cc2ddb392f1add4c45e8ed161303a3acab393e33552eb0fef688630c289f31d540492dd0597)
(pk 9 32 0x1d87d2b1f4dcd6536ac8d1be51bac335f4d0af88fb2b2facea22f9bb92716b41de93433e27e71198ffccd75109d28f3b78278e04c8cf9bd122ac72349eef3037daf849b0a4b2db0c81cee03c5a3cc253c7a236ae2a71639f9ab1f865ae51ea37252f7adee14f63a2d1e95f8ebbe4c2e089462135ebd6b54618a53338b1cb28fa8a6de8dc547e87b7218667e143f7d9ae0871bef4331322cc47de3e6c723aae5f3ec3797d57868fb6f1afa514a26ab93e5f47d5adb8c43df3715d635cf9d7975fcd8747f0cbd3e75c7f8e83d2504c7e1fd5de443a539574a5f528ece3f71fb35c1c47d2cd0a46948c263b51e38a9c96dd5a1eb8a69343d5f5cd965f6d2ce7e72988950cccac2f76e66d8dae172c2efda3e3f49e5f4351298dd5e24af548ee83b12f8b1728335eb44b96491e48c75fb3336fd322e6b6d573ecdd8edbcfb61c0ae3e6c73f094ba8e4bca33fbac93c3ddd02eacdbaf8dd1ffd98d7041f4d0118c2618c8ed5be5bb676db8924be14a67b71e9675d32f5ed7bd08d4c359f8ce8ea866132cfaf24d58b6f21e3f682b02f9a6e58267e496e9aeea79de97ddaa32e55))
(br 135
(pk 7 23 0xac57e65f77c26b288f9609bb68be67f63185940d96372b238c67d6ac2bb462a24d018eddf128ced765b9db6328c6bd5d02afd4ae779890dfe4129bba23fec92dbd452b84df21587dc71c9baf2bc17d86688d4a3f03b9db675016e8ce189b0c6673d2a3c6312b5e57926dd013abb5457a5f97)
(br 155
(br 109
(pk 8 24 0x6eb955a468af1eac959c1e9d4d41ed17692438a5e8f76e6dcbd0e98ad589bc920b290d44cf3608d62f8eef65cba256b8d69a1e83d5d2b057ab238da135edf8dbafdc5ad8712b5c6a247acdc37e2537b8bc4afc7e60a0d2e57f79e64bb822301714d41bc98d09b6e6095abe2398275119e4d4dbae9ca4ad71f414ac5189af5766717f7814577f96024ad5a4f87adb80506c113ee56ebb4275fcc66dde79df88d3575c3)
(pk 9 34 0x2697b809828f9d5163b53791c8ae5028474d57bd1117821b98b5605e2d62449b14d7828ed2e257bb746ea355c62f5974f590e756b1ad2635bd2f8d789131621e9bb96257243086a21cbed6ed6dd1f3b932158c979b7094ff30ad6449d5ea15856ea8d965d7247f0c2fc1ea82b5f437ad8eaeb01427ae8dcc6a3ef5b719b2f7546a3f1758243cf726cbb5e2ea1df89a35f14329b6e49de86b376dc6d72df97a14be3520e5c4888b28904c3129d4ba1e93edd55ddae50485354d427ae02cb84aa875353cc16f41f119f5ca4b99cba3c8918bb45f1fc35112b5caaaf012e2e65679a593ab74265d1fa5caf1dd9335e5c926e4a4856d721b5c0758446e999cd6e666aaeed38a997e8a43e112a3e359552eeef5269890c56fa3f725962f85625572ff89f425ed4d371ac6f47bca34dad))
(pk 9 37 0x6e8f3aa25252be15df55dda8639b1d6e0be446593540bae0ec2b5c4a578e051317c44af2fef5de09a9414af562d577bbe2fdea189413562f35eebfd8bef35e99cbab42930b946d044d695d4f6bbb4d7f7a37cefbacd783235672eb08e952b936b3b9c37b5e7519c626bb95f6bdc47352b936fb0cb6c6d3e9dc0ef9a529e673a8929bf75da4d336dc36928ea6ede8ac676dd27ace3311867da18955e4dcb3cd75844f336b5eef19eb44f8874bab049894bb712b75da26cce57967332188aae2f695652bc668f769d5bbca19eb4f208f9af9f65ef99f89a6d162752bcfb6b5691476497c97d960cf0ccc132b8927ed70a01097c8cc9a0a3b7c915166123a3db7469e5ae4dad5ebecd411a186692ea21c9f6dcd7be8242ace6acac33cb1f9abfbbf0acfbef291dd76bcc9b1a8e4eacd6636fcee6e6b9ae567df78c466d7afc6abd0de338ddbf4181c9bde77af9ae6663b671a893742ae831ef0833ea4f11b939bc6d7ca2cadf768cedb9adb7ab1841d72bb75cb7c30c19a7703a2f633bc9e8e72b0ad86ce433511a6bbf029d8bfd5828d446deee86bf0c362823ebfdd68467f8e1897d964d9e4af1a8cc1456aad5e2a3))))
(br 127
(pk 0 0 0x0)
(br 135
(br 107
(pk 4 10 0x61c79a0add1a6be0fb6db91c71efc56cf)
(br 91
(pk 8 30 0x2570f4eacb305af12c9eedbc266980a0db56b84f39ced73b1b91df14a466d9b9469b9ef5dad5929a27547c3bbf03aca5d078f49339dc4ba23a501fb09bfb6bcc4af0d6fbeced7ae48081cc22584c285978b9c69c182b6aa2609d80b922583c246ef1618d9afc49432b373af097ad4b059a3723d6ba6ed9f6ee26c1415a96336759a36fd8663d0ae3e7d3052b8481c719a460f496832ca31be5cee99a6834d77c2544dc0422f10f08a33fbcb00762d1467c4ea148dd06991b3da90c6fb6a66d9b301510971798ce69928978da235e9d9d4c10791405c96e89606cf)
(br 133
(pk 2 2 0x566cdb5)
(br 100
(pk 7 25 0x730f7ec923b12d963f3bfce0f9580a6ee38dcaccc3fdb0cfc51b6a7b53a805fb73f12395e1bc1f6dedd19c3d6dcd5101b5e0f4a6d980ffb0f61edc9a2426188dd8e029a696db7426d3)
(pk 9 30 0x3ece7da907b6639997ecb4d86aefc8eb2bcfef89f7e2817720176efd4b366e76bbcde2a892426671671b596f9314dc9b9c70f4761194cc2dcfdf1bf0cbae0dfeca74b0da37578d3e980ce2137a977adc83c4b19be56586f146bee4d314cde6886d7f15efce21b720ebd62349e791db6d67e2711eb5c06e984f471a6835d11d2544308cdafdcbe5e6e72ea1af54b5178a49338cb0a24337a960a25d9c9b1f8ddf2cb6bc7595e9bae14efe183def9a607bf63f658da9a5318de291ef4bf3394be99f625b6036ccd713fb63a96ab866730a63a49c55e73eb9742625b22dbce7658cc3e8378a7ac14e4b2c534de3cd0cce29a476456578ae76bb0be77229633e2710adcb74ecf1535f6d98669a3987c76dcdee174f16f4330a57a6f13184ddc88d4c4807f7231a9ba6f92488c7e3b73bc56b974af39ed8c7fb12d061309a5033616e71cd9a37cba63a489652c62578e7f73445fd9e57e36be4fa072bc26258ec633acfbe9b6c7a18e3328f118ece735e28fd97f6067d80db90f2b1ddb92bc764914cdb1d83caf77c7a566df3bc5529d76bb7)))))
(pk 8 45 0xf14438b079140e4ca89b6eebf0f41f00974af1883d7edd0246a3fe281d3cd88d348a95c664863d07fd427e1898ee4b7d90c4b1cb20d61b854659724c57c809748bdd517d9ebae7af7d8e127712f6a4def2b0acdc750a0ae1e5856226580f6d76e0ad70919f7ea996ef3f02986dbbbe2312dba470573a6a9e6d75cba07893a84d96e51aaf8eee77283328ea87af80f357cb9cea1eed435792a214b9c4bd4bb16659b8daeaf8a1e7aae71a89339de9255f1c093388824ac3378a9f144cc4eb40f619afdab679e33efd54cb0cf0ceb384a0cba8f9647ee7bf23bbe2225159b36d8cfbf6bbec569267c9e67ed596d7af84a5af65affaa7d5707d37c52a9cdf27709a1b5476376383e5d7ae2dca9603))))))
(br 171
(br 115
(pk 1 0 0xab)
(br 137
(br 117
(pk 6 17 0x1c10220575f65374c37afef41e845ba318695c0c2ebe89ebb4c17ac379d6337befc8fb1bbeea8afa51bae75fcd977999ef8ea3)
(br 194
(pk 9 29 0xa159cc75bb44e5502fc86c4b8eefaf4052adf826fbe55944adbb5cbf7d82adfa0d6712bbed7470b369c5fbe829b8bb15cbf98f3039d80916264cb8bcea19118b93cf6f6baf5c62e1f4dcccf3dd0ad7c3d582f5bec146eab88c6a56270bd288eaf38bc46bb1bb5cac62edfa386e66f96d950ac55ba578cd7e07e2154ad7e578182b1511afe6f38db5da7f1c319a8f80b8c55e55e85d2b18955c7af0083894abaf36158df4e5781b5ebe5c74e15ce63d9c4fb5dcab395eed6efd94ae75fa8fcdb73ed7cf94d3301c3219f6dbd1616cd49e730dd8e4f57a3379d390d1a1bc7ca731b9eb42fa4f9ae2db975677a9c6fdf24b83b921f5d4af053b9b9674b994f9a30dfcc973192fce224bc0b2e3b2eb92d726aed2e31d3b6f798bb25ff79725d26a325f6f39a6b6f8e1aed8141b3735fa84f78b9c351e7ecb7188dc2de57113b6f4a2f6948d72576e2834d33d5)
(pk 8 32 0x1115cb814059716f3cd11fecbdf5863f318b8e3ee69501a8c2ce55136b80bcc7ee30ca8cad768b1d8ce97150ae195e728512d387d9512837c6576fa83a8fb1c5a7318d06a30969c8d3ab5dba5d2bc2e6e02814aa9d8e5b80cd6a3b2853857983b1c544e4f98d0cc71d8166b9564c93732197dd2baf4365b9ac168e21db7df8fb9a73888fc878e8fbcc8d10edbeb41acdd573a9e1998b6e56d5b8d763f359d516d70b8ec6e63aa81da31a95e031501c94a51913af422ad6a8876dff27d)))
(br 117
(pk 7 46 0x1164b4de49acfc1e1eaaebebdd063723475596b909ee98284df21f80ba28952bedc56272dc042f93eeaae22131234e382297310b2bb9707abcbddae22808baae1e82b1fbe7dc2213aa4ba2c058fe29dc3f1bbf778a09f90501110fd1a6ed3c56d74bc3097fe1fa5d3f9e07e8fddbb41dcf1b6db5e0f9b305bd5cee25d6d54b2aa9c0653)
(br 184
(pk 7 26 0x66544f45883ea32cbc57257ead6d844198892e0d7772e0f332f70796af95aee56ebdb62affcf1b7cf86153b0273cba532382ea82aa6f154659436ab92114bab69602b52c2627a25ff4356b545a834d69530885871e78fd463b78ada896de4983e7355d4a47052ea978e568d83b2ad980ccf1e90d554ebd)
(br 160
(pk 6 32 0x78ac7769cdc227074fbf67574cf157deb096bc8f73864d34d2286e0e7d3a91cbe2dff31cbe3ff1c6d07fd9f4473726c5aee579df6cc3ba5950acba9d0daaad5196422db0d9543d)
(br 86
(br 122
(pk 6 31 0xcf53126905d264faaebd728c4cc6720bbe0f7a8ecee1b78afb0583e73710f4ba036aa1a9d4b)
(pk 9 41 0x1eaad4b096e8dd760b07b9df7348d4d30529b6a0481b76b7ab2b943501fd48e3b66f0d3131889b5d3d41e688f4bd767d79a6df7129043e1746335eb1983e7365764b820f93eabb5e629ac53d3b6bccf2d719b9462bfbdce10c4d448242c072776fdb6cbd31b74da8bbe71ce6752bcb384aefb95571d93e276b915b60b348cca9933502fef6a750c7bbda8ec1f7acaf22b6cd6793eafcd25d698c7bb9a05311d4ca0584c2edb1ad95f20f1a4142797f7a24fba58bd02fd9754b5eeab9df7b313137eb1db4cda98c62db198fa2469770d58e730b00bc7fb470795a98d30d44f8a028c5fe0ebeebb2bd488ea07c766e289dcab3bb57ff60eb6cdc165d0952dc2a6d99ea3305b6db526ebf9ca83dd51f44d6cc7a21df2752294f8ee33bb7416bb158281d16fb8651e4734c246ae71b9a40653111563607b8664d2b8ee12b17f767e499d4b2559dc1b11022370ddae734c0666a56558ef93bb9dae55965bbfe5f0f41ed5cf055af2ad4b49e7d05b742e57a180c662ae9c266b6c159eb69afd7a150af9fb0585db63304703b9fecd3051995ff0af98fb2aee150f01a0d0c2422a6d50d87adaf1))
(pk 8 38 0xb393dff2a6cdf215d30dccc73612ed6bc5a36a54ee57849d9cc1634df2126d514e6d215db5373a5c1ef1406a5a8cb286d50f40b5584455aa812df61fd9eecab4ae1377c55ff8b4ee2b2f9e0dc8a332a0f06a566a5d4b39a1b554659018443d2ab6fd41106982ceeef8eb4519a9b9d4b4bbd65789ce3a6593b53667d18c0ea59b79b8e6c66e7092a15f588eee0b014ab6a6a15db78aa60f01a1b5ea32c9cc043d08954ac77c220fcf37754141226db27ca3770b75db505c5a1253ff399b37a8ec165d711baf50c06a5d6808aadfe974355e683dc4328f7abcc15b66915a7)))))))
(br 160
(br 191
(pk 5 26 0x198dcace6d7162114d235b56de3b5388c4f5c90752ead1fa8cb2db3ff9dde5571)
(br 137
(br 193
(pk 0 0 0x0)
(br 120
(pk 5 16 0x11d14a527fda5e9ca73195e1b2f87a271a8463ddee7)
(br 117
(pk 7 19 0x399dd7bc334f9db1ccdf8cd2fbd9b6cee37ac49afb752081c595f224af038df5c86a6645346fce1e81ce18add3d03bed48b0788e6995941d20e38e75f5636baaea25a389dd76db3abcc49040e1ee3a4d1b98a49709040e0fba6bade6c70f55729a89d61dc6e249ee7ced9c79cea328bea662bcc1d0f466d57514501)
(br 89
(pk 5 21 0x522372f8e7b66b7086f3433832316958ab95de87a453a865ce350b89dba1b)
(pk 9 49 0xdb95e553791ad76adb793214aec1f358da60a3ee13b854d51be2d63855c2071a96e8df4794d7bb5e18548c04b21b6db5e2413e60e8fb1a9ce0eb993e232aad5df0f5b6410da3aca15f9052a958ccaf01ae468e1b18dccaab3b56c504fe4acfb608a95e0a3374ddaf308ee5015e8ceb25b618adb70e394f56562d0d93e18f1e57ae3376b6f0e9cea0d7130cad75ac90e7069a0e8daf353d9d5776aca03fd8c633b6e43172f5c17284955742b0a7deac4fba82799049dcebce08ddbc5caaef93ac35ebecd4bd2a578562a67c4fb19936531aaf414be4abb5e6e995e8a095c9ee5495dac9955cab919b85668c4bae482a1b84e61a8aaaef30d618275695c8fe7052ce67c449160a1b56e669c12e720b5c75af51e777a84d1f1dfec6ea6150a895d6aba9de6158fb994312b957dd0f9ce77721a09c5cc53b59cd4d6e020671233e2b2151e80475bd48ae77ded82554aceabe06a49e72a3adf2732644602bd76bccea596d86c29123c70dd3cb836e73581c64124edd3883e9cdb6fbbb6ce0b89bc37bb4d69e6db19d457ab708326fc40e353b891690e3c75e7388adf2772bc26fb16a1aea5ef511)))))
(pk 7 36 0x479652a667fa485696864127a61c525d9854b11884d1f23818c24adb92ad7238dd7e46a98552f442baf0c12a1d9985399ce3fefd454b4bc8d24cd6832495e8a36a5ce63b1b878ff2bc911829ee5f60f2a5d18b5e472282b03af57e5405c2d78b143ff17e555e15977ad47d41b945359754b47c92e74309162554c6735aa15daa9c7ead07546596d845de55)))
(br 163
(pk 0 0 0x0)
(br 133
(pk 6 31 0x9aba2e9184d91436de3f185324d473e9b625b6e4743374ff6a5903d5e1f853fe5dce4b9521770aa9afd7c2e0f87a752abee6cc5637)
(br 154
(pk 5 19 0xfb5111cac66579c42ce0a4c31d2cffda9c7e4a854496546735308bbdce55)
(br 134
(pk 3 2 0x164e61b95)
(br 191
(pk 4 7 0x3723347c8a0b7fa995)
(br 187
(pk 5 27 0x45e147d4524daf52c920b4b95015147d4e86ad6ab6a2c47e73075465901bbcaadb)
(br 137
(br 169
(pk 9 38 0x2a4789f704ede4291a9665dca317c82bba6e09e9b9adf249936dbc1f0ba0c8c08cdc8f72b5ace2c88df49f2f65e9dcc02956e91aa2a451f2cb6c1f724c5571aace4fab50bb6f7da5c4609b9c31f22340b6c777ab59c4ab53c8dcf67ba8f31789ba73a3086352a24765eb97edf2db93e2339854c44b3d137b1d4aeb3b6ed730af475a3df6b25eb5947643abbccba3180f2e137cd38761423370e6a70485e1b0487b786239eb918b3fc9d887f6926deac6b893511b3242d46fa18cda5736e46d5ae953d234288d26eca7dcfa4724a3cf9b398c07baf88434fb8c6e131841e9e8a8cac11c4de603c34af4e03d95457a171ad685eb5dfbedb72e84c4a2d79a0dc4a3cabb6b8ddc6a31a937aa1b718bc271732b23eb79c4ec48b49f3ba5ea2130ac97357c8ddc4aab5abce00f7e733b3149b71b9d0d545fd389ca7d71b94e464f8d5342e53aaaf4e254a3e33eb54fc1abcde777dd1e07568cedbaed4de3f23527b5d825d1bf15eec747590fe41749f30fc15efab4790f5c6eade20c76c0e6b30977ee97a89190cba7d11b5ebdd6513a88ba624917314d5906627d9820e97b062413ce433f47db798a9ae65e8dd76f304988fcc551dd2aa8dc6d5ef)
(br 175
(br 135
(pk 6 26 0x17c633527ce7e2dbd64a6bdb5eb04b148e7d04f56ab9f77e7df68e662d70d467445f2d2bc5f0a36f7fae4337ac8ab2a6ace4fbd47fba0bff65633239cc8c59657f9)
(br 127
(pk 8 23 0x3a8ec9b18932dba8c63199f7f22301774163999b1d974fa95db7dd8f3142618968714ee26c8b477740bb749e2473a3025f48cbadba757293ead48e5d26cc531a67377824d26ccefc2dc3808fe58efdaeb8f19eb416f119c8d4d3582744ac25344cc4a1896bb4f256e3aab82c4e0ad55f1f9b701d68726cce09a389bfb2fcebc5df389280476d638cdae256d71dcb4fb4d383ca75716b8ee5b871c1fb5784a2d5f07)
(pk 9 27 0xf30731947b9e57b3823c1376ca2ce16c52bc75331a967469f25659cb5f66f37de0c49c6af82db8c4ace605de8d45abe16f0acce19c8df273091e098d0d828c5f1a045d4f3e30c91a0a73383de707ec57b18626e99f5cee0925e3589793d6a2bdcd68f9791a1bc16b3891af1782526db93e38bcea26fc8f2ca24da3ea2bcc04bab2f88a2bd60b6abedc93af041ac220b21c4895ae4ae56173cd74f8d46fb92e2f7c823876a988e0b6e2475176ba9e093555c1226ad5aa4fbd66717e2545872d3ecf3a2e091a47968c5b727d5e7dd68fb7d04b653eef42e4fba965e330e3218eb91653ef1788a464dc3b6e4e18d5c7511bd8bc5f3ef82f8d06db292fe0ec66baf44a3757eae6bf693e2b338378cf44339f7c1bfef17a5945c2213568afd50ed1cb3be4c4bfb193e7d36333852fc499ad4625138edf22d2faf5f6518ecc334485b9ee57ab5aa09ef08b8bb818c68149a82a0c664990151454d4bd7e753f)))
(br 135
(pk 6 22 0x3ec3af6df4c6fcbaed24b5c1f2fcd42bfb46f8b52e24af3ed7dba2297c7a594281256d730cb2f11f85697e7)
(br 155
(pk 9 35 0x52b1b7919c276732eb1930e46a31e7d670d9341bee8b238b924378ce565b8eb24c358b817d5af5b7914b7a2cee0d575b595df965e131447498b28adac2ace4920fd66d017a34defa053957faf1d6f5a2c4e352de49b85459eb5c968b29595c89056e20a5d6b24c3d55ddf0496fd814357689550670cf4492e64145aa30f4bcd95975f70caf06a552495a1b6f61dae4672cb6749e628287a49b94af2196b742b97d70b5872eb6e1bd65128ce356b88c7d10c485594670f4acbfdd0b95e620d42e772cb99121947979b67a1e82975f631b882f2ed72792bc5abe35e71d76ddc11235c4fd9b76bd9c15c895f35e5c838df0636538ebb56476dcb2f05eda177687a1bcea2d5782412570c3ea5c9deb55d65168ae4f20c3795f4483bf1adae563382925615af84b57176899fbc6b8637bde3b18c8b5a07d5def19c4a3065ce09ab8af91e7613eb9dfeb2ce6251e5d50d635e8fb5bbd0df5278d4ee970ee6d6df7edb8911c2d796aa1b566ad2fdebe72a18c5eb6dc93d7cac6b17795f60ba3827d67dcb8c5571e475e57d91c62fba4fdd04c311d5e7d9adab66f2dc8a2b0deabc1cbc35779f95aa1a5d1e5f158511)
(pk 9 27 0x1ab1882dc941b6efca3ca6edd8330c4ae36b800c3a2e656053195e073bd2e91adb41fd8ce0b46b4186195e8353072ca03852d093bb75856be551cc6c46b744f53245feecae5d4f3639a6c4aa33ab5db6e335a893dd7597df6231245998565f14c2dfb0dea6f26d1be791db946a115f8917ee13bb6e7d122d24ab466c6353daa5f3efbf745fd38d4af19eeb049379ee022bea7afc492413ae57aeb31657059946f975575d72ba4f0af9241838ec27e73bf5c33a6f2bece088ccbe6ea6caf15bedce14121f6fc4bbad71584744968bfde090ad5d58fa4ae56aa13dc5e8de92db97d7bf7b94363a8526cbf5eb95c6d722324b84220d4ac23af7db5caa0dfde772f892fc8d2a8d4560cc6f3af79365e6f821c7c1368386612110cf979c30f05ba3545ab524f2ff781cbddbb5c660446b37d7e230d3d6acc6b5d76ea09a727cd755046b4933b99e1f106dad49e5789dab2a9c4ac05aa2d38dfb75ca35089e56518c3d0d82a8914fcbb0997)))))
(pk 6 26 0x24c15bd4af3afdb93309e20f00aa6e48488a5623249505cd1840a88dc950513a5726c46a29719edb555ada8fc06a7074e65951845de55))))))))))))))))),
(br 180
(br 160
(pk 9 38 0xefa995410bba6ed61c05fae4b2c6a3f4abb51e12fb7ad060ff1075762eca8452bc41de70a65428156b7f71075fe3fad0a87a9cb21177b6caa397482daf0681a357cbf5de3cc1959ef726ed1992956377bcdc576732c9f434d73b1187816377b1ecfc39f78368c8a5d97f6c0139d9004e5de142dd3848723f3d835de0ea9c9916dfc0b77c625781b29194266cd3c245b477f6f85a9f4b0b8f21cf982d291d84b64320d4dd8c53e9675354913e8ef5f3ab3d06eb9deed0a2fba6370547836ecfd02c1d3b6d4cef935b35a7541b6c55fa3f3dc3ad9f68e596bd7b96f76ab49b18dd3798568a5c2e117b7ad060ea96a76d91d7e8cdde55078e4a60d6ce394e29f784a4af1ceaa782ca6fd1308954fb0ad1dec155f6b421454df697198095144c57a950aff906e2753bfd07b1c22ef2aa9c72ed74b6c2e0b09b5f7e2ecff3fa6fef795e5d899752e120ab38a666590ebfaa24984c327ea0f63393a61a1d7bc260d13d9e98adb77d0c9c1a9ec9b5ee62bcc7e0f43052a15fb2c8571d2ead05a9dd2db1c845de55595af0689ef461d7e3b07d07c42b4e6b2cb1c22e92abb5de0e8e5b6f505b5e0d1a9ed5b9f)
(br 166
(pk 6 20 0xb0f9e0af3d4c155a393a865e96eb92ff52db953b89ed7e057f7c534db533983ceaad33c080772639efb47fa598efb3a864ede27d6e8eefca97a6a0b)
(br 157
(pk 9 32 0x1743f1bbd865965fba87513a73ef88327631deffd35091e25d0e38ec43c92f93748b6c428a217122b5a575ebe5e6ef6e54b1383c04a6079440b58cc396f008c86f0a416bb02fb4faa609c08287b895d3ae79b630f03e6f78130f13af797144175d879260a54dda9ad8c0f53d68c8dcbdcb4788f45de87bba81e16e30d0a62cc189c4b14f6f00c9ee9ef1b8069c77816b4d096ad51749f5b61e59ddf97a78a35681658dc162d83cfc6e8d727808683dc6f367a4190f2bc1ac2d5acb01197186f738b68f51833066de1e569d7e65d1f8165dfa6a164f30d19459324514e8deb3e8be977f16dc68f738dc0135926b394dea325f738d43c0d9a013f74816fd0a1a894fae9d9a5814ac86f26d2ea95eb9c083a2c878c40fef47b6f289bb32625f33cf6535161ee07bea9c66c8d2e82bdd6caacf)
(br 151
(pk 7 23 0x38d08ab3d2bab67167fe8fee2adde95b0b1dedcf4cdc2acf2123aec350b0c9fc37ad94b2afe8878916f1ad61ee1bcdde172502cf6560acf7c6fa28a1c763b5dc91b4af519d52f708f72deff1b8acfa830cbf52b9ef2cff216e4427edbcf1a253e8ace60cc1935322daec6ee7659d8d69a7f26e7a9db90897aaaabb74f61e21bf)
(pk 9 42 0x1bb8bc6d419f47583a0abb530df9df215130df8c53a73db5eef0682c02c3bff539ad7a8a1bcc8ad901ef53fc1fb7869d506d7b581b650e6a74b03d640d92219f382e9a757ff786f1344bc39cc942643f8935f49a86ada726b88503f6cf6e3ad8562c2255019e2d6531b84d0837712a117783aa7769f5160d2a83eff1b7bcbf5de2d894faad29e6a52c2a2d4f5b17242fb7f15a54bf95159cd45dea59541b9bbc5ec55c68445530afc8ff7a1f5c50d0bbca6e708a5722af5c6a5ec8543daf06e395a3acfbf66ed16c6fd1584dfe61f8d0bd4b26b6d8ccbef34308954ba12976e54b29856372a95df2bd1dab63042c1e7e1fd34a9142bf6836d8571d2e1177a9caad784c160af894c7e0b434b96f0f74184d8e842bc60fbf3f53477cd299146a14e1c9afa29dd9d50c14797f7fa2c7e4e2dee715393876df418da8b1178c852ff0742bc456bb0231cae59f62a55fbc250caa1171a5c855bcf055f438b64c91c2b5a0b7f1583a148fc85c215e58878cf5cf6d8438ffebb07ee6350b81342f565b6f7b1cc64ea9a0fa189cd6e33741b0e8fa3)))))
(br 188
(br 122
(pk 9 35 0x1b7872827fadd162c47e469ccd61ece68d2b8963b6d8cc26b6a5b9c54cf1b06ca21b51bd61319964ddce2a56c8aa3422b64516cb9658cc6efe0d9af3ca6f1b74a0c72d5ca648ec5b264f1b8723564d489148bdcf34678dd36b7d6fbfccf8b0249b58beb61cf9b9d16a58ab3dfea463c1913e36824786c569467906db1d896a30d6c8496e1badbf54b1571026a6786daadb08896127b52c55f4064e54b5b0b1086a54ffcf129f416a5ed0267f06934a81a85ae020956db39e06d0926cf0f7127d2192080a3a17ca8340dd70bbf506db23d286528761db25d4597c1be3ccfd7771537c1bc2af49bffa24c8297a3a714ad8a8379e290851c8ed483242166a7d8f8439f43df8c2acfcf8dd3d8d51dc60b3a50884da210a21ff26c6bf352c2221e7374872c18a3d2884ab3e030c1c9151659420dd0f7a3e46bfc165d51010dbe5cea567c66daf0952d9ff60aa96fe137f8ec7e374d53ba44b6bdc6d908bbc1ae71c9fe2b9e0b69)
(br 162
(br 166
(pk 0 0 0x0)
(br 154
(pk 0 0 0x0)
(br 168
(pk 4 6 0x10aaaad0635129045b)
(br 137
(pk 6 15 0x7fe2d6a312cbfa71f88d3248a4efe8d7ce0d999df960ccf6dbe5b8525f5e905fa0a26b6045ace435e9)
(pk 9 33 0x137c66ef6d86f5583455aa86c11aaa976da0ddeab26a7c54aac9f71658ce9c22372ab1b7d8a955cc9157ce0d6b74c02a9d4dde14b6d56550d8b1b632651781717d3eab15745dc53e348a5553834f6a90d6ab1bc55f4ce443a948e19019fc3929de62fbfbd6352c903f4e5d3ccbb4462351af64e4a71b04fa925e8e1a89bf6bc7adfa9ca5ef330321bd4b4f23bd6149a39e90148ed645faa7f97efea7749e4b726853bcb60d9fc7c47c4bd874d7ce4419aa227ea4a448d8fb2c66dd3a45c5ba3bfd4a1a23e1ae903754f70dce16e1afd0de9adbec8af537c99726a90b88731abf17247035e6192b2b6462dd74c5884cffbf6df275e458c9918def91d523217e68f711c3523d3e3e3a71f5ff797e8fd380b1fd516c0e8cdfad91b6f4ddf3c91c9ab747c79d517e188fe65fd386647ef35428a3342ed795e86bacc6b22f377c9bd3726b368f8b90d0b95f9647e25a3efd23848dd28c8a08cd3db7c58c8e84f2ebbe310deef74c26b3615e6ad577a884dfaf8d7260cde8f337c2ea90651c3dc4389d4117c34b924f2edf94a2edfaa69ca96a86b9e91dde14e43e343221cd552bf0f765cbd4eb625)))))
(br 102
(pk 9 32 0x3fdfa7d22a8864a6ad47635a946fc4371b1c88a7e3fcff8cfb6abf8e3f6cb719fd47bd0b5c4e027c9d29ab273027e6dd6bdfa6aa36ab5a6aca62a2cfa250953bbc6dce033a65106a746cdb0ae752dfea6068844e132dc3549ca7d18d82b64be834d0d352684ec89ba9937c0c9d323ab960354e9cd54de713ae9a9f7c7c12eaa5d4e316bc530d0984fde7794e8833870651c351ee53df451192fb9cba1353a74b7778ffa68b393cdec4d5923f7c98acb6ea754b35e24de3064a606490e37a8ba67d28c5b6311bb6517b035b1eca82e5f55629a9c1adbc15ce0326d06558a84a1a8678a126f887e31c685f404424ed6c54a6dbc4a1eee3cb2b69d150354c87d4ad90c595b108a9ec76d8c363ca3a5d4886fced96b814335be2419a7d94cabdb0426fc455cd13905b6cbff037172386a5313874bb34d1b414ef138de52d6e09fcde435311290d3afa79eb9b3b636fb1197cab7fa918f812534286a25f1da4f4ba96271fb5c569427a51f939d4d34d61a8740d976d8069c0a7e057b0350887ecaa559cc78a79f)
(br 92
(br 232
(br 52
(pk 7 27 0xe436cf4ed49bb5b3893a9ef3ad8fd44b6a5e13dc9a9ed76bc8e88cd6cb1a89e950c42aaed3bf3e678a8569c4e23d6dfc2735e6a86fb53b2d9f1cd2c2a53074aafb0204caa95a4cf33fbdb956fa45311)
(br 196
(pk 8 21 0x1e4aabf645162db5d0dc42a6fdde87b443422aadf263b51d59b16d4f4584c8b37c5f9567e7c6dbdf38d0a94c08e2fb2acf690847f7e5f3f8b6dbedd9864ba45ca2d9e67b4a391ee2abbbcd215dc88f7e7152dfc691ded03699b9b108a8479302508b88e211b018e72c15e4ddf47c2eddc885cafd914bc76ab9df9f6e80c97b3f1f0445c8d8f397ab910aa8fe42db22d4f392ff2221e2e933da7a7a72cf94c736d723aefb72f376b3dd215693b69e1556c6ef3790dc2e192693fc7db7e9121bb4b63c8a81634ef74814e4237927)
(pk 9 29 0x14ccfcf855a4cfd719e5ffb34aa7bc2d8573f1f23c54099f1a51c698f0fe09b4bcc7ce30ccf271fec985408c98431e3f45b89546a3913b3dd286d7016e72cfb13808d5b9088d88410c7e3c64c545577e78a92bb923fd2d7064c053b5b6da18d6dadbe690889d8ed280dd0c7dde634d2cfb766db4a52ac3ad3d74c3defc8f6cc9b6b8d11f488ff9e0c9cbcef2d99fd25533da47f0367dc48fa5155b4cf33ea561d2ba5ea45f66e46de4275b48e8ed450c6aa716d16ded77b1d5a7aa7df97fc985cedf1c4ab4884447967aa809c50a5bf5b425d2e70519bbe4ea9ac985bdbe022b4b3a6cf36d3ad39fa7133c457213dc9f4c4e177684ccfd78d3d2372f276b4f4e343709ee4c2e9d61f6f8e479ad8278c98d2e156d2bb0e1931ee56ce2a87109b1d6ce34d227031e59e6b53b0e4cb85f60267e7c6ca767eb8a5d3c715066b6ccae6c58cdb55b7db0e02bf393d734bbe13ddb2df39314fbdba175cd9afb9435f864a7427a5befe354ec8a2c048ed499e428e29)))
(br 96
(pk 7 22 0x57ec67e3ec38144c533eeaedd0b9fceb0df7954dca3a152765c0642cf85788aa363cedf1c8e2bb569e9a855deab8d42eed2ad10aacf4777ddb0c2a157f6b91dce3967b492f67c993b45b7f6591d9f8fb88e4bf64df43b0e8b06f63189a4e34c6b1d4edf8aadcac99f1ae92fcaa36538ae7c6da2e1fe3ecf926db53348e5c79301)
(br 212
(pk 8 29 0x154b9fdaa112abbdb6390e5086f74a3e1b4e9df9ead9d2152750bf886845788fe2a063fb3c36f1a15468573e2fd0d9c11f1b41ceb3d4b7493a728bc7f5b23e04db216784e37ba48fd6cf247c3dcd42bf66b74f404d3cea1c2a77a16786e4ad3db321d0e8e27b5403df11da4cfe4dae15bf5f0dbb4554e6b7d875b48b64cbfb8a2d876df1631a76642e7115d97494fcfb5c8ff7c13da0208f4f710134bb5d0ed709efa23a326769c511f421efc98846eca2deb72df)
(br 20
(pk 8 22 0x2b9f0b89cb2642cf7d89c6c47e93fcbf14e3e3b3476df33c55a4db44e0f72989e6790ab7c997f07b8a742adb3ca5ec71f61c7f3b3748e5b7cd2cfa2f09e99e2a42fee925f5b39c4f07bf091f9d07ba6479c3b6fa3d9f164c6f3950e56c083786ff3fb631f89c8fcf07bedf14e74239bdf8261bce4072c24c7bf11b687c6a3edb485b26b8f208b750ee14eb0e9787bb6f9f6854f1f7266daa7b222145ee12653a3f6a89db7d875fb1a138b74728718d08bcbed4f6c9179d99a59fa5)
(br 36
(pk 9 25 0x3fc2b4edb778fe0610c7e58e413c5b7c53a1a50133da4cf270f29bf1f24dae1385432f7e4c2edbe26fdeec684ee8729f4b3ce5be77f7c06b647c4ec7d4b37d2f3a1dc3d22dc9d1fc9d16c384ecf8f06fed0c8f56c0c52a3b7f1f6df34885d0e15ef808d32dfd8c0496caa8f4bc765bb9e3e0c77b66fc7cabb1bec72e2a509dd0e02691bc7d47c04d23ecdf23f4a171f44be963e45e2ff10dbb404d2f221106a6e217adebc29d94242e7910a957c53b38be7e2918f89df55b26f811277efe6a9f4693fe950e15cf8276dbfc063e9d20de34a612dbeed0dec88b66b73d9347d3b4a694bd8708b5b4be8e89e3d69e99e1bcaab710ecc9daadcb7d9f350843786df2a2a580d5b13b3e3cef56dfc8f3945ba5b7c2b9f0ab488fd3e5be23cd364d48904933c69d0e863553f6452bed4efeed52222a121f3b0ecf8e427e26b96d1b115a4ed1c364e9ed9212a9acdf013b3)
(pk 9 23 0xa4754aabf59309470de23d2a7497711144f7b9c478601d1420d50f49a59f14abe790bfd33ca3ea5bee9121090de54db7f90e7861efe910de5f8197ecf2fba5c4d63f6df4eab179a8dd9dfac99c9aa2defc8e8fac9d29de22882bfdd985e94d5e72ff2c1be3e19b4d538193a37096a85c6c794754c6be940de4e2db4f562ef9d9837a951d488378cda6c7c0df64d1d29476453580e0d16bf3ff63a580d6c4791ef206d0f68d3ba33da4a6c8afd55ae13cc89385ccf94d48a748bcb711efe9e29e54097ecf0e49cfe192e94e80e599f00d6fbe3b56e97a75916580edf743b934df1fd9e47d6c8f4721a13ed7eade58adb2d4f1f85dd27f349ace6c6cdf0293a74cf811091e42c6d2c7c42797685ddf5f89dae5b182bed7b65f6adc7a94e2d239b3544f3b7be0dfae67846e6c743939df96f9542ebf33f4f4df7269923c2ad26dab9b726fb0b94c055b13b8d7d))))))
(br 212
(br 52
(pk 7 22 0x1fd0884d4a6a7b5cf227012754d3aaf1b9a8d81b068b29e186b520a35a0ddf0373872f6e31de4e3528bd943a9c1a53035b1fe851c54efcf3fc3e34d6b63280c548452cd4e7a4350ec8a304fd5b42022145e2bc47f67b4854a6cfcf81ee596da2c36efd4a3ecf29dffd2ab)
(br 154
(pk 4 11 0x1ff6dff9ee49ec2bc406e71c956a701)
(br 134
(pk 3 6 0x363974aa405167d)
(br 62
(pk 9 32 0xdde48d9041b393c9671c9ec1a371dea5b5be136c63f287289c9ec1a6b1b2fd0645e461ff10d65ce1e746aafce6037d47c0da7c1424467f3be9cf60d9d715b81b3283546b380c3dc0ea2b6c329c94ded649ea1d58a6445f2f07ba3f16191372652f6dedb11b633d8e46dc5163214d14767373b77fc83e3117c95395e39b74c14e726f419ed7e97287022980d13b75163645ed70947dd32f80cdcf65906f9ddf1db6c15c602ff8643e91fcab3e0d8473c74c64f63360fafc823622f7f19d6d9e3cc6d4c7f037d833b6368e2a6db7390587ff38c199e4388bf8c45ec50130e011973ba414996a9ec2e418f722f679ca2c09a7c54ca1c989c639679edb933c2beccf02056e76c2bc4255e418e4559f2e6780e8cb5b5fb5422dca0df6978d95b322cf2dc061a7b08f4856a5cd6d7e971d8fc06117db721250e7b20e1d16031f67cd4ef47)
(pk 8 28 0x1b61e870ca133f08e7f9e2a1fa1353e8338733fec10f0e7e1ee21ddfe90fcdcfefb1c872e92dacd905ae4cf199e7f0ab9e8e7d2735c41ef52c8eb68dbec3dc720a791b4faed61db953b6dfe2acf5301482b6b3c8516e34bba4ffce3a51d1646bbc4a71a41718a6729d3e8b6c361d4efb13819063706e851dae35cfeb62561c72fb2645788423729845e647437dbbd876e54b53f68ff2f3a658c3713c0e53e86a4978c9337e6bba4559efb11ddf420d42f5b29908295b9d7d8d91617237ea4e8b186516035f90b3dd3de109bd38ff52c3c7c2b9f01)))))
(br 166
(pk 2 2 0xe9cf15)
(br 82
(br 154
(pk 2 1 0xe3cf)
(br 232
(pk 8 33 0x17e2d83ea347d0b0ef2a2dbe46b9c8a8617e6e84c596ff6da5cbe1171bbdb952cb6b5caa5282dafc334a8f7cd8ccac9b8bd58773d2c12f37f9fd4ef21f84ed7370fc2958ffb9cac5fc9302f10ff0e23ef0ff6f8a683539823b2fb2df4377b14c348f836a6a761dae0a5f26c7683217fb6d96e7860346d7f165ff1d6c1872e46c3485b6d7719fdad9e069fe85de2ae7867a4cfe12b6ef7fbedc4f63f6ba9db6f973914367f03)
(pk 9 28 0x6b00ec99ec7d65d294a1f1f9aa35229fc62259c80744392c98ddf83f7f73a3ea5970efa4138685ae4d3631912b8a3c2df2cfee23dc7f2e429adca7a3daff362f86c66c33b1a8c720fa0c37d2833b7c2c64faee9e8d4825b54d7e0b1a2f1d98dd2eb8a1731f4a0d695e4d61c8de256df2d85cb6d7e7f53c5bafb6f1193e71ad56df16df42d91be5b9cc4aa295db7d9113b8a3e7f1723dd141f63eff931e764c24154ed53d734f30d7380dc6180eb6cb2231b14f9306e68bebf7cdbfa3cd6459781b25d714e40ed285b832ff8aa44a8fbff0e034d4be7f1cf485c91f3eadc76456d8b69be3920926dbe128f728f0e1ce5ba4c3f12c99d981bd8dd23916d1f479ab5cfca451f2e2a0cd77f65b6f80e2eb6363ade7873e1d1e258cdbcd06bf30f5b67ec647c58859e9ae90c92b7c27a9e2e5f5ae27e3)))
(pk 5 11 0x2bfe7fe7f16bc323cd2ba5ce4eb58e5c63f77a1))))))))
(br 196
(br 122
(pk 9 34 0xa89fcf719d0e1b2131a6385f2ad279e7ab679b3dc953d06d7539c836cf67d75a9ea4089f2eb5e12a599e2abd0c9154b5386eae15634ad8e69e0d849a70e56e3c1bbdc5b0b703c6372962b8e039a1a59ecfb1c0c7c2f95fd1359ed22db0e370da9e1963c063971b2dfaf3470fe1a2adb6cb5d4e6b479659637748e4221b5e91d8f4a67b3c8d1989606d286c56d524bf424d3455767c0844146ea752c8ecb01b1c843e3cc259ea52ce1a09a58458e04ffe32491d9f748dd570512ee9cf6921ed0a8e58e74a149156bba150551c05b2a927cfe5f7b69a6884f0aeb887b4abd6a4d8ad4b79bd91f1b10d9adb12ba5066b5e8528b2fb2de60d9bb8c067b1f91e842274e38ab3e69860abfb6f018ca596dbe41f4d5d63908bbc1aed790a95b420ccab4bfc046dbf9145b7480cd63976e7c25def3e2288f615ba492f95e9a032ebbcefe23fd95fa850c36697cb3ea5010952d9ff61c90bcc1482471d285ec6e8fa9424229752ddf17)
(br 112
(br 174
(pk 4 13 0x21b6576e2dca96a701bcd7eb39ecbe7f)
(br 79
(pk 5 30 0xfe5b8b68b07429725760ac3a3cb2cb53b8c069d67dd2bf7108bbc36c71c85c1f2ab5e7b)
(br 90
(pk 5 13 0x5123a135ba40da8c794f1c57211d0bdbbd7a5f7ca3e0f)
(br 114
(pk 6 16 0x24a94a8a5ba94fe542b9f096583d4c2b8ea7778e4aad78762ef163a1098434e3929b74af235f2ef0784b3ee91b)
(br 109
(pk 8 22 0x42cfa25784cf2155d13e86132f97437d9274384346f4cfd7090ca18f7c947f55088cf95214d09d91f29a5594855792fa4a8a958d6e8c686d4ffdcfa4d2b1deb078c4af09be4ad6f46507c3616f9917b2a894097b2abe4360f1bdbb1f14f2c83c9f2a8f2197d91592b294bfa36695d0e114215949559edd47006848a197794c36cb7108a9d9f52c638f6851caf2084d7b950f655360f2ad9daf)
(br 70
(pk 1 0 0x15)
(br 54
(pk 8 23 0x29d1717ca3c01a1d110852990fa4678e121108e11429767df2ef52d4e2a492bece14d9f71828c6e24b1ff0d9f8e14d1d5e10e3f2651ad764ba13ee9a7a3c9a2223e45c4f65d25294c89ed914733c6d8d1c50decf55a82c328f7c2a9f298ecaf2ed599147a419d141710884a3ea1c23ecac90924ba442f6ad5c982a52578c65d5128bfe64cc715d7086951f4b894adf29615760aeca8c798f34c7e247fa447d710a880d4b6b92455ecbac133c3c4f8cfb22c6827a7d1c51a518dc71e27f934a5c5df0afc8d97f3d9d8f69ae267fc885f38e7f1d88e244713529f8543eeb)
(pk 8 29 0x217e9c686f7c8e2b64f6ad4db455c37b766551c543a7b5c4d33f5728b6d2898ccff90aeed3dc9feab53dc7c2a427f74b65f27b1cd9c68e2a9e516bb6da533c218f877a11d29618fd66c47566c3d1d290c90f74c3a8767c47e21bc9798c4a5510d156a23f0d870797ccf21439be45e1918c1fd8e31a3b3436a6f918867d1e3e22a1a55e894bb1cb5fba15e220ca55ad3c86c77b0a22b4bb20ebd5fa52d16db8c72ddabacda2d1c53e2550a9f8543c43af11dece4c94db437ab58f35e94b7494f484f29ab5726494b7d767b28712a3c322df10cab3f5d8d0857c6363e7a14ca957cfef98e0f152ca84cf5528f7a3d4e9f))))))))
(br 182
(br 134
(pk 8 22 0x1e69c5f3951828b80946fe74d1091fe3b1705e9c1efb4de2d977805b14787348a6ba7a4742df05d6fa912856f45b02ebdad45b77939169c6e7f0dcb63b431ff723f88754f109a5e712a0e5558ea5e3b778dc2e1e1db98b7cd1e4aa10efb1505d77b0aa8bd521221d9cf4876db45bfd66cfecb1952f32f1cb6b6fba76229ea9053e0951f5f639540ec2748848a2fe93db6516328a209f7846390f3fc1e02768bd169f048dea6b62eb7e9e455fa9e9f1db2d4b7251612e4d1eb261227911f97b10b7d7a9aa718c21f1d9d)
(br 154
(pk 6 33 0x638b0a86d929997b6232a1512150f09854cc45fd0acbed9cc463b4d47bfc4b2080b9254a9ab518cf257a5d4b63b2c1ed7bd9ee5d2d5538441a55778e44e17)
(pk 9 32 0x1cd154b7ea23b2940a3d0c6d9579a64bd61512d78954b20a9856f47f7b53b541aef0d8e44e08db39c83613fed284db38e7d60aef7f20e649de4b0e76c279de758374e3b3bc4ed13bf7668ec0423f7d28522ce7fef5f2bcef5d0a3349fef528943613e5c8adb00935fd4a979152ed8bcc469d52c4b2c8edb7868279a8fea84e8f8353a231db7426661ebd9aa36de7f07cb2d57fa9d4b05798523723e034ad91545915b6e63bcfe9929a1ed56c8297b9d6f66c405b206d2c300e58fea2510d1fe9647f54e4929ea8a1b8d8870a455969d6d9451e27390361a98010d0fe22ca7227090364e9727d2f332fb74124754bf54c4f89c29016de5979b6c8e5f6e9279caa414a9d382574130db9967a59670cd4c5f9a52ac8e6297f9fc7ff9b1fe74466de5fe91ce2c37cb037fa62b6f65a9427a8cfda9390439b8e4fee93afbc51a6f7f129535c5b70c3acbe7e9ca2dd2cb7156a596d8cca7b37f5b0885f2a029d4d6ab5e7b20965960f13845de0d6d86cfe39fb2a845370d89c2e9d209ff8e732a8ec73cb31ce5d263915fdc4adb89c5fc1bc77f822459a713b01f473974dfa1)))
(br 212
(pk 9 31 0x427e9d109c6f56d86d0d46127edca96377fab6cf09c438fd267a5c3c3e678ef3d83ec9ce80f7b86c78f83f359fc5ca6a94a48eff74b6dc6c7bf1edfeab0abef36fdb53b48f79f03cba0dfbc1e9f4b8482b64270d1b7db9e0367d5713e6db4953fded8e2dccfff6389c46a30bbbe3e6dde946e3558536ca3e8b2f9fc2415fe0371d6f741b879562b4e1b86dfe1956dd285ccbf04e1e79dff781e9f6ab641a5b9ec4b87a2c8d1f97d460b877197e85f6c729b5d9e74b22ab156d2cf9c8a95598707916fe63156a69bebf47cd2470ca749f36f3c847f0333f3e138daa8553f4507d174e97645ea45e21835180c1fa1e953de68609db27e9774836b621190fd1a2135ff81285ff8e5301953bf2a29878fb4272364a8551da46927f5c549c97c4a12ff2a4b77f98ca9e967a7b16311b1c390f0baacd70ae44b716c7650ecf41ea7af5db9fe21febe5415dcbfbed4ed7844365506aa5de608e43055bea701856f9f837fb432ff25c141a7f7af2251e3ad98f7a0ff8bfd5667c1e8fbfc54ec112ae781)
(br 232
(br 92
(pk 8 20 0xfa1fb4e9437e3f828a97c097e02e910bff1cc68045e3e03fde06010f00e1bb42ace4cb74f2d753c460f2f93887eccf116e46e4ab3da42fde370197d169706e5ed9051567b1c1b421556cdd42fe1502e651a3e453580b6c86858e3b1fb5cbe0f34b3e3c6d953fbb51ed786c220ea5ddef51c83ecfcf8bf42179b51dfd6c3f21e90788b8e3901004ae7cdc8c8becad485764240615a7478e5af7485dded27488f1288871df66901298db0f74a527fcf55)
(br 62
(pk 7 16 0x18fb677e78fbed6394d088554cf39155f12a6fb5e17778488c324719487882a8e22a1032846c05c646bbc1e39bf42fb29a8b6c8d7f8851c7f8f884dc427221c77c83c049cff11a7d3aef8cad9ef0baf4d7e3a7cbd856883c0fe91fe2c16fb1aab)
(br 134
(pk 2 1 0xcf8f)
(br 102
(pk 6 12 0xb8548467c7aa906422ec6a520a15211087c2ec7cf40a7bf3108871cfe372f83c278e90fadbbe4e47c27b36e62cf2e0df3907a1d6cfe8fb1d9f31ca81)
(br 82
(pk 8 33 0x1bb3dd21f4b8522f63b641e17c74b78542b7f8a1bf0edfbc75ec42aaee28173f71627b5c1f8b94c174263954a40795cfb3e3c14d7f8ea5dd2ed08f16bdb20d7783e5567b4855b64beb64bf6b3ec71573cb3697a1731da1f1185decdc9c74f6cf96d7e55217abfcbfe216fa5271aef95bed8a9109134842cf3df685455cf6909e16fc599fb7cb7b8c325fadc6482b2f06d0814843e63b66c06e30df8b3c2b9f06c8406cf83c76b268fb3e3c428f2721bedec42aa768a95be550c96789e1502e7eb8548f42cf74b8d33c3dcbcab4e441b02bfa3c1a5343151cf3dea06dcd0867850f91eb716ced9797e1f91084dc1e2db22efa5ced7f1284f10994bed910f4b1f88e3485c45cb3a966790c7b7258c1950bdb5caa9f)
(pk 8 24 0xaab6ad5168667fd81322c69ba1ae4c13e5d44dca64271152c0681552e93cba96b3bd54462cfba7a1928b172efd9b645c9b74ca38a13752e05f6553938e29f2611f7c1ecf84f2b6563c67c0bdf778452e050d45c46517d081f8e806b50c933f9175be13dcc0201cf4c6b932c651152b6713742db16ffee30dc3c2b8e390e552042b9f0a9083fa409f2a42a1cc68451d2de5e0a90ace32ae6c625b59ee4405161163a6c5e21512c655bf108860c1a6e94e16b647b88c8868883430c43d2218b67d8e710f2a4e7f62a5de84e7573741a040b9fda157cfed191a9012ad27106fcfd7))))))
(br 190
(pk 0 0 0x0)
(br 252
(br 92
(br 160
(pk 7 25 0x423cefd4b2fdcdb6a7ad88499ef0aa3c8f4396266b68fb62fb6df6b97e6fb5eef13346ee295b60acdbf9de47d6d6e0fe3c8f21cb5f9cdb79fdb6a7a38669a2a1e14eb6765fa8db6608ec7fd2296390553bceb6113c954f9d501d43dfb2392ef8f84b542e949326b93afcb619944e447120a1325d0937c0bedb908f69a59f)
(pk 9 25 0x24f3ef216b97e2a422153e20790d13b42485fcdce5886181b18d0c067f1fa3abd77dae79ddd9298bfde116790bfd3adb76825fd0cb765c7c42ada19e5965f3fa092e4eeea3e26f76b5ca64e09dbabf5f7683e1b6caa7ec0ebedfe54f10adf97e7210f1778454436a6213f3f85037917115679feae1567e7c09f2284dbcf552b64c8b93bce285af6449c2a18d064274a9deb07dc5e6ff5bbf1086fc7ec860dfd818279a17716582b642650e4df56d0b3cfb03439d26494e4dadbbc2efed71724c887895b2346c2df11d55b2c8a981bbf0ec9d7308f6e3e67aa8a72916e9de23fe3e068bc9d13de9dd264792f56d8c10fb88ab3caa1e02e78ae7e9e3b532fb1994d29a18e406e26bdf37e0f0af499f3a2716c558f67d538e36f3cf92ad203f6caa230dbbd1e390266bfd966b29a183db65f0532c36dba31db8d6c14f6cae7ca3af6381))
(br 82
(br 160
(pk 6 22 0x2aa5cfea45b79cde623a7748fc1ebf1463c720f1f9ceb63b10956d81e13c54c7424f94396c2a42add3c51531ca960a35a1ed6b9a59f)
(br 76
(pk 7 23 0xff6785f156ab3e6be43d8e390b8390f3fbd80d0b3ca6231d9178c5e2a5f6de1920f39e59aa2c6172d5ed6b96ccf51436e5f217053db2c0604dfefc73d20ff54854f6bb1c9ccf748e566d0cd8df8e66e35f2c3e8f3eded6e2143678291e651b28b74420ee6d6e3c27b5e5233c843e7b6c5b787bb6fa9e735ff199f9f10aa82ae797e565e122c889cb719458d4e397199fda8f69)
(pk 9 29 0x170d909631fc1a312c6f31346d0bbe2e71a3fca418909c68bdef2f0a89ed708e8ae45da420facdb5f74a1c0556cdd6df07dae27a90be445be0b846e44283ce4bf11a1ef9b11a1a8c7e3b152167c78849229485cb10a3e0b98c0639195e6fb436585be949c6943b5dda0e57eff0cbf86ce3428c90bfa932877c9a912da3931a3183eb733cc8a1ab8fe431b078e47ef63f90aa9b65fb6d9f1e1eedbe3f41f18743a1c71d0e2a42196794382fb1a116390cbc1d6425f29cbc4df2b36cbbf0c734c9ba4ffbf67a870a2875513821416a829542d527a3ae34653db8c2dfa784d3b0f218a9085484dc03e908c543e3e3049a1e1b1921724207f4bedaecf4d47f691e723be3e5b33c6ee923d4e7b0f024b69754a6b5c5422fe39304f2650e49c8f1cf19969a1b678cad7719f8871c42aa378db2a8f0c83abd77bd472cfcf82a536a8641bb66de7bbd4e3969)))
(pk 8 25 0x94805918627bccb74bc2673d50e9d009f9df1bd8e268171805df64618d6862acf6e8799eaa63ab61c8116f884559ff71e2aa0e7b37cb74bc4765bf29726b360150e67a1938a1bdc58f4f0ab3f3e00b5e7bf32b735b25788e80d75b54f6be42a729e1a06f123c05548f0a13cc63bf348e8aa9deb7d95485b69df1567b4a6799fdf15d70feff63d16ba75f67fc796e07e59ea3607f259f4352a9c863e01fe75b173bc1ac70895485e447a1ab8094be7a1963974cf69dd21f98d0d091af9109fffc1fbbd097c8d0c8b8071f1294391078089a061c80a6bd43ddf072053ab3ba4277403c414e30cef713f10c3f540f3fd3d6ce23f52dd20f77c06949c23acf5f14e63e96c9ec2df67ad73a45c2f98dc6c72de4eab)))
(pk 8 30 0x19ea96033991c168848dd3a00f79de1e4e3bfa63e1f89e59c4dc40fd7b6c170100a68fe064e1c8565815ac03e60113c0fe2470d6c80f51ef03e3ef52ca379e4c50e40d961b075c42edb0984feb3d4a2a778be973f42374725d3fb6d67271521a702b3d216cb8a744acfb5cf22a01170df1dec42c767aa84e0681678a98e8494b3caa42e3470ad2bf54b8609d08be1a7cbdba442e96797c76e2f96bc1a7b0849c76e30c92ddaec8a3cc910d38491acfbcc3202a583eae3881885ed0d4ed7834aaa591acf83c059e2bf60e59ebe17c3fa5ae2a8b9eccf8f6ca3eab))))))))
(br 212
(br 167
(pk 8 36 0xd6bd3dd3b6f13d6e41aa59cffc109fa29b85d43def31a8edf22112a30ba85fe45c73a79c42320353d2ed77a91a06cfce91ff78357f830fd09eca30d2192d6c42a63e48a19bf3faa44abd3ef7263d2c46bd8ed5b2a150f18e5466d4e03298960fba5af19844aa0d45bbc25ced505f2aa59d60f8288ce6a7718480c1ed7bbdce55749fdabfed26cb1c087f42353904850ebfdea30d8be3dd8e7b2a8a8f6390f1765b59145ebd0580edf0fe43995d2087a73d895da0f1d8b61729fa4557e77896b1a918c53f870eab0da3f398e41f2988c8ad882d062d82ad22dd18a32b910670e0f019c895bf1da75ea258d5db9f)
(br 125
(pk 8 31 0xabe987bb858777c99c70f2edafd35182aac16e3778ab13d2a90438a7c724976721ee3519d37b558de0d7d9d3163fd16123b7783fa63e471593ee70ca741384bf8d5ce0b0c9ffd2840f534334851ff098eb2cbcc25c6697393fd2433fcf0d7e794db159c1a4c8b6834e89695cb2dd399ed2eef05bfc3d4ee9cf855f493e0d5494fafdc82afe7a5fe695e9ec365323b9d3a2b47c32cf93f4b108fffe393c9a4a62b03)
(br 195
(pk 8 42 0xd2f80d3043c8fb652f19228eb2e84a8d5be75b52cd26e369ed4edcb5efb158a8284484b2db56c2b6dea1326c7623519b3e65304a11a58a112b653dcbd6492f835f61b8744337c3dc5b2ecdb796f28dc2422da3e320f7f36c862c2a8d3d7ccab14e8df623349b9748a97092f95bd93da0d5ae152c37a712cadc58367e36b5e112ca3e7f056d90f79de358c90a8cfe3696476db235b907956530b1fc55b643fe2af8cbb37435376b12c823b519754b01619358fa9dfe41df81a0ebff643bdb1fe2c2ff79f80b350a5ff19562a43d26d90818fe0442f3418dadcb8c060f15e714c2bb6dc857f63f0780dd2a707c16f50d845de0d1ae7c0256f48fca6e355c144b54bbdb612e73d65c7f2aad86ad78d8be22439e156a6e936f3ce74202a5b3e03c7)
(br 174
(pk 8 32 0x8b3fdda0dfc3c5aca9f3d9ffb78edb292d3c8b78d6c5b7c7fa4f41b8bc8d3fd3cd617a1dffaf4f1aca7ffa96523e65d5fac9fcffb37dad8a2c648310632f5b6db7c7e5d6c7b4f61494bacc9829232e27ddb523b4648722f9c2fb626b41ee965332512503f6f7599208274ee7ad03262c4e5bdce796de351bc8bfd36273ff94487e33fcd6291ff2306fa5dcedb050d906ecab39156768f8f65417cab65c7fe36ab41d3fa9c361106bbdea39cf863bf955d97c1edcbf44b1fbfc4da9bec46e31b54ed79821173bbc1a3969056b5af3fb8d0d523f08bbc36ade799e7f2b)
(br 111
(pk 8 31 0x1fe2a21c70aaac044bf4eab0f03eb62ac2c2aad83d32212acec2a7da11928c840956493f35d878ece442799cf3829d64e43cfe1277c1a2dfe317ab9db2860a4220a3ff6c79d18efb548cca8c162daecfbef0942c391af3418ff5b1db222a558e5cfc66e5b2558e3f26dd24101a2c4b7fab46e597195bf666d4b538441aef05b9c1ef31c83e55b487e7f3effd8e1b1ca96f32341e0e4d424d98fa9ca7860affad9d2ab348d97f2bb798f9f)
(br 166
(pk 6 23 0xcf4bed84a577db22831b80ca6dca966a2a14caff82bb6e901b8c29fc26930883c363b76bd6fc1238718e7f498963701b9dd23322d83c220d7a86c77c977a9c16396e9de1f)
(br 112
(pk 6 17 0x949ec894312f7fd21b09f7f6ca28871c8f8c8870e28a11532855a428557dde4733f9dba0f)
(br 209
(pk 8 29 0x33c1bec95ead2ea5d7bb5e6aba6a5a8d06720dc9eb8dea8fa8dfe7f4194c34d91206998328fe7d6df6113fdd285b90e59eab156a73d4393f4ba2eba9c65763b12dea3f0f2ec0f5983035766ad918779333cc481bb65da98ef1b8f86f460cfd79cbbe32fdfc7fffad8fe061ca100c1b3a691725c7ea37f8954e8b6b80c970d6d8f9531f8cdfdc61aa11fe747ffb108dbd47f08bbdf6530de781b42e9bf355a58e53953fecf5585)
(br 104
(br 216
(pk 8 25 0x2973a42bd56bd5b697822210d06fa40f3f1fffc6563b72a594607933065bdfebbad9725b8da532645b4eafc266b61b7c6a5be51ed81e655d9088f8e01a977a56ce7a6679091df60e96eff16fd2e48daf510e395af0cdf21c9d92256f8cf974c97e12644b51aec72e36a95abb7fb1d670570a5c1a75b48a6bf56ba5c62999b7ab6c079ae74e5b29796f1a4abec2b8e3fe786ee9678d8b7dd872ad429f19f5a1b1141329b59ea360ad92dc0f2328f6d9f5b08b72fb2399e542b8ebb1fd093a06879140cbb5bc43c2364ab4c7ca58a908e49f0e7fdaa5b8b61b8b)
(br 184
(pk 6 33 0x1d21a3d44b37075adaf6c69726dc92983cb7b623f09418581bd2069dafc46427483a12fe3f8506e8c37e73a6b46bff06c1b0b03adbec22c76e4540f69)
(br 76
(pk 7 18 0x10a5c7f2a211507e7b72a582cd51c80dc6518dd4cd92fdfab4e9e7218d86e1e74cbe837ad46cf6c946fe3582ce42f92d4606ff7186d6c27d31fd7c55b917ccce70a972181a26976c828ffa48e51fad16db7f9a58efbf91ac72537f8ddced94bdae1b0e56fbb)
(pk 9 31 0x422a0ce78ab1521109c91799e1e678db6ff4874cb17bf86d2ebb4195716064a81f9e033a78ee71c82dc60d694e8090be997cc17ad9e0309636e7718b7a096e359b8325b0659fea3c69fafd2f01b3ae33b03c375311a5773b8c368bce9dd837edf1ac6b39ff5180b190361af590a5ed8f4cc53a7d2cf064775a12c0d7ea31af9dfee3c3d6d525f8d6bb4e8cb9d8712cc3a09d3ddb709b8e422e71b492dcaca12a9109d6122e97d956470b3a7b7c390300dce56dfc7f56c1ee73930ff661f6fcaea3297c661f1c41bfdce53190e6b484ab15678c59d51b6fb1c22e31306484d6c707a0df6cf6e4ab1b20d6e299562a298680c3742ff6781e56d6dfe0de995d9c87fc674f1d6f1562a0f06b48d63315ab7725fee9eb845b5dbe7a717244db09b9226485b6ff5d9778e376b7aa75162af842aad8195b2d9fee9bd39cec2acf068ed3a0740d39725d35b0f3a655adcadb722a34d6bec2b4b2accf7daa4fc7c6a917db84e1692adb6bf332708781f8e0cbfdcec76dafc1efb06cae678899e422a1152cab56d3b7a036b6cf709d81acf21157d8444dfc257a3ad95b9ebb6e4ab1b21cdb678375b20c3c3be37099ffe41dd908c3b5b9226465d3d394e8f7))))
(pk 7 18 0xa908846dde74e78bf4faf8ab152980c6e8fb498e1a853abf08835b952dd246bbcd25310e74aad9e5f8b78fb6c84b7a2d7a252afe47c541a9d1b86d9e47d0893bd1f12c37915b6e9458871720d0872752c6f5b))))))))))
(br 220
(br 100
(br 166
(pk 5 19 0x365f633099574b5406bd0d8441aef5394cd60ebd4720b)
(br 167
(pk 6 17 0x31cd93fa110a9bcc433a17caab74f23df6ad9fcbed70bd6887a4163e4add9828a558f1ed54180dd2110684b9dded2150f23f847204b9d52be7f478aaac8f1519)
(pk 9 31 0x1c6140d07b8c8714ce4fe210b1ff63296ab0ab06854f81e8fa381538e9c870685c70aba5fd97ac72af544202deb63adb3fbc3fbfc01a990b22fb436bc7ccf397189f3285c282c1e4731ae9959d2cf63d682acfad0aa38ada4172170f6399e361bc8fde81721c9cfb13e82272df8cad5d1081884071e210b2f4feab33c5585b48ad8ab8c32e14f96ea7725168fbcc064267ff86f05a38a6c71fd562aadee8559ee90d39f5abd1a63c844216c72accf1b0ae603e75c63495058e6ec3ffda9c2e5f6ba9e25aedce1b65a96e9431fcaab6f3079aeab7b056ec7f5355d9e89cb70c91fa749945bed870197acf216bbec6ccf218f7685484d67fbbc153b5b1fdec7fe70add8149d0f1508b3c85ea217ff38840d04cf3f9d8cf631094ce43d956933c555b7f9fc73c6108dba5ce6787a894cbed90abf9f6b7104367f18d17c62eca90c4da4725634b4b3dfec391d47a7cabaeccfd50f11f1d13f75947a667eb854859ea974e3e61cd2324cf150abdcc7dd19f469e21035e9459e362156c1ea7c319f73639b56a9be4757a4ca9e8b10f680c365bcc6ba61912267adc69e3108b8e5f75a01bfc1e6947df61605a96d555cd)))
(br 52
(br 131
(pk 8 23 0x10ef62a63f9e3971a3d691fbd087c894f12f3571ad6b0d56f2f674472f5c645e9d1c9aa0eec352738d3a472e459b97937cfd324d03694859e47f9c8f8193691034e63c33fd0d35cf27cdbeecf60a67f997bd2836c43fe24d030fdfdc61a84d69b139d51b18f8587ea5a72947256cd23e367ae74bd7eb77540d47538fdea1dcbcba06bf81a1acd3373945ec3c8f835bd050d029faca31738cc4c91c9e9601a394d7956a1e454916bb8fbc0b3f94b391e44883a583535b63953d294e22c7b633a1ce3d3a97b0e0b4f87e52ce96f4bc1f73a8cd89cf79e6ef725875d9c98688735b3d6d8a8e596e701a7416154cef3f406ad71c38b)
(pk 9 29 0xaa1e5dcf4d5e82b54cf3faf59fff33c779eba28e7cb99fe667d684b1d0fa46789fb0e9d7e795b754a1101b72a5a9dc9715dace7b1b935147727ecb94ddf373f352cf06b5a250ce3f6cb38856911b8c2576e9bd51edd2eb0eff1f8d50dce3f89bd95e67ca657a6d2cd7bd1fcaca8e41a0b3621e65c3503152ea9dad3a3f9f8ff8e23e1cfb3d8931c7ffb3df7835c5ffa7587117bcb75930cc8588b5a6389e3024c6a2667fb8a0c9945e53a99444ffd959c4e93511feca7762b1f48a9ecc54e8f62b8fce77d7a35a386e1853638d5067b118d90dac5455e23f2195977f6ef513886c0ca73d80ce63c6b47bf54683516582c26390d8c51f04f46f1ce2fe71ad143fef09fec9aa64333132ff52845b9ed913fa5ee17260e416fe6b67a19e4674f13a3d7aab))
(br 68
(br 154
(pk 6 26 0x26a3f5247dca8c7fa584ca91e15a95da5d4aa2cffa9b24fb651dfc1466f977d44adc647e58543c06d7ba427dc4ab6d1ed7b671daae708834aaef155de4fe7a9c720b)
(br 166
(pk 5 19 0x1c54cab54f6112a8358ef35e83d4e0ebd4726b1a8ab9e0b)
(br 149
(pk 8 30 0x1ae686d4a4d274e58736d268ee0c9a1f33bf732e8ca1761d3a271a92660ff86abdad473b360ced8737f4bc4b138502d3a19cbddf1f1cdfdfe1a397ca6f8fdea4ca9ddebf3049312c1f5b8160a4e8e42416881816b36bfcb3e466ce746e703aa71b13ed55d934d45c864996cc89c12eec4e0b0b86899474a791fbba5a5e510dd184f9e8b7dbe0e42ed9765bced2d6c52852bdb2cb5e9b34b2a134abfd6e7f211cf1083a52ae2bd5101b5e9d216582c36392b0ae38239e55)
(br 159
(pk 7 19 0x1afcf555da962aa90aee42b2e1133fbdc9711cace0d5382cf62f84c28aff483e07ce473a74e93bafef7128bd8bb35afce52f2ea965f3514b2752998995e5f4d594039d77c0ccea5eb2a0d368b0e5e9892df4f94fa52f5c68829a1674bfa9ca5949e68e1b5b)
(pk 9 31 0x1a174b72a5835523f5335b27150ff8f9e3925236dcf151c8cb4f022adb3c1a4e39bd3bd9e2be610d2a5e0150ba4632e97ace7bcb1fb8de86cc559d44924fbe5297995e31019ec72aa217f6e54b53cfd0f31fd51fcd8f556ec39c43405c344fd2ff2397db7d963fbd019aa0574b59c872f62de535b2964254792dcf73a10b58ae388e11cf351c4978f17cfddeab997ce1ce398f45c2c3a3e35e46f4e2994bcad8fc6ce346b5b59e333f93eed79d6a073872cd8570e2e4f267a0b5723f56d52f93526ada28e1fb4eb7d6fd8d9e8ca2777142b62753ecca0b554f0c96c53221c884eed67add3a04ca167ab6e7bd67af51632daed27d0493b2694f19de3a4f684bd4e9ad4deff19908e6fe47f6c1f41966d06723b73b2cf6e3ad845b9713a71cd4833284272f352d4f1e47cadd82c0332dfde63b6d95e5d54806a72ebccaf4d059c8c5f21c9ac6cff65999cc2221d92abbc0be973b72a5b8c54b7668a71309477488e7491c7efe4e09018cc9f35025cd4fe62dc8e475960b72617fd4a6b62ecfe871c56fc1f8a7ff23b9dd2ef7adaf32f64629484976fccb01a9dc213fa5f42ef98d7152a96a7b0e32bcc7f2acf2b)))))
(br 228
(br 76
(pk 9 32 0xf78ea5b725b91d52bcd7e21cf4066da21e95498fdad71946aad82b7f2a0aca8788443456d67cef1583f3c3fed854ac3f95a5a3c660374b554e0eb9c1a55778e4b68573cf2d21518e059707957f0192e262374a9c3639778351e79d6c1d1fd094ff65b98e2e87a8df6cfe7d6934d286992adb2c0f15831fcd5b20f834aa5f9cb886cbf8f3c8d235430dafcaadcb2c328215c70afd85409950f2a86c72a2ef479596d32c397fb9f1dd2a543767398ecf56d1c9c3f955f914f23977b0e270c88c0e5b7dd96f398ed64c8e2e48a9787d6cb6b5c1d1fd6e156c865dea25615fb67e9e212fc3d874bde65effee151b3d7696efb67c2c5d95082bba784fbf195aa53c35e60f22d281a16b64bfbdce17236e165b1c06e206eed08b7c3876bb4bc14324d1ddfb62e1518b9235c4aaed3f85855764105b0e0eb5e1b2dc84ad1e41bfd344b51a3c1e0b73b0e7205691a73e5b42b9ea614f74a9d9ffe25add2f4790516ab)
(br 64
(br 166
(pk 5 20 0x47f6532afb6df71783dd2c73fffab54e1b6bc220d2abbc1d1c82c55cf)
(br 208
(pk 7 25 0x37ea2197bfc8d05d17bf0b56a880daebd77dda27659fdf6dc8a8ff9e67b481bf552d455abd01bbed7459ece69783596273fd3c43c4bf15a5294fe978a9a5d2ed77caa47e78794a4d096bd468f84484d57edd56a336440f5f8e596f3bb1fc2c4bc1734ad1e21e25d90b2c1e032de8f91a4ee138b49559eed53)
(pk 9 30 0x1094dc9afd912651791a4db5d4f10a3ef34329afcc72b7e9362fb4b64a8f62df047ca66517034d4f686412f9e5af71bb2185eb4bffdad9af9e3f504936df56b0ea5b88ac5c96f645c27b6c55a878ada2f64427a2d5a86553d7f760d2714388277b48e42b16e20bd9b5f83c7365cd93b93bb67a6b9632a9ae50e6a7113f6646907ab456bb26559b2b42a656790c7c43ad62db12089fbe16f5a99ea1fb42ae7976856d4bd7a52b88725dd2d6c4e5287bb47bd731c1e540e7bd34f2356dab49a1a867badb7256cfe545bf150e03cab4842ada872ae78847376592b7172c384f13a966bcd41a7bada1bedc4bf0f10e440fdbe08d0e3bb5ae2990a8d96c8b8516bb6383ca823a75b42ad277e7ecca388fa11ce1e535f97e2ee9ad91fad4a7f7dda690b0e15f2a3926516ef2ecbb32d6c410b1324e555ea5eed4740b5595b2161d3476db1b9117e1d77349a6d51935a4abe22127156ad878ab2156e0c55908d95b218f8360f65b8b22a5a2cd2061c8a99684ab47ffc73aa884ae39de559ec1a8fab456c715f32b60fcf8f)))
(br 60
(br 112
(pk 7 27 0x4cab8a3c654589a57642bf6cb0ae38569c22550586c2a063d97d965b52e86553fffb5e239fb0c7fbf29a12afde15f30af4884e5f27ed1078530b9e367f50c06a759c151ed752dd23d8bbbec77d8e4225577b9d45af69)
(pk 9 39 0x74397e9376864a2dd224ef416ef94463a0af5c48bfb6350c16638e6efc2990c78855b6c94cf35f4305b6fa3955c4437bfa150f0e57e1736d059fcc8a08c88f470c9864bd55a92766c8fef8fe5c8b7c39fa156375c0c8728e0a0f264b756efcdb455bd172c3905df6bbf4a1cc7192f324de47b1577cbb796b9947143da0aab7065b976823117213ddf6b83fa76642abf29becd4ef3bde5ae748d834a67d95658ff8e552da63817d2863e1fca94cb683a5b82f3e36cfd55caf70795e132a1b92ad9476bdaaa65de3a9dce0d08955de397265b416d22123ef4ada3845de350ce78857ad73483df232aa5da2acfcf4430b8f26a538fbbec38ca29957d8571e9e2dcd785c3345aab3954f2976383c22a1d9117e07b1a8ef3d991636ae48bcdb45b9948edd932e14bc0b2dd045cb6f944575c2adbf87055ffb42a15e2d253cd42ae4d66d91265e6b9b36d16320bb54f07f7c28a1475b4439e88456f59fa52a4542aefd2a182b6422fb2167bf42ec7ad))
(br 56
(pk 8 28 0x23d1f14cac5da147c651b31d1f158b967b445df614eeda42896342b6b0e210b07a19562113c152b0abcaa75c218f96d6b9a815356391e1e6905a5ef35a211556dd2e4ca75305a8b3d0cabbd0cfc899e1ef32b10ec72b5a48e80fc70759e23078e879a7f33c65ba5523b1f0ab49599fc98ca9331a1583d1f67864ae6ef434b0e325e43da4ea42e210b2afbe07b88368406cf2adae69270ab93cf9d20f29b2c8a7b45a180c146531caaf5c41615cfb0e558e69e1feb48472cf644994bc1627ed)
(br 44
(br 96
(pk 6 16 0x1b106afb078573e69472a85c3ca655bec655cdb746a7b6e5b689c211534a3ddc7cd8f13b73d6df)
(br 160
(pk 7 35 0x4bc736575db1172b36c896f708a6162dec9b9310ada8e1777146a238c8caef9ae2719c325ed7c73b6fc42db41e77f3d6df23a77ddafbad0a8a684ac2b4f01f2f075b7ddc52b6b76c48209e653efb4b365cafc9953c8e82c4ef20ad68641627768ac5be0596e23a871ab5c4ea78b72a45e4c90a5ee1bb15a55c48d15bec4753078441a5573bbdb6277265b416d211d6f9f)
(pk 9 33 0xa9094cd59eb936e59ee9194d215475760b77c211526878571dfe4754f1e8b0c92aba59e530b8821ab3e3d1628717fd33f3e0b0ab4884f28b2dd5b646fcab0f2dbd971e0b22f5eb5d45e673713dbec426a4741e1569287bb152156cb76ba2d9e96fc7869e9a4766b9b03d4394ce4efc0fcf5f2d8c58cf35f9438bb3e0bc749a0f45b0e39086ef1d913f99fae6929afc8e95619296fae6c16278f23cd6c9c67fe8644fda0565e158b59b1093be71d5eea2298b857ccd7ed430feadcdbf31d1ee2e65f8fe57220af169109fd542a193cfb3c79d6c0f2a15f934b3cd51c39ff9e6559f77c2b8eed138dac38872ad9e3c8af496d32ecc80f3574b5c3569514309e0b20b9376b3eefd682e55e68f2d256e885be8655b5c172af930ab93c8843ba4e07de887b59e9b217ad10956167d80d7a0b0ba19a5e65583dec558f6559e43df1b655fecfcf8fdcf21551e75b150a98e851d911e51d0a91c3c7f170551da479bd358f8e93cc7cfb2ac72aafcab711cd3c30ea1d66cb78e59e7f7714b729b635fa2c5c9179326919216f8f71e32ba429a165ba4d2328a8b82df67abf34bf48bc328fd905f5c2a6bf3f2215a78551d2b)))
(br 208
(pk 0 0 0x0)
(br 112
(pk 4 11 0x108a82f641e50e215f29fd215793485daf)
(br 104
(pk 7 26 0xf349523f5b2dacf31cfe8443d223a06156394caa0d097496d3b50ab7c4532167932c3b9c439c976cf3b50938d31e537da3e96f9fd8770a2c76621cabb32a5aed5abf0c9aa447ca9b335b2b63610fc463aa7762ae78dbcf215b4add48859ebbc71b338ef6a3fe85b95a786c953feb735961b138872fce58ecf328d2d7cf40e508be54d99ad95b037ee3aa7ba59f7aa5)
(br 16
(pk 8 34 0x792fc97b387915bb56d16e18fa3dc47214b5bbf4bd8e62cf4711ee87b3b1d1c721931884f6df138ecd64974aa0367a98559e362fd70625313a5c228ee9019ed9fe66da21ed15b47715925d6df70b93264f66daed0f07f476b926b9b0b9637260f1d9b6fcb7d87028cc22551cb9ddee90684f13b932dacf6900f692fd08173d5b6ca388ec7348b8879333d6d36d21c47b6fb5caa1709ed8f1d13aec4983de4364a94f1d09e714263b9e1631733f930b1aa82b8ea3a06f1d7131d27ad81ef28ffa2391f3b50bec99518edfe475c26db8e9a42c3d9567e7c1089e8ead83cb779b3e2c6d767ab185dfaa2877a558316b94b6b950af6954228ed5cb937483443b6f84f13b3cdb48e9439946789c4f05de48eab7df35f3d)
(pk 9 52 0x2b629856fcdb4babd50e4105ab5aec7265b7d2f7088e6567ae4c8e854b90caed7917f0e0788bdea3458edce0fa3cf60a330693508871c435710fd94afb0183d9e95108af68856d6b9db9e529fcb6b2cc111eec5c87678770a3d8e032ab3d9eaf416a71f08a132a336bdd215c747845de0d2ab9c725b44e0b726531573da47e8add85f2a372a1e695b3bf42262b66fc1f55c50fe6dd9e3a1778ea873b3658846dc42b910aa3a0ad3f1dd6f8548fd6dc5bb3b362141109398e9089ee12b71656c1f64c5ca5eb4f51c66c391f05be575cab03e3cfd6ba8d2df5958ed8ad3d068b9644994bd166dab9b09eb268f23bda2390f26108a9145c8ecddae145b0e29add69ea3ac99b68879301ba6a4bf391b6542f95475de391d9ac989cab09ed2294a94b5b32b3c5f9fa55de0d47954371f0afd87b2b8e274bc9961c477ea12ade5b7ca523acf5b5f438534711e95da6907b85fea32ac99738ec2c47bd67ae870a90f7c156c9ec36fb6a8454b4b834ab1f0ad6bbd4e39074167279f9f))))))))))
(br 20
(br 160
(pk 9 37 0x198b735bf7fdc911f8864a8cc47f56e54c2a650a9f867967b0ae3856b4328251c5635afd09ebf29b72bb3577df6ff7f0665c19954d194460f83af5b1c3c36e905b6c72112aa9dded78348bc4e25db2727f0936e9daf77c6627050bf60c7976725df9a5d2f2edffbc390da48bbedbebb77a8c768bc3adfad79fc14666a4d191042c190e4d4ff5a0eb357b23f0c94ab416efb654e1a23aec5b84dfa5ef5828e54e4eaec37de0e676394bcb7adc1d53a2f11f64c7fbb4bd9ec912fc4edb5b7c1e6d76f2076184e1a47aec641da38fd9e8642d4eb63da193e550ad173875b58f247bd209d24e358690c1a410d9ecdb5c9af4994e93f4e22bec64e2227df794d5b420c5b254661347dea9afb11dc4f2a617cac7a5c19e953b5e0f089541a0eb6c16ef7391789da44b9fcaafdb7c6a0e9ac479f)
(br 112
(pk 8 25 0xd7284dc9567ab458c86dd3d89e150fac55a99e42e876ebf5c48e474db3b7182c1e39b87df11d46f4192f2269567d3c6c95053be85af1573d3a15790f65f05c7c65130daf7ec32815d928bd8494384d57ac41e5f56c794d2473d08455ed3a53644c38f62acf298c947cd14d5447790b7c45a5e8e474be50e19bd56add11e9ecf58d1438cf57eb565b5e795691d66c324aaa7ba42fc79548ee9634ff291ec545c215167c7a7c478e5080c55a2dca96e9235ceef6c83cbe3287656fde63f42a8abdd1c63a3c7ab50aca45f1727c660a112a8e5d2e722f6bdde0f5169)
(br 184
(pk 9 27 0x678ca02d6d1c843fdf893399ec3c8e0a4d530672d0d163f9563844c743760a90a381897bfaeda44721ef99e8d89af6d1f3e322bf61cf335df79b6307bed66c9a2e4d5594f2ae74d2cf85885350934a8557d161922e59e2ff4b841e6a1d6db47f17085e5261082d4c3055e7cc2b9f0ab482cc71eda7be55f3d3bf44efb1d0592657bcc970a79e4c50e86ef8659fa7842ad9a5e54f0a8b86dc99df8667fdd6b5a0d86b795d885fdaf5fb1d1e69e53f3c278f358a8733c5be96fbbed90a9351e96f82ab6b6efa3a47b4855b23cd6c36d790bfd1cadb3f2c42cf47e387e74a10b15a54ad77e7e7cbb0adf5ba3d76e94e85efd912fda45513c2af3217908bcd2fe357375884f61c5cb84b747926562aac8b1d6da348b1aec2fde058c2a3a1aae5daa8f3dea2fe35d0e1a48eb222fee51639b1634736d6341dbc9a7be2dcd2864982d766daa217ada9fd)
(br 76
(pk 9 28 0x212aab6ef0796e09f7e5390c7b859145987ef8038f56c652dd9e4e67b499f3483c36c3afe5ee4cb262b7e417f172e1458844f61cbf21c2c6626c6bfe377c3fa1272b66516e76617d094d4b1d9955b9392c9e7cd207e7a385b9fb859f61d914797c439b1b4a5edc83decdb471a13f86dc566d1e86dca963283cbf3935f0694d963914c5c14bf3552c39470e78dc6b6fb10a3f1c42f60795055eda6ec5b8a9d2393db8a5e8b4315bb0ca759f61c438ab9f4f0842af21356df61e543994736c8bbe866789ea582a9b67a9658dc99b1df832df89c32cfd3c42ab293d85f3d0469d45e77e7873c67945b0eab1342eab77c8bdc9904624c813ea6fc662af852f5d86455afdb271cb7c626b5d8ce9e4734b3e160ae43c14f6470eb3d8fecf2ad267adcc715078995b1b059ae42a1305b8b5e25bbda40c2799ff64d0f68e8403ad8573dd215690ebcf99e1e6a15a7ad)
(br 134
(pk 3 3 0xefa9922bd)
(br 28
(pk 9 27 0x153524e8465718b19fcb707b3c4247884d54ef27b0d4a62bd6f8424eb9b41646ec27cf46bc24d7819a95f5a678ab48851d01abb089aaa479ad3486bf697b23ba17685e46561c4f23cd2215d95b5b194d45c8bf871093865ad45c10dd93c30b68d402bc9a4c443af0b54eb742f5221376b64f76215522fbf17e6a7b1ac2b0e8b1f95b0cb3956c676617729a914d7e271733f633d84f71a3a5676793d3c211be4c35cf81742160bea1d9e7f18848eb1cdb3e5fd6e52629760b6523cd35ab38ab9abc91d372692b6245c2aadbbcaf6bd58c75b1d4355d7e27dd0a987cfa78f20fde44bed4f131e46a278d20a62b5edd7acbeac639b4331aad5f91da9fd1088bdfd8e218663fd906a6dc9c413c72a18ed764d1ee7658fdc5c6536e40cdbc132a1e61cbf423f06e3c8bc350e807f6c77383ca6dc954e46c9a828a83246aa615a788becd8b9028ae1dc2158b18dfb1ef1cecc63996066abf31c6cbb31afe21865353c1e32ec6210e6fc2c2f8358e6aa70eefc42fea58d6a6fb53c6d078ca4d47956e6ae2686d0b724e0aec8544df6e7058e422ef2a89daf06b48573e35eef2bc3d0c555bcf47)
(br 62
(pk 2 1 0x19f29)
(br 162
(pk 4 7 0x42efb1b7e851f664e8754b3e69)
(br 16
(br 92
(pk 8 18 0x2ece6e905f4722f732b1d9691a554d92ed555b36d10b3c1ebb34c797d8d348283d1d7657a1afc3244f5e8d2748bf7c2acfcf8694718dabb1cb763a1521fb2991d9a2dc5f3111eaebb74ab60f6bc394ef984f2aa4c156947ab69d74917b3e49f10e254842c79f8e8e6d6716f5b38beed649a9373d1c14aac70d916fe4dada37cdb53ae959c995d9768e9395894cfb2a79d6c637be272bc9379)
(br 82
(pk 8 26 0x2ed7e0345b8d5b3dbfc6a0a5787b315630df693c1aab7c4324934bc82bf5f31d164d3556bec5cacd95e0afe150f18d18d2a657981d213917f3ccfcf882115684f06b3dc699e3d951ab48aaa591d7b6b72f34328777cef8b9385f59cd4654baeb10e7f639ac97bb136cf7e4b93885b22bcad5c275510bec43b35a15f3055fda42b9f0895a550555f3c0b9a91e4e4bd9fc27aec8b7fb16f5a7dbc84e6510dd8569c2ad21521bf0da70e3b5cb8bdb2bf7a8981f5b67cc71d11e72733f97d9f10cd0c961cb718de310a082976e34ad5dc9e56a4cad778e52ed22155139766a56e7d1)
(pk 8 28 0x67a27bd044d4d22c645ef2bb1cd8fb139894396dad50c27d6c8bd875683caaabaeb79864904569a842f2a6c75eebad57635c2fb43349edc9ebd7ec8a89c989c75b1c7ec3a2d7e976c8d54431be63513afd1d23c05474e4d7ef475b3d5fd6a2fab5ad1af422209eb60fa75cd8711cdda145e1569170849c6aad437d8e6c58c2781ead7920afd5e1262127104543c79532b47e979b6d6acf26adc171e6f4b97085f17ac47979fd95ad213abe3d7eb9bc74138a8b99479b49ae49c7364748bc32458c27ab5c6886a2f374b3dc77a67a4399f8eb28f6796933cca7db84323248bc0f17ef97b9f)))
(pk 8 23 0x287422acf6df17c4c8c6c7bc89d2f70926743b3ef4239a89d2f4744258c7913cb683d4b7f1a112bd0e52dd5167a0b5a253b1d48f3c98ca2a653df11dc695a6c79ed238d3f8488b1a5eefb3d7a7b7d864acdb93549b69a722126b69e4b77262c66923a7b0d4d2c68cae1bb017f74d75cbcd5b35ff62fec8bd35b3bcb228657a884f77dc9929126359aacebb07bc9a59f1e32839a2192ad47ac4473cb2238d2709da4cf6b5df41))))))))))
(br 260
(br 160
(pk 8 28 0x6c4b51926530683a7fe4b6cbfc38d40f9d65855141b22938a62a7f07c8a2583a9a07417465deae5dac8a748bc4e7614f0f2f25e27ff1ea1697ab476328acfe9d4103d77f65df09c4aaf8cacb2ded90af0aed4e110db6dde551cba4169d28713b5e0d6b1c27b7f5d943a6f89d87074460d6ce38e747593172ee2b62274df0c92fe14e8d616bb56d08a315c3bfdda56e5e6b2b543bb8a09f3ab265b4567f709f854837f118648b924c82c3a68fd96e77783adb0583dc5a59f)
(br 112
(pk 7 18 0x104378e177488688c72a0621390af984765a09ff76c38e436a67bc733fec652fa1b2dd274c650da18ec8d0371bb8a9d3f39cfee905d1c651fcadf8543c163ef0e61d0867889f2fe2dae30e559f4f2996f0c8c6b2dc6b76441737c0b892ec3d45dee769)
(br 64
(pk 9 28 0x5ba9c2e4aa9d9496f213a41f7a079c9a4438730e27172c8957c4bf34bb41f8b3a4d20f679468bc36e320bec45c71723fad2b5cea36383cdb0643c372f2de07afdab91178911c9d9acbfe33fc1fe53b1b8c7eb73496f6c9095bee4a5e823583d8e3f9d1a722d8a2e68a1c328b4e887172e3348b855f15eab78445e558320fad7b00f3ca09fc6566cbf14d083c5c50fc48d5e88555ae2a1569bb3a4d9ad6e9e5342b673dab61279ab45c4e1574b3c26fb458449acfef23add644ab293fd468b678681ee329bfc54ef9d63844f655bb32835cf3480d4b7fa9dba9a4d2a7b5fe7d4b2ad8ab6195932dee1172c8bb52f20afd76e314dc4a595645fc7f7b108878b9c3e1a88a84a672211b14c5f2a390f17cc77bcf843feaa738a83a97957cc2ad26dbed5b779573c712bb947)
(br 76
(pk 9 28 0x55c1bd66f83c5c8ec65518cd9e4d1b0d78add462dd048bc1b9d3637f1cb1c1e15bf9485b9a89d7e39a90b938a7652278b767f6b3ec8829f7f2945ec3b5721921220da0936a4ab978ada986a06abbbc85f6a75fb9dc45464bf5bc21949571667b487f34954bd64c065313afcaaa707c825b86dde1529ed8d6859e7f80c0bc6b661d16adb3ce42acf0f471565ba2deadb0d80c667f34a526395679086784748963b4eb2c32358db1c8dbf22f10c37d8ca0ba743c54f6029569108af117fceef235fefb7136d1c83ca6329a556ec4d559ac55aab9315766c55972c8b0ea30b8abe909e2aea5ea54ec442532afb57ebb4bc824d01b6235a176a8daa3b36d2ddc2ff3d8c9dee954f1239a59f0b084540615d221157b33c543c0be631dadb7c761fd937f8649e46b2e4b27b10b1a088e1e0183d17897cd5bc6502465e322167adc2bc2cf9a944545c1fa156c352bc40f1a98e55c516a70add855ec1d07c720b69ad)
(br 28
(pk 9 32 0xd7350d8a9437e33f5d041aa87273a59f4f29ec75ff198e9d67f685f35678798e4205ad9164e593b3656cecc8be30d8b910e1c42aa07e7a38c388e84a7b189dae3b309e0f4eb23c44207e787c43c216e841adca96c896fd8d168e3f2abb8a56f91af977b9d66ca6ada9ed707b3d3a722a91cf2dd0bb88eccdc95692fc930544efee7127c61b9a4ddb09e9e15d71b7df82b35b626f9109d8b97f66c13690af110aadd8ed6c6b368e2e58767ac88636eda45d951725ba2c36c396d1cb63d71a47e2ead5d20f18e569e9d7b0ae7c6359e6c4651fb1d64dc69be5b8b90cacda2d9f3df682b4f860d8e59fd73ef89dac76a42e6910855a482cf33c6c0f8fd34d256c6d17d24d7481f9eb78d28be30d6859e7221104ab8ac996fc70e46b7f10f18ca1b0af1a310f0b3e6b5a5dba46b7aa1431d96ed8842d65b8ef0e211cf68b9708534239a36e4ed9d2fe9e41d9b7fb3e690b)
(br 62
(pk 5 17 0xd53a7b4d711d9b2271a8b70b5d76eb7c166348eb3ebf)
(br 16
(br 60
(pk 8 28 0x71f261ed26e371aadacd83c41ad172c3b3d09e108ba870c901e6956aed177910e22da5879be3deb8b761ef407cdf5de3a1576e7c32af57e21c5cb3ec3e4442aa4d2fcc6a08ca1945b84d78e392de9a8b7096e9305c3c79ad2a84f3d82f870a94db26b2aa8a18cbae10a08ca2df1557e7b1946492fc899f66cbbe333f3e3db3da419449d6896743afdb1c598d0b96f5935e9c66931ab77091d09ec89728e239a4bb17e21e6b59e86403ad2c8a4d2f3c8935507a385fbe3bd091dda5fd6c2cab)
(br 56
(pk 7 30 0x3c49b486dc98cb1cab2f2ad8eafd910ab3f3e5bc5c8caed1a8cd961b6b1f8cacf4427286535f95671a5b4c742d2f67d6ea23496ec3eb92f2dcabef86ac3af68c2aad9c68fd44a6bf2ad914df194439a45c95b0b172f67419258e93563a74a1c8bc6502f0e55f0966ced2e59f77cd7b4b0e3f2addc55f8cb160ece7e4cd27278e79a986d7a4928717bb04f03eec8bcd2d72adda3527)
(pk 9 29 0xbfc8b1db1a381fdf11ef4136fdd32f2ab0e9d17172e27b7dbc99ecdf0b7c390e678ab4816ab1351c33da76b0e41ad054855b4b7c5dab91a784278f21ead17ef5f6d72deec21172ac27b932dd439910f232bd1f94d87459ed8ea296fbb8a2e5c99a55a558b9163245be5682f3e152adb1bb43259e15dbd8e23e1c43b3e9d2ee2caa5b994cf56c9cc391a2e48e94d46b260fc8eb70a90cbdd2f2bd1c84f33c6571c58f24384beb5e44386cd23971458b8573d2ad910851c9d9f4e98fc26a3c9af0a56bd9b6826cfbd1e43cb69c5e7fd72dac896f4711cb91af2f50e3c994db4ac63f11dfd6e1fa3a1545e3ff088e1ecfa74d426f6a39b1af427b8b84d53a2df3e4d32926a667aa835473b5e5c29d170559f5b9e847bd22f67aad4bc530a23a095a6536d31ded342e5b79307ed94708668aba53bb188fdc533f3e70879b28bd9e9b68cb570856d36d2ddae4e1e45cff79b1d1d2dfbb0a9082f5b45858f3e3b310ec77489d3a6daed09f7e0e576848bc2f1d)))
(pk 7 16 0xcfbced95ad67b485bc6487c76633da54d2f499edc5344b1d987893329053ae131ad2d779bfc72e174a74b759b54dd8933c8f28e349ab3e13dda9d20df976195da9377c27b8552cf46a4e6b92f67de44f7a210b))))))))
(br 64
(br 166
(pk 5 18 0xdb15a5bcdd3c55a6b0d83af56bc22552197c239eef538e41a0b)
(br 46
(pk 7 30 0xb9794ea3e6aa255afd9120819bb2763a0ca4c325d3d2ef84adf0d56d10ed8d2df76a2ca7b582c19ef94f52b222e57e49fe8ab690e4f2ad539b68bf76bd6cbbe13b48a743faed108681a415f89c79e9ebbf5b8f7184e65)
(br 16
(pk 9 32 0x7689c2a43fa06a5be1e21133b5ec3495f93f6b63c89dda7bef3f7221c972e70d83d8ed5ca895ebd3531f5c1aa1fd26ed94ad2abb3c15d771a06b3c5be6bbf558b57216fdd976cfc8a2cd755007ae7eb59af5b037af441abcebcd7e4c1ebf10a749ddaef8375acf3496e93294d2d722f265facfe18f15aed2f5c41a7af2b709e426aabb9313a5ebf4ea2cd713dd83b3bd16f86a27e12e6f2271a4109c9d3538d7d97bae7dd693b1f2b5a41ebf06af28bdda9319e93ef9546456952ad9e3242b6b626449d6ddb9367afcd2362f0ab3cd2b71a7e4cfe133e5beed8fc74bbe3096c73cbecd2bb6458eaaebf2a84c244ea7328438eaf42e46cd8ce4a589114ef7078aa8fd5c39f931f84c74d934f38ed64bfd06394d1b4325b9578855c75c45be152167f688688e25464b8c391078d27a5eed0f36c74e62734b3c47de8c95bf933d541e930aa9a93fd10df8b756d910da931acb9709c3b7dae1c8cb8df269679a9761738e8ecadf2dc32432c89a5c2e308b5c5597d38f21ac7c9bf65387b8d8ef37c9a45be7d6a39fa190b)
(pk 9 37 0x798a61acf38939275d7e7114d0dc45c8d6b62767a38ab55056ed914e8b976864afc8e321ede59faf1ae6515a512923bf57ae2a59eeb655b3e3c47f1639d87d6ba7a33435f89d2977a8dfa678d8e41b23a4d8ee7712ac97ec4e71926c6e2d228f638f6df9a22f5515ae28f0d848b8443b5f463b7383de655bb5ecdb1ff3ccfad99f1f0ae38d684cf56ce443c26a31db1358fccf696bec6ade311e6a55539a4727f4c843b5c324f63cc78d674cf1e6b623f99c76f95be333c6491ffa4c9569d16f815a7bcdae277f3db1c1ee2694786c991d8939dbb1fe794991e0f356b96c5e6e4dae97864b859e15dc9329d5f89c3616fbb4642aad884340d56dc695ab6a5be21db35c1a5fe4c2a792daf6213cab466d4e6947c8710ce856fc1934afd3a27887b4db1556bb5af06a3f4fa51eccf0d32a87143bf42ddf))))
(br 28
(br 134
(pk 0 0 0x0)
(br 122
(pk 7 25 0x97b0fda825d36d6c9c69ec5c85cd4b89dab77097c42325588b184f2870ab3e9e67bec7e5f549275cc3bb61856949795b94b0e39e682443c97d18d78ed88e6a4b68b19438a1c1f4f0afed3f16e336ae48d519cd8ea52db1f10dd85b9cdb3c1ea563b3d2da97b57216fc781a122af213c422a8e8578469e367cd42131af26916374b0ed8b3d8e192e7430668ef684f4582dc2d70af2641fd)
(pk 9 30 0x2643ca18f644b71096eb6b8516769fdb7c4e1e6c4516a27a0f0d84fc2c396e930c94d6ca2d1d75b9dd29d7143139fa2dce5d21929d0e4cd093b916b85be329c69a449e7b3d108a79ec383c1b4ec7824789356e4eb3f1c990c9458140f9bce4790e3a67b4ca494887b51654932415bf1946e70cb5ba5d8c29a2f4ea2cc695b2a0de78553acf0f19fb19f8551d33dc699e6547d8e8669e0b7c49ab6a1dc2a947b54324d3c98474206a3c1e411fa2d1f1cbbeb643329a4ade7d620247adf35a3e49b8c4742fd70899d71334f35208ca1511d0d5c1da1fb36d439fad9bf34884dbad9384e2b66ce9e82d4ec830911e6daef90aee483e377956a41ad4b632641f7ea2c763926d3dce1a9273ae352adc42e94323afdb7dc4a60f34acd848b22a50b7daefd53fd9dd8d2fb143aed0ab60f1fbd8546de7ec79f152a542a7b3e690b)))
(br 160
(pk 7 25 0xe25652bfbb08b6dde390aec8ca0d74b5e7b3c9cf5a47e3a1516f855c6bb53a2708fac7f41fec6d886b4f4bc3ae3c27fd35f9323d1d11791dbb20c3d4f2911d1928eb5df1e7664a7c751fadaf4161e529fb28f39449cfbc750c3371a7df794c53ada118e54a79f)
(br 184
(pk 8 25 0x6ac3b3e692f59f3f9a56e122a71d983e2b56e29ef2192c3b6213cb921cede4c799a53eec2a42adb72ff79b3e8e5ea0b8465006cfedee96788bce746ed5fbfa9ee961c368f67d37c56d1cd6682443c1547690488cf9dadcecc3f9567ca6796388e84360f56d9e9308e859ec70f88d47b57245e4165bfc1e07917905cfb7ba4475bdd8428ec7bd3b6771d2ed9f3fa9ecf515f9a453ddef3ae10a08234f3d9cd161901f8e9326e1d1e1923f972e129eb75eb3e6947087215db5cd257b84d6b129e4255858428e55b3d54350d71d12615c747f42ad86c1ecfbcd1c2ef9d5b474742bab91093d0c91262ddae6b5acf06bf1d7f31d97b628f61c36475960f473b0b18d49351b1cc6bf8d6b9552df36d2e423dd8ca7416cf6a410859565b52f47b3f3d23bb54f6bab553df)
(br 62
(pk 4 14 0x13abb23a2e5165bb5d9ecfbeddaef91c16bf)
(br 166
(pk 4 10 0x3f8cca60b268ca75c6dd2a8d4e4d5aa9cf)
(br 16
(br 60
(pk 8 27 0xc88698b287645c2bb4bd3ac3a4c7b4111e3c47474ab194fd3f97d76f2bf16d33cf28ecf75c4984fef869bb568fdd2c72eefc324edcf4364cb3c76e70a10ddaa8566485afda33dcab4bb8a9be558ca936799e9d955ce5fa3a11e3c83df33d076d25347712a91d73ada1225b864a2c994e8474996e9d4d3cfeec634956163bf9ede83b75cd7794bae6c278ae4c69af7596fb19b7c3d1db26daf33b5f6cf6cb5d7b5a5518d47ddb3d5f91dc74c71ade449b497dcecf23cec992dc2acf56c765bba4725593297eb91d77c1239e8f37a09eaa678c911f8439c8a745fa3dd97a162eefcb745855a7f487)
(pk 9 35 0x3b46a49869e86aed5b537c5cb863d2df644413f8b91fc36b70ae3a2c479ca8d16b68a7759b1f3b8456cd5163b20dda3fed7b8648b97983d8ebadf25bb9dc21320935fd175a09379172c3b84d44f134aeb8876f8849c2a150ad271a348d73d1c0aebe3a15679179b6a751e936a86921d2df46facad535defb4abe4c477be1a8afedcf47923cbe6a96fa6f83c3245cb8516e92ee7447c38f282cf726ef9577ae31e4492f9e75a8b7b23afd13b7a6a21270b7794d6df0c909122f1e5053a97ae6d7e2745b852dfc74cf3bff57eed23b573bee322f5518ebcdd8a62dc7623bce6a3c97286718b0786a72c88648ad2a77deda479411fd5455cf0d78d1d8d2ce67a477c9a5da5b427b853a415d869eb1aa1cbb0b70aec68ebb33c8723a10fc995a324475511eaee15fe3ae32b693385c6a888eb699e4e67f7d9e994569aa75357e5b8d29d516bb6fb5728b47dd89dc2412a88793195da3215b42c6864956470b))
(pk 7 30 0x2e4720f2dacf73a5e7f03acf1321e97deae6c6351d3a1228b0d784b72f4c6f2624c246cd849dea08d632447c899eb8d1947d0e1e4e11789172671adbe4c9ae27417096e50eb3776ef831a6aac493bb0c93a4b9726efd48559fda210b176559ed21265b8f26b76edbf))))))))))))))
(br 204
(br 76
(br 122
(pk 8 29 0x33c541932e2b9c8454ad8db3c8bca58aaef1cd42131f9f0e1707ce697a3dbb3ed0ad2231ca8e54eef06d284f5765194a1b34a53f3bf6f93496331d9e6fe7fe7ae765aca3f9536f1b0754ecf020dd0fd87f529aaedbb3522529ff499e422a258dc7ecb39ba4cf1574915da038e4a26b59ce85def352917859d2ff1505806b6ef030070ec3bbc1a32ba4ba0b23a97aca3db79ded8cd1b8ee94ed4d9876b12f6de1930d749465c714d45fa594a6603582360e4649b4d52c366bb2867ce1abf8a8679e1ff3fec3c2fbfc173c39e7f4b746ebb33ca99e1f0ad2c2ee7875b20d529ec06a7724720b69)
(br 112
(pk 7 18 0x36559efe4bc78570e4d1503268aaf8be217f29b2cfc7fdbe7fc3638e342bb1c86fa4ef7f865967f5d8e5f231bcc55ec2a1e3ed094cf93fbd99eca8fc1f4a31d2ebf434213dcedca96537cb5cf20f9d0fe54a6d2020b)
(br 162
(pk 8 30 0x2afcd2c350f6caac661b0ab39e715edc9fd4c55971c6abef4a4062ae9c55edf069f1aa5238642986866976bd7c1545eb0d1630bf4f3f81b6fbb40d0f23827d20f8539b4a5db1453e896e7e6a1f97446e3739cd3a5bfa60792fc396f3634ae305ef14e9ca5ef8a607f794f350e9b5b229482864c278b6dd35275441f6442795e9a2d82bbea6794bc2df6584d1bee30d14e9f3d1074a52f79c787739454ca3b20307ce679b0f3abbbf364a65df7a96d794b7f1cc3c9a661c851f1b4e76aecf20a17cac688a60631d3dd35d807eb7cdbb4758165cc5352ca8eef868c8d665a9c33d6a773bfc8a1b3f975b20a7acd5eeb63bc0cf6ad95b371a944e5d2a54269)
(br 100
(pk 6 17 0x2acef9dbb09d6f0a90a77ed872ed8774b2d8e690d2134acd8964c8b67347ec65bde60f89d3bc65d8a9574b2eca7adec3b6f07d353aefb93d50a81)
(br 242
(pk 9 38 0x14d09178edbb367a38cf5bc845bc6ca52dc8d749ccd171695f36a6cf5654798aef9ecf2f3358fc3655b3dd25b11c7f9665886952f38d2ac8d678b67919306f6f85ba12ac7f4f264548a12683bf0937f2152b2dace3447860b955c8ad75dbbd1d4b77d9edcb2caaa62a32108d954357f43153d9c51ace95590a0e7467ba10a74b5b65b5d7623b8d1c522b3cadce8ab993a9aa574f38bf471a957c610adecf15229e34433b8e16e3942dc8188e2da55a4043b1fb2224dac7f02ef92f2e5ce1b2dd9e67e599e8a67b4aaec70194fc6bb0d3765453c7a9e13dbb2283261dd3e749dadafd0ca40da11083642b76ccd06c922865253a6bbe55da7a217b0e54a6302a520d3db6fb8d39d5442660ad2eb8085cbc88effc7348e2e1ce70d8fe26af8e4360b5b6e51c47e9659e5b7c8fc76795623b480c540691)
(pk 8 35 0xab67ba4bb11d7e3673299eeb65dd394e39298fd09ce0d466ecb73d9546648a9bfe1bab6060474246bd4aacf8f22f41acdbb5ae4cba47150ec996e94957c63a485b967a38e2a74abdbe2dc092f14d7f763f3d808a9564e9550a8d9e2137277a5fce93f9ed3442721b1f8d65307e8f64c7f7aacdba4e67b9d01d6c54e9559ce042ae778e9e0dce6cb7a9e350646b6fbbdfef34329be4bb64db952d9e2ae901809171c77ddb3c324e8f43bd5c5e3d6ece41d1f96fad88e55f4a572aca60d1b9360ebec4b418ca2a4759bbb74f553d4df6445c80a5ee11b58ef52de4e96f45f4f2ee9c77dd8ccfe94b5ec706a9cb7b3ffc3c53d6e13c5bc791e844e215b5aee9bb694079567956d2013fb84d2298d9e41e1e43d3cd9fdfebf2df6f03cd3d255b72c715a4587))))))
(br 36
(br 208
(pk 9 34 0x17a84559e33194d2211534dd965922cf4045ea3acf52f44758cc24ba50e8f1637ac166a5e8102f6a184f2bd4b5b02efcbd5d80aff9319e036459eaafd3d70d7035b791094a069a9d37aefad9770cbd02fb5f9e5ae6967ebc5ea13fbe5e6a2dca96037483dda0b6b8a60a516bd652f54df2922058519a5c758140caf52869e4bdef0d5d352f5c53a70d6186b7f5b11781a78af4b8a84a9daf2e9254b55cf3d74334bec225567aff6474ce4f2ef4305157690bd976d92ec0a74f6cf7480c14164a01a6bd32177b3d3aa708b722509e3c80a74e99a90b734f17a6aa7ae6eb15f9afc9855ec1601697484f4a21ab8280c0a079f22735210d7484e2b4b26bbc0886ae0d6f4bdefa503e9c22dcb932f485ed9ecf4066931af81db59fd086cdc9507bcdf2ed17042362e29f4c6bfef5c4af310d13661991319a4054f05958f628a642d46d8dd27794e69d30d3a6048e8944e86cf348ac2b49aae24d542fdf)
(br 160
(pk 8 31 0x8f2b31ab5f25453328fc5fcb0a87bd60f82a5cf6590ae39cefe1b08ba54e556bc1a45eef074720b007f5da1b61c24b73f6488c6533dba60d026891d7e937bdd34194f45e233b5ec0fad0b14e9c77eb618f5ed7ec78b73d97c27ab5dea1c29975d356f7bc8419e745875cdd3c58d6759b63a3176feb6309ee98496e8f3cdf9da65ad8fe2b1241aed0935195defb3bc2ca6ada13a40d7a59685debf638fd1e02f99be213183c3bd32bf4d09159d91016c6c396e31d3cb26c547bb6b651dbe211774cf2ef8ca6927)
(br 184
(pk 9 26 0x1567af5c956ce60d0a8197af615c72edce841b53ab642647fd97d22ed43b9213994efe761c858e039a21115f6a71dbfc84f6fe211b2b15e51ed053a7df5e8c3f6cdf5dbf4f35a4df10cd74bfcbfadbe4ed74aad7ae9bbe1623a7b0694d3af3678a87854f55db66b67f86f3ccf2b018102ab4c72a1fc36fdadcf0d7da84597f6fca593ab109c86ec2b7eb6ad4bc85d35da3a21bd35196e942559e59e67af71c7f6b8ac0c1eaa150794c5cad3cbbe270afe83a4df5debc034e15172ed541a1285dec2a0606f24560b6903497429a46bbc628a934d5fe4ea17f3f1553b92ff5ee110690b2c57d221c710d5c276b66a537262b249e5daff778454e1e61c55fecb08b5e1b1589c0b3d0addf9e7693a841ef615217f8872215c70acbd57014d0311414e9a9e77853dd6c2ccf6909ddaab0ad9e55f7c13a16382dd2ef9e41e979a4a6559ff9eaa3d80c1e536c6a7089541a1b67a277782cf22e63)
(br 162
(pk 5 12 0x3b5564df425563a3574d5b1def6a7d6cb17afcf2ef83d06692acc6fd)
(br 182
(pk 6 19 0x559333ac8acd834b7569178d2f60892899bf07cabd31a57e532b0a62e256e58e85275e4046afd)
(pk 9 31 0xe985cf63cba6318be4c9efbe0deb958ad56deb343c498f62ead138c77a1933a78e81e7b7182e44498030ae76bc2df16374d9103dece87287194736bf4bcaf633920ea8c72cf026bab639b5f90bb44ee3351562aa72ddb2030dd08563505f1f8cbd23cadb2e9b72217b3906cbd259beb78543742cf26fa5f8efe3a61bc7798957ec884f31e1a5e5b8c60c697b0e1b5bcb7726cf427bbe877a790ac3cab13bb7a4c38532b42450fe871c423674eb61556dd297878560c7d3c3bb5ae734f10946b4b71d99c683e73d265f6bcadc953d5b3db221767a55864cc6f7c67d6ebbb44e6798d178159514d080f4cc705665171d984f71a6fe1cf22513bb64897a9be152b15b019a0355d460a351b99ec74d1b05f8ccf2ac4eed7485cf67387057a62592206f3c6a559ed17edf0633b0ba1b6f915f2c70d836930780fe831e8875dfa113be41e2e19333cd58eb6f96e74de58e272fde83cbaf30c99323567ac75b32ab8c742cf555f829242eb366319e7b0bc78975c06efca62e95cb71dbec1e86f97995ed93cb5cca9220a62ee9a12dc245b7c73657b3d79be5c99e5aea1c4221a7fe8212b63a4dc619367af3437d83c633cb5d8e9ec4e9a3545e13cab76ce8542a74f3eb44efd69))))))
(br 46
(br 160
(pk 8 28 0x25ccd0b6f85a8dc763f516e54b07842bfd25377d5a79063fd1950c6a02267551e2b1a28fb5431fe8f3de562f2e29394691d8c97bbcc68ca2776b659147a392f768b1a3c4ed501ef853efa7064fbcfe5319943fe865d353a1ad3d4182df2ed23d1c79fea9c6627136cdf80f792528f64ced26f7e9602c47d8e0c04c8bb57e0d562133517165ed92651e5d7eb3d6ece4885bd1e4c86476fd0f199fcf3029222da922fd1d3f379199fd7c97a3826d986511bad09d5b4c5fd4bd1ea7568eff3793cfb54b3b435b206c301194562ffdbf4910089c2832764cfd356db5b29cac6e95ab4ada27aecafdb97c95b5b2a1569)
(br 184
(pk 9 26 0x1d2212f7a42c55908dab4e90f2f41f4880ee9fa07a382e48b997be78859f8e03d7d913f93dd2f0746e067f9457e84dbc846cf321ac5ea4453150f7b367837ff0316f1725b54f195c2030cb631e526bd4df76ba75a0db99b1aec22a5ce99e04d4cf0ab73213f80dd20f83774655fa488ecdda21475682f7662b0a9ff9ed209d5b77b9dc9ab43247bb0356d07bbe3315b3ccfc72507f2a09adbc95b1b0680d8e421b4855b0b048a37cab1521e90d73e68d2349c35b8ea7576b262b5e86a428e4df647be238559ed9fd74a186cab645df7438a7d22c88c98eab64e11fb6488871c51fd1fb774f6580d5a1f8fe851ca791c6c47e4c45e2e4b7b853a32ef8c997e8514a1d3a2dab4b7b634df7791aff7caf4f2ed77c53ad956ac5e16084d4a1dc9ab1bb329589289d67bbc1a132390bf9764e23b4884444236214d0b3f54425f2ef52c052f34b64548f7e24d7a1b559fe2b8e679080c653c82ddf2b31851b2555a0d17)
(br 154
(pk 5 15 0x3be0befab4659163a922ed0ad9ccf9abb7e91c1549959762e0d)
(br 174
(pk 5 22 0x20c4a59725d3392dea30186c1eef8fcf20c9514f72e33a7b18da7fe7bf456c7)
(br 208
(pk 8 32 0x3a6cf3fb92ef6e8dbfc85ac7f3a50b3c4aef9cbb5afbd6e8ccb69b7f178ab3cff73194bdef09dc69764acf5c9bbe49bb48ef90f0ab3d5b210ffbbfe6ecef703f9c7fcb0d46cefe90c60f399484a4d4cf31b5852f5daff21864e9081874d7642d8cbd39b2f56d3180c8eac479922fb352e2bbe238567aed248ca41b67bbe037791c84140f396c9de3977df6477f03f9e6d9317abb1d61a33436abbdb20312927eebb4148e7da1a78079ac7bed9ee91bb30f4c86b4cbf83274f3a78416b42acf6ea9e150a564d2179bbeed0b1fc05a22a423911c95b947bd9cd0e457b44236647becf10bb4931a9fd9f3a3fe88e46e06a6059b1a3b22212b4edf8e95fa11517)
(pk 8 31 0xb6c6dcbed7e45e50f34bf5706ab68f6cacec75ee331948bddf23b3dfe53db7cd8ef774dbfda4a2e2ca48f6c676605ad3ff42da5be6d933bf5a02f75e45624983e55be56f05b3c7665f9226e9086355a48dd9fe0777efe8f29cd33c3c360b1ca917c959762f55adbe849443da38d1933ca48bcd7e212b22be54883c0f2a2e094287638b8cbd323b72cf5bc2bac4a45e5df7680b959e5aa27a47f52916f04b4f4bd1f34d8f6f864c6576956d9931b3d78d0b8b7e19379becf1a922a7b1c169d56aec8e29e3a790c6ab13bb40d98c164984d0df7fa9485148d6863bd4a4bf42bb35))))))
(br 26
(br 100
(pk 8 32 0x2faf6ba9dd353ccfe908bf897a25d4307becd2dd2b1ccab08b9c1e2127718e5d334b5d7c97ef1562a42f62107d9e1a0797a140f7bad8d25f7192632b3dae18de656270567b2acc6e3638351beb28accad3d0c9a48af44ee9d3d5bcf40a078bd6faa5d2f7d0e0a328dd0c067f26fc7c4ee90d8fcff55a3c8fa4c55a5e0badeef0f093bb7685c645321c3865138aba422863f1cec61fe9e5f14c4e7d0eab318e7558536374f458beecbbe4ef47f078dac38dc161747aed1ca7aed3a87c62394cabd710e39ff9e02ebe3953726fb2898cf647432b14eab1c917932362f38d163195c9ba62fadd3ac76789daee315e7a2f85eb467eb9ec167493bb449a3b4cd)
(br 160
(pk 9 30 0x1ceff5e856a654b21fcacd28e3bd60acafdba54e470d844aaef074720b6bc1a53cd8ca7958bde5da191950e0c9234b2fc2cc6eecdd359316e8e3d49c326191a8b1b5c6576ab16a8b7a3d102f3d02c349ae62d9b68cc24470b2e82a984f195da29ea87ef2590d8a5a99c945abb7ca58109ca3de1e77e7a1a86835296a67660f514a477add1d9ea5e6df0d453188e86f651433f86c24278caa78d48f5a052a77862f778e7636a8cc8a0d11c0fd7ad2640c9e42fb45f865105df90decf9022715a46b6288dd1ceddd98758b9d24e1ee4f6c42e1b5ee397b4886e160f8ac2b8615331754c7bada10ef83422682d7eef8317c9d96329ae0dad02d5b8ed6c3576322a1f663186e5f8b6c189d8728eb90764eb6a79e55ae14767a4321017b06a5fad6da11d0a9ebf195b7c169d013cb5cad7a695c5)
(br 112
(pk 7 22 0xbe55798b326931acf274be2ffcacf4f3198d3a1cd2ad0b7ff5295e8ca2e2e7a3a66310a3a522fe7a4de7910954c69a41e7967ebc592973c8b3263a1a5e9e8e16fa3d9e83cbaf31531af615d7047430da167b4f478ca1e69f7adbe6931ad7a45ba1d203437e21532f9ed1f7c9e5e60f151701)
(br 174
(pk 5 14 0x2a53f327bb26ebbbd4b019ec29e32735aed06ff6b61fcab48da15c717c327fcf)
(br 90
(pk 6 22 0x3faadff1f0db0e33156a6fd23ab5dedbe3f951fc64478cbfdd2841ac65081b8c0ca12adc6b8a17e3284ab39109ec571c31eed082cf278d9d085c6bd5da741e58bcf1a190d)
(br 68
(pk 8 26 0x15b719e52f6710816e6bd8fd6dc6794b9a774228ad6c64ad99974dd29f67d50ba84554f571d2854e2a1f8ab8c16bd7694c1f5b67d9459fa7664b384e84d405eecc49e844eef1fc175b34b3e3e56d67157ad9e330d8e41679350a748e4a605ef718cdc9d2cb3888fe558a87e854e3ff48a7f78583cd90e588ed24d3914c840c5372655a96144222e310aaf9ebe3a414262774f5b7c9911fa66a1a81a75ba1ba14a5764d3cc6e6ab2bfc1f4e90b6654d8e696786811425f06a965317cdbce53a1ad124eb6e310e3806730f34956cfd78727443284ba49799d309792f8a956e37b00685d32f556cf71aa885293c956a784f36d718ca78d5f89f3d)
(br 228
(pk 9 32 0x5f0ab3ff4bbad9350855ff8abe90b23e21477b3cc32ff078f776272a9767665deb956e147a5fb797656d588be214756c65c74f22dc16426a09c078e8a96e3e53ce476c7dec28bb19114a6859e55a3d2f2643e11c851c76645f4f59b16cb698d086ec9c6a4dd8c9abecf8f8ca3dbc833c255a5e8f26464c3fb9374c6d3c84895beff53e3e8f2dc54859e0363a5e4cb98339e8bb21679b680c171f7e976f20f2fe395beb956d5c95be1a8910c98b6c7b3d4bc99bd02a7fe7bc91c84e9f25c99d3cf63e3905aed2f33e3dbb335eb1ad0d41c91e3dc21e1aa69edf75aa7a0d76bf2edfdda0bfa1c0b568370eab7cad2a2716f9e22f2ddab91c94f5c19bd2ac244ad67c7a5e4cbc68aa6bcd56b1cc7079565505bd8c74d83d7a191569e4c99e7596e26c2c7bf32ade70e16e798360b39d69af4db12ad77b7ccf3a674dedd2bf13e3a4d15fd3f5552e0a3d8c96d0c9aec8ed21b1f4c72fe34bf210b6cc8be27b1d7362dc9db7c9934febe87569fb1e9be568c872cf2651e979ecab516e9548475bbd7e2167ab7fac68f65695d71e416559a57e191933f46351ef37a1a8a994269ab3de6b131de4c53f6f4bd1e3b35694b9a0f9ed7a42d8b3d1d6f)
(br 256
(pk 7 19 0x14f0d7a6c753acf399a48f1961ce636be47ea79ab76b4cf5547c7c6fe9ec1b0c9ae2a48cd562c741f05679cdfa1d9c7dc6694705f743d3c4d5bfea52dbee334a7499b26bd16f04bd8c99192add30b0bd1931974f3d)
(br 62
(pk 7 18 0x422171ae29ccf22a1325fa161cb7a6feecdb1872424d211b2ec3c42aa7b5c5196c6424db628ee910ba1c3593764cdc438ee156a7537c6b1f0d4857ebb0d51f108574d62e99daf676b8d066742c11e3fb182cb79b696d568d5f2334a5db8e91fbd15b4bcf2bb6c6c384f08c7c42aa219d0f36354dffd)
(br 268
(pk 9 29 0x2ce39b93dd329ba7adbee361cf26967a38e7ae1a864d871fc2a741938faf95a5c50d11c8fa48851a85b8651e8fbe4d6b4ad0dbdc21bb271095a0ddd96ec393232108918fd5c2a4215797b35c5349a3f7aed31dd8c190b049ab57cf6320b768bfd363a0dcf4679fc2742327b63a67f4c8f6bba7adbe537f9a5d363b3cf6bb477681935d8c350b762f2ec61c64f75aef007d2843c864852614bb273a79e867f4cd58e695934e89c8f0b2976832643b19b328fb0e1b71b1d8ede8b8a173cd8931a99e1fd27293485bc99b36c6a48958bf5c5c56da0d6524eed0d763058c85c542d8fa647cb79cf1d3767b7ccc845ec396f1f70a75d3d265b7cb79a51ffa212ad9e336b9affd33c35420b7f35f3d33c341278e86ceaa678aa9d76ef2bc1da101b3d1cddcf42147bf3f4bf3ca4f93085714ca5691deccf5d99eb8afdd737677a10ae2f6cd)
(pk 8 25 0x14e4217148edbcd5349976b76625293bdd533c843456335e9847350b03eec7c9326a07a4c16bb15a58be0f52cd507a96fe210dfb3a69309167adbee96b70af5765b82d1ee4dbb3146524974c0f05ae2cd35dcc35108c9af73ca3d68d8cd6fccf15690352dbfd1f5a1089ec99153a32b93264f2326bb5f9ecd4c3547de82d9e99ed21f06cdbc3cd76918ded4ea96f63a7765b9b696d299a4f20f2645c5d767a3d99ed637a3d994e9f68d5d774dda21473c845f6bf00c36520690d692442f7474a15510e3ae17269228e6da5589c27b0eb2656bc842c68c8cabb74dda08bd676bd8efe89c6c68524566c766ad0fe847667956acddda3864d2e4c64c6510f4c43da930f26a1656ebaa7a56e7a67b37c67e7b7b1f)))))))))))
(br 6
(br 208
(pk 9 30 0x545eec6c75a6aeb7cad2e458cd2a56780cf649ace5574dab97938d0d8e6d7f870a90f269d0a90f082af2cf6454406ad34c793a0f24f7664c8634bba44934912e2b0e696df79266b178e72a530186c1e57aeb12c2ae779595de393ff3c351efa75b0d59faf0beb81feb5e567356454a156905ef43553514309e71a3261556c6ab9b5fab4081abd210b0341314a1a9a4cbe6c8aef2bc3c8353015fbc90b931095864e9e0ab3d4f28d6c735356b5fae4a0344c6a02532b55e0a8674e8894d7e7b5c57b41ca147afc7aa137769e5ae0f03c6a29d2afcb782d91ad958ba7d2170ac4376d8d872983cf2363fe34b7afc5cab6b6172731ba1b6f2dec8ebd3cd28e15412fe377a8ad0afdda796b83d58bcd73cd714530a1276ede363059cda3946f4510d52c79ad0935fb69e5ec30d6feb6026915064f3e5256c5b40fd747828b6a1d8cdb40fdbe7901348fe0fcf27)
(br 121
(pk 6 16 0x47a106285c7d3128842c435abb3fb5cf31f239aba43cada52641938f2954c948123e166da1ba6dd88ee96df61d9eaf763aa780de9d3e34ed6cd2cf)
(br 178
(pk 6 16 0x1bb309fbcfc842ef674a556ccec67b5e99fb2bb2f4db4adf2ad64d2446a275d85dd38f8177695737dc64a09576e77da184f3da12b)
(br 238
(pk 6 11 0x19e8ea5094254742d9cf03caa39ec2e858742cf6b874cf978f6d25613337c845621a50ba57eb54b8a7b4bd64d7a0bad84a32615bb)
(br 194
(pk 6 12 0x314344ca3264d91eb65ebb42e477b0ab4d28a58a9086cd2b7d22cf719af23b227b5e809e41e56bb)
(pk 9 40 0xca0b07956b7b5c5c174d0adeae42c2e2ab69b6f6b6f75be5b0175b4b6f8d02cb90912b15bcaa3509ee4c678aa48bbd5b2dbc9260cfa45f6f2ed05d68ad3ef5d45bac6d3caac89278726bec35374355bd4ed8df6d5ca9f37cadf2da3c85d2276c916449225c74ad2af852f01187cfbd1e5d0f1f13a52b264d568d684f31df5ab8a86058567a1f93b5ea276d622b44c8404150ca6bf1551a46b621fba5108d98fd6c42f1acf491267f413e32b6e9e98790bd68944e3263a45c6ec756d7e7c68ecc79356b991b263cf5be07f26116deadbb124416b4aff0d72f5b508b178d9421cd8f78e9afe21a51afa41e21538f86b424e23e86c9b8cf2d711f5b45c53f2528a0b71ffd23f64c794bc2c4bcfc8a53ebac9a97d302c5c5978d8d15f37872b7a6489f37762918fde9ae1b87aec94d727718d8d4a0ae3c3bf564c326c882d5abb129cd6c55cf471877983673a156f9ccad7ed28876330f9122b1acf4c394fb383cca79f4c2bf231adb4278a7d23b25fb65e431eb1ad6454a5b10bd854f37a53e5203ca9ff37cd9cfd714bb183cf6d756894e6c43760c3f4d58a11fe3e21a507d3d9e8e639fc4aa567cbcd9020b2b2b4d925364f2ed2aa71c82cab69))))))
(br 100
(pk 8 32 0x38c4255d561676c912da39b16324c5f8f6b86bc5ce35676cb5ddfab958632ad1f8e9ae650562ecf473a59e17058c8ecc2b5a1978d8f8707ce634cbdc28f2de5bad3d298936dac88ac63126fb55daf4376f7c1c6a4d1e4888e3262117063749af5aad9959ebecb1847a396e922ab98a316bd9eec62b76ada568c8ad472ae6518f1d036f4165585085b7c545c58dda5e85c64d3d30157c5376d6c1a1705f644eab81134d254abbb14eab6790bd416cf4219774c7ef308a96d7078ca2e35e84ac32639b9d3ec39ad90976ab7b)
(br 160
(pk 8 29 0xccac2bfe56a63f0acd39c7395ff18b93467de58543c2af60a0fa5c2b8e59392a2fe1b74a9c22556bc1aef0748e39059af1de8ee9858335a6c994f3d714cc4532b75e26d8ca5bbe8c77b55914bc99537f17427da0d7cdecef998a6ef0a6c94e18319ab5d0c57a982869df1941aadd1c24ad5b453860d67a0b44d8c3fc74477f2708fdf1df636b44786a277ff59eba6d7139fb58bc56c98ad2e2f4d48828c6790228944e6c8a8e13cdb4f24da75b2591989c177f5b04ed60d4c6274bcdb49976adc0bcf45fe4c6b86265fb3a29a8edf39c0d6bc709ebf6c99b182c5c470c9c912f4a458d0b95a1)
(br 184
(pk 9 29 0x934df3cec6559b68b73dd6b3d07954ed6911d5bdf2f4e14e86dda69f523a5fae36370a5e123ae692dc086c9940526cf4db5e6bf4e96e56f8b1ab414f297959af76210b0d435ff26ede15dcbcc10a3bef1d0afd6b9b9b6a6f89de627b9161dc2bd678fe79562e4ddf5ff48fecf5533da47fe7ab6a73d878e4e6f81957089157a0f15679b695be2e5c2d761c06dbf1c118b6f335053a50a8db1845e8e326977c2c1abc815f368e23d621136d726efbb4ca363d7cf42acf34bb4087f2acf2172416562895bf45ce73faae91491035d953a1afdcecb0197c353d9ad083d8e5dd5cd28e16d23bc8c832422113c9c423f8182d0df6f351078ccd25367aa8428e2197afdab936dac47902cf447e4cbb170af7cab1931e4db573632b2ddf5eb3d45910589ce9afca609868281a8e1baf86e1e2a2fa1108888a65679a855a442cfe4c352ca873d3b45f422a32b9310debbef65d97f5b13b3d3d8129dd22acfab816ab176e75592e545c9acf2ad542a5da1c7084d47e0f0110a9a9cf297b1cd22a062f6888f7ec8af72f99e1e697982cf6025663)
(br 178
(pk 7 24 0x3726310aa86a650d5ecdd9b3f5c0bed3b73df66cf01a8becf6b4f4e34355b435bb0c985c9c6b6d3586339b195c9acd8cf792dc4dea75937da180daecf49c43575fbb464058cb5e488f256214782c7eed2643265d8c8d41ed717)
(br 154
(pk 5 16 0x4bf83c1d7fb9c220d0ad4dde7f82e79548ea71c82cab)
(br 28
(pk 7 22 0xd7a617398284cbed7d68e985b32ae2966cd4dbf5a73050b9e4933871d3a67362e29d3c3ab1079c6b5c79979d3530d4e6d7ef1a8e5599ee9271efb51ebb02676ae2b65e4d4e35c98ff5886b7b9cccf74fecd7860a7bad1386a19339d0a3976277dc78356bbf1d32105475302ab8b5a07e786ca6bf3c89c08c8f24255ba616fd)
(br 208
(pk 8 32 0x35748ab3c3c373589ef9e363a1caa059cd864c93194435772671a8f53b720acf3d99e059e8545ccfef98c03463a73ffc0f1503f3c6efe21030c6f5265b2116e5673d9af4c35219a3c8c997b9e8d6657265e8100eb805c6aae0aac4a22e1ec3fbea767954e4790842c5efc0b1bba5b196d1941406bf1ac333c8473f61abbce6a21fe682c7939bd1e46cabd625e855fb3c0633ef7be55530d59ef68a6cb02c637e373fbb5ae0f06b0ebbf394d0d9a9b78780d3507f4d6c5f9abbe19331af27ffda3854e98dc72c39a9c6b7665dbd8b71c817d8350fcf33c06149b0c36f635875d9af486a0f0bad)
(pk 8 32 0x15b5e9aaae5e8113df6a767a2c6f516de40d591319635bb935f8f7df18735e30b99f2f1e7b4e371a45ed7034f6bf1573d4ec8909c6930ba388606b4127b199fae0f8ddda8ead0b9ecc3812f72ce91bb3c6c15d72382798f1c06d689d9101a9cb7659fc727c6b6d00af5c68078d714425c50785c8bd5ac88846c5e13c72add8d6d3fc543942ad8f0f1a86c98499c7873985db7c1eb38f65fcf5e6537ed628f11c5331d08b9361bedbb309e793ef3d07ce68f634c72998c61c63437e108bbc686359ea145e0ca5bc7e78d22f65b8eb15e9588bb6fb1c6c9973d31cc61404ac1cde1d06420f67a55971537c2d76193)))))))))))))
(br 236
(br 100
(br 122
(pk 6 16 0x66ff9fda55a42a0663adea76e8d2c7392b6366df1733cb3d6c843e74b75cc1674b554ecf150f1f2578935d22a420d90d496e2b3497e194ecffb)
(br 112
(pk 8 25 0x77c8fb2d7a3e21157b052eb77ecefada0f0b1ac92bdaf47c625f36d2eb7618f6976e9c6ace328de36d163298c933dbd11f93054851cd6d90de0a310797dbacf69e50ead4976b896dd6bd5a943a9e474f8c6213fb3e0b1c845baa583d1e0de7d12ae533f8fc1e86e92f9b69327dbdb1db186494385bed730f4f634422a2e45b1c16ff01ba5c2452dc6595fb2983e3908bbc75a8b9da4ff71f3)
(pk 9 32 0x1b7f0e5bd9f4eb845c94d910d660ab7d1c43d2ff0fe6b3d64486db5ce10ea7871c935fccfb36769723fe7d6e769d98a24eed738651617ad461d9e43e383ccf02017122dbc4f8764535cee1011725bd48b3e19a7c7cd8c7b2a07e7eb8d8c7b2a61f3d1cb18859f1e52d759ed5647c26938cbae13e9aad96cc107dcea44f1a3b36df29843a918b0cb3fdae16442e10fc42acf8f473d89f55ada70a641c944fdc21b07d3d588bf9f6df14cb18dc74f7c872cdb22e16df0cb3e9d10fd83d58b9329bf8e2c3f7d9f6c6ad5322150e218f95656a023f050909c3d4ebad4b7260cb84ef0f36fe1c0f1b00e3f45ba7b1088aae558b95b77dc983cf6cf956394e932dbe7664d0de79f43a3c9915636cb018b77f1d996d47c328b4e8ab4745bd1f0f0473ccf08a3e7b021f43a11d98ac7b0e4cb3eb50ae7cc60b2eccc7bcdd2627b24dbb31fa4f679fd1f47bd3b47ffb3a40a72a44a6e4cb7af42ee161d561956a163eca956cf69)))
(br 52
(br 184
(br 216
(pk 7 21 0xa9779175b9eb384406dca96dbcf63d9502b6d1ccfbd2b792a70688f233d915d2ad16c318b6fe1b8da2d0944d8deb235fd8e1b1a83d916b93dd9ecfaa6769d0607cd7f88d9ee90521d29ae4e22e44370326bf85c8115459df3a3cb5d3a024ed93a7836c3a2c077a0d81f5b5a8edfd13848b63552c041a9aa75b)
(pk 9 30 0x4dab6e1a51594bce27268184f8e86e13dada448adb108d8572239e958e4d86c8767a35bfc1e371154a05a9ba44e528791f3435e7ad8365621037d8871c04ad83cae1cfe69678573e2167b3e47919a4324ff16298f367d6cad67fb5588c61113ace6791c35fa15a93577a9cc38373508db35c889b5b3be1e1ae5885fdae21e967f741f9a87ea27f42163d50935975b323d28f73b3e1b678506a84555b4367dae4dbcd4b07bd836425365ba58ecfb3c3ead9a111fb3edbc5c88741a2cb78b18e6df257b221cd8eb7929bed0d45524744eefd6a3f95a859167aa46513b5f3d3222a5365b1d9f0b7d4ee49082d5a792b2d8427b4ae2de1c1f2dad75935e9fb1e192a902f1d0b79111ae6212b30e27e102ffccf352aa0e741edfe9dd2037691c8e83d9f6b8fe4254d79eb9fcf31c859e7f01a91ac2c22bf94e739d1f96f61c02f22aee29067953d9b4319516bd4794b5a069fdce2db0e3296f5ea681aefe93d87b5c0ba9057228b61d66d7a632740eb7b1))
(br 160
(pk 7 20 0x21716b977fbd4667f3d7848d67c8b8ea5ba4a6d71f83c040208c8f39035a1d9e44836da9a910a7fa9901f1e2327c654a44e8a1190e52c4e0d9d53c3561c2c39a6b6f6dbfd4b059fa3d6c4286a2e97cacef36e4f6a583e396383c04a7ce0cd90bdab6542a7f69)
(br 112
(pk 6 18 0x84cabd644633efbe53ff4bdc0687ed7add6459f444fb5894a159463235bad767e7a0b658573e53f5e1954c1e69182fef3)
(br 162
(pk 6 16 0x9f0b35d26b51239a98d539cffe2e54f2695a6e84350d4fcb780c35537798d1cba48d7fadd9f34987e1)
(br 76
(pk 8 25 0x13a3dc45c85bd09b1f1916559eada3885c660bccf2336bbe87298b645ecf8dc47cf5b8540858c4713c2deb86e390194d9116c1b9fd6e3c43d6f8c10271d3c42b76780dadc7ef8d59b16fa4a2cfcf90e139f1a1bc7808783d90e84b36559e156781e1384cf5bb48e1690a90e5bd4e13c05de2716fad96e09e876f84ecf3bcaa84f73a129271a8c62e50b3d322b19c4e509f6467df1a14d11a1b222c66b93c42650aa84c4e2db46c6e2ef425990fd8e1f799c4cce323d6daecf884a8083cd38719e42ad9a94b7b010d66b340235f30d7fd4e21fb23d6f6c43521679c9f6cf0e71ca59ac6dd2dbf962167ae8026a21c75496e8fe20561dd24d02c70333f3e1ab880915359e2a1e1569ad)
(br 232
(pk 9 23 0x421654fb4b7a2db153c06cf8e421498ae38ed42c71c86c57ec2b5a78b7c58d0cbc215c88422bc41442cf0d1de84cacf4efad8855b645ec56c291dfa7959d9f6bcf77a10e7a214998d56cc77bad8f20dc5f67b1ce9c7bbd53c3c2186cf5527442fe3bcfeb661fa4fbe70ff8c0b912a8ff8e0f1573c9c239553a9611778e4a6e706b5e5bc9967a0f95455cf6933c8bad8d2540854e284d7e78575ccf2f5093ace0d75af2ed7aeb621e1ad8dc7eff7089d6559d1653fa54b4e844aa8f33d6e2dfecadbcfe99e2ad20b1aab3d1e53bb1b2213cf60d70a2d5ab5c4f523f94d9e19b7ea10fca75b67d1c79638a86b83ad8379e5b43907af42b1fae61c364af8e550914eac8f92d9cc9d39074adf75beb261225bdfc56e3c23374eff99e048f35ea62c4cab60f5932dec3f4887842acf5bb3f2935)
(pk 8 21 0x6aade4badcd471e1cb78cd8ee91ca13a73f5e67869af67d3c2b670abdec6a449933d5b3de44db4b38859faf2dd5b0e55b2df0e6bb86c995b8f23dce360d8e7221ae7ff42afd56c3ca795bcf219d35e059e95b00d8f287c3e7a7f6c647c5acedbe2171916c3d6d9e4ee91e5ed9f38884e4559e2649a1f5b16ecf1508a96b39ed5be967cd6f4e96795b09053d7ed9e7f350348619afe4d4433ce7b4099f9f1af2da6a5bcb75156ff4c39b6bedfb7a010a95bcf357deb8f567cd5c245e9ae4d4896eed19267f7c42c39178ca67adc5bec4b7af69e479fcc3d6f3d31d47ad)))))))
(br 68
(br 112
(pk 6 26 0x21217f0db65de21e91fce74e5784b72a594d9f31caa537ec3af4a21edd715288e09df86d4421bf4c8859faf33f0e5fbbf4f2f893bd07d5cbff911ec89569365f3e6217b)
(br 160
(pk 7 20 0x1fa84d66a53154a632a52b779a8b0e3f07847608b79b8714fd70e1719d8c7fadecd8471f09e474b76c48e8cd85a9c3249a0cf73a3d51f0b77c8edbf910b90fcd4b2991948f9385cca6b647c08ada394f647f484a897427b47bbcaa31091fb89fd4b79b0ea707808a656f47f69)
(br 218
(pk 7 29 0x857ea92ddfee155de62aa10d83f664533705b3ee92b5c3bcd9f7a211736644e17a232b930290e7a6ccf6893645fc1ae1d64c16e1b9b2f65be6ecd5a9267b71a0d4a1d53d795fd3c9f1916f29639a5fa3f)
(br 184
(pk 8 34 0x126db4d1d9b3d4c06dd5e9ecaa023f9bb1dd2d88fe0ea101bc91e5c966f0e1f3b7fa1e6ae56f7097b3a0bd67c787bcff966c0a2c287bd6da6a32aae3cdf80745fc689307a6954f6c740405bd8de53a5bff587459a987bd018caaba8dcdb220f334b62acf7fa75dc52de13dc20896dc8864cf1b1e6f4478f0a81a3a76b3c848fc989733ef566cadf7243642b9b6d9ab1d3407bc815396f19fe78731a32aae15bf0d62c02c88c8b6f26151777c8f4f10b3cd6ad9fc5c9b6a742ee145b0ee4d4f5ab3d02dbb5966a847eef4e94de646bfc1ec399ea685b0c85cadf1fa8b0e4dd8c665f3528df8fe06bd53ca28e9354c0ed9b23d6c2c0f5f8358718efe840f5ee795bed23938550b3faac6ae79fa573e67c32cf4049369)
(pk 9 38 0x30e298865c04352a5533f9f1e13f088ed10ab3c3dfc69fddc50c936fab5c8ae6c31b1fc98cf634b182ef41cbc8b827ca4b374f19435cf4cf7b57e059260e2ae6c3cd6ad6e905de8cca6328b1bb52df23a6a2de5bd3cbf71a67ca569eec60de3c08c780c75a9c27b58b19b682ddf29afc6502fb57367b726b6872798a1ce4aae977dcea27f0186dad7e389d6b368b3d97fd2130d6f44272211b0b97fd9953d9f644c885a382ae253476907e5bce35b955b2d9938d6de5be2d4891d59c5b2485c4ec76fc8bc932870a84fc38b1ec60f8fea60a7adb5ad3d09edbe532dfb197f871383e32e1064dc35c8884f60329b72c3c7b3c76bd66a3f07a9cbe0343f2207a3af30c5357929c5ddf29efc2dc657edd59b53917d3c1a8ca114d6f1b7d6e533983cbf9d3fb85561616f42cf70e38ed2acfcf897cf2ac55a4053efd)))))
(br 228
(br 112
(pk 9 30 0x595964729a9e845db7d4aad09e10b3dd28f07cf2c686c93019b6a94171f19f23c7ef423c7d8ebf2677662f91f5cfb644367922f264b729f168f67db7ff447528e6c422b4f299f6db431a84322c68f8a8b84753bd16c47db64c82db33f65b8b6f205f9316316d9f3cc79278730f1f4585be4c94fd70c8b65bab5634a696fb6657a8f1affd726e20b52e44142af66da49c300c16790869e360db9c6e0de3bbd75ba45722a2e517b29eb73f7e453bd0b7e4e19c5108dd177096ed92bdf2a7b5eb567a1e7a15678781d667908d9e59ec7d7a07bdb75c42e56ae4d4c52db90785cbecb4b96f8f5d67b712676654adb50dbb323bdf00dfaa5d473d6bc79df28a12884c58c36e4c14a1c27b632a99e2baeddfb05c7c7babafcc7298a8b884e447af58d0ae45aedd985be4997f4f470ab3cf61e47ca226ad05b6f96f264cfc397e61e3edbe8a24d7ca22bf25fc319f1f530ab3c3c42b70285dba55717ca1afe3c2a4391fdac47d91d0bbc42f62db3ef9079b2559e9f14d1e73bfc1f5ec7c1d72416ef1c955af0d9ed9ef986db1d1d5a953c83cfebf0b93ef9748e436a26506654242a1e15036e42efd61d1ea7512dc22fb778e4aa154d6db920b536bdd2e769)
(br 160
(pk 7 26 0xb742210b0a758827edf1a8cb225bc653c94eb77fb6343138737e2dd4c8a5fada9f30ec6a3e26d6e3a12cc10bf19ed0b84f531e58d63a232c9878f85d6c0be70234366cfe192b7db1b3e5b8b1ab5ae0f0173de9a4fb5e8fe9b5a3fe390951a42b5a99)
(br 218
(pk 5 14 0x67a2da51e63b3cb650e67878e6c8ba7a198fc23294c4ebf)
(br 184
(pk 9 34 0x5f89c1f1b9ecbe3522a3c05960fadaf5871e4ccf3537d845b91b4aa6d951b3b79e678ff2e3fdeff856ff5c2cf4ab7db225bc8efe02ff61d1ee4852c99b6573e0abf96d1bb3ecf55a89c1f4e2b5dbcf6a2c382bfd96cf7d94cabef36d9ec3bbd4ead71c4dfd150331c47ec9bba50815b1bfdd274a1269822e26ec60f7910f0884f3871ff6259b2310ab7caa55b3e160a80c1e38aad4076ccffd690d35233c0b1abd6b8559ee4c5bfd3642ad22e5e673234065bcfe67bcc75be41ad92d86af37b05864b3eed6c415e5ba1e4a8b8d28e61c8e3c8a9ad3c4723b0c67b1a43f66783cad8af7b36475cd0d42974ada3a5f23cf6e9bd058f79f06f742ef267feaa42a428e0233d262ad38e8cfb1cfefb34b3ccfc399ebecb7dad92f8d20b1e43c797f2b6f6678d854caa595bd903e9e3cfc9a9ea67f0f7a15d70fbcf22f93195261920b43ef8545eb5ad)
(pk 9 35 0x3c8439ed6acb26d66c3243903cdcf9adb5db26a1af99265b59e56afee92b5cfbc8b1dea5be6ba9964ccac888b33d8d1bba59eb6324de77bdf0d42cad7b47923df88e2ce72045c2ad20390f1a524071ec3bc80d6867d6eecde6a286a719427bb48e1a855a5df67a68ddce56e7ced02032de1b8f1e4ecc34a3d930599eb6824ae6c5b796b9aac996d01a184f5382ddf0f23efcd995372676bbe32ea91f9135c06b53b45eb117e47b480c6ee10d83ec3b931d98ca6da0f67a53011631ad635205ec467fbe3b30bb634b7d73653726d52dad88caed07ab554afcd2714034f0422db854c64190dd4c695bd9363a3d160d71c4650e16cb7bf56a7974b5c6663c7b3ccf6979ec618e939ca182c366da695fade2fcae7c4dade1c0b678aa2c2acf19bcf63fb108a8dc651d9b22e167d87a79343c2f9caac04e20e4d44b70b0ee21cadc1d539820436cf485f6cf05802573e35f0ee967b3e2a1e65a3d35ba7b7101a96a761d1663b0e55a6b53efd)))))
(br 36
(br 112
(pk 8 26 0x2acfd7712a96e867b56a67817ed75a9486f692ad5736bdd675d65510d13295abc9f6b9bab9af2f999f3fa477be51bd1df42cfcf467c797c24a1c58d5abad572eb5daf7ea8f2629a8ab57ac68634cfd7feb3d3ed7d7596e517b2884bfcbef9053db5dc4626db0c652f7ad467e8beef4f34f174fb1532a1a9ed710af99eaf07be5af4f82aa62e7cf985bf3908846dde0f51bf0a8cddefb2a94d45af69)
(br 160
(pk 8 30 0x1f655b7c99118dcaf2da0ad796422e90d834aa157f2983aa777b6c729d0c89c1659314de4438f2b717d3ec891e4e5689d3216f5a4629d39db3abf165871dab74d1aa98581e47938874eafc6529d3e9312679bca48987c8afc79271963e4e82c6a3056e39072923fb7f4f0ed390ba68b7350d85b6c4653c99734359b2c89d068f0119ad82a06f4972ab9377cf2ed538cc2251d5437d9ec657792e16ad94d08532a7b69)
(br 184
(pk 9 27 0x2a3fe79083cef1b10ce848854856f36fb43c158e5bd870187f35ff3e6b177dc99e407ed96f63cd268ff9fde02d6c5c63bfa11159eaa6396f304086e79d6dde02363573f3ffa191e437625c83db65bd873da680b869e21ef832a1ccbb36139eb42062c62ac794f3c8d956679e4ab4ebeca1de6679fffdfc6ae6dfa03d71b39e43c981e02ef09d370ed8bf45c67bec2253e5c1beaff24c6a032aa967b7273f7a1093857f40667e3c2ecb778fda7d6c035267d5b2d8058745884b6d70b8d83cbd0551d2de2dbe4360ffd491ac465057d3c4e93ad40f19a714ee6ff5fbf5d21726a0c87ced42ef8845b370b66450a9e796e447344913c8694fd2244d89083b66c43f6cf8bf195bdc26455656a420f29b57260acd86ab365b7d9560fb870e2156f858555a8423615e492b7f0e830cca4d966a61c930f26ec4cf24d1ded21ab5e4ca7eb885dbdf1ede415175bc3521fb3930cfb59ed1ad046f2b9b2da7b10e557389c2e1921222e5c2c88540a2c32fd69)
(br 92
(pk 0 0 0x0)
(br 94
(pk 6 21 0x2ce59c6ec74183d3e1ae790e6793e05aa1ad6e9e21e90d5ac925d2da7953acdb5ca632adee6c359aef85c79d9963aa956a69491)
(br 200
(pk 7 24 0x6782fb5df593248d49568f1958e9e342ead14e16e907b848e8488b65321d3a6a05df89dff558ab67ade3dc19471ccfd733c099f9f6df0ac5a6a3c56cd4065f05872051e150f67cf2a77db3eb53ebd)
(pk 9 36 0x21222e4b767d4e392daf37091d2878f71358649ae9336d2995b0a2b79e26eecdfef215e4dc4cf3959b64408b18cf034f0080688b8c6eade8d5244655fbb55aaa47694f3d1a8be4b8bb5e5b9ee488b729a114f932fd1d10fd85817635daa7ab51957ee34d2327182da849b5b5931633567d9eb702dc68baf2475df016b8c88cdaacb75beb36fe354e71ae4ddad777dac640b0f0acc908d4aaef9fcbecfb554c2e363190163a50e56f8bea729a0dfe9a49e44b767efcb36352d8a284ca690d54eab29e0d50adc2b16e9e8b9195b1b54d22d956b78218b5f94f9d5936df644b783c7e438b67662bca65f2155d06c77d96f2fc3ddef9066a4ed5d3b5c6a195632bbe496b9a4049345b3c4f06aff77d3c1e7929b1c4b38d458377e690912fc163f34a2be58eb545b10972990b70ae1c5f034f29f9e94fc894fb365538d172c75aa1734957c28f08dcf9ac279cd964790e548797ca204ad807f6b72a69cd72ddf65b62c2ab78540b9ed20a96ce92e49310c59aecf5f297f6cb23a6af5be0256d9eb733c55a42d878652b7db1e6b5a9f)))))))
(br 134
(pk 6 22 0xb73a5bc724db6cf2837f801ef2a94dac5b1826eb7638625f49b3dae4d7f0093a17b14fbd4e6b9b47d7a8f)
(br 260
(br 162
(pk 8 29 0x13e12efc9d4d195f2fef7053e348ea777dac7ab5b9e18a71921d4a5fab68429fb56777d3ea79088cadf529b887adf13e9ab227ecd852b58cec59f7f884425f9a115e955f29d67d6e3590b3e5c9b106722ef9b68871ca9c5cbfcad51aa25b85b8e70e2e5fe21c2ed88b7b361ab0e5b83ecb23677b4aacfa9832f5fb05b9a7aa17715b10b6b24dff29484b7a48d9b2cde7a4edfb3e7e064d7845669)
(br 112
(pk 7 26 0x6df5b8b60f95be2e47ec74eb628b528fbd8d3e5299f1b3d987635b12fc64748dc189f6c5d2cfe398715f92fde4ff63bed7e0e60d9ecf8c89d3cfbef8fb5fa1678b6279f75a10e38b185d9e21bfa22104f15bf77c58ca5135698d9481777cab6d30fe67dde89f5f943a98559fae14d7eef85ba285aef367d9f9e97ecf0f12e558728709e5bcb769)
(br 160
(pk 7 18 0xab6d5f90e1502219d0a96308713c15e15b5244d7c749d0123f6964e52c7659ef626b01151fb6f832b693bfe6ba74872dfb18b23b4e4be048e2a15e10ae3beeb442c7456f42ae1075b65bda59f)
(br 76
(br 122
(pk 7 18 0x798934dedc3beced5bb3d28a69ff9e63957d810a927c215214d74c5855f7c78f145010c922ce5961b0ab3cb645e16c365c872b796d9ee96df0746e45e2e5fc6bedfefe17eb6cf5b82a43c4fe0139190073c3ce915f933f3e6a74a9dc59f1561d8e8b69)
(pk 9 37 0x5b8f8d3fb88e5c5ed72975bed5c9178648ecd9123a67ceb6f96f0c7c3a75afa7a1221cdd9367cd421c559e040d68454d458c8e90e1502dbeef9b6c5877ca69e215bb3c21c3ce9f873a159321de6cf80b3f3d31c792ddb112c858e1b711fb0e6aa64e8870e5c98708454c5da4d56ccc6f4f3f9e4a6cf99402a7a743cd767a9d16c8bbe5b0b9b12dca1cc7645d2ad90e0f3f8e4db5dacf8b77e56a2cda1c38b7eb7d8eb5e7b19b7261701e133c5484d7ad8b610f7e6ba985b0f0af08cfa7e7a3df68b967d6d0082a42cfa788c27b6f99fefb3d21dda17eb70cb622c613ddf7490eed67c9b079178ddd3d0914916dfc385fb1c1e557159359b21daf4f9d04d6d06cb97085c5b71a0e34f21d0a6b1c722d94cfed701079b684f29f9e4e690d49a32359fe197f30e0690adf88d67fa256e19379c39fb0d75c5ba98573ecf05bcf7c7d8c1956dec45956910aa8d7910e21bc3ec619256f8b9162f22f34b223f63a2d26363356bafd0cd8d7e544ecfd88392e4b69b1a4d5b2988badb0edbe5b34b227660d8b61f31cd219e133c5484438709eb630e65e20aada60865870b955c54f7497efc8747))
(pk 9 39 0x796ef35a769ae5941ecf59f61caf6bd69a81e65ad4793dd6267d5ccfef9e74e2cd9aaf5ae45eeb7d3a8b7097a059176fd9dae34efbb4c68cc6b44cf9977b0c7953006b79306a1bc3b3ea738d0caa6d524dda8e239db5aada23938a1efc1cdb0ef20216d66d6e8b36d5396f16c50e665342df0b61e556b75be06b356c766de52613cad7d926d990c9d7195c267814351143a9b23589d2ad3b527df03ca6b69b1a3a6bcb7ca79386b521ab0ea967dd6f86aa649a3958df82df01d880471c39a917b931944e0f0b7cff1b1a4f0e33c0ade9dd745837c270ada22f63bf0aab6b70b6b8407adf4765231ae4ccf0aeb84f56e524748ebf252b6b8ddd99da76a1864d68d639dac9a059ee9ad357366d9f7c9a95ab699ea674a68870e171feb59f470048e171cba75ccf86c05c5f20db3d5efb0bb8484d4426511d9fdb4f36310d3efc4a53461e6f11ace59eaff637085c049d9192200e7b2ccf9706b723701a96a72de6787dba7b2a85d91717094cb391c47e2544b6919)))))
(br 112
(pk 6 16 0x73f3c7d3ae33cc64b724c42a78adf9faa653c2b7f911e71fbd23ef3cf42acf2105ab458c8ef7c7e95a50bec68cae9172cb3fbbecfacf291df2afd6938d)
(br 168
(pk 0 0 0x0)
(br 160
(pk 6 16 0x56950abf8e4a6ed05a7487d885b6fb5dd3d24d4f23eb40419d993bff51f1e56f5b043ce91d2714ef47ea8773af435ac4a6ed47d8ea1)
(br 92
(pk 0 0 0x0)
(br 184
(pk 8 28 0x1bb3e0306a9aa745beeb421eb16c57e474db31d421ad6cd76359f05a395a351b9725b2b79318710e5507d1f9c044d4982c6f4f16d0e81b3275bc9ab1cb64951017260f53c22555639e33ced0b59b70d3e74cf2daa7864a8a183c1602e145de8a6355cd943b2c3259f635b6ff0585cb5c920b07c326b4652b7b405e4d749816bd6ea2dc232b936bada96fab4b6b5c058d4ea2dc2122b368f2a8295ef96e9263294e48a895b0d7e2f49361ca6bf7905a38c8859e0277ebf7c8f16d1647bca5becf4db41e029d0c82ea4922cf479267956f8db29b3c4f526020b69)
(br 208
(br 72
(pk 8 30 0x1d6f9b8e5d29a736b9b132d7c39aea65b5e5fc687368ee17714d46790efb13d914599ef7d24566c5c82e75c1cbed439fc162e5d26bf3ed8b0e31be6174d78bc8a1d6d77eb4971508acec8a8b6fa194ddf2ab3c168e843f261502c2df53679fccf0f33f3ec88bfc9ae6c0d67a3b7a28710c783cfe2e48ec8acd9265b49c420f03f3e9e2a508a994ad478cc530b7c8575d9f0d7a4360d67f688f1c83caacf9e487bf)
(br 94
(pk 5 16 0x21679fd736b360323ac89c6a488caed54a9ed72da69)
(pk 9 36 0x6acf3fd69557e0b0af2676e7a265e40083424f61f5a42a71d683132a686fb008f23767b2cb225fd0e2c6e16df0c914c4f771416ad1e4f655517261e7f59bbd0f9b97356b23dc68cfbd53e446502df3554f4069e2982ddab699fbf0ab3da4fb23aa2ef8caed05b6f855a426c383e835ea1843a3d7aa6bf53d1c0bd8b1a11c2e6f48d2a8cc16c3a8a194c32524552c68c6e7a7f59b09eefb84535b479bf195da02a78b6ec4ecc25de59ea18eb548e54ec6a5be71a2c667bdf11f22d896d195da77e9fae0c6891195e53a1923c972b36a2862676f8b602bc966de77a76b585c8c92cf0636d9d61c79a797a05fc695b7366bab76f99f9f09e53357085c94c2d911e51e32ae6d66d5aa286c8b6656e3cf2632f3d09eb9b6eacd8caad76b93ef8ad8f7aa74a6468a65ca1a8a2dc22dae6d9119416a9e80a3a23cd45ca1b9354f5c2cf8caa2c8b5c16b699e2ad23ac168d3488759406b24048439b9772653771566cbe4959db953becadef3db6545ba8f2ab22474656bd499147acdab51c210b2aacda3c04d37f588374d44769ad51548a1e1a48d62830d86b7a530fe46a5de56d0123ac8bbe01a7879ad34b664367b53b6f87857931089e21328555a07d6c6a1b1994fb469bf4b7c4771a93)))
(pk 0 0 0x0))))))))))))))
(br 112
(pk 8 30 0x19e29c31ff34bf6cd2b84e64f9fc450ca5761d9f3d79ccfedb755abb3b17e0ccfbecfe266cc794a7f5df130e8fbd23f96030fea6bf7d8799ff2c72a1b05d23956cb7416d7fb0db6c5c8ddd2dca96a777954fe0f8e41ef6157cf4787d126a5e5551a3ef5057397cc77f437fbbc1ba2531fc0d96e92caff639c8c6a886dc98e2bbe1bdce86bd18ca64fd2a11b28f712a1705ccc2b0674d3ea20b0a87855642406970aee54ee963845de390d83e556bcf7e636c25872dd1eff2b7e0a5597f6158df2feaebac092bba5d0ba98097f2af61dc31ec2bf78e7dd2c530a8507d34cc6cbd84d1ef552c66fbf903bcf91c260b5db85ea0fbfdfafef3970a826a612cb63ee5443f950f01ba54ee708bbc72556bda4cf81)
(br 122
(pk 9 32 0x2a1502a8e6b8e0fa3e9a0f0a890aed9b6061af4bfdb2fe1586a70583a1b08bbc1a390b32f5db6f3ce0db116d6510ef5739fc519a0c8a3b79fe6b2c06e26c43de6b2af5061a044dbb0f6e2f5920c3535b61aaf8321e048e9b4ab29141d0586c9973a8cd73505eb512c379e70e6c5e65b3912f7af24e990edbdce7f0d81ae6529d936ec39b3606b63655bcf307b8b6f8f147e7164d0d5ae8316d161aff0ca3d7aa97e85f529abfde40f4773c7c51b640a69294a29434f20b3519bcd528f7145b9d6512047ead7393f8ce9c1236d3476bb2eb63c98d5f362aff092f8c51f0991e95070cef034e5b63b0d8b6dd7385ca55eeca2dc7a6b6512b616394229ce7ec2a639142af6a5a883d34132ed97f47bfdd2a773bec721177835a438852a2da3ea512efed88b625ba5b67311e384de6037fa1a9c161b738e422ef06bec1dcf866db1fffc3317ffc9eeed07cc57cac918b2ce67f0f77845b21a84a5ddecb6da0d87e904996ef7f0a39b1eae07e7c267fc76f979b0e8f45a8d060f82845cec767db6d92efd86d5b21cf)
(br 162
(pk 9 33 0x1347da18f9b8bf22a17db72dbc723b71bb10887a5b952d4e258ed96e2394bd7c1ba17f00d4dce46bfc1e20cf5c38ffe641f482fb1bf1fcec125c8bf653a6961bced3bfa5872dde71f106c38d92df4df88774c378ee886baa164d4fe1b2b1cd6e8afed61d650d36f867a8e4d9355301a6e174ae510793660cd0f2b36bbef52d1cb67aec6cb1d84ba4b79449e89618c8dd8a9e3e2ca6824ed4ef9832cda3eef22f2c83d7e13c2e79c384727c9b4b77adc2f4f2c9bb4f29917e8e4d8b918d87724250cb76a85ba59320d9706c1e46114a6d894f6c6426a0dbb76b6f89b06f221c9ab709636cb26bd57e833b61c768b196e350833560b92cb22d3c5fd3fd5874f987dbf912ce57bb4762e32177b45bf4fbe0685cf2e961c6eef6c45c982236580f60accbe943b5af2bd7afd50ed89b7cc60e80652a34d6650c125caf464379afa77991d4cf329f79eb1f07232fe47d6446e7ff0a61a469fc4d27d4a1adbc72bdc39f591ffd3508ea618f2645ed26d2d4ee7778511c134aff3fa9c14352e9cbd86e0f216c8ec1a0a5bf1ad8aa16cd5870bb22e27b16f1b8b7d252e5ed89ff1f559a59f)
(br 102
(br 208
(pk 7 34 0x1fc3fa967239235f5ff6c53534f5b67246945ec241459531ee8d4e978ec0ae63de5a5c08179c9a95e2cdbe3ee237ad93618da29950ae7cffcf3bd873d88bb7a3e3b399879a7f67955c4543cef7fb927fadc0fdb5da8d16e770b2cddcf8e42ee3d20a6557c857627798e41f01a5)
(pk 9 25 0x2a422ac2b358e1e5b807fc996d9ec9b1b962f3c6b0e31a8dce42552ace58e55fad789c855b0914cc60215f323de506215523c3c721baaf882bcd0d4e037f8dca3cb09ada96fb08954bbe2c703ce9f1799d3490df2c0fb1de68e30484e5ec371da8dfe034d711e50868de658a83cab177c4f297863558de3c68abe9adc07d22f80e7821bb7c6b6c76e11720b949c58b78331ecda9e78d644d88119645c70875d810c7c223972c88de5d87803346e2e5df67a67f4d166790e3852fa6e15d90b6cd59167a638111dd39a238b86b17b332f1ece9bc6a9eefb65aed888755932fe39d0b2c1acd73bfde6d889d1605035b2ac1e3fe78cf0fc3c7c14c3d4fb6ef0552c067f6e9ed4f1b8e5fee27f9fe4395cf8f6053911e722e2ac09cc1b56f45cd157d20c6fe18e5e03c761c5596f0f25e50e55edf0b7fa1c8b37e2151feb63f88ba6e977bec1a21c4e2ace49971bb0563d58c2df47ca1d2f3fa4f24d1c53cf8ff9e4a3fc8a859ee21a316e2361e0c8d108dcb7b89cd2f52c1f7df3bcc7209536b8ed9f01176a67f2a0fa5))
(br 182
(br 160
(pk 9 32 0xff2a120fa6491455fc65304241f3c94c8fcee9b883dd2d79edaaa72cb6c36112a835de391a89c0f5f6c82fe77ea3096bcd52728717ccc142ce049c345f7f4bc7f8722e0f1da8c2409e64e79c189fa5906f6d5a20329f0de53c5c0a8c9945e3fa69de72078681e656ca5ff367f89c8bd14136ca960d139ed2f0ca2702fd3138cd126aea5dabb79444ba7dba1b0c43517c8289d4b13f4f024c9179175c5f8b8e9adc9cd8c311c7c25e17a21204392f9149cf6a76a98c3182dc7c9f06c08ca390d23e4c83ef252d6f06cd79baa6c84bd82706bf35041bff7a8df8d5ae129752daf726d905434bd1c4705c9b0de95d4f74cf5a7dc90124dfcd8c992fec10b64e779262da68e41bea7a9065b3188316b466de4529706021bb043bff1c8bfe4d1d1115ae990d44ddf83544bfa591d13e1c9afb78c5e4507c02fe3126f0b5a7b6407d1016ca5707db109ee4d06631149c64a318cb76df2291c4721e5e2684df8e54fb6a629a695ad80257ec3f95c71edd27275b638a8e5080ac739936834bc46f57d9529a648532bfea7265d297078441a5573b6c4eef69)
(br 184
(pk 7 27 0x39d561ba983534320f28c1aafbf81b346e16af22b7e8c1be705a8107c17a23a4e2eca2d4bdbdc9914d9866c88ae607ede8603e679bd81ea61aba42b2eb62ac44353638e8446126021951a0dfc7f9a424da93dbeca8cb7f1551ff86e932a837b32c8d4b783e0246a6a9dd2992ff47a5ca62308834aaef7383cab69)
(br 208
(pk 8 36 0x210871b17c04dc5b35be5f4aed8872b22300c1b92d8d2f73bbfcc7659f2c4b6d8485902a66c69e6c29ea7b4191ad8e8c020a533e357e25b921b12b6d466996059a51e9bf8fe0f79f599046f53900ede77c1a8daabb31b79ec3d145f8054ce446e712b628f4ae4689db184f96258dd2f4372477fe1bf11de1e0d86b9c767f2dc15c7a5175b0e7edb928d34fe543f8ccbd4abccb2cb07bfdd2d55f9b7a983e1106b9caaef2da3969)
(br 76
(pk 9 26 0x1b3d8e52e0265b9cc172706dbc8d2fa9bc8bca30a8f73896cb4bc0b92731ba18ec375b3cc3db91ded9539eccb5f23b2df13828aaf2ab14b057f1b953888f4272a5bcdb97488b0632b6f56c54d93f9cfd22aa95595b6b9fdcc731556db7362c2adceaa3b0d9143bf1d561e5f31dce4683c8ae124d2f370682aaadc99e54f7f9fd66dc22745f4e5f94d0cf67f057f8d6b624d1c993a508ab021b809565442bf2ae2c232de07ec4e63b519178ab2d8ddc23a556b714eab8b068d9bf0bd6c6de1e4e29a380932650846c8d2acab1e2adf28b6d86d460252ffca5f15107a9c55f48e93f8c4b691475aad1653157468f55156c1156a47f156f235098094dae49a3c6f3d83459c3e02069a9eb1bc15175b1d93254a13921c52ca83d4efb29b541a551cb9dde5bc8bcb6a3cab69)
(pk 8 30 0xab1509d0839421ad70348f5b7e91b2d2f725b6e122b9d0de6a30d9561a878ab29d08ae395b2a939178426a9a8f079178cc9b9b90de9dcd9116e8f07914ab4c9638aede6d914e7c453c092df558ab8eb91e2a158b0d83ff4532ada4f32ac55ff8ab7f38fe8f6aa8b1a809967f2a1553e388faf14c347f7107d09e607bd83516459397eab2a909c90fd3009c508a9a4ab7e8501cc583e96ab3cd8e544ed50e6b67f8c7de050d250a9ce45ffaac2af2db906b1d7e7b23a88ec84e4558d8ab12f55f4c3dde3bc1bd3adf48138f2845555b93128f6d2fd6e4546f1a4075c8774a2d352df18c7b170a86a423d956c90e9a12ade0693884569cbe8b2a8e51ddebfa9)))))
(br 232
(br 208
(pk 7 24 0x59a56596e2a1b14d080dc206ea68fc4562422a5565a980d8707ffb3ca51ab8b6ff48c3950af09657e97a9c1a11739552eef07da456952b83e110695485b6e72de0319436cf74b2dc34601e8f0651afd58a9ea60a9714ffdb652addc5c2695b42b1656dfedb156de0f865a338e59563c2a8f07a5c263308834aa1b07cb683aef67b6f3e3901)
(br 54
(pk 6 20 0xa56c68b74b3cad879ec22a703fbdf667e391f7e1b67b1d9f538274a0faaee4d4b08a385cf7da0207f1348e4e2ef74a9d460f3daac99)
(br 92
(pk 9 25 0xa95dc94b531fe5e6348e8443268e23df80c723cd49d310cb7e9e679b92ad26baa4d22e63b64a7bfab6e909c5b8f80c45bf06ea48f8b855a5cc2a1e6bba6a934ee8428e3945aa414d2cfef1b79eaa28ca9c54c06e774b1d4e1b08bbc720f9543bcfcf82b9f61d2f778e437aa55b074c102298e485c4e9813c9c7ed8e5507b3d9f34c78e9c78b68bb6faa42acf56de442cf59c9c42d9fb1b79eaa47e961534afdda2c68f0d844aaad8ab9e63a14725bf4f350560c4e025b88f956967c2ab78abd20e86df68f1c856fcdbcf08bbc7f7795508578ba4b695ecb77ee42e0313a3c1e130db5e971cafc84ab6752c171ab62c396476a36d96ecb01bfd653c808e78f6c4262d9c848a28f83a37ba42b8b3eb60899e8e05ef10b8b5e3c0ae98bf7e33d7c279a9df6499e4e71d7c74ef17d0d5c2bb935e1f17e6ad777b7215f9e90ad2ccf550a8aa86ce15170a813a5dea58e48f027971ad9afcfecca87)
(br 42
(pk 7 27 0x29622dfa1d288ec7c2e52cd41f3d8294e1ae925fc98371e22eca2d9e8e67e380cdb69711c9567f8e5568f8b63b5ba95ab91d99f3766d4613db7c244e92fec616f625bdae7788ea72f2fe3c3781f9e67f099ed238aa1d9f)
(br 166
(pk 6 20 0xc77db1caa383c0614ca9b855a437ba471299651f2afe155fbec3783e3b19abc3611069554e0ebbc72cf)
(br 157
(pk 5 16 0x55aad439ed870db6cf26083dae5bc997a8ed468b21)
(br 250
(pk 8 37 0x60d1f29e1bb638fbd4a62e4ab108d846453f8cc992acff8316db63be22ac3e55054855b8fb84990a9dbd42b7e2e694056e4794da469cf0696cbecd5b219309638d21788d35215f31a65ddf2a8ab9e178f0dcd37e38e3bbefe54a3aa7a3964473edfe3e1271eb780c4e15679ed4e1e29e2c6bfd8c378b933e3c8f8d80c4eb71c5012ac9f265e42dc2e71fb5d2e134edf0857e6e63950cc083eb519e357134a3e8f31dad9dae99c71d2a0b79e1cd95a90ff351bd46ed31aa7037956798dc743255779ba6f216d8fb7c6793ade678af091e58d4f7268e4ceb8845bafc635e4245c21921930b966f1d2de2553d1cbfad474b9374c379e58ed3cb8aa9eb5726daad44a5bd2b83d8eb36171e4b6d750e0de9eb362db5c9c534c958d4855a404abb9b)
(pk 9 28 0x12e71559c5092f115fe2f8dc2afea6db7486eb2b7078571cdbf9e7694ead83bb1b0e50e5bc2a42150f6d86e5e2fe94edb131f3ca55bbca384bfadf22adf84732de2c6c7c59ed20a8368564c760f370ab495455cf8f1dab747b1c2ecf1c5d215c733da4d4158f634b3a98d297eebbc5b93a9c1a956793e278de3f86f0dacedd61d55b221bfa9063a55a59e8e6da76d18d3c25bc99164b634b3c229a4b20fb3d4f472b7c5b1d932e93717214393e8efe10a98d956b701250a8b7435a81e8b23a6da5ca88fd207f79b6ab519b3c5b94f47ec9b6ab51980db14215692ae3e2116f2f078b396ee99e4be7b0b98e9aa871cd84da4c97b4b8b6225139589cdb8aae25d99138d52df31ab706ad31621e4fb4e2f45909630b19a764c3a2efc47d08aa5e2531b4f23a33da41a5631fa93b45b05e5f64d1c0ab3d5b07c4e5bd1c69a9b36bf6c4db55ab6316c4f10a64378095773603b532a7974a884cf60fa3e5953b5e6e76ca5d6cd91bf7b1c1a3fe799eaa8e03d7))))))))
(br 214
(pk 6 15 0x56dd320f8955b256de404063974872d23c8b78e67d48adf0f0559fd345b5e0aada3ea923e05aa55d70b699)
(br 92
(pk 9 28 0x1083c427247fa516b4f4371ceb839e9edf0ae38148472d95fadcc7330f26eadba5ae0f7d8088d8e362a90e788bea4adf216d9b6ff5b9c366ccfd8c2a063e22f78d09e0b7498de287e996c994bd1616de443f656c2db3472e96383c2fd316c279328b23b7e3fc85b66dcd8f80353b11e45c994bfb454c7dc97099ffe8b4bc72426a3c6edf7d0e15beb69e442ff3507c790253d6f2c9a98b6df88ff6b3c6eee287169eef95b532deb736f84d8f6f9d3979326306a2a4221ff8fb6f81badc734f23ad8d16b78f1b2f477f3a7c42a31cadfbe871b9e347661300ff8543c06e90d8bf2aa6fb4783ad508954722ae7bbd4f9f0bf2ab71c845de556784f76b5cb780fcf8f19f1fc2d7ba42e3c6cbda469658126e841e390ae7c5f0790e787260aa1c6a31710adfaf85db2ef85b3a7aed8c2ebf1a5aeb720e5ee28e5fa3f16154bc431f3191fcf8d2990deed7f2fd0dc4cf15691c86c8fe7ccf0f63f48aa31dfd085dc4075e389531d0a88846c721274fbc8d07839431e1547da478dcfd9cff0d7a48fa2fcced0acb3cd1f0311e8be99c97fc59f5bd99)
(pk 9 30 0x1563e7ca6547bc772437b485074463765bcdaaa5bec1ae907dce0f0da5c7487b93354f6f9b5fbf8ad6caa13fb79e678a75bef1b7c6afe5342211114c8f4229f6b5c1e55644d2cfb3ce486bf6da5c1f14c2b64367b1ab5cbfef2b10f0e5e429ea6b75bc391bcff2a09eed426be38543ad0f09dab69a59fa53ec2a536df0aadd07c41d0d2bf2aff7f0aabdaa1529855351e321bc1d6df6bcf683a586c2a1e0cf98c7db9708835d255779de97cf0692aa6233f86c1e557483a5bd9fd326bfc3616f1dea0f7496f4bc2255075dedba5024ab1c1e1106a965507446f34bc7d4e3914abebf1db1d08b705b5f1354ce4c12fdb295d1f3ded8a6a2d93b20d2611d2dbe7234a5147c62d71d82b641bd21aade1ae5b9c9a531b14a370c355fcbc9bc4a27f068e44b0f06c9a1f1e714503f6f97e398b1567d6f63)))))))))))))))),
(br 166
(pk 9 32 0x23d4aa89568eddf0bbb7d20f808a6f57daae6e0c426a4be1e1543f5e56ea8fd39896d51d8dc4a5c1f5903dfc0f65b6fbce91f9550dd73c32d7f3c45baa50f41a7b52db901bfdc4056388d4a02a63da8d276dc20701078dc26f35fbf55752db97b317d4c7a3dba875ad6d9d8a67e28dc63b45a52370780a64c793e57b22f664511bf5527529fd9fa15e3848cc1e737b36daae3694d0c76b201fff298f50c6d3aec81433093dacbb61d8f4a6136cbf8077476d7efe14272e5d6db1fcec1e8621a2c8f47fb2fc2b6ca9371320e5ffe815f634fe8af7203b04072cb6c3c7a2490fed4b12b72015f9a68f7c8da076d8dd7d52a62cbf6253fc2549ea929e023b1fd97edf21994911aba137d1b75ed5af663dbfa969726f999ab53c7e26d8044bcd0d4f77d7afb15807673c3071c3b94bd98dadd1fb2cb206554e39)
(br 96
(br 122
(pk 8 33 0x3aa17c8ec542a3fa1108873d45ac97a85dde451dbfd2ecf748dc6c42e63379509bd617658354ecf458f49fc733f0e430906b3c099e2be66787654bbc70af193618354ed20d8af08fecf11deb1285c0466ef06b3c842596a7c7071965485c2024f85c6e061987f2ad2ef0906aed0894bad9054aed78eb4585c9f7a84a5cd6ef1987a033f91486571de621e910f198e6ee101e21faed9e4221c7390878be443daa28f9b615377f10819574347ba9ba53ab6849f22bbc3d711b14e3604ed516e80c0e721563b486fc27e8ae7a98cf9700d9609018dbcc766b25dfdd2b3b5e53679df3909872f75b779258e4b96731fbe316c49b7faf7594c50901925ed5b435129b3ca81acf1ff8c53390cf8bbcea696393fdad3)
(br 182
(br 134
(pk 8 34 0x22bcbee023cbf9de1e7f9db8596f91cd89c5b4329d3e63413fc34e5789c27794597cadf155fc02c513c277c84cc51b95e127ffb1f73fa4f56a362f3c89f7e3f99432d3adb43248ee9caf13fd2b24241e475c27f0551556e8de07b2e5c5cd87b4e6379e3a741f01592dd2e8dd35571635d631895964f94e378f3f61316cc6827f5e9caf592124918cadf13c8e9de65516c9d214ef7f434bbd80989e62a237016ca18ec24f663415278cd5a8ca7f23ae3471a249c6b2d2e12f37ac4e0576d5531a4fb56328c62e3d95)
(pk 9 37 0xfda632bf44ebf0f7c4f2d739cd7997c0a25b91efe4c77e34a6f9b1181ee3a894d1f86332a153b2bdb218e54769924686475bfcf6fe6e7e8571d063f47a64bd6231d633434d0f5b9cb2687ba54e0d2abbd169d010d8e4ef22d065fcd6598a12867ffd3f764ef332cfb616fef4353093efd1662fe86f56a9484f139a63293e7247c1e1a793d8c699ee7a835f2d793ee927799deffbaf6d0c77b88aaf17c26d78e6ce068903cccbfcb17ff4bf3f00850361b6c86f679ec9e6bb4e14cdcec8b0cda6860d07808ef8d6c1ed4e27c73a8655b1b22924beef7d84e29111e3c7b56732286dfecbe23d9e4634a462dd27c76170d89d966e1d86c26452f8c631514b8687b371e9c7a41fbffece42bc343d4d2fa986ae9be694f8e75365de8fb6c4b519f88e373b25eca0db1f2c0dd3a486e26a21bb8a6fac757149ef565bbcba86a2454d532b7062286c7efe151e9c7a44bd38c4ba53c9e724d356c51ca184feefd080171c8bc4591e9579a883dec2ac70f5fcfbcb1d61513057edb95302891983eca87b2bc71c2ac77b329bfc7efe8e6ac3c2af29484b723ac66d30ab6e5c2aaf74a9c2e8b010d8e5de0d69))
(br 92
(pk 8 29 0x3f1574a763eb3686c73c94c27932efb5c7fed0d37edb0f41f9e678abbe7974a1ba857ed1e63a102ab7b937277cef12b6e9513fb1de686f91db8a740c67ce82a69b68b1b5c5b2defb87ae2c761c9d8f392fd9f16108adf83dcf3b45dc9bcd065fd9b3cbbe15432fb9377dd2add12984277f63ef7e7cca4f2ef83e9dae1fcaab7b91c50c791e720e1b92e858e3974b8a2de6719d49eefb5cf2490f4661247cff9edcbec6c55f3cff2bc23f8a79ee21b550f3534eb9901f784db29a331fc28481)
(br 82
(pk 8 26 0x12efe565e0f77bb47fcf037189148738d2e2bfa11feb60863ff733f624f96f14f226991f63e1c4f0fe0fae1bab71e25e3fc2015fca9b79ed20a90d0e59967e15699965664b8a1b87848bbefa1c2963818b2cf391ec3742191d87a23108a5f43ba4722b325c577d9e3631db6dcb6f4d2a2e6d08f627835c7be4fe3713dae542e0e0303d3fbbc1a5566ffbf7ce4f1c7b2a1716c1d7365b9714a669b221521c36039be34e8c7dda7fdd221391f25762bf0a7885fd39ed0d0a5dde9a1ba5e10ea71badb5cd20dd08a47f1e8acc9715df1cb8b859eea07b43c4077f6c429e65b6d58b1ab659018dc36e110f163d81a3921158f0d32acf0a76210f1399c723a639d66b79b62cf21d6fb42bb910b3dafde23d0939160feb6e3da49bf0ab8b488f01afeb66b34bbdf6cf3a5ded74391e3)
(br 72
(pk 9 35 0x43b8982231d94c0b7459c871b15218f61daee94d30e8f1a602278524f89cb710e03e645b59314e29c349d0d7e233990ecf9d00a29275fa9c1f7fa68a90887bdae1924fa6451c7982733f80c7623151a79ec7748b6c3a6932b27df389fcfb2acf38cefdc4d2bb910aa99f1619f7e0302376e5d2c723aa761c5b38fdd35f65545ac9b3796303d9e9d3f9095b39008b1d388bdc981ac984e9900eba6b997df226e5de2e4b36aa2c6fb8cf2c7910aab6392decb16cb70ab3d5b59cb711be47e131cd80fdd8e5909e6f80d1632b4c21f930569c2aadc32499f8e2745df8278992a422c602f20fc5243870aaa2fb4e96e9bf66d0cadf31afbb931726980b23cc8d3153ed09c4fd169d8f0a8375f8c1506eb60f24b93bf59c370abf88767955f603f7932c75387ab27df087036ba2c865e055635388d2eb38c98adb12d067f023b23a7987a8a1b8a6beee91f806d31a7c63f839df7e77e799f577321e99eaa63a9c1a85b9ed33c0fc210e709fca99e049969)
(br 98
(pk 5 17 0x10d08af1a741a5510e0f29b853e678131a8fb72ad5df)
(pk 9 26 0xa8972ad918bb4041bdf1df7f53d6df61f9c9c4c6551573c00f10bbed8e14a5ed88968f77c7eff0f554559e7f5587e8627389d43d3faaa129c4fc210c780c657265ba5e3fbc80b8bbe1ba8c7636e9d1f750087829fdc6b62d93221479eb9e3709c35df036b677d7f0f8c2a79289b86e1ef677e2c275f83d161ef1d9e3294c72055631954e6a2dde30aa855b2702c33d8847a2640c3b391fc6cb2139e4b2390d9fcdc43c477cf6451d88d5b18975c9f186dd431644b1a2cab07f48cf434c895f6a7458b966f47c041a791069f8f3db2271b3a23eabe101d2e678a9eb438e5797e923dfd893910c59e8ec8ef98091f4b9d4e967ce99e8eaac0278e3b249d47203349f23b1e3daac4a58c972ad5b219789d55ab6976e4497193e5542ba1564218e3c9d2fa24bafe18849f1556cd2210d6e40e03ba1b8a9473ceffb1b98f691c957dffb82a56c63bf4e89e018ab8c78924ff2647ee6c13f8d16287328cfbf4c86443ad3eaa4e2301558a79a3b47c0155afd1f4d09e58cb551dafd4c5b29da400aaf1cea8f8ec263f6d8e5ec55a8703a75d2dc83427c06635b2652e2ea5cabc97e5587fc7068132cab693a98d2640e71b2fe646f)))))))
(br 76
(br 160
(pk 8 35 0x452ac72ad797dba1935964a6d9fb13bb57e8e153185689042b2e1508e558efefb76b66b47f956c94e68572d0daa15a76d86c72e9079541aef479c47e393990476436a8fdcca3847535fed9fcbfcb2fc6c86bf0eaa60ffb9fe9c8f29ec45f9ff18a72f21b9914e9c090c1aa5a9daa47b6d4e524d1c83e43a728827dfa987306539f81b1e0761a0448b8845bf1b0e287589fdea59ec2e9c82deda984efe9a228da5f56ecdb068fd06a59d4be7b77a5cbad923bbe6c84fcd76cb71adad9915d9b2a2d7158ccaa593597c92579752f1e27069f7de1954c715de394c1a27862089cc6ada1)
(br 168
(pk 9 25 0x56dd2d787eeac71c87ec742644b6bf3fc7c5d6cf2609557e644b6c71511f3c42adadd66c7201ce854e2314215bf4c87e69b3c556d0104c8196ecb157b1ef8b22ab1c556cf4e9de848eadbf9c454c89c909559e21c70af4ca4870aec4cf15686590ab67fc7277e5873f231d35574e157ffc4cfe906d3cfb5118a10a8b910e1225b95be687209a443de645143f75471b6cb3f952ada600871ff2722a100cfee2db64472aba79a4c67ca9655349a602ba34d66d9116d169d22c08034171ed0b9e5b1ad8858ecf012ad3b1e152acffe21fd56cfef33cab5785437c7f970af488c2a77aad74662ae18395580c549c55c783406fd13ab8ba6b6d71bf990343b1f925fc15698f4aa3fa2a74d6c71cbbcad98eff9e678279569046555b2e9a42e7950e15270a8133c43cf3f36269d6dc7b4cf8f0687274c87eff8f3b5d431e531e187e8251c8ab687ee01afc7e77e1b54558e453d45880a3cb2d53fdff3c3dfd8effbd5538c694b5e0d23ddf8e63f493aaa4783e9d393ecaa60a2ab684523d4af2e9673d9626bface863b06fb64ba230a48e56fb22372a1fda6068f1ff888e3df786cc78f3c8c6454238a115d7012b)
(br 174
(pk 9 33 0x150a9a7b27ae384c7e86cb6e4be173c95ed31ba96f6d7a88540c9afb01eda9d3a8f1c71cf9cb55a5c55b8f78ab14f2ce529078573c360dce3bef34aafc29362711b5e1709b65eb698d977ca936648547ad50191a6e34ccc2b4b2bca6197dbbc9a52c1fef55a7477aace41bf784cab6a8edb2fbcf0571d9e1ea70dbf8345fa9b6548a5ce66b12c82fb92f9ae64a32352e26cf9ba74b9a63776d885fa77f1fc1ba7ad29c8c7a8a4f633726dbcd379b56a2977526e586e7e06eb62c159e0988c324da916c4ba1752dca4589c82a45f7efa52bb0c57ead03446ad4d73129ecba3aec89e9de4deed6d81befe3fa71b6a6ed3f97d4b1d76475bdc363f3d975ab7fc9e3be7f8b973907f4f10efb80b163781ea73a4d046efcd53bfafd5a6b459d47e4b9bb659eff659d826f9b8dd9cbe77e1cd67f6bc1476d951f1107da1cc597dfe5d22f7a8939a376acea93c2b3276d2b7c93126035261be699cd0f9905366c759be94d3c4ee45b14d59b3d94d0cd37a8ddab13c757323b4e83c46db59dab29a6c78c153c46d5864ea0f86ca637a4429bbce6b4ad14fe65de530dcd9781d6ccf2b)
(br 112
(pk 8 46 0x1565915c432f351b65b91d8fca67314cddb6542a5b7ad7b85574af4321fd85daf698ccc7ff269fc7a0ccad2c2b4ee92a86c47430982b5cba6874b97d570cbec3622a9a14edd821c719a9dae57b74badca96557994eec633935831d0afc43c4e34aa536e9a68ead5ab6b9e4db5b952d3b767f98e3cc70dd1108973d0c72aa5ba5af4e8cd45f6551c86d1f767bf9109ffbc18d08184dc7bb6b87b3d87)
(br 122
(pk 7 27 0x1fca61a78e554b0f5fc2bfe25cab949b119776c2a7e5f0ad3b2c7f331fd4daad906bbd1e2987a855bbb3945356d0b3d34caf7cbbd4b4bba59e365167a2c84e43950a8bccaf4d2f9743d52cd2f90d9a776cffb61dda03)
(br 154
(pk 7 30 0x15cb07a157f0c8f0954df0a5af2f9d54c1e29e580f885dbf80daf6d85c76a823a55f686d92aefa6fb221a655fdabc42b2f76a38568855d4af0183d4b7b0494c913b2dfd7e3adcc98a864684ca865fe7501b547f2ee9539541a8f1cbbc1fe5e786cab)
(br 78
(pk 0 0 0x0)
(br 182
(pk 9 39 0x15db104dc22965fedcbe4654985418942a1efb7f0f5ecc1a655fc4b0b8978a64bd634f6c2b4b0a9988ca6d7b671c6dbf95e0f3d9d8472b0d4ee96a9541aef4e8e4368f166c0d6aa352f4b8791e7e6a9d6230e47f961ced9963f7f3562c0d6ac303f8ba43905f0fa71fa96d979a890516393774b2dc4ff7e3f9d81c9f9fc9d7e863fafd162309a6c87d23f9d63ffa8ec86a73a0dba5b61d4e6361a0f3fceca65d1cb4eb65389ccb716cbd5ae5797e7e7f4719a88a97d3a5d14eb68653bd97fd23886f94a62725c7f7e7f24975d22b8e31cece6db7484f72cea457a8694e1ff139925d26da1e9fcba9d551afc4bef509b564104fcb3f906c73f8e7fce232713f8cdb2cb2feaa74ba79fb2fcf6adf7a101c98d3924b2376e44b70a962545a68a8ca538f71daf3fa197df6578fc14638e43ffca65394fbcfb77ed9d2399d0399a72335be5d12cb78f43b5ef95529b543db67fcb0dc7fef7c8c9fe315fc7b4b87873963dce847d3c43fb898e3da5b6d961c878734e53cb8a9279c41ed53d8c535ffbcc63fbbf64d907af71eab)
(pk 7 20 0xcf2adc463389ec0d2ee9ef228c50d7e1b63a110885aedd4352e52558c63799ff238aacf67f0f34c14fed34dfd0f22d894cadf1b86c835b0e451f12b68652170fdec421f3a9559e55b663c7f0a30f3b5ef54edbf298eeb6c7018aaef299df8e56efd08aac767f28cf1b07b1c9213da629156cb2c94db2cf1c43eb66a869d292711394d099e2b67e85fcf90781f5b87f7)))))))))
(br 56
(br 131
(br 168
(pk 7 23 0xa2733164d9323b56b55c51f314f20527e4a67f48393f936db5681031fe729a4c8cdaacf56c1a9643710ba2efce91cd38ea068625732e518c2e4db554f913bf66d06518f12cf2fb84f56932592cfc434069ffbef326c5a7431037497a0a725d02bd91edb051f975af4e97c630d9ed3)
(br 174
(pk 8 25 0x3903c7e069c9ed960bdf29ef91da7316fe3fcea3e1d57c297fb6c6e396bd961b478ebb2bd08cfbbfbd7bcd9ad1f974f74e0529d0cb67d57a8b4d3a83d7e7b056788e194e869d4592fbc357c66698c67b0552c9b12c7edb56975b2a2ff035de60acea59ec27336ca88d84ad782a8bd52923efe7584f2e4d0e68c9b4b9cdfe8f86c8c8797764d7a8fc66234539a0a3f3aaedaf7f7fb659ecb3b08b7aa5c357ea5bbcc53da8cdd066b079b6bed7b6414fe3be2274534d0f65bbc14341f14c293728b5b6dfe478c108e9e1b77868b13bf74e4ebc750ae508d9108e3d37b45fa72bc0fae8169651db3d8a7869751e0ad314eb4e46be234c305b745ba4d8286906a7ef0c6f4af3d8ee28a43e59c872687ab49d1b7f03)
(pk 9 27 0xf7303e4f371f97dfe8b798dd0f391379edb60a1c8ff2ca2cb7f1ee187fc4394d9729fa442336c94cf20f1d8febe393a69efc7f0ec34dd10f18659c4f0a77e75853272eb650c36f3a7066fe97459747e73ed0c6f40ddf9ff2ca7390369659c29ba3f799ac72a223d510bdce81a337869cc8d0f0361c1b134b3dd8697c58de606878fd8735f101f35fdd2390140dccdbfb8d5e581bc4877601bf8b1bee8f10e13dd44a7b458c278c6bf3a8b161c43beead3acb39cca63905e53c85107ce85a9454c6e8b35869e4c57fb3ceae93b0e5eda65393aa21bc0dea4e81ecb5d86bf82fb6972eb65dea5ab44d7fbf10bd814fc9a7b5697d7e3f867782f490cf64ea1afdde7ba73c94e06371f77c389dd9c6eef06ee3f7efb2c7229bbe9cf67a9fc72a7ad1fc7f164e83ca649c307)))
(br 121
(pk 6 27 0xc718ca603426b199d4a236638c71f29c9c4271819ac37de21578fb427213cba9621e96e5e621861ebe4d3348083cfecf)
(br 111
(pk 8 28 0x5583755f1bcc35ee5bd6e422d905558b6a59deb28fc706eab7f1570c3faae885f559c7ffa455cb4e9a4d36d81c388569b8dae125c4c4e55d6ea3e4d8acf215fd97c698c5a5ae3d0563d305574b9a4bedb030ad9a558adc576a3229e42b5dfcb3d1219fd1e05694b80dea752f9621a71f2c1e935ff641e9187f31dc951c42e9bbaebad06737ff1052f83b64af3ffd85cf598ce303749fe036e97e89c70d08ff3f018da9fbb7aefbb44b4eff1578ed72e855aacb8ab57a88aafe63f78aa063710e149a436db47c040e2b7d87885f6977198a5f61c3d74b8a9c18d0f2b2c22dca96557cbbde60f34c04d20339)
(br 101
(pk 6 20 0xcf0512d4ec8ab5346974e594ddec72ac84569d1c6ab74b3c84e49ad25527b2cb2334b896114eb1c725561ddee93950f115e778e5b6ab2153851bd69afcab212afe511b)
(pk 9 38 0x7271bb5ae035da0d17de0f5eaac7f92e53c45b686033fbbe9c5b5f051be59a40e4b816687a77fed0ca82afe1ea889233512e9363701a9afd0daaa70b844725596363954659a57c5492d52a9750c56370f58f9ec387fa71bbd61965a74be532bcba2ff9492ed02a995e332f8398e5422728a9e5da39fb3fc0c3112d358fde5ec3422ac0ddfc1eab0f90f755e5bfdeccb73aa2d45de6977ce406076db8c438521ea52512a152b5f3bd5455e3ee4422110ce95fc4ea5571a3ec72e8ec432ea23ed081b72a580be43fafaac5f512a01db9433747cab15248f435eab04eaba5bf9081ce429c457db6bddeb43128ac92c701bec0e028f954543c2a55b4c6d956900742e361f88e404d221033bd563faa866650ab7f63844761e955291582ee4af2ea5d0c7f0f34c42547fa336ce1369d06531b80caf431ca75eb08a11b0ef3f432a896ade3658ad4b538dc72bb01b88a9c55677a2ceae13beec76d50c8e40e03dfa11c6871c01a12ad9f3a15dc8dc9fc5607779af6e72d0c6e5d1fddb3c3c111895ed7644297b31dbe456db24dda3e2587a5c325d437a82b8c55f12131c1ceadc98f44e2063710f79a6693f8ad9ccf1be9)))))
(br 46
(br 131
(br 124
(pk 7 17 0x13a3ddfe4587d1f6bcd61f9179ed784cf63625965d2679c83c3b4ea980f1bf8dd3a8f9ad16db0a1c8dd4cbe1b14c4a1ab40c4d7f2983c7637748e4131fbb03c1506f36ac066b74f1)
(br 114
(pk 7 21 0x6ea6429277992de2d91c4d1b26c7621c290bbce5e0ee750fee19a1f18ea7f38e68ccbb4e1b908ee3c75cb0362dce9d4e4a771932390787cf5bccbe0fa5c1ee935f10e73a4135a9e3ff329a9784f8b03d4ef325e7e4d7f732fba2c76863fb3fb4868b121bf102011b2bfb6ef65ba473faef53c2797c759cdb16db8c0466b3936c88b67f71b2653a5db2effb86e13afc3a5)
(pk 9 32 0x14677bf88c58aec2625096e88fbdaf315ea6b2c94b7f3bcffdf22d1c264e0de0c4f1def5814817fa367294ffca1ba2f2c0e9cd3baadb3bc3f86fbdaa9d2709b64d6591d6cb67b6e3e77a6c14f187e761c9fc148eb39d4b2d784db74e52c317b0cfe431cf7daaf626bf8e5deed53836393dbcd9645bf932d51da9cfca7472cb3eb4679f9ffa486843d4feb3b8bd0c9c086dab71934b27f0dd13a9e4be124779b94867f77bdb6daaad1ed0818367ef781d0c7602db163359ec8788f61c898a7018da6488d06072ec034e72e93a5fc276e9ba470bb993fd11297e68044ff70d5f9d3aedec0137ef94fd507ffaa76ad2f79fae576b54366619ed9dfc50c3c528ff5153d2af76bdeb8604ba832389c24f328d7cd67326c4ad5090b8ec0a46e9c3b592e8a5ad3321371e604bef50389dfa720a05cb26bf996069d12f3be3260a9c145b064e4dc538d895065f057de74020600beef52281c3f964ebf93a47de052361fbba33ef09809ab9e9bbe6c4a717af86eba236bcfe9a861e07bbd5fd4a79ff91d063900f7b6436036ad2ca71ba69e59e8abb436250b9328f35b2daa0a4d030383c729ddb53)))
(br 111
(pk 9 32 0x2f556a7b72372ec2a4f2f80aab128abef2497c01039a2ac442e6389436c9fe9c7faac55aaf48c771a8aac225952dcc8527f5dce8ab97348ad5a4703b6d4a4d6da3dfe5d6e8d3711e8238cbf65db4cac457f176f41eee893f224ed84e3802a387446bad1f3997756ab98d38d0dedd7c9fc242623ec967e5692ed7a13a226b4c0b44a26989d69576388d58c4abd5ee792faeb2e9568616acf76eaca11f1c4dfe49972a04888de2329fc2b45ab38ff9e5da3fe89b94abb95c7fe3289fec939754472577e39347a5f3941e8dce5e20df5a8eef3757c8f56d12cb3a2e9283f13052fb953a5d745fc130ebbbc4498e295158f1f71b89744de9d0dd57ef0938f286757f67103bd46e979d54aff0c915dfd23edfeefe30c8c6454d710342295088ee1a364a13f39896213729d0c488755eb8e3fd0bab2c4206e2496e54b7487a7f7c8648aef7980becd2698d8e30271be3bc752a7436398dd4774ba8421fb6bd6524b658a06342a7e541b5e49e21fb8afa5c0ffb508f596210374845b952caaf977bcc04d3349c8ab1ca097971d565f34a3e07528dc069df609af7bc362adfc065d4bbbe176d8e48e2b0f)
(br 101
(pk 8 38 0x10d7fc6997eab51f4bf4a5e259d516bb4e8e51ee49ac8a330152df67eef38d5ae9cb709b6a674d394f6d950a854ddd2d54bab54e5929b1db6392abbe94384a9a6250156a9daa0765a9834951df08f4252e9d08b1dde551c896e9e2038a58f257ff5fa394ebe2551389ab31a9996322fa294f5a1135c8a98a3b38e39d422bf2eb743d4349e9d1cfd863d5778ffe2bf128477aadd23ff2f3c85c44211d0b6d1f65bbe026929acad7fdd38bb0a5ffe88d2e1b9a6bf2b38b484a755dcd7984956496790957f1cbff8e62ab44a8b3aaae97426b19b8c43c54621718ccdcfebf4e8e43d4df0c9ba8a114d0134bede6b2be544d377a96e91b)
(br 91
(pk 8 28 0x543fcf25d4b04ca84b4b8473f2d4a356543d198c62704e9c22d57797a247e47daa0615710189d7aad861c607dea286119d3752ead5288a23d2394209a1eaae9d4bcb63a8f81db62acf0ba943c5333cd0ea51c9ac1d066790c7ca566f1d60d765dc7c42d64d97b54b62167a085b74a9756539ad6718c2dc7f8c67e5cb8bf2a8f9b884fc52fbed584c2466fb7780d9ed31de5b559963771050bb37855a75a0f696ab1b83d164953a3ec8b1d0bb6ceafd56a5c060752ba43f42cfff38d9e224d6e546532edc2d5a0d5aa374f152c25fea71cb55f611778fd9e55b48e542a7cebf8370f4f5530752e836d9501af57bb8bdfe1a6ff09079524b5ea2339afb6a8447fcf1ffbd4e9d431c97aab0febb2b4ae31581)
(pk 8 35 0x2afbcaa7ef12aab5aa1313e3a3c826b29b5e1b3a8fd1f02e59fa5d68f038c6148faecea243a85553fc369271cb0dccc72a3899ea13d788b2e1b9549e9c2a83ae88df8f8f435f7f4ead089d4e4bb4bf7a8827e27f2a7d8195a13728ad7a1719974aa271fc4824c61177a886c723ecdc0f8cb38457e2b198e5e21b130d083c439e18fc565659adc6392986edf9152e25962513bedab5eaedc639a73bc0c22d542f35138c31fbe4d307b3d4b6e4ab9d1af1e574927519829f655dadd43511398f2e63a5f542285dead7c8fd7e0fa5388ab022cb0fa76e424d36d8ab442e9491dfa5d4bab6ecd60903158fd1f03bbc6ee3044e37e03e3a5c97ef5101a135efe7fd286c559fd2678aba5845fa9753813a4ab69)))))
(br 36
(br 131
(br 160
(pk 9 28 0xff023907466e31b86c326c86879268fcba4e743d932da03ca6f31e479946376b930cb1dd567a52cf589f55dafe346f1fbaa0d2dd0e48b975482f567b8c485ab0dd4b270ba69fc0fe2d7bbecb71a180c1813fed2c2787f439b27eb65eb7998ac75ea53ce5ca173caf8ca190914ceefc47c9d7ea58ae64c6afea3d9e8c65dbc97e2eed77cbad5d39767314c0bbebf3a9fcfde20d268d8bb4e51e5b8fbc13c76a74372bb8ac3a3e2c650e45e47f69db57e020754e5bb8db68f808eddc579104c676eab1d0346326fdf947be18f94e5d50ec9e9e051bc0d71a2fd2fee1d9b70cdbbf2652f29c76eac399141002a6bffa590ce0de60a0f364e51e42cb0bbfd0262af76c41a4c9d4b2e2fef23f89b6cb71717ba42414fe393f009de3bfda58ea7f9f91f2db0ef3431728fd5297c7cc90dcc83dec9a77cc6af84bb4ed9223bf446f06fcf45fa73b4c65d024021aa65dd59ec76fac5ca27206bcbbcc5ad)
(br 174
(pk 8 38 0x1b6f5725af798694d1e9795e125d26850a55a4681896a33aaec7e3fa6d3808dfc3668dabdd4ed79d9b64d53fd1e6a67fcb03cbfc5e269d8fd4eefe30eaad0d8600e6b58750d0caedfaa74b937bc6c0d39a6a5d5b163d43788a672c32f97534f50f14cad1ba2bb63a4dfd034ec53030369c1b7797535f7e321e581a530a6e26a0d46a75dbfb6deaf64d4326d3ec91686a72e9edb23b51a0c1f7197daf0511ffb3c830af276c9769c27517e975b3ea28d3e2cbb972ec28a61e519de410faf73f28b64ba06c5d68effd4b8eb6acf2ed0bdf8fed33bea77b191bd16309e530a5daa729fe6a595e0a5d32364c53c3414af036963797bb12f48717a46bd69138d06f85dab768531e13fe97af6ad0339)
(pk 9 28 0x3b04ebe12211bdff10dd4c769ce769d9eff06c0d0fe922ce9bf56b55eaff3ff29c40c7f0d9cceb897c4e2367ab4fe0d6a8edfee9018e5d4bf06ba618bf2c4a21ed929ab19088dfe1f05d9eff07dca25538dd5a86d50680f2d8720836d6199c47e7f1253078e5b23fdfd7c060dd38bf5f7f86fbc29ce929c75403538a603714b9d45d0dcac3a2c34578c50ef4a35b34b3977aa2c6868f32fbc58ba46ee242a5b0e030a53bbdea138494c1a59d0625162a2fe539d629e1c252c6231fe68b836823f9db54538be582e4e868182e4ebf894a6033f48703f5597b60ffaaa6147e8d83df7208eb6ad2c1b8bd680a3fa783e1c7c7f211cbd93a018dba47e370c618ffc4872e4321c9d0a7907f9d03ed7dc0d6bc3ca2763fe59748618e2c9a075a5e9c935b6f6d377cd510c8d5932c8e5323d75bdf208fd9e0a73034ec0f81b4c51394590bd8d3c395aef8e27e0386c8acdac9b56ea6790935fc371f16745acdbd7736ad2da2c6ed09ecc9a9ddf31ae3417034fe9d61e69edb61c852da3f77b3e0c5398efc171a7c48414b3908b111a0d7f0c8710afcf634c5c176256b8b0e431e01b8afcf25d1bc59efce5e229e3)))
(br 121
(pk 7 27 0xf63653119d4be255706c0c72e30480fecefcb14fd45fd704abc03a2e94b853e2a70bfab5193d1e51e37489daecb356e21b65ba52e4913b5f1e1a11c4e60342a29752db90f5d2cb63a29a405f26983cfecf)
(br 111
(pk 8 31 0x71638e3d5bb5ae06bb2ea5d562af7238aacfc7daaf2c5b24b647faadfc1eaa8ab8614b55ffd117aff0478bb556a701a2cea86ef71b2fa401aace9a6696da94c72f731492623f3caced59368facb8e5d6ba18d3252f9fcb3f11e89a62d7dc8d3ab8ab123fec8bd1eb8bd7ec18856c9564d8178beda469cb950d8e463d121facf58561ba57234e69d7112093d7463cffd5c7e53d7576b98eba51314ed3f2efd9ab1892825f6be6ad143238fd9febe17ef2f72f712af422ac12c7778abd759c2faac95dfa70ba88ab03156fe2ad5e019ba5cd2490db6c56fb1ca94051f0f)
(br 101
(pk 7 24 0x97cf5699e55e5af4058ebb0fd9ee939296a6a71a57669951b62ada659caca8e59e2bc455aa71afcfff77bf8bb2a7fa534a68dd5ad512cb2bad2e86fb3fff97a86334b9242ed34e8e58e117495425dfc48f0c6138e970f472a547c7eab85688943211bc54cbe52a8924af3147ec755d96394efd98f0d0831a12ff8a1a5d44d377a96e91b)
(br 91
(pk 8 29 0x847e3ed0818a6ab1a4a8d20a3b459d5c62a1ee7821fb1f91a1223b5381b72a5afc04d30907956cf9d0ab216799ffe212aeec2747cb647c7a212b1b99e55b48075b97c22ac223f0cc2242191b8285ce645e2f4b96406756db8c558112c5b34925dea2cf3914e84cb2a277c83c047ea34a06eab532ecd34b953bf3ccf170a94c7a0dca9580f4b9522ed99e7e67956d756f18761177d2a9c84cf2139bb558567a2345b84dccd248ab8f8ad7aad7eb6cea129763a030ba9c859ea5ff10ce8cf6e4d319b8ace0352ca956d2fe10f132ef4c68ad5a21fd3fc0cfda51ba8c315a7fcf29d459eab528a8193de396aa1e9)
(pk 8 39 0x2ec0519d3d9c4a5d52d0df675ff18e2aaff8a1359565367bec9d734baae578ab555a3f52d9624ff032ce72211501d118eff568f3f651095522b5422878c0a7191a232abd6ed3989516a89caf4374a5d963b08ab57e3f52c1256945f831bf125342aba896757bcce30c4255711cbcc32cb3fa9c0cb3ea886b4d6539f845f6a5b3c6c2bb932c5fa122b54727f29957672cf2e25cba57bed080e37de6a5a9db90df78085fb1d0892bde621bac791e974bf971cb8d44e90338998bf42fe113a5554b6e415a1cb22bec04e914fbd561ffa73f5e77bfd3a0abff55e952a3c559ff22ac2a06021b714eb4c26bcd565d2ce0faac5b6bb5612fdbb664c76f57178acd65970aaaf715745b6ff436e492ef1ff4b546e1b0ba3d1f52808ab3c3c6bfa4ab69))))))
(br 26
(br 131
(br 160
(pk 8 25 0x355d4326e9ad7b6c76d90367df55d52f47a9834db7f0a7ca860d79d3b6243cb03fe870381e86d9e27df8c0d4bd66dda040dfeb5402fee306f8a5f4b14b8f213fb62cb7794b6a8ed4e7edb0b7fb8171ca40de3ff499713f8cceb7e7e92ed5a2d7829d40e332fcfd0c86b242010d2fd0602767ebf90cefbf799fe9cfd5f9e7aa86a714db7ba9440846f53f1b0fc768f07f108aa6ee2a0c051f09e47f5497391feddd829dd9ab0d26d4e5ba0c0a3c0e6c9c909d5963af794eef5903f8946ef229654ee979829fcefcb1cb89f804bdd37f6963676c14e24edd513fbfde60d43d571f3211daa47a0b64af01530af6bc5991ba98e5de471ebc9f98cc58cb6a52dd18ff59e9fa2e6acca79ad)
(br 174
(pk 8 24 0x1ca9cf52cf4e4e07e0c329d2cb34fdd935e6659f6d0d9e436c8734b77af8b70d9cbb2e4db6bd29fb52e0f6ad44345f5386eb4cf09ce4ef5356e594b09cbf4e7e8d84dfc27698367ea8af78626f3d7b2d783621e743f3fe5a0cbecf1243e30dd7617c4ea33599353bfb659eff659d84e86ff52c1a1453a1eac4b5384f47b936c668dce347ff5725b6037e74524dbd2746c349b5a0df1935b6d37f8d3138d67509f4f105ab2ede9cccd20dfffa09c34fedb2bdca5da717eb4e40c07ceb0e3b6ca8c24be6b3ff1)
(pk 9 33 0x1b53c7ca647c3dde519d52c47699eb14dfc6e1a0d8eb0694cd69dcb1aa3f1b155ea9c7231d9d5a25ed30789c27b55faa5bbcb8a47f378e4990306f640187af8fe0e6594ea65f749e61e7f2edde97bb53bcdab7322d9c696d0eb7e7cecaced7e3ac398d47264478f1ce74f2ed09fd1ebeba59449c9a767e838a607d3868369d7e8191f65d68cb03698b8a714b997dd1f2083e13ced860bd6b5472d89440c69c7f188fce8cb0dce8681c557a5f275a66af18d35f9c90fee1c879af0d84d344abd00d7dca3b1cb8c9d125d4314c37c1f03b555a97b669cbbff25e29c7c861a39358d6b207c6f8bae6a597bb22caef54d31d80dc67ad08720e5f1cd4e8312cb2032fbb5c73a07977de0d213ab8fee6e3f8e7a774068039d67adb7f8abeebb533fa5db2a7cb268e52e7e068e4dc10e06d3398760ea5ba428a3271d6f591daf090db94eae326df81b0c3f4e9b877b20a13a11de7fd243c3886b4270735859cedab7aa37d659a3774bb4fed32681f1)))
(br 121
(pk 7 35 0x2ef6c76ff0d9ccd63ef94b77de957a274794eaa246affd1c09e24108af8fb128a13eb8a60613d63f198e3708af576136db8caf13beca70dc31d914f31f14cd69d52b1f2c47f2c5f6af1ef1c7ca45208451f7684d760e29d132d76039742a5b7201843c42544078ea579914321be90f402a1c709d96ff12b6eec4b3a80c665f2bddef952db97994ce4d33483c04fecf)
(br 101
(pk 8 31 0x2ec69e13a88726c2b4b7ca981dea13c44b0a810af18cd5a972cb5422ef2ab1cab6798e3704894cb7229ae61d38ca3f12aae750deb426116a80e7609bf0dca8547aa2ef4ba13bdaad712df29752d0c04d34d2a8841e7442fb2ebe544d3010f4aaef29a9655b3ce467af78cb271a100e7fc44232ef33cea14ab4d28fbbd2f7096576d310e399f3a392afa411da4fcfd2aa51c9d2fb639f672f9b36d5fb3d49e3297e6329a10e557962ff3c555f8dd0855d0d3b3d7e5ffb34d4b33c49232a31d0b598e2bc42f98dc409deab0922b4d26f12aad53a75fecf531373d64cf111254b7eb5422ad7fbbcaa15bf67956d2fe3d612253a9247257a748aaba12ecdc3221e26b0f447cdc9245528653ad5159fd96a6114d0134bcdf6b2be544d377a96e91b)
(br 91
(pk 9 37 0x1d29942a7b5db65d56a94278cfc0e3b4e9a6cf33efdc28f12ce9595db72a583d2a53348840c7255809c7475ab45da708ba5090a9e53276bbfd7582a9c56ad2e8cd2ea5b564d84a3df67e21bd0250c37a8fb42bb18d0f54762af37cafcd334957c41fb494a847215210f54c2b7674a5f54ff558ab23e84dd7d91414d33483ddd7bc07ba18fa911379cc1d1db72f90c915ea3d09031080c332aa5ba57ef934db90455629891572e74f7f1cb0558894c5411cfcb1d8ab37528782794b0aee54d2e24b4c1a6577241658f70907ba406a76a8fc22fb778e42dab73c1ee8418cb6ab354dd535163a9484f07ba476f56ad5a977eb8c92033a81d4e7da102e7b6d4bfe14f6c2bc4eaad7f8e54ed57d845de3f67956d23ed0cebf804febf94fad1278bfcab8c24cad2857ec2a06a76a845de9d1ca1824fed75eaac533fe781)
(br 154
(pk 2 1 0x3a4ab)
(br 174
(pk 1 0 0x14b)
(br 81
(pk 7 27 0x63af45b6da75f60a97558650cd30f7bb01ab48ee2128f7794dfe1b03a9465afdba4785357ff4e2af68ccd724e1ccb845de15afc495e2ce56abac976955ae338663d13a4240d0836e30f51e8675cf)
(pk 9 34 0x167475d663ff8452eed2b447b2bf98e0b5e2cf6fc535fba9c76cb38ca8a13fd56cf14ec7428f8cd06cb79a894df255a5db9155fb894c26112eb2ce38e8544ab678a8cc2dee5f2a5a5eca74dee3a5fc641f3717efe59cabe99d0271ca61ea3e3f659c44fd2a5b72a767957de2ada61f7c5df763309954af7e845da5d4ba89d51f3fc4c792eb391f4e533fd56cf3902bbd10f2a74665b9ac6e3ac76f934f8c30fdc4fb5314f50d4e397c9a6c77f9562a060cd96137695efb3ecc7ad29bb4af2ad9545488ec227d95778ff2e23c342f95eb3c1c23f5a2b0bb5dda31ba4aa09ef1671c22033ed7403a2595de0709479fc06a746fcba179847421255867d955f9a6cf2af8c1f7675e82d38712bb3a8c5b11b2dab8e53aeaae117789dd285e6a2971dbe48fb1cb26b2987aa2f96a8ec6ea786a5b723f5f8632b4a03e5d6da887baf7bb52c922b7f81d1f528dd0dea3f7787871bf638fcbfcb0ad652ab889bcb2bfdc44e144edfa9827aa09d68aac7ab97e674e23abc064d8684b3d108a96dcbedf2ef079a6cf1b))))))))
(br 121
(pk 6 29 0x42d71090d3a9b1d9641bb0854df636638888555f2f3514bb72a59461ba47dd0ce94ee90db5a3e0a40cd3013487a0f77cfecf)
(br 111
(pk 8 32 0x54433881fed7654e3574b852cde416e52ea28e030ac7809580fd225c723cc63932b96370abfa96a708bbcaa1b4e85dca5942413ab09e59c86c8eac4a49e141275865170f52e5f314b3f28449b473886cfec7ab97686e2626394bc48a5da6cba252f977ab188653a17d71f68fde23b94c623abd080711eecbac888b7fad2f950ab89d5162b1fb720596257285c6e9d08bbd4b2a86da6f308f2a8ed795e1b0895545dea752de6257285da4ef7dc255602f4eab0f)
(br 91
(pk 8 26 0xb2e227bd4290d68429db23eeddf4e94c06698099e34955294a8477a10310958a543670a9b79eadf0adde59c556296546e5daadab52878efe4499569a79126537d736bd24ceae2fd138640e922c744f3bf4abb35ce26e49df6a583d6994c22fdc745de3ad75b5649aebb298b32a226f6e564bb68520f5aa1567d5cabcb85694972b33c444f1a67438d3f659b8f81d76f377d649db5442817567dd6a38859e2e0af7d9e053a568569567f7c8e14c68144f138d3c74db49933c5ccf77a97570a8ec86ec5d9567b495b9e98cd70a8d3760752bec6e2c68fa383bc898d9e8c76f408d5fd6da15f7ca54c8845f9310f2945deab7f)
(pk 8 24 0x2751129adf613dc9b5cff10bf94d0cd3151fd5613c17d5d9c157d2ff1f056cf5a6b89d1e170c818e4c27d9ce9276aceda718619359a77a00c55bfb88c6d5ca2ececf41c50e3957762e7293c6f82e21b3838ab690c7a7423ed084f110c36e54b79a89ac559e5da98fe06699a51c65fdb9318d2e63b89971e233ad9ca6ad348fc56941eff5384b89fece095319865e6a21152db97cbbdf60f34cd2cf1b0110822a62129ac9595f30ca5a23950bfbcdf60f34cd2023fdff3c2da2eab109c69d45faf32e83db952cd29d749d49936d0b9564faf15677ebc559fdf))))))))))),
(br 166
(pk 7 41 0x17afb34d8707d1e1d51b8bd574195bb425e60f5fa88935a972dc6e715face12a5b65fc46332f8e763a8ffa5cfbe2fd3fe96331fc08fcffbf03d8fd93b0bffd05e257bed7a69ab54b532a0e5532abf23be4d307896bd4b93612833df1658571cd6590d87aff862183e8f07bd683e2153de3bedc93582bffce1b0a8f772e953b5422557782db6397ab5e0d)
(br 137
(br 76
(pk 7 29 0x1ee9dc63c996c46376a6f8a9752e15a2491a934371c555b89c591b395d4972eace7551d54e82ef5ceacf751478f05b62db5ee9d07cd65d1565837eca2fb2388ec773f2a74ac63bf62a7b45057fc574899ee432b06a98bb51fbef3bceb5b)
(pk 9 28 0x5115638d4dd760b0ab591fdb1df7b5f0d8cc373dd3a5c2b0cef8afa4e9d52a8172c35ad845de1a8fd25ef7651aa5c350d0d554eda0e0df0d657054d46e0b6d86dd4a70f9af6ebbee56b41a18eda31a6363c0e452b59cea7fa72efa454c731b2e328ffda76f11a92efbd529d54479589e38fa5f6228e18e11bf9b93bf647d7ceaed7b43199ad2e052a55a2516a938dd517b74f7854c605ada3a0bf5b6a8358f2f03713fe730ca6f8ca31b88260f4ee74e8454c18daa976b374a44ac0e1e8d422553da38e34e132ac33f8aa167fed8be71407cd595a1a5dd27f2aaf5ac4826743633dd2ed76b2a9fc36a45aa4e3dd132dc4995da575946e25a5d44a7ff2ec6daa2a66f47aedcaf63d8ad1e39f62b330f66a9aa70684456e50567b231aace7fd95b113834225d51fb437a8971f1ece31eab896dd20ba44e8f936cb23a97ef00ff1357fe32aca272eb3147bbe450d03bf5ae733fd1db2332e8090f9cdaeef86a191dd6faa7afd199777422ef5153e1))
(br 131
(br 76
(br 236
(pk 8 25 0x1f705b5d5aed28b4c39db18b5e136452f1984fde1905c2c8af547bab654b77b5d2956bb5e61b5306c390bbb5a6ef9d03f8b8c3be9eea4771ba4677e29a77622982afe19de04867a8db88a629f685b2db62082c3c3aa9ea96f718685974bfc36cbf513bb46ae2e35fa747efe56b565f6c8cdde7b026a77e0d032a7e6450fc2c86dd6ac621b1982c3d9605f181466e37fa7)
(br 216
(pk 7 34 0x25f4f5a862d86c6341732470f703cdb6e186848a9bc438230d6e294fb3837d2b8043e26c3deccc518d44f61756a9647067569100dfa3eec2321810f70b8c6e64b8aa9eb636d8e5767e08db74fb121e584e3ca0b620f74da0e7486ed2cb65b15ff1005b6a6fe20f18a21ad3)
(pk 9 28 0x39410da74760d0cb2247a2f1cd91d46b36730b53ceb5aaa25c57ab631fa6915060df41253b15306c7b9f747f11b153a4412c6ab26a441fa79642c0b6c83dc6ea6ad06acd81b20d4c8a3229a747b8fc1e0590e7351b62d313bee0f73b1489da8d0d44f6f668329e686c0822d227371858a6053aa3ef1488c96e53d547dd97614f551cd5e64035a0141bbcfff7172c3b62ed208726ed11835aea67f3ef0dca7b02456ac7f4e1cd4e0d6c54b3f9154de6208d53f475d8d841a7434da0dccba9b611b6f091732a36c4827e3dc7fcb21a6b4c2f8cc5fd9539361eefb82b9975522e90cb2ddec3bb41e0d1b858a6699ec5c817aaef90506ef3fb3d76b2cb614ef534d4d34dc10f5a05877dd96a9e865cc87bc7cbc371c86f54f41a2b46f1ed8d53d53c3797154c53a442885ac3569ec06812de9c1bbf2ffbd06d503d446a737dce4548a0db4e91478feec41015de4402ef8169daa3f7f29daa5373294b227f29c8720b2cb6068a74e5f0541976725d96ddf7dc767f1eed889920d3b0fc3de9dabc614c3753cb783078d566dccdd81f1ee978b961df76c5964138cfc2d6f)))
(pk 9 35 0x4100d9ffef78b61e7b03b640f0df7c9b3abb5b67f1b3e66a010a03f543474df361a799fc30fdb6b3b5e2d88d34f2456ac2e5d1997c15da7f77d39d306cfc2c0d137d6a72e8a8fc14729875abeed21c913c83fa7ef0201f66754185f755d858e50dd50b6754729c2826357d63f5eeb3b95e6b243236fb88204e6070b82fdf16c877254647a0a917b30395aea66ffbb6f8c6922e4c5b3cbb4a7f29eb4487b251bb1ab54346e85c5b5f332e9aad5853545fa7ef37105aafe74ddf6a94e14bbb64da5a987af7d16d8d5351b5388f936ff12c5b7dcb753a6fed8b961d1e37569ca6a53f9974e98bb56ef2095abef516e040275efa96a60efafa9d6b95f716dfa0ddd82c303439a904fc15ca31bb4322da9ddea6f574b0e370b2b451fea9c17de2316c66e94d0f38a4d43cb04d104b72387b81c2547fdea16457dcfea609233f51b622da3d1f26daf6d8161a021343658c5a72f))
(pk 9 39 0x2f9778e15a984faec4c5d92fc53e4bf7c9763d94f6682350a8df74c2b2fd9c3d69807e1fd1c71efd7a0ef8d2d45fc25fe19bf7ed0c5dcd53a3e21bbf8da9a1dd5c3b34fccd68f8fc0fc2019be7f80a4c7f978762bfd78a1252c6e3f010f564bc5094bd47ec02e33fa083d867f88f7fcd2be71a6a5cb8fde771cb3f49fbfd918e34ddf0abade2ba6ed0b95ef3513a8d31a88d7c055fa58073363a99c2245363d9dfc3d43ad1a656cd6e4d2b3ba61231cd3c28fa8cea7311f2cbe83718d20424292fe52eb18b7273119d5c6e52fb2ccb31de57aed1a9c3ae5b88cbea31dfa84fd9c43fcd3a808ed1e3f0a714a338f096f094bcbafbc300b8e8e47535d378afb0973974e27e73c347c4623c7b947db5c92790bb74252ead2e896f9c76913e714f15f72f26eec97b9c93208d424bed735fbebd22f5eea31db87fc7f4ba1bc57fd11ff642b1a64727dd3ad1abedcaa26b9a40a3e072891cd0e071c547c9a4bbb3a815cbdb99abde72b5fc7dc051e8f81d1d12776e7e31ebd9553ba4161b6d8e422ef2ab5e0d))))⟩

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro c hc hs ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact close_prescribed hq (not_goal hs ha) closedAll.1
  · exact close_prescribed hq (not_goal hs ha) closedAll.2.1
  · exact close_prescribed hq (not_goal hs ha) closedAll.2.2.1
  · exact close_prescribed hq (not_goal hs ha) closedAll.2.2.2.1
  · exact close_prescribed hq (not_goal hs ha) closedAll.2.2.2.2.1
  · exact close_prescribed hq (not_goal hs ha) closedAll.2.2.2.2.2.1
  · exact close_prescribed hq (not_goal hs ha) closedAll.2.2.2.2.2.2.1
  · exact close_prescribed hq (not_goal hs ha) closedAll.2.2.2.2.2.2.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1.result

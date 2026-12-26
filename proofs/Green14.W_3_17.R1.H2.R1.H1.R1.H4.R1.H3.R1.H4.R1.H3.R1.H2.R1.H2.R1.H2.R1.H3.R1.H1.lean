import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
/-! Kernel-checked branching certificate. The lane-parallel unit propagation checker on `Nat` bitmasks and its
soundness proof are adapted from the merged `Green14.W_3_15` certificates by Michael Siebert, to 279 cells and
17 blue terms. The reflection step (`foldM`) reverses every lane, so the equal pairs around cell 139 fold. -/

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1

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

private def cellTable : Nat := 0x1000b180061400278fbbec7e1f580027400334f9be5000ae80019c0007a000327b9ed3def6400214f5bd5000343d2f41f079cf8bcc7d1e58005140010e000da789e13c6f04001d600156779dd3beee1e476e0014700021800799d875e0010f000f7800841d474ceaba5000983a2e81d673e001e30002039ae64003fa001f6729c98000e1c871ce5b8d000dc38ae21ce70e001ac709c13b2e0400162000aa6f9bd37ede4000fa001366e9b980064c00120dbb6c6e1b580064400204d9b65000cc800411b06bcd8b5c6d1ad376d61da6ae00183000f68007a1a869e00048699a580016400390d1b44691a18004d1a067cd4b3d000b88005a400342001a666999336cc19c65cceb2d000b28003019464e001af000e98003f19063cc8b1d0003a8001818c62cc6b150009c8002018861cc4b0c6498532ac240011e0006d000da302c01825fe000bc5f97d80034c00198bdaf45f17980027c000fe0020900116800849745ccbaae500009800019705be000265b96d2e2b640002a000005a9698000816859cb5acd000ef2cab240007600050589612c6b0400256000525795d2beae400388adab45d9592eeac4001fe00092559558002695454cabaa45e151306a81aa53e0018d000a429aa64001bca5a95000e080044c0009a002150001128aa24003e4a1a84519418000bc000389fa7d0010027a9e1404eca3a7452139800744003a89ba6d0003b26a9a1384ce000e24c931292984001d20017f000a58000c40005895a55000252529412c49c96a4c4b92580039c0030091a444912125e904001a2000b64791d8005dc001288da34471198002a40019c8ba2d0005f8001740037489a25000df800784004160001a4390d8007e90c42c87a15000f88007a90841c84a0d0002b20a8211040c88a044510122a801183fc8f9fd000b7800620fc3ee000c23e8f98003d40030c7b9ed000418003c8f43ce000ae3c8f11ea780f83be000cb000561da7640018e001783a8e91d6744000e2001cb0008a1ca720e638e00063000ee8000640000a00229001131ba6e0de36e002230010f1b26c40043a0021a358d51ae6a0da34e0020c348d11be680e033e0003f001038000a8cc32c66994338c91c26440039a001e4318c518e620e230e0008a308c18005d4001ac5f97c300bd1ce5e0ee2ec7e974538b980023400346000d90002a16a5a0b62cc5b9650007b800280b02bc5895d000ca8001bc0038600035000e7152540aa29c5594c2b0a58006940036051945000cb8006a8a027c5093c2909d15a4e4002e60016026899800374002644b92c2609580017c0008c4992500044122484001e04791d0003c800194003ac459142308911a4440031e000b82188510e4209420c4d905000a0800678801fe0019d000db8001687c1ec3e8f50004b0f23c07e1de0014f000bd0ea3a0761ce0016d0005a8003b0701bc388dd000be8001ec003f200217000050d234400454338cd001120ca324000220000c188610c63040002c2f8bc1a85d8007d05c16e001d8168598007fc004042b8ad000e3800814004320020e148510a62805413c2a89d000ed09a2605812c358941b0498005784811c3688c1c8451022240018a000ef0004c082200420fe00155000a607a1e40027e000a60e8390761c03e0de001670009d8006a400364198640d03106a18400316001420b82d8002e82c0ac178540d8298001cc0037a0004f0000f8000a40001011844090218000dc000480f83c0801d04a0e02606c13835000970320c4002b40b82d000648002881404c0a825000528005a81003e000850007c8001100c02e0006a0280901a044001640380c038050220202800c218042e001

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
    ClosedState (140 - 8) 279 (0x40001900000000000000000000000000000000, 0x8000000000000000000000000000000000000) ∧
    ClosedState (140 - 8) 279 (0x50000940000000000000000000000000000000, 0x8001000000000000000000000000000000000) ∧
    ClosedState (140 - 8) 279 (0x50000901000000000000000000000000000000, 0x8001040000000000000000000000000000000) ∧
    ClosedState (140 - 8) 279 (0x28050000900008000000000000000000000000000, 0x8001041000000000000000000000000000000) ∧
    ClosedState (140 - 8) 279 (0x20450000900008000000000000000000000000000, 0x8008001041000000000000000000000000000000) ∧
    ClosedState (140 - 8) 279 (0x20050000b00008000000000000000000000000000, 0x8408001041000000000000000000000000000000) :=
⟨(br 151
(br 166
(br 119
(br 100
(br 176
(br 179
(pk 6 16 0x53e9879f7f93eadfb81bb7f3727d0ec727d98cc4fe711f365bb3a9bf597f1197c9f09b1d26fc654bfd852c4ba3)
(pk 9 28 0x8d57637afe96c232ecceb393b4d4b8e449998bf84cd2f809ad9321d175f117bf6121396a66878bddfea3cb1e72365825f117e5a9b99c082713c7e05a85cc3d1c32cb3ff8fcd64ec267d773e26a31c9fddcaeecd46fe8c22482397134732b0a9768d0de473eb8c017c44cd82547d67b8a72da582d2ac8dee664b0c807e2a3273345ee31046aeb7ed368f188a11aff2dbfd573e168057e76f24d7d0a8665b19e6dfeed00a5bf715204934694c1555db05a3a54a5afe549260dd2e94cd6c2a361c0ad481f8aac777ff126412fe967e8adee76f1a99a20a3c9f66c02cf9775d6c9b89309330ae599e8d5f52db8deefcb81c8d7185c8f33b7f01ca97f23956f16de558eab3bbbac30d544d2acac07adefc9954b1d545ee317dfb4dc930475241617274d827acb4cd17bcee320b25d4615dc6ee2288e6ed61bf633839535862fbf7fc08aff9f07e9689012a2325dad9d40bcfa1197d3e1cc4ded1a829c7038bdc6ff96cbc7ddc16938adfb28fadc69ba7c466747846e49ab6605af12afdeb816cb65355a7d4605fe99be95b1bd6fee23def1a3e2258e14ab53a81c5e16cb6438be00e269549a7deef7746c749877fc9))
(br 180
(pk 8 26 0xdf99ea956a5f8906e8d0040f465a2fb8c5e751a9533e3249ffc11b5ea45b8203808668c9c7a43b1c6a9f17be248aa6b376e325a6d1a6ee8f1eee5193bdc5f92c9be2c11ab8c5f391d2eab524c8f9915556c9dfb16c8f17eceff37f3e33dcce71d6cf5187bbf6328f4839c9f6fd9de18269ae7c5d31a7d7bbbe2a30fb8a338ed993bbaf133d5b55aa8b53346938cf3ec719c1c9fd22f0b4553d6fcceab7fbdd1d0389629531867122b512c999eaaf77fa2da4f7f773ddd51a4f5214c4f180f3787)
(pk 8 31 0x71142a99ad58425925f94ffdda134967e9fbaecb7788d5b25f114ad6ac37977737bb828c9235352ebad1e15bc9ffdf98711f93b5187ad9df92e5c979d0172a25b5d1e9954a7c5aeb8dc2305bddffb04238ddeee4bf386f659ffe77694dcbaac460aeb6684b66b5e5b08cd7ada3a622bbb14c4e02e3768d7dd3254cba2fbddd924b19ddd93f87ff264a6355191f9d4fba43375d8775979fe4eb2c5ebfbbb1cec946e23c2fec2314f49fb2a699b5fd1ba7d75e293eed17767556adb7ea37bb92d8a8ddfb298282da3479bfaa6b97ca466e2bdc24cef77d22d13b8c2d993f78729b1cfd9546e7ef7aacf3ca412efdffbe866ff89d96670b42e82d1b837bf952268cd4b474c3f698587d712e8c4b776d77bb97623c548ca93aa66b6092997db8232acf)))
(br 188
(pk 8 36 0x54996eec296fdfa39d56c596c7a65fcd73c2a51c492df9d97fa4175b18e04d45d81c23ee1964c36da0e72a7a4e28e223d7b93f19cfb9dbefd8a902feeee22aad8e678649d7386c70ceaad51b370ab593725b6dbd12da8e4e119bc58936604f6a2dbaad43607178e1e64037d2bb8f4334d65adc1b9878c294b666bfa35de5a5f45fdb49d2c4dd2614f387ac993b7c6a2f478fd4b66833279ba3585fab763013872aab1ab155a88b7dfb29e909c541449cc84fae07558e349a3da54b8be8c24ff4cc36fdb15bea36917a9761d34d9360a53437a9b4cea275f58a67a4dbefd98d371aaf42ab2ee379d16d7051e98ddef706e17f2547326b38cb5a4973e8da22d29b8e1b4cd666478b546f79f)
(br 94
(pk 8 29 0x9b89f5c0afa8b23d05bdc5a79d9b68ce6d5fe5c2fb2c6c2ff1b9eb2e6fcf496dfe3317cab8d56dd126148ecdc96e6c4db6d4817d737e3624dfae32d02e8fc900b915ea6ea9c97ba2c8f3323b965e0b7b5f257f34dd9bdba6bbce99d1beb05fc923d8a2d0dcff5fc5fdd8c97fb15b46d6497d36c70bf8d65d7a368bd1e09cbe042f86e62f776e24c2747b3c474be531123f49fe3dd1eff5eb6a58da8eacbb3aeeccddf3e258b55607694fbfe8c2a0dd1abeb490b0ae48ed2b1d4ba4754cea6bf19bba2ccd9622386ef0ed9904db8ab4eb8172208a23ae6c5608b7a52b77769367449b686c1270dbf17707bffde08ffe597c2a77aa913915affb48521b77a0b33475173e2667c6aed29999da93f71b40bf9cf39e80826c8e05c8a2ccd965a0f4b68d3787)
(br 76
(pk 4 12 0x1bc5667b145e1b5fd6ec399a8d964b)
(br 58
(pk 4 6 0x696bafecb0dadc356d)
(br 104
(pk 8 21 0x6d499acc9359385b3719b188f4b38dae9f432634589cc9a30bcbe6b05b9296c8f059b37ecb96fa44986d7f51d6cff54a5b7708da252d98d6e994fb8c8f1a99a7e97a8f24d6bf8fd4788aabddae9917d16e34fa96e6c961b8dc4dd1e8e84b2d46bd17d9d4f9e7ff16aaafe96dba2df246fbb049262b71b5db2cd60fc96a317937c56fafe1b06c2ed451a4d371265ed26b4f9876a612f9932d8e18c9f9a66afefc0fdc96daee2456f7760dcc667a8cd64e17)
(pk 9 33 0x8b6d6b9ac25b0ad7093356d62cfa39bbb91ed36945e14dd8245b8cd612d3bf5fcc21f93ea58bddd86d6ec399b2ca930e54a643dff12bd1b65b7781cbe63f19cd659965a1681387356b31804d75f3b45a1b8734f59952994b7161ed192db3cb74b187a9669aec987a5a96cc9b68d46d16c59d4c60b40b59920e16f181bd779cbe79d98f3b6b6aeee1e224e7d06dfed771f9d40e6b3330ed73d55d19922f8a86e36a592db34cf1fe7aeeea87a17096e154749f666a74992237a34b36864cf4793846b5ddaaa66a92a74864e68e729c3b2c1526a917d55daf7786bd64d329618bb159cd4599b481c333723c96b74b64cb0e11193525165b30e295533dee54a99912ff468251e0de177bb3a09c73cf6e1864781cb449e586412cc47a59328d5b91e33e5dac47b3ba40085ca81cea995f51a664b697f97db467824ad7abe937991acde8dda415aea381c327359696c8f25adf9e16a5b66938aec99ff55aaa345a10f0e990ccdc15a48f4b66692dbefdb14d67a2f05772d55d99b48117d1740b9ebcfbffd0de2b45b4dddbdc36b771ab6bf83f17a8dfa673e358be4b71afed2d71691e661b4dd6ed39b)))))))
(br 129
(br 175
(pk 8 33 0x2962a376c3786fd61459477594733d1f7e0df5a2c6720a4c27d304508e1cca86f1439b38470ddce1d4abfd8ad337502cede06c2a9329a521d3b78566e4dffcdaa05d19557a75e9a1c45b9eb0c57993a39e22f45c6e3b6f4bb85546eb36eb81ee48ac9c4651f0bfda467c506e24bfbf4e7fb1b77cbe3681228d9db725b519c8da4e5c373ae6ed72f9ae889326e2546357edfe1b398f544875e88d98930f59c49e9a5836126b52e66d2e7a888d82c97e9b4545ed37181dbf668da1b4b64b1eaf40e2bccfcb84e67f385744bddf947b56909237eb397758376ba376d65b34cf5be5fa29bf34ebdfe071ea6e4f1b5fa6b4dfdcc9631cc66a8e070e80f1bb5ca24675fbbf6df08d8c4f4dc07124b9b)
(br 103
(pk 5 23 0xaf54b3544cbfd19a73bdccb220dc6bc55ce2f4dd466d5ea5b733385f498098d36eb)
(br 102
(pk 6 20 0x4ba6e3dc9659e7ff097e85222ce8fd2fb2dfe936fda4072f22ee59e7fd73c23a22f59c05b497c260217c48b432daf73f7ccfd8b12623011eb333ccd)
(br 180
(pk 7 21 0x19f143f4d8c73ea2da84fac4db3978f3b3c5849e4b4b75b57688d9b1c24c8959cd1e8eaed2f89bfd27945b40497b3b977c45f1cedabb5a4a2daf39989ee601039adf16f99e2b1aa8d795d17c0e35bd0ce0f4624c5fe3)
(pk 9 38 0x36b7f441b5bfc929b26eedb56945b14f8a5b9b017ec6d67bcccd26d8e89e7e18ffa2233d26d989ef38d746e626c1ccd79ccf11aaddad2f3c2bd1b547a66bd7b2ccea880727f25cdfa43bb427fc96f5cbfd525b24dfe3688d6fa6dfcb35d97a4be5ef585f6fdd6f733de717833bf5b8debf84d3fd6f763944087d49ab9dcf1a74596d6e304839ee465fc478216d19974b9cd13c8b2de7ce49f75893cb168095b696ecbc20c9e8da05c25c620875b0c0ebfd46121e88e7d2c3104be1bfdcc9190f7b479ff5a7acd305893662d67004d335a7c56f13dee13eb6d5fd16a3718da0edd73db577623398f637165d6e5f11a0b16a377bd7896ddad2cee5de757eb9bf33f30cb0909b05166beba275e96389ec98e4e6b9e730388ccb03f1a8c7aaf79d9a613fcbe0733bdcda236ba7ccd1b2374f88d8c33b68cfaef3336f41b7ad9d448bf313c253e8dcf3668a2505fb17849ad7f0835dccee78cee6393bbb6b0b6ad2af45808b7822efca2dfb49b44f230456ebc5cfa223636e813db587af7c6d33bbb79d855eebaa00f58dcd95)))))
(br 159
(pk 9 29 0xa8b42d6705d1d31abc862f08f590ffae3304cd7bb4b263575bcc4419ce6e496bcccd59771a7df19b6bb58006db3e39c5eeb3183757bcff4acb64d82b21d920ddee9bd119dac73b7ccd5bcf98c71b3d4bcc1c96cf79f099f47315091933fc606811aa7d0cbe2f3ff2b57f8d52dbcf4c4e4fb4de6196fcce274fb465baa404e694e59de11d301648d4d796c96e3a23a69ffb683769c98bd464b6874d88cbe15bd1fed3cb4594dfb035accbeb1a83a12737fb692db3b7e2f6ba7d0aefb3a39cdd465f798b4ceb37b45e2fd63d48375f40e356bbbcda09674a8bc6b4ff199af319c0d96a3138beff76e1c2f99a149accebd097685136da4dc148082280602ea2d5e92dcf85f1204e741c0ef18ce362f6d4d95318568deeaf196dacd6f89b2fcdaaeafe0bb084b8d4645d1335872a8ebdd2e94d2df98a600996ea08ada2f335debfaf131bbb6d5ba1b6bbccabdc4151f59e6234ae5a6e01d6ce6a7c1040ddef779feb5ffc511446da150319e6cfdffbdc28c397c5e3acaa3ada89eaf84c7b96a36b8298d5e15df335e7da4dce60a15231ecfa93)
(br 109
(br 189
(br 121
(pk 8 25 0x2fe05670bdcd9cf9a46c1611470a0b93a788156ea6070e1e29bb3e0777f9209c28e1c6e28dba3d671b09c1b4b608aef46ebfa7f151dd300ae792bfadd1d974f3b27ac2f09e8c051bb6a974468ebb545d73730864ce0296c9be28deeb9f409a20772d3ef0c670705b01c8808c983938e7111467475466e110774c4b61547accb03096cae8baccf3eb682f51b3a371e86d553edf947089d3703bbf0e76aa80ffe7389bf5ef8c55575a7d9c13952ce4f816d6baae5b288fa79d2da5d0cf78ae8c997da63fe27f25fc8e186b2ee5ddda3a9ba370188f0e4fc58046d09e8e670bb7e18fc3eb08c9e72edc7e05eab3762de626fe2d5e79c07ac493709dffd)
(pk 8 27 0x1b4661b0a48db6f5d675904068b1e97a05f2de999c06da05e23e9b1779991397beb49daef5f52eadc32d2df8103a63fe3fc4e44c414d62f45998465bf38475db2d91a208d1d502ddf4721fc405f4c62dac9398659d045118e73384670e8c5eb129a2dfac175837da36d49932dbce7ffc4a92f3b59cfddf86e00cb6bd9f46d5531127fa5bdf4dcfd60a370d80d40b04501548bc8be37d759ad6e9bb482aab741bb7d93339b12db38232dbbd556e9baf41dfef3b1cff03218d223678b19c49373e857792a20dce1a8c120d4facc67096b01d9223334b6360908a27d11f4c22aad86a37c448ec933038bb4688d7d4fa9ba288e9b423aa99feafe17b10df5cf93e3fc093647f57f550d81c8676f330ca3aef51b2ddb87))
(pk 7 27 0x111ad7d0e1b5ffd9d0341c932fe7c36ef5547413da4fd1b7e4f90e4b0c852af06bac3ad76086ffca6128eb0eedbf89c5fffddedfcb0efd2502efe045ad7fd82df0de98ed476a4296587edb72d26072fddf7adb788e88f2ca6bd0146eab6ba7ddb2d965e6c2df2ef53ea6d3e8dc4666a3691b7fd883a8292ee5b49bb41bb7ccc1d7fa6d3ea6edb785))
(br 175
(pk 6 31 0x9db5bed30ca8b15844f6ffce79a6686ccca398866e16fd8e2f4dd5f92add1b2cf30328ff8c503bd28f698d269b7b882d3d69f4e6233595)
(pk 9 38 0x386ff79ddec2436c379bb4c4cca89ca94d88de779bb5acc93680bdc4ffd12745575b0c864f93e2f12278345a7ec5d1c12324def424cf385ff4c6bd77e38a33f841e68d49dba6ebd62993bbface09fcecd017514dd8aed7998ff486d70c96f7add51ccdf0c1381af08aba2d4cf1d67c4f56c86bd76b332412cd0cbb5e62f01208933344ebd090331537d224ca25ba6132a348dd6692619bbb77b6a63668096a6e08bfaf35784ca8d66c668d5ae2776b4d7aff690905b36cdac023619aaa5a031a89daed2ed097faf5a77feb136df8528eb26f88bdbef36dbc2666ed16af5a603335af8c00a6c298dd8aa2d37cd334414f80c25b46df306aacc4ceb3b8d5eeec5bdb55fc372d8545ad746ef311bb5c6624986d5ebd6989c0746150c92d6d42404a8239cbdb9bf6d245397eec019533bf96f26864410cfcc0b5d82a365bca2115ee27a4c49ca7aceb6b068559d876919c8f2c4db4f4cfa24c5a1871206cda8d9d56c7335780df17edb6f7989da666b2f4bb52db986296fad2c2d011c333de6bd13b0e66e307))))))
(br 100
(br 178
(br 165
(pk 9 30 0x2ba7c5f126e60394a498d48eab515d4bce94aa81dc93b7827a3ba9da5a85f5fefa573dc473f72036d1db4724d3e2589a22272f07a0e1a0124de74f8aef2426b9e3d9f44b0af20084d6d76a7d12e8b118bdc6bf81a03e116f4580c0a6e18db522de54e2cf828da2f4989c368654ffd61178bb5fdf1b92e7b4be132a0e60ec252e5f0d0a8be1f58e171b78c7a032a7ce9f4ca9319fddcc7f0daec2f8500f3e5e3682939cb9d4295f47a31140830c4d53deeff597b913ea4fc97f43c933cb9ae46a24c28e7450ca9eff1b7b4c55ef72b991cd3209a0d7b9e69f3eff0dc17a2c32a3dc92c45c6f380d9a01c340bdbcae199b0354715b5874a038fac9b083a577fd3f5f17183bcf01fc3769fbcb92c15160c92ee401fd037e24b71b0c5d294c9cf9781a22e345864960a571797c2f4fa4cb92701d9242dcb8d5c633cf82b376a695c9148585dabf9264fa6fe2412e59a0de1a2f8bc320e92c0d1313ff14999be51e1586103368ff3011cbe8defe9f4aec1506a2d841b80c6ace0b97a65e665c3ca3d84cecabeb8c5f6d648166c6a368367c5399185b246af7418adb5e1c3c535868e1f5e1a537f04dc8229361335859793ef206068db3e6685c6d13197eb)
(pk 9 27 0x34dad226e7f79621e59b6e1512149cc66a3cd642c3970dac34fa4dd492621f2623a85130ca60ac16908a42c380d36c99530e6bed6d19a3342d3c633702ffcc9a4e1862669fa5f1e8366587012135b491e4e2dd89cca7cc9972a48724c35752586427adab562bb4991352ca8d5594d460176a3af247953341bddb5fe3d64dc8a7e961d2662c55f5eeeca9b69210455cbb465d3e97de70342b87992e4540e6b4fa0d271c3126cd084becc5cb2cf8abb47390b17ac69212bbe2c50cd3c70c4e9f5da666689b6dfde0281cd61a2f8fd853590b0e836d11e53b908f9f2f14c9d3e8b9c2cd2a5ee44b93d27d522632e32437dc864144ee5d1e668524b4fa32e3da31d68fed05e8f09a6c6f13f924175a34cd51bdc9bf6b29727a932fee5c61e6f929f46f337fc5319734d4f9c12368cba6ece37b0e9f4cd75f917f42067fb1aa0da934faff0177b0e9b991976921f3))
(br 184
(br 155
(pk 5 20 0x17266f7a3abf84a0dee7376a1efd89c965324c8f4dcda0af3)
(br 103
(pk 2 1 0x2fef)
(br 175
(pk 6 20 0xa951cfde9a6ceaa7a945c97f5a6e0d19709323e8ecd04864c54f068bd472719b4618a954f65498181d0bf921566ff8ff4998f9ccb15b6f33)
(br 183
(pk 6 22 0x26c55c7296dbd4afda0d8adaa9ebf90b49de49e4855c6cd00d4655bc1a8dd4a974cd43dfb64b6ac5371973323ceaab)
(br 180
(pk 3 3 0x1999753d1d)
(br 127
(pk 7 24 0x2fbdd1d038bdda132cbb6ae4ab4b25467fcf8332e94628e9354b2546d25f270af765cd3c6d2ec9ff79906f270b67f8699b1cf884f18ff9f6689f4cff9682aef49818537768b72e975f1474c6bebdd4f9f3bf4b2d52ed3313a11b4566d5b)
(pk 9 26 0x1e4c60724cea1315b8d966d1799a7ff589d8e27ce66376d74a655bc4e036553d058cdf2ed018268cd752ada158789cd4f2ba9fadbdc01b98aff8541385bcb463295534993eff0d0c89f47ae1bbb6d565cab798c4e0353deeed4211f3fa42f9979919b560ce2a42d2a5031b59d79c5ea3319cdef3f320393a0d8a4c99755968737f80d522fb6aa794c55949f639919713bb4cc93c90037f92eb16d06b242f8ad499d9f32e97ba9e6947884554602cb1a89ddaeb6b08f9f6680665e658a7317e98ca674a512668d4e6c2da07327dc2b520a81f8a9e2f94a8f33ba6658af38cbcd932a785f0d06aad5967f257d1a60d2fff996ff668f70d17f4932d6159b19a4dd3c6aa524d9626ed6dbc3556a386ce95c414dbe22765888bccd0cb9ad5b4df5bb4540e5a6552bb4934da1e040d126cd1784cae2752b6decfbc004a5124eeb09ca85b450ab976964d49a5ddc5e75f187ed1ffd52d25f2b523d46f3fb6d99776c50bf63d6ca642d1a36e4acbbddb565335f506a78a81d7786d77746f2ec9ff17b1556359fb9)))))))
(br 163
(pk 6 22 0x3241bcf86bcd0f76cc9325ac546afa4f97d2dd2e64ca7d089334e293ffe8d06e465cd52e4859e510950bec4499bc56eb)
(br 190
(br 120
(pk 6 25 0x55fd6483af724ca82f592dcf11823b975dfd1a65e961ceb1a829af970a81893a31fdb4b95fdcca2b17766305d0f)
(br 199
(pk 7 30 0xbfcf84cbf64bbb7f9ac65d3e8d59d56aca0317cc42b4faaa32ac3c1d474cb3fbb447bfdda9f736dbd37478bbab5786c717a8c7a9f506f28b331fd8776a3ad3358cb80bfd9d65ae4b4aa47b3c46386f3)
(br 158
(pk 7 20 0x26ec67c930389faafdd49d54f1bf28c4cdcd62d1c32a378732fa1127fe4de52558dc338e180dfedf957ecae63529d4a6c70a69d30e7897f8556a3799b8d7d4fa1ed26fcb5ef72f302e589b1a856d01)
(br 155
(pk 6 19 0x9f75ae51e4ddfcd65fc497396a37ec9fe5c14965cafef2a324d8e677f92e6e32e62d34faf333)
(pk 9 40 0x468f17d0923102caea6c90500efe0dceee01e584612647c0b6d63af77582088f1695e6efea524c242640b11e492dfc8ec9b1c07102d5dee49b8b3f67c102f25722edd6c716f9cc918665f3ccb5fd9d2e59dfc8e55bc30ceeeb2ee375b28be048bf2034fada617563d0931b6957f478b41a4232e9f50fed1729f27dc77f657901b6acb8374fbfe656211f9992670c38311b85a49d975f45eed06e0d1ce4dc7473f28b71828067cf3ee010517f4c2f818c45017bbce581762019f4245c92adf72daf3776879596da43dc4e99bb0ea3192eed95e42fae449cfa6d47519084dfe2d0f42fa4d1e566e4fb288f09b967748a964dc649bb5a6e45fc39737d349c32e7f6cb1bdee2fe5a62134f9d61162bfa4c07033cd64c5fc4ff8168df111b95e5c2b96fd9fa2f8bb7c58e6756deff09b2d3ea37bb8355b258372137973ee4b64b65f5cdf4033527d720a9b9cbd6a5f8aa7d2580de751be2c3908be4dfef49364dc1a0bb29e7de7c32a324c37bdd5dc0d2a16e905c933a37f3c75feb1ca095ceee3903b29cdbf8dcf716dfcb9cb1ef7296fd91b97d1eda14f633775835f11bd7d69418e7177675dacb4b62d32e32cbeca0aa79951e2de831971ce6b28dd71b9d7eeeed0f1fba55bb91ee9d5)))))
(br 188
(pk 8 24 0xa6373a9914a6f7132916f167452991c3762bb949858b5ffaecceeb0cc2f81616bb51af329bfcbb86f39dfb6d3fd2dbb59d6b0de5fa0a8d7eea424d524b01bf4c39112614c22ba6da24e8d4f197469fa1bbcccdcb2ffa4b9678aef16c1bc0d09a0ea222b3b7f6d1b71c878f685f0a9f4542a8417c55b42ef9d24ccf4fbc0b1b4558e12f3b086ede632e3fd529f48a0d56d8411e32eecb5e22ffc6a556d78dc98fc7e322b0ca5faca6bb7fe932b3ac706eff31b2c7afde05ccb16c9d6712dccf7683)
(br 82
(pk 7 20 0x53fda48ecb6274dbcc5a669f15ff8fe5b51956f4694d52d2fd92c1db92e4280426b24175e60d074ad83bf5e4fd913e2b969150459f2e4158ea924d85bc89d9a0897f2e6437b3c995c82b32933fb695716c8f)
(br 165
(pk 9 33 0x23b3239c97e42a5f0559dc6f8a666c2cbd02d1e13f2e9480d929933fe85f1777e98d8e0264c3d3f1d105ee8b24d4f7e80b39c0bda85dfc9efdd936964c888b49356c0c17f7e67f38cf3eabc6d27ca36ab642a9597796489c963d152f0a7972c796d51f563692d5b1c30683af71b41a8f0a0a97fb459723d4f2583756d571b83af7217760acd922bce120afd13b2c069f7247aedaa65ff1369364c6a12b2e0dc96378f456f2f38a81c4e2f65b8c4981f9847b2dfb9456adbfc5da6c8426a54fa82c7380bcc54ca5af7d31ee051d679964ff9669e5a70606e65c12f9239cfd2aa794ccaab782bddcf2377b811b6fe36979477681d4f054b06f1b725ee0ef2e5f5bf9495fed0504a6ca99a65bfb9e39c5f5b0de47a1ebf8cb8e7258bd93aa14f9767887e4d5993fe3d21fb559777683b9)
(pk 9 28 0x21e4fa3d8717dda4de49332e9923f51eca15076989cc919224aa7dfb17b277211e5e0ac7334ebe5964b152f3923551b2646e932590eca5f19c134dffe24c672de793e24ffd47e7348a819eea7551d768b4de0761e49bf677763a3a8d2fdc62f956f1725a56dfa931fdfb2a56d4c792f91e72f3e8478c47e4f69e44ecd0aab77f07f069d432bf83a519688f2ec94694d445477ce2ade16b340cc96576ab6e3ff13622ad9f91dfa9f5789c8e0a2fbf63fe9996d024cb4eee0a0dcedefdbb5b455a465e67cc4c80d4afdacb937a5876dbd3ebca8c72e5a0eaa5fa66f79f79b2c96276d69932cac93379afe7f2aff90fa78cba10115261260a5935a9097f2a220a4fa3cbc42280de4c9cadaf79932f69fb7bffa9e6487a17a3cdf9261cf4f5294fe79ade6db905125ce6ede40626c1a9f2d2fd877fbb7493e47a132486347ea4d37e7aa11e17cc9f3f7fe65e6e72e17c65deed3718b433e1c15c6c9b92ff9bb09cbc068d0486a971260be74d85e8405a306b5d94fc965a9747d5335e637c1839d1e26d1eff0a5fb24d46c79bbdc4e9f47f79db56599a8d7692ccc05e642cf))))))))
(br 178
(br 94
(br 121
(pk 8 22 0x17dd61e8a696c0a6fce178a8565b6281b97055b7c85e1ea7d5797c8786e02c2f1aedb4be1499f73d6bb17a35cbafa934155b7b8d47fb90bfda4b62e65b25b2a77cf97a6e053f84f2446cc94aeb2ff32e6a8abd6c90bee6e5c7f0525b233093c722a8f08fc525bb9157789c9f667fc5feaa7d46b29937272f3223797980e8ca33688d3ec9047ac03992f266bedc77bb6655b29a2c268d5fde6f7331fce6a8c4ee35c885a36ae1c1511b684d7aed4dd56ada9e534f91e76f1fcb9053b7a6e22135ea7d7d15c57f98aa90ba9)
(br 183
(pk 2 1 0x12e5b)
(br 115
(pk 7 29 0x8f009928f4fa9e9f4ebfd22c30717852fd2202caaa5f0099796d9308c29adcbab6033240b527f15faba4c98d14747a125b46b16dbc0123c14292f9ac8426eb6e80da5934692db12a1566b725b0152364aa99d3cbeca149fba54735a367db6fef1961e04acb97cb99f5b414ae0327fbca96206fb8d7c7323be7d3387)
(pk 9 35 0x110996c014790e225356d56daed4fad29b8f5e556e546b74c8ab241a32e668d2177989ff3e25b25b6d01fab89d6e3946fe9e70a9b9a6aaf6e55e9f4230c889181d9565dcf96de77f80d4f61dba9b973551aaf5b99b4bbcd41a4b6bf998089d1ad2ed4ca6e61ea834f49f57a991eb241a6d3f9fa8406bce46c56236bb5371557a5b06a3d16db79874584b7829f4ae46aa6d07690913387b9018e79245b5972d26b23cc52d9ab6de05c5cedaff03811e9ad6e0d4dccc0d62392453bd5c8ffd088d5dfe67c55354585266ed16a99a304392c1155aa6ea3c50dae57a62fd46f9dded29928dfa96c49087bda87999ff5202b712ec132e5f0597bfa528789c878a892755a856f4060a43ead933691e650d2cb8ca06b5474136e4c5562203a3e7e5b2e1afe4782f68371fd460542c35db9b28296b54ed11ee71a4fe1cb9768c67fbcbe27fbedc53caec38291eaf045234f8cba8d7d13bac0732f7332f))))
(br 82
(pk 9 31 0xe33bb834cd15efe99158b99b4cf5cb60bc27363d4fa73aa12dfba58ad3224fd9f2115d320e7599bda4fb7a32e23c4603e4479721727036bfb37fcaae379af2ab585f46259fc09d5a99a0e888fef76da9c3806dc75cfb118b37789b4b0ab2447ae65beb0bf8cf2e351bbe7ca39f4ebf327d75a35f15fd3e07335e60ada623cf7b970163ca6e36381ce6b9799b415476e3afcadfcb5da3af71b76acb82e9d61b8d5b0d5ea502febcc6f5fd0f73c7a23039cc735d7729b21ef39f66477939db570e2e67d3fa4c7faba7d13888fe1232eb95eafe0344d628fec4ef1c375a1e9f4ea426232e31bded2e54db6f2ad18c949853689375ae4ae9f484290bca657068b5692111893ed6d0ad19ac65c2aff76b4a9e1664b910b498c6f4e474d8bd4f06e24c28cb8b53b7b15923faa9554dff5213b25fa735b9ad1d1543c7f47952118ae5edaa79537f052593ea4cf2eee11a3c37a7dc508fc93976d4cf5827fd0384f72d618ade5ef8639879aec930dc99ff0bccbcb65f)
(pk 9 38 0x24ca93a3a731bd7f05f309213163b15f151b8c7f555491e3d6903834233ad523d1fdfb6dbf25fea30f5d73264b4d52fe73b14be6d3ac5e02e35191e4c888db92237f8e7629885fde17f597c5197cdb5424fac9cef667e868efb74b69f2573580196cea995e97d7fb92944bb99f472e72e0d6d17aa5eeca63e5dec73cb58dacd4a39dc6c55cebfcf88f5517b8c5f1fd72997c4dae783454dc91e62eb17d5e6c519c86fa94b64b7d6bfb054a5fd2d320d4faf332e1dfe6dd55463f9e65b1b45e23690d9ac73a9f325ba3c77dbb324c5b834c554cfcf1bccb74b316efe28ce4b7ef4d8feaabf818573e8da70e9726c9977a5b7584e5e02a28658b7a2b1c3799541b4a6d5ca7c4dd2cfa1711e23fcb344ccfaaac90da9ec579bb5cf7798926c17e8bd6e66a323c5f3361e3c99a4267ded387)))
(br 184
(br 94
(pk 9 42 0x1db52bf9180a34be4224cab2ab6da571470690cc91e4eeb57c263681b6de36a9bdc9b2d53c36ab09b4789d4a2a02ad80deeef991096926a790b79f24bddd26437054bffe830ae299a6e08d32f9a9b22a508f262757d16137b80c877f8daf3aa53738e1ec752a2c17cc8182fefc90909a6d2609b32f41791236bb216e7bc80c8745b26eb16aaf8d426ff0d6dbc24c57acb58867de098366748ff43d4709b0a4e8c1247994e6c94759d43c6af724fbde4ae9b94f00ffe2f11105ee55e57d09319929362150db48d58a9bb1e5743d36d605dde5a06f180d4749399156e98d8a35a95199cf9e5167932d33fe661351aa55673526f7529ac5a7f8185b360756d37c385e990bea5daf72a59834045a1265c17d26a2c89a4753fc884d549aca6734e5d925437d280ee0cf8e181d11c49c75955b6d1da2b87dd0bf4f7bcc849b6f58930a4ccd89fa91538e6dd698611d7d29aad9436dd41a9f0f3b6f449d18da24f0eb2eeeda48746b9e07794f969fecc7f97d369fc523d37b905ac59d1975f46f01336941b15eeff358936d0523fccb94d9b59e33c0def4b)
(br 88
(pk 8 29 0x649a63b7baf297f00cebc21d6dbd4a151be988b0a94d666a7864a88f7f88da6a51d02b4cc60767456022fb2cd88f69a112647cdc0a277cd30d09824c37a362267258a69efde80c847eb4988c0602f735835a7ccae1cf24c07fe47ab601f984d5332d22202664e4cb340f359be4ae8b17a9405a6ca79514be8e84a61a6fbe1301bcdb6f5ea6ce6961d7e77951b9e931199a033995cd60247b4968fdeb658a989cd1a6b212b89ccd6798a69a940e620d127327379ff0be840327265a6ed55a0c877ba9516665e67bccae66a6db6f0984e66e9ef19a13f7e1cff778a05b2ffa8d376dbc262ee3505df52bc8c6f462a6e5f519784bdc1af316997)
(pk 9 33 0xbe8b698ea7d450984bf6577ba6c0e6651428cd12636953251ea05b8d1d19a47f6f5909ac1a1205e4b548ad16c9864f34cc28884fae6c54a580b8ca6db7bcc26c9d22e51e5f8bca6028dc84561e4dcf8153e5f108a9ac267553de69b52e1c4f97d5c478a84b8d7a2303b2d87794f96ef82fd49970cbe9838f8d525fa2c281c479573c3a22022fa8169f0949b0e230682496eb0cab8961966bcf7c2f99716bdc70ccf69ff97a4e7f8155b154986c23dd08f6a24cdac42ffd8a5ffdf099fe2a040b4f3fc637a2d54792f736a5a319b17ada6379d4a2d7fb593684df4785f7fe93c9b67c478aae5eeae02f5e980bfe47b9ed26231878088a9a2f6f9479b090ca8de45a9f7b869d649f989335b4c32076583425fe2373c4ef3bcb340549dbe2f6d0d7ca8dc62ed4f776dab74cd6931dca7dee9b79e1c9f51997993cbac4ec3865ffd1d047d30c93ed6f7015299a7fb0eafaf432354752603cd8452c26db791d2d0a893c392ccd16af45e9bb979f782f359ff16fd32ea4be2adb784c24992d2a78d4a4cc9a45b43cc39ffde172131a7ccd2e5992c65c2f86b4de64799e9b73)))
(br 208
(pk 6 25 0x1a7472afd6152bdc0e4b399ade55f14fca1bbe95ea99a230117d1556d9d6ade1bca7341cb6664dd9e24c5f7b80de58e020e95ccd41b77bcdfa91fd87)
(br 94
(br 163
(pk 7 30 0x18a2ae62d6ec3d4f4a4b9ff32a13175a7c0e8d55bddcbf5c997fc2a1ba9e39c23bb4d28415cb92752f93ecc5a27c5a96f2cd85f060238a54be62e9dd1b024cab4e57ba7d168d470d4f12dcfa133009267ecb6db7a9f3615ed41e2e3c69426f1a7148cebf333c6939ff92603798b50fc39dac7a7d7a0e8a852bebdd4f0da7d168462d9b3fd2665f3674738df32694b)
(br 155
(pk 5 10 0x5491a7efe8d21eaa8f08faaed75cdc849b2a62dd)
(br 196
(br 165
(pk 8 31 0x2e45fd9d1341d0df97dfe39c5af7b91972242c1124d4a2f5eb6abc9d5bc91b408f4152fb9713c7a9f487197615c8da386f79956fc8da0e818bdca1a30b16e46d2fa9e9929ab664851557e6c32e9f420be8f5fdfe4232e3d01a7d4da58ed4784c254a2794d0f7bab64b1380c85969f455ff65ddd832ca865935e2da5f25e284a7c26b7ec9150a97c5eadb0bc82fb6e5a7d1edca9e17e64a9ed2f143aac25b6ff972142fa17760478ab6a7d4c97c064b9b53c5a2755b1d96ed7f82869324ca3deea78b57fbd1971fa5f0be549d4d80c96279f34c914dcaac32b0fb4bfa1c116d258974da3c7aaf63c2febb2e5da73ab664ff89f6dc5776932306472fc188ff3)
(pk 9 33 0x27ce30a42f6b4fbf40ef3b2d5b5ea8de4b48753c4def5945aa7a347a025356de6d2b94fa3dee28de761d4f7bb2f2e9314747af4855276f1bc2fe75ddb74ab4abe27a942ac5b925972ea695326f32150f7988f24e7c49a7d72ab79b492e8c999f464b5b972d61cfe3f53e09c381e6d16e34a52ea3aadafa9f5960a8d6d0b52643af45f2766465c96c53353c0c4985a49bcebd19746cdc06c52e5a4934fb364234cde7c1594354fa6d961b1774164dd1aab5fddd9ce3d5cb09082b4b1595c68f2e52c56dfa565c5e3d15648e76bb677dc275189b159b956f01ecb94ca3eed3ed21b35b297d96c38b53e85b724dc099b956156c47a133b5617c6c96cb61dee6b69169e84997c0cff54094fab6bd468beda214794cad82a4c47f9bdd4f233140be8f9bae57d0956de4294bcb8d3e80d5f65aa9f1ce66d24b61d1d6bb7b965cb40446f38302a9f516a30109afd075872fb6846a906e87808aa9e3d64a4d7f5976923b37488aaf79a0c845a32e4dd2ccd8bda06ee33bb852429bafec9a94ede2d01a2c26ab627db9aa2abb516da9300c5fbe955dd808b635a44ca4d728f1270617c34c932edd2ae50be14d21197dc637ab6dd1977bd4bcd8a4b33ff))
(pk 8 36 0xbebd7597e8b9b82926cb6751d0bfe592e32ade6376a7d5f5362d1ad73920d7e81d3eaad9687969e682bb4842beeca2bf3c11f37d7e704ff9d7e49f67c7a24d3e06616c465c47de88f4b519fe49e1c2a9b97eabcc9f233ac23c5415b472af5f4e698c378d83f2bb0e480b9e878e7cdf192c2f10bdc9260a2deb2ec763daec5eaf5fcae4636838a56dcb0bd3fe47a6160623fcc75a4ef4fd0382b2de4069f57a1a4744637ec446dac780d5636d577615420a23cde0188d4f152755eed16f4a50f63c7a02eeefeff1ce33b7f0e97ceec1a2332f2d82d36d51b52ddc99b0e0317da60c694b1b5c736c910812290abf89342d1a55ff4fa1e5f2aa6e7d3cf8f11e150aa3d8743da4c675aa8e9e93e06126125f25bcc140b7acb36806071b62027f))))
(pk 8 29 0x1370b7d6f37784d2d86caa3a620acb6aa75d1992141b6269a1d96777df940aeff5bcc3662ef4b70675f19852d260b9ac1a73118fe7697f150963c9d7f8bba8ddde511fa51a217ff7996a8d31b620cd48e19d784cb2450d9bbbbcc4fe24cc3a706553105da57f51848e18fe69fd9b97c11ebff5e3c5f01cb615df3377e533d5223e6e6fb59542e070bec49b8525b69869d7063f8488ce73626e5f570cbfeef79ef86ce62f33d8ea332cb6aa2a4bec47e97d2c4b022d32e1ac14367347b3417e8d3787)))))))
(br 127
(br 166
(br 102
(br 99
(pk 7 29 0x264b55bed7fa7e8d658e3f2e45b45ed16a8b7f950b56b4741d0aa64e6837052cd09a2d7242d6729972145ee31fe9333a8eb8a3a4d05ba8bfdcab60a8d06e533a99a0eb8c5e5dc24ee6a9440d8e168f9092cf6d2ab)
(br 153
(br 187
(pk 0 0 0x0)
(br 181
(pk 2 1 0x4166d)
(br 180
(pk 5 15 0x16eff2a39ed76bddbdca86b1ab711a164696a337ea18ed46b9aad4dc9538e3981bade2f)
(br 94
(pk 5 14 0xcd52f376b265667cd7f79dda79c8c3639db80c49fa730254aae387c862f)
(pk 9 31 0xa28e637d48dab98b788cea6ca9adc3655aecf884ccf13a6636a1494c2eb989d79cad1b946dc496e2a26873123656dba8d76837f99513ae61b552df27450f825c4ab605dda5333cab68aeb364ccf4584d550fa1f690b4584d2756e1b5fc1b9fb1d0df930de868d6bb55674ce8afb87ea4dd56caee7319a1744e6b2c5d8dbfa7ea1a34bb9ff5f07ca229b686c7a571c613f5987c4d5f638eda9a394c99c98e636357506a12a9fd16abfadd5d318c26f57dcf05d7f374a909732b17601c16fc0396633cecc1fc7a239b0e4c3561433f5cd32c6cec45892182d9fb45574d97f98c3212cc8586c3e3565b263d57c8dc87a63219cd6587c36af9c8f4e1510b1bd4ef9a975471055f64c6be6aa36d48eb8e3689a2ee53088abce646d0ebdc1b485954c98ce686bb2f39471affdcabe15c73fd997f1b18e661751b7129308dff56e5431ff99782a67bb5931a97f1da6f1fa1773335fcacb7f398c361573449da217e62ee8d02fb2f3d1433d9ba817549f1fd1ab2629d10209a338b79992cf43b917b5993327f40c3b56ef37f85cdaa27238643989c5b2debb8da73fd02e01c21f227f9dddb9b4a3e6fd0fb31e1a82377249a9c5ecd)))))
(br 105
(pk 5 18 0x93499151446430d83af30199a33ba845ec762fef3b409087d37)
(br 120
(pk 5 22 0x2a23ed3aa7f474586ff721a5d35d49525abcca9ff0d98fc6bf8bc849654910533)
(br 97
(pk 4 8 0x2627da013b258bda4f612e3)
(br 111
(pk 4 10 0x1448e58284cc6e317aa8087ccf)
(br 155
(pk 5 16 0x30abb3786ee44c241b9916a9b973058262cd667112659242cb3a82a4c96ab)
(br 121
(pk 8 29 0x1cd22c764908fd3f4bd4708cbe750dcca7e3795b2dbf04e390c6d65899cd5347a11eb86d6e6371d4a2ca82fccbfe6e778edfd4dd78b0b0da357f3d1763571b3ab6ab05f8dea812a38bb79d5d61a9104862fb8c445dc6a77ffaa9cb9522fb266735c08d4c7da77ff94c2f9042a867f9da2b4761511251f8c2b56655609e3dc937266e7ccff56d92ab6b84dda15aa6d799093a5ccdfdc2209a96b0be963bcabfd92060497c06c97b9bba346ab95593aaa9b85)
(pk 9 36 0x16ba55f1bee51d0a97d967fb3abac990c1d0be4403f17dfbe18dea2956f00b4bacba91103f64c16dcc02d822f8de15d7a228b5ffe8a31bf66e734eca21a4309804ed7f806ba761b1e98c6a7f8ce10be15a921837855f120568f5222ce154332091dd6c15a385054ec5f09a6756da45ae3804547fd5117e64ad4ab60a5e4c91d6488ce6ae5968dc1342ad9b7f4d92156d3f7f87e2654756a9fa3484dabfadcaeb99da4154c47443b916a22c909aadb4e3b5d1b87654ce94a6e4dffc15da3e16a6ee1f4758f1616ad632d4733d4908172f35f1826129629b04369b88c140c234dfcc46f720deb93b1cd1bcca6e42ca87de64203aa2e488b917ea56e42c5bdee9f805735d0df1bb1cce54991b001735747ad26723ff964305074ea769a85f4b173523e054215f34596e07deab)))))))))
(br 99
(pk 3 3 0x19cbfa4d73ea7)
(br 120
(pk 6 28 0x1718a7de6351432f389ec16b90d8f16fd5fcd7994d81c70e7c7a7b0192d4e609697384c26f0a3cf81c258d727b2580d5dd1748693585ae752ee78de27b04723d61718348870f2c93)
(br 111
(pk 5 13 0xace1cd9cdae37b8d3e9bccafe0beb866d62a355b3ab983953964fb199ea7)
(br 107
(pk 3 4 0x17d32936711)
(br 94
(pk 9 26 0xa96b087d365cd482805094fda153d79c862f13fa94daa9b4cf1bcaa5a4df79322d77d7c994fd555f4dc7de600dcf682b2c03968b513c14253726ecf00b4583aaf93f9f0fd3811768e736b240ea7a33e3861b7982927ae6fcda234dc14254e8557ee06a7bcfe7dcdae1f558490cb9a94cff8159f90d4735852ed017fd4ae493e30255fa2136d7448a34861f778a92dc6df833f160d72ecf90aa86fff77b087c87471933f5bd3804e182bcd97a49f158f7ef9f8f238487d8405e7054d90b4b32a52c24cff9f996e93f5b842fb45485a66437ae5047a396fd96553265b6afe77db8297ee91a8e1856b53bd1d0e8935044fe911addc60d4e9546c39e6e264aeb864a4d7f36b49575052c931f9ff1a11b4a9b98566c157324d3ea226c12026f216921b7e21c58e67a57f4cb0dc016cb24d470b718124ba6eaa159f94c03fe4f9a90c37ae3927c34649107a9007fda598b99fab099d749ae5c6aa9bb4aac295a94f3f4dd323e5f)
(pk 8 28 0x7f8260bab59f31f261345dc612bde42c02ea09ff4687c6b722e67cecd3af5245a1136c644141dd4bfea80526cb258c74e3f5dee69b3bd3ec52111bf68dd3f3860e1abb5ba98dfdcd51db3eccb9ab3bcd4351f3f6349fbf81c1c3efcb055397cb9379bf33a84e622f3051c31a85671cd876d62f8881c17f3ab72a7b83e761305dbf719c32e75ea44f958bed7498d66d5cb05370e1ae5e66d12e33aff8936fd8e421f7ee589f309d947b927fdd8e9f82eaf89719d444116d7ec17cb09a6cddcdf320f89f959f53926cf01c1b4ad32b712eff12234dee473ce82e633a91782a3b2c5e1324c454e3b2d)))))))
(br 178
(br 149
(pk 9 37 0x795c8f48ebd8171cc3aad424a6a91e80a2ccdee7781deeb773f34436515763e7c1ab3a747b148f7a96b04fee4f6aec8938ed7b3b7d79db94142f9ed468c27f32e41be8cfffc4f152734a58f76cc90a9eff51a0c29217371e7bdfe96193de8d55b2b399a8c85a5e6ff2587a155e517b3f9de779de4ee5da49f94fca6f455e1b217982a8dfe09991795049d1b3a7da41a7b2762e17c797b53c5547608f63624c45dbde60a27ef27d921b0954dc84753ead46f1ad153455738f75eb92b99c33912705ef068494d46aedee2be3c734b7fa2e053f9ac4fc25fda7f64f8447bed08bcdccca2c7f09c2e4ca7ffe3981e3079fdb5860dd7d5fd4f0d9bde6427305214c53da39c8771e934919945b1eca2a837b92db49f13f6e1bef4581d0a66e30ad1c9f0fe154cf3e64b2e68c4cdcc5c5b93ff8bcaeafa5)
(br 157
(br 94
(pk 8 26 0x193276640d14dc272f2669ec7ab635a990c873778dfe0a5fe7f14e2c7bb8c26f3a6ee5ede01a390c871f27c89fe8b36a4c27f37eead852a7add726d2e665fe4c87c9c9ff6804de49950558e19271a90dfe2f3b67c87ef07f150f9d5162fb924c8769510a3bc1d997f8067e2ed372194ce70f6d0243a9e09ff27dd49f9a947273de6e4329a2ff412149f093d02b72e3275372763d3e933fcfe1833e4e927724357de72bb8ea932ff5fda56e530a485368eb08ade8b7190c02547c021a07bfa9f778aded865771f8bcaaaadd7f71834897c73098444f120aa51e8a6932b90e0e044be4a41b82c2421b099f79cd611e363c3d216aa930513f63fd2130468ae62c4ff25ca7e9607e6ca08bdac35557c144f2bb8c1253555b888093a95161379af)
(br 69
(pk 6 27 0x5c87c24f4ae8e91de3639ac9d738b539a27a9a2f57e121d3e223f8ae09498af72072f83415c2cd4da2d3f)
(br 100
(pk 9 29 0x49e532124667ce917642cea60d3d8f3e79132b9e695c635258ec3b5571844bef7707099ef528a864974f09498d33e70c69f2cd0932fbdc24267364b1d55a4973f0093386fe7ba7eadaab5876123d64ab6ef55459ddc6a130f92c85afeb7693349c272bc70c32125f7ec7a0752a9e2f718aa2da42fa4c96668513e9488d4f0fa6e42c5dbfc0eaf05f2690d430c15f34eac57ff908839ff7f0ace18a0938e6ff9f97c99e31dbd8760a2165f1792c267b6382bfa70ca555bc7b9db59ac39fb8ca59f26e2cfd9481ccd0b81a852f9fc573083eaa999ff716a0b556a8b13a5370981e217dade4f8cd53c326a577505c14f129f2b7ffb87c990fd6ae309b092e946115cd547991569358b525b1c265fd6e2353df115638292c7d1602baaaa4cd27bcc89271d4543e573be2da58b3f1ff3e7fb9)
(pk 9 41 0xbcf36eaa2b5ce1f2bb4834be159f1b70688852d23b5fc245ef60735a2d3679138993695815fb697fa2d921f1b405a6edca3838f2397c2fd7228b72f950b7b593e690fb683eeeefd8adc82e5b4f6476e2b216ff0fc573ddce1b4be36f877f17897097bb48a87d169b2b785ff0d738560e49b8c577b4f87d45d56c7f1125bf64d27cf6b9c70acf0efe7a06be4be5bd1c2bfd1d41cf21f9ad8ed2b9fe4706f0f614e9f2352f8ff8a0ff1bc3c4c8fb9a3bba37278fda9ebf8ff0f6489e7865445fec55bb981edce577b0be76279ad375e153fdec6a8b039ac969b1d85befe4db4a2edc3709e5da438358e3fa3aff35888a89c96e366836a4fc9e5faf6735c63b4d89eb93ddcf47ef939b15735dc13dcc3c69f21a796b17237ab6d2c5b6290eff53582535b9261385fb1a89e220d34cf91bb03ae757735a6dc64b66afe3dab98697025fce1802769f7192d85a977e91bb068ade694ef2bc2a6e17c7db0c4f09802ff4dca6354593fe8645e43b1c440dffa22af45f094c2f85267dc3e54b94b01f0bf32c98b52745f090e5311d261e312dac2b7b1ac340e3869b4f85d3f))))
(br 88
(pk 7 32 0x1e449ffb08d544841a7fa188bb7ed1c32b8542e150a8bffc44e7d1bc3016cb16d8f612dfc846e71597c1395a50be7f7b9faa53b4984c6751120d3f55cffaa4dca3f7a100c441c36694ed55ac351f0ab3664960acbe04585914bea78ac8614bdccde6ab72e532fdfb3bc7d37b745d468d6c8feaabf84b8deca59b69)
(br 158
(pk 6 14 0x34d19b731d8be39a5c93a8ff830fdc9fc746b7994c930681ecb9e7018523a7a39e9996489fb995d8de8b80c5e3b63e9ccd)
(br 159
(br 121
(pk 8 30 0x11d9f984a2857b68b264ea69fe86f3b1d4f13f9faf9ccf5e753c862a8d57d932fe5e1e93889d58e155c8109fc319e97023b3e572bf885bfea973ee5c94e7e139a9722abf9cd55b412530b44ffca79786c2d4ba2ea6a7ec9b2b1e8cbe5153dba8d29b1ceaf7118dae6bf84cd617caa7e84a20e10b3dc9cea070a91a2caa5c86c7099acecfd2e5faa2809390ea5d8486a681cea42c751abef26ccfd28fd39972ce5f638d426a503b29ac778f06d02afdc81c5e429f657344f14727e3146a5a279179adde27a9ea5155355f3d1a88818544ecd)
(pk 8 32 0xf20dc5bd6ec99d417638bd945484673dd6e1f6095dac31a852ceaad90930f936437ffb95187af605cbc2706e6d04553ca9e509e4e6c9adc5bd8e1a06d342ba2f3ef707ed3947b138342829071ce6cbe6b3fc074d55d3e765c99d5f15bcd28ce11219fe3019a59a1a4f25f2177f699c1af384d8e60bceb90217f26335e5d53f3d8ee7d4f6532938231d49cd99bbf6a7bcd4a17c4dc9ed9485466680c350c80c8424eced2bfe21e33b4f69fb480c762a274d910a7ee0e3c95be27f9103909b454cd4db8c6af30189dac7951d3f5197db0db22ec175280c7a1db647ad86a32b2fcce617951a96e5c66b3342d1))
(pk 8 34 0x1985ca7ef2fd1e9533a267f21b56a43ae4cd451e9cd13d8fff4994e865ce129e2c1a14ea3feadb1e736dc2928abbf4114a78f77398641aff23a6b6e5f045657eb1fda5cc5c17d446aca08bda149d5170dc3c034be8b51ff9fcf93e53e8d2945da261128a19c897d1619b90be5ea5271267f983449fa4e7c4fff9a90c4f333b44c675712670c519fc241d28ad88dc9385f4ff1e042ac151d22dee5063e4fc2b87ba53f9f098aea35f671c334e127c9e61ff0a8fa944e84a7f305f51ff214b288be0624cb7c2cd0be9fcd828f92b86d8f65014fffc4e3d2fb4bd808a2f720aa38e1b397c4f1a90a7e33cdbcc96273da94cd0b9feb9099ed3ea7068567e51a503909d93fc7))))))
(br 187
(pk 7 37 0x1563d1bb758a8ba1ead54f41ab675334069b2fd922f6569216ca91c9f8a47cb446f0db0ab6dd63ca2cba4d3daa529764d9194bf179576a957344dabb4362362ffb1fe40bee73f6142659b9f3febc519f7b291fcfbcda36f518962f9b4a60317a6d92679eccb3e427f0f7b99f4fc547c3dd7a91d46034d90ef9da435428d23afed27f6faa8be25c62d)
(br 157
(br 100
(br 196
(pk 9 31 0x178cfdddcfd4a4fe7d8530c23b3a2d7edba5ba7fb236f0aa6f24c97b25ba93f1ecbf8a15bf83affcfd4c09baa7c2fec8b536847eccbbfb42dad87b4c9ac96b9750376cfedc68b528513efd8b4a64267b73fc14eaa2cca357883762a950b057321ecaca393db9ff7d08c6a94d92d5fd16c5af27e6d42b647393f8de6e4fd8a2a6ccdea85f0bef6b92169b9b5dae33355b213bd2c554b48e1336e757ec577ddbf4ed9bab533d5b210e19526470cc8aa7b0ffecb2d7d33aa972dabfa91c2232c8af1233686d8dca8c754bfcde7fee47448a7684b91f2016b1b780457b212e5c8a79b756b3e7ed8fcf2ddc17f64e18dfcf98ceaf3a6cd60213b908d28478c14ed7f93f22fdabd9acb04c7517e649cff4b0a0f9319db3e9b29b14bc51b3f2faea3d7182bd804b9ef4bad61bf6bc55473afaf733a91d8a237f82afe9d364639f92c166fa4f72aae66e751dab6420a499b45a7f)
(br 158
(pk 3 5 0x9b9bbbd48f8a6d)
(br 223
(pk 7 25 0x5153694b6aa4733bf6dd5fd16534fccf13f727b15d2ad9b2b9ef32db2844bf2264f76e9fae51636f33dfb09a42ddaada6c4716e7b15d95d956d3e2d29a91d96fdafe5bc5cdbcdc7bb49965f0145a7d37c7154fccea28f8961dbd84c245ad2668aa6d48f5e0566f0ffd1b45dd5e2ffcbf63755)
(pk 9 31 0x196dd09c70dbf7e99d7d554fe65a54f3741f9f62dc88db9669725a5bbd9eeb7f207ec79f79c32d76a398b5f05c573f03932cd26fba0acb1387b9683fd9008f9b3feef550acdbcc79f98eda5bd7c0e2f62dc93e6da4718e27552820ffdc4771876964cbd896935f9fb6e8d952e1f069264b71889eedd7efd1738efd9b96e5f62a91d54b78f70fbbd32bf056e8bf1b9b20a3b523bbd1b80b8d550b012193aaabf6ef35afd3f1a9268dc27720717bfdc64b3b67c4548ec50edee8a4756eef13b65e62c7c43e223b24d845aa51ed9b6e9b8b70adfa9585fa36f35b64059d230bf8a8dc5556bc2a6d27f7217c1c85972ea17f8c9f9b55dd9305d7f51e7c9f6b7790fd915867d25c9ae7e2fdb93f28f7276550f96956bcf6364a8a7dbfb9b3375f5292df3afd298b49b96e548c9bfecb78dcb7bf96ed6429faa855b66451c3e76166c3ccfdfb097682adba52934d529bfddd93a0a2d7793f2fc6b9b16bfc9b220a461536f3d936f79be284669b9d913f73453be91c9b96f159aec9c2fd78df9b7a1e9bcc80fcfccf559b56c30dde4babf523a64562757c6e523a17d6f))))
(br 70
(pk 7 38 0x4950e479a473f697693fc78285236f731584e7a0d27c466d5e368e73f11c2a6d1b7828f63727f372e53f546d4dc1c4df7ee97cff4f9fc232d27d8b161304a59363ece02e2b78627a91c1a394db9d298c9f36a7e27b046a17ee5f163a942627f25ca6df155052fcd6386c739a0d03a94c68b65bcabb7cb9dec57c265b3476d9)
(br 94
(pk 7 18 0x7458884cdcfc935238f4aeff6ebbc1f8283e639cd1ecc84dcd540fe7e63eeb8c9c7f15f145e9bb938f2c22e7f965746e129b9b43e3faa9978a2acdb2d55ee43875cc7f3bf172d3e43bfc7aed7bb84d1767251f74ae0747ee4dddfea7b9a6ece8fec55ce576ebb4870f852f8ef552f86aa54595da43e16bc3d5ca2c4f1a8b4265ff9029fe934b)
(br 174
(pk 0 0 0x0)
(br 115
(pk 5 29 0x51762b0ca9ed2c771abe17b9cc267bb5a2c1a434f81cf60b8e5b0c70d4a2d64edc05bf)
(pk 9 28 0x1eca53b334967780baec70cc68b5292c7bc20fb358a3dd239aedcffeb788b2f9530b3585716fe19a0a8e8a9ad8a49db8ed7e30bd8978a2dea564d16bf82a3a2a6bd35e3d88e2fe7c31c6c3e6d0fc9ce683e54c6f20a2f71a957eef45b15fb6fa7c5f25dc83b51c5a126ae317814eebda49966a2cd656da5fe0aefb91ed2c7b9f1b4f69f0cdc3b2bf1e4cd17e164e9710f27267c9c30cb57ae54b9db1e6548ed20d4fbcd2db8fe0be578d5eedd9d35afe2a579da953e87ae77d54de17c5239395d166352a7c042766ae4238ef71e708f8150edcab6e31d9ec16d3ea47116fafedc7f4dd56370be3649c3e1d852e59a9f2bdec6471c6996ca6e222f3d93a91d7e0535ebb09ce181f6905c2c618d5e97b704f6e1a65eff744c9a414daff7ecbfbf732f62a17dc9fe5a36997de763343466b195f4b6e6ecdcf33e3faab9815b345e225321642ff3d8da5f4dc9b850f938e19734a2e49c3eada6f8e13b1972a503b26439262f1da6e4b6f864457e2e49d4a7b4ddbf48e296e4249622ce854be7b523fb8a5008fb3a4e9bb7c1487523b8c44a67bd2258bf1652ebb06a7c2e5ca7ccd39))))))
(br 179
(pk 9 33 0xed7b629d4d68b1c90ca6a521d17338a796fda768bee60b8e794cbfa65296dcb7829c79f291d72c7336595d8a76f56a7513dbfba053ddda9fa202a77b05fa2963df98f6860a4eaa78bea2228ea647a0ac9a951667af16ef64e458dea3b2de713bcc4f6f9d5f14c90e17d992d4a0bf447af645b34b979d16e637b75e59d6ef889cb02d7d574e6a94cccd259ec087ba3abaf3e485f4328d794f47547511ccbe0e88c292fcea4586eb86d761cd9cb7b756e1129ec50da7e8b9f053e47f6e93f6ef321dc9ed5e3d93b2ccd6fd393e2de8a9fc93e3fb7cac7a9f8e4c68b21a968bffde01bb967391db543d8e13416391d32136d4ff0ddcd5d768e6cd6eb6417bd5e124fe12a93a8dbe54069b09b0cf365fb6454974cb2b05453305dbf63bf40299f88059a0cf4e2ae6a7ae18375970dcfc2b867c669b0551c70e944f6fb2c4e4b01abfbd098bc61f)
(br 163
(br 100
(pk 9 29 0xd91ed3e338440de7db25f46e6cbbbaf136a2f81b4e540697c9c2f81893669b59b27c5f3b739fbb44fecee9f136f14542755f415963e25f30865e7215c35f437658b50199a27c3749ff8ec2f81798d92202b05e7f282d3f334ce9de601134586542b376e3986fcdbca97c76caf33dd50a93fb71effc7c098117f1d4a2d13e19bdb0f6299d96f37330592ca42c1d51d96f30986f365cca84bd393e3e2f259452fa6edc151360a9e42c1d65b154a8b038be933de373fefa1579bfea873b70a0bb9f0ae2cfc16952fc1d6d5941746edd6fcce2362b2c145e4b5f45f1d87cdbee4f7147116509954fafa936497e8dc3e9b3dd0b1c42caf306e5dc2fd0ba827d903b6e2a879bb1b888bc934d968f62a17e8e1f528b7221f3b28a5a52fe90a7cbfff1093e42e73f990885f0df3ed76c36e7bafc23fa4fe6424c1c9ff22a1332fc54f18f2ccb5f0bd9a11ad93f16191edd85cd5e0115a389c7bcfb245a8bc93b908a5bb47bf3267742fa116a9691c0ea388af12589ccc167e9b3db2d7d53d0f1bc9fa756c76f316f4a572576c5550fbfd4a7f)
(br 184
(pk 8 34 0x4e95f4e37d3a2c720b89c86c2194cae49614a7df14e2749ebb2cbb098ce68aa2c886a22a7037984d0583cd397c70d9305c6a43798ac275eb90af6ec8554e7664d325a258f8179f8ff013381c72f7997953d28342f8bd5c7fdce3238dbd85e463f7c595b2a29410fa9476579f0c9cf90ce695dbe75ff27e937c44fb39a82ef3098f3724ed93096816942a3e4fd085aa506810a9d92c06af661876484b71c9fa7daed4a42afa471e54539a03fe07eca033189c8706a7890c176598f02c2dbef34c87ce6b1c0ed91d8bebd3ef608a7c570ab60ebb58e2f7980d94843e395382a7ea4766853b380ce6ab6231041779de198c76c284cd5354a8b039ec45b20ab99b)
(pk 8 34 0x19619f3ec92bb2d0aab29dbdbf79ae67e231cc297edd0f8441a8b7927ee5cce682edfb2caf3f07315cff6186d851d3a82f17314b7abedd2fd7dff4c93ec91bcaec170c8ad30d16559d418464fb993eea539564c73aa5f57e8b9f98a5bc37eeff93f1ba1e27ff509fedf8e470b8345e87b14cf29723e5f02b73fe4ea1ea517b2908349cb94cf698a99af0be9936f21e5ac727e2fcd88ecfcfe0bec9ff09c0a373343d5484ae13d387c0d9cf63b04fb98ac155b13c26f39f89c44e6abd8ea5768b455ba42cf48ed9)))
(pk 9 37 0xbe1cc767f150ff3f5bd10f8030372fa4c56ca03a28e8ff8932a070ca9e5f5f42a0617f24a3a7e76f4264fccb952f685f4385e0709f706b9828cbf5e93e30bd5ea684dffdcdf103b8caeaf0fb04be0cf5bced153687cacec24c55fb7306a94aef31cfdce41519ceab93dd372a93523b995e371b2541d217fabebf86d48ee35795c1a8be109d9a718732fffbd851e899155efd8d49d2f9d486e6b9c3e6314443849e95372bc341aebb5738c25413584e02c2fdc9dbc97ea31c99c2fd239c64390c03a300cd4032f0909d46073599de708ce723759c76a29846a51cec9c87095c81c2ff21ce899c9723b372fa4c27668573503948ea3a22f0939a631dbddb87301b24733b1e87d37a27f990ed84967b05c72b945ef8082f69bd153c5f16f1bd1bb8c966680c76ff3fb643ecc7b4ddfef71ce941a4266a9e031db7dda1f4ff145164dc6433997e6c49d50e5dac5a7)))))))
(br 121
(br 157
(br 166
(br 119
(pk 8 35 0x3244c9cd4dd6c11f2dd6cab1eb68e9cd6990e6b4da8febac5365bc925b6b5d8d6079742764f78e5c0d6a3f5b7ce2b6575c36cc97edd5bb253a259cc5bd1baddaed2e98c6c8583bef9fbf64ccdc4b00b6bbffc994743236ff9336ef3b5d91e6377d7c993683b9937b2432c72f8752affab05496e3218d4249d16a7d96cdb8a09099acc6671e827bf17723c32ab216c5aa36bad37df0b49344c8f0cb15bf1a4dcfd01c46035b0ca34adcdb8cf772f826d59fb4b4ddb5b56f8dbc7b1627d7c4e6b7e5b76add1acf)
(br 162
(pk 4 8 0x26f5b45816d1d725cf1d48c6d96d3e95)
(br 189
(pk 8 29 0x73550237513c58aaebcb97e1bc4d09f4d5b6d0bed74c94dda82cbf0be6f39c139bd0597e30c2fcba637c4cd3313a79147e818dd96da2debfbf66cfc4d9975ddb7475da866f9d963679e6e1b6acbf21e286dfddff5837b683932ebe337e4fd9ad34ba6779e6c13bac25b52ea7f3e86691e2d2762e48008a66ffde5e653f556fc1fb8c0eef64e8a16d12715bc139353e89e191c333358769389e1909a8b697ee3334fa53c23ac484c56f49a2fe498d2eb1536766fd377698bfe1309e643b668772ea2ebc6d32d0837d65fa7eab1d7142609bc6d74fa6c6d1b66d32c757b2c993b15e2697c6f1cfbb69933d7fa9f65b0765f0d6ef769175e17c9d8f85c645b30913cb7138e762afe8ddc6dd090b864c631cdcfddff585f07193e74590b5c36b74757f76b8cda236730cfa9fbd)
(pk 8 30 0x5f0ee659212bd33ccd45a6c1c36b995e3a939d84d92bd13c5a6799a51d5b5e956756d2f714bd4b1177b738a65a8eb92131e7719cd576e5a38e67fceb678bd49bd6cd19cde27c772c7f9890a6554be1301319999e9b4fbad1e19cab21b7bd097f8de9fb4cce368deadafe4e27f5c745dccc04277327dcebe21142ccea3c66d7917360d49ccddf896cf117c69f67c29de9d8aa17090acf5961a93a64bdfd7f870fe24fba67ef59bfaf0e19d993ae5f6b13f62bb485fe6d7e84d5b8ea649966a3723c659d44f3b55b15a64799ead93f66b9a6c9d16a7d3eb5e5b))))
(br 100
(br 158
(pk 6 29 0x1b5723177e6d03b8d363b333b7852a36c3c0b1d56c0449d4da9a88a34269f5239892d8dab96d46d9f47aa4717d3ed816567e4b6cf1b5affe62ee99a2d)
(br 180
(pk 6 16 0x568eff16b6a0b8a4798b5dbab71d84804da9f88c73aa92c8f09848b4c5ae4e23dd68dd36f2c50884c5a7d9e75989b45f09c9)
(br 165
(pk 8 25 0x5fdb6e45457b4da0e92d5a9dddddaad3f1777fafe1508eb6aaab7fdc84e9f4254a14f39b41457155ee62de12c26c901bf84b3b2ffe72ff3267b913eb3cfd3e2262950651fae35c091ecd27e27d567e66a8a4fd1f8a3355d81dad5da4b577776ad85fd94c8cd2b37f7208ddb324cd6c734f95628e73f6d57f91459faa828aa948f03f55267e25cd28ab98b42fd78b7e598a0a5fe65dacb56fac08a11cce734dabcabb93b6645bcdbc1cd1fe4769b0a57f3fc02759fdcbad5e2decf)
(pk 8 27 0x9926489991e6b2dc7f9b53f992dd3f53732e75c7edce9e015059236a3cb2e26aacbe09ceebc261d969fb1611668ef034a79e7c9f59e2a2e4c4a56baaa5860a2a05a3837719ae64bf4d999d937166b93cc90b3a13a7d0aeb46aade4c4998b3fdc6e613b3548eaa46f3f6d06d2773759688b75b35554a13dc8be8f0bf923cf7222c929b8dba9b1325d138651a022f8a99aa38e184c8f5141bb2548f5e0d51e7311f4acf19ac14ba0dd8b6e7a9769b0b718d47a63338cd6b22ff5ba67a95567c03aaec2136feeced87ec8e1a91d1b99d7f38dfb3f3111f55d6a5dfba885aac4742b3608d1c4121d9d9f7bb82ae496cb4fa139f8edc6a535eaba84abc751546b246aad861bb45dccd1d055297eaf6bd23826236e2d31c5))))
(br 174
(pk 8 28 0x4fa01fc7570cbe43be689e13093325b9b4dc79e7d7323fa0a123955817df97c31cfa039327d13330bf3e6fc17016497acfac12f5637a5b6bbadf35721325c584fbe796c0e4b9b311d644276e7e92c556e5fa8ac73133cbc52f4548f3f97a9f17f8c8e91e0b0c96ee49c8d459fa0bb99fb6eb909218e796130be733513e5fc9972ccb775973964e55f189e5589ef28b4b1ce7d2ae6c0397dd6b90ae4d1a50596bd13d56d0238f63937bdeb1ca7d1fc7596d9d08e4c4f0bb9a82aab1c963fcfa3972eb76494d37794591ebd731ea6cb79f65b3d9df16999a3b)
(br 178
(pk 8 27 0x75b5d8bd993fd3edc9415356e27d314d59cd6c119ff4be4fa561cf8617ebe668b27d09339f2e66c2f988ad78c496d7a226242f0db41746d149861e2bd60ce469badc548f2fa6c72ebc913eb3bfcffe7173fe3f8beaf4dae778687bad6eaf8acede5c8b9679f5328b17c56b760bc8cffaaf1fadbd6ddd7638602c4fa47c65cbe2d764e42ceb62a7d2597e154fd5abdfe533bf244e040dec78fe96c375fc73ffacb8d6858dbc96f2415af230d646fd75e384faec222725864cd7f13c263515a7d296e408d964a5b15578495e460384321f82f93224d64b3357e10725ba5c70cec2e7f2d699051a9e1abf472dc82ff5ce279ffe76493204992662e5b02a74cd3e09f16ff02a5b23c9c0fef4af59e6bf09e69712dcdc64c838f470c72cd)
(br 113
(pk 7 27 0x1be2f9532c6a14553756a02622d7bbd782e127582fe5d794a142394a350265b12724d130ff0de19e28782ec7ab57bb84b5814a5d9191849d4bc64dcf770ac6638ab309c543667a35de6c9698d5f057fbf6df0cdc9d71a67abee788f0b3a7303a4d09a8a1381092e766637fb8cc59a3876e4b1fc1996d4ba7d)
(br 120
(pk 7 27 0xf2ffb763c56cb77aa9cc05176c8aa640ade1fb9e277fbbc6f9998ec8a854470e8576ec8662223f7a91c66c55fbd19aac858a968cf3bc52423576bf4cf1e107fcff03d6072f58c36d1c5adf779098bfe64028b9f291ebedd17057ae6d570a5b1fdc639)
(br 102
(pk 7 24 0x2e455b485fe0a11ddd8b5e4967ff7b6ac90025f33c968b0085dfee605ff405d1f2da35577262c96d1cc6cf3b9a5ffadde3f8f59d546de0522d4c94c8f5baf17333e6e6fc73837118ff5e8b97a5e952f7e2c93177abcf39692d37d93bcc57a534c8b44454962fa7d45c7fdd)
(br 94
(pk 8 29 0xdf9882b2ccc6f63c02dfa07158540a0b3975bdcccaf4bf63ab6ab79336285b55364b6d2a8da153e669b5c80a91cfe07fe5cbeab474ea0beda9b90b13d4a158ead94c46b7011684ccd48eb9c933c5e9a988ff3e98a79679b4bdaac79ad788e71bc0573d618851ff7479facb7bd52384c5a9f532b9ef1bf0a2e45f0aad53ec94fa879c732f26ffac044b4caff5b6d02d5857b4cf1b4a523ff96c9936f0da2b8aef6499b8dda9f0155eab76e297dfe55bf9ffbaa474ca1e6317)
(pk 9 40 0x19662a91ebc8b8c22d1aef98bb42bde0bdb809b4613cfe8adb82e8ba6ed936ff91796c8b9d59eef0529aadda430cb6ac9314be9b9ac5435df0285edef435b3c05fe6f85c1eb0c214171abcf6ecc617f94c5a8e864d6ad5821b30bfca614b97218bbab564b3cccdf2a0bf5b3a02563867912278f43258f675cf25909bbb268ea91edcc52d8dbc46119b8ff5e3d36e98c555fe6b054b612cb1ab18e699833e2fcfc46a126b6982f3e2fccb2f85f3970b5e6ee57c9a6f85c2f9a8558ceb9f990cf24ddf79d3212d3cbb90986d648e198cc6ddcf1fd7af2278f427c62af59d7371ff7e0906d23d647b7edcc64b4b607098feb99b0545ee491bb222c7a3a6cf7b6af22d19ffe3cd23b1b73661eaa6f9ff8b3745facebe302efcd96fb69d604c26d4755a86e64cceb6fdc97f96ceb9f1fe942fd2e12697c7faf390d32fe2ae53ed93cb6b9a7d)))))))))
(br 163
(br 166
(br 159
(pk 7 24 0x1ee79cfa9f17d2680c2a56edc53e696c469483a0080ca9788a7eff3a8be4e05f6f5b27d23670f46eedf938d9baf3f772e53e8b2117c5faec9f74c270b5efe7d6168733b2a752169bfd3f39c275132fac51230aff04fb53ecd09c3bf708e070753e152f98c739ada6a29f496ddbcba2c4f33c7423df)
(br 174
(pk 8 27 0xbe2f73cb96dfe0fccd1611dfb3896cbc9cc535096e2d5fa25c93899445efd2b1732dbdc4e2f6305f444e04c511aa85c03ff3b38e6171592cc615037a11d760559c0d725165bde9c172599287cc5c91b9d65b17daedae4b15aec1755b3a9490bfd1d5539c2fa89faa32daf4ec754b697484ab3b7dcb3c05d8a574cc9157993c055cd9eaa5b0c97ac6026651130cfa2a78b00c9e17e9cf84b69bdfe49ddd78af57d7bb5d554e017a380cb62ef8a623b502daede6ff219f4359392cd7a2cd2dcc9a71ce8ea7c27ff5106d9ee5d2d96ec467032de5205f6a27edfe25bebb4dbf55eb)
(pk 8 25 0xf36742d2f7f91d3b3ceeb01dbb97ebe9ccdf1318d97be61315e360333e58c9eb025bb164d1e76e171bf2abccbfac5bc9cc555829b78c98dbf5e60333327bf1b789e79c9c5a9b099d9517a8d6fcab974fa2d567551230f3e4debdd2d97a7653ffa7dccbd0d9cc2396d3098bd3faecb77993696cb496ceec271356e2fb5ccc96c8b4d3619cbc4e9b37baf241353eeb15ee09a5b7f998b544ec276cb5c4536eb7fc595b9140b4b6f76c86f79918dbc842fd70bf73884e198cf3d33253a17fbb2aeb39c3cedf245e02576ed312757a7513c1d4fa5b67821bdeb61df0b797a271aa8bb4c5fee5c312bee13e76dd3e5115a7054b6dfb341db140a5f2a5137a6d4eeb6bb6f8e1b5c6a6797215dd534c451774a5eee752157c1d25af7ccce7d)))
(br 178
(br 120
(pk 6 21 0x3c8a8a8643f1b25b4378679d8651c29931713fac2b364c9a9cc965142a4cf90283110c84507d63fd152e3d26ebd4e391c3)
(pk 9 27 0x25b75e2864d6422b3fd0c231a878084d7a27abcc49d0c576fa47a500e64a729d7ab2e0a39c18df8a36f475b2134b6dd1fc96d8b48e1fe6446542215a474cbc8a132745fc25760cf922b118fe623d019fbacf9b48e36f4ccfa79a7d0fe54f31fcede2b2d9f12f95d8553a7591b91476495a257e5b5ce434e0207694b91353443fa734024f00e6c8d5113db203d63ad3657091aad84e7cf24b74a5bcf89faec154b6dd1fc5d80d139a278d53e53ae4893a64bf7ace732444cd36031a808fe9f4584ce4035505099accd16f0c054d5b8e4aa5f5289ef5321fc3fd288a3516c7a6d738a257d675bcb9e3d05dc251ca3328b78622c2a51fd36c7e0867eb43264d44cf5a8a9c9c9fde8f2d9650380c47326675c684f4e9f45fe9729f49aa518fccde1a6c875cea47218adfa26367ad16e692dbad1aed2780d97c2346657252a7e9ca08d4a5c2b9d3f13d361339558782a4e42c7f63d06024ea2e3553d5a9932d84d16aa27a66bceb33a6c18fcad387fb963c84c7b265b4fc6a1ca9ef7ccbc1fe8817ac27bd01144a9115ec543faf2815360e664b0a9ad2daaae7051a95f7a5f13c273097e7d098567e11219ac5e2d4cdc7e13b93b))
(br 100
(br 196
(pk 8 32 0x142f84ca85e15cbbe2aa33a71ae480ddefffc2fd766fd565615ad97d67bdc13433f1ce629b792dec8c92a0496cecab94cd19c132be63e33f56d542a851af309c3ca7ed21e66a9edd4a1da941b8ac87db876b7ff32a12b7e643d9cf31dcfc2aa53f9953f335b546a9e8ebdddadd6115bc6640ec37d97996865ffb746a7e2aed0a89b155f1fc59752bb59357c563fefc87b3c15e6ff96c159f8dbd7d07ec22b1fd1aaa0ad97bbb54f5b89cbe27edfa95e654bc3f8bc56642d649ddc8f898a54fe4ccf8bc02cd1055e8b264be0bea72f1597c905f89f1668cf67178262f2a6555a0c14ce467c7ce5b768554f16a1258053fcb6afa7c6f578ac869496f089f93ff33fabe8b578be422d6152bcd0973fb7a47)
(pk 8 27 0xb96cccbdd36ab2a139680b14566727507ba1b255dac5dd36f0aa14a42b1b86fff759e76c99a336649f8327d08eb45f9652d264eee4e133ceffa70bc9927b932533e6616f8850108dfe41ecabc763349c99f39d795923a97cffc50bf4e3af984cf313dc9fe843ad3a0c29505be77f84d3e2b13aaccf79b3db94e2ac56fc673e13648ce1e2d27df3028ab2426842b5748e00c6a229b5398945eb4f9452f26499f3f73659e57e28455b2b773064b0b6f53e91ede9445ae4abcdfe629b43e5b0375973cc6f4cb5db2922993fffa09be2ccb2f56799fb8a27e91d968b668ceb646f5618e729ce1b7e3b2452a088998b0b1aa9dd687a666c0b2d896c5f01a6c048e7d9f8239fae437f6a91cc54aca4e8b798a523cb6af1513bdc5b562b211b7de217ea98a7f))
(br 94
(br 190
(pk 9 25 0x7f9feeaa5416bd56c030ff7ab77f80e2a97cbe9cbddd0df8462cca84c8b9d72dade7ca54fb3c9f28a0aa1fddf84d6e0b88947a70064b74ebd09ba9162f952131f3806ccad90a2d9e7fa7c064597b7e96fae7e4b651c836575552f99ab67f98f5a94df8999f5601abbb7e2de33af399e73905c263fcd92d955d52c96c96caafaff769897a46f713f53951c31a88cabfeed41e3cbd8d2821ce7ea72f93f663f8dbe7d1552d952d32adcab3f118ffe60068e3fbcfce17ffc414588aa94ecb2f6fdd6089525a1e9f51bf342f070a89826a725b0a0c0eab3675bcec96757d0dbfd1aa753d3a28f2d968276e17b33ce14b74facfb92fa7b95143202f2dfa35169f3f49f9ff595b0727e9653f98975eed08d891d3105d722f86d5e2af3bcd4456552b2dbb6e79c4d84eb53b30cff3ab68eabd568d76bcd4b066525ae4cd067f0abad08afe78bd8496f37cd6fdd62aa29985a47)
(pk 9 32 0x9f9fa5b0adec39f809e690b16c437abe93e9972d95b0d90b016fd4a5e4348e53c284fda4b71746995174b7fe5c96aae49fe6de01ec3c54e639fbcecb2f2746de2d57b09bf1fc6f25daff0a548e9f4a83fcb7324b60eb24e228e198c365405bf38fedfdc9087fa47070c0dd42d0b98f523948f3f15557693fbd5388c70dff3e94eff4684d3eaf52c9f8a86d945a234ca2c1752abdbf9bf3291c53cfa026b794592c9f49d961d69dfeaab9224faddc4f32292dc3d7a37f5b45cf92dbcdfe171932d8bbbce6c9f1397cfc8336f0a59e22d4fe70a58f56dd4d67325aadeeb9678c67c1d3ae5d0bd09cd291d3f0a4f85c9fae7f318a74c9ed01691e94bdca14f3ff352a0d3e62879513f2f1326d3f99169729f8f2cfeb1131558aa7c5fffb71ce13ef32f2f59e799184d323aa16508ff8b6dcf302b91e9926de39dbf1fd17dd))
(br 174
(pk 0 0 0x0)
(br 108
(pk 0 0 0x0)
(br 184
(pk 9 27 0xcb0bc057aa3bc8d4d68b074cf210517c9c4742d3ccde5765da15ff3fcbe7ba106a16f4ed1beb086f52c2fd587673458983b99639bb7918c5bccc6731c358fd4d0b4f32a4e65852f4d4858b61325808b533774a19663cec9899f3e538bd32bd37f255a90c4e3513244ec3b2d33cc3e60d72c2a4e25910cb29165af20b49c87312648979b20a796242cf08a4ac35eef9f13177d26988be9fac21f5b75933581cc41779c062f1d80a64c22d4c808672cac70c156f847fd7bd605f329cb4564b45b1876262f50c5af24299538765e17df4eb620718c5816c5a8fd6786d62f5381dcf11953302fb9fac0e4cb10c7ae371c362d8192c274b5e314beb92131155395eca63329fd30bc53e58e1ae7318b5e63509d782e67a94e451d9e8787967b155b11be22fd383a42d9d418e4a72a0b92c28cfbd5584c5ab96fa7e91c05052ed669921119d6051d5594515ff21e99621308cfabf09cd9496a71c85456275ea5d53de6df3cd79c441761014c8b53f48e0366815234bcb4c51d2968e35a1eb011ab3a7365038e198d4e30d299a4b0a134f8e49fd39b)
(pk 7 31 0x18d4862f85df9d363b1133259cd4ead84c1b337ca2e75d511bf5e74637d18c6e511bcb614a47df25b63ce684ca467585c4b7949623d334e0ca739ff9551725ab6733344602426f3ca9cdbc7f))))))))
(br 153
(br 119
(pk 8 24 0xf336b7e6b1b2bf0af990b1d85513e6c997e351182d5d1ae340a90bf36b46fb8071235d51db3c00b2b464e2fd05d381b4dfb224ea42fac7bd5c71b454456ea775cd845e6151cd05224a779a737c5557f29d0c57cc6789a55f71affc9cf7c72ff379279a649bd553f187663f1d7c6d15276ea52c546e1b69bac8598d5f3599ca29e88dc67353f9827fd8f16776c2ad882eb654f76788f1b29eba1e78dcbf6d0d88d7f7b852a65ff165b11a54273aa78b8fc3233d17ee1316a4351b264df8c27a719e7645cd95baff9b3)
(br 108
(pk 5 13 0x64ccf72e3d474ce4e01dea6e654e51f0d9d51a5b)
(pk 9 35 0x1a99606ab4f97a179501865b56c89e3ab0b19de8669d97d63d0d7d63d0df5f1675867d609aea9b73ca8f46de234fe119dcc09ed6a32aeed369f6744ee78f5c6031b788ce6a766a9702d7ad26848bd451a8ab2aa2b34e69fb70b84e7595a23646e5b06f7e57e991bb253666d955bcc8b10a9c79e48a6da6680ca823c75fe4e1914e4e56676f463e480c5e67b39e763b7324291bceef2d96e750a81e286d8bfd86d27798d4c6c75f4c78ecdff40e0de6d1181cec063d5171a8c1388c36552695f9d090ad13372c2a4f0df1631c9daecbf0ad7ba9d6c601b5d8f51d4dcc6df8ad46e34161b1da888c27b3aa315852a2ff4756f5ed609caa4d1777f83a5f8450b09e8163d31a8dc66b459d44f7302bfa07a610dbf17af58e4381a8c455e67b3812cf3e10bacdcc9e6545656f3ae5daecc2cf7edbf4dc73aa93a94a37eb53a89b58abeafe71e4b9e36f118653e3d3998da665b381fdc1b5b864e8e1955a6c36a3d6c56384c2f55c59519d8a133590c0c6b01de9167a2fcce9b05e5b25b4ddefa6a30ceeb7ba8a578c19fcfd638ca9881d7854f3b3839b2559b4a9ac9d4690e075ba8d3705dcc9b35b18f771b5aaa8dd696da73e313afcd564207c28f)))
(br 155
(pk 9 35 0x4f3f510c99a9f5a74e0dfe756dda10dbe5f5813dbf59d5553ed615ab3c165fb1d3e92d561b96c37811467e8d57b98ea4b96c11c2f145dc8735abe673f7c5c452adddc5342c4b73f37a8d376c90c434b7e6b861494f1abe9cd15d9fe3add55fb25b2fb925b2992df9fb84f98de2bd7c4e6ab3f0708c364e89edf53a6e79a16c77ed5e620e91bee14b90529b82939aceb422f452be8de27bdd456cbac053e8bd72ed3b338bf0725b9b1adcc96ca68d3982bdc0eea76d54fcc9e6ab65ab608b272372fd658b515772eeeb9c4ff701cd27f3c9b966af33a7bdcb592da6eea59709dcd038526cf7325b59ba5b3682dc9d75e05e2299b8589bdcd5155cc1d3ae5b05d3dde79d053355fda51cbfcb60d856ced969bafdca35f0bd47270bdbed626e4e2412678ba72a81796f1c07055c339a2dee96c04af73d5f1b780a2d8d8e53b355d1382ec25fde94eeba309cafeb51aaceb66949b40e9f82e75d17eadd8e22c53e8f)
(br 159
(br 119
(pk 7 24 0x12176b05f31a88939e726b5c14f9c6df8abe753ce2c9f78c1242facf79b0a97c274781345213d7cea8b1b78c14af97dd69b0ab7e8dc6d5b2bebf0afbcb6798ab8ffceb4b62f978d617c260984fefb873b5dcf11eed79327d1ad145e13888bf96282a2f186bd713f584427268224ec6059b3b02a153ba290c1344829505fe6b1fe6f0164e1d9121c5f46df)
(br 175
(pk 8 26 0x2fe9f5e6a680c352f9fe25363d4583b274fb4679df4eb2f0f58c2379c74f3d90def31e9cfb4d774b9baff76bdc29a20a9db974a47a08aed0effd169b0a5d72e837a610d195e068b04f03df98d2ebdcb9f64039b0b793bd67ff6b342a46f2e944bffa0a818f59c9f5297686c149512dc5b8cc3f357f358a94cd914afa5f91ec725b2fd8e1b35818572c96d88a01bf672e4685d4fd1551f882ec0c27fd1183b68da2f8e77af747485cdc6ddf)
(pk 9 30 0x96c0a5b5d56e17d7eaad75f4aec9d4fbf68d2bfda9f445b8dcd5e134bf1b6a9cd6ba37fcff9b8268c840e80457327110909f2cec7a8b0182f8edcbbf623379d52d90a351d7b8775f440701f99e68b17f5c1d93addeeed2182c6d9f1ef466c516dd304f467d1d7accb398bed869746d029f31bb5d679cfa9b1eb38ce9cdb5dd9ba46c1094b61df993a1dc6e3d01d8d3e219b0bd5ecd35e6e9f5d673f98529bb5caddb9cd052daa21f48ee5abcf312eb7680426f516ff4fa6c1f40c6d608f44672397cf37be99e63685d9cff63022af505a3af74db0537751ff471794508a11d1a033b4ea42fac672bc525f1d74cc6738532fc294ba2f5eb6a8e8489ad944457bb5de6adcb7fa5422c0d9ddaa6abe2b22e78be2669e765f58e65aa6d3e6fc9f42e44df8de114424f37f5e139793ed18cd3b10dda7ee755e8e8d42a2516737181cc33eb7e67178cf3e47de84f09fd69b99da69f4379383644639ff704ed72afe8857bd612d31ce7d6d7b86aeb3b5797dac5e98d169b3357f2a231771bc0e75e169a7ddf)))
(br 129
(pk 9 26 0x9dc6ea63bf95f4e08c4dc543aad05bdddaff6b84b97e48cd2789673996da1470ae6d736fe91b9ddaf1752fd9d1774a44b628d9b42b2ef9992f31d4bf2a02ed6c826d595db5dfbd662298a6d2fd4457f8bd4e39c6deed2164ae4334293fddc730e854ebf353dc30e756623a8a919b49d076b501975416b9d3626988aeb07496a63a81505bcc1785c93a9506de4e175cec525d6c052da542b924b56ddd910da42d72aab9f137d6a7699d75fbe33877655ae4371f9866e44f1a9e74e1389ed76382e43b0abe13d1cbcf3af4d87a5f3ce152f1aa9fac14bfc56cab8f27e211d58fdc9216736cbfdda134e9ee5597910aa99969e2439b432e35380ccba20df5b346d9f6f9bc220177eeb441717d4e2f29844239086c97560be5ef7011b7bb4c5c61945af1099b4a24423334c6b61b05d565405d9c5fb9c670193c36d1d31b46d2ad75582fd61b786c46d317bcee375ab73f3f)
(br 174
(pk 8 27 0x30b639ae4e26d9c4e44531dc8a7654c5314adc302657dc5332c0ee71d4542e51159744f19d8b3e63a6dae2a39a6c6deafa52bd25b1eb60bcfa62d3965d1b86d0f18ec844dd90e723a6c96a74584b1c3ab3e298d1d56d7264864c61d891b7cfa2e5c6ce2fdce5ca88be5e5cfc43b6fffc8dc9e1409dcab61b2101d319c265e2ea7eb2c889e9f151c319d67632e408c5a34d19cde179585fa66fc549c8ebbb847210dd58362aadb5d4edaaac1417777d609dd68ea9aad4b86d96cd)
(pk 9 33 0x31e8e2f1eb25be7c4230a0a77d5f0984d76bfee45ce3e58cb4b0dd140b366fd78b96f91b26ac1484b5cdbe61b46f3a3143615efdd84e38f098c262b6fe7d17814ec136e70bf9651c0ccd6489e9f11733fc3a17d92f36f83a234e398f420e3d6c5caaf14a639c4f4f88ab6a764b7c1d335da426de016e436cee4b6a39d78afead5e68e905ba905b6dc80c7a77716f029199d536d473abce69f4757f3ad6d70cb95fbdc0a2911b992e6750dabdee5f847f302e2a7ccd01a3bdd846f3ed3dc6f798473bb8b7abca39d6d45373d93bb4d9d58b5ceed09926d04d2ed1d75bc16c45da62d74597c61eb6d57f3bbbbb16f62a6d5fbe09b561fb1be489729ab6df3344473a3aed2136f2a768386f711afe546f1799a0baed13516e5cc4556af77258a7ae94bfc15b94a7cc6de1b0aaade7960e80364c6e77708e36f4a55e2de73210758aff55bdeb61cc46d94a4369755e5f90b155f0189edff35eb1dffdd81))))))))
(br 115
(br 157
(br 166
(br 119
(pk 8 25 0x1859b35ede75fc4364dcb5c7e3957d474ca5b03784458c8eca2fba6f448b3922dac6eeb9d3779c5acd1e099ad178222d9a1339a390715dc568ba2048b2f0878fbcdc5aa5b17add470b70b7c49850c3368f18d36ee33792c3e2db5b6e87cbfa5825be026a2d35b3ab9d3734cfd16eb25bdfcfa4fabf8dadf2b5b90dd61f2f92dab6d21299358e46ef162d6b87d6e4fa049f7ce735268bc67f59facc96e327d2fb383345a9b8933ceab239bbbce1fa2ebd3)
(br 91
(pk 7 25 0x13c23dd545a64476dfa7c253ea7e634cd14dd55b2d73699e022f26434df91ece37add5e4c9c31824427d609e2d318d532adb257febc24ce993e999f7ddc6308113e816731bb47b8d470922d9bce15eb6fe93dc752d8e89975910e1cfa4357b4d4737ea389475e7334591e5f)
(pk 9 35 0x7633c77d66166b15a5376fc46b9d4b944e4669f99a6267be6a5d51ccc6d8b75559f56d5e131a854ec9f8f8b419613ae2d37089dabeaf094a4eb2f8dbd1e0e1dbcc856859ec97fa1b17719ad2997ec46a5c7223c66cd25a7ffa6f0e198e9ff599a43698355b25b8c262d8e9ee2396cfd3373a0aa7e2f368de0d17d8a2bfd2189e51dfae771b4c96e64ccfa3acd2ebfd4dcfdf38de9f9fa4f4790c366fc7d325196c479a9d73e9349f2f1fb16ccc5ce9a63a510d27cda22aa3551cbe21969fa24c9e325a7d670b76347ab514426dca6994dda45eaf4f9c31b4de4304e9a5b13c36119a8562f09474762623d9b3a1c331b9b7e75b353ef86bf8a05cfc55c533ccd9d9d36b65375b8cebfd6c069477e4fadab86278e1b9b3a23cdace51f8c3bef0e67620586d7f56d9d5b84d08ea6af458bdbf3211b1210f8b713c3e4b718de11c858aaefeecd023926783a6dbea5d17a64991204cb66789e1b0f84c6f3b3dea92dd6c235e33f19859a137a2da8e1b15eeeaaac2d76cbce0251531d89e1237a3cadb32a264a8bfa60907cbf1d07)))
(br 100
(br 184
(pk 8 27 0x4cfc9ff1b643efdafeea0fdf54457c432f65c2b321977b97764855085461825f1675935b6d298a50ae1d92947cc6159f9d831a948cc87d72ab3aa160af723ea519715c5315b35e4cb5dd69f8376be89bb0c32990b52b24753b153e28f3d850daea8b43d8af72168e81d4a17ccbb133a1f3d8cb85f663dcfc992a132bcb53e02e2c59ef73de3680e5c8f88a8f84d6ef5791e11b18298b3479f654b802da32e3e97423c6230cb99a8ea1eb94ba268a6dc8cb84b3a7b6633465d082725de4c88c3e662f91e12a50d28efda6e1409b90a4451d4dd3e533d9ac8f6741a0a32f8a3319763a411310acfd1e758f9ec5651dde071da96e4253ecf)
(br 178
(pk 8 32 0x23aef0f08a64ad81cec96e9a56c4d312668eb238290f3f84c4b6aeea15cf9edb460fe989ed470d3f414560dc5b0ac1a0a7b11d203bf51e1ccecdb8a39947b911e154d5788d9a2e4ac0446aeec7282134fb499a7bf38262bd6025451971b48081cc2c8fc2e1ebf84cb99911e26b7a7dc6d2035ddd60a69b2d9ad4f331ee0ed20235f5910892996c34b975d7cf715b3b0fdc802db325cf2e6cf58dad67be92e598341f0a62561b4cee7ce23ebc6609027fa51ac3b0ab902b35fac536f0b1f85c037895d85e76d348a8465b2980e1a02f71fdde4eb993e39a3c24c63a79cd656f1afc8a0982647ca563f047b69512e359f092b98fe88f0a36f670e6a3b14b955bf9ecb1fcc8a40aa657333132e11e09ebb051b786a379f81a1f015c854ecb9d907cfe9f81ac52fcdc3b7b9c3)
(br 104
(pk 6 24 0x12de931abdc62fa7cf6f3a94471484aa9f93f9bb0426adacb8472a5cf7662ed41f4b68e8ac3c4796f27e04d69977989322fb4a5b0ad9)
(br 196
(pk 9 33 0x2bb88e95ca1ef9a2facb84637475e71db97075b4d3cf3348ea17ecccc9a7bdc96eb6679a54c43ead585fe5b6d6973d4f29850ab7d5331d69e06a3ccf1a6ab698d16f79b81443f976d21696c70ccd7bcc81c32a7f43c8f4cb4ed419f8ada6299715bdcd64e8e1aad5e049910fb8148f787a55e37e56998b1dde17cd4dc14be2e1b354b8b619edad31d0121e65cf39c3d90ac171da9e675f4d21487bc5f6a81749b79ee0537f2da3d1615dabe26ff1dc69f3353cd25f3df9e7bb34aee7633f9c8eec9eea78be2264b3cc8d6f33a6e2b62dac7ffa1599de771998bb9d48f334dfd1d3edc98a042a1e6a3d3e88fb9d24ff3de734844ac0b18a3894fe9cfcb860923cf66b6f2380bde22a449f6be22d1f722bbb5cfcfc678bad31c32ff84854a33d3e9de55ee6d56ca636e90ec22aac84a3c42cb64ff646deaf23)
(pk 9 39 0xfb267ebe9ddcc5b41725b4fd1e2232e34dca7e0a6602cb69d0bf4f1932d910bf65c19db4bb813251e1a55bb979c1a076d8bbf847b6ca4d2d6536d4637ea945fee5476705d8b6ceaad3e7b19d3f478ce2956dde426228e8f0f8529889c653056b23c52bb4b6c94168dccf050a59d5972fdde0dca6466b1155313df4ab55f48f168cb9d49d08ead90f761926996cd2e5ccf1dc748dc7c7ed52d050eba43a275c0b674bf074ea8b6914b6bbdb57778a55fb4c823d720f19fa6554c465c239b61eaf158b795a8ea5f6c998d9f70bfa55613721d8cbcc8282ffb865c1decad5ac2fa9f1b8a6f79f84fe9b8a042ba942be2878ede457761481cd61342390b0cb64445f7ba3cf73174be246f5a8b7b04aa5aa788c56d92b3713f47abe2b7787c76beabd2d8beb94c9b78059b9ed5a9a47d222808bba1e66b3b8a6d34b1778af2d98bfb15a7e7f)))))
(br 174
(pk 7 22 0xd711ef38441dcdc6577592c738d29ba3c3ebeb688fb9331ac5f6c0b2b91e17cbccedb8e775951410204a3c28e664cb69f23cd6cf154be6b57c3e6623c24285f118b6392c4787d16120e09e309817b9ad168e95d2e87c225f64db0c14ccc67d25b25b2fa7d1764b1989b91d671b5819f38c5f4f8153fd747c56733476d3)
(br 178
(pk 9 26 0x3ad5c570d154faf751c44aad63dcc947730341c62cfa65f0865d3e9c9d670c0d39c32e778d5cb9adb0d65d16c997c35b90551cc44ccb617c1cd60a1a0f83599930dc2ab93599a64ae620a8f1ae7c259c331564a3cae9f4c5029f1135bdc65d5e07094cb8e943388a7c56025f528f7c94b7d623cdbc2b84d1e9f45b8d321239f6447b33f4e4234b0299bd82fe49972f3ce021c8e3e0f95bf4324b17dd6c97b81052bcb60fe4ceb17c6c197149ac1563f758b54595deef398c5c01995b87d54c496eb05a794134ae4c5021f4fbac730d05af9173166ce7b01c9932e0a17d5dd61ae7d2b807aca9c7e2f84d5f25a9516e33375dc8ae460111856e6f395f9f326549662577582846ccd6197a3b3e1172054b068a9ad9c0ef0df13da3cb9338520dcd6c97ba3a3539986aab64b3d829991e391fcbdb4648e772991579cfd4fa1fc4810ae5f36f173ab9cc8c478ad790f648488f23b7c22bb8c96fad5e73534563fd2847f87aecfd06abeb95bb64cb9d847addb285b4b1ca66b4c81c1a610a699f092e5d699d5bc47ae48daec3860447b995e25b03d6545b9c31545c152da6572071b79cc46124b63867617057479dae6973d8e5c6cd)
(br 184
(pk 9 36 0x29e47b1e5f2165fafa36f64ab6bf9992dbaaf6779c76c533ca6ab47470cc6d36f85f23cce8b779ec2bdc674fb8d0f17c3878a3506b7c762ee7b1f3ac671f3377b7cf623c28d7a7a452b38178d8863a6529b46b5cf194133d9ce4a51dec87c4ecdb32430382e2d05ecfc61b56cc66613534670d4f848e463a617d8af671dc95f4a4b32e0682f85f3b56a19458347ca61b37e7cf6ae06b10981f72e2f64815c96f834bead4ec325043b311511e37bab9ecaf7be985f87cc9c65a679a6b963065c340817c2eda57c34e6a2ccc266795d9c675cd28ce9618abb651e33d921786f679ee764363c5f1a98f16b7c3e9942dc6afec82d0a77f483fa6364da2ee45a4082d76f7784c85b4d5f4c9a7a43f4a0bffd6fa65dee30d95699f3104ca16f0dc65f57691c357850bef7d78447917d63b7bb3a734f99b6180888eb47ae5fa6d696b1eed9eb0515849d77299674a9d667a639039ecaf45ae760b9e2b25989cd52e127b7e8e4e198fc6cd)
(pk 9 39 0x3697dd616dcab6af4742bdd94dde07f475b54f47a2c76eedfb299ec36145fcc959796db5cf1c8eddd908fb6a25a7d2343d9d25be204253e228b23dfb298a86dc6667b5533a65c32e1a636995fddbac676b04396ca6ce145bc39c7a1e33f799ba4d232fbe16abd89c60a5a7ac67311a8ecbe7eab85b3e9d7a6556b1883ab50ac3c3fdc8c4cbbdc0433e95c87777f2fae50f32e7b111d8f8ebe5f7e6e012555d2fa3a6b7ba8eb90bfa4aa9b8bfc655420355ee7f1a9e47bcf8e1fc09a44d5b11e2d71c597296259182a756398c4f25b8b52a6e8f0a4b647aa8b426ad89e5e23d9e0df7814253ecd9cf666b4dcc2d0a52dabd16425356d7d318bc04142dd236a3c70deeef9906b51c45cc0e1f31051722d5cf79d16e6070897c16dcaad162b17a64098865d5c23473582b6b38b93fb30e6ce96259882bc30117a3c0fcfacf27d63f74f65ce76d3335d611efe10aa1d737edee9f4dbc064287c55d217c245ed862ae5c6dee3330a691f670dba5ddde19a6fe0734a9e0266bfb99d6d679c0ad25f32e5555c3c023df58bd4f1d87fbc03810fbbc277266e2a64c62ed9))))))
(br 166
(br 165
(br 119
(pk 8 25 0x2a0b84e6f355b480a7eadcfa8b258bc8dd1ee360a9cd71c9b426121f057b9cd7992d5b3ce0b4e6ff8c23dd8c9a75758425561f36b3cc92d6732556025979f467d21f630445f16b8d9c4b8bc362edb2a6bbb25d2e2baceef168be3b786a6b0fe826124b1bdc6cd0cf16b392c1377ec171b586eede1bf4cd230bfa61d816b682baa7e64cfbee15acbb24277ef881652e330ebbced26496a538d57e16a9fbc7b95bc4538470cba8484c9f9b5fb934727d0096c588eb9ec9ee2317eac6fc167ed933d5dda455563e51d3e84c5a479e7676c9b7d1)
(pk 9 25 0x2e65faacf333fbb4d44517e4ffb99af3232ac480676df0f34784d16420dc5323fdc53112fba9ee5fcc8485f1b19f8dbe3199c41a20b0c068f2899c08c62b0c677cd7770d93a438ce23de6535f80e2b4c47e12653f2f93e3bef11e99d726765cc1c9f2fa2f8ecac74d308b3bdfac127b9333ee179c06af3199a4b1786da651eb693398e77716669b45dbf55b13ca3baccd2128b44752175f989e063b15fd65e45b1b7c968f11e1266864960d4c98dd6f6758bed2c267e30a459448beb479683b06b7dfa9f8bcce14dbc05b09d14fae30685f5e0fcad904960356f4bdc360867e1a140b1b97d39b3c2608df41bb5d1bb485b1ee1b5d11d64cfc1fad8e6ea39ce6b5c6dfde2fb3f56d5d3680d0c56e7e6d6233b7d158e7dd8dbc4dd8bb7180c065262a3c2a94abc5a1f06a7df33cdde49a14bd9c31bbc5bde456bbf57f21013cf5d69513bb94b383203af6ff58010d159ecc415d6f21cff4c36f5a1c070341445d6f723dd41ba4d7c5be3397808640d12af574f65fa7))
(br 153
(pk 8 30 0x6b19c9f23dae889e7342ba6954bb848db8447d1c2a8b79c066f22fc317944d75e1bd9a35b18d6cc13c623ced3e8cd675e616fee27a8956b4fa35b3956ceefd294dfaca2ebd304708f2a36b3caddd86d3721d32da94cce9358a63121f0aedc12bf28a6a0ad14fa260af59119f8ca2465bb37dc6cdba7d3ddc4516dadf79c76e33790ee4b93ccbc771d0ac6d7dfac577dc084d38ab735f)
(pk 9 32 0x62752df48de39c79da69d3f9266a67bca6ada656f3e735ae0e8a9ed56f8932cd1ce94bf66486e36f4dca66df77987bd3afa8b6fc2b9fef335e636f4dda47cf71205f62f73db65296fb5de7de6baa1d46dbe1443f1817e9dbe1b63b6f1d532cf3dd3ea8e4303f3e97c6a6695f4e759157cece61b26d5786ca90ee5c27d66b1985218e40e12730284657446ad9109a8a09bcd57b16dd6aeed973c225645d1ca9ee24033e36fa233bacc74e2fd3e9f889cc268defd7b1453729c1c867b558bcc567af1127fad3f6c8367bd383a9f8ab1c91a5ef4578b5ce6bad16f308d8c679343869f0dfc475a7d17ee5e7bb3c63df19da2eb66916235b99c4f4fb7f093ec9288cb4b26026301b99ee2fa6ed736bccfdb7c4f0a3381838f7a2f732339e62ad73698a6f44f7eb79da406422f92eaa3cc2670cfeebe808dbc86638b6fb49ee2aa5c0e1239224bb9)))
(br 153
(pk 8 26 0x628d4e6cf954f5cbcccd1bf497e2129de745aacbf7bb259f1467f33341734f5e508e37a3796cc51f1cf64056cd9fa21b79cc94e75814ca372febc63f4a3555f14a423a3705ccd25bb94c88db254359b7e11e73266a2cd6575ca9c8b53b3aac51b93259d4a511c32acc6681b4e0631f499ccf53e7cb9651fb70470a9cc2077c3acaf51a56c3d93ad5d4e66a9a0d32b18cbdb97e96cec19a572a3869f01b3aca32ea763dba5b25b6741b7472732f)
(br 165
(pk 9 39 0x3167ed2ab0f90988e71cb7cf68b0519e69d2f3d1570d5a864670279ecb82c3349046785b176a78ce0e01afc53ce867b2e1f999a63cbedf179d63ce038a67bcd9d455b2a19d9e574e62a7f2e8ce27e7303b38119751c1895176ced34e34e298b7c3ed9038e6cb9ec5f9f3cc5217c29e975175c3051fdd53ec75975f49f8bc556c4173f67bcd9c65c8b96f0a6370081cc79176758ddbc31553ccd33dcc46d767ba70af7e39a8e38c9738dc5388aac06622f53d9cbf0f0bff118f28e2cfcadfc414f6f30af58cbabfdc28fbf538ad06735444f671cd9edab658e1909a942929fe2110bbcdbe39b3414864fc0414bc390988aba2ca3d7720158f454b8bcf65f43865c67b90521f08e6510990d72550f3b1c4521d788ae48ecc9d91ce66b08bde732309d614ec7217e1e1781690a4a517d38733e9f9325389d026496f0d458cb8293fb91934e2aa78be9916f458cb82e9348454fe76385f72156382bb78042eab4590b32cfe28b86055fe6cfae0a4c41f9ed0f105b0c8cecf69a95f1335be5706b484cea8b05c5ec757bac06ab614b)
(pk 9 36 0x651070f0fb7ccf336dcebd95521e99d719f8f133a46c1bc2c33d936e2fa68fe15aa9c65d9d29c2d78be056694a376e63f5cb7518306cfe761e7eb0f84eddbf197f307c1fb704ceba4cd1c32af9a8f8a53f6de4c99ce688263656945f5a9a438281c7299b734919d71b9aefd51f381ab3d3b5da5d1c3664332e38a7d2fd5341711e2b65bf14f4516cd1ed440e23af27d9edf29e2e7be1075ebaf2bc865506a27645d8a7f054342fdb7a7d36de44cc33d399abd84453ef9cc13a8f8e18d45be29ae5ef603488fecb3262efcf3865dbf03a1f321b069daa90f8bb7cbec437f4f9f0151c4f06e95a66325a7d330bf4e66b6de386af79b98db7b2436a79ef54c58dc85a0da4eace0b99e734068b159444642ccf0d8feb86d29f5ee558e33e5698577e668fd3de9d9d6543d55a59ce6a2fd6992f12ad92b8633b5996dc3e90e0ab395867b9839931b51cd34e339fe7d7d420e198a5532c4d666bcf5c67a5828ee7eb9)))))
(br 166
(br 119
(pk 8 24 0xda24d68b4ca371b5ed2da7eda86c0be49fb371a62432648bb852a3efd326fc32b716af3bdd107c5b68e2ae8f8bfac737ecc12175ce51d2def9604d13b1459636f28e4efc6a14addaeda63e7767ee499a6fbe334fd2e3277e3d6f93fc552e25ceb4b1b4de639d8e7aee7d0a8e72da7d32354fa2ec963d610fa4d0d9c97a519f4fbae27e8a5b4ca3487011d9787321def8a1265cc8deb76b802e07f4733e9f48726ee62ec96da5f7ce1932adaef6b9bb4723a1bff817667690e2f73c55e7bd37e3ece4fa1b532f395cdc5dc11f6ab7032257b473f4da37cb67eff86a4ccdd473b087bf2ae5b0a51d7f8d56ec98f83626408def75e8520b849d8969bcfa6b27d6725b017f9afce3dd727)
(br 91
(pk 7 23 0x6d9927e2f2a118d8d4edaacef3af106ef88e186ba73e698934cdb8e7ee48725340e3dfd479561bd1ec9322b5da641bd61cf4c5472e3158646a671175a7d2ac9be989f26f398e1b85405c9dcd1f7a00586be2e5c968b1ebadfa4f86ef3bff5cd34fb7e69c5b31d632dfa7ddf2f46a79f1516386dfaf0378df5a7e6b8e1a6ecea7eaeabdfa1723dbf3b)
(br 84
(pk 8 32 0x1fa3b5fb010d08f47616474ed0f117bdc1d9ef1de399074c5de8d1eaadfe4b5523c327b27225040bf4edfac276611a5c72698c237d6a383736464575e699a6da2f330cd8a2b0cb99dd11fe61fd88b2425c2ea5c73e301282116639d3258ed8aafb9c7b23a4e2d77e11178730dd30358bee3957877c60c8928ef3847a25ba4deb065ef16112dce653d351629a67362c5860e96fd7cb86dd3511b794d6e1bab1cf7e1db32a056dd551add16f1de5ab9a1e2ab0d999cbd783727609477b1ce74156d1186496ce9edbfdf04bd764e47689915568b6fa52718344ea202ff468dbd56638ab97eb7aae99ec7c379c3054bdfa4b3311fe767)
(br 162
(pk 4 8 0x34a3c46ad7f5329f59d09)
(br 77
(pk 7 18 0x2648cca3e8abc9cdf835ec0de30e1865bf1347b2f11b98abfd8a8e98afea60ec5e4e479ec871162de8f7a6665ce7b8b09d2c2308e118b0e343f4aa3dee660d67314d74ddcea823ae7449dfee325a2c47bd8d92bee673379c05a6da1f)
(pk 9 28 0x991388c73b9eab051197c41299024697e983fbf28e754c852e5d2db043eedc927bd34ce470ca873d33d37e66e78092c7a4463a5b09778b511f542a4681750f9392c9b8e19cd45557b32dfb5d999d84e6bfa0aaf41f323be697a47f456bfae76fd8e4b458d6bc23e6e06d17b08d3b310bcfa070f4bdcea3b3bb954fdcf52ebd1c9a76e353d8523d2dc70ebcc8ad76bfa7dc509c8d6eed4ba8b0da45e8b55932da06dea3554ab4c6de1b445ba36f7199957ec248f31ff4abb556eeda496aa997f8370a54d1e938d4de1b00babc4b99957183554eda66d5cee67b3f5564b551a8ed5e0b0d470f8527b0fa73c528cfabfe103dff55532ef273357953b45b8cc97b3f7146dc152e394f8f40bcfb9d31d92ab57a2c1bb486dd3649844ce09b49cecd3bd1b4bdc669c58453ea31a5b9d5eed21b5ef5a7d2a1c3c56fc971d2640bf4f24da6985df17cd615744b68d557b8bb1791e13457a767ee38067ca98a7a6669c59326adf8315dfe75fc86dd75468deae99848bb3f71d5516dfaf4a86fac3ba38567df0c64d5d1b7aac048f1eabd1a22e5d5592c266333984a677ef389d3e9567))))))
(br 100
(br 190
(br 178
(pk 7 22 0x222f1e787894fa57bf8895c542b3ef7523b489767065f0b7e812cf72fdb6834bf9d9555dd1e79c6732e33dfdab7be2478ec1a0f13cebfbd84ba6e3beb0dc8be4f6070517a973bbabb8e5cf1b788c774d0bdfa225c94ce6190fbad1b98f93d8ed4d9f865ebc8dd3efd16de9115eee9b9fc18661631f9bbb3a7d12ef8abd4d2977e98b1c8bacfd7b1b794173d3f23c3e8347617189c3)
(pk 9 28 0x5c91ea79e7667edb8528e8cccb96ec52daa8a879dfebb31662a0a479faf7d61cd7722edfd4b9fa33f8e593f310bb9e0535de3a7fa64fe5b6d2dc4fc8d9c3c4ff5bcf3aeda61a6fcbc796ff5d9b7865dfa79f4dc6479fa1b5e349970f6b94fc7c8f068d59b971794d55cf0a4166e27da3888aabcec0b99157f3f8afb715386794751a878cbb7e65b6a7c8f5c8a8eaa636f05554b62fc26701937e7f2b2d8d5fb27f0f377274dfcdd1a6fe7d34dfa44d35ccf87f63e91b54ba3c9ff90882d2399bb1fc25e50f0485c1acb3b79e4fff5ec65f02d1baf12758b6e5dfb29a7dded25587bb48f7f8dbc46a47c24fa5cbce24a39ab2c48e43bb4a647888bdc60d671842a5baf01555b4a6ff578bdde65c0a70dcc9f3db6a3fb9ef8a3a2a478494faa6215553682e927e6d7198aaabdf1f2051f1e43e6602579fa3a47abc84b9eb658fed342c70c3817967f43f0972570687dc6220af3b393eb93dbb4b9125e5ca7c0dd8088fc2dfeed732743eaf6196c11dc90b069082b4bf6ef36f197ab))
(br 178
(pk 9 30 0x3d8f6e66482470e7c4e854dc348786aad16c74ddb225470ca7eaf535920a1f151aa7d75a3be430cfc3ee42f1aac8e0b88764dcb3854b96caad5ebf8292c050b4b665c2e61e0ba9760cf8d6f32eaf0cbbdb4bf54d139ce43c072dfcbd8e189dd464bda7cfe1581b92186d239de1bdcce8e8aae5fa6de610cf6e02011480402ce19229f41878467e33119d5ccb87f8b07dd6567e8d2143385ec752dc46ab53dec2332ed01153accb83f48e1933f907c54460a2b3cfe41c4e5c30fb6532197ed1d53d56aa090a0faab49a9ec12ccc299edb91332d8890a7cc556b7523bf6aa5e2bb483fdc92c7ce5eac2b134197b7694ffd9e5884e5fee4f99c5e8f3c83e56c9afec70389c35b42f57c3f4db332dab54fd9211752a4b4fa0abde66e4c43a91ef23ad7653ff0a393cb63e7f9321fb931299a8ea2a8f1faae123683708e73093bba7e1b70dfd1b835cf58fcc4dd9f4c736f0666ed9270a0ae1456c2208bc0473a1e5cfb817b59205532130ec989392c1148f42c229f4e1809e5d552d939b42a3e7f3b)
(br 158
(pk 6 16 0x6d02cdda4b86f9a2254a3cfb4b6bbb77aab6abfa7c17b902b24cb9370aefd85ee026d77a346a76009da1e67611974748473a9b9816bc3eff)
(br 196
(pk 8 24 0x4fdba4cbcef79be4957f62205118699254a3ff908140d9fbfc56dc2a42c3575110acb694bf64fe7d26f542737e25c603f072246a3f644fa4f470ffd90895282df93a8e94bf7960afea528d06a7d3862de1f84ec21fefb2af17757779cea96ccebf9b36eff5532e5465c9d502c114dfd2392dbae5c56f3391eff1b7adca69b88dfb1c3d20367e4fe6fa63ccfdb236f5bcf85487cdc6dea5dfebeaaa3548ebf9b3a4879770a91834ce739ee87adc7ba3ccb6459fb0b27e4e3b6996e65c0ee11d634a477f9a95a97829ed0527c65c7b750741947a9e5dcb934956703a42d2212457c51b83a75fd01c35dae33f654bc58f37991ee4cba884cbaac96aea7c150e3a95069ef1115f345e15b8754210fdda63e9047fd1546e0dcd9aa21fdc3117cae57f9f3f423853f4365b6d)
(pk 9 28 0x36465c8edb8996d32570edcbb88db275c75c96e54a094c738b78dbc1babc2325d3bb8d4da63b17783a63a5d1f64b8edd72075386421f36abede64a9d8533105d3aa9e1fdd077ba14da6c95799b8773f0991ddbe384d55374a8daf639c1b9410ed0b57c6e5b8a82abc7abf908dbd1ba7ef2d2aa39c1b8566e7b479f15ca7f3e96e0b18e7c48eb671d3e938477e76e33da7da6f232e3f7fa32edabc41b99d551bebb0cbae46de429fbc8aa374dc32f5e7b89a51c28148f42c1b9b5552d978766cbd9d53e4780ada2a87bade4fc763685c54447da5df6e0dd98c2c5c952743ef8b2c65c1475d95fdb4858f77b0579ca6122b9231afb71cedfb4aa8374b756165c9c1f51dfef66769b8c47953c98fedc12cc57f9220523c44c5e4daaa6459bb7e5ba65ded7611d8e96d3f1b7afe2de39dbf559f0d)))))
(br 178
(br 82
(pk 9 24 0xf4cc8f014fa0a777616e61a8b11e6a2279125ebcf9325bb921eaed8222dec6c3790d9ddc6a50470cdef0c478a37577c557173f9b71ec7b09350ef631ff4745714d645ef4f31b9fa07ceb7eb01b11b05327349a4e88868d57f5b95deebcb7a697f4fa65c008e1abf8be71106e25d825764a648f094fadd16ce7910b57523a1eaa9923c112343d5f0b8446b9f2161a5cef61ef65e4f33fd6025e274549ceb08ceef7f0ade1ad905ce6af06bfe1bc8c858e1cfa7f93854230a2f55c90adb866466b1ae64255f5527d0d87887feae4097f648082eaf63b169a1a9feae65cec6b2b83e5fd5d85a7d233f69a3913e87d1772c155888bc7604050163aa9acedab7806e5fb1cf861186972d2bd13f58232f332be021727c342393516ce06ecfd9f050df7a9f49f0d3bb9cc728bf22b81764cdac3138cfce330773c047edc92c5a9da14cfc9fba696e1a15be7d1127d737b28e0ac725b8ccd927b311238bd6ef2a683f786577e9976d)
(br 138
(pk 1 0 0x7b)
(br 95
(pk 5 18 0x6d218322f5cb6b384805a9a9f4aeff9f49a4ff5be2af08c7a2d4340e0a7b)
(br 94
(pk 8 21 0x154f39cf14b506f7a8ebddda2af9f245421ef6643d9f2650b15f4390b5e81c46270a4ce4c2bbcb91f7a6b4b330bc08046a51d7a32eb74c831fca5929bc3c572a21facbc1501e8ef7c5c992dcfa2733b900e5e97a97797e918c1994fa1235020291c9a7ea58055c7216e17ed5f43e7e8bc253e8a41ff71764b01d5f43aaca785349fccd26dcaa81702ba86c3ef2f3a7d012b92d9305e05543e0fa67ce64e7d0dbc99725b01794caab25a417814f8a41ff71d54fed330ddcebb6d043f691f320726488c7e11aaaf310a55f331ac2b264b4fa1a5fc65c3eb723c45de3f94d1d314fa646deedff)
(pk 8 32 0x39764865caa91d4723da7ac0e433f716cae1ddce64f3ce63c33bbd3d85e1a1dd2eaee2b02fbd01693a87dd67bc9f23d844bcf432f722dff61f7eb68102ccb812ff23ced7a16bce6a39acf63d06ae4da2bbfa7e178cbb05738aa4d79d2d9d43e666d879fac11321f4b656da32eb1f85f5d2990f3549aa68f4c4235f10f99558a9d572c7a9a3d29abe66bf9ce550ddfec79f01ade88ecfe7c96227eebb8cb8354df262037c8d6be31ff27fe1abce4f6c5b3c8e6e7291cd3e457ad7f36a4d1de29b2bf8822f3981cf0cdbc36fb72bb4b9ec5011ea975775ce9fa7d72879b457931d67b87c65c32c755258357384e0254ec03939132402dec3b635e0059976b62a7d72879b456173167d)))))
(br 184
(br 82
(pk 9 27 0x47454ec04fd39f929f113f65ed95c8cb98e77953b6e4570d0f804ae0d5eb8c25739632e46b13b0eefe32c8bad16a380bcb4c65cf75f0585ea2d5f05c74174865cf612478ec571432ffe365e1abe764ca1602d23abdbcb141dd7ff8c5efd30bced3bb93be7c0a2f32e6f3386a13de86a75aba1e2764b64553e47f9c44310afd8547c3432e9fb92e69a8b661993b483b272f794f9935eff5fc65dfb33b987b317be490fd3562faed21157b99a9ed35ea7c1a05bf8cba2e0b7f8c8a1a8cb9ec2b16197fd82c0edc9b28b1ac7414861c4451f0a9799cf26b0c998eec99c1a94a61bddcc34ff6641d2e7ce0b8edfe616ea273b4887665dc6bd0341548eff0ca7c270b8e5a6e6eb3380b325e6629e044655ee6f07cb90fd3c65eacfdb103e15a44b848522a8ea3715b411c2feb9e230c848bcf3cf81ceeecb35aac76fc5fe6d157ff48e0a190f9a5ddc138e037222ee424b9f2ccff358285c72474c70a1a1799f1832b971d35859728d7f95033da66ab1521c5e478470fb277a3d97a1426bc5743dc60d73c32af7f8088c24eca785af957d4d558bd8225893d80997df)
(pk 9 33 0xa86ac2d1bbac1732eda9fa6ebfb7665de621f068146d0a97cfc8537083bad2ef005e757f310fde97a2b8a0c4bc56667dc61976bb3999d2ae3f3107c89397fcb35854e66b7cd8d5cee7a973ce5676432651e13f1848158d7e2f773cf2685724c45e76065f1e77773c552e8bcefdd48ee3571c30cbb3865cae3bc50cebd23cbfc83f5bb93debc8680b8ba6698348f02978498b668e054dceb7905fb9d556c540b0cb97299d7b26ce3c36fff3ce3ef619ef4f60a125323c3b1f71b652c0c88d1f5e9a9ec1f4b534d665dcf0cb9edfb11853e4d9ce82a4d1ef0b1523c25c60502691ccb8ab64323bc9832121a19752397efd782bf9cdf12221abd86a4e64d9ebc1a1a91e7b0495d4d219aecbb2cdff276f1b7a7d7a3b25d2737ce4f21bfa87825b572ccdf313263e64fcea689d926cfb91e139d9e43470f1cd31577ae71858a99bccfb8d5ef3b3b1caedf8b))
(br 170
(pk 0 0 0x0)
(br 158
(pk 7 28 0xd73e7ede93f2983844a9933f4fa15d2c9bdeab8c96028b12de2dc86b1171e91781d928d0d6f5b4b91eaad3ebce15cc1b6f4a8e3c6ec895de59723277f7acc17a5b29b977336a7c27e879b486f733732a37b2c3e4fcdff472afbfc04355ece3fcc8b961f377d308bd8bd5cb387cf62f0513b4f7479ee4f63860d4dc4b9dbd5dbe32e3b)
(br 190
(pk 9 31 0x1a423df37d1e799b97fab0ee3a1a7ade8dc36c78bb05bdfaac3e95dbef23d17b5d864cb8bddf45c7654f21973dcdd8f0918f753d88f7cd68eafe0d1ec2bbe91cf2e61ee2ed214a3a73217b9be65cde26f73b2cdbcf270ced7eb9aacabe5d66ee45f1f95488525532f3e57658da249fb10525bce46e056d558bd0f4fc9faa0d45cb6361cfc8c9faacdc12cc0a357b8528ea7e3e7f86f55ba82ea79dbc129d22e65c2a5e36854dc8712dd5cfbdc9f8d26e1b7e4ea89d4ff78aecc663f72551c7fbf8b314783eff4b662576592d9a8bebc055517a9e75ef0e639ba92d1e1d51e4b5cb2ca60b7d12e0d10f3e11f6cfcef32e1527465e5b25b55af10e3e4fb13b5543e290e75593f39874c66e25fb8177dfbf465cc42b31981a6296cbc3eeb6dbd67172c21f82e5050f3266d01625c9fd593f1636f6e8ab9f39ae57af71c39b8367d12d8cb817197128d23c867ede988db3e87c32ecc453e4fbce64de6e49f36f197064d49f02e3df8c7cfbc9e68dbdc6f3b75171e8292cc59716af02aaa2e4b79c359c5e7fef865f1ce43adfa62dfeb7aac8f9b8de2352e0bb2d84e636fd3)
(pk 8 28 0x1b0c17cf92151e11d3c2447cc8eae5c3f25899bdf70362d9301326e67e096623c1404e471511a9e842900d9fcf88d9612432ebb427c352e84b1eb91d72570e7e4e93f2aed265ba9860d0b173973d07ecb7bb08e4e474a4a69741b8d578dea3aceb7517768d8e700a7543a7d1545da423de530a5ef7a9f7cd27c37217698f39c9daa4fffc9f887bd06eed7f8e796c6ffc9ac44eae5c871a9dad2234b63ac76e42aaeb268f31e967f9a51e4389c45db1a4fa6ea0993cb11eb9ab71829f35a59354ed11bd10e8eb8d65d5404a097972bd66da0348c39ead791ba5b0959725a1eff08e9776aa4ca5b2982a7d5fc6a0fdfec9874cd5e390e73d1b7dcaa36dd77a2e65c06d536f)))))))))))),
(br 109
(br 122
(br 110
(br 160
(pk 9 38 0x1de1da246a6faf7998d92ddf8a9e129f5ebdc8d1f7694d52420a757f9294e929bc5ab7a816097a2c5beec0a87a45035f362ff213f8e2630fa32383f595863554bbf6a2898bbc477fcdcc5b1d7cd7aef0f8c5ba7cf9bb37309770fe3e8d6bedc62b711f8eb1a6eb887d31b6b0f10fb794908296ffe03e4a445232dca7393762c143e5bed4a090ef0c8be15163b8c3d6322dff375486462e354d795aa1047179f990923f9c61e9f54bfdab79ddc12f364a9eff313790d504954bdcdf3729d4638f9a6446ef12d243de787dfe2bb73187f5777388787c6f3911e3c030c5343cf4dec908e239b985d122d8e48749a71e8d319ce2a537d22331df031c797761b7ca15e4b35998c74f6e352beac3316e8c359f625306f1fd3bfe6d54f426529e6f0a318930f79bfc7c49aa12fc0b32ef9bb85cb72bc176eec23904aa9982e63b9d950f7308c45cdedd38861a52990af1e392bb26fe635615111e959328e72c8466f0d665e6335125ca3829ba2eb9db4b73994f4ea1e24b773184bec5760266ec788ebcaecd21749ac1702c64743cde645116c4726e7f45c23b9c737d8463fb74e4e33317a2d4612f22ae745d37786af77795bfbf)
(br 167
(pk 9 32 0x14e3cfde8d0f4e22dfdaca0b098c3d0b87b5ddcf1c72ffd0f3bc46fb0bfa73528d09ff44a7f33bcee33d22fea371035e87ca242c70a5a4454f1dd4e5918b5cc8a3cc99edfb1c8486ef5e9aebc53b4ffbbd2c53e65ee35052100b514e6c73331852bd5180f8c1eb13ec48231eab511502c239961e530f84746e5c1b42cd5dca3f9c322fed635282438acfba728e34a3678ee45cd73219a9f8688cdcf7f8fe6b63a8e221979ebc357c4440cf3899f5959d2be8a80dac353c861bc48e584aed959d10b2c3ce2658d6f9471726eccef3f8097ddcb1bcb344876fc1fb08c624cb5764321ecd4b96f0de9d234c6ed7988d377782965bea39097ec71b06f51cf4c74e0e70a58cc7f4c307f2cb2561121e7f4dc84e7a5965e6cbaf3cd8585c121b2129af167423b975f592a7a1e11ee937e6fe476adea058866192287c14ee61089dd829946b2c245364d94c2ce8a9c966742eda925fcc988bb4ed4def4c4a6246d65cc992e5c33c609030f532a28707a25467c5ee5a49eeca3e510b93732bdc84c5cf15cf855b4ce8fb33dda403c781fb99dca2379fc57894ba9)
(br 97
(pk 8 25 0x9bf9e9cdaa6bb58e9f45d058893aa31a94d36f72ffce0fb0dfcd4c234e5bffb976fc872e7ef638f7c779bbcd4a7638f81f359f0d41ae3abddbde860f9b4778ba489b9d47da446a43efcd3e736eb7d52590fd747cdaf1e8929d5284df8f5881fc487f496fd7f6fa74e623652c88fc6cfb37729fbde62487b7f5ba9731bcc634edf2ccdc3e4fa6f0f1df3e2a49a68a6a97fa1e131734d1851fe63de0fd17406c2a6847171abe3165ba8d9d3cc9b2a2090a49e78f3743ac729bf6439d5da5bff9ff527332dfc323118cf9cdf6658b86bde6fc477c8bbcca67d9253e2372e195971)
(pk 9 29 0x1dffe1f264d622efca3b83f5ba8a1b31b11bb8f965be29a185696df8d74e2648d367f8fb1c8fc6a319f258ff1600e6d450f9cc36318bbef53afa4b7d8459e7223f513d04672224b4dc3e6de799631e29905b4de2cdaae86c877c54f11233899e3d73d52a35e31f2f8d46120d56476331e8eff114f8bd5e1181b9e6d6fcf3894dc1fa304d3a4996636fd829f3585c9928d3edfbe26b26e06679cc3ea78c9d1a9318ed0a24a924a64eadd31b2dde8771e38a9c724e3c42a71e6eae98f4596bca3719fcff6fb88a27f3919e3fb75ee8ba036938886e71663982e25d97d05fcfaf1c7fd4f77aba634b28deeff0939bbc3fe65e97ad64b25c73a74228f9c87051ea8cea07597769b4b27db9e51848f59e7f84b767ca26d78c97de71a2f24cb36b28f48cf390e48e2be6489bf519646a42e276933ff4e2ca3f19))))
(br 98
(br 103
(pk 7 26 0x93e6ff76a2eb922712198dcf2820a1f23ca73894ca09c82e0bd268ca31929ea9e61f51b3c2fe9ce6a7bbb3887d0892f605c1fabd4723d849e23f5bc5819a701cbcd6c7615355fde51a9)
(br 59
(pk 9 30 0x247045dde9b9cc62ac2048f86e731d344f578b27251abd412faff11fd38a85c47e115184ae737f3ca22a0b88fe9c2599373687d7247e1b798c9fe022282c251aa79540be3a4a9decff310326f45b30d7754abfbc7f8de540c3378aa2e1f6d58a0c927b67909a4df01fbca7739ecef62679b40ba490a3c43947d271f895970ca8c0dfccab4e0e8cb8b4f315cd8f34995263449429f26e8f0a0d49958f4a43e22a297f8a37bd5c67511aabcd884654d52a628d9a4102f1525722b7bbb0da6fbe11830cce6aa11d9dc3171251f8548f67c3c506ad3530c66e2b1fbc8ac137717713c5c8a06b4da92117e17993fde4dffc57f78d985528b6779bca28dd8af5059e31f4db9caee2bcc6a5416d044e2c4c6c113d84724dee74e8efe5c8c2f61011151a9c8b63d3d86de66788c8fdfe46b6c5c238313e7b13d88091ed211a719ea619119b45347e42b218e9ca6ae9ec328788f7165dfbf87b0fbbb46b1ce653150911a963c1f468b6f63d4ea353ddde979159d03f525dc37ffa0c121549df0aa74c5bcaf32cba3f3d5c4f3151e6922a14c46d7f1eb4e83579ea6a1965ef21eca463776db7)
(br 180
(br 58
(pk 8 32 0x14d57866435e5bcc31dde9a2efb532f7c99c78cfbb31e39d64af2cb3cda29a2eec7a8c3e23a672f7f7dba8d1d04572e7379964da1b7685e92678499867a77c69fe5482e64f3a20d59d35bea7609bcc5b03fb563ebe8f10da8f0db6a1f6488f64576a3423abeb76fa8f1192fa3529bcea686247cc3cb28f11919e8594536d261930f2c3fdd9f11aa8f44f8e090ee7628c70d5de597f92516f61f150c86f29cc8a611ec4921f7fbdcc31174d17a118e3f2d41023dba7418ed4cf0fb7d8a51e394da23d413be64c74e86bcf39e3d497b7687b835dc47e1e9de49aa70dd93aea82dee3a8c81bba22af13789236149ad4f10c297778a62de56487d1731492afdf1966f5048cb2e2cccbcd4f153c310d40b6288d9530ceef96926787a853e336231d3d5)
(br 100
(pk 7 20 0xaeabdf12a48f66075770fa33a47d327863e8c8e46ed5dd73adc24d4c522577f5048feb8232d0996c46a6d7fb4a8e0df9755ea2155c15ba78f3c3347953321f55dc456e42f509de471991ec19f04bfd3e2a4790864ab32b27ad39ab2c32ef0fbfd55f137779dbc8eb757dcf5781d4d6088b1863f2bbea2dee7638d5451531861abeaf66479fe32577c533d7f2e7986073d)
(pk 9 28 0x692a492f676cc86f552111ff9452a7ffc4491bdcf21ccc49cfb710979de8fcb4f91746226b1e7436593af51bbb3f0f243f753311fdeff55a6992872ba0fe8e10fe1fcd0d43ef551cf74f06c6b4623ea4336487e9b8ae7a824f819991e6b9ef6ae8ae58d43377bd97f9f1ce3335a6cd889cf43dea5e2483f6fbcc36ff54922aa957c36487deb63f3bdcf116d8a777cbb70678f15b847f86c779e487cd4360fc458b624d1916c7d19606ed662c3ee7bd547888b746aaa905b4fac7e22a68bc6aaee0d781f98a23cb0fab75ce22c15358c4cae4257f315ce9f358bd166f7aefd4e3487ec7f50d91e5e4763d5c8a6f046b72450c346eaf0fc73c88a577f0cb9c7d43d26b2d63f609bb9b53bb49a37847bfaee4789396ae4543ca3a68a9bbbc3c51475ddddd8b6678b91456f4c32c9e8f53d33198a0bd8f763f07e2f1e87a8b6c1af3183d66c14c3638bdcf319ade1efcb2647)))
(br 81
(pk 9 32 0x28b1317b5133d06f33e6ba98c55da21d991f8f366e27bd3ce62658db8f6aabf9648fc51469a48e52f5251ff048f4b99e0760930decf4119eadc3f0f50c118d6a8c87b2bf376aa2a49b326aa20fd848b651c13914b8e4d79f9619aba0e965a4ea1b7f8b72c9a9199ea90d79e24dc94715da7321e593a0fdb4cb799b4bca23df5538c622e5123595490d067a19d3709cc3df50bc7a1f8c656f73c79ac9ddcaec8fd8ee7bd49e123b047a2eea93683f6fdb9eaaa378f61e31ea8f4cd5224db893be7311ed227840b1933d64719929a1fb9e2fcb14d07e2fce6667b4b8cfc254fab1de18adef77384cbcd727139a7d4757c56f22dbfeba43d44f58227b7e936aadd4e119c5527323f639be5fd6748e2a5f297f1bffccb29dbb7e725cec1314e7d4164e5be6f549976e6d77687ae721a0dfea36fc56f22df3cd20d9caa8afa9c518acbcc62234197f6d5b86ba5e7ee54ff98e922b798f7254b9bd5eccb0fc9931564d64954bd58eb973c63061cc5ce61a9ecd60162dea357b1c35e7b7e27e92feda658e6dc392477f90f0d77)
(pk 9 22 0x7c4cc36f511965e6f39ad1a070c9a50cd355da03d3f785253153e2e3fe69878aacb523e6915b906edc7fbda2d455d2194d528f3d4b28fccf2a48f04ff9ddbe2a920d64e61b555cbd9def5b743cdf02c7bd1e23cd5bef75c8abb5554e12879967d99a4f502663e3bba95baaa988f332323f31be8f7de9932e3c850f37f146f0eee5dedcd29d418c70fccb7d06c5231ddf7ac8ff47aa484c5de9929b88843dff3177aa4c787a9ea9deaa5919b8a6689521bc170d7bf4916d46675eea97f8df3205edcaacab761a26fee760967d62e8991bdeced2a4239679fecacb06eaeceee7553d1aff014c8bea437f6908b28fc7b2167845dd2ed57662595c93a47e9963c48f12af3c5903f994789d11bd595076eda2c8f38cdc8e63feed1a8f63daca3c3927f78376e6d14ddaad48054c4647e5508ee233047ff5467b113f5405ff52b73ccc77ca733ef18fdec52caa8f462eeee5d0f5388dee2e8c595527311aaa13fd84c50f65639c4854666fe1d)))))
(br 88
(br 103
(pk 8 27 0x49e79e723c9bb1bcc46124aac64f79dfe2470ac3f18fed77647fea1416339c98c79439027fb3c3e89575cf7984b3768790c557f33c7761793009caa87d318738231e52208ff5318e477234d04d14c998c0ea3bd4ddd7f05d822475757a13d0dc647cf111bb07eff5e82ea3addc607012f4e48336a6e23323bd5a55d1f2f45babae7e0fa81e883595bcfcf7a8f3e9493ceca86c732978851e73f0d185e3043647ff96415de1f61c98c8432ff82cb5207368ee5933cc432f68b)
(br 158
(br 129
(pk 7 22 0x1ffea0566e238efb9e1b1c4f53737d6e2412da05620546b2de6a31504a14916e8b3d7b0f41c0acf19e321ef79b5e34f10cc5b7cbf416dd53c925bffb26aee45a11ce6b4b0c3ebbc1715b9e3999)
(pk 9 31 0x4953cde7b368e48585b57ece6dd41b7c63e624893dedf1b0d68a7fd1bbcbc647399e1cd87d616a3c59322cf40cbd8bf9e65e6ecd6a222d0d19cf62d8912552713046e7ca5cd49f2193a66cb22f8c251bb3bc0e2190c5d77083f724ff8471254c71a74ccddc9bd3de635f50b6fa29de7798bdcf8f71ba329e1cd6ae365c288b47eaf3198db7c799be6e190395db8e3cb639090c72f53d4ac6475044fd58679a8ef10b856059bb25de7371996a41721aa2bb398f952ff38aa9cd460b8f63fc0b0bc9e2996e8d0fa483ac79cd8595ba1b41bcc91407553486ec4b7c907b46e24dd6fee059f33c8fe1e3fca362e2368f944331a1a8128d6ac728e2c7fd1a122c14c5ded60ac36cd8b63d21a8f13770fa2786449057780e0abb88a89df6f3e37e0b87d9a345e27b2c874f1983551b349f30c8e2272e30e4ccca1baa6219fbb90aa8519f987af3b3d1624a8b86f627b086ec5dbf7a8ec7358c8eae8f50f15b9e19317fe329619fe4ecd996738ff7b149ee3e873811105cff6ed1a9e0cd110a9ea651491ecd49bd599))
(br 180
(br 74
(pk 7 22 0xba40a92f355779d4123e07f52106b55fedf0da2c877c51a43469f31cdd425418fac5bcc9332bf89269aaa922e66ba0921e42fd555ac4907da933ddeae9bb8868d1e45aa9248717a6c6aef5481c8b13961a91e321ea2d934fb2cd6429902693a81ff33bea85d8935515fe9f34d1946aa14edc9864aaf72a55bf9548fc92a3ae9f3555de19cb07e2c0aef47b3)
(br 184
(pk 7 27 0x10fdae5cff781fe6bfc05eee5d463bfcec13cc1d24751eba7fdfb79f767aa61d8fc4352e3e87cff2a58e29a4ea498e867cfc934e163528c8ba5dcc9861f3aaa493da73d4bef8f321eec147562ef9914f0add79a8a8d0f9df1d1d664a5d5dcd4e624a67b449c514bb3533047d1270b48a09092e3dab1dec0ea2c6333de3c7798deefe19)
(br 194
(pk 7 19 0x322d57b98ac54511efc73bb5322a5c62470cd53bf48eac4de13a1fb19c6625498bdbfcbf7b88b19122bd8f547bf74a910ccd7469aac5118e76d22cc11951848d48fc7b73210157482ce70a1def6aa12c54f23c3279d928d7b829ac47e953c7b820247e61730c472bbef88fc12dfd480b328b8c24cc7d)
(br 254
(pk 7 20 0x5062da4d649555151996ce6596aa490380abba89a78ca36b33247326675219891f9e730db1f63f1ed9642488aa092544cde70c848fcf047c9a5cc99861cebbfa99601e78921e14ea909541bf69921e9d0ab6b1e98673e8aca09f5df9ead27a6963)
(pk 9 31 0x1523ccaee28202a7a54ddb7f0f2a88e78a2c23591ed568a6ea61e508c7c23ef0d4f643fdcaee922243fcc20ff8f65de646d4245bd78861a2dfee78f74891de6e059222e1655a785bc8caaf650491430cdf5dc42d33826d5cd30c73917de696365f5091431ed3791b2bbd30c7396de3a8d2f63d9194c3d9bfd54f0d449bf1f563faee1d68f1c1211ce377058dddc28f14379d8c87660119069995488ccd94eddd33c32a0b147b0f4794d0a97bd23500891d4f5440e4cc5ac7e09548fa3db3c99435dcf0dc78273c64cd94c647f767190c05162dbcc8a193d908eef9f1a590651e6ee21d8fc3da8bcf0e7cf1f6fa4456558fc6a8bd26d482c8c71a82ff51a8f3e973265511cf10ca8ad6f1411ecdeca1955548e737707ca0f8673d98d4e6b1fc3c47e479e1a4b7c1352064438bed54a5866b9907d33dea5f041878a7782524cf01210c873aca816c79b509416a24219e7b28eadfbbd1ab2e679890b1ea5c335592548fee89277b3e619f340ea2126b7aa5823bd1e11d2210a548fb7f8ccf39f5d24bce02719cf219048b6961a2d8a739f3423cfaa73c642accaee0735777cb)))))
(br 59
(pk 8 27 0x1b47c6f15b9e3d1b417d4773fc66bd5317b7c6a2412dfaee3238ac4f71d483e777ed4fd26fc190f2307b52caa3bf86c5b9ea970fbfd82df89e2b469c47b12e7a8e6b51b8c46c4328fd49534bfc157f0c8a91e022790f98d22af511a91dc859311b7ea8f3f547e3339e241faac308d74ab0e6cf52f08abb824ee0bd1178faa3c3181e8f14303e0fd990cd472551a805bceaeec705c1faac3654d80bd8867b1cbce2f53de6a5c36070110c6accc9d14a31acf123dbb80e0948bbf1ec666aa2ff1bdbf1157723e9a4d93d24d21595de78a0c1711a4afe0de9223627ab689e190f9fe8fd64662ab32c82c351d82479915bf4921317f9afbca35554bfc3e27a1ecf)
(br 81
(pk 8 25 0x1466f98952f6cd5dc774777d0f5771dd4d63dfebf97fe6731c5644931f76386a3bb8fb4298f411477492cb486378abbb098d96bfc3c8c337164c0f451edfea98d1e7f70154b685778dee6459678236209d231f7369efc629bba97f8a5ebbe502e236319bcf9754575e7aa4f1cf609e809c94423aa591e9ffbecabf98c0464249ea9a32665da73f491fc63911e2025b89005c75dd367313c5e351ca4528dac4ddbb30de13f9eb205d5dde18649da243d36bc8e6963f5)
(br 37
(pk 9 29 0x362302ea9276dc0fdbfba1e0a65586578a232824e9e605ffd6ea7aa70e92de67d4a95ba4534bfd52f71dc23dfc551b4c327532c7afedf27c7b4951ff88c47e3eb27f99aa464c5146f6f53d4bf645a6b81611cbf8db16c8dda975be51244976b11ef0f66ef267bb0c8c49e18c3c25fb77d516f3b71e43f81651aab89cceecf353e64e683f52dd3a154d456ae90c7a2f491507cee714c80b257f7c74886c92482e8a94c771c8228529f0951388c59a3c3b8d946c9155513a24e29f11e3679b10fac8ef59096924b7e1f13d06231a53a2788d6e4909511efab2ff8b7120bb8c5565ddeff1ed553a6b23c4f5fc7738d4ee85363d454c87c54269ad468379c1432b2cf3691699ca3563a64bfa822357730c3dc661a3b9ef6c1513cc8f34ff86deecb4627af437afe732661e650a1be0c36322bbf7c6747bf04177ed54582f0d1ae78f4e2eede79f328e67111dfea8c48f3b862fab1e23216aba44f0dbcc64562b245bfddada63c99c99cd6ef3118c61e663e01decdacf3fc48f6040a8fc12533d8ab26cabfa65de6264ea99f521d)
(pk 8 32 0x188a05c5bd87edc176fc4f51d8e3553c5ef71ef8d9351ef298c39472f6e830df798d7f2328c3199ff71189586479b54c93169095903719d5399ffa4d306233b61e12df9e853c8c9d64999658b486c32771accd9309039fe7b5204d486797bcb27fb89333e3bf9ced091ee9e712656e8353ddaf311a889e123dff1c599db3ecbea18acb3cb76577aba62acbce33ffda4e2a2a3095482362cd1e45a885fc6663b81)))))))
(br 97
(br 86
(pk 7 17 0x9a7aff94f4e2be651b116aafb8fd8e9265afcf365852a9c58ea7a101d8e3e47e24f78cbded28b64a9c7a22623ba3ce3f79ea4cb03e55548757c145a993a726e45253c5f12a7bccb71bd)
(pk 9 34 0xeebe9647377352ee23514170c88f064a81747f9f960c91ea097a3d4383bf3d6473907bcf4dc7d08f0316f176affc4bd71f91f8e71fa8a1f1cd3471ff02f4e1acf96473882e1922576e42c9e89025cf4ee7d9415358e13e73fd964df269f5ca9dcf090bfff8291ff9c857a6279f1ceff9a47b2c0621cd4f439ca1fe7a9f655cabecb45b64cfe176e788bcf5d04a9c548fdeaf6f0fbbc058bee5d34221726ef5778d56e478ee5f44555370d848d4f3f1f9fc6455bfb4864b7dce00f2d72ff79864cb12f3a7c6188fc92712cbfc721edb9413ec7dd91c06f391e9ffd83e2a123b97faa7d9657247b682ac4cb0f429c54579d2594326d08eabd45535216f8b2a8aff3dfcfa43d21c6a22c5798923c3159bf996c73b8e2fb0d54b9d47c0350403a6d18e2e7b28e53c5e73ce9ce78c87c0debac75c83843850d47de647eff11e31c6786e7de9c68f7f9e746392a910e34b83e58bb5cbce1f53ea7cdd88fd8ebd0d5c485fe04769a91f1600b17ffe24841f38f47162438668cffbf9ba22773ffe27b8f9ea8fcbfd484969031a954ee05e30c8f4e3f887c72a3bd06acb79a4bec223508a8d267c03beda51e18a3c923f916d7aff4f97a07de067c3518171c72b93ed96e3f115144e1))
(br 160
(pk 9 26 0x65616a68246b16690219b9c30d4d4f9a43346534b9cd444728bb29778720e53425571708a0b18a0b166e31b1573b772bae7ae723c403afa31f3d477fdba376091c0f46769177e2d8e7889c91e1704bdba1e18c47b9caecdb4e317f94d236294137984f342ef4a57af7163fa33180a7d29497f87d54074b287e123d9404daae82e394f90cc9df4e12fb08d3385ee8bb8a0cdceee179bc144cb14798b62fef004de237382e36a929bf765b804dffe5ce73845fe7f0bc37ccb68d37382eb24dcdd2ef94791524bc54c3e995bb8164ea1efb1844b9f6d6182e6eea698fc2390bdc618bf9a37e74b71231987484d511e634c8045dc5e3fdb82ea70dedd3908df61816a68bbadf2805de48e4c8de50555b4f0c4d3f041231a3c15c66d6657a42ed3cf3e1907cfe6298d83fe0cd51255d8175be5063999b8c3060e102125dd5d282e05a9a9b865ac36da908b773a8c175fe7545d110c358fc0edd1785ddba10fc2f745eb772eeffb74c96eeee45eb0c629b9c415fe995537e09858fa1c85c2f7fd745ce3e5385c6f4c861888105eeaff8302ec651e12646424825882bfd06dadb88c970499bdceb26905d37c53d)
(pk 9 29 0xc7264934611f96061f126f43d439833e29f7af37f812595225c645a9705b2305de6ed1573c85f19922d1e14c848f71c2651a88b9ef8d48f5858a9353e3fe0449515f1bd1f64911124d552dd1e87c8751cb262c2a2cf8c4b23f889537add2f125374e5ceb23be224e40d48c47a6e1f54b771f2d368b10cfa9fbc4194559427d9b5e71bd374db3c1776e7d879ac75f4d40b7f16e90bfd7a439c92c1cb8af5fef3887e2504971c4058fbc15386b3651c1947371163264149bef3fdc48f2975908db4cf1c5083fb89e8dd67aa594e21f47f3ede7050f993bd616025489c71c4ffa3c2323dd8c9b9e932061f1462c9eb898d37119f66d0f94751ccffbbd8e151c6f5fe1f26d8f3251d1c9643c0caef98771eb260351846ba711c4a9a932bd1dc171e92c9d609ca489b634e20ba30568d25e6843d1268a24f74d9861e713ce249be293b5279cc5133f541f0ca3f))))))
(br 117
(br 157
(br 98
(br 59
(pk 7 24 0x1a9d46f06ee27b4ddcba2e731d47c537fa48c58b71a45c64493353ce372249518928f51f6d0a6c44acf1ed0828b1b7717f9ee8e46f683545dc4f642d733cda191ce73150176dfcbf8e220924d58a9b7b787d5d2ffda0d5b4a94f2987c92016f624e08c6348d6298bb62e389cc85a2e379b4c43f5a76a126feb549b33ef)
(pk 9 30 0x7b1ed883f174d70a8db73162e0dc7ac5ddf0d5d41f7329bfe02bda3c365ba98a77f7b874f539cc8a8c5afef0a8c81ab30ea34367145c5ef72518ade3a05b67bb4bf82dbbc145565d8aaf0af69ddfa86d1a194cd5248aa92b23809e6a65da4a77ccf12bd56e2b1d4aa531eca6ea6aed7aa5d33d32c467b9957bc9951389cdde67ff873f52f223dcf6994699eff4c3578095f0b1436379ace627805fe99569aeba0fdcf1173522ed199ee6c9900a8bb637d4992f0d464f50f9ed1ac2997680599a2e83f256d309eddec123ce6c5315b83f1cedf654232b3b146f08e2fe1f916d8a36df512acd97f26cde1b5b94d11dec3143712fe5782eb156bb4da11cdf91ef0d30c3eb9caa2cc217bdfdb51ce9114f6c51bc98794619eedf5537d275c2f153987d729933d55da8d5b8ae23b29b79e330921179ccae3799d5e0fdcf43daea0839c6c3d0b90fdf15bb4948d33a1feb37))
(br 100
(pk 8 20 0x7a31dec7a282b9f9e7bbce6db731c8e08e34b825985ce255dcf46d2fc22e7c261b7574d8d719dfc1fee7c27a6d65af05f845cfcf097c27adb6fcaefd430f9edcb7c70522da64a0aa879d9e1bf973f3cc15536afe3d0b9ea991f6b4768bddf840cbf8e5827ae1673dd4f0a99d762a6e22428e9ffba63c6a9733c360ff70de75310bb4da3f955fc20b3023d6e752e5fc878aeba970b9cf6b791e39faebfed80cbfd6bf6c53057f1b2bb3266b8122dbf62f1eb39b4e700856b8090a670b7e0cdb6b71c03aa612201c507f0462dfdc99cb91f4c7db19e6cdb39e25ecdbaf31d5fba77)
(br 96
(pk 8 23 0x12e3bb5c0cd76d578e4ee9b81477b70eea62b35bd292df28d68e87d8e9946bbf7eb4ab7212ee7be2299dd3204f8e103f73d7f13caddf612a85d3d02aa8774babfbfc55eee655155bba99e21c36a62133490a7a9b3627c565c049282d5a8a86f7c5543a3a620bda10c05473d79ee6fa0aff6159db6f9357472caad2e4e3bed7299414c862ab4f3bee87105016672f54f3aa9dc25c0d33361dcce03015c8cf3d4d9aeadaa7fa6fba02b3b70ac3dc23b8cf7cda22ff7b87bda556780dfc4deac6857d9dfc05cf326771542243d07a1599de068f1aedf5799c5d9247a21e3a34e28585725e33116f094136a6c7725)
(pk 9 38 0x2a329041b864296f8e235a56f7b7edf0313515214dc576effad7145c3fdeebeb32149313695a3eed33cb719d7a6e14c78d51c72240db75fb76d694d8acaeeea8dd316fd6a6c3f6166edee1f5dac57fb2adcad0a536fbbd739877eccdb93455c3ae0ce0993221ae2b1fdee2aedad66dfeec36bddbeed1fd999fb530b972b6a99ec105b113936cbefe330cb5dcf878cd1e995c96e063179c14bfd56d8677f778de8d0db156e721936ca642ed51dbf33d269e822c5de67aaa36972fe56b8efa1eb94c91ec16b2b402b15508b6d68938e5696a12af95ddfb337f362f4cae406773749e16e5dc35ffceada9b6dd3a9b9bba2f5a39cb7df1bd26b7e4789ece9415ca1fea097b0481128db04b88c9a1f4f75c3d021e81b7e08d53b802f5650535aba47eb8deaf0db054b93c3d2b064b92ec44bc0301178f52691713c5e49608ee22ca26e100d32aa199b0227baeb73689e021cfea0129bd7281915998f44d05cda6b60e1579a97f7a80c3e83f3770d8e757a4d03f72aa0306e4dd700f86335caabd76cb72b2a9dfbb0a7d50fa64d6ff03179545e7a0fb3c43dc972cc4a6b8132687addab7a6198fa8746b9e8bfa618bc23b1e491ce7a02373767))))
(br 161
(br 202
(pk 8 26 0x905fcf7cd1162a975c9cb1436ff4ca8e04f503d7a0ca5f7e579dc07aa4345be2797271662b008eedb0387703aa8e77d5d53a6d5c17839ece242664357bcf46158ee423517818cc64377b715d16c1fa1e1f5bedb1cfa28b8ac2e52fbf5773d19a8db560989de5eaf1c9aef6352bcee60813bccdee352162b7f0f0c8acc5b120be11e701743dc4d45dd9a8c8bb82152f01a9cb7570c5c51a597cd6bb0449fec2129b99b7ee5ddeaf12e3241671ae832b71b14e8e43d08ea773bd821f7f837216bd50be66b4e5c7725)
(br 158
(pk 7 21 0x3bb0dc3d921f63d1dd72b55d8ccde14856d7f728c6e29a8dbbbcad7d42eea208a8e90bdd9d7ec73b6d55170a0dc182f997b06d5432278accee4b704b890a3a1f779de73ab50af3a15d54cab88432f561478f7b725)
(br 180
(pk 7 19 0x56d7b7c1b053d91e7aaab9011789c51e8b9be628db5ca8e267f229415b83637930eddeaaa8788fe4478db7c2337a9af72f182c1b11cb2c5283e46194d8ff2479d4ce6fe4867ad6a80d4e8bbde647b1ec2fbf37d5c1cfe42a84141f91e64577bdd6e672b1e58bbe7911d8ec9bbb6fc564a7782ae532f7786057be09edea57ca6b8aadcae63c960cf53cdbd1)
(br 81
(pk 8 33 0x31d71bd70c293dbb56e6d0e4275d5d7edda6b9579c8c8619419eada0b8328f0665d03246b253deccaf5538d3dcb253ebcc8f5092bebcd8c4afeba9e1b0654cd77108efa4cac82e1b8ac193b8c6ecc537ae020b95dda53df26cc494534d8f7ee1953bb47175666b9ec36533895ceb1d08c09a47925935fbb192466d67158467705dda9b4c9ed9e38a0ceaf55baf5da3bb2beca78c4771ce19769541f78ea671c56e14a9e242bde7d8e347538e2cf76847323dc5ffc157bf95cbd584e2d73fd725780590b51616bb24f71a79a0dd362487d1c6dbd3cf79ee6d3bd5)
(br 224
(pk 8 21 0x5cf45cf4c36701090db6a5379f8402cc7383f0846c3eaa0fcf4ef308dabb7e2b95955de7739e12c1198bc042709aece15f0ca445f085c671f4c267ca23d6ecea9e53786e79f7ea3395f7e1e7ad66020b8bd826705f87d4d71f41b39c7d9ed1328fa0fd9d4ead4c999ae73a89f6553bb1cd73d6ff6c971986d1abd01a3a1923d820bc97610f6b44a8d4fbeaf36d8e995cb051a3b95e25442a2b79ea8ef66a23ba65557384125e56b6c7bea614c810185bdcebbfcc2362b1dd47672a91af71f06d8b5d3633a71791eae16c0b6ff65e7b14aed4bb6e88ee98621650749ada81b3b9ce51a36fc0432df7b15dbedab0457aa622b25)
(br 88
(pk 0 0 0x0)
(br 235
(pk 9 31 0x3fc2415d71b73cbd0251036db88641b31b91c4accb8e04636e21f29a9e2b6390d5cb98b8ae8f16ea2462b337af9c1f21093b4e7aa213b8c8af601a8c049457df0cecaff73de75ba1e1976918672b36c5b58fc1977d507e38a10647a249b252bacc9b46c5c711d6e7d4ff77d1cd7479aef7e40f9dd54949293ba4d0cebb1e555b80c32dab1f4d6fc93714d7ff3977130e5077a35dcc249a72ce651793c61b73d06e6c65675bb6adfbcead0b867d70e4ef1719d8ac7252ae561ea6187d13dcf568ce56b22e59c8f56fa8ce3d4556f975de76fc7acddb9ead2cb6a2c958ef82674191ca9c1fab47a5705dcf13f5f6c6665714d8ee1ddd41f11cf6576ff7a8658b6c2db6bd7d95592e2caed7ba3aaac785634f647837455ae787794eb82e65777779640aa61f2b7fc672b32cca2e19d1fea3fd9df6738ab364a468175d8a94b6a1dc4763c3eca034d82e2515edf7c97)
(pk 7 21 0x6105d17ca1b6707e0378603fd73d73c7ba687a4f0a372ff13f5f6ccbbf00d1e5b8463253159decc8d9b19c5c848d0a756e7d4f638b5d1fe41b1ce5b918a7548d6d6d4de552c87c9433e10495bc91eae7fbec1b779887c19427702e2b29998bd8e2c9e8e3857a627b0a44a421fdf))))))))
(br 151
(br 129
(pk 6 17 0x5142db7fbbc0e6bfa9dfba056715c851d114cb747a2bc91c9feefdf0e59e3ec945bf782a644be473aebea0dea66eec451adf6e97e9959777bfd3759)
(br 173
(br 97
(pk 7 29 0x650b217c25fdaeb71a85c5dadc472b70888b22487c88bdfd16cadf6f30e4d5d1295c5fc47074295a6f194d7d42a4f338ac2b3381df2ffdb1179b619742b41b7ec346141ad15c3c6b9a9651b89484469ba0d6e1a8da1e0fa14ce79c9eae91797435f535d849b9595c4bba64ffcf48b965eaef0533aba56adfbd5dfc7e42151b38fe5d7f81b0eafa1762c2a77636db29f5afb1bb5db9)
(pk 9 29 0x2af26bdfddec78a7ebe748dae917b2e21b3c1b9b82b15cf36c4565063ab5cd717fca238d6286ac9955f4169e459cf595e75695de4155d3584d1c1203854bb67359af65ca785b4de1ea317d574aead60dfc255e8d15519aeb50b9a78288f5d46ef2c874c5314aa9ff109e9b95d501535be82e128d22a31d50e8b25165eb4b2ef5c8951657dd29e252b5590940f59c8cea0dd5b1705d3753c895b9423dd73c520d69eb93f9bb2e827dfc72a262a3546b90918714d6ad6da8f3b552ea0df632df50f4dfd408d3c13be69eeadd0943ddeb9f52ba0c367ddb993321de7556a8dfd643d9bb28cb7f2c8520dd1ba3708ebae09832b775169911705f2fa8c7b385257679f535a0d7d46edd26ed737a9e12c52335c3fbbc257dd87b60ef79a43bfafd1a67a6d5d094399486aea2cae1b1fc9bb3947336ffe33add5fca3d559763c176b8f53ecbfe20b4f0a5326b4584a1))
(br 75
(pk 0 0 0x0)
(br 177
(pk 8 26 0x127f126713dcb922b6c9bf76432bb611fd2904ef81ea93794c90f53757bc0de53bd9c8c0acad71186cb2648cef2ef3b2426d9721b286ea9d40e3a894838d867c1ad5930ff4fef01bf88d9e799b71fab53bcdef3a2c154611176f38de8b0564c48159b5cdb3f95ad74cb30dba7925018b9dea68cdaedf3fdb803aa9b2c90992cc4aae90c1d5b80ecf026ff46553797f1290f04aa3604dfc28cd4f6748406a3574368b8875ab9e253f917ef438595976bb7efe3f88d9416fa0463fdfc87241d2ca88a20aba62284389711bf97f3fb25169b2983829de85b9e6084b89df0aa360adf298490bbf9bc04596fb04940dd5bed1caabfaba433590e1aeaa9e0e3b7df4c9874b2f928b324d684056f1a277d445debde4eb757f21015747ab2e0eb9e2599)
(pk 8 25 0x3641d57c73a12bda79ad16fb216b2ec91f1c2a33bc6cd68b0929acba5dbfbc85fce7a7ef887dd3cb766e56a54123b2cbaa7afa12f935eb25376e97d53eabbd16f2cc5e80ff12fdf6835970ff92beb1e2a9bbcb7516290c7aa2f218955ef26ba7e09847c42506c17dadf7cc2df298dbc80dbec4d05ce6e3f51ddddfd3764ab56e811cbd5326fbae09713d8f5ea355a8e777b5f2b7d57d402dd05dde6b678cb9d99)))))
(br 155
(br 177
(pk 7 25 0x1dec79d6fe961a2df34c55d4da376ec5c257b2bbce310dca655be8638a5766b458376d06c1b9b5ba7f3be0c8bd70a4e5c7c0f8747f6b850466763c04c8a73d77ed92bfbb48432118518cdd0645c945fb69172b2bcc836c291ccacb805b1425ba08c7b994747f05f5d8bbc32534781fa8a02db1291ea27b4d8a2e1a5d06fb)
(pk 9 29 0x1eb1178ee591fc8b8f865ba0bae28a7bbe97f45c1b8ee530fb0ab432672b8b9be8ee192bd5d7109fcbea6e150e2fe5d10c0581b0ff4f7f0505b0f97ec2e7d794e0ae62fe87bc04a7375839d08cde73368283a5f9ed179906c1f9edf66bb375372306dba84efeb78ea4b8081555cc195f829a294c4a54b917f5435d5af19d54c7e5fdec833ba5d0f62901645e6455b92adea6ef225688c39b973c25c29178d08c15fb074bf3aa0bc935d097242a6056ea6f321ddb44ca11f0abecdd79253bd0f77646e4856c459d767927887858a3b87c56b5e84737d95e177a28502ca41f0500b1195cc55ebf15aa8cae6b7ed5a1350583a0a4294ebb6e99d9904553a6fae2fe5dcc5720a57158ee25c9d5ed15cce08e641456c5113595dba9e34e128b77cd82333e4b7584f63908d64378515c5c230dc679b82e57f6b14c3064dca41b1cd130f3c57edeeb1474105b6c40e85474f7324a4a88d45b7578a6537595c362a0b4a429324aa98dd39573b537191edb47b3f825d9cc99ba8a6d253b5f606be5829b71f8bb57d937cd1595cf9a0e27a522515339ad1ac5dbde8f))
(br 163
(br 173
(br 96
(pk 6 13 0x2139ef898497aa1cccae5161cbe3ede56a6d7203459dc3625efe11dbae5327d907ede2dc973b93c5bab1fae5326f432b47ab9661dd1e25)
(pk 9 32 0x333513dbf64db621b58e5175823f88abe2ec47d1c5645839e472f76dcc9e508ee1be6b169960d6835ad45d828ddd0f5bf25cad05d943b82effbfbdbc4f6fc566719c353047a43f9aad4358786b1aff21d2c3f276d1d935695bba3b81c52f5aeedf162b2bc328e0ec133937f22ba70536cff5e56beea8af33f251e6456c99f63b83fd545c722282dba8d1dd32c121ad19a64058ccbb0d497264bc1dc7221f90fc56db10f2683052bd98bd9d7e184d47a0ba6eca2795a15f10fb8fc56dfbdbd5f6635d78bf9e1581d9d41b7d954d73de486dd35a2ee41e840b459c7ecc7216c445fcba4dc2917323fd7a4d6eb7ee788f21c0edd61c11dd9317bd89967178183bbca6ecb5506f8b7e8b53be6ae4375ee9714b9ff0ab47728e443561591d6e078a8f153b8fd1a0a2474c94105d47038bc85cf45f9af33d10069935a2cf61f9285427d51af045e9941888ee17be6839f372611ed435f91182caddd3fceed9c588f2fd4f05a39e516f6552b09eaa067f99307259b23411c5c9be56fcc88791b2ee917ad32bbb9bb859971418378bcddd377e2a7a341417423b2db946a96efbf5))
(pk 9 27 0x628160b1b2a99d45ea33a881bdc3215c4a0f8e6b0eecc17abd6d3cdd19eae0993323edede461075375e2bf88ceaddf78b18aad4f6ddf7ca0cb6c1b7d85faf5ee0e6b3999bd6a8ae6b337aabeb5e69c5bd16093a032b8954f0526ec1648da9d368d7b9d454c9ad41bceb14a7df26dec14b2f93bf9cea84b86c83997933a9d8a734686ef52fe1b23264f22dba34065715108daa9788f937df39a0f28bfb0a6d949b1b5133aa9930c59292a576833dbeffc309933d674ca2efe031ce55ad4d999ec03d57ba67c82baa54db3f9e7d5ba258b8d400b64be23521aa650a2a8d9dc4392f766ec858abe2f2278dec17ad53c9287acc0acac75972117b6a03f9a1d0338fc7e1ede8371615d931eaf51a35aa2b6f88d4f1dd6e8b21057ad7996e4cb327f8ee42d1a357c46f1cf2b975ca0dea9945add5f5a9ba3e1be174cc37d795ccecb54ab1a33de800bab7f2ee1778b7ba0d32b79b887dfd4f2759d337b8ad72c54dc5edab744625151dc3f17ed08d1a7b639e42bdbc7a215776999e4ed9bd78acdb7d8ee57bcef9445774b28f))
(br 129
(pk 7 23 0x17f791dd44a61976a0dae7fbb44323caf71975fd5dd84d15cfe227fef814f5ba7ab054b8ee46c22b7b8f54505ba9ebda836f9ebba119bbeaa63a88f93d42e08cd9287a01e885ded89375133ac8bf2bbec3f905874ce6d35d8830fc9e77c26abc63376ea1)
(br 156
(pk 7 17 0x8d6d00646ca1d17e3b6348caf153bb13fc280eabd37feb21dcc357bb07562edffd71feed239486c9671bd5a8785e8d010a5eefd9ccf397bbf519cdb231eb282e60fa808868bc22b7764b9ea3136bdef103f239b8ed4687d845dea829b4d79b8c845290ca2c05ec7f0ee31f24add)
(pk 9 29 0x37e6fe4dfff90e1964cd8672dd18b5de4a08acda5fa8a9b13e9c25f6d8e17b2bfc86898e7f0e54708d725c1d26f921967195be3d2822b9bb9ed76531199cd727b0b74735e2dcc4236b6a98b2a2fb5454dabc276bc5e7d89e8b29ed997d49b6779c11ffeabd1494e146247886baa6d8bcd7828b33bc8dded63ab9fef504ddae537464f5a735bc6727fb81b9dac3ef8f13c9284a15b1c0e43a9c4f0cb089516ff514bf7a82e1ed108d9c97426d35cc1f888dbebfa53551bf6bade8d06e084edf7c736837f898c167be4acb843dabf35c52550bba1730e756bc5f9dbefba7ba9a6ccbea45dff3dc943a213242e1939955bebfed987fc87d129ae44a7fce9ead73d61e0312a8aff05ca6d1338cacec26b25caec73066ce644220fb44a395f10f50b7dcf0f68d85721932444bc4a1f7ff1624708e4dec22015adaeda2a5fbdca6650750e094bbd8fe76ee87f250feddc42ae579e8f6577d81))))))))
(br 107
(br 157
(br 129
(pk 7 18 0x35db6575fd324bd75ba6ea635fd72b1c0ae615b69a4e71cc72770ae14fe4cf93d77462d76165216c7b48c689088b74573fbfd3c59843e77c09bea2ed376f8ee07116e8ce96f27ae38de574da4996f2d26733ef)
(br 159
(pk 8 23 0x1ba4dff94cd60b61377544f1c495aef276a1edf4f129a88a3eaaa7325dded7358952ebfc884bbfcd6256b94d5416de422b6c7376b3825d9cec0e8e596df6d90bfd470256ab4bd0c73e511cb0fa7ac9a51a5c1972f0fa9a945cf6d0d75c51c26d358f46f4db5ea89e2b14c1d097d764d9cf50208d57abbb03bfd65c87c8476c6d5b92d3c56d52b7d4f576b6bfc67658de3b8c8ebff19ea05b6256ec5cd23b1ccedd779ca0265917f997bccbbe5fcee696208d56d0e66cd735d96ab8f9e71570af54dd2521369bb94f5676b9cfa337)
(pk 9 30 0xf5615b882d7602557332dbbeaad12e33d58aba9b06edc39e2e0bfe7fcf12a9a9da73ce8d271178d44b8c1ba2efd86c929b55ad54b86913ea2513db6577186f7c1cef6fd2db7ee1e3b857339cc7f0145de473b2a9b4a3aa271d714cbe829dc0453df474da87a34e21d1af541155b79c8ead52e83ae5df3496b714cfe82dbeae9b51d469c6fe1aea60a7306e0e98a3a8dff3958754db4f1dbdead742ef3285f53c5e75ba0b217fa983a26fea22fe1556b4924b0cee25d22f55feaf8943d4589fe0dde7074c505b8c776b82e9039b5deaeb335c1dda47f52fae250255ccf268cfb6dfbc806f544bd4f55d5341336a61ddccf3dbbbd468e45caaf3ea1ae75be397d3ae4ba40b330ee6c0d4a64baa8beb9dc42cda147c73c936e5b9ab48ec05b78e32cafb7ef0d9d93216ce9878cd713cda7711aab70ee6770afe9bb5c3d2787f2f0a19dc62f1fc6c3ef3a9e9bb744697534316adfddaf7765b747f116917bc36fce4afa599d52157c72f537733bb492ef4dde70f8e76e97fd2aeb9e3d2789dc69b23eb9ea5ea3888e297441df09e1bd59bb1e891d85aba2f218e526a9721cbc73094fbf9a774ed711db1e342fdfbd)))
(br 161
(br 162
(pk 8 26 0x8abe16fc355044385a8ebd35e650f28e6bab9c68cc202c611eab941c988639278aeb70543c1f8d4ca8f4f2fa333b9c55a24ae8cde6e29bb1e378f72c29fede43aba0b648af5d32c05889086dcf331daf71c395e87346c76fe8a092f0e408052c4b199a9e62eea82908bc2f51bcca60b666ff090f9ca6fe43b93251c757b8e4ca8dc4a08ae02c1a8fb8fc0ebd389376388d1b32ba04a35ea1088f68a6597d2e01bb3cb0fe3e714c8bc941dcc76679bed1a992ab8847ae5055c53124b1c84b97808976cad0e499aaaee3f51d5dc0ec7015745e2526fe43ecd9e46a8f)
(br 167
(pk 8 25 0x28ca396b9c4f7fb7e5749a2fdaf321db5e34574b1a72e971089349ce13cde1eb5a27b0b14b3bace95933b61934b7763d5184d7feba6dbf03a6ecb677694d931cab546ae90f9a890e3b6592cadbd56aa3b1c86176eec0a86a376b269b25b38bf1f32ccbad1ea8ea356aa2b5c96573147c3dbd21122197abf993b822279dc3e8d4dc96aea9adb4c9290585bc490a6439e6c42873ffbc534caba9e282c3ecb8d25f9)
(br 192
(pk 8 29 0xbb0a574726abea88cdc59d963fa6edd28a122f477a057790f985a984737a2790f269b179967d811f6b733ab9463fd688be9db32fc8eb1a79cf39cb6d96a35151c84a62114ce5e71de69b478ccb73ec29c5969b56b480ff97a38d14b1e7e710dbae20fcade78ccee79c6a8ec73ca58465e00b08dc58e1cc6d189e6b97e8f01064d1e46ea3951d366bf9846e2dd571988f6c894664c7a9bcb25085c5363507751b3f33fe354f0cc290805a34bf76a586a605212fd2c3478ae3938abbb2c7be708428d68e326e2d74b1453dad11e832bed89)
(pk 9 25 0xcc65ee9978fa31c55c05472b585a8d3cc9bcef132fc96e65ee86e1c42298b6135f359887da05865fd6a3d64909e694d78afa1f3b63414494f19aba8d1a278e7213aeb84bf2ce8de9bb75af1728c3d097c2ef6fd459d96f20fb3665ee9afb68f28c330de89461f7f8bb29b6e9bf928ce7013d4da4333bd308879151e9017f897d7374490f14fca9745f7e1127823187ddd96cedceaf3795731d7b06db0bb4dcc2ae879932785da6d98ea7234894b6716e24eaf2836ba114c12e6ae29b338fe9ba0dda38a19935ca32ba14199d3665fa887cb6d1e19f69857e61351788f4c87c46d743d5dd7394da37862f434d8cd4d5d32fd4cea8efcc2d8f671472d362f6fd5af363d5d5ce674de971cedbeef28c719e56566ae2b1ce130d15aec7a2f7543c4f4dbd4e23799db79d1ffea66db83308fa255ebec77))))
(br 171
(pk 7 21 0x6a8b6ede215bbb8fe837692d8eff77e5823e35729fe4a6312532d4f41653aa659a9af4677bffb4cb1ab6ceca7978e5b388596058f327790999dc5f91a0d97bc99672bb010a5da0a4cc6afa878ee66d763e484dda7cb77fd8ed75f4cc763bc5d7af309)
(br 123
(pk 3 3 0x736b95d7133)
(br 151
(pk 9 29 0x2b411fc95dae5768793284ce83ca45efe53dda255d1fc1ffcd981176cc99caeb8655bd5a9da8476878fe1bca1266aeafb6e5f494ed5962ef0bf7d54f23caffdf9422115bae5c4f1659c151a26e09cbad0e4e7675062787aced753547d4597aa82048e6b5930113d479e4d8495ab767427b4227aa5dbf13d7fdf375eacb3f97fdb17f2facc884775374197dd70e41c5bdfb46828feae1589e6656babce073cd15a444f2581db6a38f108a789d5aef3362b9af2645e34bfb3825cbbf6073166de776f1995b93ad475332b822bd6fa09e782d537deaaa86abdbdc7e23057ab9e8bbbc7f7c4c48b61f40e64f0a976fafaa6b6de443c592aba2bbcadc7f614599cf20e7a967f6d2ad5b6aea1824670ade7d396df9bef3045612b90b6cf4d2c98d87f0dbcd0395b9d3d5a689e62e0ad17aa436fc0e35d9bcde75759c59a288b281f567262ff7c1f5bfb611c599325198955d45a89fefe32c497f9b822bcdeabe965170742d1996a210cab7fa8091515cb89edb30b39961148bbc928d705230e85f91a2f371eaa3cb52ee5d452189e8b80ee886777115709e7f11643bc4f8d9779b5d8f33a199ff3cc76fb)
(br 93
(pk 0 0 0x0)
(br 167
(pk 8 31 0x3b39b1c72dfb08f5b6ad71bca884d45de621148415fcc93792d2be8b5278937326771a8b5de49b148f585cb908e5d0cb0c9609b4706e4c87c8e9933d3c5a8ec96f35f9377d0bfef0da2e677a83746be26b2666dcbe9ff32d8f4606d377f660bf7ab163cc8de51e9079d2cef7b2c8b8cae96192cccced70a547fe7f86e18ccb1d936b90a586ad496d31a212ba6e8bb8c455aa25fbcff7da17f325fc865fc56fdbbb1186d9473b4afd47fe4dfc453e647d17f39f970ad3242fdf6945df7d9ae62db56a88897ef33baba0a53d4c416fb91445daa345e64776286ca7a99f6f8bcc1de64ed7d3335)
(br 129
(pk 8 24 0x32c1b083a4bcb297356563a6d375ff2f7444f9acd5d519feed3081fbd46f6f574beb157185dfc96725fe2e7a9599485ebae3b8ce42b25164ceea382eb2a9eff4dbec6aaee229b93666c423f6f6e8cf48d8ddca11b1c91880ecc6591cd888ccd448e05396ba2dda11897fe17407c93486c5bd92b2f6f51aba53f27f9e6d742da36bfcfe3390732536e8eed7db08b2dede0a65b33592d93458b78eeaea8dbaf5df)
(pk 9 31 0x3cd47fde708c7c48447788fe9b8e62793a836da8b7e5725ca3ba7770978c73c789b238bffcc8ff9b0a1164b3282d36dd64909173b2fe8a653fd8eb9fe7fcddf58e28e115814208a7e1ef31083e6426d08d1ff1d87d08e93473be29b985bf118330a6e4a33eb9ffb7325119d46643ebe2db56b1c238e77d8d333e7d4c27fab99d440821823e7d496836d99cae8bff128efdea31d9d42932cc56e94afe25ce6047f58b97f1a422b7fda5b659c783718bfcbfd73d4464b64908563f68c58edf8088b9ea636a15d3d5d79ccbf2c5f525a2ced255144f38fcdaebe9e55a77ee8e74592c5bd376751b8dec56541e5b1ef89a5bf63df12505f506e79eb9ae87fc04ff7a9d94fdb29e2b6666d7d79aba0aae29ec404ea5fa6d8ea7be0890e769c8af64759764d467afc664f3e72662de651d1453dea3fccca423922987e3297fd7158eec95166774222908cd98494993b5757d35137e6423676b3)))))))))
(br 157
(br 97
(br 129
(pk 8 27 0xd88bb6d95f106e42c4629bf77b35cafdf4dc0df29ae773262e14ef2d5fb2facb5d36fd58f152bc6a799b8f64d6bb0abc35ca79fdd5f6fc4bb75ea4de895fb622f62bb3663f35fbd27bb2828f77bd2fdaba122d7fc0e80a6a22db35bce077f8bc66e7a7538fce3f0a302e6cad77456c5f345bdfb22e771c7e71f9abfc5d8176b56e889ac56c6ba2aa61936cd3bee2388f33738e9e5c2821222c625658d70aae7cd3d9abf63883864fe0bb8fe171cca08a4eb9763bd463b6fdbfc5485ee196d)
(br 123
(pk 7 25 0x6bbdae4da2ac9d16fcae45355fcc9e90d4f7c784321f00b64d5472f888212b921d8fca2e7923985cf6b8498dc41f83e99c2e27845bbf863a2dd3ba6f9664dcf5fc6a1ae9af0664d1d81c566124d1ab3b7e2b1103a2e6badc4f73db53b957bc679b8f0d9d6e15cdefe33a6ed76b77a9aec293da31ecec2186c6dd6587728d2ec2e783f15d7984fe7adf)
(br 111
(pk 9 28 0x39191c1f8882ec66993420d746f7c4dbb6e30108bbbfb67a3190e975340fa07f4daa0fdfe7af89972c37c5d04503bb6f729bcb9544954b52a96fbf8a75d7a87c9483db9c13e704d7cbb32e59ffeeef0bbc732dde0ac90dbce5febdbe053d2bbcb9df6470f54d8f37011ce9191537490274b68a647c9e422df7f90ea686d9dbeabc49d703afe57536d71c9eb9657679bfb105dd3729177747f36bf76e2fe36ca6d7a8a6921f1e997cf19565efe1f12fbe5b9fcf354af3cd9724bf66d0fb1c0efb88afe03a41fb74d4778977c63d7217bbf6e79cc366d26edc07353155f4d1c9dc16f32efcddfb3680ff2bf66d191d4d7877f5c8e59d12e3fb743ea4d52eaf1df7e0d4afd253d5e39158b693426ddde45b03f900596ab97ec4b8fedd1df082e7d7a68fa03e130e5ae4d3bf3285cdb1232dbf7b87d6511c1f29837a75c1f7157f1ea3ec5d0a66a2d4720745dc231f4addfe47c85787563f7bf935e6eae891c92397ed8e3f8a6c6db14c1cc39d5c806fa7ced4bfb69af4ba820f709a6dc3eb94dc2774628f80ea60abf888eab23a49b43673d175843ed508efc49dd3b83524dbb28e77fb4afef29bf7d1)
(br 171
(pk 8 21 0x3e2ca628ea21c7616ddba9b9a8eb0f2dca6c4f7ae944c484a7547f3816a2ef0feaef72a0d47f2a4f3dc82c6a54df3fa6fbf3c8c63da7dc86aaa652a3af76af3131cfeb90d7c96f370ef472cc52a9514f5ce6cab94de2e0835412d53b3aa5d18dcbff4823a99dd8a9b2172e3fb2c576d9edfe55a9bca2b35fd4ce33bf6da26ca94cc55f21659e2df108a8db7d0a517aaa98b758f39b25a42bcb9e5bf365f4f4d27726fdee4ca79d3377f86a531563dee1deb6f4164263857f98db89)
(br 207
(pk 3 6 0x45d96490cbb5ee6d)
(br 163
(pk 0 0 0x0)
(pk 9 26 0x194979d17074c479cd60bbfe5972b506e53491289284a9cbc3d7206fedebfafa6b9543c4adb6f9fc3fe483a15088ab7308a7be2b05d53c1d43d91572677f6f2677696e921461674acaeca3b7eb895b661a256afa4906e29fb83a0a43e4ad6e4d77ed729b836567f57ea8aa7956a8f9d8e4208a0dd729e2ad56eed7fb8fcab5db4379b45ddeeeedb537d248572afb756e7707f63dbaf8b1c4ab9b7796f88a6e1ffe5723933abdbf6e6f36aafa876a2ea77f210d43763761afcd0efc7e05975cf17f5306e1d0c31af56bcab5b78d73b85d22f059ad5f36adce2c44833a541d5b8f46af0c2bb4fff51c524571cb2de537c7093fef533bca1fbf1c4a705893720acdc57caed6ade429e2d735f5dd5014a7d5075da6b77682d737f0c35bb12ab68db1bc2ae56edd369dd5f120a755fb46e7359706f7f43c7736a0b7ab7dae29f54d73bbd5be6dce90b16aafa1e2b771f80b0649abb5f10ae5d8dd98c56b912874303b35b2485e763bb46ae20a76bfd05be69cd6ea3ab7b5cda56a8d51c415dbc6ff1fdc9bf2eabe245dc0a737bb5e2e0ab8ae41d055756e6d1dd2eb7c2e8d69b57594e6befa988f3ea3fbfc02d788a88b74c96e82d51dcabae28d5f73ff7d058ec8bb121602aea9e9)))))))
(br 77
(br 129
(pk 7 27 0x7bc10d70933aef3a8ec4e2c70c9aebfb0ff8a8bc4db1ef1ed9e2b35c92f3b1c54ee0539b65bdb10c94fef338f44402d4d1a37a6e9b3ab5d1d26ecf1c98f6ba480fefac267cb13ebc22e629f2ec71958ed77b9915179c7c877127cbddb4065ee6c5bb1455ba2f7538f9dea4a655f77c356fbbccf6e9b48d256b1fcc757)
(br 159
(pk 8 28 0x19439f9f51ecc5ec1d1dd7f06fee71639efdf44549ba1087fdb47611a79ea7b24732cf51ef5fdc54a3fe3b1113c972b46add53d0c23b63ce50277a6dcb87d8e2ac9bfc048627b7d5e726fde5ac35112bbe5374c32754b8ad84775fddece0d58945ec7bae8ec9bc98d75a431c8a85b02da8a3ae3f63bf6736eadca78f8a8c5e7dd370a4d602a66383892ecaefa3b1c72af00e3c50ab845deb2e43994ec414ddbaf726fe4641ee4d65d926d358ecce2211db308ce6a1da822b65ab8ce57519bbcd5)
(pk 9 34 0x2582f62493071ccbae57fc432f7705845fde5fdb5ee88090c4a7f9ee3e25b691a3783f7b896fe0dd1d6f9cd36ef03e4b77bda4937011e92f1c7b2992d8e42497517f93dc45ae0dc058f29afe730db8d926d47486253b9fe6d1fce602c772e3b87d3712b3a8d678533177b758a8b83f1bce6f245b6e5d65d8ef6f6c335e9e7792d4ff8dfc23364229a486b1a511f7b3ca18f2f7963b1ef8d5d12b27540d4963f6e3bb8cd7ab5a0f92dde1a92aab39fe4f0f744fff23bab51a730f895ea0267df8351f79caf0fc1f734d9d5c7ef8b1c8436252a776dd391ccf128a9ddb112d25c4537ab5835c107fd555bf13c86cb1533894766b25dc807e6a49aa391e90bd572715358e2f64c224389e2f4b3dde86daa424b110d4eeb90d5ffae25bfd6ec711f8afe379c4362557)))
(br 72
(pk 9 31 0x1a75cd2bfb39ad829354d4db28e55e0d4f582afc997a1da26b383a24d649535f14cb1b1f5cbd3baa0212fc60ec92d22a47b8ff5c3de33163b6a02ef7f91158be926a8872ed477686c24228f21891c7afff251c2fbd658ec56c77180bc8e55e84c98e5e1b3ac7016fd5ef20b62ec7a8b8af6cd715da51a2ac98f477aae345d217ec4bb2c57cf0aeca79bc24775fdc6bdaacb012659d849b43178aa3b671ab0bce2f6380b9e4bb695e21049762235570d7cb8c9b25f7cd212390e3df27f893cf7a30f934eb91185a75c9705ec2c723c679879e4ac19f2a9bfdc6698b8adfb0e7bd53d9d2ecd7478c7ebd78f2c17182e8ed87e3c1f8b7abf5d851bb6a61fd8475351acb398ad8ceddff52bc6a2bd5368ad96e37a8ae84fe7f815b3b190c044863397c4ae8b9b5555ddb15e9a1c90d1ecb5ebca581b5736c5742fd87ce6246a2bd54da2e0fa0fac6bd4c8f54bb08d75dc6cb7aee8d755530f8af8e48b6c2cc10b8963aba4353496e3f0151f6dfb579e51e6d65af532422f71bd464f2f702ab9c46d2ed0f11bb6989dc3dd566c4888eee3298d80b37962bee92cdf3f97f3d45cf3ea7ae125)
(br 160
(pk 9 33 0xbc4479ffec2dc75a7b3fcfe56b8f2456741db1248880b24f6fdbb4bb932ed2dbc35987ba0a65b6a536e2659dcb2ab3a24aaadbd07d7b1ef9db9ca07dff6f8a1dd9b4145b79ddcf66b2bb99cac569e05b5c2b55affaf40530dc4508e0af776d4dae34c8bbb3b6ec56fcf69d008496e32ed691eb7e221f6e732c3e56629c79479f2edc047a49a2b60a75a59c02d708eda8f5dd8adbaaf8b9b55ce36b24c54729925551abdcb065edbf69a6836b4f29a66dc855e2dee05b273a186d23f8cea7bb53209e7eb9ce1e65a8b48f51e5b8505791c461e026b7ecc16715b18357b3aa1ed70f97d45b0897dce9320bbdb694dff2bb9e83e5bcceb2861a6415ff5e5771ab484bb444a3fe5d9455dd2c09cbad07cdb73e4d205c45b53a8d4c432f38f592a7a64c7add1b9084f932f191a567f8fd69a75cffc534c3c43dc9ec8f010ad8f7c676582991430c85ee497696eaeda45bdfb32cbc23b047f25)
(br 118
(pk 2 1 0x17ddf)
(br 151
(pk 7 20 0x19216fd291fcc8a186576beb4ff8a62ad70ed1e43338504f945c5735d4c175475f4863543c05e77c3f99ea22149bd2f48809b7d70133d72d2bfa1e22478e77429ebafa65ceb2c96249e7bf908a891c7acb7c6888abca35a65dd2b7487a2a3fab837e41de98bd5195beed0c30aad7fabde5ba23324cb1)
(br 178
(pk 8 24 0x4ed5094221ce8299e390dab86404354c98f1202a633aa7d509248086689ee425471abd78a7fe4ca3c43c1354ea8a74763a9a0fc76c9adcd6e357b7c86f402a2962198d3244c79547dfe47a654d11212595fc932226d6fbc9783bb183f60817a680586449af189245fe9ed35e5d970de582733196a794b1b50ca6abc67b149af3bddbe8f10ffe6957f18cf2e7f24949ae78e417221136bbb258b5c79e4480bd98c6ca0a9e06e1492df675fe1f28ca43e8f772478ab1e732e7c5b0468db93a0b9b4fe692fe6935768aa661eff0f897012bfceaeeb72df16c44aee24aec782fba0c80dea8971bceeede58e7ed2cd38b629910f80f9ad5a68775fc967205ff18c322f7764362d909ade6645346426dd17ad)
(pk 8 36 0x14422353bc4b0caee5d9af96e8fee792c8b9ed79b435016ff33c5ab2d7243bd80bd791e8b98c961766a3293422497fa0b1760a67bd882cb6fc762476392c32e790f5ec114ceedfa695505f195f9307e552a92c3ea2df8dbcf1fdbeb729d7bfeb42bfc88fa23df1a660b21d08bc04d67683b0ec64437aafd6a8e1068889552c3d7b64e0b1798e6ab9318911e24abc8d2199430d889544bfd5c2b9eb8c761c8ac60212df25c72673486e85dc0b25d73b16cfd87d7f7fe580a1f948f108db14ad064d7cb3a2ff5b173f6ce5773cd69c88554ee03ae79924b92ea8cf2205c6405fe2f1fdb43534a3c447242ff2599eb77b73))))))))
(br 97
(br 154
(br 133
(pk 0 0 0x0)
(br 129
(pk 2 2 0x1ec4625)
(br 213
(pk 3 4 0x2a87cf62a75)
(br 189
(pk 7 26 0x77e921e751dbc4bd3a894d5ae7b09d5b475351346f2bbba04453b111084def7c42ee8c2455ffec6d092f11359d0f90b8dcbfb884dafdb74577a1100b31ed0a4f385aa37d36fda1e8dc9143ed75bb973edb5314936f986eb482bb6af7988b928b)
(pk 9 35 0x535eb5c676b8461cd3c88c8a14116d8bb1e628488c4d2f6ba29d6afdbbb21aa31d7a160cabba2bdb917ef0629f6eb7afd3642c8c4faa134cf4f316f1ef5743dd5b94594e15c63dc5cb2c79b5aeb74184a8ca6c43f6c511a9e42ea80adc84c5059d54c0911677ba8ef4ab5d72e5edc864dc7e246aafaba8305d416629b77b973aa482f9c7577a2ebd0a55d217bd3a2df10247a45fbd7220b9701496fde7516114fdd7af8bde90b3ee278d5ef459d7b47b974bd7edbab741ae52ebe24daddae0b4f08b68db498b8271cfdfb815dec7ed6945e480fdbe571294d30db50f0eacdb248cb2833146eb7493ec496bb1ea79adcb94d1684da0a5ff98ecc557adce614c0bbc55fa6ea82956e19b74f7798867ab9292735b89a0938abf7bb972ca2c15e6735ba5275088a6d8452aadeb4aa76fd894e2bdcce573a94cfb56964e6b7eecb741a2e737edee59dd154ae8ddfb399b4b3b6f77c4ce4a62ee345f6906c7aaa8c6af72515e88f6847c7bb5cb2c7a6c86233b7bb4ae5385690908849ee26a9bbb56a3b7786a5353f9b742370c368655a3931d3b7446d23b63b2c25083d6753b26dd66ec5ddcf31de8422494a729c28523b5eef944a20e3d7b491b)))))
(br 133
(pk 6 22 0x79c27ffe92b6fb706e82dbaad2ba6ebe8d50f05f314cfe0979a480b4fc71a42a0b675ba755fc6cf52cc5a2e052a14d24156ef51f)
(br 151
(br 123
(pk 5 12 0x173543ed10af315a4bbc6ba49eb74b27dafedf)
(br 177
(br 129
(pk 6 16 0x13612df8645db74268254cf2674de2c8b3f9a7d43feda8cc2cba25f429de20a8a8ca6d71181da55c177e6be82bbcaea3ed)
(pk 9 25 0xd7673a9e6b9e5741cf334efd68324a0394fad2b9b3cfb42dfb55a327a1cb5c17578a84f5703b587a1ba205f08c9302cd63d3cd152c833558411517695319c565bd6857ce35bcd7c597e4391433c9baec20e72a7aa6e17515b9af943dc24a54fe7d687f374e3fe7d6b7cde0cb6dbf2fe193914f9a192ff4f1ed687227b7e22f38f12b477c7e1740a2d536653b71fa8fb79bef5f3313ce0bbdb6fc411ea0efecb0aedcceed5161af14579cadcbb7d2ea89b6c9937be975cba0ccee3f511e976f2c2edd21bf36591ed78a69b2a4da48a7545ad6a6dabc62d85dbf216ba2e3dad79c3d0451cbf62b0a12e6357e4d55a5e75a8bb14b2ca22f6f1bdbf13c14729b2d4c9afeed2122dbdbc444ba816fda6c1432ca1b1cdb894935beae2afef2dac48f9a7657e4cc56e79adf9b6029ea2df9d7d039364aa5d84f3b5abaf2a6a18c241e5b5d24d2b2256d8acedf8997ea6777c3fd6985bed223656b87ace390d8c9a776d962537f44489242975dbe60dbf64dcfef539b6cb214df06f0827e2cb3169516bd52b5370daba4dc36ce2530ab9af44ddcab4d02f995589554d2bc6d642b6fe5dfc2b14d2b847f297db12bd62f468b))
(pk 8 34 0x6d896ba9e22ae9d453f30f66e51d34db9b6fca347be25793d963b51ef6f51a6c95162b463d6896fd374a50692250757f7b790e6b9fcfb65809a9bf5796e920214127b7915681d7d21c32bfaddea4203e412a35734bb7bcd721e26ebaba6bcd8fe149546edd41ae57f376dce631f520e5d28f9728d08554cdf41becf358e4bbf1459e6537af69bb3718ea614f2a2c934f768b6fc440e9bb74ce8f26c15baf56294e2e34a3c87bf2867db14dbe2b2c890383a6fa3c47cd9464a8b03be4449bef431edfbe2483abea2e232cd19d86db60598b65d5ab7e612362d2e5dbe18d18c6b4b231fa6c15b62de45b28f7c2b99cd463f4f1655172fe7181651fc526bf624a30ac2fb79ba327377950b2fe7150445181625720dd4c57bf6df769556e48ed63e4533b216bd5)))
(br 161
(br 162
(pk 8 25 0x5f5e6eec4546ddd70f353ff53d9d0dc05da2325254435ab1e7563989dda6d8ac941b1e5fac98f1bd8a3fa0b7984daabd04d6bab57763f9d47caa5fadc3f0f05516c06f7d87bb536bdb9025c7e0bab2e9bb26dc796ddf42bcc857aa3557b07c0af6b763978b1e1f538a75aff122a090dc3501651abd5aa786c208506e25cedf547bae81bdc8ae82f2cc7b15dad72c86be55f5cf9946052cd690b2cec20bc5216ad506a794c27cd5ab7013cbd94e1476b99b1e67a1e86e420249b9361255ee90871c2af3b1d0584bfc3e115fabab42aadb75c98e2ed46157afb)
(br 164
(pk 5 12 0x308ad4f8b7e617615079d575727b03f85dd8e7c71ed0622238647bd)
(br 167
(pk 8 25 0x18a65222b164eeebc58f1e5b55dbb5fb118470cfe729eecaa677c3c6f0ad5c123d252a01f0967bb06f569565dd07fd40817e6bd53d94a6361f057a82e7f3cabbae517b21e53cbb94cd9b5fb768268ca72d40dd36605ae1a9ec7f98bf57546c75c356a3e4207f7bae43d4c39cdd592b0ac7386cbba2e1e98dec4a06ef34d8290882ef7b94f5eadf3a46ee5369647f12909baf3a4f37261795c828ff7d08b766cf3472c1ce5e3963790ae467253fc3731e296bf9776878acae03673a1fa4544bbb37)
(pk 9 22 0xc20dedf16cd2ef06e2bba7c99f28ffb71b2dc3eef4dda6e47b10ee5e6823a62e3750fc2ceba8ea32f49ec443fe4470db46f5dfe4756216bee62b6bfcbecdcff1acd86b5d2e5478e0bbf3cb8fe07ddef3e51adb862e5f23663a12c950b72df74da50716fcd17218a95adde54e7b79b4b1dfe5945cdafd8de3f976753092e9b853fdeef5212c8de657b050d8971fdddb750f39c28e3abb7933ae411c2623fc3c43d97977487f9b88a2bb7990ae50fc79e76e63d0f1b15acb8df0643c243622ed79b6d268b95b891eface1eedc4427c9e6b75358e7b6e9a7c87e07eb70fd69e6232a5b97d06fdd8288d5c2a840a3fbbb1186cf3dd1db158f1dbd7e43fe2de0b5c82b137455da0a5718ba58f7ed7d6395d87dba8786c292ec6db909a79914dc6f75d73c8efca5443c2eb8de8321fe62bc9))))
(br 113
(pk 3 6 0x1fe86f3ae436aa35)
(br 123
(pk 0 0 0x0)
(br 129
(pk 8 28 0x15e0381d5ff934cdcbe9372c84706c473b3a27ba97ff372e2bbec07f9a3f8b5769061493463658986ea1d4dcbf216831774bb486a440bcbbcebc79d075f05b8c45efa42d0654d643e5da5ffe68f7ede52eae3cc5c230ddea45c2b8c859f296e37bcfba38cd407f38b5c279cac5388b18ac42c158af7b9b8bb1179a2af882b108d6fa5bf02e877c9bf1582caf5f7ccdd426953b28440174f5eaf9ac4f0cb2dbf5358516cf889e351e9fc07141cb4d928c62ec566b0c8d4558b615aff6f3cf1bb40d5883fcddf1942a6e59c7)
(pk 9 30 0x4a37e9e8b9651642c11d941b997dd4f75f212fb786fa2219be6a22c982e113c479efeafbe6fbd99c353d9be591e72a6f76bdeab16c9bc3d63f13caff8bd517f23dc5806f7d6e95ca2ba7165e726c9b8758add5141afe257b7b8f74f32fcdd23daff6e5f5f63c94f3defbdc5683a72a854dbb6e405678a83be3d1582e25d8b67dadd1752f5a339ec0eadbc175927697ddfb93a9f63e6f8ab09f6ad5933cc5d4b8ea2a09bb1f3562e1b1ceceb285d6e8adbf4e3f8eafb0c69c561e253e92fe13f7cbf41f98df22839b19ebc07e568bb7db6a28333e4fce3ce9eddc7e2dfcd1722f7f158b2a81bf99647f0adf683e5cb75ce2218c590ebc22170d6173914567db0fc43aefb241d41adcdf3f87ff31583745c2b7d853b72c53ba82b254f1fc837d8f916aa2b5ffdbc1cf9fcd0d38411a6f9ca378618e74199d0db75965bc1b2679d7e793cd08d3dfd885be501e9dea25f2beb264181be50fbd5897f8bb743f11784fe3280f6fe5968ba25d371ce831fda64d01fa9be76c14579abf4db6d4e0a237faa105b6252de17ea7f2439566ca762f36e87c15947225ca29fcb9d7fdb64f7c57f497e6fdffdbc511e83bdbdb6fb7bff))))))))
(br 162
(br 82
(br 118
(pk 5 13 0x7cf59607d89aa2fd58e2a42aa3b3058889247a57991a62e8c072f)
(br 111
(pk 4 6 0x47a6492ff05210f4bb)
(br 110
(pk 8 26 0xca51e9cb12ee05884fe5ba745655bfff891d0f3ec6a7ad50a51d153897ef363d4f6483de3dd02e43051e98ffe2e9ea31aa16c24739005b8cc6c72235d79daff0d5e647c816d1762c7db2afe14997fe711d92e10e93fcc9cf108e5ba94a376b93bfe995e8d448e3143188f9db554c177a33fde448c86c05e97da25e4d5f11120516be46a631dbcf63c4657631f86e8c21d18e396c1393e68c8960abd1798c86127651a2eb16d5ef27a218ac7242cb5b83224fe32d2c5abb416d93798ac32636fc2d46be47b4d0fb0af2c7a63124ba485dcaaf50f8edc66b64d8f967fefcaa6a11f33fe2c36bdef)
(pk 8 27 0x1fef3a41407ff3582eaaaf42380a2c24ca6549a305da48ca1ee21f26588241235798851eff45f915c8f0907f269fe2b91e92ddb72e73f941d7048d443e48f4596f0bc9945965a4360bae23523fbc06de693ab7a6194d46a05b6a6b8fafeef159dc13216c4babebd1d8892c32928647e38ff7151892728ba3b8ac3e22d81c02c8557cabeb9259ac05c68b22f1f2c99518ee350923c232138996dc3551dce55504238ad24a6c3c25f1c1713c5cf46328b28ce58c639a84524aa5bcab46074ba0aff2145d15821ad5c1ab17faf563f249bb96c10923c96228611f46320fa828baf22c16d46bebfc845d81d6e024b09f5))))
(br 161
(pk 8 25 0xe4c6f353d7a2b68c644b90d5d5789edf91e5551de66a6589f2e8f30f537575e75affaf5149d210335a3656866b4c66aff1e9090ebd79a52af92ea95a5e033aec78257a3e9ca75573cde3195a3d2c89fb6aeabdc42304d51ea92c1b5529f321b886c65512e851a0dbed8e3edc4560f8d72d5caa47be6cd8a2d1a4d0fa6c9439128118d544a9bbfde612f320deb91b363791a622f4dc2979a3d6ef6650aeb8bd36c51ed1e4b1764ca10f45ea743d37b70971a3e2991ee221c70aa65ae2311f8ab21143d8a53a5bccf3d7aa3d87d5463f4d92f9)
(pk 9 30 0x2349ba12aa758f0f9656ed723487294f2a6d8c96ea79dc5e9751ba8d16426b7fb0588d66a9b8af9615e9f1a02462b8af1a6f0d4ec03456394e32f18ec8c066c31572fd36c70a4b2028b5309bb1a7274b225c3ecb29fc6f329a0d6e3b09742028bf514f5e45ffbd99d1373782247ae6bfabe243b1016529adc6285c7ec7f245992ff11f92bcfe8f264c913bb63df92648c29f7f5f82aea5fd7f4ec9b8cd642ea8f69bb714e5fdfcd69753642cb28b06e9979a3741adcde795b92ff8bc6a3cffa3cabea5510de5f1a73d92c3769c968d15af55608971aed8f61b75e2f5e2c510eb6fe62c6d394feb7a5d0fafac5b1dd7e11fa8eca71abe24da9c7faf4cb26c2c55eadd478963517a2f2c235fd06c51dc36be8a92d72aa7b23d4bf1883ff6b1ecdb258aa1f5e9b64d16991fc564dd069b43e61907ba79e7b2c5ee335bd4de1aa2cf5ff253fc5fb3a64cde1baf12e1f75bc4aaec447e3f79ae423277f29f941153265c5917f122cc5a311f99175d22e6c2547ff82b9d590a9aaf5c442bfadcf653119c536c723c96fb)))
(br 118
(pk 7 22 0x7f3b1a8881dc6ef28b327ffabcc23b2412921f3da8de411f91509e64efeb263fbb629f63f9451fc962309cb2bb106c22dac93cfb7181caee6a7b608fe7a0fa651751b2657249f64ba683d7d9b582a306c8c5ddfb0f7b42eeaec5fd35177a9243f0235951a1e4b45f2f7449c7)
(br 161
(pk 8 25 0x630ac64d73d0ac1c761ca1dea07ed71f4c81b25cbd1f1cbd50dfecb0d40eb91238ec89ea191cd19e6961dd9505b14e21b14dbf1239c46414cd5bf2c9b73a3b93a43f9e54c5656332e97a8e23ba35174e470a47163123eb877cb10f7151d8e29bd92d9773445cb260b9afa59dbac7658ed5e05cf4494669798444976468f8442d83eef2107e2b2d5fe3a8b599349ec292c717790bdc865945c566d12382d92c5a8f41f95f2a2923bcc26bbd7a3551c29110efae1182c536307e3685c7fd1b8871592b15dfa83216cce92e6916f057b42e63120acd6bc6929eea2e1209c9b3a4b0cac770521d2cce887324bf35a4ca8c0eb9259dbe6123b06c2484f463dd076bfcb147e7d7825c4cb3fbc98ec51dde4aed4d2b57)
(br 177
(pk 8 22 0x3f67846bdaef39ae291cd4dcf19f9319f5a886ce51d128b470f94f64dec2fe2ea3510b6fd72b824058574551c431f2c9ea8e725719d47124b57856b4cb11a256a825da5d68e44f31abd459321c646757fa328e2ec9df4393384d6a5fc87ba1acf44f6e864234b2b90d7d534973bb151091829cdaf942b9eb26ad3f87fe7b88b245d9356b75fb5e2577b9df94377f73c3e7b3bcfe6dd23bb5190c62d62eca31932f3cd3ba39ebb24221921fcb8826b510cc9f7ab5d43e7b0536c69932895cf3673ab1e0beb8d5bf5c566bf9ce9ae235a39c5c57dd35c44e794c982915f2ea2ac8d2b0efe2b659fca3ed992fe6d11a9e576e7811dff26e6d2fb043c9e7496a3791e849ed5ab74a6be8f2cb577a4ddef05f5)
(pk 8 25 0x1d0fd70275cee1b5198f11d79b4a33ddfcbf9fcaf8b9da546df3416090eec55abd4211bec1eab99d9225c1ea9faec7bd55a7d9b4ed11bdbba7c4f8eefb9dd9563ca78748cc98f4526e90d468764843d3fc802c86c9bce0b89ea286b5e718cf43d12b9ac230fc88e3c98459dd73b18d5a6d07e6b1dca78eee3d708d145fe48ec973d62db8d9357705c768b93a2b35b2de62a42c7ab4fb3f80793477609b5e435dfa8c39f38f71e91bc80b3c8a545648ec54d76fd9379de4568b3b1990fe99c71da08f6873460759e4b08c2be22412ed12f65c0e11bebcec956a5487298176e5aebd711dac799151fc364b5e8482abe8d2ce90d4a7d13ed059ccceed1579bd4e2d257ef))))))))))
(br 133
(pk 7 27 0x1d42c8ea3fa6b404211f0d3188d9665d106e2dee65f18653606eb4b59457ba02af5114da949d592195295de5456eab65a6c362d2a29c362e0af514ecffc763f831335cb84de74ba7f7983a2a5fc23aeab5282abffc3e569859aceb744524ad59661fcad1a8b8ee8ba3)
(br 115
(br 129
(br 157
(br 158
(pk 8 34 0x6d82e0bdeb757b970c8ec16d85abac97ba1e66b1e5306ca52946d2c942384aa56dc6e5bab8191d8dafaafb0b05dee629f0382834adfb16edfe9737a84ba5ca29a4a7f98abb9cd08e1866377a5bf6af2fa56577acdc674b9de734455d3370452998d432db111c8376095c955efd81ce6ca8dc487fee92fbd92c77ec14a60652eb8060adf14d3af505d8263578644ad67a8964ad76d)
(br 179
(br 107
(pk 6 16 0x52a5ab66299535e54499355fc730e70aa63696853a242c24ce5739904a2ccca9bbfc269916f79def3be02a669456bf9cc5a675f)
(pk 9 32 0x51ef5c8ccefdd4b0e262ad46a221a922bb0a28a4eb8a21a291989929026bb5896dadf0f3371306aace68e57d3cd2bf67f80958d444f2ae79a226e02a297ba7fdb9feda10bdf5295dfb45c9e4a6f9e6fadd990816ff64c41574ae351ca884c12c439cad7f3ab5ccd5b398c6654c0d89e22ca6315b7c15fe7136b3012dc4fc310b45c6a318ac4c2b5784dae2f510d12c086dd1a50a12b6826a5991b43f13c0ddf21a741fe934ae799c34a087d2ba6486a5c52d1662b368cf7c4faf82614d3752eff13a2b9158941f89edff51b4ef66a5d824e8e44adf45debbfeec5bd822b2bb5fd859cd5f58f43c54ce2795dee993aadcf8f78e75294dfb6e93a7357dea516d2d09bafe1b5b92c14368882a5c356ffc897beaf0c7c9e69b5aedb4305a1a5744ab76faad8843dfdb7c4799bbfdbedd6d9be47bc57afec5e689de52e9bb15bff2c7aad7f274a6afc5c0adfd718fd5fb36b3289b617734037bc0d2566734dfaf84c412f09626f736d9817b0ae0502279b6941f92efc4a5e7abe3698958d7ae369698bea06ef8c44bc33b))
(pk 9 31 0xd19ccd7ab6a7515a6e8dd7f6f8a6c454676d648975b359ea4a65369de3dde56d0f24b294fc9deae32d7bfddf32375aec688f631a2adbfc9d1589e3b0957cae25679feb76b8a34a1aa2e06e29ad4a39f2576b6279e79f3ced54501f042305946be12672b8ed72c5cb9e4ac8eaadb4f503ee3be1e27b247667852b6062bb7d28ef7e524258ebbb275058ee672b8ec06dd169989394e65f7d4a3326f896fe2526f1d80c2684a3ada9cdae08a82c85b1e8786d8aab6e9982d6c54033ff2f79dfee56cceca58a1b7b8aaacccf6ea657aa99dedd79338944f416757bab67367970c772955b326a699275823bd132c5ca5ef027afdd8adb52971e2b6a7e51b8c69946e0ab93a82ec157a1872b9c519b693213efe4a0d968173384a376d51d63cda66ab05158dec5f53cef875ab6b9afee36d6ca621e290f6b9578a8dc158fca33511b32998de223bdcef5077660d51d5f0502a1efbd8ae03bbc7762a8a12f382abceb4a76c76c5b96ed705c1d1d8aefa5731774e675ff6d45f72a61b6a94b3a9bbd45486145a66df31537252ddaeca9b8a6ce2986e2d4ba433312fd505ab543cea8eb271e33b5816646bffb3c99bfbdd5b71)))
(br 117
(pk 9 32 0x66ec9bb883423949bb3de18477f1dc06bbdc4fb3145d786b239413682e8301f9e9e34a3590e110d2ec7d8e3ea73e94777340d52f93053bf1c226b7a78bd4417b8ee622435d883a0dcbb6a7aa49b5fab9d7f05608ee5933d93af2bcb4caccffaf8440b67aa1c45c5ba5faad5b5fcb238b3c7202b8fb9fefb294ee6631525321b06ab6fd5fc7733ebca52d02657a99774fb0dc58c902dbfdcb9379962d790b04f638f232494aa62ec560d129830da6eef5b8d44f250cfc789c826cc9377cdf458354ab755925f177a64b40d4dd3253074b2f3b5cef2bf70cdddab75e77856bb1e6d26e9211efe53fcff496564932147224eb9dfbe77b308fdcefadafa24ac8b5c7c823ad924d75fdfeb2eed45337bb7dde2d176320bf99297bc134c9694a14eff58318c595f45ff916720633c077b83aadae5941ae71763bbd416cbfa22564c1a67bcec404140d318b18ef9177bb332a2d4f7ae3c5945969ea45ccb69cbbdd8a31ef31e83ca66f3ff95ec7bf59339af38645e5583a4945335f295f6f639eae49069c454cd05c255e667f)
(br 162
(br 164
(pk 3 4 0x92f63b01813254b)
(br 161
(pk 7 26 0x317b0745e37a0b73da47f3888abe4b29c463ba0b69259a4bc7b1dcb50d29e8a0c950ee4f09613d220b7e2262b89284a3f888adbf31abd4e069c89094f64b98636a631fdcf2ac94770d1040d716fc4457ba282035ec2e03dce639efc90f231ecee2bdb0f7e456b20be9c56710a4ec120dc72a28518964292d0770d03)
(pk 9 33 0x1b7e44d4e332362d9a72c667f1a88de2836269c7be2c76b828bcaf62db66250a4bf18c683772e8eb1e33ad9e6ac63cf1c7fc256ef36b842fbcc618f797e46c9b7e31ff04be40e9052a2f157f96e92c5e22c71fce28629ffc6418ff2e3fe79bbca8899b942565c9064e2073b0264b43d6e83216c717f7fa8796d8358d3b1cf2256b1d8ac441d3bc4a0b611c291dbd41d57c4748fe2f993fcc9d22793769995582abedd7a8fe0d8b1e588623f88ef156d961b5bbcd07de53f0b01c82f88c43734d7c44051617ec49943a8ac2c455f3abe23fa1603d58521676f241306928f2c5aed2ef55e534979de1418e911a37651def10d8feb70579aad062f216cdec119c998182bb95c546b24248dc132ebab7559ec7b55b7e42d5d4684dfac9889ac26bc66aba0d6089e12c6798b57f48240cbf15d5584d09f21e1d7a97f226dd7eabe228b00c3445f97b08e8dcf20d2501be704660312abccd09153bb10770dc2c76c72d)))
(br 107
(pk 8 26 0x3e89223ff55ab6f508f48fdef21cf55fb14adeb7674dbff4dd07453cecd5b1b7de0e7792cb50775779430d71e62a0fcd8865a562ab0a528d58e231ce0b9228ec6be1cbd4cd56c141ac921cf3667f4580fe8ba562738d18f791adbf53bced058c544bf0a0536dfe3f8e635ac5f5886a463fa9e05c90e835ca0ad2921dbd5ba2921c7799030d564b21c7763d8aad4675b53d160a6d7983764bd5890407188410ac721c9231232fc739cd8a7d99e555bfd4cf502d2bc9858d5baf31a131dde6241ce220243916e6d275007cc82a79255d0821226f20dab2160e824fd06b1e756e89add9492bf1d7ce36bcc522ca1b1d32ef2d)
(br 197
(pk 7 32 0x18a2346e6b1256e4a5b86cdc499adf85c49b9ccebf9d597448d51af0355c762be369c38a352544eaf36b9bba975fa2c25f70decf14f32ada2d1b94ccf389fc6283bdd320243a9753dec03a484a2c7657fda46614417a8bc862d558ee59)
(br 173
(pk 8 31 0xdb690deb74dde6c52974b3a8315a49e6cf1191aea6b1a695e4945fe35eeda3da89aebc4935b49eeac3daadea6661bfe3b9f659218a73f80d41ff9cd1ab74ce6b52ed83d90ce471e6dce7fe748b85150d5a50705883e55b66736bc6dffae71abf5ba16c96df8e4cf2ba8a9d931d9cd03d78994aafaee23772397ef720badbcca0eadd7465099969acce6d58c57b223db48e70453cdcf3b32b2945fdeead86c47e45622cc9e3bf794bea2d11a9920d32f61b2648c2b253fe2e1d7fcfe1a8dc23afe51678ec776d45b5f)
(pk 9 36 0x6ffeada3476ab7bbd41c16f4aff41e51dd999e492fa144457de79133ecff712c8650d715114cf3a852ab23a0e3b5fdeef31045f74b754ab76755b102c038981d98b5f2492b8ed4e06a5a35ba11e0885e754bfec2d5e2206958cc0769a7416573f96474dcbcd24119e17bc7701ce2fb234291199ea5d059ad8a3bbcda5ee208bca7ae33c0e23299f6da3ed64a88d4cb747747436678c7e42d05a6eadbddde7129aadea220ad2208769e52827e405ea7b2d0714908dd51add2ba9c16c96668b1fc766d56c175d54f18fdcb837559b446c990ef746ab699388ecd64b458742486f3cc5027796bfe2094c15ea2f169642d7ddc322e17d0def0f6925f4e267a61afe8ebcdba237b9b7de0224e546eccc7ba5c1c077d9e73f855bb8eba4a39c532d27d96a5b9f697fe2f168cc2814ecb2bf01a26ecab711b5d2d8246b4b288d6ecb0a48751ca6716dd286477673d10e34556f2b84a2b6df90e21d298502e76f3493981b70d17fe2358a31fb054f1d866fa5367517792740e675b84d7f6bae188db5ee79591ddea7d8b4487529ab60a6df24b43)))))))
(br 119
(br 157
(br 67
(pk 7 28 0xe3c78a04c51b60afa3b85b6e130eecccbc997e8b9cc996d7edae0a3f65b5537194c6c52b9cd32f3b2cb4869b97ed705511caa83a29d20cd6d5649155b4cf43d5b559256e9bb5cc477ee07178fe4b)
(br 153
(pk 7 34 0x66c53202e3779b43edf1474d8f8af2391b6889554c58ea283707e6a6fd1c71f501dc54303a6f29a417795dcf13d933c8999c3612e79437e9b426ccf52b28890adcc1b608499c1b9b594e67633ddd2297ca0dce6a39d51d328fa376fcaedd64c86029907fd5dedfdb1c609b313dfbd2773dc0d6fb04df2b655e2dd37dc4410d84e915b7)
(pk 9 31 0x2bd30cb1c77338765554db36a618ac69adfa983ba6b8a9fcd7c994d159d8df791dcc5b6cd832e9de9d0cfddae3bb2651d3544c26ec541c7abc810e84a5e608da0a4dd6e3e630e46ad3c5f2129fccec984aa29359627bf59371f81da62ed9b7ca3445e351bd935ba6e491fcab4dbad7056f8c83fb36b34adfd4f2ae1299da4d6766586dd3a2672bb7e789a6f51299d2689ec56f8af0b35cee243f8343fd533e311d22ec554d6ef17f901fbe853e52e890c81d931fcae86696db8e8e0fb48da786763bafad771f83a620f9fc1598bdd47bd5711c603ee32fb8e5ae4f6e81c327aed805c6641fc95e44f1a6920b82a7f5fc4121b0593389281c0731b4b31dc48069a00868ceccc6c77abc95f6c3ff1993a39d4322f1da583cb2895fc9d6ea3aef052a3b8c75dbfb6b72ab8805aeca62aa9636e8e4c0f92d9202bfadc6f33c17449c41c09f25e150125a183eea0cd1caa6a1e44f6ce2071a92c5f4d1b665c74f)))
(br 155
(pk 6 25 0x34c871dd32bf8ab143556831fc4179282f381cf226192bf9e75d4babb89f55176d58bce0711a9e734e35f3c8349574d343034945e3b01)
(br 153
(br 122
(pk 7 24 0x34e5bbc7251688cf7ea38d4a2cba2431ddeadd39945ef02e4f02fbf18fc80e9e361651208ccb262e2388c95f19fe899a69c835f8f5df3edfb2271b8d96f20b8a5ee66390986f4a2cd3de8d02d9a78de5858e7241df8cce89c604bf22c392254d25a9bac2d7f833cb8869922a66f310486563f688dea790df3416d558f53a0d8e55438899bc89)
(pk 9 41 0x11f1b2c872fca7622abbdc7e4d3063c957a9f6daa1e535b87f3a41afcf32b1c56e2b62fdb30acc5de710c97e59c13059774a77181ba4ee0ee1a304371e66894414195cec6d8c4acab2c2bfd069b677418982c9b67719d2f4ef21f6298fa453dfd1a4388c47dc8d2a693b38d541e48da1f0204bee6e9821a37894ae670d8acccf2da655f9f3446b26bdb28e167d888edc75479caa22313d0f674fb31717aadd1683121dcc51282ea79dbc8589ecb35998cc4bbf06e0b98dcf4caabce94a9eb733658ad05926bfbace8690e19047a4ccec04d279d9a9ec998a66b70dc92693b3580916da377a94c53d1634a296a514cc4c06ecc82235882de1be92a639ea2b1371adcae6624134193b16335bb8864c458fc6a38374e8d38fc84f487641ef0efc5d215717ab256e628dd839416f46e27b6d1aae710945bec6638d8b1efd779c435677cf21dce26fd975d092fc3bb16d8e4d2c669f53bc7c23fdb31ddf95902b3bb3b708a2db6836d43))
(pk 9 38 0x157c8ad06df1dc39c16589773c4a55a7bd5470af4c07e537a9f6dd58fcafb63f94e4415a8a2eec7a34770cd390e0dacfc9e5b4ac23a2e6311a6ecaa21a15ee8da2329964ee6d88f9e1b73ac99cd3350f3395c775165a587265664b7a84a269e24f0eef29b92dba4112057baca270b024a84c88777b889d8116909892b97ec2c4164c523b53eb94579a681b53048354ea5ca6fd8fa6ef33fd535c09e4bc7785d460c18a54abaeb3a71d9e4193bb2511add4e1a02e56cc2b3b8967f199d888911bb63b85e7982b3a7c92a8fe0166ae91a5415b3574544bf15344151c6a221ddf2a97e17efd7c07c26cdfac1616734574ecb338bc55b35f4daf7f2a2a68df6676f226fd7cbe822a7675639f31b4edeaa38d58841069b56e06c4bd5935b9c87205e76fc1de9cac3fb311887afa9ac93cc88963b97824cca291630360d9653f9d3490883b0d6231db3cef8821db394dcf0112865966b04d5c5f3253b4b4d328601bb6ef57c0d3f9669caa36ab0ef295d634194db565bcee78bc4a43359984b4c1c20e64ec0fc68b0c10d258b55133bcec99aecc35022f317b7a4a8e22aeafaaf9d4860771))))
(br 154
(br 153
(br 179
(pk 9 29 0x8c6c1b06e11b9857bf569c60610b13ba11d5829af8461d37f93540df7c18ddaa9236cc98a3e3eedcc404793545e310eb5cbb6c66b762c1671d7c2adf898aedb335e6c5a7639c6c721ab4ae1b85633e36adec7278121bb7eaf998bc0c08a53f8c254edb5bd5ef86de36da2d06b74c9b6fb0f852a731a2330a554e6ef72ead01164d5157d72ef8abfc61f6da9c1b83af6248ab8c09be553ab2507b664d7c05569e2e5d450744f01ac5924e99a08a0e993569c85993161f37dec134634c7e5f8c16d92a059cd79c262f2be24a2becaf976c2c410bc88cdc72699a3748d69455a23abc7358e42c9e2beb50c1256511f146340996061537c85bbd1adf93a733ecadc6dd21d3e98049d04d32da5b90b7562807a6399d5ecdfd696edd7eca61ba22ba644aa569bf611d5a42cde71b15291d5eea854d5bf7c3716e36daa8bf6674a4e66dab09dc787d89a64e9ec762a73efa9)
(pk 9 32 0x3ccea5f4060ba53b60eb8c5ea9218461d929c7a888ccf25b52aedbddd5a809c6bf6db15a60d71a525697f8faa8dc1b5931e378906e2cd5ab52a557b29e63ceb92996d404bb84456db491663a550951532ad5255ed819b606e5fcba99f32a8ce55f62987bab2ac376da6751f36cc91f4c9f716da63d1a1f6dafedd21aa50b39e1fb70520163a2c6f09af777765907449dd218a6475e8d2be65de7d90b9f026c764a2e7cea25c5d86c44fb1afcd7f06e79ac90c8def4c88c560c17f571e83df2b544f628ab74cabe9f0f89e57d380cafd31299a672b08f18250369ab5c7967bc78672b74f1e4637e64220186b3a630988ee1a9e3b37f8c75f383a667b15831bf96678b264df2a0346e2ca9c068b513dd597da911ed8aac5bf88d6e36e9cdf0d56ab74f99af311e3d967b4598fd38d15a46cb15964dad30f89ec55388954ea2acdc633cc8ce0679e7d6e4cd4983166fc1a1b1))
(br 157
(pk 9 28 0xadb11b6a89e861927cad994fc7156499c760ff7862ae67996f81533490f8cf976d2b7ae79d4c499f7181f6dda8dd62257ec54a657a4db80c64f183407323258ac77f1e6d4aa7bc7b3c663dcf8503e929933dba25558db29021133a2b1f80c4d2eafaa390c578f89057798aa8bc6ddfab413c6752dd0b35e647ec15ae8b92c08274d33a8e1b093aaa80644ec66123b0940ef824cb67a64cab6528ef755655c528baa8e334335e2edf00b7c6f1ce8baadfb255fc449d0dd7c56ebcaf221b60bf42924a94059633133344a07d89cdfb0dbbd47552be241bb5d85abdf14a565c296383e921a63d107cc49d17d1ffdf1bde90c14b0d31afedf5699aef33d54017b55af358a99caea389e33b5dbadf5fde1a5d57a9554ae25a1ab54717bbc4c7bc70ad101806020f9275d0f5fc1fb26dd1b4a9bbbe63916281fb38917f6294d4f391c299ef5efaab10db5992588674b01b74454717657639d86df8aa98855cf52a52c505314bb98dba7343d7f2989696099a5613ccd3da2edf99db)
(pk 9 34 0x29c56a1acb93a7bef035922b95bcdbaad3da88fb6f8ea47de63f2dcfaa3d99ed46ba1978ea1494fdec52989506a266e7bce7b9f0472c5641cfbcd44a666670329f482ba7ab0083544d9b1d1a541d21c4f0ec1cd3e62586a88be8f81829530ae540a8e7b0f64404bcab325f415a4554f0c9be9d05d3219db43bd20af3aa419180896f74e29c822b0183fdea384632aa66517b56cf83dbcc6b8f616d71506e0a8ddf4ca9c674a56cfa893ecec524a76d6f8da4f09b9e79fed0f569f669b72a8d99a6fab89406b16ae384a4e94e0c4b2320d5464068ceaa584c0e83578672ca7a50cc1d0ca9d5ef9a1a128999adb2376f610fb74415aa23316badd060dc14367634877b6cc32575167294dfb37eb9e250ad5aab6f86f4867a4bf6483751c1426676168dcb56a553b03007a456191da94c60483519f4921890ce3b7782ade6596e789f99835599f1886033db1e2b8b0661f0d896e80c63a75b82e6292ae8925e1cf4953517a48c0406b301515ec0ec94f90c9f7571b1e57cc8674c36ead38a7833a98d96dba53740abae793e4a43314467653a58eba63ad69ed16cf)))
(br 159
(br 153
(pk 9 30 0x69bf95e217bf6e01c185fe6732a637349199e490eca9cb719cf287dee8d01d4864c65fa3455060192686afac152f180626f37b9c5b679b3847e7bcdf7d96457f8c46a8e3cb8b38d163913ce322a5ce3df38c46a55f334867781bcff867e338a95badf4195c0638c5e1957bf4aececd9f1dee303575feaa9f1d82f5a31d95fe1f553136abfc60dcbf3884c294688e98c9d26d3ed16ff05d46ead3109bc8375524b61ae71765fa353e14bd8227d8de8dcb28bd333bdd6e577c436c5cf996064fb2e9471d4d2e13a20685e069f45b4dfe949c4e3779f6b76f84cc45e4957ce2ff0ba1c307cb48680e9cdf31018945e338d6a42f05fc82979ae8bfef964e6837a99e7d90e34837ecdaf2aead0350e8b2dcff492c9f657b6a0e7c0354bcc5e590fa7fbc60d38da1ba65634f49eadfff178948707e344646c188d834165710524f77d944fb5b9ccce8b2b8bc6a3b7112564b7399c40c7db7c86bf165bfe67f87ca6f30ac3702deab721d44d69f69a2d06d2736d19da5443eb73ecd6c66781)
(br 157
(pk 8 29 0xa57b6827d05b8b1ecb649b58f97cb8c44761f013111a814ddc4da87b25974407ea28f18ecf2d6c422029d3dca563ba4dcaf63de779eee305baf517b0172a7c6bdf56c068dd4c3b0cbd4acbf929444f5116aff39811e4e607dc0b959e59fd57d2886b75931795cc5470081ab4a2017c597ebc6359ef457d391bfea8b9113706adc089e6d51cf31722fc6669283392f183a8619c469456c71cb7fbcef0a5ef4945a476250a6a87af9026d578344432ad1b6895c3b7ad2876f8a2e537ba1edf25035edde6263d5db)
(br 79
(pk 4 13 0x3040a8e220da21f67c065f99de4c635)
(br 122
(pk 6 25 0xab4f0a55d2ba706be693f1721b48d694cd7aaddfb6f9f66d012b035e754b20a192988ce2076b1c5a7c9ec49af0a617a27bf1852b1dd5f455937c46a66b9e1957f7ab5968b)
(pk 9 33 0x3dfc8e5160a56f4ead6e89544f2a2af6e99c83f506ec761dd56966804ce114dfa7a940a405ba3bceb8c3435f90d7e59a208228bb90edaa944bafa224fa6e15912bd6f4f7a90c7f6941a969dcf3d7749f573cc58f5a7df37c4bb044ae7a94ed5a3067d555fc62ff82a5cae7122fcb6da506a5cac4a733b28090c7ab3a9401129b4cff201098656e0fdbe4679af1ca9dba53d28ce4b8d6f21a795738f9e577fe64c068ab4a73f5a81aaff88a52b094cd529da8ae34f993f16519a040ca78080f290ea52fc2338874cf1fc55a4a3f1b6ccd22dc603626d916fcf51331ff8642354793dea90c158bd5ae02db1fc074e19e95164a5300f755b17088ceb769caa06566a01b7d57cc576e37b1e59cae7b71b74765e45c56a2631a8bdbe4f88e340ddd28a95baa60ac66a866cfab94af22914f545e7646d69446aaa0653aaa1c0ccf93ef702df9e4bc57df5521d444494a77b4920d4a718bc340325609c7beae8e417514aad6af3beb43b028b3da8bcabe3107cb)))))
(br 202
(pk 0 0 0x0)
(br 164
(br 153
(pk 8 26 0x3cf4d1a33a2430913cc60911132af7cdfdb04d5c1303199a7eeaf8ac4f21c582ba4f303710bc2531df6515458cf8cb7fd37d8c257b04da209b9d3ddefe3115178478d16fda51c64d296b42ba2dfa1f52819597f1313e37247a2df29924aa06a3865e7099ec669574aaa1362439a40abe8d0aafc032f2ba56157108887c75a41a889d3cb07cda8305b9f0044b8ce3a69d5beaf95cd35287dfa3967404d6135fca6aaa2df158189e9f08a880e2f1c55a5539dd94abf2fec5c6ab63818362652cf9ade09a2ef3a0dfb93f161a78e9405447644030fcca031c49771807fe12138334afe2bfd67)
(pk 8 25 0x30ff836701b122eb8b9eca338cec4da0af714a0ac4d9fbccea82666abe20ca4a7ca352987c5e764f8969b7d8edb7d2b4d5a191295deea27b2162a06e0532d2cf613a57c462c1956625e398e032bbfdcb82998ae7c33abe06764fa0c9663a732bfc06d33dab73a4fab413a64134d5633ff3d89e949967e9a0527d9c62f30371064173303855c4572b4fa9d5bbe20c23bcd70c0d5a633d82ee789ea767413bfb69255a7d9e013a55f0fbfd4d6fd97a6573d83e0e332ba8edb3a671982694f651734cf0617b882676099c4cde6ff03145b5fe1f08d3829edddcfa4afe419ed9e044fa2d9d8e3b01e3))
(br 157
(pk 8 28 0x5f7fc1cf8f1775543f14134557944a16dbd7c576da6543f046f32fecff9b84f1ff8acc5afdd789d168d9542d25e51ce9b88e7913c36c17504be436ef3ab2666c522d8de2f35bc238ec39c0f6c2786cac7f8fa44ff4a4ab96fe45c39d7f277fd82c7551988e7fd1d937eceaa5c7609968d4445e1f98e8bafe5fd54cd85e504df45e22fd8ec1333a53596e56572fa067fafa3652d15338d5476021f0966e0fc5c721a0a226be3b32ed8fb8c1a0e8bc3566227535eb84a39096262795c5e223549528ff133b6fcd6ef71afe0aaa0984d1289695)
(pk 9 30 0x7941873806262f04abfe446596d90f62791f29906978a2782a27de0d026a9a82ec1be494c5033297b32ae081ce3e8195c412598593ce68bd8ea21315a50a512a2ae9c40ccc094e77d2d1c25ff9c51a391280a8aa91493fd0c83c95fc36c66c5fb13553bcac5dabe026bff2494c1d105451c55aabcdaf7310982eaf9ad4e0ac7122b7de8b809654e0a541347112a8f826a70d2ae09db8cbc4833d4eaeedfb53cff03732481df751ca794183f1309eda3fc46fd9ce556d1b14b55ea42cacc57ab12abdce62b1f4684f65a0c34491d71ec715a94a5130ddb81b822bf54a22485a2cefc93bdc4460dd1a2b2ad5adc5e83310ddfc399df4af745adcc7295689547c4f12e0d32c1b04051a23968c2de6068b98c26025e795fb0d835257dc57b90c54a6db79d4b2ab0c50f8aadd8f496adf94a68d0bb2544d6e3d7))))))))
(br 118
(br 117
(br 129
(pk 9 30 0x47df5f31e345a64320d4202f3884cf24af90408fde21ecf8db0dd6f7ebd5e76490e448b2ee21f066f46b75faab622d104b2c772eed0179c5ef564fb917fe45853d66e7b95f1b214682bfdb5be03466c5fe97417bc5e02aeef3b974590e126b299fc672ce3c0d36b04776f866a4337bf7a641fb7d1655e3d9211ed282a29cc85fe0a2df20db884de0c77a238d2bce510761068f538d1ef20d5d52ed0cb1e3fa480d495fd85e56edf769b4c4f74620ebe4a5c41af20fc4f6139aa58f1fd9e5281592a92a7bc92505da62fd4dc11edcda3bc89dd5cc2ed0fa0b89ea55158e2463ba15e0ce2cec10de14697e1f4173999e23534547f9fe0d3763adcdac133bd4b2623bb75da35a308ef8ce6d317baa71e31fbcda622d33d52af925ecec0d6e964c58471672b)
(pk 9 34 0xf67a8538c23bbb218d433a510516107c77f6d4e6e130d2e391b60839db54a5c4f0efedf82e397687d56ff33e8ce3a695f7b2a867e36d4f7de4402daaacf67f19d5f388fa1ce5610dfe9e338d8ad6e8b2bb29bf622ed3687dfedab8ce692708de77b1c3677f1bfe0c0c67bf9edc666eecae3d11bf6da95d9643e679b708238122ca807fc449237de261037c61f60d54f6d6f008674ae2a682e576986a5d16da8de66ed7f63b6b063f8a51b1fd556e6d5343eed7f99f474438866e385062af71a86b4622ce935823f9ec3f1c6ae25c246a186a68ad269ed8222aac7e78e3befb548ce81b0473a31e95d8475fd0666be23355ca5a23898ee9bac28bb04ae669f78e5287f6baa3395c736d519781a0a2d1bcc5fea220bd4bf4682e64d7d16f63358e0d31def7c315fffd8eed6fb24a52de7df7aa664438f19c2d8b0378cf6a2019472b3310d179c4609b1518fbe328bd89214a34d458921b0d830b77cdd3f58cc80e95b1e6b2b89721068b31621993dfdddb4ed512ad9c06c7808c5ec88442b01b6d495f1db3c33fbb8d46a9aa771c4631673330daad5267aab1e2af7513df9))
(br 157
(br 129
(pk 9 36 0x17ecedc965355bdb26b91cd4e8d4d6adef9967f2962ec9b0b104df3d791e72d1764e1e020371b0377c6a4eb266b0145c887f53d22a069ecc509a439f14adfb2ad4701a52a58f43daeb0467059ac3db9d225a1151eeafbd92fd81d8f7b8660e8d56d72332fc968d56ca6c98afbb099ad8cdcf2ef0fec55bafea78371eafc0e530113cef1912eac63ee77b581a6393ff26e60ef88b0abe2423320791d98687fc2ce8ee4a7c8618c2966b0915349ec7a0defec5df7ec0dc6c57f4b059d1ddfb0d959bf56278508b38f63f94a738ee67694cb687a5fde43e9b749cd0c92dcf608ee07283443f6ac32c9efbcb88e5d7234e28fe658ae6ea23b869fb6e1933a86ffd145e055288e0bf1b0d62adde557de670fec2fd9fe26323274557544ceab79626977910dedf37d9a4f05114368b4ad76237a5cb3ce741fadd44776d4b03a49be369cecebf6717b9bf37f50ee2a8786c1fa2eef15b743bef947c8fe27ed896b72df09c53235571ed9e529fa77608acfd45f0b7d457a94507f1be8a6d62922d294149a669edcf57d6e528997fc13f60b2dc29979d20bc252ebb2fe1f889859c1fe95c4b752fa96eae3b8bf06b088aba3befa58a62bcddfe0e38893b)
(br 119
(pk 8 22 0x15cd64b3b1ac4c5fa40e4312dee2d051a89182075582eefaaa2ef53aa8e35317134cc866169bd84145e5faadea8bd7f8ca5e88cc26a2f883f55b2c24e3e471a79446df287a658a8b83f73dba4313dbe25abed814da1f534c5474dc6adb2ff456e7f0f5f20376f7d55fb368374a6eaaf736a97fd66791df18086424871c89be97a8da7771d11be5e7f37d4ba6ecb070bf04d229f4d660384cf008fe8b80583f038ec6f357b)
(pk 9 35 0xcd337f6d8c9e1550506dfd26a1e752987c23a9a229b95c713b19f6caed177ae928b30c0dcddd2836c560d2e00f2f759d09bb599ab7575820ddb623a77c0de909a205f8f6d83752a2fa444e207096fa9af7f2793481bd8c4fd07d9d56f508d50ce47083696368995fdf2be25ba0a7bd2a6f197f1cd1b6fe992980d679b839e9409e72cb75fd54445fba33ed99a5764cc5cf3eba467ce9593266ef38b6a5709603a6fe1f7945caed9d6e8cfc6b76f95096daf71695c2276e32177a641863e036f8283601d3ae5bdbdc4f055505c0d8bb35125a3a474ec9d012b8078cab672be75990eca89655032b2dc360aaa8ba8a98bc65257611c1a57c2ee1bb50af75be531fd23d96e0d71aac579915d227a2ea34d0fd0d6d46ea68f4df0310d5d4ac100d14c8bf86a88f5ed0f6eed8ddd3fb03464daed1a99116d3b34818f41b576ebf61f9dc7f)))
(br 129
(br 197
(pk 6 26 0x625a42237fefa64554a9b86cb23ba2ec71fdda12672b9ac07f990d1dd8f41a1e19117aef8ceaf8cda493899e71d1)
(br 100
(pk 5 22 0x1371eebe2afd06affdea5660a99012c924cf09519ac8725a2c66e2c1)
(br 162
(pk 9 29 0x3b24882431c84bd58230b8e5bf55f55bbc04bf46a9e0a02423f86b0b63ce68648717b1c724964c26f610b4b2c543466e08821d83708ef66a4d79d997f73de710406b8810c9ec0d60aba7ffd18f41e58099a1d3bc9370b132d8239d5f104cccd31121fce21f4c526b267229ba4bc6244191794d0d51b26af98966e52c3fa8c92711d83896db78bc26073d98c5803b15c364ce6a358e392497ef67d9691740d59b1c344109bd8f717bf1268ee5057f2cb04db78117a5bce20a9a195c88897840edfb6c9e01a31ff36d0b558827da2d98886426a7ae1a34872117b1ec2ce6b1c04659605882353cd63bbc5eccfb2d24bd9e8a28de222f330277fabd2c787a7f1dd164b0563f18a2f19c75f13c72c2f56bb416c7358ec451a716dcc86213fbc92e34b1054760bce3935a8c323338a6e222687a8a120d0552c92192f1e622e5c410c9d7bd32c105179e817350bf6c398b36c1c666dbcbf55adde6a7bffbc4b43916410b50b11a6492e305217b63f9)
(pk 8 35 0x678436a4adc5a9dd8dfde73432027107f0dbfa2ef53ee94414b359061fc55899af4d2f199a33df836de2a3fd1431210513ca74a5a86a59acaef57b81c2620e582e714b6913c46b7369cc41769adee132cbd4fb0c8f4c40ee3120cabe6b9914bc6a089b87fb72834a7d88239335bf57c4f1f43fd2e19a9705ef4c9b49271671a47fcb1c74a8bb97299b4358414929921dec1c5c6cd6ef39b53249104720213a467b6ff2c10a5499bb7e8bbc9cd7f3581147f71502ca299bce3926ed645f2666b7fde332781be941fb56f3113d259d45dbf7939afe426b6d0ff844b673ecb2f50c8f5ee9903959b6f3da662c0f9a252d2694413398aba669edeaf72c9f6e345b6df463d9dee2cf0fe6d7a9f699778ed8206c1b744fdb))))
(br 153
(br 107
(pk 9 23 0xe2122f312163d8a5bd5bf7a40e3feadb43e59550d83eed668b00d2a8b264337ebb9a5b4877fa108694ed541eeac0f96c431ab01225fd4aad94c4506438d51624f56f9794bb652f18ab21bf84bddddd84d1bdfe6d8fad22ac6de613061af7984bcbfebb20e972944771b3bec1895684e3060df7bcc3e57694bfd78bec03c188eceb25baaa3890b14739d5dd8d4e6ef4a44f06b25fedd5ba4dbfbc8e696555dedbdf63d7e10bec1d64abec763c63d083ada9910ef90b1bc42d8ecd8f423993dc66584eac8b3ed9c42044276990b5491089109984958fb2163d06f3299cd7f5bb2456dba48b095f47c676ad7d2af490d887671a10dc62d299369c653104d60df1c86b73ed0f52a880910fb0fbcd5b8320d89b57e2151de745a64267b7ebbc6a4307fb6092b56934f198b3aa77)
(pk 8 29 0x196e3df2139bd74b1e5cfb97e8d5597232d72c9111ab097ecf7cdf7da951af621ff8dfaf812acc95476e34680ae449722f31c85bac509b08483755e979ef90e2fe3310f9b596b70119ff9ad5c37fbdea120206d59cdb5d217c687deea533cda6fbee2cafaa88b5511e31a90cc74846e4872be0426125fa348b6b38d08bd9c7b3bd5c877baaa2d73b606cdba47af79cc3e6db9015297e8b6d81d1a2f21f20e79dd8ee3661fb0f83766fb43c1adb5fd8ba5bb54234bb04dbf2997aadc0d6741a2d1a4233022fa26d958df3b76abbb05fb7fafa8d4c8243b7dab8abcd568b7971))
(br 113
(pk 9 30 0xaf893b6514961dc489a8a6d4dc54ae66a786c990d63cd2f61284093b850ef5f3ec212aa2f78841cef4c8472b9ed4d6746a12c7a9709327b0f834433764b3a0a7f718db7d8de1f095194cbf63d5f05622584f0eec76d9e127dcafe9b9aa3bcbf28d26a9128cf687afec9711477388ac47d86eed514e706125da2532e219606c79928b464cf6b5d8d7eae32fc96664c8a3997c4a3135172c0ee24cbd8ee09eae5f910ef5f63c38bd4fb43e676c36e647f4dd081c96e32b86d8a665f828d444f6ef5cb1e53aa12692fc158f1fc7c7d946e25bb4b33d9838e119dc71992e4c34687199c4f4992f2e42f5564be2c7b31fce20f89af8cba32209889ed829913d46710f71f6d277cdb04b65f7ab6fb83675ba33bfb1e51efbdcbfd50fed67106841b890793627539b97768cea8cd2d1af5045451fd2c4ba3306ba64d9abea3a2ebf0bf49023ecf423921e8a8f9ec01abb82b660b835868cfd9eb8b05bead84d5f2b9ec3e7d8971e92fedffd0866776b89cd937a9dac582389adda8b90e8c0beeae8a8a3f7aa5f4afde7b28f8e649928a1acfff)
(pk 9 37 0xdba301abe672be36c911108a6063fabe051f79d594a0d73c7f09aac4582df7e99bfe25836cec709b88c7a333950e70705e670349ac17b87d529c5f664d5c712968fc80e110fbdfb6dc7b259040ee96fd616dfb2cae0df7d82c97b88222711599d9351dc8a30321d8efd5f47a52bec555f104aef71fc1a6fdc9ef094a7db04ce6d9de8856212587babd227d2bbcb70a934a56db38a5a3c251b8b3a1162120713c04ceedab09a4383a0dd5f575e72fc86ef006ad96a6b74c5eaf677a5a6e51a9a949f614db638f5bab72adb6f64b76bcd4d06e5fe919e9e7c4147c7f03e2d5e6aec1bb414a30939d9dff3260ae206b93cdb607a0f86d7df17eb7e2094c04eef6ff06e1336d5c6dbddca9a15f6ccda3349bf7b222584f23849b9476e27a0df11eb1e690d3f829bed0b1ee3be6d87f246747a2b1b71e23b6dd14d6436df0acab223d5ca9ec9a9aaf9d4f71fd2a2956af9460fe6690efb6f37790bdd859ca3710b5ff0f67713375be7f3cc3ec79086c279354ff28ca50d49a559dd2d84091eab5d282d4f6490c189645de39e03e5bbcb26d7ed8a2b52863fc2963d7daddb500ddfd2c2a5cfe25bf6e4c7a251f72a0aadee5fe1e81f96699))))))
(br 103
(br 129
(br 95
(pk 5 22 0x69abd9a6b19beaaeef9d413ffa5171dcd33f9f667512b9a61aa5469b5c60331)
(br 151
(pk 8 32 0x83ff697c4edfa423fffabdb6f17a18862605533fc64dfd737c229fe42c9b5dbbca61d57cff2d44285a2e1a671537d99df56f23f74a6e8e76742fd757d243bc99fe26221def90c0acde6a472124ec14bf41bbc46ed5590fd4b9593eda66954d11bed3f219fd6a4237490a8476a1958b534f267a973a5cd2bcaf8f344ca08bca642f49658f56c46bfbb456f49aa289e673b15c970e6a1150eea596bfb5d72279fc34d7e99c9fe497951558b52cb08c859c2fb66944cd6f9f6af84d4a42597f89)
(br 135
(pk 4 11 0x2bd9b141b8c354a22a2208bc7745cfb)
(br 157
(br 158
(pk 7 26 0xe6dc1a21fd80a1a1140d6607f5d2bbb4f090e55861b397b0bc4cd3b9ce6bbb2948b2639a56122795c62dd28ac215f5bad7a513ce6a3c41fabcbfbdae72955c35dd97fae889dedf298a75e32f53b01634c51ba9a03658796470fa172e7282c9b18f63797e2780c425301295ccda20e163d87e528c90c1733579411cbd55dcb126abdc8f5023932f9ddedf00b339acb0da4d5c8ac06cd)
(pk 9 28 0xecd306d8892d379ad736aacf35d511b4bc639314af796bc3c88b124e3c76f56681ad331517ab268e89e672b9aecd0a0c7f4858de9e22799d930c80b9717d7dfcda8cd0a19558bc54e6c572e8bf786d4158d7b2d6c3341a02f24342397ab4cccac69d2819faf382673af98cd62f13c31e9910d366f669db847e2432172e534bfbc33632189ecb61209a60423e4a69585eda213d9b5ae62765b97fd718c6dfee5c5eef13ce465178ac4573adcda7531e989ed7658ec27ea3def8074d825b97abe3b117b06822175298c722ecd6afd1414fd5aedf216f6f38b621e2f7bbf94b3c479fd6bb81a2f4330dce3dbc8981688aca39627d78279335c27abe959c2b125295f7f57cdad715ab8e67ae9bc9ebae2a421ce366bfecf5223e3eac2c23b5c922aad86d059cd1c9aef22a84b7c99ea76036eef9be1b2b1a7fef22a65d70dadc56a6cdd219d9b7de41a02d351b9))
(br 163
(pk 9 30 0x43611cbd5e724a94ccdf03733d385672e841455fe2333d294ece0d96571179194c74345c5e5975f26baf3ca75ba3afaacbbbb32e4c5dcf26f249cd3cf9cf276e52239328c814ec22062480de4ac93446fb6694a1269da642d5d52d78bc44afa269bedec59698355fb905e1afd05942da8e7b350d7f79c5e2cdc223bf5eab15d9876ce395152806d15eaae90ffcc9ef92441117b2bccdbef551441115133b18e638fde76689ef319a4406cd5dc27d58bd82a28e5441be46fbd848fe40d6379e9c37d09d848f4af2ab179647266567ea788ccb7434e6b73c4129d8dea6694df23dbceaf8ac4fc23d7f78c7aa9c4e89ea4316abeb756e0a660600ebe3ed8af31cedd41a6e5621e17904f8c621700edcc657ded5ef396e5f4ba67fb7de76995d454a63068eca854c8a379ccbf55a88e457e9f4ee7480b795afd3771b2ab67328a54f39ea937d60ade941fb1c43b1c84edbe5f55d661dd79bb967f8c889fea7574ae97882eec429239e13ff2de731e95eccb7eb18cee46642ae1099ff9bed3e379c69bfd075e54af393ec6614d3625ba480d9a7f)
(pk 9 25 0xfc614221f26588c0d0c4232cd338061a57f9842cd536e8cfeac70e40a1a94b74ae06d2bd58f3199c47f4235605b2a0294a84ec263957bcd5679aeb266333d1463441c8ec32cd5f5373ec14bc026a950c6b48de23ff1517882577a99b4e7f9fd06aebcca6c7b2663697a82da9a84858f3febf591ca7afaad4a2220a8bd80624514861a2f34d34424105e06bdcf0370bb4a53d55fa4775158c2ff388de941d46b494a84a582c7fd294b56635f94a863169537fd07e56f2a22bdd47f07f05af213ed6eedff7cd2beac3fbd44c0b5f0b35f0639b459a05b3cecd512ad1a5e442bcfe72468822fa53112ec72a32685f17982bce3b90e0253611da75a56390a0d0ccd34d1030de3b473adc445e736974b1ccd30b21af21c03832950c02d81882b71165a5f51dcc757d128e13189d319aa22a12df158fe19b9))))))
(br 157
(br 154
(pk 9 37 0x1302ef38e46f16a63675a278f7cf512b8921a193382633ded930c98d4a30bd8de0b8a98f0733ad0699d473b01f33d544cec1f33c490b2b19ac799e4309af863a9ab6735286d65cda8b87d5ecc92cb7bad46b26ed0f796761cd14532f0b7fd8cc7c72c2d5ef612df0d8bcd60fa984ddac9868c9a347cac2b59aabdb5d9376a163355c1fa2671513f49fa36d69acaf2f05f5eea7341f110b98b4d3499958cd5b9d4a864c6a227e98338919bafa4da630699e0aa78bc8587b7be35e5750c245aa947cf354f1bcc6678bc15ed44080153698957c0d7215d66ed64c5eda2754c092a1f4221c151d0f048110b34ad87d7b0f6c45405de1955bf8d255da533f4362e012ab6b148802f645cbcae434746dad884abb4ed535fc53678cc5309e7b0588c492443b56d50359cab73ae39e2b5357476022a098fbbccd2ba8bf4cf55dd0ecbe90b69ec5e66b9ed81fd237a9eed77828f75476e9023b5c80f8c55ad1b426ad612af1e741f59c66ada5196bf81a164ba53227ec68b536f48e3ad7b2b4e689e6b1c80ccf4cf8b2e8892d70fb3ca3a9a4351b922e6d092fbd)
(pk 8 33 0x8d51bd3321dbe09cebd50f0d81abfbce208adb782a3a9aaf9d433bd0d95d1a4fb95294a0645cec3b368e7ff04c8bc9fe5c9a75d9d6e8fedf66cd1b6241a43e89d4ae67838bd66a3bce28dea6e6d51c6f2ba4b7de69e15c0966e2db16add35a347645c3545a5e6e4cf7f84c44ff53212a00ece24857f6ea8ec15355e0d7929bfd4a13018367622a36e7faf40663294ecd2675299a240ea699ea39633a3312f3de978661a4351c5eafa9a20b9ef381d9307fd4cd38bce98677a69f521dfeaf90abc45e476a50184f8c322bfaeff52876e2ceb74127f0183389d76e88bfc4f0ceda9ebfb7da6055a7b))
(br 161
(br 113
(pk 8 32 0x568ae4356ebd7e93fdc47f1595ea6ecad9e221fae10c8cc86fb31d1946668fb6c4f37ff415b359c3cecc6687a47d82e25c5dedccf46d287dafd842d946ada2829d55f82d8c7e67910a543a3154ba67888287d88cd55cf31a94417eabedb6584dec33c2a6b9e714682dabe2798d4a670218f460aa7b7cf7a43433573199c9d7ab7556e4ff52864444f5557d0f3ecaa415cd380bd69f6db33834cf55071ecbc218d08abe0715d8dec51d750751baa95e3e178a4cccf14ec42837779dc03bec858ee420a2f3103)
(br 105
(pk 9 30 0x4d980f5f8dc52c99afdadcda8b80e365604c1c2e222f0cd78cc9e21fe85dc4f45c3436f7cad5cdbc136d06c61c9195f2a8399e21a2799a56016fd368bd8581c461c91d35152844f3c51b6391bd21cdb97e15b34c50737f04f3512b82a94bf5bca46fb319edbd54a5e6d90de95ef2a5432f4cdf60bc2ef3a881c5fb4b190de74c55a2b4d9d1dc34cabd158bd18447c4170b6a221af99afb03bc8355e15ed917dd2bc1a5ee9a0cee79430c81003efd7a0c4556af90e770374dde734261dd8cbf655152bcbd821cadb63f97adb41b189104455d0afc947d417e1a12eedd6f43c77aaf9af53cbf47766867a810c9a5e585865b6a25e34b1bcbcefd39a27b1e2088d85a8b6d89e456ae1fc564311468086585ef954f2bd79a880e9d7ee46695a3f96e2098de407a3a746afb1eaf2a8648733db05778fb427b2942d84ff863728d011dd7a1242073ed4a331367)
(br 93
(pk 9 30 0x1a630ef98fa6fb2b95ecd0f35f6045733131f796578697a061081b6d451ad767551841bbe06d513cce6d8c7872602558d07f0da233668861c8352689ec29e3f34cccd1598ca38a2283d31563fe990c2b66dbf5b92a884cd4cbd56b085109ef4c21f9ac53dae4c542eac5ee4d8eb71555a95fad3949fa65b3032f40bb68669aac89b68d211501f68dfd763d45153e6f987d1ac737eac46bd5cb74cea2a58315683210514f1fbe42cb91b529ec45a65e7719a6730d69a6cd5154757b145d99de77698c3669d6d50534f310a5e8aa13f5995a263dc8ad37b0cf8f1db0fbc78d2877af94afd335841adb2a8cd660dcee6df694408cd671b0ccd4c56e4330bf10ef5f79bcd0a95a263b82e8bb334f68d29fdb5614deccd14eb7fcbd3b5e6ff33e3c43e06331c68c63ca6d93d1aa265c23d8698f4f658477215336ac3bb4c4c7cd14be282cfbf31a677032f15e42669dcab5aa219ed88222aa66872c6ada30eedb0328c77bd36c06ce015117b9e2b60b6caedfb9c9e93b57266abeaf38b6d8f45d376b88d9602676e8eecf)
(pk 8 25 0x2b5ec862271a30346c1b2b31e9e0106e2bcddeafd227bc95c64d5af3df0bc4b90c505ed5afb674aeee8561a05f5cad1f555e76c57fd0d3cf698fbad0ca8a2b83d1b5d2689efd669a66119bfef3ad30810f95f9d39f06fd3ce954f08207578fbd31129b06ef7b18c2b41b3a222eeb9d5e0ba970e3cd202219598c438ed341bf4f60babc4c1af26557b70447269c202cd7ea8a071c5f664cad4ace5799de5ba6352834579619c3ac7bb505aac33486a6576a9bedbc988cadd3769514c4d57cd2aa21d352bd8f6f352b1eaa291beaaf8d187bdf435299c2814874f39717f780e62a56964c1d21828f9be31532160e90c0e44ee519f6c2cb5b85755a77a0e25e5fd1aac4f53dfa21d557da6f315d5f220699ef6e421afdc7ea2be28bab4cd17997e662ff03))))
(pk 8 36 0x650db69419da17db345c3ec79b4f6756941a0b6ba944606825f6de76257efb5cccef7b074ecdf0a9cccf416845db5cc60bf3c0d677985756bd076c68caad23618b32f15fbfc63daae39b64f3b8aa77bdb5ceeca671fd8f5194f0955b5776f52fc36ca0ee1f04caf7a179ccea329e58437ddb85f43e8bb2d9bade37abee793a5fa8ec3de19fb66b65b9ec354eaf529bcdc77229e8b0fbcd6e750d63c7f104fb335e5455444f6f552e986609d5579a6bba35cbb8c0e0a42b763c7f027a72c3ef39db9e69f277bd9dfb6df69ff8fb04d9c0c5ced896dbc0413067a7fc367aaab3a1d3d41cea32b4ffef99e2dfffb68d0f33afb63808bfa780c5eb971))))
(br 100
(br 117
(br 129
(br 151
(pk 8 28 0x9bb082dfaa0de56ed71774741a5717623950f0daac542966e4642b7ef1bc723fc5e1d3d50624f5b2e1b558a884172a3a20b05a3a8c41117b7acba942663bd5937cd39a0706b08900a6a46e5e3bae06c284c4565d1a2aab52b28835d77846b70dcdc0a9bb2adc5d81c4426a6924dddeccefbf9df5b3dcc221d0bdd6e3799eef55b0b1b0fac139aca0d830d70c411abf68ebbc479695ea52a4956ea5760bb12efd8d41da57a8e4eaab4a59d5ca2c7a73802841d3bbf72495bca75177a617e1d830388bec7ae9bfdddbc99e6719efe24c1ab6ef337ba6eb23bb61609bb8d40a65dedb074eab920cf40e55b2882e7a8e6ee993a8d5de071ee9a52fd06bcaa592b72d)
(br 116
(pk 8 25 0x156ef6236cc97f3cd56d568b29ff8aec72d6f275fb3bc6cabed119bb0603b9428c494dfd6423e782d331cb0b39a2aafb6afd6250582a56ebfcde4c9fadadd2c98fa8834cd288b7e4adb3c3c153205a78e58ef88bea5baad88ddafd8ab24ab29a3485922de2303bb7fc996d418de1b2ceb8abef3a88c428d7ec5565ae8b1b429dfdac917b1c6d7bbb506fd88c0eef10e396664ee358b236a7abe8317bbc625a0d52bfd32cf19695ea1097bd75c0b4b8670b062a2376049781c7bcf7aa61b2888b6aca51bdddae7558b46ca521f21190ee87763ac88d0addef0fa41b11dbebfe52bbc148436ca6bff8375d32a9bc90f7a86dde8d29a619cd4a498e0faab0cc2d4ba655be7afe6511ccfa50b59855adece8eefb)
(br 186
(pk 8 30 0x3b776bccad301d5e3d2f4926e4dc483bea328757f6d0052482056e9dcaf2d3305eaf4933afe9bac9f62172e6b33092ec62cabfb14cc3499ad9325906b5dfe0b1652910b4fb056e9659e36a49976de1e2d51d1a8816c98297ec772e2b7a8a39dda237f87b52e42ffddca27565ee732dfc236719c0a92ff76fa9561b63b975fc06667719acb8376382bfc5da6edd76ac80e97622caff56df64dcf63b964559e295c62f06ef2ed06a12def)
(pk 8 29 0x4c8f5e5451c8cbdfea0dac846770cecba3bb8c1abff797f6e79d719667b592022f6389b9eb5c54faab6420d0502f195dc179908e505ae4951b11efc996fe6b937cacc5b8f44732ed051a84e9ae72824defe5777b32eb83d9aaadae43bcd0459d91c417b781fc887c951b16380fb8f6e308ee5d92021b514e30394dfb1bdaf327715b0a35b7e05c82a37e9de0e7359357d88dec724d28842474959af0a9f564c5e4977ba8358e5a183ead763162fc8b2657fee2d54f3bf2631532dc2817333799724b222cb35f7f2beb64933bb7fca794cb2948345b7b81625d1d2babe2c8d8aa6eff46828e79ec2aa664ce18fb913ca4b682dc139a3d73c4266a79882e11ce09a771552a8a5fbfc92ef7d84dc5ec90553d5b4594dcbbb5ff5ed7369245aea5915bcce394c9f6cf))))
(br 119
(br 153
(pk 7 24 0x2361ec7299b24462ffbd3279492a9ce6dee8d6b7751bccf769b7ea557d8e2efd32a6be3b8c60c3edc4cf8b3292eb8a9c2977a2dda8357caafb5bfb866e2c777ac81a54b5bc9e76dfa8b6d)
(br 157
(pk 8 27 0x17d6fd834f3361633f0bdabeed02d2e43fca3a33d3a33afe0df91ebdd4bb095ea9571a18e5a6892aa5494a1e1b6ee28bf85fd90f9ba64cac2dd62a1eb74dfd4df805d724b3b0f5fc675daabe8e69fc674b8d78230b3c73de34f25e30df6dc7eedd87d4f7993d40b8862aa7f275374cf787f18eb8ccaa65fb4dd6e3e793f6fe1b33add85b443d6e7f33d3048e26f8b1c5e9b86da6666d82eaa6d609cd3d78c7cd73d9891c261a69f9cf52f1260d2e60d347133df827473ce24d535bd2fe552beba9adaa3a558d1eebe9976b1436fdb756e77)
(pk 9 29 0x7abdeab4c296bb04e22919460e854c817d40ee29b8ccfe0da65ec1b2d4388da64295f9e71f2a9b6cda6d73bfd69cca3306e7139a07ef6db5c3e99833e2f5122fdea6a359c477d7d9c594cab679828b15cc4773ed6e55c5a6fde55a32afed1a7ec29b40a62aa2ee5717b6a1f4dcda8b6783bedc1836a7da0974b2e2876ebf4a3f57babee345a0c24f6d865353bb5885ecf4dcda4c94eeee9ba0c1b8eee355af46a662a64ac94b9fc258a53550a1f63df4ab7a8118a3eefe2ff2bbd3757d7d33dba831dd8bf4a6389fcfd7b0fe0711ebb1cdaab5e8147e9e7a85e574cb7e17b9aa5c5584fe330dc83ef628fb3d26434358d118e4532acfdeb8f614bcc7fd514090d6635d98fa52e3bc1982366bfaed8cc2bdf5439e254f6daba0d0aa7519461377834d712df96f8412a63bb30ef54e682763f79c1b3551ef41799edaaa6fe441dbbca345401ae8a88cca25c450bc4d0bcb53d4d4cf553f61b6501559d428258e022317c6a675c1ee1532aa1eb73317a8fa60365533ae9bacbbc0ebec2f38fd46ccce33aebd4e6b17149)))
(br 154
(pk 9 29 0x8befbd41a9ae79ed32db7b916da012f282119085112ad48fbb72675c679bc67d7998e7998579c44d7134c9ed54eadd00dea48cc79f6db57ed6e993ad490a0d7a8b3daaa8aef1f03a01a48a90a2309a35857f36a0dae6b2fa4901a104b81d2887bc1b677a7b81f94aa6addded8da36a9bf6832ac7dae352cb6abf868bd66fd035087ce7d29ee722f5b57f616b965fb7b95d1a2ee1b0f8b497359de5724833db06640d62bbc857d359f6a9ed1298311ee86be79cfa3bbd5251eff545e1a15ae2abfb25da6b1650fb82284772e0761e9e235a8f54e7ed8923e2aa15bee8b223c7895206b6cc95c837b8b43eb7609412bf7a96bc530cd25b6da83018bc75d31cadd7a7dbbc88b21f051103685ddbee2f1c035523e80c5a8345dfca9c2c402e7998cc6a6d0579c875535a2eb1d788c1a6869f645b00ff124a9c3ecc955adfb652f840b7a6248d8937a8ba3)
(br 159
(pk 8 20 0xf536abfa10fb5c21879eba6ff0fa6f94f536d498885959c397af92a774ed7fd53d4ed217cd068f68dba39ba6aef46fd5fc1a22dfb5886a9871c43e55269e9fae5a68c5bbb8166bc3cc7c90ffba3a9da72ca46519c4a60562af924827abb402171f672bf834971c4bf8531a905df2994359c621fe8e33d4d5c1ce8ce3dccf83947fef18e379ea855e716c336cbb2a5940867ca0d0b98ea938dc30e5cff238e999defc12ba0cb452f84cbe4458b71f4d52615febdba65021c8b76cf50e23eed987c9275c35edaa6a8860caa7f66815dea93bf6c7f7b0c1a938bfd6e635a8dea3779f68300d2e65671efe69deaecef0a6ba5)
(br 157
(pk 0 0 0x0)
(br 98
(pk 0 0 0x0)
(br 164
(br 99
(pk 8 27 0x34c5daad246690599e970e88163621d32fc230a108754dfb189081d5ad32a00e9726248bbf770921d31f81be7b58490187652125099f761a8f40b7daa20b2ec0892db1085b5fd57ee19924d643976f7cae28b1083706c2c05823795d8471ce00d0e98d79415fb19dfc434a7b36a9cfe01b627a077141afaad7a80d16035b19ff8490a39211ebfc875fd84c55b5535f69eeab21551f)
(br 79
(pk 8 23 0x14fd30e80a48f57f0a2ac2eec5d839c6d4f609ac7ab75fc13a634e9e698db6a0ddfc53c1cafe094ce7334d62482e6624136ac7ae229d6d0a955f614282ddafd8bd42ea10e2fb91db72bb165ac7a948de5a0b43aadb7e6734f057f35b095db4d33e20666b6a571f34c2af71046a533a82dfc53a5768de6d0fd50eb84721f1ace3a60b62a67162491198254dd30fa94fe3265a1d7095c0971c51e9a63629c1633de9ad0adc756d3bc7c6d3788845bbd1e8895d25b79d34cef35090b5b6f66681d71309fc42d651cf42138d288708f55b1b252b2369183)
(pk 8 31 0xa5419c51d5155a9d40b1a2aad97eaee2ecd624d5afe09802ebe0e1335be34aab4183a3f9ce1cb31eb7ee20ce738477145941514bf67b0893da18a9395d5090642b218a82ce70fa6b3354e12844136bb4b3a601ff193bfb101598f9ec0c70dfd9582e2e30c9abb4a84b23ddb458a7b051d1ea16156ccf248823576add2935812bb00e744f142949ed453383315954ba66299db43e01ff2d06a5e1ab35142edaf6180169b15865861f469b89eefa66ad42016d1a659711e8070a48147cc4bfbabfee722e8d6a79ade1f47b7f7a86ba552f946a66a53de73c832769e67674ea350a542e2830fbdd457a99888e3c0b6d5dedb62de51accae2678d58a6b7ae741d34f66685c22d8d8499a6b782e734459d11a522fee21384a539dc63d60d5)))
(pk 7 26 0x17d0dfaa8eda988366a14af407437afee9217bf6c52fc9d151aba8e3371d509fe31498d19c16248a91b743dbfa3a24a99eb5b2e1996f55e62334fe099b87a6a755fd5b150a558294dec0a43da6555b68cc0b7af71f1882b58418b))))))))
(br 157
(br 158
(pk 6 18 0x871384dd66b9c62bedfce3d760bc6626d6ba6f0596f30cc3ea3330a1c1cd2d7a5cc31af6611919e0a666b1ab8ea8ab2602d3)
(br 116
(pk 8 24 0x2f15d87d7ac10395c56e4a6ff111cf5317b48b7b9764ccf0518ff8aa3c248fa043b818637f1dc36e4151d51df164c55fe1f6386484d6ed555e80e64a514dd70b82fe791ec99acadb1306e57a034c9cf2d03408d774dbf9dcaeda5fc221ace73e3708f3db1d7b7f35c5059924ce5776a97b90100dce2495778d9ae878da77c51ef05e4665aa69e59a6b3181bbf2ab39af7aaf86754f609622d13304bee54b85a04ae22a5019aec79911a43ded89e6e41bef7f97f39a1411e6466c643c2e058dc11ee70f74f16a3d83ae763828084e09ae8de973fdae0d608bc45e424159c0a496d47e52640e3da65728d4794be29959c0665a5f5)
(br 151
(pk 2 1 0x103)
(br 94
(pk 2 1 0x87f52d)
(br 89
(pk 4 12 0x1fbd336a8aab336b8bf1f28e928d09afe1b)
(br 119
(pk 7 21 0x31663e3878c7a0d662471a99ebf81b54cbae718a5473d4bc6d99bd4dc2d7c8770a54f4c9c7ee69aa1dd240dc14dc0ef92f70d7c17926f54dc2cf206d7ccd1e1988162d54572fa58e8d7790e5f91e12aa5a07)
(pk 9 29 0x3d9956e5bb7473f04efc20af6a5cbe315db6845d42ff89c7930bcdaaf63abf7a0dd037952f1b1f2ceaaf87d73daed5e1305d0e2ddec34c73d8395ea531eb66e69d72be63d7e995ad63ddce5b84b2cae8cf1c178c6bbdd5048680b78edd06838ae53220fe9bb4661ce877b849b4446af39cfad298f55eccb78795f197b0344ccb0764d24c7332f17acfbc7b6205a9b5542eecb0e88861deb3038bd456b9884dda063d9a4db9732638f6691f4cb3ada3686d8f7a36f68bdde625a314ca1665831adf4bbcc57a3d7b150cb4d981c675e99753b994660ee5a06f892425daffd222d73a8ab34532c8e6a3bdae0b5e616ea8a5fc22f8ab7e4c66b7b5c205e1f713c41d95bfe795e09dce57d770d026297c83835ae2058b57cdf742cf5490d4280d88b72fbba31e0817d4635fd476ea8b5d6b91aa6c422e68267a6539c33f5ff17932da069aec52401d2addfe8780dc85cdc7bba6501abbef06d377b9321bbe9d4bea165762d2990bfcda49f3a41336feec485a958e196b80c927728a6d6b8355d6c30c8bd8e0ca482b0b3dec22d657c459a128f)))))))
(br 129
(br 151
(pk 5 26 0x66f56939a356fcaec0e2a5f8484d92b945abbae705ccece8cfca1e9924e506d33ae59)
(br 119
(pk 5 20 0x1341b0d7fbc1a6b6396455dac93a9b407db1ddae992499e8b)
(pk 9 36 0x38bc0726ecb5f0cb6de0a20ffcffd20a4180ffe9bbd50f4f10285cf20bd38eec47a7f8e3d306d86bfd7c0a07a7b3106d394e68659342c715fff7d86a107eb96d8616f84354bc75f63bc956ca447ad7cde06216e97f785f16528cc6633e3efd28b21d457960906772fc42c47d838063bb68c7246d64e38c5641a994696841d7d8e069201be556c262d0936bf57f6621169899cda02aee3bd2b24b2494c81bae24844b46219d8d28a56277ef092142d83b9ff4bde6d0732cc8cf25ae5777a94b97f6e86c77a50142176cc721dc1cf53281d8968b3927ab2cc83499d76b030ef4cb5daf17e9975c7a078b240d1b036e965081c24571ca56b9785750f665768333b1fbfc8cf83b605b57db66364d8eaf0c90794032201815195fa76b984d7cb3202b3a2994a8bc24afb9fc600d9838dbef691336d2432f7edfbb347b6795f1981a734171dd93627d86bc60b0e9d562d594c6c2cb18838c6cdaf8655b768af79b4c94385b164581d45c7518481e8e7d5cf4690e6307ac1591ccd65f51cb26e798c87ef65a2ebe1976bfc540e12c76b0f4bcaf807dec7091551a48cc899eafd3)))
(br 153
(br 119
(pk 6 19 0x5501cee6d52f576d6e55bd2df08ef7be335866d6247b8b3bfd4678e53c68cd7ba662097101)
(br 116
(pk 5 24 0x3e235042e2ef35bee97288bf40c559d06dade1309068ee1dee74a5cf6ebcb041755)
(br 105
(pk 3 6 0x1f7a6bd0684cce99)
(br 92
(pk 5 18 0x36078e69ca8d7ba2d5e6b388aa8a0709317f82eaa67)
(br 151
(pk 6 27 0x2f1a602669ad295e2fda8a39d6e2ac7ab650d95a66418134e581a9762905d2abe63d3514011e81a1c327c41cd665c5b7ea395ccd4269ac80e2ad354661760beccace12ff)
(pk 9 41 0x1a4157a6c2f483771bd40c44238de4381d9d5ff2c4a4422f07fbd974c23b3a3adfc0c7b8ec12160f622357984d93a5e703b317842f694b75de438084c44b2c943c0f8e0dd4d0ca8a77091de075466172fcce0d31778b94bc7a3b877e5d4b8dec990ee37e9c73c5f642dbac2c9278ac9a59c3ef2c882653cbc08ab7dbf687add9d6eb4fd49237ecde73d8f818857e77d52ad1417bd1515617e590b79afe63a1d352ece99603719dcc7591f6c40e33439c74531c377a84448cea996172feb41948ee97d924c5e6855b46e210dd92595b98e702d2903e521e9489a8dca6c979adc926d312c9c63f563783e04d53d9bb5ded76fb9e21081670e76751bbf609b0f0390b1bd6ec934cbfd469ef69912af745c3017dafc33fadf40c24560cd22ade7d30fa08e9b0b2cb7e1f0fa635bafec2a2b281f1d4bb0485bec24e3aa0b97e2a6766884f75e69c680966e330bdbecb22c9770faa9a45266955a653b1f95cc7b70133fb80bc028749b43f94c5fa670318e06262237a8aaf06e5fa35eeab32067a40c1733bed5aaf468aa67fc5573d7af20ba65ff5a1b656b))))))
(br 101
(pk 1 0 0xd3)
(br 107
(pk 7 25 0x1e74643aa9ecab1ec5bd5d1f990e37f46d70a351ecee0dca2f9c43543fe38f75f41d2ae752e62ceb4c6a0f9dc5daabcdfea28ffde5754b4e5740b31a636dabf687a9ef2ef21713e2a72982db7ea53d84d977a67495fc633201c9)
(pk 9 45 0x26e837eb266d55f5090687d4fd357456e5e5aebf972461952909a6fba7358fbff126dcdbaf14fb67773c0b8ea68090af3b48aabba77a2aef6b45769c8808ef5ea95fe7dab526be156f5b962a699aaf1163ab4041c1186b8a2cbdc27787751b2584c56e7da4bd8adbdcb3cafed30fdb48ae3bcc3e090a7714b9cf9405210f8a86cae77ce82b91edeebbc1084ba8dcba8a1b5f87c54ef542b4b8bcc4ea5775651b2c3c2faf8c72c7f3759db70556e1355b783615561fa353d5fd71bf56ac7e7752d78c2a5a37114bbee0c4df9e6de541954a947e70c81cfb56adc2e04a9563fdbbd0a0e5a707f41bdb6d9a5e87ad736b26247069dcaedf98cfb5b8fea5c540d6261a6996beef659860ce37218f942eafb7e0937b2d4d09adfc8223521d4e7c46a43b9e0b9fc1b46a787c221f4487f2ecddc4bae4f2c7af80ea7d3506af10de8459aa565e99e457298a9dda67c6dc6a43decc50642076588abc7f38ab7252476898fb353340b6de0a6ad0fe84ea2b46afb6ca3d29202aa717bbcbbd7fff66035259c6b6d8bd72668640eafbbcf66799)))))))
(br 129
(br 99
(pk 7 34 0x2bf31fdcf79d8e1921c6bbee20d3b6e40edfa94433e5fbdd6ecb2b8c607116fc722b297674411cb7e7d06cb7da2e9b86b66835bf6915add9657575173effcce3ddc564776136b4c067b31)
(br 151
(pk 0 0 0x0)
(br 105
(pk 8 29 0xe23068822f0750f5bbb5fe192fc840e5bbdef80d3fc9a06e50a9581a7745c6971f8d4ffc78882328385b09aade62b0c8bbaf768bc06bda103a54aedcf92971dc56ae15b38d23fbd8183d054afdbd6eeec8b60dc9bc5de4344605f29f6ed558eeae84ccd104c7a62be0a13105da3d7f86d7f1181c8605099ca6e5f589ef4d944f2ba9733abe94f23163074b9ebc326b105561318cfef33cd080dee79883da57ac854872b8d429f60dd281a7905c545d838c6bc326b1d44c7bab2979715bb5e6425f42ff9a5da2379c14bd1718856195fa44f1376afae41a0a575294afb1fc0dd4a238343dbb976fbd16c9)
(br 135
(pk 5 12 0xe3ffd222137cba7ddae8b53c0672fbe3bb24fb)
(br 153
(pk 8 29 0x34d84d643b7f16fb6d89e55abb74d3de2a22cbae80f8e9f3184d5e61677b8c5641a45ef8073d2cf938cd4312121b1ec7ae8d4457e577ce69d48bcf2796fa376252a157c462ad0f1611f30c7739dcadb69cb90acbf4592f328bd8e077ef78b3ee69f502ecafb03d64a9e23a54d3a86bea5fd7a9443e6312d45e1798e541996a521e2c37acbdcd279acb695eca05e95e642c770397fde0d4442e5fa2c858092281c48b84c472fbd305e353cf17be17f7b6dee55afcda1af6211b6634afb6eadd5b1dcb21dd5c1af3aa54c615bbcecac743c0cd3527503bf63babe7dbdd5e597a98ccedb669b6628bb9)
(br 95
(pk 0 0 0x0)
(br 120
(pk 6 30 0x37eaf8fe05ebc86b73edf35cbbfc15c7e2ecaf3e578cab51a8bd8e4fd7dfbc679cb20c8857c77515d1abf67db2f4b1f0887cc3bdcb1e673197fdb)
(br 111
(br 164
(pk 5 18 0x32aad291aa1e1b5fd9d418eec262dabce5281888f53eff)
(br 163
(br 90
(pk 6 20 0x57d96c29e21379c6a377dbc72fd1bd9bb0dd2c70181ca69a6be2086c075d43c3fdfc0b8f6bcaf2301c88f385d9464728220a788d407d5fde35ec75ffc8eedb)
(pk 9 28 0x15fe40aca5fdd4cadfef8822249a3d8785242c591e8abeb8d7e0d6bc6f4835a93f9a6c6ab2bcbef955b747703ab72e814d23687b747763a6e85e6034fe57b8c45563d49ac3a4bcb70366e8bbcd9606b1a4d01bd4450ffd0477d8e1b39bd47f03bf57fdb00dd2f285b63b81d65e0cca3aa169f0395e41116da6e87afe3bbcc8c0a08d7dd32e8eeab10ed2175c657d7df3479b4d29b177a9a4af02eafc3aad8ee05dbe9a9e4b7834dd97dcf229abf02ed79ed6a419e834a0b8de76e9ba1721ab75e5782c3dea03c9a5781e5d4f126e411e693a440d7bb4efaab75075af0378379a57cbf81c174f2f35dd93b5e6a26e0d21af7ad6a57cb52be5d1048160d434fe6292ee9b189bd78880d5687bd517fd0bf3184ee72e7f222e0b829ed757f53463b97e94162dedb10fe3baf1694f131aac3517d78461e2ae6edf11a81608a57c3d7e02d85fd4bfb08eedf7aa1eab01fe8357e82ef345e42a6aade63bb4ed93f8f4f15e8b97fdb7b917ab6580dba57e9b134e9afd79a6e2f59348bfbf85fd7bddba071055f49a6913485eadb55afa7ab765ff))
(pk 8 22 0x17f31b7dae11dbf3fb09b75e3d05c770af2c7aac43a4441af70c9af55a9a695f945f753f140702eafcdb5b2ac148263c3df7416ab531ffa416be1e9ee530d3b8af0a4dd4dd457a997d53c7736854232fcc6e06b0bfc36576ceb7daebf98d5e11cfe18ceea6b16dfe531fc3bfe9b436ca7ef3de41aa5db621085628ee225e0448402c2e07d3108c5d3feb73682d78150e5bb490d5ae736f7d96d7f5)))
(pk 7 21 0x2b64354b5c7f4188b60d2bb1c7f3d116fd8596029fd8a9b9bbb63b88feb6c0e9bb9779cdba921ef18ebab52b56d36c67533b7ab56e89ecbf518ba814efd3ffa563c030995c9f2095e461fcf4572263b3b4f18a5a681a89cf81de7ef36b6c57e46dbcb2b4bdd45aebb454bff307723722f)))))))))
(br 154
(br 157
(br 176
(pk 8 25 0xd1d87d32ebd6eb238bc44ae2b06c54aea7a7530c7b4222e5dc225652edb2caf54ab5d15d9d72ed1240bed847f4ab5e6776876361ded40a067cab36e9e67648f7a7d562338bef4aa2a9fe336eb65282b4bb46f56c44ae2f56818adaa0de480c85c60dd5a7db656b97a794f7b06eb62f7680ae4b4032fa676a9cbb3b6c034a6d853b6fca5bd5cb4cd745c1a80b9fa75e208976da6198f4abd7b19d63d2939b7e8608a25dee69a5252565b9cd1baac24dffbe982b6c0657ad1f)
(br 162
(pk 8 34 0x15672ea28f66a2a11c0596123bb5706abd4531dec6c2d06d97cbadd450e802555fe32bd4c4fd22b6bc93ae374a6da8e7648a96fafa4c45bd1b8f97d24d6fc4769823b176837c6a058de27a1e1909159101fafd28ddbac929924362aab09b1daec257822f672f5e0e9c0b1f0915bd4d04e9b0e9ad0cdd2c22b49a8baa7b24923d1512e1b63e582f1db2ca613a405e7578ac34136bf6e3c97565c32e343dcb92476c976ab60ea9e021f150a2b67b2743e1277721598ac67c4318bdb1d0ddec956c260ebe2a7a9b5a2d55ae4040a569f1ed24543e3d7695fcf2be1e07e7607e395345dccdc513c1a73d5c7b33697db028f7b6fd6118910895818ab0f7157f13d4d6776d931515b0b25c6b74f8d43603bd)
(br 178
(pk 8 26 0x5518ef6a663c17f7dc7d2436bb67484c7a98860e21a166933ba8f81a3db1a78752abda18eebc638f94d5e62bffb95a3cd6c34371cf8bc5ec088787f6ee4aa56a9f68a89d1b67216ce98c85177c4115d6f153aabc4ddbdd6e1317a7d4f718c6f77a09dbfa1eab62b256ec4a639ca7e399d7ae303a76ed150f80850f7ee3ddb93a3dd5b24abaa7bd6bb484668346c1cfb73e56abc1b4f00c0aab3a8e70fb390a9f7a0f95491eda40dd6834078e6700fb4dbbd718a91)
(pk 8 29 0x2526dd59ef6e3781df2e25cbbf6ae882db7b3dc26a8f8f61557a40eedc7c0d530cbdc0b5592ea07dbaf6845b909d89849697766709b4d722b649080d0fc5ef19b4f0b71f298bdec1fe5c1f136daab98751f299683bdeebc063bedebe13d2aa361eeadfc032bd4a7ee61b1e633ab6b6eb96eb6c65db8d4158f0daabdaff7a1dbf495397035ed93098bc9d051500eaafe87a9e5b8df183bc34ae2b33e28b455a7a48b81912dd5444e62a42bf8ee7c3de9a532b8f7cb93a2d14c4d7f110de96489216b431578db94d8f59707dd45a4e8bc457f7ec57482b6c375b127b42b634afc85bdccd7b1f08e5684dae99c0d9f0ada7bdebda6ab335a53e11ccec97517ae5da0b6e34f1edd3a8b430d72c97770f2defe1691018dedb29b1))))
(br 135
(pk 0 0 0x0)
(br 153
(br 163
(pk 7 24 0x1ba1aaddf65aad7a06b4dec12f5b6e4e95ab713de6ab6fcf6cb669ccfb08e0c6fc3486060dd295f79dbf01b1c39ad7995a5656d58bd5ef713d5c57c6f15b7e131113d16f30777cbc69ee47545b3e92bcf7ad591c643ad2cb2ce3033d81d72249daf6a954460e8bd0642554a4f7bfb62109a2cf6b91ed667c8355806fb79ab6d31f)
(pk 9 31 0x550d246b54dab3687c0ecbc752abe0d41abc0c4354b9652f1d5996922bc357e7d95f54e36685f5a077b07dbe42c5592ed3ecc6572cabe0422dec291f6f8bb3a94cc5555b3e022867b5563d675921bf745837be55f3127749340c359f27cbb43c63e1ed2c4f76d47c636f5acb4180834ac71b6de93e0fb8da6f59c8645a7ee455ab08848195b3e62369500f499c87b63b07db4e99a6927bad2bf2cd21aa534c7cae6722e7cd2f33ceb4a6adb77dc7dc181b0a60c3ad88d4f1b150fb49d5f6cedd7c4260fbd924c77a6e824f6bd1556d5ed8d2367615d5e9e202267b4598826f109e570331c065634d59522d9a9f2f111ed95a0342c69ad31ded4d334d2765fbb423dbad9f13dc18d35a1b41a99cbab6ab568bb90b35b268b4ff18addbf30edb6b257deefa12adb67be981cdb56adca9562a857a516e4516a80c59ad248bc69ad7688d6e6d528357a572a34cad725d95a6aaf1b164abee135fa698695d4aaf9b6064283338919d9a0aaddc7e36189541b4f9af4cd1aef8aa373e3350c497ba7))
(br 161
(br 122
(pk 7 23 0x14ec6b5b7cdbf3774abe948f4d2c407489a71dec7bb90134b1fb8c46fdec340ec915ef0ad2bf71f0a8490ea875d212147b090143d9d298abcc26a34257cf32b032dcf722cd047480599a34868951e5954158a12b93d965290f909884d46afbf4cd019f5e9ee420af36587a5daf4dac981de77e834564f1027e80cf816ca85745af)
(br 162
(pk 8 28 0x5c1d06a9e06d3bce1379b16c4f1ec87d384de77989ea5cdb010b6c9d795e365141b726929aac9729c4f221ea9f7ea6957fa350fd42a37b111cecd03709b6063372c518ac451badfcc361225cbf658d4cb79d9a69fd61349c84c29572ac57a73f59a0e94d867c7506c63f74aabead3e416864f8754f08d4cab0db5d1ba9e82d5f57967cc3e69b7ad10fae9d8a65744a75f6e9c35c4d2ed6e1ce36f655ed0bb611ef9ecd0fbdb9f15f0d318acae9f25c668eda54ec917b7e127b068e40c573356ffa0dabd9d4f16c311e28dd0f63c57d05d465945d3b75eb428125f85648879ef76f363c59dd558972973b111aa9a03bd)
(br 167
(pk 9 26 0x29b4b258f6754e752453483abf10ee1ab56e9574f03b3e21ab93fda2a15ef00fcaf87c3556df97e47c2a59488d269846199a7b8b806bd89648ec55ddb183edbdd0e7bc714e7947bb5a071fba77bbab570d080611e90ae775e530a646f6ad04913346c152321077cc186bc5aec119d9ce29cfbc36fc2b069bc0d7b0373761d95e37cf2f198612e1b1cf5a0dae55adb29abeaea9e22ae09e0dab36d088cabc255a995e360de28e5eacae6f19ef73ada0d8ed56f77e82e1f53c0da9e3b1eb387e01ae49e01f3c637b0ef08f61a108a69a6db3466b3afdbcd5ca70a4cd64caf5e18e3623575da1d02d3de75a0fcf86ac94f94f2b9d486035f91d7046db658536d4ccd6eb1e1b0383b6965ba8e477b42777de2fcfdca436af852a2b258f7785d558eb5a9b60609221d94dfa53b380db49f6903adb5a53b6c4662f7f98a3a76fc1724dcb6eb97578edcf3da9a64a9b277a1b4ad3edb334ad53769559)
(pk 8 23 0x15d5b970db5cad420df781a3e56853ddbf529b641020a8987c169c0d39e43098e530d9301db15dc88bdcb38adab213d828ce120d3dabc176d4d21d180bb65291779578ef38ea5667036d85559df4f090fb7485b0c5426cb0129b1c5e2b79f6bb63d8436f3d6806cd27d730606d7e48a306afa03b61166bbccfe66485190fe68eb8eae8182b3d1ce02230cc5d18e07faeedcbae42622cedd3d98d5f7a22ef6bd2165f82eb6d05ab52987de6051263a46df7bbb2babfbb3e2f575fb63dcb8c6dc46595e9085efb36b5c15af4c5961282db61d76bf41a2ed30c84ada306e9e56bd87c297abf693b))))
(pk 8 30 0x10f620a18b495aa0d3139b6aa7118c4351743216a541bd857ee15ed10e2c0d69d8ac76c3b672b4cea535bb71c15b17d8df3ad52237fce1d0ae2346e5fbddd6f6e8e4d6ed613ed17a784ccf723ad5adc76c584d55ee45cb7d257a62bcaf1853f6188ea96ef745c360e99ce7a198a442b190dea7ed718270654db7197606f79af73a99ac5cb86e2caf7b01bb67b90d6b8d16238e08c2b83626dc5dc88ba0c75231762b0bbf8aa94fb6c436c72a9d9ec833e5e22b5b667633ed3151ce7318f6bcee5d92beab63e69458f67606555753e6357b7556df45be2e369a9cf77af3)))))
(br 119
(br 153
(pk 7 30 0x5ee5ef6d57f768ac6f06e6d1de432de42d70c3e6b793bf8f490f492ba1f769d86fd242c9d6bb41a9ece92505f7b973997e556d46e6b6156ca6ed349d9520d87f637d8de4ce9f76925fb2fcdbea0f9eedc0de9778b7834aff9674aef1b24554f3abf63d8faa97e36f681cd37a9f6d9be7b521d9a60cf6db29b7df65fc15f76df9b7ca6831d9f6b246ec4caae9f620e5d625971)
(br 157
(pk 8 29 0xf6c21dbf6f62d5ae11f4aa81d94db7aed2f4a90e2b3595cbd02bd90ed33f825cd3bd6bcddfb0d87cfdb752eed43c562a27d743db086b4d8ca69bed773ef441158a89e1250472a5c5ebde16fd1b979a7266913062a9a866b57f48086a9e505daa5d931509f18cb0f8a8de87b7e0b84cfed31059a710ec02d74ec254f3abf6ed4dd94dad73299d3fb5cdb84d6aaaedf84fbd1c9c6173db4d0f9f07c1f3d176ce9cd7f6ba6edf0d89ecb1def6a5daef55513d9666d7c26a7bb4da122a2f38f91175e8cee1127be4da4ad89bf4cd659db38a787c3637a1f8a439b54d46e05c5df9db)
(br 161
(pk 9 27 0xac116de52bb0612e56123395df236a2916d9643ed2fd1c8fecd1e906caae5751be98ab9f0d01ba6db15bca1e9ca6035a643847a743f74aebcb4b2b1e233bf4dfb519b425b754b7d72acae9f1569df15d632aca8e5ae06b390e8797e2fc63db5b6d2674de9b956532b761e5569d71af96be690a65b70561b7a7c4370663cc7e908e94b2bc88ddda1eb7df01a36f3091bd066ee8799a504c7a641bee9f14229f2fd563917631ef83452cb6100d0b9d2aebb48fe43b299a2becd830acafba2f6bbbe05def3b3bcc45e5fe56ea973ab0bf66d6376179dec48aadae3b10748c5960c6963be0da1a5e7f16e472416f2224432fef46bb7e1ea5c36fd77637ed87f6d8df430d21d93104dbf354a682e72f5f9f2f124ddb094faf5f6f63ec2bebb29da6e5918d975487a1cc4c5c955afa61d2316b9530d3dded3117971)
(pk 8 30 0x1567d94b93e3fe99a6c66719caca731ed8378564bf56d4535b496f5620eba2b947b9bbd40eb2df7c8334a8ae950ba43d3a1e02e59a7f2ad5877c2abebdea8ab34d56d76541b93ecd34dee9c87ede22dec547f56bc6156f6aefc454bf10f8c7cf22ad3b347f6dab6c257718997f17fa4aed9d1bd73a1e670f917c71762cb0550666bcec4c6c965b484c3e7602b499cc61f64c02de70cd382c3591c412184cfb41bddc66f9dd3c0bacb7a158f7be2f45d8596e36987c1de61ddbdebaa78482eb17116f7ec15bce396fd867cea0ebf69bbd506b730bec7f0f4bda6df656929b27466d))))
(br 164
(br 153
(pk 9 36 0x71ca843ed3bf2ec4d163929afe8df7c6a127b2cd6871ad221b57c5671d505486b43719abf8aaac0e7bef2b4decb21639dfebd0ef17fe98c56bd2ace4248705e95b0c0e2a52872061f099a4d2f8a10dd68d4ad43164895b163dde8f60e34d6f1807ef61b5ceceb7d08644455c796138fa6023e9ad571c6bd3dbfd16438182e6b216df151ed9a0438ab81c71529ec6f2c86eb4daff5e9d80134f4d28826bc24357ce2010b89e2b5eb7c7a2aa5cc6389dc1996d35f856eb5a71c36af8ac4f1cebd1ecb21f2b5fb29b0e903849c5c602aba669cb41bfcafee1c555562ed4f0d8df5a25c862799a6d78d5f419ed7a71abcfa9c326847a1f3b76adcc5fe53f4bce6d7ed568b31c428315bf5c7f7a8b56de72fcc5feaa064f80f8c13cb784f32c183bf6238aebddc173b0c7a515a7d084ccb56f41b8b7e81da7bf87127a2cda329b57f5527856ab3c5fb7a77d3916dfbce8e20306c4dc7843b124f9a9c7eef32ab34459cab418ac10de90dfef371fae7458d4ae0677aaccd7984ae707f94876749afd13dcf0b7ef9ec1737ccec615aacebdd4eaddb)
(br 135
(pk 0 0 0x0)
(br 161
(pk 8 31 0x579f7c596a7bbc53d21f1579839d969526bbb1520e7ef4a5a68353b5e8279dd284c55cbbcd7d65958679fa73183b83ff7e807561d876e3be7fabe710fbcdee9f1553b344fd39118c1b575f40e62f3df46e11c0abf7b9d54f0f9473e0753e56f3ce0dff4b94a16ca33906fbc3377c2e4f84dfe329ce1862b06ffde68349b4aceab02e44ae906c6a5a77e87a2b13d1bb9e1305dfa39ceed8ca113150d8f6cdba3675bf65bd99601a9a1f7f9d40e5140b81deef46a1321a0e9442e252d18f784658191150ae9d3fa65340a71d205ccb9d191cabdf7f86c7b392b90e3d219133bb65369442712c86c6f6d95c51d35b6a5dee38cf96471d357dde096dbd8accbea1d349155e3897ad)
(pk 8 36 0x3282b7e53098d8b78abe2cb51af1328e20682dcb828e48b636af8b79968d9c26f8876ea2acb7eb9f4ac26697bbe14f2abe2b01b1d5c57e320c7cda51d6a2de68483ff30bd8bd04f3b57454970586f8a8c25094c2bcb36bf61f7999a7b615697bc66dffb7eaaada633856c1d427553dee2f29828dbe252f5aab7ec097c5096414cac264d9dbe0ba9a76d34199dad1846c16fddfb36d4e8dc51628d5acae7b6ae237e8d07b6fd94cfe6d86d9d6fadd066ff2b4cf8f7993f3a9e028b2a28ca5c67c23fa1710cbce27abeca1dc1b4d16df80b340086d95dc6bace762de339573cc50b4dbef394d16fdaac971b6e26a6d0f888a51863573d6ead16f6d78cab4e419546ffcdb7b0bbed9f))))
(br 194
(pk 8 36 0x1b6ce33efcbf6eb6dec52982a6ee3216f34188deea776adf4a2ed7317f8a832fbf29562edb57c8bb2c36e3549ac255bff3bd52c4cb6e338519ff7a42ada5186b5cecef66877d3b37c95565bead698fe7b4f8177ad3358aafb3a2376b2edc5aef029ff574ff650d7fe42cf355d17705d21b45dda6963462f54954b4e5fbcffbe85a532ce39d43f9ffcbb3ab2e677b88e7ced7a2ad379713481)
(br 161
(br 116
(pk 7 27 0x6515db9cce0d1ab1d4b82e378d43786ef83ee52b8159e2e863068f77ccec711c1f7dc4413566f8df06574ff4619eba06213e470d64d1e7beab091bcdf0bab54f43d5f7aa2efd9b4ac53ff1085b06fbc2b520facaef07da37eb9e27836943772b1a86c8bb5a504720d21f4a571bc7fdd79)
(br 98
(pk 4 11 0x5b8bd8f3141b5ceeef7555584d21)
(br 99
(pk 9 27 0xc42ec4bd8bd5a9ee958f6bb755b7ab50371d5508cd29a578fe5365b35be0d0a1d04d222b044340c03670240d55177b82f7a210dc7b1f0adbe55fe3dd593713798063fb4c1adf8ad4abd09b4e29428370fa9dfec7558bde6ae19a24862f1579b4dc412016a5dbf5ce9b92288ba567a5722e82ed709addeecdf11c7216a11c9157384c20d74887c2b35e1ef37fa6eca57637ae73fd69fe10e9bfd56a287c5e2989d78ac0b4e2a0523b6e8370990d7cf8778e34ebd3769f31eccd038bc25a667031ede75a5594de61f0372fb8a60a057fd5817e21770dcbf6b81b88ef713c508c414f5bed2f755f99baab6546e173fc14ecd34f11582e576bbc72ae9c42267994ca9fc01f981d536922054f82edd6f8032d41765b4dba021a53d5bdc277a105ff5a05573382e5769b9d8341bdd06e95066d4470854aa7a41bca051932606f7313fc6681f99baff652a19cec17578bbb2c6a2af35298ccdc514d7d6555bddda6235438cf7a076dd1fd5e670695d061b05135a70af406f3d714bb34a6337fc6adf654a4866eec50db2c1aafd371b7)
(pk 7 16 0x18415de835580a8a16a1328e70dcc77579873bcf4b5d0278ddc1bf4b2af9de56616d1cb8deb87ca9ff3b1119a434e1d97b06c2c715b1857e53b54a4d2be66bcef11131b0834dabd15aac6a17))))
(pk 8 38 0x6b95b9f69aadee12c3d225aef885ad6c11446cb3cd5757d2fa840e03e520d89bf9d0dff9943fffb3a1b7b851bead7fc46f556dd4c257031785b89ffed0ed12974a7feb26fa7e1e29d51aa2ebd79b6de35c39c5e8921ab6f9adfbce0352136dd2a9e8357c6a8b1138b6de09e161f788160ba0bb09c6954bb1e576a794dfb092a47cc6620ef29887e0c1cf96abdcb462fa98bbe2ef3186a506cd1ea52b69ce563bef6acb207e0dde75552a89a2ef34599adb788ff883ffa3d231cea7de59cd36f84855779cea6835b642c6a8b9d80988fe5932c199ad755b75be7169ab74bc9519a7af9554dcda8b8fe59052b8359d6eb5dbedb56b4d3f4e7b))))))))))))),
(br 159
(br 127
(br 153
(br 151
(pk 5 21 0x6bdba3516399c5dbf596253753e670a6b4ea94926fb0cf6e5935ffa3af2b93ce6deaef)
(br 130
(pk 8 29 0x1ed4e27120e80864d63d8b79ad0827cbda7fbb6fedb29996883f46211b28d26039d4bd949d6ec113c561b1cb7e3d616598d5e5751a89dddda0dd7ff70bfcc546de3c3e5b87dcc873fd26071ddeef30c8bddda4946ca01af7e98c0213a13fcac6f69807ce074fe9c1bdb28c7cf3b92bf2ca7318640e37afe9fa8de71e802f6c3ece7b0d6365fffcb9276512e9fd132e38c667159b7d8b2efb3fdcd3abcceee8783729a6d7f63a7ea7b27d40bf43a713bcc174858eec78e44adb02b94d9ecaec97953fbc0da15b8dad3a9e9f29bcd1d5fa2e95d367b12ec7a0b1bdeafd63bbf7c36d4f95fe148f5cccea494c6721cd85f4f06e3b7dd7e538fb249ff98a33e72e4e7b1ccbd4efb3dc9d53c3e29a4ea424f297e53e6ce65424e513efd5)
(br 116
(pk 7 23 0x17a8f297e0dd3edf0ea6d721862ec54eaf7709af77d94ba7ffc0b6ff63c26bc8ee047df797f378771f12642f3592a9f655a29ef9526926433f26c484e4b9e44df964c54a9ff2edde791f2181c84aaf32164b3a2333d7f4dcfc561dd26934f2f6127d89701b9bd49b1a87d0390a7c5e498acf2023d60939e5ec8603fd)
(pk 9 27 0x86feb739b6ac924bcbb58f1dcb71f0ebba6710dfca7ef658bb07a02fb338072d7880ffc67f31cd6e3ef23aaae5328d784ce0b655bfab436a5c578f19df77f9f6eecb7c7a482473a66eb4cde13b8f1bdbaad638fb2b5554bbf7d8f05b1f53c922ec5ef3155fcae0dcbf7b98f1b27405de0bbc79d6dc6f3bd794e7363bf485e5dac787c778ba158bfd4b26ebb67e1aceacad332fbbec5636a5fbdc061221577ddbbcddef2378bb15ffcc7aa792bcfcc6638a98fe56421578defb79995788e769b3a339bffd553f34d6459f34e31e3ea9416a786ca6f71533bcd553fb931e37954bf2302f94aec2675befb510a48dcada6af33fe89ffe9bb84aec577945761b76f763a9086d87c8645f24679a7eed5788d95e64d32f787c3ef0ac9e4cf11c236e9ce2ee0bb0be3cff4fcde29f3ace00d4ece9271e2ede60dd788ab24c8a0ffb90b1bcddff377bb4fc23dbb9938c6674c62a39c2388d9457df0e63f726531e08e6b215d39567e51d3274d830d959cf7ad3dbd497))))
(br 83
(pk 8 29 0x1e195e0f6f8a67f51c3fbecfd2093bc35c8eec20467aa13809761645d81f27f95de3468bb79098b5f709c273ffc4a381c67f3462bd8ea393b8d5c28e4e6781dd19e07ad2b5e55d6151bc37ea1ca3e4c79ad2e414c1ca39f97e9384f931bed7f8957fd93651cabdfbb61dc4e6ee56483c13da8ddcb063e27e82d812764d9e20df687ed3fd8eaaf71fdec422ed0607b7ec210eba1ebeabc058506590adf639b3ae49c12eb739b3a7402c7239ab55c51eb919734535cde55f21764a0ff46f636cb2ff15276f81eda985cc6f0984f5e391290f6b1fff5267c7bf92cbfd456c364c8712ee31fd72c72181c5ecb31b766d4f51)
(br 121
(br 118
(pk 6 19 0x45c0cfb7d0692fd427be3bbca2b1c7cb2019f947542ca4aab1fc938bf7ed12af19458e7f00cee63e58575a03fd45971)
(br 158
(pk 7 29 0x5fde6275e60fd06bf82e7d9e692dd3ec274e12836d5e76d80dc624751138535e5fff4d7ca849f718e7dc13ebadc97779547c21a79f9ae7da7ef703c3eae81d4408af1cb8f28098ca397424cf2fc0f8e2fe3a579240fcf)
(br 167
(pk 8 22 0x1467b9c81cf7ae9c67b7d3eb9ee02d453df1dea4309db7e610b2ed8f219b7524fc619da9faa44d24d1c2ec2bf73b863dd126bb7cb2234fd9424c637c9d942582396fd5bb60709e9cc7f18f3ad3ba892fe5be7d8bb81c557f5111b2b7eafb8c43c78276bdb15e9d5e53b1bcc77fd31f9636d8cbf12e5709afd37d25bf6105dd795c0c7acb54a7c0e53b2c2fa3f210c0f1ca34fc9cd7a20f)
(pk 9 26 0x474539cd09cd71a3a6fe5bd4cb2300acb1c216b5f47a0330c768dde862113ab6ba7f8f997cf27fee35b7fb40eb7d8eff3fc490e8363dde7fbaa16875e088a0ddb8dfac73aa0d8f3d7ff973d5fb44508e3a7fd4804269e36c0f57a11f37c4dd83e4153c7d8909a754fd7d63d064388d1d5320fcc6d84b93cffdcfd0f9d463f91dd44ae7b819f807fc75cb63fb46ffaebe50ae8602c71097e8d29bc8487c9deeed5759e51b7c09f281ef77dbfcfd730d9cf23539657f2fcef833ab1e85aeed2a6f90f07afe5f8de7352edfb08eef345c362315bd45383e7e71393fc9c4f09b6ceac7bdc0e3d09cad06df9650801bed0bfc8779e11cb2ca3631faaf61429f1dc5deb8069d0e689e6ff21cfb474c452ca0d46f7a77905e6b57bdc7284b2f35a5389d5af28d7b89a1f49))))
(br 157
(pk 9 35 0x3fda4877956aba6398d5adb01a8bd894fd1237b0add8f31e09db1f16af6b902a6e7dba25c9d01ed27eab819ac4f1533996880f5b80f9e69a399455bf3588da6c7b0abcce86018a7b5b050c9cb725020953e10c9c6f2379031d009eda454becdbce1312b1d2e97e01c98d54fef072addf05105470fa5d7953c7fa168402f602e9438de4dba9fa4a71e308486353d8b513c09bf4f38e8e64c49d52ea7cbcd2256dae4e69f779cf5ba11ddafda1280ae3d21f02b93dab4025669ff13a4a78dcce28d53c01f3b603e7fd42b49bf2bc44e398db745fa52e8de9fbe81dfe21c05da0ba0713c1ea79d67e7914f5c5bdba5f8ab2c724fee41f251394726ff4baef05408494d96b931b4b5f285477278d4d63d8a9793f0fc755a09e7e39129ece29fe338cf6038f32a5d27446254389ded039d7dc6929bd5db94031721894776ea5d778bc9d13dee2fca64ea5d0dbb41755a0753e7e69b710b7b919d724e3138eef26b1290ab44e819ecede2f1ee4e9ad930f90a2ee3f888e7cedf527c7721974ad7698c068d0a4cea793f9369ca6510fc4a90c3dfb83d5)
(br 105
(pk 8 28 0x1ebcf541f50dde6487a17b8fbd0d44d667bb43daaf70981c43f3bdbcef01603ce4efb2e84ff43954a954dfaaabffdbaf39e7ad208855aaf3b7a34143e4ffddbe5921d1d6e8aed4ed41b7d464601f513faef915edf1197dd7311473e637a6deee134bf274eec87f75c1755a3badc024bafa11cf8275d76a0d9228e4eb209a3e3fa5305823f3f6f3dbc02a34f81e8e5d8c0b7b80e575d2b97a889d45211e9af5d94555e15a3658e5171efaed22aa3776776f90c2529d8790f2376827d7ceb2c3e21ca02de52a1077d92653982c6fa13bb2a977cc2759aa31bc8049da71d18d5ad37903bdd0e9204c02c62fe0b53f7da67fc75bf56bcb2544d3f77b09)
(pk 9 29 0xc20789cf7216f0dfa2341b1e03dae6b3facb81405831ff3c7a24437b28838131bbad0089fc8134455f565de55f2470ce32bec7f2702131eacbbcb8d5bde13b476780113d77289fb7d7f33a0c6f45c57d702ad15850049d5ee35f9beb7231e857810afb09594a9066bf208c36835b93bc3358e426d86ad21c397b6794425e300f915cdff8567904bce43d87ff5412ed1d094caec40b2fd291ea3a67815caae4d3fa228156b7dde7d82891df3728f4cf19f65ccb8f150f6a9548ccad6d72b7d42ae3358eead2528e2aaa3d5c9ad84aee4b8d64ad77a84bc63b84e39578aeb7e26115a0c02cf57c2601e357b1ed71ef91edf1d3cd141d64c5dbbffc7da1fb414a0b1644fee71515e7656babc3f899fadb1fd9357d45ec0a49446a2a1946257fab5bf016307fd44afad6b1ede5454ba8aad009390efa79dae2757467c99ec87543976b65aac9946f6020e0cea34d86ea946f6253efdc51ab7243152f0fe016137cd03bcbf425dac4e1cd07ee716bbe6fb7805ec868410d5ca19e875dbe8303aea0ddb8e442b25190852ae48b20a4a073244c82caa6d1da3a4cf80d4f))))))
(br 130
(br 117
(br 94
(pk 9 30 0xa75554bb4ae4227f55ae7929ff4739584aa3617753eee1afddc9c79a2ac70a379e4f3fac402fdc9878737e44f612b82db2404ac0fcbffeb3c71017d8a7ef0501039f649553594ce24fc9ee4787fa327bb89c324ba2c1b55549e954922d01db0a25de533d54c54e16a48e392420a7665248a87cc5f355492fd555770afc33157a2f36edf203a121caec73f49cf2e24fc29de27b9117f35272ed70521557a9d9cf29c1c971c4fb00e3d100bfc368378639359ea2c2d1ca7fb626876e5c055595163d324e677e5552709d9e091ffe6eb65971ad5bdb72ec733c3eaaa705a31242f09db09f24638e179afb47101c9c57fe73c16d0e18b89761c4b62c71c9965c4e64b89e9935465db27491473a2ef521d8f39d49ae7ecfc0afb023efbc3d0adffa2b32746396fd5e7102a4d0fd842487570b5ebe4490b7298aa93b361d29cd7422f311e97e4929b6c9fd11aeab1c077128929566c327f)
(br 119
(pk 6 17 0x31ef0bea479d7a21f04afc14a916812a5cca955c9982517b16a1cf739b5d242f0fc05eda320fd4f57104fae713b13fefa7)
(br 99
(pk 8 29 0xc54539b0bb47a06e7e14f61902dfab9e2a2b929462e8ed033de88a95e76aadd64f1cab5b1adffb66d96984bc6b16aa8649c2fcabfa0c3e9fa8affdb56dba7b698ec063d039e70ca0b776075149c4a2b80f0a88d6f38df2bdb511565d700dcf611da1c06d0e394189d05d7b285305175a7ea847c4d77ac5d423b89584067b1ae3404cf050f84ffed8643a9fc8df3ec2d81dfef2057b9fd5b556eafc39793112bce5d8251b16816ddbec9bfc253f9ffea396b9cdc4f39840d82f0c2426c71fe4e7a02f50bc4fdb6f8e4c71290e395709ebc0dcaad616cdb79615bb3c272bcc68ef0c7aaafb1af74d715d12ab6cc39544ee73d55fedd12b089de4047a54e79acfe79578b5ba03511cbcf4e93)
(br 79
(pk 8 20 0x72ab582b24771dafba20dabf9dda0fd48ec1fa22b850eebcaa1b9fac1397784e3227f521ccb49ddbee05c92a957ae509c063d2fc0e2bae659b0153f4dbbdaeaa1964d5b011ee055c868eb2729f6077b1daef6dabb9e2ad863b12982ca0503bd9a67221eb676d50fd100cf4659f93812d1f8c58aee2652d4d9cf03a2c871c894774dabd26c4a2657b4fcbf4d80c32027f)
(pk 9 36 0xef2b43312b6bd545d5d0bd5ca71957ab683f2c12a95b41f91fcfbdf8dfaa436fd06712982a485684ca4bbd410464e59315c41734f3a60c8be2c1fcac2bf2b9c23b7ef0d176168360d771acfd7af92b898269b27e4f106e4d577c4ac5ec9abc2b9dcd7afa728e48e1593a8356d5e3ff7856870e5e62cafb9da635efdea0621bc8499590eaf03f38df5765419f68b7aabf08937862b5341757b0bd413b741f3c249c8e65a2445cacf25e191cb7ec24a24c1b4a53f7913cac432ec060e8fead8864b94d16f573c240e9cb7fb60c925ec00cd685dea938a6194c4bb9e2d4fc4a5676273fca70a5f8d62b1ca52e78dedf97e8bf7a7ead99ef26fbdc14af3f9fe2d493ca99e6b624abb02c16798b32f78acd848923d857790928fd6b6ff6c6b1ad247f033045a12ad9bb5f7f9ec877d9e49fa1a6dde032f0fe4900fd44a122a932ba19179d807842bdddd94ddcaeef4c36b03f2f1cc9439bec4ab2ec7a4d065382afd170675c35b3ce68bb5e7e4e6b8eeff1ad36571ccfea409cf124b584ae16f785a0403aa656b41983ae6fea4e7b893f6ea8a721dc6f2512e7ba210b25241403deaa2a019daa4577115dacc3e402173d)))))
(br 121
(br 157
(pk 7 23 0xe7cdf97abceeedb795bf613d6b64ffb4f3ae13dcd5e13185aea936ae3d31fad8f43deadb795784c85fe43ca6fb595d98fae6ba74ca3606092535c06af639d8c2128ea2c0e1b43c260b98cc6ececa0bfce7944a428bb5c9c9fb5e88df6bf581)
(br 162
(pk 8 23 0xc71ce565d18de393157763cd654cbaf1ad24af1263d7cdaab8c43efd093d79546aa4e65557e8de2b013b994846c278b1064f4e758a97e5313c2516aeeb9c6f578ac9d1cbd487211deb96e42830fbd55b29b5dcf6380aa838933653bd4a6adbbc77013186c763945ed83eca4e9f6c7adcbf515cf17a0c656235eb90885f62b32dbf5887b635d78b76bf51d656da9f6430da0d9477a710c7265aac77a9c41c272503)
(pk 8 32 0x7eeba7e3d105cf3b7a5d3fc48bf0943099d6765761f2bd968ceb7c55fc70c7eb35bfd16f273ca3d2d35c6c237f729ac6f0a55b1fd5e712bfd40fe5d731d0c9fb98d7de0fa48085ebd7c516c70f84c7aa276f2bb51bec7da74ebff06c92bf0300613c0938385ec7518d785bf515798c17b59d95e54033d006c3e57e3d4944cf2c735b981c51c7f1ea345d95ed747b635a4d5008078f36ae63515deae8b46a37bd526ae77860b849cd4bb0436ff099cd4da2d446b938de734d86dac72af6fc0f4e55310e6ad83a062d31c0e3e01d7c4bae6858ae528cec2ae7ed9960c6f00e6c2545de02770434eb7518944b90c0c6bfd73c550318ff99e43e4278868e0e098f876db06c0c032f5b83a67b9876a38467989dc01eba48b4247d952b04c60e13bcb)))
(br 113
(pk 9 36 0x32836288e6a0809386c9d3d95e0657dce55c255f51dd08b52f10ff8ea8700c5a86c4a197a84bbc2533a52636177a740ea2d630b6da509881e8c3e35e3842afa310e04c6676586427070096aae924d60d8d6c68e0189150a7f989ae03139b1cd6ef512864fb51dc431f28bc0e9f8fb7306e37aa939c4b43d68c4a1b609edb6836ea1324fb03b88bc6f6b85f4e1fad7ea71219ec5405da122621027ebd7de75e385e079b1ac0721c2c7a6d88775784aaf8339fb606779c572fd27df9fae41fa5d7c5b546e8d12b9e3d63dfe1b0a426ce8489c3e4273513dabc9f9087c9d0a2d028380f96c246bb5845aad8093a07579cd9667f5042d7a77c2775ca9360357b09dc9fc5c6ee630c75b06e2f6d42dbe861a5d6584f012de65fbb854c1df1328e4fd6138f8eb6312099dc9fabae60917a9a0b83abc08e123ed7a20b68bd827f587c0c6709b744f16f7e992dd39b9ec6cea886c9b2dbd3f1dca20e7e81f8601ede5a9)
(br 99
(pk 5 13 0x16bd49d55d6f56b21c7f6b80da63585095c58e13)
(br 153
(pk 7 21 0xb2b754485ea1f007ddbe45f7bacbf12938dfef2d4a2bdb1cc4d31dc4804f784f7070fb4fd5b074c425872b6d167b5fd8e9b7a9780e38380feaeb18e9bbc3ef6671535b6dda2513c06e7327997acc45e579b0093af6a77d3f7f8de0ddde1f3132dcb9ec2f53f7ac872fc4a697b63a6edc56c4e5ec2dfaa0971)
(pk 9 34 0x1c8776b19675958aa976fdacf5633ad5e269fd7a8a3579ce6caae89e1360a7e3b9ae0bbd67275d7cd31bd3f65c595eae19a709256f7db14e56cb07795c8557f90dbf7ab5b6c72afabcaf0310e2665afc7f2b8486caa334e534fd1736019be4d8380e9deca71bc074403250ad9cd201856b9362939a8a154209070afba8e04ca6b57e1004fd77afa9ff58643ea273a703ae49c75ef8fd09f59d7ea31aa759d49c7f17635ee92e9ed1a29196c57a8e838c7dcdf1b37c86eb2a13cfcdfef37d069da710b24540b097b1cb975b895e0babd4d95d815d6f2576a2274ddf454c7853d7007beca36f3a50f35e9e57675955c811ae871f0067bca2b3bb8de1f37d8ff9ae7b7afb85305ddf329dccbcf6dbca88d3bfea2a6fde897b401a1c0ad702f2a2f71513caec9d13839ae9b64ae436f28e8063bb24c4367b5179d21dd45def39d43cd72bb081d92675113bca3abd6c0b77d3caedee692a5e0921299ac151ba3a8d654a5feed14c0c373f00de4ce432bb0d8a89c5eed07e7ef5734ba7555a9))))))
(br 121
(br 117
(br 118
(pk 7 24 0x6e9387ec2f75bb8d5aa2b054d6f8fe248fffa1f09c925317a0b77aa5bfe467ac8f727152c87d9dc71fffa235fc1f94cfb54b7d06490da8d89fa09b15f946398af3ff235e3a9adf1fc93546220a3a6ecfc2951ce6ef2c99eff5487e2cdd45b7caeaa67924ee2ca2dc483f5)
(br 110
(pk 8 30 0x5a0731018e5cf0577316a2476b6fc7a1f21d71eb1cae504297782edfedb9e2d1c958ed6baf00fe7ed75f1b0c86cac2ef6b57898fb63a1c2b6fc72c2a3bc33dfcabedd29bb15bd94aeaf2f0970af9ef2d7120957f1815e75958b7c297f87d738a9ccb2ef05cfb51ccf27fe62c216b6505c2977abcfe4fc1763bdc871cb8d5e3fafc45d1dc7d618a2ea2e734fd54fb2b2493fdb79dc6c109bc9b7be5f8eb35fb9766bb0b39a0b97e071eb7eaf273ac5b16759d63921b0b2ff741722d9ade1f59d2c92e779fc02c46cb4e32873aed655f70921d8e0de16eb7e6eb9e0fdbeaf90dbf33d955dc663c5917d67703be386d4ec7afeaf5b852c5173996eff7d8a84ee79189fb145d7f119f62a5dbbcb20ef3f17bbcb2a9156388d0c2b491fcde24b88dfca439c5de14bc9f6a7f5)
(br 76
(pk 3 4 0x6beb9dd94d673)
(br 98
(pk 9 23 0x1b6717ba8ad70bf60f5d6ceb15863155bcad9ceb867580a48928645d7322ef79d60775d97b4cbcf03acf1b692b219faef76fc1700b54a8a5f95b9b0ef946bed21cafd132f5b9f3f1af942f9faa49f958575eaf93fed45dbe5911886878dea21f7b9cf9f8108d6e8ba6d4ecf1476cee57717bc33a95d8424874da8f58c45ee3fa6bb6c03175fbea03f7e9385e0351882c3d65776c1efea1a6dea06e6b95d79b744db3bd520eab04ae5923d06559f80857c203d6ef273aebe1cea965cf4fdd63ba9d9e27e1f9bc67817aa2a8311aa5beff7787f6c4fcac2fdb1ebdca0bbc1773e97188b44673438d77b95d1017c2eb41e50eb570fa7e17c5c5f812c8de6ee01db270049dcca380d85c61309e79b74d289dcd75fd6edf75b09593f550c7fd647fbfe8f76b54b7d9446eb21808be6cdbf504cc5c4bb)
(pk 9 26 0x35d0d25ee7d98a2cebca4251a5d5e65a904d51e87a552cfeefe39944720ba28525bb06bc593efbcaf1f403d7c1a880e0ffebbc360fd457f9f603d79644383c2650c7f774368795d8471ce831fcfb7fc74aa55423fafc07a5ce23783e8a98bb473a3421eb5563db7fa75cc318e74631d33c6f1fd475cfd2b00e769799faeaf574e27596570c07d738ef81721159ce38d10b4de75c1a4938fb0925a43eaa2e3796459da8fbe7a3708eef270af2ddd73c0728d72b39c43b621c1857c3bf2adfd3657f18eee601d54c552edc7519f95e77a0d8e5900457fe39a119fda6271e554cfce3c135f7c7de138d96bc24bedb6b731f284708f7cb2a331f0453af2d00dfa07249cd45fedf99e2f33b3f28bf4739f9083f0960b7c7f45cad5f549d36d635c86562d66ec2b5fa586ef608d6aea5867358227feb0b05c2bdf805a8aa20711b8d1615ab8f55f4ef5)))))
(br 157
(pk 8 26 0xf504f9fbd7ce742db719d751f0ad3a5be13746c291e5d75c46ef56b856873a39318977cb70d9c6738f137166dbb67e7731e792711a7fd67136cb4c8add31e2d5e18642ceb2147b5d89ae866ff7a1e6fcee3af1ee331e2ce6a25709b5d5e3e4dabdb6723af0b261b53c1f633590c6aedbd38d1657099ad5e9b1c90dda42e5d36fd4478ef3f3d44e26e507cebd717709a734d9af16396dbd53f027a88cb71dc375a79ca20b6273c20fd7c8b2b4fc9fde9958cf565ed2f7f44a7ab8e58656b8b71f1e42c73826eadd13795ea2376b99b73f12a885263f59db7a3a9e4e64f6516b58c7cad76eb7e031d8f4caaee37586d84ee6113ceb97544dabc13a6c7dbf8edb2a9dcaa39512be175bf2b5cbf399d4e23795)
(br 162
(br 102
(pk 8 29 0xff1590d0672e25b729b1cf23e3ec920fc2fdf78e8dc83b7793f506c4afa72ee83322a9e5056ee05b56f156743615ff7bb318070a373a82e11cc55bca5bffa13ffbce265d73f56435c6bfc5485858951b88d941708c5fbecd7afe398eb2dd579af4efdaa7f9e4d7ae1f12a52c11aef5ff5de6ba118edc236bab8478e72e63dd1676a6bb1d885ffbb84d6eb1e0c2355d6f0590587e33aae187ae2eebd63c1735d8cfdda9bba0ddf942f10bfd65956e17c1b051663a728e17feaf54efb125aee3d62c8956e6f)
(pk 9 30 0x2b665b1eb5cf1ad0cd76fb2b5c4233edfe0b94d9794359ccd8089b0a5d46f5e9c4bf216dfa95e027115aba7635cacfe0eead79d0d5d1c825acad57118ae76568bc84778ee331cc67f39e3b8af76a8c624897192e1dd0deacb24d685dd185dd740439e373c2b1cabb04430ba97047633d62c23c4de7ac18ad230141ee8f3ea4303a9ec10124b9e396ecd8ae4b95a767126d16e30163ab46f38bbd6e0fd5e7f13155eaed1bd8f1689e592bd388d8e013b1dd96bdfd1475e25cd6ae8b4568372b60b12aee3d457e8bcbf146862d35dea2c2d71109dcd7022cf91ce10fe7ad6a2c9457969088596ef416a2a6cbf393ecb74931f6c866b9dc6f5e8c2870671185e5f533aca7f15de7f47122cee4a10996d6a7b6d168d2fd176b443d700b1fd36a291ea352efda7033c9842301a0dbaadd777c58c8e63248a2e521bd05cbd5fa6dea5ef3dfa0bc0dc4c201b89ad641aef58e1f7fa8b85167153c25c75f00c94495fd95eaa77eb8c26a85492fbeb))
(br 167
(pk 9 28 0x5ab1c5675b5a15142abf311781c247a8b9d6ae15bed5f0565abd24d6857af639ac0f0801e1aff257f185b3615d3873bdf2e383751423852a3a9c92a322ebf512156c37e5fe42e3322bade2dea711b7544d6576072486d649fb084305ac922a8a1e1bce99d2b1ad940ea77d8632cbce23eb1e996bb83eae073b524a3797e95cd75d514fc5651a7d700cf3eb8f45a49518470adaf9d73c8798fca2e5680dae4679593fe7ee603bcbbb24a9dfa03af2702ef5ceee7d8b5cf35c9735c8cce85cd711c8d8b9e5649c7309dfa071cb1f3a63e59f8d77fdb1e55e2b02dd6d6d96a23938c635a15d7544065d807cf14b8ad5d57dac175151ee8f35b8453f971a8b7e036eb0fe9ae0371a8abead25c6ee12e01eeb0e39e43f5155e07c974ff5d0f135d868ca328f6caec145d4f24b7c8e2ecfb4fd1aff43c5e6864e263580d470afeb7e13839aec631a48151b2b6ea15fc2feb55d0e7ce35a1b6dcf18f28d7a3798a82eca92267f0564ec12bafe7e9fd44495fbad171c63d2bb5e254e6ce919641648c633f159086c9d7ff2cb7a9281450ebe1bd63988a8f596593984bcbb5c6a70995cf79f994ae122a5905c2ec17f227b05faa3b67ea7f3601efc4a77)
(br 158
(pk 5 13 0x174fcfb0fafa4e25cea7e6b6dabdae634da9dbfff3feb4adbf995cf0fa27a8dbf39)
(pk 9 25 0x6b8861348c4add125ac6be309f4e0714692847351cfc5b90b3d8f11b05842b62eb1ce1f2d7ee3e131c3ae0fcc21746846d6022161aff584c0e37229fb8f3f3f43edfb1c26db0157c8dfdc0ea3450c7d63b0909a8d2e8087ca639d24eb1e77556f1cb4e791ea36bd785a06f5d0abd5b6eb5da18c2232131f58e76d82e9f8b7fc3b3581d5b6da9c92ff8310cad9fa0caec5ae794751e7f43fd62bef20c6f590b739ffe74aec238e729ab6799f83651c9f5ccbf53cbad649fafe2bdf82effe0c1cbd44ea341b9e57ba3b9d60daca0cd77fdbab62c91bbcad8fa2e3bb770871d71cbbde60b6532c8bcaec3ee306e7ef51dd2e90fb40ef1eadbf405daeb1dc7c8b30f5b13cf1924f3ea45f9e799f90c4357e0c28d45ae3eaf038bf0de83e0b4a38d779091e1382c2dc7b1719ae8663cfc7371c1a8986bcf3cf270efb79424ffa7ebfab6dd2c92818e25192a9d943efd6db8d7a374b4d67fc1a7e65ad0632d11ff90d392680bf583470b47dcf2befd7ff5830c940724a0d95c6064e13c5641e1bf9d6ad38bf57ae34e926abb3088e7f8959425934253d32feb6c1bce8e6b215cfcc613d785796bf9cefb))))))
(br 118
(br 117
(pk 9 31 0x1f6e3bbee5761511cb2b86148e74fd9261ce89ed60538ef96e0a3e97faf88f5f4569fb745b473749fb11c77c9c577dc8584b2715c34fc7380d6c5ba7ec45a8b88c55452c87dff1d3d4623eeb40546df64bfdacc7afafa13afd45ed3fc2a1e91d9fee905dbb7cbf62a38550c181395eea6dee0abc5c6bea0dcc379bf8506923767e0249156f87d365d95b2b6e256c879b2b7da2efc9b5217ba7eff1cebfabe5bef9cc62e264fafe8ef305ac4f178de8b90736b72beea9aaf83afd5fdbea29ccb21b053b827ff4da0c7720f743993a1678ff6fb1d1d6b4fd46ad5f54723cc720dc56efd20c3b57df0a418f9e1a6d6e4241b897edf056264a497f41b7492ad51c85be35ed56e56c753f2fc6cfe7f8ed82c42e62d64c921f7ffba6c3fafdea3bd52dc8b88d450d93b75eaaf9e5c4238e76fa8e4a516770115a9)
(pk 9 30 0x60a62eb5147a2703099ad470fbdc54cea4851b980dadfa8d2b89cbf9fea98f827601aaf90d68413d1b8968e67ea8c3fa4a1057a9785bde16f5f4e22d5b80636f75758336057fe2709030227e56aaf745cb277013feaf8ee316b2fc04858e06f2a38bc1b8ac18244e2f8b0b554047f7abf536ff7b077d2aa132fd169b41829c78c8f0120649d25fa3414b2231384e7f34ba8560cc732e0d5a4e9645e13ab85e31579b5140beaeb3b028a69239418f4367341b99dc72b8764e5fbca3a2fca8266dba8b3496b88d36e235fdea83098374597e9b1fce23b82f184e5bf9011fcfb20c28484e76f0cb2390a48bc2094934cd8eecb47ef8463b812066b2de6cae0a3d1bd5a6709e36878579635dc5c37e42bc1139e48d874a8a690fc58a8475471f9477d47b71b7547358c66c15171dc55eb9d02b88fd13cc1f5d271152bb5e2ce8e74c346e15cab3a0b93ab723dfa9))
(br 100
(br 122
(pk 9 26 0xbdcb35b1c32bf9f7c662597f8ac6b4938d5204ff16a2c5b89af8fb2b2c805266cbf8ee6b050cadcf5f737994022d5ed490a8ac2f26b3124818d4775b9ad450502624909575548432752cd784962420e1c9fd060f80c9c9b135184195ba85dd1a2e82d8d6544b8fb55bd0f8565a7580b109fc7daabc828490e1303d7c0ee57d663017a8565a073491cd936334e311aceb04d3fad1d1a5351484320cfb859ef2d0978b2a71c63061693887ff57a3c23c9347150380d462738cb2f55196b89841fc70537779c31b71195db8be6a0b0931c62e20705831c50bf4022d28e97af3ce03c5b2abea721ce6bcbb4c18338b58870991eafbb4365933d7d01538ee1249390e484492d1dd0656638b4e24e7bae4237172eeec4e2a3bbbc3eff758adcf01bc8084d48c7af15d52abf4d6ca7f9f)
(br 117
(pk 9 35 0x2d093846dc6dc91413eb43c0ee497f37837b53d993ea1f1f649232bb2ca7eed27ee7ed8362399e73cfe1082f3dd69b27e5dbd4f7066da0cee1586b4956ccfff4fcffbf8973dbb47f6deb9b635f05c6a47d8fee7b6d4d1ae5753543255242cee119ffc23b89653f1dd4eaa678ff7880fa721b4fc175c62d7598fcf61676162bbf5077db572b63fc187f9b6d54dca32f7ee8ca11ec6e55f514a5df6a363e11b5a9ed1ae26bbb3b91bb3771970a2d8fb2b33c7f7cd0fed71615b6deafd1bc75b386cf7066171548fee7b777e2f131a96b8ac3649610484dbf712bee7f696456caddac2498304e9726d9e338acb2c354db7b0e3bf2a7099e078b03a65df916c36d7e43b87685be781c5b8ef246ec47d2ea732efc1b0d5d79d09dcee8cc7aa6eef9a7b1fcd75e10823e5c15795c565c8d8b4cac2fb122db8de2152e15d4cfcdb0a058320f6a591ba17b283a1549246f5cbf79e30775069ff785a837127)
(pk 9 34 0xca2d0301a177a0d1625dbf2be393a49388bc0432eb18f95fe83176dd0392432392fc425e8ebde8c0aef41bac72f52fdae197b8ad16af925fe3e28b5e077bbdae4555dc2c131a6cd6a71ba830cbf4c1ef248de76b935a9715a2cff3296d3a7e16818a75757aff24abd095e55735415dca19c755016b924bf7fa135d18193b51c55aeae91ee24e19dd6d283621f5790eef23c06c74d80b09c44c2bf0b2dd67b5fd4eaf9253f42837f856d61db8a6c8f12155df854d575b60a570c9d8de5f808a984bdee126b4da9c2677047e555031ee9dfa01839ac544798899c407c85903318ec8fe32dc1dd820276136743bbd35a2d5eafb8d3631ed8eadb01070eef515cba73cdb2b9f88ff25b95a3936c394f610fe42b1eebd3f3b32476af31ed9a40936db8b0ed0b35d99d29e30eeea1dde8f8043b1f038bdc66eedb38819aeae994179e4e38877d261ca48adb5536fc8bd3b719c4d602db4d99dd6e7abecb0db1857ca4e5bab6714dbb5ea238ce2fc9e7e5a0ec3b7b16aa85a5679ee4c6ebc2018132fa984f61f5f35f157c8f6d5cf5bb2c25ea3b88e61df99d3f3ac07e6e7a9)))
(br 122
(pk 8 31 0xb435f971d4bbf48146e8d3fc3e2df704c87450839337d0eaa5933cfb05bfec4e37ba36be45891badae50daaa2e0a595b9dc2cd7b1c040c620e08cb4f3eeff9f1a594c7bd1b84ce36b167fc0e14a347775002ca25d476fd3f521dcb4e36201c982dc584c877ef593e125607763a4258596594469f79a70d656af1bc23829655f696598c035b8305748772b20ebd2462d21690f72190524b88c4927f)
(br 98
(pk 9 26 0xf76dbbea4e22b10f48d58edf0b4bd5425c62bb87e060116b8d3e7733ceb575b66365808d524f609871279cc29a904d2423f7d535e69af82953bac0c71e911bdce3cf18aa8e3be9fb9e2357e7c37cdde7dcfaf0923d2907e31714fc071a11a7f1b8c4462d34d48573f2cf793ecf27c772484c32e3f3d81cea034fc9fdcb1c8f3dce68d514b5d79416d483175a90f93a3596a367e7b0c8bccf2c9276ff479a717babdc6a73dc46eb52e94a7e719f33d0e05cf59f2ca34872fdde2f0ceefd493ab939afa537e83f018c7ac174290ca3cc704e937d1e04c97fa7ed3ee54b7cc78c1f32a3cee7fb3c9faa3fc095ad9d6692d38a8a77f1ab6aadb01156de90058156cc45071e014315a3727e770eeea01af8d6e2eb1ccbcf6ae8cad6f54fc1d56a4038300c0323c56bdb6ef57e9c03b5848aae73d8bfdc55073d8a09691eeb49057fe7104b14fc042385662d6ef1dcb2ab3e75b3cbb)
(pk 8 27 0x3398abd5134f87f3199da4d7491ddbb5432f5130af6a0257118275f4e7abadee57478b434b38095d48ceeb21c4f41864240edfe78774faab7c9f3fbaf8c1af524f0fae7b18647f3ec8f1580adf278a8b4fbeb2497f9f712fac103d34632fee7b7ea91ef5235551b9adcfff16ed838ab7d62b9f1684b8dba1dc1dbe690a5b62b2ba7c26cba921ebe119af52438d7fe05b073051eeedba12cb418ac7f2bb7e2cdf3ae9decbf82ee0c8df10921db5011dca5cb4ca8f6d906922480b6adb7aa2cae56d27b54b9e2a707777e03))))))))
(br 129
(br 118
(br 137
(pk 5 15 0xc49dd62b4a46602a3e141bcbf552140a2bfe7a89bcd5b09cfe49)
(br 157
(pk 9 33 0xe4eb7962a1e6f8c3d26712f3a66a233b824e31da95c39f7182b7d25f88e2bb4a9ef0c23cfc5367e0a8b648bbb1ead98b3a0757dfefd8ee2e60adf740e77f486d30db57104f9d1b5dd616670543d17d21b5165a61bf6c7ab649612b089182a4d52e8b776e78ed1d6093a390a55f248f5962712293bbec793f1b7ed8ba4cea2ce9ce1ce6758fa856123b1199a6d5f27edac5b1ead9c5fb679ee8b33cee62a7e6667609fc9e233f70cc9d47691108eb9edc1f427eb79934a08ebdd1dc721f9ba3f96e4fcf09deece0cedcae1147271c92e8a49a3973d87f65599bdd5f5148c9b87872577130a2cced769b16ae71ebe29f1dc927340f8f30984af863e3d66ee7347a071d89c771c52c9e349c5739bba2c17ac0e3d1d89ccde77c2bee8e20fb560fc9c6d7ac9e138e52c710a03a7dac308e39dfb46e87b1ea38ad961f461bc31ddbf859d6afbfc671614b3a55a59c5a5cf12c38c3d1bd69b1bc0e14772491b88d3f77687abb8ee4981d5b45a6dcff317d9)
(br 117
(pk 9 40 0x28ec776b0437de424ea3534ef3b718f5ad2931dd5175fc41793bceef51f7be077e86badacb24d9f3893fe7ea99fed971d7cad9ee4e7f2fedf37cfe5fd5b830ffb213e49fb561456c6f332164cbf0db24a6c17e81de7127fc9d469b7584fe5db8f04e0a3b927bd8456392ba8bac6b3b31e34a6159ab264381c2546f3b10d6f3060712efd718ce7f134588beb7915aec54cc2eebe148937514ff38f649cd78b74d62782ad6ff76989f6f3802cc4294705ef05d44ad9d546cc66a08335f28ef345017fd569224d7e31150507270c60cecef6cb5d9d432bc41fb1e4ffc89e499b7e84e35f79fd9e6111bb2378372fdde94aad82c235d3c9d8a1b18adf7c23a93620e3990445ec95bd4737d8f3b8ddec7b9d7c9f885dbb3ee32556d6297e81b8b3b91a925a38dd60c7cd6c9d3604f64ee13bec016bc77e9b293de249fde7367251644da8aee0d0f63dfb3988c837d9bf84573eefe9b04c0afbeb2fe5a75fa907451710f7bf5e4ff63db556d7f35bc8bb115905725171fd9e6f9f7ba19ecb9ddd8ef8b8c2b1866bb8b947f655e3cebdf1e193ce6f37f2fe84dfeecaefba5587a92df7d88bab64afedf7f99bcbbb759d78f45f08adb389dd67524d470fd971)
(br 162
(pk 9 36 0x4903977ecafaadafe2d76d58726f09c961356c73fe24aad7f423b20f8e8a56f48284e4984b0b1c89ec957c4bab35bf6208eb1ec1bf623450d88457bd73841bf8932d17e761f861ab5149dc6a09e1e3892f3368b7a84e3561776eb127b22d39a8b3c827f972fa4aabeceb315f4e89c264961639fd0ab27490709c3ceef5908be46f419071d502c27850984e0efd20cbf7ebc3496161113a0f0516397ab108bbcee358641dbb1d5b0db745e2362939567a8b1dc14239838536f0ccdf60d6a28bc4ebe34a58e50644134988362f0da599de3241fa9e66caf8904fc346331da6cb585a2c0f963d13c6f4a436bfa9e8d09e9d2fddabea2d464b2105df272fb211ccbc108e3a65d7c0a60cb22a4e790a79609670811c4e0b8d4bfd2439086545638b504ebe2ce11642d1c4e9b2c306fb349cb0b07a2749ee3d233d957d8e191da3a39f0c2799fe8739d3c8382409f589de5b2ab0f44a58c9938e6f5d18d65a82484ec42f34f3ae8242826239205359260e34959b497119906924984a8d85bc303a2dc6fd02b8893367f)
(br 177
(pk 8 25 0x3776e81d85b1e392beca2eb73ec25c1530d4579bce5a90e49a88ecf21fca867b4f91fc9de1b2d5fef04f8ba2eb0b2b8e5facb0db150604f4b3acb2feeaeec360a835909e273fbd5c42afd3c89e12fd4b49026f24edfb2c27e9786f22a2e2c86c7f39b75b2e2af8e47d2fe25ec8e3df738263d0516a15077e96fe7046ee278ed160738b047f2b1c48baf2072b9c49d1743c4716c99e624beb1d9e713d255f04959d62784eb0830709d96c32fc9369310c92cb2421599cb2c21909ac8e2d46c95b9e0bb0b2c89e1912074916f067f01d993a2ef571d1897fb)
(pk 8 29 0xad15e657119cd9f7bb42583e58ee78f55f2fd92021d7ca4c2acc73f30af789716acf18f18efd91af8c522f0e6e5d0f11f7a10e3c6622fd23138fbc4997c74022f79718524d19816cde9fa8e8d177b231c22cf9a1e2b1276ec12b888393f1593f625a18adfc8640429399e45585b6a57d90edd9f2279782a8c252c575e52c5eed3658ab55f415a56e12f657d46adda414c4f355f3d64908b26c8ad6f4533d183e8cbac7107492dc07ec2d2279c4a307730aacec9b2ae5be09df062c96b587ba27fa584c417f4616d467b77dd0d7460a2f2125ab68e9bb88b8c5dc6f6911bb4c4a2a4825c4c2db5a7bcc67cff648b612d0e7b2e794171808655c2b82779080b486bbd90ac373dbab72acf1e9e65152d24488a568dd84b4971ab622595beb0c496306fb))))))
(br 121
(br 102
(br 153
(pk 8 22 0x46c79fe501b9ec739ab71ea9757717ec93f518bd8a5631493cd562aca934a0b15fafb1deca63b7be6f8e3b785863bec61ac2ea2c5214fd6462df17b29f61f4560fdb2c2facd915b7cb243824595ed6fd1e81ddeab31fc9be62535918d8211d4118b6b9d1f6e637edf74366c95e10e6b2cf234a6d9185ecdbab52ae8ebe8d7be794fd64e2ef16436c511adc5ef7379b2cf328a4c75598a7efb164295bbdd456538997641c5338a48ef9f93f2b30bed566781c9259739f)
(br 151
(pk 6 16 0xf328e92f777b8cbfac494b35d9bf4eb2dd9bbd9e6cbae3a7db74660e55a7dfe221b6eab6db25aa40e547f)
(pk 9 28 0x2d4278872a34ea27e87c8269265a29978c2a5fde0ae5f33ade7ae6509fff922fd8effd93ae8cd922108c7d7ae6b955782ee7987640fdfa6f63ab66c8decdba7def98f3bb7f9d7fbbeef3ec431b6e94d8e73334fc455b6cacb67af2bf4bc92c909aa32b7c6e5c065f8fdf37684da7298925a8271a24ff8852ceb128b63b5eac51c175acade564886ad5f519d443e77e94dae577fd16c79f1becd8272ffed93fd7ec718f5cfe0a2f9d855b113cfbecdd66b248b5ef64ca78d29e7e7e99d75ae6ca997e29f9b1d16c40e4fa3a3322be94113c36ff08b1158de27f2cfc9d365d4db1fbb6a2aea35ba2b9fa5d2755b612193f6d48642adb09d4660fb227f6ffcdba388447beef10cefcb839d37d3f31813b26fb16b7fbbccfac6cd6dfe378a456d1d2137757a994131b1592a789efd77a8e1b32ffb999496a39d5fe736fab6af2f42598cd975ca38397def7e950c508876e01eb6ba495e669fb5c0e49319fea431591535b317fec8fe7fbecffef57a893eab8d3ad5bfd3ad1a920904ff98f98476a5adaeeec36733bb90ca3cfaba31ef10c6b66d77e8f7fca911d467e071feaf27d393f33e79578ecf)))
(br 98
(pk 9 25 0x3ac88cebd8e13218640e3b94e0324ac85619b1df039bcebc929a2d8a5fefaad94591662db3d6312b08838b35e8d2491736a2ef719689b0384d4588cf64a6437eb1c93b6652488dd621db6cab65345ff95e65ff2cb8ddbee37d980e925b96a89c7de530db88cd6e87afe2b1dcb28b77622ad94db26203d70a7cbde0325bb50601c5cfdff3f11a9762965845631eb03b97474924363a2d1a536b865b2c98b9b23ab1678c416c8b2294bb5cbbdc55945dbf5dedf05b45d6037e8db67acabcdb2fdda0ddee83156fb118cdb5eb6459d6cff39e731ff26dd62ed244279a77b115b7d8f45d46430c8473653458988621ffb6c36f73cecc5ae2779c78e7c731d75e2d1aa298f0fdfbd663ffcd96796ee21866c95ce6230d9bc71430ad34d9e786f9f80e2795d9f9c5aec716bf66c75c5db25622f36714699e43af19fde60a1f444df5a48267156dae2eddec77f8adb127b64d92a33679fa45be4921ed8238b4fc8bb103a9)
(br 105
(pk 5 19 0x667fdfbd27ed97ef539b259546fea3a3aab46b5c3fa4b0b57a2d822b)
(pk 9 37 0x1de2f50964bf09197ad88f4ef6300c6daf8516c9189c7fd1d3ae7c2b36db05594c4968b3186709deb246ecddd4bb053f6bbd4d744771fc20f0b2cbf61643efa8a34c45e20a9a121337d2ceb9f1e95c57098f4d6122ec6a2faf309c93e4b1aa3aef2b8c93ea625b8a6db63fbd52456ce33ecf039b26b9990bfd7e66948e76be3d8a1f4e3d61b6fb3ae785689cc7713c8d1ea48cebc26070ef3e031bc388a69267d60333d9d1dce6af778f40f7a0092544ccc6ef7f9cf08975ee7a7caeade53ae6ca3eadb4fc7fa93295c0e22f668a35dec14f8de737aaad5efd1560315f28f4c68ee100d64777a8dec4af49365c4cf30a7df6319b6da7e5a24a7d5e65037f99e3f8c54f8b4a6f776a2e596d57f1156dba82dea46ede6e79bb9f6d933eb711e9cccbb66fa7dac7725d1956eb218e432f0c0e51a2bdd8e66fd1b39488ce2e45ebc9f59125c449679cc7563c92bd2c9dc2d6b31bd47f4fdb69bdf9b26157a4bb463ef3adc5963b8fe7d9de493898f7c1271a3039473e616786ff5e17edbaaf2b8eeef3986d52c53ecb43bd10a3c3d7457ba6db66fa8cc6731dd965709b6d363f99e07197aa7edf959de71e3))))
(br 115
(br 98
(pk 9 32 0x71db09c52fd9b5c4f4751ba377c0e0a13e2ef71dc2adf5914f4196415d6ff63efbdfbcd25c8ab339adc145bcea57f7bdc7745eb656deec9168c8b37d3659e0b5de734181d98657d1dcb2363ff1fbe8dd70deeb7416d706e37fbca81de60acd8e1220a2d7d15b24f32d623bd5b6d4241bb5d8e8315bfdd68b6209acfab0aa98c67e0eb172ad17d2a79bf0679ff9be26532bc2856b6558e677d906ed7660745e52ace2105d6d0f53dfeef27b65ddb5dbf4561f5cf3fdc59e2eceff70bb8316833d9bbc0a46b2a78645db145a2b1dca6f71b4a42ddf02e59f00fbe5796a486fb169ef2bb6492eb558b551456c74594d3f17a589f99b7cd6f4f11053ea76394dd6c4492b13f5e5aa28481d160614f2a7c6f5bbfce63167897a4d619de9fcaa5cef65e79955b8b34eb8de39db8c59e466282950ab66caf773da6b6332ef64561af495c26a38273e29b4a19a728f72b13ff41b67862a6a38bc2471319ba95c16cca86050983978ec854ae6790c77eef6cd2973f04ceed6f5b55bbc9648aa7b64d72bbe310376fa7fa58e177b2034f968cc5ae22f127a372b98dbe65c50adacdacfc71323941305176298cc4e2ceef7ef58069f49a9)
(pk 9 33 0x3bb39cf9f04f2821f7657d3ce6329eb88c6bc121947d526b755e9fa9072dd7ad4e58f56cd4a49824b5710622ce973f477517a9db7c5a6c846b7b244c626c2dde77eeb141f6895c146b026ca58e2a0817b9df13317d4b2c67face9ff7f05ee2fd5fe7c31e527c7d830920a719f7bb4ae45e31b313d96fd6ef3c6bb74b2fdb2c4c145e0adcb28b4320a20bf6cca96b08ac0bdf09eca8d5fcbffaa2ec54fc2d5acb2ff41c5f5809b2ea44688a352ca5167a2e59248fece27a4d6f8381fdfeaf653bc283745d927358daefdb3038eed960b0b24abf4e4fb2a0c25726b7ebe20765abd295fcaea71b39457e9ffd3ece80b307ee7907ba252839f696e965cfc1289df7e048cfaf526d44ce6bf98fd91cfeb515735d2c9f25bbd0cd9df80f063b8ae7f3ecd733fa98227ef8cf193be9c5a5603))
(br 97
(br 151
(br 117
(pk 7 21 0x3adf7e1a2ec77185359ccae3d34ebdb60fbf6f096dbcb25add6ff270a9efb222dd5f6e48beb885817aea40aaf6cb5cae7f07fc97fbade552270db38217db59684ffa13973b2a33cff8820a76f0af784e7f5f5059f6cf)
(br 116
(pk 7 25 0x756b95c2643eec94abb282f2c6ceb1efda4d39b24cf1bdb208db20abc4fb0b86fff08e37c6f14b3a11d6473716c5e6fa177a3737de4fbc53ca822c9f6e6a24e5ce36519f77f3c8fffa34bfc15dda2eb9eb9d176b85c857d1533c7f57bf5eb526cc3ce789dfb7abbd52f22d67)
(pk 9 27 0xab7190ca0939d6e5656e8bae72bb2c420927ff86c79aba916817aa52c55e71678c239ad5dd27fdbae734e5bc31cef8159e04efbbd8c67828384e09016acabb5738b4d9df17dc857cc0a8596fb08767f62be2fd2c56b8b214328b5ce677fb0a2ea9af34d104ed231f9e6aba536e99ebeb2cae208bcceb8642c5ad76cdca2f4649a2ac41e97d95169d446b71d7674cd9674a4c61a5659d57506b72b842115abf255882c877bacbcc4f4a50f5be9c92adb2cf0bcd3c71728c3ecad5a2ec913c29e75c082ae8d74a0c46bebb56ed70571951564fd95190ff98f7198fc220bc373c2a4e05be84e4663c0bb19856427fd46e230af2e7ea74ea69a78b6e4fd2ace74c2082eb08d48605bebb45fe437ae68a6d73a1c8c8c6be8e6e17eb4df7be319d4554f43ca6ff14cd9ab0a20590b215f45bea7ac698a30ac3be05d7779a508b4eadfbcfacce69736740efff500ac68329bdee5a6fd6fd927f)))
(br 137
(pk 6 21 0x7bae73eccefd65a73a8fb6d93851dd85eb366a55ebe8d9a909b567589feae30eac40c2b5b156c62e04d7d90bd4f5ca3ef8d171189ed76db641d6eab603fd956447f)
(br 153
(pk 9 36 0x1a45777ceab73ec0d560ba889c6fce8e4c6eed5edd6299da5956e01bee2c75f39957e69082fb149d73f22d9e35fa8cb592ba9ae5c4ef3d91d43713fcaa369fb8ae0890f92fc879dc73cb98ddc8bf0ce663139d4535e8d5ede2de752b5263abceaf313f785e8b339a6f30357f1835d6d0f75a8d88d4bf06e6771ef394dea14bdce6ef27ecf32becada8dfb3aec9e79757e7c751bd7a392b8527d9cc1c75156208894db2c423b975b8525fbf67362bce1b799bf52ef5eb295ec2fb166be9f819e74645fb806bde32b99cee35b498964849fd5a37517986cfdcae784eab53cb293436a93abb7bc9feea1ef53ec03ecd2e2cdfd462cb1863797689e3d6b1cae7282af65df28d9c45f93b80f6cd22b75d04fb3decba916f3ec8612e35fc1bbd4ef16f1109786cb53f7c7de9953d65bbbe7c77cfcd35fde5ea9fb641774bad6e69fdfb796eea53769a68cd9f33cdb2b215bae93b10d9276f9cd8a675cecb43d7f0a41b9f6594fde75b29b8c1c79fbb3c77b9)
(br 155
(pk 9 35 0x271d630f589a43d5a372aff7b27988e09a275f8d3f71489d731ddc373acc4aef341eb957fe2febe5ccfcafae5a614d313bcd10d81413f5dcd48f316317e852462e3b83cc27649eadfefda0c872186d1611d44777d84f3cdc88ce68174f5da1957d5d416e5cae7371fbcc055b2763d587ba62d544273986d6ea3523bae7ef0890420dbb9509aa90a96ac34d0155209f35b8089e23eb4fc0e730d8eed7bd0440e511275b12721c320a4821774d5e99dff46af2a4fe18bcbce8b03882af11a7e0a544d7fe548715fd36bfec8669891dc13ef365febfaf4773cfe49e69852ef339fcafa3a73fcae82bfaff6eb16c1fa97ab0db24c413134fb6b1e8e4ae11d06172449c1b27bbb2adf6fd1c95cf241ef46e43abc22fda220c9db28dcb53fe8c6b93fab310545d5f4bfa91c87d08e8dc871eb9e1b57a8a8d067dc3ca7b9c7ef7b3bf63bed8efeb21c2472e79cd011e95c155e7eedb3a3f864ef312757cd31d49dac134582b6d5ece35d19de1384e44db43827df562ad1762afa9e028b5496f27f7d1fc8b9d42917fb2ae8ee4549398bafce2bbde12353bebeaf79c268b0a51b90e19732bdb68b54bce5763cce779f)
(br 99
(pk 0 0 0x0)
(br 163
(br 154
(pk 7 26 0x174ea7a27a5aa56ecaf0c4b3900c8211df873966700d5c03e362f309efb3b68ae405e39f4fcaff728ec8077a13bbe0379a7ef75c9cd0cbce7db65a74e13c233f5f14e9fcaa9112c89edf6c864e68e47a576e9f603db)
(br 55
(pk 9 29 0x5d2a4a9223fab6837b883caa9271784f6ced8ad911309f7b2ea885fc645e9c79bea11a7c818d4359c7ea9224eeec297e82a9d7f3ec7f45cf20613ee74e956cb5a8becbbe79483d6593ec8506ab79d5e65bd1f683695e9652d8e65ad8d9ca73f309d946c14d93f8cb3c589d7440a6a04fd2d9310511f23fae72b9f6dd18c9a3533ed972eb7ef185edbbf8c48b8370b583cb4e5caa5e5e74b9514e547d851fffda618ac95db26ec19cd15645b3d611209c7e3235d118d6a0102e86d4d5156a7358afcfd353ac4c635e1af1956a220d890b56f2809c7e4e1345f059b35f27fcb8553f57d5aa0d083127f7151a84de1909af1cca65270a27ee6a3521e88b64fb5795d7f1a84f6ccaa90d837217865f8f55e2a9e213358d4fe38c2ffcf8ab0c3118090b72ead8d5e48621bef586fa68b35e033cb2ff9d7b29f1d72ebc8297ecaf531b11fc97462b217d9758b3af380bcdba3fb6463a4861771bfceb5f9d7cb8172f18cf8b2eee7ea10d906436e4e57862864ebd57cd6191797d420fec7e1d381305eb31535b237888fe0357a7c975213cd931f27347aa973c6fdbdf)
(pk 9 25 0x99cbdc92db6035ceeb2e59ca37f2e76365a9c6a279b6f3b1c6a2780b9e37a7c9618ee9380f7cc714e4fbe6779b08c5a46393ed8655f4fee452fb77f067c8c58e44c76dbec2a22c2035fde4e6bd6533984ce72574b2e5a5e180c6adb09e9fce13823be9d7f90e3519c4eedbd57cf3b6a695f056337fce7d93c31b6f7cced33fdf47ed11a8ddcca4f1dff34e3f9fe3273405bf11713279978cfb115ce53b1bcec2cb0c4ab2bcee3f218f2b2bfae765abe734323fb8c2387a1927df1649e6f9cb095c279e6e78b8f3da452c7969a584f0a075ed909cea3b749f6d9539d6c4a73a9e86404625972f79a264fcf10bfcc43cb9b35213f19daafb6dfa6bf9a032b641938bda4554ebd2d4ed34a9c63da45d5dadd95e7e48bbb209e998f118bf7ca2b8d8e2306539c8555cc2734872a6f5fa391669a5757f2d2c3627077b50f45cfb0a4e642dcbabebd6519e9e0da9e43b2a5dd2831e6fb8a8bf31a9539d615831119f6cbc5f84d4e17decfc2ff3b9ab)))
(br 179
(pk 8 24 0xca224fcabfc2ac79cd1729a1edfbfcebb215d35bb2c2a2bb3f154b2af6422d7e43193d96f3ede1536f668827edbfc54b7811c6ee118bf965972ae9613fdbc23a62dedf98ee70c72a2e6b7fd7897ea615b84c8dd89e378d7b642f24b62dabd175fab9d96f0c73be2bf2b6cae4e9bf8415fe6542a2047f24f4fc0ca27333fec25c45fadaab62ec8b9fe4f56dbe7862a9d6d6ba7878765cf6583f7e99ff66d5176ee45d2c6b12c8f9cc2ae219c97ac6091ef5a6f779312580ab67229eebd79c268b2732d5896f72f02be68d5e49622248b0bc26dfb2cc64b2bd74ae917a8b7845889c8205d6fb7e2f7fab579d968b3a8d444275f09fdbc62de97bb21345c67f522e7e6f9385a9517bce43c6be6fa7ec4bdf6fb9eb)
(pk 9 31 0x5c8f5bf6eadef4ea7ec6f45fac0bb5b7b81cae2767de40a4e1cef997ffb25edf55e237a7a2ef77fabc870db1573b9e42f23bafafd3180f6cdd1bf729d2131afb8f11b9bcc6f74f9fb7ff5b6cff271acc0b513dedce6c5215795bbe918eb04d0c34f88ab784f0e89d44b3b9084e40b12d4408ae0e35a8ab6b9f6f657d7b952fa0a1b9aed356afff50963c3f316ff275fb0d78f05eb093ac56f4ae15a2102d7aea25aae9a119f3afdc6b6d49cbd070d6a2bd0903c41fa2e84f9343e84f8785d9487214f9411dd7380f6f657d53105846ac172b14e6b740388ec84cdde4d03f3d6fc72573cf59293b84e0dd9c271bdfa9613d944ec549a4615bd2ad3f4b8cec6036bcfcf26efa68b90caedfb0a9bc33ce584f426353db0c0e6b36c53224e13bfddbc0ba5a8175a69d04f9d3386e22d476ac28bbc32b83d27db33cf827c59455a84e7ee45f62f7cdf45f583613a98a6776fa8bad6f5b2e4adcf826459679d2c09f96c3af0b5751d58f03bbb80e775f9d66a35fbb35c8c2343db55121d945c771770d93f6eca14ca05d56d2c9d4fd6eeec45f0e74f3bf050ee6f036221fb6022a6aded8093ebbf5943eb6a13a101763df1cbc321da6cb6fc067f))))))))
(br 103
(br 151
(br 122
(pk 8 21 0xef6f9f679d91583f7e89221c1b6a45f91f63260ec8fd7db99cffda108e1124973be885622e354ae76fb0fa886f2beb9ea2b8e8e24bd544d91959184a6862f510cdc9eaf2e345d166b0a0adac7a0bae71ae8ec2b96c829c9525f8bff7b0aa47a87742f0e6bd72ed35a2d444585172c8970c892fb792a2a488f52fab613edfef3abe2b084b50564f2f109508d4845f654a2d8438286d70f11515b155f5ba0dbef364cfb0bfb5c643217fc5952d92c97e2a20b8dcf5cea2f3ede0bc2be615bf487d60d590882ff16b4638dacc7f95c8c8c9b645eff496130a18922ff2e313eb)
(pk 8 25 0x4e1d3a99c14d95353cae6bf6a0cdf1b45cfb71bbde63044f69af88c9c23f225f7cfdec973ab8b551028ed9cdfdd3cf78fb6fd58e71645ebb8d0972b2218a8e77d5fda5de219389ed745cb2ddff07a8b6742537984cbf7feca2ebfafadd57b8c55faef2cbb43d493904c86beb8c245ef6f514bebfd0f04f7cc2541875b364c3be39f4a8a61274d9dab9e2b279862ef6f35c792211aac9fb29490fd25e2738ab159ea45bc1379aee72e2d68c615fac97def04c22545ee309517b4cebefac5793b7c871117b61b74d68b07a4e6b1da1b8d72cb0e49e7f09c86af83eca93b589e5f8fbfd1ca2e7f9fcd9113777310b7d165345c7fd71de4e3e9931337ee5962085ed95145fc885b7d6422cee31912572df419cdbaaf77afe3f964fbf5))
(br 157
(br 162
(pk 7 19 0x609b5c2c1df0b08f0595ae37b2d0c233936bea24a452b7a774a9eada2d40b3176a6208a6ee278724660f934e8ad71a7d72f58d96bab6631d7aa4d245674f5b9182864e3bee8ebcacb1fc72d9514c5d31bc771eb1c47)
(br 122
(pk 6 19 0x790217220a3d639cc2453af2139ed9bd0e44688adb20adaadd5b277adfb1e8ad455e738b18adf1405751115add8aa2730aebfd415d2afef3cabffc116ca19384f51db2ca7f)
(pk 9 27 0xac043e8ed723d109dd7d24bbc8baf09fe444d2d9e78de22d0def9c45e57a08883b2a62f659b25669ad9a79ebe9aeafa12351b93b1645ff88df642b14131153d6ec4bef7f597a5e887293ff445d49aa2b762b2ebfa8440dba2fd166bbab28ea168e2add46815d7d96b23588eb97d66bfeb1cd222bda21d74a2c451a2b794d96fd3f79e41188172b1405bd49f515b692758ab731eb1521dc856ff26c9a556f285bae614c9d0d8a97ed7d2fd13ac572c7570ce4f5ce63f2c1492f3fe31558a0e97f86d8e6973ef34b5de58f35f0b2bd7e135c39671dae4a6c5844ab65c5bbc73a8a1f7ac658f55e45739869a8bf26cb5d96a6a8a7363abcd273f12bdbbcf32b77d46f073aef3b6ac73986d72e78e7675bacb57a2ccbf5bd3c88bebd93677473274575c39a29fb55a8ac17591375b3de1d7ca4d60d795fea22fe69a1ca2ef5379176569e793c2bcba25dc3d635a75eaff3d7f63781919b20e71127e949a650e64404545e5744f48cfb257f21ce75ba3a9dca3decfc65d777a7e935721cecb0b658f4ae7f1844fdcf0b2ba186b098bd454d05d4f15cfdb5216bb1d855df64ddc2be779e211bbb2cfcaed76cf928ef2c2d7c127)))
(br 174
(pk 6 22 0xad94f27af2455f79c36151902e88e155713ce5c46b2189513cacf37d085f6ca6eec88cbf733282b64338e21a795d05032fa862c9cdba83ff277a887e9653fcaff477)
(br 163
(pk 9 30 0x2791bfcc41751dbe4e0e8f3a2a9a22516ac23df5f4ab8c695fa2e1b105457193ab86ada9e0eaac5421e989d1a0e8aff8298d78afc39641b0d118e555cd92b28ace61031b2492710cea32c715b28a93b1e3f8f5cf09a5d43d7f1dc9e377831ac0cca139ac0dc7475ce57bf54ee33bba8a0b8ab65dd8ac0613e3995fbcf1d6f6bd31dd57be04c2f69a1d790f277cd7faac272b09dccc2590316467c88601b058f3998f87ce58831901b2d9403a3d12bd8e435709e2ace845f845a58af4d3ca31ff28a5403c62f3fc8207ea2d7cbd57d9415bd0f095ff4cfd608ebc868b8077c7a374eac9b082e98822f7f98f5b647f3983b9cdba2f156151d32b53b2cce22570c9c9be622f45c35a12fc27e551c5eb91adfe021405af24b137e0f4cd3a22d57395fa737f2cdf226732b75feb9c45967ff5)
(br 122
(pk 8 27 0x1563ec2f0beaff21ae18f455b23ef14363d5953a3743d82b717ab3451d42b2bfdb221fcf831658bea65b9cafc2840a43732e77a9bc3973cb237887fca35d3d652430ac6cc9ef9e704d0ba9453d6cafcab65418c9a1358bc83022c8fb5e2160c9a5145f738114f48c2165fe921be20a55d7cbd0579a8c5e84fd20ae19565fba97a544345117abd93495bfc3d4bd457d887b21f55f10529050aff84b7e0fac5793c7db9e46efadd08a9bba8e0a2fe8c45562b2734b2609a199444d75e0aa728b465cbad45f514dd68312c443758435ff13aeace675c5fc8af057f89e84af62579eae72bb43c149bcc541addc0b5c35cafdb27f)
(pk 8 26 0x8308a1898e691abd0de4e7ec9ddac8de23df53c36b743de7ae46913b444ea06657310ff47dd581faaca855fbfe7e9593945cb15eae9057a2f28e04d7df34c45fbe3d09ffd7380c5913ae771f88a2fe45f89a1aaf095e10db28327659cdfb5ce854c2221f2ae17d110c26ab7e88b0b5d9c64f086fffb64b2b238deadbcd742e35f128aea21534757d179da2a64c42eba2f29a9d085f7dab084fda34557d7e2fd0cae2fc8938c917f51c844035f83aefafd8590a0d7a3c8ef3234043f1bd0c43ff57ca095f208412a21fa9a4bc0adf84c45639df2b8aaac41fd00e8a6709eb))))))
(br 157
(pk 9 31 0x1eeb778e7b905b9f3e678284d32a1607699fbfc3b09e7f6ec50c79e467e89b6a4ea9727cee2b6381d6b5eb74a2814ac9e7e04d9f893762d5bab037139fad9e798c01dbf2bf04ebce7a7ce7ed8182b955b24bfd4bb657a235b80ce793adda2da5bf616994125c1313bfca6f7217901988c67f5c4f81c63e79a4acfdfe8b3ff5c638ead96a1db6dc4034ffec3b8fdf23b39adfaf4c73f7ece2af628e2b76d2d31dd736e5c96a350ec1dd4f73495c06b96fcc64ff6f9eb76d338bf6e713e714165fecb143e86dae45b618bb5f5baaf9099eff03b2f0a8a5c95bf492ef5eaddb49afb60af6c46d76945cfcc3bf35d8ce43586ce4d6f65138ed5e03227f9859428a6c56eceadf97a0601e98169ed24fed8573ff514c17a768bc36e2a29a9e711788938adbf7eda6139c50bc85727298ec85e56928bb62103d932d58c46d8a31fd01d16276901cfc31cb5e316dfa968bd5bb159d454297a711d9ac24bd034fb0b56defae39dba2d458c4e2a665ff2f7bcc22d29bfca09890827a59455fb1c4a0d59b5dd055ade460bf0b5580ce4c271df985eb9859612dfb5db04ade7642238e98293fae2d1cfea796c97ac73feb)
(br 137
(pk 5 13 0x6b3d44dcee3539ac726d9545bddc2ab62219)
(br 122
(pk 8 26 0x225184dab76b24847340dbaad989583711c1864a485126baf551c4426ada36f4a3d34ebf719e5ce842f7ae9af9cfaf45b8c21839f1386424becb40331656cbd56e194182e3906e36cb2d7ad2a7578c6395ed1c9fca3f6bffc1b2d3293973e61c8b4a82f27190eb5f32cb461d961620bcc14c5a5faf88645e54839f7ff5f7854bc765e6d2ad987fc7597e48970bce5fa32fac8abceb24b4b58e6a16389f7d9598ca3190ade8c915bffad9321d0f5b86484eb7d99f1633c59d9073cda44472424fecbf6f2197ff19169f212cbf6f524a8d2903968846c9f2771)
(pk 9 29 0x14a29972cae1342a34fcc72711030c8329f8ada4927545a8daec957c41b9044225a4e1957c92af6b8ec26f56b18b3cab123285073bcbce232828d92b317e88cab3ac96b8136ada4c4152444064e6b83b04d93ec92635cb240e43a97579c57f2d1dc6759056d7ab00fbc3251ee4ab0733ae2135fd946deaf3b6e30a819ca5c84dc757deb9dfb51bc99e0721e9ca29c956558545f58518c84c051d65054580cd6a72760b0bade472f557c877effc0a13b3c44877e86b67b9e2f653ec876d8ef7791589e7ec10145d1cfdb25c02e693ffd31c0dc6514d4132473c9e79edd6fc4ba1cff3f49dac670ef0590427a690621d9158bb6ed7c27792241e1145836e945cafdeb10787d7bc493f5e4d623c447bebc1df6ccf17b75b2727909cd7b26cae4acab67997f4d95924bd4c765af077c263d7589684e3c96d58abfc1472f56bc59842b0278557d692fd5e26cf93ffbcd782d7d7b8f22a4a11246dbf1d78564eb7d849c22377657611c73b5d72f764889ad7f7efa89cd92d719f)))))))))
(br 119
(br 157
(br 153
(br 170
(pk 8 28 0x514ec040e4321c755fe0bc31cb1e5176db509d5c2efc88ba3d6617b11737c64db580583f03b71d6c25e44f44d6dab1edd6fbf6d2e23089caedabce393ea78371397edd64d55e5eee24327d0e6d839ec3a33843dc4bf9f0169096fc1df0ab8e4399b0eef427dba233e3cf64b85d9bce61d8ee69a2face269571bb838aef661dd2dc7a0765514fc0bd3570c5b78ce30ddaeb272899f6c377ad8476d9c7cb326c3a938afee3975b6b8ec7987c9ec02c1f8de735eb8c87b885b0f707ebf53c40b09a974c1ed64c6a9fa2c02e6750927389bb3638fec7721c0f87)
(br 167
(pk 7 22 0x3e22b99e571f8d448e51a3849c45646b130e27db09cf4270907328d5a68d61693cd7b01ee327e4e2b38cf92e84f3f27e7756d36773f71998b78e757d8f5e852db4f84bf68d33b85bac16993fd25e99c3dda7123)
(br 173
(pk 8 31 0x510f9bbb63144ecc6b6dc59d429d2bea9e0dc40b33bac6a8e83f3e6f9da3467da36e2c4825a6562b64ed34746abf11b8f4a50f6eafd451d1db8cd62fc4d71148bd246d3ca7c17945fa1648af53a9badf653d4bf2362f6a462fc37117a4ea87d6cad8d9ea40b19f6c8dd8aad4297bb8bb6ebade48a42cc76923474eadf1bd059ac36a78379741d896db8c3667da0f1998b44f36ee21eba7a47714fc5ca339f86c7669b89e6dc56db9b)
(br 160
(pk 5 13 0x34d16df9fabb98faccc1f7b6de917d9ff69a43f6e652de0fe081dfb)
(br 77
(pk 5 16 0x63337b4fc6676020f07e3a33e36db05a66b61c548fdeedf)
(pk 9 32 0x6a12ad97e9f69bb8790b36a2decdc450e5b5399dc07b6af316db0102387f2e336719f114e4745b771e0483c26a2d7a738d31f871f02def20f65a2c6adf98d842690b1d80a523eae27e0f33b091fb8cd6664e1b7bb7c1b07eeb1384f1a330dda1efdab61ddd66309e34078fa935bfca6d44646cffc876ce3997726e8e7109e2909e56c1234ae8ef8a2bd31fb11b9e10eacc3bf5bc04257de5c6a8b34e6f15aec4e7ec166d4e28b158096f06e148de33dd35866ebc513b04563bb0cf10cc6e4d6d9364fdf23f04fa6c2ad837329dd1b441dbdb6a20f13cfc4fc246a8d4a537b50a58ff2878bb9c4562dec156da6c2fdfbe915dc2205badfa751dde4c9b8c24268ca4e7b51caec1098b468f8d4bf23f4d8c7b3afa7c53f1f874fc576e653369b0ab6878eece84e3b3dbaf7c663ec39a5bf3665331dc1b56f7e2cc90da7ef2c3b1e69addb85dc5669b711b3a87937c6e64fd8f0a57e0fb1e07bddbe1b35cfa9fde6ebf55a9d4dac3d1bb1e6d48c9d6754f17727f6e0de0bf619a777ce67edc55bed1a4cceaed9f947c852a7b055b08f7c5bce2d346e5f9ccfd4fd8f391cda9cc253f0ba4dd9709dd4df65c909fb55df158704e13aff6b74695))))))
(br 123
(br 97
(pk 9 27 0x553ac0f73ee72ae99964d34eddb3fb18e7e2707d49b95ae0707e2f1fce60f01e72ceb75557399dbf3af092da6d90bfc32a316e735a9e8dc4e9fc5c276cadfbc1cc925a92d4d377fd84dde9f90d4f719ecee09f657d16f3d84d563b9bbed86b08e23322bd45eabaeef0bf6595176901fb523777f18ce771ae4fb64f0e7eeb3b843932edf4c48eaaf5338fe9f867b1eb8764b6b84cce27b771bbb75547f33dbf2ee6112c4b7e9f9cd5476770c627b73bf4c77553d19f644fc9c5dd44257399c177b7bf624732676391dc4f6fc2ec3bb0e3b5fae2e9b519ceec56bc5de1863d72df4da5bf1fcd20f4fdb23b8bb891decc2505de099dc3b1246e73f0c8b61d321c0e0935c9d2ceb6d72dbf3d87e6ced8f84e11c7ab73ac6127aebc357cf634d75b51f0936e7a15f6f16fddbc313ff6e786c75f2e46697ec761bed3acebfdca1197605cfe0715feb3ddcec6d909f6ceb5b9bc77df)
(pk 8 29 0x39e24aab64490c4f09ed6df33b5c02d1d32b490576bbc2baa1ca1cddcc7279d6d6df51d82736c99d969645c4c0a7a33d7ca385bf4fc09ea2bce24763a584bb5890999c6b4937760aba6bf5a8ea2df2701fc98e44839cf60b4c7aaf81dec7b13b7c4f0d7ae717aa89bfb562b656e09f8e11db2c55b8f8df235ba4530bd9ae4e13d69f8241c2751e319dccab173b3b4f53b09abeef358b50389edf4fdbf3483cbc2781c7764d3f458bcf61596adfdb027b582db8d96433d87627d63d84e88e5166f9ec484f2f0381593dcf45d3feb6722cfedb63))
(br 117
(br 130
(pk 8 32 0x1ec3dd12bbdf2b2653c0a2e3deb90f6762b12750590efd9cce2adacb8081ba49d58f7b88c7a3786cfd13c6f0df933b5dbecc23513b198efda0523e577682951176fd45eeab778a87c8ccec2adb29384923678673d8e677718ef28c62e2b6bd5036f6623b275ae05aa437e89e378acce7f21fea33144ccd68e8c346e6213466049d62d5bdddc7e75288ea356d43ec3a35ea6d5ec4e5753a30c23b14e7ee18d5956059e33439b5339d82554e62328b3c1b558dce3e22823a27646e2384e13d5c74238d0e5eec4628709f5cbc5543e0dd8e8b719cc4f3389dc45ca311d77716fa776dd3cb3d9455b02c562f1d814cfdaf68c739a72c555399e55ccbc6fd3cb3995da043329f29275559333f3c0516f22b46e737e90cae27ed8ecef3f)
(pk 9 31 0x136122f8cd675cf11054d0c48d3f77b28e76e6b096b88dce6bf5bb917d3c727f7d13f3d0f75dbb8adf367093fdf939d66b9396f0f2d96fc6e4e6f810f7143d126b17b7e130ffb7862c3face3e193c40af9c878405be37939bfede6cefc5069ab9d5f0979f8b7ab8cec3fb21e873098e2a02f382d75fb35ebe612f21d4d35a7e133b13f1dab9fcdd3b82b5773cd7c1610092e17bb556e35e2c29faddaecbb239e15d509b388fc36d42b7eb156eada9adfabeca38eb88ce413cfe2c2b6088d8774f74fc46f3b9e53dc7ac39459dc0823b6d54527b7358090e7350f2dce516136fdd6af82e9fbc31dc7f66656d423fa88b23307ac77650f8fe0245fa9998456274c7116ee223b5fcd137eaa6797f4d603e55d139c47fa2c99fbae8b39ac727fb24313cd93d2bb746b9354b84e566cb5c26726baae08cfeadfdb0776b8ac09d4c9d53cfc4c7dd19cf4e3552300afa3bbcaaab9ef16514bc266b04e139e926c9cce27251f521c87870b73d66ad46f1da9e438fd667728cfcf35f1989117e7dd1ac1718d5d657638bc67847f7b))
(br 111
(pk 9 32 0x7afd45adc13a407cbbdbf6e9cd1f1cb2c9d03f1784ae2f23b18f7db7798fb79b6e5f7c2d58ea280595c5dbcedf0d90eba2bfed981345a9a05c9717621d2ee7819f4d1ff2a2fe8e596c2cd8245efcdfd318ff6eb439b60e31a8973e160b7eef7590e5e3ab4c7212f20753c5fc6c2c22c871760ee171bd3fc7f27539a693d22f2d993afdb0472577581c5e411b7e4d2c6f777b0d7c6fa8b2b1805bd46aa2b1c1fb0b2dff5b63937cbc1d18c0bf612dfb65827f51cdf574bf7b99e3551c17638bd85b04d35f02c3c2209d98e3c8fa2e1b09a1cca659fa2e177aa63274461b696b83e3ba8bdbc24861b621dff66924d4c37b9dd5c5f905cbb5a9ae0fcfd9e11a7e4ba6243a7ebc41ba0b7be521b5c375d6621e1495c1f3be56b83727f8a230d826ac9fa745fd57798abef733c3fba8d69e2b92e9d74ef9547753d3f77b5cbc69ef88731458297e37b3349783e7f43d578c09c7179d5deaaaba39fb694fcc2c71f8d173b1b16caec6aa3abbbf4263d6131ccf2c1704fad1704ef9a78c638d1bcfd3b81fa266f884a2e731ecfcecc204ab85020f)
(br 93
(pk 9 27 0x5d9b0b0e7376ecb156e6916f2322e3fd77137be8612facd96635efafa24e28cf09b27f61f5c1ad3c59d6d568b1a95b020ec6671ca8ef211c2946ee7bb505adc1754587610456e8cff68b8fe077136e34021473f26020995df0e5a98c05d4b8d289d9ac2d7ac86795166f70ad475f47acb19fb51c8ecef233631793c03e8dce61d7d330a30e2757c59f99544cb8f1ce733b74bf6fd3ce29b2460a699f9a4ecd91395cfe758af7427f73cb184f873480e4f8427158ffa61fdc6a8a25651273198fa6339ddbe51c27b92404e4d21c816fb4d8492269a594bb807013fb5c7769b2d852c4b6918c9f1e69f27bb9eabb661cc9d55bb4b1ee36598cab363b12f0ee8c74b6bb8c26f28712c4ec9bddbf515fa7363b75c63b31a6cdb209e69ad25374d85be4600e4e2b07ed7558fef267a8adb4d90f3f31b0924ae0f0fe16a3fb26fd6fda60bade88c6076d98516cb75751694fc9c63fd89f99ec9b5d6f44ee535e40f9b05a9dd6edf7ea9ac524d612769b2d2c6162b76fbc37bb2dfadf98de50ecc4b8b1290718598f174ccdfa8d2589efd87f6deb897bab765b7c9b0780f3b0af0fa8cd8e2b90edf65bd427ed43bb351289cb4c1e694beb1f)
(br 103
(pk 0 0 0x0)
(br 213
(pk 4 9 0x463b7913a8aeb6121c27079eb87)
(br 116
(pk 6 19 0x558efe44f1f38b31587739358ceae0fefb047adf8f6f43cce208b566ae9d57d609889e4e0e68838ce5eb9d47)
(br 201
(pk 6 33 0x664fdeedab16f6133a0b313aabbb044dc7edf47573a8e2f0113c86fdb0b21c0b9968a1e43924cf05311a8cf6b1bd7d1dc051a3f83c563903b0e7199cd91fabe71)
(br 207
(pk 7 21 0x26fe22bb15bb1c0f13b360abb9541d1a490a5c6c3807d54fd87516c9991f951d677fb3ac4e6b8ee0f61d1bbe2605d8407b3515155643b0e49974860a9241e435161c8fc72bebc90e3545d1c35f5)
(br 45
(pk 7 32 0x15556fd961b43c6f4fcd6afb4a0b6b89e2081e8b24bf63bb35f40ea382bfec4c176fafadd63c46a6b05f113d473189d4557d5d7aa89d82672437690e47e2f09e6643a354472fd60b2dbf07f1c4321d246f699ac132704cd4672f51ddaafafa47fd671)
(pk 9 27 0x763776b83d85e516270123f04f25db556c7f6659777cfc23f2745d7704fcf070e6f59c88ff7e005cd9468b4de556b7038ae6ccf45b0fb93fef2498856e2c7f2ffbc7766438c98ab37b784ba48cc8214afa6719cd8afac9b718c107eb1f89c48e260f0aab90e66763e73c4eceb5d85bf16f6e956cc6c47e662703a1936613b348d721d98f883cec7ceb1dec8ccfe261ffd4861bb8763e4307d9899c5243f85fd8fd57703b04a2662753f7b81d8a0f1f01ee35581c8787833c7c1ef2ef11abe4f36524e3623ac7e2c1f03c767f1bb87719ec8acc63e69ca2f234feed21613a4837aa6cfec23f2a724dfa88fd0c2b138d89cba08dd3d62f5bb5cd6027599cd80f2b7957ceb8b0ec9db23f98b0ef5135f4021177c2f23f02e0aafa0f719868808f9c55d3b38d88e4153b1ad5a384ef58ab564ec203d5705ba13b3c5bc04e7fa43b663934d5758c73b5533078ce132786ac407a1c673ba35858f4aea276dfbc80b4d8721dc7ede3e23f4309d5b1b0d7eb17b6a1b7a83ff6af8043b13358e487218bc8fcaca21509a3af757556adb14871f7abf67f0081726c2690e5751015f47cceafaba7647e16f43a386383ccc7d871ff7ce35a8f206e7))))))))))))
(br 133
(pk 8 40 0x16425b044f79c871c86dd7a4c42ef2d18c4ad471656fa6af8924b4c327449a35fd3f4ba87a356eca8b94cd68363ca3d7176add5b75cf21d8e2f6121b48e57f11b1496798a6c2dd25939062abfb3caf704d656e138db1220e84f44323aead46be86d8ab769e334c3353495bafa4ebf61b0ca7e61d6545ee0e9dc2cf5b099d8765a7ebe81cc6a2a3a5d7ec65d259a3075efea1d647cdc7ef8a9aa386405064b517961e6cc3bec6aa78637d864d6672badc777abca8d929fbcd8f298ac0ec396995e60782d8a61d1767d8ac28d6666760a890e2f2bb2c0e131a864411cb9779d36493edeae353da67f09c0ad7a31dd3f3ed4f3b)
(br 153
(br 127
(br 105
(pk 8 23 0x31d5ca9f83da6df608c6b239ec8cd17e46f1bf67608098c9c73516870f3541ec2c776fa1eaf9653ffd0ce274a516cb2b98db521e7e37b75bed92b071e9cdf3651cefc4f60b7da65521b18ce2c2cb39bc0799b4cb533779619d98a8ac2b3969a351607e1721b61904ae83ff219e7e55ca6311b4de5be59fd19dede31fb0416c5a9dbd30d7d57c568d0f93bb4872265a2c1483c2de4e03edc722b46abf4501fea1ef55ea67bccfc123e03df6b71bcea593dde487b2afcd9fa1583c0e2eeb77b9559a6d5f1bcb2d97ad1)
(pk 9 28 0x3084b055f33808ce2c6f6cbf4649df3f6fb2bdca75d31bb5e6aa121e99d5d5937cf359be9b52cb59e65bc0b27367bcd5b15b2df48595c5bcc666247cd9639acfb16f339410dbf5be59c12a8cf9f874fb1816233380f663e5941659773166fa334907ea8c11f15a0b629cdd4c1769258a674f15729d45667afaef53cb786cb7df32fe9ee76b3e7e05d4fcb7c10db14e6fd16f5f4df3e4e5b95df653f31a88c24ffaf6f3393ed61396f27f048716e112b5d2fddaf371f84b31dfc9450a84b376d379075dd888647ae78acc2d96516f66ec1773c3f2a87c1724afc9f504657309fb249088fb3026ab38366f0decddcfc5960d127a32a83bd45b96430d5d0745bd7d6290cea1b156f9249dc42ad1a971177bd582c6025921c776c8ad3f029f9d1d54fb1e67bbc921f11bb49f3e6b360a9f946f3ab2404e2ce60fe8a225e70f9cc03fa0fc4f176224399ccfc945df9b2710adbb46fd574a338f921954cf35924eaa786ca61f09318f5daf333b319bec1fa5c712cef9beca5bc9fc15f49f6c4fc82b70fb26438541e557ab7cb266a7b14fb7edee255f38b65164592e2edba22439b))
(br 115
(pk 9 28 0x5714ce3f6f94d8eba02390c8ae83f7e1bff2576f96f209c6ce71d7cbf0934add7f6dbd4fb2cbdc3ffb2bbb20c9dc33edf78d2296c8c6f2dfcb160c75abacede7505d2c865f1df33b8fdc40138a1b2f15951b9cc3e37a1e3b8177d8c6b2f76c9a40f19c6d262b12cb671c627205395fa3bb640fdf843f1f59c67ed8e2c4337d0e4b8cc657d636524a8a730fbbc325f8abdc72df8ee7d80feb61620965b2034e32f494762690e8658220b1c055fa264a2c86f9adfb1ea733791763183c4803fd58cf56667aa8e2fb0fbd2f3af80fc70cbceaee02df8823b965b213c866693432df8823babbb659717ba092bd315f7ab28a51b90e73463dfb647271e5be2208ee8d2fc327ecca62770efa669a1c7277e58736d4e2594a41bf1865165321b4eba07fba38d9dbf1b165de0ba9765ef843fda7ef3191cceef05d52ee78dfae99d5f31d2496366786396fc67a6735933ad8c3231fd14d603f6c565381091d91)
(br 130
(pk 8 31 0xadb49a71d0f4590e08e7c7cc7020ffabcc56cfb559f9f8adcfb4cde4fa8b4e9fbce612071e6e366a229c8e379d4bf768bb94f5767dfb75bc8d5b60757082a62470ee1f80e44c988da69c563ef08cc669d2a08f1f9d50fbd3a60ae3b2f7814e54fe8a69698934d0e13e3531afa733de546d54933cd3ea698ae3bd519f699e21f484bcd1afdb1e3e3af287c4f6fee623587df1938f58e139d8cc48e42b84871051a556249aae6ff799cab44aa454453a9541d3ef231db356fc918a49be1b29bf62a1943deea229d40eefb701ddff571)
(br 77
(pk 6 18 0x31f986d5d1dd1af54fcce6b6387c2a715fd9207f3f0f8ce773df1d822b1b3ee9fabbb04771599dad1b54875ba7d3ec55399e1f298acb22af34fd6e0dc776eb2d162df)
(pk 9 31 0xef09e7f8efd33c3e499f798ab484e76416ef0cd50de242769710ce91cfb656ec47971e30d5f14f97e31e7c54084a8f4c15e998d5432d34e27fde4fb8fa819d313916398d99627df6750f3d9a6ddb665a2a7cb71f2a8aafcb23c8476d96a2e37238ceae6352f3fae84376f58f54d327cb4c6f45b7db6d2e31d9ecdb9f2de88ceae771846765128b271c8adfa4d797ec59ae9d4ab7f0b7a8facc73b9fbc9117d655ae86f8c63617b04bc8ef4e5516595da5fbd4fb0fd3f3cf6a551b3bedc3f451c67738fdbde47aef1565b08b787b4663515748b7957c4eaed38a363515ec5909c4a9e98a64589fb53f06ebc58f5b924365ba2f285727ab3fee6204fa612bf813c9d8dd7bea786cc74813bfb66fec827f65928cdf12628ddee5909ccfb2557ea8fb7b8dbf3af4ddef579ed01744ef3a4336e13bcb641b9d54f37ede7dc59e9779cdea492fd6e9fb0546a7199de47ca3a7533cb2530f89e21e13af7c045667088932546a3b675b898945b2597edbadf2999eca9fbb43e011eedcf8719f8d3ca7ce2d687)))))
(br 101
(pk 8 33 0x32aab74863d07722c751d4605d5121a8e5d1c7eceb502ba8ebba02b3aaa7b173cfb51a2de4c56643b7ea2c4771fd941e352a83808eaaa3f7b6b54f1518d5acaa2b87007b2b3f789e660a5919d5ce4eff519a9e7f3e5381e27130ec48cded7a0ed8309808f44627cf8ee4fcfc6254edcadd5f598e5473da9d457a7699c1e3f8f8639899f6af4f603de350389e18f943b2c5fbe2ab1dea3ad98e7bceb1373c4424044f32b67ccfb2da42a5ec39ef4c1f53b1803e9fbe6de64b)
(br 161
(br 117
(br 130
(pk 8 23 0x15672e2f3133cbe85324ed73b302ef8b9d9a9a8857683f55bc8371161dfa736f9dc1193c695d30df4d62de3bbf61317a1b6c3b8a90cc51b4e0517bc9968b5c66d66bb293876e3540541b339bec6290422c4ab120961e7985cdae13158d47d8c8cf6c170738cfe83d31276709e768d1f0679688a73380e50c9dce446e5559f687a0d6e21b10743fde1e4be9fd405c96fb2aa814c556ad1a31ef7aabed77b)
(br 127
(pk 7 23 0xcf6e8dbf79198285dd19e7ab608466782e43be8fe332201afbf466ad5ac660abeac8ab1977c1655d1cdf80d1028f93adc77f2a28bd823579dede016a3b267340585a8abe2b5f47fa70469d95b679a31e8ce2f661592e8d3595c86538d6cd449c333dc987a71651dd8257c2053f984cdcd0feeec672753d2e829ac66a832223ba9ce483f5)
(br 102
(pk 8 25 0x6a1fab07eddbe1b3df2b7e431567aef6b85205c3721b135ca6d62baab62b252eb7d9553f4aeb757dbf21b65062784f58cf779d74ee5ddaaa5345d3ec32b71c8ad98788638fc66dc4f6fdde1545986f85d98d432eba300dd5cc933dbe54e6311b3ab33588ba1b056fb32ad5c1fbec2b9642b5dda865585d545611bae1ec2d5fc222e55ecb5c4f3ec36592acabc2ef5f5f34ab319a2e145170d530d18acd6ce146ab51d930aac2a0b05d5f5bf06d889d2a27457bd98c227b7fb21562431f614670f23158d40b55c5ede1ad771addf1a61c1)
(pk 9 30 0x1b2532a8e4c461d728bd6b73ec3a6481bd7abddb89af5f2ab5c1df52dd54b2ed1dc76d76afa9c04261f616bfe9d6abde3d4bb07f9fb6304c93b7e9adc4f3e984c0497009eaabf39465d36c9fc3ab88484db0ce688cb2ef1fd450fb5d920aaf80b7e6b0db2c18c6efdcb238eb8058a6c4c96787caa5338904d62c8a404d887f2554a7cad30ab8f78e3f710a3eaaed33df34291e8641b9c59471879b2a6388eeea76cf1613c8d8d9efaf82b383b8c7e6b05f738fec1347133a2e59eb08c1808495c7a09bbf3584be104ebf56308768c6139a454bb7cd63bb640546bc4323d0557df67b94dbeca1f5509779c0432151b84f0b66b7e8a8ee41f79d96f4d03b571b7aaab255625c177e8e545779ac243ea709b7e38f90165a21d90f833f80fcee7129afaf89ac45fb6f84a9a4373d463964ce69f6571eedb3195def53a8d967d5aab5d2eb9716a0a3546f97b))))
(br 113
(pk 8 30 0x18465d941d1a8edf6bbf5450168cea02d2a38fb2412d62b57c12aa7521d5f575d602196594cd6c92a9568c258ccea7b321c3e3189f7c43fa8510c37bd2f4a3df21c3609573aa9e67317146bbcd928b55ae8d6f951acd47122518194309ccd9654ce93443c15fbf477159fbbef881e0b6afa9e962becf4e1dcbc2376fb190eaa147760bbc454e8d75bd814a2d551d4e15028d31988ad823528e5e439559d5f35bbcaa97440ffed468d608ad5f3586cc627116f89866cec175be2a392c6aa76f8a76f951a98c2496a283cc55f519b)
(br 105
(br 127
(pk 8 30 0x4e631b51f1190c5ed213827563ea2916dae593b79ddc7a130454160dc8bf79cd3cd5a8cd37d33cabf3222b98d0ca8ef2f35f48287c8b627a7b303e0f3957c5643c563cd981f8eeae7cd2b1e8e457a346882cb2580fa203fc978563e6f85f9507d159304bf9d7c666343d4557d8f51a18514890ca93d5066c65ed9575931580b2c2f391387cfe37e55b199de4fb0f83c436b7b0b1e9e6a392cae7920841671c87c88cc9d5f15ba8f2ca390faafbf6cb51f307e2781d3f8157e1ff5)
(br 122
(pk 8 24 0x1507e0a17d5947f40792e65de9eacb3f85f4615027922736fc274511bcebebd5a41d21c22f25e39b06a21217d7cc2cfe03365e8e58c5517d17c455bea3313abe683f57c4f21c452c7a1a9890e2fae8c4ea867931bdc9c1dfacc42422871fbe41e786a5e89472c1c9cd137a116fd931eb2cc5e42eef3ca8c18722916cfe110984abee3f5179cbeb127297a31452212ef03c4ec6315ed74df436603c5ec2c411dc047aeb468fe1c9157c86ef7b)
(pk 8 25 0x644e0f3a848e547ac861c8e2ee01ecefd1e8e4bcebf21b0c8481b673f94563289389aba570aa58bf433c92f7ea896142f7b21c1f05cc61525d141f3f85d9e6c488977a79c9e02e91aea9e22ef1412be462a7fb86d8ff9ce8febd1899e0c2257fc9dc558f8c7ae11c7721c1e0ffecfb0e417d915ff207bd96e1f07cee0f91850eef3bf37e63072285db756a24327ca0504d0297b49dddb23bd5bf605c97501be5275a41427237ec6cb7f53f4a28bc36ce088aaba5fe457273c8915e8817e50d9dcbb8ae97b186d87e27978ceafae791e72b644f2f87d50eac446beb2d6ec91505b09a0a75b4add5f79c86279f64e577ec0f319922b5d237690ad7426aaafa1b9922a23ef854db622f117bb64871dc9620d1b3)))
(br 97
(br 154
(pk 8 26 0x4584e3f05bd074d61497ef2f719e4449d413be5589b0a8c558951b7e0e8644157402c14bcbd4b17e2f0988a1906aa27f7f5807e9a0b6b99e4b798f5de0a3aeaf7d89e44f1e82e3961a686717be2df95fac875f00f22d353424120f83fc8c55e6c12b9c36576fd0662c20f83e8825226ab3afa4ea6d4b84c4f61d92df0bde7e4f34487b631652b86c329162d75569ab64c054631df57dde03cbd7a31db517b)
(br 99
(pk 8 24 0x6747104171d3be4387de6677dc2224c463b203fbdca17625b4e1abeb08b3a9a3f8431fd06cac66b0c8889e1b07e392bb9e8dc87db37c15738de7d8e746e73675eed94190e5fd2e35cab645ab2c410bd9f0e75d116e1d0f4ca635505cb21fc22413a54b9846bfb976540a798a9c47a5db1188c54eac20864712436f910495659c202551f4c9b3a8a194b02e6302ea099cfe07d54e5e8a55dac982e1c9c222f21882d908875ec14ba1bec88825b9e916c3e94116a61c4d4bbcd7a02175127095ce438bd859630b9a1379c02d3c5935121c4338addbeca0a412892ef4224e07e2517eb0248bd84e7fd3)
(br 55
(pk 7 25 0x2dc541bb484d5564cbdf721fc7e25d58b7992174c477deaab245a83aad486bf17a4ecf2f4e2c97baad4c67ab97b960ffec67f92f4ab38952dd0da4c4112189f297b567db48c74c2d6b557d7e5e9bb95d5f2cfc7ac2708654bf21c4fbd01db09cda955bb494e88415166c0a533133c1755a87c53ab7bbd81752ec2df2f)
(pk 9 27 0xb9f1449c54d6d95cdddc7e6b938090e6b8d8549e057514ccf4dbbc88bf4de957c38baa18623ef605b716e249602c98a88ef8f764cd62457437999e33826e70a2a951332a3794824b53accf361e1f58fe268862c3fad6ec34504cbc43697501e83110b5b7628ae49a633e11b318cfb66985f85ecd3178aef857c2e3fb15c11d3eb3aef536676d98df60f897fbc393608a6d54a8bdea53622afad204cf2ddd3c68ac9bce016afa89c487188b7a116b04e9e2e18bc8976beb4f597a7f3cdec2682dec9879e4a9ae0f10ece0b7e5d342ae23785befadf28db85d9ec2edb1fcdf82e45ff5b679c9e05c8b0938451b84d6782aa6bcc3fe66c482fa66bb3abe02f389e192bb2c296cbbc5e0485dbe2ffd7c42a0f61c8704e13289c154d65b0edf2bdb88b770de4bdd296179acf51c8a0a74d84113915e60a4e244bc39b3de61a245b3dc4d7d8b7052717b29a696698544c777530f90ea3d663decca4f3f4269ec96fb09f6c134f7be7107c5f894d9c427db04da2139fd5a829365e0fbd92ce4526f493631f90e11a28f344adda4e23f97e4dd13db6de44397e5a99e0a8b6698522f31ecb1b8292c26bab1ab))))
(pk 8 31 0xadac5e1b0f87a2b1970f3c45451798689beb28bb4c5f84423fab9cbf513f4bc3f56f8f58ce369663791ac4c31b7f9e4b9b0d696df31ed8d7358bd3613a2323ac97562f388e3be3bbe2237ec3e43be68d626c2db4d83d95d61b3aea88d9637b0bdf4d8f1f1eb516f4444f1e9d6d6c938fc4c22ce51df9c471575182e6333c0f6d9c86109e1f547e4733dd6f03d2da6a2b28d405bf1c865964398dd62f796484d0c71f97aaa8b9cd06026b4b7c5845bf4c8322bc455a22949a0eb5d944f7903d966333ace69e4bf65e89b6fd4d3517b)))))
(br 151
(pk 8 34 0x10e21dd65e11b5a788374603d5c547af29344f3ced86a4ed868b218fb77bdc45beeac0b7b62de6492e8dc3cb7be9067f06d559e0d83a3fb255429e546a5da6c939ef21743d07a0c87db8cfae3ed54b356179c45975291184d07506b733efa699fd16542763bc8ce7677f5c5c8bd3d997d18acd6edb6c87bcf0a91a35d64e2f1b6cd5c51b3f753cbf1a90fba0bb3c6ac3655baa2d9957d6f18fc750b6c77ba35b0c8713c5dbdb3ba559c849ac332ed5d1376eb7a341d4f17b91845e78b3aa33a7a8e2f2fc6a3b2243fd67d364b61dbed2bd)
(br 115
(pk 7 22 0x34cc6db2bbc9a744368b79d8ec2d5d3590ea382d9a67769bc8bb25b1cd755f353f574131f0a7afec6ad69de4e6a9a8b69b334fd416c51e9d0caa11db17a8ed21def04f9e34e9de4481c6a53)
(br 179
(pk 6 19 0x15d2fab2a437b856fa1ba71dd9a8e43b0a9e29c2d4a85bc4d560eb31a6554f2f6156bbe2583c7b5fbd58e6b)
(br 167
(pk 8 34 0xab29ca7590d9ef7f0ef853f62bd158fe650a7916131f1f95655ea5f8af5a98fc77ba1e2f2d366573dbd8d82ad4222684e5dc7242d4d21b089815f2bea9e7da7e3bb9e11f756adb66cea3b119bd9be7f158657af364fbc9f8d18dcf6f8acef3d5771057a223f9d84ffbc9d9329a8cc63d33af5e6eb6b0ed5d0ec899882a3865b653038d46346f75ebcdd61f19ef6c9a9c1e0620f1d8f69d85b090b35a9a51e8cfbacf62086753d8b6c7ac998cd63b2213f9f0795828c67f5ebccbd5f0a3f78493b8fd463f81edf613a94c3ee7a585fa8a664e078bc32a37b9b7970e15d9)
(br 103
(pk 6 28 0x4f1663d1f45f7b741fe3f56af9af88bd82078ac23a74e3951c1174ecb63f78f83a46f573c0ec2eb79a8c24a675)
(br 193
(pk 7 27 0x5483d36153c413d89e1f2988c0f33b1cd3650baadbd16e3f56cf6ccbf7a90ec735b082db24a7b8fccc671897613fe8c5ac0dc1ea7b292e951fce6e5eb50548c3607a9edd1c85d0c8c7d42b83dee7c0a5daf2c9b4d98ec13cfee9ec3ee7e9c13b1078b2b7c789fab3f94e0ba975d6f1d953753f2dc563bcf808ab251a7ba28f8461bc383abdef6b8750d8ed92ca5362140e12f3)
(br 93
(pk 5 11 0x13e0f66c245e1c7a558cf45e76c226b61c9c9feb218cded8e3b)
(br 85
(pk 6 19 0x4182acca24363bd55654bf56d5d53c1d1fd9cf80f1dbd8c64f14e0fd36218c599c447f6dbec620ad3b91c174620f5151b3e7d8cf64d6f5835f423ab673ca6ce1c66157af3)
(br 91
(pk 6 21 0x3bfb444a65128eac5da7e532762a795c62ef734049e21d28da6871eb3199d947d4333eeb61d7af3)
(br 77
(pk 2 1 0x8733)
(br 117
(pk 9 34 0xcdde43ab62b1145dbac73743bb361d936b06df6bbd58f1e7bcb2e31f61b3f9f921bb099925bcabbf88c3656a1b5fd6427df29f4cabeb78e7bc13574377695aafd4f10eea19e7522dfa0d8ea6a89cd3be2cae3b3b8ab037ae84fbceaad97e3bee877be8c776f43c47f55afa2a7579c2a8d9823de43cf54f609cd1d8fea31cbacaef60362acc27ab3df78ceeaa7b0546be992142727b7c765750e2bc23ccffd589d66c98f7b1f1a0508bb7bd875f5fb55b5c7f3bcab7c1e22c9747244bf10c9c2317137645f5bc66766ef6bd588fe31079f6768508ead9cd87ca36d9b65450f4fcce14ae197e07a9e3f8ece6b7469f6a6099de19ed7a9def3b68bb1e77e1cc3b98ed0c7cb750f177db6fadc2ce3bb446df39b2b760c878eed913ad956d6f16a6b6c597bc7f79db4f09d46c7e1c760a07b317f7d0cc53a75bb56eb780b27de1903ce6b860ac397e54ea2ad99fca31ad71f)
(pk 7 33 0xb865f27eb184eb6f1fab7e9573c68a20bcebf8eecc87ef3d86cea2b0a855468309fbe8ac2c1f208feae9ec57a60a75dea3bd99c88b9113d470986d7e126b2afaa5d9bcb057f0d8e7bc776b8adeace1fe9e51f98f68669bbc281e3b6108ba72cab506e73596572198c29d8e8a208de05c9ddaad82a0b6990ca8a7d3bdb0b3df3be34efc73285b)))))))))))))))))
(br 154
(br 157
(br 123
(br 130
(pk 7 32 0x3742b946feb51177333b139fa2c449f85375b5c979d9d3abddbf0194c7ac32932f7636ae3ebc2c8403aaccdef291ceeec6f6d715fb3096f1b58dd16c7c1199d6a355560a920e5ee1e45b1da45e6b0955b8c927b71f81ddf8f0266b949228bba2ddda373aaadde22422747d8f31ffb6eef8cd9e13f7ba236248e79de501d78cb557b07ccf469ec062b3a9d8ab99bb17)
(br 121
(pk 6 19 0x3092d6e751ae96726b63ae76fa2c5b8196854bf779094c269d47337b5c42cf9fd6bf4cc45daf848bece14682d8df16612b35d9eaf955e727917be01a48ec6be14b30b5b8c253feb)
(pk 9 38 0x7e83ea1d3f3dbe2c9a9aa38536733c880f968b60b6c43925a5be505d68bad22e8892ad031a6cb4b33e382d59c4c1eab525b6a2b1dac01d9d5ac98d524c9f184c27edaba7b4580d8e43d79a6fd33978af4363896ce8b01bc31c8d708aba7ee5134f2ceadf1553424262782e4345cab3f5adfaa60b84e2e67658e41f81fcbeee420a45f14cb6e5b94c1feb9ce5531bcd6122ee24707e13512122faec533add97fb2371dbce4a91722ea2891dade37b9eaf93c6ba74538ba89ace6b2dbb9ae1ce55b9ad44e6b2d9bb11c7edbaf0d547d22945053084c7c4f57f6a63d85e184c4eebef96f3feb187653f5b84733882a21b6796e7a73d8f22f65ccc78bb838cf39e720fe9d79d611670184c4fe334dfa5cf176fa2ebc345bd8124353db661a6e1bad54739aee66bc5ca7b0eca58d53f7b9588b1cbe6b8d99b294a1ec7b76ab146f7e86cebb73aaacc7df37d229bbb0b60b6aae9cc675e9fa8e6b1ebce0717945ed1a2b6dab4b4c139e39e584c36d704e7e14adc5a1783bcea3b04459c061ab7d4760b2facdf6b3095b8d5a763142263e9b159bbab51c54cf21169915fa0b7e1658499c8728c8e8dfad5e9f9ad5bbf)))
(br 153
(br 170
(pk 9 34 0xfbd8e7551a79c394f2b95161ab78f2455977bbb3afda1e75274565798eafad2bd0c0466cee3758ddd5fe4c3e083bafa23a8afe66cdd30e1cac4b6e61d47151d80d4f15e8f68aded378c766c3cfc31e7b675b31dee16c9345d12e254256d451fadb34698f87658dfc6fe1d689e3d15873848dd9c4eebb19db807c7c2d8261d5c5bf5f90cf05b0e8d7b8bdaede1b0b2b92e31e38735b087ccf5e61c486f12f3e1c810d32b5aaf61657609ad3f475dfc6879bb4466c71bcaea20679731284af6699bb6f37161477423b3178adde7507edcce33f18520ddee8d28bd9856e765bcd9ba546f79185cd9e1f912e57339dbc563b732deb41c80fbd67b390477593add575df5ba6f2d7657b98e736cc761499c73c2cdfe08af1e198aa743ec78e44e93c9464bdd9a88944f9fe90862195b66121fabc46b4047633a273158249e7bdb)
(br 182
(pk 9 32 0x62adce6cdfb1cd9b2ba2c3253545bd1a47e3e1b1519a53be33623cd3d5aeb01bf6072355af2670888e5329e0e6d62c35c17ed0f1f0d8cf7c55da4694d5aaf6214f731f8b0f1e3db1ebc4d667075fb4755b4686d4f6fa1e2a49a106c678f17b048fcd63b219b59b5131f54ad5553d458d34730fab6690e837656cab0e42dbe87f785fb0eab72e9f57d539fb8e68b19236dd39e923f24c769b75a8830d9d85a1f3f31e9b47592ed358a95c4f1c9094d1aad9cd6f9890d5416a21f0d9abd1a7b4fd68ccec39032b52633a3b621bafbb1cf9709a1874f46eda81369ec467db129abee02c936aa794f94a8d5a2caa54736da2db546e3c5bcc78e91a84db469ce1e513b0e65767a403bcbbbbaa434d80b251d69152aabb6a428b1b29bfb36c8bda9cd4c0eaad4f29ef8f7870f6dbab5b12643de7ec576171f9e7f7773cce078dc577319cec579f38fdeee071dd795f0f18eae8ba0b9bba7ccfe545b63e0f)
(pk 9 34 0x3dea8392776a13bbbe19cb959faa99d99d69b2792281bca4b76607b6a0dde516148ac6c914555da6c2628d16fd21098a8b971e84f0255cb34b39a7ccfce5d5d4fab29803eaca6c5ee29bdd37a47ceec764a7490a3a621cf580de463b513a73b4f14dd615e21b43deeef1cd78da8e73da1f566753c85dd8a86d6e2bd57b83623abf0b0370d93fd287a9e530f9160de94215379a40fc557e48c529aac8ff4a9e2ac3a1ebc4ce1b217797f5b7ec15adc0f12e8d3d88abdbac2adb4c73bbf4b991bb090b21a1edd29ab62b786ab30c6d4a207eeadd1ba7e7e62ce97e45c3c5425a78371d27f8a6d7dc9f8d61ca6fdab67377abfb4948ceb55e11de4dddee675e2ef64bb587c793ec7a1eed7ed5f08ec3bdf040e763c0f69bad989e8d79178864a27437364f194e901e560da6c0f2231e256c5dd2eec45e582fdbacae25e2c25b703b4561f7c55799f98a6c068dd56537b93fed46a1eaf19e880b0e7b56d8fdb)))
(br 117
(br 130
(pk 8 30 0x1b60d9cc4367f919c0a8cfc397aaceedc731c7c73d88a99e25dd27e1b1533a89adeae28ed8ed160339adf95d9bb01698e76d715fb63d849224d78f6e32355de6a9ac8717a3a279cd6082b08e50c571586af84f2bcfc2463b9dce29c5886238063e5785c3ceaef69f95fe4e682e8b3589e390915db1e1f1b3866ce76639826779cc72f08eaaaf0471be79092406d36179a219de5363b01cfc84e65760b0bbcf6af24b1e0728440667bc87c03733ce290a2dbf27eaec2af7ed8f24959e43e278951a8b01bf4f256d343db5474f639312b817080abdbac7bf717)
(br 116
(pk 7 29 0x725c30115469fa27e4e6b1cf25e21ee80fd9aba8e5782e397ee1cad123b2bfc349a67ae70521d5a55224339eaec79cfaf07ed752e7e85d9b64227261fc80a8ece6382e0c6b59a195c93018b0e4cedd66ed16df2b70b7910ebc3e80bf5acf382278e7f96f99d5627b14ac1573c23297baae527f456c8cfaeceb6aaf35cace7a745bcf6dd33a2358738e2b03)
(pk 9 27 0x2b765be3b5587d96bd367b1fadd11af023de38af028582633d9f59268d0a75f8720b0ce24cb058440db38f3b7acb997bc49d1cd3c51c8e5466efab1dd50edd9af37832b345f1e49b7efa55331dbb4ad4999f1c675aa3588058e4376a349361ebe557933b0e560d929fa0284d70aa29f815eb24bf6b73afce949286d94e673f1c25e36b84b5584ab5e420950ec2f6796d7142f2bb0d34315f5d58aca75b643673216d7675e4a0d508f1872f661a6abead5cb80b32b5579570e028d6b0564a673b06c57aa79db50c369bcb16e9a6dd5534c47d96295728083f1a35be7e3c917ba3ee79db2337b1afeeca9fd161c0336498cd887bec9d54c25d8802a69ff6a2e67bbc6665eb24ccf3dc0bc9ec7d70c3ac7ceb05c68cd0c751b6ff767bb64de3104749b0ee5d0f39a2ed35f487817ec53f71267555afa63d9e3e569998e6602733f13c36c5030d445bcae56fee842e7e531cdefda9487c3aece3ced0a5efae24d44cddb7d3b46d8a7b94c8dc7f29b556886cc4a7b4db8d8985afbe4424d4d44ed25038b)))
(br 171
(br 81
(br 179
(pk 8 25 0x25752ded4c4baa1cb380689566c27452afb1c736fa121059fac69cd9a8fdb15ae1365f5bcf196fee30a59d98e135a32696ea13c762de94a2e8d7b8496fcf3743f6fbf64a47e735f54d8f313cebf0744a217549d3a970cab244b3a9ece78a45b2d1105db92430d4d1527592c788e63b0825fade55fa6255f77cb70e75fd6cbeb29be5f9ed8f5bc6d58bd62513c73b6ce7ee550749d3992d96adbf7b231f7ddd1d4eb4eb1e736ade2a533df8daedb60325a6d44f7ae47ecc730edebfca2aa21362873650c32b8476d5993ad76278ad36c3a35465d6e8ce761d928ad1cfbbef3f)
(pk 9 29 0x6613c77ee4168d3ac8bb7f743c047603c27ba52e6759cf9e19bad449649b2557c8a029b01b9ea6af0ebf7b7d3364c5545debb3dcd967ba718cf5dbafdb64c3447642d5e8d014d92deceb5531c5650491fb8d368b0e48fcc2ce33e58566d9b6187ac723f2ec47eab1a3312edf818ec0356999c7877b19cd34b2b096ccc17b568afc9849d33812358580e147423b044bd3caab3aa6ccef756c31dadb8ceb4daa452ac8bd5c5314553a6791f92961d7ebc7916c79ba1fa1e5593c929492812658f371eb49bafc78c6b6650275958cedcae2bf912ef95a22d899e8e8ed558aad7573d967e6527e33ca67a8a2d8767195874592f1fc8ac9fa4c670239fe43f0c5cf2b8af1c058bbe330331f744fdb36a6ee2bf62a73261d51ec76a24ffc8e4db0332cc7575105cb794f1b53b24ccc06c97ec0e96f19ab91d9b5523f8dd5673f14647ebca46ecf27e2a9d09edd69b09262e0f))
(br 111
(pk 8 26 0x1c6f91c254f57c5a82bbc874b33c2208675feedb1886de3d4dca57e969b9e4a7dccf023d0cc2e0a2403ed9999e9fb9e571eabe9663f2c4b57f0f90afd2f7ae95dbf1a84a9e0bc6018b13fcb3770bd376d45718d4ae42db20161f585b9ec13cefcdfc5b2ccf0336039b78eea053b0ecc1db04d7d138fac9f8e6af01b6cae331345a354585858ccb5ca75892b765d4f05cd2c7aac537ec8dc1db0c30c438946b4bbc7671c3c665a9822ee1d237aa36bd6dbc7e534a771c439d676b2e63d50ec2e3d0a54f03b8d17f133caaeb497ba2e0f067c586356fd4f1238816310765e395d1a3b24839cbaf61dd68bad0ddcbd28b25)
(br 75
(pk 8 34 0x17d19fbb08085267469d7ee3d79d99cd82577907a5ab3b26e5c293ad260719819eea68d3dc930224c4c582867ef546fcf359d3585b0e47e336946a2dee47ea35e5128e391f809d9d6565b99aa81d4533c14c40fcac9438f48afac063b15f7b9ccce2b6ade8dd2cdda9e49d695bb20733e7e45d6a7edf93763d79515145db1e6764c870389429552482b1570d5aa34260e8ec311db346853a54f57b0e47eea2b6cceb6584a2675d2330167348ef1e6cf7628b78aefdca7585d966d4ed85b04ebc7a1e00d5dcc631719d780744eb6731c26d267aa924873319e1338f4c8acb5145d5e47e879cce4d24a0f)
(br 93
(pk 8 29 0x33d2576fdc6c391fa6d4405c4c3d6932b4a5b2d36dfbf4ad9db1e6fe2eb35171b0e27b3866aa9f82e576fc48ec38ef489ea0826036fc08c9998ad4f16a6bb3dba27b7c6669998bba9aab6d73d782a5b2c931240dbf2ba9a720ec23fc733a880d988fd44e7499e0b8419cbbdb5349361dc62b3485b2bb085606424dfe930f1e03e456ca56efd57a8b7e6135f6db242ced34fc4f01468adc647ec3fb807ca43a5aab1c854536e6c76691e90e1f4729b66ce73c5dc56b74fd8fd763356fb95a1f8dbcaae15feb744f535be24c9784c206df9474c9706766a247fa5a6f2c2ccf0501f59ee4b8b0b72b0af655f569989edfd20a07f164a3ace4e6db7932d13ad5c45eeb1e495599ce60a9d0ee6c46cfc93171299e0f)
(pk 8 33 0x855e6639041794a592a2c56b81dc6562c43be3ad9e54fc33b3aa6c92875ecc581020e15bb75b512b1d96f2e3f2b8e599cc16dfac6ed47474eb514695d2c7a4ff0e12f18d5bcedecc96c3b2d1b5a57dee8b439ee494690f5e212b0184a9b6fa52ad79dae1eb3236bd8e64f042d42c30115535c6f0cf0f0987e277a4ad79299c8eb86d86028d61d3f5112bac934dd3cfd2bb1ccf6cb5d8a43bc36766934a08c8ea6b04e69e70b9cf0729aba33024989e19d9b9e8d33c43ebb19a1f2158052ce47967be2bee8938b1278737cf55e33d101ed8cc73585bfe195d82498f4cbb63903aac8fccb2bbcf188fe8894ca066bb8b99e0f)))))
(br 111
(br 207
(pk 8 26 0x13be98a5d45d16d373dba31ab35c2acb98f59736dcdbabee91d8dbd7a79aecf35d24db63b6ac7aac84778a14f1edc53c8f78ae07248db3088c2a2f7d969a2ff663d58cce77798a9e1b62e5856e917b65ee1c8bb0398ffa3d659108c58374455f0c94ae55b3caa42d23b6e95db507b361e7e057c73952efdb2dfaaf62b0b3515874d88716d3128cedde45fbe29a2d3f73d0f53dee1ce145d82fd278efc0e31ee7db08cd9b6263672c958703c66df4da1eb769bdd16c2d876fc0f6160d78db63914581ec3a34bd442e2b44fac07b1f47)
(br 213
(pk 7 23 0x30d79b25ce19d7b0b61f4a88b5c26ee37986beeb69fedde7eca6d507988af3f6d8a2a6076663d2ee59272b1453f899ead9b36eef32c3cdbc55aa24eb156ecccf9f9a7d602d94de54fcbf5177b741baac2962ab66ea756fa402f22b6dcfce92e80c3caa62b139bbd5b6933c22806767b8029d06fa55b63c763675b64cf19f8ffd9e40724b330814deb91)
(pk 9 27 0x3c81e052ba2e8780dd6f229629a6fa678cc09e94b5175a5d49038ce83d0e0119ecd3433df79d7252c4014398c5894b331fe544e6d9db367dcd3553f4fe5d16f25a1e8dc0eab6298f54d2aae642ccf10d25fb18fcbbe4ba364e9a6dc6fa7f7dd705fe3e933d55fb25b6190b2490c0fb255ad9be9f96e9d027bf59115ecc73b4d5af23ce38e47a070133d5b00d59b36e014e917595a175c3116e7e4dc589d07996f0d172753f03c23d65721b108ed8afca1c83c23b6cb7c79875c079bd169b15fc823928d37d6be1f7c48bc4220fca9f8929d21679d7237cb399086c2775f1e6bd5b8c63de36ca64eb5c86ab779146b970521aa0483fac46fbe42490218ec50a4e888dfbec79bfae87aaddeab5b18b3cefb7195568d56d36446f73dbaa225d901eb709bb09a42c4496d76ce5fd8db5681c88cd0e492742205d62b78fc6ad7de9e3b)))
(br 189
(br 87
(pk 9 44 0x28b336eaa8e2b248e485da0b62edba22c7a3a9fa9852da8561b05de2b63c9151aceadd9339ad904d69778ade67b3ac9b04442e073a8f472cb2ba893f33779d4ae14add9d5edd55093b624f25e964a4cccf19eea33c2a38bd1a1cd13584f58f2cc66c2a5c828eb0456a38531669c391f929511c8f59649158eb36c7a4c112751ba7eb76d405b2c799e33d9fadbac17e91fa3aa6abc57ee19eaace47e6611575b89257d76d4d267b23d659ef4d19d79d9b68d3ace4877c7bcfcebd96f86d4babcde331df85ee37b5da1fb24de290926730dabd1ba7fbf718aaa6ad9cdde2af1edb6599d1d3b7ec85aa10d8736e33d736dac0e55651bd6e42d7597105b66bd6ca0b7eed35a3a5e8d0915856aa5577b2eda4c227610f651ad7af36aaa3aec8976fd96eb15a2c240ecf0cf4b658ac16c24936da4b7c222d4cedab6c564171614a3af732a4995ac6624a0b8cf0f7d5fa49fbddaed267c3d684a76ba4728b34c5d8f5b8cfb4d9aa2bb3c92df609285564c6f9436bcfeb33a75de61d9e39ce68b9c75b22e4a19e545db533cecaa5bd0f63cca85fb31edb71ef8da928d9ee3b095124ce6920f)
(pk 8 29 0x3c8cfa4536649b2653cbc6a5fe3dda570cd4f495a6f35df3cd233d9f5bcb8c7661a29b4ff64c2eb8b7b8760f1b696e369addeed761c384ee1c672916f46e1b64a2d5b76917c7adc0f252fa3b613afb415b3fd3b56bafa48a67b36755e1cffb16f56d0f30f8a8dd4f2526762ab62de8dd0f2161f6d6e1461f286c85da2524555a9e8dd6e8ddf04f6133c78376b895a4d2c7efab524c6a3b03dee927eca7844edf177bbab653ca56a84ae39c56730bfb86dd2116f0531715b092299344edec3e91251b2932e298a1429e939cfcf772746c6605dab53c85059cdc6c3fb8c7ec92d5))
(pk 8 26 0xd27232387b738bbd7b2cafc269d114f4ebddc23a8a2f551651d5d2c932bcceccd3d69b32bf60f007a66f04fd9251d60f9f8069b45f912f6d5a63ddadd43d362fdb24db4d5ca250ccde739f8e68ba2d553fab011974fec148acd2053a65ad95597143615f655bb72a99e9b675e454fc363791fa8eb8eb4ba4e86d6fa40524cb33b7ead51af31c9d61dbad70189e2b792bbdb26caed8707911fb956e1b2df1ec225abab5e5b6ce98fd736fc3314de69cd9a4977c276b4c5eb21c051a8bf7)))))))
(br 133
(br 186
(pk 5 18 0xae99b0e93ec6742a2213b1f19e9c94eb964368b83e4ea48bf6261dd30f9231ab)
(br 174
(pk 5 17 0x2679494f2e92161331d8acb29ba8e65671d977b8f40e6265ed558f95ab21b)
(pk 9 42 0x18ab616b6a4e92295c42e669dbb155f61518fb1f6a7abab612949cc9d09d7de9b31ce909997cca661c44949d645969865733db89e09dd3d385471aa8c0e1353439af252a675968ea921909dd3c531d2922c557d99fbb719f939b8d5e9864231fad5e4239079c66703cb44b190ea14abf5b79dc8ee5d471a8cf4e6d7cc758d052044b070b58ee301c38d3d3363b00fa7a52c54d8edfadf99de19ccaef2a6abe02c389807f5a8a9c235ae30124b0b5786582f22da3ca090c809cd872b067941f5653b0fee3e3f65a75d39bc0e529d2fd16a618accef20709a4455584bc2949bba9c76b9c28c88971ded424e669d7d6bf41c9cdda847538ed7383ca3f267caad8d2a6922b4e61e39d9d34ccffb2bde5d78a3e2148a4ee3d7f075bcbce4383762fe4753d44547587c7861ab6ed73d4d72eaf8092433af53caf75f62e69e49e629ca94d8402acc8ab7d62ee9b61d82a69cc7af256f2f4c25471f1a8a7e6a319b3b274abc79f5b240546cb6fcceafbb44c1f09099f684322d3cd2564ad34b4c6ae343d4476f0d9a8c39956ee1cb28e864d356491cb1e1329bcc6c2bb2bacd34d0c908faac26986c2ddac91bd7d45c56f7d7)))
(br 153
(br 127
(br 170
(pk 8 31 0x8b2b394fa673971e21aba7eed2bfdd4551c3263e8eb4e67b84f676553fc8cf1c43022bce6ed2ad6333795e10c8b30fa7eed7bb1c072466c20fd260ad6d82da88653acf993a56d5c05dd9cd5e070fa8e2c6663f4dcf10f2aabdddaf2a3a688d79bbd5a87dda8b67af8495e57d6cf876d19ad4f6fd5e46bdd5ca2e1636b5ef7a705ac17175a12730157f740fbbac20212732b68c1fbcb9e5605df9015fc2592dd11af29cabcd3f45cd8f722a6abeed25116aff301c7cdd9f917da02570319485d795e5e659f2bebe149d5ecc795a07e131755f283945dc06b9cae657d8ce3e5375d8cfb443a2a4d1adfe49d2b49d9f8de3c3677300e970f5ec7bc1014d8ac4fdb)
(br 184
(pk 6 21 0x7d7f16af0c809f6af8ae7c39b95788370dd398f0326d4c03da1f372acb8974a47cae257f04bcd6c862f2b792f30eef84ae75778bd921b398375e3ee2adf)
(pk 9 30 0x329d41b8081e63c7d296ed39ecc90f47ebc7be783f5b2af6995563dab78bb59d8f282a289e94b754bd1865a307d7b25de9bdb19f7e51bcc949495b4cc781806752c8cecd3f841f53c539b63d1d45b1d65c7af71f12b995652074bd924dba83fda3a819969c17ec7b9b2492622e51580f98c7cbde37b6a4e97386b5e22c2dfa9a51f86f7760bbd968b03d8e7562b6b0ff221e9484a9ead93add1e9ccca9b7dd515a2d5ed361129515e35e3c33b30192643a8a21910cabca09ec5fb61ced4cb750bc57bcdd8b64e51bc575a0d65353f294ff39e7159359772e431294f9f297ed17e9fad5398f2a03eac063d2b6f37d8ad9356fe05041fe5da251cab473f38497976ff72cb26aa2c22ea2b5593add018d954f7657e9ecb20273db15b2c4f76b5db7436651f45a520fba95517bf6d4224a6d85ebc51d13c9d0dbbd0ff27b1eeb6430f794ceedb14559287a528e83b6aed45848083c65db0f818df3f0bf32e3c1bb167b4ca30c5dc2683a9f77b1caf5a5183c25360265a76980f253cfc94efb1bcea8bdf)))
(br 122
(br 130
(pk 7 29 0x948ac08e03d603fac52484a2ea8deec2d876a429483eb331eddcebeecc12de93573e543caa360fd12bdf632f5f86553ed2287b1b4daab25bf43c922ac7a9dd6fd945c54e87b7d8ad5b6146b1c25161f731e865cdaadcc858aeb4a5de87f9)
(br 115
(pk 7 25 0x1a4eae5cbf6753a196fc63b255bec51d3ba7efccab45e5a371d61e6936b963669c528a48fb09790db14c1af2cd50fb2488f94d279ca3ed649d628ab0d96bc576492e60376ca5324b14367d9cdb5d2047379012caad8a3eaf7306efd80bbc55b524579a9c3e12dfa2c9d328a922a37556239d5a2e9977c617bf797ef59be36c53155efd80abe1b3b7ace3ceb512b)
(pk 9 39 0x32afe1b79a163ca2efc376a29e2d8602862c7aa7a370fec882e2f6a6ee2b716b2df79c923cca9104daa09a3efdcab7b5b79e75f844058fae91602ab5f3ac43ad73dbe0324aabb43e3d7957c5d83d8b03decc1f1bf0fb8beb66332ee33af81c058227a8dc6129f3da11f6d9ed28afc30c45b364b64f65ffbbcaa9da471c07cb2493daaf5debcddbfa6e95bc7b111b8a9d50fd97ed8f4a436fd6fb14c4de217317f6d4cbdec566312184b8dbaa7659ec3656eb47ac2332f393f5cc44730da52c57793bee13b45f6c1d22f7bc372f634fd99bdc6f31e337daabcc7ab27eef8df4ee91646c31e1f73c4f1ce3d7691597bbcc92c10da5287f91f63d6fa9cc7d1b7f5a79b98e6d2df77bdcfb55786c1cb56c2c111efdc7a56843ad1e9cbbcfb62e966a2af596fd57c045ef29fa69822f2b0d3f34f2f619038f7e70fd6ef5d1a81ffb97ec994c080f7a55b8d0f7bd500cfa89d5162aad086b55f7951a1e86cc6671bda2d0e3d80afa2ad23d43dbf176f2330321945ad0c89e5e2b39f8e098d60b0baf)))
(br 117
(pk 9 27 0x2af1d554e64895947227b7c82d56cad76ef0130b12efb13bb3bb167322c49bdd5784e67b929857e430133571cdbea2887741baaa341d2fcaa9342c29766190faf9a0706e6b57476a77bb83aa3aaa892ece0115b1d8faf79154bed1399980fb98ef68d12e4985b0cf94367915d564aadbadfa7e07e4b9ba4b361b3eeafdd0d9bccadf639ecb2afb0a7ffa5546a2dba7b558d649a8cf6bea346f03abddb5a73de688ce57b60f8abaa438373aa35de2b0fed9b621b306e7313d8585b1c4ace1b57c9327f8ab74d9897665af72e8b2af7492c565338eaa6b77d91a8706e5f9269b648eefeeed19a8cf63e249760ff7945ee71cd8eddebf86c071c1f1ef1ff43165af2bef83e620fd1797bb15da9486e7e374f7eee7eed29abcc5821cee6576163dfb5fc4953c767924a19860b10dadde03e3e53143649a8afd29abc3ec29b398e727fdac7bf6bf8ecac63e5dfaa0f)
(br 162
(pk 9 40 0x8b2996acda916a31d71f945fa45274ad01a9c9d35d5b176adc2fc065763bed0806c7111bd4ee317e9185da24e2d890ac80585c6570ca8aca5fa9d1659ef3098d784aef6e97e595bb2b1e2cd7cd8ebd20356966f4ab45a2c35197eb86ad42683b8f5510536dd53459af53c846f29bbb16f62d2948bf9bbabc45de9488715450ca9d8f2ffc8114eb63f96272f553a7d8b28bed15eb3e6b76536bcf08e24daf571e5923d6e86cae213c35fda6ec917bc7add934cb8b4a7497e8dd8f01154d4db121591cdb7251544f45a4d55f5996dd8f0d8473ec2b8dadd2692abc1e22df35e71260f638093ab72bfcf6921eb579c8c7b12115d16d763d0955bac6aa70e489aef6a94873bac79ef48468c577d98f1e8b7a370d97e42b218e3d262cd7d69de69ab215bdeb315e5fb743ebb45ecb5a3d014a5cf3ecb28d779966c0f2feaec101cadfbdb)
(br 107
(pk 8 33 0x1257a16cbcc4117ac90da59845a53f125d407eab0a492ed220ebf485f78c555265581ebc1b81b593990b7794d3f43de1afc8ba87c8cacce48b69572be6c59c2c3315bd2abe1adfc8371e97eda964d2420eb8c5d81eacddce3575f469f3bf616393adacc35e1671e9301af81bd2d916589bcf0c93bd06c11abc2208cd5c7a1f5cf06c3f0d28b39792bb0b3ca11c2c3aec87c4b9f6c2caed2842396bd57d68d99b55958d35634f2e36bd10e553b8c23b7e57a22752e9d41ba3af3245616734a42427d5b6aed9f8b793f06ef3553af2e39cd94dfb5fc936dc3fa4b2492fc1f6242d0f01f6356d38f34ec92954927db1ed976a2c679449b58cf25deafdb)
(br 187
(pk 7 20 0x17bdd135d98f377da808f60f2b8abdc7b7daf4757ef487bf2c473f0c022bbdeda88cee673e175b153aad0ae0f98675f91773c3bd03f2b9cbcd7f29e03f9ca5eac989e71e792cab6c2adaf0ed592ffaed2965a36957d36a705cf6a227bf76ea8731fbb67379ebb08bde517e0473b70da4b3)
(br 72
(pk 7 25 0xf3aca6c0f1e94c5ec7aa070156cca21b3b49893f4eb1fd62bd64047a7b8c5657a3d03b3b770b2f0fc8647aadb1c73f7ae89dc2dd164a6ed6eb080ab6c71b3acb2c799c7a0753494251d67dd5537ddba498de62c7af78cf0de62c01f94b237f581d16dd0db8ce4eb79d5da32bcdd7342248e76a3cd7908bc723d0151edb3)
(br 167
(pk 8 27 0x17e07bb4e6d2af33a8bdced693b3d85fb7764e6a6f929e0f0a51bab521a8c1282deee6dd0a9376df892c7ad3aef4a3adabf94dd1f25d3c99dbaf229baea21de2974524ea52ad7ecf72e1b9dfc63ca4fb0e9446d93a4c7b8da5ee391eb25e49dc50fbf74a43648a8dcea7b97e2963c94ca1b2456bb7919c362be2922b6db2986723a74ddad8977de1e73047dceb0792b5869480f439f9e5d64ee105f7886c545fdbbee33d1b09d592ad487e67becabe16df7a2563d64c515622b89453b98e4aedfb09f6a27592a8cc47a0f31eb2399d9ef5a4dd346cf9047ce5756eb76c08f96f526076e7a55a397867b7bbac73c727ed94e95f3c4570a979d736d8163674e481d2ee6942ccbda76afcad39b171e44ed2189dd2c7d34f70e6558faf5932984eef49b56edf7b3)
(pk 8 24 0x35abeb4adf319f1cdbfd459ed9662a2dab7e3de130a4c218b21c784adc3694b15e6a2a645a4cdb5fabd5f5e8adc7bcd5b0da53a5fa726dcd98e8b6fcf65fbb54ef7799249329b9884d2f6535c30a4bf76a6deef3311c95d8e8b078e687bce7e2f1d91b38fdb63b15e7e4df909e73671c5a9c42c7672bcec63f4d691751bb0ab4aec77b18b6cfb624cf77aad8f8adad95c5e5fb5d80abec798f1f24abc1f9b39a88f3d79d86adfabb7a45ab432cb2ba8bf69c577b005bb8925fe4f2addbef)))))))))
(br 161
(br 117
(br 130
(pk 7 31 0x2bc558a7d83a85bed3c53132299e1346efd36b6ecac78ab30f71a5e01f70eeecf5d9263dd9e1cfd33a29454e1732f79faa72b1991193e594554f3615f7cfb3780bfa23567318829cd92ab831ecbb26d8769b7de7019ec7633928f8c22bb39ede482cbb20b0be515aaca6659b37c0d170fa8d5)
(br 116
(pk 7 26 0xe79db364c67195f4a6c957c0eab1101a9cca57d9964a35f54b81c8643cfad3bc45ec2fdf027fac98ec0e134d19dac22d910740eef0fa596f80c5e7b53b1529091760261dace46625c2556e6805b4366120319b2a3547016730e427defa8ebc67c13c87cacaa134a45d84b05fa0fb64c50639299580a4c55b3b5e89464f)
(pk 9 32 0x3293bde33b04e6b0b7eaf81de74755a134067b35b16ac19218970e514ac7967e7779cc72a299d3c5da4484b72524c19177873bf972aca666d620b329e782ca9cca7d7358ad87769121131d4275a8a354856eca5312b0eef8d35dd6530a2895b0e435f0adae7655bdfb8efeb5145e07104e6b7099e462cf4e37a355f09358ec0657052ad124c84224bfa116bbad473d9992653e1c0824257595d8a15d38efdcf64301e16144947242190e6b587f757cf66661d0e9a09e2b6cb5fadbf0952e6b79d870d81c067b6fcd9930459f0ef3886c3b07cb4c0e56959e66c67fd2b5093604a7378436660bdc146f098bc328b8e5cf5503b7eadc3bd848ad66c2ae03ac3b265456eed5a8a7677d0c81da68d7539ef73b019826746bc1ccd7ab175d637b2aacf667ef465115f5c9b19c67d6a68ac4a7dd59266bb0fee53768a79211ef1341faf3accd1adf0e8498f8f78762281d31155aa8c937b8444d21b11beaf1599c7cea27a2feee3d8d8cd8f7594139abe9867342317ca5798895be2b42311546b0e8dce6ed0d9f6b245d759aef28583)))
(br 97
(br 127
(pk 9 32 0x3485e7eeabda8ca7ed82eaadda1461d13db2ab0a4bfcc2f350d34e34d57b0e82eaaccf7684b83aab53a6c0f6f89bb697efcc8814f9866b519d51bab65b645daef6106ab2c32bf01ef2047b0f7499dda17f9928d7b9d06ce81d56596c864cf56aef01c94228f3a328ea90d0b53bf64e8de135cbadceb70c04250ba08aad4f735fcc3a67bbcfb4181d5908a8cebda3983e61804016eb0581d32c6725e9d931239e6abaf8bf6117b3c83c42f7cf34d03bb66dec30c8aad70e81d7b0729c2e81dad49e2114a721bf6079a9be04bfbe9e617ed822bc89459cb416024ed1421887df4ead407247b34978981d48d18f77d26fccc5af53d920e82dde4b6c356a1ec1c0b48f98f10cafb637a0c23a4c21142305a9a1336ebcd9653b78f3749e64b9875d6e6f8f9e18984b84510e0bad2aefca7fd19c22864a5537f4e994eaf25967c867a70784ad2b757b2e594625026b9e74f36692cb5dcf5b82c32820781dad79c594e8cf1f3cc954d6d9e7361901be95)
(br 122
(pk 8 22 0xe5d8628ff59ad4f1e81ca3af759cd223d5b8976fc72a7d69569ca394fb9475a8531c964e6f9a44f7ad1ac3a1354d7790a6ca85da1884e7d1a9e1f03a597d75d7c04daab44ef766275786cb0e55a360e6b5d7944e96f165f63c3220afd94813463a97e9b6fc72459694b99e188b7c7359f2759d654e675d18f5e4f35f01658bf7775516c591c80bf47aa692e2ac8bceaa11a3212ad7c055f47496e7b259d423ae75510b98e4ca864a56fbe690239bec1e1853a94b7c8494e29f61676bfa61b7656ffac224baf3981c4202f621a534e399ede8c3a57a396754d218de4ea3732b98f50f1cfc81f17)
(br 162
(pk 9 26 0x11f279db326b5af5a156e875e53f6187d5a95a5472c7aac1cc5da3072a32251d3477855a2afd98b2b5c3eea79d2c78a359ab164e459db053f2862129d6bd94e1f5584d7d2cdb1125c0ad5956b3e44130aab5c29c7f4d7863b02ed8e4bb01343d2a317622038bb57ebc6f6d92d5c2aa1eda4c432580ef4539bb8e50cae22bdfd1ede5b62f1e8e43e350195d460479c19e62185c2eedeeef392c26220ab157ad244312aa2e16484d0157c2226ac6d6f5ddb5d94254ef31579693ed09e58ffdeb02ab265beccb7b674a6c6e1b5b8e756bf4ae035649896afa134852536cf649a44ae2a92d7c7bad4f3fa65d7cd8b77eb6a4ea0c32734555c9864a12f3c57395382383e12f349a7d8a84c9706b73c35763ce7929e1fe8af54439cf59d67878594155517aac85e7d6224363c040e1912e1339539ec7aa5caeb9f15b60f)
(br 167
(pk 9 24 0x3387fe4b9c9355a1f670523ea8bac46ec9e33bacaeafc21c8bcf60379a895ff47b7867babc7fcb6f5c03f986cffb51220a42a68f4aeb9d4bb6d5e56b381b6739c4f29d1830f7e5e20f15129d22a888a622a9ef3e7b2c2e1874b8796a7629eebfb9ccb125349e5c382c1b26ec5fd6a2bded7a84ad5bf6589e0303917a6fecb862f29b144ddf58488b3b2d8422ae15c5fe1f59cfa695aa609504f34b314a0d39e181e72af19d5ef0f7e0edc8e4b61bd512a05aa164586ede44154d3d8ec0aa68a87484a6904134b36ef55e7bbd1a310c445691758ebe4bc241864f56a0790bf75f1b7564b31f96bd3a81eb86eb24cab4a4764b3a9260e3f94cb39e63775e08e3c6189f9d28dc8ea6b28c3ee5a872af7b510a88efc3df0c0b92defd67599d44f6df8a9bbde803bd77d6a33bc33da8b3a879cdfb07d3c367cbb66dd7cf757897b67b57d5af9d90d23b6d979cca99157a2ee27452033dbb4ceb1ec90745bd8a1490c932f1f753366b51b82970cad7257d0748455b2a6b17ccc78c30cfcf21b1ead1b5908b6430d290d9cd1725)
(pk 9 25 0x9afc2eb20ebe07bf4797b25a6c88c237a4d3bf0849df28657eb40ee4b6c2787c0970c117581eaf623acbb7b845e686eabd2bece2593c5e8f95af98982c2ec1c752f0100f0aad57a756fc934dbb54eab798bccffb0880e496e25abb1e25b12a79338bdee6dfecc42444ea01cb08f58c41e398aa1ab43db97f71f17b0a2fc7f4856b5530a3556adb4f13f66221e4f9815e60e49863e736416d3cb9eea6a799203c3f5dbd5597e416ef2a79c48023e2a26814a78ffbb8db2f35d887cdb1202f65cef21f1cbad5a675e8c43ef6af88a5df4ad2b40e559890c8848075ea61ced9b6ce49d18fda8c960507dea9d5af3ab53d8fd56b657af703d5a9ad4c5aa9ef17955b1e3269612ae950a84ffd1331ef22b1036238977ebcb6d0f2f5cf5c5395052e7bdef4394d906dd7064b6925)))))
(br 127
(pk 7 25 0xd2023dd785fa9f4e53d68f606754183abd55ee4380580a3a8307be82fdee9fcb6d36c23d80a595447ccd629f4f92135195a53bcd2593a25d0f39965b26fe3c079b796d950aabaa312e9b616dd1410cad695a44ad2b01a6caf7b41b6c6707b4de40ad789ed3794a4ce25d30e9eba19dbf5ad3796ca8d06b73aa740584265ee78264a5519)
(br 122
(pk 8 28 0xbd088b7c965a25bf790c27fa51afc75feb2d7d7528979554c65a20aaa1349687b286cc68b2ceb15a16168bd39dbcfab039b52ac4818bd305450fbbcfba7eb316a94c12960f6fc7ac253917078dec253358864547e407b994e1f823a546df8ad26a1e1f17637a8a10b1519e852c34bbd658150ef751af0c3468badd9573890844a1888bceaae8de0bbac735a006bd460794e5ef75cedf89659d5de11f209ad7b0142fd21f2fd5f515bf045443673d2264b7909a73ae619d77d36a6f73c055e53038aa0f7b9b)
(br 162
(pk 8 25 0x3bbeb0f8f4a67b658bb015e80e4aebc43ab8ec1e57910fb2dae2b8966d7a0603ccba71a889ed8f5e82ed74d90c1c4dafc8eab16f502c9147acddb1e1867bc5654a50643db518076d9ec2602fd57cd9ad4623e49b0d286217b31f56bd450ac2e9b1739de580e4a5793c05d60f6b81d32a176f90495f251c9d44570de40caf15bad9d6b965e58a58090f8652ebc2bae350ad757a0b95f46556b011cbac441f8bc0a57155fa8a15c1f56f384d2b76555a3753b275e5355894da95bad6e57e98d23452210dc25a28ea14a74383f29ebebd73cd212a104ef41d111a892bc25d6bd05f08962b030bd7f5a2f54c07a6eaa8a5515d71af7a6bd517a9c255a07a6faceb30defe80f25094de93)
(pk 9 27 0x34af5e715a52ca27a89d5452acbfeb3da9db625985fa933df93f43ea7079e66cc210c4d9f2412268961d02089952253af5ee5fb6d36d73d95e09afdee42d92ab21074f71a51b861adf5460a0e259d73642c0f03865eedb074a6a310d85267b2f0c1a725e522ef6a221d930ac857247b120e8967b24e8c7bd70881ea3076f4eb25b24c293075ee3e7603d44b2bd3d90c7a5728f924c1ddf876e112bd3aa8a099512d2625ed82bdc4bef648265e212cd397f5a6c9281255d1d2cc31a350489bbcd62f04ab57df309625fb2bb274eadb0d8e49e56bac7c4413e475baa2e87b6c0596b9d5afd93a0a1b5e87c455f4e6103e89d6f63cd3cd8360df99ec3e04c1e3d9207a89d49457de805ec4a12a735a6c967604ed6894b53861a78ab517679a1b2570cbf6fdde21af5269b1283efd83ea8562149b6d4ead1277aafa303))))))
(br 163
(br 121
(pk 7 20 0xeb32905edf91298fc221bf89ddf01f6e593edeffa15d908bd94a4975a6782edb219b3e41bcb07f29b29fb157d0af1eca4371d573006db27c1e03f08def7fd6251651ceb6f41a8153afa312245d68069e31751897617de97a22beb650d8f4ed38d716448b1f3993e6f73ceb7fb84cc5cb2ad346ff5de9b204fb2f4f44356e1cab6d98c43edd7593f41cfafa65b39b)
(br 183
(pk 0 0 0x0)
(br 117
(pk 9 29 0x19856a996b76c2a0f7580307a18eb66858777b2df0db8d65d9c5992a2078136ce61bbf994554f0ad50dae1e3cd96e8cf2b0a2dd62b03fdc974160cd925198cfb6079b604a7dc32aa1653c04948baddbf84a0605b4329ef78e825a7ec8d9c7c7895e07a0c07ed9522ccbb64300c1e4bbec660766ee3e4dde50283c0b70c03d0bf45622351bd8f4304ca8758fc1642e5e2cdb7905d076b504cbb028abad64dd53f6433adc39d71a09b64155aa35aec1f9489e37b25e58f6f92815b6052a42ce6424329fc8dbcb8f018548b65d60dfbd5ed00f03a26b1e6db32160760cad62d0a345d889d59e38d99c60f29cca9f88cdb39ee8407e38ce76dd1e4892b2603dcd0eadd7b82abc87244aaef162bc1f1a21e9843cdb9e251d95b09e44add56a8d15d6955066ecfcce0a43a424592e6744caf61d8ce4516ab22d546fb3b8f2a8373cbf7183a8b0c3ef71a91c928245f760a7db3469450e7919c884bcf9b3cd77eb046a9997601491756e9bbee544edb8f75e9860aed652bd08cc87fbcff646ed681366591ca35e59c32b779f8f44a2560fadf12f4fb60fb6d4e9fabd36aa97484c70e81b1)
(pk 9 36 0x14f20b6cd62515ef8c32ee52f7e2be8eac5920cecaddc4a07be28545845ea1df2a6d9a82644cb2d44b3c8ea553af913bbecdf12a95b64a3a6db03d895af2d37b108bc4ea8d56a0a7367565b2d287a7f54d3dd86c4fead3caddf6e8c41f92afaf69c3a87b5e7b698cf5acc56db0e867be9b129acce225764a9d56a389ed3074542d83333a6d6423e3d3f5b8372aca7345d44362ee8315acf7cd37b12cde3107b6d5fa701e56c719e15ed147b1883cbf468bb15b25ede5716a03cd30ac1e6fd993f8d750dab69c0c69131ec62652ac35e2d55f75b31bc2b0665f2df8ad4713c75258f613df6cb2488eb1633d319b58f6d345b2cd822ea3963a8e351595cd6ad610992c0c15b9ef41103578aa9e2589a8e27b4c1e18ef92a19944aa2676c9f6678119b7c7966df8891651f2b86830300eb58945c726eb64d85b3ec043b673af4c224a3e0f2c4ab243631eb79cd5faad30eeb519162cb9f0856f41d0f8549407dc331e59aa828ac5ddb237b6d1b4eab620fe164a88c40deed269078940437da0c77dcbbdcfb6cbb54e4eb29d83a6f8f80c09efd7d161d9122e8e6713c078d87))))
(pk 9 34 0x63d265eb3391c5dcaec76fdb651b3895e4eb07a1299d41d29ec59214d8bcc0f2279b5a6c1b0aab00e84d33a1af06c1e94b9e0a26ec30c44ea9b76950bfac8ab10d996935ed38dd29ab6930d81c567e65e98d9eb8b1da9303ebd66bfa8e27a14d83746828c75ca66b89b098f2a948c67e211b5b9f6ab1bd160789418081cee8970776c5db05fad36fdd6378372b6ac8bafb097d311db467357d295c35f54fab06eea8d1554618694b30d8bb21deee8d074db579085671acac0b06087635644338b250283c358ce3dc1b32ab776d08e6d7c0b716211083d6eeb0125c42b237b645d889d5f637555d62edae228b4a505b33a98a347c7687c88c4a7738b5348daf9da6f00887576cd93eceb6e2c8d9441e930cf6e250555558655f159e75cfb7ed3f398c60c620f0d80cdcf8092757f3ecb3857a53790dab6f349aad5e1dbcf684cf64a477b6df8ce9c62b86ce39aadd65fa521b72ef254db07851b35b9ec8a2f4c3b2501f71e55a4fedb1c07b5ae7db64967b7b9bab860a94aacbf64a9cf6f71387))))))
(br 164
(br 99
(br 133
(pk 6 19 0x32958e711d2754b3181c263ffac1e1f45733ae75fdba49319d80fab52ef71fc630895e047acebdf0e13a7719a5fe31220724bcea7199feb4ad73c05c6eb692d)
(br 153
(br 59
(pk 8 26 0x24caadb0a955ceadac7faab5a1603c6b42fce310dc2ee73071afcc6796651533d209d26ff06e15ad8deed79b4f2e01de85714541b99d45512fc25822b0a853563992b8eaa586af2baad978d655db12b6ae5d6ed90fa4da7ee3189ddf60a88ac558aeae98f3ab07019a75a55a384da73bb314904fab126a7078441c6b13407a16af32e99574af4aff72b7eb1a55bce87049a5565436fdab476e30380cbf01ec46b31dd18dfd3e4faa81f9d199a7a5cc636e12b7765c4ca497b01e65db4fccbcf6d5da3d01129ec0617939c473d95b924b2ff3cd3f4693f07a8a62a16b7652376455b59386bdbad9ee4a712a39aa957298524e6957dcaacdeaa738cf8c207ab67d4e3f87)
(br 81
(pk 8 27 0x66a71ef0e3342d5f8765514762b5784d7c4868d17ed89cdb4921cabd217de85e0799808edb0c4e42eba3361e0b0cc1d5eed5eb4987121b94bb144a39e153bd55ed330e5e7abbb84a4e8e8b2d965491ee8a8d45aba4385f7bee11a0eb1d3a4cd3693398c76c2f7c72ab0eaeb1c9329766d65bb4aab8833712c9bbbe6f59ad163307abc861258f0e538124c7a1253ed9bec257071eeca2781f876963a89c5859c53b4d6e576fab6cda57a5571ad1a77d540f015125095bead31a89bfb6ab6e8f5822b761e981e56c0abd8e49938eca95635f5ab4bf2aa89ad168d33d3b4da4c535b89ec669255a1e4a24818276b21cf6c2d33390e3ac467e3)
(br 191
(pk 9 38 0x4fa4c9fd5abcc1a261033d8090b550365e5355dbc3b7d8ec2c54a4c789daac6f7b9477b718cf3eff018f6dbca1d99d5b7a38f2e3315ab9840f2710c74270ab881e4a1299cdb0798bfe2cc78816c9cf63ba29943e11b2b38adbe256cadc2be6f51bcc5fe8e9a93e3b01b6516f51bc85877b671a217a1c0b6cf070931273eab07b64aead23c42f127862e89f3b6f8563d13cf35a5da0f5eaadee2f0f457b619a883cae0fc4f79810e2cc1cdbc39be668619bbc38bc56058e6715657b66eb1b049c03c7b3fc619d312189d976caecc2585a8ab76139a6e964aee23b468bd56f51bd1d6971af4566760d68e232a9b37699e33aa02ab51eb30e6d4e60f1cfdce2ad2bb4aa99c95ac39b1a8e0321de1bad5e03d169d301e66c3bdc4f535542ae2bd339d7a6ad0481806e6e3cb)
(br 37
(pk 8 25 0x544e7bb5b0584a6ed6f85235b88a7956ed91affcc38f99e0e20e54569553651c61e15148573a0dc3eff33d0954e3a427c1ed6270121dbeff1af0ead73e34c3a8a71330fa4c63d31accc7a436290e42f9a498865748c063dc3ab69c61ced2ac643866541fd695b84c3d1cc3ab95b8e554995e4e55ca6df8624ce22f2b8ab6d8756c69874c71e30d7871dd11c49356f2e61032fa9f9872ad2b7212b47cad8da71ad8725dd30e0f9cccf1d8f4ae0e03ebc6f6956895ede61bec68ddb304a7af31be239838c6cca3cf01c3f07fd41ed91bd7ad2e31b7877993b1c7613abcdf63710bc0e669f7b19854cdad4e67ad37c4e4a13818858e29b33883f13abf4fbb)
(pk 8 26 0x5584dd823b9b48372c87c4b54f751ca6dd1c0dce69332d8fcb88dcb558bd08cfd4078db436b39a01250a6cd0b19d394e3ecb01e1c8d333ddcd246f88c0dede7406857f4a48d620de997faa592deac42db139adcc67e319ec926e269087283db203f3af63590f0e8d6ced8d6664e35b10f9b69307ed20093929b782359d8e7162bbd987ff09db754c20618f849c3b632b9ff827b6955ca3356e98f66324d7be19826db30967c767b01aab4e88d603c1f8cab6980db2023d692bb6c3eb04c3c6bce6b56a2e9c39aad5d416c2d665c13e699d3b1c8d3b0184e1f84fc653f2e51f4c433d14ec79613b89b603571c43d73c33876151da6276565af6b43083cedc6ad1594507e4ee5c064a3363bdc5ddd)))))
(br 151
(pk 9 29 0x56b3698adc6718cfb6ebf0cb2ef75351dbefd87b06568955457508c4aa73afece8536d4d0636fdb7cec1cc3a76bf0a97f0ad341ac876c3b9eeb7bbd6dc7ba1be88339a88bd082bf7b21dbe2439773e0533b6199ead51c4ec16ca0dba13bd0a68301b0ed36f864c50b3a01deaac29854382e884a8393e252c99ec3a8e43af556d927dcf26556ff68d7964b1118a4de6d22703c2cd9305ceb27ae7608f4aecb28d2edb31a8e6c8915bd411777fade195c7ab9d4bb321c0e1389608acc6db0c9766fd68564f976ad21d449403af0959c0bbad4a80d06254ba3546965da36cbfcc1b886cb9e7ea9484d0c81db25f90f87036f36f8752618cfd59be36f7c8c274996544b9f4cce2b32ef4f8d1cdf6b126267503b052cc50c7a7e6fdb499d87674be8d8644a39d822b6f847b234c3aa60dafd7a4416a23df56a21d943ce60dd1af7690997e593137c5dacbabcce839f3b49)
(br 101
(pk 0 0 0x0)
(br 79
(pk 4 8 0x3fb6c0faa94af4ea22cb)
(br 155
(pk 7 19 0xa20e67663a2ab5d6f71fceb03938775ed36b0ec884e04d35f84383c9f2b9de16b56b6d7a27083a62205491ac92f3ab0168a0ed0904272c3b02a4a180f3daa83b313f5642afa7198cdb0f4db63f84e0f01f757a7fd534e8e1de5a9d2c6b1cc9c2bad755e72a8a57d25bb598de5f9fe92a28cb4279b3ab3fcadcfc754e93)
(br 59
(pk 8 31 0x12b0eab2bc03d22a4b15cf4ce020753b6cc384a06dfa5d9987c1159573e53b2b4a3582f3f708606c15389624224a2b03bdd3edbbe8ae0a8d51398cebcce071bc83ab52e49b05b6f715a7d4cc393f84657a61c960aab066bc0f70ec33771d8763e87bb66b652ae7c6d54b89f1777d98f3928ec2414933cd87d8652e86e7893a38ccbc250ca59859416fa19c5d617be24cac02d61f938a5f0eff2998ef82bdde7664984d95bc8ed618472c84b0b33865444f13b0456c2c61984eac14b20330ffa3585a8a7c87608bf4992d7a129bfac63418252c4a076dbdc5fe1d829f7b0b2f07853fea6c31989d87ad7a2b039e60eb0b5e8ac4e02a390c268d5740c03c385160e88472cb055d1192ce62783f0390e9cbd6287c15f1468a88cd643630c624c5ec279fd3)
(pk 9 25 0x65b3138d21506f7468917a884e9319ed8df67d6f53d8bfc1049886af5e2b51c270ab42f6b038dedb29a0bb373c73b2ab5be1f84b456d994e6ff098acec4635d78640e4e093357b0ece61c8602a1d790e070ee8aab7a8bf052c2b658561f819b68bb4e7b99c7864a567b60cf9fec389d6b651194dd6df51697a9ec7579ab5cf1e98db641e975a8b2ca685cce7b663e94d6dab5cf1597e03786a38ccbc2ba7234167c9ff5a5c02cb7a92d455ac11584f56070980ef4c203096c3854b3860d78987f883735987dcced68066f28ed896ce2afccd617e1c0e4ebd082152f3d8d5e721c86bd0979bdf4b3158971a336f9be2363a73089cd605820389c06a29d9122e873f61890384e56ad20fac173ab052c435ed74af7b7b9a5ee830a4d65372e42e7af54d08818c6077b12c2ab4039652c1f83a0a428baa5cc6a2f72709fac239656a885211f775897e712c4cf335905cb9082e16615861ad03bc366f889e2b3481b2c735ec041f91616af12c9f0e9fd3))))))))
(br 104
(br 133
(pk 6 21 0x46baac93ac17b8b47c0799d38286bc1ca245ab1a4899ffe999cbeb18337863e2d4698dee02455f17e1008a246e5f4c4cca6360a495c61632bed403f4d96fe2b5bb)
(br 161
(br 137
(pk 4 6 0x7b0993c1d09a837bb88b3)
(br 162
(pk 8 26 0xbb13799a5c51a0a421c60c3a20dc45734de3a8aebb1cd09d2712b9ecb8320fe273fddedc42467770460eb324c3715d859696419771cf83468ab144703eaf9d2ada6575bde203d4f0c3177119d4c24e8355e505f36b734ce6a527511c182fecfd88d8ad3762715b4ff425ad14f665fa5209b88e2442b36752ae0dede69ad127fb0ade4ec61186ee83421f4fbcd0aca4ca2385714bf1bbe2d8de06ed5c750a4e8ea210a7b25bf5fb56927f11c454ebf6e6ed424d56d64b3d95614266125388e33f820d6e2afa9d0b4bce8ebf6d301809ec26224b12dfb24d5a24498f982146fbd)
(pk 9 37 0xb24fb20760d5f212b44d660740994bc6b564e2521ab43eabe426309acc045a6717b581d123a9da34270a41cd8468b0460baa34b9c287c54ff130908cd83c05aba3807b3f77159e6ab674c457bba4c8309ae27b0837146bfcf60a26826e74c45388a11679405ab60a8a49a6fe228eea7b0e9b271f779f0c507b0c1ab4e2961b566935b2b9ce6b155adfa8e545d616f0d9d274b2c11bc5671bd19709ad8ace833cb846f2c93ab5858c226928932b0cf2d14d88dd83deee4b576574c226c2d1a7b0551dbf6cadd5ada80f6325b04470249e750992c44ab2336a6f36a4acb6fcae597edfe090fa9ccca72ac49fb664983a42e6c1907b2097109cab839f2aef40c0f8143e4e66ceb2c1e934914ea37b15fb7864ebfd8259fd1d426229b0935987f648a71159fbab1e6753884cac2389e93453b9abd13d174042e0789d95bf611c5e6057c3222609deb3830bcc3066bc2c66274ac46cb7ec1d656eead06fa2ab3776597e0fce27b16e0947f4ff5599a584422eaafaf544519a9a61847047d7614af130fecfd4b7f89e7ecb53e6ee7bcd97d6089e8ea353e0212862759d3)))
(br 137
(pk 7 26 0x333c32c84389a7ed1c1628ac037f3068a151d53bdbc2a2783a622d6e9099b580d06bfb3af54265231ac0bade6d5658a378560b0a86e7b7a1c231501149557e21c147407c684f18b444d0a21032de09a056ba269fad67edfc2a8af77075ededd2fc2e9960a5e051a6156594ddd85b6a574684731afec1178ac661d6ea0ff619864067b45a151538377b8dea38b5fe8e97f7d11)
(br 153
(pk 8 27 0x7e9a6c65e91a6b2d246429f9a7fd29159bb9858d6e272b98704b72bab68b17812dcfd91ef84e6f83f6a6fec9530b10de3fad76f7613ab0517b52710b37860f18f2ca388e55ef3f516f75700dfc67b23659d133917363f69bcbd3ca31698acbf2b998489c930337c198176e546a6de7566d67e59312afce6f90403c8d290a5e667acbafe62931e72b545669ff0d5e738c0be24317888ad8423aff1d36a4999893dfce97f2ad549d0784f822b2de7b7818664fb2333dc064a67fd984cdb2251bd8599eb5ac6986f11fc313dc6128b6fcce6b24d5a3ce0f696306b0b89ec64e7ed36b21cd27022b3c35e81824c9cc7beae6fb4d3649ec80f69bd48732b3e0d394e2b45b1d5b9f)
(pk 8 25 0x19454263bceca90ff87c56f372f548b0224c0cffe307c286756f40acb1d0a87d8eca24c0f3b3fe2c5e2b81b8c264e20c0fef7b126c7123bcc6ad1c270549d260a03d8b6a026cbfcaedf81d384e6120fffbdba62ad1292677d59f09f45d3b289ea3847616c2adf7811fbc2aa9659622fd3041e4bd31da09e9c46c58ee780b8c0f7eb2f7af4245153ea7ef5eb2d54460329fb44f8a585b2ad92ffc8d624fa9d7b1d0949807a415b5ab6f9cb8488c06dd3176af55622f324c274fb7ca84c536b6971)))))
(br 79
(br 133
(pk 6 24 0xade32589706a228f95c862a1976a7e2781c4b426720f0988285698f4f4b30963e263f81e3b5bb)
(br 137
(pk 8 25 0x36cc6af1ecfdb9e8a7dfb0ac115b7e3509a3544053ece2d11028ecc53e3e19b39b6262b6fc6db33127115794634079f198119e58b4a8611ab360afaed09abdee768d4f9ef28f6a224669f2f51c0551559f1151c257a66d613b484d551a122f1151c3e2b5799d3e6b5710c32ca731e95e2c3179ea27b31851ef489edd41b64a3a633270ec371695c5fc6235a5ef0e169facb311aa2d4ba522b511f03)
(br 153
(pk 9 31 0x1174df474041b99e597bbb4711b0592766a267018950885bf5637f642e88557a4a2079be4e4995c4556bd698d374576589fb56160bad9332c98e7ed633675f3e1b42d866793f56e3f23b477864380d7d10486ef4d9ec44bf24c5f8709148ab74c8eb089da7fa698f9ee3159aa1667c485590d089edf1bc0f10aad5eda98caead62f8af5ac247613819ec6b7172e2f33c35c770ed33355012fc3ebe8384f93808ed5e8443da499653f0f8377a06fee379874b8c27c1cc8afd7bb0bb5a4e2252765adcc6c383cc3cd8660f7b1ef4c49bbd1ac3ecb98752718ce6b70db895cad076084fb28d2ae2d47178acce129ac56bf88dcf5b98c0e8d078cc9eaf1fa4a3b498adaa8d119659d15adc857f6cfb80f15b66af51ce2a2aa99eb45efdc386677e19ee078931d92e5856d9a2d3365a66c677a54a29f2fd1a0788e77eb04c111c731f5269474cc2c66cb38af5a6d4e6a28ab8c5eaf1ce67608377564f99e6c9b4fefe215689f7c3332d3f1672f477ea10f80848e7570e6f8cf4ef411d363b01b6a1f27c033b429309d3f38c7cced233a2ed15126766972e8b51ef15fe39b07e5)
(pk 9 31 0x8a8ec1659da9303b172e079cc4eab0e0369b4b7d9412f7a1050ad117afad34599c2685476c3219bfc64ba0d853b3df262211d9dbed3176c99cd45a0d6ee7bcea2da9e7276615c1c67e3732881fb651310310e5fa2c2ac5c63b2adcc75592988c74073128e9b7f641afb49c0a2710928d7b276c1b0b9e41e5a2145acb797e1867553d994f02ef68d94f9f9cfaf01742922a0db60f22dda36efe140a273d307640635c74c151d30eebc2b56c7bc21dac0a760ab33aadc851a8e8974159f7b265f94d88d7dad36fb2afa2f578b20f5a1da868eb2e07c3807363149cf86b77889df844f73d7d698bdf129eef5f59a6c2649b101b0edf653982a150a02d901b4d95875f7bfb43bfd6594da4d49f1f0f72abfa7efd94c46a80a52ab1a9d5a6cf30a0c0ee303da64fd1dfb6f8884bd84edf24ccfbd))))
(br 89
(br 153
(br 133
(pk 4 7 0x55e1df12bab6076133)
(br 127
(pk 8 32 0x734635383f153e3799c4adf9374585b2c11ccc5214ffb958b224c55729e2c9f00f2a734c6afa76b01e2b1acaf3ff100f6ed387d82d9617c425fe53416676ec37763db0920f2c87d82c2d93d01e67c2cc2cab6b30b1775e6d77cda9122ed142ffd28255ab857a72b1cc4813564a12b6492cc735bec65912467b3b62bf5e9f559adb6257ee0b4c27c1f56caaf117e98c5708c16b128823799848bca7a29416dc593944157bb376cae5c8599d49732df7da6245c104ed49cc662cd8cc4ad31f07c1cda979ed6ee5230ebc9c84aefd1eb2cff6309aef1771bda6af81ccf3046bc2072cbc32bcf95f2f21c2717b38bfc2df110a9ab6db36d9894a71233cd8a2d3b4db69b03c5adda185f7081fecb7d5e4ed303)
(pk 9 28 0x1e72f07f3b9a39bde9f4b0e9c7b93e1609dae0b6172e251acf7a35b29c0779cc71aae09dafe2671527c43ef7aaddf194f4e736166365924540e7798dbf95b6d3078bfe5db0de70a92b4addd1c24273041fde2a733b6dee13bbbb2c54462c8b0388556df56d84251625f3a28434eb76e303de8a39392596ff3584f4e7635b8d0e65984ef27a253a82610fca3cb90edfabdbe2ce981802f4ece9cd4f7990fa68b4fdcf12bfc1e9f6c95d6ed840612f62495b01b9abd00faf778e75fde1b759d3994dd36fdbe5ee5b6cae257b15ef6f34f97ecb9e213e92db1ab7decae255113fc43d2ba899c4eef018978cf39515b611298c9c546dd75defd89f0580dc6355e95b3194d7beed6019ec4e6365c5b30bfd31db64455f358a84a8b7c2fa746a7cae671589edb0180f8b9b)))
(br 137
(pk 6 21 0x1ea9fa2cbf299081d960a7ad3e1cbc59dc6c10cf0bdb4c0a2783c127b05ff199512485ac1f22059f)
(br 133
(pk 5 17 0x870e94b77484c6f1fdee9faacf59b2bc640f0fe14923b33)
(br 161
(br 123
(pk 6 25 0xcc53df3592d4e12ce86db2af536c82eab579a3a37a1ea786cb27318af3c16554449cbaf777a5233ab198c9b23e4e03f7e19a5bd5477b81d7781ef625d39af4c25ae7caa767)
(br 222
(pk 7 30 0x1081ca7270ca18d4a6ab3e2f6f53fcf5cf079ea7b25e9b0b09b0861c9d0b7c26537acf886f50309c8624034f92c32931fb5ec39631cd84b2730cfbf61a4ed8d4f4d83a03258d53fbecc0c939bc04a112c47fd363b3d80c1e33df0d9284e91767c114be798c1e1b7ec6f670858d987fdfb5918d5c4b093d9bf4efd86c065713b0bdb2ac3393e55b8bbbf637b4dbe7bd9)
(pk 9 25 0x4f9f7aa9d059ec45b66794fd21f4d80e8de1c1bef08b0d58ab27d92adfe94b4c74c3fecd334f0b640f7afb9a60901ec57771d9c456c89ce7474121ddf0492c264f30886c62557ff612dec4e6b5144a4403faf7b13864255d55abe6b53d44e69ba734c697bdf128f7065e20c25dec3a8a67c451f2bcef078e6cc664b8cc61885d598722133da0d373e69a8bf603613320c7cc161e7c4e87dfb4fca44bea138645e837e92cbf09bd5a5e625895380f7b0972caf573794582591ce2762894ae07b67ddcd2accda5e64fb7f6d879f6569aacae1b6fb6c67b0ca63ddd262624dde761cd1355b6e8a09838ccbc33c3b58893edf1daae8e1264a0e88f98848d2555892734c0792cd995450daada5444f33abc3b1f1be67bcda5930f9289e1b65216132c90d362473db01f8710f4c2f1932db6673cd6c303b34b10cf305d232c9878d4586119878d04515e1d0f12cb6c4f0452752d4450f82ea521b5f836e63cccf6db2a0d445421f2c8e7df7d01f4cc3cfbdd4556134dd395)))
(pk 8 35 0x4c277f8eccc9302affab272bbbb768de356743f99866bcdfed8edaced093734cdb63d76afe2b1bdadb0caee60a82d1f0e7c9f9b027feab094b0d4272c219f7b0ecf7eebd0de279fed95c4f4235115f5db951a1090e7e2deea7bd4272525847cc4f9392de7ff0f8c29607afe632b8bd95b7fa358d69f90c4a0fc9c3ea7fc4ed27d2627bdd4f35bfc26f3318892f8d362585728bde186cec03db23593b6d16a29b9f7992c28877a4fbd984c21598218d5ef8749e5f780f12b295c4993987f40ac9d867df1719fe0f1d8bccde6d6062ca0ce62a2709d9b8d36133de986ea193abaf50420f43288bea3d2b89701f3667a9e61fdcc3f680f2f3d6887c27d90ccf98cf6d3a717a4f1095d2df)))))
(br 84
(br 179
(pk 8 28 0xef6103d5d1155b4d9ab44aed6f9fe06fdb0e121f0ed952d5a379c5cf558ac115cb8567a258187c4f4d98d5d53ef8467bc39474c5398afaa2c6505bf2b823633dd58e451799c4a19e0c0f4b1791e6c07a2d8e6b4c0c59af1d8e6e1663aab43b03f54930f3f309fe0f3880c4a2ee535e9ec454707424aec3efdb7ea8df38c17339b61669d1632be7af39bf1631b598593c5e73c0c762b6c8775ec2c124d3d8f516438bd822b7187d4e9b57d5c656166ada8bfdcf675682544aeab04ff8a9bf555ac1252d04b4d1a2f5795d44140f338c6ccc3a5b08ed1f80601b329f8c86099d85af604bda1c672f1a6cc8dbb)
(br 69
(pk 8 30 0xafb19daba3307311a8c5ade70c8cc48ac66ae47e3353b666c1067acd9d85e70c8ce7696df84494ef5533c13253fcd594925a8c7c671458aa76a70c98c0ec115bce252d12e8e2bd25ec7b05ac6535bbfd5b4684c5e123fa0cd68b79e6c8ff4c248db2bfc245a8b53b8c7f5e89eaa0622cac5ad36cd68609680f5579d8e9c4a2f00e0f0913cc6aa2d3d0cb4c837b4d80ca78b051251f85586b483213f9c5c7870451ae7b74a6ad8de7112968ec3d849287d49ada98395b2a5c3b25e13581b818cc764407fe8ae5661d8cc463a7491fba7d305a0fe315ce2142dad12671abbe2102bddbb)
(br 59
(br 107
(pk 6 23 0xc5e6e25a0dd365fb7e2b2581d3889037a238ab8ed24248b70f6806e920e2084ff9a6129dc685bde38a4dc6a729eb4736115aba530987cf6ff1284a3493aa03926f47f5bb)
(br 219
(pk 7 23 0x9314525b5633313d54b47a6783c135f34cac7f0bd4f5e5719b39c6e224d2c3d47ead0269316855c6ad1ed39ef0e3d9c493be0992494253fd9d4779c5ac115ab4e2761ed9dbb0f6715bb3b23f24a8e1)
(pk 9 30 0x288926996d3bd4ce2504c3296c2c398747e118b45611e981c96f399e131048fcc38c6cccf0cabbd38a5d9c0f3d61093c391fb4eb4c3ed49b388287cdad3ef9fe73f0e53e9b7d85244b12ce293252a30ab44d3f0b494ec4b5698c4a831fd7a22a2a8b0ef631b8d858499d4f21c5ec23bb7630e936990607894f603d07944bff51608ac03b35774d24efad719c45165c53395d82627171b7c4a27af55a71c16a7968f78461c8cc6e78922dd302ff895557a4f13d61a5cff6f9d87a8fc491edbbbe8cec2e34fd7a2b5bb6fcb774e6fbdab44a71d90b5a619105cf1287d4741b084c967b03926116f8c41ecc9683488a8d057c4267345603fa8669dcf61128afa77b490334fde331529a8864262f4fdea8d6eab5daef16de854266781c9754337b6cbe22551c4f25ab50607553161098ad7a24ff3feabbc8735af413499ed4eda883c63f85a5379b64e6c3af5a625b4e6c149b497130e61c8ca70998e99251f8cf096fb28b55aef389d8cc48e12e30c90ee79adb23d04ceedddc3)))
(br 49
(pk 9 26 0x129ec45ee078967692bd5533d876998bbd4e39f8747eb761eedd83723f0666d56af7f81db22794fa6df30ee28b5e968aa9307a5a03d9a0e9dbe071129a8e1b608ad2dbe41833be570d92bdc6a2d31a4893c229cb51649d32ab884b7124d68e22dbd1fcff73d1f871136ff19932fedd9949619ecc323d5bb15ee85a4a553f827e719ecb6a490512f7ceca85a47e69d395c24d8cac6ef5a69b318f7e0db394f8218ff08067a07e9c1e019245aaa0792879b4e033cdc423c6bd23fa5cc55501a9e0ae321337fbd80601b2b0775067653807873ddbb0ad229271df2999e1b6513c5ac19bb99d4719e3ead45b0eaaef389ec67bd71a9c7647e965bb23f199d895be7fbe9875bb3307a9d6eff4079bdb22b35a0d84fd61d555f168de7edbba20b41e9b73c932e831b341d38cdc6f63d2dd9d8c656b9d47618ba6e88ff0ab94407d3b382d3b2531e35a03dc7be0ccb493dd698d5e649713755662d346b294d4ee376bfc3eaa495bb0337476e33d80c364979bb59557f604ee99d447b5383ef4258b19b0af5c6d97ecaa76ad1bc067123f6fa5854cf23f5bb6f9feb5)
(br 189
(pk 9 34 0xddfd2ad399de19c59892af505bf2b8880e968b608ac665a38c5d154ed47388ac445b8448e1258cce32332592841559f8ef3892cce46dff1897566f9c4b29f82bbccf16a973112ea91fbfcc7cf0506a82ecc56da8b467cfa209d7779ca76156d16e324dbaef1996ec85a09a494fe70c85a8fd8485b3a66f9be9369d685a2493f07d39069339747e25c59ef5a55713bf8f0e5579a3416dd8e208929c52c257515a2c496737ce24f0a4df1b05314fdbae324def0ec0faa6791f8cc76252d03da7667124aad5995b2abbf0ec71ab44a70651f9990aaa8e71145983d16bd71e98762ba8a48b708965ea4c8feb46647eaf26c1ec225a4c67162592916afad38b8f0e539e7c3abae31fdcf054176ecf91c33070db743ea2c5662350960b7e67b09c45aaa6352ed32ad1f8248feb43356abc6a714da48b517be0af74192bb234fdb23d10d53655c49da80796a0d54a0abf7e9c55ef6fa9cef130395a9253a591f9d82d66a2c3bfc97c60b69c155d15daeddcf1)
(pk 8 27 0xc936fab5eea5dc6317a92e9cf6ad9ccdf0a31b71270eed5e9bed329f0e0dda5d6eb8c244f429f81728833d16ff812035e9c4b594a7a5ea9c666a23e039d8a7d31d80d858751c5a49f7876cf07b87b7655a3f05f892bc322512eb49331a2ea6dfa3b4481ef8470ed3491c6a877de1ea3f08dbb08164f04a9c7661df28e9a2c8fd7ab765a30e9315c07a5896ea24c7c57ff1a99d44dfa749778874caebfd1f8ae67511d9c51645a9eb55b2d07ce20669de987b776478d))))))
(br 130
(pk 9 31 0x388cf9f38cb54ef385bb69b4a453956211b595477942d6569e799415bf538f58583f13db7dec24b27ce2bd0387c66cf73d562625a3f1fe96f30fa0c251db08d5ee9b51d1aef388bc566b786632a31deb04210718b1d3b0b49194d73e94a9d855f0af9ef398c324fa9d45249b6492a4fb3c9f0a38890fbfd160ebd259bfe3029bda48fe881e6e54976bbe9c2682cd60fc362b4a449ff6173c4ac2d1603b6ce2949990e7c3238f18f403b34b0a8b53ee373c32db6168b9bc38be82e2ac1577106ab8de632b3d2c3a34d25e150fa480f85cf04f6c66876168b4fa8dbb1b0cf432b766294b9e1f60cb6f35a2dc6fd0382afc8e186b7628de1ce0f45faacce4dd61a52d21f4d70641998bba52ddcc2c619914eeee561add8a37983c69153f122cc30d8c8b9416d3b2de89d0dd5288fd13b5e577a29ace3828ba46f35b8f530d3f62b2de25599b14e3843b258d426054e74fd9d553d1dbcf17448a143bbd45b8c1e9ce9fb28b7e162585d0ddc0da1bc563f39cffcafd322bdc1c7e9cec54c3af03eff48aa388d5e9861971a7e421b658304f434e73c1fb48edc693447561907bf185e5c26b7327)
(br 170
(pk 8 28 0x1063b79a2f0987d169b35bbd871fe12a4e169b3309a8eed0f82cf84ead2d08849df3e61cb4bc4470fa0f2821a149a73bb12728cc4d46edfbd394e4e8309a8b14dccf7119f3fc7ceed1613597bc56b382cff138719d6c678529dac24b33b0ee6c493abcc143a0bc9d166ba2106a739d25e456b0d1d5baf1657ec14cf4fd7f2107426ac2127027c244a7c3abcca3d2798373865251696549f29f0e2f4d92ccc0e3be3194b7493e55987497990d368bc2c15a5c64b712dd4eef0f3524e22a46eed9d718ed0f16b10cdde2dca4bbd187a708f9afefd97ea2abe82c5ea7987d209a1486536121d3e053b35a8dbb)
(br 186
(pk 8 31 0x2a19b0a4d2261e9d2912a97608bc9ca72b3194e79aa2a0b17e50989643b61919a9dee53179d95744276b19cd8270b2a138dbcd2429caa8e9f9ac369b650380f470e51131d8feada2cc67c4f8674e7a6b6d93e324fa11e6e53294e929b3b12f0b2a1d8df7879b4e8b3a86dcbb6c6a0ea9ef3615161ccf0dc429fa8e2798a9e149d5a5567ad38c636071da3f08c61e9cd7ded2f31ef184921ab334a56e5953da5361b768377992c76e225b28eef40fd3a7c768b71a8dbb)
(pk 8 31 0xdb05d5e55e19e691fa2d3605619f2b30d153af11872b1e92c6f57b6d7389c6c4666334f8cce29f3b00f85870c92eaee8b1eabc9fdb16957c323f4d8af4e599344f95d68f56eef0ccc464f0f4fe0388724d17aabc1b99bf5364b49a47fcf0619245661f6c8fd3639d3abc7f1f4a2568ec8fd5c91423964aae662cfc7a2315d9d2e61db6676ec271da8a2c2a5aa70172ba2bf48fd6edea5943c478213e527e1b25deb8f3a0b446542a0fdea736b6106e27944eca336154b10b0b30eff4339f0a15836c123a74a4a722ca5eb67cc4227618661c8caddb0774ba9d176f106d864d03f0db09592cf40d84f1ed2e0aadcf87acc7fe319de98730e7f47e11fe08ed3f946dadd95fb0c33171b351b777f69)))))))))
(br 104
(br 179
(br 133
(pk 8 32 0x31198fa9dfe2a3d7fce712c23ea9b79ca0a356edfb1c277582078ac12c7d8e6b61179e77559298a763d8abfafde5441717a3404248a9e0a4ea76f5f53654c5949e7926287d40b4a536c907f1ebfb14eb3f3bd5fb786a29b7184b2dbf608e45dd7f7ba528d7988ffc1f4929dfec75f455fbca078ac5765379926df4c2589de71d90f85da39d6ef21f51a2b6381f460e7ff2d32cfca30aab5bb)
(br 161
(br 130
(pk 9 24 0x5afd89db53fc7c844f198b5eeeea13bf7ae5bbeecf37ec13f5d7e237f94c5a1f24508e4354d7a93ddc4e54214dd39c4873bb552f42bce7179842c7aeab6621a591a5a331687d887ba9095d50598a1429469c5064b02a198aa74218c2eb109ebb9d8a6337fa18b5561f11db80bfb074f6714184d7bbafa5ce0296aee25123a84c5d884471a14adc23aa4e2c79fb5653d02c4b92ca79497ef9ea4d91abed497fbe122d0c6dffd2bb16ac842d79bbb32295c0666d72de2ac84376f777b79519a6c7cea55574f68b62dc3b96395bbc89c3e8c8e2dbddd99d739915affa25de1d7703a87b5d8f0c3777fb0d676bd12e5753a6d456ec61dae9e09e18a092e57130566cccc663c977a88e10bd414f5bd0e8ac19365f9ed0f5b84c5a16fa8170a21f8fc3e2fdd483fd96e05fdb15e709798b43e756613d8516cfd1daf4f7823791d8cfdabeb8eafda0eacbb1987c86627b61636a4f1217aba5e5)
(br 122
(pk 8 27 0x12110a3da1143feaad5f28c7d3f7289568fd23821c89bcae19d52cafd389def037d4a5a0c2615a751a4d56b58470839fdaad05bd5feef8be132fe86193a5eed45591ac8fdac8e7144e81e2cbbe43d7af70e52cde25db844b3065590bbd064baf9efe632dbf53a88375749635fdab55625d197e7579d4f311785662ad993a5a6d4b2b77bbcd068d51cf6130bbabb760e6dc83f56fd85e1b2c26f7745cac5f8cb8a592a6562149ec133dd5844b5fea909752042fafbbe6c62c19644642f22f02fbf271cbef964a7d5bfd36a971)
(br 162
(pk 8 26 0xca7b1bc30c7eb2ff87cf604572eed299d494ec6a38d18295f422b959524e6213cbd56bd1da4a24d709f21047736612d3184f2963c94b1cf113d4f1bcdac19464621d703ed19c8a21db8b711d1b2d4f1771bf9e2c9284e63358c330febc80b78f41b6a621697adeacc79cfab02456ac6184777620c9a518f8a95bb5dfb8f28e528378620946c6f394ab0f8b6be45d610bbc9a6b08ec7b6a63178c794277088cea2a2d12a1fd8862a2351952a64b4daac4b6255ff9535f083e61579b89fab709e8d0984bc5f82655e6d721f35d1642af3d71781763282438b7c79645df087c96257875acc0a1363c8b6fdb2d5622f2f34d8cc4d60817ad02d95a347203a7)
(pk 9 35 0x20c30d98eac6ed9bcf5dde717fa8ca9ab469ec3cc61ebbfe88f6045aa719c49648831eb89eccf62d7c4051752917bfe6c7fe1df9979e4dbfd4119867527533a8ef30fe12b94107f5a3d87f0b1ec663ef309282a70fb54288f804aa0d4f4695cd6a75598bcd4643af820963faea93da887b4bc26bd38af3653d58ea845eff16b7f5f6d461d72b17e4a12aa415366b30b894c16c845ef33d8b54e12060444c5e11f30190829c6baf6f5773a994b5820bcad595426b70901aac2cb32f468290d394ef609a304e6c5744d2cd72b047026ad84e207063d84bb4cc08b233c7fff90c6221f55a8afc544e98d8f119ad171551de7259eea410c97872c19877e2d53849845bb30a557298c4356a394dcf516702ed4ab820195ab6f4650b755f763d72bbbc136acd70fcab0a45c9599ae535935cd7ca43fa5755611d26b15e68d5b8ded709b0655b5dc40677ff9ae432ba3e5351d7a037fd48454e1f1d89e2d1aa8ebd35b38e256c12719a8dbb))))
(br 137
(pk 7 37 0x9d0ba6dd592821f5269ad822ee5701a340f51d5b3d99d4f29bcc4ecfc9fca43b2b2b659f202b3a70cf2a0b0979539085eb2a35466558bbd5c781f55cb0f13a0a56fca1ec7bf6c1613bb08ea84efefd0192956fd8e857ab177f8151722e469fa8e421f3d81ecac44feacf6ad908371bc4aa2ff7b98a3a53952d1082c191db7)
(br 157
(br 175
(pk 8 22 0xaeccce43178090e3b01b8d844adf0174aa8e2321c863557582f507b2adcd9fd9be13b313adf0799d459bb534d84a2b57d82ad6135bc8ed2c4b7537efa431ab2cd6cc4105b18cbb27edfb2e4fdb2d36f9bf7d2fa8654df89e231983da67863bbe984bb609ec67972e820b193852776336b56aad17da6fc56b7656089c6a5cfface337ebd4cecad3a2072df1582e9f89ed745b1398c3a07852ed57712359ed82436133a58ce6ba38d633631cb2c244fe3bd)
(br 182
(pk 9 30 0x3fbff85eabe87d77a7e7e893384c135f08cba4fd0e96f0c4b6b7b8065a0d7f4f61f39a323f18d34b6ba4d64db22d6160b2ef43d817f8d52ebdde18b4d603f2dfab4e3632b82296c263339787cf7baef4fdfe2d1a9bbb9e39db2f6f49a65e0b7c20abb8c225e121345c4f568134b673d5acec4e0ac5c961f3777f85ec63bc879741d31210aa590c6a3b7bbfeba153fc7e2c22e447c54f3b53bff4d69f9a7fe8b60f8476bb6add6cb4cd75f22e45c7d3f6cde8637fd757a8b25847df0bb861a2daec2f398ce48b8576b56797b7968ad88e6ee6725bfcd3daaab6517fd9fe2745cc75a4a58adfb7422ff6be156b64ceaecc69e2a2ec16cb5cae2784c27b18c5af95cf60b7e45ea39a65a57c4f3b22fde116b9b3f631ea6dd558abf7b556c35db1322ed61ef706e6ffab5dfe31e357ad762bddfedf252ddf537c3707ca83ebc71e0f83711fddcdfef047aa0f929f777a8379f9fb0f8b7918dfad8dd2de46daa7ef2ae558f7fadf37f5d54eefd5ba7a91ab67a88e57420f)
(pk 8 25 0x76d6e3094c3b20780f2769968b74eee9362d47cd9670bc23b6a16a3f4425c451643010f8984f69bd43e96719877c3f7ad70139b1f113a80fc9989bd91299c078992d8a2b647fa35c5c56bd1af5d54139f9a6670104c949c6fcd888963e27f2117fe107c22467521629392d96267fdf45bc230ffecd92d023e44f5d215595c9d6e8b67e4162d061cfde41e7fb889ffbb675c9fb5db24b55bd37484aa4e11cfd44bdd738fe926a7ed7ad6609fbec16c8adae4b38f4d36228bb08cbe31f79a381f2105c4a672b93a2d237fa8bbc27996573f15d8764664e276a827173b365e53f7788d549d32dc5ae798bbf4bca85bc63d3f666f929ad54df2bec84b5dc66dffc423e78ab6b272adb3a635b662e559c7c9ae42c52de542525d6adc480f7b)))
(br 103
(pk 5 12 0x714dff99c5a84317f7913d82bf6a394d461f)
(pk 9 31 0x1589b0bf4ae6719ffc155a273b69a2c5f62c8b82cc50b4e574d448eb762f6f56ce2ccae82de97aa70253b4c5eadb0af6e731cc5ecf8d1c663ad682ea35823b5e9ed840488554276f2a4a538412bda3a82ab67145abe1373d7d613db1d7a02ed552e7156109a1a21d5981f561785f4e6616cff0ec4d8e9b38aad16d351c6614f623c6f3ef7ed4629890f95462c3c4a6731b1e5365aaa9eff14831674e19bc8a5162b9b72e56a108e1cab40ff53bd568db73c93ce2c712ef8addf55b58c5dedf033c8f9bffb15a4685d1388add469d8e71d919cfcab1e66dded91590e31a271fee99fbfe1c9299cd96b38c9701e62a9f7c9e3a23a2301df3d40d45a6aad933c277b654666ad3970dd549d4fdfb1c5554fab210cd099d4536aa3791957dc5bcc50f2a5595b08ecd36a78b70788d2963c446e4511bbbda8cfbc14bc8ed5de6f7c3915ede45b08ebea6c5bd5ddbf0e423e99ebeef5f0cddef3bef37e938616bdf0a4778269bb0eb56a729b7e2751ab5e6cc5bd828d31794dab9859dee19db88b67efb27acfc6bff3f69b31f56c2c4e57030f823b4c3e8d7f98aacc74411cd61350f16f416ef62aaeae52d))))))
(br 189
(br 161
(br 103
(pk 8 24 0x1c5454d83728c822fefa4221b277aef0d86bf17a6c1b91ae996ac59da985415484179dcf7e865963e8df361e12a72d6e45176d494575deab548e48ec80b651b8a8b0b55be21fc2a94985593d85990dde21b1083545ed77e8ad85b05473583c235a5484bbe6fd56d4bdd930bca6faa48ab448b2ff3cd0c5eaa6b54a2e5760a8e2b51f91098a9e8787dfe94add94562f03c59309648c1994e4ddcab52c145cbd35ece986fd4bcb0b3b6e1bbc84b38f4197ba67eb31bb83c93178117e11aa431adfb524990988ae5ea36ba8a66ad3b)
(br 151
(pk 8 31 0xab032275744a4207ef882c9a8889ac5a575baa55643be37f144bc36b0c57cebc8de4e8860cb72351661304cf8258ff93e5e56abb08e25279e7d5acc72ecc0fdf2a55ad69b09944cfddd460743249ab5ab784d7bb861ffa81624cc20b785d6366339f21e57adeecff08ea588a3116ac87a8a1d732556186ed63d7d118640f08ebd1690f795616ffe980badf5c1bb558b58f1190922f9810d999def298ce6c18641311cbb312c2cc4535bf1e3153b3ea3fe11dcf6995d8864682cce93847e646ebac92e89d63d676a199ac26674d97e9f31ef294b586ef3393b8ac115b4c87fc0f178b788dee57611d5687d5)
(br 167
(pk 8 31 0x8ddfb08eed63dfe2213882f3b8f06191ac8a69d3147c8d949decec5c4207b1faed5263c3ea94fa8b4c4f5608dc7aaf7c8aa585bca2f3633ab21ff709e1eb7628c078e4a6ef661f4a0a34660787e787268f23a6de183c869f0949a53282a3861a8cd6f0fbcf08d6b7e0fa576a284df2238669b079be8453a97785fee03fc9bf476301eddc21df29aa49c5fe1637ddea2f3378206ec43bffa69bb04cb7bcbdd5cc790b7ba8d7adfa8b3a8dd29ab28d83a615fcb4d85b054746927172a57b6ef29faab7f90a6cacf73ade215faac936faf5838f10a747bb3878ff0bb7e6cae274aceeddbfbd9)
(br 87
(pk 8 24 0xa913b1e9f1bdbe62597f9d45e77b5b04ef5160b4c656667ba8ed92df07ddf52ff22274441e08d4eb905f98835f8377bcd86369a7dbf792277b394ceac2183a645ad522727c3f8d189e60b29aa5e6332f13b067f83c2cb36cade894e0475a31d63726e357a2cb15af3f561b59b338bdb2d72256138b741b355982ea8d011079d15be6d47518ec89bfe6124a42337fa9da66bdea3a6bb3d44ff3179910f7aeb31f29ca667897ade3c31f078aca912c31f82d7e33dee5f9bcd72fe34a9336fcce3b314f894b233ecbfc23eea2d39b35ca72703cbcd963c4a94b246f7faf45607f7f7654dbb)
(pk 8 24 0x1ef4e53d5d7451b3022d093a8ac558aba7757ba8c9ca36693f37c5fe9f419ae2fcd6b242caf7666787c135614ccf759f3cbcd4e28e936c9766b2f198ff660293ef271c8bc8e6b983be9336b9427250fbbdbf02e0ffc84e4131fe98213e12fc72fd1070b28d5d538ed828d16a47ce1d48a9c246aa3bfd063b35a7d1ace73cce899233d997ef73a8b485de12831dbe2ff0785e271cb0b358ac0fd315645b2ef7ba7d85a0cf256a3907cb907a6f8bfe6c33df33a5d7bbceab105445a220859aafcd46a34ed3011d84de866d36f9add49327c8b2a0b1262544abaebbc3e9b03d7b5246dbb)))))
(br 137
(pk 7 32 0xd78494bf051dbceabdc45ba636679628e8d71a5729b6a2c9685af26f097045683029aa3e096a8295c0ac4f32d64b051d298ad451baecae83dfe065477c51ba8ac9a1edd7ed5dd7ae3aa9fab02811e7571722f5b2af682b9183ccde4ce7543d8a2dead60b4d85458f7ed5b2155d48cc2fff4ab57cb94d1d31eb67545bcd173106e29fb8771a837fe507c23d3b7)
(br 155
(pk 8 35 0x1f93b9e39615bb7416b3d956c3e791309f5c8b16bf45922537edfeb73587f4cbf468285ae7829ad2913b3a8c515e5e6e5db213423a37469166333b5a9f4feeed28c94edc719a16160995866aa2b2d121102139d9eea709d129c79dcf6eb166c78302985e7fc2ba726c8aa94e4e5f81537fa45c68a72753c32aaefab2aa8a84234719f6cf816b3ab7a7784d560f1ad2c225b8afb2ccfdf73bcde138ae44c6c94fd4760a78b0b57715b5846967bf907e6cf25713cf86627d94fd3e0411c9d4f87d7aa389cadfe897e71e04f9ed708e8dcc62dec143d8f7ed5dde41f5209d6fd5556a7a3424abc3e58828ccb2ff250751d51d456ea921659adeeed71)
(br 167
(br 151
(pk 7 24 0x5fcf235dcfdfcd6e31397f4d9688caeda6e7aca1e69ee85b858ac0f62df72e73c869f3392cbf45c4a078ad442640bf2cb7b89c1209f23508cfb7e673cf849f8b9be26a33112796314bc519b599273cb78cfd649ddcf9af74f2d76df35918cc1d0bfe3342a9)
(pk 9 32 0xa702fe50f6535e3dee8b0ceae375bdaed858ad88f2a71aef7cc11f2c4ab9f29e7e79d7a6bd939e9f2b0bf8c663255abbee931573ece55af6897a96179e4ce7c96845eb3113b1be469f84de41e27d0af57e0d775d9f56afacde7510652633422b7192cb239d81ffe5155a7ef3b6596f26b258940f19a1c71948dbe07bcdb3367e98f049783e4ea24b4d970d83a645ce731e7257ca4e97d9f93fb2e19f9e5d5b0467bf91f56dbafd83c03fcd583e46e47924ff682307a11179f9582807cfdd4b86f9a135960aad95dc9375213971f5594131e9dd903e53f97ca3f69dd928a761ce28932b21bda920b126c57ba3761665fa340cd888d8eb2f708e46fe657498b3de719ae9e9f85e6657d92728dfb209e48afee351c1d35b05ddb15cbbdc23bcc72fdc7a5287a7e4a4fcf2b35661c2c276cde8abf2c2a39ad1abd6730af688ccf3ab047ca8dd3365be563cecdc657339ade66cca55f911b4c4ef783c416efa7bb51a2de8dcc38a65aba913f2733a8a8cd6657571b4ca335b3216bd7694ccb535b2d))
(br 173
(br 133
(pk 5 16 0x1feb264d39d556f7119833609bdf1c1466963b22f46139584fcf79c0f)
(br 151
(pk 7 29 0xd74995c9d41aba9bc908e99178b5120fc34bac517f08e0daea2c5f209dd7bab56467c9cfbcc96a33c8671311b744e57662d5daf3a8ac9a6c72635192c33f95fd5b119d5bac9a6c9326fce4b5191234b2134589ff1ae59f2e7b27564fbcbbd85164b09a8ddb471e44eb26991b15da87ed4dd27fcdb8416bf19e44e31ffba65a7e9e1f90a33cb19d276b)
(pk 9 33 0x1fe09d5a8b0b104d86c15162de735b1c49cd92d96e30269f07ecd823946956fd46b593ece9b51a709cefbc8312cab798fc9d76576f22907ba61eecf2c91f1849ef173cef156c793af14da88edfe9d7984ddd92d968becb6a13905f9235908c1e568509b8b7f82e84ca73758c937fb1598edfa7ec681e03f1fbc96a7bcdb5ca539b506f5694a9e8d56c29fbd9a8fc97f55d3f7822acb1c738f4a594c70dcab79f6a77919954c888be6045ad905bbd4613d3b7556859e55648aef53b758acb5dd3e9331447cf0529e6c9636bcf1183c11a0b318ededecd562503d8e0aadc18a2c5b1d364b09c1e3e4f8ce9c4c1ce3dddb6bb219d3906158ec27fcfb151a169292d4641df20c15bf3bd988bccefd963a1e1356d46121f610ce2c419f30afaab4188a8d36b245a9e2e41d125e983affb35594fd965b2a6dfae31daba1de3917a61383c17dc9f4d829adfa137bbfc0f258ec4e13f9d4527f1c55ef969bfb501e4b0fa2fa656d7)))
(br 151
(pk 0 0 0x0)
(br 133
(pk 3 2 0x6725885b3)
(br 175
(pk 5 16 0xcd9de9533e13958178ba6cbd4b198f953be595fc85885a17ba8d06a7)
(br 170
(pk 8 30 0x659ac9b2528e103f85cf38ef46f2f44cae963382737e1d49173e11098aca2ff0f90d5d5fe7c9d2151f910c18f3524e7fbc992efab56b7c8b392afc32a7b45e54a13ca18d7c6fd84af50655cfbcd46ccab5927e9cd666d76231cb7ea3a8b8df1011bc4a237055b1127a92b84e25e49bf318f66271f73d06a337e9c2f56d858eff9f15cd7177b9b563c177956cd6ef7b9d536ff6ba0f28c19f539ade6cb4daf565264588b79c71bea4d6f30178b56b0b313c5718f8384051aa737f85b4cc7232a53a4e593384e4a35886b7fe12f361e70472933319f7866eaae6bb4e8bfff13c679b5fda679ac912a54e1ce12b23445ace3d4f5e8adde29bbea50ff72d)
(pk 8 27 0x17b8414e98c6cd44ce69cd847c8c64e3ef73c86ec1baad177fab62b716272fc858e6b3fc27053169371882c7664b1d811c7d92add493fa61d98526d35fef7bc49aa449cf9e67ec1571783e5f74cbd55837474d6f721dd4dab7b523710f78e5dc8e8b46b241f8bf5599a1e2941952ae6d50646b71f28fa64d83ecffd7f3a92d4e0f1a77a0dd89fc160f31a35cb9ac1ff20dc07ff95dee8b9eef5b5307d5b6d5cb9d58e5346a7fda10f2ec20b811f1e4205927bb91bc9ac1bb15567fab882c675b2a52d363e2107b27bc03d06a74da9f05908bd8a6b8d3a884c7dbb154f7c9498a078feb95611fccef6d57f2a6adbec169bcd5b2d))))))))))
(br 184
(br 161
(br 103
(pk 7 22 0x877c6f7f856f12998484e0d739855d85bf58208c1f956906ce5e9ff85de35ef5995de6a411f21f5bb952219989377d30a7feab54a8e29afc930971088ccc5c45eab616024991f84abe29d49ef9e37cc23f7a7b46823a999c675f73cddde5feef2be53f7fef2aeca3b01515debd3d82603830500e8e11da6da87c5e47e55bfd0666435f588cbff820f)
(br 81
(pk 7 22 0xfbcc1fd923f26c4d7a123e079ad95b247e055a04f650dfe2e1f997ec953deeef7475dec447e4f91f9989f9c09d587c1d7ba3a535697e9b05d79c8fecb99e776f7be856799884c3eff07b09ee637f9ac0fa2672990c4a099d95f2d095bb2ddd491fc682f668d23fa30273618fc23d17b1b2792ec790dccf66439f358eca62d03c67e608fbe29de9ff46018971)
(br 213
(pk 8 33 0x20be5ffc1bef97e8e9dbcaed2e93a46896991f9ea8443b2ed0ad8886f50f6553c8d1f29bbcd705e8e17bbf4e6b37cec8fc5e122bb891f36abda3122b060c27ad0a1beca0bab2e5f83dcf57d4f15a88a8d01a8c3eff0a83fd9925a20c1b859f14606f664fb863bd7ecd61237a9eff3d8cfcec791bef52b760853e351cd1b36162b37c9c8757cbee4aa4ae97bdbd5dc76c15683eb5d9627e8c5bfe54b14993edfa38673ece6c82bbc56c15690a8ea26751de82ef7dac125f7fc1e4fb7c72c1d327c5b3641a1ef37f95cd612a30371)
(br 224
(pk 9 25 0x7b9e250fefaa47355326ab84c5e9f27327dd6ecd7c2c04df9866fb5c3eff49afdb072985d68c107a6ce266f56290d95ee0dde98e2c2dae1f7bec8ceab0c6bc2cfd079fb6ec5e0ba8b2cad8f28b5c3e670901adda2eb299de8ce8fbf6b2e42f3388420f7b9c74d5265d9da84a4eb3ad76faddb773059545b511c71610df0aff2fd9b9eca86f713bbcc47b1f30d1d6ec13eb9c5371a6f968c23b179ef7cc42b788f5c25c7c25ea5ee2b57c25edd90ec32f5845ae7bddfb57d8207add81631263333854691f945c5b531ec6ef09d8b0b19e9addbdc63bd0cf7c175ede576c2cdfaeadd9260f01ebd01aa53ebc5cf6569bce34c28151d7d33c26c7bdff67f81ef72fc174afae16d463882b1ea7bdc663efd9537a60f1f8cd8c6b67b0b0c6cd3794121f0794fef2a4f7ad5bfae0a427cc8fca7b115daec7a3424dc77c26a2fd8dec2c91536d33dff83e05676ecbb)
(pk 8 28 0x14e57f37a90a9e53310f83deee12c4531a788e49d7bfe8b448a61076ae39549b5c7fe84feefd873a71a3fe358ccc270a6fa1f9c1985279f09bd7a7819fd0677c07fe4fd1c8415b237ff54da601d5a1ef37114c3ea73df2bfc4c5f7fe0c8d29bb43e43c9deeca25a30c454ffedbb0df0a1f79d5afea0c26d916afaa3bd10d47192cccf7d3d495442fdae0f4dc68191cd6612f7b64cef56ba16378bb63d0649a6e7c0ac4a399d18142fd3a09196980ffdded943ca624e8e0901aa6f5464f94c23bd57d048cb4d0585fde54afd7a5d9fe842eccec5c49f54af48db763382deeef312fc9363d363e7f865b24d88ea743d05abef75eaddb2bbc3e5a26807fe89734e6c26a95bb7ed5aa37b)))))
(br 133
(pk 1 0 0x11)
(br 137
(pk 6 17 0x2099fd5cf3bb2356c4ead0a35b11881e5af318583e7e6d4c1ceafe4a129acc57f7981fba35ff847a683)
(br 155
(pk 7 26 0xf29f12f7a88b54dbf64b51b1c63f9663ccf88bcfa653b9e7131430e3ffda18cfd1cab4f9691bae6eb4c252701d9188e33e84d324c5a31ff6b27d566663010a31ed7f2ab5f8155663648901ea7359d9fe1f53af16eb25568eb672c8b790898c9c37e593f78a5279d31d5a7ba65fecff6ba9)
(pk 9 30 0x2707c0485262f8ed4bcd9d00e98935ad9802ad51a7ba914985a7ee6109998521f675a7da09999bb99c4ed305ef0b7c8143eefab09cec54ed67c358d42951b5c6b2749aaccee3510ec4da6519f0f627a94f852a5560b378223a9319693217b99ea4bc66c12149666126873aae2127cccb69cd351c185ee58bf82fddc6a9b3d99cc7ead19e9936177918c9c7c1f3184735bcb6ad3cddab651ed0138fd4fbbff953927e9538e636f94dfb46b9eada8cbf420bded72e8e99e9e30a8e599b4c4e3eadd4a7c5ee3a1047f26d4ed4ea3d93fddeae63a6dd4ef53fdcc7079527ef903e7e34ddfffa87691d92b9be6b3356dda4e53fdc6b56dda6733bd31bf4396cf78aeeadea13cfd3607afe69bbff2d04ecb458bb80a6cd6ff792b97bbf524dcf81ea30b9451d962f20fc9e67fbcd6f301ef61233bea63d1abe98d7f03d57949f712d0ec29e44cf20ba67c4da917b2beb8d8b1d19e9a7eff22debba2bebaacdd7f9b507e345dd477795c898f43946c98d1df2d77fb75a667272355b6b27dc4710b52337ad18eabe9df16a784e07a9f1a7b4182bcc1391a4463d9c59efbc7b078e6fa93ff104f8c7c669b6c82a0de68611a36bd3b1)))))
(br 130
(pk 8 27 0x27a0c5a3bcaf9d00f2a4ddd84743c674b53a027967849578caa76da863941c96d51f1ef57b424f2a10e4c7776cfd467a1ef5cb0516969c8287ccc8d6ee0ba2d26ae707c9cae6725df0f29229d479ad743fc91d13918159e07f2bdcea87b15daf511c6b110fd50899a76a4aa0a8e8ade4061f53d19c61f36b5642a3538991f95655d52acf71a13c042816baf37f95665851f7b99508aec4fd2af2c27b5a9c85fef20a1f0c3f541dbb)
(pk 9 23 0xe7b29523e9887d674a5ba4b21769ac070649ece59341fa2e8d7ddaa4231d1ac280a346bc7179389321317b98ff40a147a92124cc5fedd7e8fa4e4a095265a09e9cffa963849b25a2082503cebf4a7130ec2944ab0a2d9f73cac13bbd559b28940613d48b6fa5396552ab6ec2b418289363cb19a3f3fc33e0c867dda77b123f3d45d96aa411faa71d4e027b2599e451a1741ec8fb8b6fa650308eb299e7c06d727b140b5254a59972c4aa31627fdcd76aaa927958a722f16afbf54f638b7bc8fccb52ab29109955233aa8bd5abba34d76ec6786f31c945a9333a8dea8875c142fa92a99e8bb7e63317bb54b32a4232d3184c16e744893aeb594e33abb760ac9417d919a3f15f293f9ff5533c85293185e85b5cea8325b757ae31da89993e1596a723f65a302e25335bb73c14ce4b6523fad)))))
(br 99
(br 174
(pk 9 28 0x19aba25270a2156ffe6233422b51d1a763921cae8ab47ed3dafa5fbfcff73de44a0749c3613ac8568dc4b54271fd0851ae3479d9b10d7e47f128844a8d282c2dcf52ea2a893a4d173e0fa616aa624983f27094b0ec172c0fcffa2bcd1a03d9b2c44044e5f92c4c336db11da3456f2a249d3863571c339f656740fd94618cf9e8d0ec9e2b55da0f3cc589f3983c73a1656d09cf6d9100ff22531a8a3a2b1357a379ffa413c940c73006e65e66a2db319386755947c559ceab3cdb0f49c063798d5a6751335eac8079cf665712b8cc755eaad212cee86dfb80e07feec7f207e1b8247cf73deacacb235b986339f92736f74075426a2c846fc3852eda93b5a0b0d64ed76f773018f36bca61e8e6dd3b2cc3c584e9335db280d78b8fc9872f127c72b49d06e8d79d233de85601b9a1ea28d3dc619ba272527467a6aec96804c45f4f34e3fa9a2741964391fc452c0422570e6261ce6571ca899cc50f13d0694b6be652e37a469ad6d6acff070ac4ef2663e0783179ff4b338b8c44c8b918b4c3e51da3f)
(br 184
(br 161
(br 158
(pk 8 21 0x35eb9416b0ccee7a4450c31ed5a3eb047fe9fa89c4a52e52e4e67512ba44515e61b043227f049463f534f2e0c9f05cc8ad72b3fd1ac7bcdddbf6bc5b5694255929835763d75f29ac36511c0e8bf664198ccd5631fec25c791af68e84b3e139aff987ad44e97e8ea344fae056baac870c9266bbd2fa577c6f97e37e52ff0a9f568a8e59b046a2b23f51338cf4d4c1ca9abdee49a8b04562742e9f43d871a99cab27d9)
(br 59
(pk 8 33 0x1910d9ab8f239bbb0e02c112db2f779aac1752e5f98b6a131784b0e0e2bcfaf444736c81cd6430ee9708f0b7c49e09386ee5767444b0cf93cd388bb064324c0cdf2b05049d9a9745d613587b3ea75ce2b7960e99e51755e6ee669f1daf5961de133fa9b511b64aec108e2b0d94dbe0b94e9fd3c2c674cea7ff0195dee38a999e1264e67538f857cc66c57ad2a27f893df3b2d06b0c99dc708ce7ce433ab04d1423af100f6483df364a2cc8945f700c058cc131f9f15cec29851b27c3ec483f5250c226bc410874d69b31161c0e9f7b0bd85a9de61f0555ef9261b7ba0d96a2f50ae9864738716aa28f6c5cf0908622cf0866f60e61e9a0face61cacd31335af48fce22763)
(pk 9 28 0x5699c27339f199cc72d627c9cd6cb20fc98d2633d700e891f871adf51c55a675151c8fcecc3fb996f273514837a958e5eed92519bdafdae1f5141d3590e0ddfe4333a354e2a2ad981dfe2183f330dd3b4c2fd2197a95a4a6c37bc39b2d3514d6257f80e88ab7b6207d9bdcf3ab33d1d19b121c3255fa94c551a6b8319c3d662630e3d07ecc9cd73d8d5da1f6521c176f83af7152fc48bf09f38559da1b94c1d6619ffb3b2eb5e4bf517130e0713813ca3f1d91088459de86ca1690a5fe5391ef82a4e57ca6cb99ae83673cc56d3ffe1c7fbb570c1760aba7143a61f024537aab1b2467205fa4db26b2b3121cce396fb2e8a138909c1c262f11253cb29cca6bd377388e4ce2561f534c1d316b8bcaec156bcb0ef6315ae076cb0938447a6eece377da8a09e476fb2cdf37c8e0e4c3d76d5b2a761d959339aae20c9c44ddc94710822247edf5362ed6b34b)))
(pk 8 34 0x1e6ff6939813f9ed9fadc3abd964fa4da765440f0ab332c0cc6737ecce87bdd297f9c7ea6fd59ea7acfb12d6b8423596cfb3c711271d3f9290c6079fd3e39df19fa8ab6a336780bc895da1488d5662d2c3851992dc60361c2d49a52d2df09c5ac701ab662e355b7c1dea3e07d5e49b3da406df61c974e02ffbd446ed2b54e71ffbb47ac7afebc447871d8b51f8df0380d5b0faf4ccdddcf187da999b56b23f2824ef25a39b39b26b5156dee72ab2b9b2a2f746bc91fe95fcea637f9560f235a556dafa80666c4960a18c1e7f6be529d96ff72e02d214b3a8eb0ef2ed01b2864a67b16894e60a360719f0a033d9acfedf71b2de55a636561da4961fd3))
(br 133
(pk 7 25 0x35eb4cb7f57a0d8207bc8ad446676a3b1c21667f4687f0ae3329669c08bd8ebe9cd6e8f44e42660abf8e5c6a233633394d13a5287afe2b05ad57b2885ae7f0f522434b1c90a4e1c94ab6aca7156eafe07bfc46c2362d)
(br 101
(pk 4 6 0x5be495ae1f6384d87)
(br 171
(pk 5 20 0x12d7e755556ce6d71db32cb75ea1490e4105b56de82d8e8d012f5d85a6cc6abf46a48921)
(br 153
(pk 7 25 0x42671566ab854ead13b4c9dd94698a8ef233256288dea1cccd5b5e2dd6d5fb43de663b2d311b141d1521713d41e1b1ffeb56109c74d552410953155b317bd57f3d8840f77794c1278de012acaa2c5ef5254685f1d0d6cc9c57f255d38ab66ad1385ef7a656ce2062bdf)
(br 161
(br 97
(pk 8 27 0x117425b573d4472f0cae6567c2db19ce70ce3ebc351138ed8c38e1ad1280c4bab02e673f82ec3e8aebdce56b58cf4eff0ad6dc5d2f4fe7b1d81727d72983694c18cf566241ff80e970fead01bfc4a6f003fe1b55b0e3d31c1e5861cbb63310921c8496318485c26031d891c106bf2c592b92996914eeeb4db1da9d855a421b73cc205cb29694b15b531a9736cbb32d5d4fdd8c75e7a028bb63bd3619387faf4bf1d84dcfa5de6ca83157ec726b0485c1b9c58c4e0dd6aacfe258fe6fdf32c6f85c4eb9c26439ae973892c0bd68b9def08e2df031bc836f929b609ad67017ad87911ed5a0b35a1753a1e3790e45b358e6d107e4424d86adc265b2a1ec5191c1fb08195aa0946f47f29705ebc0b93985739e70b8bc87114bd3)
(pk 8 29 0x5683fe98961319ac5ad521d092d0f52ee789e6b2990e131180d845789d34322e6f1fe26ac13e9c239c9cf61c890f617b0274fd415a71d5ffea436135f92b40e819284369d38e4870573ca67b01b08944e04271670ece20c87d5290dabdb62773cf6253d40d868801d6aba27bcef7052bd4485b646aba70179551d44d848df304de9e60a4e7bd709c84a675018942679fab11ccff2bd73efb5d4e7b4b16af5097ba880cecaa61218ac73be033d4ceaa2af243222f6b84fe637d2de7e22589b4d8771))
(pk 4 11 0x29bb598892c26277321a8e7861d31))))))))
(br 162
(pk 0 0 0x0)
(br 202
(pk 9 31 0xdb09a92a6fc0f3e549697bded224c768dfd07da71ad52e7927174b22227952c6832b8db61cff116b36cecffa96b2a4fea28f42426bd6ba4c6cb993c126ccf8ee8e54867618256b6de74c63599e5a3dce7173dcfe0e4e0b49e9c729b13752aef52b11d2b7f9fe6b56c1f59ebf87f255ea0cb2549fa706f6790b54bd4b2f7335eafe031296867958565af0c3eaf5b6ef7a9657f31f7604e5a9f3324f65cf5fdfa596bbd507da3f454b536c3b8d7f2c84ccd06e7bd476d7d3446b93b6d3e39319ed4f6ec1cc55872525a377a9584c937b95ca0afe8312c262a76e7b7ebd3db8d4e66b77962895dac1fbcda44b2a51ef13c4bfd1a4a9384f6ec5ff49682767f68ff07658889edf8f49d5bbe7a0db613c5c9fa739ee6f50786d44bd97fb6d2943dcd13c49c1939b7bf5bb2b8e596635fd171fdeb9454a0c937788d4e952c6669f416f33f9504d730af4ab6ed0c74e5a6c9994e576ec09cfec951147642ca8938356cbee97694e5a12dbb5ec7419e54d9735e90b0c373cae8312bbd6ecb24eedce8a72b33c7f1cd0341b9e4999af5c79647430f284fbf1f3d4273fb2a3f)
(br 174
(br 94
(br 187
(br 130
(pk 7 22 0x2d63e488089eb707e71b3178ac63163f94e7c4f81576904ff24fdfc7f2519e986ca8b3379c465708c1779c1fc9ad24e26ea44d7a3cdbb71bd4f25a2be527cc7bc4a6ba2d79cac65ef02575c67f1c6464b87f318ba72a99ec391f9e6a5944b826443e2749c7fa2169522b69311fd549ff20711a3b64b)
(br 98
(pk 8 19 0xa29b2786d788752936d899e548982ddbad953a4c39879fad0287c553c56e6247e9f66e315b6c98cfc18cd3e3303b4cda884e2cdb57cdb66e333ff4ff09f3e251996ab552db06eeceb45a8d628ad5dd06cbe78d94fb30fc8fc882b11a704b8c953efd6ddbb3d408758756e7de6b769bdb12ef7c1b48c7aec5a6bb8b8c45ad619d5a4d6f2327d6edcc7ad145c46735bb4da98e76f940fd48c7662799e2b1bc4c2a1f7351d876593a77c1965e6e3554b)
(pk 8 29 0x22fbc2635e38ff2b876ba6cc3d3ab62b7b21b7abddccbe852ffda33def54a7cb3e13a5854aa099d4ad9f2abe82e80b1fbca7730fa12cb6529bb41598d9ff299b245a48bbae637b9294b2751739b25a4aef7652a278104e2c012b327b29b15cfe8b45ce63d9f33a27251b6d7122b2163f86d36637bb290e8b934a2ea15979fa636d9b24599b68b7b86c25675a039b24b4bd491df30241ef40ff3e65915e89c4b25a9538c55594cd5fbf9478379f194f5f50f5bab67319b2a2e42aa2a3ab9ec9930615059f09f0ed7768f82bbf89dd93674964c3eb80b2439ec8f82a7f83217abfcc935b4a351d6203896a4d96fd47418ad3fb76ec2bd689d36b768fc139582b1b3988d95b61d2d)))
(br 209
(pk 9 26 0x330567f0b3e1f76b1d52f529d887faafd039f16abb5fa736395a0c769b2a494076693430d9e53b15e39d7184e5a5486f275eb8c1b67de41e591fb4b28a7ceb2aff6ec18727c5da94f81fb3512b9daa951322a6190b8c949fc9c10d4fede2548d9ff4e55622ae1edd96ed1feb94b92c0fc25f0cac56f0ac7d08ece97bcf36ef106d1fb2d96b4c39fe8b0474e1cc6a352679a45b36274ac54b10fa52e7bd545945ae39f14fee6261c94a742ccf2a5d40ddf68333effaa6ba8ac707efd1970ea39899f3654b36919a19872216f7ed8cdff06548d7e3aaa74fdbb03f398e686aa5908e4ebcdc68323f4bf226cb4aa2d4d98908fef571cf8391eaf3d30ce6846a220b9c60f947257458e3d3360c365c91cda5da664614ced9e6562251580b62ef8ce62253f261c76669f3f98721ed84e9d9cf6fd0588cfbcb5c4ebda3527fa59dee30103bd47f331dd391f84e55797bbd69c5a2b6ccec853edbb760f)
(br 110
(pk 8 29 0xe7ca56ec2d19d495d9b71b929b76b1f81e21861b60fd98e7e7abb8d86f3d0e6aecac4a6aadde74db63b6f0c26cb15861b1d3e2d77bfc8fdea5933cc4071592c8fd8e186aeecb1ee7494b2f5d8fab7f20de23b3ab733cc42b576bd03c43ed2e73c96e323f51dee2d5384d4bb5dabbb2c360788de222991fa7ccf39c7a8b230176598f91135bd3e57607f16a5d7ab77268fe18f7a2c8fc631c8ac6c5a15edbdd7a61c376ecaadb7faddaf5269cdeb7899646fe13a08ee60a25c8dc848717abe134f84a358e0e1863b65f3c96b1fa2e87d45af4478b6c7f15ec88fc54cfa9c8fcc3dbb0fc73ae13e5636b76d764f928f417674464a79e11db26bb323f65af145b0e6c71f47303f2a42e22a28b5eac7db51cc56eaefe5966d9545be44408e5ab77e1e1c6b7c9a5745c133903c48fcc63fe5)
(br 77
(br 231
(pk 7 22 0x4e8d2582b0e1d85e096c9d956390e1d8100c583f8709cac266bb64130789e88732a5a13b6dea7a9145895738d4af1a314ec3bab7bb62242c2a7f474cf5e26c8994fbd07e94b143653f5cd7623989f952c1ac5c66e6632f75c274b803364b33128c7c7e6a42d61d943e62b869b050b6369c8fc1dd556c873594dfe3f9b24a8e8a7944e628d016ddbb)
(br 253
(pk 8 28 0x3fdea591fd473586b2d63cf9ef5426312ccd85adbc393f2935c76bd07ec74a536146296e30494cc5ee09aae5c84ed542690b64988ab2e6370d1d53c8609c990e7504ff84d8718753220a9d969aec3793c68cc678f7a13a24d68ea9ef2257f8cf9b33023fce649acc76c3ec9bb87fe303c426f2975209c3e134b1db0e8fc2b9d8ffd9250f78c3ba95775fc9fd719d2e2b7919d382aa5e9f0e538100eddbb)
(pk 8 30 0x545a8d03ffc154c4eb76288d164319de81eaa0fc7426f71109c3f83d6ec531b5ca8540fbc4e333a5c2733c0f71ff9b25a16b1a92521f8c4db3b5fcc64bca833d536f71bc9d1e89ee3319fe0f33cb283f27fb2d382789cfe530f937555f7ab1c5e427ae59f0052cca5a5955334db8d07871eb945ac3a3f0cd54edb2e309aafa358e8e8bcf59f19929ead653e1c561fc08674fe4256cd48c76edd851a95bb557f8945766c3a6f64678d81e2bfbf5ea0faaa66c55bb61f5c272d35d4ee781e2b76830fc8d5bb9496ec9e2456d98bdd36bd41afe2d61d4ef55bb2b191506b70dbd40f15108f9433ff4da3f36d5413a736e7c8fd6efc85bb0b5462cf23f3fc2b19e4a56a4aa61e9c76db2d18fa89151a3eb70b4fd6bd3aa5c616aa5172757078c3)))
(pk 9 25 0x4f9fe1dd3bc8bdc60e8d5873dd360faa273cb3db63f8563a11c62b215ad866c4ade760c83cb3e64d1cc91f12c77b2f35ef78f33e03dc74e62318b38f646383e8964cf5e86bf2d9db27caca73b3281e4e5a6533c6f259c6cde61462abae07603fa2baab7ed635911acfb8fc2a026611c85a2c968bb2899366307e4b6fc26dbf233cb1944d55c6ef2168bb2de4c4168e33bd32b0e5b952d19158a94829fa045acb1fa91c6144ed908ecb5383e66ff674aa1596fd63e1d1a03dac66c46752dbb76718ce6d1aa2549d85acf3ced8cc0f79a585b7a13b5828cde55f0571a340456159d92e9ca93519854ec4e254587664f99b51d9679622bb5bcd7a18d5a7178982f3144e54b44a35098454e3786d297fcd92c7f07f8d078729d16d929d9989c64a71b59872b09f6edd855ef61d949cf203c4f4476f5514c59d2d20f8c360a130243b275ec5cd721fb21b03f6c279c8d62671f8612f0e1349a6b45bd728739632abbb7e6a4c3a3f38dcf29e2e1b652c9fad763e1db76eebb85d)))))
(br 158
(pk 8 32 0x836ee57322e746f0d6cfd7786bf81e3900f7e2b9e8958e0795b7ef7151e81e2f345d091caf536667b2584e76bfb8c28576c2b83c2b06c2c72b9c39e7d10760fcb3197d27d9f4e29caedd849eb8ec0aceb8cf694d4b0b5ce27b9e3935d8ddeb7609d06f54db0b7860fc72d762786c0f2b33256fd7f1f45b830d460c2b8b92bc36b0c23ae76fdb6bc4725753b0bd92a4fd2b73dbf03c63a707d261b5bb01f96d95044b47e6de5)
(br 130
(pk 9 30 0x1b546e11c51dae961cd2f622c551ba61a3ac90d84ead09a7fcdaa7d0b13ef74f1ad3a79018ec54fd09894d64ea2cb2bb276341513c874fa3affbea9e141293a894cd6668e8f644393590e737924ccce3f9b1d9ee7ca78ec4c61e7ca29dff6786de52d274931da7c060bea79bf92c7bada9c8fde44f5b13b9d11ab5156cf2acb0522fcd4f09bdc2766c4ffe42cab425485d5e8ae27e33f55bd283289d92cab4182e88c9d111cb2dbf15a9f4e06a567d3665a91bdea277fd7a931ff3e07de7f814e6fd55889392dc6bfab6f55391f927171e74abb80c16bdd5a9c152e94c55174f91645e6ff56edd8559273e4e3b458762611a2db13a06bd79a9cab22ea4174b4be8b4a60ba1324c8fc157aff216f3419761d80e2e0eab64bed19e2d098f5e1af4d6ab1cb7eb767b3dd5d87458ad36377f2a26ff6d4ebfab68b80c969f07)
(br 98
(pk 9 34 0x27ca095b0f8d4e613db459ed36f745c962213ff8aed6c704ffbc65774353e51cd44dfde1bf482d7ff79264a61fb427c50523f6b9a47b2d0ae557ca6f18a6398974b65c66d9760724c7ccb3e692b7684a176cc0b85b6b0ce32f19e39384a442a37b49ed968b7f86f734b02e2d23f12bdc3612e1f14283b66925a21b915a76c49b4abb22e09e534a2e42daed9a41fb9861bcd08a166b0e1e217453dcc72725f69b744272b0732a7b2160eabb3798bcf10b2be77f42704cd9ef5ea42d3985b9496ed1bd4e47e07328b76dfe499179ff50953e02f3e530fe5832c89b391c566f51c6a5303a0c84d6f309937fe126dbd90e13af1d96b9ff171163883212725117ff6bbb58e930b4931f2593e66255141293a7c4c49890acd9edae4224c7d8ee7d49b69fa2a76799407e4bfa22adbd51753dbb)
(pk 8 34 0x3499f5251cf47d5392654dbb111684b1754d77a889e45c4bfe1f9cc6b6ee2f6389721d486191defd9511acb405d7218b76c6bb76a72b272cbc30a3b9a435754d24c9dae504443627e16395fc07c2d4add8d6ccd70724d8c67add89e3d0192db60fee735d5c51c2f9e152735bab69493add95fe8c71b6c2fc8ad643c61b5db9e3d3da9d37b21b4a5fbbf37e35c93275ea6c44264b09cecd909cacd9255fd36e67b33282f0ddaa767b4917b7657831eba51f8a20ec5bca1bb9b24f95926418395276bd67a9d4421d924fbc8fc51d92d2badd88cb24e6bde22f59f17472bfb2e74ef0199e7b45a9dc66657517eb7ebc594ef1bcb)))))
(br 137
(pk 7 28 0x5e89d5b421dde1c14e6b8653d76295ca7ca4f653a87cb22a220aff1a84f1b6426a227617973c4276a904f6c2b8e1dded52a96987430a72efcc2453c2db21cc4a70aa9168fd133b14ef4f39a842b38e550556ebe2ce294e4e61f7ee3016630851aedcea988765aa963cc36e2cc758a0583515e29486c4e4925)
(br 194
(pk 7 28 0x12a7299872b0f78955b0132f186cd68d1da8b14b418612a3a1efd94d8a1b65134a44665b741b5c098ad53f896c2d92fdeeca71622a96d5a3a550a1fd1f88fc96ef5553e1c153b8b85a47e71f5)
(br 127
(pk 8 34 0xd730564178c62a8642f3ab69c3e47e92052b2b4c75f31a9749afd83f22dbcf4ead45c565964b0d1c43276383e81e597fa2ec22b790f8fe0483e79822b45dfed6a2339b1654d16e309548a7079c83e43b2274451a97427f9bcb2484ad2a8b84564a7a22708cd9aea6c203ffdb2e31e597c6a7bfc0f2cbb4847ea845c44180f31bc9e56ece9c722b6154a48575a8b6cb8fbc21a93c91db0887f12f24a538f2ad2f13db02cc6c257388aca857fcd6025395d2c72a3886a47f35c7c54cd92a2c24187b25313)
(br 133
(pk 5 18 0x8383ca0a7ffb7856fafd89c76cc0f0d9e6927fd595b858ea38ccd4ca3e2d)
(br 157
(pk 9 32 0x8a58ff94ba4e86c1d51cd643bf635027a5854f5e198d5fd77ec49de121f55afaafed83eea099783fc6337184ef4210fb310f739ad4711259d863789387609f95ee083ec1571c621ced9d2e258aedae04ac2779a20c30245602de7029da88977bae25e09e6af0811cf2118feb83fea7962cc2314bbd1a2bd7d822b0565825adc6bdad049291f1ce4a1978fd5dffe15b71f96de52d1544a7673dcc035d7f8e5e190c250adb1a8bc4b9b30d100f928969566b270962c7fa584f252bab415478c2d6145de1de8c2d86251f36cab7eff3cde2ef1695be18e736bd12cecbd0a1862767b22f6a80bbcc43eff169adbf51cca4e13e084e9d1a8cfc827c56bc5c2d09a18bd27b0dce3908d7a9144275f519c5846f22b1ce1b1c92876133f84aae71b5e8877b60f)
(pk 9 25 0x155443e6237bf6af7fa6cab4e63ce64e94d55844a02db4d92c2d3b6610999da3ae3b2ab2485a3365a77f8e44bfb3a82acd4e134b18b4eae7996826aca7a3a885a653b270945aa38bc26636e92099949d6ea38ca4e5bde1d8b42619b1d53228bdde391fd16624f32b147f5ba2d8e755113d1ac912c9c847c39c3e3f89397d41e3bbca715b8d8be9c0bef27431ff5956cab3fb656ecc1d93d08872427525c44a527f605532dc4e4a2490fa8923636d16cc4aca2e4561016cb0456a23b226b04a923ba387e0c6619ec9acb43ba75692f8c4d92c4454ea48a235f473abf14c57794f0f0a43ec3946f31bb83023f3d86b4c5bb714c54e6ab2b427fd6598ad4525b2e30a09b7cf3161667771b6cc8ccb5b08f8c9d26dc6c6399295affb73298b146fab38d97d5822b512d02a92ad9ac965329d0adf2bfcaa25c64e8281e379c50662ab1b38c0f9062b35e8ede69b513587f285fd3c3e9b1daba29e297ed857acc6686628dab529de55ac27ee8b1e4325f98bf0fbcde54e1144b755c31fba713a8e3b7b784a1aa3159b12521095d98bc1307b0e53888a8a8e350faf5e69b274d6552592e3d7)))))))))))))))),
(br 127
(br 117
(pk 9 29 0x397078bd5f01e7395da58603c820a51ed95546c96eb7e6f7e86f6b88cb21f4b0d0620add8408e75dcfb43c1763c3e84a7f1107d0510e383f6d864a5679ae012507f931bd5f15bc5e6bb75290fb0b7caac92c909b51d105cb87f1ff42f225bab83e8946f17a6eafa3270082cd8277305c6f03b7d058e407d74f157cc7db5798eae1331c82229bad106b749a1f33c15827e8941fa586a352e049c3426e34db94f70adf1bd292cb7e5791add1d0db1e252be0c1711069dc5748d2fd74dcb27d9b405f1d085a12fbe4c07904d772f1d35ff4367be487ccf1bbcd82d102bf407cd80214de013b833c7eb2eabe463b5c9db657579efe4410321b36104527b8f9ee134360d5974bab8614b7dbf3ed1ac92ca6ef6f36805bcc747961f721865bedf90b24297c0a02c6852a357c7418fc522087446b99684eaf3b2bc26a2a37d85b3621dc3ff)
(br 109
(br 98
(pk 7 19 0x878367abfd71a9affe3b781e0de295ba1f8f9b85ae3c4ca5387f17463f4d9731f363ceaf238e1291f650170594e412118f30cede0a01fedfae320a46bd970fdbec918160bb974d95cede4354d726f57ccd708dbd10059cf05d875c8b62feaa8c32c7510d)
(br 116
(pk 6 19 0x3422d0435088fe0f461f81a5e39123b7c636c303a8d5c63039e94b8101ebca5f41634dbf67312eaeabba1e18febcfb57c1712380a88fa41a2e01dfdfbc3)
(pk 9 30 0x3c0e135bf06a6e22a30c98e3d6bd128cc993644ffd8602ca7979a08c89bd7076325d0c9e7462f7b891c86410440598596df88344d73503c6bbdcd58485960d616ae79979ef8e7983867042090c770faf70cb2dbf068c6038691af0f3544a3297a3ae64ce7282934d86dfa8cbcc72098e220f6332cee6b8cb7fdbc4d9fbd76316a01e88f9f377c637357ca5c63f387e1dcf5a0d38140bfb8de5380b4756e67b7489e68e584b751b7eda94ddb4ac8e24703763ee391d43136f3486c74741c9bd79e60b9e80ebe471e72e99e0aaf53a6d3758161a3dd6eca1aaa429bb0f9c0f37e6a1b423f753d9242d29b86c163cddf637620e980fd296f9f6dd60abb2d931105c3e9ee8e868afcf15f7e7326e0707b0b1e190251946a5c7d57775bdaecfb1bd2e9e7373dbf2dbf05e1f585e78e8d431ec3192be8261730bcae91af2cbb040a9ba88be6413cd25d82c8e91d9b90de71069cf33cd8cafcb0c8c217d86d04a7abbe21c70468fdc6fbdca7a5d5f4ba0bb1d92417f95e454651c74edea78347c9c01f083e6bb7ee735e6e1df759673df67fe82c90bd4e078babc43c76303f03815716aa30c888fe87)))
(br 99
(pk 4 6 0x3dd1d31fe6aa1f7f90b)
(br 153
(pk 7 20 0x148383f06db0da6e0789dee37b7de67b95e4e0341b0a881df67eaca6c01593687f1c3baa1b408edb6df7e88d946f2cbcc293b8874131c276d6829ba0dbe7bbec60e82df4d8958e6d1dc1d5920c1bb6611aa0de606115298f066b7835b6c3447b95f2adc840506f364a9c1e5e2347613af51ff)
(pk 9 38 0x7ed79cc3eb08af963f8866fa5d2f575849db62b9dc27ad0f83b2f17e39a13a1805b7e35af10dcc9bfe84f92377f737f738157c8706b5e43ad01e5975f9dc013bb0eecbdfaf5764a6ec79bb06131fff65689c7cb9c34fd3969d387643ae712ab5f12b84f5f4a03c72db698942f538196a53841df4ba3d3ec1d02f0dcf39a5ec990cdfd732e9a10f7c7a1339b2d4ac6138693a538fabeb9d8402c7243b4ca5ad2bcee2d432db0ba6c03b42d17ad2f64b7ef3d78940d13b8fdcf7c54d1ad2841d2d396a0eb098c63576d8674117e0312b0882f30123e821703c76c6ee9cd04825e190bd8c2f0e8bb0980b619114f06d3a0c528e5fa3506b4ca5af82e20d385e43efa9a23a08768613034098c320e94a57d3bf5bf608e55aaec26983c57db070453721939ef9220b7dcb87ccfc70d4cb10fed06c24ea5d6488978bb10b3c85bfc143e2d54e9ba22be65d783b489d6472968f9)))))
(br 115
(br 122
(pk 8 30 0x1bbbe685e94f275898ddf241c83882737410105ba716b495f79123c83cee6901253480e443412d29f1dcb2afaa8d69a41a36bc31d8acb97c8ee3f4162d402c88eee5c3edf89757749a1f47267b1dc7e242248e31f998e6255bcb02d70df3473b7e0e0fa53de60e0161279d56c31e69cf933dc086844041bd675904af4395e6a3240bd7c0ef9a1a0a9868790e3501a71a4302c176971dcb02c04358dd84405a0b18fcc41091a90f171e605c7d65ae1be6b7e1a4a21d5e02071dd6e87b1fc97c123164c058dd95f12f0dcf6fc02de6352f8821352a370753e439fc1ce636fc4b26131bd5d3413b826c9968413f9a083ae182ea5c7235ad)
(pk 9 28 0xd3ac5f3bb197e3f8d277230bfe617db414bdf3ac93417583ac91fca6575121e94ebad012771aa9de6c91bcb2a50df2759042f8b2c6d055a0e0a66e650781497dfb21de6222ed3752bf41d63bac0f56eb824682b9cbe9b8229b8ffaf4407a50bf960e8b45b97c263903b2dfaa22463570be4a1bd960ebe2478d54eaf5bbcc5be46597fac340fff03fe4445a09a50252b1a7416eb7882136c37c45ec9b4888138deb63809d6290171dcb2d753aac30ee196ffcb2c79e9eb0d2bc82352f81a9bbfdbab723c05a4b46dd3c3bb2cc625dbf0d702c7f1157bf463c2c480e1239105cfd04237adf11fe9da08be8700e57e8226b46d83bac5f079e5d62f17e3705f7ec7d52a6ecb5bb970c84d5a4a034c717bf463f53b6cee8dc870163578241ef88c614124157df064df9bf0785d8c85f0d1fc26055f07b83c08be3b9923262af8e15c0978885fa27b81ec709808bc7f115783849eec2c725f2391bb057ea0d5fd608fb9cdb0c0e2f1bc24aef2129feb42fbdce68fe256c3176f8b26122f2b84d5a07fcd9f))
(br 109
(br 122
(pk 9 30 0x3cdf7961dc32bc2eb91046abd21319e81a14ca63f30b504aa8757c29a1a7a47b05cf57de75e8c7e8e90e22f0f1c06d2ec173cc79625dd65051fc84238de7b7947554f0a5e74ffb8d04739edec75facbb970d8e80abfbd5cb1bb105e63521c63f283934c32ac3c6fe8f09bec9c162ba7a049b825e6e0b8394bbdd8e5faad198ea355df1fe6a04633e083961f40b83b7e7a5511ba097eabedef3221e98e1bdbb85b283a0b196f1d86616ede63e586b7a421ed5af2701f0bb046255f70f9961749ac118d646fc9868c784c9816c3105e18f36bd728790e7cd3501634110d7c3402c410121c67d781b8e2ff0993b91202eadc075fb18bf1201378bffdbc35565049e8059b472c20f154235f8225d375cabeb9c13960fa07e829f27f089c1f437acaa4df1cede1ad7a0b2be0bc3fc81f31092c86c63be0ba0d370d4c31aa2e4390612420aeb0f9bb8d5170896edd52eb9c770d213edbe31cddfb7596edd217fb2c413921caf8e44afc011cacbaaafd4bcc30fd0f79a7)
(br 117
(pk 8 23 0xb75707e221e9787d2705de180708e43b9bac90daab097d105e1fdc9868c3d51b7c0f3699e0749aa5c6f178c98fbf09c27a5d73b05bf0a5443402e78930834058ae3d6fc1aaab2e627bd1802c486494df9af83b661288fbd623a21c7cdd1aaa5302a2e1be462f7178e60edf75864070ccb0c1eb17b808659557c8058436ba349ccf209e48161246bc99e79aa6a6e6d210565097863bb7e0b2e1e1af)
(br 162
(pk 9 24 0x1c2e595c9fe0bb1a9cffae8c75f01b877e02a31a9d65b842f28771f4ddba03d3eb877eb3ed963283e39ae073fb18c7bf5cab8de6587d1ce20be6abad860705c3cd0da743d4bb4173ebc5f937d75563bcd841505a2e857653dbbcc7214b295d723beb86b9e43e4570563bc84d51b7e42d7637b4102325c3be3978ebb187d2cb16c367775edf8deb95776823d0d1ff6c1e8957c6f2fc8779c32a30136187ec1105e596575c92863c755c0762c7b2dd6aa6dd9710ea729b4164bac2937df8edeb2e843937a0b5ebcc322573c241e03f5d310cafc84b245b3bbacb9978f37656827776e88c8565d6e418452c81b7a178c9dbde60e63ffc7983d501d8e0bf4176f675e62086595e704bd0117a358f08d97149968c5fbcb4101f2c84afbbbacb852aaeb18ef61e0c71f92235887cc2d0b8fcc7cb0c1dcf02e09f355d8e63cbcf3aa1ea9d8eaa2086564ddffaf03404295cbca8c14db964037a29d8a354f0d4656e1f09a0e03ab96ffe53d1a140be65ba6ecebadea79a08d9e6914b2233dbc4d0a42387d0f8e95e6306a6ee3f12e4214b9ec21af9ebd727)
(pk 9 28 0x39993d757ae182287cf7205a9c461342179440b5315c8728ff60e28bad8c8984c3fb09a1f0c0b8d45c2929afc2f596486332687c718e26be6114af473e915f2d7ccceb5db4a31cbbf793513097b184d53a13083f5781c4ed3a9a572118ffc85e683af372bcb9f41638f91c48e2f538f40e5358c2f0fd37df9e6574ae4744546016318c89779e82304a353d2eaf94b8fac2d858c3f18ea9b74d0c7a0a108a97a235d458ebc7a29e4642aad2cb02f47c868d7fc555187a771786957c9281fca0f23a5fb2ff8de834bb1a46c5861066e0f8d5cbb28bebe76f2c9cd2c311abf5c357a2e52b0d5b79dbd37192341145272e2693729fae148d4decb8e6a36b82a6fe608c6a6ef9b0583ea7de820582b14b0c8f690455ee391ac94ddd6ff700f1aff3771b1ee3ea721bdbd94ede03f1922bd10e6ef3aa7fa34d7aa47a127))))
(br 105
(pk 7 29 0x14436058344139b1fa0a110f216b96741066a8ed1d1693b49d6266246eaabc56ec782e8279a82ce685296e8c46d1d12efd8b5a426bf2ab1b1bb3ae88a284481dd283f1fdb60d13a16584fa0808e7568188978d055563f3116889784bc300b4a4bf045f701ffed3)
(br 175
(pk 9 27 0x18622fa21f51864aef5c9d46e0d2990b21648de0e7601d7c86126bb09ae17474a6b9648fe675ce7c42948ded72fd4612fd81b3e734de0c26f4b3e73852eda0c1afd9f2fcc6bd3b95e9f32e94cb85920d01a2efd1498e94984ec2741791ee4e7d93afd8ee82d46f2125f8521f696d810ec5ceb757388b927d84a0d379f57c4c3c94c3a6a941146f3260b6b8a77d35fdd17398e6fb4749d4de7c4bd6f2dcc0b75bc97e0f034d04bdb63d5186472df8495dd60e7135a0903026b47d7903fe3dc3c2b91a98cc9419f68eb4b298d4a2775bdae6241dc3078c7c9038111acafd84b37c72c8e5ae421486fc92161fe0c9863613d787fdb9fdf01e610164882355ea8d5aa579df324ec350fd1398bd0e0940c77fe327411cb09064eaf1a97ed2bd31c2527315ce2ec171dc84bf7931ae596d0443f58d41e3121d3e8f0df52e826321f1d7a0e327a0a1e36341a5341ad57bac120f7901e06c2635c8d6be3240b2b0b5d81c36425fb2da098c1aeb568d55f51d74ede1480fffd3)
(pk 8 30 0x1063f86c4edd55691f91dc45102c2689f0bd10188339d7e4feb81a57d04091356a8da09048707a254a4313ae18399309e7f084e5f8104a7cda3bbc81d0f6b91e97595cc766fb4163cb2dd105a47f64a8a98738a60d138b48f79af2029f5c3af189449742ed86a321a6ecb270d88213690ac3298e73af7cae5fbc809ceba289db199e27c94ad0b8db4fd6d55355e87b281c168ef41033dc08c75780ef91eaa4134122eedd193ec16bb280c342757758e05cf88f519379f276bb0697e0160361a2341aac6759953f5ef37ed069b9fada09d737d3f0f32b980e8789d7e36e484e03d046e93fb89403db34127e94af54cba20f2f20b1b4feaad04bf05c0eca09d2878c51ec229d7aba6333d7ba6ff)))))),
(br 81
(br 166
(pk 8 38 0x4b554d4e2f4da8e193def4ede02125763b219842ffb9dbd7ba414ee8a71d0532eb3a302c8b0cc3a4174cf09a8e808ed4e1d23d70cf7f304c16134681b0e822a0b0999a585fef3bc0c6107429795199802ea84c87e7873ccb43dd7e9b4683ac3e9a521214b1edb0da89a5294d81d8d2192c0eadbc29aa03fd9e64eb3aeed788e76d4245a8d7ed45b61301b1e4deeec812da02b8647bf6d24b0cb0ef3538b6ac6163f0f060016cc5f63c86302db54c32ef4da358723dfb41cf8bf0a49b66ab25b0e9fdf02fedbaa9a4e8228eb3ed37ba6c09f7416c54f93f56df514d9eeb921a8dd612d2a24784525a349fdb2e58f41b4b6d3e47fc406a62acbcb4d30e9b608f1be63cead1ad35e2ef6741d7bd3b1)
(br 226
(br 157
(pk 9 26 0x3dd6e698ba9ec756de0fb91cc49b6934afceb0583fa66920587d30c0ec3bcbbb1ced36d4d7c7fb97e0e86d9e73fcb4c96df97dad1284d07e078f8bd36ce95a36da53da42e8c7dbcba29f364eb3a87bdfbc2fb4ee836b739a9f1a07d8fb7fd8cda09cd36a20fbde9e8bb7ea50127473b1fb218f1fb75f4ebbe47852d3ce66fde28dcbc59148df6475ca7dc1f790fedc6f2fda0a2eaa62a61b55f8fb6554cd362f936d040f1ce8d341623cd357e7917bb05b7d34b7b6aad65a99b5ae04bc8fb65365f8be6942dbf06985e2d9b5aee60bbca4bf69569cd1bb7f6c1cb99b78160c47c73122f4baa69f23dbabd17daf1723413530456fcc60ba2dd4e9ebd20b5fa61aa8edbad7236375c323f1e0ab295363d059cd5d833c739a9cf84d14cedebf45cdad7f7117d3358744e7fb14d2eb4bf66d0123dbed046c1b4f8bdee47f7e5)
(br 127
(pk 8 25 0x3dcbeb5befdb6d6e8303ccf6c30f9de0ecc4a418cf4b056ec2d8e8ea34c796682c7a517ed28ea35ee1a10c3a69d3b1ed90454bbe617a357d3abbd6e82d061f01a3ad05e65a28c1c0803e820d03c069c4a7615435fb179f6df1eb640d1b31adf4c0ddb34e1e51eb81a040f2f85e56d383e5f64d4a67a59ef3e0f954da1483fae31fbcd1d20cd52e97c4107e7c9f8d00a9c3a0fb3c2fd19af8e0a74f9)
(pk 9 31 0x5536c63e0f4efa8b64bc5e51714c3466e68346e69c785bea9a77a12fbf948f328d8662fc665f530f8edb40d17e9861b3b7b3511dae41ad32f64c295384a59e906a9abc7796a83353cac40becda72c160d9bc63d4f41198cf2beceec858e71bd9d6d58f516e8b51d0fa1e25d91dbdfb5ca8e0fdc1ab30c7f8e2f1da3b3e01343aa7d575ab6f53fba0b0f90c0ffca8ed05064799e8e98b7f5c39874e4705d6d57d46ea7b3a4ea1efdb5c5a830fa3a636e00597ccf3b914ea208ceba2f4183be61d46d64dfb1f79adcc5a42945865fb861897c7b8c0b1684a5d311dabcede0e90d1daf94d7e0e4b35c57e9898d0d2b96b8523d43d70d6ecc86c53e8ebcc5a3b23c05d60d03b7d1a265517e5e34b3075cf0c80a9ead128e91a0e29b12346df10bed3a6297ab5b7adde60be0d64f6d96df812cf4c6faa8686c942fdc3104f35784838d226941f0e812cdb6c7a940eab5a6fb4d2c674435eb04969be0d5143dd6d36c9b4cf5bb1097a6eb8d0123c526923c4c330bf4b8de1a65eb3ec83d73686d567e6c064187d5af32fcc6f2d27bb484c0697570cc68dd06629f63de66dcd90696dd5ba340f3480fac82c5f21e8394ad1bef)))
(br 196
(br 48
(pk 7 22 0x1f42495aedb091c0f4acc4ba08c7665ab923c030252899cf56efccb6b783f1a0b366ec0355250386816b5a07884c1f87d5745dbce3d33c1acd0c66ad9f36ccb25fd10ca5d05b60fe9c52e82b75c90daec1fb7e5525078aa1a66323a9c96d754b2b412f84bdb41809adeca665503c5f73a956e1b0fad76300c3903b316b1c96fd07eb90991e029f03c5f31e1)
(br 54
(pk 8 32 0x2f68243806f3430be8d70d8a8331baa0b3ec36d736a8c6754ad1cabc6a3e67a3af3c394b8425079471a0742f669668261da0afda45f4e0bf69ef67e4c381d2080c660ec2d1a4b03d7af3a63ce1c0806f2d333692d0cd965e2d63cd91eab00e655f8e5981eaf4bac999eab02ec7019b28c3506c233fca3406240a4abee1f0d0cc1a2d72ccf53a0de6d3e5292a9e95422fa61a296ce1c07c3c9d0d887f9ef094cfc3094e5ae69b0fa09848b87e1b1cb9f5e5f2b40192f4e8234b41678e2ed70c4b8d2b50caff22972b410781d752b4ec07813651e696baa86c965f15a8b9e98fbb07c75d30d170eb5871c8345f03db6a4b862501fe54a1cd68cdf6ef3cec9de06836bcf8e7f9196be944a4eb5da977869482efd1e8e55a63db)
(pk 8 40 0x3dc2e519c94e79a2f1cabbb61b080ebeb44a8d176b94d833ad1fd04c75e97c5a478179f10c1e192b5a089126d6b195e04ad131b4aba61a63d94da1b21f54cf7c55a03f095dc709f91eebf5fd533d1d59721f8e36a6bde5f46aac2fd4b49789e8ea8b60ff99ee435ba0c7ac7877c8655ac99e40174e0603f74a702fd08bf91f633caba8d558820e80b27469b0bea94b19bcd1691e569795ba08a9f2663d5780d93682fd05c9624aae786896a93b01d17557e92dde0392de70e03568ed561925cb6db5c4b3ca0cf9a1aaf1e90796b8665f86cc0d25bcc69a096a9c1f79069986dae61db555e1a52fd072a5b6d04240806792ee7c4b0199a7c5d8083708068fa5)))
(br 46
(pk 8 24 0x30fa090c974efd6c36fd84a52f54b1d72025292c5fd66825a7580c1e298774a4a16d18068f2a406078874b1261e7ceb6081e835392d8723e6c609d7521a683be679735d534c25e06d7809bf4612cf92d87538d40f2f9946946e576f5507c3763791708c377eef307eac62232dedd08f64948ddd228b6f12aabddc5bf04258dc2346eeb702cddf14afdf15feee48afb04795be37922a52eb6eb6ad9986377b71884b745dc043e31e57eb64eba921cfb5b80c0f258954d615692e45c25fddc6c57e1cc55f63a0b7e8e51aab0be96a945c069b03d4f0fd3)
(br 76
(br 156
(pk 8 25 0x66a6b36586dbff2da9ae4679c22f09b0e2a7488d462f66ec26c765d6b753e259e72e99a69f61da087cbe32e9a9434d307952ef25197c92d1ba35ba37b0e07b262f06a94d24a51d6a9c378da7ea997f6793a9979e56e16ea943e85fd33c92ec8f35287c8e3ecc05ae9f23c060d09b0e2fc5185e6b41aa366ed1aa70905c048f2b694c7a5af4f25f02e4b79827487d5c9d45f2534c1e19d6d78cc5f54e285f2ff5db4cbeb)
(br 176
(pk 8 28 0x1d37cb260751a342432a70112eeb01c061953a7e88cebcc70d5e91e7912ec229b2c165f3494d4e3307874fd55929542fa94b1bb83a62030be37cc537c8cfdd4e196d89729759a5e65f12a8a941a6f2a4cb455ec9bf54e65a512ab433962fc2fd552be2c754a8d3e82c9fabc3952ad14fad52b375a7c060dd708f5f95624c54e5a61c1a126fca3176c7a684bca9d7207897529e72c07d129434a935662504968bf516b84b0b6c4b92cd70764c320d1297c7916e1c5f022999f3e3e692a45eafa9d1a02a5f70c92c5fe1cafe3cc7cf82fab2507e29eb6bcbd63d539d0d544be79b91b)
(br 236
(pk 7 20 0x11ee8b58f06a52c3bf6c78f895faa24b07d983fde645216f8db8079736e3e63f64dddbab3bd87f32acccf2abcb12ab5f106b6c0fdf2ac4754d311ab5e77a06be72d5a2f092b69db7a4935a09a4d397e4d05f66fd6987641b4a611294a67b6fd07e948356edf886d35a6956e8219ede284aa20f3155ba64b8a9ad1e8d059d2b9e0fd3ef2eb57a88be0dd7)
(pk 9 28 0x18f327841fe3c1a94bc8ac7476dda08bb94c5816a7516156985e6b4dfb06baf28c7ab7bba8c7d3ca6466387cf377c3317d05a8835a68eac0b77f99b26f1605b1c1aa38a655b80ff284da0ae70fafd799e6b741b8f31f15bf119e7bebcdf3cd01aa45dc94d358a65db995d54ec3bbf494496ad19e82eb341af06b745bb3d336553871992e12e12e5dd6fa4d312fbe119bfe209548d8678e63bacc8e2fabdf669bad5b7a02e67bbcfbb71bdbf094be1d55eb7c72318e283f4a5692e2ac8f1e56b4c044bbcb0e378e74a4fb6eb0848be250ca3ab7df3ad5ac7de8eb1f7bfed54aae780d72a70c8093fe593474968d1795acf7edd7ae2a4ceb5e45f6d4cf6fda62561ca6ef3ec6c2c8f52cde5569755d4689496430153b26ef61c208b4bc66d32fae4adebd29d0ddd7a3ce5e3c1fc1474c3f7bf65ed34eb7d93bb55512e63c954a0f0970cf7c0c0593538642496078bea37935bdcf163f31ad17d8721b261951d3ea5d4a1202478be9a61ff4e7e095a7a35be89a08fa0fca5af198694d25db))))
(br 192
(pk 4 13 0x8bbdddef34badd1694d55a6ad35c2e9f6b7)
(br 256
(br 156
(pk 7 22 0x4fb0e4b11bc8949baa14af40f30ed35e8940f5e2ce88db45f336c8da6f14e37778966d6c8de8dddfe64fc180f25da94db7ea5682ad7edd6134f97ba60d6961eac336c9b5955eeb53094be65d051a834fbbd8764d4fee327ee5497d6d536828379b4a348f4baef0e47a9018de8d77bf64b6da1e834bac56961d953f563b753dca59bd7)
(pk 9 32 0xad796b8ade0d6bf7c56f5ebe2c74a6e764c25366569d681ee7b188fa562d94b92e45b3c9558ff46313ba61700ff0fac31dcf44232515b7e54a44bb2dbfa0944f2d3274fb57da0b0f4d12bac3ed712ec5b22da7c63df2b79e038ba45d5358f0d2451e5cf664b17d36d05ee37e7e9462df636b996b8625df15283b8730e4b065e8bfb202dbd8cab4a42f2ca565de646aaff67edf66f9ce2527dd34de48a253563ecebbc7ed283715b21891ea32996de23629adea05c6e6506e3c9b31119bba9c06df79eb8205f935ecb995aeaf636826ffec1718d5ea22fb0e8dd4afd83de60b7285ff3ef3ec33fdd987ed8af652bf4e9adb78679142efd12bad44a5c34ab31fdc25128d75ab48606896a4b2e96a25380c4b872cba6cbf967914a6c6b154f1bd8f9f3c8bb252ea2eb12bf652122d294be5d6f2282eaf02e52febaef13cebb35bc1a549288df2b4d69776d))
(pk 9 28 0x10eabdf51258bed2a6a6dba120d26c0f9f12e06f595e33a20633f881a6f8380f4137df63ca61b9e3ea6928cef60c17e8e80ae18b510565d8a9f33da58fe5f121c183fa09f7875690fd337c3f52319060df2caeb56eb8c7f263d0f21e2fbdde6ef136a30f67739e497876318cf43238684b83748f30ffd1e6e7c5b0c8fae6829f695131cede6a703b5cf28f0931c0d2963f2507dad01f2f72bdd29b9d441787b5c1be451bbc6e5c91e020d17c86a325a35a5ae1aec65f11ab44a4355e1c24f22fc7ea463fcde22d0bfe617d368ebcd1af7695e294b5d4bfb20d0fc5a681f660701a7d8b6251eab5457afbdb36d0f79154d05c7ab951baca5f2256fd962f95fa6e7ec846caa94d9957e8d559b7ae55bc535353e6dcda16799680520d57e56baadef2a552eaddb018947c2fc5f0969c3f7c17f2a35ee631bcbf05fdbd2ab2ee11e5d539e0fd7380fcb7ed061f44b994974a52e1ca6efc83dd4d8a9a561f4100fac35bf2e994acb2530e6ce9957ee6eedabc21773b4f29b6647759185f20c954a1a52bf5a0eb95ebc5a594afc7d6803629f3aea8e77ec3e0369715ae25b17c84adfbcecab4d9d348b17))))))))
(br 107
(br 130
(pk 8 31 0x17e2016cc1d03a35b0c633ebd798bfa38d2c51d79a8f5d099b6840a79f08e51d5e84dedecdd805b61a19b0d53de6380e43675f30be2a21321a1cc70179e1c03855ba0dde7361c02c1fb6190abe43b0886cc04ec52efd6f8e4cc862d58749b8e7877390bccd6f6c307e3d61012f0262f9f01fc9acf7ed31be83a51e928ae7eb7ecd4be4a93e2cc72ab79a895657620e5faf0c7a1f5a625668607ea5f2df98f3e5d80e05ba26b783f6fb0e4223c58487336c37e93eaed379af0ae154757c5a8de734fb4d296ea344a15d0ea5b6af52aac5e245701a73085f4a02a72bf595f07cc7caab7c42598471d8af4e87b9e2f698076f41)
(br 123
(pk 5 26 0x20cb56faaaac6bb6c23b1c8b694cb43bdbd2ea8ef8b7ed353bac675e54a3c2612d055a43)
(pk 9 29 0x1a42bbaa890e3296a0a8b8bd4f9621c1dfb3f62465e92d10cd34fe6879063ecd847e92986b7410486ea4c77ea8a9c5e7617f582fa33e3bf1d1763dae11d4e9351e3081de62d1cbf5bf7952aa55f0e5385acc16ccb639db1ea375bbcfdd05521da95faf888f151b1c16f0e19d4e90134e98cd44bcd04ae24d212a39a69de4aea551ad20c5f3f5e09308490dbf330bc24948fafa9c25c395c0db416faadaef8b2643216febe478499a94aee229871799e2a7d454e1ae58305f8d472edeab617eb5d5ea35f61d8fe4d05934690c24a613094bd4ea54fa891ff34f370d461a9f1db484a145a83f6169347aa91ab618e739a97c75690d4e438860d03a8a8d9416a4b8959bb00b05b32d157cc73d09558161d4d281a72cc5f843afd9abeabc3847e38bb691ea9c4a26568ab45569355273656931d9894a5c345a5055dc24734aa76c358fc1f9785d8d41aa3a9c863d4faa464e94bc8702068f464709a7c2486076164383f61c12438d79eae00b35111f526ecf98eae438bcd6f07e11f4a1a3d21fe8aef4a2ed46fdaf0b9e1ecc5e0d79145dd4b81b8b64eb294f5e179aa2ea3013772bbf741db)))
(br 224
(br 130
(br 162
(pk 9 28 0x53d356187d60ed908e74759d612bcc6eb236e82edab7e31298bf6169b638a7b1986690dda376748c7ef1428469d32828b49deb78c567e62fc4c7ed9846bf6d414a6848d04d53f494db5277748d6e97e2deaf32a943763eae18f171e07d3a5dc528a7f14dabb16c5f5eb1ec2c914239369f178f70457dd25866bfc705c3e2c69355d44561c76134fa96bdcf177b70bfb754b4b7ec509b9e3d5774d8ec310779dbf1e864965f15e95e6422362a182a9eceb74b9fcc3e87bfb5cabe3578605b8ec605b910fb66210f87e2a5572ac3df8274adec6131ab1d78ac7ece916de1f3db56615f0f5982db0c362b0b329bf66f6f53c5aa38ae25d6131db1b6ae787e6512f1cccbb9d61725c13a39dbba48c3eb7259d6cab742650a1ceca8ddba0a5b79f1da8915d68d69bb7bb8deceb6a9482bcf816df82e11d789f091be8f1a515d89f6c7abb8bbfe8ca7e85de19346f6755dba39dcf3284ba74322d46a9c25847aaef4aeb0e7c108e62ed7410635e1331598467bb612d4d0bf648a628c795872450aaee1e85c23b6afd6fd861e75e987cd57d2186e05b7ed373cc45dc173ed8f25)
(pk 9 33 0x30e6ee28319a64dd851555da7269cd3e987fb34cde1f430c53ce99d1bdd7cf1d7bd5a8bfa7955dfe6699ce6915c917f61904554a376752ebdd0fdd154aa117f6a77bb1e18664543d7a845a697d8a68bb11cf2f1bc85fb093136e7e948cd2c51f0e65fa3763dcbbc8ad2534ba3b5384a6d1a3eef317bbcdd60a15fd663ddd353486ddcf03ed8ede687a8916c3ea4d52e2f1a8aea352753261a9fb2d45743b30c8c6245e6d43f04cba3bc22d30b6e9407ca6a78f23b0bc103b0e38470cb1e05a59f198ae7efdea8b5294ba2bcf8c7a5e6194690b8163b3ed0f07c4a95cc66550ed9e3908993e2b9882fba3479d5ea5de12191d84bd290abbb16d0ffd27e6c9f04e103d78fd90f84eaa384d5e619f0c8a91f1233e793ef321c02d470977b16c33fa878ed0c6631ebd60bbd362f5787ec74e0c6cd5d5dc5f4b0ae1f07578bc2682dded20822fdcea3b18ccb476c79b74a2fc642ff985f4b18e9d0fc398edb16def7745d46ebc58f21b6a0fdfa9b61d854e170a7ab9ddc2a945a133edcf6109258107caf31abb82ec2e94577083f11bcd5c040712a751dfa97553a08c27eea55faca6e9e5))
(br 123
(pk 8 27 0x75bc63193b092cd164dbed3104a6a8865936b8b507e1ce24e65f2bc0944bf0116a2617383a0b84e882d420fe8058f5bf58fd4f07f4da964c25bec602ccfd3323c7612a38b55ce09c9a18ccb4434a33d0421b31d91e2f8389607f63f1f43f49a07880590e0207f932c941a681fb264b952434bbc322e85d78b74e79238254a2d21ef8ddebc6aa2cc4bc123f6c398f9e7a0badbf7ba89d54752bbc5b5a087bea56d41fb30dbf46af3865bf0160abe4b56929218bec17e83fd05a6eba7)
(br 116
(br 110
(pk 7 18 0x62a703a9e57f9a3a695331e6f7ca7cf93fde79bbf0e0a46f737ef131d4ad0546ea537984ba18bc6af718dbb461378651d2816ebd98ccb457d2f3e31d1ca2e702daa47c9d05d3ea366334b53b9823df59)
(br 118
(pk 7 18 0x14cbf56f5309a619f6f3752745a69df3146ebc4df30fe68d17745dee4e8b4a7ba798291f4a2746fb491e0e8e75491ab8b578a8a130eb239843be2fc5fe90342d5035648c799cdeeaefb31e97f645c2eeb38f)
(br 86
(pk 9 35 0x72fbddde0e9090c7a4382efd3772747617d2d47682a5518b55e08ff6c7a2e53108a60e857ba9e1d88643faa7847fd90f752e7afca5ce2be57303529c52a87dde11fef74c54e99405ba5a179dddf606a52b2326c70fc0fea9f6c5275fb2c8267a52f4d4d94bfe8bcfd93464ee70b81fc3c43e98f2d25c3410dcafd1e80d2b30bcc5e69b09d530f98b94a79185743e979a1e5f35de6537ecbf4bac2d086614fdabbcd6eb2baaba1f2fc32aa4391d2f6c315c1d474d91e219868780be23b1ab05478e17c1a5703588bc3d53a1ac7ec157ebc031a086859898aeaf6084b85d4e9b4b025d3b4b8c8ea70923e977c178342fa9d50995c9d29e3e1f4a36265073ecb3441ce5e277151b9cdeeca8787d0e7b9d4d32d115c5ea6eb83f1701c5367fa07c1c46a3b1da66ea4a79e691d5f9cc178bef3487660e834df1f5fa6834752846963302918be4b4baef474b20e696fd48aea5556b8be341197e8c0d519991b9552a517fb8d71f10f7df15482ea5d178169e57e5c500e861a80b4da35faa551c1df33cc5e5b87)
(pk 8 33 0x1de52f941a6380ee3f3d465343452fbe7a12394b97e1ce7fe94103a5d9fa05ac300a8fc36630e766470d070e778580e675e21631c5ecd5e1906e503d11090a8f2b74cf028f9f6aaef0c366fd8ccde6feba619cc48e63ab8141ac9bbd5f5f5859412f05f8f1a7ecf157731f0e652ecc7650719bc3021957cf8a2cda0890059cd831497df6917a37063cf5cfbea680f87d059c9a1981ac1ca0e62fd17a884c30e9c65a29b2b93e1a8f))))
(br 109
(br 122
(pk 8 29 0x579413b78bba9aafbdcbf12e0382534c700ba390d17a5c307410d45cbc870f41a43abe8b882c98927f9e2e435a0848bf081a12e466ee42b73ed8a1f8969d398236545c35cf2745fbf11722e4badc1fd2aa1a8bae790f361d4b21a439a09e61fe4c9d30cfac7eb76fa9ee79bbb301f99adf262f21dbf6085e1489012593a5784be3efa61a1e6ee3d6302328f1714bccede1f0d29bcf2824e81bba43a61a1e61d2ca6e1034253e0707f822fa31cc85b553ca62345dbf6fbdcf3aa4a29a5d98fc328cd4651f7ece6dd51dbe8bd395e024b09760e384816cbc0317eb)
(br 118
(pk 6 15 0x49a7311efab9e754abe1929052374d00e6726cdb048707beedf6cb07ce01e7f970f6e404523a93dd172b9788bcf10219)
(pk 9 24 0xc3dce5903faa1ef6f5216bae478b9c8caa368ddb562ab9f659a681fc5dba3ed172ee29725c1f2e733a24784a37a69b50f87e23d4bc5cb9c1c39c5e5dca5107e51664784d194645c9deb7a891e87a9e30c0fe561c577311964aaa345c6c068feb8369d0fa87e82518975541fab0f2aa47ac990c78787e781f838fb6ee1b1e696aae518fb858eded7c780e31147d03d49a8a20f474ba432595434246307e2d5990f36422e4c2ee63193f654ab978080377ee0729a872594da3abfec556ade59fd86a1e9755e7a6b95c8613465120b753cc7d5e416a34f548b782c0baecbf2a5cc73d704de3fb04a8ef381de71732686063aae6dafed46ef2f18c53aad71f48f4bb94a786a07e21d8cf41a5376f712388766eb7abc5ddb0ff78729e15dd434a7f8653e9a0b0c8647a5d092740546af7b8f74163f081a06d12a6e5170915cbc86c7864067c631fb4fe12e6a55c254e0d55e8e2ff16cb212ea3c5c6317eef4fababe19012184f8668363f5787d05735516161776301c29342ee1b824f87d9565d174defc016c3e66efd609757b263d2fd2680e3dc2c268c3bcf5d55520680b4ba311883e380179318590bfd8b531f985ec32135cbf081fb0a9766c64bb36ae61c78dfe153a6cbb8de0355c7a2efa09650fdf)))
(br 88
(br 207
(pk 8 34 0x53bc30746d1d29a9e37acbb0b2cb75789cd8f2feb51aef12c4c6754fda969a8ea34306a94437e95d4746a9d26bdc320754a941a5ea22d0ef1ca2d321d4edfa940e8f12c1bd615c3e76c12190e2590e3dad6991e08d0ba93cd9e57cd4d2438cd2caea60d19aab1ef7518358ed354efc665a569995d822ec1b4e69fe987af412b5d62095c860fda6478640ea306cf94ec795ae61b06c8c664bf30be94335709a9c7a0bb0a9497a45a059f0bbf715ea58ea306887a787)
(pk 9 25 0x19e834a1354bf62cd1758d0708bd37825495ca54bad10d462d15c9d5bb5d461f25d2bf603873aca3bf33019f18f5aeb0fcd042ed9e9833d3549868ab4a33feec2d367be1d4e4b6d5961e39e51abd291e0260e99bf5921aa4a2d0496f3ad1b164addaef82d575cead3dc3fa09fba751c6746099b6fbac6744ad4b6315c9bebfd28a8ccc2dd05d6df0d28da6dd2967c8662a96f9bca537c7afd60a9a5704e1d05d6c71360ebddde2dd06be3306c841bb12439d65ec7d33ac4c65420553b5d5ab1d2e83a2f79a3547ad069bfd375bbd0c7be987d3617e4b79a1f6390a6dae3b12133f536135704f5824b413a7aa52d115e9ec7b141177d5a86de6597fd83e174ba31d1c41176c725b4da0a8d841a4bb4b871cc53120db19995c1fad37cbc4bc384d440e97e635ce1b179dd4e9))
(pk 9 28 0x14cbf7ec57f75fbe2f7759708e158ac7adcfdebbccf32ffbc11e57edaef30dc5c531eca4b211a743ecc2944be6bcdf116aad05c290eb7397fa08d4b9d0d470fe50b61a968a3577ec8751df344badc249d1692c23b7e102e88f4bc3284566a7b972e7432752ebcc5f891792c3e6996a341a266d494c728a2eef09a77afd296617bcc368d51c87b92758f1bc5feb8c7a08f45752826890fb8a60a11443cb9a65fe28963e79ac84657250bcb6a81a6621f4e6c0fbc366042185743b9d9a5d05c2f023ae824b34163d1c31ab8f8ad4325d1bcf0e0976eb93aa528d628f88d82fd7ec5e3090de71a90ead77b325ab81058d9d16fd36513198f5a0b8cf411225d1c57020f83486ef05dbf56a75c3835ca25fef4cc392d4863125484bdd93c2133419b15c9463a505f36425a25d387772318f485b7e0b8dec990e2f16a6d4eeb3089d130896250c9b35cf77e5cc4bf29b8f05c2f737515ff603b5a2381d3a9284aada579885cb9685dd3824863e5698cc41bee5537e948f94d7516adf35f1c134a0f9dbc31a8f4df3a8b54ef76397e8205c63c70956a941a5953d1661a0d91c4adfabbbcda60bab46058816a92f0992f0f5f))))))
(br 198
(br 103
(pk 8 30 0x1998c0f198253b038841f738cc7d5c1f02395e8c75e03d1c0c98d5e9c2bc3b8eb860fa180a9c340f41c1acc5e63c2178968c7eabd281aafd331e881deb0e754aac2c631ef81bd6a528cdbdf250bd7a11d4eaf43f4cc3be836bb1776d45bd0f63de795f345e67a3746a52c51bce6136eaac85a8e0f37c15563e074cc63d39b1269a3c029ed7b0ecb6d95ca698729f8eae6bdc34161e8586124788b86e9983d6cb633acde6bb6e9c1f69b0aab9954e64a6bd137da6420f2f8fd070ea5fa2f8b1e53df1eb091d6766321c412ba9b4a430110cc25f4783dc2cc949bc47de8b86630f97c79ba4ea47999ccc31729b7389775e994d5799cd84611b325a9)
(br 213
(br 127
(pk 7 22 0x6da941ea55f56e0ea3b05fa1b0bc0fcb19d783ea512b6ab751d2eb2c3667814751a17894b5bf1cfdb9f57d52c2349172fa6b6c43637c4dbc751877ee19b1816fc8da52bc87523a9698f3e4f87a141e7b81ec71bc67a6a95530c049d1bc91403ee9f41eb9520bd0ceebeae57adc3e07aa74c15c1c1e18d5d0cb2c7b5ccb06a5a7)
(pk 9 28 0x9b0d3b6467321637b1e2cfb8e75e2d961696bb096155a681dae7346e488a17eba372b9460b4af0f6d6e6ba37c782d51aba96bf295416f40a6bf7e46e05db39a2e2bc1b6a2f5b8b5bf628483ca7b64aa464ea37458637a0b62a0d6e593ef7443f29f67362addbad23e01f2cdb3199b21fdb14acc28358582df99e8ea35373e1ce0be9e31d4f0ad7173853ef816cdb21f29f1a19e10dca6bb34b37b8eabf1bc052fd701f72d93dc3b0b3e2b94c878d1e45a68681ab3548d05479566e886921637a348d174d81ecb1cec7d504539b6af76cb970f9f6b7419288506bd4df589f068b5989d3edb2b7f703494639b32c5d7a8d538153fd7a60283c15d4b94a36fa599941cea7319a1633f732b4a37274914859d51a03764687852757bd121aa119cc150f08e3d5b9d4bca38a514a75c6303c091e7b8ae0f9f1bca6e9835f1f0d16980fcbd6339b0ae6369a969aa3ae1bac6f61602099b245578695a8cef7658f03f6e4b523300acd6e2bd4e54ba6d797d255256160732de8de01748e7129cc2396599f726a9c12bb7e991b3e328e47c24e852c56694a34d7a2da965858deb7095f667fba6d8f1b))
(br 92
(pk 9 31 0x2104a9b443e554363dee94b7411436b86353b32e95462d1d45a84054fa4c1074f91ac728bf72885e1c5fa18cd085b78cff67ca51287d5586591cb9929097d5bcaaae91494b0ea512b5f1e650539f6c0aed247b694a7d9ef84bbf0cc63a8c86c38b5bfa69cdcbe54a5be03a40e9f63f080e2f23d3e12a7c2c1257d8d4a2ff1c8f9b31cc75e3a91e07f48aeeadf4fa9e016cd36c38de2563ea4a5eb0ca245ddcbb15ef4d2bc6d82dd12e2f1c8949152919e1c3e735bbac21b354a2e37bcdee2509a8e8eb0e0723ebea7d32a955935720c597752fd7d6d5ba8e91832abbec62ba451738704d77ae550f48d1d6d472e6005e539c65f5ac9b5398f85372b151d57bc457219d6661f12e2f0ce157b5e2e2a71d85af10a5541fa3adf61d821b1bd3651d739ca41cb04e7e164ba8929d724d7357ed9b6431bc856edf2ca8d47578f494d3425f04dfdf93796d70de3c2363c367345d52052feabdc3e73edcdf8302ed494b9c25f1d94e614aa9558c758b8845dfcc94fb8738264c7aa68262e639ceae11878b8e4de2c8aa37835fa65f)
(br 202
(pk 9 28 0x4cd37646c65118eaed7687a371f3bb8477bbaf2857ef84d8ecbaf115e2e65bd2ac2dee6e5c2393abc50f6fa370db1546a8c67345ca386522f77d2280fb2b1a7c9d575e84745c46ed22af139c6547417773078fa3556df11be5750bf1da7f1c0f8323755fb8e6ab7a2b91cc3055730dadd1d576288dd65f69f320caa9145798653422534564f708cbe61cae05a37274245a923d94e63d015381ccef51d0bf8728fcd37b20ef0e0fcf81f2ac4ab81e2156c6af54ca63f3e947e8fb0f3ecde6518078b48f43c8de6974a69fdf2750873b0e94ac807a54a473a7d940f1f42f61dbe1f3ef042f23e6caac2caa0f5179a0c846379ef98759198fabc40fe2eaf4f97c572bd9ecedaa86c9d45ce69b08e197b9658739de61f5ba0c61d574adc5707798aeaa84b294f3cdf022b9cb7ea503ef3571ea9764e7d184744433e1ce8bd489872680a37275bf4a54ab7079285e08d95e6aa8b97facbd66608380ffd2bcf46f04e901e267ed382ff599e10f68cc163d3)
(pk 8 34 0x651781e5bc76aaa772ec38b54f47556b2fa42b0c07de213a11ed41ed7df4f81ccf5704607abf29229a77cfb45d3ec746e87ba8c390e54fb140e19012754ed92cb7cbb80f011cee0580f516343d1b93ac52cb67dc6f23c65c259bd026a65201e0fbf3295d3ec3b7c042307d2996a2dfa9c253657eb0cb4351ebc263d318b48f22e274c07e3ca68d3230792876bc54a1adec62f786af16916d569f52ae46302cc323d07675558b55ec69fe787d4d98f44cb4e254a48fdb)))))
(br 55
(br 237
(br 117
(pk 7 26 0x14a05a6a33dd8752b4d85882a9350d68ab5deeb64c0ea5532b8ed1d7783f0f91edf41b0eaf19e3c0b782dfb4dd6c38e0374cbe251fb5e660d09b1ddf36548e470eb0e67bbd1d558b5badf31cf2cc7c67445f1d83c33db03a6c330783536dfe39bf2f8da4aeb56b092e20dee1a57ee8975c8ec6c47bac47838bf5f)
(pk 9 40 0x147c54c841402ccf3290407dd10f8766afabc9d32a9d499e0d43c4290cff70b6335fbe690d84a93509b26af8132d5ede0d9b7c4d2960a65ef002d4cbf43833fdea58aa5050be1a4b6c9f7873e214ea5efa7746b97c2fe509bbd65df152c19bad38e905b88ad7218a7a589a60b55f92d1dc3838f803b607b4d067c58b4b0e4356028e472bb53664b57d5eab61e1e14c06a46c14d458d78ab51ad4a1e1b275a092da6ad211983baef46242052ff982f9a6863521c7a1b52b31292c42058464cbf8730f5eaba31060d6554a88fb0bf426ab312152cba2a4c694ec6242034e2fca769abe3d475a0b3a87bcd0894559b5cbbbc461b5fa1e0785226edb0c85b670e9b1d969a6db478dd0697c8443bf4b57b79058a63f5203c875c3216ad7e23770f1d14c065d3275f25d21c1c1f56aaf97e8e81d65eac431a80aadfaa55e28dc9771fe63302f4b7a7997a169c31f9756af357d46cea3a335fa9d0968a60d6ea1e2379b1ea2281d2ea6c53ab57c2916b5d1d6269a3ca93bdf))
(br 250
(br 157
(pk 8 25 0xef05313999e1d1b6f8b3634ada90adc364e8e7399d7b2a675d7cdbce90c5314e7c1e1cba754c030f56b470361d3b02a7dde48a986da9cd5ab659d03a0f36b5c76aec07cba14c1b3e5f288be8f14ca5a2eb17ef4d236c5f82c37b119dea7c0f215323f7c7bb4936c7535c90fc90e17fb6ae01c556bada0894353cd6bbdcbeaf9d60f01f443e3b606acf71a7156e0ad816adbdb2a616b567357d5e075ee56dea6872bc17e2ef10e02cb2e962fb314486c6d0496d31983bcead4baebbd1f)
(pk 9 30 0x20cb547948637843665f0985f086cc5f4da37ca8795f3c4f720994bb12efd9f14a9f83af8c414cf5291e2d075df2913ec5afab00ea9a2e1045a36a3a6c2fa50b6bef309a5dca9e2ab17f48a306af6b8bf4e0cd4cbe734faad36ef099952c87875fa8e93fee3e3306a371e4a5f89dbc0e63568268f8059cf3b27d0c5a63d1b314b3e5e9b0bb2f93eef2fd2ea8e0768c5a1b94968eb3a25db0155ebecf95c8739a990da08ed5aa5d69a9c5f0fa6da45aef10a7cc6ac2ff98539f1325e545c1e168e6f73e2a56fd5f1281ead619f51a9c4f9765f29d7d434747c5e0d03ea5cbe617d2c5f8d9296956a4fdf50594633d2bf27fbce602c1c74cf147db651f27ebe34d7d383ea5079292d28fccb21dc39a6a20fd2b0bcead7584c76a391f7a0d88d29050363af331c2ec829f5e8cebc265f6ad4c5314f487de7360d8de1777b9d15a87c4dc397a6529afff49f474c5d60f20c2fe281e1b4763701eaf1c82ed9e829f615684cc405a605a5d89be51d51c3c878c54d1d0fa6d874bdf))
(br 263
(pk 9 30 0x28e0e897009587a47f0e8ea88522f43dee5946b64462fd4c622ff986f740770f73843a33112eafbe207516b84c5e1a0d9d91e312fd7a5a2bcbe94d284530751a0da17eb65ae1f12905cdb4c5f3df0e0a0ddcf95a2d6917ef76e98afd30d7d57c0f72e4b168f85bdebd3bfcc52abb0af8b30b4872e80ed0505d1c0788bfc38297d1a7ba6c854c32ebc1a3e53217b86dd7a6330b6945210e0d10596dfa94e6cdbaaf10cbe4b46d1842a34c30e8b4ec8f3dc3b7b317dee8d36c5f3b7d1531687c8def61c8dd711b05cd86e7f28c50a6511ffa423283e7c268be18918689fcbba57b98f58a6cdba9b5c366d22fde337929e91991f7a0758ddbbd2c7e97f8712f412bcf54aad75a6c4aa2afaf4c51cc96db5ef2e0166789bb17ea60af72be7d998a0f3dcbe9747ea4d263da443e68d54ee9e78710c3cd39417f753e02f3468f8d387a30857e8da70bfaef2af17e9f0fa34c786ea484764d968c78f8b6dc340f868529d1e19eebaef429ab6fa95387d1ad730f1d29c2ea6c7647a5861c7c54a9fc50d1d05d4baafaf4762d23c5303cb863f3e31f3fddf)
(pk 9 30 0x15aca63cf8ec5a8798ec60229b0b0e3b00cf93b4a168d91e52de80e2fd3bac6312e98633eaf6fa9ca7d253de8eca91bdaed25f99e0bee4ba365e87d4e8629a3c9fa3234b45fb7c5b8705fb0e5f1f5290b9eaf82b1c8f55b081d3ea307cb4bd1b20b6785f8fa8dede76f1bd7d5586f4a3476298bea769fb89a5d8bd234b53e9b23c9f5356a09af72f97629b10985f04d17cbb3cc6e13218bd3e4fb175e5830be46f94c7cfdd3ea56381d1d468cc0bbc842919e0f03ecf2b412a66cf7c393f44335356b56335f9532ebacbda71d9b68f32988a5a7b94c0f85b21882ef5eacb94b5a81ea4a95eefae1a5d10968cc8d2d515f9451e3b759de8da713462b298f563e5317f4a47a9e2e55f9fe8af2d519879f6f85a53c19ee3f5f0a6cfd7a993e28d78fd4946ca3d10d88bc3da903e975e6efa8862c7ae0fa2f4e5f05f5f29d28be8295366a2c3b410c78f53d58e70c63ebf31f525592a346f474abce8791c1bbdfdb0d1a62f83ecd474314cbcd3bd05d37d1e6fb2d188f8d47469a3eac6247d28f8b1fbea55e98ff300d590b5187d1d9747663cd3ab5e84cce9c42d53874b))))
(br 237
(br 42
(br 103
(pk 8 24 0x964c1f3097c0f24704b190abe069285f4385f87884c2f8875279a4207b08100b770940694c4d04876390d84daaf05eb58f6581c1a9b01ca08762c7b6fd07b46c9e9853d06f42bd8d8b0c194a0f2a495997d2b45f6da0e8ec7e698951e3b28b4c65dceab5ac1a707ab9d8d26a52758495e7ba606f2e57d3832bd57b2eb4197583c020d31ab694adc24bae5c875b78411e690d9808ec8f06cbec788ea4073174e6f7c3b336782f8564d4eab330943b87)
(br 70
(pk 6 20 0x34c04c75ea54ba0169b168ed964ff584b1c8f36c1fd2bda20c9558c1a431e81c0517c226f4c1bbe31a9c1ba09a78736c040f25)
(br 213
(pk 8 23 0x57d8ea2357581c06d1af27e6c430664ef4a9752883cc74d8100d0d6890a1f538ee5c5a808940ea34f9d8b4a905479d7de69d395a638daf5840f516ea95b61af1f8e4175355f4a1aa1be6ae40b4602b106e39b75f69814bf1f3bdee5a5780abf3e2be84f30a0f21e209b469f16b63fca699295a568f894ada257c87b67c4283f5ec7887a0f010d58ef8abeaf391c05b625a536e7ea4d2cb3181c879b661281bb6bc55f16b48ec04dbdd5520e9d5387)
(br 99
(pk 6 24 0x6598d0f1ce4cf6f0a2d425a6b5c24be21d78646aab0d44d0f35ae1aa6e3866c7449f03b0e0219c2208c6c3edbacca28bc357edeed290ead)
(pk 9 31 0x66610788d057203b60fc4a6bef99efb5c9771fe4c64f7c493782c26f9c9be04bea918edfd30fb05bf41b1ed773cf4c1536bc3d191a84c2f83f8f444373d82633b014be8f0d37715fa61aefaab0e625a12a741bf4353536e7b058f6b97c4a1a35558650620abe1357cf8cd44df0fb0ea3a6b407893f841e3261202afa7da6352f84bd103c27d663872070d40eaf8b509537415512b0e03e7cc7a226945891ead5790f4a2892ead57cdf2fd399466333ba50cae5b647a7ca56d8114a26c3d628e109d69d68656a1d5e2f8c29feb1e9bec621af6b50f0f41eafdf95a41817a34a528957acca5010cbac1e43cbe193a5ab218bef35494c5fb772cb177ca573c6cdb8b85b0c4f3df01ab0a4c7421b1dbdc86478ccbe519f7784c1ca2a5a7198be12cfe1ceb1298a2e9e2c2c76c384db61a568a5db128d425a50f117c8652e5b7ec237fbf5acc2ff594acb44120723d961b57d8e1377969b73e51655583f4db7ce6436823d6dbac1e5281ecf1bfb6ca9f1abad4ac21a34ed8bf873414d8bf4e4b8029feb1e83413636da9d87c1dd)))))
(br 29
(br 103
(pk 7 25 0xfd1ed8e45f09864a3af75894d30d28d5d962e7c9d55132613a503bcb83e682ce6c1f0202d2a890c874d8bf5255aa536572151f908752cf1d9528f0822f84d382463d2192ac871c04bda923d4603b2d0c766597c79b1a72b6f57df07ccd5258fc5fc984d5787)
(br 92
(pk 9 32 0xe7a987c8582bccd7c2da7262d3a8df2fb19860dbf328dba662ab07f48ee2e57da7e685f1919fc486130be8e83a097ef6bcf989a4b457de6b4f085f0243091d84f1c6641cda7f1e6169f58d058da746638bec1a2093ce6dde75094641d5192907098b4863b0968d503fa4d42f8eaa2cb4f10fb30667cae8bf91933262926d8caef25f4fe1c32b41661233f2c22509bad46bec38ed85a7c4356942fabed86f6f098ed4f00b23d3e02298ca8d493e2a583e55f21b1cf369a1ae98cf7e33df0d68ce64d99a4d17d5585b0e393cd6fda0dce0d68b0f841f8bd78aec38c7bed352d398e625ce19316f8b48f2b83a7c7631892bf720788084c57e9be46c351168c8974fa8de79eaf28c62d04053612a23bc723e9425392ad38079b682d72babf041080b631d91e021909a7d558e0fd52afabd82f2d050c3192e61e9a5735db)
(br 202
(pk 9 26 0x17cd3871dab804950f108bf44a23218d4f598f5a61c1c210789852abb332d121c8f03a254e512fed8662fe3c5d6331fef0be17f1e20fd932c99e14a3a230da0ce63780594ac1ef61e7c0a4be9f298c6a4bf0d88cf35936f64dfa940427a66c78625db05d72eb19e5b04c78efd4ed8615f6dd6a72cb187257ad31f09edf52d23127c4c0eef759080a9da41e514393f87ab294a5a917d46f49f0bfd6a3d3579a457c9a6da6f343c5f890a54572478292f93e63cbe98687ef9a4f0c7ea45364d095653eb3643ecf07c5fef28d38433eb275bbd8e4fb3c6aa96216c574f8d5ded20f97fb66dd5a6ca6f35e3bec7b353b7e13758239fa22519ac9aded901e2d52e0bf8e4305c7235db60a9dd652cfbbd8f6fd4728c6d875a3acbe596cbccd050aad8f56e10d93fa668207b04c6190d84d5a35658be68352a2d323d4f7a19e953d561b2cbcd52d94fe1c97)
(pk 8 29 0xfdf559be20884ed991e03cf8a5db0252f7aa887525e2a52501e6ca563de93fd675e9843db69ad01c9b57190d4862fd389f076baabac8f6117d5219a20a4c9bbdae21cb538297e43011d9a7e6051f669b55109e6cc36245343de6836828dd70d85852bc58f29a26986a89436d3a332cae019f53e1c57bbd881fa15eb303bccaf95876095ba65fa6c629f2d01d0e21fcd19e76eb23c0761e9ca35f2e4a566a7275a624c3a7ea85b0cf1ca23907ec665c2251e6cc841e330261cb4bd1b05b969cc3d5758cf4c8f0171c4837360502b3219f25ca5516d81fa8b193e16c4a2959ab8ce6cadd313ecdf35de42730da97c83b0fc5d52d7c9fc3946bc3b01eb23ea43a13))))
(br 92
(pk 9 26 0x199e6bd52c2dd6d041ab260712ecd364bd3128c7063274dc3837be288c63fa448e31c18c7be6f8b4261b2164f4cf2caf76990aa83b0e69d391f5f29a4351b759d1cb7e127375b1d44eb3e14d2e0fd5f06f7d058de45b0e7040761ceabf3b78dfaf95d8259055c31ce8ebbe6ca325d355e45cf35cf66022af931a19361fc71be76f23ba64377bcd2d464f7cdf16ba64b83edf75eb8c74e64da6121f653695c86b96babde472c19f18e897cc718ed04b50384c8f7792d455552696f89afabbbac7602a361d3f4a6531e943197e9a3310ead194d2d0d6e54e4794d62334def84bfa2991769b520f59c5c5359aaaa55e3963b7fc85b78e76ea0c630fde42dbff58ad752ebc59d1771958c146f6740f15579d76a058eb175704b4d73de48635538f5175795f16c52b3578e467445f9fdb)
(br 213
(pk 8 25 0xc39da9c2594ca65f8988fe38ec8570cf882bbc5aa1ab5799ba31ca70e07c6a620b8f4a15d4a07ed89484247e7812a53a07f2a78b0e4ea95cfaf6614bb79356bdc769e20fc03e3ab9b60403e4a3d73e538ec84678ea54f808946ca904a971cdf8175ab6f4429b3bd9a9cb405573164cbf7933de63575a9c9f13722192c2552eb5cd501c4a3b31af5a08b4875392d1e4fb141f8c774374633310ed0a6ca53532d388625722d0d808cc8424b21bdd0a63e5757c363b78ed5f75bcc5ccaaec3a91a741b6d0ec48762b8f87ed7a951aae9196b479cb079475ebd759bac5651186d0f1216d38067c8fd3)
(br 103
(pk 7 28 0x3cdae2346e8336b1edd6521617ee198afa734a536ef5583b4a9404a5a91d8f351e2b84d194ea55494f1f091d8f49b071d46c9d0854cc7e953c0b52bd7987ccb9bdf31f61809b746cc02b9c4a2ac7e9aa32f6b44b983d7a635cbe01d055e130fbf47666ab5299f87)
(br 202
(pk 8 37 0x79879b4b40b5490c7ac6f0d0f05c2dbce487fea3716ed88dc7dade529bc9d0db3140b42ef4d83b2d8222eb9e423d295951bedb360c187516e5f72968caddfbac11a1f968864d988de9473cf2154edbae7c39db37898a838b846f32529f0b34ddb4808e75688c85aa556c16fd961b2cbcdb2a7c394adf01f852422566478ed4efd1eedb0596026b7907d6d951e3c7c55aa545d9a61b1c761323d52c1517598e02ab0e7d46cbaf1bf7ed7e9848e31efaa55efd60b7ed356baca9a37a5394a54a61efbcdcf7b9084ba958ec4a53b32ebdbf37c942ba1e1c257db32a689cb99e8e9f6ef29a6dbf5782e4265439f69827d621020f)
(pk 8 28 0x6a65a2b9d985a04863d5784b7e16ed882cc840e12af93a6507a7d5e4327e5d79f927d1e29588f48f65abc86ea5e24a01fe415e6ab57d5f873cd525d54aad63f6c3013675d8cd0c9faa5e387570141e47a52bd2f4d77c6fe1c8f19b1a7758ad4f8098c0f941d80f9f03b7ea74baf2a397f48f00efd568ede59ef8cda46c03f7c947783b4b048f53894074119a7e6c03e7ea8ae0162b9dabd45bf6822519d6bc82dbac0b66a47d48a71a50d9afa0294a9552bf0d8b4858ce7d5ead79c389a01e0753aa57239570157d96dfb415112bac253e5f017f2029f31abc36ad27facfda723c677a57cbfa6a3)))))))
(br 42
(br 263
(br 103
(pk 8 26 0xcacc1d51c3ea22a951a1b5519b49046643890ad86e5c531a0a99b793668e9bf551a33d8663a1c76843285be907468e87ce4746a1601c3ece6ccf1739ebce191c84d96c151341a50698e9c422166c2048f36c630d37f097c17eaf780a5f23d5f333999eb9d3657fe94d250f55e6782ec990b03d68c12fdebacdf3307a9f4c6bb412f85fa733d1d468ed4b8703e24bdd306bac1fdb0274e8ea233c20fb3cdb250480ee966bda510da5de8d18febe34a988d8aea05478eac546edd0163ce633c7c8f3b37c63a243f4c4a5fa9)
(br 70
(pk 6 29 0x6980a5d168edb0d1a016f3b26e7a6c3212b923c1fa8edd63937d645c3421b375aab1a94db5ed12bdd68b90c04257b84c29bdf34c43c20dd0457e9e1c0d2de890d3edf25)
(br 92
(pk 8 26 0x64dddc0754b16c2612c1a20390aa5af54091dd1a39936e8f9ccc9e1c17e8e3b317bbcda4243ea916e821d69b1734d8ec38ec845aa9c2c69ac8148f29e997c243246b70f8b423dfb7545cf6b9e836478bbe3c0fe9cd8d366651cb6a48a0dd964325f6eaddaec7ef8df0da9a431ca2eaa5f36a8b0ea92504b6e236545cdac161d85ae9b9f0750fe999aa97e9c63610bf17eb326df4db9e4dd48084c175785f191c8f53e11e1d826ddb0c7a0a7c25f6e0c18e97dba5)
(pk 8 25 0x4d8945d28b1d555345840f79e2e81cc7a5011074aca1b169d573b4a9ba097387eb412e3c55bbe12a1b3146955b3e45d0391e0243a72ab7ca3174be26c3b17d4721d48494b3ed0777ac568f74baf4c16b1ab4330105f1e2ad51dd374953e07e4788bfb65163996c75c98c8621817dfad5166a394b3e332f95a41d2929b604a3d656e991e01d9a6d3e425a75a8a6ca25f0123c83d049b9f399b652c1b4872db078beca8ba0fd1296f137d646facb190d3e51c26da96b59ee8d3124351c5f75a6d445fd50109d3802251eb0af555721b6d8475accc703d12191e34d2d3953472a968d35ba601eb2967c3a4b8a69d421c1d4325c399f097f3662faa55fc385f0135428cf751a17f0f1743617e7dbe56e9bad4b46af))))
(br 103
(pk 8 26 0x3dcf5e539c80b1cad0157d28c70612e8665cb14ba0deb37eb04aa0f32c4d45d66d868cc0d83250a3c5eb7094a57d398a52cea376d81edaa3a31a79cccf2161f3b18b6a255b852ab5c3011da3aa7a8fde4781ac25f003e1e14e68b9eb2a6ccca691e43fd06d9ec98ceb54e6392e06dce17c95d7a61d6b41afd12aadbed303d854b8714cc633ad759a7fa29e10a67a8dc87559cdd66361a39fa4a18d5acc675e0da529ac22f8107d4a2fb3c2fd10eba4eca5216c2bd4798ea534b39ba9)
(br 213
(pk 8 25 0x1de34c287c5aefc703c048f28fbabc727345f29955fa0947a6b1f9465205b12e397eb2d845aa195b5f296f47c728f9a4b43ae577a1ea7b129545170794412ec74d0d66550696582af99e8b8041f3e1674929a6aa1b06a7e6c188ce880d2af4e60dca8bbad65dae2583294f721a7c24171ce53dff48342c10a6f74fb3ad19aad18066d44663957868976c682c2241ced973a2ed107eaf21947f5a669efca531e107eb599b72e8aa46db6bb65a6ea03a3c4dd7cf86ef953e752179c7611c3c1e52b6d3e1a23c241b47128c7c29feba934c860d6b8a363db6386367a4a32d2b7081e03c94adf301e9469afa757d5387)
(pk 9 27 0x1470385f6323c86cb5180944f42bf9bb5771ed2e82a70ec5feb28efc5a61df2942e330fc0b9375fa62175b2c7aa68472c82b7c054ea34db4118d469bd341b6f04c71336d82835bb7dbf14b97dca5986d307867449462db28b0d4a9c0e434d91edf81e021265e994407ac75e9ef8c6a7d04cb5125fd2bd445f0bbdb55a8e7c0752894c286f334ff54e6dcfaa70ead0480ea5219e7251e9a0d698d7accadd304d1ca25f23c04a5eb28cf866c61ed6a976cafa969ca24323d8e63f5b412f4675fa6015292fe9fadb4f86d522fe1d4655866f884d11f2151ca25a0ad05be14cb763663b51dbe25a52195fd654bac086a3d18d9bf74ceb0b59cd91e6fb4e9c3d17d468c2faa486a7c3807eaf3d7e8d5982ea257dcf51a528d1987c112ed90601078befd26fada73e5d89a0917d8757805a8cbe29dd6bdd6f309632aefc2c97ce40d97f04c725c259f28f2c57e5bc4aaaf2cb993f6e318375e5a073e8236234a5d625df1cd5e0db1dfa7312ea7d3c5b2bcc9a78b416353bac4b89583f10cebdb494a7d960c11ef82ec3a6c25dcd5efd36a0d82bc76c534a2369b6375b6f5cb9dfaa6abc6aa74db0c5ca2dba50d))))
(br 103
(pk 8 24 0x2e0bf474dab5931292e335786d5232381725e94ddd465117a8d8709a1e251c1e56f94d8940d66ec57c34a0fb77a68122f95d8d5f5eabd4e078af4a257956ef80f129b47518beaeedf790bc35d7a661215194717f0e9b0980f16c33cd66288953747569990ea4682cc0f41b0f4a3e2ceac57f2534bda50251c66afd2a8d3613963414231a7aa44b0f2cae5f21ab463d2ab4ecdbbddf37d4a8f2bcaf1f31bc81fa7cf10e8c5e96181ed32119a1af4ef5383a0e529d8a60a252e8c47f284c12a301eeaa753ce6074ec09a1f787ea8ce6cd3555ed581aa50221341d32f94a3b011d4be67b6d36bda907cbeb4baa9ca7692f80d31bce8f5407f894da555a8f0e69abc1a8f2bed040d2f94b5ead02ed92943e9cabb761c8ecd9f16bab54b5256b6ef77ee7)
(br 213
(pk 9 28 0xca0f01e94f02dd74b6ab746e5f9cd0f53de65bf7e500b0cadf8ba80e551d793a78615f283e7cd25a3e3969c0a07adc7d98ef03c46cc6f2cb654f79a9c1ad7a219d79e41ed040eafb3a18a7d1b9ccfbca590f8c7bdc4503fc5d64f9ccbf17b415386b5e0c62b4146e332318e2e52c1ae72bc348757d82f2140f39a882339bbd8acdc0b43b621b4cdb0aad75de9064a6981e9f23c83c7038de03edcd8208ec859d6621af8bc0a2409caaf6db5c47a08464a9f5388572bea8a8e1e3ab993f3608d4c1e2d26fcc66d2078b5d6a3de398f88df2b5e9f541ccf8ec875ce8b83f03946bc8b9a9975a6d97b3a6d9bc2306ca74ba09468e2173146be1e1a714e6ef0566af05b1f0cf4123e6c4a15afc54ceaaf8bd9d43c0487c5dde420f15e39b140e3e0d3b7808bd45ae4795de56c86d6e37d3ca5682d35691f7a03faea40a020d21c36579dab4b2ef0eea9874bcc69178091707b9c2fa3197147c5a6dcf8ae25178b41e0dd507dccd3e6cc31abd38044a41f3ea7f22dc086ce65b8d53aaa750be7d5b523ccbebf87)
(br 92
(pk 8 32 0x79ca5cd14d89431a8877a08cd065a134de50b5e5ebe16957be0e1aa6c7225d301328b5d6a28bd78bf0d5d70e30eeb5204e9038ade9e3463a8c91e0e7cbadbf69cf8eaf32baab0e3ac1651fbcc5dfa3aa328c485e8f15da73e0970ddb4e789a75e613238b9cc6afca11dbf51d34c23269cd8afcf125063fc2a3682552554f2e31a6c4fe1c730507af44f329a2fe4be1d4bed77945d4b4ecd4484b2c3a6da0b5cdabc4d6f39f9bb22dabee5618a61757abb9ae1f8de7305bc73bbd5a847399658ee76f2381e2097cabc5ae37e08c725ce6a58328f16c7311928eeed763f90ea178b87563334d8647a512d359ddb)
(pk 9 29 0x3fdb0a2bb7e0e33f231ebf4d5f14d66d342250b689be4337ce6254e0f1becc47e1a529ccd4a0723e6caadf1303e5f21637b498c4af89b0c1c7566d36d8760f0d50c43a3c33a5af8c6a503c4a323bcef83f4dd483b66bea8c5af30976386546a697f0e09310f953e4cd060ba94a914abedb61e7c9f29e12194f97cc79b0be120e09bd28ebd4da3c9b2d21952761ad19a74e19e2482eac0742a35529dd43621bd20b52a8e88254fa63517e5a9b36058d4875216cf867a13b660d57ea35394e5f4fe1cdb16b31aa7d52ef05d841c29e3b4b5e8bce60a1807f9ee49f208c766a26fb6cbc662436a56301c07e1da08c80f2befc07b6e6c4fedd698e6fd2a8a3ad777a6cdfc38b43706514798ea37a6fc07572889288cb2c57c38afa097ccb5e21b4fa95b2ad2513eae65db0210de7666083d4b4e33d330a8a9555be8ea0df12fd569b1057ad3eb25c4d))))))))))),
(br 124
(br 122
(pk 9 35 0x194a575be2c20e90e93edfe7c585964215dec70c6c14b169533c4eac7612a4b2442fa3af10e45d069b9f6d92cf598ddecb63d7c0b92258a93ab26f8a3af34b2177b1ca9533b7d299e0acb51b11524434af8896a21e9686070f3e597b1b9e1492284777909bb8c8eaeea9274e74a6ff0407a31131c09821a535824a318be97328bc3f15f6306a59cfeb31c79a250d01258890d92a9734659b2c9efb2c181aa5c2cc1a9278b7731997bcb2ff3ec2e35863785502ce682284711317790dfe59af1d552ff25875c9a12990de7cb86207a910d2d8ecb304345e59fd32dbf0bea4a97c48af12a5cd0bd65fe52b151bbf49390f235522a695f1210512b10a4b2ff77e92be1ac903b1fd42257abea311270306485a5211a90e3d069784e9639a70d25e3177bcd8c9c720c7535ec9ae74b61128d42feb12ea70f2387d14bcde9c9d02efb4b2bcc754b5194e76f45b2f1148f36c8e609788886c4ff61647428160cb7627fd91caf9118bb790985ec331ce6535e2ff37e4c35172f95e2bc825e2d44bae70bf7e8ba548b5418bd940bc318d1b0b1c85ea33d2a4890e10ee69538f961798222390d09d5e534b30ba32f9466a57a8c0c0757c5ec56fc8737ecbd3a2ec27f)
(br 102
(pk 9 30 0x152ef16a6e576d88865966eb7ebc434b068c772e616794cc7d930ebd4d7c8e53edbac518eac328e99e57f4a8ce6025318e49b248e48ab70e7df30ebafcf3807cad96baad8a75bd8b2c072501fbb32f7df1c7759cd24dc231fa8c170a3f5dd87dc7422bf87fc0b6a908efd31274e682e2de0fbc63f73c8582ebaf0220b90a9b52c6ff5782bf41a194ba517c0382dbcef8e38624537616bd5986c8e03a16050e9575d6e80e8dd8ac2020b7be5c320863c705caea36fbf5e74b016c986d7f8a1eb7c743c5f34f3596840702e3ec3088a4c3fe7c40e8608b1f06737f906a3df01f0463a6badb2c2572f9470fa22cb61015181c0f260149d0175e8e0ec9b741f99ed21903635de6eeeb2f95c2fe590aace68414b6c897fa2d40b74a2181a73481732482974f3e921ecf46acbd74a64691a87ccd21a698e8b43235c28a9db649831a1936fcf7d84c1da8917646bb672b995c5bdd982732a40a581b17c7f53d37d74694c85ba8316b19be7503a0efb147a9224dcdf225f90a3a4b1686422fbab0477eb2cd7a739b1e63592f)
(pk 8 22 0x64c63be2d5a55264f5d94c244df9b97dfa00c7f69b9d3717ab8d41fc5fdf018f68c57a5032c2d950660bbc34ae0b8485fe51cbe030110547d608c36c57a8bdde7363d525f2b8aeabd2b290efd01ed8df0cb48bd7d39a22ab54947a50d7ecd86f81834321b658281d8e16abe11054d1e860f59a97d462f4dd785e836bb057aaf21a594b0657070ae0faec217d1ca3d6a2be92e78d0be3e80f5d35eace68ebd722022d02d195296619867da1ec60c920ed9d423ef82e621cfdebd46e42d24ba7)))
(br 118
(br 164
(pk 7 23 0x2fdbedd29bcdfed242c9d06e5e8e32cb2fc8590de6d860a4ed28437b137d0e2f15d26864be09c65b22f51310579b4f783244c711c4b6f80b00fcbbfcc4aefd90e2f09f7ff40c71eac85b0dfaaf98eeee4e13de2432bbfc1d21c5fdb01e6cd3f5)
(br 214
(pk 9 27 0x65803fa193f52d06a50090d7e7312ead3fcb9524b08a12edf260355e6c57296a50e6596eafde2f1bec94f85066ddaa536238c7b731d2d30dbf1e69796e02ca097c0a4be2f2fc9655cf1a30e75d5cb2ccb19f20ca7dde2fa2db26e978e15b0d526392d3f5d271c94b6ec8709ec8e9b57caeed95d2f12d4a2f6df761383f7ea6cddc0e3953488c1f2043206a9a0fd36db0cbc97c52e5f8b9561efc79af2a521c045efd1688a618ec2b78be2f114bcb09d4ba4d09e95cd13c7262f316dd19fedba21707f0d0290baa74cd6f51addfa99617d46c767414c9a6d7eb6af21a2f7a864f330c4b3b609be2625810355ca96fa7c44dbf34a12f7dde5717cfe3ca977d72ef39abefd37d2cafb2311ea292fa8c2fe38e42f9dbe78aac2f92f970bfbf1892cf5e4a598654e59e44f4c9fa2035e695d44870be2903864276eee7)
(pk 8 25 0x2acd945cb326805926fe80e44d25f64d11c0407a33cd6a2f0be322c8596fe38fe15b22327cbf62ff799931387e46ab84fa4056fb17976cfe91a571915f5df7612de4042e579b05bf49a4d315de9aab0d014b2968c2e3f8976ecd38206effd449aeec2e314d336621f7bb54a9a5f7e8e5b27ef96095d4bb6528db576274a42edd0dd103f18233fa830659317d57be0c88ed300b1787f0cb1eab1141e385741889cc35466c593ff7c27d94dd5d97d0ca36dd8a3a8c452d53eb963260ff6ddb2797790ac7bcce5c3684da62ff691976eeacc7a25bb0162221195c836ff5590f783273692fd569f2f04e7a0382aac53d2fdfe9564402c19afbbc5e11ea4399cb86ed30d6ec338e570a5e4be6d54bb1eb76fdbf582c21cf4d074acea8fa8a50d0c87f5779156fd2a2f59bb7)))
(br 115
(pk 8 36 0x14b4fc7a1efd94d1b8c78594b44e63922a6a9718ce729752b2ebc6d9f35cc415e717c1844afcf8c8cbeb37b1d9321ccb2f9ae4385fc9ff906a9070be65a5db674064be622f2825749f51c5e1765d296473d6c703b0b18d0e39f7c519f6fec8c5a4cad705cfbdbfd08bcf84dcf4183f57965963922042f8c65e0377c04e69f60de1a8dce690e6fd7c267dbbe976cdbfda703451d352960de87a0b6909bf5df4e7f18eb9c415390e50436afa50ca0c9ff0dbf75b61b2cfb17d5c9b8f39b93f1707e576fd965f7c49fc7b1cc789a2ea35fa17cf3468b505ef952ef55a35bf9f4a6ba01f7c7d20d1a1d1b26d41b5d94aedfe2305c9d77a3a8d7982284c1f6c96052173ccbe55e3ca58d31f5ddde45b0985f4de885beb8de8ba96c8edf92d8e5b9e477785fa2ca8d8365868074f9)
(br 109
(br 122
(pk 9 25 0xa351c86afaf7bc151a52f17097c2ca5e8ca3a68e43425c7768d25c5fdbb970d37f5d39a8f1cc757df616f936353cc31df476fc41639dde5574451721d46f32f1930ff0863c717a8224d270bcb778ea05822b973cf4e5057e733ed30e0b05eede178a5cb8178b90e3914f1d30cfb2826ed1a789bc533271a4dfbdfe39d392c32f7980b0170fa6d46abb1bc86fdaba30b73639bb967bb21c0dc173ca08880d0fd73b198e727da58d403f14c5d6e37f9182236e42d2069792cc1e5c0b8456fc0bd359625e509df679e8c6af35e2a52d3e39a8e0b95f7895e0a425e63e5938e584cbf226fe4d463c98446b7a6fde40598f1753c3ca3847c0b0c339a0c0dd85346319f27425edc37add6479b84b9126edac50376df9dbcdaaee14abe93472c145b3fc4f85de6916d8f5e11c2536619f65ec3fd437e4f859537aafb0879a5e1a1aa1c0fe9c9625de517eb)
(br 102
(pk 9 29 0x5970ef9f0725864ef2203d18460b32a7e8e616b765764abdfe2f5f982c8a6551e9e0cff54a7d9d539cf88a0a5ddc9bde8eefbba388e1411c6b1c7502c9bd395dc97f9dde937e57a5d6246ec56f675ff8f18c632f2185fd67767aa30fcc798feec0f94a5c20d75914c731f4e1147b783a8ead411485820fd8f7fb4a9f2631d8cb2ad55e51dd59484e470f725d62ffcf7a65137aecc3f32bc6425a8d47c7abe070c9ddd5242f3b239a40779d791df10f9f1bb5f82bd538fa18f5d2c9eb05cf0887ea6a97f20faaf5183ee16df5eac8e2fc2317cb08bcaf2fc3f5e8c14ddde0d9f17adde39ff4bb29969cdb7887acb6fcdac16152e51f911d931c7a0ba6e37856f1117b6181f04b76320d52ea77fd100e1751dd6af807579c7fd6a3efb29794e4b843372d49bb040f93114f85e87e10be8c1915bd4e576cb4453b06bde70c9bc01d8e6e42d28d5192c07c2f399319a69d6ae0c58e6ead4e6b726ec16456928e343e86cc1c5b419d6914da2257510d03f01ebc325746f9d7)
(pk 8 21 0x7eea6dc3d63dbb43ca09f60bbcecb2c8e0e639102e1f584af455e653113bff6fae5baddb1d5ecb06505b626ea3a30f2891659f6c634eb9794764d86a3a8c0f3e2baddd382753f5e0d258bc591c33534473f26bfc2ae8afc24b17c9a51b765bba76cf58b9cbf2bb4165069d0f8798c354eabef35754e9badda7cf34ddfac5fd18eeebcf44b3af26934fb43d47574723d6fc9730e595e02d8e37ef807df63c114a903fd79b81147a42ef54add4d519914349bb99879e0675edd81fb0b9ed721648371c9badd83688dfc203b7c723d60b9f5e0d7983f2214dfe8ec68b54dc536798f73217782cf804d75a9355753e4fcdcd70d8bf9)))
(br 103
(br 137
(pk 6 18 0xae632a72c7af2d73ac3f438f55750f473fc4d5e51d86c70689c790a773d2e54f12949cf3d3a9a539e8129dfaf35e619)
(br 157
(pk 9 29 0x5793b1c85fe0a190163c402c76d90f4a382e79ae7b1c7f1397ac629d7e983e9d8472c3207da689c7f034a05b13868c44582261380e107d13a19be49a454af8b28cb2253af010cf93bc8779369e68646daf07d133183407acf2ae69b4c3ca6a57fb5ce69d604a39d90ef9a0fdf173eba62b65d403561e8984e321cebaae51c23a6131fc058c011cc88835d3a867c91721883de6990ebe219e76395de49c05a6f5295a687759d77a21d7c294718fdde023b0d07a1ee98e4898cd3d6e5c1a7c40bcdfd089a54af35d05c7621c28764e0893b5dcb82b9ef34271906d108dd25f83a6d3f5d54f08e537d4a6a155b674d44ae133bb26e4dc2abb9b68e0537886363ad3c87c69394aeb61cb1833705052cba6d9ef3f5b2275330823563d2704ebf6b88ea784c7f29bd71e192f)
(br 122
(pk 8 22 0x3ca12bac9d28895e7ef912e2706a18c75fabef88820a63f17e5758590d73a110ff6617462198fc18fd7e4452dbaf4e6bbb2fdfa87326171f421a51fc02c1fb1c63f31cf546c221f25f8344e56f17a2193a1098c7e013f817f25f88b61b4e14dda1d1cc73bc088852f34208523274a855f64704e876186fd283f3b7bf67af3808a7a57a83f4257c35d69b8858fe5841f54b5e53de814de21d8664e8e16c9c44d21f805ae1abc158e0b60a7e213a122e9bb650b2bc471d5f157bcd17e753bff5dbc5593cc30bfab00b638bf0af383085e505b3f88557ea2e70d132ac9bb7cdafd8de1aebd863f49d177abf6631c83fa72f)
(pk 8 23 0x6f8a6f94311028bfa398e63d1dfa43c99e7a73f7618a6262df7dfe87890b2763451d4efdc9d58640b6041eef864b721eaed1c02fb4331cc0b37e1e2532baafa52ddb43ecf4335677664d563b87835e4ab21d3add8906b76b94cf3eec723d5cdca51d8068e55cdd872d09946577abbaad96bf6244c731796c3110c887e6d19382262a32bb2db2a52757bc94d5d09ebe438e544142721bd4e6d86cb2b828370d91c0d05b10c894d448583ac2d7a2120f58a3b1c7616d84daa37eb2d5ddd593305fac70d49a10b1fc463ae80befa9c41611113326a3798827a591d9357765bf47b563bbca04324eeb2f))))
(br 157
(pk 8 22 0x53878c3ba1a818c6474b2cd7115766b9cece984e6acb8b02f5cd7190be7c9c11f7e21c75d7f27fb2f6479a1786b5d5efd794f95fcb8ec06cb03994da4e3a8c9291788d5e986cad987d290f3749c174695dbd59d6cb5de71c3187c8e445ae15cb0b37721c0c3ebe695f5f1eb9e9b98ceca3ec305cc70d10e4135c45b29b84437e231efcd71900c45f10cdf443b68c79b93de98eb2ebea3436f282c1d6c9b54f29bb0c832a6d36ec3661e2763d3c87a98176332f76b9c0bff956daf5db)
(pk 9 30 0x36c82d6f8e3ba53081ca5831eb6ebcef5040742c423e94bb257b1f7e6dd9736e972975ca563882c981caf92e9babadfe08e5cc5b2d7e7b25ba6f36ff4afec30522f2215e559b75da51e4735f041cf8efddd9ae84a5af8f5b257709ddb2cc7e65912f39a36807ab6532a9bb4a5f63ec6d9265c6adcab179bc03b0782b7050da6e41d2f782b7cf83a39a9b94f28163529328d817261e039b756cbae1d8f4c651bbc1c47088439a845f56338e3b21a560b5d847a575782ecb51c5a63cdde603d754e22d8613fd073441afe1e20b5dd6f55e53ed6e37883433f8e22a7624e141612f6be909c016fd318546bd59213b68176231c9f5c3617e90fadfae77590784344196a418623a85b20e7cdb3b28e26851b79337728e4eaf1d8356e86945f9b0d464ef0c6af52c81b5f84471caef4bb48180ba4cb5e870b5bd31c07a541b3ad9297c22729bb53dbb2dd80e2769efff083030aef4ff9)))))))⟩

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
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

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1.result

import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
/-! Kernel-checked branching certificate. The lane-parallel unit propagation checker on `Nat` bitmasks and its
soundness proof are adapted from the merged `Green14.W_3_15` certificates by Michael Siebert, to 279 cells and
17 blue terms. The reflection step (`foldM`) reverses every lane, so the equal pairs around cell 139 fold. -/

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2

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

private def cellTable : Nat := 0x4002f2001b5000228000c40005cf3bcd000863caf21e878cf4bc5000d33c2f01ea77e00073000d23baee4001f4edbb5000538007440021cebbad000343aaea1d874cecba4779d18006240013ce7b9d0009e8007b4000520021d00007392e440042ce3b8d0010338ae21ca70e001e6709c1396e0400394dfb7c731bd800499bc6ee001706e9b939adc1d06de001550009736ada40016cd9b65000738001bc000c0d7b5d000ea800169ac6acd6b546c1a980061c002d20006a699a534ed21a868cd8b45000a78002e400334cfb3c6819d8003ac003760005c669998007c4003c0cbb2d0001080009400410c9b246519132ac84003c6001fd0010880004c00456002266298980088400434c3b0c62185316c218c60e0002a6098131ac018e5fcc7afd000792fabe1985eccdaf467179342bc1b65de000df000cc800521745ccbaae50005e8004dc001d0b7adc5c16d2e2b64002e6001665a969800344002b8b3acc5a1652d6b240027600162589618001dc000aa00067000262baae15e56cafab5000ca2b2ac40017cabaac581558004cc0038200090549512a6a84001eca7a9d000b58002e94c52ca6a94551492c6a417651e00193000858000d14450e0006c509418000e4000789fa7d000e627a9e4003549da745013928a9c4002da001464d93526e9a4003060018d000d6262981324be000a50005525a9612e4ac99a55000698005e92849e001df0002024a924000bc91a45000fb8000b12047e001c64791d8007911c46c90a35000412328c4002b48ba2c499158001fc001fe001bc449112268840012887a1d0006c8006c90c42e000a84290921a8411441c94a0d000c28003690440e000ad00062202801023fe00065000e11fa7e40035c7d9f50004b1f27c4002c2000803d8f58003c0f43cc7b9e43f8f180023c0019c779dd000a180068400046000183a8e980005400020739cc3a0e58007fc00428719c4390e18007ac004060003a378dd1be6e0e036e00052368d9800710d835c759ac3b0d51da6a4002ae00145000c81a2680d233c6999c3c0cd20a6614632e0014b00051192644000f2000710002c8007e40003861985000ee182600c42fc6297c318bd800260bc2ee000b5000458006a0b82dc5c96c2e8b518e5a40015e001762c8b18005fc0033c5795c2c0ad80026c000c6001d700028152540aa29e00074298a5156524001fa000cd000db142504003f60000b0000313a4e4000184d935001141324c09e25e002190001312a4a400414499242589180010c0003c4791c2408d8008008c22e000462288980076c0009c4390c2208513e420a220c519042b081166404001ae000b01f87d8003187c1ee000ef000c50f23c4002a43b8ec1e87580060400392001a21c8718006c0701bc398dd000b70da3640033a0007b0003e0d23406a19e000c0198650d63207418c3f8c50009f8005006017e001d9000f78004a4003e600001001120b22c4004582b8ac168550b62a05c14e001e8148510ba284002042789d0005009a2605e12e0008d000e98001584811e00088118450922240020e000f4108410862004a0fe0015f000b207a1e4001920014c0e839800328380dc1d86c0f83580021c0013819865000498000fc003e81785d000e78000d82c0ac16855000dc0521403009e0019609825062124002ea000c2088210461040016600085000be03a0e01e06e0018f000248000cc0041e0020c058158008101404e0001b000040220801203c0b81d0002501a0601802e001be02809032044001c40380c0680503e0203400c3080432801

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
    ClosedState (140 - 7) 279 (0x460001100000000000000000000000000000000, 0x1004042000410000000000000000000000000000) ∧
    ClosedState (140 - 7) 279 (0x440001100000000000000000000000000000000, 0x1024040000410000000000000000000000000000) ∧
    ClosedState (140 - 7) 279 (0x50001100004000000000000000000000000000, 0x1404040000410000000000000000000000000000) ∧
    ClosedState (140 - 7) 279 (0x50003104002000000000000000000000000000, 0x1404040000414000000000000000000000000000) :=
⟨(br 127
(br 98
(br 111
(br 131
(pk 8 22 0x1ecec78fd9fcc7ae41bec9edf728883f46ae6b8ef6c20dd96bdd9b22783d9ceaf0f4fe0dd162bb56dca22db35f054c2bc189ea36db94a62d354a3d1fe5e1e706bb790f8fedf5d3643db7c1ba3d4a5e53e74dc1cfbf6da8e3dac8441db2e7058e6252f2516e9096df577284c443e4fab5445703ebe2d7a41a3f8a6e6e5949d92b48379b9f62da31cc1452e71b9b29612a2138f1cd8c7307ed45c5205aecd909a39075485dcd66f52a08f4722457a32e8428347a5d8989a1da901d5dcb22ca373514259a395f23f4fd)
(br 117
(br 101
(pk 3 6 0x22ab3ab9cc6faf1)
(br 109
(pk 8 23 0x7cf6b8b93f18a94198af201f764bd9d463d4fc7ae3636d82f629068a70888763e5bbce67d19754c3f888e7fd380ee34fcbbe26a29679a6fd8ca33ea28f58d8a3fa0c9ffd3c9755c9f93fa328a981c4748dfd93cab9be2eff5d8bac6d22780f6a08decbb379e3973c9a2216553e8957bc55fd8b07e796cb7d4807b7ccb37d8b79885066faea8ac2d2ee87ca47711d040fc4d1eaedba62f140fc51eecda85068c23b41a93c8cb1dcba41a3755867dce3f8820bc75db0f889442e6fed8a8896adce761de2942e26fbed5c141b87657dfc237bd26ca8b08392f03fbf0565ef36b232d8a6f9fc5a4bf906ba73498d4f74ed668eaf)
(pk 9 33 0x37a5965775fea2bec07957450625e91dcf263cf1126fae6d908f32b84d73726d8faede2518bbdfb9dfebb6b889e9470837678ee6e4db1f7528d47143add87d36c14dd06c3c7732c752e82e86a5e2137a6de6ad87dafd2f3c547b768330bc9be3e1ee7d1570e717df3c8ee6fe7aecefe8bc4ab144d5cefb2ad93cbfe6cdf226f95ddd418f98c512a079474a0d1ea0d762128ed8eeff3c98dd3b3837152d33c3b57fa10696face7a0b9b6d9673a8873c7a76bb1755633bc8fb0f8f77d5dcebb3c9bfbf318966f03c4b1bd9f49fc6db7f5dbcdd4f21f7d78b4d74e6f655e2fca6f1ee9562233d957bba0776ba77589abcda69b2db0fcab11157a475a2a13c8dca314da896dee9d061f1d7c444f253d564d3416301e7746adee6ca21be2cd29b01e039fd5b31aec2a9)))
(br 103
(pk 8 29 0x7a4d0cf7be835256439472b85d397a3d6d58727ad689bfa08475da100f335a8502f3d2b13d5866aebd2820779b532b87bbe1f5d228ba7747e7e6fd3dcc9b13054137973d95d5b7187dbe672982667954fdc6476fbd36ae88f57426e9a28a9bebb4ae1f1cd7f0b1cc88cab1b85747196a2e296602de84f34d7390ddda6f20d0e67e3d0bc4475fd8a01a6ae9dd4cd08ef4f22a165d22369b5a0f9f7060f607937a6911b149b152ca9bb059a03f96514b42b8b5cdda9bfd19622333baafc23bb5e94ff127d361759890c4e5bd01ed77399cc54a56cf4142f9e791dda507b2196443d526f9683e8e2cf975b0effcf2157466c7aba12174ab38a5a8ea295f84c560c473be1)
(br 96
(pk 8 26 0x52cf1f66f517089a6a9fbcd449fcdb8d2de995b530729b5f4ffe896c39a5f05e5777ee3df41b5cce6a268ee0b513a700f74f9a66fdb8cce5339077b2e7c22fb08bfd390d35ceccd6a69a78ef463394d9ae353fcc6ca9e9a14d9bfea3335c6a31512fe9edcb9e25f3045534d3b6477cb14fc4533b95cd974ee35f9b730962f69ff894735dac20789a83352b89862d35c67db7dcee6f1367bf1fda545378dce36105e2d57f7d669bcae0fc078f815fb216ab60fc1fe329c26aea150a8e5456c872ba174b059c61fb578721786e1cb79cc1c7513584beb37fb169b3989)
(br 222
(pk 7 20 0x299b194e52683f1d80f5195d8abb0b8e6171d876a31957c94e756ca9dd2d72cd4447743f518ec0f4de137ce71725169b776cf7d62f6432bcc6fca173152ab45889a97948e4c3ce21788fe9b9423e0b8ddf59f234181b87fcd4677)
(br 89
(pk 8 24 0xb52f5101f236a09e48b6822e917761743714d6b2b1c96464d06ed44ad302f9654a3ae0ef941d56bcf6c3bff1755c25059d5823b18b5caa8e0c09ab8f8a11be1da22dc8cabd6ea9eeeb64372ba90ae4fcae4f69b93ef4ec07bcd7601e56d12b6eca2dfadb6c7a7909ab9525e0b4ed5d77ac8bb2a175dd8a97bfd28f5be2aced03437255207cef5c0b77dca1d8f8abbb0edd36bb05e8a6b74617ffd372984dac8ba3f07f6512927d37169762e0dd60b5d8aad34cefffc3e6fbca8d9c23cdb96670b959352f88a7e79bee5e0fa7d5a14d751211cd31b91d8c52bc4b5a4bdca69904919cf5cce540eeb2121bfbfc50c52f51210f9dc9785c179b8f79633ec105da641a12e525798b5062a57e7)
(pk 9 25 0xf307449be2d2f26f2bcfa7957568968c8e62d7c796f8f3aeee494ff27b338a75a39772d7a35218b6cf22172b3457df2d2881ee735c1d28abab5ce2d6d92b14ba767fffa9e9bbac4b2b7c264a78d6c675d1ab19ec737c0f069cbb8b19f12b169b9652eac719f2cf9beae01ee99bdb968e78db4bc1d5dd371ab772c592ccf03ccf4f683a254c59d6cca267739e5f45f2ad6494a224156f85dba751e44b6db967573957d36cfe7219edbeab47096f2fa736d8ee755ba2dd20b795fed70fab40f15603d771ddbf9e2fc078881df6c59ebe85416cab748e55957d9949be23af068baadbb0c4fe214dcefd2b9dfe3d1f6b86d98a6f9e97b9c3ece67e917c894a99c61495896df5aed347f691b93677e483edd1349b5f81d03d9e0fc8dd07d7e8a84370911131f4e67916e90dcea477d97dbe7a6b2df671d60dcf8be65ba3ddfd9)))))))
(br 116
(br 160
(pk 8 27 0xe6ae0b99c0f625e6ad25518feae1fe655b48d74fbb207fa8219d741f8d93aed05a46ad9486db273d2669ea85660b569b5878ba1b4ea8416f3c2611a769ae319fc4bd97db23d224d17dc6ea47b9ba77aa797cd607252849d661b71c9f0991c676fce8e6167530935da3ffd8ba4ebba4ac2798d97c5dd8b50d3b8df63983b4d0cfecb4a99846a6d4cf7453073baa499a293397f4c1e4ccebb45d8f7d97d4f3ab64abdbd822e92a85f483467ae8ba365ed8fdab35f6125229c26ca22aaf1eb98a473e3750aa3888fb57250da0c77097d6937f691e6b4f03b90935a58a27b52f356c2edf3a8c237c6513a950b633ec269ce3cf35f355992cbdac464bfabf8820fcaf8b)
(br 93
(pk 7 26 0x2ee5a8b62e34eadd775abd5fd450543f6a10b7f5d3c4bae67dc53fc8a0c773b9bbb48ab17db0f9792b1506a29ad3a13af91d824fa6f8439e7be82ee7efb149f5baa63b8a79cff830ef7769f31f4a7bee32b889fee6bba0c7713733948fe22a6de23768a111b61696d174dec5be88abfb505ce0fcaefbad063b9851beba358f123ebba8318e6f2b9aca65fff71c269d114dd7799)
(br 108
(pk 9 40 0x3b09dc6a30976b62296f00d4de3cce08cffdfdc716cd94ad94bd85196fe9a9ffe76ec8ff2bd8dd06e8dcbc1e356ee5abcab2b8cb0464f6d954f29b1e4a6d891bd3786f7d9c5b14fdf18e671b96b874d45c91e905f14cd134361d81ec56db5c1b6767b4929f72f12d1cd2d3774dfa329e34ff49f0ec335cfecd96f2f89a62fa2233f1869c53dd2537cb607749a7154ca312a9367f485cae0969d68520dd1dbe9be2e7d9182f9e0d96cf4f6da7fdb49b8ffd9298fbb8d9dfc63acd3a5f1db8e4709350d38b6ad2536b6c1fac72a48dbf9dc2ee0e8bc7ae91e0a64b6ff69bffb6c533b9757727eb67d94a75466d196c55dc5b56cbb060df6da8a4b6089efa3f9cf3ffdae71cbfec9f2dd5cdfd3454da0ea4603da57762974379dd776283f41d6f98ff2684d5d0fe5f09b9e2e89a5426a90b9e9b1f8b6c558ef3fb5319c44be2a176faf67dbba94144b2e8107aac3f0a6adf4108f26ffabd1)
(br 164
(pk 7 24 0x31f8da33e553e5f6784b78d34a2785484379cc8e12563c4b6e4799c3fa26db3ffc36bfc949bf42a078cb0b72319c44ea3382dc82ec1e2ad34e6fbe610b068126f1691cbe3f9acdbe633d6c4f5dc4232ec462899fbaff79b4dd713e01ed7485b6977e32dda2247096c89e5f5084c168f39be8de07e2812ce3f95b6d1dbfcd6cf05bb5f577109cd1e1ff5c821bd9c2b1e37e9a3)
(br 188
(br 109
(pk 8 23 0x18b6466b8cab2bbe98dd5e2274183f28f0c7bba1f5b25fb3e79f6fa7633beb68a75c6c8bcc9f407eb20bab81d3391f9ef3613181fd125f3229eca6fe5fd578cefaeb1135562a299e673f80fefc4bd9caf06f41b125f0ea5f0b8854c1fa65a834e55beddd0d97db29497b091e107a9ea302e677ae5a9ed9557b5909678b59a270d97da4979c9a714ccf29682083cc452eae3148ed9ed8f7e3afd097a29a7b48a6d496dd06a631de24b2f6225f5145a9785c530ad25761251acc8676adf5bd19475fca31b7ea0de6afe6a0ac54cf2dce166923df695f9ec3c7)
(pk 8 36 0x1eaac5234caee20a0697c360e8880f569656b82c176b36437f6fa7614fd6ca31268db2f05d5a9f71c7d176acdc174a2b893ba03dbe4aaa09a259c357d524a571eec8c7b11ab794f14cc634eea5f718be273c12cf2597c5a9d1b22e523f99c965f6789dac948fce06f6255b8e03c45b26d73a67482e7515f3d1e9927c3f02a3cf16900dd26bc5a53234ee582ba80f0d9321f86f53ee98fc3ad5f41a7fb6cd18c68f14984c6318966ba9a82588c64b9e095f18d7e291b3102c44bdf74126d2f86fe823aa992ff19321fc1960f6bb09acdad89563a9d92b4960f3d6ae31efd1d68d2f18c442c7a0b12351b2591e1fdb9b15b88a644e559bc6cbd36a65a75496c25f77e6cf6a742299afb01e7bb2b74639b215cea362a0d3a4b77f1e059781b6329a3b8e0ff4d))
(pk 8 26 0x15cdb532efdb6515d56fa6d6b82c5776b0431cf569b4d9afe29f88a51c57c2116a445a39538d75376371c10bcdb2a6c52ab0a5ed73a6ad0c66e576703a30b3e3f4da31cb536f086c799ec6ad2b9af9ce3a51163d7318d74960fd8a34e3aa3cc62522ce3cf7691f2fa26d148d8361449639e2631a705b7f01e1b5bb140b0e834ebaf36a1fcae6d71c94e987f3b01edb12f7a25ea3fb33dbcdcb608889cde0aed8f23983f53a0b250c5a84a92b12c72f632bc1eee4dab57f10d0eaee1621f8544c571941d48fcdae67e0a6ea32d9233c63d4655314bdb287b104de52f0787f0e95cdae751b38d7b451e147163edcfd154da7da578cb16db291df55fb93c4cf8dd2528dac33e15196ab413c505bcf7396f6395e6e4dc9ba8f9dd317))))))
(br 131
(pk 8 28 0x1f6dd36ee93a03c4fa91d8dbcbd53593a95371e42dd39aeaff4d37b5a47b9a4461e85c4d6e0a9d2976ec44f91632981dc70f55c778463696a5f25a8c4d82dff799fe52cd3a6aa32aec25e89cd7531485db44bffc2e74c1c01ea60cd729f885ba7e8c4aead85761e710fef81dabd2a089cda97a0da5ca0b9b3f4f2a2e50f8abdb21f8db06d2533a89a3645d77bf02e76298fb94cb348f169fbb23109ddd0fb08b6e53a72cf94c53a26bf2c44ed4c78db0fedf178f7d8497f9c7d298a60a1f729b3dd531e3938d1853f407a5396163cb573)
(br 121
(br 109
(pk 8 30 0x15ff655b20ac455e66b9e2d74e9a70ac2329c73f9e857eb9d0651d70a38b1897f4545774118e5a0b9defd8cae5a8474ef42ab6f31e7be949b3fe8b528c1a914417ec7c78e792beb8cd40a77767dbc8d3153c87c8e0b3b8e27a3d0afa2e2571e8c0e7e9a851ee1c51d39e7c70a7951a7fa431dcb256ba7e33d560ac2317a129c9eb14bf6a35d2c625ff61562eaa7f9ea7e71cf3fd9f6e8d9293be533d74fff314bc8158bbb05c7c71e3bba1deb93fd23fda4790fced378a3ffee0c1da7ee5d9a309e7735cdf97b49527ebb6b934f2f14f89d38507fba63151684fa49fa3fd8f)
(pk 8 33 0x62eddc655a75ddc598bf3134421b1cfd274bf44dfe385598ddcba7775e86c72b75c77994d097be0fc36395ec4ba28b78f0bc775093e4a479be44de632af152fc4bd93b4e44b4fb15dd5bb3674e149b032a94ffeb19c53a4e96937c627e5ed897c0bda7da5034f3a44de15e3ea8522935acce22abb3d5a844231f7c37b2ad51250fa75dd1c8eea2a38941b0a635bad4fa5f2591de46a352eeaf28d4484dc26a7c6589d4f8ffa2a5a6252d1efdb14bf09f7bb3aa4756b1f891e31c9c1620c833cf9645b5c968abf944289c3d471fcd736bb37f64bb1f6962b183f2597c4c319368e262751e1))
(pk 9 31 0x1e8c73eaeb487adb1ed8a5e9a7378f66c9b1b7681cfb8b514479dcf8ae9a691bccd64f85c943626b523edc63470597c316ab318cfb5785d1cfa36a177445aed24a23f2cce6ae64786a937505e850baab4d9ea844463737749f74eed050597d661b751f46c116db3dc76d1fc62172b91de8cefa35952299a771ce2cf5d8a95db47bc63b1e8554ca576174769055b528cee39acfd7385730aef7b4d61c5ed982ae6d5051214d9d8b12ea9ac2ed4b71752cfa0bbe8eeb77fa38dace9504d9523d2a2aca6e20cea674ff41fb9dea0f3c2845adb1dbd55d3dccd714abf88e26b2e910ba319f94e0835cedebeb994f3453da5be92decd3a3c6dcb76d1207b125315dd5a86d76ec858f19c538f6fa33ec2ea9a2a2d0e520c1c485c54d6af4421d5ed91dd823b29a6e5184a367ceb13b7aab66d1b9bcd3a41a71d4d064bcee6ab34dd1c170a1b7398c4e6f2fd5b84509a6b57414f8fa5ef47a36e9c7522e5abf84d27fba7d906ae4fe120d29abda070c747a2710c75eca1b078ea1448367523b0d1463c52587505158ac1e070592c721ba2d56e97ca60fdb29b13)))))
(br 94
(br 116
(br 164
(pk 7 20 0x3fdb214ab197c452f1960fc364bad1623f32f97b046dfc6588256d6cf30b8b15b31730cf5a2a5f239ac24e6a702413e662e301e5fc269b1e4788cc9a4940e421163f84f9b8c76538842b1e18ccac14dde0f47b651567dbc15b4be33e2c4f4cd125ecf2647f2533e91b4a8940f19e8c4a31a20ad151c7b5)
(br 188
(br 49
(pk 8 36 0x66bb54cae03d66d5e5f9e89d3a36f7e761ecdf9bc1df72463d5b568271737e1b6b71ca71af5c1614b988bc59c9f09c88c36e3110aae9b9a8d5a33e6dfa294795c1c36ec956534e8fec16bb6cceadcdc5247ab9b7cc3efb41724c9cde0a9d8f23c1c164fab58fde7ce2588a1b71be9f429b54f0581c4ee3817c55b2be78ad520e94e6773a9e564931386d466d09c5c48d97329acdc72393e4b7999c0f8422d5c4442a24f9e8fb45b1fab4aff467c3b6d29de61b44b38f5673cf0299e8b772137cdcf6339136ea08b2b05aedb3efd89a67a6e23455aac8447e98899eda0a22ecac619d440ea6d94d617058498c9f7980ee356fd73e901d15d17f5829bb49b52f27c878fe0bf389c7b4622adb8e5f99)
(br 203
(pk 8 33 0xfb772ed598844f62c8ea0f1fd5625501e47cdc07531ca759aada23788670a8f3a69bbd3cdbc67e31cd5cbd8cec66c52f435cb37cdb52208cf89e1eda80ed89aa2c1b126c81e5129a3e787fe38c69f05d45ac473556db6e3b6841d712f080b195ec3c91a1aa44340cbe583f3c03f653ec06ae0b96a74536a328a67f8f358d6163537c0f4f89fe329dc73b0d9f673596527c5afb0a33ec21771cdb5a0ac4ecaee356d3a752fb05daad3693e6b71d3709f1763991b2adefbccbe9d29d82278562a66d2ad8532940317eae0bb53787b37ec163f6794e0b568d5acda4756dc7251cd1e6d670961095accd1960f0ac646e725569a6351dccb8c0ef336e9)
(pk 8 34 0x31bd065f4c9902b1bd5699ec4e5efeab608a6e22b3caff5acde05fd34f87db3bde71ad9e0bb4e299ea3b8eed1666824436d2d8b8e6f510ab4e5f53c93c58e38889c0791febbf0bcc1e9d33d8b4b13e472b9a5cd32538fee7f31e9f65e55b9c49c767b6b08a65ff6d65df9acc61b789d44491a7c1cfdb69f7ae2586c1f88cdc63c3dc718d41ec3d5c7f11e95ea6390ab630194e52ae293798de22286c73f744c15953a3e9c8906c5272141ef2d4de262c6c178f55622e3b98a6be18e3c9f195e6554e9cf9ccf4a074a4ab3e8fd21eab92b485cd68f4eb8e23323ab08b1a66b5841ce3836ceefdb1096aa3)))
(br 175
(pk 0 0 0x0)
(br 200
(pk 9 32 0x6309cab0541e5f1e2c9f6a627954fb2bb968f731fdda151cd5fe8268cc6a59e0a130591ef5b62c94c0ab9a90719653bb4c467cbf0f0a95f045560acf09f52f993ea5f5a4795cc6cfe70624752ed6fbe8e6aeda2d0ae21a6227be8c6563cdacf238b5c6db56a74ec67c7b6ddac123d8c1ed5d5a47305161b14f2cc33a7d6d1690855f4887697f1c0af03c8f0c4c7e255c736a65462d6a1db591e2a2b9f548388476c1169adc7d70a744dae39ac71e8ba667d1bea65858232ca72a8b5ce3b4a174c6dfb09e2d5dc8c68e6d946ae994bcea225389eb328953b9e77d3eeb8847614fda8a83cea27b7cfb071523e115cff1e7d11566ed112398f8c0a6fd291e97929ab7df4b4633518becc3b27513dac5c23c88b9d417e3738ebbf9596d8c445b65cf1058fcdaad80b448b2b37)
(pk 9 25 0x7987f670a655e669e78157c1f88bb4961b59dcc97f1caa0ae7b51aa512f074dd1d109a6e37da64aae98d5f55ccf18f8cec6779bb4953253b0b5c07a6e62351a79ec2222b894c8abeb068de6e68e82dda6f23b0495e03dbf9bd82148f13ab91e33fef2d8ca360b9dd318eb4ed6b250aa08c73eb678ce8ae4497a46798a98a8da80e35cf239adf4eac4ee37d58884ab42adb7d37bb4f5cefb35b5c6b576315f04361d34d25ff664535192da6e11ac577dc3c16434c28e9d206b511253b521535d4c946258e15374e9e60ea58cf46679e696699e7f623a5e57e33cfb90a697879bf12f9c97f51815e6776a589e3d48d4cf5327b2bbb918cd4d6fa8f18d5c952f520a4dd9d12d2fe9bac703f0ac7a3aa795798cacd98557b3cd74f3e76cfa62958e7615719bf35be8aaae159792fee709e3f7fc5891b399e46ee79647a2c659a618fd9a6938b52f05d564559aed0af6cfa78b2461f85767b1a8d5be209224bcaee61b0b4d67d12d92c7c5bc1ecd0a29c0759d3d8cb34d5a6f71bc45a96067c77374f64b6d94e736d1ae644f78458f372abb90ab37255184a7b2b66584e6e9855cf0743da4648da627bad2ba8c42df897b6c67caa5754d2ac3674d462756b3b517)))))
(br 131
(pk 8 39 0x5229bab646381c562121d854dc263b857739b4ec7bb49f71c943d0a299e9c4aa095769a0b1ed93a8558f2f9ad9a0ee393f3da305e293905a7426ed4dfe8172e81c590560a6f1e533ff4bcd661b1dc729d3584dda4fb8fdcabb9459f5daac5825521ad76da8ab6fb2985ba5a68e0d1ccac4f10a076af4bd3727c770d8e53a6b09bb5c725311fe299b1f76c49563cd69d27dda4ae384c9cfa29bde30f51e5d73168c441b84e2bb05e8d3760ab48fd20b738ee2ed5b0bb98b406316151b053756b5dce4f0b5291e4e5f474d69d27dc77684c0f0a4eda4ae3b8e5c69ba74168ebb49f35b8e4a03c26441aa078daa4d64bfe6a8ca72d2571ebafd177f4ee35f3b18072bb9b5)
(br 121
(pk 9 26 0xffffb39b7187db63fa7ff5ce3b9f73c550749fed6ed25568551cbf0a4e2f47b9ed771c95a41b718592594cc7aa38cfc47e8596786d1e6f0bc3dbb0b8c4b5ce15689c7f4a9e67fc78a8b259b1b651c71956c9563f9dcbb319daa5ce3b67b8ebfc584ad23b87c76172ac5931e2c8e8f6a4793936633fd1c62249bb3da48b255989c44e416ed630e77c7b5a716fe5f9a90f2395497cac21ac1769b082e8b252ec57e82ec3c626da6879851187cfa45a4224e13afd8c962611f164b110192b8dca43c26d53513ffa168c4a25150b8542806ba79f38549e1385c7678a33929c67c4f4789c2e5fb50eca371d29865f8783947fa3cd29779e9b711c5e7a47f17ea225a314ab201fd1fc6538885a5e65d6fc5229a367b9ffc6ccbd9e6379bfc4f4d8c5c7a971ce5054a6a41065029da969518f9444a4f616c9dc1d88ff69792a911c478848a622e71077a68caad8b472d7356a0b6c1735cf71c952cc2532adae7105cc4a8a2542e14fde7a8f8c4a8f149465f37f42abfd497ec2e351b5ce25ddfc6fdf6a3e603a97ca2548c74c5ca5c6f325ff67ffdbbdf73)
(br 191
(pk 5 21 0x12888dbb59a8e9295c8ff4d7162b1354c5e6e5789d44e03088c44c0ec23d6f)
(pk 9 29 0xdf3946d09daeae48fe8f5a6d2173e91632f8c44cbd803f8b4b94442efaae2baac8e292748e3c52070af1e8b37ccf8fe5389e225f1cb493e4bfe1b11df431fd1553d5934d0a5f3fc8b486c6a73360f6228f8266d1a71e771f5231367b961b4bcbd875630a679889e0fe97f948a97f8c570b889c6ea477f948e4ce1573358c495661b27f094f17e9fc782d6695dcb1b78e3b7aa7b89492feff336842bdabc835b21df8c78f4cfb123c88da8f3d9fb99f529e24ae32999cae6d0a14dc7152bbe936a3c6265272398e53f474066b7d1b015a6e2fb48f2c80a763b95d760b506f2b35a6b8cce4b840af2b94c2ada52cf357e6937f4fa95cd3a2ca382a47d3ca76af73029c91eab23d2c583dce69d3a1b1cd7e39bd1648ed4d94fc54d48e1bb30f12af9619ec1ed5f63df67d2adb5b11d4b2c23d7d9d4fc9fcd8e49b4704d2827c61b13460d8ec95b171c9b8f39633857bd12fb5b12b201a98537d8d5b39fc3bf17199fc726e7ee61d94cba9fd083e590946ecc3d3988aa30af7fbc47f67d16db48b2978db1e5f1251bb49f74c6227c1c5649c4b6baa510da740ee32ac72c25f92c4e636f)))))
(br 82
(br 120
(br 111
(pk 9 31 0xbeaea3a789e9fbccdec36c766a5725632abe8f29aba5e996a47fd17fe61ca569b4f29fc61f29ece3d23dad188f6a961eb525e4a670f90f735d0540d9e157318b6c94ce3f92dbd8e73fa207abf5751a5efad72533b8ca3e9c7f31d3de40569ebf23d14dc930fbedcefa992ad3f0d3689e69ee60e0e634e39914bdb9532ad6ca8cf34f2fd08c6cd3992cee3566e285439b07b67e0c3b1b2c1fdab74114ee1d55db614c6b9ae68e9471e0701e7e5f7991eae54dbfa519de8872919a6a7b39063be2946fb33884afca47f18be751f0a0f9442877c569a6781ee333ddfd18eb32790f39e3fd3f48a3cd3ec73052aa376a0c0aea1e65fdc1a558ca7cc8f7a7a253c53d064b07f4414f25546e9d32878178c3da79e74d29f421140f1bdaaca3b74ba66e28582e956af443e67418ee4f6b75df97ca797d32df01e1b7d51a0ce457e328e93592f80cf43e792b8bb078a44229bd87c773381ddd4a99e84ba8325b156ee1)
(pk 7 27 0x1abcc09fa2fae3bed468303d3f4795369adc61f00fce52bdce217313bcd2377e6bd2071b6649f910a47a0c0ad44e9f92c42ae01e0bad18d064b10b4a8a2acf21e6aea36b954f6c8ee9fb09d59cf233ac701b6c761b28e78a8893da0d8aed1de8cea474bd9ac2637303bcd5a9913bd))
(br 96
(br 121
(pk 9 25 0x1f4e66af34ea0cc61cfff652f6096518eb23b678b141ab5e21f47829c181b649f188ece6d7739bf9ed33dcf4da93efa9ba39915068f0069f4f72327dbff4edfb6b9a9ae4fa5e767d6b51ab4fafbdb28d651acd664d98f73ff95b354e83de2c029f66a3dcecf5506b4fb3c952f05ff4e6213fd0f568b60373ab7e61f4a69f359bdd3b3c0bcd1ec5b35e8ad9ac471fa882f51ab5bedb10f2a91cc6a066fed8b55ae559ac72b66b9fee5a31c24179e3aae38d5ccb3183ce4f78312f9473550e7e9e33a79e2d1f442934d9e83f747d1871ce6d5e314bd066ad559bcce206d347b16f469a3c9f3d2ab8eb372ec9533cd974eadac71fcaa7a9b816b8f7b4c6126a1ccc6a63d664e513ccc6d647f1967358e94d335a3d3225a30f9dd8a0b41dbe98c27ff1532e68f09fe6cf11652e559bcc9fa27d397653727d3f094787c36b3317ce8a16de6213b8a489aa4fce84539b3532034526a3b9fe3fec9381794a66b43931fec9fea4a345738a59ae68f10693a652c29ee4ae9)
(br 95
(pk 5 11 0xeff6c240497f7e526f73bed073255d56c5c735)
(br 111
(pk 8 22 0x6c85688a2a63b87c7f4b289d82be23b6db65dbbe3b52d7b1beaf1e046c93f2ac569b5b016af41acd1d070960f9a106ae9b6d2a6df47910915bcf20d48d91e1f1dc1fad2982ddf1c8efcb4ca880b97beca2765735cfe1f51a660fe8ed8f112984af844d91c8a7fd2d9a5f3fe3c24a31bc5855a5323b31889dc7f6d95c2a88c97f157917681cc6b74e4afe3677e08a9dfd908b7f4d1ce578cad95f1477ea6ce33462ed39269c6ca666dc1a36472c5d83d8aed7187c36774656c4b98d94b11038ed0b25b494dc62bdcb147cb73366cd3f2f84ba8726694cae5f53d326311735142bce2788d8cd734ca8aa338a9e8e95c8a25eaf599d53f4784b5)
(pk 8 30 0x93b5f47f1695cd97df133ccfc7355b2367699cae6b77ede47674542475788a6fbfa03196573eb8e3f84b4cefdbd373579d8a9f4efd38afe66aa7ca32bb8e9b93e29fd7a043d1b6d11dd50a755e88b181ca31aa24ebca6fca3fa4d3bb52cf31f3e84d098c0e3bc78ae9d5f144b103807c70a968d7b6fa4f8f55d3731bcc2c12f69ed18ee1f3381cd3c71a4b112d2b3db138a98e5acbc4672d53cae134629afbbf039fc539a76698ccd8f0536714a576a9e2a12044f1d98daecd6a988ceed62b48ee077d3e87ca34ad2c53f8a4cb318d85a299cb64429a72b98db5e697b9822e60e5cc1c9f1ddb16af35a3aed4e9e9f50624eae394e641b4eb5))))
(br 121
(pk 6 15 0x3d311a2c65537e3c634ae709ed4c1947cca3460fae9f59e96113b9f7660a7df12e7d11be0c65a3cdf55157ec4b52d2a32a04f43d1eb3fa73c5)
(br 161
(pk 8 26 0x1eb6a3ca7e7b6c8eed609bcc5512ea9fee2cfab69a77f8fb6d06ed00a3dbc179be8e097d6d1469ee63d4b57065b5fecec577bbe915dcfa22ed6d91c77230314ec7d16c89edb398dbfe91e90dff7e676a14f7325bfd8a20b54dbf6e3bb5a53a6afa47114a29becb3df2a1bd8623b196ee577697f93da1ecdf7338fe9f9b4f24aed4e91d2303f45dd7bbb94786c49a9bd4854f78f1961277)
(pk 9 34 0xf7a712ce4ae9b83897fe5ec55acd7c0701a03eb8360733e775a629f371dbd38fa7128edae545f2214ffb2bfd34c034f32a3cc9ed0f52e714495ff7ec034ae7974e5dcf1e9def906d23b1fcd2f38a6929ed1e4ba69e9c4834e391be0e9669bb4452621acf3c997eed501ce9c76eea6e2fabbb9690bebfb328838973f62975da53c89dd13eed98f1fe12f7ca7458a01a4f8eddad2521f16fbc8c63ff30f9a6533dc6dda770e47a152b838bf3b8972303aa420ffb5785f5fd98365dee8bbbe2fa99a6f68cb34c39774483d9e94c8b67ddab5a74e9fa3ddb3a0386dabca61f6699ffe155f9484b502ffbb44878720ed927fbe6acd53d67eec6010fb4f3d11559e6bf77455b186d9ad914e792a16ddcf32c1f47fca615dae1cbcb7cd62db167c67e8b14d333cbc1f3ce9738ab798ab319741cbf0ab53346db25309cf334ab3b3ec766582ac6ed27b2581c452f34f987e463c94e3b0d87cee38c8358a87c7fbb9862a3d2327b56ca5e4776fbfc57f366fbb54aae36f156d56d05e1f675da15feb7ca6db6f6cda25d3d71d37738379e6fd98a897a0dc744a43ec56f20d7c96256a3b05e5547)))))
(br 120
(pk 0 0 0x0)
(br 109
(pk 0 0 0x0)
(br 90
(br 116
(pk 9 35 0x25517d944ac5c65141da6a9ee72bbef9812f30653c2a9a20b8e3fb6d82279d4be6f53d774ddcecf09794c96c3de407bb4f8472d537accbdb6c07d135f4d7db8d8267f32aa31dbeaeb4824a99e88ebf6e38ae62db1aa901f14570f297b0d16a9483c1b4d60a6ee71aa1e3b6904d18076a22b8cf4b2b9c77fe6103c61efd66a7b493404a8fc407b553d829b99dfed27976a1a6fd084d5f7d8f0df52d4cb0ba67696a4e14c0bc267f30db4a6e3b518cb7f9491e4d7d221341126c7b963fb15bea781c9629a277d816c8ea6ff184fa6a5e6f2f9dfc79a6910c58494366ad51209bfe7a8f50bb49f1b96f958850c4569535a5e13e537d95adb8e51094a15a31fcb773d3760ae8ecbe29a1efa1b1be2156c95e59c3c9fd4807dfdb034e12badb0d80dd4d56ff1906516a5b37d077731547a45159db12ab8e9bb3df4ae3b6daee350321ee30b2de5f11292709f310a19c31a31393e12eac3fed96d348f215c9aeec1a5043a5854f4bf6500d74e993e69075ddbf32053414a4c1a4d7a6136cc7194dc556837be0d3d19bedbfe372e7b2e9fe960714dfe52c569328b20a7061357cda2916757cc6ad66d951869c96673ccbec7f8adf7933eef8b)
(pk 8 27 0xd9b44b4b155a3721f6fb18e755460af474dffa4779444e5391bfa70f8f448278c0831ea895d0224d12ae273ed2cbe1640e63016c458cf28781e53daa578f27e1436ea926e33a746479b54f055ffa25394dd4ddfe13e27c578949b186c053f66accbe6f518c66f59b34bf1ed909448b2535986db51ca34794803ffc2a593740a49d1847649bbe65d029c844b2295db3c0358c22240a9f28c67a22d1f1465d8f5714d1ca336afc63077a3197495aa520a4f8b0c47188a04fb5372de2d97a66f1bd2d3f36d1b35d41651b504e57d9c21e2fa55739bcba6a4d57fd56c97c96c2a36999))
(br 116
(br 103
(br 64
(pk 8 27 0x766d94e417dd191e791cd327ccf571bd9d8ced6ad15f5dbf88bc519fcccf4bbe3ab1d30f656462db57339cbcf7757b1f6c50d923996bb0f25ff568ca6779f386fc8c67b20b155ad72f62f7700e905cce2095c89f59eda3ac59aeacf118307b0f10147d1d2576ca48c58e29fc1eeb648dad840f6d6cf162276719c3d92b5d32c203c76adf5884aafbed90c4a76fedf568bbc9063a68b2a2bfb6817fbbe6ff38ea7656e97744d3fc8b64550f1b43db3dc6c529c762f73719e463afd691b489ffb21103c31990ffae679538d1cee56bed0659)
(pk 9 25 0x2687983c25348c140c0bed1647f4784e832986ddd7fa387aaff5bec231cde55b4162d1edb18ab62afb57d911c36364c7683daf702f7df4da16f791806ba7264ffb2a275e59cb3d18fdd14d7b62d1e2e0b8a91f3d75fe05c1b34bd863be5301368a89a13eca41e7834eea7b8d82b169401ff73b0a0c44c226bc8b27547b38224d18e6faeb8d0f02685b3944a911816078290f74ed90da658a7720c153ac19e8638b8ee1659dcb2fdddc2ff73d90f298286c1ce5b67490641aac00eab03a2548782aba2e154185d7e0385d4c36153a79e7fb3b48757e99dc310395883d3136d1050d9346d338aebacf2a6a1ed203ccdff1047f6285d4fee8771d7fe64670e4671fcb3edf30680f16506873e2338a87b7d59aeb433aee28f4ba1b2b1156ee94e8a1cf6bcb519c79392ac360ad23d12333b3d883c2cd63cb396592231d30a1bd937d0f62c0241a3bf68a7cf68f03e9a1511e2a67b5031dcdf672bfe2ae8298b1b63f64e7b8337c2e6fe7ff815b26fe2c63945a8cef40f8fc0723c5db267b53d7382ecffa679dc67ef889b59e46351af442e7aad677999f1ed900d3efaf22b5f62e672c8f2216c8449a8f73e9d5))
(br 111
(pk 8 35 0xaceb95135d624997da95c178f7f8eefa1cb3b3c7f0bb235fb4d23d33b26cf6848ce5a93e67238feeb14dcbf24dcb7d67838bba5ce2afc4169fbf1fcbe1767c8da4e5c7b550ba80e33f746c758ecbd016276455b7f97e27b9cd36da8d5de2bb8eecf1886cea2b061117d5647c8c8f5fb4d73af61455a4997b112fb5134a99da6a6436471fdf5ce6b3a59fe61a99e465719fcc2ecf6c8fe1b78b9da6b481dbc6fc58d363d464cf755a3fb3de6311e6bf8b0386e9e4782a06a37890f2f8ea62ae89a623fa65a4dfcf6a3ad3c6fd35b2a63eb4c78a7c2676797b2fc72751fdcef15686ca7c623c36de072efd8cd09b85e26261e32b8a82abec31e027f86dd62d244351b390385)
(br 113
(pk 7 20 0x4d22a7a6ef113b0c794c48cdb220b8de9a15dbb2d257152b22c90f2f6f32fa9e7d93403f0988d927f8c8e135e97b5a753cdeea3b4ae45a469c118fee883750724669b1e9338e1363cf49f1886ca6f379)
(br 60
(pk 8 26 0x672b8aa0cc25d032fbc4b1c5d9ec59320378a84de43c079385d5133b34e4f54565fc9aeb10db4b3cbe3fb573d90f78b05e44c87701aeb9ec87bac47f7f97de203c363b2645da59ed6b41dd06338d80f308b8da559e6101ef235af636a461b7090bd35d14d7c6ff16a1f8298d41d75fed3435532680f2cb454f24c44878af3255ea17d8f1b764151dda4da8f2654c993c8bb5a302687e03fffec6a59)
(pk 9 28 0x1aa7980f7926e532b89ca2bf74e5ed1d16407b34360b8eede6cb06ba4789ca7772b5449a03a3c4e5776abf80f2f68e8e7fc2747af867298c4940ee3b489e8e8ee36154f00caecf56b15da2c9be6d33ec52106e9a62c4e9a3c7f1d82e07b3cd7f330ab8424d79063866407132ae6b6bb15b2b1fb0f162cff34780f33c199e0bab8e55a4aad9b68c31d205cc6ee36d590fe8f07e03ec1e5f19c9a833ab3c4be61b6905455d15747215799b54d97f6905985266714dbdb6c5b3c44360e616999a205620710a8a6e7bf6b2a311e8836d6134fed20bcbe78e7a64ee479b46d4a498ecbe478b84eae74c4433989bd451123e14c82e07944ab0ba8c4f1d89a03f4ff8362c85dbee5a3d1d6117ccee58e51d6153153ab342b524617037aa8f2f831d56f13ff8b2475e496a7ec8767fcc97b17e3c279dcc2727aa782e44175f8a30ba460b81b3c416aa798872558c54f2a0b96431ad11ec20367b553dda176c4f5b433891d6951b60d4f67b57390f24db1114c838174c8abd32bb3da945b5cfbe36bc807975bff61749ca69bb7c079ea9fa684e47aef186f53e3d375dcbf56974596f8ee673dd91a7)))))
(pk 9 33 0x3eeab4ec81e536c4366a8e97caa077182f25a8c3d5f6a81b0a07807fd02f191fdd00fd89749f93e246a8e518a71d6f1e9e494daafe53479ab181f161eecccb08c594cab4ca9ebe564f27703e0d8b3ef688a5fa8d3f29807fd8e4234f08bab0da64f3b2788929ef40a0e78b508b7cd5c65643e7963088fa0b8db162215abceac1b21a2ed02c79565f81cf4d43f17fba6f28ae9e68ec3ee0aba320d07e12f4c5406e56f955e25d37c782d84d48e63568bf3212c3fee455c03c164b37b097e226a0fc8e4e0b87fd92641c831b47849adc718e7a5ec1b5f06da9eec62775072bd1b1045472bb44ee3a0c771510fbbd94fc3d2ece795a694cd927f1690fbcc0b6ca3a4b67ec47b450d854ac40587e17318a92e881e139ef18f70bd46573dce45629f91088389f86e8cbd81c4eea14be6f03ebf05694fd370391d85b1789beea531398e3c75120493))))))))
(br 121
(br 117
(br 155
(br 169
(pk 7 26 0x18de909c4a6226a6f4fd8b4ba1b0867ee0858d8b72a5cd361718cd924f7662eab137c231fc968d19582adbcc636171867234bdf5601b78c7ae72954c7e64bca76992f2a87497b538cacc179a466a222b66becb4cf616b94c57ee0b40cc6cf26c4ca7ad8639d18cde6a33f9e1335fdc47533bd169)
(br 214
(pk 6 19 0xfac52eb4998b98dae691b8df8b46a6d3a696bb7e8b05e6729dc6f843455b2eb7f3199b05e66a27a6d1a9d1df3d0603)
(pk 9 33 0x62857ee7fa6477ffe4ef722d3a1ec650ee0c3b979540cf72794ec125eac46780c5cb4118560331a7e74c62e5379571427618d56c8262856159690d0f63b18ff8fe9f9bdeebbab655a9a1540d8297a358b8784ecf6098d06e547d905c8327c37987dff8cb0741196520ab61140c9fb57b966a476098e6c3093c9ec0608c4e9ffdbcd8aa2f18c662238b44f13f384f8301d2b4c9d886fbb32f3a6e5045fd353780cc1a538237f8c482aa3e0b3631994e2d1725a8a55219d3eb4bd3a416156cd5063709d18d823e5556c820b9fec606535dcc9e521b78862e37d9350661fc067de5c5468270b90467ffb26ca1fefae29c6a56bb85c1d1648e9d2ab941f2da23955b20b3d0cc6a3a42721e43a213a7e6a9b61034b86e9d0670c17a2c60d49606628f95a89bd3f2af184fa47d51018bf2911ee7f0cca2ffc9117883aeb62b09540651b70dd326a33ccd447f73a187b1d94da6a38b82dd16630d8c2a9657d33f8d2f1727003f797ba6190ff3a18cda3450d8e630c92db2b17940b73e60edd3185e98a6dc63e511895bcfc106fafbe3dcc70c657fb95acbed8791d459e77)))
(br 131
(pk 9 27 0x2cf24c9c2278b29fa8bf4777389b05eb3274fd77769a48aa3610c9b2569d1be426b15795ae9d15a3a16f9c4f519daf28666324878dc4692715a1a8910ef04be0b93a6915b7f629a6e20fdae108bfd03f1d9596bf287606c11102fa48fcea2693b91da3177b30e5cfa24370afac5f1ccff1bbcc3ea22788749dd6b71c3bc301fc3ed11eec212b219385b10a7ebb610c8cce327790afa76a4d86eeb147a5a8ed8286a4437d1c4212b2a8b607e86a49cff4342b3f9d58a7972e29b984bb419eb00c562a8fb1473d725e882b274d9cffc20fd59a6d588b67615f181272e3e792771dd8434a6fb4eaedae1f24e5c44321b97274c5bc1831bf0c5f2d6d8cdae3bb79772866d96b96e27fa031705c0627f584f6fb2704552db8c03e73ed19d62daeec9d2833ade4a33b831edc892e7736e5605138ac7a44c392337993f27b943b96c4d475bf360ce5d6ed477f92037117d0c6e138913)
(br 163
(br 99
(pk 7 19 0x116d23108b4b7c3f9affd4e5108e91ed0618dd84ef20b9be5bcf35e4f686eeb2989c5ddd46a6dae79e9cd276ef8f8283a4d33b806221b88a565176aec2e9769863ad93b3e6b2a8b6274b80ca3eea49fa6cde0ba386eb3116314a74e67594a7e964e8dceb472ab095)
(br 120
(pk 7 22 0x886f904f6dd364e0a19b084ecf0fd7735d2ca697c905cb627e6654d73e9fd362d9cc07b207cce6e96fd60fb7d9e276323af10ac6efcd643ddd164dfd2db118f25d60339974e253612a91464d17927e7699b0d1866c237)
(pk 9 30 0xc2e29cacc93791c5af2e7728a7ff3dd8279bb0acfb33cf33cb6228cf633d72aec961e7d33364bacde38a3873f778a6c14969d7d33e8bafbf33e7e318dcf7c2542adf217d18b15826b5db5d3f0fbad0d440349fb199a8c5d95774a65589d0d1d1580d8a4b4d87d44f3ee1b9fc73ed18d3f138e233f7a28561f8661749c638e32e2c80c32b320d3df0859ed1bc8a42a2398abb4719759a3a743733f16eb564069c9ca6ed469bc65975be0a9d1c725d6a2421ba7e63223dc10fbe4b16e2ed7586ea24db1a4c0e6eb133710f6d8acd1d3a6c2ed24c323162c5d45ae8638dd88a7e1b80b64ee22ebb439775aa80ac6f772a9305363081803158cc46372ab1115ae6b2b1fe4e13cd9ad82e587b76a926235520992d3299fe6bc39f8a5bc376d936c1a214c064e9d0dc038644737bbbaf21369d53fe793994e598ddb6861f62b1923291965504a2568655608f7972e4a4826fbb1824dffac7fb359fee601905b619fbaef3c296682ff8c3db135b043ea2711111566cdff97436d84ef31a29954976986e547dff10439fdbb0fa18b3fa0629cf6ca1fdbf09cc6c1531547042a452065b830426b0bbfdf53b8a792ee188aa325e9)))
(br 167
(pk 9 25 0x639f9e85cd6ee92ce6e734c371c7f66b259eb8ede714bd46352efbe13a9db13c3268b539950ff633f9585496630a90be8eea9a55ed938a37492f319b663e9d535428351be957b64f5f7da1ad11551b256e9eb04d6bb6cbece2260dcdfa26f38b642e97aecfb52a313e181773475f57536ff33769778b0dee6142a961cc21db25a0dc69797e49b25610f75a51a0cce6e37fbb415063197a69cbe9762cc646cfe893f0acbe8c5d94c1c327e2ad43c8b6d2e252e3175aa18ac9c64b4d10af2adf44eed432fb8c4f1885c563baec4bd9389e44fdcdb3986eaa0d45b97b6cdb95535a35364bd4a758bdf51842f260a231ea58d688ff3501a5c372951170fc978a77c06791dcb36d98c5918ed5e7a9b4fe88a67474eec372a0cfd158ed96fe031ddfe278e3a3be1b8e3e9867766ba1166317fef8b67946a6c774982b821754d7d38b9c4f2b084d61827105b7f4773c8a9450d8347)
(pk 8 30 0x1e62a22d737827462b739e47708a42a37124dbf9485428ccc65d9dcd631beac0f15d6c5b253742b84c2e61de7e4bdaf467d338300fbf0fa45033f8c59dc3f773cc3e9f8c42e52967bbebbf71c56279ac63030f8c689469f8c666b72fb0898bb330cc4d8ac27100d8b5f0ad1a377c6361628557c117158592171307ccc00e5fdeec20d196809fba8c7f4992b719b7c32a8d300cc6730919b260df62d1562eefd1c054c5b2c6172a94a0cd9eeadd86c24b4ea5e74c5b72dc63728acd3f27e43b36115667ee6f8dca3c3cc92d9e4977881954d65df6c71476a18cd91b8644733519bd849b09fb9361351a4c835d80dc4aa17d1daa361b8fb431b6462b1bbf25e342f2fb8e1580d423ba8a3c318c6e2d866a4aa73f2b8c86d40ebc938c521ff)))))
(br 131
(br 116
(br 98
(pk 8 29 0x184733b56b5d3bb3be6ccddc73fe1ceb2b1ffd65295a51d379b24fb18c64ff3a0d5b1768de6a27d876fa2d48d66df20cac949f0ec5fad46b119bdced21f8eb17860b9a7fda8c63d1b1f78da41d56bcddfb5d06d34169b9d3016570fd64f8c7ce4c461ee8cd2d4a30c9a1a9688221074fb1d73b5c4c3b45789894160fdb21320f1f85dda78a2c2696955f413d24ff58a5a8d58789b6e8a4ed6afb85e42b2af7d27dda61ef26a9ba3ce10d9cc3cb57f87f6e7588b8ebb473ff50a742683189d686213d09a85dac6b74166aa377)
(br 94
(pk 8 27 0x26e73a3b5dfe3b691d5fd1af0d0e9f0579bfed1bfefa50eeff22a2b190cfaed1322c63cd51487220fc0c4f2902631f191cde533d13b8e522bc7f11794e95494d60325bcd5ae38b49ea31fc8b6d9596b8ac545289da771fcac0dd18d5adfb7c8b27caa9bc389bc38842e0e8b286df218190e7453d194c883bb7f87897fc27c44ee7fc39541d510b95af3a455075a587b7d0dfea5a856d202de53ae39fe7707edf0af296cc3a6e3b7d71b35823648c7564323370744f8b8440c2bc1fb344e6f0893fc60af7926ffee72976954a7a68862617598b20fca496534e82955370de1)
(br 109
(pk 0 0 0x0)
(br 86
(pk 9 30 0x86225f76a8a23a512bc821860fcbe6d8af56cefcac6febf90e12c327aac5c72986c56afe91d10845c0ae0c89853e6326e2e6f031278b8ac5c6e38cfb6c8b26e563fa1c6561eba06250b80e1937a2e3b6c94ded731116431774c03411a74362b161e6fde6e3df1bf251dd868c4a1122cad46df48c2ffed476913b13e4a9b917f46a31f8894cb565389ec3daa8d2f25669dc36057a7d421b29972cd4bc4416f2fba402f862eeadff95b0c2bc94ee79218eeff836af16091d0f1fe2101b9c2f3771bb417df113c8b3b225059a8756d5e2afef23bb4d112708b77e3f94ead3b9549f1d84f07e0615cdcd977e4f955ac541e7f8b843c19bf22bba467f8b90416c3d1822774dc2e3b26e411af4d16547487738d8fe9ae15e0377e1d34a2e2534a9d035df96ad5a4588b5cac16c3c1843a69a4ede4633cbe863b787644369d350af5189af360b5f7c05dd36941cdd823bc3eb06a8b2abec062b10c3a190e9f78b62d91d90ed9637d738d45c2689e55ead8308b7c1763438c4d95f7389fa685)
(pk 8 24 0x1c720f28ce3d387a19878375b06f4c71aeab26aa297c1b51587dba2ee1e2156c1d295dddf80d4686d40bd07e278ec86dda445d088ef87939abf08e33bab5ae5551a1a1ce31360f046a2ea8af12b7b2771388b371e42c5ab4d127cd4ee5507406e771c363b7d15944f2a756ca50614b649ac2ed514ee9171c034a6fa504f52f5dc4f8fc0eea32c5ab9c76fac23531c4e39ff218dcbe8365b418ee14220da9df)))))
(br 109
(pk 9 28 0x1b2148e350af4a3b18ec22e2b22c15a4770a4291fe9c79ae7b71af7ebb92e3b0af05ee351a1d848f067d1388e9472bbd09aa0da3fd8fa13d57ab64bf8c70af1dcf25d37f2cbd895a9160d941eb0cb177ac0d968ac8b473acec2a8d853e85b35e2e777f9225c843681af166b9c56db6b82837aabb8ee8377e06ced497de8dfc913dcecd167d42976cb0bc6181705ca0db8ad9af17382f0ed50ab6e3943aee6a17863ce91e4497c83efd92437ae2354a52eac6a9fcdb6436d51a93957a855fcdeeea5d6e8c706dea0cbe2514b5682fb37852df0bc46f0b6699a7ae2e74b05577fcb0af2ef58c720d514f25f388485a1677ed40ec5d54c65f2d58ca8e355277f5b05aaa5f13df6294a87389ac188e11bb07e21df7e5605389ab4b7d0e7978bec56eb45872c6fac0b833afbf188c7614bce39a0e2698baed9adb23b5d54551592f41b08c5fe71fad72d357a38bacd4ab0c830af43e7331aa66063f5f2c1b5eddf9a8ee15c19fc335d318d506895bd84c99b1b2c90586faddfcb816246b0ce2031aa872f31bd21e5f19)
(br 105
(br 123
(pk 8 24 0x76fa131c68701aec276e762ea37893e6a5b98b0ed3426bb68231ce9ab69d4bbe7d27b0412ba76637d55462836ed36193a0b8b4d8c3c9afe094ed54d30bab62ad193eefd0d5a436aa44efd831dc299d09f9a5605b0e2bb769aafef17d56b14a5e4ff3967af4c5c505df8ac3575a2ec5de5463245de21f50b4160899aa6e2ec19921bfa72e18bab73a69bb4d27dcac9356303f2ea845382afed349c868326e2eefc3615893ef1e305de4792b290ca962d5e9bb26601fefb413fd4877dfbccccd43b792768d067d31c5924ca32e031dc265b)
(br 165
(pk 8 30 0x21ec90fc1663093ffb44e4b5dc332101fbd4f89f9d06c07ef7255915bbfe2862b271884cd2896f313b7e27c27edc3fb30504bbe264fab74d38c1b0fda4646dc96ea44f87fc6bb8284fd309c949f3244c69cbb1ad4f7e7183f50abfa74244eed5986c7709a4c3309e1fc182de325794b246c93098269f13cb8e5ad7f92d443eefdae4a458ca9d9b9bec92cdbe53c67fcdc978318352e3e0acd58c9c619ef9c7926b3fe7fc19da196b25c9c597ab315bfa59661943c2d9dc77f3a1b031370dacca63bcb8e5a0b7c28e30bcdf9b83be37a719393e3bdb86b1f5b89ec83671cccc62705acd6e27724331b21e2732441c3c4be2694585a9f02f21e2c80cf4678c2b830cddfa7eed1961241a2cb4121e5d1379)
(pk 8 25 0x1c6736e0e74d21c9b9d9c63f6ef30aeec50f1ff869c7bca43083672e6ca1ce819824f094ed4822bb92c3e53297b06114eb623f998a450cdcccb63ba8c0e4ab6e4e337920d3a0f9e49c4a2e4f84da483331dd478785a4b82ce86c4d24c27e2c9325c64d20c2ccc5903926a90a1993c830fd376909be49db1456f313c066f4b350e9d2d3a66b1cabca7a31e8e999c33c4d64b131dc1d8b4cd06d23bbc86fe49d89ea33bf794181f958ee6f69164253b6612d82d21f8ee564535e20ea74432e112cd0c4577e87518ded2f2459093c8b61369499e21a43f7fd9cb94a1e394cc965383a215098c87a5d3a6f272187687df37ead1dc4f03f0ba1a582bc76f260dd84e79d21dcace30d9e548f50d373ce482e27ff148a74b476f444bc319)))
(br 104
(br 164
(pk 7 25 0xa6fa4fb4ce90fd12a7db2b0f6db498a267dd507e6f51b8c47efc24d4827d352d5d14fa32695da8d451092db90e4f96c6f4b10680bfbf9d1365bf15ba83c9bc7eb7496e327187e9a64ae351b052f71cd6d7159bcd5a45b3ea7d0e4f13e2d5c33544f5d84f9d4392cdfe22dd109d34e532dd6a25850c9e91)
(br 200
(pk 8 22 0x598946fe8411395a6e43872ed48152c7a442671063d9b9d463b3161b94a4b3226c855fbe9a181b5989f67150e4b1151856aefca42678a8c968790667df67192fd5981327958fe10a6f0e51b780b1a73b08b3dd1107b26f092a9489e9b9c5caa343367188bbf0d8b85f194a290537f4c2230c55e73ed18be719bd84e3b28e28a3a9b73ea18c8c22e4a1b3ab1584754209385670a88449e19a0a5a3a23946184ff465b710e6da8d5bcd950be8c8d506a43f05c4b525b)
(pk 9 28 0xd9099168e23969fec505328fea3a4270bd696ac710d98c7f4592bc3f05c4cff4af16b8e25f1fc2416eca2a13fccaa7e9f4a5a68c6c91cee6e0f4adf1c253f4eadaed2126f3593cd98726e2084113d5b212b1ca2ea315f38882a93fe87fdb693788a1d374f857c711ca76a2382b292550c8c8e19f74d963090ca6cc1a9dfad94534415fd4bc944fc7e258704f2be3b9ce3910adac1a189b84df630d17a41c7541f0db655692918d3ec3c4ec3a32182ec22b359a6834327949aa760de91fc16124a0cf93c4c27d7c958fe813865541a578844fbd50794b6dab9c3185abff486b56553ea571c24441308bd0592cfb371eb8f364e15b87e92b149e522a9d594bc496d9f047c63eaab15c6459aabe9f84dceb34742447bf21ab55b189553ab3696a9bdfee743889485c953e13b5208411d5b0c30cc5ddf8c33a0b2516493b7433a24b0a7466c4aa40b0b9d59558abb1594ddfa7ee307f6641b78a448efe1b5471f)))
(pk 9 36 0x9f8737144061f7193679ad5da1c1cec9d8ac4487dbbc58a3c9442fbebb6b829995bca15b64ee2609a84f2e30b976ee0d3ad7db5f7c7f35a8479208765a0d335b5f7c4c84798716c56ff05c910d1c878b603158ee220a9413ef66f6615ceb488b2efb5371947f51b727c8b11c730d3f15b490f628b20af109130596e71cde749bafe0f25fed0f8b4d64345a6c5044cf1e515bfdc64dd3ed2663b49f22c063b92b5c4cb6116d63f8b43dbd34dd5ad2ff1585a94c9ee4172da768a2fb8ecfe9f5489b0a2eccc4c0b664716cba87830fe87694eb088e66d4a27289b247743690590f3ece90e45365f2901f747abb22d8aff438ee0a2d8882656eebc41bf7792268992b35dd4d8b6391161e6fb2587b349f1705e1de9b05fe66b34ea6ed253b64d847cd3ab254dc449b31edc2287a0d660a52d94ebfc9c66a6ec9117f4eaddd2185fc447e71bde290f1dccd37f4219958b65b9131fe91304e0c4f92a0e74b70e51df4eac87bfde22141b653a4e116a4ed9ab21f6894523ef9bfdab2e88ec1a239ab3d5b641771b4cd5f0e09b8c9cdb2243cfa3a68f37b72de6c9dc53bb667dff219e5a8b6832fa4c15bd19)))))
(br 173
(br 160
(pk 9 31 0xdcd52bb44f3886592c3d8b1957729cf29dc7074d645a342acfa52d69ad0ffb656bc7e834eb7e9721ec69a521a6a569680c27ee7319e210fe0619edaa6b50ba5ee39ec39ee19cbfec21eefe61f5d9ee7f29cd613c5610030fd8ed64a7fb14e3719f1091b0e43c1809d6333acb76a374e86792438a8fec60998bb7cd5ba059f1b98ccca6499bf76b2587c4337106e565060e84cc63378b34e231e2c49931a3c4b44e0bc97f3ab682b4e49b165331fb80d6895f506bb9acc5d6ca576707837012b33a6981bb1fd993e243884baeeb4d19f51462db9333cd0e274196e7a3831edc9ccb91f67d8dc076e51c69bd6e590d014bc82f7196db074858b6a9a842622d3e8ee6a6908eb21fb62c033a6a5dcc5562508f60b8c65e6b1deb45b9afec9ed48558fdb28cd230cdf64256a958e7d9dd541691d66309e9a6ac58a58bdd358ee97916dbd73e91c04179cc32228cdb6bb80c11b147ce32380c06ec474e8ca75dd8e72f6137e3dc5987dc4e1cb1808b923bdc5bf65da74b23b806a42cf8b5763f0e0178cb21f70134c45169acd48e191dd6e34d4a74598d3b)
(br 164
(br 169
(pk 8 25 0x1b92e4b0110582278cafb3d11c6f5ae36d83a316b8214bc0d62d6e5946291b05aedb6b251cd34cecf18735052384fa28dcbe515cdee1621193daa68249799b16975b829ad13c5a66a947dc62c13f9e671908ede25f4db54e609fb829c9e66593a4bd0d32944e6b762d2ed64d31889ec10e86a427b230ed8b194d582f30918b18a28df72398f6f3c4ea3b55d6f753847f12b58b6a805ae787b195822786b9e7f1967db9b6c23d10e865989e2a653b5eb66a9169)
(pk 9 31 0x166370cadcc6c559fd074830d2f3987d4bcb9fb055fd506ea625dee735f3f99ed51a4231fb3c852f8702290e0b0a5e08c653ab62c7f1e6961ca68e43d71160c51620b8d0e2b3e6b1507bdd7c7c18fb4f5c6024356e432718849090f3de6871fc8b35ad17ca7a46a9ac8e13259cc876ef70ca6d5abea705ab6ab3febccf727018653b49a849c347a29b2be88b470fc21ea69ad2f358bea83c8b5f67ffb0f1f60c7d1986efb1fd0e42c3f3ca6cd6b8388d1af362cbc37ff0f99e8b29c9794fa439e78961d4d27887aa43f746b15a6b61064f978d6d76c1fc3f18c31a50983a53864389e1305f709ea711627ea8957418c3a0f1284c7ced6122dfe3f9ad6afb6e88ec6ba5ec16a90bfca23e7ba9cf78720c9437f112a9b0f004841ba7441538cb7b9d8f70ea1c86aa694ee37fb0f0dc8b27877a4299ded91))
(br 188
(br 97
(pk 7 20 0x1075bd7562d644231e9a3416ab93ac9ceb87064669bf73b00d4cfa044f2f9286b3ee1b8f5a93c33d05a6bacd658c4a82bea619cb85bce29c27a5f443e06879b92f5dc4f6080d0edb5da91d580bead5abb9bf2e5adc709)
(pk 9 26 0x3e89cec62c4e76028ded75b09ac94c63b9c57b9aa1996cbb6e422c68faf74d05df5294e69afa22adcdf94e97928dc13fb94e633f8f76c3fe833736e1c788821b94f3722c23b18412750788fee75ab7372e58c1459f7b882d54a9b4bddbce48daaf7cf11e1c31f5aac5da25470971ca7534e7733df6c1f250459bbdddaee483f57c530ff9ed4978b45388b37a22992f20a8aa26a8d6da1f49b28327b0b9bf1fc3d97253b3cd6458498cd486b6c96b40b4f59b2329c3e2c56e3f9f5298bce8e45828ad0ce6c24d4e68e35c3ca2c6a5e0cecfdcfa43542653dd7c97ea87bfd86f2f0aeb1ab9cff9e22cf72d4bc372983a9d4687b29c04fb475bb6e494b933cfe2fb52b6cdc50cf9ca30f3725ce6c58e405373510582c3df6c554d26e8b43b5911dd584b9f099fa49e2e52f04f477b9726a23cbcadc1835b884e6bb1d64783010865e5f25ed4022e5ce78b280cd66aad2f907d62101ed1d6478301e733c83319d95b2f0f64eec808dc9794dc65c9a87bd507f22dae920cd61632fdb043f6020cc1d5dcdf8ca69add037b48b46aececfb53690f7f47dfd4bcbe05eeb39b097d1c97b5692b5ac50c69efb8da9))
(br 200
(br 116
(pk 9 26 0xa6eb4becc4f0d8be6329944a967aad4eb3b084769d29bcdaa44772d4e5d6e7b4e98c1da260d1b91a98ecc444fa297b5d0f8fccf399b814d8e889e0205b55f1c86d1cb3c206ca89166cfa2210d88ae36c425cf6311504638516bcf69652730d53727b3df6e708482db969acd1a937e317beb26faa350b3c644222ac3a68261cf6746a71a9271a8a888b8d454c413d984858548a28914a6c6735d38e473bf2e5ab1f85436c5c3d82c21c1bda35a28d66e027a5345d14d8dc75144f0139848459c6457560f63f5150ed4a4eb29a4ea5a468782c4f32fae89d454dc06768473d9aa58a462799e6344965214d5252e58444261b7689cad35f1bba8705d2d8aad91ce7b23d365ab661a89166f9e458579ca6151b1a9412193cfa445f56f7e4dd44574d057a584ff30893b35da67a18928b7e71849bf5209e1609cedc2276928ad43a0dcf62a0c7a445f02114b6ad344ecd1d967aa350b89cdf94da6b07aceba134d516dcb0f60b0a5e3111f36c9cca43f)
(br 215
(br 122
(pk 4 12 0x54f585b2439c9ad776782e1788494e683)
(br 120
(pk 7 18 0x12e71182fb89cc62ca8efa4d962459152371e784f15170abdccf8d4ec13fe91a211764b7a13ee29ce73b1467cd72efab728f18ec7c1f189adb6c16283f374bdee212098acd0043f73cbc19361771)
(pk 9 24 0x22d9a74390e428e71a4df8dce222912eeea8e6171bfb7cf38c9c39470e4569eaf9372229279cdf6ddb2358d60aee3ed1a122345c725568d7c44b3a5254f4c3d7db7228f8d4b728ea8523bb57716416b34b0d3f5843d13913fb9b29ba341fe28458b428489cd55a979ac42471567928e7de6e54248b292389c76a13dd375f0291337141d29e896e1785215f4efc5204e48e67fb8242c67d15b85e011f09f8ae6bb8253ae239f1cd9ee27398eddd71a6c24c69d23e1004c6d8b55b25d612284937f46ad66714e82f13bb9759ef8b066c91c7110db8466ef71c55ff09e9b19a9856e126a43c4e0b38a75420b369ba1840cd88427cddee14c0b09cdd69d0a7ba6e547a9d6a051ae3f4b1d582a46e7509443f75ab46e411c183ee204626e555afac6e87ccd27917453a20d983e48ecc566b764212932853ab1a4510d06be56fdc02c6436a63fc10850d31f9fc567ce7a0f7190c89cf5a97882fa1fcef14a2183c96fb7383ac6e967dc888094944a9c55ac51797)))
(pk 9 28 0x4dec71d8843fa2c45e9aa1008a8ba74450af998fcc4293696117126c60f021b1fecd55a87208142c2b1a0b6893c9b9e8edb271196e729abb354e87cc1aeb0d849cc5f27768b397222789a39b1ca21192ce232a34ba0be3058e44292c67c5888a3fa342d2783a53d1104e259dd82d061f1535623944eb9b8f06c8c3fb1e8cdcd581d9078f4416fc534e4b3973ec35647396ca3722089e2c52fedb0a8976803fc7f44ba7297272882eee4e53d90ed67ccb31f07cb1e8fd39ce338d2e548b6c89e0a32d8e120bdda45259cc3561f79b8b047187c58d8ea3776e4d88663477387ac737b70d92ea61049c633b25c8976725dfb9a82c14472fa3444c6b725bc5ce356ed2e89ecca2c7e55b66744712057b8a697c266323a6c26ce81c261190769b98ce6d50422791422d1352f89c2444c73615dd028cd27882e7d5354ec37b9b271ad079ef84352b2f12fa5e1786488d502c72e13d3a32dce0bcdc3253aece43b298764567c64dce62721a6aa2974bdef1a2f8644bf73998d7420a6e4dc9e2622c2e5d1fdce9b92f8fd1f14fb61431884aee830156b3d2e6b3ee4746a9)))
(pk 9 26 0x117f4a72ca56937f7278664e239fcc6169042d7598c4e1076d41ecd40d63f2e47fd50f76a8848b76fd0f6adb8e6b9bc5468d9592c5d4d2f8d58b49e632d589de6c3c41e7516aab47f4a17b47871cd376a988c5fa44d4021325e6ef7738fbc558e539ab5dbb4718700b639b18fddd6276a8634a02ed75ce817850cadc2edb899ee1359975449b633328bdc7568e02d4458b4c1474c4653519baf83347515dbed07802b6569e3f1eea745aa519baf988457d16aeeb709251d5e1157cdc477bbd3241692a3cbec88dd3d75849abbf3308e8b169ec38424a022d730c5229acbea8fbee6a538051fb4d5199a8ca9ba84b2929e98937ce4f04573808b5827dc24f09e7f13c68c2336302feb71dda2789754619bf712e17c6867a09440b9c8c308b73bb576f376ac4e22bb91d8b0bc33ddaa9691ac20a896becb96a84341e730261d0435ac1224df695a7f5dc132d7d9b28b3546c58ff6a337fa7d521116a1c622119882736a298d7a0ed97701473b)))))
(br 103
(br 215
(br 122
(pk 6 15 0x1d64d9527ceb21298e6deed0dee69b156a7d14d2d98c5b50a13efffa05cf020fc19be7d1f9b9fe1f398a82cb8a62e1422aebfd9ea297d0679774e6d92b2e303)
(br 98
(br 120
(pk 8 22 0x10d1677288b9bfca7950b3d96fb297cf5b20eef9e484228b8ddca771505de46e58a0eb7b08a8dd28d589be721cd0af119e2c3c8747611237be7e587a47a2b937dcb0abde7be3bd14b877ee9bf43a082af5dac2c556e0c0dd7d4508aa2b0416f424e57d06fbfb27d970a72c449c0537b3bb6523045cfdf39489cf8a15eeb489c8f3605cdfd06894516c5691170c4e83c90f3a4410bb413412234187bee71f)
(pk 9 23 0x21c4f96a7cc42beb8ca9ac8e72c5c0b94a3a2d5ac50eeb92889c7ac156f2c8b78beb142fca0ef5a3e13ead7b8c4578f493ac56f0ee290b0c4f9eef3ae436c90d743762a1cf23ceabcc976a8fe5287568b5cef72a23fd583beca6d679e6abadefd624d8ee870a3ce4c1841ece7b7c3ead1dbe9c651faa467a52d88b54facf170ef48953ffe077d94e8b68e0b05284ec25470f6ad0f83e87864317eb10f7fe92e9f4db541dc566188266afa3befb90e7dff0fa6c0bd1c7e43df777d3129121cf76c6cb0c7756c6ce7a57d3ae884d0f7063db73653e3733f499e514f959b9b3da14f281467b797daebae6678dce5db1d7e2e3616d85815acf11f1e71433fad751c1ec1f2d758c185db33c55fc2c05e78eee68b166ab045cf6f614740a73ee052ad8a1f7a7bae467d11567a45694e8f714553e05f3c9f2e6dc0592a927c566c55f6b5))
(br 94
(br 129
(pk 5 20 0xf4d6622bcc62121de11397c47797fb5ca6d23f88e9f37a6ca5aa23b5)
(br 63
(pk 8 25 0x1c6188b5ae6b0f99a95dba084d992371b48ee79b078dd2e67bfde8ed15ec2d77fbacdee66fa917c2f228542e2553bf8c17d2a1f6fe65045a3ca7d4dd0ca455db5a37b599383b4aed4dc22c327c8417430d70c4d5a3b9c63e8e27d0ca33712f0f046b608fb49c6f24beb8cf866ca7cee69348af0f9946913e978cbe311dcdf216fca22739bac5ad7238ca6b24ffc35e6d6893ed04fc67a22eb48fa621a5f05ca43d2d73e953c94ab4c16b1e4d64267ff8374a7f38dbe2a3114c310f987a54130b4afd39eb4532227768a51c939b37c3e520b0b93e2c9bf6a0a8a5f05e1ce4ab42a1b94c3e45f1873ca1dffa6e1175445a826791567857adca2260a930bd33dac6bfe2fa1cdc7361e2ac90e7acbed222c29b937869413252787)
(pk 8 26 0x1fe37e6f0e2ec16b88a62ff7dbac4e476a0d105d3ead37f3b5141735910e70ea461e8e23c6759af4805137f97dda63f4738dd0e12cd51592733794a5324dfc7686c98729beb05ce4f8c7114dca82a6a084cde356450aff2f91c4e1336111448a165c0a5f0450a267d9bf286aa2974312fd3990efa542926c7ee33b851871dd5b7d6a088473fa72eff3357c87ed04c8850568cd826ac817943149b8f653c879c3e76b926099db95878eea2db6926ff49ba525dcc8726ff78c13ed3ea6faa3d79027f53e0baccf2fa9b2ce1bcd1ceb6ab51164fa91f)))
(br 86
(br 116
(pk 8 24 0x93004ff49ec9a8c796a243bc9bfd1457f6cc3a85dc8c5455589e7141701bcc7935228eecfe339602ff3567bd33ca46bc46be56a1dbfb141779247fe11765dcbcdf5afbe6c99ec450f10f7f269fe14ad80c4567a8a6f8308be3530a70614c1706d5d6e76cb7c621727ca83ba4c9f769aa46ff690bb645f3cf2c796c8897f8c86fb41a1e3afac54279019a85e1c4a174104d053122bbae357f0f63b51445a43c9152744cf2fbe88ff8dc98fd4dbf87a7cb3d6281aeeff6f8baa643c145c5187063c94c62176f953fdb2ad6b906f2d20a053120e184db4e43a2cff4af43c49ddd5b028be822fa0c54bc1a67b7727a6145f313ccdfb14a7208dc8964672de4baad9dec1e15bb32325438b1396222ca4d452eb65299a0bc8438a68306df151a7)
(pk 8 22 0x1921c8518a1dfe1f2e42a2ee537c2a1a1ddbb23b926d72742a14d6988c3bd58b96882f8a5c801cbb27647de89b090a53188ee834b8b29d2e5ca941140c4bbdc297f44b975a75da5d5f25ca2037bdd26dbe2b8b12ef5c6394e8724d4d911be9b8b97c944f9531f8f9ae5a0ba2c4b8b9d814d69d1da191fa111045748d25a4a155396ac3b836780de4327c48263f7fe2ca3be177293e437f9af9c87f47625e1cff6fa6de7939e48cbe068e028127))
(br 116
(pk 0 0 0x0)
(br 95
(pk 5 12 0x24ca5fee3530061fd9b0a7368e56423a865d0fd30e44cb975b7f)
(br 200
(pk 8 34 0x30cd81c46457bb066c28390acf660d5dc24a972a28893b5afa31359161fa2004721213cf799ac3e4594f461d8ad9054d463ab59a67b0937cb8152297e885275423c46183d5b36ad772b213c51102904168514d0d3bba43c4d35887ce199fca08a4dcbe7ff840d059b1621329d232ea868bfdb2db2747ddd16e0c1ccd93af7517d75bdddadb1ab56a1db27d0258877fe0173241fbe148a4db646ac45beeef72d048dd1c72edec9078461a7194d55d00f99590974e9748ac241a5fcdbba678edcdb6f32e5a93b42a46c8d5494e5d1c099449b8ec293575acf768128b3d069b97bd413ef4e5f1aafc8a2c8173453844a0bf8c3522ce816866c4b8d3f7208cba304e0f43a8a5653756c760b0dbf8a09a381154cd935e616dfcf217)
(pk 8 25 0x73c586831f13dd113e155b358b40a6ec5b0bb592499a99e83a262f7db2ff86f914934dcd7fde68362a896c0a7710f67972df7d1a856ab34241216476121d0af81fc91c84fbeecaeed2ed3523a84bac922a894c4cd241d1439a8ee8644d94cf18fc8a155af362ca7075774192fe91906cf1344a9f4450b67bb27d6b73ab61abcf4ddbe239a5aaff2a88ecb2ab6e76d8aa939f5d5a3e816de7851d5f17dbbaff4abb8971651159b9720ec7cfffacf8307cb9876284fffe92b422b0a0c72ee8a94fd0978a1cd7978604393c67d3fd4812e8a7cc44cf6956486bb452d5cfca4dd5af317e1d0d8a396f9becf5d75a384fe2cc5e7a1d854226db3e25327d0611684ad94e212a4d8597693bce8047a2947c588e4579))))))))
(br 222
(br 82
(pk 6 27 0xdcb0ac7609835ca95ae3b35ab6539dd8fc9311074a5236cfb7d773ee29bfb62d2380c028eea113b255a05236cf91ca149c319885e984dc683291f)
(br 100
(pk 6 13 0x163d09c73a7d953ee2a19498a35fd0b6c71ce1b3cb1d851cad3905de613483c17732d94efe82a10fa19b28b8d943e27b60fb9bba0b77cb616d4a0ccc7564e629ab)
(br 122
(pk 6 17 0x17c0afb63bc5063b9e5dd68222b643e356c231cee862d1955b10aeec56db7cd5cf66cdd87ccc970543cfa93)
(br 160
(pk 6 18 0x25c2c3cfa8edb35ef86e37faa520d6dbc3f7f3c2130dd8ee0bb5c6ef30f984ca530e0af0bb533cfe72f1fdbbdd06c5)
(br 46
(pk 5 10 0xbf1f3b948aa6e2fe843e9de18dedcc5e289f26eeac44830bb2135c7e2f7)
(pk 9 31 0x109be364291ce58989deac6ad2e256b760b7745b21a1c6e04f7c550d377745ba111c7abdf16d5a88c06e6363a41eb07b9ecd629abb17037170e9be05ddeca6fa87cc9183b18e4fb3f0fc11345ab5f6ad86294137ab0cf6527eed0cf431f17be156a007bf764fa18824bfa8a5f110a37c0dbf21829dc0cf7c9ec5d82d7251b9162adbccbf6dcdc6ac00c142156bab298bcdc9bd15da229b94f7c947f29db6d743b35da4f8983917514d6268b2d4176fd5b0d90777c4df7d596b8bb355b5150e53582252c5e637b7028609980d63ddb5cdfbdcc3d8582f76c9c86616f1df1dd7206e950ebb1c7761358fbe2a0b2ef6573dddc12ef8b965608c46ca37022376836e022b0dbe972112f9972ad8cb8fcdf1e3cb012a210cd6e14d5853763f9d02b8cd64584b6ed5ee4fa19f51c335c80a90918dd82ad82f3710e313b90bcc6536d43767d2a5dae6dd2ebba4ca11230a32bcc37115dd5b33833e92619a6e03be0363f79e29f563a750e9b85c33862c8d9c5295bcb8d5b1626fbebf066268363f2901351158ed9406147c2d82b650ca7707ec7277ba1aa9db019bed94061accf645c9b9ab1cd7ec533c9bba64f8b104eec44037ddb815726fa52ee74b71f02e29480fde5))))))
(br 208
(br 122
(pk 5 15 0x1db3df66b1ce0c3e198e619fe06b307d0e5c878a514099e93569b73721e9)
(br 98
(br 58
(pk 8 20 0x31c67b7df4de22ef195622cb93926ee571d0907aa3affdeef563dde9e5da47ee9ee7bfa7b615284c7774835d22dccf7759ea8a7ab768ab316c85014bb063fde916d777445a66e41b988ed9e31cd7fa08310a7ad7291a0852a4721a2cf2371cce3eb6919eeb431866b02bd3c4069eac7ab93c7dc39ee85066c6ffe2bf1d616373597fa6d3e78f6b543cf459ac5b111d93e4aee5a689466e697956bbad949ecd279f305d72158313)
(pk 9 27 0x1e26a02fbcfcf25f3c4bf36d54208af11cafc2dccfb1d3eab25c9e29f057dd1c45da2acc71af5872ab28efa4dfa6eecdc7d39ae97247599ac535cb0e5a847ba166cf6f7112e417bbac25f5d35aac0b59af6a1e326cd7545f20c3e6b2faacb92f64d855982c0a72e37a18e0b2e069cc717ca7ac0b357914f75b121afc25422a371d737398e6faf4c3ed5e832facc57b9c72cd719ee9ba0c3e8e75e08bb1515f442bdd3dc889fc239aff411cb42f4d36ee97b175e9bd052e49c6956e6e1f2e4651685a7338eb60adbf72b5377a1e9f2da6efaee0dceee56922327c8e67b358943c654d616c2dcb82bba56cdd8b061298bba2274cf4e5c1be96b9accf17291f66e3e7320cb5370cf7edd90287c1f356177745b6ca1db49a839f444e830dc1bbc8993711c2d0c4e4dfe93e282223ad167205cd9d6b909f22b52865cdf37e845344e1f1e9cb6444e535679132191da08a6a6e93e7a9b956d91dc6e73f68260bcf27328a8566313ac2cff6a5113e33ecc1e7fbd13a6d2e3b98e1e44c4f957388911972ed39e1b7))
(br 94
(pk 9 34 0x6f8ff4a6a97189db9437e95e4bf1fed64ad64bf3c93ea4e7499ffb673e3f798df3d56de66adb56d8e09f8c8b352e5b7fe138dcdf295f8fb4af2354bfe7b5c471047c4b845217fa053b9be58e12e793e45ef99ff66f8b87f8ca2b538d7cad25fdb6a217226156bed447f79084ee1dafdaf760af5687fffd20dcc3f48e33da5855a2bd11bac7f7d97e4bf95072eb2a5f9adf6ad7f82bc287da704313047702a7c5a2254d53697397843e155f9170c048bff6e9b5cd6fc1ae36d847eac6b7921a53ee084eb9474861b929e4769f56b9f09bf9e5db0a5fc86bf1287c376fc1fd205e7a471ab0dd9e0a5f92fe545cbe9cb0a394ee9db2b6cb56ed6695a8b05f1fb05ce7d5f37feca618b56b8c7e8b738b3e5fb0618ab18eed66e9a3a605cc46e14faed2996ac1747436bd147922c8791d3e28b0c4f62fdc85a18e7b1fb9c9f2a1c97e6c479706fa42ff647c578c163f6fed94b849ad5ad70f8af2ec2f842bb290f2537ed3ca26430b93d88ab47a7d866aadbedacbcc45b6ad610303bae4356de67703727db6adbede7b2a9cd7e72b7ca5f9f60dd2911b6c8ffe2190ab6f372b6d5adf4587a411f12a8b9dcacfd337)
(pk 9 28 0x218428605c520b95be7a635745ae6f96cc26b0d9fa1545ce731391c63b8ffc5fc35dd8b41b5c95490cd49309a6ecf5682d0bf5ddd27f886140b457c935084fccbbae80285e5d092fe1bfc8352df13fd6d9a9c6f4883cc0ec7074a77768be889eb090d5abf3eac2d8b029dd061dd3d950e45f78b9404ac88fd2388ae30f8d5a5d8a62894ffbb691fd0cacb0fd2385a7a93153dc16a12e4e42556b4904b97594d9a2a23c7b20ad6ed84335b5c9457e9a9f6edb6c50ad948ee571b0ef8b1f973d7dae835dff8b249a188ad2564549ae361238d5bba9762d11da72c55d0a11dcbbdc55cadf75bb7e9b3dd2e89abf0ede422c9edfe3b515b6ad6b8ee054a53128445d7da66e790882e9b94f0cf2d243c86770c73c15a9f4f16aa16a8966e4721e69b4e269ebef8c4582fce5d63f7d3c884d7140bb497c93ed51444f24ac50070c77693cf2dc66cbd10f3c14a7f4085a0a01a9d85ce3b951b9bf82293d34b9238484582cdcbf4fcbe1f239e7d329b8d06f172938a2047761718bf977f99fa47ffd221f164ba498576c25cf436caa11158b2fdca5d24db3be0127774ff479bb3))))
(br 201
(br 162
(pk 8 22 0x67b15bf87b0b7fc1f9ba1db64a3161b3cbaeb09939ee2953733fc0aa5bccf3ec32a3ad2937871b8483c2b8ddab046328d59758b1efff2ea5bfacc9309b14cf1b9d806059d0ac396c61036b87d76525f84d92c579fa779ed716bcd5adb104acaed0e2fa51dd3721cb66f33ca80a377d0f94c30b6261d986b5aefa679fca13786f1d76bc90c9b85b0c821ddfe9454d72d8ecf3b2661fe5adb1cdbc82ed050197ca62db1584767919)
(pk 9 34 0xeec7ea9ac3d82537bbcce6e501a2df55aa28fe53b9db29770d45ae4a10442cf1fca70c8b98a8741e3c4617c2e2d8709cd066e4a1edd6682664994c24312297f0c272b64a8f450ee5f6b3c6ec2723ecac3c132fb9807ae05fc6b43d5fd513b0d3edb11d0c20a7fe863447c67dd97e0c5456b23ff996f764fb0f72b8db63068b8f82604332105d9ffe2c7cfa236ac6fbe0b8263ed7439d8e51767864b63eb7c096e332156d8b3261a91533c721ea7e1dce439db5c4df3cd6ed171aff43e030c86024e13b6528063b97ccf5da185c764a6643c4e260d9031f8601bb50785d925d6ab9c944ea2a88ef14d90e40b982e5b1e9ad4513a1ab64aa460d09f72a1c4b9edfc620c96f7cf4cb10c7e7bb1cfaa277292a0ad137d9e2d56e1ce98ca5b81beb5d451a690f37359bfdf1739d48a42fa09e9ff82e7a045b1b8519e1756c3dbfd47acbe75cfc620b9da8a536b9be3ba8a7cd95225d517bf75c95a8718a5c969d8629f5dc058fcb56538e3b1db619cf291579))
(br 122
(pk 6 21 0xbbee5f18e71b98f7acd66a66c22c9269b10f0e2c879b614a6391f73ffcfb8a7d2e4d493d203)
(br 98
(pk 8 25 0x1f455375b28288e73889e4d7d65c88ebe4dd59615d76b249b8bdf1824bfe9b0f88e595ee88ef71087db631da8e52b363ea3a8db89f4dc2a943faa71a6e4e3dfee921dbe0a7a6a51151ec39bf3cd38ae602f16c561c7f7d1c83a21116f85acf1fd37359b66ac62d668b5c3e2dc85dd13542958a13e91313e6fe7bfcf21f69521ab08fbecf4e83ebed2d55982b5ddbb284f951fc6afe9ce4e23f74443565a07bc16943b155b63f25a2530c8e8bf2a317f9dc41719eac5057718e5d612ac9a16f0f21ef83a22d4906f24322e71e9482b78d6ddda37)
(pk 9 26 0x9bb8da4e6cf379a8fb44a9cbc912f280c470e4eead0c947dfb1d8a5f8880c8310c7b3b98a45fd3c54c118dcc52fe6eff13ef23fd26d562d065d35cf111b14a7a4e5f28939f883c99bb32e41b951c8b5cf0c1d6f8553e5fbddca9b9e43eff06f9e64e90e6ece6166fa92890e54cf6961ffe0b4a88cd9cb450abff29a4de498ddbb09fdf56ab6a41b8a68e4ee1f3ee297428721b80c5f3b82a770883c83ed59c776a29165c87c6f27de479c50a9e49f0f9bd76d77b9578486bf4dcfbfe396cc28b643cba64a9a126e612943fa013d2e4d627924ddd22ce4a201d27943e2945f5e9f89aad49bbc4f78c2abf13743c5949770662ca884d51ca2d65e2064d93ce98ac91310ceecf00d4844a7e88e27299cc5ac16ab5df51643d243e1e21eca45963e79a83ad2523563b97f7667b656f38f9c137e98ee14e585c6ad1ab2fd44a842513b97e7f8501cdc23f5b54874a588feb08144d5a5ff280ec321d1dd60df555a67cdc87ce6b11f948b4db4854ee2288ca2f22ad76fad5117f94b0f37b9d857239b8dfe4a477d69291fb7)))))))
(br 96
(br 215
(br 147
(pk 9 32 0x359ca00fedcae761e05ae979ad92f5d6a425ee2d58062aa59540ca55a2c66c1fb24d69d155e8131f98805234580676252948c549bf7cf1acb61acdb54ded8cb99e246629e514f581d81195484a6e45b6cd62788bdffe88952fc58589d7e2a2b146e4dfa46f36ca34d6e512e2dfe7701acdf8955922cb6dac813df3c5b1d8cc6a6207f2effa2eb6bb958b35968459eb64a33a25aacad2d7592b24258b08bee7599c3388f44db6e51f288df2e023d196bb9c5402624a12ed33c571651f72b4b62893c55b2662e0d63fe059ed909b3423eee71dcc5c5bac5748ff22533d0aadfd486566513938b1422d986f726c48a54c7b92ad35824d6551705816c45dc21367b4826afef11ece83f1658566d7692e85c32b719b242545ed75fd289bf608084abfbc4669d01bfc03b237)
(br 119
(pk 9 29 0x5501169dbb25f0a409f52b8e2d60b5cfba4661d93807dc2471734bf9418d83f9c7a0ba5fcaf10ddb7370b4aa0c2a52adb14659162d4bc55437d2744aa6278c4b1d1744f40c12c0da27a3364b6eb4e221d12acdc9dd7690a4de96ad109cd2f79b5ce995ba49baa8c5cef1138f8a2277d3d02978e2e65c85e019a516247aa2c53b1f494a8ecf58a7169e382d5103ca11410f1f4ffcd8def705e72b509788246e733b94626d4bb971e0c5a212192aa8e6a31726c9c87ae7b982545a830bd10e36e6508b1f51c51460cee0b47c97a46f0b94f28f46f1bde88245116db4cdcd22a9b8f618be5ad05ce660113c42527dd2e71dffc9b4ebc4124ed65c963564a258362bcc1789e33e218625b54bc62731966ca8b1bd07370d68968ca4322c622d1f21eb90f9c431f3b0e6aa770079caba4fa7d523bf28524a77fe16857ebd8d)
(br 155
(pk 7 22 0x1728bd28ab49554311bb2618517ad3a086fd6113de50374b879c5b619a5e4b0ec23321d56532c1f3a372e99f9225c68950fd651e533e6c756c32e0e593e8c30272a1c97499e4aaddb6a67ae5f4534d97cdf0f916e71133cee74c62faff3885dca1959a5b082f26dbca2cf56c38770fe9f7)
(br 111
(pk 8 27 0x5a39a8d46c7599d3b511258e3b209f460e18278604b31728f95fe16cee163d10fc320d2bfdcbf49b5214cb477d9f1365a8366bf068a659f6b2d90b89ba32edfd84e2209cc0e18cb18b5ca2772a4319072be7898b5592d456a75697768e79a35c9758546fd12d130b765fe83156e225fa193e8ad9953563a1c7f6937a8a2a0487432927cf04fb27f9aa0e1c6bca524bcd767cf11321810c85e00c81a13690f8cd8b44b5826f0b8c5ae4da972bfc771ec3b82d6a0bd4562d5b6689c94b56d91a84d0615621b834acbc4f28e08554b493658e17b78df5373c372a6258a8ced80b606949163285d82f3038620a5e870847b25ccb26d0d37b9c7f7fb7c7716db67de5ad)
(pk 9 36 0x73df072e69b2b2f090b794532e020545ae7445938864664b598571691a0c2e15314ea5dcaff13a525e4a37017951697dfe4589e1bb596c4f497e3f585748834a530e6b12e2e4b0c1b9eae47a2d0dd8a2764bfca52b5da43db8e978cb22cad6fc52b90b8039e6213f2b511d03e99457102e076403f46a1be6d486e2ad5ecd6bb085dcb18a988d2dc4e06c519b5dcaff6a00dabfd4bec0ffeb4815f9f453eec8c527e382bdeb9807fbee500d4b8e861b854b5a5ab35b3d610681b660c6a41c31692f031e9ac38c5a47c16efa19491a948b4187c978b095a87c56818664ea5a093be990dc420fd285cc556f2e759e809abfc4d2374bb9644ec09d9e21df00a90cd6e3713d456ac90722746ef89ee75185dccbe614da376487f47288b50fe915627b4df0070c2e2cb7f21c6297164ba4b0acdb242a04b7209ca4f74f9e6b06f5ad739706d49b1f1ae91138b644c1624a1ed235079b63b512a25d26b6a1f08c313db277)))))
(br 208
(br 147
(pk 9 28 0x6796c444f12d5a777d9a7161df5c27dd884bb107c49b129dca82b445c3fa911b45ae5505ffc31bb31fa962efb9c9b8634d1168f9368d1262ccfff4b1ce0a96b2bb0bb482c6fc68a6cfce5d0b62047f37e6e289c8ee8d2a4fcf5ae6b0baec7f6fe4d90e2855eed57126c54aa628daf92e264d936e5b41433161f94fbb62666c9562c9486ca675639108089b84010fcbe1bed34ab5bfb3dda33514be971fc262a27e860bcd4b152f358423f3612ff1a8d80ff0368cdcdc53ce7fbdd63e799e529486e23ce88c494252e558426ec5a22158e6b02c25f6b954863e12ff7397635b6bb0b8199e173ee96b92948ecd5ce222a3bb165186df3a60ba5c0da6f598b0e585a66e3fe6faa4a3ad3f17f0887eaa8aafa26ed1eb509b719e12867aed69ac166b08b2623362db215896d424b7580c042637)
(br 119
(br 169
(pk 7 22 0x7172b1659c371bb4194a89f4378272cbcc5d69dfe7b49b6d48d4a46f89e2b725b97ac15ef13b80658f9eed59c47773fb8f72d469ef0652716fe177293daece6789de8c2abd1910c05ee064b6d9cb45e2ed5b4cdcfb250b82f738b45b1b879e7fba88625a1251eb433ac2f1ce8ce54b26da86e7d4dd9eaae733)
(br 70
(pk 8 21 0x3b6c3dcb73317ee032ce0c0296d70f9ee4dffa94743ba0d4cd72d128b85beb04fef3714de9be39dbacd3633518063f0c13fb9495546b91ee42023dc09d8a54de99729a705ad651ad70f8cac5ff9b8a43ebb864329831a45386cf2e52fe9bbad54860dfd8e6dcff4185cb7dfd76737bb88ead36b3a3148973d371897cf1eb26e3c5e8dbac5b4d3f7e5cbb47898a1b48edae4b14129f733fa21f586ce637)
(pk 9 24 0x154ed6ea325697896adce3145a6caac11ea971c3d8fb37109c5762955862aed8a68dce43d24abe03751d415201c1aec5ae514e7b4b6df6b41b1d8087b3882f3735a0f1dcd41305547c314bc943b7dd410dcf79b9047a2e9c57d066a0818be2e087a7cf05f7dae25192d87abe9b93c02172a41b4b361dfd10412504c57f87c534328d598eebb831e93c9b21bd5f08afa7319b411c8a687dc49b0dae8fa376e6d82bdeeb7a2d46a373e8e5cdfba34f4f71b35092f8c74b8b2a15986e4e6f9e92adc6b2f37a28964d812e4ff21cda37e974029b6a4ddf507d616537552cd37b6122ae5c7debb711ab74b90e6dbff4d24bdb85f638083fade96637222f8a09ccded763a77316dcbbe1f37e189e222e54832c3388f61d876411c89b46d6a69c766ff4e5205424199adc01ad105c4690252504864b2f37ec47f4227fefcdc4ddbe621ca90f6a13af4d1b9c74321a6fe92f171cdc45dfd1b1547c1beb05dd7373edcbae0b80a98a572f43f)))
(br 155
(pk 8 22 0xf4427b8024fb25f3d171ca2fce39fddfe553d729a8f9eecf278cfd93d3b12f0c8804b1fdca84507e1b4b9ebec32d276c43629a26998bed4966c910cadd1a5695eb02e9615cf3d196e76295716517287b196d71173955b2198b87dbc25139e87c0cd9c23346841eb62c3bff8321857dcee419e8efb60a8ee2df74696ed9eb430fe901725df1bd7c55a698a85b2fa02eb02cb927514962237)
(br 116
(pk 5 12 0x28b9e6f8a8f6dc3fcf1eafb504c431c2d5424b6cb4d)
(br 111
(pk 8 25 0x2a4b22d8b299b317f4b305ce5a8e7b9c3fe2d729693eacd2c4b2fbbf1fcd717fe17ffe6e82a061c92f3ccf1b2cf48d5916bb62c2903f4a30618efe7d13a31a6fd14cb442d3506cfa336f33eeb259963b5903b251cdd26c6c8ad1974de061f22946771589b32f0cfa01c1936bedf20eec2e50a6c8bd9c51638868b16259dc3e7d67ff8560f6ccf1721df2b3c87bacbacd514562724e7d1da192c04562e9c03a69a89c2f07651cf06ffc7739418dec9c1ee5c26fd82d3966c317dbec5e2b98be0bcd939d18885c54724b710461e110d7c12ece7b894b5da42df7ea258ed4515f73ca4e43b9cf0c7b0e7b29641928a68d69b2b3eb0e25b41a5ca2a442e7b2ccd66c9cfa16d7d061f3c6889c4c2592fa2ebcf6bb489703506c26fc33c7eb9ca998ab19)
(pk 8 23 0x25fe9ecd86c7271611cccd661cd28965c044b8d92cab0cca9ebce5e4b73090113d4537835af3c1287f2ee9c62c59ea9944a5765f5685a025f56b08187c323bc30cc2aa943099b270c47713aece6cf13cbe2ba5a8ff0580d5abb74e72dcfe8030bc963bc31cb0acf64831a4ecb635a27a5f29be87c27bb1e9564f11091562f8e5c8cf72b7ca2b9b521dbb046b06c22271090fb644c291ae34cf51e52cc96d410fa0c771093a5c2d81a1b53c764cf6f20f0483fa19eb0c55dbd327167b26fb5028e9e972cd61379d85d6ea28378b0c8cc963d225f09ed))))))
(br 201
(br 147
(pk 8 28 0x7fbd27812fa1dac9552f19e78f4ab084dae4a0af8bfcb34ac9614692c2629813589f441ef5c3b08b55ad7259b82b44ee12513d1db0809acde3703778b4d57f378ee4a9b02a228a9b11a8a5f54d4bca63364b5d0e2ad2fb4521b8a955ae4b8b317ee011f738370fb5dee2787b4dc77258629a9788e56e295f6b25d1dd3717e88b4e2d7d556a1b143fdd8f70886521dceb166ca5ac702316f5ca1fa8a2db4d2ff698b1af2e4b51432ea7faa3f884cc6a81c900898c3766c84f1f86c91fc36c5b5ca545ffee14811228957fa6fd61bfd)
(br 155
(pk 7 25 0x1ab3a973b7dd5d92ff586c62c2436f64b161390ffeb71b81f860486771aaf49e21d7e8803aa3b5304ff65e25fed141d3eb17568c45aadbcc7733e1d2f05feb0956d8864f3f02755ec14ea0d0d5a1f167b207d61ed9202c589e7f8ddb63ba5063f5ae42730904271733fe9f57c7709e1fdb15f7)
(pk 9 26 0x6c9fea47fa9cda84537126c43c51c9078e6fb142e5b37eccd9c22849606743dcf4333007b2b3eb14ce2eb5d2cc9676b8ee6c39237ecc6e67acd8a56cb62ce1e119bfc33611df16017fa900c338615aa4effc2d9de0fdc77e41ed90c0e79f46ca6a9aa21ec9e430ef06a241ffb1496e77594c867fb160ca69472c2be62aec4116dd6db0b52a8bfca41b1da76e6eb255500c034d8d9d988d8b58220b6ffc1ba2a887bfea4fa83534e75aa8967e2ec6dd75a2b637d38070f3cd7758dc13e1f39761fd28f47f4c4608a3676c10f67f8fab41f4a198dd498fdc4a629861d8a40cd94bf728df4e0c0dfd1f5559ef73b2e5c70f6ad0fb9dafca06caa1b8c476950cee56ac71dccfd909dfee3a529874f7ca618e9d4d11fea794551f21e282db31703aa1f45ed0d7d061f33f702f030dd6e2d898aa3acec94626ac303157b5601cfc55f306e7705f942b132aec2ec5a5572f6ad9ead25bbf51128ddf7547386668715bf70c4cd06bb3784a5c051d05e3986653a3c70c46e0ec5d45efd61daa803173d1dd770c5f2d58eea213f4f73d418ee1dfd396ec967f63b095)))
(br 147
(pk 7 25 0x1ba52acda356e5f3d378c4154a2d97c653789f8fcba3306e771bfacac76162fbbad760f7ca63f87a25d9041be9108a30ed2210e9a52aca6d2c516a5e01a23738b5c47fc51860212216bb94e297aecaaff6962c7c7aa4f7156c4aa4d9ca3baec06724ff62f11137ffcd38a044b78e118b9b59a7e4b61475b12f85e10998662609011b837b73c417ae85436d645bebfae7)
(pk 9 28 0x6fc32c46588c5dd88f7c776a09d143b905f4392737d48873d062c47450e52ad38a18ab6ad76941b999edf0bc27ee07f3f02f7a33fdc426b291541ed8268329fa72f69ee13418ee4e77e2c463bfb84954944110e79c66ccdce788d64d4e442bbcf162833dcee042d29167d6607e2df15146e7e0d6f8838a20dc27d1a9ad2f13c97a94192e7ff80dc0bca862bf446e4a73cbad6585ce8303219778471e741b6c7c4b30fd2258e7f84e074887dd8cc276a4b28ae6550f619bd34eb8771f0b602fac3d5b0f61f521c444426f2f9cb5da4a4d43f0cffe717dff06285ee72b1c4112f8ab5f5d6e74321f6ac425139dda0c333b90f395e976a637ce554a8a3be37c540aa8954a5ed21f14ff97220ab486df41e28869cf9473331aa1f58e7ce6fbeb4b150d47dc2f35900dd96387e356db1178fca5cead03349bf1dc67a52b15105b90c482e7418fa574d1bea8cf61588d074487513bb14863e557f8777fe921bdd9e1ecf797b4972de6f9bf0c77271bc5fc20737)))))
(br 194
(br 75
(pk 9 29 0xd89f5297e7371c8fd6bb3c90c579a9bf14ff8d515e6fc48579c86e21391613eb7cf228929caedc697ab5a44bcae7349547cfa878baa439ba6292a3854aadfc422227251960f68f37009bcf26a9dc2438314ffe48c12a475d85797695a5844425fe773e90c7cf72a27ca76fa534dd9aebb692501d512b4b537b9c861f5dc19a4fbaa97a0cd5be2d3e957903af5ab0d3a2aecaed41ab55b308f93bf462e3b6df600a5a53c81dd20fa2c31bb09a23dfeff8e3699f6aa5fbfd2f7bbbad227da4957697c356b9cde6a2d9e54854b78609710fe53fe158375855aaed84f2e62513e55be1555668b4d37fb8ee74dd8a8f8b0526294b3d23556bfdf4c598a7c2694b496c2b4234dba58def1ee9dfbec6c9d07be32271c1895a5cc71ca8c585daff2910e9a24de2ff5092c440bacb7270aab4eb4f8ee49bb405dd13bfd1c6e16b6d878b6e54d8ee22e77facd06ad3b43d9ebfdee7189598fff584124a9f0580c6469eb27ce2c2c534a18dd06f70113)
(br 105
(pk 0 0 0x0)
(br 68
(pk 6 22 0x3b70b52df548e1de74a47d4f91c584fc6ddc1fee85fb52ad3f23bd032b73b9ab494b78e43badd3a23663e9dc4887b70cbcbc4160321d0c79471b89dca13)
(br 116
(pk 5 17 0x27c7895e309354f84c36fa95ce15d75bbb44f9461a0e1dfe255212a7c08ba4e73)
(br 101
(pk 6 18 0x10e89501aec3eff33d841b02a439f6ab258e4fbca397da477f8b219bdcd1d2e407aa61398c8df4761b70c595cf3ca197cb9696a93ed4e327047339b7697d66275693fe213)
(br 120
(pk 7 20 0xa2cff78736875df249b711b3f3641108b65160c0623db9593dd6e884ba034189ce6be9b6f9265d0d9cfdc056e87250cf480ce2212a5bdd936773c83351f76825d78a7e6a6b2267adc3e22fa2d97cf2036f974e29f)
(br 94
(pk 7 21 0xc5a1c7387365f2e416e73b7eb94c29f5d9f4e7a44fab239a90d49b4fe2c9b4a394e88542e5059c57654355ccd5eff7ccfe5059721f4ddce06e6fe9eacf4ac9bf24296a0b7d37e0662dbce79ee514ffaec3e39fd768e2c30cfb3a1a792eadabcc2cf39b95fe4f93d373eaf873ce2f9dd1cfa2af2612227)
(br 200
(pk 0 0 0x0)
(br 95
(pk 6 21 0x7b36d23b9265d3890f37f3c6799d99c71adfc2d907dc77fbed23bb50464fd0ccf6a831dda52f21ee6bb10c09ccbf35524d90d48cce28d418ee49a397cf29d)
(br 82
(pk 9 25 0x6f9510ee7c62eb34e4f7866fb8d490ca47c31dbcf77d6c4d6e38c74fcdebf61768863ee2058d8bf289dd2a8653ee51d2470d884e29b8e76e9e3661f6a37e1e29a50f9c3a6a42af1ce3efa35372a6b008b59ff48d6f874c3f9ca28099ee7fe296f9099ee2291f0a948e7aa9bbb52f38c30dfcfff6971ca75687b129537d49ee3edb7387f9221d12f9bd2f18e5c93eed7fb95f4d6e3a35ce64bd2269036a4973d5ad7439457c3328e795462e3beab4a8541d918a2570894541d4bd5a52d7696a38f9e7f8db14d697b5d3756b49c4a76f37d3e15224bc7c2bce28b92220cc7fdc54aa115f949a8c9efc665122fb5999ecde2d39304e3c708a7e1e2c54a77dca2138bfd9e5c926f4d9a392f88bbf693527daaf146ce90e3ffee96da6e7d863269a4a7d223dd5b866b6bab43db6c9e4364b9db66b25439bd1cc5dddc716c560c51f70d48733d2fe5587ddda4f9448937d34154ffd71f163987e77473c5b34878e6deb75daa1469266a020ff54f70bf1119e2c9f4b61772f11e25fb5730cf542683f1c90f259c1e225fb7a856eaf89f87b29fdc17b092d1a4988809ab96cc24f16320aa1da49584fa97f399bf160fc6c1ffdc2d3a77)
(pk 6 13 0x11c55af9cfdc0443477da350dae553e6fc7ac123bb7e88f0e2592619221561f99af9cc8e6afff73b48f3b8b0552a8efa730aedbff244fbea19cdfe6fef2ad73a9)))))))))))
(br 175
(pk 0 0 0x0)
(br 201
(br 105
(pk 0 0 0x0)
(br 82
(pk 9 28 0x394b6234df46e2f0f6f5bb7e21091664f1b4709faa0c81896849771c249c27c190e2d01af841dbff72974034bc4e91b046991c26bb884aa1146cbf27daa7b93a777c25c77285cefd1689bea28d58644f6c83a977296cf7356889c73e38484fa29acb927cef9efa62cb28f408e67f88a077cbd8c756cb7034e81fa7b3163b2e4d6277d5ba1e62d7433b74472128d6a8402218d0ecdead359b7ee8d2ec1807ce0ec9756e781a55225b34944be88b48ec904ee5f723ef92e415b947161060c3b93f3ca2f70329876b97d9b9fe5516b8e27378c5ce83569aa4f89deeb1dfeab14bb045aad1045253176b45ae383ab1f67c5dd4d08a634ec524f004952ea173a0d4ec906beb336e6ec51f288ed091380d49cd2e4a362092627aa6b6516c5ae73884d37d71064247167ee9d09027ad2b7e8ef8b2ed945984d428338cb8656e0616d07a34599bc77c5196ad94ed7c5820e28eee639f16ba523e00f5f7e184f7be290343ac75988d4a771840c77f2e770eefa13736f8e4d529b4cd53db33dd7b0cf8e8d11c9f6a82c276e0dce8b29ee1dc91bce6d55538e95e34eb68d09a740836336a8911c3bf1c33f7c59aa556101c18de7be7afe895)
(pk 9 32 0x131ecb9d82c553f0ca3409f69965220de71556d87877b6a27333388b486061b17e343ba4fdc7217de32f662c8a67497027dc925dac731b90db62cadc377d649ad3b8b065451ad8926715984c045935bc53ab76486f1d14ae42425876f89e5323a02212a159786cdf0ccb4547713f164dca697a353a31d7710a2c330efb2dfcd31697bb26ee3c1128a8851a02a413cbf2e5b95131542d58acba5e536094affd12f0e4a172eacd1a4ba96f9382e3b8abc42627790a42dff1dc571631c06f1138dc4a2421cecb5fe5f3c8eebb293d46beb989b8aa8ac4674d76c585574d313cbe1b439e4b3272d1dcb5619a97df705c3c8be2d0e272dc6e56fd091aca5e2c1bb01ed09cde5562c5466128f87755aee1701ab6df5d83f2a92d6e39138aaf86e4e8e5be1b811769724e61266a6e559d58e477f70971603da37eed5a3bb504720b15093ab2a80c031065de20220d73133254c34700fd56ec1e4cfebb44dfe1b7892dc6a24ba92181316de01c93df5c524716cf22158ec518b5dfebb2f8ee944a2537738b1c1b02c58d5dd95537018aad325c49531637047bb2a4b81a6ee706f0db70e9f)))
(br 122
(pk 5 16 0x218e70c9f1081fb8e43649809726b59bc5da22126db5)
(br 82
(pk 7 20 0x12627874453be7ba7b0eecc242ea92b689440d1c21317441f332ae29c6b900ca68452478d31627b7056892e3ed9f62adcbac5a35bf373177702b44421de51f4ed4507fe090191d772928ffb95b67fefa7c6cb0d2edb3b92e115dae5351d89c44271a77b8e405be5d29c963350d113)
(br 126
(pk 6 16 0x3949f4325b7cdf5139db90e6e729dc8603297b9e5430623859bea3ff1093ea24b0594c359aee5512706e30d89cd4475d1f)
(br 147
(pk 6 22 0x50c32692a6e2a3b86d8b682b743331105cc5d6a1b5d4444266b5d1ada8d6c58dc1b964568dc4944550d48e452238dc2cc5a185c5a79255db6c4510a8b9427be0301)
(pk 9 29 0x5b86c8410fecc260af164aba225c597285261412688357436788eaf161b3d6f1c96e14d97711472e09f2f0f341656b8daa382cb5019adae7a132e46bcb62b044dede18ee0b2fbea85b237036eac6a17c5b95a68d7967122c5966bc5825f05b6472e709a58756948b6d8ee86252ae628d8b4378b055a1b97ddd2ac168e39ed129775a9b86eb3271bc43d914fe86d1c8b0b92e9313b9dda04359bf740c593cb8c771bb4db300d5db94b90da7e536ca5cbe1338b16fa2722123ecba18f7412b2710d8e44749916ed134ba224b139afb82e76c33786ddd78b6c76432702acd7fec97fddcb2a99ade5084edc7705be86cdf7d51a19e477568ae2c5598e4b939b207e2627ed17fc51c6f78b505ac156e2dda86131390688ebed76cb9c6e1cb711b277c68e6f66b5dabcbf0d906b9c4ee61dca31703f4bdd8df179b95b6e6f934976289ce70cd4df5de2ca16b3646e659da24cc0ddda8676c594ce6fad93b418f6ea225154b4376e2dee6a8e25033dc88d5ce8301b05f50c9c247225972dc76730dd080a9)))))))))))))
(br 103
(br 131
(br 122
(br 109
(pk 7 25 0x5597657fad217a787f26b0906f5821f76134f8675e2836653973675a3bba6f29e6390cab75063d3c1c1b0ed7b53ddd3aa8a125fc93e82e3686f486176a0d8ca7707c62bee859a3b43ba9288b4706c577bee50b0d3db10061f18f43d61ea9ff50c76f76c5d61f2ba1e1958aeb018cc558fe826b061be840e4a509420ed217e3284ccd931cee69ec997)
(br 120
(br 164
(pk 5 14 0x21eea43aac8fc69bac26101a6f65082dd8f4d58ebb631c5697)
(br 104
(pk 5 13 0x284af420a12230c76d20f6876476d28e887e8fb95a08b617)
(br 160
(pk 7 25 0x3ac36896119a3a2cdd8e9f2c3b5cba9bd8da47c90ecfe3acd8af4ffa9194e3eef87d29aaee1146674c7f351da0c94ac3302f2b53c11b7fcc6ca32972ea1b64b6c76bb87dbf826d8ae66df23c386d5d1708972172fe9)
(pk 9 30 0xa7a197d5c26bd20d1d2e465fa49857d97982ba803d941e114f5edb39271b7c6394eb4e6fba885377985f140f6db1da83eecbba78b639a1006765f35b147f21e3120d1ca0de6c16d82f3d23ab61d0b6450d049a5b1d43a8ef4131c154f2f85eed371cb653321cd701969e888bb766aad92b0537509f5d7945d8cc14461c8c0c1e657723ae295982870bde48cc878ba3a2b1cddc3a82e140f9c17d29b1da57093eae40edb28506bb2efd33d386f4d5d4b1cba29a4988ac7e0e93419633752adb2aec2fbe6f69ba55e5ec6d834e5686177a3f9c64d2f8dec8a2bae8dbd60735c923a1a73d039a964c5031749375b95a4d40e17419bd9578b2442b432b8f57c41bafd0a2ecd6bb884955b1ab62a1d06d286ea0e9e98197cd04b20701c57fa8793b21d9bff4d4230db2c2114168493164bb360ce84d45358fc87bee72af2ea6e82f2b82337b038d933135b1718486cea60bd7381cd7245d3d5ec3a95e860cdf9b0ba38457571b620719f350191daf8a17419c6d36a8ea245f41ab9c644e3d04fa534bd9579ae171683abb0191db1356a88a6dc65938c0aaeba6f6f115ccdc52e85e9ba127c7b2879c643cdf5cb5585375421ab3a8466b4f1f))))
(pk 9 30 0xd8d3c93598833096b94e353e197243b5d2893f4dd4873b85cf1093329fd7ee09018af0e3c3d63b85c15eb28481df61dd72d8a38eba4072b3498ae9e4fe3bd6a2b345cf6b091c5cba8481cf7e9c621f4f3d9b34af8faea1769159848e2b111649356faceb5ecfa06073ebd18e9b1b29fb63a8f7476bc31b5b7f477699b844f4b90a1e54ff769238cda9fe7a564a2f8abf90682f3c8888ac56d9a97d84ea475580e5c89f90f772199585c472d8eee56d60f59e43b23f897c88db11120db63cfd01bd0c7d271a4c5f55ea87392bd3751585db623eea7bb4878070c335ed426b18e127665d7a23c19ef3721a9ee51dda957dd00ff48e6a365d5ae4a9f9abb536a784fb865331eab9b385b111059705cde8fd6d773b35b2d22b436102d174337a3aed261afad068068db3712f8836f4f125573ac1d4f21b5775456da5c2414be75c9)))
(br 90
(pk 7 19 0xd8f186c77eb113d1e88a831391d726a9b8db0c471b61a7c5cf386d2b3d0d9930c482477b6192f2b973a6e3b86cd4250f484a6d3be51e8ee27071694153c56db941b7d5a22e0684a181dae6492621fc623f8893b74b8674f3ac1db436958a18491c8307fb06d3f4d381f6c4b926da4199adde9c61b4f8db6d9bfd)
(br 98
(br 120
(br 204
(pk 6 20 0xe9a823f4256d24a4da863a08cfbb2ad9a827b3b1f7722dab6f3693286b8ec38e48eef94484fb370861923e70dc0d8dc25ca0b3517)
(br 189
(pk 6 19 0xa22d21b68821d9b4b4768ea6c2e210758acd1f51fa2d9afbe1b876ae6fc38c7e1dd20fb7c36a156b4973ce83)
(br 182
(pk 7 23 0xc7471e684534abca3a0b94c32e3c9ab53fee15f7744ed5e2fae436439504df41ad715e41e0fe1e227586de47983106e915ba90d4251c29504c2bed76911f721d7f0837e9bf850d826d43a3a5cac46cd6c444360fe9759a460f37f5c69a12f847b215f05b12f8ad0d87bdc28792b0b8cb7285a7ad913b5d4f66fd341879243690dbbe74cd7db9fa837289)
(pk 9 32 0x36fd3ee183a2085ba4d3ce7dcaf438da3b19585b695055c00d75c7e171f0dcdb92d8882af0d9eb6c6382c034946e2e8735df34b6d1d196e71db94d506874af0b6b6170147d5c5b21ef86ec911cbf81f1d854319506f3772dfc1d5145b1136837df210763e170752bcd7a1183c863972fe5c93e31d5b6d9ff0f0df4c1ff5f6c173a18ad237aeeaddb67ab56de632a84ea77424ed11753e9fcbe55e7685142f48ac3cdf2fd3c5f0bc7c37d04b7314c25c9dd6d41a122757f514447c17e50ddbd8f34dd1d2bb6df4762b6686c7c1f1244601a0ff5856b905f94c51ba38ef9674d456686c950e12d2ee4b2bed82db27b1b5457a6aadb14c7edf8643f30ee46ad16c87ae27e6e4337b831063e443b3ebd11e5a20dc6d2b76b34471f3511e8837514a2b92bedb70e1da0f085701abe18f231b6b67692b05b687df3af4861ea7ecbba5a1f48c166a268c735e8b245cd74f889a4c923b693e25e44da8b6c7df4834764a0ed7c8e4adad73e9fd0e2db486c4231ca2440a2e8397))))
(br 119
(pk 7 20 0x1c6f4297ab94dc9f1e8da6e86da3ddb3c68aee9e2251d6923fd20d37692e50e842d4a051b5e98ea79a95fc71f8a7fb2d885b365b4c7353646d667d78a6eba09ada4ad345abb4328241ba60f9e69e7d4f85237224dc534f38de9adb8a797ac114b56665fe9f92e7)
(pk 9 27 0x38c837a7198e2b85b9db64fcf466eca85d45051d43bfdc655e22b3832ff89d7be9ba6695c253f71acda088972722fa3bda1c99bc6143f9e4be22df0b364f165ffac1fa22f94ab68375285e4269e2556c2da7f2822720b37ee1c82cf46c39f6452f50de2ed30a54db4d2191f7ee9d67893ecd73be9becd866f3a97ddde36d86daed88f1737a115eed26535bb724db61ec2d2d44e0c73b3c81d1b3fc65733087b05398c783042d66f9342cc21b30c1bd3115b17694d149966c9b13b097fcf24d045ff1ef8c18c73f8e3d95f15bc2220b1fea7ac3b6ba788ec1b6c9f36b485c76fa22942e6ee9cb0b2f88836f463ae8918360b43baa0ffcba0e93ea26f3ea5694743b17bb82ef723f392a0806c32194f7bbcb529f6e3738c2af05b41774457ac2ed729afbcb82b27c6e6d6b88b7cfa471706f0c458ad061f4db7b37c5b6d9b56e659f5067f07f0f3fcdf176b7290f484f8bb79b32f37)))
(br 94
(br 120
(pk 9 30 0xbbcc1f1084bbe45438f386356db18b25b29be1e1df2b9c0ba7b799d7d312611c277077a32fac82fbf95ac11da83eecfad65e475c382d873b3d79ab60300cdef05ae55a7ed8b350ef4c45b29d54fdf00d0f1dcbb3ad084582be110a22db27539098623a18764e7afa31104d5376b8b85def8859a4463bbd1ca84bb459be0e43d5b3505db00c2fcf639e6050c7a261eea275084d8fa41225509160a356ad9dc79fa7a115231702a7b26fbe0befe21cec0c3b43f383bf1b7c4ead6b92fe3d7518862243bbac8a6b8b8da1ca2c0c0ba3be8ee22ce41ffb01b65c201f38451b6887c843beff0da627b1dc1c8502fd139f684f2475d8870edb1dd1b1cda5608a43bbdf509760fc33286535643a21d8b8451ab5d90e5d92146cf939586afb90d687761d08a87ce6fb05cfbf976dfdb5a4310d7765a8674cbe75bd6b91dfb018dbe98d59be6ddfda7e9ae43c30895f9876eb138892b05b631c2d17693ec5a5616d3cd5e55c209823be3f109b4538b877dfc17cd00f090e43c32b85781df4bad291f99443a3d4360b6df58442076fee7df0ad824a4bf8f55bc26a22f237)
(pk 9 29 0x63810d9f5bc415a7de9b1d2a2b9cf123c6db1b2f4e9a188cdc329d30eef41c3d7f87d925d508c76ff37729390cf2d47a738ad447f1dc7611d3c686ed6080fe238c89fe6d112b11d118faf74d05e1ab6d26a38f49dc6f66b3790d570e0388ec455b7c57cdc68222b6cde4255e69f5e46d91019e582d708ff8edf46215efb72d28041e77054ffa60b33d91191badfc396f64423ae310d53e4bb6477d769c79a22b97abc4fbe91c8b4c1e67b0af72da4451e8d656a3beffab63bb4cdc8ec3b349a74bb23b4def9657296ca72d2e10233725fdbfa84a4ae6f7a55b09164e37348eed64d3f47df1b4c313ed49b949a92ff8569bed9f6335abd6c4867922c22769afa37219acaeada88fe036f949e61ca2b7b9fcc66be949d42bdabc0e31d3119af184b54039a95d0d1df4d5fb0f9f6c2953f0913b6b4b5db61d67747292bb4be9fc2caf4d46e1a9495ffd9286f16db5d8463a2dcee63fc6dfa0392e6b48b99facc4fc66a57bb26ed9398f4be0e2257613aa3aed970b50df53f669ff766f27c63a8a5f092b889acd4ab73a3ac26cf69d52f4f))
(br 86
(br 160
(pk 8 25 0x134ac0b7a615b55730ba9e877bead9844da2438b883765b6570af1416a85cd7adb6d769a76bd3ee11156de2591e206077b86cd5b6d712c38dbf635a23b8afbead85f2fe110d9b50e6dfda46be3a6c54f8abc9693deee10dd8e3439689c562bbafe254f82da6f581d5b7dbebba7a0dc7521c2ed97dbcd69c6e668597cb4174faeda5ae57f7006918cac7ed349f2f9ab5c6efb3d6d4d8c712f88455c9fc2acbe371106fe269b8d774f09)
(br 116
(br 164
(pk 8 24 0x10ec26b75a18ff6d690deaf3d01f5c756365872fb0f27ffde2db669e9fcf360c3b49ab6bc48781c4d6693e758fe070dab2db6ba508a0b18eed7db54be4adb36da8cbff5ec46d43d9a69a0e5636dae7a936cd14f33721ad293e34d218635958dc9131403a846eee86dfd84d4453736c569646126948765fc1ccdd235cdc9f71863a1e86135ab64c2f5e220d21e6a86c3ee6686c2b7a4fbe8560e8e0a0adeafba9d621edf566f6108c73ab76b688ad95d1744128a5ec150655050dbd9d65f75085ae86d635b21c44d6159d70ef078cadb6d1b7ecee6578933aaf98fc6c5b5f6076bc3b6c8a256f05162ab10afed1)
(pk 8 27 0x6b95c21170eb4463bb4ee9128f581c61870e0b53c2e1eabec85645df48b16ab7230ec6c2c5231d58fcdfd16d958f726a1c9f56c0e0defa1e0830ceb088590b7d740c6d1592b6d0edf48c2287a377308461c03bbb5c2bc0e919e86c7f6d9466ed458ee727b173166e930ba73aacfb05bdd5e0d87b7df5b641c39bd23f308b6dfd63f3a63173b04a7041e72b03bac15dad727de88bfa6f36fda9e05c62365a507882fad610ef98fcfe24e89f70e718ca538c55ac143b6c8b6b8feae0d9b5f52ab60596bfa3bb5aefb2f67a22d3487816e5d58526031625f21c15a3b680c072243962110ae76aaac7595e23b7c18944adad7fc75fd112ac17e77b8fead9ae9))
(pk 8 30 0x1c2afd92b885e8f42d84035e2ed6822ace591472f4fa9f73b4b6c95ee0bd93eae45c92a881c36f7e3156aed8853e89a178dbdd1bd9b4d663f76c8d265d3c434e125f66926e9dbe5ec72ee972ea06d377a57252e4da0986c26bc936592f4c9c9b857ce393abeaec8b6684b6cf71b2e50e571b52a0d851c69a75d91395c930507551c16c2edeb00c36d35b6071c91dd671fd6a992becd3bb84fada575640711cf5e2cd27d0cb91cb7f668a437b97255bba4982ddaeb3595961139371b2266a184b627ac2a297ca13a8d942daed35ddcf7056a2f86cf1df36a8a75059ab347be4b9d06e35c9c6f76c5bd88bac4f4f)))
(pk 9 24 0x29f703887cdcea21cdd0675a125da960f3ddf156ba6aae4869769b4f1aec47a4467bf4cf1037b26b4309558ab15607d973396ada1b69cb095f1aa375fc6d78ae46a83cdc86832ad374be4e2e42f015eab2d27c36afe2b1359b463b962766a3bc61dbd6c444ea6a147a73c225dcc723d35d5335d4b90abf7c23985a3805fa4994f8a13d6cfa02f9769b8a2faee3b228152e6ddb1f3ef72791e51c07509ebd3799e53f53c7a15d40d3b647c272166a9e79115e70e508144fc62291c87f4f306334ee71b15ac43daac53f48c063ac36b857f46dd202f1a1823c6ea4a3edaef3353ba1c3877a71f9a58af34401ba8ebc638dd5b28e83abb8c743c6b0da68eb42d886cdec2b0a726491d74c571845a2390d972d76d929e443be0e5f6df076734475872890c31ae3ae72e9e7092efaa26ac2223b6fb9cf79542a23bc2791fcda36fd73b6c56d2718c727309090f07744f215b6888f3b6e77a613908be9ad3c4bd11c9e54f772f4e0c05e15d25db222a41e756fa9e3979850940d5b15916b1d0ee76db48b1075926c90f138f926df070e991cedb6f303b49aab66be55713))))))
(br 116
(br 98
(br 123
(br 164
(pk 7 19 0x31f89fd86d37419657d27d9e2090e947f1c784b288af16d16c2cb0ef261446369e2ea69a4d3c86c873ab648a50e699e5b2ce3facad2541916fa2d9bcdacfdb14ca286c8be318b6cf28e9bc417745b55815a5eb3d478fe83368ca7588a588d74ab08aeb442b79c390e6d5f84590c34dc6d27fe95)
(pk 9 28 0x2c7cf6a1335bea6e84d6d43358b9fcc534cffab0ad6963ab5e6b32133d2a6e1e2317305376158ecd1b15f15ffbe2b4184dfec5c95d62ad05cad2a6d8a8c76fef3577f8cf7f4942aa44479e059ab346c0be5ef81356b9652e74dcb6fa2b3fdd36686d0fac05fc5f77c133b2e8cb27cdf31f08de01ac22b0e2ac630615be8d46dce09cf433ae0c2627b2adaea3a91deb66948a68eb85e991d1b718ab54871627a6ae8e8d6267fddd9e47618a821ff52abc179ba5dd906c61479adb6422a5ed5b48d8bb2d04162ef9816ed5705e849184cc77a6135a8ad06bb874ff0a89bb4ba6a15479a97efa6235db254dc27e58a2262b86dc43cdfba512bf86db58fcad51f120da62bc7857d94a7ec6c909d5062d139590e1716ab6df512bbea3f142b63f559d3bba0bc4ee317cd5e82c36b7f31495a56837d6f93e4a87cd3ed6fda0da1c94fb573cca9da214190f9a564fe179))
(br 125
(pk 8 24 0xed07eeed7390ffe05aae1732ff1fee877dab60bff9fc836d05dac3623cedf44d41cdc6b2f8ab5e4626e2f7721df63b2b6872af33b8446ad353fbed0f6e1d95c1d48d5b79a0ccbe58eebbb6e55ad346d83768eb0e1ecd6fa34c73fb6f9cb91b38f733bc9b4c4eb15223d89d62e7590654446837fab906ce17fab11d3b9beba88da888ffda0888d5934d9b856cc8731cf75f24667e589ceb152ed3c2b0615d8834fda8b1ac6c22dda6a88df6df3c6a59a9e33aec7b155a1b1d97df5d7aa4dc133974f3b29fce1fd9c17d556c673a687cf19cc51743b5dcff647426770c71dca9da37b27d02fd674ddad8e7b9c766b05def1e1d9ee8b919fe479dddc773b2a141adcabf41116da7bab253cbbaa56ca9aa36a4cf19c75cfe5b15b26b11152941c3)
(br 181
(pk 0 0 0x0)
(br 119
(pk 8 24 0x106abcfe91bc4be18ed9e308aa7d6a29bf1e151d099a84a6eb62150affd0c2b5b798568944ff5fe30b8542ecfdf0ce5549e231cff0b06296af46f98eb3221147bb2f2759eb621252a1474d57436f18136769a562e71119d29d30fe5a1160cd46c6826797557bd3663c447a655c6be1283291aff82737469c1b2e8365b27364ab1abd1e8d84b78366d285e50d066a3ccf29b96dfefa74c44636050de9a8673cf0965fc135fa78b3268798f7fb4a3b9e4a1757f19618ede38de9e4cf65d2232537917b22b2e6273646c1ba787fc54311036ff7a27ba1372a6fec884a5fef43115a7a8ae3378abd7c4e3d71aac94d4a7ec47a13123d7311b7)
(pk 8 24 0xcd0fed88ada5f66f9bca8a67778f19b5d38ec446d914c6f0a2b72f3cab1bcecdb4f628475488b53df138a764a78746ff1c8c67efdddae2b62bbb0c1753dac544f9ee760b5c760ea60f1d79e3d99fe615dddd3b79575138cf83abbbc4772ac17acc445d53cee89b58a866b8328b9dfe55bdda66e0ef9e6fcdddae778b4898e3152ad9aead2f137a6e8555782b6283471a1a8aea3f974eb1df6d8ea542beee9c56275bdecc5dcd09bdd38c4d0ad89bddad47537e1b3c493722315b9653c3a431719fe87ace2a2b297f95c58f97f866f8931218ffa49bae815d94ea5d6ca1a6e639e583d4f6a79b7)))))
(br 86
(br 123
(br 164
(pk 8 26 0x269840e315bb6218e5122b09d5bc53710955d68217cac946dad35084a82107adc8c228c4d62210db5a7dd128fb9234a8f4dde254154bbf8544a0e79f183d8c73dfe3bc7e0e5844bbf8c4458c755b3f8c4e282a2b6d7b2190526150ab686aba059350cde396821146d311d94edb13a4e88dbfe1520897655bb0780e498eb49e8275ec884269b91a72ac4379da42fb6d37e9ba4c08cb13648211436cd65fc0e72212f86d42f70af51526c22c48781cf56e162546f7b2208a0916db76f588dc8f16d6d97d9ab7615d8730b961b514559ad9772f12ac58f878c49bd0c53e15fa535b9d6d455c78a1a274ff67a9bb2fe870d9a83ba854a11ec36d12846eb16cb1455ff8f4559b0fdd)
(br 188
(pk 7 21 0xefec4586df5b4a71628363f1d50ea2fb9bb05f5b63f884e99b4ecd6435aac11fdf5652521e8335a0f298eb5a73db9586de713e76c5b05b66aa24a74d8fc7f6ffbe0b9043b3ade7c62f945270621b0e60a50dbbfce61b721dbfb63b66ff65bb55708b752b885b1515b2b75684237c3928acaff633d904eb74cdfdb3afa70af54758335cf)
(pk 9 26 0x611295368370eadb0b695b45aac4e7bc7e117969b80f06369b11563f22bcd1fc6151ec47f1b969ba0c34e5f53174c5a0d10374715b615c5da27565436f59046ddb439ed688b2f6f72acf5ce594a641f582b45d6d59e6697f6e352fc78576dd4c7e3a8d9169b854eda089a6b18a19c6be05b1f87b35ab463b417d95e6cbcb62c8c2ff39232adb316b44e1b27c5c21678ab2230da3cc7e579b95117ce35fd43fb0845ecafed5d56e1b62c276f609a0671af648cc56e9bb67de0fa22bb58937351169ec63a461bc7e1d9a86c555afb13442cf4984d189a8422e31c94cf1b184d688ec1757250dba806e99f6218762ab6c70ea2a0b2af769d37dd948b0d95fcdbfef81ab2a8f75b08555e885ccd2ef85d4ebc6e9bf73db6c08c75d6952cafb3727db08bf41ef43ab9ed1e54dac1a0abad868e3f174ea3a838c4dfa846e5b6f377646418452ea6e1b612a372a16d962ed308a2d12b6e565dc06564c25648d266187769b5ddd9)))
(br 125
(br 160
(pk 7 18 0x7ba850e5436ed53c3d8afcb23dee2e03b5beb546d33caa9e6b67037453d95fc6a76fb5a77dc51a68f01f6c6fdb4416fe1d33381db6fb571eca3aa01d6c9333e1e0c6daba1cdafac5f300c6a48d7c3dab649e78ed8a170c4cea7117695bd90d81)
(pk 9 30 0xb9b2c3a222c2e87339a79ead2b867312b809578c76b89a5b97fac487bcd5b639237724251798f62eeabc5288c71b33cceee4aebadfc756ca3a7beadb04da837d94edf2a6fc79f7235b965189b4576b0b704479541cdc571ec83fb445756a3f96038d82ee710b1f882c136ab63a7078a20c62c17d109b56e57cc3a677ae0b8ba17fb57fd53dc91efbed0f365365a21dc19b4f7d35dd67b9c8343d430c112c5dd0a73b6f9cbcf2b4a91e88df618b69dd4391d10a9f7efc61b268fba286e5b14416fee76d869c35b86cecd70e064308563aeead4df7cdac5d933c4e2143aac5a6ab4ae74d26368ce026f72f3dc6678b8afce24dcb33d94ee335b55cf8fccf1b1d5a9f6ed2acd65f8337f5cd93a9b5da6ae78723c69ef807e9b59e1b419bed6eeb8dae873b0768747af66f62f6d63543bb46a2f9e51d71b59c4380d7bf71d50f0eceb6e24f7cdb9f31af64dfd5e7b33c8f60bedf58a1edb653a6e6773a0cc3c8abbccb118b669d9b66d6c73c6dbb876d44d60ab5af23ff))
(br 181
(pk 0 0 0x0)
(br 93
(pk 7 25 0x2aedc794dce75d2a060bff8a1673b8074f144fe931290f7dbff04b77fb9df42e43d3e3c9643bc186da220b05ce56115d67a9a72dd4c675649fcf3ec59509e71754b7571e748e5a4d9a7a6fad1560deaba2d5ed22b4186cd5e72ff62ae0d1562c8e52643f555a7ad46a819114d9a8353d69c4ee324dd436b56b05b0893f7)
(br 119
(pk 9 27 0x19e17cf512a1378c9326e7f09a5941836cdde255fe4391b6d7dea9e3d31cd92ff2c3ab7b8b1e9bda29be0eef56e43cbe57347a867fa7cdf671bef735d33e93e1ca9a9e209bde43d55e71914bda69c31530c6d38c753d9bb1252e82cbcb155b5ddbe1524da55af33fbfda82176c9b30ce9d4c49a1e367fc7a7564d21b67b9d34e3153b801841fc601a5312663b364621e19ec8a063b94c63ae8e9944593fd26df0ade487a42fc643cab299757c74cff513fc8aad3c855290690f02c18b2adad3f185c15cd5d1274fb07f59d655e5318e7f9d5a4ccfa785febc58b2afe6fa1e5d1a71be0a8185da4777ff58a0f183dad792e916afe62565456a299370772b4fb155a6cc33c8f249b382b20ff89f6a177a5dee8312a14f531589df688545cbad92adce062082a8606fb57f6d20f6c13d162b39442fae4982edf339a8ed47fda42ff18c4ee156933bc853fb3acee5d3a634e69ad92ac87ab65d2af24c5f36ff8bf8bdd8f3fd371527da4cedf0bfc6ad3b974f25695fe18b8066385d036a0197cbb8a2181f743c8b96412869db1eb72c7c47234785955bba27ce4034d5ac9342e397a6db976891)
(br 191
(pk 0 0 0x0)
(br 85
(pk 0 0 0x0)
(br 60
(pk 6 18 0x14c6795113bb96a2888de4756879e7fec500b4a1afb4d33a8a5774e7da4cdaab1749c5dcf08cdc5f2ac5086ff8b2222bb31e17)
(br 89
(pk 4 8 0x1dbf6df157987b09c0c4d04d03eb)
(br 84
(pk 5 14 0xcf4463b37f96d2863c9dcdf173cd0f1be8b2a6c850aa98acd34889327)
(pk 9 24 0xea37cc5a9444d0b8aca8bdf72a28ab2271e9a05f7dd33cde5b23acee79fb34d0d37b93edd39a72b243c2fd6a79daab0ef963fcedf62a83046f338cfa6f8bff90cee41fd8aaa822c82ef26d498435f564ab37c779b9bde23b126ff3c99de2db1d8df3717db926f6e17d06fb94f1833767a4cd357c3b2b38ca842f22fbefddae6f69057c70c12602d7156dfd80cac69f644dda47679176a6781d3c7691b48ee795dc5929e572a6f135c7a6869c05065d1742c935af72a6019d449efb6c3b5f3fca743719fd82f30be77440bbfd56f36feda0195157773de0da4d2770bfeed4b7152f8b21562b72cae0636c0d1697519eff6ba6ed23d9dcba7fec9376d71a998c78791149b6253769e869da68b2ee41406b4e17dd33ecae7910684773fef1180cda1de183fef989be878beba3ad7c578e98c484dff7126e34366b4d01bdc49ec9755672d422141f720af6a3aa98abb4f1f8a33d265f051dc792a10d3fc196e879bc9b862a631c15c7f675e29be4ef72dca644633da4d773aca706c512656227862b8c574570bbdd0d9ebb9e449f1814a82e878bb21bf8da9ee226f154dc7721e6d436c4a7f1b14a6313176469fa7)))))))))))
(br 125
(pk 7 21 0x8f0baac5845a0687110f66727b1e4c5e6ed08a3368c79a99caeed21c9ec1df4c2be79ed721c6da27719d9ffe0bf3853a276369e65453672b8ced47666c799e038ae68defb4676a571147956cf633a3cdf6b4f1567d99d1195a77aa151dc8e0c7fe3cff18b57181d229bf88a0671fd9ba2c6b957f7274d422af3b48c2a628776c3)
(br 123
(pk 7 19 0xe58f1530ac0c47c7cb9bbcc246695ed857abde937458770b841d93c9b4a4564f784c274c76db29b168f7f8fe9bfd0eadeb52506d27c5a177a5686d94788dbeb835b178ba648e6ee7368b5f6c5a1b04a2f47a2ed94463a6f20bc7beb0953ece5cdd9a7a7c65267b2527)
(br 181
(pk 0 0 0x0)
(br 119
(pk 9 23 0xe31485c7bc64acf6db65df514be292b1569fe446a544f853f7960e4321f2cee1c84c179b8a81f4d3cd9ef2098da1de6eff6b80f823b13da9e5823cb6a4a23c1ca9be887271b7d3e1cb34dea66fb7e55e27f645917e84e372d289f7185783822d1111092337fcc064a3110b49cb644c86df2181a3e6e039df4f620951121af8b2d91ab37884036f6dfc5ce36fa855bfe334a8722cf1b50a03af92a1937df51032aad6bb646acfa69a904f7f316a2770a434dc22c78ee4aa1d04534dd5901d26a788b169cc76e77887767e326ffe0e51e15ae78bd0efb2975fe49a9fe628af45a15e74d5b62dfea792a7db1fb02e261b44de9a9466e114a42e6a2d6d9b4a99dae4a36b63fe516099daedb291092fe49b6417d3488771144125ad0ee6d3392b8da4e9884a5ffe614c0d423b9264e33bc959b66a9b8a8ab379be54a4f2625174c55ec82cfb39ae680f82352d156767f8ee3be33ff487a6229030b8f66f0c0b8540ce662217fb57a8a12d2793a65ed4223d3771bfdcb312b111a78257c3567b16137fa6ea29b467e597d42220e2d43739cd28cd21b9eff6c4de2c9e5aed2558ec7a1353c442e74cab72e1b8cbfa6a23)
(pk 8 20 0xae69be751369ed5e2c826e98fb74ca6677d55926693b829a9edf6c417d337ba71dfb976cdde9f8898a677cd53c13cb0ee130ef5ceacf11288c2a583c4ab9b4098653526b9dcce55cb29eae53e89b48a098be132a3b33f97d38a4b2288ee26ab397fe09d20b2ed6b8b9ea8875e715be88544173b69558ea7705f7f9b98833a9957b7e9e6f2fb642674c753b8b2498e9bd2705441aabb078ee2b72d3737b504c24ab69156d41c133483b042ed734d2b72d4f79)))))))
(br 111
(br 122
(br 129
(pk 7 19 0x8371b3eb582c3f3dae5b37a3c47e70ad1e6a76ea7d20887e3f33de4a19b07624636fb34f3e83c75c7e79b31d4752ebef3c3e5f774d6220b1f9e4de6b4f3e91008673323e7ab417e59763bc129e3e4fdce95ae8721c2ed4bbad875cf014d87dae6f357bbe3556d063b95b35cf114877a3ae0f891e37b50a3537bc55b16e9)
(pk 9 33 0x174f124c57863f8232f81a78a795f7cdeed1db6daeff298cae647bd3178a229e8185da58202229b57f7a6d34d55b474132282f7723baccc13eaba6db6d719effc56d5cf2171f0078dce9b0b9e7145089914579b9a68a889d887b5126a1b3df2f8d487422238eab6b322dfe9f1cd74030ef1fdd2b6ff391cef46dd4db15029f1b35d77cfe6d89694dcd5366f655e41ab3774cc09a0dc2ad3ecad8d906d31f46f047544634f9c7f6af37d567dd3472a59b20cab59be97d36070dab456c2542bba8acdce71d97655b6ad175669b39330f7168e9cd4c4748e998e491a4ce6ed0d975e8faea863b153ab0dbb4def0856170707e6cab131bef567d68e0eaf447330956d5aed866a4adb3670b5c5b7288e542aab12ffa9e1b27e5c750578eba906a6ecf27cbdefba77d4b97dfe1b1c94dd6ad0a1e9c737398498a361c8ae2ccdb336da605de7b60af2b2b8edc645a18ae10f5764b8b1569a38348341b752ba18ccd3fb2cc73d68e61098abb466d065cd54f0587))
(br 98
(br 123
(pk 9 24 0x775988ef89d3ba89be98be311b08ea504c25622ad3e59b3e6e7a6f2598f81f7f95df69bd1569e9afd0cf4b96127e6c78c1b6f14f4d0f9c9b8baeb9a7fefa8b997c55f66a11347aea50f7417a8a29e6a3ae9c559e9c82b3615c90b02d722e5291d5d1f4a93e5c891b363a6f0966731e97b0b61ebe30b92fe0c2585be55bba0bed07276e4b360dca2bef85ccffb335878c9ba7ce59eb3df5e997b7695b065048721f379c3b6fa1cc95ca5308ebd6a12aca4417699a9befa5ce3c9862cf3ca906cd123599bf34acaea6e8baabce5ee845f4c9ba086fdd97b1dc94ab1087d9a5a95e174d8f348f96fb6d9167dc3443b95945d62d98308a2b4dbeb3714c2c905a6cea125ff6818bddf33708ee558a83fce214bc313645ad942208abd336469c4d2f63957f6f8f1a175176e5a11dc56ada5d06214dd57f135b2453287b9a23aeb855fdd628255e269b392228aa5f4113)
(br 147
(pk 0 0 0x0)
(br 101
(pk 5 17 0x5ce7a19727943a2db59ba7d25f173f416438373ab584e68725)
(br 129
(pk 7 24 0x765108a9f99c22a6eae721a60c7f19e9ed80693f7195969110bc513f88a1f8e8aca25eda0fdbeb0ba772d5aeaeeb9c3bd24aad8eabe13fcf2857b18ba76175738896a1c169e1db781db3e3d0e5f114722b1ddd585365592b5)
(br 125
(pk 8 26 0xb9537d6622c2e5467314388bfb7d5ba974ab419064464b721fc6345f6a1559f70343d90fa6b98abfa09f585488dbd975d601a0bdddf4cf1b3508f16aea3abd585a6a3118e5ef915ceed37db71e0fe2b45842afb735685db6e73cbea0cf3871757e9e0baeb4f76a3f4107b56d762107b794fc2ee74189865479a9424d09a0ccb570ea572a5f22ca30edb9b8575f6d87b60b5dbe17307e8f9069bb05cedf0bbee28e6fad77891187d0e83107425eda097445294d85a61a17769eae50c7ec8541539f4ecf4fd3734d310aaac2d67fd1ac55c2bdd3f99e530ee739e0d8b0c6a35123e5a8957fb0a9e5a67c7b5c8f16ab873f18335d485a72eb43eff514791f37fa35c514c31be5a9b873b)
(pk 8 22 0x2b1cc3d8ad5fd5dfe79690837aeaa74467df0af6920d5633b6f64df6979cf348eb9e26515dd433ab5915a6cf2d5ce53cd4421f6f8f55cf233b495d827b0d49424367ef996511570cdf52e7d71cc39aae9ef13a826f52e6db53b28b495e6e3519e7f6bc1a6e419d84db2e741a09a7e536c9930cf2a7a6ecf0fee5f7416ef8a53733a0c7b9e59456bb10d12bbabe9069c6865d5c1a9fa0c56e63b9a4afa6acce559cb814d3516db7d41ba720d111b98afeca9dd789e91))))))
(br 82
(br 123
(pk 7 24 0x2a21a2c50ebfe871c9745af32b26ff4c30c9bddc7ae3c90ad28e59515be8561b659ecf33097b5ddbefac5d99bd8f82b922b38c8548ab62c972a072efa666849260b611b0e5f58a43dd427f09573d9579261fa20b0db59f7a6216c9bd974ab308acb898c25595bb6e730c396569b2e390d90f2eb245b289500c4e0c756ed649e9e6c515b8d560b3a9062662f35e9bc836b9)
(br 129
(pk 5 12 0x7dfabdc7415d41de4c79261b3c5a83f0641ab6e59a88222796f647ab7374bf613d)
(br 125
(pk 8 25 0x29ac586c53397376887bb7ba4b9ad992621e72d69ecc8742ed24cd5d4f4dc6a1350b04740a868b35ca2117cee51d34bdb648e8e59ae31dcce1cb52f6879479615d72870a7eea2acaedf0559aea9f9a86cab76d173419bd9e44cee9cd3743108eed65ca1f290195924c16c2ba12e7f4dd1c64462760fa29fbb4a287804936f286cc4be68ee1c22a84937a6c5109e5b29fb4ddf2cd560739977c400d5ca9cbcf0f6e707bfad90a687c87926d752ff1e62ed13068188267297a6db6cfa1dfe49aef0678bc8f28697297fbccbdba83ad0d13541d986ae78b15136bab50e2d882316cfbd373be99ca3cadb7f9e9a924db27959f74cf7d159b82a86fad7a25f2ac2a796b99f1965ed85e2732ea0cec374f)
(pk 9 31 0x53be4559c337b4dd6d8260450ad3df19f1d9594fc44d3c612526f6b313d834eeb924990d5b15c4c9316e5e8834e43c24429ba52b353fcc0f854be282a5bca29f45e4973b82bcd5b2adff8934b8d8062d8ec934dd6c88949e4771fdfec5ee8e61aba974ab2ccd5aecdee9dda78ab733d0af4f9bb9267ab2498453c88fa61a7c4e792bb8ee8353de9b3c15ed5ce4988f18313bd5e9f9bc23a159a454fcac8afc69ba49ec82b2ab21f471637b1d65d424ba0c88c244d2aca1e34fdb2e9c453562ecc03dd08b4f34a1e5d530ea7a3ba0c3e03158c5ff447518b4b5cec67c8b77445b22bf3cdc0205f5edd7253f01957666f643cba49b16d5e2233888577457d94df141f01b7ca2111bd95a7b64834ab07e7e9700e0dcedb570d32a5669c529ef202950f62b62bbafb37004f68b6dae55b6444ba156f6793b08a2afa7911016b9dc4c1735c67a02ee820f24dcf60e8454f6f333493d34a7a99753f09598452874d0d39bde4843f8ed39bc24c7f16648542cdd2ccf114a89140ca3abc9308a1d07e841f4f69bb2e34cab6b99ae6e76979a6e977df379aa6e62c8a0f1469bc634ca9de1c78f153df4365ee8b1542b31463adb6a086cab5988a6e97b0a721dc13a3855a87))))
(pk 9 29 0x3a89f430af023ab556d0614ff7521f1942aee590f976f8895789f85559bd9722afa70165c8a21ebd9ac783b5cc3b089f37b498bdd69dc942cbf82f2f87c7ab2290f23fd321e821b2d3b5246937523d9e6a83612addaf102f1fff9236f6bf30a9e97c58d91840b4ca3f65595c9362ddb2ea12f6f33b49a050781bad137b9717c7daee500ddc884d625eda5b6f334c5654ab1363c771bda7cb911ee828b8cae22c786dd4879bdcbbcc51972a5ed841649ab50e225c8e5bef48f5d02b5acd7d99b85daa253365572e5ede6df3349a5d05c6d1c8f53c364f82f357908a0b4fc9715c452acffee83f0df88d7c55ae857345ede9dd796cc782815ffe637e847aeaafe3c74d6699c8343119ead9e533d350acdcab77415fcf1e1b75f1824caa5e3db2db7fb7b0f53737b6c560afb9ee9c9bb51b925e1b5c2f045a272ad43805e0542db53c93a21b017afbd57f569d6d35abc1e9dd173a1c2f419286d5a05e1b789140bfe9bc7b3f74e67897510476989bd3f0aceddd47bcae43d753ac24a82f2adda773b25f2e4fb1b47c9))))
(br 171
(br 164
(pk 9 27 0xfaa247104da8775a6dcb0584dfee2cabca17590d0a6a5323e5cc1b7058144f8c4b983060a1337c7982471fda50e4a2d3782cce412766ee2860db8ea9b971dc78d42945bcb3196685b1d6c50eafe11e75f523250c8fe559521fac165f333167221e672f9d68e39733af643174de3199127c97773663950adcaff3a4ad77584c233719b4fd05e718cc2bd2ed64e3194dcd30852bd1d1c88d1628538cd33126e6d4fc266aafe599133867ba4db165f099f6dc43d8b305eabf99ecd374323305f8fc0bcf5dd339281465d66aba056686429897a9fbadccfa9b849284d1c2a6bb991dbc499833709939f49f475b133b3433227d372cf0740a65509740b76db918aeead94e67b99bc6d47d9d51ab2e14d3ab651e2774eb30443ff754c50b4b854dd2eda4a748db2ad8ca1ce604c58647218e260b3d10fd6499d406cc479d4d8076424d1d7cb7012d11c2014791d6e872dd3a16bf)
(br 184
(br 181
(pk 5 15 0x75a382c25281988b542676b95c162b208274abbbd324d420b2ad4fdf1d44c9f011105)
(br 96
(pk 8 26 0x37ca566165d54547ab9499dae5327b5d89d8b2e05b35b2fb6bbeb14ae7f1a6949da3822af9cbdb3424ba01d2d054f4df8c3aaac649b9989f0cb5dbe332bb526d4f649ab98c1b31dc192e2ba3e6c324471e9a22175f1cdb4d06dc359b110ae321159ad2bb5142ed713cb8ee3ccdb73652e5f732ddb53746b331320d373155f160593b426a1974c474275f789cce982d6fc7d6629f6a42136a6c0d375986467331b4e7451062bc32c904c042f4dce621fa62d7f0b70bf8cce443327d5)
(pk 9 23 0x5f85cae7ac56b274cb70c95cbf64fd96fb10593e4a476138d3f53d3bd600c64e604a2d5369cc8e1962e5c67399293e6b3a6972adaad723b099897fb00fd2b81635df5f9b247750537d0382577682f4d3639a6c4cc3263d7cfb29cb9d30efe91e930af059abd1d457df4f8537a02d34ae74c949f7d198c8ea3d49a84e9a0d370c9acd416ce7dd737cea6fa3e1116354e81059134d3edf5762b6fa9ebbb142f1e4ada6088e4bc647fd17cecd48f6d53c4e47afcc902751127facb762ca78cb627d9bb2467cce1eddc676b306da64998ce7f0855628e7748e01a9a74d405166f335bfce2993ead99f4a2598bbec782c26732469fd2099169b1153cce316909b5da6174bbec6ad638c63c33c5253a6213ebcc089c7189a0d66a792b55e60c811994da4ceade71ae06fa6c51df633e027f1299f1611d656922daec5a9eed013382dcc4593eae22f089)))
(br 200
(br 86
(pk 8 24 0xd978d1e0579cb559abfc6eb043f54abaedc39519b92851ea7c31c8b471c68b13b6576aec179ebc4aeacbba0b1d76ed4d5c51abc6f12b8ae4e4fbbb4f57f11e1536fa8319304be1971ba8558529bbafaa2276ca0d8a394eb05a6854326a5f77422bdd53642dce8702516aaed23112b8d30bc16ed2ec76512b1e0ac7a38a2c5569b442a66f2b82c94029f6af1123e0802f9ba29f23d7f23c699166e0ad16f66a95349b6c90aec6e4dee3d5fc479bc1a765c03841d68b5d7622a79acb817979bb7d5fdcb617682dd69d162bf0aca2ae0bdacbba2772c72eb2ddaa8e7dbb4193e5f82d8ac29d5d)
(pk 9 34 0x55be22d70113299bc729b1bd3e3227758275544a4bf0586abb44ec22fdcc8e8fa21909cd8ab296a91de984d1f60f11c5d76d04118cb2e62a5f64c55116a3d848e09d59d1e2251ed7088e3d5dd622097a78afc563e89c2c14dedc04915a62b7d8cb27b3597b79a7c4e0444ded06d71d9b58ad5e1a6afe274dc094dd39ab14da8313ede50afce936ba1147d9b50c7b7fd915edc0c63c7621a2d7739b58ad9130db3a27f06ecd917149ab142ebb3d3923a8f1cb05d3a0cbae7368897d2e32247c69d62be9d4e982d6e272ef581315e171d8068893e4e916156bcdc216d1dfd38df1196e97f38ebf8d3a11ac846bffd6c95660c192fe12d79b288656d6f85f14d35c62f6f55fce3228d597d8a29a974d8c8041793ea855b24b8afe253cac7abf9e26acd48fc501734385))
(pk 9 24 0x176d8f5d9d9f1c789c458d393e316cf54471304e9a22cc5aceed3760fd67b11c954f768a6b7137304debcc5deb2674dce6de59810cd375f80b2aa46d35416251f44c19d1a8978cea0b154dce31896236f6ba6f1e64812cd3e1302f667baa0b8938cde379eeab16c2392cc095e888e3b90bc7a9f660b0109afca2a4eb2dd7e8f2922dc6e688c6f0c47675d9a39296ea53a4f80c39441b5e71e7a0b1cb09d3a24f97e88c5747254dcd5022b874321362cd84e13893e898eb62c27c63156a382432f4124773985cccee9824f53e0ca889ceac26ae2cb42aeb574394f154392a94d84fd98114a8b16736b8cdbcd5399482c2602c55ff2c699abe66d62ce984c165d98221e3218a2f54a39e1ec74fe6b2da3699fd1aa197a5f353edbc788f099b56f47c447f19386aa778eeca39e195689cb4a219cdbaa8f2885e15b1ca3e2e710f9b5d5a199b1a618a863c165f5b9a68cb9dd6ea479f755e69bc5054c43237f5de0c7b155b4dc31133a64ae723c5d5c3ce885e3c136ed72c767629aac513bb577675b52881734385))))
(br 125
(pk 0 0 0x0)
(br 129
(pk 8 30 0xf416ea28a792fb7c144e1b66c9ba78666d9d3d29e144754fa94ea29f93e29f877724ea4a9a778e785c095b4f92619f1a1e889d7194cf75475a7dbb0890ef64320cb575833397ca74d1f9e1f018ac7735a7e2536a38f53e793c78c1f83024125f3569906bac379e3a9d99e0189190280d0e6ec15ed4639f455fc3bdb0fb9c2a8405cf76b9e69c2d2d9be8ec16499ddd11330af48760561ef377542bbb5ccdce673c91c729f0da249e1c37cdadb6493d9aabf99cf3473c3e25d56093ee7418ec17ab4a78cae89f3ea3eb25d8cc9fd933cf27a2b018ee835691c9444d58f23ba8e286d43a3e11308e1163c662ffa62287250186614339f88e9f3569eb7121905e3b350ef8dd6c36638c8ee59ad4f3575b04eaada28327c767a196f)
(br 101
(br 122
(pk 6 18 0x6b831304f3c77150bacc869853e3d731a64fa57362d36a79db92db198c28e834be97474aff60a6703956d769)
(br 175
(pk 6 21 0x7dffd535b961b2b6bba7c54b3791e71464ea9c9aa0b6e299e31e224f97c16ed0d9abdd3311e662613e058a795706f1667958594aff47e88158b730554df6b477)
(br 157
(pk 4 10 0x9f177333c4d5a4a22c255b5c0e67)
(br 86
(pk 7 28 0x6f238cc83050ba0a546395ff415bb24ccde49ea8555c6db55e245a784da46db24cde0b4ebcd5a672aee8c5770fb9422bcb4c095b271e8d9cbf10ca0456ad8c70d90f19de89f54de071a63fdbbb48ec92e82cea4995ce423db53a47e491c060a17d5012be288ebbb35dd629f5e4f40eed4787d4fc588ffe87a26fbee1)
(br 186
(br 181
(pk 5 16 0x3ac4cd1c2b6e698ac0e3ba0c4e1762c479d2ac45ae67)
(br 119
(pk 8 26 0x4f8154da82d3488e744ea7e69dcb11f1474c96f09b16070d31580e751c6d3ea3eb211fc6399dee80a1e675b5a64709b16f4339e93e1310965257d86ddd76adb48ebb1ab0bb5cc49d7dcf26c9c3d69b5906d1c4ea7b98726c413678d37a726f2a6fa5fd924999c4f91111bc9f44ed3444e6ac82a940e174af01aece984d534869bc6208bd7d0e44d535f6075d91db42b93c634c734fb70551cd325138d301fa235a4e97c3cc192b38da4ed71eb991c6d9deec2f8a3799d3a223719a685419bc958be222eea3a718459de95fe3c1b35d74f17ae315e11c6ce353c909436171597f25368e8e444cef156429ce89feed3c31c72afe29a29d3c8f0a261fc55a099c94f21f6db254f47db9986723be9f706d721a3badf6c94449fff)
(pk 8 26 0x3bb6916fb359e55abb6dc1bfd8fc45508845b398daa4ebf49f471b55c73b733867d6e01c9368af1ec59511cda1f35a3ca5fe6734f7d4f25c28e62e151b4549f6d829efd2b6944e5594c537d3b99c4c830eef4133695cabfd851ed899ccc15b6911be8fe15e596ee999db6368a9c928a706099568b0d9cb0aa38ad064a239dce9be86cbe6623ad3e2c1e95338cdb71f3a6d81067d8b0bc786d6edf05769cffc022bcea7f3c6722d7)))
(pk 6 24 0xe9e780d1d2bfdab603728cabb4ba3a132b955b9a623f685c7718717062dceecf41b5869a3ce81c2b0ba5d8b4181ce69b27052adae67))))))
(pk 0 0 0x0))))))))
(br 131
(br 126
(br 162
(pk 8 33 0x12e05571c9743ff5807ce9f8da36226a43c8ea1021872d2a84f862a82ab90e5b51453220fae84f0ff2e3d90e76092c4da940ac29af190f77ec2d7378488b5781c36bea509ad5ce7a3da1c2dc6e70da7e0fc343957bd325cb9c44ae7073514c9acd78849acf911d68bccff392e8b63ba6fdc4743439a8b101c47dc721df386d7c256d097d1da7e2d88857ce6f0fea80a03d900e6c8781fb7f26bba7f9c83e1d25dd4baa4d92187e2af6c8f8a55624a2d16cbe6a366cba9b2ba4e51314aea3188ed8fd450ffe1c463ea7053a5ee73d2f6ea26895b4befa061ebddd4589bd8444da115e2a28882ce42c61cbe134eefbfe36ea8eaa47b9343a3a938846e06d0dd4a76a87c4e3bddc2c719211db55771625382d444ef12979)
(br 99
(pk 7 24 0x6ba83c623564580dac95445b69bfd1853c31b85042947b3e3cf4f4e07d465d059561abb94d67fc1ec87a5e6a43ae929cfe51ed9ee4b638863e5615bd367c114a37fd63d82db61fec713bdcbe7a193b8b73b89ead8c43edf0195c2d792394954da77f0cbe5bbaf34244edb87)
(pk 9 30 0x1bc7fff36d2f1ac83d9ff65f4cad5ef71fdc4e99ffb7a41fc3c06bb9d7ca75d6dae1c4efedbe870fb53f1bc9f49ac21d8f2c2d76ffd5718a76033c8ee9769a21fda548a4afce62bd34d88b7f26c64c9269c5776fb5e185ff4c163734b54dfccaee4ebdf61eada887f6fb9545ae9788b496857f6e735901c78a4568e8738c44d5eb693a60b2af6bc307c7737eada5e3fa3caadb6fb94da7ad77f9e4a453d255e87699e6868ddb72107f1ec5aa2a33fc7f7d6d81cf2ae13c0c243b32c8e0b4ee79517d9587fcd0b5a60683bfbc380f93c473b9b5ae33e5aefda50e1281b0cb7055dd9275091fc21d936b7c06b5651bfdca714bdb66d0f81ca36be93ab19f28958e262f334c3a9ca429d1bac0e33e6d359d2ff43b6d5528292513b6e50e77f6e51dc43bdcee032f95584b4fb1ddb43bcbc6d071535ee5f58ed5ef1b88c7f397eadb726ab6928b7e92f5dd4e29e7094ecbe16b7f7380dae558729df68c2565fdf4fea2e71dc3bbcc843b738ef773c8424aa483453b629af8a7558a756fbf09142fa5a7594eaae709d8851a1e5bafa43b12fd52ab6bd1b)))
(br 122
(br 104
(pk 7 17 0x3c58b0643c1f2110fd9f317940ffb910f9b06f2421b742b08ce3141388adf5ca9b5baad82341a51bd0631d6eb94e29b10aaf0f5d53683a79429b41a9edec108dffe6fdbfa8f15dc9429448ffc11c1a1ce731c1f10c307d23690d884caadec90c424a41929fdb3edb1c5a61b4d94e77)
(br 98
(pk 8 23 0xd8f195dfed2792f87fefc72cb4ec1fd743647e92f82dc42b5ec0de5fc56714a8705b775d89a6f7da3c7657a33acc756c97f381b1fda4f2fffa08e9196ae8773a8c947de3472fab6aa0f8afbe47beaee97b9c4494f27aada1fbf0c75fa783638de845eb3c71444210fcb40e2ec7bbf0ffa471f71a7bfa794f31c2ee7f2d11167d28b96eb7c65b488e9542a7c31e9a618eaf29b6a3d1efb3e329b5e22d571fdce1b7723cfd56c2bbba46d515ffc4d355ee5d1daeee73ff8cfffa0b7e8fd081ff7350daf9ef0e0c4341b62a675649eef4cd6aa789)
(pk 9 31 0x1c7a416473ab0aefbc6706b57b34729f9b3cb509b294e747c19ee1b21fd39060fc32ad3f72e8234c7b5cda9fb6caa4a50415b37dde9cb06d28934b785383a1ba75f26ca31d8f3d60b3a8035ee713aa5e15e4beb18e5ece2c231e585649a74cbaf4e30b0977ff4175f4d8afcfbea10da4a5a118e50faee93641c6dfd0b8ecaa6fab877d69b1b2aaf21fffc7d5d349d909be08f9ddd8f1ee97efbfc796d36cdac1a1f2faee08dced32bc1715575ee032579b5df66979ee47bb7cb61d5b1765d6aaeff546397fa1e0cee49b03aaeba562a977418f8f118e4df758b9be420bb7fb907cd5b4bbb0e9e29e53e5e221ef49e865628fe1f56dfe5614c7e185066c558ea3fbe3d0b7590c5d066f6d4251f2fa9e2ff7edfcaa123fb6c367972bfc3ca573b411d3f197d84f4978d955ce212af2e9684a5b4f171d65a7a12effe94f29a5e758d8fe1fd2ea8211b11d28ad4f14e1a3cec759fd3f2f8ea5d65fe9ed64fa360b06cbe792e9069a968d52a184e9c9)))
(br 98
(br 123
(pk 8 22 0x30aebc9ee7afa6f6103bba3e6d34125bb41bfc26959695c7c7f2ba1dabdf50db5311a3cd5eb74599a8fa3e31287caed30425208f8c2e576af5197543ce3d0b546efdb2be9b60d7c7d96a8d0c4bf5abc1d90aee33e3fabfbfca4505df9d5f4dbd6aa1692bdd5b73f2b6c3b7d15a19b694bb10976ee25ff1760c25e33db7175060bef94d0e2be77115ffadd38a0b50aa5bf58b9aa0db6c29b2c74a52d5e361d877c6df72becaa109b5ca978b4945c1bfa159ea5f0620d2d1837ce3d12d1c314306eebec4275bdd74217122c1bdbbbd5)
(br 101
(pk 5 14 0x43d2f21cd3c87fb15f6da6b7dca2b87f2b6936f979c2bbdfa6d9eb520f0fb9b45f1b)
(br 119
(pk 8 23 0x3e9f5b48b2989f2f3a6435e23ecbf9636d21965a31cfb1ef71b619efce0d836aa86f718e8f3b38d2f3f863a18b5b69403993d71e292fa3d2f7a1b2534d6cfa5a759d6a6191e1f7d14c32f81d46eeec992f743e70c7693ea95d8b494de2b79a783e3c54fd6c5ee222c58791e7f629160fd19e24a8f3ef583abba6c62a2fb23cec44acf78629f3c19f672cfe32876d256f30879c5f2d56d4651cbc074be0c6fbb09677be41a54371)
(br 222
(pk 7 26 0xad9ac31dbecb285c136c7830ef5d463162a84526a370fe834a25112b3683e1715b5c1f6a6d0e821278ac9462d7739b64673aa9ce83bb9df80adf0b8f8c41f2c5bf8567f48c21bb9578d460fb5154ee3cfa27aee871da858af336b5caaa325e514f6cee49464c7a1d5b354306ea0c57a09eedec83f107cb4be9b1e2d376494a5b17589b5ca14d91b8e69e71db8d9171b)
(pk 9 26 0x33ed713c535b4a3f85c8344e31c31f7c650fed22583fa18eadb4c0dffa5ed25a09c1d7c5706d7de84d5197ca42bddfb50fe2fbd3b1fc56eb43a0685aaed72d58ae8b1ebc8279d910efbf211b65a3f8ca620fefa5ba42d15e522905cd73b2169e728886b669290bd183dbea51487f57616baee77eb567d1f206911766233ea0d0895857b7210516669e2f5771414bd0e5a6dcbec5bce6ca6d233c8c5e6a27d3b298fe1895afc18942e41ebb7dcaa316b5f707cae3df7cae74dbf82dd6d34f2c7835d9eed4aad75b929c4db0c0854e901ef6274f49fd468629790aae23feb20e384822111830aa1b9d2d67bf43fab37dac842a47df7e7f519ea1b4c43223f82be9e836f9ee5fc832987642a2ee842cdc92ca2b3b6084ae7d3b20f64656af38fbadb7a7f20c8992e2a3107ae7914cec0b9fc42fab0af29ab92fe315da7df821efc86b505706beb4d20c89383ff7ea3d26fc3f7107df82f4f436ff59c653caaf5d6a32d177d2a34316b58f)))))
(br 82
(br 123
(pk 6 12 0x97c90bc271158ded43b25330aac3b6fe30abff3883a9f87c962af0c196e71f4c52361cb5)
(pk 9 27 0x1fe6fa8a7e6f7a6072e9ae221414baadb13d74e22b3429084e5f3d02ec81ce286795dd8437b61a16f9eb8ce25dc9a794fee94669d76a2dd9703a84276a6f2ea983fa9e4173c18ae38c84954f5dcbe3e2ea937d4f22852ba72c25de8c067d29ff1dd0616d4fe52d59162b4387cf2538425aa31eb7b28da928a6184e4872b74f54f1b3089e0c977888a9e5f0ba238a8cf50f0ab64915e6396cb15c65f3c845252d0dd09b20a68e8e489c6bb6433936708885377c7a4d1ea1eea0f6db53da6957b9607738d4107f0677e070deca46d287ae3660c0e81a942d3b8765f2981e8c837503e5a3f86f7c2781079694fe747911b25f18a462b1cc1b15e63b94f51928ee559112ef8623926b6c268d9499669116a0ae0fae2b2fbedf42d11a30af8c3615b525fb61ff4843be8b0aba79286d466a51f2f942fb8a793845a50dc6dc7ac90850cff274188fb96ea67bb48d8f4c73e95506ad9e83863add53d6e5d6fb89df81d29ce16a0fe8a4f4ab2f88b6de999a06279da8c8315a529e7a838629df25e861f3e9d92b7d543b2f68fd21115b8c2f18bf42be77a686226f6fa8c95c43f8ec52abca0b48487a506a301cfee53b85d5))
(pk 9 23 0x7d7a0743a3cde3738c6feb273ea1a0d087a34a8641ad4212543d25151b7c372981c9425ee3ffa315b53d7d3f8940f85e272d4415be533c9e81f2453f4bc52ecd1fca7836affd2b8d0da8d63c6e35bb3d43c4a354bd0681d4218e25853c6cd436a7233de169a55e07508972fd62a9e29584abd429fb62db3d4b8af1aeaf157e8b2a9a3831f8c9621a5171591ed5ff47753c22df43c2d3f946166cbd03887e937c4ed4cd0ae22ac55a36c4bd8c7738ed85f6eb017eb47e334a906ff44ea7856f46ce59292f1596a8c19484ec7a282a2916cd1186279081c9444daf3729a636d18e5ac85577206df188b8152c473bb88e287ce51876e2369dcfe5123cffa47d8ac95a59a4245b25ce64c311788c756d49f4e58fb4a5a3bf58f35b1e4652b3ac568e51bfd486dfa239d8ade8d872528f256c9f5cad347f3d56c791ec566c4ecee619dccbf59c69faa6a9f5e89)))))
(br 123
(br 126
(br 108
(pk 7 17 0x7f9066fa567b88960e6d5c41b6bc9477720d4896467997f0e51c33ccee4d89657f32a7f928a9e4ac79b3d0dbc6f26b650e9715be92c08ab1ee48e4a454195d04b8ac7195ddb68715a88a94b7f268d34b14a1d6c3ed578dcb1295b709a07092a9438ad5fc1f97dda2d3c84deb1dc96d9184a9e4fbfa874fddb6e293c8eede360d8f3efc83436a39b16b5)
(br 104
(pk 8 30 0x57ff439a6b1df63b162c5430755b0b723588d622795954d914d50bd325adc955c7c29a560275195c7189a6fb0acec838f0f6b77d2aff8b1074d62e743c41e38db3e036f6a4158fbf604a47d1e5500c84455b99629c2b833a8c4065551b08b156dcefa860ef720f83e2b16295b63b0ac2b83ff7390f4783eaa3681f95949090ca6de4605fdb8b1fb5ba4bfea34301075cf9e23d4b0952dd1ecf4343b6cbe52551d5b41d0f81faac8797ec9611536c8a21a223caa88da94919087c058a87e50aa3c536295849bc3e028721d6edb15c215a1e77)
(br 100
(pk 8 23 0x1eadc4da2615230f1f4e51a6c8a1ef1aac76cf1ab456c66d8a793d6c89a6f7c6871e46d84e453610db550ffe1cb89f6327fbcdee4a32df4dbcf5dc58a183b061e70f0a8c7687297b9c5aa3e510647db652a330b9c32db4a38fd3ace3aa87699dacf39697a8ca83f858a76eed1b68dbfb14f5cbe33b59ef28320f09f46c498a14fee69ff9287cc5d5610c8b50c1ba251229fe7f02714959e86a2d58306d48d583169eac75b8947cb7cf29f3152b05a7db89a839f36db68229936e3e636e13cd498af35b9621b9f8efc1786dc736718c9a629e8cf5d6d42aa1115caff51bea0c6dd50ab88ed9e6ab78f)
(pk 8 27 0x4d99ea66f2adbfa3c3629f08f254d3168ed0c38cacdf1c63ee23b94f9b7f2101dca367c5a7139537d05be2298af6c4775f9d4a8bf18e4bed0a94dbeff7287d0caa31cebb23a82bdf9bce488d3f7f9e99c68ca3a10ac1c71ed14f652857152fd0f8dcb2af1ce13bf184a8fefb0fbb5b5ce3b12a90aaaa1c6c7167c7db8a76e8f32aa3013d158b5abd6e97cbf47b50ff4a0f54caa3fc436fff30fa8a1d0c4d379745ff886cda42750afb77b97c0e6a2295638c564b5dfa1cabc7275b7c29fa0faddd07b9ed8928a8531f6f83f174d59d4f2dfdc5b21b4fedc0e021cb52dfb5ee43c25f0b))))
(br 161
(pk 9 28 0x61e27b35bf9a6c52a8c4b751175dc27f28ee72dee67c3ba2c432d1dc958b18962ff05c7c4a13db367e94953c97eff2dceaf0949370c3e4dc0d07cfe5ab15d1629cd76be9876c7197827c32b857532d152ed36db4ae71fc1fd51312a1ddc1c5d3a98fe5ad55dcd59f4bda822b12d59c79a1f0af3badf4bf330b495da74c6518ead8c48b738fe3b82f0df576d52955fb0c70568bd71d8b43f4c6a928579d5bbad5ede390922c5a0726c4dcec9020192c19a9c62b6958b75adca53f2b3e574372c413d0e3a2e55da5e5494a30cb4b7250fe1134eeb434ae39eb96575bb789be3870de5375a5698bf6a168832d3351453ad5a7ee30acfea9fed5259b12b4c530e6abe05aba51d5b743aeee519f1fdce831dc3e265d8ee6ac7e1f5dc875521c194be92f684b2f7689e871d87d8aff7dd64155393653aa25b436e7edca33edb15b6d434b8984bfefc5b607353ab340ce3e743897fcdb710f40d6384c1d38bc8de1205cb41cde782ecf1c671531d419e3eb610b57ca89771c92dd2f6af74ddafa29d560ae7b1686fb062a6aeb507ca4aed38f)
(br 117
(pk 3 3 0x2abbad41fb)
(br 111
(pk 8 26 0xe0903b6455d60b1690d1605e8445159776e12f605a9716a60a91622e0eb67a56f8cdb2f66da2c9454ac4a4192e12f79a2d58874d19b85064d0ac45f7e6af6ce6b6cfae2a60725a56e303a7e6f6ff88ff2b046dfe7330ec2b2ad9099b6e2279d70e29f386d0ceaf3cc58ed0cab2ca3f806a43170d74a63b1f0affc5d62a1e25b74032ae51fe6616ab9284cefdbd2ef10ae48a5ffb6418acae212cae543e78421369895923744867acf0842d5773a5ecf01951d84c0eadefb7d5de2e748d85770a9d8adfe037287cb7545df866bad34138528cf2ade07308cde944843d33750acb876c91305a3b7b4273e2be897093797ebb8f9e8859e0337cac3fb9b)
(pk 8 34 0x7e6cf10f83315f3694d040dc726c2c2a2e6a7ddb817d64d8ac1ab37dc69b33ed5809a8cf8678b0ce0c267543f31e914fb69854ac2f44e2e7cf1eb6857ac9cf8a51464023c46cde81b9e6d629a63834f4834a2eaf8708a3307b6d01e598a2a410649562d2f46c70f948ab3ed0dcaeecd945eb9ccce7e33686f6dd644db786f143215b8ea85b1b79f0e3b895d7fc288ae794e1f15b147f9b33cda210129c3e6989e3f8ad4dce20a1d5c10cd936361371928e4a2054526f8e87da2aced1325c4b93362a1b5b94c66e5e1122d)))))
(br 113
(br 99
(pk 0 0 0x0)
(br 89
(pk 0 0 0x0)
(br 179
(pk 0 0 0x0)
(br 181
(pk 0 0 0x0)
(br 116
(pk 0 0 0x0)
(br 119
(br 100
(pk 4 9 0x41f1de70ca3f162be854fc7607)
(pk 9 29 0x53e7a59e09e6986e374e7381d28b429565f1386cbd9fce39be6ff9b64070c4e1b096f0879e7f5081de8666d3f06cec153d71c7746f303e14cf0c29850394edb4fc2be8a27fb04e070cbc477365614cd30ddf864f66de2225f6af0da7e3b1589c72ed717740485768a6df1571ca45367106bde32b210fcc29bfa721fd1579f361be8dcb7d14d34c33c9e9c4e4d350d2c62d1a1cb8fba33d7d188d8de0e4db495a7e157361b3b13e2c0efa5fe43e39bc53e234f1f3c8734e14e1f3b6c3671da4761b11769586287cb34a1fd38e86542a2b7a72cf59c2a844a690a683678ab9ca429e52b8edea3157ea7e79dba739583bba1934b8e5238fcc4e0b0cf33934ff839077dbbad880e96ce7a73b4e783b87e19b2ceed7127e0a7a3bfa1fc76073c99ca4af16431fda5c76db95f5b13397ce776b7bfcf2092b21913e93814aa2aa172be949d83e3276cb9eb4c1b085fecf293eeaf338dea669f1df54655a184b7f25b8ca528edb29a714c6cfae3bd0a71c88d222d83ca7da26c01a527a210f8e4fe9a70d8f4edda1446dd06cde3209eea7e4d8d37c221627aa125738b4feed2fc30d89c0e4d95a7e26430ca8c0f4f))
(pk 0 0 0x0)))))))
(br 119
(br 126
(br 117
(pk 8 23 0x5186c9296db9dca791dbe8e39e6dff87dae2b0fe2a74cf252a3a58a1b47f3bf6c432538697e33d669b33f378ec67b70ee4e15cf0ac771b73c3fe929ff21364fb7fdb854283392c573cdd155363b01f24ab4fdda4535ca5f4ab3ca7eff0f99c2a9f9d321ae38eca74a1d1829db4293f9d89a1fff018cfce01a8d8ad9867895219dcf3062a8e2c5274315bb96e83696c4be41a5975dd2b2273781ca637)
(br 96
(br 162
(pk 7 17 0x36c9b6c83f649bf2a99c53ff9e54d00cfe0dd49fe2d1f14f6caa6f6d2887e18fb168c5b6d703e70fe037d8dc8b65f162e764e292f36b6ca6cf3794a187c4d39c361f33b890bad0fed63955f46548cdad7339c592071095324a2f886cbe0fcbd8dae2fb1573a180fcc1ff7f76ac76d8c442c5389f4ac55c7433b)
(pk 9 28 0x17c5a5101fa7558bec7a629a7fa6fe6fbfc8563b1477693b0af9ddae38fa36fd89a220efc7712133c32181e8c6d7d4bdaee55192fd9f4d380caadf7d8da62789cb1edd6ce13db6a3b1c2be737d46a403b387b76b78d3292a9d8e26d2a9c7ce3108b5c7b86944aff0afecced286a3cf3ed9d45467728f88cb175a60c5a4ee2da192ac7390b16f6d736cac2298e0b1f4c3631fcc3f95b72f8a1c8c6d3cfc4cfbe0ce9eedcdec455ec26a46a3678adaf8fc862c5b72db788ada5afb23c4ca062e8e5a544ced9211ce0efa866feced248cec56a4339bdcf20f63f6f90f08a0679a93657c53121f49a8720f2fb1fb642dc97b10d7f0e4d94531c99e8fa66fe3f6b949bfb3e1dc84f1368180e531b01ca6aaa39b1b4fae5f1691da19bc5fd04ce4b735fd2c519dc45147361f9cbb2328acda39259471fdba37e88ed46d91a6fb1591724f3169eb95ac81c17954651b497ec8746cf2fb895))
(br 171
(pk 7 22 0x9b96e6dc56ed33bdcb7df7589db25f1109e5f5dd46df1f07d6e274fce33faee5f678e4aaa3c90aaf66fa8a9089bc64e31b83ef3831c40ced970b72a2d4b9dca5be1f419e624456e99c320fe49f67141992567fb4376d)
(pk 9 23 0x33c154b6ee37289d92ed4fdae2525e559dfe52e77d348c937e95f3388872a42c76953649c9c4a97e0efa4d2578cd25375bb4bdb3d923215692ff9fcc069496f36b2191157762c3eff0a76e4f3c9488855d6077688e909e4b8a561b7e6ff9b0c97b117894e21293c80c671f317cf062567cb8254ff8ef70fb5cd348cfe6f692a8252a6f4fce48683f065ff984a5f530a92bdcab9e22ed2d34fd348ca5c5521aa3e3a29ae79b388b2488cd8f19ca54038ab9424f7a7a334a8e8a28df118db929390f8cad2c50cf90f9fd1bc0e34e19cde212aa7f366b39e2bf67d116b948a99cf57b069ca59e9fabff5851f5a9a5e446a289cd3f4b40de2c25c62aa288bad06320da0c94e33f9cb76892eef46b392653eb4c1ff244e5a62e89c76e2a561c45a1bcee554d9e52d64ce9fcbb681f118dffaee212e8a857b3dee275baa6053cf693699fd377e55da1bf1418dc15c9692909c45f45432569a718e7a3b529edb82b8b6f33f8e7ff586e973b))))
(br 122
(pk 8 28 0x38f3654de2c9b23c8fff3dd920d0af7a6d5e228cac52aca6dfd90fb8de2c5111dbccbe4a391ea98bb366653f4842a7f77dca7c199ef3151b07d06bb159e44c9b43ed759764a0e4d8ac454f973ccceda433680f1ed044453e3de27a0707ee36f758ca03a98a76e88a4daac8653379dbef2e11f4ff7629563fa1baca6b757b02ed90def94c9a67aeda50c76e3a283fd3d36171dd23514a62983906b959eba53ce42a7133e6c3e29af943065643b2ff19a7dc9b7769e67460d91ebf92156298de2cf4f7210cca8cede0dcb8ac45454184c6d431587b1571f249ba789)
(br 98
(br 161
(pk 8 24 0x1c5f12a0dbcdf2ab6b166cbd9063726da625f71d86d1f6fb3a466cfe1ed95535b6b88cfe08294d5936e27fe91b4979491af8de37e7a9e6d5506d4f3b1a554ff72b69941f6fb4c695f3b853e80725536dbb8da1298ed7691ddcb1141839e9d67674cbb516f9e96814f5a61703a69b48eed7f73ca8a54e512bdcf71dfd9571c1bfaa78560c0ee78947c2e658da21a729bd36f129b8db54bba711b70636d4cabadce793ae9f9e38a9e761daac1daee4c7976338ee7f26d7c9fa3c2f23d590e796d885a1bb683ee7830b5c45fe3b3e18da2a7a7dbb933b9643d8b8e4df75ca31dc6a63d1b115b9374f3789)
(br 171
(pk 8 23 0xdf9b535d5f71552ef184f1f14d28f7ac31ce4719343fdf9c65621360c4e0afa785b2e143d530e81f9b4a4675513a7e1cd3d06565b223a689b53bb8bb927984f5d3cc56fb37e3cdfcf3f82794b7d9e4d48c7727e8dd2c41f3b0ff07ee26ca5449e835144afb3fa9e0f8fe147a76223cdc54f418efdc2ad733a7e3b6d144fe52cf07e0d4f8f6f1e87c5a13c78aedc174ab5db113a9adcbd83f11678421da98f2f9285d0641958dc7b9b2af956b854843e2279d3d1e175138c6e79a9d22ab656c42444ce9b0f9772be7)
(pk 9 26 0x5ec51df2a1deb95bd65f64a7ddd87f16233e626dffb9c313b772d7df0ef8c29f69b3d38ceccb28ddcdb3d29957be27cf117f92f677d78b5c2bcee38f26c5351f0667bc855a61083297ee5916d7a254cf79297d0b19789ee7f305373cac159e2226716cd87ff4caa3c97833b9f47f1961773e29fe551ec79747710677297a60fdb2df1380af46c2ba7bac7a6f7fc78541f3c15f3f18578a77e71f8d4f7d0d889cfd60702b7c36070fd29f47db39514fac0e1fe3c8f3b28c187f9fc287e155743748f0d99f1230fd48a51fce0d95b68422b3783f53c765267a8c7bc9c62a5ec1f9bde23b14e3d4fb71b8a295cebb6b897ede63e758ec63b8e534791e548f793687cff1bd2718ce3eadb5fe64affd1139497de8adca28686dbb8a8b10fa5e19f4ab731137eeac8da1bc5515ce25015379e0529e5ee6cf68fb8979cda7f0a65dfa3df75ba0d4553c6e62c14bf34e3bf535c1ad8e937877ee30aff0f99c9ba29c6de2b3cd153ddd5bb24537a2271e389)))
(br 82
(br 161
(pk 8 24 0x6929b963d525dd069cb29b3954e5f8b689e564d334e0b54d4f3f8690a720e3b5b79c4a076f1f4299601dbd232a6d8574fb86d1dc0adf29ca5b3e72941d3799cf6185b3f20d4f3489f1c86f771cec553f9b5534412f8b6db294a7a74c527664ddc6de319dc46713316f72a2562cee29fa56dbe1681c300615b3e539eac7074dbff4fdf40adaa2512a0fddc4a7707e1c181f03b6e29b7c7fb3a7418f69efb7758b5b8bf92f104fb426f181ca7bddc71367e6a0a99ca536f8f)
(pk 9 28 0x1b31622bb54db12b2f14ba9e09689fc44869a4c41fdcee52a2b28b179e1e57bd297b1d1e15836fed9be94a70f8ac4113dae3b88945d2e7fff725e18e912e2ce2ba53de824db3fe47067a31dc719f8b71cf3be71317c67fc7b7855897be87bb44e22add17f24baa19f8a3fecf7a6d23562a71a0c571662d9a725d3b1bd34ea2699bc28ac4f7d18a69da436c59593df71233da27636f3e3c3b973173f03b5277f9e62dbca2f7dc6771719a667f39af3ffbd6429f8b69b683b0d8bf8b3de0e8b9df671c531472df692f67a3b131b6dc17826856953c0a169fc560502a984d93441553cfeba3b69e338f9c1dda6decf6b89edb40743f45f6e710858a91f06bb9f36cf9e664d110806a413b74f79ba6d3ef5d9e67df056140629e72ca6d075be1ab71c77f35dd9e179920b78c4529dda2764b5cda672102f4fc4eba33b78479c4bbebb85b8bc50cfb4b9c1d3794e5bfdb24da030cfbe6d76b9da4a710f9b67c13c55dc5d36d3ce7527219ca88b4d64949b42bcf070c69b8b115caff0da5d8a69a463b29b8eed1136add7e0da77379164f6594fe53b3dceb753c3bc9339480d7755))
(br 161
(pk 8 22 0x2e261e8ce7f1564899c41c3956413f102ba63263cec396f1be7e1237d3c5a08adb44540e9a72a8fe7ab1d8504efe74c6ac69a06d70f99dfe0736b492a59590ed3f33d3c531d38fe70ec2c55b33be8b5b6d89543b9a74fc0eba1d1c415bf94eb0e41d8b18ef1768b4074b53d3f1b23c94db0c2575a1b8efa195b4534bd0cb4a277364a4e2fa2286ce71c48521fc628aecce170fa18ecdef5fe521b25719a0bb4ed534af1620db7b5043281976a2266cf8f8523f9c7a254f97)
(pk 8 28 0x1c73a63169678a2958e31dcb724571dfd2325bb52f6bb48b99c48dbefb74ce3c58c4577676b35be3e38c0c77a202f768ef8d9f4515406a43d7122147ab79842aa2299db6184d38b9c45db1e3cd44919db57b9c6acac8e2562285538852b2a24f08548cf1ed23b9b61a9e1bd346dd641c51ea69a7115da7a7699ce29bbdf9c6db0c4e79862f4ac9c8634f0db79e4bf08ff81c67c781d479bc3bb6b3b5c0733bcbb48fe7072db4c59fe9f66dff0de6297d3cfb4528afb152b08f15e627604fc48fff0dba653c3bb3bc5e615fc61533f1c33ab62cf89e2d536d888c595071da8afa1bf16adba61dc2b454f138ef8e9479d2151fca4d23b3782f2b2d8a3dc6e5a843bf68af19e9e155ec2e1ddb4570c6e0578ea66f3388959e5))))))
(br 183
(pk 0 0 0x0)
(br 101
(pk 0 0 0x0)
(br 125
(pk 9 28 0x7101b3cb2b6dacb0f439063736cce14e7bbf0f6eb3b1890d47c72355c8641389d6e393b575899e034e38ab6dd667d5e0dc4ecd0fadc7f4d95dabd0d4c41169abf2fe41aefc2ee543bac5a999373f0cf960df0bec3899b8c9643d3f07e19babac361315c9c66813cff3a7b14368d2b27537877c1be7beff3d33510a1cde5717835592c1edfff6b87ddf8c688f6dd15bdb738829fd18cb3337c6fa213918f2efc9ccf29fb6c59736dbee710a347b9b1cbefc9b030f6fa17c226c9b534f6fe0348c2efd89d9e263cc4df6dfc2e9fa594c5d0c4411f8314b5145bf36543c5dfcda46031f5d85d9ee243862422a6b1a798a2666a6f2793f2a6714fc50ecf3b82f860ad16f9dfb8c21bd4c565ea3585ac883f64ff16eb353cd84b47d576f96551a1f9667b96210fa5e3d85c1783e77ee271e8fe8751585f6fadae3af82bfba1cd9556e1b9b4a377e22eb5d85df4373689a9e6fed)
(br 111
(br 126
(pk 7 27 0x33ddfa5daeed3d7fffc1aee5edc634ea1483c9edbfba907e62a4194c8a3fc8a4d09c27839b1b30d34e6715c2152f9ebb52c759f81f6d9ebbaeae5678eef14fc01ecbba3bb95d6255e1191c67f3cb7d9e789517d9262e7615dd3f6af2b20e6f21a0c9641e4912dd0384f92ba71a5dfea3114966f4ff48071514dd929bb7d30544f92d415354b10b1584bee5b35e622a84f40e37)
(br 122
(pk 8 32 0x39645d3cba1579258662e1f5dc763e65b9d3633e5f34de621339479e3fb8e9e26159bbbe150efebccf2e31dd063f9f75c23026e343d9af119bfda8baabc1db3ca7be1fb5780fca7e7efa6cced721eab07f17ee435199764269827f496bbefbfdabcab1dcded3754283328d4268333e294f2ac3ebba0f162b29ea148ca794f1f31306863b3e2ff69bc4465629dab07c375ce2b750d394f338fe6b360ff4f6ce2c176bf72199a9de18134353c42c5bfeecfb3bf741f1b385da261dc854f728abfe5c3533b6485ce3b0ab4db9c877ddd6da8cbb2a1362edd25c74e9e3f8ae9)
(br 171
(pk 8 20 0xa45653f298edae7f6dc9c6d37bf139aed5e2712ee285d48316904a7ef863e67f51444a2a43fe9a6b9d9c7ce3e20c7cee1fc58cb82b263bf9e9f9c4acb0eb8ecd7832f8ee8c4425d1ffb08b34d56a4fb1343f9082b16a3c62bb5116442b111df383e52f376ac6ac06511362aca2b8ad0622c26af367a8b397718d185f1f6b99cd4ef3635cfe5fd21da7e3100d485d76d5e5195cbe53b9f252e0bb8bba3bb495)
(br 99
(pk 5 10 0x53dd3e68764e53e7e6fe28559cde3dd3d567575899cefca83f28d9fd3998a39b7111)
(br 82
(pk 8 27 0x7a2af8b509c4ba1db342bb4ea22c215e34c116103d14bab899b653916672f94d18a34f3c8ee7562d2e55e253d465189f3844a39f956ff1df49445edb28338bc5a5ce7f151dd6e9994f5097c13c2ed04c8b9ce2f15ba7562fba02a4d783cce897c2651df4b90f76a854c14d3d5cea336c889c585c64e6169a1d93410798bd2d957f13888e22089a75158a8d589d5fd6eb64ccdfe7788a65e3bddc518513b78ae1dc19bdbf8a2967add076ab19a7ecd29e4e11467062fa5f08ac8af8e899e771cefa17fc7941e28626b9d9651587ffba4fbe6422ba9e53e0dd399dc67f95866ac9c43ba30df3f97d2eae72e92a51f399a2109a9ee33381c26ab22b1e45749bfce5183cfc9)
(pk 8 23 0x313fbc549e7ed5c56276cc19f6423d919dfa9e3e292bf2842575ddd3820f34de633e796afdf33b8c1fe7efb1c7df8fefad727fe229b4ca3dd06eabaee547715e8c4bcdf2aafce15ca9689f95d761f05a799d447f13b9c43a40845d5d9a1f5dde6bb7109f9fc3725f447a774f09bc63a8afb679289d96513db3063d516f9bfc60a7153c0e729775057069119514c579cbb876568c3f8ae91460769abae76d9b22bda44e0de0c27a2df9e09b06f109a756fbbad91b99fce78b88a2dfcdf269b57b64ffc45729f1876e20dd05f9c772a3ce0c7c6fd2834570ade5ca1f0b99c57df69c5))))))
(pk 8 30 0x4186e02c1cd8379b335d3a71b99b41eeb0f6ab112dd4c90a6f655b0f2378d0c1b941156d20f9e74e0a4e13a9da9072e13a18a34dae82b6286565439ed97db269e138efcaecf0fe86aa4e0a22d888b1a3303911a8ae329f46d6405275084d2e0646a8796e2c20e286431abba89a84c54034ead843751f887db6d06eb719388a8c450392c4b1bc6b0af9ca1386f9e8329b64bea1719c5f64194e5f03c6f682737b6911576528325b3dd6750f6177754f19a8a8cec543525b57bba6ff3d8b057dba77595781d4f2fb646e0e0fe39982a9fc6ed6f146ba332dc35b7114df1ac233153b62e7e38d56c937b74ef166a9e33193d)))))))))))),
(br 134
(pk 0 0 0x0)
(br 133
(br 161
(br 151
(pk 8 33 0x12f131fcaacd0a099bae6d18a5614bb986c6614f6f1b4ae26c11127b468ccaac16df4e74d2337ead80de993db67caa1ec5ad4a7964db972ad48d65f1e4bdd84b8ae27fce87ae62566316131686dc69a71fc62efc1353052ba51915cee2fa5d8b768887daeb34694e710ca5e4b0e0e697bba784d849236a578b16314397d1bf4bb84d7e2ce3c770566b5d76fa4a6a13b2c7697d9a9737ee3521b19837f4a70f6ad9c40ead6b8fe53eecae495965ffa96676fd352b)
(br 127
(pk 8 29 0x575652c9d531d7e47f188973f0915dbcfb374751b14c37e2299d4a897a69e38429bc4b534e2b14fc721b0b025f5b8536974f4bf35098f4269d7c9bceac5938add515b1610507c13f95118e67b251e9165f6c59ad4e22afdb65628d50dca9d50928512d919ac2e57fbde492a92b57d82f9b76bba02014c689c4aef97d5b0f6683a7a3db74b0166cb666c7beebcb3517d769f2ab3ebbf6bbde521778811c9b79aad2dcde3eaf815ba76bd006ce3a7d8f63e7618de37816ba51e8d8fa4b02144b222ba8afcf93795ca639257d5d16e6dd9afc724ad46a2716289dd2ac36ed8f09c5b8d3f28b5055697d42c20b3a9284cccfa29ebcde5df5)
(br 159
(pk 9 26 0x11e478cc0e7ac5bb45353c8f3884ccf8abc5b7f1685c54645572c0b1e497195cda4affb71c7bae647aee2db7cbb2d7f94928abdec5e49a095dbec5b9416034b9d7a7324af3a15b325cb23161f0ba84961305a5d4f4d3b99d49b0fc31d63c87df85382ca612c5edcebba3ad9b96099cca536ae1b024bb245502b30b97d2c0ee9f6c3603ceb3403e33a75d7897ec588f5d57198485725cd8998bb715c95be134e8abde1719bc59a5b3d14854e56da953f34539b14f16df7f9fe04e2156da48a5e2e505a1aecf55cdf05fbc5f8b85fe69981dcdabe95455ef297f967e2499762c935dc944bf561bd5caa8f03d6e497131d6345b8181caa132ddbda96e9ecc9164b62f6324b83a8740d2d59d595df88c57f116d92192dc4c481d4d9484dbe3d8dcd0251ab37529d8b248104865bb7f87c431f7fbde6d383c331a297f94de93f33e01c58946996d24490a3d1700ab8adc8abd0b96fdb2e25df731fe8f4367453d2a7ec9017b40993d384b8b64e68058be5a3c0e4fdcc29adc8e9b9bd5dcb713fbaf)
(br 193
(pk 0 0 0x0)
(br 115
(pk 9 26 0x45d6845862bec6eabb8cb3fa4f67db11b96209bcc2e3efc6ad5f9a469e237befd34e4bfbac57601a78f2c8de3397d3b34f1734eb5022bcb8038b351a6166c6388aa16c9d55b93881d4f09b99676e51c916ee6c32e038c886fded4a56bab3efa944edfa9f81c3da5e756ad3d3efae0826fd4af37b16a2a7ef572cbf6c4244a0e73074e5d695b97a756fb6d0d4718c68bec24a2016a91bed7d16d5e953f37a5e71bd105820168b4d6ee34bbedf561964b17da0571301acd711bd7d97cfb092a43516bb92b165f9440d68ea130c948c5f6ad648495dd5805d1ed0f4243abb1e0d19653b16035a434be751bd290354df79a02f6fa8eda27684b163bab5f766976d19ae5bd7d87bc3ce3369c62085c7762c4d3ab6febbf698b025181a2b72bb94f68fe3121bdf97694ae37d83da8b3b54cc5f2c59d115a3f8adf1fc9404aedfca576f7e488b8d17fd7e8d453f6ab721f097d12828d7b634415d8d37a970dea3db6ef53b5b5ce18f7bd42ebb2951c1306dc97d5ec59d59a85486a5ef52ac7f511a89ab9d3a7eb766b94dae61cd5e34a2ed6f3b47725c0cf2fa3fa1c2eb37f92482558f)
(pk 6 13 0x5fa718c82c2ef139c7adddf9cc161972ca825ae9d5c71f4f23ce6ed330a71ed4768cb78a6bf09))))))
(br 164
(br 151
(br 85
(pk 6 22 0xfa5d4ffa9ebda61128e977131ccd89cb94d1d05a85c6635f9592413a29f9a9bc3db940e5cb8efb5968f)
(pk 9 33 0x1ca3aa7c5a870f69b249ebec38850e232ae0c958cc2bb762a89098cb9039b6ad8842ba2c11af5caaad369c412bf2593f3349fb73d1ecb99bbf97c97398c8ae5b893109f1239369c645e6c52fce99585657379b58a3911efc5f8c624da9ff2c9fb152c29b9b8c30df3f66a85b21f79b144432ad259c63b364b4fcc1a795dd5b358b12aab4421f092997cebc71cf60fc7210ba96ac5a3d970fc3729551d490e6975136f5d825f860a60eb2dfd9ac52ca5556848bf4ff692e6b072e4798f8858bf4fa31b59730e097da5c3d89e74d82d72b6a21f17d4c45892589ec186551e96ab4da2fd0c1fe36b337e84bafc4f16c3117d60b8caaad36f68aa6d098771c0eb74b9331300ae243769d598a69b15cf42adc6e588ab94d55d3b88fb714931acd9a39fd18e18ab7709c78a1cd7997ed716443afdbf88b2eb7472c538a3c9b0b6c92cf3195d8d612ad1965771cde5ca3d241bdae5d55842aab93acd3a5d49acb23c075aebf37e19938c5ea530537acc26cb2b6b2d54972b15464552caad1fddabbfd8430efaffc592e26e5cadbfb5c1095915777f856aaa292c577335ce4668e53f6b89f4e6f2e84aece2b34eacb6162c4e2afab5))
(br 171
(br 127
(pk 7 25 0x137196ac74e26ae0996b6536f7b14633918f35dd25974b76a5ba98c644b7d738809d6d794db619662d72fadcd424cd130a14c0e2c0a9195fe812d72fcbe4b029ab5c960fd365311c2265d7d5999817d4578f)
(br 147
(pk 8 22 0x33ea2a9f8b3e3eb093aeb475dfc45ae19b1d8a397ab082f7740a96352c4f153b5c08b34d813abd56ed709975dcba0c80bb4f56ede050858cea1f4eb1f819634da8953d00890cad32eab4beb7570ebea660f95dda3f9757731814ae2c18853a6756d5e49b1697316d57719adcba7a5fdb29abab409b74996f69d82adb1ab58274dbf85e3a65acd05ac6560ad8cded4b7052218eb94237d19b0cce3129b0cab5d4630644f749fb892e9631fd309367755dbcd408240a32cd37ebc4c76cb80b965d60b16bf)
(br 115
(pk 8 23 0x1e3853a3fb16434e271959f67e2ba88f6cdebb29c1f2e632b3f42bf4c84c25f15190ac0d0a7aa49ebdfb09255d2379bb53ab72f99a5615a277feaf7858ed2b65fe86526636c9ad76a208d3ffa750c815f698cb52e5391615dfbde7d4bfa936b30b02013b6ddcc5bfa80b780f816feae7695d1e459b5e7f4e6cd7bd6e7a69fd856610a5ba3c70854d9e9d11d59583aae76b0e28f734ed7594c08996f771257e126265304c2f39809b45fb312028138ecd8b5bb344521af7b096f3aefc975f84b5)
(pk 8 28 0x1d708590cabb15f44c66c6319125a3a9d0f1194ebd58d84de0471b1af826a1b72483f24c2b9b21afb05bbaaed7259d53a032e05ae833660cd8c7d0a2b6d84db249a5c16320cd9f58cd3793615772b4a96fd6f57d634e92cbab3a202605032e058e9676e2d00e697403eac6bb9f6130125b7c78e3fa3197c93112d59a88cd6e3a8992ed3758063d772e9ef68040a32e22998f160acde260aed66aeefb6b815dacd7752e0b47585ef02c58af1efa5d7a92ce2337301fcac4998898a7b65bcbbd47bda09eb96fcb634dacd3afab62cab1020868beace9aeea9ac3db6b34da7406b4e2eb1238c4d84932bb0536ad77e5d3d4ab968ea74f58b3b40afc02e6b1b08c7ae4340a05ef26e5dd6eeb160a689afc967114e74ba3ad984b5))))
(pk 9 31 0x144090b0b56599c92140eefc9609c580a84a616fd7d8074916bedca877d2ea858c356b0394df6fae2596022e858f38cb2cb2dc787888a6850101f16392ef58eb4950b67d36fb7288287338debf388acc3feb6dc7ad5710e0512cd798c45a53158b6fa4d8137ebdd40ed962445d6f32fc5a09c218ec8b2397746bd96eacd01159c5dafa4b43899af150232b62bfcae95e1ad9852fc053e598089c56382138513aecb21a707b7f67d7bb5425c9c5c712fadb47b6800d04da82de3fa16b39f58c930b78faf57479d49b248234fd826d759bd8b2776b6e5c15057eab6499ac055a670581ca6aebb9aebd1edb0d97674d7871dd6c5c3b96535964974faf378921d2fdaeae6a1b01509749ff505629f59a6cbaf5439984e24b4d6ee603e6b7d8242deb03a490e6539554fb5a24da719f3ed98c6049302a9ebc0a4956a85f64eaeed6097436db19)))
(br 170
(br 127
(pk 5 15 0x5f84b6472f519bac05af5dd5b97fb944efa03)
(br 98
(pk 5 14 0x128b36bd4beadca3dccedc58dbb64a62d3efb0c4eff)
(br 107
(pk 5 15 0xc2978655150d9b59201d5c0643c366a5f8962de24b53d82fa27)
(br 126
(pk 9 33 0x21808f8e4f40e9d36e9e7d81a437d9cd4e7a254340e6fdf56c6e3be853b1ef9afdfcf356c7f81a7d9560ab9f488e6face0132895b43ec7c638b21957550af92df17f0837587b04bf3e81eb4dbca00c32b554973f21b6fb4c595495bc36c4173865572b055a2b7704a3eae7301f166371a69c756d57776a3a9d012729ffe14c57433d15849b496c34f07dc4536a2c75e5d35ea71d554d7b989a39030658fcb93a5f6bcfb2e6763f3a6bb9e92ce6e5bb5fee538b24da272a8ac786c8f6bd8fce99cdf629edfaab35fe2a810d8a8aea49455bb8aaa79aa094e14c9d4fc94e97e1b15d92d41aabb6fbabb9e8714a5fa19e957eca2ba4c274b15e9e1b36fb7166d8055d8c022ba4c1bc5cb97737f1e6bc6fc95cdb42bc335e6d55569acdf94f0b21a9d3bbe3e78a9e39cb816a7bb58c368f18fac405b1a9b7cd4555d1340c2557156686dfe7301fa1cd1fbe328a9ab3fc832065859f57b29b18e584e2e331fbeaef3f25dbc6f2c4ff4bab253da87f551543f27b1554e788c84f8b023e8c934022b6b97e554b9bcd4f46cd041147cf5e34f47496c6e82c0b3d1940ee57f8afd1629d29f5e008fb04a72936a1cf4d5be2688f69afc90ae32ba9f)
(pk 8 21 0x570bebcceed6d9771be74c9d7b7dccc75b912f93d58d5bba43c6432b140c195698c01ebeb72f40337c64daebdb3e4c6d7bbb8b0d7a5136e857eb05b162b0255d3e22ba26f16bf86fa15f5e4a4e4fe3cdf772bb974e69619f162a0b4fdc67513ab721b09d29be5522c7aceff25365f93ff16321d5295f642aab8adf50c7c4af953d74072e416eea3cea273392ab72d40f9b6946794df6bdc4df4b49)))))
(br 179
(br 171
(br 148
(pk 9 32 0x18c241d116c93793dd00d05e53dd5e264d69247d4ebc58cd428d5bc24be31fd8efda93e02b1a763a11b4f2fb1b254849bd0d3ec86fc93a75b2c4758d36f99713e27dbd825f24acb4b18a0310a5c45f66dcc558b89b8d29c96730971ab675648cb5085c92df5969d050b023bf5983f2f8159603254badfac97f5389e85a2ec65258501d14e9c451c36e7566f02f86cb05df4043a128555a7ee3941e03075c7f51ebe49565ab448151a8eb62a138a7eb3353c51a020a6356894345f7314e78b8e8b3c5cc5a5582c062b137bd65c510a43442f56f8163416ce168099d2ef505bbf0be4ebc661bd8c1feb3ab8e75b98c735ef4729b18ecc7a73bb1e808b7e456ebcc69f9d4480488bbeb331ebe65cc25de4a6cea97094f8f5c5ea6f858c843c65b3e260fc5bb04a91c83eea0b77201d12596ee2df063c5bb75acb6b80cdf213a7a201f725ed6e9981f976f8508408650c6060e8b24599d934565cd98a2e7582adc562c53f29c6adbf9c424ce05f959617514913)
(br 160
(pk 9 25 0x2d5be45a265bf5acdbd3a108ade25998c59b777e610c8aface25b899cc075e37a7e53dcd6f1e19f251e8b141e5a0e90d2d584d1ef1019ccce9fb5111a808899df38b3b978b046562a8864be7a4d89add3e05adfd4631be3d44c226530592c63732acbef5353305ade4fbe5f56332ace29d14c7b1631a51588bd4d574c598cc5b3a7e133980bbf1127deabf31602eb5ba5d7d3d5082ceae3617a94f1347d967884593f6e6499bba269d3a9e26596acdfd5ace09867acc922dcc130227c88bf8b18fd4bf04ecb14acb4eacd92c586404b2d6accff2243162c6a63196d705e118cd5ae2444b3eb35fbec518c649f14e6a0432d8b92520c642e61d02fe49fc793f9d8d27c652edb9d4eff247ad41632ccefab25259c4211946b09443e6377e6a522b614684f4a5f8c5cc1364864fe39a2c19f55969d598a71eef)
(br 184
(br 127
(pk 6 17 0x18b8db147444be7125bba6aeb144128685d796ebf35e5f9f38dd1151c58c622e32f92d84cdf40b1e29f5)
(br 120
(pk 7 26 0x29bc44e6d92ea85f2e3866a4f9fab0a6c66279fa639b25a9852c6f8f27faf251169209f97759cdafe3074ac22d92ad256375b5e53c28f493976f8918cd4f57e1cedd828f7c8e6ef37b898a0bae2c808153f3c448f5ccef04a7c451e318c69f0231ed894872d3bcc6de6d928ac0beb21e128f24cb8e602122d61f919)
(pk 9 32 0x59855bb8df3846a617371fc4179bc2d756670e6955aa2242d193c50d7debc09d7aac5996e497e330d57edf35e2455968cce22160b5cfe611cf8cab3397e3346b5e5c213c528cc32fb09c59c75ab1cdde379118b8d599e89708ccc2323c54c488987ad8cc138fd66a2994f21732fab4ef1cc8cfc1938d2a7c0642a7424bf3bc84a4d7d4f318c2817e8630a9d50c6b649602c6f88c6244ade2358d565f0c69f9762ce2190e9e34eaeb438b2972363a77f42c6d88c6fb3f3ecfe11d974fd8d44ab29badb162fc4c7e311125352fb78c62496710bec67519434f1166be162515e46b1a83c5fefdacb0f00e1c9fbbffb23aeba10b78c5f559f624111a1be3f4dfaf25c630a6f11730fe56ce7dffc862ce8527ca7d408651099ca0f7589ff6fa5f97477b078e4f94dd86dab686a8974e6c67ad79de7af1cf5fa52f98f)))
(br 200
(pk 9 28 0x29821a8f7c812d087ecd856fe084b431dfc53c0b044f95e978d6dbb90748f5d00d96116f9741d10adc4c0a5bc7b5e021a76f99409ef98358fd65bd306e9986996294c10cbb6217e0d157724ac7fe618c08375dc9160e97ec7ead83f25848ca332ebadea9f30815cc237c40b459ad65b1bcc1d7d021eb18975a7e4b156b2ecc4a6369a156e7a0ebad883db28494130bc1e0b0750e22cc7c4eac02b7b2c0efd0b5d67a2b4fc1d09596261ffcf5e04c2add1a441303a4565acde6ef0ef3d596133605c6bac965d2fd3e6bfd4116faddf834958fcf58c5a5d75bd41bab3056b99813025325e1d7ac7d11af23c0852fdb6c6e8ab977a9cc266b99983403449f0747c81075afdf02bd5745c2159b7db64fbe4ba734b88b29f15dd190ab02a2e3a9e1fcea514b12529b705fd417730cabf25f14c1a78ef96f65974120a97609835f2261bec6266671c311957b399ded9598c6662e86e804637aea059719062152f357a8b49fb7be4ef010bacb8fbb)
(pk 9 27 0xada41f4432ccf8cc6bc919bb97ab16a53a8f6bc9b028d0e8048231eb8554e059fcc5d99f78ed9426fa6722d82f562c669da21de1d3f8cb03a5f169de42fab1625d798aacb3114ead9c1ead13c01b1cb12e8fe7796ac6593e94b2c1ddb234c6e874c1a03bfb14321623f9abc444631eaac24d4a7d13897d1e7de38503ade35f514e2c53e277ad746f7323dde7ad9631a3c53f53335e6bd2bece2e5ab4ef5965d199cd1e67cbf060d2f6c6c119f69a43ce232d7acb1623f9a899842603f3766b80b84d8d3f5e3974e18b03af5584fe330f7e788c91d9f8a6b5640d124bc89f6bf01d7377816db5c46717d5b16fb104d45a77b388d0529b183f18e5e559c51601117f6050b21bf202c72d77d0a5fd96399f214ef3562d65c78de191f336e5d3d2f5ba45889361565badbf833dab19dde76ac489863ea92316cc2119075acbe50edb17)))))
(br 166
(br 107
(pk 5 15 0x310a1947b16a79acdfe84bf3e81152e827d7d962fc49afdf35)
(br 148
(pk 8 27 0x165a505a0741ca7af259c6e6039cc9d9c73ff03a7325058cb29c325505099162d978ff05d784c1d1ca5ec2d70a7af5f9c5be9f916d444170992cb9fe5ab2c2faf0b48545bec540d19619074a6d8accb56072ad84ba4588fd2cb02059b00805e2459fe5a5535ece4fc5c590af335f2e35fbef435a7874634b9df9540bccca0729e0e98cd7cb8c8df8d7114d6602075f84f09dcc5a634742e0a25faf0bcbbb569b6da1c8bb710d01b2c6f350913f9154cef174eb2d84253f0c85ab2d28562627eb)
(br 184
(pk 8 27 0xa6944a5cf58b4fd2f195d68f0c6b6329620dd2ca0593d2bc329ab75b5d555a798955714c5a2c12c5ed8f362d3c6425d7ab604db0e6ce958c4a4233be55adb1315b13d5a95f5e619ecc67d5afb8a5656c2bd799615be63792a346ac19c5eb2b5f5e8dff697be4cfaf6b894ce62255588a3c3f954b74a25c511759af024e1fc958a1921a734bcba7a56c84a2266f6bb1968434fef91f66227555687fdb19c843a0e639c6ebcf9b3379af6321a5aefcab0b4274af9039fcfb8f1122ffc2feccbe3177e9ba59be98deac750b8c26c22acfcb7125b859dff582416a1259c4de22136bb165d3185017af0262caa5fa8716cb25c32313ee3c8f7119f8c6762d28736a560ce103abf25ffe47d96ef)
(br 196
(pk 8 26 0x59cd89a71617d85c4e6987a0729a3a2ac58518b6aa17a6d644d4d81624c6e3b3d7937b631cfc2716655f9718483baf78be80bf6cb0277eba09223e4d416225f02c2632ea7e5fb995a56e7e225fb0b6dd3acb6bbb9798998b056b81cf4c5f4e6bc9cbf6f0739f89bbc2cc2fd33b8c0e6a7a37e1139af125d39966bf1bd2637ba826efa789620681d79a720f3161d9b1a64e43ce27cefed726ea8be662ce470787e0149895745fbbc226feab3f0907fa622b16d70a638d79de3113850b35c4e1169ba8076e3413e2dc69f9d45413cd808535316a6378089c7863d78489c55338509e3d66db09f162269808c8d79afa2dfcac889bcaa125f0a6bf1612ebda9af0b04a1a0e8e419a78331e7323a264989db65deb)
(pk 8 23 0xe66bcd79394d856e5aeb2fc733c5f2053f2fc53e34152ed79ec2c51bdf9f6351cc0fcbad454e6f0f10a8d35f8b6dcdbadbfadc42534d79af29a074fc4ee7b4bacc14f9434646bc94b4329f9afefc0eebe30282153f0a7b33d37e3f2d58bd90ebddf90d0c87e789abbc2c488d51616a4c7da893fd797cde29a97b8e9ef927ed405d71e0129c0ed5eee84827acb7008c64d77e5884add7747360f17bd90a825b94d6d86b1e8b35e1d2ac06cd375d5058dd21a1703add774639ded9379a8e496138b07f2c4020745a7edb0fcb74998b1afc82e1fafecb14497b9817acde75635b76b9696acab24d4f0c90d2fddf888f92d8f75)))))
(br 127
(pk 5 19 0x2aa75e22316b98c96274ed162dea0a0217169adf28f7d)
(br 151
(pk 6 21 0xe9adcc732b6d84cc5891ce7e5ba3566c5efe399a92dd8e38f53ddc84107f512d167798c5e5840652977fb94bf)
(br 107
(pk 6 24 0xd7851df31b97f40faf35e4e6bd542b8b10d19116bc3ab7214ce05173ac0825bcd4bf398acba33)
(pk 9 32 0x21fe85a0f2d282efdb6458112f298d7292f71d5a52124682a06a536556e1e0ed10252a1a1692dd9e2027581e89b7ecc1138fe468878c27adcbed41e16cb9858cc2942d51020b78d1052f255162dd6bdd07d680e816c5d66d437e85a43407e415429e486efea22faf111d65405850cb184c692ce26a533795431951181a34fe58b3caedd6db6481198ab970645d6e9f0aa4e14f8dd7b1ba498c604ba33fa5335378a9e63c0c69f11adc9fe4227d48168b256ff4f23f81cf4da6f00856b6fda26f2acf3af71cba7cc78ccd4aa179f80ef91ac697444662d35b8e4fafc1bfab5119c4d41294215597f1a5b9e71a0a192a7dc596f76315e7e75e0857e9f4b85d9c4a09c8e87f2d60a5e53d7869d1e305eefd451a6458494ab2efd3eada89584aaa1eb0feeb2a155fc697c669735e8d872b2dcbe75894a2c6707b5dbe251e5f80954d987e4fa3e0ac3bc865671f232d70745c4cb72892c556fe2161e0e94bc8acc5032b7194423effb1d8553427633e67ee9c2d10bd09e88abefe8f2f96f09cbfc5b5cf9021562bfdca0ad72901158e53f0398daa5e342e3373))))))
(br 147
(br 188
(pk 4 9 0xdb02c56bd45da5f5ddd6f5)
(pk 9 39 0xc5021068815a63918428328561e302cd0b66eaf356ca70174f746dc03dd2b79251223a85e76cb8c632d64238a18c3e044f5b889b4bec9fa353916ec65f71f5802faf34b9c4417d5ebd92588cce30b3af1a81131a9923a8502220ff5a5cedfa330997c411c92e32529616ad844163db0657427b2d76956c9104be131c8652ee9c13c2f471bac2d008b46e5a7af3af0b6c7cba5f1c84c661d02dda31883af3a928be025ad65638040cc9223580e5c2fa9c06ed253af58e5b6331ebe9d464b1d7602275b986007dbaf5f9af0080602c921a5fd79844dd38030868be9b44fd7f18e4b301cd198a20489dabf8687ad35e3a89d025382c060bce2156e22db758031adb31e11c8d3192fc33ac2206b4aa015f974211312faf112e4366a552fde8c6660f93c8c0253e88976e35dbbb9f4d7ad5888ccbf43e2c3aa340c00a9e06c90d9afc31b458b2a2b408ea2dd78d6ac4864113b1633f51450ec639116bacc2e53468a2543e209a8fab86a2be3092321754a55d797eed1c639750221ebfd58b13890c900de7f4c5973eec806a5aec639336eee9cbf29898d7b4360f89259c53ab3614682662c486ce232277aaecaaef))
(br 169
(pk 4 8 0x1b40d235691a5a8e85c9279)
(br 188
(pk 6 22 0x56873769fdc68748e8a5cb7270910ebcb35c83af689d9a8e884275ec5a5d8cd79d4644f7f48b4933a5e035da57a8ef6d)
(br 151
(pk 7 24 0x62c4ae6769c6124b9cfa70cd4c329c89a3a12f1c68bf84733a7a7e2ca784adc2683619f5b41c70b35cc733f954be1b56cd38326d27128ce3e79e313359378a66aa99a9621a493902dc53a43331642566970e49d8b616a3184ee677e26553107fc4a114d2ee59e806339b4744d84258b1889de26fc36552fafced155c5f4ce6ae3f5)
(br 166
(pk 8 28 0x513e8742ead2ab6de64310d0e83110a5f8f5e1328f18885c6507463536b89f0ce3adb1c1346f982de3d658ac5839c3c51910ce3f3d78c61dfa15b79864d4d67353c65ebc4b1a13628884c33d35e426bd6af08e98876cf31a94c0aa966ad5f8f82e32cbc4a7185daedb07d6aceaf33394e218f9c6ce2085c4253ebc46c73e8b42edb29d3d9449756de6020bd78740ecbc4bebf14725504d7e04cba1b758882db24b1f07472552b72f464d7e2e4621cb40b1d09271a62df5096c79b)
(br 95
(pk 2 1 0x8de3)
(br 171
(br 115
(pk 8 27 0xb1c2d0599d62d2ed9c23e91832ea0135712ac1a7c72f6e674d9c69d0c9dbd6c59a88bfaa24a062e1048408eec0bbd538a7adc9f4ca3eac7d821d0d6dde78ccf639c7ac8d6307e842d66a53e318d5b97079f4fe5691681a6b368fe20a507c94c42d79c51478d5b9016b23129befe0d1d6c9177f409827f353d3108b9c6f207e8a9ca21d03a5385eb725599ec7268e338d823a75a311f1041fbb6ca56e6478a79a101f0345a60168add42670b9b55b0f9150d3c4fb84c2f5ac85d99854f14c0b9aee31bb496a25399de2ad3e9694f6995a17804a6869dae634dc675e1399ac21fa59b6a5308088417f981fc534e84c121aad6b2a6342285d84178821305b34176d12b994ceacc6248d7196eb30b0b84a857e2b73d660a988256e52c1d38bb49d02795dc034273f5)
(pk 8 29 0x130bcb72d724d2edb1fcce33e258c5a7930432dbadc92867f5b209b738a75d6b346a3a4b07578d3c75c93b65cfb374c13a8524672f5632b72314b5dcb37909022cfee2cb34eb67d9a53a9e63098fa6d5b913cce0e9b4a702f8d16d948e576173899a66b71d65cbabb9e42496c5b50058d66bf26d2e46f6bcd775d9e451edc9110953c2ec596e2646afdd64691b92130bbad4f096a16af8ed7ab160b5c1a24647588489bd259c4193373))
(pk 4 11 0x3c2a231104da6179faf3090baed1d))))))))))))
(br 148
(br 155
(br 121
(br 123
(pk 9 26 0x7b9cc389c2ad442151703b9c1721d2764aa59fd4e82e3e09b19288e9573929a81d9faf33c72224743ad78aa8a24aaa8cfbe7358621fd67bfc4e556d8ab464ae709e1c4a2722134bd2ca11256e8a9566fde3fc535ef74ecf03b9c575e9b712890f6efa82d10e92459f66392998d82f17af59362acf8f2cc94c56d944ac3a183b1a4e93b44b7924c9e61fc2c73a27783dd69fb411e7375aa3249aab7ef16937f26ce7995dc8fb49354a438461d87c84eb2a04709c71e63157cdf655fe610fc3e4b442e38c453fc9e222a979c7e70e4f63d5a8e13fe8c2bb2ab47d20a745a8eb3d29850e95e067f80df5448487e712bfe46169aa1d44a7173ed5adb22d2f03b05f269b659acf10bfdce1d05c7ecc7bd1bec2e0752f7dab61eeb40ab06ce8916cf2582e45fa0bb89f6c77bcfb4a59967328f1fc5582ad8b148d9eee41d2af39f43e20b3db64a420b2fbcaa658705d23dfc09f468d1efb07f9c545350e21383dbf81887fac397)
(br 165
(br 98
(br 170
(pk 7 18 0x1f0ae5ab5ee677fa7497cc2f852709c971e7f91ff6f36a9299c062d8cfe785c958aa3aad43928c856fb4ea851d157bb5724df1da3dfef3055965f9b23f0843d556b0a3d2bdbf99c54766521fcc2e2d80e5c434be1c4bd0bbaad1f16c87db97985bff158414a61671564497b7ca8bb368f63)
(br 174
(pk 7 19 0x354f775a57acc16a272b3c835758c4af274367af6436782c0e3ff7e51130cb13e119feec522cb31f6bb9427f20f89dbe6cb1b3dcaff13c2f5bfc59f1bfd7ac9a632d5a3b718f67e1b18b2456758ad5ac916c9c44b4637c8852bd0dae27889a62a2bf512d3f37fd483444622a1ffdcc71e3ee46b1c9629a4f6d941f83e65a1c545b5197)
(pk 9 33 0x23d0f9ed775b04aa3151b087b17fec948f9d1fecf442d9859d2bcdfb1c4476c127b634dae23246560c7bf87b22caa3116ffc952bd2327bd646e47f153fd0edfeee67968aa118fabdfdaeb1c6e47f6f8a82316a779431a4655a22b6dab455d7256fb9c8b16b3c5b0302dae2b783d87a57a83c5b18b7c94322dc519630b544e9721a1cb1d121d9c6e4658ab9e4eeb8ad8a15c7ab4e5339863feccf2d7392f981544c643ec8a6974ff9b3fe5793bae679685a946592ecf8f1aa4596ac658f5551ff6c52b211a63b5682335f1401a77ec978f139abb6a31fd5ad72f9aaaa4ba7c82195ce4fab57727865cbc47e2f290f44b1d9c6b113cc62b6af9832c4f117ae5a3d457ab5565ba60190d6bab4d34bdfe3f97dca4b75a746527b2aa57a8ef84f4a0467dafbd541e4aad6f968f8d932cd3772b1d920f98f14ad8ebd42b27b09863ce75f2a94406ad73bbf1c955ae9d64947aecc194cb2acb803628f97c034fab4d979c65955beee484919518b3dbfc3)))
(br 120
(pk 5 13 0x5840e22f72eef51e719397c2e8f84f0a676f80fde21edf512ab25244b5ec43cc718ecb)
(br 104
(pk 9 25 0x6dc386256d71a7cb25364c702915184243afb092413904b44f058146cc2ff6b86c072bc7b9213c7849272210790e540eb5c948743647f631cbfcf616b222d24cfd727b33e57954947a5bfe158fa8c873f842870315b3056ab07442435ea55018ab5dbfc300ec916754b35f34d853f569fec6f704532bfdae95e1f48cc69f18352a1dea3192b39a831e27a2108cfd7a8c20f2b689461a1ca28687c7e35f4421fb4793dbe5365320877ef17c4bd9558423ef5e1f40d27e8b64d955a1def6335e48f9db24e3ed237195a8615b280d0e3e6599e3b7722101b04ab2fbde5b097c8c7ff375a180cb568f18b04a30edb2b75dce557c8b465959d01ff533b8c492132a84455184e4f62c582db5699c945bf79f60e195bf1505865031935940d72d5a210fbc1e9f8c6bf75b245a40d22a1c7f33da63d863dc21e8776517)
(br 174
(pk 6 17 0x8b3dc561649540bd6dfc4251794dfeee31c81a31ffc6fc8cd67ecd324b14bee37c97e53112d3bf0e8d33192c6397c0e277595472e33f99f8dd4af)
(br 117
(pk 5 17 0x108ca893b7db16bc639745946a7e7abe592140e05c205f759663)
(br 122
(pk 5 11 0x7c564ae31fefdf63d6319fe4f3494683fcacf)
(pk 9 33 0x74e6bd7c45219c9eab2cce0b2e5f21f17fa77a1c8ad4ccf9f81d84923a7b32711d9d11542759c89cb974e07610592cf4c82d89241ff88be799c9bdea87b660bc6c0af5764d7ba6862c967451d4fc5f3917fd4ffdf359492894d630e57421cf2bf574e1b614fcf5275992523318e234e8c48793dffb144be625a25143bcdaedf10b7f62bef94435449ec36f372b09f24d6707292c518c33d576346308b44a2f3f518953fc9dd791a4a8715f30f975c415e790fe64f2b4f49f31acb17f5488ab3fce66c47445f54313882e77d9e7af6c9c5d39ea720b6137ec518b57de13e2d20d7ae2ae231ca8c62f32d581ff28acb1d459c54d950b59493596afbc12497367a074fc72417989ed79b907cfbd9319bf162918adbe212495972b5e2a6585bfe2ad66f3109b296270cfebdca72e46c169a2b6a97b43cf11a4f96709cb0d956d34a6635962708764197b3eaf94d9f3867477f367ace91021fcbe2f9ac85f66717990ce5841ff788793b3ccfff21917afb9ef2b544638687304a845fb35e2be32cd28a331d9f58f3fff900fbe744e4900ec66acda75f2a26ad14b918ca93a87af09dc4f4259df5efc13c5bff21c85e6d7be5aae543cfc9)))))))
(br 95
(pk 9 32 0x1eed59785694b948d1eb33de6cc31f3dfe64bf0f00f5c5f2125d66435d164c33a440fc36b13df5b088acec22cee57c91f9e4b866b34305ecb5d5b7288e3f199bc1d569561a5e393df361985b5c766d90a468f1af9b3d66677cab6e51946807112597758e405244baf04493b6260cfb391ef367c3b0f72924b903f0f9c5d8d24c1f1910ef8ce59b154e5f37cfec16dacb48d0e77ffe24656871c4692f30ac1095cbaccb9030ef945f0ed10cdfee5075ae130acecce97171dffb856b929a353f72c0ec7ea299df26a8f6bb9cf79ff247be3c1d2e4a76097df24919c6c22054e8be72137aa3432c91731e17339a904ff51f73ff5e332b3cdfe55213de86d57c97c17b35bcd78886d3adf352fab42615e0bc08230c3ef7a5eadb9541e21569299c76cf7c86f6c2cd9292f54e8fe33339d3c305e15ae482cd357c86f5c047aeac4be4a8f2b2986e4cfee210ae5d6580bff236bc97dfdca15f9806b45519cc9af67e4f3968df3fb3c4799ccc65abfbcd8c59299267bcab5a0bcc90f1c93a1625c90cdceb902e67f223edd1319e89f31a478c832925b)
(br 81
(br 186
(pk 8 30 0x165d7356a98e1bec3e5fa1cb91a8c70cb96490f06647dc43f5e67164639d2b60859c32b6ba1c5cb313cfe2759cb643339577de61efacd9a185d825c857921675ef3438b6df09a49d64bbb918a65841d2ab051d864bafdcafb0393e5cacb56af849d7c6ceb8dd3ab5eeeeb5e6ac90cecc711b0f318b22a8aa7fe57d5b5c04f31323f08f57b99b253e183c2bd65233dc336b2c3dae07352b616bc593190f0129a340c8d538656f8fe91b38907e48746b26601e1338b29d0749303ff50294d2751e87cb8664f81d920ebc417b96d5352986cce55110adcb6314e3c4d014e8aa14bbf1cd95)
(pk 9 36 0x1364b8f862ab11688265bba3e2eddc0e4f87b0b7cd823cf9c5b2f3de769926ecb90fb937cca43aa9cf5a62d992bfe4ccf52aae4fb4383a5573bccdf8ef5c1178aad195be67fe199511eff3537f0ed77cacc56f3cf04f43b333c5ae587b7a972412eb7c8497adb951a0adac4bf3dc0674d6587b27c6224b3c428d62acb97aeeadb9421861f33c922d43f95693c5652f3a15a64d582adc909eb90924f7fa5e5c87b72eb8bfd63e42b7caf96ae23569722b3e2133b9492eb1db068a871bc9f1efcf33cad32beb2c5948b54f7b3c1d5a4b857926aff27b021edca5525c92bf10c7dfe74cf7f94740ead2aab64fb943dd14f943acb2aeb972117cb38562d72b0809eeceb2caa4fb54b92fc9e410e5d65fa74a68d09e0465a65aa5cb5dca490cef9ee2b2a95db0859ef7a1887ceebc330196580cce1599fddea6300e5c33057ab8b5fef10c0f5dca491319cb617))
(br 74
(pk 9 26 0x25e2d39528563edf05687758fb7f5dca7339c5463950787fdf01c30accffe1587e74672b72eb2daaeb2e4e25df78b6338adf26acb9505febf7acb6ab0be5ca7bffccc2b3e5d66716ffd7701b7c5432638d96f2f89e056a2ab316c9f8d0152f36eb37c67ef18e7172acb133242b4c8b46381c04fef3c951a6472918edf66bcac1d05a57c6055d5973a6b2c917185b1b32c8f3eb0bb0af815cb359b38d4229f5857f66fc16150a72fcca307254385c256a95ff9369f17e4ed183f11434d8fecf2e15b5f972f64b871192afb5610df2e0e86396490c0a4992518aa185f51a80b15bec20705136f4fdac81caa134ea197209d190e1ca32c97b14d0ac4f014dd05ec5996f93a993b1c89a5d617a8189b978f28c7f4e8461c0a60c79559647b389f5f6112ebe5615b578ffaa378e417d4cc6f43becebd78093e3f99c7686c547c6d1)
(pk 8 28 0x1c62b0562b5dfe1b2fca105a328c1cb94792e35030e3517c2e5fc0a2a2e038b44dd6f513e27e1857468f03a1c834cc299abcdff660aeb19b5ef5efc2e6cd2419f9bec5a534db6c62d780a64d32562bfc1493ca27df6a17584d1e170e82a56d756b15ea2dc93391e5ca8d92d70fa1c9492479599c6f2d889d843cde132e40f368f2b2532e89a0fc72c516daf1113d97cc615d6f52c90c7982b4ca92546038d25c976ae31137bad658e4c9f53d4cc07630cce3978f0af28937729b1649b4f63953a1c2a79ebe34518fab46548c768772850a72d34daf25c159cc7fe6bbccad674f8ce15f593ebf9d))))))
(br 127
(br 120
(pk 8 37 0xad3d6668bb9c1df4d8a2a98e3dbfb0869c87ef79987dcc2b716c4f07ea28e416a32f914f7a8d1e978b5d444aa6b61ed7058f8edf26d02f48c5caf307de6cecf23c5cae3dd51387aeab7fa4373a658c228f9b02fce22de337e89c62cf36ab44532be66479a4ae6772f385c1cfa07f50f7ccc60e8b2cf0b9ef610b9adf40e225731be4597190f2ea6dd57e7d067d5cd33eaa8eac3f6d88a6f6151dbbdc5b514be5fbd5242dd9fbeada3c588ca538d5b9546d2ee5248e31075320362bddea333aec9ea1f50bde01fdc2b5daa992489dc4315ae55863b368ea2e5bb383a518195cde7dcfeb1c9d6169b133d7ef3ad7ef3569c40e9679a64d39baf)
(br 125
(pk 6 29 0x1bf85f7deadb9442a27be6cf7d3df243ddd378f45c0e2c9aca2ce0be7bc4c64b113ea487d57478cd9e6f0fdbeaa74f951927d405af)
(br 115
(pk 8 30 0xda8f5685c15cbdfd3686cdfd68f23f4966d6c29247e7967e6f9083322bf38c53f0389c15e1817f69a6a28f7fd35ce812cf8c2ceaa7e5f74e6f0e34fcbeedb36b144af668649fad2f7d1923e72cdce75c21698bcd9e73cc8ebee7d5145aadb5d9b0f58e5562b2fe41a0fdef27b1b5d5df8cb00fc7fe85da5ef355544f2cbcd32f72208b1d4fda5ef5199cbed5611b0ea07d4598a386ff7aa89afeb9d87accf3b79a64629fdb849174af1943ec2adbd5f2cf697bcce0e7d272de3c290deee9d9a310745af79ac5b2380c4e9971)
(br 123
(pk 2 1 0x14649)
(br 90
(pk 6 25 0x12cead8be9d39f6ea4b4ff0f006cca57a464cf39471e1146de6c205e2330a01277a8348567bde03475a10d9752c5b3688bbf27dbd6615c0b181c93336dc165f)
(br 78
(pk 5 14 0x1ee103a649201a43d1d24cc2eaf125addaa27)
(br 98
(pk 7 28 0x5fddf566cd37ab4a322630285e8bc496272fbac4475f3818bff462c3c035dd2ac7c5f2d0b68bc4ae2725c32aadc864bd726546eff48a3438f2198fe89e11553bfed3ad0684ebe6fd51af0f3c67cca1b58a37bfdf519fd6f528debef1b017ee0e77e679adea5777e27eb67)
(pk 9 34 0x1221b51616b23f80da59e6d73d997c12d476f6e7adb03a878147c060fd18db49ff2474443391665799a6504e14c719a152c8659a4d3de6cf7bfea3a5b8d841f128c0eaf586bfa1f61e2c8f43a12fae189c62f36780c4f8f03e9fbde1ba367092366325d68eb7a276ab79df8df7fb959e9199feb6d9a27a8ad213c7c3fd10d865b49459c6b4966a19447c27fbc3d91d691ba302b73dfce6d18e3dea25549519264b13ddd2ac06538f612fcd88f01fa0e2880cd6cd13d9e0773b6eddef07d45842e04bf322180a1e8f35791f70d902672efd5180489ee9916f9cab13bba4b0d823aaefa51b38cef50c3e531249c67ba226812f8503956eecd80d842c0d3ff46f759bcd32219b218f9daf4bd815b97ccd5be13dc1c02c2365bb180c358103d1774ab1c82f7ee5f436b954f7c2f33580d9e7bcc9b6cc5937956397bc97d62753c1ed3edc45f29fb088ae337b3def364081def1e33fdc5dd4867da3f5))))))))
(br 115
(br 126
(pk 8 31 0x631db39bf7cad33e55a8a7a152da231a2db119d1f4638d8c5a56ed0ad47f27d22cf5ea425176fd96f9ebf18fac668cf9aca7074622089ead36bb496899d0d466a2bc23cd11a3f24f53ed3db10db4a1929ca5758e7079eb7f2a16708597528fa766894768f6915eb678b416922fdf469b56c436c249a3aeb47fb855157cfaea89c018ac51d286cf24db9bd3ac93efcc1b8eb7cd3ca2116fac4ef761991cb473a8c82bf54f8a275289f65635491eba8ea0ebf24e9e13e7e27695dc2b0daa990afac8e0440d4351b48ecf32b4492570ae7)
(br 122
(pk 7 21 0x51ab98cf442cf0f74763e753c04554ce908f47f267b69f29f10c0dd66ac97d7a95c04ac599d5770da3b954f019acda2b2a671d415cc95b8deaf967bd6cfbb910cb925bea7a8dca2afa67358f28dbc99d5)
(br 94
(br 107
(pk 4 12 0x28fee1eff172dedf0195d9ef34789cbf)
(br 91
(pk 6 24 0x1a525462a51c7b6561e9ba2282b0ae4421f3d7c82a0a314905ef91733b9d2ecf2b80c0aa4b533b0afc9f43)
(pk 9 30 0x1465128c4524b2d9b09164acf2a99c56fb16be8d42b05744c917497a24ba8d5d5946591d77c18e95a46a2e2c87d1ca3f93fc8944c40e81bd35c856cd457245954cefb369d5a7e222c9d406cf0d95df78c0743e55aee2299c6585dbfae496d945a5771a7685ce861a456b90174751e082aa8d1c2fd25f2add388f8466a3f1a480ce372e18230d46ae60bdb312fb42cd3c0bf3fac15ae49cf32390f157cb3c3edf3397e231e5191d3a55b8d9ed2ad25339ac2b22e743138eb24d997e2bc275bab0d8a28f1e2ccb8499718eadb7c0e2cbe4b9253ab616489c059a37d3db364a844493615cd116a1ea87d86e701bcd4463bfdcbb31581daa6747b180bca3358d2968fd65e69d1fd845517a221eb2fa7e0f6d2d9f4eab5fee510a3c1c512b6ab6561e0756bd327c451b54b979d14791065d181be4a2a36986248873c1301da2d22b34d9d183645679d62e1170cb8a2b92728f7cff630f51e3e17e7991473227b3d7d124a81c5522cda1f10be95d985612454f5734442750ff9966ce6318b3c2b971731ee7432b85154b3c2a22cdd5a69f)))
(br 120
(pk 0 0 0x0)
(br 125
(pk 6 19 0x7bb08b5f4594c75147f1adf457f6033387ecc1b7bd68c3eeea7d4b14d24ce23e926cdc62af78b3463d6f)
(br 179
(pk 6 19 0x3268fb7ea7e4fe5c8d9bd32ccd7d39664e16812cf8ca2bd3e8ab48c77a6277bb88cb34cc6e71640ef9)
(br 95
(pk 5 17 0x1a9fae5c6d527cdee7044b664c66733c47dcf724a669ef7a6ebd52e8f)
(pk 9 38 0x1da7e768da8f169af4ab4d295e745840b7dab4d62186df3ff9c8f01f798c15d092a8c36c23b0310fdf9f327ca388e540ace3d6ffd147e8159da494d6cd73ab621074062a9f0f105f925f2b3c4d623a995f17c996b9f817bdc928964f943c2bcc978bece80b3d2667493a39a0168d1817a2f69e151b19ccdc9115d463892159242f6f85ca36b338a9bd8ea453fe74cdad03744626779ab70f5dc63b512c563ab49338756965f0d8c70a51eca15b7b1d70f02fd76f5ae4a30a892fa7a6a8ee480b58dca75aa440bc4d15eb164935a71141fd118e43ddd789d47ad42bc5051d33b354f0d8b9d567ab78cf1352f80456fae3354ee4816b44acef917f55771118e2b846999e7057a641ccd338a82f73b7851b5d18602814f532be73a1eb9679d588be5840fee3ab19d619e8b08564f6c156b7c6afe8a944aa1d6ff0ca2de9f3e8eb9924b34996b3190699de6c2fa2b45cf2e0880bc8943da564fffa6902cf25c918e92cd71a4651ce8942e7693db14aa4b0dc631f0857cc86ea66fb9a445c367bdca3616fbdd3a57ac6951a185dad3af9153ab3da98dce1b038b28e3ed1289593e228434f91e8ab67179b6445ee5cecf03b3))))))))
(br 103
(br 96
(pk 6 30 0x4c8e7fa3e9f18a8a2b338feada8b5cd445a4561ab49227cf52a3b739263453c38a7e9c08e7024e333697d6e089ef1f514bde6e57f9b7e8cc362b13927540e8f)
(br 131
(pk 7 29 0x9b87308acad6667be26f4b38756c118ff3983e61990b3dca6f88ff92f4497a79cb924a64a5da82686496ca64d99b75ce71b3949c6baa073251c0f81db8f7031a517bcc3fdde2b30e40847546bd27bdb48fd60b96c0333e1dcf3a21f38452fef19)
(br 123
(pk 7 24 0x63ade892b144eff8d0fb486c0bbde9b87ce193dd50e7dceb0cba9acd4b30b08745d988bb56efb3535b9d0c0e7b2e4badcc98d43bde7a6bc228bfe342e1f21f1c7803a3d74f41655be55b350c4eed610d8e444ea970cfa80ec2eb5b88898b78f9d)
(pk 9 34 0x1da11efb5995956385b10ea56045ff55fb24331a6f2cc5c943ef79240eeb7c8acd51e47b78e426bf3582c518d755688815cdd11c814bb24ad9d7bc2e330c9505733d7e9f88494771a3ac7d3d5a072e888cc3213ee9e65fa3c2b6ead64b39cb0a866b36acf011acb91d8f23feb14cf4975becb3adba8b375a79453e3382aa77515855b59eed27c963434c3ec540d4fcdabf144cda97d42d90dbec055b4688f1dfd010dab62fc76f4dd69e1ca481fbac90c88fb84ed16f87c32fb7bc4204cef515a361854afa42a87ae2cc7c5fef9efad72884adff8881dd617648cd6e19237545b47f3867738b6ff6b9ac86ae04d67051a22f5039b5e80b1dd354bc3e1724b4d5cfa6556d2ecd739b472e9d42328c3cce8a499672ef4d5bf74dbb416ea35bb81c33eb235f7e21d525ac67a6ccd5b2e898c725d1b1ebf15e7405affd5927f91e92b1188203114668e8e5cec222e305e5737db8650cf61c6ac327))))
(br 100
(br 129
(br 131
(pk 8 36 0x3fdeeadb962b5d68a8c2b490582a5ebe25fce4b35be417bd0afc4aad73dfde043ce7a051c7b93abe7561e7a046d3f39c1c9bed1af08a32b3581da825958173ea9eed715955da0a6d288237a2e63f6af105ef0bbc5bcb30d9bdaa20f587bee752277e5dfde4e7bdf2d734d196c1736d36e5b0f2b23b88be7d8892f7561ea2efd8256070d9bcfbd25572a8df2d739c5d3a6b25998e79b0bed59ba44e173889946dcd21040e8e3272c2b6935cf68a49a251c3db2f973817e7273fc53f4d12496ca2d32efef8f1ee36cd13c0e2b72d3a7513a5)
(pk 9 41 0x2b01157fddda921b7dd4dae271112f5f5155b6b88eab9c540bdfba4aee0348e72551b4cecc2b150a99b9fcc1efb8ad99adaff61cbdf64f7f90af09ee273d7d0a154b4787afa2129c5563873e60e94797dcba7ba39ac6b3d7d08a5614fa62c2553bfd70ffee53b05f6d578b081c9f138be44da979aa3cadf2472a9ac228500eb86dce9fffcd8beefc72d525955878b6fa6b2385dc48f13072fbfa21ca3fb9a92c2bc26b3dc2bc7ac750aa3bb44e8f191ebaedccd24867d43fc0942ff754dd099c5cb7abdd25dd73be4f419276128850a99b798789deaf97d91dcefa6b09aee940ebfd9c470c928b6c3cba6f369364fef0f4ac7c3b39ce7e582e55a45b3388ff60f99f6c17238abd35f7049e5ab6fa7bee6a4b0395688f72bf2c209fdcf76a14b36f0c9efea696b09adeb53a75827e903a6d1dae9d36a3cf456b72b6b31d9bdb7f3d29eee6711d0d96b081c4b6975b081cac4b35e6bb4f123ea9454a55339e226335b9afea12ecdb41b34b7bbf188823b29ccee9cdad53d7b925ac8ae3e88d52b2a9bc367a4ec7b0f6c9163f9acd24f33ac77fb055b1f7d23fde1d407fdefe7a3))
(br 107
(pk 6 30 0x146563c453a8e535dd2f56885ef510f85c9449974328fe4ea17e37e91b844ecd124088feed7338acda6f05)
(br 131
(pk 9 34 0x47221b3c7bfd57f85def60b8dda2d84c03466b772c768d7b9eeea7a6696836d632d9e4381d1d3bd634836950e860edcb4b2b00d04de9d497f74ef59c68a3d34f5b78fb683b669a18e4ead3a9fadcd68d0ca8acd7888dd7537af82e3fd0d9ae31cbac5e66d43b4bba3b7bdca17229772d1bee4bbaf39448f849d2882dfb435f27dd69f8d41c2d6bd22fa38d69d3b1b6ebae21d1d3a5327dee74e0e440a8751a8a6c6cf79feeade23f89457a43169ef1f728ec562fd18be118f70941ea121b58a147209bd8d592c44cf0a050713f87cd9fe03d082fb85f9c0bc7f95afa747fb543a30bbc4cf6f3acec7895a44770e1b473fc0bb5a755b0fb3d0d1c4741a3961e739ce71751bdb32896c080e09cb8863eff7285c5a3fea938d65187fd644915c3a35e2699da2d90af9c6b7a438b8b2b093947f27388c30af3cd23b168763ef94bce7118643e789286946a6174707cd6075fba121aa311358d6bb839949bc52dd08ca349473fccc4e1707f7535958eaa36df7835baa4a1b9d0e3b74ec2209fe17c16abe5df944daa7938d6f59fae6b8cddfbc46e5ac8cb28cea5e7a6d1b7de694734d9e5b8f)
(pk 9 39 0xfad57bc4e39152eb97365505e9f86d5a8e739588e26c24445389acb305e924b23ad542f9054e87d432789d9e6a595f28e23eaa7db13572d9ed5e5f7cbcc2ba2924451fd3f1380aece3a4fd3ee150bcb3cd11c39d22733b3456d6348ab3cd379a3f89e3820ca230c72e5b5496c215b513851a4548f0e74239515b36843971d27d9ef9477a02bb31f4fa742ee57fab4bfce3de55ce2b1b1eed3667a2ae73b023e8a2fa8e172b66d2598d82f2cde9ad9ad7339ee5615f39aa15daf109f59364f83944fb0e3c0b50d1d350b9ad82cf4dbe55a8e551e1f690d89cf3e705b73c4cc348746515e8d2e1b25474310aeee728d2e3ed7339a63c56321366a5f28a7bcd9133de86ba4548684fc41f190200a4bef584453f5aeea2f787cbe2a97d19c56e074e8c167be50c32177b1e47bccf3b3e74705870a924a30ea79a6cd3f6689c87db43252b8c2ff7c9ad1d0ebe3b0cb5cce2b73c6896de516d))))
(br 131
(pk 9 27 0x349b60fa8e924d18650969a70fa3cd9bda0fbcb770b8c4df393944cc43a5850180e51c3b31abd1db6861935a53de5bbce035ba892566f4a22e098538fa247a4b4128f882338edc15664a56033aa9f94cdf46e35b8cd1e0adac9cefc2f2dc4c51add0f54d32a8842e3947b8c5b09964278716e273728ef88566580b0b8ecb49f3561bfc5b7a3edb61329ceac326a4f8b4d662f6b8cac6b6d6f90e1cd30ad281966131c864f51c35491244d721e89c26668ff7f5a742d139447b6e2671610e51cd4153ab30a6213287c6427d5e76ae5cead750b966ab54607475aa5c8b465fd8b96d3ec84ad0ec205d03751f864ae5330ba6d2533158276e8ec9da42e19a197249d13505c26be4907aa256f7bba5eccc942e496956cd50ed9389d42cee9c5b25f2543b4a1d3c9782cdb86430fc72eea1d66ad8f781ba928dbd6d23b7292439a787519b492a1f6e8c2e5e96c643a8e4651c17dc24b3db0bb43ae956b9dae2b6fbb44c29a58bdb5857b97c1a7b740bdb5605b3354147275098ac42ff2f97b16da0ec92e87e202d13ad3c3a85f3a6c8b92e06ee81)
(pk 9 41 0x23892472b68603b31b4b2158f4be2af42e0fc428e92b747fa8a487d67f5a494396563b21a6fd5b1547afe6c18e8eab12619e99643d491b127df2ec528cda2d0ba192beaeb092eb3e31ef5fb515c97b3330bf576692b8c6385d4f0187def4373efeaa7e75439bd5a24808e93ab3617971cb15be6a999a65124d68f61c16bf3542f03ebf5d774ea86267d9d6b89749598c89c2f7aa4706524b7876133a1b5c4ef3f50b35fa48ac49d25ec75132999d0daa2747a7409b2b7587b9cd5f9af3598eae25f48fdc1457ccc0b4ac4e66d040c01fbc2e65b09e71e09cfb6d05fef0b8cb2533ef9efad927dd6e7bb5358b25f85fbde714da4a384d3ab936c1394fa267eef5196f12582cd4eadf5b9ad3a971655a872fc8e02534f8f76a85e4ae50bb48ab8def36bcdfeb70b756f57acd585ef628c7359bd5a9b5c89b2f9adcaffe715516936adde6d7573896f2e7d7a1ad3e26249a61ba947d546874785)))))))
(br 161
(br 127
(br 120
(br 68
(pk 0 0 0x0)
(br 98
(pk 8 27 0x1d75da41d11123c21233476d36f1ed88883bd647d144b03c753114fa9ebf2b747ade02cd4765371bd32b92faccd259a84baab4f9f5134de15362dcb700dd68b64eb2d3ada80f4dbba75f8b9e1b946e4658fe75ab886df05e209b5cb251ab36cb63ab04140796f58534ded366f359a83b44456e95dcea6640a1cd114819aff4e231c7bb11e915ba0dfa815bcebf4cd75777537aa2fcd073403c2be4f936b65a44f057588ab9f224c31e1ec78892bacaf32fbee3d072d4c3ee0d3d092dd4d7fa509356ea6fde0ded8e4aaad6b82cc1a6a6def80c629b37a7e4aa4eb074cee548f412ddf767cdff53e81e7adba5714a3c49d606d4b35cea280f37b49ac96655a0b08ca11cbdc15b3e91ab577075b2d55ba6f7a80fbb1366583cf)
(br 107
(pk 0 0 0x0)
(br 131
(pk 7 27 0xa26b0fb7f1961b0a43bb63f836da4ae558e6ddd8d8a5975cabb6f9286cda061ee6f18d71d28e91d832b5ab91d5160929b49ed0c03cd69612e9c8721b475c603cfeb3c525cf6e9f9c4e7f7)
(pk 9 25 0xbb4794f7c3d9f2ea6d23cea5670bb55a123a30daf7d728cf766aab8cb03f2b8cb2f6757a6530dbef5ab48f616d67bd0e53f2bb09106cf5643c6ad44e5a7b493ac3ea28f3d591e96279b5af6a74e72c498fc783ff2573a8cb1b63c95a569ce29ba31e9daf7c82c7218bab589f236cf396d2e54912358a3d42a26d56875e112f3dbda893db5d9af4de91ebd9e9cd9ae6d226fe392f6534d92daa91e236b087e476edaf0919d0c362d24b4c7f5b348e9b6fb701e35f7025b129a859e43789d4d3249e9a9e6b5e51e3614fc16f588b0eadb88a313ab3f5983f4da9bb7475aaed0d9bcd476222d8b5c6d7c78cd756bd2cbb7110c1f4a32d4d1db4ab6e52b99b639bd82f7721d5d4d58e756bc7657bb6a99a27b58e1fe1f4e6b37b2bb14412a6913a99a4f157ea9aaf66ce9d9a188e749e8cb1decf862291c87eafea292cea0bcd5ac8ecaed56bf3c05a7b3a8d6ece5ebca445f2244b513348a6f6a109c2e6ad19f0cde116a1ec7629a257369d53ff70a12c72492eaed9b6e477688b5e0e81d6b88a1a711c25bba8c58a0b41a7e71d9)))))
(br 98
(br 111
(pk 8 24 0x3d1d3fd05e141d53facd40fd562ad67367cf75b26f0ba5f6a351aefcd8be1797b0c4ec9bb317df267b57bd34e1f531b6f6463def96dfa7de6b96bf017e81e223575a7e3b6c4de03c44ea53c22fca675338a42da59ed5e69f399e7b1e3a9cea6669175be45a6d2567b48e47ae70b789acc80a7a6f83560f7541fb1d82f40d02e69cb520b4d974e98725a5d95ddd0338bd1d6a69ee534c033b14a529fa6647a53df669a0c94cfd7849b123d2193df53669b492a9f9e2961558a6a7add2e9d63c7abf187a92fcbabb72b6d8a0a3d6f61ea933b141576d4dfa7a3c3d537f82c182f7d6925f973)
(br 86
(pk 3 4 0xf584da5f82f)
(br 117
(pk 8 24 0xab3969d6d296bb68fe036daede27df79ae7a22f186c20edb6dbcad3d69f9dfa99445df7b4896a5df82cc9d3f7499b7db52a2bde3f9b5cb33e08d676d255bd305097d73be5d4d26da5be8fbeb71b8f0c5395e9fe6855dbba7310a63accbe4d6bbdb36bba33a65e8c476e34ff3dd47f7189a9b5ba03cba71051d7ba0fc366b062eacf33e8b42f91d7499ec7acf01e50b4f74cf650857ca92187586cd6953394a6a286d26d59d80d0a70cce52d24429a17d3e2333d94ccfa2b14baa203691155b9839aef2bba0a12756a6f)
(pk 8 32 0xb9e67b513e4fe9b358a08f7a7357377e0df5ab5da2ed42f7b982a894feb4a826b7686d3b4533c485f95df6864ae9c16eb732eab26787abf19414945f86ca7f66ae6a239f721eb9a0690d33be929a82f4fdaf87a93d7645214bfc2a9e032eaef557c45c66f0cf6fe8305ec50fbde17e97744c132c0b2bd36e73797ead03c5fb3c127303da6142fb5fb9e69aa3e9044ffd755c717735b61edd3fcabf8f57db222e334cde03d3aed7587419dbed72b8499f363b7bd7ee6db256ca89883629853dcfec1fa1f5a7e6f1106d28947b1eab87aa7e4cf7171dda6baa0dec97d3aefd9a6cfa82c736b14fbae7990ae2d89e67b5d9aa7e5d40b46c0bf7ac94de2255094dbba3df96d029992ea1f597f55dfe1))))
(br 94
(br 115
(pk 9 33 0x12bc1d6b124158491b499d774367ab6588f941b1f66849fa1d5dd986c450c6589e6fd772948c57a21f0753af1fa55857b35d58b3fa15ecd5d8928e59335a61768e35a506c2d985795d9ff7d63114d7e36818afce2ffe451eb66c79d6574fc577a310f6cdaa33e229fd1668631e288f87427b188b23e8e515d88f678457493e83a367c985f23e062ad4462553e74a3d0cda7d47d3c57750c5e9290df494fa9ec2b9f9624eb097897e1b6101b35237ca894f0e8c4a7ea18b54160ea7ef512e1124154c0efc8a6bf30be69e67a7f1e4783aa2e7613ab71b492927343b66cd3b99ea0d9a63d3f2fb0bb5c73d35aed0e895c208eae7e433b2521e913f50962e3669d5fe01a53059e23732895d2473145ce19883d80caecf7cb8e50c321a9f8a7ea65289eaedf67521e6b482d9f6614c3e79912647294c93db34bf6fe2c95c455d82da683e24f5ce0af56f)
(br 117
(pk 8 25 0x145f681a50ab3329a74315943d3f29e86863a873d0cd671fb0f94fbb6af7c90ca66fc06679d87cfbbbebdf1e8f54b699ed233d499ca6d2e66de51ac7645d5f14c25f4fd644525919e527b4f3697de21de126618eb1dcc99cbecf18b8ff629cfcbf2676414d0d3cb2759117ecf6ea1ed08b2cf75b962467b9b4a482fd4b099c92d28613d6bb1153f668b22584fdb788652d249369578b3d68e07de975e991183f1d92d9e45b49b645a7e313d472486fbf0ec7d9d5e6924bb86a243efcc2decab1083facf4e74ce75911888a7588a24d5612c90d4fc290ccec17cb48db9ecd04f8bedc74fca7a993f7328924a68ff4293ab54360acd0978f591ccd51bb114a7b9b5)
(pk 8 32 0x117d14de9592ef597e7af2d3f388f7b50d36f90450d77d7c728e17390c28a52bd53f1d95cbafa2b21d248a48be534faaed0e73ccf71188f92fc63ea08bf0fcaaa2ed397d6496d8aed6e393f673ecec530c9b2998bd03f11cd733781b7a0d856116462cd124fd9a1b7ab3c7612d410b4e8879f2bf093342cdeefc15a87d8f7e4e4c2a6e62c84bd692619d37a38bf3d09ff6cc0965a9f9d3faad057bd388f5abe50c2576c3aa9d35b680a7a6f50975da7d494c837764ae3be50ce2c2e7d5d90537afd33d2b080bf61b6225f39c5da0bceb5fb8faa9d4db35f299355f3e45f8d75ca6a7ba75105617375)))
(br 117
(pk 6 24 0x97a43ebbdbe577ea24efd0d93af5d604db4e9bd4437a680359a78828342efdd6763a6d23a24be06fef0845579d6d46baf335cce2f7)
(br 90
(pk 8 31 0x4534d2b2eb7694fe88bd52bcba7137a8fd25475c69fb346f03d4237a98ec4f65af78de7ae76913dabd3f7ddb369af51afe29a3bda7d37b9d5c01a447dd9f50d7fda1b8c99ed72cfaa6f937b9cda034efc22f5e9db61ee5411beb49414df7a0d44a74229cfdd4fa03e467aae9c52c7db94a643d660446ec2dd5359817d1b0ae96d7a897709ea7ac77c403ceaf11261337d57cf175b5)
(pk 9 29 0x9fa5775942013a750f5fbb65788ce2f4ceb12ea01390e9feb4d61ee701f771c3f027df081f7ffd1da65f24903c0143fbaa6c90c0f2f9db44ea7150a58fa1bd57a3dc6daad405957a597cda2c8bfcb35a9ff4d8a98c7063fdd95df5a7ef978822bc4178c7fa240bfb435ab8aecebb3ae89e2be01a2bd0c1ebfafb78955b3fc73c7dc5168bdc0fcb2447da580ba825e2d46cbc4b11ac3fc2249abf4ea3601e7d79aa023323b267dcb4aee67be1e437bed80785efacf393d4d380fdf3eea288be817af87b568469e4b3dcd3c757accda66ba84764f19f9bcf159a18919db6788da854d06497288aa6cd7cbd513354a85d394e4b53dccd3b233f7e1216b494f690d1d6b14c27a8af129d4f692b2e7c7349bdceae7694dc70deaf28fb81fb6491bb5b27f7fa884860f61e1b3b55d3ffa258c566f1123ed041e0bd4272b78a54daab36c4834fa87bdc365a0fd9a08bfe7fa7b7bdb3ec537e67b50b952309ed5793c96a7b99c89658ff4fb0cd9997b94d3f379abcec6586c2488451eb34f729a12034f88d66d67cd9ad0a6b7a883f39ba810a54f7cfbbbf33b3c76d77882f515c75687b599d53f096af379ac367ad56b36f5))))))
(br 131
(br 121
(pk 9 37 0x23d0cbe4347f4e294a2f92959822b3b14ec1a9a55e4925db274ed901d1ed4944ed0e75efecf7bca3be6639c7b0e76428d9f51336a0f65ff50881dbe27a19982d1e976ad10f97cba6ffb2cf317de6fd840ce36cb7dea3b7cb3dbfb14dfd4d37c4f11538a471c741d971db559ed97bdbf365155e6abe4c5d92f88b7c86768767b7f17fde0981810a0bb75e1b63d92a9e51537ac56c2876bdea020e82a760cdf3de16c725c0524218100e49244d1281a3a6f01c3b45b2df3bfe567d9a587bc0632b7d476ca7475af7a80b9c1d54d58e834b7f924b67bdc42b478df8b72e3251678445b41b944b52dfd9ef7bfc09579c472e89997d638640612e775fdd0bf3607e6b0ab0a1b35615f5380fd3936e2e55d80b0cb975ba735038c593ef1bd24764dba7cf251c5477c5046783a84b9333decf2d88681d4b987589e86d792f912b573a3acd6114b9bb4e2f54bcc31e0fc1aeafc922df2f93686cf02d0f640b707936a49d7177e073fd9e91827c8eed361fb32cd4c59eca51496cb371b6d44ec1a6926b4313f57b4101075cebb2903919747)
(br 115
(br 170
(pk 5 21 0xaa2b436961eee4955b35aed3a1edb3e7fa4b15be6d098292d82d9)
(br 109
(pk 8 21 0x21ba73d7537b2af249aa0ffcb4ba725758881f245302bd05b0a7ecd1eae844a936e20d25496fe7f6903b542bf72df3cbe0b4f2dd8a0649b7649713e4924abb1ee7a3ce57fe93ef6529eb786ad8639e8543c751352ec936586adb943fdd94f7f9aceabba1a1e356a719f4f6283eea5f35ab643e0c4a0f9bfdbab94f2b432e4d95bf1e72858659733dc44f6150696679f7f2d267b187ed5cfbe9c86fbdf359723125525ddf24a1eb037fd5d065b04ff97bbac56a1008383e9611190eb9e168605d21595d0f651d53f18e4b3882d2415f7f522b4358e4a4f64918b4dbc686b46a3d0cf50f29ea9a7aa486bec57b94ebba200f9e978ad1a67dda887f4a6785a19766ac636e1a7628df354f688c5cb6e96041574d3db9d5ac9723b4357f774625fa9a1db8bdca703)
(br 179
(pk 8 27 0x1dbd613cb150792f59d6275f500ff068b74b458492c42f09e63aecd2cf49815e96f3a5f032e7b4bc9070a0cb894f4cf9f236b5bb5eb4509ec97697c9375b6202b3f11adca3b72c061f7d916c1512504fcfeb19f02ec40b6aa06addd6f4f597a5d0dc71ec19f734a5eed0171deee34334d2e01a53d2208fb844a0fed8674c86a06bfd2f3ad0debe494d63f8950350f0061a2cbe254bba9f6c118e0b5b956d88feeb25e389601b35b8a445f6917b97c75f6ea83849ed03be4d622d297dee179da03a5113a6a26093da5f26ba28d6da56092020f9225acdace28d327dc2631fba0f5ac9583d6d8b0f0f6e32fbba7564a5de2f57c916f73b48e114b949759bdcf722e51f1affc0a0e31c6b43b7e7)
(pk 9 28 0x219499e0fc0473a52eac5971940ee56f9f612a94367a06f59bd83e9655e6fc75298d7382cfb073415cb7f14f28564487be21feb6e0afac6513774754bfb8be61eda228f649ac85e47a0f67c6b36f9a077bf357c4eb72c53c37cb5cb8c1ed7c5c8111054b8a60be3c036748f12aa87b0a6be66e091e03486ce8aadec4b55f0c5169e47cb9d69445aa130323ea6826ed6b275aaed7b8a208d5047b74e97889164350c7633e21facaa692f41b8e87aa64a754e433557c5ccebd275ac9b52f7ab2634866a9724118a5ef50308b8ee9d9a5c916074a08bd3ee5c05acd2e9ddaa781cedeb3ab013a78d25de805add4ac02e18f7b724de0760928a7cee937b018b291f742dfad1e81a6a94fed33e558857a88b6b67c3d867dd38036dcf1a7b67d1a46913ef57493a8d4a116b23c567a026b66b67e1a9234bfef44f53b4951ee5b7011177592f103a8f2cfc74897df9ac269213dba732714d32cba4da6b241e1d54d3fdeb67c6b4901ac729db2cf1ab6fe7109b7cb619))))
(br 109
(br 122
(br 46
(pk 8 25 0x2eeefdce555e517e4639ac8fa1437d92876b9a788a2b23672a5894ae4b1f0b7060fae9d3872156b9a2bec94f74592ddcd3d06351f4747af71b06e5c5cddccf6ea3a76a6f0e406fa84acf6a4b5312c6ba435d73d752847ddd1e915066bab8ac750bdd63553070ea923935afe508c72f6711ca0dfe1f892072535a357743115aa4b718ab6f27b2af5ba5d1c8c700f4f6a0fcf7970dcd88e9eef4d6fb7550895bcba6794c1c2a08e0d37b25ca08eb451623d4b8fbad9bef)
(br 98
(pk 6 14 0x2faedbe6fe82ee97444ebbec94db4177291976ba1fc7c1f5dc18bb5f0fc32ef95e8279686c3e6992badaca2974e29b65fc448ba78d613422f7dff779ebba6c6b1f64abf88b7b)
(br 104
(pk 7 25 0xa6328924b539bf7d87db6a29bcaee59d3969e90e65bb924929559eea4bc976525d09fe31cb67f92c8c536ba46c5257f9bc6c497b99342710d874751d7fe0c1d763437621fde50ffa0c3edecc249eb1eb0957ab64925abfadd759bc360e88a2587e31f41)
(pk 9 34 0x29e66c6abfadd7b9a8e0d0d5d48d357faedb65f61530c7073415d7bf4e299bc0ef4decee4dfd24f44b1a2374720fd067a96919bdda71e80e8d3d4bf4c2ea375578d49b4f37b0750d06c231cf4a6d041f9bf48def1951ac556d765d03f743baea7754db107a1284ba23d6349a9e94e57494bce55f2515ab64b0f8a6a1aedb5646a3c5c838c767b1d383872f5c6cd613787c8a3a753ca71587c94d67ad56bb7de20e6af56137bac6c41a6b2f92ddd17daab624c187c495586ccfa162af6156ff12bfce54286532ef1a5d077b91d4a69bda0cdf5ed23710a094f09fb6699a8aea6e9d2463a1bdebb87cde3ad09ddb74495d285bd8cf6a7ef80eabc757295cd5e86e6c1459ba795d534a6afe91a4add5d97542f503bac222db7b3fd57859ca6795c7ac0dff3df2f7d92d8e4bdd38ecd335becaee5a9a538a70392cae54d1f58fcf67a514d6355f2b187d152bc1d7bda455ba8c4564a692297a49aad22d7c882278fed725678c342ea7a1f0e4d657b621a6b11d2b5d9e57862acea5ec3e2225afd3c5ec5ed744dbbc9))))
(br 126
(pk 8 31 0xc92bafb5dd66b13c5623863aff4e15bd04662996dfcdb2d8f68a07caec7136355f57694fc973c1ce9bbb085f11c5864387e0c206bac39dbff33f943e14bdbba11574f4e6c2287422fb9bfd0845d28637bd9f0d392a903f96ac73d6da69d0e1b0f869c56fb3ef37fc7a07521142963e10141ba8863e754b21dbf93d87c96d2535b018be4b35c4513ca4ae7bc321cc709a1621e97534940744f9e5bd05dfc1f82dbdb9d772aa468703f46eb94cfe9c447697a18acd5a2d24a1ed14f6ad9d563896751f03f112ad3f2e9fe3ff94d686fb71a7ea43927d4d02a5a84531f251e859311d1439b1c0b71f4edc09ffe114ac7e0e8ae5bb1d534875f2a6e948c1664bd08958f68a4857ff0f9452c4b7556c06e516c5d1a71c524249377f0ac3f42a7)
(br 98
(pk 9 27 0x7a1e8f757a911f71ee482bdc41664839d33579d65e039fcd2b90d3158bb065197954172ce3ee4a5ca1c0e063d03eb94f0ffa5efcaa7872a2d08ad9a753549ef795c165a7bcaf0fe651e3ee1f3abde5647f7a871e9cbaa7613dfbba65c8bb8f5abd4a54167fbaddae551dc3eb0e42252f50631c16a2b5c7f03f74a79f2f4d306366af67b5359b67c806bc50dcea2a497c390fa71d8e5eba2875a15174abf8a43f3ada4e23137bbac2410a74ae472cea0fd4573d0943abdd68601afb083c50f5b3d9d7be0f548d83889a7de3c7a712e5ca3b6796e859a6d20702ce5f26b350daf8ea7bab26fa85e2c95ba9b1a72e88a6f36c4f03e7add4528baa356841615ed8b3c149631c0e5edea756f9352e57cd554d3a95d97f3dd7c95aef5e9cd52971a5e5f7c9724a7f1abdeea5aeb77a9aa8ba40bd95bdf738f579a6d27103929153)
(br 94
(pk 9 27 0x1bf88fdfbb53c76a1059726fd0e6b2871f19fab0cd5d22ef3f94d41a7d4ddb1597a0bc32f2e3c8f2b2b9cb15f58f41c15bd1537e63c3f3a7e36c4db3121d727c8bd96ab632e9351cb535ac64b0fdbc5034d6180a08f49152017fd564bfb0ba84434f5fda0690d729548b520b4383f3a9a9726b43a2679ad0e921687c8b113aca67b1e0723dd30b40fb13543358f5720ba2816efa1d8e5294525080e75b7ee54d3a925f760b2e5e977a50e3d1f3ec0fc6dbd52a6eb691d8a488a47c3987514cf5755e6929a251553724a261eb864a259fe650979cffaef7c45a5936395b6913d2bd3119bc62979ad45be573d49471d576253b9529625bd0f8753068e5bfbfff8ea6ac136ec5296390a0553c91a8b42c7e757f8e5dc8d59250f03b36148f8ed5ed87cb90592a5e3bdf24aeeff5d8d5a7b0177df25c8a5be1f251eaeed2fd512c928e11d2c9e9ba0fcd5a114fbb43dbd9a55357625a1f8c91b944712e8a1dd52effc4ba7d1d9f)
(pk 9 27 0x5cbdda655a0cdf51298621ea234c095652356188c5790c052c4be7b21972cd0e7dcab51396d655e20d223e4e57cd753e98d5efb3e1c98e512ace2699078b4f0fe3b35788c7113a97d2f359727153de81a749052995e0522b3cf788e1fee2add32b6dedaef9058fe35072eef545172f92497d9e042af4b540e5cbe495ae6f6cfdb9125c42274daafb252e416f908b53d05e536b8fe4b978b7492e34fd87fb9e94956ea6b2c714f960b6108b5039537ec81afb0fed9bd8d4e229f96b04a57b1d26b656dee71861fdea3e4942cd30b9ce20a17f169e67b28ab925b3724c915e7bfa66a5303a7e6f8f0a7dc5302c925b0a9ebba7e032efa823618e2923b5c578160cd7866b029bd4e37a494414920b38bd3437a64cfd1e64d3c0601478d9ee0b362ab43c14dbc8a0b4fd9252a7d084fc22380c86be05aadaed535829c6f488a529ee2996392487ab64a6b5594112453e772d4571a3af4a1031eb78a6054f7597)))))
(br 97
(br 123
(pk 8 29 0x1166d1c9b42d57299f564f66fa965d36eb75926f1d59abc75757ea327a10e3a28233ee66f399336c2ed4fcd213fddda2b3cf6612d93a4f4a4bdb8e2d41a18edcef79a9c537aa1a7d63ad537a7e5bbd4694e194bc07c93ab0bde9b76aa869c381d9a8eaf8eadacc234e49e8cbb45938ade3c59b5418ed76f79d50d1a64fb8d366cd2585a3a6b76813fcefd495d1d439ac9b130381607438b4d671194adb7e13491c741253fedcff683231a0a59282de9b65363e035d8231249ed0c13b709fa58a23cdfa585e981c167a036f6eb3254e0f68dd25a21298a03516f687aa3d9b649acbebb0ab4ae9c3d9eb24be92d5e8705d9cb9920b4bc66e903a1d0def5ba7a0bf59d)
(br 179
(pk 8 27 0x6bf1cd463add450f62b2aceacda193d3ec26b705a3bd615a98d3db6af1aaf805db1a16b8faa09b541c2ddaa0754fd8c7469abfdca9deb774be0287d209f39b6137394cd65e4bc0e16f5fa9f60546d99920a4d2edc4a4669b23a0a3329cdafb3c4ac17e9806193a8ccca46838da13d7cff8777f065db50ac75959dbd1a9e31a7bb634d6c0e8f8a60f9c1276dea0cd3699783e69a5e7f958b4fff4d440653d484cc9bb0a6f4cfbbee2b7cedf01d196eb2093cada9c5a8303fef2f7d9b7aaa2b5cd645bd576a30ceb03a5)
(br 88
(pk 8 37 0x683d39ebd36af0d834fc6b752f7d586686b6fdcd492b34fd639068b2539ac140a051a14a182fb9b52f71ec872933dc6a04b28a0e48fff74324c3e037192bd36f9269e01b88283a476d74bcda7164b6cf4ab0cfac594fe3ce9c769b5153c7241a1b24809371a31ce2b30571cd45935b2709a4946674f929671b4b245040e0b19bacda9780c727a4b3a25fa9dad28f3538b0acdc68db70f7bbf1d996595fe6df736cd64a562dbd5a459191a63c0e0b5992bd4f51997)
(pk 9 26 0x269eee9ccca463b8e2c92601c6a3d6e6acb84d029d3556ef787da09ef0a030caa5be865d354a7ac02539d389ab667bcbab76f9990c1566b1d8a714ba75ef2d23cebd58d20c07979cb1e530d36f1ea5c746a74d614f49ac08a618d52b43031a603870a71e4966954d62b71dda3b4bc8f868734cb96d10e5a42d2c6933131a62ca5fd2df19154cc0e47aca974684c4b958ba67aa2db7d9b2f3575cb7526b0706eafeb3dcbed42ecafdc4f14def0d59789bc2b058642b3bf3309fb955ae1b039acf7c94e9925d25af8321397275bcebdf0df2e15757ae8ada158571e9fb8e6a0bc4f729486437c67585a5103132eccb05899fb90d651646befc167bfd594d3a19b8e6b435f1eebf92e53b2c462cb2f3dc0c76f78cfa3a6b6ba3497057289f394432fdd1ab7098b6adb5dbee5497a3de19b4aad703a5ed938b482a5dc76135468092d6e19f535925c4bb71da6db6c9a237232ca203520d89b3432f5438a7f700fba9d35a5))))
(br 123
(pk 9 33 0x714da740743bc5035ca6d0af4bce2192ac720083a5e6d5b956fb8f5f37b17fa701e7e6ba4f5a4b96c4628735bac952f2bb3cab352ea5e74abcf4dec92d510fdcb14ba9f9596cbde53b54f4dec92960c9240ee51caeeff71d84b93d4fd7652a2da759ac05a4810faeecc2f94c7db9c5bc6d250756e89a22a75aa7288f22fb92f73a2af5973a4e28d2d803cb8b6754fd0ec2e3972de02711314c05d6515727ac3ea28aeb4bb8e1ca69f9abb5b617e8af502c269073d7c4daa9a539e9ac9e514c30e72c787cbe47e9349ad9ee52484b87b317c7d85aa0429a5ecd68f72dd8d6019b00b0bd4a71e49259c577ef1ea1c87ebd890e72e96abb57276172030e9bf70054a5ce21977260d43b67d63bfd6e08d4216e81769b4f66ce2196fdbf9f71a01f7599cafbc51a6d65381f0276059432ef7f78ed5c7cbc0b4bd3f863dfde2cdbf4adcd6b9e7)
(br 179
(pk 7 19 0x3ac56bfee169da5eed46a74943be3b092f34c5ac3ce7bb5619d667816a7381c92a2b75d9abd36c5ae7769c4dab73ac4dbc77e05ced66a8adecabf9ef58c9a40cf5969f20ee707e19ad1a4b4507f09f5a74beb73d0143f5)
(br 193
(pk 9 38 0x970d9e2cd28542a43e66f7b345b28b14a689a67af6afe7535925369629c22b26f5f0eb52de6d29c2f2dc2c795792837ea92fd31e6186cd6c44b0a4a697aad3d3ac73592a7ee39578988f334d97d7627b629f82fc91e53828e5b166b097b67bbf2af6aac7ed0588f75f711e5d5099b5414536e0b7bbb764532f9bd9ac2539cbf2ed58e756ca9f3a7f925c437b19b1475a2979b5b25f8f35b8e0a6aa493b5fcb751131b66db11cbdc1ce3b0d98e253ce23b3d582f669579bdc7bad6ed56c82e342997cb76f16e3cb7eb59a352bc72f76c5a9aa2dd7529ce79b3fd24d46d3abb5bfb591fcd6fb7fa1d87963c4f34f5aec641accddfb5563957956d93541d3a0db524deeed2f9cf1a2f9d5cef78cbc49b46857ba74ebb70c789fdd08f7577efb6a9d60f636a4f720e9613079c2b4344b75839a5a8bed614d6def046dfca762bacd6a2d7867289e0fc33b05abeb314b56a967eed929fc9fe29a25b14bde2db65e249056f0217defced719a5e7133c1c5b23db5dae3baced1306ccf866de73e084103a1b9cbeb313edccf8d03e363239e3d651cfdb845ba9f904dabd)
(pk 9 28 0x7a2e43d53d7e3d3f430259b5004a09e8ec950dacb9d87a5ca5ef6ca3fdc8f275729fb78654b25d3ae21da5cdf92ce2ad8cae5368066f8e23edd2582cd95325f533c96f794a851fd64bbfdea6f5d8235982c875f3323e34ff3654f8f190cdd65205bb1328a00c3c784c564af57b8f7b3eb4929e53c53db4d652bbabbd57b8d88f20c38eba7ec40de978899d41d2c522681a9743882396c748bf7647fab8e6aa51d7dcaa9785a7517f5467c873122d76eea8a55252b359a5247b17d57856a70282a7897d3a960954d6497fa1d8a3adda5f1e4ecb96feab32af29dbc12c504b3eb9d37b28b364d9abd7dc9d53e3f49ac6927a495794e045dec6186f8f7a599a4f4145386e375bc5ee04662f8bf0e1b37b49263c3d6920db90e345f47ea91e9d2d81d35899dd1))))))))
(br 129
(br 121
(pk 7 19 0xdee6d786f334469df905ef774e7d74e6ff11cc0dd66a75ea8b2325475e2d039a9bc063309b30ad1e7ab98e606699c7d3936e22cacdaa1675e6bf09af496c9d8def92986db227b7c0ec212ad59b5415c9f5190edead966b5e26614fc25764461f7bca472073afa739bd45966a752347)
(br 200
(pk 6 24 0x379cdbea17d857d6877d19dba75ea5d14fdd367bc784cb7472cf0b5c24d76bdeed7dd8ac952f568cae56aa6c31f70923a0ca88ed7fd609b45fc3ba71653ab3f901)
(br 115
(pk 8 29 0x35f5b0f4fa494c3fe95724034ded2321e071a964496b396c93581dd6885f5c46fb454f71d061f5d8dc8c7011ff546bef667bb8a3c49f97a8b66a945063f5fd3581c3618eea165a84d2a78ddd995bf72dfd467697d2abc47f6cbe4084abb13587b56cdef7c8ef653e476d25b14a76578767f9052bc54a45b7bc63988417173852cc4b6e5be948c2c97e6b2ab6aa69ea034a7ea85943d76f712c2b15bcf14ea7e497694c0e8f5db55f4a5f22dbdfba020959248b2cd7c59479dbed17d9bdb2754eb9dea52f908ba204525b7b9c5ef7a34add25f27a9d031ecc593d49cd18aecb72a2f9a9d5e11278ca5ef7ba384ade0abdf9057311ef9cd13)
(br 100
(pk 9 31 0x9b5f09056cc9b150466997b3382857764929f77523e74532e80fa851f7cd331a62ffaa5ead36b0bec92a17b96c75c3cd2948f093481d50753b3692d161e0eb5daaf5eb3d764e27ab56dcd3aadf45426b1167c14d56999e3dd6c2479580b46b46a95d9bde1bf5525f67a80fab6e3ae1e0ee8cbcd559b695ad59f9d6952c77e76789bf54e2264d856a2937cf67175aedda2d8fe4bd29f84c056ef5732ec158aed1886c929b599cfe42ffb8b6ed29610935fd5453dcf73b8f3e67e516d2cd256e01137bde8772c515925664a734dba96b9ec41abaefc5dfc8975b5464871cc15fb9b79ec1492f90ce90a6bfea47f7e4a368d8da1beb1eba68a3f9ad3a59db8e73ffa15413457f8bae7a42b0e5384ff934fd9addaad3ad2a5e317b87fcdbb951d37710e7516d8a72d156a4aee3138ff653a5e6b3952b4cf92ac7c4935955da97ab7e93613ef12fa2739f83eff2501d2425f27aad18bea1def09b68760cb7a5ed8bb5f38415e12c2f97d39fa8ad02a4d26b10a6b6dd9662abb24b8843e9f9039569fab4a66b7bdf545da12c2f14bc95ce3b759b4bb3a0495b747)
(pk 8 25 0x1a46a1d958671e750de67d3818a9d25f56c81a3b0a1b3d9b1a89067ac1949f70652d3f1bc05d266edf50a86edc330666daea2add28f7315f888c6a075d928cbd34fc1d669c4a4244c12895ba49ea46f7471af9bca62677f9689e7571bd32fc4a18e9471ab34fdb713650454bf4fc3d47b712151b1eaea0cb7838debe28a325fd3c09b7f68de7ac78515656c2fb9ae520c95b1542e3257d6933b348b4fc0e0af7478a67f330b426ed05e490fb5dbe523f8286cbf5b91e1fe43485359ea9ef4c5608d772f9d81deabb50bec240e46415bdea5f2fc37f29f81)))))
(br 111
(pk 7 32 0x7c93f3dd38b52ea78d4a93f3538babb5b63b5f84d92e6eb6cacc0eb681c446a75438cf0623b34b91a27247215e64eaf6c8cb7a65fb352315f38737519193ce5d4fc66266dd3e6c3619a268ede0af66bf37bb4bdbac0e2213399c633af1ff2e9246fd011f2b35f81e8f516105)
(br 157
(pk 9 33 0x8fd56d679cc970fa1db413a4e62a57431907d28e7bee52976b353f064e4731ce7e5f88ba743b8c7236894bbeace54595d2f432566db82adaadb7c728723348e46d12df439bc596691e452e7bc7c6d978cb0ac8cae864b367bd361609649adc67302de8c723c6f73a114f732f3646ecdc68fb7dca09d25fb64725d7f91a5d1c92dc417d39eac88c7be9b34596bc4323f488f132ecd11f0e34bd8231f18e6b16b7c727acf157f8c8a68feb0ffcf36a1cd99273114b9adf571e124a978f44b8f1f08966dfecc94d888b2b7b307baf9734891cacd9a5ba5972e7437e11977bd933675039abd62cb9423af0948c4c0b65db5fe919cc54ade983072b7e9c96781470976ac7acc4f168de0fc3168dffe9183ab354d2fdb426478191f77336dcb716bff6c0eb58079e39a523f7cd3ca7be1cae8e6481199d897cf03ceb2b6105)
(br 117
(pk 8 37 0x234248ea5d82df2f81e0a227d80d2af0191acffa23b9992ea1cd2e8e769cc44962eaf9d59b9261eb0d8c81c4b6cb78e6076a5ff1c267a090767ab61f18b5dcabb299253f1168eed7db0f355fa88274bac5adb43a3a3b04e497454361173051af12c2f53d6f30f678c5461db826fc91687152e8b5b66f1da8d3c06724bfe3a5c979f81c0474e44565f127a1353c1403c45acd803dbe1b29a7eed0964a9eb769369d78e22661a6343ec3c9234ed2e133c5f42877be44736f9fc86d2663261b79ff6e6934a3bdf7619add2e028d096b9bc7f28a494e032ab7c821fd2f2a80ca722db26a56f91756e4941bfcbbd22fc68491f3c692f9bf24a701a0d452e5be39f5470436522a6d3dd5)
(br 187
(pk 8 43 0x2bfc92e32b7dcb9e6734d3f56b8c475e525d1668d0f9a66771ab75e21aa4b729cfc492eb32e84f68a6def7a1c547660d1248b5b61114a5c3ebfe3820f2f6552ac96c22dfe5ca8d617ad93ab2f9f3922fb4d4426431915f96e321f6832a738fac8f4896f5baf2516847d47a8cc39ead7e9150d6cf248b5a50eade388b7a392317ebb075ae674369e3b652ce5db16146824648694c442687256a124b297d1c57c91eb560ba729d3ac2a7f58468199d5a49ebc6c9d2b4d8cc4bfdd50e3acdacfcb6d44276ec3d1a29aa2b08e536876ba9e1919a5dd6c90705)
(br 82
(pk 9 28 0x23b8c1671509e8ac36ed2b26b6e15c2ccdcc47fa02d92f9aa033f3a9434f03a749fb544d66c1026c9f939b7864d55ac959974f5abdc669f96f9f506ae03c49cf00f2cf4c334befde8ea79b666399abc880f12694367a465586d3aad5b8cdb3da36fe4294492036fadd9e32d233781d1f29dccaa6a8761098061ff790e07a38467ea78cc2214ece517c398f93caa070b7eb3d6e25ff08225ca1dab8bf06a3f629cff4a9212528df8fadccb1cd0c3f2317ca7aa6b99a92e7d0a132ac89034e7fe39ec4536f0a6e667d4d090702872e7231cedf4897fb72a84a6c213252ba9e4b857681cdfb201c112e92078351f2493cdff20104f5d8449b70f6ad2bb04aa39911e8747a024707448ed7301e333b0cf83a713d5bb3e9e196af00fd9599a957bfaa004887a04664f164d2c99700c4c03f675497a492f6e6ae086d0e752b0cee615c92e79e473efde355ccad5ac12dced7fc7)
(br 91
(pk 7 22 0x576bc927aa275324e980f6aaddaf4711dc4b72c88eeacb3a797fc700f6bc29af131abc7f500f333570807b27ac125afd506eb107a3aa7e7db97e8711e383ac345f2872a8b56e8a697de20b16c44cec2532e7ce680f013ab99a619)
(br 153
(br 121
(pk 7 26 0x7890fefd25608cb2754e2d7bd87a0dfe6b5d958323373438c1d7b390df67e511ca48412d8d7a49d8c1a86bb7bc67b602c766fcbe87039268b6c95ea2d89465a8d57d4a675d892e79e35476db679cf27ba7fa89aa66062350c26c94b81dccd47319768d6cd7639ef80b653ad7fc90dbe4947)
(br 85
(pk 4 12 0x2b16b945b09b5cd7e78b2497bd455a3b)
(br 125
(pk 6 22 0xff1587ca75d856f5ea978494e5dba8c5be06e5d78b6fa472356e0fd6dbf9a62d96633bb29d5c69d128965ef33daf4904ced5adb)
(br 119
(br 115
(pk 8 28 0x3142fd81cf52f1627172b7d5b14e112b3d1267db8277f3e45667c1f72fd25fb95707c1f9732c2b698cf430b230f915caffd5b2f669aee91d9c19f5e27d7ac3c2b19d944d3d984e17bcb3117da5e9f9e955ef6fadd2457254bdf52e5b93cb32cfa7d216e45ebace1e2ae09245ec921d2cf089277441225f6b629f97ca714f19248ed9e1f7ae62d81f5107f5913caca76f8edef67b084c0c0ac9009fc95df97c2b69ab6e516c322be130414cb00c8cb3052c8259291b08fe0ac176ab6539e95524196973124ec7f924494a173c0a57f90b24939893f4fb9e49db9b2b772b3c59038d)
(pk 8 34 0xeb0099e5f432cd1c3ebb2bf5e49d58c70fa074bac87853884c7dd286f7aec3e037725708958cb5c1a29ad8cb9e815f4265515c8c75852c8cc02fd0ad77474955be0321e473d1fc776e67e08ed027a1328db9455582d894f8d2e8cfec571ea45b601a9714d2342f08a5d9eb37a85d23fb05b1774f41c05c946846dc0eee9e84cd47f19b7dd6244b090085e09477754cb3157adb1c2469c4cfe9c1d017d9655dd5b018cb3d2ba0f3c4f437bd443e53aecd3015f15824f4653f04f5f1de10983264afd3c0f857753f29a1e16c3e7a4b098641f2b0fc1f64cb815d394f233ecbbcf6ba891c0667a4b0db8498d01e9e2b07e024b0e6dd2e5b898cc88cf2ed46dc283a192dd24077dcc6fb4853ff93c2b1f41aedcc0566d9f9))
(pk 7 27 0x10fec7bef7d4382416976bcd31ab7719552f04fab096ebacf6d8e57f9fe33a58aadb984f7a76a9ce56b7bdbe92b7d2cf1c82c19b3093d5dca762a5cb2b5e036f955c66b7bc3ebb2ba1a77ac8734f28ec1d71aee036f9ad7686570f92e5a2622c7debfc4bbcd07b0209cf569ac02aa69278e7ea3d6bd7c57c2399a6d5edf87f9)))))
(pk 8 31 0x13dc69ac54534fdb29533863037d45f4346adf8d69e669fdc655efb50bb453aa4927faf1e9a924c68adccff297287d34ec55d84fb77d8acedd7816d7becadd56287ca76cb1aae1fc56d77f87c8df5fa09070d636740aca7af66a3aed166dc3eb74363371b1416f515039acb97605e9fbd6ddbe07c1396208ad1aa1873d52e048d2f8486d763f8094c0ed79a81e33c0789258d5744c21f3edccd354bbbf7d18a84a6d897d5a4b6ca92488dcf77ed96c4be87570e4a99faa46892dd0fea679244c6684a1edc3ee9c5962bd5e25f5da5dd40e029d470ad916bb6fe0201d56255d87b35ca09cf2354e753ee462ba3b05f4ed3549d7856d957b00f7ce53a8d88e550e33b3)))))))))))
(br 167
(br 147
(br 121
(br 123
(pk 6 23 0x7aaedfef79c543922f7665db4c5948ceb9932526f36cbe5f7fcab34d2f3efd929b2d643fbce22db5e4bca8b27bc230752325f772e4c8b8ff872ca552adb69f8a9271adf)
(br 165
(pk 9 37 0x3edb279cda35aed56bc5b0f42994167996295e5d0462d8e4a103fb2a93a65815bf18f96018d0711b7ffbdf1e6bb7707548070c21ffe9f82c75ffac77bb5e9780c168d6ffd8cfaee8646996498bbf980d74e2420abf332a357b02964323cc28984b4dffe49ac7f83a0307ef34699dae19fb14cda578b27135d142744342fd9da7abdf03f9752864984efaa94b35b4d5a438a7cc7a9d35ffe5535b5c0631ddcd787f67fd685f6335ffea2ab50ef7388499deaeb277cc0fbe292c85b4b9afc919f7805ebfb10809596b9a6d556b5ea2d987f16663dfc060ebcc24311ad3ac7099c4327fcd8a6745910aeff67db4c19f0ab3676fab4d6d7e535d5b23219bf662e3044f64982d7f58703bc1e313d423074ee411a356606d530409f6ce2d9a66ad14f5e548c333f8632f21f6c18c2f3359b2417dc53af19eb4c1038b8d7851480fab6daaf703b942e95fbe6bf9)
(pk 8 31 0x799f7fe69a84bab348d5b1bfdf2645c19994725d59bb5aaadb9495be1733fc9d6995f358fb5254975fa34073efcf57e45465823019995aaa0e8b256c8e5c03866ab893608fdc035d059f33eb3af7c0719d144ba5e4b10b67ddc82eb9acc90e6f85339262ca1a6cbb8b8a92eeb16fbd990ec631ebc334cfa8f5f94ba6c63f7bb9067e1cca676bdbe327cc68d97b98ccc0377208ce2bb97131fe05ee5515c97a2752eb3030b8858fdaf469b732dfd94758ce6bcc865fb0af938bddbe8d0c97fb6637bcb66d975ef4680b5e174e8ff039213dd)))
(pk 8 36 0x318480c329db1c63f56b269bdef956de697b975e4aff16c13c550c86bb5492c682b120e2cb5a7bdadae7bb391ba47d85635ff42a93518dfece3a958d0289b255a973e85c0cebd5a6b2b86047f9594b5cce9b155ba5835f1bf448b406397a8d6df4301bddf40b5c9c235ee33e1ecab5da8a052e9784916c3d8c632af90389eae2ddfe4b1a1372c6bfdf654bc96c17aa5d5aeb4726c54246c03b6234ac2e7614b1c38751d40addb280d1a192fb542e7a1257326bcd612335ba6cae31ab51d0d32db6f0062d91c67fb1a6b48def0baecdebf))
(br 153
(br 121
(pk 8 28 0x33bb2effcffee46547a6d6e9fe147f970cbd6f5469b7bee53efde4916c6f87292d59c24eb25e49ef6d9ab24ded78cfb9d1ef50921b0c16c3292944bdd07aa5492f8ca9d8d0c806cc66970cc2d035a12a4964df25f9127651ac92f9db37fde6fdd8e9cce3c1065e6c4a0609bdebb86358846b5a564e33897fd86c2bf25dd4d34d45479abd6ee8ce4e3299833392586439721958544d067de489b052aff16c56923252bad3f3a758e20938ac3286838d1f6660b7a884de2b7592426ed7bd7ee65dc3993dafff1044e7f96ce7df164fb8f17ed6db3d6cb72bde87f413cd95fe8792d79cc26dfbb47)
(br 131
(pk 8 29 0x4213c6fcb7fcd66fc43fe6f03b6561e9f954d35dfec3af5a50adb7224ff3b3ce4615df706da2abecd6e70d916279bf48d87b042796d6c5736f28061685bb0d6ea11822db1fb6caae5943daee6fdca279b5821b275d65a094a554bc57f529e1ddf0dfff3fdbf1aae08c0632becb653c9d6dee9d69204fe37add95c25dd4bc94aa6d861555cd64a91aee86e56fa58065775809bc1496bb8177c266f89f79febb15b5c94aead74e9fb94de5a7a6b66894b6a2ba81c5f2ba7fdd090d833b66a6bc60dbb6d3c7543b5d86d1c4ae54b35ee51db62cd046c3cd6db094bdf6ad13c368f36a1aee7f95f5f9f240cc0eecda8324bfc86bb8f1ca7e2edeea9afb316ce29b277d406cb)
(br 191
(pk 5 14 0xb6250d1cba7a2b054e8cdf5762d2fc068d)
(br 126
(pk 8 33 0x37c15f205fb608655c9459339feda7f958ae354fe566b608ab945936819f7922527d7a6db61d9af0495b16cb1fe4fe10958ca22c390a9787b57d53382cf30515fa9bed30ac64044e339db6ffcff13f48ab95ccc98f324b1dbec3cbfd50c9c93d8b16bc4ab76bfa8ca1ecf5bf83a2b719a66b1af13c7695a55fc0abeee8644596cd36d8c7ff04f4a595368e9eb8cd36fe328acd6551ee67ab38540a9e0b4935e2b1fe5f974ce072ba7ee6030ca9e3b3f8ae05f44e69a3cda6feb0acdff59d0ff25dbebd1e22acd3a026f752b679ab6c116c7309d272f5ff89dea2a831cc0a751c6befc3)
(pk 8 36 0x9855b2afdbcd534c28aedc5a61ffe927fd7f01dfe4f1045b07e0b7fd7c162fdd46fdbacb16d0dca122af4ff8f2b83385df13c54bf2b70c9416bb80fde7fc18492dffc1fea8b6754780e5dcdb22490ce7658a8ecda8f34dc6751d4557efa570901f584aff0ab9bde922dbe95f242a6d7180df44e5f95fd47334cd4250c0604097f9c4ae3973190c7eea2a0e885823b26dbd241fb6441719744f34b695dbe24d968e5977617e927f9b4f576555b8e4bf418a95dbe8f663de4bfff4a3db3ee354d16c0e73152a929e99d4f3e4930c56f5013fe92092dea84915eaa0cd32abde8f16c4e1473159b4eabf7d2bebc028f059d037fdeaaec5675668cae66d33)))))
(br 131
(br 157
(br 170
(pk 8 32 0x14f6212e592f7aeefb8a46d1d2abcce231c385c16e66f3541db2d72593f053ae866fba85da50ee6671e47aac7a16e481e1bf1ed9774cdac3999ab86619b1b244c0531a1ab6126f9b76b245b2b81daedb0472e35d8c7720e7ba3c366612c932618ea65730f7dc2cff439b4af2e3981e321779b0ab73a1167ec6392e2619767c97d91c992e243dbe8e9929603bb40f3242c11a386511c0f31b7cae0b5973a01d5cea08c14e6d64ab36ebc6b799e8fead6d90ffed72926eb6f725c0da090f2198ce6d74780f6bd7716c0647df0b81)
(br 174
(pk 7 29 0x8e7a0b596ed03bdc6303cd8fba9e31c86df7ae695e126f7681cd6d5e6d13d65addb2d5690d9996598c4c7baf36c0b5c0845bb1dacbb935b5e03bed77fab8079cc4bfdcb4136e7f00b6c91850466301e2dba6648660a19ae96f307b6501d33df7303ae2d921e7726fce20ac94b1acb9d8e1aff6e6129761e5b3ff5e3de30101e478f)
(pk 9 28 0x1abb1057f2d5b2b83a039b53c33865518e0382c694fd57301c8e57057a26dcf5cad8cecb07b978aef5b3e0707ee6b2dae15e6c452ab5cf46614932363aed02b7ab54f5317f646f199d52c194deed6bab9549601a3b640f2e357dc8e361caaee686f16b27cb4d658cddb6e094d898b77baf3cc06df4681c8df72844c0b2e1a7928e05550208fca08f25af4756edb0d8cd2f7d8e5a5d5caafb4bcc633079d0cc0f6a61b6b255e43c33a12fa7e559d4b719d3cf52e32992151ae61253dee0a12559ed96648125d1c4bd7c782419c789792f16aadcc7396e46ad48e6329d43ab623893581c19efa3cd68721c655b0300db7ec736aa1d65a74a6970384bb553416e53598ca119d716eb5d658cc8eeae980f6622cb643e9206b5daaae16ee4b053f19b563c1697063a3fe5ca6f82b4d774bc322d8f55c0ad6e64bce99367b605a5f72e6fe5af318733d6dfc9adaf319164997d5cb3165b24ab6ba579bf9b0a16ed16c062939a39b3e7af99711e3c97399591e6d838b60a032398d65b7e740ff90e35dcc738f3b51c0e25e8f3aad23c4d4815c40a33df1f2f45a732d9be32d7acc0f)))
(br 115
(pk 7 31 0x8f1d9bf5d8fef347ff93aa4fb6b04697969b4ffad2b6a6a1929f6427d8b9241b7c98d6645965c3cb1d77b288d7bea478382781b0f1203cac3b79b7cdae54b0324b2d5a0db2750f696e4950c0e4f54d58e45ab5769d60acce985cb2f89a6f78b657)
(br 123
(pk 6 36 0x16f34ca61c76595f6f78e5456c4aacd3d7681cd424ab1ff2e4f03ca6978a46c6af02e9c26ea47e96a837ee64fa803f24ab3d73758e6328d6f875ebb7318b66d)
(br 214
(pk 5 13 0x37b5fbdb29d16b24a67a07290b80c1b0a5cf5c94be6b94ed81e57)
(br 163
(pk 8 28 0x10ed875876bc9075235d8ebca15bdea69f7b29764161ed537b1fbd56edf36b5c061085afb01c78db75a3cb58790d0cb8d2eea37c3ba753fed4529fca493adada7fc50796a46c3cf57735dd90e036ca95efab35a7e4b7aaee7a4929ef8fbd7f79eeb280b99d6ae1ac03d6ea7bb9b0f36b1825c3ef81e4780fd771e833582cb2b9bdc87db319b4ae3d8084d656e6ad331cedcda2e39a5)
(pk 9 32 0x2ac196c722d0c53f626ffc074f0c8fbff832536eec1edfe2e566b817324ba756b64f3df36dad826c4046b8d634297ce2cd13cea9771aec320cc7b98b34913c151adfc55195ddbe834b25c0ce591d8f4bb64e227acc06361cdbccc649d75d822797db274d3a594752df523473c91213fc4dbf71d44e1cbba340e0301c2a9e4b388d5520a2d47999ff0629170ca1b5cadc63cccd1629bb7a955cc92e556b65be6b60bd148fb520b56c32ff9c4c99b3fe46290abb2fb95e92427b5b05d3ab5b29d0143825debccbb3619019ad7656864a1725839fdb54bad95eb94955a74ccc27d8e37eb924d31cc06ff58f0fb61239fa86d85ffdc6e57a86698e47b924a8709b3176e6171684a1f7c0f394ff0a1413280dbe8d7bab86b81ee601e033612f75995ecb1cb0f76dc6f52aa3a4a756b95a1cd487159163d81ffdacb003f36d82c9ec94aa752b25ab6df8d3fdac8749732f8a5bc2657b7))))))
(br 123
(pk 8 32 0x1e82c579c5fc682e2abb0db25cb324a8c72f8d7fb597bf9c86ab2584c871918c1d2373235a9cb3970d072e4b9fe32e66d7697e431208db2712e89c879239a99f71a17e72afdc8df51aac7d621f3b7d1a7518faeccdf9d3d4b23c41987ce273504e4a5c194bfb8862ebbb302fced646956c75e7ba6d0c962cbed1a042ae5a363c03f3d9605d368f26fdc72e186566ff7d5a6c36f7632decb064075e0c9532463e5c6f3b79fef79d801877da7e1e6ff32fda1cfb5597325cd2325e54f90b1c8a44c4be53fdc40fd282aa423e7598a50e428321be45c4d95725746984c691e173b5db7c0f2350e27955f5fe1701ad35e3ece2f773870985cb78f013782d0c9432c96d80f49)
(br 100
(pk 0 0 0x0)
(br 115
(pk 7 28 0x1da5ba492a7e2b4ebe9bdcef715624bab2bb3a848d122fd5445d69f655da268579cdff34f0d81c02f158afcbdd2ebf7319ffc11aee6f0389dca210badc6749596bf155da76cc2b15d523762594124f9030bb969ead1381df4119cd775db8d659bd7e0426eb2de1891c310b9576f37fab5a4360716ce6490a2fcec9d2a81e19)
(br 117
(pk 7 29 0x7d1992cf903d3f7b955b6d2bb358ca6a1b3399b990fac6ade7c8123a246a873a0549b2d1a7d668d5b5958e6985d769f92c452a828ccd5b67339e1db9cf0e46fa8bf4fcd5eaf7aeda4366f218539c9c562af7d52ddf25a1921e5c730badcde8d3b)
(br 119
(pk 7 32 0x57e2f5062a5f62b2556fd7394d3f2b9bcdbf2072487f73b9beb644e46faacd5ae50baefe4be332ca1b37829281edcd46deb01057ebe77bd2f56aec926d6b9e9ac30bedfb2df45b46ab4da6a2bdb3e4e2b31981cd4ae541e81e6a67ee191f30d3f72daead475da1b039abd4562a027af719899e2bb76bad6e2113b6ca66a6d1ed695cdf2e3b)
(br 122
(pk 0 0 0x0)
(br 126
(pk 6 23 0x1ef0356efab4ebfdaefa67b2dcafe52f7a8d5aeea492837a85e411898db28ad2f14cfe059d7ecff7a7af68552c6327f90adac42e573759bcdadb1d80f)
(br 113
(pk 6 26 0x7322b3a75ce919bdbcf7def9b23b666f93cf7f889c5bb2ce7ad09b49138503a7ef107e2b69150dbb55aeb4b26cded945a03475b6079265f439ee31fccbbd4976a3b)
(pk 9 34 0x59824523d2d72998660e29cfd665962e4a6ddf7692d2e1516d689c639ad6e01ffd3353cb29a6e77aaec36016d47f7d9b56666165ef8b3e0b15331895c7f38a9e2d8ab3acd2f609b4bed5ac89c56070cd0ec63574c36adfb92cd94576e357a967072ebf01c29eb5bf21e6e6d2d64650d89c14ab0ccaa5ce9f38c74192c94d66ad7338edd612b77ab7a74970c7f2d71089e2a710d92cd4524fe22d97565b7dda09c2b98d61dd66f09fd53f1cd3aed25982f52eb30382b1e8af9e5e31f7759ac31737bf397566e52aaecce4ad709258e7eaf325ee98ba6575a0cd76582fecb5d82dccd64ad76a3e66dd64e6fe4da973bacce13dd8b56eacbdbde8335885f70e3d483290314cbce7357a93aed65afcdf4b0c44ba7ad1ea75d6d95689c29cede9f9996598dee762ac27b6078108bb1be47bc295ddc88577074066a15c03fdcde0ef392ca6eb356088465331bedcaa2752918aed6ad3acae034a7bd9a0d766736f5d3a09fa9b6186759afdb16d80f051cc49bdea271516c5a3d01eb3159749))))))))))))
(br 173
(br 147
(br 115
(br 126
(pk 8 26 0x9d13b8caab1dea32a46539e9bd4283e7558efb61e55074a61884757a8199d7702f728891d70bcc0a014e96548ca713c0ccec3f251b7039443d0f851e8717bf76e242111071b43ef9673d7627dbfd458c123113ab70847145ba4f6f10236fc7c550e95bfe7f90865756102368b5ea2ac31fc118cb2dcca97a935496020609e45d17d8fe035699c499a6dc7cfb7f89e556a90b081d6d1554f984e45a8af078232919f0498a5e3fbe5b1168ec057e6a0b0fb985fe33f414c938eacc482daac392007f660da253ca40bd52325ac72a048892c429078d5bb927b05b247f18ec3de6b775e7)
(pk 8 39 0x328f5d20e97c4131aeedd927a7a8a9fcda7fea8c40469ffb37b8556d18a83f0929e232b4c69b50af743f9380c0bf1449721057e62a57bdd840e5c97e02ffa78ec7d550b3ed304ffb142ac522f52757e78b8c08d36a271dcb9922a2745b2713a619259f6599ddc264a5eab34d502599fcfab88d8c016735ab52336b4cd5d90b1c09abded5f5a69aec7f75ce80a0afb7d527984a25333a46538894bed375b2ad02f55dbdeeb209f6c2d9259d6c36ea0f5f13a0426b70ffd65985eee9d7b459529f4b1c2fb81202328facc64216c4a2e3029d27739eeb321e59bab620207e0275a22221066ed3a524b031f7de176c4420f82d999d76e30c11629c7f0344aa6d1ad695bf4b35f3afdcc93d7bd7652b7407542cb8c37c814079c75d98189c321b152e4bf2d))
(br 125
(pk 2 2 0x774f09)
(br 103
(pk 9 31 0x2201990028d17c640d923ebb3380695ae6b8600cc45a995243017ffd00d1167d766eb3353d2e9b29e19f42b2754ae75fbcceff355d7ce73f7499f11653e918d4e86ac361c5358ca5f4b86cd5e776a3464faa26b4e9a9ebc41db411fa025395ca533f601826195b9aa5cd6bb997d5106635fe4ae581dd40328d07864414c9481cfe088959b645a7ffcb5d76211d93bef35738cc32b72f9b5d69781f49ef0bb080369c37cbe8fe00c89d87744b35f39c1c0224d2664bceadbee006817c9eb54ba07612fadc67ea7d8bb993ee012bc6b084c17adda6eb0085a2d65638cdea1773bde192a0b5b5a4d53af575acc97f3be476b907513bb493194b93de27d613f3cc86c0e04d72ab3af35ea2acb91209bd17366c22e5aa5c99b703206553a8d87)
(br 126
(pk 7 27 0xa8fa87691d8f9563918b4f29c9edaea24b8619785f47c65358ec72bb80c0804a82adb5124c094fd537e3287d77059a84b5cf520f520105f53eb9f24895a279d003d535b594eb620a13f47f18ebba1df299ff2cce2c903b9c654e82c960a6a2a228c75ddd56e19)
(br 169
(pk 5 15 0x16884d9e48076d23019acf7133ad92666afab64d5b738a749619)
(br 129
(pk 4 13 0x1b6db03b556e19c9759a80cd66d099951)
(br 94
(pk 5 12 0xeb1d645b7670c11e799d56103b4a1dea75)
(pk 9 35 0x1ee6b27593db618f70bbfde6aefb72c63f39ce24f75f21e11ecb94ccc15e3ac6665d2ceb6d18ebb22c2ed75dde7324a677fb094c25f5f7ef1abd74f0e7515ef292189511940e4b616b8c733d505a9e53ad218afce1401ab3750f77779c24ccea0b36598f7dceda4d66a3aa6438d842d9c312fde12397744e048e87bcc97b4d9992e244f1dea82d4f164966b3a8ea14d5c47fbab8e746dea96604e26b1fcbe1259a5e6987b37ebbb34368e92d8425aa4c97ddc82a5c967561e32b547f2d3392813fb9564f63e0e81d1700806cde8fe5dd4bb4e22f8936daa66c30df66af5f3805b7a426de9acd57613ece67e414b6fbb4fd3eb49b4455080ec34b7881dcb169a9e86e89f475a21576d76a259fd26e5e1b592f966966a8d9ac0aed3d75b592e9b4665fc2713b1a841f938e1cee48648cd2f1d9261fd55d80da090f08d150a5dd7ee2280764c91b2e85ba0a397a27355dc04c95d25359100e91b68be66421f36ea7be1028179c765d0752c0f85713544899f476eb190eb4bcabf7517ca5cb4758be06a2cd3889e5584fba5e18c725864d53b0e434e90f053d064ece2d5f5))))))))
(br 153
(br 131
(br 121
(pk 7 21 0x25cc5d9142039756982568bed99775603f39049d53836720be41f5212709d2e0a13cef59a84808169dd785f27131824bbde132e8cc157720884a71c9a93cd9c72e5f768c5f297b9c23af357a41a02228e424320b660ca4b24974312e17af92e4ec900a0d47bacff4a099ba09ffe742583e33ace45cb27d4bba19299d1)
(br 115
(pk 9 30 0x237d94ed9f0761b2403c5c10508d86130311a078a3e31406b72d4b37e62ddcbb914fb3290cc47f07c5af56d0eb192d5dc25b3e2c4152383304bbf929d1abb82b244e070b7d43f8975ff81f13be462060baa0c4b40e4b41bee5e3a80dd6208ca4b61ec918889b5ac22c898b06ff7c849fe7f09d0c7fb11a510ecddcbd46213c6b9c843affdea5a4b61e3162806da7df1aee04cb65e16b588494e3bbf30d7826d138c4950d2409f0c2daa48dbf03972fb2194e94eb7a92c180761fa9ac4a8b1fe7449ffa20f91a06c3c8684929d31fc8d629ac4591969d129fddc8284c841fc0fcceb16994c1073583e033a7f260962978458089e06bacd64bf6a5e759687ff5116487ffc035dbe6dc1f4310f38d5194068b7fd1027d6b72f84b6ab89d7f81dd6020a2180e7685d4241f648caae4eecb5403608caff0f829392497ef)
(pk 8 28 0x10e327a03ea5bbabc15662fcb94dc64457ed05d6d648cbfc9c1927883034e80f58b98f6c492193ef1904dd43ead41925fe27bec570209a5bd4650c72ad29c969b53d3ab30548cc5970743e497fb6886497fc3c79685a7f11f2f7d9b5061b63ffc0e04e5c0c4201120f8ae04668e9735bce4b924e78fb7324a66fdf63f992865965e11572556d125e006babd487272d5d86cf587fc84e05fe7752d027d8db0f039abacd78235a0dcec97ca3d82b78d23d4441d5)))
(br 181
(pk 6 27 0x1e96907d40ec904ff2e0f03c9309154da888b5d667a811febbf9515849212b353c936ba6c36223201ba843d601ef58f0b7042b5a39f69474adcda57)
(br 175
(pk 8 27 0x275eb1b2f0ab4e8ac7251cffc494358278d6844256620a8ad92997fe9061952454c49793815a88d2a7fb9ac757145cd1ad92b7ff1415730199fe89512fb7708be941e978c524d4ae421114f247c2df7b9c2b77aa7ffc86cda75809a889f69e5c97c59369ac4ec50fa5c32446356e2dd5354a9672e6b3b57db3e1ba20b0982d53d074495822360c84589ac1fd24d621ff048fb9cda14045171ad65dbaa2d28a49aae6b1dcff63fd8a22c68b148d777a97d2e271908ddbde9d47ebca22d75)
(br 187
(pk 2 1 0x21abf)
(br 119
(pk 9 35 0xff15cc9ff628cac3c69d0aee1f1040625b112f5a4609730fe0ec31a134b826dcc927aef5e223ec0e2c4440681ab88d6e0a2d6b202f895c8deb19a6d2e2c49694d689512309d78aa489448e8b0f1685112baec669759cbc01235a1cdf65492ff3d4e66ab3391fea75dfc95af4426bc7db2078d7d12712bec590faed7738a5e6a975b80f15cae087303fde3640f00f2893f5e01f2f00cf4669b5b8b26be5f82c9314cafb2892aee1edaefb48c9269893d6b7e8ae0fa52a8240d822756b5dfe27bdfce01e6c99b256e1201ee64d9cca95ca2492203bd73af807866afb989c7cae7d01f45ce1fc4448225f0ae7774d44ec25d56422c98d3e8e613255693dae274ba482d491907df42346cc73159278cf9165510b9c468a6af73db8c901b578cc0f00c2b3ff58587b6e47c7f6badcafb200f13c7d1a5524b0ab587a5e8f5b95f045bb9dd844c36e76e489c86895a96ee276fd87f76cb94587b0add7a94ef438f6e080f099ac9678a1ab32ddc83e9ec5895429f65e5991bf5822d254915465ef04b0b2467dea2273510acf850281e01a2784eec03325cdf63f89e55e7d7c3)
(pk 8 26 0x650334c1f2df5273d58b823927f9274093ad47ce2d985a440f04f0dc6278fea7a74463c2d116be890fec9235ef903c483ef9518d09c6c279b21a8e481227327eb34b351970b4e536018c8a7fb03c211b00cd5f686ebc10c4cd4f2189b9df2956e430cc9ea2a88a71ab77d925ae22e63e40f2a24ba8667a9d53d6e7509c48a827ed7e07fb751d78ab055c27be444954f0524acc25929b61e1b3a9722a3fbeb9d6e57ad))))))
(br 165
(pk 8 39 0x3a19ad2d59b4ce2d2499a65a3d923121e3ba6631619bf72acf13f8a0f33632cd7e0bfee8f6a99ddf90dc925b8dda047b6e31b5544638cc29444df20c84f5bd6fa819c192735ea0a20b15f2e676129d5c89c3618d8fd41e4939848cfb0572ed1f3b25f2096ac3b311fd5a418c48b3392544a69716b27dc4f138f933514b916491ffd4a40f3dd5b1a007a9f129adc3ff62fab8f57b80f2a9cd87b15f631fe4b708d7775885443bc93acb3c9490adb310a7544ec5503c28b905d50080f01bdef52aa0d3a4f1731e0fece24eb5bb684c33af15a81a515ab479243272c7dfe978b7ddaf5bbbf164d6f5138284a75e6525536e92543)
(br 157
(br 131
(br 109
(pk 9 22 0x21c5db6f31e82923330389c57d21b1f0cd36e231d0609c8297b490fff0230b76d0cd62a0f6c4042f4f21d1ff257629986618289c3606fecaef07e3f1f696b8be2e6ee2731bdc15a4affe317e4c736d0d20f21af33b5741f2f0176c08bbf9c1ba90c3d9ff2f7d59161b2ac05ae632114c0cdd714f710aecbc05aad7365d231c02c7ccce28308c0fe4d3c38dbb2e690a34d8f5590d4f0b9384ed283124420d298850c65b597db548785e3edc7c8ebb608cc6071f051562ba99561a5e3a9c846de347bdd5dd162572ee071f7f8b97cb5d2f41a3cdede0f306b67e6cd531c8786384f1e8608c281d1940bff2e0b19b046ee41da79e26abcdf6070752fff2b98cab6e4bcab1a013c63cdfbdd1a064b8cc4e392a80c1d772b753c052d48c58f05a18bfef692badd138fb5588b8c42d513db84e0e0914e6b5634d2c94b9489c154ff70e39a3b6958e17258857203af)
(br 179
(pk 7 30 0x3a65941975e133df771ba724d0e53b6c265577e5213cb94cd7e9a44d7aac96d889723aa091887b16b05aac6167d87b043d1f77f92649d331fb81088209122d8263f78ec308ff827c331965297fbd30594ef39784bedcbc1c43d7b55e6ff0c98e14c49e2a5ff6e10bfc5a0a53b6c7f170c5db862940d18e137bebc4e5942dff5b81c0e8ba5e03f9)
(br 115
(pk 7 27 0x315c61b0398db28fec3c2486834c56d6ab4ab4428300ce3594195ff70f58a0737497ab53be63d2285aa403c2467c86bdcdad5f78060436c36aaa9f60f8f56653bdffd63a344808048af3696cbf2008f9b4f7a94b00d2f7c95475c97b9c496f7a0d7217)
(pk 9 31 0xad01e14ae4e980f1fc58a460ecbc278c7fb2a8bbcbc32b322ce9a3d8a2b3e31c878fed65aa03ffdae9d23dae0ea467d80f1f051d54ace5c2e577521187063d12fe758ff91ee5f223634905e6ad6b8e4a5ef76a0dee278288a3409060ffc59789e86663d71f70d8660e328f436912ce5e0b783c3e87eef9191d566c169a5f21ea129b5c36070fbe49c638671e13cab0d94dae3103be51e241c91a78f4272e11d54e8261f6f52fff7987c07b310966465c4f0903c0c8cc7c9d8708c7b9101e7be5daa3284dfe6fcaaa486043a9c98e340c298899a3c5ca10559a351f6e3148808f4c228f864e8e92faab346bec061966806048f1b769692e0e1398e64ae56e96088b9170fbcc035f249bfca7255a32bd436082bcd0725fe43c5aeea844519472cd0caf85f7a2f9177e6d122f83b547b2e1bf72592ef70664b8826d6cb425d60e29f625aa508b936194b04dba53920647ca4230a4cc06d9fa7c798a509d4a73888724b92581c87949ee1252ba266492c2472d50ba5c28c943334097757f24722fba88af4152fee4b03d992ed531c972e6751a7f91b1f6e3fd5344fc93e674260a1b6b8e4060ffbc42523d174681db))))
(pk 8 32 0x20c07998f4f929aa6b650efdc55da2781e74eea3af588afcf71de49fe06210465399de61775fba1de29d53c7cfba9ebf258c6cc03c643b0a00d5a2794bccb4bf021723a9dc3c792f40d3d33bac2eaeb700f7b891f2675718a3c763fbec079ccf6340195edd8a22c9099e72e9d2a8bfff6ca53e3c32217bc624b9d93a0792d87828149ce617d7831b155fdc2ec3d92190547b69af4a2e4fb53e351ec905d50113b6aae5f6674bd68c53ab72ba376c2d7fe943))
(br 159
(br 131
(br 121
(pk 7 22 0x2dd315fe330b875f624c82f505cb8f5362d05a1e09edd19b144d6a04133035d11e4f04e5aa7245d12ccc4c971b266cd4d89c73b6f50a1a86cb754057ac903aa5e2d5e45bd139985b53413ccc075fc4dbd29c19abd590cd7c0a0fd92a73246639138c8144d2eb8dea3925945c955ebb26dc4ff282e64793aa4480535f176c3736030200497d97a41774244f660642607af)
(br 109
(pk 9 26 0x2d6492c1d22db295c4bd56d703fd808aeff0a2aed9b65a1effcae4a6b22d0c7f84bafd8d6ff7deb91a04a08d725bcd4e06065e0f046706bfdb72e13c721b008e6851a274bb5881d7a91655a0f063a9c11a1c18b97da93fc2d52554328aa7018a5b63ed9f236c7325c44edec0d8164ebc126f61419713bd6ec8f7d8a08655cb54af6e1c8a463a1aef36d79ea971915c9c6c7edb76e4da8ad7b8c724b18e6bedd720166c36032797c4f6391b0605bb01c0aaf1560f6b917172f706feccc0275064eaaa72f342e52f71ef2f8f7a8a6528b14f541ec75533b048d8c5dbd714c5a07f2dff7983a52b91da3a3fd732f1b12dfb6ba18be2e01f6dafaa077dc86d7195160cbdc2e536dab8a433ff832796e5bcb94bfcb914c48a7d4ff173ecec075ef407e6c9631daebb6bd1e1d85ab90fef48b28a67de6d73fc7233751935fab8a4d850b152783fb93145cee5ff6f4f)
(pk 8 28 0x3feeebdc253759af505e15debaebd456b9efb65d0d81b64bab6e344b71290a115ffc2bd92919537042dc3c080f5e55bbf6b89edb35259d0b7c4168159bdc244f05e13788661c66968076c030c17bc5da127b361734999af2707c2ec65bba8dd7a3c0bc486bba0d76f44e130c96a83daaf719b5c27db13c06173b35f6e35e04871b3d7a80c1c1db5e0cfb6db159b5e75da04758712e9e5a07098ccba1fe33db0479243cbad8b6562c79af2735f878db2937b306b960a040ef12589e6c8f6bcea0b6ed523fdc0612b9)))
(pk 8 32 0x26f76153c06f51364e87105f66323765deeed682f50589a3903cba755f8b98f09c8733487d7731fc62ad21c9cf1fb0a85cec0f2999af375099e603dee14cc3d4e6f4760781de24b139d4641503deefb614eab72476a5c36a789fdecc16bd57231352765c320427198bf0c84df68f13c3ab56602f769122b734e61976b09545aa9a0753d3a43426d23b438480ed825ff66612072e45587acd921fc9c140f6dea8eb1a469ee66b356a75034d313d5c1aa7f138f3d7877347b04765f0b4aafc73bb09b0f0556b6d2e1764acedc0670b57612580efddbc69eafc57d951e234ae7ad940e5c8c7f6c52ddd4118cabf25fdc94f7528f0311a31ab9a9bf2e40ebfd504e571fd06125c81cbdafe742ebb39b0f09b24320baf43))
(br 125
(pk 3 5 0x19b1d9b5e733d)
(br 131
(br 129
(pk 9 36 0x7fddd1e64cdbc1e228f7c9397181df553de98cc118ebd744ff0a28bd19bd6dc517ac9ee8cb193af1efb8063c26eebac667a889f6c6f71c936d7e48626b0465387ce0f569c563ddcfb3331f819444dd418e53ecffd5a919c520f1d4cc06b735e26b1cb76fddd196c1278f4ea7fa9d8a925a089ac4f6bde82adceab1dfe32df6423ddea09e6615eb35ba9e0aa9a9dd64038f75d11d4d6c15694e6fc147c63d51d3d7863753275e71c528f75e2ff6d09dc90509ace891e66c11c9afd53d40ac74b0cfde3548f33355af0a130b129dfe9dc9a25beca71bb1ee7b80dd4babb8c718f54ccab0837dfacf77121e09f74f7a7a3c96f14eb5e030631888843e3204f7bd9bd478be22b735bacccb7f12df545f0237e4b133254e2e193af3252e88f4ccf5d9098640f17c061fc3df75f77ea9a13e740436d98bb0475d2d725b5724f7eb0889864078fffb21a9d36d079d76e6bdb23d9247d17aea0b37e8724bde211edd90f2e8cb089745c53712af0ce9e5ab2794e47ac473664aac20dbbc1fb8a7534d616864338f6d89eb1d7683d213c5d23d6298e4291fae0cfa8329603cd2056e0cab1c3e0a316492dea5baf0be19515af8fdd6b7016373)
(br 117
(pk 8 24 0x3a2d7da74411e92e88972202f224ef7bf11a6e864450da5b95f0706afba9aba42f847bfd53afb93a21a4f1d04689d5cb157e96da842ea0f6b1d5d6dbc10a342279d2ace2c3dee4b91d78232eeb0ba45d3a9a5b97d59acbed94df8ba32136090f50818ea27b5d847adf64b78b62112cb344bc90bcc9a784bc94bcdd0b48a510199db8fb6d96ba7629adabc75c16caec145ff76a8880d1aeb0201fa9a44e05e8617cbb6c5d4b9b0504e331acd7586c21e17bac364f3d04e41759d7aa559eba7668324f1efba0d0669e7dcdd0bf4f228149b0fe32ead502e6bac3f1d633af2ecaad5b729e7ba98fb535d86c86baba735b9627330a6665b938b9a7d5cc5088cbbac15562db0bbed9a3376a740f)
(br 105
(pk 9 34 0x15ccc3232b0566259eef776916f5e28718eb1dae1b6681955a4d5efccc75a1357643ae3f631d44c04d503c43f5e7bbb4ea5566993df8fe2cd98aaff2b9d5562d2c9b7088af1a3213f07ec579d08a758253ed945b44e7b8a2167fed2e6d53cccfb419cd9baf609bf030535e658449c2224db89833a2c11b91977718ce6d78bb2413dcd829721eb72a9fc035bfa966592dc435244e876dbc4e66fd923fbde174b0460c6594e2c8ae3ef792487b961b08b9b5e3231811c74582e5a9e277698d0622f50cbd7bdc32b33689296bb8b31a369af3185ce82720a884e440f2d25cc61302c96668e8936e085eec833135709e759a7346809447aae211cc0cf7fd59f7a4c56fc261960ebc50ebcf79244dd5b6d60537a2722663bf33750ce5c920af517a9ad1d7d8e4676e319d5f6c17be4896137bb076c1b607ee6d96999ac92e6007d17abb582630321ed71b96d9ac4da4b69a2c80f885adb518d09e51d789e74221319b25af318cc3)
(pk 8 40 0xf885fea2713ecfe5f4bfbaef25534aa3a9cc4408eb1d23b5a15ed5ed732748117a394194de991d8d01fbaee9e0110c7d231c95d45fe81a15fee140296059df91b3015ccaad5e0318e714bacc8dc9d514dee4ef511d5f9d05f755139811085a5f0b569c44ef7d7845ee2e6d8db16aec9e58f069a7106ba645b7213c74b56557a8fe29f7ed70518ed26653cd586ff18e557ab62d73ec7b190971d355fbaa6816bd3a336b89daa196317c4592267f9b187cb3046ac3a24e81aeedb0b55d9bda649cd36361968db71650e49ca6a2fb05f54fbdb3981e28f6992013d164df8538ebd825f25cae1edae22c6c3c6fc0c971319b6da4ed6d8b472632735fcb5b864e6d66d))))
(pk 8 35 0x1e998cd241be278e699ce635559d58afbbded7359ee496305e05e9f24dbd918fac63ed61009cf8cda39913340f0e6b314fa2316c4735f1ce8587b41cd28a07fb9b5da29e100f0ad774e66249e8b27ab569668782f77463a9ed918ccf54010ac26d53c4436e4eaa58e6873a80f713641fc6347dd8459259c4da2203c7bcdeac79367bd24078996605d5b72891e1475f702f4ed93897c87924596ca03ea35822eb5bb4b04079b7fcdfa460ebde214918893dd30965b2717aa9ef71b91967309ebc47b240f7dbadaf18eccd78f8856e31816dbdf3a25e0b6cc621f5da880f2afdc63d7299ee2980fcd116bb98e7d67a9cd2cf566c78c6da133330ce80b5eb703045b6f576b480b37ddd6d53980f19))))))))
(br 170
(br 122
(br 147
(pk 8 25 0x16cdaf3154389fe8e703e64635c85ccca390cb9047635ccc89e0b284cc5b04d680cce2a2626727d47d81e047dd51ecc91cce02270dfb8030e9e3efdc639c4a62d239be679c630233059a99d5a2af56829703ba9926d3a8a992b97bdba3890cf7fa5515607d0add3dc0784b4cface01fe62baf25c3ef37fa1d3f195aa47169bd2f0135e876c5fe5d7986fe99c540e5cab49903d0ff756aec7687769ac54aa9f95cded71c9a85ecf71376b1812842cd7a9bd4d7f59afd52e9af325c80fdf)
(br 92
(pk 4 5 0x1278fbe752b98c3b87)
(br 153
(pk 8 21 0x534da543a39726af51231c5909b0825e95c1da4c300f0310e25c45d3244c789272092ee2aa4e4859ea8f333cf7c4947beb9c76d25729b5eea1d7fc8e1d71e65c908ab90f2eb157610e8ebb569ac94411c97726ee64b51740dbe7580c1972534e8e1cec4c9250d91cec03ff6b8474ca44a62c40edf768b64aae3f90ff50880d1e24f457433cf24d65dcbaee01a524897ff5e64a5d4249db0827a139c8b25d4d82c4d475f6d784bba7ff3b240f99)
(br 169
(pk 2 2 0xcdbeb9)
(br 177
(pk 0 0 0x0)
(br 131
(pk 9 29 0xd30ff6d71ce84abc4e132b8e4a630fb957ab4f414e5ed33595dee6be937b3d73047de3b6eb495ca6ad3d36b5c72ff0a6efbb9ad8ea97130cf547a244bc7b5dbebb92ff6120784473754395cf45966b646b12c1049384c73f71ca3f39b6dad5e87682adb8c6d7ae5f38e60ebb25e2dd723c77aa238956850789c8be76b9ae3c5b6de901e57c93dcebdaf5238def8b2d88cac26ab5e85b26ffb8f4e4472d6480f1100deebbce18e69ab8ba7b5b2f65099925dac62b8e467d66a3a73318e037a8c616e49922827a5398ce9cf57dcf9c531b79da51c7aaabb1af5d720886b736fb34aad50931ab52f01fd88bf71b7080fe75d95ddaebd787364b5ff6bb588d2bc411c94c11f708b991cb765dcb18e39d08e68b0e6a16131fdaac55e485a61e8edf01ab66b0b6b4aaf41f08bd1bfef85aa22dcd92ae1d7dd82d5568c463a85cb1c916c9319cd0d1855d824fcb43b22556913a983edf7b9d487731abdb1e9cc0fe7758d7af0c2e4fb6c86c0e12112bbdf718e4afd7b5c13b9b59bcd79ee49afff3656f62f6d78985d75ad80f1b280dfe471634222adb67e5f9dea2e7ac921601e86330fa5)
(pk 5 17 0x26d0daa04b6b35ef3b558dea02536104a5e3c92ad472e9aa66789281ed7)))))))
(br 98
(br 131
(br 153
(pk 7 20 0x2eafec9389672fb3d5d9f7aa8e9d64d03c0ede84fea1f8a6898166c17c0f276a94daede6db51d62792753a71d84edbc901f1e2840c8fc9e723c48b777cdfd573b1414eaae6684f4aff6bb6daa25c79ea0e6b73beecb)
(pk 9 31 0x3e1c5b039756584a1a5daaf702fb675bb51d09e3c7a2d43aedcc160786b03c0c459db1eb9569ae2763007b9fa97c39ed92bec4fee43bddcb13b047069e92e86ba9be00db607b0f5b24da5c9d4bef731898b9d53b2b84e2f636bd1ed681d87dc07f2d1dbffdc0ee7923d13259ee2281a39f75e213259ec300f42d9162229c4a6ed4d8b6ff117badd970e70c286c03d776f1cd0c0f658272e65e6d3586de22e70f099bc0b2ed71176b19ee7a24223a76083f85a55a6df7862ea7cf7e5828f7866d18c2437f6f5ae6b07e6f76a5dd41a6c3dcccd4bc4f588c179118b4ea972fbd608738787dc39ba62414de3ba133ab2589e1d9607189af6c6318b035bfb69b0f66379974df1f978fed64dfc3cdf714b9b12285a2e0ae5ae2309f705ce69764a84de12b2c15cb3193eeac74c1dae6b2aab8db139d3f73992c1f916fb30855961b6b80f3185a9f2e4de07d518cc74e81c49c5dd5dbc91e8462c5fe13f722d8ebbe8e9a08190ecb01e2847d36ff970512f1b0a54e189dac8f75cf78769731e898fe7))
(pk 9 25 0x4ebf1efbfe6b779c14d533e13357a9c7fb39da64a27c302fa949acce1703b4d0c4116cd6173394fd354a815a849f69434fd7342df9b5deec26303c6abed0eeb6695f8e537b913dc25862f4e64a6b6da6df676c2d703c4ef3095c82e7e9299c7f7d828ca75f77aa1d2e57096d2b5f66d61e2d9d4ae2a3bd217f8e1eb9b55824a634303cf35f9bc754dbcc4c86d431691279fb9eeae1d97dab5a34c76d7693d1043e2275019bfd4db658be278ab7f339546207fd596c3c5894aedfe6f16c7981ec929d6823aada6ab255c4bea9bc94455ab1db29550e6761edfc58b5c4ebb86613d5aac61253bb8293575c7f338c5e62a279ae5b0903fe9bcd718d965c807afc21ea94d77fa96cd049bdef0ff67b97eea185fff40f0386c2a2463eb4397275afcda2e91357d4a6069f))
(br 90
(br 92
(pk 4 7 0x2b93efb0cb901b24bf)
(br 125
(pk 2 1 0x43823)
(br 76
(pk 5 13 0xf5fadb7d84a6dce633244e633e898f04beddc99750b2d76fa7cae03)
(br 96
(pk 8 27 0x89cc612c9696ca97b093f42db12eeb6913edb5fdf9eccab671d4dea67157d2500822f88d2d5b4bd766d319aa1cbe4ad70f8b55a5ab1962c4beb2cb2a1cda5575860f61e972ad3ed771fe9bfb6270bed34f53f09475d4de229704ebcd5ea6356e3e199271fd5c84efb3d54c4db677df62719d2fb2d1e32cb9fa3cfeebcfb4a260f0ecb60118d6a1fe9ce4b323d95e43d6ffc8ea5d764b4cab643db64b0c2f8fbd964bcd6e911bd34da5e5f4b90f07d2f5a0fc3094ffd13fb28aa1c3b5c9b2cc9940f192c12f9afc3ce397d4fc25d6272643f65b6cdad22cb4f99da4bec673eb9f67609597ea6987251557)
(pk 9 29 0x12f9cad13331ed7a38a91fa4be4c92f422a9f9d9c1e76969325f7988e6cb372e2c8107733d6011af2adb2a5eeb7dd0ccab84fccbb53f094b8d93606650020b994be4b6dd6d77d338aba90c539921a4f9389f6a4cfa97713e03c0132c03e6c5b79cb9e7b294c0e671efd153284e03c8f5ad70dbad1ec66693e44864f8e702866315090090e07cb9a9c1e3b0189cce6525fac4cf3c788bd5bc00b9e855b3192ccb35b6d75c82fe498c4f116bca68ec24ce1edb13ff4872a5bafab9324b6bb21a66ee0faee862bea08f339229e9138ac783e760308c6ca75bb9e7f46addd3d16c8fdb389a94ebb138029b61c903f1ed780f16dfebb472efb6d72b8ec4f4203e380782640f477d4985bf357f32bd51e29ae38652675e093083e69ccb35b6bb43020fbfceb2f420757ce051db66b77265b447eb09f5cfa9324b90e7df3a5e8e2ad7b5e84b9173f63f2407a09ce39e6536715db65fe6a67157a92811dba4d88f32d92585aab4f865707854ec32d835ae07bacda2640f8f1e732e76923b67cae6736add7d7febd0f596df)))))
(br 120
(pk 9 38 0x3decb110501e11db291c6acdf87d8aeeb34ca7523ce1b21e4ad2076aa3ddc975771b61bd939ea5c7f9c0792e8e2692eaf921b70c1f470d80f2bbecdede6ade49488811d5bc62e4ebb7cd422c456685a86ed02d701efbe718e4a6a1b039be8e9fb18e70cb1e52d29fe4b5c94d57231d9732045b19da079ca66b32556db55f48e5f069bd89e1b112e97203c0c03cb979bdd85aae61380f5f8973282a49be5486057d33972d2f302bbb923ac799499c52e8863ee65f96e892e66a5c97e8f6f0147cd34303b24d4a725eb667479ccbf03cdb325d407ddc03ca81fe187c16209ad0e477997ee603ccfbe1275cbf5dc3e03ecb2cb01e07c708ac900f0a05c5369a88823f4a65ce701edf80503d3207cddcab629dee6a67156a94bebcedd1d5f6ee5dc07a1e30fd5d00a477e81635697de6319d489bc36c26a4b439b5323a9391f7ca14bb7c0c23b1ae4f701f6597e9f)
(br 104
(pk 9 27 0x7fd8c7e14a67d816181ec2f312b4a480792432904589d84703c0c5422ebc7077c736beda5ae574782bb4061cd48773b8e6a329ce49470182c940a20689f8b0e6fc0322ca758e2c76c27ff04fc7113d3532b5c4713a505a95244752078b763c1405b7a40aae05ba875e721e6f6e58ab3a78fa1156161dbd249ce2282a992b9cc90e5089dfe01fb3ced737e4a09fa9f924ce2a5363133b2594924afb378489ed57d6d99c540794fdc4c80c8b04da0b2521ed202f137bdca499733199c55f46c7301ebf265da4cab94f631f56ca779a7eff153680cc3e2ed18e650eab21c559a12de4b0d303d1ca12700f1b3a807b4a6489da6abd43a64562ff139d42bc0647f4cff31cbf4f860d9924b650998f3188e238961e7153388ff6849f284087521bde701338afba7e3564b73d99407e876458bcc44927356db64af197fca4540fc9)
(br 200
(pk 0 0 0x0)
(br 92
(pk 6 25 0x37c2fb92cbe7537889ac0ead9753ec227d9cb2d54dfd76d9a8a965eaa1cc5056fae4b2c0baac2f3e38ce920e4b96ca7e7bd967ba7c4429d7fcbf)
(br 96
(pk 9 27 0x6dd96979aa864e7bab89e7564889b50e13ee6c74b57a7ed93c408eaab18e1b00c7886052cfb0736f5c537a16938e6b93340bd722232b5c966f59639b19e95e5e609b60702576b1bee652d903e64730e6195c62c911439b7ef39a853e48b9734fc7f3a89d0c398b619bf30f6af2b4b5dae58c7872a9ade20c7873f9ce4e6d3d09f5c7ab9259935405ae1ff9c03f54503c99573b355b2ea92c3696af569569fa3c860d92f73dfd64276f3eec87fc923dbfb66a5743806646dccba987910aa731f2e4941f01d52b80664cb0b2cecd4ae9f812cb996b095a754b74e65afa571db57954d55a7a9faf82b2e622f179a6754ceff2e495a51e278e35d7254570c661f0c0e7dbd0d94d929f8bdfbfd1af0c650aa59eb4bbff104f19457e94e226588ec33b52dd48603c55a448ead40829436b3f5ee3fa8a059a222a85ec921a59b40e01f2f37ca863862494639aea80b35024e39c08aed66a4b324cc39729f)
(pk 8 24 0x67dcc5a55569723b00f34a1a48136a3911b5d9a5d0caad6286cda2e7e80fd501cf42bbd66b5c7cb936cbf843635a903811384faa97d09c4baed1e8c173e1719f6eeead092ca1cd3bf5d0ebcfa46fdb62d71ca652864f1e6a9ccdad2ad25123592b6c0153929da4cc8e602d42bcc8b53e2640972ed35238995d3a8ec05cc131e491acfd8c3d991b1865772cf499c3cb299b0e03d6932079cad2a7381e670489cae9f13f6aae50d1e4a558e70e3a812655c078a93e670c6cd4ffd2d0ba8f1dcc84e8e2a095c8ba0999fc46559119f88cbb9ad67c720244877d49f7)))))))))
(br 194
(br 121
(pk 0 0 0x0)
(br 179
(br 166
(pk 7 28 0xb2c20b39af6d2facb4cfcbec4119fc24ca2c4e4bb51cf5d82873e4446fa20b050e97ac7b704e6d8cde33bea1c2699f526c8dfa6ff70d7fd13d33f3aa36856d887f9596fb6bb7c5a6f60b6cce2782daa0a045facb6089e7ca0c5ae66f6bc8b6d82ff8b746a65cc4116c4f075826d59861976af2989d1bf2c609ebcdedb473ee90cbac4454b3c9)
(br 165
(pk 9 29 0xc697016dcf1cbe631adf7a43e07bd56d36342a9a8716e8f3ab2c31130096c7f13e88cc22e201192cbeb34b994be403ce1cfe565b9d7e245969f1da9f02a2ad3994d2e1531afc7feffca0c5fc389f470b46593ee157f928b652216918aa68cf9b4d651471689ec11fd8a0fd2f259c432ad5960cf3ebc5f87aa79af2aad73ea8e416b33a8844e1cedd7fc717ea58256b199c13db9cfaf3382fc82723b9d8d3e2887f545340d631397daf2fdea2ffe48e046312d4f1c9a6c10591c1d3ab0a6f8f0671c1584d32ad36a2c14390ee66327c4f0453fa7fc12f91100a8b18fe876904bd5f64b7c8e51cba75059d35e507812234181dd5044ea2d5156633a917ab49c7dc3927d067338faaf51902a1f10a99b4ea9fa744415456bacd8227111cd8441f8e7af9c914c6dcdba9e4ad2c516cda5f28951fd0e5d4eb278e0fcbf3a8888eab1388ec6f7eb8d)
(br 147
(pk 7 35 0xd3a29d199aa5d534f5852f13f7c4f16bed534669d6af475ca53694bd3f03913a6210fbfca44e09fa91bae196d99c144ea6f4fd5ba78ca975d9109ff655827bedacb2357b7390d7684c320463eb62954d6875697e99)
(br 178
(pk 5 16 0x5794fe0b4ad6b0bac14aa22db35b5d6592bedbe87)
(br 127
(pk 5 22 0x2ead513a75b291c94bf33a897cda01d2db837aa9e22eb7d84dbeb7)
(br 177
(pk 3 3 0x1ee25f306fb8d)
(br 182
(pk 5 13 0x3ef5e2c5ca71e1d6e036b2060e8cb1b9696feb1ca72a6aef9adee63)
(br 159
(pk 7 22 0x35f06e60f65512136c4f5840edb368d78fe040ef73d18e9f92b6c830f89e701c4f6b1cf5cd2db6119a5d8fc0e5535e8bfb7be4a64aa32c8b098ca6a82f53ef5ca713306ade3f0189e6d871efafad1f71a6b195ae13438cd36bf0bfe743b18d79922caa6b54d03bed035ee9f98f956edf)
(pk 9 36 0xd643edb60fdb5d2f759280d5b6935e1d61365c55bb9463f3ef941d16fca0ee1e549b1f26f0857045ba253c843f849ac7fc3f8c854cc07d2b54beed3880a8a11603806f58b446343269d3c435b44ef504bae5c97519dd78cd3732156d87b36a5f5a155b8b61fa2732a9d449c416ed3d37a7e27357aa74a760b6c42ff0c82aeb5ba7ee63f8737755b7281d6faaed105a5ea24a2aaab44e7a758d36e49826d1304954c943587adc1269c9e5568a63e978a78a0b327ec42134c98bfe8e6a9abac92ef89953b6cdad60c5333282bb5f61f22c11539b480dcadf5bc3835f2f32734e8fe3311f24990aeb43c18739920f541c783e647c4cb540e87831201e6587b8e0b6a8feff35e90fe94035ab772b7f9c35e46c1890160b7d5bc7098cd7e1af458ab5cd34fe0d0e02537697eeb6ab9495bec6009cc0e13322a3f8650f89e3fbfeb6c29f98bd6db00b6e1c194a1edcadff7)))))))))
(pk 3 5 0x2aae4478756a8e9)))
(br 179
(br 147
(br 125
(pk 2 1 0x1161)
(br 177
(pk 5 21 0x15b22c6227b95be54143d0365bd51a75e08076c2b84aa6b039ee2656f9c2e597f26d)
(br 157
(pk 8 34 0x52b2c18c09c47261e169d3a92cbec27b1aff13fd4b9638c9993dc518e2e7bb6cccfab2d1b5a12ffe9bc57280c421f3a94acb6fbea3985af6e37d32dbf70918e6b56c42b7130bd8f91632cba5589cd5132cf24ed7ab72577233e33358332fbb47d8271474252e0f956c63918e758a048b35954a76dae23588d825f0905e334bbc49675c23aeaf3054c4e37fa11300bdf5411a7ef87ac6d9f25bb96feb346dbcc9aa13c4ecb1e232d2ec119f1f07c4c1ff76b2715b8cc5365934f853a2c5dc8518cf7013a8cb0777c5e1802b0f09949bdeed36386c94ef583dc8cca747dbfbb937a35cad73d03bacda177fb4987e61c971aa3e9935f7c864297b624716cbec66d6dbacde3202ef95)
(pk 9 40 0x89ee1f693ab8c2b667ac2396325bb55ab2db114c9e1302eb13bd4ba07e1a88c416c52193c4e62e975b7f599c52e4d8a6cb75b4138fb8ab0851994f190433b925f5b91a8ff40e7d6d0630a3d8d0ad17b81fe90d1aad13acb477090f5c7badc54bef078b2310c8cdacfd5689ed89aab6b2d2eda17d537855c680752e9dfaf76d250652a6ac57dab6d33efd58c688a2449c137bd967b8c9bc2adf46245d10ca6ce9885fe1f6289cde046d51d728965628cb29d766f64882197b95b22df651df0227256b87c430ca22e23828c5f5620928642ed72ec0acb2781565d691a08e2864eab1d76977f885a67bb69bce5d6c6397cd56e7bd96176be918c8fea18e862bd6248d43553ef6c2798ba56ec2865f03865ac4688224d6a297becbead608b5669b690b84fef0e10e6d2fa7ec6d8aede2ad3789597f299))))
(br 169
(pk 6 26 0x1b094e2d5da5e096d1984c6219e39b2c30119465807688b116c59196dfd63f1c6583288511a0ab1d5b29dbf8cbe3f29a947d5ee630df0eb1b540e4a9d1fd0d48ec130e49)
(br 153
(br 131
(pk 9 25 0x8e8ceed1a0ac97726b1fd5ac3cbb971afeb167ffc2b7fdac092ff66c5af1fddc8ca8df53656a84bc253f046bc3cd3206ffebcd5274d91c16ab5aa69b04968afbc92b4cc4beb44550d78475d1705879c75edfc8ef57fdb94582b88df56ab11991ca2ea97dea698fe7ad69abf6191ec1a71ded2f803928e6b19bacbb133acaad7648c846de1c3fc0f2f39ce5d916b91d2f35e139113116a63a7f66bc6445bb4bfea21d16d3116c3d420eb2688275a62a5144458427af7dea993823040c6dcebeec1d55128eb82434410fbc44787eb3576e18553ff0bec87ade4805ac031d0983f366b8c76f0047caa1935cb8b646ef9ebb10eedcff3f8cc24d5b7f20712faf3540c7f35ebdd643ddd1af0aea75b14651db04bd8cd9974de4b09428f8d6e710852594e1f128960e8ef589ce2475d75e758c8b675b697634628b3660aa2c12e9beec4b9103fce6d121fcda0ec15f350fe6bc48efd421a272fa5c96a282db28b603074d6070b653465bb9d7ce9aafb36998d34691abead7aa761c8d4387e6c8e0525eecc5331383)
(pk 8 28 0xe67a331bfe1f352340b15be4ecb9bc73b71ce184c8343bb21d1b66eb1550cda3b5d889be040cc6e1d7862cd8ed3a556bfeb04c55da6db689d6275b88a0c0e553ffe90624f97de93fc3a41e120c0cfbbead8cb04e141a5ed71380dea5f4dc6b6cdf332ab056e7d9d882eb04913ef481cc5fa3e117bea0f1997cdf767f90824d229ffc1d20cfebb16fed84fbc119a1d10285b8d1094e551fd82e77ca1882df6dd6ea853615bc691ae6bf))
(br 105
(pk 6 24 0x64318651e352e2709e72af9cde9fbd5ee3fb5e12c2bb2ca27955b65386a20afb192472a9db5e32de2276d97dee52836aa1be8651a047bf3d967d1da8b25ea1943d709e9267)
(br 157
(br 131
(br 162
(pk 8 24 0x1efefef875e5d35eea40d6f3892c0ea91a64352f9b0283b5c05077b91239fef7d510c2b9b650448605af03259e9ee0e476a8ca738d15456fbb148a5e4bffcea12070f6f935b5cde6634df22ca16fb88bc27fcbc328f66b210386539976b6d7190e623af238bd8c98e2340fc1e7f8b28e44e630a05810cdcdaea16a90d0cd49ee1d4eb65b2c436319828092daf130896390d35e04e9865d9582b2c02260b8614fbcbc8d2343be0f14f59c36ca060ca5c6ac06d7138cc1613f904d1c0a8d783d0e47731af0a0e34d5bff1f)
(br 174
(pk 7 19 0x74f276c8ef0798cded79a67b8cecb36e5e0123b6ce2d62f633d51ffaf31c2162a5f0cd9132cb43731656ca32d84ba0e88db8d70e4bc13055bb14d975487c3379ef6592cd5f903809ac12027316db282deec525ebc734704ce6b771df)
(pk 9 35 0x1680629efc37f8f9d340d1cc32d672efe0d634c2fcb9631c3d9d9c46580d2ed940b330946e29f2332d8df87aa6d96519a579d39785a0bad948733254204166301b7cdf9078b3e34c3dab4c6d5167c88df0227ec453879d3866b388a632e56ba5e8ea1a1d8ff3b1af951a05be1976b54c62756d2f092947025cc736d7e2b7cd642948fb7f03adb0558e74edddc8a40e190d2c3d63334740eb585bca71130890cd31f3d21a5322d5627188cbc8d81a4bf6cc50553cd3094bab6e9987b54b44bd6553c7281a43018fe69eda355b6b2713a6e60298cf4270c083d530fe461112959c336ab6130538ebc21f148b609266339a355b316b4da53a41e6cbe0f169a6074d6262996ad16865b4ca7b1c73330ce5e523eee46ac58b7f38e48264da938d96e511fffdc0e01365adadcc66d60851717e48b40d3a6d9f1ab06e89d1d0946b6207368b6335bf295b529785fff1989d1d5ba1d2e632ca81ad6729156e900a9790f19fb339860f483c14aa084a5794ead814cb2c7357ee7bae8144c27e28f88d07c9e1dc41e7078136cf8278a3e0a8e8e9dc46730676538add03486a74ca197b9162dfc46caf196d95034f5dc8cadb031dc81efc30d5b591ac50b3080f288fa5fe0721)))
(pk 8 26 0x1ee25b6176f869b1acaadfb99d3f4691d3a23dbb6cf47f5f824da3223bdc9c0bfb912ceb45f99d852e698ece60716ebf138b245a42faf18daf39b5da585f2de1ebe42625af34c13230c3aed9553a0eab4064db189e56a911fb9728842edf61111f2f7a79ea1b0955a5da32c0e12738d0232412c68ec23336ea8bf167eec602b71640ea791dae27024cdcdaa9d6becb364263dd7add3a52145f8e641b1ab53f5963ed97be23ee7722e59852b75e9d5b90e3211d2d5ff))
(pk 9 33 0x7b987c3a7ed735ccf1a31d6e2735bd44926cd61d6e3b13892ce04e1293bf83746590ea43eadc6b98b2addf64bb5a345913b551c67ad18c6a31c6b3bd5da737d586bff972ccb7fb09e3708a51633a5fddb1d787655b0b5e740b9261c4d7e4bd8c4ef53e8958e877f82d3f6294e921f5d9485d06f72cd0f2e9d53c3233074305696d9bd93f23dd1abf6488bb44228276ada888ead98d44d745397964cc18c71d138f5996a7a10676ada36643d9e9668e2734cdfee527bbe55b49091bc1c3e7bf4681cc732f5239ebb576e6359bc5c5f86033dc4c8fbfcdef5f93251cfb474e66b7fe93dc0cc9120a27949da44f4c986070bcb8f9039bd0c07322226fb0e46b384699c670fa7e7f22d7e47039cd76d213649bc14250fe75e196a810fbaf6bacca41f97daad969b77aa744e477b809d4de10c0bdc6ffaf4bce2d9f2fbdd25d384ef85c5b729487fe80755eac2db0ce6d16d243ee5d70098a7533f2338989c28bf7d691399ab54446cb))))))
(br 178
(pk 4 7 0x106870188e738655023db1c46df)
(br 171
(pk 8 22 0x78038f372b88cda01e65c3a7403cb48f3de1e89ee9d2797c03ce79a594ec39f6ac4f6bc27356e334dac27b30900f3e725b26b09a3c082e4799227aef403fec35e4967f2636f84ce68f0caddf68e40d7c89d2203e1ca691826f4a26d6b257daa9440ceca198432e4eeebed54d427517d8913baf75033ec3d8227ebe8bec3e14a200f8ece8137d41ec113d035f79a6bcf5dd0113df7aa0abafa28da242df13519827d59b6e13b8c2703e1c8e9d44ecd6a859022aa1b65944a784bd44faf438a64453332af0676e29e162bbf2f9a9c6cb35fdd8f35e0ebec87bbf38a1d6592312f501e5bcb8b20a022658ebb83b924e9f6044e6d7a8659adf5b8444daa6af58c997c7845d51f8e6bbc50e717bb49b5dd61e75d9adc4e9f)
(pk 8 34 0x7508ae4b2954c28e19b1b5565b64e2d7875c9616bfe4177c938c943af6e31990f48c4e2c98cab667c992f937bb51d8748d2e2c810c9755ca3dea9723d6ca26380227f295b05c9876689eb35156a9e335c94db281c4e6d59672916be747cc78c8e57523890752dc96bfec751f232a2c3c65b7c1466e98f5bb5eb9172aa34976dd1c6bd5796c218e6117eb1d5160b61d650c7fb064772bc5cd6c2405ccb7032bf92d44bfe427888b212f516e1e6d2cafb3531bd0ec8e9427a1c056598d2eeb588ce0f54d2a9cdaca23583a4e124f65f4bc946b5c8abaf357d9bee635a389e078e60eeef0f06044ad27d10b92a0cf913c94dc90f41efb274b4244fa4da6b3d01fae00ba8656ed74f80dc7))))))))))
(br 127
(br 155
(br 121
(pk 9 30 0x2a152318e17ac3e95e7dd70dd5a31739d37c93fff56c5a0f58feb08b6cd6b89e2a22918c45c2bdd26dd61bf89ce16869feb8d2c2a26598a9dcfa5ba6e887ce985c34e3125bba5b8de1815f61f13d36f9d218fbce202e42c62cdd60fcde4b03d12a27b6ceb861f05d7cfbef28e900c16370558c62ad3b857e41be133026c61b9ffa51c9f815fbd3999068728792619afb641d26cc49b01a7ab289b6142f9a3fc2d98b3fa1789613ee9f58c3373a38fa66e215339eb9cbfc2157bfe7dc3b8883f0f764188d8ca30c228b8ceb30bc3e115661fa7e21e45a42b456b8d77b9a7d21cd8583e22397bc2ed20b7127462371ca17ce141f117bc2ed21b2d1b367ee78a4c0ade470fa468bded215ea29bd9a1edeee706e2e3b87cbf0d9c52c362179f094566f9614cb4bdc930b857838c75b0225a187b5dcaae72cad515491ff96500d60efb0f0dc33fd61ead0ddaec127833fa2e6c846ddae1bbfc7f196b33b8965b05d7c1f6d93dbb9718b6dfc621ed5b34c1d5ddfe5a05c3ef36b8b5774bd8233fa32cbe3ffc89dfbef0ee1be905d1cf32b8b)
(br 131
(pk 7 22 0x75029b37b0f1697dca31f8ffb80a63ef00ff89c362d86b02333df0c03b6132ffd39cda27eb84f0d8cc5b3697e89d61b0dedc1bb5d45b6020ef909e1b8fea0f514e22d97c4e133681dfe7721e911)
(pk 9 31 0x199ce5d7bda4ceb3e319b5ccedb3a87774def8615e059d36f58f37d7dc37fbd3dc9b3359a756e18c2bec67aa672bbdeff227984daa2c89d3b1d189d608856abde677dc3c3c0a13550fbeb0f9b6a69b878b2899cda574e94c596fe9faddaaff27966336f08b59ee4db16df7bc7dca3bbfc9bfa6d2fa8a75aab72cd4c591135afcfa223619c452331926db0b8ae2d44e2eb07027f51c3eb3bdecd48c1d189861a8ad77586c86f7987ef9fdca6d2171398b3de189d3f7bc0ea27a31cd6310ab74e91eb41543eb1880ebf1bedc8e7f9113ebc435762817fe3b97e6f3ccf72fc7def12ffc051f7ffdbba7f8281c36637a473e86e889ce5b78776bc2c86eb367bd140bd996425d10f82a09dc597748e2702bd3790c2ceaa134cbf919b648fea8a276b99c551d758898cbf3aa99266aa895d665f9260b9d0d70f09fff204fb07e49aeeff04e5588b956c3d0daac6674eb6cb302d7fd164fbc255065862045c594ebef9da411ff7d61e551658a862a0756dbfef0ccd3368cb2a87b1894ef7ab6c2773eb6d4551198eebf1742ed782b4fc8d7be6cd1d0382fcef797fee37)))
(br 164
(br 98
(pk 8 25 0x10facd5a56e55b6d3f3bd9a7ac23f85feb1623fb4ab5b667f7378146c4e37a8b6cc2ce5f7bcaefa276aafc61758fe0ac59a97db6d3eed5073591c16267c2d70257e67c7f5bbeb48dc4362d4536eb5f97c36d2b3238a9dea65b9de6f5984daaa212f730cd91145f567aaff609ac1b9dd87ae6f35fdcb347289fc13843631356308e24123f92d845b13c3edb19691eb9de55569f71603ec83f0d8c597f54d462ad258c6f59a779bd84273627fafee03bddef7d62cbebf049cbf5ef66b8c96472ffac0f)
(br 94
(pk 8 35 0xc7ae37c136bfcb2d134dca4bdfec16132944c409b1eaf04beaac3961552193cfb5a11db355ff363f8b20ddf66412be0387e1fcbea643338aec86c7bd634c371b91968e8fedb07ed94c86c0eadf106b996103df52cd756a64d426e57500f43c59d63189271d70cb41209632516465a18f1eb4bc379962db6315700f154730bfcda577d0384716ef0372ab54499cc344a2d311298fe48eb58b13ebc196a6fa01dc6e57d5175a9b6b5e6b19c498b9b218b4ea590e38b7790cecc2aebf)
(pk 9 34 0x1e97c6b3586deec7e2789cc6045962fcc7f6735e649b1262fac0b2316c5a4730bddde02c8c04ec474d423454dd99e436f1097b91daf168b691b167575e9196f79b4ae6a80f62cbe01318485795620bc5daf70589e190f48efc7ef78075ebb8da36b6cd330f1bdd98b6deb8c6ae62e6cdb369042c4affe36e900863570ae9cbf321fc07b3d988614d6b1cd3728e5ae05677b97dff2302da4cef78e48ed975ba844da9b4980f69181fcc8110e6fdc8b3540f31801f3367b2672ccc70af36f4d9eb00647b6163bf41bb0a3a1b13cf41b813a95c593bc8e5f36849bc4e6fe03fad36f7d086b8dcd62d955ef7599c0f2395d23096bcb3752fb0914188906e51c255155a5b6fad5e03dae5d0a356f7f983769872f32ac0b85de36f7455996013503a891cdaa63699c94eac2d791807a89149b36ec8c605021232d2337d0817aca8c581e01619263f83f5155ad7f9bdea2993fdd4091cae298dc2299699bcd76a0df09b44e6bc07ad2c054c9562cacd453c8abbaed259bc0849d44e3e87c955a313599e1ebcbb14ca95dde3bda85708638391dc46a91130ba23e61201faa5f379e6d59ad780add5089c16c2bf)))
(br 170
(br 98
(pk 7 18 0xf717c6e7b8a42deb81ec3cbacd3c49ceb08207d5993fc6ff48603f08f95f7df30ec7da4d94d82d69caae5d62c5dad9b1fff721ea8a5aac6470ed5a37e717e6d4c98c26d8b344ed76a3cffd8a86face1e6e73881beea95)
(br 92
(pk 7 23 0xd789e7774965f0389db2fa0dc4408158c36498243bfac3cab352556d866c057df3628cfb0974d632c766d6b928f814cfd6063e6268ddb202710f86dd6bf02b78364b35612fcab774f5a7dd77729d4f77d13)
(br 204
(pk 4 10 0x18c44d76f66366ab66f18ab5efbf8b)
(pk 9 35 0x2e95c3937d9a188de9b31d0c1ecd9b4fd2bc36bb274481bc3c15d4b663bb72bbafe711ed149fbc4a8e9de89ad3494aed22a5366a7e1f87681ff5324409740157274961e99c66c67d0e64524d81bfd0d767126f640bd2c3e07812eb7ffa3ecd9a69923aa1402996f3fcae932f8f7082a96577a6e3508569ae9da71f8dc8b156d374ab79a7e05c22c8e4242caeb165f1b815bc58dd753699df24d1d6101b9401fbff9732ad1562cce4a142bda5c66f110924d85421b81388380d87ca750869c7222b64ab3884b4bc40e0454bae73797f1d08657293d5f3bec544d0ad21f38b940e18cc86d5b4b617502b491d12c59ce96e54c938ae01ee50182f736a4598efd253eff803caed75233e8626dfef122d0feb9e3a6d189288cc9f57439e67549dbf807e2d84ea1bb192f6c93b8b473fc763103ab6f96fa7e6fafcea06203c6fbece2e93824a9e88ae50f9c58b6a00beb0b48561e6d37b343712957f802250c025445f5a4360738b3831c591b9d57e17f3ad5cbaf008079d664be18c2ea9b5840baf2524cba2a07309dab65f91fac0534e53f66fd2f87c3614069918b573fc0f384449740262ee9b2ea499e9a8babf56d848fee057bb54bf13))))
(br 179
(br 157
(pk 8 34 0x1ee0b80bdf4ea7e12c521a550f87b9b2ac4e6f0de1619260466b72384c319d465b318c4a18dc6aaddeee98cb329b4bcbe6b37ef91c7102124da92dccb36ccd3ac592ab633e1f071aac7d66aafc09f7cbe32c960a12331ba1a6d3ad7798b652eb56c87aa5f87c69813ccca13c27f90cdff758e559bdbf83a04372fca7609558a1ed2f198c5b64aadb0e1e4c9f4086e6fcd33580333fe4aada5f5a16ed51f6161e2dab7cd9c6c9f448153645b654bc6255b7f6dade677d5b02e299c4f04e2c0b848e5f94e62c2fee0b9984c3ff279966df4bd87956d76d82d854f62add5b5697c2733ca2b425ee1399475d61fd24dadc6595)
(br 125
(pk 7 29 0x136ad1f72aedfea26b99b163283a6f6f9480c33db87e6d57c97caa6b039b4444e0db66f212c58375fe6f99f6d8dc459657d83a7dc3511388b5437fa5986e045d949b4dfe6f99d1adb9fefa2e7badfac29fb26caa45b963753a03f37d7584dca6d2c8c3aeef)
(br 94
(pk 7 27 0xe556c44a68acc0e751892cde6d288dc9913be3cad71381ce9a7e15e77e373ec4f31ef87c4f36bd1ea92644c59b18f60998e71f583dc31271fa4caab6c520522716b07cb20a7e899b1d7bed437ffdae372889ba7379abacd57721356fec1b8b8c53631c3138b21f35b38df6bd1258b384677fd68c2370f85d1cfbf962cef)
(br 120
(pk 6 30 0x6a9aa194ead8b18937c33d7187cceeb174e5ed6eb144f759107e9b56c9335f0974a72b7a4d576a7e7aadb09140ad499d96d825adbef93892d1d)
(pk 9 39 0x7c9aa9d03da658dca7f8dc1fba73a87c67c969f9dba47bee0422ab08938d2041cd65265dfa0379d3a9b4abba15e55bfda42e797c9264d8a566ad7fa65da1bceb7f3a90c9ddd2ac9369fae9dee2409fa26fdda53a1b9bc2409df8b3e98bd55f09cf705fa07694c9dee27d62cbe62c3e0336be54f379740f367792d327dd2aa294e9e4376a024aa543e633d07b637fbed32c113c5b788cf8b107ed3408075789b99d9367dcba4b6feb30dfe8638393bf2170a010fb88245793a5984bdd5a39ff150742e05f93c9543e31d5bd24ef7410dd4281272acd63a1e62addefb4324ca5ca56744ef90b98d378407430fab532630bb5c4ef9db094f36361ef1861a716d32db028383a29e5016c7fe43f72cf48d50ada2185171d709e7ac7f9ff450c06691b89e7929c0b165f61389a975b6d61531b16028e1d312222d1944e0fff9830cebe9d5a3558ceb05cc9625f258cf9d6006245b25379d4f4a689ab186a890318becde97b643a059f123d92a6f953f3bca8baaa75839b237355ff8b1ae906e8e06d03a2fb4d895d94829bc8e31fb87a2794efc20dfe4d6db33)))))
(pk 7 26 0x630da4c3f55fec3c34ed91b58db169a87d6751b3aae3130cfba3558c1ceb19fb866b76aa7eeef4ef93596674c6eb7438ddaeb6cf837d05d5420dec9d337c2ce36337f4d30f0fcd9f11e838521fb92604bff40da74596cbb40e5d2addd53c9313adc27f585aae20dd879c56eff097595528e244ef)))))
(br 179
(br 125
(pk 0 0 0x0)
(br 103
(br 113
(br 157
(pk 8 31 0x9746a84455078ea149319618a7819e9d4de9bb41315ef0bb23e4346f9b1f8b635be832e6e192ef9b34515283c848d10e37dc3de6c2c28b66fd32c7e32a908d4cb5cd6f97bbcdd6140c264d0d90b1f15197241f07e5c3a46e1e0a53733bdec11f6b9dcba93f6b79cb929be548d2161e5ee74431d77c4c997199cf4179333b1a5084d3af310a7e65514726fe489dd78410d8d4fd87a9ff48741e132366585924ea37ba2775ea80a9750b15bfccbe53f063be3a6a5e6995149634422aeb6df29b2752989dd6138508fd08ea9f77cdf7ded3257b27545c262e9237e6cc617988619bfee32058dc3146e520a34e5c5b6094e216fe22a2b6e64dfb55caad92be5a4ce19ff25c629ac4030a17be29ac92cdd4dfe51bf0f545b2917)
(pk 9 32 0x14cf254f783a888fa7542d9f2b6650821d5151b0de6bbdb04df67763f0dc94bb2a521dffcacfb09ef803250755b136d26b669d469295b0f24cf2c96fb94a857ad5344e67a20ee6a9384deed9f75a6ebb2cdb73440d3729de6db075762c928dc8cb4eb2432c3ca849585d32f97fb3cf2df81ac10db909a377d448de50a209be2e2d865908620dd4704ee304a86081857bcdfb25bf883bebb3047b33d91bca33e16fb83aa4df34cc3c3daec24df8d59b94aa5c370ad17c84277e5982b3469cb1bbede446a94ba88f987e281ee751a21d26c94885e7325da8958cfdf77e9d01a5c2441628a66446e0d123467fc9d0abd29e8df77686e2b4ce1fa799f77c5ae51dcde04bcc328e091da283bc30bb95457f8cbe43ec57db499cd532dbd7283dbfa6e4a212963f34904f20306fbea286d76b))
(br 131
(pk 9 28 0xf753cb7ad3a73eaab656caceb499c6141f8d3a64bc172b76aed45ca52459e4772214f3a1f6c05e775db9f46469f7120dda909adf60dc17e74bdf6f78ee861eda58277b6d5b3588eb817e71138cacd6d65f677b6dae12f48e977a84111662b0f3308b1f19e71eba65daca1484fd512ad6e3dbece3eb08b0c44fd3de3d9d3356d066b67d9d6066b4bc978cbe95857b643c13bc872918a5ef20c7eb17f9f48bb3607bcdba7ce334752f1f296fed2fb6b9adca126abb3ca89110f6e74d36216be79a5b6c2223138c7b3b89806e55bacb71226c3c6d95052e8b1d6260a9d4b734f25e0a2cf87cd6eb16fda83feb48438982b4fd7dba6ad9ef5b8652e5f3a6e72b3bd822915859f2156d3a8d22df6791dc88776af5fab0adf4d67a22475b9fe1775ab61f35888ad8ac3d450ef76953cef60f18ee12cf3cbdef50725)
(br 99
(pk 0 0 0x0)
(br 119
(pk 9 29 0x65903460d6f89d4522523137ca2c1a26514cf83743eda09fb04d3b0cb321c6b7f105447783abb4bc3267256bbe81d31c26d7035d9a697339f76e29c3e88ef6dcc37bc93057acc9467d1a45b3cf1311a7f62368cbc4bda633ece107e864ee5da372434d5ba2da6cac3de67a6b17a8c4f3faf219adc638e4b75d24c1d164f2371246b5c33e6bd6df41d2919cc452ba18c31650dce4f1c90c5de3bc64bb0c54a8bcc95ef133cd2fcf1281bbe1f6d30dde61d0c837c3d2f64a34ac5d513cde541e031dc566d072a7fcdc2cca8542add8b1edbead928f35d85c4215c3c4e74def431b95864c19d35d820751ff05766036b84def0cb253a67c53cb9488c3fd675b5c370c849284e3a0fed8225456677c806111f1293c32ce6e4684b5c3fef6c43714f862e2ac47fc0ebfdf22b290f83814cc07432fb656482b5c868cb19add3aad80de62b15290fbdfd629e507ca536e513e7)
(pk 8 32 0xc845b21959a6e63fd56d3675fb9ef2d62d3a7a8d05a06e538ecc1795671d9a1cac449329729e427841b98865fa3d2ca6c1bc6a75927bcb91b8b21c6443d146a756e33ee5111bd3c947962accb2883e7857373cdf7d4a856876909a6d1b8a06ef505ff51ae3c11f60334d371394eb71ba5e97294e865ca79fab167dbcbfc3ec54a0c4328eadca497e789dfe4a2085df2699b44baf7c4386e26d643ed92f1371bc3849ee264dde6452edb2ad1a62a50495e7088dcb4dacd2e9d2a61c5b143ef7139e9adb6eb6f)))))
(pk 1 0 0xdf)))
(br 121
(br 155
(br 123
(pk 9 31 0xdffbfaf9ff188b27db1b7f7294e7fbec3e32e9018855b678370f6df62dbfa3566b7697c8397dbacdf75675cc98dafcf18a6232ca4ce918ddd2cf6fa64f7acbe67d4cf395b55ff3fdd6707bc1e08dbe22bbf29f6426fe1b9642f0e1f7fc0686eb74fd4521c5c1bba64ee681cad31cf51a2d29cfb2105d65266b656aae1037872f61f27b015b9756643f99ef08cadf28c73ff3d879efad3fe3461fb75bd5cab32989ead551085dbe2d4a7d918cf4ad2e513d36e77ab5eb91ee61458cb67b4b94f51a97c3ab64bb64bde6df4c99ec1db3d07e95e6beb6ad2e4874a4c969324f51444d348da4a61fa27d3b8ab6e0e8f06b1ba2cf8cfbed772f6183c376b25952bc638cf330d819e92301c69e70e7980723ad99fb679aad11652119f47480ebd5661bb3e8955ef10a467719631efe2a98923177c95)
(br 165
(br 188
(pk 9 29 0x2a6fde3d997c8f86e31d66b746b145b10b6d44104298d366feda1a00dc2a0f36cee97673cccc32f3956552f8b55a75cc85baca88bef92780e74fbd708237ff93321a458209f57ee668d55889ed7b8ce5f97996afec3198e1b9d73ae525d6ac4f99047675cfb0189e4bcc9888dd65b62d8889e81adb917e64ce5aba2397326746b16f5116bdbf5b0e6fbcc588374df80c86b7f6d8b6279b78aa2d303f2ef575b25af1154d63f3186e1a6145ff9df17f162ab588845b2b4ce2df7201a2dae13e88b8aa19fce08e70313d2eb76f955b6fb56a353a2749dc582c1fbd4443702eb5b8ccadf4dd393b2efab4c9457c0651d71aece3f9107b045a32c8c3e77d459c6fa1bf6fab7a916d7a64be512ac5b759d7327c8dcdff737f72a671f9ee4f057fab5f0e18f7c5abdb7caa689e5f4cea85f6bdea97877ce08cf4528b4c978d327b05af3a66beb45b1719c2efb7ceb820b3be4170a976d9b74466f337e655b23cf)
(br 213
(pk 8 29 0x7980d2f568cb4caee56c330f2eff56f57b8b7fabf3718075a7dd58c380782db055e7446550784dbf83adb2abdc622a8c46e59d5a32f9401a5f45b6e515704c113e1856eead6cb4cdf194878cb6daee13e1caf06e69ba6074ce2a420cb569ea332137da633e3fc333a5ee5170cb6feb809e9719d12a2fb061a57bcca21fb64e2132a81b6ce9b946556aef234b9a61b808c68bdcd5c13ed82c695ed642a7f37ed9628666982f278cb083233a615d75dcf313d830ca33248c62fb62a5e458fec11044f2fa64855af79dcd76ffc899ad64bddae69bccb41713c55822148d77436b22c9e7aedb3ce1df78b)
(pk 9 37 0x16633ec3c268d3881d3a3307e53678b45b1502ac643aa2786d5a977b955f6e504fa2048746fbc2debb1627b09ab75e21955cb466cdff309e773cc373efdece33f6e41fbec8b73b05b2f7a5e2ae5698c5174bdae13c0fe459b4d71186162b95a6c62d5805a6142a62df357f98779f97e5508242ce3fbddac9ab0cd532c32c42106e230328eb87f2d03fe63fa5e2080dd504421bb947718af8c65f1dc868e4aa1bbac62a3321ab2fc42992647f698cb01edc9aee519f018cbc112e44ce2d86dae33f9d684f7bfc92ed76dcbcc62ad7cb162d86f0e1577de63727d93cd3608cb6c885f203cfdb0ee0dc5de7bf9441f09ecfaa20b0f188ceaa978fe5588413bfd8d3e37d5833618697b97dcf32d39c6583a312ae090d4462c52109ff2223515f07e641f7db045bd70064f6d8fe7078230745b196dfc42d65878dc9d318bedae4f697b162d2a8ca54e56aa8b15821340c5af92fb171a25d44aa318609f0c083f32f371be45b72b5eb57735f3c13ccddc8859ec3c313f8c74bd2bccea2bb85bcac58b8336792f176d8b40c6e1a6d645b79c83c16e51a6fc65b0f22ce98ca2d6dbed2f7292bd1a22f77ab08ca1709b38a99faead2ab7f27b62b17bf23)))
(br 116
(pk 9 32 0x3ad32dfc62db196b70b9a92addbf885d7339e1ec4286392ad8db66f989ef7ab3de88c03e9c99bb933ae4ce1164cfb333833991728958728d142a67699321d48cb3610b8cb1530998390ca204a30ea28cb37fded7bd58b2e4d333b6c91953de33fb278940387074f58291b5c6516bed5b4eb6c57e4174cc852f0cca92c44b36fa50cf5c6562d5a677d9333bced2678868ebcf3e6dc669f9e80cca5785e222cf4b19f3b697866ce7ca67ec7cc3beac9ed3202310a536121c0be67de1748c4fdf6334afcf117a87b21d9d45010ba4605dabde3f955b105a7ed9010fe6743e7926fb19ccc449e5bb1b7f3e54c87c231be76e3a19e99619192622db7dc75722743d8b7f2a2db77ea294c069f9f215845302eb265544466f78384773d32aaf931b4cb31996f33cffe3b570d447f7d954a2ce4ced8cd825f056c9faf32a9ac3d8b19e9157bc1ef098cee1ab5e5d61f93fe1df69f9bc597595442a2db1173a18eebf)
(br 159
(pk 5 24 0x18e9ed92a0f3197d3225aac872db5d2fdb51487d25c97e1f1687b6bc2e2a33ec3c95ef)
(br 81
(pk 9 35 0xa22e1fbc3d50da1d41ec2b88db72ad759592cac117ebe2fc899fbfb633a98770733df6d55502f18fbc01c329cdf8416ffbcdb214bdca6b16bccec62b6f31f7ff380356b965f3186416185d0475b63f508651a0a216db7e1caae51dccb2e46d93c475cd71962172a1dbe540b1f7d6fb90879e3f97267952f95a3ec102efed9ff84c602387cf231ae637b80aac47f2fc62cf299bf7fa5e216fb0a5e462e08f98ab96e34bd9e6310b5eee58232cb97389788fbe1daf8795b75b6dfef30eead1fd9e21673145d925b0aaeefb2caad97ee36a95587b7f4bdcacf1543b93d87b94d4b2885820331b7f6d5a5698c2ffe5cb4c1f56ddc8cac3d1ac54bdca215690f6cb90d82f9e0f85f5c13d2356daae3558972e54bc36551f7ff99683180bded5719a8f0681c7dfe0697b5caa1b64bad9e2db0f1de640572c3b93606e36b93dac8ebf3552a3156820ea808175ead7abdc1d48d9c0a19cb839ee226bfe5c8fb48d9c7c08cda37cdbe9d35f6e5f5f9ae3be135ec67dab6c94bd87b14b2b7c7be7b5e62db0235521eb8b62cb094e1f7289e221ab944ff36715871544f438c45c4761ccd1)
(br 170
(pk 0 0 0x0)
(br 157
(pk 0 0 0x0)
(br 207
(pk 6 22 0x4f0269a58d58f60648f9491eb21ab209652a8aad7db2a5b8b8c532ad155b79eff082968855b65958a55d25f81fde2bf18b15d60a99db1f)
(br 214
(pk 6 28 0x1953b5b24da090f16441098082f2e83a43b192fdd1837ec159b9d25f0b7cfbc921e642b2be89f600d972a90f7bbd417b5e34e27f9751a15a3a432617f8ae2c228cc842e03)
(pk 9 26 0x3365f438cf2e0fc4413d3ace5ca1df6632ed990e2603f27998cf971998d45d525d0c279dca69197f1a01c937c450d32532ffac00f350cd51a9d632f8664f719d7aac9679d633611b3ce1ca8cd2a91a645cd710e67edf99542a86b5937e461fc3a67b080a46f76ba6fec1995ad8c4874b458aad0f8a62cbee971fdd6d7bd5b29b60f84f5d116bcee7dc38a60e14cfe30749dc214f46b42e7151ac25356b8ccfdf9182b44a65feab38cb02879fba4622bf438fb05aacf0cfbe608f9e7b60fafbae8862c7d4405f65f0575eda994529443fae3597dac71893ca8f33dd9cee33fd8cb1ec60f983eced33cc13e467743bed56184adf4c46fb4bd3b8fdb660d1c4b3ec90ad92fd4536e46699b24fcf1114f84a61fff35cd713f3e64862e177f34744127955f65f039728718bfc293626ad3ff3e89fe9487173ae646e4cf79814aa552f2fd0e32ca3f6174c8677ccf0cd8a5f8095646fb2e9c4e98ca372df0c87ed936c65947cd323e069615a4ff34c97c2b4499cf2e46bffe1c278f8c53ba1d28777f8f60ab94b943edb5cabf621da8be9))))))))))
(br 164
(br 131
(pk 9 35 0x1896e27e9436ffae74c5b5d82c55d15b60779cdbe918eeeadd076afb508dc59611ac496ec27a139725c8e8c44f64864b8e56e9f8ef6d926f3ff60b950c14c6c2127acf6afb7891ecc2ee328ffa544c186e50fb50509bed8ac29602f778d31d139b03706e444f34437fb503ea8c697efc4e8dc8ef13d5092cb289eefd1d66b65f61f09ae41bbc48e1f6903f598a359e972222123ffb084c6c33e6b0f6474b869c5b6cbbf2ca5ca186e313d09fa84ea5c634a11485de13d20deedbf91cf5eaa3c6041b763f629846eb7587b3cb7d226d50386c97f538ecc9659f58379dfa10827e97d6b79ab6cf72becac87c94d97dd701c45cbb66a30f6b30fd0fc220a9d0d8e5caf54b1b3f4f66c2435a1bcd5b7294f6ca7608fe121b719a4178c55b6fe3fb049686e327bd495af2e09e1fd13e88a38d7d25b13ad96ba280e6b92e75e40a26041af492de2d5616ca5cbbf3d16c14930d83ff4bb3adfc26bb97cd76bef1ac6b2eadaee8635db19)
(br 103
(br 165
(pk 7 24 0x1d3cc97c8f5c6248ccb77ef5017d829522dcac5104374af21a0e885ca021886e333f950146655acac70dd6ef791a89e46bc53bff51dfb697dd9afef031f358ea255ef1fc2b7645b15ae15db397059c6738cefbb6de799fa4023e7a6a218ebb487d843bcc65c59628cf9fb0ed98a0402441efd44c6dddb49de1fff)
(pk 9 32 0xef095de2aa3aef52f93fefdc6fb2388e7197691e7bbdef196d7c3d36eeb1f97c9477e91df2dc8ef3568d7bc7f434bc22d12a3d7067e3bffc8e8c8f31b8cb7f83b586fe22bbd2f6b1641787b16d4582f7bd70886d7188dc470bc0999f7465a46e34e8fe6fdfe194d976e30c56661f2e1ac57ab637050c9519857d44a5bb3f4a887d0c4dde618d12e28548b05fb123bdeab910da61ba7e1ec16c281aeb25c974984c377feb99e8e46fbc13df92fe32e7c4cf25e6bbbd8a860af51fddfb0f3ef8cdf9ae3243595acb90f8d7ef7fbd02bc9fb3c8b0f87b37efab55896af5dfed2e32f9fe95de14d79d1788b60bc7f62972d486778660b16b8f6fb10bbd23433d1de4b76c1394c477a882bacf466371eb52aff4743ef7ea953434dac0f447f48c373f61b5641b44a721c8d1aa2972f554d4bdae154bde48b6962866d79e44c3e24788cd0352f6bb4b958aff121ecf5236fed9099a96d9cd73368b482f508a8b6134b848cb48d1a194e813341eca20e2d8cc6e55a4600faa61f9e5495de357b5cfc6b61ebb437a6699eef6287c17899a51c1b81db))
(br 194
(br 75
(pk 8 26 0x11db35ec7e556fe27b3b0f36d0f54db2d8abc67935fda5c97c355ed119d2cdb021255ef00e931697ee809d7db8883f09869782361e18d6bec9a4e9966a92f7ea12593b660f67f34ed97c2dc88cabaa25a57738fd566d7258240952b4bbef1459daa02f7b141c0fced2fbad42ad5d695c855675f8dc0acbd10fb5e2d885fed2f7c681bdd843ae0f61d03a5eff0f857490f6c7a951b35c4c31d78252842b97dab4bf778798667190433a022adbbad8b6daccd362bfc3ea2ad47246c12f8fe477692377b48435a60b15a47f2ac721bb5f6c7d848f6d306ffc55109897e17c6277b7f10b09548da5b622ad7fb5cbfb119ef24655aedfdfe2db6d3f23bb4310fdb109f823f833ea1579113fdb7a40fd)
(br 89
(pk 8 19 0xce7d197af2e424674a1de2090a8b584403f46c9196c224d926b79d358ef977bed8db8635778b6a21f5b916f70db8de486be3046fef3de8e06ee5a4d441f92c140de89ada8d7b6511b0374aad8820ebed45de3bd623105f65f972ed1cd7f7091bb96f76bcde5f3d7d23a84329762c1eedfd4498936bbbd6526dee4a4735bed424b7a8283f0c86e20812a16c0254ce0f65963f6bdea125ba38663703f7913)
(pk 8 33 0x3bc679fc621ed8abb514337f51676afb07bfa6f16ed5f46b76423bd0c96fb1ad14a76ac4d2510496698880ed78dcfab11ae858fbc5d51391d61792d37472e5b70d6ef4391945bca3ae1abdcce4175b5eb707ba2fa6ff50e4372aa3566b7212a1622dadc0fd6e162c8b73729622260a8d84dd7bde3721f62a84dea28d5888221fd12746e4b02516b23f87eafe63f22c5b0f16c65a75af7fbc467cf278abc65f2e486d6f78c591e919c6c5f4a0824fd340a6e4c1e519c48d7a27be7b5e8651788162c6af78d097bca849c6928b11b91953a195109f741f152fc846a9af2f9ad8ffeca88407d20de79ee264bafc6b15433dfee1522137897eed7f90346791ebd7703f45d3ecdcb1fa4631629af120920841ff3964d35d1ac53489359097e04f5c7c1295df3647)))
(br 201
(pk 9 27 0x1ab0fe8364b8171b06ec9486765c877ae6b96c3d9d2ab3836671204b3d112b5e02320c421ad6bddbbcbb30689de864a47048dc1f88bdc9654d712f48ade9e32e4d3b67bb38c2ef4a1fd9e8da27d2355ba2541336e74fb8b02339f4a84ca6ed2e4edd7363af2fc051be22fc27e7bded2c5887b6d65c8aa55ae22de008aadfeaccbebb82c4262e35da191992972266dd66db173c366706ca87b2edd8b1669721e816b02fd25dc37bc3e5d9779ed32ca1d36d81ad0c4365d8095691df9e155d036ef3375aa9a477fdd70abfc4550badaeb319daeff268cdef07e3724667789bf76b5cbb011b858cd9cb8a4ea9def00ff842023e78ae8925daf36cd356b3bdca762c377bcef18b5cb62cc6eb756b5cb933954dfbdec57fa6c672a9bf6294d2e86db61f4a33dffb653bded72ab3494372fadcef2ea5867304a92c72c26d5b15acc68cc377583f9dab43db1462ff95e7a6bd854840fcc735bddaebb2ed11e9af0cce3292deef7aec69fa3e11778985)
(pk 9 26 0x44589721edf563da282c689535fe243cd1744855d311d66848c4d6d72ad269ff348fbbcdb058eab5e8fd1ae3d8ecc36e222d848275ef78d66c4c2adb7d62b9427bf8512788b536cab166b4a7fab52f6294ef79ac6e43dbeb6cff51153116c3733ad705375ec1a3706345cabb61e2db6c6bd6d7bfc1db5188f928c1a372112ec56fff45b2faee4a4b09055f4a77283f4dcbb15de33351084a93719deba43354bd8267768cebae32f84ad4a976ef5dd420fc93258dc4a876e3d468c9c66725ff0cc194dab5f71662ff87de2a15b8d887ae6b09e5b885accedb6692d8a07198dc3606ecee52d812d5724d90cbb046862a8e7d3683b20fc4d02111b90d2d6e33fa19e34322defe6a8376c8106ed65c8edaedb3f8db21250cb499d9e97b0f16c96e52bb1256d832f4dac6bb55d6693b8b7ba5c0e37f218d6bcf76be6c56dd87e17cabdf4823a47221ff218f8429fb0bdcc5935aa3606f3dabb235cacbc6ab90a866f710ddb3debf5de143571bddde430cc68cabb33833865f6cbd520f194ce4f6b71b8cf5a24f152e4d8652e2d8840d6e463bc54663b47)))))
(br 167
(br 131
(br 165
(pk 8 25 0x2e09dd89e71bc81daa2ec6fac1c8ba1a752e040bf2e93ae1c0136f7c5c86aabde0c6be2d7a899bf0db0f03b25d63c63a074bb594bcaac7e6fd92b75be9b5ba1a11d15eb7496c90d898dff681d0c0353a67cb74be9a7afc839dbd50e3979b37ec96bb6da40a91c76edb4e8dc59cba6cc6a2173d44a8a875d8d6d36febb9729134e5cdb2416d34dbf97a9bed62ad126fde6feb93693275c4f5d204971901fcb99845acd54c6db6950a1c654b72f935b7edcc93d6deee05a5cd5fabd63d1f3b2041f8dc59b5dda91b6c660ad56f8e5f6e3357ac410dd54c7ff)
(br 129
(pk 7 28 0x1286e1c55db66a5e918360e80f0f36f49b62e0af077bc2c361724c72b364956d8b34f529668cc0613553a7fb1e67ee5bb5368e290cc4deac66699f147d5ac1b126699a26f4f529ff7747bc1427d7e20d70f5d885ffd649a06bde33e13aa29778aaeb6b9e9ac668eb34b75d3bc6a918be2bd76f2f11af6b645510e433bea6c429be263704caa4a0ad771)
(br 185
(pk 8 27 0x3580fd66d4124dea053a6c4cde9e42bd45038641b7f8abb627b57256e6a9657a6552dab50da5b72ee5f834069d0d3b524c59f3a64af79b60fd61af59b6de2d1acfcdb1372cdb4a6b38e1e08494b284facd37bfc4514bee84b78a6d6ea44f24c264ad201aed455bb66df29ae5c6f9e52deaff871e9ad8ceb00ca28bbe50d5b3a613c5b2ea50ceeeee9e5a8c66a4b78811f2d342ef14fcde05ef1998f6413ccc4c3cb513db249bee1c6e1f6abfe0313d76796f884931c91d6f8dc6a26ed363eaef1de970989e551554bde337a89)
(pk 8 26 0x4d2fd62214da397c7a9086f7c134bda76b276904dfd283667c2125b325c27b650b7c425d0559bc5ef71166aad43ad29157772d0c26ed3513cebdfcbe9306cad9af58d65ceb4a0df88364f1be6c472125d266f8cdc432510a2388fd65103430538b6de226179ead23cf589288a5fe8fdd00b1deb6097da4d5ea69ae9b18bb09bfed426354b5dd44c7eeb37e09f8b0f5dbcb648693087d45f187ffbed66d927a88cedcb375add8ceb2dc4c936dd4d008dad6f48dc74eedea0319b7fd93d6ee6310bcdca176fa891d86120dc386fdba8fa90f0c98e8a21ffc9717ee9eabe10f27a18984f21efa585081476ffbc4bec98deaa282b7d293a5f09e96075dc9369a0fce5b19879c7bf6e23bb214b337235334bcbb131bb5807ff5d86eef))))
(br 159
(br 123
(pk 7 21 0x4ffb2edadbc367174e074b84bddca62fd4524f6be1c795da1db7be728a50e27f432549992bb962c376ffbc62c954aee5d9b12936650dffcff5d949ebf4240835efa5153fe1ecc793350e9634169517)
(pk 9 29 0xdf06ca81d485c1bad7bc072aeec7a7f0ab38db07e9cd7f53ef8c970dff6f734794a2c7db0201ae46db7de99dac5d5f849ee19b54baa69b61e76dbeb72eb50398d9a29052a01bd58bbb0410364af66d9fdaf18fb4335fb8de8a5290d8725c4c127fc3ca8c4d35dde2978b5b6c138ecc07766b00d6e4f03f4bfecfb16b6cd687a12cd2c7dbc8417da52cc0c87f121c9ec133aefe635257d92c9348fba3d4a85f64121bf56c5b27b57b5e97b5d87a51aeeec16d90dff1acd99d02174493b0eee89ebb98cd9ff0b998d955345b22d8227bcd0ece3301a5ebb9adaefb5f816169ad0f766fc6380c4c71ff8a98c2602bb8940c1f927ef1b8357a4f18dddb87013cb8cbf09257be3725bec58486e9748d3a7b89bdef537e97b5ebbb1f916c116c4f4687be2c267fdd89e458c73cfd81c8ddb36f5d2f37eee5fbd497b71e4cd489ddf4da356e930f376d66fa756e3363f6bd233ca5dea45b045b13d1ae27fb5cf35a2c70dc0bde4effa35d3b8cdfd500fa9d31a7cace00c60d6d80c37333589c3831bb5ca12077d6e3338b1f89e91948bfd))
(br 103
(br 165
(pk 8 28 0x246190dc10e465585def5def90f26e88528cb87faada765af8d37ecc0a3251790dc0866b3095f24660efbfedc14f199ffc9ec77dd9a7fe02870cbaa093dbb52319efed73a60dcfe0e80c67cd63be3af7a5c50790dd923a727bf247fa1b2e2da46d786ed2146b6bac7438fe34f0467db2bbf19adcbe77f28ef79fb38cce87436ba88327f6d9b667def24782e52e97c7bc74bedbbb3065e97f3017b73065e62d7d0e6b72f8db64fc2d2e932cc6f908ef7a9b00fbbac5fc5b7f0384277d9f1b6c33770cc48dac48b219e48673f19ce41453824fca2510a66b1f94188f6c9fb966c046bf2fa8988c259345b2bb2fa4ca23599b5e5c246179984bb453ae5d6f8189302effbc4c8eb647bf65bef4933c4645b64b5ebba7e79d5)
(br 181
(pk 7 18 0x74ceb111d98dc0b1d5ba5c1ba2c7bcb1eae4213678ccc528b36579eb3375e6f4bb968e1d31084f57a8fa9f60a24f337f2afbd706627a4768cd449719fdbd24c62ff25558372901bfccd33db088c6e7a2d72dae798561ed2076db50d7f9a8bef34cdd72e4d41bfa99f)
(pk 9 30 0xa2470a86bf94aa5eef0ba180fae15796925c669419f8e96e544c19b8ddeb92c77a9d3470ab5ed2e333973f6f7897fc131decf034be245a04d19f891c266fc32243bcae6a19160cf95239bf0c917f681aff6c8184a33e0a69bae328c762ddd120360acc1254bed91b89377e5652eb36bdc61bbfde854d3034fd3128d598ee8b95df91c9371f88b462c111f4bde81a72825dece151bbfcf50ec466bbc5a4ef6a5d85ca5e6a2ed6972bff6c9b6a8100c57c8f04659bf0cb24b28c42a91874a2ced20dd29a7ec51792fa5c0f7603b452645798d2f21737ca8c448d379b6da52f1a1afa2d343c3da3dd0173be337cab4a6d1a67372dfcfbe500c8fef04cf618b3dfff0cc139fb8d2e7903b96fab72b50aa89e48b16dae1dc8b6d3adef854ec9b91947ccdf842ce156baefca09e90d5efe4fffdde4ba6d3a7f86edfc32d35666a0b690a8d728f5762ac14e8f68b25b6fab3c857926d3f6ee84816b)))
(br 160
(pk 0 0 0x0)
(br 96
(br 196
(br 215
(pk 7 21 0x4f1de46d1d73d70f1e988b6e509fef1bc6e6b86e246bee0dd7272f5837510378ef8bddd66f76b62e9d450032af556049577bff5e430656621172cd2b6dca77b58f52d4fab6cdb55acc0ffc5eebb48c7a178491a8681098033f9b1565dcebddea192eb254509ed5b9efd39663775fd)
(pk 9 25 0xff4f6114859c96d64552d4bd0c6fcd60633dd8a4aa5418dda500899b2d8ee50b824d7cd9e9dd8d6963629b03f42287e13a235fd45494ce6b6db592aa579bf0b8e4f564b16dc46b0937e6bffb6c96eb2ee886cc5fd2edc6dc1afeffefe3bc77dd8c7e2e864af12d4d836ce0bb952cb9091936ca220820d1c7e01bb7a3effefe13cfe7fa1ddab5d9bdb2f882af4b67ffbcfaa4557ab055397fcd97d3aeb5b8a5a80dea105748df79c52c05e3902715db5eeb097a898aa87668dcb7f568fe3143019d6a58b16aecd61b094a35c07e90e1cff672a9bf15251c9ac842ab38a842e2bb7789d5bb5431881d424b083446baf7bcd5e264e817d1bf98c5ebc4119f1fdaec1fae5510c1bf576cd51526f35d2c5b1bca376ce6b02317af76bbca2ff3bfdc00a9552a6fe033eaa97cdef761e5c9ad0e2d8ed9a6bcafbc020e7ef89556e244b3d0d882d644f7deb00a50fbeea544ed7ad79c5924abb097589805ffb66bcd7812584c1f805db6637fb))
(br 200
(pk 9 28 0x21fed484df7895e643ff842f4cc0e1202f57b93a29bf51a557fa959960f196ecb1043f7ae04c0454d658a1c370ceed664a1f82632a579f7b2855b2f890ec1a19bde6f599c4d7b21bb5c9454113a019b4335038ed486e13783db28c497b93c497337bbd5fe3ec4c377be1cd6042a7ef5cc6e860f0cbddae54d42c529e777cf607e7792fb26b0c809c566868d4d90e76183cfbb1cfb1b92bb9372170552827ecf5ea60d61ef72a9acd79db05ae5243ff9f71a7fbbc75a9fb447bcf3e7b10dffc7e9638bd42bef3512aa85c26ba0875495b65d8dcaa3b63f6fe1732c2784da22af2bfd66bb0ab5807e827ef35ee23eca9ad292f7bc42ff5d92b6c4f7d3f855745d173e858e0c3698214300cda95d81bd17a9a64b2a074bc299728cda5e121b899aeff6a155c9760232b450d2977b67fbed54bb0a9a655c1436fef310b59f6a2df9ae5db58c854b90ddf45c07772fae323)
(pk 9 31 0x3b56542405dc9a9d7e68d21ead0afa90f44d6058909236b6fef3157d8cdde18eca070db5909809231744fe8263bad3ec38262b46ec395105ed743b7f34c77639e69448e8867f5b6c9247bfa588d5274df602d644f24676c3c8d21167c292a7f59ab4152cfd8e295c91bae1dc3b49291bb6329ad541481fb099ad8fd5bef1a62e0d8b44bfe99daf1b60b95de5c9d3358475dec1550597274c77a4979fd6eeb1f755826bdb1f5a44f1fdb6ef2e4b46738bd0b6ec9617918ce3390b4cf7c90ce1c8c96729a34c43233c1aef1fcbed78b6eb7bc2ed4d22f82f6afa6f6bc0ecd19425ef56c68676b84bccd7e4bc4d6312f878342646d59a077da2096bcd7fd872ec77bb4b960aedaf13d0edb1b17fdc961be5e8badef35fd824777f67dcfd1af505ff545353ea593f517bcaa6b351d916a2995535a442609aa47b636e46a35a512d8fbfbe628c8cd3649abef5e093f8121d2ff82b10268c8daf7bda8676bc8de695424b7d43bec269ad991d3dff7b237)))
(pk 9 33 0x1992fb612519d7f90d696d8ce5d6e80887d35097b3897566ed054cc07dd45048c836ed71884e22a7fd997724595ef2527b772a12e9adaf013df92263fe5db6191964610f9d5984def64cfc2a278dcb549ec327aed2e9c4421369a6392f0c01aeacc63b548606ee35ffe52020337ace34514f6129fb54b3f73dd5b09b5e9bb6397e09fbc212d9fe323d5c97c066fdf1c5665f2cd28df1ab1c662dbde6aae8a884efc589ecd78b3ed476da8ff84ce52509cb89ed2e2462dabfee59fdb82672998dc8e3a251435f95432b6ae5c9713fd35ba50fbce2155d28a8405efbb9262556db62b6605c696e3389df0c9f716211f564712ee4e202efc5543836ef3a67177e6d9fc965d1a583c535b78b1de322ac33450366550a7ef70138a358b7d0fc4baa884a44f62c96461ac9e6a11f162432d377fffcc6f865971db5c5adb04d3daee79e2cc1ad9526b46a464b81884cb))))))
(br 170
(br 123
(pk 8 30 0xa281c45dae7b72dac38fcfd154395481bf6310d7432e01f71c60350f7a600dcd04e7e01125babd805db8b002d67afd24c88c62bba15baeb06c997f227abf8eda4c59b16c592875ec2049bbfe5f97007140c0334e3f1b8c99924daf4bc3813f602e2008fb9d3f7fb5e49bc0e12adaecf905d68bdb9cab3b4bc45f6311c926eb43a6d9bbe682b741badd73fce2c314daed0e594a808e5cd2c5021bab53269f575f9ce811b25febbb16df0dc26250ddead363032816c91cbfe1fd455fb7d7cb9e65ee9fb0b162dd1ae84f5cf6afe2629ad97fcb8d3073427aadaeee5789bc45f2e735cce6932c67aa5cc69fb08c5f2c5ab6ff4a5ba241bf30482732371ea065432cd998aa1202077ab945905a741a7f2d6e72aa1dca5379cb98c54f9038d)
(br 165
(br 120
(pk 7 31 0x37df674cd63560dd514dff375a198352bddc8053d88a1d90fa1046d956385204fe6fd68638a2d863df13c5909112f9328799218342cdb7d49265d1f07b2fb7e1c0233772d94d608dea12996b8b62fefb8936ce64dd90c4de374bf017db653d25a578fb94d61b919548c453be12bb07dc4ba0672efe1997532b749321ef301ddc37)
(br 113
(br 116
(pk 4 9 0x7bc7fb227bcc651622ab390f19d5ac1ff)
(br 204
(pk 5 14 0x28664320738a7ef70d81607296bc9efe5ead05e6ed1109)
(br 126
(pk 6 20 0xc6c219039544318dabaf41e27b055a67188d355789be9ec233f0a6beca52ad0a03e450a8797b509c50d3f718e58b165dd2581c3f0147cce2c9adfe53e64ebcc1693)
(br 104
(pk 6 18 0x64aaaa8fe6b991f6bc4455ae1733943760fb045b157ab6fe31305421c5a6676bcd88f2855522d83f26f1fb0496dfc9364b5e6cb8aec47fc6aa954d389aa4f111fdeec18624f41)
(pk 9 32 0x26feffd485dae4b0c1a71096c465699eadaf11682c7e3e0ff83c999f8d76aa658fdaf189566c1fc300376708a855ffbb0a0f846155878febb189c1e2d85de6dfdae17147fcd8dc9c5638ca720dfebdd394e3a08fd3509e225b10361299d578b88e2f562d937b3e9f817e16fe14eff410ab0b55579af4b03817d49b23aad797b74e86f726fb4ce268b622bb389eadc6f561028b7a0a6e8ceabc0e9f936c7b2364288b6e40efc46565da95e55a1aec1fbd4e27a73beee814b25094860f367ffc5b4fdbf9bf04601f1f869cdab2f60b7a092e74d9fa133b7fdf26fba35822859d0bb8aef24c95098b22930c51f9b0c1e365c527b789eacaa09c1e95e2def85cceff24dbf942e208d3f5d8589f85617a98c25ae0195339acdf3103bb4d7b7ddbfed915ad50afb2adc6ed24c59617bbe4c6a103b6455e992138b19264f97189df507e3902ece4bc4c7f36f44edd8d8c1151fddd2d0462c8e432a66bc4889ae99151cb1bdc0e37d555afb15119f98fc324bed3053ae981fe65adfe317d8975a35cfc54bb553fca50f37d9ccadfc4fe6c0a05d788cebdce9bb5c43ef64ad9b196c90b3f3f0a76f99bf8a79d09dbf263159991a61fbbbaa768e341e183c1f90f6fe990be5)))))
(pk 7 24 0x12bc722acfef9ecaf22cd569ac46e71c75e79b584fdfc2d523b557b9bef32acfb9dc695f8206fcc44a50e99c24cb54cf9771880ccb18b0a411beaa0b37ffd9222208cb1db7f4998b60864d786d8424be2caa8fe5fbaceb997bfd8d7331fc594cb7daff90dcc6235498fc2d317d9c43713f31675079aeaa191834194c676ef7c2e3cfd5ac46aabcf945dd857655d50dccc3119c395)))
(pk 9 32 0x55f6665507c62ff0b985495a7f2efe4be14810b9514ea888aa66152ab52e4865c80efeeb0ff0e142a2795bce01868d137cf84bf4390e65867e601f91360ac51ff64d6665c29e71897e1d99ab6bb798bf872e49b71152e89878efb626f0c1e6c66444f94ca5029db0cea840fe15f5f91644bf679aacebacd725119931ae853455106a8a5f819bf74ed23299dab9ec872b8fc0191156933810093a5374113a6fa64949e229fb34bf5d3e4b24ee169afb682c7ed7baca6020a962ff7f17e4cf587e265a9adce0b6698cc1abb0911152fc4c3cc8735cc9e6ce362031d7384859d4bc4bf6008b52f7d98fd2ceaa865d04c601a137b07e4d6fe4bff275a4cef96829ba5ec534118b697ab6c51980e746b2a32d0f8fcdab2e8a6225f4fdaf378b21601fb38fadbfbd338d8c73b21bff33a0fc4d6838b24c6e0d4aae73eca85fc392bacaa4d037f9ebcf61f3e46d366643d6e8b21324d1ac5b25bf77)))
(pk 9 30 0x62877db7f56c3697a464a0bd5a555ba0b8fb0f64b6daed24ea1de5caff10fd5c40cdd3794734ae46b1928f8948278db8db123b6df27ce93e41c27af8a7da20a7e5699be55a1729af81cf22697416c9769595ddbe9dc211f09eb7d3f4b97ddac5057a9eb9205ec3c643dfec6098d637df8d60dcba4c2d7c8d5ac77f9a6ad432f89edf24c5fbbf88424bfa8c86686ff2a9ac43fd4219d0c8272e2433e97b300e971bd50abea213cbb53f03b6cd920806264be4b5566f171026c6d235905b6032230513d3a5507ef57f8dc1b1210adfca4aa62bb87c365d3db29f972841070d8453fb8cc26147c9036141624db9f53d33ff658a359fdbfa8cb8ff35b8f644f0dbb416f137c3f090dd267ce927474f0bc985aa5bb2e12e21303f4477f81cfab358ca8ea6234b72db919f7db547f25e5798acdd50441691ad8c97db11d1d7da7e20a46b303dddf2ad86e4a6aef)))))
(br 115
(br 155
(br 126
(pk 8 34 0x162677d057cb0523568162cde2c4be87799b56e15b516c4e15b1b342b015144ff7fc2b4a7f92addbe214399c6c0afde04c60e15e912c312c079c02015fbd4ceb748c2b4380fd0ac9c5b10e11b5e654672fcf7fde517e2a1b3ffe9dc5f80a3815f44e7a31fdb155a0eaeee51ee781caa1b06e5fb3bfc0a771ea57092b480dca8eac6252781854cf8149dea29a0fdf436c249b495a1d6e6da2318d57fee61c9)
(br 116
(pk 8 23 0x6dc90dbc872b789be5380d0e57807879ef6d153d32c90e423afec8c31354ea3a9114d51467c0d858a156affa22895bebde02870384d2c97f9e43e934929b4cefa313b9f4aa319a635b3862db44035380528545cfb2ad879acda2a0e94ec508a31c38826791d2a0707e5f9fc2bdc8bf6d00a9cc41e1d03f27926c5a256359bcc598c06da61ad7d9f63f9b4869558af078c58783a2d33958b3ce73b589ec11895410baf3b7f63f08a55682f0efa355f8c75b18f7c0c937dc30a863f4950cf1699dca3a6cc7898ecdf5ef69f911c23be3160bfe62f0fd3eeb45ad29d4356d44d5f233e79ce55ea050affc4495ce6d7dbe5722ffa71dc59b7)
(br 129
(pk 0 0 0x0)
(br 125
(pk 6 23 0x26ca3ef2ed911772a2b41509c411b15773e9840d447dac8fe43e1a754f1097b3567be45951577b31672ef3628ad0ebb9bffdcadf0382b6b6ef5)
(pk 9 37 0xc51f38acc8b075bfbde170f60823e16bd44f76b4d1f1111d1ffa34dac942c88a277508b44280784080406595f6adbcc4e356c5b5929c3a56609aac11fe30285f7cde878640dff2ab4856fa07517b303274f5f6225f1ecb9863a1415f4f0ea3e261ff241fc580b036a8c80bc7dbfbdff61f384f7d73bec4eb1c0ff38caa2fadf1089c266a06557abde91e69f4c222813ef1ac77a95465b7d2379bdf7739f94084e23e04ee6ab48ee1ed0ec2ce185ea191897d9a06e3798eefb692cfea1cdf0ca35b326ee6d15955ef72953e8d9f6031aa0c968f8cf98c4179b0f6787b0a550ae88abbe5148f05bf9f75b277de73a56918231fd67850ab0cdb461c2b0cb39f4fb0e67ad3ef29442c73d5ad3fe6f1dc31acc068b48ee6d7bc5657ac5b23845feed2f832bda8a6f31be4e39b1f45667b3433ab18b35f2558ae4847de7d1b62cd52e73b88bd8ebb30dcbb15bed8ab41792c4465bbf099aa9e2db16471899f0822bef58a94ea298d4f6109857a5dcb350dd13093fb9e6a22cb4b3caa55928c4eb511ab6383f87e8ead325fd4cf0c79c32ac3c6be53acee02fc24e6f23db8328562d5a2d9d6a2f7fa758c91cde6a9d0107)))))
(br 167
(br 129
(pk 9 33 0x3ec59fdc39ac75631d40c7196f281c28fb1bbd59a6999f06e65802fdc39544ffee501d3c1b8efb22ac8c930b363258cfc39ffe69183acd24d4f1391d773cdb863030114d34c93075235dcf23b964fb00becd4aa99e27f9a40a4d021daf9a4c3cdf99d5b3ff49ffac0e498770e352728b2307467c2ed91e9456a9785dd60609b47d403bb9237d85c96dc6e7fb1959feb72abdf3618c4d0a1542b524db72d975a467d9fcb3024b183e6fb534d8c61732c055535a8ad3df0a0fd21590b057719f1967fef9a7ccc3e1c6efb16536e501d684f92438acc6262cc3da9e15233c4eacab53ddfdb85eafe0b2976b62676494f15e38c2f9b508fe649526c4cb3d902f276328aa7a58271d298aa0e31857911b0f5147f2ab240f3a03ea8d73405e146e5fbbc353fe1c286a16cc597a80c8e027da9b8814a7b1acc07e41abfe2763196550a4b02d3c67d5a91be5ef2fd9a02eb1b)
(br 125
(pk 8 25 0x19aa5d6e23dbba778fdbcc4e1b03b62a23eac7b448e27437db701894747bfecfbb7431de5c4b81b51a88545be872329e3dfb447360261c3ddb81b8945a1d0db24b5baf7019c409b78d38e75e89cad8b7aaf67f8ee0fce229a91a75ea97d341ea3516f52b02c7fcacd7174514f35762498ee96e5c656f796e1b71a2ce24761945a9bc28ad47656f7a1aed41eb83488c6e1089fa6956f55321c12d64392def8d26fb4133a750389c879748d0deaf71ada86e69f7e2a98bf70ac6ef535154f215949fe37e406f6efa8d3a6a78388b2b108aa76dfd9c1ba343fc6ec595b4d3fb05237d9bdf5ea973581)
(br 94
(pk 9 31 0x62b353cd575928a5affb34458092b5dbd09fd608eda494ee71968774b3fc3dfa245946c3825a6270ad1cde15bbc0989efc556b0afd409e562bc6e15b8d0d0e639b18dd7ca18821fac43fe77892b1b3ede6314dd2b59a5e9b1adde27b7f06e957625e31637def98fe4625159de253186e33e0dcad2f441bb7dd627a3f88450df484f1703a31521eb4f242c4378702b046750dcef8fc4f56d0e521761e0aaa3bc2ee246a89f6f3b1d2325e5126ffab04a836fa2756bd457f23e8c61b843f68894dbe41b8b89ca2ef2754bb56d64aa6980b44c1a329bf18eb60e9bd36dfc416948c36c113ab4ee3b15877ea87b188eda50ee9d1d351fc94d7fe86ce06e54c67a9ba2156aeca50c1f92cef18e1c876b0afa9ea8d4dd0daac3d1b9dece0c6f52a243729433bfeadf2f20ac2b293d77b16c9048531906827d50e22b940af77a34cb1be373d1592d8b609c5cb2326cf51af25455fa4db506ff21b07)
(br 113
(br 85
(pk 4 6 0x1372ed57d5084c97b3)
(br 126
(pk 8 26 0xfb1d46e7881856a9262426a58579a42f769bc2a8de8a697f9260e29338ee474356885fe4f6682aea32299f7374f01c249c0567c59a5ef43296a9fe3f94f9fd0a4fe65810b57fcaafa270746e467cb2824a8e7bc7e7724c3be2c3be93f9fe6a534ff2286a7f6a837467c5549595b15b59b2799fe563727f3cb7fd46f6029e25745ea525451df67017ffe94457776c807dad2e502bcce7bb33b8ff2b155580bf486574f111bc80b3b9e4a5da9b7bcab7d4991d338c9ffaa9d631dac601a7b7d7a89683caa79f9)
(pk 8 31 0x3fca609c902968750aff3d05bbaed53c4ec67dd524c1bfab167fcb80a0533f1be887beaa41a0bdcabb99ee89232a9dcf23554aeffe2ee7f31a2306e84533e0fcc1f7cd8240dc2d68abec1f84d92bb93af2e50b8b49362cff97d206fa5bc474268dd5ad342b34b75fe561fca837a781c9dc9098d3f162c039724daa6fd9147fcd65589cd30aeb62a33e4af785ca4f20eaeee5019e7be33f8a58566bf25dbc4cee23c46bc606d344ebb8eedf7d6087f31d13521e56f65a49307ebb0bab421ff339bf2b43609e5be15977f33ec85fe7fd693c0ad9cfefffa371e2d41c07690bc3b1505e55b4a5d36676b06ede0548a0adf23b4de6277d12144372690cee2701b94fe170911d26b7c67c26b56a8a92b94066b0a9734d6aa8bd95457f36612b04fe6719)))
(br 85
(pk 7 32 0x7d719ac95e0eab674eb6e57f83a3110d1515773c811efab5d64a475524c48b3a342d65ef0b3125507e54935dcf2df7fb354f2389cb3fa8ea861c9dd92590ee235f70a8f7819e4d5fe2b871aa06fa4b35eb3bc647bc49d4ef29a46e315b6496a22615fa8abf210e2cde07)
(br 105
(pk 8 29 0x3e94f0fed2c92a3b83771d9bfc76073eb1851b12a3b31c8c2bee3181c658ed5b2534d235691c643c78c062c8dc8e788b3e063b837465aed0ee35143f9082f1d9f7a50d5a3762df48e4d34bab2493085febb3561e2d5dc8e2c86a25d12ca677d3a9262ac93f9342187660dc1623b22bfc932969a21d6ce1d8b054efb2ed48c0aab64b18d464a7944770c954378fb84cac31d9b4926c93a8d73463eb1039a4a8371218ecf7c534def153)
(pk 9 29 0x14f9b0fe71cdbd6aa5c5946415d3daacef902c8c5f550ceaa175da83dea919ad0eff711e856c626b75a6ef117246d5cbaee356793ef943bf8c0cc9ee81c6728e4b7f4b85dd43d4d96217992e21337c17dcdf1dc3f80f8cdee52910b7f4dd05e356798d0aca2161c8d0dd0a0f0b1bef0f7de01b4cdf670b8ee2b378c867188ac3d92b4d2bc320e9bc4bdef1dda71afb04e1ccf861f4456bb9c6c77bb24f7b2634f3a69b10187b7bc2ef93a8ad540c82d230b99eca69d1df92a79340e0e93aeaf937fa8ef00e5def03be4de550982d1ca22cf8c5ef4399cf13b9ac959a753cbe5a69c71d059bcdf18a8477339e49458816a6ada74aa1581c165f2513caa6b1dcceb745b18857cbcc426f8d02ceaf31fd0e5510be6ee171b952463bc84cec3c5b7baec4156df61ec8da252f788d3a9dc3d8dc799556d1aa3ca1756a1dffa497069cbd13bd0d92df3c85d76450fff2f3117fe1fe1c4bb4d8ca2ff6728a5b3)))))))
(br 164
(br 129
(pk 7 29 0x1dda3660b04674790ac08eb577662ad43fea8a7ea32c9a3ce894d34d4993bb21fccf2309a0280b554f3a5f89fecadf784e0393d7763f6c467cacb292645aec54a69d11b34bdd7e27d8f1fb9d03814b6f5d23adebb2efd44d5e78a75a75b40126bcdef33e10abbc6e130d9c43e63)
(br 125
(pk 8 27 0x1651643d7d0dfcc453bcbe42a36e06e433a7a627551e66a7b8b2c8f31b8596eea13413bd112cafb3bcabb73eb8b14496fea10fb9583521f362dee759b3161ba7b1af0f66984e26b760dfde510dcf3550fbddb2fb7d673b43713a88b129cea6f4d810562344ef1687790bfd823bc7cda9bc5bdcdec3d9a5b9de7602bb7bc6c1deed5695945166a6f0ad6523aedef33aabe80b7f97)
(br 165
(pk 9 27 0x568946db9de58e44dad2ee56e96f665bfaaedeec506222c6acacfbff6289138c28bf521fb851ff1af7c59df8f4c34ec52b4e912facc6e420c4568d430dc4ec42106dfe0dd0d2e8b1695b592ca4b0c837efd60ef74cad76d6462595ee1b8438aa2eb071f62491c346badffbfbde67097eafd88bdda40e033e66b03a579834919089e33ed376b34d96ac5ac14bdf6ef5175950ef0e2fb7595a579083f1a05f7836ce3eecf496efb91944ced32e46efe38c30dc4bcc4a8906f16aa2aa35a43e348910c4f9aca1b038972a91acdde0dd15682433771de2caf4beed319c1e20a1bdcf78d5689def2deee758dc71077ab166719f16959fcd20b5e65674d84543fb0454aac5691061836b561462cac56069e4c3fac0a559734d984f3107d9c55109ad5ac59260b6a87c416178ddaeee51f56d52ba2dfca3fe13c1fc4257a45582e9c9d03f10aedc61226b374bbac5c8dbf93a626324c1fd8ddf9e5234eab4498903969c884df509a6584d0a4b38dd5ef0b0d783846e0aa3ed2dfdcabb0aff190210b487c338dd8d82b75da2ca5d84121436717bdee3a8c936043f89fbf8ebea05c5042ad129b690fb95bfb15de10ec92cb7eb13)
(br 111
(pk 5 14 0xb665647516962db24b7bca2372a9b4699d5a27)
(br 94
(pk 8 33 0x1290966d6bb12d88c7799610aeda6329661d48cde54dfa5e0f0685615e3f4ab35d95fb1a61bc3184aaa856da255f12b3976214308bbd2faa3af2890fab42512d651a220a6b3797c557796acb2b04c7d62e9de6e5bacbeed0cfd6857546d75a5fc2b117beb56a5e597eac12d48ebbceb0a61224b0944b0f881d070cfb7e670dcac250af8caded588b04ced5eb0dcde6b867ddd8823b18d105784b419a37fb3bcd66fcda1f2b16a1ab4cfa5fe015623306a466f159507449c51aad4b8b497ea27)
(br 169
(pk 8 28 0xe856adb4dab2f44a255269676392e636a89b85771272928b1710af4826a892becdaad8978b36180a2488aa8e2d7bcde0bdb1475459a555997ceb3a6b6937888c3f8c3afa624ef2b3343f24c3fb18dc9dd92584c2bc58ef51319d7d4788179a68697b954e1fd2966c66769378166cbe245b4bb54dafb168c82ab4ba98c24b2c31547ac74964d11c252b9d378abea6ba5abc71959ac2493a243f12770856c63704ea81464085609a20eb342604aacb96acdef51891c96022d7bd8b1b09303f1ac9a53095137b08136817646d2104f8806746e190db16e513a251d3677c68049d121907)
(pk 9 35 0xd912f9bd4aa4b05164ea168757bdfe29ad22daec2ce91c5536437ff6ade933a89583f3d274a7274fe4d34a4c4bf11299612e75ea565edd6ede313aecab74eeeb167a69a1649bc7cc6e09a3778e12340b1bb0b182f274c5fabec5914e86c16a8b2a2f10f9131e68113a37070ab3ade05511b008d8842ad118d788118e07379b4bec2371644e0175122284c020a479705959d85f6ff0ad8606d16916cf2bbb17365682b891a278c8f11bb555ad931804f431f6bc4ad27bac0b4d7d5b653a7f6b23ac5ae68ecda31b6754217d59d57ceb1ff48dcf1c2758bc5a6cb8b21962cacde0fe56631b966b59614eb166f05ef38d00fc931b955845962c3e0bc0838eb3a8b256444992e49a89d5d6051ce262c6c159651b98cc3fcd5358b4e8b4a236468393a67d84a2592382f27047eb46a6cac4d988e87fad05b142084c309a5c9d4b09a8e56bb0f854d16221318dcac245a33ebb05ef3a21b2518c761d856116c689ec13ed87a5b91ab3791c2459437a84d2fa447710c90350e6dacef)))))))
(br 160
(pk 0 0 0x0)
(br 173
(br 184
(br 151
(pk 7 25 0x62cc279ff9e9e70c1d08d686420b5908f3238a228fe46fa9fe212787fd645a359d31394c1d553ec118cb0f632ce8b2adbccadd3d44b38d5529efb771d49c74c48b2a5e18134ff7363ea7ab55853653c4913eca36e1203215f8223286df686948cfb09ebe4ed59fd8b673087f670738d3667133525)
(br 126
(pk 9 31 0x71550f7145fe9a5bfd8ca7b8db543f83b4ab4fb569110d35beae181211a9e32a181d8b2191d88aa9622f0fd1e97fce1544d1fc168e9f7ce7d3148429fe44d5e312d929ec62ffd40c7d7aaa969f62d39cc245ea6303126e7293581d4fc5ddca799d0cdfbdd1d31aee1d9123ab7212df25840f440b298d3fb0314d19f0f66b194766a846f1339f61852cdd4698eda48aee02cd8c84f6a8cf916d2e7788a6bde247afbea1d47a847f5e634e6cce863a93853668abbbbb1d0a7cd9b560757f7a916881945e1166e304f7baa674337835d463a2f56100d2ca227956716cfb8da68aff0abbbba4d1ac7f516ab354534c3f3097e557bcea9d475da4b0383f48ce29329e155d44587ffb12cedcef584289e00deea91d612702911a623a4a7956896887f7166c8bf227a1208d440ec29d05a3813e56393daa6b1fbcc0232f150ef710b651440b59863f9d309116e313888457eff6c5ac818054708862745b5962d93ef03b50550ae731b0be5dd24d8ad51118c3f9974f4e81359ce24a7d17ab258b5b9ef614733a5)
(br 111
(pk 6 15 0x3de7338882419e7211c6f7acfa652b68e612d088d9f65d8b3abe91d77c224c4be5cb56cced9f51111301d7e59b5)
(pk 9 25 0x1e6eb2779dcb62aee15403eb2e429a885777aad9a51c6b6e85a5c994fb0a4343d8b137ef33ad2846388db3e3284d6e215dd5b23eca2ad12fd8b870115ac52179a5ceb2b5e86ccef37a9fcad5538c08dabbea963b9627f42128afa753525b67ac2093a067d1044f1d0c876c6141ad3efeac698827f1b13d612ca2831d2acb478c748832649689842274d88d14750764535cdbd445f56c344613abd4a0bea54169af313c650a0f89acfa6ad52774c3de32f5b17882e630b1133b089c623020b5452ed57a814e8211900d11119f8eb09ad29f4eb9d0bc673ae5edc47484325e8298e880c8ef8841be2c7e19ed12dd409dae20122357245a2c8656ea780eee11d64372d575a5d8b12f4d3a8416316aeeb736a1f0827815f97c71b25852e6af75eb35a74035dd7897da84271033d6d4be17869a156f8592c5897fe3352fc9c50789e633588222945160475d65e620d87082da4e85e96ccb07848f56c1ea227bd51409917f42f19f17c820108c02034d5013f993dd00ba8f5f40145d119f0fedac63aa51b4049cb71aeaab5856eafc6387122cc0c3a893d0265a32ce99290d11023da799c75eb3084615b3e3a9945981ddd6ef3c3))))
(br 200
(br 88
(pk 9 37 0x2cca86e0a092b547442cd090293ab5daf54b9bf023509a07ac3510f88b8141c0130d9929561bd4df81dfe77a1dee7567acd108ca4340e557689d879ac6bad7990c5cb3bb7a9bf02ff7b807ac6e274b24e856cc2890b261167c65c1286f7cda9c3c4d5fa685029b7f8cfbd40ef7439de5fb89da02f2a27195f6ad1276c6bfc647985c4f19f5dc481dea7dfbdfe522756a5c5381f90aa1d3ab90146e7a7697e4d7bbac55f29b2e50e973bcecad16849540aa40e6d6c7e92e6a358d03bd4b9758669e29c4c77967f51a2fbe55bc2f525e74975fa3a0702f5808fbde6531aa7a5c235dbac7604263638c487f7c8edda55acd84543db315e533b73542d94b8130d3c2a97f728884764a976831d04888d8251aff197a842fb87064151aef0480898128d033a59af8366a7560e7aae450e10da9e13eb633dcdaf366a6c87172fcb91104d48b2814bbac0dc3d99674f0558cc3881b0f2ffe050183fde161b882674a795a04c69d37e2c8c465bcdef15098dc527bfdc2ac60221258de7)
(br 52
(pk 7 26 0x5f8f186fad553ab5e9bec6a8b2a9e9ffbe5f46e75fb837e72c4538b8bb0a71fbe827b89dc6ccb3438dbd41fc3658b41252aa1e5c962e41575a6c4e07112fdeefb67449bff3dc6c1b7d8a94d5b7980f3966e2f7bd71fa4643139c5f404640a05191317eef)
(br 120
(pk 4 8 0x17222eb093bc0bef38aec37)
(br 58
(br 96
(pk 8 22 0xb3e2438c9d7fef765fc22abc1605faa6c438eaa90fd150bd9bde3763f1094bde9b1d64f658e1fe60dcc4c6ea5824ef197a819131bcf604a1dd66b569286c8b0c9626e44e9eac16d93538ecc1221b07955ea09192c4962a09f5c47a555179bd5f4965341b75e13cca366177fa34623bc64364b53852a2550c9dfa6fc969b7b9c4aa190bbfe4605893e1928c606fcf7e29b7a9cf71a06fe2f4aa6fe88552c86a4bb29a177f87f788f71ffbc1751ad2b48e93cb28b48dd535b0fd2b7e4864b319d811662c46ef31893d98548066c961948c6e5ee17e7)
(pk 9 42 0x37718dc9835f23bb30b94bde557f8caad7da85b206ed5a7f5837faf52198e3a918057e02cf95f19d437ca1d8fd453188a3ab3120dfdcf7a3bceed0d8b3c7f1a71a3ba706ebe07f4e817d84bde631b8caa146b9c9dfa30f619d297fa463294cbec7ea1eb11a02377d7a9b17897fac19e71ce3763341d97aed04bdd5db55ef1bbeb9c452997c25eaeb6827ab508d531b633a31d9822962d4637a5f508ca60d2cbb4330c1b97ea222baddaa148d1bef60f02fdb16a9d7386ddae9f9eddda78a8248e6e8630c7d7cf65391c6e22b9d0ef735ba7774051d2fc23846e51a32c36f56caaf037a7a583731c6aeb29e7f5095929c6ac60dfd31456ae594df33af54694f0a8dc487f859e7b637a92db23706f423fe471a7dfcbb4090ef780864a727b7994f212392c1bb06a34a5da173721b0b051124a559d16542fad90ab0aefadfe4e8173bdcc64b1b864a6844a7afca54494d455de46b894f9b))
(pk 8 25 0x35bec7f25ffe75dd2f56c63f97a8ddf42c6ec53c6e13c2ec4360f2c54e0487e72ed7efb0c7dfbc04a8bf73dfb87b0d0ef7cb966364b88885de3e850163f438caa413d8dd48d777b83a27e7b610fffe53ace34009bfc7e32cadf3a5f9eca4a74b11ad36c1ee2738ff0a6d43c6949725fbac1d21cb91c1bdd92eef7b94d21c5c00957eb8df62584d35dca71dbde2ca61e25108154f8b54d63b2a81611138c343847dc39ec065e881de6bbb0bde540186f3259c401ffa78aa54a761116341b0a7c6a9027fd10ae10a98e075dca68a780fcbebde4bc35f972045117aff155dc944f2c5dd25a347bee47e707ff7929de1890aee32886c69b99b1fe3fe6c0b0bcca7c7e2c5ee874b82ac3884ab052c4c61b4325014692c8fce2a9185d76eb19)))))
(pk 9 35 0x5fc695476d2b7751a6ab40b4b142dd2055ac3c1d0ec9c4d29f9a29de8a791876c71a35b4d9addac99c7dafdeec3d1d057ab159a6b31b4fc8d57c6e4e949b4c68dc278b4a8ac5057131625cfe534f7785577bdcce363ac4a10aa76929614bb24be22eddee77d10ab6e7786e8e2386c17a9e5f7b9dead210b48e5fb48078cf55a0bcadb708d5398eefef3bdee44595f6021922c27c6949b41be96488544495a229b3d057b86df2635b9b442c53bc1c56815dc8e9198cfb2128e936b0f2906e7f095bf58d508d688260d162eb21235d7a4bf358638d7d8113a6bd344f3521da2c5bd6b691ab77119c2df8fcc437ed844162c4e0e9486d77224eec4d66b422d62d06c9e162f40eef1e94432ab5de248b04e1758e9b6b6207690155fa798b48e778ec322ad161e8e8861c3cc6e316d58d7d8133a6fdeb75988544ef4a4385078149fec13846ff560e93d85aa0f691fc9eca70f21d2c22876a81d84a78b64a5c2df74d8c3c6f5a7b8d86475710be22427d5a50da393a079c7514e4ed17d929b5e2f7a1c7f3356687016172cf44fce2eed6dc6e71cd9c592b9)))
(br 126
(pk 8 27 0xab6989a6027d0100f99a6aa01f914c31d869816b29cb28047f2c598d8467de6278fe046a408f9e60e3addc8696094737c6e0b3ff6020ff41eab3563740e6f7aa53ccd52a442dd203103631fcd43ed224ab0e012ad682a62ad3cc12da97efa19ac5acd3e80c0812a4c7ca012209190c43143474be979b58b8fdaaf1318fbdc120711c900e2c7d431f7ba59be12370031f75bb95a3fc385ba4190164a3f385683779988907b5515a31f98dc09e644f3a2ef90354a1ab66992b38f91fc45e7f5bf9b4a73556c060121a5f0387d84ab769aa95dc95a50ec92707c8fef9b606845811fcd329696a9b59c63aee87ff15445259d425b3b56c99a4d04b8bd453c3e9647369a88aee0fce38b00c6cfb07df40a3a6f2706d12f5033599cb2bf)
(pk 8 32 0x19f416b5d74f0630c01f3896c5d6d21f55157d445bf90e620abb6fe523bc25556c5a4721aac879a1e8956c9c86ded8bd4adeb1125899f59cc23735251a4944b9ce2d9258dff5eb5dc32540187be722c79989686e2cfb05dc8cf8cb569e6aabb1acb2ab583f60643786bbbb86255176fead8d6ad7d86dbfaed773b2b59c09a7fdff969251cff254081b80ce9a6f919436717a9a9a47c8178bacdbbe9788a1d9c551931ffd6febb92ff977188627fbd1dab62d34c95e546444756a13ec9ce96eb0dfdc03611e6523e6d15677eb7f1fd775d99cd494e775b62533503889289c6faa0cef569a3b2f6ed139b4597ca9e2a75f3b48de741bbc4366a63032383f24c3e716febb84d92b90351bf9bb54c861f9b1afc88bd402c38b7bb7f5dd7e5dccefa19e5)))))))
(br 125
(pk 0 0 0x0)
(br 97
(br 169
(pk 8 35 0x2b97b65abc361b9a81f5582d22d6d8f75d364691ad3fa9704899ab2335dd472c0b5c26b719a5e6981cf56530fa9dcd50b11bb0a5d36333d6c84c8df781b895d7a9ef5161eb36ca74b56bb47237eb040ca22db8dcef781d6f37004869b475131a057ab3251085c26b723aef7c1bb5c26b719accf40ebb01beffbf54575620cc37475f74405e4a24d97cd53ab70294cea9fbd5844936d6973b83a01bb93bbe33237ba19bc9ea0226f10eef5cf0d8b047c2376b82b3436e31e8ace43502c226c59f4cfdc2b871c674d2366b5d0c14168eb9c5b03926871b9e5cadf7bcea9d62d3f0dbdfac096a8b2b33cb94bf454f60b8de2eb4fdbeb75c8d5511588ac37252f9dcb715ddcfb6697469650ee8e61f562ca4330333b7deeef63)
(br 129
(pk 5 17 0x2b7ab9def694395adcef0194a1c9be76fbde71133545c99eb21cecdead4dc37)
(br 181
(pk 6 28 0x3418e97cf54566e30f99899f7ab71d612b4300d11e6cb30aebe726d56c6098939e5cd48617b7266ec96714e837c5a35ca61ff4e73b7a9e55a67)
(br 103
(br 151
(pk 6 26 0x1b3ccda32aee420a59ff94fee82be1b34590dcd9b7029c8597a677107541eeaa9e5f214989cd62d2b34d2e788763b80dbee54bdb62cfa57b962d294319ebfea89b16f7)
(br 157
(pk 7 32 0x87856675ea8b6070d8370bfb94f646b7da3a5d8b09932045d750bd95b55260b7fc9a62d6c168dfcc5588dcca196dcce5bef8df17fa3b2b7a4279b16f323a99beb7c7b660775b54a64c8962c7c335ba9728a78519b552eeb23b16369746fef3548efb3a0ad5b2ce5daabb8172becbb86e6d6972a75ab321d9484a1bed2f36b577f6d9e837215bb164a478d)
(pk 9 37 0x59052bd91b9aa8d98e5233c89c0aea4dc731d025f24d2e69a9935619b02899b4bab7199e9b63bf5937056db043b9b7663ee9acdeb16c2ec13c8dcdb8e949ffef1b73713857b09f4ccf2524a6b3a1dd7617297fbdfbf966041ddef158eca434ff5b6d75bb0cd86d7a1ba5c669792a6e65cbaa29ff41cf78d801656e5a4cab3a828dcfb3a1a7ec942e99718dd3bb2128dda9b34f02058f9f65cf2131d49bfd3cbbb36e52e9b56e333d6b0776fe0575729e6ccfbfa529d670acf4b7130b9299dcaff2dc6e7935bde9912c587bf540ec584cf467f477ea1cb64f2c17d2e9268e9c68e82bdea7acd3336eb62cf4da5ff7147ebfdeac57bd32b30da5c2b9bb169d4da38050dfea88107ccfb60ddb487d607251d9e48e13be06c1dc52c2bd95691fd76ec9f675e60f6ff0319f16529904f793a8acc8b4d81109f76c3be903849b5771fe7dfd05e9786e767fedb09e807d4bbc334829dcfa367d1201033680b29bd5e6373d69ef71ab3effca4a7818144908772e563d74cc9b6091ba521db91d8b8d)))
(pk 3 5 0x134eeaacc4e97)))))
(br 103
(br 129
(br 131
(pk 8 24 0x8fea1b3c9a8eadb9d3d7680d3636393c68af7857b21f1d69edf0bb0f093c8136db47f958cd4f097bcda27d51a9fe04ee6ddb8212b43b49acebce0db6c5d944cc639e73dea16ebb6d858a310fc39b5ef19f76316ba887dac562d84dd8e197abde76af6487b0b161c39db090f8ea193d48c3ec52b2e8b66d0301472e5aec66327be6cf463a9e499d56edb2711c06d90c8f48e2b291f26f7c42a78b61ced9d56fce6d9a6c5090daedef0b66ba4ee263946674c6ad234bc4c0d99eda74dbff0e51cd30cb48ee6b0f81cdab30ef764ac2ef)
(pk 9 39 0x199534c4e4a9194e211fc5ac536b6dce3b78b64df9a8546b14d4424bed95dc87a114e09990f24cba279e170134277dd8c8efc91eb0fbe1de6987b255d9486d45b626076c82c72f20c849b493351f067fc14433aebb36bede254cfd20fcdb0bd44c6b6704cac0ec52e9dc09c4d92dfd7615fe6a13a3a6fde033bee501a8a3a26123bccc19bbc4e31d4826ba72f740e094db095827c42e1f04fdeffa7867473df23b0f6670b8c75d9e43eff0a865ca1f339dc59f64ab6c29f89dbe49a9e74c5adb256c9a8546be1e291ca845459774339b37e15ebbab6499749ba21959cff56e9f9e1f3cbe4ffc971b1585de171b1de0ee77bf540d9bea2557736bbcd3324ac0e49a9e19f1b1585fe797c8ec3e1dd9c2e4ae7b33d30a7acd44a4da3b0fbbcf5f266031c4b94e997f3ffc5582c90efe21f7c851dfc63cf3da81c4e4a00ca95ea9adce877be74728ae78acc97a13021de7189189a26bcaf285d3b1cd4ba2d1ab056d945ac579e515233998efd65ea2c85c0b1c944b5960b6c579e790ba9e72699a8edc74467aa1de7915e7d9b0bfdf2e70fdb86a27d643a8bec0ee76dadd3ab37580c8edf6f))
(br 113
(br 126
(br 160
(pk 4 11 0x365ea3735a65b6521f0da6d8a9d)
(br 169
(pk 8 31 0x7d34c95b61afe80ca715fbde2db0af7434f49eca7aada5e667cda46214308a4dd3c1be3a20a6eb1dbb94416313de950df5b66700befdfd7799bddd6948c423726cf7a6c2cee6cd98752b53c15cb6a2cc6f846febab6c2f34d99db605a24a211d4ada5233e9dc0bcb3a5179b6d2372acd3a26e8cdd77679c677d51118aca536e5bea74f78da4cd71692b4a1a6d66216d8c8ea86fa24f6cdbe597)
(pk 9 27 0xff0823e0f99c3e5d4afff49b78a4e9087a772d9b7ca729ef75d707c0d44283df23fba8b6cd162d5ff1dca24203257bc75139e6d9d6182b6dffb09e80dcaa425ffc9ec49874adeaf7a4633e7bf65b61b8b6c561ee51dcec36ffc3fb2e37ab15ae3fbcd44750f99dae2d431fd4436f31dcff7ab8c5b1d2b06effc7e33f4bfd483e767294bffde6d9b676a786e93057b6a29fb8d9ec7eb3430d9f7efd50ee6ce9292d8212094e1fa1bf72ebb6cf7c340d288f6037988233e4a9919c7f432519f3589a6e37bdf5649b966f7a9ae791613be3c43776eca74589266f159057bb0f3d6c767eb09bd3a0f94f21bbef569710d2093dbb5a7de2d9f6881b05fa41a2d9262d34cd52ec2b35dcfa376caa244645baa8adb03e87f544d6774c90db737c10f46b7d53ef48c699dbe5aac561e35ab6bb94eb876371bec2ad9aca743f7b39efd24adb1082cb0c7cac5be7)))
(br 122
(pk 7 21 0x3091dfaf177567eed5159ac86431dca8acced2e721ed85a5b1d68a143b2b69718a84ccee786f50d9efcb23abd9af647d6cc357f3ce287dd91f3cb3db653098e4757d76b0b9de3be6b49875fac3da5b6d90757777454f39205270eede6d9e9b6d6d4f71589)
(br 86
(pk 8 23 0x1927ddf60f8956922da6fb5dbcc15fc70c10725bf84cd4bf29f5c6771bff7fcde4318b0e5c2f3649cdb33d14339ddf2759fed58fda4db0b71d12c5b221156650b944fe4346206f92a56e5b145d85b1457e9f5477c08a5516d95f5cb3a854bb7ffd95e78dc75335d5376967a74560fef831185768e7e9f46fb67d61d88370bc6a8b1d71f9ab4560cc869b38c1e5fd18a87f454d792f23d4c9bd4513b7c6c517a750e40c4eff1215933bed2211537dd464cdcca01e1e0f96849bf77126370affcdfe57c857e6d7e7)
(br 116
(pk 0 0 0x0)
(br 95
(pk 5 12 0x396166f0db7cf66cd50937f3873b649be4fb1d61)
(pk 9 33 0xeaa263f6994e9b8c47d7748d5b109166f14b5b652569150a88b44f7eb9efc3e19459c5b005529722e19bdb2fb64b5f045b5dda4f12b9e3eef9d794510302efb143e6af3891ac64effb9aff8033fdae87ef45ef3de7bcca01b4cacbcd85fe208f9b1d973b14ac08b2b48c7d87c319f56df2cf250f6f36b8a251750af5d0db2ab164fb95109efa4fbca67ff9bcd2c1256bf393f1b35969be67309bf8a4ad2d7507884570c66fb86ca90d4ed992f21eeea6b4fd375dd0986f4c722d94cdedfe1b6c8752a15ef629e4ee0830c365db209a95b5cc2a494fa3b814ad8ba46b36cae89fec5324af1f9ef041fb0c7a8b24d1d35251ff7c87824fcd66996cdb79991aeeae5192ff72e933b558a316b8efe824413b8762679e5d9efb62818750b452677c507a5c3ed2213e9dc8b86c961e4a9bbbaff5da8a1b6bb9f0412f201963b3c2b69bde254f7a9a9e584a8e7510586fb0d92e25bc5205eea86a2b0ab6671bf7cf2436ff3814849454fa9b39db0cf35b168b7c494b04de3b3c80dce7df796c0af06ffcfbb64bf3b16647643679adaf827dc21cf42d2c199c90ae8a7f96c43cf5d82d84977c756f30f2a4cd12d9d))))))
(br 157
(pk 8 34 0x3de7bc039b86695ff8dc5b0da37545f8721c24131d4b965f73fdd615fb85c1c7deaacc94d654f7e50b71beaa6c367a6f0906d1291b0f669564baa594f50c1d72ac71db143e756d9ad666710c6bdc9bc39377593ef83edfd721b7c471ba6e7a1b37b9536d77b89809c319a748eb71f1ac6e19031cca060736ba92fee31152ee524c45fb833be43d6c03dfdb26cc6e17fa74e9fbc43c3aa6ffe6065ef851a9d3591ce99eb6c6c1b43a79eeff2104c3eadb7f60bcd236d80c3710bff5c29f84159a371be3719bd1086c32869735f548edb170c756cea9795837d20caf71344503b55b29d469178549ee37c0cd72b61eadbead233dea45b114b2b4b956e267bf9867bf9ef4700c842e61ff4b8999)
(br 105
(pk 9 32 0x473a9eb0aec776b9ee3686354d9c7e55b341d6148c6e190d81061d5b51159f35899b0a4626d35c601d980605832143764bc61a1cea1b6d0cf965d209db4ec990db67c6770b315fc654878b0550e6ae7a641ba6eba66390f85da8954dc6e498659a1f0dd9b258b471ef995207cb2cc8a9d371866a384753b92619af8670c21150da9e8767ee56056880d8a0dc57a1c3e5256df2fa3ad964967ee0a0e3df326a49b25fe796fb94ea1b9d1a6d98a4779972db8661bb6d445b03adc874f03d8cf1926c9e37bc16f36b2fb6c41ee3a21eee18668b2dcee0ce78063748dfe432b23a87a48743db1fc0999bde91b4d03b8dbe0a3bbfc9321edcc721addaa2b355b47f9b8da198b6b76789b8c7f475ecc977c582e864dc9b958c762d9fc60dc1dcadb1db481bc38729ef23f9d6cc1495987ddbde498f66ecf43cc82d85926175511fc76d2c12fb163653d0c459598b82f7b24773a0ad3b32df33d87c36c5a38873766a756e1906fae52134fdcaf79501f4d3bde290b3266b30d9327715b3c33f3721e9a47526c1152ffbfd0da560df340e194e87db6e516c3652ce6f)
(br 169
(pk 9 33 0xc5ae48e8ab648c4ebbd235dd8fc651ec7f35eec1edb43267253b83df1330c8192ffc1a14eda3f92a461b3d67976621940c2f878c2c3dde0e0cdea756ec9791e74431f5df3d53b8b1c6c96b9e5be9196501bd68c687703b2f368579c615e7786d879d37a7998be4b7bb87b4634a3761dc64942e49b24ac070ade8778d61508c71e8182b7a66a79e7bec58dcad94bba6d27456978d37a14d8d25d26a291b6e3dbb867230eeb71bb26886dca32b1674c1bdd837dffb0da662da5dca070db253a9b1cfbc0432f2b0752e193bb7f104d6f92d58c4f23d4ee1b98792e57458b35a52352e13030b9492e198ddcbef15664c69e7dca376df007ef6faec37599e5d32e2325f6234d94826e9b95bea2ef3eadeba44bf9cb335ba740fe279250bcbc59f474d65be93ba130dc0f5fcf174c18e1e9d0b92b48acd6755586636198582792e346866c9798c4e9a5e1bfa8261bef87a31ddd05abf8dc269b4eb7ca42edfcab0dacd92931df8b0c817ee6905fbd2f9e8e4e84c7249b241bdf72a3ab72cb0e51158a75366b87b779b494330cf5289b50c45e1ef936e458bde1b074c491bbc6d4bf5f551d4fc77a8b5c375942e5209afb8ddf43967ee397ee0635e8bcfd)
(pk 8 26 0x7d90ee9a3db8a61c72a2f7130eed64cbd14f99b34eb161bdd9abc609a2dea6b8ee1f719a61bbdc3d94a1bbc29d57b9a620a8a358b0dcd645b8d0ffe1dd236ba5eff355ef4f22d650b81eeae9ada69be584d52901c8453f53a8f57c131f21a8b063af8b31634131b8efe31b5ac368da3a5ed888b594d8fbbecac32a186e3135842e986d0e8d7190e8ef7cf21899754b97cc76aa9e6b265e87256ff2900627bfa6deac586e5951a9df78f7993e4d31983399778f73c7beaf743130dd8b3f9febb296151141f2f2cb9e310c73bbedef46b3813997be9))))))
(pk 6 26 0x3e363113cab239adbf8647f729ea9ff5321589893d427be67bc8eca2c303656fb469e5be6f6703857ee4a6a6f95))))))))))),
(br 100
(br 122
(br 133
(pk 7 29 0x16571f12f360fc86cdb93598b5b64b6902c9c731efcf1cf9bb3e8cf1a1b13bc888c22a4f928b4275e6313b79f20e1bc4eaf0e24dc737cb8c9c302d702bb1c3b3c342a56f7859c33e7e81f5e22d28eb0da33e63c12a3f5)
(br 131
(br 159
(pk 8 29 0x3d17c0697caff7686e63dd7a7e33a9c1fe5b9f27e5b71c72490b1de7a49b31c69b39f6716cbed34505cc729facd17e91ad2c57094702d593bf5daee564a745e86e56db3da86b36272590d71d66f22fa7c7a9b07cb6afe64f95fe4929d9a6a95ed044d124e517d1808c53a31d85b6745ebb0b7ae5392434e43c1fb4e22b35a083ae6268e487e39e7d42fd0936d546d78f1422fd19bf1cb9cef6b9579e63ca66ade1df1fda326178687078a6e66f72c92be72d1fa4ce6d96c16e38e651a9946ac8e6ab77e0afe70cf9cd9a9fbd14cb6e389dcfebc73d707)
(pk 9 31 0xd21f3c95c59bbc4116ddd78bedca5f1a6cd5c12d7c95a4dec4533e5c5b6a0e45e7235b6cb437b6af572ddab3299ebc4ef2f649b8e394708aaf2e87a0f434601c468da4c677a7fce378912ee7e3b4a1b5e490dfdab4b9cabdaf07a366bd42c69e737a359a77aecf249271a6b96ae0b7bd9e49c34c98de479f8d1cbde49b62f3692561a5d356b99cef28de91e6a2583bba7fa4d869cfbd13911ae9a51f2c57729e84ba337f937f8731ae7e6c77ee545ef7b5cd28c6c77cfcc545e51d092dcb22fd25d72bceee113bc6a7a6b2220e1b2e927469f8f8a179bbd2e038fdd84967738eadea6c59cbb993574728aabcdfc1c67d34673f99821079c92d73389fef1ac67738f525cfbbc492b03e7963a50b02c8e6a0f57e8daee5b4a9b0d252489d3f865d8f68c0e3de338e84be5da8c0ed05df89ad2564579e21a9a501e3c4faf0960e496baecef252dd468d9ab966718a3e6724cda1a7ecf1c856e7f33eccedb092fa1a2f73e69f67d959acb383e966340d5dc728bc922be7a1bd2345f6a475d98bcb991e29c45ef2db2e8d8a64e22d9f2b84fdc924941f674fd86b9947dae3accec871ce0f2e9f))
(br 123
(br 159
(pk 8 34 0x16af4758245a2f6a0959e592d8ad713d0e3b6c5ea6335ee602fd57c4e153997dcb7898c7784c2a38304b79e6f2fa1f1bc570b7fb5c8696871936f5f3690ca8979e83e72cce7038680b7ad451f2cd4df1e691cc71c4aec2ce74f89f896f61a6b9316200d329431e3b23c2465fa5ded871da6e7479bd4793255d8effcbb07bd3770ab4c189f62bd5e4d961bbc2abb0158e2c50653aee8bdca8d43bef3e2f8075f3739ce77abb6919f28e6e61126a8307)
(pk 9 31 0x2847a2bce25e26347bb492379372ec176946bb8f7aa7eef61a30aba99cb27c77bd6af67bd4c6ba613904a7e8bd36397198cf507664b9d87a97475cecf76a3f5fc705401a77f1c0b498567e158e98da5a6857968bd068d3789c0bc224f58fd8816d6ed6978a7e49b624d946ef2a8bd0628c2c7ce3e137ee5478aea62586985e984ec129f7ad14a311a579c3efa53419251e0e73b8e7789d0d1e9631ab5e4c2569530d1acd3f7aaf8943e576a0ac680f1f371abc4925857653251da6e07378563cc984bbc9f1b13e6f2584beb9f41a2f0fb8e86c156b579cebe872ce6e71da50edb4345ed737a8d2405cdc035df816f40e8f37ee35db530bc84fb9f2605d99aab813261b2e785bd4486d85da27b04576943150db0b05071ad70542c0ec1e73d492be3cf26bb7904b3d2824548d9f8f8e55773b264925872379f0cf698b5a49325beb0de383e12e34daee56492162790ca9a8f41e8c4945ebb3b3fc1bbb34cf2864abb82f0f98ce5a3cf7094c67d1b5147c61fed357a8f48d7d381b7694f3f04c998796e7e7e64dc6bb155dcf28d4187c97cce3a8dce0fa99e9477667ddca3e7cfa5448168d3ee8d82c34fbe7c45f5284a30bb4eef73))
(pk 8 34 0x1f5cf876b8e8c87bbf06c97ea5d2b24986d933d6b3d7bf12d4d361cf2c6be3c23bf49d684b3c10d2b0e88a1cce7a6fc3e7564b4d94c9c22270d92613a461a16f03a6fdf6535f396c25f3d3b68c43c8a2f9ea4c44369b5a7978f05bbc3095ebca19739a6c539bc9a4bf3e5f1d94617b62d767a7fce14ce41f4b43b948f6f6bbd494f416b36ac34a305838258cdb691151d168edce2745e790251fbc6aae29cf4ae2b09739751a8709f58e2db3cae9febdf6bba0c3e43d361b24bccd5de4a2b839effa3bc97ea3bd7c8f971de02c650f3e2221e14db996786951abb586a3a0b59a340ef7805f34615573197dea22e79b8bb7fb99e593169c7743f3c7))))
(br 162
(br 135
(pk 1 0 0x15)
(br 173
(pk 0 0 0x0)
(br 127
(pk 9 28 0xd72b9ef535dc53861bf1f6b07462e9c4ef77a925e63b05b3dcf86b7d95e5199b0dfeada464f6bb0747d69c51dd948cb3c8b17f803b3eaee7c2ca1bb8724b66b48a6ee7948d17f7239ef35b66fcce69e5ad38d5a1c4e9783a5767b8e651de06e94e2290799eca64ad2f7a2fa3c5016879bf3285460b331de48c4aae3734692e6732f8e7af57f24c3d89e5d37acd67af16a2f2500a933bc4c3aed2268c19ecbee6a1a337acdd3a580aa44f692e9bd66ac807dc6daeeef9e29023bb62c390ef239a184a39b287a16aeda07c960ebfdbf628ec73871e2cf5cd345e0dd783cb2beac6247b353d8232bb141d74eef0c131fed9c1e279de4b06e95ca702db4c1a5d56eef4687e7c438fa57f38b39bf328d760ad20ebcca7e381481a343ff83a05e78dc9e4a36b6945e93f2292bbde01a86491db9f7bb3cce0bad)
(pk 9 38 0x10cb339ffdcfaece6f9a323f3c4ec556b09fe92f51f2132e736094c3e2a51d69a6313ef34725f28dbcbb14f3e5d86ebfc03536794324e104f4e0e9657989bf337e79661c88695e7de610421af3074ab9b6f3cc3f48733eef8e2ef472bc46e7a7f820d9466b7f83a4a0779a5f0a7ff251f39ce3e25cbb92f9f5225a1e4ba48ed69d82f30f9c56661e3b9dbd1ce7d1abbb0408eec3ee3b9c9cfac62d3c7b3de7ea5dc070da132f1eb3a36789de623eeef56db2a41ef0790d77253bb5428f475f4d63bdbf5ddbf86fdb2bb5ea594364ac173ab6efe7dc705376ed25a3c2155dddc8ca27871df8a0e8e7fe297fa48eff33ca398c768611a54763fbfd0e4976a18498c144ee6fb379b5f2a29e51d29cf66eb9c762a5daf38ebeb37bb3c547f8967948ab0b7f73ef9a3568a3e736ace2f721ede73a588d4afb0d76491dab873e51b34e4a36f8f39acc6fc93e637ebcf53f138a785ae226b19a54cf3794bba9ba30a873469b473375e51cfd844e0e4a23cb8a63eef3ab1263a576a0de654fd82d77995c54879bfe75d9afbcf7431362a53aee22a69df32e87479adf4a40e8e93f73a324946dfb08f5aaec0946660b))))
(br 98
(br 126
(pk 8 34 0xdb1e8cfcb5dde6afe7973bd5a4365f07c4d2b525f738eccf3229a5fd9366bd5ea2f0ed2fc9f30c99630ce3ec9aec9408fd4a68652282162ae63bf8e05fd4dcf98e93e3eb1e13bda3f3d5bc29b991f93933da0f2526be7b7f298d657322722f4a2ae68eb0b8efaed37a6e4f91f838533d72de62ae6e5038ecdef57d7693e8e91f917b829aec58a85caff6cac9b5f3c4edb7cb2ffe6226d3c8ef0d9bc455a6d2da18a6ee359d87766542ed7bbd4ac5b64d5a711f056e7c71e7eaf7569ad9ff435d0be68c7d732a8ebbda6f1e17f)
(br 127
(pk 9 38 0x15f9ddecda77aed9e9b8ed4613e21d5ca1c98e5469fb35dd0a6a7dea74f3226bd39e1943e23be2f0b76d3bd78a659e22b9695ebe2419377bd12174af431e664bd97d17f7e05f6fc816e84f9c985416cacbfbbdbd5a72f67ab11536398f1aee9c4a859a8f4cb88f976fd514ab0d9cbee97b63299ebc73e4ef4b10e649c4418d9d779e52cf99237497f1695931e4de27105ee9c88cbecd18e19560dfbd997d86d9ae78f28ba4522e223db23cef870c5a47f5150fd444136ecece7f790ccd3be3c9cf51dbeca5b6637882f38ba72ad3f4389c455c948fccf37e27fa72cc6a17db6c3135b3fe42bc31861e5e8f6659da47b76227ca53efbc2ebd7faedc51791f8907d0ea1608ec4fc70cea164d9e2229d733f8e3b2855c9fb5945864c936a623c61229559118f953cd0dbc9bff5ca5ef72956447f5e8a4d76b7cb344536faf12ec7936e24b46e67cbbda6e7936e8dc73bca61222de3eaf8bfcfee6d8ae0bf977b56a6ee38ed46326ef1e85b992cc628d74960977add72d1ef56225182d4c2bf4e7329a8a8dd1e34688c47d1a5e4fbb4c622f356a6e17cd0f7e5bcad64c9c12734dd5a7339bc738f799ceed1713b8e3be6e2e9ddbe1)
(pk 8 33 0x1a827ae5a9731f2966b56c38a748e7d38a45cdeafe220b97542e269433cbccf3cf50b505776095913c5b53089d84e17a28ba25a8c6b96d9305e17773f203bd5a909e8a2e9ddb9b419df5e9e5f2a3cf3c9ea8a29b3a06947b28069cedf8ed17943f23906dac392f11d092c1e65cc73679a0a993946de5da8c7686f92a3cdce5d35a8e641bc4ed22788a076c5bf78d086c77f213f7e66957d1cd564cfa8e6ddde3e4769b2751e102fa08f5de22956d894c76fa9b61ed32616d32867abb738b8ddad95f6e50bbd5f448a14c8fe32d4537b04bacf09778a853608fefaffd0532efc3e7313dbbb5efe380e7d8faeec572bfc2d8bbdee3becdd1d0f79cce22a84bafa2a8efb84fdecc64f82c267e5ef1ecf2b8897cde9b8aa3f)))
(br 170
(br 133
(pk 5 18 0x1299f76ac45aec35a4876581e8cd602f32b89cc64f85ce389)
(br 169
(pk 7 21 0xc370cbeee56f8ef336bddcf87c67fdbccda5395d2fe72539c81bc7d28e2bfd1d87aa3479baeca3379b5761947eb4738f047a35159a23770171cd35dc3808f8e359956394e576b9b494a5f517a49930a5d)
(br 131
(pk 9 31 0x3191dcd4556bdc50e0cfcf436d3444d07bf059425abe113ab4a23f6893f702a3ecb1efb6db463ecd63e36a8c368edbd26d8f5cdce6dffaec155b6be78e62f7a4da528f45e23e60371f479a07ed39eb8cc6d34164acf59786852431f7359639e936f2c4b17c168f3711d86845869a0add2e82b4a1b986bc98882b48117d1c398f4bd1bcda86b6097db7ce3585938a16792b5ead917caf35e1697a30a1b2daf77e209a6226576929b43db7e35e94313a48c36cb30d8700f39cbd7f1c5192a2f5dd9ed7cf8d791cd6d21653bddc716cd4dab2d7773e2c5178cacf292488aed5cd79a8ad2e15fdcf9c2c5b5d8b88f2d85b11c7d1e0fcbb357cba16c28f5460b76ebc02e75728493fe0fb683ecd3d7695c888e8f7b929b48b0b95f96e39d82d1f14672dadc75a747253382ed5da631128db4372eb2c7baf0911c97738111db4a44d11250bacb24ab80f868079f39f8f13b786a0582738bb0d16cceb2d7743a6ee7d469f)
(pk 9 29 0x6bca335816dacf12f50d98cbec12b84be3a8c0e1b6147b04c6d736a1ce3935bce3fd39c2e6d64fb92521eb4ad1bd7c2ed760929b4a5bf39e6e519d813c49dabe634dc4fcec147928edaefa2dab4d4dfe28ad6f1d9cd1ecf7d62b5d82526de5943761c77b4621ddb26cd7a533d59cb024341f111809d853399a5a35e083ff4d32573f4666cbca35173dcc4b6f4dc73b7b9f67be9a8b8a325113385c5ae6cf73e8f569b4de246ff339d5ecb39f5e1f59625cfb34471b7a89ec34dae31121ba764c299eba4367438445043db8ca4da02d40e2b04b96cd2ea8e3c86766339eb402be9be9147cefa313686daf09116699c56bb4785ffdc3589258b659577609af677b8ec564fdb405ebc8e6f6930f38b9f61c020776a6dae1ba312a5c888e2b4daf8ae976af539ecb4f85f1c4cd518ed178e224cdf36bb2cd622794a1b9bdc22b7a6e5749))))
(br 178
(br 66
(br 159
(br 185
(pk 7 23 0x2d1959b2d1d3599d6e5d66855d97f44e3bd8ca3d22b11ca886977086fda65729de6ff69e701627b46313af634caecf177659df46978042de229cb8ab9f28f3457637689dcc0f6dfb3ca73d1ce8df472bbbcd76e7c4eff73c78e7ecb8bc1b2991cdee7c9f618d23f)
(br 207
(pk 8 19 0xde863fcca6f23e90ac2330dcf21d3ee7c7079324703d9963d20f43ff783e8c57ef65ba5747bbd93e2c5464937e7c1a23858f408cd3028f61a2d8e7c6d7adfbfc6e68c4b2b15c57a3fa1b45b61b46ef004b60b4f80b1ec5b73efa8f31b0dd88d32b9316e1d08c236983741d73e183ce0fe5162392bbfca722dca5d7779dd932c9b5e6f1cf3c5fe9c4eed15dd3b26997d0bc4cb9a9b9f8d0ad0eff4337e5717)
(pk 9 28 0x1a55cce2ae7c563375e47b78de04374606ec5e8e82c8fc6f51f7b1dfee4c91effa3266b4f2868bc6aca343e7db67dab94e7fddc4ce6874ff267260e8ab9c8fcc9f7b6f23c99d795977bb7078a315b35c1e2794e5952f3798c368eb26570915fbd91fbdd331a77e15806645f7312f99071becb2f651fd2655d1788e8da0f7a75623f0dce4c2c920c726358ff81de7cff8bc6ad762379f25bfcf3778f0b6ff2dd4696c2ff25dcdbfc981deacf8dca197b1c467fa1e8bc99bb8dec235d8d59778d058119cd17b26c202539b56581f9f70791abb64ddd1c1e17ee7fa8ca716c3d21cc97c4e9793196391b936fba0143dee64c2c0ef83c8f0dc691e6ac5727f9f00933466987cdfbbae708c0dddd93bb33e4c8081d84e9976f48fd179bdee388f0d4989f22f2f8161a277d319934ca5f49cb473baba45f85da5ec28ccb32e64cfb8e7658e71a0fb4a5d1bce59677a3618a38dbb23f532ec5bccb348e73326f7596bb2491ba47c686d6e25ffa4c8f03a6d9a020aed15e1ed58a68fc8def6358cb0bf30cf3287267fc924723dbf6923f77b17)))
(br 109
(pk 9 30 0x1ffced7779761a537894ee560965c32534d17d19479a64d7743bb339658afd2eebb4329d0efae507455e2d25360b351782f3e978778d7f2dac2b9ad778d1a1c79da358a8e734acfafb04a379d2f6bf980e8ca97f31142a5aff37ebb60a8ccecd45e76855cb47596fa0a6fe3d0f3c74e9751bed166b25a5e2b72c920abb3bd5c570f8d78915a5e8bd8681c179c08ef39e34ff2b925826ff3da699c56bb0166b191ed267159259e6301270e7c6c92a38d6799d6e8ef07de62dc6b3c8d2aa8d2fce6b1126d74bde2e731bd0723edcb742b0d03a11c82d602d2c352f72f2c6b28c6be78d5b97b0572c5aae0acb7a340d7289d9f1ec37342bd19ad28a62d31b5791d8dd2f95d76435868e59eb751a27873205843e7d9fcfa45c2a8fc8d21bd33a3cbe0713b0d6bb491ff7b)
(pk 9 29 0x738590f45e860dd37887f3b62996680a2517f3e4b264574707b739c6ce76713e567db748fc4f810aef3dedee4c82c79ce8724b7ebb46984a339cef2230b8f55449c6a609c28e39f51472f124b625347618e80b474b39f27fe847e743249bcefe9cc236058504af8610ebbc5dbbf26cf0bb5c571e0bbfb3ed9edf1e864afa5f73956ef6be68249f631934f88fdcbe97ca6ad43a2f194928f055d813ef7b23f0091dcea3f72a21daf23f56946d723f0fbbc1623ff733947dc8efd3fe2a3bc3adfc77f98ef388c0b23d2f9c43c16b74df89653d19585c9bab7619935df9f1efcfb260dd37ec11946ac3e37e7737756a18ca1fa30742e118570ba7c24566fd1e47bbc8ff3c6b3262a8e923d1fe6ba323f28e3c1c7b6e2723fb428d2c1c5b4fa6c2d8917d0f439901dc9ddcb9ce193c2bbd7b9f6bb3cae17049de4fa391fbbd81746614b23d244f8b5ca530751e8bc650264fdda4af74b2f0d)))
(br 58
(br 109
(pk 9 23 0x219de3df92badd73f6599ec57437d7c8a6ef472512f6d189b13a451f2d9aba047766b8b2e8fd4d686c985dce615374ee7c29ea6bba7609adca1f47474ae0acf64e34e3518aa1d0c95f2b759366a353f28de95c77a8cf4ae8e176a299461576cd514d4086a2585f933dcaf4d28e87478a6cf77edf849fcb591a5bfcaef9f3ee18dfbe5242a8d95c454fc1472cf14edd578b2daa3734494a25a2f23928dfa35935d9579547c7ad637fcb1eb502a1a8f1578ca0aa714f9f0b61f61e8f46f2d18cfd2571799056ef6692da47b658cd532de3ccd2b46bb40bc2aec968c23a9b34abedd09649bd799ada5dd1f3ca574335f2c8685c95df8ba456eccebc8f47e2b8adea47efa8fef600b65d1a5b4a7e01ac5b976a1a6c8e265ff460ad269f92b8ad2454b2f9d7643c8fddef0d)
(br 174
(pk 5 11 0x4acb016937e995b9fe019945ee50f8533c8fcd69273e4f95cba2b6a05ef601f7)
(br 69
(pk 6 19 0xad47dab2c93b759a8d5d9daef622f488dae77b8f04e791bea77b47e13ff94b11789abbabb0947813e79f0df851e8d350147177dc25d978687a961f9b)
(br 102
(pk 5 17 0x4fc0a1d327791fbd536dfb9c49e7b76a6efc91dee43d77)
(pk 9 28 0x508fc9f2aa623fe52591dcb27eae3924d3646e812ebd424cdb731bbdefe4f98f096470f83a9eddec56907bb97fa1d936fc47bb3271a6bde27cb3cba49729ded0ecf249755c2b994789fefc4fb7e9677b8d0549fa323f4695ddecb61cbdfc7a3b519324b3da91cdfaec1211897cb46a504405934fc3d6bcf6d8b3492d21b39ee3d6e05ef69628da5ded0eee456c9fcb9655edf8488f117abd23ae88eb7bb46bd5965b9c490aa9b3e3cae55e1230a59aa7c47e37495765ec14c9b7e571bf9cd6dcbb73fdbbc26dde87828ef2257f71e8ae1cf7b6788a434f737c780b51e814b69f2530a3815eade2014eac0fc8891fbd4a30af6eacb4fa1c36d414c8a051c535ec1befc8dd326940bded1e969b11d57822a6f9ed9305b7eacf993092dfb34eff963749b8f090460977b4d88b1f8b67cc7b95740e91eecef68780755d26bb7fb271a11f46ef6e726d1c250de6ba023bc6a8e21aae354a8dc98050f1f1efbf74c28f23d1c139e66a3e8cc204447a23dedeff446bdc8d0a03f2c179bb95967d951462afa120aafe0576b72abd4ae8d7be4c49ae80516208d179bf6b46b2c8b9f9f1af47914d91ff20ff391df449b7ed)))))
(br 182
(pk 0 0 0x0)
(br 74
(br 166
(pk 8 28 0x54d6fca747472fb156fe150eb94d3e639ff932d62701f087c9de8f4651be63d1d7d92e4c77e1a14d0a28dcd9a77ab451cca8a779283bae5543a19bcf96bb2c8f97094568c885c0a8732732ae2399c542cde991628f56cffe507520f0bfcba745ead19c69d1e79f2165952f0a3f9b2dacaa7cc3993f30ca56e655cf9974315023d09fb58890dc989ecb075a40aae2bf4e1715fa479ff4603b1e971394ee54758682c2f9a56398aa3f)
(br 216
(pk 8 31 0x66d960ab737a29be63e8cde16a1df51c6f6a23828391f837f75e7932f6b74bb969bb327d5d0c9fc812ea7c37a1e8f165a1edfe8c8fc2b14f8888fc1ddd13eba99c6e86b27df235b2dea4717b2ee1265cc37b731135eb2cdedab7f53a309b73a361e77b3ccf601a4735947dfc34c86d5a6b11a3055ddfec2e9d9a277a8ce73b2d2f23f01dde5959faef30bf4647e54a3871cc4f7462a77bfc8fd84ac23811103917d18a622f45584994ff39464ffd1464466b7814d81c372f6eb0d05f2b810dacb14f4100911be8af5a301f9c0764dcc4cb59715784ce2b11f952cb8e8e7868bdc79ff6e27d0f2ebea374779ce64e640736a069a6c9acba333a1c7795fcb0d1930f96eb3a3c5697bd0748fcbae767b98f9b2fe9f273d20385b7d02f543a7c533b97cbd9729dbf)
(br 176
(pk 9 26 0xd605eb954167b9debbdcb730166805bc440e8f4c8e7b7a372ad436791c930dd1de4386eb83ce7ee6b605f7b2b6ef6941ffa3e7effb0d3bda8ccf707efe77b3bda3c8e7a77bd413343779ecbafa2d250e9ceb73bad0453446cbe5005dedbfbc1e2ef3a1abf9eacbd9ceef0b21a5e74c53ad9ac443743bd86eb7a643a9f0c7f5b074dead6147bed966bf7b1e2311fded755fc43de7a095b9927dfe6b2e9dcf93ef57f83a077ea69dd625ed0e1ba39ddeeb6451100b67f3d9ead7bdfc5de501ca6850e68e3e48ead874095417a804e6f97734639ff88f0efa6bf7b39cdf65b9436c09e4991f7a9f44584ab65e3f28fb907473eadcaf2567b95cddecb6f079dedceff72acb15beb7835883d5af07f9805f4732ea64df46ef7bf9f22bf3bd4e623b5f46ef656dd1f46be71cfb5acba377b73679bd5a4f8936b91f46050256dcea639c0969ae77a8dcc0fadda314d27cdedce5d783de80e27c09cee73f3ef7b08f46e7c69b3ea68b55a014fa1cf4569fcc82fd96e69914d27cdfebf24ca3ca3ef61f1cd1e5dbf)
(pk 7 23 0x4a0b358881de7df51d23f06681e799073327ae62b610ef1fdfff2e7b8f21858abe91f8500fcebbbfc1679679a8a9de4702fd4f817bd91e59602ef7fe6b4ca3d5b383fb91bf56cef29d8fc7cff77b27d1e77b53bda2f2c4ef65453e51cd6e9116b9f0a47a30b77943eb2c1614f8348f2dd0b0e97))))
(br 102
(pk 4 13 0x7abbbdd328e8a697cd5dcb59f73d8ca9ba64d0f)
(pk 9 30 0x32fe0f1a3bf53f32dd6a5d194924f6c98d63a3bd96cb80e8d2a46be2301c1ba1797cb2d4c1799cead2f72c9729bbcd46b9a6bb58ac88c4ee6d28d27ca30723f3ebe7bd89224893577b690228c491fae812a7ee164b97d5fdee6a9bb3078d40b4901de7b1eb59f4b91eb6e57988eba3c4793637597f194736e79abfadcc985b3d809ccac3ac81d8f0135d65e698c32968e66b51f38e720f0f5cc57f4d2547c1a6137e711857e0f058f9cf6b753db3c26eccacb1f37b678466bae81d37b372236dd37b355180e21a3890578deded9629fb817f7b0b11c5b9e0593eef68f074ae4c77b9524997ba3d3f61046c98e773478af374ce8e9e8ab08effa0b7b91fc696e80bea3d3fe59339aef7e7dd1cc738d07c788da9103e55e07b993295ddcb099f2e47f6e99ad2eea4adc9baa366ae81bacf64ba7ddec4f858b9524baee8addec8fc2cef626e995178b114d19f72aee4c91fbbddba16cc1e33d9cf9b59f1ce16be7dc279157b83c57cbf8733561569c1e22957d7f0e857f32277b11a38d35604bfbbe8c9f0d89c86047227f09ceae8e99099f3e760be5dd39d33466732654f9f77d6127e34518efbb95ca747972dd28eee6773d9645ebbb2feee41bab2cdfa8d2f1e4307451a3acb2be4edf9f))))))
(br 82
(br 133
(pk 2 1 0x19309)
(br 210
(pk 9 28 0x469abcdcecf1c87ced89d8689e3e28dcc1ff977a7ebb9936cb6e47cb986859b7ee19da40355fdcde6276d8d5b9634c983eef2556bce8a35be4efcf326c378e339f2972b3b9928d936d28d93fa2fa7e02fa35e780278fcff27ac3726cf615ddb69fa3dde07b157dbb6561b9325c5fc55f8ae53b9ff011ed153f5ddb6b1c67ca756d1804f4fc746bbcda64febdcd52e271ce640e13c780833e04e6bfa4768e1da3f1def97397c4e0eb3416c5046fa1a845e9ce8dee276684b9a6545475a5dafa12f72f8e6d44e021617660f6cb6e51a65c74780a3ab713beb497d853fe7048097ce6a288f4e63c983ed26b18955fe6d5bb9f946b77568dad2f735f99467671e7d9611e6433b9bbc8fca3b2ca70f9a36931ab51eef34f9e4c4b0228e648b074cecf6b904556d1de95e4c811aeb1d5b73b2d1d368822b23f0b3cd1e44224cf1c76fa075dea197327ee4cbe635241df934bb98ef5197d5b1628d4bfcac75dca7327ce46f9f3e2dc2afb77a97515cb469abdc0447269f)
(br 194
(pk 8 27 0x1de23ccb9a1cce2b39c5a9b93292b2c082a57e399f73e3bf0be85fc13c2af4ae2b7d49439b40be70b41647778efe7cb2e2f6b38e02cce2b35779eb9a3d74990730b4977eb853c987ca3acb0b2bbb495f5ae5a02f268b67ac71de6d2b8aac74938e56e7c1682f732f8ac572a983c72c2b77945e8f127df72648acc733523ad382c0edb7b924ceb735be405ae3e409372af8f7d99d9ead7395b933e7a731b9f99265cbb2c4bfbd98cf77f1c737c8e7d9321e494763caf2e2477b8e2b73ed35c69b98d9a0b1afb950bfe923d1f83f1e397f95c3634d8d7757f6da7eef7d17cd2ef0d8489d1c3e6657df72615ddefbcf88f84c397f30b6accc991474c9b9f679de44622b3668aca847f9f7163a2f477ccdc7fb261f7322f23956a17f23f8d)
(pk 8 27 0x1883ffc25827ffc99c4e6343ab4bae5009470462204ba9711ecc87f3463e0e4870bb2d241f2b9502dc78d058e5408d4ee8cce075f596868bdcb252bb8d86bb566922736a34c6e7119b82bcba340b9ba8ae9cf20e89c368e59662671135f70568e3c1f17f145098639a497d66f7cd26fcf8ac86ff72b8e9b8acc524b0d07ce6076d83e5746871c969d66961895f940bcd02db2e3f5f129eeae5d16ed189dc72bb9dac881daf99dae4a22afee6e3a6f1a13f9f1478a8d09772496d1ce674bd5bd64567cc63fab4d567638d596384646ecf9478a2723b8e0e8f82b47b9e6b6dcfbccc91f80b68e2f7c8128fdd5a872ea651ae558e0b73e9f))))
(br 74
(br 210
(br 166
(pk 8 25 0xd702fa51f8ed5ac9beb8e0bbd29d466d99305bbc77b7f62a8dde877d679a627616bc17b491f263bcac9499e9dcc77d6965a9c64e8d638ada533c72cb74e4a6713c56276bc0e39c78b1628cf63ab4a733f95e6c39a4c9d85dac6d71c765385dbc7a3d11f260bf5e27b34363d731da1c7a4736ab50eb74fdb62c41d5f1b52947a46b4392bcda41dfa43eb847d186c7a5a596e647fd36a5de61ed979b933b90b6d92b48de1d162ef0050ec5104622792f289daef3076c718a05f51ed76db3fa712a9c5f17f9)
(br 206
(pk 5 9 0x1f4efbb93f462d1dab48f7c91fb9d86959d3b983fca17f)
(pk 9 27 0x19dcdded6f46476d9af7a7cfd34d692ba71388fcac1d1f5dcd35b4bbb967bcc2fe48c5c30690e1df3ee77c9ae1dee4562ead87c6571c0ce5b328e2315b6c7ddc83e76476febbb3e8c17c7dae0dd77e53b9ab49f71d2ecf19fe767e646b39df3a45b48d2ee3be8d6766f27c1f1e8d6ff0a5d4bbbf56b393e1951df68cffad83fe617f5dd9eee5de23f0814375fc0e4f84c82b4d97f281a870276af9c463e8dde9facb7a932afe04ba01c26a8251a7dc71de44afeda8723f9da657fef61aea3691ec69f4ee7c9f77bf945b902c5b7988bbdb8ead158079f67a5da9d38612d8f765965f3e9f9e8e7ecba377b730d38f0171c44168ebbdb79f27cf7b3e6645c0efe7dc743b5b991e9979cbbbd93e1773d141f1b4deef60f7e5b68cf9e7cb63dcf43b9dac435d96597d3b62f5239eade239ab9f39ebcb2dcf9121c3ed62378b9f29f08e014f9afc82bf0d0bb6384fa73ef64d0e6682045f96b0bc7f73bfc4f438931f127a5de5f29b5c2f1e1afcf7b3bd9de4ffa89f19ee3ddedeac6b51942f5f55a5323f9f3073ddf9cfe93697cf91727ddeecb049ebddef327c3e2d7a9f2d42eef769c6f2d3d08cf6a399134beafe983ca3ee5cf62faea3db96e2ff93)))
(br 194
(pk 8 26 0x39cde05b3de4da24bbcd41c80a4be4f25745e9b8af1c8fccf1de8f1e01092e6f536a6e8e9973e47e671df1fcb11c948fcde993c9de7f3e5ce174b91e557c027373ed7a3cce2b9a012b7d1af478ace4dbd8a4956a1c5bb0f3af8827313cf9778ee54e778591e5b39f5cf979264ac24bbca89202ded97f48fcd74bbe8a95cf2617321d1f8ed62cb6ae7479cc8817ecdeff6caf97287df5aee7c2f1e5722fc98b4f6f0e05020b39f175cfa6eef4723d9afa2b399e53f13b9f0b8095c141c77a6e445976fce39a3f08fce68bdf243f3ec9a5c3f1e791b7370fa5d9e5702163a4c796c47809c4452edeb779ce76bc2e6424cdc15935b9dee3b9d6588e3647f67a4b2c27f96df7b)
(pk 8 24 0xdef12e816f4438105dce797fb59ab8f65bd42fe47e1afe51794de23b61a979973e6bcda6a9923f0a05a646c6f2679c1c998f00959ea4cebf344cacb1390f23be55b729e40bfd0e9f0ff6b4facb7a91fb8e8f0bf91016799951444be2a8f23f71c8efb1950e8bdcfb98b2dfe228f56c58bd59ad76dc33c8afbd9f292ae6ac72d72a82afea1b2d774310f8e61a4437bb2cf5cd9a3e1bc0c5e1e6cbe726f2e7c8392e338fc78acd35727b7d82d23728af63b5c5f3b33aee2bc31f30d771f00faf71d0ecd0d9b5f294508f95c738676afb907f0d15c4715bfd961ab00ebe3ef272be4b1cce3b368fb170664b301569e4a8446702ad60975eab2d3e0f8bf8f565a3c5adb438af7b2679fa3)))
(br 198
(pk 0 0 0x0)
(br 194
(br 58
(pk 8 30 0x1cdc70b2dded7b98e64cd960b5decd36c7fcdd91fa6e23df6ef43bbacbfb6d3749165e68b9c75710fc772b5e171ce651c47e4724950e765fd1af65f38cd7791ee7dab264967a3a570afe8a91ee3add4723f738ed2dd64fd4d569dde5759647e9939ce50692b6dac99d76d774ee3be84bd4e2571577ec9b348847a2cfcb74bbaf0ab9a474fc99d35c6ed4741b0b6ee7a4e3937196e3b26ef1331f9e8e9851e8e47f75e23bf9f39f1738ec224475733ce3ccb2657774479dbc495d86ae672792ecabba11dad98f299cd020df93f92516b48adf46fe3f7b23ccd2a23ee17f)
(br 109
(pk 8 24 0x1da3cbe85c4ddc6b8e6b116dff9e09b71de922aaded399367fc993c28ef11549ce7f34efd1ae7c92ae14c4810508f0ed94c519e17b2e4cfaae35b65494c1e67be9de5b1e74811f3f659af7fb09fe92ed58e4acf95962ac7b9f6c5ae872381784623b5fce6c6dd1eb62d767b16343ca1e7203f746c7edb6be19eedac46bfe4b62bb3c8e5f43b263bdad2443cd78f42fe44f05033219e65cb4787d17bfc562d89ed75d8ce02ff1ad7ddd354173eb2ce7c5c92d771fe54517e1c554e05b49a5251f8c9fcf7b)
(pk 9 31 0x1244747893265baba6eed6680f1c8fc6bc4f7b3bd91fc69842a27ba0a8585d859ab330adfed7f39c8f7380e177b3ca9cc98f26937b3fbf1c993ef647ef12aed26f9a77b025b1b2e4d9ee39cff53762847e2e92538b6eea349c1723f0a45e073fe3dc79926e2accf3e23ff70c31e2b6bb268bc8f5503bf48fe39295ca91facb7788ee3bc44cde2371c8785c0fa51788fee16de8bde147ad380f6e6fc23f1dce71c087c2ec2f74ddbc0ffde699f7617611bbc2fcf91fbbdcb9f6245726db2bb5c2eab158e45b09936fd1a2d94e494dd767f9de64d77328bc55376111d5ca62d04ebcc9d96cd03f1c23f3b196598d9cd795b9f19c3e49158f78e8717d1c4e0a4cbab1502738afc7010515b340e0199d22bb26e7c562d924df9bd7603ee1aecb014b9de2715b9f4dd840ff48fc2b43ee733e4dbf6db9f067307269373fdab368a8ba8e0b762eedc31539165a152dcb4b637ed637b9f8e8effa0b8e230ab9fb7d23c8aeb99a2d0bbdc9266bb533a65c5f127320bdaf1b1e152cd1e1217c9bef7bf9)))
(br 109
(pk 8 39 0x1f0da5edb237494e2792e8558fbbf3c797f20bc55e73585a8a4a711cccb0d72a2f610502a354ca38e9c62fc683807a34467c856e5a351585af33c7857d383ea305e079719af3ae1e50e651a4e6bf68f2c617cf3468e6bd1a2782bb933b5d1e2dbbbfe15aecce478711c5627056176acb2661933ae23a1a3ae76bd8694d1ec28bd822e8d965f6d1887322b6ba1fe4ec5195932764cfdb5d0eb2cbbc316cf20a97773cf98a3b99972d858a676b2ba2f478f94335cc97eec99d72ee1d451708bccf464dddfd1a631396c1d2aa5c57ff3fd1d0d0e66958562e9200b5ecb46f1c172a47e46817d1f7b)
(pk 8 23 0x39d376db8ebb8ad9b63bb93c85c86ef70c11ab4548ed9537478b99af22d9671a0171d2547846d95f082dd892e388f76879ce4dc08f9cae2c45b5ddf6ad1c4679c2e54ca8d1bcf9cea371d7717bfc238ae0664c61726e7600ec3471fe71ec5e432a27668053286ed73a7cd9709ce4faef9f11c55eee7c2f1e47eef72e318aa05def0d1fe47d79afe50b87c478e9c72ed3e47e54a3f10ad37168068cb2f9f8f25f179af218176955ae8e9250e3b0b8ac9f31ab8564e15c348bc130c121bb2d9a632ee1c1b3b0ca5ded959324e05e7c5d958b8a91f8e7e8d3ebe0acc517a3c8e6b6bab4dbce5da8dc716d2e557289d8a1715ef635aec2bcc8ade3dd90ecb5df6516dee8bd8693e2aef64979f9)))))))))))
(br 127
(br 159
(br 161
(br 162
(pk 9 28 0xd24af4cacdd5a19fe135d8374bb5d5712c74b38bc87f72937b5509dc943364de28dff6eee6b35c7d494eadb5ec507eec53178461949bbbab6ff26dc46f476bf3c6a0b26f4bec4990f434d7aaf09bb6cc9b0dd06a0bd7dcb55bb426d2d891e3a4fccdc5195dae60ca3eba24efdee7794a84f63c1bd0f63f0b0273e6b95d76672e83751d126a448d78ecd3980e121c23751d4f65dd8eff599bf1f14e2a089ee2f16a60f0a45e598fbfc04a408c2ce7f0af64d9e26f099a8e4da0fc595ba29812f9269b0db9f01b8d7743c2fc7ecc57c53163c1fa100d752c6a09573bdc7239ea842ef3e8ee13fd6385478a6067417584be2d099966c1ba9078e4ae32c6e5a0bc1e356736febb01aeeee517a858a0a661abbc96c7e20896a41fb5e9078d42cdf8975b1de1eb5b058a3107e8bdad8e09f51b10b2f9bc2a09ead307a41e372a10d8a6a2f0a5d49)
(br 178
(br 64
(pk 8 33 0x4d3fd8579564af49478e5cc8686cd7a3ea6937c61ed179abbf251de265f34d7184d1d530f6ddc6539565f4727cf4d3655e188c8dd57f1c94e164c9acd70d142fb61a537a134749f05e101ec26969ba228b29fa2f1c9e9aa6edc4d2fb79333a64fbd8e67d9890d059284cae6d27d3a37ed5af5f873990235f70d51d2ba2f1ec37edf8f64cce02fbe7df4bf7194e4f8d54c2295df6db90035cf34efe3d369d352addec04de5ba7debdcca39bbddba16c7ff75cf8b639c7726d05e0f5ba135eacc356f1797742059626ff773fc4c77b96019d276dcbbe7ccf7be16e85efadcdfb4a6c4f66fc62c35eaddd338b63566d1646dc98f84fb35569b1b7484c13c273474bef73289)
(br 94
(pk 9 33 0x218535dcd5c626d430d8e68e559e9852caf5ea0b50c2f9f26ece97dda3d6a4e9a964e5a75dbacf9d63af1de0a7aed0bc2482d4d3d4fc74cce3c21d57cf82bec16de4db8d1d7a646e92a854c4b768cd364ae7c8f9d438b1c237817cf87e284ca19e624729e6924ab4fddaabc4c1c82fc4decd23dded79ea311b719a8366f71b7c1f95797b0982f9f3352c05a6c4b5e6f2597d3a5ed1c138412f43bc4d4382531eceb11e85fdec0a4e85a6c96a106de26a391353a4b50bd02e689eddf95921a13779bfaf1af0bed1a82c79c67a4af0ae7d4c3bc9a4b4da843f77b02cbda84cd7e37e752bdbf89aff24a84127791cf4e695ec2ff4d86e8ce2f0162412333da109b7cabc12725304ebcd792bc4851dfda1ca3b6c8b25b083f4f90c017bbdbd2cd4be734fe3d3aed2980adf396bd768f0f66f4ea6d421b7a0daca47cdd0e55c77964338bc6dc79ab2653e7c949f99)
(br 46
(pk 7 27 0x55f16453091aca6362d34b7bac5ea27f0d11d133a05097a160cba13917c9a39cd82406c3576ffbb8731f30dbbcaf0b66bfa89abd8f5cd93257d77e4fb6e5ded3a0b4fc0495fae6f04e3d421413e1657ebdd6239a9b9f01aee9b0da580adecbf16bac5cf8162495f3639b9f9922fc344b05bd09a1b3d5317b5dd3e29fbb5)
(pk 9 25 0x7abf4ddac2ee80dcfa6ea2f1ac8fbbde1a8f17e2f8593e662593e532fccf61a7114597b829cf85b535c864e969247ad5ee6f0b09107eba3a6509817be0137b0d4b3261f2c8de37b52af0cc4c26578d46e79f264e4048583777c6539b0d018d58cc6fcb2ffbbcd83db9f028b57e5316472c3473025b1decbfdf16c05ea71b9869c450469ba32925e9a8459241e15eee0f0134b6f29bb4593982a8416c2afd8695793e05fa68bdefbf86fec9bedcaf72db7c9f4cbba66535ed2c8ee37abb5869def4132ff3af717b2c8482c8ff6f7b6f2993ef14fd8427c2f5f43a585b9d0a01bba27d2c3f17b774535fa113a668dd0b2a113005834e4730529eec334e83e05e969d6b85b735d94e1426299cd7f137aef5383dbf8b4abda0b0d4e8e42330ddc6b92bc7f769bd0e39afa586c539d45e538502d0aedcfaee25cd804e404f7fbb8b29b08edd07c34e2d474be9d0dbd52bcbd9a8e439bbb9ec962ccdd2dd0dfae0f61794e4a151780d4237250b0dbb943377b90156ebd0a5fb0b34375351e056a29c83de0f7722c4650987b0ca5903dffa9c0bca7766d424af390945e372924d))))
(br 166
(pk 9 35 0x4b2bbfdc6a13695791daf057ba3c61b37844db56f7a8490e04c37b5dc9beba58edfa41e3721b795fe26c5a7ae3a9c4b57016bc9bef66b107f63a41e164f6b715f7f1bfcf3e9bf94ec35eac28ebe9bc36efd66cf13d8901483f7d9c476f9a9b4e7a40911d1f6eb75ea3d16b5439869de504ef659127f4fa145bebd1d24c25dd29b0d7bbd7d3335af1de9343b986a6f9b5ea5aa692a1f7834e56f92a1f67cc34d42c2d829defae382cf56eeb65010961b42dfe4c3593380a3adb967b5e8777b29dbf33f7d375eb6d5b483c6e4ae19d4e57b1da43dbfcca314b7c9cdb5e2db7f08cb74af7fb7f3392602f7599366aae2bb7f77a6e9362411b26bf0c346c059a8ebd49b057290e77a9dcce58f3050ebf36fbda58ef12a13261183296dd59f21e60d63f098e4bf5a7783ddc8b1046a17fdb8dca41e4d0d5dedf383c11ab64ab716e2f)
(br 98
(pk 8 26 0xd8e4caefa12bc9aa9ace6b96b0b7e458cb62a1dde3be3caedb437a6bb0b7c3f1ee78d425b41f2b84f28d5f605bbcda4dab9935640b08d9a0fc39bf9e0f9de5727811f2afc395ba6c4d64c1f0b1781f9ab17e3597b7787b72a2f2a9ca4af5d05ef872b6b7caa036789e5bff43b6c6dbbefe0f86d7a3dc9dbbb464dde4d159bba2f0f776479f5ea1aefbd81ffa2cb765107976fa55a57bb726446f4de64e1c609ad0f9361a67ddb6cde3d8baae0fc33ec17340b323bc3f6b3e326bf32616990bc5ee2f15d36fa72be09ed4ed12fa9f)
(br 165
(pk 7 25 0x7aeff93774c9a1e6fe5d95e4714158ee55ddfe8f0137f4fcebdd6672f3e4de1a6f851ab259cd8a25bd6d92b5dcf80dca8e8e4be1b21a0b7377b38b0d239e225da0902f707aeaedc8ed2a9ab1db6e50173e39098f1cfd5bf)
(br 167
(pk 7 20 0xd659f61e675dd868cf1797c61bbe03ff050cf8ca459b4d6d7df6fc39e4e3cff399d3620f4af2b9fc4f1bf64e1d772fd2cc98c9f2b7e6d2fcc9c3a1aeed77fe09179ab1bfdb3262dd0ddf4af7740ddc3416ec47016db0d08c01b6561e6d2be4c25178dcaeeb39b)
(br 175
(pk 5 15 0x16ee7ce7dcc2404158a09c35b63560fd8ebb1bf5ba6d5977b45e57)
(br 210
(pk 8 26 0x2666c7c99df017720ad7877c79cfb9848eadebec0bc34040b564beef6105ae536caf51de35bd19ea6ef9162396e9bbd586bd873107b5e5f4af35e7d2c9ba1d7e4d8b752c5b49bbbfe1de96499346bdeaf532434d373011ec7848c59c67d70c57e472d58cb1f1c7354bfa7e533dd119bd1eed57f16416e7c8f37b5e6a960af54ddb4b72dc4a7f265b836dbc83dded8fc11b7cb72d8085b26e4d638dc9ae3eff1cf29dc8abce7cd5dee6f2622cda2c4aa2de3745fff8ce3d9bee98abdac6e41fb1cc9a7d29b3ec3415638ca45809afa1772a75daeedb)
(pk 8 22 0x49e4d0fbf9280defeef693c35ca01b0d6d8584d73ead80d1ee501379b560b670bf0dbbf8901c9929bec172bff0d6d96c1fe1ab62d8f8118b66ac01c35eadb2dd12ef6bba1e25854dce9cc45eef6be023f868be6a8bde8315f77b4cab9ded596d81793a25de259b46c123567d78d42404b6264247dae56461bbecee645e6fddb0f6db5c8b2b2ef64b7fddc71e77d46289ee6d42ed22c7dbfaeeee57423b66530259d374e8b6baff1ab1ea8f2fd9a96b377b2fa1ec347c5a8bdb614258fc383fca72b7f9f53805b3aed7739fe511c231677f05974720a32d2bd7781a64de993ff3951d76a65761504acab9af35664dcf91d3e21b0ce395c8e77bbdfd9931f241e95b73ab3b7)))))))))
(br 155
(pk 6 15 0x6c8e8687668157e1a50fd789a05ee014e83f632de6c0fc9d5fc340a4f3ddb40bea1f7dd7ef116add86b6d0cde665ba65e6f729c8e338f)
(br 158
(pk 8 26 0x193bb20cef0bbed36f725adf5d369d22cce33988ec96d783f3bcbbc193a728e85afcbb86091ae1b4bcd32fd3b0fbe4b023350624cef78f0ce276c6519cdba41cb5f898725a0daf1db048b61a6326e1bddb6d22fd9ecc5564c0402c9a76ec3672e3cbe2582f7c0bf500e6cc8aa6af74c84b5e77b0d2bbd4bede16527402a4d3d722f26c129daf7b85fe4d9c764b61a6337a65a5b69f163bdd2f34debbe45b48df53931eb989dc9a5e45addeabf2f68f25fd)
(br 167
(pk 8 23 0x66b98e68e0224d942893ee8bf21cbfbbf105cbfb65b97ef571d2ce396c6befb5e529273addaf47b62eeacd3a47a59a99daef571e64732fd5c3f9eb5eb30ba6cf264d7feb0d7b93604819d2eadcd4129b5f93699734315bbb2777d0d49329635ca6a428d5762e0e696ce9b7fa4892c99b50d665ff1cd733b8e030583326676bb6df6712f9bf057b85dfe5274fe859fe6bd0e2f33b6e3b9426398fb70597cab19b1ed455123d0225f1bba5731bc46ff0d7ab78727ae73207f179eb98da1dd39b73605f503f351c85932ae3d25afc5ffb98c1edbcafedf121ab3906b4ed70b3590f7743134966f47bc87b1e0b04b9dccae5fdb8241f86f0d17e6debb69869cf8e051b6e7326b5da1dea6ab4e571ebdd7e6f5f37c169d22c25c78535ad394c2e39bcfd33)
(br 179
(br 133
(pk 7 16 0x631bf0895e665224092c8527e96619b06793055f8bae9c59430bc38152fe24a72842b0d388267e9b6c5dfa3a4bf4c12040ba4b4beadd930105b321974de6a5ecf2676374aad2339d257848ca2fd85a84ce21961df55b1680a77cc4917b6a248509306aeefa43520503af)
(br 125
(pk 7 32 0x198524cbac41e2e9b91163f9345e790b866e70eac71892caa9b276579d307c16ce3560f6fb4fc94622d13ece30c38958fe60599c6be2877d05f70d72664c16149f7993f37c4fd05d8d63866cfae2dcd7525ec0bfcc93c9a74ce9b25b58176ff9a6eccf753814ecf7831e70e17bb0d7ae7a877db5ef4d66f735f263982dbe8b7a8d6873b14db8253ebb779af0249)
(pk 9 24 0x1e413af0ccdfd793c13369f9bef3778279de6f94fee05d7e13dd3e871e8ce64d5e4f9bcbe5384fb3bb556db3a6d789e70485c29c15cc7977bcd9c12de6dd716f32f73bcec6fe0605a9daff5430bce2ecc9bcc6123900d5ddda6661538e6263099fb9934f89f9d1ccec33bb95e3087785892398d0e7a45f3a2f3ccd66622fed76f78330bdd5b6da745a171de24e98f4de14c29f1bcca358258ca723eb87a3bd3f939f86583527987f539568318a48f43c890b727be35636b58f52d3630f133f4af0df2d124f9b41d02f3925487324c3d8e31fb81517f4127d9d3541b6d326fd26bbcc76a1186efaed1d72e7479837ae50bbec8b475869cc3da65cb5da9249035aed65d9347361af30fdaf20ce6c37480bd2329ad2f768f70d4af6fe2683f2fbdfe816961e9ad42de12135cdabd76140b1eb1b0a7c6bdcd3245acd3a3edf42ef20af585dd258f3868d63785bb14e9f7bb381)))
(br 107
(pk 7 23 0x3989639932d44b0a43974f217058ef5fbd19c4817ec87f7330acfce8ef4712c1be3e1abf097b9653d21eb746597df68eb0d6691d3bbe169e90f12c9a19516b73180eafe77e9c7276ef08ba0b616f38fa7262fcf4e66d4313c0b871881672eddf75c12592dd2cfba4721562c92d86e4c3f37b0a929c5d83)
(br 176
(br 125
(pk 8 28 0xa69a73d22371a1dcde4a4363d5f4753f5db0a578caed02f967dd78d4131733bdf8862732521aafe2db96d7d6d17862332ece9af13fe65f36a742890b31e1cf5e041986614a6e3bbae6d409fb666bc0bfa6a9d498e6c605fb86612434da148fee625e397b74e146d8f59937dd30ceb5e2c8595e94daeb745959a7536931845d9fb965ec1d5946645a7dee189167dd8b966b71c2ce583a33058b2f3a757dde02a3cd734c6f73bcce6d0949)
(pk 9 27 0x96dfbbd660abb4ebb5a419836611f526fd2bc47b722f5f6bc7a472535dadeeed1e8fa1d17a197dde17157e679b38925b8fce148c4be250c868aaef0b92c19ebb7bdc163c87436933f19869af7b0551a6a53e79438aa8e6bcaf13c473fa3da44a3af76bddecbe4bfa149885226b09866c9799a1bd0534c314bcd6a68247b45fae04b8ef4d641a69954504ba059273f45e8731b8c13f477cd917cb0c5c729bb10ef7ccfba5cc3980dbee72398d666f0ce3c33127da91e9de7922fe9ce0977a7c4fd74ef38f871473a91c76f34c662cdb98524166327d8a176ff5dc6f376af7f09dd28733b5c17893eb18f5ccc2ff8621c2fdc2fcd96412732fb4c9d6bcacbdcdfbba95e26a2f3983f77b2faa88ede399c72927df6853a1737bbd85029bce696040137f19bdcde1786adde6676bcd40cf9cce1249ef808c2d7697a7e4ad2f2f32ed57b5ecd0139dfe9b1989ed76fcbe0f6b761a026aa4ff298702bce2f7335e5d81e3894fc16adb7f7f9a65581f6fde73611469b5de267ce594736b6bc0b9d4397c4f8dbb52f71cc5bb668d5bc75897c62f325ad382fa18f07b47f19c74aef99))
(pk 6 22 0x5676085da5b66b1fdbe863d521b629af0ecd737b9bd869be0477f1c2ab3b7d8a05b4f5e05f0d5f))))))))
(br 109
(br 189
(br 131
(pk 8 28 0xdfc069774295e4982d7719c7c7a8bf26459578a1c987b1da1c6ad5b72a5924329de1833f18d18b29dba722d9db61ed763590f793cf07e1dbf23c494b0b1cb5135d612270500d7da2f5087776a7059ffdb0d2fadd21a3bc88ccd4df39a306217950ee9d1787b5224f98521ea92fb3dddc35afa309138895fde1ab7e434416bcabd1e759394bec661223060f75c3eb8350e223d88231efc4b47b3c5c6799b3486a1caf2f2c4615da94aed4e3834ab3e20b35f622f6b86a85af5b8ccabd283bf7aed064ac9976ae2fc78976ca9b9e9789c53c3b5dd387b2485e1866c67bf489f9982c7bc6712a82f35e364462738fbf61a47ba786126319faf8e88746be33e91ee6f38f4d27633f381)
(br 151
(pk 9 26 0x3d4db0adcbf110574e1ecd40b4935f0d1f5e934230cfbbfe4cf3bb1da0c2a6a4f261db3a1aecff8335ebfcf1e6ed0b33f9c8fd5c2bf98889ab761afa08dbf9bf0f90777638a5e7179ae4fd2f7dcf38e76521d93b0a1c624fc76bf1eab9c721ab8b41792f391f99e7964e3d066630ab8cfaee5bec575fa1d1787c45768f71d4e12de9bf7a0ac3447d305eb4e54d1efa7363da111f0f35ec7177e9afc531795ced6bc164747a9c0bc219d24118cb16a1d17aed427605aeca761125f6d78ed69c83684b74b478bad312c88be149f8482b5eb4e3b71d1e627756f17bd585701aee8bdf6c3ae1b1160b5f0604c25eada96ec222293395c4d128f351c62f12d7c728dd3e87a16a5c74789709c45272223b0535cd27ee32fc36cd2ebe8ec471d9497f6e835ba3d6a88c5f84bc9bd47aec14ae6a8bf3c27986eb817c734c86bec364a71d7e8f7d33a3)
(br 135
(pk 0 0 0x0)
(br 161
(pk 9 23 0xae6229d1d2457526bd4d00fd22335f35ef3383e520522df37f5c52f229c07df0c0a69c266fc86963a38aec3c45d753422e39775e1b7d11f5cd30096cc463b5256e52bb7bdc6c3c043609fa8f33cfcb72185c10281549f70f26334b2f8ba246639474834363c89726b70d87d87cfcd7313b40911b345de3bad826771afc056fcbf418cf3c7115c486c72c14741b2ee273c2ecafcd29c4b4558ec350da85d2fafd7776862a761e6b912df5e2fe6d4538c624925adec70fed702793b2ee49b3ddd41b94cf5eced5ba372712af4af3b0ec7d6e0553179b6e3092c9ab26772aed06ae1ff0c5b93218124a2f47a928a6acdc3c3337e83cf0ae49ea0beacfe37e18d73d7c05ef89a67af8cd6e1f1fc5b69cd8897fd7220166b965f0d9aebf3eac89d8d49b4b29768765ad717dae8ecd3133dc69a72ff0412cd33526223360add9e5d9f8b1e1a2f64ca43630d539daec2619fd60b3de452cd055b9bf029d9e582cf7bcc99135d7bd)
(pk 7 21 0x35e05530d8297e4d06eb1da7e490e3bdc9a1e79931db39c724e91ef0bcb21892f479c9eb936eb326a517b6e40ba4e2795738eb1ce28bcc620d5deb9641a97a7e3b353321c78bebf05f1245f9e61792964f9c92278897f0ebb)))))
(br 179
(br 135
(pk 0 0 0x0)
(br 161
(pk 8 26 0x62c33e9690d5dc6ac129b67aee86356f26a2842d85e4d9d869985bca4a55e4c98798789e8b2adcef5ae196ff759d36b80f963ebace9b5d77a9a86b9402fffd12de82caf16fedae03167dca43992d0b5a6094a0287fda3ab7abb5ca128e3d6aa47591d8446623adac702d42db93392ab6559ffbe629af84c34882bb49b6a34d28066a7652871f538c122c95482d56dea9dda0a259930d6acf0ca6754d2ff269203bc2fd372c49eb0aee0a991135d2dca6ac3d4ecf7103ea402bb8cd33beb1c4353e2dd8eb4ca9610e4884bb586860f6dc83f134e25d14f7695ec98a5dc9c4ce5d64e6d5be7c1119bd33da3aed3523942962f3ac44929d73b42f007ae94d7b4e498ba45d63d75cc91c9914e52db188584a7ebb6a258bc0b5082e78265dc22ef3e3383)
(pk 8 28 0x73890b30853bd1782532f10b35e15f412c6059de0b6e61b17c37ab0b4d4fc8eed7a18beeb88bec7397c7273e7852ca0bc44a171b5f0bb52a0957d67d3b3572c26debcb3c650d586957caf098d592bbd0d1d56c6fbd31f53b9f1af98867967becef0b831068bcf4ab679df5bdeface7d758ec62a298c45cb3533becfa257e07aa777bac2d24538cc29decc929551d23bb5d6f37bca58a87bb0be6307e9797b0af78f3bb53f13b088924085efee9)))
(br 174
(pk 6 22 0xeb8f6788e7bc3dcf331ee4e19bf1654cc790f49330e8bd54627a97b0d64cd36792a3f9f3dece21e7f5f3b0bd40a99020975afc25e7d7066cf764923f)
(br 194
(pk 8 30 0x536722dce472484ddecd2fdef01cf33f8e05eb6d87c7dbbf5c03aceef12e51b13d51e47016d99c4fbee3bdeebcf318b43ff563867f1c29de94f7b7e056799e3044145e4a310fb9cf2ef333ed58b0bde517ad4ceb2a97e877d491de24e70bdacf8ef223bd260233dea3c050e8bcd49219f9c2f7f26326cf73f1c8e9799cc9fd0fab60fd0e8f13d17b7ca5534f263d239daff697aac5638c57756c5ae572c16d24af194a70f9d345e69ab62d4bc8b0751d47b6cc6b1c62d2ce49017592cc90eeb697392533064c9de253bf7df79f1c74394b7c77afc7f09adf475f6539319e65d79e5380955b64ad283bb23f)
(br 161
(br 180
(pk 6 15 0x5bb8794e5533a0c67f6d719dde19911e1a7779405fb094a27bf4c0dd09ab6dbe2249ccadc3b03)
(pk 9 32 0x2af4b4197655ead9de8733a0c28dfcd92899df3bc958682c240b06a4f7e2906ba24dcb1ded506e3a3c49c3219a60a6537d548606c10484609c5265b3e226b7630f865571c53cf9a61b0e4309022561e316f9a6c1f7a9c12e3e4cc344bfb2784c5dab7050497f504ee818938e9bfc6c34d97966de1ed88932266f1c5675cd7fac33edbf19f59182cebbab65f418483fb3eb2ed66b9d1e317799339f35ae30fda9d76f7a0cdf94dac9551dca6690f269ffd1af2989a997d7682c3021769376bba5f58eb4e715ba5a71221f07f66a024de1a1e6199c444c16e58883c3ec2c36ed6153bde226be1ac989614a141847df32b71de1222cd4182aedd602bbadd23b6def6fdca43fbb3e877a02e64d4db863bcc5ca6fe1acd508a68dab4d88ae833bed0977ba4b2f6b4ee561a5f5ba4d3fc8b73bdebb2b2556db8ee50af2eb7d0c2429830e6629c676f9557719d4e064341a33a1e43199557c3d67bb10d4e869ef4719da862673efde32db7c71e94e5f1969b76955b647f4dca29d29c7873de6761110237e47aafd2760942b96bbf4c4b9a1232876d5c67a33eb99377a1cd7fa02bf))
(pk 7 28 0x1061de53b5edf69bb6d955ca474bdf6c2f53b45e52c9928562693d0ab7127fec361ab6e5994fcdfbb584d3ae020b252a8f51cce19a1bbcf7f594e83e72fc8fc2d8cb2fa2f2fd0e22779b5650a9dd60b24d6e9b37fc709b33e698e3aca6bb4c32f7caa8f48dce66f78ce95f645e4c050c0ba4768375fd))))))
(br 99
(br 167
(pk 7 26 0x2d3a592ef9ac76d6426a4c92356b32e8d70e43f3e0597ee513cd6872fa7e8bd86ce8bbaf0dffbf9d8e9fed336149b5ae3f96501b06578dca2f5de0e8d5c45e29e7cf53609830afa36092fe3b2234c8a089dd3ec4c6cd0dbcc8fdc7)
(br 117
(pk 7 26 0x69b3b055a446decda8eac743b4bbf19d4e5fa2fa3052ce7141a2f66849ad0eef790b8fa8d5a671960eb1563ba745ee38231694e12bb3c8f9df0c79f33264e6d9d841eda585c264c93b260bc328ca62d33bbf6f09f799bee3924b9f)
(br 166
(pk 7 31 0x26f16f7a8b44e0bdecf4e9c4984270cef7d637a5853b5badea1357e7a32b261ec250d5aba03a56fcfbda191cef65a121ef7f36877b4b5d3cc247f58f36ad4345ec359c4ac9bcfde14fdee1cab768274bdd322956c4346e45b297b97532c354e4db3ab517d191f825de04d2bc245f0b3bda4ba4af9916517b5e5346862783570db35c7)
(br 179
(pk 9 24 0x19312b791664d9c133a7a3fb1466f50fa5ead6d9ac15064b1db7b871f6f8b2e7dca4f9e576c99d6df0d59be72e5a8a1ecbe4766e654a2f568db6b2ac8e3b18a1de84f02fac97d43de65365593f6262a0e7e21e14a9cc5cfb5dbe5ba57fe7c9333cd9cfe4ce7edcc9e91489906ba246ff3e136cdb178b5e7a35e0c1448a6906ba5984cbb3611c9e104b72855264c16dd5b339e5768bc1606ec19076641da72eefe7a87c8dd41acc15af2eb49c48eb96f5253bc7644f138b0f43a8a99083c1225a7c97ac13b14fc229b2ea0f089633a560b0f7aa7e0fccb950ea704825ac5dc29b0b34a644d21f86ce85d7ab41ab517b08250f932f9bd3666019dd1bccc1f9d5b93be3930ba66f56356ff5d9bfb27cf8ce558a5b3e59538ce7935f721caa53e6b3d053caec3e3332c0fa9051992d82ee529bf99f37f058bc9b6fe4bb30947d0edb35b149b315d83e14f49ffbb9f3d5a2f06e94c18b322fe573ea719bdc2676bfa30a735e8ca56e9b86979adcaff5d85c9b29c9936ce64fcc4ed2f7f7b)
(pk 9 28 0x225fb5f8e22cb6d79b7dee505bc5868b48edf3bc8661779ac6aca745e3b792ed9ca4f7c18174bdc242fc250f3388e1305aea2f7292bdcb748e61fef259aeba4a23b9b0c6d257e6890f5d5916b1d1d31db36c4aa5c7335c786474390c962f33b48264a25bcdf6d8964523515bd896832930c378a2f0a17c4d7a1b291109b623395c7432560ed8ce52245df77ab15b41b95ee1eccd75c37a53a2f33a3ad24a879912c6cb3a8e99568ec44365fa2f6289a4abb4395ba4c1ab7b303db38bb6b298363d911bc578ce6f872cc9e6b9bf0592a1c48a735de09337c8d9bbab07bdea713b661183f2750f37e3329c3461a526fdea3ac169088cdc7863d471df3a71fde6d82fac45a52ff274647e1773e79bdead6fa7c35c87869bfa356c504c6e9d665fb4a7ef523f4bdca670b8f966f2430a1e47cb63cb5a6de62d13f7b)))))
(br 162
(pk 0 0 0x0)
(br 174
(pk 9 30 0x61a19308caa0bde66bb9efdfce26fd6664fccf39b9acbcab49a050901496db31a2f7bd2f12c0bbda1e1ab9ded37ad5391788bc255620b21a6715dadf64af1e712c668bf0d2fddecf39329c5fba666d691fa3c765b12c145b52026893875394b7f07fce919b5776baee190e2f33ab4879347f3e378083e29dbc2bb597b47b5d746fa2bbfe777b15de453f9814ccf78b6e7c966f0fc0a86e7c7679798236d582bf3c3524e1dedacda557d87b4388849d345e025fbb4623b577b99d1e47e920591f93ec34ba8e6fbd5ce4a8bc39de92726356873eba68bd5c8fdae2b9f5254a19cec99ada4bf6b99d5a49cf3bd91f96c75b0ae99ca5dec44966dc783f29bb4266673896d695ee5b5ce9a2f1ab3bda491fd999ead47b5ca4e99bc5fb591fb7e058ce648664c96868f6bf3bb49247e11fe647ef572b4a4f7b0985fe73315e649ce73b327763ac293ee7fac20fd69c451644d3a68701d495f91fb7e5709a578de931ab0460b59816a489647eb9c622bb7b5da4fb0ec24f9936745e47e75b0c78cd9fe67fcc8df0e6e64c86aebb3269f611766e73d98ed1ce7b26edfbcc26cf1da679fb7)
(br 218
(pk 8 26 0x2a7c0b0524e8ca39900e1947cf92c24c59a32393098e426eefce9ac146579f2844ef05a7e396c4aa33fa5fbedea24dead3ecfbdf168b2031d613777fb95be651fedffb01e4c983ccb3fd1e8c8fc73cc1eff64ca3383fecf560373e77c31ac3da18a327a7c7ade77b3c27fd8cdae97cca9049e4e8c1496f34c9321f97c51f295797e86132247e77ae805c9867cb465f8a4e426ff74e2779e1197fa36f8534627767d1139f3bc8fe1ecc6f08852a8f4cd85667784e6e5189fbd87bdec6b10d9bbb4bfeb05a64ef6791cfaef67f859dece236fb3c5fbbc8e9952ad91fa49ca396777cec4ef5bb49f0b61566f31d9262f)
(pk 9 36 0xb7e9bdeac277b15e7d5f9d75b6788b36928c5a59f3692338517b612ff7c129f3ae74ef626033ef289f24c3bb48e438ab9d5687b1f23ff3341a3193a324bbc569defeb097e31697a8291dda9247e4f9decf196bb80d3ae573a8cd592f08845ce550af0c1e95e55b4d0fb96f51233193124ff5fd04b6bed82c24904ff7bd9defb901ab48fc5fbbcdf37f5c3968789378b6779e897f769ea5897cb933ecb15dc7dc9818e4e53040cb219474fac8ee5cf09f779cbeb67b7cf4720a7d9291d9ed2392fddca584eb63fd9e626ac033d42bd5ab68d4b65eb64cfa1d13c58ab5ae074d583745b196874bd36c24723f56c7dab65556b5d2ff3229d27cef5ddca1f7399da547371beb3a323f27c4e67569df762fe2f14865a3112eacc907e4d2bd5b28eed3733a2fe7c1cb9f13b269d4dbb44422f57724df616ec46b7792b3c92a52f33bce645d1dec593131ba0b772c2df608061ba6b2519bb55b37d3f931ded243a555d8dfa305cf1dedd6f5dac23d37a83c26ed1982c594bcdfcff1049691ddc9eac9603e70279c9c74dde3592e654a6e51b9f9f45f0cbb3b)))))))
(br 133
(br 161
(pk 9 29 0x4bc538f4b46a37ab9cb7337f1ea7b37e0273d7a936cdb8222e5e1941f6acd5986795bf72bed5b012d58dbaf0f66bd2d8272e697f26551bd930f8ae6f130e2914ab4ae025538ebddd1a99acc3377f24bb34eadcb0f6df010cacc6297882792488bc9ab7e8adef3ec73367ccdfb3b56da0581ebd362d5d8a6dc663513f90d8ab7bfd79d30f65f2d59e5ef608b50d7d86011eafd5afa35738e8669cc32de314e8cc73c99af074bfc8b4d45ff79f3f46f031e039f2d51d2fcfb36bd0f68f7de30aff21f64c6608cdf8492ee67c8c8d57b1aba60cf86c67f31abb8db82358ea7456f780ff49786d716a507ac147a1d0c626aa567f2ad6b95c0316e5e01fe4647ada0c9cdf294c15d9ece8aa032d0d86aa53a199b02c94cdef2a22398e5ebd5fd4b74d86c445a1ed5adb7dd20f61b6207190db0495a42ad405f4470d)
(br 166
(pk 9 30 0x3eb591ab32a9bd289d3604ab1953f3384975bf83ab702e858ab32b66f598cbde6f8f4ab474868b7cc3e8759d8adb97ff2d5b2861873fa43494559d59bd863a075212ae89cac98c05a81632175cde3efd78866a1271d7826d78497e27357dbd03cb8ffc29ff592e44fb55570167a5a6b6fbba710b495be270a3d136b4570bcb61e6ae959a97318a9e9bf7d01568adc735955ca8fc98c62bc335f50a71671d2acc69f84863efde9e30c6a4d37d8ab1c2ab8aebf2dc1f5e2bfab94aa2be4c26350215b7e8f1718c33869ea57d2155acbf0b9280b4989a8f09dc4270a5b05b27671cfc46a7ac609c0fd00e1a175420b56f5e32beb8c24d46a8b2844c59854b9bdc66a7302aab0d3cc48b3e568992ec6328968b538263cc4cf425acd86f02aaa9df58698c2408eac7be6099b2d1558425e992c16346ff98ce1605d9943b672dac4bd042e6bda9e81d86926b727185bcab2590d696c4ba2827a5f4fdaf0f75ec345fb5f13c49c35bc969034d44a9308a7116e616550123a26c34655fe400b1c34751e2771f5c312cc3d39ebdcaf50b24c72d3e63996cdb48c1d2c8d66c48cdfe654db2b917d38afae6d82c7857f9277bd86a3f)
(br 170
(pk 3 3 0x5fbdd79ea4fc7)
(br 185
(pk 5 20 0x53a9d3e9b57398b5ea277937ef372bfca479bb60ab46a569723f05)
(br 173
(pk 6 25 0x39a5ec9b15b71a7afae537ebb5683f66b7218b82e570af53264ef34b8a51a9f235b4572ad28723f)
(br 176
(pk 9 26 0x2a9f638d5badd4797e27d287c4e0c6f2ae868f5693e6715d78e7dd12ae896ccd7fa9f4e63893bd4ba326bdea14f51e5282f1ce3a1a3c44aa6772bc536154f8ccb3192b7d5dd13e4ec35bcda21fd5be93cc5c0adf8a65ce6de4ef2afaf5a74b8f586dc360cb18e7365f8ae5fa90663a3cc17afdf1e998bf33dbbf22c4eb4ed41913a584db792c12f2b4ea12f616045f8cd36e38641c22c2cda715db14670c33258f35713b5170ae24aa1915dbc176615c644e4d89c34575b8f153af6ca171cccc9f61a2759850b72d93828b25d4ba6c0e6a86038f0a75ff4331cc242c6f0a8f3b57af35e963ce6ca5a8df8a7cddd0318cefccceef98b2fb2bcdf4af4d8b249b83c378904b83c649079be3ec55da883d2bc5b7992c9cdf0cda715fe6ecc5205999af26848164e0306eacf7f8df9)
(pk 9 32 0x3e42e6f1682ce632a6c629753adc06ad8a7ff1f2de3e408489e2828b52014f9d399977c727488abd61825853af0bf892e02b1dccb570caa4f9b7e5ea22330a272edc77ab7cd7891906776ce0bf28526bc5a6a87339af27adcf7e463378b4241632f51118ca93f7af1e192bcf2663ef304e9570b4d3568b6c525697ca6d2bcc6197989fe813fd029fee18cc7c658506b6276fe2d8865a014589c9549c4f46323f3c9c4321227169ead5fc8e6eac29796a4fc3e73f309dfa3374e5597e07092f89c154a7cda5514eff175e5e6dfd9c86057319bcd86ec05ebc79618647e54fb7d13ef24b268d488c673151fff2123307eb30c9c4561ab65558ed94cec525cd86ff18b64b1fd0e12c505f904ff20b351f369555a222ba42bca153c8f2978fbebada44537c7578d)))))))
(br 115
(br 64
(br 131
(br 159
(pk 9 32 0x5bb7c78ec5653a84d63d32b38ce8b2992bbf6c46f916de52f4d1d41b96cd072dc0eb28f46c275f1eb1495dfcbbdc673d9d01fec73124bb7c0acc64d8adf4e8973e071388a1647b342f1cca9acf1a138059c6516d9309f7c4d5b9496fa46f8d7bab8609ea90473ae7db292b34e6269bf1bfb788fa1135bea4a15db7f64ce9a1fd993b4e35a51820e5314122e76dc0ad2f6ce6040737a9c3225c184b075b94c5619629751aae22f047dab19f6f89ae2f72c737bfdbec99578642c378b2fb5dcea0d8a08cab3982c1786da820226a7e5dd88ef05845a9d5cdfdfc4be7dee5f0c89ab7b3a321b261767b7d06522bce845cd1bc5767b7237c4070dbbf47b140566a9a8d4b116fb0bc5733bbc57274b80748051a566f809df399e45eb707f2637a59e506ef02f2709cefff1068b6db9c32970957009d8af1bc7)
(pk 8 32 0x12b8e64dacce0ef15db8cbab34315b48ec441df2dc71422259add1f77b97463bd4212de2ce755ce3a59709d6f1d669a4e7ca5b6c58f2dc894eb37bce22e1ad5d5a6fda4c6221b1681468dab075a7419dfa9d5fc4d20d711587ceadabcaee2cf016db26c16c4a6a3290f8ae35c647c759a2b897f00d077bc5ad5ee329bd1de36e58f30701c64c505fe45aedbf1f45e43d9f4651f183e53cb154534653e7c6b33ab80f1d14bcdb91e33838b82e760ef7b6e22836285c08cee5c240bdbc31de074750def2bb62224e2341c2b6b72d291fb99462760b3c76f34dca35723f71ca34e91fb78b2125d5988fc5cc6cd5f7b88323495bf46272af169eb3de619431ea34ef2505791448ed6e5ba3f7331a75c70b))
(br 135
(pk 0 0 0x0)
(br 147
(pk 9 34 0x1b6d48e277d7a64b011efe7df5826f8650a917e08792f3d7e2b06e9494e3b1bdb6c98ac02367784d18eaecda4db3bce30ca323e2b5bdc7121ceb093a5b34c77ed94defce06dac9c5f9e84a8c8993297d92c5b73e77f990cf79941bbf65c867bfd59b05e992cdecf56ae8a1c99652582b9d5199ade66bbc7679e08a3c9a392e5db3edf598f489adb8ce557a68e8b7b8b4d33683f72d9a9786d12364a2b1c43a6358e51bc993172597cd4c992d6e2bc233c0ed8efbb3498d6e179b9b7823b1b62b2558e59576ef318b5e69bb4809115537295dcdbf403ef2a64d5acf72cd66f28c45aa91c0e88bc9c8cc3e68e937fa0205a6fa4a82eab0aaf89dcf85545f78ef59ba71172df5a59e51b7ab44e5f80a5852c9d18073c8e797bdcfbeb4e086f01a379b4ab456c57f97e8ebde276a0e3bc6101552566a5cd68cce7ab2f6559751af3154484703d1a9cdb518cb48ef79138a3c146fd28cac37cc24e8b1b9697d8a965159b4bfc994edb7d54de718255c9ff8245c120737fb87b4650baa097b326a302cac376e08cc66a277784fee8d28c09cfb9625a477ffa922f3bf9)
(br 125
(br 151
(br 162
(pk 6 17 0x2af932bdc0e7157f05b67d8ab315dee46fc8b3e6fd5b2749ec16a5fea714dda4615059e41d08cc504676fa25c2337e5d7f90f7992c0b73cf)
(br 178
(pk 8 29 0x11607bb189ac869297b3c8adce03d1bc416ff37efa7a2e85dcd2b9ad16c6efcdb9f23e03ec40b77534e756a1141337bf7301edd17bafe1e86fd1d16bb3376e453756f13e55666f7e37a1b6eb7495dd2bbdc9a058f1c1039e2faac8addfbfedd6eb0ce8e661ef725be95e59cb4e83a8bcd6ff37e32beb41616c58c0ab076139a842cba5441739bc4d076347a618f039114ca37af94793bcb2ddfaf797)
(pk 9 26 0xbf81d1f3761f2b738ec59538e79d2dbfc509505b26ff9b80e96478abe40e17f2e98a963b3982fe468c0bfd7fcf02d846574bb4125ac77fcea35b564b84aefe74c983bf11a8a9f85fce60e8462cacc9687854aa0b2f64fc593da371c576e14c2ff6ef97b9c4bab36146b96ff398893423462ad6f0b6119c7bb9d1af2671f96ff2ec8bc5fce6b3a322fe72dd933d72db2bfe3cc9fc859679dbdf7f02c9194eadadc762b25478895e741d7fb7ff4c45e979a4af01df2473d01d5f7f0581676cf159862f4b9cc11f3e058ab8ff6473d33dcc3f6ec25dcbb9dee17f22f7be4c5be785fda6b269b934bbd94869c74a37c54d793f936ffc6785b2622564ddf2222b95f2c4af915e7fcc5d82313c94455a3b6db9cadfe1f3349a64c560b57f16c11ab6dfcf6fc37fcf2664c5fda083afb4dc568dfa0ae168f7bbefcc76b74451acd4af6fefa1f73ea32dc9acf79)))
(br 161
(pk 8 27 0x9fc6a7f6e476687dabdc65f7a7cc1b622dd4b79f2a772cc1668b25f29e3dee2ea0dee027a716a9196f2e3e5e96edec546a58f783090702523539ad82fa475b8ae831415bbe83d9817f6f09ed2ff2f4cf12e59cf8d97cd40f3a7b9d92e6f0d6ccde0eb70597457c9bdcdffe96e4d2f60fb7f3705fce65d09f78256a7a706ae7a09730487fde114265c418f9a69f86c4f359e5234bf7efa07c23b747f1c577d15f5791)
(pk 9 26 0x4b92ab437223a2d2313dbef70466fd8273cf0b837e7a395d9adf29c94a8ac4af2e7c28427cf7ce653fc82b890b609cd5a634b88fd3967313548b7615685fc569b95d8af7be4e61615c1f9e447cd1785cdece26ca1b119d4ddcf847de07f2ede53f399a337e456e7f7b32cd2e768325949cd062b611655a24cef736a3c96712e8d58461795715cd6fb7397db1698a569c4d731cd3a03407dd58589acd2efa6614b0d8f4d4a74aac263c98e73ff91e7f245b6cf9cf15ab4da4b2eb07e853fc92db6c173ec989ad8d9993918888356fcb9f3b2749dc9cdc0bfa399deede48c2fe0e0a9e7f2242ade15cf0462c89a3b15b04f29b975664be3c684efc9513c8b189b4e7cae31b0b8d16918f4df7f2cf614bd82b4ee626873f967b05937103c68aede22975b8738ddb0aff36622eb4fbcd3e4ec2359cda33e976c4a55fddefbb)))
(br 123
(br 153
(pk 7 25 0x3ef341a2f359bf4b9deb71e9eff97d433c90f798ca75179b4aa570e65a77a46f937952865c4887d98debe3bf08de9621a6fda8e26a4d0a95c35f9be8969046b3b7c98da730f8e60286570ca58f5aac707e0c9d7cc5e7921a9cc9fbe8cc9a5e6e1bf7f8edb6c14dc3ff29774e53a2f04b527)
(br 157
(pk 8 29 0x29cae168e9c53f5982f2acba919ebfd46dee30ba3d9a04952bbe4dfdb812dee9dc669b159aff778557cc9bccc98385c5fc0217f9b86f14c0cea6ecd599c51f2e3e42fe9738a3a4ade57039756655b349c0946957fbde9b89cae5f7cfb825cf9a69bb18c9a8cef15897b66bfc4e160aa99c4ef5bcb92cff073cc5fcb7170089fe47a4b89f71466b0f95c498c4e26adc9617f7cc305fd471e0dcdd1639f5181469d8f4a5ef28cf5e2f794dff428bc4d41b411482fe0fd195dea3aefedca38f02d9ee21e914e2525d5597c09db468d867c697c869deaa09570bfbde4b07cde97a2f7bd065f25d19516ef58ab751e5eddfa3a12a138cb96e7113f22bd37ae9ca3b74178394646b8d465ec2ca713407f78173)
(pk 8 31 0x7d691a081e8c976f1cedcd41fdb3c8b48b0cb0e8aa459e7ec35a98334c5ec99167373eaadb3d7dbfc5a538a75209594f20e9cfd6fc91f377795b824dfcc9bc31a812468f08b30f538644d065cc4f6c9a901e068df0621bee4b46f309a5dc4a254a1ac7e7cc987426c6b048f05a5e6eef08b1cd55e6fb77e91dff404a85c099d7980a3c5fc4e22d5def368a5068bcd37fbcc297fbbfecdfb05ee518bfa180be4da4a171cfe95defcf26e8bd065573efa8d2537e6336bdd0c4e57690bbdef93b)))
(pk 9 26 0xa31346f1599b4614d1e129db8a5e7bf9d3a9c44519119309bd9ea29a81c9dcca33ec52fbb76b79947a5b10d889a94def2ee33087cde244bb89646a227a61b737896b761a3095d09edc48789dfef362c1985a09d589a22b777ee9c4e5d6f81de68d14dbe7412bb62b344d074f28373bbf7d33bcd9367943a40edf469bcbb5a14645e65136856e4ba921e50e4c03d1efb5b67d1ae36ca6aefc594ef3e04ec32e3eefde69d697b9bdbec5469740ee7e6e5374e07074576efb46b622cb8c535b9139fb7486e2d2e599373ee39b9f661a1971868dcd9e5181d8734e772db11c5bd6eb3cf59a247109f706584c23883bde8c6f8d30a0d1bc2f3ce6e2cbc6d413f4a8a12b13bbf0ad76c5115bead326ce69fad943a13b083a8c12f0db81c82e728c672774e2cb9c0ede2eb51be742ed18964e7103b4a5db14347113fb85da3285f5c52e24a38df9))))))
(br 46
(br 134
(pk 3 6 0x142120729c4d45eb7)
(br 159
(br 163
(pk 6 18 0x50695eef6720ca8b6b712c9a0a777aef76839d22fe70e7fff6fa73fca29c53aff8e1ccacceb7153bdc7863519265f4ade55ba34d63c41affdce399d242fd4e9f)
(br 109
(pk 8 28 0x6f8f3504afd1a6f4b7fabf8babee7011eafc3612270a2591499bb8bfe38a68e2fc73d94a5a84de1b1142a7e9ba124d17b0fdacfbbab4e6f9cb5fbc48e2fc8a4c8112da827344729f380fc71934b50924289c2c79a992d0dfe4902c2e959e6bf2d265de2fd2a86345fd180769c97b502af67741c07bb8a68e19f6b47b59f13c18a6259bd1e075097b5d88a142f17e33efa3c8e2fcab6d374d619abf5d12cbaf315b34d73246e8bf47176ece5cdd17e16a40bce05f1dacf91d2e91c2f5a707f6e05238482f13adc0bc8a05d1969e3e5c12b4e3224a3f)
(br 199
(pk 8 31 0x20c962b2564ccffba3077fbdc534f9752e63350048ab34badde24f975e82c88a469419912ecc99756f11b16e538645b79a6e8398cd52e1b671de0205f3e5ecbab73ab78a5cd5a64cc7403d38dba32a7f804594bd1974379a0398fe9f54737139c74737cb72f9e85ee9d9ee3a3ab4eee9aa5c99277b85bf48e24cde3c25a0e65f4d4c67f93b7de69b91f142de3c1c164fa6e2df523f02f2f9a691ca3cdb716eeff33196e0e27e3a51b52742c56dcadf057da34b26e82cf36a4b5098e34a33bed385d08cf44db30a7ea49465359fb92e6a23d46ef0a45fee45e0e3d79249cfaa98d3723a9c77a34f78ebf)
(pk 8 31 0x38ebf4fcf4925d65fcbda3c5a02125f4dd1144d5094bd44e478230a2c946b30bc0bdabba59896172e055182f5ba2c9339a4bd9eb3e05816bf7d47808044b269f97cc605ce966bd89a4937fd6d38bab3053503a8408e754c0bc37243a1259d07ef72ebba6a8f6f94c9db4e2840bba272fa3c2323c9a3ab3bc36e72b94c22bd77e0fd1d2f853ac4a6a305350b23fd47a6a47124a5a42ce7f323f71d1d2f823285ea22ce8b4e971e059b92d3f740fe6e8392e9fa3c0e532bb9f1b96f808cba8ea8675ea270b164925f25ecc4816b3010573e5993825cfc759af515357748fc4b8f836f26415fc719ca8972bca3490b24d1de678f598abce4ccdce7ff5a7b70d4b237cb98c4b5d19))))
(br 169
(br 135
(pk 2 1 0x1bdd585)
(br 147
(pk 6 21 0xc9e7a6e9e517aed6e2912b1ca791b7b505e5ec1432121eb7b065c4d2e97c136f463bfccc1e319e7a796f0398c365f1579d82b74701627d44bb7993020bef15803b73718cecc9fd)
(pk 9 32 0x23d1c56df252988e6a9f92ae93f9bbebdcab1471ef77d71add71d2ef45bfde698c8fd8bba51851bc436dda64bd9847f32ac325398d6ebbae3a75b16fba74741c12e5ab8a38bcecbe336dd2e360a6765c096e1e6ef5d475ba47cb8ec320705731bc073572d1d299cb12eac4dd490dd09c70fdee51f88d48ab3008488ab4ee9d3f25fcaed8bc6758273cdc76161763ddd04b98acc70636215dd01defaa8c0ede8e9ba8c2cc15ed2e05f39ce94da67158ef5714c579de38ae0b1d1bd7c0a4d1481df53756de7cf81603e0a5ccefa9637811ceb624a356df29e508b77b9d37518d59b4ce4a4b91877a5ccea36f00eef23add2f8ad4bbb178def2246e395c1d05359f7e68bcc15311e5ddee538e9437bbe3c6f26a3a5f33dd9179d9cb284efc9be92a8d9a3b731debb03859fe3a6e8f2f99dca8bcf2a7016ef833e95c96779c725851cd1d1e608381787bc4e3b3a8c53cde34294799dcab4eb341b7b34a7158a71afa572de6e920386cc6f13794369cbda5cf3b37d20cecbe9b89bee252b9cac9cdd7652e7ce6d57e678fb2ff8e037a91608d825d053398cd726cd6f81d0355a4afa24cdc9703d18ec0bf711e3cd35dd77ef)))
(br 179
(pk 8 28 0xa313849ad069d1d9de0bcee5b626a326de20dbce6bf1d946a77bf8ef109c64539efc9b7df5f6ce73d684efff3c325fdc922dc5fa9f8f76156e3ab53f7b9b5ead899d465f54d77edee5808adf4e6e70708fc77bbe99dbe6b8251a5c35d1bde83798ad5fcbd96ebab4e72e18f25de0cbe86f784b8d42b70b02fba9717cb44ee6438e8f789e38eadea274eadcedef320ed937d73ef56c4c6f737fde975f8640e77cdc3d4b7751d2f907c771a7e1222948e64d7d38fce2c8cf375a75098c4e1938e8e9d8d3e92fc7159074649599336ef7354dcefd224a3f)
(pk 9 33 0x1931bc03cfb8c5048f46278ac36634f91f93aef4fd322753708cce53925e652990a53e96197a2fcef0d9a6bd35e389c024ffd0369f28dea679ccd4fd32b4e273dd67c51fdb631e1bd3e0d8deaabf357397d3255a8a4a25e3bbf6c49dfa270ee3edd0edce8eb34561b57f7a637ce8b4db993bdf403e62729050b13e0b0ca3d9a5f0d957969c8a6b3f6e8909612e70b24c1be925935d948482f5a70cc68bfa3169c2e5c76d2862bf85a0de9a39324d02c141fa5d69d1b4205817cf9a518eff38f11c0b5a77a453ccbb3f0be0b2e2fc768d519de9929ca452ce164bc33ce3ca605aebd5bc4704f1df4568fbb8ef02cef290cad3b5b523c760b271de19f1bca30b7f864abdf60bc5b14dd02c8aa19929aeee3839328fdcc0a24b9f5da9cf47784766350173beb35c622aede9a8a994fc8e7a8f12c6cc62704702de0fd1e37854fd5fd321b3191e4fef02f12192c8a1c177e15e9bbfc3627c8a4909798b248d5679b38979c3d08da78e51fd599325d77e5f89abb158ba1791e5d1595f8bf4ca4b59f39c9a4705edbf323f0b45d47e38179140a0b0fcd67c17cb81769c76e76e08fdcee3b353253a87cc76c13516c2c4e070c89bdd)))))
(br 52
(br 163
(pk 9 32 0x972b77b9f0bfab5765771c4751edf672cafb6795c0aa6f759bb4bbe3cc88ed46a540a6725a189c55f44d37e19249ab8e04c666e138e3152c2ebb997a98df4ba0573f78df6e0e6ef24a9c32577b9c53f2cac136c0ae732ee974d5bf8d492bb7bdbf1ae11ccef4c8a76bc7064a933ea17f07ede8c4caeb0adc12e8da5acdfad3a69d76cd0bb96535b82cb8b2f728ca9a85fc886b11175db3c5b60bec3623d1864fa54dfa3403f2b73bd3e0d52e8d1af77d11e3c45ef73e0a47865deb70bf85e6e1547e1167a34ef5727b398c404591de56e7ccea7234efdfc25f3e0c233ba53c5e73f9a1de54d5cfb79f2e7c56d504d620c52dcf96cad4f98bca1594ecf33b7e4688d6a164f896de2d8b2e56d58118ef0a1ff4c4b1126bde1a75fc6a3557398e644ded4e3395c4b4bc5ee7ce7eee069ef2bb589660b5da86d38d5e4a108c0b6d58d77f7a67bd665726a7ef523cad194227da98c4585efbe173de3be5dc77ca49476ebf)
(br 109
(pk 9 26 0x12c0be64d3cb9e57eee9c7e5c6f5114fd845fe689c0e7680a975fa8fe58569dea270385b4a8a1f2575ba0bc2bde4b5f8144d29cf2e3a35a769614fc4e0711e3a3c5ec5fcba35d388af5774e9d745d229f8f2d21b4b2349c27195a703b0b34df0b3502d84d51dde38ea30a25bbd0641bdec999ec34ea14711f7d69ca18de9c968d6f9e4a773ecd0bb49de22835a75089dc5f20714ef30bf85def73f1e238c8ce2bf1df22767b48bff792e326fe4c2e16de4b9def5111383e15ef51c33e4d8fab344e72c4e53b342e5da13c8160c0bef013e73c5d02a9d18148a9f8bb53a8c4546a6e9b569fad3865060e2981d2c5a720d4ed8b96397bf460e8e86c5a1720c28ac0772d9a5f0db626b0101f9d46df02a985fe45f7c93858e70b14fe40bcf863e42d3f7bc966f2d3b38de5b47cb8ee81c2e0ae246642fd9302b9671dcbed38e646f07f35a7396160ba3d08de4d43b734a3f)
(br 162
(pk 7 24 0x7782ec57e66f3beb8e8e8bf1b36244d8914474b69608a6cd8f971381ce223f2fda96635d8f746aba4328f63843b65d32f946bdc0eee9a8f9a3304d55c57d95328766357153b3cd6225d2c2bdd23f4c896ae9225a3d33cf9ce4e2ecdd1ae5fc15bcd8837abafd4e1b1df841bc114ed62db36ac2a1189195e7df492273523f0b)
(br 96
(pk 8 24 0xd47bb7f3e2b0101a45bc5cb006816974c97b05cb7cf87c8b1cfec5eac86998e8dff216c5fb7ab9cf97e1b03b8ebe1df1f6f420bb42716f983ef119bddfb8ee7dc6268b2bb0b9b56153785fd0b7c654cf3e1f69aa774e4cc74994bba7166bf854da177ab8efb735d4104fa5c06f3e86ad7987d3249f796fe98ef27c0429cf72b80d24afdc70fb7e849bfbcdede2f4c2fe841c6fe4fb9f351354edfa33262e8fc11bc39f2bb7abf80f99daf90f8ef574fd1f2f424bfbc978e9cfb52f8bf5b8a8b9b1f17a6178de02e3a3cd49cf7fd)
(br 84
(pk 8 22 0x4c93ec115b57a348fc2ee39ce356f23f31e12181e3a265bdc760927cc27d320e4cb9f3bd1d13fcb8e97191f37e79338578ec9bcc32f94dc6b9926525b147456f1318139db1cd0d49f12e64ef6f05d9d822b2654cedf4d5fc4fd18d9effa4b81cb4ea1f79745d918dfea637b9b1b312e35e98dee7c038fbbc51b8f666f6f9add99cba50c68d5e44bf52cd8c8df714611a5ddcfa61753afc6fb7)
(br 28
(pk 7 33 0xb32dc5302f925c6ddfb9607478a82359adcbf71d095d8a1774e6d5ad3a5dbe025f7bce3a4f9bd4444e016f6de861bfdf32f4c24acfb54207d8849a1268f789bda8f03dba038c9e7dd0bf9660b6e3a8d2d6e9bda60f65fc3667b4788a6d59bf5bb7b62d4aff1af7)
(br 37
(pk 7 24 0x7388fc74c9da05bde98deef13b086db14fc328f5d8e3a4b7e539c55a5779a192eef4689c442fe02f7b780eb7996c4b20c846268d55fc2ed5e50afa65d397b7a617f0cf74a1f71256e5735110171c4e13665f51a1b137afc543e03421b11139c40e37b513459246862e2ff8e2bcca9de985919b3)
(br 76
(pk 6 18 0x16e35154b8f5d85c4b4773e35576f02f2731896448fd89f24fb9cc6225f7a8d942c112cf7f36f2f6173b4bf4faddc228f0d7f357fa61398cae9927c643793ed42fef)
(br 58
(pk 5 23 0x1aacc2ebb37e796a8f74ef97ab2fe9bade598468e85fd788c36196ddbe3be8432b75ef)
(br 86
(pk 8 24 0x4b8ce27e18cebf26409cfe6162f2c9b3c5401a9db28889ce2ee81cd42309602e38b2275bb7ea6b650ba4b7823d081afef4c3bd1be6a32389c2e3571d33469ba84cf6de7913b9f15947b157f0c8b23523ff31af964b85eec5fc6a9c4bf4df6464b887da1718fdce73187d453cb586c451a710c8b27c93ba771d4e37db9b12d3b7838bf27c2e47e08daa2c01d4ecd38ff27ab682bc46c2965f0461adbe5c4e6357f146f925a357e9923f2f6715a73189f6231fa6190de591b7d15c8e21cb87c8ef311d254e2712c1ce7e64086f07b7c1)
(pk 8 26 0x3627bc9247e1252d1c3e174fd761979f08fefc9a196f324cb27e6276f478e58a14b62bcce3a4afc8fd0c5388b2732270052d6ea113a3c64d2d1686072ad1d1aded8943c65902fd4dbd6e96e596e9f616f603b635fc8df4c71c9df44508c03b8b8e22c232f71c76f12f26f972d0d46bb0f97b57f1a88c69e732f4c538bff74a30c984369fa1a6edfc5a17f2b97ea7150af98598f16e4faefcd6e85fd84a738edfb7ad391d34eb749f46864a73e41ddd610b2d44e9697c16f886e2445bb7a5dbeb74442fe118716fd89b13cd6e97e1912e5dbc8f272dc1c0cfcbc896b7c24bddb7d166c56e6311f4dde508646a35682a12a79a8edc2fe1de9223a97426771dcef3975d9e611864970b85ff14db5bb7b0a797860bfc6b792f5fc6fd89b1f4c47cb864e332777ddbf23)))))))))))
(br 104
(pk 9 26 0x66b8ee5a7e8e99ecbef39ba5735e61f36adcf60a51aaf33d9bd93ebf341c2efc2e50da70d851afcf424cee5e829ba4b612af0b914a31de9f0d045537417bbccf655eb4e6710d4fa6ebf7cb4b785df704c21ebee85b2b964f83ad211bea5787dcee7cec124fb04968f867991f9933d3389dcfbcc9667b0ba85bcbd9ead375f4e3c307b46119dc8ce38ed69cae221779cc8ed6fb30ae9bd8e177ca658dd7d62dc91baf4d46922fc3ba10ee8c1ad2d7e3b16436d21705f26de519936f990902fd6fc67d1b3466bd3d250b9650e6bed1a934167b79897bf852a306e9835b3eff772dfc768be84a39902a585c574962dca193228e3ca16b4c92bbcaee72ff266688a08c2534eaffcf6abc08ed3aec23b8eabca3129441eef5fa58ec2e2b3f247e051e91faaf9911d9ed7614f6cdd5a777e86de2994a3a1b719bda1b9ed3757b73)
(br 94
(br 48
(pk 9 29 0x3bcf42ebf0afa892240b84499912ffc756ed33b34e78f09188c778d9b56565dacd17e9226b59fe7b7f99edce12c206ea374dec4523d9e2495d7e2fceac1c8f672659b46738184ef8b21777c276681cef7abb44515e119b56051b52efdbd5fde9845b09be248556436d20db39466e476deafe6d5bbf7a609b47cf942119b61d916ce2b27c92fa2e17f6fc8f06c4cd186c0e7a4c85298566f1e51e12b85dbd5fc8f3b598d059c8fddab3d2f4c8340ef6f1d85deae5a3aafe475d8f1145056626e68f53e24fd09a03b6c8e670bbb5c737ede137e55fde99f2a34f8ed7f822fc2c02c5aef78a3ae7682ada2f5249694369a8f28e8476015cb07458b3e3d3f7797e2d7a686f374e274b0a6961594be59cbf4c466464d48adabdd3956f525738d63bde8a91c76bf0c46e582ca68e9420bc173205891144dcd12d47c7175da6b33dbe40a66bd4a30a56407325765fc5477afd2d0c4cb3de6f573e57257797e2991e062399a34b2fdda154942360b1dfc71751cdab77ede6fa3f735a7)
(br 90
(pk 8 25 0x4a644f8a9939b91f84d1208c9ba5d60a389c27efdc709746579912fcd69dbd845f069108e1189dcf9dbe946992bb088be8bb374bf095a711ca089af4e3cdcba7dc7845c9b59f0b225b2859090da53d36acdeddf93e076f7589bfa2f2b8acce7ac2797d7f93ee7cec44256f7d93e4b16da43e95ef37a63b33be98f7c165bf96b4e2fc0e1235695ef30b05926eba676f02305b7cec11957d159299da52bd69c5b56caed5edfd04532eb49948fe7ddc946f2ff054f40ef9478a6596b3edec2a45d6b375de0a7a6d1948e5bbd934c80d08a355f9cf742d9473dafd28456d58456f65d6f0456f6179a5817f7e175bf49abc769f13fe2fa14a13edb2a8e3df43b4fb96995a705c3)
(br 68
(pk 8 24 0x34b9dc737291acd2bd93327a0aedbca43bafe29117ccc8769f4305fdf22a570959d18de91858c98531eefe8d7e8625a8e64b288fa305fd8565bd3236b319ca44be850b7f9a193ea32a05ced6645c7a9a1bdce5342119f237abbc44e299923f71df4f31547357d9a194109624f99de0b599eac11b3685e983833a9056f24bebc5374323a655fc4419e843629d0532de07599a0a7d2c77bf816a90bb797b05abf824eff31d8a5379904648ecde2868b0ef03693e69b99c0a7ca4b348f174b6f015bced66154f89f1d91269cb1483877c78b4456f1be3a51e91bf03e693e3b059463b7a62b115450bfb8c6ce58baccd5ecd1e66fddede290b1aa7d66bf7dc1)
(br 218
(pk 9 28 0x4785db2a6ee7df42bd31e97e162fed397b3d582ed0a4a6ebb65fde9beb9cbdad3b5789b3748fcf4dabc505acf8ce497a7cf622b4e7ab991ead3e378aa199ec9ab5e6f52a79769aa1be4aebb6dc81dbdde223782b942eafe5eccef4d7e0efa16f682f4f9c6f4fbe9429ba5f8e639be7597d4d39ae9a0723b963d5a7c730b7380a58ab81611d18ef23f1df467c9be647302dbd7e37a7c0b6728f9672fe85cc68b0e643664bf23f3053e177d26a91d8a3c171c27e2c68d491fb8e72dde71fe81737452924ddcbf976453cc5da0b9814292c5b3ee6963b39fb4e4c99eccee391c76e7cda9b97e290b7f9a85fc4b171358b7215048f4dd135c773eff1d85fcf1187b1ee7de65f933dae38494cd417cf64ddcbf8bb7639be451cca6f1ec24923f17eef77e0705855a76f326a34fb7e0ec5666417b98881c54778aa6476178f0acbbcce3d51a3ae74d3959f923a6e6303afc7a505665d82c76779bca60759abfeaf5a727c4dcd)
(br 147
(pk 5 14 0x1745403d0a8d85662692c4ede3b3cca4acef51a3a2b73befe450566919bdb612bf7d)
(br 210
(pk 8 22 0xa115bd7e4a6e703bbc4d11e6e22170a3f952cd7985d7e32614a085d6f12fa175bf8f460b1ed08ec2ecf15829a0ab26a0702c7817491e0e82f2ca3e38bf268bf0bf77850b91cce2ef1c25bdccc9da717e0af5799c4d148588bbd235a714f388e505f6b48fc7a135bd7647ea128dca7a96debb0f86cab509eae3c24a377a5b98291425e639fa6afe67b475c6f55d23f342b51f699a44a10728c06bb31b9f9ba3585ad3993e3cc89bade6fd1bc4518294cda6b03adeba1537416f66a57bcf27f22b1f2e7a46f08ae6d46f4791fa6ee564c9a2e9111f941028463cf8e47f231d8ce2b2fce62e0f48fdac685c70b5a749)
(pk 9 28 0xe7c2e840b5f942144d27e05785bbd85a082f038ba92d26715b968f051345d3d6faecaecf73cc9cb396c2962a2505e995d14d1c5f85d1a93c6d3805bc486aebe55fc1785c251ee5a640e28d2c2a913569e5785fbbf8e1547e02e651ec22a0582bd59a076102f8f6b3eb4eef23f0baef0b99d7ec98e633fc92fe1723946cf2655d5af90903f3817fcc9e115265250c8fcefce7b26942efe6e9282dea7de6850ae82b984a3cb40ed67dde02f0b94d2ddf81d9a4745ba1583ce7b0305b59f65fc799ba455209a92c9f1c26caf59b78731d5f3bbf0fb78e61605d7f02fd3156d3aed9a64fe88e8fcbdc8c284152f7d762b72ced0b1bc9ad20bf43494d5daef37cc97e7ae50e6bf73e35ccefb095e8c1be3dde79ccdd947a4c669a0e2fd1df44fdb62b256123a8af1a20f6af35cd3d30b6b3e691709f96a569c1bd4dcb0a177d4dd6682d69e578a3f966ad3acd848e9ba5046f9b8de8fc5dbbf8f823b)))))))
(br 134
(pk 3 3 0x5fb59d3e91)
(br 76
(br 109
(pk 9 32 0x12947cee39e9a851d359abab39d5c4bc5da0af1d9357f2f6df055dea3e5946cefa47326f3f9027d352ef38bbf3bb9372cc9fbcbda849625fdbc77bd5ef259bf852f66d5f3ef10efeb1ed0b08a572bfe4da8c9a8c2f6b03f93c237817fa9aa4afce39de1f0caedef73bb4ecf93bf3435ba766bbd93337e910aa8df6db0ae3df1c76e9ddba439fa312c1b967915b0bd4de4468eba7153382257f48e5d9d8e7fd3f9668abcdedb33aece226e79461354c76d40a2486fcc4d61e3afc32a18d02f37c30160592c76528e856735a196522315b34bed886c7d959f250b7b35ce86f7b3b6cd65f0d8902d1ba719c5107a5854c1ecd775a08cede269c436e75097b7a29bbf7aadd66b624a2b72c2f4fc7a4664f908b8938053be8c0beaabd3f337b4e5c98777679e128cc2a54c2b69fa37fc98684fa6795938459333f1c275f09c77ef327df8a6d48f1e64d9e4a3df95d99ed6497abb58424bd814acd50c43e7338297b3a6e5932d6497689d84d4a42c55f45c996fa3f)
(br 159
(pk 8 27 0x3091fbc5ea155dea161a37a8974e8e97c1b7a4b76b7916cd050b946c225fa8497b67a6e8e91f823239bed4beeb18f1bd32ae13f47cf88b0573e5626e4fb791c9c36d2e659e6766a3a031381785f7c553773eb3352391f93e0b29e084697c9f29e082c29abac56683095f8d45f8f99da5dacd7db7dca274ca1856a156c785c926f3b09c4fd7e6c4230a13f43b02d0647474cecdd89a9e97d376927c8fd8c1deae0bdda4f85c159a7a4b6f12e14791f9e63158aebfe7)
(pk 8 25 0xdeef1bf9bbde47e73e73e6c51e6e28c8f85eef53088ea60bddfa87624a51856d5ea4725eaf779c708df48fca89411f9494ef4b2f6637391f9502f9ba31d08dedf97c8d5107b966fd9babdf5ac9b91fbeb9c3573b8ee5be97b2aa35fab8c2de9f0b301ad89de5366bdcd5ebd91f93ed417e091e2a2992f1c4b3709bee47e4ff3d91e5f98df44ecf0745a8eb96cd693592d371105e574c91fd7f05a1476c67477c188e8b17fdd7bce3a58646f22acc562fdcb1592c36c3467a6378b3477fa9ef1bcb7371cb12637abde9f23f0e2de4f91fabfb62d42af51af1c9227c10b11ecd2a15e8c1be8c4d6b3741816ef0aa87dc9f5f89c47b52b8d57ee3a3a41af57d2249739d804fb7abc448e6b84ce521b678ab055a9f47924e71247e9917)))
(br 96
(pk 9 28 0x3a73d08a3dc72fda8d63d5f93e1502efc4ff3bd34fd1e9665fc0704247a47f450ef2a36012fcb425b58e8bfd94c25ff3e3d0596a03cfbeda4250d1e494c8b8de71da91fab88fce74ff8b9cf476fb250ba7ee5bcd374e8abbf5094cab39f4f86d1d00957091fb8edef1f923cd4aea330afcf98e8de2e47fb10dfbcc2e73e9f919df93e99158b78e76f2ffe4ae0b93e73ff2e386f04c22a3ab5fa8dc73b30fabc57c2a1da8c11bcfe7e8778563ee7e348355fc365ed760fd08515765edec6e9a2ec6fcc77efad350d2d43da25e11e8b89664ddff3bb4d51e3b17f1a5392401aef5da8a862ade34b3dbee573ec994aedbf2bfd0855e96a2a1abf8235d86f2fec22591477efe65fc994b478a9247686de73ef37294332a7b7434b3ccabf97b79959609245456fabbf782fb9da6bf29ce25ed45783d0db6e55da85932195787aa5a9889debb7a64dc49437322594d1f5fc8ff7d185fd1b3c49f783f932f68d43691178e24a3f73)
(pk 8 32 0x170491fa65c5ee8f3d72d1d38f3a5ed1a6f6d0597f5dc01bbf539cd32c988feeb264ff9b9edbfa5ba730afa6e839f75bd466f6d051ae9c37f208cc8a91c3e5f0dbb49f378c9854a7494a62822b25b26e7c4ff99becd5fc6f14c6b14f84d9b34b22f6e272cde3e2d896afea714d176ee84897bfd9896e2c98a6b2fe77e3f1a327662e0bb7e46a90bf3b37472c6ec445f66478cb7b19eb3eeb62cbfa6e9bf0c94a4812dee6d5be089db8d452bbc4df94bcc244f91badef75a72f99edf4505b1b746ff7846eaccbede9d2b2792f069e911a3a2b78b62e5ba75dc36b75abd5fd97fa12749d7995f082432e64d38655785cf34e92c369b93ec3936faddf5)))))))))
(br 109
(br 135
(pk 8 27 0x2ec8eff7c97dbec344fb6e5b0517a1cb289e5749478890fa49b19fbe23b4f98b445ca24ebb6df2bb87c06554baedbdea54cf6b2ec2ec29b1547b49d8df0c055fbb44456438f2a892766beb00e5f9e6544d871116d6e9b331bda44e9b3ecbfd7189bf5d82c67060cdf24772d2e6f2cac222835f8901f9f2a5b6270fa1c78a45def23e8a7d9d8d256be17cae0c45f1e9272c5647eb12415d644de0b99)
(br 131
(br 161
(br 159
(br 117
(pk 7 23 0x394e30714cfc391b52930771bc5ca33774779341ba74d1d6f0e4a68e5b8d34e1978a7ed72b20e87add2dcdf04655ed05dcb268d524af53ac76cacd0fc1dfcb78b8d1d6f19cd893710f685740737fa8de9b68226a3a559757c64d2c07669eb954a0c7f1e975e2afe390db350f2dc3f6b3e5f3357b174cc28a65c15769da686dcb3964c5b0faece23322fb74d3b5)
(pk 9 28 0x1c8725a70214ed57e6c5b46816498c80fdd30d1e838e5de34afd0833e2335de4d27e07dfc3eef352b8e5fedb678ef27ef450525770e79f0e50f5da2f22f2b25f43a9c3905b26ee96ccede3887a928ee7d17b268601a9f8bf1a3bfd33ff7f30d26917d093c6fe162d9268bc19d26d50cdea710d4fbe0cf743f1a8411c8b59abe0110432f078230b435d89fb53ab4dbbe0c0716dbebb9bf419e80e879bfd45598699ad4e7f3de20394112e2f471360e8d7a6730d0d54e6c9ba1135a40701a057646993c3576e7c3f7aa90a60b02d1da97d74b7437e5300d2507ec3493470113665cf1541c076778b7aec5fb4e03c5e4dcfc9f93c038c859c65ce58a4cd3bc0edf1cb7ee57a72c3f1e859a9be498bedc4b25d49e95941b62a116cbe5dce57626bd4e26a5d13cef5b8d85296cd7a63957f418971a712e81c4b5f04d4b6fc8d0b4badc28bb1cb6c2fd0a97a0a6d58a6abf9283f33))
(br 179
(pk 9 27 0x65114335b94bd8b6bb523382c0e338ce2fcd83bc63403cb02fd5767ac326dc4f54767c1e7c926f35aee86ff45e715db7d28169b33ae8ce01079701fd353877a9c289314c680d0dcf87c87aec475d237bafb234291790c9353b9f56cba497d829c8bbbbdcf85c18ce41926e3383cd35ddbf8a7df29074301f621c82db12f6bb9d32e8b50de44683aee9737b4829155e0eac8b3c140e673978abfa5dabde9b625d05f58922fa9ca4e201d2ebf3629e514d2e893dfc2b3c6abdcb09b535db7f07778ba140722f411005d639492d3bd4ee7d93055de1a7591c1416c323aec3e05c13bc954e298098691aa6f553b526841a6a4acbf9c8942a8296bb8d5a99c455ed675fd87dbd0c53470d4e57c87ea16c0fda858491242dcfb57d8a0974abe6c532281619ed25f0bdf9b21e7929888a683844f416866db5ee9932af7744b8bdcf81dca1f5dd7643f0d28a22c35fe07058a6ef5dcb8c88e6b41aeebb515cb7d9e89b41aec1ca73de23068ace23aecb460b7a37ac45e721905bc853839c4670b2961aef0ef8378a2f474e99ac5ac352e194a26832ba0a874273e9bb704d2972dcee57a864a0733)
(br 180
(pk 7 26 0x1accfe533c661c882a707cf248c4d31345adf16dae3b6db94075387e3c7a1f40d168c4b2badcaa4a6860538b3dabdeaf172ca63b433c8a4cd2867fb38cbb0d10d4e040b50787b589524e297b2686cf4717c8713f3c02761f4307d294fde09e722daee535099edf0725c87e1a791902a8432b1f487dbbd4b948ed297b7)
(br 189
(pk 9 27 0x19c6fd1df62b77857b94975f718a49e718da1bac140dbbd34e0e1dedff2c55e44f4bb1acd7583f4ba6c4346c7a1477b948b578f42c32b7149de7ade16ae3cf5afcb20cf40832be72cf6181f837e0f93778d352fb728df9dbdeeb2fa1a3d4d016be77864ac88948be220ed4435f290643f3bcdf13ca57686cd1c82d1f0d1de3be348f33e089e0c8c5aaac492479d9cbabc070c904e3022d5a83f964738fac1f3afded3136c35f6efd71d7823b8708c3b1c474a12b54bc4f0e0d77957a84c18e97dce2823bde87b824a24f5c6533956d65be5ab6da1cc1e713c1c1d58db960ed716c79be24d48ec4feb394a4957433c68ec4f4bd86bde52d5e5f4780911b6968d0585a042945239cb0700912912c28ce479b11d2cb9830d4e05679bcd46a194a12742250aef1df450329488d57c49b7d937bc4989ebee5256796e14478fea57777071480b3d45339de0fd76c9a57e1a4199f7667250d9bedea2882539544777945eb73993c347629c2adc2f9f)
(pk 8 28 0x5b8d20d4b97d760e58e8e0362817be05a1e29d74eb268dec6777b53499cbd857928936aeb379362b072221f86807e59bd1e0b2ed08ce55e1b4b9bd775d97c945d08e0c4788fda5e43462c17a9ab7dd669c342d92d1e6902ce15cb82b53a5d9f0be15e5ec948b0d3b157b061b2602d4e8301436d85083283638a769b7dcb2ebad868b3e0b02c317da9d33050d3068a4bef17563db8cc096abc15dd24d77a9a38f4f2c7b0d64c650114e0b1a2af865f25526c40eb7378829f9cf1e64dd64680b381618cef7a1b7ed380e325b99f19f5f04675b9d34bd0c05d6db50e6982866237e6bb39d8a70d25fca47f2cc9a3bd)))))
(br 157
(br 126
(pk 8 25 0x73e2ca55f9b6dae7a4dd0e429d39e9c5e665d0e5266bbd077c5fe62daa88bfcc93e7f3c7ae7cbe161996522c05b6871f11e4dafca03b18a48bfe448259c3e4cfe6a4ace7cec0a45e670c6b1dfe7062982b7c96c516dae5f17c2c0777975ca3e29c66394183ea4c6e7de479b4c5600d359ca1c071f14de872d38adb728d3978f28315aa8392b359e99867ae3b2264c798bc07ad87c86b6cba71538cc5ae7c7f1dab6f37cb39ace7b12032f3e7b6de4e068a76ca87831eb9f39fdb41a2f3cb7f137d319c670c433341bd32f853d3e508f6eb0f52338b5b634e19157)
(br 123
(pk 7 22 0x4e78d6ef73e8bd0ca71d85d0603fbc04c99880bdf29d06310fc075205af817868ab73db5d4ed8cac9a5d4274c1cd7c347624cef7115e2afecba61a2b2e3a080f6e298335e3c163bcb7756637bcba31419939f8ede9b605cbb48f40a0d3f73e5d5f6f1bd17b14ba52db37d17e78c50c0b6321d0816259a5ba0b719bc9b3d29d2bc3e87beb1fec074343902c9662cd1779)
(pk 9 27 0x8619c8b2e8b51d0b4345fbe05bd4b98c831243c34d2445fcd1ad9e35afa0fcc8bcfb6ff92b67acf15a0dde7bc6f8588b483a3acd0f8ecc9fc96cd245edef2057897d42d34a66fdba9733549f3be52874bb483a2f775df81f85419be534932f906f7a1c2e8bcdeda08caa1b4ede1bd493402bf27f20af56f3dbc76c1104f22d718c5a66c2f858289318170d056be67858621850af37e834fd3626dbc1c8815b8cc38c0fbe9fe79a6e0866f433b73e75042afcf7933dde199e6ffcf5bac735bde6fd26f9de0bfbd9c1b55a5c52c999c9c6f5f1a7de2d193d30cd27669d7558957bfdcad34ef220cd654b9e99fb6675bbde6f0dfef3bd6e4991165188c22ab41a5085f3911188cb6e9be1c912b2a13bcf2de679e75cbd87c935ba5ed38db7ca1b056e29bbcf913bc8622e665f2b1b79ee3089311917a9aac6ddd26d93adf9f8f)))
(br 151
(br 123
(pk 1 0 0xcf)
(br 117
(pk 8 25 0x1cf8bb6b019259c2489345f301b9f6b28334c596ec67fbcf33c823133fbf3c1e5b1a6b729b7c622d8cda492a452bb77e53b482f10503462458896524b63fe19dac4995e312ca20e4c7de7ddc6b2cdcf10462ffc122f2bfa95da460333872a713d63826b5a4b1466873effc24befcce0f4b82aee27c12b0acd2330cf3fede488fed2e2719f3ab114bc150e6f64dac907df9d32ca6b189bf135fedf20c1c7c3584e44acdedf73ecf249d8bb2dde81c5695e3967f9)
(br 201
(pk 7 18 0x37c4586a1c520a2d31b9f14a0c31ab9bda75925e7f2ec4d0a2ca5601e0da43eee9748b397cbba7e7677e7c904a517bfd7773e576696511532baec4d783e57a2f00d0462da7e699652a8dcaee87cf8d0ecab6b)
(pk 9 28 0x1bde66b124e54227674b97437a7e2b3cb386c45e8676b79a5ebbab6c52cadf3073c72159a6f949418581ecc6b1ca7256fb3a0cbb791f0d320698c4e3bdf37de444959d77573e4c4673e5acf2832bb9fd202ca7676c494461c04e07f26b7f8ec5acf05eb8d6b288b5721a16c2befaec2c69852ec3a2ac576698cb2b8ca7bf4a25379bf31a2f294fcba4faedfc7691b7d34e6b13cb28068b52f4fc9331841e2b963ddb3f963bf4929c06e7cae4d9ac4f053d24c1bfd1794f99766fbc8f806df37e8bca4aaf37f8ad7669a6fb7f358afbf271d8abcf1a856c50d09c05e55858de4a0b5d3bf4b668f979394fc1fd8b51a8567b20cd35d9c4f4935153f319064945e526324e06aaf09ce202f6f38f7e16ccc93a110355c8bcd34bc1d60a7e0dd15ab681b9e037f9e653b4c1987a2fe7d762c7d65e40ff7f19e72a4299b331bc29762d948ac7c1d9c699e8ac14834b2b90d58ed756dfedf0e424c1d5d24525b01de45a24d639e95c924b16cd33ccbc795ec79bb8566fc7c764439290573e0b7f89d1790d1d9259e570388a985619fcf3c76795d8dcaee1f104aed7878d))))
(br 163
(pk 8 29 0x39f0b67db589e3cb2b8cf58a35a48d6c613f0427c32ed4d7709f5c831f35d593d5c646a98e5d61b07dea858682dcb0bb3cc6c12b219c5178e56e336967bc92887917a3ccec35ae4f37ebb019e9ac5bf91ead77ca1e3c96e7c8780cabc95868cf1a1f14c2305816a74def85d17106a989e35ddc4135f3c2de09eb8cc60b61a4bef088f20b45ee5508a0bec922b1913d061c94c8f59bec61ce1a9700dc422159c8d9b1bc45e8bbef37f33237149b875bab8e30a6f28a33915367be4c6790d810bb0bb67a01a86df31a3416c34665942b2202be61aeb47)
(pk 9 25 0x1c8f684bbefd0ca71e45cab0cd166787ee5b942d5204df05aaf3c954791a6c555e55bb00e6832814341f3e05849535bf8d37ec7176050649538f3df29e2f1bf0b83748b5dac707e670e1c5e593d236dbf0b9fce7d9e558d4e7c2c0e97695d8119af80b8d6f94e1702eec5a49570a745e45f9336eecdf7982ccfe55bf3f0e4ad60a705e6e57ab1c498bca7692d9cfaec6421a362665641f5dca172fb4d3a6cd73e4f10e0ce3f6d497c6a0a040a03453e2b0d16eed8283b2645e521f41b26d72e8289e298d29c46b4c5e667994b584605866ba3a072735cbe164307d7c64d700afdd88d45976050d9af16d82699aec97f6bab260859c432f4f519db84e367f483849a4f58dd71997683038592adc2ef2560d94db67ac3424f2076bbd5e29f80ede278cc1c872149302ca72ebc959d595909a330fcd65f4fcdedf8d01c645b5bfd82ee7da5e6c35f623c4aeb18dcf05a665615938de2e7f85c1780c67dcb0d29b4a91bd242927ef8864f7a08bcf33e35494fae286355fcaab1df602333d0bb0d29a5ce3766f8938dc99930b0cc4f573ec6667a4867be9f89d179f77629875b81ca15d81e3cdff26d2f202e34d61264dbd769761a27691967)))))
(br 125
(br 151
(br 123
(pk 9 24 0x14c2a55aebb9722322f0fb27c76f6821e416dfce4dfd873aadbcba59436c605ec453efc97cd02d7d3f32655c271cba4d1af3664e8ccf8bd84099bfabb3261badfc37a5dac3e07ed7c9845d8b059e5f524d94d362a34bb8e5b0a73d24afe1f24a9cbb26f68bb2915f35ba8d7c9ad460b60b085fce44ba93cf261f7cad39e4a741aec72058d89ac23b24a2f7a3b4ca1f1890f28a92f4d2c37891bfcc5346f49b084dbb1bddaa746b341f92dc48302c4fa8eadf650a945ee707c9b3dc9942f34fd4556c3e7a95ebd8a7fc2c526514a48a563e82269dad2c72341c994be857a2f5d8aef86bf3e4d9e8745e294b7d1d5b58ecf4eec92298e43a51e83a682af9b67b7e1eb5b3d48a88b616b92924df2abbf31e85b783a77aabdc667b094980697b127dfbe83f769ac26379ebe8ec0641aefddb420d6a77c3efaed64c925ec49d0d19e7764d0f4a79ebb682f9519287cc254cf4909beda7b7)
(br 153
(pk 8 24 0x2aed1f336bb6fe45a479339f3c19e7e08549e0fd19995d6e8e5711b67cb561ed7740d09ab6fb6090d791ec5e25e2a5a396173becb564590d18a46c141b3fe8cf45e2b6e926082313415bb56c3ea32482f2ee0dbc299e67c199edf9d8a68d2b05b15f26bb45e0aff02c2308b6e6679b78dfdaad80b08dff0679a0d27d44976b261f1515855bfab8c1b7bb1bf3b9700b31f4dd3b966f4bc2b45856df9dad66b9d911b342fe79dd896a14d924d655847aab9267ea7)
(br 91
(pk 5 18 0xb707eef7d11b58d7cfa91ad252fa30f2d631833597a63ed678cda6956c23b15)
(br 163
(pk 5 16 0x57f2cd24b7d17a5e4a15ec29a735b9609b195d46cf)
(pk 9 27 0x8b09e66b8fbd8d615ba5c679e7d4c49246b1aeff59aad8c72f14bb77c0b062bda6fee4d063cf3e17f5d8d7ed6b35c943e2b15d82b05e4414ab8d3b72641adf37f3d69da691b6e907ea4919ab8a96e2d4d97df4b7448af1acd4bdb104a17f73f70695d1afc47daa60bf95d9e41a6b97057daf43622e319d18496b11a44f492bb9c46b97b26cf09a8d2e69ab87b168c7f47a24ede329965198af2c64fb51a1b02cf4cdce64f09936319b93225ab28c66c2631cbedcf2f3b46bfa92327db1786bedbb3efa99317f0e24984dadea2692da6ad3a6c4a451a536092466ae2b3f04b09842f76e0b464bf2ddf9471a07f060589ed1473ffa1471aa666337b51ad34ab6172c66ac9466c7b78c0a974fd7c4d94334fda1309198af1a29f2c574935fe956c615c257472cd14d21e1b24c33518ae176e24d5977e4ff8c8b28ddbf6e7d360a972fbd14ce7d8c6654290a7a6166bec4f472b4e34d2c13f53f0d8176e4461551e68558cb7492ec4d319c59a0ea2fc98797d7ad04bdadcae3d8bd060fccfd4ed028cdeb098ced8bcefc6619bcc93f4c878cb01a6cc6ff25fc53c2bb911c68afcb3b51795612e58cc54f4fe6b2bf9)))))
(br 97
(pk 0 0 0x0)
(br 159
(br 126
(br 89
(pk 5 15 0x1e2af76fc465da39772f00d2f92c72269593882a7e533d)
(br 123
(pk 7 27 0x77e9a71d95d0eeecdbc4f5a86d1d21ab4e57f439efa6bb03e16c5fb02e7e35785aaf00d3d30da99e98afd12c4b1bf502d9373e5700d5d8a69565d2b20fddd6306fdaf7e2abb774abc86a3a534fe0c2bd7f7fa6c7283a13c4d5c40b5f)
(pk 9 30 0xd8a30fd0e12e341b623937b7894e16b4e4b3d14d134761e455aeba027193605930912e8d761a719876ba2b14cbef1570b0661f8ecacb9f4d92c04bf3f13f0b7a2f99b36673375d60f36ac4aba29a2690e367a72d45335cba160343928c2cbb0fd60f1c80d5fdcfa57a91b958e57fbb959799932d92c763382cf49e26c09eb04923b13d3f5f6a058e44b7e02b536b85b41091c911b34f5be299884fe3998f49a0d8ae859985e05cfc94ac8a6892b74411345b78a1ff605aaf07aba2a7933fa28f62e7c9253b8c454fc2f99a7e6b1fdc65394d061f89a7766c72e20587ce24b3d2b2519a894161f7d73e54762bf1cfb7a13726bed5ed886c43c1f8118fac707c9a53dd8550856c989677e29a31359ec9925ab7e25fa63557063dffd90d2b23571d29ea240bf102e7e07e034e3a9895e543da77e474f1fb15f9c2c6c7efb4ac97c6a04d7019f9560adae495d7d355302f8c6a53405cfd0f0035769f85bb4f2246a29fd9ea2542558c0b19ec1f8a39b527a29df0d3b412f62ef361f27b60a7e676fec9ac70b14dd896d38b629f3049eb88f29614e6c0ffbf16d591592693605d19e92a7ebe251be979f2ad40b55e434035f5f6f4d4293)))
(br 103
(pk 4 10 0x3970ef14fd6efb19a3a5345e49)
(br 104
(pk 3 3 0x2f85b35cb)
(br 89
(pk 1 0 0xbb)
(br 66
(pk 4 7 0xe38d911e6abf9e6dc92564be83)
(br 123
(pk 6 18 0xa42caff3612a4e24469fd1816f58a2de6c3f2b2792f96e9f8f735245b89aa4ac8ed82712f86fd4a3b4e2fabf9e52cbb2583)
(pk 9 27 0xe59464d0a710d8fb5f51a2f4d394ca37a389c8f46d6e661354eb4e2e8ce0cf214d1956713960f7dfdd86dda27d4d2538c38be0b71ca9d626fd47b7238e66ed1c8670e2d94e4114d5a70aa8c6638bd269c7b71217c2fc4b7029cab25da8c5d0525153970e66e329c2d3d62b5fcc53da1b5b8635b45e795a7c11d86621eec41a9d1ae9a63265733017185bb91a665193f309a22a8cbd82d9a6651c185148cd590f3bb28c7ca71d85d06146516c4f0fcc9a69d0e8e86ddacd1942e3b05e4995921ee33d05b70cf145d41bc826d3b5072e7b7a6ed5d6286a5f698507e1a8576bedc6b4e1779db9e52c333d45f1c99a8c29ea6e8d42c1b337cc52096a5f32655e2298c4968cd66657fe7c0a13da3553bd31dae816137cd0f14a4d69c5dda815f46f4ce23b3d0a3924c1f85d2cafef21759a1b3d09926e3768d5592af05f4621c361ec416a7a25b11ddbef99302a95768c2085867df9e8be04ac83f72d9a133ccd8f42d0584c2b9a8eb571bd3257cd3809ea64d7dcb3d768926de4accfc51db80996c04acb653897e8c170ad4a3b7403425d1fa612a95728ed38d448d60c127b367949)))))))
(pk 9 40 0x8a9255dfb944f1c82d769b17537460b6925705a58dedf88bcac194666057a05fe8cafae3df93519bf41aec4f60b5d1f3cf21a0b156ea9a845329972e84d06e3bba0b6f28de9c4cf1b4bf9c250fc26c52e9e50697bfd76bb9ac52f37bf26d41775bc16279c5453d16fce5be4d456c4d6bb05b15f6279c55cd51ce71b0f7264b8264f9633052d116c50fa2f7bc2e834bc36972538c38135bac9abf89a710bbba3972c16bb61419a9251ccfa29ac4f1242bafb441948ab94eade2cd1cb8cbaf7d19acf21737e73f5b05761b20def0f79ec26d99817be0d392a4af9cf896dd84d4933f0332b9fea0af76b18cdeb08a34dbc0fcafd67147338286f1989a4a707926553653b043e79e386cd546c31a7a924a4ace528b179463e67307de22f6a4f7398c75abef8a9242e76249468ff415915cf13d453ca3bfc158a595770f85fc2ef787f31b7d8afb7bc2e5f055702ae3bfd0e97cf476287c1f4a1733dc71f79e543e173cb4df305c988dcf290fb7e67f2cce64eec26fa863f33339cace737edfce78373ef7bd59ef172cce5fa31932ad60a91d17828accea372daf9ef53ca48ae2be7927e89))))
(br 123
(br 151
(br 161
(br 134
(pk 4 6 0x32793498aa5789a399b)
(br 159
(pk 7 22 0x72db723925c7c3287555dcd36dcb49bf977fbed7756c86a2f52de30d2d81a5da7f849faec263973e71831f88d5516613d5ab30df527ed41caabd5869aa6c1c1ea7e16f522c82d897d2bce2976822681786fa62ae3ca1611a671f0d6f39f6a8f02de8dff6258bf342d24949288b169ee687ccd4bdd93655ea8bd1f6e1ad57fd)
(pk 9 31 0x1365243ba629971ea3d2f21ac5018b400d4fd0e3faaf13c86bd31aea6df26fba9a37e94f2bbbeddc90d19548fe29df019c5da8f26ccb48d5b4bc4f3cf3e3b726973d5dc643dc98f65e55b9f6be791a29c9dd99ee7d1e4a49296a39f5d8f06a90c50d25539feb771d8e29cf27630d0af73e39356f21a8d1968f739e8a44aec536ec9b3e2f125179c4588fe9789e871bf3d2bc4173b0c180b02f267113c6548d776292b7f2fa3ea6a1d9ff4699ae8d3a6a44f14a54bdb3e41a2f35d2190abc6506bbb1c7deb9d3388644f4bd76f433e8be1c32dbee7c98528bea68578d752f5638eedc61a13537e8f8aa9b12619684e7dbdc6971bfc99a8d71e0356cf57687768b152458ab2aa35dc94d0e69a9ca147b0d76a6d244bf522fd264cab5da2fcf35d9e9783071494e9b1e8a4869eb584dbc13ad977179ce9455c2f51bd2f0187d1794e4a9fb509ed25af6e379e9aefe3d6b8e517aec95773ab7ab0c199ee3256fe419cb9f64dae9b5b856215e971c9a9e82ce9cfd847c47ea09fc6c2d7870725e16f1c799e976fee7d8432bb16fd95)))
(pk 9 27 0x4fd879bf19f60bed0eaaa5ac963bc9a7cf84fe37aa2f1066a229aceacf586894fdf605fa8b6ed8a6be687c76497d71c21afaaae734d8ae388b6fced1e79c04bd1931ba71a6a4964514e0845b5b8e6fc271c7d768bc4fceadf554aeb85d30b7fae8bc557653bf857cc522a96b34df9aa0b8e69b7f117be4bc6358fad3d75d9232ac1798c5653cc5fc2a25bab7d1341d45e4a71c56f8e716825f5151792c0f6ee9f5c99eac2faee82e347ae39c71bf7dd73cd250dbfa2f291c8960993873e5f50f846bfd0bf925774594e71fd51afb41aec77fe5bc7917b0416cd3d4324b8dbf9bf04ddb2630d1ae8726633d1db7d17a35f686bb60ff9a4ab8f1a5afce4361c79c5eaa43b5fd48bcbbe39aeee71deb066940d61ae9c06c9b8d0ee7d777daec64c2fd4f579c5e54ed582bbed2f517634ad85b35546ac2ac693f6f60b37ecc3f9ccd6bc39f6d302f0d39ffcdfa90727937e6b48f5da4fffbfa0f7cc2c5452d4f35bf1ce7d74b8a59af55537f0d46aca165f3357db5c72dfd767117fcf))
(br 157
(br 126
(pk 8 28 0xace787a041ca42a91195c4be5829792de211793293d729abde25583e79e2151960b7888d8f1fb0f6b94eb1c064d80c64196f2583f60bc4c63e12f1e69933ce28599317f01cdf864a41217fdb66a0d0ce4576941955c60f956783f7102cfb378e2ab6af71bc4d59f3d076c5f33f3e9bd068f2991195496db4750df67ae3b6217f2ac627126e7ebe4fc9f9260fd633d849b7e538f86405efe499bf29c4987d2345e7125865283a0dd746091c83f269be75e4cc9bca0ca4be3b1b1bcb740b523c83cdb62632f9e89bda02d49bf7190f07549bca73d5ba7668a68b6b4e26ac1e3e4468bdb2a5e293962a0d3f07e4b2ff74570dea5379ef36a0abf97c36a35d)
(br 79
(pk 6 21 0x55d6539747488d34e7a1941ddd3882e8c552cf869cbb578e4ab020cae896030ede5181fb5d38df9a594c61b)
(br 105
(pk 6 22 0x32a5946188c4d2e0750f1855e97abc4b083ccfd7146970e01a630fca333e1575651d83cb0783f0db1488d0eefce422f8dc779948cfb5d4255859466fedc1cf182d596f2dde8dfe6ba7)
(pk 9 24 0x1f218dabe18586c543d499ac3d168afc7311fcac9c7d8b9f0a5eb1858f4d7ddc98d60b4a251485b7e0594e93cd423d53da8339f8662392e80b12f28bd639179cfa5f0f7cc358d6e0901871be79cf017a0b825e52f05a0c76cfd71573f71c6364df224c8b35882ddd06feacae79cf2a39ec55ae5089c98e33f479e7c7418d7130e6081d23d71d3f6fdbcd5e7bc2e3d15786848ab1506de67bcadc13a44186d7b4e2ddbc3c959016fc99af2e07e715d326f4c985e9a29a3c56455e8a7b5dd059c58a3d02c3f5d016a58ad2045233dbeacb78a42cf53f5b892dc2ac485d7f2181f52241f972997b3d0bfe68d2cff1388652f790570d3e36b26c2c035a48bc7c3f1aec1ede391e7b70da30ca14ea43ed2d9f7724a45f5ba316d8a07e2b931be1c1079d5b62d4157f388a6564e3859ebe4567b5b2816afe5d1b28d0df3366fb4c430b1fdabdcf6392236cae9d47a82c514a1c38f4f35d66926e7d9ef1692233798a36a11cbc89b7476ad5600d127be05869c432791361625755a1c79e3cf55888245fa40b01a6fd065389b756d2834aafe26cb112a4dabda4168752d8d1857d325f6ee9c25e85bd86865067123e6c6f6acfb1472b4e24de4173f07))))
(pk 8 31 0x16ab9a62bb7bfdda02fde04722748dfc6188f2ae2bf2c13272f15de8ec64c65ef8676e104fa85593bb34879191bfbcabb092cd4dfe4cbe3b5d2ecf3a1d71e5a4bf9a27eafd615799591fdb653a6df601af7aca0917f3491794ebe6988261bc6c2afef517d742445aec3ef3463522f049d611b0d3548f26979528a0f62a2dc9ed9e78245eaca0cdfaedae3b51bb50f3c64c2d1932de7a1b07de7929c53eb94306de6b8dbd5843f14e3528f3deb486d86a5c9e69678d225bdfe395da1d0d2f1db5cd30dbe441fcbcb04c2be0fc96ed2ebd44f8d064cc436b4e595fecd7d12cff31c83f6bbd43d9ba33cc2343b7)))
(br 161
(pk 7 20 0x5b849988cdea196f1114da9bf7068de53e58d6734147f15d08498ff1c6b3b684d3113502adc66c3cd6313ab05e3e130af3b1261c9af3c156e337a60bd361f070a6a57653a0dc622b73b3caedc76cad5ee58adc633cd7a81c32c67083583b555849897f1f02dbb3432e3b7956f5c98a622c255bb5eabe1981c7f4bc191ffa66862e35397)
(pk 9 34 0x39ffb6137ead9a6670acde3fb4fc9f6625942ebe569ddd1889a33fea3e15ff8f5f34907d17bfdf23f9a6c22743ab6c118f1c15d0bd426fb863d61e0c875ddfe5946207978677d8cd772f8e49256133b09686925bf8fe7171aec4370b0f34d9c2b86312cadf276c59a268e4be7a22158981d035f6876b117949a6332e99af2ff431d827f25b850c80e4973fea0c939587da823bf2bc99bda9da864333e738c8329cd432c9bcc2b073263b33f537b9637af9ea26a12a0a6a4acdfb4bb563bfcd30b7d28d2b34d85cb5a724c67c7dbe3b5ddf213b586b2b310c4a8557d0e97fd1e614de22bba28a673746f4b24dcb4d871c578deaa6df7fa1c15a814d5cb60af8e38ae6b4b62e58cedc66a97f9bf2dd9c4c29f9aee6fcdeff4d926b772d0dabc2b2f7a74e3cbd5bfd3edb133b58bbadfcce32b424bdb122fe3f69f4a617beb10a6b50b9d36ab0e36f19b8e056d526531a7279bd774bea176893711bc2add360e35cb9fe2878e79a5fcb6f956594b73b6719c1df488ddfb9d7727cf))))))
(br 97
(br 104
(br 135
(pk 1 0 0xbf)
(br 105
(pk 6 16 0x1da6a51d98236293e520ac9a0c329f89da50dc71ad2c0e9f9ebb4656eff5d897ef2dd520cc18962e0ab399)
(br 182
(pk 4 11 0x16668de6e398cbf7a68364cdeb3)
(br 131
(pk 8 29 0x1dea38fc9a60f77232b14be6a67b0c9bbedd7bed3a3a51d99060cecaee5fe5232b1407779b3d58b607d66c9e9f37897b6824f8cf664dda7a6fe6de66f28d4e2d9ce9f292f63b34d9887a3693dd052ce383e19a3c34b75c4190133a1a4906142594b415dd17d1925e6d36e1ecd8ef136a55b493d58b6030f899b69627092deaef326cd7485aa29a0b7b4add29021efbc5609d19bd0e713bd3e690fa2fb31a9ea3c56e39f605df9289ce3063dfce4ac350dc71d9da77897936825644bb740e7126d7d69e8c642c851ce8e95e8d676ed664cae27159c51eb717)
(pk 8 38 0x1da5bb365ede9b96b3a30b9f71e05f79256e4a1e6574b72caaad6b8ab7a4b59c56ef4c56e7c9f3387c2efa5ba72cef2cd3ee373e25bd1dfdc8b2d889f7114d5381954f68a53f36b72dd3e8f92addbfa30922b362b0ad3ed042e119f4579b27cd42f8a12ace6cd537c9828e6f36c536d25bfde338ef26e8d3e8fe7314ad7a77bea3cec22f4b7bc4b7a7114d3537a7c2afc5bad8924aeb71dbdfc60a6fd2378d6b745fa4c553ecd6947890923b719493611b58494ce21f1516ef6d199d1e0afad2f78ac060cb33784cfce5938bf630deed0208ce2b345e7a2a631360448d45d06490fade18d4646bc7)))))
(br 134
(pk 6 28 0x76b7f2b94ee545e3bca8299dfef315848cd1abb7bdd67bd936a630bbd44ed23b7b9e68fdc701)
(br 99
(br 135
(pk 4 11 0x2a6741ab92634f5624c381da406997bb0d)
(br 131
(pk 8 31 0xacf7cdcef515ad5d762ee26deef45e393d778f47b3ab4dccfa181f779fc6f5f15f620deaecd77b4dda08c01c4cdadf37b57b5ddeed0da1a2c0457f713c2b437baec9b7a7b8ac95da2546bbc4f57db00ef4941ff70d9679a8ee1a05e159adca4d4fc0e756028e8ef6f433834779772f45ee53ab2fbac05da677b8e0d2ee8bf0d36c383d9688bd5dcadb07bf70dbac5acd474706977c34ce87a487006a66d3a029f0d6d346aee499a54dd62da193e672f67784c95efcfd1807cc065deed0f974f68cbe6fde6ad1b6f7ab9c53761a9d76a2f64c96deeb24f1ceb15e8edc519bd8ac9936f2ef14d756e0a51fbd0c5a134ddeee58f1376f8de04ba3f91fa403b6f5e7ddd292b9eb5cf24917)
(pk 8 31 0xb95b8cf7fbd174673f0e9f13fc636e6f5a37cbc51cdd9ca364d5a5625c8c73ec9d18ae6c33ab68c7c8728d5ca82e1f569492f34e7eec28cd6947c55c6e7cdb175d9d8955a5f8d35c040d7e7bf48db571dc326cdb39610460acd48c77ee2b8bf43a9435bbcc862e7af7794186da536a8c1d0badd5d24ef137d2496db650ade5066fdef0561ecab23750eef03b505a0b6c721cb59d5a7e8e80d1803533b0a8efa37bd76db130ac36b872e7db6d29f80b5c06833cbdfe6e50bc782a9f6309f51c38a9b43e49f515c73e6f72dae14af0e28229eaf15f264dde8875f953cde50627fd5b109bd1afcec6f03076ae928d31b4a1f59461964f8e45ed2bb2cfdd232964f0d)))
(pk 8 42 0x149216b2645b62e5ab5f50da422d2f2fd1aecce864b7d7990efa17415fea68d6651dd8a5e4a6299971bad17926670b8be9b6afc9a1a7db121ccc5ef48875f129fb96ae15fb53a9b0155d934fb49df37067323e2fcec2bbe9debb39d3ee589a7566c76e15d4938651af71eff74dcc6e597ca5b143924095cab72cd6f79b50e9bb62b7476cd6f92576a378b0d199c415dfadcba1384a6e7c5a5f2569039ebac9603bbca84fafdbc2b9519aede9a6e7a1f43b4bde2ca644e86f70b9dbd68fc13f6eeb5715c76ff64dabc933702c8c43a7c5d0686ee9c5cb1de0e3ad7fb10ca344e7a8e9bdee47fea19f1c4c91fbb43e86c9a75cf6ee58cc25f51aa34dbdcde0314dee86d89ef373d58de25df82f7a61974ee315be8b2d21303bbdc78f))))
(br 135
(pk 6 15 0x334dfdd06f9249adae9933d9954dc929b76a7ed7125f25f05ebb9ee143573581dd71a27)
(br 125
(br 151
(br 163
(pk 5 11 0x28456ff45e00776560c6f1f0ab5d5c470afc223b5adcf7330afd)
(br 169
(pk 8 24 0x58a73a5ec2d37148f9706e4c924ec5ed72741649b4e15e8347017ff90b6ba1da09d583a574bc0b91f7e0591c2febb2ba50722083a8fa69df93ae9f2c05e7b5937168c7e8c9fce691a9795c95f2faf503ad605e68167ab4bc9b85fc56c2d8c690fea532bfd99a17f558167202dd58e78c3901a50db93657120e362244cb72ec2c269f9f726574dc034cc5339c07f139f97ade7417f23a9c47521572f18a35dd3585fc16e7168af01c17f6be588e260bfa52ee0cb75d6119b78b321a169b09c6b26b37983a6f66a6c8d918b239072b21ac6bfaf66c574dfa2976ab77e164ab6697d66efd3f1b1ce16cdf902dbe9b124d8bf8dfa100d5da7f84cf7ca6e3964dcb2f607f17a0cc9fd33f7)
(pk 8 23 0x6b85aec2bcb95975df9e49215816578d22d5b13bce2dc989dc9ef857cf91bcb45e10eae6b7ab5c7f5bbfcaeecc293f2096ef0beaac2ec5af529a1c9b8d5382f29194a6b757f92b13656be24d56fa4e94b3e5d17927ec9b26cb2917f3fc8e4a7cd33c55cb91deee7610fb783cebab8f31ac23cdb1f937e39873d343d5b45e43b5cf227bcd17a75b3eb3bb678a146a908cf946f39422bd9b791abb1f15d25f60c1acad932340b57d72adee9d362c9af93787e450537679bccc058b299d0a749d2ad2650ff976de369dbce8d9b0ce6e5387c5fc4dfd96529c3e0ffd3c92506392ea346723)))
(br 155
(pk 7 25 0xf7f3e50817e7f7d8a7bf2657f7193ee999cff89e3d624d373a61fa05a9cd46acf92b67a57817bf97b24f9f4fc76ff7a664fba10fbc4621b371782337e326ae6626c2be643cdfbad3fc9fd8d07ab73e55d6cf1264ec5eac97b21d7476ff76c6bde1f4b85c728e02c93f34e95ff266f2357b327f5fe378f85c87a5ecc2a9d2779fb7234f775e115edc02d52e6f49)
(br 163
(pk 6 22 0x235be46c5e6d72c5b19b94f21f7fb14672750ec55ddab62d73a733574bb08f757adf9378662ecf7bd6e49)
(pk 9 32 0x539e317594ef7a2f41a747886c3e570b60bdc8d6f4c1e059589e4bed05d615e5ed17bde834733951be1d9a170a85cceeb2747c5fceee105ed1df4cf93971828bd3a3954d37a1d5d6e17f3305ff1415e3466fb669bf4fcdaeffdd842ff5a4b8165d4dbc4f1b7874fcf20cca55c83e7c5b4d8bae7eee01a794ffdc83199ad36e72e8462b977961ea870b5dd3f78f3fc61e5eeaf6619b9fc120ce7e6f3472e853a7bcda0d1cf51ea162d76b097c654bc3bdda0b9cbd916c166fd37d247de7833fa47769749404d7572ac52ce06ef83c9b292e95f4c22eef1788e578705747bbc19825b35d4e7a62a564914be926dfc47cf00c374922d94e00fc4ade40194f0e6af47bb1bed5e5f1b94af012f6329511782c26d2baa6bb413ae2b012aeee3091e6cab9ba5ec6e5488b2f7cf6ad98227a0c65368fe05e374bd9567d41a1be63c709764e849b4be2c5daa42f6260c5e2efefbac99e70e6096c5dc2cbe591487fcf93abb2ec2ca7041ef7419eacbd969da8b2878d5f429d21e491980d11dcf907666ab4e7d9d19829e7eef362ecaad3e103a2fe00616a4ac6ff3e1f8dfe7e2f0f83ef24908cfa33768233cab5fe6b13cba832495daf3f8df9))))
(br 107
(pk 4 14 0x92e59eb62e9d1d872af785c2fec2282996af)
(br 151
(pk 7 32 0xc2579f059e43e5269b1492ff73bfd0ca5760743917f2e7cf24961a69ab72673a1fd086f3eed3de5a651c738aa2f5d924834be1b351cb585ff3c478d055f27dff1c827497d1cf2866acf73e9f0c42fec534dfecd7df713217f617b83fda7e270aa343efa4a137ba1864df372b99c8bcac663b)
(br 93
(pk 7 21 0x11bf5b17d9f5b19b9e4f51cdef941ab4567a9de309cf0f85ede64a71efbc17f8d3c4a99324e6e8e05be43f1e89967063d150bf84e6c17feb2deb499193e52feec3ce03fe74db393749)
(br 159
(pk 7 25 0xc9b14f2cf2bb0e294e73b7adc0211bfc79046bbadfe9f79f2f9ceda3faec0b2379c2ebb33993f7c113c54c19b9be2b9e9f39d163b2bfa3bcbfd179bf0f85d7707edca70c94b9f5d99c542fe15c29bc3ab4ff2b95a0c6649)
(pk 9 33 0x9b39df4db84bafb094f9ee860f3b3e77d7d5812ac579f8f7c32f0f7c201c3025589eeb515e985679a03ffb1d0dec2046c6fcf116d53e355d08fbe5d252bb4911b0b96cd6c50cde2466832a7393ebe0254c372d2f1bd3f6e2234dc0d7cfc321f2d761702fab6ca1597825b4be9f2860c878a1b9715cafe572537b350c2ef145e6fd0624be5bcdc364dfdd766a3e055ef029f3b09e2a5611d3a9b41865ef3686d2fced632bec95df91185c5aada2f3d1ac73c447cefab13e364be2bb5066f8f97c48e70b78b0d43692faedcfa0c3efbee30a3adc4fbe89e6d6937fbcdc6675b511cecce2b8756819dacae2b0147403455b8161fcbb7c67cec34d59a5b8b8079f05d9fd6065ee257ce77902e0c02debb409d8c9b9f6826f59bfc72a179819b8048ec35d6e7c6e6415a1350c94a0d366f4bb3cce2b1d80a49ce6926c25ed3c9bc59a7a9b859a8ac3673d8e2bdd99335791f5260bb31a87e553e155f2e8ae3e3b0f29f9919c6817e717f))))))))))))),
(pk 9 31 0x1bd5d2f5184a3d9aed04b1b0d5712634534a69a3a8f110b7b4c3d387a92314799c55ac61ac6de51aac28b4db621338b406ffd7e6c3237cca3095514ddaf315022beb8de5ca069e81dcae59d5889567e0a3470c7cae2baa80d5b2e4d62bc5e2133a7eff72bcc05af8228d5c5608c4d1081d4933855553f01116b84a6d868cf2628d5cd7a5094b8e5868ceec4360ebc0e1edd6f32e51e6b2d5aecce9f9652a88b5c56022084fbcc264c6924f78e168ac24c360abfa8878457a37bcab0c78525ea674fc8607e9f5c77bc9c7aa4be89c8fa3d219f6bc7fb787d5cff4a9f892ce6b1bd54573d61b1788be8f948bc0c8bdaf0fbc9af09f319eed821752408eeca8f7e94661c925b8de6394d8ccf1537d248c635a4a329869aaddab4371f5886385534060bcf29f95c5703e4d3c88a0b7ac157f2494687827d329e9624da68e94f31ce20bd1e07d78a66793048e5851d71a342dc90271c0b45e6f53d2e5ce4d1d2340bea3c0e4e1937a24048b77ecd1ec69e25a2703a3d8c1768361b9469e4e8cd65ab2525fd1afae31ee109694fc4e63edf9)⟩

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1.H2 := by
  intro c hc hs ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · exact close_prescribed hq (not_goal hs ha) closedAll.1
  · exact close_prescribed hq (not_goal hs ha) closedAll.2.1
  · exact close_prescribed hq (not_goal hs ha) closedAll.2.2.1
  · exact close_prescribed hq (not_goal hs ha) closedAll.2.2.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1.H2 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2.result
